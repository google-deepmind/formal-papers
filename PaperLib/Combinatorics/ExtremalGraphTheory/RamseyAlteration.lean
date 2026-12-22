module

public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Positivity

/-!
# Probabilistic Alteration Lower Bounds for Clique Ramsey Numbers

This module establishes probabilistic alteration lower bounds for diagonal and off-diagonal
clique Ramsey numbers on top of `SimpleGraph.cliqueRamsey` and
`SimpleGraph.multicolorCliqueRamsey`:

1. **Clique-free lower-bound bridges**: `SimpleGraph.lt_cliqueRamsey_of_cliqueFree` and
   `SimpleGraph.lt_multicolorCliqueRamsey_of_cliqueFree` convert clique-free graph or edge-labeling
   constructions into strict lower bounds on `SimpleGraph.cliqueRamsey` and
   `SimpleGraph.multicolorCliqueRamsey`.
2. **Diagonal Ramsey alteration bound** (Erdős; Alon–Spencer): deleting one vertex from every
   monochromatic `k`-clique in a uniform random graph on `n` vertices yields
   `n - C(n, k) * 2 ^ (1 - C(k, 2)) < R(k, k)` for all `k ≥ 2` and `n : ℕ`, hence the asymptotic
   lower bound `R(k, k) ≥ (1 - o(1)) * (k / e) * 2 ^ (k / 2)`.
3. **Off-diagonal `R(4, k)` alteration bound** (Erdős 1961; Alon–Spencer): tuning the edge
   probability `p = n ^ (-1 / 2)` on `n = ⌊(k / (4 ln k)) ^ 2⌋` vertices and deleting one vertex
   per `K₄` yields `R(4, k) ≥ (1 / 64) * (k / ln k) ^ 2` for all sufficiently large `k`.

## Main declarations

- `SimpleGraph.lt_cliqueRamsey_of_cliqueFree`,
  `SimpleGraph.lt_multicolorCliqueRamsey_of_cliqueFree`: clique-free lower-bound bridges for
  two-color and multicolor clique Ramsey numbers.
- `SimpleGraph.sub_choose_mul_two_rpow_lt_cliqueRamsey`: probabilistic alteration inequality
  `n - C(n, k) * 2 ^ (1 - C(k, 2)) < cliqueRamsey k k`.
- `SimpleGraph.exists_tendsto_zero_cliqueRamsey_ge`: asymptotic diagonal Ramsey bound
  `(1 - c k) * (k / e * 2 ^ (k / 2)) ≤ cliqueRamsey k k` with `c k → 0`.
- `SimpleGraph.eventually_le_cliqueRamsey_four`,
  `SimpleGraph.exists_const_eventually_le_cliqueRamsey_four`: off-diagonal alteration lower bound
  `R(4, k) = Ω((k / ln k) ^ 2)`.

## References

* Yuval Wigderson, *An improved lower bound on multicolor Ramsey numbers*, arXiv:2009.12020
  (2020) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped Nat

namespace SimpleGraph

/-! ### 1. Clique-Free Lower-Bound Bridges -/

section Bridges

/-- If a finite graph `G` on `V` is `K_s`-free and its complement `Gᶜ` is `K_t`-free, then
`|V| < cliqueRamsey s t`. -/
theorem lt_cliqueRamsey_of_cliqueFree {V : Type*} [Fintype V] (G : SimpleGraph V) {s t : ℕ}
    (hs : G.CliqueFree s) (ht : Gᶜ.CliqueFree t) :
    Fintype.card V < cliqueRamsey s t := by
  classical
  rw [lt_cliqueRamsey_iff]
  intro hR
  have hR' : (⊤ : SimpleGraph V).IsEdgeRamsey₂
      (⊤ : SimpleGraph (Fin s)) (⊤ : SimpleGraph (Fin t)) :=
    (Iso.completeGraph (Fintype.equivFin V).symm).isContained.isEdgeRamsey₂ hR
  rcases isEdgeRamsey₂_iff.mp hR' Gᶜ.toTopEdgeLabeling with h0 | h1
  · rw [Gᶜ.toTopEdgeLabeling_labelGraph_compl, compl_compl,
      ← not_cliqueFree_iff_top_isContained] at h0
    exact h0 hs
  · rw [Gᶜ.toTopEdgeLabeling_labelGraph, ← not_cliqueFree_iff_top_isContained] at h1
    exact h1 ht

/-- If a `κ`-edge-labeling `C` of `⊤ : SimpleGraph V` has every color class `C.labelGraph i`
free of `K_{k i}`, then `|V| < multicolorCliqueRamsey k`. -/
theorem lt_multicolorCliqueRamsey_of_cliqueFree {V κ : Type*} [Fintype V] [Finite κ]
    {k : κ → ℕ} (C : TopEdgeLabeling V κ) (hfree : ∀ i : κ, (C.labelGraph i).CliqueFree (k i)) :
    Fintype.card V < multicolorCliqueRamsey k := by
  rw [lt_multicolorCliqueRamsey_iff]
  intro hR
  have hR' : (⊤ : SimpleGraph V).IsEdgeRamsey (fun i ↦ (⊤ : SimpleGraph (Fin (k i)))) :=
    (Iso.completeGraph (Fintype.equivFin V).symm).isContained.isEdgeRamsey hR
  obtain ⟨i, hi⟩ := isEdgeRamsey_iff.mp hR' C
  rw [← not_cliqueFree_iff_top_isContained] at hi
  exact hi (hfree i)

end Bridges

/-! ### 2. Diagonal Ramsey Alteration Lower Bound -/

section DiagonalAlteration

private lemma card_const_bool_fun {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) (b : Bool) :
    (Finset.univ.filter (fun (f : α → Bool) ↦ ∀ e ∈ A, f e = b)).card =
      2 ^ (Fintype.card α - A.card) := by
  rw [← Fintype.card_subtype]
  let eEquiv : { f : α → Bool // ∀ e ∈ A, f e = b } ≃ ({ e : α // e ∉ A } → Bool) :=
    { toFun := fun f e ↦ f.val e.val
      invFun := fun g ↦
        ⟨fun e ↦ if h : e ∈ A then b else g ⟨e, h⟩, fun e he ↦ dite_eq_left he⟩
      left_inv := fun f ↦ by
        ext e
        by_cases h : e ∈ A
        · simp only [f.property e h, dite_eq_left h]
        · simp only [dite_eq_right h]
      right_inv := fun g ↦ by
        ext ⟨e, he⟩
        simp only [dite_eq_right he] }
  rw [Fintype.card_congr eEquiv, Fintype.card_fun, Fintype.card_bool]
  congr 1
  have hsub : Fintype.card { e : α // e ∉ A } = Aᶜ.card := by
    simp_rw [← Finset.mem_compl]
    exact Fintype.card_coe Aᶜ
  rw [hsub, Finset.card_compl]

private lemma card_mono_clique_le {n k : ℕ}
    {S : Finset (Fin n)} (hS : S ∈ (Finset.univ : Finset (Fin n)).powersetCard k)
    (G : ((Finset.univ : Finset (Fin n)).powersetCard 2 → Bool) → SimpleGraph (Fin n))
    [∀ f, DecidableRel (G f).Adj]
    (hG : ∀ f u v, (G f).Adj u v ↔
      ∃ h : ({u, v} : Finset (Fin n)) ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
        f ⟨{u, v}, h⟩ = true) :
    ((Finset.univ.filter fun f : (Finset.univ : Finset (Fin n)).powersetCard 2 → Bool ↦
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → (G f).Adj u v) ∨
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ (G f).Adj u v)).card : ℝ) ≤
      (2 : ℝ) ^ (((Finset.univ : Finset (Fin n)).powersetCard 2).card : ℝ) *
        (2 : ℝ) ^ (1 - (k.choose 2 : ℝ)) := by
  let E : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 2
  have hS_card : S.card = k := (Finset.mem_powersetCard.mp hS).2
  let A : Finset E := E.attach.filter (fun e ↦ e.val ⊆ S)
  have hA_card : A.card = k.choose 2 := by
    have hmap : A.map ⟨Subtype.val, Subtype.val_injective⟩ = S.powersetCard 2 := by
      ext T
      simp only [A, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
        Function.Embedding.coeFn_mk, Subtype.exists, E, Finset.mem_powersetCard]
      constructor
      · rintro ⟨a, ha, hsub, rfl⟩; exact ⟨hsub, ha.2⟩
      · rintro ⟨hsub, hcard⟩; exact ⟨T, ⟨Finset.subset_univ T, hcard⟩, hsub, rfl⟩
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hmap,
      Finset.card_powersetCard, hS_card]
  have hA_le : A.card ≤ E.card := (Finset.card_filter_le _ _).trans_eq Finset.card_attach
  have hsub : (Finset.univ.filter fun f : E → Bool ↦
        (∀ u ∈ S, ∀ v ∈ S, u ≠ v → (G f).Adj u v) ∨
        (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ (G f).Adj u v)) ⊆
      Finset.univ.filter (fun (f : E → Bool) ↦ ∀ e ∈ A, f e = true) ∪
      Finset.univ.filter (fun (f : E → Bool) ↦ ∀ e ∈ A, f e = false) := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hf ⊢
    rcases hf with hcl | hind
    · left
      intro e he
      have heS : e.val ⊆ S := (Finset.mem_filter.mp he).2
      obtain ⟨u, v, huv, he_eq⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp e.property).2
      have hu : u ∈ S := heS (he_eq ▸ Finset.mem_insert_self u {v})
      have hv : v ∈ S := heS (he_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      obtain ⟨huvE, hfuv⟩ := (hG f u v).mp (hcl u hu v hv huv)
      have he_sub : e = ⟨{u, v}, huvE⟩ := Subtype.ext he_eq
      rw [he_sub]; exact hfuv
    · right
      intro e he
      have heS : e.val ⊆ S := (Finset.mem_filter.mp he).2
      obtain ⟨u, v, huv, he_eq⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp e.property).2
      have hu : u ∈ S := heS (he_eq ▸ Finset.mem_insert_self u {v})
      have hv : v ∈ S := heS (he_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      have hnadj : ¬ (G f).Adj u v := hind u hu v hv huv
      by_contra hne
      have htrue : f e = true := Bool.eq_true_of_not_eq_false hne
      have huvE : ({u, v} : Finset (Fin n)) ∈ E := he_eq ▸ e.property
      have he_sub : e = ⟨{u, v}, huvE⟩ := Subtype.ext he_eq
      rw [he_sub] at htrue
      exact hnadj ((hG f u v).mpr ⟨huvE, htrue⟩)
  have hcard_le : (Finset.univ.filter fun f : E → Bool ↦
        (∀ u ∈ S, ∀ v ∈ S, u ≠ v → (G f).Adj u v) ∨
        (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ (G f).Adj u v)).card ≤
      2 ^ (E.card - A.card) + 2 ^ (E.card - A.card) := by
    calc _ ≤ (Finset.univ.filter (fun (f : E → Bool) ↦ ∀ e ∈ A, f e = true) ∪
              Finset.univ.filter (fun (f : E → Bool) ↦ ∀ e ∈ A, f e = false)).card :=
            Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter (fun (f : E → Bool) ↦ ∀ e ∈ A, f e = true)).card +
          (Finset.univ.filter (fun (f : E → Bool) ↦ ∀ e ∈ A, f e = false)).card :=
            Finset.card_union_le _ _
      _ = 2 ^ (E.card - A.card) + 2 ^ (E.card - A.card) := by
            rw [card_const_bool_fun A true, card_const_bool_fun A false, Fintype.card_coe]
  calc _ ≤ ((2 ^ (E.card - A.card) + 2 ^ (E.card - A.card) : ℕ) : ℝ) := by exact_mod_cast hcard_le
    _ = (2 : ℝ) * (2 : ℝ) ^ ((E.card : ℝ) - (A.card : ℝ)) := by
        rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, ← two_mul, ← Real.rpow_natCast,
          Nat.cast_sub hA_le]
    _ = (2 : ℝ) ^ (E.card : ℝ) * (2 : ℝ) ^ (1 - (k.choose 2 : ℝ)) := by
        rw [hA_card, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        have h1 : (2 : ℝ) * (2 : ℝ) ^ ((E.card : ℝ) - (k.choose 2 : ℝ)) =
            (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((E.card : ℝ) - (k.choose 2 : ℝ)) := by
          rw [Real.rpow_one]
        rw [h1, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring

/-- **Erdős / Alon–Spencer diagonal Ramsey alteration bound**: for every `k ≥ 2` and every
`n : ℕ`, `n - C(n, k) * 2 ^ (1 - C(k, 2)) < cliqueRamsey k k`. -/
theorem sub_choose_mul_two_rpow_lt_cliqueRamsey {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (n : ℝ) - (n.choose k : ℝ) * (2 : ℝ) ^ (1 - (k.choose 2 : ℝ)) < (cliqueRamsey k k : ℝ) := by
  classical
  let E : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 2
  let G : (E → Bool) → SimpleGraph (Fin n) := fun f ↦
    { Adj := fun u v ↦ ∃ h : ({u, v} : Finset (Fin n)) ∈ E, f ⟨{u, v}, h⟩ = true
      symm := ⟨by
        rintro u v ⟨h, hf⟩
        simp_rw [Finset.pair_comm v u]
        exact ⟨h, hf⟩⟩
      loopless := ⟨by
        rintro u ⟨h, _⟩
        simp only [E, Finset.mem_powersetCard, Finset.subset_univ, Finset.pair_eq_singleton,
          Finset.card_singleton, OfNat.one_ne_ofNat, and_false] at h⟩ }
  let mono : (E → Bool) → Finset (Finset (Fin n)) := fun f ↦
    (Finset.univ.powersetCard k).filter fun S ↦
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → (G f).Adj u v) ∨
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ (G f).Adj u v)
  have h_mono_sub : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ((Finset.univ.filter (fun (f : E → Bool) ↦ S ∈ mono f)).card : ℝ) ≤
        (2 : ℝ) ^ (E.card : ℝ) * (2 : ℝ) ^ (1 - (k.choose 2 : ℝ)) := fun S hS ↦ by
    have hfilt : (Finset.univ.filter fun f : E → Bool ↦ S ∈ mono f) =
        Finset.univ.filter fun f : E → Bool ↦
          (∀ u ∈ S, ∀ v ∈ S, u ≠ v → (G f).Adj u v) ∨
          (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ (G f).Adj u v) := by
      ext f; simp [mono, hS]
    rw [hfilt]
    convert card_mono_clique_le hS G (fun _ _ _ ↦ Iff.rfl)
  have h_exists_f : ∃ f : E → Bool,
      ((mono f).card : ℝ) ≤ (n.choose k : ℝ) * (2 : ℝ) ^ (1 - (k.choose 2 : ℝ)) := by
    by_contra! h_all
    have hsum_lt : ∑ _f : E → Bool, (n.choose k : ℝ) * (2 : ℝ) ^ (1 - (k.choose 2 : ℝ)) <
        ∑ f : E → Bool, ((mono f).card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun f _ ↦ h_all f)
    have hsum_eq : ∑ f : E → Bool, ((mono f).card : ℝ) =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ((Finset.univ.filter (fun (f : E → Bool) ↦ S ∈ mono f)).card : ℝ) := by
      simp_rw [mono, Finset.card_filter, Nat.cast_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.mem_filter, hS, true_and]
    have hsum_le : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ((Finset.univ.filter (fun (f : E → Bool) ↦ S ∈ mono f)).card : ℝ) ≤
        (n.choose k : ℝ) * ((2 : ℝ) ^ (E.card : ℝ) * (2 : ℝ) ^ (1 - (k.choose 2 : ℝ))) := by
      calc ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
              ((Finset.univ.filter (fun (f : E → Bool) ↦ S ∈ mono f)).card : ℝ)
          ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
              (2 : ℝ) ^ (E.card : ℝ) * (2 : ℝ) ^ (1 - (k.choose 2 : ℝ)) :=
            Finset.sum_le_sum h_mono_sub
        _ = (n.choose k : ℝ) * ((2 : ℝ) ^ (E.card : ℝ) * (2 : ℝ) ^ (1 - (k.choose 2 : ℝ))) := by
            simp only [Real.rpow_natCast, Finset.sum_const, Finset.card_powersetCard,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_const : ∑ _f : E → Bool, (n.choose k : ℝ) * (2 : ℝ) ^ (1 - (k.choose 2 : ℝ)) =
        (2 : ℝ) ^ (E.card : ℝ) * ((n.choose k : ℝ) * (2 : ℝ) ^ (1 - (k.choose 2 : ℝ))) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.univ_eq_attach,
        Fintype.card_bool, Finset.prod_const, Finset.card_attach, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat, ← Real.rpow_natCast]
    linarith
  obtain ⟨f, hf_le⟩ := h_exists_f
  have hne : ∀ S ∈ mono f, S.Nonempty := fun S hS ↦
    Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2]; omega)
  let D : Finset (Fin n) := (mono f).attach.image (fun S ↦ (hne S.val S.property).choose)
  have hD_card : D.card ≤ (mono f).card := Finset.card_image_le.trans_eq Finset.card_attach
  let V' : Finset (Fin n) := Finset.univ \ D
  have hV'_card : (V'.card : ℝ) = (n : ℝ) - (D.card : ℝ) := by
    have hD_le_n : D.card ≤ n := by simpa using Finset.card_le_card (Finset.subset_univ D)
    have hcard : V'.card = n - D.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin]
    rw [hcard, Nat.cast_sub hD_le_n]
  let H : SimpleGraph V' := (G f).induce (V' : Set (Fin n))
  have hH_free : H.CliqueFree k := by
    intro T hT
    let S : Finset (Fin n) := T.map ⟨Subtype.val, Subtype.val_injective⟩
    have hS_mono : S ∈ mono f := by
      simp only [mono, Finset.mem_filter]
      refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, ?_⟩, Or.inl ?_⟩
      · rw [Finset.card_map]; exact hT.card_eq
      · intro u hu v hv huv
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
        exact hT.isClique ha hb (fun hab ↦ huv (congrArg Subtype.val hab))
    have hch_S : (hne S hS_mono).choose ∈ S := (hne S hS_mono).choose_spec
    have hch_D : (hne S hS_mono).choose ∈ D :=
      Finset.mem_image.mpr ⟨⟨S, hS_mono⟩, Finset.mem_attach _ _, rfl⟩
    obtain ⟨a, _, ha_eq⟩ := Finset.mem_map.mp hch_S
    have ha_val : a.val = (hne S hS_mono).choose := ha_eq
    have hmemV' : (hne S hS_mono).choose ∈ V' := ha_val ▸ a.property
    exact (Finset.mem_sdiff.mp hmemV').2 hch_D
  have hH_compl_free : Hᶜ.CliqueFree k := by
    intro T hT
    let S : Finset (Fin n) := T.map ⟨Subtype.val, Subtype.val_injective⟩
    have hS_mono : S ∈ mono f := by
      simp only [mono, Finset.mem_filter]
      refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, ?_⟩, Or.inr ?_⟩
      · rw [Finset.card_map]; exact hT.card_eq
      · intro u hu v hv huv
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
        exact (hT.isClique ha hb (fun hab ↦ huv (congrArg Subtype.val hab))).2
    have hch_S : (hne S hS_mono).choose ∈ S := (hne S hS_mono).choose_spec
    have hch_D : (hne S hS_mono).choose ∈ D :=
      Finset.mem_image.mpr ⟨⟨S, hS_mono⟩, Finset.mem_attach _ _, rfl⟩
    obtain ⟨a, _, ha_eq⟩ := Finset.mem_map.mp hch_S
    have ha_val : a.val = (hne S hS_mono).choose := ha_eq
    have hmemV' : (hne S hS_mono).choose ∈ V' := ha_val ▸ a.property
    exact (Finset.mem_sdiff.mp hmemV').2 hch_D
  have hV'_lt : V'.card < cliqueRamsey k k := by
    simpa only [Fintype.card_coe] using lt_cliqueRamsey_of_cliqueFree H hH_free hH_compl_free
  calc (n : ℝ) - (n.choose k : ℝ) * (2 : ℝ) ^ (1 - (k.choose 2 : ℝ))
      ≤ (n : ℝ) - ((mono f).card : ℝ) := by linarith
    _ ≤ (n : ℝ) - (D.card : ℝ) := by
        have : (D.card : ℝ) ≤ ((mono f).card : ℝ) := by exact_mod_cast hD_card
        linarith
    _ = (V'.card : ℝ) := hV'_card.symm
    _ < (cliqueRamsey k k : ℝ) := by exact_mod_cast hV'_lt

/-- **Asymptotic diagonal Ramsey alteration bound**: there exists `c : ℕ → ℝ` tending to `0`
such that `(1 - c k) * (k / e * 2 ^ (k / 2)) ≤ cliqueRamsey k k` for every `k : ℕ`. -/
theorem exists_tendsto_zero_cliqueRamsey_ge :
    ∃ c : ℕ → ℝ, Tendsto c atTop (nhds 0) ∧
      ∀ k : ℕ, (1 - c k) * ((k : ℝ) / Real.exp 1 * (2 : ℝ) ^ ((k : ℝ) / 2)) ≤
        (cliqueRamsey k k : ℝ) := by
  let c : ℕ → ℝ := fun k ↦
    if k < 2 then 1
    else Real.exp 1 / ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2)) + 2 * Real.exp 1 / (k : ℝ)
  refine ⟨c, ?_, ?_⟩
  · have h_ev : ∀ᶠ k in atTop, c k ≤ 3 * Real.exp 1 / (k : ℝ) := by
      refine eventually_atTop.mpr ⟨2, fun k hk ↦ ?_⟩
      have hk_not_lt : ¬ k < 2 := by omega
      simp only [c, ite_eq_right hk_not_lt]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have h2pow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / 2) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      have hterm1 : Real.exp 1 / ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2)) ≤ Real.exp 1 / (k : ℝ) :=
        div_le_div_of_nonneg_left (Real.exp_pos 1).le hk_pos (by nlinarith)
      calc Real.exp 1 / ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2)) + 2 * Real.exp 1 / (k : ℝ)
          ≤ Real.exp 1 / (k : ℝ) + 2 * Real.exp 1 / (k : ℝ) := add_le_add hterm1 le_rfl
        _ = 3 * Real.exp 1 / (k : ℝ) := by ring
    have h_nonneg : ∀ᶠ k in atTop, (0 : ℝ) ≤ c k := by
      refine eventually_atTop.mpr ⟨2, fun k hk ↦ ?_⟩
      have hk_not_lt : ¬ k < 2 := by omega
      simp only [c, ite_eq_right hk_not_lt]
      positivity
    have h_lim : Tendsto (fun k : ℕ ↦ 3 * Real.exp 1 / (k : ℝ)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := 3 * Real.exp 1)).mul
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_lim h_nonneg h_ev
  · intro k
    by_cases hk : k < 2
    · simp only [c, ite_eq_left hk, sub_self, zero_mul, Nat.cast_nonneg]
    · have hk_ge : 2 ≤ k := by omega
      simp only [c, ite_eq_right hk]
      set A : ℝ := (k : ℝ) / Real.exp 1 * (2 : ℝ) ^ ((k : ℝ) / 2)
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hA_nonneg : (0 : ℝ) ≤ A := by positivity
      let n : ℕ := Nat.floor A
      have hn_le : (n : ℝ) ≤ A := Nat.floor_le hA_nonneg
      have hn_gt : A - 1 < (n : ℝ) := Nat.sub_one_lt_floor A
      have h_fact : ((k : ℝ) / Real.exp 1) ^ k ≤ (k ! : ℝ) := by
        have h1 : (k : ℝ) ^ k / (k ! : ℝ) ≤ Real.exp (k : ℝ) :=
          Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
        have h2 : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
          rw [← Real.exp_natCast_mul, mul_one]
        rw [h2, div_le_iff₀ (by positivity)] at h1
        rw [div_pow, div_le_iff₀ (by positivity)]
        linarith
      have h_choose_le : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k ! : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        have hnat : n.choose k * k ! ≤ n ^ k := by
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.descFactorial_le_pow n k
        exact_mod_cast hnat
      have h_choose2 : (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
        rw [Nat.choose_two_right]
        have heven : 2 ∣ k * (k - 1) := (Nat.even_mul_pred_self k).two_dvd
        rw [Nat.cast_div heven (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k)]
        simp only [Nat.cast_one, Nat.cast_ofNat]
      have h_X_le : (n.choose k : ℝ) * (2 : ℝ) ^ (1 - (k.choose 2 : ℝ)) ≤
          2 * (2 : ℝ) ^ ((k : ℝ) / 2) := by
        have hpow_le : (n : ℝ) ^ k ≤ A ^ k :=
          pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le k
        have hApow : A ^ k * (2 : ℝ) ^ (1 - (k.choose 2 : ℝ)) =
            ((k : ℝ) / Real.exp 1) ^ k * (2 * (2 : ℝ) ^ ((k : ℝ) / 2)) := by
          rw [mul_pow, mul_assoc]
          congr 1
          rw [← Real.rpow_natCast ((2 : ℝ) ^ ((k : ℝ) / 2)) k,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), h_choose2]
          have hexp : (k : ℝ) / 2 * (k : ℝ) + (1 - (k : ℝ) * ((k : ℝ) - 1) / 2) =
              1 + (k : ℝ) / 2 := by ring
          rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
        calc (n.choose k : ℝ) * (2 : ℝ) ^ (1 - (k.choose 2 : ℝ))
            ≤ ((n : ℝ) ^ k / (k ! : ℝ)) * (2 : ℝ) ^ (1 - (k.choose 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right h_choose_le (by positivity)
          _ ≤ (A ^ k / (k ! : ℝ)) * (2 : ℝ) ^ (1 - (k.choose 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hpow_le (by positivity)) (by positivity)
          _ = (A ^ k * (2 : ℝ) ^ (1 - (k.choose 2 : ℝ))) / (k ! : ℝ) := by ring
          _ = (((k : ℝ) / Real.exp 1) ^ k * (2 * (2 : ℝ) ^ ((k : ℝ) / 2))) / (k ! : ℝ) := by
              rw [hApow]
          _ ≤ (((k : ℝ) / Real.exp 1) ^ k * (2 * (2 : ℝ) ^ ((k : ℝ) / 2))) /
              (((k : ℝ) / Real.exp 1) ^ k) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) h_fact
          _ = 2 * (2 : ℝ) ^ ((k : ℝ) / 2) := by
              have hke_pos : (0 : ℝ) < ((k : ℝ) / Real.exp 1) ^ k := by positivity
              field_simp
      have h_alg : (1 - (Real.exp 1 / ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2)) +
            2 * Real.exp 1 / (k : ℝ))) * A =
          A - 1 - 2 * (2 : ℝ) ^ ((k : ℝ) / 2) := by
        have h1 : (2 : ℝ) ^ ((k : ℝ) / 2) ≠ 0 := by positivity
        simp only [A]
        field_simp
        ring
      have h_step := sub_choose_mul_two_rpow_lt_cliqueRamsey hk_ge n
      linarith

end DiagonalAlteration

/-! ### 3. Off-Diagonal `R(4, k)` Alteration Lower Bound -/

section OffDiagonalFour

private lemma sum_prod_bool {α : Type*} [Fintype α] [DecidableEq α] (g : α → Bool → ℝ) :
    ∑ f : α → Bool, ∏ a : α, g a (f a) = ∏ a : α, (g a true + g a false) := by
  rw [← Fintype.prod_sum]
  congr 1; ext a
  exact Fintype.sum_bool (g a)

private lemma card_orderedPairs_subset {n : ℕ} (S : Finset (Fin n)) :
    (Finset.univ.filter fun e : { uv : Fin n × Fin n // uv.1 < uv.2 } ↦
      e.val.1 ∈ S ∧ e.val.2 ∈ S).card = S.card.choose 2 := by
  rw [← Finset.card_powersetCard 2 S]
  apply Finset.card_bij (fun e _ ↦ {e.val.1, e.val.2})
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    rw [Finset.mem_powersetCard]
    refine ⟨fun v hv ↦ ?_, Finset.card_pair e.property.ne⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    exacts [he.1, he.2]
  · intro e₁ _ e₂ _ heq
    apply Subtype.ext
    apply Prod.ext
    · have h1 : e₁.val.1 ∈ ({e₂.val.1, e₂.val.2} : Finset (Fin n)) := by rw [← heq]; simp
      have h2 : e₁.val.2 ∈ ({e₂.val.1, e₂.val.2} : Finset (Fin n)) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1 | h1
      · exact h1
      · rcases h2 with h2 | h2
        · exact absurd (e₁.property.trans_le (h2 ▸ e₂.property.le)) (not_lt_of_ge h1.ge)
        · exact absurd (h1.trans h2.symm) e₁.property.ne
    · have h1 : e₁.val.1 ∈ ({e₂.val.1, e₂.val.2} : Finset (Fin n)) := by rw [← heq]; simp
      have h2 : e₁.val.2 ∈ ({e₂.val.1, e₂.val.2} : Finset (Fin n)) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h2 with h2 | h2
      · rcases h1 with h1 | h1
        · exact absurd (h1.trans h2.symm) e₁.property.ne
        · exact absurd (e₁.property.trans_le (h2 ▸ e₂.property.le)) (not_lt_of_ge h1.ge)
      · exact h2
  · intro t ht
    rw [Finset.mem_powersetCard, Finset.card_eq_two] at ht
    rcases ht.2 with ⟨u, v, huv, rfl⟩
    have hu : u ∈ S := ht.1 (by simp)
    have hv : v ∈ S := ht.1 (by simp)
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · exact ⟨⟨(u, v), hlt⟩, by simp [hu, hv], rfl⟩
    · exact ⟨⟨(v, u), hgt⟩, by simp [hu, hv], Finset.pair_comm v u⟩

private lemma sum_bernoulli_bool_const {T : Type*} [Fintype T] [DecidableEq T] (p : ℝ)
    (A : Finset T) (b₀ : Bool) :
    ∑ f : T → Bool, (if ∀ e ∈ A, f e = b₀ then (∏ e : T, if f e then p else 1 - p) else 0) =
      (if b₀ then p else 1 - p) ^ A.card := by
  have hpoint : ∀ f : T → Bool,
      (if ∀ e ∈ A, f e = b₀ then (∏ e : T, if f e then p else 1 - p) else 0) =
        ∏ e : T, if e ∈ A then (if f e = b₀ then (if f e then p else 1 - p) else 0)
                 else (if f e then p else 1 - p) := by
    intro f
    by_cases hf : ∀ e ∈ A, f e = b₀
    · rw [ite_eq_left hf]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      by_cases he : e ∈ A
      · simp [he, hf e he]
      · simp [he]
    · rw [ite_eq_right hf]
      push Not at hf
      rcases hf with ⟨e₀, he₀A, he₀⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ e₀) (by simp [he₀A, he₀])
  calc ∑ f : T → Bool, (if ∀ e ∈ A, f e = b₀ then (∏ e : T, if f e then p else 1 - p) else 0)
      = ∏ e : T, if e ∈ A then (if b₀ then p else 1 - p) else 1 := by
        simp_rw [hpoint]
        rw [sum_prod_bool (fun (e : T) (b : Bool) ↦
          if e ∈ A then (if b = b₀ then (if b then p else 1 - p) else 0)
          else (if b then p else 1 - p))]
        refine Finset.prod_congr rfl fun e _ ↦ ?_
        by_cases he : e ∈ A <;> cases b₀ <;> simp [he]
    _ = (if b₀ then p else 1 - p) ^ A.card := by
        rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

private lemma half_lt_cliqueRamsey_four_of_good_coloring {n k : ℕ} (hn : 0 < n)
    (f₀ : { uv : Fin n × Fin n // uv.1 < uv.2 } → Bool)
    (hIk_zero : ((Finset.univ.powersetCard k).filter fun S : Finset (Fin n) ↦
      ∀ e ∈ Finset.univ.filter (fun e : { uv : Fin n × Fin n // uv.1 < uv.2 } ↦
        e.val.1 ∈ S ∧ e.val.2 ∈ S), f₀ e = false).card = 0)
    (hC4_lt : (((Finset.univ.powersetCard 4).filter fun S : Finset (Fin n) ↦
      ∀ e ∈ Finset.univ.filter (fun e : { uv : Fin n × Fin n // uv.1 < uv.2 } ↦
        e.val.1 ∈ S ∧ e.val.2 ∈ S), f₀ e = true).card : ℝ) < (n : ℝ) / 2) :
    (n : ℝ) / 2 < (cliqueRamsey 4 k : ℝ) := by
  classical
  let T : Type := { uv : Fin n × Fin n // uv.1 < uv.2 }
  let E : Finset (Fin n) → Finset T :=
    fun S ↦ Finset.univ.filter (fun e : T ↦ e.val.1 ∈ S ∧ e.val.2 ∈ S)
  let C4 : Finset (Finset (Fin n)) :=
    (Finset.univ.powersetCard 4).filter (fun S ↦ ∀ e ∈ E S, f₀ e = true)
  let Ik : Finset (Finset (Fin n)) :=
    (Finset.univ.powersetCard k).filter (fun S ↦ ∀ e ∈ E S, f₀ e = false)
  let G₀ : SimpleGraph (Fin n) :=
    { Adj := fun u v ↦
        (∃ h : u < v, f₀ ⟨(u, v), h⟩ = true) ∨ (∃ h : v < u, f₀ ⟨(v, u), h⟩ = true)
      symm := ⟨fun _ _ h ↦ h.elim Or.inr Or.inl⟩
      loopless := ⟨fun u h ↦ h.elim (fun ⟨h, _⟩ ↦ lt_irrefl u h) (fun ⟨h, _⟩ ↦ lt_irrefl u h)⟩ }
  have hG₀_clique_mem : ∀ S : Finset (Fin n), G₀.IsNClique 4 S → S ∈ C4 := by
    intro S hS
    rw [isNClique_iff] at hS
    simp only [C4, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ S, hS.2⟩, fun e he ↦ ?_⟩
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases hS.1 he.1 he.2 e.property.ne with ⟨_, htrue⟩ | ⟨hvu, _⟩
    · exact htrue
    · exact absurd (e.property.trans hvu) (lt_irrefl _)
  have hG₀_compl_free : G₀ᶜ.CliqueFree k := by
    intro S hS
    rw [isNClique_iff] at hS
    have hmem : S ∈ Ik := by
      simp only [Ik, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ S, hS.2⟩, fun e he ↦ ?_⟩
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at he
      have hadj : G₀ᶜ.Adj e.val.1 e.val.2 := hS.1 he.1 he.2 e.property.ne
      rw [compl_adj] at hadj
      cases hf : f₀ e
      · rfl
      · exact (hadj.2 (Or.inl ⟨e.property, hf⟩)).elim
    have hpos : 0 < Ik.card := Finset.card_pos.mpr ⟨S, hmem⟩
    have hIk0 : Ik.card = 0 := hIk_zero
    omega
  have hC4_nonempty_el : ∀ S ∈ C4, S.Nonempty := fun S hS ↦
    Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2]; omega)
  let pickV : Finset (Fin n) → Fin n :=
    fun S ↦ if h : S.Nonempty then h.choose else ⟨0, hn⟩
  let D : Finset (Fin n) := C4.image pickV
  let V' : Finset (Fin n) := Finset.univ \ D
  have hD_card : D.card ≤ C4.card := Finset.card_image_le
  have hV'_card_add : n ≤ V'.card + D.card := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D)
    change V'.card + D.card = Finset.univ.card at h
    rw [Finset.card_univ, Fintype.card_fin] at h
    omega
  set m : ℕ := V'.card
  have hV'_gt : (n : ℝ) / 2 < (m : ℝ) := by
    have hle : (n : ℝ) ≤ (m : ℝ) + (C4.card : ℝ) := by
      exact_mod_cast (show n ≤ m + C4.card by omega)
    linarith
  let emb : Fin m ↪ Fin n := (V'.orderEmbOfFin rfl).toEmbedding
  let G' : SimpleGraph (Fin m) := G₀.comap emb
  have hG'_free4 : G'.CliqueFree 4 := by
    intro C hC
    rw [isNClique_iff] at hC
    have hmap_clique : G₀.IsNClique 4 (C.map emb) := by
      rw [isNClique_iff, Finset.card_map]
      refine ⟨fun x hx y hy hxy ↦ ?_, hC.2⟩
      rw [Finset.mem_coe, Finset.mem_map] at hx hy
      rcases hx with ⟨u, hu, rfl⟩
      rcases hy with ⟨v, hv, rfl⟩
      exact hC.1 hu hv (fun huv ↦ hxy (congrArg emb huv))
    have hmemC4 : C.map emb ∈ C4 := hG₀_clique_mem (C.map emb) hmap_clique
    have hne : (C.map emb).Nonempty := hC4_nonempty_el (C.map emb) hmemC4
    have hpick_mem_S : pickV (C.map emb) ∈ C.map emb := by
      dsimp [pickV]; rw [dite_eq_left hne]; exact hne.choose_spec
    have hpick_mem_D : pickV (C.map emb) ∈ D := Finset.mem_image_of_mem pickV hmemC4
    rcases Finset.mem_map.mp hpick_mem_S with ⟨u, _, hu_eq⟩
    have hu_in_V' : emb u ∈ V' := Finset.orderEmbOfFin_mem V' rfl u
    rw [hu_eq] at hu_in_V'
    exact (Finset.mem_sdiff.mp hu_in_V').2 hpick_mem_D
  have hG'_compl_free : G'ᶜ.CliqueFree k := by
    intro C hC
    rw [isNClique_iff] at hC
    refine hG₀_compl_free (C.map emb) ?_
    rw [isNClique_iff, Finset.card_map]
    refine ⟨fun x hx y hy hxy ↦ ?_, hC.2⟩
    rw [Finset.mem_coe, Finset.mem_map] at hx hy
    rcases hx with ⟨u, hu, rfl⟩
    rcases hy with ⟨v, hv, rfl⟩
    have hadj : G'ᶜ.Adj u v := hC.1 hu hv (fun huv ↦ hxy (congrArg emb huv))
    rw [compl_adj] at hadj ⊢
    exact ⟨hxy, hadj.2⟩
  have hm_lt : m < cliqueRamsey 4 k := by
    simpa only [Fintype.card_fin] using lt_cliqueRamsey_of_cliqueFree G' hG'_free4 hG'_compl_free
  have hm_cast : (m : ℝ) < (cliqueRamsey 4 k : ℝ) := by exact_mod_cast hm_lt
  linarith

private lemma half_lt_cliqueRamsey_four_of_expectation {n k : ℕ} {p : ℝ} (hn : 0 < n)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hbound : (2 / (n : ℝ)) * ((n.choose 4 : ℝ) * p ^ 6) +
      (n.choose k : ℝ) * (1 - p) ^ (k.choose 2) < 1) :
    (n : ℝ) / 2 < (cliqueRamsey 4 k : ℝ) := by
  classical
  have hn_pos_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let T : Type := { uv : Fin n × Fin n // uv.1 < uv.2 }
  let E : Finset (Fin n) → Finset T :=
    fun S ↦ Finset.univ.filter (fun e : T ↦ e.val.1 ∈ S ∧ e.val.2 ∈ S)
  let w : (T → Bool) → ℝ := fun f ↦ ∏ e : T, if f e then p else 1 - p
  have hw_nonneg : ∀ f : T → Bool, 0 ≤ w f := fun f ↦
    Finset.prod_nonneg fun e _ ↦ by split_ifs <;> linarith
  have hsum_w : ∑ f : T → Bool, w f = 1 := by
    dsimp [w]
    rw [sum_prod_bool (fun _ b ↦ if b then p else 1 - p)]
    simp
  let P4 : Finset (Finset (Fin n)) := Finset.univ.powersetCard 4
  let Pk : Finset (Finset (Fin n)) := Finset.univ.powersetCard k
  let C4 : (T → Bool) → Finset (Finset (Fin n)) :=
    fun f ↦ P4.filter (fun S ↦ ∀ e ∈ E S, f e = true)
  let Ik : (T → Bool) → Finset (Finset (Fin n)) :=
    fun f ↦ Pk.filter (fun S ↦ ∀ e ∈ E S, f e = false)
  have hcard_as_sum : ∀ (P : Finset (Finset (Fin n))) (b₀ : Bool) (f : T → Bool),
      w f * ((P.filter (fun S ↦ ∀ e ∈ E S, f e = b₀)).card : ℝ) =
        ∑ S ∈ P, if ∀ e ∈ E S, f e = b₀ then w f else 0 := by
    intro P b₀ f
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases h : ∀ e ∈ E S, f e = b₀ <;> simp [h]
  have hExp_C4 : ∑ f : T → Bool, w f * ((C4 f).card : ℝ) = (n.choose 4 : ℝ) * p ^ 6 := by
    dsimp [C4]
    simp_rw [hcard_as_sum P4 true]
    rw [Finset.sum_comm]
    have hterm : ∀ S ∈ P4,
        ∑ f : T → Bool, (if ∀ e ∈ E S, f e = true then w f else 0) = p ^ 6 := by
      intro S hS
      rw [sum_bernoulli_bool_const p (E S) true, card_orderedPairs_subset S,
        (Finset.mem_powersetCard.mp hS).2]
      rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    congr 1
    simp [P4, Finset.card_powersetCard]
  have hExp_Ik : ∑ f : T → Bool, w f * ((Ik f).card : ℝ) =
      (n.choose k : ℝ) * (1 - p) ^ (k.choose 2) := by
    dsimp [Ik]
    simp_rw [hcard_as_sum Pk false]
    rw [Finset.sum_comm]
    have hterm : ∀ S ∈ Pk,
        ∑ f : T → Bool, (if ∀ e ∈ E S, f e = false then w f else 0) =
          (1 - p) ^ (k.choose 2) := by
      intro S hS
      rw [sum_bernoulli_bool_const p (E S) false, card_orderedPairs_subset S,
        (Finset.mem_powersetCard.mp hS).2]
      rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    congr 1
    simp [Pk, Finset.card_powersetCard]
  have hsum_combined : ∑ f : T → Bool,
      w f * ((2 / (n : ℝ)) * ((C4 f).card : ℝ) + ((Ik f).card : ℝ)) <
        ∑ f : T → Bool, w f := by
    have hsplit : ∑ f : T → Bool,
        w f * ((2 / (n : ℝ)) * ((C4 f).card : ℝ) + ((Ik f).card : ℝ)) =
          (2 / (n : ℝ)) * (∑ f : T → Bool, w f * ((C4 f).card : ℝ)) +
            (∑ f : T → Bool, w f * ((Ik f).card : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun f _ ↦ by ring
    rw [hsplit, hExp_C4, hExp_Ik, hsum_w]
    exact hbound
  obtain ⟨f₀, _, hf₀⟩ : ∃ f ∈ (Finset.univ : Finset (T → Bool)),
      (2 / (n : ℝ)) * ((C4 f).card : ℝ) + ((Ik f).card : ℝ) < 1 := by
    by_contra! hall
    have hge : ∑ f : T → Bool, w f ≤
        ∑ f : T → Bool, w f * ((2 / (n : ℝ)) * ((C4 f).card : ℝ) + ((Ik f).card : ℝ)) :=
      Finset.sum_le_sum fun f hf ↦ by
        have := mul_le_mul_of_nonneg_left (hall f hf) (hw_nonneg f)
        linarith
    linarith
  have hIk_zero : (Ik f₀).card = 0 := by
    have hnn : (0 : ℝ) ≤ (2 / (n : ℝ)) * ((C4 f₀).card : ℝ) := by positivity
    have hlt1 : ((Ik f₀).card : ℝ) < 1 := by linarith
    have hlt1_nat : (Ik f₀).card < 1 := by exact_mod_cast hlt1
    omega
  have hC4_lt : ((C4 f₀).card : ℝ) < (n : ℝ) / 2 := by
    have hnn : (0 : ℝ) ≤ ((Ik f₀).card : ℝ) := by positivity
    have hlt1 : (2 / (n : ℝ)) * ((C4 f₀).card : ℝ) < 1 := by linarith
    rw [div_mul_eq_mul_div, div_lt_one hn_pos_real] at hlt1
    linarith
  exact half_lt_cliqueRamsey_four_of_good_coloring hn f₀ hIk_zero hC4_lt

private lemma choose_mul_one_sub_pow_le_half_pow {n k : ℕ} {p : ℝ} (hk4 : 4 ≤ k)
    (hlog : (16 : ℝ) ≤ Real.log k) (hp_le_one : p ≤ 1)
    (hn_le : (n : ℝ) ≤ ((k : ℝ) / (4 * Real.log k)) ^ 2)
    (hp_ge : 4 * Real.log k / (k : ℝ) ≤ p) :
    (n.choose k : ℝ) * (1 - p) ^ (k.choose 2) ≤ (1 / 2 : ℝ) ^ k := by
  set L : ℝ := Real.log k
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hexp_L : Real.exp L = (k : ℝ) := Real.exp_log hk_pos
  have hnat_choose : k ! * n.choose k ≤ n ^ k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n k
  have hfac_pos : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hchoose_le : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k ! : ℝ) := by
    rw [le_div_iff₀ hfac_pos]
    have hcast : ((k ! * n.choose k : ℕ) : ℝ) ≤ ((n ^ k : ℕ) : ℝ) := Nat.cast_le.mpr hnat_choose
    push_cast at hcast
    linarith
  have hpow_fac : (k : ℝ) ^ k / (k ! : ℝ) ≤ Real.exp k :=
    Real.pow_div_factorial_le_exp (k : ℝ) hk_pos.le k
  have hchoose_stirling : (n.choose k : ℝ) ≤ ((n : ℝ) / (k : ℝ) * Real.exp 1) ^ k := by
    calc (n.choose k : ℝ)
        ≤ (n : ℝ) ^ k / (k ! : ℝ) := hchoose_le
      _ = ((n : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) ^ k / (k ! : ℝ)) := by rw [div_pow]; field_simp
      _ ≤ ((n : ℝ) / (k : ℝ)) ^ k * Real.exp k :=
          mul_le_mul_of_nonneg_left hpow_fac (by positivity)
      _ = ((n : ℝ) / (k : ℝ) * Real.exp 1) ^ k := by
          rw [mul_pow, ← Real.exp_natCast_mul, mul_one]
  have h1mp : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  have h1mp_pow : (1 - p) ^ (k.choose 2) ≤ Real.exp (-p * (k.choose 2 : ℝ)) := by
    calc (1 - p) ^ (k.choose 2)
        ≤ (Real.exp (-p)) ^ (k.choose 2) :=
          pow_le_pow_left₀ (sub_nonneg.mpr hp_le_one) h1mp (k.choose 2)
      _ = Real.exp (-p * (k.choose 2 : ℝ)) := by rw [← Real.exp_natCast_mul]; ring_nf
  have hc2 : (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    have hdesc := Nat.descFactorial_eq_factorial_mul_choose k 2
    have hfac2 : Nat.factorial 2 = 2 := by decide
    rw [hfac2, Nat.descFactorial_succ, Nat.descFactorial_one] at hdesc
    have hk1 : (1 : ℕ) ≤ k := by omega
    have hnat_eq : 2 * k.choose 2 = k * (k - 1) := by linarith
    have hcast : ((2 * k.choose 2 : ℕ) : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := congrArg Nat.cast hnat_eq
    push_cast [Nat.cast_sub hk1] at hcast
    linarith
  set Z : ℝ := (n : ℝ) / (k : ℝ) * Real.exp (1 - p * ((k : ℝ) - 1) / 2)
  have hprod_eq_Zk : ((n : ℝ) / (k : ℝ) * Real.exp 1) ^ k *
      Real.exp (-p * (k.choose 2 : ℝ)) = Z ^ k := by
    dsimp [Z]
    rw [mul_pow, mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, hc2]
    have hring : (k : ℝ) * 1 + -p * ((k : ℝ) * ((k : ℝ) - 1) / 2) =
        (k : ℝ) * (1 - p * ((k : ℝ) - 1) / 2) := by ring
    rw [mul_assoc, ← Real.exp_add, hring]
  have hZ_nonneg : 0 ≤ Z := by positivity
  have hZ_le_half : Z ≤ 1 / 2 := by
    have hk1_ge : (3 / 4 : ℝ) * (k : ℝ) ≤ (k : ℝ) - 1 := by
      have : (4 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk4
      linarith
    have hexponent_ge : (3 / 2 : ℝ) * L ≤ p * ((k : ℝ) - 1) / 2 := by
      have hp_nonneg : 0 ≤ p := le_trans (div_nonneg (by linarith) hk_pos.le) hp_ge
      have hmul : (4 * L / (k : ℝ)) * ((3 / 4 : ℝ) * (k : ℝ)) ≤ p * ((k : ℝ) - 1) :=
        mul_le_mul hp_ge hk1_ge (by positivity) hp_nonneg
      have hsimp : (4 * L / (k : ℝ)) * ((3 / 4 : ℝ) * (k : ℝ)) = 3 * L := by field_simp
      rw [hsimp] at hmul
      linarith
    have hexp_bound : Real.exp (1 - p * ((k : ℝ) - 1) / 2) ≤ (k : ℝ)⁻¹ * Real.exp (-1) := by
      have hle : 1 - p * ((k : ℝ) - 1) / 2 ≤ -L + -1 := by linarith
      calc Real.exp (1 - p * ((k : ℝ) - 1) / 2)
          ≤ Real.exp (-L + -1) := Real.exp_le_exp.mpr hle
        _ = Real.exp (-L) * Real.exp (-1) := Real.exp_add (-L) (-1)
        _ = (k : ℝ)⁻¹ * Real.exp (-1) := by rw [Real.exp_neg, hexp_L]
    have hnk_le_k : (n : ℝ) / (k : ℝ) ≤ (k : ℝ) := by
      rw [div_le_iff₀ hk_pos]
      have hL2_ge_1 : 1 ≤ 16 * L ^ 2 := by nlinarith
      have hx_le_k2 : ((k : ℝ) / (4 * L)) ^ 2 ≤ (k : ℝ) ^ 2 := by
        rw [div_pow, div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    have hexp_neg1_le : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      linarith
    calc Z = (n : ℝ) / (k : ℝ) * Real.exp (1 - p * ((k : ℝ) - 1) / 2) := rfl
      _ ≤ (k : ℝ) * ((k : ℝ)⁻¹ * Real.exp (-1)) :=
          mul_le_mul hnk_le_k hexp_bound (by positivity) (by positivity)
      _ = Real.exp (-1) := by field_simp
      _ ≤ 1 / 2 := hexp_neg1_le
  calc (n.choose k : ℝ) * (1 - p) ^ (k.choose 2)
      ≤ ((n : ℝ) / (k : ℝ) * Real.exp 1) ^ k * Real.exp (-p * (k.choose 2 : ℝ)) :=
        mul_le_mul hchoose_stirling h1mp_pow (pow_nonneg (sub_nonneg.mpr hp_le_one) _)
          (by positivity)
    _ = Z ^ k := hprod_eq_Zk
    _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ hZ_nonneg hZ_le_half k

/-- **Off-diagonal `R(4, k)` alteration lower bound (explicit constant)**: for all sufficiently
large `k`, `(1 / 64) * (k / ln k) ^ 2 ≤ cliqueRamsey 4 k`. -/
theorem eventually_le_cliqueRamsey_four :
    ∀ᶠ k : ℕ in atTop,
      (1 / 64 : ℝ) * ((k : ℝ) / Real.log (k : ℝ)) ^ 2 ≤ (cliqueRamsey 4 k : ℝ) := by
  have hlog_ev : ∀ᶠ k : ℕ in atTop, (16 : ℝ) ≤ Real.log k :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 16)
  filter_upwards [eventually_ge_atTop 4, hlog_ev] with k hk4 hlog
  set L : ℝ := Real.log k
  have hL_pos : 0 < L := by linarith
  have hk_pos_nat : 0 < k := by omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos_nat
  have hexp_L : Real.exp L = (k : ℝ) := Real.exp_log hk_pos
  have hquad_exp : 1 + L + L ^ 2 / 2 ≤ (k : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg hL_pos.le 3
    rw [hexp_L] at hsum
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_succ,
      Nat.mul_one] at hsum
    norm_num at hsum
    linarith
  have hk_ge_8L : 8 * L ≤ (k : ℝ) := by nlinarith
  have hdiv_ge_2 : 2 ≤ (k : ℝ) / (4 * L) := by rw [le_div_iff₀ (by positivity)]; linarith
  set x : ℝ := ((k : ℝ) / (4 * L)) ^ 2
  have hx_ge_4 : 4 ≤ x := by nlinarith
  have hx_nonneg : 0 ≤ x := by positivity
  set n : ℕ := ⌊x⌋₊
  have hn_le_x : (n : ℝ) ≤ x := Nat.floor_le hx_nonneg
  have hx_lt_n1 : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hn_ge_half_x : x / 2 ≤ (n : ℝ) := by linarith
  have hn_pos_real : (0 : ℝ) < n := by linarith
  have hn_pos : 0 < n := Nat.cast_pos.mp hn_pos_real
  set p : ℝ := (Real.sqrt n)⁻¹
  have hp_pos : 0 < p := inv_pos.mpr (Real.sqrt_pos.mpr hn_pos_real)
  have hsqrt_le : Real.sqrt n ≤ (k : ℝ) / (4 * L) := by
    rw [Real.sqrt_le_iff]; exact ⟨by positivity, hn_le_x⟩
  have hp_ge_one_div_n : 1 ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) hn_pos_real.le]; linarith
  have hp_le_one : p ≤ 1 := inv_le_one_of_one_le₀ hp_ge_one_div_n
  have hp2 : p ^ 2 = ((n : ℝ))⁻¹ := by dsimp [p]; rw [inv_pow, Real.sq_sqrt hn_pos_real.le]
  have hp_ge : 4 * L / (k : ℝ) ≤ p := by
    dsimp [p]
    rw [div_le_iff₀ hk_pos]
    have hmul : 4 * L * Real.sqrt n ≤ 4 * L * ((k : ℝ) / (4 * L)) :=
      mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    have hsimp : 4 * L * ((k : ℝ) / (4 * L)) = (k : ℝ) := by field_simp
    rw [hsimp] at hmul
    have hp_mul : (Real.sqrt n)⁻¹ * (4 * L * Real.sqrt n) = 4 * L := by field_simp
    rw [← hp_mul]
    exact mul_le_mul_of_nonneg_left hmul (by positivity)
  have hchoose4_bound : (n.choose 4 : ℝ) * p ^ 6 ≤ (n : ℝ) / 24 := by
    have hnat : 24 * n.choose 4 ≤ n ^ 4 := by
      have h1 := Nat.descFactorial_eq_factorial_mul_choose n 4
      have h2 := Nat.descFactorial_le_pow n 4
      have hfac4 : Nat.factorial 4 = 24 := by decide
      rw [hfac4] at h1; omega
    have hreal : (n.choose 4 : ℝ) ≤ (n : ℝ) ^ 4 / 24 := by
      have hcast : ((24 * n.choose 4 : ℕ) : ℝ) ≤ ((n ^ 4 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      push_cast at hcast; linarith
    have hp6 : p ^ 6 = ((n : ℝ) ^ 3)⁻¹ := by
      have : p ^ 6 = (p ^ 2) ^ 3 := by ring
      rw [this, hp2, inv_pow]
    calc (n.choose 4 : ℝ) * p ^ 6
        ≤ ((n : ℝ) ^ 4 / 24) * ((n : ℝ) ^ 3)⁻¹ := by
          rw [hp6]; exact mul_le_mul_of_nonneg_right hreal (by positivity)
      _ = (n : ℝ) / 24 := by field_simp
  have hIk_bound : (n.choose k : ℝ) * (1 - p) ^ (k.choose 2) ≤ (1 / 2 : ℝ) ^ k :=
    choose_mul_one_sub_pow_le_half_pow hk4 hlog hp_le_one hn_le_x hp_ge
  have hbound_sum :
      (2 / (n : ℝ)) * ((n.choose 4 : ℝ) * p ^ 6) + (n.choose k : ℝ) * (1 - p) ^ (k.choose 2) <
        1 := by
    have h1 : (2 / (n : ℝ)) * ((n.choose 4 : ℝ) * p ^ 6) ≤ 1 / 12 := by
      have := mul_le_mul_of_nonneg_left hchoose4_bound (show (0 : ℝ) ≤ 2 / (n : ℝ) by positivity)
      have hsimp : (2 / (n : ℝ)) * ((n : ℝ) / 24) = 1 / 12 := by
        rw [div_mul_div_cancel₀ hn_pos_real.ne']; norm_num
      linarith
    have h2 : (1 / 2 : ℝ) ^ k ≤ 1 / 16 := by
      calc (1 / 2 : ℝ) ^ k
          ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk4
        _ = 1 / 16 := by norm_num
    linarith
  have hR_gt := half_lt_cliqueRamsey_four_of_expectation hn_pos hp_pos.le hp_le_one hbound_sum
  have hfinal_x : (1 / 64 : ℝ) * ((k : ℝ) / L) ^ 2 = x / 4 := by dsimp [x]; ring
  linarith

/-- **Off-diagonal `R(4, k)` asymptotic lower bound**: there exists `c > 0` such that
`c * (k / ln k) ^ 2 ≤ cliqueRamsey 4 k` for all sufficiently large `k`. -/
theorem exists_const_eventually_le_cliqueRamsey_four :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
      c * ((k : ℝ) / Real.log (k : ℝ)) ^ 2 ≤ (cliqueRamsey 4 k : ℝ) :=
  ⟨1 / 64, by norm_num, eventually_le_cliqueRamsey_four⟩

end OffDiagonalFour

end SimpleGraph
