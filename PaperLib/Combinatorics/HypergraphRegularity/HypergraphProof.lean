module

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import TauCeti.Combinatorics.Hypergraph.HomDensity

import PaperLib.Combinatorics.HypergraphRegularity.LoebRemoval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reduction of `r`-Uniform Hypergraph Removal (`2 ≤ r`) to Partite Removal

This module reduces the general `r`-uniform hypergraph removal lemma (`2 ≤ r`) to the finitary
`r`-uniform partite hypergraph removal lemma proved in `LoebRemoval`:

* Every finite `r`-uniform pattern `F` on `U` is transported along an equivalence
  `eU : Fin k ≃ U` (`k = Fintype.card U`) to a family `E_F` of `r`-subsets of `Fin k`.
* Every finite `r`-uniform host hypergraph `H` on `V` (`N = Fintype.card V`) is blown up to a
  `k`-partite `r`-uniform hypergraph `H_p` on `Fin k × Fin N` whose partite hyperedges on `S ∈ E_F`
  are all tuples `u : S → Fin N` whose vertex image in `V` belongs to `H.edges`.
* Non-injective tuples `x : Fin k → Fin N` contribute at most `k ^ 2 * N ^ (k - 1)` partite copies,
  which is absorbed into `(δ_p / 2) * N ^ k` for `N ≥ N₀`, while small hosts `N < N₀` have zero
  injective homomorphisms and are already `F`-free.
* Deleting every host edge covered by any removed partite edge removes at most `ε * N ^ r` host
  edges and eliminates all embeddings of `F`.

## Main declarations

* `TauCeti.UniformHypergraph.hypergraph_removal_ge_two`: the `r`-uniform hypergraph removal lemma
  for all `2 ≤ r`.
-/

open Finset

namespace TauCeti.UniformHypergraph

/-! ### Counting non-injective tuples -/

private lemma card_noninj_fun_le (k N : ℕ) :
    #(Finset.univ.filter fun x : Fin k → Fin N ↦ ¬ Function.Injective x) ≤
      k ^ 2 * N ^ (k - 1) := by
  classical
  let badPair : Fin k × Fin k → Finset (Fin k → Fin N) := fun p ↦
    Finset.univ.filter fun x : Fin k → Fin N ↦ x p.1 = x p.2
  have hsub : (Finset.univ.filter fun x : Fin k → Fin N ↦ ¬ Function.Injective x) ⊆
      ((Finset.univ : Finset (Fin k × Fin k)).filter fun p ↦ p.1 ≠ p.2).biUnion badPair := by
    intro x hx
    have hnot : ¬ Function.Injective x := (Finset.mem_filter.mp hx).2
    unfold Function.Injective at hnot
    push Not at hnot
    rcases hnot with ⟨i, j, heq, hne⟩
    exact Finset.mem_biUnion.mpr
      ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
  have hpair_card : ∀ p : Fin k × Fin k, p.1 ≠ p.2 → #(badPair p) = N ^ (k - 1) := by
    rintro ⟨i, j⟩ hij
    let J : Finset (Fin k) := Finset.univ.erase j
    have hbij : #(badPair (i, j)) = #(Finset.univ : Finset (J → Fin N)) := by
      refine Finset.card_bij (fun x _ (t : J) ↦ x t.val) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro x₁ hx₁ x₂ hx₂ hEq
        have heq₁ : x₁ i = x₁ j := (Finset.mem_filter.mp hx₁).2
        have heq₂ : x₂ i = x₂ j := (Finset.mem_filter.mp hx₂).2
        funext t
        by_cases ht : t = j
        · subst ht
          rw [← heq₁, ← heq₂]
          have hi : i ∈ J := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
          exact congrFun hEq ⟨i, hi⟩
        · have ht' : t ∈ J := Finset.mem_erase.mpr ⟨ht, Finset.mem_univ t⟩
          exact congrFun hEq ⟨t, ht'⟩
      · intro g _
        have hi : i ∈ J := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
        let x : Fin k → Fin N := fun t ↦
          if h : t = j then g ⟨i, hi⟩
          else g ⟨t, Finset.mem_erase.mpr ⟨h, Finset.mem_univ t⟩⟩
        refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simp [x, hij]
        · funext ⟨t, ht⟩
          have hne : t ≠ j := (Finset.mem_erase.mp ht).1
          simp [x, hne]
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  have hle_sum : #(Finset.univ.filter fun x : Fin k → Fin N ↦ ¬ Function.Injective x) ≤
      ∑ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 ≠ p.2), #(badPair p) :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hsum_eq :
      ∑ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 ≠ p.2), #(badPair p) =
        #((Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 ≠ p.2)) * N ^ (k - 1) := by
    rw [Finset.sum_congr rfl fun p hp ↦ hpair_card p (Finset.mem_filter.mp hp).2,
      Finset.sum_const, smul_eq_mul]
  have hcard_pairs :
      #((Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 ≠ p.2)) ≤ k ^ 2 := by
    have h1 := Finset.card_filter_le (Finset.univ : Finset (Fin k × Fin k)) (fun p ↦ p.1 ≠ p.2)
    simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq] using h1
  exact hle_sum.trans (hsum_eq ▸ Nat.mul_le_mul_right _ hcard_pairs)

/-! ### Main reduction theorem for `2 ≤ r` -/

/-- **`r`-Uniform Hypergraph Removal Lemma (`2 ≤ r`)**: for every nonempty `r`-uniform pattern
hypergraph `F` with `2 ≤ r` and every `ε > 0`, there exists `δ > 0` such that any `r`-uniform
host hypergraph `H` with at most `δ * |V| ^ |U|` injective homomorphisms from `F` can be made
`F`-free by deleting at most `ε * |V| ^ r` hyperedges. Proved by reduction to
`partite_hypergraph_removal`. -/
public theorem hypergraph_removal_ge_two.{u, w} {r : ℕ} (hr : 2 ≤ r)
    {U : Type w} [Fintype U]
    (F : UniformHypergraph r U) (hF : F.edges.Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph r V),
        (F.injHomCount H : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ Fintype.card U →
        ∃ H' : UniformHypergraph r V,
          H'.edges ⊆ H.edges ∧
          (#(H.edges \ H'.edges) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ r ∧
          ¬ F.Embeds H' := by
  classical
  let k : ℕ := Fintype.card U
  obtain ⟨e₀, he₀⟩ := hF
  have hk_ge_r : r ≤ k := by
    have hcard : #e₀ ≤ Fintype.card U := Finset.card_le_univ e₀
    rwa [F.edge_card e₀ he₀] at hcard
  have hk_pos : 1 ≤ k := by omega
  let eU : Fin k ≃ U := (Fintype.equivFin U).symm
  let E_F : Finset (Finset (Fin k)) := F.edges.image fun e ↦ e.image eU.symm
  have hEF_card : ∀ S ∈ E_F, #S = r := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨e, heF, rfl⟩
    rw [Finset.card_image_of_injective _ eU.symm.injective, F.edge_card e heF]
  have hEF_ne : E_F.Nonempty := ⟨e₀.image eU.symm, Finset.mem_image_of_mem _ he₀⟩
  obtain ⟨δp, hδp_pos, hpart⟩ := partite_hypergraph_removal hr E_F hEF_card hEF_ne hε
  let N₀ : ℕ := max 1 (Nat.ceil (2 * (k : ℝ) ^ 2 / δp) + 1)
  have hN₀_pos : 1 ≤ N₀ := le_max_left _ _
  have hN₀_real_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast hN₀_pos
  let δ : ℝ := min (δp / 2) (1 / (2 * (N₀ : ℝ) ^ k))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ_pos, fun {V} _ _ H hH ↦ ?_⟩
  let N : ℕ := Fintype.card V
  by_cases hsmall : N < N₀
  · have hcount_zero : F.injHomCount H = 0 := by
      by_contra hne
      have hge1 : (1 : ℝ) ≤ (F.injHomCount H : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
      have hN_le : (N : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hsmall.le
      have h1 : (F.injHomCount H : ℝ) ≤ (1 / (2 * (N₀ : ℝ) ^ k)) * (N : ℝ) ^ k :=
        hH.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
      have h2 : (1 / (2 * (N₀ : ℝ) ^ k)) * (N : ℝ) ^ k ≤ 1 / 2 := by
        calc (1 / (2 * (N₀ : ℝ) ^ k)) * (N : ℝ) ^ k
            ≤ (1 / (2 * (N₀ : ℝ) ^ k)) * (N₀ : ℝ) ^ k :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hN_le k)
                (by positivity)
          _ = 1 / 2 := by
              have hpow : (0 : ℝ) < (N₀ : ℝ) ^ k := by positivity
              field_simp [hpow.ne']
      linarith
    refine ⟨H, Finset.Subset.rfl, ?_, ?_⟩
    · simp only [Finset.sdiff_self, Finset.card_empty, Nat.cast_zero]
      positivity
    · intro hemb
      rcases embeds_iff.mp hemb with ⟨f, hf⟩
      rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
      have hpos : 0 < F.injHomCount H := by
        rw [injHomCount_def]
        exact Finset.card_pos.mpr ⟨⟨f, hinj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhom⟩⟩
      omega
  · push Not at hsmall
    have hN_pos : 0 < N := lt_of_lt_of_le (by omega) hsmall
    let eV : Fin N ≃ V := (Fintype.equivFin V).symm
    let Hp : ∀ S : Finset (Fin k), Finset (S → Fin N) := fun S ↦
      Finset.univ.filter fun u : S → Fin N ↦
        (Finset.univ.image fun i : S ↦ eV (u i)) ∈ H.edges
    let copies : Finset (Fin k → Fin N) :=
      Finset.univ.filter fun x : Fin k → Fin N ↦
        ∀ S ∈ E_F, (fun i : S ↦ x i.val) ∈ Hp S
    have hinj_le : #(copies.filter fun x ↦ Function.Injective x) ≤ F.injHomCount H := by
      by_cases hne : (copies.filter fun x ↦ Function.Injective x).Nonempty
      · rcases hne with ⟨x₀, hx₀⟩
        have hx₀_inj : Function.Injective x₀ := (Finset.mem_filter.mp hx₀).2
        let emb0 : U ↪ V := ⟨eV ∘ x₀ ∘ eU.symm, eV.injective.comp (hx₀_inj.comp eU.symm.injective)⟩
        rw [injHomCount_def]
        refine Finset.card_le_card_of_injOn
          (fun x ↦ if h : Function.Injective x then
            ⟨eV ∘ x ∘ eU.symm, eV.injective.comp (h.comp eU.symm.injective)⟩
          else emb0) ?_ ?_
        · intro x hx
          have hx_copy : x ∈ copies := (Finset.mem_filter.mp hx).1
          have hx_inj : Function.Injective x := (Finset.mem_filter.mp hx).2
          simp only [hx_inj, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
            true_and]
          rw [isHom_iff]
          intro e heF
          have hS_mem : e.image eU.symm ∈ E_F := Finset.mem_image_of_mem _ heF
          have hHp : (fun i : (e.image eU.symm) ↦ x i.val) ∈ Hp (e.image eU.symm) :=
            (Finset.mem_filter.mp hx_copy).2 (e.image eU.symm) hS_mem
          have himg_mem : (Finset.univ.image fun i : (e.image eU.symm) ↦ eV (x i.val)) ∈ H.edges :=
            (Finset.mem_filter.mp hHp).2
          have himg_eq : e.image (eV ∘ x ∘ eU.symm) =
              Finset.univ.image fun i : (e.image eU.symm) ↦ eV (x i.val) := by
            ext v
            simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply,
              Subtype.exists]
            constructor
            · rintro ⟨a, hae, rfl⟩
              exact ⟨eU.symm a, ⟨a, hae, rfl⟩, rfl⟩
            · rintro ⟨j, ⟨a, hae, rfl⟩, rfl⟩
              exact ⟨a, hae, rfl⟩
          simpa only [Function.Embedding.coeFn_mk, himg_eq] using himg_mem
        · intro x₁ hx₁ x₂ hx₂ hEq
          have h1 : Function.Injective x₁ := (Finset.mem_filter.mp hx₁).2
          have h2 : Function.Injective x₂ := (Finset.mem_filter.mp hx₂).2
          simp only [h1, h2, ↓reduceDIte] at hEq
          funext i
          have hval := DFunLike.congr_fun hEq (eU i)
          simp only [Function.Embedding.coeFn_mk, Function.comp_apply,
            Equiv.symm_apply_apply] at hval
          exact eV.injective hval
      · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
    have hcopies_le : (#copies : ℝ) ≤ δp * (N : ℝ) ^ k := by
      have hsplit : #copies = #(copies.filter fun x ↦ Function.Injective x) +
          #(copies.filter fun x ↦ ¬ Function.Injective x) :=
        (Finset.card_filter_add_card_filter_not (s := copies)
          (p := fun x ↦ Function.Injective x)).symm
      have hnoninj_sub : (copies.filter fun x ↦ ¬ Function.Injective x) ⊆
          Finset.univ.filter fun x : Fin k → Fin N ↦ ¬ Function.Injective x := fun x hx ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
      have hnoninj_le : #(copies.filter fun x ↦ ¬ Function.Injective x) ≤
          k ^ 2 * N ^ (k - 1) :=
        (Finset.card_le_card hnoninj_sub).trans (card_noninj_fun_le k N)
      have hreal1 : (#(copies.filter fun x ↦ Function.Injective x) : ℝ) ≤
          (δp / 2) * (N : ℝ) ^ k := by
        have h1 : (#(copies.filter fun x ↦ Function.Injective x) : ℝ) ≤
            (F.injHomCount H : ℝ) := by exact_mod_cast hinj_le
        have h2 : (F.injHomCount H : ℝ) ≤ (δp / 2) * (N : ℝ) ^ k :=
          hH.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
        exact h1.trans h2
      have hreal2 : (#(copies.filter fun x ↦ ¬ Function.Injective x) : ℝ) ≤
          (δp / 2) * (N : ℝ) ^ k := by
        have h1 : (#(copies.filter fun x ↦ ¬ Function.Injective x) : ℝ) ≤
            (k : ℝ) ^ 2 * (N : ℝ) ^ (k - 1) := by exact_mod_cast hnoninj_le
        have hN_ge : 2 * (k : ℝ) ^ 2 / δp ≤ (N : ℝ) := by
          have hc1 : 2 * (k : ℝ) ^ 2 / δp ≤ (Nat.ceil (2 * (k : ℝ) ^ 2 / δp) : ℝ) :=
            Nat.le_ceil _
          have hc2 : (Nat.ceil (2 * (k : ℝ) ^ 2 / δp) : ℝ) ≤ (N₀ : ℝ) := by
            have hle_nat : Nat.ceil (2 * (k : ℝ) ^ 2 / δp) ≤ N₀ :=
              (Nat.le_succ _).trans (le_max_right 1 _)
            exact_mod_cast hle_nat
          have hc3 : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsmall
          exact hc1.trans (hc2.trans hc3)
        have hkd : (k : ℝ) ^ 2 ≤ (δp / 2) * (N : ℝ) := by
          have hmul := (div_le_iff₀ hδp_pos).mp hN_ge
          linarith
        have hpow_eq : (N : ℝ) * (N : ℝ) ^ (k - 1) = (N : ℝ) ^ k := by
          rw [← pow_succ', Nat.sub_add_cancel hk_pos]
        calc (#(copies.filter fun x ↦ ¬ Function.Injective x) : ℝ)
            ≤ (k : ℝ) ^ 2 * (N : ℝ) ^ (k - 1) := h1
          _ ≤ ((δp / 2) * (N : ℝ)) * (N : ℝ) ^ (k - 1) :=
              mul_le_mul_of_nonneg_right hkd (by positivity)
          _ = (δp / 2) * ((N : ℝ) * (N : ℝ) ^ (k - 1)) := by ring
          _ = (δp / 2) * (N : ℝ) ^ k := by rw [hpow_eq]
      have hsplit_r : (#copies : ℝ) =
          (#(copies.filter fun x ↦ Function.Injective x) : ℝ) +
            (#(copies.filter fun x ↦ ¬ Function.Injective x) : ℝ) := by
        exact_mod_cast hsplit
      linarith
    have hcopies_le' : ∀ (dp : DecidablePred fun x : Fin k → Fin N ↦
        ∀ S ∈ E_F, (fun i : S ↦ x i.val) ∈ Hp S),
        (#(@Finset.filter _ _ dp Finset.univ) : ℝ) ≤ δp * (N : ℝ) ^ k := fun dp ↦ by
      have hfeq : @Finset.filter _ _ dp Finset.univ = copies := by
        ext x; simp only [copies, Finset.mem_filter]
      rwa [hfeq]
    obtain ⟨Hp', hHp'_sub, hHp'_del, hHp'_free⟩ := hpart N hN_pos Hp (hcopies_le' _)
    let badEdges : Finset (Finset V) :=
      E_F.biUnion fun S ↦
        (Hp S \ Hp' S).image fun u ↦ Finset.univ.image fun i : S ↦ eV (u i)
    let H' : UniformHypergraph r V :=
      { edges := H.edges \ badEdges
        edge_card := fun e he ↦ H.edge_card e (Finset.mem_sdiff.mp he).1 }
    refine ⟨H', Finset.sdiff_subset, ?_, ?_⟩
    · have hsdiff_sub : H.edges \ H'.edges ⊆ badEdges := by
        intro e he
        rcases Finset.mem_sdiff.mp he with ⟨heH, henotH'⟩
        by_contra hnotbad
        exact henotH' (Finset.mem_sdiff.mpr ⟨heH, hnotbad⟩)
      have hcard_le : #(H.edges \ H'.edges) ≤ ∑ S ∈ E_F, #(Hp S \ Hp' S) := by
        calc #(H.edges \ H'.edges)
            ≤ #badEdges := Finset.card_le_card hsdiff_sub
          _ ≤ ∑ S ∈ E_F, #((Hp S \ Hp' S).image fun u ↦
                Finset.univ.image fun i : S ↦ eV (u i)) := Finset.card_biUnion_le
          _ ≤ ∑ S ∈ E_F, #(Hp S \ Hp' S) :=
              Finset.sum_le_sum fun S _ ↦ Finset.card_image_le
      have hNpow_pos : (0 : ℝ) < (N : ℝ) ^ r := by positivity
      calc (#(H.edges \ H'.edges) : ℝ)
          ≤ (∑ S ∈ E_F, (#(Hp S \ Hp' S) : ℝ)) := by
              rw [← Nat.cast_sum]
              exact_mod_cast hcard_le
        _ = (∑ S ∈ E_F, (#(Hp S \ Hp' S) : ℝ) / (N : ℝ) ^ r) * (N : ℝ) ^ r := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun S _ ↦ (div_mul_cancel₀ _ hNpow_pos.ne').symm
        _ ≤ ε * (N : ℝ) ^ r := mul_le_mul_of_nonneg_right hHp'_del hNpow_pos.le
    · intro hemb
      rcases embeds_iff.mp hemb with ⟨f, hf⟩
      rcases isEmbed_iff.mp hf with ⟨_, hhom⟩
      let x : Fin k → Fin N := fun i ↦ eV.symm (f (eU i))
      refine hHp'_free x fun S hS ↦ ?_
      rcases Finset.mem_image.mp hS with ⟨e, heF, rfl⟩
      have himg_H' : e.image f ∈ H'.edges := (isHom_iff.mp hhom) e heF
      have himg_H : e.image f ∈ H.edges := (Finset.mem_sdiff.mp himg_H').1
      have himg_notbad : e.image f ∉ badEdges := (Finset.mem_sdiff.mp himg_H').2
      let u : (e.image eU.symm) → Fin N := fun i ↦ x i.val
      have himg_eq : (Finset.univ.image fun i : (e.image eU.symm) ↦ eV (u i)) = e.image f := by
        ext v
        simp only [Finset.mem_image, Finset.mem_univ, true_and, u, x, Equiv.apply_symm_apply,
          Subtype.exists]
        constructor
        · rintro ⟨j, ⟨a, hae, rfl⟩, rfl⟩
          exact ⟨a, hae, by simp⟩
        · rintro ⟨a, hae, rfl⟩
          exact ⟨eU.symm a, ⟨a, hae, rfl⟩, by simp⟩
      have hu_Hp : u ∈ Hp (e.image eU.symm) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rwa [himg_eq]
      by_contra hunot
      apply himg_notbad
      refine Finset.mem_biUnion.mpr ⟨e.image eU.symm, hS, ?_⟩
      refine Finset.mem_image.mpr ⟨u, Finset.mem_sdiff.mpr ⟨hu_Hp, hunot⟩, himg_eq⟩

end TauCeti.UniformHypergraph
