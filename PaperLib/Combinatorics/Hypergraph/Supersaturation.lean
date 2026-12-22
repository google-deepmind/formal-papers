module

public import PaperLib.Combinatorics.Hypergraph.Blowup

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erdős–Simonovits Supersaturation, Blow-Up Invariance, and Minimum-Degree Reduction

Quantitative hypergraph supersaturation, blow-up and homomorphism-quotient invariance of Turán
density, linear-size one-vertex blow-up supersaturation, and minimum-degree reduction for Turán
density upper bounds over `TauCeti.UniformHypergraph`:

1. **Erdős–Simonovits supersaturation (`exists_supersaturation_family`,
   `exists_supersaturation_single`)**: once an `n`-vertex `r`-uniform hypergraph `H` has at least
   `(π(ℱ) + δ) * n.choose r` edges, subset averaging over `m`-element subsets and double counting
   yield at least `ε * n ^ |V(F')|` unlabelled copies of some `F' ∈ ℱ`, with specialization to
   singleton families.
2. **Uniform blow-up, homomorphism-quotient, and one-vertex blow-up invariance
   (`pow_sub_le_injHomCount_uniformBlowup`, `exists_supersaturation_uniformBlowup`,
   `singleTuranDensity_uniformBlowup`, `homTuranDensity_eq_singleTuranDensity`,
   `exists_embeds_blowupVertex_ceil`, `singleTuranDensity_blowupVertex`)**: iterated power-mean
   homomorphism counting bounds promote `Ω(n ^ |V(F)|)` copies of `F` to `Ω(n ^ (|V(F)| * t))`
   copies of `F.uniformBlowup t`, giving `π(F.uniformBlowup t) = π(F)` and
   `π(homQuotientFamily F) = π_hom(F) = π(F)`, while fiber averaging embeds linear-size one-vertex
   blow-ups `F.blowupVertex v ⌈ε * n⌉₊` uniformly over `v : U`.
3. **Minimum-degree reduction (`singleTuranDensity_le_of_eventually_minDegree_embeds`)**: iterative
   deletion of minimum-degree vertices combined with the hockey-stick identity reduces
   `singleTuranDensity F ≤ d` to verifying `F.Embeds H` under minimum degree
   `δ(H) ≥ (d + ε) * n.choose (r - 1)`.
4. **Non-vacuity and sharpness witnesses (`singleTuranDensity_uniformBlowup_complete_three_fin4`,
   `singleTuranDensity_blowupVertex_zero_ne`)**: `2 / 9 ≤ π((complete 3 (Fin 4)).uniformBlowup 2)`
   and failure of one-vertex blow-up invariance at `m = 0` on `complete 3 (Fin 4)`.

## Main declarations

- `TauCeti.UniformHypergraph.exists_supersaturation_family`
- `TauCeti.UniformHypergraph.exists_supersaturation_single`
- `TauCeti.UniformHypergraph.pow_sub_le_injHomCount_uniformBlowup`
- `TauCeti.UniformHypergraph.exists_supersaturation_uniformBlowup`
- `TauCeti.UniformHypergraph.singleTuranDensity_uniformBlowup`
- `TauCeti.UniformHypergraph.homTuranDensity_eq_singleTuranDensity`
- `TauCeti.UniformHypergraph.exists_embeds_blowupVertex_ceil`
- `TauCeti.UniformHypergraph.singleTuranDensity_blowupVertex`
- `TauCeti.UniformHypergraph.singleTuranDensity_le_of_eventually_minDegree_embeds`
- `TauCeti.UniformHypergraph.singleTuranDensity_uniformBlowup_complete_three_fin4`
- `TauCeti.UniformHypergraph.singleTuranDensity_blowupVertex_zero_ne`

## References

* David Conlon, Bjarne Schülke, *Hypergraphs accumulate*, arXiv:2405.08239 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Finset Filter

namespace TauCeti.UniformHypergraph

/-! ### Auxiliary embedding, binomial, and counting helpers -/

private lemma embeds_trans {r : ℕ} {U V W : Type*} [DecidableEq V] [DecidableEq W]
    {F : UniformHypergraph r U} {G : UniformHypergraph r V} {H : UniformHypergraph r W}
    (h₁ : F.Embeds G) (h₂ : G.Embeds H) : F.Embeds H := by
  rcases embeds_iff.mp h₁ with ⟨_, hf⟩; rcases embeds_iff.mp h₂ with ⟨_, hg⟩
  exact (hg.comp hf).embeds

private lemma isIso_embeds {r : ℕ} {U V W : Type*} [DecidableEq W]
    {F₁ : UniformHypergraph r U} {F₂ : UniformHypergraph r V} {H : UniformHypergraph r W}
    (hiso : F₁.IsIso F₂) (hemb : F₂.Embeds H) : F₁.Embeds H := by
  classical
  rcases isIso_iff.mp hiso with ⟨φ⟩
  exact embeds_trans φ.isInducedEmbed.isEmbed.embeds hemb

private lemma subtype_image_val_eq {V : Type*} [DecidableEq V] {S f : Finset V} (hfS : f ⊆ S) :
    (f.subtype (· ∈ S)).image Subtype.val = f := by
  ext x; simp only [mem_image, mem_subtype, Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hfS hx, hx⟩⟩

private lemma card_copiesIn_congr {r : ℕ} {U₁ U₂ V : Type*} [Fintype U₁] [Fintype U₂]
    [Fintype V] [DecidableEq V] {F₁ : UniformHypergraph r U₁} {F₂ : UniformHypergraph r U₂}
    (hiso : F₁.IsIso F₂) (H : UniformHypergraph r V) :
    #(F₁.copiesIn H) = #(F₂.copiesIn H) := by
  congr 1; ext p
  rcases isIso_iff.mp hiso with ⟨φ⟩
  simp only [mem_copiesIn_iff, Fintype.card_congr φ.toEquiv]
  exact and_congr_right fun _ ↦ exists_congr fun _ ↦
    ⟨fun h ↦ hiso.symm.trans h, fun h ↦ hiso.trans h⟩

private lemma choose_mul_choose_sub_eq {a b n : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
    n.choose a * (n - a).choose (b - a) = n.choose b * b.choose a := by
  refine Nat.eq_of_mul_eq_mul_right
    (show 0 < a.factorial * (b - a).factorial * (n - b).factorial by positivity) ?_
  have h1 : n - a - (b - a) = n - b := by omega
  calc n.choose a * (n - a).choose (b - a) * (a.factorial * (b - a).factorial * (n - b).factorial)
      = (n.choose a * a.factorial) *
          ((n - a).choose (b - a) * (b - a).factorial * (n - b).factorial) := by ring
    _ = (n.choose a * a.factorial) * (n - a).factorial := by
          rw [← h1, Nat.choose_mul_factorial_mul_factorial (show b - a ≤ n - a by omega)]
    _ = n.factorial := Nat.choose_mul_factorial_mul_factorial (hab.trans hbn)
    _ = n.choose b * b.factorial * (n - b).factorial :=
          (Nat.choose_mul_factorial_mul_factorial hbn).symm
    _ = n.choose b * (b.choose a * a.factorial * (b - a).factorial) * (n - b).factorial := by
          rw [Nat.choose_mul_factorial_mul_factorial hab]
    _ = n.choose b * b.choose a * (a.factorial * (b - a).factorial * (n - b).factorial) := by ring

private lemma pow_le_factorial_mul_two_pow_mul_choose {k n : ℕ} (hk : 2 * k ≤ n) :
    n ^ k ≤ k.factorial * 2 ^ k * n.choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hkn : k + 1 ≤ n := by omega
      have hn_le : n ≤ 2 * (n - k) := by omega
      have hfac : (k + 1).factorial * n.choose (k + 1) = (n - k) * (k.factorial * n.choose k) := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_succ,
          Nat.descFactorial_eq_factorial_mul_choose]
      calc n ^ (k + 1) = n * n ^ k := by rw [pow_succ']
        _ ≤ (2 * (n - k)) * (k.factorial * 2 ^ k * n.choose k) :=
              Nat.mul_le_mul hn_le (ih (by omega))
        _ = 2 ^ (k + 1) * ((n - k) * (k.factorial * n.choose k)) := by rw [pow_succ']; ring
        _ = (k + 1).factorial * 2 ^ (k + 1) * n.choose (k + 1) := by rw [← hfac]; ring

private lemma turanDensity_empty (r : ℕ) :
    turanDensity r (∅ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) = 1 := by
  have hnum : ∀ n : ℕ,
      turanNumber r (∅ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) n = n.choose r := fun n ↦
    le_antisymm (turanNumber_le_choose r ∅ n) <| by
      have hfree : (complete r (Fin n)).IsFree
          (∅ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :=
        isFree_iff.mpr fun _ hF ↦ False.elim hF
      have h1 : #(complete r (Fin n)).edges ≤ turanNumber r ∅ n := card_edges_le_turanNumber hfree
      simpa [card_edges_complete] using h1
  have h1 : Tendsto (fun n : ℕ ↦
      (turanNumber r (∅ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) n : ℝ) / (n.choose r : ℝ))
      atTop (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop r] with n hn
    rw [hnum n]
    have hc : (n.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
    exact (div_self hc).symm
  exact tendsto_nhds_unique (tendsto_turanNumber_div_choose_turanDensity r ∅) h1

private lemma succ_mul_choose_eq_choose_mul_sub {n r : ℕ} (hrn : r ≤ n) :
    (n + 1) * n.choose r = (n + 1).choose r * (n + 1 - r) := by
  refine Nat.eq_of_mul_eq_mul_right (show 0 < r.factorial * (n - r).factorial by positivity) ?_
  calc (n + 1) * n.choose r * (r.factorial * (n - r).factorial)
      = (n + 1) * (n.choose r * r.factorial * (n - r).factorial) := by ring
    _ = (n + 1).factorial := by
          rw [Nat.choose_mul_factorial_mul_factorial hrn, Nat.factorial_succ]
    _ = (n + 1).choose r * r.factorial * (n + 1 - r).factorial :=
          (Nat.choose_mul_factorial_mul_factorial (show r ≤ n + 1 by omega)).symm
    _ = (n + 1).choose r * (n + 1 - r) * (r.factorial * (n - r).factorial) := by
          rw [show n + 1 - r = (n - r) + 1 by omega, Nat.factorial_succ]; ring

private lemma singleTuranNumber_eq_zero_of_embeds_empty {r n : ℕ} {U : Type*} [Fintype U]
    {F : UniformHypergraph r U} (hemp : F.Embeds (empty r (Fin n))) :
    singleTuranNumber F n = 0 := by
  rw [singleTuranNumber_def, turanNumber_def]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun H hH ↦ ?_)
  rw [mem_freeHypergraphs_iff, isFree_singletonFamily_iff] at hH
  exfalso
  refine hH (embeds_trans hemp (embeds_iff.mpr ⟨id, isEmbed_iff.mpr ⟨Function.injective_id,
    isHom_iff.mpr fun e he ↦ by simp [edges_empty] at he⟩⟩))

/-! ### 1. Erdős–Simonovits hypergraph supersaturation -/

section Supersaturation

private lemma image_val_map_emb {k : ℕ} {V : Type*} [DecidableEq V] {W : Finset V}
    (ψ : Fin k ↪ ↥W) (e : Finset (Fin k)) :
    (e.map ψ).image Subtype.val = e.map (ψ.trans (Function.Embedding.subtype _)) := by
  ext v; rw [mem_image, Finset.mem_map]
  refine ⟨?_, fun ⟨u, hu, hvu⟩ ↦ ⟨ψ u, Finset.mem_map.mpr ⟨u, hu, rfl⟩, hvu⟩⟩
  rintro ⟨_, hy, rfl⟩; rcases Finset.mem_map.mp hy with ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩

private lemma exists_copyIn_subset_of_embeds_restrict {r k : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] {F : UniformHypergraph r (Fin k)} {H : UniformHypergraph r V} {W : Finset V}
    (hemb : F.Embeds (H.restrictSubhypergraph W (H.induce W).edges Subset.rfl)) :
    ∃ K ∈ F.copiesIn H, K.1 ⊆ W := by
  rcases embeds_iff.mp hemb with ⟨f, hf⟩; rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  let ψ : Fin k ↪ ↥W := ⟨f, hfinj⟩
  let g : Fin k ↪ V := ψ.trans (Function.Embedding.subtype _)
  let S : Finset V := (univ : Finset (Fin k)).map g
  let E' : Finset (Finset V) := F.edges.image fun e ↦ e.map g
  have hS_sub : S ⊆ W := fun v hv ↦ by
    rcases Finset.mem_map.mp hv with ⟨u, -, rfl⟩; exact (ψ u).property
  have hE' : E' ⊆ (H.induce S).edges := fun d hd ↦ by
    rcases mem_image.mp hd with ⟨e, heF, rfl⟩
    have heW : (e.map ψ).image Subtype.val ∈ (H.induce W).edges := by
      rw [Finset.map_eq_image]
      exact mem_edges_restrictSubhypergraph_iff.mp ((isHom_iff.mp hfhom) e heF)
    rw [image_val_map_emb] at heW
    exact mem_induce_edges_iff.mpr
      ⟨(mem_induce_edges_iff.mp heW).1, map_subset_map.mpr (subset_univ e)⟩
  let eS : Fin k ≃ ↥S :=
    Equiv.ofBijective (fun u : Fin k ↦ (⟨g u, mem_map_of_mem g (mem_univ u)⟩ : ↥S))
      ⟨fun _ _ h ↦ g.injective (Subtype.mk.inj h), fun ⟨_, hv⟩ ↦ by
        rcases Finset.mem_map.mp hv with ⟨u, -, hu⟩; exact ⟨u, Subtype.ext hu⟩⟩
  have hiso : F.IsIso (H.restrictSubhypergraph S E' hE') := by
    refine isIso_iff.mpr ⟨⟨eS, fun e _ ↦ ?_⟩⟩
    rw [mem_edges_restrictSubhypergraph_iff]
    have himg : (e.map eS.toEmbedding).image Subtype.val = e.map g := by
      ext v; rw [mem_image, Finset.mem_map]
      refine ⟨?_, fun ⟨u, hu, hvu⟩ ↦ ⟨eS u, Finset.mem_map.mpr ⟨u, hu, rfl⟩, hvu⟩⟩
      rintro ⟨_, hy, rfl⟩; rcases Finset.mem_map.mp hy with ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩
    rw [himg]; simp only [E', mem_image]
    exact ⟨fun he ↦ ⟨e, he, rfl⟩, fun ⟨_, hd, hEq⟩ ↦ Finset.map_injective g hEq ▸ hd⟩
  exact ⟨(S, E'), mem_copiesIn_iff.mpr ⟨by change #S = _; rw [card_map, card_univ], hE', hiso⟩,
    hS_sub⟩

private lemma card_le_card_copiesIn_mul_choose {r k m : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] {F : UniformHypergraph r (Fin k)} {H : UniformHypergraph r V}
    {𝒟 : Finset (Finset V)} (hkm : k ≤ m)
    (h𝒟_sub : 𝒟 ⊆ (univ : Finset V).powersetCard m)
    (h𝒟_emb : ∀ W ∈ 𝒟, F.Embeds (H.restrictSubhypergraph W (H.induce W).edges Subset.rfl)) :
    #𝒟 ≤ #(F.copiesIn H) * (Fintype.card V - k).choose (m - k) := by
  let pairs : Finset ((Finset V × Finset (Finset V)) × Finset V) :=
    ((F.copiesIn H) ×ˢ ((univ : Finset V).powersetCard m)).filter fun p ↦ p.1.1 ⊆ p.2
  have h1 : #𝒟 ≤ #pairs := by
    let pick (W : Finset V) : (Finset V × Finset (Finset V)) × Finset V :=
      (if hW : W ∈ 𝒟 then (exists_copyIn_subset_of_embeds_restrict (h𝒟_emb W hW)).choose
        else (∅, ∅), W)
    refine card_le_card_of_injOn pick (fun W hW ↦ ?_) (fun W₁ _ W₂ _ hEq ↦ congrArg Prod.snd hEq)
    have hW' : W ∈ 𝒟 := mem_coe.mp hW
    have hspec := (exists_copyIn_subset_of_embeds_restrict (h𝒟_emb W hW')).choose_spec
    simp only [pick, hW', ↓reduceDIte, pairs]
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hspec.1, h𝒟_sub hW'⟩, hspec.2⟩
  have h2 : #pairs = #(F.copiesIn H) * (Fintype.card V - k).choose (m - k) := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := F.copiesIn H)
      fun p hp ↦ (mem_product.mp (mem_filter.mp hp).1).1]
    have hfib : ∀ K ∈ F.copiesIn H,
        #{p ∈ pairs | p.1 = K} = (Fintype.card V - k).choose (m - k) := fun K hK ↦ by
      have hKcard : #K.1 = k := by simpa using (mem_copiesIn_iff.mp hK).1
      have hbij : #{p ∈ pairs | p.1 = K} = #((univ \ K.1).powersetCard (m - k)) := by
        refine card_bij (fun p _ ↦ p.2 \ K.1) ?_ ?_ ?_
        · intro p hp
          rcases mem_filter.mp hp with ⟨hp𝒫, rfl⟩
          rcases mem_filter.mp hp𝒫 with ⟨hpProd, hsub⟩
          rcases mem_powersetCard.mp (mem_product.mp hpProd).2 with ⟨-, hWcard⟩
          exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ _) Subset.rfl, by
            rw [card_sdiff_of_subset hsub, hWcard, hKcard]⟩
        · intro p₁ hp₁ p₂ hp₂ hEq
          rcases mem_filter.mp hp₁ with ⟨hp₁𝒫, hK₁⟩
          rcases mem_filter.mp hp₂ with ⟨hp₂𝒫, hK₂⟩
          have hsub₁ : K.1 ⊆ p₁.2 := hK₁ ▸ (mem_filter.mp hp₁𝒫).2
          have hsub₂ : K.1 ⊆ p₂.2 := hK₂ ▸ (mem_filter.mp hp₂𝒫).2
          exact Prod.ext (hK₁.trans hK₂.symm)
            (by rw [← union_sdiff_of_subset hsub₁, ← union_sdiff_of_subset hsub₂, hEq])
        · intro W₀ hW₀
          rcases mem_powersetCard.mp hW₀ with ⟨hW₀sub, hW₀card⟩
          have hdisj : Disjoint K.1 W₀ := Disjoint.mono_right hW₀sub disjoint_sdiff_self_right
          refine ⟨(K, K.1 ∪ W₀), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hK,
            mem_powersetCard.mpr ⟨subset_univ _, ?_⟩⟩, subset_union_left⟩, rfl⟩,
            union_sdiff_cancel_left hdisj⟩
          rw [card_union_of_disjoint hdisj, hKcard, hW₀card, Nat.add_sub_of_le hkm]
      rw [hbij, card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ, hKcard]
    rw [sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm]
  exact h1.trans_eq h2

/-- **Erdős–Simonovits hypergraph supersaturation (finite forbidden family)**: for every finite
forbidden family `ℱ` of finite `r`-uniform hypergraphs and every `δ > 0`, there exist `ε > 0`
and `n₀ : ℕ` such that every `r`-uniform hypergraph `H` on `n ≥ n₀` vertices with at least
`(π(ℱ) + δ) * n.choose r` hyperedges contains at least `ε * n ^ |V(F')|` unlabelled copies of
some member `F' ∈ ℱ`. -/
theorem exists_supersaturation_family.{u} {r : ℕ}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} (hℱ : ℱ.Finite)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ,
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph r V),
        n₀ ≤ Fintype.card V →
        (turanDensity r ℱ + δ) * ((Fintype.card V).choose r : ℝ) ≤ (#H.edges : ℝ) →
        ∃ F' ∈ ℱ,
          ε * (Fintype.card V : ℝ) ^ F'.1 ≤ (#(F'.2.copiesIn H) : ℝ) ∧
          #(F'.2.copiesIn H) ≤ F'.2.injHomCount H := by
  classical
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱne
  · refine ⟨1, zero_lt_one, max r 1, fun {V} _ _ H hn hE ↦ ?_⟩
    have hrn : r ≤ Fintype.card V := le_trans (le_max_left _ _) hn
    have hchoose_pos : (0 : ℝ) < ((Fintype.card V).choose r : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hrn)
    have hE_le : (#H.edges : ℝ) ≤ ((Fintype.card V).choose r : ℝ) := by
      exact_mod_cast H.card_edges_le
    rw [turanDensity_empty] at hE
    nlinarith
  · let ℱ_fin : Finset (Σ m : ℕ, UniformHypergraph r (Fin m)) := hℱ.toFinset
    have hℱ_fin_ne : ℱ_fin.Nonempty := hℱ.toFinset_nonempty.mpr hℱne
    have hℱ_card_pos : (0 : ℝ) < (#ℱ_fin : ℝ) := Nat.cast_pos.mpr hℱ_fin_ne.card_pos
    let k_max : ℕ := ℱ_fin.sup Sigma.fst
    rcases Metric.tendsto_atTop.mp (tendsto_turanNumber_div_choose_turanDensity r ℱ)
      (δ / 2) (half_pos hδ) with ⟨M, hM⟩
    let m : ℕ := max M (max r k_max)
    have hrm : r ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
    have hkm : k_max ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
    have hm_bound : (turanNumber r ℱ m : ℝ) ≤ (turanDensity r ℱ + δ / 2) * (m.choose r : ℝ) := by
      have hdist := hM m (le_max_left _ _)
      rw [Real.dist_eq, abs_lt] at hdist
      have hmr_pos : (0 : ℝ) < (m.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hrm)
      exact (div_le_iff₀ hmr_pos).mp (by linarith [hdist.2])
    let n₀ : ℕ := max m (max (2 * k_max) 1)
    let ε : ℝ := δ / (2 * (#ℱ_fin : ℝ) * (2 : ℝ) ^ m * (k_max.factorial : ℝ) * (2 : ℝ) ^ k_max)
    have hε : 0 < ε := by positivity
    refine ⟨ε, hε, n₀, fun {V} _ _ H hn hE ↦ ?_⟩
    set n := Fintype.card V
    have hmn : m ≤ n := le_trans (le_max_left _ _) hn
    have h2kn : 2 * k_max ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    let 𝒟 : Finset (Finset V) :=
      (univ : Finset V).powersetCard m |>.filter fun W ↦ turanNumber r ℱ m < #(H.induce W).edges
    have h𝒟_sub : 𝒟 ⊆ (univ : Finset V).powersetCard m := filter_subset _ _
    have havg : #H.edges * (n - r).choose (m - r) ≤
        #𝒟 * m.choose r + n.choose m * turanNumber r ℱ m := by
      have hsum := H.sum_card_edges_induce_powersetCard
        (univ : Finset V) hrm (by simpa [n] using hmn)
      simp only [induce_univ, card_univ] at hsum
      rw [← hsum, ← sum_filter_add_sum_filter_not ((univ : Finset V).powersetCard m)
        (fun W ↦ turanNumber r ℱ m < #(H.induce W).edges)]
      refine Nat.add_le_add ?_ ?_
      · refine (sum_le_sum fun W hW ↦ ?_).trans_eq (by rw [sum_const, smul_eq_mul])
        have hWcard : Fintype.card ↥W = m := by
          rw [Fintype.card_coe, (mem_powersetCard.mp (mem_filter.mp hW).1).2]
        simpa [hWcard] using (H.restrictSubhypergraph W (H.induce W).edges Subset.rfl).card_edges_le
      · refine (sum_le_sum fun W hW ↦ Nat.not_lt.mp (mem_filter.mp hW).2).trans ?_
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans_eq (by simp [n]))
    have h𝒟_card : (δ / 2) * (n.choose m : ℝ) ≤ (#𝒟 : ℝ) := by
      have hmr_pos : (0 : ℝ) < (m.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hrm)
      have hbinom : (n.choose r : ℝ) * ((n - r).choose (m - r) : ℝ) =
          (n.choose m : ℝ) * (m.choose r : ℝ) := by exact_mod_cast choose_mul_choose_sub_eq hrm hmn
      have havg_real : (#H.edges : ℝ) * ((n - r).choose (m - r) : ℝ) ≤
          (#𝒟 : ℝ) * (m.choose r : ℝ) + (n.choose m : ℝ) * (turanNumber r ℱ m : ℝ) := by
        exact_mod_cast havg
      have h1 : (turanDensity r ℱ + δ) * ((n.choose m : ℝ) * (m.choose r : ℝ)) ≤
          (#𝒟 : ℝ) * (m.choose r : ℝ) +
            (n.choose m : ℝ) * ((turanDensity r ℱ + δ / 2) * (m.choose r : ℝ)) := by
        calc (turanDensity r ℱ + δ) * ((n.choose m : ℝ) * (m.choose r : ℝ))
            = ((turanDensity r ℱ + δ) * (n.choose r : ℝ)) * ((n - r).choose (m - r) : ℝ) := by
                rw [← hbinom]; ring
          _ ≤ (#H.edges : ℝ) * ((n - r).choose (m - r) : ℝ) :=
                mul_le_mul_of_nonneg_right hE (Nat.cast_nonneg _)
          _ ≤ (#𝒟 : ℝ) * (m.choose r : ℝ) + (n.choose m : ℝ) * (turanNumber r ℱ m : ℝ) := havg_real
          _ ≤ (#𝒟 : ℝ) * (m.choose r : ℝ) +
                (n.choose m : ℝ) * ((turanDensity r ℱ + δ / 2) * (m.choose r : ℝ)) := by gcongr
      exact le_of_mul_le_mul_right (by linarith) hmr_pos
    have hex_mem : ∀ W ∈ 𝒟, ∃ F' ∈ ℱ_fin,
        F'.2.Embeds (H.restrictSubhypergraph W (H.induce W).edges Subset.rfl) := by
      intro W hW
      have hWcard : Fintype.card ↥W = m := by
        rw [Fintype.card_coe, (mem_powersetCard.mp (mem_filter.mp hW).1).2]
      have hgt : turanNumber r ℱ (Fintype.card ↥W) <
          #(H.restrictSubhypergraph W (H.induce W).edges Subset.rfl).edges := by
        rw [hWcard, card_edges_restrictSubhypergraph]; exact (mem_filter.mp hW).2
      have hnotfree : ¬ (H.restrictSubhypergraph W (H.induce W).edges Subset.rfl).IsFree ℱ :=
        fun hfree ↦ Nat.not_lt.mpr (card_edges_le_turanNumber_of_fintype hfree) hgt
      rw [isFree_iff] at hnotfree; push Not at hnotfree
      rcases hnotfree with ⟨F', hF', hemb⟩
      exact ⟨F', hℱ.mem_toFinset.mpr hF', hemb⟩
    let 𝒟_of (F' : Σ m : ℕ, UniformHypergraph r (Fin m)) : Finset (Finset V) :=
      𝒟.filter fun W ↦ F'.2.Embeds (H.restrictSubhypergraph W (H.induce W).edges Subset.rfl)
    have hcov : 𝒟 = ℱ_fin.biUnion 𝒟_of := by
      ext W; simp only [𝒟_of, mem_biUnion, mem_filter]
      exact ⟨fun hW ↦ let ⟨F', hF', hemb⟩ := hex_mem W hW; ⟨F', hF', hW, hemb⟩,
        fun ⟨_, _, hW, _⟩ ↦ hW⟩
    have hex_pigeon : ∃ F' ∈ ℱ_fin, (#𝒟 : ℝ) ≤ (#ℱ_fin : ℝ) * (#(𝒟_of F') : ℝ) := by
      by_contra hall; push Not at hall
      have hsum_lt : ∑ F' ∈ ℱ_fin, (#(𝒟_of F') : ℝ) < (#ℱ_fin : ℝ) * ((#𝒟 : ℝ) / (#ℱ_fin : ℝ)) :=
        (sum_lt_sum_of_nonempty hℱ_fin_ne fun F' hF' ↦
          (lt_div_iff₀' hℱ_card_pos).mpr (hall F' hF')).trans_eq (by rw [sum_const, nsmul_eq_mul])
      rw [mul_div_cancel₀ _ hℱ_card_pos.ne'] at hsum_lt
      have hcard_le : (#𝒟 : ℝ) ≤ ∑ F' ∈ ℱ_fin, (#(𝒟_of F') : ℝ) := by
        exact_mod_cast (hcov ▸ card_biUnion_le)
      linarith
    rcases hex_pigeon with ⟨F', hF'fin, hF'pigeon⟩
    have hF'mem : F' ∈ ℱ := hℱ.mem_toFinset.mp hF'fin
    set k := F'.1
    have hkkmax : k ≤ k_max := Finset.le_sup (f := Sigma.fst) hF'fin
    have hkm' : k ≤ m := hkkmax.trans hkm
    have h2kn' : 2 * k ≤ n := by omega
    have hdouble : (#(𝒟_of F') : ℝ) ≤
        (#(F'.2.copiesIn H) : ℝ) * ((n - k).choose (m - k) : ℝ) := by
      exact_mod_cast card_le_card_copiesIn_mul_choose hkm'
        ((filter_subset _ _).trans h𝒟_sub) (fun W hW ↦ (mem_filter.mp hW).2)
    have hbinom_k : (n.choose m : ℝ) * (m.choose k : ℝ) =
        (n.choose k : ℝ) * ((n - k).choose (m - k) : ℝ) := by
      exact_mod_cast (choose_mul_choose_sub_eq hkm' hmn).symm
    have hmk_le : (m.choose k : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.choose_le_two_pow m k
    have hnk_ge : (n : ℝ) ^ k ≤ (k_max.factorial : ℝ) * (2 : ℝ) ^ k_max * (n.choose k : ℝ) := by
      have h1 : (n : ℝ) ^ k ≤ (k.factorial : ℝ) * (2 : ℝ) ^ k * (n.choose k : ℝ) := by
        exact_mod_cast pow_le_factorial_mul_two_pow_mul_choose h2kn'
      have hprod_le : (k.factorial : ℝ) * (2 : ℝ) ^ k ≤
          (k_max.factorial : ℝ) * (2 : ℝ) ^ k_max :=
        mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le hkkmax))
          (pow_le_pow_right₀ (by norm_num) hkkmax) (pow_nonneg zero_le_two k) (Nat.cast_nonneg _)
      exact h1.trans (mul_le_mul_of_nonneg_right hprod_le (Nat.cast_nonneg _))
    have hcopy_lo : ε * (n : ℝ) ^ k ≤ (#(F'.2.copiesIn H) : ℝ) := by
      have hden_pos : (0 : ℝ) < 2 * (#ℱ_fin : ℝ) * (2 : ℝ) ^ m *
          (k_max.factorial : ℝ) * (2 : ℝ) ^ k_max :=
        mul_pos (mul_pos (mul_pos (mul_pos zero_lt_two hℱ_card_pos) (pow_pos zero_lt_two m))
          (Nat.cast_pos.mpr (Nat.factorial_pos k_max))) (pow_pos zero_lt_two k_max)
      rw [show ε * (n : ℝ) ^ k = (δ * (n : ℝ) ^ k) /
          (2 * (#ℱ_fin : ℝ) * (2 : ℝ) ^ m * (k_max.factorial : ℝ) * (2 : ℝ) ^ k_max) by
            dsimp only [ε]; ring,
        div_le_iff₀ hden_pos]
      have hstep1 : δ * (n : ℝ) ^ k ≤
          δ * ((k_max.factorial : ℝ) * (2 : ℝ) ^ k_max * (n.choose k : ℝ)) :=
        mul_le_mul_of_nonneg_left hnk_ge hδ.le
      have hstep2 : (δ / 2) * (n.choose m : ℝ) * (m.choose k : ℝ) ≤
          (#ℱ_fin : ℝ) * (#(F'.2.copiesIn H) : ℝ) * ((n - k).choose (m - k) : ℝ) *
            (2 : ℝ) ^ m := by
        have hnonneg_c : (0 : ℝ) ≤ (m.choose k : ℝ) := Nat.cast_nonneg _
        have hnonneg_prod : (0 : ℝ) ≤
            (#ℱ_fin : ℝ) * ((#(F'.2.copiesIn H) : ℝ) * ((n - k).choose (m - k) : ℝ)) :=
          mul_nonneg hℱ_card_pos.le (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        calc (δ / 2) * (n.choose m : ℝ) * (m.choose k : ℝ)
            ≤ (#𝒟 : ℝ) * (m.choose k : ℝ) := mul_le_mul_of_nonneg_right h𝒟_card hnonneg_c
          _ ≤ ((#ℱ_fin : ℝ) * (#(𝒟_of F') : ℝ)) * (m.choose k : ℝ) :=
                mul_le_mul_of_nonneg_right hF'pigeon hnonneg_c
          _ ≤ ((#ℱ_fin : ℝ) * ((#(F'.2.copiesIn H) : ℝ) * ((n - k).choose (m - k) : ℝ))) *
                (2 : ℝ) ^ m :=
                mul_le_mul (mul_le_mul_of_nonneg_left hdouble hℱ_card_pos.le) hmk_le
                  hnonneg_c hnonneg_prod
          _ = (#ℱ_fin : ℝ) * (#(F'.2.copiesIn H) : ℝ) * ((n - k).choose (m - k) : ℝ) *
                (2 : ℝ) ^ m := by ring
      have hnk_pos : (0 : ℝ) < ((n - k).choose (m - k) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hcancel : (δ / 2) * (n.choose k : ℝ) ≤
          (#ℱ_fin : ℝ) * (#(F'.2.copiesIn H) : ℝ) * (2 : ℝ) ^ m := by
        have hmul_nk : ((δ / 2) * (n.choose k : ℝ)) * ((n - k).choose (m - k) : ℝ) ≤
            ((#ℱ_fin : ℝ) * (#(F'.2.copiesIn H) : ℝ) * (2 : ℝ) ^ m) *
              ((n - k).choose (m - k) : ℝ) := by
          calc ((δ / 2) * (n.choose k : ℝ)) * ((n - k).choose (m - k) : ℝ)
              = (δ / 2) * ((n.choose k : ℝ) * ((n - k).choose (m - k) : ℝ)) := by ring
            _ = (δ / 2) * (n.choose m : ℝ) * (m.choose k : ℝ) := by rw [← hbinom_k]; ring
            _ ≤ (#ℱ_fin : ℝ) * (#(F'.2.copiesIn H) : ℝ) * ((n - k).choose (m - k) : ℝ) *
                  (2 : ℝ) ^ m := hstep2
            _ = ((#ℱ_fin : ℝ) * (#(F'.2.copiesIn H) : ℝ) * (2 : ℝ) ^ m) *
                  ((n - k).choose (m - k) : ℝ) := by ring
        exact le_of_mul_le_mul_right hmul_nk hnk_pos
      have hfinal_mul : 2 * ((δ / 2) * (n.choose k : ℝ)) * (k_max.factorial : ℝ) * (2 : ℝ) ^ k_max ≤
          2 * ((#ℱ_fin : ℝ) * (#(F'.2.copiesIn H) : ℝ) * (2 : ℝ) ^ m) *
            (k_max.factorial : ℝ) * (2 : ℝ) ^ k_max :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
          (pow_nonneg zero_le_two k_max)
      calc δ * (n : ℝ) ^ k
          ≤ δ * ((k_max.factorial : ℝ) * (2 : ℝ) ^ k_max * (n.choose k : ℝ)) := hstep1
        _ = 2 * ((δ / 2) * (n.choose k : ℝ)) * (k_max.factorial : ℝ) * (2 : ℝ) ^ k_max := by ring
        _ ≤ 2 * ((#ℱ_fin : ℝ) * (#(F'.2.copiesIn H) : ℝ) * (2 : ℝ) ^ m) *
              (k_max.factorial : ℝ) * (2 : ℝ) ^ k_max := hfinal_mul
        _ = (#(F'.2.copiesIn H) : ℝ) *
              (2 * (#ℱ_fin : ℝ) * (2 : ℝ) ^ m * (k_max.factorial : ℝ) * (2 : ℝ) ^ k_max) := by ring
    exact ⟨F', hF'mem, hcopy_lo, card_copiesIn_le_injHomCount F'.2 H⟩

/-- **Erdős–Simonovits hypergraph supersaturation (single hypergraph)**: for every finite
`r`-uniform hypergraph `F` and every `δ > 0`, there exist `ε > 0` and `n₀ : ℕ` such that every
`r`-uniform hypergraph `H` on `n ≥ n₀` vertices with at least `(π(F) + δ) * n.choose r` hyperedges
contains at least `ε * n ^ |V(F)|` unlabelled copies of `F`. -/
theorem exists_supersaturation_single.{u} {r : ℕ} {U : Type*} [Fintype U]
    (F : UniformHypergraph r U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ,
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph r V),
        n₀ ≤ Fintype.card V →
        (singleTuranDensity F + δ) * ((Fintype.card V).choose r : ℝ) ≤ (#H.edges : ℝ) →
        ε * (Fintype.card V : ℝ) ^ Fintype.card U ≤ (#(F.copiesIn H) : ℝ) ∧
          #(F.copiesIn H) ≤ F.injHomCount H := by
  have hfin_k : Finite (UniformHypergraph r (Fin (Fintype.card U))) :=
    Finite.of_injective UniformHypergraph.edges fun _ _ ↦ UniformHypergraph.ext
  have hfin : (singletonFamily F).Finite :=
    (Set.finite_range (Sigma.mk (Fintype.card U))).subset fun G hG ↦ by
      rw [singletonFamily_def] at hG
      rcases G with ⟨m, G'⟩
      rcases hG with ⟨rfl, -⟩
      exact ⟨G', rfl⟩
  rcases exists_supersaturation_family.{u} hfin hδ with ⟨ε, hε, n₀, hsup⟩
  refine ⟨ε, hε, n₀, fun {V} _ _ H hn hE ↦ ?_⟩
  rw [singleTuranDensity_def] at hE
  rcases hsup H hn hE with ⟨F', hF', hcopy, _⟩
  rw [singletonFamily_def] at hF'
  rcases F' with ⟨m', F'⟩; dsimp only at hF' hcopy
  rcases hF' with ⟨rfl, hF'iso⟩
  rw [← card_copiesIn_congr hF'iso H] at hcopy
  exact ⟨hcopy, card_copiesIn_le_injHomCount F H⟩

end Supersaturation

/-! ### 2. Blow-up invariance, homomorphism quotients, and one-vertex blow-up supersaturation -/

section BlowupHomAndOneVertex

private lemma pow_sum_le_card_pow_mul_sum_pow {α : Type*} (S : Finset α) (f : α → ℝ) (m : ℕ)
    (hm : 1 ≤ m) (hf : ∀ a ∈ S, 0 ≤ f a) :
    (∑ a ∈ S, f a) ^ m ≤ (S.card : ℝ) ^ (m - 1) * ∑ a ∈ S, (f a) ^ m := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [zero_pow (by omega : m ≠ 0)]
  · have hcard : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
    have hconv := Real.pow_arith_mean_le_arith_mean_pow S (fun _ ↦ (S.card : ℝ)⁻¹) f
      (fun _ _ ↦ by positivity)
      (by simp [nsmul_eq_mul, mul_inv_cancel₀ hcard.ne'])
      (fun a ha ↦ hf a ha) m
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv (by positivity : (0 : ℝ) ≤ (S.card : ℝ) ^ m)
    have h1 : (S.card : ℝ) ^ m * ((S.card : ℝ)⁻¹ * ∑ a ∈ S, f a) ^ m = (∑ a ∈ S, f a) ^ m := by
      rw [← mul_pow, ← mul_assoc, mul_inv_cancel₀ hcard.ne', one_mul]
    have hpow : (S.card : ℝ) ^ m = (S.card : ℝ) ^ (m - 1) * (S.card : ℝ) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega]
      rw [pow_succ]
    have h2 : (S.card : ℝ) ^ m * ((S.card : ℝ)⁻¹ * ∑ a ∈ S, (f a) ^ m) =
        (S.card : ℝ) ^ (m - 1) * ∑ a ∈ S, (f a) ^ m := by
      rw [hpow, ← mul_assoc, mul_assoc ((S.card : ℝ) ^ (m - 1)), mul_inv_cancel₀ hcard.ne', mul_one]
    linarith

private lemma holder_iterated_sum {V : Type*} [Fintype V] {t : ℕ} (ht : 1 ≤ t) (a : ℕ) :
    ∀ (b : ℕ) (g : (Fin a → V) → (Fin b → V) → ℝ), (∀ u y, 0 ≤ g u y) →
      (∑ u : Fin a → V, ∑ y : Fin b → V, g u y) ^ (t ^ a) ≤
        (Fintype.card V : ℝ) ^ ((a + b) * t ^ a - (a * t + b)) *
          (∑ X : Fin a → Fin t → V, ∑ y : Fin b → V,
            ∏ ι : Fin a → Fin t, g (fun i ↦ X i (ι i)) y) := by
  induction a with
  | zero =>
      intro b g _
      rw [Fintype.sum_unique (M := ℝ), Fintype.sum_unique (ι := Fin 0 → Fin t → V) (M := ℝ)]
      simp only [Fintype.prod_unique]
      have hsub :
          (fun i : Fin 0 ↦ (default : Fin 0 → Fin t → V) i ((default : Fin 0 → Fin t) i)) =
            default := Subsingleton.elim _ _
      rw [hsub]
      simp
  | succ a ih =>
      intro b g hg
      set n := (Fintype.card V : ℝ)
      let eU : (V × (Fin a → V)) ≃ (Fin (a + 1) → V) :=
        Fin.consEquiv (fun _ : Fin (a + 1) ↦ V)
      let eX : ((Fin t → V) × (Fin a → Fin t → V)) ≃ (Fin (a + 1) → Fin t → V) :=
        Fin.consEquiv (fun _ : Fin (a + 1) ↦ Fin t → V)
      let eI : (Fin t × (Fin a → Fin t)) ≃ (Fin (a + 1) → Fin t) :=
        Fin.consEquiv (fun _ : Fin (a + 1) ↦ Fin t)
      let eB : (V × (Fin b → V)) ≃ (Fin (b + 1) → V) :=
        Fin.consEquiv (fun _ : Fin (b + 1) ↦ V)
      let g' : (Fin a → V) → (Fin (b + 1) → V) → ℝ := fun u y' ↦
        g (eU (y' 0, u)) (fun j ↦ y' j.succ)
      have hg' : ∀ u y', 0 ≤ g' u y' := fun u y' ↦ hg _ _
      have hlhs_eq : ∑ u : Fin (a + 1) → V, ∑ y : Fin b → V, g u y =
          ∑ u : Fin a → V, ∑ y' : Fin (b + 1) → V, g' u y' := by
        rw [← Equiv.sum_comp eU]
        simp only [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun u _ ↦ ?_
        rw [← Equiv.sum_comp eB]
        simp [Fintype.sum_prod_type, g', eU, eB]
      let inner (X : Fin a → Fin t → V) (y : Fin b → V) (v : V) : ℝ :=
        ∏ ι : Fin a → Fin t, g (eU (v, fun i ↦ X i (ι i))) y
      have hinner_nonneg : ∀ X y v, 0 ≤ inner X y v := fun X y v ↦
        prod_nonneg fun _ _ ↦ hg _ _
      have hrhs_g' :
          ∑ X : Fin a → Fin t → V, ∑ y' : Fin (b + 1) → V,
            ∏ ι : Fin a → Fin t, g' (fun i ↦ X i (ι i)) y' =
            ∑ X : Fin a → Fin t → V, ∑ y : Fin b → V, ∑ v : V, inner X y v := by
        refine sum_congr rfl fun X _ ↦ ?_
        rw [← Equiv.sum_comp eB]
        simp only [Fintype.sum_prod_type, g', eB, Fin.consEquiv_apply, Fin.cons_zero,
          Fin.cons_succ, inner]
        rw [Finset.sum_comm]
      have hholder :
          (∑ X : Fin a → Fin t → V, ∑ y : Fin b → V, ∑ v : V, inner X y v) ^ t ≤
            n ^ ((a * t + b) * (t - 1)) *
              ∑ X : Fin a → Fin t → V, ∑ y : Fin b → V, (∑ v : V, inner X y v) ^ t := by
        have h := pow_sum_le_card_pow_mul_sum_pow
          (univ : Finset ((Fin a → Fin t → V) × (Fin b → V)))
          (fun p ↦ ∑ v : V, inner p.1 p.2 v) t ht
          (fun _ _ ↦ sum_nonneg fun _ _ ↦ hinner_nonneg _ _ _)
        simp only [Fintype.sum_prod_type, card_univ, Fintype.card_prod, Fintype.card_fun,
          Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, pow_add, pow_mul] at h ⊢
        convert h using 2; ring
      have hrhs_eq :
          ∑ X : Fin (a + 1) → Fin t → V, ∑ y : Fin b → V,
            ∏ ι : Fin (a + 1) → Fin t, g (fun i ↦ X i (ι i)) y =
            ∑ X : Fin a → Fin t → V, ∑ y : Fin b → V, (∑ v : V, inner X y v) ^ t := by
        rw [← Equiv.sum_comp eX]
        simp only [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun X _ ↦ ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun y _ ↦ ?_
        have hfactor : ∀ x₀ : Fin t → V,
            (∏ ι : Fin (a + 1) → Fin t, g (fun i ↦ eX (x₀, X) i (ι i)) y) =
              ∏ j : Fin t, inner X y (x₀ j) := fun x₀ ↦ by
          rw [← Equiv.prod_comp eI]
          simp only [Fintype.prod_prod_type, eI, eX, eU, Fin.consEquiv_apply, inner]
          refine prod_congr rfl fun j _ ↦ prod_congr rfl fun ι' _ ↦ ?_
          congr 1; funext i; cases i using Fin.cases <;> rfl
        simp_rw [hfactor]
        rw [← Fintype.prod_sum, prod_const, card_univ, Fintype.card_fin]
      have hih := ih (b + 1) g' hg'
      rw [hrhs_g'] at hih
      have hih_pow :
          (∑ u : Fin a → V, ∑ y' : Fin (b + 1) → V, g' u y') ^ (t ^ (a + 1)) ≤
            (n ^ ((a + (b + 1)) * t ^ a - (a * t + (b + 1)))) ^ t *
              (∑ X : Fin a → Fin t → V, ∑ y : Fin b → V, ∑ v : V, inner X y v) ^ t := by
        rw [pow_succ, pow_mul, ← mul_pow]
        exact pow_le_pow_left₀
          (pow_nonneg (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ hg' _ _) _) hih t
      have hexp_le1 : a * t + (b + 1) ≤ (a + (b + 1)) * t ^ a := by
        rcases a with _ | a'
        · simp
        · have hta : t ≤ t ^ (a' + 1) := Nat.le_self_pow (by omega) t
          have h1a : 1 ≤ t ^ (a' + 1) := Nat.one_le_pow (a' + 1) t ht
          nlinarith
      have hexp_le2 : (a + 1) * t + b ≤ (a + 1 + b) * t ^ (a + 1) := by
        have hta : t ≤ t ^ (a + 1) := Nat.le_self_pow (by omega) t
        have h1a : 1 ≤ t ^ (a + 1) := Nat.one_le_pow (a + 1) t ht
        nlinarith
      have hexp_eq :
          ((a + (b + 1)) * t ^ a - (a * t + (b + 1))) * t + (a * t + b) * (t - 1) =
            (a + 1 + b) * t ^ (a + 1) - ((a + 1) * t + b) := by
        zify [hexp_le1, hexp_le2, ht]; rw [pow_succ]; ring
      rw [hlhs_eq, hrhs_eq]
      calc (∑ u : Fin a → V, ∑ y' : Fin (b + 1) → V, g' u y') ^ (t ^ (a + 1))
          ≤ (n ^ ((a + (b + 1)) * t ^ a - (a * t + (b + 1)))) ^ t *
              (∑ X : Fin a → Fin t → V, ∑ y : Fin b → V, ∑ v : V, inner X y v) ^ t := hih_pow
        _ ≤ (n ^ ((a + (b + 1)) * t ^ a - (a * t + (b + 1)))) ^ t *
              (n ^ ((a * t + b) * (t - 1)) *
                ∑ X : Fin a → Fin t → V, ∑ y : Fin b → V, (∑ v : V, inner X y v) ^ t) :=
              mul_le_mul_of_nonneg_left hholder (by positivity)
        _ = n ^ ((a + 1 + b) * t ^ (a + 1) - ((a + 1) * t + b)) *
              ∑ X : Fin a → Fin t → V, ∑ y : Fin b → V, (∑ v : V, inner X y v) ^ t := by
              rw [← pow_mul, ← mul_assoc, ← pow_add, hexp_eq]

private lemma isHom_uniformBlowup_iff_forall_section {r k t : ℕ} {V : Type*} [DecidableEq V]
    {G : UniformHypergraph r (Fin k)} {H : UniformHypergraph r V} (ht : 1 ≤ t)
    (Φ : Fin k × Fin t → V) :
    (G.uniformBlowup t).IsHom H Φ ↔
      ∀ ι : Fin k → Fin t, G.IsHom H (fun s ↦ Φ (s, ι s)) := by
  refine ⟨fun hΦ ι ↦ isHom_iff.mpr fun e he ↦ ?_, fun hall ↦ isHom_iff.mpr fun e' he' ↦ ?_⟩
  · let σ : Fin k → Fin k × Fin t := fun s ↦ (s, ι s)
    have hσinj : Function.Injective σ := fun _ _ h ↦ (Prod.mk.inj h).1
    have heσ : e.image σ ∈ (G.uniformBlowup t).edges :=
      mem_edges_uniformBlowup_iff.mpr
        ⟨by rw [card_image_of_injective e hσinj, G.edge_card e he],
         by rw [image_image]; change e.image id ∈ G.edges; rwa [image_id]⟩
    have hedge := (isHom_iff.mp hΦ) (e.image σ) heσ
    rwa [image_image] at hedge
  · rcases mem_edges_uniformBlowup_iff.mp he' with ⟨he'r, heG⟩
    have hinj : Set.InjOn Prod.fst (e' : Set (Fin k × Fin t)) :=
      Finset.injOn_of_card_image_eq (by rw [G.edge_card _ heG, he'r])
    have hex : ∀ s : Fin k, ∃ i : Fin t, ∀ p ∈ e', p.1 = s → p.2 = i := fun s ↦ by
      by_cases h : ∃ p ∈ e', p.1 = s
      · rcases h with ⟨p, hp, rfl⟩
        exact ⟨p.2, fun q hq hqp ↦ congrArg Prod.snd (hinj hq hp hqp)⟩
      · push Not at h
        exact ⟨⟨0, ht⟩, fun p hp hps ↦ absurd hps (h p hp)⟩
    let ι : Fin k → Fin t := fun s ↦ (hex s).choose
    have himg : (e'.image Prod.fst).image (fun s ↦ Φ (s, ι s)) = e'.image Φ := by
      rw [image_image]
      refine image_congr fun p hp ↦ ?_
      have hp2 : p.2 = ι p.1 := (hex p.1).choose_spec p hp rfl
      simp only [Function.comp_apply]
      rw [← hp2]
    rw [← himg]
    exact (isHom_iff.mp (hall ι)) _ heG

private lemma homCount_uniformBlowup_eq_sum_prod {r k t : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (G : UniformHypergraph r (Fin k))
    (H : UniformHypergraph r V) (ht : 1 ≤ t) :
    ((G.uniformBlowup t).homCount H : ℝ) =
      ∑ X : Fin k → Fin t → V,
        ∏ ι : Fin k → Fin t, if G.IsHom H (fun s ↦ X s (ι s)) then (1 : ℝ) else 0 := by
  classical
  let eCur : (Fin k → Fin t → V) ≃ (Fin k × Fin t → V) := (Equiv.curry (Fin k) (Fin t) V).symm
  have hcount : ((G.uniformBlowup t).homCount H : ℝ) =
      ∑ Φ : Fin k × Fin t → V, if (G.uniformBlowup t).IsHom H Φ then (1 : ℝ) else 0 := by
    rw [homCount_def, card_filter, Nat.cast_sum]; simp [Nat.cast_ite]
  rw [hcount, ← Equiv.sum_comp eCur]
  refine sum_congr rfl fun X _ ↦ ?_
  have hiff : (G.uniformBlowup t).IsHom H (eCur X) ↔
      ∀ ι : Fin k → Fin t, G.IsHom H (fun s ↦ X s (ι s)) :=
    isHom_uniformBlowup_iff_forall_section ht (eCur X)
  by_cases h : ∀ ι : Fin k → Fin t, G.IsHom H (fun s ↦ X s (ι s))
  · simp [hiff.mpr h, h]
  · have hnot : ¬ (G.uniformBlowup t).IsHom H (eCur X) := fun h' ↦ h (hiff.mp h')
    simp only [hnot, ↓reduceIte]
    push Not at h
    rcases h with ⟨ι₀, hι₀⟩
    exact (Finset.prod_eq_zero (mem_univ ι₀) (by simp [hι₀])).symm

private lemma homCount_le_injHomCount_add {r : ℕ} {W V : Type*}
    [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (G : UniformHypergraph r W) (H : UniformHypergraph r V) :
    G.homCount H ≤
      G.injHomCount H + (Fintype.card W).choose 2 * Fintype.card V ^ (Fintype.card W - 1) := by
  classical
  let HomAll : Finset (W → V) := univ.filter fun f : W → V ↦ G.IsHom H f
  let HomInj : Finset (W → V) := HomAll.filter Function.Injective
  let HomNonInj : Finset (W → V) := HomAll.filter fun f ↦ ¬ Function.Injective f
  have hsplit : G.homCount H = #HomInj + #HomNonInj := by
    rw [homCount_def, card_eq_sum_ones HomAll,
      ← sum_filter_add_sum_filter_not HomAll Function.Injective (fun _ ↦ 1),
      ← card_eq_sum_ones, ← card_eq_sum_ones]
  have hinj_eq : #HomInj = G.injHomCount H := by
    rw [injHomCount_def]
    refine card_bij (fun f hf ↦ ⟨f, (mem_filter.mp hf).2⟩)
      (fun f hf ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hf).1).2⟩)
      (fun _ _ _ _ hEq ↦ congrArg DFunLike.coe hEq)
      (fun f hf ↦ ⟨f.toFun, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2⟩,
        f.inj'⟩, by ext x; rfl⟩)
  let Pairs : Finset (Finset W) := (univ : Finset W).powersetCard 2
  let BadPair (e : Finset W) : Finset (W → V) :=
    univ.filter fun f : W → V ↦ ∀ x ∈ e, ∀ y ∈ e, f x = f y
  have hsub_union : HomNonInj ⊆ Pairs.biUnion BadPair := fun f hf ↦ by
    have hnot : ¬ Function.Injective f := (mem_filter.mp hf).2
    rw [Function.Injective] at hnot; push Not at hnot
    rcases hnot with ⟨x, y, hxy, hne⟩
    refine mem_biUnion.mpr ⟨{x, y},
      mem_powersetCard.mpr ⟨subset_univ _, card_pair hne⟩,
      mem_filter.mpr ⟨mem_univ f, fun a ha b hb ↦ ?_⟩⟩
    rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
    · rfl
    · rw [mem_singleton.mp hb']; exact hxy
    · rw [mem_singleton.mp ha']; exact hxy.symm
    · rw [mem_singleton.mp ha', mem_singleton.mp hb']
  have hpair_le : ∀ e ∈ Pairs, #e = 2 → #(BadPair e) ≤ Fintype.card V ^ (Fintype.card W - 1) := by
    intro e _ he2
    rcases card_eq_two.mp he2 with ⟨x, y, hxy, rfl⟩
    let res (f : W → V) : {w : W // w ≠ y} → V := fun w ↦ f w.val
    have hinj_res : Set.InjOn res (BadPair {x, y} : Set (W → V)) := fun f₁ hf₁ f₂ hf₂ hEq ↦ by
      funext w
      by_cases hwy : w = y
      · subst hwy
        have h1 : f₁ x = f₁ w :=
          (mem_filter.mp (mem_coe.mp hf₁)).2 x (mem_insert_self x {w}) w
            (mem_insert_of_mem (mem_singleton_self w))
        have h2 : f₂ x = f₂ w :=
          (mem_filter.mp (mem_coe.mp hf₂)).2 x (mem_insert_self x {w}) w
            (mem_insert_of_mem (mem_singleton_self w))
        rw [← h1, ← h2]
        exact congrFun hEq ⟨x, hxy⟩
      · exact congrFun hEq ⟨w, hwy⟩
    have hcard_compl : Fintype.card {w : W // w ≠ y} = Fintype.card W - 1 := by
      have h := Fintype.card_subtype_compl (p := fun w : W ↦ w = y)
      simp only [Fintype.card_subtype_eq] at h; exact h
    calc #(BadPair {x, y})
        ≤ #(univ : Finset ({w : W // w ≠ y} → V)) :=
          card_le_card_of_injOn res (fun _ _ ↦ mem_univ _) hinj_res
      _ = Fintype.card V ^ (Fintype.card W - 1) := by rw [card_univ, Fintype.card_fun, hcard_compl]
  have hnoninj_le :
      #HomNonInj ≤ (Fintype.card W).choose 2 * Fintype.card V ^ (Fintype.card W - 1) := by
    calc #HomNonInj ≤ #(Pairs.biUnion BadPair) := card_le_card hsub_union
      _ ≤ ∑ e ∈ Pairs, #(BadPair e) := card_biUnion_le
      _ ≤ ∑ _e ∈ Pairs, Fintype.card V ^ (Fintype.card W - 1) :=
          sum_le_sum fun e he ↦ hpair_le e he (mem_powersetCard.mp he).2
      _ = (Fintype.card W).choose 2 * Fintype.card V ^ (Fintype.card W - 1) := by
          simp [Pairs, sum_const, card_powersetCard]
  omega

/-- **Multi-fold power-mean homomorphism bound for uniform blow-ups**: if `1 ≤ t`, `0 ≤ η`, and
`η * |V| ^ |U| ≤ G.homCount H`, then
`(η ^ (t ^ |U|) - (|U| * t).choose 2 / |V|) * |V| ^ (|U| * t) ≤ (G.uniformBlowup t).injHomCount H`.
-/
theorem pow_sub_le_injHomCount_uniformBlowup {r t : ℕ} {U V : Type*}
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (G : UniformHypergraph r U) (H : UniformHypergraph r V)
    (ht : 1 ≤ t) {η : ℝ} (hη : 0 ≤ η)
    (hhom : η * (Fintype.card V : ℝ) ^ Fintype.card U ≤ (G.homCount H : ℝ)) :
    (η ^ (t ^ Fintype.card U) -
        (((Fintype.card U * t).choose 2 : ℝ) / (Fintype.card V : ℝ))) *
      (Fintype.card V : ℝ) ^ (Fintype.card U * t) ≤
      ((G.uniformBlowup t).injHomCount H : ℝ) := by
  classical
  set k := Fintype.card U
  set n := Fintype.card V
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · have hempV : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
    rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · have hempU : IsEmpty U := Fintype.card_eq_zero_iff.mp hk0
      have hempB : IsEmpty (U × Fin t) := inferInstance
      have hhom_eq : G.homCount H = (G.uniformBlowup t).injHomCount H := by
        rw [homCount_def, injHomCount_def]
        refine card_bij (fun f _ ↦ Function.Embedding.ofIsEmpty)
          (fun f hf ↦ mem_filter.mpr ⟨mem_univ _, isHom_iff.mpr fun e he ↦ ?_⟩)
          (fun f₁ _ f₂ _ _ ↦ funext fun u ↦ isEmptyElim u)
          (fun g hg ↦ ⟨isEmptyElim, mem_filter.mpr ⟨mem_univ _, isHom_iff.mpr fun e he ↦ ?_⟩,
            by ext x; exact isEmptyElim x⟩)
        · have he0 : e = ∅ := eq_empty_of_isEmpty e; subst he0
          have heG : ∅ ∈ G.edges := (mem_edges_uniformBlowup_iff.mp he).2
          simpa using (isHom_iff.mp (mem_filter.mp hf).2) ∅ heG
        · have he0 : e = ∅ := eq_empty_of_isEmpty e; subst he0
          have hr0 : r = 0 := by simpa using (G.edge_card ∅ he).symm
          subst hr0
          have heB : (∅ : Finset (U × Fin t)) ∈ (G.uniformBlowup t).edges :=
            mem_edges_uniformBlowup_iff.mpr ⟨by simp, by simpa using he⟩
          simpa using (isHom_iff.mp (mem_filter.mp hg).2) ∅ heB
      simp only [k, n, hk0, hn0, zero_mul, Nat.choose_zero_succ, Nat.cast_zero, div_zero,
        sub_zero, pow_zero, mul_one, ← hhom_eq] at hhom ⊢
      simpa using hhom
    · have hkt : k * t ≠ 0 := Nat.mul_ne_zero hk_pos.ne' (by omega)
      simp only [k, n, hn0, Nat.cast_zero, zero_pow hkt, mul_zero, Nat.cast_nonneg]
  · have eU : U ≃ Fin k := Fintype.equivFin U
    obtain ⟨G₀, hG₀⟩ : ∃ G₀ : UniformHypergraph r (Fin k), G₀ = G.mapEquiv eU :=
      ⟨G.mapEquiv eU, rfl⟩
    have hhom₀ : G₀.homCount H = G.homCount H := by
      rw [homCount_def, homCount_def]
      refine card_bij (fun f _ ↦ f ∘ eU)
        (fun f hf ↦ mem_filter.mpr ⟨mem_univ _,
          (mem_filter.mp hf).2.comp (isHom_iff.mpr fun e he ↦ by
            change e.image eU.toEmbedding ∈ G₀.edges
            rw [← Finset.map_eq_image eU.toEmbedding e, hG₀]
            exact map_mem_mapEquiv_edges_iff.mpr he)⟩)
        (fun f₁ _ f₂ _ hEq ↦ funext fun i ↦ by simpa using congrFun hEq (eU.symm i))
        (fun g hg ↦ ⟨g ∘ eU.symm, mem_filter.mpr ⟨mem_univ _,
          (mem_filter.mp hg).2.comp (isHom_iff.mpr fun e he ↦ by
            change e.image eU.symm.toEmbedding ∈ G.edges
            rw [← Finset.map_eq_image eU.symm.toEmbedding e]
            rw [hG₀] at he
            exact mem_mapEquiv_edges_iff.mp he)⟩,
          by ext u; simp⟩)
    obtain ⟨eB, heB⟩ :
        ∃ eB : (U × Fin t) ≃ (Fin k × Fin t), eB = eU.prodCongr (Equiv.refl (Fin t)) :=
      ⟨eU.prodCongr (Equiv.refl (Fin t)), rfl⟩
    have heB_fst : ∀ p : U × Fin t, (eB p).1 = eU p.1 := fun p ↦ by rw [heB]; rfl
    have hisoB_edges : ∀ e : Finset (U × Fin t),
        e.image eB ∈ (G₀.uniformBlowup t).edges ↔ e ∈ (G.uniformBlowup t).edges := by
      intro e
      simp only [mem_edges_uniformBlowup_iff, card_image_of_injective _ eB.injective, hG₀]
      refine and_congr_right fun _ ↦ ?_
      have himg : (e.image eB).image Prod.fst = (e.image Prod.fst).map eU.toEmbedding := by
        ext i; simp only [mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨_, ⟨p, hp, rfl⟩, hi⟩ ↦ ⟨p.1, ⟨p, hp, rfl⟩, (heB_fst p).symm.trans hi⟩,
          fun ⟨_, ⟨p, hp, rfl⟩, hi⟩ ↦ ⟨eB p, ⟨p, hp, rfl⟩, (heB_fst p).trans hi⟩⟩
      rw [himg]
      exact map_mem_mapEquiv_edges_iff
    have hisoB_symm_edges : ∀ e : Finset (Fin k × Fin t),
        e.image eB.symm ∈ (G.uniformBlowup t).edges ↔ e ∈ (G₀.uniformBlowup t).edges := by
      intro e
      rw [← hisoB_edges]
      have hinv : (e.image eB.symm).image eB = e := by
        rw [image_image]; ext p; simp
      rw [hinv]
    have hinj₀ : (G₀.uniformBlowup t).injHomCount H = (G.uniformBlowup t).injHomCount H := by
      rw [injHomCount_def, injHomCount_def]
      refine card_bij (fun f _ ↦ eB.toEmbedding.trans f)
        (fun f hf ↦ mem_filter.mpr ⟨mem_univ _,
          (mem_filter.mp hf).2.comp (isHom_iff.mpr fun e he ↦ (hisoB_edges e).mpr he)⟩)
        (fun f₁ _ f₂ _ hEq ↦ by ext p; simpa using DFunLike.congr_fun hEq (eB.symm p))
        (fun g hg ↦ ⟨eB.symm.toEmbedding.trans g, mem_filter.mpr ⟨mem_univ _,
          (mem_filter.mp hg).2.comp (isHom_iff.mpr fun e he ↦ (hisoB_symm_edges e).mpr he)⟩,
          by ext p; simp⟩)
    let f : (Fin k → V) → ℝ := fun u ↦ if G₀.IsHom H u then 1 else 0
    have hf_sum : ∑ u : Fin k → V, f u = (G₀.homCount H : ℝ) := by
      rw [homCount_def, card_filter, Nat.cast_sum]; simp [f, Nat.cast_ite]
    have hholder := holder_iterated_sum ht k 0 (fun u _ ↦ f u) (fun u _ ↦ by
      dsimp only [f]; split_ifs <;> norm_num)
    simp only [Fintype.sum_unique, add_zero] at hholder
    rw [hf_sum, ← homCount_uniformBlowup_eq_sum_prod G₀ H ht, hhom₀] at hholder
    have hpow_hom : (η * (n : ℝ) ^ k) ^ (t ^ k) ≤
        (n : ℝ) ^ (k * t ^ k - k * t) * ((G₀.uniformBlowup t).homCount H : ℝ) :=
      (pow_le_pow_left₀ (by positivity) hhom (t ^ k)).trans hholder
    have hkt_le : k * t ≤ k * t ^ k := by
      rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
      · simp [hk0]
      · exact Nat.mul_le_mul_left k ((pow_one t).symm.trans_le (Nat.pow_le_pow_right ht hk_pos))
    have hhom_blowup_lo :
        η ^ (t ^ k) * (n : ℝ) ^ (k * t) ≤ ((G₀.uniformBlowup t).homCount H : ℝ) := by
      have hn_pos_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have hmul := mul_le_mul_of_nonneg_left hpow_hom (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (k * t))
      have hleft : (n : ℝ) ^ (k * t) * (η * (n : ℝ) ^ k) ^ (t ^ k) =
          (η ^ (t ^ k) * (n : ℝ) ^ (k * t)) * (n : ℝ) ^ (k * t ^ k) := by
        rw [mul_pow, ← pow_mul]; ring
      have hright : (n : ℝ) ^ (k * t) *
          ((n : ℝ) ^ (k * t ^ k - k * t) * ((G₀.uniformBlowup t).homCount H : ℝ)) =
          ((G₀.uniformBlowup t).homCount H : ℝ) * (n : ℝ) ^ (k * t ^ k) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hkt_le, mul_comm]
      rw [hleft, hright] at hmul
      exact le_of_mul_le_mul_right hmul (pow_pos hn_pos_real (k * t ^ k))
    have hnoninj_raw : ((G₀.uniformBlowup t).homCount H : ℝ) ≤
        ((G₀.uniformBlowup t).injHomCount H : ℝ) +
          (((k * t).choose 2 : ℝ) * (n : ℝ) ^ (k * t - 1)) := by
      have h := homCount_le_injHomCount_add (G₀.uniformBlowup t) H
      have hcard_prod : Fintype.card (Fin k × Fin t) = k * t := by simp
      rw [hcard_prod] at h; exact_mod_cast h
    rw [hinj₀] at hnoninj_raw
    rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · have htk : t ^ k = 1 := by rw [hk0, pow_zero]
      have hkt0 : k * t = 0 := by rw [hk0, zero_mul]
      rw [htk] at hhom_blowup_lo ⊢
      rw [hkt0] at hhom_blowup_lo hnoninj_raw ⊢
      simp only [Nat.choose_zero_succ, Nat.cast_zero, zero_div, sub_zero,
        pow_zero, pow_one, mul_one] at hhom_blowup_lo hnoninj_raw ⊢
      linarith
    · have hkt_pos : 1 ≤ k * t := Nat.mul_pos hk_pos ht
      have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn_pos).ne'
      have hpow_split : (n : ℝ) ^ (k * t) = (n : ℝ) ^ (k * t - 1) * (n : ℝ) := by
        conv_lhs => rw [show k * t = (k * t - 1) + 1 by omega]
        rw [pow_succ]
      have hdiv_eq : (((k * t).choose 2 : ℝ) / (n : ℝ)) * (n : ℝ) ^ (k * t) =
          ((k * t).choose 2 : ℝ) * (n : ℝ) ^ (k * t - 1) := by
        rw [hpow_split]; field_simp [hn_ne]
      rw [sub_mul, hdiv_eq]
      linarith

/-- **Quantitative blow-up supersaturation**: for every finite `r`-uniform hypergraph `F`, integer
`t ≥ 1`, and `δ > 0`, there exist `ε > 0` and `n₀ : ℕ` such that every `r`-uniform hypergraph `H`
on `n ≥ n₀` vertices with at least `(π(F) + δ) * n.choose r` edges satisfies
`ε * n ^ (|V(F)| * t) ≤ #((F.uniformBlowup t).copiesIn H) ≤ (F.uniformBlowup t).injHomCount H`. -/
theorem exists_supersaturation_uniformBlowup.{u} {r t : ℕ} {U : Type*} [Fintype U]
    [DecidableEq U] (F : UniformHypergraph r U) (ht : 1 ≤ t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ,
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph r V),
        n₀ ≤ Fintype.card V →
        (singleTuranDensity F + δ) * ((Fintype.card V).choose r : ℝ) ≤ (#H.edges : ℝ) →
        ε * (Fintype.card V : ℝ) ^ (Fintype.card U * t) ≤
          (#((F.uniformBlowup t).copiesIn H) : ℝ) ∧
          #((F.uniformBlowup t).copiesIn H) ≤ (F.uniformBlowup t).injHomCount H := by
  rcases exists_supersaturation_single.{u} F hδ with ⟨η, hη, N₀, hsup⟩
  set k := Fintype.card U
  have hηpow_pos : 0 < η ^ (t ^ k) := pow_pos hη (t ^ k)
  let M : ℕ := Nat.ceil (2 * (((k * t).choose 2 : ℝ) / η ^ (t ^ k)))
  let n₀ : ℕ := max N₀ (max M 1)
  let ε : ℝ := η ^ (t ^ k) / (2 * ((k * t).factorial : ℝ))
  have hε : 0 < ε := by positivity
  refine ⟨ε, hε, n₀, fun {V} _ _ H hn hE ↦ ?_⟩
  set n := Fintype.card V
  have hN₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hMn : M ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  rcases hsup H hN₀ hE with ⟨hcopy_F, hinj_F⟩
  have hhom_F : η * (n : ℝ) ^ k ≤ (F.homCount H : ℝ) := by
    have hle_real : (#(F.copiesIn H) : ℝ) ≤ (F.homCount H : ℝ) := by
      exact_mod_cast hinj_F.trans injHomCount_le_homCount
    exact hcopy_F.trans hle_real
  have hblow := pow_sub_le_injHomCount_uniformBlowup F H ht hη.le hhom_F
  have hceil_le : 2 * (((k * t).choose 2 : ℝ) / η ^ (t ^ k)) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hMn)
  have hratio_le : (((k * t).choose 2 : ℝ) / (n : ℝ)) ≤ η ^ (t ^ k) / 2 := by
    rw [div_le_iff₀ hn_pos]
    have hmul := (div_le_iff₀ hηpow_pos).mp (by linarith :
      ((k * t).choose 2 : ℝ) / η ^ (t ^ k) ≤ (n : ℝ) / 2)
    linarith
  have hinj_lo : (η ^ (t ^ k) / 2) * (n : ℝ) ^ (k * t) ≤
      ((F.uniformBlowup t).injHomCount H : ℝ) :=
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans hblow
  have hfac_bound : ((F.uniformBlowup t).injHomCount H : ℝ) ≤
      ((k * t).factorial : ℝ) * (#((F.uniformBlowup t).copiesIn H) : ℝ) := by
    have h := injHomCount_le_factorial_mul_card_copiesIn (F.uniformBlowup t) H
    have hcard : Fintype.card (U × Fin t) = k * t := by simp [k]
    rw [hcard] at h; exact_mod_cast h
  have hfac_pos : (0 : ℝ) < ((k * t).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hcopy_lo : ε * (n : ℝ) ^ (k * t) ≤ (#((F.uniformBlowup t).copiesIn H) : ℝ) := by
    rw [show ε * (n : ℝ) ^ (k * t) =
        ((η ^ (t ^ k) / 2) * (n : ℝ) ^ (k * t)) / ((k * t).factorial : ℝ) by
          dsimp only [ε]; ring,
      div_le_iff₀ hfac_pos, mul_comm]
    linarith
  exact ⟨hcopy_lo, card_copiesIn_le_injHomCount (F.uniformBlowup t) H⟩

/-- **Uniform blow-up invariance of Turán density**: for every finite `r`-uniform hypergraph `F`
and every `t ≥ 1`, `singleTuranDensity (F.uniformBlowup t) = singleTuranDensity F`. -/
theorem singleTuranDensity_uniformBlowup {r t : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (F : UniformHypergraph r U) (ht : 1 ≤ t) :
    singleTuranDensity (F.uniformBlowup t) = singleTuranDensity F := by
  refine le_antisymm ?_ (singleTuranDensity_mono_of_embeds (embeds_uniformBlowup_of_pos F ht))
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  rcases exists_supersaturation_uniformBlowup.{0} F ht hδ with ⟨ε, hε, n₀, hsup⟩
  let n : ℕ := max n₀ (max r 1)
  have hn₀ : n₀ ≤ n := le_max_left _ _
  have hrn : r ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  have hchoose_pos : (0 : ℝ) < (n.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hrn)
  have hnum_le : (singleTuranNumber (F.uniformBlowup t) n : ℝ) ≤
      (singleTuranDensity F + δ) * (n.choose r : ℝ) := by
    by_cases hemp : (F.uniformBlowup t).Embeds (empty r (Fin n))
    · rw [singleTuranNumber_eq_zero_of_embeds_empty hemp, Nat.cast_zero]
      have : 0 ≤ singleTuranDensity F := singleTuranDensity_nonneg F
      positivity
    · rcases exists_not_embeds_card_edges_eq_singleTuranNumber hemp with ⟨H, hHfree, hHcard⟩
      rw [← hHcard]
      by_contra hgt; push Not at hgt
      have hcard_fin : Fintype.card (Fin n) = n := Fintype.card_fin n
      have hcopy_pos : 0 < #((F.uniformBlowup t).copiesIn H) := by
        have hlo := (hsup H (by rwa [hcard_fin]) (by rw [hcard_fin]; exact hgt.le)).1
        rw [hcard_fin] at hlo
        exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hlo)
      exact hHfree (copiesIn_nonempty_iff_embeds.mp (Finset.card_pos.mp hcopy_pos))
  calc singleTuranDensity (F.uniformBlowup t)
      ≤ (singleTuranNumber (F.uniformBlowup t) n : ℝ) / (n.choose r : ℝ) :=
        singleTuranDensity_le_singleTuranNumber_div_choose (F.uniformBlowup t) hrn
    _ ≤ singleTuranDensity F + δ := (div_le_iff₀ hchoose_pos).mpr hnum_le

/-- **Homomorphism-family Turán density invariance**: for every finite `r`-uniform hypergraph `F`,
`homTuranDensity F = singleTuranDensity F`. -/
theorem homTuranDensity_eq_singleTuranDensity {r : ℕ} {U : Type*} [Fintype U]
    (F : UniformHypergraph r U) :
    homTuranDensity F = singleTuranDensity F := by
  refine le_antisymm (homTuranDensity_le_singleTuranDensity F) ?_
  rcases isEmpty_or_nonempty U with hemp | hne
  · have hzero : singleTuranDensity F = 0 := by
      have hnum : ∀ n : ℕ, singleTuranNumber F n = 0 := fun n ↦ by
        rw [singleTuranNumber_def, turanNumber_def]
        refine Nat.eq_zero_of_le_zero (Finset.sup_le fun H hH ↦ ?_)
        rw [mem_freeHypergraphs_iff, isFree_singletonFamily_iff] at hH
        by_cases hFe : F.edges = ∅
        · exfalso
          exact hH (embeds_iff.mpr ⟨isEmptyElim, isEmbed_iff.mpr ⟨fun u ↦ isEmptyElim u,
            isHom_iff.mpr fun e he ↦ by simp [hFe] at he⟩⟩)
        · rcases ne_empty_iff_nonempty.mp hFe with ⟨e, he⟩
          have he0 : e = ∅ := eq_empty_of_isEmpty e; subst he0
          suffices hHe : H.edges = ∅ by simp [hHe]
          by_contra hHne
          rcases ne_empty_iff_nonempty.mp hHne with ⟨d, hd⟩
          have hd0 : d = ∅ := by
            apply card_eq_zero.mp
            rw [H.edge_card d hd, ← F.edge_card ∅ he, card_empty]
          subst hd0
          exact hH (embeds_iff.mpr ⟨isEmptyElim, isEmbed_iff.mpr ⟨fun u ↦ isEmptyElim u,
            isHom_iff.mpr fun f hf ↦ by
              have hf0 : f = ∅ := eq_empty_of_isEmpty f; subst hf0; simpa using hd⟩⟩)
      exact tendsto_nhds_unique (tendsto_singleTuranNumber_div_choose F) (by simp [hnum])
    rw [hzero]
    exact homTuranDensity_nonneg F
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    set k := Fintype.card U
    have hk_pos : 1 ≤ k := Fintype.card_pos
    rcases exists_supersaturation_family.{0} (finite_homQuotientFamily F) hδ with
      ⟨η, hη, N₁, hsup⟩
    let η₀ : ℝ := min η 1
    have hη₀_pos : 0 < η₀ := lt_min hη zero_lt_one
    have hη₀_le_one : η₀ ≤ 1 := min_le_right _ _
    have hη₀_le_η : η₀ ≤ η := min_le_left _ _
    have hη₀pow_pos : 0 < η₀ ^ (k ^ k) := pow_pos hη₀_pos (k ^ k)
    let M : ℕ := Nat.ceil (((k * k).choose 2 : ℝ) / η₀ ^ (k ^ k)) + 1
    let n : ℕ := max N₁ (max r M)
    have hN₁ : N₁ ≤ n := le_max_left _ _
    have hrn : r ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
    have hMn : M ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) hMn)
    have hchoose_pos : (0 : ℝ) < (n.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hrn)
    have hnum_le : (singleTuranNumber F n : ℝ) ≤ (homTuranDensity F + δ) * (n.choose r : ℝ) := by
      by_cases hemp : F.Embeds (empty r (Fin n))
      · rw [singleTuranNumber_eq_zero_of_embeds_empty hemp, Nat.cast_zero]
        have : 0 ≤ homTuranDensity F := homTuranDensity_nonneg F
        positivity
      · rcases exists_not_embeds_card_edges_eq_singleTuranNumber hemp with ⟨H, hHfree, hHcard⟩
        rw [← hHcard]
        by_contra hgt; push Not at hgt
        have hcard_fin : Fintype.card (Fin n) = n := Fintype.card_fin n
        rw [homTuranDensity_def] at hgt
        rcases hsup H (by rwa [hcard_fin]) (by rw [hcard_fin]; exact hgt.le) with
          ⟨F', hF'mem, hcopy_F', hinj_F'⟩
        rw [hcard_fin] at hcopy_F'
        rcases mem_homQuotientFamily_iff_le.mp hF'mem with ⟨hk'k, φ, hφ⟩
        have hk'_pos : 1 ≤ F'.1 := by
          by_contra h0; push Not at h0
          have hF'0 : F'.1 = 0 := by omega
          rcases hne with ⟨u₀⟩
          exact Fin.elim0 (hF'0 ▸ φ u₀)
        have hhom_F' : η * (Fintype.card (Fin n) : ℝ) ^ Fintype.card (Fin F'.1) ≤
            (F'.2.homCount H : ℝ) := by
          have hle : F'.2.injHomCount H ≤ F'.2.homCount H := injHomCount_le_homCount
          have hle_real : (#(F'.2.copiesIn H) : ℝ) ≤ (F'.2.homCount H : ℝ) := by
            exact_mod_cast hinj_F'.trans hle
          rw [hcard_fin, Fintype.card_fin]
          exact hcopy_F'.trans hle_real
        have hblow := pow_sub_le_injHomCount_uniformBlowup F'.2 H hk_pos hη.le hhom_F'
        rw [hcard_fin, Fintype.card_fin] at hblow
        have hpow_le_kk : k ^ F'.1 ≤ k ^ k := Nat.pow_le_pow_right hk_pos hk'k
        have hη_chain : η₀ ^ (k ^ k) ≤ η ^ (k ^ F'.1) :=
          (pow_le_pow_of_le_one hη₀_pos.le hη₀_le_one hpow_le_kk).trans
            (pow_le_pow_left₀ hη₀_pos.le hη₀_le_η (k ^ F'.1))
        have hchoose_le : ((F'.1 * k).choose 2 : ℝ) ≤ ((k * k).choose 2 : ℝ) :=
          Nat.cast_le.mpr (Nat.choose_le_choose 2 (Nat.mul_le_mul_right k hk'k))
        have hgt_ceil : ((k * k).choose 2 : ℝ) / η₀ ^ (k ^ k) < (n : ℝ) := by
          have h1 : ((k * k).choose 2 : ℝ) / η₀ ^ (k ^ k) < (M : ℝ) := by
            dsimp only [M]; push_cast
            linarith [Nat.le_ceil (((k * k).choose 2 : ℝ) / η₀ ^ (k ^ k))]
          exact lt_of_lt_of_le h1 (Nat.cast_le.mpr hMn)
        have hratio_lt : (((F'.1 * k).choose 2 : ℝ) / (n : ℝ)) < η ^ (k ^ F'.1) := by
          have hstep_ceil : ((k * k).choose 2 : ℝ) < η₀ ^ (k ^ k) * (n : ℝ) :=
            ((div_lt_iff₀ hη₀pow_pos).mp hgt_ceil).trans_eq (mul_comm _ _)
          calc (((F'.1 * k).choose 2 : ℝ) / (n : ℝ))
              ≤ ((k * k).choose 2 : ℝ) / (n : ℝ) := by gcongr
            _ < η₀ ^ (k ^ k) := (div_lt_iff₀ hn_pos).mpr hstep_ceil
            _ ≤ η ^ (k ^ F'.1) := hη_chain
        have hinj_pos : (0 : ℝ) < ((F'.2.uniformBlowup k).injHomCount H : ℝ) := by
          have hpos_lhs : (0 : ℝ) <
              (η ^ (k ^ F'.1) - (((F'.1 * k).choose 2 : ℝ) / (n : ℝ))) * (n : ℝ) ^ (F'.1 * k) :=
            mul_pos (sub_pos.mpr hratio_lt) (pow_pos hn_pos _)
          linarith
        have hinj_nat_pos : 0 < (F'.2.uniformBlowup k).injHomCount H :=
          Nat.cast_pos.mp hinj_pos
        rw [injHomCount_def, Finset.card_pos] at hinj_nat_pos
        rcases hinj_nat_pos with ⟨g, hg⟩
        have hemb_H : (F'.2.uniformBlowup k).Embeds H :=
          embeds_iff.mpr ⟨g, isEmbed_iff.mpr ⟨g.injective, (mem_filter.mp hg).2⟩⟩
        exact hHfree (embeds_trans (embeds_uniformBlowup_of_isHom hφ) hemb_H)
    calc singleTuranDensity F
        ≤ (singleTuranNumber F n : ℝ) / (n.choose r : ℝ) :=
          singleTuranDensity_le_singleTuranNumber_div_choose F hrn
      _ ≤ homTuranDensity F + δ := (div_le_iff₀ hchoose_pos).mpr hnum_le

/-- **Linear-size one-vertex blow-up supersaturation**: for every finite `r`-uniform hypergraph `F`
and every `δ > 0`, there exist `ε > 0` and `n₀ : ℕ` such that for every `v : U` and every
`r`-uniform hypergraph `H` on `n ≥ n₀` vertices with at least `(π(F) + δ) * n.choose r` edges,
`F.blowupVertex v ⌈ε * n⌉₊` embeds into `H`. -/
theorem exists_embeds_blowupVertex_ceil.{u} {r : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (F : UniformHypergraph r U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ,
      ∀ (v : U) {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph r V),
        n₀ ≤ Fintype.card V →
        (singleTuranDensity F + δ) * ((Fintype.card V).choose r : ℝ) ≤ (#H.edges : ℝ) →
        (F.blowupVertex v ⌈ε * (Fintype.card V : ℝ)⌉₊).Embeds H := by
  classical
  rcases isEmpty_or_nonempty U with hemp | hne
  · exact ⟨1, zero_lt_one, 1, fun v ↦ isEmptyElim v⟩
  · set k := Fintype.card U
    have hk_pos : 1 ≤ k := Fintype.card_pos
    rcases exists_supersaturation_single.{u} F hδ with ⟨ε, hε, N₀, hsup⟩
    refine ⟨ε, hε, max N₀ 1, fun v {V} _ _ H hn hE ↦ ?_⟩
    set n := Fintype.card V
    have hN₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    rcases hsup H hN₀ hE with ⟨hcopy_lo, hinj_ge⟩
    have hinj_lo : ε * (n : ℝ) ^ k ≤ (F.injHomCount H : ℝ) :=
      hcopy_lo.trans (Nat.cast_le.mpr hinj_ge)
    set m := ⌈ε * (n : ℝ)⌉₊
    have hm_pos : 1 ≤ m := Nat.ceil_pos.mpr (mul_pos hε hn_pos)
    rw [embeds_blowupVertex_iff hm_pos]
    let HomEmb : Finset (U ↪ V) := univ.filter fun f : U ↪ V ↦ F.IsHom H f
    have hHomEmb_card : #HomEmb = F.injHomCount H := (injHomCount_def F H).symm
    let res (f : U ↪ V) : {u : U // u ≠ v} ↪ V :=
      (Function.Embedding.subtype (· ≠ v)).trans f
    let Base : Finset ({u : U // u ≠ v} ↪ V) := HomEmb.image res
    have hBase_ne : Base.Nonempty := by
      rw [image_nonempty, ← Finset.card_pos, hHomEmb_card]
      exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hinj_lo)
    have hBase_le : (#Base : ℝ) ≤ (n : ℝ) ^ (k - 1) := by
      have hcard_compl : Fintype.card {u : U // u ≠ v} = k - 1 := by
        have h := Fintype.card_subtype_compl (p := fun u : U ↦ u = v)
        simp only [Fintype.card_subtype_eq] at h
        exact h
      have hcard_le : #Base ≤ n.descFactorial (k - 1) := by
        calc #Base ≤ #(univ : Finset ({u : U // u ≠ v} ↪ V)) := card_le_univ Base
          _ = Fintype.card ({u : U // u ≠ v} ↪ V) := card_univ
          _ = n.descFactorial (Fintype.card {u : U // u ≠ v}) := Fintype.card_embedding_eq
          _ = n.descFactorial (k - 1) := by rw [hcard_compl]
      exact (Nat.cast_le.mpr (hcard_le.trans (Nat.descFactorial_le_pow n (k - 1)))).trans_eq
        (by simp)
    have hex_fib : ∃ ψ₀ ∈ Base, m ≤ #(HomEmb.filter fun f ↦ res f = ψ₀) := by
      by_contra hall; push Not at hall
      have hlt_real : ∀ ψ₀ ∈ Base, (#(HomEmb.filter fun f ↦ res f = ψ₀) : ℝ) < ε * (n : ℝ) :=
        fun ψ₀ hψ₀ ↦ Nat.lt_ceil.mp (hall ψ₀ hψ₀)
      have hsum_eq : (#HomEmb : ℝ) = ∑ ψ₀ ∈ Base, (#(HomEmb.filter fun f ↦ res f = ψ₀) : ℝ) := by
        rw [← Nat.cast_sum]
        congr 1
        exact card_eq_sum_card_fiberwise (f := res) (t := Base) fun f hf ↦ mem_image_of_mem res hf
      have hsum_lt : (#HomEmb : ℝ) < (#Base : ℝ) * (ε * (n : ℝ)) := by
        rw [hsum_eq]
        calc ∑ ψ₀ ∈ Base, (#(HomEmb.filter fun f ↦ res f = ψ₀) : ℝ)
            < ∑ _ψ₀ ∈ Base, (ε * (n : ℝ)) := sum_lt_sum_of_nonempty hBase_ne hlt_real
          _ = (#Base : ℝ) * (ε * (n : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      have hbound_top : (#Base : ℝ) * (ε * (n : ℝ)) ≤ ε * (n : ℝ) ^ k := by
        calc (#Base : ℝ) * (ε * (n : ℝ))
            ≤ (n : ℝ) ^ (k - 1) * (ε * (n : ℝ)) :=
              mul_le_mul_of_nonneg_right hBase_le (by positivity)
          _ = ε * ((n : ℝ) ^ (k - 1) * (n : ℝ)) := by ring
          _ = ε * (n : ℝ) ^ k := by rw [← pow_succ, show k - 1 + 1 = k by omega]
      rw [hHomEmb_card] at hsum_lt
      linarith
    rcases hex_fib with ⟨ψ₀, -, hfib_ge⟩
    let Fib : Finset (U ↪ V) := HomEmb.filter fun f ↦ res f = ψ₀
    let T_all : Finset V := Fib.image fun f ↦ f v
    have hTall_card : #T_all = #Fib := by
      refine card_image_of_injOn fun f₁ hf₁ f₂ hf₂ hEq ↦ ?_
      ext u
      by_cases huv : u = v
      · rw [huv]; exact hEq
      · have h1 : f₁ u = ψ₀ ⟨u, huv⟩ :=
          DFunLike.congr_fun (mem_filter.mp (mem_coe.mp hf₁)).2 ⟨u, huv⟩
        have h2 : f₂ u = ψ₀ ⟨u, huv⟩ :=
          DFunLike.congr_fun (mem_filter.mp (mem_coe.mp hf₂)).2 ⟨u, huv⟩
        exact h1.trans h2.symm
    have hTall_ge : m ≤ #T_all := hTall_card ▸ hfib_ge
    rcases exists_subset_card_eq hTall_ge with ⟨T, hTsub, hTcard⟩
    refine ⟨ψ₀, T, ψ₀.injective, hTcard, fun u huT ↦ ?_, fun t ht ↦ ?_⟩
    · rcases mem_image.mp (hTsub huT) with ⟨f, hf, hfv⟩
      have hfu : f u.val = ψ₀ u := DFunLike.congr_fun (mem_filter.mp hf).2 u
      exact u.property (f.injective (hfu.trans hfv.symm))
    · rcases mem_image.mp (hTsub ht) with ⟨f, hf, rfl⟩
      have heq_f : (fun u : U ↦ if hu : u = v then f v else ψ₀ ⟨u, hu⟩) = f := by
        funext u
        by_cases hu : u = v
        · simp [hu]
        · simp only [hu, ↓reduceDIte]
          exact (DFunLike.congr_fun (mem_filter.mp hf).2 ⟨u, hu⟩).symm
      rw [heq_f]
      exact (mem_filter.mp (mem_filter.mp hf).1).2

/-- **Single-vertex blow-up invariance of Turán density**: for every finite `r`-uniform hypergraph
`F`, vertex `v : U`, and integer `m ≥ 1`,
`singleTuranDensity (F.blowupVertex v m) = singleTuranDensity F`. -/
theorem singleTuranDensity_blowupVertex {r m : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (F : UniformHypergraph r U) (v : U) (hm : 1 ≤ m) :
    singleTuranDensity (F.blowupVertex v m) = singleTuranDensity F := by
  have hemb_lo : F.Embeds (F.blowupVertex v m) :=
    isIso_embeds (isIso_iff.mpr ⟨(F.blowupVertexOneIso v).symm⟩) (F.blowupVertex_embeds_mono v hm)
  let g : ({u : U // u ≠ v} ⊕ Fin m) → U × Fin m :=
    Sum.elim (fun u ↦ (u.val, ⟨0, hm⟩)) (fun i ↦ (v, i))
  have hginj : Function.Injective g := by
    rintro (u₁ | i₁) (u₂ | i₂) hEq
    · exact congrArg Sum.inl (Subtype.ext (Prod.mk.inj hEq).1)
    · exact absurd (Prod.mk.inj hEq).1 u₁.property
    · exact absurd (Prod.mk.inj hEq).1.symm u₂.property
    · exact congrArg Sum.inr (Prod.mk.inj hEq).2
  have hproj : Prod.fst ∘ g = blowupVertexProj v := by funext x; cases x <;> simp [g]
  have hemb_hi : (F.blowupVertex v m).Embeds (F.uniformBlowup m) :=
    embeds_iff.mpr ⟨g, isEmbed_iff.mpr ⟨hginj, isHom_iff.mpr fun e he ↦ by
      rcases mem_edges_blowupVertex_iff.mp he with ⟨her, heF⟩
      exact mem_edges_uniformBlowup_iff.mpr
        ⟨by rwa [card_image_of_injective e hginj], by rwa [image_image, hproj]⟩⟩⟩
  refine le_antisymm ?_ (singleTuranDensity_mono_of_embeds hemb_lo)
  exact (singleTuranDensity_mono_of_embeds hemb_hi).trans_eq (singleTuranDensity_uniformBlowup F hm)

end BlowupHomAndOneVertex

/-! ### 3. Minimum-degree reduction for Turán density upper bounds -/

section MinDegreeReduction

private lemma card_edges_induce_eq_add_degree {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) (S : Finset V) (v : ↥S) :
    #(H.induce S).edges =
      #(H.induce (S.erase v.val)).edges +
        (H.restrictSubhypergraph S (H.induce S).edges Subset.rfl).degree v := by
  let HS := H.restrictSubhypergraph S (H.induce S).edges Subset.rfl
  rw [card_eq_sum_ones (H.induce S).edges,
    ← sum_filter_add_sum_filter_not (H.induce S).edges (fun e : Finset V ↦ v.val ∈ e) (fun _ ↦ 1),
    ← card_eq_sum_ones, ← card_eq_sum_ones, add_comm]
  congr 1
  · congr 1; ext e
    simp only [mem_filter, mem_induce_edges_iff, subset_erase]
    exact ⟨fun ⟨⟨heH, heS⟩, hv⟩ ↦ ⟨heH, heS, hv⟩, fun ⟨heH, heS, hv⟩ ↦ ⟨⟨heH, heS⟩, hv⟩⟩
  · rw [degree_def, incEdges_def]
    refine card_bij (fun e _ ↦ e.subtype (· ∈ S)) ?_ ?_ ?_
    · intro e he
      rcases mem_filter.mp he with ⟨heS, hv⟩
      refine mem_filter.mpr ⟨?_, mem_subtype.mpr hv⟩
      rw [mem_edges_restrictSubhypergraph_iff,
        subtype_image_val_eq (mem_induce_edges_iff.mp heS).2]
      exact heS
    · intro e₁ he₁ e₂ he₂ hEq
      have h1 := congrArg (fun d : Finset ↥S ↦ d.image Subtype.val) hEq
      rw [subtype_image_val_eq (mem_induce_edges_iff.mp (mem_filter.mp he₁).1).2,
        subtype_image_val_eq (mem_induce_edges_iff.mp (mem_filter.mp he₂).1).2] at h1
      exact h1
    · intro d hd
      rcases mem_filter.mp hd with ⟨hdHS, hvd⟩
      have himgS := mem_edges_restrictSubhypergraph_iff.mp hdHS
      refine ⟨d.image Subtype.val, mem_filter.mpr ⟨himgS, mem_image_of_mem _ hvd⟩, ?_⟩
      ext ⟨x, hxS⟩
      simp only [mem_subtype, mem_image, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hxS, hx⟩⟩

/-- **Minimum-degree reduction for Turán density upper bounds**: for `1 ≤ r` and `0 ≤ d`, if for
every `ε > 0` every sufficiently large nonempty `r`-uniform hypergraph `H` with minimum degree
`δ(H) ≥ (d + ε) * n.choose (r - 1)` embeds `F`, then `singleTuranDensity F ≤ d`. -/
theorem singleTuranDensity_le_of_eventually_minDegree_embeds {r : ℕ} (hr : 1 ≤ r)
    {U : Type*} [Fintype U] (F : UniformHypergraph r U) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ,
      ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (H : UniformHypergraph r V),
        n₀ ≤ Fintype.card V →
        (d + ε) * ((Fintype.card V).choose (r - 1) : ℝ) ≤ (H.minDegree : ℝ) →
        F.Embeds H) :
    singleTuranDensity F ≤ d := by
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  rcases h (η / 2) (half_pos hη) with ⟨n₀, hn₀⟩
  let N₀ : ℕ := max n₀ (max r 1)
  have hn₀N₀ : n₀ ≤ N₀ := le_max_left _ _
  have hrN₀ : r ≤ N₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have h1N₀ : 1 ≤ N₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hdη_pos : 0 < d + η / 2 := by linarith
  have hstep_bound : ∀ {n : ℕ} (H : UniformHypergraph r (Fin n)),
      ¬ F.Embeds H → N₀ < n →
      (#H.edges : ℝ) ≤ (N₀.choose r : ℝ) + (d + η / 2) * ((n + 1).choose r : ℝ) := by
    intro n H hHfree hNn
    have hind : ∀ k : ℕ, N₀ + k ≤ n →
        ∃ S : Finset (Fin n), #S = n - k ∧
          (#H.edges : ℝ) ≤ (#(H.induce S).edges : ℝ) +
            (d + η / 2) * ∑ m ∈ Finset.Ico (n - k) n, ((m + 1).choose (r - 1) : ℝ) := by
      intro k
      induction k with
      | zero =>
          intro _
          exact ⟨univ, by simp, by simp [induce_univ]⟩
      | succ k ih =>
          intro hk
          rcases ih (by omega) with ⟨S, hScard, hSbound⟩
          set m := n - (k + 1)
          have hmsub : n - k = m + 1 := by omega
          rw [hmsub] at hScard hSbound
          let HS := H.restrictSubhypergraph S (H.induce S).edges Subset.rfl
          have hcardS : Fintype.card ↥S = m + 1 := by rw [Fintype.card_coe, hScard]
          have hneS : Nonempty ↥S := Fintype.card_pos_iff.mp (by omega)
          have hHSfree : ¬ F.Embeds HS := fun hemb ↦
            hHfree (embeds_trans hemb (restrictSubhypergraph_embeds H S _ Subset.rfl))
          have hmin_lt : (HS.minDegree : ℝ) < (d + η / 2) * ((m + 1).choose (r - 1) : ℝ) := by
            by_contra hge; push Not at hge
            exact hHSfree (hn₀ HS (by rw [hcardS]; omega) (by rw [hcardS]; exact hge))
          have hmin_mem : HS.minDegree ∈ univ.image HS.degree := by
            rw [minDegree_def]
            exact min'_mem _ (univ_nonempty.image HS.degree)
          rcases mem_image.mp hmin_mem with ⟨v, -, hvdeg⟩
          let S' := S.erase v.val
          have hS'card : #S' = m := by rw [card_erase_of_mem v.property, hScard, Nat.add_sub_cancel]
          have hsplit : (#(H.induce S).edges : ℝ) =
              (#(H.induce S').edges : ℝ) + (HS.minDegree : ℝ) := by
            rw [← hvdeg]
            exact_mod_cast card_edges_induce_eq_add_degree H S v
          have hico : Finset.Ico m n = insert m (Finset.Ico (m + 1) n) := by
            ext x; simp only [Finset.mem_Ico, mem_insert]; omega
          have hnotmem : m ∉ Finset.Ico (m + 1) n := by simp
          refine ⟨S', hS'card, ?_⟩
          rw [hico, sum_insert hnotmem]
          linarith
    rcases hind (n - N₀) (by omega) with ⟨S, hScard, hSbound⟩
    have hn_sub : n - (n - N₀) = N₀ := by omega
    rw [hn_sub] at hScard hSbound
    have hSle : (#(H.induce S).edges : ℝ) ≤ (N₀.choose r : ℝ) := by
      have hle := (H.restrictSubhypergraph S (H.induce S).edges Subset.rfl).card_edges_le
      rw [card_edges_restrictSubhypergraph, Fintype.card_coe, hScard] at hle
      exact Nat.cast_le.mpr hle
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
    simp only [Nat.add_sub_cancel_right] at hSbound
    have hpascal : ∀ m : ℕ, ((m + 1).choose r' : ℝ) =
        ((m + 2).choose (r' + 1) : ℝ) - ((m + 1).choose (r' + 1) : ℝ) := fun m ↦ by
      have hp : ((m + 2).choose (r' + 1) : ℝ) =
          ((m + 1).choose (r' + 1) : ℝ) + ((m + 1).choose r' : ℝ) := by
        norm_cast; exact (Nat.choose_succ_succ (m + 1) r').trans (add_comm _ _)
      linarith
    have htelescope : ∑ m ∈ Finset.Ico N₀ n, ((m + 1).choose r' : ℝ) ≤
        ((n + 1).choose (r' + 1) : ℝ) := by
      have hsum_eq : ∑ m ∈ Finset.Ico N₀ n, ((m + 1).choose r' : ℝ) =
          ∑ m ∈ Finset.Ico N₀ n,
            (((m + 1 + 1).choose (r' + 1) : ℝ) - ((m + 1).choose (r' + 1) : ℝ)) :=
        sum_congr rfl fun m _ ↦ hpascal m
      rw [hsum_eq, Finset.sum_Ico_sub (fun m ↦ ((m + 1).choose (r' + 1) : ℝ)) (by omega)]
      linarith [show (0 : ℝ) ≤ ((N₀ + 1).choose (r' + 1) : ℝ) by positivity]
    have hmul_le : (d + η / 2) * ∑ m ∈ Finset.Ico N₀ n, ((m + 1).choose r' : ℝ) ≤
        (d + η / 2) * ((n + 1).choose (r' + 1) : ℝ) :=
      mul_le_mul_of_nonneg_left htelescope hdη_pos.le
    linarith
  have hnum_le : ∀ n : ℕ, N₀ < n →
      (singleTuranNumber F n : ℝ) ≤ (N₀.choose r : ℝ) + (d + η / 2) * ((n + 1).choose r : ℝ) := by
    intro n hNn
    by_cases hemp : F.Embeds (empty r (Fin n))
    · rw [singleTuranNumber_eq_zero_of_embeds_empty hemp, Nat.cast_zero]
      positivity
    · rcases exists_not_embeds_card_edges_eq_singleTuranNumber hemp with ⟨H, hHfree, hHcard⟩
      rw [← hHcard]
      exact hstep_bound H hHfree hNn
  have hr_ne : r ≠ 0 := by omega
  have hpow_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ r) atTop atTop :=
    (tendsto_pow_atTop hr_ne).comp tendsto_natCast_atTop_atTop
  have hchoose_top : Tendsto (fun n : ℕ ↦ (n.choose r : ℝ)) atTop atTop := by
    have h1 := (tendsto_factorial_mul_choose_div_pow r).pos_mul_atTop zero_lt_one hpow_top
    have h2 : Tendsto (fun n : ℕ ↦ (r.factorial : ℝ) * (n.choose r : ℝ)) atTop atTop := by
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hpow0 : (n : ℝ) ^ r ≠ 0 := pow_ne_zero r (Nat.cast_pos.mpr hn).ne'
      field_simp [hpow0]
    have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
    refine (h2.const_mul_atTop (inv_pos.mpr hfac_pos)).congr fun n ↦ ?_
    simp [hfac_pos.ne']
  have hlim_zero : Tendsto (fun n : ℕ ↦ (N₀.choose r : ℝ) / (n.choose r : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hchoose_top
  have hlim_ratio : Tendsto (fun n : ℕ ↦ ((n + 1).choose r : ℝ) / (n.choose r : ℝ))
      atTop (nhds 1) := by
    have hnum_tendsto : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds (x := (1 : ℝ)).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    have hden_tendsto : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ) - (r : ℝ) / (n : ℝ))
        atTop (nhds 1) := by
      simpa using hnum_tendsto.sub
        ((tendsto_const_nhds (x := (r : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    have hdiv := hnum_tendsto.div hden_tendsto one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop (max r 1)] with n hn
    have hrn : r ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn1).ne'
    have hc0 : (n.choose r : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hrn)).ne'
    have hsub_pos : (0 : ℝ) < ((n + 1 - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hbinom : ((n + 1 : ℕ) : ℝ) * (n.choose r : ℝ) =
        ((n + 1).choose r : ℝ) * ((n + 1 - r : ℕ) : ℝ) := by
      exact_mod_cast succ_mul_choose_eq_choose_mul_sub hrn
    have hsub_cast : ((n + 1 - r : ℕ) : ℝ) = (n : ℝ) + 1 - (r : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    calc ((1 : ℝ) + 1 / (n : ℝ)) / ((1 : ℝ) + 1 / (n : ℝ) - (r : ℝ) / (n : ℝ))
        = ((n : ℝ) + 1) / ((n : ℝ) + 1 - (r : ℝ)) := by field_simp [hn0]
      _ = ((n + 1 : ℕ) : ℝ) / ((n + 1 - r : ℕ) : ℝ) := by rw [Nat.cast_add, Nat.cast_one, hsub_cast]
      _ = ((n + 1).choose r : ℝ) / (n.choose r : ℝ) := by
            rw [div_eq_div_iff hsub_pos.ne' hc0]
            linarith
  have hlim_rhs : Tendsto (fun n : ℕ ↦
      (N₀.choose r : ℝ) / (n.choose r : ℝ) +
        (d + η / 2) * (((n + 1).choose r : ℝ) / (n.choose r : ℝ)))
      atTop (nhds (d + η / 2)) := by
    simpa using hlim_zero.add (tendsto_const_nhds.mul hlim_ratio)
  have hle_lim : singleTuranDensity F ≤ d + η / 2 := by
    refine le_of_tendsto_of_tendsto (tendsto_singleTuranNumber_div_choose F) hlim_rhs ?_
    filter_upwards [eventually_gt_atTop N₀] with n hn
    have hrn : r ≤ n := by omega
    have hc_pos : (0 : ℝ) < (n.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hrn)
    calc (singleTuranNumber F n : ℝ) / (n.choose r : ℝ)
        ≤ ((N₀.choose r : ℝ) + (d + η / 2) * ((n + 1).choose r : ℝ)) / (n.choose r : ℝ) :=
          div_le_div_of_nonneg_right (hnum_le n hn) hc_pos.le
      _ = (N₀.choose r : ℝ) / (n.choose r : ℝ) +
            (d + η / 2) * (((n + 1).choose r : ℝ) / (n.choose r : ℝ)) := by ring
  linarith

end MinDegreeReduction

/-! ### 4. Non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

/-- Non-vacuous `2`-blow-up invariance witness on `K_4^{(3)}`:
`2 / 9 ≤ singleTuranDensity ((complete 3 (Fin 4)).uniformBlowup 2)`. -/
theorem singleTuranDensity_uniformBlowup_complete_three_fin4 :
    (2 : ℝ) / 9 ≤ singleTuranDensity ((complete 3 (Fin 4)).uniformBlowup 2) := by
  rw [singleTuranDensity_uniformBlowup (complete 3 (Fin 4)) (by decide : 1 ≤ 2)]
  have hlo := factorial_div_pow_le_singleTuranDensity_of_not_isPartite
    (by decide : 1 ≤ 3) not_isPartite_complete_three_fin4
  have hval : ((Nat.factorial 3 : ℝ) / (3 : ℝ) ^ 3) = 2 / 9 := by norm_num
  linarith

/-- Hypothesis sharpness for `1 ≤ m` in `singleTuranDensity_blowupVertex`: at `m = 0`,
`singleTuranDensity ((complete 3 (Fin 4)).blowupVertex 0 0) = 0`, whereas
`singleTuranDensity (complete 3 (Fin 4)) ≠ 0`. -/
theorem singleTuranDensity_blowupVertex_zero_ne :
    singleTuranDensity ((complete 3 (Fin 4)).blowupVertex 0 0) ≠
      singleTuranDensity (complete 3 (Fin 4)) := by
  let c : ({u : Fin 4 // u ≠ 0} ⊕ Fin 0) → Fin 3 :=
    Sum.elim (fun u ↦ ⟨u.val.val - 1, by
      have hlt : u.val.val < 4 := u.val.isLt
      have hne : u.val.val ≠ 0 := fun h ↦ u.property (Fin.ext h)
      omega⟩) Fin.elim0
  have hcinj : Function.Injective c := by
    rintro (u₁ | i₁) (u₂ | i₂) hEq
    · have hne1 : u₁.val.val ≠ 0 := fun h ↦ u₁.property (Fin.ext h)
      have hne2 : u₂.val.val ≠ 0 := fun h ↦ u₂.property (Fin.ext h)
      have hv : u₁.val.val - 1 = u₂.val.val - 1 := congrArg Fin.val hEq
      exact congrArg Sum.inl (Subtype.ext (Fin.ext (by omega)))
    · exact Fin.elim0 i₂
    · exact Fin.elim0 i₁
    · exact Fin.elim0 i₁
  have hzero : singleTuranDensity ((complete 3 (Fin 4)).blowupVertex 0 0) = 0 :=
    singleTuranDensity_eq_zero_of_isPartite (isPartite_iff.mpr ⟨c, fun _ _ ↦ hcinj.injOn⟩)
  have hlo := factorial_div_pow_le_singleTuranDensity_of_not_isPartite
    (by decide : 1 ≤ 3) not_isPartite_complete_three_fin4
  have hpos : (0 : ℝ) < (Nat.factorial 3 : ℝ) / (3 : ℝ) ^ 3 := by norm_num
  linarith

end Witnesses

end TauCeti.UniformHypergraph
