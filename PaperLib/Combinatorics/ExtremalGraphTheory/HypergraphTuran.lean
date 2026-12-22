module

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Positivity

/-!
# Extremal Bounds for Complete Multipartite Uniform Hypergraphs

This module constructs the canonical complete `r`-partite `r`-uniform hypergraph
`K^{(r)}_{s_1, …, s_r}` on `TauCeti.UniformHypergraph` and proves Erdős's 1964 Turán-type
upper bound on its extremal number, together with the tripartite 3-uniform specialization:

1. **Complete multipartite hypergraphs**: `TauCeti.UniformHypergraph.completeMultipartite` on the
   disjoint union `Σ i : Fin r, Fin (s i)`, with edge-membership, edge-count, and embedding
   characterizations.
2. **Erdős's theorem (1964)**: for every `r ≥ 2` and positive part sizes `s : Fin r → ℕ`, every
   `r`-uniform hypergraph `H` on `n` vertices containing no embedded copy of
   `completeMultipartite s` satisfies
   `#H.edges ≤ ((s_{r-1} - 1) + (∑_{i < r-1} s_i)^2)^(1/P) * n^(r - 1/P)`
   where `P = ∏_{i < r-1} s_i` (`card_edges_le_explicit_of_not_embeds_completeMultipartite`),
   yielding the existential bound `exists_card_edges_le_of_not_embeds_completeMultipartite`.
3. **Complete tripartite 3-uniform specialization**: for positive integers `a, b, c`, every
   3-uniform hypergraph on `n` vertices containing no complete tripartite subhypergraph
   `K^{(3)}_{a, b, c}` has at most `C * n ^ (3 - 1 / (a * b))` edges.
4. **Polylogarithmic supersaturation**: for every `r ≥ 2` and `c > 0`, there exist `δ > 0` and
   `N₀ ≥ 2` such that every `r`-uniform hypergraph `H` on `n ≥ N₀` vertices with at least
   `c * n ^ r` edges contains an embedded copy of `K^{(r)}_{b, …, b}` for some
   `b ≥ δ * (Real.log n) ^ (1 / (r - 1))`.

## Main declarations

- `TauCeti.UniformHypergraph.completeMultipartite`, `completeMultipartite_edges_def`,
  `mem_completeMultipartite_edges_iff`, `card_completeMultipartite_edges`,
  `embeds_completeMultipartite_iff`
- `TauCeti.UniformHypergraph.card_edges_le_explicit_of_not_embeds_completeMultipartite`,
  `exists_card_edges_le_of_not_embeds_completeMultipartite`
- `TauCeti.UniformHypergraph.exists_card_edges_le_of_not_completeTripartite`
- `TauCeti.UniformHypergraph.exists_embeds_completeMultipartite_polylog_of_card_edges_ge`

## References

- P. Erdős, *On extremal problems of graphs and generalized graphs*, Israel J. Math. **2** (1964),
  183–190.
- Y. Zhao, *Graph Theory and Additive Combinatorics*, Cambridge University Press (2023), §1.4.
* J. Neves, G. Varejão, *Degree and regularity of Eulerian ideals of hypergraphs*,
  arXiv:2202.07000 (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### 1. Complete Multipartite `r`-Uniform Hypergraph -/

/-- The **complete `r`-partite `r`-uniform hypergraph** `K^{(r)}_{s_0, …, s_{r-1}}` on vertex set
`Σ i : Fin r, Fin (s i)`, whose hyperedges are all `r`-sets selecting one vertex from each part. -/
def completeMultipartite {r : ℕ} (s : Fin r → ℕ) :
    UniformHypergraph r (Σ i : Fin r, Fin (s i)) where
  edges :=
    Finset.univ.image fun g : (i : Fin r) → Fin (s i) ↦ Finset.univ.image fun i ↦ ⟨i, g i⟩
  edge_card := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨g, -, rfl⟩
    rw [Finset.card_image_of_injective _ (fun i j hij ↦ by injection hij), Finset.card_fin]

/-- Definitional unfolding of the edge set of `completeMultipartite s`. -/
lemma completeMultipartite_edges_def {r : ℕ} (s : Fin r → ℕ) :
    (completeMultipartite s).edges =
      Finset.univ.image fun g : (i : Fin r) → Fin (s i) ↦ Finset.univ.image fun i ↦ ⟨i, g i⟩ := by
  rfl

/-- Membership characterization for hyperedges of `completeMultipartite s`. -/
lemma mem_completeMultipartite_edges_iff {r : ℕ} (s : Fin r → ℕ)
    {e : Finset (Σ i : Fin r, Fin (s i))} :
    e ∈ (completeMultipartite s).edges ↔
      ∃ g : (i : Fin r) → Fin (s i),
        Finset.univ.image (fun i ↦ (⟨i, g i⟩ : Σ i, Fin (s i))) = e := by
  simp [completeMultipartite_edges_def]

/-- The complete `r`-partite hypergraph `K^{(r)}_{s_0, …, s_{r-1}}` has `∏ i, s i` hyperedges. -/
theorem card_completeMultipartite_edges {r : ℕ} (s : Fin r → ℕ) :
    #(completeMultipartite s).edges = ∏ i : Fin r, s i := by
  rw [completeMultipartite_edges_def, Finset.card_image_of_injective]
  · simp [Fintype.card_pi]
  · intro g₁ g₂ h
    dsimp only at h
    funext i
    have hmem : (⟨i, g₁ i⟩ : Σ j, Fin (s j)) ∈
        Finset.univ.image (fun j ↦ (⟨j, g₂ j⟩ : Σ j, Fin (s j))) := by
      rw [← h]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rcases Finset.mem_image.mp hmem with ⟨j, -, hj⟩
    injection hj with hji hval
    subst hji
    exact eq_of_heq hval.symm

/-- Embedding characterization for `completeMultipartite s` into an `r`-uniform hypergraph `H`. -/
theorem embeds_completeMultipartite_iff {r : ℕ} {V : Type*} [DecidableEq V]
    (s : Fin r → ℕ) (H : UniformHypergraph r V) :
    (completeMultipartite s).Embeds H ↔
      ∃ f : (Σ i : Fin r, Fin (s i)) → V,
        Function.Injective f ∧
        ∀ g : (i : Fin r) → Fin (s i), (Finset.univ.image fun i ↦ f ⟨i, g i⟩) ∈ H.edges := by
  rw [embeds_iff]
  constructor
  · rintro ⟨f, hf⟩
    rcases isEmbed_iff.mp hf with ⟨hf_inj, hf_hom⟩
    refine ⟨f, hf_inj, fun g ↦ ?_⟩
    have he := (isHom_iff.mp hf_hom) (Finset.univ.image fun i ↦ ⟨i, g i⟩)
      ((mem_completeMultipartite_edges_iff s).mpr ⟨g, rfl⟩)
    rwa [Finset.image_image] at he
  · rintro ⟨f, hf_inj, hf_edges⟩
    refine ⟨f, isEmbed_iff.mpr ⟨hf_inj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
    rcases (mem_completeMultipartite_edges_iff s).mp he with ⟨g, rfl⟩
    rw [Finset.image_image]
    exact hf_edges g

/-! ### 2. Erdős's 1964 Extremal Theorem for Complete Multipartite Hypergraphs -/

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

private lemma sum_card_snoc_filter {n k' : ℕ} (J : Finset (Fin (k' + 1) → Fin n)) :
    ∑ v : Fin n, (univ.filter fun u : Fin k' → Fin n ↦ Fin.snoc u v ∈ J).card = J.card := by
  rw [← Finset.card_sigma]
  refine Finset.card_nbij (fun p ↦ Fin.snoc p.2 p.1) ?_ ?_ ?_
  · intro p hp
    rw [mem_coe, mem_sigma] at hp
    exact mem_coe.mpr (mem_filter.mp hp.2).2
  · intro p₁ _ p₂ _ h
    have hlast : p₁.1 = p₂.1 := by simpa [Fin.snoc_last] using congr_fun h (Fin.last k')
    have hinit : p₁.2 = p₂.2 := by
      funext i; simpa [Fin.snoc_castSucc] using congr_fun h i.castSucc
    exact Sigma.ext hlast (heq_of_eq hinit)
  · intro w hw
    rw [mem_coe] at hw
    refine ⟨⟨w (Fin.last k'), Fin.init w⟩, ?_, Fin.snoc_init_self w⟩
    rw [mem_coe, mem_sigma]
    exact ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, by rwa [Fin.snoc_init_self]⟩⟩

private lemma sum_pow_deg_eq_card_hom_succ {n k' : ℕ} (t' : Fin (k' + 1) → ℕ)
    (J : Finset (Fin (k' + 1) → Fin n)) :
    let t₀ : Fin k' → ℕ := fun i ↦ t' i.castSucc
    let L : Fin n → Finset (Fin k' → Fin n) := fun v ↦ univ.filter fun u ↦ Fin.snoc u v ∈ J
    let isHom₀ (J₀ : Finset (Fin k' → Fin n))
        (x : (Σ i : Fin k', Fin (t₀ i)) → Fin n) : Prop :=
      ∀ g : (i : Fin k') → Fin (t₀ i), (fun i ↦ x ⟨i, g i⟩) ∈ J₀
    let isHom₁ (φ : (Σ i : Fin (k' + 1), Fin (t' i)) → Fin n) : Prop :=
      ∀ g : (i : Fin (k' + 1)) → Fin (t' i), (fun i ↦ φ ⟨i, g i⟩) ∈ J
    ∑ x : (Σ i : Fin k', Fin (t₀ i)) → Fin n,
        ((univ.filter fun v : Fin n ↦ isHom₀ (L v) x).card) ^ t' (Fin.last k') =
      (univ.filter isHom₁).card := by
  intro t₀ L isHom₀ isHom₁
  let t_last := t' (Fin.last k')
  let X := (Σ i : Fin k', Fin (t₀ i)) → Fin n
  let d : X → ℕ := fun x ↦ (univ.filter fun v : Fin n ↦ isHom₀ (L v) x).card
  let combine (x : X) (y : Fin t_last → Fin n) :
      (Σ i : Fin (k' + 1), Fin (t' i)) → Fin n :=
    fun p ↦ Fin.lastCases (motive := fun i ↦ Fin (t' i) → Fin n)
      y (fun i j ↦ x ⟨i, j⟩) p.1 p.2
  have hcombine_iff : ∀ (x : X) (y : Fin t_last → Fin n),
      isHom₁ (combine x y) ↔ ∀ j : Fin t_last, isHom₀ (L (y j)) x := by
    intro x y
    constructor
    · intro h j g'
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      let g : (i : Fin (k' + 1)) → Fin (t' i) :=
        Fin.lastCases (motive := fun i ↦ Fin (t' i)) j g'
      convert h g using 1
      funext i
      induction i using Fin.lastCases <;> simp [combine, g]
    · intro h g
      have hg := (mem_filter.mp (h (g (Fin.last k')) (fun i ↦ g i.castSucc))).2
      convert hg using 1
      funext i
      induction i using Fin.lastCases <;> simp [combine]
  have hfiber : ∀ x : X,
      (d x) ^ t_last =
        (univ.filter fun y : Fin t_last → Fin n ↦ ∀ j, isHom₀ (L (y j)) x).card := by
    intro x
    let Sx : Finset (Fin n) := univ.filter fun v : Fin n ↦ isHom₀ (L v) x
    have hpi : (Fintype.piFinset (fun _ : Fin t_last ↦ Sx)).card = (d x) ^ t_last := by
      simp [Fintype.card_piFinset, Sx, d]
    rw [← hpi]
    congr 1; ext y; simp [Sx]
  change ∑ x : X, (d x) ^ t_last = _
  simp_rw [hfiber]
  rw [← Finset.card_sigma]
  refine Finset.card_nbij (fun p ↦ combine p.1 p.2) ?_ ?_ ?_
  · intro p hp
    rw [mem_coe, mem_sigma] at hp
    rw [mem_coe, mem_filter]
    exact ⟨mem_univ _, (hcombine_iff p.1 p.2).mpr (mem_filter.mp hp.2).2⟩
  · intro p₁ _ p₂ _ h
    have hx : p₁.1 = p₂.1 := by
      funext ⟨i, j⟩; simpa [combine] using congr_fun h ⟨i.castSucc, j⟩
    have hy : p₁.2 = p₂.2 := by
      funext j; simpa [combine] using congr_fun h ⟨Fin.last k', j⟩
    exact Sigma.ext hx (heq_of_eq hy)
  · intro φ hφ
    rw [mem_coe] at hφ
    let x : X := fun p ↦ φ ⟨p.1.castSucc, p.2⟩
    let y : Fin t_last → Fin n := fun j ↦ φ ⟨Fin.last k', j⟩
    have heq : combine x y = φ := by
      funext ⟨i, j⟩
      induction i using Fin.lastCases <;> simp [combine, x, y]
    refine ⟨⟨x, y⟩, ?_, heq⟩
    rw [mem_coe, mem_sigma]
    refine ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    exact (hcombine_iff x y).mp (heq.symm ▸ (mem_filter.mp hφ).2)

private lemma erdos_hom_count_bound (n : ℕ) (hn : 0 < n) :
    ∀ (k' : ℕ) (t' : Fin k' → ℕ), (∀ i, 0 < t' i) →
      ∀ (J : Finset (Fin k' → Fin n)),
        (J.card : ℝ) ^ (∏ i : Fin k', t' i) * (n : ℝ) ^ (∑ i : Fin k', t' i) ≤
          ((univ.filter (fun φ : (Σ i : Fin k', Fin (t' i)) → Fin n ↦
            ∀ g : (i : Fin k') → Fin (t' i), (fun i ↦ φ ⟨i, g i⟩) ∈ J)).card : ℝ) *
            (n : ℝ) ^ (k' * ∏ i : Fin k', t' i) := by
  intro k'
  induction k' with
  | zero =>
    intro t' _ J
    simp only [Fin.prod_univ_zero, pow_one, Fin.sum_univ_zero, pow_zero, mul_one]
    exact_mod_cast Finset.card_le_card_of_injOn
      (fun _ : Fin 0 → Fin n ↦ fun p : Σ i : Fin 0, Fin (t' i) ↦ Fin.elim0 p.1)
      (fun v hv ↦ by
        rw [mem_coe] at hv ⊢
        rw [mem_filter]
        refine ⟨mem_univ _, fun g ↦ ?_⟩
        convert hv using 1)
      (fun v₁ _ v₂ _ _ ↦ Subsingleton.elim v₁ v₂)
  | succ k' ih =>
    intro t' ht' J
    let t₀ : Fin k' → ℕ := fun i ↦ t' i.castSucc
    have ht₀ : ∀ i, 0 < t₀ i := fun i ↦ ht' i.castSucc
    let t_last : ℕ := t' (Fin.last k')
    have ht_last : 0 < t_last := ht' (Fin.last k')
    let π₀ : ℕ := ∏ i : Fin k', t₀ i
    have hπ₀ : 1 ≤ π₀ := Finset.one_le_prod fun i _ ↦ ht₀ i
    let σ₀ : ℕ := ∑ i : Fin k', t₀ i
    rw [Fin.prod_univ_castSucc t', Fin.sum_univ_castSucc t']
    change (J.card : ℝ) ^ (π₀ * t_last) * (n : ℝ) ^ (σ₀ + t_last) ≤ _
    let L : Fin n → Finset (Fin k' → Fin n) :=
      fun v ↦ univ.filter fun u ↦ Fin.snoc u v ∈ J
    have hsum_L : ∑ v : Fin n, (L v).card = J.card := sum_card_snoc_filter J
    let isHom₀ (J₀ : Finset (Fin k' → Fin n))
        (x : (Σ i : Fin k', Fin (t₀ i)) → Fin n) : Prop :=
      ∀ g : (i : Fin k') → Fin (t₀ i), (fun i ↦ x ⟨i, g i⟩) ∈ J₀
    let isHom₁ (φ : (Σ i : Fin (k' + 1), Fin (t' i)) → Fin n) : Prop :=
      ∀ g : (i : Fin (k' + 1)) → Fin (t' i), (fun i ↦ φ ⟨i, g i⟩) ∈ J
    let X := (Σ i : Fin k', Fin (t₀ i)) → Fin n
    have hcard_X : Fintype.card X = n ^ σ₀ := by
      simp [Fintype.card_pi, X, σ₀]
    let d : X → ℕ := fun x ↦ (univ.filter fun v : Fin n ↦ isHom₀ (L v) x).card
    have hsum_d : ∑ x : X, (d x : ℝ) = ∑ v : Fin n, ((univ.filter (isHom₀ (L v))).card : ℝ) := by
      norm_cast
      simp only [d, card_filter]
      exact Finset.sum_comm
    have hhom_succ : ∑ x : X, (d x) ^ t_last = (univ.filter isHom₁).card :=
      sum_pow_deg_eq_card_hom_succ t' J
    have hstep1 : (J.card : ℝ) ^ π₀ ≤
        (n : ℝ) ^ (π₀ - 1) * ∑ v : Fin n, ((L v).card : ℝ) ^ π₀ := by
      have h := pow_sum_le_card_pow_mul_sum_pow univ (fun v : Fin n ↦ ((L v).card : ℝ)) π₀ hπ₀
        (fun _ _ ↦ by positivity)
      simpa [← Nat.cast_sum, hsum_L] using h
    have hstep2 : (∑ v : Fin n, ((L v).card : ℝ) ^ π₀) * (n : ℝ) ^ σ₀ ≤
        (∑ x : X, (d x : ℝ)) * (n : ℝ) ^ (k' * π₀) := by
      rw [Finset.sum_mul, hsum_d, Finset.sum_mul]
      exact Finset.sum_le_sum fun v _ ↦ ih t₀ ht₀ (L v)
    have hstep3 : (J.card : ℝ) ^ π₀ * (n : ℝ) ^ σ₀ ≤
        (n : ℝ) ^ ((k' + 1) * π₀ - 1) * (∑ x : X, (d x : ℝ)) := by
      calc (J.card : ℝ) ^ π₀ * (n : ℝ) ^ σ₀
          ≤ ((n : ℝ) ^ (π₀ - 1) * ∑ v : Fin n, ((L v).card : ℝ) ^ π₀) * (n : ℝ) ^ σ₀ := by gcongr
        _ = (n : ℝ) ^ (π₀ - 1) * ((∑ v : Fin n, ((L v).card : ℝ) ^ π₀) * (n : ℝ) ^ σ₀) := by ring
        _ ≤ (n : ℝ) ^ (π₀ - 1) * ((∑ x : X, (d x : ℝ)) * (n : ℝ) ^ (k' * π₀)) := by gcongr
        _ = (n : ℝ) ^ ((π₀ - 1) + k' * π₀) * (∑ x : X, (d x : ℝ)) := by rw [pow_add]; ring
        _ = (n : ℝ) ^ ((k' + 1) * π₀ - 1) * (∑ x : X, (d x : ℝ)) := by
            have hexp : (π₀ - 1) + k' * π₀ = (k' + 1) * π₀ - 1 := by
              have : (k' + 1) * π₀ = π₀ + k' * π₀ := by ring
              omega
            rw [hexp]
    have hstep4 : (∑ x : X, (d x : ℝ)) ^ t_last ≤
        (n : ℝ) ^ (σ₀ * (t_last - 1)) * ((univ.filter isHom₁).card : ℝ) := by
      have h := pow_sum_le_card_pow_mul_sum_pow univ (fun x : X ↦ (d x : ℝ)) t_last ht_last
        (fun _ _ ↦ by positivity)
      rw [Finset.card_univ, hcard_X, Nat.cast_pow, ← pow_mul] at h
      have hsum_cast : ∑ x : X, (d x : ℝ) ^ t_last = ((univ.filter isHom₁).card : ℝ) := by
        exact_mod_cast hhom_succ
      rwa [hsum_cast] at h
    have hstep5 : ((J.card : ℝ) ^ π₀ * (n : ℝ) ^ σ₀) ^ t_last ≤
        ((n : ℝ) ^ ((k' + 1) * π₀ - 1) * (∑ x : X, (d x : ℝ))) ^ t_last :=
      pow_le_pow_left₀ (by positivity) hstep3 t_last
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_pow, ← pow_mul] at hstep5
    have hstep6 : (J.card : ℝ) ^ (π₀ * t_last) * (n : ℝ) ^ (σ₀ * t_last) * (n : ℝ) ^ t_last ≤
        (n : ℝ) ^ (((k' + 1) * π₀ - 1) * t_last) *
          ((n : ℝ) ^ (σ₀ * (t_last - 1)) * ((univ.filter isHom₁).card : ℝ)) *
          (n : ℝ) ^ t_last :=
      mul_le_mul_of_nonneg_right
        (hstep5.trans (mul_le_mul_of_nonneg_left hstep4 (by positivity))) (by positivity)
    have hexp_lhs : σ₀ * t_last + t_last = σ₀ * (t_last - 1) + (σ₀ + t_last) := by
      have hsub : t_last - 1 + 1 = t_last := by omega
      calc σ₀ * t_last + t_last = σ₀ * (t_last - 1 + 1) + t_last := by rw [hsub]
        _ = σ₀ * (t_last - 1) + (σ₀ + t_last) := by ring
    have hexp_rhs : ((k' + 1) * π₀ - 1) * t_last + σ₀ * (t_last - 1) + t_last =
        σ₀ * (t_last - 1) + (k' + 1) * (π₀ * t_last) := by
      have hpos : 1 ≤ (k' + 1) * π₀ := Nat.mul_pos (by omega) hπ₀
      have h1 : ((k' + 1) * π₀ - 1) * t_last + t_last = (k' + 1) * π₀ * t_last := by
        calc ((k' + 1) * π₀ - 1) * t_last + t_last
            = ((k' + 1) * π₀ - 1 + 1) * t_last := by ring
          _ = (k' + 1) * π₀ * t_last := by rw [Nat.sub_add_cancel hpos]
      calc ((k' + 1) * π₀ - 1) * t_last + σ₀ * (t_last - 1) + t_last
          = (((k' + 1) * π₀ - 1) * t_last + t_last) + σ₀ * (t_last - 1) := by ring
        _ = (k' + 1) * π₀ * t_last + σ₀ * (t_last - 1) := by rw [h1]
        _ = σ₀ * (t_last - 1) + (k' + 1) * (π₀ * t_last) := by ring
    have hstep7 : (n : ℝ) ^ (σ₀ * (t_last - 1)) *
        ((J.card : ℝ) ^ (π₀ * t_last) * (n : ℝ) ^ (σ₀ + t_last)) ≤
      (n : ℝ) ^ (σ₀ * (t_last - 1)) *
        (((univ.filter isHom₁).card : ℝ) * (n : ℝ) ^ ((k' + 1) * (π₀ * t_last))) := by
      have hlhs : (J.card : ℝ) ^ (π₀ * t_last) * (n : ℝ) ^ (σ₀ * t_last) * (n : ℝ) ^ t_last =
          (n : ℝ) ^ (σ₀ * (t_last - 1)) *
            ((J.card : ℝ) ^ (π₀ * t_last) * (n : ℝ) ^ (σ₀ + t_last)) := by
        rw [mul_assoc ((J.card : ℝ) ^ (π₀ * t_last)), ← pow_add, hexp_lhs, pow_add]; ring
      have hrhs : (n : ℝ) ^ (((k' + 1) * π₀ - 1) * t_last) *
          ((n : ℝ) ^ (σ₀ * (t_last - 1)) * ((univ.filter isHom₁).card : ℝ)) * (n : ℝ) ^ t_last =
          (n : ℝ) ^ (σ₀ * (t_last - 1)) *
            (((univ.filter isHom₁).card : ℝ) * (n : ℝ) ^ ((k' + 1) * (π₀ * t_last))) := by
        rw [show (n : ℝ) ^ (((k' + 1) * π₀ - 1) * t_last) *
              ((n : ℝ) ^ (σ₀ * (t_last - 1)) * ((univ.filter isHom₁).card : ℝ)) *
              (n : ℝ) ^ t_last =
            ((univ.filter isHom₁).card : ℝ) *
              ((n : ℝ) ^ (((k' + 1) * π₀ - 1) * t_last) *
                (n : ℝ) ^ (σ₀ * (t_last - 1)) * (n : ℝ) ^ t_last) by ring]
        rw [← pow_add, ← pow_add, hexp_rhs, pow_add]; ring
      rwa [hlhs, hrhs] at hstep6
    exact le_of_mul_le_mul_left hstep7 (by positivity)

private lemma card_not_injective_le {A : Type*} [Fintype A] [DecidableEq A] (n : ℕ) :
    (univ.filter fun φ : A → Fin n ↦ ¬ Function.Injective φ).card ≤
      (Fintype.card A) ^ 2 * n ^ (Fintype.card A - 1) := by
  let Pairs : Finset (A × A) := univ.filter fun p ↦ p.1 ≠ p.2
  let Sp : A × A → Finset (A → Fin n) := fun p ↦ univ.filter fun φ ↦ φ p.1 = φ p.2
  have hsub : (univ.filter fun φ : A → Fin n ↦ ¬ Function.Injective φ) ⊆ Pairs.biUnion Sp := by
    intro φ hφ
    rw [mem_filter] at hφ
    rw [Function.Injective] at hφ
    push Not at hφ
    obtain ⟨a, b, hab_eq, hab_ne⟩ := hφ.2
    exact mem_biUnion.mpr ⟨(a, b), mem_filter.mpr ⟨mem_univ _, hab_ne⟩,
      mem_filter.mpr ⟨mem_univ _, hab_eq⟩⟩
  have hSp_card : ∀ p ∈ Pairs, (Sp p).card ≤ n ^ (Fintype.card A - 1) := by
    intro p hp
    rw [mem_filter] at hp
    let rest (φ : A → Fin n) : {x : A // x ≠ p.2} → Fin n := fun x ↦ φ x.val
    have hinj : Set.InjOn rest (Sp p) := by
      intro φ₁ hφ₁ φ₂ hφ₂ h
      rw [mem_coe, mem_filter] at hφ₁ hφ₂
      funext x
      by_cases hx : x = p.2
      · rw [hx, ← hφ₁.2, ← hφ₂.2]; exact congr_fun h ⟨p.1, hp.2⟩
      · exact congr_fun h ⟨x, hx⟩
    have hcard_sub : Fintype.card ({x : A // x ≠ p.2} → Fin n) = n ^ (Fintype.card A - 1) := by
      simp [Fintype.card_pi]
    rw [← hcard_sub]
    exact Finset.card_le_card_of_injOn rest (fun _ _ ↦ mem_coe.mpr (mem_univ _)) hinj
  have hPairs_card : Pairs.card ≤ (Fintype.card A) ^ 2 :=
    (Finset.card_le_card (subset_univ _)).trans_eq (by simp [sq])
  calc (univ.filter fun φ : A → Fin n ↦ ¬ Function.Injective φ).card
      ≤ (Pairs.biUnion Sp).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ Pairs, (Sp p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ Pairs, n ^ (Fintype.card A - 1) := Finset.sum_le_sum hSp_card
    _ = Pairs.card * n ^ (Fintype.card A - 1) := by simp
    _ ≤ (Fintype.card A) ^ 2 * n ^ (Fintype.card A - 1) := Nat.mul_le_mul_right _ hPairs_card

private lemma card_extensions_le_of_not_embeds {k n : ℕ} {s : Fin (k + 1) → ℕ}
    (hs : ∀ i, 0 < s i) {H : UniformHypergraph (k + 1) (Fin n)}
    (hH_free : ¬ ∃ f : (Σ i : Fin (k + 1), Fin (s i)) → Fin n,
      Function.Injective f ∧ ∀ g : (i : Fin (k + 1)) → Fin (s i),
        (univ.image fun i ↦ f ⟨i, g i⟩) ∈ H.edges)
    {φ : (Σ i : Fin k, Fin (s i.castSucc)) → Fin n} (hφ_inj : Function.Injective φ) :
    (univ.filter fun u : Fin n ↦
      ∀ g : (i : Fin k) → Fin (s i.castSucc),
        (univ.image (Fin.snoc (fun i ↦ φ ⟨i, g i⟩) u)) ∈ H.edges).card ≤ s (Fin.last k) - 1 := by
  let t : Fin k → ℕ := fun i ↦ s i.castSucc
  have ht : ∀ i, 0 < t i := fun i ↦ hs i.castSucc
  let N_map : Finset (Fin n) := univ.filter fun u : Fin n ↦
    ∀ g : (i : Fin k) → Fin (t i), (univ.image (Fin.snoc (fun i ↦ φ ⟨i, g i⟩) u)) ∈ H.edges
  have hdisj_range : ∀ u ∈ N_map, ∀ p : Σ i : Fin k, Fin (t i), φ p ≠ u := by
    intro u hu p hcontra
    rw [mem_filter] at hu
    let g : (i : Fin k) → Fin (t i) := fun i ↦ if h : i = p.1 then h ▸ p.2 else ⟨0, ht i⟩
    have hgp : g p.1 = p.2 := by simp [g]
    let v : Fin (k + 1) → Fin n := Fin.snoc (fun i ↦ φ ⟨i, g i⟩) u
    have himg : (univ.image v) ∈ H.edges := hu.2 g
    have hcard_eq : (univ.image v).card = (univ : Finset (Fin (k + 1))).card := by
      simp [H.edge_card _ himg]
    have hinj_v : Function.Injective v := by
      simpa [Set.injOn_univ] using Finset.injOn_of_card_image_eq hcard_eq
    have heq_vals : v p.1.castSucc = v (Fin.last k) := by simp [v, hgp, hcontra]
    exact Fin.castSucc_ne_last p.1 (hinj_v heq_vals)
  by_contra hgt
  push Not at hgt
  have hgt' : s (Fin.last k) - 1 < N_map.card := hgt
  have hle : s (Fin.last k) ≤ N_map.card := by omega
  obtain ⟨S_sub, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hle
  let emb : Fin (s (Fin.last k)) ≃ S_sub := (S_sub.equivFinOfCardEq hS_card).symm
  let f : (Σ i : Fin (k + 1), Fin (s i)) → Fin n :=
    fun p ↦ Fin.lastCases (motive := fun i ↦ Fin (s i) → Fin n)
      (fun j ↦ (emb j).val) (fun i j ↦ φ ⟨i, j⟩) p.1 p.2
  have hf_inj : Function.Injective f := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    induction i₁ using Fin.lastCases with
    | last =>
      induction i₂ using Fin.lastCases with
      | last =>
        simp only [f, Fin.lastCases_last] at h
        exact Sigma.ext rfl (heq_of_eq (emb.injective (Subtype.ext h)))
      | cast i₂ =>
        simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc] at h
        exact (hdisj_range (emb j₁).val (hS_sub (emb j₁).property) ⟨i₂, j₂⟩ h.symm).elim
    | cast i₁ =>
      induction i₂ using Fin.lastCases with
      | last =>
        simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc] at h
        exact (hdisj_range (emb j₂).val (hS_sub (emb j₂).property) ⟨i₁, j₁⟩ h).elim
      | cast i₂ =>
        simp only [f, Fin.lastCases_castSucc] at h
        have hp := hφ_inj h
        injection hp with hi hj
        subst hi
        exact Sigma.ext rfl hj
  have hf_edges : ∀ g : (i : Fin (k + 1)) → Fin (s i),
      (univ.image fun i ↦ f ⟨i, g i⟩) ∈ H.edges := by
    intro g
    let u := (emb (g (Fin.last k))).val
    have hu : u ∈ N_map := hS_sub (emb (g (Fin.last k))).property
    have himg : (univ.image (Fin.snoc (fun i ↦ φ ⟨i, g i.castSucc⟩) u)) ∈ H.edges :=
      (mem_filter.mp hu).2 (fun i ↦ g i.castSucc)
    convert himg using 2
    funext i
    induction i using Fin.lastCases <;> simp [f, u]
  exact hH_free ⟨f, hf_inj, hf_edges⟩

private lemma erdos_turan_completeMultipartite_fin (r : ℕ) (hr : 2 ≤ r) (s : Fin r → ℕ)
    (hs : ∀ i, 0 < s i) (n : ℕ) (H : UniformHypergraph r (Fin n))
    (hfree : ¬ (completeMultipartite s).Embeds H) :
    (#H.edges : ℝ) ≤
      (((s ⟨r - 1, by omega⟩ - 1 : ℕ) : ℝ) +
          ((∑ i : Fin (r - 1), s ⟨i.val, by omega⟩ : ℕ) : ℝ) ^ 2) ^
        (1 / (∏ i : Fin (r - 1), (s ⟨i.val, by omega⟩ : ℝ))) *
      (n : ℝ) ^ ((r : ℝ) - 1 / (∏ i : Fin (r - 1), (s ⟨i.val, by omega⟩ : ℝ))) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  let t : Fin k → ℕ := fun i ↦ s i.castSucc
  have ht : ∀ i, 0 < t i := fun i ↦ hs i.castSucc
  let s_last : ℕ := s (Fin.last k)
  let P : ℕ := ∏ i : Fin k, t i
  have hP : 1 ≤ P := Finset.one_le_prod fun i _ ↦ ht i
  let Sigma_val : ℕ := ∑ i : Fin k, t i
  let C_base : ℝ := ((s_last - 1 : ℕ) : ℝ) + ((Sigma_val ^ 2 : ℕ) : ℝ)
  have hC_base_nonneg : 0 ≤ C_base := by positivity
  let C : ℝ := C_base ^ ((1 : ℝ) / (P : ℝ))
  have hH_free := hfree
  rw [embeds_completeMultipartite_iff] at hH_free
  have hprod_eq : (∏ i : Fin ((k + 1) - 1), (s ⟨i.val, by omega⟩ : ℝ)) = (P : ℝ) := by
    simp only [P, t, Nat.cast_prod]; rfl
  have hs_last_eq : s ⟨(k + 1) - 1, by omega⟩ = s_last := rfl
  have hsigma_eq : ∑ i : Fin ((k + 1) - 1), s ⟨i.val, by omega⟩ = Sigma_val := rfl
  have hC_eq :
      (((s ⟨(k + 1) - 1, by omega⟩ - 1 : ℕ) : ℝ) +
          ((∑ i : Fin ((k + 1) - 1), s ⟨i.val, by omega⟩ : ℕ) : ℝ) ^ 2) ^
        (1 / (∏ i : Fin ((k + 1) - 1), (s ⟨i.val, by omega⟩ : ℝ))) = C := by
    simp only [hs_last_eq, hsigma_eq, hprod_eq, C, C_base, Nat.cast_pow]
  rw [hC_eq, hprod_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hH_empty : H.edges = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e he
      have h1 := H.edge_card e he
      have h2 : e.card ≤ Fintype.card (Fin 0) := card_le_univ e
      simp only [Fintype.card_fin] at h2
      omega
    rw [hH_empty, card_empty, Nat.cast_zero]; positivity
  · let isHom (J : Finset (Fin k → Fin n)) (φ : (Σ i : Fin k, Fin (t i)) → Fin n) : Prop :=
      ∀ g : (i : Fin k) → Fin (t i), (fun i ↦ φ ⟨i, g i⟩) ∈ J
    let J_r : Finset (Fin (k + 1) → Fin n) := univ.filter fun v ↦ (univ.image v) ∈ H.edges
    have hH_le_Jr : #H.edges ≤ J_r.card := by
      let toTuple (e : Finset (Fin n)) : Fin (k + 1) → Fin n :=
        if h : e.card = k + 1 then fun i ↦ (e.equivFinOfCardEq h).symm i else fun _ ↦ ⟨0, hn⟩
      have htoTuple_img : ∀ e ∈ H.edges, univ.image (toTuple e) = e := by
        intro e he
        have hcard := H.edge_card e he
        simp only [toTuple, hcard, ↓reduceDIte]
        ext x; simp only [mem_image, mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ ((e.equivFinOfCardEq hcard).symm i).property,
          fun hx ↦ ⟨e.equivFinOfCardEq hcard ⟨x, hx⟩, by simp⟩⟩
      exact Finset.card_le_card_of_injOn toTuple
        (fun e he ↦ mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, by rw [htoTuple_img e he]; exact he⟩))
        (fun e₁ he₁ e₂ he₂ h ↦ by
          rw [← htoTuple_img e₁ (mem_coe.mp he₁), ← htoTuple_img e₂ (mem_coe.mp he₂), h])
    let L_r : Fin n → Finset (Fin k → Fin n) := fun u ↦ univ.filter fun w ↦ Fin.snoc w u ∈ J_r
    have hsum_Lr : ∑ u : Fin n, (L_r u).card = J_r.card := sum_card_snoc_filter J_r
    let A := Σ i : Fin k, Fin (t i)
    have hcard_A : Fintype.card A = Sigma_val := by simp [A, Sigma_val]
    let NonInj : Finset (A → Fin n) := univ.filter fun φ ↦ ¬ Function.Injective φ
    have hNonInj_card : NonInj.card ≤ Sigma_val ^ 2 * n ^ (Sigma_val - 1) := by
      simpa [hcard_A] using card_not_injective_le (A := A) n
    let InjHom : Fin n → Finset (A → Fin n) :=
      fun u ↦ (univ.filter (isHom (L_r u))).filter Function.Injective
    have hHom_le : ∀ u : Fin n,
        (univ.filter (isHom (L_r u))).card ≤ (InjHom u).card + NonInj.card := fun u ↦ by
      refine (Finset.card_le_card fun φ hφ ↦ ?_).trans (Finset.card_union_le _ _)
      by_cases hinj : Function.Injective φ
      · exact mem_union_left _ (mem_filter.mpr ⟨hφ, hinj⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hinj⟩)
    let Inj : Finset (A → Fin n) := univ.filter Function.Injective
    let N_map : (A → Fin n) → Finset (Fin n) := fun φ ↦ univ.filter fun u ↦ isHom (L_r u) φ
    have hN_card_le : ∀ φ ∈ Inj, (N_map φ).card ≤ s_last - 1 := fun φ hφ ↦ by
      have hEq : N_map φ = univ.filter fun u : Fin n ↦
          ∀ g : (i : Fin k) → Fin (s i.castSucc),
            (univ.image (Fin.snoc (fun i ↦ φ ⟨i, g i⟩) u)) ∈ H.edges := by
        ext u; simp [N_map, isHom, L_r, J_r, t]
      rw [hEq]
      exact card_extensions_le_of_not_embeds hs hH_free (mem_filter.mp hφ).2
    have hsum_InjHom : ∑ u : Fin n, (InjHom u).card = ∑ φ ∈ Inj, (N_map φ).card := by
      have hlhs : ∀ u : Fin n, (InjHom u).card = ∑ φ ∈ Inj, if isHom (L_r u) φ then 1 else 0 := by
        intro u; rw [← card_filter]; congr 1; ext φ; simp [InjHom, Inj, and_comm]
      have hrhs : ∀ φ ∈ Inj, (N_map φ).card = ∑ u : Fin n, if isHom (L_r u) φ then 1 else 0 := by
        intro φ _; rw [← card_filter]
      simp_rw [hlhs, Finset.sum_congr rfl hrhs]
      exact Finset.sum_comm
    have hInj_card : Inj.card ≤ n ^ Sigma_val :=
      (Finset.card_le_card (subset_univ _)).trans_eq (by simp [Fintype.card_pi, hcard_A])
    have hsum_Hom_le : ∑ u : Fin n, (univ.filter (isHom (L_r u))).card ≤
        ((s_last - 1) + Sigma_val ^ 2) * n ^ Sigma_val := by
      have hpow_eq : n ^ (Sigma_val - 1) * n = n ^ Sigma_val := by
        rw [← pow_succ]; congr 1
        have hpos : 1 ≤ Sigma_val :=
          le_trans (ht ⟨0, by omega⟩)
            (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (t i)) (mem_univ (⟨0, by omega⟩ : Fin k)))
        omega
      calc ∑ u : Fin n, (univ.filter (isHom (L_r u))).card
          ≤ ∑ u : Fin n, ((InjHom u).card + NonInj.card) := Finset.sum_le_sum fun u _ ↦ hHom_le u
        _ = (∑ φ ∈ Inj, (N_map φ).card) + n * NonInj.card := by simp [sum_add_distrib, hsum_InjHom]
        _ ≤ (∑ _φ ∈ Inj, (s_last - 1)) + n * (Sigma_val ^ 2 * n ^ (Sigma_val - 1)) :=
            Nat.add_le_add (Finset.sum_le_sum hN_card_le) (Nat.mul_le_mul_left n hNonInj_card)
        _ = Inj.card * (s_last - 1) + Sigma_val ^ 2 * (n ^ (Sigma_val - 1) * n) := by simp; ring
        _ ≤ n ^ Sigma_val * (s_last - 1) + Sigma_val ^ 2 * n ^ Sigma_val := by
            rw [hpow_eq]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hInj_card) _
        _ = ((s_last - 1) + Sigma_val ^ 2) * n ^ Sigma_val := by ring
    have hmain_pow : (#H.edges : ℝ) ^ P ≤ C_base * (n : ℝ) ^ ((k + 1) * P - 1) := by
      have h1 : (J_r.card : ℝ) ^ P ≤ (n : ℝ) ^ (P - 1) * ∑ u : Fin n, ((L_r u).card : ℝ) ^ P := by
        have h := pow_sum_le_card_pow_mul_sum_pow univ (fun u : Fin n ↦ ((L_r u).card : ℝ)) P hP
          (fun _ _ ↦ by positivity)
        simpa [← Nat.cast_sum, hsum_Lr] using h
      have h2 : (∑ u : Fin n, ((L_r u).card : ℝ) ^ P) * (n : ℝ) ^ Sigma_val ≤
          (∑ u : Fin n, ((univ.filter (isHom (L_r u))).card : ℝ)) * (n : ℝ) ^ (k * P) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_le_sum fun u _ ↦ erdos_hom_count_bound n hn k t ht (L_r u)
      have h3 : (∑ u : Fin n, ((univ.filter (isHom (L_r u))).card : ℝ)) ≤
          C_base * (n : ℝ) ^ Sigma_val := by
        dsimp only [C_base]; exact_mod_cast hsum_Hom_le
      have h4 : (n : ℝ) ^ Sigma_val * (J_r.card : ℝ) ^ P ≤
          (n : ℝ) ^ Sigma_val * (C_base * (n : ℝ) ^ ((k + 1) * P - 1)) := by
        calc (n : ℝ) ^ Sigma_val * (J_r.card : ℝ) ^ P
            ≤ (n : ℝ) ^ Sigma_val * ((n : ℝ) ^ (P - 1) * ∑ u : Fin n, ((L_r u).card : ℝ) ^ P) := by
              gcongr
          _ = (n : ℝ) ^ (P - 1) * ((∑ u : Fin n, ((L_r u).card : ℝ) ^ P) * (n : ℝ) ^ Sigma_val) :=
              by ring
          _ ≤ (n : ℝ) ^ (P - 1) *
              ((∑ u : Fin n, ((univ.filter (isHom (L_r u))).card : ℝ)) * (n : ℝ) ^ (k * P)) := by
              gcongr
          _ ≤ (n : ℝ) ^ (P - 1) * ((C_base * (n : ℝ) ^ Sigma_val) * (n : ℝ) ^ (k * P)) := by gcongr
          _ = (n : ℝ) ^ Sigma_val * (C_base * ((n : ℝ) ^ (P - 1) * (n : ℝ) ^ (k * P))) := by ring
          _ = (n : ℝ) ^ Sigma_val * (C_base * (n : ℝ) ^ ((k + 1) * P - 1)) := by
              rw [← pow_add]
              have hexp : (P - 1) + k * P = (k + 1) * P - 1 := by
                have : (k + 1) * P = P + k * P := by ring
                omega
              rw [hexp]
      have h5 : (J_r.card : ℝ) ^ P ≤ C_base * (n : ℝ) ^ ((k + 1) * P - 1) :=
        le_of_mul_le_mul_left h4 (by positivity)
      exact (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hH_le_Jr) P).trans h5
    have hP_pos : (0 : ℝ) < P := by positivity
    have hrpow :=
      Real.rpow_le_rpow (by positivity) hmain_pow (by positivity : (0 : ℝ) ≤ 1 / (P : ℝ))
    rw [← Real.rpow_natCast (#H.edges : ℝ) P, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hP_pos.ne', Real.rpow_one] at hrpow
    rw [Real.mul_rpow hC_base_nonneg (by positivity),
      ← Real.rpow_natCast (n : ℝ) ((k + 1) * P - 1), ← Real.rpow_mul (by positivity)] at hrpow
    have hexp_final : (((k + 1) * P - 1 : ℕ) : ℝ) * (1 / (P : ℝ)) =
        ((k + 1 : ℕ) : ℝ) - 1 / (P : ℝ) := by
      have hle_prod : 1 ≤ (k + 1) * P := Nat.mul_pos (by omega) hP
      rw [Nat.cast_sub hle_prod, Nat.cast_mul, Nat.cast_one]
      field_simp
    rwa [hexp_final] at hrpow

/-- **Erdős's 1964 explicit hypergraph Turán bound.** For `r ≥ 2` and positive part sizes
`s : Fin r → ℕ`, every `r`-uniform hypergraph `H` on a finite vertex type `V` containing no
embedded copy of `completeMultipartite s` satisfies
`#H.edges ≤ ((s_{r-1} - 1) + (∑_{i < r - 1} s_i)^2) ^ (1 / P) * |V| ^ (r - 1 / P)`,
where `P = ∏_{i < r - 1} s_i`. -/
theorem card_edges_le_explicit_of_not_embeds_completeMultipartite
    {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (H : UniformHypergraph r V)
    (hr : 2 ≤ r) (s : Fin r → ℕ) (hs : ∀ i, 0 < s i)
    (hfree : ¬ (completeMultipartite s).Embeds H) :
    (#H.edges : ℝ) ≤
      (((s ⟨r - 1, by omega⟩ - 1 : ℕ) : ℝ) +
          ((∑ i : Fin (r - 1), s ⟨i.val, by omega⟩ : ℕ) : ℝ) ^ 2) ^
        (1 / (∏ i : Fin (r - 1), (s ⟨i.val, by omega⟩ : ℝ))) *
      (Fintype.card V : ℝ) ^
        ((r : ℝ) - 1 / (∏ i : Fin (r - 1), (s ⟨i.val, by omega⟩ : ℝ))) := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let H' : UniformHypergraph r (Fin (Fintype.card V)) := mapEquiv e H
  have hfree' : ¬ (completeMultipartite s).Embeds H' := by
    rw [embeds_completeMultipartite_iff] at hfree ⊢
    rintro ⟨f, hf_inj, hf_edges⟩
    refine hfree ⟨e.symm ∘ f, e.symm.injective.comp hf_inj, fun g ↦ ?_⟩
    have hmem := mem_mapEquiv_edges_iff.mp (hf_edges g)
    have hback : Finset.univ.image (fun i ↦ e.symm (f ⟨i, g i⟩)) =
        (Finset.univ.image fun i ↦ f ⟨i, g i⟩).map e.symm.toEmbedding := by
      ext x; simp [Equiv.symm_apply_eq]
    rwa [Function.comp_def, hback]
  have hcard : #H'.edges = #H.edges := card_edges_mapEquiv e H
  simpa [hcard] using erdos_turan_completeMultipartite_fin r hr s hs (Fintype.card V) H' hfree'

/-- **Erdős's 1964 hypergraph Turán theorem.** For every `r ≥ 2` and positive part sizes
`s : Fin r → ℕ`, there exists `C ≥ 0` such that every `r`-uniform hypergraph `H` on a finite vertex
type `V` containing no embedded copy of `completeMultipartite s` satisfies
`#H.edges ≤ C * |V| ^ (r - 1 / ∏_{i < r - 1} s_i)`. -/
theorem exists_card_edges_le_of_not_embeds_completeMultipartite
    (r : ℕ) (hr : 2 ≤ r) (s : Fin r → ℕ) (hs : ∀ i, 0 < s i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V] (H : UniformHypergraph r V),
      ¬ (completeMultipartite s).Embeds H →
      (#H.edges : ℝ) ≤
        C * (Fintype.card V : ℝ) ^
          ((r : ℝ) - 1 / (∏ i : Fin (r - 1), (s ⟨i.val, by omega⟩ : ℝ))) :=
  ⟨_, by positivity, fun H hfree ↦
    H.card_edges_le_explicit_of_not_embeds_completeMultipartite hr s hs hfree⟩

/-! ### 3. Complete Tripartite 3-Uniform Specialization -/

/-- **Complete tripartite 3-uniform Turán bound.** For positive integers `a, b, c`, there exists
`C ≥ 0` such that every 3-uniform hypergraph `H` on a finite vertex type `V` containing no pairwise
disjoint sets `A, B, D` of sizes `a, b, c` with `{x, y, z} ∈ H.edges` for all `x ∈ A, y ∈ B, z ∈ D`
satisfies `#H.edges ≤ C * |V| ^ (3 - 1 / (a * b))`. -/
theorem exists_card_edges_le_of_not_completeTripartite
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V] (H : UniformHypergraph 3 V),
      (¬ ∃ A B D : Finset V,
        Disjoint A B ∧ Disjoint A D ∧ Disjoint B D ∧
        #A = a ∧ #B = b ∧ #D = c ∧
        ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ D, ({x, y, z} : Finset V) ∈ H.edges) →
      (#H.edges : ℝ) ≤ C * (Fintype.card V : ℝ) ^ ((3 : ℝ) - 1 / ((a : ℝ) * (b : ℝ))) := by
  let s : Fin 3 → ℕ := ![a, b, c]
  have hs : ∀ i : Fin 3, 0 < s i := fun i ↦ by fin_cases i <;> simpa [s]
  obtain ⟨C, hC, hmain⟩ := exists_card_edges_le_of_not_embeds_completeMultipartite 3 (by omega) s hs
  refine ⟨C, hC, fun {V} _ _ H hfree ↦ ?_⟩
  have hfree_emb : ¬ (completeMultipartite s).Embeds H := by
    rw [embeds_completeMultipartite_iff]
    rintro ⟨f, hf_inj, hf_edges⟩
    let A : Finset V := univ.image fun x : Fin (s 0) ↦ f ⟨0, x⟩
    let B : Finset V := univ.image fun y : Fin (s 1) ↦ f ⟨1, y⟩
    let D : Finset V := univ.image fun z : Fin (s 2) ↦ f ⟨2, z⟩
    have hdisj : ∀ (i j : Fin 3), i ≠ j →
        Disjoint (univ.image fun x : Fin (s i) ↦ f ⟨i, x⟩)
          (univ.image fun y : Fin (s j) ↦ f ⟨j, y⟩) := fun i j hij ↦
      Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
        rcases mem_image.mp hv₁ with ⟨x, -, rfl⟩
        rcases mem_image.mp hv₂ with ⟨y, -, hy⟩
        have h := hf_inj hy
        exact hij (congrArg Sigma.fst h).symm
    have hcard : ∀ i : Fin 3, #(univ.image fun x : Fin (s i) ↦ f ⟨i, x⟩) = s i := fun i ↦ by
      rw [card_image_of_injective _ (fun x y h ↦ eq_of_heq (Sigma.mk.inj_iff.mp (hf_inj h)).2),
        card_fin]
    refine hfree ⟨A, B, D, hdisj 0 1 (by decide), hdisj 0 2 (by decide), hdisj 1 2 (by decide),
      hcard 0, hcard 1, hcard 2, ?_⟩
    intro x hx y hy z hz
    rcases mem_image.mp hx with ⟨ix, -, rfl⟩
    rcases mem_image.mp hy with ⟨iy, -, rfl⟩
    rcases mem_image.mp hz with ⟨iz, -, rfl⟩
    let g : (i : Fin 3) → Fin (s i) := fun i ↦
      match i with
      | ⟨0, _⟩ => ix
      | ⟨1, _⟩ => iy
      | ⟨2, _⟩ => iz
    have he := hf_edges g
    have himg : (univ.image fun i : Fin 3 ↦ f ⟨i, g i⟩) = {f ⟨0, ix⟩, f ⟨1, iy⟩, f ⟨2, iz⟩} := by
      ext v; simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp [g]
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    rwa [← himg]
  have hprod : (∏ i : Fin (3 - 1), (s ⟨i.val, by omega⟩ : ℝ)) = (a : ℝ) * (b : ℝ) := by
    simp [Fin.prod_univ_two, s]
  simpa [hprod] using hmain H hfree_emb

/-! ### 4. Polylogarithmic Complete-Multipartite Supersaturation -/

private lemma sq_le_four_pow (b : ℕ) : b ^ 2 ≤ 4 ^ b := by
  induction b with
  | zero => decide
  | succ b ih =>
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · decide
    · calc (b + 1) ^ 2 ≤ (2 * b) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 4 * b ^ 2 := by ring
        _ ≤ 4 * 4 ^ b := Nat.mul_le_mul_left 4 ih
        _ = 4 ^ (b + 1) := by rw [pow_succ']

private lemma erdos_turan_uniform_base_le {r b : ℕ} (hr : 2 ≤ r) (hb : 1 ≤ b) :
    (((b - 1 : ℕ) : ℝ) + ((∑ _i : Fin (r - 1), b : ℕ) : ℝ) ^ 2) ^
      (1 / (∏ _i : Fin (r - 1), (b : ℝ))) ≤ 4 * (r : ℝ) ^ 2 := by
  set P : ℕ := b ^ (r - 1)
  have hP_pos : 1 ≤ P := Nat.one_le_pow (r - 1) b hb
  have hb_le_P : b ≤ P := Nat.le_self_pow (by omega) b
  have hprod : (∏ _i : Fin (r - 1), (b : ℝ)) = (P : ℝ) := by simp [P, Finset.prod_const]
  have hsum : (∑ _i : Fin (r - 1), b) = (r - 1) * b := by simp [Finset.sum_const]
  have hnat_base : (b - 1) + ((r - 1) * b) ^ 2 ≤ (4 * r ^ 2) ^ P := by
    have hb1 : b - 1 ≤ b ^ 2 := (Nat.sub_le b 1).trans (by nlinarith)
    have hr_sq : 1 + (r - 1) ^ 2 ≤ r ^ 2 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
      rw [show 2 + k - 1 = k + 1 by omega]
      nlinarith
    have hrb : (b - 1) + ((r - 1) * b) ^ 2 ≤ r ^ 2 * b ^ 2 := by
      calc (b - 1) + ((r - 1) * b) ^ 2
          ≤ b ^ 2 + (r - 1) ^ 2 * b ^ 2 := by nlinarith
        _ = (1 + (r - 1) ^ 2) * b ^ 2 := by ring
        _ ≤ r ^ 2 * b ^ 2 := Nat.mul_le_mul_right _ hr_sq
    have hr_pow : r ^ 2 ≤ (r ^ 2) ^ P := Nat.le_self_pow (by omega) (r ^ 2)
    have hb_pow : b ^ 2 ≤ 4 ^ P :=
      (sq_le_four_pow b).trans (Nat.pow_le_pow_right (by omega) hb_le_P)
    calc (b - 1) + ((r - 1) * b) ^ 2
        ≤ r ^ 2 * b ^ 2 := hrb
      _ ≤ (r ^ 2) ^ P * 4 ^ P := Nat.mul_le_mul hr_pow hb_pow
      _ = (4 * r ^ 2) ^ P := by rw [← mul_pow, mul_comm]
  have hreal_base :
      (((b - 1 : ℕ) : ℝ) + (((r - 1) * b : ℕ) : ℝ) ^ 2) ≤ (4 * (r : ℝ) ^ 2) ^ P := by
    exact_mod_cast hnat_base
  rw [hsum, hprod]
  have hP_real_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP_pos
  calc ((((b - 1 : ℕ) : ℝ) + (((r - 1) * b : ℕ) : ℝ) ^ 2)) ^ (1 / (P : ℝ))
      ≤ ((4 * (r : ℝ) ^ 2) ^ P) ^ (1 / (P : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hreal_base (by positivity)
    _ = ((4 * (r : ℝ) ^ 2) ^ (P : ℝ)) ^ (1 / (P : ℝ)) := by rw [Real.rpow_natCast]
    _ = 4 * (r : ℝ) ^ 2 := by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hP_real_pos.ne', Real.rpow_one]

/-- **Polylogarithmic complete-multipartite supersaturation.** For every `r ≥ 2` and `c > 0`,
there exist `δ > 0` and `N₀ ≥ 2` such that every `r`-uniform hypergraph `H` on a finite vertex
type `V` with `N₀ ≤ |V|` and `#H.edges ≥ c * |V| ^ r` contains an embedded copy of the balanced
complete `r`-partite hypergraph `K^{(r)}_{b, …, b}` for some integer `b ≥ 1` satisfying
`δ * (Real.log |V|) ^ (1 / (r - 1)) ≤ b`. -/
theorem exists_embeds_completeMultipartite_polylog_of_card_edges_ge
    (r : ℕ) (hr : 2 ≤ r) {c : ℝ} (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (H : UniformHypergraph r V),
        N₀ ≤ Fintype.card V →
        c * (Fintype.card V : ℝ) ^ r ≤ (#H.edges : ℝ) →
        ∃ b : ℕ, 1 ≤ b ∧
          δ * (Real.log (Fintype.card V : ℝ)) ^ (1 / ((r : ℝ) - 1)) ≤ (b : ℝ) ∧
          (completeMultipartite (fun _ : Fin r ↦ b)).Embeds H := by
  let K : ℝ := max 2 (8 * (r : ℝ) ^ 2 / c)
  have hK2 : 2 ≤ K := le_max_left _ _
  have hKc : 8 * (r : ℝ) ^ 2 / c ≤ K := le_max_right _ _
  have hK_pos : 0 < K := by linarith
  have hlogK_pos : 0 < Real.log K := Real.log_pos (by linarith)
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  let δ : ℝ := (1 / 2) * (1 / Real.log K) ^ (1 / ((r : ℝ) - 1))
  have hδ_pos : 0 < δ := by positivity
  let N₀ : ℕ := max 2 ⌈K ^ (2 ^ (r - 1))⌉₊
  refine ⟨δ, hδ_pos, N₀, le_max_left _ _, fun {V} _ _ H hn hedges ↦ ?_⟩
  set n : ℕ := Fintype.card V
  have hn2 : 2 ≤ n := (le_max_left 2 _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hKn : K ^ (2 ^ (r - 1)) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 _).trans hn)
  let X : ℝ := (Real.log (n : ℝ) / Real.log K) ^ (1 / ((r : ℝ) - 1))
  have hX2 : 2 ≤ X := by
    have hlog_pow : Real.log (K ^ (2 ^ (r - 1))) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) hKn
    rw [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat] at hlog_pow
    have hdiv : (2 : ℝ) ^ (r - 1) ≤ Real.log (n : ℝ) / Real.log K :=
      (le_div_iff₀ hlogK_pos).mpr hlog_pow
    have hrpow := Real.rpow_le_rpow (by positivity) hdiv (by positivity : 0 ≤ 1 / ((r : ℝ) - 1))
    have hleft : ((2 : ℝ) ^ (r - 1)) ^ (1 / ((r : ℝ) - 1)) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one,
        mul_one_div_cancel hr1_pos.ne', Real.rpow_one]
    rw [hleft] at hrpow
    exact hrpow
  let b : ℕ := Nat.floor X
  have hb2 : 2 ≤ b := Nat.le_floor (by exact_mod_cast hX2)
  have hb1 : 1 ≤ b := by omega
  have hX_split : X / 2 = δ * (Real.log (n : ℝ)) ^ (1 / ((r : ℝ) - 1)) := by
    have hmul : Real.log (n : ℝ) / Real.log K = (1 / Real.log K) * Real.log (n : ℝ) := by ring
    dsimp only [X, δ]
    rw [hmul, Real.mul_rpow (by positivity) (by positivity)]
    ring
  have hdelta_le_b : δ * (Real.log (n : ℝ)) ^ (1 / ((r : ℝ) - 1)) ≤ (b : ℝ) := by
    have hlt : X - 1 < (b : ℝ) := sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one X)
    linarith
  refine ⟨b, hb1, hdelta_le_b, ?_⟩
  by_contra hfree
  have hbound := H.card_edges_le_explicit_of_not_embeds_completeMultipartite
    hr (fun _ ↦ b) (fun _ ↦ hb1) hfree
  set P : ℕ := b ^ (r - 1)
  have hP_pos : 1 ≤ P := Nat.one_le_pow (r - 1) b hb1
  have hP_real_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP_pos
  have hprod_eq : (∏ _i : Fin (r - 1), (b : ℝ)) = (P : ℝ) := by simp [P, Finset.prod_const]
  have hC_le := erdos_turan_uniform_base_le hr hb1
  have hedges_upper : (#H.edges : ℝ) ≤ 4 * (r : ℝ) ^ 2 * (n : ℝ) ^ ((r : ℝ) - 1 / (P : ℝ)) := by
    rw [hprod_eq] at hbound hC_le
    calc (#H.edges : ℝ)
        ≤ (((b - 1 : ℕ) : ℝ) + ((∑ _i : Fin (r - 1), b : ℕ) : ℝ) ^ 2) ^ (1 / (P : ℝ)) *
            (n : ℝ) ^ ((r : ℝ) - 1 / (P : ℝ)) := hbound
      _ ≤ (4 * (r : ℝ) ^ 2) * (n : ℝ) ^ ((r : ℝ) - 1 / (P : ℝ)) :=
            mul_le_mul_of_nonneg_right hC_le (by positivity)
      _ = 4 * (r : ℝ) ^ 2 * (n : ℝ) ^ ((r : ℝ) - 1 / (P : ℝ)) := by ring
  have hP_le_log : (P : ℝ) ≤ Real.log (n : ℝ) / Real.log K := by
    have hb_le_X : (b : ℝ) ≤ X := Nat.floor_le (by positivity)
    have hpow := pow_le_pow_left₀ (by positivity) hb_le_X (r - 1)
    have hX_pow : X ^ (r - 1) = Real.log (n : ℝ) / Real.log K := by
      dsimp only [X]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one,
        one_div_mul_cancel hr1_pos.ne', Real.rpow_one]
    have hcast : ((b ^ (r - 1) : ℕ) : ℝ) = (b : ℝ) ^ (r - 1) := by push_cast; rfl
    simpa [P, hcast, hX_pow] using hpow
  have hK_le_nrpow : K ≤ (n : ℝ) ^ (1 / (P : ℝ)) := by
    have h1 : Real.log K * (P : ℝ) ≤ Real.log (n : ℝ) := by
      rw [mul_comm]
      exact (le_div_iff₀ hlogK_pos).mp hP_le_log
    have h2 : Real.log K ≤ Real.log (n : ℝ) * (1 / (P : ℝ)) := by
      rw [← div_eq_mul_one_div]
      exact (le_div_iff₀ hP_real_pos).mpr h1
    have hexp := Real.exp_le_exp.mpr h2
    rwa [Real.exp_log hK_pos, ← Real.rpow_def_of_pos hn_pos] at hexp
  have h8_le_c_nrpow : 8 * (r : ℝ) ^ 2 ≤ c * (n : ℝ) ^ (1 / (P : ℝ)) := by
    have hck : 8 * (r : ℝ) ^ 2 ≤ c * K := by
      have h := (div_le_iff₀ hc).mp hKc
      linarith
    exact hck.trans (mul_le_mul_of_nonneg_left hK_le_nrpow hc.le)
  have hn_sub_pos : (0 : ℝ) < (n : ℝ) ^ ((r : ℝ) - 1 / (P : ℝ)) :=
    Real.rpow_pos_of_pos hn_pos _
  have h8_mul : 8 * (r : ℝ) ^ 2 * (n : ℝ) ^ ((r : ℝ) - 1 / (P : ℝ)) ≤ c * (n : ℝ) ^ r := by
    calc 8 * (r : ℝ) ^ 2 * (n : ℝ) ^ ((r : ℝ) - 1 / (P : ℝ))
        ≤ (c * (n : ℝ) ^ (1 / (P : ℝ))) * (n : ℝ) ^ ((r : ℝ) - 1 / (P : ℝ)) := by gcongr
      _ = c * ((n : ℝ) ^ (1 / (P : ℝ)) * (n : ℝ) ^ ((r : ℝ) - 1 / (P : ℝ))) := by ring
      _ = c * (n : ℝ) ^ r := by
          rw [← Real.rpow_add hn_pos, add_sub_cancel, Real.rpow_natCast]
  have hr_pos : (0 : ℝ) < 4 * (r : ℝ) ^ 2 * (n : ℝ) ^ ((r : ℝ) - 1 / (P : ℝ)) := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    positivity
  linarith

end TauCeti.UniformHypergraph
