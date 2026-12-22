module

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Multipartite Blowup Supersaturation and Homomorphism-Monotone Subgraph Copy Lower Bounds

This module develops reusable extremal graph theory infrastructure for passing from homomorphism and
subgraph copy lower bounds for a pattern graph `H₂` to homomorphism and subgraph copy lower bounds
for any pattern graph `H₁` admitting a graph homomorphism `φ : H₁ →g H₂` (and, in particular, for
every bipartite pattern graph `H` from dense edge counts).

1. **Erdős–Simonovits complete-multipartite blowup counting** (`Finset.card_blowup_hom_ge`):
   given `k : ℕ`, positive fiber sizes `t : Fin k → ℕ`, and any family of `k`-tuples
   `J : Finset (Fin k → V)` over a finite vertex type `V`, iterated Hölder / power-mean convexity
   bounds the number of blowup maps `ψ : (Σ i, Fin (t i)) → V` sending every transversal to `J`:
   `(#J : ℝ) ^ (∏ i, t i) * |V| ^ (∑ i, t i) ≤ #(blowup maps) * |V| ^ (k * ∏ i, t i)`.
2. **Homomorphism vs. labelled copy counting** (`SimpleGraph.labelledCopyCount_le_card_hom`,
   `SimpleGraph.card_hom_le_labelledCopyCount_add`,
   `SimpleGraph.labelledCopyCount_eq_card_hom_of_card_le_one`):
   `G.labelledCopyCount H ≤ Nat.card (H →g G) ≤ G.labelledCopyCount H + |W|^2 * |V|^(|W| - 1)`,
   with equality `G.labelledCopyCount H = Nat.card (H →g G)` whenever `|W| ≤ 1`.
3. **Homomorphism-monotone supersaturation** (`SimpleGraph.card_hom_pow_le_of_hom`,
   `SimpleGraph.copyCount_ge_of_hom_copyCount_ge`,
   `SimpleGraph.exists_copyCount_ge_of_hom_copyCount_ge`):
   if `φ : H₁ →g H₂` is a graph homomorphism and `Nat.card (H₂ →g G) ≥ δ * |V|^|W₂|` (respectively
   `G.copyCount H₂ ≥ δ * |V|^|W₂|` with `0 < δ ≤ 1`), embedding `H₁` into the uniform blowup of
   `H₂` of fiber size `m = max 1 |W₁|` yields `Nat.card (H₁ →g G) ≥ δ ^ (m ^ |W₂|) * |V|^|W₁|` and,
   for sufficiently large `|V|`, a quantitative polynomial copy-count lower bound for
   `G.copyCount H₁`.
4. **Bipartite Kővári–Sós–Turán supersaturation** (`SimpleGraph.card_hom_ge_of_isBipartite`,
   `SimpleGraph.copyCount_ge_of_isBipartite`, `SimpleGraph.exists_copyCount_ge_of_isBipartite`):
   applying homomorphism supersaturation along the canonical `2`-coloring `H →g K₂` of any finite
   bipartite graph `H` turns `#G.edgeFinset ≥ ε * |V|^2` into quantitative homomorphism and
   unlabelled copy lower bounds of order `ε ^ (max 1 |W| ^ 2) * |V|^|W|`.
5. **Non-vacuity witnesses**: explicit evaluations and witnesses for `cycleGraph 4` (`K_{2, 2}`) in
   `⊤` and `⊥` on `Fin 4`.

## Main declarations

* `Finset.card_blowup_hom_ge`: complete-multipartite blowup counting lower bound on `[Fintype V]`.
* `SimpleGraph.labelledCopyCount_le_card_hom`, `SimpleGraph.card_hom_le_labelledCopyCount_add`,
  `SimpleGraph.labelledCopyCount_eq_card_hom_of_card_le_one`: comparison between
  `G.labelledCopyCount H` and `Nat.card (H →g G)`.
* `SimpleGraph.card_hom_pow_le_of_hom`: homomorphism density monotonicity along `φ : H₁ →g H₂`.
* `SimpleGraph.copyCount_ge_of_hom_copyCount_ge`,
  `SimpleGraph.exists_copyCount_ge_of_hom_copyCount_ge`: unlabelled copy-count transfer along
  `φ : H₁ →g H₂` with explicit polynomial exponent `max 1 |W₁| ^ |W₂|`.
* `SimpleGraph.card_hom_ge_of_isBipartite`, `SimpleGraph.copyCount_ge_of_isBipartite`,
  `SimpleGraph.exists_copyCount_ge_of_isBipartite`: polynomial homomorphism and copy-count
  supersaturation for arbitrary finite bipartite pattern graphs.
* `SimpleGraph.card_hom_cycleGraph_four_top_fin_four_ge`,
  `SimpleGraph.copyCount_cycleGraph_four_bot_fin_four`: positive and negative witnesses on `C_4`.

## References

* Lior Gishboliner, Asaf Shapira, Yuval Wigderson, *An efficient asymmetric removal lemma and
  its limitations*, arXiv:2301.07693 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function
open scoped BigOperators

namespace Finset

/-! ### 1. Complete-Multipartite Blowup Counting Bound -/

private lemma pow_sum_le_card_pow_mul_sum_pow {α : Type*} (S : Finset α) (f : α → ℝ) (m : ℕ)
    (hm : 1 ≤ m) (hf : ∀ a ∈ S, 0 ≤ f a) :
    (∑ a ∈ S, f a) ^ m ≤ (#S : ℝ) ^ (m - 1) * ∑ a ∈ S, (f a) ^ m := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [zero_pow (by omega : m ≠ 0)]
  · have hcard : (0 : ℝ) < #S := Nat.cast_pos.mpr hS.card_pos
    have hconv := Real.pow_arith_mean_le_arith_mean_pow S (fun _ ↦ (#S : ℝ)⁻¹) f
      (fun _ _ ↦ by positivity)
      (by simp [nsmul_eq_mul, mul_inv_cancel₀ hcard.ne'])
      (fun a ha ↦ hf a ha) m
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv (by positivity : (0 : ℝ) ≤ (#S : ℝ) ^ m)
    have h1 : (#S : ℝ) ^ m * ((#S : ℝ)⁻¹ * ∑ a ∈ S, f a) ^ m = (∑ a ∈ S, f a) ^ m := by
      rw [← mul_pow, ← mul_assoc, mul_inv_cancel₀ hcard.ne', one_mul]
    have hpow : (#S : ℝ) ^ m = (#S : ℝ) ^ (m - 1) * (#S : ℝ) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega]
      rw [pow_succ]
    have h2 : (#S : ℝ) ^ m * ((#S : ℝ)⁻¹ * ∑ a ∈ S, (f a) ^ m) =
        (#S : ℝ) ^ (m - 1) * ∑ a ∈ S, (f a) ^ m := by
      rw [hpow, ← mul_assoc, mul_assoc ((#S : ℝ) ^ (m - 1)), mul_inv_cancel₀ hcard.ne', mul_one]
    linarith

private lemma sum_card_snoc_filter {V : Type*} [Fintype V] [DecidableEq V] {k' : ℕ}
    (J : Finset (Fin (k' + 1) → V)) :
    ∑ v : V, #(univ.filter fun u : Fin k' → V ↦ Fin.snoc u v ∈ J) = #J := by
  rw [← Finset.card_sigma]
  refine Finset.card_nbij (fun p ↦ Fin.snoc p.2 p.1) ?_ ?_ ?_
  · intro p hp
    rw [mem_coe, mem_sigma] at hp
    exact mem_coe.mpr (mem_filter.mp hp.2).2
  · intro p₁ _ p₂ _ h
    have hlast : p₁.1 = p₂.1 := by simpa [Fin.snoc_last] using congr_fun h (Fin.last k')
    have hinit : p₁.2 = p₂.2 := by
      funext i
      simpa [Fin.snoc_castSucc] using congr_fun h i.castSucc
    exact Sigma.ext hlast (heq_of_eq hinit)
  · intro w hw
    rw [mem_coe] at hw
    refine ⟨⟨w (Fin.last k'), Fin.init w⟩, ?_, Fin.snoc_init_self w⟩
    rw [mem_coe, mem_sigma]
    exact ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, by rwa [Fin.snoc_init_self]⟩⟩

private lemma sum_pow_deg_eq_card_hom_succ {V : Type*} [Fintype V] [DecidableEq V] {k' : ℕ}
    (t' : Fin (k' + 1) → ℕ) (J : Finset (Fin (k' + 1) → V)) :
    let t₀ : Fin k' → ℕ := fun i ↦ t' i.castSucc
    let L : V → Finset (Fin k' → V) := fun v ↦ univ.filter fun u ↦ Fin.snoc u v ∈ J
    let isHom₀ (J₀ : Finset (Fin k' → V)) (x : (Σ i : Fin k', Fin (t₀ i)) → V) : Prop :=
      ∀ g : (i : Fin k') → Fin (t₀ i), (fun i ↦ x ⟨i, g i⟩) ∈ J₀
    let isHom₁ (φ : (Σ i : Fin (k' + 1), Fin (t' i)) → V) : Prop :=
      ∀ g : (i : Fin (k' + 1)) → Fin (t' i), (fun i ↦ φ ⟨i, g i⟩) ∈ J
    ∑ x : (Σ i : Fin k', Fin (t₀ i)) → V,
        (#(univ.filter fun v : V ↦ isHom₀ (L v) x)) ^ t' (Fin.last k') =
      #(univ.filter isHom₁) := by
  intro t₀ L isHom₀ isHom₁
  let t_last := t' (Fin.last k')
  let X := (Σ i : Fin k', Fin (t₀ i)) → V
  let d : X → ℕ := fun x ↦ #(univ.filter fun v : V ↦ isHom₀ (L v) x)
  let combine (x : X) (y : Fin t_last → V) : (Σ i : Fin (k' + 1), Fin (t' i)) → V :=
    fun p ↦ Fin.lastCases (motive := fun i ↦ Fin (t' i) → V) y (fun i j ↦ x ⟨i, j⟩) p.1 p.2
  have hcombine_iff : ∀ (x : X) (y : Fin t_last → V),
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
      (d x) ^ t_last = #(univ.filter fun y : Fin t_last → V ↦ ∀ j, isHom₀ (L (y j)) x) := by
    intro x
    let Sx : Finset V := univ.filter fun v : V ↦ isHom₀ (L v) x
    have hpi : #(Fintype.piFinset fun _ : Fin t_last ↦ Sx) = (d x) ^ t_last := by
      simp [Fintype.card_piFinset, Sx, d]
    rw [← hpi]
    congr 1
    ext y
    simp [Sx]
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
      funext ⟨i, j⟩
      simpa [combine] using congr_fun h ⟨i.castSucc, j⟩
    have hy : p₁.2 = p₂.2 := by
      funext j
      simpa [combine] using congr_fun h ⟨Fin.last k', j⟩
    exact Sigma.ext hx (heq_of_eq hy)
  · intro φ hφ
    rw [mem_coe] at hφ
    let x : X := fun p ↦ φ ⟨p.1.castSucc, p.2⟩
    let y : Fin t_last → V := fun j ↦ φ ⟨Fin.last k', j⟩
    have heq : combine x y = φ := by
      funext ⟨i, j⟩
      induction i using Fin.lastCases <;> simp [combine, x, y]
    refine ⟨⟨x, y⟩, ?_, heq⟩
    rw [mem_coe, mem_sigma]
    refine ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    exact (hcombine_iff x y).mp (heq.symm ▸ (mem_filter.mp hφ).2)

/-- **Complete-multipartite blowup counting bound** (Erdős 1964 / Erdős–Simonovits).
For any finite vertex type `V`, arity `k`, positive fiber sizes `t : Fin k → ℕ`, and tuple set
`J : Finset (Fin k → V)`, the number of blowup assignments `φ : (Σ i, Fin (t i)) → V` sending every
transversal `g : (i : Fin k) → Fin (t i)` into `J` satisfies
`(#J) ^ (∏ i, t i) * |V| ^ (∑ i, t i) ≤ #(blowup maps) * |V| ^ (k * ∏ i, t i)`. -/
theorem card_blowup_hom_ge {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ (k : ℕ) (t : Fin k → ℕ), (∀ i, 0 < t i) →
      ∀ (J : Finset (Fin k → V)),
        (#J : ℝ) ^ (∏ i : Fin k, t i) * (Fintype.card V : ℝ) ^ (∑ i : Fin k, t i) ≤
          (#(univ.filter fun φ : (Σ i : Fin k, Fin (t i)) → V ↦
            ∀ g : (i : Fin k) → Fin (t i), (fun i ↦ φ ⟨i, g i⟩) ∈ J) : ℝ) *
            (Fintype.card V : ℝ) ^ (k * ∏ i : Fin k, t i) := by
  cases isEmpty_or_nonempty V with
  | inl hV =>
    intro k t ht J
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [Fin.prod_univ_zero, pow_one, Fin.sum_univ_zero, pow_zero, mul_one]
      exact_mod_cast Finset.card_le_card_of_injOn
        (fun _ : Fin 0 → V ↦ fun p : Σ i : Fin 0, Fin (t i) ↦ Fin.elim0 p.1)
        (fun v hv ↦ by
          rw [mem_coe] at hv ⊢
          rw [mem_filter]
          refine ⟨mem_univ _, fun g ↦ ?_⟩
          convert hv using 1)
        (fun v₁ _ v₂ _ _ ↦ Subsingleton.elim v₁ v₂)
    · have hsum_pos : 0 < ∑ i : Fin k, t i :=
        Finset.sum_pos (fun i _ ↦ ht i) ⟨⟨0, hk⟩, mem_univ _⟩
      have hcard0 : Fintype.card V = 0 := Fintype.card_eq_zero
      rw [hcard0, Nat.cast_zero, zero_pow hsum_pos.ne', mul_zero]
      positivity
  | inr hV =>
    have hn : 0 < Fintype.card V := Fintype.card_pos
    intro k
    induction k with
    | zero =>
      intro t _ J
      simp only [Fin.prod_univ_zero, pow_one, Fin.sum_univ_zero, pow_zero, mul_one]
      exact_mod_cast Finset.card_le_card_of_injOn
        (fun _ : Fin 0 → V ↦ fun p : Σ i : Fin 0, Fin (t i) ↦ Fin.elim0 p.1)
        (fun v hv ↦ by
          rw [mem_coe] at hv ⊢
          rw [mem_filter]
          refine ⟨mem_univ _, fun g ↦ ?_⟩
          convert hv using 1)
        (fun v₁ _ v₂ _ _ ↦ Subsingleton.elim v₁ v₂)
    | succ k' ih =>
      intro t' ht' J
      set n : ℕ := Fintype.card V
      let t₀ : Fin k' → ℕ := fun i ↦ t' i.castSucc
      have ht₀ : ∀ i, 0 < t₀ i := fun i ↦ ht' i.castSucc
      let t_last : ℕ := t' (Fin.last k')
      have ht_last : 0 < t_last := ht' (Fin.last k')
      let π₀ : ℕ := ∏ i : Fin k', t₀ i
      have hπ₀ : 1 ≤ π₀ := Finset.one_le_prod fun i _ ↦ ht₀ i
      let σ₀ : ℕ := ∑ i : Fin k', t₀ i
      rw [Fin.prod_univ_castSucc t', Fin.sum_univ_castSucc t']
      change (#J : ℝ) ^ (π₀ * t_last) * (n : ℝ) ^ (σ₀ + t_last) ≤ _
      let L : V → Finset (Fin k' → V) := fun v ↦ univ.filter fun u ↦ Fin.snoc u v ∈ J
      have hsum_L : ∑ v : V, #(L v) = #J := sum_card_snoc_filter J
      let isHom₀ (J₀ : Finset (Fin k' → V)) (x : (Σ i : Fin k', Fin (t₀ i)) → V) : Prop :=
        ∀ g : (i : Fin k') → Fin (t₀ i), (fun i ↦ x ⟨i, g i⟩) ∈ J₀
      let isHom₁ (φ : (Σ i : Fin (k' + 1), Fin (t' i)) → V) : Prop :=
        ∀ g : (i : Fin (k' + 1)) → Fin (t' i), (fun i ↦ φ ⟨i, g i⟩) ∈ J
      let X := (Σ i : Fin k', Fin (t₀ i)) → V
      have hcard_X : Fintype.card X = n ^ σ₀ := by
        simp [Fintype.card_pi, X, σ₀, n]
      let d : X → ℕ := fun x ↦ #(univ.filter fun v : V ↦ isHom₀ (L v) x)
      have hsum_d : ∑ x : X, (d x : ℝ) = ∑ v : V, (#(univ.filter (isHom₀ (L v))) : ℝ) := by
        norm_cast
        simp only [d, card_filter]
        exact Finset.sum_comm
      have hhom_succ : ∑ x : X, (d x) ^ t_last = #(univ.filter isHom₁) :=
        sum_pow_deg_eq_card_hom_succ t' J
      have hstep1 : (#J : ℝ) ^ π₀ ≤ (n : ℝ) ^ (π₀ - 1) * ∑ v : V, (#(L v) : ℝ) ^ π₀ := by
        have h := pow_sum_le_card_pow_mul_sum_pow univ (fun v : V ↦ (#(L v) : ℝ)) π₀ hπ₀
          (fun _ _ ↦ by positivity)
        simpa [← Nat.cast_sum, hsum_L, n] using h
      have hstep2 : (∑ v : V, (#(L v) : ℝ) ^ π₀) * (n : ℝ) ^ σ₀ ≤
          (∑ x : X, (d x : ℝ)) * (n : ℝ) ^ (k' * π₀) := by
        rw [Finset.sum_mul, hsum_d, Finset.sum_mul]
        exact Finset.sum_le_sum fun v _ ↦ ih t₀ ht₀ (L v)
      have hstep3 : (#J : ℝ) ^ π₀ * (n : ℝ) ^ σ₀ ≤
          (n : ℝ) ^ ((k' + 1) * π₀ - 1) * ∑ x : X, (d x : ℝ) := by
        calc (#J : ℝ) ^ π₀ * (n : ℝ) ^ σ₀
            ≤ ((n : ℝ) ^ (π₀ - 1) * ∑ v : V, (#(L v) : ℝ) ^ π₀) * (n : ℝ) ^ σ₀ := by gcongr
          _ = (n : ℝ) ^ (π₀ - 1) * ((∑ v : V, (#(L v) : ℝ) ^ π₀) * (n : ℝ) ^ σ₀) := by ring
          _ ≤ (n : ℝ) ^ (π₀ - 1) * ((∑ x : X, (d x : ℝ)) * (n : ℝ) ^ (k' * π₀)) := by gcongr
          _ = (n : ℝ) ^ ((π₀ - 1) + k' * π₀) * ∑ x : X, (d x : ℝ) := by rw [pow_add]; ring
          _ = (n : ℝ) ^ ((k' + 1) * π₀ - 1) * ∑ x : X, (d x : ℝ) := by
              have hexp : (π₀ - 1) + k' * π₀ = (k' + 1) * π₀ - 1 := by
                have : (k' + 1) * π₀ = π₀ + k' * π₀ := by ring
                omega
              rw [hexp]
      have hstep4 : (∑ x : X, (d x : ℝ)) ^ t_last ≤
          (n : ℝ) ^ (σ₀ * (t_last - 1)) * (#(univ.filter isHom₁) : ℝ) := by
        have h := pow_sum_le_card_pow_mul_sum_pow univ (fun x : X ↦ (d x : ℝ)) t_last ht_last
          (fun _ _ ↦ by positivity)
        rw [Finset.card_univ, hcard_X, Nat.cast_pow, ← pow_mul] at h
        have hsum_cast : ∑ x : X, (d x : ℝ) ^ t_last = (#(univ.filter isHom₁) : ℝ) := by
          exact_mod_cast hhom_succ
        rwa [hsum_cast] at h
      have hstep5 : ((#J : ℝ) ^ π₀ * (n : ℝ) ^ σ₀) ^ t_last ≤
          ((n : ℝ) ^ ((k' + 1) * π₀ - 1) * ∑ x : X, (d x : ℝ)) ^ t_last :=
        pow_le_pow_left₀ (by positivity) hstep3 t_last
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_pow, ← pow_mul] at hstep5
      have hstep6 : (#J : ℝ) ^ (π₀ * t_last) * (n : ℝ) ^ (σ₀ * t_last) * (n : ℝ) ^ t_last ≤
          (n : ℝ) ^ (((k' + 1) * π₀ - 1) * t_last) *
            ((n : ℝ) ^ (σ₀ * (t_last - 1)) * (#(univ.filter isHom₁) : ℝ)) *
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
          ((#J : ℝ) ^ (π₀ * t_last) * (n : ℝ) ^ (σ₀ + t_last)) ≤
        (n : ℝ) ^ (σ₀ * (t_last - 1)) *
          ((#(univ.filter isHom₁) : ℝ) * (n : ℝ) ^ ((k' + 1) * (π₀ * t_last))) := by
        have hlhs : (#J : ℝ) ^ (π₀ * t_last) * (n : ℝ) ^ (σ₀ * t_last) * (n : ℝ) ^ t_last =
            (n : ℝ) ^ (σ₀ * (t_last - 1)) *
              ((#J : ℝ) ^ (π₀ * t_last) * (n : ℝ) ^ (σ₀ + t_last)) := by
          rw [mul_assoc ((#J : ℝ) ^ (π₀ * t_last)), ← pow_add, hexp_lhs, pow_add]; ring
        have hrhs : (n : ℝ) ^ (((k' + 1) * π₀ - 1) * t_last) *
            ((n : ℝ) ^ (σ₀ * (t_last - 1)) * (#(univ.filter isHom₁) : ℝ)) * (n : ℝ) ^ t_last =
            (n : ℝ) ^ (σ₀ * (t_last - 1)) *
              ((#(univ.filter isHom₁) : ℝ) * (n : ℝ) ^ ((k' + 1) * (π₀ * t_last))) := by
          rw [show (n : ℝ) ^ (((k' + 1) * π₀ - 1) * t_last) *
                ((n : ℝ) ^ (σ₀ * (t_last - 1)) * (#(univ.filter isHom₁) : ℝ)) *
                (n : ℝ) ^ t_last =
              (#(univ.filter isHom₁) : ℝ) *
                ((n : ℝ) ^ (((k' + 1) * π₀ - 1) * t_last) *
                  (n : ℝ) ^ (σ₀ * (t_last - 1)) * (n : ℝ) ^ t_last) by ring]
          rw [← pow_add, ← pow_add, hexp_rhs, pow_add]; ring
        rwa [hlhs, hrhs] at hstep6
      exact le_of_mul_le_mul_left hstep7 (by positivity)

end Finset

namespace SimpleGraph

/-! ### 2. Homomorphism Counts vs. Labelled Copy Counts -/

section HomVsCopies

private lemma card_not_injective_le {W V : Type*} [Fintype W] [Fintype V] [DecidableEq W]
    [DecidableEq V] :
    #(univ.filter fun ψ : W → V ↦ ¬ Injective ψ) ≤
      (Fintype.card W) ^ 2 * (Fintype.card V) ^ (Fintype.card W - 1) := by
  let Pairs : Finset (W × W) := univ.filter fun p ↦ p.1 ≠ p.2
  let Sp : W × W → Finset (W → V) := fun p ↦ univ.filter fun ψ ↦ ψ p.1 = ψ p.2
  have hsub : (univ.filter fun ψ : W → V ↦ ¬ Injective ψ) ⊆ Pairs.biUnion Sp := by
    intro ψ hψ
    have hni : ¬ Injective ψ := (mem_filter.mp hψ).2
    rw [Injective] at hni
    push Not at hni
    obtain ⟨w₁, w₂, heq, hne⟩ := hni
    exact mem_biUnion.mpr ⟨(w₁, w₂), mem_filter.mpr ⟨mem_univ _, hne⟩,
      mem_filter.mpr ⟨mem_univ _, heq⟩⟩
  have hSp : ∀ p ∈ Pairs, #(Sp p) ≤ (Fintype.card V) ^ (Fintype.card W - 1) := by
    intro p hp
    have hne : p.1 ≠ p.2 := (mem_filter.mp hp).2
    let rest (ψ : W → V) : {w : W // w ≠ p.2} → V := fun w ↦ ψ w.val
    have hinj : Set.InjOn rest (Sp p) := by
      intro ψ₁ hψ₁ ψ₂ hψ₂ h
      rw [mem_coe, mem_filter] at hψ₁ hψ₂
      funext w
      by_cases hw : w = p.2
      · rw [hw, ← hψ₁.2, ← hψ₂.2]
        exact congr_fun h ⟨p.1, hne⟩
      · exact congr_fun h ⟨w, hw⟩
    have hcard_sub : Fintype.card ({w : W // w ≠ p.2} → V) =
        (Fintype.card V) ^ (Fintype.card W - 1) := by
      simp [Fintype.card_pi]
    rw [← hcard_sub]
    exact Finset.card_le_card_of_injOn rest (fun _ _ ↦ mem_coe.mpr (mem_univ _)) hinj
  have hPairs : #Pairs ≤ (Fintype.card W) ^ 2 :=
    (Finset.card_le_card (subset_univ _)).trans_eq (by simp [sq])
  calc #(univ.filter fun ψ : W → V ↦ ¬ Injective ψ)
      ≤ #(Pairs.biUnion Sp) := card_le_card hsub
    _ ≤ ∑ p ∈ Pairs, #(Sp p) := card_biUnion_le
    _ ≤ ∑ _p ∈ Pairs, (Fintype.card V) ^ (Fintype.card W - 1) := sum_le_sum hSp
    _ = #Pairs * (Fintype.card V) ^ (Fintype.card W - 1) := by simp
    _ ≤ (Fintype.card W) ^ 2 * (Fintype.card V) ^ (Fintype.card W - 1) :=
        Nat.mul_le_mul_right _ hPairs

/-- Every labelled copy of `H` in `G` is an injective homomorphism, so
`G.labelledCopyCount H ≤ Nat.card (H →g G)`. -/
theorem labelledCopyCount_le_card_hom {W V : Type*} [Fintype W] [Fintype V]
    (H : SimpleGraph W) (G : SimpleGraph V) :
    G.labelledCopyCount H ≤ Nat.card (H →g G) := by
  rw [← card_injective_hom_eq_labelledCopyCount]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- When `|W| ≤ 1`, every map out of `W` is injective, so
`G.labelledCopyCount H = Nat.card (H →g G)`. -/
theorem labelledCopyCount_eq_card_hom_of_card_le_one {W V : Type*} [Fintype W] [Fintype V]
    (H : SimpleGraph W) (G : SimpleGraph V) (hW : Fintype.card W ≤ 1) :
    G.labelledCopyCount H = Nat.card (H →g G) := by
  have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp hW
  rw [← card_injective_hom_eq_labelledCopyCount]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ Function.injective_of_subsingleton _)

/-- The total number of homomorphisms `H →g G` exceeds the number of injective homomorphisms
`G.labelledCopyCount H` by at most `|W|^2 * |V|^(|W| - 1)` non-injective vertex maps. -/
theorem card_hom_le_labelledCopyCount_add {W V : Type*} [Fintype W] [Fintype V]
    (H : SimpleGraph W) (G : SimpleGraph V) :
    Nat.card (H →g G) ≤
      G.labelledCopyCount H + (Fintype.card W) ^ 2 * (Fintype.card V) ^ (Fintype.card W - 1) := by
  classical
  let HomSet : Finset (W → V) := univ.filter fun ψ ↦ ∀ a b, H.Adj a b → G.Adj (ψ a) (ψ b)
  let InjHom : Finset (W → V) := HomSet.filter Injective
  let NonInjHom : Finset (W → V) := HomSet.filter fun ψ ↦ ¬ Injective ψ
  have hhom : Nat.card (H →g G) = #HomSet := by
    rw [card_hom_eq_card_adjPreservingMaps, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hinj : G.labelledCopyCount H = #InjHom := by
    rw [← card_injective_hom_eq_labelledCopyCount,
      card_injective_hom_eq_card_injective_adjPreservingMaps,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext ψ
    simp [InjHom, HomSet, and_comm]
  have hsplit : #HomSet = #InjHom + #NonInjHom :=
    (card_filter_add_card_filter_not (s := HomSet) (p := Injective)).symm
  have hnoninj : #NonInjHom ≤ #(univ.filter fun ψ : W → V ↦ ¬ Injective ψ) :=
    card_le_card fun ψ hψ ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hψ).2⟩
  rw [hhom, hinj, hsplit]
  exact Nat.add_le_add_left (hnoninj.trans card_not_injective_le) _

end HomVsCopies

/-! ### 3. Homomorphism-Monotone Supersaturation -/

section HomSupersat

/-- **Homomorphism-monotone supersaturation**: if `φ : H₁ →g H₂` is a graph homomorphism between
finite simple graphs and `Nat.card (H₂ →g G) ≥ δ * |V|^|W₂|` with `0 ≤ δ ≤ 1`, then
`Nat.card (H₁ →g G) ≥ δ ^ (max 1 |W₁| ^ |W₂|) * |V|^|W₁|`. -/
theorem card_hom_pow_le_of_hom {W₁ W₂ V : Type*} [Fintype W₁] [Fintype W₂] [Fintype V]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (φ : H₁ →g H₂) (G : SimpleGraph V)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hG : δ * (Fintype.card V : ℝ) ^ Fintype.card W₂ ≤ (Nat.card (H₂ →g G) : ℝ)) :
    δ ^ ((max 1 (Fintype.card W₁)) ^ Fintype.card W₂) * (Fintype.card V : ℝ) ^ Fintype.card W₁ ≤
      (Nat.card (H₁ →g G) : ℝ) := by
  classical
  cases isEmpty_or_nonempty V with
  | inl hV =>
    rcases Nat.eq_zero_or_pos (Fintype.card W₁) with hW₁0 | hW₁pos
    · have : IsEmpty W₁ := Fintype.card_eq_zero_iff.mp hW₁0
      have hcard_one : Nat.card (H₁ →g G) = 1 := by
        rw [card_hom_eq_card_adjPreservingMaps]
        have : Unique {ψ : W₁ → V // ∀ a b, H₁.Adj a b → G.Adj (ψ a) (ψ b)} :=
          { default := ⟨isEmptyElim, fun a ↦ isEmptyElim a⟩
            uniq := fun x ↦ Subtype.ext (funext fun a ↦ isEmptyElim a) }
        exact Nat.card_unique
      rw [hW₁0, pow_zero, mul_one, hcard_one, Nat.cast_one]
      exact pow_le_one₀ hδ0 hδ1
    · rw [Fintype.card_eq_zero (α := V), Nat.cast_zero, zero_pow hW₁pos.ne', mul_zero]
      positivity
  | inr hV =>
    set k : ℕ := Fintype.card W₂
    set w₁ : ℕ := Fintype.card W₁
    set m : ℕ := max 1 w₁
    have hm_pos : 1 ≤ m := le_max_left 1 w₁
    have hw₁_le_m : w₁ ≤ m := le_max_right 1 w₁
    set n : ℕ := Fintype.card V
    have hn_pos : 0 < n := Fintype.card_pos
    let e₂ : W₂ ≃ Fin k := Fintype.equivFin W₂
    let e₁ : W₁ ≃ Fin w₁ := Fintype.equivFin W₁
    let t : Fin k → ℕ := fun _ ↦ m
    have ht : ∀ i, 0 < t i := fun _ ↦ hm_pos
    let J : Finset (Fin k → V) :=
      univ.filter fun u ↦ ∀ a b : W₂, H₂.Adj a b → G.Adj (u (e₂ a)) (u (e₂ b))
    have hJ_card : #J = Nat.card (H₂ →g G) := by
      rw [card_hom_eq_card_adjPreservingMaps, Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine Finset.card_nbij (fun u ↦ fun a ↦ u (e₂ a)) ?_ ?_ ?_
      · intro u hu
        rw [mem_coe, mem_filter] at hu ⊢
        exact ⟨mem_univ _, hu.2⟩
      · intro u₁ _ u₂ _ heq
        funext i
        simpa using congr_fun heq (e₂.symm i)
      · intro ψ hψ
        rw [mem_coe, mem_filter] at hψ
        refine ⟨fun i ↦ ψ (e₂.symm i), ?_, ?_⟩
        · rw [mem_coe, mem_filter]
          refine ⟨mem_univ _, fun a b hab ↦ ?_⟩
          simpa using hψ.2 a b hab
        · funext a
          simp
    let B := Σ _ : Fin k, Fin m
    let BlowupHom : Finset (B → V) :=
      univ.filter fun ψ : B → V ↦ ∀ g : (i : Fin k) → Fin (t i), (fun i ↦ ψ ⟨i, g i⟩) ∈ J
    have hblow := Finset.card_blowup_hom_ge k t ht J
    have hprod_t : ∏ _i : Fin k, m = m ^ k := by simp
    have hsum_t : ∑ _i : Fin k, m = k * m := by simp
    change (#J : ℝ) ^ (∏ i : Fin k, t i) * (n : ℝ) ^ (∑ i : Fin k, t i) ≤
      (#BlowupHom : ℝ) * (n : ℝ) ^ (k * ∏ i : Fin k, t i) at hblow
    simp only [t, hprod_t, hsum_t] at hblow
    let ιFun : W₁ → B := fun x ↦ ⟨e₂ (φ x), Fin.castLE hw₁_le_m (e₁ x)⟩
    have hι_inj : Injective ιFun := fun x y hxy ↦ by
      have h2 : Fin.castLE hw₁_le_m (e₁ x) = Fin.castLE hw₁_le_m (e₁ y) :=
        (Sigma.mk.inj_iff.mp hxy).2 |> eq_of_heq
      exact e₁.injective (Fin.castLE_injective hw₁_le_m h2)
    let ComplB := {b : B // b ∉ Set.range ιFun}
    have hcard_B : Fintype.card B = k * m := by simp [B]
    have hcard_range : Fintype.card (Set.range ιFun) = w₁ :=
      Set.card_range_of_injective hι_inj
    have hw₁_le_km : w₁ ≤ k * m := by
      have : Fintype.card W₁ ≤ Fintype.card B := Fintype.card_le_of_injective ιFun hι_inj
      simpa [hcard_B, w₁] using this
    have hcard_ComplB : Fintype.card ComplB = k * m - w₁ := by
      have hsum : Fintype.card ComplB = Fintype.card B - Fintype.card (Set.range ιFun) :=
        Fintype.card_subtype_compl (fun b : B ↦ b ∈ Set.range ιFun)
      have hrange_eq : Fintype.card {b : B // b ∈ Set.range ιFun} = w₁ := hcard_range
      rw [hsum, hcard_B, hrange_eq]
    let H₁HomSet : Finset (W₁ → V) := univ.filter fun f ↦ ∀ x y, H₁.Adj x y → G.Adj (f x) (f y)
    have hH₁_card : #H₁HomSet = Nat.card (H₁ →g G) := by
      rw [card_hom_eq_card_adjPreservingMaps, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hres_mem : ∀ ψ ∈ BlowupHom, (fun x ↦ ψ (ιFun x)) ∈ H₁HomSet := by
      intro ψ hψ
      rw [mem_filter] at hψ ⊢
      refine ⟨mem_univ _, fun x y hxy ↦ ?_⟩
      have hφ_adj : H₂.Adj (φ x) (φ y) := φ.map_rel hxy
      have hφ_ne : e₂ (φ x) ≠ e₂ (φ y) := fun heq ↦ (H₂.ne_of_adj hφ_adj) (e₂.injective heq)
      let g : (i : Fin k) → Fin m := fun i ↦
        if i = e₂ (φ x) then Fin.castLE hw₁_le_m (e₁ x)
        else if i = e₂ (φ y) then Fin.castLE hw₁_le_m (e₁ y)
        else ⟨0, hm_pos⟩
      have hgJ := hψ.2 g
      have hmem := (mem_filter.mp hgJ).2 (φ x) (φ y) hφ_adj
      have hgx : g (e₂ (φ x)) = Fin.castLE hw₁_le_m (e₁ x) := by simp [g]
      have hgy : g (e₂ (φ y)) = Fin.castLE hw₁_le_m (e₁ y) := by simp [g, hφ_ne.symm]
      dsimp only at hmem
      rw [hgx, hgy] at hmem
      exact hmem
    have hBlowup_le : #BlowupHom ≤ #H₁HomSet * n ^ (k * m - w₁) := by
      have hcard_prod : #(H₁HomSet ×ˢ (univ : Finset (ComplB → V))) =
          #H₁HomSet * n ^ (k * m - w₁) := by
        rw [card_product, card_univ, Fintype.card_fun, hcard_ComplB]
      rw [← hcard_prod]
      refine Finset.card_le_card_of_injOn
        (fun ψ ↦ (fun x ↦ ψ (ιFun x), fun b : ComplB ↦ ψ b.val))
        (fun ψ hψ ↦ ?_) (fun ψ₁ _ ψ₂ _ heq ↦ ?_)
      · rw [mem_coe] at hψ ⊢
        exact mem_product.mpr ⟨hres_mem ψ hψ, mem_univ _⟩
      · have h1 := congr_arg Prod.fst heq
        have h2 := congr_arg Prod.snd heq
        funext b
        by_cases hb : b ∈ Set.range ιFun
        · obtain ⟨x, rfl⟩ := hb
          exact congr_fun h1 x
        · exact congr_fun h2 ⟨b, hb⟩
    have hJ_ge : δ ^ (m ^ k) * (n : ℝ) ^ (k * m ^ k) ≤ (#J : ℝ) ^ (m ^ k) := by
      have h1 : (δ * (n : ℝ) ^ k) ^ (m ^ k) ≤ (#J : ℝ) ^ (m ^ k) :=
        pow_le_pow_left₀ (by positivity) (by rwa [hJ_card]) (m ^ k)
      rwa [mul_pow, ← pow_mul] at h1
    have hlhs : δ ^ (m ^ k) * (n : ℝ) ^ (k * m ^ k + k * m) ≤
        (#BlowupHom : ℝ) * (n : ℝ) ^ (k * m ^ k) := by
      calc δ ^ (m ^ k) * (n : ℝ) ^ (k * m ^ k + k * m)
          = (δ ^ (m ^ k) * (n : ℝ) ^ (k * m ^ k)) * (n : ℝ) ^ (k * m) := by
            rw [pow_add, mul_assoc]
        _ ≤ (#J : ℝ) ^ (m ^ k) * (n : ℝ) ^ (k * m) := by gcongr
        _ ≤ (#BlowupHom : ℝ) * (n : ℝ) ^ (k * m ^ k) := hblow
    set rem : ℕ := k * m ^ k + k * m - w₁
    have hrhs : (#BlowupHom : ℝ) * (n : ℝ) ^ (k * m ^ k) ≤
        (Nat.card (H₁ →g G) : ℝ) * (n : ℝ) ^ rem := by
      have hcast : (#BlowupHom : ℝ) ≤ (Nat.card (H₁ →g G) : ℝ) * (n : ℝ) ^ (k * m - w₁) := by
        rw [← hH₁_card]
        exact_mod_cast hBlowup_le
      calc (#BlowupHom : ℝ) * (n : ℝ) ^ (k * m ^ k)
          ≤ ((Nat.card (H₁ →g G) : ℝ) * (n : ℝ) ^ (k * m - w₁)) * (n : ℝ) ^ (k * m ^ k) := by
            gcongr
        _ = (Nat.card (H₁ →g G) : ℝ) * ((n : ℝ) ^ (k * m - w₁) * (n : ℝ) ^ (k * m ^ k)) := by ring
        _ = (Nat.card (H₁ →g G) : ℝ) * (n : ℝ) ^ rem := by
            rw [← pow_add]
            congr 2
            dsimp only [rem]
            omega
    have hcomb := hlhs.trans hrhs
    have hexp_eq : k * m ^ k + k * m = rem + w₁ := by
      dsimp only [rem]
      omega
    have hfactor : (n : ℝ) ^ rem * (δ ^ (m ^ k) * (n : ℝ) ^ w₁) ≤
        (n : ℝ) ^ rem * (Nat.card (H₁ →g G) : ℝ) := by
      have h1 : δ ^ (m ^ k) * (n : ℝ) ^ (k * m ^ k + k * m) =
          (n : ℝ) ^ rem * (δ ^ (m ^ k) * (n : ℝ) ^ w₁) := by
        rw [hexp_eq, pow_add]
        ring
      have h2 : (Nat.card (H₁ →g G) : ℝ) * (n : ℝ) ^ rem =
          (n : ℝ) ^ rem * (Nat.card (H₁ →g G) : ℝ) := mul_comm _ _
      rwa [h1, h2] at hcomb
    exact le_of_mul_le_mul_left hfactor (by positivity)

/-- **Unlabelled copy-count supersaturation along a graph homomorphism**:
given `φ : H₁ →g H₂` and `0 < δ ≤ 1`, every finite graph `G` on
`|V| ≥ ⌈2 * |W₁|^2 / δ ^ (max 1 |W₁| ^ |W₂|)⌉₊` vertices with `G.copyCount H₂ ≥ δ * |V|^|W₂|`
satisfies `G.copyCount H₁ ≥ (δ ^ (max 1 |W₁| ^ |W₂|) / (2 * |W₁|!)) * |V|^|W₁|`. -/
theorem copyCount_ge_of_hom_copyCount_ge {W₁ W₂ V : Type*} [Fintype W₁] [Fintype W₂] [Fintype V]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (φ : H₁ →g H₂) (G : SimpleGraph V)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hV : ⌈2 * (Fintype.card W₁ : ℝ) ^ 2 / δ ^ ((max 1 (Fintype.card W₁)) ^ Fintype.card W₂)⌉₊ ≤
      Fintype.card V)
    (hG : δ * (Fintype.card V : ℝ) ^ Fintype.card W₂ ≤ (G.copyCount H₂ : ℝ)) :
    (δ ^ ((max 1 (Fintype.card W₁)) ^ Fintype.card W₂) /
        (2 * ((Fintype.card W₁).factorial : ℝ))) *
      (Fintype.card V : ℝ) ^ Fintype.card W₁ ≤ (G.copyCount H₁ : ℝ) := by
  classical
  have hfin₂ : Finite (H₂ ≃g H₂) :=
    Finite.of_injective RelIso.toEquiv fun _ _ h ↦ by ext x; exact Equiv.congr_fun h x
  have haut₂_pos : 1 ≤ Nat.card (H₂ ≃g H₂) := Nat.card_pos
  have hcopy_le_hom₂ : G.copyCount H₂ ≤ Nat.card (H₂ →g G) := by
    calc G.copyCount H₂
        ≤ Nat.card (H₂ ≃g H₂) * G.copyCount H₂ := Nat.le_mul_of_pos_left _ haut₂_pos
      _ = G.labelledCopyCount H₂ := (labelledCopyCount_eq_card_iso_mul_copyCount G H₂).symm
      _ ≤ Nat.card (H₂ →g G) := labelledCopyCount_le_card_hom H₂ G
  have hG_hom : δ * (Fintype.card V : ℝ) ^ Fintype.card W₂ ≤ (Nat.card (H₂ →g G) : ℝ) :=
    hG.trans (by exact_mod_cast hcopy_le_hom₂)
  set w₁ : ℕ := Fintype.card W₁
  set δ' : ℝ := δ ^ ((max 1 w₁) ^ Fintype.card W₂)
  have hδ'_pos : 0 < δ' := pow_pos hδ0 _
  have hhom₁ : δ' * (Fintype.card V : ℝ) ^ w₁ ≤ (Nat.card (H₁ →g G) : ℝ) :=
    card_hom_pow_le_of_hom φ G hδ0.le hδ1 hG_hom
  have haut₁_le : Nat.card (H₁ ≃g H₁) ≤ w₁.factorial := by
    calc Nat.card (H₁ ≃g H₁)
        ≤ Nat.card (Equiv.Perm W₁) :=
          Nat.card_le_card_of_injective RelIso.toEquiv fun _ _ h ↦ by
            ext x; exact Equiv.congr_fun h x
      _ = w₁.factorial := by
          rw [Nat.card_eq_fintype_card, Fintype.card_perm]
  rcases le_or_gt w₁ 1 with hw₁ | hw₁
  · have hlab_eq : G.labelledCopyCount H₁ = Nat.card (H₁ →g G) :=
      labelledCopyCount_eq_card_hom_of_card_le_one H₁ G hw₁
    have horb := labelledCopyCount_eq_card_iso_mul_copyCount G H₁
    have hfac_pos : (0 : ℝ) < w₁.factorial := Nat.cast_pos.mpr (Nat.factorial_pos w₁)
    have hlab_le : (G.labelledCopyCount H₁ : ℝ) ≤ (w₁.factorial : ℝ) * (G.copyCount H₁ : ℝ) := by
      rw [horb, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast haut₁_le) (Nat.cast_nonneg _)
    calc (δ' / (2 * (w₁.factorial : ℝ))) * (Fintype.card V : ℝ) ^ w₁
        ≤ (δ' / (w₁.factorial : ℝ)) * (Fintype.card V : ℝ) ^ w₁ := by
          gcongr
          linarith
      _ = (δ' * (Fintype.card V : ℝ) ^ w₁) / (w₁.factorial : ℝ) := div_mul_eq_mul_div _ _ _
      _ ≤ (G.labelledCopyCount H₁ : ℝ) / (w₁.factorial : ℝ) := by
          rw [hlab_eq]
          exact div_le_div_of_nonneg_right hhom₁ hfac_pos.le
      _ ≤ ((w₁.factorial : ℝ) * (G.copyCount H₁ : ℝ)) / (w₁.factorial : ℝ) :=
          div_le_div_of_nonneg_right hlab_le hfac_pos.le
      _ = (G.copyCount H₁ : ℝ) := mul_div_cancel_left₀ _ hfac_pos.ne'
  · set n : ℕ := Fintype.card V
    have hn_ge : 2 * (w₁ : ℝ) ^ 2 / δ' ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hV)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : (0 : ℝ) < 2 * (w₁ : ℝ) ^ 2 / δ' := by positivity
      linarith
    have hnoninj_le : ((w₁ : ℝ) ^ 2) * (n : ℝ) ^ (w₁ - 1) ≤ (δ' / 2) * (n : ℝ) ^ w₁ := by
      have hw₁_pow : (n : ℝ) ^ w₁ = (n : ℝ) * (n : ℝ) ^ (w₁ - 1) := by
        conv_lhs => rw [show w₁ = (w₁ - 1) + 1 by omega]
        rw [pow_succ']
      have h1 : 2 * (w₁ : ℝ) ^ 2 ≤ (n : ℝ) * δ' := (div_le_iff₀ hδ'_pos).mp hn_ge
      have h2 : (w₁ : ℝ) ^ 2 ≤ (δ' / 2) * (n : ℝ) := by linarith
      rw [hw₁_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    have hhom_upper : (Nat.card (H₁ →g G) : ℝ) ≤
        (G.labelledCopyCount H₁ : ℝ) + (w₁ : ℝ) ^ 2 * (n : ℝ) ^ (w₁ - 1) := by
      exact_mod_cast card_hom_le_labelledCopyCount_add H₁ G
    have hlab_ge : (δ' / 2) * (n : ℝ) ^ w₁ ≤ (G.labelledCopyCount H₁ : ℝ) := by
      linarith
    have horb := labelledCopyCount_eq_card_iso_mul_copyCount G H₁
    have hfac_pos : (0 : ℝ) < w₁.factorial := Nat.cast_pos.mpr (Nat.factorial_pos w₁)
    have hlab_le : (G.labelledCopyCount H₁ : ℝ) ≤ (w₁.factorial : ℝ) * (G.copyCount H₁ : ℝ) := by
      rw [horb, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast haut₁_le) (Nat.cast_nonneg _)
    calc (δ' / (2 * (w₁.factorial : ℝ))) * (n : ℝ) ^ w₁
        = ((δ' / 2) * (n : ℝ) ^ w₁) / (w₁.factorial : ℝ) := by ring
      _ ≤ ((w₁.factorial : ℝ) * (G.copyCount H₁ : ℝ)) / (w₁.factorial : ℝ) :=
          div_le_div_of_nonneg_right (hlab_ge.trans hlab_le) hfac_pos.le
      _ = (G.copyCount H₁ : ℝ) := mul_div_cancel_left₀ _ hfac_pos.ne'

/-- Existential threshold packaging of `SimpleGraph.copyCount_ge_of_hom_copyCount_ge` across all
host vertex types. -/
theorem exists_copyCount_ge_of_hom_copyCount_ge.{u₁, u₂, v} {W₁ : Type u₁} {W₂ : Type u₂}
    [Fintype W₁] [Fintype W₂] {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (φ : H₁ →g H₂)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ n₀ : ℕ, ∀ {V : Type v} [Fintype V] (G : SimpleGraph V),
      n₀ ≤ Fintype.card V →
      δ * (Fintype.card V : ℝ) ^ Fintype.card W₂ ≤ (G.copyCount H₂ : ℝ) →
      (δ ^ ((max 1 (Fintype.card W₁)) ^ Fintype.card W₂) /
          (2 * ((Fintype.card W₁).factorial : ℝ))) *
        (Fintype.card V : ℝ) ^ Fintype.card W₁ ≤ (G.copyCount H₁ : ℝ) :=
  ⟨⌈2 * (Fintype.card W₁ : ℝ) ^ 2 / δ ^ ((max 1 (Fintype.card W₁)) ^ Fintype.card W₂)⌉₊,
    fun G hV hG ↦ copyCount_ge_of_hom_copyCount_ge φ G hδ0 hδ1 hV hG⟩

end HomSupersat

/-! ### 4. Bipartite Kővári–Sós–Turán Copy Supersaturation -/

section BipartiteSupersat

/-- Every finite bipartite graph `H` satisfies
`Nat.card (H →g G) ≥ (2 * ε) ^ (max 1 |W| ^ 2) * |V|^|W|`
whenever `#G.edgeFinset ≥ ε * |V|^2` with `0 ≤ ε ≤ 1 / 2`. -/
theorem card_hom_ge_of_isBipartite {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} (hH : H.IsBipartite) (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (hG : ε * (Fintype.card V : ℝ) ^ 2 ≤ (#G.edgeFinset : ℝ)) :
    (2 * ε) ^ ((max 1 (Fintype.card W)) ^ 2) * (Fintype.card V : ℝ) ^ Fintype.card W ≤
      (Nat.card (H →g G) : ℝ) := by
  obtain ⟨c⟩ := hH
  have hhom_K2 : (2 * ε) * (Fintype.card V : ℝ) ^ Fintype.card (Fin 2) ≤
      (Nat.card ((⊤ : SimpleGraph (Fin 2)) →g G) : ℝ) := by
    rw [Fintype.card_fin, card_top_fin_two_hom, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  simpa [Fintype.card_fin] using
    card_hom_pow_le_of_hom c G (by linarith) (by linarith) hhom_K2

/-- **Bipartite Kővári–Sós–Turán copy supersaturation**: every finite bipartite graph `H` appears
with polynomial density `(ε ^ (max 1 |W| ^ 2) / (2 * |W|!)) * |V|^|W| ≤ G.copyCount H` in every
host graph `G` with `#G.edgeFinset ≥ ε * |V|^2` (`0 < ε ≤ 1`) and sufficiently many vertices. -/
theorem copyCount_ge_of_isBipartite {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} (hH : H.IsBipartite) (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hV : ⌈2 * (Fintype.card W : ℝ) ^ 2 / ε ^ ((max 1 (Fintype.card W)) ^ 2)⌉₊ ≤
      Fintype.card V)
    (hG : ε * (Fintype.card V : ℝ) ^ 2 ≤ (#G.edgeFinset : ℝ)) :
    (ε ^ ((max 1 (Fintype.card W)) ^ 2) / (2 * ((Fintype.card W).factorial : ℝ))) *
      (Fintype.card V : ℝ) ^ Fintype.card W ≤ (G.copyCount H : ℝ) := by
  obtain ⟨c⟩ := hH
  have hK2 : ε * (Fintype.card V : ℝ) ^ Fintype.card (Fin 2) ≤
      (G.copyCount (⊤ : SimpleGraph (Fin 2)) : ℝ) := by
    simpa [Fintype.card_fin, copyCount_top_fin_two] using hG
  simpa [Fintype.card_fin] using copyCount_ge_of_hom_copyCount_ge c G hε0 hε1
    (by simpa [Fintype.card_fin] using hV) hK2

/-- Existential threshold form of `SimpleGraph.copyCount_ge_of_isBipartite`. -/
theorem exists_copyCount_ge_of_isBipartite.{u, v} {W : Type u} [Fintype W]
    {H : SimpleGraph W} (hH : H.IsBipartite) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ n₀ : ℕ, ∀ {V : Type v} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      n₀ ≤ Fintype.card V →
      ε * (Fintype.card V : ℝ) ^ 2 ≤ (#G.edgeFinset : ℝ) →
      (ε ^ ((max 1 (Fintype.card W)) ^ 2) / (2 * ((Fintype.card W).factorial : ℝ))) *
        (Fintype.card V : ℝ) ^ Fintype.card W ≤ (G.copyCount H : ℝ) :=
  ⟨⌈2 * (Fintype.card W : ℝ) ^ 2 / ε ^ ((max 1 (Fintype.card W)) ^ 2)⌉₊,
    fun G _ hV hG ↦ copyCount_ge_of_isBipartite hH G hε0 hε1 hV hG⟩

end BipartiteSupersat

/-! ### 5. Non-Vacuity Witnesses on `cycleGraph 4` -/

section Witnesses

private lemma isBipartite_cycleGraph_four : (cycleGraph 4).IsBipartite := by
  refine ⟨Coloring.mk (fun i : Fin 4 ↦ (⟨i.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) ?_⟩
  intro i j hij
  have hadj : ((cycleGraph 4).Adj i j : Bool) = true := decide_eq_true hij
  revert hadj
  fin_cases i <;> fin_cases j <;> decide

/-- Positive witness: `cycleGraph 4` is bipartite, `⊤ : SimpleGraph (Fin 4)` has edge density
`6 / 16 ≥ 1 / 4`, and `card_hom_ge_of_isBipartite` yields a positive homomorphism count lower bound
`(1 / 2) ^ 16 * 4 ^ 4 ≤ Nat.card (cycleGraph 4 →g ⊤)`. -/
theorem card_hom_cycleGraph_four_top_fin_four_ge :
    (cycleGraph 4).IsBipartite ∧
      (1 / 4 : ℝ) * (Fintype.card (Fin 4) : ℝ) ^ 2 ≤
        (#(⊤ : SimpleGraph (Fin 4)).edgeFinset : ℝ) ∧
      ((1 / 2 : ℝ) ^ 16 * 4 ^ 4 : ℝ) ≤
        (Nat.card (cycleGraph 4 →g (⊤ : SimpleGraph (Fin 4))) : ℝ) := by
  have hbip : (cycleGraph 4).IsBipartite := isBipartite_cycleGraph_four
  have hedges : (1 / 4 : ℝ) * (Fintype.card (Fin 4) : ℝ) ^ 2 ≤
      (#(⊤ : SimpleGraph (Fin 4)).edgeFinset : ℝ) := by
    have hcard : #(⊤ : SimpleGraph (Fin 4)).edgeFinset = 6 := by decide
    rw [Fintype.card_fin, hcard]
    norm_num
  refine ⟨hbip, hedges, ?_⟩
  have h := card_hom_ge_of_isBipartite hbip (⊤ : SimpleGraph (Fin 4))
    (ε := 1 / 4) (by norm_num) (by norm_num) hedges
  simp only [Fintype.card_fin] at h
  norm_num at h ⊢
  exact h

/-- Negative witness: the edgeless graph on `Fin 4` contains zero copies of `cycleGraph 4`, showing
the positive edge-density hypothesis `0 < ε` in `copyCount_ge_of_isBipartite` is essential. -/
theorem copyCount_cycleGraph_four_bot_fin_four :
    (⊥ : SimpleGraph (Fin 4)).copyCount (cycleGraph 4) = 0 := by
  rw [copyCount_eq_zero]
  rintro ⟨f⟩
  exact f.toHom.map_rel (show (cycleGraph 4).Adj 0 1 by decide)

end Witnesses

end SimpleGraph
