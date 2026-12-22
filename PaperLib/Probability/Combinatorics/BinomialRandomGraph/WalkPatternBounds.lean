module

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.WalkExpectation

import TauCeti.Combinatorics.SimpleGraph.Measurable.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable.Realize

/-!
# Walk-Pattern Enumeration and Uniform Finite-Graph Walk-Sum Bounds

This module develops walk-equality-pattern enumeration and uniform finite-graph walk-expectation
bounds for powers of the Moore--Penrose symmetric normalized adjacency matrix
`SimpleGraph.moorePenroseSymmAdj` under `SimpleGraph.inhomogeneousRandomMeasure`:

1. **Uniform Poisson inverse-moment power bound**:
   `SimpleGraph.exists_integral_inv_add_one_pow_poissonMeasure_mul_le` extends the large-rate
   inverse-moment bound for `ProbabilityTheory.poissonMeasure` to all strictly positive rates
   `0 < lam`.
2. **Canonical walk equality patterns (`SimpleGraph.walkFirstOcc`) and fiber bounds**:
   `SimpleGraph.walkFirstOcc` maps each step index to the earliest step visiting the same vertex,
   preserving vertex and edge finset cardinalities
   (`SimpleGraph.card_walkVertexFinset_eq_card_walkFirstOcc`,
   `SimpleGraph.card_walkEdgeFinset_eq_card_walkFirstOcc`) and yielding fiber-cardinality bounds
   when one or two distinct vertices are pinned
   (`SimpleGraph.card_fiber_walkFirstOcc_fix_zero_le`,
   `SimpleGraph.card_fiber_walkFirstOcc_fix_two_le`).
3. **Uniform finite-graph walk-sum bounds**: under uniform sparse edge-probability upper bounds and
   external-degree lower bounds, we prove:
   - `SimpleGraph.exists_integral_pow_moorePenroseSymmAdj_diag_le` for closed diagonal walks
     (`i = j`, `1 ≤ r`);
   - `SimpleGraph.integral_pow_moorePenroseSymmAdj_offdiag_eq_simple_of_le_one` (exact identity for
     `m ≤ 1`) and `SimpleGraph.exists_integral_pow_moorePenroseSymmAdj_offdiag_sub_simple_le` for
     non-simple off-diagonal walks (`i ≠ j`, `r = m + 1`);
   - `SimpleGraph.exists_integral_edist_pow_moorePenroseSymmAdj_subboundary_le` for sub-boundary
     geodesic integrals (`1 ≤ t < r`, `i ≠ j`).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `SimpleGraph.exists_integral_inv_add_one_pow_poissonMeasure_mul_le`.
- `SimpleGraph.walkFirstOcc`, `SimpleGraph.walkFirstOcc_def`, `SimpleGraph.walkFirstOcc_eq_iff`,
  `SimpleGraph.card_walkVertexFinset_eq_card_walkFirstOcc`,
  `SimpleGraph.card_walkEdgeFinset_eq_card_walkFirstOcc`,
  `SimpleGraph.card_fiber_walkFirstOcc_fix_zero_le`,
  `SimpleGraph.card_fiber_walkFirstOcc_fix_two_le`.
- `SimpleGraph.exists_integral_pow_moorePenroseSymmAdj_diag_le`,
  `SimpleGraph.integral_pow_moorePenroseSymmAdj_offdiag_eq_simple_of_le_one`,
  `SimpleGraph.exists_integral_pow_moorePenroseSymmAdj_offdiag_sub_simple_le`,
  `SimpleGraph.exists_integral_edist_pow_moorePenroseSymmAdj_subboundary_le`.

## Formalization notes

None.

## References

* Jonathan Rubin, Sahil Loomba, Nick S. Jones, *Limits of message passing for node
  classification: How class-bottlenecks restrict signal-to-noise ratio*, arXiv:2508.17822 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators ENNReal Finset Nat NNReal

/-! ### 1. Uniform Poisson inverse-moment power bound -/

section PoissonPowerBound

/-- Uniform inverse-moment power bound for `poissonMeasure lam` across all strictly positive
rates `0 < lam`: for each exponent `k ≥ 1`, there exists `K > 0` such that
`∫ n, ((n + 1) ^ k)⁻¹ ∂(poissonMeasure lam) ≤ K * lam⁻¹ ^ k`. -/
theorem exists_integral_inv_add_one_pow_poissonMeasure_mul_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ K > (0 : ℝ), ∀ lam : ℝ≥0, 0 < lam →
      ∫ n : ℕ, (((n : ℝ) + 1) ^ k)⁻¹ ∂(poissonMeasure lam) ≤ K * (lam : ℝ)⁻¹ ^ k := by
  obtain ⟨C, hC, Λ, hΛ, hbound⟩ :=
    ProbabilityTheory.exists_integral_inv_add_one_pow_poissonMeasure_le k hk
  refine ⟨max (1 + C / Λ) (Λ ^ k), lt_of_lt_of_le (pow_pos hΛ k) (le_max_right _ _), ?_⟩
  intro lam hlam
  have hlamR : (0 : ℝ) < (lam : ℝ) := NNReal.coe_pos.mpr hlam
  by_cases hge : Λ ≤ (lam : ℝ)
  · have h1 := hbound lam hge
    have hinv_le : (lam : ℝ)⁻¹ ≤ Λ⁻¹ := inv_anti₀ hΛ hge
    have hpow_le : C * (lam : ℝ)⁻¹ ^ (k + 1) ≤ (C / Λ) * (lam : ℝ)⁻¹ ^ k := by
      rw [pow_succ, div_eq_mul_inv]
      calc
        C * ((lam : ℝ)⁻¹ ^ k * (lam : ℝ)⁻¹)
            = (C * (lam : ℝ)⁻¹) * (lam : ℝ)⁻¹ ^ k := by ring
        _ ≤ (C * Λ⁻¹) * (lam : ℝ)⁻¹ ^ k := by gcongr
    calc
      ∫ n : ℕ, (((n : ℝ) + 1) ^ k)⁻¹ ∂(poissonMeasure lam)
          ≤ (lam : ℝ)⁻¹ ^ k + C * (lam : ℝ)⁻¹ ^ (k + 1) := h1
      _ ≤ (lam : ℝ)⁻¹ ^ k + (C / Λ) * (lam : ℝ)⁻¹ ^ k := by linarith
      _ = (1 + C / Λ) * (lam : ℝ)⁻¹ ^ k := by ring
      _ ≤ max (1 + C / Λ) (Λ ^ k) * (lam : ℝ)⁻¹ ^ k := by gcongr; exact le_max_left _ _
  · push Not at hge
    have hint_le :
        ∫ n : ℕ, (((n : ℝ) + 1) ^ k)⁻¹ ∂(poissonMeasure lam) ≤
          ∫ _ : ℕ, (1 : ℝ) ∂(poissonMeasure lam) := by
      refine integral_mono
        (ProbabilityTheory.integrable_inv_add_one_pow_poissonMeasure lam k)
        (integrable_const (1 : ℝ)) fun n ↦ ?_
      have hge1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ k :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact inv_le_one_of_one_le₀ hge1
    have hconst : ∫ _ : ℕ, (1 : ℝ) ∂(poissonMeasure lam) = 1 := by simp
    have h1_eq : (1 : ℝ) = (lam : ℝ) ^ k * (lam : ℝ)⁻¹ ^ k := by
      rw [← mul_pow, mul_inv_cancel₀ hlamR.ne', one_pow]
    calc
      ∫ n : ℕ, (((n : ℝ) + 1) ^ k)⁻¹ ∂(poissonMeasure lam)
          ≤ 1 := hint_le.trans_eq hconst
      _ = (lam : ℝ) ^ k * (lam : ℝ)⁻¹ ^ k := h1_eq
      _ ≤ Λ ^ k * (lam : ℝ)⁻¹ ^ k := by gcongr
      _ ≤ max (1 + C / Λ) (Λ ^ k) * (lam : ℝ)⁻¹ ^ k := by gcongr; exact le_max_right _ _

private lemma exists_uniform_poisson_pow_const :
    ∀ M : ℕ, ∃ K : ℝ, 1 ≤ K ∧ ∀ k : ℕ, 1 ≤ k → k ≤ M → ∀ lam : ℝ≥0, 0 < lam →
      ∫ n : ℕ, (((n : ℝ) + 1) ^ k)⁻¹ ∂(poissonMeasure lam) ≤ K * (lam : ℝ)⁻¹ ^ k
  | 0 => ⟨1, le_rfl, fun k hk1 hk0 ↦ by omega⟩
  | M + 1 => by
      obtain ⟨K₁, hK₁, h1⟩ := exists_uniform_poisson_pow_const M
      obtain ⟨K₂, _, h2⟩ := exists_integral_inv_add_one_pow_poissonMeasure_mul_le (k := M + 1)
        (Nat.succ_le_succ (Nat.zero_le M))
      refine ⟨max K₁ K₂, hK₁.trans (le_max_left _ _), fun k hk1 hkM lam hlam ↦ ?_⟩
      by_cases hEq : k = M + 1
      · subst hEq
        exact (h2 lam hlam).trans (by gcongr; exact le_max_right _ _)
      · exact (h1 k hk1 (by omega) lam hlam).trans (by gcongr; exact le_max_left _ _)

private lemma prod_sqrt_eq_sqrt_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, Real.sqrt (f i) = Real.sqrt (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ← Real.sqrt_mul (hf a (Finset.mem_insert_self a s))]

private lemma prod_sqrt_poisson_le_of_extExpectedDeg_ge {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) {r : ℕ} (hr : 1 ≤ r) (v : Fin (r + 1) → V)
    {U : Finset V} {lam₀ K : ℝ} (hlam₀ : 0 < lam₀) (hK : 1 ≤ K)
    (hPois : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * r → ∀ lam : ℝ≥0, 0 < lam →
      ∫ n : ℕ, (((n : ℝ) + 1) ^ k)⁻¹ ∂(poissonMeasure lam) ≤ K * (lam : ℝ)⁻¹ ^ k)
    (hdeg : ∀ u ∈ walkVertexFinset v, lam₀ ≤ extExpectedDeg p U u) :
    ∏ u ∈ walkVertexFinset v,
        Real.sqrt (∫ n : ℕ, (((n : ℝ) + 1) ^ walkIncidence v u)⁻¹
          ∂(poissonMeasure (extExpectedDeg p U u).toNNReal)) ≤
      (Real.sqrt K) ^ (r + 1) * lam₀⁻¹ ^ r := by
  have hterm : ∀ u ∈ walkVertexFinset v,
      Real.sqrt (∫ n : ℕ, (((n : ℝ) + 1) ^ walkIncidence v u)⁻¹
        ∂(poissonMeasure (extExpectedDeg p U u).toNNReal)) ≤
      Real.sqrt K * Real.sqrt (lam₀⁻¹ ^ walkIncidence v u) := by
    intro u hu
    have hk1 : 1 ≤ walkIncidence v u := walkIncidence_pos_of_mem hr v hu
    have hk2 : walkIncidence v u ≤ 2 * r :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hu).trans_eq (sum_walkIncidence v)
    have hμ : lam₀ ≤ extExpectedDeg p U u := hdeg u hu
    have hμpos : 0 < extExpectedDeg p U u := hlam₀.trans_le hμ
    have hlam_pos : 0 < (extExpectedDeg p U u).toNNReal := Real.toNNReal_pos.mpr hμpos
    have h1 := hPois (walkIncidence v u) hk1 hk2 (extExpectedDeg p U u).toNNReal hlam_pos
    rw [Real.coe_toNNReal _ hμpos.le] at h1
    have hinv : (extExpectedDeg p U u)⁻¹ ≤ lam₀⁻¹ := inv_anti₀ hlam₀ hμ
    have hK0 : 0 ≤ K := zero_le_one.trans hK
    rw [← Real.sqrt_mul hK0]
    exact Real.sqrt_le_sqrt (h1.trans (by gcongr))
  have hprod1 :
      ∏ u ∈ walkVertexFinset v,
          Real.sqrt (∫ n : ℕ, (((n : ℝ) + 1) ^ walkIncidence v u)⁻¹
            ∂(poissonMeasure (extExpectedDeg p U u).toNNReal)) ≤
        (∏ _u ∈ walkVertexFinset v, Real.sqrt K) *
          ∏ u ∈ walkVertexFinset v, Real.sqrt (lam₀⁻¹ ^ walkIncidence v u) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ Real.sqrt_nonneg _) hterm
  have hcard : (walkVertexFinset v).card ≤ r + 1 := by
    rw [walkVertexFinset_def]
    exact Finset.card_image_le.trans_eq (by simp)
  have hsqrtK_ge : 1 ≤ Real.sqrt K := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hK
  have hleft : ∏ _u ∈ walkVertexFinset v, Real.sqrt K ≤ (Real.sqrt K) ^ (r + 1) := by
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ hsqrtK_ge hcard
  have hright :
      ∏ u ∈ walkVertexFinset v, Real.sqrt (lam₀⁻¹ ^ walkIncidence v u) = lam₀⁻¹ ^ r := by
    rw [prod_sqrt_eq_sqrt_prod _ _ (fun _ _ ↦ by positivity),
      Finset.prod_pow_eq_pow_sum, sum_walkIncidence v, mul_comm 2 r, pow_mul,
      Real.sqrt_sq (by positivity)]
  calc
    _ ≤ (∏ _u ∈ walkVertexFinset v, Real.sqrt K) *
          ∏ u ∈ walkVertexFinset v, Real.sqrt (lam₀⁻¹ ^ walkIncidence v u) := hprod1
    _ = (∏ _u ∈ walkVertexFinset v, Real.sqrt K) * lam₀⁻¹ ^ r := by rw [hright]
    _ ≤ (Real.sqrt K) ^ (r + 1) * lam₀⁻¹ ^ r := by gcongr

end PoissonPowerBound

/-! ### 2. Canonical walk equality patterns and fiber cardinalities -/

section WalkPatterns

/-- Canonical equality pattern of a finite vertex sequence `v : Fin (N + 1) → α`, sending each
index `k` to the least index `j` with `v j = v k`. -/
def walkFirstOcc {α : Type*} [DecidableEq α] {N : ℕ}
    (v : Fin (N + 1) → α) : Fin (N + 1) → Fin (N + 1) :=
  fun k ↦ (Finset.univ.filter (fun j : Fin (N + 1) ↦ v j = v k)).min' ⟨k, by simp⟩

/-- Definitional formula for `SimpleGraph.walkFirstOcc`. -/
theorem walkFirstOcc_def {α : Type*} [DecidableEq α] {N : ℕ} (v : Fin (N + 1) → α) :
    walkFirstOcc v =
      fun k ↦ (Finset.univ.filter (fun j : Fin (N + 1) ↦ v j = v k)).min' ⟨k, by simp⟩ := by
  unfold walkFirstOcc
  rfl

private lemma apply_walkFirstOcc {α : Type*} [DecidableEq α] {N : ℕ}
    (v : Fin (N + 1) → α) (k : Fin (N + 1)) :
    v (walkFirstOcc v k) = v k := by
  have hmem := Finset.min'_mem
    (Finset.univ.filter (fun j : Fin (N + 1) ↦ v j = v k)) ⟨k, by simp⟩
  exact (Finset.mem_filter.mp hmem).2

private lemma walkFirstOcc_le_of_eq {α : Type*} [DecidableEq α] {N : ℕ}
    (v : Fin (N + 1) → α) {j k : Fin (N + 1)} (h : v j = v k) :
    walkFirstOcc v k ≤ j :=
  Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)

private lemma walkFirstOcc_zero {α : Type*} [DecidableEq α] {N : ℕ}
    (v : Fin (N + 1) → α) :
    walkFirstOcc v 0 = 0 :=
  Fin.le_zero_iff.mp (walkFirstOcc_le_of_eq v rfl)

/-- Two indices have the same canonical first-occurrence index if and only if the walk visits the
same vertex at those indices. -/
@[simp]
theorem walkFirstOcc_eq_iff {α : Type*} [DecidableEq α] {N : ℕ}
    (v : Fin (N + 1) → α) (a b : Fin (N + 1)) :
    walkFirstOcc v a = walkFirstOcc v b ↔ v a = v b := by
  constructor
  · intro h
    rw [← apply_walkFirstOcc v a, h, apply_walkFirstOcc v b]
  · intro h
    refine le_antisymm ?_ ?_
    · exact walkFirstOcc_le_of_eq v ((apply_walkFirstOcc v b).trans h.symm)
    · exact walkFirstOcc_le_of_eq v ((apply_walkFirstOcc v a).trans h)

/-- The canonical first-occurrence pattern `walkFirstOcc v` visits the same number of distinct
vertices as `v`. -/
theorem card_walkVertexFinset_eq_card_walkFirstOcc {α : Type*} [DecidableEq α] {N : ℕ}
    (v : Fin (N + 1) → α) :
    (walkVertexFinset v).card = (walkVertexFinset (walkFirstOcc v)).card := by
  have himg : (walkVertexFinset (walkFirstOcc v)).image v = walkVertexFinset v := by
    ext x
    simp only [Finset.mem_image, mem_walkVertexFinset_iff]
    constructor
    · rintro ⟨j, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, (apply_walkFirstOcc v k).symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨walkFirstOcc v k, ⟨k, rfl⟩, apply_walkFirstOcc v k⟩
  have hinj : Set.InjOn v (walkVertexFinset (walkFirstOcc v) : Set (Fin (N + 1))) := by
    intro j₁ hj₁ j₂ hj₂ hEq
    obtain ⟨k₁, rfl⟩ := (mem_walkVertexFinset_iff (walkFirstOcc v)).mp hj₁
    obtain ⟨k₂, rfl⟩ := (mem_walkVertexFinset_iff (walkFirstOcc v)).mp hj₂
    rw [apply_walkFirstOcc v k₁, apply_walkFirstOcc v k₂] at hEq
    exact (walkFirstOcc_eq_iff v k₁ k₂).mpr hEq
  rw [← himg, Finset.card_image_of_injOn hinj]

/-- The canonical first-occurrence pattern `walkFirstOcc v` traverses the same number of distinct
unordered edges as `v`. -/
theorem card_walkEdgeFinset_eq_card_walkFirstOcc {α : Type*} [DecidableEq α] {N : ℕ}
    (v : Fin (N + 1) → α) :
    (walkEdgeFinset v).card = (walkEdgeFinset (walkFirstOcc v)).card := by
  have hmap : ∀ a b : Fin (N + 1), Sym2.map v s(a, b) = s(v a, v b) := fun _ _ ↦ rfl
  have himg : (walkEdgeFinset (walkFirstOcc v)).image (Sym2.map v) = walkEdgeFinset v := by
    ext e
    simp only [Finset.mem_image, mem_walkEdgeFinset_iff]
    constructor
    · rintro ⟨e', ⟨l, rfl⟩, rfl⟩
      refine ⟨l, ?_⟩
      rw [hmap, apply_walkFirstOcc v l.castSucc, apply_walkFirstOcc v l.succ]
    · rintro ⟨l, rfl⟩
      refine ⟨s(walkFirstOcc v l.castSucc, walkFirstOcc v l.succ), ⟨l, rfl⟩, ?_⟩
      rw [hmap, apply_walkFirstOcc v l.castSucc, apply_walkFirstOcc v l.succ]
  have hinj :
      Set.InjOn (Sym2.map v) (walkEdgeFinset (walkFirstOcc v) : Set (Sym2 (Fin (N + 1)))) := by
    intro e₁ he₁ e₂ he₂ hEq
    obtain ⟨l₁, rfl⟩ := (mem_walkEdgeFinset_iff (walkFirstOcc v)).mp he₁
    obtain ⟨l₂, rfl⟩ := (mem_walkEdgeFinset_iff (walkFirstOcc v)).mp he₂
    rw [hmap, hmap, apply_walkFirstOcc v l₁.castSucc, apply_walkFirstOcc v l₁.succ,
      apply_walkFirstOcc v l₂.castSucc, apply_walkFirstOcc v l₂.succ] at hEq
    rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [(walkFirstOcc_eq_iff v _ _).mpr h1, (walkFirstOcc_eq_iff v _ _).mpr h2]
    · rw [(walkFirstOcc_eq_iff v _ _).mpr h1, (walkFirstOcc_eq_iff v _ _).mpr h2, Sym2.eq_swap]
  rw [← himg, Finset.card_image_of_injOn hinj]

/-- At most `|V| ^ (|V(pat)| - 1)` walks `v : Fin (N + 1) → V` have equality pattern `pat` and
fixed starting vertex `v 0 = i`. -/
theorem card_fiber_walkFirstOcc_fix_zero_le {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
    (pat : Fin (N + 1) → Fin (N + 1)) (i : V) :
    (Finset.univ.filter (fun v : Fin (N + 1) → V ↦ walkFirstOcc v = pat ∧ v 0 = i)).card ≤
      Fintype.card V ^ ((walkVertexFinset pat).card - 1) := by
  let S : Finset (Fin (N + 1) → V) :=
    Finset.univ.filter (fun v : Fin (N + 1) → V ↦ walkFirstOcc v = pat ∧ v 0 = i)
  change S.card ≤ Fintype.card V ^ ((walkVertexFinset pat).card - 1)
  by_cases hS : S.Nonempty
  · obtain ⟨v₀, hv₀⟩ := hS
    have hpat₀ : walkFirstOcc v₀ = pat := (Finset.mem_filter.mp hv₀).2.1
    have hpat0 : pat 0 = 0 := by rw [← hpat₀]; exact walkFirstOcc_zero v₀
    have h0mem : (0 : Fin (N + 1)) ∈ walkVertexFinset pat :=
      (mem_walkVertexFinset_iff pat).mpr ⟨0, hpat0⟩
    let R : Finset (Fin (N + 1)) := (walkVertexFinset pat).erase 0
    have hRcard : R.card = (walkVertexFinset pat).card - 1 := Finset.card_erase_of_mem h0mem
    let res : (Fin (N + 1) → V) → (R → V) := fun v x ↦ v x.val
    have hinj : Set.InjOn res (S : Set (Fin (N + 1) → V)) := by
      intro v₁ hv₁ v₂ hv₂ hEq
      obtain ⟨hpat₁, hv₁0⟩ := (Finset.mem_filter.mp hv₁).2
      obtain ⟨hpat₂, hv₂0⟩ := (Finset.mem_filter.mp hv₂).2
      funext k
      rw [← apply_walkFirstOcc v₁ k, hpat₁, ← apply_walkFirstOcc v₂ k, hpat₂]
      by_cases hk0 : pat k = 0
      · rw [hk0, hv₁0, hv₂0]
      · have hkR : pat k ∈ R :=
          Finset.mem_erase.mpr ⟨hk0, (mem_walkVertexFinset_iff pat).mpr ⟨k, rfl⟩⟩
        exact congrFun hEq ⟨pat k, hkR⟩
    calc
      S.card = (S.image res).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (R → V)).card := Finset.card_le_univ _
      _ = Fintype.card (R → V) := Finset.card_univ
      _ = Fintype.card V ^ R.card := by simp
      _ = Fintype.card V ^ ((walkVertexFinset pat).card - 1) := by rw [hRcard]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    exact Nat.zero_le _

/-- At most `|V| ^ (|V(pat)| - 2)` walks `v : Fin (N + 1) → V` have equality pattern `pat` and
two distinct pinned vertices `v 0 = i` and `v q = j` (`i ≠ j`). -/
theorem card_fiber_walkFirstOcc_fix_two_le {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
    (pat : Fin (N + 1) → Fin (N + 1)) {q : Fin (N + 1)} {i j : V} (hij : i ≠ j) :
    (Finset.univ.filter (fun v : Fin (N + 1) → V ↦
        walkFirstOcc v = pat ∧ v 0 = i ∧ v q = j)).card ≤
      Fintype.card V ^ ((walkVertexFinset pat).card - 2) := by
  let S : Finset (Fin (N + 1) → V) :=
    Finset.univ.filter (fun v : Fin (N + 1) → V ↦ walkFirstOcc v = pat ∧ v 0 = i ∧ v q = j)
  change S.card ≤ Fintype.card V ^ ((walkVertexFinset pat).card - 2)
  by_cases hS : S.Nonempty
  · obtain ⟨v₀, hv₀⟩ := hS
    obtain ⟨hpat₀, hv₀0, hv₀q⟩ := (Finset.mem_filter.mp hv₀).2
    have hpat0 : pat 0 = 0 := by rw [← hpat₀]; exact walkFirstOcc_zero v₀
    have hpatq_ne : pat q ≠ 0 := by
      intro hEq
      have h1 : walkFirstOcc v₀ q = walkFirstOcc v₀ 0 := by rw [hpat₀, hEq, hpat0]
      have h2 : v₀ q = v₀ 0 := (walkFirstOcc_eq_iff v₀ q 0).mp h1
      exact hij (hv₀0.symm.trans (h2.symm.trans hv₀q))
    have h0mem : (0 : Fin (N + 1)) ∈ walkVertexFinset pat :=
      (mem_walkVertexFinset_iff pat).mpr ⟨0, hpat0⟩
    have hqmem : pat q ∈ (walkVertexFinset pat).erase 0 :=
      Finset.mem_erase.mpr ⟨hpatq_ne, (mem_walkVertexFinset_iff pat).mpr ⟨q, rfl⟩⟩
    let R : Finset (Fin (N + 1)) := ((walkVertexFinset pat).erase 0).erase (pat q)
    have hRcard : R.card = (walkVertexFinset pat).card - 2 := by
      rw [Finset.card_erase_of_mem hqmem, Finset.card_erase_of_mem h0mem, Nat.sub_sub]
    let res : (Fin (N + 1) → V) → (R → V) := fun v x ↦ v x.val
    have hinj : Set.InjOn res (S : Set (Fin (N + 1) → V)) := by
      intro v₁ hv₁ v₂ hv₂ hEq
      obtain ⟨hpat₁, hv₁0, hv₁q⟩ := (Finset.mem_filter.mp hv₁).2
      obtain ⟨hpat₂, hv₂0, hv₂q⟩ := (Finset.mem_filter.mp hv₂).2
      funext k
      rw [← apply_walkFirstOcc v₁ k, hpat₁, ← apply_walkFirstOcc v₂ k, hpat₂]
      by_cases hk0 : pat k = 0
      · rw [hk0, hv₁0, hv₂0]
      · by_cases hkq : pat k = pat q
        · calc
            v₁ (pat k) = v₁ (pat q) := by rw [hkq]
            _ = v₁ (walkFirstOcc v₁ q) := by rw [hpat₁]
            _ = j := by rw [apply_walkFirstOcc v₁ q, hv₁q]
            _ = v₂ (walkFirstOcc v₂ q) := by rw [apply_walkFirstOcc v₂ q, hv₂q]
            _ = v₂ (pat q) := by rw [hpat₂]
            _ = v₂ (pat k) := by rw [hkq]
        · have hkR : pat k ∈ R := Finset.mem_erase.mpr ⟨hkq,
            Finset.mem_erase.mpr ⟨hk0, (mem_walkVertexFinset_iff pat).mpr ⟨k, rfl⟩⟩⟩
          exact congrFun hEq ⟨pat k, hkR⟩
    calc
      S.card = (S.image res).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (R → V)).card := Finset.card_le_univ _
      _ = Fintype.card (R → V) := Finset.card_univ
      _ = Fintype.card V ^ R.card := by simp
      _ = Fintype.card V ^ ((walkVertexFinset pat).card - 2) := by rw [hRcard]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    exact Nat.zero_le _

end WalkPatterns

/-! ### 3. Uniform finite-graph walk-sum bounds -/

section UniformWalkSumBounds

private lemma pow_mul_inv_pow_le {x : ℝ} (hx : 1 ≤ x) {a b k : ℕ} (h : a + k ≤ b) :
    x ^ a * x⁻¹ ^ b ≤ x⁻¹ ^ k := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hinv_le : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
  have hba : b = a + (b - a) := by omega
  rw [hba, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hx0.ne', one_pow, one_mul]
  exact pow_le_pow_of_le_one (by positivity) hinv_le (by omega)

private lemma sum_fiber_walk_bound {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    {C c d n K_p : ℝ} {a e r L : ℕ}
    (hC : 0 < C) (hc : 0 < c) (hd0 : 0 < d) (hn0 : 0 < n) (hK : 1 ≤ K_p)
    (heL : e ≤ L) (hcard : (s.card : ℝ) ≤ n ^ a)
    (hterm : ∀ x ∈ s, f x ≤ (C * d / n) ^ e * ((Real.sqrt K_p) ^ (r + 1) * (c * d)⁻¹ ^ r)) :
    ∑ x ∈ s, f x ≤
      ((max C 1) ^ L * c⁻¹ ^ r * (Real.sqrt K_p) ^ (r + 1)) *
        ((n ^ a * n⁻¹ ^ e) * (d ^ e * d⁻¹ ^ r)) := by
  have hK0 : 0 < K_p := zero_lt_one.trans_le hK
  have h1 : ∑ x ∈ s, f x ≤
      (s.card : ℝ) * ((C * d / n) ^ e * ((Real.sqrt K_p) ^ (r + 1) * (c * d)⁻¹ ^ r)) := by
    calc
      ∑ x ∈ s, f x ≤ ∑ _x ∈ s, ((C * d / n) ^ e *
          ((Real.sqrt K_p) ^ (r + 1) * (c * d)⁻¹ ^ r)) := Finset.sum_le_sum hterm
      _ = (s.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hC_le : C ^ e ≤ (max C 1) ^ L :=
    (pow_le_pow_left₀ hC.le (le_max_left C 1) e).trans
      (pow_le_pow_right₀ (le_max_right C 1) heL)
  have hrew :
      n ^ a * ((C * d / n) ^ e * ((Real.sqrt K_p) ^ (r + 1) * (c * d)⁻¹ ^ r)) =
        (C ^ e * c⁻¹ ^ r * (Real.sqrt K_p) ^ (r + 1)) *
          ((n ^ a * n⁻¹ ^ e) * (d ^ e * d⁻¹ ^ r)) := by
    rw [div_eq_mul_inv, mul_pow, mul_pow, mul_inv, mul_pow]
    ring
  calc
    ∑ x ∈ s, f x
        ≤ (s.card : ℝ) * ((C * d / n) ^ e * ((Real.sqrt K_p) ^ (r + 1) * (c * d)⁻¹ ^ r)) := h1
    _ ≤ n ^ a * ((C * d / n) ^ e * ((Real.sqrt K_p) ^ (r + 1) * (c * d)⁻¹ ^ r)) := by gcongr
    _ = (C ^ e * c⁻¹ ^ r * (Real.sqrt K_p) ^ (r + 1)) *
          ((n ^ a * n⁻¹ ^ e) * (d ^ e * d⁻¹ ^ r)) := hrew
    _ ≤ ((max C 1) ^ L * c⁻¹ ^ r * (Real.sqrt K_p) ^ (r + 1)) *
          ((n ^ a * n⁻¹ ^ e) * (d ^ e * d⁻¹ ^ r)) := by gcongr

private lemma prod_prob_le_pow_of_expectedAdjMatrix_le {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) {M : ℝ} (hM : ∀ u v : V, expectedAdjMatrix p u v ≤ M)
    {B : Finset (Sym2 V)} (hB : B ⊆ nonDiagSym2Finset V) :
    ∏ e ∈ B, (p e : ℝ) ≤ M ^ B.card := by
  calc
    ∏ e ∈ B, (p e : ℝ) ≤ ∏ _e ∈ B, M := by
      refine Finset.prod_le_prod₀ (fun e _ ↦ (p e).property.1) fun e he ↦ ?_
      have hnd : ¬ e.IsDiag := mem_nonDiagSym2Finset_iff.mp (hB he)
      induction e using Sym2.ind with
      | _ u v =>
          have huv : u ≠ v := by simpa using hnd
          have hEq : (p s(u, v) : ℝ) = expectedAdjMatrix p u v := by
            simp [huv]
          rw [hEq]
          exact hM u v
    _ = M ^ B.card := Finset.prod_const M

private lemma pathVertices_injective_fn {V : Type*} (i j : V) (m : ℕ) :
    Function.Injective (pathVertices i j : (Fin m → V) → Fin (m + 2) → V) := by
  intro f₁ f₂ hEq
  funext k
  simpa [pathVertices_inner] using congrFun hEq k.castSucc.succ

private lemma walkEdgeFinset_subset_nonDiag {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (v : Fin (r + 1) → V) (hne : ∀ l : Fin r, v l.castSucc ≠ v l.succ) :
    walkEdgeFinset v ⊆ nonDiagSym2Finset V := by
  intro e he
  obtain ⟨l, rfl⟩ := (mem_walkEdgeFinset_iff v).mp he
  exact mem_nonDiagSym2Finset_iff.mpr (by simpa using hne l)

private lemma card_walkEdgeFinset_le {α : Type*} [DecidableEq α] {r : ℕ} (v : Fin (r + 1) → α) :
    (walkEdgeFinset v).card ≤ r := by
  rw [walkEdgeFinset_def]
  exact Finset.card_image_le.trans_eq (by simp)

private lemma card_walkVertexFinset_le {α : Type*} [DecidableEq α] {r : ℕ} (v : Fin (r + 1) → α) :
    (walkVertexFinset v).card ≤ r + 1 := by
  rw [walkVertexFinset_def]
  exact Finset.card_image_le.trans_eq (by simp)

private lemma integral_moorePenrose_prod_eq_pathEdgeEvent {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) {m : ℕ} (i j : V) (f : Fin m → V) :
    ∫ G, (∏ l : Fin (m + 1),
        G.moorePenroseSymmAdj (pathVertices i j f l.castSucc) (pathVertices i j f l.succ))
        ∂(inhomogeneousRandomMeasure V p) =
      ∫ G in pathEdgeEvent (i := i) (j := j) f,
        (Real.sqrt (((G.neighborSet i).ncard : ℝ) * (G.neighborSet j).ncard))⁻¹ *
          ∏ s : Fin m, ((G.neighborSet (f s)).ncard : ℝ)⁻¹
        ∂(inhomogeneousRandomMeasure V p) := by
  classical
  rw [← integral_indicator (Set.toFinite _).measurableSet]
  refine integral_congr_ae (Filter.Eventually.of_forall fun G ↦ ?_)
  have hdeg : ∀ u : V, (G.degree u : ℝ) = ((G.neighborSet u).ncard : ℝ) := fun u ↦ by
    rw [← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, G.coe_neighborFinset]
  by_cases hG : G ∈ pathEdgeEvent (i := i) (j := j) f
  · rw [Set.indicator_of_mem hG]
    dsimp only
    have hadj : ∀ l : Fin (m + 1),
        G.Adj (pathVertices i j f l.castSucc) (pathVertices i j f l.succ) := by
      rwa [pathEdgeEvent_def] at hG
    rw [prod_moorePenroseSymmAdj_pathVertices G f hadj]
    simp_rw [hdeg]
  · rw [Set.indicator_of_notMem hG]
    have hex : ∃ l : Fin (m + 1),
        ¬ G.Adj (pathVertices i j f l.castSucc) (pathVertices i j f l.succ) := by
      by_contra hall
      push Not at hall
      exact hG ((pathEdgeEvent_def f).symm ▸ hall)
    obtain ⟨l, hl⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [moorePenroseSymmAdj_apply, hl])

private lemma integral_pow_moorePenroseSymmAdj_sub_simple_eq {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (m : ℕ) (i j : V) :
    ∫ G, (G.moorePenroseSymmAdj ^ (m + 1)) i j ∂(inhomogeneousRandomMeasure V p) -
      ∑ f ∈ Finset.univ.filter (fun f : Fin m → V ↦ Function.Injective (pathVertices i j f)),
        ∫ G in pathEdgeEvent (i := i) (j := j) f,
          (Real.sqrt (((G.neighborSet i).ncard : ℝ) * (G.neighborSet j).ncard))⁻¹ *
            ∏ s : Fin m, ((G.neighborSet (f s)).ncard : ℝ)⁻¹
          ∂(inhomogeneousRandomMeasure V p) =
      ∑ f ∈ Finset.univ.filter (fun f : Fin m → V ↦
          ¬ Function.Injective (pathVertices i j f) ∧
            ∀ l : Fin (m + 1), pathVertices i j f l.castSucc ≠ pathVertices i j f l.succ),
        ∫ G, (∏ l : Fin (m + 1),
          G.moorePenroseSymmAdj (pathVertices i j f l.castSucc) (pathVertices i j f l.succ))
          ∂(inhomogeneousRandomMeasure V p) := by
  classical
  let μ := inhomogeneousRandomMeasure V p
  have h1 :
      ∫ G, (G.moorePenroseSymmAdj ^ (m + 1)) i j ∂μ =
        ∑ f : Fin m → V, ∫ G, (∏ l : Fin (m + 1),
          G.moorePenroseSymmAdj (pathVertices i j f l.castSucc)
            (pathVertices i j f l.succ)) ∂μ := by
    simp_rw [pow_succ_eq_sum_pathVertices]
    exact integral_finsetSum _ fun _ _ ↦ Integrable.of_finite
  rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun f : Fin m → V ↦ Function.Injective (pathVertices i j f))]
  have hsimple :
      ∑ f ∈ Finset.univ.filter (fun f : Fin m → V ↦ Function.Injective (pathVertices i j f)),
        ∫ G, (∏ l : Fin (m + 1),
          G.moorePenroseSymmAdj (pathVertices i j f l.castSucc) (pathVertices i j f l.succ)) ∂μ =
      ∑ f ∈ Finset.univ.filter (fun f : Fin m → V ↦ Function.Injective (pathVertices i j f)),
        ∫ G in pathEdgeEvent (i := i) (j := j) f,
          (Real.sqrt (((G.neighborSet i).ncard : ℝ) * (G.neighborSet j).ncard))⁻¹ *
            ∏ s : Fin m, ((G.neighborSet (f s)).ncard : ℝ)⁻¹ ∂μ :=
    Finset.sum_congr rfl fun f _ ↦ integral_moorePenrose_prod_eq_pathEdgeEvent p i j f
  rw [hsimple, add_sub_cancel_left]
  symm
  refine Finset.sum_subset ?_ fun f hf hnot ↦ ?_
  · intro f hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ f, (Finset.mem_filter.mp hf).2.1⟩
  · have hni : ¬ Function.Injective (pathVertices i j f) := (Finset.mem_filter.mp hf).2
    have hex : ∃ l : Fin (m + 1), pathVertices i j f l.castSucc = pathVertices i j f l.succ := by
      by_contra hall
      push Not at hall
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hni, hall⟩)
    obtain ⟨l, hl⟩ := hex
    have hzero : ∀ G : SimpleGraph V,
        ∏ l' : Fin (m + 1),
          G.moorePenroseSymmAdj (pathVertices i j f l'.castSucc) (pathVertices i j f l'.succ) = 0 :=
      fun G ↦ Finset.prod_eq_zero (Finset.mem_univ l) (by rw [hl, moorePenroseSymmAdj_apply_self])
    simp_rw [hzero]
    simp

private lemma walkConst_pos {C c K_p : ℝ} (hc : 0 < c) (hK : 1 ≤ K_p) (L r : ℕ) :
    0 < (max C 1) ^ L * c⁻¹ ^ r * (Real.sqrt K_p) ^ (r + 1) := by
  have hK_p_pos : 0 < K_p := zero_lt_one.trans_le hK
  have hmax_pos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  positivity

private lemma one_le_card_real {V : Type*} [Fintype V] (hV : 0 < Fintype.card V) :
    (1 : ℝ) ≤ (Fintype.card V : ℝ) := by
  exact_mod_cast Nat.succ_le_of_lt hV

private lemma integral_walk_prod_sparse_le {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) {r : ℕ} (hr : 1 ≤ r) (v : Fin (r + 1) → V)
    (hne : ∀ l : Fin r, v l.castSucc ≠ v l.succ) {C c d K_p : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hd0 : 0 < d) (hK_p : 1 ≤ K_p)
    (hPois : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * r → ∀ lam : ℝ≥0, 0 < lam →
      ∫ n : ℕ, (((n : ℝ) + 1) ^ k)⁻¹ ∂(poissonMeasure lam) ≤ K_p * (lam : ℝ)⁻¹ ^ k)
    (hA : ∀ u v : V, expectedAdjMatrix p u v ≤ C * d / (Fintype.card V : ℝ))
    (hdeg : ∀ U : Finset V, U.card ≤ r + 1 → ∀ u ∈ U, c * d ≤ extExpectedDeg p U u)
    {e_cnt : ℕ} (he_eq : (walkEdgeFinset v).card = e_cnt) :
    ∫ G, (∏ l : Fin r, G.moorePenroseSymmAdj (v l.castSucc) (v l.succ))
        ∂(inhomogeneousRandomMeasure V p) ≤
      (C * d / (Fintype.card V : ℝ)) ^ e_cnt *
        ((Real.sqrt K_p) ^ (r + 1) * (c * d)⁻¹ ^ r) := by
  have hwalk := integral_walk_prod_le p hr v hne
  have hedge : ∏ e ∈ walkEdgeFinset v, (p e : ℝ) ≤ (C * d / (Fintype.card V : ℝ)) ^ e_cnt := by
    rw [← he_eq]
    exact prod_prob_le_pow_of_expectedAdjMatrix_le p hA (walkEdgeFinset_subset_nonDiag v hne)
  have hpois := prod_sqrt_poisson_le_of_extExpectedDeg_ge p hr v
    (U := walkVertexFinset v) (lam₀ := c * d) (K := K_p) (mul_pos hc hd0) hK_p hPois
    (hdeg (walkVertexFinset v) (card_walkVertexFinset_le v))
  exact hwalk.trans (mul_le_mul hedge hpois
    (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _) (by positivity))

/-- Uniform finite-graph upper bound for closed diagonal walk expectations
`∫ G, (G.moorePenroseSymmAdj ^ r) i i ∂(inhomogeneousRandomMeasure V p)` (`1 ≤ r`). -/
theorem exists_integral_pow_moorePenroseSymmAdj_diag_le.{u}
    {r : ℕ} (hr : 1 ≤ r) {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ K > (0 : ℝ), ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (p : Sym2 V → unitInterval) {d : ℝ},
      1 ≤ d → 0 < Fintype.card V →
      (∀ u v : V, expectedAdjMatrix p u v ≤ C * d / (Fintype.card V : ℝ)) →
      (∀ U : Finset V, U.card ≤ r + 1 → ∀ u ∈ U, c * d ≤ extExpectedDeg p U u) →
      ∀ i : V,
        ∫ G, (G.moorePenroseSymmAdj ^ r) i i ∂(inhomogeneousRandomMeasure V p) ≤
          K * (d⁻¹ ^ ((r + 1) / 2) + (Fintype.card V : ℝ)⁻¹) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  obtain ⟨K_p, hK_p, hPois⟩ := exists_uniform_poisson_pow_const (2 * (m + 1))
  let A_c : ℝ := (max C 1) ^ (m + 1) * c⁻¹ ^ (m + 1) * (Real.sqrt K_p) ^ (m + 2)
  have hAc_pos : 0 < A_c := walkConst_pos hc hK_p (m + 1) (m + 1)
  let Pcard : ℝ := (Fintype.card (Fin (m + 2) → Fin (m + 2)) : ℝ)
  refine ⟨Pcard * A_c, mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hAc_pos, ?_⟩
  intro V _ _ p d hd hV hA hdeg i
  classical
  have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := one_le_card_real hV
  have hn0 : (0 : ℝ) < (Fintype.card V : ℝ) := zero_lt_one.trans_le hn1
  have hd0 : 0 < d := zero_lt_one.trans_le hd
  let Fvalid : Finset (Fin m → V) :=
    Finset.univ.filter fun f : Fin m → V ↦
      ∀ l : Fin (m + 1), pathVertices i i f l.castSucc ≠ pathVertices i i f l.succ
  have hsum_eq :
      ∫ G, (G.moorePenroseSymmAdj ^ (m + 1)) i i ∂(inhomogeneousRandomMeasure V p) =
        ∑ f ∈ Fvalid, ∫ G, (∏ l : Fin (m + 1),
          G.moorePenroseSymmAdj (pathVertices i i f l.castSucc)
            (pathVertices i i f l.succ)) ∂(inhomogeneousRandomMeasure V p) := by
    have hexp :
        ∫ G, (G.moorePenroseSymmAdj ^ (m + 1)) i i ∂(inhomogeneousRandomMeasure V p) =
          ∑ f : Fin m → V, ∫ G, (∏ l : Fin (m + 1),
            G.moorePenroseSymmAdj (pathVertices i i f l.castSucc)
              (pathVertices i i f l.succ)) ∂(inhomogeneousRandomMeasure V p) := by
      simp_rw [pow_succ_eq_sum_pathVertices]
      exact integral_finsetSum _ fun _ _ ↦ Integrable.of_finite
    rw [hexp]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun f _ hnot ↦ ?_
    have hex : ∃ l : Fin (m + 1), pathVertices i i f l.castSucc = pathVertices i i f l.succ := by
      by_contra hall
      push Not at hall
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hall⟩)
    obtain ⟨l, hl⟩ := hex
    have hzero : ∀ G : SimpleGraph V,
        ∏ l' : Fin (m + 1),
          G.moorePenroseSymmAdj (pathVertices i i f l'.castSucc)
            (pathVertices i i f l'.succ) = 0 :=
      fun G ↦ Finset.prod_eq_zero (Finset.mem_univ l) (by rw [hl, moorePenroseSymmAdj_apply_self])
    simp_rw [hzero]
    simp
  rw [hsum_eq, ← Finset.sum_fiberwise_of_maps_to
    (g := fun f : Fin m → V ↦ walkFirstOcc (pathVertices i i f))
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  let n : ℝ := (Fintype.card V : ℝ)
  have hpat_bound : ∀ pat : Fin (m + 2) → Fin (m + 2),
      ∑ f ∈ Fvalid.filter (fun f ↦ walkFirstOcc (pathVertices i i f) = pat),
        ∫ G, (∏ l : Fin (m + 1),
          G.moorePenroseSymmAdj (pathVertices i i f l.castSucc)
            (pathVertices i i f l.succ)) ∂(inhomogeneousRandomMeasure V p) ≤
      A_c * (d⁻¹ ^ ((m + 2) / 2) + n⁻¹) := by
    intro pat
    let fib := Fvalid.filter (fun f ↦ walkFirstOcc (pathVertices i i f) = pat)
    change ∑ f ∈ fib, _ ≤ _
    by_cases hfib : fib.Nonempty
    · obtain ⟨f₀, hf₀⟩ := hfib
      have hpat₀ : walkFirstOcc (pathVertices i i f₀) = pat := (Finset.mem_filter.mp hf₀).2
      let v₀ := pathVertices i i f₀
      let v_cnt := (walkVertexFinset pat).card
      let e_cnt := (walkEdgeFinset pat).card
      have hv_eq₀ : (walkVertexFinset v₀).card = v_cnt := by
        rw [card_walkVertexFinset_eq_card_walkFirstOcc, hpat₀]
      have he_eq₀ : (walkEdgeFinset v₀).card = e_cnt := by
        rw [card_walkEdgeFinset_eq_card_walkFirstOcc, hpat₀]
      have he_le : e_cnt ≤ m + 1 := he_eq₀ ▸ card_walkEdgeFinset_le v₀
      have hv_le_e : v_cnt ≤ e_cnt + 1 :=
        hv_eq₀ ▸ he_eq₀ ▸ card_walkVertexFinset_le_card_walkEdgeFinset_add_one v₀
      have hv_pos : 1 ≤ v_cnt := by
        rw [← hv_eq₀]
        exact Finset.one_le_card.mpr ⟨v₀ 0, (mem_walkVertexFinset_iff v₀).mpr ⟨0, rfl⟩⟩
      have hfib_card : fib.card ≤ Fintype.card V ^ (v_cnt - 1) := by
        have hsub : fib.image (pathVertices i i) ⊆
            Finset.univ.filter (fun v : Fin (m + 2) → V ↦ walkFirstOcc v = pat ∧ v 0 = i) := by
          intro v hv
          obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hv
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2,
            pathVertices_zero i i f⟩
        calc
          fib.card = (fib.image (pathVertices i i)).card :=
            (Finset.card_image_of_injective _ (pathVertices_injective_fn i i m)).symm
          _ ≤ (Finset.univ.filter (fun v : Fin (m + 2) → V ↦
              walkFirstOcc v = pat ∧ v 0 = i)).card := Finset.card_le_card hsub
          _ ≤ Fintype.card V ^ (v_cnt - 1) := card_fiber_walkFirstOcc_fix_zero_le pat i
      have hfibR : (fib.card : ℝ) ≤ n ^ (v_cnt - 1) := by dsimp [n]; exact_mod_cast hfib_card
      have hsum_le := sum_fiber_walk_bound (s := fib)
        (f := fun f ↦ ∫ G, (∏ l : Fin (m + 1),
          G.moorePenroseSymmAdj (pathVertices i i f l.castSucc)
            (pathVertices i i f l.succ)) ∂(inhomogeneousRandomMeasure V p))
        hC hc hd0 hn0 hK_p he_le hfibR fun f hf ↦
          integral_walk_prod_sparse_le p (Nat.succ_pos m) (pathVertices i i f)
            (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2 hC hc hd0 hK_p hPois hA hdeg
            (by rw [card_walkEdgeFinset_eq_card_walkFirstOcc, (Finset.mem_filter.mp hf).2])
      refine hsum_le.trans (mul_le_mul_of_nonneg_left ?_ hAc_pos.le)
      by_cases htree : e_cnt + 1 = v_cnt
      · have hclosed : v₀ 0 = v₀ (Fin.last (m + 1)) := by
          simp [v₀, pathVertices_zero, pathVertices_last]
        have h2e : 2 * e_cnt ≤ m + 1 := by
          rw [← he_eq₀]
          exact two_mul_card_walkEdgeFinset_le_of_closed_tree v₀ hclosed
            (by rw [he_eq₀, hv_eq₀]; exact htree)
        have hn_bd : n ^ (v_cnt - 1) * n⁻¹ ^ e_cnt ≤ 1 := by
          simpa using pow_mul_inv_pow_le hn1 (a := v_cnt - 1) (b := e_cnt) (k := 0) (by omega)
        have hd_bd : d ^ e_cnt * d⁻¹ ^ (m + 1) ≤ d⁻¹ ^ ((m + 2) / 2) :=
          pow_mul_inv_pow_le hd (a := e_cnt) (b := m + 1) (k := (m + 2) / 2) (by omega)
        calc
          (n ^ (v_cnt - 1) * n⁻¹ ^ e_cnt) * (d ^ e_cnt * d⁻¹ ^ (m + 1))
              ≤ 1 * d⁻¹ ^ ((m + 2) / 2) := mul_le_mul hn_bd hd_bd (by positivity) zero_le_one
          _ = d⁻¹ ^ ((m + 2) / 2) := one_mul _
          _ ≤ d⁻¹ ^ ((m + 2) / 2) + n⁻¹ := le_add_of_nonneg_right (by positivity)
      · have hn_bd : n ^ (v_cnt - 1) * n⁻¹ ^ e_cnt ≤ n⁻¹ := by
          simpa using pow_mul_inv_pow_le hn1 (a := v_cnt - 1) (b := e_cnt) (k := 1) (by omega)
        have hd_bd : d ^ e_cnt * d⁻¹ ^ (m + 1) ≤ 1 := by
          simpa using pow_mul_inv_pow_le hd (a := e_cnt) (b := m + 1) (k := 0) (by omega)
        calc
          (n ^ (v_cnt - 1) * n⁻¹ ^ e_cnt) * (d ^ e_cnt * d⁻¹ ^ (m + 1))
              ≤ n⁻¹ * 1 := mul_le_mul hn_bd hd_bd (by positivity) (by positivity)
          _ = n⁻¹ := mul_one _
          _ ≤ d⁻¹ ^ ((m + 2) / 2) + n⁻¹ := le_add_of_nonneg_left (by positivity)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hfib, Finset.sum_empty]
      positivity
  calc
    ∑ pat : Fin (m + 2) → Fin (m + 2),
        ∑ f ∈ Fvalid.filter (fun f ↦ walkFirstOcc (pathVertices i i f) = pat),
          ∫ G, (∏ l : Fin (m + 1),
            G.moorePenroseSymmAdj (pathVertices i i f l.castSucc)
              (pathVertices i i f l.succ)) ∂(inhomogeneousRandomMeasure V p)
        ≤ ∑ _pat : Fin (m + 2) → Fin (m + 2), A_c * (d⁻¹ ^ ((m + 2) / 2) + n⁻¹) :=
      Finset.sum_le_sum fun pat _ ↦ hpat_bound pat
    _ = Pcard * A_c * (d⁻¹ ^ ((m + 2) / 2) + n⁻¹) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp [Pcard, A_c]
      ring

/-- Exact simple-path identity for off-diagonal walk expectations of length `m + 1` with `m ≤ 1`
(i.e. lengths `1` and `2`, where every non-looping walk between distinct vertices is injective). -/
theorem integral_pow_moorePenroseSymmAdj_offdiag_eq_simple_of_le_one
    {V : Type*} [Fintype V] [DecidableEq V] (p : Sym2 V → unitInterval)
    {m : ℕ} (hm : m ≤ 1) {i j : V} (hij : i ≠ j) :
    ∫ G, (G.moorePenroseSymmAdj ^ (m + 1)) i j ∂(inhomogeneousRandomMeasure V p) =
      ∑ f ∈ Finset.univ.filter (fun f : Fin m → V ↦ Function.Injective (pathVertices i j f)),
        ∫ G in pathEdgeEvent (i := i) (j := j) f,
          (Real.sqrt (((G.neighborSet i).ncard : ℝ) * (G.neighborSet j).ncard))⁻¹ *
            ∏ s : Fin m, ((G.neighborSet (f s)).ncard : ℝ)⁻¹
          ∂(inhomogeneousRandomMeasure V p) := by
  classical
  apply sub_eq_zero.mp
  rw [integral_pow_moorePenroseSymmAdj_sub_simple_eq]
  refine Finset.sum_eq_zero fun f hf ↦ ?_
  obtain ⟨hni, hne⟩ := (Finset.mem_filter.mp hf).2
  exfalso
  apply hni
  intro a b hab
  match m with
  | 0 =>
      have hv0 : pathVertices i j f 0 = i := pathVertices_zero i j f
      have hv1 : pathVertices i j f 1 = j := pathVertices_last i j f
      fin_cases a <;> fin_cases b <;> simp_all
  | 1 =>
      have hv0 : pathVertices i j f 0 = i := pathVertices_zero i j f
      have hv1 : pathVertices i j f 1 = f 0 := pathVertices_inner i j f 0
      have hv2 : pathVertices i j f 2 = j := pathVertices_last i j f
      have h01 : i ≠ f 0 := by
        have h := hne 0
        change pathVertices i j f 0 ≠ pathVertices i j f 1 at h
        rwa [hv0, hv1] at h
      have h12 : f 0 ≠ j := by
        have h := hne 1
        change pathVertices i j f 1 ≠ pathVertices i j f 2 at h
        rwa [hv1, hv2] at h
      fin_cases a <;> fin_cases b <;> simp_all [hij.symm, h01.symm, h12.symm]
  | m + 2 => omega

/-- Uniform finite-graph upper bound for the non-simple remainder of off-diagonal walk expectations
`∫ G, (G.moorePenroseSymmAdj ^ (m + 1)) i j ∂(inhomogeneousRandomMeasure V p)` (`i ≠ j`). -/
theorem exists_integral_pow_moorePenroseSymmAdj_offdiag_sub_simple_le.{u}
    (m : ℕ) {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ K > (0 : ℝ), ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (p : Sym2 V → unitInterval) {d : ℝ},
      1 ≤ d → 0 < Fintype.card V →
      (∀ u v : V, expectedAdjMatrix p u v ≤ C * d / (Fintype.card V : ℝ)) →
      (∀ U : Finset V, U.card ≤ m + 2 → ∀ u ∈ U, c * d ≤ extExpectedDeg p U u) →
      ∀ {i j : V}, i ≠ j →
        ∫ G, (G.moorePenroseSymmAdj ^ (m + 1)) i j ∂(inhomogeneousRandomMeasure V p) -
          ∑ f ∈ Finset.univ.filter
              (fun f : Fin m → V ↦ Function.Injective (pathVertices i j f)),
            ∫ G in pathEdgeEvent (i := i) (j := j) f,
              (Real.sqrt (((G.neighborSet i).ncard : ℝ) * (G.neighborSet j).ncard))⁻¹ *
                ∏ s : Fin m, ((G.neighborSet (f s)).ncard : ℝ)⁻¹
              ∂(inhomogeneousRandomMeasure V p) ≤
          K * (Fintype.card V : ℝ)⁻¹ * (d⁻¹ + (Fintype.card V : ℝ)⁻¹) := by
  obtain ⟨K_p, hK_p, hPois⟩ := exists_uniform_poisson_pow_const (2 * (m + 1))
  let A_c : ℝ := (max C 1) ^ (m + 1) * c⁻¹ ^ (m + 1) * (Real.sqrt K_p) ^ (m + 2)
  have hAc_pos : 0 < A_c := walkConst_pos hc hK_p (m + 1) (m + 1)
  let Pcard : ℝ := (Fintype.card (Fin (m + 2) → Fin (m + 2)) : ℝ)
  refine ⟨Pcard * A_c, mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hAc_pos, ?_⟩
  intro V _ _ p d hd hV hA hdeg i j hij
  classical
  have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := one_le_card_real hV
  have hn0 : (0 : ℝ) < (Fintype.card V : ℝ) := zero_lt_one.trans_le hn1
  have hd0 : 0 < d := zero_lt_one.trans_le hd
  let n : ℝ := (Fintype.card V : ℝ)
  rw [integral_pow_moorePenroseSymmAdj_sub_simple_eq]
  let S : Finset (Fin m → V) := Finset.univ.filter fun f : Fin m → V ↦
    ¬ Function.Injective (pathVertices i j f) ∧
      ∀ l : Fin (m + 1), pathVertices i j f l.castSucc ≠ pathVertices i j f l.succ
  change ∑ f ∈ S, ∫ G, (∏ l : Fin (m + 1),
      G.moorePenroseSymmAdj (pathVertices i j f l.castSucc) (pathVertices i j f l.succ))
      ∂(inhomogeneousRandomMeasure V p) ≤
    Pcard * A_c * n⁻¹ * (d⁻¹ + n⁻¹)
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun f : Fin m → V ↦ walkFirstOcc (pathVertices i j f))
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  have hpat_bound : ∀ pat : Fin (m + 2) → Fin (m + 2),
      ∑ f ∈ S.filter (fun f ↦ walkFirstOcc (pathVertices i j f) = pat),
        ∫ G, (∏ l : Fin (m + 1),
          G.moorePenroseSymmAdj (pathVertices i j f l.castSucc)
            (pathVertices i j f l.succ)) ∂(inhomogeneousRandomMeasure V p) ≤
      A_c * n⁻¹ * (d⁻¹ + n⁻¹) := by
    intro pat
    let fib := S.filter (fun f ↦ walkFirstOcc (pathVertices i j f) = pat)
    change ∑ f ∈ fib, _ ≤ _
    by_cases hfib : fib.Nonempty
    · obtain ⟨f₀, hf₀⟩ := hfib
      have hf₀S : f₀ ∈ S := (Finset.mem_filter.mp hf₀).1
      have hpat₀ : walkFirstOcc (pathVertices i j f₀) = pat := (Finset.mem_filter.mp hf₀).2
      have hni₀ : ¬ Function.Injective (pathVertices i j f₀) := (Finset.mem_filter.mp hf₀S).2.1
      let v₀ := pathVertices i j f₀
      let v_cnt := (walkVertexFinset pat).card
      let e_cnt := (walkEdgeFinset pat).card
      have hv_eq₀ : (walkVertexFinset v₀).card = v_cnt := by
        rw [card_walkVertexFinset_eq_card_walkFirstOcc, hpat₀]
      have he_eq₀ : (walkEdgeFinset v₀).card = e_cnt := by
        rw [card_walkEdgeFinset_eq_card_walkFirstOcc, hpat₀]
      have he_le : e_cnt ≤ m + 1 := he_eq₀ ▸ card_walkEdgeFinset_le v₀
      have hv_le_e : v_cnt ≤ e_cnt + 1 :=
        hv_eq₀ ▸ he_eq₀ ▸ card_walkVertexFinset_le_card_walkEdgeFinset_add_one v₀
      have hv_lt : v_cnt ≤ m + 1 := by
        have hle : (walkVertexFinset v₀).card ≤ m + 2 := card_walkVertexFinset_le v₀
        have hne_card : (walkVertexFinset v₀).card ≠ m + 2 := by
          intro hEq
          apply hni₀
          have himg : (Finset.univ.image v₀).card = (Finset.univ : Finset (Fin (m + 2))).card := by
            rw [← walkVertexFinset_def, hEq, Finset.card_univ, Fintype.card_fin]
          have hinjOn := Finset.card_image_iff.mp himg
          intro a b hab
          exact hinjOn (Finset.mem_univ a) (Finset.mem_univ b) hab
        omega
      have hv_ge2 : 2 ≤ v_cnt := by
        rw [← hv_eq₀]
        have hsub : ({i, j} : Finset V) ⊆ walkVertexFinset v₀ := by
          intro x hx
          rcases Finset.mem_insert.mp hx with hx' | hx'
          · rw [hx']
            exact (mem_walkVertexFinset_iff v₀).mpr ⟨0, pathVertices_zero i j f₀⟩
          · rw [Finset.mem_singleton.mp hx']
            exact (mem_walkVertexFinset_iff v₀).mpr ⟨Fin.last (m + 1), pathVertices_last i j f₀⟩
        calc
          2 = ({i, j} : Finset V).card := (Finset.card_pair hij).symm
          _ ≤ (walkVertexFinset v₀).card := Finset.card_le_card hsub
      have hfib_card : fib.card ≤ Fintype.card V ^ (v_cnt - 2) := by
        have hsub : fib.image (pathVertices i j) ⊆
            Finset.univ.filter (fun v : Fin (m + 2) → V ↦
              walkFirstOcc v = pat ∧ v 0 = i ∧ v (Fin.last (m + 1)) = j) := by
          intro v hv
          obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hv
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2,
            pathVertices_zero i j f, pathVertices_last i j f⟩
        calc
          fib.card = (fib.image (pathVertices i j)).card :=
            (Finset.card_image_of_injective _ (pathVertices_injective_fn i j m)).symm
          _ ≤ (Finset.univ.filter (fun v : Fin (m + 2) → V ↦
              walkFirstOcc v = pat ∧ v 0 = i ∧ v (Fin.last (m + 1)) = j)).card :=
            Finset.card_le_card hsub
          _ ≤ Fintype.card V ^ (v_cnt - 2) :=
            card_fiber_walkFirstOcc_fix_two_le pat (q := Fin.last (m + 1)) hij
      have hfibR : (fib.card : ℝ) ≤ n ^ (v_cnt - 2) := by dsimp [n]; exact_mod_cast hfib_card
      have hsum_le := sum_fiber_walk_bound (s := fib)
        (f := fun f ↦ ∫ G, (∏ l : Fin (m + 1),
          G.moorePenroseSymmAdj (pathVertices i j f l.castSucc)
            (pathVertices i j f l.succ)) ∂(inhomogeneousRandomMeasure V p))
        hC hc hd0 hn0 hK_p he_le hfibR fun f hf ↦
          integral_walk_prod_sparse_le p (Nat.succ_pos m) (pathVertices i j f)
            (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.2 hC hc hd0 hK_p hPois hA hdeg
            (by rw [card_walkEdgeFinset_eq_card_walkFirstOcc, (Finset.mem_filter.mp hf).2])
      rw [mul_assoc]
      refine hsum_le.trans (mul_le_mul_of_nonneg_left ?_ hAc_pos.le)
      by_cases he_full : e_cnt = m + 1
      · have hn_bd : n ^ (v_cnt - 2) * n⁻¹ ^ e_cnt ≤ n⁻¹ * n⁻¹ := by
          simpa [sq] using pow_mul_inv_pow_le hn1 (a := v_cnt - 2) (b := e_cnt) (k := 2) (by omega)
        have hd_bd : d ^ e_cnt * d⁻¹ ^ (m + 1) ≤ 1 := by
          simpa using pow_mul_inv_pow_le hd (a := e_cnt) (b := m + 1) (k := 0) (by omega)
        calc
          (n ^ (v_cnt - 2) * n⁻¹ ^ e_cnt) * (d ^ e_cnt * d⁻¹ ^ (m + 1))
              ≤ (n⁻¹ * n⁻¹) * 1 := mul_le_mul hn_bd hd_bd (by positivity) (by positivity)
          _ = n⁻¹ * n⁻¹ := mul_one _
          _ ≤ n⁻¹ * (d⁻¹ + n⁻¹) := by gcongr; exact le_add_of_nonneg_left (by positivity)
      · have hn_bd : n ^ (v_cnt - 2) * n⁻¹ ^ e_cnt ≤ n⁻¹ := by
          simpa using pow_mul_inv_pow_le hn1 (a := v_cnt - 2) (b := e_cnt) (k := 1) (by omega)
        have hd_bd : d ^ e_cnt * d⁻¹ ^ (m + 1) ≤ d⁻¹ := by
          simpa using pow_mul_inv_pow_le hd (a := e_cnt) (b := m + 1) (k := 1) (by omega)
        calc
          (n ^ (v_cnt - 2) * n⁻¹ ^ e_cnt) * (d ^ e_cnt * d⁻¹ ^ (m + 1))
              ≤ n⁻¹ * d⁻¹ := mul_le_mul hn_bd hd_bd (by positivity) (by positivity)
          _ ≤ n⁻¹ * (d⁻¹ + n⁻¹) := by gcongr; exact le_add_of_nonneg_right (by positivity)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hfib, Finset.sum_empty]
      positivity
  calc
    ∑ pat : Fin (m + 2) → Fin (m + 2),
        ∑ f ∈ S.filter (fun f ↦ walkFirstOcc (pathVertices i j f) = pat),
          ∫ G, (∏ l : Fin (m + 1),
            G.moorePenroseSymmAdj (pathVertices i j f l.castSucc)
              (pathVertices i j f l.succ)) ∂(inhomogeneousRandomMeasure V p)
        ≤ ∑ _pat : Fin (m + 2) → Fin (m + 2), A_c * n⁻¹ * (d⁻¹ + n⁻¹) :=
      Finset.sum_le_sum fun pat _ ↦ hpat_bound pat
    _ = Pcard * A_c * n⁻¹ * (d⁻¹ + n⁻¹) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp [Pcard, A_c]
      ring

private def concatClosedWalk {V : Type*} {r t : ℕ}
    (v : Fin (r + 1) → V) (u : Fin (t + 1) → V) : Fin (r + t + 1) → V :=
  fun q ↦ if h : q.val ≤ r then v ⟨q.val, by omega⟩ else u ⟨r + t - q.val, by omega⟩

private lemma concatClosedWalk_zero {V : Type*} {r t : ℕ}
    (v : Fin (r + 1) → V) (u : Fin (t + 1) → V) :
    concatClosedWalk v u 0 = v 0 := by
  simp [concatClosedWalk]

private lemma concatClosedWalk_mid {V : Type*} {r t : ℕ}
    (v : Fin (r + 1) → V) (u : Fin (t + 1) → V) :
    concatClosedWalk v u ⟨r, by omega⟩ = v (Fin.last r) := by
  simp [concatClosedWalk, Fin.last]

private lemma concatClosedWalk_last {V : Type*} {r t : ℕ} (ht : 1 ≤ t)
    (v : Fin (r + 1) → V) (u : Fin (t + 1) → V) :
    concatClosedWalk v u (Fin.last (r + t)) = u 0 := by
  have hnot : ¬ r + t ≤ r := by omega
  simp [concatClosedWalk, Fin.last, hnot]

private lemma walkVertexFinset_subset_concatClosedWalk {V : Type*} [DecidableEq V] {r t : ℕ}
    (v : Fin (r + 1) → V) (u : Fin (t + 1) → V) :
    walkVertexFinset v ⊆ walkVertexFinset (concatClosedWalk v u) := by
  intro x hx
  obtain ⟨q, rfl⟩ := (mem_walkVertexFinset_iff v).mp hx
  refine (mem_walkVertexFinset_iff _).mpr ⟨⟨q.val, by omega⟩, ?_⟩
  have hle : q.val ≤ r := Nat.lt_succ_iff.mp q.isLt
  simp [concatClosedWalk, hle]

private lemma walkEdgeFinset_concatClosedWalk_eq {V : Type*} [DecidableEq V] {r t : ℕ}
    (v : Fin (r + 1) → V) (u : Fin (t + 1) → V) (hmid : v (Fin.last r) = u (Fin.last t)) :
    walkEdgeFinset (concatClosedWalk v u) = walkEdgeFinset v ∪ walkEdgeFinset u := by
  ext e
  simp only [Finset.mem_union, mem_walkEdgeFinset_iff]
  constructor
  · rintro ⟨l, rfl⟩
    by_cases hlt : l.val < r
    · left
      refine ⟨⟨l.val, hlt⟩, ?_⟩
      have h1 : l.val ≤ r := by omega
      have h2 : l.val + 1 ≤ r := by omega
      simp only [concatClosedWalk, Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte]
      rfl
    · right
      by_cases hEq : l.val = r
      · refine ⟨⟨t - 1, by omega⟩, ?_⟩
        have h1 : l.val ≤ r := by omega
        have h2 : ¬ l.val + 1 ≤ r := by omega
        have ha : (⟨l.val, by omega⟩ : Fin (r + 1)) = Fin.last r :=
          Fin.ext (by simp [Fin.last]; omega)
        have hb : (⟨r + t - (l.val + 1), by omega⟩ : Fin (t + 1)) =
            (⟨t - 1, by omega⟩ : Fin t).castSucc := Fin.ext (by simp; omega)
        have hc : (⟨t - 1, by omega⟩ : Fin t).succ = Fin.last t :=
          Fin.ext (by simp [Fin.last]; omega)
        simp only [concatClosedWalk, Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte,
          ha, hb, hmid, ← hc]
        exact Sym2.eq_swap
      · refine ⟨⟨r + t - (l.val + 1), by omega⟩, ?_⟩
        have h1 : ¬ l.val ≤ r := by omega
        have h2 : ¬ l.val + 1 ≤ r := by omega
        have ha : (⟨r + t - l.val, by omega⟩ : Fin (t + 1)) =
            (⟨r + t - (l.val + 1), by omega⟩ : Fin t).succ := Fin.ext (by simp; omega)
        have hb : (⟨r + t - (l.val + 1), by omega⟩ : Fin (t + 1)) =
            (⟨r + t - (l.val + 1), by omega⟩ : Fin t).castSucc := Fin.ext (by simp)
        simp only [concatClosedWalk, Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte, ha, hb]
        exact Sym2.eq_swap
  · rintro (⟨l, rfl⟩ | ⟨l, rfl⟩)
    · refine ⟨⟨l.val, by omega⟩, ?_⟩
      have h1 : l.val ≤ r := by omega
      have h2 : l.val + 1 ≤ r := by omega
      simp only [concatClosedWalk, Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte]
      rfl
    · let l' : Fin (r + t) := ⟨r + t - (l.val + 1), by omega⟩
      refine ⟨l', ?_⟩
      by_cases hl : l.val + 1 = t
      · have h1 : l'.val ≤ r := by dsimp [l']; omega
        have h2 : ¬ l'.val + 1 ≤ r := by dsimp [l']; omega
        have ha : (⟨l'.val, by omega⟩ : Fin (r + 1)) = Fin.last r :=
          Fin.ext (by dsimp [l', Fin.last]; omega)
        have hb : (⟨r + t - (l'.val + 1), by omega⟩ : Fin (t + 1)) = l.castSucc :=
          Fin.ext (by dsimp [l']; omega)
        have hc : l.succ = Fin.last t := Fin.ext (by simp [Fin.last]; omega)
        simp only [concatClosedWalk, Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte,
          ha, hb, hmid, ← hc]
        exact Sym2.eq_swap
      · have h1 : ¬ l'.val ≤ r := by dsimp [l']; omega
        have h2 : ¬ l'.val + 1 ≤ r := by dsimp [l']; omega
        have ha : (⟨r + t - l'.val, by omega⟩ : Fin (t + 1)) = l.succ :=
          Fin.ext (by dsimp [l']; omega)
        have hb : (⟨r + t - (l'.val + 1), by omega⟩ : Fin (t + 1)) = l.castSucc :=
          Fin.ext (by dsimp [l']; omega)
        simp only [concatClosedWalk, Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte, ha, hb]
        exact Sym2.eq_swap

private lemma concatClosedWalk_pair_injective {V : Type*} (i j : V) (m k : ℕ) :
    Function.Injective (fun fg : (Fin m → V) × (Fin k → V) ↦
      concatClosedWalk (pathVertices i j fg.1) (pathVertices i j fg.2)) := by
  rintro ⟨f₁, g₁⟩ ⟨f₂, g₂⟩ hEq
  ext s
  · have hq := congrFun hEq ⟨s.val + 1, by omega⟩
    have hle : s.val + 1 ≤ m + 1 := by omega
    simp only [concatClosedWalk, hle, ↓reduceDIte] at hq
    have hs : (⟨s.val + 1, by omega⟩ : Fin (m + 2)) = s.castSucc.succ := Fin.ext (by simp)
    simpa [hs, pathVertices_inner] using hq
  · have hq := congrFun hEq ⟨(m + 1) + (k + 1) - (s.val + 1), by omega⟩
    have hgt : ¬ (m + 1) + (k + 1) - (s.val + 1) ≤ m + 1 := by omega
    simp only [concatClosedWalk, hgt, ↓reduceDIte] at hq
    have hs : (⟨(m + 1) + (k + 1) - ((m + 1) + (k + 1) - (s.val + 1)), by omega⟩ : Fin (k + 2)) =
        s.castSucc.succ := Fin.ext (by simp; omega)
    simpa [hs, pathVertices_inner] using hq

private lemma exists_injective_pathEdgeEvent_of_edist_eq {V : Type*} (G : SimpleGraph V)
    {k : ℕ} {i j : V} (hed : G.edist i j = ((k + 1 : ℕ) : ℕ∞)) :
    ∃ g : Fin k → V, Function.Injective (pathVertices i j g) ∧
      G ∈ pathEdgeEvent (i := i) (j := j) g := by
  obtain ⟨w, hw⟩ := exists_walk_of_edist_eq_coe hed
  let g : Fin k → V := fun s ↦ w.getVert (s.val + 1)
  have hpv : ∀ q : Fin (k + 2), pathVertices i j g q = w.getVert q.val := by
    intro q
    refine Fin.cases ?_ (fun r ↦ ?_) q
    · simp [pathVertices_zero, w.getVert_zero]
    · refine Fin.lastCases ?_ (fun s ↦ ?_) r
      · simp [pathVertices_last, ← hw, w.getVert_length]
      · simp [pathVertices_inner, g]
  have hadj : ∀ l : Fin (k + 1),
      G.Adj (pathVertices i j g l.castSucc) (pathVertices i j g l.succ) := by
    intro l
    rw [hpv l.castSucc, hpv l.succ]
    exact w.adj_getVert_succ (by rw [hw]; exact l.isLt)
  exact ⟨g, pathVertices_injective_of_edist_eq G hed g hadj, (pathEdgeEvent_def g).symm ▸ hadj⟩

/-- Uniform finite-graph upper bound for sub-boundary geodesic integrals
`∫ G in {G | G.edist i j = t}, (G.moorePenroseSymmAdj ^ r) i j ∂(inhomogeneousRandomMeasure V p)`
for `1 ≤ t < r` and `i ≠ j`. -/
theorem exists_integral_edist_pow_moorePenroseSymmAdj_subboundary_le.{u}
    {r t : ℕ} (ht1 : 1 ≤ t) (htr : t < r) {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ K > (0 : ℝ), ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (p : Sym2 V → unitInterval) {d : ℝ},
      1 ≤ d → 0 < Fintype.card V →
      (∀ u v : V, expectedAdjMatrix p u v ≤ C * d / (Fintype.card V : ℝ)) →
      (∀ U : Finset V, U.card ≤ r + t + 1 → ∀ u ∈ U, c * d ≤ extExpectedDeg p U u) →
      ∀ {i j : V}, i ≠ j →
        ∫ G in {G : SimpleGraph V | G.edist i j = (t : ℕ∞)},
            (G.moorePenroseSymmAdj ^ r) i j ∂(inhomogeneousRandomMeasure V p) ≤
          K * (d ^ t / (Fintype.card V : ℝ)) *
            (d⁻¹ ^ ((r + t + 1) / 2) + (Fintype.card V : ℝ)⁻¹) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  obtain ⟨K_p, hK_p, hPois⟩ := exists_uniform_poisson_pow_const (2 * (m + 1))
  let A_c : ℝ := (max C 1) ^ ((m + 1) + (k + 1)) * c⁻¹ ^ (m + 1) * (Real.sqrt K_p) ^ (m + 2)
  have hAc_pos : 0 < A_c := walkConst_pos hc hK_p ((m + 1) + (k + 1)) (m + 1)
  let Pcard : ℝ := (Fintype.card (Fin ((m + 1) + (k + 1) + 1) → Fin ((m + 1) + (k + 1) + 1)) : ℝ)
  refine ⟨Pcard * A_c, mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hAc_pos, ?_⟩
  intro V _ _ p d hd hV hA hdeg i j hij
  classical
  let μ := inhomogeneousRandomMeasure V p
  have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := one_le_card_real hV
  have hn0 : (0 : ℝ) < (Fintype.card V : ℝ) := zero_lt_one.trans_le hn1
  have hd0 : 0 < d := zero_lt_one.trans_le hd
  let n : ℝ := (Fintype.card V : ℝ)
  let Et : Set (SimpleGraph V) := {G : SimpleGraph V | G.edist i j = ((k + 1 : ℕ) : ℕ∞)}
  let Fvalid : Finset (Fin m → V) :=
    Finset.univ.filter fun f : Fin m → V ↦
      ∀ l : Fin (m + 1), pathVertices i j f l.castSucc ≠ pathVertices i j f l.succ
  let Ginj : Finset (Fin k → V) :=
    Finset.univ.filter fun g : Fin k → V ↦ Function.Injective (pathVertices i j g)
  let wOf : (Fin m → V) × (Fin k → V) → Fin ((m + 1) + (k + 1) + 1) → V :=
    fun fg ↦ concatClosedWalk (pathVertices i j fg.1) (pathVertices i j fg.2)
  have hpoint : ∀ G : SimpleGraph V,
      Et.indicator (fun G' ↦ (G'.moorePenroseSymmAdj ^ (m + 1)) i j) G ≤
        ∑ fg ∈ Fvalid ×ˢ Ginj,
          {G' : SimpleGraph V | ∀ e ∈ walkEdgeFinset (wOf fg), e ∈ G'.edgeSet}.indicator
            (fun G' ↦ ∏ l : Fin (m + 1),
              G'.moorePenroseSymmAdj (pathVertices i j fg.1 l.castSucc)
                (pathVertices i j fg.1 l.succ)) G := by
    intro G
    have hnonneg : ∀ fg ∈ Fvalid ×ˢ Ginj,
        0 ≤ {G' : SimpleGraph V | ∀ e ∈ walkEdgeFinset (wOf fg), e ∈ G'.edgeSet}.indicator
          (fun G' ↦ ∏ l : Fin (m + 1),
            G'.moorePenroseSymmAdj (pathVertices i j fg.1 l.castSucc)
              (pathVertices i j fg.1 l.succ)) G := fun fg _ ↦
      Set.indicator_nonneg
        (fun G' _ ↦ Finset.prod_nonneg fun _ _ ↦ moorePenroseSymmAdj_nonneg _ _ _) G
    by_cases hG : G ∈ Et
    · rw [Set.indicator_of_mem hG]
      obtain ⟨g₀, hg₀_inj, hg₀_ev⟩ := exists_injective_pathEdgeEvent_of_edist_eq G hG
      have hg₀_mem : g₀ ∈ Ginj := Finset.mem_filter.mpr ⟨Finset.mem_univ g₀, hg₀_inj⟩
      have hpow_eq :
          (G.moorePenroseSymmAdj ^ (m + 1)) i j =
            ∑ f ∈ Fvalid, ∏ l : Fin (m + 1),
              G.moorePenroseSymmAdj (pathVertices i j f l.castSucc)
                (pathVertices i j f l.succ) := by
        rw [pow_succ_eq_sum_pathVertices]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun f _ hnot ↦ ?_
        have hex : ∃ l : Fin (m + 1),
            pathVertices i j f l.castSucc = pathVertices i j f l.succ := by
          by_contra hall
          push Not at hall
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hall⟩)
        obtain ⟨l, hl⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ l) (by rw [hl, moorePenroseSymmAdj_apply_self])
      rw [hpow_eq, Finset.sum_product]
      refine Finset.sum_le_sum fun f hf ↦ ?_
      have hfg_eq :
          ∏ l : Fin (m + 1),
            G.moorePenroseSymmAdj (pathVertices i j f l.castSucc) (pathVertices i j f l.succ) =
          {G' : SimpleGraph V | ∀ e ∈ walkEdgeFinset (wOf (f, g₀)), e ∈ G'.edgeSet}.indicator
            (fun G' ↦ ∏ l : Fin (m + 1),
              G'.moorePenroseSymmAdj (pathVertices i j f l.castSucc)
                (pathVertices i j f l.succ)) G := by
        have hedge_eq : walkEdgeFinset (wOf (f, g₀)) =
            walkEdgeFinset (pathVertices i j f) ∪ walkEdgeFinset (pathVertices i j g₀) :=
          walkEdgeFinset_concatClosedWalk_eq _ _
            (by rw [pathVertices_last, pathVertices_last])
        by_cases hall : ∀ e ∈ walkEdgeFinset (wOf (f, g₀)), e ∈ G.edgeSet
        · rw [Set.indicator_of_mem hall]
        · rw [Set.indicator_of_notMem hall]
          have hnotv : ¬ ∀ l : Fin (m + 1),
              G.Adj (pathVertices i j f l.castSucc) (pathVertices i j f l.succ) := by
            intro hadjf
            apply hall
            intro e he
            rw [hedge_eq] at he
            rcases Finset.mem_union.mp he with hev | heu
            · obtain ⟨l, rfl⟩ := (mem_walkEdgeFinset_iff _).mp hev
              exact (SimpleGraph.mem_edgeSet (G := G)).mpr (hadjf l)
            · obtain ⟨l, rfl⟩ := (mem_walkEdgeFinset_iff _).mp heu
              have hadjg : ∀ l : Fin (k + 1),
                  G.Adj (pathVertices i j g₀ l.castSucc) (pathVertices i j g₀ l.succ) := by
                rwa [pathEdgeEvent_def] at hg₀_ev
              exact (SimpleGraph.mem_edgeSet (G := G)).mpr (hadjg l)
          push Not at hnotv
          obtain ⟨l, hl⟩ := hnotv
          exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [moorePenroseSymmAdj_apply, hl])
      rw [hfg_eq]
      exact Finset.single_le_sum (fun g hg ↦ hnonneg (f, g) (Finset.mem_product.mpr ⟨hf, hg⟩))
        hg₀_mem
    · rw [Set.indicator_of_notMem hG]
      exact Finset.sum_nonneg hnonneg
  have hstep1 :
      ∫ G in Et, (G.moorePenroseSymmAdj ^ (m + 1)) i j ∂μ ≤
        ∑ fg ∈ Fvalid ×ˢ Ginj,
          ∫ G in {G' : SimpleGraph V | ∀ e ∈ walkEdgeFinset (wOf fg), e ∈ G'.edgeSet},
            (∏ l : Fin (m + 1),
              G.moorePenroseSymmAdj (pathVertices i j fg.1 l.castSucc)
                (pathVertices i j fg.1 l.succ)) ∂μ := by
    rw [← integral_indicator (Set.toFinite Et).measurableSet]
    have hmono := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite hpoint
    refine hmono.trans_eq ?_
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    refine Finset.sum_congr rfl fun fg _ ↦ ?_
    exact integral_indicator (Set.toFinite _).measurableSet
  refine hstep1.trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun fg : (Fin m → V) × (Fin k → V) ↦ walkFirstOcc (wOf fg))
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  have hpat_bound : ∀ pat : Fin ((m + 1) + (k + 1) + 1) → Fin ((m + 1) + (k + 1) + 1),
      ∑ fg ∈ (Fvalid ×ˢ Ginj).filter (fun fg ↦ walkFirstOcc (wOf fg) = pat),
        ∫ G in {G' : SimpleGraph V | ∀ e ∈ walkEdgeFinset (wOf fg), e ∈ G'.edgeSet},
          (∏ l : Fin (m + 1),
            G.moorePenroseSymmAdj (pathVertices i j fg.1 l.castSucc)
              (pathVertices i j fg.1 l.succ)) ∂μ ≤
      A_c * (d ^ (k + 1) / n) * (d⁻¹ ^ (((m + 1) + (k + 1) + 1) / 2) + n⁻¹) := by
    intro pat
    let fib := (Fvalid ×ˢ Ginj).filter (fun fg ↦ walkFirstOcc (wOf fg) = pat)
    change ∑ fg ∈ fib, _ ≤ _
    by_cases hfib : fib.Nonempty
    · obtain ⟨fg₀, hfg₀⟩ := hfib
      have hpat₀ : walkFirstOcc (wOf fg₀) = pat := (Finset.mem_filter.mp hfg₀).2
      let w₀ := wOf fg₀
      let u_cnt := (walkVertexFinset pat).card
      let b_cnt := (walkEdgeFinset pat).card
      have hu_eq₀ : (walkVertexFinset w₀).card = u_cnt := by
        rw [card_walkVertexFinset_eq_card_walkFirstOcc, hpat₀]
      have hb_eq₀ : (walkEdgeFinset w₀).card = b_cnt := by
        rw [card_walkEdgeFinset_eq_card_walkFirstOcc, hpat₀]
      have hb_le : b_cnt ≤ (m + 1) + (k + 1) := hb_eq₀ ▸ card_walkEdgeFinset_le w₀
      have hu_le_b : u_cnt ≤ b_cnt + 1 :=
        hu_eq₀ ▸ hb_eq₀ ▸ card_walkVertexFinset_le_card_walkEdgeFinset_add_one w₀
      have hu_ge2 : 2 ≤ u_cnt := by
        rw [← hu_eq₀]
        have hsub : ({i, j} : Finset V) ⊆ walkVertexFinset w₀ := by
          intro x hx
          rcases Finset.mem_insert.mp hx with hx' | hx'
          · rw [hx']
            exact (mem_walkVertexFinset_iff w₀).mpr
              ⟨0, by simp [w₀, wOf, concatClosedWalk_zero, pathVertices_zero]⟩
          · rw [Finset.mem_singleton.mp hx']
            exact (mem_walkVertexFinset_iff w₀).mpr
              ⟨⟨m + 1, by omega⟩, by simp [w₀, wOf, concatClosedWalk_mid, pathVertices_last]⟩
        calc
          2 = ({i, j} : Finset V).card := (Finset.card_pair hij).symm
          _ ≤ (walkVertexFinset w₀).card := Finset.card_le_card hsub
      have hfib_card : fib.card ≤ Fintype.card V ^ (u_cnt - 2) := by
        have hsub : fib.image wOf ⊆
            Finset.univ.filter (fun w : Fin ((m + 1) + (k + 1) + 1) → V ↦
              walkFirstOcc w = pat ∧ w 0 = i ∧ w ⟨m + 1, by omega⟩ = j) := by
          intro w hw
          obtain ⟨fg, hfg, rfl⟩ := Finset.mem_image.mp hw
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hfg).2,
            by simp [wOf, concatClosedWalk_zero, pathVertices_zero],
            by simp [wOf, concatClosedWalk_mid, pathVertices_last]⟩
        calc
          fib.card = (fib.image wOf).card :=
            (Finset.card_image_of_injective _ (concatClosedWalk_pair_injective i j m k)).symm
          _ ≤ (Finset.univ.filter (fun w : Fin ((m + 1) + (k + 1) + 1) → V ↦
              walkFirstOcc w = pat ∧ w 0 = i ∧ w ⟨m + 1, by omega⟩ = j)).card :=
            Finset.card_le_card hsub
          _ ≤ Fintype.card V ^ (u_cnt - 2) :=
            card_fiber_walkFirstOcc_fix_two_le pat (q := ⟨m + 1, by omega⟩) hij
      have hfibR : (fib.card : ℝ) ≤ n ^ (u_cnt - 2) := by dsimp [n]; exact_mod_cast hfib_card
      have hsum_raw := sum_fiber_walk_bound (s := fib)
        (f := fun fg ↦ ∫ G in {G' : SimpleGraph V | ∀ e ∈ walkEdgeFinset (wOf fg), e ∈ G'.edgeSet},
          (∏ l : Fin (m + 1),
            G.moorePenroseSymmAdj (pathVertices i j fg.1 l.castSucc)
              (pathVertices i j fg.1 l.succ)) ∂μ)
        hC hc hd0 hn0 hK_p hb_le hfibR fun fg hfg ↦ by
          have hfg_mem := Finset.mem_product.mp (Finset.mem_filter.mp hfg).1
          have hne_f : ∀ l : Fin (m + 1),
              pathVertices i j fg.1 l.castSucc ≠ pathVertices i j fg.1 l.succ :=
            (Finset.mem_filter.mp hfg_mem.1).2
          have hinj_g : Function.Injective (pathVertices i j fg.2) :=
            (Finset.mem_filter.mp hfg_mem.2).2
          have hne_g : ∀ l : Fin (k + 1),
              pathVertices i j fg.2 l.castSucc ≠ pathVertices i j fg.2 l.succ := fun l hEq ↦
            Fin.castSucc_lt_succ.ne (hinj_g hEq)
          have hpatfg : walkFirstOcc (wOf fg) = pat := (Finset.mem_filter.mp hfg).2
          let v := pathVertices i j fg.1
          let u := pathVertices i j fg.2
          let w := wOf fg
          let U := walkVertexFinset w
          let B := walkEdgeFinset w
          have hb_eq : B.card = b_cnt := by
            dsimp [B, w]
            rw [card_walkEdgeFinset_eq_card_walkFirstOcc, hpatfg]
          have hB_eq : B = walkEdgeFinset v ∪ walkEdgeFinset u :=
            walkEdgeFinset_concatClosedWalk_eq v u (by simp [v, u, pathVertices_last])
          have hU_sub : walkVertexFinset v ⊆ U := walkVertexFinset_subset_concatClosedWalk v u
          have hB_sub : walkEdgeFinset v ⊆ B := hB_eq ▸ Finset.subset_union_left
          have hB_nd : B ⊆ nonDiagSym2Finset V := by
            rw [hB_eq]
            exact Finset.union_subset (walkEdgeFinset_subset_nonDiag v hne_f)
              (walkEdgeFinset_subset_nonDiag u hne_g)
          have hB_in : ∀ e ∈ B, ∀ x ∈ e, x ∈ U := by
            intro e he x hx
            obtain ⟨l, rfl⟩ := (mem_walkEdgeFinset_iff w).mp he
            rcases Sym2.mem_iff.mp hx with rfl | rfl
            · exact (mem_walkVertexFinset_iff w).mpr ⟨l.castSucc, rfl⟩
            · exact (mem_walkVertexFinset_iff w).mpr ⟨l.succ, rfl⟩
          have hwalk := integral_walk_prod_on_edgeEvent_le p (Nat.succ_pos m) v
            hU_sub hB_sub hB_nd hB_in
          have hedge : ∏ e ∈ B, (p e : ℝ) ≤ (C * d / n) ^ b_cnt := by
            rw [← hb_eq]
            exact prod_prob_le_pow_of_expectedAdjMatrix_le p hA hB_nd
          have hpois := prod_sqrt_poisson_le_of_extExpectedDeg_ge p (Nat.succ_pos m) v
            (U := U) (lam₀ := c * d) (K := K_p) (mul_pos hc hd0) hK_p hPois
            (fun x hx ↦ hdeg U (card_walkVertexFinset_le w) x (hU_sub hx))
          exact hwalk.trans (mul_le_mul hedge hpois
            (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _) (by positivity))
      have hd_split :
          d ^ b_cnt * d⁻¹ ^ (m + 1) = d ^ (k + 1) * (d ^ b_cnt * d⁻¹ ^ ((m + 1) + (k + 1))) := by
        calc
          d ^ b_cnt * d⁻¹ ^ (m + 1)
              = d ^ b_cnt * ((d ^ (k + 1) * d⁻¹ ^ (k + 1)) * d⁻¹ ^ (m + 1)) := by
                rw [← mul_pow, mul_inv_cancel₀ hd0.ne', one_pow, one_mul]
          _ = d ^ (k + 1) * (d ^ b_cnt * d⁻¹ ^ ((m + 1) + (k + 1))) := by
                rw [pow_add d⁻¹ (m + 1) (k + 1)]
                ring
      have hsum_le :
          ∑ fg ∈ fib,
            ∫ G in {G' : SimpleGraph V | ∀ e ∈ walkEdgeFinset (wOf fg), e ∈ G'.edgeSet},
              (∏ l : Fin (m + 1),
                G.moorePenroseSymmAdj (pathVertices i j fg.1 l.castSucc)
                  (pathVertices i j fg.1 l.succ)) ∂μ ≤
          A_c * d ^ (k + 1) *
            ((n ^ (u_cnt - 2) * n⁻¹ ^ b_cnt) * (d ^ b_cnt * d⁻¹ ^ ((m + 1) + (k + 1)))) := by
        refine hsum_raw.trans_eq ?_
        rw [hd_split]
        dsimp [A_c]
        ring
      have hrhs_eq :
          A_c * (d ^ (k + 1) / n) * (d⁻¹ ^ (((m + 1) + (k + 1) + 1) / 2) + n⁻¹) =
            A_c * d ^ (k + 1) * (n⁻¹ * (d⁻¹ ^ (((m + 1) + (k + 1) + 1) / 2) + n⁻¹)) := by
        rw [div_eq_mul_inv]
        ring
      rw [hrhs_eq]
      refine hsum_le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      by_cases htree : b_cnt + 1 = u_cnt
      · have hclosed : w₀ 0 = w₀ (Fin.last ((m + 1) + (k + 1))) := by
          simp [w₀, wOf, concatClosedWalk_zero, concatClosedWalk_last (Nat.succ_pos k),
            pathVertices_zero]
        have h2b : 2 * b_cnt ≤ (m + 1) + (k + 1) := by
          rw [← hb_eq₀]
          exact two_mul_card_walkEdgeFinset_le_of_closed_tree w₀ hclosed
            (by rw [hb_eq₀, hu_eq₀]; exact htree)
        have hn_bd : n ^ (u_cnt - 2) * n⁻¹ ^ b_cnt ≤ n⁻¹ := by
          simpa using pow_mul_inv_pow_le hn1 (a := u_cnt - 2) (b := b_cnt) (k := 1) (by omega)
        have hd_bd : d ^ b_cnt * d⁻¹ ^ ((m + 1) + (k + 1)) ≤
            d⁻¹ ^ (((m + 1) + (k + 1) + 1) / 2) :=
          pow_mul_inv_pow_le hd (a := b_cnt) (b := (m + 1) + (k + 1))
            (k := ((m + 1) + (k + 1) + 1) / 2) (by omega)
        calc
          (n ^ (u_cnt - 2) * n⁻¹ ^ b_cnt) * (d ^ b_cnt * d⁻¹ ^ ((m + 1) + (k + 1)))
              ≤ n⁻¹ * d⁻¹ ^ (((m + 1) + (k + 1) + 1) / 2) :=
            mul_le_mul hn_bd hd_bd (by positivity) (by positivity)
          _ ≤ n⁻¹ * (d⁻¹ ^ (((m + 1) + (k + 1) + 1) / 2) + n⁻¹) := by
            gcongr; exact le_add_of_nonneg_right (by positivity)
      · have hn_bd : n ^ (u_cnt - 2) * n⁻¹ ^ b_cnt ≤ n⁻¹ * n⁻¹ := by
          simpa [sq] using pow_mul_inv_pow_le hn1 (a := u_cnt - 2) (b := b_cnt) (k := 2) (by omega)
        have hd_bd : d ^ b_cnt * d⁻¹ ^ ((m + 1) + (k + 1)) ≤ 1 := by
          simpa using
            pow_mul_inv_pow_le hd (a := b_cnt) (b := (m + 1) + (k + 1)) (k := 0) (by omega)
        calc
          (n ^ (u_cnt - 2) * n⁻¹ ^ b_cnt) * (d ^ b_cnt * d⁻¹ ^ ((m + 1) + (k + 1)))
              ≤ (n⁻¹ * n⁻¹) * 1 := mul_le_mul hn_bd hd_bd (by positivity) (by positivity)
          _ = n⁻¹ * n⁻¹ := mul_one _
          _ ≤ n⁻¹ * (d⁻¹ ^ (((m + 1) + (k + 1) + 1) / 2) + n⁻¹) := by
            gcongr; exact le_add_of_nonneg_left (by positivity)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hfib, Finset.sum_empty]
      positivity
  calc
    ∑ pat : Fin ((m + 1) + (k + 1) + 1) → Fin ((m + 1) + (k + 1) + 1),
        ∑ fg ∈ (Fvalid ×ˢ Ginj).filter (fun fg ↦ walkFirstOcc (wOf fg) = pat),
          ∫ G in {G' : SimpleGraph V | ∀ e ∈ walkEdgeFinset (wOf fg), e ∈ G'.edgeSet},
            (∏ l : Fin (m + 1),
              G.moorePenroseSymmAdj (pathVertices i j fg.1 l.castSucc)
                (pathVertices i j fg.1 l.succ)) ∂μ
        ≤ ∑ _pat : Fin ((m + 1) + (k + 1) + 1) → Fin ((m + 1) + (k + 1) + 1),
            A_c * (d ^ (k + 1) / n) * (d⁻¹ ^ (((m + 1) + (k + 1) + 1) / 2) + n⁻¹) :=
      Finset.sum_le_sum fun pat _ ↦ hpat_bound pat
    _ = Pcard * A_c * (d ^ (k + 1) / n) * (d⁻¹ ^ (((m + 1) + (k + 1) + 1) / 2) + n⁻¹) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp [Pcard, A_c]
      ring

end UniformWalkSumBounds

end SimpleGraph
