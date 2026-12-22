module

public import PaperLib.Combinatorics.SimpleGraph.PositiveDiscrepancy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

import PaperLib.Combinatorics.SimpleGraph.DiscrepancySubhalfBound
import PaperLib.Combinatorics.SimpleGraph.SparseMediumDiscrepancy

/-!
# Räty–Sudakov–Tomon Positive Discrepancy Bounds across Edge-Density Regimes

Unconditional proofs under standard Lean axioms of the asymptotic lower bounds of E. Räty,
B. Sudakov, and I. Tomon (*Trans. Amer. Math. Soc.* 379 (2026), 2111–2140, Theorem 1.2) on the
positive discrepancy `SimpleGraph.positiveDiscrepancy` of a finite simple graph in terms of its
average degree `SimpleGraph.averageDegree` across the sparse, intermediate, and sub-half
edge-density regimes, together with a unified three-regime theorem and unmarked base-case and
sharpness results.

## Main results

- **Three-regime Räty–Sudakov–Tomon theorems**:
  - `SimpleGraph.raty_sudakov_tomon_sparse_medium`: sparse ($1 \le d \le n^{2/3}$) and
    intermediate ($n^{2/3} \le d \le n^{4/5}$) regimes of Räty–Sudakov–Tomon (2026), Theorem 1.2.
  - `SimpleGraph.raty_sudakov_tomon_subhalf`: sub-half density regime
    ($n^{4/5} \le d \le (1/2 - \varepsilon)n$) of Räty–Sudakov–Tomon (2026), Theorem 1.2.
  - `SimpleGraph.raty_sudakov_tomon_discrepancy`: unified three-regime bound.
- **Base case and boundary sharpness**:
  - `SimpleGraph.pairedMatchingGraph`, `SimpleGraph.pairedMatchingGraph_def`,
    `SimpleGraph.pairedMatchingGraph_adj`, `SimpleGraph.instDecidableRelPairedMatchingGraph`,
    `SimpleGraph.isRegularOfDegree_pairedMatchingGraph`,
    `SimpleGraph.averageDegree_pairedMatchingGraph`,
    `SimpleGraph.div_two_le_positiveDiscrepancy_pairedMatchingGraph`: $1$-regular perfect matching
    attaining linear $\Omega(d^{1/2} n)$ positive discrepancy at $d = 1$.
  - `SimpleGraph.exists_counterexample_without_one_le_averageDegree`,
    `SimpleGraph.not_exists_sparse_positiveDiscrepancy_bound_without_one_le`: single-edge graphs
    refuting the sparse bound when $1 \le d$ is omitted.
  - `SimpleGraph.averageDegree_turanGraph_two_mul_two`,
    `SimpleGraph.positiveDiscrepancy_turanGraph_two_mul_two_le`,
    `SimpleGraph.not_exists_subhalf_positiveDiscrepancy_bound_at_zero_eps`: balanced complete
    bipartite Turán graphs $T_2(2m)$ showing $O(n)$ positive discrepancy at $\varepsilon = 0$.

## References

* E. Räty, B. Sudakov, and I. Tomon, *Positive discrepancy, MaxCut, and eigenvalues of graphs*,
  Trans. Amer. Math. Soc. 379 (2026), 2111–2140, Theorem 1.2.
* Leyou Xu, Bo Zhou, *Positive discrepancy of graphs far from Turán graphs*, arXiv:2610.02681
  (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace SimpleGraph

universe u

/-! ### 1. Räty–Sudakov–Tomon (2026) Regime Bounds and Unified Corollary -/

/-- **Räty–Sudakov–Tomon Positive Discrepancy Theorem, Sparse and Intermediate Regimes**
(E. Räty, B. Sudakov, and I. Tomon, "Positive discrepancy, MaxCut, and eigenvalues of graphs",
*Trans. Amer. Math. Soc.* **379** (2026), 2111–2140, Theorem 1.2): there exist universal constants
`c > 0` and `N₀ ≥ 2` such that every finite simple graph `G` on `n = Fintype.card V ≥ N₀` vertices
with average degree `d = G.averageDegree` satisfies `c * d ^ (1/2) * n ≤ G.positiveDiscrepancy`
when `1 ≤ d ≤ n ^ (2/3)` and `c * n ^ 2 / d ≤ G.positiveDiscrepancy` when
`n ^ (2/3) ≤ d ≤ n ^ (4/5)`. -/
theorem raty_sudakov_tomon_sparse_medium :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        N₀ ≤ Fintype.card V →
        ((1 ≤ G.averageDegree ∧
            G.averageDegree ≤ (Fintype.card V : ℝ) ^ (2 / 3 : ℝ) →
            c * G.averageDegree ^ (1 / 2 : ℝ) * (Fintype.card V : ℝ) ≤
              G.positiveDiscrepancy) ∧
         ((Fintype.card V : ℝ) ^ (2 / 3 : ℝ) ≤ G.averageDegree ∧
            G.averageDegree ≤ (Fintype.card V : ℝ) ^ (4 / 5 : ℝ) →
            c * (Fintype.card V : ℝ) ^ 2 / G.averageDegree ≤
              G.positiveDiscrepancy)) := by
  obtain ⟨c₁, hc₁, N₁, hN₁, hsp⟩ :=
    PaperLib.SimpleGraph.positiveDiscrepancy_sparse_branch_bound.{u}
  obtain ⟨c₂, hc₂, N₂, hN₂, hmed⟩ :=
    PaperLib.SimpleGraph.positiveDiscrepancy_medium_branch_bound.{u}
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, max N₁ N₂, le_trans hN₁ (le_max_left _ _),
    fun V _ G _ hV ↦ ⟨fun ⟨h1, h2⟩ ↦ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (min_le_left _ _) (Real.rpow_nonneg G.averageDegree_nonneg _)) (Nat.cast_nonneg _)).trans
      (hsp V G (le_trans (le_max_left _ _) hV) h1 h2), fun ⟨h1, h2⟩ ↦ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)) (lt_of_lt_of_le
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _) h1).le).trans
      (hmed V G (le_trans (le_max_right _ _) hV) h1 h2)⟩⟩

/-- **Räty–Sudakov–Tomon Positive Discrepancy Theorem, Sub-Half Density Regime**
(E. Räty, B. Sudakov, and I. Tomon, "Positive discrepancy, MaxCut, and eigenvalues of graphs",
*Trans. Amer. Math. Soc.* **379** (2026), 2111–2140, Theorem 1.2): for every `ε ∈ (0, 1/2)`, there
exist `c₁ > 0` and `N₁ ≥ 2` such that every finite simple graph `G` on `n = Fintype.card V ≥ N₁`
vertices with average degree `d = G.averageDegree` satisfying `n ^ (4/5) ≤ d ≤ (1/2 - ε) * n`
satisfies `c₁ * (d ^ (1/4) * n) / log n ≤ G.positiveDiscrepancy`. -/
theorem raty_sudakov_tomon_subhalf {ε : ℝ} (hε0 : 0 < ε) (_hε1 : ε < 1 / 2) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ N₁ : ℕ, 2 ≤ N₁ ∧
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        N₁ ≤ Fintype.card V →
        (Fintype.card V : ℝ) ^ (4 / 5 : ℝ) ≤ G.averageDegree →
        G.averageDegree ≤ (1 / 2 - ε) * (Fintype.card V : ℝ) →
        c₁ * (G.averageDegree ^ (1 / 4 : ℝ) * (Fintype.card V : ℝ)) /
          Real.log (Fintype.card V : ℝ) ≤ G.positiveDiscrepancy :=
  PaperLib.SimpleGraph.positiveDiscrepancy_subhalf_bound.{u} hε0

/-- **Unified Three-Regime Räty–Sudakov–Tomon Positive Discrepancy Bound**, combining
`SimpleGraph.raty_sudakov_tomon_sparse_medium` and `SimpleGraph.raty_sudakov_tomon_subhalf` at a
common vertex-count threshold `N = max N₀ N₁ ≥ 2`. -/
theorem raty_sudakov_tomon_discrepancy :
    ∃ c : ℝ, 0 < c ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ N : ℕ, 2 ≤ N ∧
          ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
            N ≤ Fintype.card V →
            ((1 ≤ G.averageDegree ∧
                G.averageDegree ≤ (Fintype.card V : ℝ) ^ (2 / 3 : ℝ) →
                c * G.averageDegree ^ (1 / 2 : ℝ) * (Fintype.card V : ℝ) ≤
                  G.positiveDiscrepancy) ∧
             ((Fintype.card V : ℝ) ^ (2 / 3 : ℝ) ≤ G.averageDegree ∧
                G.averageDegree ≤ (Fintype.card V : ℝ) ^ (4 / 5 : ℝ) →
                c * (Fintype.card V : ℝ) ^ 2 / G.averageDegree ≤
                  G.positiveDiscrepancy) ∧
             ((Fintype.card V : ℝ) ^ (4 / 5 : ℝ) ≤ G.averageDegree ∧
                G.averageDegree ≤ (1 / 2 - ε) * (Fintype.card V : ℝ) →
                c₁ * (G.averageDegree ^ (1 / 4 : ℝ) * (Fintype.card V : ℝ)) /
                  Real.log (Fintype.card V : ℝ) ≤ G.positiveDiscrepancy)) := by
  obtain ⟨c, hc, N₀, hN₀, hsm⟩ := raty_sudakov_tomon_sparse_medium.{u}
  refine ⟨c, hc, fun ε hε0 hε1 ↦ ?_⟩
  obtain ⟨c₁, hc₁, N₁, hN₁, hsub⟩ := raty_sudakov_tomon_subhalf.{u} hε0 hε1
  refine ⟨c₁, hc₁, max N₀ N₁, hN₀.trans (le_max_left N₀ N₁), fun V _ G _ hN ↦ ?_⟩
  have h0 : N₀ ≤ Fintype.card V := (le_max_left N₀ N₁).trans hN
  have h1 : N₁ ≤ Fintype.card V := (le_max_right N₀ N₁).trans hN
  exact ⟨(hsm V G h0).1, (hsm V G h0).2, fun ⟨hlo, hhi⟩ ↦ hsub V G h1 hlo hhi⟩

/-! ### 2. Private Arithmetic Helper -/

private lemma two_mul_choose_two_real (n : ℕ) :
    (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  cases n with
  | zero => simp
  | succ k =>
    have hnat : 2 * (k + 1).choose 2 = (k + 1) * k := by
      rw [Nat.choose_two_right]
      simpa using Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 1)).two_dvd
    have hcast : ((2 * (k + 1).choose 2 : ℕ) : ℝ) = ((k + 1) * k : ℕ) := by exact_mod_cast hnat
    push_cast at hcast ⊢
    linarith

/-! ### 3. Unmarked Base Case: Perfect Matchings at Average Degree `1` -/

/-- The `1`-regular perfect-matching graph on `Fin (2 * k)` pairing `{2i, 2i + 1}` for each
`0 ≤ i < k`. -/
def pairedMatchingGraph (k : ℕ) : SimpleGraph (Fin (2 * k)) where
  Adj u v := u.val / 2 = v.val / 2 ∧ u ≠ v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

/-- Definitional expansion of `SimpleGraph.pairedMatchingGraph`. -/
theorem pairedMatchingGraph_def (k : ℕ) :
    pairedMatchingGraph k =
      { Adj := fun u v ↦ u.val / 2 = v.val / 2 ∧ u ≠ v
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.2 rfl⟩ } := by
  rfl

/-- Adjacency characterization of `SimpleGraph.pairedMatchingGraph`. -/
@[simp]
theorem pairedMatchingGraph_adj {k : ℕ} {u v : Fin (2 * k)} :
    (pairedMatchingGraph k).Adj u v ↔ u.val / 2 = v.val / 2 ∧ u ≠ v := by
  rfl

/-- Decidable adjacency instance for `SimpleGraph.pairedMatchingGraph`. -/
instance instDecidableRelPairedMatchingGraph (k : ℕ) :
    DecidableRel (pairedMatchingGraph k).Adj :=
  fun u v ↦ decidable_of_iff (u.val / 2 = v.val / 2 ∧ u ≠ v) pairedMatchingGraph_adj.symm

private def pairedPartner {k : ℕ} (u : Fin (2 * k)) : Fin (2 * k) :=
  if h : u.val % 2 = 0 then ⟨u.val + 1, by omega⟩ else ⟨u.val - 1, by omega⟩

private lemma pairedMatchingGraph_adj_iff_eq_partner {k : ℕ} (u v : Fin (2 * k)) :
    (pairedMatchingGraph k).Adj u v ↔ v = pairedPartner u := by
  rw [pairedMatchingGraph_adj]
  simp only [pairedPartner, Fin.ext_iff]
  split_ifs with h <;> dsimp <;> omega

/-- For every `k : ℕ`, `pairedMatchingGraph k` is `1`-regular. -/
theorem isRegularOfDegree_pairedMatchingGraph (k : ℕ) :
    (pairedMatchingGraph k).IsRegularOfDegree 1 := by
  intro u
  have hnb : (pairedMatchingGraph k).neighborFinset u = {pairedPartner u} := by
    ext v
    rw [mem_neighborFinset, pairedMatchingGraph_adj_iff_eq_partner, Finset.mem_singleton]
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_singleton]

/-- Whenever `1 ≤ k`, `pairedMatchingGraph k` has average degree `1`. -/
theorem averageDegree_pairedMatchingGraph {k : ℕ} (hk : 1 ≤ k) :
    (pairedMatchingGraph k).averageDegree = 1 := by
  have : Nonempty (Fin (2 * k)) := ⟨⟨0, by omega⟩⟩
  simpa using (isRegularOfDegree_pairedMatchingGraph k).averageDegree_eq

private lemma card_edgeFinset_pairedMatchingGraph (k : ℕ) :
    #(pairedMatchingGraph k).edgeFinset = k := by
  have hsum := (pairedMatchingGraph k).sum_degrees_eq_twice_card_edges
  simp only [(isRegularOfDegree_pairedMatchingGraph k).degree_eq, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
  omega

/-- On `4 * m` vertices (`2 * (2 * m)` with `1 ≤ m`), the `1`-regular matching graph
`pairedMatchingGraph (2 * m)` has positive discrepancy at least `m / 2`, witnessing the linear
$\Omega(d^{1/2} n)$ sparse regime at `d = 1` under standard Lean axioms. -/
theorem div_two_le_positiveDiscrepancy_pairedMatchingGraph {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) / 2 ≤ (pairedMatchingGraph (2 * m)).positiveDiscrepancy := by
  let G := pairedMatchingGraph (2 * m)
  let U : Finset (Fin (2 * (2 * m))) := Finset.univ.filter fun u ↦ u.val < 2 * m
  have hU_card : #U = 2 * m := by
    trans #(Finset.univ : Finset (Fin (2 * m)))
    · refine Finset.card_bij (fun u hu ↦ ⟨u.val, (Finset.mem_filter.mp hu).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        fun i _ ↦ ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
    · simp
  have hregU : (G.induce (U : Set (Fin (2 * (2 * m))))).IsRegularOfDegree 1 := by
    intro x
    have hp_lt : (pairedPartner x.val).val < 2 * m := by
      have hx : x.val.val < 2 * m := (Finset.mem_filter.mp x.property).2
      simp only [pairedPartner]
      split_ifs with h <;> dsimp <;> omega
    have hnb : (G.induce (U : Set _)).neighborFinset x =
        {⟨pairedPartner x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_lt⟩⟩} := by
      ext y
      rw [mem_neighborFinset, Finset.mem_singleton, Subtype.ext_iff]
      exact pairedMatchingGraph_adj_iff_eq_partner x.val y.val
    rw [← card_neighborFinset_eq_degree, hnb, Finset.card_singleton]
  have hedgeU : #(G.induce (U : Set _)).edgeFinset = m := by
    have hcardU : Fintype.card (U : Set (Fin (2 * (2 * m)))) = 2 * m := by simp [hU_card]
    have hsum := (G.induce (U : Set _)).sum_degrees_eq_twice_card_edges
    simp only [hregU.degree_eq, Finset.sum_const, Finset.card_univ, hcardU,
      smul_eq_mul, mul_one] at hsum
    omega
  refine le_trans ?_ (G.setDiscrepancy_le_positiveDiscrepancy U)
  rw [setDiscrepancy_def, globalEdgeDensity_def, hedgeU, hU_card,
    card_edgeFinset_pairedMatchingGraph (2 * m), Fintype.card_fin]
  have hch4 := two_mul_choose_two_real (2 * (2 * m))
  have hch2 := two_mul_choose_two_real (2 * m)
  have hm_pos : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hden_pos : 0 < ((2 * (2 * m)).choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 ≤ 2 * (2 * m))
  have hbound : ((2 * m : ℕ) : ℝ) / ((2 * (2 * m)).choose 2 : ℝ) * ((2 * m).choose 2 : ℝ) ≤
      (m : ℝ) / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    push_cast at hch4 hch2 ⊢
    nlinarith
  linarith

/-! ### 4. Unmarked Sharpness of `1 ≤ G.averageDegree` -/

private def singleEdgeFinGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0)
  symm := ⟨fun _ _ h ↦ by omega⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;> omega⟩

private local instance instDecidableRelSingleEdgeFinGraph (n : ℕ) :
    DecidableRel (singleEdgeFinGraph n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0)))

private lemma card_edgeFinset_singleEdgeFinGraph {n : ℕ} (hn : 2 ≤ n) :
    #(singleEdgeFinGraph n).edgeFinset = 1 := by
  let e₀ : Sym2 (Fin n) := s(⟨0, by omega⟩, ⟨1, by omega⟩)
  have heq : (singleEdgeFinGraph n).edgeFinset = {e₀} := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset, Finset.mem_singleton]
      change ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0)) ↔ s(u, v) = e₀
      simp [e₀, Fin.ext_iff]
  rw [heq, Finset.card_singleton]

/-- **Sharpness witness for the hypothesis `1 ≤ G.averageDegree`**: for every `c > 0` and `N : ℕ`,
there exist `n ≥ max N 3` and a single-edge graph `G : SimpleGraph (Fin n)` satisfying
`0 < G.averageDegree ≤ n ^ (2/3)` and
`G.positiveDiscrepancy < c * G.averageDegree ^ (1/2) * n`. -/
theorem exists_counterexample_without_one_le_averageDegree {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      max N 3 ≤ n ∧ 0 < G.averageDegree ∧ G.averageDegree ≤ (n : ℝ) ^ (2 / 3 : ℝ) ∧
        G.positiveDiscrepancy < c * G.averageDegree ^ (1 / 2 : ℝ) * (n : ℝ) := by
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (1 / c)
  let k : ℕ := max (max N 2) k₀
  have hk2 : 2 ≤ k := (le_max_right N 2).trans (le_max_left _ _)
  have hkN : N ≤ k := (le_max_left N 2).trans (le_max_left _ _)
  have hck : 1 < c * (k : ℝ) := by
    have hlt : 1 / c < (k : ℝ) :=
      hk₀.trans_le (Nat.cast_le.mpr (le_max_right (max N 2) k₀))
    linarith [(div_lt_iff₀ hc).mp hlt]
  let n : ℕ := 2 * k ^ 2
  have hn_ge : max N 3 ≤ n := max_le_iff.mpr ⟨by dsimp [n]; nlinarith, by dsimp [n]; nlinarith⟩
  have hn2 : 2 ≤ n := by dsimp [n]; nlinarith
  let G : SimpleGraph (Fin n) := singleEdgeFinGraph n
  have hedge : #G.edgeFinset = 1 := card_edgeFinset_singleEdgeFinGraph hn2
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have havg : G.averageDegree = ((k : ℝ)⁻¹) ^ (2 : ℕ) := by
    rw [averageDegree_def, hedge, Nat.cast_one, Fintype.card_fin]
    have hn_cast : (n : ℝ) = 2 * (k : ℝ) ^ 2 := by exact_mod_cast rfl
    rw [hn_cast]
    field_simp
  have havg_pos : 0 < G.averageDegree := by
    rw [havg]
    positivity
  have havg_le_one : G.averageDegree ≤ 1 := by
    rw [havg]
    have hinv_le : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ k))
    nlinarith [inv_nonneg.mpr hk_pos.le]
  have hone_le_rpow : (1 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have hrpow : G.averageDegree ^ (1 / 2 : ℝ) = (k : ℝ)⁻¹ := by
    rw [havg, ← Real.rpow_natCast ((k : ℝ)⁻¹) 2,
      ← Real.rpow_mul (inv_nonneg.mpr hk_pos.le)]
    norm_num
  have hdisc_le : G.positiveDiscrepancy ≤ 1 := by
    rw [positiveDiscrepancy_eq_of_card_edgeFinset_eq_one hedge]
    linarith [G.globalEdgeDensity_nonneg]
  have hrhs : 2 < c * G.averageDegree ^ (1 / 2 : ℝ) * (n : ℝ) := by
    have hn_cast : (n : ℝ) = 2 * (k : ℝ) ^ 2 := by exact_mod_cast rfl
    rw [hrpow, hn_cast]
    have hsimp : c * (k : ℝ)⁻¹ * (2 * (k : ℝ) ^ 2) = 2 * (c * (k : ℝ)) := by
      field_simp
    linarith
  exact ⟨n, G, inferInstance, hn_ge, havg_pos, havg_le_one.trans hone_le_rpow, by linarith⟩

/-- Omitting the hypothesis `1 ≤ G.averageDegree` from the sparse regime of Räty–Sudakov–Tomon
falsifies the lower bound `c * G.averageDegree ^ (1/2) * n ≤ G.positiveDiscrepancy`. -/
theorem not_exists_sparse_positiveDiscrepancy_bound_without_one_le :
    ¬ ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
      ∀ (n : ℕ), N ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.averageDegree ≤ (n : ℝ) ^ (2 / 3 : ℝ) →
        c * G.averageDegree ^ (1 / 2 : ℝ) * (n : ℝ) ≤ G.positiveDiscrepancy := by
  rintro ⟨c, hc, N, hbound⟩
  obtain ⟨n, G, _, hn, _, hle, hlt⟩ := exists_counterexample_without_one_le_averageDegree hc N
  exact (not_le_of_gt hlt) (hbound n ((le_max_left N 3).trans hn) G hle)

/-! ### 5. Unmarked Sharpness of `0 < ε` at the Turán Bipartite Boundary `T₂(2m)` -/

private lemma card_filter_mod_two_eq (m r : ℕ) (hr : r < 2) :
    #(Finset.univ.filter fun u : Fin (2 * m) ↦ u.val % 2 = r) = m := by
  symm
  trans #(Finset.univ : Finset (Fin m))
  · simp
  · refine Finset.card_bij (fun i _ ↦ ⟨2 * i.val + r, by omega⟩)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      fun u hu ↦ ⟨⟨u.val / 2, by omega⟩, Finset.mem_univ _,
        Fin.ext (by have := (Finset.mem_filter.mp hu).2; dsimp; omega)⟩

private lemma isRegularOfDegree_turanGraph_two_mul_two (m : ℕ) :
    (turanGraph (2 * m) 2).IsRegularOfDegree m := by
  intro u
  rw [← card_neighborFinset_eq_degree]
  rcases Nat.mod_two_eq_zero_or_one u.val with hu | hu
  · have hnb : (turanGraph (2 * m) 2).neighborFinset u =
        Finset.univ.filter fun v : Fin (2 * m) ↦ v.val % 2 = 1 := by
      ext v
      simp only [mem_neighborFinset, turanGraph_adj, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [hnb, card_filter_mod_two_eq m 1 (by omega)]
  · have hnb : (turanGraph (2 * m) 2).neighborFinset u =
        Finset.univ.filter fun v : Fin (2 * m) ↦ v.val % 2 = 0 := by
      ext v
      simp only [mem_neighborFinset, turanGraph_adj, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [hnb, card_filter_mod_two_eq m 0 (by omega)]

/-- Whenever `1 ≤ m`, the balanced complete bipartite Turán graph `turanGraph (2 * m) 2` on
`2 * m` vertices has average degree `m` (`= (1/2) * (2 * m)`). -/
theorem averageDegree_turanGraph_two_mul_two {m : ℕ} (hm : 1 ≤ m) :
    (turanGraph (2 * m) 2).averageDegree = (m : ℝ) := by
  have : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
  exact (isRegularOfDegree_turanGraph_two_mul_two m).averageDegree_eq

private lemma card_edgeFinset_turanGraph_two_mul_two (m : ℕ) :
    #(turanGraph (2 * m) 2).edgeFinset = m ^ 2 := by
  have hsum := (turanGraph (2 * m) 2).sum_degrees_eq_twice_card_edges
  simp only [(isRegularOfDegree_turanGraph_two_mul_two m).degree_eq, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  nlinarith

private lemma card_edgeFinset_induce_turanGraph_two_mul_two (m : ℕ)
    (U : Finset (Fin (2 * m))) :
    #((turanGraph (2 * m) 2).induce (U : Set (Fin (2 * m)))).edgeFinset =
      #(U.filter fun u ↦ u.val % 2 = 0) * #(U.filter fun u ↦ ¬ u.val % 2 = 0) := by
  let U₀ := U.filter fun u ↦ u.val % 2 = 0
  let U₁ := U.filter fun u ↦ ¬ u.val % 2 = 0
  have hdeg : ∀ x : (U : Set (Fin (2 * m))),
      ((turanGraph (2 * m) 2).induce (U : Set (Fin (2 * m)))).degree x =
        if x.val.val % 2 = 0 then #U₁ else #U₀ := by
    intro x
    rw [← card_neighborFinset_eq_degree]
    split_ifs with hx
    · refine Finset.card_bij (fun y _ ↦ y.val)
        (fun y hy ↦ by
          have hadj := (mem_neighborFinset _ x y).mp hy
          rw [induce_adj, turanGraph_adj] at hadj
          exact Finset.mem_filter.mpr ⟨y.property, by omega⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        fun v hv ↦ ⟨⟨v, (Finset.mem_filter.mp hv).1⟩, by
          rw [mem_neighborFinset, induce_adj, turanGraph_adj]
          dsimp
          have hv1 := (Finset.mem_filter.mp hv).2
          omega, rfl⟩
    · refine Finset.card_bij (fun y _ ↦ y.val)
        (fun y hy ↦ by
          have hadj := (mem_neighborFinset _ x y).mp hy
          rw [induce_adj, turanGraph_adj] at hadj
          exact Finset.mem_filter.mpr ⟨y.property, by omega⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        fun v hv ↦ ⟨⟨v, (Finset.mem_filter.mp hv).1⟩, by
          rw [mem_neighborFinset, induce_adj, turanGraph_adj]
          dsimp
          have hv0 := (Finset.mem_filter.mp hv).2
          omega, rfl⟩
  let G_U := (turanGraph (2 * m) 2).induce (U : Set (Fin (2 * m)))
  have hsum := G_U.sum_degrees_eq_twice_card_edges
  simp only [G_U, hdeg] at hsum
  have hcoe : (∑ x : (U : Set (Fin (2 * m))), if x.val.val % 2 = 0 then #U₁ else #U₀) =
      ∑ u ∈ U, (if u.val % 2 = 0 then #U₁ else #U₀) :=
    Finset.sum_coe_sort U (fun u ↦ if u.val % 2 = 0 then #U₁ else #U₀)
  rw [hcoe] at hsum
  have hsplit := (Finset.sum_filter_add_sum_filter_not U (fun u : Fin (2 * m) ↦ u.val % 2 = 0)
    (fun u ↦ if u.val % 2 = 0 then #U₁ else #U₀)).symm
  have hs0 : (∑ u ∈ U with u.val % 2 = 0, (if u.val % 2 = 0 then #U₁ else #U₀)) = #U₀ * #U₁ := by
    rw [Finset.sum_congr rfl fun u hu ↦ ite_eq_left_iff.mpr fun h ↦
      absurd (Finset.mem_filter.mp hu).2 h, Finset.sum_const, smul_eq_mul]
  have hs1 : (∑ u ∈ U with ¬ u.val % 2 = 0, (if u.val % 2 = 0 then #U₁ else #U₀)) = #U₁ * #U₀ := by
    rw [Finset.sum_congr rfl fun u hu ↦ ite_eq_right_iff.mpr fun h ↦
      absurd h (Finset.mem_filter.mp hu).2, Finset.sum_const, smul_eq_mul]
  rw [hs0, hs1] at hsplit
  rw [hsplit] at hsum
  dsimp only [U₀, U₁] at hsum
  nlinarith

/-- Whenever `1 ≤ m`, the balanced complete bipartite Turán graph `turanGraph (2 * m) 2` has
positive discrepancy at most `m / 2` (linear in `2 * m`). -/
theorem positiveDiscrepancy_turanGraph_two_mul_two_le {m : ℕ} (hm : 1 ≤ m) :
    (turanGraph (2 * m) 2).positiveDiscrepancy ≤ (m : ℝ) / 2 := by
  refine positiveDiscrepancy_le_iff.mpr fun U ↦ ?_
  let a := #(U.filter fun u ↦ u.val % 2 = 0)
  let b := #(U.filter fun u ↦ ¬ u.val % 2 = 0)
  have hab : a + b = #U :=
    Finset.card_filter_add_card_filter_not (s := U) (p := fun u : Fin (2 * m) ↦ u.val % 2 = 0)
  have hU_le : #U ≤ 2 * m := by simpa using Finset.card_le_univ U
  have hp_ge : (1 / 2 : ℝ) ≤ (turanGraph (2 * m) 2).globalEdgeDensity := by
    rw [globalEdgeDensity_def, card_edgeFinset_turanGraph_two_mul_two, Fintype.card_fin]
    have hch := two_mul_choose_two_real (2 * m)
    have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hden_pos : 0 < ((2 * m).choose 2 : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : 2 ≤ 2 * m)
    rw [le_div_iff₀ hden_pos]
    push_cast at hch ⊢
    nlinarith
  rw [setDiscrepancy_def, card_edgeFinset_induce_turanGraph_two_mul_two, ← hab]
  have hch_ab := two_mul_choose_two_real (a + b)
  have hch_nonneg : (0 : ℝ) ≤ ((a + b).choose 2 : ℝ) := Nat.cast_nonneg _
  have hmul : (1 / 2 : ℝ) * ((a + b).choose 2 : ℝ) ≤
      (turanGraph (2 * m) 2).globalEdgeDensity * ((a + b).choose 2 : ℝ) :=
    mul_le_mul_of_nonneg_right hp_ge hch_nonneg
  have hab_le : (a : ℝ) + (b : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (hab ▸ hU_le)
  push_cast at hch_ab ⊢
  nlinarith [sq_nonneg ((a : ℝ) - (b : ℝ))]

/-- **Sharpness of `0 < ε` in the sub-half regime**: setting `ε = 0` (`G.averageDegree ≤ n / 2`)
falsifies the superlinear lower bound `c₁ * (d ^ (1/4) * n) / log n ≤ G.positiveDiscrepancy` on
balanced complete bipartite Turán graphs `turanGraph (2 * m) 2`. -/
theorem not_exists_subhalf_positiveDiscrepancy_bound_at_zero_eps :
    ¬ ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ N : ℕ,
      ∀ (n : ℕ), N ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (n : ℝ) ^ (4 / 5 : ℝ) ≤ G.averageDegree →
        G.averageDegree ≤ (1 / 2 : ℝ) * (n : ℝ) →
        c₁ * (G.averageDegree ^ (1 / 4 : ℝ) * (n : ℝ)) / Real.log (n : ℝ) ≤
          G.positiveDiscrepancy := by
  rintro ⟨c₁, hc₁, N, hbound⟩
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (3 / c₁)
  let k : ℕ := max (max N 2) k₀
  have hk2 : 2 ≤ k := (le_max_right N 2).trans (le_max_left _ _)
  have hkN : N ≤ k := (le_max_left N 2).trans (le_max_left _ _)
  have hck : 3 < c₁ * (k : ℝ) := by
    have hlt : 3 / c₁ < (k : ℝ) :=
      hk₀.trans_le (Nat.cast_le.mpr (le_max_right (max N 2) k₀))
    linarith [(div_lt_iff₀ hc₁).mp hlt]
  let m : ℕ := k ^ 8
  have hm1 : 1 ≤ m := Nat.one_le_pow 8 k (by omega)
  let n : ℕ := 2 * m
  have hn_ge : N ≤ n := by
    have hk_le_m : k ≤ m := le_self_pow₀ (by omega : 1 ≤ k) (by omega : 8 ≠ 0)
    omega
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_gt_one : (1 : ℝ) < (n : ℝ) := by
    have : 2 ≤ n := by omega
    exact_mod_cast (by omega : 1 < n)
  have hn_le_pow9 : (n : ℝ) ≤ (k : ℝ) ^ (9 : ℕ) := by
    have hnat : n ≤ k ^ 9 := by
      dsimp only [n, m]
      calc 2 * k ^ 8 ≤ k * k ^ 8 := Nat.mul_le_mul_right _ hk2
        _ = k ^ 9 := by ring
    exact_mod_cast hnat
  have havg : (turanGraph n 2).averageDegree = (m : ℝ) :=
    averageDegree_turanGraph_two_mul_two hm1
  have hlo : (n : ℝ) ^ (4 / 5 : ℝ) ≤ (turanGraph n 2).averageDegree := by
    rw [havg]
    have hm_cast : (m : ℝ) = (k : ℝ) ^ (8 : ℕ) := by exact_mod_cast rfl
    calc (n : ℝ) ^ (4 / 5 : ℝ)
        ≤ ((k : ℝ) ^ (9 : ℕ)) ^ (4 / 5 : ℝ) :=
          Real.rpow_le_rpow hn_pos.le hn_le_pow9 (by norm_num)
      _ = (k : ℝ) ^ ((9 : ℝ) * (4 / 5 : ℝ)) := by
          rw [← Real.rpow_natCast (k : ℝ) 9, ← Real.rpow_mul (by linarith)]
          norm_num
      _ ≤ (k : ℝ) ^ (8 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = (m : ℝ) := by rw [hm_cast]; norm_num
  have hhi : (turanGraph n 2).averageDegree ≤ (1 / 2 : ℝ) * (n : ℝ) := by
    rw [havg]
    have hn_cast : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast rfl
    linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt_one
  have hlog_le : Real.log (n : ℝ) ≤ 9 * (k : ℝ) := by
    calc Real.log (n : ℝ)
        ≤ Real.log ((k : ℝ) ^ (9 : ℕ)) := Real.log_le_log hn_pos hn_le_pow9
      _ = 9 * Real.log (k : ℝ) := by rw [Real.log_pow]; ring
      _ ≤ 9 * ((k : ℝ) - 1) := by
          nlinarith [Real.log_le_sub_one_of_pos (by linarith : 0 < (k : ℝ))]
      _ ≤ 9 * (k : ℝ) := by linarith
  have hrpow4 : (turanGraph n 2).averageDegree ^ (1 / 4 : ℝ) = (k : ℝ) ^ (2 : ℕ) := by
    have hm_cast : (m : ℝ) = (k : ℝ) ^ (8 : ℕ) := by exact_mod_cast rfl
    rw [havg, hm_cast, ← Real.rpow_natCast (k : ℝ) 8, ← Real.rpow_mul (by linarith)]
    norm_num
  have hdisc_le : (turanGraph n 2).positiveDiscrepancy ≤ (m : ℝ) / 2 :=
    positiveDiscrepancy_turanGraph_two_mul_two_le hm1
  have hdisc_ge := hbound n hn_ge (turanGraph n 2) hlo hhi
  have hstrict : (m : ℝ) / 2 <
      c₁ * ((turanGraph n 2).averageDegree ^ (1 / 4 : ℝ) * (n : ℝ)) / Real.log (n : ℝ) := by
    have hn_cast : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast rfl
    have hnum : c₁ * ((turanGraph n 2).averageDegree ^ (1 / 4 : ℝ) * (n : ℝ)) =
        2 * c₁ * (k : ℝ) ^ (2 : ℕ) * (m : ℝ) := by
      rw [hrpow4, hn_cast]
      ring
    rw [hnum, lt_div_iff₀ hlog_pos]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have h4ck : 9 * (k : ℝ) < 4 * c₁ * (k : ℝ) ^ (2 : ℕ) := by nlinarith
    nlinarith
  linarith

end SimpleGraph
