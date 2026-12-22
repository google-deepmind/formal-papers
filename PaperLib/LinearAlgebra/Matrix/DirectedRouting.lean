module

public import PaperLib.Combinatorics.Digraph.Metric
public import PaperLib.LinearAlgebra.Matrix.Substochastic

import Mathlib.Algebra.Order.Chebyshev

/-!
# Directed Support-Digraph Routing and Stationary Vector Entry Bounds

Coordinate extrema, smallest strictly positive matrix entries, stationary vector lower bounds
`(leastPosEntry A) ^ |ι| / |ι| ≤ φ i` for irreducible row- and column-stochastic matrices, and
all-pairs simple directed path routings with edge-congestion utilities on `A.supportDigraph`.

## Main declarations

* `Matrix.minVecEntry`, `Matrix.maxVecEntry`, `Matrix.leastPosEntry`:
  minimum/maximum entries of vectors on nonempty finite index types and minimum strictly positive
  entry of a square real matrix.
* `Matrix.existsUnique_rightStationaryVec_of_isIrreducible_colStochastic`,
  `Matrix.stationaryVec_min_ge_pow_card`, `Matrix.colStochastic_stationaryVec_min_ge_pow_card`:
  existence, uniqueness, and `(leastPosEntry A)^|ι| / |ι|` lower bounds for stationary
  probability eigenvectors of irreducible row- and column-stochastic matrices.
* `Matrix.walkEdgePairs`, `Matrix.DirectedRouting`, `Matrix.edgeUtility`, `Matrix.maxEdgeUtility`,
  `Matrix.shortestRouting`:
  all-pairs simple directed path routing on `A.supportDigraph` and its edge-congestion load.

## References

* Shahryar Zehtabi, Dong-Jun Han, Seyyedali Hosseinalipour, Christopher Brinton, *Sporadic
  Gradient Tracking over Directed Graphs: A Theoretical Perspective on Decentralized Federated
  Learning*, arXiv:2602.00791 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace Matrix

section EntryExtrema

variable {ι : Type*} [Fintype ι]

/-- Minimum coordinate of a real vector on a nonempty finite index type. -/
def minVecEntry [Nonempty ι] (v : ι → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty v

/-- Definitional unfolding of `Matrix.minVecEntry`. -/
lemma minVecEntry_def [Nonempty ι] (v : ι → ℝ) :
    minVecEntry v = Finset.univ.inf' Finset.univ_nonempty v := rfl

/-- Maximum coordinate of a real vector on a nonempty finite index type. -/
def maxVecEntry [Nonempty ι] (v : ι → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty v

/-- Definitional unfolding of `Matrix.maxVecEntry`. -/
lemma maxVecEntry_def [Nonempty ι] (v : ι → ℝ) :
    maxVecEntry v = Finset.univ.sup' Finset.univ_nonempty v := rfl

@[simp] lemma minVecEntry_const [Nonempty ι] (c : ℝ) : minVecEntry (fun _ : ι ↦ c) = c := by
  simp [minVecEntry]

@[simp] lemma maxVecEntry_const [Nonempty ι] (c : ℝ) : maxVecEntry (fun _ : ι ↦ c) = c := by
  simp [maxVecEntry]

lemma minVecEntry_le [Nonempty ι] (v : ι → ℝ) (i : ι) : minVecEntry v ≤ v i :=
  Finset.inf'_le v (Finset.mem_univ i)

lemma le_minVecEntry_iff [Nonempty ι] {v : ι → ℝ} {c : ℝ} :
    c ≤ minVecEntry v ↔ ∀ i, c ≤ v i := by
  simp [minVecEntry, Finset.le_inf'_iff]

lemma le_maxVecEntry [Nonempty ι] (v : ι → ℝ) (i : ι) : v i ≤ maxVecEntry v :=
  Finset.le_sup' v (Finset.mem_univ i)

lemma minVecEntry_pos_of_pos [Nonempty ι] {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    0 < minVecEntry v :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hv i

lemma maxVecEntry_pos_of_pos [Nonempty ι] {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    0 < maxVecEntry v :=
  (hv (Classical.arbitrary ι)).trans_le (le_maxVecEntry v _)

lemma minVecEntry_le_maxVecEntry [Nonempty ι] (v : ι → ℝ) : minVecEntry v ≤ maxVecEntry v :=
  (minVecEntry_le v (Classical.arbitrary ι)).trans (le_maxVecEntry v _)

lemma maxVecEntry_le_of_sum_eq_one [Nonempty ι] {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hsum : ∑ i, v i = 1) : maxVecEntry v ≤ 1 := by
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  calc v i ≤ ∑ j, v j := Finset.single_le_sum (fun j _ ↦ hv j) (Finset.mem_univ i)
    _ = 1 := hsum

lemma minVecEntry_le_inv_card_of_sum_eq_one [Nonempty ι] {v : ι → ℝ} (hsum : ∑ i, v i = 1) :
    minVecEntry v ≤ (Fintype.card ι : ℝ)⁻¹ := by
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  by_contra! hlt
  have hs : ∑ _ : ι, (Fintype.card ι : ℝ)⁻¹ < ∑ i, v i :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
      hlt.trans_le (minVecEntry_le v i)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne', hsum] at hs
  exact lt_irrefl 1 hs

lemma inv_card_le_maxVecEntry_of_sum_eq_one [Nonempty ι] {v : ι → ℝ} (hsum : ∑ i, v i = 1) :
    (Fintype.card ι : ℝ)⁻¹ ≤ maxVecEntry v := by
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  by_contra! hlt
  have hs : ∑ i, v i < ∑ _ : ι, (Fintype.card ι : ℝ)⁻¹ :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
      (le_maxVecEntry v i).trans_lt hlt
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne', hsum] at hs
  exact lt_irrefl 1 hs

/-- Smallest strictly positive entry of a square real matrix `A` (returning `0` if `A` has no
strictly positive entry). -/
noncomputable def leastPosEntry (A : Matrix ι ι ℝ) : ℝ := by
  classical
  exact if h : (Finset.univ.filter fun p : ι × ι ↦ 0 < A p.1 p.2).Nonempty then
    (Finset.univ.filter fun p : ι × ι ↦ 0 < A p.1 p.2).inf' h fun p ↦ A p.1 p.2
  else 0

@[simp] lemma leastPosEntry_zero : leastPosEntry (0 : Matrix ι ι ℝ) = 0 := by
  classical
  simp [leastPosEntry]

lemma leastPosEntry_nonneg (A : Matrix ι ι ℝ) : 0 ≤ leastPosEntry A := by
  classical
  unfold leastPosEntry
  split_ifs with h
  · exact (Finset.le_inf'_iff h _).mpr fun p hp ↦ (Finset.mem_filter.mp hp).2.le
  · exact le_rfl

lemma leastPosEntry_le {A : Matrix ι ι ℝ} {i j : ι} (hij : 0 < A i j) :
    leastPosEntry A ≤ A i j := by
  classical
  unfold leastPosEntry
  have hmem : (i, j) ∈ Finset.univ.filter fun p : ι × ι ↦ 0 < A p.1 p.2 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
  split_ifs with hne
  · exact Finset.inf'_le (fun p : ι × ι ↦ A p.1 p.2) hmem
  · exact absurd ⟨(i, j), hmem⟩ hne

lemma le_leastPosEntry {A : Matrix ι ι ℝ} {c : ℝ}
    (hc : c ≤ 0 ∨ ∃ i j : ι, 0 < A i j) (hle : ∀ i j : ι, 0 < A i j → c ≤ A i j) :
    c ≤ leastPosEntry A := by
  classical
  unfold leastPosEntry
  split_ifs with h
  · exact (Finset.le_inf'_iff h _).mpr fun p hp ↦ hle p.1 p.2 (Finset.mem_filter.mp hp).2
  · rcases hc with hc0 | ⟨i, j, hij⟩
    · exact hc0
    · exact absurd ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩ h

lemma le_leastPosEntry_of_pos {A : Matrix ι ι ℝ} {c : ℝ}
    (hex : ∃ i j : ι, 0 < A i j) (hle : ∀ i j : ι, 0 < A i j → c ≤ A i j) :
    c ≤ leastPosEntry A :=
  le_leastPosEntry (Or.inr hex) hle

lemma leastPosEntry_pos_of_isIrreducible [Nonempty ι] {A : Matrix ι ι ℝ} (hirr : A.IsIrreducible) :
    0 < leastPosEntry A := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨j, hij⟩ := ((isIrreducible_iff_isStronglyConnected_and_exists_pos hirr.nonneg).mp
    hirr).2 i
  have hmem : (i, j) ∈ Finset.univ.filter fun p : ι × ι ↦ 0 < A p.1 p.2 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
  unfold leastPosEntry
  split_ifs with hne
  · exact (Finset.lt_inf'_iff hne).mpr fun p hp ↦ (Finset.mem_filter.mp hp).2
  · exact absurd ⟨(i, j), hmem⟩ hne

lemma leastPosEntry_le_one_of_mem_rowStochastic [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ rowStochastic ℝ ι) : leastPosEntry A ≤ 1 := by
  classical
  unfold leastPosEntry
  split_ifs with h
  · obtain ⟨p, hp⟩ := h
    exact (Finset.inf'_le _ hp).trans (le_one_of_mem_rowStochastic hA)
  · exact zero_le_one

lemma leastPosEntry_transpose (A : Matrix ι ι ℝ) : leastPosEntry Aᵀ = leastPosEntry A := by
  classical
  unfold leastPosEntry
  by_cases hT : (Finset.univ.filter fun p : ι × ι ↦ 0 < Aᵀ p.1 p.2).Nonempty <;>
    by_cases hS : (Finset.univ.filter fun p : ι × ι ↦ 0 < A p.1 p.2).Nonempty
  · simp only [hT, hS, ↓reduceDIte]
    refine le_antisymm ?_ ?_
    · refine (Finset.le_inf'_iff hS _).mpr fun p hp ↦ ?_
      have hp' : 0 < Aᵀ p.2 p.1 := by simpa using (Finset.mem_filter.mp hp).2
      exact Finset.inf'_le (fun q : ι × ι ↦ Aᵀ q.1 q.2)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (p.2, p.1), hp'⟩)
    · refine (Finset.le_inf'_iff hT _).mpr fun p hp ↦ ?_
      have hp' : 0 < A p.2 p.1 := by simpa using (Finset.mem_filter.mp hp).2
      exact Finset.inf'_le (fun q : ι × ι ↦ A q.1 q.2)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (p.2, p.1), hp'⟩)
  · obtain ⟨p, hp⟩ := hT
    exact absurd ⟨(p.2, p.1), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hp).2⟩⟩ hS
  · obtain ⟨p, hp⟩ := hS
    exact absurd ⟨(p.2, p.1), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hp).2⟩⟩ hT
  · simp only [Matrix.transpose_apply] at hT
    simp [hT, hS]

lemma leastPosEntry_le_one_of_mem_colStochastic [DecidableEq ι] {B : Matrix ι ι ℝ}
    (hB : B ∈ colStochastic ℝ ι) : leastPosEntry B ≤ 1 := by
  rw [← leastPosEntry_transpose]
  exact leastPosEntry_le_one_of_mem_rowStochastic
    (transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hB)

end EntryExtrema

section StationaryBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every irreducible column-stochastic matrix on a nonempty finite index type has a unique
strictly positive right stationary probability vector `π` satisfying `B *ᵥ π = π`. -/
theorem existsUnique_rightStationaryVec_of_isIrreducible_colStochastic [Nonempty ι]
    {B : Matrix ι ι ℝ} (hB : B ∈ colStochastic ℝ ι) (hirr : B.IsIrreducible) :
    ∃! π : ι → ℝ, (∀ i, 0 < π i) ∧ (∑ i, π i = 1) ∧ B *ᵥ π = π := by
  have h := existsUnique_stationaryVec_of_isIrreducible_rowStochastic
    (transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hB) hirr.transpose
  simpa only [vecMul_transpose, transpose_transpose] using h

private lemma vecMul_pow_eq_of_vecMul_eq {A : Matrix ι ι ℝ} {φ : ι → ℝ} (hφA : φ ᵥ* A = φ) :
    ∀ k : ℕ, φ ᵥ* (A ^ k) = φ
  | 0 => by simp
  | k + 1 => by rw [pow_succ, ← vecMul_vecMul, vecMul_pow_eq_of_vecMul_eq hφA k, hφA]

private lemma leastPosEntry_pow_le_pow_apply {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {u v : ι} (p : TauCeti.ArrowWalk A.supportDigraph.AdjHom u v) :
    (leastPosEntry A) ^ p.length ≤ (A ^ p.length) u v := by
  induction p with
  | nil => simp
  | @cons w v p e ih =>
    change TauCeti.ArrowWalk A.supportDigraph.AdjHom u w at p
    change A.supportDigraph.AdjHom w v at e
    have hnn_lp := leastPosEntry_nonneg A
    have he : leastPosEntry A ≤ A w v := leastPosEntry_le e.down
    have hmul : (leastPosEntry A) ^ (p.length + 1) ≤ (A ^ p.length) u w * A w v := by
      rw [pow_succ]
      exact mul_le_mul ih he hnn_lp (pow_apply_nonneg hA p.length u w)
    have hsum : (A ^ p.length) u w * A w v ≤ (A ^ (p.length + 1)) u v := by
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.single_le_sum
        (fun k _ ↦ mul_nonneg (pow_apply_nonneg hA p.length u k) (hA k v)) (Finset.mem_univ w)
    change (leastPosEntry A) ^ (p.length + 1) ≤ (A ^ (p.length + 1)) u v
    exact calc (leastPosEntry A) ^ (p.length + 1)
        ≤ (A ^ p.length) u w * A w v := hmul
      _ ≤ (A ^ (p.length + 1)) u v := hsum

/-- Lower bound on every entry of the left stationary probability vector of an irreducible
row-stochastic matrix: `(leastPosEntry A) ^ |ι| / |ι| ≤ φ i`. -/
theorem stationaryVec_min_ge_pow_card [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ rowStochastic ℝ ι) (hirr : A.IsIrreducible) {φ : ι → ℝ}
    (hφ_nn : ∀ i, 0 ≤ φ i) (hφ_sum : ∑ i, φ i = 1) (hφA : φ ᵥ* A = φ) (i : ι) :
    (leastPosEntry A) ^ Fintype.card ι / Fintype.card ι ≤ φ i := by
  have hAnn : ∀ a b, 0 ≤ A a b := fun _ _ ↦ nonneg_of_mem_rowStochastic hA
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hex : ∃ j₀ : ι, (Fintype.card ι : ℝ)⁻¹ ≤ φ j₀ := by
    by_contra! hlt
    have hs : ∑ i, φ i < ∑ _ : ι, (Fintype.card ι : ℝ)⁻¹ :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hlt j
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne',
      hφ_sum] at hs
    exact lt_irrefl 1 hs
  obtain ⟨j₀, hj₀⟩ := hex
  obtain ⟨p, hp_path, _⟩ :=
    hirr.isStronglyConnected_supportDigraph.exists_isPath_length_eq_dist j₀ i
  have hp_len : p.length ≤ Fintype.card ι := by
    rw [TauCeti.ArrowWalk.isPath_def] at hp_path
    have hv_card : p.vertices.length ≤ Fintype.card ι := by
      rw [← List.toFinset_card_of_nodup hp_path]
      exact Finset.card_le_univ p.vertices.toFinset
    have hvl : p.vertices.length = p.length + 1 := by
      rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]
      simp
    omega
  have ha_pow : (leastPosEntry A) ^ Fintype.card ι ≤ (leastPosEntry A) ^ p.length :=
    pow_le_pow_of_le_one (leastPosEntry_nonneg A)
      (leastPosEntry_le_one_of_mem_rowStochastic hA) hp_len
  have hpow_entry : (leastPosEntry A) ^ p.length ≤ (A ^ p.length) j₀ i :=
    leastPosEntry_pow_le_pow_apply hAnn p
  have hφ_eq : φ i = ∑ l, φ l * (A ^ p.length) l i := by
    have h := congrFun (vecMul_pow_eq_of_vecMul_eq hφA p.length) i
    simpa [vecMul, dotProduct] using h.symm
  have hterm : φ j₀ * (A ^ p.length) j₀ i ≤ φ i := by
    rw [hφ_eq]
    exact Finset.single_le_sum
      (fun l _ ↦ mul_nonneg (hφ_nn l) (pow_apply_nonneg hAnn p.length l i))
      (Finset.mem_univ j₀)
  calc (leastPosEntry A) ^ Fintype.card ι / Fintype.card ι
      = (Fintype.card ι : ℝ)⁻¹ * (leastPosEntry A) ^ Fintype.card ι := by ring
    _ ≤ φ j₀ * (A ^ p.length) j₀ i :=
        mul_le_mul hj₀ (ha_pow.trans hpow_entry) (pow_nonneg (leastPosEntry_nonneg A) _)
          (hφ_nn j₀)
    _ ≤ φ i := hterm

/-- Lower bound on every entry of the right stationary probability vector of an irreducible
column-stochastic matrix: `(leastPosEntry B) ^ |ι| / |ι| ≤ π i`. -/
theorem colStochastic_stationaryVec_min_ge_pow_card [Nonempty ι] {B : Matrix ι ι ℝ}
    (hB : B ∈ colStochastic ℝ ι) (hirr : B.IsIrreducible) {π : ι → ℝ}
    (hπ_nn : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i, π i = 1) (hπB : B *ᵥ π = π) (i : ι) :
    (leastPosEntry B) ^ Fintype.card ι / Fintype.card ι ≤ π i := by
  rw [← leastPosEntry_transpose]
  exact stationaryVec_min_ge_pow_card (transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hB)
    hirr.transpose hπ_nn hπ_sum (by simpa [vecMul_transpose] using hπB) i

end StationaryBounds

section DirectedRouting

/-- List of ordered vertex pairs traversed by a directed walk in a digraph. -/
def walkEdgePairs {V : Type*} {D : Digraph V} {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) : List (V × V) :=
  p.arrows.map fun a ↦ (a.1, a.2.1)

@[simp] lemma walkEdgePairs_nil {V : Type*} {D : Digraph V} (u : V) :
    walkEdgePairs (TauCeti.ArrowWalk.nil (Q := D.AdjHom) u) = [] := by
  simp [walkEdgePairs]

@[simp] lemma walkEdgePairs_cons {V : Type*} {D : Digraph V} {u w x : V}
    (p : TauCeti.ArrowWalk D.AdjHom u w) (e : D.AdjHom w x) :
    walkEdgePairs (p.cons e) = walkEdgePairs p ++ [(w, x)] := by
  simp [walkEdgePairs]

lemma walkEdgePairs_nodup {V : Type*} {D : Digraph V} {u v : V}
    {p : TauCeti.ArrowWalk D.AdjHom u v} (hp : p.IsPath) : (walkEdgePairs p).Nodup := by
  induction p with
  | nil => simp [walkEdgePairs]
  | @cons w x q e ih =>
    change TauCeti.ArrowWalk D.AdjHom u w at q
    change D.AdjHom w x at e
    have hp' : (q.cons e).IsPath := hp
    have hq : q.IsPath := hp'.of_cons
    have hnot : x ∉ q.vertices := hp'.target_notMem_vertices_of_cons
    have hmem : ∀ a ∈ walkEdgePairs q, a.2 ≠ x := by
      intro a ha hax
      rw [walkEdgePairs, List.mem_map] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      apply hnot
      rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]
      exact List.mem_cons_of_mem _ (hax ▸ List.mem_map_of_mem (f := fun a ↦ a.2.1) hb)
    have hne_pair : (w, x) ∉ walkEdgePairs q := fun hmem' ↦ hmem _ hmem' rfl
    change (walkEdgePairs (q.cons e)).Nodup
    rw [walkEdgePairs, TauCeti.ArrowWalk.arrows_cons, List.map_append, List.map_singleton,
      List.nodup_append]
    exact ⟨ih hq, List.nodup_singleton _, fun p₁ hp₁ p₂ hp₂ ↦ by
      simp only [List.mem_singleton] at hp₂; subst hp₂; rintro rfl; exact hne_pair hp₁⟩

lemma mem_walkEdgePairs_ne_and_adj {V : Type*} {D : Digraph V} {u v : V}
    {p : TauCeti.ArrowWalk D.AdjHom u v} (hp : p.IsPath) {a b : V}
    (hab : (a, b) ∈ walkEdgePairs p) : a ≠ b ∧ D.Adj a b := by
  induction p with
  | nil => simp [walkEdgePairs] at hab
  | @cons w x q e ih =>
    change TauCeti.ArrowWalk D.AdjHom u w at q
    change D.AdjHom w x at e
    have hp' : (q.cons e).IsPath := hp
    change (a, b) ∈ walkEdgePairs (q.cons e) at hab
    rw [walkEdgePairs, TauCeti.ArrowWalk.arrows_cons, List.map_append, List.mem_append,
      List.map_singleton, List.mem_singleton] at hab
    rcases hab with hab | hwx
    · exact ih hp'.of_cons hab
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hwx
      have hw : a ∈ q.vertices := @Quiver.Path.end_mem_vertices _ ⟨D.AdjHom⟩ u a q
      exact ⟨fun h ↦ hp'.target_notMem_vertices_of_cons (h ▸ hw), e.down⟩

lemma norm_sub_sq_le_length_mul_sum_walkEdgePairs {V E : Type*} [DecidableEq V]
    [NormedAddCommGroup E] {D : Digraph V} {u v : V}
    {p : TauCeti.ArrowWalk D.AdjHom u v} (hp : p.IsPath) (x : V → E) :
    ‖x v - x u‖ ^ 2 ≤
      (p.length : ℝ) * ∑ e ∈ (walkEdgePairs p).toFinset, ‖x e.2 - x e.1‖ ^ 2 := by
  have htel : ∀ {w : V} (q : TauCeti.ArrowWalk D.AdjHom u w),
      x w - x u = ((walkEdgePairs q).map fun e ↦ x e.2 - x e.1).sum := by
    intro w q
    induction q with
    | nil => simp [walkEdgePairs]
    | @cons a b q' e ih =>
      simp only [walkEdgePairs, TauCeti.ArrowWalk.arrows_cons, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton] at ih ⊢
      rw [← ih]
      abel
  let l : List E := (walkEdgePairs p).map fun e ↦ x e.2 - x e.1
  have hfin : ∑ e ∈ (walkEdgePairs p).toFinset, ‖x e.2 - x e.1‖ ^ 2 =
      (l.map fun v ↦ ‖v‖ ^ 2).sum := by
    rw [List.sum_toFinset _ (walkEdgePairs_nodup hp)]
    simp [l, Function.comp_def]
  have hl : l = List.ofFn fun k : Fin l.length ↦ l[k] := (List.ofFn_getElem (xs := l)).symm
  have hsum1 : l.sum = ∑ k : Fin l.length, l[k] := by conv_lhs => rw [hl]; exact List.sum_ofFn
  have hsum2 : (l.map fun v ↦ ‖v‖ ^ 2).sum = ∑ k : Fin l.length, ‖l[k]‖ ^ 2 := by
    conv_lhs => rw [hl, List.map_ofFn, List.sum_ofFn]
    rfl
  have hlen : l.length = p.length := by simp [l, walkEdgePairs]
  rw [htel p, hfin, hsum1, hsum2, ← hlen]
  calc ‖∑ k : Fin l.length, l[k]‖ ^ 2 ≤ (∑ k : Fin l.length, ‖l[k]‖) ^ 2 := by
        gcongr; exact norm_sum_le _ _
    _ ≤ (Finset.univ : Finset (Fin l.length)).card * ∑ k : Fin l.length, ‖l[k]‖ ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ = (l.length : ℝ) * ∑ k : Fin l.length, ‖l[k]‖ ^ 2 := by simp

/-- An all-pairs family of simple directed routing paths in `A.supportDigraph`. -/
structure DirectedRouting {ι : Type*} (A : Matrix ι ι ℝ) where
  /-- Chosen simple directed path from `u` to `v` in `A.supportDigraph`. -/
  path (u v : ι) : TauCeti.ArrowWalk A.supportDigraph.AdjHom u v
  /-- Each chosen walk is a simple directed path. -/
  path_isPath (u v : ι) : (path u v).IsPath

/-- Maximum path length across all ordered pairs in a `DirectedRouting`. -/
def DirectedRouting.maxLength {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (R : DirectedRouting A) : ℕ :=
  Finset.univ.sup fun p : ι × ι ↦ (R.path p.1 p.2).length

lemma DirectedRouting.maxLength_def {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (R : DirectedRouting A) :
    R.maxLength = Finset.univ.sup fun p : ι × ι ↦ (R.path p.1 p.2).length := rfl

/-- Number of routed ordered pairs `(u, v)` whose path traverses arc `(i, j)`. -/
def edgeUtility {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (R : DirectedRouting A) (i j : ι) : ℕ :=
  ((Finset.univ : Finset (ι × ι)).filter fun p ↦ (i, j) ∈ walkEdgePairs (R.path p.1 p.2)).card

lemma edgeUtility_def {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (R : DirectedRouting A) (i j : ι) :
    edgeUtility R i j = ((Finset.univ : Finset (ι × ι)).filter
      fun p ↦ (i, j) ∈ walkEdgePairs (R.path p.1 p.2)).card := rfl

/-- Maximum arc congestion (edge utility) across all ordered pairs of vertices. -/
def maxEdgeUtility {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (R : DirectedRouting A) : ℕ :=
  Finset.univ.sup fun e : ι × ι ↦ edgeUtility R e.1 e.2

lemma maxEdgeUtility_def {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (R : DirectedRouting A) :
    maxEdgeUtility R = Finset.univ.sup fun e : ι × ι ↦ edgeUtility R e.1 e.2 := rfl

lemma DirectedRouting.length_le_maxLength {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (R : DirectedRouting A) (u v : ι) : (R.path u v).length ≤ R.maxLength :=
  Finset.le_sup (f := fun p : ι × ι ↦ (R.path p.1 p.2).length) (Finset.mem_univ (u, v))

lemma edgeUtility_le_maxEdgeUtility {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (R : DirectedRouting A) (i j : ι) : edgeUtility R i j ≤ maxEdgeUtility R :=
  Finset.le_sup (f := fun e : ι × ι ↦ edgeUtility R e.1 e.2) (Finset.mem_univ (i, j))

lemma DirectedRouting.one_le_maxLength {ι : Type*} [Fintype ι] [Nontrivial ι]
    {A : Matrix ι ι ℝ} (R : DirectedRouting A) : 1 ≤ R.maxLength := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne ι
  have hpos : 0 < (R.path u v).length := by
    by_contra! h0
    exact huv (@Quiver.Path.eq_of_length_zero _ ⟨A.supportDigraph.AdjHom⟩ _ _ (R.path u v)
      (Nat.eq_zero_of_le_zero h0))
  exact hpos.trans_le (R.length_le_maxLength u v)

lemma DirectedRouting.one_le_maxEdgeUtility {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] {A : Matrix ι ι ℝ} (R : DirectedRouting A) : 1 ≤ maxEdgeUtility R := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne ι
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ ((R.path u v).arrows_ne_nil huv)
  have hmem : (a.1, a.2.1) ∈ walkEdgePairs (R.path u v) :=
    List.mem_map.mpr ⟨a, ha, rfl⟩
  have hpos : 0 < edgeUtility R a.1 a.2.1 :=
    Finset.card_pos.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩
  exact hpos.trans_le (edgeUtility_le_maxEdgeUtility R a.1 a.2.1)

/-- Canonical shortest-path routing on `A.supportDigraph` for an irreducible matrix `A`. -/
noncomputable def shortestRouting {ι : Type*} {A : Matrix ι ι ℝ} (hirr : A.IsIrreducible) :
    DirectedRouting A where
  path u v :=
    Classical.choose (hirr.isStronglyConnected_supportDigraph.exists_isPath_length_eq_dist u v)
  path_isPath u v :=
    (Classical.choose_spec
      (hirr.isStronglyConnected_supportDigraph.exists_isPath_length_eq_dist u v)).1

lemma shortestRouting_maxLength_le_diam {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hirr : A.IsIrreducible) : (shortestRouting hirr).maxLength ≤ A.supportDigraph.diam := by
  refine Finset.sup_le fun p _ ↦ ?_
  have hlen := (Classical.choose_spec
    (hirr.isStronglyConnected_supportDigraph.exists_isPath_length_eq_dist p.1 p.2)).2
  simpa only [shortestRouting, hlen] using
    hirr.isStronglyConnected_supportDigraph.dist_le_diam p.1 p.2

end DirectedRouting

end Matrix
