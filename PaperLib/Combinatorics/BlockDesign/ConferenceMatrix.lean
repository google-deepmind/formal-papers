module

public import PaperLib.Combinatorics.BlockDesign.TDesign
public import Mathlib.Analysis.Complex.Basic

/-!
# Near-Resolvable Designs and Generalized Conference Matrices

This module develops near-resolvable block designs $\mathrm{NRB}(v, k, k - 1)$ and symmetric
generalized conference matrices $\mathrm{GC}(\mathcal{G}; \mu)$ over $\mathbb{C}$:
- **Near-resolvable designs**: the incidence-matrix predicate `Matrix.IsNearResolvableDesign`,
  column block supports `Matrix.nearResolvableBlock`, near-parallel class partitions of
  `Finset.univ.erase i` into `c` pairwise disjoint `k`-blocks, `2`-subset containment multiplicity
  `k - 1`, bridges to `Finset.IsBIBD`, `Configuration.IsBlockDesign`, and
  `Configuration.IsSteinerTwoDesign`, real Gram-matrix positive definiteness, full row rank, and
  Fisher's inequality `v ≤ b`.
- **Generalized conference matrices**: the predicate `Matrix.IsGeneralizedConferenceMatrix`,
  parameter identity `n - 2 = μ * #G`, Hermitian orthogonality `C * Cᴴ = Cᴴ * C = (n - 1) • 1`, and
  full rank `C.rank = n`.
- **Normalized core construction and order-`6` Paley realization**: the core incidence matrix
  `Matrix.conferenceCoreMatrix`, the normalized core theorem producing
  `Matrix.IsNearResolvableDesign v (c * v) (v - 1) k c`, and the explicit order-`6` symmetric Paley
  conference matrix `Matrix.paleyConferenceMatrix` realizing $\mathrm{NRB}(5, 2, 1)$ and its
  `(5, 2, 1)`-BIBD.

## Main declarations

- `Matrix.IsNearResolvableDesign`, `Matrix.nearResolvableBlock`,
  `Matrix.IsGeneralizedConferenceMatrix`, `Matrix.isGeneralizedConferenceMatrix_iff`,
  `Matrix.conferenceCoreMatrix`: near-resolvable designs, generalized conference matrices, and core
  incidence matrices.
- `Matrix.IsNearResolvableDesign.pairwiseDisjoint_nearResolvableBlock`,
  `Matrix.IsNearResolvableDesign.biUnion_nearResolvableBlock_eq_erase`,
  `Matrix.IsNearResolvableDesign.card_filter_subset_nearResolvableBlock`,
  `Matrix.IsNearResolvableDesign.isBIBD_image_nearResolvableBlock`,
  `Matrix.IsNearResolvableDesign.isBlockDesign_image_nearResolvableBlock`,
  `Matrix.IsNearResolvableDesign.det_mul_transpose_ne_zero`,
  `Matrix.IsNearResolvableDesign.rank_map_cast_eq`,
  `Matrix.IsNearResolvableDesign.num_points_le_num_blocks`: near-parallel class partitions, BIBD and
  block-design bridges, Gram determinant, rank, and Fisher's inequality.
- `Matrix.IsGeneralizedConferenceMatrix.sub_two_eq_mul_card`,
  `Matrix.IsGeneralizedConferenceMatrix.mul_conjTranspose_eq_smul_one`,
  `Matrix.IsGeneralizedConferenceMatrix.conjTranspose_mul_eq_smul_one`,
  `Matrix.IsGeneralizedConferenceMatrix.rank_eq`: parameter identity, Hermitian orthogonality, and
  full rank.
- `Matrix.IsGeneralizedConferenceMatrix.isNearResolvableDesign_conferenceCoreMatrix`,
  `Matrix.signPairFinset`, `Matrix.signPairEquiv`, `Matrix.paleyConferenceMatrix`,
  `Matrix.isGeneralizedConferenceMatrix_paleyConferenceMatrix`,
  `Matrix.isNearResolvableDesign_paleyConferenceMatrix`, `Matrix.isBIBD_paleyConferenceMatrix`,
  `Matrix.isBlockDesign_paleyConferenceMatrix`: normalized core theorem and order-`6` Paley
  realization.

## References

* Luke Duttweiler, Sally W. Thurston, Anthony Almudevar, *Spectral Bayesian Network Theory*,
  arXiv:2210.07962 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace Matrix

section Definitions
/-- Incidence-matrix predicate for a near-resolvable design $\mathrm{NRB}(v, k, k - 1)$ with
parameters `(v, b, r, k, c)`: `1 ≤ k`, `b = c * v`, `r = c * k`, `{0, 1}` entries, column sums `k`,
row sums `r`, distinct-row inner products `k - 1`, and near-parallel class partitions under
`finProdFinEquiv`. -/
def IsNearResolvableDesign (v b r k c : ℕ) (M : Matrix (Fin v) (Fin (c * v)) ℕ) : Prop :=
  1 ≤ k ∧ b = c * v ∧ r = c * k ∧
  (∀ i : Fin v, ∀ q : Fin (c * v), M i q = 0 ∨ M i q = 1) ∧
  (∀ q : Fin (c * v), ∑ i : Fin v, M i q = k) ∧
  (∀ i : Fin v, ∑ q : Fin (c * v), M i q = r) ∧
  (∀ i j : Fin v, i ≠ j → ∑ q : Fin (c * v), M i q * M j q = k - 1) ∧
  (∀ i : Fin v, (∀ t : Fin c, M i (finProdFinEquiv (t, i)) = 0) ∧
    (∀ j : Fin v, j ≠ i → ∑ t : Fin c, M j (finProdFinEquiv (t, i)) = 1))

/-- Propositional equality unfolding `Matrix.IsNearResolvableDesign`. -/
lemma isNearResolvableDesign_def (v b r k c : ℕ) (M : Matrix (Fin v) (Fin (c * v)) ℕ) :
    IsNearResolvableDesign v b r k c M = (1 ≤ k ∧ b = c * v ∧ r = c * k ∧
      (∀ i : Fin v, ∀ q : Fin (c * v), M i q = 0 ∨ M i q = 1) ∧
      (∀ q : Fin (c * v), ∑ i : Fin v, M i q = k) ∧
      (∀ i : Fin v, ∑ q : Fin (c * v), M i q = r) ∧
      (∀ i j : Fin v, i ≠ j → ∑ q : Fin (c * v), M i q * M j q = k - 1) ∧
      (∀ i : Fin v, (∀ t : Fin c, M i (finProdFinEquiv (t, i)) = 0) ∧
        (∀ j : Fin v, j ≠ i → ∑ t : Fin c, M j (finProdFinEquiv (t, i)) = 1))) := rfl

/-- Characterization of `Matrix.IsNearResolvableDesign` by its parameter, `{0, 1}`, sum,
inner-product, and near-parallel class axioms. -/
@[simp, grind =] lemma isNearResolvableDesign_iff (v b r k c : ℕ)
    (M : Matrix (Fin v) (Fin (c * v)) ℕ) :
    IsNearResolvableDesign v b r k c M ↔ 1 ≤ k ∧ b = c * v ∧ r = c * k ∧
      (∀ i : Fin v, ∀ q : Fin (c * v), M i q = 0 ∨ M i q = 1) ∧
      (∀ q : Fin (c * v), ∑ i : Fin v, M i q = k) ∧
      (∀ i : Fin v, ∑ q : Fin (c * v), M i q = r) ∧
      (∀ i j : Fin v, i ≠ j → ∑ q : Fin (c * v), M i q * M j q = k - 1) ∧
      (∀ i : Fin v, (∀ t : Fin c, M i (finProdFinEquiv (t, i)) = 0) ∧
        (∀ j : Fin v, j ≠ i → ∑ t : Fin c, M j (finProdFinEquiv (t, i)) = 1)) := Iff.rfl

/-- The block size `k` of a near-resolvable design satisfies `1 ≤ k`. -/
lemma IsNearResolvableDesign.one_le_block_size {v b r k c : ℕ} {M : Matrix (Fin v) (Fin (c * v)) ℕ}
    (h : IsNearResolvableDesign v b r k c M) : 1 ≤ k := h.1

/-- The number of blocks `b` of a near-resolvable design satisfies `b = c * v`. -/
lemma IsNearResolvableDesign.num_blocks_eq {v b r k c : ℕ} {M : Matrix (Fin v) (Fin (c * v)) ℕ}
    (h : IsNearResolvableDesign v b r k c M) : b = c * v := h.2.1

/-- The replication number `r` of a near-resolvable design satisfies `r = c * k`. -/
lemma IsNearResolvableDesign.replication_eq {v b r k c : ℕ} {M : Matrix (Fin v) (Fin (c * v)) ℕ}
    (h : IsNearResolvableDesign v b r k c M) : r = c * k := h.2.2.1

/-- Every entry of a near-resolvable design incidence matrix equals `0` or `1`. -/
lemma IsNearResolvableDesign.entry_zero_or_one {v b r k c : ℕ} {M : Matrix (Fin v) (Fin (c * v)) ℕ}
    (h : IsNearResolvableDesign v b r k c M) (i : Fin v) (q : Fin (c * v)) :
    M i q = 0 ∨ M i q = 1 := h.2.2.2.1 i q

/-- Every column of a near-resolvable design incidence matrix sums to `k`. -/
lemma IsNearResolvableDesign.col_sum_eq {v b r k c : ℕ} {M : Matrix (Fin v) (Fin (c * v)) ℕ}
    (h : IsNearResolvableDesign v b r k c M) (q : Fin (c * v)) :
    ∑ i : Fin v, M i q = k := h.2.2.2.2.1 q

/-- Every row of a near-resolvable design incidence matrix sums to `r`. -/
lemma IsNearResolvableDesign.row_sum_eq {v b r k c : ℕ} {M : Matrix (Fin v) (Fin (c * v)) ℕ}
    (h : IsNearResolvableDesign v b r k c M) (i : Fin v) :
    ∑ q : Fin (c * v), M i q = r := h.2.2.2.2.2.1 i

/-- Any two distinct rows of a near-resolvable design have inner product `k - 1`. -/
lemma IsNearResolvableDesign.row_dotProduct_eq {v b r k c : ℕ} {M : Matrix (Fin v) (Fin (c * v)) ℕ}
    (h : IsNearResolvableDesign v b r k c M) {i j : Fin v} (hij : i ≠ j) :
    ∑ q : Fin (c * v), M i q * M j q = k - 1 := h.2.2.2.2.2.2.1 i j hij

/-- Each block `(t, i)` in the `i`-th near-parallel class avoids point `i`. -/
lemma IsNearResolvableDesign.class_diag_eq_zero {v b r k c : ℕ} {M : Matrix (Fin v) (Fin (c * v)) ℕ}
    (h : IsNearResolvableDesign v b r k c M) (i : Fin v) (t : Fin c) :
    M i (finProdFinEquiv (t, i)) = 0 := (h.2.2.2.2.2.2.2 i).1 t

/-- Every point `j ≠ i` lies in a single block `(t, i)` of the `i`-th near-parallel class. -/
lemma IsNearResolvableDesign.class_sum_eq_one {v b r k c : ℕ} {M : Matrix (Fin v) (Fin (c * v)) ℕ}
    (h : IsNearResolvableDesign v b r k c M) {i j : Fin v} (hji : j ≠ i) :
    ∑ t : Fin c, M j (finProdFinEquiv (t, i)) = 1 := (h.2.2.2.2.2.2.2 i).2 j hji

/-- The block support `B_q = {i : Fin v | M i q = 1}` of column `q` in an incidence matrix `M`. -/
def nearResolvableBlock {v c : ℕ} (M : Matrix (Fin v) (Fin (c * v)) ℕ) (q : Fin (c * v)) :
    Finset (Fin v) := Finset.univ.filter fun i : Fin v ↦ M i q = 1

/-- Definitional unfolding of `Matrix.nearResolvableBlock`. -/
lemma nearResolvableBlock_def {v c : ℕ} (M : Matrix (Fin v) (Fin (c * v)) ℕ) (q : Fin (c * v)) :
    nearResolvableBlock M q = Finset.univ.filter fun i : Fin v ↦ M i q = 1 := rfl

/-- A point `i` belongs to `Matrix.nearResolvableBlock M q` iff `M i q = 1`. -/
@[simp, grind =] lemma mem_nearResolvableBlock_iff {v c : ℕ} {M : Matrix (Fin v) (Fin (c * v)) ℕ}
    {q : Fin (c * v)} {i : Fin v} : i ∈ nearResolvableBlock M q ↔ M i q = 1 := by
  simp [nearResolvableBlock]

/-- Predicate for a symmetric generalized conference matrix $\mathrm{GC}(\mathcal{G}; \mu)$ of
order `n` over `G : Finset ℂ` with index `μ`: symmetric, zero diagonal, off-diagonal entries in `G`,
and `μ` off-diagonal ratio matches `C i x * star (C j x) = g` for every `i ≠ j` and `g ∈ G`. -/
def IsGeneralizedConferenceMatrix {n : ℕ} (G : Finset ℂ) (μ : ℕ)
    (C : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  C.IsSymm ∧ (∀ i : Fin n, C i i = 0) ∧ (∀ i j : Fin n, i ≠ j → C i j ∈ G) ∧
  (∀ i j : Fin n, i ≠ j → ∀ g ∈ G,
    (Finset.univ.filter fun x : Fin n ↦ x ≠ i ∧ x ≠ j ∧ C i x * star (C j x) = g).card = μ)

/-- Propositional equality unfolding `Matrix.IsGeneralizedConferenceMatrix`. -/
lemma isGeneralizedConferenceMatrix_def {n : ℕ} (G : Finset ℂ) (μ : ℕ)
    (C : Matrix (Fin n) (Fin n) ℂ) :
    IsGeneralizedConferenceMatrix G μ C =
      (C.IsSymm ∧ (∀ i : Fin n, C i i = 0) ∧ (∀ i j : Fin n, i ≠ j → C i j ∈ G) ∧
        (∀ i j : Fin n, i ≠ j → ∀ g ∈ G,
          (Finset.univ.filter fun x : Fin n ↦ x ≠ i ∧ x ≠ j ∧ C i x * star (C j x) = g).card =
            μ)) := rfl

/-- Characterization of `Matrix.IsGeneralizedConferenceMatrix` by symmetry, zero diagonal,
off-diagonal membership in `G`, and `μ` ratio matches for each distinct row pair. -/
@[simp, grind =] lemma isGeneralizedConferenceMatrix_iff {n : ℕ} (G : Finset ℂ) (μ : ℕ)
    (C : Matrix (Fin n) (Fin n) ℂ) :
    IsGeneralizedConferenceMatrix G μ C ↔
      C.IsSymm ∧ (∀ i : Fin n, C i i = 0) ∧ (∀ i j : Fin n, i ≠ j → C i j ∈ G) ∧
        (∀ i j : Fin n, i ≠ j → ∀ g ∈ G,
          (Finset.univ.filter fun x : Fin n ↦ x ≠ i ∧ x ≠ j ∧ C i x * star (C j x) = g).card =
            μ) := Iff.rfl

/-- Every generalized conference matrix in `GC(G; μ)` is symmetric. -/
lemma IsGeneralizedConferenceMatrix.isSymm {n : ℕ} {G : Finset ℂ} {μ : ℕ}
    {C : Matrix (Fin n) (Fin n) ℂ} (h : IsGeneralizedConferenceMatrix G μ C) : C.IsSymm := h.1

/-- Every diagonal entry of a generalized conference matrix in `GC(G; μ)` is `0`. -/
lemma IsGeneralizedConferenceMatrix.diag_eq_zero {n : ℕ} {G : Finset ℂ} {μ : ℕ}
    {C : Matrix (Fin n) (Fin n) ℂ} (h : IsGeneralizedConferenceMatrix G μ C) (i : Fin n) :
    C i i = 0 := h.2.1 i

/-- Every off-diagonal entry of a generalized conference matrix in `GC(G; μ)` lies in `G`. -/
lemma IsGeneralizedConferenceMatrix.offDiag_mem {n : ℕ} {G : Finset ℂ} {μ : ℕ}
    {C : Matrix (Fin n) (Fin n) ℂ} (h : IsGeneralizedConferenceMatrix G μ C) {i j : Fin n}
    (hij : i ≠ j) : C i j ∈ G := h.2.2.1 i j hij

/-- Any distinct rows `i ≠ j` and `g ∈ G` have `μ` off-diagonal ratio matches in `GC(G; μ)`. -/
lemma IsGeneralizedConferenceMatrix.card_filter_eq {n : ℕ} {G : Finset ℂ} {μ : ℕ}
    {C : Matrix (Fin n) (Fin n) ℂ} (h : IsGeneralizedConferenceMatrix G μ C) {i j : Fin n}
    (hij : i ≠ j) {g : ℂ} (hg : g ∈ G) :
    (Finset.univ.filter fun x : Fin n ↦ x ≠ i ∧ x ≠ j ∧ C i x * star (C j x) = g).card = μ :=
  h.2.2.2 i j hij g hg

/-- The `v × (c * v)` core incidence matrix `M(e, C)` associated to `C` and `e : Fin c ≃ G`: under
`finProdFinEquiv`, entry `(i, (t, m))` is `1` if `C i.succ m.succ = (e t).1` and `0` otherwise. -/
noncomputable def conferenceCoreMatrix {v c : ℕ} {G : Finset ℂ} (e : Fin c ≃ G)
    (C : Matrix (Fin (v + 1)) (Fin (v + 1)) ℂ) : Matrix (Fin v) (Fin (c * v)) ℕ :=
  Matrix.of fun i q ↦ by
    classical
    exact if C i.succ (finProdFinEquiv.symm q).2.succ = (e (finProdFinEquiv.symm q).1).val then 1
      else 0

/-- Definitional unfolding of `Matrix.conferenceCoreMatrix`. -/
lemma conferenceCoreMatrix_def {v c : ℕ} {G : Finset ℂ} (e : Fin c ≃ G)
    (C : Matrix (Fin (v + 1)) (Fin (v + 1)) ℂ) :
    conferenceCoreMatrix e C = Matrix.of fun i q ↦ by
      classical
      exact if C i.succ (finProdFinEquiv.symm q).2.succ = (e (finProdFinEquiv.symm q).1).val then 1
        else 0 := rfl

/-- Entrywise evaluation of `Matrix.conferenceCoreMatrix` given `[DecidableEq ℂ]`. -/
@[simp, grind =] lemma conferenceCoreMatrix_apply {v c : ℕ} {G : Finset ℂ} [DecidableEq ℂ]
    (e : Fin c ≃ G) (C : Matrix (Fin (v + 1)) (Fin (v + 1)) ℂ) (i : Fin v) (q : Fin (c * v)) :
    conferenceCoreMatrix e C i q =
      if C i.succ (finProdFinEquiv.symm q).2.succ = (e (finProdFinEquiv.symm q).1).val then 1
      else 0 := by
  simp only [conferenceCoreMatrix, of_apply]; congr

/-- `conferenceCoreMatrix e C i q = 1` iff `C i.succ m.succ = (e t).1` for `(t, m) = symm q`. -/
lemma conferenceCoreMatrix_eq_one_iff {v c : ℕ} {G : Finset ℂ} (e : Fin c ≃ G)
    (C : Matrix (Fin (v + 1)) (Fin (v + 1)) ℂ) (i : Fin v) (q : Fin (c * v)) :
    conferenceCoreMatrix e C i q = 1 ↔
      C i.succ (finProdFinEquiv.symm q).2.succ = (e (finProdFinEquiv.symm q).1).val := by
  classical simp [conferenceCoreMatrix]

/-- Every entry of `Matrix.conferenceCoreMatrix` equals `0` or `1`. -/
lemma conferenceCoreMatrix_zero_or_one {v c : ℕ} {G : Finset ℂ} (e : Fin c ≃ G)
    (C : Matrix (Fin (v + 1)) (Fin (v + 1)) ℂ) (i : Fin v) (q : Fin (c * v)) :
    conferenceCoreMatrix e C i q = 0 ∨ conferenceCoreMatrix e C i q = 1 := by
  classical
  simp only [conferenceCoreMatrix, of_apply]
  split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
end Definitions

section NearResolvableProperties
/-- The `{0, 1}`-indicator of `nearResolvableBlock M q` at `i` equals `M i q`. -/
theorem IsNearResolvableDesign.ite_mem_nearResolvableBlock_eq {v b r k c : ℕ}
    {M : Matrix (Fin v) (Fin (c * v)) ℕ} (h : IsNearResolvableDesign v b r k c M)
    (i : Fin v) (q : Fin (c * v)) :
    (if i ∈ nearResolvableBlock M q then 1 else 0) = M i q := by
  simp only [mem_nearResolvableBlock_iff]; rcases h.entry_zero_or_one i q with h0 | h0 <;> simp [h0]

/-- Every block support `nearResolvableBlock M q` has cardinality `k`. -/
theorem IsNearResolvableDesign.card_nearResolvableBlock_eq {v b r k c : ℕ}
    {M : Matrix (Fin v) (Fin (c * v)) ℕ} (h : IsNearResolvableDesign v b r k c M)
    (q : Fin (c * v)) : (nearResolvableBlock M q).card = k := by
  have hsum : ∑ i : Fin v, (if i ∈ nearResolvableBlock M q then 1 else 0) = k := by
    simp_rw [h.ite_mem_nearResolvableBlock_eq]; exact h.col_sum_eq q
  simpa only [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
    Finset.univ_inter] using hsum

/-- The total number of point-block incidences in a near-resolvable design equals `v * r`. -/
theorem IsNearResolvableDesign.sum_incidences_eq {v b r k c : ℕ}
    {M : Matrix (Fin v) (Fin (c * v)) ℕ} (h : IsNearResolvableDesign v b r k c M) :
    ∑ i : Fin v, ∑ q : Fin (c * v), M i q = v * r := by simp [h.row_sum_eq]

/-- Double-counting incidence identity `v * r = b * k` for a near-resolvable design. -/
theorem IsNearResolvableDesign.num_points_mul_replication_eq {v b r k c : ℕ}
    {M : Matrix (Fin v) (Fin (c * v)) ℕ} (h : IsNearResolvableDesign v b r k c M) :
    v * r = b * k := by rw [h.replication_eq, h.num_blocks_eq]; ring

/-- For any point `i`, the sum of row inner products with all `j ≠ i` equals `(v - 1) * (k - 1)`. -/
theorem IsNearResolvableDesign.sum_erase_row_dotProduct_eq {v b r k c : ℕ}
    {M : Matrix (Fin v) (Fin (c * v)) ℕ} (h : IsNearResolvableDesign v b r k c M) (i : Fin v) :
    ∑ j ∈ Finset.univ.erase i, ∑ q : Fin (c * v), M i q * M j q = (v - 1) * (k - 1) := by
  rw [Finset.sum_congr rfl fun j hj ↦ h.row_dotProduct_eq (Finset.ne_of_mem_erase hj).symm,
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- Distinct indices `t₁ ≠ t₂` in the `i`-th near-parallel class yield disjoint block supports. -/
theorem IsNearResolvableDesign.disjoint_nearResolvableBlock {v b r k c : ℕ}
    {M : Matrix (Fin v) (Fin (c * v)) ℕ} (h : IsNearResolvableDesign v b r k c M)
    (i : Fin v) {t₁ t₂ : Fin c} (ht : t₁ ≠ t₂) :
    Disjoint (nearResolvableBlock M (finProdFinEquiv (t₁, i)))
      (nearResolvableBlock M (finProdFinEquiv (t₂, i))) := by
  refine Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ ?_
  rw [mem_nearResolvableBlock_iff] at hj₁ hj₂
  have hji : j ≠ i := fun hjeq ↦ one_ne_zero ((hjeq ▸ hj₁).symm.trans (h.class_diag_eq_zero i t₁))
  have hsum := h.class_sum_eq_one hji
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨ht.symm, Finset.mem_univ t₂⟩)] at hsum
  omega

/-- For each `i : Fin v`, the `c` block supports in the `i`-th near-parallel class are pairwise
disjoint. -/
theorem IsNearResolvableDesign.pairwiseDisjoint_nearResolvableBlock {v b r k c : ℕ}
    {M : Matrix (Fin v) (Fin (c * v)) ℕ} (h : IsNearResolvableDesign v b r k c M) (i : Fin v) :
    (Set.univ : Set (Fin c)).PairwiseDisjoint
      fun t : Fin c ↦ nearResolvableBlock M (finProdFinEquiv (t, i)) :=
  fun _ _ _ _ ht ↦ h.disjoint_nearResolvableBlock i ht

/-- For each `i : Fin v`, the union of the `c` block supports in the `i`-th near-parallel class
equals `Finset.univ.erase i`. -/
theorem IsNearResolvableDesign.biUnion_nearResolvableBlock_eq_erase {v b r k c : ℕ}
    {M : Matrix (Fin v) (Fin (c * v)) ℕ} (h : IsNearResolvableDesign v b r k c M) (i : Fin v) :
    Finset.univ.biUnion (fun t : Fin c ↦ nearResolvableBlock M (finProdFinEquiv (t, i))) =
      Finset.univ.erase i := by
  ext j; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_nearResolvableBlock_iff,
    Finset.mem_erase, and_true]
  refine ⟨fun ⟨t, hjt⟩ hjeq ↦ one_ne_zero ((hjeq ▸ hjt).symm.trans (h.class_diag_eq_zero i t)),
    fun hji ↦ ?_⟩
  have hsum := h.class_sum_eq_one hji
  obtain ⟨t, -, ht0⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by omega : ∑ t : Fin c, M j (finProdFinEquiv (t, i)) ≠ 0)
  exact ⟨t, (h.entry_zero_or_one j (finProdFinEquiv (t, i))).resolve_left ht0⟩

/-- When `1 ≤ v`, partitioning `Finset.univ.erase 0` yields `v - 1 = c * k`. -/
theorem IsNearResolvableDesign.sub_one_eq_mul {v b r k c : ℕ}
    {M : Matrix (Fin v) (Fin (c * v)) ℕ} (h : IsNearResolvableDesign v b r k c M) (hv : 1 ≤ v) :
    v - 1 = c * k := by
  let i₀ : Fin v := ⟨0, by omega⟩
  have hcard := congrArg Finset.card (h.biUnion_nearResolvableBlock_eq_erase i₀)
  rw [Finset.card_biUnion (fun t₁ _ t₂ _ ht ↦ h.disjoint_nearResolvableBlock i₀ ht),
    Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin] at hcard
  have hsum : ∑ t : Fin c, (nearResolvableBlock M (finProdFinEquiv (t, i₀))).card = c * k := by
    simp [h.card_nearResolvableBlock_eq]
  omega

/-- When `1 ≤ v`, the replication number satisfies `v - 1 = r`. -/
theorem IsNearResolvableDesign.sub_one_eq_replication {v b r k c : ℕ}
    {M : Matrix (Fin v) (Fin (c * v)) ℕ} (h : IsNearResolvableDesign v b r k c M) (hv : 1 ≤ v) :
    v - 1 = r := by rw [h.sub_one_eq_mul hv, h.replication_eq]

/-- Combined parameter identity `v - 1 = c * k ∧ v - 1 = r` when `1 ≤ v`. -/
theorem IsNearResolvableDesign.sub_one_eq_mul_and_replication {v b r k c : ℕ}
    {M : Matrix (Fin v) (Fin (c * v)) ℕ} (h : IsNearResolvableDesign v b r k c M) (hv : 1 ≤ v) :
    v - 1 = c * k ∧ v - 1 = r := ⟨h.sub_one_eq_mul hv, h.sub_one_eq_replication hv⟩

/-- Every `2`-subset `T ⊆ Fin v` lies in the block supports of `k - 1` columns. -/
theorem IsNearResolvableDesign.card_filter_subset_nearResolvableBlock {v b r k c : ℕ}
    {M : Matrix (Fin v) (Fin (c * v)) ℕ} (h : IsNearResolvableDesign v b r k c M)
    {T : Finset (Fin v)} (hT : T.card = 2) :
    (Finset.univ.filter fun q : Fin (c * v) ↦ T ⊆ nearResolvableBlock M q).card = k - 1 := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hT; rw [← h.row_dotProduct_eq hxy]
  have hterm : ∀ q : Fin (c * v),
      M x q * M y q = if {x, y} ⊆ nearResolvableBlock M q then 1 else 0 := fun q ↦ by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_nearResolvableBlock_iff]
    rcases h.entry_zero_or_one x q with hx | hx
    · simp [hx]
    · rcases h.entry_zero_or_one y q with hy | hy <;> simp [hx, hy]
  rw [Finset.sum_congr rfl fun q _ ↦ hterm q, Finset.sum_boole, Nat.cast_id]

/-- When `k = 2`, the column-to-block map `nearResolvableBlock M` is injective. -/
theorem IsNearResolvableDesign.injective_nearResolvableBlock_of_eq_two {v b r c : ℕ}
    {M : Matrix (Fin v) (Fin (c * v)) ℕ} (h : IsNearResolvableDesign v b r 2 c M) :
    Function.Injective (nearResolvableBlock M) := by
  intro q₁ q₂ heq
  have hc1 := h.card_filter_subset_nearResolvableBlock (h.card_nearResolvableBlock_eq q₁)
  exact Finset.card_le_one.mp (by omega : (Finset.univ.filter
      fun q : Fin (c * v) ↦ nearResolvableBlock M q₁ ⊆ nearResolvableBlock M q).card ≤ 1) q₁
    (Finset.mem_filter.mpr ⟨Finset.mem_univ q₁, Finset.Subset.rfl⟩) q₂
    (Finset.mem_filter.mpr ⟨Finset.mem_univ q₂, heq.subset⟩)

/-- When `2 ≤ k` and `nearResolvableBlock M` is injective, the family of block supports
`Finset.univ.image (nearResolvableBlock M)` is a `(v, k, k - 1)`-BIBD on `Fin v`. -/
theorem IsNearResolvableDesign.isBIBD_image_nearResolvableBlock {v b r k c : ℕ}
    {M : Matrix (Fin v) (Fin (c * v)) ℕ} (h : IsNearResolvableDesign v b r k c M) (hk : 2 ≤ k)
    (hinj : Function.Injective (nearResolvableBlock M)) :
    (Finset.univ.image (nearResolvableBlock M)).IsBIBD v k (k - 1) := by
  rw [Finset.isBIBD_iff]
  refine ⟨Fintype.card_fin v, by omega, ?_, fun T hT ↦ ?_⟩
  · rintro β hβ; rcases Finset.mem_image.mp hβ with ⟨q, -, rfl⟩
    exact h.card_nearResolvableBlock_eq q
  · rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
    exact h.card_filter_subset_nearResolvableBlock hT

/-- Every near-resolvable design with `k = 2` induces a `(v, 2, 1)`-BIBD on `Fin v`. -/
theorem IsNearResolvableDesign.isBIBD_image_nearResolvableBlock_of_eq_two {v b r c : ℕ}
    {M : Matrix (Fin v) (Fin (c * v)) ℕ} (h : IsNearResolvableDesign v b r 2 c M) :
    (Finset.univ.image (nearResolvableBlock M)).IsBIBD v 2 1 :=
  h.isBIBD_image_nearResolvableBlock le_rfl h.injective_nearResolvableBlock_of_eq_two

/-- Every block in `Finset.univ.image (nearResolvableBlock M)` has `pointCount` equal to `k`. -/
lemma IsNearResolvableDesign.pointCount_image_nearResolvableBlock {v b r k c : ℕ}
    {M : Matrix (Fin v) (Fin (c * v)) ℕ} (h : IsNearResolvableDesign v b r k c M)
    (β : Finset.univ.image (nearResolvableBlock M)) : Configuration.pointCount (Fin v) β = k := by
  rcases Finset.mem_image.mp β.property with ⟨q, -, hq⟩
  rw [Finset.pointCount_blockSubtype, ← hq]; exact h.card_nearResolvableBlock_eq q

/-- When `nearResolvableBlock M` is injective, distinct points have `pairLineCount = k - 1`. -/
lemma IsNearResolvableDesign.pairLineCount_image_nearResolvableBlock {v b r k c : ℕ}
    {M : Matrix (Fin v) (Fin (c * v)) ℕ} (h : IsNearResolvableDesign v b r k c M)
    (hinj : Function.Injective (nearResolvableBlock M)) {p₁ p₂ : Fin v} (hne : p₁ ≠ p₂) :
    Configuration.pairLineCount (Finset.univ.image (nearResolvableBlock M)) p₁ p₂ = k - 1 := by
  rw [Finset.pairLineCount_blockSubtype_eq_card_filter, Finset.filter_image,
    Finset.card_image_of_injective _ hinj]
  exact h.card_filter_subset_nearResolvableBlock (Finset.card_pair hne)

/-- When `nearResolvableBlock M` is injective, its image forms a `(k, k - 1)`-block design. -/
theorem IsNearResolvableDesign.isBlockDesign_image_nearResolvableBlock {v b r k c : ℕ}
    {M : Matrix (Fin v) (Fin (c * v)) ℕ} (h : IsNearResolvableDesign v b r k c M)
    (hinj : Function.Injective (nearResolvableBlock M)) :
    Configuration.IsBlockDesign (Fin v) (Finset.univ.image (nearResolvableBlock M)) k (k - 1) :=
  { pointCount_eq := h.pointCount_image_nearResolvableBlock
    pairLineCount_eq := h.pairLineCount_image_nearResolvableBlock hinj }

/-- Every near-resolvable design with `k = 2` induces a `(2, 1)`-block design on `Fin v`. -/
theorem IsNearResolvableDesign.isBlockDesign_image_nearResolvableBlock_of_eq_two {v b r c : ℕ}
    {M : Matrix (Fin v) (Fin (c * v)) ℕ} (h : IsNearResolvableDesign v b r 2 c M) :
    Configuration.IsBlockDesign (Fin v) (Finset.univ.image (nearResolvableBlock M)) 2 1 :=
  h.isBlockDesign_image_nearResolvableBlock h.injective_nearResolvableBlock_of_eq_two

/-- Every near-resolvable design with `k = 2` induces a Steiner `2`-design of block size `2`. -/
theorem IsNearResolvableDesign.isSteinerTwoDesign_image_nearResolvableBlock_of_eq_two {v b r c : ℕ}
    {M : Matrix (Fin v) (Fin (c * v)) ℕ} (h : IsNearResolvableDesign v b r 2 c M) :
    Configuration.IsSteinerTwoDesign (Fin v) (Finset.univ.image (nearResolvableBlock M)) 2 :=
  { h.isBlockDesign_image_nearResolvableBlock_of_eq_two with two_le := le_rfl }

/-- The real Gram matrix `(M.map Nat.cast) * (M.map Nat.cast)ᵀ` has diagonal `r` and off-diagonal
`k - 1`. -/
theorem IsNearResolvableDesign.mul_transpose_apply {v b r k c : ℕ}
    {M : Matrix (Fin v) (Fin (c * v)) ℕ} (h : IsNearResolvableDesign v b r k c M) (i j : Fin v) :
    ((M.map (Nat.cast : ℕ → ℝ)) * (M.map (Nat.cast : ℕ → ℝ))ᵀ) i j =
      if i = j then (r : ℝ) else (k : ℝ) - 1 := by
  rw [Matrix.mul_apply]; by_cases hij : i = j
  · subst hij; rw [ite_eq_left_iff.mpr fun hc ↦ False.elim (hc rfl)]
    have hsq : ∀ q : Fin (c * v),
        (M.map (Nat.cast : ℕ → ℝ)) i q * ((M.map (Nat.cast : ℕ → ℝ))ᵀ) q i = (M i q : ℝ) := by
      intro q; simp only [map_apply, transpose_apply]
      rcases h.entry_zero_or_one i q with h0 | h0 <;> simp [h0]
    rw [Finset.sum_congr rfl fun q _ ↦ hsq q, ← Nat.cast_sum, h.row_sum_eq i]
  · rw [ite_eq_right_iff.mpr fun hc ↦ False.elim (hij hc)]
    have hprod : ∀ q : Fin (c * v),
        (M.map (Nat.cast : ℕ → ℝ)) i q * ((M.map (Nat.cast : ℕ → ℝ))ᵀ) q j =
          ((M i q * M j q : ℕ) : ℝ) := fun q ↦ by simp [map_apply, transpose_apply]
    rw [Finset.sum_congr rfl fun q _ ↦ hprod q, ← Nat.cast_sum, h.row_dotProduct_eq hij,
      Nat.cast_sub h.one_le_block_size, Nat.cast_one]

/-- If `k - 1 < r` in a near-resolvable design `M`, the real Gram matrix has non-zero `det`. -/
theorem IsNearResolvableDesign.det_mul_transpose_ne_zero {v b r k c : ℕ}
    {M : Matrix (Fin v) (Fin (c * v)) ℕ} (h : IsNearResolvableDesign v b r k c M)
    (hrk : k - 1 < r) :
    ((M.map (Nat.cast : ℕ → ℝ)) * (M.map (Nat.cast : ℕ → ℝ))ᵀ).det ≠ 0 := by
  let A : Matrix (Fin v) (Fin v) ℝ := (M.map (Nat.cast : ℕ → ℝ)) * (M.map (Nat.cast : ℕ → ℝ))ᵀ
  suffices hinj : Function.Injective A.mulVecLin from
    IsUnit.ne_zero
      ((Matrix.isUnit_iff_isUnit_det A).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj))
  rw [injective_iff_map_eq_zero]; intro x hx; by_contra hx0
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin v, x i₀ ≠ 0 := Function.ne_iff.mp hx0
  have hquad : x ⬝ᵥ (A *ᵥ x) = ((r : ℝ) - ((k : ℝ) - 1)) * (∑ i : Fin v, x i ^ 2) +
      ((k : ℝ) - 1) * (∑ i : Fin v, x i) ^ 2 := by
    simp only [dotProduct, mulVec, A, h.mul_transpose_apply]
    have hterm : ∀ i : Fin v,
        x i * (∑ j : Fin v, (if i = j then (r : ℝ) else (k : ℝ) - 1) * x j) =
          ((r : ℝ) - ((k : ℝ) - 1)) * x i ^ 2 + ((k : ℝ) - 1) * (x i * ∑ j : Fin v, x j) := by
      intro i; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have herase : ∀ j ∈ Finset.univ.erase i,
          (if i = j then (r : ℝ) else (k : ℝ) - 1) * x j = ((k : ℝ) - 1) * x j := fun j hj ↦ by
        simp [(Finset.ne_of_mem_erase hj).symm]
      rw [Finset.sum_congr rfl herase, ← Finset.mul_sum]; simp only [↓reduceIte]
      rw [(Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)).symm]; ring
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.sum_mul, sq]
  have hzero : x ⬝ᵥ (A *ᵥ x) = 0 := by have hx' : A *ᵥ x = 0 := hx; rw [hx', dotProduct_zero]
  have hcast_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub h.one_le_block_size, Nat.cast_one]
  have hdiff_pos : 0 < (r : ℝ) - ((k : ℝ) - 1) := sub_pos.mpr (hcast_sub ▸ Nat.cast_lt.mpr hrk)
  have hsq_pos : 0 < ∑ i : Fin v, x i ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg (x i)) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  have hnonneg : 0 ≤ ((k : ℝ) - 1) * (∑ i : Fin v, x i) ^ 2 :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast h.one_le_block_size)) (sq_nonneg _)
  linarith [mul_pos hdiff_pos hsq_pos]

/-- If `k - 1 < r` in a near-resolvable design `M`, `(M.map (Nat.cast : ℕ → ℝ)).rank = v`. -/
theorem IsNearResolvableDesign.rank_map_cast_eq {v b r k c : ℕ}
    {M : Matrix (Fin v) (Fin (c * v)) ℕ} (h : IsNearResolvableDesign v b r k c M)
    (hrk : k - 1 < r) : (M.map (Nat.cast : ℕ → ℝ)).rank = v := by
  have hgram_rank : ((M.map (Nat.cast : ℕ → ℝ)) * (M.map (Nat.cast : ℕ → ℝ))ᵀ).rank = v := by
    simpa using Matrix.rank_of_det_ne_zero (h.det_mul_transpose_ne_zero hrk)
  have hle₁ := Matrix.rank_mul_le_left (M.map (Nat.cast : ℕ → ℝ)) (M.map (Nat.cast : ℕ → ℝ))ᵀ
  have hle₂ : (M.map (Nat.cast : ℕ → ℝ)).rank ≤ v := by
    simpa using Matrix.rank_le_card_height (M.map (Nat.cast : ℕ → ℝ))
  omega

/-- Fisher's inequality `v ≤ b` for a near-resolvable design when `k - 1 < r`. -/
theorem IsNearResolvableDesign.num_points_le_num_blocks {v b r k c : ℕ}
    {M : Matrix (Fin v) (Fin (c * v)) ℕ} (h : IsNearResolvableDesign v b r k c M)
    (hrk : k - 1 < r) : v ≤ b := by
  rw [← h.rank_map_cast_eq hrk, h.num_blocks_eq]
  simpa using Matrix.rank_le_card_width (M.map (Nat.cast : ℕ → ℝ))
end NearResolvableProperties

section ConferenceOrthogonality
/-- For a symmetric generalized conference matrix `C`, `(Cᴴ) i j = star (C i j)`. -/
theorem IsGeneralizedConferenceMatrix.conjTranspose_apply_eq_star {n : ℕ} {G : Finset ℂ} {μ : ℕ}
    {C : Matrix (Fin n) (Fin n) ℂ} (hC : IsGeneralizedConferenceMatrix G μ C) (i j : Fin n) :
    (Cᴴ) i j = star (C i j) := by rw [conjTranspose_apply, hC.isSymm.apply j i]

/-- If `2 ≤ n` and `G` is closed under `(a, b) ↦ a * star b`, then `n - 2 = μ * G.card`. -/
theorem IsGeneralizedConferenceMatrix.sub_two_eq_mul_card {n : ℕ} {G : Finset ℂ} {μ : ℕ}
    {C : Matrix (Fin n) (Fin n) ℂ} (hC : IsGeneralizedConferenceMatrix G μ C) (hn : 2 ≤ n)
    (hG_div : ∀ a ∈ G, ∀ b ∈ G, a * star b ∈ G) : n - 2 = μ * G.card := by
  let i : Fin n := ⟨0, by omega⟩; let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  let S : Finset (Fin n) := (Finset.univ.erase i).erase j
  have hScard : S.card = n - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  have hmaps : Set.MapsTo (fun x : Fin n ↦ C i x * star (C j x)) S G := fun x hx ↦
    hG_div (C i x) (hC.offDiag_mem (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1.symm)
      (C j x) (hC.offDiag_mem (Finset.mem_erase.mp hx).1.symm)
  have hfib : ∀ g ∈ G,
      (Finset.filter (fun x : Fin n ↦ C i x * star (C j x) = g) S).card = μ := fun g hg ↦ by
    have hfilter : Finset.filter (fun x : Fin n ↦ C i x * star (C j x) = g) S =
        Finset.filter (fun x : Fin n ↦ x ≠ i ∧ x ≠ j ∧ C i x * star (C j x) = g) Finset.univ := by
      ext x; simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
    rw [hfilter, hC.card_filter_eq hij hg]
  rw [← hScard, Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib,
    Finset.sum_const, smul_eq_mul, mul_comm]

/-- Right Hermitian orthogonality `C * Cᴴ = ((n - 1 : ℕ) : ℂ) • 1`. -/
theorem IsGeneralizedConferenceMatrix.mul_conjTranspose_eq_smul_one {n : ℕ} {G : Finset ℂ} {μ : ℕ}
    {C : Matrix (Fin n) (Fin n) ℂ} (hC : IsGeneralizedConferenceMatrix G μ C)
    (hG_sum : ∑ g ∈ G, g = 0) (hG_norm : ∀ g ∈ G, g * star g = 1)
    (hG_div : ∀ a ∈ G, ∀ b ∈ G, a * star b ∈ G) :
    C * Cᴴ = ((n - 1 : ℕ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_ite, smul_zero, smul_eq_mul,
    mul_one]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ i), hC.diag_eq_zero i, zero_mul, add_zero]
    have h1 : ∀ x ∈ Finset.univ.erase i, C i x * (Cᴴ) x i = (1 : ℂ) := fun x hx ↦ by
      rw [conjTranspose_apply]
      exact hG_norm (C i x) (hC.offDiag_mem (Finset.ne_of_mem_erase hx).symm)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hij h)]
    let S : Finset (Fin n) := Finset.filter (fun x : Fin n ↦ x ≠ i ∧ x ≠ j) Finset.univ
    have hsum_eq : ∑ x : Fin n, C i x * (Cᴴ) x j = ∑ x ∈ S, C i x * star (C j x) := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · exact Finset.sum_congr rfl fun x _ ↦ by rw [conjTranspose_apply]
      · intro x _ hxS
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hxS
        rcases hxS with rfl | rfl <;> [rw [hC.diag_eq_zero x, zero_mul];
          rw [conjTranspose_apply, hC.diag_eq_zero x, star_zero, mul_zero]]
    have hmaps : ∀ x ∈ S, C i x * star (C j x) ∈ G := fun x hx ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact hG_div (C i x) (hC.offDiag_mem hx.1.symm) (C j x) (hC.offDiag_mem hx.2.symm)
    rw [hsum_eq, ← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ g ∈ G,
        (∑ x ∈ Finset.filter (fun x ↦ C i x * star (C j x) = g) S, C i x * star (C j x)) =
          (μ : ℂ) * g := fun g hg ↦ by
      rw [Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2, Finset.sum_const,
        nsmul_eq_mul]
      congr 2
      have hfilter : Finset.filter (fun x ↦ C i x * star (C j x) = g) S =
          Finset.filter (fun x : Fin n ↦ x ≠ i ∧ x ≠ j ∧ C i x * star (C j x) = g) Finset.univ := by
        ext x; simp [S, and_assoc]
      rw [hfilter, hC.card_filter_eq hij hg]
    rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum, hG_sum, mul_zero]

/-- Left Hermitian orthogonality `Cᴴ * C = ((n - 1 : ℕ) : ℂ) • 1`. -/
theorem IsGeneralizedConferenceMatrix.conjTranspose_mul_eq_smul_one {n : ℕ} {G : Finset ℂ} {μ : ℕ}
    {C : Matrix (Fin n) (Fin n) ℂ} (hC : IsGeneralizedConferenceMatrix G μ C)
    (hG_sum : ∑ g ∈ G, g = 0) (hG_norm : ∀ g ∈ G, g * star g = 1)
    (hG_div : ∀ a ∈ G, ∀ b ∈ G, a * star b ∈ G) :
    Cᴴ * C = ((n - 1 : ℕ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have hmul := hC.mul_conjTranspose_eq_smul_one hG_sum hG_norm hG_div
  ext i j; have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ star (M i j)) hmul
  simp only [Matrix.mul_apply, star_sum, star_mul', star_star, hC.conjTranspose_apply_eq_star,
    mul_comm (star (C i _)), Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hij ⊢
  rw [hij]; by_cases h : i = j <;> simp [h]

/-- Every symmetric generalized conference matrix `C` of order `2 ≤ n` over a zero-sum,
unit-modulus, ratio-closed finite subset `G ⊂ ℂ` has full rank `C.rank = n`. -/
theorem IsGeneralizedConferenceMatrix.rank_eq {n : ℕ} {G : Finset ℂ} {μ : ℕ}
    {C : Matrix (Fin n) (Fin n) ℂ} (hC : IsGeneralizedConferenceMatrix G μ C) (hn : 2 ≤ n)
    (hG_sum : ∑ g ∈ G, g = 0) (hG_norm : ∀ g ∈ G, g * star g = 1)
    (hG_div : ∀ a ∈ G, ∀ b ∈ G, a * star b ∈ G) : C.rank = n := by
  have hdet_prod : (C * Cᴴ).det ≠ 0 := by
    rw [hC.mul_conjTranspose_eq_smul_one hG_sum hG_norm hG_div, det_smul, det_one, mul_one,
      Fintype.card_fin]
    exact pow_ne_zero n (by exact_mod_cast (by omega : n - 1 ≠ 0))
  have hdet : C.det ≠ 0 := fun h0 ↦ hdet_prod (by rw [det_mul, h0, zero_mul])
  simpa using Matrix.rank_of_det_ne_zero hdet
end ConferenceOrthogonality

section CoreConstructionAndPaley
private lemma sum_eq_card_filter_eq_one {α : Type*} [Fintype α] {f : α → ℕ}
    (hf : ∀ x, f x = 0 ∨ f x = 1) : ∑ x : α, f x = (Finset.univ.filter fun x ↦ f x = 1).card := by
  have hterm : ∀ x : α, f x = if f x = 1 then 1 else 0 := fun x ↦ by
    rcases hf x with h | h <;> simp [h]
  rw [Finset.sum_congr rfl fun x _ ↦ hterm x, Finset.sum_boole, Nat.cast_id]

/-- In `conferenceCoreMatrix e C` over a unit-modulus set `G`, diagonal class entries vanish. -/
theorem IsGeneralizedConferenceMatrix.conferenceCoreMatrix_class_diag_eq_zero {v c k : ℕ}
    {G : Finset ℂ} (e : Fin c ≃ G) {C : Matrix (Fin (v + 1)) (Fin (v + 1)) ℂ}
    (hC : IsGeneralizedConferenceMatrix G k C) (hG_norm : ∀ g ∈ G, g * star g = 1)
    (i : Fin v) (t : Fin c) : conferenceCoreMatrix e C i (finProdFinEquiv (t, i)) = 0 := by
  have h0G : (0 : ℂ) ∉ G := fun h0 ↦ by have := hG_norm 0 h0; norm_num at this
  rcases conferenceCoreMatrix_zero_or_one e C i (finProdFinEquiv (t, i)) with h0 | h1
  · exact h0
  · rw [conferenceCoreMatrix_eq_one_iff, Equiv.symm_apply_apply, hC.diag_eq_zero i.succ] at h1
    exact absurd (h1 ▸ (e t).property) h0G

/-- Every off-diagonal point `j ≠ i` appears in one block `(t, i)` of the `i`-th class. -/
theorem IsGeneralizedConferenceMatrix.conferenceCoreMatrix_class_sum_eq_one {v c k : ℕ}
    {G : Finset ℂ} (e : Fin c ≃ G) {C : Matrix (Fin (v + 1)) (Fin (v + 1)) ℂ}
    (hC : IsGeneralizedConferenceMatrix G k C) {i j : Fin v} (hji : j ≠ i) :
    ∑ t : Fin c, conferenceCoreMatrix e C j (finProdFinEquiv (t, i)) = 1 := by
  rw [sum_eq_card_filter_eq_one fun t ↦ conferenceCoreMatrix_zero_or_one e C j _]
  let t₀ : Fin c := e.symm ⟨C j.succ i.succ, hC.offDiag_mem (Fin.succ_inj.ne.mpr hji)⟩
  have hfilt : Finset.univ.filter
      (fun t : Fin c ↦ conferenceCoreMatrix e C j (finProdFinEquiv (t, i)) = 1) = {t₀} := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, conferenceCoreMatrix_eq_one_iff,
      Equiv.symm_apply_apply, Finset.mem_singleton]
    exact ⟨fun h ↦ (Equiv.eq_symm_apply e).mpr (Subtype.ext h.symm), fun h ↦ by subst h; simp [t₀]⟩
  rw [hfilt, Finset.card_singleton]

/-- Every column of `conferenceCoreMatrix e C` for a normalized `GC(G; k)` sums to `k`. -/
theorem IsGeneralizedConferenceMatrix.conferenceCoreMatrix_col_sum_eq {v c k : ℕ}
    {G : Finset ℂ} (e : Fin c ≃ G) {C : Matrix (Fin (v + 1)) (Fin (v + 1)) ℂ}
    (hC : IsGeneralizedConferenceMatrix G k C) (hnorm0 : ∀ i : Fin v, C 0 i.succ = 1)
    (hG_norm : ∀ g ∈ G, g * star g = 1) (hG_div : ∀ a ∈ G, ∀ b ∈ G, a * star b ∈ G)
    (q : Fin (c * v)) : ∑ i : Fin v, conferenceCoreMatrix e C i q = k := by
  let t := (finProdFinEquiv.symm q).1; let m := (finProdFinEquiv.symm q).2
  let g : ℂ := (e t).val; have hg : g ∈ G := (e t).property
  have h1G : (1 : ℂ) ∈ G := hG_norm g hg ▸ hG_div g hg g hg
  have hsg : star g ∈ G := by simpa using hG_div 1 h1G g hg
  have h0G : (0 : ℂ) ∉ G := fun h0 ↦ by have := hG_norm 0 h0; norm_num at this
  rw [sum_eq_card_filter_eq_one fun i ↦ conferenceCoreMatrix_zero_or_one e C i q,
    ← hC.card_filter_eq (Fin.succ_ne_zero m).symm hsg]
  refine Finset.card_bij (fun i _ ↦ i.succ) ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_filter] at hi ⊢
    have hci : C i.succ m.succ = g := (conferenceCoreMatrix_eq_one_iff e C i q).mp hi.2
    have him : i ≠ m := fun h ↦ h0G (by
      have hzero : g = 0 := hci.symm.trans (h ▸ hC.diag_eq_zero m.succ)
      exact hzero ▸ hg)
    refine ⟨Finset.mem_univ _, Fin.succ_ne_zero i, Fin.succ_inj.ne.mpr him, ?_⟩
    rw [hnorm0 i, one_mul]; exact congrArg star ((hC.isSymm.apply i.succ m.succ).trans hci)
  · intro _ _ _ _ h12; exact Fin.succ_inj.mp h12
  · intro x hx; rw [Finset.mem_filter] at hx
    rcases Fin.exists_succ_eq.mpr hx.2.1 with ⟨i, rfl⟩
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, rfl⟩
    rw [conferenceCoreMatrix_eq_one_iff]; apply star_injective
    have hx' := hx.2.2.2; rw [hnorm0 i, one_mul] at hx'
    exact (congrArg star (hC.isSymm.apply m.succ i.succ)).trans hx'

/-- Distinct rows `i ≠ j` of `conferenceCoreMatrix e C` have inner product `k - 1`. -/
theorem IsGeneralizedConferenceMatrix.conferenceCoreMatrix_row_dotProduct_eq {v c k : ℕ}
    {G : Finset ℂ} (e : Fin c ≃ G) {C : Matrix (Fin (v + 1)) (Fin (v + 1)) ℂ}
    (hC : IsGeneralizedConferenceMatrix G k C) (hnorm0 : ∀ i : Fin v, C 0 i.succ = 1)
    (hG_norm : ∀ g ∈ G, g * star g = 1) {i j : Fin v} (hij : i ≠ j) :
    ∑ q : Fin (c * v), conferenceCoreMatrix e C i q * conferenceCoreMatrix e C j q = k - 1 := by
  have h1G : (1 : ℂ) ∈ G := hnorm0 i ▸ hC.offDiag_mem (Fin.succ_ne_zero i).symm
  have h0G : (0 : ℂ) ∉ G := fun h0 ↦ by have := hG_norm 0 h0; norm_num at this
  have hprod01 : ∀ q : Fin (c * v),
      conferenceCoreMatrix e C i q * conferenceCoreMatrix e C j q = 0 ∨
      conferenceCoreMatrix e C i q * conferenceCoreMatrix e C j q = 1 := fun q ↦ by
    rcases conferenceCoreMatrix_zero_or_one e C i q with hi | hi
    · exact Or.inl (by rw [hi, zero_mul])
    · rcases conferenceCoreMatrix_zero_or_one e C j q with hj | hj
      · exact Or.inl (by rw [hj, mul_zero])
      · exact Or.inr (by rw [hi, hj, mul_one])
  rw [sum_eq_card_filter_eq_one hprod01]
  let S0 : Finset (Fin (v + 1)) := Finset.filter
    (fun x : Fin (v + 1) ↦ x ≠ i.succ ∧ x ≠ j.succ ∧ C i.succ x * star (C j.succ x) = 1)
    Finset.univ
  have h0_mem : (0 : Fin (v + 1)) ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ 0,
    (Fin.succ_ne_zero i).symm, (Fin.succ_ne_zero j).symm, by
      rw [(hC.isSymm.apply 0 i.succ).trans (hnorm0 i),
        (hC.isSymm.apply 0 j.succ).trans (hnorm0 j)]; norm_num⟩
  have herase_card : (S0.erase 0).card = k - 1 := by
    rw [Finset.card_erase_of_mem h0_mem, hC.card_filter_eq (Fin.succ_inj.ne.mpr hij) h1G]
  rw [← herase_card]; refine Finset.card_bij (fun q _ ↦ (finProdFinEquiv.symm q).2.succ) ?_ ?_ ?_
  · intro q hq; rw [Finset.mem_filter, mul_eq_one] at hq
    have hci := (conferenceCoreMatrix_eq_one_iff e C i q).mp hq.2.1
    have hcj := (conferenceCoreMatrix_eq_one_iff e C j q).mp hq.2.2
    let m := (finProdFinEquiv.symm q).2
    have hmi : m.succ ≠ i.succ := fun h ↦ h0G (by
      have hzero : (e (finProdFinEquiv.symm q).1).val = 0 := hci.symm.trans (h ▸ hC.diag_eq_zero _)
      exact hzero ▸ (e (finProdFinEquiv.symm q).1).property)
    have hmj : m.succ ≠ j.succ := fun h ↦ h0G (by
      have hzero : (e (finProdFinEquiv.symm q).1).val = 0 := hcj.symm.trans (h ▸ hC.diag_eq_zero _)
      exact hzero ▸ (e (finProdFinEquiv.symm q).1).property)
    exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero m, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hmi, hmj, by rw [hci, hcj]; exact hG_norm _ (e _).property⟩⟩
  · intro q₁ hq₁ q₂ hq₂ hm; rw [Finset.mem_filter, mul_eq_one] at hq₁ hq₂
    have hci₁ := (conferenceCoreMatrix_eq_one_iff e C i q₁).mp hq₁.2.1
    have hci₂ := (conferenceCoreMatrix_eq_one_iff e C i q₂).mp hq₂.2.1
    have hm_eq : (finProdFinEquiv.symm q₁).2 = (finProdFinEquiv.symm q₂).2 := Fin.succ_inj.mp hm
    exact finProdFinEquiv.symm.injective (Prod.ext
      (e.injective (Subtype.ext (by rw [← hci₁, ← hci₂, hm_eq]))) hm_eq)
  · intro x hx; rw [Finset.mem_erase] at hx
    rcases Fin.exists_succ_eq.mpr hx.1 with ⟨m, rfl⟩; have hx' := (Finset.mem_filter.mp hx.2).2
    have hmem_i : C i.succ m.succ ∈ G := hC.offDiag_mem hx'.1.symm
    have hmem_j : C j.succ m.succ ∈ G := hC.offDiag_mem hx'.2.1.symm
    have heq_ij : C i.succ m.succ = C j.succ m.succ := by
      calc C i.succ m.succ
        _ = C i.succ m.succ * (C j.succ m.succ * star (C j.succ m.succ)) := by
            rw [hG_norm _ hmem_j, mul_one]
        _ = (C i.succ m.succ * star (C j.succ m.succ)) * C j.succ m.succ := by ring
        _ = C j.succ m.succ := by rw [hx'.2.2, one_mul]
    let t : Fin c := e.symm ⟨C i.succ m.succ, hmem_i⟩
    refine ⟨finProdFinEquiv (t, m),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_eq_one.mpr ⟨?_, ?_⟩⟩,
      by simp⟩
    · rw [conferenceCoreMatrix_eq_one_iff, Equiv.symm_apply_apply]; simp [t]
    · rw [conferenceCoreMatrix_eq_one_iff, Equiv.symm_apply_apply, ← heq_ij]; simp [t]

/-- **Normalized conference core theorem**: for `1 ≤ v`, `1 ≤ k`, unit-modulus ratio-closed `G`,
`e : Fin c ≃ G`, and normalized `hC : IsGeneralizedConferenceMatrix G k C`, `conferenceCoreMatrix`
satisfies `IsNearResolvableDesign v (c * v) (v - 1) k c`. -/
theorem IsGeneralizedConferenceMatrix.isNearResolvableDesign_conferenceCoreMatrix {v c k : ℕ}
    {G : Finset ℂ} (e : Fin c ≃ G) {C : Matrix (Fin (v + 1)) (Fin (v + 1)) ℂ}
    (hC : IsGeneralizedConferenceMatrix G k C) (hv : 1 ≤ v) (hk : 1 ≤ k)
    (hnorm0 : ∀ i : Fin v, C 0 i.succ = 1) (hG_norm : ∀ g ∈ G, g * star g = 1)
    (hG_div : ∀ a ∈ G, ∀ b ∈ G, a * star b ∈ G) :
    IsNearResolvableDesign v (c * v) (v - 1) k c (conferenceCoreMatrix e C) := by
  have hcardG : G.card = c := by rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fin]
  have hr : v - 1 = c * k := by
    have hsub := hC.sub_two_eq_mul_card (by omega) hG_div; rw [hcardG, mul_comm] at hsub; omega
  rw [isNearResolvableDesign_iff]; refine ⟨hk, rfl, hr, conferenceCoreMatrix_zero_or_one e C,
    hC.conferenceCoreMatrix_col_sum_eq e hnorm0 hG_norm hG_div, ?_,
    fun i j hij ↦ hC.conferenceCoreMatrix_row_dotProduct_eq e hnorm0 hG_norm hij,
    fun i ↦ ⟨hC.conferenceCoreMatrix_class_diag_eq_zero e hG_norm i,
      fun j hji ↦ hC.conferenceCoreMatrix_class_sum_eq_one e hji⟩⟩
  intro i; rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type_right,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hdiag : ∑ t : Fin c, conferenceCoreMatrix e C i (finProdFinEquiv (t, i)) = 0 :=
    Finset.sum_eq_zero fun t _ ↦ hC.conferenceCoreMatrix_class_diag_eq_zero e hG_norm i t
  have hoff : ∀ m ∈ Finset.univ.erase i,
      ∑ t : Fin c, conferenceCoreMatrix e C i (finProdFinEquiv (t, m)) = 1 :=
    fun m hm ↦ hC.conferenceCoreMatrix_class_sum_eq_one e (Finset.ne_of_mem_erase hm).symm
  rw [hdiag, zero_add, Finset.sum_congr rfl hoff, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one]

/-- The two-element finite subset `{1, -1} ⊂ ℂ` of complex signs. -/
def signPairFinset : Finset ℂ := ({1, -1} : Finset ℤ).map ⟨Int.cast, Int.cast_injective⟩

/-- Definitional unfolding of `Matrix.signPairFinset`. -/
lemma signPairFinset_def :
    signPairFinset = ({1, -1} : Finset ℤ).map ⟨Int.cast, Int.cast_injective⟩ := rfl

/-- A complex number `g` lies in `Matrix.signPairFinset` iff `g = 1` or `g = -1`. -/
@[simp, grind =] lemma mem_signPairFinset {g : ℂ} : g ∈ signPairFinset ↔ g = 1 ∨ g = -1 := by
  simp only [signPairFinset, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
    Function.Embedding.coeFn_mk]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, rfl | rfl, rfl⟩ <;> [exact Or.inl Int.cast_one; exact Or.inr (by norm_num)]
  · rintro (rfl | rfl) <;> [exact ⟨1, Or.inl rfl, Int.cast_one⟩;
      exact ⟨-1, Or.inr rfl, by norm_num⟩]

/-- Canonical equivalence enumerating `signPairFinset` by `0 ↦ 1` and `1 ↦ -1`. -/
noncomputable def signPairEquiv : Fin 2 ≃ signPairFinset where
  toFun t := if t = 0 then ⟨1, mem_signPairFinset.mpr (Or.inl rfl)⟩
    else ⟨-1, mem_signPairFinset.mpr (Or.inr rfl)⟩
  invFun g := by classical exact if g.val = 1 then 0 else 1
  left_inv t := by classical fin_cases t <;> norm_num
  right_inv g := by
    classical rcases mem_signPairFinset.mp g.property with hg | hg <;> [ext; ext] <;> norm_num [hg]

/-- Definitional unfolding of `Matrix.signPairEquiv` on `t : Fin 2`. -/
lemma signPairEquiv_def (t : Fin 2) : signPairEquiv t =
    if t = 0 then ⟨1, mem_signPairFinset.mpr (Or.inl rfl)⟩
    else ⟨-1, mem_signPairFinset.mpr (Or.inr rfl)⟩ := rfl

/-- `Matrix.signPairEquiv` maps `0 : Fin 2` to `1 : ℂ`. -/
@[simp, grind =] lemma signPairEquiv_zero : (signPairEquiv 0 : ℂ) = 1 := rfl

/-- `Matrix.signPairEquiv` maps `1 : Fin 2` to `-1 : ℂ`. -/
@[simp, grind =] lemma signPairEquiv_one : (signPairEquiv 1 : ℂ) = -1 := rfl

/-- The inverse of `Matrix.signPairEquiv` maps `1` to `0 : Fin 2`. -/
@[simp, grind =] lemma signPairEquiv_symm_mk_one (h : (1 : ℂ) ∈ signPairFinset) :
    signPairEquiv.symm ⟨1, h⟩ = 0 := by apply signPairEquiv.injective; ext; simp

/-- The inverse of `Matrix.signPairEquiv` maps `-1` to `1 : Fin 2`. -/
@[simp, grind =] lemma signPairEquiv_symm_mk_neg_one (h : (-1 : ℂ) ∈ signPairFinset) :
    signPairEquiv.symm ⟨-1, h⟩ = 1 := by apply signPairEquiv.injective; ext; simp

/-- `signPairFinset` has cardinality `2`. -/
theorem card_signPairFinset : signPairFinset.card = 2 := by
  rw [signPairFinset, Finset.card_map]; decide

/-- The subtype `signPairFinset` is nontrivial. -/
theorem nontrivial_signPairFinset : Nontrivial signPairFinset := by
  refine ⟨⟨1, mem_signPairFinset.mpr (Or.inl rfl)⟩, ⟨-1, mem_signPairFinset.mpr (Or.inr rfl)⟩,
    fun h ↦ ?_⟩
  have hval : (1 : ℂ) = -1 := congrArg Subtype.val h; norm_num at hval

/-- The sum of the elements of `signPairFinset` is `0`. -/
theorem sum_signPairFinset : ∑ g ∈ signPairFinset, g = 0 := by
  rw [signPairFinset, Finset.sum_map, Finset.sum_insert (by decide : (1 : ℤ) ∉ ({-1} : Finset ℤ)),
    Finset.sum_singleton]; norm_num

/-- Every element of `signPairFinset` has unit modulus `g * star g = 1`. -/
theorem mul_star_self_of_mem_signPairFinset {g : ℂ} (hg : g ∈ signPairFinset) :
    g * star g = 1 := by rcases mem_signPairFinset.mp hg with rfl | rfl <;> norm_num

/-- `signPairFinset` is closed under `(a, b) ↦ a * star b`. -/
theorem mul_star_mem_signPairFinset {a b : ℂ} (ha : a ∈ signPairFinset) (hb : b ∈ signPairFinset) :
    a * star b ∈ signPairFinset := by
  rw [mem_signPairFinset]; rcases mem_signPairFinset.mp ha with rfl | rfl <;>
    rcases mem_signPairFinset.mp hb with rfl | rfl <;> norm_num

/-- Given `[DecidableEq ℂ]`, `signPairFinset = {1, -1}`. -/
theorem signPairFinset_eq_pair [DecidableEq ℂ] : signPairFinset = {1, -1} := by
  ext g; simp [mem_signPairFinset]

/-- Integer sign entries in `{-1, 0, 1}` of the `6 × 6` symmetric Paley conference matrix. -/
def paleyConferenceSign (i j : Fin 6) : ℤ :=
  if i = j then 0 else if i.val = 0 ∨ j.val = 0 then 1
  else if (i.val + 5 - j.val) % 5 = 1 ∨ (i.val + 5 - j.val) % 5 = 4 then 1 else -1

/-- Definitional unfolding of `Matrix.paleyConferenceSign`. -/
lemma paleyConferenceSign_def (i j : Fin 6) : paleyConferenceSign i j =
    if i = j then 0 else if i.val = 0 ∨ j.val = 0 then 1
    else if (i.val + 5 - j.val) % 5 = 1 ∨ (i.val + 5 - j.val) % 5 = 4 then 1 else -1 := rfl

/-- Every diagonal entry of `Matrix.paleyConferenceSign` vanishes. -/
@[simp, grind =] lemma paleyConferenceSign_self (i : Fin 6) : paleyConferenceSign i i = 0 := by
  simp [paleyConferenceSign]

/-- The `6 × 6` symmetric Paley conference matrix over `ℂ`. -/
def paleyConferenceMatrix : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun i j ↦ (paleyConferenceSign i j : ℂ)

/-- Definitional unfolding of `Matrix.paleyConferenceMatrix`. -/
lemma paleyConferenceMatrix_def :
    paleyConferenceMatrix = Matrix.of fun i j ↦ (paleyConferenceSign i j : ℂ) := rfl

/-- Entrywise evaluation of `Matrix.paleyConferenceMatrix` as the cast of
`Matrix.paleyConferenceSign`. -/
@[simp, grind =] lemma paleyConferenceMatrix_apply (i j : Fin 6) :
    paleyConferenceMatrix i j = (paleyConferenceSign i j : ℂ) := rfl

/-- Every off-diagonal entry in row `0` of `paleyConferenceMatrix` equals `1`. -/
theorem paleyConferenceMatrix_zero_succ (i : Fin 5) : paleyConferenceMatrix 0 i.succ = 1 := by
  have hs : ∀ i : Fin 5, paleyConferenceSign 0 i.succ = 1 := by decide
  simp [paleyConferenceMatrix_apply, hs i]

/-- `paleyConferenceMatrix` satisfies `IsGeneralizedConferenceMatrix signPairFinset 2`. -/
theorem isGeneralizedConferenceMatrix_paleyConferenceMatrix :
    IsGeneralizedConferenceMatrix signPairFinset 2 paleyConferenceMatrix := by
  have hsymm : ∀ i j : Fin 6, paleyConferenceSign j i = paleyConferenceSign i j := by decide
  have hoff : ∀ i j : Fin 6, i ≠ j →
      paleyConferenceSign i j = 1 ∨ paleyConferenceSign i j = -1 := by decide
  have hpos : ∀ i j : Fin 6, i ≠ j →
      (Finset.univ.filter fun x : Fin 6 ↦
        x ≠ i ∧ x ≠ j ∧ paleyConferenceSign i x * paleyConferenceSign j x = 1).card = 2 := by
    decide
  have hneg : ∀ i j : Fin 6, i ≠ j →
      (Finset.univ.filter fun x : Fin 6 ↦
        x ≠ i ∧ x ≠ j ∧ paleyConferenceSign i x * paleyConferenceSign j x = -1).card = 2 := by
    decide
  rw [isGeneralizedConferenceMatrix_iff]; refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; simp [paleyConferenceMatrix_apply, hsymm i j]
  · intro i; simp [paleyConferenceMatrix_apply]
  · intro i j hij; rw [mem_signPairFinset, paleyConferenceMatrix_apply]
    rcases hoff i j hij with h1 | hm1
    · exact Or.inl (by simp [h1])
    · exact Or.inr (by simp [hm1])
  · intro i j hij g hg; rcases mem_signPairFinset.mp hg with rfl | rfl
    · rw [← hpos i j hij]; congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, paleyConferenceMatrix_apply,
        star_intCast]
      exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ by
        rw [← Int.cast_mul, ← Int.cast_one, Int.cast_inj]
    · rw [← hneg i j hij]; congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, paleyConferenceMatrix_apply,
        star_intCast]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
      rw [show (-1 : ℂ) = ((-1 : ℤ) : ℂ) by norm_num, ← Int.cast_mul, Int.cast_inj]

/-- Given `[DecidableEq ℂ]`, `IsGeneralizedConferenceMatrix {1, -1} 2 paleyConferenceMatrix`. -/
theorem isGeneralizedConferenceMatrix_pair_paleyConferenceMatrix [DecidableEq ℂ] :
    IsGeneralizedConferenceMatrix {1, -1} 2 paleyConferenceMatrix := by
  rw [← signPairFinset_eq_pair]; exact isGeneralizedConferenceMatrix_paleyConferenceMatrix

/-- Right Hermitian orthogonality `paleyConferenceMatrix * paleyConferenceMatrixᴴ = 5 • 1`. -/
theorem paleyConferenceMatrix_mul_conjTranspose :
    paleyConferenceMatrix * paleyConferenceMatrixᴴ =
      (5 : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
  have h := isGeneralizedConferenceMatrix_paleyConferenceMatrix.mul_conjTranspose_eq_smul_one
    sum_signPairFinset (fun _ hg ↦ mul_star_self_of_mem_signPairFinset hg)
    (fun _ ha _ hb ↦ mul_star_mem_signPairFinset ha hb)
  norm_num at h; exact h

/-- Left Hermitian orthogonality `paleyConferenceMatrixᴴ * paleyConferenceMatrix = 5 • 1`. -/
theorem conjTranspose_mul_paleyConferenceMatrix :
    paleyConferenceMatrixᴴ * paleyConferenceMatrix =
      (5 : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
  have h := isGeneralizedConferenceMatrix_paleyConferenceMatrix.conjTranspose_mul_eq_smul_one
    sum_signPairFinset (fun _ hg ↦ mul_star_self_of_mem_signPairFinset hg)
    (fun _ ha _ hb ↦ mul_star_mem_signPairFinset ha hb)
  norm_num at h; exact h

/-- The `6 × 6` symmetric Paley conference matrix has full rank `6`. -/
theorem rank_paleyConferenceMatrix : paleyConferenceMatrix.rank = 6 :=
  isGeneralizedConferenceMatrix_paleyConferenceMatrix.rank_eq (by decide) sum_signPairFinset
    (fun _ hg ↦ mul_star_self_of_mem_signPairFinset hg)
    (fun _ ha _ hb ↦ mul_star_mem_signPairFinset ha hb)

/-- The `5 × 10` core incidence matrix of `paleyConferenceMatrix` realizes `NRB(5, 2, 1)`. -/
theorem isNearResolvableDesign_paleyConferenceMatrix :
    IsNearResolvableDesign 5 10 4 2 2 (conferenceCoreMatrix signPairEquiv paleyConferenceMatrix) :=
  isGeneralizedConferenceMatrix_paleyConferenceMatrix.isNearResolvableDesign_conferenceCoreMatrix
    signPairEquiv (by decide) (by decide) paleyConferenceMatrix_zero_succ
    (fun _ hg ↦ mul_star_self_of_mem_signPairFinset hg)
    (fun _ ha _ hb ↦ mul_star_mem_signPairFinset ha hb)

/-- The `2`-block family of the core of `paleyConferenceMatrix` is injective on `Fin (2 * 5)`. -/
theorem injective_nearResolvableBlock_paleyConferenceMatrix :
    Function.Injective
      (nearResolvableBlock (conferenceCoreMatrix signPairEquiv paleyConferenceMatrix)) :=
  isNearResolvableDesign_paleyConferenceMatrix.injective_nearResolvableBlock_of_eq_two

/-- The block supports of the core of `paleyConferenceMatrix` form a `(5, 2, 1)`-BIBD. -/
theorem isBIBD_paleyConferenceMatrix :
    (Finset.univ.image
      (nearResolvableBlock (conferenceCoreMatrix signPairEquiv paleyConferenceMatrix))).IsBIBD
      5 2 1 :=
  isNearResolvableDesign_paleyConferenceMatrix.isBIBD_image_nearResolvableBlock_of_eq_two

/-- The block supports of the core of `paleyConferenceMatrix` form a `(2, 1)`-block design. -/
theorem isBlockDesign_paleyConferenceMatrix :
    Configuration.IsBlockDesign (Fin 5)
      (Finset.univ.image
        (nearResolvableBlock (conferenceCoreMatrix signPairEquiv paleyConferenceMatrix))) 2 1 :=
  isNearResolvableDesign_paleyConferenceMatrix.isBlockDesign_image_nearResolvableBlock_of_eq_two

/-- The block supports of the core of `paleyConferenceMatrix` form a Steiner `2`-design. -/
theorem isSteinerTwoDesign_paleyConferenceMatrix :
    Configuration.IsSteinerTwoDesign (Fin 5)
      (Finset.univ.image
        (nearResolvableBlock (conferenceCoreMatrix signPairEquiv paleyConferenceMatrix))) 2 :=
  IsNearResolvableDesign.isSteinerTwoDesign_image_nearResolvableBlock_of_eq_two
    isNearResolvableDesign_paleyConferenceMatrix

/-- Negative witness: `(1 : Matrix (Fin 6) (Fin 6) ℂ)` is not `IsGeneralizedConferenceMatrix`. -/
theorem not_isGeneralizedConferenceMatrix_one :
    ¬ IsGeneralizedConferenceMatrix signPairFinset 2 (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
  rw [isGeneralizedConferenceMatrix_iff]; rintro ⟨-, hdiag, -, -⟩; exact one_ne_zero (hdiag 0)

/-- Given `[DecidableEq ℂ]`, `(1 : Matrix (Fin 6) (Fin 6) ℂ)` is not `GC({1, -1}; 2)`. -/
theorem not_isGeneralizedConferenceMatrix_pair_one [DecidableEq ℂ] :
    ¬ IsGeneralizedConferenceMatrix {1, -1} 2 (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
  rw [← signPairFinset_eq_pair]; exact not_isGeneralizedConferenceMatrix_one

/-- Negative witness: `(0 : Matrix (Fin 5) (Fin (2 * 5)) ℕ)` is not `IsNearResolvableDesign`. -/
theorem not_isNearResolvableDesign_zero :
    ¬ IsNearResolvableDesign 5 10 4 2 2 (0 : Matrix (Fin 5) (Fin (2 * 5)) ℕ) := by
  rw [isNearResolvableDesign_iff]; rintro ⟨-, -, -, -, hcol, -, -, -⟩
  have h0 := hcol 0; simp at h0

/-- Non-vacuity witness for `IsNearResolvableDesign` with `c = 2`. -/
theorem exists_isNearResolvableDesign :
    ∃ M : Matrix (Fin 5) (Fin (2 * 5)) ℕ, IsNearResolvableDesign 5 10 4 2 2 M :=
  ⟨conferenceCoreMatrix signPairEquiv paleyConferenceMatrix,
    isNearResolvableDesign_paleyConferenceMatrix⟩

/-- Non-tautology witness for `IsNearResolvableDesign` with `c = 2`. -/
theorem exists_not_isNearResolvableDesign :
    ∃ M : Matrix (Fin 5) (Fin (2 * 5)) ℕ, ¬ IsNearResolvableDesign 5 10 4 2 2 M :=
  ⟨0, not_isNearResolvableDesign_zero⟩

/-- Joint-satisfiability witness for `IsGeneralizedConferenceMatrix` on `Fin 6`. -/
theorem exists_isGeneralizedConferenceMatrix :
    ∃ (G : Finset ℂ) (_ : Nontrivial G) (C : Matrix (Fin 6) (Fin 6) ℂ),
      (∑ g ∈ G, g = 0) ∧ (∀ g ∈ G, g * star g = 1) ∧
      (∀ a ∈ G, ∀ b ∈ G, a * star b ∈ G) ∧ IsGeneralizedConferenceMatrix G 2 C :=
  ⟨signPairFinset, nontrivial_signPairFinset, paleyConferenceMatrix, sum_signPairFinset,
    fun _ hg ↦ mul_star_self_of_mem_signPairFinset hg,
    fun _ ha _ hb ↦ mul_star_mem_signPairFinset ha hb,
    isGeneralizedConferenceMatrix_paleyConferenceMatrix⟩

/-- Non-tautology witness for `IsGeneralizedConferenceMatrix` on `Fin 6`. -/
theorem exists_not_isGeneralizedConferenceMatrix :
    ∃ C : Matrix (Fin 6) (Fin 6) ℂ, ¬ IsGeneralizedConferenceMatrix signPairFinset 2 C :=
  ⟨1, not_isGeneralizedConferenceMatrix_one⟩
end CoreConstructionAndPaley

end Matrix
