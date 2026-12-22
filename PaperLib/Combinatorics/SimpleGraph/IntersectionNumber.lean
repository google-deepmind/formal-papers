module

public import PaperLib.Combinatorics.SimpleGraph.Antipodal
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intersection Numbers and Bose–Mesner Bases of Distance-Regular Graphs

This module develops the intersection numbers $p^h_{ij}$, distance-matrix multiplication laws,
and Bose–Mesner primitive idempotent bases $(E, P, Q)$ for finite distance-regular simple graphs
(Brouwer–Cohen–Neumaier, *Distance-Regular Graphs*, 1989, §§2.2 and 4.1A):

1. **Recursive intersection numbers (`SimpleGraph.IntersectionArray.intersectionNumberQ`,
   `SimpleGraph.IntersectionArray.intersectionNumber`)**: rational and natural-number intersection
   parameters $p^h_{ij}$ computed from `(k, arr)`, the positivity of $c_l$ (`1 ≤ l ≤ ρ`), the
   tridiagonal recurrence $A_1 A_i = b_{i-1} A_{i-1} + a_i A_i + c_{i+1} A_{i+1}$, the Bose–Mesner
   product law $A_i A_j = \sum_{h=0}^\rho p^h_{ij} A_h$, and the common-sphere count identity
   `IsDistanceRegular.commonSphereCount_eq`.
2. **Bose–Mesner primitive idempotents and eigenmatrices (`SimpleGraph.IsBoseMesnerBasis`)**:
   dual bases $\{A_i\}_{i=0}^\rho$ and $\{E_i\}_{i=0}^\rho$ with eigenmatrix $P$ and dual
   eigenmatrix $Q$, orthogonality $PQ = QP = |V| I$, the three-term recurrence for rows of $P$,
   the duality relation $Q_{ji} k_j = m_i P_{ij}$ and multiplicity formula
   $m_i \sum_j P_{ij}^2 / k_j = |V|$, and unconditional existence
   `IsDistanceRegular.exists_isBoseMesnerBasis` in natural descending eigenvalue order.
3. **Non-vacuity witnesses (`[Nontrivial]` carriers)**: explicit verification on $K_3$
   (`⊤ : SimpleGraph (Fin 3)`) and $C_4$ (`cycleGraph 4`).

## Main declarations

- `SimpleGraph.IntersectionArray.intersectionNumberQ`,
  `SimpleGraph.IntersectionArray.intersectionNumber`,
  `SimpleGraph.commonSphereCount`, `SimpleGraph.commonSphereCount_def`,
  `SimpleGraph.IsDistanceRegular.cVal_pos_of_pos_le`,
  `SimpleGraph.IsDistanceRegular.distMatrix_one_mul`,
  `SimpleGraph.IsDistanceRegular.distMatrix_mul`,
  `SimpleGraph.IsDistanceRegular.commonSphereCount_cast_eq`,
  `SimpleGraph.IsDistanceRegular.commonSphereCount_eq`,
  `SimpleGraph.IsDistanceRegular.card_distSphereFinset_eq_of_le_diam`,
  `SimpleGraph.IsDistanceRegular.card_distSphereFinset_pos_of_le_diam`
- `SimpleGraph.IsBoseMesnerBasis`, `SimpleGraph.isBoseMesnerBasis_def`,
  `SimpleGraph.IsBoseMesnerBasis.P_mul_Q`, `SimpleGraph.IsBoseMesnerBasis.Q_mul_P`,
  `SimpleGraph.IsBoseMesnerBasis.P_zero_col`, `SimpleGraph.IsBoseMesnerBasis.Q_zero_row`,
  `SimpleGraph.IsBoseMesnerBasis.Q_zero_row_pos`,
  `SimpleGraph.IsBoseMesnerBasis.P_recurrence`,
  `SimpleGraph.IsBoseMesnerBasis.Q_mul_sphere_card`,
  `SimpleGraph.IsBoseMesnerBasis.multiplicity_sum`,
  `SimpleGraph.IsDistanceRegular.exists_isBoseMesnerBasis`
- `SimpleGraph.exists_isBoseMesnerBasis_top_fin_three`,
  `SimpleGraph.exists_isBoseMesnerBasis_cycleGraph_four`

## References

* Janoš Vidali, *Using symbolic computation to prove nonexistence of distance-regular graphs*,
  arXiv:1803.10797 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Recursive Intersection Numbers and Distance-Matrix Products -/

section IntersectionNumbers

namespace IntersectionArray

/-- Rational intersection number $p^h_{ij} \in \mathbb{Q}$ defined recursively on `i` from a
valency `k` and intersection array `arr : IntersectionArray ρ`. -/
def intersectionNumberQ {ρ : ℕ} (arr : IntersectionArray ρ) (k : ℕ)
    (h : ℕ) : ℕ → ℕ → ℚ
  | 0, j => if h = j then 1 else 0
  | 1, j =>
      (if j + 1 = h then (arr.cVal h : ℚ) else 0) +
      (if j = h then (arr.aVal k h : ℚ) else 0) +
      (if h + 1 = j then (arr.bVal h : ℚ) else 0)
  | i + 2, j =>
      ((arr.bVal h : ℚ) * arr.intersectionNumberQ k (h + 1) (i + 1) j +
       (arr.aVal k h : ℚ) * arr.intersectionNumberQ k h (i + 1) j +
       (if 0 < h then (arr.cVal h : ℚ) * arr.intersectionNumberQ k (h - 1) (i + 1) j
        else 0) -
       (arr.bVal i : ℚ) * arr.intersectionNumberQ k h i j -
       (arr.aVal k (i + 1) : ℚ) * arr.intersectionNumberQ k h (i + 1) j) /
      (arr.cVal (i + 2) : ℚ)

/-- Natural-number intersection number $p^h_{ij} \in \mathbb{N}$ extracted from
`intersectionNumberQ`. -/
def intersectionNumber {ρ : ℕ} (arr : IntersectionArray ρ) (k h i j : ℕ) : ℕ :=
  (arr.intersectionNumberQ k h i j).num.natAbs

/-- Definitional expansion of `IntersectionArray.intersectionNumber`. -/
theorem intersectionNumber_def {ρ : ℕ} (arr : IntersectionArray ρ) (k h i j : ℕ) :
    arr.intersectionNumber k h i j = (arr.intersectionNumberQ k h i j).num.natAbs := rfl

@[simp] theorem intersectionNumberQ_zero {ρ : ℕ} (arr : IntersectionArray ρ) (k h j : ℕ) :
    arr.intersectionNumberQ k h 0 j = if h = j then 1 else 0 := rfl

@[simp] theorem intersectionNumberQ_one {ρ : ℕ} (arr : IntersectionArray ρ) (k h j : ℕ) :
    arr.intersectionNumberQ k h 1 j =
      (if j + 1 = h then (arr.cVal h : ℚ) else 0) +
      (if j = h then (arr.aVal k h : ℚ) else 0) +
      (if h + 1 = j then (arr.bVal h : ℚ) else 0) := rfl

theorem intersectionNumberQ_succ_succ {ρ : ℕ} (arr : IntersectionArray ρ) (k h i j : ℕ) :
    arr.intersectionNumberQ k h (i + 2) j =
      ((arr.bVal h : ℚ) * arr.intersectionNumberQ k (h + 1) (i + 1) j +
       (arr.aVal k h : ℚ) * arr.intersectionNumberQ k h (i + 1) j +
       (if 0 < h then (arr.cVal h : ℚ) * arr.intersectionNumberQ k (h - 1) (i + 1) j
        else 0) -
       (arr.bVal i : ℚ) * arr.intersectionNumberQ k h i j -
       (arr.aVal k (i + 1) : ℚ) * arr.intersectionNumberQ k h (i + 1) j) /
      (arr.cVal (i + 2) : ℚ) := rfl

end IntersectionArray

variable {V : Type*}

/-- The number of vertices at extended distance `i` from `u` and `j` from `v`. -/
noncomputable def commonSphereCount (G : SimpleGraph V) (u v : V) (i j : ℕ) : ℕ :=
  (G.distSphere u i ∩ G.distSphere v j).ncard

/-- Definitional expansion of `SimpleGraph.commonSphereCount`. -/
theorem commonSphereCount_def (G : SimpleGraph V) (u v : V) (i j : ℕ) :
    G.commonSphereCount u v i j = (G.distSphere u i ∩ G.distSphere v j).ncard := rfl

/-- In any finite distance-regular graph `G.IsDistanceRegular k ρ arr`, every backward parameter
`arr.cVal l` with `1 ≤ l ≤ ρ` is strictly positive. -/
theorem IsDistanceRegular.cVal_pos_of_pos_le [Fintype V] {G : SimpleGraph V} {k ρ : ℕ}
    {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr) {l : ℕ}
    (hl1 : 1 ≤ l) (hlρ : l ≤ ρ) : 0 < arr.cVal l := by
  obtain ⟨u, v, huv⟩ :=
    hG.connected.exists_dist_eq_of_le_diam (l := l) (by rw [hG.diam_eq]; exact hlρ)
  obtain ⟨p, hp⟩ := (hG.connected u v).exists_walk_length_eq_dist
  have hplen : p.length = l := hp.trans huv
  have hlen : p.length = (l - 1) + 1 := by omega
  let w := p.getVert (l - 1)
  have hadj : G.Adj w v := by
    have h1 := p.adj_getVert_succ (i := l - 1) (by omega)
    have hlast : p.getVert ((l - 1) + 1) = v := by rw [← hlen]; exact p.getVert_length
    rwa [hlast] at h1
  have hdist_w : G.dist u w = l - 1 := by
    have hsub := length_eq_dist_of_subwalk hp (p.isSubwalk_take (l - 1))
    rw [Walk.take_length, hplen, Nat.min_eq_left (by omega)] at hsub
    exact hsub.symm
  have hmem : w ∈ G.neighborSet v ∩ G.distSphere u (l - 1) :=
    ⟨hadj.symm, hG.connected.mem_distSphere_iff.mpr hdist_w⟩
  have hpos : 0 < G.neighborSphereCount u v (l - 1) :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨w, hmem⟩
  rwa [hG.cVal_spec hl1 huv] at hpos

/-- Tridiagonal recurrence $A_1 A_i = b_{i-1} A_{i-1} + a_i A_i + c_{i+1} A_{i+1}$ for distance
matrices of a distance-regular graph. -/
theorem IsDistanceRegular.distMatrix_one_mul [Fintype V] {G : SimpleGraph V} {k ρ : ℕ}
    {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr) (i : ℕ) :
    G.distMatrix 1 * G.distMatrix i =
      (if 0 < i then (arr.bVal (i - 1) : ℝ) • G.distMatrix (i - 1) else 0) +
      (arr.aVal k i : ℝ) • G.distMatrix i +
      (arr.cVal (i + 1) : ℝ) • G.distMatrix (i + 1) := by
  classical
  ext u v
  rw [distMatrix_one_mul_apply, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  have hed : G.edist u v = (G.dist v u : ℕ∞) := by
    rw [edist_comm, ← (hG.connected v u).coe_dist_eq_edist]
  set d := G.dist v u
  have hcases : d + 1 = i ∨ d = i ∨ i + 1 = d ∨ (d + 1 ≠ i ∧ d ≠ i ∧ i + 1 ≠ d) := by omega
  rcases hcases with h1 | h2 | h3 | ⟨h1, h2, h3⟩
  · have hi_pos : 0 < i := by omega
    have hsub : i - 1 = d := by omega
    rw [ite_eq_left hi_pos, Matrix.smul_apply, smul_eq_mul, hsub]
    have hb : G.neighborSphereCount v u i = arr.bVal d := by
      rw [← h1]; exact hG.bVal_spec (u := v) (v := u) (l := d) rfl
    rw [hb, distMatrix_apply_of_edist_eq (by rw [hed]),
      distMatrix_apply_of_edist_ne (by rw [hed]; exact_mod_cast (by omega : d ≠ i)),
      distMatrix_apply_of_edist_ne (by rw [hed]; exact_mod_cast (by omega : d ≠ i + 1))]
    ring
  · have ha : G.neighborSphereCount v u i = arr.aVal k i := by
      rw [← h2]; exact hG.aVal_spec (u := v) (v := u) (l := d) rfl
    rw [ha, distMatrix_apply_of_edist_eq (by rw [hed, h2]),
      distMatrix_apply_of_edist_ne (by rw [hed]; exact_mod_cast (by omega : d ≠ i + 1))]
    by_cases hd0 : 0 < i
    · rw [ite_eq_left hd0, Matrix.smul_apply, smul_eq_mul,
        distMatrix_apply_of_edist_ne (by rw [hed]; exact_mod_cast (by omega : d ≠ i - 1))]
      ring
    · rw [ite_eq_right hd0, Matrix.zero_apply]; ring
  · have hc : G.neighborSphereCount v u i = arr.cVal (i + 1) := by
      have hspec := hG.cVal_spec (u := v) (v := u) (l := i + 1) (by omega) h3.symm
      simpa using hspec
    have hdi : (d : ℕ∞) ≠ (i : ℕ∞) := by exact_mod_cast (by omega : d ≠ i)
    have h_i : G.distMatrix i u v = 0 := distMatrix_apply_of_edist_ne (by rw [hed]; exact hdi)
    have h_ip1 : G.distMatrix (i + 1) u v = 1 := distMatrix_apply_of_edist_eq (by rw [hed, ← h3])
    rw [hc, h_i, h_ip1]
    by_cases hi0 : 0 < i
    · have hdim1 : (d : ℕ∞) ≠ ((i - 1 : ℕ) : ℕ∞) := by exact_mod_cast (by omega : d ≠ i - 1)
      have h_im1 : G.distMatrix (i - 1) u v = 0 :=
        distMatrix_apply_of_edist_ne (by rw [hed]; exact hdim1)
      rw [ite_eq_left hi0, Matrix.smul_apply, smul_eq_mul, h_im1]
      ring
    · rw [ite_eq_right hi0, Matrix.zero_apply]; ring
  · have hcnt : G.neighborSphereCount v u i = 0 := by
      rw [neighborSphereCount_def, Set.ncard_eq_zero]
      ext w; simp only [Set.mem_inter_iff, mem_neighborSet, mem_distSphere,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hadj hdw
      have hvw : G.dist v w = i := hG.connected.mem_distSphere_iff.mp hdw
      rcases hadj.diff_dist_adj (u := v) with h | h | h <;> omega
    rw [hcnt, distMatrix_apply_of_edist_ne (by rw [hed]; exact_mod_cast h2),
      distMatrix_apply_of_edist_ne (by rw [hed]; exact_mod_cast (Ne.symm h3))]
    by_cases hi0 : 0 < i
    · rw [ite_eq_left hi0, Matrix.smul_apply, smul_eq_mul,
        distMatrix_apply_of_edist_ne (by rw [hed]; exact_mod_cast (by omega : d ≠ i - 1))]
      ring
    · rw [ite_eq_right hi0, Matrix.zero_apply]; ring

private lemma distMatrix_eq_zero_of_diam_lt [Fintype V] {G : SimpleGraph V} {k ρ : ℕ}
    {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr) {m : ℕ} (hm : ρ < m) :
    G.distMatrix m = 0 := by
  ext u v
  rw [Matrix.zero_apply]
  refine distMatrix_apply_of_edist_ne fun heq ↦ ?_
  have hle : G.edist u v ≤ (ρ : ℕ∞) := hG.ediam_eq ▸ edist_le_ediam
  rw [heq] at hle
  have : m ≤ ρ := Nat.cast_le.mp hle
  omega

private lemma sum_shift_up_range {M : Type*} [AddCommMonoid M] (ρ : ℕ) (f : ℕ → M) :
    (∑ m ∈ Finset.range (ρ + 1), if 0 < m then f m else 0) =
      ∑ h ∈ Finset.range ρ, f (h + 1) := by
  rw [Finset.sum_range_succ', ite_eq_right (lt_irrefl 0), add_zero]
  refine Finset.sum_congr rfl fun h _ ↦ ite_eq_left (Nat.succ_pos h)

private lemma sum_shift_down_range {M : Type*} [AddCommMonoid M] (ρ : ℕ) (f : ℕ → M) :
    (∑ h ∈ Finset.range (ρ + 1), if 0 < h then f h else 0) =
      ∑ m ∈ Finset.range ρ, f (m + 1) := sum_shift_up_range ρ f

/-- Bose–Mesner product law $A_i A_j = \sum_{h=0}^\rho p^h_{ij} A_h$ for `i ≤ ρ` and `j ≤ ρ`. -/
theorem IsDistanceRegular.distMatrix_mul [Fintype V] {G : SimpleGraph V} {k ρ : ℕ}
    {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr) :
    ∀ {i j : ℕ}, i ≤ ρ → j ≤ ρ →
      G.distMatrix i * G.distMatrix j =
        ∑ h ∈ Finset.range (ρ + 1),
          ((arr.intersectionNumberQ k h i j : ℝ)) • G.distMatrix h := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro j hi hj
    rcases i with _ | _ | i'
    · classical
      rw [distMatrix_zero, one_mul, Finset.sum_eq_single j]
      · simp
      · intro h _ hne; simp [hne]
      · intro hmem; exact (hmem (Finset.mem_range.mpr (by omega))).elim
    · rw [hG.distMatrix_one_mul j]
      have hsum :
          ∑ h ∈ Finset.range (ρ + 1), ((arr.intersectionNumberQ k h 1 j : ℝ)) • G.distMatrix h =
            (∑ h ∈ Finset.range (ρ + 1),
              (if j + 1 = h then (arr.cVal h : ℝ) else 0) • G.distMatrix h) +
            (∑ h ∈ Finset.range (ρ + 1),
              (if j = h then (arr.aVal k h : ℝ) else 0) • G.distMatrix h) +
            (∑ h ∈ Finset.range (ρ + 1),
              (if h + 1 = j then (arr.bVal h : ℝ) else 0) • G.distMatrix h) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        simp only [IntersectionArray.intersectionNumberQ_one, Rat.cast_add, add_smul]
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
        · split_ifs <;> simp
        · split_ifs <;> simp
        · split_ifs <;> simp
      rw [hsum]
      have ht1 : (∑ h ∈ Finset.range (ρ + 1),
          (if j + 1 = h then (arr.cVal h : ℝ) else 0) • G.distMatrix h) =
          (arr.cVal (j + 1) : ℝ) • G.distMatrix (j + 1) := by
        by_cases hjρ : j + 1 ≤ ρ
        · rw [Finset.sum_eq_single (j + 1)]
          · simp
          · intro h _ hne; simp [Ne.symm hne]
          · intro hmem; exact (hmem (Finset.mem_range.mpr (by omega))).elim
        · have hgt : ρ < j + 1 := by omega
          rw [arr.cVal_eq_zero_of_lt hgt, distMatrix_eq_zero_of_diam_lt hG hgt, Nat.cast_zero,
            zero_smul]
          refine Finset.sum_eq_zero fun h hh ↦ ?_
          have hhle : h ≤ ρ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
          simp [show j + 1 ≠ h by omega]
      have ht2 : (∑ h ∈ Finset.range (ρ + 1),
          (if j = h then (arr.aVal k h : ℝ) else 0) • G.distMatrix h) =
          (arr.aVal k j : ℝ) • G.distMatrix j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro h _ hne; simp [Ne.symm hne]
        · intro hmem; exact (hmem (Finset.mem_range.mpr (by omega))).elim
      have ht3 : (∑ h ∈ Finset.range (ρ + 1),
          (if h + 1 = j then (arr.bVal h : ℝ) else 0) • G.distMatrix h) =
          if 0 < j then (arr.bVal (j - 1) : ℝ) • G.distMatrix (j - 1) else 0 := by
        by_cases hj0 : 0 < j
        · rw [ite_eq_left hj0, Finset.sum_eq_single (j - 1)]
          · have hsub : j - 1 + 1 = j := by omega
            simp [hsub]
          · intro h _ hne; simp [show h + 1 ≠ j by omega]
          · intro hmem; exact (hmem (Finset.mem_range.mpr (by omega))).elim
        · rw [ite_eq_right hj0]
          refine Finset.sum_eq_zero fun h _ ↦ ?_
          simp [show h + 1 ≠ j by omega]
      rw [ht1, ht2, ht3]; abel
    · have hc_pos : 0 < arr.cVal (i' + 2) := hG.cVal_pos_of_pos_le (by omega) hi
      have hc_ne : (arr.cVal (i' + 2) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
      have hrec1 := hG.distMatrix_one_mul (i' + 1)
      simp only [Nat.succ_pos, ite_true, Nat.add_sub_cancel] at hrec1
      have hmul : G.distMatrix 1 * (G.distMatrix (i' + 1) * G.distMatrix j) =
          (arr.bVal i' : ℝ) • (G.distMatrix i' * G.distMatrix j) +
          (arr.aVal k (i' + 1) : ℝ) • (G.distMatrix (i' + 1) * G.distMatrix j) +
          (arr.cVal (i' + 2) : ℝ) • (G.distMatrix (i' + 2) * G.distMatrix j) := by
        rw [← mul_assoc, hrec1, add_mul, add_mul, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.smul_mul]
      let p1 := fun m ↦ (arr.intersectionNumberQ k m (i' + 1) j : ℝ)
      have hlhs : G.distMatrix 1 * (G.distMatrix (i' + 1) * G.distMatrix j) =
          ∑ h ∈ Finset.range (ρ + 1),
            ((arr.bVal h : ℝ) * p1 (h + 1) + (arr.aVal k h : ℝ) * p1 h +
              if 0 < h then (arr.cVal h : ℝ) * p1 (h - 1) else 0) • G.distMatrix h := by
        rw [ih (i' + 1) (by omega) (by omega) hj, Matrix.mul_sum]
        have hstep : ∀ m ∈ Finset.range (ρ + 1),
            G.distMatrix 1 * (p1 m • G.distMatrix m) =
              (if 0 < m then (p1 m * (arr.bVal (m - 1) : ℝ)) • G.distMatrix (m - 1) else 0) +
              (p1 m * (arr.aVal k m : ℝ)) • G.distMatrix m +
              (p1 m * (arr.cVal (m + 1) : ℝ)) • G.distMatrix (m + 1) := by
          intro m _
          rw [Matrix.mul_smul, hG.distMatrix_one_mul m, smul_add, smul_add]
          by_cases hm0 : 0 < m <;> simp [hm0, smul_smul]
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_add_distrib]
        have s_low : (∑ m ∈ Finset.range (ρ + 1),
            if 0 < m then (p1 m * (arr.bVal (m - 1) : ℝ)) • G.distMatrix (m - 1) else 0) =
            ∑ h ∈ Finset.range (ρ + 1),
              ((arr.bVal h : ℝ) * p1 (h + 1)) • G.distMatrix h := by
          rw [sum_shift_up_range ρ (fun m ↦ (p1 m * (arr.bVal (m - 1) : ℝ)) • G.distMatrix (m - 1)),
            Finset.sum_range_succ, arr.bVal_self, Nat.cast_zero, zero_mul, zero_smul, add_zero]
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          simp only [Nat.add_sub_cancel, mul_comm (p1 (h + 1))]
        have s_high : (∑ m ∈ Finset.range (ρ + 1),
            (p1 m * (arr.cVal (m + 1) : ℝ)) • G.distMatrix (m + 1)) =
            ∑ h ∈ Finset.range (ρ + 1),
              (if 0 < h then (arr.cVal h : ℝ) * p1 (h - 1) else 0) • G.distMatrix h := by
          simp only [ite_smul, zero_smul]
          conv_rhs =>
            rw [sum_shift_down_range ρ (fun h ↦ ((arr.cVal h : ℝ) * p1 (h - 1)) • G.distMatrix h)]
          rw [Finset.sum_range_succ, distMatrix_eq_zero_of_diam_lt hG (by omega), smul_zero,
            add_zero]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp only [Nat.add_sub_cancel, mul_comm (p1 m)]
        rw [s_low, s_high, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        simp only [add_smul, mul_comm (p1 h)]
      have hrhs_sub : (arr.cVal (i' + 2) : ℝ) • (G.distMatrix (i' + 2) * G.distMatrix j) =
          (arr.cVal (i' + 2) : ℝ) •
            ∑ h ∈ Finset.range (ρ + 1),
              ((arr.intersectionNumberQ k h (i' + 2) j : ℝ)) • G.distMatrix h := by
        rw [Finset.smul_sum]
        have hdiff : (arr.cVal (i' + 2) : ℝ) • (G.distMatrix (i' + 2) * G.distMatrix j) =
            G.distMatrix 1 * (G.distMatrix (i' + 1) * G.distMatrix j) -
            (arr.bVal i' : ℝ) • (G.distMatrix i' * G.distMatrix j) -
            (arr.aVal k (i' + 1) : ℝ) • (G.distMatrix (i' + 1) * G.distMatrix j) := by
          rw [hmul]; abel
        rw [hdiff, hlhs, ih i' (by omega) (by omega) hj, ih (i' + 1) (by omega) (by omega) hj,
          Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [smul_smul, smul_smul, smul_smul, ← sub_smul, ← sub_smul]
        refine congrArg (· • G.distMatrix h) ?_
        have hdef : (arr.intersectionNumberQ k h (i' + 2) j : ℝ) =
            ((arr.bVal h : ℝ) * p1 (h + 1) + (arr.aVal k h : ℝ) * p1 h +
              (if 0 < h then (arr.cVal h : ℝ) * p1 (h - 1) else 0) -
              (arr.bVal i' : ℝ) * (arr.intersectionNumberQ k h i' j : ℝ) -
              (arr.aVal k (i' + 1) : ℝ) * p1 h) / (arr.cVal (i' + 2) : ℝ) := by
          simp only [IntersectionArray.intersectionNumberQ_succ_succ, p1, Rat.cast_div,
            Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
          congr 1; congr 1; congr 1
          split_ifs <;> simp
        rw [hdef, mul_div_cancel₀ _ hc_ne]
      exact smul_right_injective _ hc_ne hrhs_sub

/-- In a finite distance-regular graph `G.IsDistanceRegular k ρ arr`, for any vertices `u, v` at
distance `G.dist u v = h` and `i, j ≤ ρ`, `G.commonSphereCount u v i j` cast to `ℚ` equals
`arr.intersectionNumberQ k h i j`. -/
theorem IsDistanceRegular.commonSphereCount_cast_eq [Fintype V] {G : SimpleGraph V}
    {k ρ : ℕ} {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr)
    {u v : V} {h i j : ℕ} (huv : G.dist u v = h) (hi : i ≤ ρ) (hj : j ≤ ρ) :
    (G.commonSphereCount u v i j : ℚ) = arr.intersectionNumberQ k h i j := by
  classical
  have hhρ : h ≤ ρ := by
    rw [← huv, ← hG.diam_eq]; exact hG.connected.dist_le_diam_of_finite u v
  have hmul := congrFun (congrFun (hG.distMatrix_mul hi hj) u) v
  rw [distMatrix_mul_apply] at hmul
  have hcnt : (G.commonSphereCount u v i j : ℝ) =
      ((Finset.univ.filter fun w : V ↦
        G.edist u w = (i : ℕ∞) ∧ G.edist w v = (j : ℕ∞)).card : ℝ) := by
    congr 1
    rw [commonSphereCount_def, ← coe_distSphereFinset, ← coe_distSphereFinset,
      ← Finset.coe_inter, Set.ncard_coe_finset]
    congr 1
    ext w
    simp only [Finset.mem_inter, mem_distSphereFinset, Finset.mem_filter, Finset.mem_univ,
      true_and, edist_comm (u := w) (v := v)]
  rw [← hcnt] at hmul
  have hed : G.edist u v = (h : ℕ∞) := by
    rw [← (hG.connected u v).coe_dist_eq_edist, huv]
  have hsum : (∑ m ∈ Finset.range (ρ + 1),
      ((arr.intersectionNumberQ k m i j : ℝ) • G.distMatrix m)) u v =
      (arr.intersectionNumberQ k h i j : ℝ) := by
    have hap : (∑ m ∈ Finset.range (ρ + 1),
        ((arr.intersectionNumberQ k m i j : ℝ) • G.distMatrix m)) u v =
        ∑ m ∈ Finset.range (ρ + 1),
          ((arr.intersectionNumberQ k m i j : ℝ) * G.distMatrix m u v) := by
      simp [Matrix.sum_apply, Matrix.smul_apply]
    rw [hap, Finset.sum_eq_single h]
    · rw [distMatrix_apply_of_edist_eq hed, mul_one]
    · intro m _ hmne
      have hne : G.edist u v ≠ (m : ℕ∞) := by
        rw [hed]; exact_mod_cast Ne.symm hmne
      rw [distMatrix_apply_of_edist_ne hne, mul_zero]
    · intro hmem; exact (hmem (Finset.mem_range.mpr (by omega))).elim
  rw [hsum] at hmul
  exact_mod_cast hmul

/-- Natural-number common-sphere count: `G.commonSphereCount u v i j =
arr.intersectionNumber k h i j` whenever `G.dist u v = h` and `i, j ≤ ρ`. -/
theorem IsDistanceRegular.commonSphereCount_eq [Fintype V] {G : SimpleGraph V}
    {k ρ : ℕ} {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr)
    {u v : V} {h i j : ℕ} (huv : G.dist u v = h) (hi : i ≤ ρ) (hj : j ≤ ρ) :
    G.commonSphereCount u v i j = arr.intersectionNumber k h i j := by
  have hq := hG.commonSphereCount_cast_eq huv hi hj
  rw [IntersectionArray.intersectionNumber_def, ← hq, Rat.num_natCast, Int.natAbs_natCast]

/-- In a finite distance-regular graph `G.IsDistanceRegular k ρ arr`, all distance-`j` spheres
(`j ≤ ρ`) have the same cardinality `k_j = arr.intersectionNumber k 0 j j`. -/
theorem IsDistanceRegular.card_distSphereFinset_eq_of_le_diam [Fintype V] {G : SimpleGraph V}
    {k ρ : ℕ} {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr) (u : V) {j : ℕ}
    (hj : j ≤ ρ) : (G.distSphereFinset u j).card = arr.intersectionNumber k 0 j j := by
  have h := hG.commonSphereCount_eq (u := u) (v := u) dist_self hj hj
  rwa [commonSphereCount_def, Set.inter_self, ← coe_distSphereFinset, Set.ncard_coe_finset] at h

/-- Every distance-`j` sphere (`j ≤ ρ`) in a finite distance-regular graph is nonempty. -/
theorem IsDistanceRegular.card_distSphereFinset_pos_of_le_diam [Fintype V] {G : SimpleGraph V}
    {k ρ : ℕ} {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr) (u : V) {j : ℕ}
    (hj : j ≤ ρ) : 0 < (G.distSphereFinset u j).card := by
  obtain ⟨a, b, hab⟩ :=
    hG.connected.exists_dist_eq_of_le_diam (l := j) (by rw [hG.diam_eq]; exact hj)
  have hb : b ∈ G.distSphereFinset a j := hG.connected.mem_distSphereFinset_iff.mpr hab
  have hpos : 0 < (G.distSphereFinset a j).card := Finset.card_pos.mpr ⟨b, hb⟩
  rwa [hG.card_distSphereFinset_eq_of_le_diam u hj,
    ← hG.card_distSphereFinset_eq_of_le_diam a hj]

end IntersectionNumbers

/-! ### 2. Bose–Mesner Primitive Idempotent Bases and Eigenmatrices -/

section BoseMesnerBasis

variable {V : Type*}

/-- A **Bose–Mesner basis** `(E, P, Q)` for a finite connected graph `G` of diameter `ρ`:
`E : Fin (ρ + 1) → Matrix V V ℝ` is a family of nonzero symmetric pairwise orthogonal idempotents
summing to `A_0 = I` with `E 0 = (|V|⁻¹) • J`, and `P, Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ` are
the first and second eigenmatrices relating `{A_j}` and `{E_i}` by
`A_j = ∑ i, P i j • E i` and `|V| • E_j = ∑ i, Q i j • A_i`. -/
def IsBoseMesnerBasis [Fintype V] (G : SimpleGraph V) (ρ : ℕ)
    (E : Fin (ρ + 1) → Matrix V V ℝ) (P Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ) : Prop :=
  G.Connected ∧ G.diam = ρ ∧
    (∀ j, E j ≠ 0) ∧
    (∀ j, (E j).transpose = E j) ∧
    (∀ j k, E j * E k = if j = k then E j else 0) ∧
    (∑ j, E j = G.distMatrix 0) ∧
    (E ⟨0, Nat.zero_lt_succ ρ⟩ = ((Fintype.card V : ℝ)⁻¹) • Matrix.of (fun _ _ ↦ (1 : ℝ))) ∧
    (∀ j : Fin (ρ + 1), G.distMatrix j.val = ∑ i : Fin (ρ + 1), P i j • E i) ∧
    (∀ j : Fin (ρ + 1),
      (Fintype.card V : ℝ) • E j = ∑ i : Fin (ρ + 1), Q i j • G.distMatrix i.val)

/-- Definitional expansion of `SimpleGraph.IsBoseMesnerBasis`. -/
theorem isBoseMesnerBasis_def [Fintype V] (G : SimpleGraph V) (ρ : ℕ)
    (E : Fin (ρ + 1) → Matrix V V ℝ) (P Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ) :
    G.IsBoseMesnerBasis ρ E P Q ↔
      G.Connected ∧ G.diam = ρ ∧
        (∀ j, E j ≠ 0) ∧
        (∀ j, (E j).transpose = E j) ∧
        (∀ j k, E j * E k = if j = k then E j else 0) ∧
        (∑ j, E j = G.distMatrix 0) ∧
        (E ⟨0, Nat.zero_lt_succ ρ⟩ =
          ((Fintype.card V : ℝ)⁻¹) • Matrix.of (fun _ _ ↦ (1 : ℝ))) ∧
        (∀ j : Fin (ρ + 1), G.distMatrix j.val = ∑ i : Fin (ρ + 1), P i j • E i) ∧
        (∀ j : Fin (ρ + 1),
          (Fintype.card V : ℝ) • E j = ∑ i : Fin (ρ + 1), Q i j • G.distMatrix i.val) :=
  Iff.rfl

namespace IsBoseMesnerBasis

theorem connected [Fintype V] {G : SimpleGraph V} {ρ : ℕ}
    {E : Fin (ρ + 1) → Matrix V V ℝ} {P Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ}
    (h : G.IsBoseMesnerBasis ρ E P Q) : G.Connected := h.1

theorem diam_eq [Fintype V] {G : SimpleGraph V} {ρ : ℕ}
    {E : Fin (ρ + 1) → Matrix V V ℝ} {P Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ}
    (h : G.IsBoseMesnerBasis ρ E P Q) : G.diam = ρ := h.2.1

theorem idemp_ne_zero [Fintype V] {G : SimpleGraph V} {ρ : ℕ}
    {E : Fin (ρ + 1) → Matrix V V ℝ} {P Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ}
    (h : G.IsBoseMesnerBasis ρ E P Q) (j : Fin (ρ + 1)) : E j ≠ 0 := h.2.2.1 j

theorem idemp_transpose [Fintype V] {G : SimpleGraph V} {ρ : ℕ}
    {E : Fin (ρ + 1) → Matrix V V ℝ} {P Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ}
    (h : G.IsBoseMesnerBasis ρ E P Q) (j : Fin (ρ + 1)) : (E j).transpose = E j := h.2.2.2.1 j

theorem idemp_mul [Fintype V] {G : SimpleGraph V} {ρ : ℕ}
    {E : Fin (ρ + 1) → Matrix V V ℝ} {P Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ}
    (h : G.IsBoseMesnerBasis ρ E P Q) (j k : Fin (ρ + 1)) :
    E j * E k = if j = k then E j else 0 := h.2.2.2.2.1 j k

theorem sum_idemp [Fintype V] {G : SimpleGraph V} {ρ : ℕ}
    {E : Fin (ρ + 1) → Matrix V V ℝ} {P Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ}
    (h : G.IsBoseMesnerBasis ρ E P Q) : ∑ j, E j = G.distMatrix 0 := h.2.2.2.2.2.1

theorem idemp_zero [Fintype V] {G : SimpleGraph V} {ρ : ℕ}
    {E : Fin (ρ + 1) → Matrix V V ℝ} {P Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ}
    (h : G.IsBoseMesnerBasis ρ E P Q) :
    E ⟨0, Nat.zero_lt_succ ρ⟩ = ((Fintype.card V : ℝ)⁻¹) • Matrix.of (fun _ _ ↦ (1 : ℝ)) :=
  h.2.2.2.2.2.2.1

theorem distMatrix_eq_sum [Fintype V] {G : SimpleGraph V} {ρ : ℕ}
    {E : Fin (ρ + 1) → Matrix V V ℝ} {P Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ}
    (h : G.IsBoseMesnerBasis ρ E P Q) (j : Fin (ρ + 1)) :
    G.distMatrix j.val = ∑ i : Fin (ρ + 1), P i j • E i := h.2.2.2.2.2.2.2.1 j

theorem card_smul_idemp_eq_sum [Fintype V] {G : SimpleGraph V} {ρ : ℕ}
    {E : Fin (ρ + 1) → Matrix V V ℝ} {P Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ}
    (h : G.IsBoseMesnerBasis ρ E P Q) (j : Fin (ρ + 1)) :
    (Fintype.card V : ℝ) • E j = ∑ i : Fin (ρ + 1), Q i j • G.distMatrix i.val :=
  h.2.2.2.2.2.2.2.2 j

/-- Linear independence of the Bose–Mesner primitive idempotents `E_0, ..., E_ρ`. -/
theorem idemp_linear_eq_zero_iff [Fintype V] {G : SimpleGraph V} {ρ : ℕ}
    {E : Fin (ρ + 1) → Matrix V V ℝ} {P Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ}
    (h : G.IsBoseMesnerBasis ρ E P Q) (c : Fin (ρ + 1) → ℝ) :
    (∑ i : Fin (ρ + 1), c i • E i) = 0 ↔ ∀ i, c i = 0 := by
  refine ⟨fun hsum i ↦ ?_, fun hc ↦ by simp [hc]⟩
  have hmul : (∑ j : Fin (ρ + 1), c j • E j) * E i = 0 := by rw [hsum, Matrix.zero_mul]
  rw [Finset.sum_mul, Finset.sum_eq_single i] at hmul
  · rw [Matrix.smul_mul, h.idemp_mul i i, ite_eq_left rfl] at hmul
    exact (smul_eq_zero.mp hmul).resolve_right (h.idemp_ne_zero i)
  · intro j _ hji; rw [Matrix.smul_mul, h.idemp_mul j i, ite_eq_right hji, smul_zero]
  · intro hm; exact (hm (Finset.mem_univ i)).elim

/-- Orthogonality relation $Q P = |V| I$: `∑ i, Q r i * P i j = if r = j then |V| else 0`. -/
theorem Q_mul_P [Fintype V] {G : SimpleGraph V} {ρ : ℕ}
    {E : Fin (ρ + 1) → Matrix V V ℝ} {P Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ}
    (h : G.IsBoseMesnerBasis ρ E P Q) (r j : Fin (ρ + 1)) :
    ∑ i : Fin (ρ + 1), Q r i * P i j = if r = j then (Fintype.card V : ℝ) else 0 := by
  have h1 : (Fintype.card V : ℝ) • G.distMatrix j.val =
      ∑ k : Fin (ρ + 1), (∑ i : Fin (ρ + 1), Q k i * P i j) • G.distMatrix k.val := by
    calc (Fintype.card V : ℝ) • G.distMatrix j.val
        = (Fintype.card V : ℝ) • ∑ i : Fin (ρ + 1), P i j • E i := by rw [h.distMatrix_eq_sum j]
      _ = ∑ i : Fin (ρ + 1), P i j • ((Fintype.card V : ℝ) • E i) := by
          simp only [Finset.smul_sum, smul_comm (Fintype.card V : ℝ)]
      _ = ∑ i : Fin (ρ + 1), P i j • ∑ k : Fin (ρ + 1), Q k i • G.distMatrix k.val := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [h.card_smul_idemp_eq_sum i]
      _ = ∑ k : Fin (ρ + 1), (∑ i : Fin (ρ + 1), Q k i * P i j) • G.distMatrix k.val := by
          simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.sum_smul]
          exact congrArg (· • G.distMatrix k.val) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  have h2 : (Fintype.card V : ℝ) • G.distMatrix j.val =
      ∑ k : Fin (ρ + 1), (if k = j then (Fintype.card V : ℝ) else 0) • G.distMatrix k.val := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hne; simp [hne]
    · intro hm; exact (hm (Finset.mem_univ j)).elim
  have hdiff : ∑ k : Fin (ρ + 1),
      ((∑ i : Fin (ρ + 1), Q k i * P i j) - if k = j then (Fintype.card V : ℝ) else 0) •
        G.distMatrix k.val = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib]; rw [← h1, ← h2, sub_self]
  exact sub_eq_zero.mp ((h.connected.distMatrix_linear_eq_zero_iff h.diam_eq _).mp hdiff r)

/-- Orthogonality relation $P Q = |V| I$: `∑ j, P i j * Q j k = if i = k then |V| else 0`. -/
theorem P_mul_Q [Fintype V] {G : SimpleGraph V} {ρ : ℕ}
    {E : Fin (ρ + 1) → Matrix V V ℝ} {P Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ}
    (h : G.IsBoseMesnerBasis ρ E P Q) (i k : Fin (ρ + 1)) :
    ∑ j : Fin (ρ + 1), P i j * Q j k = if i = k then (Fintype.card V : ℝ) else 0 := by
  have h1 : (Fintype.card V : ℝ) • E k =
      ∑ r : Fin (ρ + 1), (∑ j : Fin (ρ + 1), P r j * Q j k) • E r := by
    calc (Fintype.card V : ℝ) • E k
        = ∑ j : Fin (ρ + 1), Q j k • G.distMatrix j.val := h.card_smul_idemp_eq_sum k
      _ = ∑ j : Fin (ρ + 1), Q j k • ∑ r : Fin (ρ + 1), P r j • E r := by
          refine Finset.sum_congr rfl fun j _ ↦ by rw [h.distMatrix_eq_sum j]
      _ = ∑ r : Fin (ρ + 1), (∑ j : Fin (ρ + 1), P r j * Q j k) • E r := by
          simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← Finset.sum_smul]
          exact congrArg (· • E r) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  have h2 : (Fintype.card V : ℝ) • E k =
      ∑ r : Fin (ρ + 1), (if r = k then (Fintype.card V : ℝ) else 0) • E r := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro r _ hne; simp [hne]
    · intro hm; exact (hm (Finset.mem_univ k)).elim
  have hdiff : ∑ r : Fin (ρ + 1),
      ((∑ j : Fin (ρ + 1), P r j * Q j k) -
        if r = k then (Fintype.card V : ℝ) else 0) • E r = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib]; rw [← h1, ← h2, sub_self]
  exact sub_eq_zero.mp ((h.idemp_linear_eq_zero_iff _).mp hdiff i)

/-- Every row of the eigenmatrix `P` begins with `P i 0 = 1`. -/
theorem P_zero_col [Fintype V] {G : SimpleGraph V} {ρ : ℕ}
    {E : Fin (ρ + 1) → Matrix V V ℝ} {P Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ}
    (h : G.IsBoseMesnerBasis ρ E P Q) (i : Fin (ρ + 1)) :
    P i ⟨0, Nat.zero_lt_succ ρ⟩ = 1 := by
  have h0 := h.distMatrix_eq_sum ⟨0, Nat.zero_lt_succ ρ⟩
  rw [← h.sum_idemp] at h0
  have hdiff : ∑ r : Fin (ρ + 1), (P r ⟨0, Nat.zero_lt_succ ρ⟩ - 1) • E r = 0 := by
    simp_rw [sub_smul, one_smul, Finset.sum_sub_distrib]; rw [← h0, sub_self]
  exact sub_eq_zero.mp ((h.idemp_linear_eq_zero_iff _).mp hdiff i)

/-- The `0`-th row of the dual eigenmatrix `Q` records the idempotent traces
`Q ⟨0, _⟩ i = (E i).trace`. -/
theorem Q_zero_row [Fintype V] {G : SimpleGraph V} {ρ : ℕ}
    {E : Fin (ρ + 1) → Matrix V V ℝ} {P Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ}
    (h : G.IsBoseMesnerBasis ρ E P Q) (i : Fin (ρ + 1)) :
    Q ⟨0, Nat.zero_lt_succ ρ⟩ i = (E i).trace := by
  classical
  have h1 := congrArg Matrix.trace (h.card_smul_idemp_eq_sum i)
  rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum,
    Finset.sum_eq_single ⟨0, Nat.zero_lt_succ ρ⟩] at h1
  · simp only [Matrix.trace_smul, smul_eq_mul, distMatrix_zero, Matrix.trace_one] at h1
    have _ : Nonempty V := h.connected.nonempty
    have hcard : (Fintype.card V : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    have h2 : (Fintype.card V : ℝ) * (E i).trace =
        (Fintype.card V : ℝ) * Q ⟨0, Nat.zero_lt_succ ρ⟩ i := by linarith
    exact (mul_left_cancel₀ hcard h2).symm
  · intro r _ hr0
    rw [Matrix.trace_smul, smul_eq_mul]
    have htr0 : (G.distMatrix r.val).trace = 0 := by
      simp only [Matrix.trace, Matrix.diag_apply]
      refine Finset.sum_eq_zero fun v _ ↦ distMatrix_apply_of_edist_ne fun heq ↦ ?_
      rw [edist_self] at heq
      have : r.val = 0 := Nat.cast_injective heq.symm
      exact hr0 (Fin.ext this)
    rw [htr0, mul_zero]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Every multiplicity `m_i = Q 0 i` is strictly positive. -/
theorem Q_zero_row_pos [Fintype V] {G : SimpleGraph V} {ρ : ℕ}
    {E : Fin (ρ + 1) → Matrix V V ℝ} {P Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ}
    (h : G.IsBoseMesnerBasis ρ E P Q) (i : Fin (ρ + 1)) :
    0 < Q ⟨0, Nat.zero_lt_succ ρ⟩ i := by
  rw [h.Q_zero_row i]
  have hsq : E i = (E i).transpose * E i := by
    rw [h.idemp_transpose i, h.idemp_mul i i, ite_eq_left rfl]
  have htr : (E i).trace = ∑ u : V, ∑ v : V, (E i u v) ^ 2 := by
    conv_lhs => rw [hsq]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
    exact Finset.sum_comm
  rw [htr]
  refine Finset.sum_pos' (fun u _ ↦ Finset.sum_nonneg fun v _ ↦ sq_nonneg _) ?_
  by_contra hall
  push Not at hall
  apply h.idemp_ne_zero i
  ext u v
  have hu : ∑ w : V, (E i u w) ^ 2 ≤ 0 := hall u (Finset.mem_univ u)
  have hu_eq : ∑ w : V, (E i u w) ^ 2 = 0 :=
    le_antisymm hu (Finset.sum_nonneg fun w _ ↦ sq_nonneg _)
  have hv_sq : (E i u v) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun w _ ↦ sq_nonneg _)).mp hu_eq v (Finset.mem_univ v)
  exact sq_eq_zero_iff.mp hv_sq

/-- Three-term eigenmatrix recurrence for a distance-regular graph `G.IsDistanceRegular k ρ arr`
with `0 < ρ`: for each row `i`,
`P i 1 * P i j = b_{j-1} P i (j-1) + a_j P i j + c_{j+1} P i (j+1)`. -/
theorem P_recurrence [Fintype V] {G : SimpleGraph V} {k ρ : ℕ}
    {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr)
    {E : Fin (ρ + 1) → Matrix V V ℝ} {P Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ}
    (h : G.IsBoseMesnerBasis ρ E P Q) (hρ : 0 < ρ) (i j : Fin (ρ + 1)) :
    P i ⟨1, Nat.succ_lt_succ hρ⟩ * P i j =
      (if hj0 : 0 < j.val then
        (arr.bVal (j.val - 1) : ℝ) * P i ⟨j.val - 1, by omega⟩
      else 0) +
      (arr.aVal k j.val : ℝ) * P i j +
      (if hjρ : j.val + 1 ≤ ρ then
        (arr.cVal (j.val + 1) : ℝ) * P i ⟨j.val + 1, by omega⟩
      else 0) := by
  have hlhs : G.distMatrix 1 * G.distMatrix j.val =
      ∑ r : Fin (ρ + 1), (P r ⟨1, Nat.succ_lt_succ hρ⟩ * P r j) • E r := by
    rw [h.distMatrix_eq_sum ⟨1, Nat.succ_lt_succ hρ⟩, h.distMatrix_eq_sum j, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.smul_mul, Finset.mul_sum, Finset.sum_eq_single r]
    · rw [Matrix.mul_smul, h.idemp_mul r r, ite_eq_left rfl, smul_smul]
    · intro s _ hs
      rw [Matrix.mul_smul, h.idemp_mul r s, ite_eq_right hs.symm, smul_zero]
    · intro hm; exact (hm (Finset.mem_univ r)).elim
  have hrhs := hG.distMatrix_one_mul j.val
  have h1 : (if 0 < j.val then (arr.bVal (j.val - 1) : ℝ) • G.distMatrix (j.val - 1) else 0) =
      ∑ r : Fin (ρ + 1),
        (if hj0 : 0 < j.val then
          (arr.bVal (j.val - 1) : ℝ) * P r ⟨j.val - 1, by omega⟩
        else 0) • E r := by
    by_cases hj0 : 0 < j.val
    · simp only [hj0, ite_true, ↓reduceDIte]
      rw [h.distMatrix_eq_sum ⟨j.val - 1, by omega⟩, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [smul_smul]
    · simp [hj0]
  have h2 : (arr.aVal k j.val : ℝ) • G.distMatrix j.val =
      ∑ r : Fin (ρ + 1), ((arr.aVal k j.val : ℝ) * P r j) • E r := by
    rw [h.distMatrix_eq_sum j, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [smul_smul]
  have h3 : (arr.cVal (j.val + 1) : ℝ) • G.distMatrix (j.val + 1) =
      ∑ r : Fin (ρ + 1),
        (if hjρ : j.val + 1 ≤ ρ then
          (arr.cVal (j.val + 1) : ℝ) * P r ⟨j.val + 1, by omega⟩
        else 0) • E r := by
    by_cases hjρ : j.val + 1 ≤ ρ
    · simp only [hjρ, ↓reduceDIte]
      rw [h.distMatrix_eq_sum ⟨j.val + 1, by omega⟩, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [smul_smul]
    · simp only [hjρ, ↓reduceDIte, zero_smul, Finset.sum_const_zero]
      rw [arr.cVal_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul]
  rw [hlhs, h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at hrhs
  have hdiff : ∑ r : Fin (ρ + 1),
      (P r ⟨1, Nat.succ_lt_succ hρ⟩ * P r j -
        ((if hj0 : 0 < j.val then
            (arr.bVal (j.val - 1) : ℝ) * P r ⟨j.val - 1, by omega⟩
          else 0) +
         (arr.aVal k j.val : ℝ) * P r j +
         (if hjρ : j.val + 1 ≤ ρ then
            (arr.cVal (j.val + 1) : ℝ) * P r ⟨j.val + 1, by omega⟩
          else 0))) • E r = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, add_smul]
    rw [← hrhs, sub_self]
  exact sub_eq_zero.mp ((h.idemp_linear_eq_zero_iff _).mp hdiff i)

/-- Duality relation $Q_{ji} k_j = m_i P_{ij}$ where $k_j = |\Gamma_j(u_0)|$ and $m_i = Q_{0i}$. -/
theorem Q_mul_sphere_card [Fintype V] {G : SimpleGraph V} {k ρ : ℕ}
    {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr)
    {E : Fin (ρ + 1) → Matrix V V ℝ} {P Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ}
    (h : G.IsBoseMesnerBasis ρ E P Q) (u₀ : V) (i j : Fin (ρ + 1)) :
    Q j i * ((G.distSphereFinset u₀ j.val).card : ℝ) = Q ⟨0, Nat.zero_lt_succ ρ⟩ i * P i j := by
  classical
  have _ : Nonempty V := h.connected.nonempty
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hlhs_tr : (G.distMatrix j.val * ((Fintype.card V : ℝ) • E i)).trace =
      (Fintype.card V : ℝ) * (P i j * Q ⟨0, Nat.zero_lt_succ ρ⟩ i) := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, h.distMatrix_eq_sum j, Finset.sum_mul,
      Finset.sum_eq_single i]
    · rw [Matrix.smul_mul, h.idemp_mul i i, ite_eq_left rfl, Matrix.trace_smul, smul_eq_mul,
        ← h.Q_zero_row i]
    · intro r _ hri
      rw [Matrix.smul_mul, h.idemp_mul r i, ite_eq_right hri, smul_zero]
    · intro hm; exact (hm (Finset.mem_univ i)).elim
  have hrhs_tr : (G.distMatrix j.val * ((Fintype.card V : ℝ) • E i)).trace =
      (Fintype.card V : ℝ) * (Q j i * ((G.distSphereFinset u₀ j.val).card : ℝ)) := by
    rw [h.card_smul_idemp_eq_sum i, Matrix.mul_sum, Matrix.trace_sum, Finset.sum_eq_single j]
    · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      have hjj : (G.distMatrix j.val * G.distMatrix j.val).trace =
          (Fintype.card V : ℝ) * ((G.distSphereFinset u₀ j.val).card : ℝ) := by
        simp only [Matrix.trace, Matrix.diag_apply, distMatrix_mul_apply]
        have hrow : ∀ u : V, ((Finset.univ.filter fun w : V ↦
            G.edist u w = (j.val : ℕ∞) ∧ G.edist w u = (j.val : ℕ∞)).card : ℝ) =
            ((G.distSphereFinset u₀ j.val).card : ℝ) := by
          intro u
          have hf : (Finset.univ.filter fun w : V ↦
              G.edist u w = (j.val : ℕ∞) ∧ G.edist w u = (j.val : ℕ∞)) =
              G.distSphereFinset u j.val := by
            ext w; simp [mem_distSphereFinset, edist_comm]
          rw [hf, hG.card_distSphereFinset_eq_of_le_diam u (Nat.lt_succ_iff.mp j.isLt),
            ← hG.card_distSphereFinset_eq_of_le_diam u₀ (Nat.lt_succ_iff.mp j.isLt)]
        simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hjj, ← mul_assoc, mul_comm (Q j i), mul_assoc]
    · intro r _ hrj
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      have hjr : (G.distMatrix j.val * G.distMatrix r.val).trace = 0 := by
        simp only [Matrix.trace, Matrix.diag_apply, distMatrix_mul_apply]
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        have hemp : (Finset.univ.filter fun w : V ↦
            G.edist u w = (j.val : ℕ∞) ∧ G.edist w u = (r.val : ℕ∞)) = ∅ := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          intro h1 h2; rw [edist_comm, h1] at h2
          exact hrj (Fin.ext (Nat.cast_injective h2.symm))
        simp [hemp]
      rw [hjr, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ j)).elim
  have heq := mul_left_cancel₀ hcard_ne (hrhs_tr.symm.trans hlhs_tr)
  linarith

/-- Multiplicity identity $m_i \sum_{j=0}^\rho P_{ij}^2 / k_j = |V|$. -/
theorem multiplicity_sum [Fintype V] {G : SimpleGraph V} {k ρ : ℕ}
    {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr)
    {E : Fin (ρ + 1) → Matrix V V ℝ} {P Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ}
    (h : G.IsBoseMesnerBasis ρ E P Q) (u₀ : V) (i : Fin (ρ + 1)) :
    Q ⟨0, Nat.zero_lt_succ ρ⟩ i *
      ∑ j : Fin (ρ + 1), (P i j) ^ 2 / ((G.distSphereFinset u₀ j.val).card : ℝ) =
      (Fintype.card V : ℝ) := by
  have hPQ := h.P_mul_Q i i
  rw [ite_eq_left rfl] at hPQ
  rw [Finset.mul_sum, ← hPQ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hkj_pos : (0 : ℝ) < ((G.distSphereFinset u₀ j.val).card : ℝ) := by
    exact_mod_cast hG.card_distSphereFinset_pos_of_le_diam u₀ (Nat.lt_succ_iff.mp j.isLt)
  have hkj_ne : ((G.distSphereFinset u₀ j.val).card : ℝ) ≠ 0 := hkj_pos.ne'
  have hQ := h.Q_mul_sphere_card hG u₀ i j
  calc Q ⟨0, Nat.zero_lt_succ ρ⟩ i * ((P i j) ^ 2 / ((G.distSphereFinset u₀ j.val).card : ℝ))
      = (Q ⟨0, Nat.zero_lt_succ ρ⟩ i * P i j) * P i j /
          ((G.distSphereFinset u₀ j.val).card : ℝ) := by ring
    _ = (Q j i * ((G.distSphereFinset u₀ j.val).card : ℝ)) * P i j /
          ((G.distSphereFinset u₀ j.val).card : ℝ) := by rw [← hQ]
    _ = P i j * Q j i := by
          rw [mul_comm (Q j i), mul_assoc, mul_div_cancel_left₀ _ hkj_ne, mul_comm]

end IsBoseMesnerBasis

/-! ### 3. Unconditional Existence of Bose–Mesner Bases and Witnesses -/

section Existence

open scoped Matrix

private noncomputable def spectralProj {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (θ : ℝ) : Matrix V V ℝ :=
  (hA.eigenvectorUnitary : Matrix V V ℝ) *
    Matrix.diagonal (fun x ↦ if hA.eigenvalues x = θ then (1 : ℝ) else 0) *
    (hA.eigenvectorUnitary : Matrix V V ℝ)ᵀ

private lemma spectralProj_transpose {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (θ : ℝ) :
    (spectralProj hA θ).transpose = spectralProj hA θ := by
  have hDtr : (Matrix.diagonal (fun x : V ↦ if hA.eigenvalues x = θ then (1 : ℝ) else 0))ᵀ =
      Matrix.diagonal (fun x : V ↦ if hA.eigenvalues x = θ then (1 : ℝ) else 0) := by
    ext x y; by_cases hxy : x = y <;> simp [Matrix.transpose_apply, hxy, eq_comm]
  simp only [spectralProj, Matrix.transpose_mul, Matrix.transpose_transpose, hDtr, mul_assoc]

private lemma spectralProj_mul {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (θ θ' : ℝ) :
    spectralProj hA θ * spectralProj hA θ' = if θ = θ' then spectralProj hA θ else 0 := by
  set U : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ)
  have hUU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hA.eigenvectorUnitary
  set D := Matrix.diagonal (fun x : V ↦ if hA.eigenvalues x = θ then (1 : ℝ) else 0)
  set D' := Matrix.diagonal (fun x : V ↦ if hA.eigenvalues x = θ' then (1 : ℝ) else 0)
  calc (U * D * Uᵀ) * (U * D' * Uᵀ)
      = U * (D * ((Uᵀ * U) * D')) * Uᵀ := by simp only [mul_assoc]
    _ = U * (D * D') * Uᵀ := by rw [hUU, one_mul]
    _ = if θ = θ' then U * D * Uᵀ else 0 := by
        by_cases hθ : θ = θ'
        · subst hθ
          have hDD : D * D = D := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 1; ext x; split_ifs <;> ring
          rw [ite_eq_left rfl, hDD]
        · rw [ite_eq_right hθ]
          have hDD' : D * D' = 0 := by
            rw [Matrix.diagonal_mul_diagonal]
            have hzero : (fun x : V ↦
                (if hA.eigenvalues x = θ then (1 : ℝ) else 0) *
                (if hA.eigenvalues x = θ' then (1 : ℝ) else 0)) = 0 := by
              ext x; dsimp only [Pi.zero_apply]; split_ifs with h1 h2
              · exact (hθ (h1.symm.trans h2)).elim
              · ring
              · ring
              · ring
            rw [hzero]; exact Matrix.diagonal_zero
          rw [hDD', Matrix.mul_zero, Matrix.zero_mul]

private lemma sum_spectralProj {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    ∑ θ ∈ Finset.univ.image hA.eigenvalues, spectralProj hA θ = 1 := by
  set U : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ)
  have hUU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hA.eigenvectorUnitary
  simp only [spectralProj, ← Finset.sum_mul, ← Finset.mul_sum]
  have hdiag : ∑ θ ∈ Finset.univ.image hA.eigenvalues,
      Matrix.diagonal (fun x : V ↦ if hA.eigenvalues x = θ then (1 : ℝ) else 0) = 1 := by
    ext x y
    rw [Matrix.sum_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy
      simp only [Matrix.diagonal_apply_eq, ↓reduceIte]
      rw [Finset.sum_eq_single (hA.eigenvalues x)]
      · simp
      · intro θ _ hne; simp [Ne.symm hne]
      · intro hm; exact (hm (Finset.mem_image_of_mem _ (Finset.mem_univ x))).elim
    · simp only [Matrix.diagonal_apply_ne _ hxy, Finset.sum_const_zero, hxy, ↓reduceIte]
  rw [hdiag, Matrix.mul_one, hUU]

private lemma spectralProj_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) {θ : ℝ}
    (hθ : θ ∈ Finset.univ.image hA.eigenvalues) : spectralProj hA θ ≠ 0 := by
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hθ
  set U : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ)
  have hUU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hA.eigenvectorUnitary
  intro hzero
  have hconj : Uᵀ * spectralProj hA (hA.eigenvalues x) * U = 0 := by
    rw [hzero, Matrix.mul_zero, Matrix.zero_mul]
  set D := Matrix.diagonal (fun y : V ↦ if hA.eigenvalues y = hA.eigenvalues x then (1 : ℝ) else 0)
  have hdiag : Uᵀ * spectralProj hA (hA.eigenvalues x) * U = D := by
    dsimp only [spectralProj, D]
    calc Uᵀ * (U * D * Uᵀ) * U
        = (Uᵀ * U) * D * (Uᵀ * U) := by simp only [mul_assoc]
      _ = D := by rw [hUU, one_mul, mul_one]
  rw [hdiag] at hconj
  have hxx := congrFun (congrFun hconj x) x
  simp [D] at hxx

private lemma A_mul_spectralProj {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (θ : ℝ) :
    A * spectralProj hA θ = θ • spectralProj hA θ := by
  set U : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ)
  have hUU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hA.spectral_theorem
  calc A * spectralProj hA θ
      = U * (Matrix.diagonal hA.eigenvalues * ((Uᵀ * U) *
          Matrix.diagonal (fun x ↦ if hA.eigenvalues x = θ then (1 : ℝ) else 0))) * Uᵀ := by
        conv_lhs => arg 1; rw [hspec]
        simp only [spectralProj, U, mul_assoc]
    _ = U * (Matrix.diagonal hA.eigenvalues *
          Matrix.diagonal (fun x ↦ if hA.eigenvalues x = θ then (1 : ℝ) else 0)) * Uᵀ := by
        rw [hUU, one_mul]
    _ = θ • spectralProj hA θ := by
        dsimp only [spectralProj]
        rw [Matrix.diagonal_mul_diagonal]
        have hd : Matrix.diagonal (fun x : V ↦
            hA.eigenvalues x * if hA.eigenvalues x = θ then (1 : ℝ) else 0) =
            θ • Matrix.diagonal (fun x : V ↦ if hA.eigenvalues x = θ then (1 : ℝ) else 0) := by
          ext x y; by_cases hxy : x = y
          · subst hxy; simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
            split_ifs with h1
            · rw [h1]
            · ring
          · simp [Matrix.diagonal_apply_ne _ hxy]
        rw [hd, Matrix.mul_smul, Matrix.smul_mul]

private lemma aeval_eq_sum_spectralProj {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (p : Polynomial ℝ) :
    Polynomial.aeval A p =
      ∑ θ ∈ Finset.univ.image hA.eigenvalues, (Polynomial.eval θ p) • spectralProj hA θ := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, Polynomial.eval_add, add_smul, Finset.sum_add_distrib, ihp, ihq]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial]
    have hpow : ∀ m : ℕ, A ^ m =
        ∑ θ ∈ Finset.univ.image hA.eigenvalues, (θ ^ m) • spectralProj hA θ := by
      intro m; induction m with
      | zero => simp [sum_spectralProj hA]
      | succ m ihm =>
        rw [pow_succ', ihm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun θ _ ↦ ?_
        rw [Matrix.mul_smul, A_mul_spectralProj hA θ, smul_smul, pow_succ', mul_comm θ]
    rw [hpow n, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun θ _ ↦ by rw [smul_smul]

private lemma exists_poly_spectralProj {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) {θ : ℝ}
    (hθ : θ ∈ Finset.univ.image hA.eigenvalues) :
    ∃ p : Polynomial ℝ, Polynomial.aeval A p = spectralProj hA θ := by
  classical
  let S := Finset.univ.image hA.eigenvalues
  have hinj : Set.InjOn id (S : Set ℝ) := fun _ _ _ _ h ↦ h
  refine ⟨Lagrange.interpolate S id (fun θ' ↦ if θ' = θ then (1 : ℝ) else 0), ?_⟩
  rw [aeval_eq_sum_spectralProj hA, Finset.sum_eq_single θ]
  · change Polynomial.eval (id θ) _ • _ = _
    rw [Lagrange.eval_interpolate_at_node _ hinj hθ]
    simp
  · intro θ' hθ' hne
    change Polynomial.eval (id θ') _ • _ = 0
    rw [Lagrange.eval_interpolate_at_node _ hinj hθ']
    simp [hne]
  · intro hm; exact (hm hθ).elim

private lemma exists_coeffs_pow_distMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k ρ : ℕ} {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr) :
    ∀ m : ℕ, ∃ c : Fin (ρ + 1) → ℝ,
      (G.distMatrix 1) ^ m = ∑ j : Fin (ρ + 1), c j • G.distMatrix j.val := by
  intro m; induction m with
  | zero =>
    refine ⟨fun j ↦ if j.val = 0 then 1 else 0, ?_⟩
    rw [pow_zero, Finset.sum_eq_single ⟨0, Nat.zero_lt_succ ρ⟩]
    · simp [distMatrix_zero]
    · intro j _ hne; have hv : j.val ≠ 0 := fun h ↦ hne (Fin.ext h); simp [hv]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  | succ m ihm =>
    obtain ⟨c, hc⟩ := ihm
    rw [pow_succ', hc, Finset.mul_sum]
    have hstep : ∀ j : Fin (ρ + 1),
        G.distMatrix 1 * (c j • G.distMatrix j.val) =
          ∑ r : Fin (ρ + 1),
            (c j *
              ((if r.val + 1 = j.val then (arr.bVal r.val : ℝ) else 0) +
               (if r.val = j.val then (arr.aVal k r.val : ℝ) else 0) +
               (if j.val + 1 = r.val then (arr.cVal r.val : ℝ) else 0))) •
              G.distMatrix r.val := by
      intro j
      rw [Matrix.mul_smul, hG.distMatrix_one_mul j.val]
      have h1 : (if 0 < j.val then (arr.bVal (j.val - 1) : ℝ) • G.distMatrix (j.val - 1) else 0) =
          ∑ r : Fin (ρ + 1),
            (if r.val + 1 = j.val then (arr.bVal r.val : ℝ) else 0) • G.distMatrix r.val := by
        by_cases hj0 : 0 < j.val
        · rw [ite_eq_left hj0, Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
          · have hsub : j.val - 1 + 1 = j.val := by omega
            simp [hsub]
          · intro r _ hne
            have hval : r.val ≠ j.val - 1 := fun h ↦ hne (Fin.ext h)
            have hv : r.val + 1 ≠ j.val := by omega
            simp [hv]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · rw [ite_eq_right hj0]
          exact (Finset.sum_eq_zero fun r _ ↦ by simp [show r.val + 1 ≠ j.val by omega]).symm
      have h2 : (arr.aVal k j.val : ℝ) • G.distMatrix j.val =
          ∑ r : Fin (ρ + 1),
            (if r.val = j.val then (arr.aVal k r.val : ℝ) else 0) • G.distMatrix r.val := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro r _ hne; have hv : r.val ≠ j.val := fun h ↦ hne (Fin.ext h); simp [hv]
        · intro hm; exact (hm (Finset.mem_univ j)).elim
      have h3 : (arr.cVal (j.val + 1) : ℝ) • G.distMatrix (j.val + 1) =
          ∑ r : Fin (ρ + 1),
            (if j.val + 1 = r.val then (arr.cVal r.val : ℝ) else 0) • G.distMatrix r.val := by
        by_cases hjρ : j.val + 1 ≤ ρ
        · rw [Finset.sum_eq_single ⟨j.val + 1, by omega⟩]
          · simp
          · intro r _ hne
            have hv : j.val + 1 ≠ r.val := fun h ↦ hne (Fin.ext h.symm)
            simp [hv]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · have hgt : ρ < j.val + 1 := by omega
          rw [arr.cVal_eq_zero_of_lt hgt, distMatrix_eq_zero_of_diam_lt hG hgt, Nat.cast_zero,
            zero_smul]
          exact (Finset.sum_eq_zero fun r _ ↦ by simp [show j.val + 1 ≠ r.val by omega]).symm
      rw [h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      module
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine ⟨fun r ↦ ∑ j : Fin (ρ + 1), c j *
      ((if r.val + 1 = j.val then (arr.bVal r.val : ℝ) else 0) +
       (if r.val = j.val then (arr.aVal k r.val : ℝ) else 0) +
       (if j.val + 1 = r.val then (arr.cVal r.val : ℝ) else 0)), ?_⟩
    refine Finset.sum_congr rfl fun r _ ↦ by rw [Finset.sum_smul]

private lemma exists_coeffs_aeval_distMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k ρ : ℕ} {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr)
    (p : Polynomial ℝ) :
    ∃ c : Fin (ρ + 1) → ℝ,
      Polynomial.aeval (G.distMatrix 1) p = ∑ j : Fin (ρ + 1), c j • G.distMatrix j.val := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    obtain ⟨cp, hcp⟩ := ihp; obtain ⟨cq, hcq⟩ := ihq
    refine ⟨fun j ↦ cp j + cq j, ?_⟩
    simp only [map_add, hcp, hcq, add_smul, Finset.sum_add_distrib]
  | monomial n a =>
    obtain ⟨c, hc⟩ := exists_coeffs_pow_distMatrix hG n
    refine ⟨fun j ↦ a * c j, ?_⟩
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_pow, Polynomial.aeval_X, hc,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]

private lemma exists_poly_distMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k ρ : ℕ} {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr) :
    ∀ {j : ℕ}, j ≤ ρ →
      ∃ q : Polynomial ℝ, G.distMatrix j = Polynomial.aeval (G.distMatrix 1) q := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    rcases j with _ | _ | j'
    · exact ⟨1, by simp [distMatrix_zero]⟩
    · exact ⟨Polynomial.X, by simp⟩
    · have hc_pos : 0 < arr.cVal (j' + 2) := hG.cVal_pos_of_pos_le (by omega) hj
      have hc_ne : (arr.cVal (j' + 2) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
      obtain ⟨q0, hq0⟩ := ih j' (by omega) (by omega)
      obtain ⟨q1, hq1⟩ := ih (j' + 1) (by omega) (by omega)
      have hrec := hG.distMatrix_one_mul (j' + 1)
      simp only [Nat.succ_pos, ite_true, Nat.add_sub_cancel] at hrec
      refine ⟨Polynomial.C ((arr.cVal (j' + 2) : ℝ)⁻¹) *
        (Polynomial.X * q1 - Polynomial.C (arr.bVal j' : ℝ) * q0 -
          Polynomial.C (arr.aVal k (j' + 1) : ℝ) * q1), ?_⟩
      simp only [map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, ← hq0, ← hq1]
      have hdiff : (arr.cVal (j' + 2) : ℝ) • G.distMatrix (j' + 2) =
          G.distMatrix 1 * G.distMatrix (j' + 1) -
          (arr.bVal j' : ℝ) • G.distMatrix j' -
          (arr.aVal k (j' + 1) : ℝ) • G.distMatrix (j' + 1) := by
        rw [hrec]; abel
      rw [← hdiff, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]

/-- Every finite distance-regular graph `G.IsDistanceRegular k ρ arr` admits a Bose–Mesner
primitive idempotent basis `(E, P, Q)` whose eigenvalues `θ_i = P i 1` are in strictly
descending order (`i < j → P j ⟨1, _⟩ < P i ⟨1, _⟩`) when `0 < ρ`. -/
theorem IsDistanceRegular.exists_isBoseMesnerBasis [Fintype V] {G : SimpleGraph V} {k ρ : ℕ}
    {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr) :
    ∃ (E : Fin (ρ + 1) → Matrix V V ℝ) (P Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ),
      G.IsBoseMesnerBasis ρ E P Q ∧
      ∀ (hρ : 0 < ρ) (i j : Fin (ρ + 1)), i < j →
        P j ⟨1, Nat.succ_lt_succ hρ⟩ < P i ⟨1, Nat.succ_lt_succ hρ⟩ := by
  classical
  set A : Matrix V V ℝ := G.distMatrix 1
  have hA : A.IsHermitian := by
    ext u v; simp [A, Matrix.conjTranspose_apply, distMatrix_apply, edist_comm]
  let S : Finset ℝ := Finset.univ.image hA.eigenvalues
  have hproj_lin : LinearIndependent ℝ (fun θ : S ↦ spectralProj hA θ.val) := by
    rw [Fintype.linearIndependent_iff]
    intro c hsum θ
    have hmul : (∑ θ' : S, c θ' • spectralProj hA θ'.val) * spectralProj hA θ.val = 0 := by
      rw [hsum, Matrix.zero_mul]
    rw [Finset.sum_mul, Finset.sum_eq_single θ] at hmul
    · rw [Matrix.smul_mul, spectralProj_mul hA, ite_eq_left rfl] at hmul
      exact (smul_eq_zero.mp hmul).resolve_right (spectralProj_ne_zero hA θ.property)
    · intro θ' _ hne
      have hne' : θ'.val ≠ θ.val := fun h ↦ hne (Subtype.ext h)
      rw [Matrix.smul_mul, spectralProj_mul hA, ite_eq_right hne', smul_zero]
    · intro hm; exact (hm (Finset.mem_univ θ)).elim
  have hdist_lin : LinearIndependent ℝ (fun j : Fin (ρ + 1) ↦ G.distMatrix j.val) := by
    rw [Fintype.linearIndependent_iff]
    intro c hsum
    exact (hG.connected.distMatrix_linear_eq_zero_iff hG.diam_eq c).mp hsum
  have hspan_eq : Submodule.span ℝ (Set.range fun θ : S ↦ spectralProj hA θ.val) =
      Submodule.span ℝ (Set.range fun j : Fin (ρ + 1) ↦ G.distMatrix j.val) := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨θ, rfl⟩
      obtain ⟨p, hp⟩ := exists_poly_spectralProj hA θ.property
      obtain ⟨c, hc⟩ := exists_coeffs_aeval_distMatrix hG p
      change spectralProj hA θ.val ∈
        Submodule.span ℝ (Set.range fun j : Fin (ρ + 1) ↦ G.distMatrix j.val)
      rw [← hp, hc]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      obtain ⟨q, hq⟩ := exists_poly_distMatrix hG (Nat.lt_succ_iff.mp j.isLt)
      change G.distMatrix j.val ∈ Submodule.span ℝ (Set.range fun θ : S ↦ spectralProj hA θ.val)
      rw [hq, aeval_eq_sum_spectralProj hA, ← Finset.sum_coe_sort S]
      exact Submodule.sum_mem _ fun θ _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨θ, rfl⟩)
  have hScard : S.card = ρ + 1 := by
    have h1 := finrank_span_eq_card hproj_lin
    have h2 := finrank_span_eq_card hdist_lin
    rw [hspan_eq] at h1
    simp only [Fintype.card_coe, Fintype.card_fin] at h1 h2
    exact h1.symm.trans h2
  let SD : Finset ℝᵒᵈ := S.image OrderDual.toDual
  have hSDcard : SD.card = ρ + 1 := by
    rw [Finset.card_image_of_injective _ OrderDual.toDual.injective, hScard]
  let φ : Fin (ρ + 1) ≃o SD := SD.orderIsoOfFin hSDcard
  let θ_seq : Fin (ρ + 1) → ℝ := fun i ↦ OrderDual.ofDual (φ i).val
  have hθ_mem : ∀ i : Fin (ρ + 1), θ_seq i ∈ S := by
    intro i
    obtain ⟨θ, hθ, heq⟩ := Finset.mem_image.mp (φ i).property
    simpa [θ_seq, ← heq] using hθ
  have hθ_anti : ∀ {i j : Fin (ρ + 1)}, i < j → θ_seq j < θ_seq i := by
    intro i j hij
    exact φ.strictMono hij
  have hθ_inj : Function.Injective θ_seq := by
    intro i j heq
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd heq (hθ_anti hlt).ne'
    · rfl
    · exact absurd heq.symm (hθ_anti hgt).ne'
  have hθ_bij : ∀ θ ∈ S, ∃ i : Fin (ρ + 1), θ_seq i = θ := by
    intro θ hθ
    have hmem : OrderDual.toDual θ ∈ SD := Finset.mem_image_of_mem _ hθ
    refine ⟨φ.symm ⟨OrderDual.toDual θ, hmem⟩, ?_⟩
    simp [θ_seq]
  let E : Fin (ρ + 1) → Matrix V V ℝ := fun i ↦ spectralProj hA (θ_seq i)
  choose q hq using fun j : Fin (ρ + 1) ↦ exists_poly_distMatrix hG (Nat.lt_succ_iff.mp j.isLt)
  let P : Fin (ρ + 1) → Fin (ρ + 1) → ℝ := fun i j ↦ Polynomial.eval (θ_seq i) (q j)
  have hexQ : ∀ j : Fin (ρ + 1), ∃ c : Fin (ρ + 1) → ℝ,
      (Fintype.card V : ℝ) • E j = ∑ i : Fin (ρ + 1), c i • G.distMatrix i.val := by
    intro j
    obtain ⟨p, hp⟩ := exists_poly_spectralProj hA (hθ_mem j)
    obtain ⟨c, hc⟩ := exists_coeffs_aeval_distMatrix hG (Polynomial.C (Fintype.card V : ℝ) * p)
    refine ⟨c, ?_⟩
    rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, hp]
      at hc
    exact hc
  choose Q' hQ' using hexQ
  let Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ := fun i j ↦ Q' j i
  have hQ : ∀ j : Fin (ρ + 1),
      (Fintype.card V : ℝ) • E j = ∑ i : Fin (ρ + 1), Q i j • G.distMatrix i.val := hQ'
  have hsumE : ∑ i : Fin (ρ + 1), E i = G.distMatrix 0 := by
    classical
    rw [distMatrix_zero, ← sum_spectralProj hA]
    refine Finset.sum_bij (fun i _ ↦ θ_seq i) (fun i _ ↦ hθ_mem i)
      (fun _ _ _ _ h ↦ hθ_inj h) (fun θ hθ ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨i, rfl⟩ := hθ_bij θ hθ
    exact ⟨i, Finset.mem_univ i, rfl⟩
  have hAj : ∀ j : Fin (ρ + 1), G.distMatrix j.val = ∑ i : Fin (ρ + 1), P i j • E i := by
    intro j
    rw [hq j, aeval_eq_sum_spectralProj hA]
    refine (Finset.sum_bij (fun i _ ↦ θ_seq i) (fun i _ ↦ hθ_mem i)
      (fun _ _ _ _ h ↦ hθ_inj h) (fun θ hθ ↦ ?_) (fun _ _ ↦ rfl)).symm
    obtain ⟨i, rfl⟩ := hθ_bij θ hθ
    exact ⟨i, Finset.mem_univ i, rfl⟩
  have hP1_eq : ∀ (hρ : 0 < ρ) (i : Fin (ρ + 1)), P i ⟨1, Nat.succ_lt_succ hρ⟩ = θ_seq i := by
    intro hρ i
    have h1 := hAj ⟨1, Nat.succ_lt_succ hρ⟩
    have hmul : A * E i = P i ⟨1, Nat.succ_lt_succ hρ⟩ • E i := by
      dsimp only [A]; rw [h1, Finset.sum_mul, Finset.sum_eq_single i]
      · rw [Matrix.smul_mul, spectralProj_mul hA, ite_eq_left rfl]
      · intro r _ hri
        rw [Matrix.smul_mul, spectralProj_mul hA, ite_eq_right (hθ_inj.ne hri), smul_zero]
      · intro hm; exact (hm (Finset.mem_univ i)).elim
    rw [A_mul_spectralProj hA] at hmul
    have hdiff : (θ_seq i - P i ⟨1, Nat.succ_lt_succ hρ⟩) • E i = 0 := by
      rw [sub_smul, hmul, sub_self]
    exact (sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right
      (spectralProj_ne_zero hA (hθ_mem i)))).symm
  have _ : Nonempty V := hG.connected.nonempty
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := hcard_pos.ne'
  let J : Matrix V V ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ))
  let E' : Matrix V V ℝ := ((Fintype.card V : ℝ)⁻¹) • J
  have hAJ : A * J = (k : ℝ) • J := by
    ext u v
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    dsimp only [J, Matrix.of_apply]
    rw [mul_one]
    simp_rw [A, distMatrix_apply, mul_one]
    have hdeg : (Finset.univ.filter fun w : V ↦ G.edist u w = ((1 : ℕ) : ℕ∞)).card = k := by
      have hf : (Finset.univ.filter fun w : V ↦ G.edist u w = ((1 : ℕ) : ℕ∞)) =
          G.distSphereFinset u 1 := by ext w; simp [mem_distSphereFinset]
      rw [hf, hG.card_distSphereFinset_one u]
    rw [← hdeg, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    split_ifs <;> norm_num
  have hAE' : A * E' = (k : ℝ) • E' := by
    dsimp only [E']; rw [Matrix.mul_smul, hAJ, smul_smul, mul_comm, ← smul_smul]
  have hE'_span : ∃ c : Fin (ρ + 1) → ℝ, E' = ∑ i : Fin (ρ + 1), c i • E i := by
    have hJ : J = ∑ j : Fin (ρ + 1), G.distMatrix j.val :=
      (hG.connected.sum_distMatrix hG.diam_eq).symm
    refine ⟨fun i ↦ ((Fintype.card V : ℝ)⁻¹) * ∑ j : Fin (ρ + 1), P i j, ?_⟩
    calc E' = ((Fintype.card V : ℝ)⁻¹) • ∑ j : Fin (ρ + 1), G.distMatrix j.val := by rw [← hJ]
      _ = ((Fintype.card V : ℝ)⁻¹) • ∑ j : Fin (ρ + 1), ∑ i : Fin (ρ + 1), P i j • E i := by
          simp_rw [hAj]
      _ = ∑ i : Fin (ρ + 1), (((Fintype.card V : ℝ)⁻¹) * ∑ j : Fin (ρ + 1), P i j) • E i := by
          rw [Finset.sum_comm, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_smul, smul_smul]
  obtain ⟨c, hcE'⟩ := hE'_span
  have hci_cond : ∀ i : Fin (ρ + 1), c i ≠ 0 → θ_seq i = (k : ℝ) := by
    intro i hci
    have h1 : E i * (A * E') = (θ_seq i * c i) • E i := by
      have hEA : E i * A = θ_seq i • E i := by
        have htr := congrArg Matrix.transpose (A_mul_spectralProj hA (θ_seq i))
        rw [Matrix.transpose_mul, Matrix.transpose_smul, spectralProj_transpose hA] at htr
        have hAtr : A.transpose = A := distMatrix_transpose G 1
        rwa [hAtr] at htr
      rw [← mul_assoc, hEA, hcE', Matrix.smul_mul, Finset.mul_sum, Finset.sum_eq_single i]
      · rw [Matrix.mul_smul, spectralProj_mul hA, ite_eq_left rfl, smul_smul]
      · intro r _ hri
        rw [Matrix.mul_smul, spectralProj_mul hA, ite_eq_right (hθ_inj.ne hri.symm), smul_zero]
      · intro hm; exact (hm (Finset.mem_univ i)).elim
    have h2 : E i * ((k : ℝ) • E') = ((k : ℝ) * c i) • E i := by
      rw [Matrix.mul_smul, hcE', Finset.mul_sum, Finset.sum_eq_single i]
      · rw [Matrix.mul_smul, spectralProj_mul hA, ite_eq_left rfl, smul_smul]
      · intro r _ hri
        rw [Matrix.mul_smul, spectralProj_mul hA, ite_eq_right (hθ_inj.ne hri.symm), smul_zero]
      · intro hm; exact (hm (Finset.mem_univ i)).elim
    rw [hAE'] at h1
    have hdiff : ((θ_seq i - (k : ℝ)) * c i) • E i = 0 := by
      have hsub : (θ_seq i * c i) • E i - ((k : ℝ) * c i) • E i = 0 := by rw [← h1, h2, sub_self]
      rwa [← sub_smul, ← sub_mul] at hsub
    have hprod := (smul_eq_zero.mp hdiff).resolve_right (spectralProj_ne_zero hA (hθ_mem i))
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hci)
  have hex_i0 : ∃ i₀ : Fin (ρ + 1), c i₀ ≠ 0 := by
    by_contra hall0; push Not at hall0
    have hE'0 : E' = 0 := by rw [hcE']; simp [hall0]
    obtain ⟨u₀⟩ := (inferInstance : Nonempty V)
    have h00 := congrFun (congrFun hE'0 u₀) u₀
    simp [E', J, hcard_ne] at h00
  obtain ⟨i₀, hci₀⟩ := hex_i0
  have hθ_i0 : θ_seq i₀ = (k : ℝ) := hci_cond i₀ hci₀
  have hθ_le_k : ∀ i : Fin (ρ + 1), θ_seq i ≤ (k : ℝ) := by
    intro i
    obtain ⟨p₀, _, hmax⟩ := Finset.exists_max_image Finset.univ
      (fun p : V × V ↦ |E i p.1 p.2|) ⟨(Classical.arbitrary V, Classical.arbitrary V),
        Finset.mem_univ _⟩
    set u₀ : V := p₀.1
    set v₀ : V := p₀.2
    have hM_pos : 0 < |E i u₀ v₀| := by
      by_contra hle; push Not at hle
      have h0 : |E i u₀ v₀| = 0 := le_antisymm hle (abs_nonneg _)
      apply spectralProj_ne_zero hA (hθ_mem i)
      ext u v
      have huv := hmax (u, v) (Finset.mem_univ _)
      change |E i u v| ≤ |E i u₀ v₀| at huv
      rw [h0] at huv
      exact abs_eq_zero.mp (le_antisymm huv (abs_nonneg _))
    have hAE_uv := congrFun (congrFun (A_mul_spectralProj hA (θ_seq i)) u₀) v₀
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hAE_uv
    have habs : |θ_seq i| * |E i u₀ v₀| ≤ (k : ℝ) * |E i u₀ v₀| := by
      rw [← abs_mul, ← hAE_uv]
      calc |∑ w : V, A u₀ w * E i w v₀|
          ≤ ∑ w : V, |A u₀ w * E i w v₀| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ w : V, A u₀ w * |E i w v₀| := by
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [abs_mul, abs_of_nonneg]
            dsimp only [A, distMatrix_apply]; split_ifs <;> norm_num
        _ ≤ ∑ w : V, A u₀ w * |E i u₀ v₀| := by
            refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left
              (hmax (w, v₀) (Finset.mem_univ _)) ?_
            dsimp only [A, distMatrix_apply]; split_ifs <;> norm_num
        _ = (k : ℝ) * |E i u₀ v₀| := by
            rw [← Finset.sum_mul]
            congr 1
            have hdeg :
                (Finset.univ.filter fun w : V ↦ G.edist u₀ w = ((1 : ℕ) : ℕ∞)).card = k := by
              have hf : (Finset.univ.filter fun w : V ↦ G.edist u₀ w = ((1 : ℕ) : ℕ∞)) =
                  G.distSphereFinset u₀ 1 := by ext w; simp [mem_distSphereFinset]
              rw [hf, hG.card_distSphereFinset_one u₀]
            rw [← hdeg, Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            dsimp only [A, distMatrix_apply]; split_ifs <;> norm_num
    have habs_le : |θ_seq i| ≤ (k : ℝ) := le_of_mul_le_mul_right habs hM_pos
    exact (abs_le.mp habs_le).2
  have hi0_eq : i₀ = ⟨0, Nat.zero_lt_succ ρ⟩ := by
    by_contra hne
    have hlt : ⟨0, Nat.zero_lt_succ ρ⟩ < i₀ :=
      Nat.pos_of_ne_zero (fun h ↦ hne (Fin.ext h))
    have h1 := hθ_anti hlt
    have h2 := hθ_le_k ⟨0, Nat.zero_lt_succ ρ⟩
    linarith
  have hc_other : ∀ i : Fin (ρ + 1), i ≠ ⟨0, Nat.zero_lt_succ ρ⟩ → c i = 0 := by
    intro i hne
    by_contra hci
    have hlt : ⟨0, Nat.zero_lt_succ ρ⟩ < i :=
      Nat.pos_of_ne_zero (fun h ↦ hne (Fin.ext h))
    have h1 := hθ_anti hlt
    have h2 := hci_cond i hci
    rw [hi0_eq] at hθ_i0
    linarith
  have hE'_eq : E' = c ⟨0, Nat.zero_lt_succ ρ⟩ • E ⟨0, Nat.zero_lt_succ ρ⟩ := by
    rw [hcE', Finset.sum_eq_single ⟨0, Nat.zero_lt_succ ρ⟩]
    · intro i _ hne; rw [hc_other i hne, zero_smul]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hE'_idem : E' * E' = E' := by
    ext u v
    simp [E', J, Matrix.mul_apply, hcard_ne]
  have hc0_eq : c ⟨0, Nat.zero_lt_succ ρ⟩ = 1 := by
    have h1 : E' * E' = (c ⟨0, Nat.zero_lt_succ ρ⟩ * c ⟨0, Nat.zero_lt_succ ρ⟩) •
        E ⟨0, Nat.zero_lt_succ ρ⟩ := by
      conv_lhs => rw [hE'_eq]
      rw [Matrix.smul_mul, Matrix.mul_smul, spectralProj_mul hA, ite_eq_left rfl, smul_smul]
    rw [hE'_idem, hE'_eq] at h1
    have hdiff : (c ⟨0, Nat.zero_lt_succ ρ⟩ * (c ⟨0, Nat.zero_lt_succ ρ⟩ - 1)) •
        E ⟨0, Nat.zero_lt_succ ρ⟩ = 0 := by
      have hsub : (c ⟨0, Nat.zero_lt_succ ρ⟩ * c ⟨0, Nat.zero_lt_succ ρ⟩) •
          E ⟨0, Nat.zero_lt_succ ρ⟩ -
          c ⟨0, Nat.zero_lt_succ ρ⟩ • E ⟨0, Nat.zero_lt_succ ρ⟩ = 0 := by
        rw [← h1, sub_self]
      rwa [← sub_smul, ← mul_sub_one] at hsub
    have hprod := (smul_eq_zero.mp hdiff).resolve_right
      (spectralProj_ne_zero hA (hθ_mem ⟨0, Nat.zero_lt_succ ρ⟩))
    rcases mul_eq_zero.mp hprod with h0 | h1'
    · rw [hi0_eq] at hci₀; exact (hci₀ h0).elim
    · exact sub_eq_zero.mp h1'
  have hE0 : E ⟨0, Nat.zero_lt_succ ρ⟩ = E' := by rw [hE'_eq, hc0_eq, one_smul]
  refine ⟨E, P, Q, ⟨hG.connected, hG.diam_eq,
    fun j ↦ spectralProj_ne_zero hA (hθ_mem j),
    fun j ↦ spectralProj_transpose hA (θ_seq j),
    fun j r ↦ by
      dsimp only [E]; rw [spectralProj_mul hA]
      by_cases hjr : j = r
      · subst hjr; simp
      · rw [ite_eq_right hjr, ite_eq_right (hθ_inj.ne hjr)],
    hsumE, hE0, hAj, hQ⟩,
    fun hρ i j hij ↦ by rw [hP1_eq hρ i, hP1_eq hρ j]; exact hθ_anti hij⟩

end Existence

/-! ### 4. Non-Vacuity Witnesses (`[Nontrivial]` Carriers) -/

section Witnesses

/-- Positive `[Nontrivial]` witness: $K_3 = \top$ on `Fin 3` admits a Bose–Mesner basis. -/
theorem exists_isBoseMesnerBasis_top_fin_three :
    ∃ (E : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (P Q : Fin 2 → Fin 2 → ℝ),
      (⊤ : SimpleGraph (Fin 3)).IsBoseMesnerBasis 1 E P Q := by
  obtain ⟨E, P, Q, hBM, _⟩ := isDistanceRegular_top_fin_three.exists_isBoseMesnerBasis
  exact ⟨E, P, Q, hBM⟩

/-- Positive `[Nontrivial]` witness: $C_4$ (`cycleGraph 4`) admits a Bose–Mesner basis. -/
theorem exists_isBoseMesnerBasis_cycleGraph_four :
    ∃ (E : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ) (P Q : Fin 3 → Fin 3 → ℝ),
      (cycleGraph 4).IsBoseMesnerBasis 2 E P Q := by
  obtain ⟨E, P, Q, hBM, _⟩ := isDistanceRegular_cycleGraph_four.exists_isBoseMesnerBasis
  exact ⟨E, P, Q, hBM⟩

end Witnesses

end BoseMesnerBasis

end SimpleGraph
