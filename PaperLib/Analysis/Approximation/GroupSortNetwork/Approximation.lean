module

public import PaperLib.Analysis.Approximation.GroupSortNetwork.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# GroupSort Universal Approximation, Complexity Bounds, and Kantorovich–Rubinstein Duality

Constructive uniform approximation of $1$-Lipschitz functions on Euclidean closed balls and compact
sets by scalar-output $\mathrm{GS}_2$ neural networks, explicit polynomial size and logarithmic
depth bounds, and Kantorovich–Rubinstein Wasserstein duality over $\mathrm{GS}_2$:

1. **Constructive binary max-min trees (`reduceMaxNet`, `reduceMinMaxNet`, `maxMinTreeNet`)**:
   selection matrices `evenSelectMatrix`, `oddSelectMatrix`, `pickEvenZero`, `pickOddZero` with
   `Matrix.maxRowL1Norm ≤ 1`, logarithmic-depth pairwise reduction networks computing iterated
   maxima and max-min combinations over power-of-two grids, and the two-stage `maxMinTreeNet`
   architecture in $\mathrm{GS}_2(d)$ with explicit depth and hidden neuron count.
2. **Grid covering, radial projection, and quantitative approximation (`radialProjUnit`,
   `exists_groupSort2_approx_closedBall`, `exists_groupSort2_approx_compact`)**: uniform
   midpoint coverings of Euclidean balls and radial projections onto the unit ball, yielding
   uniform `< η` approximation of every $1$-Lipschitz function on `Metric.closedBall 0 R` and on
   any compact subset of `EuclideanSpace ℝ (Fin d)`, together with explicit
   $O(1 + (\sqrt{d}/\eta)^{d^2})$ size and $O(1 + d^2 \max(0, \log_2(4\sqrt{d}/\eta)))$ depth
   bounds (and unshifted small-scale bounds for $d \ge 1$ and $\eta \le \sqrt{d}$).
3. **Kantorovich–Rubinstein duality over $\mathrm{GS}_2$
   (`wassersteinEDist_one_eq_iSup_groupSort2`)**: finite first moments and finite $W_1$ for
   compactly supported probability measures, and exact representation of $W_1(P, Q)$ as the
   signed and absolute suprema over $\mathrm{GS}_2(d)$.

## Main declarations

* `GroupSortNetwork.evenSelectMatrix`, `GroupSortNetwork.oddSelectMatrix`,
  `GroupSortNetwork.pickEvenZero`, `GroupSortNetwork.pickOddZero`,
  `GroupSortNetwork.reduceMaxNet`, `GroupSortNetwork.reduceMinMaxNet`,
  `GroupSortNetwork.maxMinTreeW₁`, `GroupSortNetwork.maxMinTreeB₁`,
  `GroupSortNetwork.maxMinTreeNet`, `GroupSortNetwork.maxMinTreeNet_evalEuclidean`,
  `GroupSortNetwork.maxMinTreeNet_isNormBounded`.
* `GroupSortNetwork.radialProjUnit`, `GroupSortNetwork.norm_radialProjUnit_le_one`,
  `GroupSortNetwork.norm_sub_radialProjUnit_le`,
  `GroupSortNetwork.exists_groupSort2_approx_closedBall`,
  `GroupSortNetwork.exists_groupSort2_approx_compact_bounds`,
  `GroupSortNetwork.exists_groupSort2_approx_compact`.
* `GroupSortNetwork.hasFiniteMoment_one_of_isCompact_support`,
  `GroupSortNetwork.wassersteinEDist_one_eq_iSup_groupSort2`,
  `GroupSortNetwork.wassersteinEDist_one_eq_iSup_abs_groupSort2`,
  `GroupSortNetwork.wassersteinEDist_one_toReal_eq_sSup_groupSort2`,
  `GroupSortNetwork.wassersteinEDist_one_toReal_eq_sSup_abs_groupSort2`.

## References

* Benjamin Bobbia, Matthias Picard, *Active Learning for Regression based on Wasserstein
  distance and GroupSort Neural Networks*, arXiv:2403.15108 (2024) (source licensed under CC0
  1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Matrix ENNReal NNReal RealInnerProductSpace

namespace GroupSortNetwork

/-! ### 1. Selection Matrices and Constructive Binary Max-Min Trees -/

section MaxMinTrees

private lemma submatrix_cast_mulVec {m n₁ n₂ : ℕ} (h : n₂ = n₁)
    (A : Matrix (Fin m) (Fin n₁) ℝ) (x : Fin n₂ → ℝ) (i : Fin m) :
    (A.submatrix id (Fin.cast h) *ᵥ x) i = (A *ᵥ (x ∘ Fin.cast h.symm)) i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp]
  exact Finset.sum_equiv (finCongr h) (by simp) fun j _ ↦ rfl

private lemma maxRowL1Norm_submatrix_cast_le_one {m n₁ n₂ : ℕ} (h : n₂ = n₁)
    {A : Matrix (Fin m) (Fin n₁) ℝ} (hA : Matrix.maxRowL1Norm A ≤ 1) :
    Matrix.maxRowL1Norm (A.submatrix id (Fin.cast h)) ≤ 1 := by
  rw [Matrix.maxRowL1Norm_le_iff] at hA ⊢
  refine ⟨zero_le_one, fun i ↦ ?_⟩
  have heq : Matrix.rowL1Norm (A.submatrix id (Fin.cast h)) i = Matrix.rowL1Norm A i := by
    simp only [Matrix.rowL1Norm_def, Matrix.submatrix_apply, id_eq]
    exact Finset.sum_equiv (finCongr h) (by simp) fun j _ ↦ rfl
  exact heq.trans_le (hA.2 i)

private lemma maxRowL1Norm_indicator_le_one {m n : ℕ} (f : Fin m → ℕ) :
    Matrix.maxRowL1Norm
      (Matrix.of fun (i : Fin m) (j : Fin n) ↦ if j.val = f i then (1 : ℝ) else 0) ≤ 1 := by
  rw [Matrix.maxRowL1Norm_le_iff]
  refine ⟨zero_le_one, fun i ↦ ?_⟩
  rw [Matrix.rowL1Norm_def]
  by_cases h : f i < n
  · let k : Fin n := ⟨f i, h⟩
    have heq :
        (∑ j : Fin n, ‖Matrix.of (fun i j ↦ if j.val = f i then (1 : ℝ) else 0) i j‖) =
          ∑ j : Fin n, if j = k then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.of_apply]
      by_cases hjk : j = k
      · subst hjk; simp [k]
      · have hjne : j.val ≠ f i := fun hval ↦ hjk (Fin.ext hval); simp [hjk, hjne]
    rw [heq, Finset.sum_ite_eq']; simp
  · have hzero :
        (∑ j : Fin n, ‖Matrix.of (fun i j ↦ if j.val = f i then (1 : ℝ) else 0) i j‖) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [show j.val ≠ f i from fun hval ↦ h (hval ▸ j.isLt)]
    rw [hzero]; exact zero_le_one

private lemma mulVec_indicator_eq {m n : ℕ} (f : Fin m → ℕ) (x : Fin n → ℝ)
    (i : Fin m) (hi : f i < n) :
    (Matrix.of (fun (r : Fin m) (j : Fin n) ↦ if j.val = f r then (1 : ℝ) else 0) *ᵥ x) i =
      x ⟨f i, hi⟩ := by
  let k : Fin n := ⟨f i, hi⟩
  have hsum :
      (Matrix.of (fun (r : Fin m) (j : Fin n) ↦ if j.val = f r then (1 : ℝ) else 0) *ᵥ x) i =
        ∑ j : Fin n, if j = k then x j else 0 := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [Matrix.of_apply]
    by_cases hjk : j = k
    · subst hjk; simp [k]
    · have hjne : j.val ≠ f i := fun hval ↦ hjk (Fin.ext hval); simp [hjk, hjne]
  rw [hsum, Finset.sum_ite_eq']; simp [k]

/-- Matrix selecting the even coordinates `2 * p` from a vector of length `2 * m`. -/
def evenSelectMatrix (m : ℕ) : Matrix (Fin m) (Fin (2 * m)) ℝ :=
  Matrix.of fun p j ↦ if j.val = 2 * p.val then 1 else 0

@[simp] theorem evenSelectMatrix_apply (m : ℕ) (p : Fin m) (j : Fin (2 * m)) :
    evenSelectMatrix m p j = if j.val = 2 * p.val then 1 else 0 := by rfl

theorem evenSelectMatrix_mulVec (m : ℕ) (x : Fin (2 * m) → ℝ) (p : Fin m) :
    (evenSelectMatrix m *ᵥ x) p = x ⟨2 * p.val, by have := p.isLt; omega⟩ :=
  mulVec_indicator_eq (fun q : Fin m ↦ 2 * q.val) x p (by have := p.isLt; omega)

theorem maxRowL1Norm_evenSelectMatrix_le (m : ℕ) :
    Matrix.maxRowL1Norm (evenSelectMatrix m) ≤ 1 :=
  maxRowL1Norm_indicator_le_one (fun p : Fin m ↦ 2 * p.val)

/-- Matrix selecting the odd coordinates `2 * p + 1` from a vector of length `2 * m`. -/
def oddSelectMatrix (m : ℕ) : Matrix (Fin m) (Fin (2 * m)) ℝ :=
  Matrix.of fun p j ↦ if j.val = 2 * p.val + 1 then 1 else 0

@[simp] theorem oddSelectMatrix_apply (m : ℕ) (p : Fin m) (j : Fin (2 * m)) :
    oddSelectMatrix m p j = if j.val = 2 * p.val + 1 then 1 else 0 := by rfl

theorem oddSelectMatrix_mulVec (m : ℕ) (x : Fin (2 * m) → ℝ) (p : Fin m) :
    (oddSelectMatrix m *ᵥ x) p = x ⟨2 * p.val + 1, by have := p.isLt; omega⟩ :=
  mulVec_indicator_eq (fun q : Fin m ↦ 2 * q.val + 1) x p (by have := p.isLt; omega)

theorem maxRowL1Norm_oddSelectMatrix_le (m : ℕ) :
    Matrix.maxRowL1Norm (oddSelectMatrix m) ≤ 1 :=
  maxRowL1Norm_indicator_le_one (fun p : Fin m ↦ 2 * p.val + 1)

/-- Row matrix selecting coordinate `0` from a vector of length `2 * m`. -/
def pickEvenZero (m : ℕ) : Matrix (Fin 1) (Fin (2 * m)) ℝ :=
  Matrix.of fun _ j ↦ if j.val = 0 then 1 else 0

@[simp] theorem pickEvenZero_apply (m : ℕ) (i : Fin 1) (j : Fin (2 * m)) :
    pickEvenZero m i j = if j.val = 0 then 1 else 0 := by rfl

theorem pickEvenZero_mulVec {m : ℕ} (hm : 0 < m) (x : Fin (2 * m) → ℝ) :
    (pickEvenZero m *ᵥ x) 0 = x ⟨0, by omega⟩ :=
  mulVec_indicator_eq (fun _ : Fin 1 ↦ 0) x 0 (by omega)

theorem maxRowL1Norm_pickEvenZero_le (m : ℕ) : Matrix.maxRowL1Norm (pickEvenZero m) ≤ 1 :=
  maxRowL1Norm_indicator_le_one (fun _ : Fin 1 ↦ 0)

/-- Row matrix selecting coordinate `1` from a vector of length `2 * m`. -/
def pickOddZero (m : ℕ) : Matrix (Fin 1) (Fin (2 * m)) ℝ :=
  Matrix.of fun _ j ↦ if j.val = 1 then 1 else 0

@[simp] theorem pickOddZero_apply (m : ℕ) (i : Fin 1) (j : Fin (2 * m)) :
    pickOddZero m i j = if j.val = 1 then 1 else 0 := by rfl

theorem pickOddZero_mulVec {m : ℕ} (hm : 0 < m) (x : Fin (2 * m) → ℝ) :
    (pickOddZero m *ᵥ x) 0 = x ⟨1, by omega⟩ :=
  mulVec_indicator_eq (fun _ : Fin 1 ↦ 1) x 0 (by omega)

theorem maxRowL1Norm_pickOddZero_le (m : ℕ) : Matrix.maxRowL1Norm (pickOddZero m) ≤ 1 :=
  maxRowL1Norm_indicator_le_one (fun _ : Fin 1 ↦ 1)

private lemma block_idx_lt {a b : ℕ} (i : Fin (2 ^ b)) (r : Fin (2 ^ a)) :
    i.val * 2 ^ a + r.val < 2 ^ (a + b) := by
  calc i.val * 2 ^ a + r.val < i.val * 2 ^ a + 2 ^ a := Nat.add_lt_add_left r.isLt _
    _ = (i.val + 1) * 2 ^ a := (Nat.succ_mul i.val _).symm
    _ ≤ 2 ^ b * 2 ^ a := Nat.mul_le_mul_right _ i.isLt
    _ = 2 ^ (a + b) := by ring

private lemma odd_block_idx_lt {a b : ℕ} (i : Fin (2 ^ b)) (r : Fin (2 ^ a)) :
    2 * (i.val * 2 ^ a + r.val) + 1 < 2 * 2 ^ (a + b) := by have := block_idx_lt i r; omega

private lemma two_mul_fin_lt_pow {k : ℕ} (s : Fin (2 ^ k)) : 2 * s.val < 2 ^ (k + 1) := by
  calc 2 * s.val < 2 * 2 ^ k := by omega
    _ = 2 ^ (k + 1) := by ring

private lemma two_mul_add_one_fin_lt_pow {k : ℕ} (s : Fin (2 ^ k)) : 2 * s.val + 1 < 2 ^ (k +
    1) := by
  calc 2 * s.val + 1 < 2 * 2 ^ k := by omega
    _ = 2 ^ (k + 1) := by ring

private lemma block_add_lt_two_mul {a b : ℕ} (i : Fin (2 ^ b)) (r : Fin (2 ^ (a + 1))) :
    i.val * 2 ^ (a + 1) + r.val < 2 * 2 ^ (a + b) := lt_of_lt_of_eq (block_idx_lt i r) (by ring)

private lemma sup'_fin_one (f : Fin (2 ^ 0) → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = f 0 := by
  refine le_antisymm ?_ (Finset.le_sup' f (Finset.mem_univ 0))
  rw [Finset.sup'_le_iff]; intro p _; rw [Fin.eq_zero p]

private lemma inf'_fin_one (f : Fin (2 ^ 0) → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f = f 0 := by
  refine le_antisymm (Finset.inf'_le f (Finset.mem_univ 0)) ?_
  rw [Finset.le_inf'_iff]; intro p _; rw [Fin.eq_zero p]

private lemma sup'_fin_two_mul_cast {k : ℕ} (f : Fin (2 ^ (k + 1)) → ℝ) :
    (Finset.univ.sup' Finset.univ_nonempty fun q : Fin (2 ^ k) ↦
        max (f ⟨2 * q.val, two_mul_fin_lt_pow q⟩)
          (f ⟨2 * q.val + 1, two_mul_add_one_fin_lt_pow q⟩)) =
      Finset.univ.sup' Finset.univ_nonempty f := by
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]; intro q _
    exact max_le (Finset.le_sup' f (Finset.mem_univ _)) (Finset.le_sup' f (Finset.mem_univ _))
  · rw [Finset.sup'_le_iff]; intro p _
    let q : Fin (2 ^ k) := ⟨p.val / 2, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq p.isLt (by ring))⟩
    have hq := Finset.le_sup' (s := Finset.univ) (f := fun q : Fin (2 ^ k) ↦
      max (f ⟨2 * q.val, two_mul_fin_lt_pow q⟩) (f ⟨2 * q.val + 1, two_mul_add_one_fin_lt_pow q⟩))
      (Finset.mem_univ q)
    rcases Nat.even_or_odd' p.val with ⟨c, hc | hc⟩
    · have hpq : p = ⟨2 * q.val, two_mul_fin_lt_pow q⟩ := by ext; simp only [q, hc]; omega
      rw [hpq]; exact (le_max_left _ _).trans hq
    · have hpq : p = ⟨2 * q.val + 1, two_mul_add_one_fin_lt_pow q⟩ := by
        ext; simp only [q, hc]; omega
      rw [hpq]; exact (le_max_right _ _).trans hq

private lemma inf'_fin_two_mul_cast {k : ℕ} (f : Fin (2 ^ (k + 1)) → ℝ) :
    (Finset.univ.inf' Finset.univ_nonempty fun q : Fin (2 ^ k) ↦
        min (f ⟨2 * q.val, two_mul_fin_lt_pow q⟩)
          (f ⟨2 * q.val + 1, two_mul_add_one_fin_lt_pow q⟩)) =
      Finset.univ.inf' Finset.univ_nonempty f := by
  refine le_antisymm ?_ ?_
  · rw [Finset.le_inf'_iff]; intro p _
    let q : Fin (2 ^ k) := ⟨p.val / 2, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq p.isLt (by ring))⟩
    have hq := Finset.inf'_le (s := Finset.univ) (f := fun q : Fin (2 ^ k) ↦
      min (f ⟨2 * q.val, two_mul_fin_lt_pow q⟩) (f ⟨2 * q.val + 1, two_mul_add_one_fin_lt_pow q⟩))
      (Finset.mem_univ q)
    rcases Nat.even_or_odd' p.val with ⟨c, hc | hc⟩
    · have hpq : p = ⟨2 * q.val, two_mul_fin_lt_pow q⟩ := by ext; simp only [q, hc]; omega
      rw [hpq]; exact hq.trans (min_le_left _ _)
    · have hpq : p = ⟨2 * q.val + 1, two_mul_add_one_fin_lt_pow q⟩ := by
        ext; simp only [q, hc]; omega
      rw [hpq]; exact hq.trans (min_le_right _ _)
  · rw [Finset.le_inf'_iff]; intro q _
    exact le_min (Finset.inf'_le f (Finset.mem_univ _)) (Finset.inf'_le f (Finset.mem_univ _))

/-- Binary tree `GroupSortNet 2` reducing `2 ^ b` even coordinates `z ⟨2 * p, _⟩` to their
maximum, with depth `b + 1` and hidden size `≤ 2 * 2 ^ b`. -/
def reduceMaxNet : (b : ℕ) → GroupSortNet 2 (2 * 2 ^ b) 1
  | 0 => .affine (pickEvenZero 1) 0
  | b + 1 =>
    .layer ((evenSelectMatrix (2 * 2 ^ b)).submatrix id (Fin.cast (by ring))) 0 (reduceMaxNet b)

@[simp] theorem reduceMaxNet_depth (b : ℕ) : (reduceMaxNet b).depth = b + 1 := by
  induction b with
  | zero => simp [reduceMaxNet]
  | succ b ih => simp [reduceMaxNet, ih]; omega

theorem reduceMaxNet_size_le (b : ℕ) : (reduceMaxNet b).size ≤ 2 * 2 ^ b := by
  induction b with
  | zero => simp [reduceMaxNet]
  | succ b ih =>
    rw [reduceMaxNet, GroupSortNet.size_layer]
    have hpow : 2 * 2 ^ (b + 1) = 2 * 2 ^ b + 2 * 2 ^ b := by ring
    omega

theorem reduceMaxNet_isInnerNormBounded (b : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    (reduceMaxNet b).IsInnerNormBounded K := by
  induction b with
  | zero =>
    rw [reduceMaxNet, GroupSortNet.isInnerNormBounded_affine]
    exact ⟨maxRowL1Norm_pickEvenZero_le 1, by simpa using hK⟩
  | succ b ih =>
    rw [reduceMaxNet, GroupSortNet.isInnerNormBounded_layer]
    exact ⟨maxRowL1Norm_submatrix_cast_le_one _ (maxRowL1Norm_evenSelectMatrix_le _),
      by simpa using hK, ih⟩

theorem reduceMaxNet_eval (b : ℕ) (z : Fin (2 * 2 ^ b) → ℝ) :
    (reduceMaxNet b).eval z 0 =
      Finset.univ.sup' Finset.univ_nonempty fun p : Fin (2 ^ b) ↦
        z ⟨2 * p.val, by have := p.isLt; omega⟩ := by
  induction b with
  | zero =>
    rw [reduceMaxNet, GroupSortNet.eval_affine, Pi.add_apply, Pi.zero_apply, add_zero,
      pickEvenZero_mulVec zero_lt_one, sup'_fin_one]
    rfl
  | succ b ih =>
    rw [reduceMaxNet, GroupSortNet.eval_layer, ih]
    let W := (evenSelectMatrix (2 * 2 ^ b)).submatrix id
      (Fin.cast (by ring : 2 * 2 ^ (b + 1) = 2 * (2 * 2 ^ b)))
    refine Eq.trans (Finset.sup'_congr Finset.univ_nonempty rfl fun q _ ↦ ?_)
      (sup'_fin_two_mul_cast fun p : Fin (2 ^ (b + 1)) ↦ z ⟨2 * p.val, by have := p.isLt; omega⟩)
    rw [add_zero, groupSort_two_even _ q.val q.isLt, submatrix_cast_mulVec, evenSelectMatrix_mulVec,
      submatrix_cast_mulVec, evenSelectMatrix_mulVec]
    rfl

/-- Binary tree `GroupSortNet 2` reducing `2 ^ b` blocks of `2 ^ a` odd coordinates
`z ⟨2 * (i * 2 ^ a + r) + 1, _⟩` to `max'_{i < 2^b} min'_{r < 2^a}`, with depth `a + b + 1` and
hidden size `≤ 2 * 2 ^ (a + b)`. -/
def reduceMinMaxNet : (a b : ℕ) → GroupSortNet 2 (2 * 2 ^ (a + b)) 1
  | 0, 0 => .affine (pickOddZero 1) 0
  | 0, b + 1 =>
    .layer ((oddSelectMatrix (2 * 2 ^ b)).submatrix id (Fin.cast (by ring))) 0 (reduceMaxNet b)
  | a + 1, b =>
    .layer ((oddSelectMatrix (2 * 2 ^ (a + b))).submatrix id (Fin.cast (by ring))) 0
      (reduceMinMaxNet a b)

@[simp] theorem reduceMinMaxNet_depth (a b : ℕ) :
    (reduceMinMaxNet a b).depth = a + b + 1 := by
  induction a generalizing b with
  | zero => cases b with | zero => simp [reduceMinMaxNet] | succ b => simp [reduceMinMaxNet]; omega
  | succ a ih => simp [reduceMinMaxNet, ih]; omega

theorem reduceMinMaxNet_size_le (a b : ℕ) :
    (reduceMinMaxNet a b).size ≤ 2 * 2 ^ (a + b) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp [reduceMinMaxNet]
    | succ b =>
      rw [reduceMinMaxNet, GroupSortNet.size_layer]
      have hmax := reduceMaxNet_size_le b
      have hpow : 2 * 2 ^ (0 + (b + 1)) = 2 * 2 ^ b + 2 * 2 ^ b := by ring
      omega
  | succ a ih =>
    rw [reduceMinMaxNet, GroupSortNet.size_layer]
    have hrec := ih b
    have hpow : 2 * 2 ^ (a + 1 + b) = 2 * 2 ^ (a + b) + 2 * 2 ^ (a + b) := by ring
    omega

theorem reduceMinMaxNet_isInnerNormBounded (a b : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    (reduceMinMaxNet a b).IsInnerNormBounded K := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero =>
      rw [reduceMinMaxNet, GroupSortNet.isInnerNormBounded_affine]
      exact ⟨maxRowL1Norm_pickOddZero_le 1, by simpa using hK⟩
    | succ b =>
      rw [reduceMinMaxNet, GroupSortNet.isInnerNormBounded_layer]
      exact ⟨maxRowL1Norm_submatrix_cast_le_one _ (maxRowL1Norm_oddSelectMatrix_le _),
        by simpa using hK, reduceMaxNet_isInnerNormBounded b hK⟩
  | succ a ih =>
    rw [reduceMinMaxNet, GroupSortNet.isInnerNormBounded_layer]
    exact ⟨maxRowL1Norm_submatrix_cast_le_one _ (maxRowL1Norm_oddSelectMatrix_le _),
      by simpa using hK, ih b⟩

theorem reduceMinMaxNet_eval (a b : ℕ) (z : Fin (2 * 2 ^ (a + b)) → ℝ) :
    (reduceMinMaxNet a b).eval z 0 =
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin (2 ^ b) ↦
        Finset.univ.inf' Finset.univ_nonempty fun r : Fin (2 ^ a) ↦
          z ⟨2 * (i.val * 2 ^ a + r.val) + 1, by
            have h1 : i.val * 2 ^ a + r.val < 2 ^ (a + b) := by
              calc i.val * 2 ^ a + r.val < i.val * 2 ^ a + 2 ^ a := Nat.add_lt_add_left r.isLt _
                _ = (i.val + 1) * 2 ^ a := (Nat.succ_mul i.val _).symm
                _ ≤ 2 ^ b * 2 ^ a := Nat.mul_le_mul_right _ i.isLt
                _ = 2 ^ (a + b) := by ring
            omega⟩ := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero =>
      rw [reduceMinMaxNet, GroupSortNet.eval_affine, Pi.add_apply, Pi.zero_apply, add_zero,
        pickOddZero_mulVec zero_lt_one, sup'_fin_one, inf'_fin_one]
      rfl
    | succ b =>
      rw [reduceMinMaxNet, GroupSortNet.eval_layer, reduceMaxNet_eval]
      let W := (oddSelectMatrix (2 * 2 ^ b)).submatrix id
        (Fin.cast (by ring : 2 * 2 ^ (0 + (b + 1)) = 2 * (2 * 2 ^ b)))
      have hpow : 2 * 2 ^ (0 + (b + 1)) = 2 * 2 ^ (b + 1) := by ring
      have hcongr :
          (Finset.univ.sup' Finset.univ_nonempty fun q : Fin (2 ^ b) ↦
              groupSort 2 (W *ᵥ z + 0) ⟨2 * q.val, by have := q.isLt; omega⟩) =
            Finset.univ.sup' Finset.univ_nonempty fun q : Fin (2 ^ b) ↦
              max (z ⟨2 * (2 * q.val) + 1, by have := two_mul_fin_lt_pow q; omega⟩)
                (z ⟨2 * (2 * q.val + 1) + 1, by have := two_mul_add_one_fin_lt_pow q; omega⟩) := by
        refine Finset.sup'_congr Finset.univ_nonempty rfl fun q _ ↦ ?_
        rw [add_zero, groupSort_two_even _ q.val q.isLt, submatrix_cast_mulVec,
            oddSelectMatrix_mulVec,
          submatrix_cast_mulVec, oddSelectMatrix_mulVec]
        rfl
      rw [hcongr, sup'_fin_two_mul_cast fun p : Fin (2 ^ (b + 1)) ↦
        z ⟨2 * p.val + 1, by have := p.isLt; omega⟩]
      refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
      rw [inf'_fin_one]; congr 1; ext; simp
  | succ a ih =>
    rw [reduceMinMaxNet, GroupSortNet.eval_layer, ih b]
    let W := (oddSelectMatrix (2 * 2 ^ (a + b))).submatrix id
      (Fin.cast (by ring : 2 * 2 ^ (a + 1 + b) = 2 * (2 * 2 ^ (a + b))))
    refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
    refine Eq.trans (Finset.inf'_congr Finset.univ_nonempty rfl fun s _ ↦ ?_)
      (inf'_fin_two_mul_cast fun r : Fin (2 ^ (a + 1)) ↦
        z ⟨2 * (i.val * 2 ^ (a + 1) + r.val) + 1, odd_block_idx_lt i r⟩)
    rw [add_zero, groupSort_two_odd _ (i.val * 2 ^ a + s.val) (block_idx_lt i s),
      submatrix_cast_mulVec, oddSelectMatrix_mulVec, submatrix_cast_mulVec, oddSelectMatrix_mulVec]
    have h0 : 2 * (2 * (i.val * 2 ^ a + s.val)) + 1 =
        2 * (i.val * 2 ^ (a + 1) + 2 * s.val) + 1 := by ring
    have h1 : 2 * (2 * (i.val * 2 ^ a + s.val) + 1) + 1 =
        2 * (i.val * 2 ^ (a + 1) + (2 * s.val + 1)) + 1 := by ring
    simp_rw [Function.comp_apply, Fin.cast_mk]
    congr 1 <;> [congr 1; congr 1] <;> ext <;> simp [h0, h1]

/-- First-layer weight matrix for the constructive max-min network `maxMinTreeNet`. -/
def maxMinTreeW₁ {d : ℕ} (a b : ℕ) (u : Fin (2 ^ (a + 1)) → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin (2 * 2 ^ (a + b))) (Fin d) ℝ :=
  Matrix.of fun row j ↦ u ⟨row.val % 2 ^ (a + 1), Nat.mod_lt _ (by positivity)⟩ j

@[simp] theorem maxMinTreeW₁_apply {d : ℕ} (a b : ℕ)
    (u : Fin (2 ^ (a + 1)) → EuclideanSpace ℝ (Fin d))
    (row : Fin (2 * 2 ^ (a + b))) (j : Fin d) :
    maxMinTreeW₁ a b u row j = u ⟨row.val % 2 ^ (a + 1), Nat.mod_lt _ (by positivity)⟩ j := by
  rfl

/-- First-layer bias vector for the constructive max-min network `maxMinTreeNet`. -/
def maxMinTreeB₁ {d : ℕ} (a b : ℕ)
    (u : Fin (2 ^ (a + 1)) → EuclideanSpace ℝ (Fin d))
    (ygrid : Fin (2 ^ b) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : Fin (2 * 2 ^ (a + b)) → ℝ :=
  fun row ↦
    let i : Fin (2 ^ b) :=
      ⟨row.val / 2 ^ (a + 1), Nat.div_lt_of_lt_mul (lt_of_lt_of_eq row.isLt (by ring))⟩
    let r : Fin (2 ^ (a + 1)) := ⟨row.val % 2 ^ (a + 1), Nat.mod_lt _ (by positivity)⟩
    f (ygrid i) - ⟪u r, ygrid i⟫

@[simp] theorem maxMinTreeB₁_apply {d : ℕ} (a b : ℕ)
    (u : Fin (2 ^ (a + 1)) → EuclideanSpace ℝ (Fin d))
    (ygrid : Fin (2 ^ b) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (row : Fin (2 * 2 ^ (a + b))) :
    maxMinTreeB₁ a b u ygrid f row =
      f (ygrid ⟨row.val / 2 ^ (a + 1), Nat.div_lt_of_lt_mul (lt_of_lt_of_eq row.isLt (by ring))⟩) -
        ⟪u ⟨row.val % 2 ^ (a + 1), Nat.mod_lt _ (by positivity)⟩,
          ygrid ⟨row.val / 2 ^ (a +
              1), Nat.div_lt_of_lt_mul (lt_of_lt_of_eq row.isLt (by ring))⟩⟫ := by
  rfl

/-- Constructive `GroupSortNet 2` implementing
`x ↦ max'_{i < 2^b} min'_{r < 2^(a+1)} (f (ygrid i) + ⟪u r, x - ygrid i⟫)`. -/
def maxMinTreeNet {d : ℕ} (a b : ℕ) (u : Fin (2 ^ (a + 1)) → EuclideanSpace ℝ (Fin d))
    (ygrid : Fin (2 ^ b) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : GroupSortNet 2 d 1 :=
  .layer (maxMinTreeW₁ a b u) (maxMinTreeB₁ a b u ygrid f) (reduceMinMaxNet a b)

@[simp] theorem maxMinTreeNet_depth {d : ℕ} (a b : ℕ)
    (u : Fin (2 ^ (a + 1)) → EuclideanSpace ℝ (Fin d))
    (ygrid : Fin (2 ^ b) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    (maxMinTreeNet a b u ygrid f).depth = a + b + 2 := by
  rw [maxMinTreeNet, GroupSortNet.depth_layer, reduceMinMaxNet_depth]; omega

theorem maxMinTreeNet_size_le {d : ℕ} (a b : ℕ)
    (u : Fin (2 ^ (a + 1)) → EuclideanSpace ℝ (Fin d))
    (ygrid : Fin (2 ^ b) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    (maxMinTreeNet a b u ygrid f).size ≤ 2 * 2 ^ (a + 1 + b) := by
  rw [maxMinTreeNet, GroupSortNet.size_layer]
  have hred := reduceMinMaxNet_size_le a b
  have hpow : 2 * 2 ^ (a + 1 + b) = 2 * 2 ^ (a + b) + 2 * 2 ^ (a + b) := by ring
  omega

theorem maxMinTreeNet_isNormBounded {d : ℕ} (a b : ℕ)
    (u : Fin (2 ^ (a + 1)) → EuclideanSpace ℝ (Fin d))
    (ygrid : Fin (2 ^ b) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hu : ∀ r, ‖u r‖ ≤ 1) :
    (maxMinTreeNet a b u ygrid f).IsNormBounded
      (max 1 (Finset.univ.sup' Finset.univ_nonempty
        fun row ↦ |maxMinTreeB₁ a b u ygrid f row|)) := by
  let K := max 1 (Finset.univ.sup' Finset.univ_nonempty
    fun row ↦ |maxMinTreeB₁ a b u ygrid f row|)
  have hK : 0 ≤ K := le_trans zero_le_one (le_max_left _ _)
  rw [maxMinTreeNet, GroupSortNet.isNormBounded_layer]
  refine ⟨?_, ?_, reduceMinMaxNet_isInnerNormBounded a b hK⟩
  · rw [Matrix.maxRowEuclideanNorm_le_iff _ zero_le_one]; intro row
    let r : Fin (2 ^ (a + 1)) := ⟨row.val % 2 ^ (a + 1), Nat.mod_lt _ (by positivity)⟩
    have hrow : WithLp.toLp 2 (maxMinTreeW₁ a b u row) = u r := by
      ext j; simp [maxMinTreeW₁_apply, r]
    calc Real.sqrt (∑ j : Fin d, ‖maxMinTreeW₁ a b u row j‖ ^ 2)
        = ‖WithLp.toLp 2 (maxMinTreeW₁ a b u row)‖ := (EuclideanSpace.norm_eq _).symm
      _ = ‖u r‖ := by rw [hrow]
      _ ≤ 1 := hu r
  · refine (pi_norm_le_iff_of_nonneg hK).mpr fun row ↦ ?_
    rw [Real.norm_eq_abs]
    exact (Finset.le_sup' (f := fun row ↦ |maxMinTreeB₁ a b u ygrid f row|)
      (Finset.mem_univ row)).trans (le_max_right _ _)

theorem maxMinTreeNet_evalEuclidean {d : ℕ} (a b : ℕ)
    (u : Fin (2 ^ (a + 1)) → EuclideanSpace ℝ (Fin d))
    (ygrid : Fin (2 ^ b) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (maxMinTreeNet a b u ygrid f).evalEuclidean x =
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin (2 ^ b) ↦
        Finset.univ.inf' Finset.univ_nonempty fun r : Fin (2 ^ (a + 1)) ↦
          f (ygrid i) + ⟪u r, x - ygrid i⟫ := by
  rw [GroupSortNet.evalEuclidean_apply, maxMinTreeNet, GroupSortNet.eval_layer,
    reduceMinMaxNet_eval]
  let z0 := maxMinTreeW₁ a b u *ᵥ x.ofLp + maxMinTreeB₁ a b u ygrid f
  have hrow :
      ∀ (i : Fin (2 ^ b)) (r : Fin (2 ^ (a + 1))),
        let idx : Fin (2 * 2 ^ (a + b)) := ⟨i.val * 2 ^ (a + 1) + r.val, block_add_lt_two_mul i r⟩
        z0 idx = f (ygrid i) + ⟪u r, x - ygrid i⟫ := by
    intro i r idx
    have hdiv : idx.val / 2 ^ (a + 1) = i.val := by
      dsimp only [idx]
      rw [Nat.add_div_of_dvd_right (dvd_mul_left _ _), Nat.mul_div_cancel _ (by positivity),
        Nat.div_eq_of_lt r.isLt, add_zero]
    have hmod : idx.val % 2 ^ (a + 1) = r.val := by
      dsimp only [idx]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    have hi : (⟨idx.val / 2 ^ (a + 1), Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (by ring))⟩ :
        Fin (2 ^ b)) = i := by ext; exact hdiv
    have hr : (⟨idx.val % 2 ^ (a + 1), Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ (a + 1))) = r := by
      ext; exact hmod
    have hmul : (maxMinTreeW₁ a b u *ᵥ x.ofLp) idx = ⟪u r, x⟫ := by
      rw [Matrix.mulVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [maxMinTreeW₁_apply, hr, mul_comm]
    dsimp only [z0]; rw [Pi.add_apply, hmul, maxMinTreeB₁_apply, hi, hr, inner_sub_right]; ring
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
  refine Eq.trans (Finset.inf'_congr Finset.univ_nonempty rfl fun s _ ↦ ?_)
    (inf'_fin_two_mul_cast fun r : Fin (2 ^ (a + 1)) ↦ f (ygrid i) + ⟪u r, x - ygrid i⟫)
  rw [groupSort_two_odd z0 (i.val * 2 ^ a + s.val) (block_idx_lt i s)]
  let r0 : Fin (2 ^ (a + 1)) := ⟨2 * s.val, two_mul_fin_lt_pow s⟩
  let r1 : Fin (2 ^ (a + 1)) := ⟨2 * s.val + 1, two_mul_add_one_fin_lt_pow s⟩
  have he0 : (⟨2 * (i.val * 2 ^ a + s.val), by have := block_idx_lt i s; omega⟩ :
      Fin (2 * 2 ^ (a + b))) = ⟨i.val * 2 ^ (a + 1) + r0.val, block_add_lt_two_mul i r0⟩ := by
    ext; simp [r0]; ring
  have he1 : (⟨2 * (i.val * 2 ^ a + s.val) + 1, by have := block_idx_lt i s; omega⟩ :
      Fin (2 * 2 ^ (a + b))) = ⟨i.val * 2 ^ (a + 1) + r1.val, block_add_lt_two_mul i r1⟩ := by
    ext; simp [r1]; ring
  rw [he0, he1, hrow i r0, hrow i r1]

end MaxMinTrees

/-! ### 2. Grid Covering, Radial Projection, and Quantitative Approximation -/

section Approximation

/-- Radial projection onto the closed Euclidean unit ball `Metric.closedBall 0 1`. -/
def radialProjUnit {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if ‖v‖ ≤ 1 then v else (‖v‖)⁻¹ • v

@[simp] theorem radialProjUnit_of_norm_le_one {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ ≤ 1) : radialProjUnit v = v := by simp [radialProjUnit, hv]

/-- Radial projection fixes `0`. -/
theorem radialProjUnit_zero (d : ℕ) :
    radialProjUnit (0 : EuclideanSpace ℝ (Fin d)) = 0 := by simp

theorem norm_radialProjUnit_le_one {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖radialProjUnit v‖ ≤ 1 := by
  dsimp only [radialProjUnit]
  split_ifs with hv
  · exact hv
  · have hpos : 0 < ‖v‖ := lt_trans zero_lt_one (lt_of_not_ge hv)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hpos.ne']

theorem norm_sub_radialProjUnit_le {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    ‖u - radialProjUnit v‖ ≤ 2 * ‖u - v‖ := by
  dsimp only [radialProjUnit]
  split_ifs with hv
  · linarith [norm_nonneg (u - v)]
  · have hpos : 0 < ‖v‖ := lt_trans zero_lt_one (lt_of_not_ge hv)
    have hsplit : u - (‖v‖)⁻¹ • v = (u - v) + (1 - (‖v‖)⁻¹) • v := by
      rw [sub_smul, one_smul]; abel
    have h1 : 0 ≤ 1 - (‖v‖)⁻¹ := by
      have : (‖v‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_of_not_ge hv); linarith
    have hnorm2 : ‖(1 - (‖v‖)⁻¹) • v‖ = ‖v‖ - 1 := by
      rw [norm_smul, Real.norm_of_nonneg h1, sub_mul, one_mul, inv_mul_cancel₀ hpos.ne']
    have hrev : ‖v‖ - 1 ≤ ‖u - v‖ := by rw [← hu, norm_sub_rev]; exact norm_sub_norm_le v u
    calc ‖u - (‖v‖)⁻¹ • v‖ ≤ ‖u - v‖ + ‖(1 - (‖v‖)⁻¹) • v‖ := hsplit ▸ norm_add_le _ _
      _ = ‖u - v‖ + (‖v‖ - 1) := by rw [hnorm2]
      _ ≤ ‖u - v‖ + ‖u - v‖ := by linarith
      _ = 2 * ‖u - v‖ := by ring

private noncomputable def midpointCoord (L : ℝ) (K : ℕ) (k : Fin K) : ℝ :=
  -L + (2 * (k.val : ℝ) + 1) * L / (K : ℝ)

private lemma abs_midpointCoord_le {L : ℝ} (hL : 0 ≤ L) {K : ℕ} (hK : 0 < K) (k : Fin K) :
    |midpointCoord L K k| ≤ L := by
  have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hk_lt : ((k.val : ℕ) : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast k.isLt
  have h1 : 0 ≤ (2 * (k.val : ℝ) + 1) * L / (K : ℝ) := by positivity
  have h2 : (2 * (k.val : ℝ) + 1) * L / (K : ℝ) ≤ 2 * L := by rw [div_le_iff₀ hKR]; nlinarith
  rw [midpointCoord]; exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma exists_midpointCoord_dist_le {L : ℝ} (hL : 0 ≤ L) {K : ℕ} (hK : 0 < K)
    {h : ℝ} (hLK : L / (K : ℝ) ≤ h) {t : ℝ} (ht : |t| ≤ L) :
    ∃ k : Fin K, |t - midpointCoord L K k| ≤ h := by
  rcases eq_or_lt_of_le hL with rfl | hLpos
  · refine ⟨⟨0, hK⟩, ?_⟩
    have ht0 : t = 0 := abs_nonpos_iff.mp ht
    rw [midpointCoord, ht0]; norm_num; exact le_trans (by simp) hLK
  have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have ht_mem : t ∈ Set.Icc (-L) L := abs_le.mp ht
  let kNat : ℕ := min (K - 1) (Nat.floor ((t + L) * (K : ℝ) / (2 * L)))
  have hk_lt : kNat < K := (min_le_left _ _).trans_lt (Nat.sub_lt hK zero_lt_one)
  refine ⟨⟨kNat, hk_lt⟩, ?_⟩
  have h0 : 0 ≤ (t + L) * (K : ℝ) / (2 * L) := by
    have : 0 ≤ t + L := by linarith [ht_mem.1]
    positivity
  have hdist : |t - midpointCoord L K ⟨kNat, hk_lt⟩| ≤ L / (K : ℝ) := by
    by_cases hcase : Nat.floor ((t + L) * (K : ℝ) / (2 * L)) ≤ K - 1
    · have hk_eq : kNat = Nat.floor ((t + L) * (K : ℝ) / (2 * L)) := min_eq_right hcase
      have hlo := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * L)).mp (hk_eq ▸ Nat.floor_le h0)
      have hhi := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * L)).mp
        (hk_eq ▸ Nat.lt_floor_add_one _)
      have hlo' : 2 * (kNat : ℝ) * L / (K : ℝ) ≤ t + L := by rw [div_le_iff₀ hKR]; linarith
      have hhi' : t + L ≤ 2 * ((kNat : ℝ) + 1) * L / (K : ℝ) := by rw [le_div_iff₀ hKR]; linarith
      have h1 : (2 * (kNat : ℝ) + 1) * L / (K : ℝ) - L / (K : ℝ) =
          2 * (kNat : ℝ) * L / (K : ℝ) := by ring
      have h2 : (2 * (kNat : ℝ) + 1) * L / (K : ℝ) + L / (K : ℝ) =
          2 * ((kNat : ℝ) + 1) * L / (K : ℝ) := by ring
      exact abs_le.mpr
        ⟨by simp only [midpointCoord]; linarith, by simp only [midpointCoord]; linarith⟩
    · have hge : K ≤ Nat.floor ((t + L) * (K : ℝ) / (2 * L)) := by omega
      have hk_eq : kNat = K - 1 := min_eq_left (by omega)
      have hgeL := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * L)).mp
        ((Nat.cast_le.mpr hge).trans (Nat.floor_le h0))
      have htL : t = L := by nlinarith [ht_mem.2]
      have hkL : (kNat : ℝ) = (K : ℝ) - 1 := by rw [hk_eq, Nat.cast_sub hK, Nat.cast_one]
      have hdiff : t - midpointCoord L K ⟨kNat, hk_lt⟩ = L / (K : ℝ) := by
        simp only [midpointCoord, htL, hkL]; field_simp [hKR.ne']; ring
      rw [hdiff, abs_of_pos (div_pos hLpos hKR)]
  exact hdist.trans hLK

private noncomputable def piFinEquiv (d K : ℕ) : (Fin d → Fin K) ≃ Fin (K ^ d) :=
  Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin d → Fin K) = K ^ d)

private noncomputable def cubeGrid (d : ℕ) (L : ℝ) (K : ℕ) :
    Fin (K ^ d) → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ WithLp.toLp 2 fun j ↦ midpointCoord L K ((piFinEquiv d K).symm i j)

private lemma norm_cubeGrid_le (d : ℕ) {L : ℝ} (hL : 0 ≤ L) {K : ℕ} (hK : 0 < K)
    (i : Fin (K ^ d)) : ‖cubeGrid d L K i‖ ≤ Real.sqrt d * L := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg d)]
  calc ∑ j : Fin d, (cubeGrid d L K i j) ^ 2 ≤ ∑ _j : Fin d, L ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hcoord : |cubeGrid d L K i j| ≤ L := by
          simpa [cubeGrid] using abs_midpointCoord_le hL hK _
        nlinarith [abs_le.mp hcoord]
    _ = (d : ℝ) * L ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

private lemma exists_cubeGrid_dist_le (d : ℕ) {L : ℝ} (hL : 0 ≤ L) {K : ℕ} (hK : 0 < K)
    {h : ℝ} (hLK : L / (K : ℝ) ≤ h) (x : EuclideanSpace ℝ (Fin d)) (hx : ∀ j, |x j| ≤ L) :
    ∃ i : Fin (K ^ d), ‖x - cubeGrid d L K i‖ ≤ Real.sqrt d * h := by
  classical
  choose κ hκ using fun j ↦ exists_midpointCoord_dist_le hL hK hLK (hx j)
  refine ⟨piFinEquiv d K κ, ?_⟩
  have hh : 0 ≤ h := le_trans (by positivity) hLK
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg d)]
  calc ∑ j : Fin d, ((x - cubeGrid d L K (piFinEquiv d K κ)) j) ^ 2 ≤ ∑ _j : Fin d, h ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hj : |x j - cubeGrid d L K (piFinEquiv d K κ) j| ≤ h := by
          simpa [cubeGrid, (piFinEquiv d K).symm_apply_apply] using hκ j
        rw [PiLp.sub_apply]; nlinarith [abs_le.mp hj]
    _ = (d : ℝ) * h ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

private noncomputable def padGrid {α : Type*} {N : ℕ} (hN : 0 < N) (g : Fin N → α) (m : ℕ) :
    Fin (2 ^ m) → α := fun i ↦ g ⟨min i.val (N - 1), by omega⟩

private lemma padGrid_mem {α : Type*} {N : ℕ} (hN : 0 < N) (g : Fin N → α) {m : ℕ}
    (hm : N ≤ 2 ^ m) (j : Fin N) : ∃ i : Fin (2 ^ m), padGrid hN g m i = g j :=
  ⟨⟨j.val, j.isLt.trans_le hm⟩, by simp only [padGrid]; congr 1; ext; exact min_eq_left (by omega)⟩

private lemma two_pow_clog_lt_two_mul {N : ℕ} (hN : 0 < N) : 2 ^ Nat.clog 2 N < 2 * N := by
  cases hc : Nat.clog 2 N with
  | zero => simp; omega
  | succ k =>
    have hnot : ¬ Nat.clog 2 N ≤ k := by omega
    rw [Nat.clog_le_iff_le_pow (by decide)] at hnot
    have hlt : 2 ^ k < N := lt_of_not_ge hnot
    calc 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      _ < 2 * N := by omega

private lemma nat_clog_two_le_logb_add_one {N : ℕ} (hN : 0 < N) :
    (Nat.clog 2 N : ℝ) ≤ Real.logb 2 (N : ℝ) + 1 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  cases hc : Nat.clog 2 N with
  | zero =>
    have hlog := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hN1
    simp only [Nat.cast_zero]; linarith only [hlog]
  | succ k =>
    have hnot : ¬ Nat.clog 2 N ≤ k := by omega
    rw [Nat.clog_le_iff_le_pow (by decide)] at hnot
    have hlt : (2 : ℝ) ^ k < (N : ℝ) := by exact_mod_cast lt_of_not_ge hnot
    have hk_lt : (k : ℝ) < Real.logb 2 (N : ℝ) := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by linarith only [hN1])]
      simpa [Real.rpow_natCast] using hlt
    push_cast; linarith only [hk_lt]

private lemma logb_two_four_eq_two : Real.logb 2 (4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)]; norm_num

private lemma two_le_logb_two_four_mul {x : ℝ} (hx : 1 ≤ x) : 2 ≤ Real.logb 2 (4 * x) := by
  have h4le : (4 : ℝ) ≤ 4 * x := by linarith only [hx]
  have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h4le
  linarith only [hle, logb_two_four_eq_two]

private lemma ceil_grid_step_bound {C r : ℝ} (hC : 0 ≤ C) (hr : 1 ≤ r) :
    let K : ℕ := max 1 (Nat.ceil (C * r))
    0 < K ∧ C * r ≤ (K : ℝ) ∧ (K : ℝ) ≤ (C + 1) * r := by
  intro K
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hcr_le : C * r ≤ (K : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  refine ⟨hK_pos, hcr_le, ?_⟩
  by_cases hceil : Nat.ceil (C * r) ≤ 1
  · dsimp only [K]; rw [max_eq_left hceil, Nat.cast_one]; nlinarith only [hC, hr]
  · have hlt : 1 < Nat.ceil (C * r) := Nat.lt_of_not_ge hceil
    have hceil_lt := Nat.ceil_lt_add_one (mul_nonneg hC (by linarith only [hr]))
    dsimp only [K]; rw [max_eq_right hlt.le]; nlinarith only [hceil_lt, hr]

private lemma size_pow_clog_le {d N M : ℕ} {A η : ℝ} (hN : 0 < N) (hM : 0 < M) (hA : 1 ≤ A)
    (hη : 0 < η) (hηd : η ≤ Real.sqrt d) {k : ℕ} (hk : k ≤ d ^ 2)
    (hprod : (N : ℝ) * (M : ℝ) ≤ A * (Real.sqrt d / η) ^ k) :
    ((2 * 2 ^ (Nat.clog 2 N + 1 + Nat.clog 2 M) : ℕ) : ℝ) ≤
      (16 * A) * (Real.sqrt d / η) ^ (d ^ 2) := by
  have hratio : 1 ≤ Real.sqrt d / η := (one_le_div hη).mpr hηd
  have h2N : (2 ^ Nat.clog 2 N : ℝ) ≤ 2 * (N : ℝ) := by
    exact_mod_cast (two_pow_clog_lt_two_mul hN).le
  have h2M : (2 ^ Nat.clog 2 M : ℝ) ≤ 2 * (M : ℝ) := by
    exact_mod_cast (two_pow_clog_lt_two_mul hM).le
  have hpow_le := pow_le_pow_right₀ hratio hk
  have hpow : (2 * 2 ^ (Nat.clog 2 N + 1 + Nat.clog 2 M) : ℝ) =
      4 * (2 ^ Nat.clog 2 N : ℝ) * (2 ^ Nat.clog 2 M : ℝ) := by ring
  push_cast; rw [hpow]
  calc 4 * (2 ^ Nat.clog 2 N : ℝ) * (2 ^ Nat.clog 2 M : ℝ) ≤ 4 * (2 * (N : ℝ)) * (2 * (M : ℝ)) := by
        gcongr
    _ = 16 * ((N : ℝ) * (M : ℝ)) := by ring
    _ ≤ 16 * (A * (Real.sqrt d / η) ^ k) := by gcongr
    _ ≤ 16 * (A * (Real.sqrt d / η) ^ (d ^ 2)) := by gcongr
    _ = (16 * A) * (Real.sqrt d / η) ^ (d ^ 2) := by ring

private lemma depth_pow_clog_le {d N M k : ℕ} {A η : ℝ} (hd : 1 ≤ d) (hN : 0 < N) (hM : 0 < M)
    (hA : 1 ≤ A) (hη : 0 < η) (hηd : η ≤ Real.sqrt d) (hk : k ≤ d ^ 2)
    (hprod : (N : ℝ) * (M : ℝ) ≤ A * (Real.sqrt d / η) ^ k) :
    ((Nat.clog 2 N + Nat.clog 2 M + 2 : ℕ) : ℝ) ≤
      ((Real.logb 2 A + 4) / 2 + 1) * (d : ℝ) ^ 2 * Real.logb 2 (4 * Real.sqrt d / η) := by
  have hratio : 1 ≤ Real.sqrt d / η := (one_le_div hη).mpr hηd
  have halog := nat_clog_two_le_logb_add_one hN
  have hblog := nat_clog_two_le_logb_add_one hM
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hMpos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have h4_eq : 4 * Real.sqrt d / η = 4 * (Real.sqrt d / η) := mul_div_assoc 4 _ _
  have h4_pos : 0 < 4 * Real.sqrt d / η := by rw [h4_eq]; linarith only [hratio]
  have hpow1 : (Real.sqrt d / η) ^ k ≤ (4 * Real.sqrt d / η) ^ k :=
    pow_le_pow_left₀ (by linarith only [hratio]) (by rw [h4_eq]; linarith only [hratio]) k
  have hprod4 : (N : ℝ) * (M : ℝ) ≤ A * (4 * Real.sqrt d / η) ^ k :=
    hprod.trans (mul_le_mul_of_nonneg_left hpow1 (by linarith only [hA]))
  have hlogNM : Real.logb 2 ((N : ℝ) * (M : ℝ)) ≤
      Real.logb 2 A + (k : ℝ) * Real.logb 2 (4 * Real.sqrt d / η) := by
    calc Real.logb 2 ((N : ℝ) * (M : ℝ)) ≤ Real.logb 2 (A * (4 * Real.sqrt d / η) ^ k) :=
          Real.logb_le_logb_of_le (by norm_num) (mul_pos hNpos hMpos) hprod4
      _ = Real.logb 2 A + Real.logb 2 ((4 * Real.sqrt d / η) ^ k) :=
          Real.logb_mul (by linarith only [hA]) (pow_pos h4_pos k).ne'
      _ = Real.logb 2 A + (k : ℝ) * Real.logb 2 (4 * Real.sqrt d / η) := by rw [Real.logb_pow]
  have hlog_add : Real.logb 2 (N : ℝ) + Real.logb 2 (M : ℝ) =
      Real.logb 2 ((N : ℝ) * (M : ℝ)) := (Real.logb_mul hNpos.ne' hMpos.ne').symm
  have hlog4 : 2 ≤ Real.logb 2 (4 * Real.sqrt d / η) := by
    rw [h4_eq]; exact two_le_logb_two_four_mul hratio
  have h1le_d2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith only [this]
  have hk_real : (k : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast hk
  have hA4 : 0 ≤ (Real.logb 2 A + 4) / 2 := by
    linarith only [Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hA]
  have hL_ge : 2 ≤ Real.logb 2 (4 * Real.sqrt d / η) * (d : ℝ) ^ 2 := by
    nlinarith only [hlog4, h1le_d2]
  have hkL := mul_le_mul_of_nonneg_right hk_real (by linarith only [hlog4])
  push_cast
  calc (Nat.clog 2 N : ℝ) + (Nat.clog 2 M : ℝ) + 2 ≤ Real.logb 2 ((N : ℝ) * (M : ℝ)) + 4 := by
        linarith only [halog, hblog, hlog_add]
    _ ≤ Real.logb 2 A + (k : ℝ) * Real.logb 2 (4 * Real.sqrt d / η) + 4 := by linarith only [hlogNM]
    _ ≤ (Real.logb 2 A + 4) + (d : ℝ) ^ 2 * Real.logb 2 (4 * Real.sqrt d / η) := by
        linarith only [hkL]
    _ = 2 * ((Real.logb 2 A + 4) / 2) + (d : ℝ) ^ 2 * Real.logb 2 (4 * Real.sqrt d / η) := by ring
    _ ≤ (Real.logb 2 (4 * Real.sqrt d / η) * (d : ℝ) ^ 2) * ((Real.logb 2 A + 4) / 2) +
          (d : ℝ) ^ 2 * Real.logb 2 (4 * Real.sqrt d / η) := by nlinarith only [hL_ge, hA4]
    _ = ((Real.logb 2 A + 4) / 2 + 1) * (d : ℝ) ^ 2 * Real.logb 2 (4 * Real.sqrt d / η) := by ring

private lemma exists_groupSort2_approx_closedBall_small (d : ℕ) (hd : 1 ≤ d)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ K_size > (0 : ℝ), ∃ K_depth > (0 : ℝ),
      ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, LipschitzWith 1 f →
        ∀ {η : ℝ}, 0 < η → η ≤ Real.sqrt d →
          ∃ K : ℝ, 0 < K ∧ ∃ net : GroupSortNet 2 d 1,
            net.IsNormBounded K ∧
            (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
              |net.evalEuclidean x - f x| < η) ∧
            (net.size : ℝ) ≤ K_size * (Real.sqrt d / η) ^ (d ^ 2) ∧
            (net.depth : ℝ) ≤ K_depth * (d : ℝ) ^ 2 * Real.logb 2 (4 * Real.sqrt d / η) := by
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  let L_err : ℝ := R * (1 + Real.sqrt d) + 1
  have hL_err : 1 ≤ L_err := by dsimp [L_err]; nlinarith only [hR, hsqrt_pos]
  let A : ℝ := (3 * R + 1) ^ d * (4 * L_err + 1) ^ d
  have hA1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith only [hR])) (one_le_pow₀ (by linarith only [hL_err]))
  let K_size : ℝ := 16 * A
  let K_depth : ℝ := (Real.logb 2 A + 4) / 2 + 1
  have hlogA : 0 ≤ Real.logb 2 A := Real.logb_nonneg (by norm_num) hA1
  refine ⟨K_size, by positivity, K_depth, by dsimp [K_depth]; linarith only [hlogA],
    fun {f} hf {η} hη hηd ↦ ?_⟩
  have hratio : 1 ≤ Real.sqrt d / η := (one_le_div hη).mpr hηd
  let hy : ℝ := (η / 3) / Real.sqrt d
  have hhy : 0 < hy := by positivity
  have hKy_spec := ceil_grid_step_bound (C := 3 * R) (by positivity) hratio
  let Ky : ℕ := max 1 (Nat.ceil (3 * R * (Real.sqrt d / η)))
  have hKy_pos : 0 < Ky := hKy_spec.1
  have hKyR : R / (Ky : ℝ) ≤ hy := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hKy_pos), mul_comm, ← div_le_iff₀ hhy]
    have hRhy : R / hy = 3 * R * (Real.sqrt d / η) := by
      simp only [hy]; field_simp [hη.ne', hsqrt_pos.ne']
    rw [hRhy]; exact hKy_spec.2.1
  let M : ℕ := Ky ^ d
  have hM_pos : 0 < M := pow_pos hKy_pos d
  let b : ℕ := Nat.clog 2 M
  have hbM : M ≤ 2 ^ b := Nat.le_pow_clog (by decide) M
  have hM_bound : (M : ℝ) ≤ (3 * R + 1) ^ d * (Real.sqrt d / η) ^ d := by
    push_cast [M]
    calc (Ky : ℝ) ^ d ≤ ((3 * R + 1) * (Real.sqrt d / η)) ^ d :=
          pow_le_pow_left₀ (Nat.cast_nonneg Ky) hKy_spec.2.2 d
      _ = (3 * R + 1) ^ d * (Real.sqrt d / η) ^ d := mul_pow _ _ d
  let yraw : Fin M → EuclideanSpace ℝ (Fin d) := cubeGrid d R Ky
  let ygrid : Fin (2 ^ b) → EuclideanSpace ℝ (Fin d) := padGrid hM_pos yraw b
  have hy_cov : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      ∃ i : Fin (2 ^ b), ‖x - ygrid i‖ ≤ η / 3 := by
    intro x hx
    have hxR : ∀ j : Fin d, |x j| ≤ R := fun j ↦
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j : |x j| ≤ ‖x‖).trans
        (mem_closedBall_zero_iff.mp hx)
    obtain ⟨j, hj⟩ := exists_cubeGrid_dist_le d hR hKy_pos hKyR x hxR
    obtain ⟨i, hi⟩ := padGrid_mem hM_pos yraw hbM j
    have hyi : ‖x - ygrid i‖ ≤ Real.sqrt d * hy := by dsimp only [ygrid]; rw [hi]; exact hj
    refine ⟨i, hyi.trans_eq ?_⟩
    simp only [hy]; field_simp [hsqrt_pos.ne']
  have hy_norm : ∀ i : Fin (2 ^ b), ‖ygrid i‖ ≤ Real.sqrt d * R := fun i ↦
    norm_cubeGrid_le d hR hKy_pos _
  have hmain :
      ∃ a : ℕ, ∃ u : Fin (2 ^ (a + 1)) → EuclideanSpace ℝ (Fin d),
        (∀ r, ‖u r‖ ≤ 1) ∧
        (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          ∀ i : Fin (2 ^ b), ∃ r : Fin (2 ^ (a + 1)), f (ygrid i) + ⟪u r, x - ygrid i⟫ < f x + η) ∧
        ((2 * 2 ^ (a + 1 + b) : ℕ) : ℝ) ≤ K_size * (Real.sqrt d / η) ^ (d ^ 2) ∧
        ((a + b + 2 : ℕ) : ℝ) ≤ K_depth * (d : ℝ) ^ 2 * Real.logb 2 (4 * Real.sqrt d / η) := by
    by_cases hd1 : d = 1
    · subst hd1
      let u : Fin (2 ^ (0 + 1)) → EuclideanSpace ℝ (Fin 1) :=
        fun r ↦ if r.val = 0 then EuclideanSpace.single 0 1 else EuclideanSpace.single 0 (-1)
      have hu : ∀ r, ‖u r‖ ≤ 1 := fun r ↦ by dsimp only [u]; split_ifs <;> simp
      have hup : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R,
          ∀ i : Fin (2 ^ b), ∃ r : Fin (2 ^ (0 + 1)),
            f (ygrid i) + ⟪u r, x - ygrid i⟫ < f x + η := by
        intro x _ i; let z := x - ygrid i
        have hlip : f (ygrid i) - f x ≤ ‖z‖ := by
          have := hf.dist_le_mul (ygrid i) x
          rw [Real.dist_eq, dist_comm, NNReal.coe_one, one_mul, dist_eq_norm] at this
          exact (le_abs_self _).trans this
        have hnorm_z : ‖z‖ = |z 0| := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs,
            abs_abs]
        by_cases hz : z 0 ≤ 0
        · refine ⟨0, ?_⟩
          have hinn : ⟪u 0, z⟫ = z 0 := by
            simp [u, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          rw [hnorm_z, abs_of_nonpos hz] at hlip; linarith only [hlip, hinn, hη]
        · refine ⟨1, ?_⟩
          have hinn : ⟪u 1, z⟫ = -z 0 := by
            simp [u, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          rw [hnorm_z, abs_of_nonneg (le_of_not_ge hz)] at hlip; linarith only [hlip, hinn, hη]
      have h1L : (1 : ℝ) ≤ (4 * L_err + 1) ^ 1 := by linarith only [hL_err]
      have hprod : ((1 : ℕ) : ℝ) * (M : ℝ) ≤ A * (Real.sqrt ((1 : ℕ) : ℝ) / η) ^ 1 := by
        have hnn : 0 ≤ (3 * R + 1) ^ 1 * (Real.sqrt ((1 : ℕ) : ℝ) / η) ^ 1 := by positivity
        calc ((1 : ℕ) : ℝ) * (M : ℝ) = (M : ℝ) := by simp
          _ ≤ (3 * R + 1) ^ 1 * (Real.sqrt ((1 : ℕ) : ℝ) / η) ^ 1 := hM_bound
          _ ≤ ((3 * R + 1) ^ 1 * (4 * L_err + 1) ^ 1) * (Real.sqrt ((1 : ℕ) : ℝ) / η) ^ 1 := by
              nlinarith only [h1L, hnn]
          _ = A * (Real.sqrt ((1 : ℕ) : ℝ) / η) ^ 1 := by dsimp only [A]
      have hsz := size_pow_clog_le (d := 1) (N := 1) one_pos hM_pos hA1 hη hηd (k := 1)
        (by decide) hprod
      have hdp := depth_pow_clog_le (d := 1) le_rfl one_pos hM_pos hA1 hη hηd (k := 1)
        (by decide) hprod
      refine ⟨0, u, hu, hup, ?_, ?_⟩
      · simpa [b] using hsz
      · simpa [b] using hdp
    · have hd2 : 2 ≤ d := by omega
      let α : ℝ := η / (2 * L_err)
      have hα : 0 < α := by positivity
      let hu_step : ℝ := (α / 2) / Real.sqrt d
      have hhu : 0 < hu_step := by positivity
      have hKu_spec := ceil_grid_step_bound (C := 4 * L_err) (by positivity) hratio
      let Ku : ℕ := max 1 (Nat.ceil (4 * L_err * (Real.sqrt d / η)))
      have hKu_pos : 0 < Ku := hKu_spec.1
      have hKu1 : (1 : ℝ) / (Ku : ℝ) ≤ hu_step := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hKu_pos), mul_comm, ← div_le_iff₀ hhu]
        have hinv : 1 / hu_step = 4 * L_err * (Real.sqrt d / η) := by
          simp only [hu_step, α]; field_simp [hη.ne', hsqrt_pos.ne', hL_err]; ring
        rw [hinv]; exact hKu_spec.2.1
      let Nraw : ℕ := Ku ^ d
      have hNraw_pos : 0 < Nraw := pow_pos hKu_pos d
      let a : ℕ := Nat.clog 2 Nraw
      have haN : Nraw ≤ 2 ^ a := Nat.le_pow_clog (by decide) Nraw
      have hNraw_bound : (Nraw : ℝ) ≤ (4 * L_err + 1) ^ d * (Real.sqrt d / η) ^ d := by
        push_cast [Nraw]
        calc (Ku : ℝ) ^ d ≤ ((4 * L_err + 1) * (Real.sqrt d / η)) ^ d :=
              pow_le_pow_left₀ (Nat.cast_nonneg Ku) hKu_spec.2.2 d
          _ = (4 * L_err + 1) ^ d * (Real.sqrt d / η) ^ d := mul_pow _ _ d
      let uraw : Fin Nraw → EuclideanSpace ℝ (Fin d) :=
        fun j ↦ radialProjUnit (cubeGrid d 1 Ku j)
      let u : Fin (2 ^ (a + 1)) → EuclideanSpace ℝ (Fin d) := padGrid hNraw_pos uraw (a + 1)
      have haN1 : Nraw ≤ 2 ^ (a + 1) := haN.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ a))
      have hu : ∀ r, ‖u r‖ ≤ 1 := fun r ↦ norm_radialProjUnit_le_one _
      have hup : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          ∀ i : Fin (2 ^ b), ∃ r : Fin (2 ^ (a + 1)),
            f (ygrid i) + ⟪u r, x - ygrid i⟫ < f x + η := by
        intro x hx i; let z := x - ygrid i
        by_cases hz : z = 0
        · refine ⟨⟨0, by positivity⟩, ?_⟩
          have hxy : ygrid i = x := (sub_eq_zero.mp hz).symm; simp [hxy, hη]
        · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
          let w : EuclideanSpace ℝ (Fin d) := (-(‖z‖)⁻¹) • z
          have hw_norm : ‖w‖ = 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity),
              inv_mul_cancel₀ hz_pos.ne']
          have hw_coords : ∀ j : Fin d, |w j| ≤ 1 := fun j ↦ by
            have hj : |w j| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w j
            exact hj.trans_eq hw_norm
          obtain ⟨j, hj⟩ := exists_cubeGrid_dist_le d zero_le_one hKu_pos hKu1 w hw_coords
          obtain ⟨r, hr⟩ := padGrid_mem hNraw_pos uraw haN1 j
          refine ⟨r, ?_⟩
          have hwr : ‖w - u r‖ ≤ α := by
            dsimp only [u]; rw [hr]
            calc ‖w - radialProjUnit (cubeGrid d 1 Ku j)‖ ≤ 2 * ‖w - cubeGrid d 1 Ku j‖ :=
                  norm_sub_radialProjUnit_le hw_norm
              _ ≤ 2 * (Real.sqrt d * hu_step) := by linarith only [hj]
              _ = α := by simp only [hu_step]; field_simp [hsqrt_pos.ne']
          have hwz : ⟪w, z⟫ = -‖z‖ := by
            rw [show w = (-(‖z‖)⁻¹) • z from rfl, real_inner_smul_left,
              real_inner_self_eq_norm_sq, sq]; field_simp [hz_pos.ne']
          have hcs : ⟪u r - w, z⟫ ≤ α * ‖z‖ := by
            rw [norm_sub_rev] at hwr
            exact (real_inner_le_norm (u r - w) z).trans
              (mul_le_mul_of_nonneg_right hwr (norm_nonneg z))
          have hz_le : ‖z‖ ≤ R * (1 + Real.sqrt d) := by
            calc ‖x - ygrid i‖ ≤ ‖x‖ + ‖ygrid i‖ := norm_sub_le _ _
              _ ≤ R + Real.sqrt d * R := add_le_add (mem_closedBall_zero_iff.mp hx) (hy_norm i)
              _ = R * (1 + Real.sqrt d) := by ring
          have hαz : α * ‖z‖ < η := by
            have hltL : R * (1 + Real.sqrt d) < L_err := by dsimp [L_err]; linarith only
            calc α * ‖z‖ ≤ α * (R * (1 + Real.sqrt d)) := mul_le_mul_of_nonneg_left hz_le hα.le
              _ < α * L_err := mul_lt_mul_of_pos_left hltL hα
              _ = η / 2 := by simp only [α]; field_simp
              _ < η := half_lt_self hη
          have hlip : f (ygrid i) - f x ≤ ‖z‖ := by
            have := hf.dist_le_mul (ygrid i) x
            rw [Real.dist_eq, dist_comm, NNReal.coe_one, one_mul, dist_eq_norm] at this
            exact (le_abs_self _).trans this
          have hinn_eq : ⟪u r, z⟫ = ⟪w, z⟫ + ⟪u r - w, z⟫ := by rw [inner_sub_left]; ring
          linarith only [hinn_eq, hwz, hcs, hαz, hlip]
      have h2d : 2 * d ≤ d ^ 2 := by
        calc 2 * d ≤ d * d := Nat.mul_le_mul_right d hd2
          _ = d ^ 2 := (sq d).symm
      have hprod : (Nraw : ℝ) * (M : ℝ) ≤ A * (Real.sqrt d / η) ^ (2 * d) := by
        calc (Nraw : ℝ) * (M : ℝ) ≤ ((4 * L_err + 1) ^ d * (Real.sqrt d / η) ^ d) *
              ((3 * R + 1) ^ d * (Real.sqrt d / η) ^ d) :=
              mul_le_mul hNraw_bound hM_bound (Nat.cast_nonneg M) (by positivity)
          _ = A * (Real.sqrt d / η) ^ (2 * d) := by
              rw [show 2 * d = d + d by ring, pow_add]; simp only [A]; ring
      exact ⟨a, u, hu, hup, size_pow_clog_le hNraw_pos hM_pos hA1 hη hηd h2d hprod,
        depth_pow_clog_le hd hNraw_pos hM_pos hA1 hη hηd h2d hprod⟩
  rcases hmain with ⟨a, u, hu, hup, hsz, hdp⟩
  let net := maxMinTreeNet a b u ygrid f
  let K := max 1 (Finset.univ.sup' Finset.univ_nonempty fun row ↦ |maxMinTreeB₁ a b u ygrid f row|)
  refine ⟨K, by positivity, net, maxMinTreeNet_isNormBounded a b u ygrid f hu, ?_, ?_, ?_⟩
  · intro x hx
    rw [abs_sub_lt_iff]
    constructor
    · rw [sub_lt_iff_lt_add, maxMinTreeNet_evalEuclidean, Finset.sup'_lt_iff]
      intro i _; obtain ⟨r, hr⟩ := hup x hx i
      have hinf := Finset.inf'_le (f := fun r' : Fin (2 ^ (a + 1)) ↦
        f (ygrid i) + ⟪u r', x - ygrid i⟫) (Finset.mem_univ r)
      linarith only [hr, hinf]
    · rw [sub_lt_iff_lt_add, add_comm η, ← sub_lt_iff_lt_add, maxMinTreeNet_evalEuclidean,
        Finset.lt_sup'_iff]
      obtain ⟨i₀, hi₀⟩ := hy_cov x hx
      refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
      rw [Finset.lt_inf'_iff]
      intro r _
      have hlip : f x - f (ygrid i₀) ≤ ‖x - ygrid i₀‖ := by
        have := hf.dist_le_mul x (ygrid i₀)
        rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm] at this
        exact (le_abs_self _).trans this
      have hcs : -‖x - ygrid i₀‖ ≤ ⟪u r, x - ygrid i₀⟫ := by
        have h1 := real_inner_le_norm (-u r) (x - ygrid i₀)
        rw [inner_neg_left, norm_neg] at h1
        have h2 := mul_le_mul_of_nonneg_right (hu r) (norm_nonneg (x - ygrid i₀))
        linarith only [h1, h2]
      linarith only [hlip, hcs, hi₀, hη]
  · exact (by exact_mod_cast maxMinTreeNet_size_le a b u ygrid f : (net.size : ℝ) ≤ _).trans hsz
  · have hdp' : (net.depth : ℝ) = ((a + b + 2 : ℕ) : ℝ) := by
      exact_mod_cast maxMinTreeNet_depth a b u ygrid f
    exact hdp'.symm ▸ hdp

/-- Constructive uniform approximation of $1$-Lipschitz functions on `Metric.closedBall 0 R` by
norm-bounded `GroupSortNet 2` networks, with explicit polynomial size and logarithmic depth
bounds valid for every `η > 0` (and sharp unshifted bounds when `1 ≤ d` and `η ≤ Real.sqrt d`). -/
theorem exists_groupSort2_approx_closedBall (d : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C_size > (0 : ℝ), ∃ C_depth > (0 : ℝ),
      ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, LipschitzWith 1 f →
        ∀ {η : ℝ}, 0 < η →
          ∃ K : ℝ, 0 < K ∧ ∃ net : GroupSortNet 2 d 1,
            net.IsNormBounded K ∧
            (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
              |net.evalEuclidean x - f x| < η) ∧
            (net.size : ℝ) ≤ C_size * (1 + (Real.sqrt d / η) ^ (d ^ 2)) ∧
            (net.depth : ℝ) ≤
              C_depth * (1 + (d : ℝ) ^ 2 * max 0 (Real.logb 2 (4 * Real.sqrt d / η))) ∧
            (1 ≤ d → η ≤ Real.sqrt d →
              (net.size : ℝ) ≤ C_size * (Real.sqrt d / η) ^ (d ^ 2) ∧
              (net.depth : ℝ) ≤ C_depth * (d : ℝ) ^ 2 * Real.logb 2 (4 * Real.sqrt d / η)) := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun {f} _ {η} hη ↦ ?_⟩
    let K := max 1 |f 0|; let net : GroupSortNet 2 0 1 := .affine 0 (fun _ ↦ f 0)
    refine ⟨K, by positivity, net, ?_, ?_, ?_, ?_, fun hd1 ↦ absurd hd1 (by omega)⟩
    · rw [GroupSortNet.isNormBounded_affine]
      refine ⟨by simp, (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun _ ↦ ?_⟩
      rw [Real.norm_eq_abs]; exact le_max_right _ _
    · intro x _; rw [Subsingleton.elim x 0]; simpa [net] using hη
    · simp [net]
    · simp [net]
  · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd
    obtain ⟨K_size, hK_size, K_depth, hK_depth, happrox⟩ :=
      exists_groupSort2_approx_closedBall_small d hd1 hR
    let C_depth : ℝ := 2 * (d : ℝ) ^ 2 * K_depth
    have hC_depth : 0 < C_depth := by
      have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1; positivity
    refine ⟨K_size, hK_size, C_depth, hC_depth, fun {f} hf {η} hη ↦ ?_⟩
    have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd1)
    by_cases hηd : η ≤ Real.sqrt d
    · obtain ⟨K, hK, net, hnb, herr, hsz, hdp⟩ := happrox hf hη hηd
      have h1d : (1 : ℝ) ≤ 2 * (d : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        nlinarith only [this]
      have hlog4 : 2 ≤ Real.logb 2 (4 * Real.sqrt d / η) := by
        rw [mul_div_assoc]; exact two_le_logb_two_four_mul ((one_le_div hη).mpr hηd)
      have hdp' : (net.depth : ℝ) ≤ C_depth * (d : ℝ) ^ 2 * Real.logb 2 (4 * Real.sqrt d / η) := by
        have hpos : 0 ≤ (d : ℝ) ^ 2 * Real.logb 2 (4 * Real.sqrt d / η) := by positivity
        have hKle : K_depth ≤ C_depth := by dsimp [C_depth]; nlinarith only [h1d, hK_depth]
        nlinarith only [hdp, hpos, hKle]
      refine ⟨K, hK, net, hnb, herr, ?_, ?_, fun _ _ ↦ ⟨hsz, hdp'⟩⟩
      · exact hsz.trans (by linarith only [hK_size])
      · have hmax := le_max_right (0 : ℝ) (Real.logb 2 (4 * Real.sqrt d / η))
        calc (net.depth : ℝ) ≤ C_depth * (d : ℝ) ^ 2 * Real.logb 2 (4 * Real.sqrt d / η) := hdp'
          _ ≤ C_depth * (d : ℝ) ^ 2 * max 0 (Real.logb 2 (4 * Real.sqrt d / η)) := by gcongr
          _ ≤ C_depth * (1 + (d : ℝ) ^ 2 * max 0 (Real.logb 2 (4 * Real.sqrt d / η))) := by
              nlinarith only [hC_depth]
    · have hη_gt : Real.sqrt d < η := lt_of_not_ge hηd
      obtain ⟨K, hK, net, hnb, herr, hsz, hdp⟩ := happrox hf hsqrt_pos le_rfl
      refine ⟨K, hK, net, hnb, fun x hx ↦ (herr x hx).trans hη_gt, ?_, ?_,
        fun _ hle ↦ absurd hle hηd⟩
      · have hsz1 : (net.size : ℝ) ≤ K_size := by simpa [div_self hsqrt_pos.ne'] using hsz
        have hnn : 0 ≤ (Real.sqrt d / η) ^ (d ^ 2) := by positivity
        nlinarith only [hsz1, hnn, hK_size]
      · have hlog4_eq : Real.logb 2 (4 * Real.sqrt d / Real.sqrt d) = 2 := by
          rw [mul_div_assoc, div_self hsqrt_pos.ne', mul_one, logb_two_four_eq_two]
        have hdp1 : (net.depth : ℝ) ≤ C_depth := by
          rw [hlog4_eq] at hdp; dsimp only [C_depth]; linarith only [hdp]
        have hnn : 0 ≤ (d : ℝ) ^ 2 * max 0 (Real.logb 2 (4 * Real.sqrt d / η)) := by positivity
        nlinarith only [hdp1, hnn, hC_depth]

/-- Quantitative uniform approximation of $1$-Lipschitz functions on a compact subset
`X ⊆ EuclideanSpace ℝ (Fin d)` by norm-bounded `GroupSortNet 2` networks. -/
theorem exists_groupSort2_approx_compact_bounds {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsCompact X) :
    ∃ C_size > (0 : ℝ), ∃ C_depth > (0 : ℝ),
      ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, LipschitzWith 1 f →
        ∀ {η : ℝ}, 0 < η →
          ∃ K : ℝ, 0 < K ∧ ∃ net : GroupSortNet 2 d 1,
            net.IsNormBounded K ∧
            (∀ x ∈ X, |net.evalEuclidean x - f x| < η) ∧
            (net.size : ℝ) ≤ C_size * (1 + (Real.sqrt d / η) ^ (d ^ 2)) ∧
            (net.depth : ℝ) ≤
              C_depth * (1 + (d : ℝ) ^ 2 * max 0 (Real.logb 2 (4 * Real.sqrt d / η))) ∧
            (1 ≤ d → η ≤ Real.sqrt d →
              (net.size : ℝ) ≤ C_size * (Real.sqrt d / η) ^ (d ^ 2) ∧
              (net.depth : ℝ) ≤ C_depth * (d : ℝ) ^ 2 * Real.logb 2 (4 * Real.sqrt d / η)) := by
  obtain ⟨R₀, hR₀⟩ := hX.isBounded.subset_closedBall 0
  have hsub : X ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (max R₀ 0) :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨C_size, hC_size, C_depth, hC_depth, hball⟩ :=
    exists_groupSort2_approx_closedBall d (le_max_right R₀ 0)
  refine ⟨C_size, hC_size, C_depth, hC_depth, fun {f} hf {η} hη ↦ ?_⟩
  obtain ⟨K, hK, net, hnb, herr, hsz, hdp, hsmall⟩ := hball hf hη
  exact ⟨K, hK, net, hnb, fun x hx ↦ herr x (hsub hx), hsz, hdp, hsmall⟩

/-- Density of `GS 2 d` in the space of $1$-Lipschitz functions on any compact subset of
`EuclideanSpace ℝ (Fin d)`. -/
theorem exists_groupSort2_approx_compact {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsCompact X)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LipschitzWith 1 f) {η : ℝ} (hη : 0 < η) :
    ∃ φ ∈ GS 2 d, ∀ x ∈ X, |φ x - f x| < η := by
  obtain ⟨_, _, _, _, hbounds⟩ := exists_groupSort2_approx_compact_bounds hX
  obtain ⟨K, hK, net, hnb, herr, -⟩ := hbounds hf hη
  exact ⟨net.evalEuclidean, mem_GS_iff.mpr ⟨K, hK, net, hnb, rfl⟩, herr⟩

end Approximation

/-! ### 3. Kantorovich–Rubinstein Duality over $\mathrm{GS}_2$ and $\ell_1$-Metric Obstruction -/

section Wasserstein

/-- A probability measure supported on a compact subset of `EuclideanSpace ℝ (Fin d)` has finite
first moment. -/
theorem hasFiniteMoment_one_of_isCompact_support {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] (hP : P Kᶜ = 0) :
    TauCeti.HasFiniteMoment 1 P :=
  TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded 0 hK.isBounded (ae_iff.mpr hP)

private lemma wassersteinEDist_one_ne_top_of_compact {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : P Kᶜ = 0) (hQ : Q Kᶜ = 0) : TauCeti.wassersteinEDist 1 P Q ≠ ⊤ :=
  (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
    (hasFiniteMoment_one_of_isCompact_support hK hP)).mp
    (hasFiniteMoment_one_of_isCompact_support hK hQ)

private lemma abs_integral_sub_integral_le_of_compact {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : P Kᶜ = 0) (hQ : Q Kᶜ = 0) {f φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : LipschitzWith 1 f) (hφ : LipschitzWith 1 φ) {η : ℝ} (_hη : 0 ≤ η)
    (hdiff : ∀ x ∈ K, |φ x - f x| ≤ η) :
    |(∫ x, φ x ∂P - ∫ x, φ x ∂Q) - (∫ x, f x ∂P - ∫ x, f x ∂Q)| ≤ 2 * η := by
  have hPm := hasFiniteMoment_one_of_isCompact_support hK hP
  have hQm := hasFiniteMoment_one_of_isCompact_support hK hQ
  have hint_diff (R : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure R]
      (hRm : TauCeti.HasFiniteMoment 1 R) (hR : R Kᶜ = 0) :
      |∫ x, φ x ∂R - ∫ x, f x ∂R| ≤ η := by
    have hfi := hRm.integrable_of_lipschitzWith hf
    have hφi := hRm.integrable_of_lipschitzWith hφ
    rw [← integral_sub hφi hfi]
    calc |∫ x, (φ x - f x) ∂R| ≤ ∫ x, |φ x - f x| ∂R := abs_integral_le_integral_abs
      _ ≤ ∫ _x, η ∂R := integral_mono_ae (hφi.sub hfi).abs (integrable_const η)
          (by filter_upwards [ae_iff.mpr hR] with x hx; exact hdiff x hx)
      _ = η := by simp
  calc |(∫ x, φ x ∂P - ∫ x, φ x ∂Q) - (∫ x, f x ∂P - ∫ x, f x ∂Q)| =
        |(∫ x, φ x ∂P - ∫ x, f x ∂P) - (∫ x, φ x ∂Q - ∫ x, f x ∂Q)| := by ring_nf
    _ ≤ |∫ x, φ x ∂P - ∫ x, f x ∂P| + |∫ x, φ x ∂Q - ∫ x, f x ∂Q| := abs_sub _ _
    _ ≤ η + η := add_le_add (hint_diff P hPm hP) (hint_diff Q hQm hQ)
    _ = 2 * η := by ring

/-- Kantorovich–Rubinstein representation of the $1$-Wasserstein distance over `GSNet 2 d` for
compactly supported probability measures on `EuclideanSpace ℝ (Fin d)`. -/
theorem wassersteinEDist_one_eq_iSup_groupSort2 {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : P Kᶜ = 0) (hQ : Q Kᶜ = 0) :
    TauCeti.wassersteinEDist 1 P Q =
      ⨆ net : GSNet 2 d,
        ENNReal.ofReal (∫ x, net.val.evalEuclidean x ∂P - ∫ x, net.val.evalEuclidean x ∂Q) := by
  have hPm := hasFiniteMoment_one_of_isCompact_support hK hP
  have hQm := hasFiniteMoment_one_of_isCompact_support hK hQ
  refine le_antisymm ?_ (iSup_le fun net ↦ ?_)
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [TauCeti.wassersteinEDist_one_eq_iSup hPm hQm]
    refine iSup₂_le fun f hf ↦ ?_
    have hε2 : (0 : ℝ) < (ε : ℝ) / 2 := half_pos (NNReal.coe_pos.mpr hε)
    obtain ⟨φ, hφGS, hφ⟩ := exists_groupSort2_approx_compact hK hf hε2
    obtain ⟨Knet, hKnet, net, hnb, rfl⟩ := mem_GS_iff.mp hφGS
    have hφlip := lipschitzWith_evalEuclidean_of_isNormBounded hnb
    have hdiff := abs_integral_sub_integral_le_of_compact hK hP hQ hf hφlip hε2.le
      fun x hx ↦ (hφ x hx).le
    rw [abs_sub_comm] at hdiff
    have hle_diff : (∫ x, f x ∂P - ∫ x, f x ∂Q) -
        (∫ x, net.evalEuclidean x ∂P - ∫ x, net.evalEuclidean x ∂Q) ≤ 2 * ((ε : ℝ) / 2) :=
      (le_abs_self _).trans hdiff
    have hle_real : ∫ x, f x ∂P - ∫ x, f x ∂Q ≤
        (∫ x, net.evalEuclidean x ∂P - ∫ x, net.evalEuclidean x ∂Q) + (ε : ℝ) := by linarith
    let gnet : GSNet 2 d := ⟨net, ⟨Knet, hKnet, hnb⟩⟩
    calc ENNReal.ofReal (∫ x, f x ∂P - ∫ x, f x ∂Q)
        ≤ ENNReal.ofReal ((∫ x, gnet.val.evalEuclidean x ∂P - ∫ x, gnet.val.evalEuclidean x ∂Q) +
            (ε : ℝ)) := ENNReal.ofReal_le_ofReal hle_real
      _ ≤ ENNReal.ofReal (∫ x, gnet.val.evalEuclidean x ∂P - ∫ x, gnet.val.evalEuclidean x ∂Q) +
            ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_add_le
      _ ≤ (⨆ net' : GSNet 2 d,
            ENNReal.ofReal (∫ x, net'.val.evalEuclidean x ∂P - ∫ x, net'.val.evalEuclidean x ∂Q)) +
            (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_coe_nnreal]
          exact add_le_add (le_iSup (fun net' : GSNet 2 d ↦
            ENNReal.ofReal (∫ x, net'.val.evalEuclidean x ∂P -
                ∫ x, net'.val.evalEuclidean x ∂Q)) gnet)
            le_rfl
  · obtain ⟨_, _, hnb⟩ := net.property
    have hlip := lipschitzWith_evalEuclidean_of_isNormBounded hnb
    exact TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hlip
      (hPm.integrable_of_lipschitzWith hlip) (hQm.integrable_of_lipschitzWith hlip)

private lemma ofReal_abs_integral_sub_le_wassersteinEDist_one {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : P Kᶜ = 0) (hQ : Q Kᶜ = 0) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : φ ∈ GS 2 d) :
    ENNReal.ofReal |∫ x, φ x ∂P - ∫ x, φ x ∂Q| ≤ TauCeti.wassersteinEDist 1 P Q := by
  have hPm := hasFiniteMoment_one_of_isCompact_support hK hP
  have hQm := hasFiniteMoment_one_of_isCompact_support hK hQ
  have hpos_lip := lipschitzWith_of_mem_GS hφ
  have hpos := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hpos_lip
    (hPm.integrable_of_lipschitzWith hpos_lip) (hQm.integrable_of_lipschitzWith hpos_lip)
  have hneg_lip := lipschitzWith_of_mem_GS (GS_closed_neg hφ)
  have hneg := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hneg_lip
    (hPm.integrable_of_lipschitzWith hneg_lip) (hQm.integrable_of_lipschitzWith hneg_lip)
  have hneg_eq : ∫ x, (-φ) x ∂P - ∫ x, (-φ) x ∂Q = -(∫ x, φ x ∂P - ∫ x, φ x ∂Q) := by
    simp only [Pi.neg_apply, integral_neg]; ring
  rw [hneg_eq] at hneg
  rcases le_total (∫ x, φ x ∂P - ∫ x, φ x ∂Q) 0 with h | h
  · rwa [abs_of_nonpos h]
  · rwa [abs_of_nonneg h]

/-- Absolute-value Kantorovich–Rubinstein representation of the $1$-Wasserstein distance over
`GSNet 2 d` for compactly supported probability measures on `EuclideanSpace ℝ (Fin d)`. -/
theorem wassersteinEDist_one_eq_iSup_abs_groupSort2 {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : P Kᶜ = 0) (hQ : Q Kᶜ = 0) :
    TauCeti.wassersteinEDist 1 P Q =
      ⨆ net : GSNet 2 d,
        ENNReal.ofReal |∫ x, net.val.evalEuclidean x ∂P - ∫ x, net.val.evalEuclidean x ∂Q| := by
  refine le_antisymm ?_ (iSup_le fun net ↦ ?_)
  · rw [wassersteinEDist_one_eq_iSup_groupSort2 hK hP hQ]
    exact iSup_mono fun net ↦ ENNReal.ofReal_le_ofReal (le_abs_self _)
  · obtain ⟨Knet, hKnet, hnb⟩ := net.property
    exact ofReal_abs_integral_sub_le_wassersteinEDist_one hK hP hQ
      (mem_GS_iff.mpr ⟨Knet, hKnet, net.val, hnb, rfl⟩)

private lemma toReal_eq_sSup_of_iSup_ennreal {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : P Kᶜ = 0) (hQ : Q Kᶜ = 0) (F : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ) (hF0 : F 0 = 0)
    (hF_le : ∀ φ ∈ GS 2 d, ENNReal.ofReal (F φ) ≤ TauCeti.wassersteinEDist 1 P Q)
    (hW_eq : TauCeti.wassersteinEDist 1 P Q =
      ⨆ net : GSNet 2 d, ENNReal.ofReal (F net.val.evalEuclidean)) :
    (TauCeti.wassersteinEDist 1 P Q).toReal = sSup (F '' GS 2 d) := by
  have hW_ne_top := wassersteinEDist_one_ne_top_of_compact hK hP hQ
  let S := F '' GS 2 d
  have hS_ne : S.Nonempty := ⟨F 0, 0, zero_mem_GS 2 d, rfl⟩
  have hS_bdd : BddAbove S := ⟨(TauCeti.wassersteinEDist 1 P Q).toReal,
    fun _ ⟨φ, hφ, h⟩ ↦ h ▸ (ENNReal.ofReal_le_iff_le_toReal hW_ne_top).mp (hF_le φ hφ)⟩
  have hS_nonneg : 0 ≤ sSup S := by rw [← hF0]; exact le_csSup hS_bdd ⟨0, zero_mem_GS 2 d, rfl⟩
  refine le_antisymm ?_ (csSup_le hS_ne fun _ ⟨φ, hφ, h⟩ ↦
      h ▸ (ENNReal.ofReal_le_iff_le_toReal hW_ne_top).mp (hF_le φ hφ))
  by_contra! hlt
  have hlt' : sSup S < (TauCeti.wassersteinEDist 1 P Q).toReal := hlt
  let r : ℝ := (sSup S + (TauCeti.wassersteinEDist 1 P Q).toReal) / 2
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  have hr_lt : r < (TauCeti.wassersteinEDist 1 P Q).toReal := by dsimp only [r]; linarith
  have hsr : sSup S < r := by dsimp only [r]; linarith
  have hW_lt : ENNReal.ofReal r < TauCeti.wassersteinEDist 1 P Q :=
    (ENNReal.ofReal_lt_iff_lt_toReal hr_pos.le hW_ne_top).mpr hr_lt
  rw [hW_eq, lt_iSup_iff] at hW_lt; obtain ⟨net, hnet⟩ := hW_lt
  have hr_lt_F : r < F net.val.evalEuclidean :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr_pos.le).mp hnet
  obtain ⟨Knet, hKnet, hnb⟩ := net.property
  exact (not_le_of_gt (hsr.trans hr_lt_F)) (le_csSup hS_bdd
    ⟨net.val.evalEuclidean, mem_GS_iff.mpr ⟨Knet, hKnet, net.val, hnb, rfl⟩, rfl⟩)

/-- Real-valued Kantorovich–Rubinstein representation of `(wassersteinEDist 1 P Q).toReal` over
`GS 2 d` for compactly supported probability measures on `EuclideanSpace ℝ (Fin d)`. -/
theorem wassersteinEDist_one_toReal_eq_sSup_groupSort2 {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : P Kᶜ = 0) (hQ : Q Kᶜ = 0) :
    (TauCeti.wassersteinEDist 1 P Q).toReal =
      sSup ((fun φ : EuclideanSpace ℝ (Fin d) → ℝ ↦ ∫ x, φ x ∂P - ∫ x, φ x ∂Q) '' GS 2 d) := by
  have hPm := hasFiniteMoment_one_of_isCompact_support hK hP
  have hQm := hasFiniteMoment_one_of_isCompact_support hK hQ
  refine toReal_eq_sSup_of_iSup_ennreal hK hP hQ (fun φ ↦ ∫ x, φ x ∂P - ∫ x, φ x ∂Q)
    (by simp) (fun φ hφ ↦ ?_) (wassersteinEDist_one_eq_iSup_groupSort2 hK hP hQ)
  have hlip := lipschitzWith_of_mem_GS hφ
  exact TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hlip
    (hPm.integrable_of_lipschitzWith hlip) (hQm.integrable_of_lipschitzWith hlip)

/-- Real-valued absolute-difference Kantorovich–Rubinstein representation of
`(wassersteinEDist 1 P Q).toReal` over `GS 2 d`. -/
theorem wassersteinEDist_one_toReal_eq_sSup_abs_groupSort2 {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : P Kᶜ = 0) (hQ : Q Kᶜ = 0) :
    (TauCeti.wassersteinEDist 1 P Q).toReal =
      sSup ((fun φ : EuclideanSpace ℝ (Fin d) → ℝ ↦
        |∫ x, φ x ∂P - ∫ x, φ x ∂Q|) '' GS 2 d) :=
  toReal_eq_sSup_of_iSup_ennreal hK hP hQ (fun φ ↦ |∫ x, φ x ∂P - ∫ x, φ x ∂Q|) (by simp)
    (fun _ hφ ↦ ofReal_abs_integral_sub_le_wassersteinEDist_one hK hP hQ hφ)
    (wassersteinEDist_one_eq_iSup_abs_groupSort2 hK hP hQ)

end Wasserstein

end GroupSortNetwork

end
