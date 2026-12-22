module

public import PaperLib.AlgebraicGeometry.DuVal.CartanInverse

/-!
# Affine Cartan Matrices, Pohozaev Quadratic Forms, and $\mathbf{C}_n^{(1),t}$ Folding

Generalized Cartan matrices of affine types $\mathbf{A}_n^{(1)}$ and $\mathbf{C}_n^{(1),t}$ (and
finite $\mathbf{C}_n$ / reversed $\mathbf{C}_n$-type blocks), boundary and left-inverse identities
for `AlgebraicGeometry.invCartanA`, Pohozaev quadratic-form equivalences, and the folding embedding
$\mathbf{C}_n^{(1),t} \hookrightarrow \mathbf{A}_{2n-1}^{(1)}$.

## Main declarations

- `AffineWeyl.cycNext`, `AffineWeyl.cycPrev`, `AffineWeyl.cycNextPerm`: cyclic neighbors and
  permutation on `Fin (n + 1)`.
- `AffineWeyl.affineCartanA`, `AffineWeyl.affineCartanA_eq_affineDynkinType`,
  `AffineWeyl.sum_affineCartanA_row`, `AffineWeyl.sum_affineCartanA_col`,
  `AffineWeyl.affineCartanA_mulVec_apply`: affine $\mathbf{A}_n^{(1)}$ Cartan matrix and API.
- `AffineWeyl.affineCartanCt`, `AffineWeyl.ctWeight`, `AffineWeyl.sum_affineCartanCt_row`,
  `AffineWeyl.sum_ctWeight_mul_affineCartanCt_col`, `AffineWeyl.affineCartanCt_mulVec_apply`,
  `AffineWeyl.cartanMatrixCType`,
  `AffineWeyl.cartanMatrixCType_eq_submatrix_rev`: affine $\mathbf{C}_n^{(1),t}$ Cartan matrix,
  symmetrizer weights, and finite $\mathbf{C}_n$ / reversed $\mathbf{C}_n$-type matrices.
- `AffineWeyl.invCartanA_apply_zero_add_last`, `AffineWeyl.invCartanA_apply_last_add_zero`,
  `AffineWeyl.sum_invCartanA_mul_affineCartanA_mulVec`: endpoint sums and left-inversion formula.
- `AffineWeyl.SatisfiesPohozaevA`, `AffineWeyl.satisfiesPohozaevA_iff_cartan`,
  `AffineWeyl.satisfiesPohozaevA_iff_invCartanA`, `AffineWeyl.SatisfiesPohozaevCt`,
  `AffineWeyl.satisfiesPohozaevCt_iff_cartan`: Pohozaev quadratic forms and Cartan equivalences.
- `AffineWeyl.foldIdx`, `AffineWeyl.foldCtToA`, `AffineWeyl.sum_foldCtToA`,
  `AffineWeyl.affineCartanA_mulVec_foldCtToA`, `AffineWeyl.satisfiesPohozaevA_foldCtToA_iff`:
  folding embedding $\mathbf{C}_n^{(1),t} \hookrightarrow \mathbf{A}_{2n-1}^{(1)}$.
- `AffineWeyl.exists_satisfiesPohozaevA_two`, `AffineWeyl.exists_not_satisfiesPohozaevA_two`,
  `AffineWeyl.exists_satisfiesPohozaevCt_two`, `AffineWeyl.exists_not_satisfiesPohozaevCt_two`:
  positive and negative `[Nontrivial]` witnesses.

## References

* Leilei Cui, Zhaohu Nie, Wen Yang, *Affine Toda system of $\mathbf{A}$ and $\mathbf{C}^t$ type:
  compactness and affine Weyl group*, arXiv:2305.01221 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped Matrix

namespace AffineWeyl

/-! ### Section 1: Cyclic Neighbors and Affine / Finite Cartan Matrices -/

private lemma sum_ite_val_eq {R : Type*} [AddCommMonoid R] {m : ℕ} (f : Fin m → R) (k : ℕ) :
    ∑ j : Fin m, (if j.val = k then f j else 0) = if h : k < m then f ⟨k, h⟩ else 0 := by
  split_ifs with h
  · refine (Finset.sum_eq_single ⟨k, h⟩ (fun j _ hj ↦ ?_) fun hm ↦
      (hm (Finset.mem_univ _)).elim).trans (by simp)
    rw [ite_eq_right]; exact fun hv ↦ (hj (Fin.ext hv)).elim
  · exact Finset.sum_eq_zero fun j _ ↦ by rw [ite_eq_right]; have := j.isLt; omega

/-- Cyclic successor `(i + 1) mod (n + 1)` on `Fin (n + 1)`. -/
def cycNext (n : ℕ) (i : Fin (n + 1)) : Fin (n + 1) :=
  ⟨(i.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

/-- Definitional unfolding of `AffineWeyl.cycNext`. -/
theorem cycNext_def (n : ℕ) (i : Fin (n + 1)) :
    cycNext n i = ⟨(i.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := rfl

@[simp, grind =] theorem val_cycNext (n : ℕ) (i : Fin (n + 1)) :
    (cycNext n i).val = (i.val + 1) % (n + 1) := rfl

/-- Cyclic predecessor `(i + n) mod (n + 1)` on `Fin (n + 1)`. -/
def cycPrev (n : ℕ) (i : Fin (n + 1)) : Fin (n + 1) :=
  ⟨(i.val + n) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

/-- Definitional unfolding of `AffineWeyl.cycPrev`. -/
theorem cycPrev_def (n : ℕ) (i : Fin (n + 1)) :
    cycPrev n i = ⟨(i.val + n) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := rfl

@[simp, grind =] theorem val_cycPrev (n : ℕ) (i : Fin (n + 1)) :
    (cycPrev n i).val = (i.val + n) % (n + 1) := rfl

@[simp] theorem cycPrev_cycNext (n : ℕ) (i : Fin (n + 1)) : cycPrev n (cycNext n i) = i := by
  ext; simp only [val_cycPrev, val_cycNext, Nat.mod_add_mod]; have hi := i.isLt
  rw [show i.val + 1 + n = i.val + (n + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

@[simp] theorem cycNext_cycPrev (n : ℕ) (i : Fin (n + 1)) : cycNext n (cycPrev n i) = i := by
  ext; simp only [val_cycNext, val_cycPrev, Nat.mod_add_mod]; have hi := i.isLt
  rw [show i.val + n + 1 = i.val + (n + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

/-- The cyclic successor permutation on `Fin (n + 1)` with inverse `cycPrev n`. -/
def cycNextPerm (n : ℕ) : Equiv.Perm (Fin (n + 1)) :=
  ⟨cycNext n, cycPrev n, cycPrev_cycNext n, cycNext_cycPrev n⟩

/-- Definitional unfolding of `AffineWeyl.cycNextPerm`. -/
theorem cycNextPerm_def (n : ℕ) :
    cycNextPerm n = ⟨cycNext n, cycPrev n, cycPrev_cycNext n, cycNext_cycPrev n⟩ := rfl

@[simp, grind =] theorem cycNextPerm_apply (n : ℕ) (i : Fin (n + 1)) :
    cycNextPerm n i = cycNext n i := rfl

@[simp, grind =] theorem cycNextPerm_symm_apply (n : ℕ) (i : Fin (n + 1)) :
    (cycNextPerm n).symm i = cycPrev n i := rfl

/-- For `1 ≤ n`, the cyclic successor of `i` in `Fin (n + 1)` is distinct from `i`. -/
theorem cycNext_ne_self {n : ℕ} (hn : 1 ≤ n) (i : Fin (n + 1)) : cycNext n i ≠ i := by
  intro h; have hv := congrArg Fin.val h; simp only [val_cycNext] at hv; have hi := i.isLt
  by_cases hlast : i.val = n
  · rw [hlast, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

/-- For `1 ≤ n`, the cyclic predecessor of `i` in `Fin (n + 1)` is distinct from `i`. -/
theorem cycPrev_ne_self {n : ℕ} (hn : 1 ≤ n) (i : Fin (n + 1)) : cycPrev n i ≠ i :=
  fun h ↦ cycNext_ne_self hn i ((cycNext_cycPrev n i).symm.trans (congrArg (cycNext n) h)).symm

/-- For `2 ≤ n`, the cyclic successor and predecessor of `i` in `Fin (n + 1)` are distinct. -/
theorem cycNext_ne_cycPrev {n : ℕ} (hn : 2 ≤ n) (i : Fin (n + 1)) :
    cycNext n i ≠ cycPrev n i := by
  intro h; have hv := congrArg Fin.val h; simp only [val_cycNext, val_cycPrev] at hv
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · rw [h0, zero_add, zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    omega
  · by_cases hlast : i.val = n
    · rw [hlast, Nat.mod_self, show n + n = n - 1 + (n + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega), show i.val + n = i.val - 1 + (n + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega

private lemma cycNext_eq_iff {n : ℕ} (i j : Fin (n + 1)) :
    cycNext n i = j ↔ (i.val + 1 = j.val ∨ (i.val = n ∧ j.val = 0)) := by
  rw [Fin.ext_iff, val_cycNext]; have := i.isLt; have := j.isLt
  by_cases hlast : i.val = n
  · rw [hlast, Nat.mod_self]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- The generalized Cartan matrix of affine type $\mathbf{A}_n^{(1)}$ on `Fin (n + 1)`. -/
def affineCartanA (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j ↦ if i = j then 2 else if cycNext n i = j ∨ cycNext n j = i then -1 else 0

/-- Definitional unfolding of `AffineWeyl.affineCartanA`. -/
theorem affineCartanA_def (n : ℕ) : affineCartanA n = Matrix.of fun i j : Fin (n + 1) ↦
    if i = j then 2 else if cycNext n i = j ∨ cycNext n j = i then -1 else 0 := rfl

@[simp, grind =] theorem affineCartanA_apply (n : ℕ) (i j : Fin (n + 1)) :
    affineCartanA n i j =
      if i = j then 2 else if cycNext n i = j ∨ cycNext n j = i then -1 else 0 := rfl

/-- `affineCartanA n` is symmetric. -/
theorem affineCartanA_isSymm (n : ℕ) : (affineCartanA n).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, affineCartanA_apply]; grind

/-- For `2 ≤ n`, `affineCartanA n` agrees with `(TauCeti.AffineDynkinType.A n).cartanMatrix`. -/
theorem affineCartanA_eq_affineDynkinType {n : ℕ} (hn : 2 ≤ n) :
    affineCartanA n = (TauCeti.AffineDynkinType.A n).cartanMatrix := by
  have hg : (TauCeti.AffineDynkinType.A n).IsGraphical := by simp; omega
  ext i j
  have hcm := TauCeti.AffineDynkinType.cartanMatrix_apply hg i j
  have hadj : (cycNext n i = j ∨ cycNext n j = i) ↔
      (TauCeti.AffineDynkinType.A n).graph.Adj i j := by
    rw [TauCeti.AffineDynkinType.graph_A_adj (by omega) i j, cycNext_eq_iff, cycNext_eq_iff]; tauto
  rw [affineCartanA_apply, hcm]; split_ifs <;> tauto

/-- Explicit matrix-vector product formula for `affineCartanA n` over any commutative ring when
`2 ≤ n`. -/
theorem affineCartanA_mulVec_apply {n : ℕ} (hn : 2 ≤ n) {R : Type*} [CommRing R]
    (v : Fin (n + 1) → R) (i : Fin (n + 1)) :
    ∑ j : Fin (n + 1), (affineCartanA n i j : R) * v j =
      2 * v i - v (cycPrev n i) - v (cycNext n i) := by
  have h1 := cycNext_ne_self (by omega) i
  have h2 := cycPrev_ne_self (by omega) i
  have h3 := cycNext_ne_cycPrev hn i
  have hterm (j : Fin (n + 1)) : (affineCartanA n i j : R) * v j =
      (if j = i then 2 * v j else 0) + (if j = cycPrev n i then -v j else 0) +
      (if j = cycNext n i then -v j else 0) := by
    rw [affineCartanA_apply]
    by_cases hji : j = i
    · subst hji; rw [ite_eq_left rfl, ite_eq_right h2.symm, ite_eq_right h1.symm]; simp
    · rw [ite_eq_right (Ne.symm hji), ite_eq_right hji]
      by_cases hprev : j = cycPrev n i
      · subst hprev
        rw [ite_eq_left (Or.inr (cycNext_cycPrev n i)), ite_eq_left rfl, ite_eq_right h3.symm]; ring
      · by_cases hnext : j = cycNext n i
        · subst hnext; rw [ite_eq_left (Or.inl rfl), ite_eq_right hprev, ite_eq_left rfl]; ring
        · have hnc : ¬ (cycNext n i = j ∨ cycNext n j = i) := fun h ↦
            h.elim (Ne.symm hnext) fun hnj ↦ hprev (by rw [← hnj, cycPrev_cycNext])
          rw [ite_eq_right hnc, ite_eq_right hprev, ite_eq_right hnext]; simp
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
  rw [ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _),
    ite_eq_left (Finset.mem_univ _)]; ring

/-- For `2 ≤ n`, every row of `affineCartanA n` sums to `0`. -/
theorem sum_affineCartanA_row {n : ℕ} (hn : 2 ≤ n) (i : Fin (n + 1)) :
    ∑ j : Fin (n + 1), affineCartanA n i j = 0 := by
  simpa using affineCartanA_mulVec_apply hn (fun _ : Fin (n + 1) ↦ (1 : ℤ)) i

/-- For `2 ≤ n`, every column of `affineCartanA n` sums to `0`. -/
theorem sum_affineCartanA_col {n : ℕ} (hn : 2 ≤ n) (j : Fin (n + 1)) :
    ∑ i : Fin (n + 1), affineCartanA n i j = 0 := by
  simp_rw [fun i ↦ (affineCartanA_isSymm n).apply j i]; exact sum_affineCartanA_row hn j

/-- The generalized Cartan matrix of affine type $\mathbf{C}_n^{(1),t}$ on `Fin (n + 1)`. -/
def affineCartanCt (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j ↦
    if i = j then 2 else if i.val = 0 ∧ j.val = 1 then -2
    else if i.val = n ∧ j.val + 1 = n then -2
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0

/-- Definitional unfolding of `AffineWeyl.affineCartanCt`. -/
theorem affineCartanCt_def (n : ℕ) : affineCartanCt n = Matrix.of fun i j : Fin (n + 1) ↦
    if i = j then 2 else if i.val = 0 ∧ j.val = 1 then -2
    else if i.val = n ∧ j.val + 1 = n then -2
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0 := rfl

@[simp, grind =] theorem affineCartanCt_apply (n : ℕ) (i j : Fin (n + 1)) :
    affineCartanCt n i j =
      if i = j then 2 else if i.val = 0 ∧ j.val = 1 then -2
      else if i.val = n ∧ j.val + 1 = n then -2
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0 := rfl

/-- Left null-vector / symmetrizer weights `(1, 2, …, 2, 1)` for `affineCartanCt n`. -/
def ctWeight (n : ℕ) (i : Fin (n + 1)) : ℤ := if i.val = 0 ∨ i.val = n then 1 else 2

/-- Definitional unfolding of `AffineWeyl.ctWeight`. -/
theorem ctWeight_def (n : ℕ) (i : Fin (n + 1)) :
    ctWeight n i = if i.val = 0 ∨ i.val = n then 1 else 2 := rfl

@[simp, grind =] theorem ctWeight_apply (n : ℕ) (i : Fin (n + 1)) :
    ctWeight n i = if i.val = 0 ∨ i.val = n then 1 else 2 := rfl

/-- Every weight `ctWeight n i` is strictly positive. -/
theorem ctWeight_pos (n : ℕ) (i : Fin (n + 1)) : 0 < ctWeight n i := by
  rw [ctWeight_apply]; split_ifs <;> decide

private lemma affineCartanCt_mulVec_one_le {n : ℕ} (hn : 1 ≤ n) {R : Type*} [CommRing R]
    (v : Fin (n + 1) → R) (i : Fin (n + 1)) :
    ∑ j : Fin (n + 1), (affineCartanCt n i j : R) * v j =
      if h0 : i.val = 0 then 2 * v ⟨0, Nat.succ_pos n⟩ - 2 * v ⟨1, by omega⟩
      else if hn_eq : i.val = n then 2 * v ⟨n, Nat.lt_succ_self n⟩ - 2 * v ⟨n - 1, by omega⟩
      else 2 * v i - v ⟨i.val - 1, by omega⟩ - v ⟨i.val + 1, by omega⟩ := by
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · rw [dite_eq_left h0]
    have hterm (j : Fin (n + 1)) : (affineCartanCt n i j : R) * v j =
        (if j.val = 0 then 2 * v j else 0) + (if j.val = 1 then -2 * v j else 0) := by
      have hj := j.isLt; simp only [affineCartanCt_apply, Fin.ext_iff]
      split_ifs <;> first | (exfalso; omega) | (push_cast; ring)
    simp_rw [hterm, Finset.sum_add_distrib, sum_ite_val_eq]
    rw [dite_eq_left (Nat.succ_pos n), dite_eq_left (by omega : 1 < n + 1)]; ring
  · rw [dite_eq_right h0]
    by_cases hn_eq : i.val = n
    · rw [dite_eq_left hn_eq]
      have hterm (j : Fin (n + 1)) : (affineCartanCt n i j : R) * v j =
          (if j.val = n then 2 * v j else 0) + (if j.val = n - 1 then -2 * v j else 0) := by
        have hj := j.isLt; simp only [affineCartanCt_apply, Fin.ext_iff]
        split_ifs <;> first | (exfalso; omega) | (push_cast; ring)
      simp_rw [hterm, Finset.sum_add_distrib, sum_ite_val_eq]
      rw [dite_eq_left (Nat.lt_succ_self n), dite_eq_left (by omega : n - 1 < n + 1)]; ring
    · rw [dite_eq_right hn_eq]
      have hterm (j : Fin (n + 1)) : (affineCartanCt n i j : R) * v j =
          (if j.val = i.val then 2 * v j else 0) + (if j.val = i.val - 1 then -v j else 0) +
          (if j.val = i.val + 1 then -v j else 0) := by
        have hj := j.isLt; simp only [affineCartanCt_apply, Fin.ext_iff]
        split_ifs <;> first | (exfalso; omega) | (push_cast; ring)
      simp_rw [hterm, Finset.sum_add_distrib, sum_ite_val_eq]
      rw [dite_eq_left hi, dite_eq_left (by omega : i.val - 1 < n + 1),
        dite_eq_left (by omega : i.val + 1 < n + 1), show (⟨i.val, hi⟩ : Fin (n + 1)) = i from rfl]
      ring

/-- Explicit 3-way matrix-vector product formula for `affineCartanCt n` over any commutative ring
when `2 ≤ n`. -/
theorem affineCartanCt_mulVec_apply {n : ℕ} (hn : 2 ≤ n) {R : Type*} [CommRing R]
    (v : Fin (n + 1) → R) (i : Fin (n + 1)) :
    ∑ j : Fin (n + 1), (affineCartanCt n i j : R) * v j =
      if h0 : i.val = 0 then 2 * v ⟨0, Nat.succ_pos n⟩ - 2 * v ⟨1, by omega⟩
      else if hmid : 0 < i.val ∧ i.val < n then
        2 * v i - v ⟨i.val - 1, by omega⟩ - v ⟨i.val + 1, by omega⟩
      else 2 * v ⟨n, Nat.lt_succ_self n⟩ - 2 * v ⟨n - 1, by omega⟩ := by
  rw [affineCartanCt_mulVec_one_le (by omega) v i]; have hi := i.isLt
  by_cases h0 : i.val = 0
  · simp [h0]
  · rw [dite_eq_right h0, dite_eq_right h0]
    by_cases hn_eq : i.val = n
    · rw [dite_eq_left hn_eq, dite_eq_right (by omega : ¬ (0 < i.val ∧ i.val < n))]
    · rw [dite_eq_right hn_eq, dite_eq_left (by omega : 0 < i.val ∧ i.val < n)]

/-- For `1 ≤ n`, every row of `affineCartanCt n` sums to `0`. -/
theorem sum_affineCartanCt_row {n : ℕ} (hn : 1 ≤ n) (i : Fin (n + 1)) :
    ∑ j : Fin (n + 1), affineCartanCt n i j = 0 := by
  have h := affineCartanCt_mulVec_one_le hn (fun _ : Fin (n + 1) ↦ (1 : ℤ)) i
  simp only [Int.cast_id, mul_one] at h; rw [h]; split_ifs <;> ring

/-- For `2 ≤ n`, `ctWeight n` is a left null vector for every column of `affineCartanCt n`. -/
theorem sum_ctWeight_mul_affineCartanCt_col {n : ℕ} (hn : 2 ≤ n) (j : Fin (n + 1)) :
    ∑ i : Fin (n + 1), ctWeight n i * affineCartanCt n i j = 0 := by
  have hj := j.isLt
  by_cases hj0 : j.val = 0
  · have hterm (i : Fin (n + 1)) : ctWeight n i * affineCartanCt n i j =
        (if i.val = 0 then 2 else 0) + (if i.val = 1 then -2 else 0) := by
      have hi := i.isLt; simp only [ctWeight_apply, affineCartanCt_apply, Fin.ext_iff]
      split_ifs <;> omega
    simp_rw [hterm, Finset.sum_add_distrib, sum_ite_val_eq]
    rw [dite_eq_left (Nat.succ_pos n), dite_eq_left (by omega : 1 < n + 1)]; decide
  · by_cases hjn : j.val = n
    · have hterm (i : Fin (n + 1)) : ctWeight n i * affineCartanCt n i j =
          (if i.val = n then 2 else 0) + (if i.val = n - 1 then -2 else 0) := by
        have hi := i.isLt; simp only [ctWeight_apply, affineCartanCt_apply, Fin.ext_iff]
        split_ifs <;> omega
      simp_rw [hterm, Finset.sum_add_distrib, sum_ite_val_eq]
      rw [dite_eq_left (Nat.lt_succ_self n), dite_eq_left (by omega : n - 1 < n + 1)]; decide
    · have hterm (i : Fin (n + 1)) : ctWeight n i * affineCartanCt n i j =
          (if i.val = j.val then 4 else 0) + (if i.val = j.val - 1 then -2 else 0) +
          (if i.val = j.val + 1 then -2 else 0) := by
        have hi := i.isLt; simp only [ctWeight_apply, affineCartanCt_apply, Fin.ext_iff]
        split_ifs <;> omega
      simp_rw [hterm, Finset.sum_add_distrib, sum_ite_val_eq]
      rw [dite_eq_left hj, dite_eq_left (by omega : j.val - 1 < n + 1),
        dite_eq_left (by omega : j.val + 1 < n + 1)]; decide

/-- The reversed $\mathbf{C}_n$-type Cartan matrix on `Fin n`: `2` on the diagonal, `-2` at
`(0, 1)` when `2 ≤ n`, `-1` at all other adjacent pairs, and `0` elsewhere. -/
def cartanMatrixCType (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦
    if i = j then 2 else if i.val = 0 ∧ j.val = 1 then -2
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0

/-- Definitional unfolding of `AffineWeyl.cartanMatrixCType`. -/
theorem cartanMatrixCType_def (n : ℕ) : cartanMatrixCType n = Matrix.of fun i j : Fin n ↦
    if i = j then 2 else if i.val = 0 ∧ j.val = 1 then -2
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0 := rfl

@[simp, grind =] theorem cartanMatrixCType_apply (n : ℕ) (i j : Fin n) :
    cartanMatrixCType n i j =
      if i = j then 2 else if i.val = 0 ∧ j.val = 1 then -2
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0 := rfl

/-- `cartanMatrixCType n` is obtained from `CartanMatrix.C n` by index reversal `Fin.rev`. -/
theorem cartanMatrixCType_eq_submatrix_rev (n : ℕ) :
    cartanMatrixCType n = (CartanMatrix.C n).submatrix Fin.rev Fin.rev := by
  ext i j
  simp only [cartanMatrixCType_apply, Matrix.submatrix_apply, CartanMatrix.C, Matrix.of_apply,
    Fin.val_rev, Fin.ext_iff]
  have := i.isLt; have := j.isLt; split_ifs <;> omega

/-! ### Section 2: Exact Inverse `invCartanA` Boundary and Inversion Identities -/

/-- Sum of the first and last entries in any row of `AlgebraicGeometry.invCartanA n` equals `1`
for `2 ≤ n`. -/
theorem invCartanA_apply_zero_add_last {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    AlgebraicGeometry.invCartanA n i ⟨0, by omega⟩ +
      AlgebraicGeometry.invCartanA n i ⟨n - 1, by omega⟩ = 1 := by
  rw [AlgebraicGeometry.invCartanA_apply, AlgebraicGeometry.invCartanA_apply]
  have hi := i.isLt
  simp only [Nat.min_zero, Nat.max_zero, min_eq_left (by omega : i.val ≤ n - 1),
    max_eq_right (by omega : i.val ≤ n - 1), show n - (n - 1) = 1 by omega, mul_one, zero_add,
    one_mul]
  rw [← add_div, ← Nat.cast_add, show n - i.val + (i.val + 1) = n + 1 by omega]
  push_cast; exact div_self (by positivity)

/-- Sum of the first and last entries in any column of `AlgebraicGeometry.invCartanA n` equals `1`
for `2 ≤ n`. -/
theorem invCartanA_apply_last_add_zero {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    AlgebraicGeometry.invCartanA n ⟨0, by omega⟩ j +
      AlgebraicGeometry.invCartanA n ⟨n - 1, by omega⟩ j = 1 := by
  have h1 := (AlgebraicGeometry.isSymm_invCartanA n).apply j ⟨0, by omega⟩
  have h2 := (AlgebraicGeometry.isSymm_invCartanA n).apply j ⟨n - 1, by omega⟩
  change AlgebraicGeometry.invCartanA n ⟨0, by omega⟩ j = _ at h1
  change AlgebraicGeometry.invCartanA n ⟨n - 1, by omega⟩ j = _ at h2
  rw [h1, h2]; exact invCartanA_apply_zero_add_last hn j

private lemma affineCartanA_castSucc_castSucc (n : ℕ) (j s : Fin n) :
    affineCartanA n j.castSucc s.castSucc = AlgebraicGeometry.cartanMatrixA n j s := by
  have := j.isLt; have := s.isLt
  simp only [affineCartanA_apply, AlgebraicGeometry.cartanMatrixA_apply, Fin.ext_iff, val_cycNext,
    Fin.val_castSucc, Nat.mod_eq_of_lt (by omega : j.val + 1 < n + 1),
    Nat.mod_eq_of_lt (by omega : s.val + 1 < n + 1)]

private lemma affineCartanA_castSucc_last {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    affineCartanA n j.castSucc (Fin.last n) =
      (if j = ⟨0, by omega⟩ then -1 else 0) + (if j = ⟨n - 1, by omega⟩ then -1 else 0) := by
  have := j.isLt
  simp only [affineCartanA_apply, Fin.ext_iff, val_cycNext, Fin.val_castSucc, Fin.val_last,
    Nat.mod_eq_of_lt (by omega : j.val + 1 < n + 1), Nat.mod_self]; split_ifs <;> omega

/-- Multiplying the first `n` rows of `(affineCartanA n) *ᵥ v` on the left by
`AlgebraicGeometry.invCartanA n` recovers `v i.castSucc - v (Fin.last n)`. -/
theorem sum_invCartanA_mul_affineCartanA_mulVec {n : ℕ} (hn : 2 ≤ n)
    (v : Fin (n + 1) → ℝ) (i : Fin n) :
    ∑ j : Fin n, (AlgebraicGeometry.invCartanA n i j : ℝ) *
      (∑ t : Fin (n + 1), (affineCartanA n j.castSucc t : ℝ) * v t) =
      v i.castSucc - v (Fin.last n) := by
  have hsplit (j : Fin n) : ∑ t : Fin (n + 1), (affineCartanA n j.castSucc t : ℝ) * v t =
      (∑ s : Fin n, (AlgebraicGeometry.cartanMatrixA n j s : ℝ) * v s.castSucc) +
        (affineCartanA n j.castSucc (Fin.last n) : ℝ) * v (Fin.last n) := by
    rw [Fin.sum_univ_castSucc]
    exact congrArg (· + _) (Finset.sum_congr rfl fun s _ ↦ by rw [affineCartanA_castSucc_castSucc])
  simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
  have hfirst : ∑ j : Fin n, (AlgebraicGeometry.invCartanA n i j : ℝ) *
      ∑ s : Fin n, (AlgebraicGeometry.cartanMatrixA n j s : ℝ) * v s.castSucc = v i.castSucc := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have hinv (s : Fin n) : ∑ j : Fin n, (AlgebraicGeometry.invCartanA n i j : ℝ) *
        ((AlgebraicGeometry.cartanMatrixA n j s : ℝ) * v s.castSucc) =
        (if i = s then (1 : ℝ) else 0) * v s.castSucc := by
      rw [show ∑ j : Fin n, (AlgebraicGeometry.invCartanA n i j : ℝ) *
          ((AlgebraicGeometry.cartanMatrixA n j s : ℝ) * v s.castSucc) =
        (∑ j, (AlgebraicGeometry.invCartanA n i j : ℝ) *
          (AlgebraicGeometry.cartanMatrixA n j s : ℝ)) * v s.castSucc by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      congr 1
      have hQ := congrFun₂ (AlgebraicGeometry.invCartanA_mul_cartanMatrixA n) i s
      simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply] at hQ
      have hR := congrArg (Rat.cast : ℚ → ℝ) hQ; push_cast at hR
      simpa [apply_ite (Rat.cast : ℚ → ℝ)] using hR
    simp_rw [hinv, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]
    exact ite_eq_left (Finset.mem_univ i)
  have hsum_j : ∑ j : Fin n, (AlgebraicGeometry.invCartanA n i j : ℝ) *
      (affineCartanA n j.castSucc (Fin.last n) : ℝ) = -1 := by
    have hj_eq (j : Fin n) : (AlgebraicGeometry.invCartanA n i j : ℝ) *
        (affineCartanA n j.castSucc (Fin.last n) : ℝ) =
        (if j = ⟨0, by omega⟩ then -(AlgebraicGeometry.invCartanA n i j : ℝ) else 0) +
        (if j = ⟨n - 1, by omega⟩ then -(AlgebraicGeometry.invCartanA n i j : ℝ) else 0) := by
      rw [affineCartanA_castSucc_last hn j]; push_cast; split_ifs <;> ring
    simp_rw [hj_eq, Finset.sum_add_distrib, Finset.sum_ite_eq']
    rw [ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)]
    have h01 := congrArg (Rat.cast : ℚ → ℝ) (invCartanA_apply_zero_add_last hn i)
    push_cast at h01; linarith
  have hlast : ∑ j : Fin n, (AlgebraicGeometry.invCartanA n i j : ℝ) *
      ((affineCartanA n j.castSucc (Fin.last n) : ℝ) * v (Fin.last n)) = -v (Fin.last n) := by
    rw [show ∑ j : Fin n, (AlgebraicGeometry.invCartanA n i j : ℝ) *
        ((affineCartanA n j.castSucc (Fin.last n) : ℝ) * v (Fin.last n)) =
      (∑ j, (AlgebraicGeometry.invCartanA n i j : ℝ) *
        (affineCartanA n j.castSucc (Fin.last n) : ℝ)) * v (Fin.last n) by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hsum_j]; ring
  rw [hfirst, hlast]; ring

/-! ### Section 3: Pohozaev Quadratic Forms and Exact Algebraic Equivalences -/

/-- Pohozaev quadratic identity of affine type $\mathbf{A}_n^{(1)}$:
$\sum_{i} (\sigma_i - \sigma_{i+1})^2 = 4 \sum_{i} \mu_i \sigma_i$. -/
def SatisfiesPohozaevA (n : ℕ) (μ σ : Fin (n + 1) → ℝ) : Prop :=
  ∑ i : Fin (n + 1), (σ i - σ (cycNext n i)) ^ 2 = 4 * ∑ i : Fin (n + 1), μ i * σ i

/-- Definitional unfolding of `AffineWeyl.SatisfiesPohozaevA`. -/
theorem satisfiesPohozaevA_def (n : ℕ) (μ σ : Fin (n + 1) → ℝ) :
    SatisfiesPohozaevA n μ σ =
      (∑ i : Fin (n + 1), (σ i - σ (cycNext n i)) ^ 2 = 4 * ∑ i : Fin (n + 1), μ i * σ i) := rfl

@[simp, grind =] theorem satisfiesPohozaevA_iff (n : ℕ) (μ σ : Fin (n + 1) → ℝ) :
    SatisfiesPohozaevA n μ σ ↔
      ∑ i : Fin (n + 1), (σ i - σ (cycNext n i)) ^ 2 = 4 * ∑ i : Fin (n + 1), μ i * σ i := Iff.rfl

private lemma sum_sq_sub_cycNext_eq_quad_affineCartanA {n : ℕ} (hn : 2 ≤ n)
    (σ : Fin (n + 1) → ℝ) : ∑ i : Fin (n + 1), (σ i - σ (cycNext n i)) ^ 2 =
      ∑ i : Fin (n + 1), σ i * ∑ j : Fin (n + 1), (affineCartanA n i j : ℝ) * σ j := by
  have hperm_sq : ∑ i : Fin (n + 1), σ (cycNext n i) ^ 2 = ∑ i : Fin (n + 1), σ i ^ 2 :=
    Equiv.sum_comp (cycNextPerm n) (fun x ↦ σ x ^ 2)
  have hperm_prev :
      ∑ i : Fin (n + 1), σ i * σ (cycPrev n i) = ∑ i : Fin (n + 1), σ i * σ (cycNext n i) := by
    refine (?_ : _ = ∑ i, σ (cycNext n i) * σ i).trans
      (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
    simpa [cycNextPerm_apply, cycNextPerm_symm_apply] using
      (Equiv.sum_comp (cycNextPerm n) (fun x ↦ σ x * σ (cycPrev n x))).symm
  have hmul : ∑ i : Fin (n + 1), σ i * ∑ j : Fin (n + 1), (affineCartanA n i j : ℝ) * σ j =
      2 * (∑ i, σ i ^ 2) - (∑ i, σ i * σ (cycPrev n i)) - (∑ i, σ i * σ (cycNext n i)) := by
    simp_rw [affineCartanA_mulVec_apply hn σ,
      show ∀ i, σ i * (2 * σ i - σ (cycPrev n i) - σ (cycNext n i)) =
        2 * σ i ^ 2 - σ i * σ (cycPrev n i) - σ i * σ (cycNext n i) from fun _ ↦ by ring,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hexp : ∑ i : Fin (n + 1), (σ i - σ (cycNext n i)) ^ 2 =
      (∑ i, σ i ^ 2) + (∑ i, σ (cycNext n i) ^ 2) - 2 * ∑ i, σ i * σ (cycNext n i) := by
    simp_rw [show ∀ i, (σ i - σ (cycNext n i)) ^ 2 =
        σ i ^ 2 + σ (cycNext n i) ^ 2 - 2 * (σ i * σ (cycNext n i)) from fun _ ↦ by ring,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

/-- Equivalence between `SatisfiesPohozaevA n μ σ` and the Cartan quadratic form identity
$\sum_i \sigma_i (\sum_j k_{ij} \sigma_j - 2 \mu_i) = 2 \sum_i \mu_i \sigma_i$. -/
theorem satisfiesPohozaevA_iff_cartan {n : ℕ} (hn : 2 ≤ n) (μ σ : Fin (n + 1) → ℝ) :
    SatisfiesPohozaevA n μ σ ↔
      ∑ i : Fin (n + 1), σ i * (∑ j : Fin (n + 1), (affineCartanA n i j : ℝ) * σ j - 2 * μ i) =
        2 * ∑ i : Fin (n + 1), μ i * σ i := by
  rw [satisfiesPohozaevA_iff, sum_sq_sub_cycNext_eq_quad_affineCartanA hn σ]
  have hlin :
      ∑ i : Fin (n + 1), σ i * (∑ j : Fin (n + 1), (affineCartanA n i j : ℝ) * σ j - 2 * μ i) =
        (∑ i, σ i * ∑ j, (affineCartanA n i j : ℝ) * σ j) - 2 * ∑ i, μ i * σ i := by
    simp_rw [show ∀ i, σ i * (∑ j : Fin (n + 1), (affineCartanA n i j : ℝ) * σ j - 2 * μ i) =
        σ i * (∑ j, (affineCartanA n i j : ℝ) * σ j) - 2 * (μ i * σ i) from fun _ ↦ by ring,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hlin]; constructor <;> intro h <;> linarith

/-- Equivalence between `SatisfiesPohozaevA n (fun i ↦ 1 + α i) σ` and the finite $\mathbf{A}_n$
inverse-Cartan Pohozaev equation when $\sum_i \alpha_i = 0$. -/
theorem satisfiesPohozaevA_iff_invCartanA {n : ℕ} (hn : 2 ≤ n) (α σ : Fin (n + 1) → ℝ)
    (hα : ∑ i : Fin (n + 1), α i = 0) :
    SatisfiesPohozaevA n (fun i ↦ 1 + α i) σ ↔
      ∑ i : Fin n, ∑ j : Fin n, (AlgebraicGeometry.invCartanA n i j : ℝ) *
          (∑ t : Fin (n + 1), (affineCartanA n i.castSucc t : ℝ) * σ t - 2 * α i.castSucc) *
          (∑ s : Fin (n + 1), (affineCartanA n j.castSucc s : ℝ) * σ s - 2 * α j.castSucc) -
        4 * ∑ i : Fin n, ∑ j : Fin n,
          (AlgebraicGeometry.invCartanA n i j : ℝ) * α i.castSucc * α j.castSucc -
        4 * ∑ i : Fin (n + 1), σ i = 0 := by
  let K (i : Fin n) : ℝ := ∑ t : Fin (n + 1), (affineCartanA n i.castSucc t : ℝ) * σ t
  have hsymm (i j : Fin n) :
      (AlgebraicGeometry.invCartanA n i j : ℝ) = (AlgebraicGeometry.invCartanA n j i : ℝ) := by
    exact_mod_cast (AlgebraicGeometry.isSymm_invCartanA n).apply j i
  have hinvK (i : Fin n) : ∑ j : Fin n, (AlgebraicGeometry.invCartanA n i j : ℝ) * K j =
      σ i.castSucc - σ (Fin.last n) := sum_invCartanA_mul_affineCartanA_mulVec hn σ i
  have hinvK_left (j : Fin n) : ∑ i : Fin n, (AlgebraicGeometry.invCartanA n i j : ℝ) * K i =
      σ j.castSucc - σ (Fin.last n) := by simp_rw [hsymm _ j]; exact hinvK j
  have hsumK :
      ∑ i : Fin n, K i = -(∑ s : Fin (n + 1), (affineCartanA n (Fin.last n) s : ℝ) * σ s) := by
    have htotal : ∑ i : Fin (n + 1), ∑ s : Fin (n + 1), (affineCartanA n i s : ℝ) * σ s = 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [← Finset.sum_mul, show ∑ i : Fin (n + 1), (affineCartanA n i s : ℝ) = 0 by
        exact_mod_cast sum_affineCartanA_col hn s, zero_mul]
    rw [Fin.sum_univ_castSucc] at htotal; linarith
  have hQ1 : ∑ i : Fin n, ∑ j : Fin n, (AlgebraicGeometry.invCartanA n i j : ℝ) * K i * K j =
      ∑ i : Fin (n + 1), (σ i - σ (cycNext n i)) ^ 2 := by
    have hsplit_all : ∑ i : Fin (n + 1), σ i * ∑ s : Fin (n + 1), (affineCartanA n i s : ℝ) * σ s =
        (∑ i : Fin n, σ i.castSucc * K i) - (∑ i : Fin n, K i) * σ (Fin.last n) := by
      rw [Fin.sum_univ_castSucc (f := fun i : Fin (n + 1) ↦
        σ i * ∑ s : Fin (n + 1), (affineCartanA n i s : ℝ) * σ s), hsumK]; dsimp only [K]; ring
    calc
      ∑ i : Fin n, ∑ j : Fin n, (AlgebraicGeometry.invCartanA n i j : ℝ) * K i * K j
        = ∑ i : Fin n, K i * (σ i.castSucc - σ (Fin.last n)) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [← hinvK i, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (∑ i : Fin n, σ i.castSucc * K i) - (∑ i : Fin n, K i) * σ (Fin.last n) := by
            simp_rw [show ∀ i : Fin n, K i * (σ i.castSucc - σ (Fin.last n)) =
                σ i.castSucc * K i - K i * σ (Fin.last n) from fun _ ↦ by ring,
              Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = ∑ i : Fin (n + 1), (σ i - σ (cycNext n i)) ^ 2 :=
            hsplit_all.symm.trans (sum_sq_sub_cycNext_eq_quad_affineCartanA hn σ).symm
  have hα_sum_cast : ∑ i : Fin n, α i.castSucc = -α (Fin.last n) := by
    have h := hα; rw [Fin.sum_univ_castSucc] at h; linarith
  have hQ2 : ∑ i : Fin n, ∑ j : Fin n,
      (AlgebraicGeometry.invCartanA n i j : ℝ) * K i * α j.castSucc =
      ∑ j : Fin (n + 1), α j * σ j := by
    rw [Finset.sum_comm]
    calc
      ∑ j : Fin n, ∑ i : Fin n, (AlgebraicGeometry.invCartanA n i j : ℝ) * K i * α j.castSucc
        = ∑ j : Fin n, α j.castSucc * (σ j.castSucc - σ (Fin.last n)) :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [← hinvK_left j, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (∑ j : Fin n, α j.castSucc * σ j.castSucc) -
            (∑ j : Fin n, α j.castSucc) * σ (Fin.last n) := by
            simp_rw [show ∀ j : Fin n, α j.castSucc * (σ j.castSucc - σ (Fin.last n)) =
                α j.castSucc * σ j.castSucc - α j.castSucc * σ (Fin.last n) from fun _ ↦ by ring,
              Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = ∑ j : Fin (n + 1), α j * σ j := by
            rw [hα_sum_cast, Fin.sum_univ_castSucc (f := fun j ↦ α j * σ j)]; ring
  have hQ3 : ∑ i : Fin n, ∑ j : Fin n,
      (AlgebraicGeometry.invCartanA n i j : ℝ) * α i.castSucc * K j =
      ∑ i : Fin (n + 1), α i * σ i := by
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_).trans hQ2
    rw [hsymm i j]; ring
  have hexpand : ∑ i : Fin n, ∑ j : Fin n, (AlgebraicGeometry.invCartanA n i j : ℝ) *
        (K i - 2 * α i.castSucc) * (K j - 2 * α j.castSucc) -
      4 * ∑ i : Fin n, ∑ j : Fin n,
        (AlgebraicGeometry.invCartanA n i j : ℝ) * α i.castSucc * α j.castSucc =
      (∑ i, ∑ j, (AlgebraicGeometry.invCartanA n i j : ℝ) * K i * K j) -
        2 * (∑ i, ∑ j, (AlgebraicGeometry.invCartanA n i j : ℝ) * K i * α j.castSucc) -
        2 * (∑ i, ∑ j, (AlgebraicGeometry.invCartanA n i j : ℝ) * α i.castSucc * K j) := by
    have hpt (i j : Fin n) : (AlgebraicGeometry.invCartanA n i j : ℝ) *
          (K i - 2 * α i.castSucc) * (K j - 2 * α j.castSucc) =
        ((AlgebraicGeometry.invCartanA n i j : ℝ) * K i * K j -
          2 * ((AlgebraicGeometry.invCartanA n i j : ℝ) * K i * α j.castSucc) -
          2 * ((AlgebraicGeometry.invCartanA n i j : ℝ) * α i.castSucc * K j)) +
          4 * ((AlgebraicGeometry.invCartanA n i j : ℝ) * α i.castSucc * α j.castSucc) := by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have hmu : ∑ i : Fin (n + 1), (1 + α i) * σ i = (∑ i, σ i) + (∑ i, α i * σ i) := by
    simp_rw [show ∀ i, (1 + α i) * σ i = σ i + α i * σ i from fun _ ↦ by ring,
      Finset.sum_add_distrib]
  rw [satisfiesPohozaevA_iff]
  change ∑ i : Fin (n + 1), (σ i - σ (cycNext n i)) ^ 2 = 4 * ∑ i : Fin (n + 1), (1 + α i) * σ i ↔
    (∑ i : Fin n, ∑ j : Fin n, (AlgebraicGeometry.invCartanA n i j : ℝ) *
        (K i - 2 * α i.castSucc) * (K j - 2 * α j.castSucc) -
      4 * ∑ i : Fin n, ∑ j : Fin n,
        (AlgebraicGeometry.invCartanA n i j : ℝ) * α i.castSucc * α j.castSucc) -
      4 * ∑ i : Fin (n + 1), σ i = 0
  rw [hexpand, hQ1, hQ2, hQ3, hmu]; constructor <;> intro h <;> linarith

/-- Pohozaev quadratic identity of affine type $\mathbf{C}_n^{(1),t}$:
$\sum_{i=0}^{n-1} (\sigma_i - \sigma_{i+1})^2 = 2 \sum_{i=0}^n w_i \mu_i \sigma_i$. -/
def SatisfiesPohozaevCt (n : ℕ) (μ σ : Fin (n + 1) → ℝ) : Prop :=
  ∑ i : Fin n, (σ i.castSucc - σ i.succ) ^ 2 =
    2 * ∑ i : Fin (n + 1), (ctWeight n i : ℝ) * μ i * σ i

/-- Definitional unfolding of `AffineWeyl.SatisfiesPohozaevCt`. -/
theorem satisfiesPohozaevCt_def (n : ℕ) (μ σ : Fin (n + 1) → ℝ) :
    SatisfiesPohozaevCt n μ σ =
      (∑ i : Fin n, (σ i.castSucc - σ i.succ) ^ 2 =
        2 * ∑ i : Fin (n + 1), (ctWeight n i : ℝ) * μ i * σ i) := rfl

@[simp, grind =] theorem satisfiesPohozaevCt_iff (n : ℕ) (μ σ : Fin (n + 1) → ℝ) :
    SatisfiesPohozaevCt n μ σ ↔
      ∑ i : Fin n, (σ i.castSucc - σ i.succ) ^ 2 =
        2 * ∑ i : Fin (n + 1), (ctWeight n i : ℝ) * μ i * σ i := Iff.rfl

/-! ### Section 4: Folding Embedding
$\mathbf{C}_n^{(1),t} \hookrightarrow \mathbf{A}_{2n-1}^{(1)}$ and $\mathbf{C}^t$ Equivalence -/

/-- Folding index map `Fin (2 * n) → Fin (n + 1)` sending `i ≤ n` to `i` and `i > n` to
`2 * n - i`. -/
def foldIdx (n : ℕ) (hn : 1 ≤ n) (i : Fin (2 * n)) : Fin (n + 1) :=
  if h : i.val ≤ n then ⟨i.val, Nat.lt_succ_of_le h⟩
  else ⟨2 * n - i.val, by have := i.isLt; have := hn; omega⟩

/-- Definitional unfolding of `AffineWeyl.foldIdx`. -/
theorem foldIdx_def (n : ℕ) (hn : 1 ≤ n) (i : Fin (2 * n)) : foldIdx n hn i =
    if h : i.val ≤ n then ⟨i.val, Nat.lt_succ_of_le h⟩
    else ⟨2 * n - i.val, by have := i.isLt; have := hn; omega⟩ := rfl

@[simp, grind =] theorem val_foldIdx (n : ℕ) (hn : 1 ≤ n) (i : Fin (2 * n)) :
    (foldIdx n hn i).val = if i.val ≤ n then i.val else 2 * n - i.val := by
  rw [foldIdx_def]; split_ifs <;> rfl

@[simp] theorem foldIdx_of_le (n : ℕ) (hn : 1 ≤ n) (i : Fin (2 * n)) (hi : i.val ≤ n) :
    foldIdx n hn i = ⟨i.val, Nat.lt_succ_of_le hi⟩ := dite_eq_left hi

@[simp] theorem foldIdx_of_gt (n : ℕ) (hn : 1 ≤ n) (i : Fin (2 * n)) (hi : n < i.val) :
    foldIdx n hn i = ⟨2 * n - i.val, by omega⟩ := dite_eq_right (by omega)

/-- Folding vector embedding lifting `u : Fin (n + 1) → R` to `Fin (2 * n) → R` via `foldIdx`. -/
def foldCtToA {R : Type*} (n : ℕ) (hn : 1 ≤ n) (u : Fin (n + 1) → R) : Fin (2 * n) → R :=
  fun i ↦ u (foldIdx n hn i)

/-- Definitional unfolding of `AffineWeyl.foldCtToA`. -/
theorem foldCtToA_def {R : Type*} (n : ℕ) (hn : 1 ≤ n) (u : Fin (n + 1) → R) :
    foldCtToA n hn u = fun i ↦ u (foldIdx n hn i) := rfl

@[simp, grind =] theorem foldCtToA_apply {R : Type*} (n : ℕ) (hn : 1 ≤ n) (u : Fin (n + 1) → R)
    (i : Fin (2 * n)) : foldCtToA n hn u i = u (foldIdx n hn i) := rfl

private lemma sum_fin_succ_split {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 1 ≤ n)
    (f : Fin (n + 1) → M) : ∑ j : Fin (n + 1), f j =
      f ⟨0, Nat.succ_pos n⟩ + (∑ k : Fin (n - 1), f ⟨k.val + 1, by omega⟩) +
        f ⟨n, Nat.lt_succ_self n⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ,
    ← Equiv.sum_comp (finCongr (by omega) : Fin m ≃ Fin (m + 1 - 1))]; rfl

private lemma sum_fin_two_mul {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 1 ≤ n)
    (g : Fin (2 * n) → M) : ∑ i : Fin (2 * n), g i =
      g ⟨0, by omega⟩ + (∑ k : Fin (n - 1), g ⟨k.val + 1, by omega⟩) +
        g ⟨n, by omega⟩ + (∑ k : Fin (n - 1), g ⟨2 * n - (k.val + 1), by omega⟩) := by
  let e : Fin ((n + 1) + (n - 1)) ≃ Fin (2 * n) := finCongr (by omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  have hleft : ∑ a : Fin (n + 1), g (e (Fin.castAdd (n - 1) a)) =
      g ⟨0, by omega⟩ + (∑ k : Fin (n - 1), g ⟨k.val + 1, by omega⟩) + g ⟨n, by omega⟩ := by
    rw [sum_fin_succ_split hn]
    have h0 : e (Fin.castAdd (n - 1) ⟨0, Nat.succ_pos n⟩) = ⟨0, by omega⟩ := Fin.ext rfl
    have hl : e (Fin.castAdd (n - 1) ⟨n, Nat.lt_succ_self n⟩) = ⟨n, by omega⟩ := Fin.ext rfl
    have hm : ∑ k : Fin (n - 1), g (e (Fin.castAdd (n - 1) ⟨k.val + 1, by omega⟩)) =
        ∑ k : Fin (n - 1), g ⟨k.val + 1, by omega⟩ := Finset.sum_congr rfl fun _ _ ↦ by congr 1
    rw [h0, hl, hm]
  have hright : ∑ b : Fin (n - 1), g (e (Fin.natAdd (n + 1) b)) =
      ∑ k : Fin (n - 1), g ⟨2 * n - (k.val + 1), by omega⟩ := by
    rw [← Equiv.sum_comp Fin.revPerm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; ext; have := k.isLt
    simp only [e, finCongr_apply, Fin.val_cast, Fin.val_natAdd, Fin.revPerm_apply, Fin.val_rev]
    omega
  rw [hleft, hright, add_assoc]

/-- Summing a folded vector over `Fin (2 * n)` equals the `ctWeight`-weighted sum over
`Fin (n + 1)`. -/
theorem sum_foldCtToA {R : Type*} [CommRing R] (n : ℕ) (hn : 1 ≤ n) (u : Fin (n + 1) → R) :
    ∑ i : Fin (2 * n), foldCtToA n hn u i = ∑ j : Fin (n + 1), (ctWeight n j : R) * u j := by
  rw [sum_fin_two_mul hn, sum_fin_succ_split hn]
  have h0 : foldCtToA n hn u ⟨0, by omega⟩ = u ⟨0, Nat.succ_pos n⟩ :=
    foldIdx_of_le n hn ⟨0, by omega⟩ (Nat.zero_le n) ▸ rfl
  have hn_pt : foldCtToA n hn u ⟨n, by omega⟩ = u ⟨n, Nat.lt_succ_self n⟩ :=
    foldIdx_of_le n hn ⟨n, by omega⟩ (le_refl n) ▸ rfl
  have h1 : ∑ k : Fin (n - 1), foldCtToA n hn u ⟨k.val + 1, by omega⟩ =
      ∑ k : Fin (n - 1), u ⟨k.val + 1, by omega⟩ := Finset.sum_congr rfl fun k _ ↦ by
    have := k.isLt; rw [foldCtToA_apply, foldIdx_of_le _ _ _ (by dsimp only; omega)]
  have h2 : ∑ k : Fin (n - 1), foldCtToA n hn u ⟨2 * n - (k.val + 1), by omega⟩ =
      ∑ k : Fin (n - 1), u ⟨k.val + 1, by omega⟩ := Finset.sum_congr rfl fun k _ ↦ by
    have := k.isLt; rw [foldCtToA_apply, foldIdx_of_gt _ _ _ (by dsimp only; omega)]
    congr 1; ext; dsimp only; omega
  have hw0 : (ctWeight n ⟨0, Nat.succ_pos n⟩ : R) = 1 := by
    rw [ctWeight_apply, ite_eq_left (Or.inl rfl)]; simp
  have hwl : (ctWeight n ⟨n, Nat.lt_succ_self n⟩ : R) = 1 := by
    rw [ctWeight_apply, ite_eq_left (Or.inr rfl)]; simp
  have hwm : ∑ k : Fin (n - 1), (ctWeight n ⟨k.val + 1, by omega⟩ : R) * u ⟨k.val + 1, by omega⟩ =
      2 * ∑ k : Fin (n - 1), u ⟨k.val + 1, by omega⟩ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have := k.isLt; rw [ctWeight_apply, ite_eq_right (by dsimp only; omega)]; push_cast; rfl
  rw [h0, hn_pt, h1, h2, hw0, hwl, hwm]; ring

/-- Equivariance of matrix-vector multiplication under the folding embedding
$\mathbf{C}_n^{(1),t} \hookrightarrow \mathbf{A}_{2n-1}^{(1)}$. -/
theorem affineCartanA_mulVec_foldCtToA (n : ℕ) (hn : 2 ≤ n) {R : Type*} [CommRing R]
    (u : Fin (n + 1) → R) (i : Fin (2 * n)) :
    ∑ j : Fin (2 * n),
        (affineCartanA (2 * n - 1) (Fin.cast (by omega) i) (Fin.cast (by omega) j) : R) *
          foldCtToA n (by omega) u j =
      ∑ t : Fin (n + 1), (affineCartanCt n (foldIdx n (by omega) i) t : R) * u t := by
  let ec : Fin (2 * n) ≃ Fin (2 * n - 1 + 1) := finCongr (by omega)
  let v : Fin (2 * n - 1 + 1) → R := fun x ↦ foldCtToA n (by omega) u (ec.symm x)
  have hlhs : ∑ j : Fin (2 * n),
      (affineCartanA (2 * n - 1) (Fin.cast (by omega) i) (Fin.cast (by omega) j) : R) *
        foldCtToA n (by omega) u j =
      ∑ x : Fin (2 * n - 1 + 1), (affineCartanA (2 * n - 1) (ec i) x : R) * v x := by
    rw [← Equiv.sum_comp ec]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [v, ec]; simp [finCongr_apply]
  rw [hlhs, affineCartanA_mulVec_apply (by omega : 2 ≤ 2 * n - 1) v (ec i),
    affineCartanCt_mulVec_apply hn u (foldIdx n (by omega) i)]
  have hi := i.isLt
  have hvi : v (ec i) = u (foldIdx n (by omega) i) := by simp [v]
  have hp_val : (ec.symm (cycPrev (2 * n - 1) (ec i))).val =
      if i.val = 0 then 2 * n - 1 else i.val - 1 := by
    simp only [ec, finCongr_symm, finCongr_apply, Fin.val_cast, val_cycPrev]
    split_ifs with h0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
    · rw [show i.val + (2 * n - 1) = (i.val - 1) + (2 * n - 1 + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hn_val : (ec.symm (cycNext (2 * n - 1) (ec i))).val =
      if i.val = 2 * n - 1 then 0 else i.val + 1 := by
    simp only [ec, finCongr_symm, finCongr_apply, Fin.val_cast, val_cycNext]
    split_ifs with hl
    · rw [hl]; exact Nat.mod_self _
    · exact Nat.mod_eq_of_lt (by omega)
  have hprev_eq (k : ℕ) (hk : k < n + 1)
      (hfk : (foldIdx n (by omega) (ec.symm (cycPrev (2 * n - 1) (ec i)))).val = k) :
      v (cycPrev (2 * n - 1) (ec i)) = u ⟨k, hk⟩ := congrArg u (Fin.ext hfk)
  have hnext_eq (k : ℕ) (hk : k < n + 1)
      (hfk : (foldIdx n (by omega) (ec.symm (cycNext (2 * n - 1) (ec i)))).val = k) :
      v (cycNext (2 * n - 1) (ec i)) = u ⟨k, hk⟩ := congrArg u (Fin.ext hfk)
  rw [hvi]
  by_cases hi0 : i.val = 0
  · have hf0 : (foldIdx n (by omega) i).val = 0 := by rw [val_foldIdx]; split_ifs <;> omega
    rw [dite_eq_left hf0, show foldIdx n (by omega) i = ⟨0, Nat.succ_pos n⟩ from Fin.ext hf0,
      hprev_eq 1 (by omega) (by rw [val_foldIdx, hp_val]; split_ifs <;> omega),
      hnext_eq 1 (by omega) (by rw [val_foldIdx, hn_val]; split_ifs <;> omega)]; ring
  · by_cases hin : i.val = n
    · have hfn : (foldIdx n (by omega) i).val = n := by rw [val_foldIdx]; split_ifs <;> omega
      rw [dite_eq_right (by omega), dite_eq_right (by omega),
        show foldIdx n (by omega) i = ⟨n, Nat.lt_succ_self n⟩ from Fin.ext hfn,
        hprev_eq (n - 1) (by omega) (by rw [val_foldIdx, hp_val]; split_ifs <;> omega),
        hnext_eq (n - 1) (by omega) (by rw [val_foldIdx, hn_val]; split_ifs <;> omega)]; ring
    · by_cases hlt : i.val < n
      · have hfv : (foldIdx n (by omega) i).val = i.val := by rw [val_foldIdx]; split_ifs <;> omega
        rw [dite_eq_right (by omega), dite_eq_left (by omega : 0 < (foldIdx n (by omega) i).val ∧
            (foldIdx n (by omega) i).val < n),
          hprev_eq ((foldIdx n (by omega) i).val - 1) (by omega)
            (by rw [val_foldIdx, hp_val]; split_ifs <;> omega),
          hnext_eq ((foldIdx n (by omega) i).val + 1) (by omega)
            (by rw [val_foldIdx, hn_val]; split_ifs <;> omega)]
      · have hfv : (foldIdx n (by omega) i).val = 2 * n - i.val := by
          rw [val_foldIdx]; split_ifs <;> omega
        rw [dite_eq_right (by omega), dite_eq_left (by omega : 0 < (foldIdx n (by omega) i).val ∧
            (foldIdx n (by omega) i).val < n),
          hprev_eq ((foldIdx n (by omega) i).val + 1) (by omega)
            (by rw [val_foldIdx, hp_val]; split_ifs <;> omega),
          hnext_eq ((foldIdx n (by omega) i).val - 1) (by omega)
            (by rw [val_foldIdx, hn_val]; split_ifs <;> omega)]; ring

private lemma two_mul_sum_sq_sub_eq_quad_affineCartanCt {n : ℕ} (hn : 2 ≤ n)
    (σ : Fin (n + 1) → ℝ) : 2 * ∑ i : Fin n, (σ i.castSucc - σ i.succ) ^ 2 =
      ∑ i : Fin (n + 1), (ctWeight n i : ℝ) * σ i *
        ∑ j : Fin (n + 1), (affineCartanCt n i j : ℝ) * σ j := by
  let ec : Fin (2 * n) ≃ Fin (2 * n - 1 + 1) := finCongr (by omega)
  let σA : Fin (2 * n - 1 + 1) → ℝ := fun x ↦ foldCtToA n (by omega) σ (ec.symm x)
  have hquadA := sum_sq_sub_cycNext_eq_quad_affineCartanA (by omega : 2 ≤ 2 * n - 1) σA
  have hrhs : ∑ i : Fin (2 * n - 1 + 1), σA i *
      ∑ j : Fin (2 * n - 1 + 1), (affineCartanA (2 * n - 1) i j : ℝ) * σA j =
      ∑ t : Fin (n + 1), (ctWeight n t : ℝ) * σ t *
        ∑ s : Fin (n + 1), (affineCartanCt n t s : ℝ) * σ s := by
    rw [← Equiv.sum_comp ec]
    have hfold (k : Fin (2 * n)) : σA (ec k) *
          ∑ j : Fin (2 * n - 1 + 1), (affineCartanA (2 * n - 1) (ec k) j : ℝ) * σA j =
        foldCtToA n (by omega)
          (fun t ↦ σ t * ∑ s : Fin (n + 1), (affineCartanCt n t s : ℝ) * σ s) k := by
      rw [foldCtToA_apply, show σA (ec k) = σ (foldIdx n (by omega) k) by simp [σA],
        ← Equiv.sum_comp ec]
      congr 1; simpa [σA, ec, finCongr_apply] using affineCartanA_mulVec_foldCtToA n hn σ k
    simp_rw [hfold]; rw [sum_foldCtToA n (by omega)]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlhs : ∑ i : Fin (2 * n - 1 + 1), (σA i - σA (cycNext (2 * n - 1) i)) ^ 2 =
      2 * ∑ a : Fin n, (σ a.castSucc - σ a.succ) ^ 2 := by
    rw [← Equiv.sum_comp ec]
    let splitEquiv : Fin (n + n) ≃ Fin (2 * n) := finCongr (Nat.two_mul n).symm
    rw [← Equiv.sum_comp splitEquiv, Fin.sum_univ_add]
    have hfirst : ∑ a : Fin n,
        (σA (ec (splitEquiv (Fin.castAdd n a))) -
          σA (cycNext (2 * n - 1) (ec (splitEquiv (Fin.castAdd n a))))) ^ 2 =
        ∑ a : Fin n, (σ a.castSucc - σ a.succ) ^ 2 := Finset.sum_congr rfl fun a _ ↦ by
      have ha := a.isLt
      have h1 : σA (ec (splitEquiv (Fin.castAdd n a))) = σ a.castSucc := by
        dsimp only [σA]; rw [Equiv.symm_apply_apply, foldCtToA_apply]
        congr 1; ext; rw [val_foldIdx]; simp [splitEquiv]
      have h2 : σA (cycNext (2 * n - 1) (ec (splitEquiv (Fin.castAdd n a)))) = σ a.succ := by
        dsimp only [σA]; rw [foldCtToA_apply]; congr 1; ext; rw [val_foldIdx]
        have hv : (ec.symm (cycNext (2 * n - 1) (ec (splitEquiv (Fin.castAdd n a))))).val =
            a.val + 1 := by
          simp only [ec, splitEquiv, finCongr_symm, finCongr_apply, Fin.val_cast, val_cycNext,
            Fin.val_castAdd]; exact Nat.mod_eq_of_lt (by omega)
        rw [hv, ite_eq_left (by omega)]; simp
      rw [h1, h2]
    have hsecond : ∑ b : Fin n,
        (σA (ec (splitEquiv (Fin.natAdd n b))) -
          σA (cycNext (2 * n - 1) (ec (splitEquiv (Fin.natAdd n b))))) ^ 2 =
        ∑ a : Fin n, (σ a.castSucc - σ a.succ) ^ 2 := by
      rw [← Equiv.sum_comp Fin.revPerm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      have ha := a.isLt
      have h1 : σA (ec (splitEquiv (Fin.natAdd n (Fin.revPerm a)))) = σ a.succ := by
        dsimp only [σA]; rw [Equiv.symm_apply_apply, foldCtToA_apply]
        refine congrArg σ (Fin.ext ?_)
        rw [val_foldIdx, Fin.val_succ]
        simp only [splitEquiv, finCongr_apply, Fin.val_cast, Fin.val_natAdd, Fin.revPerm_apply,
          Fin.val_rev]; split_ifs <;> omega
      have h2 : σA (cycNext (2 * n - 1)
          (ec (splitEquiv (Fin.natAdd n (Fin.revPerm a))))) = σ a.castSucc := by
        dsimp only [σA]; rw [foldCtToA_apply]; refine congrArg σ (Fin.ext ?_)
        rw [val_foldIdx, Fin.val_castSucc]
        have hv : (ec.symm (cycNext (2 * n - 1)
            (ec (splitEquiv (Fin.natAdd n (Fin.revPerm a)))))).val =
            if a.val = 0 then 0 else 2 * n - a.val := by
          simp only [ec, splitEquiv, finCongr_symm, finCongr_apply, Fin.val_cast, val_cycNext,
            Fin.val_natAdd, Fin.revPerm_apply, Fin.val_rev]
          split_ifs with ha0
          · rw [show n + (n - (a.val + 1)) + 1 = 2 * n - 1 + 1 by omega]; exact Nat.mod_self _
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [hv]; split_ifs <;> omega
      rw [h1, h2]; ring
    rw [hfirst, hsecond, two_mul]
  linarith

/-- Equivalence between `SatisfiesPohozaevCt n μ σ` and the $\mathbf{C}_n^{(1),t}$ Cartan
quadratic form identity. -/
theorem satisfiesPohozaevCt_iff_cartan {n : ℕ} (hn : 2 ≤ n) (μ σ : Fin (n + 1) → ℝ) :
    SatisfiesPohozaevCt n μ σ ↔
      ∑ i : Fin (n + 1), (ctWeight n i : ℝ) * σ i *
          (∑ j : Fin (n + 1), (affineCartanCt n i j : ℝ) * σ j - 2 * μ i) =
        2 * ∑ i : Fin (n + 1), (ctWeight n i : ℝ) * μ i * σ i := by
  rw [satisfiesPohozaevCt_iff]
  have hquad := two_mul_sum_sq_sub_eq_quad_affineCartanCt hn σ
  have hlin : ∑ i : Fin (n + 1), (ctWeight n i : ℝ) * σ i *
          (∑ j : Fin (n + 1), (affineCartanCt n i j : ℝ) * σ j - 2 * μ i) =
        (∑ i, (ctWeight n i : ℝ) * σ i * ∑ j, (affineCartanCt n i j : ℝ) * σ j) -
          2 * ∑ i, (ctWeight n i : ℝ) * μ i * σ i := by
    simp_rw [show ∀ i, (ctWeight n i : ℝ) * σ i *
          (∑ j : Fin (n + 1), (affineCartanCt n i j : ℝ) * σ j - 2 * μ i) =
        (ctWeight n i : ℝ) * σ i * (∑ j, (affineCartanCt n i j : ℝ) * σ j) -
          2 * ((ctWeight n i : ℝ) * μ i * σ i) from fun _ ↦ by ring,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hlin, ← hquad]; constructor <;> intro h <;> linarith

/-- Under the folding embedding $\mathbf{C}_n^{(1),t} \hookrightarrow \mathbf{A}_{2n-1}^{(1)}$,
`SatisfiesPohozaevA` on the folded vectors is equivalent to `SatisfiesPohozaevCt`. -/
theorem satisfiesPohozaevA_foldCtToA_iff (n : ℕ) (hn : 2 ≤ n) (μ σ : Fin (n + 1) → ℝ) :
    SatisfiesPohozaevA (2 * n - 1)
        (fun i ↦ foldCtToA n (by omega) μ (Fin.cast (by omega) i))
        (fun i ↦ foldCtToA n (by omega) σ (Fin.cast (by omega) i)) ↔
      SatisfiesPohozaevCt n μ σ := by
  let ec : Fin (2 * n) ≃ Fin (2 * n - 1 + 1) := finCongr (by omega)
  let μA : Fin (2 * n - 1 + 1) → ℝ := fun i ↦ foldCtToA n (by omega) μ (Fin.cast (by omega) i)
  let σA : Fin (2 * n - 1 + 1) → ℝ := fun i ↦ foldCtToA n (by omega) σ (Fin.cast (by omega) i)
  rw [satisfiesPohozaevA_iff_cartan (by omega : 2 ≤ 2 * n - 1) μA σA,
    satisfiesPohozaevCt_iff_cartan hn μ σ]
  have hrhs : ∑ i : Fin (2 * n - 1 + 1), μA i * σA i =
      ∑ j : Fin (n + 1), (ctWeight n j : ℝ) * μ j * σ j := by
    rw [← Equiv.sum_comp ec]
    have hfold : (fun k : Fin (2 * n) ↦ μA (ec k) * σA (ec k)) =
        foldCtToA n (by omega) (fun j ↦ μ j * σ j) := by
      funext k; simp [μA, σA, ec, foldCtToA_apply]
    simp_rw [congrFun hfold]; rw [sum_foldCtToA n (by omega)]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlhs : ∑ i : Fin (2 * n - 1 + 1), σA i *
        (∑ j : Fin (2 * n - 1 + 1), (affineCartanA (2 * n - 1) i j : ℝ) * σA j - 2 * μA i) =
      ∑ t : Fin (n + 1), (ctWeight n t : ℝ) * σ t *
        (∑ s : Fin (n + 1), (affineCartanCt n t s : ℝ) * σ s - 2 * μ t) := by
    rw [← Equiv.sum_comp ec]
    have hfold (k : Fin (2 * n)) : σA (ec k) *
          (∑ j : Fin (2 * n - 1 + 1), (affineCartanA (2 * n - 1) (ec k) j : ℝ) * σA j -
            2 * μA (ec k)) =
        foldCtToA n (by omega)
          (fun t ↦ σ t * (∑ s : Fin (n + 1), (affineCartanCt n t s : ℝ) * σ s - 2 * μ t)) k := by
      rw [foldCtToA_apply, show σA (ec k) = σ (foldIdx n (by omega) k) by simp [σA, ec],
        show μA (ec k) = μ (foldIdx n (by omega) k) by simp [μA, ec], ← Equiv.sum_comp ec]
      congr 2; simpa [σA, ec, finCongr_apply] using affineCartanA_mulVec_foldCtToA n hn σ k
    simp_rw [hfold]; rw [sum_foldCtToA n (by omega)]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlhs, hrhs]

/-! ### Section 5: Non-Vacuity Positive and Negative `[Nontrivial]` Witnesses -/

/-- Nonzero positive witness for `SatisfiesPohozaevA 2` on the nontrivial space `Fin 3 → ℝ`:
with `μ = ![1, 1, 1]`, `σ = ![2, 0, 0]` satisfies the $\mathbf{A}_2^{(1)}$ Pohozaev identity. -/
theorem exists_satisfiesPohozaevA_two :
    ∃ μ σ : Fin 3 → ℝ, σ ≠ 0 ∧ SatisfiesPohozaevA 2 μ σ := by
  refine ⟨![1, 1, 1], ![2, 0, 0], fun h ↦ by have := congrFun h 0; norm_num at this, ?_⟩
  rw [satisfiesPohozaevA_iff, Fin.sum_univ_three, Fin.sum_univ_three,
    show cycNext 2 0 = 1 by decide, show cycNext 2 1 = 2 by decide, show cycNext 2 2 = 0 by decide]
  norm_num

/-- Negative witness showing `SatisfiesPohozaevA 2` is non-tautological on `Fin 3 → ℝ`. -/
theorem exists_not_satisfiesPohozaevA_two :
    ∃ μ σ : Fin 3 → ℝ, ¬ SatisfiesPohozaevA 2 μ σ := by
  refine ⟨![1, 1, 1], ![1, 0, 0], ?_⟩
  rw [satisfiesPohozaevA_iff, Fin.sum_univ_three, Fin.sum_univ_three,
    show cycNext 2 0 = 1 by decide, show cycNext 2 1 = 2 by decide, show cycNext 2 2 = 0 by decide]
  norm_num

/-- Nonzero positive witness for `SatisfiesPohozaevCt 2` on the nontrivial space `Fin 3 → ℝ`:
with `μ = ![1, 1, 1]`, `σ = ![2, 0, 0]` satisfies the $\mathbf{C}_2^{(1),t}$ Pohozaev identity. -/
theorem exists_satisfiesPohozaevCt_two :
    ∃ μ σ : Fin 3 → ℝ, σ ≠ 0 ∧ SatisfiesPohozaevCt 2 μ σ := by
  refine ⟨![1, 1, 1], ![2, 0, 0], fun h ↦ by have := congrFun h 0; norm_num at this, ?_⟩
  rw [satisfiesPohozaevCt_iff, Fin.sum_univ_two, Fin.sum_univ_three,
    show ctWeight 2 0 = 1 by decide, show ctWeight 2 1 = 2 by decide,
    show ctWeight 2 2 = 1 by decide]; norm_num

/-- Negative witness showing `SatisfiesPohozaevCt 2` is non-tautological on `Fin 3 → ℝ`. -/
theorem exists_not_satisfiesPohozaevCt_two :
    ∃ μ σ : Fin 3 → ℝ, ¬ SatisfiesPohozaevCt 2 μ σ := by
  refine ⟨![1, 1, 1], ![1, 0, 0], ?_⟩
  rw [satisfiesPohozaevCt_iff, Fin.sum_univ_two, Fin.sum_univ_three,
    show ctWeight 2 0 = 1 by decide, show ctWeight 2 1 = 2 by decide,
    show ctWeight 2 2 = 1 by decide]; norm_num

end AffineWeyl
