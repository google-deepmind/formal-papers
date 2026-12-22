module

public import PaperLib.LinearAlgebra.NonnegativeTensor.Primitivity
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

/-!
# Reachability Sets and $j$-Primitivity for Nonnegative Hypermatrices

Foundational Layer 3 theory of $j$-primitivity and reachability sets $S_k(\mathcal{A}, j)$ for
nonnegative order-$m$ hypermatrices (`m ≥ 2`), extending
`PaperLib.LinearAlgebra.NonnegativeTensor.Primitivity`:

1. **Iterated contraction and `changMap` bridges**:
   `Hypermatrix.contract_iterate_nonneg`, `Hypermatrix.contract_shaoPow`,
   `Hypermatrix.changMap_iterate_pos_iff_contract_iterate_pos`,
   `Hypermatrix.primitiveDegree_eq_zero_of_isNonneg_of_not_isPrimitive`.
2. **$j$-primitivity and $j$-primitive degree**:
   `Hypermatrix.IsIndexPrimitive`, `Hypermatrix.indexPrimitiveDegree`, and its positivity,
   minimality, and characterization API.
3. **Reachability sets and majorization sufficiency**:
   `Hypermatrix.supportStep`, `Hypermatrix.reachSet`, exact identification with positive coordinates
   of $M(\mathcal{A}^k)_{\cdot, j}$ and $((\mathcal{A} \cdot)^k e_j)$, stabilization lemmas,
   $\gamma(\mathcal{A}) = \max_{j \in V} \gamma_j(\mathcal{A})$, and primitivity transfer from
   `A.majorizationMatrix`.

## Main declarations

* `Hypermatrix.contract_iterate_nonneg`, `Hypermatrix.contract_shaoPow`,
  `Hypermatrix.changMap_iterate_pos_iff_contract_iterate_pos`,
  `Hypermatrix.primitiveDegree_eq_zero_of_isNonneg_of_not_isPrimitive`
* `Hypermatrix.IsIndexPrimitive`, `Hypermatrix.indexPrimitiveDegree`,
  `Hypermatrix.indexPrimitiveDegree_of_not_isIndexPrimitive`,
  `Hypermatrix.indexPrimitiveDegree_pos_of_isIndexPrimitive`,
  `Hypermatrix.majorizationMatrix_shaoPow_indexPrimitiveDegree_pos`,
  `Hypermatrix.indexPrimitiveDegree_le_of_forall_pos`
* `Hypermatrix.supportStep`, `Hypermatrix.reachSet`,
  `Hypermatrix.mem_reachSet_one_iff`,
  `Hypermatrix.mem_reachSet_iff_majorizationMatrix_shaoPow_pos`,
  `Hypermatrix.mem_reachSet_iff_contract_iterate_pos`,
  `Hypermatrix.reachSet_eq_reachSet_of_eq`, `Hypermatrix.reachSet_eq_univ_of_le`,
  `Hypermatrix.isIndexPrimitive_iff_exists_reachSet_eq_univ`,
  `Hypermatrix.reachSet_indexPrimitiveDegree`,
  `Hypermatrix.indexPrimitiveDegree_le_of_reachSet_eq_univ`,
  `Hypermatrix.forall_changMap_iterate_pos_of_primitiveDegree_le`,
  `Hypermatrix.lt_primitiveDegree_of_exists_nonpos`,
  `Hypermatrix.isIndexPrimitive_iff_exists_contract_iterate_pos`,
  `Hypermatrix.isPrimitive_iff_forall_isIndexPrimitive`,
  `Hypermatrix.primitiveDegree_eq_sup_indexPrimitiveDegree`,
  `Hypermatrix.isPrimitive_iff_forall_contract_iterate_pos`,
  `Hypermatrix.isPrimitive_of_isPrimitive_majorizationMatrix`

## References

* Zilong He, Pingzhi Yuan, Lihua You, *On the exponent set of nonnegative primitive tensors*,
  arXiv:1404.1567 (2014) (source licensed under CC BY 3.0).
-/

@[expose] public section

namespace Hypermatrix

/-! ### Section 1: Contraction and `changMap` iteration bridges -/

section ContractionBridges

variable {m : ℕ} {V R : Type*} [Fintype V]

/-- Iterating `contract A` preserves entrywise nonnegativity when `A` is entrywise nonnegative. -/
theorem contract_iterate_nonneg [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {A : Hypermatrix m V R} (hA : A.IsNonneg) {x : V → R} (hx : ∀ i, 0 ≤ x i) (k : ℕ) (i : V) :
    0 ≤ (contract A)^[k] x i := by
  induction k generalizing x with
  | zero => exact hx i
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (contract_nonneg hA hx)

/-- Contracting `shaoPow A k` with `x` equals the `k`-fold iterate `(contract A)^[k] x` whenever
`1 ≤ m`. -/
theorem contract_shaoPow [CommSemiring R] (hm : 1 ≤ m) (A : Hypermatrix m V R) (k : ℕ)
    (x : V → R) :
    contract (shaoPow A k) x = (contract A)^[k] x := by
  classical
  induction k with
  | zero =>
    change contract (r := 2) (shaoPow A 0) x = (contract A)^[0] x
    rw [shaoPow_zero, Function.iterate_zero_apply]
    funext i
    rw [contract_unitTensor_apply (by decide)]
    simp
  | succ k ih =>
    rw [contract_shaoPow_succ hm A k x, ih, Function.iterate_succ_apply']

/-- For `2 ≤ m`, nonnegative `A`, and nonnegative `x`, `(changMap A)^[k] x` and
`(contract A)^[k] x` have the exact same positive entries at every step `k`. -/
theorem changMap_iterate_pos_iff_contract_iterate_pos (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsNonneg) {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) (k : ℕ) (i : V) :
    0 < (changMap A)^[k] x i ↔ 0 < (contract A)^[k] x i := by
  rw [changMap_iterate_pos_iff_contract_shaoPow_pos hm hA hx, contract_shaoPow (by omega)]

/-- For a nonnegative hypermatrix `A` that is not primitive, `A.primitiveDegree = 0`. -/
theorem primitiveDegree_eq_zero_of_isNonneg_of_not_isPrimitive {A : Hypermatrix m V ℝ}
    (hA : A.IsNonneg) (hnp : ¬ A.IsPrimitive) : A.primitiveDegree = 0 := by
  rw [primitiveDegree_def]
  have hEmpty :
      { r : ℕ | 0 < r ∧ ∀ x : V → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → ∀ i, 0 < (changMap A)^[r] x i } =
        ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hr
    exact hnp ⟨hA, r, hr.1, hr.2⟩
  rw [hEmpty, Nat.sInf_empty]

end ContractionBridges

/-! ### Section 2: $j$-primitivity and $j$-primitive degree -/

section IndexPrimitivity

variable {m : ℕ} {V : Type*} [Fintype V]

/-- A nonnegative order-`m` hypermatrix `A` is `j`-primitive if there exists `k > 0` such that
`(shaoPow A k).majorizationMatrix u j > 0` for all `u : V`. -/
def IsIndexPrimitive (A : Hypermatrix m V ℝ) (j : V) : Prop :=
  A.IsNonneg ∧ ∃ k : ℕ, 0 < k ∧ ∀ u : V, 0 < (shaoPow A k).majorizationMatrix u j

theorem isIndexPrimitive_def (A : Hypermatrix m V ℝ) (j : V) :
    A.IsIndexPrimitive j ↔
      A.IsNonneg ∧ ∃ k : ℕ, 0 < k ∧ ∀ u : V, 0 < (shaoPow A k).majorizationMatrix u j :=
  Iff.rfl

@[simp, grind =]
theorem isIndexPrimitive_iff (A : Hypermatrix m V ℝ) (j : V) :
    A.IsIndexPrimitive j ↔
      A.IsNonneg ∧ ∃ k : ℕ, 0 < k ∧ ∀ u : V, 0 < (shaoPow A k).majorizationMatrix u j :=
  Iff.rfl

/-- The `j`-primitive degree `γ_j(A)` (`0` when `A` is not `j`-primitive). -/
noncomputable def indexPrimitiveDegree (A : Hypermatrix m V ℝ) (j : V) : ℕ :=
  sInf { k : ℕ | A.IsNonneg ∧ 0 < k ∧ ∀ u : V, 0 < (shaoPow A k).majorizationMatrix u j }

theorem indexPrimitiveDegree_def (A : Hypermatrix m V ℝ) (j : V) :
    A.indexPrimitiveDegree j =
      sInf { k : ℕ | A.IsNonneg ∧ 0 < k ∧ ∀ u : V, 0 < (shaoPow A k).majorizationMatrix u j } :=
  rfl

/-- If `A` is not `j`-primitive, its totalized `j`-primitive degree equals `0`. -/
theorem indexPrimitiveDegree_of_not_isIndexPrimitive {A : Hypermatrix m V ℝ} {j : V}
    (h : ¬ A.IsIndexPrimitive j) : A.indexPrimitiveDegree j = 0 := by
  rw [indexPrimitiveDegree_def]
  have hEmpty :
      { k : ℕ | A.IsNonneg ∧ 0 < k ∧ ∀ u : V, 0 < (shaoPow A k).majorizationMatrix u j } = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hA, hk, hpos⟩
    exact h ⟨hA, k, hk, hpos⟩
  rw [hEmpty, Nat.sInf_empty]

private lemma indexPrimitiveDegree_mem_of_isIndexPrimitive {A : Hypermatrix m V ℝ} {j : V}
    (hj : A.IsIndexPrimitive j) :
    A.indexPrimitiveDegree j ∈
      { k : ℕ | A.IsNonneg ∧ 0 < k ∧ ∀ u : V, 0 < (shaoPow A k).majorizationMatrix u j } := by
  obtain ⟨hA, k, hk, hpos⟩ := hj
  exact Nat.sInf_mem ⟨k, hA, hk, hpos⟩

/-- For a `j`-primitive hypermatrix `A`, `A.indexPrimitiveDegree j` is strictly positive. -/
theorem indexPrimitiveDegree_pos_of_isIndexPrimitive {A : Hypermatrix m V ℝ} {j : V}
    (hj : A.IsIndexPrimitive j) : 0 < A.indexPrimitiveDegree j :=
  (indexPrimitiveDegree_mem_of_isIndexPrimitive hj).2.1

/-- For a `j`-primitive hypermatrix `A`, column `j` of
`(shaoPow A (A.indexPrimitiveDegree j)).majorizationMatrix` is entrywise strictly positive. -/
theorem majorizationMatrix_shaoPow_indexPrimitiveDegree_pos {A : Hypermatrix m V ℝ} {j : V}
    (hj : A.IsIndexPrimitive j) (u : V) :
    0 < (shaoPow A (A.indexPrimitiveDegree j)).majorizationMatrix u j :=
  (indexPrimitiveDegree_mem_of_isIndexPrimitive hj).2.2 u

/-- Any positive `k` making column `j` of `(shaoPow A k).majorizationMatrix` entrywise strictly
positive bounds `A.indexPrimitiveDegree j` from above. -/
theorem indexPrimitiveDegree_le_of_forall_pos {A : Hypermatrix m V ℝ} {j : V}
    (hj : A.IsIndexPrimitive j) {k : ℕ} (hk : 0 < k)
    (hpos : ∀ u : V, 0 < (shaoPow A k).majorizationMatrix u j) :
    A.indexPrimitiveDegree j ≤ k :=
  Nat.sInf_le ⟨hj.1, hk, hpos⟩

end IndexPrimitivity

/-! ### Section 3: Reachability sets $S_k(\mathcal{A}, j)$ and characterizations -/

section ReachabilitySets

private lemma cons_const_cast_eq {m : ℕ} {V : Type*} (hm : 1 ≤ m) (u j : V) :
    (Fin.cons u (fun _ : Fin (m - 1) ↦ j) ∘ Fin.cast (by omega : m = m - 1 + 1)) =
      majorizationIdx m u j := by
  ext q
  by_cases hq : q.val = 0
  · have hq0 : q = ⟨0, hm⟩ := Fin.ext hq
    subst hq0
    simp [majorizationIdx_apply]
  · have hq_pos : 0 < q.val := Nat.pos_of_ne_zero hq
    let p : Fin (m - 1) := ⟨q.val - 1, by omega⟩
    have hcast : Fin.cast (by omega : m = m - 1 + 1) q = p.succ := by
      ext
      simp [p]
      omega
    simp [hq, hcast, majorizationIdx_apply]

variable {m : ℕ} {V : Type*} [Fintype V]

/-- One-step hypergraph reachability operator `F_A(S)` mapping `S : Finset V` to the set of
indices `u` for which `A idx > 0` for some `idx` with `idx 0 = u` and all remaining coordinates
in `S`. -/
noncomputable def supportStep (A : Hypermatrix m V ℝ) (S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun u ↦
    ∃ idx : Fin m → V, (∀ h : 0 < m, idx ⟨0, h⟩ = u) ∧ (∀ p : Fin m, p.val ≠ 0 → idx p ∈ S) ∧
      0 < A idx

theorem supportStep_def (A : Hypermatrix m V ℝ) (S : Finset V) :
    supportStep A S = by
      classical
      exact Finset.univ.filter fun u ↦
        ∃ idx : Fin m → V, (∀ h : 0 < m, idx ⟨0, h⟩ = u) ∧ (∀ p : Fin m, p.val ≠ 0 → idx p ∈ S) ∧
          0 < A idx :=
  rfl

@[simp, grind =]
theorem mem_supportStep_iff (A : Hypermatrix m V ℝ) (S : Finset V) (u : V) :
    u ∈ supportStep A S ↔
      ∃ idx : Fin m → V, (∀ h : 0 < m, idx ⟨0, h⟩ = u) ∧ (∀ p : Fin m, p.val ≠ 0 → idx p ∈ S) ∧
        0 < A idx := by
  classical simp only [supportStep, Finset.mem_filter, Finset.mem_univ, true_and]

/-- For `1 ≤ m`, `u ∈ supportStep A S` iff there is `t : Fin (m - 1) → V` in `S` with
`0 < A (Fin.cons u t ∘ Fin.cast _)`. -/
theorem mem_supportStep_iff_cons (hm : 1 ≤ m) (A : Hypermatrix m V ℝ) (S : Finset V) (u : V) :
    u ∈ supportStep A S ↔
      ∃ t : Fin (m - 1) → V, (∀ p, t p ∈ S) ∧ 0 < A (Fin.cons u t ∘ Fin.cast (by omega)) := by
  rw [mem_supportStep_iff]
  constructor
  · rintro ⟨idx, h0, hrest, hpos⟩
    refine ⟨fun p ↦ idx (Fin.cast (by omega) p.succ), fun p ↦ hrest _ ?_, ?_⟩
    · simp [Fin.val_cast]
    · have heq : Fin.cons u (fun p : Fin (m - 1) ↦ idx (Fin.cast (by omega) p.succ)) ∘
          Fin.cast (by omega) = idx := by
        ext q
        by_cases hq : q.val = 0
        · have hq0 : q = ⟨0, hm⟩ := Fin.ext hq
          subst hq0
          have hcz : Fin.cast (by omega : m = m - 1 + 1) ⟨0, hm⟩ = 0 := by ext; rfl
          simp only [Function.comp_apply, hcz, Fin.cons_zero]
          exact (h0 hm).symm
        · have hq_pos : 0 < q.val := Nat.pos_of_ne_zero hq
          let p : Fin (m - 1) := ⟨q.val - 1, by omega⟩
          have hcast : Fin.cast (by omega : m = m - 1 + 1) q = p.succ := by
            ext; simp [p]; omega
          have hcast' : Fin.cast (by omega : m - 1 + 1 = m) p.succ = q := by
            ext; simp [p]; omega
          simp only [Function.comp_apply, hcast, Fin.cons_succ]
          exact congrArg idx hcast'
      rw [heq]
      exact hpos
  · rintro ⟨t, ht, hpos⟩
    refine ⟨Fin.cons u t ∘ Fin.cast (by omega), fun _ ↦ rfl, fun p hp ↦ ?_, hpos⟩
    have hp_pos : 0 < p.val := Nat.pos_of_ne_zero hp
    let q : Fin (m - 1) := ⟨p.val - 1, by omega⟩
    have hq : Fin.cast (by omega : m = m - 1 + 1) p = q.succ := by
      ext; simp [q]; omega
    simp only [Function.comp_apply, hq, Fin.cons_succ]
    exact ht q

/-- Monotonicity of `supportStep A`: if `S ⊆ T`, then `supportStep A S ⊆ supportStep A T`. -/
theorem supportStep_mono {A : Hypermatrix m V ℝ} {S T : Finset V} (hST : S ⊆ T) :
    supportStep A S ⊆ supportStep A T := by
  intro u hu
  rw [mem_supportStep_iff] at hu ⊢
  obtain ⟨idx, h0, hrest, hpos⟩ := hu
  exact ⟨idx, h0, fun p hp ↦ hST (hrest p hp), hpos⟩

/-- The `k`-th reachability set `S_k(A, j) = (supportStep A)^[k] {j}` (`S_0(A, j) = {j}`). -/
noncomputable def reachSet (A : Hypermatrix m V ℝ) (k : ℕ) (j : V) : Finset V :=
  (supportStep A)^[k] {j}

theorem reachSet_def (A : Hypermatrix m V ℝ) (k : ℕ) (j : V) :
    reachSet A k j = (supportStep A)^[k] {j} :=
  rfl

@[simp, grind =]
theorem reachSet_zero (A : Hypermatrix m V ℝ) (j : V) : reachSet A 0 j = {j} := rfl

@[simp, grind =]
theorem reachSet_succ (A : Hypermatrix m V ℝ) (k : ℕ) (j : V) :
    reachSet A (k + 1) j = supportStep A (reachSet A k j) :=
  Function.iterate_succ_apply' (supportStep A) k {j}

/-- For `1 ≤ m`, `u ∈ reachSet A 1 j` if and only if `0 < A.majorizationMatrix u j`. -/
theorem mem_reachSet_one_iff (hm : 1 ≤ m) (A : Hypermatrix m V ℝ) (u j : V) :
    u ∈ reachSet A 1 j ↔ 0 < A.majorizationMatrix u j := by
  rw [reachSet_succ, reachSet_zero, mem_supportStep_iff_cons hm]
  constructor
  · rintro ⟨t, ht, hpos⟩
    have htj : t = fun _ ↦ j := funext fun p ↦ Finset.mem_singleton.mp (ht p)
    subst htj
    rw [majorizationMatrix_apply, ← cons_const_cast_eq hm u j]
    exact hpos
  · intro hpos
    refine ⟨fun _ ↦ j, fun _ ↦ Finset.mem_singleton_self j, ?_⟩
    rw [majorizationMatrix_apply, ← cons_const_cast_eq hm u j] at hpos
    exact hpos

/-- For `1 ≤ m`, nonnegative `A`, and `1 ≤ k`, `u ∈ reachSet A k j` iff
`0 < (shaoPow A k).majorizationMatrix u j`. -/
theorem mem_reachSet_iff_majorizationMatrix_shaoPow_pos (hm : 1 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsNonneg) {k : ℕ} (hk : 1 ≤ k) (u j : V) :
    u ∈ reachSet A k j ↔ 0 < (shaoPow A k).majorizationMatrix u j := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction k' generalizing u with
  | zero =>
    rw [Nat.zero_add, majorizationMatrix_shaoPow_one hm]
    exact mem_reachSet_one_iff hm A u j
  | succ k' ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [reachSet_succ, mem_supportStep_iff_cons (Nat.succ_pos d),
      majorizationMatrix_shaoPow_succ (Nat.succ_pos d), contract_apply_succ]
    have hnn : ∀ t ∈ (Finset.univ : Finset (Fin d → V)),
        0 ≤ A (Fin.cons u t) * ∏ p : Fin d, (shaoPow A (k' + 1)).majorizationMatrix (t p) j :=
      fun t _ ↦ mul_nonneg (hA _)
        (Finset.prod_nonneg fun p _ ↦ majorizationMatrix_nonneg_of_isNonneg
          (hA.shaoPow (k' + 1)) (t p) j)
    rw [Finset.sum_pos_iff_of_nonneg hnn]
    constructor
    · rintro ⟨t, ht, hpos⟩
      refine ⟨t, Finset.mem_univ t, mul_pos hpos (Finset.prod_pos fun p _ ↦ ?_)⟩
      exact (ih (t p) (by omega)).mp (ht p)
    · rintro ⟨t, _, hprod⟩
      have hA_pos : 0 < A (Fin.cons u t) :=
        pos_of_mul_pos_left hprod (Finset.prod_nonneg fun p _ ↦
          majorizationMatrix_nonneg_of_isNonneg (hA.shaoPow (k' + 1)) (t p) j)
      have hp_pos : 0 < ∏ p : Fin d, (shaoPow A (k' + 1)).majorizationMatrix (t p) j :=
        pos_of_mul_pos_right hprod (hA _)
      refine ⟨t, fun p ↦ (ih (t p) (by omega)).mpr ?_, hA_pos⟩
      exact lt_of_le_of_ne
        (majorizationMatrix_nonneg_of_isNonneg (hA.shaoPow (k' + 1)) (t p) j) fun heq ↦ by
          let p' : Fin d := p
          have heq' : (shaoPow A (k' + 1)).majorizationMatrix (t p') j = 0 := heq.symm
          rw [Finset.prod_eq_zero (Finset.mem_univ p') heq'] at hp_pos
          exact lt_irrefl 0 hp_pos

/-- For `1 ≤ m` and nonnegative `A`, `u ∈ reachSet A k j` iff
`0 < (contract A)^[k] (Pi.single j 1) u` for every `k : ℕ`. -/
theorem mem_reachSet_iff_contract_iterate_pos [DecidableEq V] (hm : 1 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsNonneg) (k : ℕ) (u j : V) :
    u ∈ reachSet A k j ↔ 0 < (contract A)^[k] (Pi.single j 1) u := by
  cases k with
  | zero =>
    rw [reachSet_zero, Function.iterate_zero_apply, Finset.mem_singleton]
    by_cases huj : u = j
    · subst huj; simp
    · simp [huj]
  | succ k =>
    rw [mem_reachSet_iff_majorizationMatrix_shaoPow_pos hm hA (Nat.succ_pos k),
      ← contract_shaoPow hm A (k + 1),
      contract_single_one (Nat.succ_pos _) (shaoPow A (k + 1)) j u]

/-- If `reachSet A k i = reachSet A l j`, then `reachSet A (k + r) i = reachSet A (l + r) j`
for every `r : ℕ`. -/
theorem reachSet_eq_reachSet_of_eq {A : Hypermatrix m V ℝ} {k l : ℕ} {i j : V}
    (heq : reachSet A k i = reachSet A l j) (r : ℕ) :
    reachSet A (k + r) i = reachSet A (l + r) j := by
  simp only [reachSet] at heq ⊢
  rw [add_comm k r, add_comm l r, Function.iterate_add_apply, Function.iterate_add_apply, heq]

/-- Once `reachSet A k j = Finset.univ` (`1 ≤ m`, `1 ≤ k`), `reachSet A l j = Finset.univ`
for all `l ≥ k`. -/
theorem reachSet_eq_univ_of_le (hm : 1 ≤ m) {A : Hypermatrix m V ℝ} {k : ℕ} (hk : 1 ≤ k)
    {j : V} (hfull : reachSet A k j = Finset.univ) :
    ∀ {l : ℕ}, k ≤ l → reachSet A l j = Finset.univ := by
  have hstep : ∀ n : ℕ, reachSet A n j = Finset.univ → 1 ≤ n →
      reachSet A (n + 1) j = Finset.univ := by
    intro n hn hn1
    rcases Nat.eq_or_lt_of_le hn1 with rfl | hgt
    · ext u
      simp only [Finset.mem_univ, iff_true]
      rw [reachSet_succ, mem_supportStep_iff_cons hm]
      have hu : u ∈ reachSet A 1 j := by rw [hn]; exact Finset.mem_univ u
      rw [mem_reachSet_one_iff hm, majorizationMatrix_apply, ← cons_const_cast_eq hm u j] at hu
      exact ⟨fun _ ↦ j, fun _ ↦ by rw [hn]; exact Finset.mem_univ j, hu⟩
    · have hsub : reachSet A (n - 1) j ⊆ reachSet A n j := by
        rw [hn]; exact Finset.subset_univ _
      have hn_eq : n = (n - 1) + 1 := by omega
      have hsub' : reachSet A n j ⊆ reachSet A (n + 1) j := by
        rw [hn_eq, reachSet_succ, reachSet_succ]
        exact supportStep_mono (by rw [← hn_eq]; exact hsub)
      rw [hn] at hsub'
      exact Finset.eq_univ_iff_forall.mpr fun u ↦ hsub' (Finset.mem_univ u)
  intro l hkl
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
  induction d with
  | zero => simpa using hfull
  | succ d ih =>
    rw [← add_assoc]
    exact hstep (k + d) (ih (by omega)) (by omega)

/-- For `1 ≤ m`, `A` is `j`-primitive if and only if `A` is nonnegative and
`reachSet A k j = Finset.univ` for some `k > 0`. -/
theorem isIndexPrimitive_iff_exists_reachSet_eq_univ (hm : 1 ≤ m) {A : Hypermatrix m V ℝ}
    (j : V) :
    A.IsIndexPrimitive j ↔ A.IsNonneg ∧ ∃ k : ℕ, 0 < k ∧ reachSet A k j = Finset.univ := by
  constructor
  · rintro ⟨hA, k, hk, hpos⟩
    refine ⟨hA, k, hk, Finset.eq_univ_iff_forall.mpr fun u ↦ ?_⟩
    exact (mem_reachSet_iff_majorizationMatrix_shaoPow_pos hm hA hk u j).mpr (hpos u)
  · rintro ⟨hA, k, hk, hfull⟩
    refine ⟨hA, k, hk, fun u ↦ ?_⟩
    exact (mem_reachSet_iff_majorizationMatrix_shaoPow_pos hm hA hk u j).mp
      (hfull ▸ Finset.mem_univ u)

/-- For `1 ≤ m` and a `j`-primitive hypermatrix `A`, `reachSet A (A.indexPrimitiveDegree j) j`
equals `Finset.univ`. -/
theorem reachSet_indexPrimitiveDegree (hm : 1 ≤ m) {A : Hypermatrix m V ℝ} {j : V}
    (hj : A.IsIndexPrimitive j) :
    reachSet A (A.indexPrimitiveDegree j) j = Finset.univ :=
  Finset.eq_univ_iff_forall.mpr fun u ↦
    (mem_reachSet_iff_majorizationMatrix_shaoPow_pos hm hj.1
      (indexPrimitiveDegree_pos_of_isIndexPrimitive hj) u j).mpr
      (majorizationMatrix_shaoPow_indexPrimitiveDegree_pos hj u)

/-- Any positive `k` with `reachSet A k j = Finset.univ` (`1 ≤ m`) bounds
`A.indexPrimitiveDegree j` from above when `A` is `j`-primitive. -/
theorem indexPrimitiveDegree_le_of_reachSet_eq_univ (hm : 1 ≤ m) {A : Hypermatrix m V ℝ} {j : V}
    (hj : A.IsIndexPrimitive j) {k : ℕ} (hk : 0 < k) (hfull : reachSet A k j = Finset.univ) :
    A.indexPrimitiveDegree j ≤ k :=
  indexPrimitiveDegree_le_of_forall_pos hj hk fun u ↦
    (mem_reachSet_iff_majorizationMatrix_shaoPow_pos hm hj.1 hk u j).mp
      (hfull ▸ Finset.mem_univ u)

/-- For primitive `A` (`2 ≤ m`) and any `k ≥ A.primitiveDegree`, `(changMap A)^[k] x` is entrywise
strictly positive for every nonzero nonnegative `x`. -/
theorem forall_changMap_iterate_pos_of_primitiveDegree_le (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsPrimitive) {k : ℕ} (hk : A.primitiveDegree ≤ k) {x : V → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hx0 : x ≠ 0) (i : V) :
    0 < (changMap A)^[k] x i := by
  have hm1 : 1 ≤ m := by omega
  have hγ_pos : 0 < A.primitiveDegree := hA.primitiveDegree_pos
  have hk_pos : 0 < k := lt_of_lt_of_le hγ_pos hk
  have hM : ∀ u j : V, 0 < (shaoPow A k).majorizationMatrix u j := fun u j ↦ by
    have hγ_full : reachSet A A.primitiveDegree j = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun v ↦
        (mem_reachSet_iff_majorizationMatrix_shaoPow_pos hm1 hA.1 hγ_pos v j).mpr
          (hA.majorizationMatrix_shaoPow_primitiveDegree_pos hm v j)
    have hk_full := reachSet_eq_univ_of_le hm1 hγ_pos hγ_full hk
    exact (mem_reachSet_iff_majorizationMatrix_shaoPow_pos hm1 hA.1 hk_pos u j).mp
      (hk_full ▸ Finset.mem_univ u)
  have hEP : (shaoPow A k).IsEssentiallyPositive :=
    (isEssentiallyPositive_iff_majorizationMatrix_pos
      (Nat.succ_le_succ (Nat.one_le_pow _ _ (by omega))) _).mpr ⟨hA.1.shaoPow k, hM⟩
  rw [changMap_iterate_pos_iff_contract_iterate_pos hm hA.1 hx k i, ← contract_shaoPow hm1]
  exact hEP.2 x hx hx0 i

/-- If `(changMap A)^[k] x` has a nonpositive entry for some nonzero nonnegative `x`, then
`k < A.primitiveDegree`. -/
theorem lt_primitiveDegree_of_exists_nonpos (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsPrimitive) {k : ℕ}
    (hnot : ∃ x : V → ℝ, (∀ i, 0 ≤ x i) ∧ x ≠ 0 ∧ ∃ i, (changMap A)^[k] x i ≤ 0) :
    k < A.primitiveDegree := by
  by_contra hle
  push Not at hle
  obtain ⟨x, hx, hx0, i, hi⟩ := hnot
  exact absurd (forall_changMap_iterate_pos_of_primitiveDegree_le hm hA hle hx hx0 i)
    (not_lt.mpr hi)

/-- For `1 ≤ m`, `A` is `j`-primitive if and only if `A` is nonnegative and there exists `k > 0`
such that `(contract A)^[k] (Pi.single j 1) u > 0` for all `u : V`. -/
theorem isIndexPrimitive_iff_exists_contract_iterate_pos [DecidableEq V] (hm : 1 ≤ m)
    {A : Hypermatrix m V ℝ} (j : V) :
    A.IsIndexPrimitive j ↔
      A.IsNonneg ∧ ∃ k : ℕ, 0 < k ∧ ∀ u : V, 0 < (contract A)^[k] (Pi.single j 1) u := by
  rw [isIndexPrimitive_iff_exists_reachSet_eq_univ hm]
  constructor <;> rintro ⟨hA, k, hk, h⟩ <;> refine ⟨hA, k, hk, ?_⟩
  · intro u
    exact (mem_reachSet_iff_contract_iterate_pos hm hA k u j).mp (h ▸ Finset.mem_univ u)
  · exact Finset.eq_univ_iff_forall.mpr fun u ↦
      (mem_reachSet_iff_contract_iterate_pos hm hA k u j).mpr (h u)

/-- An order-`m` (`2 ≤ m`) hypermatrix `A` is primitive if and only if `A` is `j`-primitive for
every `j : V`. -/
theorem isPrimitive_iff_forall_isIndexPrimitive (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} :
    A.IsPrimitive ↔ ∀ j : V, A.IsIndexPrimitive j := by
  constructor
  · intro hA j
    refine ⟨hA.1, A.primitiveDegree, hA.primitiveDegree_pos, fun u ↦ ?_⟩
    exact hA.majorizationMatrix_shaoPow_primitiveDegree_pos hm u j
  · intro hall
    by_cases hV : Nonempty V
    · obtain ⟨j₀⟩ := hV
      have hA : A.IsNonneg := (hall j₀).1
      let K : ℕ := Finset.univ.sup A.indexPrimitiveDegree
      have hK_pos : 0 < K := lt_of_lt_of_le
        (indexPrimitiveDegree_pos_of_isIndexPrimitive (hall j₀))
        (Finset.le_sup (Finset.mem_univ j₀))
      refine (isPrimitive_iff_exists_majorizationMatrix_shaoPow_pos hm A).mpr ⟨hA, K, hK_pos, ?_⟩
      intro u j
      have hj := hall j
      have hfull : reachSet A K j = Finset.univ :=
        reachSet_eq_univ_of_le (by omega) (indexPrimitiveDegree_pos_of_isIndexPrimitive hj)
          (reachSet_indexPrimitiveDegree (by omega) hj) (Finset.le_sup (Finset.mem_univ j))
      exact (mem_reachSet_iff_majorizationMatrix_shaoPow_pos (by omega) hA hK_pos u j).mp
        (hfull ▸ Finset.mem_univ u)
    · refine ⟨fun idx ↦ ?_, 1, Nat.one_pos, fun _ _ _ i ↦ False.elim (hV ⟨i⟩)⟩
      exact False.elim (hV ⟨idx ⟨0, by omega⟩⟩)

/-- For a primitive order-`m` (`2 ≤ m`) hypermatrix `A` on nonempty finite `V`, `A.primitiveDegree`
equals the supremum `Finset.univ.sup A.indexPrimitiveDegree` of its index-primitive degrees. -/
theorem primitiveDegree_eq_sup_indexPrimitiveDegree [Nonempty V] (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsPrimitive) :
    A.primitiveDegree = Finset.univ.sup A.indexPrimitiveDegree := by
  have hm1 : 1 ≤ m := by omega
  have hall := (isPrimitive_iff_forall_isIndexPrimitive hm).mp hA
  apply le_antisymm
  · obtain ⟨j₀⟩ := ‹Nonempty V›
    let K : ℕ := Finset.univ.sup A.indexPrimitiveDegree
    have hK_pos : 0 < K := lt_of_lt_of_le
      (indexPrimitiveDegree_pos_of_isIndexPrimitive (hall j₀))
      (Finset.le_sup (Finset.mem_univ j₀))
    refine primitiveDegree_le_of_majorizationMatrix_shaoPow_pos hm hA.1 hK_pos fun u j ↦ ?_
    have hj := hall j
    have hfull : reachSet A K j = Finset.univ :=
      reachSet_eq_univ_of_le hm1 (indexPrimitiveDegree_pos_of_isIndexPrimitive hj)
        (reachSet_indexPrimitiveDegree hm1 hj) (Finset.le_sup (Finset.mem_univ j))
    exact (mem_reachSet_iff_majorizationMatrix_shaoPow_pos hm1 hA.1 hK_pos u j).mp
      (hfull ▸ Finset.mem_univ u)
  · refine Finset.sup_le fun j _ ↦ ?_
    refine indexPrimitiveDegree_le_of_forall_pos (hall j) hA.primitiveDegree_pos
      fun u ↦ hA.majorizationMatrix_shaoPow_primitiveDegree_pos hm u j

/-- An order-`m` (`2 ≤ m`) hypermatrix `A` is primitive if and only if `A` is nonnegative and
there exists `k > 0` such that `(contract A)^[k] (Pi.single j 1) u > 0` for all `j, u : V`. -/
theorem isPrimitive_iff_forall_contract_iterate_pos [DecidableEq V] (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} :
    A.IsPrimitive ↔
      A.IsNonneg ∧ ∃ k : ℕ, 0 < k ∧ ∀ j u : V, 0 < (contract A)^[k] (Pi.single j 1) u := by
  constructor
  · intro hA
    refine ⟨hA.1, A.primitiveDegree, hA.primitiveDegree_pos, fun j u ↦ ?_⟩
    rw [← contract_shaoPow (by omega) A,
      contract_single_one (Nat.succ_pos _) (shaoPow A A.primitiveDegree) j u]
    exact hA.majorizationMatrix_shaoPow_primitiveDegree_pos hm u j
  · rintro ⟨hA, k, hk, hpos⟩
    refine (isPrimitive_iff_exists_majorizationMatrix_shaoPow_pos hm A).mpr ⟨hA, k, hk, ?_⟩
    intro u j
    rw [← contract_single_one (Nat.succ_pos _) (shaoPow A k) j u,
      contract_shaoPow (by omega)]
    exact hpos j u

/-- If an entrywise nonnegative order-`m` (`2 ≤ m`) hypermatrix `A` has a primitive majorization
matrix `A.majorizationMatrix`, then `A` is primitive. -/
theorem isPrimitive_of_isPrimitive_majorizationMatrix [DecidableEq V] (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsNonneg) (hM : Matrix.IsPrimitive A.majorizationMatrix) :
    A.IsPrimitive := by
  have hm1 : 1 ≤ m := by omega
  have hsub : ∀ k : ℕ, 1 ≤ k → ∀ j u : V,
      0 < (A.majorizationMatrix ^ k) u j → u ∈ reachSet A k j := by
    intro k hk
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    clear hk
    induction k' with
    | zero =>
      intro j u hu
      rw [pow_one] at hu
      exact (mem_reachSet_one_iff hm1 A u j).mpr hu
    | succ k' ih =>
      intro j u hu
      rw [pow_succ', Matrix.mul_apply] at hu
      have hnn : ∀ v : V, 0 ≤ A.majorizationMatrix u v * (A.majorizationMatrix ^ (k' + 1)) v j :=
        fun v ↦ mul_nonneg (majorizationMatrix_nonneg_of_isNonneg hA u v)
          (Matrix.pow_apply_nonneg hM.nonneg _ v j)
      obtain ⟨v, _, hv⟩ := (Finset.sum_pos_iff_of_nonneg fun v _ ↦ hnn v).mp hu
      have huv : 0 < A.majorizationMatrix u v :=
        pos_of_mul_pos_left hv (Matrix.pow_apply_nonneg hM.nonneg _ v j)
      have hvj : 0 < (A.majorizationMatrix ^ (k' + 1)) v j :=
        pos_of_mul_pos_right hv (majorizationMatrix_nonneg_of_isNonneg hA u v)
      have hv_mem := ih j v hvj
      rw [reachSet_succ, mem_supportStep_iff_cons hm1]
      refine ⟨fun _ ↦ v, fun _ ↦ hv_mem, ?_⟩
      rw [majorizationMatrix_apply, ← cons_const_cast_eq hm1 u v] at huv
      exact huv
  obtain ⟨k, hk, hpos⟩ := hM.exists_pos_pow
  refine (isPrimitive_iff_exists_majorizationMatrix_shaoPow_pos hm A).mpr ⟨hA, k, hk, ?_⟩
  intro u j
  exact (mem_reachSet_iff_majorizationMatrix_shaoPow_pos hm1 hA hk u j).mp
    (hsub k hk j u (hpos u j))

end ReachabilitySets

end Hypermatrix
