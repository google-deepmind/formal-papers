module

public import PaperLib.LinearAlgebra.NonnegativeTensor.DegreeBound
public import PaperLib.LinearAlgebra.NonnegativeTensor.ZEigenvalue

import Mathlib.Tactic.FinCases

/-!
# Order Lifting, Majorization Equivalence, and Irreducibility Bridges for Nonnegative Tensors

Order lifting, majorization-supported reachability, and irreducibility bridges extending
`PaperLib.LinearAlgebra.NonnegativeTensor.DegreeBound` and
`PaperLib.LinearAlgebra.NonnegativeTensor.ZEigenvalue`:

1. **Order lifting (`Hypermatrix.liftOrder`)**: lifting an order-`m` (`1 ≤ m`) hypermatrix to
   order `m + 1` by repeating the last index preserves nonnegativity, exact `supportStep` and
   `reachSet` dynamics (`2 ≤ m`), `IsIndexPrimitive`, `indexPrimitiveDegree`, `IsPrimitive`, and
   `primitiveDegree`.
2. **Majorization-supported reachability and `primitiveDegree` transfer**:
   `Hypermatrix.IsMajorizationSupported.reachSet_eq`,
   `Hypermatrix.IsMajorizationSupported.primitiveDegree_eq_majorizationMatrix`, and the finite
   power-set upper bound `Hypermatrix.IsIndexPrimitive.indexPrimitiveDegree_le_two_pow_sub_one`.
3. **Irreducibility and `j`-primitivity bridges**:
   every primitive hypermatrix of order `2 ≤ m` has an off-diagonal positive entry in each column of
   its majorization matrix (`Hypermatrix.IsPrimitive.exists_ne_majorizationMatrix_pos`) and is
   Chang–Pearson–Zhang irreducible (`Hypermatrix.IsPrimitive.isIrreducible`), order-`2`
   compatibility (`Hypermatrix.isIrreducible_ofMatrix_iff`), and matrix index-primitivity
   (`Matrix.IsIndexPrimitive`, `Matrix.indexPrimitiveDegree`,
   `Matrix.isPrimitive_iff_isIrreducible_and_exists_isIndexPrimitive`).

## Main declarations

* `Hypermatrix.liftOrder`, `Hypermatrix.liftOrder_def`, `Hypermatrix.liftOrder_apply`,
  `Hypermatrix.liftOrder_apply_of_one_le`, `Hypermatrix.IsNonneg.liftOrder`,
  `Hypermatrix.supportStep_liftOrder`, `Hypermatrix.reachSet_liftOrder`,
  `Hypermatrix.isIndexPrimitive_liftOrder_iff`, `Hypermatrix.indexPrimitiveDegree_liftOrder`,
  `Hypermatrix.isPrimitive_liftOrder_iff`, `Hypermatrix.primitiveDegree_liftOrder`
* `Hypermatrix.IsMajorizationSupported.reachSet_eq`,
  `Hypermatrix.IsMajorizationSupported.primitiveDegree_eq_majorizationMatrix`,
  `Hypermatrix.IsIndexPrimitive.indexPrimitiveDegree_le_two_pow_sub_one`
* `Hypermatrix.IsPrimitive.exists_ne_majorizationMatrix_pos`,
  `Hypermatrix.IsPrimitive.isIrreducible`, `Hypermatrix.isIrreducible_ofMatrix_iff`
* `Matrix.IsIndexPrimitive`, `Matrix.isIndexPrimitive_def`, `Matrix.isIndexPrimitive_iff`,
  `Matrix.indexPrimitiveDegree`, `Matrix.indexPrimitiveDegree_def`,
  `Matrix.indexPrimitiveDegree_eq_zero_of_not_isIndexPrimitive`,
  `Matrix.IsIndexPrimitive.indexPrimitiveDegree_pos`,
  `Matrix.IsIndexPrimitive.pow_indexPrimitiveDegree_pos`,
  `Matrix.indexPrimitiveDegree_le_of_forall_pos`, `Matrix.isIndexPrimitive_ofMatrix_iff`,
  `Matrix.indexPrimitiveDegree_ofMatrix`,
  `Matrix.isPrimitive_iff_isIrreducible_and_exists_isIndexPrimitive`

## References

* Pingzhi Yuan, Zilong He, Lihua You, *New result and some open problems on the primitive degree
  of nonnegative tensors*, arXiv:1408.3457 (2014) (source licensed under CC BY 3.0).
-/

public section

namespace Hypermatrix

section OrderLifting

variable {m : ℕ} {V R : Type*}

/-- Lift an order-`m` hypermatrix `A` to order `m + 1` by setting entry `(i₁, …, i_m, i_{m+1})`
to `A (i₁, …, i_m)` when `i_{m+1} = i_m` (if `1 ≤ m`) and `0` otherwise (`0` when `m = 0`). -/
@[expose]
noncomputable def liftOrder [Zero R] (A : Hypermatrix m V R) : Hypermatrix (m + 1) V R :=
  fun idx ↦ by
    classical
    exact if hm : 1 ≤ m then
      if idx (Fin.last m) = idx ⟨m - 1, by omega⟩ then A (Fin.init idx) else 0
    else 0

theorem liftOrder_def [Zero R] (A : Hypermatrix m V R) :
    liftOrder A = fun idx : Fin (m + 1) → V ↦ by
      classical
      exact if hm : 1 ≤ m then
        if idx (Fin.last m) = idx ⟨m - 1, by omega⟩ then A (Fin.init idx) else 0
      else 0 :=
  rfl

theorem liftOrder_apply [Zero R] (A : Hypermatrix m V R) (idx : Fin (m + 1) → V) :
    liftOrder A idx = by
      classical
      exact if hm : 1 ≤ m then
        if idx (Fin.last m) = idx ⟨m - 1, by omega⟩ then A (Fin.init idx) else 0
      else 0 :=
  rfl

/-- Coordinate evaluation of `liftOrder A` when `1 ≤ m`. -/
theorem liftOrder_apply_of_one_le [Zero R] (hm : 1 ≤ m) (A : Hypermatrix m V R)
    (idx : Fin (m + 1) → V) [DecidableEq V] :
    liftOrder A idx =
      if idx (Fin.last m) = idx ⟨m - 1, by omega⟩ then A (Fin.init idx) else 0 := by
  classical
  rw [liftOrder_apply]
  simp only [hm, ↓reduceDIte]
  congr 1

/-- Lifting preserves entrywise nonnegativity. -/
theorem IsNonneg.liftOrder [Zero R] [Preorder R] {A : Hypermatrix m V R} (hA : A.IsNonneg) :
    (liftOrder A).IsNonneg := by
  intro idx
  classical
  rw [liftOrder_apply]
  split_ifs
  · exact hA _
  · exact le_rfl
  · exact le_rfl

private lemma supportStep_liftOrder_aux [Fintype V] {d : ℕ} (hd : 1 ≤ d)
    (A : Hypermatrix (d + 1) V ℝ) (S : Finset V) :
    supportStep (liftOrder A) S = supportStep A S := by
  classical
  ext u
  rw [mem_supportStep_iff, mem_supportStep_iff]
  constructor
  · rintro ⟨idx, h0, hrest, hpos⟩
    rw [liftOrder_apply_of_one_le (by omega)] at hpos
    split_ifs at hpos with heq
    · refine ⟨Fin.init idx, ?_, fun p hp ↦ hrest p.castSucc (by simpa using hp), hpos⟩
      intro _
      exact h0 (Nat.succ_pos _)
    · exact absurd hpos (lt_irrefl 0)
  · rintro ⟨idx, h0, hrest, hpos⟩
    let idx' : Fin (d + 2) → V := Fin.snoc idx (idx ⟨d, by omega⟩)
    · refine ⟨idx', ?_, fun p hp ↦ ?_, ?_⟩
      · intro _
        exact h0 (Nat.succ_pos _)
      · induction p using Fin.lastCases with
        | last =>
          rw [show idx' (Fin.last (d + 1)) = idx ⟨d, by omega⟩ from
            Fin.snoc_last (α := fun _ ↦ V) _ _]
          exact hrest ⟨d, by omega⟩ (by simp [Nat.ne_of_gt hd])
        | cast q =>
          rw [show idx' q.castSucc = idx q from Fin.snoc_castSucc (α := fun _ ↦ V) _ _ _]
          exact hrest q (by simpa using hp)
      · rw [liftOrder_apply_of_one_le (by omega)]
        have heq : idx' (Fin.last (d + 1)) = idx' ⟨d + 1 - 1, by omega⟩ := by
          have hl : idx' (Fin.last (d + 1)) = idx ⟨d, by omega⟩ :=
            Fin.snoc_last (α := fun _ ↦ V) _ _
          have hp' : (⟨d + 1 - 1, by omega⟩ : Fin (d + 2)) =
              (⟨d, by omega⟩ : Fin (d + 1)).castSucc := Fin.ext (by simp)
          rw [hl, hp']
          exact (Fin.snoc_castSucc (α := fun _ ↦ V) _ _ ⟨d, by omega⟩).symm
        simp only [heq, ↓reduceIte]
        have hinit : Fin.init (α := fun _ ↦ V) idx' = idx := by
          ext q
          exact Fin.snoc_castSucc (α := fun _ ↦ V) _ _ q
        rwa [hinit]

/-- For `2 ≤ m` and any `S : Finset V`, `supportStep (liftOrder A) S = supportStep A S`. -/
theorem supportStep_liftOrder [Fintype V] (hm : 2 ≤ m) (A : Hypermatrix m V ℝ) (S : Finset V) :
    supportStep (liftOrder A) S = supportStep A S := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  exact supportStep_liftOrder_aux (by omega : 1 ≤ d) A S

/-- For `2 ≤ m`, `reachSet (liftOrder A) k j = reachSet A k j` for all `k` and `j`. -/
@[simp]
theorem reachSet_liftOrder [Fintype V] (hm : 2 ≤ m) (A : Hypermatrix m V ℝ) (k : ℕ) (j : V) :
    reachSet (liftOrder A) k j = reachSet A k j := by
  induction k with
  | zero => simp [reachSet_zero]
  | succ k ih => rw [reachSet_succ, reachSet_succ, ih, supportStep_liftOrder hm]

/-- For `2 ≤ m` and nonnegative `A`, `(liftOrder A).IsIndexPrimitive j ↔ A.IsIndexPrimitive j`. -/
theorem isIndexPrimitive_liftOrder_iff [Fintype V] (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsNonneg) (j : V) :
    (liftOrder A).IsIndexPrimitive j ↔ A.IsIndexPrimitive j := by
  rw [isIndexPrimitive_iff_exists_reachSet_eq_univ (by omega : 1 ≤ m + 1),
    isIndexPrimitive_iff_exists_reachSet_eq_univ (by omega : 1 ≤ m)]
  simp_rw [reachSet_liftOrder hm]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨hA, h⟩, fun ⟨_, h⟩ ↦ ⟨hA.liftOrder, h⟩⟩

/-- For `2 ≤ m` and nonnegative `A`,
`(liftOrder A).indexPrimitiveDegree j = A.indexPrimitiveDegree j`. -/
theorem indexPrimitiveDegree_liftOrder [Fintype V] (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsNonneg) (j : V) :
    (liftOrder A).indexPrimitiveDegree j = A.indexPrimitiveDegree j := by
  classical
  by_cases hj : A.IsIndexPrimitive j
  · have hjL : (liftOrder A).IsIndexPrimitive j := (isIndexPrimitive_liftOrder_iff hm hA j).mpr hj
    apply le_antisymm
    · exact indexPrimitiveDegree_le_of_reachSet_eq_univ (by omega) hjL
        (indexPrimitiveDegree_pos_of_isIndexPrimitive hj)
        (by rw [reachSet_liftOrder hm]; exact reachSet_indexPrimitiveDegree (by omega) hj)
    · exact indexPrimitiveDegree_le_of_reachSet_eq_univ (by omega) hj
        (indexPrimitiveDegree_pos_of_isIndexPrimitive hjL)
        (by rw [← reachSet_liftOrder hm A]; exact reachSet_indexPrimitiveDegree (by omega) hjL)
  · have hjL : ¬ (liftOrder A).IsIndexPrimitive j := by
      rwa [isIndexPrimitive_liftOrder_iff hm hA j]
    rw [indexPrimitiveDegree_of_not_isIndexPrimitive hjL,
      indexPrimitiveDegree_of_not_isIndexPrimitive hj]

/-- For `2 ≤ m` and nonnegative `A`, `(liftOrder A).IsPrimitive ↔ A.IsPrimitive`. -/
theorem isPrimitive_liftOrder_iff [Fintype V] (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsNonneg) : (liftOrder A).IsPrimitive ↔ A.IsPrimitive := by
  rw [isPrimitive_iff_forall_isIndexPrimitive (by omega : 2 ≤ m + 1),
    isPrimitive_iff_forall_isIndexPrimitive hm]
  exact forall_congr' fun j ↦ isIndexPrimitive_liftOrder_iff hm hA j

/-- For `2 ≤ m` and nonnegative `A`, `(liftOrder A).primitiveDegree = A.primitiveDegree`. -/
theorem primitiveDegree_liftOrder [Fintype V] (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsNonneg) : (liftOrder A).primitiveDegree = A.primitiveDegree := by
  by_cases hV : Nonempty V
  · by_cases hprim : A.IsPrimitive
    · have hprimL : (liftOrder A).IsPrimitive := (isPrimitive_liftOrder_iff hm hA).mpr hprim
      rw [primitiveDegree_eq_sup_indexPrimitiveDegree (by omega) hprimL,
        primitiveDegree_eq_sup_indexPrimitiveDegree hm hprim]
      exact Finset.sup_congr rfl fun j _ ↦ indexPrimitiveDegree_liftOrder hm hA j
    · have hprimL : ¬ (liftOrder A).IsPrimitive := by
        rwa [isPrimitive_liftOrder_iff hm hA]
      rw [primitiveDegree_eq_zero_of_isNonneg_of_not_isPrimitive hA.liftOrder hprimL,
        primitiveDegree_eq_zero_of_isNonneg_of_not_isPrimitive hA hprim]
  · rw [not_nonempty_iff] at hV
    have hprim_vac : ∀ (k : ℕ) (B : Hypermatrix k V ℝ), B.IsNonneg → B.IsPrimitive :=
      fun k B hB ↦ ⟨hB, 1, Nat.one_pos, fun _ _ _ i ↦ hV.elim i⟩
    have hdeg_vac : ∀ (k : ℕ) (B : Hypermatrix k V ℝ), B.IsNonneg → B.primitiveDegree = 1 := by
      intro k B hB
      have hp := hprim_vac k B hB
      have h1 : B.primitiveDegree ≤ 1 :=
        primitiveDegree_le_of_changMap_iterate_pos Nat.one_pos fun _ _ _ i ↦ hV.elim i
      have h0 := hp.primitiveDegree_pos
      omega
    rw [hdeg_vac (m + 1) (liftOrder A) hA.liftOrder, hdeg_vac m A hA]

end OrderLifting

section MajorizationAndPowerSetBound

variable {m : ℕ} {V : Type*} [Fintype V]

/-- For `2 ≤ m`, nonnegative majorization-supported `A`, and any `k ≥ 1`, `reachSet A k j`
coincides with `A.majorizationMatrix.reachSet k j`. -/
theorem IsMajorizationSupported.reachSet_eq [DecidableEq V] (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsNonneg) (hsupp : A.IsMajorizationSupported)
    {k : ℕ} (hk : 1 ≤ k) (j : V) :
    reachSet A k j = A.majorizationMatrix.reachSet k j := by
  ext u
  rw [mem_reachSet_iff_majorizationMatrix_shaoPow_pos (by omega) hA hk u j,
    Matrix.mem_reachSet_iff, majorizationMatrix_shaoPow_pos_iff_pow_pos hm hA hsupp u j]

/-- For `2 ≤ m` and nonnegative majorization-supported `A`,
`A.primitiveDegree = A.majorizationMatrix.primitiveIndex`. -/
theorem IsMajorizationSupported.primitiveDegree_eq_majorizationMatrix [DecidableEq V] (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsNonneg) (hsupp : A.IsMajorizationSupported) :
    A.primitiveDegree = A.majorizationMatrix.primitiveIndex := by
  have hM_nn := majorizationMatrix_nonneg_of_isNonneg hA
  by_cases hprim : A.IsPrimitive
  · have hM_prim : A.majorizationMatrix.IsPrimitive := by
      refine ⟨hM_nn, A.primitiveDegree, hprim.primitiveDegree_pos, fun i j ↦ ?_⟩
      rw [← majorizationMatrix_shaoPow_pos_iff_pow_pos hm hA hsupp i j]
      exact hprim.majorizationMatrix_shaoPow_primitiveDegree_pos hm i j
    apply le_antisymm
    · refine primitiveDegree_le_of_majorizationMatrix_shaoPow_pos hm hA
        hM_prim.primitiveIndex_pos fun i j ↦ ?_
      rw [majorizationMatrix_shaoPow_pos_iff_pow_pos hm hA hsupp i j]
      exact hM_prim.pow_primitiveIndex_pos i j
    · refine Matrix.primitiveIndex_le hprim.primitiveDegree_pos fun i j ↦ ?_
      rw [← majorizationMatrix_shaoPow_pos_iff_pow_pos hm hA hsupp i j]
      exact hprim.majorizationMatrix_shaoPow_primitiveDegree_pos hm i j
  · have hM_np : ¬ A.majorizationMatrix.IsPrimitive :=
      fun hM ↦ hprim (isPrimitive_of_isPrimitive_majorizationMatrix hm hA hM)
    rw [primitiveDegree_eq_zero_of_isNonneg_of_not_isPrimitive hA hprim,
      Matrix.primitiveIndex_eq_zero_of_nonneg_of_not_isPrimitive hM_nn hM_np]

/-- **Power-set upper bound for `j`-primitive degree**: for `1 ≤ m` and any `j`-primitive
hypermatrix `A` on finite `V`, `A.indexPrimitiveDegree j ≤ 2 ^ Fintype.card V - 1`. -/
theorem IsIndexPrimitive.indexPrimitiveDegree_le_two_pow_sub_one (hm : 1 ≤ m)
    {A : Hypermatrix m V ℝ} {j : V} (hj : A.IsIndexPrimitive j) :
    A.indexPrimitiveDegree j ≤ 2 ^ Fintype.card V - 1 := by
  classical
  have : Nonempty V := ⟨j⟩
  have hm2 : 2 ≤ m ∨ m = 1 := by omega
  rcases hm2 with hm2 | rfl
  · set K := A.indexPrimitiveDegree j
    have hK_pos : 0 < K := indexPrimitiveDegree_pos_of_isIndexPrimitive hj
    have hK_univ : reachSet A K j = Finset.univ := reachSet_indexPrimitiveDegree hm hj
    have hne_empty : ∀ l : ℕ, 1 ≤ l → l ≤ K → reachSet A l j ≠ ∅ := by
      intro l hl1 hlk hemp
      have hrepeat : ∀ t : ℕ, reachSet A (l + t) j = ∅ := fun t ↦ by
        induction t with
        | zero => simpa using hemp
        | succ t ih =>
          rw [← Nat.add_assoc, reachSet_succ, ih]
          ext u
          simp only [Finset.notMem_empty, iff_false]
          rw [mem_supportStep_iff]
          rintro ⟨idx, -, hrest, -⟩
          exact Finset.notMem_empty _ (hrest ⟨1, hm2⟩ (by simp))
      rcases (lt_or_eq_of_le hlk) with hlt | heq
      · have := hrepeat (K - l)
        rw [Nat.add_sub_cancel' hlt.le, hK_univ] at this
        have hmem : j ∈ (Finset.univ : Finset V) := Finset.mem_univ j
        rw [this] at hmem
        exact Finset.notMem_empty j hmem
      · have hu := hK_univ
        rw [← heq, hemp] at hu
        have hmem : j ∈ (Finset.univ : Finset V) := Finset.mem_univ j
        rw [← hu] at hmem
        exact Finset.notMem_empty j hmem
    have hinj : ∀ a b : ℕ, 1 ≤ a → a < b → b ≤ K → reachSet A a j ≠ reachSet A b j := by
      intro a b ha hab hbk heq
      let d := b - a
      have hd_pos : 0 < d := by omega
      have hper : ∀ t : ℕ, reachSet A (a + t * d) j = reachSet A a j := fun t ↦ by
        induction t with
        | zero => simp
        | succ t ih =>
          have hstep := reachSet_eq_reachSet_of_eq heq (t * d)
          rw [show b + t * d = a + (t + 1) * d by
            calc b + t * d = a + (b - a) + t * d := by omega
              _ = a + (t + 1) * d := by dsimp [d]; ring] at hstep
          exact hstep.symm.trans ih
      have hlt_univ : ∀ l : ℕ, 1 ≤ l → l < K → reachSet A l j ≠ Finset.univ := fun l hl1 hlk hfull ↦
        Nat.not_le_of_gt hlk (indexPrimitiveDegree_le_of_reachSet_eq_univ hm hj hl1 hfull)
      let r := (K - a) % d
      let q := (K - a) / d
      have hq_div : d * q + r = K - a := Nat.div_add_mod (K - a) d
      have hr_lt : r < d := Nat.mod_lt (K - a) hd_pos
      have har_lt : a + r < K := by
        have har_lt_b : a + r < b := by omega
        exact lt_of_lt_of_le har_lt_b hbk
      have hcongr := reachSet_eq_reachSet_of_eq (hper q) r
      have hK_eq : a + q * d + r = K := by
        calc a + q * d + r = a + (d * q + r) := by ring
          _ = a + (K - a) := by rw [hq_div]
          _ = K := by omega
      rw [hK_eq, hK_univ] at hcongr
      exact hlt_univ (a + r) (by omega) har_lt hcongr.symm
    let S := (Finset.univ : Finset (Finset V)).erase ∅
    have hmaps : Set.MapsTo (fun t : Fin K ↦ reachSet A (t.val + 1) j)
        ↑(Finset.univ : Finset (Fin K)) ↑S := by
      intro t _
      rw [Finset.mem_coe, Finset.mem_erase]
      exact ⟨hne_empty (t.val + 1) (by omega) (by omega), Finset.mem_univ _⟩
    have hinj_on : Set.InjOn (fun t : Fin K ↦ reachSet A (t.val + 1) j)
        ↑(Finset.univ : Finset (Fin K)) := by
      intro a _ b _ hab
      by_contra hne
      have hval := Fin.val_ne_of_ne hne
      rcases lt_or_gt_of_ne hval with hlt | hgt
      · exact hinj (a.val + 1) (b.val + 1) (by omega) (by omega) (by omega) hab
      · exact hinj (b.val + 1) (a.val + 1) (by omega) (by omega) (by omega) hab.symm
    have hle := Finset.card_le_card_of_injOn
      (fun t : Fin K ↦ reachSet A (t.val + 1) j) hmaps hinj_on
    rw [Finset.card_fin, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_finset] at hle
    exact hle
  · have hstep : ∀ S T : Finset V, supportStep A S = supportStep A T := by
      intro S T
      ext u
      simp only [mem_supportStep_iff]
      refine exists_congr fun idx ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
      exact ⟨fun _ p hp ↦ absurd (Fin.eq_zero p ▸ rfl) hp,
        fun _ p hp ↦ absurd (Fin.eq_zero p ▸ rfl) hp⟩
    have hK_univ := reachSet_indexPrimitiveDegree hm hj
    have h1_univ : reachSet A 1 j = Finset.univ := by
      set K := A.indexPrimitiveDegree j
      have hK_pos : 0 < K := indexPrimitiveDegree_pos_of_isIndexPrimitive hj
      obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le' hK_pos
      rw [hk', reachSet_succ, hstep _ {j}, ← reachSet_zero A j, ← reachSet_succ] at hK_univ
      exact hK_univ
    have hle1 : A.indexPrimitiveDegree j ≤ 1 :=
      indexPrimitiveDegree_le_of_reachSet_eq_univ hm hj Nat.one_pos h1_univ
    have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos
    have hpow2 : 2 ≤ 2 ^ Fintype.card V := by
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ Fintype.card V := Nat.pow_le_pow_right (by decide) hcard_pos
    omega

end MajorizationAndPowerSetBound

section IrreducibilityAndMatrixBridge

variable {m : ℕ} {V : Type*} [Fintype V]

/-- For a primitive order-`m` (`2 ≤ m`) hypermatrix `A` on nontrivial finite `V`, every column `j`
of `A.majorizationMatrix` has a strictly positive off-diagonal entry at some `i ≠ j`. -/
theorem IsPrimitive.exists_ne_majorizationMatrix_pos [Nontrivial V] (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsPrimitive) (j : V) :
    ∃ i : V, i ≠ j ∧ 0 < A.majorizationMatrix i j := by
  classical
  have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr (exists_pair_ne V)
  have hdeg := hA.one_le_outDegree hm j
  have hne := hA.outNeighborSet_ne_singleton hm hcard j
  have hnonempty : ((A.majorizationMatrix.supportDigraph.reverse).outNeighborSet j).Nonempty := by
    rw [← Set.ncard_pos]
    rw [Digraph.outDegree_def] at hdeg
    omega
  have hex : ∃ i ∈ (A.majorizationMatrix.supportDigraph.reverse).outNeighborSet j, i ≠ j := by
    by_contra hall
    push Not at hall
    apply hne
    ext u
    exact ⟨fun hu ↦ hall u hu, fun hu ↦ by
      rw [Set.mem_singleton_iff.mp hu]
      obtain ⟨v, hv⟩ := hnonempty
      rwa [hall v hv] at hv⟩
  obtain ⟨i, hi_mem, hij⟩ := hex
  rw [outNeighborSet_majorizationMatrix_supportDigraph_reverse (by omega)] at hi_mem
  rw [Finset.mem_coe, mem_reachSet_one_iff (by omega)] at hi_mem
  exact ⟨i, hij, hi_mem⟩

/-- Every primitive hypermatrix `A` of order `2 ≤ m` on finite `V` is Chang–Pearson–Zhang
irreducible. -/
theorem IsPrimitive.isIrreducible (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsPrimitive) :
    A.IsIrreducible := by
  classical
  rw [isIrreducible_iff_of_pos (by omega : 0 < m)]
  intro I hI_ne hI_univ
  obtain ⟨u, huI⟩ := hI_ne
  obtain ⟨v, hv_not⟩ : ∃ v : V, v ∉ I := by
    by_contra hall; push Not at hall; exact hI_univ (Set.eq_univ_iff_forall.mpr hall)
  have hk_pos : 0 < A.primitiveDegree := hA.primitiveDegree_pos
  have hfull : reachSet A A.primitiveDegree v = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun w ↦
      (mem_reachSet_iff_majorizationMatrix_shaoPow_pos (by omega) hA.1 hk_pos w v).mpr
        (hA.majorizationMatrix_shaoPow_primitiveDegree_pos hm w v)
  let P : ℕ → Prop := fun k ↦ ∃ w ∈ reachSet A k v, w ∈ I
  have hP_ex : ∃ k : ℕ, P k := ⟨A.primitiveDegree, u, by rw [hfull]; exact Finset.mem_univ u, huI⟩
  let k₀ := Nat.find hP_ex
  have hk₀_pos : 0 < k₀ := by
    by_contra hk0
    obtain ⟨w, hw0, hwI⟩ := Nat.find_spec hP_ex
    change w ∈ reachSet A k₀ v at hw0
    have heq0 : k₀ = 0 := by omega
    rw [heq0, reachSet_zero, Finset.mem_singleton] at hw0
    exact hv_not (hw0 ▸ hwI)
  obtain ⟨w, hw_mem, hwI⟩ := Nat.find_spec hP_ex
  change w ∈ reachSet A k₀ v at hw_mem
  have hprev : ∀ z ∈ reachSet A (k₀ - 1) v, z ∉ I := fun z hz hzI ↦ by
    have hlt : k₀ - 1 < k₀ := by omega
    exact Nat.find_min hP_ex hlt ⟨z, hz, hzI⟩
  rw [show k₀ = (k₀ - 1) + 1 by omega, reachSet_succ, mem_supportStep_iff] at hw_mem
  obtain ⟨idx, h0, hrest, hpos⟩ := hw_mem
  refine ⟨idx, ?_, fun s hs ↦ hprev _ (hrest s (Fin.val_ne_of_ne hs)), ne_of_gt hpos⟩
  rwa [h0 (by omega)]

omit [Fintype V] in
/-- For a nontrivial finite index type `V` and an entrywise nonnegative matrix
`M : Matrix V V ℝ`, `(Hypermatrix.ofMatrix M).IsIrreducible ↔ M.IsIrreducible`. -/
theorem isIrreducible_ofMatrix_iff [Finite V] [Nontrivial V] {M : Matrix V V ℝ}
    (hM : ∀ i j : V, 0 ≤ M i j) :
    (ofMatrix M).IsIrreducible ↔ M.IsIrreducible := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  constructor
  · intro hirr
    rw [Matrix.isIrreducible_iff_exists_pow_pos hM]
    intro i j
    let R : Set V := { v : V | ∃ k : ℕ, 0 < k ∧ 0 < (M ^ k) i v }
    have hstep_R : ∀ {u w : V}, u ∈ R → 0 < M u w → w ∈ R := by
      rintro u w ⟨k, hk, hku⟩ huw
      refine ⟨k + 1, Nat.succ_pos k, ?_⟩
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_pos' (fun z _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hM k i z) (hM z w))
        ⟨u, Finset.mem_univ u, mul_pos hku huw⟩
    have hi_out : ∃ v : V, v ≠ i ∧ 0 < M i v := by
      have hi_univ : ({i} : Set V) ≠ Set.univ := fun heq ↦ by
        obtain ⟨v, hvi⟩ := exists_ne i
        exact hvi (Set.mem_singleton_iff.mp (heq ▸ Set.mem_univ v))
      obtain ⟨idx, h0, h1, hne0⟩ :=
        (isIrreducible_iff_of_pos (by decide : 0 < 2) (ofMatrix M)).mp hirr {i}
          (Set.singleton_nonempty i) hi_univ
      have h0eq : idx 0 = i := h0
      have h1ne : idx 1 ≠ i := h1 1 (by decide)
      have hpos : 0 < M i (idx 1) := by
        rw [ofMatrix_apply, h0eq] at hne0
        exact lt_of_le_of_ne (hM i (idx 1)) (Ne.symm hne0)
      exact ⟨idx 1, h1ne, hpos⟩
    have hR_ne : R.Nonempty := by
      obtain ⟨v, _, hiv⟩ := hi_out
      exact ⟨v, 1, Nat.one_pos, by simpa using hiv⟩
    have hR_univ : R = Set.univ := by
      by_contra hnu
      obtain ⟨idx, h0, h1, hne0⟩ :=
        (isIrreducible_iff_of_pos (by decide : 0 < 2) (ofMatrix M)).mp hirr R hR_ne hnu
      have h0R : idx 0 ∈ R := h0
      have h1_notR : idx 1 ∉ R := h1 1 (by decide)
      have hM_pos : 0 < M (idx 0) (idx 1) := by
        rw [ofMatrix_apply] at hne0
        exact lt_of_le_of_ne (hM _ _) (Ne.symm hne0)
      exact h1_notR (hstep_R h0R hM_pos)
    have hjR : j ∈ R := by rw [hR_univ]; exact Set.mem_univ j
    exact hjR
  · intro hirr
    rw [isIrreducible_iff_of_pos (by decide : 0 < 2)]
    intro I ⟨i₀, hi₀⟩ hI_univ
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : V, j₀ ∉ I := by
      by_contra hall; push Not at hall; exact hI_univ (Set.eq_univ_iff_forall.mpr hall)
    obtain ⟨k, _, hpow_pos⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hM).mp hirr i₀ j₀
    let P : ℕ → Prop := fun t ↦ ∃ v ∉ I, ∃ p ≤ t, 0 < (M ^ p) i₀ v
    have hP_ex : ∃ t : ℕ, P t := ⟨k, j₀, hj₀, k, le_rfl, hpow_pos⟩
    let t₀ := Nat.find hP_ex
    obtain ⟨v, hv_not, p, hp_le, hp_pos⟩ := Nat.find_spec hP_ex
    have hp_pos' : 0 < p := by
      by_contra hp0
      have heq0 : p = 0 := by omega
      rw [heq0, pow_zero, Matrix.one_apply] at hp_pos
      split_ifs at hp_pos with h
      · exact hv_not (h ▸ hi₀)
      · exact lt_irrefl 0 hp_pos
    rw [show p = (p - 1) + 1 by omega, pow_succ, Matrix.mul_apply] at hp_pos
    have hnn : ∀ z ∈ (Finset.univ : Finset V), 0 ≤ (M ^ (p - 1)) i₀ z * M z v := fun z _ ↦
      mul_nonneg (Matrix.pow_apply_nonneg hM (p - 1) i₀ z) (hM z v)
    obtain ⟨u, _, hu_pos⟩ := (Finset.sum_pos_iff_of_nonneg hnn).mp hp_pos
    have hu_pow : 0 < (M ^ (p - 1)) i₀ u :=
      pos_of_mul_pos_left hu_pos (hM u v)
    have huv : 0 < M u v :=
      pos_of_mul_pos_right hu_pos (Matrix.pow_apply_nonneg hM (p - 1) i₀ u)
    have huI : u ∈ I := by
      by_contra hu_not
      have hlt : p - 1 < t₀ := by omega
      exact Nat.find_min hP_ex hlt ⟨u, hu_not, p - 1, le_rfl, hu_pow⟩
    refine ⟨![u, v], huI, fun s hs ↦ ?_, ?_⟩
    · have hs1 : s = 1 := by
        fin_cases s
        · exact absurd rfl hs
        · rfl
      subst hs1
      exact hv_not
    · rw [ofMatrix_apply]
      exact ne_of_gt huv

end IrreducibilityAndMatrixBridge

end Hypermatrix

namespace Matrix

section IndexPrimitivity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A real matrix `M : Matrix V V ℝ` is *`j`-primitive* if `M` is entrywise nonnegative and
admits `k > 0` with `0 < (M ^ k) u j` for all `u : V`. -/
@[expose]
def IsIndexPrimitive (M : Matrix V V ℝ) (j : V) : Prop :=
  (∀ u v : V, 0 ≤ M u v) ∧ ∃ k : ℕ, 0 < k ∧ ∀ u : V, 0 < (M ^ k) u j

theorem isIndexPrimitive_def (M : Matrix V V ℝ) (j : V) :
    M.IsIndexPrimitive j =
      ((∀ u v : V, 0 ≤ M u v) ∧ ∃ k : ℕ, 0 < k ∧ ∀ u : V, 0 < (M ^ k) u j) :=
  rfl

theorem isIndexPrimitive_iff (M : Matrix V V ℝ) (j : V) :
    M.IsIndexPrimitive j ↔
      (∀ u v : V, 0 ≤ M u v) ∧ ∃ k : ℕ, 0 < k ∧ ∀ u : V, 0 < (M ^ k) u j :=
  Iff.rfl

/-- The `j`-primitive index `γ_j(M)` of `M : Matrix V V ℝ` (`0` when `M` is not `j`-primitive). -/
@[expose]
noncomputable def indexPrimitiveDegree (M : Matrix V V ℝ) (j : V) : ℕ :=
  sInf { k : ℕ | (∀ u v : V, 0 ≤ M u v) ∧ 0 < k ∧ ∀ u : V, 0 < (M ^ k) u j }

theorem indexPrimitiveDegree_def (M : Matrix V V ℝ) (j : V) :
    M.indexPrimitiveDegree j =
      sInf { k : ℕ | (∀ u v : V, 0 ≤ M u v) ∧ 0 < k ∧ ∀ u : V, 0 < (M ^ k) u j } :=
  rfl

/-- If `M` is not `j`-primitive, then `M.indexPrimitiveDegree j = 0`. -/
theorem indexPrimitiveDegree_eq_zero_of_not_isIndexPrimitive {M : Matrix V V ℝ} {j : V}
    (hnp : ¬ M.IsIndexPrimitive j) : M.indexPrimitiveDegree j = 0 := by
  rw [indexPrimitiveDegree_def]
  have hEmpty : { k : ℕ | (∀ u v : V, 0 ≤ M u v) ∧ 0 < k ∧ ∀ u : V, 0 < (M ^ k) u j } = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hM, hk, hpos⟩
    exact hnp ⟨hM, k, hk, hpos⟩
  rw [hEmpty, Nat.sInf_empty]

private lemma indexPrimitiveDegree_mem {M : Matrix V V ℝ} {j : V} (hj : M.IsIndexPrimitive j) :
    M.indexPrimitiveDegree j ∈
      { k : ℕ | (∀ u v : V, 0 ≤ M u v) ∧ 0 < k ∧ ∀ u : V, 0 < (M ^ k) u j } := by
  obtain ⟨hM, k, hk, hpos⟩ := hj
  exact Nat.sInf_mem ⟨k, hM, hk, hpos⟩

/-- If `M` is `j`-primitive, `0 < M.indexPrimitiveDegree j`. -/
theorem IsIndexPrimitive.indexPrimitiveDegree_pos {M : Matrix V V ℝ} {j : V}
    (hj : M.IsIndexPrimitive j) : 0 < M.indexPrimitiveDegree j :=
  (indexPrimitiveDegree_mem hj).2.1

/-- If `M` is `j`-primitive, column `j` of `M ^ M.indexPrimitiveDegree j` is strictly positive. -/
theorem IsIndexPrimitive.pow_indexPrimitiveDegree_pos {M : Matrix V V ℝ} {j : V}
    (hj : M.IsIndexPrimitive j) (u : V) :
    0 < (M ^ M.indexPrimitiveDegree j) u j :=
  (indexPrimitiveDegree_mem hj).2.2 u

/-- Any positive `k` making column `j` of `M ^ k` positive bounds `M.indexPrimitiveDegree j`. -/
theorem indexPrimitiveDegree_le_of_forall_pos {M : Matrix V V ℝ} {j : V}
    (hj : M.IsIndexPrimitive j) {k : ℕ} (hk : 0 < k) (hpos : ∀ u : V, 0 < (M ^ k) u j) :
    M.indexPrimitiveDegree j ≤ k :=
  Nat.sInf_le ⟨hj.1, hk, hpos⟩

/-- Order-`2` compatibility of `IsIndexPrimitive`. -/
theorem isIndexPrimitive_ofMatrix_iff (M : Matrix V V ℝ) (j : V) :
    (Hypermatrix.ofMatrix M).IsIndexPrimitive j ↔ M.IsIndexPrimitive j := by
  rw [Hypermatrix.isIndexPrimitive_iff, isIndexPrimitive_iff, Hypermatrix.isNonneg_ofMatrix_iff]
  simp_rw [Hypermatrix.majorizationMatrix_shaoPow_ofMatrix]

/-- Order-`2` compatibility of `indexPrimitiveDegree`. -/
theorem indexPrimitiveDegree_ofMatrix (M : Matrix V V ℝ) (j : V) :
    (Hypermatrix.ofMatrix M).indexPrimitiveDegree j = M.indexPrimitiveDegree j := by
  rw [Hypermatrix.indexPrimitiveDegree_def, indexPrimitiveDegree_def]
  congr 1; ext k
  rw [Hypermatrix.isNonneg_ofMatrix_iff]
  simp_rw [Hypermatrix.majorizationMatrix_shaoPow_ofMatrix]

/-- **Matrix primitivity criterion**: a real matrix `M : Matrix V V ℝ` on nonempty finite `V` is
primitive if and only if `M` is irreducible and `j`-primitive for some `j : V`. -/
theorem isPrimitive_iff_isIrreducible_and_exists_isIndexPrimitive [Nonempty V]
    (M : Matrix V V ℝ) :
    M.IsPrimitive ↔ M.IsIrreducible ∧ ∃ j : V, M.IsIndexPrimitive j := by
  constructor
  · intro hM
    obtain ⟨j⟩ := ‹Nonempty V›
    refine ⟨hM.isIrreducible, j, hM.nonneg, M.primitiveIndex, hM.primitiveIndex_pos, fun u ↦ ?_⟩
    exact hM.pow_primitiveIndex_pos u j
  · rintro ⟨hirr, j, hM_nn, k, hk_pos, hcol⟩
    by_cases hsub : Subsingleton V
    · refine ⟨hM_nn, k, hk_pos, fun u v ↦ ?_⟩
      obtain rfl : v = j := Subsingleton.elim v j
      exact hcol u
    · rw [not_subsingleton_iff_nontrivial] at hsub
      have hpow_pos : ∀ u v : V, 0 < (M ^ (k + Fintype.card V)) u v := by
        intro u v
        obtain ⟨l, _, hjl⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hM_nn).mp hirr j v
        obtain ⟨r, hr_le, hr_pos⟩ : ∃ r ≤ Fintype.card V - 1, 0 < (M ^ r) j v := by
          have hex : ∃ t : ℕ, 0 < (M ^ t) j v := ⟨l, hjl⟩
          set d := Nat.find hex
          have hd_pos : 0 < (M ^ d) j v := Nat.find_spec hex
          have hd_le : d ≤ Fintype.card V - 1 := by
            by_contra hgt
            push Not at hgt
            have hwalk : ∀ (t : ℕ) {a b : V}, 0 < (M ^ t) a b →
                ∃ f : Fin (t + 1) → V, f 0 = a ∧ f (Fin.last t) = b ∧
                  ∀ i : Fin t, 0 < M (f i.castSucc) (f i.succ) := by
              intro t
              induction t with
              | zero =>
                intro a b hab
                rw [pow_zero, Matrix.one_apply] at hab
                split_ifs at hab with h
                exacts [⟨fun _ ↦ a, rfl, h, fun i ↦ Fin.elim0 i⟩, absurd hab (lt_irrefl 0)]
              | succ t ih =>
                intro a b hab
                rw [pow_succ, Matrix.mul_apply] at hab
                have hnn' : ∀ z ∈ (Finset.univ : Finset V), 0 ≤ (M ^ t) a z * M z b := fun z _ ↦
                  mul_nonneg (Matrix.pow_apply_nonneg hM_nn t a z) (hM_nn z b)
                obtain ⟨z, _, hz⟩ := (Finset.sum_pos_iff_of_nonneg hnn').mp hab
                have haz : 0 < (M ^ t) a z := pos_of_mul_pos_left hz (hM_nn z b)
                have hzb : 0 < M z b :=
                  pos_of_mul_pos_right hz (Matrix.pow_apply_nonneg hM_nn t a z)
                obtain ⟨g, hg0, hglast, hstep⟩ := ih haz
                refine ⟨Fin.snoc g b, by simpa using hg0, by simp, Fin.lastCases ?_ ?_⟩
                · simpa [Fin.snoc_castSucc, Fin.snoc_last, hglast] using hzb
                · intro i; simpa [Fin.snoc_castSucc, ← Fin.castSucc_succ] using hstep i
            have hpow_walk : ∀ {t : ℕ} (f : Fin (t + 1) → V),
                (∀ i : Fin t, 0 < M (f i.castSucc) (f i.succ)) →
                  0 < (M ^ t) (f 0) (f (Fin.last t)) := by
              intro t
              induction t with
              | zero => intro f _; simp
              | succ t ih =>
                intro f hf
                have ih' := ih (Fin.init f) fun i ↦ by
                  simpa [Fin.init, Fin.castSucc_succ] using hf i.castSucc
                rw [pow_succ, Matrix.mul_apply]
                exact Finset.sum_pos'
                  (fun x _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hM_nn t (f 0) x) (hM_nn x _))
                  ⟨f (Fin.last t).castSucc, Finset.mem_univ _,
                    mul_pos (by simpa [Fin.init] using ih') (hf (Fin.last t))⟩
            obtain ⟨f, hf0, hflast, hfstep⟩ := hwalk d hd_pos
            have hinj : Function.Injective f := by
              intro a b hab
              by_contra hne
              suffices haux : ∀ x y : Fin (d + 1), f x = f y → x.val < y.val → False by
                rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
                · exact haux a b hab hlt
                · exact haux b a hab.symm hgt
              intro x y hxy hlt
              let len := d - (y.val - x.val)
              let g : Fin (len + 1) → V := fun s ↦
                if s.val ≤ x.val then f ⟨s.val, by omega⟩
                else f ⟨s.val + (y.val - x.val), by omega⟩
              have hg_step : ∀ s : Fin len, 0 < M (g s.castSucc) (g s.succ) := fun s ↦ by
                by_cases hs : s.val < x.val
                · let s' : Fin d := ⟨s.val, by omega⟩
                  have h1 : g s.castSucc = f s'.castSucc := by dsimp [g]; simp [hs.le]; rfl
                  have h2 : g s.succ = f s'.succ := by dsimp [g]; simp [hs]; rfl
                  rw [h1, h2]; exact hfstep s'
                · by_cases hsa : s.val = x.val
                  · have hs2 : ¬ s.val + 1 ≤ x.val := by omega
                    let y' : Fin d := ⟨y.val, by omega⟩
                    have hx1 : (⟨x.val, by omega⟩ : Fin (d + 1)) = x := Fin.ext rfl
                    have h1 : g s.castSucc = f y'.castSucc := by
                      dsimp [g]; simp only [hsa, le_rfl, ↓reduceIte]
                      rw [hx1, hxy]
                      rfl
                    have h2 : g s.succ = f y'.succ := by
                      dsimp [g]; simp only [hs2, ↓reduceIte]
                      exact congrArg f (Fin.ext (by dsimp [y']; omega))
                    rw [h1, h2]; exact hfstep y'
                  · have hs1 : ¬ s.val ≤ x.val := by omega
                    have hs2 : ¬ s.val + 1 ≤ x.val := by omega
                    let s' : Fin d := ⟨s.val + (y.val - x.val), by omega⟩
                    have h1 : g s.castSucc = f s'.castSucc := by
                      dsimp [g]; simp only [hs1, ↓reduceIte]; rfl
                    have h2 : g s.succ = f s'.succ := by
                      dsimp [g]; simp only [hs2, ↓reduceIte]
                      exact congrArg f (Fin.ext (by dsimp [s']; omega))
                    rw [h1, h2]; exact hfstep s'
              have hg_pos := hpow_walk g hg_step
              have hg0 : g 0 = j := by simp [g, hf0]
              have hgl : g (Fin.last len) = v := by
                have hle_y : y.val ≤ d := Nat.lt_succ_iff.mp y.isLt
                dsimp [g]
                by_cases hle : len ≤ x.val
                · simp only [hle, ↓reduceIte]
                  have hlen_x : len = x.val := by dsimp [len] at *; omega
                  have hy_d : y.val = d := by dsimp [len] at *; omega
                  have hfx : f ⟨len, by omega⟩ = f x := congrArg f (Fin.ext hlen_x)
                  have hfy : f y = f (Fin.last d) := congrArg f (Fin.ext hy_d)
                  exact hfx.trans (hxy.trans (hfy.trans hflast))
                · simp only [hle, ↓reduceIte]
                  rw [show (⟨len + (y.val - x.val), _⟩ : Fin (d + 1)) = Fin.last d from
                    Fin.ext (by dsimp [len]; omega)]
                  exact hflast
              rw [hg0, hgl] at hg_pos
              have hmin := Nat.find_min hex (show len < d by
                have hyl : y.val ≤ d := Nat.lt_succ_iff.mp y.isLt
                dsimp [len]; omega)
              exact hmin hg_pos
            have hle_card := Fintype.card_le_of_injective f hinj
            rw [Fintype.card_fin] at hle_card
            omega
          exact ⟨d, hd_le, hd_pos⟩
        have hstep_from_u : ∀ (m : ℕ) (x : V), ∃ y : V, 0 < (M ^ m) x y := by
          intro m
          induction m with
          | zero => intro x; exact ⟨x, by simp⟩
          | succ m ih =>
            intro x
            obtain ⟨y, hy⟩ := ih x
            obtain ⟨z, hz⟩ := hirr.exists_pos y
            refine ⟨z, ?_⟩
            rw [pow_succ, Matrix.mul_apply]
            exact Finset.sum_pos'
              (fun w _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hM_nn m x w) (hM_nn w z))
              ⟨y, Finset.mem_univ y, mul_pos hy hz⟩
        obtain ⟨w, huw⟩ := hstep_from_u (Fintype.card V - r) u
        have hwj : 0 < (M ^ k) w j := hcol w
        have h1 : 0 < (M ^ (Fintype.card V - r + k)) u j := by
          rw [pow_add, Matrix.mul_apply]
          exact Finset.sum_pos' (fun z _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hM_nn _ u z)
            (Matrix.pow_apply_nonneg hM_nn k z j)) ⟨w, Finset.mem_univ w, mul_pos huw hwj⟩
        have h2 : 0 < (M ^ (Fintype.card V - r + k + r)) u v := by
          rw [pow_add, Matrix.mul_apply]
          exact Finset.sum_pos' (fun z _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hM_nn _ u z)
            (Matrix.pow_apply_nonneg hM_nn r z v)) ⟨j, Finset.mem_univ j, mul_pos h1 hr_pos⟩
        have hcard_pos : 0 < Fintype.card V := Fintype.card_pos
        have hexp : Fintype.card V - r + k + r = k + Fintype.card V := by omega
        rwa [hexp] at h2
      exact ⟨hM_nn, k + Fintype.card V, Nat.add_pos_left hk_pos _, hpow_pos⟩

end IndexPrimitivity

end Matrix
