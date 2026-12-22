module

public import Mathlib.Data.Fin.VecNotation
public import PaperLib.Combinatorics.PermutationPattern.Simple

/-!
# Block Inflation and the Albert–Atkinson Substitution Decomposition

Develops block inflation `PatternPerm.inflate` (`σ[α₀, …, α_{m-1}]`) of finite nonempty
permutations, block position/value offsets, interval and subpermutation laws, uniqueness
characterization, nested associativity and single-interval contraction, confinement of proper
intervals for simple bases of size `≥ 4`, and the Albert–Atkinson substitution decomposition
theorem under standard Lean axioms.

## Main declarations

- **Block inflation and offsets**: `PatternPerm.instNeZeroSize`, `PatternPerm.inflatePosOffset`,
  `PatternPerm.inflateValOffset`, `PatternPerm.inflate`, `PatternPerm.size_inflate`,
  `PatternPerm.inflateBlockEmb`, `PatternPerm.val_perm_inflate_block`,
  `PatternPerm.inflateBlockStart`, `PatternPerm.inflateBlockEnd`, `PatternPerm.inflateBlockFinset`.
- **Properties, uniqueness, special cases, and associativity**:
  `PatternPerm.isInterval_inflate_block`, `PatternPerm.inflateBlockPatternEmb`,
  `PatternPerm.subperm_inflateBlockFinset`, `PatternPerm.perm_inflate_block_lt_iff`,
  `PatternPerm.perm_inflate_lt_iff_of_mem_block`, `PatternPerm.eq_inflate_of_block_order`,
  `PatternPerm.eq_inflate_of_block_subperm`, `PatternPerm.complement_inflate`,
  `PatternPerm.perm1_inflate`, `PatternPerm.inflate_perm1`, `PatternPerm.perm12_inflate`,
  `PatternPerm.perm21_inflate`, `PatternPerm.le_inflate_base`, `PatternPerm.le_inflate_block`,
  `PatternPerm.IsQuotient`, `PatternPerm.inflate_assoc`, `PatternPerm.exists_inflate_of_isInterval`.
- **Interval confinement and Albert–Atkinson decomposition**:
  `PatternPerm.isInterval_of_inflate_block_span`,
  `PatternPerm.interval_subset_block_of_isSimplePerm_of_four_le`,
  `PatternPerm.isSumIrreducible_inflate_of_isSimplePerm_of_four_le`,
  `PatternPerm.isSkewIrreducible_inflate_of_isSimplePerm_of_four_le`,
  `PatternPerm.exists_inflate_isSimplePerm_of_two_le`, `PatternPerm.inflate_simple_quotient_unique`,
  `PatternPerm.existsUnique_simple_quotient_of_two_le`,
  `PatternPerm.inflate_blocks_unique_of_four_le`, `PatternPerm.inflation_sharpness_witnesses`.

## References

* Kai Ting Keshia Yap, David Wehlau, Imed Zaguia, *Permutations Avoiding Certain
  Partially-ordered Patterns*, arXiv:2101.12061 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PatternPerm

/-! ### 1. Block offsets and construction of `PatternPerm.inflate` -/

section CoreInflation

/-- Every `PatternPerm` has nonzero size, enabling `OfNat` numerals on `Fin π.size`. -/
instance instNeZeroSize (π : PatternPerm) : NeZero π.size := ⟨π.size_pos.ne'⟩

/-- Cumulative position offset `∑ u < r, (α u).size` preceding block `r` in `σ.inflate α`. -/
def inflatePosOffset (σ : PatternPerm) (α : Fin σ.size → PatternPerm) (r : Fin σ.size) : ℕ :=
  ∑ u : Fin σ.size with u < r, (α u).size

/-- Definitional unfolding of `PatternPerm.inflatePosOffset`. -/
theorem inflatePosOffset_def (σ : PatternPerm) (α : Fin σ.size → PatternPerm) (r : Fin σ.size) :
    inflatePosOffset σ α r = ∑ u : Fin σ.size with u < r, (α u).size := by rfl

@[grind =] theorem inflatePosOffset_eq_sum (σ : PatternPerm) (α : Fin σ.size → PatternPerm)
    (r : Fin σ.size) : inflatePosOffset σ α r = ∑ u : Fin σ.size with u < r, (α u).size := by rfl

/-- Cumulative value offset `∑_{σ(u) < σ(r)} (α u).size` below block `r` in `σ.inflate α`. -/
def inflateValOffset (σ : PatternPerm) (α : Fin σ.size → PatternPerm) (r : Fin σ.size) : ℕ :=
  ∑ u : Fin σ.size with σ.perm u < σ.perm r, (α u).size

/-- Definitional unfolding of `PatternPerm.inflateValOffset`. -/
theorem inflateValOffset_def (σ : PatternPerm) (α : Fin σ.size → PatternPerm) (r : Fin σ.size) :
    inflateValOffset σ α r = ∑ u : Fin σ.size with σ.perm u < σ.perm r, (α u).size := by rfl

@[grind =] theorem inflateValOffset_eq_sum (σ : PatternPerm) (α : Fin σ.size → PatternPerm)
    (r : Fin σ.size) :
    inflateValOffset σ α r = ∑ u : Fin σ.size with σ.perm u < σ.perm r, (α u).size := by rfl

private lemma sum_block_size_pos (σ : PatternPerm) (α : Fin σ.size → PatternPerm) :
    0 < ∑ r : Fin σ.size, (α r).size :=
  lt_of_lt_of_le (α 0).size_pos (Finset.single_le_sum (f := fun r : Fin σ.size ↦ (α r).size)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0))

/-- The first block `0` has position offset `0`. -/
@[simp, grind =] theorem inflatePosOffset_zero (σ : PatternPerm) (α : Fin σ.size → PatternPerm) :
    inflatePosOffset σ α 0 = 0 := by
  rw [inflatePosOffset_def]; convert Finset.sum_empty; ext u; simp

/-- Position offset steps by `(α r).size` from `r` to `r + 1`. -/
theorem inflatePosOffset_succ (σ : PatternPerm) (α : Fin σ.size → PatternPerm) (r : Fin σ.size)
    (hr : r.val + 1 < σ.size) :
    inflatePosOffset σ α ⟨r.val + 1, hr⟩ = inflatePosOffset σ α r + (α r).size := by
  rw [inflatePosOffset_def, inflatePosOffset_def]
  have hset : Finset.univ.filter (fun u : Fin σ.size ↦ u < ⟨r.val + 1, hr⟩) =
      insert r (Finset.univ.filter (fun u : Fin σ.size ↦ u < r)) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.lt_def, Fin.ext_iff]; omega
  rw [hset, Finset.sum_insert (by simp), Nat.add_comm]

/-- Adding the size of the last block to its position offset recovers the total inflated size. -/
theorem inflatePosOffset_last_add (σ : PatternPerm) (α : Fin σ.size → PatternPerm) :
    inflatePosOffset σ α ⟨σ.size - 1, Nat.sub_lt σ.size_pos Nat.one_pos⟩ +
      (α ⟨σ.size - 1, Nat.sub_lt σ.size_pos Nat.one_pos⟩).size = ∑ u, (α u).size := by
  let last : Fin σ.size := ⟨σ.size - 1, Nat.sub_lt σ.size_pos Nat.one_pos⟩
  have hset : insert last (Finset.univ.filter (fun u : Fin σ.size ↦ u < last)) = Finset.univ := by
    ext u; have := u.isLt; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true, Fin.lt_def, Fin.ext_iff, last]; omega
  have hins : ∑ u ∈ insert last (Finset.univ.filter (fun u : Fin σ.size ↦ u < last)),
      (α u).size = (α last).size + inflatePosOffset σ α last := Finset.sum_insert (by simp [last])
  rw [hset] at hins; change inflatePosOffset σ α last + (α last).size = _; omega

/-- Monotonicity of block position intervals: if `r < s`, block `r` ends at or before `s` begins. -/
theorem inflatePosOffset_add_le_of_lt {σ : PatternPerm} {α : Fin σ.size → PatternPerm}
    {r s : Fin σ.size} (hrs : r < s) :
    inflatePosOffset σ α r + (α r).size ≤ inflatePosOffset σ α s := by
  have hins : ∑ u ∈ insert r (Finset.univ.filter (fun u : Fin σ.size ↦ u < r)), (α u).size =
      (α r).size + inflatePosOffset σ α r := Finset.sum_insert (by simp)
  rw [Nat.add_comm, ← hins, inflatePosOffset_def]; refine Finset.sum_le_sum_of_subset fun u hu ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  exact hu.elim (fun h ↦ h ▸ hrs) (fun hur ↦ hur.trans hrs)

/-- Every block position range lies inside `∑ u, (α u).size`. -/
theorem inflatePosOffset_add_le_sum (σ : PatternPerm) (α : Fin σ.size → PatternPerm)
    (r : Fin σ.size) : inflatePosOffset σ α r + (α r).size ≤ ∑ u : Fin σ.size, (α u).size := by
  have hins : ∑ u ∈ insert r (Finset.univ.filter (fun u : Fin σ.size ↦ u < r)), (α u).size =
      (α r).size + inflatePosOffset σ α r := Finset.sum_insert (by simp)
  rw [Nat.add_comm, ← hins]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Monotonicity of block value intervals: if `σ(r) < σ(s)`, block `r`'s values precede `s`'s. -/
theorem inflateValOffset_add_le_of_perm_lt {σ : PatternPerm} {α : Fin σ.size → PatternPerm}
    {r s : Fin σ.size} (hrs : σ.perm r < σ.perm s) :
    inflateValOffset σ α r + (α r).size ≤ inflateValOffset σ α s := by
  have hins : ∑ u ∈ insert r (Finset.univ.filter (fun u ↦ σ.perm u < σ.perm r)), (α u).size =
      (α r).size + inflateValOffset σ α r := Finset.sum_insert (by simp)
  rw [Nat.add_comm, ← hins, inflateValOffset_def]; refine Finset.sum_le_sum_of_subset fun u hu ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  exact hu.elim (fun h ↦ h ▸ hrs) (fun hur ↦ hur.trans hrs)

/-- Every block value range lies inside `∑ u, (α u).size`. -/
theorem inflateValOffset_add_le_sum (σ : PatternPerm) (α : Fin σ.size → PatternPerm)
    (r : Fin σ.size) : inflateValOffset σ α r + (α r).size ≤ ∑ u : Fin σ.size, (α u).size := by
  have hins : ∑ u ∈ insert r (Finset.univ.filter (fun u ↦ σ.perm u < σ.perm r)), (α u).size =
      (α r).size + inflateValOffset σ α r := Finset.sum_insert (by simp)
  rw [Nat.add_comm, ← hins]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private def posBlock (σ : PatternPerm) (α : Fin σ.size → PatternPerm)
    (x : Fin (∑ r : Fin σ.size, (α r).size)) : Fin σ.size :=
  (Finset.univ.filter fun u : Fin σ.size ↦ inflatePosOffset σ α u ≤ x.val).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩

private lemma posBlock_spec (σ : PatternPerm) (α : Fin σ.size → PatternPerm)
    (x : Fin (∑ r : Fin σ.size, (α r).size)) :
    inflatePosOffset σ α (posBlock σ α x) ≤ x.val ∧
      x.val < inflatePosOffset σ α (posBlock σ α x) + (α (posBlock σ α x)).size := by
  let S := Finset.univ.filter fun u : Fin σ.size ↦ inflatePosOffset σ α u ≤ x.val
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  refine ⟨(Finset.mem_filter.mp (Finset.max'_mem S hS)).2, ?_⟩
  by_cases hr : (posBlock σ α x).val + 1 < σ.size
  · by_contra hge
    have hmem : (⟨(posBlock σ α x).val + 1, hr⟩ : Fin σ.size) ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [inflatePosOffset_succ σ α (posBlock σ α x) hr]; omega⟩
    exact absurd (show (posBlock σ α x).val + 1 ≤ (posBlock σ α x).val from
      Finset.le_max' S _ hmem) (by omega)
  · have hlast : posBlock σ α x = ⟨σ.size - 1, Nat.sub_lt σ.size_pos Nat.one_pos⟩ :=
      Fin.ext (by simp only; have := (posBlock σ α x).isLt; omega)
    rw [hlast, inflatePosOffset_last_add]; exact x.isLt

private def posInner (σ : PatternPerm) (α : Fin σ.size → PatternPerm)
    (x : Fin (∑ r : Fin σ.size, (α r).size)) : Fin (α (posBlock σ α x)).size :=
  ⟨x.val - inflatePosOffset σ α (posBlock σ α x),
    by obtain ⟨h1, h2⟩ := posBlock_spec σ α x; omega⟩

private def inflateToFun (σ : PatternPerm) (α : Fin σ.size → PatternPerm)
    (x : Fin (∑ r : Fin σ.size, (α r).size)) : Fin (∑ r : Fin σ.size, (α r).size) :=
  ⟨inflateValOffset σ α (posBlock σ α x) + ((α (posBlock σ α x)).perm (posInner σ α x)).val,
    lt_of_lt_of_le (Nat.add_lt_add_left ((α (posBlock σ α x)).perm (posInner σ α x)).isLt _)
      (inflateValOffset_add_le_sum σ α (posBlock σ α x))⟩

private lemma inflateToFun_injective (σ : PatternPerm) (α : Fin σ.size → PatternPerm) :
    Function.Injective (inflateToFun σ α) := fun x y hxy ↦ by
  have hval : (inflateToFun σ α x).val = (inflateToFun σ α y).val := congrArg Fin.val hxy
  dsimp only [inflateToFun] at hval
  obtain ⟨hx1, _⟩ := posBlock_spec σ α x; obtain ⟨hy1, _⟩ := posBlock_spec σ α y
  have hpb : ∀ (p q : Σ u : Fin σ.size, Fin (α u).size), p.1 = q.1 →
      inflateValOffset σ α p.1 + ((α p.1).perm p.2).val =
        inflateValOffset σ α q.1 + ((α q.1).perm q.2).val → p = q := by
    rintro ⟨u, ju⟩ ⟨v, jv⟩ (rfl : u = v) hv; dsimp only at hv
    exact congrArg (Sigma.mk u) ((α u).perm.injective (Fin.ext (by omega)))
  by_cases hrs : posBlock σ α x = posBlock σ α y
  · have hpq := hpb ⟨posBlock σ α x, posInner σ α x⟩ ⟨posBlock σ α y, posInner σ α y⟩ hrs hval
    have hj : (posInner σ α x).val = (posInner σ α y).val := (show ∀ (p q : Σ u, Fin (α u).size),
      p = q → p.2.val = q.2.val by rintro _ _ rfl; rfl) _ _ hpq
    change x.val - inflatePosOffset σ α (posBlock σ α x) =
      y.val - inflatePosOffset σ α (posBlock σ α y) at hj
    rw [hrs] at hj hx1; exact Fin.ext (by omega)
  · exfalso; rcases lt_or_gt_of_ne (fun h ↦ hrs (σ.perm.injective h)) with hlt | hgt
    · have := inflateValOffset_add_le_of_perm_lt (α := α) hlt
      have := ((α (posBlock σ α x)).perm (posInner σ α x)).isLt; omega
    · have := inflateValOffset_add_le_of_perm_lt (α := α) hgt
      have := ((α (posBlock σ α y)).perm (posInner σ α y)).isLt; omega

private def inflatePerm (σ : PatternPerm) (α : Fin σ.size → PatternPerm) :
    Equiv.Perm (Fin (∑ r : Fin σ.size, (α r).size)) :=
  let N := ∑ r : Fin σ.size, (α r).size
  have hfilt_pos : ∀ k : Fin N,
      0 < ((List.finRange N).filter (fun x ↦ decide (inflateToFun σ α x = k))).length := fun k ↦ by
    obtain ⟨x, hx⟩ := Finite.surjective_of_injective (inflateToFun_injective σ α) k
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange x, decide_eq_true hx⟩)
  { toFun := inflateToFun σ α
    invFun := fun k ↦
      ((List.finRange N).filter (fun x ↦ decide (inflateToFun σ α x = k)))[0]'(hfilt_pos k)
    left_inv := fun x ↦ inflateToFun_injective σ α
      (of_decide_eq_true (List.mem_filter.mp (List.getElem_mem (hfilt_pos (inflateToFun σ α x)))).2)
    right_inv := fun k ↦
      of_decide_eq_true (List.mem_filter.mp (List.getElem_mem (hfilt_pos k))).2 }

/-- Block inflation `σ[α₀, …, α_{m-1}]` replacing each entry `r` of `σ` by the block `α r`. -/
def inflate (σ : PatternPerm) (α : Fin σ.size → PatternPerm) : PatternPerm :=
  ofPerm (sum_block_size_pos σ α) (inflatePerm σ α)

/-- The size of `σ.inflate α` is the sum of the block sizes `∑ r, (α r).size`. -/
@[simp, grind =] theorem size_inflate (σ : PatternPerm) (α : Fin σ.size → PatternPerm) :
    (σ.inflate α).size = ∑ r : Fin σ.size, (α r).size := by rfl

private lemma val_perm_inflate_apply (σ : PatternPerm) (α : Fin σ.size → PatternPerm)
    (x : Fin (σ.inflate α).size) : ((σ.inflate α).perm x).val =
      inflateValOffset σ α (posBlock σ α x) + ((α (posBlock σ α x)).perm (posInner σ α x)).val :=
  rfl

/-- Strictly increasing position embedding `j ↦ inflatePosOffset σ α r + j.val` of block `r`. -/
def inflateBlockEmb (σ : PatternPerm) (α : Fin σ.size → PatternPerm) (r : Fin σ.size) :
    Fin (α r).size ↪o Fin (σ.inflate α).size :=
  OrderEmbedding.ofStrictMono
    (fun j ↦ ⟨inflatePosOffset σ α r + j.val,
      lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) (inflatePosOffset_add_le_sum σ α r)⟩)
    (fun _ _ hij ↦ Fin.lt_def.mpr (Nat.add_lt_add_left hij _))

@[simp, grind =] theorem val_inflateBlockEmb (σ : PatternPerm) (α : Fin σ.size → PatternPerm)
    (r : Fin σ.size) (j : Fin (α r).size) :
    (inflateBlockEmb σ α r j).val = inflatePosOffset σ α r + j.val := by rfl

/-- Strictly increasing monotonicity of `inflateBlockEmb σ α r`. -/
theorem inflateBlockEmb_strictMono (σ : PatternPerm) (α : Fin σ.size → PatternPerm)
    (r : Fin σ.size) : StrictMono (inflateBlockEmb σ α r) := (inflateBlockEmb σ α r).strictMono

/-- Injectivity of `inflateBlockEmb σ α r`. -/
theorem inflateBlockEmb_injective (σ : PatternPerm) (α : Fin σ.size → PatternPerm)
    (r : Fin σ.size) : Function.Injective (inflateBlockEmb σ α r) :=
  (inflateBlockEmb σ α r).injective

private lemma posSigma_mk (σ : PatternPerm) (α : Fin σ.size → PatternPerm) (r : Fin σ.size)
    (j : Fin (α r).size) :
    (⟨posBlock σ α (inflateBlockEmb σ α r j), posInner σ α (inflateBlockEmb σ α r j)⟩ :
      Σ u : Fin σ.size, Fin (α u).size) = ⟨r, j⟩ := by
  let x : Fin (∑ u : Fin σ.size, (α u).size) := inflateBlockEmb σ α r j
  have hxval : x.val = inflatePosOffset σ α r + j.val := rfl
  let S := Finset.univ.filter fun u : Fin σ.size ↦ inflatePosOffset σ α u ≤ x.val
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  have hr : posBlock σ α x = r := by
    refine le_antisymm ?_ (Finset.le_max' S r
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxval ▸ Nat.le_add_right _ _⟩))
    have hle : inflatePosOffset σ α (posBlock σ α x) ≤ inflatePosOffset σ α r + j.val :=
      hxval ▸ (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    by_contra hlt
    have := inflatePosOffset_add_le_of_lt (α := α) (not_le.mp hlt); have := j.isLt; omega
  have hj : (posInner σ α x).val = j.val := by
    change x.val - inflatePosOffset σ α (posBlock σ α x) = j.val; rw [hxval, hr]; omega
  exact (show ∀ (u : Fin σ.size) (ju : Fin (α u).size), u = r → ju.val = j.val →
    (⟨u, ju⟩ : Σ w, Fin (α w).size) = ⟨r, j⟩ by rintro _ _ rfl h; congr; exact Fin.ext h) _ _ hr hj

/-- Pointwise evaluation of `(σ.inflate α).perm` on the `j`-th position of block `r`. -/
@[simp, grind =] theorem val_perm_inflate_block (σ : PatternPerm) (α : Fin σ.size → PatternPerm)
    (r : Fin σ.size) (j : Fin (α r).size) :
    ((σ.inflate α).perm (inflateBlockEmb σ α r j)).val =
      inflateValOffset σ α r + ((α r).perm j).val := by
  rw [val_perm_inflate_apply]
  have h2 : ∀ (p q : Σ u : Fin σ.size, Fin (α u).size), p = q →
      inflateValOffset σ α p.1 + ((α p.1).perm p.2).val =
        inflateValOffset σ α q.1 + ((α q.1).perm q.2).val := by rintro _ _ rfl; rfl
  exact h2 ⟨_, _⟩ ⟨r, j⟩ (posSigma_mk σ α r j)

private def inflateSigmaEquiv (σ : PatternPerm) (α : Fin σ.size → PatternPerm) :
    (Σ r : Fin σ.size, Fin (α r).size) ≃ Fin (σ.inflate α).size where
  toFun p := inflateBlockEmb σ α p.1 p.2
  invFun x := ⟨posBlock σ α x, posInner σ α x⟩
  left_inv := fun ⟨r, j⟩ ↦ posSigma_mk σ α r j
  right_inv x := by
    let x' : Fin (∑ u : Fin σ.size, (α u).size) := x; obtain ⟨h1, _⟩ := posBlock_spec σ α x'
    exact Fin.ext (by change inflatePosOffset σ α (posBlock σ α x') +
      (x'.val - inflatePosOffset σ α (posBlock σ α x')) = x'.val; omega)

/-- Every index in `Fin (σ.inflate α).size` belongs to a block `inflateBlockEmb σ α r j`. -/
theorem exists_inflateBlockEmb (σ : PatternPerm) (α : Fin σ.size → PatternPerm)
    (x : Fin (σ.inflate α).size) :
    ∃ (r : Fin σ.size) (j : Fin (α r).size), inflateBlockEmb σ α r j = x := by
  obtain ⟨⟨r, j⟩, h⟩ := (inflateSigmaEquiv σ α).surjective x; exact ⟨r, j, h⟩

/-- Lexicographic order comparison of `inflateBlockEmb σ α r i` and `inflateBlockEmb σ α s j`. -/
theorem inflateBlockEmb_lt_iff {σ : PatternPerm} {α : Fin σ.size → PatternPerm}
    {r s : Fin σ.size} {i : Fin (α r).size} {j : Fin (α s).size} :
    inflateBlockEmb σ α r i < inflateBlockEmb σ α s j ↔
      r < s ∨ (∃ h : r = s, i.cast (congrArg (fun u ↦ (α u).size) h) < j) := by
  rcases lt_trichotomy r s with hrs | rfl | hsr
  · refine ⟨fun _ ↦ Or.inl hrs, fun _ ↦ Fin.lt_def.mpr ?_⟩
    rw [val_inflateBlockEmb, val_inflateBlockEmb]
    have := inflatePosOffset_add_le_of_lt (α := α) hrs; have := i.isLt; omega
  · simp only [lt_irrefl, false_or, exists_prop, true_and, Fin.cast_refl]
    exact (inflateBlockEmb σ α r).lt_iff_lt
  · refine ⟨fun hlt ↦ ?_, ?_⟩
    · rw [Fin.lt_def, val_inflateBlockEmb, val_inflateBlockEmb] at hlt
      have := inflatePosOffset_add_le_of_lt (α := α) hsr; have := j.isLt; omega
    · exact fun h ↦ h.elim (fun h1 ↦ absurd h1 (not_lt_of_gt hsr)) fun ⟨h2, _⟩ ↦ absurd h2 hsr.ne'

/-- Joint injectivity of `(r, j) ↦ inflateBlockEmb σ α r j` across blocks. -/
theorem inflateBlockEmb_inj {σ : PatternPerm} {α : Fin σ.size → PatternPerm}
    {r s : Fin σ.size} {i : Fin (α r).size} {j : Fin (α s).size}
    (heq : inflateBlockEmb σ α r i = inflateBlockEmb σ α s j) :
    ∃ h : r = s, i.cast (congrArg (fun u ↦ (α u).size) h) = j := by
  rcases lt_trichotomy r s with hrs | rfl | hsr
  · exact absurd (inflateBlockEmb_lt_iff.mpr (Or.inl hrs)) (by rw [heq]; exact lt_irrefl _)
  · exact ⟨rfl, inflateBlockEmb_injective σ α r heq⟩
  · exact absurd (inflateBlockEmb_lt_iff.mpr (Or.inl hsr)) (by rw [heq]; exact lt_irrefl _)

end CoreInflation

/-! ### 2. Defining properties, uniqueness characterization, special cases, and associativity -/

section InflationProperties

/-- Left endpoint `inflatePosOffset σ α r` of block `r` in `Fin (σ.inflate α).size`. -/
def inflateBlockStart (σ : PatternPerm) (α : Fin σ.size → PatternPerm) (r : Fin σ.size) :
    Fin (σ.inflate α).size := inflateBlockEmb σ α r 0

/-- Definitional unfolding of `PatternPerm.inflateBlockStart`. -/
theorem inflateBlockStart_def (σ : PatternPerm) (α : Fin σ.size → PatternPerm) (r : Fin σ.size) :
    inflateBlockStart σ α r = inflateBlockEmb σ α r 0 := by rfl

@[simp, grind =] theorem val_inflateBlockStart (σ : PatternPerm) (α : Fin σ.size → PatternPerm)
    (r : Fin σ.size) : (inflateBlockStart σ α r).val = inflatePosOffset σ α r := by
  change inflatePosOffset σ α r + 0 = inflatePosOffset σ α r; omega

/-- Right endpoint `inflatePosOffset σ α r + (α r).size - 1` of block `r`. -/
def inflateBlockEnd (σ : PatternPerm) (α : Fin σ.size → PatternPerm) (r : Fin σ.size) :
    Fin (σ.inflate α).size :=
  inflateBlockEmb σ α r ⟨(α r).size - 1, Nat.sub_lt (α r).size_pos Nat.one_pos⟩

/-- Definitional unfolding of `PatternPerm.inflateBlockEnd`. -/
theorem inflateBlockEnd_def (σ : PatternPerm) (α : Fin σ.size → PatternPerm) (r : Fin σ.size) :
    inflateBlockEnd σ α r =
      inflateBlockEmb σ α r ⟨(α r).size - 1, Nat.sub_lt (α r).size_pos Nat.one_pos⟩ := by rfl

@[simp, grind =] theorem val_inflateBlockEnd (σ : PatternPerm) (α : Fin σ.size → PatternPerm)
    (r : Fin σ.size) : (inflateBlockEnd σ α r).val = inflatePosOffset σ α r + (α r).size - 1 := by
  change inflatePosOffset σ α r + ((α r).size - 1) = _; have := (α r).size_pos; omega

/-- Every block start precedes or equals its block end. -/
theorem inflateBlockStart_le_end (σ : PatternPerm) (α : Fin σ.size → PatternPerm)
    (r : Fin σ.size) : inflateBlockStart σ α r ≤ inflateBlockEnd σ α r :=
  (inflateBlockEmb σ α r).monotone (Fin.zero_le _)

/-- The position finset `Finset.Icc (inflateBlockStart σ α r) (inflateBlockEnd σ α r)`. -/
def inflateBlockFinset (σ : PatternPerm) (α : Fin σ.size → PatternPerm) (r : Fin σ.size) :
    Finset (Fin (σ.inflate α).size) := Finset.Icc (inflateBlockStart σ α r) (inflateBlockEnd σ α r)

/-- Definitional unfolding of `PatternPerm.inflateBlockFinset`. -/
theorem inflateBlockFinset_def (σ : PatternPerm) (α : Fin σ.size → PatternPerm) (r : Fin σ.size) :
    inflateBlockFinset σ α r = Finset.Icc (inflateBlockStart σ α r) (inflateBlockEnd σ α r) := by
  rfl

/-- Each block finset `inflateBlockFinset σ α r` is nonempty. -/
theorem inflateBlockFinset_nonempty (σ : PatternPerm) (α : Fin σ.size → PatternPerm)
    (r : Fin σ.size) : (inflateBlockFinset σ α r).Nonempty :=
  ⟨inflateBlockStart σ α r, Finset.left_mem_Icc.mpr (inflateBlockStart_le_end σ α r)⟩

/-- Membership criterion for `inflateBlockFinset σ α r` in `ℕ`. -/
theorem mem_inflateBlockFinset_iff (σ : PatternPerm) (α : Fin σ.size → PatternPerm)
    (r : Fin σ.size) (x : Fin (σ.inflate α).size) :
    x ∈ inflateBlockFinset σ α r ↔
      inflatePosOffset σ α r ≤ x.val ∧ x.val < inflatePosOffset σ α r + (α r).size := by
  rw [inflateBlockFinset_def, Finset.mem_Icc, Fin.le_def, Fin.le_def, val_inflateBlockStart,
    val_inflateBlockEnd]; have := (α r).size_pos; omega

/-- `inflateBlockFinset σ α r` equals the image of `inflateBlockEmb σ α r`. -/
theorem inflateBlockFinset_eq_map_emb (σ : PatternPerm) (α : Fin σ.size → PatternPerm)
    (r : Fin σ.size) :
    inflateBlockFinset σ α r = Finset.univ.map (inflateBlockEmb σ α r).toEmbedding := by
  ext x; rw [mem_inflateBlockFinset_iff, Finset.mem_map]
  simp only [Finset.mem_univ, RelEmbedding.coe_toEmbedding, true_and]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨x.val - inflatePosOffset σ α r, by omega⟩, Fin.ext ?_⟩,
    fun ⟨j, hj⟩ ↦ ?_⟩
  · rw [val_inflateBlockEmb]; simp only; omega
  · subst hj; rw [val_inflateBlockEmb]; have := j.isLt; omega

/-- Defining property (a): every block is a contiguous interval of `σ.inflate α`. -/
theorem isInterval_inflate_block (σ : PatternPerm) (α : Fin σ.size → PatternPerm)
    (r : Fin σ.size) :
    (σ.inflate α).IsInterval (inflateBlockStart σ α r) (inflateBlockEnd σ α r) := by
  rw [isInterval_iff]
  have hval_bound := inflateValOffset_add_le_sum σ α r; have hpos := (α r).size_pos
  let c : Fin (σ.inflate α).size := ⟨inflateValOffset σ α r, by rw [size_inflate]; omega⟩
  let d : Fin (σ.inflate α).size :=
    ⟨inflateValOffset σ α r + (α r).size - 1, by rw [size_inflate]; omega⟩
  refine ⟨inflateBlockStart_le_end σ α r, c, d, Fin.le_def.mpr (by dsimp [c, d]; omega), ?_⟩
  rw [← inflateBlockFinset_def, inflateBlockFinset_eq_map_emb]; ext y
  simp only [Finset.mem_image, Finset.mem_map, Finset.mem_univ, RelEmbedding.coe_toEmbedding,
    true_and, exists_exists_eq_and, Finset.mem_Icc, Fin.le_def, c, d]; constructor
  · rintro ⟨j, rfl⟩; rw [val_perm_inflate_block]; have := ((α r).perm j).isLt; omega
  · rintro ⟨hy1, hy2⟩; let v : Fin (α r).size := ⟨y.val - inflateValOffset σ α r, by omega⟩
    refine ⟨(α r).perm.symm v, Fin.ext ?_⟩
    rw [val_perm_inflate_block, Equiv.apply_symm_apply]; dsimp [v]; omega

/-- Canonical pattern embedding of the `r`-th block `α r` into `σ.inflate α`. -/
def inflateBlockPatternEmb (σ : PatternPerm) (α : Fin σ.size → PatternPerm) (r : Fin σ.size) :
    PatternEmbedding (α r) (σ.inflate α) where
  toOrderEmbedding := inflateBlockEmb σ α r
  orderIso_values := (isOrderIsomorphic_def _ _).mpr fun i j ↦ by
    rw [Fin.lt_def, val_perm_inflate_block, val_perm_inflate_block, Fin.lt_def]; omega

@[simp, grind =] theorem inflateBlockPatternEmb_apply (σ : PatternPerm)
    (α : Fin σ.size → PatternPerm) (r : Fin σ.size) (j : Fin (α r).size) :
    inflateBlockPatternEmb σ α r j = inflateBlockEmb σ α r j := by rfl

@[simp, grind =] theorem img_inflateBlockPatternEmb (σ : PatternPerm)
    (α : Fin σ.size → PatternPerm) (r : Fin σ.size) :
    (inflateBlockPatternEmb σ α r).img = inflateBlockFinset σ α r :=
  (inflateBlockFinset_eq_map_emb σ α r).symm

/-- Defining property (b): restricting `σ.inflate α` to the `r`-th block finset recovers `α r`. -/
@[simp, grind =] theorem subperm_inflateBlockFinset (σ : PatternPerm)
    (α : Fin σ.size → PatternPerm) (r : Fin σ.size)
    (h : (inflateBlockFinset σ α r).Nonempty := inflateBlockFinset_nonempty σ α r) :
    (σ.inflate α).subperm (inflateBlockFinset σ α r) h = α r := by
  have heq : (σ.inflate α).subperm (inflateBlockFinset σ α r) h =
      (σ.inflate α).subperm (inflateBlockPatternEmb σ α r).img
        (inflateBlockPatternEmb σ α r).img_nonempty := by
    congr 1; exact (img_inflateBlockPatternEmb σ α r).symm
  rw [heq, subperm_img_eq]

/-- Every inflating block `α r` embeds as a pattern into `σ.inflate α`. -/
theorem le_inflate_block (σ : PatternPerm) (α : Fin σ.size → PatternPerm) (r : Fin σ.size) :
    α r ≤ σ.inflate α := le_iff_nonempty_embedding.mpr ⟨inflateBlockPatternEmb σ α r⟩

/-- Defining property (c): cross-block value comparisons in `σ.inflate α` agree with `σ`. -/
theorem perm_inflate_block_lt_iff {σ : PatternPerm} {α : Fin σ.size → PatternPerm}
    {r s : Fin σ.size} (hne : r ≠ s) (i : Fin (α r).size) (j : Fin (α s).size) :
    (σ.inflate α).perm (inflateBlockEmb σ α r i) <
      (σ.inflate α).perm (inflateBlockEmb σ α s j) ↔ σ.perm r < σ.perm s := by
  rw [Fin.lt_def, val_perm_inflate_block, val_perm_inflate_block]
  rcases lt_or_gt_of_ne (fun h ↦ hne (σ.perm.injective h)) with hlt | hgt
  · have := inflateValOffset_add_le_of_perm_lt (α := α) hlt
    have := ((α r).perm i).isLt; exact ⟨fun _ ↦ hlt, fun _ ↦ by omega⟩
  · have := inflateValOffset_add_le_of_perm_lt (α := α) hgt; have := ((α s).perm j).isLt
    exact ⟨fun h ↦ absurd h (by omega), fun h ↦ absurd h (not_lt_of_gt hgt)⟩

/-- Defining property (c) in block-finset membership form. -/
theorem perm_inflate_lt_iff_of_mem_block {σ : PatternPerm} {α : Fin σ.size → PatternPerm}
    {r s : Fin σ.size} {x y : Fin (σ.inflate α).size}
    (hx : x ∈ inflateBlockFinset σ α r) (hy : y ∈ inflateBlockFinset σ α s) (hne : r ≠ s) :
    (σ.inflate α).perm x < (σ.inflate α).perm y ↔ σ.perm r < σ.perm s := by
  rw [inflateBlockFinset_eq_map_emb, Finset.mem_map] at hx hy
  rcases hx with ⟨i, _, rfl⟩; rcases hy with ⟨j, _, rfl⟩; exact perm_inflate_block_lt_iff hne i j

/-- Canonical pattern embedding of `σ` into `σ.inflate α` picking the start of each block. -/
def inflateBasePatternEmb (σ : PatternPerm) (α : Fin σ.size → PatternPerm) :
    PatternEmbedding σ (σ.inflate α) where
  toOrderEmbedding := OrderEmbedding.ofStrictMono (inflateBlockStart σ α) fun _ _ hrs ↦
    inflateBlockEmb_lt_iff.mpr (Or.inl hrs)
  orderIso_values := (isOrderIsomorphic_def _ _).mpr fun r s ↦
    if hrs : r = s then by subst hrs; simp else perm_inflate_block_lt_iff hrs 0 0

/-- The base permutation `σ` embeds as a pattern into `σ.inflate α`. -/
theorem le_inflate_base (σ : PatternPerm) (α : Fin σ.size → PatternPerm) : σ ≤ σ.inflate α :=
  le_iff_nonempty_embedding.mpr ⟨inflateBasePatternEmb σ α⟩

/-- Defining property (d) (order form): any `π` whose restriction to each block `r` is
order-isomorphic to `α r` and whose cross-block comparisons follow `σ` equals `σ.inflate α`. -/
theorem eq_inflate_of_block_order {π σ : PatternPerm} {α : Fin σ.size → PatternPerm}
    (hsz : π.size = (σ.inflate α).size)
    (hinner : ∀ (r : Fin σ.size) (i j : Fin (α r).size),
      π.perm ((inflateBlockEmb σ α r i).cast hsz.symm) <
        π.perm ((inflateBlockEmb σ α r j).cast hsz.symm) ↔ (α r).perm i < (α r).perm j)
    (hcross : ∀ {r s : Fin σ.size}, σ.perm r < σ.perm s →
      ∀ (i : Fin (α r).size) (j : Fin (α s).size),
        π.perm ((inflateBlockEmb σ α r i).cast hsz.symm) <
          π.perm ((inflateBlockEmb σ α s j).cast hsz.symm)) : π = σ.inflate α := by
  refine (ofTuple_eq_of_isOrderIsomorphic (σ.inflate α).size_pos (σ.inflate α).perm.injective
    hsz ((isOrderIsomorphic_def _ _).mpr fun x y ↦ ?_)).trans (ofTuple_perm (σ.inflate α))
  obtain ⟨r, i, rfl⟩ := exists_inflateBlockEmb σ α x
  obtain ⟨s, j, rfl⟩ := exists_inflateBlockEmb σ α y
  by_cases hrs : r = s
  · subst hrs; rw [hinner r i j]; exact ((inflateBlockPatternEmb σ α r).perm_apply_lt_iff i j).symm
  · rw [perm_inflate_block_lt_iff hrs i j]
    rcases lt_or_gt_of_ne (fun h ↦ hrs (σ.perm.injective h)) with hlt | hgt
    · exact ⟨fun _ ↦ hlt, fun _ ↦ hcross hlt i j⟩
    · exact ⟨fun h ↦ absurd (hcross hgt j i) (not_lt_of_gt h),
        fun h ↦ absurd h (not_lt_of_gt hgt)⟩

/-- Defining property (d) (subpermutation form): any `π` partitioned into blocks with induced
subpermutations `α r` and relative block order `σ` equals `σ.inflate α`. -/
theorem eq_inflate_of_block_subperm {π σ : PatternPerm} {α : Fin σ.size → PatternPerm}
    (hsz : π.size = (σ.inflate α).size)
    (hsub : ∀ r : Fin σ.size,
      π.subperm
        ((inflateBlockFinset σ α r).map (Fin.castOrderIso hsz.symm).toOrderEmbedding.toEmbedding)
        (inflateBlockFinset_nonempty σ α r).map = α r)
    (hcross : ∀ {r s : Fin σ.size}, σ.perm r < σ.perm s →
      ∀ (i : Fin (α r).size) (j : Fin (α s).size),
        π.perm ((inflateBlockEmb σ α r i).cast hsz.symm) <
          π.perm ((inflateBlockEmb σ α s j).cast hsz.symm)) : π = σ.inflate α := by
  refine eq_inflate_of_block_order hsz (fun r i j ↦ ?_) hcross
  let S : Finset (Fin π.size) :=
    (inflateBlockFinset σ α r).map (Fin.castOrderIso hsz.symm).toOrderEmbedding.toEmbedding
  have hS : S.Nonempty := (inflateBlockFinset_nonempty σ α r).map
  let e : Fin (α r).size ↪o Fin π.size :=
    (inflateBlockEmb σ α r).trans (Fin.castOrderIso hsz.symm).toOrderEmbedding
  have he_mem : ∀ k : Fin (α r).size, e k ∈ S := fun k ↦ by
    dsimp [S, e]; rw [inflateBlockFinset_eq_map_emb]; simp
  have hcard : S.card = (α r).size := by
    dsimp [S]; rw [Finset.card_map, inflateBlockFinset_eq_map_emb, Finset.card_map, Finset.card_fin]
  let e' : Fin S.card ↪o Fin π.size := OrderEmbedding.ofStrictMono
    (fun k ↦ e (k.cast hcard)) (fun _ _ hk ↦ e.strictMono (Fin.lt_def.mpr hk))
  have heq_emb : e' = S.orderEmbOfFin rfl :=
    Finset.orderEmbOfFin_unique' rfl fun k ↦ he_mem (k.cast hcard)
  have henum : ∀ k : Fin (α r).size, enumFinset S (k.cast hcard.symm) = e k := fun k ↦ by
    rw [enumFinset_eq_orderEmbOfFin, ← heq_emb]; exact congrArg e (Fin.ext rfl)
  have h0 : (π.subperm S hS).perm (i.cast hcard.symm) <
      (π.subperm S hS).perm (j.cast hcard.symm) ↔
      π.perm (enumFinset S (i.cast hcard.symm)) < π.perm (enumFinset S (j.cast hcard.symm)) :=
    isOrderIsomorphic_subperm π S hS (i.cast hcard.symm) (j.cast hcard.symm)
  have hiso := by rwa [henum i, henum j] at h0
  obtain ⟨hsz_sub, hval⟩ := ext_iff.mp (hsub r)
  have hi := hval (i.cast hcard.symm); have hj := hval (j.cast hcard.symm)
  have hic : ((i.cast hcard.symm : Fin (π.subperm S hS).size).cast hsz_sub) = i := Fin.ext rfl
  have hjc : ((j.cast hcard.symm : Fin (π.subperm S hS).size).cast hsz_sub) = j := Fin.ext rfl
  rw [hic] at hi; rw [hjc] at hj; exact hiso.symm.trans (by rw [Fin.lt_def, Fin.lt_def, hi, hj])

/-- Complement distributes over block inflation: `(σ.inflate α)ᶜ = σᶜ.inflate (r ↦ (α r)ᶜ)`. -/
theorem complement_inflate (σ : PatternPerm) (α : Fin σ.size → PatternPerm) :
    (σ.inflate α).complement = σ.complement.inflate (fun r ↦ (α r).complement) := by
  have hsz : (σ.inflate α).complement.size =
      (σ.complement.inflate (fun r ↦ (α r).complement)).size := rfl
  have hcast : ∀ (u : Fin σ.size) (k : Fin (α u).size),
      (inflateBlockEmb σ.complement (fun w ↦ (α w).complement) u k).cast hsz.symm =
        inflateBlockEmb σ α u k := fun _ _ ↦ Fin.ext rfl
  refine eq_inflate_of_block_order hsz (fun r i j ↦ ?_) (fun {r s} hrs i j ↦ ?_)
  · let r' : Fin σ.size := r; let i' : Fin (α r').size := i; let j' : Fin (α r').size := j
    change (σ.inflate α).complement.perm
        ((inflateBlockEmb σ.complement (fun w ↦ (α w).complement) r' i').cast hsz.symm) <
      (σ.inflate α).complement.perm
        ((inflateBlockEmb σ.complement (fun w ↦ (α w).complement) r' j').cast hsz.symm) ↔
      (α r').complement.perm i' < (α r').complement.perm j'
    rw [hcast r' i', hcast r' j']
    change ((σ.inflate α).perm (inflateBlockEmb σ α r' i')).rev <
        ((σ.inflate α).perm (inflateBlockEmb σ α r' j')).rev ↔
      ((α r').perm i').rev < ((α r').perm j').rev
    rw [Fin.rev_lt_rev, Fin.rev_lt_rev]
    exact (inflateBlockPatternEmb σ α r').perm_apply_lt_iff j' i'
  · let r' : Fin σ.size := r; let s' : Fin σ.size := s
    let i' : Fin (α r').size := i; let j' : Fin (α s').size := j
    have hrs' : σ.perm s' < σ.perm r' := by
      change (σ.perm r').rev < (σ.perm s').rev at hrs; rwa [Fin.rev_lt_rev] at hrs
    have hne : s' ≠ r' := fun h ↦ lt_irrefl _ (h ▸ hrs')
    change (σ.inflate α).complement.perm
        ((inflateBlockEmb σ.complement (fun w ↦ (α w).complement) r' i').cast hsz.symm) <
      (σ.inflate α).complement.perm
        ((inflateBlockEmb σ.complement (fun w ↦ (α w).complement) s' j').cast hsz.symm)
    rw [hcast r' i', hcast s' j']
    change ((σ.inflate α).perm (inflateBlockEmb σ α r' i')).rev <
      ((σ.inflate α).perm (inflateBlockEmb σ α s' j')).rev
    rw [Fin.rev_lt_rev]; exact (perm_inflate_block_lt_iff hne j' i').mpr hrs'

/-- Inflating `perm1` by a single block `α 0` yields `α 0`. -/
@[simp, grind =] theorem perm1_inflate (α : Fin perm1.size → PatternPerm) :
    perm1.inflate α = α 0 := by
  symm; have hsz : (α 0).size = (perm1.inflate α).size := by
    rw [size_inflate]; exact (Fin.sum_univ_one (fun r : Fin 1 ↦ (α r).size)).symm
  refine eq_inflate_of_block_order hsz (fun r i j ↦ ?_) (fun {r s} hrs ↦ ?_)
  · have hr0 : r = 0 := Fin.ext (by have : r.val < 1 := r.isLt; change r.val = 0; omega)
    subst hr0
    have hcast : ∀ k : Fin (α 0).size, (inflateBlockEmb perm1 α 0 k).cast hsz.symm = k :=
      fun k ↦ by ext; rw [Fin.val_cast, val_inflateBlockEmb, inflatePosOffset_zero, zero_add]
    rw [hcast i, hcast j]
  · have hrs_eq : r = s :=
      Fin.ext (by have : r.val < 1 := r.isLt; have : s.val < 1 := s.isLt; omega)
    exact absurd (hrs_eq ▸ hrs) (lt_irrefl _)

/-- Inflating any permutation `σ` by trivial singleton blocks `perm1` yields `σ`. -/
@[simp, grind =] theorem inflate_perm1 (σ : PatternPerm) : σ.inflate (fun _ ↦ perm1) = σ := by
  symm; have hsz : σ.size = (σ.inflate (fun _ ↦ perm1)).size := by simp [size_inflate]
  have hemb : ∀ (r : Fin σ.size) (i : Fin perm1.size),
      (inflateBlockEmb σ (fun _ ↦ perm1) r i).cast hsz.symm = r := fun r i ↦ by
    ext; rw [Fin.val_cast, val_inflateBlockEmb]
    have hi0 : i.val = 0 := by have : i.val < 1 := i.isLt; omega
    have hoff : inflatePosOffset σ (fun _ ↦ perm1) r = r.val := by
      rw [inflatePosOffset_def]; simp only [size_perm1, Finset.sum_const, smul_eq_mul, mul_one]
      rw [← Fin.card_Iio r]; congr 1; ext u; simp
    rw [hoff, hi0, add_zero]
  refine eq_inflate_of_block_order hsz (fun r i j ↦ ?_) (fun {r s} hrs i j ↦ ?_)
  · have hij : i = j := Fin.ext (by have : i.val < 1 := i.isLt; have : j.val < 1 := j.isLt; omega)
    subst hij; simp only [lt_irrefl]
  · rwa [hemb r i, hemb s j]

/-- Inflating `12` by `(α 0, α 1)` equals the direct sum `α 0 ⊕ α 1`. -/
theorem perm12_inflate (α : Fin perm12.size → PatternPerm) :
    perm12.inflate α = (α 0).directSum (α 1) := by
  have hsz : (perm12.inflate α).size = ((α 0).directSum (α 1)).size := by
    rw [size_inflate, size_directSum]; exact Fin.sum_univ_two (fun r : Fin 2 ↦ (α r).size)
  have h01_lt : (0 : Fin perm12.size).val + 1 < perm12.size := by decide
  have hoff1 : inflatePosOffset perm12 α 1 = (α 0).size := by
    have h1 := inflatePosOffset_succ perm12 α 0 h01_lt
    rw [inflatePosOffset_zero, zero_add] at h1; exact h1
  have hvoff : ∀ r : Fin perm12.size, inflateValOffset perm12 α r = inflatePosOffset perm12 α r :=
    fun r ↦ by rw [inflateValOffset_def, inflatePosOffset_def]; rfl
  refine eq_of_size_eq hsz fun x ↦ ?_
  obtain ⟨r, j, rfl⟩ := exists_inflateBlockEmb perm12 α x
  have hr : r = 0 ∨ r = 1 := by
    have : r.val < 2 := r.isLt; exact (by omega : r.val = 0 ∨ r.val = 1).imp Fin.ext Fin.ext
  rcases hr with rfl | rfl
  · have hx : (inflateBlockEmb perm12 α 0 j).cast hsz = Fin.castAdd (α 1).size j :=
      Fin.ext (by rw [Fin.val_cast, val_inflateBlockEmb, inflatePosOffset_zero, zero_add]; rfl)
    rw [val_perm_inflate_block, hvoff, inflatePosOffset_zero, zero_add, hx,
      perm_directSum_castAdd]; rfl
  · have hx : (inflateBlockEmb perm12 α 1 j).cast hsz = Fin.natAdd (α 0).size j :=
      Fin.ext (by rw [Fin.val_cast, val_inflateBlockEmb, hoff1]; rfl)
    rw [val_perm_inflate_block, hvoff, hoff1, hx, perm_directSum_natAdd]; rfl

/-- Inflating `21` by `(α 0, α 1)` equals the skew sum `α 0 ⊖ α 1`. -/
theorem perm21_inflate (α : Fin perm21.size → PatternPerm) :
    perm21.inflate α = (α 0).skewSum (α 1) := by
  have hc : (perm21.inflate α).complement = ((α 0).skewSum (α 1)).complement := by
    rw [complement_inflate, complement_skewSum]
    have hcongr : ∀ (τ : PatternPerm) (h : τ = perm12) (γ : Fin τ.size → PatternPerm),
        τ.inflate γ = (γ ⟨0, τ.size_pos⟩).directSum (γ ⟨1, by rw [h]; decide⟩) := by
      rintro τ rfl γ; exact perm12_inflate γ
    exact hcongr perm21.complement complement_perm21 (fun r ↦ (α r).complement)
  rw [← complement_complement (perm21.inflate α), hc, complement_complement]

/-- `σ` is an *inflation quotient* of `π` if `π = σ.inflate α` for some blocks `α`. -/
def IsQuotient (σ π : PatternPerm) : Prop := ∃ α : Fin σ.size → PatternPerm, π = σ.inflate α

/-- Definitional unfolding of `PatternPerm.IsQuotient`. -/
theorem isQuotient_def (σ π : PatternPerm) :
    σ.IsQuotient π ↔ ∃ α : Fin σ.size → PatternPerm, π = σ.inflate α := by rfl

@[simp, grind =] theorem isQuotient_iff (σ π : PatternPerm) :
    σ.IsQuotient π ↔ ∃ α : Fin σ.size → PatternPerm, π = σ.inflate α := by rfl

/-- Every permutation is an inflation quotient of itself via trivial `perm1` blocks. -/
theorem isQuotient_refl (σ : PatternPerm) : σ.IsQuotient σ :=
  ⟨fun _ ↦ perm1, (inflate_perm1 σ).symm⟩

/-- Every inflation quotient `σ` of `π` embeds as a pattern `σ ≤ π`. -/
theorem IsQuotient.le {σ π : PatternPerm} (h : σ.IsQuotient π) : σ ≤ π := by
  rcases h with ⟨α, rfl⟩; exact le_inflate_base σ α

/-- Associativity of nested block inflation: inflating `σ.inflate γ` by `β` equals inflating `σ`
by `r ↦ (γ r).inflate (fun j ↦ β (inflateBlockEmb σ γ r j))`. -/
theorem inflate_assoc (σ : PatternPerm) (γ : Fin σ.size → PatternPerm)
    (β : Fin (σ.inflate γ).size → PatternPerm) : (σ.inflate γ).inflate β =
      σ.inflate (fun r ↦ (γ r).inflate (fun j ↦ β (inflateBlockEmb σ γ r j))) := by
  let δ : Fin σ.size → PatternPerm := fun r ↦ (γ r).inflate (fun j ↦ β (inflateBlockEmb σ γ r j))
  have hsum_eq : ∀ F : Fin (σ.inflate γ).size → ℕ, ∑ w, F w =
      ∑ r : Fin σ.size, ∑ j : Fin (γ r).size, F (inflateBlockEmb σ γ r j) := fun F ↦ by
    rw [← Fintype.sum_equiv (inflateSigmaEquiv σ γ) _ F (fun _ ↦ rfl), Fintype.sum_sigma]; rfl
  have hsz : ((σ.inflate γ).inflate β).size = (σ.inflate δ).size := by
    simp only [size_inflate, δ]; exact hsum_eq (fun w ↦ (β w).size)
  have hpos_eq : ∀ (r : Fin σ.size) (j : Fin (γ r).size)
      (k : Fin (β (inflateBlockEmb σ γ r j)).size),
      (inflateBlockEmb σ δ r
        (inflateBlockEmb (γ r) (fun j' ↦ β (inflateBlockEmb σ γ r j')) j k)).cast hsz.symm =
        inflateBlockEmb (σ.inflate γ) β (inflateBlockEmb σ γ r j) k := fun r j k ↦ by
    apply Fin.ext; rw [Fin.val_cast, val_inflateBlockEmb, val_inflateBlockEmb, val_inflateBlockEmb]
    suffices hoff : inflatePosOffset σ δ r +
        inflatePosOffset (γ r) (fun j' ↦ β (inflateBlockEmb σ γ r j')) j =
        inflatePosOffset (σ.inflate γ) β (inflateBlockEmb σ γ r j) by omega
    rw [inflatePosOffset_def, inflatePosOffset_def, inflatePosOffset_def,
      Finset.sum_filter (p := fun w ↦ w < inflateBlockEmb σ γ r j), hsum_eq]
    have hsplit : ∀ u : Fin σ.size,
        (∑ j' : Fin (γ u).size, if inflateBlockEmb σ γ u j' < inflateBlockEmb σ γ r j
          then (β (inflateBlockEmb σ γ u j')).size else 0) = (if u < r then (δ u).size else 0) +
          (if u = r then ∑ j' : Fin (γ r).size with j' < j, (β (inflateBlockEmb σ γ r j')).size
          else 0) := fun u ↦ by
      rcases lt_trichotomy u r with hur | hur_eq | hru
      · have htrue : ∀ j' : Fin (γ u).size,
            inflateBlockEmb σ γ u j' < inflateBlockEmb σ γ r j :=
          fun _ ↦ inflateBlockEmb_lt_iff.mpr (Or.inl hur)
        simp only [hur, hur.ne, ↓reduceIte, add_zero, htrue, δ, size_inflate]
      · subst hur_eq; simp only [lt_irrefl, ↓reduceIte, zero_add, Finset.sum_filter]
        exact Finset.sum_congr rfl fun j' _ ↦ by simp only [(inflateBlockEmb σ γ u).lt_iff_lt]
      · have hfalse : ∀ j' : Fin (γ u).size,
            ¬ inflateBlockEmb σ γ u j' < inflateBlockEmb σ γ r j :=
          fun _ hlt ↦ lt_asymm hlt (inflateBlockEmb_lt_iff.mpr (Or.inl hru))
        simp only [not_lt_of_gt hru, hru.ne', ↓reduceIte, add_zero, hfalse, Finset.sum_const_zero]
    simp_rw [hsplit]; rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_ite_eq']; simp
  refine eq_inflate_of_block_order hsz (fun r i₁ i₂ ↦ ?_) (fun {r s} hrs i₁ i₂ ↦ ?_)
  · obtain ⟨j₁, k₁, rfl⟩ := exists_inflateBlockEmb (γ r) (fun j' ↦ β (inflateBlockEmb σ γ r j')) i₁
    obtain ⟨j₂, k₂, rfl⟩ := exists_inflateBlockEmb (γ r) (fun j' ↦ β (inflateBlockEmb σ γ r j')) i₂
    rw [hpos_eq r j₁ k₁, hpos_eq r j₂ k₂]; by_cases hj : j₁ = j₂
    · subst hj
      exact ((inflateBlockPatternEmb (σ.inflate γ) β (inflateBlockEmb σ γ r j₁)).perm_apply_lt_iff
        k₁ k₂).trans ((inflateBlockPatternEmb (γ r)
          (fun j' ↦ β (inflateBlockEmb σ γ r j')) j₁).perm_apply_lt_iff k₁ k₂).symm
    · have hemb_ne : inflateBlockEmb σ γ r j₁ ≠ inflateBlockEmb σ γ r j₂ :=
        fun h ↦ hj (inflateBlockEmb_injective σ γ r h)
      exact (perm_inflate_block_lt_iff (σ := σ.inflate γ) (α := β) hemb_ne k₁ k₂).trans
        (((inflateBlockPatternEmb σ γ r).perm_apply_lt_iff j₁ j₂).trans (perm_inflate_block_lt_iff
          (σ := γ r) (α := fun j' ↦ β (inflateBlockEmb σ γ r j')) hj k₁ k₂).symm)
  · obtain ⟨j₁, k₁, rfl⟩ := exists_inflateBlockEmb (γ r) (fun j' ↦ β (inflateBlockEmb σ γ r j')) i₁
    obtain ⟨j₂, k₂, rfl⟩ := exists_inflateBlockEmb (γ s) (fun j' ↦ β (inflateBlockEmb σ γ s j')) i₂
    rw [hpos_eq r j₁ k₁, hpos_eq s j₂ k₂]
    have hrs_ne : r ≠ s := fun h ↦ lt_irrefl _ (h ▸ hrs)
    have hemb_ne : inflateBlockEmb σ γ r j₁ ≠ inflateBlockEmb σ γ s j₂ :=
      fun h ↦ hrs_ne (inflateBlockEmb_inj h).1
    rw [perm_inflate_block_lt_iff (α := β) hemb_ne k₁ k₂]
    exact (perm_inflate_block_lt_iff (α := γ) hrs_ne j₁ j₂).mpr hrs

/-- Single-interval contraction: if `(a, b)` is an interval of `π`, contracting `[a, b]` expresses
`π` as an inflation `π'.inflate β` where `π'.size = π.size - (b.val - a.val)`. -/
theorem exists_inflate_of_isInterval {π : PatternPerm} {a b : Fin π.size} (hab : π.IsInterval a b) :
    ∃ (π' : PatternPerm) (β : Fin π'.size → PatternPerm),
      π'.size = π.size - (b.val - a.val) ∧ π = π'.inflate β := by
  have hab_le : a.val ≤ b.val := hab.le; have hb_lt : b.val < π.size := b.isLt
  let q := π.size - (b.val - a.val); have hq : 0 < q := by omega
  let rep : Fin q → Fin π.size := fun u ↦
    if u.val ≤ a.val then ⟨u.val, by omega⟩ else ⟨u.val + (b.val - a.val), by omega⟩
  have hrep_mono : StrictMono rep := fun u v huv ↦ by
    have : u.val < v.val := huv; dsimp [rep]; split_ifs <;> exact Fin.lt_def.mpr (by simp; omega)
  let π' : PatternPerm := ofTuple hq (fun u ↦ π.perm (rep u))
    (π.perm.injective.comp hrep_mono.injective)
  have hπ'_sz : π'.size = q := rfl
  have hIcc_ne : (Finset.Icc a b).Nonempty := ⟨a, Finset.left_mem_Icc.mpr hab.le⟩
  let a' : Fin π'.size := ⟨a.val, by rw [hπ'_sz]; omega⟩
  let β : Fin π'.size → PatternPerm := fun u ↦
    if u = a' then π.subperm (Finset.Icc a b) hIcc_ne else perm1
  have hcard_Icc : (Finset.Icc a b).card = b.val + 1 - a.val := by
    have h := card_image_Icc_of_isInterval hab
    rwa [Finset.card_image_of_injective _ π.perm.injective] at h
  have hβ_sz : ∀ u : Fin π'.size, (β u).size = 1 + (if u = a' then b.val - a.val else 0) :=
    fun u ↦ if h : u = a' then by simp [β, h, hcard_Icc]; omega else by simp [β, h]
  have hsz : π.size = (π'.inflate β).size := by
    rw [size_inflate]; simp_rw [hβ_sz]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one,
      Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]; omega
  have hoff : ∀ u : Fin π'.size, inflatePosOffset π' β u =
      if u.val ≤ a.val then u.val else u.val + (b.val - a.val) := fun u ↦ by
    rw [inflatePosOffset_def]; simp_rw [hβ_sz]
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_ite_eq']
    have hcard : (Finset.univ.filter (fun w : Fin π'.size ↦ w < u)).card = u.val := by
      rw [← Fin.card_Iio u]; congr 1; ext w; simp
    rw [hcard]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, a']
    split_ifs <;> omega
  refine ⟨π', β, rfl, eq_inflate_of_block_order hsz (fun u i j ↦ ?_) (fun {u v} huv i j ↦ ?_)⟩
  · by_cases hua : u = a'
    · subst hua; have hβa : β a' = π.subperm (Finset.Icc a b) hIcc_ne := by simp [β]
      have hsz_a : (β a').size = (Finset.Icc a b).card := by rw [hβa, size_subperm]
      let e : Fin (Finset.Icc a b).card ↪o Fin π.size := OrderEmbedding.ofStrictMono
        (fun z ↦ ⟨a.val + z.val, by have := z.isLt; omega⟩)
        (fun _ _ hz ↦ Fin.lt_def.mpr (Nat.add_lt_add_left hz _))
      have he_eq : e = (Finset.Icc a b).orderEmbOfFin rfl := Finset.orderEmbOfFin_unique' rfl
        fun z ↦ Finset.mem_Icc.mpr ⟨Fin.le_def.mpr (Nat.le_add_right _ _),
          Fin.le_def.mpr (by change a.val + z.val ≤ b.val; have := z.isLt; omega)⟩
      have hpos : ∀ k : Fin (β a').size, (inflateBlockEmb π' β a' k).cast hsz.symm =
          enumFinset (Finset.Icc a b) (k.cast hsz_a) := fun k ↦ by
        ext; rw [Fin.val_cast, val_inflateBlockEmb, hoff a']
        simp only [a', le_rfl, ↓reduceIte, enumFinset_eq_orderEmbOfFin, ← he_eq]; rfl
      rw [hpos i, hpos j]; obtain ⟨_, hval_eq⟩ := ext_iff.mp hβa
      exact (isOrderIsomorphic_subperm π (Finset.Icc a b) hIcc_ne (i.cast hsz_a)
        (j.cast hsz_a)).symm.trans (by rw [Fin.lt_def, Fin.lt_def, ← hval_eq i, ← hval_eq j])
    · have hi : i.val < 1 + (if u = a' then b.val - a.val else 0) := hβ_sz u ▸ i.isLt
      have hj : j.val < 1 + (if u = a' then b.val - a.val else 0) := hβ_sz u ▸ j.isLt
      simp only [hua, ↓reduceIte, add_zero] at hi hj
      have hij : i = j := Fin.ext (by omega); subst hij; simp
  · have huv_rep : π.perm (rep u) < π.perm (rep v) := (isOrderIsomorphic_ofTuple hq _ _ u v).mp huv
    have huv_ne : u ≠ v := fun h ↦ lt_irrefl _ (h ▸ huv)
    rcases (isInterval_iff π a b).mp hab with ⟨_, c, d, _, himg⟩
    have hmem_iff : ∀ x : Fin π.size, x ∈ Finset.Icc a b ↔ π.perm x ∈ Finset.Icc c d := fun x ↦
      ⟨fun hx ↦ himg ▸ Finset.mem_image_of_mem π.perm hx, fun hx ↦ by
        rw [← himg] at hx; rcases Finset.mem_image.mp hx with ⟨y, hy, hyx⟩
        exact π.perm.injective hyx ▸ hy⟩
    have hnot_a : ∀ (w : Fin π'.size), w ≠ a' → ∀ (k : Fin (β w).size),
        (inflateBlockEmb π' β w k).cast hsz.symm = rep w ∧ rep w ∉ Finset.Icc a b :=
      fun w hw k ↦ by
        have hk : k.val < 1 + (if w = a' then b.val - a.val else 0) := hβ_sz w ▸ k.isLt
        simp only [hw, ↓reduceIte, add_zero] at hk; have hk0 : k.val = 0 := by omega
        refine ⟨Fin.ext (by rw [Fin.val_cast, val_inflateBlockEmb, hoff w, hk0, add_zero]
                            dsimp [rep]; split_ifs <;> rfl), ?_⟩
        have hwa : w.val ≠ a.val := fun h ↦ hw (Fin.ext h)
        simp only [Finset.mem_Icc, Fin.le_def, rep]; split_ifs <;> simp only <;> omega
    have hmem_a : ∀ k : Fin (β a').size,
        (inflateBlockEmb π' β a' k).cast hsz.symm ∈ Finset.Icc a b := fun k ↦ by
      have hk : k.val < 1 + (if a' = a' then b.val - a.val else 0) := hβ_sz a' ▸ k.isLt
      simp only [↓reduceIte] at hk
      rw [Finset.mem_Icc, Fin.le_def, Fin.le_def, Fin.val_cast, val_inflateBlockEmb, hoff a']
      simp only [a', le_rfl, ↓reduceIte]; omega
    have ha_cd := Finset.mem_Icc.mp ((hmem_iff a).mp (Finset.left_mem_Icc.mpr hab.le))
    have hrep_a' : rep a' = a := Fin.ext (by simp [rep, a'])
    by_cases hua : u = a'
    · subst hua; rw [hrep_a'] at huv_rep; obtain ⟨hv_eq, hv_not⟩ := hnot_a v huv_ne.symm j
      have hu_cd := Finset.mem_Icc.mp ((hmem_iff _).mp (hmem_a i))
      have hv_not_cd : π.perm (rep v) ∉ Finset.Icc c d := mt (hmem_iff _).mpr hv_not
      rw [hv_eq]; refine lt_of_le_of_lt hu_cd.2 ?_; by_contra hle
      exact hv_not_cd (Finset.mem_Icc.mpr ⟨ha_cd.1.trans huv_rep.le, not_lt.mp hle⟩)
    · by_cases hva : v = a'
      · subst hva; rw [hrep_a'] at huv_rep; obtain ⟨hu_eq, hu_not⟩ := hnot_a u hua i
        have hv_cd := Finset.mem_Icc.mp ((hmem_iff _).mp (hmem_a j))
        have hu_not_cd : π.perm (rep u) ∉ Finset.Icc c d := mt (hmem_iff _).mpr hu_not
        rw [hu_eq]; refine lt_of_lt_of_le ?_ hv_cd.1; by_contra hge
        exact hu_not_cd (Finset.mem_Icc.mpr ⟨not_lt.mp hge, huv_rep.le.trans ha_cd.2⟩)
      · rwa [(hnot_a u hua i).1, (hnot_a v hva j).1]
end InflationProperties

/-! ### 3. Block-span projection and confinement of proper intervals -/
section IntervalConfinement

/-- Block-span projection: if the contiguous union of blocks `p` through `q` (`p ≤ q`) is an
interval of `σ.inflate α`, then `(p, q)` is an interval of `σ`. -/
theorem isInterval_of_inflate_block_span {σ : PatternPerm} {α : Fin σ.size → PatternPerm}
    {p q : Fin σ.size} (hpq : p ≤ q)
    (hint : (σ.inflate α).IsInterval (inflateBlockStart σ α p) (inflateBlockEnd σ α q)) :
    σ.IsInterval p q := by
  rcases (isInterval_iff (σ.inflate α) _ _).mp hint with ⟨_, C, D, _, himg⟩
  have hmem_span : ∀ u : Fin σ.size, p ≤ u ∧ u ≤ q ↔
      (σ.inflate α).perm (inflateBlockStart σ α u) ∈ Finset.Icc C D := fun u ↦ by
    rw [← himg]
    have hbij : (σ.inflate α).perm (inflateBlockStart σ α u) ∈
        (Finset.Icc (inflateBlockStart σ α p) (inflateBlockEnd σ α q)).image (σ.inflate α).perm ↔
        inflateBlockStart σ α u ∈ Finset.Icc (inflateBlockStart σ α p) (inflateBlockEnd σ α q) :=
      ⟨fun h ↦ by rcases Finset.mem_image.mp h with ⟨y, hy, hyx⟩
                  exact (σ.inflate α).perm.injective hyx ▸ hy, Finset.mem_image_of_mem _⟩
    rw [hbij, Finset.mem_Icc]; refine ⟨fun ⟨hpu, huq⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
    · exact (eq_or_lt_of_le hpu).elim (fun h ↦ h ▸ le_rfl)
        (fun hlt ↦ (inflateBlockEmb_lt_iff.mpr (Or.inl hlt)).le)
    · exact (inflateBlockStart_le_end σ α u).trans ((eq_or_lt_of_le huq).elim (fun h ↦ h ▸ le_rfl)
        (fun hlt ↦ (inflateBlockEmb_lt_iff.mpr (Or.inl hlt)).le))
    · by_contra hlt; exact not_lt_of_ge h1 (inflateBlockEmb_lt_iff.mpr (Or.inl (not_le.mp hlt)))
    · by_contra hgt; exact not_lt_of_ge h2 (inflateBlockEmb_lt_iff.mpr (Or.inl (not_le.mp hgt)))
  let S := (Finset.Icc p q).image σ.perm
  have hS : S.Nonempty := ⟨σ.perm p, Finset.mem_image_of_mem σ.perm (Finset.left_mem_Icc.mpr hpq)⟩
  rw [isInterval_iff]; refine ⟨hpq, S.min' hS, S.max' hS, Finset.min'_le S _ (Finset.max'_mem S hS),
    ?_⟩; ext v; simp only [Finset.mem_Icc]
  refine ⟨fun hv ↦ ⟨Finset.min'_le S v hv, Finset.le_max' S v hv⟩, fun ⟨hc, hd⟩ ↦ ?_⟩
  rcases Finset.mem_image.mp (Finset.min'_mem S hS) with ⟨u₁, hu₁, hu₁_eq⟩
  rcases Finset.mem_image.mp (Finset.max'_mem S hS) with ⟨u₂, hu₂, hu₂_eq⟩
  let w := σ.perm.symm v; have hwv : σ.perm w = v := σ.perm.apply_symm_apply v
  suffices hw_mem : p ≤ w ∧ w ≤ q from
    hwv ▸ Finset.mem_image_of_mem σ.perm (Finset.mem_Icc.mpr hw_mem)
  by_cases hw1 : w = u₁; · (subst hw1; exact Finset.mem_Icc.mp hu₁)
  by_cases hw2 : w = u₂; · (subst hw2; exact Finset.mem_Icc.mp hu₂)
  have hp1 := (perm_inflate_block_lt_iff (α := α) (Ne.symm hw1) 0 0).mpr
    (lt_of_le_of_ne (hu₁_eq ▸ hwv ▸ hc) fun h ↦ hw1 (σ.perm.injective h.symm))
  have hp2 := (perm_inflate_block_lt_iff (α := α) hw2 0 0).mpr
    (lt_of_le_of_ne (hu₂_eq ▸ hwv ▸ hd) fun h ↦ hw2 (σ.perm.injective h))
  have hCu₁ := Finset.mem_Icc.mp ((hmem_span u₁).mp (Finset.mem_Icc.mp hu₁))
  have hDu₂ := Finset.mem_Icc.mp ((hmem_span u₂).mp (Finset.mem_Icc.mp hu₂))
  exact (hmem_span w).mpr (Finset.mem_Icc.mpr ⟨hCu₁.1.trans hp1.le, hp2.le.trans hDu₂.2⟩)

/-- Confinement of proper intervals: if `σ` is simple with `4 ≤ σ.size`, every proper interval
`(a, b)` of `σ.inflate α` lies inside a single block `inflateBlockFinset σ α r`. -/
theorem interval_subset_block_of_isSimplePerm_of_four_le {σ : PatternPerm}
    {α : Fin σ.size → PatternPerm} (hσ : σ.IsSimplePerm) (h4 : 4 ≤ σ.size)
    {a b : Fin (σ.inflate α).size} (hab : (σ.inflate α).IsInterval a b)
    (hprop : ¬ (a.val = 0 ∧ b.val + 1 = (σ.inflate α).size)) :
    ∃ r : Fin σ.size, a ∈ inflateBlockFinset σ α r ∧ b ∈ inflateBlockFinset σ α r := by
  obtain ⟨r₀, i₀, rfl⟩ := exists_inflateBlockEmb σ α a
  obtain ⟨r₁, i₁, rfl⟩ := exists_inflateBlockEmb σ α b
  have ha_mem : inflateBlockEmb σ α r₀ i₀ ∈ inflateBlockFinset σ α r₀ := by
    rw [inflateBlockFinset_eq_map_emb]; simp
  have hb_mem : inflateBlockEmb σ α r₁ i₁ ∈ inflateBlockFinset σ α r₁ := by
    rw [inflateBlockFinset_eq_map_emb]; simp
  have hr₀_le : r₀ ≤ r₁ := by
    by_contra hgt; exact not_lt_of_ge hab.le (inflateBlockEmb_lt_iff.mpr (Or.inl (not_le.mp hgt)))
  rcases eq_or_lt_of_le hr₀_le with rfl | hrlt; · exact ⟨r₀, ha_mem, hb_mem⟩
  exfalso; set a' := inflateBlockEmb σ α r₀ i₀; set b' := inflateBlockEmb σ α r₁ i₁
  have hL₀a := (Finset.mem_Icc.mp ha_mem).1; have haR₀ := (Finset.mem_Icc.mp ha_mem).2
  have hL₁b := (Finset.mem_Icc.mp hb_mem).1; have hbR₁ := (Finset.mem_Icc.mp hb_mem).2
  have hR₀L₁ : inflateBlockEnd σ α r₀ < inflateBlockStart σ α r₁ :=
    inflateBlockEmb_lt_iff.mpr (Or.inl hrlt)
  have hR₀b : inflateBlockEnd σ α r₀ < b' := lt_of_lt_of_le hR₀L₁ hL₁b
  have hu₁ : (σ.inflate α).IsInterval (inflateBlockStart σ α r₀) b' := by
    have h := (isInterval_inflate_block σ α r₀).union hab
      (by rw [max_eq_right hL₀a, min_eq_left hR₀b.le]; exact haR₀)
    rwa [min_eq_left hL₀a, max_eq_right hR₀b.le] at h
  have hu₂ : (σ.inflate α).IsInterval (inflateBlockStart σ α r₀) (inflateBlockEnd σ α r₁) := by
    have hL₀L₁ := lt_of_le_of_lt (inflateBlockStart_le_end σ α r₀) hR₀L₁
    have h := hu₁.union (isInterval_inflate_block σ α r₁)
      (by rw [max_eq_right hL₀L₁.le, min_eq_left hbR₁]; exact hL₁b)
    rwa [min_eq_left hL₀L₁.le, max_eq_right hbR₁] at h
  rcases (isSimplePerm_iff σ).mp hσ r₀ r₁ (isInterval_of_inflate_block_span hrlt.le hu₂) with
    heq | ⟨hr₀_zero, hr₁_last⟩; · exact hrlt.ne heq
  have hr₀_eq : r₀ = 0 := Fin.ext hr₀_zero
  have hr₁_eq : r₁ = ⟨σ.size - 1, by omega⟩ := Fin.ext (by simp only; omega)
  have hL₀_val : (inflateBlockStart σ α r₀).val = 0 := by
    rw [val_inflateBlockStart, hr₀_eq, inflatePosOffset_zero]
  have hR₁_val : (inflateBlockEnd σ α r₁).val + 1 = (σ.inflate α).size := by
    rw [val_inflateBlockEnd, hr₁_eq, size_inflate]; have := inflatePosOffset_last_add σ α
    have := (α ⟨σ.size - 1, Nat.sub_lt σ.size_pos Nat.one_pos⟩).size_pos; omega
  by_cases ha0 : 0 < a'.val
  · have hsdiff := (isInterval_inflate_block σ α r₀).sdiff_right hab
      (Fin.lt_def.mpr (by omega)) haR₀ hR₀b
    let r_one : Fin σ.size := ⟨1, by omega⟩
    have hsucc_eq : (⟨(inflateBlockEnd σ α r₀).val + 1,
        lt_of_le_of_lt hR₀b b'.isLt⟩ : Fin (σ.inflate α).size) = inflateBlockStart σ α r_one := by
      ext; simp only [val_inflateBlockEnd, val_inflateBlockStart]
      have h1 := inflatePosOffset_succ σ α r₀ (by omega)
      have hr1 : (⟨r₀.val + 1, by omega⟩ : Fin σ.size) = r_one := Fin.ext (by dsimp [r_one]; omega)
      rw [hr1] at h1; have := (α r₀).size_pos; omega
    rw [hsucc_eq] at hsdiff; have h1_lt : r_one < r₁ := Fin.lt_def.mpr (by dsimp [r_one]; omega)
    have hL₁_lt : inflateBlockStart σ α r_one < inflateBlockStart σ α r₁ :=
      inflateBlockEmb_lt_iff.mpr (Or.inl h1_lt)
    have hu_one : (σ.inflate α).IsInterval (inflateBlockStart σ α r_one)
        (inflateBlockEnd σ α r₁) := by
      have h := hsdiff.union (isInterval_inflate_block σ α r₁)
        (by rw [max_eq_right hL₁_lt.le, min_eq_left hbR₁]; exact hL₁b)
      rwa [min_eq_left hL₁_lt.le, max_eq_right hbR₁] at h
    exact ((isSimplePerm_iff σ).mp hσ r_one r₁
      (isInterval_of_inflate_block_span h1_lt.le hu_one)).elim h1_lt.ne (by simp [r_one])
  · have hb_lt_R₁ : b' < inflateBlockEnd σ α r₁ := by
      have hb_ne : b'.val + 1 ≠ (σ.inflate α).size := fun h ↦ hprop ⟨by omega, h⟩
      have : b'.val ≤ (inflateBlockEnd σ α r₁).val := hbR₁; exact Fin.lt_def.mpr (by omega)
    have hsdiff := hab.sdiff_left (isInterval_inflate_block σ α r₁)
      (lt_of_le_of_lt haR₀ hR₀L₁) hL₁b hb_lt_R₁
    let r_pen : Fin σ.size := ⟨σ.size - 2, by omega⟩
    have hpred_eq : (⟨(inflateBlockStart σ α r₁).val - 1, by omega⟩ : Fin (σ.inflate α).size) =
        inflateBlockEnd σ α r_pen := by
      ext; simp only [val_inflateBlockStart, val_inflateBlockEnd]
      have h1 := inflatePosOffset_succ σ α r_pen (by dsimp [r_pen]; omega)
      have hr₁' : (⟨r_pen.val + 1, by dsimp [r_pen]; omega⟩ : Fin σ.size) = r₁ :=
        Fin.ext (by dsimp [r_pen]; omega)
      rw [hr₁'] at h1; have := (α r_pen).size_pos; omega
    rw [hpred_eq] at hsdiff; have hr₀_lt : r₀ < r_pen := Fin.lt_def.mpr (by dsimp [r_pen]; omega)
    have hR₀_lt : inflateBlockEnd σ α r₀ < inflateBlockEnd σ α r_pen :=
      inflateBlockEmb_lt_iff.mpr (Or.inl hr₀_lt)
    have hu_pen : (σ.inflate α).IsInterval (inflateBlockStart σ α r₀)
        (inflateBlockEnd σ α r_pen) := by
      have h := (isInterval_inflate_block σ α r₀).union hsdiff
        (by rw [max_eq_right hL₀a, min_eq_left hR₀_lt.le]; exact haR₀)
      rwa [min_eq_left hL₀a, max_eq_right hR₀_lt.le] at h
    exact ((isSimplePerm_iff σ).mp hσ r₀ r_pen
      (isInterval_of_inflate_block_span hr₀_lt.le hu_pen)).elim hr₀_lt.ne
      (fun ⟨_, hlast⟩ ↦ by dsimp [r_pen] at hlast; omega)

/-- If `σ` is simple with `4 ≤ σ.size`, then `σ.inflate α` is sum irreducible. -/
theorem isSumIrreducible_inflate_of_isSimplePerm_of_four_le {σ : PatternPerm}
    (hσ : σ.IsSimplePerm) (h4 : 4 ≤ σ.size) (α : Fin σ.size → PatternPerm) :
    (σ.inflate α).IsSumIrreducible := by
  rw [isSumIrreducible_iff]; intro hsum
  rcases (isSumReducible_iff_exists_cut (σ.inflate α)).mp hsum with ⟨k, hk0, hkn, hcut⟩
  have hpref : (Finset.Icc (0 : Fin (σ.inflate α).size) ⟨k - 1, by omega⟩).image
      (σ.inflate α).perm = Finset.Icc 0 ⟨k - 1, by omega⟩ := by
    refine Finset.eq_of_subset_of_card_le (fun v hv ↦ ?_)
      (by rw [Finset.card_image_of_injective _ (σ.inflate α).perm.injective])
    rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
    have hi_le : i.val ≤ k - 1 := (Finset.mem_Icc.mp hi).2
    exact Finset.mem_Icc.mpr
      ⟨Fin.zero_le _, Fin.le_def.mpr (by simp only; have := hcut i (by omega); omega)⟩
  have hsuff : (Finset.Icc (⟨k, hkn⟩ : Fin (σ.inflate α).size)
      ⟨(σ.inflate α).size - 1, by omega⟩).image (σ.inflate α).perm =
      Finset.Icc ⟨k, hkn⟩ ⟨(σ.inflate α).size - 1, by omega⟩ := by
    refine Finset.eq_of_subset_of_card_le (fun v hv ↦ ?_)
      (by rw [Finset.card_image_of_injective _ (σ.inflate α).perm.injective])
    rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
    have hj_ge : k ≤ j.val := (Finset.mem_Icc.mp hj).1
    refine Finset.mem_Icc.mpr ⟨Fin.le_def.mpr ?_,
      Fin.le_def.mpr (by simp only; have := ((σ.inflate α).perm j).isLt; omega)⟩
    by_contra hlt
    have hmem : (σ.inflate α).perm j ∈ Finset.Icc (0 : Fin (σ.inflate α).size) ⟨k - 1, by omega⟩ :=
      Finset.mem_Icc.mpr ⟨Fin.zero_le _, Fin.le_def.mpr (by simp only at hlt ⊢; omega)⟩
    rw [← hpref] at hmem; rcases Finset.mem_image.mp hmem with ⟨i, hi, hij⟩
    have hi_le : i.val ≤ k - 1 := (Finset.mem_Icc.mp hi).2
    have := congrArg Fin.val ((σ.inflate α).perm.injective hij); omega
  obtain ⟨rL, h0L, hkL⟩ := interval_subset_block_of_isSimplePerm_of_four_le hσ h4
    ((isInterval_iff (σ.inflate α) _ _).mpr ⟨Fin.zero_le _, _, _, Fin.zero_le _, hpref⟩)
    (by have : (0 : Fin (σ.inflate α).size).val = 0 := rfl; simp only [this]; omega)
  obtain ⟨rR, hkR, hnR⟩ := interval_subset_block_of_isSimplePerm_of_four_le hσ h4
    ((isInterval_iff (σ.inflate α) _ _).mpr ⟨Fin.le_def.mpr (by simp only; omega), _, _,
      Fin.le_def.mpr (by simp only; omega), hsuff⟩) (by simp only; omega)
  rw [mem_inflateBlockFinset_iff] at h0L hkL hkR hnR
  have hrL0 : rL = 0 := by
    by_contra hne
    have hpos : (0 : Fin σ.size) < rL := Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h))
    have hle := inflatePosOffset_add_le_of_lt (α := α) hpos
    rw [inflatePosOffset_zero, zero_add] at hle
    have : (0 : Fin (σ.inflate α).size).val = 0 := rfl; have := (α 0).size_pos; omega
  have hrR_last : rR = ⟨σ.size - 1, by omega⟩ := by
    by_contra hne
    have hlt : rR < ⟨σ.size - 1, by omega⟩ := Fin.lt_def.mpr
      (by simp only; have := rR.isLt; have : rR.val ≠ σ.size - 1 := fun h ↦ hne (Fin.ext h); omega)
    have hle := inflatePosOffset_add_le_of_lt (α := α) hlt
    have hlast := inflatePosOffset_last_add σ α
    have hpos := (α ⟨σ.size - 1, Nat.sub_lt σ.size_pos Nat.one_pos⟩).size_pos
    have hnR2 : (σ.inflate α).size - 1 < inflatePosOffset σ α rR + (α rR).size := hnR.2
    rw [size_inflate] at hnR2; omega
  rw [hrL0, inflatePosOffset_zero, zero_add] at hkL; rw [hrR_last] at hkR
  have h01 : (0 : Fin σ.size).val + 1 < σ.size := by change 0 + 1 < σ.size; omega
  have h1 := inflatePosOffset_succ σ α 0 h01
  have h01_eq : (⟨(0 : Fin σ.size).val + 1, h01⟩ : Fin σ.size) = ⟨1, by omega⟩ := rfl
  rw [inflatePosOffset_zero, zero_add, h01_eq] at h1
  have h2 := inflatePosOffset_add_le_of_lt (α := α) (r := ⟨1, by omega⟩)
    (s := ⟨σ.size - 1, by omega⟩) (Fin.lt_def.mpr (by simp; omega))
  rw [h1] at h2; have := (α ⟨1, by omega⟩).size_pos; simp only at hkL hkR; omega

/-- If `σ` is simple with `4 ≤ σ.size`, then `σ.inflate α` is skew-sum irreducible. -/
theorem isSkewIrreducible_inflate_of_isSimplePerm_of_four_le {σ : PatternPerm}
    (hσ : σ.IsSimplePerm) (h4 : 4 ≤ σ.size) (α : Fin σ.size → PatternPerm) :
    (σ.inflate α).IsSkewIrreducible := by
  rw [isSkewIrreducible_iff, ← isSumReducible_complement_iff, complement_inflate]
  exact isSumIrreducible_inflate_of_isSimplePerm_of_four_le
    ((isSimplePerm_complement σ).mpr hσ) (by simpa using h4) _

end IntervalConfinement

/-! ### 4. Albert–Atkinson substitution decomposition and sharpness witnesses -/

section AlbertAtkinson

private lemma exists_inflate_isSimplePerm_aux :
    ∀ (n : ℕ) (π : PatternPerm), π.size = n → 2 ≤ n →
      ∃ σ : PatternPerm, σ.IsSimplePerm ∧ 2 ≤ σ.size ∧
        ∃ α : Fin σ.size → PatternPerm, π = σ.inflate α := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro π hsz h2; by_cases hsimp : π.IsSimplePerm
    · exact ⟨π, hsimp, hsz ▸ h2, fun _ ↦ perm1, (inflate_perm1 π).symm⟩
    · have hex : ∃ a b : Fin π.size,
          π.IsInterval a b ∧ a ≠ b ∧ ¬ (a.val = 0 ∧ b.val + 1 = π.size) := by
        by_contra hall; push Not at hall
        exact hsimp ((isSimplePerm_iff π).mpr fun a b hab ↦
          if heq : a = b then Or.inl heq else Or.inr (hall a b hab heq))
      rcases hex with ⟨a, b, hab, hne, hprop⟩
      have hab_lt : a.val < b.val := lt_of_le_of_ne hab.le (Fin.val_ne_of_ne hne)
      have hb_lt : b.val < π.size := b.isLt
      obtain ⟨π', β, hπ'_sz, hπ_eq⟩ := exists_inflate_of_isInterval hab
      obtain ⟨σ, hσ_simp, hσ_2, γ, rfl⟩ := ih π'.size (by omega) π' rfl (by omega)
      exact ⟨σ, hσ_simp, hσ_2, _, hπ_eq.trans (inflate_assoc σ γ β)⟩

/-- Albert–Atkinson existence: every permutation `π` of size at least `2` is an inflation of a
simple permutation `σ` of size at least `2`. -/
theorem exists_inflate_isSimplePerm_of_two_le {π : PatternPerm} (hπ : 2 ≤ π.size) :
    ∃ σ : PatternPerm, σ.IsSimplePerm ∧ 2 ≤ σ.size ∧
      ∃ α : Fin σ.size → PatternPerm, π = σ.inflate α :=
  exists_inflate_isSimplePerm_aux π.size π rfl hπ

private lemma isInterval_cast_of_eq {π₁ π₂ : PatternPerm} (h : π₁ = π₂) {a b : Fin π₁.size}
    (hab : π₁.IsInterval a b) :
    π₂.IsInterval (a.cast (congrArg size h)) (b.cast (congrArg size h)) := by subst h; exact hab

private lemma subperm_cast_of_eq {π₁ π₂ : PatternPerm} (h : π₁ = π₂)
    (S : Finset (Fin π₁.size)) (hS : S.Nonempty) :
    π₂.subperm (S.map (Fin.castOrderIso (congrArg size h)).toOrderEmbedding.toEmbedding)
      hS.map = π₁.subperm S hS := by
  subst h
  have hmap : S.map (Fin.castOrderIso (rfl : π₁.size = π₁.size)).toOrderEmbedding.toEmbedding =
      S := by ext x; simp
  congr 1

private lemma not_full_inflateBlock_of_two_le {σ : PatternPerm} (h2 : 2 ≤ σ.size)
    (α : Fin σ.size → PatternPerm) (r : Fin σ.size) :
    ¬ ((inflateBlockStart σ α r).val = 0 ∧
      (inflateBlockEnd σ α r).val + 1 = (σ.inflate α).size) := by
  rintro ⟨h0, hlast⟩
  rw [val_inflateBlockStart] at h0; rw [val_inflateBlockEnd, size_inflate] at hlast
  by_cases hr0 : r = 0
  · subst hr0; rw [inflatePosOffset_zero, zero_add] at hlast
    have hgap := inflatePosOffset_add_le_sum σ α ⟨1, by omega⟩
    have h01 : (0 : Fin σ.size).val + 1 < σ.size := by change 0 + 1 < σ.size; omega
    have h1 := inflatePosOffset_succ σ α 0 h01
    have h01_eq : (⟨(0 : Fin σ.size).val + 1, h01⟩ : Fin σ.size) = ⟨1, by omega⟩ := rfl
    rw [inflatePosOffset_zero, zero_add, h01_eq] at h1
    have := (α 0).size_pos; have := (α ⟨1, by omega⟩).size_pos; omega
  · have hr_pos : (0 : Fin σ.size) < r := Fin.lt_def.mpr
      (Nat.pos_of_ne_zero fun h ↦ hr0 (Fin.ext h))
    have hle := inflatePosOffset_add_le_of_lt (α := α) hr_pos
    rw [inflatePosOffset_zero, zero_add] at hle; have := (α 0).size_pos; omega

private lemma exists_superset_inflateBlock {σ₁ σ₂ : PatternPerm}
    {α : Fin σ₁.size → PatternPerm} {β : Fin σ₂.size → PatternPerm}
    (h2₁ : 2 ≤ σ₁.size) (hσ₂ : σ₂.IsSimplePerm) (h4₂ : 4 ≤ σ₂.size)
    (heq : σ₁.inflate α = σ₂.inflate β) (r : Fin σ₁.size) :
    ∃ s : Fin σ₂.size, inflatePosOffset σ₂ β s ≤ inflatePosOffset σ₁ α r ∧
      inflatePosOffset σ₁ α r + (α r).size ≤ inflatePosOffset σ₂ β s + (β s).size := by
  have hN : (σ₁.inflate α).size = (σ₂.inflate β).size := congrArg size heq
  obtain ⟨s, ha, hb⟩ := interval_subset_block_of_isSimplePerm_of_four_le hσ₂ h4₂
    (isInterval_cast_of_eq heq (isInterval_inflate_block σ₁ α r))
    (by simp only [Fin.val_cast, ← hN]; exact not_full_inflateBlock_of_two_le h2₁ α r)
  rw [mem_inflateBlockFinset_iff, Fin.val_cast, val_inflateBlockStart] at ha
  rw [mem_inflateBlockFinset_iff, Fin.val_cast, val_inflateBlockEnd] at hb
  have := (α r).size_pos; exact ⟨s, ha.1, by omega⟩

private lemma inflate_unique_of_four_le
    {σ₁ σ₂ : PatternPerm} {α : Fin σ₁.size → PatternPerm} {β : Fin σ₂.size → PatternPerm}
    (hσ₁ : σ₁.IsSimplePerm) (hσ₂ : σ₂.IsSimplePerm) (h4₁ : 4 ≤ σ₁.size) (h4₂ : 4 ≤ σ₂.size)
    (heq : σ₁.inflate α = σ₂.inflate β) :
    ∃ hσ : σ₁ = σ₂, ∀ r : Fin σ₁.size, α r = β (r.cast (congrArg size hσ)) := by
  have hN : (σ₁.inflate α).size = (σ₂.inflate β).size := congrArg size heq
  have hsub₁₂ := exists_superset_inflateBlock (by omega) hσ₂ h4₂ heq
  have hsub₂₁ := exists_superset_inflateBlock (by omega) hσ₁ h4₁ heq.symm
  have hexact₁₂ : ∀ r : Fin σ₁.size, ∃ s : Fin σ₂.size,
      inflatePosOffset σ₁ α r = inflatePosOffset σ₂ β s ∧ (α r).size = (β s).size := fun r ↦ by
    obtain ⟨s, hL₁, hR₁⟩ := hsub₁₂ r; obtain ⟨r', hL₂, hR₂⟩ := hsub₂₁ s
    have hrr' : r' = r := by
      rcases lt_trichotomy r' r with hlt | heq_r | hgt
      · have := inflatePosOffset_add_le_of_lt (α := α) hlt; have := (α r).size_pos; omega
      · exact heq_r
      · have := inflatePosOffset_add_le_of_lt (α := α) hgt
        have := (α r).size_pos; have := (α r').size_pos; omega
    subst hrr'; exact ⟨s, by omega, by omega⟩
  classical
  let f : Fin σ₁.size → Fin σ₂.size := fun r ↦ Classical.choose (hexact₁₂ r)
  have hf_spec : ∀ r : Fin σ₁.size, inflatePosOffset σ₁ α r = inflatePosOffset σ₂ β (f r) ∧
      (α r).size = (β (f r)).size := fun r ↦ Classical.choose_spec (hexact₁₂ r)
  have hf_mono : StrictMono f := fun r₁ r₂ hr ↦ by
    by_contra hge; rcases eq_or_lt_of_le (not_lt.mp hge) with heq_f | hlt_f
    · have hle := inflatePosOffset_add_le_of_lt (α := α) hr; have hpos := (α r₁).size_pos
      rw [(hf_spec r₁).1, (hf_spec r₂).1, heq_f] at hle; omega
    · have hle₁ := inflatePosOffset_add_le_of_lt (α := α) hr
      have hle₂ := inflatePosOffset_add_le_of_lt (α := β) hlt_f
      have hp₁ := (α r₁).size_pos; have hp₂ := (β (f r₂)).size_pos
      rw [(hf_spec r₁).1, (hf_spec r₂).1] at hle₁; omega
  have hf_surj : Function.Surjective f := fun s ↦ by
    obtain ⟨r, hL₂, hR₂⟩ := hsub₂₁ s; obtain ⟨hLf, hsf⟩ := hf_spec r; refine ⟨r, ?_⟩
    rcases lt_trichotomy (f r) s with hlt | heq_s | hgt
    · have := inflatePosOffset_add_le_of_lt (α := β) hlt; have := (β s).size_pos; omega
    · exact heq_s
    · have := inflatePosOffset_add_le_of_lt (α := β) hgt
      have := (β s).size_pos; have := (β (f r)).size_pos; omega
  have hsz₁₂ : σ₁.size = σ₂.size := by
    simpa only [Fintype.card_fin] using Fintype.card_of_bijective ⟨hf_mono.injective, hf_surj⟩
  have hf_eq_cast : ∀ r : Fin σ₁.size, f r = r.cast hsz₁₂ := fun r ↦ by
    let g : Fin σ₁.size → Fin σ₁.size := fun u ↦ (f u).cast hsz₁₂.symm
    have hg : StrictMono g := fun _ _ huv ↦ Fin.lt_def.mpr (hf_mono huv)
    have hg_id : g r = r := congrFun hg.eq_id r
    exact Fin.ext (by simpa [g] using congrArg Fin.val hg_id)
  have hblocks : ∀ r : Fin σ₁.size, α r = β (r.cast hsz₁₂) := fun r ↦ by
    have hr_spec := hf_spec r; rw [hf_eq_cast r] at hr_spec; obtain ⟨hL_eq, hsz_eq⟩ := hr_spec
    have hfinset : (inflateBlockFinset σ₁ α r).map
        (Fin.castOrderIso hN).toOrderEmbedding.toEmbedding =
        inflateBlockFinset σ₂ β (r.cast hsz₁₂) := by
      ext y; simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, OrderIso.coe_toOrderEmbedding,
        Fin.castOrderIso_apply, mem_inflateBlockFinset_iff]
      refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨y.cast hN.symm, ?_, Fin.ext rfl⟩⟩
      · subst hxy; rw [Fin.val_cast]; omega
      · rw [Fin.val_cast]; omega
    have hsub := subperm_cast_of_eq heq (inflateBlockFinset σ₁ α r)
      (inflateBlockFinset_nonempty σ₁ α r)
    rw [subperm_inflateBlockFinset] at hsub
    have hcongr : (σ₂.inflate β).subperm
        ((inflateBlockFinset σ₁ α r).map (Fin.castOrderIso hN).toOrderEmbedding.toEmbedding)
        (inflateBlockFinset_nonempty σ₁ α r).map =
        (σ₂.inflate β).subperm (inflateBlockFinset σ₂ β (r.cast hsz₁₂))
          (inflateBlockFinset_nonempty σ₂ β (r.cast hsz₁₂)) := by congr 1
    exact hsub.symm.trans (hcongr.trans (subperm_inflateBlockFinset σ₂ β (r.cast hsz₁₂)))
  have hσ_eq : σ₁ = σ₂ := by
    refine (ofTuple_eq_of_isOrderIsomorphic σ₂.size_pos σ₂.perm.injective hsz₁₂
      ((isOrderIsomorphic_def _ _).mpr fun r s ↦ ?_)).trans (ofTuple_perm σ₂)
    have hrc : ∀ u : Fin σ₂.size, (u.cast hsz₁₂.symm).cast hsz₁₂ = u := fun _ ↦ Fin.ext rfl
    by_cases hrs : r = s; · (subst hrs; simp)
    have hrs' : r.cast hsz₁₂.symm ≠ s.cast hsz₁₂.symm :=
      fun h ↦ hrs (Fin.ext (by simpa using congrArg Fin.val h))
    change σ₁.perm (r.cast hsz₁₂.symm) < σ₁.perm (s.cast hsz₁₂.symm) ↔ σ₂.perm r < σ₂.perm s
    rw [← perm_inflate_block_lt_iff (α := α) hrs' 0 0,
      ← perm_inflate_block_lt_iff (α := β) hrs 0 0]
    obtain ⟨_, hval⟩ := ext_iff.mp heq
    have hstart : ∀ u : Fin σ₂.size,
        (inflateBlockEmb σ₁ α (u.cast hsz₁₂.symm) 0).cast hN = inflateBlockEmb σ₂ β u 0 :=
      fun u ↦ by
        ext; change inflatePosOffset σ₁ α (u.cast hsz₁₂.symm) + 0 = inflatePosOffset σ₂ β u + 0
        have h := (hf_spec (u.cast hsz₁₂.symm)).1; rw [hf_eq_cast, hrc u] at h; omega
    have hr_val := hval (inflateBlockEmb σ₁ α (r.cast hsz₁₂.symm) 0)
    have hs_val := hval (inflateBlockEmb σ₁ α (s.cast hsz₁₂.symm) 0)
    rw [hstart r] at hr_val; rw [hstart s] at hs_val
    rw [Fin.lt_def, Fin.lt_def, hr_val, hs_val]
  exact ⟨hσ_eq, hblocks⟩

private lemma simple_cases_of_two_le {σ : PatternPerm} (hσ : σ.IsSimplePerm) (h2 : 2 ≤ σ.size) :
    σ = perm12 ∨ σ = perm21 ∨ 4 ≤ σ.size := by
  by_cases hsz2 : σ.size = 2; · exact (eq_of_size_eq_two hsz2).elim Or.inl (Or.inr ∘ Or.inl)
  by_cases hsz3 : σ.size = 3; · exact absurd hσ (not_isSimplePerm_of_size_eq_three hsz3)
  exact Or.inr (Or.inr (by omega))

/-- Albert–Atkinson quotient uniqueness: if two simple permutations `σ₁, σ₂` of size at least `2`
have equal inflations `σ₁.inflate α = σ₂.inflate β`, then `σ₁ = σ₂`. -/
theorem inflate_simple_quotient_unique {σ₁ σ₂ : PatternPerm}
    {α : Fin σ₁.size → PatternPerm} {β : Fin σ₂.size → PatternPerm}
    (hσ₁ : σ₁.IsSimplePerm) (hσ₂ : σ₂.IsSimplePerm) (h2₁ : 2 ≤ σ₁.size) (h2₂ : 2 ≤ σ₂.size)
    (heq : σ₁.inflate α = σ₂.inflate β) : σ₁ = σ₂ := by
  have hsum_12 : ∀ γ : Fin perm12.size → PatternPerm, (perm12.inflate γ).IsSumReducible :=
    fun γ ↦ perm12_inflate γ ▸ isSumReducible_directSum (γ 0) (γ 1)
  have hskew_21 : ∀ γ : Fin perm21.size → PatternPerm, (perm21.inflate γ).IsSkewReducible :=
    fun γ ↦ perm21_inflate γ ▸ isSkewReducible_skewSum (γ 0) (γ 1)
  rcases simple_cases_of_two_le hσ₁ h2₁ with rfl | rfl | h4₁ <;>
    rcases simple_cases_of_two_le hσ₂ h2₂ with rfl | rfl | h4₂
  · rfl
  · exact absurd ⟨heq ▸ hsum_12 α, hskew_21 β⟩ (not_isSumReducible_and_isSkewReducible _)
  · exact absurd (heq ▸ hsum_12 α)
      (isSumIrreducible_inflate_of_isSimplePerm_of_four_le hσ₂ h4₂ β)
  · exact absurd ⟨heq.symm ▸ hsum_12 β, hskew_21 α⟩
      (not_isSumReducible_and_isSkewReducible _)
  · rfl
  · exact absurd (heq ▸ hskew_21 α)
      (isSkewIrreducible_inflate_of_isSimplePerm_of_four_le hσ₂ h4₂ β)
  · exact absurd (heq.symm ▸ hsum_12 β)
      (isSumIrreducible_inflate_of_isSimplePerm_of_four_le hσ₁ h4₁ α)
  · exact absurd (heq.symm ▸ hskew_21 β)
      (isSkewIrreducible_inflate_of_isSimplePerm_of_four_le hσ₁ h4₁ α)
  · exact (inflate_unique_of_four_le hσ₁ hσ₂ h4₁ h4₂ heq).1

/-- Albert–Atkinson substitution decomposition: every permutation `π` of size at least `2` has a
unique simple inflation quotient `σ` of size at least `2`. -/
theorem existsUnique_simple_quotient_of_two_le {π : PatternPerm} (hπ : 2 ≤ π.size) :
    ∃! σ : PatternPerm, σ.IsSimplePerm ∧ 2 ≤ σ.size ∧ σ.IsQuotient π := by
  obtain ⟨σ, hσ, h2, α, hπ_eq⟩ := exists_inflate_isSimplePerm_of_two_le hπ
  refine ⟨σ, ⟨hσ, h2, α, hπ_eq⟩, fun τ ⟨hτ, h2τ, β, hτ_eq⟩ ↦ ?_⟩
  exact inflate_simple_quotient_unique hτ hσ h2τ h2 (hτ_eq.symm.trans hπ_eq)

/-- Albert–Atkinson block uniqueness: if `σ` is simple of size at least `4`, inflating blocks are
uniquely determined (`σ.inflate α = σ.inflate β → α = β`). -/
theorem inflate_blocks_unique_of_four_le {σ : PatternPerm} (hσ : σ.IsSimplePerm)
    (h4 : 4 ≤ σ.size) {α β : Fin σ.size → PatternPerm}
    (heq : σ.inflate α = σ.inflate β) : α = β := by
  obtain ⟨hσ_eq, hblocks⟩ := inflate_unique_of_four_le hσ hσ h4 h4 heq
  funext r; simpa using hblocks r

/-- Sharpness witnesses for the Albert–Atkinson size bounds:
(1) `perm1` (`size = 1`) and `perm12` (`size = 2`) are distinct simple quotients of `perm12`,
showing `2 ≤ σ.size` is sharp for quotient uniqueness;
(2) `perm12.inflate ![perm1, perm12] = perm123 = perm12.inflate ![perm12, perm1]` with
`![perm1, perm12] ≠ ![perm12, perm1]`, showing `4 ≤ σ.size` is sharp for block uniqueness. -/
theorem inflation_sharpness_witnesses :
    perm1.IsSimplePerm ∧ perm12.IsSimplePerm ∧ perm1 ≠ perm12 ∧
      perm1.IsQuotient perm12 ∧ perm12.IsQuotient perm12 ∧
      perm12.inflate ![perm1, perm12] = perm123 ∧
      perm12.inflate ![perm12, perm1] = perm123 ∧
      perm12.inflate ![perm1, perm12] = perm12.inflate ![perm12, perm1] ∧
      (![perm1, perm12] : Fin perm12.size → PatternPerm) ≠ ![perm12, perm1] := by
  have h1 : perm12.inflate ![perm1, perm12] = perm123 :=
    (perm12_inflate ![perm1, perm12]).trans (by decide)
  have h2 : perm12.inflate ![perm12, perm1] = perm123 :=
    (perm12_inflate ![perm12, perm1]).trans (by decide)
  refine ⟨isSimplePerm_perm1, isSimplePerm_perm12, perm1_ne_perm12,
    ⟨fun _ ↦ perm12, (perm1_inflate (fun _ ↦ perm12)).symm⟩, isQuotient_refl perm12,
    h1, h2, h1.trans h2.symm, fun h ↦ perm1_ne_perm12 (congrFun h 0)⟩

end AlbertAtkinson

end PatternPerm
