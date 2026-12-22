module

public import PaperLib.RingTheory.MvPolynomial.BorelIdeal.Basic

/-!
# Prefix Sums, Borel Moves, Borel Closures, and Minimal Borel Generators

This module develops the cumulative prefix-sum correspondence for descending strongly stable
monomial ideals (`X 0 > X 1 > ⋯ > X (d - 1)`) in `MvPolynomial (Fin d) R`: the prefix-sum
bijection `ψ` onto monotone exponent vectors, the characterization of Borel moves via degree
preservation and prefix-sum dominance (as well as simultaneous multiset replacements), Borel
closures `borelClosure`, the prefix-sum ideal `prefixSumIdeal`, unique minimal Borel generating sets
`minimalBorelExponents`, the Francisco–Mermin–Schweig characterization, and a concrete `Fin 2`
witness over `ℚ`.

## Main declarations

- Prefix-sum bijection `ψ` and discrete difference `ψ⁻¹`: `PaperLib.MvPolynomial.prefixSum`,
  `PaperLib.MvPolynomial.prefixSum_def`, `PaperLib.MvPolynomial.prefixSum_apply`,
  `PaperLib.MvPolynomial.prefixSum_zero`, `PaperLib.MvPolynomial.prefixSum_add`,
  `PaperLib.MvPolynomial.monotone_prefixSum`, `PaperLib.MvPolynomial.prefixSum_mono`,
  `PaperLib.MvPolynomial.prefixSum_last`, `PaperLib.MvPolynomial.prefixSum_single`,
  `PaperLib.MvPolynomial.prefixSum_sub_single_add_single_succ`,
  `PaperLib.MvPolynomial.prefixSum_sub_single_last`, `PaperLib.MvPolynomial.prefixDiff`,
  `PaperLib.MvPolynomial.prefixDiff_def`, `PaperLib.MvPolynomial.prefixDiff_apply`,
  `PaperLib.MvPolynomial.prefixDiff_prefixSum`, `PaperLib.MvPolynomial.prefixSum_injective`,
  `PaperLib.MvPolynomial.prefixSum_prefixDiff_of_monotone`,
  `PaperLib.MvPolynomial.prefixSumEquivMonotone`,
  `PaperLib.MvPolynomial.prefixSumEquivMonotone_def`,
  `PaperLib.MvPolynomial.prefixSumEquivMonotone_apply`,
  `PaperLib.MvPolynomial.prefixSumEquivMonotone_symm_apply`.
- Borel steps, Borel moves, and prefix-sum characterization: `PaperLib.MvPolynomial.BorelStep`,
  `PaperLib.MvPolynomial.borelStep_def`, `PaperLib.MvPolynomial.borelStep_iff`,
  `PaperLib.MvPolynomial.BorelMove`, `PaperLib.MvPolynomial.borelMove_def`,
  `PaperLib.MvPolynomial.BorelMove.refl`, `PaperLib.MvPolynomial.BorelMove.trans`,
  `PaperLib.MvPolynomial.BorelMove.step`, `PaperLib.MvPolynomial.BorelMove.monomial_mem`,
  `PaperLib.MvPolynomial.borelMove_iff_degree_eq_and_prefixSum_le`,
  `PaperLib.MvPolynomial.borelMove_iff_exists_multiset`.
- Borel closure and prefix-sum ideal: `PaperLib.MvPolynomial.borelClosure`,
  `PaperLib.MvPolynomial.borelClosure_def`,
  `PaperLib.MvPolynomial.isDescStronglyStable_borelClosure`,
  `PaperLib.MvPolynomial.monomial_mem_borelClosure_of_mem`,
  `PaperLib.MvPolynomial.borelClosure_le_iff`,
  `PaperLib.MvPolynomial.IsDescStronglyStable.borelClosure_minimalMonomialExponents_eq`,
  `PaperLib.MvPolynomial.mem_monomialUpperSet_borelClosure_iff`,
  `PaperLib.MvPolynomial.prefixSumIdeal`, `PaperLib.MvPolynomial.prefixSumIdeal_def`,
  `PaperLib.MvPolynomial.isMonomialIdeal_prefixSumIdeal`,
  `PaperLib.MvPolynomial.mem_monomialUpperSet_prefixSumIdeal_iff`,
  `PaperLib.MvPolynomial.IsDescStronglyStable.mem_monomialUpperSet_iff_prefixSum`.
- Minimal Borel generators and Francisco–Mermin–Schweig criterion:
  `PaperLib.MvPolynomial.minimalBorelExponents`,
  `PaperLib.MvPolynomial.minimalBorelExponents_def`,
  `PaperLib.MvPolynomial.mem_minimalBorelExponents_iff`,
  `PaperLib.MvPolynomial.finite_minimalBorelExponents`,
  `PaperLib.MvPolynomial.minimalBorelFinset`, `PaperLib.MvPolynomial.minimalBorelFinset_def`,
  `PaperLib.MvPolynomial.coe_minimalBorelFinset`,
  `PaperLib.MvPolynomial.mem_minimalBorelFinset_iff`,
  `PaperLib.MvPolynomial.minimalBorelExponents_subset_minimalMonomialExponents`,
  `PaperLib.MvPolynomial.IsDescStronglyStable.borelClosure_minimalBorelExponents`,
  `PaperLib.MvPolynomial.IsDescStronglyStable.minimalBorelExponents_subset_of_borelClosure_eq`,
  `PaperLib.MvPolynomial.IsDescStronglyStable.mem_minimalBorelExponents_iff`.
- Concrete `Fin 2` witness over `ℚ`: `PaperLib.MvPolynomial.borelGenWitnessIdeal`,
  `PaperLib.MvPolynomial.borelGenWitnessIdeal_def`,
  `PaperLib.MvPolynomial.isDescStronglyStable_borelGenWitnessIdeal`,
  `PaperLib.MvPolynomial.minimalBorelExponents_borelGenWitnessIdeal`,
  `PaperLib.MvPolynomial.single_four_notMem_minimalBorelExponents_borelGenWitnessIdeal`.

## References

* Seth Ireland, *A bijection between strongly stable and totally symmetric partitions*,
  arXiv:2302.02505 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

/-! ### 1. Prefix-sum map `ψ` and discrete-difference inverse `ψ⁻¹` -/

section PrefixSum

/-- The cumulative prefix-sum map `ψ : (Fin d →₀ ℕ) → (Fin d →₀ ℕ)` sending `α` to
`k ↦ ∑ i ≤ k, α i`. -/
@[expose]
noncomputable def prefixSum {d : ℕ} (α : Fin d →₀ ℕ) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun k ↦ ∑ i ≤ k, α i

/-- Definitional unfolding of `PaperLib.MvPolynomial.prefixSum`. -/
theorem prefixSum_def {d : ℕ} (α : Fin d →₀ ℕ) :
    prefixSum α = Finsupp.equivFunOnFinite.symm fun k ↦ ∑ i ≤ k, α i := rfl

/-- Coordinatewise evaluation of `PaperLib.MvPolynomial.prefixSum`:
`prefixSum α k = ∑ i ≤ k, α i`. -/
@[simp, grind =]
theorem prefixSum_apply {d : ℕ} (α : Fin d →₀ ℕ) (k : Fin d) :
    prefixSum α k = ∑ i ≤ k, α i := rfl

@[simp, grind =]
theorem prefixSum_zero {d : ℕ} : prefixSum (0 : Fin d →₀ ℕ) = 0 := by
  ext
  simp

@[simp, grind =]
theorem prefixSum_add {d : ℕ} (α β : Fin d →₀ ℕ) :
    prefixSum (α + β) = prefixSum α + prefixSum β := by
  ext
  simp [Finset.sum_add_distrib]

/-- Every prefix-sum vector `prefixSum α : Fin d → ℕ` is weakly increasing (`Monotone`). -/
theorem monotone_prefixSum {d : ℕ} (α : Fin d →₀ ℕ) : Monotone (prefixSum α : Fin d → ℕ) :=
  fun _ _ hjk ↦ Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr hjk)

/-- `prefixSum` is monotone with respect to the coordinatewise order on `Fin d →₀ ℕ`. -/
theorem prefixSum_mono {d : ℕ} : Monotone (prefixSum (d := d)) :=
  fun _ _ hαβ _ ↦ Finset.sum_le_sum fun _ _ ↦ hαβ _

/-- For `0 < d`, evaluating `prefixSum α` at the last coordinate `⟨d - 1, _⟩` recovers the total
degree `α.degree`. -/
theorem prefixSum_last {d : ℕ} (hd : 0 < d) (α : Fin d →₀ ℕ) :
    prefixSum α ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ = α.degree := by
  rw [prefixSum_apply, Finsupp.degree_eq_sum]
  have hIic : Finset.Iic (⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ : Fin d) = Finset.univ := by
    ext i
    simp only [Finset.mem_Iic, Finset.mem_univ, iff_true]
    exact Fin.le_def.mpr (Nat.le_pred_of_lt i.isLt)
  rw [hIic]

/-- Coordinate evaluation of `prefixSum` on a single-coordinate exponent `Finsupp.single i n`. -/
theorem prefixSum_single {d : ℕ} (i : Fin d) (n : ℕ) (k : Fin d) :
    prefixSum (Finsupp.single i n) k = if i ≤ k then n else 0 := by
  rw [prefixSum_apply]
  by_cases hik : i ≤ k
  · rw [ite_eq_left hik, Finset.sum_eq_single i]
    · exact Finsupp.single_eq_same
    · intro _ _ hji
      exact Finsupp.single_eq_of_ne hji
    · intro hnot
      exact False.elim (hnot (Finset.mem_Iic.mpr hik))
  · rw [ite_eq_right hik]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    exact Finsupp.single_eq_of_ne fun hij ↦ hik (hij ▸ Finset.mem_Iic.mp hj)

/-- Shifting one unit from coordinate `q` to `q + 1` subtracts `1` from the `q`-th prefix sum
and leaves all other prefix sums unchanged. -/
theorem prefixSum_sub_single_add_single_succ {d : ℕ} {α : Fin d →₀ ℕ} {q : Fin d}
    (hq0 : 0 < α q) (hq : q.val + 1 < d) :
    prefixSum (α - Finsupp.single q 1 + Finsupp.single ⟨q.val + 1, hq⟩ 1) =
      prefixSum α - Finsupp.single q 1 := by
  set q' : Fin d := ⟨q.val + 1, hq⟩
  have hqq' : q < q' := Fin.lt_def.mpr (Nat.lt_succ_self q.val)
  have hsub_eq : (α - Finsupp.single q 1 + Finsupp.single q' 1) + Finsupp.single q 1 =
      α + Finsupp.single q' 1 := by
    rw [add_right_comm, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hq0)]
  have hsum := congrArg prefixSum hsub_eq
  rw [prefixSum_add (α - Finsupp.single q 1 + Finsupp.single q' 1), prefixSum_add α] at hsum
  ext k
  have hk := DFunLike.congr_fun hsum k
  simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply, prefixSum_single] at hk ⊢
  by_cases hkq : q ≤ k <;> by_cases hkq' : q' ≤ k <;> by_cases hkq_eq : k = q
  · subst hkq_eq
    exact absurd hkq' (not_le_of_gt hqq')
  · simp only [hkq, hkq', hkq_eq, ↓reduceIte] at hk ⊢
    omega
  · subst hkq_eq
    simp only [hkq', le_rfl, ↓reduceIte, add_zero] at hk ⊢
    omega
  · have hlt : k < q' := lt_of_not_ge hkq'
    have hle : k ≤ q := Fin.le_def.mpr (Nat.lt_succ_iff.mp (Fin.lt_def.mp hlt))
    exact absurd (le_antisymm hle hkq) hkq_eq
  · exact absurd (le_trans (le_of_lt hqq') hkq') hkq
  · exact absurd (le_trans (le_of_lt hqq') hkq') hkq
  · subst hkq_eq
    exact absurd le_rfl hkq
  · simp only [hkq, hkq', hkq_eq, ↓reduceIte, add_zero, Nat.sub_zero] at hk ⊢
    omega

/-- For `0 < d`, decrementing the last coordinate of `α` by `1` (when positive) decrements only
the last coordinate of `prefixSum α`. -/
theorem prefixSum_sub_single_last {d : ℕ} (hd : 0 < d) {α : Fin d →₀ ℕ}
    (hlast : 0 < α ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩) :
    prefixSum (α - Finsupp.single ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ 1) =
      prefixSum α - Finsupp.single ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ 1 := by
  set last : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
  have hsub_eq : (α - Finsupp.single last 1) + Finsupp.single last 1 = α :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hlast)
  have hsum := congrArg prefixSum hsub_eq
  rw [prefixSum_add] at hsum
  ext k
  have hk := DFunLike.congr_fun hsum k
  simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply, prefixSum_single] at hk ⊢
  by_cases hkl : k = last
  · subst hkl
    simp only [le_refl, ↓reduceIte] at hk ⊢
    omega
  · have hnot : ¬ last ≤ k :=
      fun hle ↦ hkl (le_antisymm (Fin.le_def.mpr (Nat.le_pred_of_lt k.isLt)) hle)
    simp only [hnot, ↓reduceIte, add_zero, hkl, Nat.sub_zero] at hk ⊢
    omega

/-- Discrete first-difference map `ψ⁻¹ : (Fin d →₀ ℕ) → (Fin d →₀ ℕ)` sending `β` to
`β 0` at `0` and `β k - β ⟨k.val - 1, _⟩` at `0 < k.val`. -/
@[expose]
noncomputable def prefixDiff {d : ℕ} (β : Fin d →₀ ℕ) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun k ↦
    if 0 < k.val then
      β k - β ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩
    else β k

/-- Definitional unfolding of `PaperLib.MvPolynomial.prefixDiff`. -/
theorem prefixDiff_def {d : ℕ} (β : Fin d →₀ ℕ) :
    prefixDiff β =
      Finsupp.equivFunOnFinite.symm fun k ↦
        if 0 < k.val then
          β k - β ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩
        else β k := rfl

/-- Coordinatewise evaluation of `PaperLib.MvPolynomial.prefixDiff`. -/
@[simp, grind =]
theorem prefixDiff_apply {d : ℕ} (β : Fin d →₀ ℕ) (k : Fin d) :
    prefixDiff β k =
      if 0 < k.val then
        β k - β ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩
      else β k := rfl

@[simp, grind =]
theorem prefixDiff_prefixSum {d : ℕ} (α : Fin d →₀ ℕ) : prefixDiff (prefixSum α) = α := by
  ext k
  rw [prefixDiff_apply]
  split_ifs with hk
  · let k' : Fin d := ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩
    have hIic : Finset.Iic k = insert k (Finset.Iic k') := by
      ext i
      simp only [Finset.mem_Iic, Finset.mem_insert, Fin.ext_iff, Fin.le_def, k']
      omega
    have hnot : k ∉ Finset.Iic k' := by
      simp only [Finset.mem_Iic, Fin.le_def, k']
      omega
    rw [prefixSum_apply, prefixSum_apply, hIic, Finset.sum_insert hnot, add_tsub_cancel_right]
  · have hIic : Finset.Iic k = {k} := by
      ext i
      simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.ext_iff, Fin.le_def]
      omega
    rw [prefixSum_apply, hIic, Finset.sum_singleton]

/-- The prefix-sum map `prefixSum` is injective on `Fin d →₀ ℕ`. -/
theorem prefixSum_injective {d : ℕ} : Function.Injective (prefixSum (d := d)) :=
  Function.LeftInverse.injective prefixDiff_prefixSum

/-- On weakly increasing exponent vectors (`Monotone (β : Fin d → ℕ)`), `prefixSum` is a left
inverse to `prefixDiff`. -/
theorem prefixSum_prefixDiff_of_monotone {d : ℕ} {β : Fin d →₀ ℕ}
    (hβ : Monotone (β : Fin d → ℕ)) : prefixSum (prefixDiff β) = β := by
  ext k
  suffices h : ∀ (m : ℕ) (j : Fin d), j.val = m → prefixSum (prefixDiff β) j = β j from
    h k.val k rfl
  intro m
  induction m with
  | zero =>
    intro j hj
    have hIic : Finset.Iic j = {j} := by
      ext i
      simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.ext_iff, Fin.le_def]
      omega
    rw [prefixSum_apply, hIic, Finset.sum_singleton, prefixDiff_apply, ite_eq_right (by omega)]
  | succ m ih =>
    intro j hj
    let j' : Fin d := ⟨m, by omega⟩
    have hj'lt : j' < j := Fin.lt_def.mpr (by simp [j', hj])
    have hIic : Finset.Iic j = insert j (Finset.Iic j') := by
      ext i
      simp only [Finset.mem_Iic, Finset.mem_insert, Fin.ext_iff, Fin.le_def, j']
      omega
    have hnot : j ∉ Finset.Iic j' := by
      simp only [Finset.mem_Iic, Fin.le_def, j']
      omega
    rw [prefixSum_apply, hIic, Finset.sum_insert hnot, ← prefixSum_apply, ih j' rfl,
      prefixDiff_apply, ite_eq_left (by omega)]
    have hpred : (⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩ : Fin d) = j' :=
      Fin.ext (by simp [j', hj])
    rw [hpred]
    exact Nat.sub_add_cancel (hβ (le_of_lt hj'lt))

/-- Bundled bijection between `Fin d →₀ ℕ` and weakly increasing vectors
`{β : Fin d →₀ ℕ // Monotone (β : Fin d → ℕ)}`, realized by `prefixSum` and `prefixDiff`. -/
@[expose]
noncomputable def prefixSumEquivMonotone (d : ℕ) :
    (Fin d →₀ ℕ) ≃ {β : Fin d →₀ ℕ // Monotone (β : Fin d → ℕ)} where
  toFun α := ⟨prefixSum α, monotone_prefixSum α⟩
  invFun β := prefixDiff β.val
  left_inv := prefixDiff_prefixSum
  right_inv β := Subtype.ext (prefixSum_prefixDiff_of_monotone β.property)

/-- Definitional unfolding of `PaperLib.MvPolynomial.prefixSumEquivMonotone`. -/
theorem prefixSumEquivMonotone_def (d : ℕ) :
    prefixSumEquivMonotone d =
      { toFun := fun α ↦ ⟨prefixSum α, monotone_prefixSum α⟩
        invFun := fun β ↦ prefixDiff β.val
        left_inv := prefixDiff_prefixSum
        right_inv := fun β ↦ Subtype.ext (prefixSum_prefixDiff_of_monotone β.property) } := rfl

@[simp, grind =]
theorem prefixSumEquivMonotone_apply (d : ℕ) (α : Fin d →₀ ℕ) :
    prefixSumEquivMonotone d α = ⟨prefixSum α, monotone_prefixSum α⟩ := rfl

@[simp, grind =]
theorem prefixSumEquivMonotone_symm_apply (d : ℕ)
    (β : {β : Fin d →₀ ℕ // Monotone (β : Fin d → ℕ)}) :
    (prefixSumEquivMonotone d).symm β = prefixDiff β.val := rfl

end PrefixSum

/-! ### 2. Borel steps, Borel moves, and prefix-sum characterization -/

section BorelMoves

/-- An elementary Borel step `α →_B β` replaces one variable `j` occurring in `α` by a smaller
variable `i < j`, i.e., `β = α - Finsupp.single j 1 + Finsupp.single i 1` with `0 < α j`. -/
@[expose]
def BorelStep {d : ℕ} (α β : Fin d →₀ ℕ) : Prop :=
  ∃ i j : Fin d, i < j ∧ 0 < α j ∧ β = α - Finsupp.single j 1 + Finsupp.single i 1

/-- Definitional unfolding of `PaperLib.MvPolynomial.BorelStep`. -/
theorem borelStep_def {d : ℕ} (α β : Fin d →₀ ℕ) :
    BorelStep α β =
      (∃ i j : Fin d, i < j ∧ 0 < α j ∧
        β = α - Finsupp.single j 1 + Finsupp.single i 1) := rfl

@[grind =]
theorem borelStep_iff {d : ℕ} {α β : Fin d →₀ ℕ} :
    BorelStep α β ↔
      ∃ i j : Fin d, i < j ∧ 0 < α j ∧ β = α - Finsupp.single j 1 + Finsupp.single i 1 :=
  Iff.rfl

/-- A Borel move `α →_B^* β` is a finite (possibly empty) sequence of elementary Borel steps. -/
@[expose]
def BorelMove {d : ℕ} : (Fin d →₀ ℕ) → (Fin d →₀ ℕ) → Prop :=
  Relation.ReflTransGen BorelStep

/-- Definitional unfolding of `PaperLib.MvPolynomial.BorelMove`. -/
theorem borelMove_def {d : ℕ} :
    (BorelMove (d := d)) = Relation.ReflTransGen BorelStep := rfl

/-- Reflexivity of `PaperLib.MvPolynomial.BorelMove`. -/
theorem BorelMove.refl {d : ℕ} (α : Fin d →₀ ℕ) : BorelMove α α :=
  Relation.ReflTransGen.refl

/-- Transitivity of `PaperLib.MvPolynomial.BorelMove`. -/
theorem BorelMove.trans {d : ℕ} {α β γ : Fin d →₀ ℕ}
    (h₁ : BorelMove α β) (h₂ : BorelMove β γ) : BorelMove α γ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Every elementary Borel step is a Borel move. -/
theorem BorelMove.step {d : ℕ} {α β : Fin d →₀ ℕ} (h : BorelStep α β) : BorelMove α β :=
  Relation.ReflTransGen.single h

/-- Borel moves preserve membership of monic monomials in any descending strongly stable ideal. -/
theorem BorelMove.monomial_mem {d : ℕ} {α β : Fin d →₀ ℕ} (hmove : BorelMove α β)
    {R : Type*} [CommSemiring R] {I : Ideal (MvPolynomial (Fin d) R)}
    (hI : IsDescStronglyStable I) (hα : monomial α (1 : R) ∈ I) :
    monomial β (1 : R) ∈ I := by
  induction hmove with
  | refl => exact hα
  | tail _ hstep ih =>
    obtain ⟨i, j, hij, hpos, rfl⟩ := borelStep_iff.mp hstep
    exact hI.exchange hij hpos ih

private lemma borelStep_degree_and_prefixSum {d : ℕ} {α β : Fin d →₀ ℕ} (h : BorelStep α β) :
    α.degree = β.degree ∧ prefixSum α ≤ prefixSum β := by
  obtain ⟨i, j, hij, hαj, rfl⟩ := borelStep_iff.mp h
  have hsingle : Finsupp.single j 1 ≤ α := Finsupp.single_le_iff.mpr hαj
  have hdeg_sub : (α - Finsupp.single j 1).degree + 1 = α.degree := by
    have h := congrArg Finsupp.degree (tsub_add_cancel_of_le (b := α) hsingle)
    rwa [map_add, Finsupp.degree_single] at h
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [map_add, Finsupp.degree_single, hdeg_sub]
  · have hadd : (α - Finsupp.single j 1 + Finsupp.single i 1) + Finsupp.single j 1 =
        α + Finsupp.single i 1 := by
      rw [add_right_comm, tsub_add_cancel_of_le hsingle]
    have hsum := congrArg prefixSum hadd
    rw [prefixSum_add (α - Finsupp.single j 1 + Finsupp.single i 1), prefixSum_add α] at hsum
    have hk := DFunLike.congr_fun hsum k
    simp only [add_apply, prefixSum_single] at hk
    by_cases hik : i ≤ k <;> by_cases hjk : j ≤ k
    · simp only [hik, hjk, ↓reduceIte] at hk; omega
    · simp only [hik, hjk, ↓reduceIte, add_zero] at hk; omega
    · exact absurd (le_trans (le_of_lt hij) hjk) hik
    · simp only [hik, hjk, ↓reduceIte, add_zero] at hk; omega

private lemma exists_borel_pivot {d : ℕ} {α β : Fin d →₀ ℕ}
    (hdeg : α.degree = β.degree) (hle : prefixSum α ≤ prefixSum β) (hne : α ≠ β) :
    ∃ i j : Fin d, i < j ∧ 0 < β i ∧ 0 < α j ∧
      ∀ k : Fin d, i ≤ k → k < j → prefixSum α k < prefixSum β k := by
  classical
  have hps_ne : prefixSum α ≠ prefixSum β := fun h ↦ hne (prefixSum_injective h)
  have hex_lt : ∃ k : Fin d, prefixSum α k < prefixSum β k := by
    by_contra hno
    push Not at hno
    exact hps_ne (le_antisymm hle hno)
  obtain ⟨k₀, hk₀⟩ := hex_lt
  have hd : 0 < d := Nat.zero_lt_of_lt k₀.isLt
  let S₁ : Finset (Fin d) := Finset.univ.filter fun k : Fin d ↦ prefixSum α k < prefixSum β k
  have hS₁ : S₁.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀⟩⟩
  let i : Fin d := S₁.min' hS₁
  have hi_mem : i ∈ S₁ := Finset.min'_mem S₁ hS₁
  have hi_lt : prefixSum α i < prefixSum β i := (Finset.mem_filter.mp hi_mem).2
  have hi_prev : ∀ k : Fin d, k < i → prefixSum α k = prefixSum β k := fun k hk ↦ by
    have hnot : k ∉ S₁ := fun hmem ↦ not_lt_of_ge (Finset.min'_le S₁ k hmem) hk
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    exact le_antisymm (hle k) hnot
  have hαβ_i : α i < β i := by
    by_cases hi0 : i.val = 0
    · have hIic : Finset.Iic i = {i} := by
        ext x
        simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.ext_iff, Fin.le_def]
        omega
      simpa [prefixSum_apply, hIic] using hi_lt
    · let i' : Fin d := ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩
      have hi'lt : i' < i := Fin.lt_def.mpr (by simp [i']; omega)
      have hIic : Finset.Iic i = insert i (Finset.Iic i') := by
        ext x
        simp only [Finset.mem_Iic, Finset.mem_insert, Fin.ext_iff, Fin.le_def, i']
        omega
      have hnot : i ∉ Finset.Iic i' := by
        simp only [Finset.mem_Iic, Fin.le_def, i']
        omega
      have heq_prev := hi_prev i' hi'lt
      rw [prefixSum_apply, prefixSum_apply, hIic, Finset.sum_insert hnot,
        Finset.sum_insert hnot, ← prefixSum_apply, ← prefixSum_apply, heq_prev] at hi_lt
      omega
  let last : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
  have hlast_eq : prefixSum α last = prefixSum β last := by
    rw [prefixSum_last hd α, prefixSum_last hd β, hdeg]
  let S₂ : Finset (Fin d) := Finset.univ.filter fun k : Fin d ↦ i < k ∧ β k < α k
  have hS₂ : S₂.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ k : Fin d, i < k → α k ≤ β k := fun k hik ↦ by
      have hk_not : k ∉ S₂ := hemp ▸ Finset.notMem_empty k
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, hik, not_lt] at hk_not
      exact hk_not
    let R : Finset (Fin d) := Finset.univ.filter fun k : Fin d ↦ i < k
    have huniv : (Finset.univ : Finset (Fin d)) = Finset.Iic i ∪ R := by
      ext k
      simp only [R, Finset.mem_univ, Finset.mem_union, Finset.mem_Iic, Finset.mem_filter, true_and,
        true_iff]
      exact le_or_gt k i
    have hdisj : Disjoint (Finset.Iic i) R := Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
      simp only [R, Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
      exact absurd hk2 (not_lt_of_ge hk1)
    have hsum_α : prefixSum α last = prefixSum α i + ∑ k ∈ R, α k := by
      rw [prefixSum_last hd α, Finsupp.degree_eq_sum, huniv, Finset.sum_union hdisj,
        prefixSum_apply]
    have hsum_β : prefixSum β last = prefixSum β i + ∑ k ∈ R, β k := by
      rw [prefixSum_last hd β, Finsupp.degree_eq_sum, huniv, Finset.sum_union hdisj,
        prefixSum_apply]
    have hR_le : ∑ k ∈ R, α k ≤ ∑ k ∈ R, β k :=
      Finset.sum_le_sum fun k hk ↦ hall k (Finset.mem_filter.mp hk).2
    omega
  let j : Fin d := S₂.min' hS₂
  have hj_mem : j ∈ S₂ := Finset.min'_mem S₂ hS₂
  have hij : i < j := (Finset.mem_filter.mp hj_mem).2.1
  have hβα_j : β j < α j := (Finset.mem_filter.mp hj_mem).2.2
  refine ⟨i, j, hij, Nat.zero_lt_of_lt hαβ_i, Nat.zero_lt_of_lt hβα_j, fun k hik hkj ↦ ?_⟩
  let M : Finset (Fin d) := Finset.univ.filter fun t : Fin d ↦ i < t ∧ t ≤ k
  have hIic_eq : Finset.Iic k = Finset.Iic i ∪ M := by
    ext t
    simp only [M, Finset.mem_Iic, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun htk ↦ (le_or_gt t i).imp_right fun hit ↦ ⟨hit, htk⟩,
      fun h ↦ h.elim (fun hti ↦ hti.trans hik) (fun ht ↦ ht.2)⟩
  have hdisj : Disjoint (Finset.Iic i) M := Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
    simp only [M, Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
    exact absurd ht2.1 (not_lt_of_ge ht1)
  have hM_le : ∑ t ∈ M, α t ≤ ∑ t ∈ M, β t := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    obtain ⟨hit, htk⟩ := (Finset.mem_filter.mp ht).2
    have htj : t < j := lt_of_le_of_lt htk hkj
    have ht_not : t ∉ S₂ := fun hmem ↦ not_lt_of_ge (Finset.min'_le S₂ t hmem) htj
    simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, hit, not_lt] at ht_not
    exact ht_not
  rw [prefixSum_apply, prefixSum_apply, hIic_eq, Finset.sum_union hdisj, Finset.sum_union hdisj,
    ← prefixSum_apply, ← prefixSum_apply]
  omega

/-- **Prefix-sum characterization of Borel moves.** There exists a Borel move `α →_B^* β` if and
only if `α.degree = β.degree` and `prefixSum α ≤ prefixSum β` coordinatewise. -/
theorem borelMove_iff_degree_eq_and_prefixSum_le {d : ℕ} {α β : Fin d →₀ ℕ} :
    BorelMove α β ↔ α.degree = β.degree ∧ prefixSum α ≤ prefixSum β := by
  refine ⟨fun hmove ↦ ?_, fun ⟨hdeg, hle⟩ ↦ ?_⟩
  · induction hmove with
    | refl => exact ⟨rfl, le_rfl⟩
    | tail _ hstep ih =>
      have hs := borelStep_degree_and_prefixSum hstep
      exact ⟨ih.1.trans hs.1, ih.2.trans hs.2⟩
  · suffices h : ∀ (n : ℕ) (γ : Fin d →₀ ℕ),
        γ.degree = β.degree → prefixSum γ ≤ prefixSum β →
        ∑ k : Fin d, (prefixSum β k - prefixSum γ k) = n → BorelMove γ β from
      h _ α hdeg hle rfl
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro γ hγdeg hγle hn
      by_cases hEq : γ = β
      · subst hEq
        exact .refl _
      · obtain ⟨i, j, hij, _, hγj, hstrict⟩ := exists_borel_pivot hγdeg hγle hEq
        let γ' : Fin d →₀ ℕ := γ - Finsupp.single j 1 + Finsupp.single i 1
        have hstep : BorelStep γ γ' := ⟨i, j, hij, hγj, rfl⟩
        have hstep_prop := borelStep_degree_and_prefixSum hstep
        have hγ'add : γ' + Finsupp.single j 1 = γ + Finsupp.single i 1 := by
          dsimp only [γ']
          rw [add_right_comm, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hγj)]
        have hγ'le : prefixSum γ' ≤ prefixSum β := fun k ↦ by
          have hk := DFunLike.congr_fun (congrArg prefixSum hγ'add) k
          simp only [prefixSum_add, add_apply, prefixSum_single] at hk
          by_cases hik : i ≤ k <;> by_cases hjk : j ≤ k
          · have heq : prefixSum γ' k = prefixSum γ k := by
              simp only [hik, hjk, ↓reduceIte] at hk; omega
            rw [heq]
            exact hγle k
          · have hlt_k : k < j := lt_of_not_ge hjk
            have heq : prefixSum γ' k = prefixSum γ k + 1 := by
              simp only [hik, hjk, ↓reduceIte, add_zero] at hk; omega
            rw [heq]
            exact hstrict k hik hlt_k
          · exact absurd (le_trans (le_of_lt hij) hjk) hik
          · have heq : prefixSum γ' k = prefixSum γ k := by
              simp only [hik, hjk, ↓reduceIte, add_zero] at hk; omega
            rw [heq]
            exact hγle k
        have hlt_n : ∑ k : Fin d, (prefixSum β k - prefixSum γ' k) < n := by
          rw [← hn]
          refine Finset.sum_lt_sum (fun k _ ↦ Nat.sub_le_sub_left (hstep_prop.2 k) _)
            ⟨i, Finset.mem_univ i, ?_⟩
          have hi_eq : prefixSum γ' i = prefixSum γ i + 1 := by
            have hk := DFunLike.congr_fun (congrArg prefixSum hγ'add) i
            simp only [prefixSum_add, add_apply, prefixSum_single, le_refl, ↓reduceIte,
              not_le_of_gt hij, add_zero] at hk
            omega
          have hstrict_i := hstrict i le_rfl hij
          rw [hi_eq]
          omega
        exact (BorelMove.step hstep).trans
          (ih _ hlt_n γ' (hγdeg ▸ hstep_prop.1.symm) hγ'le rfl)

private lemma finsupp_sub_add_eq_sub_sub {d : ℕ} (a b c : Fin d →₀ ℕ) :
    a - (b + c) = (a - b) - c := by
  ext k
  simp only [Finsupp.tsub_apply, add_apply]
  exact Nat.sub_add_eq (a k) (b k) (c k)

private lemma multiset_degree_and_prefixSum_of_lt {d : ℕ} (s : Multiset (Fin d × Fin d))
    (hs : ∀ p ∈ s, p.1 < p.2) :
    (s.map (fun p ↦ Finsupp.single p.2 1)).sum.degree =
        (s.map (fun p ↦ Finsupp.single p.1 1)).sum.degree ∧
      prefixSum (s.map (fun p ↦ Finsupp.single p.2 1)).sum ≤
        prefixSum (s.map (fun p ↦ Finsupp.single p.1 1)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons p s ih =>
    have hp : p.1 < p.2 := hs p (Multiset.mem_cons_self p s)
    obtain ⟨hdeg, hle⟩ := ih fun q hq ↦ hs q (Multiset.mem_cons_of_mem hq)
    simp only [Multiset.map_cons, Multiset.sum_cons, map_add, Finsupp.degree_single, prefixSum_add]
    refine ⟨by omega, fun k ↦ ?_⟩
    have hp_le : prefixSum (Finsupp.single p.2 1) k ≤ prefixSum (Finsupp.single p.1 1) k := by
      rw [prefixSum_single, prefixSum_single]
      split_ifs with h2 h1 h1
      · exact le_rfl
      · exact absurd (le_trans (le_of_lt hp) h2) h1
      · exact Nat.zero_le 1
      · exact le_rfl
    exact add_le_add hp_le (hle k)

/-- **Simultaneous multiset-replacement characterization of Borel moves.** `BorelMove α β` holds
if and only if `β` is obtained from `α` by replacing a finite multiset `s` of pairs `(i, j)` with
`i < j` and `∑ p ∈ s, single p.2 1 ≤ α`. -/
theorem borelMove_iff_exists_multiset {d : ℕ} {α β : Fin d →₀ ℕ} :
    BorelMove α β ↔
      ∃ s : Multiset (Fin d × Fin d),
        (∀ p ∈ s, p.1 < p.2) ∧
        (s.map (fun p ↦ Finsupp.single p.2 1)).sum ≤ α ∧
        β = α - (s.map (fun p ↦ Finsupp.single p.2 1)).sum +
          (s.map (fun p ↦ Finsupp.single p.1 1)).sum := by
  refine ⟨fun hmove ↦ ?_, ?_⟩
  · obtain ⟨hdeg, hle⟩ := borelMove_iff_degree_eq_and_prefixSum_le.mp hmove
    suffices h : ∀ (n : ℕ) (γ δ : Fin d →₀ ℕ),
        γ.degree = n → δ.degree = n → prefixSum γ ≤ prefixSum δ →
        ∃ s : Multiset (Fin d × Fin d),
          (∀ p ∈ s, p.1 < p.2) ∧
          (s.map (fun p ↦ Finsupp.single p.2 1)).sum ≤ γ ∧
          δ = γ - (s.map (fun p ↦ Finsupp.single p.2 1)).sum +
            (s.map (fun p ↦ Finsupp.single p.1 1)).sum from
      h α.degree α β rfl hdeg.symm hle
    intro n
    induction n with
    | zero =>
      intro γ δ hγ hδ _
      rw [Finsupp.degree_eq_zero_iff] at hγ hδ
      subst hγ hδ
      exact ⟨0, fun _ h ↦ absurd h (Multiset.notMem_zero _), by simp, by simp⟩
    | succ n ih =>
      intro γ δ hγ hδ hle_ps
      by_cases hEq : γ = δ
      · subst hEq
        exact ⟨0, fun _ h ↦ absurd h (Multiset.notMem_zero _), bot_le, by simp⟩
      · obtain ⟨i, j, hij, hδi, hγj, hstrict⟩ :=
          exists_borel_pivot (hγ.trans hδ.symm) hle_ps hEq
        let γ₁ : Fin d →₀ ℕ := γ - Finsupp.single j 1
        let δ₁ : Fin d →₀ ℕ := δ - Finsupp.single i 1
        have hγ_single : Finsupp.single j 1 ≤ γ := Finsupp.single_le_iff.mpr hγj
        have hδ_single : Finsupp.single i 1 ≤ δ := Finsupp.single_le_iff.mpr hδi
        have hγ₁_eq : γ₁ + Finsupp.single j 1 = γ := tsub_add_cancel_of_le hγ_single
        have hδ₁_eq : δ₁ + Finsupp.single i 1 = δ := tsub_add_cancel_of_le hδ_single
        have hγ₁_deg : γ₁.degree = n := by
          have h := congrArg Finsupp.degree hγ₁_eq
          rw [map_add, Finsupp.degree_single, hγ] at h
          omega
        have hδ₁_deg : δ₁.degree = n := by
          have h := congrArg Finsupp.degree hδ₁_eq
          rw [map_add, Finsupp.degree_single, hδ] at h
          omega
        have hle₁ : prefixSum γ₁ ≤ prefixSum δ₁ := fun k ↦ by
          have h1 := DFunLike.congr_fun (congrArg prefixSum hγ₁_eq) k
          have h2 := DFunLike.congr_fun (congrArg prefixSum hδ₁_eq) k
          simp only [prefixSum_add, add_apply, prefixSum_single] at h1 h2
          by_cases hik : i ≤ k <;> by_cases hjk : j ≤ k
          · have hle_k : prefixSum γ k ≤ prefixSum δ k := hle_ps k
            simp only [hik, hjk, ↓reduceIte] at h1 h2
            omega
          · have hlt_k : k < j := lt_of_not_ge hjk
            have hstr_k : prefixSum γ k < prefixSum δ k := hstrict k hik hlt_k
            simp only [hik, hjk, ↓reduceIte, add_zero] at h1 h2
            omega
          · exact absurd (le_trans (le_of_lt hij) hjk) hik
          · have hle_k : prefixSum γ k ≤ prefixSum δ k := hle_ps k
            simp only [hik, hjk, ↓reduceIte, add_zero] at h1 h2
            omega
        obtain ⟨s', hs'_lt, hs'_le, hs'_eq⟩ := ih γ₁ δ₁ hγ₁_deg hδ₁_deg hle₁
        refine ⟨(i, j) ::ₘ s', ?_, ?_, ?_⟩
        · intro p hp
          rcases Multiset.mem_cons.mp hp with rfl | hp'
          · exact hij
          · exact hs'_lt p hp'
        · simp only [Multiset.map_cons, Multiset.sum_cons]
          calc Finsupp.single j 1 + (s'.map (fun p ↦ Finsupp.single p.2 1)).sum
              ≤ Finsupp.single j 1 + γ₁ := add_le_add le_rfl hs'_le
            _ = γ := by rw [add_comm, hγ₁_eq]
        · simp only [Multiset.map_cons, Multiset.sum_cons]
          rw [finsupp_sub_add_eq_sub_sub, add_comm (Finsupp.single i 1), ← add_assoc,
            ← hs'_eq, hδ₁_eq]
  · rintro ⟨s, hs, hle, rfl⟩
    let S₂ : Fin d →₀ ℕ := (s.map (fun p : Fin d × Fin d ↦ Finsupp.single p.2 1)).sum
    let S₁ : Fin d →₀ ℕ := (s.map (fun p : Fin d × Fin d ↦ Finsupp.single p.1 1)).sum
    obtain ⟨hdeg_s, hle_s⟩ := multiset_degree_and_prefixSum_of_lt s hs
    have hdeg_s' : S₂.degree = S₁.degree := hdeg_s
    have hadd : α - S₂ + S₂ = α := tsub_add_cancel_of_le hle
    have hdeg : α.degree = (α - S₂ + S₁).degree := by
      have h1 := congrArg Finsupp.degree hadd
      rw [map_add] at h1 ⊢
      change (α - S₂).degree + S₂.degree = α.degree at h1
      change α.degree = (α - S₂).degree + S₁.degree
      omega
    have hps : prefixSum α ≤ prefixSum (α - S₂ + S₁) := fun k ↦ by
      have h1 := DFunLike.congr_fun (congrArg prefixSum hadd) k
      rw [prefixSum_add, add_apply] at h1 ⊢
      have hk : prefixSum S₂ k ≤ prefixSum S₁ k := hle_s k
      omega
    exact borelMove_iff_degree_eq_and_prefixSum_le.mpr ⟨hdeg, hps⟩

end BorelMoves

/-! ### 3. Borel closure and the prefix-sum ideal -/

section BorelClosureAndPrefixSumIdeal

variable (R : Type*) [CommSemiring R]

/-- The Borel closure of `A : Set (Fin d →₀ ℕ)` in `MvPolynomial (Fin d) R`: the smallest
descending strongly stable ideal containing `{monomial α 1 | α ∈ A}`. -/
@[expose]
noncomputable def borelClosure {d : ℕ} (A : Set (Fin d →₀ ℕ)) : Ideal (MvPolynomial (Fin d) R) :=
  sInf {I : Ideal (MvPolynomial (Fin d) R) |
    IsDescStronglyStable I ∧ ∀ α ∈ A, monomial α (1 : R) ∈ I}

/-- Definitional unfolding of `PaperLib.MvPolynomial.borelClosure`. -/
theorem borelClosure_def {d : ℕ} (A : Set (Fin d →₀ ℕ)) :
    borelClosure R A =
      sInf {I : Ideal (MvPolynomial (Fin d) R) |
        IsDescStronglyStable I ∧ ∀ α ∈ A, monomial α (1 : R) ∈ I} := rfl

/-- For every `A : Set (Fin d →₀ ℕ)`, `borelClosure R A` is descending strongly stable. -/
theorem isDescStronglyStable_borelClosure {d : ℕ} (A : Set (Fin d →₀ ℕ)) :
    IsDescStronglyStable (borelClosure R A) := by
  rw [borelClosure_def, isDescStronglyStable_iff]
  refine ⟨?_, fun α i j hij hαj hmem ↦ ?_⟩
  · rw [sInf_eq_iInf]
    exact isMonomialIdeal_iInf fun I ↦ isMonomialIdeal_iInf fun hI ↦ hI.1.isMonomialIdeal
  · rw [Submodule.mem_sInf] at hmem ⊢
    intro I hI
    exact hI.1.exchange hij hαj (hmem I hI)

variable {R}

/-- Every exponent `α ∈ A` has its monic monomial `monomial α 1` in `borelClosure R A`. -/
theorem monomial_mem_borelClosure_of_mem {d : ℕ} {A : Set (Fin d →₀ ℕ)} {α : Fin d →₀ ℕ}
    (hα : α ∈ A) : monomial α (1 : R) ∈ borelClosure R A := by
  rw [borelClosure_def, Submodule.mem_sInf]
  exact fun _ hI ↦ hI.2 α hα

/-- Universal property of `borelClosure R A`: for any descending strongly stable ideal `I`,
`borelClosure R A ≤ I` if and only if `monomial α 1 ∈ I` for every `α ∈ A`. -/
theorem borelClosure_le_iff {d : ℕ} {A : Set (Fin d →₀ ℕ)}
    {I : Ideal (MvPolynomial (Fin d) R)} (hI : IsDescStronglyStable I) :
    borelClosure R A ≤ I ↔ ∀ α ∈ A, monomial α (1 : R) ∈ I :=
  ⟨fun hle _ hα ↦ hle (monomial_mem_borelClosure_of_mem hα),
    fun hmem ↦ sInf_le ⟨hI, hmem⟩⟩

/-- Every descending strongly stable ideal `I` equals the Borel closure of its minimal monomial
exponents. -/
theorem IsDescStronglyStable.borelClosure_minimalMonomialExponents_eq {d : ℕ}
    {I : Ideal (MvPolynomial (Fin d) R)} (hI : IsDescStronglyStable I) :
    borelClosure R (minimalMonomialExponents I) = I := by
  refine le_antisymm ((borelClosure_le_iff hI).mpr fun _ hα ↦ hα.prop) ?_
  conv_lhs => rw [hI.isMonomialIdeal.eq_span_minimalMonomialExponents]
  rw [Ideal.span_le]
  rintro _ ⟨α, hα, rfl⟩
  exact monomial_mem_borelClosure_of_mem hα

/-- Over `[Nontrivial R]`, `β ∈ monomialUpperSet (borelClosure R A)` if and only if
`prefixSum α ≤ prefixSum β` for some `α ∈ A`. -/
theorem mem_monomialUpperSet_borelClosure_iff {d : ℕ} [Nontrivial R]
    {A : Set (Fin d →₀ ℕ)} {β : Fin d →₀ ℕ} :
    β ∈ monomialUpperSet (borelClosure R A) ↔ ∃ α ∈ A, prefixSum α ≤ prefixSum β := by
  refine ⟨fun hβ ↦ ?_, ?_⟩
  · let U : UpperSet (Fin d →₀ ℕ) :=
      ⟨{γ : Fin d →₀ ℕ | ∃ α ∈ A, prefixSum α ≤ prefixSum γ},
        fun _ _ hγ ⟨α, hα, hle⟩ ↦ ⟨α, hα, hle.trans (prefixSum_mono hγ)⟩⟩
    let J : Ideal (MvPolynomial (Fin d) R) := idealOfUpperSet R U
    have hJ_dss : IsDescStronglyStable J := by
      refine ⟨isMonomialIdeal_idealOfUpperSet R U, fun γ i j hij hγj hmem ↦ ?_⟩
      have hγU : γ ∈ U := by
        rw [← monomialUpperSet_idealOfUpperSet (R := R) U]
        exact mem_monomialUpperSet_iff.mpr hmem
      obtain ⟨α, hα, hαγ⟩ := hγU
      have hstep : BorelMove γ (γ - Finsupp.single j 1 + Finsupp.single i 1) :=
        BorelMove.step ⟨i, j, hij, hγj, rfl⟩
      have hle := (borelMove_iff_degree_eq_and_prefixSum_le.mp hstep).2
      rw [← mem_monomialUpperSet_iff, monomialUpperSet_idealOfUpperSet]
      exact ⟨α, hα, hαγ.trans hle⟩
    have hleJ : borelClosure R A ≤ J := by
      refine (borelClosure_le_iff hJ_dss).mpr fun α hα ↦ ?_
      rw [← mem_monomialUpperSet_iff, monomialUpperSet_idealOfUpperSet]
      exact ⟨α, hα, le_rfl⟩
    have hβJ : β ∈ monomialUpperSet J := hleJ (mem_monomialUpperSet_iff.mp hβ)
    rwa [monomialUpperSet_idealOfUpperSet] at hβJ
  · rintro ⟨α, hα, hle⟩
    have hα_mem : monomial α (1 : R) ∈ borelClosure R A := monomial_mem_borelClosure_of_mem hα
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have hα0 : α = 0 := Subsingleton.elim _ _
      have hβ0 : β = 0 := Subsingleton.elim _ _
      rw [mem_monomialUpperSet_iff, hβ0, ← hα0]
      exact hα_mem
    · let last : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
      have hdeg_le : α.degree ≤ β.degree := by
        rw [← prefixSum_last hd α, ← prefixSum_last hd β]
        exact hle last
      let α' : Fin d →₀ ℕ := α + Finsupp.single last (β.degree - α.degree)
      have hα'_mem : monomial α' (1 : R) ∈ borelClosure R A :=
        monomial_one_mem_of_le le_self_add hα_mem
      have hα'deg : α'.degree = β.degree := by
        rw [map_add, Finsupp.degree_single]
        omega
      have hα'le : prefixSum α' ≤ prefixSum β := fun k ↦ by
        rw [prefixSum_add, add_apply, prefixSum_single]
        by_cases hkl : last ≤ k
        · have hk_eq : k = last :=
            le_antisymm (Fin.le_def.mpr (Nat.le_pred_of_lt k.isLt)) hkl
          subst hk_eq
          rw [ite_eq_left le_rfl, prefixSum_last hd α, prefixSum_last hd β]
          omega
        · rw [ite_eq_right hkl, add_zero]
          exact hle k
      have hmove : BorelMove α' β :=
        borelMove_iff_degree_eq_and_prefixSum_le.mpr ⟨hα'deg, hα'le⟩
      exact mem_monomialUpperSet_iff.mpr
        (hmove.monomial_mem (isDescStronglyStable_borelClosure R A) hα'_mem)

variable (R) in
/-- The prefix-sum monomial ideal `ψ(I)` spanned by `{monomial (prefixSum γ) 1 | γ ∈ G(I)}`
for `G(I) = minimalMonomialExponents I`. -/
@[expose]
noncomputable def prefixSumIdeal {d : ℕ} (I : Ideal (MvPolynomial (Fin d) R)) :
    Ideal (MvPolynomial (Fin d) R) :=
  Ideal.span ((fun α : Fin d →₀ ℕ ↦ monomial (prefixSum α) (1 : R)) ''
    minimalMonomialExponents I)

variable (R) in
/-- Definitional unfolding of `PaperLib.MvPolynomial.prefixSumIdeal`. -/
theorem prefixSumIdeal_def {d : ℕ} (I : Ideal (MvPolynomial (Fin d) R)) :
    prefixSumIdeal R I =
      Ideal.span ((fun α : Fin d →₀ ℕ ↦ monomial (prefixSum α) (1 : R)) ''
        minimalMonomialExponents I) := rfl

private lemma prefixSumIdeal_eq_span_image {d : ℕ} (I : Ideal (MvPolynomial (Fin d) R)) :
    prefixSumIdeal R I =
      Ideal.span ((fun β : Fin d →₀ ℕ ↦ monomial β (1 : R)) ''
        (prefixSum '' minimalMonomialExponents I)) := by
  rw [prefixSumIdeal_def, Set.image_image]

variable (R) in
/-- For every ideal `I`, `prefixSumIdeal R I` is a monomial ideal. -/
theorem isMonomialIdeal_prefixSumIdeal {d : ℕ} (I : Ideal (MvPolynomial (Fin d) R)) :
    IsMonomialIdeal (prefixSumIdeal R I) :=
  prefixSumIdeal_eq_span_image I ▸ isMonomialIdeal_span_monomial_image _

private lemma monomial_one_mem_span_monomial_image_iff {σ : Type*} [Nontrivial R]
    {S : Set (σ →₀ ℕ)} {β : σ →₀ ℕ} :
    monomial β (1 : R) ∈ Ideal.span ((fun α : σ →₀ ℕ ↦ monomial α (1 : R)) '' S) ↔
      ∃ α ∈ S, α ≤ β := by
  classical
  rw [mem_ideal_span_monomial_image, support_monomial, ite_eq_right (one_ne_zero (α := R))]
  simp

/-- Over `[Nontrivial R]`, `β ∈ monomialUpperSet (prefixSumIdeal R I)` if and only if
`prefixSum α ≤ β` for some `α ∈ minimalMonomialExponents I`. -/
theorem mem_monomialUpperSet_prefixSumIdeal_iff {d : ℕ} [Nontrivial R]
    {I : Ideal (MvPolynomial (Fin d) R)} {β : Fin d →₀ ℕ} :
    β ∈ monomialUpperSet (prefixSumIdeal R I) ↔
      ∃ α ∈ minimalMonomialExponents I, prefixSum α ≤ β := by
  rw [mem_monomialUpperSet_iff, prefixSumIdeal_eq_span_image,
    monomial_one_mem_span_monomial_image_iff]
  simp only [Set.mem_image, exists_exists_and_eq_and]

/-- Over `[Nontrivial R]`, for a descending strongly stable ideal `I`, `α ∈ monomialUpperSet I`
if and only if `prefixSum α ∈ monomialUpperSet (prefixSumIdeal R I)`. -/
theorem IsDescStronglyStable.mem_monomialUpperSet_iff_prefixSum {d : ℕ} [Nontrivial R]
    {I : Ideal (MvPolynomial (Fin d) R)} (hI : IsDescStronglyStable I) {α : Fin d →₀ ℕ} :
    α ∈ monomialUpperSet I ↔ prefixSum α ∈ monomialUpperSet (prefixSumIdeal R I) := by
  rw [mem_monomialUpperSet_prefixSumIdeal_iff, ← mem_monomialUpperSet_borelClosure_iff (R := R),
    hI.borelClosure_minimalMonomialExponents_eq]

end BorelClosureAndPrefixSumIdeal

/-! ### 4. Minimal Borel generators and Francisco–Mermin–Schweig characterization -/

section MinimalBorelGenerators

variable {d : ℕ} {R : Type*} [CommSemiring R]

/-- The set of minimal Borel exponents `B_gen(I) = prefixSum ⁻¹' minimalMonomialExponents (ψ(I))`
of an ideal `I` in `MvPolynomial (Fin d) R`. -/
@[expose]
noncomputable def minimalBorelExponents (I : Ideal (MvPolynomial (Fin d) R)) : Set (Fin d →₀ ℕ) :=
  prefixSum ⁻¹' minimalMonomialExponents (prefixSumIdeal R I)

/-- Definitional unfolding of `PaperLib.MvPolynomial.minimalBorelExponents`. -/
theorem minimalBorelExponents_def (I : Ideal (MvPolynomial (Fin d) R)) :
    minimalBorelExponents I = prefixSum ⁻¹' minimalMonomialExponents (prefixSumIdeal R I) := rfl

/-- Membership criterion for `PaperLib.MvPolynomial.minimalBorelExponents`. -/
@[simp, grind =]
theorem mem_minimalBorelExponents_iff {I : Ideal (MvPolynomial (Fin d) R)} {α : Fin d →₀ ℕ} :
    α ∈ minimalBorelExponents I ↔ prefixSum α ∈ minimalMonomialExponents (prefixSumIdeal R I) :=
  Iff.rfl

/-- Every ideal `I` of `MvPolynomial (Fin d) R` has finitely many minimal Borel exponents. -/
theorem finite_minimalBorelExponents (I : Ideal (MvPolynomial (Fin d) R)) :
    (minimalBorelExponents I).Finite :=
  (finite_minimalMonomialExponents (prefixSumIdeal R I)).preimage prefixSum_injective.injOn

/-- Bundled `Finset` of minimal Borel exponents of `I`. -/
@[expose]
noncomputable def minimalBorelFinset (I : Ideal (MvPolynomial (Fin d) R)) : Finset (Fin d →₀ ℕ) :=
  (finite_minimalBorelExponents I).toFinset

/-- Definitional unfolding of `PaperLib.MvPolynomial.minimalBorelFinset`. -/
theorem minimalBorelFinset_def (I : Ideal (MvPolynomial (Fin d) R)) :
    minimalBorelFinset I = (finite_minimalBorelExponents I).toFinset := rfl

@[simp]
theorem coe_minimalBorelFinset (I : Ideal (MvPolynomial (Fin d) R)) :
    (minimalBorelFinset I : Set (Fin d →₀ ℕ)) = minimalBorelExponents I :=
  Set.Finite.coe_toFinset _

@[simp, grind =]
theorem mem_minimalBorelFinset_iff {I : Ideal (MvPolynomial (Fin d) R)} {α : Fin d →₀ ℕ} :
    α ∈ minimalBorelFinset I ↔ α ∈ minimalBorelExponents I :=
  Set.Finite.mem_toFinset _

/-- Every minimal Borel exponent of an ideal `I` is a minimal monomial exponent of `I`. -/
theorem minimalBorelExponents_subset_minimalMonomialExponents
    (I : Ideal (MvPolynomial (Fin d) R)) :
    minimalBorelExponents I ⊆ minimalMonomialExponents I := by
  intro α hα
  rcases subsingleton_or_nontrivial R with hsub | hnontriv
  · have htop : ∀ J : Ideal (MvPolynomial (Fin d) R), J = ⊤ := fun J ↦
      eq_top_iff.mpr fun x _ ↦ Subsingleton.elim x 0 ▸ J.zero_mem
    have h0 : minimalMonomialExponents (⊤ : Ideal (MvPolynomial (Fin d) R)) = {0} := by
      ext γ
      simp only [mem_minimalMonomialExponents_iff, monomialUpperSet_top, UpperSet.mem_bot,
        Minimal, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, hmin⟩ ↦ le_antisymm (hmin trivial zero_le) zero_le,
        fun hγ ↦ hγ ▸ ⟨trivial, fun _ _ _ ↦ zero_le⟩⟩
    rw [mem_minimalBorelExponents_iff, htop (prefixSumIdeal R I), h0,
      Set.mem_singleton_iff] at hα
    rw [htop I, h0, Set.mem_singleton_iff]
    exact prefixSum_injective (hα.trans prefixSum_zero.symm)
  · have hsub := IsMonomialIdeal.minimalMonomialExponents_subset_of_eq_span
      (prefixSumIdeal_eq_span_image I)
    obtain ⟨γ, hγ, hγα⟩ := hsub (mem_minimalBorelExponents_iff.mp hα)
    exact prefixSum_injective hγα ▸ hγ

/-- Over `[Nontrivial R]`, every descending strongly stable ideal `I` equals the Borel closure of
its minimal Borel exponents. -/
theorem IsDescStronglyStable.borelClosure_minimalBorelExponents [Nontrivial R]
    {I : Ideal (MvPolynomial (Fin d) R)} (hI : IsDescStronglyStable I) :
    borelClosure R (minimalBorelExponents I) = I := by
  refine ((isDescStronglyStable_borelClosure R _).isMonomialIdeal.ext_iff
    hI.isMonomialIdeal).mpr fun β ↦ ?_
  rw [← mem_monomialUpperSet_iff, ← mem_monomialUpperSet_iff,
    mem_monomialUpperSet_borelClosure_iff, hI.mem_monomialUpperSet_iff_prefixSum]
  refine ⟨?_, fun hβ ↦ ?_⟩
  · rintro ⟨α, hα, hαβ⟩
    exact (monomialUpperSet (prefixSumIdeal R I)).upper hαβ
      (mem_minimalBorelExponents_iff.mp hα).prop
  · obtain ⟨δ, hδmin, hδβ⟩ := exists_minimalMonomialExponents_le hβ
    obtain ⟨α, _, rfl⟩ := IsMonomialIdeal.minimalMonomialExponents_subset_of_eq_span
      (prefixSumIdeal_eq_span_image I) hδmin
    exact ⟨α, mem_minimalBorelExponents_iff.mpr hδmin, hδβ⟩

/-- Over `[Nontrivial R]`, `minimalBorelExponents I` is contained in every exponent set `A` whose
Borel closure equals `I`. -/
theorem IsDescStronglyStable.minimalBorelExponents_subset_of_borelClosure_eq [Nontrivial R]
    {I : Ideal (MvPolynomial (Fin d) R)} (hI : IsDescStronglyStable I)
    {A : Set (Fin d →₀ ℕ)} (hA : borelClosure R A = I) :
    minimalBorelExponents I ⊆ A := by
  intro α hα
  have hα_min := mem_minimalBorelExponents_iff.mp hα
  have hαI : α ∈ monomialUpperSet I := hI.mem_monomialUpperSet_iff_prefixSum.mpr hα_min.prop
  rw [← hA, mem_monomialUpperSet_borelClosure_iff] at hαI
  obtain ⟨γ, hγA, hγα⟩ := hαI
  have hγI : γ ∈ monomialUpperSet I :=
    mem_monomialUpperSet_iff.mpr (hA ▸ monomial_mem_borelClosure_of_mem hγA)
  have hγps : prefixSum γ ∈ monomialUpperSet (prefixSumIdeal R I) :=
    hI.mem_monomialUpperSet_iff_prefixSum.mp hγI
  have heq : prefixSum γ = prefixSum α := hα_min.eq_of_le hγps hγα
  exact prefixSum_injective heq ▸ hγA

/-- **Francisco–Mermin–Schweig characterization.** Over `[Nontrivial R]`, for a descending
strongly stable ideal `I` and an exponent `α ∈ monomialUpperSet I`, `α ∈ minimalBorelExponents I`
if and only if for every `q : Fin d` with `0 < α q`, neither `α - single q 1` nor (when
`q.val + 1 < d`) `α - single q 1 + single ⟨q.val + 1, hq⟩ 1` lies in `monomialUpperSet I`. -/
theorem IsDescStronglyStable.mem_minimalBorelExponents_iff [Nontrivial R]
    {I : Ideal (MvPolynomial (Fin d) R)} (hI : IsDescStronglyStable I)
    {α : Fin d →₀ ℕ} (hα : α ∈ monomialUpperSet I) :
    α ∈ minimalBorelExponents I ↔
      ∀ q : Fin d, 0 < α q →
        α - Finsupp.single q 1 ∉ monomialUpperSet I ∧
          ∀ hq : q.val + 1 < d,
            α - Finsupp.single q 1 + Finsupp.single ⟨q.val + 1, hq⟩ 1 ∉ monomialUpperSet I := by
  refine ⟨fun hmin q hq0 ↦ ?_, fun hcond ↦ ?_⟩
  · have hα_min : α ∈ minimalMonomialExponents I :=
      minimalBorelExponents_subset_minimalMonomialExponents I hmin
    have hps_min := PaperLib.MvPolynomial.mem_minimalBorelExponents_iff.mp hmin
    refine ⟨fun hsub ↦ ?_, fun hq hstep ↦ ?_⟩
    · have heq := hα_min.eq_of_le hsub tsub_le_self
      have hq_eq := DFunLike.congr_fun heq q
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at hq_eq
      omega
    · have hps_mem : prefixSum α - Finsupp.single q 1 ∈ monomialUpperSet (prefixSumIdeal R I) := by
        rw [← prefixSum_sub_single_add_single_succ hq0 hq]
        exact hI.mem_monomialUpperSet_iff_prefixSum.mp hstep
      have heq := hps_min.eq_of_le hps_mem tsub_le_self
      have hq_eq := DFunLike.congr_fun heq q
      have hαq_le : α q ≤ prefixSum α q := by
        rw [prefixSum_apply]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Iic.mpr le_rfl)
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at hq_eq
      omega
  · rw [PaperLib.MvPolynomial.mem_minimalBorelExponents_iff, mem_minimalMonomialExponents_iff]
    refine ⟨hI.mem_monomialUpperSet_iff_prefixSum.mp hα, fun δ hδ hδα ↦ ?_⟩
    by_contra hnot
    obtain ⟨γ, hγmin, hγδ⟩ := mem_monomialUpperSet_prefixSumIdeal_iff.mp hδ
    let β : Fin d →₀ ℕ := prefixSum γ
    have hβα : β ≤ prefixSum α := hγδ.trans hδα
    have hnot_β : ¬ prefixSum α ≤ β := fun hle ↦ hnot (hle.trans hγδ)
    have hex_q : ∃ q : Fin d, β q < prefixSum α q := by
      rw [Finsupp.le_def] at hnot_β
      push Not at hnot_β
      exact hnot_β
    obtain ⟨q, hq_lt⟩ := hex_q
    have hps_q_pos : 0 < prefixSum α q := Nat.zero_lt_of_lt hq_lt
    let S : Finset (Fin d) := (Finset.Iic q).filter fun i : Fin d ↦ 0 < α i
    have hS : S.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hzero : prefixSum α q = 0 := by
        rw [prefixSum_apply]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi_not : i ∉ S := hemp ▸ Finset.notMem_empty i
        simp only [S, Finset.mem_filter, hi, true_and, not_lt, Nat.le_zero] at hi_not
        exact hi_not
      omega
    let r : Fin d := S.max' hS
    have hr_mem : r ∈ S := Finset.max'_mem S hS
    have hrq : r ≤ q := Finset.mem_Iic.mp (Finset.mem_filter.mp hr_mem).1
    have hr0 : 0 < α r := (Finset.mem_filter.mp hr_mem).2
    have hr_eq : prefixSum α r = prefixSum α q := by
      rw [prefixSum_apply, prefixSum_apply]
      refine Finset.sum_subset (Finset.Iic_subset_Iic.mpr hrq) fun i hiq hir ↦ ?_
      have hi_not : i ∉ S := fun hmem ↦ hir (Finset.mem_Iic.mpr (Finset.le_max' S i hmem))
      simp only [S, Finset.mem_filter, hiq, true_and, not_lt, Nat.le_zero] at hi_not
      exact hi_not
    have hβ_r : β r < prefixSum α r :=
      lt_of_le_of_lt (monotone_prefixSum γ hrq) (hr_eq ▸ hq_lt)
    have hβ_sub : β ≤ prefixSum α - Finsupp.single r 1 := fun k ↦ by
      rw [Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hkr : k = r
      · subst hkr
        rw [ite_eq_left rfl]
        omega
      · rw [ite_eq_right hkr, Nat.sub_zero]
        exact hβα k
    have hcl_le : borelClosure R ({γ} : Set (Fin d →₀ ℕ)) ≤ I := by
      refine (borelClosure_le_iff hI).mpr fun x hx ↦ ?_
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact hγmin.prop
    by_cases hr_succ : r.val + 1 < d
    · rw [← prefixSum_sub_single_add_single_succ hr0 hr_succ] at hβ_sub
      have hmem_bc : α - Finsupp.single r 1 + Finsupp.single ⟨r.val + 1, hr_succ⟩ 1 ∈
          monomialUpperSet (borelClosure R ({γ} : Set (Fin d →₀ ℕ))) :=
        mem_monomialUpperSet_borelClosure_iff.mpr ⟨γ, Set.mem_singleton γ, hβ_sub⟩
      exact (hcond r hr0).2 hr_succ (hcl_le (mem_monomialUpperSet_iff.mp hmem_bc))
    · have hd : 0 < d := Nat.zero_lt_of_lt r.isLt
      have hr_lt : r.val < d := r.isLt
      have hr_last : r = ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ := Fin.ext (by dsimp only; omega)
      have hlast0 : 0 < α ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ := hr_last ▸ hr0
      have hsub_ps : prefixSum (α - Finsupp.single r 1) = prefixSum α - Finsupp.single r 1 := by
        rw [hr_last]
        exact prefixSum_sub_single_last hd hlast0
      rw [← hsub_ps] at hβ_sub
      have hmem_bc : α - Finsupp.single r 1 ∈
          monomialUpperSet (borelClosure R ({γ} : Set (Fin d →₀ ℕ))) :=
        mem_monomialUpperSet_borelClosure_iff.mpr ⟨γ, Set.mem_singleton γ, hβ_sub⟩
      exact (hcond r hr0).1 (hcl_le (mem_monomialUpperSet_iff.mp hmem_bc))

end MinimalBorelGenerators

/-! ### 5. Concrete `Fin 2` witness over `ℚ` -/

section Witness

/-- Concrete descending strongly stable ideal `(X 0 ^ 4, X 0 ^ 3 * X 1, X 0 ^ 2 * X 1 ^ 3,
X 0 * X 1 ^ 4, X 1 ^ 7)` in `MvPolynomial (Fin 2) ℚ`, whose minimal monomial generating set has
cardinality `5` while its minimal Borel generating set has cardinality `3`. -/
@[expose]
noncomputable def borelGenWitnessIdeal : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span ({X (0 : Fin 2) ^ 4, X 0 ^ 3 * X 1, X 0 ^ 2 * X 1 ^ 3,
    X 0 * X 1 ^ 4, X 1 ^ 7} : Set (MvPolynomial (Fin 2) ℚ))

/-- Definitional unfolding of `PaperLib.MvPolynomial.borelGenWitnessIdeal`. -/
theorem borelGenWitnessIdeal_def :
    borelGenWitnessIdeal =
      Ideal.span ({X (0 : Fin 2) ^ 4, X 0 ^ 3 * X 1, X 0 ^ 2 * X 1 ^ 3,
        X 0 * X 1 ^ 4, X 1 ^ 7} : Set (MvPolynomial (Fin 2) ℚ)) := rfl

private lemma borelGenWitnessIdeal_eq_span_monomial :
    borelGenWitnessIdeal =
      Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
        {Finsupp.single 0 4,
         Finsupp.single 0 3 + Finsupp.single 1 1,
         Finsupp.single 0 2 + Finsupp.single 1 3,
         Finsupp.single 0 1 + Finsupp.single 1 4,
         Finsupp.single 1 7}) := by
  rw [borelGenWitnessIdeal_def]
  congr 1
  ext p
  have h31 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 3 * X 1 =
      monomial (Finsupp.single 0 3 + Finsupp.single 1 1) 1 := by
    rw [X_pow_eq_monomial, X, monomial_mul_monomial, mul_one]
  have h23 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2 * X 1 ^ 3 =
      monomial (Finsupp.single 0 2 + Finsupp.single 1 3) 1 := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
  have h14 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * X 1 ^ 4 =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 4) 1 := by
    rw [X, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
  rw [h31, h23, h14, X_pow_eq_monomial, X_pow_eq_monomial]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr rfl))), rfl⟩
  · rintro ⟨_, (rfl | rfl | rfl | rfl | rfl), rfl⟩ <;> simp

private lemma mem_monomialUpperSet_borelGenWitnessIdeal_iff {α : Fin 2 →₀ ℕ} :
    α ∈ monomialUpperSet borelGenWitnessIdeal ↔
      4 ≤ α 0 ∨ (3 ≤ α 0 ∧ 1 ≤ α 1) ∨ (2 ≤ α 0 ∧ 3 ≤ α 1) ∨
        (1 ≤ α 0 ∧ 4 ≤ α 1) ∨ 7 ≤ α 1 := by
  rw [mem_monomialUpperSet_iff, borelGenWitnessIdeal_eq_span_monomial,
    monomial_one_mem_span_monomial_image_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
  have hpair : ∀ (a b : ℕ),
      (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b ≤ α) ↔
        a ≤ α 0 ∧ b ≤ α 1 := fun a b ↦ by
    refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h0, h1⟩ k ↦ ?_⟩
    · simpa using h 0
    · simpa using h 1
    · fin_cases k <;> simpa
  simp only [Finsupp.single_le_iff, hpair]

/-- `borelGenWitnessIdeal` is descending strongly stable. -/
theorem isDescStronglyStable_borelGenWitnessIdeal :
    IsDescStronglyStable borelGenWitnessIdeal := by
  refine ⟨borelGenWitnessIdeal_eq_span_monomial ▸ isMonomialIdeal_span_monomial_image _,
    fun α i j hij hαj hmem ↦ ?_⟩
  have hi : i = 0 := by omega
  have hj : j = 1 := by omega
  subst hi hj
  rw [← mem_monomialUpperSet_iff, mem_monomialUpperSet_borelGenWitnessIdeal_iff] at hmem ⊢
  simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, Nat.sub_zero]
  omega

/-- Exact minimal Borel exponent set of `borelGenWitnessIdeal`:
`{(3, 1), (1, 4), (0, 7)}`. -/
theorem minimalBorelExponents_borelGenWitnessIdeal :
    minimalBorelExponents borelGenWitnessIdeal =
      {Finsupp.single (0 : Fin 2) 3 + Finsupp.single (1 : Fin 2) 1,
       Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 4,
       Finsupp.single (1 : Fin 2) 7} := by
  let B : Set (Fin 2 →₀ ℕ) :=
    {Finsupp.single (0 : Fin 2) 3 + Finsupp.single (1 : Fin 2) 1,
     Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 4,
     Finsupp.single (1 : Fin 2) 7}
  have hcl : borelClosure ℚ B = borelGenWitnessIdeal := by
    refine le_antisymm ?_ ?_
    · refine (borelClosure_le_iff isDescStronglyStable_borelGenWitnessIdeal).mpr fun α hα ↦ ?_
      rw [← mem_monomialUpperSet_iff, mem_monomialUpperSet_borelGenWitnessIdeal_iff]
      rcases hα with rfl | rfl | rfl <;> simp
    · rw [borelGenWitnessIdeal_eq_span_monomial, Ideal.span_le]
      rintro _ ⟨α, hα, rfl⟩
      rcases hα with rfl | rfl | rfl | rfl | rfl
      · have h31 : monomial (Finsupp.single (0 : Fin 2) 3 + Finsupp.single 1 1) (1 : ℚ) ∈
            borelClosure ℚ B :=
          monomial_mem_borelClosure_of_mem (Or.inl rfl)
        have hstep := (isDescStronglyStable_borelClosure ℚ B).exchange Fin.zero_lt_one
          (by simp) h31
        have heq : Finsupp.single (0 : Fin 2) 3 + Finsupp.single 1 1 -
            Finsupp.single 1 1 + Finsupp.single 0 1 = Finsupp.single 0 4 := by
          ext k; fin_cases k <;> simp
        rwa [heq] at hstep
      · exact monomial_mem_borelClosure_of_mem (Or.inl rfl)
      · have h14 : monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 4) (1 : ℚ) ∈
            borelClosure ℚ B :=
          monomial_mem_borelClosure_of_mem (Or.inr (Or.inl rfl))
        have hstep := (isDescStronglyStable_borelClosure ℚ B).exchange Fin.zero_lt_one
          (by simp) h14
        have heq : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 4 -
            Finsupp.single 1 1 + Finsupp.single 0 1 =
            Finsupp.single 0 2 + Finsupp.single 1 3 := by
          ext k; fin_cases k <;> simp
        rwa [heq] at hstep
      · exact monomial_mem_borelClosure_of_mem (Or.inr (Or.inl rfl))
      · exact monomial_mem_borelClosure_of_mem (Or.inr (Or.inr rfl))
  refine Set.Subset.antisymm
    (isDescStronglyStable_borelGenWitnessIdeal.minimalBorelExponents_subset_of_borelClosure_eq hcl)
    fun α hα ↦ ?_
  have hαU : α ∈ monomialUpperSet borelGenWitnessIdeal := by
    rw [mem_monomialUpperSet_borelGenWitnessIdeal_iff]
    rcases hα with rfl | rfl | rfl <;> simp
  refine (isDescStronglyStable_borelGenWitnessIdeal.mem_minimalBorelExponents_iff hαU).mpr
    fun q hq0 ↦ ?_
  rcases hα with rfl | rfl | rfl
  · fin_cases q
    · refine ⟨?_, fun hq ↦ ?_⟩ <;>
        rw [mem_monomialUpperSet_borelGenWitnessIdeal_iff] <;> simp
    · refine ⟨?_, fun hq ↦ absurd hq (by decide)⟩
      rw [mem_monomialUpperSet_borelGenWitnessIdeal_iff]
      simp
  · fin_cases q
    · refine ⟨?_, fun hq ↦ ?_⟩ <;>
        rw [mem_monomialUpperSet_borelGenWitnessIdeal_iff] <;> simp
    · refine ⟨?_, fun hq ↦ absurd hq (by decide)⟩
      rw [mem_monomialUpperSet_borelGenWitnessIdeal_iff]
      simp
  · fin_cases q
    · simp at hq0
    · refine ⟨?_, fun hq ↦ absurd hq (by decide)⟩
      rw [mem_monomialUpperSet_borelGenWitnessIdeal_iff]
      simp

/-- Negative benchmark check: `(4, 0)` is a minimal monomial exponent of `borelGenWitnessIdeal`
but is not a minimal Borel exponent (since `(4, 0) - e_0 + e_1 = (3, 1)` lies in the ideal). -/
theorem single_four_notMem_minimalBorelExponents_borelGenWitnessIdeal :
    Finsupp.single (0 : Fin 2) 4 ∉ minimalBorelExponents borelGenWitnessIdeal := by
  intro hmem
  have hmemU : Finsupp.single (0 : Fin 2) 4 ∈ monomialUpperSet borelGenWitnessIdeal := by
    rw [mem_monomialUpperSet_borelGenWitnessIdeal_iff]
    simp
  have hstep := ((isDescStronglyStable_borelGenWitnessIdeal.mem_minimalBorelExponents_iff
    hmemU).mp hmem 0 (by simp)).2 (by decide)
  rw [mem_monomialUpperSet_borelGenWitnessIdeal_iff] at hstep
  simp at hstep

end Witness

end PaperLib.MvPolynomial
