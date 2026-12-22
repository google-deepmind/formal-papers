module

public import PaperLib.Combinatorics.Enumerative.RectangularPartition
public import PaperLib.RingTheory.HabiroRing.QAnalogue

/-!
# Gaussian $q$-Binomial Coefficients and Rectangular Integer Partitions

Combinatorial interpretation of Gaussian $q$-binomial coefficients $\binom{a + b}{b}_q$ as the
rank-generating polynomial of rectangular integer partitions fitting inside a $b \times a$ bounding
box (Stanley, *Enumerative Combinatorics*, Vol. 1, Proposition 1.7.3):

- **Box of rectangular partitions**: `QAnalogue.rectBox b a`, the finite set of weakly decreasing
  $b$-tuples $\lambda : \mathrm{Fin}\, b \to \mathbb{N}$ bounded by $a$, with membership
  characterization `QAnalogue.mem_rectBox_iff` and zero-dimension evaluations
  `QAnalogue.rectBox_zero_left`, `QAnalogue.rectBox_zero_right`.
- **Fiber stratification**: explicit equivalence `QAnalogue.rectBoxSigmaEquiv` between
  `QAnalogue.rectBox b a` and $\Sigma_{k \le b a} \mathscr{P}_{b, a}(k)$, and weight-fiber
  decomposition formulas `QAnalogue.sum_rectBox_nsmul`, `QAnalogue.sum_rectBox_smul`, and
  `QAnalogue.sum_rectBox_mul`.
- **Recursive box decomposition**: partition of `QAnalogue.rectBox (b + 1) (a + 1)` into
  `QAnalogue.rectBoxLastZero b a` ($\lambda_b = 0$, bijective via `Fin.init` onto
  `QAnalogue.rectBox b (a + 1)` preserving weight) and `QAnalogue.rectBoxLastPos b a`
  ($\lambda_b \ge 1$, bijective via $\lambda_i \mapsto \lambda_i - 1$ onto
  `QAnalogue.rectBox (b + 1) a` decreasing weight by $b + 1$), yielding
  `QAnalogue.sum_rectBox_succ_succ` and `QAnalogue.card_rectBox_succ_succ`.
- **Gaussian $q$-binomial theorems**: `QAnalogue.qBinom_eq_sum_rectBox` and
  `QAnalogue.qBinom_eq_sum_card_rectPartitions` over any semiring, polynomial identities
  `QAnalogue.polyQBinom_eq_sum_rectBox`, `QAnalogue.polyQBinom_eq_sum_rectPartitions`, and
  `QAnalogue.coeff_polyQBinom_eq_card_rectPartitions`, the `Nat.Partition` form
  `QAnalogue.qBinom_eq_sum_card_partition`, and the $q = 1$ specialization
  `QAnalogue.card_rectBox_eq_choose`.
- **Concrete $2 \times 2$ witnesses**: `QAnalogue.polyQBinom_int_four_two`,
  `QAnalogue.card_rectBox_two_two`, `QAnalogue.card_rectPartitions_two_two_two`, and
  positive/negative tuple witnesses in `QAnalogue.exists_rectBox_two_two_witness`.

## References

* Alex Bouquet, Andrés R. Vindas-Meléndez, *Combinatorial Results on Barcode Lattices*,
  arXiv:2312.08705 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace QAnalogue

open scoped Finset Polynomial

/-! ### Box of Rectangular Partitions and Fiber Stratification -/

section RectBox

/-- The finite set of all weakly decreasing `b`-tuples `lam : Fin b → ℕ` bounded by `a`,
modeling all rectangular integer partitions fitting inside a `b × a` bounding box. -/
@[expose] def rectBox (b a : ℕ) : Finset (Fin b → ℕ) :=
  (Fintype.piFinset fun _ : Fin b ↦ Finset.Iic a).filter Antitone

/-- Definitional unfolding of `rectBox`. -/
theorem rectBox_def (b a : ℕ) :
    rectBox b a = (Fintype.piFinset fun _ : Fin b ↦ Finset.Iic a).filter Antitone := rfl

/-- Membership characterization for `rectBox b a`. -/
@[simp, grind =]
theorem mem_rectBox_iff {b a : ℕ} {lam : Fin b → ℕ} :
    lam ∈ rectBox b a ↔ Antitone lam ∧ ∀ i, lam i ≤ a := by
  simp only [rectBox_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic]
  exact and_comm

/-- For `b = 0`, `rectBox 0 a` is the singleton `{fun _ ↦ 0}`. -/
@[simp, grind =]
theorem rectBox_zero_left (a : ℕ) : rectBox 0 a = {fun _ ↦ 0} := by
  ext lam
  simp only [mem_rectBox_iff, Finset.mem_singleton]
  refine ⟨fun _ ↦ funext fun i ↦ i.elim0, ?_⟩
  rintro rfl
  exact ⟨fun i _ _ ↦ i.elim0, fun i ↦ i.elim0⟩

/-- For `a = 0`, `rectBox b 0` is the singleton `{fun _ ↦ 0}`. -/
@[simp, grind =]
theorem rectBox_zero_right (b : ℕ) : rectBox b 0 = {fun _ ↦ 0} := by
  ext lam
  simp only [mem_rectBox_iff, Nat.le_zero, Finset.mem_singleton]
  refine ⟨fun ⟨_, h0⟩ ↦ funext h0, ?_⟩
  rintro rfl
  exact ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ rfl⟩

/-- A tuple `lam` belongs to `rectPartitions b a k` if and only if it belongs to `rectBox b a`
and has coordinate sum `k`. -/
theorem mem_rectPartitions_iff_mem_rectBox {b a k : ℕ} {lam : Fin b → ℕ} :
    lam ∈ rectPartitions b a k ↔ lam ∈ rectBox b a ∧ ∑ i, lam i = k := by
  simp only [mem_rectPartitions_iff, isRectPartition_iff, mem_rectBox_iff, and_assoc]

/-- Every rectangular partition in `rectBox b a` has coordinate sum at most `b * a`. -/
theorem sum_le_mul_of_mem_rectBox {b a : ℕ} {lam : Fin b → ℕ} (h : lam ∈ rectBox b a) :
    ∑ i, lam i ≤ b * a :=
  (isRectPartition_iff.mpr ⟨(mem_rectBox_iff.mp h).1, (mem_rectBox_iff.mp h).2, rfl⟩).sum_le_mul

/-- Canonical fiber equivalence between `rectBox b a` and the disjoint union of
`rectPartitions b a k` over weights `k : Fin (b * a + 1)`. -/
def rectBoxSigmaEquiv (b a : ℕ) :
    rectBox b a ≃ Σ k : Fin (b * a + 1), rectPartitions b a k where
  toFun lam :=
    ⟨⟨∑ i, lam.val i, Nat.lt_succ_of_le (sum_le_mul_of_mem_rectBox lam.property)⟩,
     ⟨lam.val, mem_rectPartitions_iff_mem_rectBox.mpr ⟨lam.property, rfl⟩⟩⟩
  invFun p := ⟨p.2.val, (mem_rectPartitions_iff_mem_rectBox.mp p.2.property).1⟩
  left_inv _ := Subtype.ext rfl
  right_inv p := by
    rcases p with ⟨⟨k, hk⟩, ⟨lam, hlam⟩⟩
    have hsum : ∑ i, lam i = k := (mem_rectPartitions_iff_mem_rectBox.mp hlam).2
    refine Sigma.ext (Fin.ext hsum) ?_
    cases hsum
    rfl

/-- Forward first-coordinate evaluation of `rectBoxSigmaEquiv`. -/
@[simp]
theorem rectBoxSigmaEquiv_apply_fst_val (b a : ℕ) (lam : rectBox b a) :
    ((rectBoxSigmaEquiv b a lam).1 : ℕ) = ∑ i, (lam : Fin b → ℕ) i := by rfl

/-- Forward second-coordinate evaluation of `rectBoxSigmaEquiv`. -/
@[simp]
theorem rectBoxSigmaEquiv_apply_snd_coe (b a : ℕ) (lam : rectBox b a) :
    ((rectBoxSigmaEquiv b a lam).2 : Fin b → ℕ) = lam := by rfl

/-- Inverse evaluation of `rectBoxSigmaEquiv`. -/
@[simp]
theorem rectBoxSigmaEquiv_symm_apply_coe (b a : ℕ)
    (p : Σ k : Fin (b * a + 1), rectPartitions b a k) :
    ((rectBoxSigmaEquiv b a).symm p : Fin b → ℕ) = p.2 := by rfl

/-- Fiber decomposition of a weight-dependent sum over `rectBox b a` in any additive commutative
monoid `M`. -/
theorem sum_rectBox_nsmul {M : Type*} [AddCommMonoid M] (b a : ℕ) (f : ℕ → M) :
    ∑ lam ∈ rectBox b a, f (∑ i, lam i) =
      ∑ k ∈ Finset.range (b * a + 1), #(rectPartitions b a k) • f k := by
  rw [← Finset.sum_coe_sort (rectBox b a)]
  rw [Fintype.sum_equiv (rectBoxSigmaEquiv b a) (fun lam ↦ f (∑ i, lam.val i))
    (fun p ↦ f (p.1 : ℕ)) fun _ ↦ rfl]
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, ← Fin.sum_univ_eq_sum_range]

/-- Fiber decomposition of a weight-dependent sum over `rectBox b a` weighted by `R`-scalar
multiplication over any semiring `R` and `R`-module `M`. -/
theorem sum_rectBox_smul (R : Type*) {M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (b a : ℕ) (f : ℕ → M) :
    ∑ lam ∈ rectBox b a, f (∑ i, lam i) =
      ∑ k ∈ Finset.range (b * a + 1), (#(rectPartitions b a k) : R) • f k := by
  simp only [Nat.cast_smul_eq_nsmul]
  exact sum_rectBox_nsmul b a f

/-- Fiber decomposition of a weight-dependent sum over `rectBox b a` in any semiring `R`. -/
theorem sum_rectBox_mul {R : Type*} [Semiring R] (b a : ℕ) (f : ℕ → R) :
    ∑ lam ∈ rectBox b a, f (∑ i, lam i) =
      ∑ k ∈ Finset.range (b * a + 1), (#(rectPartitions b a k) : R) * f k := by
  simpa only [smul_eq_mul] using sum_rectBox_smul R b a f

end RectBox

/-! ### Recursive Decomposition of `rectBox (b + 1) (a + 1)` -/

section RecursiveDecomp

/-- Rectangular partitions in `rectBox (b + 1) (a + 1)` whose final part equals `0`. -/
@[expose] def rectBoxLastZero (b a : ℕ) : Finset (Fin (b + 1) → ℕ) :=
  (rectBox (b + 1) (a + 1)).filter fun lam ↦ lam (Fin.last b) = 0

/-- Definitional unfolding of `rectBoxLastZero`. -/
theorem rectBoxLastZero_def (b a : ℕ) :
    rectBoxLastZero b a = (rectBox (b + 1) (a + 1)).filter fun lam ↦ lam (Fin.last b) = 0 := rfl

/-- Membership characterization for `rectBoxLastZero b a`. -/
@[simp, grind =]
theorem mem_rectBoxLastZero_iff {b a : ℕ} {lam : Fin (b + 1) → ℕ} :
    lam ∈ rectBoxLastZero b a ↔ lam ∈ rectBox (b + 1) (a + 1) ∧ lam (Fin.last b) = 0 := by
  simp only [rectBoxLastZero_def, Finset.mem_filter]

/-- Rectangular partitions in `rectBox (b + 1) (a + 1)` whose final part is at least `1`. -/
@[expose] def rectBoxLastPos (b a : ℕ) : Finset (Fin (b + 1) → ℕ) :=
  (rectBox (b + 1) (a + 1)).filter fun lam ↦ 1 ≤ lam (Fin.last b)

/-- Definitional unfolding of `rectBoxLastPos`. -/
theorem rectBoxLastPos_def (b a : ℕ) :
    rectBoxLastPos b a = (rectBox (b + 1) (a + 1)).filter fun lam ↦ 1 ≤ lam (Fin.last b) := rfl

/-- Membership characterization for `rectBoxLastPos b a`. -/
@[simp, grind =]
theorem mem_rectBoxLastPos_iff {b a : ℕ} {lam : Fin (b + 1) → ℕ} :
    lam ∈ rectBoxLastPos b a ↔ lam ∈ rectBox (b + 1) (a + 1) ∧ 1 ≤ lam (Fin.last b) := by
  simp only [rectBoxLastPos_def, Finset.mem_filter]

/-- `rectBoxLastZero b a` and `rectBoxLastPos b a` are disjoint. -/
theorem disjoint_rectBoxLastZero_rectBoxLastPos (b a : ℕ) :
    Disjoint (rectBoxLastZero b a) (rectBoxLastPos b a) := by
  rw [Finset.disjoint_left]
  intro lam h0 h1
  have := (mem_rectBoxLastZero_iff.mp h0).2
  have := (mem_rectBoxLastPos_iff.mp h1).2
  omega

/-- `rectBox (b + 1) (a + 1)` is the union of `rectBoxLastZero b a` and `rectBoxLastPos b a`. -/
theorem rectBoxLastZero_union_rectBoxLastPos (b a : ℕ) :
    rectBoxLastZero b a ∪ rectBoxLastPos b a = rectBox (b + 1) (a + 1) := by
  ext lam
  simp only [Finset.mem_union, mem_rectBoxLastZero_iff, mem_rectBoxLastPos_iff]
  rcases Nat.eq_zero_or_pos (lam (Fin.last b)) with h0 | hpos
  · simp [h0]
  · simp [hpos.ne', Nat.succ_le_of_lt hpos]

private theorem antitone_snoc_zero {b : ℕ} {mu : Fin b → ℕ} (hanti : Antitone mu) :
    Antitone (Fin.snoc mu 0) := by
  intro i j hij
  cases j using Fin.lastCases with
  | last => simp
  | cast j' =>
    cases i using Fin.lastCases with
    | last => exact absurd hij (Fin.castSucc_lt_last j').not_ge
    | cast i' =>
      simpa only [Fin.snoc_castSucc] using hanti (Fin.castSucc_le_castSucc_iff.mp hij)

/-- Bijection from `rectBoxLastZero b a` onto `rectBox b (a + 1)` given by `Fin.init`, with
inverse `Fin.snoc · 0`. -/
def rectBoxLastZeroEquiv (b a : ℕ) : rectBoxLastZero b a ≃ rectBox b (a + 1) where
  toFun lam :=
    let hlam := mem_rectBox_iff.mp (mem_rectBoxLastZero_iff.mp lam.property).1
    ⟨Fin.init lam.val, mem_rectBox_iff.mpr
      ⟨fun _ _ hij ↦ hlam.1 (Fin.castSucc_le_castSucc_iff.mpr hij),
       fun i ↦ hlam.2 i.castSucc⟩⟩
  invFun mu :=
    let hmu := mem_rectBox_iff.mp mu.property
    ⟨Fin.snoc mu.val 0, mem_rectBoxLastZero_iff.mpr
      ⟨mem_rectBox_iff.mpr
        ⟨antitone_snoc_zero hmu.1,
         Fin.lastCases (by simp) fun i ↦ by simpa using hmu.2 i⟩,
       by simp⟩⟩
  left_inv lam := by
    apply Subtype.ext
    have h0 : lam.val (Fin.last b) = 0 := (mem_rectBoxLastZero_iff.mp lam.property).2
    simpa [h0] using Fin.snoc_init_self lam.val
  right_inv mu := Subtype.ext (by simp)

/-- Forward evaluation of `rectBoxLastZeroEquiv`. -/
@[simp]
theorem rectBoxLastZeroEquiv_apply_coe (b a : ℕ) (lam : rectBoxLastZero b a) :
    (rectBoxLastZeroEquiv b a lam : Fin b → ℕ) = Fin.init (lam : Fin (b + 1) → ℕ) := by rfl

/-- Inverse evaluation of `rectBoxLastZeroEquiv`. -/
@[simp]
theorem rectBoxLastZeroEquiv_symm_apply_coe (b a : ℕ) (mu : rectBox b (a + 1)) :
    ((rectBoxLastZeroEquiv b a).symm mu : Fin (b + 1) → ℕ) = Fin.snoc (mu : Fin b → ℕ) 0 := by rfl

/-- `rectBoxLastZeroEquiv` preserves the coordinate sum. -/
theorem sum_rectBoxLastZeroEquiv (b a : ℕ) (lam : rectBoxLastZero b a) :
    ∑ i, (rectBoxLastZeroEquiv b a lam : Fin b → ℕ) i = ∑ i, (lam : Fin (b + 1) → ℕ) i := by
  have h0 : (lam : Fin (b + 1) → ℕ) (Fin.last b) = 0 := (mem_rectBoxLastZero_iff.mp lam.property).2
  rw [Fin.sum_univ_castSucc, h0, add_zero]
  rfl

/-- Inverse `rectBoxLastZeroEquiv` preserves the coordinate sum. -/
theorem sum_rectBoxLastZeroEquiv_symm (b a : ℕ) (mu : rectBox b (a + 1)) :
    ∑ i, ((rectBoxLastZeroEquiv b a).symm mu : Fin (b + 1) → ℕ) i =
      ∑ i, (mu : Fin b → ℕ) i := by
  simp [Fin.sum_univ_castSucc]

/-- Bijection from `rectBoxLastPos b a` onto `rectBox (b + 1) a` given by subtracting `1` from
every entry, with inverse adding `1` to every entry. -/
def rectBoxLastPosEquiv (b a : ℕ) : rectBoxLastPos b a ≃ rectBox (b + 1) a where
  toFun lam :=
    let hlam := mem_rectBox_iff.mp (mem_rectBoxLastPos_iff.mp lam.property).1
    ⟨fun i ↦ lam.val i - 1, mem_rectBox_iff.mpr
      ⟨fun _ _ hij ↦ Nat.sub_le_sub_right (hlam.1 hij) 1,
       fun i ↦ Nat.sub_le_of_le_add (hlam.2 i)⟩⟩
  invFun mu :=
    let hmu := mem_rectBox_iff.mp mu.property
    ⟨fun i ↦ mu.val i + 1, mem_rectBoxLastPos_iff.mpr
      ⟨mem_rectBox_iff.mpr
        ⟨fun _ _ hij ↦ Nat.add_le_add_right (hmu.1 hij) 1,
         fun i ↦ Nat.add_le_add_right (hmu.2 i) 1⟩,
       Nat.le_add_left 1 _⟩⟩
  left_inv lam := by
    apply Subtype.ext
    funext i
    have hlam := mem_rectBoxLastPos_iff.mp lam.property
    have hanti := (mem_rectBox_iff.mp hlam.1).1
    have hge : 1 ≤ lam.val i := hlam.2.trans (hanti (Fin.le_last i))
    exact Nat.sub_add_cancel hge
  right_inv _ := Subtype.ext (funext fun _ ↦ Nat.add_sub_cancel _ 1)

/-- Forward evaluation of `rectBoxLastPosEquiv`. -/
@[simp]
theorem rectBoxLastPosEquiv_apply_coe (b a : ℕ) (lam : rectBoxLastPos b a) :
    (rectBoxLastPosEquiv b a lam : Fin (b + 1) → ℕ) = fun i ↦ (lam : Fin (b + 1) → ℕ) i - 1 := by
  rfl

/-- Inverse evaluation of `rectBoxLastPosEquiv`. -/
@[simp]
theorem rectBoxLastPosEquiv_symm_apply_coe (b a : ℕ) (mu : rectBox (b + 1) a) :
    ((rectBoxLastPosEquiv b a).symm mu : Fin (b + 1) → ℕ) =
      fun i ↦ (mu : Fin (b + 1) → ℕ) i + 1 := by rfl

/-- `rectBoxLastPosEquiv` decreases the coordinate sum by `b + 1`. -/
theorem sum_rectBoxLastPosEquiv (b a : ℕ) (lam : rectBoxLastPos b a) :
    ∑ i, (rectBoxLastPosEquiv b a lam : Fin (b + 1) → ℕ) i + (b + 1) =
      ∑ i, (lam : Fin (b + 1) → ℕ) i := by
  have hlam := mem_rectBoxLastPos_iff.mp lam.property
  have hanti := (mem_rectBox_iff.mp hlam.1).1
  rw [rectBoxLastPosEquiv_apply_coe]
  calc ∑ i : Fin (b + 1), ((lam : Fin (b + 1) → ℕ) i - 1) + (b + 1)
      = ∑ i : Fin (b + 1), ((lam : Fin (b + 1) → ℕ) i - 1) + ∑ _ : Fin (b + 1), 1 := by simp
    _ = ∑ i : Fin (b + 1), (((lam : Fin (b + 1) → ℕ) i - 1) + 1) := by
          rw [Finset.sum_add_distrib]
    _ = ∑ i : Fin (b + 1), (lam : Fin (b + 1) → ℕ) i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact Nat.sub_add_cancel (hlam.2.trans (hanti (Fin.le_last i)))

/-- Inverse `rectBoxLastPosEquiv` increases the coordinate sum by `b + 1`. -/
theorem sum_rectBoxLastPosEquiv_symm (b a : ℕ) (mu : rectBox (b + 1) a) :
    ∑ i, ((rectBoxLastPosEquiv b a).symm mu : Fin (b + 1) → ℕ) i =
      (b + 1) + ∑ i, (mu : Fin (b + 1) → ℕ) i := by
  simp [Finset.sum_add_distrib, add_comm]

/-- Combined recursive bijection decomposing `rectBox (b + 1) (a + 1)` into the disjoint sum of
`rectBox b (a + 1)` and `rectBox (b + 1) a`. -/
noncomputable def rectBoxSuccSuccEquiv (b a : ℕ) :
    rectBox (b + 1) (a + 1) ≃ rectBox b (a + 1) ⊕ rectBox (b + 1) a :=
  let e0 := rectBoxLastZeroEquiv b a
  let e1 := rectBoxLastPosEquiv b a
  { toFun := fun lam ↦
      if h : lam.val (Fin.last b) = 0 then
        Sum.inl (e0 ⟨lam.val, mem_rectBoxLastZero_iff.mpr ⟨lam.property, h⟩⟩)
      else
        Sum.inr (e1 ⟨lam.val, mem_rectBoxLastPos_iff.mpr ⟨lam.property, Nat.one_le_iff_ne_zero.mpr
            h⟩⟩)
    invFun := fun s ↦ match s with
      | Sum.inl mu => ⟨(e0.symm mu).val, (mem_rectBoxLastZero_iff.mp (e0.symm mu).property).1⟩
      | Sum.inr nu => ⟨(e1.symm nu).val, (mem_rectBoxLastPos_iff.mp (e1.symm nu).property).1⟩
    left_inv := fun lam ↦ by
      dsimp only
      split_ifs <;> simp only [Equiv.symm_apply_apply]
    right_inv := fun s ↦ by
      rcases s with mu | nu <;> dsimp only <;> split_ifs with h
      · exact congrArg Sum.inl (e0.apply_symm_apply mu)
      · exact absurd (mem_rectBoxLastZero_iff.mp (e0.symm mu).property).2 h
      · have h1 := (mem_rectBoxLastPos_iff.mp (e1.symm nu).property).2
        omega
      · exact congrArg Sum.inr (e1.apply_symm_apply nu) }

/-- Inverse evaluation of `rectBoxSuccSuccEquiv` on the left summand (`Sum.inl`). -/
@[simp]
theorem rectBoxSuccSuccEquiv_symm_inl_coe (b a : ℕ) (mu : rectBox b (a + 1)) :
    ((rectBoxSuccSuccEquiv b a).symm (Sum.inl mu) : Fin (b + 1) → ℕ) =
      Fin.snoc (mu : Fin b → ℕ) 0 := by rfl

/-- Inverse evaluation of `rectBoxSuccSuccEquiv` on the right summand (`Sum.inr`). -/
@[simp]
theorem rectBoxSuccSuccEquiv_symm_inr_coe (b a : ℕ) (nu : rectBox (b + 1) a) :
    ((rectBoxSuccSuccEquiv b a).symm (Sum.inr nu) : Fin (b + 1) → ℕ) =
      fun i ↦ (nu : Fin (b + 1) → ℕ) i + 1 := by rfl

/-- Forward evaluation of `rectBoxSuccSuccEquiv` when the last entry is `0`. -/
theorem rectBoxSuccSuccEquiv_apply_of_last_eq_zero (b a : ℕ) (lam : rectBox (b + 1) (a + 1))
    (h0 : (lam : Fin (b + 1) → ℕ) (Fin.last b) = 0) :
    rectBoxSuccSuccEquiv b a lam =
      Sum.inl (rectBoxLastZeroEquiv b a
        ⟨lam.val, mem_rectBoxLastZero_iff.mpr ⟨lam.property, h0⟩⟩) := by
  dsimp [rectBoxSuccSuccEquiv]
  split_ifs
  rfl

/-- Forward evaluation of `rectBoxSuccSuccEquiv` when the last entry is positive. -/
theorem rectBoxSuccSuccEquiv_apply_of_last_pos (b a : ℕ) (lam : rectBox (b + 1) (a + 1))
    (h1 : 1 ≤ (lam : Fin (b + 1) → ℕ) (Fin.last b)) :
    rectBoxSuccSuccEquiv b a lam =
      Sum.inr (rectBoxLastPosEquiv b a
        ⟨lam.val, mem_rectBoxLastPos_iff.mpr ⟨lam.property, h1⟩⟩) := by
  dsimp [rectBoxSuccSuccEquiv]
  split_ifs with h0
  · omega
  · rfl

/-- Recursive sum identity over `rectBox (b + 1) (a + 1)` into `rectBox b (a + 1)` and
`rectBox (b + 1) a`. -/
theorem sum_rectBox_succ_succ {M : Type*} [AddCommMonoid M] (b a : ℕ)
    (g : (Fin (b + 1) → ℕ) → M) :
    ∑ lam ∈ rectBox (b + 1) (a + 1), g lam =
      (∑ mu ∈ rectBox b (a + 1), g (Fin.snoc mu 0)) +
        ∑ nu ∈ rectBox (b + 1) a, g (fun i ↦ nu i + 1) := by
  rw [← rectBoxLastZero_union_rectBoxLastPos b a,
    Finset.sum_union (disjoint_rectBoxLastZero_rectBoxLastPos b a)]
  congr 1
  · rw [← Finset.sum_coe_sort (rectBoxLastZero b a), ← Finset.sum_coe_sort (rectBox b (a + 1))]
    exact Fintype.sum_equiv (rectBoxLastZeroEquiv b a) _ (fun mu ↦ g
        (Fin.snoc mu.val 0)) fun lam ↦ by
      have h0 : lam.val (Fin.last b) = 0 := (mem_rectBoxLastZero_iff.mp lam.property).2
      rw [rectBoxLastZeroEquiv_apply_coe, show Fin.snoc (Fin.init lam.val) 0 = lam.val by
        simpa [h0] using Fin.snoc_init_self lam.val]
  · rw [← Finset.sum_coe_sort (rectBoxLastPos b a), ← Finset.sum_coe_sort (rectBox (b + 1) a)]
    exact Fintype.sum_equiv (rectBoxLastPosEquiv b a) _ (fun nu ↦ g (fun i ↦ nu.val i + 1))
      fun lam ↦ by
        have hlam := mem_rectBoxLastPos_iff.mp lam.property
        have hanti := (mem_rectBox_iff.mp hlam.1).1
        rw [rectBoxLastPosEquiv_apply_coe]
        congr 1
        funext i
        exact (Nat.sub_add_cancel (hlam.2.trans (hanti (Fin.le_last i)))).symm

/-- Pascal recurrence for the cardinality of `rectBox (b + 1) (a + 1)`. -/
theorem card_rectBox_succ_succ (b a : ℕ) :
    #(rectBox (b + 1) (a + 1)) = #(rectBox b (a + 1)) + #(rectBox (b + 1) a) := by
  simpa using sum_rectBox_succ_succ b a (fun _ ↦ (1 : ℕ))

end RecursiveDecomp

/-! ### Gaussian $q$-Binomial Coefficients as Rank-Generating Polynomials -/

/-- **Stanley EC1 Proposition 1.7.3 (box form)**: over any semiring `R`, the Gaussian
$q$-binomial coefficient $\binom{a + b}{b}_q$ equals $\sum_{\lambda \in \mathscr{B}_{b, a}}
q^{\sum_i \lambda_i}$. -/
theorem qBinom_eq_sum_rectBox {R : Type*} [Semiring R] (q : R) (a b : ℕ) :
    qBinom q (a + b) b = ∑ lam ∈ rectBox b a, q ^ (∑ i, lam i) := by
  induction b generalizing a with
  | zero => simp
  | succ b ihb =>
    induction a with
    | zero => simp
    | succ a iha =>
      rw [show a + 1 + (b + 1) = (a + b + 1) + 1 by omega, qBinom_succ_succ]
      rw [show a + b + 1 = a + (b + 1) by omega, iha]
      rw [show a + (b + 1) = (a + 1) + b by omega, ihb (a + 1)]
      rw [sum_rectBox_succ_succ b a (fun lam ↦ q ^ (∑ i, lam i)),
        add_comm (∑ mu ∈ rectBox b (a + 1), _)]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun nu _ ↦ ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one, add_comm _ (b + 1), ← pow_add]
      · refine Finset.sum_congr rfl fun mu _ ↦ ?_
        simp [Fin.sum_univ_castSucc]

/-- Variant of `QAnalogue.qBinom_eq_sum_rectBox` indexed by `k ≤ n`. -/
theorem qBinom_eq_sum_rectBox_of_le {R : Type*} [Semiring R] (q : R) {n k : ℕ} (hkn : k ≤ n) :
    qBinom q n k = ∑ lam ∈ rectBox k (n - k), q ^ (∑ i, lam i) := by
  have h := qBinom_eq_sum_rectBox q (n - k) k
  rwa [Nat.sub_add_cancel hkn] at h

/-- **Stanley EC1 Proposition 1.7.3 (fiber-count form)**: over any semiring `R`,
$\binom{a + b}{b}_q = \sum_{k = 0}^{b a} \#\mathscr{P}_{b, a}(k) \cdot q^k$. -/
theorem qBinom_eq_sum_card_rectPartitions {R : Type*} [Semiring R] (q : R) (a b : ℕ) :
    qBinom q (a + b) b =
      ∑ k ∈ Finset.range (b * a + 1), (#(rectPartitions b a k) : R) * q ^ k := by
  rw [qBinom_eq_sum_rectBox, sum_rectBox_mul b a (fun k ↦ q ^ k)]

/-- Polynomial box identity in `R[X]` over any semiring `R`:
$\binom{a + b}{b}_X = \sum_{\lambda \in \mathscr{B}_{b, a}} X^{\sum_i \lambda_i}$. -/
theorem polyQBinom_eq_sum_rectBox (R : Type*) [Semiring R] (a b : ℕ) :
    polyQBinom R (a + b) b = ∑ lam ∈ rectBox b a, Polynomial.X ^ (∑ i, lam i) := by
  rw [polyQBinom_def, qBinom_eq_sum_rectBox]

/-- Polynomial fiber-count identity in `R[X]` over any semiring `R`:
$\binom{a + b}{b}_X = \sum_{k = 0}^{b a} C(\#\mathscr{P}_{b, a}(k)) X^k$. -/
theorem polyQBinom_eq_sum_rectPartitions (R : Type*) [Semiring R] (a b : ℕ) :
    polyQBinom R (a + b) b =
      ∑ k ∈ Finset.range (b * a + 1),
        Polynomial.C (#(rectPartitions b a k) : R) * Polynomial.X ^ k := by
  rw [polyQBinom_def, qBinom_eq_sum_card_rectPartitions]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_natCast]

/-- Every coefficient $[X^k] \binom{a + b}{b}_X$ equals the number of rectangular partitions of `k`
inside a `b × a` box, for all `k : ℕ` over any semiring `R`. -/
theorem coeff_polyQBinom_eq_card_rectPartitions (R : Type*) [Semiring R] (a b k : ℕ) :
    (polyQBinom R (a + b) b).coeff k = (#(rectPartitions b a k) : R) := by
  rw [polyQBinom_eq_sum_rectPartitions, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow, eq_comm (a := k)]
  rw [Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · have hlt : b * a < k := by rw [Finset.mem_range] at hk; omega
    rw [card_rectPartitions_eq_zero_of_mul_lt hlt, Nat.cast_zero]

/-- **Stanley EC1 Proposition 1.7.3 (`Nat.Partition` form)**: over any semiring `R`,
$\binom{a + b}{b}_q$ enumerates integer partitions of $k$ with at most $b$ parts each at most
$a$. -/
theorem qBinom_eq_sum_card_partition {R : Type*} [Semiring R] (q : R) (a b : ℕ) :
    qBinom q (a + b) b =
      ∑ k ∈ Finset.range (b * a + 1),
        (#{μ : Nat.Partition k | μ.parts.card ≤ b ∧ ∀ x ∈ μ.parts, x ≤ a} : R) * q ^ k := by
  rw [qBinom_eq_sum_card_rectPartitions]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [card_rectPartitions_eq_card_partition]

/-- Every coefficient of `polyQBinom ℤ n k` is nonnegative. -/
theorem coeff_polyQBinom_int_nonneg (n k d : ℕ) : 0 ≤ (polyQBinom ℤ n k).coeff d := by
  rw [← map_polyQBinom (Nat.castRingHom ℤ) n k, Polynomial.coeff_map]
  exact Nat.cast_nonneg _

/-- Specialization at `q = 1`: `#(rectBox b a) = (a + b).choose b`. -/
theorem card_rectBox_eq_choose (b a : ℕ) : #(rectBox b a) = (a + b).choose b := by
  have h := qBinom_eq_sum_rectBox (1 : ℕ) a b
  rw [qBinom_one_left] at h
  simpa using h.symm

/-- Total count of rectangular partitions across all weights `0 ≤ k ≤ b * a` equals
`(a + b).choose b`. -/
theorem sum_card_rectPartitions_eq_choose (b a : ℕ) :
    ∑ k ∈ Finset.range (b * a + 1), #(rectPartitions b a k) = (a + b).choose b := by
  have h := qBinom_eq_sum_card_rectPartitions (1 : ℕ) a b
  rw [qBinom_one_left] at h
  simpa using h.symm

/-! ### Concrete $2 \times 2$ Box Evaluation and Separation Witnesses -/

section Witnesses

/-- Concrete evaluation $\binom{4}{2}_q = 1 + q + 2 q^2 + q^3 + q^4$ over any semiring `R`. -/
theorem qBinom_four_two {R : Type*} [Semiring R] (q : R) :
    qBinom q 4 2 = 1 + q + 2 * q ^ 2 + q ^ 3 + q ^ 4 := by
  have h22 : qBinom q 2 2 = 1 := qBinom_self q 2
  have h21 : qBinom q 2 1 = 1 + q := by
    rw [qBinom_one_right, qInt_succ, qInt_one_right, pow_one]
  have h31 : qBinom q 3 1 = 1 + q + q ^ 2 := by
    rw [qBinom_one_right, qInt_succ, ← qBinom_one_right, h21]
  have h32 : qBinom q 3 2 = q ^ 2 + 1 + q := by
    rw [qBinom_succ_succ, h22, h21, mul_one, add_assoc]
  rw [qBinom_succ_succ, h32, h31, two_mul (q ^ 2)]
  simp only [show (1 : ℕ) + 1 = 2 from rfl, mul_add, mul_one, ← pow_add, ← pow_succ]
  rw [show 2 + 2 = 4 from rfl, show 1 + 2 = 3 from rfl]
  ac_rfl

/-- Universal $2 \times 2$ polynomial evaluation
$\binom{4}{2}_X = 1 + X + 2 X^2 + X^3 + X^4 \in R[X]$ over any semiring `R`. -/
theorem polyQBinom_four_two (R : Type*) [Semiring R] :
    polyQBinom R 4 2 =
      1 + Polynomial.X + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
  rw [polyQBinom_def, qBinom_four_two]

/-- Concrete integer polynomial evaluation
$\binom{4}{2}_X = 1 + X + 2 X^2 + X^3 + X^4 \in \mathbb{Z}[X]$. -/
theorem polyQBinom_int_four_two :
    polyQBinom ℤ 4 2 =
      1 + Polynomial.X + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 :=
  polyQBinom_four_two ℤ

/-- Exact cardinality of the `2 × 2` partition box: `#(rectBox 2 2) = 6`. -/
theorem card_rectBox_two_two : #(rectBox 2 2) = 6 := by
  rw [card_rectBox_eq_choose]
  decide

/-- Exact fiber count of weight-`2` partitions in the `2 × 2` box: `#(rectPartitions 2 2 2) = 2`. -/
theorem card_rectPartitions_two_two_two : #(rectPartitions 2 2 2) = 2 := by
  have h := coeff_polyQBinom_eq_card_rectPartitions ℤ 2 2 2
  rw [polyQBinom_int_four_two] at h
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
    Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow] at h
  norm_num at h
  omega

/-- Non-vacuity and negative witnesses for `rectBox 2 2`: both `![2, 0]` and `![1, 1]` belong to
`rectBox 2 2`, whereas non-antitone `![1, 2]` and height-violating `![3, 0]` lie outside it. -/
theorem exists_rectBox_two_two_witness :
    Nontrivial (Fin 2) ∧
      (![2, 0] : Fin 2 → ℕ) ∈ rectBox 2 2 ∧
      (![1, 1] : Fin 2 → ℕ) ∈ rectBox 2 2 ∧
      (![2, 0] : Fin 2 → ℕ) ≠ ![1, 1] ∧
      (![1, 2] : Fin 2 → ℕ) ∉ rectBox 2 2 ∧
      (![3, 0] : Fin 2 → ℕ) ∉ rectBox 2 2 := by
  refine ⟨inferInstance, ?_, ?_, by decide, ?_, ?_⟩
  · rw [mem_rectBox_iff]
    refine ⟨fun i j hij ↦ ?_, fun i ↦ by fin_cases i <;> decide⟩
    fin_cases i <;> fin_cases j <;> simp_all
  · rw [mem_rectBox_iff]
    refine ⟨fun i j hij ↦ ?_, fun i ↦ by fin_cases i <;> decide⟩
    fin_cases i <;> fin_cases j <;> simp_all
  · rw [mem_rectBox_iff]
    intro ⟨hanti, _⟩
    exact absurd (hanti (by decide : (0 : Fin 2) ≤ 1)) (by decide)
  · rw [mem_rectBox_iff]
    intro ⟨_, hle⟩
    exact absurd (hle 0) (by decide)

end Witnesses

end QAnalogue
