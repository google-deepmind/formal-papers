module

public import PaperLib.Analysis.FixedPoint.Basic
public import TauCeti.Algebra.BigOperators.Finset.PartialSum

/-!
# Consecutive-Difference Coordinates for Anderson Acceleration

This module develops the Fang–Saad / Walker–Ni consecutive-difference coordinate reformulation of
Anderson acceleration at natural algebraic generality over additive monoids, rings, and modules,
together with its unconstrained Hilbert least-squares theory over real inner-product forms.

## Main declarations

- `andersonWeightToDiff`, `andersonWeightToDiff_eq_prefixSum`, `andersonDiffToWeight`,
  `sum_andersonDiffToWeight`, `isAffineWeight_andersonDiffToWeight`, `andersonDiffUnitSumEquiv`,
  `andersonDiffWeightEquiv`: prefix-sum coordinates $\theta_i = \sum_{r \le i} \alpha_r$, bridge to
  `TauCeti.prefixSum`, consecutive-difference weights $\alpha_0 = \theta_0$,
  $\alpha_j = \theta_j - \theta_{j-1}$, $\alpha_m = 1 - \theta_{m-1}$, and canonical bijections
  between $R^m$ and the unit-sum affine hyperplane
  $\{\alpha \in R^{m+1} \mid \sum_{j=0}^m \alpha_j = 1\}$.
- `sum_andersonDiffToWeight_smul`, `span_range_succ_sub_castSucc_eq`, `andersonDiffStep`,
  `affineComb_andersonDiffToWeight`, `andersonDiffStep_eq_andersonStep_one`,
  `andersonStep_andersonDiffToWeight`: summation-by-parts identities, equality of consecutive- and
  anchored-difference spans, undamped and damped step formulas in consecutive-difference
  coordinates, and fixed-point preservation.
- `IsAndersonDiffMinimizer`, `isAndersonDiffMinimizer_iff_isAndersonMinimizer`,
  `isAndersonDiffMinimizer_iff_forall_apply_sub_eq_zero`, `exists_isAndersonDiffMinimizer`,
  `andersonDiffMinimizer`, `IsAndersonDiffMinimizer.eq_of_linearIndependent`,
  `existsUnique_isAndersonDiffMinimizer_of_linearIndependent`: equivalence between unconstrained
  consecutive-difference minimization and unit-sum Anderson minimization, consecutive-difference
  normal equations, unconditional existence, and uniqueness under linear independence of
  consecutive residual differences.

## References

* Dongdong Liu, Ting Hu, Xifu Liu, *Restarted Nonnegativity Preserving Tensor Splitting Methods
  via Relaxed Anderson Acceleration for Solving Multi-linear Systems*, arXiv:2211.10857 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

section PrefixSumCoordinates

variable {R : Type*} [AddCommMonoid R]

/-- Let $R$ be an additive commutative monoid and $m \in \mathbb{N}$. Prefix-sum coordinate map
sending a weight tuple $\alpha \in R^{m+1}$ to $\theta \in R^m$ defined by
$\theta_i = \sum_{r \le i} \alpha_r$ for $i \in \mathrm{Fin}\,m$. -/
def andersonWeightToDiff {m : ℕ} (α : Fin (m + 1) → R) (i : Fin m) : R :=
  ∑ r ∈ Finset.Iic i.castSucc, α r

/-- Explicit formula unfolding `andersonWeightToDiff`. -/
lemma andersonWeightToDiff_def {m : ℕ} (α : Fin (m + 1) → R) :
    andersonWeightToDiff α = fun i : Fin m ↦ ∑ r ∈ Finset.Iic i.castSucc, α r :=
  rfl

/-- Pointwise evaluation formula for `andersonWeightToDiff`. -/
@[simp, grind =]
lemma andersonWeightToDiff_apply {m : ℕ} (α : Fin (m + 1) → R) (i : Fin m) :
    andersonWeightToDiff α i = ∑ r ∈ Finset.Iic i.castSucc, α r :=
  rfl

/-- Bridge from `andersonWeightToDiff` to `TauCeti.prefixSum`: the $i$-th prefix coordinate equals
the partial sum of the first $i + 1$ entries of $\alpha$. -/
lemma andersonWeightToDiff_eq_prefixSum {m : ℕ} (α : Fin (m + 1) → R) (i : Fin m) :
    andersonWeightToDiff α i = TauCeti.prefixSum (i.val + 1) α := by
  rw [andersonWeightToDiff_apply, TauCeti.prefixSum_def]
  congr 1
  ext r
  simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.le_iff_val_le_val, Fin.val_castSucc]
  omega

/-- Initial prefix coordinate: at $i = 0$ on depth $m + 1 \ge 1$,
$\mathrm{andersonWeightToDiff}(\alpha)_0 = \alpha_0$. -/
lemma andersonWeightToDiff_zero {m : ℕ} (α : Fin (m + 2) → R) :
    andersonWeightToDiff α 0 = α 0 := by
  rw [andersonWeightToDiff_eq_prefixSum, Fin.val_zero,
    TauCeti.prefixSum_succ (Nat.zero_lt_succ _), TauCeti.prefixSum_zero, zero_add]
  rfl

/-- Stepwise recurrence for prefix sums:
$\mathrm{andersonWeightToDiff}(\alpha)_{k+1} =
\mathrm{andersonWeightToDiff}(\alpha)_k + \alpha_{k+1}$. -/
lemma andersonWeightToDiff_succ {m : ℕ} (α : Fin (m + 2) → R) (k : Fin m) :
    andersonWeightToDiff α k.succ =
      andersonWeightToDiff α k.castSucc + α k.succ.castSucc := by
  rw [andersonWeightToDiff_eq_prefixSum, andersonWeightToDiff_eq_prefixSum,
    Fin.val_succ, Fin.val_castSucc,
    TauCeti.prefixSum_succ (show k.val + 1 < m + 2 by omega)]
  rfl

/-- `andersonWeightToDiff` maps the zero tuple to $0$. -/
lemma andersonWeightToDiff_zero_vec (m : ℕ) :
    andersonWeightToDiff (0 : Fin (m + 1) → R) = 0 := by
  ext i
  simp

/-- Additivity of `andersonWeightToDiff`. -/
lemma andersonWeightToDiff_add {m : ℕ} (α α' : Fin (m + 1) → R) :
    andersonWeightToDiff (α + α') = andersonWeightToDiff α + andersonWeightToDiff α' := by
  ext i
  simp [Finset.sum_add_distrib]

/-- Scalar-multiplication compatibility of `andersonWeightToDiff` over a semiring $S$. -/
lemma andersonWeightToDiff_smul {S : Type*} [Semiring S] [Module S R] {m : ℕ} (c : S)
    (α : Fin (m + 1) → R) :
    andersonWeightToDiff (c • α) = c • andersonWeightToDiff α := by
  ext i
  simp [Finset.smul_sum]

end PrefixSumCoordinates

section ConsecutiveDifferenceWeights

variable {R : Type*} [Ring R]

/-- Let $R$ be a ring and $m \in \mathbb{N}$. Map unconstrained consecutive-difference coordinates
$\theta \in R^m$ to unit-sum weights $\alpha \in R^{m+1}$ via
$\alpha_j = (\theta, 1)_j - (0, \theta)_j$, so that $\alpha_0 = \theta_0$,
$\alpha_j = \theta_j - \theta_{j-1}$ for $1 \le j \le m - 1$, and $\alpha_m = 1 - \theta_{m-1}$
(with $\alpha_0 = 1$ when $m = 0$). -/
def andersonDiffToWeight {m : ℕ} (θ : Fin m → R) (j : Fin (m + 1)) : R :=
  Fin.snoc (α := fun _ ↦ R) θ 1 j - Fin.cons (α := fun _ ↦ R) 0 θ j

/-- Explicit formula unfolding `andersonDiffToWeight`. -/
lemma andersonDiffToWeight_def {m : ℕ} (θ : Fin m → R) :
    andersonDiffToWeight θ =
      fun j : Fin (m + 1) ↦
        Fin.snoc (α := fun _ ↦ R) θ 1 j - Fin.cons (α := fun _ ↦ R) 0 θ j :=
  rfl

/-- Pointwise evaluation formula for `andersonDiffToWeight`. -/
@[simp, grind =]
lemma andersonDiffToWeight_apply {m : ℕ} (θ : Fin m → R) (j : Fin (m + 1)) :
    andersonDiffToWeight θ j =
      Fin.snoc (α := fun _ ↦ R) θ 1 j - Fin.cons (α := fun _ ↦ R) 0 θ j :=
  rfl

/-- At depth $m = 0$, the unique weight entry is $\alpha_0 = 1$. -/
lemma andersonDiffToWeight_fin_one (θ : Fin 0 → R) :
    andersonDiffToWeight θ 0 = 1 := by
  have hsnoc : Fin.snoc (α := fun _ ↦ R) θ 1 (0 : Fin 1) = 1 := rfl
  have hcons : Fin.cons (α := fun _ ↦ R) 0 θ (0 : Fin 1) = 0 := rfl
  rw [andersonDiffToWeight_apply, hsnoc, hcons, sub_zero]

/-- At index $j = 0$ on depth $m + 1 \ge 1$, $\alpha_0 = \theta_0$. -/
lemma andersonDiffToWeight_zero {m : ℕ} (θ : Fin (m + 1) → R) :
    andersonDiffToWeight θ 0 = θ 0 := by
  have h0 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
  rw [andersonDiffToWeight_apply, Fin.cons_zero, sub_zero, h0, Fin.snoc_castSucc]

/-- At interior indices $i.\mathrm{castSucc}.\mathrm{succ}$ ($0 \le i < m$) on depth $m + 1$,
$\alpha_{i+1} = \theta_{i+1} - \theta_i$. -/
lemma andersonDiffToWeight_succ_castSucc {m : ℕ} (θ : Fin (m + 1) → R) (i : Fin m) :
    andersonDiffToWeight θ i.castSucc.succ = θ i.succ - θ i.castSucc := by
  rw [andersonDiffToWeight_apply, Fin.cons_succ, Fin.succ_castSucc, Fin.snoc_castSucc]

/-- At interior indices $i.\mathrm{succ}.\mathrm{castSucc}$ ($0 \le i < m$) on depth $m + 1$,
$\alpha_{i+1} = \theta_{i+1} - \theta_i$. -/
lemma andersonDiffToWeight_castSucc_succ {m : ℕ} (θ : Fin (m + 1) → R) (i : Fin m) :
    andersonDiffToWeight θ i.succ.castSucc = θ i.succ - θ i.castSucc := by
  rw [← Fin.succ_castSucc, andersonDiffToWeight_succ_castSucc]

/-- At the final index $j = m + 1$ on depth $m + 1 \ge 1$, $\alpha_{m+1} = 1 - \theta_m$. -/
lemma andersonDiffToWeight_last {m : ℕ} (θ : Fin (m + 1) → R) :
    andersonDiffToWeight θ (Fin.last (m + 1)) = 1 - θ (Fin.last m) := by
  have hlast : Fin.last (m + 1) = (Fin.last m).succ := rfl
  rw [andersonDiffToWeight_apply, Fin.snoc_last, hlast, Fin.cons_succ]

/-- At the zero difference vector $\theta = 0$, `andersonDiffToWeight` concentrates unit mass at
the final index `Fin.last m`. -/
lemma andersonDiffToWeight_zero_coord (m : ℕ) :
    andersonDiffToWeight (0 : Fin m → R) = Pi.single (Fin.last m) 1 := by
  ext j
  have hcons : Fin.cons (α := fun _ ↦ R) 0 (0 : Fin m → R) j = 0 :=
    Fin.cases rfl (fun _ ↦ rfl) j
  rw [andersonDiffToWeight_apply, hcons, sub_zero]
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · rw [Fin.snoc_last, Pi.single_eq_same]
  · rw [Fin.snoc_castSucc, Pi.single_eq_of_ne (Fin.castSucc_ne_last i)]
    rfl

/-- Over any ring $R$, the entries of `andersonDiffToWeight θ` sum to $1$. -/
theorem sum_andersonDiffToWeight {m : ℕ} (θ : Fin m → R) :
    ∑ j : Fin (m + 1), andersonDiffToWeight θ j = 1 := by
  simp only [andersonDiffToWeight_apply, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_castSucc, Fin.snoc_last, Fin.sum_univ_succ, Fin.cons_zero, zero_add]
  simp only [Fin.snoc_castSucc, Fin.cons_succ, add_sub_cancel_left]

/-- Left-inverse identity: prefix-summing `andersonDiffToWeight θ` recovers $\theta$. -/
@[simp, grind =]
lemma andersonWeightToDiff_andersonDiffToWeight {m : ℕ} (θ : Fin m → R) :
    andersonWeightToDiff (andersonDiffToWeight θ) = θ := by
  ext i
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction i using Fin.induction with
    | zero => rw [andersonWeightToDiff_zero, andersonDiffToWeight_zero]
    | succ k ih =>
      rw [andersonWeightToDiff_succ, ih, andersonDiffToWeight_castSucc_succ, add_sub_cancel]

/-- Right-inverse identity over any ring $R$: whenever $\sum_{j=0}^m \alpha_j = 1$, applying
`andersonDiffToWeight` to `andersonWeightToDiff α` recovers $\alpha$. -/
theorem andersonDiffToWeight_andersonWeightToDiff_of_sum_eq_one {m : ℕ} {α : Fin (m + 1) → R}
    (hα : ∑ j : Fin (m + 1), α j = 1) :
    andersonDiffToWeight (andersonWeightToDiff α) = α := by
  ext j
  cases m with
  | zero =>
    have hj0 : j = 0 := Fin.ext (by omega)
    subst hj0
    rw [Fin.sum_univ_one] at hα
    rw [andersonDiffToWeight_fin_one, hα]
  | succ m =>
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · rw [andersonDiffToWeight_zero, andersonWeightToDiff_zero]
    · refine Fin.lastCases ?_ (fun k ↦ ?_) i
      · have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
        rw [hlast, andersonDiffToWeight_last, andersonWeightToDiff_eq_prefixSum, Fin.val_last]
        have hsum : TauCeti.prefixSum (m + 1) α + α (Fin.last (m + 1)) = 1 := by
          rw [← hα, ← TauCeti.prefixSum_of_le (le_refl (m + 2)) α,
            TauCeti.prefixSum_succ (Nat.lt_succ_self (m + 1)) α]
          rfl
        rw [← hsum, add_sub_cancel_left]
      · rw [andersonDiffToWeight_succ_castSucc, andersonWeightToDiff_succ, add_sub_cancel_left]
        rfl

variable (R) in
/-- Canonical bijection over any ring $R$ between unconstrained consecutive-difference coordinates
$\theta \in R^m$ and the unit-sum affine hyperplane
$\{\alpha \in R^{m+1} \mid \sum_{j=0}^m \alpha_j = 1\}$. -/
def andersonDiffUnitSumEquiv (m : ℕ) :
    (Fin m → R) ≃ {α : Fin (m + 1) → R // ∑ j : Fin (m + 1), α j = 1} where
  toFun θ := ⟨andersonDiffToWeight θ, sum_andersonDiffToWeight θ⟩
  invFun α := andersonWeightToDiff α.val
  left_inv θ := andersonWeightToDiff_andersonDiffToWeight θ
  right_inv α := Subtype.ext (andersonDiffToWeight_andersonWeightToDiff_of_sum_eq_one α.property)

variable (R) in
/-- Explicit formula unfolding `andersonDiffUnitSumEquiv`. -/
lemma andersonDiffUnitSumEquiv_def (m : ℕ) :
    andersonDiffUnitSumEquiv R m =
      { toFun := fun θ ↦ ⟨andersonDiffToWeight θ, sum_andersonDiffToWeight θ⟩
        invFun := fun α ↦ andersonWeightToDiff α.val
        left_inv := andersonWeightToDiff_andersonDiffToWeight
        right_inv := fun α ↦
          Subtype.ext (andersonDiffToWeight_andersonWeightToDiff_of_sum_eq_one α.property) } :=
  rfl

/-- Forward evaluation of `andersonDiffUnitSumEquiv` coerces to `andersonDiffToWeight`. -/
@[simp, grind =]
lemma coe_andersonDiffUnitSumEquiv_apply {m : ℕ} (θ : Fin m → R) :
    ((andersonDiffUnitSumEquiv R m θ :
        {α : Fin (m + 1) → R // ∑ j : Fin (m + 1), α j = 1}) : Fin (m + 1) → R) =
      andersonDiffToWeight θ :=
  rfl

/-- Inverse evaluation of `andersonDiffUnitSumEquiv` applies `andersonWeightToDiff`. -/
@[simp, grind =]
lemma andersonDiffUnitSumEquiv_symm_apply {m : ℕ}
    (α : {α : Fin (m + 1) → R // ∑ j : Fin (m + 1), α j = 1}) :
    (andersonDiffUnitSumEquiv R m).symm α = andersonWeightToDiff α.val :=
  rfl

end ConsecutiveDifferenceWeights

section RealAffineWeightEquiv

/-- Every real weight vector produced by `andersonDiffToWeight` satisfies `IsAffineWeight`. -/
theorem isAffineWeight_andersonDiffToWeight {m : ℕ} (θ : Fin m → ℝ) :
    IsAffineWeight (andersonDiffToWeight θ) :=
  isAffineWeight_iff.mpr (sum_andersonDiffToWeight θ)

/-- Right-inverse identity for `IsAffineWeight`: if $\alpha \in \mathbb{R}^{m+1}$ has unit sum,
then `andersonDiffToWeight (andersonWeightToDiff α) = α`. -/
lemma andersonDiffToWeight_andersonWeightToDiff {m : ℕ} {α : Fin (m + 1) → ℝ}
    (hα : IsAffineWeight α) :
    andersonDiffToWeight (andersonWeightToDiff α) = α :=
  andersonDiffToWeight_andersonWeightToDiff_of_sum_eq_one (isAffineWeight_iff.mp hα)

/-- Canonical bijection between unconstrained consecutive-difference coordinates
$\theta \in \mathbb{R}^m$ and unit-sum affine weights
$\{\alpha \in \mathbb{R}^{m+1} \mid \mathrm{IsAffineWeight}\,\alpha\}$. -/
def andersonDiffWeightEquiv (m : ℕ) :
    (Fin m → ℝ) ≃ {α : Fin (m + 1) → ℝ // IsAffineWeight α} where
  toFun θ := ⟨andersonDiffToWeight θ, isAffineWeight_andersonDiffToWeight θ⟩
  invFun α := andersonWeightToDiff α.val
  left_inv θ := andersonWeightToDiff_andersonDiffToWeight θ
  right_inv α := Subtype.ext (andersonDiffToWeight_andersonWeightToDiff α.property)

/-- Explicit formula unfolding `andersonDiffWeightEquiv`. -/
lemma andersonDiffWeightEquiv_def (m : ℕ) :
    andersonDiffWeightEquiv m =
      { toFun := fun θ ↦ ⟨andersonDiffToWeight θ, isAffineWeight_andersonDiffToWeight θ⟩
        invFun := fun α ↦ andersonWeightToDiff α.val
        left_inv := andersonWeightToDiff_andersonDiffToWeight
        right_inv := fun α ↦ Subtype.ext (andersonDiffToWeight_andersonWeightToDiff α.property) } :=
  rfl

/-- Forward evaluation of `andersonDiffWeightEquiv` coerces to `andersonDiffToWeight`. -/
@[simp, grind =]
lemma coe_andersonDiffWeightEquiv_apply {m : ℕ} (θ : Fin m → ℝ) :
    ((andersonDiffWeightEquiv m θ : {α : Fin (m + 1) → ℝ // IsAffineWeight α}) :
      Fin (m + 1) → ℝ) = andersonDiffToWeight θ :=
  rfl

/-- Inverse evaluation of `andersonDiffWeightEquiv` applies `andersonWeightToDiff`. -/
@[simp, grind =]
lemma andersonDiffWeightEquiv_symm_apply {m : ℕ}
    (α : {α : Fin (m + 1) → ℝ // IsAffineWeight α}) :
    (andersonDiffWeightEquiv m).symm α = andersonWeightToDiff α.val :=
  rfl

/-- Compatibility between `andersonDiffWeightEquiv` and `affineWeightEquiv`: composing the two
coordinate bijections extracts the tail entries $\alpha_{i+1}$. -/
@[grind =]
lemma affineWeightEquiv_andersonDiffWeightEquiv_apply {m : ℕ} (θ : Fin m → ℝ) (i : Fin m) :
    affineWeightEquiv m (andersonDiffWeightEquiv m θ) i = andersonDiffToWeight θ i.succ :=
  rfl

end RealAffineWeightEquiv

section SummationByPartsAndStep

variable {R : Type*} [Ring R] {E : Type*} [AddCommGroup E] [Module R E]

/-- Summation-by-parts identity over any ring $R$ and left $R$-module $E$:
$\sum_{j=0}^m \Phi_m(\theta)_j w_j = w_m - \sum_{j=0}^{m-1} \theta_j (w_{j+1} - w_j)$. -/
theorem sum_andersonDiffToWeight_smul {m : ℕ} (w : Fin (m + 1) → E) (θ : Fin m → R) :
    ∑ j : Fin (m + 1), andersonDiffToWeight θ j • w j =
      w (Fin.last m) - ∑ j : Fin m, θ j • (w j.succ - w j.castSucc) := by
  simp only [andersonDiffToWeight_apply, sub_smul, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_castSucc, Fin.snoc_last, one_smul, Fin.sum_univ_succ, Fin.cons_zero,
    zero_smul, zero_add]
  simp only [Fin.snoc_castSucc, Fin.cons_succ, smul_sub, Finset.sum_sub_distrib]
  abel

/-- Over any ring $R$ and left $R$-module $E$, the submodule spanned by consecutive differences
$w_{j+1} - w_j$ ($0 \le j < m$) equals the submodule spanned by anchored differences
$w_0 - w_{i+1}$ ($0 \le i < m$). -/
theorem span_range_succ_sub_castSucc_eq {m : ℕ} (w : Fin (m + 1) → E) :
    Submodule.span R (Set.range fun j : Fin m ↦ w j.succ - w j.castSucc) =
      Submodule.span R (Set.range fun i : Fin m ↦ w 0 - w i.succ) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨j, rfl⟩
    dsimp only
    cases m with
    | zero => exact Fin.elim0 j
    | succ n =>
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · have h0 : w (0 : Fin (n + 1)).succ - w (0 : Fin (n + 1)).castSucc =
            -(w 0 - w (0 : Fin (n + 1)).succ) := by
          rw [Fin.castSucc_zero, neg_sub]
        rw [h0]
        exact neg_mem (Submodule.subset_span ⟨0, rfl⟩)
      · have hk : w k.succ.succ - w k.succ.castSucc =
            (w 0 - w k.castSucc.succ) - (w 0 - w k.succ.succ) := by
          rw [← Fin.succ_castSucc]
          abel
        rw [hk]
        exact sub_mem (Submodule.subset_span ⟨k.castSucc, rfl⟩)
          (Submodule.subset_span ⟨k.succ, rfl⟩)
  · have hmem : ∀ n : ℕ, ∀ hn : n ≤ m,
        w 0 - w ⟨n, Nat.lt_succ_of_le hn⟩ ∈
          Submodule.span R (Set.range fun j : Fin m ↦ w j.succ - w j.castSucc) := by
      intro n
      induction n with
      | zero =>
        intro _
        have h0 : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = 0 := rfl
        rw [h0, sub_self]
        exact zero_mem _
      | succ n ih =>
        intro hn
        have hn' : n < m := hn
        let j : Fin m := ⟨n, hn'⟩
        have hjc : j.castSucc = ⟨n, Nat.lt_succ_of_le hn'.le⟩ := rfl
        have hjs : j.succ = ⟨n + 1, Nat.lt_succ_of_le hn⟩ := rfl
        have hdecomp : w 0 - w j.succ = (w 0 - w j.castSucc) - (w j.succ - w j.castSucc) := by
          abel
        rw [← hjs, hdecomp, hjc]
        exact sub_mem (ih hn'.le) (Submodule.subset_span ⟨j, rfl⟩)
    rintro _ ⟨i, rfl⟩
    exact hmem (i.val + 1) i.isLt

/-- Let $R$ be a ring and $E$ be a left $R$-module. Undamped Anderson iterate update in
consecutive-difference coordinates:
$\mathcal{A}_{\mathrm{diff}}(G, u, \theta) = G(u_m) - \sum_{j=0}^{m-1} \theta_j (G(u_{j+1}) -
G(u_j))$. -/
def andersonDiffStep {m : ℕ} (G : E → E) (u : Fin (m + 1) → E) (θ : Fin m → R) : E :=
  G (u (Fin.last m)) - ∑ j : Fin m, θ j • (G (u j.succ) - G (u j.castSucc))

/-- Pointwise evaluation formula for `andersonDiffStep`. -/
@[simp, grind =]
lemma andersonDiffStep_apply {m : ℕ} (G : E → E) (u : Fin (m + 1) → E) (θ : Fin m → R) :
    andersonDiffStep G u θ =
      G (u (Fin.last m)) - ∑ j : Fin m, θ j • (G (u j.succ) - G (u j.castSucc)) :=
  rfl

/-- Over any ring $R$ and left $R$-module $E$, `andersonDiffStep` equals the weighted combination
$\sum_{j=0}^m \Phi_m(\theta)_j G(u_j)$. -/
theorem andersonDiffStep_eq_sum_smul {m : ℕ} (G : E → E) (u : Fin (m + 1) → E)
    (θ : Fin m → R) :
    andersonDiffStep G u θ = ∑ j : Fin (m + 1), andersonDiffToWeight θ j • G (u j) :=
  (sum_andersonDiffToWeight_smul (fun j ↦ G (u j)) θ).symm

/-- At $\theta = 0$, `andersonDiffStep` reduces to the Picard evaluation $G(u_m)$ at the latest
iterate. -/
lemma andersonDiffStep_zero {m : ℕ} (G : E → E) (u : Fin (m + 1) → E) :
    andersonDiffStep G u (0 : Fin m → R) = G (u (Fin.last m)) := by
  simp

/-- At depth $m = 0$, `andersonDiffStep` reduces to the Picard step $G(u_0)$. -/
lemma andersonDiffStep_fin_zero (G : E → E) (u : Fin 1 → E) (θ : Fin 0 → R) :
    andersonDiffStep G u θ = G (u 0) := by
  simp

/-- Decomposition of `andersonDiffStep` into the consecutive-difference iterate combination plus
the consecutive-difference residual combination. -/
theorem andersonDiffStep_eq_sub_add_residual {m : ℕ} (G : E → E) (u : Fin (m + 1) → E)
    (θ : Fin m → R) :
    andersonDiffStep G u θ =
      (u (Fin.last m) - ∑ j : Fin m, θ j • (u j.succ - u j.castSucc)) +
        (andersonResidual G (u (Fin.last m)) -
          ∑ j : Fin m,
            θ j • (andersonResidual G (u j.succ) - andersonResidual G (u j.castSucc))) := by
  simp only [andersonDiffStep_apply, andersonResidual_apply]
  have hsum :
      ∑ j : Fin m, θ j • ((G (u j.succ) - u j.succ) - (G (u j.castSucc) - u j.castSucc)) =
        (∑ j : Fin m, θ j • (G (u j.succ) - G (u j.castSucc))) -
          ∑ j : Fin m, θ j • (u j.succ - u j.castSucc) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← smul_sub]
    exact congrArg (θ j • ·) (by abel)
  rw [hsum]
  abel

/-- Fixed-point preservation of `andersonDiffStep`: if $G(u^*) = u^*$ and every history iterate
equals $u^*$, then `andersonDiffStep G u θ = u^*`. -/
theorem andersonDiffStep_eq_of_fixedPt {m : ℕ} {G : E → E} {uStar : E} (hG : G uStar = uStar)
    {u : Fin (m + 1) → E} (hu : ∀ j, u j = uStar) (θ : Fin m → R) :
    andersonDiffStep G u θ = uStar := by
  simp [andersonDiffStep_apply, hu, hG]

end SummationByPartsAndStep

section RealStepBridges

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Summation-by-parts identity connecting `affineComb w (andersonDiffToWeight θ)` to the
consecutive-difference combination $w_m - \sum_{j=0}^{m-1} \theta_j (w_{j+1} - w_j)$. -/
theorem affineComb_andersonDiffToWeight {m : ℕ} (w : Fin (m + 1) → E) (θ : Fin m → ℝ) :
    affineComb w (andersonDiffToWeight θ) =
      w (Fin.last m) - ∑ j : Fin m, θ j • (w j.succ - w j.castSucc) := by
  rw [affineComb_def]
  exact sum_andersonDiffToWeight_smul w θ

/-- Exact equality between the unconstrained consecutive-difference iterate update
`andersonDiffStep` and the undamped ($\beta = 1$) unit-sum Anderson step `andersonStep`. -/
theorem andersonDiffStep_eq_andersonStep_one {m : ℕ} (G : E → E) (u : Fin (m + 1) → E)
    (θ : Fin m → ℝ) :
    andersonDiffStep G u θ = andersonStep G u (andersonDiffToWeight θ) 1 := by
  rw [andersonStep_one_eq_affineComb, affineComb_andersonDiffToWeight, andersonDiffStep_apply]

/-- Damped Anderson step `andersonStep` expressed in consecutive-difference coordinates $\theta$
for arbitrary damping parameter $\beta \in \mathbb{R}$. -/
theorem andersonStep_andersonDiffToWeight {m : ℕ} (G : E → E) (u : Fin (m + 1) → E)
    (θ : Fin m → ℝ) (β : ℝ) :
    andersonStep G u (andersonDiffToWeight θ) β =
      (u (Fin.last m) - ∑ j : Fin m, θ j • (u j.succ - u j.castSucc)) +
        β • (andersonResidual G (u (Fin.last m)) -
          ∑ j : Fin m,
            θ j • (andersonResidual G (u j.succ) - andersonResidual G (u j.castSucc))) := by
  rw [andersonStep_eq_add_smul_residual, affineComb_andersonDiffToWeight,
    affineComb_andersonDiffToWeight]

end RealStepBridges

section DifferenceLeastSquaresMinimizers

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Let $E$ be a real vector space and $B : E \times E \to \mathbb{R}$ be a bilinear form.
Unconstrained consecutive-difference least-squares optimality predicate: $\theta \in \mathbb{R}^m$
minimizes $\|w_m - \sum_{j=0}^{m-1} \theta_j (w_{j+1} - w_j)\|_B$ over all
$\theta' \in \mathbb{R}^m$. -/
def IsAndersonDiffMinimizer (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {m : ℕ} (w : Fin (m + 1) → E)
    (θ : Fin m → ℝ) : Prop :=
  ∀ θ' : Fin m → ℝ,
    formNorm B (w (Fin.last m) - ∑ j : Fin m, θ j • (w j.succ - w j.castSucc)) ≤
      formNorm B (w (Fin.last m) - ∑ j : Fin m, θ' j • (w j.succ - w j.castSucc))

/-- Defining equivalence unfolding `IsAndersonDiffMinimizer`. -/
@[simp, grind =]
lemma isAndersonDiffMinimizer_iff {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {m : ℕ} {w : Fin (m + 1) → E}
    {θ : Fin m → ℝ} :
    IsAndersonDiffMinimizer B w θ ↔
      ∀ θ' : Fin m → ℝ,
        formNorm B (w (Fin.last m) - ∑ j : Fin m, θ j • (w j.succ - w j.castSucc)) ≤
          formNorm B (w (Fin.last m) - ∑ j : Fin m, θ' j • (w j.succ - w j.castSucc)) :=
  Iff.rfl

namespace IsAndersonDiffMinimizer

/-- Optimality of a consecutive-difference minimizer against any competing coordinate vector
$\theta' \in \mathbb{R}^m$. -/
lemma formNorm_le {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {m : ℕ} {w : Fin (m + 1) → E} {θ : Fin m → ℝ}
    (hθ : IsAndersonDiffMinimizer B w θ) (θ' : Fin m → ℝ) :
    formNorm B (w (Fin.last m) - ∑ j : Fin m, θ j • (w j.succ - w j.castSucc)) ≤
      formNorm B (w (Fin.last m) - ∑ j : Fin m, θ' j • (w j.succ - w j.castSucc)) :=
  hθ θ'

/-- Testing against $\theta' = 0$ shows that a consecutive-difference minimizer does no worse
than the latest vector $w_m$. -/
lemma formNorm_le_last {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {m : ℕ} {w : Fin (m + 1) → E} {θ : Fin m → ℝ}
    (hθ : IsAndersonDiffMinimizer B w θ) :
    formNorm B (w (Fin.last m) - ∑ j : Fin m, θ j • (w j.succ - w j.castSucc)) ≤
      formNorm B (w (Fin.last m)) := by
  simpa using hθ.formNorm_le 0

end IsAndersonDiffMinimizer

/-- Exact equivalence between unconstrained consecutive-difference optimality
`IsAndersonDiffMinimizer` and unit-sum constrained optimality `IsAndersonMinimizer`. -/
theorem isAndersonDiffMinimizer_iff_isAndersonMinimizer (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {m : ℕ}
    (w : Fin (m + 1) → E) (θ : Fin m → ℝ) :
    IsAndersonDiffMinimizer B w θ ↔ IsAndersonMinimizer B w (andersonDiffToWeight θ) := by
  rw [isAndersonDiffMinimizer_iff, isAndersonMinimizer_iff]
  refine ⟨fun h ↦ ⟨isAffineWeight_andersonDiffToWeight θ, fun α' hα' ↦ ?_⟩, fun ⟨_, h⟩ θ' ↦ ?_⟩
  · have hα'_eq : α' = andersonDiffToWeight (andersonWeightToDiff α') :=
      (andersonDiffToWeight_andersonWeightToDiff hα').symm
    rw [hα'_eq, affineComb_andersonDiffToWeight, affineComb_andersonDiffToWeight]
    exact h (andersonWeightToDiff α')
  · rw [← affineComb_andersonDiffToWeight w θ, ← affineComb_andersonDiffToWeight w θ']
    exact h (andersonDiffToWeight θ') (isAffineWeight_andersonDiffToWeight θ')

/-- Dual characterization of `IsAndersonMinimizer` via `IsAffineWeight` and
`IsAndersonDiffMinimizer` on prefix sums `andersonWeightToDiff α`. -/
theorem isAndersonMinimizer_iff_isAndersonDiffMinimizer (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {m : ℕ}
    (w : Fin (m + 1) → E) (α : Fin (m + 1) → ℝ) :
    IsAndersonMinimizer B w α ↔
      IsAffineWeight α ∧ IsAndersonDiffMinimizer B w (andersonWeightToDiff α) := by
  refine ⟨fun hα ↦ ⟨hα.isAffineWeight, ?_⟩, fun ⟨hα, hθ⟩ ↦ ?_⟩
  · rw [isAndersonDiffMinimizer_iff_isAndersonMinimizer,
      andersonDiffToWeight_andersonWeightToDiff hα.isAffineWeight]
    exact hα
  · rw [isAndersonDiffMinimizer_iff_isAndersonMinimizer,
      andersonDiffToWeight_andersonWeightToDiff hα] at hθ
    exact hθ

/-- Every consecutive-difference minimizer achieves residual norm at most $\|w_k\|_B$ for every
window entry $k \in \mathrm{Fin}(m + 1)$. -/
lemma IsAndersonDiffMinimizer.formNorm_le_apply {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {m : ℕ}
    {w : Fin (m + 1) → E} {θ : Fin m → ℝ} (hθ : IsAndersonDiffMinimizer B w θ)
    (k : Fin (m + 1)) :
    formNorm B (w (Fin.last m) - ∑ j : Fin m, θ j • (w j.succ - w j.castSucc)) ≤
      formNorm B (w k) := by
  have hmin := (isAndersonDiffMinimizer_iff_isAndersonMinimizer B w θ).mp hθ
  have hle := hmin.formNorm_le (isAffineWeight_single k)
  rwa [affineComb_andersonDiffToWeight, affineComb_single] at hle

/-- For any bilinear form $B$ and vector $x \in E$, the constant coordinate $\theta = (1)$
satisfies `IsAndersonDiffMinimizer` on the depth-$1$ window $(0, x)$. -/
lemma isAndersonDiffMinimizer_one_pair (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x : E) :
    IsAndersonDiffMinimizer B ![0, x] (fun _ ↦ 1) := by
  intro θ'
  have h0 : (![0, x] (Fin.last 1) -
      ∑ j : Fin 1, (1 : ℝ) • (![0, x] j.succ - ![0, x] j.castSucc)) = 0 := by
    simp
  rw [h0, formNorm_zero]
  exact formNorm_nonneg B _

/-- On $\mathbb{R}$ with $B(x, y) = x y$, $\theta = (1)$ satisfies `IsAndersonDiffMinimizer` for
$w = (0, 1)$. -/
lemma isAndersonDiffMinimizer_real_pair :
    IsAndersonDiffMinimizer (LinearMap.mul ℝ ℝ) ![(0 : ℝ), 1] (fun _ ↦ 1) :=
  isAndersonDiffMinimizer_one_pair (LinearMap.mul ℝ ℝ) 1

/-- Positive non-vacuity witness for `IsAndersonDiffMinimizer` on $\mathbb{R}$. -/
lemma exists_isAndersonDiffMinimizer_real :
    ∃ θ : Fin 1 → ℝ, IsAndersonDiffMinimizer (LinearMap.mul ℝ ℝ) ![(0 : ℝ), 1] θ :=
  ⟨fun _ ↦ 1, isAndersonDiffMinimizer_real_pair⟩

/-- On any nontrivial real vector space $E$, there exist a non-constant depth-$1$ window
$w : \mathrm{Fin}\,2 \to E$ and coordinate vector $\theta : \mathrm{Fin}\,1 \to \mathbb{R}$
satisfying `IsAndersonDiffMinimizer`. -/
lemma exists_isAndersonDiffMinimizer_nontrivial [Nontrivial E] (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) :
    ∃ (w : Fin 2 → E) (θ : Fin 1 → ℝ), w 0 ≠ w 1 ∧ IsAndersonDiffMinimizer B w θ := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  exact ⟨![0, x], fun _ ↦ 1, hx.symm, isAndersonDiffMinimizer_one_pair B x⟩

/-- Under any inner-product form $B$, whenever $x \ne 0$, the zero coordinate $\theta = 0$ fails
`IsAndersonDiffMinimizer` on the depth-$1$ window $(0, x)$. -/
lemma not_isAndersonDiffMinimizer_zero_of_ne_zero {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) {x : E} (hx : x ≠ 0) :
    ¬ IsAndersonDiffMinimizer B ![0, x] 0 := by
  intro h
  have hle := h.formNorm_le (fun _ ↦ 1)
  have h1 : (![0, x] (Fin.last 1) -
      ∑ j : Fin 1, (0 : Fin 1 → ℝ) j • (![0, x] j.succ - ![0, x] j.castSucc)) = x := by
    simp
  have h0 : (![0, x] (Fin.last 1) -
      ∑ j : Fin 1, (1 : ℝ) • (![0, x] j.succ - ![0, x] j.castSucc)) = 0 := by
    simp
  rw [h1, h0, formNorm_zero] at hle
  exact not_lt_of_ge hle ((formNorm_pos_iff hB).mpr hx)

/-- Non-tautology witness: on $\mathbb{R}$ with $B(x, y) = x y$, $\theta = 0$ fails
`IsAndersonDiffMinimizer` for $w = (0, 1)$. -/
lemma not_isAndersonDiffMinimizer_real_pair :
    ¬ IsAndersonDiffMinimizer (LinearMap.mul ℝ ℝ) ![(0 : ℝ), 1] 0 :=
  not_isAndersonDiffMinimizer_zero_of_ne_zero isInnerProductForm_mul_real one_ne_zero

/-- Negative non-tautology witness for `IsAndersonDiffMinimizer` on $\mathbb{R}$. -/
lemma exists_not_isAndersonDiffMinimizer_real :
    ∃ θ : Fin 1 → ℝ, ¬ IsAndersonDiffMinimizer (LinearMap.mul ℝ ℝ) ![(0 : ℝ), 1] θ :=
  ⟨0, not_isAndersonDiffMinimizer_real_pair⟩

/-- On any nontrivial real vector space $E$ equipped with an inner-product form $B$, there exist a
depth-$1$ window $w : \mathrm{Fin}\,2 \to E$ and coordinate vector $\theta : \mathrm{Fin}\,1 \to
\mathbb{R}$ failing `IsAndersonDiffMinimizer`. -/
lemma exists_not_isAndersonDiffMinimizer [Nontrivial E] {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) :
    ∃ (w : Fin 2 → E) (θ : Fin 1 → ℝ), ¬ IsAndersonDiffMinimizer B w θ := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  exact ⟨![0, x], 0, not_isAndersonDiffMinimizer_zero_of_ne_zero hB hx⟩

end DifferenceLeastSquaresMinimizers

section DifferenceNormalEquationsAndUniqueness

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Normal-equation characterization of consecutive-difference Anderson minimizers under an
inner-product form $B$: $\theta \in \mathbb{R}^m$ minimizes
$\|w_m - \sum_{i=0}^{m-1} \theta_i (w_{i+1} - w_i)\|_B$ if and only if the optimal residual
combination is $B$-orthogonal to every consecutive difference $w_{j+1} - w_j$. -/
theorem isAndersonDiffMinimizer_iff_forall_apply_sub_eq_zero {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) {m : ℕ} {w : Fin (m + 1) → E} {θ : Fin m → ℝ} :
    IsAndersonDiffMinimizer B w θ ↔
      ∀ j : Fin m,
        B (w (Fin.last m) - ∑ i : Fin m, θ i • (w i.succ - w i.castSucc))
          (w j.succ - w j.castSucc) = 0 := by
  rw [isAndersonDiffMinimizer_iff_isAndersonMinimizer,
    isAndersonMinimizer_iff_forall_apply_sub_eq_zero hB,
    and_iff_right (isAffineWeight_andersonDiffToWeight θ), affineComb_andersonDiffToWeight]
  set r := w (Fin.last m) - ∑ i : Fin m, θ i • (w i.succ - w i.castSucc)
  have hker (f : Fin m → E) :
      (∀ i : Fin m, B r (f i) = 0) ↔ Submodule.span ℝ (Set.range f) ≤ LinearMap.ker (B r) := by
    rw [Submodule.span_le, Set.range_subset_iff]
    rfl
  rw [hker, hker, span_range_succ_sub_castSucc_eq (R := ℝ) w]

/-- Unconditional existence of a consecutive-difference Anderson minimizer for every
inner-product form $B$, depth $m \in \mathbb{N}$, and vector window $w : \mathrm{Fin}(m + 1) \to
E$. -/
theorem exists_isAndersonDiffMinimizer {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B)
    {m : ℕ} (w : Fin (m + 1) → E) :
    ∃ θ : Fin m → ℝ, IsAndersonDiffMinimizer B w θ :=
  ⟨andersonWeightToDiff (andersonMinimizer hB w),
    ((isAndersonMinimizer_iff_isAndersonDiffMinimizer B w _).mp (andersonMinimizer_spec hB w)).2⟩

/-- Canonical consecutive-difference Anderson minimizer obtained by applying `andersonWeightToDiff`
to `andersonMinimizer`. -/
noncomputable def andersonDiffMinimizer {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B)
    {m : ℕ} (w : Fin (m + 1) → E) : Fin m → ℝ :=
  andersonWeightToDiff (andersonMinimizer hB w)

/-- Explicit formula unfolding `andersonDiffMinimizer`. -/
lemma andersonDiffMinimizer_def {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B) {m : ℕ}
    (w : Fin (m + 1) → E) :
    andersonDiffMinimizer hB w = andersonWeightToDiff (andersonMinimizer hB w) :=
  rfl

/-- Coordinatewise evaluation of `andersonDiffMinimizer` as the prefix sum of
`andersonMinimizer`. -/
@[simp, grind =]
lemma andersonDiffMinimizer_apply {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B) {m : ℕ}
    (w : Fin (m + 1) → E) (i : Fin m) :
    andersonDiffMinimizer hB w i = ∑ r ∈ Finset.Iic i.castSucc, andersonMinimizer hB w r :=
  rfl

/-- `andersonDiffMinimizer` satisfies `IsAndersonDiffMinimizer`. -/
lemma andersonDiffMinimizer_spec {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B) {m : ℕ}
    (w : Fin (m + 1) → E) :
    IsAndersonDiffMinimizer B w (andersonDiffMinimizer hB w) :=
  ((isAndersonMinimizer_iff_isAndersonDiffMinimizer B w _).mp (andersonMinimizer_spec hB w)).2

/-- Mapping `andersonDiffMinimizer` back via `andersonDiffToWeight` recovers `andersonMinimizer`. -/
lemma andersonDiffToWeight_andersonDiffMinimizer {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) {m : ℕ} (w : Fin (m + 1) → E) :
    andersonDiffToWeight (andersonDiffMinimizer hB w) = andersonMinimizer hB w :=
  andersonDiffToWeight_andersonWeightToDiff (isAffineWeight_andersonMinimizer hB w)

/-- Uniqueness of the consecutive-difference Anderson minimizer when the consecutive residual
differences $j \mapsto w_{j+1} - w_j$ are linearly independent over $\mathbb{R}$. -/
theorem IsAndersonDiffMinimizer.eq_of_linearIndependent {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) {m : ℕ} {w : Fin (m + 1) → E}
    (hli : LinearIndependent ℝ (fun j : Fin m ↦ w j.succ - w j.castSucc))
    {θ₁ θ₂ : Fin m → ℝ} (hθ₁ : IsAndersonDiffMinimizer B w θ₁)
    (hθ₂ : IsAndersonDiffMinimizer B w θ₂) : θ₁ = θ₂ := by
  have horth₁ := (isAndersonDiffMinimizer_iff_forall_apply_sub_eq_zero hB).mp hθ₁
  have horth₂ := (isAndersonDiffMinimizer_iff_forall_apply_sub_eq_zero hB).mp hθ₂
  set v₁ := w (Fin.last m) - ∑ j : Fin m, θ₁ j • (w j.succ - w j.castSucc)
  set v₂ := w (Fin.last m) - ∑ j : Fin m, θ₂ j • (w j.succ - w j.castSucc)
  have hdiff : v₁ - v₂ = ∑ j : Fin m, (θ₂ j - θ₁ j) • (w j.succ - w j.castSucc) := by
    dsimp only [v₁, v₂]
    simp only [sub_smul, Finset.sum_sub_distrib]
    abel
  have hself : B (v₁ - v₂) (v₁ - v₂) = 0 := by
    rw [congrArg (B (v₁ - v₂)) hdiff, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, map_sub B v₁ v₂, LinearMap.sub_apply, horth₁ j, horth₂ j,
      sub_zero, mul_zero]
  have hv_eq : v₁ - v₂ = 0 := hB.apply_self_eq_zero_iff.mp hself
  rw [hv_eq] at hdiff
  have hcoeff : ∀ j : Fin m, θ₂ j - θ₁ j = 0 :=
    Fintype.linearIndependent_iff.mp hli (fun j ↦ θ₂ j - θ₁ j) hdiff.symm
  ext j
  linarith [hcoeff j]

/-- Existence and uniqueness of the consecutive-difference Anderson minimizer when the consecutive
residual differences $j \mapsto w_{j+1} - w_j$ are linearly independent over $\mathbb{R}$. -/
theorem existsUnique_isAndersonDiffMinimizer_of_linearIndependent {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) {m : ℕ} {w : Fin (m + 1) → E}
    (hli : LinearIndependent ℝ (fun j : Fin m ↦ w j.succ - w j.castSucc)) :
    ∃! θ : Fin m → ℝ, IsAndersonDiffMinimizer B w θ :=
  ⟨andersonDiffMinimizer hB w, andersonDiffMinimizer_spec hB w,
    fun _ hθ ↦ hθ.eq_of_linearIndependent hB hli (andersonDiffMinimizer_spec hB w)⟩

end DifferenceNormalEquationsAndUniqueness
