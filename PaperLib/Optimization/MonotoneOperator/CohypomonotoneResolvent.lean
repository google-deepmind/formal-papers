/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.MonotoneOperator.Cohypomonotone

/-!
# Maximal Co-Hypomonotone Operators, Resolvents, and Backward-Forward Splitting

Maximal $\nu$-co-hypomonotone set-valued operators on real inner product and Hilbert spaces,
their resolvent and Yosida approximation theory, the Backward-Forward Splitting (BFS) operator
$\mathcal{B}_\eta = F \circ J_{\eta T} + \eta^{-1}(\mathrm{Id} - J_{\eta T})$ with its exact
cocoercivity constant and finite-sum average cocoercivity inequality, and planar spiral sharpness
examples for the nonexpansiveness threshold $\eta = 2\nu$ and the BFS lower threshold. All results
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `MonotoneOperator.IsMaximalCohypomonotone`: maximal $\nu$-co-hypomonotonicity of a set-valued
  operator $T : H \to \mathcal{P}(H)$.
* `MonotoneOperator.bfsOp`: the Backward-Forward Splitting operator
  $\mathcal{B}_\eta(x) = F(J(x)) + \eta^{-1}(x - J(x))$.
* `MonotoneOperator.bfsCocoercivityConst`: the exact BFS cocoercivity constant
  $\beta_{\mathrm{BFS}}(L_g, \nu, \eta) = \frac{\eta(4 - L_g \eta) - 4\nu}{4(1 - L_g \nu)}$.

## Main results

* **Maximal co-hypomonotonicity**: `MonotoneOperator.IsMaximalCohypomonotone.graph_nonempty`,
  `MonotoneOperator.isMaximalCohypomonotone_zero_iff`,
  `MonotoneOperator.isMaximalCohypomonotone_iff_no_proper_extension`,
  `MonotoneOperator.isSetCohypomonotone_iff_isSetMonotone_opInv_add_smul`,
  `MonotoneOperator.isMaximalCohypomonotone_iff_isMaximalMonotone_opInv_add_smul`,
  `MonotoneOperator.IsMaximalCohypomonotone.mono`,
  `MonotoneOperator.IsMaximalMonotone.isMaximalCohypomonotone`, and planar spiral examples.
* **Resolvents and Yosida approximations**:
  `MonotoneOperator.isCocoercive_yosidaApprox_of_hasSingleValuedResolvent`,
  `MonotoneOperator.norm_sub_sq_le_of_hasSingleValuedResolvent`,
  `MonotoneOperator.lipschitzWith_one_of_hasSingleValuedResolvent`,
  `MonotoneOperator.IsMaximalCohypomonotone.existsUnique_resolvent_eq`,
  `MonotoneOperator.IsMaximalCohypomonotone.hasSingleValuedResolvent`,
  `MonotoneOperator.IsMaximalCohypomonotone.isFixedPt_resolvent_iff`,
  `MonotoneOperator.IsMaximalCohypomonotone.isCocoercive_yosidaApprox`,
  `MonotoneOperator.IsMaximalCohypomonotone.lipschitzWith_one_resolvent`, and
  `MonotoneOperator.IsMaximalCohypomonotone.lipschitzWith_one_resolvent_of_two_mul_le`.
* **Backward-Forward Splitting**: `MonotoneOperator.zeroSet_opAdd_eq_image_bfsOp_zero`,
  `MonotoneOperator.norm_fbResidual_le_norm_bfsOp`, `MonotoneOperator.bfsCocoercivityConst_pos`,
  `MonotoneOperator.bfsCocoercivityConst_pos_of_two_mul_le`,
  `MonotoneOperator.isCocoercive_bfsOp_of_hasSingleValuedResolvent`,
  `MonotoneOperator.inv_card_sum_inner_bfsOp_ge`,
  `MonotoneOperator.isCocoercive_bfsOp_inv_card_sum_of_hasSingleValuedResolvent`,
  `MonotoneOperator.IsMaximalCohypomonotone.isCocoercive_bfsOp_resolvent`, and
  `MonotoneOperator.IsMaximalCohypomonotone.inv_card_sum_inner_bfsOp_resolvent_ge`.
* **Threshold sharpness and non-degeneracy**:
  `MonotoneOperator.exists_nontrivial_maximalCohypomonotone_bfsOp_witness`,
  `MonotoneOperator.exists_isMaximalCohypomonotone_not_lipschitzWith_one_resolvent`, and
  `MonotoneOperator.exists_bfsOp_not_monotone_below_threshold`.

## References

* P. L. Combettes and T. Pennanen, *Proximal methods for cohypomonotone operators*, SIAM Journal
  on Control and Optimization **43** (2004), 731–742, `doi:10.1137/s0363012903427336`.
* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, Cham, 2017, `doi:10.1007/978-3-319-48311-5`.
* E. K. Ryu and W. Yin, *Large-Scale Convex Optimization: Algorithms and Analyses via Monotone
  Operators*, Cambridge University Press, 2022, `doi:10.1017/9781009160865`.
* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer-Verlag, Berlin, 1998,
  `doi:10.1007/978-3-642-02431-3`.
* Quoc Tran-Dinh, *Variance-Reduced Fast Krasnoselkii-Mann Methods for Finite-Sum Root-Finding
  Problems*, arXiv:2406.02413 (2024) (source licensed under CC BY 4.0).

## Tags

monotone operator, co-hypomonotone, resolvent, Yosida approximation, backward-forward splitting,
cocoercivity
-/

public section

open Set
open scoped InnerProductSpace NNReal

namespace MonotoneOperator

/-! ### Maximal Co-Hypomonotone Set-Valued Operators -/

section MaximalCohypomonotone

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A set-valued operator $T : H \to \mathcal{P}(H)$ on a real inner product space is
*maximally $\nu$-co-hypomonotone* if it is $\nu$-co-hypomonotone and every pair $(x, u)$ that is
$\nu$-co-hypomonotonically related to every pair in $\mathrm{gra}(T)$ satisfies $u \in T(x)$. -/
@[expose]
def IsMaximalCohypomonotone (ν : ℝ) (T : H → Set H) : Prop :=
  IsSetCohypomonotone ν T ∧
    ∀ x u : H, (∀ ⦃y v : H⦄, v ∈ T y → -ν * ‖u - v‖ ^ 2 ≤ ⟪u - v, x - y⟫_ℝ) → u ∈ T x

/-- Definitional unfolding of `MonotoneOperator.IsMaximalCohypomonotone`. -/
theorem isMaximalCohypomonotone_def (ν : ℝ) (T : H → Set H) :
    IsMaximalCohypomonotone ν T ↔
      IsSetCohypomonotone ν T ∧
        ∀ x u : H, (∀ ⦃y v : H⦄, v ∈ T y → -ν * ‖u - v‖ ^ 2 ≤ ⟪u - v, x - y⟫_ℝ) → u ∈ T x :=
  Iff.rfl

/-- Unfolding characterization of `MonotoneOperator.IsMaximalCohypomonotone`. -/
@[grind =]
theorem isMaximalCohypomonotone_iff {ν : ℝ} {T : H → Set H} :
    IsMaximalCohypomonotone ν T ↔
      IsSetCohypomonotone ν T ∧
        ∀ x u : H, (∀ ⦃y v : H⦄, v ∈ T y → -ν * ‖u - v‖ ^ 2 ≤ ⟪u - v, x - y⟫_ℝ) → u ∈ T x :=
  Iff.rfl

/-- Every maximally $\nu$-co-hypomonotone operator is $\nu$-co-hypomonotone. -/
theorem IsMaximalCohypomonotone.isSetCohypomonotone {ν : ℝ} {T : H → Set H}
    (hT : IsMaximalCohypomonotone ν T) : IsSetCohypomonotone ν T := hT.1

/-- Maximality criterion for `IsMaximalCohypomonotone`: any pair `(x, u)` that is
$\nu$-co-hypomonotonically related to `graph T` lies in `graph T`. -/
theorem IsMaximalCohypomonotone.mem_of_cohypomonotone {ν : ℝ} {T : H → Set H}
    (hT : IsMaximalCohypomonotone ν T) {x u : H}
    (h : ∀ ⦃y v : H⦄, v ∈ T y → -ν * ‖u - v‖ ^ 2 ≤ ⟪u - v, x - y⟫_ℝ) : u ∈ T x :=
  hT.2 x u h

/-- Every maximally $\nu$-co-hypomonotone operator on a real inner product space has a nonempty
graph. -/
theorem IsMaximalCohypomonotone.graph_nonempty {ν : ℝ} {T : H → Set H}
    (hT : IsMaximalCohypomonotone ν T) : (graph T).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have h0 : (0 : H) ∈ T 0 := hT.mem_of_cohypomonotone fun y v hv ↦
    False.elim (show (y, v) ∈ (∅ : Set (H × H)) from hne ▸ hv)
  exact False.elim (show ((0 : H), (0 : H)) ∈ (∅ : Set (H × H)) from hne ▸ h0)

/-- Maximal $0$-co-hypomonotonicity coincides with maximal monotonicity. -/
theorem isMaximalCohypomonotone_zero_iff {T : H → Set H} :
    IsMaximalCohypomonotone 0 T ↔ IsMaximalMonotone T := by
  rw [isMaximalCohypomonotone_iff, isMaximalMonotone_iff, isSetCohypomonotone_zero_iff]
  refine and_congr Iff.rfl <| forall₂_congr fun x u ↦ ?_
  simp only [neg_zero, zero_mul]
  exact ⟨fun h hmono ↦ h fun y v hv ↦ by rw [real_inner_comm]; exact hmono hv,
    fun h hco ↦ h fun y v hv ↦ by rw [real_inner_comm]; exact hco hv⟩

/-- Graph-extension characterization of maximal $\nu$-co-hypomonotonicity: $T$ is maximally
$\nu$-co-hypomonotone iff $T$ is $\nu$-co-hypomonotone and admits no proper $\nu$-co-hypomonotone
extension. -/
theorem isMaximalCohypomonotone_iff_no_proper_extension {ν : ℝ} {T : H → Set H} :
    IsMaximalCohypomonotone ν T ↔
      IsSetCohypomonotone ν T ∧
        ∀ T' : H → Set H, IsSetCohypomonotone ν T' → graph T ⊆ graph T' → T' = T := by
  classical
  constructor
  · intro hT
    refine ⟨hT.isSetCohypomonotone, fun T' hT' hsub ↦ ?_⟩
    funext x; ext u
    exact ⟨fun hu ↦ hT.mem_of_cohypomonotone fun y v hv ↦
        hT' hu (hsub (show (y, v) ∈ graph T from hv)),
      fun hu ↦ hsub (show (x, u) ∈ graph T from hu)⟩
  · rintro ⟨hT, hnoext⟩
    refine ⟨hT, fun x u h ↦ ?_⟩
    let T' : H → Set H := fun z ↦ T z ∪ (if z = x then {u} else ∅)
    have hsub : graph T ⊆ graph T' := fun p hp ↦ Set.mem_union_left _ hp
    have hT' : IsSetCohypomonotone ν T' := by
      intro y₁ y₂ v₁ v₂ hv₁ hv₂
      rcases hv₁ with hv₁ | hv₁ <;> rcases hv₂ with hv₂ | hv₂
      · exact hT hv₁ hv₂
      · by_cases hy₂ : y₂ = x
        · subst hy₂; simp only [↓reduceIte, Set.mem_singleton_iff] at hv₂; rw [hv₂]
          rw [norm_sub_rev v₁ u, show v₁ - u = -(u - v₁) by abel,
            show y₁ - y₂ = -(y₂ - y₁) by abel, inner_neg_neg]
          exact h hv₁
        · simp [hy₂] at hv₂
      · by_cases hy₁ : y₁ = x
        · subst hy₁; simp only [↓reduceIte, Set.mem_singleton_iff] at hv₁; subst hv₁
          exact h hv₂
        · simp [hy₁] at hv₁
      · by_cases hy₁ : y₁ = x <;> by_cases hy₂ : y₂ = x
        · subst hy₁; subst hy₂
          simp only [↓reduceIte, Set.mem_singleton_iff] at hv₁ hv₂
          subst hv₁; subst hv₂; simp
        · simp [hy₂] at hv₂
        · simp [hy₁] at hv₁
        · simp [hy₁] at hv₁
    have heq := hnoext T' hT' hsub
    rw [← heq]
    exact Set.mem_union_right _ (by simp)

private lemma mem_opAdd_opInv_smul_iff (ν : ℝ) (T : H → Set H) {y w : H} :
    w ∈ opAdd (opInv T) (ofFun fun z : H ↦ ν • z) y ↔ y ∈ T (w - ν • y) := by
  simp only [mem_opAdd_iff, mem_opInv_iff, mem_ofFun_iff]
  exact ⟨fun ⟨x, hx, _, hz, heq⟩ ↦ by rwa [← heq, hz, add_sub_cancel_right],
    fun h ↦ ⟨w - ν • y, h, ν • y, rfl, sub_add_cancel w (ν • y)⟩⟩

private lemma inner_opAdd_opInv_smul_eq (ν : ℝ) (y₁ y₂ w₁ w₂ : H) :
    ⟪y₁ - y₂, w₁ - w₂⟫_ℝ = ⟪y₁ - y₂, (w₁ - ν • y₁) - (w₂ - ν • y₂)⟫_ℝ + ν * ‖y₁ - y₂‖ ^ 2 := by
  have hdiff : w₁ - w₂ = ((w₁ - ν • y₁) - (w₂ - ν • y₂)) + ν • (y₁ - y₂) := by
    rw [smul_sub]; abel
  rw [hdiff, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]

/-- Shift-inversion equivalence for co-hypomonotonicity: $T$ is $\nu$-co-hypomonotone iff
$T^{-1} + \nu\,\mathrm{Id}$ is monotone (without completeness assumptions). -/
theorem isSetCohypomonotone_iff_isSetMonotone_opInv_add_smul {ν : ℝ} {T : H → Set H} :
    IsSetCohypomonotone ν T ↔ IsSetMonotone (opAdd (opInv T) (ofFun fun y : H ↦ ν • y)) := by
  rw [isSetCohypomonotone_iff, isSetMonotone_iff]
  constructor
  · intro hT y₁ y₂ w₁ w₂ hw₁ hw₂
    rw [mem_opAdd_opInv_smul_iff] at hw₁ hw₂
    rw [inner_opAdd_opInv_smul_eq ν]
    linarith [hT hw₁ hw₂]
  · intro hA x₁ x₂ y₁ y₂ hy₁ hy₂
    have hw₁ : x₁ + ν • y₁ ∈ opAdd (opInv T) (ofFun fun z : H ↦ ν • z) y₁ :=
      (mem_opAdd_opInv_smul_iff ν T).mpr (by simpa only [add_sub_cancel_right] using hy₁)
    have hw₂ : x₂ + ν • y₂ ∈ opAdd (opInv T) (ofFun fun z : H ↦ ν • z) y₂ :=
      (mem_opAdd_opInv_smul_iff ν T).mpr (by simpa only [add_sub_cancel_right] using hy₂)
    have hineq := hA hw₁ hw₂
    rw [inner_opAdd_opInv_smul_eq ν, add_sub_cancel_right, add_sub_cancel_right] at hineq
    linarith

/-- Shift-inversion equivalence for maximal co-hypomonotonicity: $T$ is maximally
$\nu$-co-hypomonotone iff $T^{-1} + \nu\,\mathrm{Id}$ is maximally monotone (without completeness
assumptions). -/
theorem isMaximalCohypomonotone_iff_isMaximalMonotone_opInv_add_smul {ν : ℝ} {T : H → Set H} :
    IsMaximalCohypomonotone ν T ↔
      IsMaximalMonotone (opAdd (opInv T) (ofFun fun y : H ↦ ν • y)) := by
  rw [isMaximalCohypomonotone_iff, isMaximalMonotone_iff,
    isSetCohypomonotone_iff_isSetMonotone_opInv_add_smul]
  refine and_congr Iff.rfl ⟨fun hmax y w hmono ↦ ?_, fun hmax x u hco ↦ ?_⟩
  · rw [mem_opAdd_opInv_smul_iff]
    refine hmax (w - ν • y) y fun y' v' hv' ↦ ?_
    have hw' : y' + ν • v' ∈ opAdd (opInv T) (ofFun fun z : H ↦ ν • z) v' :=
      (mem_opAdd_opInv_smul_iff ν T).mpr (by simpa only [add_sub_cancel_right] using hv')
    have hineq := hmono hw'
    rw [inner_opAdd_opInv_smul_eq ν, add_sub_cancel_right] at hineq
    linarith
  · have hmem : x + ν • u ∈ opAdd (opInv T) (ofFun fun z : H ↦ ν • z) u := by
      refine hmax u (x + ν • u) fun y' w' hw' ↦ ?_
      rw [mem_opAdd_opInv_smul_iff] at hw'
      rw [inner_opAdd_opInv_smul_eq ν, add_sub_cancel_right]
      linarith [hco hw']
    rwa [mem_opAdd_opInv_smul_iff, add_sub_cancel_right] at hmem

/-- Monotonicity in the co-hypomonotonicity parameter $\nu$ on a real Hilbert space:
if $T$ is maximally $\nu_1$-co-hypomonotone and $\nu_1 \le \nu_2$, then $T$ is maximally
$\nu_2$-co-hypomonotone. -/
theorem IsMaximalCohypomonotone.mono [CompleteSpace H] {ν₁ ν₂ : ℝ} {T : H → Set H}
    (hT : IsMaximalCohypomonotone ν₁ T) (hν : ν₁ ≤ ν₂) : IsMaximalCohypomonotone ν₂ T := by
  rw [isMaximalCohypomonotone_iff_isMaximalMonotone_opInv_add_smul] at hT ⊢
  let S : H →L[ℝ] H := (ν₂ - ν₁) • ContinuousLinearMap.id ℝ H
  have hS : ∀ y : H, 0 ≤ ⟪y, S y⟫_ℝ := fun y ↦ by
    change 0 ≤ ⟪y, (ν₂ - ν₁) • y⟫_ℝ
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact mul_nonneg (sub_nonneg.mpr hν) (sq_nonneg _)
  have hsum := hT.add_continuousLinearMap hS
  have heq : opAdd (opAdd (opInv T) (ofFun fun y : H ↦ ν₁ • y)) (ofFun S) =
      opAdd (opInv T) (ofFun fun y : H ↦ ν₂ • y) := by
    rw [opAdd_assoc, opAdd_ofFun]
    congr 1; funext y; ext w
    rw [mem_ofFun_iff, mem_ofFun_iff]
    change w = ν₁ • y + (ν₂ - ν₁) • y ↔ w = ν₂ • y
    rw [← add_smul, add_sub_cancel]
  rwa [heq] at hsum

/-- Every maximally monotone operator on a real Hilbert space is maximally $\nu$-co-hypomonotone
for every $\nu \ge 0$. -/
theorem IsMaximalMonotone.isMaximalCohypomonotone [CompleteSpace H] {ν : ℝ} {T : H → Set H}
    (hT : IsMaximalMonotone T) (hν : 0 ≤ ν) : IsMaximalCohypomonotone ν T :=
  (isMaximalCohypomonotone_zero_iff.mpr hT).mono hν

/-- On any real inner product space, `ofFun 0` is maximally $\nu$-co-hypomonotone for every
$\nu \in \mathbb{R}$. -/
theorem isMaximalCohypomonotone_ofFun_zero (ν : ℝ) :
    IsMaximalCohypomonotone ν (ofFun (0 : H → H)) := by
  refine ⟨fun _ _ _ _ hu hv ↦ by simp only [mem_ofFun_iff] at hu hv; subst hu; subst hv; simp,
    fun x u h ↦ ?_⟩
  rw [mem_ofFun_iff]
  have hineq := h (y := x + (|ν| + 1) • u) (v := 0) rfl
  rw [sub_zero, show x - (x + (|ν| + 1) • u) = -((|ν| + 1) • u) by abel,
    inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hineq
  have hpos : 0 < |ν| + 1 - ν := by linarith [le_abs_self ν]
  have hsq : (|ν| + 1 - ν) * ‖u‖ ^ 2 ≤ 0 := by linarith
  exact norm_eq_zero.mp
    (sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hsq hpos) (sq_nonneg _)))

/-- On any real inner product space, `ofFun (-id)` is maximally $1$-co-hypomonotone. -/
theorem isMaximalCohypomonotone_ofFun_neg_id :
    IsMaximalCohypomonotone (1 : ℝ) (ofFun (fun x : H ↦ -x)) := by
  rw [isMaximalCohypomonotone_iff_isMaximalMonotone_opInv_add_smul]
  have heq : opAdd (opInv (ofFun fun x : H ↦ -x)) (ofFun fun y : H ↦ (1 : ℝ) • y) =
      ofFun (0 : H → H) := by
    funext y; ext w
    rw [mem_opAdd_opInv_smul_iff, mem_ofFun_iff, mem_ofFun_iff, one_smul]
    exact ⟨fun h ↦ by
        rw [neg_sub] at h
        calc w = y - (y - w) := by abel
          _ = y - y := by rw [← h]
          _ = 0 := sub_self y,
      fun h ↦ by rw [h]; simp⟩
  rw [heq]
  exact isMaximalMonotone_zero

/-- On any nontrivial real inner product space, `ofFun (-id)` is not maximally $0$-co-hypomonotone
(in fact not monotone), separating `IsMaximalCohypomonotone ν` ($\nu > 0$) from maximal
monotonicity. -/
theorem not_isMaximalCohypomonotone_zero_ofFun_neg_id [Nontrivial H] :
    ¬ IsMaximalCohypomonotone 0 (ofFun (fun x : H ↦ -x)) := by
  rw [isMaximalCohypomonotone_zero_iff]
  exact fun h ↦ not_isSetMonotone_ofFun_neg h.isSetMonotone

end MaximalCohypomonotone

section PlanarMaximalCohypomonotone

private lemma norm_sq_basisZero_fin2 :
    ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- For all $a, b \in \mathbb{R}$, the inverse planar rotation-scaling operator
`opInv (ofFun (planarSpiralOp a b))` is maximally $(-a)$-co-hypomonotone. -/
theorem isMaximalCohypomonotone_opInv_planarSpiralOp (a b : ℝ) :
    IsMaximalCohypomonotone (-a) (opInv (ofFun (planarSpiralOp a b))) := by
  rw [isMaximalCohypomonotone_iff_isMaximalMonotone_opInv_add_smul, opInv_opInv, opAdd_ofFun]
  have heq : (fun y ↦ planarSpiralOp a b y + (-a) • y) = planarSpiralOp 0 b := by
    funext y; ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        planarSpiralOp_apply_zero]
      ring
    · simp [planarSpiralOp_apply_one]
  rw [heq]
  refine isMaximalMonotone_ofFun_of_continuous (fun x y ↦ ?_)
    (lipschitzWith_planarSpiralOp 0 b).continuous
  rw [← planarSpiralOp_sub, inner_planarSpiralOp_self, zero_mul]

/-- For $a < 0$, `opInv (ofFun (planarSpiralOp a b))` is not monotone. -/
theorem not_isSetMonotone_opInv_planarSpiralOp {a b : ℝ} (ha : a < 0) :
    ¬ IsSetMonotone (opInv (ofFun (planarSpiralOp a b))) := by
  intro hmono
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hineq := hmono (x := planarSpiralOp a b e₀) (y := 0) (u := e₀) (v := 0)
    ((mem_opInv_iff.trans mem_ofFun_iff).mpr rfl)
    ((mem_opInv_iff.trans mem_ofFun_iff).mpr (planarSpiralOp_zero a b).symm)
  rw [sub_zero, sub_zero, inner_planarSpiralOp_self, norm_sq_basisZero_fin2, mul_one] at hineq
  linarith

/-- For $\nu < 0$, the maximally monotone skew-rotation `ofFun (planarSpiralOp 0 1)` is not
maximally $\nu$-co-hypomonotone. -/
theorem not_isMaximalCohypomonotone_planarSpiralOp_zero_one_of_neg {ν : ℝ} (hν : ν < 0) :
    ¬ IsMaximalCohypomonotone ν (ofFun (planarSpiralOp 0 1)) := by
  intro hmax
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hineq := hmax.isSetCohypomonotone (x := e₀) (y := 0)
    (u := planarSpiralOp 0 1 e₀) (v := 0) rfl (by simp)
  rw [sub_zero, sub_zero, inner_planarSpiralOp_self, norm_sq_planarSpiralOp, zero_mul,
    norm_sq_basisZero_fin2] at hineq
  norm_num at hineq
  linarith

/-- Separating `IsSetCohypomonotone ν` from `IsMaximalCohypomonotone ν` for every
$\nu \in \mathbb{R}$ on any nontrivial real inner product space. -/
theorem exists_nontrivial_isSetCohypomonotone_not_isMaximalCohypomonotone (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] (ν : ℝ) :
    ∃ T : H → Set H, (graph T).Nonempty ∧ IsSetCohypomonotone ν T ∧
      ¬ IsMaximalCohypomonotone ν T := by
  classical
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨fun x ↦ if x = 0 then {0} else ∅, ⟨(0, 0), by simp⟩, ?_, fun hmax ↦ ?_⟩
  · intro x y u w hu hw
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp_all
  · have hvmem : (0 : H) ∈ (if v = 0 then ({0} : Set H) else ∅) := by
      refine hmax.mem_of_cohypomonotone fun y w hw ↦ ?_
      by_cases hy : y = 0
      · subst hy; simp only [↓reduceIte, Set.mem_singleton_iff] at hw; subst hw; simp
      · simp [hy] at hw
    simp [hv] at hvmem

end PlanarMaximalCohypomonotone

/-! ### Resolvents and Yosida Approximations of Co-Hypomonotone Operators -/

section CohypomonotoneResolvent

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Completeness-free Yosida cocoercivity: if $T$ is $\nu$-co-hypomonotone and $J$ is a
single-valued resolvent of $T$ at $\eta \ne 0$, then $x \mapsto \eta^{-1}(x - J(x))$ is
$(\eta - \nu)$-cocoercive. -/
theorem isCocoercive_yosidaApprox_of_hasSingleValuedResolvent {ν η : ℝ} {T : H → Set H}
    {J : H → H} (hT : IsSetCohypomonotone ν T) (hJ : HasSingleValuedResolvent T η J)
    (hη : η ≠ 0) : IsCocoercive (η - ν) (fun x ↦ η⁻¹ • (x - J x)) := by
  rw [isCocoercive_iff]
  intro x y
  have hx : η⁻¹ • (x - J x) ∈ T (J x) := (hJ.eq_iff_mem hη).mp rfl
  have hy : η⁻¹ • (y - J y) ∈ T (J y) := (hJ.eq_iff_mem hη).mp rfl
  have hco := hT hx hy
  have hdecomp : J x - J y = (x - y) - η • (η⁻¹ • (x - J x) - η⁻¹ • (y - J y)) := by
    rw [← smul_sub, smul_inv_smul₀ hη]; abel
  rw [hdecomp, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hco
  linarith

/-- Completeness-free resolvent squared-norm inequality: if $T$ is $\nu$-co-hypomonotone and $J$
is a single-valued resolvent of $T$ at $\eta > 0$, then
$\|J(x) - J(y)\|^2 \le \|x - y\|^2 - \eta(\eta - 2\nu)
\|\eta^{-1}(x - J(x)) - \eta^{-1}(y - J(y))\|^2$. -/
theorem norm_sub_sq_le_of_hasSingleValuedResolvent {ν η : ℝ} {T : H → Set H} {J : H → H}
    (hT : IsSetCohypomonotone ν T) (hJ : HasSingleValuedResolvent T η J) (hη : 0 < η)
    (x y : H) :
    ‖J x - J y‖ ^ 2 ≤
      ‖x - y‖ ^ 2 - η * (η - 2 * ν) * ‖η⁻¹ • (x - J x) - η⁻¹ • (y - J y)‖ ^ 2 := by
  let dx : H := x - y
  let dv : H := η⁻¹ • (x - J x) - η⁻¹ • (y - J y)
  have hcoc := isCocoercive_yosidaApprox_of_hasSingleValuedResolvent hT hJ hη.ne' x y
  have hmul : 2 * η * ((η - ν) * ‖dv‖ ^ 2) ≤ 2 * η * ⟪dv, dx⟫_ℝ :=
    mul_le_mul_of_nonneg_left hcoc (by linarith)
  have hJdiff : J x - J y = dx - η • dv := by
    dsimp only [dx, dv]
    rw [← smul_sub, smul_inv_smul₀ hη.ne']; abel
  rw [hJdiff, norm_sub_sq_real dx (η • dv), norm_smul, Real.norm_of_nonneg hη.le, mul_pow,
    real_inner_smul_right, real_inner_comm dv dx]
  dsimp only [dx, dv] at hmul ⊢
  linarith

/-- If $T$ is $\nu$-co-hypomonotone and $J$ is a single-valued resolvent of $T$ at $\eta > 0$ with
$2\nu \le \eta$, then $J$ is $1$-Lipschitz. -/
theorem lipschitzWith_one_of_hasSingleValuedResolvent {ν η : ℝ} {T : H → Set H} {J : H → H}
    (hT : IsSetCohypomonotone ν T) (hJ : HasSingleValuedResolvent T η J) (hη₀ : 0 ≤ η)
    (h2ν : 2 * ν ≤ η) (hη : η ≠ 0) : LipschitzWith 1 J := by
  have hη_pos : 0 < η := lt_of_le_of_ne hη₀ hη.symm
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hsq := norm_sub_sq_le_of_hasSingleValuedResolvent hT hJ hη_pos x y
  have hnn : 0 ≤ η * (η - 2 * ν) * ‖η⁻¹ • (x - J x) - η⁻¹ • (y - J y)‖ ^ 2 :=
    mul_nonneg (mul_nonneg hη_pos.le (sub_nonneg.mpr h2ν)) (sq_nonneg _)
  have hsq_le : ‖J x - J y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_le

end InnerProduct

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Unique resolvent solvability for maximally $\nu$-co-hypomonotone operators on a real Hilbert
space: if $T$ is maximally $\nu$-co-hypomonotone and $\nu < \eta$, then for every $x \in H$ there
exists a unique $z \in H$ such that $x \in z + \eta T(z)$. -/
theorem IsMaximalCohypomonotone.existsUnique_resolvent_eq {ν η : ℝ} {T : H → Set H}
    (hT : IsMaximalCohypomonotone ν T) (hη : ν < η) (x : H) :
    ∃! z : H, ∃ u ∈ T z, z + η • u = x := by
  have hA : IsMaximalMonotone (opAdd (opInv T) (ofFun fun y : H ↦ ν • y)) :=
    isMaximalCohypomonotone_iff_isMaximalMonotone_opInv_add_smul.mp hT
  have hpos : 0 < η - ν := sub_pos.mpr hη
  obtain ⟨u, ⟨w, hw_mem, hwu⟩, huniq⟩ :=
    hA.existsUnique_resolvent_eq (inv_pos.mpr hpos) ((η - ν)⁻¹ • x)
  rw [mem_opAdd_opInv_smul_iff] at hw_mem
  have hw_eq : w = x - (η - ν) • u := by
    have hmul := congrArg ((η - ν) • ·) hwu
    rw [smul_add, smul_inv_smul₀ hpos.ne', smul_inv_smul₀ hpos.ne'] at hmul
    exact eq_sub_of_add_eq' hmul
  have hw_sub : w - ν • u = x - η • u := by
    rw [hw_eq, sub_smul]; abel
  refine ⟨x - η • u, ⟨u, by rwa [← hw_sub], sub_add_cancel x (η • u)⟩, ?_⟩
  rintro z' ⟨u', hu', hz'⟩
  have hu'_eq : u' = u := by
    refine huniq u' ⟨z' + ν • u', (mem_opAdd_opInv_smul_iff ν T).mpr (by simpa using hu'), ?_⟩
    have hcomb : (η - ν) • u' + (z' + ν • u') = x := by
      rw [sub_smul, ← hz']; abel
    have hmul := congrArg ((η - ν)⁻¹ • ·) hcomb
    simpa only [smul_add, inv_smul_smul₀ hpos.ne'] using hmul
  rw [← hz', hu'_eq, add_sub_cancel_right]

/-- For maximally $\nu$-co-hypomonotone $T$ on a real Hilbert space and $\nu < \eta$,
`resolvent T η x` satisfies $x \in J_{\eta T}(x) + \eta T(J_{\eta T}(x))$. -/
theorem IsMaximalCohypomonotone.resolvent_spec {ν η : ℝ} {T : H → Set H}
    (hT : IsMaximalCohypomonotone ν T) (hη : ν < η) (x : H) :
    ∃ u ∈ T (resolvent T η x), resolvent T η x + η • u = x :=
  resolvent_spec_of_exists (hT.existsUnique_resolvent_eq hη x).exists

/-- Explicit inclusion $\eta^{-1}(x - J_{\eta T}(x)) \in T(J_{\eta T}(x))$ for maximally
$\nu$-co-hypomonotone $T$ when $\nu < \eta$ and $\eta \ne 0$. -/
theorem IsMaximalCohypomonotone.sub_resolvent_mem {ν η : ℝ} {T : H → Set H}
    (hT : IsMaximalCohypomonotone ν T) (hη : ν < η) (hη0 : η ≠ 0) (x : H) :
    η⁻¹ • (x - resolvent T η x) ∈ T (resolvent T η x) := by
  obtain ⟨u, hu, heq⟩ := hT.resolvent_spec hη x
  rw [(eq_sub_of_add_eq' heq).symm, inv_smul_smul₀ hη0]; exact hu

/-- Characterization of `resolvent T η x` for maximally $\nu$-co-hypomonotone $T$ and $\nu < \eta$:
$z = J_{\eta T}(x) \iff x \in z + \eta T(z)$. -/
theorem IsMaximalCohypomonotone.eq_resolvent_iff {ν η : ℝ} {T : H → Set H}
    (hT : IsMaximalCohypomonotone ν T) (hη : ν < η) {z x : H} :
    z = resolvent T η x ↔ ∃ u ∈ T z, z + η • u = x := by
  refine ⟨fun h ↦ h ▸ hT.resolvent_spec hη x, fun hz ↦ ?_⟩
  obtain ⟨_, -, huniq⟩ := hT.existsUnique_resolvent_eq hη x
  exact (huniq z hz).trans (huniq (resolvent T η x) (hT.resolvent_spec hη x)).symm

/-- Inclusion characterization of `resolvent T η x` for maximally $\nu$-co-hypomonotone $T$ when
$\nu < \eta$ and $\eta \ne 0$: $z = J_{\eta T}(x) \iff \eta^{-1}(x - z) \in T(z)$. -/
theorem IsMaximalCohypomonotone.eq_resolvent_iff_mem {ν η : ℝ} {T : H → Set H}
    (hT : IsMaximalCohypomonotone ν T) (hη : ν < η) (hη0 : η ≠ 0) {z x : H} :
    z = resolvent T η x ↔ η⁻¹ • (x - z) ∈ T z := by
  rw [hT.eq_resolvent_iff hη]
  exact ⟨fun ⟨u, hu, h⟩ ↦ by rw [← h, add_sub_cancel_left, inv_smul_smul₀ hη0]; exact hu,
    fun hmem ↦ ⟨η⁻¹ • (x - z), hmem, by rw [smul_inv_smul₀ hη0, add_sub_cancel]⟩⟩

/-- For maximally $\nu$-co-hypomonotone $T$ on a real Hilbert space and $\nu < \eta$,
`setResolvent T η x = {resolvent T η x}`. -/
theorem IsMaximalCohypomonotone.setResolvent_eq_singleton_resolvent {ν η : ℝ} {T : H → Set H}
    (hT : IsMaximalCohypomonotone ν T) (hη : ν < η) (x : H) :
    setResolvent T η x = {resolvent T η x} := by
  ext z; rw [mem_setResolvent_iff, Set.mem_singleton_iff, hT.eq_resolvent_iff hη]

/-- Every maximally $\nu$-co-hypomonotone operator $T$ on a real Hilbert space has single-valued
resolvent `resolvent T η` whenever $\nu < \eta$. -/
theorem IsMaximalCohypomonotone.hasSingleValuedResolvent {ν η : ℝ} {T : H → Set H}
    (hT : IsMaximalCohypomonotone ν T) (hη : ν < η) :
    HasSingleValuedResolvent T η (resolvent T η) :=
  fun x ↦ hT.setResolvent_eq_singleton_resolvent hη x

/-- Fixed points of `resolvent T η` ($\nu < \eta$, $\eta \ne 0$) coincide with zeros of $T$. -/
theorem IsMaximalCohypomonotone.isFixedPt_resolvent_iff {ν η : ℝ} {T : H → Set H}
    (hT : IsMaximalCohypomonotone ν T) (hη : ν < η) (hη0 : η ≠ 0) {x : H} :
    resolvent T η x = x ↔ x ∈ zeroSet T := by
  rw [eq_comm, hT.eq_resolvent_iff_mem hη hη0]; simp

/-- For maximally $\nu$-co-hypomonotone $T$ on a real Hilbert space with $\nu < \eta$ and
$\eta \ne 0$, the Yosida approximation `yosidaApprox T η` is $(\eta - \nu)$-cocoercive. -/
theorem IsMaximalCohypomonotone.isCocoercive_yosidaApprox {ν η : ℝ} {T : H → Set H}
    (hT : IsMaximalCohypomonotone ν T) (hη : ν < η) (hη0 : η ≠ 0) :
    IsCocoercive (η - ν) (yosidaApprox T η) := by
  simpa only [yosidaApprox_def] using isCocoercive_yosidaApprox_of_hasSingleValuedResolvent
    hT.isSetCohypomonotone (hT.hasSingleValuedResolvent hη) hη0

/-- Squared-norm resolvent inequality for maximally $\nu$-co-hypomonotone $T$ on a real Hilbert
space with $0 < \eta$ and $\nu < \eta$. -/
theorem IsMaximalCohypomonotone.norm_sub_sq_le_resolvent {ν η : ℝ} {T : H → Set H}
    (hT : IsMaximalCohypomonotone ν T) (hη_pos : 0 < η) (hη : ν < η) (x y : H) :
    ‖resolvent T η x - resolvent T η y‖ ^ 2 ≤
      ‖x - y‖ ^ 2 - η * (η - 2 * ν) * ‖yosidaApprox T η x - yosidaApprox T η y‖ ^ 2 := by
  simpa only [yosidaApprox_apply] using norm_sub_sq_le_of_hasSingleValuedResolvent
    hT.isSetCohypomonotone (hT.hasSingleValuedResolvent hη) hη_pos x y

/-- For maximally $\nu$-co-hypomonotone $T$ on a real Hilbert space, if $0 < \eta$, $\nu < \eta$,
and $2\nu \le \eta$, then `resolvent T η` is $1$-Lipschitz. -/
theorem IsMaximalCohypomonotone.lipschitzWith_one_resolvent {ν η : ℝ} {T : H → Set H}
    (hT : IsMaximalCohypomonotone ν T) (hη_pos : 0 < η) (hη : ν < η) (h2ν : 2 * ν ≤ η) :
    LipschitzWith 1 (resolvent T η) :=
  lipschitzWith_one_of_hasSingleValuedResolvent hT.isSetCohypomonotone
    (hT.hasSingleValuedResolvent hη) hη_pos.le h2ν hη_pos.ne'

/-- Convenience specialization of `IsMaximalCohypomonotone.lipschitzWith_one_resolvent` for
$\eta > 0$ and $2\nu \le \eta$ (from which $\nu < \eta$ follows automatically). -/
theorem IsMaximalCohypomonotone.lipschitzWith_one_resolvent_of_two_mul_le {ν η : ℝ}
    {T : H → Set H} (hT : IsMaximalCohypomonotone ν T) (hη_pos : 0 < η) (h2ν : 2 * ν ≤ η) :
    LipschitzWith 1 (resolvent T η) :=
  hT.lipschitzWith_one_resolvent hη_pos (by linarith) h2ν

end Hilbert

end CohypomonotoneResolvent

/-! ### Backward-Forward Splitting (BFS) Operator and Cocoercivity -/

section BackwardForwardSplitting

section GroupDefs

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- The Backward-Forward Splitting (BFS) operator
$\mathcal{B}_\eta(x) = F(J(x)) + \eta^{-1}(x - J(x))$. -/
@[expose]
noncomputable def bfsOp (F J : H → H) (η : ℝ) (x : H) : H :=
  F (J x) + η⁻¹ • (x - J x)

/-- Definitional unfolding of `MonotoneOperator.bfsOp`. -/
theorem bfsOp_def (F J : H → H) (η : ℝ) :
    bfsOp F J η = fun x ↦ F (J x) + η⁻¹ • (x - J x) := rfl

/-- Pointwise evaluation formula for `MonotoneOperator.bfsOp`. -/
@[simp, grind =]
theorem bfsOp_apply (F J : H → H) (η : ℝ) (x : H) :
    bfsOp F J η x = F (J x) + η⁻¹ • (x - J x) := rfl

/-- Fundamental BFS inclusion: if $\eta \ne 0$ and $J$ is a single-valued resolvent of $T$, then
$\mathcal{B}_\eta(x) - F(J(x)) \in T(J(x))$. -/
theorem bfsOp_sub_mem_of_hasSingleValuedResolvent {T : H → Set H} {F J : H → H} {η : ℝ}
    (hη : η ≠ 0) (hJ : HasSingleValuedResolvent T η J) (x : H) :
    bfsOp F J η x - F (J x) ∈ T (J x) := by
  rw [bfsOp_apply, add_sub_cancel_left]
  exact (hJ.eq_iff_mem hη).mp rfl

/-- Every zero $x$ of `bfsOp F J η` maps via $J$ into `zeroSet (opAdd (ofFun F) T)`. -/
theorem mem_zeroSet_opAdd_of_bfsOp_eq_zero {T : H → Set H} {F J : H → H} {η : ℝ}
    (hη : η ≠ 0) (hJ : HasSingleValuedResolvent T η J) {x : H} (hx : bfsOp F J η x = 0) :
    J x ∈ zeroSet (opAdd (ofFun F) T) := by
  rw [mem_zeroSet_iff, mem_opAdd_iff]
  refine ⟨F (J x), rfl, bfsOp F J η x - F (J x),
    bfsOp_sub_mem_of_hasSingleValuedResolvent hη hJ x, ?_⟩
  rw [hx, add_sub_cancel]

/-- Every $u \in \mathrm{zer}(F + T)$ satisfies $J(u - \eta F(u)) = u$ and
$\mathcal{B}_\eta(u - \eta F(u)) = 0$. -/
theorem bfsOp_sub_smul_eq_zero_of_mem_zeroSet {T : H → Set H} {F J : H → H} {η : ℝ}
    (hη : η ≠ 0) (hJ : HasSingleValuedResolvent T η J) {u : H}
    (hu : u ∈ zeroSet (opAdd (ofFun F) T)) :
    J (u - η • F u) = u ∧ bfsOp F J η (u - η • F u) = 0 := by
  rcases mem_opAdd_iff.mp (mem_zeroSet_iff.mp hu) with ⟨_, hFu, v, hv, hsum⟩
  rw [mem_ofFun_iff] at hFu
  rw [hFu] at hsum
  have hv_eq : v = -F u := eq_neg_of_add_eq_zero_right hsum
  have hmem : η⁻¹ • ((u - η • F u) - u) ∈ T u := by
    rw [sub_sub_cancel_left, smul_neg, inv_smul_smul₀ hη, ← hv_eq]
    exact hv
  have hJu : J (u - η • F u) = u := (hJ.eq_iff_mem hη).mpr hmem
  refine ⟨hJu, ?_⟩
  rw [bfsOp_apply, hJu, sub_sub_cancel_left, smul_neg, inv_smul_smul₀ hη, add_neg_cancel]

/-- Exact zero-set correspondence: $\mathrm{zer}(F + T) = J(\{x \mid \mathcal{B}_\eta(x) = 0\})$.
-/
theorem zeroSet_opAdd_eq_image_bfsOp_zero {T : H → Set H} (F J : H → H) {η : ℝ}
    (hη : η ≠ 0) (hJ : HasSingleValuedResolvent T η J) :
    zeroSet (opAdd (ofFun F) T) = J '' {x : H | bfsOp F J η x = 0} := by
  ext u; simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun hu ↦ let h := bfsOp_sub_smul_eq_zero_of_mem_zeroSet hη hJ hu;
      ⟨u - η • F u, h.2, h.1⟩,
    fun ⟨_, hx, hJu⟩ ↦ hJu ▸ mem_zeroSet_opAdd_of_bfsOp_eq_zero hη hJ hx⟩

/-- Algebraic step identity: $x - \eta \mathcal{B}_\eta(x) = J(x) - \eta F(J(x))$ for
$\eta \ne 0$. -/
theorem sub_smul_bfsOp_eq {F J : H → H} {η : ℝ} (hη : η ≠ 0) (x : H) :
    x - η • bfsOp F J η x = J x - η • F (J x) := by
  rw [bfsOp_apply, smul_add, smul_inv_smul₀ hη]; abel

end GroupDefs

/-- Residual comparison: if $\eta > 0$ and $J$ is $1$-Lipschitz, then the forward-backward
residual at $J(x)$ is bounded by the BFS norm at $x$:
$\|\mathcal{G}_\eta(J(x))\| \le \|\mathcal{B}_\eta(x)\|$. -/
theorem norm_fbResidual_le_norm_bfsOp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {F J : H → H} {η : ℝ} (hη : 0 < η) (hJ : LipschitzWith 1 J) (x : H) :
    ‖fbResidual F J η (J x)‖ ≤ ‖bfsOp F J η x‖ := by
  rw [fbResidual_apply, ← sub_smul_bfsOp_eq hη.ne' x, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hη.le)]
  have hdist : ‖J x - J (x - η • bfsOp F J η x)‖ ≤ ‖x - (x - η • bfsOp F J η x)‖ := by
    simpa [dist_eq_norm] using hJ.dist_le_mul x (x - η • bfsOp F J η x)
  rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg hη.le] at hdist
  calc η⁻¹ * ‖J x - J (x - η • bfsOp F J η x)‖
      ≤ η⁻¹ * (η * ‖bfsOp F J η x‖) := mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hη.le)
    _ = ‖bfsOp F J η x‖ := by rw [← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul]

section CocoercivityConst

/-- The exact BFS cocoercivity constant
$\beta_{\mathrm{BFS}}(L_g, \nu, \eta) = \frac{\eta(4 - L_g \eta) - 4\nu}{4(1 - L_g \nu)}$. -/
@[expose]
noncomputable def bfsCocoercivityConst (Lg ν η : ℝ) : ℝ :=
  (η * (4 - Lg * η) - 4 * ν) / (4 * (1 - Lg * ν))

/-- Definitional unfolding of `MonotoneOperator.bfsCocoercivityConst`. -/
theorem bfsCocoercivityConst_def (Lg ν η : ℝ) :
    bfsCocoercivityConst Lg ν η = (η * (4 - Lg * η) - 4 * ν) / (4 * (1 - Lg * ν)) := rfl

/-- Reciprocal formula for `MonotoneOperator.bfsCocoercivityConst`. -/
theorem bfsCocoercivityConst_inv_eq (Lg ν η : ℝ) :
    (bfsCocoercivityConst Lg ν η)⁻¹ = (4 * (1 - Lg * ν)) / (η * (4 - Lg * η) - 4 * ν) :=
  inv_div _ _

/-- Positivity of `bfsCocoercivityConst Lg ν η` on the open interval
$\frac{2(1 - \sqrt{1 - L_g \nu})}{L_g} < \eta < \frac{2(1 + \sqrt{1 - L_g \nu})}{L_g}$. -/
theorem bfsCocoercivityConst_pos {Lg ν η : ℝ} (hLg : 0 < Lg) (hLgν : Lg * ν < 1)
    (hη_lo : 2 * (1 - Real.sqrt (1 - Lg * ν)) / Lg < η)
    (hη_hi : η < 2 * (1 + Real.sqrt (1 - Lg * ν)) / Lg) :
    0 < bfsCocoercivityConst Lg ν η := by
  rw [bfsCocoercivityConst_def]
  have h1 : 0 < 1 - Lg * ν := sub_pos.mpr hLgν
  have hden : 0 < 4 * (1 - Lg * ν) := by positivity
  have hlo : 2 * (1 - Real.sqrt (1 - Lg * ν)) < Lg * η :=
    (div_lt_iff₀ hLg).mp hη_lo |>.trans_eq (mul_comm _ _)
  have hhi : Lg * η < 2 * (1 + Real.sqrt (1 - Lg * ν)) :=
    (mul_comm Lg η).symm ▸ (lt_div_iff₀ hLg).mp hη_hi
  have hprod : 0 < (Lg * η - 2 * (1 - Real.sqrt (1 - Lg * ν))) *
      (2 * (1 + Real.sqrt (1 - Lg * ν)) - Lg * η) :=
    mul_pos (sub_pos.mpr hlo) (sub_pos.mpr hhi)
  have hsq : Real.sqrt (1 - Lg * ν) ^ 2 = 1 - Lg * ν := Real.sq_sqrt h1.le
  have hnum_mul : Lg * (η * (4 - Lg * η) - 4 * ν) =
      (Lg * η - 2 * (1 - Real.sqrt (1 - Lg * ν))) *
        (2 * (1 + Real.sqrt (1 - Lg * ν)) - Lg * η) := by
    nlinarith [hsq]
  have hnum : 0 < η * (4 - Lg * η) - 4 * ν :=
    pos_of_mul_pos_right (hnum_mul ▸ hprod) hLg.le
  exact div_pos hnum hden

/-- For $\nu \ge 0$, $L_g > 0$, and $L_g \nu < 1$, the lower BFS threshold satisfies
$\frac{2(1 - \sqrt{1 - L_g \nu})}{L_g} \le 2\nu$. -/
theorem two_mul_one_sub_sqrt_div_le_two_mul {ν Lg : ℝ} (hν : 0 ≤ ν) (hLg : 0 < Lg)
    (hLgν : Lg * ν < 1) : 2 * (1 - Real.sqrt (1 - Lg * ν)) / Lg ≤ 2 * ν := by
  rw [div_le_iff₀ hLg]
  have h1 : 0 ≤ 1 - Lg * ν := (sub_pos.mpr hLgν).le
  have hsq : (1 - Lg * ν) ^ 2 ≤ (Real.sqrt (1 - Lg * ν)) ^ 2 := by
    rw [Real.sq_sqrt h1]
    nlinarith [mul_nonneg hLg.le hν]
  have hsqrt : 1 - Lg * ν ≤ Real.sqrt (1 - Lg * ν) :=
    (sq_le_sq₀ h1 (Real.sqrt_nonneg _)).mp hsq
  linarith

/-- For $\nu > 0$, $L_g > 0$, and $L_g \nu < 1$, the lower BFS threshold is strictly smaller
than $2\nu$: $\frac{2(1 - \sqrt{1 - L_g \nu})}{L_g} < 2\nu$. -/
theorem two_mul_one_sub_sqrt_div_lt_two_mul {ν Lg : ℝ} (hν : 0 < ν) (hLg : 0 < Lg)
    (hLgν : Lg * ν < 1) : 2 * (1 - Real.sqrt (1 - Lg * ν)) / Lg < 2 * ν := by
  rw [div_lt_iff₀ hLg]
  have h1 : 0 < 1 - Lg * ν := sub_pos.mpr hLgν
  have hsq : (1 - Lg * ν) ^ 2 < (Real.sqrt (1 - Lg * ν)) ^ 2 := by
    rw [Real.sq_sqrt h1.le]
    nlinarith [mul_pos hLg hν]
  have hsqrt : 1 - Lg * ν < Real.sqrt (1 - Lg * ν) :=
    (sq_lt_sq₀ h1.le (Real.sqrt_nonneg _)).mp hsq
  linarith

/-- Whenever $\nu \ge 0$, $L_g > 0$, $L_g \nu < 1$, $\eta > 0$, and $2\nu \le \eta$, we have
$\frac{2(1 - \sqrt{1 - L_g \nu})}{L_g} < \eta$. -/
theorem two_mul_one_sub_sqrt_div_lt_of_two_mul_le {ν Lg η : ℝ} (hν : 0 ≤ ν) (hLg : 0 < Lg)
    (hLgν : Lg * ν < 1) (hη : 0 < η) (h2ν : 2 * ν ≤ η) :
    2 * (1 - Real.sqrt (1 - Lg * ν)) / Lg < η := by
  rcases eq_or_lt_of_le hν with rfl | hpos
  · simpa using hη
  · exact (two_mul_one_sub_sqrt_div_lt_two_mul hpos hLg hLgν).trans_le h2ν

/-- Clean positivity corollary for `bfsCocoercivityConst` when $\nu \ge 0$, $\eta > 0$,
$2\nu \le \eta$, and $\eta < \frac{2(1 + \sqrt{1 - L_g \nu})}{L_g}$. -/
theorem bfsCocoercivityConst_pos_of_two_mul_le {Lg ν η : ℝ} (hν : 0 ≤ ν) (hLg : 0 < Lg)
    (hLgν : Lg * ν < 1) (hη : 0 < η) (h2ν : 2 * ν ≤ η)
    (hη_hi : η < 2 * (1 + Real.sqrt (1 - Lg * ν)) / Lg) :
    0 < bfsCocoercivityConst Lg ν η :=
  bfsCocoercivityConst_pos hLg hLgν
    (two_mul_one_sub_sqrt_div_lt_of_two_mul_le hν hLg hLgν hη h2ν) hη_hi

end CocoercivityConst

section InnerProductBFS

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **BFS cocoercivity theorem**: if $F$ is $L_g^{-1}$-cocoercive ($L_g > 0$), $T$ is
$\nu$-co-hypomonotone with $L_g \nu < 1$, and $J$ is a single-valued resolvent of $T$ at
$\eta \ne 0$, then `bfsOp F J η` is $\beta_{\mathrm{BFS}}(L_g, \nu, \eta)$-cocoercive. -/
theorem isCocoercive_bfsOp_of_hasSingleValuedResolvent {F J : H → H} {T : H → Set H}
    {Lg ν η : ℝ} (hF : IsCocoercive Lg⁻¹ F) (hT : IsSetCohypomonotone ν T)
    (hJ : HasSingleValuedResolvent T η J) (hLg : 0 < Lg) (hLgν : Lg * ν < 1) (hη : η ≠ 0) :
    IsCocoercive (bfsCocoercivityConst Lg ν η) (bfsOp F J η) := by
  rw [isCocoercive_iff]
  intro x y
  -- Step 1: Decompose operator and input differences via `du`, `dv`, and `dz`.
  let du : H := F (J x) - F (J y)
  let dv : H := η⁻¹ • (x - J x) - η⁻¹ • (y - J y)
  let dz : H := J x - J y
  have hF_ineq : Lg⁻¹ * ‖du‖ ^ 2 ≤ ⟪du, dz⟫_ℝ := hF (J x) (J y)
  have hT_ineq : -ν * ‖dv‖ ^ 2 ≤ ⟪dv, dz⟫_ℝ :=
    hT ((hJ.eq_iff_mem hη).mp rfl) ((hJ.eq_iff_mem hη).mp rfl)
  have hBdiff : bfsOp F J η x - bfsOp F J η y = du + dv := by
    rw [bfsOp_apply, bfsOp_apply]; dsimp only [du, dv]; abel
  have hxdiff : x - y = dz + η • dv := by
    dsimp only [dz, dv]
    rw [← smul_sub, smul_inv_smul₀ hη]; abel
  -- Step 2: Complete the square on the quadratic form in `(du, dv)`.
  have hD : 0 < 4 * (1 - Lg * ν) := by linarith
  let c : ℝ := bfsCocoercivityConst Lg ν η
  let s₁ : ℝ := η - 2 * Lg⁻¹
  let s₂ : ℝ := η - 2 * ν
  have hsos_nonneg : 0 ≤ Lg / (4 * (1 - Lg * ν)) * ‖s₁ • du + s₂ • dv‖ ^ 2 :=
    mul_nonneg (div_nonneg hLg.le hD.le) (sq_nonneg _)
  have hsos_exp : ‖s₁ • du + s₂ • dv‖ ^ 2 =
      s₁ ^ 2 * ‖du‖ ^ 2 + 2 * (s₁ * s₂) * ⟪du, dv⟫_ℝ + s₂ ^ 2 * ‖dv‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
      mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    ring
  have hc1 : Lg⁻¹ - c = Lg / (4 * (1 - Lg * ν)) * s₁ ^ 2 := by
    dsimp only [c, s₁]
    rw [bfsCocoercivityConst_def, div_mul_eq_mul_div, eq_div_iff hD.ne']
    field_simp [hLg.ne']; ring
  have hc2 : η - 2 * c = Lg / (4 * (1 - Lg * ν)) * (2 * (s₁ * s₂)) := by
    dsimp only [c, s₁, s₂]
    rw [bfsCocoercivityConst_def, div_mul_eq_mul_div, eq_div_iff hD.ne']
    field_simp [hLg.ne']; ring
  have hc3 : η - ν - c = Lg / (4 * (1 - Lg * ν)) * s₂ ^ 2 := by
    dsimp only [c, s₂]
    rw [bfsCocoercivityConst_def, div_mul_eq_mul_div, eq_div_iff hD.ne', sub_mul,
      div_mul_cancel₀ _ hD.ne']
    ring
  have hcomb : 0 ≤ (Lg⁻¹ - c) * ‖du‖ ^ 2 + (η - 2 * c) * ⟪du, dv⟫_ℝ + (η - ν - c) * ‖dv‖ ^ 2 :=
    calc (0 : ℝ) ≤ Lg / (4 * (1 - Lg * ν)) * ‖s₁ • du + s₂ • dv‖ ^ 2 := hsos_nonneg
      _ = Lg / (4 * (1 - Lg * ν)) *
          (s₁ ^ 2 * ‖du‖ ^ 2 + 2 * (s₁ * s₂) * ⟪du, dv⟫_ℝ + s₂ ^ 2 * ‖dv‖ ^ 2) := by
          rw [hsos_exp]
      _ = (Lg⁻¹ - c) * ‖du‖ ^ 2 + (η - 2 * c) * ⟪du, dv⟫_ℝ + (η - ν - c) * ‖dv‖ ^ 2 := by
          rw [hc1, hc2, hc3]; ring
  -- Step 3: Combine the square-completion bound with cocoercivity of `F` and co-hypomonotonicity.
  rw [hBdiff, hxdiff, norm_add_sq_real, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  change c * (‖du‖ ^ 2 + 2 * ⟪du, dv⟫_ℝ + ‖dv‖ ^ 2) ≤
    (⟪du, dz⟫_ℝ + η * ⟪du, dv⟫_ℝ) + (⟪dv, dz⟫_ℝ + η * ‖dv‖ ^ 2)
  linarith

/-- Average BFS identity for finite sums: when `s.Nonempty`, the empirical average of `bfsOp (G i)`
coincides with `bfsOp` applied to the empirical average of `G i`. -/
theorem inv_card_smul_sum_bfsOp {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (G : ι → H → H) (J : H → H) (η : ℝ) (x : H) :
    (s.card : ℝ)⁻¹ • ∑ i ∈ s, bfsOp (G i) J η x =
      bfsOp (fun z ↦ (s.card : ℝ)⁻¹ • ∑ i ∈ s, G i z) J η x := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  simp_rw [bfsOp_apply]
  rw [Finset.sum_add_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_smul,
    inv_mul_cancel₀ hcard, one_smul]

/-- Finite-sum average cocoercivity inequality for BFS operators: if each $G_i$ ($i \in s$) is
$L_g^{-1}$-cocoercive, $T$ is $\nu$-co-hypomonotone with $L_g \nu < 1$, and $J$ is a single-valued
resolvent of $T$ at $\eta \ne 0$, then
$\beta_{\mathrm{BFS}}(L_g, \nu, \eta)\, |s|^{-1} \sum_{i \in s} \|\mathcal{B}_{G_i, \eta}(x) -
\mathcal{B}_{G_i, \eta}(y)\|^2 \le |s|^{-1} \sum_{i \in s} \langle \mathcal{B}_{G_i, \eta}(x) -
\mathcal{B}_{G_i, \eta}(y), x - y \rangle$. -/
theorem inv_card_sum_inner_bfsOp_ge {ι : Type*} {s : Finset ι}
    {G : ι → H → H} {T : H → Set H} {J : H → H} {Lg ν η : ℝ}
    (hG : ∀ i ∈ s, IsCocoercive Lg⁻¹ (G i))
    (hT : IsSetCohypomonotone ν T) (hJ : HasSingleValuedResolvent T η J)
    (hLg : 0 < Lg) (hLgν : Lg * ν < 1) (hη : η ≠ 0) (x y : H) :
    bfsCocoercivityConst Lg ν η *
        ((s.card : ℝ)⁻¹ * ∑ i ∈ s, ‖bfsOp (G i) J η x - bfsOp (G i) J η y‖ ^ 2) ≤
      (s.card : ℝ)⁻¹ * ∑ i ∈ s, ⟪bfsOp (G i) J η x - bfsOp (G i) J η y, x - y⟫_ℝ := by
  have hsum : bfsCocoercivityConst Lg ν η *
      ∑ i ∈ s, ‖bfsOp (G i) J η x - bfsOp (G i) J η y‖ ^ 2 ≤
      ∑ i ∈ s, ⟪bfsOp (G i) J η x - bfsOp (G i) J η y, x - y⟫_ℝ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi ↦
      isCocoercive_bfsOp_of_hasSingleValuedResolvent (hG i hi) hT hJ hLg hLgν hη x y
  have hinv : (0 : ℝ) ≤ (s.card : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  calc bfsCocoercivityConst Lg ν η *
        ((s.card : ℝ)⁻¹ * ∑ i ∈ s, ‖bfsOp (G i) J η x - bfsOp (G i) J η y‖ ^ 2)
      = (s.card : ℝ)⁻¹ * (bfsCocoercivityConst Lg ν η *
          ∑ i ∈ s, ‖bfsOp (G i) J η x - bfsOp (G i) J η y‖ ^ 2) := by ring
    _ ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, ⟪bfsOp (G i) J η x - bfsOp (G i) J η y, x - y⟫_ℝ :=
        mul_le_mul_of_nonneg_left hsum hinv

/-- Finite-sum average norm-squared BFS bound against the empirical-average BFS inner product for
nonempty index sets $s$. -/
theorem inv_card_sum_norm_sq_bfsOp_le_inner_avg {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {G : ι → H → H} {T : H → Set H} {J : H → H} {Lg ν η : ℝ}
    (hG : ∀ i ∈ s, IsCocoercive Lg⁻¹ (G i))
    (hT : IsSetCohypomonotone ν T) (hJ : HasSingleValuedResolvent T η J)
    (hLg : 0 < Lg) (hLgν : Lg * ν < 1) (hη : η ≠ 0) (x y : H) :
    bfsCocoercivityConst Lg ν η *
        ((s.card : ℝ)⁻¹ * ∑ i ∈ s, ‖bfsOp (G i) J η x - bfsOp (G i) J η y‖ ^ 2) ≤
      ⟪bfsOp (fun z ↦ (s.card : ℝ)⁻¹ • ∑ i ∈ s, G i z) J η x -
        bfsOp (fun z ↦ (s.card : ℝ)⁻¹ • ∑ i ∈ s, G i z) J η y, x - y⟫_ℝ := by
  have hge := inv_card_sum_inner_bfsOp_ge hG hT hJ hLg hLgν hη x y
  have hinner : (s.card : ℝ)⁻¹ * ∑ i ∈ s, ⟪bfsOp (G i) J η x - bfsOp (G i) J η y, x - y⟫_ℝ =
      ⟪bfsOp (fun z ↦ (s.card : ℝ)⁻¹ • ∑ i ∈ s, G i z) J η x -
        bfsOp (fun z ↦ (s.card : ℝ)⁻¹ • ∑ i ∈ s, G i z) J η y, x - y⟫_ℝ := by
    rw [← inv_card_smul_sum_bfsOp hs G J η x, ← inv_card_smul_sum_bfsOp hs G J η y, ← smul_sub,
      real_inner_smul_left, ← Finset.sum_sub_distrib, sum_inner]
  exact hinner ▸ hge

private lemma isCocoercive_inv_card_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {G : ι → H → H} {β : ℝ} (hβ : 0 ≤ β) (hG : ∀ i ∈ s, IsCocoercive β (G i)) :
    IsCocoercive β (fun z ↦ (s.card : ℝ)⁻¹ • ∑ i ∈ s, G i z) := by
  intro x y
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  have hsum_w : ∑ _i ∈ s, (s.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard]
  have hnorm_sq := norm_sum_smul_sq_eq hsum_w (fun i ↦ G i x - G i y)
  have hnn_dbl : 0 ≤ (1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s,
      (s.card : ℝ)⁻¹ * (s.card : ℝ)⁻¹ * ‖(G i x - G i y) - (G j x - G j y)‖ ^ 2 := by
    positivity
  have havg_le : ‖(s.card : ℝ)⁻¹ • ∑ i ∈ s, (G i x - G i y)‖ ^ 2 ≤
      (s.card : ℝ)⁻¹ * ∑ i ∈ s, ‖G i x - G i y‖ ^ 2 := by
    have h1 : (s.card : ℝ)⁻¹ • ∑ i ∈ s, (G i x - G i y) =
        ∑ i ∈ s, (s.card : ℝ)⁻¹ • (G i x - G i y) := Finset.smul_sum
    rw [h1, hnorm_sq, ← Finset.mul_sum]
    linarith
  calc β * ‖(s.card : ℝ)⁻¹ • ∑ i ∈ s, G i x - (s.card : ℝ)⁻¹ • ∑ i ∈ s, G i y‖ ^ 2
      = β * ‖(s.card : ℝ)⁻¹ • ∑ i ∈ s, (G i x - G i y)‖ ^ 2 := by
        rw [← smul_sub, ← Finset.sum_sub_distrib]
    _ ≤ β * ((s.card : ℝ)⁻¹ * ∑ i ∈ s, ‖G i x - G i y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left havg_le hβ
    _ = (s.card : ℝ)⁻¹ * (β * ∑ i ∈ s, ‖G i x - G i y‖ ^ 2) := by ring
    _ = (s.card : ℝ)⁻¹ * ∑ i ∈ s, β * ‖G i x - G i y‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, ⟪G i x - G i y, x - y⟫_ℝ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ hG i hi x y)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = ⟪(s.card : ℝ)⁻¹ • ∑ i ∈ s, G i x - (s.card : ℝ)⁻¹ • ∑ i ∈ s, G i y, x - y⟫_ℝ := by
        rw [← smul_sub, ← Finset.sum_sub_distrib, real_inner_smul_left, sum_inner]

/-- Empirical-average BFS operator cocoercivity for a finite family of $L_g^{-1}$-cocoercive
operators over a nonempty finset $s$. -/
theorem isCocoercive_bfsOp_inv_card_sum_of_hasSingleValuedResolvent {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {G : ι → H → H} {T : H → Set H} {J : H → H} {Lg ν η : ℝ}
    (hG : ∀ i ∈ s, IsCocoercive Lg⁻¹ (G i))
    (hT : IsSetCohypomonotone ν T) (hJ : HasSingleValuedResolvent T η J)
    (hLg : 0 < Lg) (hLgν : Lg * ν < 1) (hη : η ≠ 0) :
    IsCocoercive (bfsCocoercivityConst Lg ν η)
      (bfsOp (fun z ↦ (s.card : ℝ)⁻¹ • ∑ i ∈ s, G i z) J η) :=
  isCocoercive_bfsOp_of_hasSingleValuedResolvent
    (isCocoercive_inv_card_sum hs (inv_nonneg.mpr hLg.le) hG) hT hJ hLg hLgν hη

end InnerProductBFS

section HilbertBFS

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Hilbert-space BFS cocoercivity specialization: for maximally $\nu$-co-hypomonotone $T$,
$L_g^{-1}$-cocoercive $F$ ($L_g > 0$, $L_g \nu < 1$), and $\nu < \eta$ with $\eta \ne 0$,
`bfsOp F (resolvent T η) η` is $\beta_{\mathrm{BFS}}(L_g, \nu, \eta)$-cocoercive. -/
theorem IsMaximalCohypomonotone.isCocoercive_bfsOp_resolvent {F : H → H} {T : H → Set H}
    {Lg ν η : ℝ} (hT : IsMaximalCohypomonotone ν T) (hF : IsCocoercive Lg⁻¹ F)
    (hLg : 0 < Lg) (hLgν : Lg * ν < 1) (hη : ν < η) (hη0 : η ≠ 0) :
    IsCocoercive (bfsCocoercivityConst Lg ν η) (bfsOp F (resolvent T η) η) :=
  isCocoercive_bfsOp_of_hasSingleValuedResolvent hF hT.isSetCohypomonotone
    (hT.hasSingleValuedResolvent hη) hLg hLgν hη0

/-- Hilbert-space finite-sum average cocoercivity specialization for BFS operators with
`resolvent T η`. -/
theorem IsMaximalCohypomonotone.inv_card_sum_inner_bfsOp_resolvent_ge {ι : Type*} {s : Finset ι}
    {G : ι → H → H} {T : H → Set H} {Lg ν η : ℝ} (hT : IsMaximalCohypomonotone ν T)
    (hG : ∀ i ∈ s, IsCocoercive Lg⁻¹ (G i)) (hLg : 0 < Lg) (hLgν : Lg * ν < 1)
    (hη : ν < η) (hη0 : η ≠ 0) (x y : H) :
    bfsCocoercivityConst Lg ν η *
        ((s.card : ℝ)⁻¹ * ∑ i ∈ s,
          ‖bfsOp (G i) (resolvent T η) η x - bfsOp (G i) (resolvent T η) η y‖ ^ 2) ≤
      (s.card : ℝ)⁻¹ * ∑ i ∈ s,
        ⟪bfsOp (G i) (resolvent T η) η x - bfsOp (G i) (resolvent T η) η y, x - y⟫_ℝ :=
  inv_card_sum_inner_bfsOp_ge hG hT.isSetCohypomonotone (hT.hasSingleValuedResolvent hη)
    hLg hLgν hη0 x y

end HilbertBFS

end BackwardForwardSplitting

/-! ### Non-Degenerate Witnesses and Threshold Sharpness -/

section ResolventWitnesses

private lemma isCocoercive_planarSpiralOp_self (a : ℝ) :
    IsCocoercive (a / (a ^ 2 + a ^ 2)) (planarSpiralOp a a) := by
  intro x y
  rw [← planarSpiralOp_sub, inner_planarSpiralOp_self, norm_sq_planarSpiralOp]
  by_cases ha0 : a = 0
  · subst ha0; simp
  · have hden : 0 < a ^ 2 + a ^ 2 := by positivity
    rw [show a / (a ^ 2 + a ^ 2) * ((a ^ 2 + a ^ 2) * ‖x - y‖ ^ 2) = a * ‖x - y‖ ^ 2 by
      field_simp [hden.ne']]

/-- Positive non-degenerate witness for maximal co-hypomonotonicity and BFS cocoercivity on
`EuclideanSpace ℝ (Fin 2)`: $\nu = \tfrac{1}{4}$, $T = (S_{-1/4, 1/2})^{-1}$ (nonmonotone and
maximally $(1/4)$-co-hypomonotone), $F = S_{1/2, 1/2}$ ($1$-cocoercive), $L_g = 1$, $\eta = 1$,
$\beta_{\mathrm{BFS}} = \tfrac{2}{3} > 0$, and $\mathcal{B}_1(1, 0) \ne 0$. -/
theorem exists_nontrivial_maximalCohypomonotone_bfsOp_witness :
    ∃ (ν Lg η : ℝ)
      (T : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)))
      (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x₀ : EuclideanSpace ℝ (Fin 2)),
      0 < ν ∧ 0 < Lg ∧ Lg * ν < 1 ∧ ν < η ∧ 2 * ν ≤ η ∧
      0 < bfsCocoercivityConst Lg ν η ∧
      IsMaximalCohypomonotone ν T ∧ ¬ IsSetMonotone T ∧
      IsCocoercive Lg⁻¹ F ∧ F x₀ ≠ 0 ∧
      IsCocoercive (bfsCocoercivityConst Lg ν η) (bfsOp F (resolvent T η) η) ∧
      bfsOp F (resolvent T η) η x₀ ≠ 0 := by
  -- Step 1: Instantiate planar spiral operators `T`, `F` and verify baseline hypotheses.
  let T : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
    opInv (ofFun (planarSpiralOp (-(1 / 4 : ℝ)) (1 / 2 : ℝ)))
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    planarSpiralOp (1 / 2 : ℝ) (1 / 2 : ℝ)
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hT_max : IsMaximalCohypomonotone (1 / 4 : ℝ) T := by
    simpa only [T, neg_neg] using
      isMaximalCohypomonotone_opInv_planarSpiralOp (-(1 / 4 : ℝ)) (1 / 2 : ℝ)
  have hT_not_mono : ¬ IsSetMonotone T :=
    not_isSetMonotone_opInv_planarSpiralOp (b := 1 / 2) (by norm_num)
  have hF_coc : IsCocoercive (1 : ℝ)⁻¹ F := by
    simpa only [show (1 / 2 : ℝ) / ((1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2) = (1 : ℝ)⁻¹ by norm_num]
      using isCocoercive_planarSpiralOp_self (1 / 2)
  have hFx₀ : F x₀ ≠ 0 := by
    intro h0
    have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
    have hx0 : x₀ 0 = 1 := rfl
    have hx1 : x₀ 1 = 0 := rfl
    simp only [F, planarSpiralOp_apply_zero, hx0, hx1, PiLp.zero_apply] at hc
    norm_num at hc
  -- Step 2: Deduce BFS cocoercivity and show `bfsOp F (resolvent T 1) 1 x₀ ≠ 0`.
  have hconst_pos : 0 < bfsCocoercivityConst (1 : ℝ) (1 / 4 : ℝ) 1 := by
    rw [bfsCocoercivityConst_def]; norm_num
  have hbfs_coc : IsCocoercive (bfsCocoercivityConst 1 (1 / 4) 1) (bfsOp F (resolvent T 1) 1) :=
    hT_max.isCocoercive_bfsOp_resolvent hF_coc zero_lt_one (by norm_num) (by norm_num) one_ne_zero
  have hbfs_ne : bfsOp F (resolvent T 1) 1 x₀ ≠ 0 := by
    intro h0
    have hz := mem_zeroSet_opAdd_of_bfsOp_eq_zero one_ne_zero
      (hT_max.hasSingleValuedResolvent (by norm_num)) h0
    set u : EuclideanSpace ℝ (Fin 2) := resolvent T 1 x₀
    rcases mem_opAdd_iff.mp (mem_zeroSet_iff.mp hz) with ⟨_, hFu, v, hv, hsum⟩
    rw [mem_ofFun_iff] at hFu
    rw [hFu] at hsum
    have hv_eq : v = -F u := eq_neg_of_add_eq_zero_right hsum
    have hu_eq : u = planarSpiralOp (-(1 / 4 : ℝ)) (1 / 2 : ℝ) (-F u) := by
      have hv_mem : -F u ∈ T u := hv_eq ▸ hv
      simpa only [T, mem_opInv_iff, mem_ofFun_iff] using hv_mem
    have hinner_lhs : ⟪u, -F u⟫_ℝ = -(1 / 2 : ℝ) * ‖u‖ ^ 2 := by
      rw [inner_neg_right, real_inner_comm, inner_planarSpiralOp_self]; ring
    have hinner_rhs : ⟪planarSpiralOp (-(1 / 4 : ℝ)) (1 / 2 : ℝ) (-F u), -F u⟫_ℝ =
        -(1 / 8 : ℝ) * ‖u‖ ^ 2 := by
      rw [inner_planarSpiralOp_self, norm_neg, norm_sq_planarSpiralOp]; ring
    have hu0 : u = 0 := by
      have heq_in : -(1 / 2 : ℝ) * ‖u‖ ^ 2 = -(1 / 8 : ℝ) * ‖u‖ ^ 2 := by
        rw [← hinner_lhs, ← hinner_rhs, ← hu_eq]
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg u])
    have hx_sub : (1 : ℝ)⁻¹ • (x₀ - u) ∈ T u :=
      hT_max.sub_resolvent_mem (by norm_num) one_ne_zero x₀
    rw [hu0, sub_zero, inv_one, one_smul] at hx_sub
    have hx_eq : (0 : EuclideanSpace ℝ (Fin 2)) =
        planarSpiralOp (-(1 / 4 : ℝ)) (1 / 2 : ℝ) x₀ := by
      simpa only [T, mem_opInv_iff, mem_ofFun_iff] using hx_sub
    have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hx_eq
    have hx0 : x₀ 0 = 1 := rfl
    have hx1 : x₀ 1 = 0 := rfl
    simp only [PiLp.zero_apply, planarSpiralOp_apply_zero, hx0, hx1] at hc
    norm_num at hc
  exact ⟨1 / 4, 1, 1, T, F, x₀, by norm_num, zero_lt_one, by norm_num, by norm_num, by norm_num,
    hconst_pos, hT_max, hT_not_mono, hF_coc, hFx₀, hbfs_coc, hbfs_ne⟩

/-- Sharpness witness for the $2\nu \le \eta$ resolvent nonexpansiveness threshold: on
$\mathbb{R}$, $T = -\mathrm{Id}$ is maximally $1$-co-hypomonotone, and at $\eta = 3/2$
($\nu < \eta < 2\nu$) its single-valued resolvent is $J(x) = -2x$, which fails to be
$1$-Lipschitz. -/
theorem exists_isMaximalCohypomonotone_not_lipschitzWith_one_resolvent :
    ∃ (ν η : ℝ) (T : ℝ → Set ℝ),
      0 < ν ∧ ν < η ∧ η < 2 * ν ∧ IsMaximalCohypomonotone ν T ∧
      HasSingleValuedResolvent T η (fun x : ℝ ↦ -2 * x) ∧
      resolvent T η = (fun x : ℝ ↦ -2 * x) ∧
      ¬ LipschitzWith 1 (resolvent T η) := by
  let T : ℝ → Set ℝ := ofFun (fun x : ℝ ↦ -x)
  have hT : IsMaximalCohypomonotone (1 : ℝ) T := isMaximalCohypomonotone_ofFun_neg_id
  have hres : resolvent T (3 / 2 : ℝ) = fun x : ℝ ↦ -2 * x := by
    funext x; symm
    rw [hT.eq_resolvent_iff (by norm_num : (1 : ℝ) < 3 / 2)]
    refine ⟨-(-2 * x), rfl, ?_⟩
    simp only [smul_eq_mul]; ring
  have hJ : HasSingleValuedResolvent T (3 / 2 : ℝ) (fun x : ℝ ↦ -2 * x) := by
    rw [← hres]
    exact hT.hasSingleValuedResolvent (by norm_num)
  refine ⟨1, 3 / 2, T, zero_lt_one, by norm_num, by norm_num, hT, hJ, hres, fun hlip ↦ ?_⟩
  have hdist := hlip.dist_le_mul (1 : ℝ) 0
  rw [hres] at hdist
  norm_num [Real.dist_eq] at hdist

/-- Sharpness witness for the lower BFS cocoercivity threshold
$\frac{2(1 - \sqrt{1 - L_g \nu})}{L_g} < \eta$: on `EuclideanSpace ℝ (Fin 2)` with $\nu = 1$,
$L_g = \tfrac{1}{2}$, $\eta = \tfrac{21}{20}$ (so $\nu < \eta <
\frac{2(1 - \sqrt{1 - L_g \nu})}{L_g} < \frac{2(1 + \sqrt{1 - L_g \nu})}{L_g}$),
$T = (S_{-1, 1/2})^{-1}$, and $F = S_{1/4, 1/4}$ ($2$-cocoercive), the BFS operator at
$x_0 = (1, 0)$ satisfies $\langle \mathcal{B}_\eta(x_0) - \mathcal{B}_\eta(0), x_0 - 0 \rangle =
-\tfrac{25}{202} < 0$, so $\mathcal{B}_\eta$ is neither monotone nor $\beta$-cocoercive for any
$\beta \ge 0$. -/
theorem exists_bfsOp_not_monotone_below_threshold :
    ∃ (ν Lg η : ℝ)
      (T : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)))
      (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x₀ : EuclideanSpace ℝ (Fin 2)),
      0 < ν ∧ 0 < Lg ∧ Lg * ν < 1 ∧ ν < η ∧
      η < 2 * (1 - Real.sqrt (1 - Lg * ν)) / Lg ∧
      η < 2 * (1 + Real.sqrt (1 - Lg * ν)) / Lg ∧
      IsMaximalCohypomonotone ν T ∧ IsCocoercive Lg⁻¹ F ∧
      ⟪bfsOp F (resolvent T η) η x₀ - bfsOp F (resolvent T η) η 0, x₀ - 0⟫_ℝ = -(25 / 202) ∧
      ¬ IsMonotoneOperator (bfsOp F (resolvent T η) η) ∧
      ∀ β : ℝ, 0 ≤ β → ¬ IsCocoercive β (bfsOp F (resolvent T η) η) := by
  -- Step 1: Set parameters below the lower BFS threshold and verify operator hypotheses.
  let ν : ℝ := 1
  let Lg : ℝ := 1 / 2
  let η : ℝ := 21 / 20
  let T : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
    opInv (ofFun (planarSpiralOp (-1 : ℝ) (1 / 2 : ℝ)))
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    planarSpiralOp (1 / 4 : ℝ) (1 / 4 : ℝ)
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hT : IsMaximalCohypomonotone ν T := by
    simpa only [ν, T, neg_neg] using
      isMaximalCohypomonotone_opInv_planarSpiralOp (-1 : ℝ) (1 / 2 : ℝ)
  have hF : IsCocoercive Lg⁻¹ F := by
    simpa only [Lg, show (1 / 4 : ℝ) / ((1 / 4 : ℝ) ^ 2 + (1 / 4 : ℝ) ^ 2) = (1 / 2 : ℝ)⁻¹ by
      norm_num] using isCocoercive_planarSpiralOp_self (1 / 4)
  have hsqrt_lo : Real.sqrt (1 - (1 / 2 : ℝ) * 1) < 59 / 80 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hlo : η < 2 * (1 - Real.sqrt (1 - Lg * ν)) / Lg := by
    dsimp only [η, Lg, ν]; linarith
  have hhi : η < 2 * (1 + Real.sqrt (1 - Lg * ν)) / Lg := by
    have hs : 0 ≤ Real.sqrt (1 - (1 / 2 : ℝ) * 1) := Real.sqrt_nonneg _
    dsimp only [η, Lg, ν]; linarith
  -- Step 2: Evaluate `resolvent T η` and `bfsOp` explicitly at `0` and `x₀`.
  have hJ0 : resolvent T η 0 = 0 := by
    symm; rw [hT.eq_resolvent_iff (by norm_num [ν, η])]
    exact ⟨0, (mem_opInv_iff.trans mem_ofFun_iff).mpr (planarSpiralOp_zero _ _).symm, by simp⟩
  let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![80 / 101, 210 / 101]
  let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![20 / 101, -(200 / 101)]
  have hJx : resolvent T η x₀ = z₀ := by
    symm; rw [hT.eq_resolvent_iff (by norm_num [ν, η])]
    refine ⟨u₀, (mem_opInv_iff.trans mem_ofFun_iff).mpr ?_, ?_⟩
    · ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, planarSpiralOp_apply_zero, z₀, u₀,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
      · simp only [Fin.mk_one, Fin.isValue, planarSpiralOp_apply_one, z₀, u₀,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
    · ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          z₀, u₀, x₀, η, Matrix.cons_val_zero]
        norm_num
      · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          z₀, u₀, x₀, η, Matrix.cons_val_one]
        norm_num
  have hbfs0 : bfsOp F (resolvent T η) η 0 = 0 := by
    rw [bfsOp_apply, hJ0, sub_zero, smul_zero, add_zero]
    exact planarSpiralOp_zero _ _
  have hbfsx : bfsOp F (resolvent T η) η x₀ =
      WithLp.toLp 2 ![-(25 / 202), -(255 / 202)] := by
    rw [bfsOp_apply, hJx]
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul, F, planarSpiralOp_apply_zero, z₀, x₀, η,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul, F, planarSpiralOp_apply_one, z₀, x₀, η,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  -- Step 3: Compute the negative inner product and rule out monotonicity and cocoercivity.
  have hinner : ⟪bfsOp F (resolvent T η) η x₀ - bfsOp F (resolvent T η) η 0, x₀ - 0⟫_ℝ =
      -(25 / 202) := by
    rw [hbfsx, hbfs0, sub_zero, sub_zero, PiLp.inner_apply, Fin.sum_univ_two]
    have hx0 : x₀ 0 = 1 := rfl
    have hx1 : x₀ 1 = 0 := rfl
    simp only [RCLike.inner_apply, conj_trivial, hx0, hx1, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hnot_mono : ¬ IsMonotoneOperator (bfsOp F (resolvent T η) η) := by
    intro hmono
    have hge := hmono x₀ 0
    linarith
  refine ⟨ν, Lg, η, T, F, x₀, by norm_num [ν], by norm_num [Lg], by norm_num [Lg, ν],
    by norm_num [ν, η], hlo, hhi, hT, hF, hinner, hnot_mono, fun β hβ hcoc ↦ ?_⟩
  exact hnot_mono (hcoc.isMonotoneOperator hβ)

end ResolventWitnesses

end MonotoneOperator
