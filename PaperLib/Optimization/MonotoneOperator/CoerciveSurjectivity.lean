module

public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import PaperLib.Optimization.MonotoneOperator.Yosida
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Local Boundedness, Interior Sum Qualification, and Coercive Surjectivity of Monotone Operators

Finite-dimensional regularity, sum maximal monotonicity, and surjectivity criteria for set-valued
monotone and maximally monotone operators $A : H \to \mathcal{P}(H)$ on real inner product spaces
under standard Lean axioms:

1. **Sequential norm-closedness of the graph**: `IsMaximalMonotone.mem_of_tendsto`.
2. **Local boundedness on the interior of the effective domain**: on a finite-dimensional real
   inner product space, every set-valued monotone operator is locally bounded around any point of
   $\mathrm{int}(\mathrm{dom}(A))$
   (`IsSetMonotone.exists_norm_le_on_closedBall_of_mem_interior_effectiveDomain`).
3. **Maximal monotonicity of sums under interior domain overlap**: on a finite-dimensional real
   inner product space, if $A$ and $B$ are maximally monotone and
   $\mathrm{dom}(A) \cap \mathrm{int}(\mathrm{dom}(B)) \neq \emptyset$, then $A + B$ is maximally
   monotone (`IsMaximalMonotone.opAdd_of_mem_interior` and symmetric variant
   `IsMaximalMonotone.opAdd_of_interior_inter`).
4. **Set-valued coercivity and surjectivity**: `IsSetCoercive`, quotient and graph-filter
   characterizations, preservation under value shifts, positive scaling, strong monotonicity at the
   origin, and monotone perturbations vanishing at the origin, together with finite-dimensional
   surjectivity and nonemptiness of the zero set for coercive maximally monotone operators and for
   maximally monotone operators with bounded effective domain
   (`IsMaximalMonotone.surjective_of_isSetCoercive`,
   `IsMaximalMonotone.surjective_of_isBounded_effectiveDomain`).
5. **Non-vacuity and sharpness witnesses**: concrete two-dimensional unbounded half-plane and
   unit-ball normal-cone witnesses on `EuclideanSpace ℝ (Fin 2)` alongside the scalar exponential
   sharpness counterexample `ofFun Real.exp` showing that maximal monotonicity without coercivity
   or bounded effective domain fails surjectivity and has empty zero set.

## Main declarations

- Graph convergence: `MonotoneOperator.IsMaximalMonotone.mem_of_tendsto`.
- Interior local boundedness:
  `MonotoneOperator.IsSetMonotone.exists_norm_le_on_closedBall_of_mem_interior_effectiveDomain`.
- Yosida bounds & sum theorem:
  `MonotoneOperator.IsMaximalMonotone.norm_yosidaApprox_le_of_mem`,
  `MonotoneOperator.IsMaximalMonotone.inner_yosidaApprox_sub_ge`,
  `MonotoneOperator.IsMaximalMonotone.exists_yosidaApprox_add_mem_eq`,
  `MonotoneOperator.IsMaximalMonotone.opAdd_of_mem_interior`,
  `MonotoneOperator.IsMaximalMonotone.opAdd_of_interior_inter`.
- Set-valued coercivity & surjectivity:
  `MonotoneOperator.IsSetCoercive`, `MonotoneOperator.isSetCoercive_def`,
  `MonotoneOperator.isSetCoercive_iff`, `MonotoneOperator.isSetCoercive_iff_div`,
  `MonotoneOperator.isSetCoercive_iff_tendsto_graph`,
  `MonotoneOperator.IsSetCoercive.of_isBounded_effectiveDomain`,
  `MonotoneOperator.IsSetCoercive.shiftValOp`, `MonotoneOperator.IsSetCoercive.opSmul`,
  `MonotoneOperator.IsSetStronglyMonotone.isSetCoercive`,
  `MonotoneOperator.IsSetCoercive.of_monotone_add_zero_mem_effectiveDomain`,
  `MonotoneOperator.IsSetCoercive.of_monotone_add_zero_mem`,
  `MonotoneOperator.IsSetCoercive.opAdd_of_zero_mem`,
  `MonotoneOperator.IsMaximalMonotone.zero_mem_range_of_isSetCoercive`,
  `MonotoneOperator.IsMaximalMonotone.surjective_of_isSetCoercive`,
  `MonotoneOperator.IsMaximalMonotone.operatorRange_eq_univ_of_isSetCoercive`,
  `MonotoneOperator.IsMaximalMonotone.zero_mem_range_of_isBounded_effectiveDomain`,
  `MonotoneOperator.IsMaximalMonotone.surjective_of_isBounded_effectiveDomain`,
  `MonotoneOperator.IsMaximalMonotone.operatorRange_eq_univ_of_isBounded_effectiveDomain`.
- Non-vacuity & sharpness witnesses:
  `MonotoneOperator.exists_euclid2_opAdd_coercive_surjective`,
  `MonotoneOperator.surjective_convexNormalCone_closedBall_euclid2`,
  `MonotoneOperator.isMaximalMonotone_ofFun_exp_not_coercive`.

## References

* Petru Jebelean, *Potential systems with singular $\Phi$-Laplacian*, arXiv:2406.09090 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Metric Set Topology
open scoped InnerProductSpace NNReal

namespace MonotoneOperator

/-! ### Sequential Norm-Closedness of Maximal Monotone Graphs -/

section ClosedGraph

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Sequential norm-closedness of the graph of a maximally monotone operator: if $x_n \to x$,
$u_n \to u$, and $u_n \in A(x_n)$ for all $n \in \mathbb{N}$, then $u \in A(x)$. -/
theorem IsMaximalMonotone.mem_of_tendsto {A : H → Set H} (hA : IsMaximalMonotone A)
    {xs us : ℕ → H} {x u : H} (hx : Tendsto xs atTop (𝓝 x)) (hu : Tendsto us atTop (𝓝 u))
    (hmem : ∀ n, us n ∈ A (xs n)) : u ∈ A x :=
  hA.mem_of_monotone fun _ _ hv ↦
    ge_of_tendsto ((hx.sub tendsto_const_nhds).inner (hu.sub tendsto_const_nhds))
      (Filter.Eventually.of_forall fun n ↦ hA.isSetMonotone (hmem n) hv)

end ClosedGraph

/-! ### Finite-Dimensional Local Boundedness on the Interior of the Effective Domain -/

section LocalBoundedness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- On a finite-dimensional real inner product space, every set-valued monotone operator $A$ is
locally bounded at each point $x_0 \in \mathrm{int}(\mathrm{dom}(A))$: there exist $\delta > 0$
and $M \ge 0$ such that $\overline{B}(x_0, \delta) \subseteq \mathrm{dom}(A)$ and $\|u\| \le M$
for all $x \in \overline{B}(x_0, \delta)$ and all $u \in A(x)$. -/
theorem IsSetMonotone.exists_norm_le_on_closedBall_of_mem_interior_effectiveDomain
    [FiniteDimensional ℝ H] {A : H → Set H} (hA : IsSetMonotone A) {x₀ : H}
    (hx₀ : x₀ ∈ interior (effectiveDomain A)) :
    ∃ δ > 0, ∃ M ≥ 0, Metric.closedBall x₀ δ ⊆ effectiveDomain A ∧
      ∀ x ∈ Metric.closedBall x₀ δ, ∀ u ∈ A x, ‖u‖ ≤ M := by
  classical
  obtain ⟨r, hr, hr_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  set m : ℕ := Module.finrank ℝ H
  by_cases hm : m = 0
  · have hsub : Subsingleton H := (Module.finrank_zero_iff (R := ℝ) (M := H)).mp hm
    refine ⟨r, hr, 0, le_rfl, hr_sub, fun x _ u _ ↦ ?_⟩
    rw [Subsingleton.elim u 0, norm_zero]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    let e : OrthonormalBasis (Fin m) ℝ H := stdOrthonormalBasis ℝ H
    let R : ℝ := 2 * Real.sqrt (m : ℝ)
    have hR_pos : 0 < R := by positivity
    let δ : ℝ := r / (R + 1)
    have hδ_pos : 0 < δ := div_pos hr (by positivity)
    have hR1_mul : (R + 1) * δ = r := mul_div_cancel₀ r (by positivity)
    have hδ_le_r : δ ≤ r := by nlinarith
    have hRδ_nonneg : 0 ≤ R * δ := by positivity
    have hRδ_le_r : R * δ ≤ r := by nlinarith
    let zPos : Fin m → H := fun i ↦ x₀ + (R * δ) • e i
    let zNeg : Fin m → H := fun i ↦ x₀ - (R * δ) • e i
    have hzPos_mem : ∀ i, zPos i ∈ effectiveDomain A := fun i ↦ hr_sub <| by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub_eq : zPos i - x₀ = (R * δ) • e i := add_sub_cancel_left x₀ _
      rw [hsub_eq, norm_smul, Real.norm_of_nonneg hRδ_nonneg, e.orthonormal.1 i, mul_one]
      exact hRδ_le_r
    have hzNeg_mem : ∀ i, zNeg i ∈ effectiveDomain A := fun i ↦ hr_sub <| by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub_eq : zNeg i - x₀ = -((R * δ) • e i) := by simp [zNeg, sub_eq_add_neg]
      rw [hsub_eq, norm_neg, norm_smul, Real.norm_of_nonneg hRδ_nonneg, e.orthonormal.1 i, mul_one]
      exact hRδ_le_r
    let wPos : Fin m → H := fun i ↦ (mem_effectiveDomain_iff.mp (hzPos_mem i)).choose
    have hwPos : ∀ i, wPos i ∈ A (zPos i) := fun i ↦
      (mem_effectiveDomain_iff.mp (hzPos_mem i)).choose_spec
    let wNeg : Fin m → H := fun i ↦ (mem_effectiveDomain_iff.mp (hzNeg_mem i)).choose
    have hwNeg : ∀ i, wNeg i ∈ A (zNeg i) := fun i ↦
      (mem_effectiveDomain_iff.mp (hzNeg_mem i)).choose_spec
    let W : ℝ := ∑ i : Fin m, (‖wPos i‖ + ‖wNeg i‖)
    have hW_nonneg : 0 ≤ W := Finset.sum_nonneg fun i _ ↦ by positivity
    have hwPos_le : ∀ i, ‖wPos i‖ ≤ W := fun i ↦
      (le_add_of_nonneg_right (norm_nonneg (wNeg i))).trans
        (Finset.single_le_sum (f := fun j : Fin m ↦ ‖wPos j‖ + ‖wNeg j‖)
          (fun j _ ↦ by positivity) (Finset.mem_univ i))
    have hwNeg_le : ∀ i, ‖wNeg i‖ ≤ W := fun i ↦
      (le_add_of_nonneg_left (norm_nonneg (wPos i))).trans
        (Finset.single_le_sum (f := fun j : Fin m ↦ ‖wPos j‖ + ‖wNeg j‖)
          (fun j _ ↦ by positivity) (Finset.mem_univ i))
    refine ⟨δ, hδ_pos, (R + 1) * W, by positivity,
      (Metric.closedBall_subset_closedBall hδ_le_r).trans hr_sub, fun x hx u hu ↦ ?_⟩
    have hx_dist : ‖x - x₀‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have hcoord : ∀ i : Fin m,
        R ^ 2 * ⟪e i, u⟫_ℝ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ((R + 1) * W) ^ 2 := fun i ↦ by
      have hmono_pos := hA (hwPos i) hu
      have hdiff_pos : zPos i - x = (R * δ) • e i - (x - x₀) := by simp [zPos]; abel
      have hnorm_pos : ‖zPos i - x‖ ≤ (R + 1) * δ := by
        rw [hdiff_pos]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg hRδ_nonneg, e.orthonormal.1 i, mul_one]
        linarith
      have hexp_pos : ⟪zPos i - x, wPos i - u⟫_ℝ =
          ⟪zPos i - x, wPos i⟫_ℝ - R * δ * ⟪e i, u⟫_ℝ + ⟪x - x₀, u⟫_ℝ := by
        rw [inner_sub_right]
        conv_lhs => arg 2; rw [hdiff_pos]
        simp only [inner_sub_left, real_inner_smul_left]
        ring
      have hbound_pos1 : ⟪zPos i - x, wPos i⟫_ℝ ≤ (R + 1) * δ * W :=
        (real_inner_le_norm _ _).trans (mul_le_mul hnorm_pos (hwPos_le i) (norm_nonneg _)
          (by positivity))
      have hbound_pos2 : ⟪x - x₀, u⟫_ℝ ≤ δ * ‖u‖ :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx_dist (norm_nonneg u))
      have hupper : R * ⟪e i, u⟫_ℝ ≤ ‖u‖ + (R + 1) * W := by
        have hmul : δ * (R * ⟪e i, u⟫_ℝ) ≤ δ * (‖u‖ + (R + 1) * W) := by linarith
        exact le_of_mul_le_mul_left hmul hδ_pos
      have hmono_neg := hA (hwNeg i) hu
      have hdiff_neg : zNeg i - x = -((R * δ) • e i) - (x - x₀) := by simp [zNeg]; abel
      have hnorm_neg : ‖zNeg i - x‖ ≤ (R + 1) * δ := by
        rw [hdiff_neg]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_neg, norm_smul, Real.norm_of_nonneg hRδ_nonneg, e.orthonormal.1 i, mul_one]
        linarith
      have hexp_neg : ⟪zNeg i - x, wNeg i - u⟫_ℝ =
          ⟪zNeg i - x, wNeg i⟫_ℝ + R * δ * ⟪e i, u⟫_ℝ + ⟪x - x₀, u⟫_ℝ := by
        rw [inner_sub_right]
        conv_lhs => arg 2; rw [hdiff_neg]
        simp only [inner_sub_left, inner_neg_left, real_inner_smul_left]
        ring
      have hbound_neg1 : ⟪zNeg i - x, wNeg i⟫_ℝ ≤ (R + 1) * δ * W :=
        (real_inner_le_norm _ _).trans (mul_le_mul hnorm_neg (hwNeg_le i) (norm_nonneg _)
          (by positivity))
      have hlower : -(R * ⟪e i, u⟫_ℝ) ≤ ‖u‖ + (R + 1) * W := by
        have hmul : δ * (-(R * ⟪e i, u⟫_ℝ)) ≤ δ * (‖u‖ + (R + 1) * W) := by linarith
        exact le_of_mul_le_mul_left hmul hδ_pos
      nlinarith [sq_nonneg (‖u‖ - (R + 1) * W)]
    have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hcoord i
    rw [← Finset.mul_sum, e.sum_sq_inner_right u, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum_le
    have hR_sq : R ^ 2 = 4 * (m : ℝ) := by
      dsimp [R]
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
      ring
    rw [hR_sq] at hsum_le
    have hsq_le : ‖u‖ ^ 2 ≤ ((R + 1) * W) ^ 2 := by nlinarith
    have hM_nonneg : 0 ≤ (R + 1) * W := by positivity
    nlinarith [norm_nonneg u]

end LocalBoundedness

/-! ### Yosida Bounds and Maximal Monotonicity of Sums under Interior Overlap -/

section InteriorSum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For a maximally monotone operator $A$, any $\lambda > 0$, and any $u_0 \in A(x_0)$, the Yosida
approximation satisfies $\|A_\lambda(x_0)\| \le \|u_0\|$. -/
theorem IsMaximalMonotone.norm_yosidaApprox_le_of_mem [CompleteSpace H] {A : H → Set H}
    (hA : IsMaximalMonotone A) {lam : ℝ} (hlam : 0 < lam) {x₀ u₀ : H} (hu₀ : u₀ ∈ A x₀) :
    ‖yosidaApprox A lam x₀‖ ≤ ‖u₀‖ := by
  set w := yosidaApprox A lam x₀
  have hw_mem : w ∈ A (resolvent A lam x₀) := yosidaApprox_mem_resolvent hA hlam x₀
  have hsub : x₀ - resolvent A lam x₀ = lam • w := by
    dsimp [w]
    rw [smul_inv_smul₀ hlam.ne']
  have hmono : 0 ≤ ⟪x₀ - resolvent A lam x₀, u₀ - w⟫_ℝ := hA.isSetMonotone hu₀ hw_mem
  rw [hsub, real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq] at hmono
  have hle : ‖w‖ ^ 2 ≤ ⟪w, u₀⟫_ℝ := by nlinarith [nonneg_of_mul_nonneg_right hmono hlam]
  have hcs : ⟪w, u₀⟫_ℝ ≤ ‖w‖ * ‖u₀‖ := real_inner_le_norm w u₀
  nlinarith [norm_nonneg w, norm_nonneg u₀]

/-- Lower bound on $\langle x - x_0, A_\lambda(x) - u_0 \rangle$ for any $u_0 \in A(x_0)$ and
$\lambda > 0$: one has $-\lambda \|u_0\|^2 / 4 \le \langle x - x_0, A_\lambda(x) - u_0 \rangle$. -/
theorem IsMaximalMonotone.inner_yosidaApprox_sub_ge [CompleteSpace H] {A : H → Set H}
    (hA : IsMaximalMonotone A) {lam : ℝ} (hlam : 0 < lam) {x₀ u₀ : H} (hu₀ : u₀ ∈ A x₀) (x : H) :
    -(lam * ‖u₀‖ ^ 2 / 4) ≤ ⟪x - x₀, yosidaApprox A lam x - u₀⟫_ℝ := by
  set u := yosidaApprox A lam x
  have hu_mem : u ∈ A (resolvent A lam x) := yosidaApprox_mem_resolvent hA hlam x
  have hres : resolvent A lam x - x₀ = (x - x₀) - lam • u := by
    have h1 : x - resolvent A lam x = lam • u := by
      dsimp [u]
      rw [smul_inv_smul₀ hlam.ne']
    calc
      resolvent A lam x - x₀ = (x - x₀) - (x - resolvent A lam x) := by abel
      _ = (x - x₀) - lam • u := by rw [h1]
  have hmono : 0 ≤ ⟪resolvent A lam x - x₀, u - u₀⟫_ℝ := hA.isSetMonotone hu_mem hu₀
  simp only [hres, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at hmono
  simp only [inner_sub_left, inner_sub_right]
  have hcs : ⟪u, u₀⟫_ℝ ≤ ‖u‖ * ‖u₀‖ := real_inner_le_norm u u₀
  nlinarith [sq_nonneg (‖u‖ - ‖u₀‖ / 2)]

/-- On a real Hilbert space, if $A$ and $B$ are maximally monotone, $f \in H$, and $\lambda > 0$,
there exist $x, v \in H$ with $v \in B(x)$ and $x + A_\lambda(x) + v = f$. -/
theorem IsMaximalMonotone.exists_yosidaApprox_add_mem_eq [CompleteSpace H] {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) (f : H) {lam : ℝ} (hlam : 0 < lam) :
    ∃ x v : H, v ∈ B x ∧ x + yosidaApprox A lam x + v = f := by
  let mu : ℝ := lam / (lam + 1)
  have hlam1_pos : 0 < lam + 1 := by linarith
  have hmu_pos : 0 < mu := div_pos hlam hlam1_pos
  have hone_sub : 1 - mu = 1 / (lam + 1) := by
    dsimp [mu]; field_simp; ring
  have hone_sub_pos : 0 < 1 - mu := by rw [hone_sub]; positivity
  have hmu_lt_one : mu < 1 := by linarith
  have hrel : (1 - mu) * lam = mu := by
    rw [hone_sub]; dsimp [mu]; ring
  let A_lam := yosidaApprox A lam
  let S : H → H := fun x ↦ (1 - mu) • x - mu • A_lam x + mu • f
  let G : H → H := fun x ↦ resolvent B mu (S x)
  have hcoco := hA.isCocoercive_yosidaApprox hlam
  have hJ_lip := (hB.isFirmlyNonexpansive_resolvent hmu_pos).lipschitzWith_one
  have hS_lip : ∀ x y : H, ‖S x - S y‖ ≤ (1 - mu) * ‖x - y‖ := fun x y ↦ by
    have hdiff : S x - S y = (1 - mu) • (x - y) - mu • (A_lam x - A_lam y) := by
      dsimp [S]; rw [smul_sub, smul_sub]; abel
    have hco : lam * ‖A_lam x - A_lam y‖ ^ 2 ≤ ⟪x - y, A_lam x - A_lam y⟫_ℝ := by
      rw [real_inner_comm]
      exact isCocoercive_iff.mp hcoco x y
    have hsq : ‖S x - S y‖ ^ 2 ≤ ((1 - mu) * ‖x - y‖) ^ 2 := by
      rw [hdiff, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hone_sub_pos.le,
        Real.norm_of_nonneg hmu_pos.le, real_inner_smul_left, real_inner_smul_right]
      have hmul_co : 2 * mu * ((1 - mu) * lam * ‖A_lam x - A_lam y‖ ^ 2) ≤
          2 * (1 - mu) * mu * ⟪x - y, A_lam x - A_lam y⟫_ℝ := by
        have hnonneg : 0 ≤ 2 * (1 - mu) * mu := by positivity
        nlinarith
      rw [hrel] at hmul_co
      nlinarith [sq_nonneg (mu * ‖A_lam x - A_lam y‖)]
    have hrhs_nonneg : 0 ≤ (1 - mu) * ‖x - y‖ := by positivity
    nlinarith [norm_nonneg (S x - S y)]
  let K : ℝ≥0 := ⟨1 - mu, hone_sub_pos.le⟩
  have hG_lip : LipschitzWith K G := LipschitzWith.of_dist_le_mul fun x y ↦ by
    have h1 : dist (G x) (G y) ≤ dist (S x) (S y) := by
      simpa using hJ_lip.dist_le_mul (S x) (S y)
    rw [dist_eq_norm, dist_eq_norm] at h1 ⊢
    exact h1.trans (hS_lip x y)
  have hK_lt : K < 1 := by exact_mod_cast (show 1 - mu < 1 by linarith)
  have hcontr : ContractingWith K G := ⟨hK_lt, hG_lip⟩
  obtain ⟨x, hx_fix, -, -⟩ := hcontr.exists_fixedPoint 0 (edist_ne_top 0 (G 0))
  have hx_res : x = resolvent B mu (S x) := hx_fix.symm
  have hmem_raw : mu⁻¹ • (S x - x) ∈ B x := (hB.eq_resolvent_iff_mem hmu_pos).mp hx_res
  have hSx_sub : S x - x = mu • (f - x - A_lam x) := by
    dsimp [S]
    calc
      (1 - mu) • x - mu • A_lam x + mu • f - x
          = ((1 - mu) • x - (1 : ℝ) • x) - mu • A_lam x + mu • f := by rw [one_smul]; abel
      _ = (-(mu • x)) - mu • A_lam x + mu • f := by
          rw [← sub_smul, show 1 - mu - 1 = -mu by ring, neg_smul]
      _ = mu • (f - x - A_lam x) := by rw [smul_sub, smul_sub]; abel
  rw [hSx_sub, inv_smul_smul₀ hmu_pos.ne'] at hmem_raw
  exact ⟨x, f - x - A_lam x, hmem_raw, by dsimp [A_lam]; abel⟩

/-- On a finite-dimensional real inner product space, if $A$ and $B$ are maximally monotone and
$\mathrm{dom}(A) \cap \mathrm{int}(\mathrm{dom}(B)) \neq \emptyset$, then the pointwise sum
$A + B$ is maximally monotone. -/
theorem IsMaximalMonotone.opAdd_of_mem_interior [FiniteDimensional ℝ H] {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (hne : (effectiveDomain A ∩ interior (effectiveDomain B)).Nonempty) :
    IsMaximalMonotone (opAdd A B) := by
  refine (isSetMonotone_opAdd hA.isSetMonotone
    hB.isSetMonotone).isMaximalMonotone_of_surjective_id_add fun f ↦ ?_
  obtain ⟨x₀, hx₀A, hx₀B_int⟩ := hne
  obtain ⟨u₀, hu₀⟩ := mem_effectiveDomain_iff.mp hx₀A
  obtain ⟨w₀, hw₀⟩ := mem_effectiveDomain_iff.mp (interior_subset hx₀B_int)
  obtain ⟨δ, hδ_pos, M, hM_nonneg, hball_sub, hball_bd⟩ :=
    hB.isSetMonotone.exists_norm_le_on_closedBall_of_mem_interior_effectiveDomain hx₀B_int
  let lam : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hlam_pos : ∀ n, 0 < lam n := fun n ↦ by dsimp [lam]; positivity
  have hlam_le_one : ∀ n, lam n ≤ 1 := fun n ↦ by
    dsimp [lam]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hex : ∀ n, ∃ p : H × H, p.2 ∈ B p.1 ∧ p.1 + yosidaApprox A (lam n) p.1 + p.2 = f :=
    fun n ↦ by
      obtain ⟨x, v, hv, heq⟩ := hA.exists_yosidaApprox_add_mem_eq hB f (hlam_pos n)
      exact ⟨(x, v), hv, heq⟩
  choose p hp_mem hp_eq using hex
  let xs : ℕ → H := fun n ↦ (p n).1
  let vs : ℕ → H := fun n ↦ (p n).2
  let us : ℕ → H := fun n ↦ yosidaApprox A (lam n) (xs n)
  let Cx : ℝ := ‖f - x₀ - w₀‖ + ‖u₀‖
  have hCx_nonneg : 0 ≤ Cx := by positivity
  have hxs_bd : ∀ n, ‖xs n - x₀‖ ≤ Cx := fun n ↦ by
    let u0_n := yosidaApprox A (lam n) x₀
    have hu0_n_le : ‖u0_n‖ ≤ ‖u₀‖ := hA.norm_yosidaApprox_le_of_mem (hlam_pos n) hu₀
    have hmono_A : 0 ≤ ⟪xs n - x₀, us n - u0_n⟫_ℝ := by
      rw [real_inner_comm]
      exact (hA.isCocoercive_yosidaApprox (hlam_pos n)).isMonotoneOperator
        (hlam_pos n).le (xs n) x₀
    have hmono_B : 0 ≤ ⟪xs n - x₀, vs n - w₀⟫_ℝ := hB.isSetMonotone (hp_mem n) hw₀
    have hdecomp : xs n - x₀ =
        (f - x₀ - w₀ - u0_n) - (us n - u0_n) - (vs n - w₀) := by
      have h1 : xs n + us n + vs n = f := hp_eq n
      calc
        xs n - x₀ = (xs n + us n + vs n) - x₀ - w₀ - u0_n - (us n - u0_n) - (vs n - w₀) := by abel
        _ = (f - x₀ - w₀ - u0_n) - (us n - u0_n) - (vs n - w₀) := by rw [h1]
    have hsq : ‖xs n - x₀‖ ^ 2 ≤ ⟪xs n - x₀, f - x₀ - w₀ - u0_n⟫_ℝ := by
      have hself : ‖xs n - x₀‖ ^ 2 =
          ⟪xs n - x₀, (f - x₀ - w₀ - u0_n) - (us n - u0_n) - (vs n - w₀)⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq, ← hdecomp]
      rw [hself]
      simp only [inner_sub_right] at hmono_A hmono_B ⊢
      linarith
    have hcs : ⟪xs n - x₀, f - x₀ - w₀ - u0_n⟫_ℝ ≤ ‖xs n - x₀‖ * Cx := by
      refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      have htri := norm_sub_le (f - x₀ - w₀) u0_n
      dsimp [Cx]
      linarith
    nlinarith [norm_nonneg (xs n - x₀)]
  let Cv : ℝ := (δ * M + Cx * M + Cx * ‖f - x₀ - u₀‖ + ‖u₀‖ ^ 2 / 4) / δ
  have hCv_nonneg : 0 ≤ Cv := by positivity
  have hvs_bd : ∀ n, ‖vs n‖ ≤ Cv := fun n ↦ by
    by_cases hvn : vs n = 0
    · rw [hvn, norm_zero]; exact hCv_nonneg
    · have hvn_pos : 0 < ‖vs n‖ := norm_pos_iff.mpr hvn
      let z : H := x₀ + (δ / ‖vs n‖) • vs n
      have hz_sub : z - x₀ = (δ / ‖vs n‖) • vs n := add_sub_cancel_left x₀ _
      have hz_norm : ‖z - x₀‖ = δ := by
        rw [hz_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
        exact div_mul_cancel₀ δ hvn_pos.ne'
      have hz_ball : z ∈ Metric.closedBall x₀ δ := by
        rw [Metric.mem_closedBall, dist_eq_norm, hz_norm]
      obtain ⟨wz, hwz_mem⟩ := mem_effectiveDomain_iff.mp (hball_sub hz_ball)
      have hwz_bd : ‖wz‖ ≤ M := hball_bd z hz_ball wz hwz_mem
      have hmono_z : 0 ≤ ⟪z - xs n, wz - vs n⟫_ℝ := hB.isSetMonotone hwz_mem (hp_mem n)
      have hexp_z : ⟪z - xs n, wz - vs n⟫_ℝ =
          ⟪z - x₀, wz⟫_ℝ - ⟪z - x₀, vs n⟫_ℝ - ⟪xs n - x₀, wz⟫_ℝ + ⟪xs n - x₀, vs n⟫_ℝ := by
        rw [show z - xs n = (z - x₀) - (xs n - x₀) by abel, inner_sub_left,
          inner_sub_right, inner_sub_right]
        ring
      have hterm_main : ⟪z - x₀, vs n⟫_ℝ = δ * ‖vs n‖ := by
        rw [hz_sub, real_inner_smul_left, real_inner_self_eq_norm_sq]
        field_simp [hvn_pos.ne']
      have hterm1 : ⟪z - x₀, wz⟫_ℝ ≤ δ * M := by
        refine (real_inner_le_norm _ _).trans ?_
        rw [hz_norm]
        exact mul_le_mul_of_nonneg_left hwz_bd hδ_pos.le
      have hterm2 : -⟪xs n - x₀, wz⟫_ℝ ≤ Cx * M := by
        rw [← inner_neg_left]
        refine (real_inner_le_norm _ _).trans ?_
        rw [norm_neg]
        exact mul_le_mul (hxs_bd n) hwz_bd (norm_nonneg _) hCx_nonneg
      have hv_decomp : vs n = (f - x₀ - u₀) - (xs n - x₀) - (us n - u₀) := by
        have h1 : xs n + us n + vs n = f := hp_eq n
        calc
          vs n = (xs n + us n + vs n) - x₀ - u₀ - (xs n - x₀) - (us n - u₀) := by abel
          _ = (f - x₀ - u₀) - (xs n - x₀) - (us n - u₀) := by rw [h1]
      have hterm3 : ⟪xs n - x₀, vs n⟫_ℝ ≤ Cx * ‖f - x₀ - u₀‖ + ‖u₀‖ ^ 2 / 4 := by
        conv_lhs => rw [hv_decomp]
        rw [inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq]
        have hcs_f : ⟪xs n - x₀, f - x₀ - u₀⟫_ℝ ≤ Cx * ‖f - x₀ - u₀‖ :=
          (real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hxs_bd n) (norm_nonneg _))
        have hyos_ge := hA.inner_yosidaApprox_sub_ge (hlam_pos n) hu₀ (xs n)
        have hlam_quarter : lam n * ‖u₀‖ ^ 2 / 4 ≤ ‖u₀‖ ^ 2 / 4 := by
          have hsq0 : 0 ≤ ‖u₀‖ ^ 2 / 4 := by positivity
          nlinarith [hlam_le_one n]
        nlinarith [sq_nonneg ‖xs n - x₀‖]
      have hmul_le : δ * ‖vs n‖ ≤ δ * M + Cx * M + Cx * ‖f - x₀ - u₀‖ + ‖u₀‖ ^ 2 / 4 := by
        linarith
      exact (le_div_iff₀ hδ_pos).mpr (by linarith)
  have hxs_mem : ∀ n, xs n ∈ Metric.closedBall x₀ Cx := fun n ↦ by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hxs_bd n
  obtain ⟨xStar, -, φ₁, hφ₁_mono, hx_conv⟩ :=
    (isCompact_closedBall x₀ Cx).tendsto_subseq hxs_mem
  have hvs_mem : ∀ k, vs (φ₁ k) ∈ Metric.closedBall (0 : H) Cv := fun k ↦ by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hvs_bd (φ₁ k)
  obtain ⟨vStar, -, φ₂, hφ₂_mono, hv_conv⟩ :=
    (isCompact_closedBall (0 : H) Cv).tendsto_subseq hvs_mem
  let ψ : ℕ → ℕ := φ₁ ∘ φ₂
  have hxψ : Tendsto (xs ∘ ψ) atTop (𝓝 xStar) := hx_conv.comp hφ₂_mono.tendsto_atTop
  have hvψ : Tendsto (vs ∘ ψ) atTop (𝓝 vStar) := hv_conv
  let uStar : H := f - xStar - vStar
  have hu_eq : ∀ m, (us ∘ ψ) m = f - (xs ∘ ψ) m - (vs ∘ ψ) m := fun m ↦ by
    dsimp [Function.comp]
    have h1 : xs (ψ m) + us (ψ m) + vs (ψ m) = f := hp_eq (ψ m)
    calc
      us (ψ m) = (xs (ψ m) + us (ψ m) + vs (ψ m)) - xs (ψ m) - vs (ψ m) := by abel
      _ = f - xs (ψ m) - vs (ψ m) := by rw [h1]
  have huψ : Tendsto (us ∘ ψ) atTop (𝓝 uStar) := by
    have hlim := ((tendsto_const_nhds (x := f)).sub hxψ).sub hvψ
    exact hlim.congr fun m ↦ (hu_eq m).symm
  have hvStar_mem : vStar ∈ B xStar :=
    hB.mem_of_tendsto hxψ hvψ fun m ↦ hp_mem (ψ m)
  let ys : ℕ → H := fun m ↦ resolvent A (lam (ψ m)) (xs (ψ m))
  have hys_eq : ∀ m, ys m = (xs ∘ ψ) m - (lam (ψ m)) • (us ∘ ψ) m := fun m ↦ by
    dsimp [ys, us, Function.comp]
    rw [smul_inv_smul₀ (hlam_pos (ψ m)).ne']
    abel
  have hψ_mono : StrictMono ψ := hφ₁_mono.comp hφ₂_mono
  have hlamψ : Tendsto (fun m ↦ lam (ψ m)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_mono.tendsto_atTop
  have hys_conv : Tendsto ys atTop (𝓝 xStar) := by
    have hsmul : Tendsto (fun m ↦ (lam (ψ m)) • (us ∘ ψ) m) atTop (𝓝 ((0 : ℝ) • uStar)) :=
      hlamψ.smul huψ
    rw [zero_smul] at hsmul
    have hsub := hxψ.sub hsmul
    rw [sub_zero] at hsub
    exact hsub.congr fun m ↦ (hys_eq m).symm
  have huStar_mem : uStar ∈ A xStar :=
    hA.mem_of_tendsto hys_conv huψ fun m ↦ yosidaApprox_mem_resolvent hA (hlam_pos (ψ m)) (xs (ψ m))
  refine ⟨xStar, uStar, huStar_mem, vStar, hvStar_mem, ?_⟩
  dsimp [uStar]; abel

/-- Symmetric interior-overlap sum rule: on a finite-dimensional real inner product space, if $A$
and $B$ are maximally monotone and $\mathrm{int}(\mathrm{dom}(A)) \cap \mathrm{dom}(B) \neq
\emptyset$, then $A + B$ is maximally monotone. -/
theorem IsMaximalMonotone.opAdd_of_interior_inter [FiniteDimensional ℝ H] {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (hne : (interior (effectiveDomain A) ∩ effectiveDomain B).Nonempty) :
    IsMaximalMonotone (opAdd A B) := by
  rw [opAdd_comm]
  exact hB.opAdd_of_mem_interior hA (Set.inter_comm _ _ ▸ hne)

end InteriorSum

/-! ### Set-Valued Coercivity and Finite-Dimensional Surjectivity -/

section Coercivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A set-valued operator $A : H \to \mathcal{P}(H)$ on a real inner product space is *coercive*
if $\langle x, u \rangle / \|x\| \to +\infty$ as $\|x\| \to +\infty$ with $u \in A(x)$,
formulated without division as: for every $M \in \mathbb{R}$, there exists $R \in \mathbb{R}$ such
that $M \|x\| \le \langle x, u \rangle$ whenever $u \in A(x)$ and $R \le \|x\|$. -/
def IsSetCoercive (A : H → Set H) : Prop :=
  ∀ M : ℝ, ∃ R : ℝ, ∀ ⦃x u : H⦄, u ∈ A x → R ≤ ‖x‖ → M * ‖x‖ ≤ ⟪x, u⟫_ℝ

/-- Definitional unfolding of `MonotoneOperator.IsSetCoercive`. -/
theorem isSetCoercive_def (A : H → Set H) :
    IsSetCoercive A =
      ∀ M : ℝ, ∃ R : ℝ, ∀ ⦃x u : H⦄, u ∈ A x → R ≤ ‖x‖ → M * ‖x‖ ≤ ⟪x, u⟫_ℝ := by
  unfold IsSetCoercive; rfl

/-- Unfolding characterization of `MonotoneOperator.IsSetCoercive`. -/
@[simp, grind =]
theorem isSetCoercive_iff {A : H → Set H} :
    IsSetCoercive A ↔
      ∀ M : ℝ, ∃ R : ℝ, ∀ ⦃x u : H⦄, u ∈ A x → R ≤ ‖x‖ → M * ‖x‖ ≤ ⟪x, u⟫_ℝ := Iff.rfl

/-- Division characterization of `MonotoneOperator.IsSetCoercive` guarded by positive radii
$R > 0$ so that $\|x\| > 0$. -/
theorem isSetCoercive_iff_div {A : H → Set H} :
    IsSetCoercive A ↔
      ∀ M : ℝ, ∃ R > 0, ∀ ⦃x u : H⦄, u ∈ A x → R ≤ ‖x‖ → M ≤ ⟪x, u⟫_ℝ / ‖x‖ := by
  rw [isSetCoercive_iff]
  refine ⟨fun h M ↦ ?_, fun h M ↦ ?_⟩
  · obtain ⟨R₀, hR₀⟩ := h M
    refine ⟨max R₀ 1, by positivity, fun x u hu hx ↦ ?_⟩
    have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one ((le_max_right R₀ 1).trans hx)
    exact (le_div_iff₀ hx_pos).mpr (hR₀ hu ((le_max_left R₀ 1).trans hx))
  · obtain ⟨R, hR_pos, hR⟩ := h M
    refine ⟨R, fun x u hu hx ↦ ?_⟩
    have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hR_pos hx
    exact (le_div_iff₀ hx_pos).mp (hR hu hx)

/-- Filter characterization of `MonotoneOperator.IsSetCoercive`: $A$ is coercive if and only if
$(x, u) \mapsto \langle x, u \rangle / \|x\|$ tends to $+\infty$ along the filter induced on
$\mathrm{gra}(A)$ by $\|x\| \to +\infty$. -/
theorem isSetCoercive_iff_tendsto_graph {A : H → Set H} :
    IsSetCoercive A ↔
      Tendsto (fun p : graph A ↦ ⟪p.val.1, p.val.2⟫_ℝ / ‖p.val.1‖)
        (Filter.comap (fun p : graph A ↦ ‖p.val.1‖) atTop) atTop := by
  rw [isSetCoercive_iff_div, Filter.tendsto_atTop]
  refine ⟨fun h M ↦ ?_, fun h M ↦ ?_⟩
  · obtain ⟨R, _, hR⟩ := h M
    rw [Filter.Eventually, Filter.mem_comap]
    exact ⟨Set.Ici R, Filter.mem_atTop R, fun p hp ↦ hR p.property hp⟩
  · have hM := h M
    rw [Filter.Eventually, Filter.mem_comap] at hM
    obtain ⟨S, hS, hsub⟩ := hM
    obtain ⟨R₀, hR₀⟩ := Filter.mem_atTop_sets.mp hS
    refine ⟨max R₀ 1, by positivity, fun x u hu hx ↦ ?_⟩
    exact @hsub ⟨(x, u), hu⟩ (hR₀ ‖x‖ ((le_max_left R₀ 1).trans hx))

/-- Every operator with bounded effective domain is coercive. -/
theorem IsSetCoercive.of_isBounded_effectiveDomain {A : H → Set H}
    (hbd : Bornology.IsBounded (effectiveDomain A)) : IsSetCoercive A := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbd
  refine isSetCoercive_iff.mpr fun M ↦ ⟨C + 1, fun x u hu hx ↦ ?_⟩
  have hx_le : ‖x‖ ≤ C := hC x (mem_effectiveDomain_iff.mpr ⟨u, hu⟩)
  linarith

/-- Shifting the values of a coercive operator by any vector $v \in H$ preserves coercivity. -/
theorem IsSetCoercive.shiftValOp {A : H → Set H} (hA : IsSetCoercive A) (v : H) :
    IsSetCoercive (MonotoneOperator.shiftValOp A v) := by
  rw [isSetCoercive_iff] at hA ⊢
  intro M
  obtain ⟨R, hR⟩ := hA (M + ‖v‖)
  refine ⟨R, fun x w hw hx ↦ ?_⟩
  obtain ⟨u, hu, rfl⟩ := mem_shiftValOp_iff.mp hw
  have h1 : (M + ‖v‖) * ‖x‖ ≤ ⟪x, u⟫_ℝ := hR hu hx
  have h2 : -‖x‖ * ‖v‖ ≤ ⟪x, v⟫_ℝ := by
    have habs := abs_real_inner_le_norm x v
    linarith [neg_abs_le ⟪x, v⟫_ℝ]
  rw [inner_add_right]
  linarith

/-- Scaling a coercive operator by a positive scalar $c > 0$ preserves coercivity. -/
theorem IsSetCoercive.opSmul {c : ℝ} (hc : 0 < c) {A : H → Set H} (hA : IsSetCoercive A) :
    IsSetCoercive (MonotoneOperator.opSmul c A) := by
  rw [isSetCoercive_iff] at hA ⊢
  intro M
  obtain ⟨R, hR⟩ := hA (M / c)
  refine ⟨R, fun x w hw hx ↦ ?_⟩
  obtain ⟨u, hu, rfl⟩ := mem_opSmul_iff.mp hw
  have h1 : (M / c) * ‖x‖ ≤ ⟪x, u⟫_ℝ := hR hu hx
  rw [real_inner_smul_right]
  have hmul := mul_le_mul_of_nonneg_left h1 hc.le
  rwa [show c * (M / c * ‖x‖) = M * ‖x‖ by field_simp [hc.ne']] at hmul

/-- Every $\mu$-strongly monotone operator ($\mu > 0$) with $0 \in \mathrm{dom}(A)$ is coercive. -/
theorem IsSetStronglyMonotone.isSetCoercive {μ : ℝ} {A : H → Set H}
    (hA : IsSetStronglyMonotone μ A) (hμ : 0 < μ) (h0 : (0 : H) ∈ effectiveDomain A) :
    IsSetCoercive A := by
  obtain ⟨u₀, hu₀⟩ := mem_effectiveDomain_iff.mp h0
  refine isSetCoercive_iff.mpr fun M ↦ ⟨(M + ‖u₀‖) / μ, fun x u hu hx ↦ ?_⟩
  have hst := hA hu hu₀
  rw [sub_zero, inner_sub_right, sq, ← mul_assoc] at hst
  have hcs : -(‖x‖ * ‖u₀‖) ≤ ⟪x, u₀⟫_ℝ := neg_le_of_abs_le (abs_real_inner_le_norm x u₀)
  have hmul : M + ‖u₀‖ ≤ μ * ‖x‖ := mul_comm ‖x‖ μ ▸ (div_le_iff₀ hμ).mp hx
  have hprod : (M + ‖u₀‖) * ‖x‖ ≤ μ * ‖x‖ * ‖x‖ :=
    mul_le_mul_of_nonneg_right hmul (norm_nonneg x)
  have hlin : (M + ‖u₀‖) * ‖x‖ = M * ‖x‖ + ‖x‖ * ‖u₀‖ := by ring
  linarith

/-- Adding a monotone operator $A$ satisfying $0 \in \mathrm{dom}(A)$ to a coercive operator $B$
yields a coercive sum $A + B$. -/
theorem IsSetCoercive.of_monotone_add_zero_mem_effectiveDomain {A B : H → Set H}
    (hA : IsSetMonotone A) (h0 : (0 : H) ∈ effectiveDomain A) (hB : IsSetCoercive B) :
    IsSetCoercive (opAdd A B) := by
  obtain ⟨u₀, hu₀⟩ := mem_effectiveDomain_iff.mp h0
  rw [isSetCoercive_iff] at hB ⊢
  intro M
  obtain ⟨R, hR⟩ := hB (M + ‖u₀‖)
  refine ⟨R, fun x w hw hx ↦ ?_⟩
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_opAdd_iff.mp hw
  have hmono : 0 ≤ ⟪x - 0, u - u₀⟫_ℝ := hA hu hu₀
  rw [sub_zero, inner_sub_right] at hmono
  have hcs : -(‖x‖ * ‖u₀‖) ≤ ⟪x, u₀⟫_ℝ := neg_le_of_abs_le (abs_real_inner_le_norm x u₀)
  have hBv : (M + ‖u₀‖) * ‖x‖ ≤ ⟪x, v⟫_ℝ := hR hv hx
  have hprod : (M + ‖u₀‖) * ‖x‖ = M * ‖x‖ + ‖x‖ * ‖u₀‖ := by ring
  rw [inner_add_right]
  linarith

/-- Adding a monotone operator $A$ with $0 \in A(0)$ to a coercive operator $B$ yields a coercive
sum $A + B$. -/
theorem IsSetCoercive.of_monotone_add_zero_mem {A B : H → Set H}
    (hA : IsSetMonotone A) (h0 : (0 : H) ∈ A 0) (hB : IsSetCoercive B) :
    IsSetCoercive (opAdd A B) :=
  IsSetCoercive.of_monotone_add_zero_mem_effectiveDomain hA
    (mem_effectiveDomain_iff.mpr ⟨0, h0⟩) hB

/-- Symmetric perturbation rule: adding a coercive operator $A$ to a monotone operator $B$ with
$0 \in B(0)$ yields a coercive sum $A + B$. -/
theorem IsSetCoercive.opAdd_of_zero_mem {A B : H → Set H}
    (hA : IsSetCoercive A) (hB : IsSetMonotone B) (h0 : (0 : H) ∈ B 0) :
    IsSetCoercive (opAdd A B) := by
  rw [opAdd_comm]
  exact IsSetCoercive.of_monotone_add_zero_mem hB h0 hA

/-- On a finite-dimensional real inner product space, every coercive maximally monotone operator
has a nonempty zero set ($0 \in \mathrm{ran}(A)$). -/
theorem IsMaximalMonotone.zero_mem_range_of_isSetCoercive [FiniteDimensional ℝ H]
    {A : H → Set H} (hA : IsMaximalMonotone A) (hcoerc : IsSetCoercive A) :
    (zeroSet A).Nonempty := by
  let gam : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hgam_pos : ∀ n, 0 < gam n := fun n ↦ by dsimp [gam]; positivity
  let xs : ℕ → H := fun n ↦ resolvent A (gam n) 0
  let ws : ℕ → H := fun n ↦ -(1 / ((n : ℝ) + 1)) • xs n
  have hws_mem : ∀ n, ws n ∈ A (xs n) := fun n ↦ by
    have hmem := hA.sub_resolvent_mem (hgam_pos n) 0
    have heq : (gam n)⁻¹ • (0 - xs n) = ws n := by
      dsimp [gam, ws]
      rw [zero_sub, smul_neg, one_div, neg_smul]
    rwa [heq] at hmem
  obtain ⟨R, hR⟩ := isSetCoercive_iff.mp hcoerc 1
  let B : ℝ := max R 1
  have hxs_bd : ∀ n, ‖xs n‖ ≤ B := fun n ↦ by
    by_contra hgt
    push Not at hgt
    have hxR : R ≤ ‖xs n‖ := (le_max_left R 1).trans hgt.le
    have hx_pos : 0 < ‖xs n‖ := lt_of_lt_of_le zero_lt_one ((le_max_right R 1).trans hgt.le)
    have hco : 1 * ‖xs n‖ ≤ ⟪xs n, ws n⟫_ℝ := hR (hws_mem n) hxR
    have hnonpos : ⟪xs n, ws n⟫_ℝ ≤ 0 := by
      dsimp [ws]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, neg_mul]
      exact neg_nonpos.mpr (by positivity)
    linarith
  have hxs_ball : ∀ n, xs n ∈ Metric.closedBall (0 : H) B := fun n ↦ by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hxs_bd n
  obtain ⟨xStar, -, φ, hφ_mono, hx_conv⟩ :=
    (isCompact_closedBall (0 : H) B).tendsto_subseq hxs_ball
  have hinv_zero : Tendsto (fun k ↦ -(1 / ((φ k : ℝ) + 1))) atTop (𝓝 0) := by
    rw [← neg_zero]
    exact (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop).neg
  have hw_conv : Tendsto (ws ∘ φ) atTop (𝓝 0) := by
    have hsmul := hinv_zero.smul hx_conv
    rwa [zero_smul] at hsmul
  exact ⟨xStar, hA.mem_of_tendsto hx_conv hw_conv fun k ↦ hws_mem (φ k)⟩

/-- On a finite-dimensional real inner product space, every coercive maximally monotone operator
is surjective: for every $y \in H$ there exists $x \in H$ with $y \in A(x)$. -/
theorem IsMaximalMonotone.surjective_of_isSetCoercive [FiniteDimensional ℝ H]
    {A : H → Set H} (hA : IsMaximalMonotone A) (hcoerc : IsSetCoercive A) (y : H) :
    ∃ x : H, y ∈ A x := by
  obtain ⟨x, hx⟩ :=
    (hA.shiftValOp (-y)).zero_mem_range_of_isSetCoercive (hcoerc.shiftValOp (-y))
  rw [mem_zeroSet_iff, mem_shiftValOp_iff_sub, zero_sub, neg_neg] at hx
  exact ⟨x, hx⟩

/-- The range of a coercive maximally monotone operator on a finite-dimensional real inner product
space is all of $H$. -/
theorem IsMaximalMonotone.operatorRange_eq_univ_of_isSetCoercive [FiniteDimensional ℝ H]
    {A : H → Set H} (hA : IsMaximalMonotone A) (hcoerc : IsSetCoercive A) :
    operatorRange A = Set.univ :=
  Set.eq_univ_of_forall fun y ↦ mem_operatorRange_iff.mpr (hA.surjective_of_isSetCoercive hcoerc y)

/-- On a finite-dimensional real inner product space, every maximally monotone operator with
bounded effective domain has a nonempty zero set. -/
theorem IsMaximalMonotone.zero_mem_range_of_isBounded_effectiveDomain [FiniteDimensional ℝ H]
    {A : H → Set H} (hA : IsMaximalMonotone A) (hbd : Bornology.IsBounded (effectiveDomain A)) :
    (zeroSet A).Nonempty :=
  hA.zero_mem_range_of_isSetCoercive (IsSetCoercive.of_isBounded_effectiveDomain hbd)

/-- On a finite-dimensional real inner product space, every maximally monotone operator with
bounded effective domain is surjective: for every $y \in H$ there exists $x \in H$ with
$y \in A(x)$. -/
theorem IsMaximalMonotone.surjective_of_isBounded_effectiveDomain [FiniteDimensional ℝ H]
    {A : H → Set H} (hA : IsMaximalMonotone A) (hbd : Bornology.IsBounded (effectiveDomain A))
    (y : H) : ∃ x : H, y ∈ A x :=
  hA.surjective_of_isSetCoercive (IsSetCoercive.of_isBounded_effectiveDomain hbd) y

/-- The range of a maximally monotone operator with bounded effective domain on a
finite-dimensional real inner product space is all of $H$. -/
theorem IsMaximalMonotone.operatorRange_eq_univ_of_isBounded_effectiveDomain
    [FiniteDimensional ℝ H] {A : H → Set H} (hA : IsMaximalMonotone A)
    (hbd : Bornology.IsBounded (effectiveDomain A)) :
    operatorRange A = Set.univ :=
  hA.operatorRange_eq_univ_of_isSetCoercive (IsSetCoercive.of_isBounded_effectiveDomain hbd)

end Coercivity

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: there exist maximally monotone
operators $A$ and $B$ on $\mathbb{R}^2$ such that $B$ is genuinely multivalued,
$\mathrm{dom}(A) \cap \mathrm{int}(\mathrm{dom}(B)) \neq \emptyset$, $A + B$ has unbounded
effective domain yet is maximally monotone, coercive, surjective, and has nonempty zero set. -/
theorem exists_euclid2_opAdd_coercive_surjective :
    ∃ A B : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)),
      IsMaximalMonotone A ∧ IsMaximalMonotone B ∧
      ¬ IsAtMostSingleValued B ∧
      (effectiveDomain A ∩ interior (effectiveDomain B)).Nonempty ∧
      ¬ Bornology.IsBounded (effectiveDomain (opAdd A B)) ∧
      IsMaximalMonotone (opAdd A B) ∧
      IsSetCoercive (opAdd A B) ∧
      operatorRange (opAdd A B) = Set.univ ∧
      (zeroSet (opAdd A B)).Nonempty := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let C : Set E2 := {x : E2 | 0 ≤ x.ofLp 0}
  have hC_ne : C.Nonempty := ⟨0, by simp [C]⟩
  have hC_closed : IsClosed C :=
    isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
  have hC_conv : Convex ℝ C := fun x hx y hy a b ha hb _ ↦ by
    have hx0 : 0 ≤ x.ofLp 0 := hx
    have hy0 : 0 ≤ y.ofLp 0 := hy
    change 0 ≤ a * x.ofLp 0 + b * y.ofLp 0
    positivity
  let A : E2 → Set E2 := ofFun id
  let B : E2 → Set E2 := VariationalAnalysis.convexNormalCone C
  have hA : IsMaximalMonotone A := isMaximalMonotone_ofFun_id
  have hB : IsMaximalMonotone B := isMaximalMonotone_convexNormalCone hC_ne hC_closed hC_conv
  have hdomB : effectiveDomain B = C := by
    ext x
    simp only [mem_effectiveDomain_iff, Set.Nonempty, B, VariationalAnalysis.convexNormalCone_def,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨0, hx, fun y _ ↦ by simp⟩⟩
  let e₀ : E2 := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_0 : e₀.ofLp 0 = 1 := by simp [e₀]
  have hnot_sv : ¬ IsAtMostSingleValued B := by
    rw [isAtMostSingleValued_iff]
    intro hsv
    have h0_mem : (0 : E2) ∈ B 0 := by
      dsimp [B]
      rw [VariationalAnalysis.convexNormalCone_def]
      exact ⟨by simp [C], fun y _ ↦ by simp⟩
    have hneg_mem : -e₀ ∈ B 0 := by
      dsimp [B]
      rw [VariationalAnalysis.convexNormalCone_def]
      refine ⟨by simp [C], fun y hy ↦ ?_⟩
      have hy0 : 0 ≤ y.ofLp 0 := hy
      rw [sub_zero, inner_neg_left, EuclideanSpace.inner_single_left]
      simp [hy0]
    have heq : -e₀ = 0 := hsv 0 hneg_mem h0_mem
    have h1 := congrArg (fun v : E2 ↦ v.ofLp 0) heq
    change -(e₀.ofLp 0) = 0 at h1
    linarith
  have he₀_int : e₀ ∈ interior (effectiveDomain B) := by
    rw [hdomB, mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨1 / 2, by positivity, fun x hx ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hcoord : |(x - e₀).ofLp 0| ≤ ‖x - e₀‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - e₀) 0
    change |x.ofLp 0 - e₀.ofLp 0| ≤ ‖x - e₀‖ at hcoord
    rw [he₀_0] at hcoord
    change 0 ≤ x.ofLp 0
    linarith [abs_le.mp (hcoord.trans hx.le)]
  have hne : (effectiveDomain A ∩ interior (effectiveDomain B)).Nonempty :=
    ⟨e₀, by simp [A, effectiveDomain_ofFun], he₀_int⟩
  have hdomAB : effectiveDomain (opAdd A B) = C := by
    rw [effectiveDomain_opAdd, effectiveDomain_ofFun, Set.univ_inter, hdomB]
  have hnot_bd : ¬ Bornology.IsBounded (effectiveDomain (opAdd A B)) := by
    rw [hdomAB, isBounded_iff_forall_norm_le]
    rintro ⟨M, hM⟩
    let t : ℝ := max M 0 + 1
    have ht_pos : 0 < t := by positivity
    have ht_mem : t • e₀ ∈ C := by
      change 0 ≤ t * e₀.ofLp 0
      rw [he₀_0]
      positivity
    have hle := hM (t • e₀) ht_mem
    have hnorm_e₀ : ‖e₀‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [e₀]
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hnorm_e₀, mul_one] at hle
    linarith [le_max_left M 0]
  have hAB : IsMaximalMonotone (opAdd A B) := hA.opAdd_of_mem_interior hB hne
  have hA_coerc : IsSetCoercive A :=
    (isSetStronglyMonotone_ofFun_id (H := E2)).isSetCoercive zero_lt_one
      ⟨0, by simp⟩
  have h0B : (0 : E2) ∈ B 0 := by
    dsimp [B]
    rw [VariationalAnalysis.convexNormalCone_def]
    exact ⟨by simp [C], fun y _ ↦ by simp⟩
  have hAB_coerc : IsSetCoercive (opAdd A B) :=
    hA_coerc.opAdd_of_zero_mem hB.isSetMonotone h0B
  exact ⟨A, B, hA, hB, hnot_sv, hne, hnot_bd, hAB, hAB_coerc,
    hAB.operatorRange_eq_univ_of_isSetCoercive hAB_coerc,
    hAB.zero_mem_range_of_isSetCoercive hAB_coerc⟩

/-- Bounded-domain surjectivity witness on `EuclideanSpace ℝ (Fin 2)`: the normal cone of the
closed unit ball has bounded effective domain and is maximally monotone and surjective onto
$\mathbb{R}^2$. -/
theorem surjective_convexNormalCone_closedBall_euclid2 :
    let B : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
      VariationalAnalysis.convexNormalCone
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    IsMaximalMonotone B ∧
      Bornology.IsBounded (effectiveDomain B) ∧
      operatorRange B = Set.univ := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let C : Set E2 := Metric.closedBall (0 : E2) 1
  let B : E2 → Set E2 := VariationalAnalysis.convexNormalCone C
  have hB : IsMaximalMonotone B :=
    isMaximalMonotone_convexNormalCone ⟨0, Metric.mem_closedBall_self zero_le_one⟩
      Metric.isClosed_closedBall (convex_closedBall (0 : E2) 1)
  have hdom_sub : effectiveDomain B ⊆ C := fun x hx ↦ by
    obtain ⟨v, hv⟩ := mem_effectiveDomain_iff.mp hx
    dsimp [B] at hv
    rw [VariationalAnalysis.convexNormalCone_def] at hv
    exact hv.1
  have hbd : Bornology.IsBounded (effectiveDomain B) :=
    Metric.isBounded_closedBall.subset hdom_sub
  exact ⟨hB, hbd, hB.operatorRange_eq_univ_of_isBounded_effectiveDomain hbd⟩

/-- Sharpness witness for coercivity and bounded effective domain: the scalar exponential
operator `ofFun Real.exp : ℝ → Set ℝ` is maximally monotone on the finite-dimensional Hilbert
space $\mathbb{R}$, has unbounded effective domain, fails `IsSetCoercive`, has empty zero set,
and is not surjective ($0 \notin \mathrm{ran}(\mathrm{ofFun}(\exp))$). -/
theorem isMaximalMonotone_ofFun_exp_not_coercive :
    IsMaximalMonotone (ofFun Real.exp) ∧
      ¬ Bornology.IsBounded (effectiveDomain (ofFun Real.exp)) ∧
      ¬ IsSetCoercive (ofFun Real.exp) ∧
      zeroSet (ofFun Real.exp) = ∅ ∧
      (0 : ℝ) ∉ operatorRange (ofFun Real.exp) := by
  have hmono_exp : IsMonotoneOperator Real.exp := by
    rw [isMonotoneOperator_iff]
    intro x y
    change 0 ≤ (x - y) * (Real.exp x - Real.exp y)
    rcases le_total x y with hxy | hyx
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxy)
        (sub_nonpos.mpr (Real.exp_le_exp.mpr hxy))
    · exact mul_nonneg (sub_nonneg.mpr hyx) (sub_nonneg.mpr (Real.exp_le_exp.mpr hyx))
  have hmax : IsMaximalMonotone (ofFun Real.exp) :=
    isMaximalMonotone_ofFun_of_continuous hmono_exp Real.continuous_exp
  have hnot_bd : ¬ Bornology.IsBounded (effectiveDomain (ofFun Real.exp)) := by
    rw [effectiveDomain_ofFun, isBounded_iff_forall_norm_le]
    rintro ⟨M, hM⟩
    have hle := hM (|M| + 1) (Set.mem_univ _)
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)] at hle
    linarith [le_abs_self M]
  have hnot_coerc : ¬ IsSetCoercive (ofFun Real.exp) := by
    rw [isSetCoercive_iff]
    rintro h
    obtain ⟨R, hR⟩ := h 0
    let x : ℝ := -(max R 1)
    have hx_neg : x < 0 := neg_lt_zero.mpr (lt_of_lt_of_le zero_lt_one (le_max_right R 1))
    have hx_norm : R ≤ ‖x‖ := by
      dsimp [x]
      rw [abs_neg, abs_of_pos (lt_of_lt_of_le zero_lt_one (le_max_right R 1))]
      exact le_max_left R 1
    have hineq := hR (x := x) (u := Real.exp x) rfl hx_norm
    have hinner : ⟪x, Real.exp x⟫_ℝ = x * Real.exp x := by simp [mul_comm]
    rw [zero_mul, hinner] at hineq
    have hprod_neg : x * Real.exp x < 0 := mul_neg_of_neg_of_pos hx_neg (Real.exp_pos x)
    linarith
  have hzero : zeroSet (ofFun Real.exp) = ∅ := by
    ext x
    simp
  have hnot_mem : (0 : ℝ) ∉ operatorRange (ofFun Real.exp) := by
    rw [mem_operatorRange_iff]
    rintro ⟨x, hx⟩
    rw [mem_ofFun_iff] at hx
    exact (Real.exp_pos x).ne' hx.symm
  exact ⟨hmax, hnot_bd, hnot_coerc, hzero, hnot_mem⟩

end Witnesses

end MonotoneOperator
