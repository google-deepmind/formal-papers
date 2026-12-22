module

public import PaperLib.Order.Dimension.Containment.Defs
public import PaperLib.Order.Dimension.Basic

import PaperLib.Order.Dimension.Product
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Closed-Ball Inclusions, Chain-Product Dimensions, and Low-Dimensional Sphere Orders

This module develops closed Euclidean ball inclusions, sphere orders, ellipsoid orders, and exact
Dushnik–Miller order dimensions of chain products on top of
`PaperLib.Order.Dimension.Containment.Defs` and `PaperLib.Order.Dimension.Product`, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Closed-ball inclusion & ambient dimension**: exact metric characterization
   `dist c₁ c₂ + r₁ ≤ r₂` of `closedBall c₁ r₁ ⊆ closedBall c₂ r₂` in `EuclideanSpace ℝ (Fin k)`
   for `1 ≤ k` (`PaperLib.EuclideanSpace.closedBall_subset_closedBall_iff`), positive-radius
   normalization for sphere orders (`PaperLib.Order.isSphereOrderIn_iff_exists_pos_radius`),
   ambient dimension monotonicity (`PaperLib.Order.IsSphereOrderIn.mono`), and the unconditional
   theorem that every sphere order is an ellipsoid order
   (`PaperLib.Order.IsSphereOrderIn.isEllipsoidOrderIn`,
   `PaperLib.Order.IsSphereOrder.isEllipsoidOrder`).
2. **Exact Dushnik–Miller order dimension of chain products**: leveraging Kirby Baker's additivity
   theorem (`Order.posetDim_prod_of_boundedOrder`, `Order.posetDim_pi_of_boundedOrder`) from
   `PaperLib.Order.Dimension.Product`, exact evaluations `Order.posetDim (Fin n × Fin n × Fin n)
   = 3`, `Order.orderDim (Fin n × Fin n × Fin n) = 3`, `Order.posetDim (Fin t → Fin n) = t`, and
   `Order.orderDim (Fin t → Fin n) = t` for every `2 ≤ n`
   (`PaperLib.Order.posetDim_fin_prod_three`, `PaperLib.Order.orderDim_fin_prod_three`,
   `PaperLib.Order.posetDim_pi_fin`, `PaperLib.Order.orderDim_pi_fin`).
3. **Low-dimensional & small-parameter sphere orders**: every finite poset of order dimension `≤ 2`
   is a sphere order in `ℝ¹` (`PaperLib.Order.isSphereOrderIn_one_of_hasChainProductEmbedding_two`,
   `PaperLib.Order.isSphereOrderIn_one_of_posetDim_le_two`,
   `PaperLib.Order.isSphereOrder_of_posetDim_le_two`,
   `PaperLib.Order.isSphereOrderIn_one_prod_of_linearOrder`,
   `PaperLib.Order.isSphereOrder_fin_prod_two`), and the 8-element Boolean cube
   `Fin 2 × Fin 2 × Fin 2` admits an explicit sphere representation in `ℝ³`
   (`PaperLib.Order.isSphereOrderIn_three_fin_two_prod`,
   `PaperLib.Order.isSphereOrder_fin_prod_three_of_le_two`).

## Main definitions

- `PaperLib.Order.finProdThreeCastLEOrderEmbedding`: coordinatewise embedding of `Fin m ^ 3` into
  `Fin n ^ 3` for `m ≤ n`.
- `PaperLib.Order.piFinThreeOrderIsoProd`: order isomorphism `(Fin 3 → α) ≃o α × α × α`.

## Main results

- `PaperLib.EuclideanSpace.closedBall_subset_closedBall_iff`,
  `PaperLib.EuclideanSpace.closedBall_add_subset_closedBall_add_iff`,
  `PaperLib.Order.isSphereOrderIn_iff_exists_pos_radius`, `PaperLib.Order.IsSphereOrderIn.mono`,
  `PaperLib.Order.IsSphereOrderIn.isEllipsoidOrderIn`,
  `PaperLib.Order.IsSphereOrder.isEllipsoidOrder`: closed-ball containment criterion, radius
  perturbation invariance, ambient monotonicity, and sphere-to-ellipsoid inclusion.
- `PaperLib.Order.piFinThreeOrderIsoProd_apply`, `PaperLib.Order.posetDim_fin_of_two_le`,
  `PaperLib.Order.posetDim_fin_prod_three`, `PaperLib.Order.orderDim_fin_prod_three`,
  `PaperLib.Order.posetDim_pi_fin`, `PaperLib.Order.orderDim_pi_fin`: exact order dimensions of
  finite chain products.
- `PaperLib.Order.isSphereOrderIn_one_of_hasChainProductEmbedding_two`,
  `PaperLib.Order.isSphereOrderIn_one_of_posetDim_le_two`,
  `PaperLib.Order.isSphereOrder_of_posetDim_le_two`,
  `PaperLib.Order.isSphereOrderIn_one_prod_of_linearOrder`,
  `PaperLib.Order.isSphereOrder_fin_prod_two`,
  `PaperLib.Order.isSphereOrderIn_three_fin_two_prod`,
  `PaperLib.Order.isSphereOrder_fin_prod_three_of_le_two`: low-dimensional sphere orders and the
  `2 × 2 × 2` sphere representation in `ℝ³`.

## References

* G. Brightwell and P. M. Winkler, *Sphere orders*, Order **6** (1989), 235–240,
  doi:10.1007/bf00563524.
* W. T. Trotter, *Combinatorics and Partially Ordered Sets: Dimension Theory*, Johns Hopkins
  University Press, Baltimore, MD, 1992, ISBN 0-8018-4425-8.
* P. C. Fishburn and W. T. Trotter, *Geometric containment orders: a survey*, Order **15** (1998),
  167–182, doi:10.1023/a:1006110326269.
* S. Felsner, P. C. Fishburn, and W. T. Trotter, *Finite three dimensional partial orders which are
  not sphere orders*, Discrete Mathematics **201** (1999), no. 1–3, 101–132,
  doi:10.1016/s0012-365x(98)00314-8.
* Kira Adaricheva, Arav Agarwal, Na'ama Nevo, *Representation of convex geometries of convex
  dimension 3 by spheres*, arXiv:2308.07384 (2023) (source licensed under CC BY 4.0).
-/

public section

open Function Metric Set

namespace PaperLib.EuclideanSpace

section ClosedBallSubset

/-- In `EuclideanSpace ℝ (Fin k)` with `1 ≤ k`, a closed ball `closedBall c₁ r₁` (`0 ≤ r₁`) is
contained in `closedBall c₂ r₂` (`r₂ : ℝ`) if and only if `dist c₁ c₂ + r₁ ≤ r₂`. -/
theorem closedBall_subset_closedBall_iff {k : ℕ} (hk : 1 ≤ k)
    {c₁ c₂ : _root_.EuclideanSpace ℝ (Fin k)}
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) :
    closedBall c₁ r₁ ⊆ closedBall c₂ r₂ ↔ dist c₁ c₂ + r₁ ≤ r₂ := by
  constructor
  · intro hsub
    by_cases hcc : c₁ = c₂
    · subst hcc
      let i₀ : Fin k := ⟨0, hk⟩
      let e₀ : _root_.EuclideanSpace ℝ (Fin k) := _root_.EuclideanSpace.single i₀ 1
      have he₀ : ‖e₀‖ = 1 := by simp [e₀]
      have hmem : c₁ + r₁ • e₀ ∈ closedBall c₁ r₁ := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hr₁, he₀, mul_one]
      have hmem₂ := hsub hmem
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr₁, he₀, mul_one] at hmem₂
      simpa using hmem₂
    · set d := ‖c₁ - c₂‖
      have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hcc)
      let p : _root_.EuclideanSpace ℝ (Fin k) := c₁ + (r₁ / d) • (c₁ - c₂)
      have hp₁ : p ∈ closedBall c₁ r₁ := by
        rw [mem_closedBall, dist_eq_norm, show p - c₁ = (r₁ / d) • (c₁ - c₂) by simp [p],
          norm_smul, Real.norm_of_nonneg (div_nonneg hr₁ hd.le), div_mul_cancel₀ _ hd.ne']
      have hp₂ := hsub hp₁
      rw [mem_closedBall, dist_eq_norm] at hp₂
      have hpdiff : p - c₂ = (1 + r₁ / d) • (c₁ - c₂) := by
        dsimp [p]
        rw [add_smul, one_smul, add_sub_right_comm]
      have hpos : 0 ≤ 1 + r₁ / d := add_nonneg zero_le_one (div_nonneg hr₁ hd.le)
      rw [hpdiff, norm_smul, Real.norm_of_nonneg hpos] at hp₂
      have hcalc : (1 + r₁ / d) * d = dist c₁ c₂ + r₁ := by
        rw [add_mul, one_mul, div_mul_cancel₀ _ hd.ne', dist_eq_norm]
      linarith
  · intro hle x hx
    rw [mem_closedBall] at hx ⊢
    linarith [dist_triangle x c₁ c₂]

/-- Adding the same nonnegative constant `ε` to both radii preserves inclusion of closed Euclidean
balls in `EuclideanSpace ℝ (Fin k)` (`1 ≤ k`). -/
theorem closedBall_add_subset_closedBall_add_iff {k : ℕ} (hk : 1 ≤ k)
    {c₁ c₂ : _root_.EuclideanSpace ℝ (Fin k)} {r₁ r₂ ε : ℝ} (hr₁ : 0 ≤ r₁) (hε : 0 ≤ ε) :
    closedBall c₁ (r₁ + ε) ⊆ closedBall c₂ (r₂ + ε) ↔ closedBall c₁ r₁ ⊆ closedBall c₂ r₂ := by
  rw [closedBall_subset_closedBall_iff hk (add_nonneg hr₁ hε),
    closedBall_subset_closedBall_iff hk hr₁]
  constructor <;> intro h <;> linarith

end ClosedBallSubset

end PaperLib.EuclideanSpace

open Order

namespace PaperLib.Order

/-! ### Chain-Product Order Dimensions -/

section ChainProductDimensions

/-- Coordinatewise order embedding `(Fin m × Fin m × Fin m) ↪o (Fin n × Fin n × Fin n)` for
`m ≤ n`. -/
@[expose]
def finProdThreeCastLEOrderEmbedding {m n : ℕ} (hmn : m ≤ n) :
    (Fin m × Fin m × Fin m) ↪o (Fin n × Fin n × Fin n) where
  toFun p := (Fin.castLE hmn p.1, Fin.castLE hmn p.2.1, Fin.castLE hmn p.2.2)
  inj' p q hpq := by
    rcases p with ⟨p1, p2, p3⟩
    rcases q with ⟨q1, q2, q3⟩
    simp only [Prod.mk.injEq, Fin.castLE_inj] at hpq
    exact Prod.ext hpq.1 (Prod.ext hpq.2.1 hpq.2.2)
  map_rel_iff' := @fun p q ↦ by
    rcases p with ⟨p1, p2, p3⟩
    rcases q with ⟨q1, q2, q3⟩
    change (Fin.castLE hmn p1 ≤ Fin.castLE hmn q1 ∧
      Fin.castLE hmn p2 ≤ Fin.castLE hmn q2 ∧
      Fin.castLE hmn p3 ≤ Fin.castLE hmn q3) ↔ (p1 ≤ q1 ∧ p2 ≤ q2 ∧ p3 ≤ q3)
    simp

/-- Order isomorphism `(Fin 3 → α) ≃o α × α × α` for a preordered type `α`. -/
@[expose]
def piFinThreeOrderIsoProd (α : Type*) [LE α] : (Fin 3 → α) ≃o α × α × α where
  toFun f := (f 0, f 1, f 2)
  invFun p i := match i with
    | 0 => p.1
    | 1 => p.2.1
    | 2 => p.2.2
  left_inv f := by
    ext i
    match i with
    | 0 | 1 | 2 => rfl
  right_inv p := by
    rcases p with ⟨_, _, _⟩
    rfl
  map_rel_iff' := @fun f g ↦ by
    constructor
    · rintro ⟨h0, h1, h2⟩ i
      match i with
      | 0 => exact h0
      | 1 => exact h1
      | 2 => exact h2
    · intro h
      exact ⟨h 0, h 1, h 2⟩

/-- Pointwise evaluation of `PaperLib.Order.piFinThreeOrderIsoProd`. -/
@[simp]
theorem piFinThreeOrderIsoProd_apply {α : Type*} [LE α] (f : Fin 3 → α) :
    piFinThreeOrderIsoProd α f = (f 0, f 1, f 2) :=
  rfl

/-- For every integer `n ≥ 2`, the `n`-element chain `Fin n` has Dushnik–Miller order dimension
`posetDim (Fin n) = 1`. -/
theorem posetDim_fin_of_two_le {n : ℕ} (hn : 2 ≤ n) : posetDim (Fin n) = 1 := by
  have hnt : Nontrivial (Fin n) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h ↦ by
    have h01 : (0 : ℕ) = 1 := congrArg Fin.val h
    omega⟩
  exact posetDim_of_linearOrder (Fin n)

/-- For every integer `n ≥ 2`, the finite three-fold chain product `Fin n × Fin n × Fin n` has
Dushnik–Miller order dimension `posetDim (Fin n × Fin n × Fin n) = 3`. -/
@[simp]
theorem posetDim_fin_prod_three {n : ℕ} (hn : 2 ≤ n) :
    posetDim (Fin n × Fin n × Fin n) = 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [posetDim_prod_of_boundedOrder, posetDim_prod_of_boundedOrder, posetDim_fin_of_two_le hn]

/-- For every integer `n ≥ 2`, the extended Dushnik–Miller order dimension of
`Fin n × Fin n × Fin n` is `orderDim (Fin n × Fin n × Fin n) = 3`. -/
@[simp]
theorem orderDim_fin_prod_three {n : ℕ} (hn : 2 ≤ n) :
    orderDim (Fin n × Fin n × Fin n) = 3 := by
  rw [← coe_posetDim_eq_orderDim (Fin n × Fin n × Fin n), posetDim_fin_prod_three hn]
  rfl

/-- For every integer `n ≥ 2` and `t : ℕ`, the `t`-fold Cartesian chain product `Fin t → Fin n`
has Dushnik–Miller order dimension `posetDim (Fin t → Fin n) = t`. -/
@[simp]
theorem posetDim_pi_fin {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    posetDim (Fin t → Fin n) = t := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [posetDim_pi_of_boundedOrder]
  simp [posetDim_fin_of_two_le hn]

/-- For every integer `n ≥ 2` and `t : ℕ`, the extended Dushnik–Miller order dimension of
`Fin t → Fin n` is `orderDim (Fin t → Fin n) = t`. -/
@[simp]
theorem orderDim_pi_fin {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    orderDim (Fin t → Fin n) = t := by
  rw [← coe_posetDim_eq_orderDim (Fin t → Fin n), posetDim_pi_fin hn t]

end ChainProductDimensions

/-! ### Sphere-Order Normalizations, Ambient Monotonicity, and Ellipsoid Orders -/

section SphereToEllipsoid

/-- For `1 ≤ k`, `(P, ≤)` is a sphere order in `ℝ^k` if and only if it admits an inclusion
representation by closed balls of **strictly positive** radius `r x > 0`. -/
theorem isSphereOrderIn_iff_exists_pos_radius {k : ℕ} (hk : 1 ≤ k) {P : Type*} [LE P] :
    IsSphereOrderIn k P ↔
      ∃ (c : P → EuclideanSpace ℝ (Fin k)) (r : P → ℝ),
        (∀ x, 0 < r x) ∧ IsInclusionRep (fun x ↦ closedBall (c x) (r x)) := by
  constructor
  · rintro ⟨F, hball, hrep⟩
    choose c r hr0 hFeq using hball
    refine ⟨c, fun x ↦ r x + 1, fun x ↦ by linarith [hr0 x], fun x y ↦ ?_⟩
    rw [(@hrep x y), hFeq x, hFeq y,
      ← PaperLib.EuclideanSpace.closedBall_add_subset_closedBall_add_iff hk (hr0 x) zero_le_one]
  · rintro ⟨c, r, hrpos, hrep⟩
    exact ⟨fun x ↦ closedBall (c x) (r x), fun x ↦ ⟨c x, r x, (hrpos x).le, rfl⟩, hrep⟩

/-- Ambient dimension monotonicity for sphere orders: if `1 ≤ k ≤ m`, every sphere order in `ℝ^k`
is also a sphere order in `ℝ^m`. -/
theorem IsSphereOrderIn.mono {k m : ℕ} {P : Type*} [LE P] (hk : 1 ≤ k) (hkm : k ≤ m)
    (h : IsSphereOrderIn k P) : IsSphereOrderIn m P := by
  rcases h with ⟨F, hball, hrep⟩
  choose c r hr0 hFeq using hball
  let ι : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m) := fun v ↦
    (WithLp.equiv 2 (Fin m → ℝ)).symm fun j ↦ if hj : (j : ℕ) < k then v ⟨j, hj⟩ else 0
  have hdist : ∀ u v : EuclideanSpace ℝ (Fin k), dist (ι u) (ι v) = dist u v := by
    intro u v
    rw [_root_.EuclideanSpace.dist_eq, _root_.EuclideanSpace.dist_eq]
    congr 1
    let emb : Fin k ↪ Fin m := ⟨Fin.castLE hkm, fun _ _ h ↦ Fin.castLE_inj.mp h⟩
    have hmap :
        (∑ i : Fin k, dist (u.ofLp i) (v.ofLp i) ^ 2) =
          Finset.sum (Finset.univ.map emb) (fun j ↦ dist ((ι u).ofLp j) ((ι v).ofLp j) ^ 2) := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : ((emb i : Fin m) : ℕ) < k := i.isLt
      have hiu : (ι u).ofLp (emb i) = u.ofLp i := by
        change (if hj : ((emb i : Fin m) : ℕ) < k then u.ofLp ⟨(emb i : ℕ), hj⟩ else 0) = u.ofLp i
        rw [dite_eq_left_of_eq_true (eq_true hi)]
        rfl
      have hiv : (ι v).ofLp (emb i) = v.ofLp i := by
        change (if hj : ((emb i : Fin m) : ℕ) < k then v.ofLp ⟨(emb i : ℕ), hj⟩ else 0) = v.ofLp i
        rw [dite_eq_left_of_eq_true (eq_true hi)]
        rfl
      rw [hiu, hiv]
    rw [hmap]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hjnot ↦ ?_
    have hjge : ¬ (j : ℕ) < k := by
      intro hjlt
      apply hjnot
      rw [Finset.mem_map]
      exact ⟨⟨j, hjlt⟩, Finset.mem_univ _, rfl⟩
    have hju : (ι u).ofLp j = 0 := by
      change (if hj : (j : ℕ) < k then u.ofLp ⟨j, hj⟩ else 0) = 0
      simp [hjge]
    have hjv : (ι v).ofLp j = 0 := by
      change (if hj : (j : ℕ) < k then v.ofLp ⟨j, hj⟩ else 0) = 0
      simp [hjge]
    simp [hju, hjv]
  refine ⟨fun x ↦ closedBall (ι (c x)) (r x), fun x ↦ ⟨ι (c x), r x, hr0 x, rfl⟩, fun x y ↦ ?_⟩
  rw [(@hrep x y), hFeq x, hFeq y,
    PaperLib.EuclideanSpace.closedBall_subset_closedBall_iff hk (hr0 x),
    PaperLib.EuclideanSpace.closedBall_subset_closedBall_iff (hk.trans hkm) (hr0 x), hdist]

/-- Every sphere order in `ℝ^k` (`1 ≤ k`) is unconditionally an ellipsoid order in `ℝ^k`. -/
theorem IsSphereOrderIn.isEllipsoidOrderIn {k : ℕ} {P : Type*} [LE P] (hk : 1 ≤ k)
    (h : IsSphereOrderIn k P) : IsEllipsoidOrderIn k P := by
  rw [isSphereOrderIn_iff_exists_pos_radius hk] at h
  rcases h with ⟨c, r, hrpos, hrep⟩
  exact ⟨fun x ↦ closedBall (c x) (r x),
    fun x ↦ Convex.isEllipsoid_closedBall (c x) (hrpos x), hrep⟩

/-- Every sphere order is unconditionally an ellipsoid order. -/
theorem IsSphereOrder.isEllipsoidOrder {P : Type*} [LE P] (h : IsSphereOrder P) :
    IsEllipsoidOrder P := by
  rcases h with ⟨k, hk, hP⟩
  exact ⟨k, hk, hP.isEllipsoidOrderIn hk⟩

end SphereToEllipsoid

/-! ### Positive Sphere-Order Theorems: Dimension `≤ 2` and `Fin 2 × Fin 2 × Fin 2` -/

section PositiveSphereOrders

/-- Every finite partially ordered set admitting a `2`-dimensional chain-product embedding is a
sphere order in `ℝ¹` (represented by compact intervals `[−ρ₀(x), ρ₁(x)]`). -/
theorem isSphereOrderIn_one_of_hasChainProductEmbedding_two {P : Type*} [PartialOrder P] [Finite P]
    (h : HasChainProductEmbedding P 2) : IsSphereOrderIn 1 P := by
  obtain ⟨f⟩ := hasChainProductEmbedding_iff_nonempty_orderEmbedding_nat.mp h
  let ρ₀ (x : P) : ℝ := (f x 0 : ℝ)
  let ρ₁ (x : P) : ℝ := (f x 1 : ℝ)
  let c (x : P) : EuclideanSpace ℝ (Fin 1) :=
    (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ (ρ₁ x - ρ₀ x) / 2
  let r (x : P) : ℝ := (ρ₁ x + ρ₀ x) / 2
  have hr0 : ∀ x : P, 0 ≤ r x := fun x ↦ by
    dsimp [r, ρ₀, ρ₁]
    positivity
  refine ⟨fun x ↦ closedBall (c x) (r x), fun x ↦ ⟨c x, r x, hr0 x, rfl⟩, fun x y ↦ ?_⟩
  rw [PaperLib.EuclideanSpace.closedBall_subset_closedBall_iff le_rfl (hr0 x)]
  have hdist : dist (c x) (c y) = |((ρ₁ x - ρ₀ x) - (ρ₁ y - ρ₀ y)) / 2| := by
    rw [_root_.EuclideanSpace.dist_eq]
    simp only [Fin.sum_univ_one, Real.dist_eq]
    have hsub : (c x).ofLp 0 - (c y).ofLp 0 = ((ρ₁ x - ρ₀ x) - (ρ₁ y - ρ₀ y)) / 2 := by
      dsimp [c]
      ring
    rw [hsub, sq_abs, Real.sqrt_sq_eq_abs]
  rw [hdist, ← f.le_iff_le]
  have habs :
      |((ρ₁ x - ρ₀ x) - (ρ₁ y - ρ₀ y)) / 2| + r x ≤ r y ↔
        ρ₀ x ≤ ρ₀ y ∧ ρ₁ x ≤ ρ₁ y := by
    have hrew :
        (|((ρ₁ x - ρ₀ x) - (ρ₁ y - ρ₀ y)) / 2| + r x ≤ r y) ↔
          |((ρ₁ x - ρ₀ x) - (ρ₁ y - ρ₀ y)) / 2| ≤ r y - r x := by
      constructor <;> intro hlin <;> linarith
    rw [hrew, abs_le]
    dsimp [r]
    constructor
    · rintro ⟨hl, hu⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h0, h1⟩
      exact ⟨by linarith, by linarith⟩
  rw [habs]
  constructor
  · intro hxy
    exact ⟨Nat.cast_le.mpr (hxy 0), Nat.cast_le.mpr (hxy 1)⟩
  · rintro ⟨h0, h1⟩ i
    fin_cases i
    · exact Nat.cast_le.mp h0
    · exact Nat.cast_le.mp h1

/-- Every finite partially ordered set of Dushnik–Miller order dimension `posetDim P ≤ 2` is a
sphere order in `ℝ¹`. -/
theorem isSphereOrderIn_one_of_posetDim_le_two {P : Type*} [PartialOrder P] [Finite P]
    (h : posetDim P ≤ 2) : IsSphereOrderIn 1 P :=
  isSphereOrderIn_one_of_hasChainProductEmbedding_two (posetDim_le_iff.mp h)

/-- Every finite partially ordered set of Dushnik–Miller order dimension `posetDim P ≤ 2` is a
sphere order. -/
theorem isSphereOrder_of_posetDim_le_two {P : Type*} [PartialOrder P] [Finite P]
    (h : posetDim P ≤ 2) : IsSphereOrder P :=
  (isSphereOrderIn_one_of_posetDim_le_two h).isSphereOrder le_rfl

/-- Every product of two finite chains `α × β` is a sphere order in `ℝ¹`. -/
theorem isSphereOrderIn_one_prod_of_linearOrder (α β : Type*) [LinearOrder α] [LinearOrder β]
    [Finite α] [Finite β] : IsSphereOrderIn 1 (α × β) := by
  refine isSphereOrderIn_one_of_posetDim_le_two ?_
  have hα : posetDim α ≤ 1 := posetDim_le_one_iff.mpr inferInstance
  have hβ : posetDim β ≤ 1 := posetDim_le_one_iff.mpr inferInstance
  exact (posetDim_prod_le α β).trans (Nat.add_le_add hα hβ)

/-- For every `n : ℕ`, the two-fold chain product `Fin n × Fin n` is a sphere order (demonstrating
dimension sharpness of the exponent `3` in the Felsner–Fishburn–Trotter theorem). -/
theorem isSphereOrder_fin_prod_two (n : ℕ) : IsSphereOrder (Fin n × Fin n) :=
  (isSphereOrderIn_one_prod_of_linearOrder (Fin n) (Fin n)).isSphereOrder le_rfl

/-- Explicit sphere representation of the 8-element Boolean cube `Fin 2 × Fin 2 × Fin 2` in `ℝ³`
via centers `c(x) = (2 x₁, 2 x₂, 2 x₃)` and radii `r(x) = 3(x₁ + x₂ + x₃)`. -/
theorem isSphereOrderIn_three_fin_two_prod :
    IsSphereOrderIn 3 (Fin 2 × Fin 2 × Fin 2) := by
  let coord (x : Fin 2 × Fin 2 × Fin 2) (i : Fin 3) : ℕ :=
    if (i : ℕ) = 0 then x.1.val else if (i : ℕ) = 1 then x.2.1.val else x.2.2.val
  let c (x : Fin 2 × Fin 2 × Fin 2) : EuclideanSpace ℝ (Fin 3) :=
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i ↦ 2 * (coord x i : ℝ)
  let r (x : Fin 2 × Fin 2 × Fin 2) : ℝ :=
    3 * ∑ i : Fin 3, (coord x i : ℝ)
  have hr0 : ∀ x, 0 ≤ r x := fun x ↦
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  refine ⟨fun x ↦ closedBall (c x) (r x), fun x ↦ ⟨c x, r x, hr0 x, rfl⟩, fun x y ↦ ?_⟩
  rw [PaperLib.EuclideanSpace.closedBall_subset_closedBall_iff (by omega) (hr0 x)]
  have hle_coord : x ≤ y ↔ ∀ i : Fin 3, coord x i ≤ coord y i := by
    rcases x with ⟨x₁, x₂, x₃⟩
    rcases y with ⟨y₁, y₂, y₃⟩
    constructor
    · rintro ⟨h1, h2, h3⟩ i
      fin_cases i
      · exact h1
      · exact h2
      · exact h3
    · intro h
      exact ⟨h 0, h 1, h 2⟩
  have hbit : ∀ u : Fin 2 × Fin 2 × Fin 2, ∀ i : Fin 3, coord u i ≤ 1 := by
    rintro ⟨u₁, u₂, u₃⟩ i
    fin_cases i <;> dsimp [coord] <;> omega
  have hdist_sq : dist (c x) (c y) ^ 2 =
      4 * ∑ i : Fin 3, ((coord x i : ℝ) - (coord y i : ℝ)) ^ 2 := by
    rw [_root_.EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Real.dist_eq, sq_abs, c, WithLp.equiv_symm_apply]
    ring
  rw [hle_coord]
  let A : Finset (Fin 3) := Finset.univ.filter fun i ↦ coord y i < coord x i
  let B : Finset (Fin 3) := Finset.univ.filter fun i ↦ coord x i < coord y i
  have hdisj : Disjoint A B :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hcard_AB : A.card + B.card ≤ 3 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans_eq (by simp)
  have hterm_diff : ∀ i : Fin 3,
      (coord y i : ℝ) - (coord x i : ℝ) =
        (if i ∈ B then (1 : ℝ) else 0) - (if i ∈ A then (1 : ℝ) else 0) := by
    intro i
    have hx := hbit x i
    have hy := hbit y i
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Nat.eq_zero_or_pos (coord x i) with hx0 | hxp <;>
      rcases Nat.eq_zero_or_pos (coord y i) with hy0 | hyp
    · simp [hx0, hy0]
    · have hy1 : coord y i = 1 := by omega
      simp [hx0, hy1]
    · have hx1 : coord x i = 1 := by omega
      simp [hx1, hy0]
    · have hx1 : coord x i = 1 := by omega
      have hy1 : coord y i = 1 := by omega
      simp [hx1, hy1]
  have hterm_sq : ∀ i : Fin 3,
      ((coord x i : ℝ) - (coord y i : ℝ)) ^ 2 =
        (if i ∈ B then (1 : ℝ) else 0) + (if i ∈ A then (1 : ℝ) else 0) := by
    intro i
    have hx := hbit x i
    have hy := hbit y i
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Nat.eq_zero_or_pos (coord x i) with hx0 | hxp <;>
      rcases Nat.eq_zero_or_pos (coord y i) with hy0 | hyp
    · simp [hx0, hy0]
    · have hy1 : coord y i = 1 := by omega
      simp [hx0, hy1]
    · have hx1 : coord x i = 1 := by omega
      simp [hx1, hy0]
    · have hx1 : coord x i = 1 := by omega
      have hy1 : coord y i = 1 := by omega
      simp [hx1, hy1]
  have hr_diff : r y - r x = 3 * ((B.card : ℝ) - (A.card : ℝ)) := by
    dsimp [r]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    calc
      ∑ i : Fin 3, ((coord y i : ℝ) - (coord x i : ℝ))
          = ∑ i : Fin 3, ((if i ∈ B then (1 : ℝ) else 0) - (if i ∈ A then (1 : ℝ) else 0)) :=
        Finset.sum_congr rfl fun i _ ↦ hterm_diff i
      _ = (∑ i : Fin 3, if i ∈ B then (1 : ℝ) else 0) -
            (∑ i : Fin 3, if i ∈ A then (1 : ℝ) else 0) := Finset.sum_sub_distrib _ _
      _ = (B.card : ℝ) - (A.card : ℝ) := by simp
  have hd_sq : dist (c x) (c y) ^ 2 = 4 * ((B.card : ℝ) + (A.card : ℝ)) := by
    rw [hdist_sq]
    congr 1
    calc
      ∑ i : Fin 3, ((coord x i : ℝ) - (coord y i : ℝ)) ^ 2
          = ∑ i : Fin 3, ((if i ∈ B then (1 : ℝ) else 0) + (if i ∈ A then (1 : ℝ) else 0)) :=
        Finset.sum_congr rfl fun i _ ↦ hterm_sq i
      _ = (∑ i : Fin 3, if i ∈ B then (1 : ℝ) else 0) +
            (∑ i : Fin 3, if i ∈ A then (1 : ℝ) else 0) := Finset.sum_add_distrib
      _ = (B.card : ℝ) + (A.card : ℝ) := by simp
  constructor
  · intro hle
    have hA0 : A.card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      exact not_lt_of_ge (hle i)
    have hB_le : B.card ≤ 3 := by omega
    have hsq_le : dist (c x) (c y) ^ 2 ≤ (r y - r x) ^ 2 := by
      rw [hd_sq, hr_diff, hA0]
      have hBc : B.card = 0 ∨ B.card = 1 ∨ B.card = 2 ∨ B.card = 3 := by omega
      rcases hBc with h | h | h | h <;> rw [h] <;> norm_num
    have hr_nonneg : 0 ≤ r y - r x := by
      rw [hr_diff, hA0, Nat.cast_zero, sub_zero]
      exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)
    have hd_le : dist (c x) (c y) ≤ r y - r x := by
      nlinarith [dist_nonneg (x := c x) (y := c y)]
    linarith
  · intro hball i
    by_contra hnot
    have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_not_ge hnot⟩
    have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨i, hiA⟩
    have hd_le : dist (c x) (c y) ≤ r y - r x := by linarith
    have hd_nonneg : 0 ≤ dist (c x) (c y) := dist_nonneg
    by_cases hBA : B.card ≤ A.card
    · have hr_nonpos : r y - r x ≤ 0 := by
        rw [hr_diff]
        have hcast : (B.card : ℝ) ≤ (A.card : ℝ) := Nat.cast_le.mpr hBA
        linarith
      have hd_pos : 0 < dist (c x) (c y) ^ 2 := by
        rw [hd_sq]
        have hAp : (1 : ℝ) ≤ (A.card : ℝ) := Nat.one_le_cast.mpr hA_pos
        have hBp : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
        linarith
      nlinarith
    · have hAB12 : A.card = 1 ∧ B.card = 2 := by omega
      have hd12 : dist (c x) (c y) ^ 2 = 12 := by
        rw [hd_sq, hAB12.1, hAB12.2]
        norm_num
      have hr3 : r y - r x = 3 := by
        rw [hr_diff, hAB12.1, hAB12.2]
        norm_num
      nlinarith

/-- For every `n ≤ 2`, `Fin n × Fin n × Fin n` is a sphere order in `ℝ³` (and hence a sphere order,
showing that any threshold `n₀` in the Felsner–Fishburn–Trotter theorem satisfies `3 ≤ n₀`). -/
theorem isSphereOrder_fin_prod_three_of_le_two {n : ℕ} (hn : n ≤ 2) :
    IsSphereOrder (Fin n × Fin n × Fin n) :=
  (isSphereOrderIn_three_fin_two_prod.isSphereOrder (by omega)).of_orderEmbedding
    (finProdThreeCastLEOrderEmbedding hn)

end PositiveSphereOrders

end PaperLib.Order
