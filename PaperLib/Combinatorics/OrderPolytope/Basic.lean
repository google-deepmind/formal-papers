module

public import PaperLib.Order.Heyting.PosetComb
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.UpperLower.CompleteLattice

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith

/-!
# Order Polytopes, Lattice Points, and Poset Width

Foundational definitions and structural theorems for the order polytope $\mathcal{O}(P)$ of a
poset $P$, its extreme-point characterization via indicator vectors of upper order ideals, its
integer dilation lattice points $k \mathcal{O}(P) \cap \mathbb{Z}^P$, and finite poset width.

## Main declarations

- `Order.orderPolytope`, `Order.convex_orderPolytope`, `Order.orderPolytope_nonempty`: the order
  polytope $\mathcal{O}(P) \subseteq \mathbb{R}^P$ and its convexity and nonemptiness.
- `UpperSet.charVec`, `Order.orderPolytope_eq_convexHull`, `Order.extremePoints_orderPolytope`,
  `UpperSet.equivExtremePointsOrderPolytope`: indicator vectors of upper order ideals and the
  bijection with the extreme points of $\mathcal{O}(P)$.
- `Order.orderPolytopeLatticeSet`, `Order.mem_orderPolytopeLatticeSet_iff_mem_smul`,
  `Order.orderPolytopeLatticeEquivOrderHom`, `Order.orderPolytopeLatticeCount`,
  `Order.orderPolytopeLatticeCount_eq_card_orderHom`, `Order.orderPolytopeLatticeCount_zero`:
  integer dilation lattice points of $\mathcal{O}(P)$ and their bijection with order-preserving
  maps $P \to \{0, \dots, k\}$.
- `Order.antichainFinset`, `Order.posetWidth`, `Order.posetWidth_le_iff_hasBoundedAntichainWidth`,
  `Order.posetWidth_le_two_of_union_two_chains`, `Order.posetWidth_eq_of_orderIso`: finite poset
  width, its bridge to `Order.HasBoundedAntichainWidth`, chain-cover bounds, and order-isomorphism
  invariance.

## References

* Sophie Rehberg, *Pruned Inside-Out Polytopes, Combinatorial Reciprocity Theorems and
  Generalized Permutahedra*, arXiv:2103.09073 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

namespace Order

/-! ### Order polytope -/

section OrderPolytope

variable (P : Type*) [LE P]

/-- The order polytope $\mathcal{O}(P)$ of a type with a relation `≤`: the set of functions
$x : P \to [0, 1]$ that preserve `≤`, i.e., $x_i \le x_j$ whenever $i \le j$. -/
def orderPolytope : Set (P → ℝ) :=
  {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∀ ⦃i j⦄, i ≤ j → x i ≤ x j}

/-- Definitional characterization of `Order.orderPolytope`. -/
theorem orderPolytope_def :
    orderPolytope P = {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∀ ⦃i j⦄, i ≤ j → x i ≤ x j} := rfl

variable {P} in
@[simp, grind =] lemma mem_orderPolytope {x : P → ℝ} :
    x ∈ orderPolytope P ↔ (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∀ ⦃i j⦄, i ≤ j → x i ≤ x j := Iff.rfl

/-- For a preorder `P`, membership in `Order.orderPolytope P` is equivalent to taking values in
`[0, 1]` and being monotone. -/
theorem mem_orderPolytope_iff_monotone {Q : Type*} [Preorder Q] {x : Q → ℝ} :
    x ∈ orderPolytope Q ↔ (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ Monotone x := Iff.rfl

/-- The zero vector lies in `Order.orderPolytope P`. -/
theorem zero_mem_orderPolytope : (0 : P → ℝ) ∈ orderPolytope P :=
  ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ _ _ ↦ le_rfl⟩

/-- The all-ones vector lies in `Order.orderPolytope P`. -/
theorem one_mem_orderPolytope : (1 : P → ℝ) ∈ orderPolytope P :=
  ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ _ _ ↦ le_rfl⟩

/-- The order polytope `Order.orderPolytope P` is nonempty. -/
theorem orderPolytope_nonempty : (orderPolytope P).Nonempty :=
  ⟨0, zero_mem_orderPolytope P⟩

/-- The order polytope `Order.orderPolytope P` is a convex subset of `P → ℝ`. -/
theorem convex_orderPolytope : Convex ℝ (orderPolytope P) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_⟩
  · exact add_nonneg (mul_nonneg ha (hx.1 i).1) (mul_nonneg hb (hy.1 i).1)
  · calc
      a * x i + b * y i ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.1 i).2 ha)
          (mul_le_mul_of_nonneg_left (hy.1 i).2 hb)
      _ = 1 := by linarith
  · exact add_le_add (mul_le_mul_of_nonneg_left (hx.2 hij) ha)
      (mul_le_mul_of_nonneg_left (hy.2 hij) hb)

/-- Non-tautology witness on the nontrivial chain `Fin 2`: a strictly decreasing `[0, 1]`-valued
vector does not belong to `Order.orderPolytope (Fin 2)`. -/
theorem not_mem_orderPolytope_fin_two :
    (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) ∉ orderPolytope (Fin 2) := by
  intro hx
  have hle := hx.2 (show (0 : Fin 2) ≤ 1 by decide)
  norm_num at hle

end OrderPolytope

end Order

/-! ### Upper-ideal indicator vectors and extreme points -/

namespace UpperSet

section CharVec

variable {P : Type*} [LE P]

/-- The `{0, 1}`-valued indicator vector of an upper set `U : UpperSet P` in `P → ℝ`. -/
noncomputable def charVec (U : UpperSet P) : P → ℝ :=
  Set.indicator (U : Set P) 1

/-- Definitional characterization of `UpperSet.charVec` as a `Set.indicator`. -/
theorem charVec_eq_indicator (U : UpperSet P) : U.charVec = Set.indicator (U : Set P) 1 := rfl

@[simp, grind =] lemma charVec_apply_of_mem {U : UpperSet P} {i : P} (hi : i ∈ U) :
    U.charVec i = 1 := by
  simp [charVec_eq_indicator, hi]

@[simp, grind =] lemma charVec_apply_of_notMem {U : UpperSet P} {i : P} (hi : i ∉ U) :
    U.charVec i = 0 := by
  simp [charVec_eq_indicator, hi]

/-- Distinct upper sets have distinct indicator vectors. -/
theorem charVec_injective : Function.Injective (charVec (P := P)) := by
  intro U V hUV
  ext i
  have hi := congrFun hUV i
  by_cases hU : i ∈ U <;> by_cases hV : i ∈ V
  · exact iff_of_true hU hV
  · simp [hU, hV] at hi
  · simp [hU, hV] at hi
  · exact iff_of_false hU hV

/-- Every upper-set indicator vector lies in `Order.orderPolytope P`. -/
theorem charVec_mem_orderPolytope (U : UpperSet P) : U.charVec ∈ Order.orderPolytope P := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · by_cases hi : i ∈ U
    · simp [hi]
    · simp [hi]
  · by_cases hi : i ∈ U
    · have hj : j ∈ U := U.upper hij hi
      simp [hi, hj]
    · by_cases hj : j ∈ U <;> simp [hi, hj]

/-- Every upper-set indicator vector is an extreme point of `Order.orderPolytope P`. -/
theorem charVec_mem_extremePoints_orderPolytope (U : UpperSet P) :
    U.charVec ∈ (Order.orderPolytope P).extremePoints ℝ := by
  refine ⟨U.charVec_mem_orderPolytope, ?_⟩
  rintro x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hcomb⟩
  funext i
  have hi : a * x₁ i + b * x₂ i = U.charVec i := congrFun hcomb i
  have hx₁i := hx₁.1 i
  have hx₂i := hx₂.1 i
  by_cases hmem : i ∈ U
  · rw [charVec_apply_of_mem hmem] at hi ⊢
    nlinarith
  · rw [charVec_apply_of_notMem hmem] at hi ⊢
    nlinarith

end CharVec

end UpperSet

namespace Order

section ExtremePoints

variable {P : Type*} [Preorder P] [Finite P]

/-- For a finite preorder `P`, the order polytope `Order.orderPolytope P` is the convex hull of the
indicator vectors of all upper sets of `P`. -/
theorem orderPolytope_eq_convexHull :
    orderPolytope P = convexHull ℝ (Set.range (UpperSet.charVec (P := P))) := by
  classical
  have := Fintype.ofFinite P
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ (convex_orderPolytope P))
  · intro x hx
    let S : Finset ℝ := insert 0 (insert 1 (Finset.univ.image x))
    have h0S : (0 : ℝ) ∈ S := Finset.mem_insert_self 0 _
    have h1S : (1 : ℝ) ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)
    have hxS : ∀ i : P, x i ∈ S := fun i ↦
      Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <|
        Finset.mem_image_of_mem x (Finset.mem_univ i)
    have hS_bounds : ∀ t ∈ S, 0 ≤ t ∧ t ≤ 1 := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact ⟨le_rfl, zero_le_one⟩
      · rcases Finset.mem_insert.mp ht with rfl | ht
        · exact ⟨zero_le_one, le_rfl⟩
        · rcases Finset.mem_image.mp ht with ⟨i, _, rfl⟩
          exact hx.1 i
    have hcard_pos : 0 < S.card := Finset.card_pos.mpr ⟨0, h0S⟩
    let n : ℕ := S.card - 1
    have hn : S.card = n + 1 := by omega
    let t : Fin (n + 1) ↪o ℝ := S.orderEmbOfFin hn
    have ht_mem : ∀ k : Fin (n + 1), t k ∈ S := fun k ↦ Finset.orderEmbOfFin_mem S hn k
    have ht_range : Set.range t = (S : Set ℝ) := Finset.range_orderEmbOfFin S hn
    have ht0 : t 0 = 0 := by
      have hmem : (0 : ℝ) ∈ Set.range t := by rw [ht_range]; exact h0S
      rcases hmem with ⟨k, hk⟩
      exact le_antisymm (hk ▸ t.monotone (Fin.zero_le k)) (hS_bounds (t 0) (ht_mem 0)).1
    have htlast : t (Fin.last n) = 1 := by
      have hmem : (1 : ℝ) ∈ Set.range t := by rw [ht_range]; exact h1S
      rcases hmem with ⟨k, hk⟩
      exact le_antisymm (hS_bounds (t (Fin.last n)) (ht_mem (Fin.last n))).2
        (hk ▸ t.monotone (Fin.le_last k))
    let g : ℕ → ℝ := fun r ↦ if h : r < n + 1 then t ⟨r, h⟩ else 1
    have hg_lt : ∀ {r : ℕ} (hr : r < n + 1), g r = t ⟨r, hr⟩ := fun hr ↦ dite_eq_left hr
    have hg0 : g 0 = 0 := by
      rw [hg_lt (Nat.zero_lt_succ n)]
      exact ht0
    have hgn : g n = 1 := by
      rw [hg_lt (Nat.lt_succ_self n)]
      exact htlast
    let U : ℕ → UpperSet P := fun r ↦
      ⟨{i : P | g r < x i}, fun _ _ hij hi ↦ lt_of_lt_of_le hi (hx.2 hij)⟩
    have hw_nonneg : ∀ r ∈ Finset.range n, 0 ≤ g (r + 1) - g r := by
      intro r hr
      have hrn : r < n := Finset.mem_range.mp hr
      rw [hg_lt (by omega), hg_lt (by omega)]
      exact sub_nonneg.mpr (t.monotone (Fin.mk_le_mk.mpr (Nat.le_succ r)))
    have hw_sum : ∑ r ∈ Finset.range n, (g (r + 1) - g r) = 1 := by
      rw [Finset.sum_range_sub g n, hgn, hg0, sub_zero]
    have hmem_hull :
        ∑ r ∈ Finset.range n, (g (r + 1) - g r) • (U r).charVec ∈
          convexHull ℝ (Set.range (UpperSet.charVec (P := P))) :=
      (convex_convexHull ℝ _).sum_mem hw_nonneg hw_sum fun r _ ↦
        subset_convexHull ℝ _ ⟨U r, rfl⟩
    have hsum_eq : ∑ r ∈ Finset.range n, (g (r + 1) - g r) • (U r).charVec = x := by
      funext i
      rw [Finset.sum_apply]
      have hxi_range : x i ∈ Set.range t := by rw [ht_range]; exact hxS i
      rcases hxi_range with ⟨k, hk⟩
      have hterm : ∀ r ∈ Finset.range n,
          ((g (r + 1) - g r) • (U r).charVec) i =
            if r < k.val then g (r + 1) - g r else 0 := by
        intro r hr
        have hrn : r < n := Finset.mem_range.mp hr
        have hiff : i ∈ U r ↔ r < k.val := by
          change g r < x i ↔ r < k.val
          rw [hg_lt (by omega), ← hk, t.lt_iff_lt]
          exact Iff.rfl
        by_cases hrk : r < k.val
        · have hiU : i ∈ U r := hiff.mpr hrk
          simp [hrk, hiU]
        · have hiU : i ∉ U r := mt hiff.mp hrk
          simp [hrk, hiU]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hfilt : (Finset.range n).filter (· < k.val) = Finset.range k.val := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hfilt, Finset.sum_range_sub g k.val, hg_lt k.isLt, hg0, sub_zero, hk]
    rwa [← hsum_eq]
  · rintro _ ⟨U, rfl⟩
    exact U.charVec_mem_orderPolytope

/-- The extreme points of the order polytope `Order.orderPolytope P` of a finite preorder `P` are
precisely the indicator vectors of upper sets of `P`. -/
theorem extremePoints_orderPolytope :
    (orderPolytope P).extremePoints ℝ = Set.range (UpperSet.charVec (P := P)) := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [orderPolytope_eq_convexHull]
    exact extremePoints_convexHull_subset
  · rintro _ ⟨U, rfl⟩
    exact U.charVec_mem_extremePoints_orderPolytope

end ExtremePoints

end Order

namespace UpperSet

section EquivExtremePoints

variable (P : Type*) [Preorder P] [Finite P]

/-- The canonical bijection between upper sets of a finite preorder `P` and the extreme points of
its order polytope `Order.orderPolytope P`. -/
noncomputable def equivExtremePointsOrderPolytope :
    UpperSet P ≃ (Order.orderPolytope P).extremePoints ℝ where
  toFun U := ⟨U.charVec, U.charVec_mem_extremePoints_orderPolytope⟩
  invFun x :=
    ⟨{i : P | x.val i = 1}, fun _ j hij hi ↦
      le_antisymm (x.property.1.1 j).2 (hi ▸ x.property.1.2 hij)⟩
  left_inv U := by
    ext i
    change U.charVec i = 1 ↔ i ∈ U
    by_cases hi : i ∈ U <;> simp [hi]
  right_inv x := by
    have hx : x.val ∈ Set.range (UpperSet.charVec (P := P)) := by
      rw [← Order.extremePoints_orderPolytope]
      exact x.property
    rcases hx with ⟨U, hU⟩
    ext i
    dsimp only
    by_cases hi : i ∈ U
    · have h1 : x.val i = 1 := by rw [← hU, charVec_apply_of_mem hi]
      exact (charVec_apply_of_mem (i := i) h1).trans h1.symm
    · have h0 : x.val i = 0 := by rw [← hU, charVec_apply_of_notMem hi]
      have hn1 : x.val i ≠ 1 := by rw [h0]; exact zero_ne_one
      exact (charVec_apply_of_notMem (i := i) hn1).trans h0.symm

@[simp, grind =] lemma equivExtremePointsOrderPolytope_apply_coe (U : UpperSet P) :
    ((equivExtremePointsOrderPolytope P U : (Order.orderPolytope P).extremePoints ℝ) : P → ℝ) =
      U.charVec := rfl

@[simp, grind =] lemma charVec_equivExtremePointsOrderPolytope_symm
    (x : (Order.orderPolytope P).extremePoints ℝ) :
    ((equivExtremePointsOrderPolytope P).symm x).charVec = x.val :=
  congrArg Subtype.val ((equivExtremePointsOrderPolytope P).apply_symm_apply x)

@[simp] lemma mem_equivExtremePointsOrderPolytope_symm
    (x : (Order.orderPolytope P).extremePoints ℝ) (i : P) :
    i ∈ (equivExtremePointsOrderPolytope P).symm x ↔ x.val i = 1 := Iff.rfl

end EquivExtremePoints

end UpperSet

/-! ### Integer dilation lattice points -/

namespace Order

section LatticePoints

variable (P : Type*) [LE P]

/-- The set of integer lattice points in the `k`-th dilation of `Order.orderPolytope P`: functions
$z : P \to \mathbb{Z}$ with $0 \le z_i \le k$ preserving `≤`. -/
def orderPolytopeLatticeSet (k : ℕ) : Set (P → ℤ) :=
  {z | (∀ i, 0 ≤ z i ∧ z i ≤ (k : ℤ)) ∧ ∀ ⦃i j⦄, i ≤ j → z i ≤ z j}

/-- Definitional characterization of `Order.orderPolytopeLatticeSet`. -/
theorem orderPolytopeLatticeSet_def (k : ℕ) :
    orderPolytopeLatticeSet P k =
      {z | (∀ i, 0 ≤ z i ∧ z i ≤ (k : ℤ)) ∧ ∀ ⦃i j⦄, i ≤ j → z i ≤ z j} := rfl

variable {P} in
@[simp, grind =] lemma mem_orderPolytopeLatticeSet {k : ℕ} {z : P → ℤ} :
    z ∈ orderPolytopeLatticeSet P k ↔
      (∀ i, 0 ≤ z i ∧ z i ≤ (k : ℤ)) ∧ ∀ ⦃i j⦄, i ≤ j → z i ≤ z j := Iff.rfl

variable {P} in
/-- An integer vector `z : P → ℤ` lies in `Order.orderPolytopeLatticeSet P k` if and only if its
real coercion lies in the dilated order polytope `k • orderPolytope P`. -/
theorem mem_orderPolytopeLatticeSet_iff_mem_smul {k : ℕ} {z : P → ℤ} :
    z ∈ orderPolytopeLatticeSet P k ↔ (fun i ↦ (z i : ℝ)) ∈ (k : ℝ) • orderPolytope P := by
  by_cases hk : k = 0
  · subst hk
    simp only [mem_orderPolytopeLatticeSet, Nat.cast_zero, Set.mem_smul_set, zero_smul]
    constructor
    · intro hz
      refine ⟨0, zero_mem_orderPolytope P, ?_⟩
      funext i
      have hzi : z i = 0 := le_antisymm (hz.1 i).2 (hz.1 i).1
      simp [hzi]
    · rintro ⟨_, _, h0⟩
      have hzi : ∀ i, z i = 0 := fun i ↦ by
        have h : (0 : ℝ) = (z i : ℝ) := congrFun h0 i
        exact Int.cast_eq_zero.mp h.symm
      exact ⟨fun i ↦ by simp [hzi i], fun i j _ ↦ by simp [hzi i, hzi j]⟩
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    rw [Set.mem_smul_set]
    constructor
    · intro hz
      refine ⟨fun i ↦ (z i : ℝ) / (k : ℝ), ⟨fun i ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_⟩, ?_⟩
      · exact div_nonneg (by exact_mod_cast (hz.1 i).1) hk_pos.le
      · rw [div_le_one hk_pos]
        exact_mod_cast (hz.1 i).2
      · exact div_le_div_of_nonneg_right (by exact_mod_cast hz.2 hij) hk_pos.le
      · funext i
        exact mul_div_cancel₀ _ hk_pos.ne'
    · rintro ⟨x, hx, hkx⟩
      have hval : ∀ i, (z i : ℝ) = (k : ℝ) * x i := fun i ↦ (congrFun hkx i).symm
      refine ⟨fun i ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_⟩
      · have hnonneg : (0 : ℝ) ≤ (z i : ℝ) := by
          rw [hval i]
          exact mul_nonneg hk_pos.le (hx.1 i).1
        exact_mod_cast hnonneg
      · have hle : (z i : ℝ) ≤ (k : ℝ) := by
          rw [hval i]
          calc
            (k : ℝ) * x i ≤ (k : ℝ) * 1 := mul_le_mul_of_nonneg_left (hx.1 i).2 hk_pos.le
            _ = (k : ℝ) := mul_one _
        exact_mod_cast hle
      · have hmono : (z i : ℝ) ≤ (z j : ℝ) := by
          rw [hval i, hval j]
          exact mul_le_mul_of_nonneg_left (hx.2 hij) hk_pos.le
        exact_mod_cast hmono

/-- The number of integer lattice points in the `k`-th dilation of `Order.orderPolytope P`. -/
noncomputable def orderPolytopeLatticeCount (k : ℕ) : ℕ :=
  Nat.card (orderPolytopeLatticeSet P k)

/-- Definitional characterization of `Order.orderPolytopeLatticeCount`. -/
theorem orderPolytopeLatticeCount_def (k : ℕ) :
    orderPolytopeLatticeCount P k = Nat.card (orderPolytopeLatticeSet P k) := rfl

/-- The `0`-th dilation of `Order.orderPolytope P` contains a unique integer lattice point. -/
theorem orderPolytopeLatticeCount_zero : orderPolytopeLatticeCount P 0 = 1 := by
  have : Unique (orderPolytopeLatticeSet P 0) :=
    { default := ⟨0, fun _ ↦ ⟨le_rfl, le_rfl⟩, fun _ _ _ ↦ le_rfl⟩
      uniq := fun z ↦ by
        ext i
        exact le_antisymm (z.property.1 i).2 (z.property.1 i).1 }
  rw [orderPolytopeLatticeCount_def]
  exact Nat.card_unique

end LatticePoints

section LatticePointsPreorder

variable (P : Type*) [Preorder P]

/-- Canonical bijection between integer lattice points in the `k`-th dilation of
`Order.orderPolytope P` and order-preserving maps `P →o Fin (k + 1)`. -/
def orderPolytopeLatticeEquivOrderHom (k : ℕ) :
    orderPolytopeLatticeSet P k ≃ (P →o Fin (k + 1)) where
  toFun z :=
    { toFun := fun i ↦ ⟨(z.val i).toNat, by
        have h0 := (z.property.1 i).1
        have hk := (z.property.1 i).2
        omega⟩
      monotone' := fun i j hij ↦ by
        change (z.val i).toNat ≤ (z.val j).toNat
        exact Int.toNat_le_toNat (z.property.2 hij) }
  invFun f :=
    ⟨fun i ↦ ((f i : ℕ) : ℤ),
      ⟨fun i ↦ ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (Nat.le_of_lt_succ (f i).isLt)⟩,
      fun i j hij ↦ Int.ofNat_le.mpr (f.monotone hij)⟩⟩
  left_inv z := by
    ext i
    exact Int.toNat_of_nonneg (z.property.1 i).1
  right_inv f := by
    refine DFunLike.ext _ _ fun i ↦ Fin.ext ?_
    exact Int.toNat_natCast (f i).val

@[simp, grind =] lemma orderPolytopeLatticeEquivOrderHom_apply_val {k : ℕ}
    (z : orderPolytopeLatticeSet P k) (i : P) :
    (orderPolytopeLatticeEquivOrderHom P k z i : ℕ) = (z.val i).toNat := rfl

@[simp, grind =] lemma orderPolytopeLatticeEquivOrderHom_symm_apply_coe {k : ℕ}
    (f : P →o Fin (k + 1)) (i : P) :
    ((orderPolytopeLatticeEquivOrderHom P k).symm f : P → ℤ) i = ((f i : ℕ) : ℤ) := rfl

/-- For a finite preorder `P`, the lattice point set `Order.orderPolytopeLatticeSet P k` is
finite. -/
theorem finite_orderPolytopeLatticeSet [Finite P] (k : ℕ) :
    Finite (orderPolytopeLatticeSet P k) := by
  have : Finite (P →o Fin (k + 1)) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  exact Finite.of_equiv (P →o Fin (k + 1)) (orderPolytopeLatticeEquivOrderHom P k).symm

/-- The lattice-point count of the `k`-th dilation of `Order.orderPolytope P` equals the
cardinality of `P →o Fin (k + 1)`. -/
theorem orderPolytopeLatticeCount_eq_card_orderHom (k : ℕ) :
    orderPolytopeLatticeCount P k = Nat.card (P →o Fin (k + 1)) :=
  Nat.card_congr (orderPolytopeLatticeEquivOrderHom P k)

end LatticePointsPreorder

/-! ### Poset width -/

section PosetWidth

variable (P : Type*) [Preorder P] [Fintype P]

/-- The finset of all antichains in a finite preorder `P`. -/
noncomputable def antichainFinset : Finset (Finset P) := by
  classical
  exact Finset.univ.filter fun A : Finset P ↦ IsAntichain (· ≤ ·) (A : Set P)

variable {P} in
@[simp, grind =] lemma mem_antichainFinset {A : Finset P} :
    A ∈ antichainFinset P ↔ IsAntichain (· ≤ ·) (A : Set P) := by
  classical
  simp [antichainFinset]

/-- The empty finset is always an antichain in `P`. -/
lemma empty_mem_antichainFinset : (∅ : Finset P) ∈ antichainFinset P :=
  mem_antichainFinset.mpr (by simp)

/-- The finset of all antichains in `P` is nonempty. -/
lemma antichainFinset_nonempty : (antichainFinset P).Nonempty :=
  ⟨∅, empty_mem_antichainFinset P⟩

/-- The width of a finite preorder `P`: the maximum cardinality of an antichain in `P`. -/
noncomputable def posetWidth : ℕ :=
  (antichainFinset P).sup Finset.card

/-- Definitional characterization of `Order.posetWidth`. -/
theorem posetWidth_def : posetWidth P = (antichainFinset P).sup Finset.card := rfl

variable {P} in
/-- Every antichain in `P` has cardinality at most `Order.posetWidth P`. -/
theorem card_le_posetWidth_of_isAntichain {A : Finset P}
    (hA : IsAntichain (· ≤ ·) (A : Set P)) : A.card ≤ posetWidth P :=
  Finset.le_sup (f := Finset.card) (mem_antichainFinset.mpr hA)

/-- There exists an antichain in `P` whose cardinality attains `Order.posetWidth P`. -/
theorem exists_isAntichain_card_eq_posetWidth :
    ∃ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) ∧ A.card = posetWidth P := by
  obtain ⟨A, hA, hcard⟩ := Finset.exists_mem_eq_sup (antichainFinset P)
    (antichainFinset_nonempty P) Finset.card
  exact ⟨A, mem_antichainFinset.mp hA, hcard.symm⟩

variable {P} in
/-- `Order.posetWidth P ≤ w` if and only if every antichain in `P` has cardinality at most `w`. -/
theorem posetWidth_le_iff {w : ℕ} :
    posetWidth P ≤ w ↔ ∀ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) → A.card ≤ w := by
  rw [posetWidth_def, Finset.sup_le_iff]
  simp_rw [mem_antichainFinset]

variable {P} in
/-- Bridge between `Order.posetWidth P ≤ w` and `Order.HasBoundedAntichainWidth P w`. -/
theorem posetWidth_le_iff_hasBoundedAntichainWidth {w : ℕ} :
    posetWidth P ≤ w ↔ HasBoundedAntichainWidth P w :=
  posetWidth_le_iff.trans (hasBoundedAntichainWidth_iff P w).symm

/-- The width of a finite preorder `P` is at most `Fintype.card P`. -/
theorem posetWidth_le_card : posetWidth P ≤ Fintype.card P :=
  posetWidth_le_iff.mpr fun A _ ↦ Finset.card_le_univ A

/-- A finite preorder has width `0` if and only if it is empty. -/
theorem posetWidth_eq_zero_iff : posetWidth P = 0 ↔ IsEmpty P := by
  constructor
  · intro h0
    refine ⟨fun x ↦ ?_⟩
    have h1 : ({x} : Finset P).card ≤ posetWidth P :=
      card_le_posetWidth_of_isAntichain (by simp)
    simp [h0] at h1
  · intro hempty
    have hle := posetWidth_le_card P
    rw [Fintype.card_eq_zero] at hle
    exact Nat.eq_zero_of_le_zero hle

/-- Every nonempty finite preorder has positive width. -/
theorem posetWidth_pos [Nonempty P] : 0 < posetWidth P := by
  have hne : posetWidth P ≠ 0 := mt (posetWidth_eq_zero_iff P).mp (not_isEmpty_of_nonempty P)
  omega

/-- Every finite linear order has width at most `1`. -/
theorem posetWidth_le_one_of_linearOrder (Q : Type*) [LinearOrder Q] [Fintype Q] :
    posetWidth Q ≤ 1 := by
  refine posetWidth_le_iff.mpr fun A hA ↦ Finset.card_le_one.mpr fun x hx y hy ↦ ?_
  by_contra hne
  exact (le_total x y).elim (hA hx hy hne) (hA hy hx (Ne.symm hne))

private lemma card_filter_le_one_of_isAntichain_isChain {Q : Type*} [Preorder Q]
    {A : Finset Q} {C : Set Q} [DecidablePred (· ∈ C)]
    (hA : IsAntichain (· ≤ ·) (A : Set Q)) (hC : IsChain (· ≤ ·) C) :
    (A.filter (· ∈ C)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
  have hx' := Finset.mem_filter.mp hx
  have hy' := Finset.mem_filter.mp hy
  by_contra hne
  exact (hC hx'.2 hy'.2 hne).elim (hA hx'.1 hy'.1 hne) (hA hy'.1 hx'.1 (Ne.symm hne))

variable {P} in
/-- If a finite preorder `P` is covered by two chains, its width is at most `2`. -/
theorem posetWidth_le_two_of_union_two_chains {C₁ C₂ : Set P}
    (hC₁ : IsChain (· ≤ ·) C₁) (hC₂ : IsChain (· ≤ ·) C₂) (hcov : C₁ ∪ C₂ = Set.univ) :
    posetWidth P ≤ 2 := by
  classical
  refine posetWidth_le_iff.mpr fun A hA ↦ ?_
  have hsub : A ⊆ A.filter (· ∈ C₁) ∪ A.filter (· ∈ C₂) := by
    intro x hx
    rcases (Set.eq_univ_iff_forall.mp hcov x) with hx₁ | hx₂
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hx₁⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hx₂⟩)
  have h1 := card_filter_le_one_of_isAntichain_isChain hA hC₁
  have h2 := card_filter_le_one_of_isAntichain_isChain hA hC₂
  calc
    A.card ≤ (A.filter (· ∈ C₁) ∪ A.filter (· ∈ C₂)).card := Finset.card_le_card hsub
    _ ≤ (A.filter (· ∈ C₁)).card + (A.filter (· ∈ C₂)).card := Finset.card_union_le _ _
    _ ≤ 1 + 1 := add_le_add h1 h2
    _ = 2 := rfl

private lemma posetWidth_le_of_orderIso {Q₁ Q₂ : Type*} [Preorder Q₁] [Fintype Q₁]
    [Preorder Q₂] [Fintype Q₂] (e : Q₁ ≃o Q₂) : posetWidth Q₁ ≤ posetWidth Q₂ := by
  refine posetWidth_le_iff.mpr fun A hA ↦ ?_
  let B : Finset Q₂ := A.map e.toEquiv.toEmbedding
  have hB : IsAntichain (· ≤ ·) (B : Set Q₂) := by
    rintro x hx y hy hne hle
    rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h ↦ hne (congrArg e h)
    exact hA ha hb hab (e.map_rel_iff.mp hle)
  have hcard : B.card = A.card := Finset.card_map _
  exact hcard ▸ card_le_posetWidth_of_isAntichain hB

/-- Order-isomorphic finite preorders have equal poset width. -/
theorem posetWidth_eq_of_orderIso {Q₁ Q₂ : Type*} [Preorder Q₁] [Fintype Q₁]
    [Preorder Q₂] [Fintype Q₂] (e : Q₁ ≃o Q₂) : posetWidth Q₁ = posetWidth Q₂ :=
  le_antisymm (posetWidth_le_of_orderIso e) (posetWidth_le_of_orderIso e.symm)

/-- Concrete witness: the nontrivial chain `Fin 2` has poset width `1`. -/
theorem posetWidth_fin_two : posetWidth (Fin 2) = 1 :=
  le_antisymm (posetWidth_le_one_of_linearOrder (Fin 2)) (posetWidth_pos (Fin 2))

/-- Concrete witness: the nontrivial Boolean lattice `Bool × Bool` has poset width `2`. -/
theorem posetWidth_bool_prod_bool : posetWidth (Bool × Bool) = 2 := by
  refine le_antisymm ?_ ?_
  · have hchain : ∀ c : Bool, IsChain (· ≤ ·) {p : Bool × Bool | p.1 = c} := by
      rintro c ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ _
      simp only [Set.mem_ofPred_eq] at h₁ h₂
      subst h₁; subst h₂
      exact (le_total b₁ b₂).imp (fun hb ↦ ⟨le_rfl, hb⟩) (fun hb ↦ ⟨le_rfl, hb⟩)
    refine posetWidth_le_two_of_union_two_chains (hchain false) (hchain true) ?_
    ext ⟨a, b⟩
    cases a <;> simp
  · let A : Finset (Bool × Bool) := {(true, false), (false, true)}
    have hA : IsAntichain (· ≤ ·) (A : Set (Bool × Bool)) := by
      intro x hx y hy hne hle
      simp only [A, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hne rfl
      · exact absurd hle.1 (by decide)
      · exact absurd hle.2 (by decide)
      · exact hne rfl
    have hcard : A.card = 2 := by decide
    exact hcard ▸ card_le_posetWidth_of_isAntichain hA

end PosetWidth

end Order
