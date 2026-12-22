module

public import PaperLib.Algebra.VectorLattice.ExtensiveQuantity
public import PaperLib.Algebra.VectorLattice.OrderBounded
public import PaperLib.Algebra.VectorLattice.RieszDecomposition

import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice

/-!
# The Riesz–Kantorovich Theorem and Minimal Jordan Decomposition

For a lattice-ordered `K`-vector space `E` and a Dedekind-complete lattice-ordered `K`-vector space
`F` over a linearly ordered field `K`, this module
(`PaperLib.Algebra.VectorLattice.KantorovichLattice`) constructs the Riesz–Kantorovich
vector-lattice and Dedekind-complete lattice structures on `PaperLib.OrderBoundedLinearMap K E F`,
proves the explicit Kantorovich supremum/infimum evaluation formulas for `T⁺`, `T⁻`, `|T|`,
`S ⊔ T`, `S ⊓ T`, and upward-directed suprema, establishes modulus domination `|T x| ≤ |T| |x|`,
proves the equivalence between order-boundedness and regularity together with minimality of the
Jordan decomposition `T = T⁺ - T⁻`, and computes the Kantorovich positive part, negative part,
modulus, and total variation of finitely supported extensive quantities
`PaperLib.Finsupp.toOrderBoundedExtensive w` without `DecidableEq` assumptions.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.OrderBoundedLinearMap.kantorovichPartialOrder`,
  `PaperLib.OrderBoundedLinearMap.toPositiveLinearMap`,
  `PaperLib.OrderBoundedLinearMap.extendConeMap`,
  `PaperLib.OrderBoundedLinearMap.kantorovichPosOp`,
  `PaperLib.OrderBoundedLinearMap.kantorovichLattice`,
  `PaperLib.OrderBoundedLinearMap.kantorovichSupSet`,
  `PaperLib.OrderBoundedLinearMap.kantorovichInfSet`,
  `PaperLib.OrderBoundedLinearMap.kantorovichConditionallyCompleteLattice`: Riesz–Kantorovich
  vector-lattice and Dedekind-complete lattice structures on `PaperLib.OrderBoundedLinearMap K E F`.
- `PaperLib.Finsupp.toOrderBoundedExtensive`: canonical embedding of finitely supported weights into
  order-bounded extensive quantities.

## Main results

- `PaperLib.OrderBoundedLinearMap.isLUB_posPart_apply`,
  `PaperLib.OrderBoundedLinearMap.posPart_apply_of_nonneg`,
  `PaperLib.OrderBoundedLinearMap.isLUB_negPart_apply`,
  `PaperLib.OrderBoundedLinearMap.negPart_apply_of_nonneg`,
  `PaperLib.OrderBoundedLinearMap.abs_apply_eq_add`,
  `PaperLib.OrderBoundedLinearMap.isLUB_abs_apply`,
  `PaperLib.OrderBoundedLinearMap.abs_apply_of_nonneg`,
  `PaperLib.OrderBoundedLinearMap.isLUB_sup_apply`,
  `PaperLib.OrderBoundedLinearMap.sup_apply_of_nonneg`,
  `PaperLib.OrderBoundedLinearMap.isGLB_inf_apply`,
  `PaperLib.OrderBoundedLinearMap.inf_apply_of_nonneg`,
  `PaperLib.OrderBoundedLinearMap.abs_apply_le_abs_abs`: Kantorovich evaluation formulas and
  modulus domination.
- `PaperLib.LinearMap.isOrderBounded_iff_isRegular`,
  `PaperLib.OrderBoundedLinearMap.posPart_sub_negPart_eq`,
  `PaperLib.OrderBoundedLinearMap.posPart_inf_negPart_eq`,
  `PaperLib.OrderBoundedLinearMap.posPart_le_of_eq_sub`,
  `PaperLib.OrderBoundedLinearMap.negPart_le_of_eq_sub`,
  `PaperLib.OrderBoundedLinearMap.isLUB_csSup_apply_directed`,
  `PaperLib.OrderBoundedLinearMap.csSup_apply_of_directed`: regularity equivalence, minimal Jordan
  decomposition, and upward-directed supremum evaluation.
- `PaperLib.Finsupp.posPart_toOrderBoundedExtensive`,
  `PaperLib.Finsupp.negPart_toOrderBoundedExtensive`,
  `PaperLib.Finsupp.abs_toOrderBoundedExtensive`,
  `PaperLib.Finsupp.abs_toOrderBoundedExtensive_apply_one`,
  `PaperLib.Finsupp.abs_toOrderBoundedExtensive_apply_one_eq_sum_support`: Kantorovich calculus
  and total variation on finitely supported extensive quantities.

## References

- Charalambos D. Aliprantis and Owen Burkinshaw, *Positive Operators*, Springer Netherlands, 2006,
  DOI: 10.1007/978-1-4020-5008-4, ISBN: 9781402050077.
- Peter Meyer-Nieberg, *Banach Lattices*, Universitext, Springer Berlin Heidelberg, 1991,
  DOI: 10.1007/978-3-642-76724-1, ISBN: 9783540542018.
- Garrett Birkhoff, *Lattice-Ordered groups*, Ann. of Math. (2) **43** (1942), 298–331,
  DOI: 10.2307/1968871.
-/

public section

namespace PaperLib

open scoped Pointwise

/-! ### The Riesz–Kantorovich Theorem and Minimal Jordan Decomposition -/

namespace OrderBoundedLinearMap
section PartialOrderCone
variable {R E F : Type*} [Semiring R] [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module R E] [AddCommGroup F] [PartialOrder F] [IsOrderedAddMonoid F] [Module R F]

/-- Positive-operator partial order `S ≤ T ↔ ∀ ⦃x : E⦄, 0 ≤ x → S x ≤ T x` on `𝓛_b(E, F)`. -/
@[expose, instance_reducible]
def kantorovichPartialOrder : PartialOrder (OrderBoundedLinearMap R E F) where
  le S T := ∀ ⦃x : E⦄, 0 ≤ x → S x ≤ T x; le_refl _ _ _ := le_rfl
  le_trans _ _ _ h1 h2 _ hx := (h1 hx).trans (h2 hx)
  le_antisymm S T h1 h2 := ext fun x ↦ by
    have hp : S x⁺ = T x⁺ := le_antisymm (h1 (posPart_nonneg x)) (h2 (posPart_nonneg x))
    have hn : S x⁻ = T x⁻ := le_antisymm (h1 (negPart_nonneg x)) (h2 (negPart_nonneg x))
    rw [← posPart_sub_negPart x, map_sub, map_sub, hp, hn]

/-- Canonical positive-operator `PartialOrder` instance on `OrderBoundedLinearMap R E F`. -/
instance instPartialOrder : PartialOrder (OrderBoundedLinearMap R E F) := kantorovichPartialOrder

omit [IsOrderedAddMonoid F] in
/-- Positive-operator order characterization on `OrderBoundedLinearMap`. -/
@[grind =] lemma le_iff {S T : OrderBoundedLinearMap R E F} :
    S ≤ T ↔ ∀ ⦃x : E⦄, 0 ≤ x → S x ≤ T x := Iff.rfl

omit [IsOrderedAddMonoid F] in
/-- Nonnegativity characterization `0 ≤ T` on `OrderBoundedLinearMap`. -/
@[grind =] lemma nonneg_iff {T : OrderBoundedLinearMap R E F} :
    0 ≤ T ↔ ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T x := by simp only [le_iff, zero_apply]

/-- Reinterpret a nonnegative `OrderBoundedLinearMap` (`0 ≤ T`) as a bundled `PositiveLinearMap`. -/
@[expose] def toPositiveLinearMap (T : OrderBoundedLinearMap R E F) (hT : 0 ≤ T) : E →ₚ[R] F :=
  _root_.PositiveLinearMap.mk₀ T.toLinearMap fun _ hx ↦ hT hx

/-- Definitional unfolding of `OrderBoundedLinearMap.toPositiveLinearMap`. -/
lemma toPositiveLinearMap_def (T : OrderBoundedLinearMap R E F) (hT : 0 ≤ T) :
    T.toPositiveLinearMap hT = _root_.PositiveLinearMap.mk₀ T.toLinearMap fun _ hx ↦ hT hx := rfl

/-- Evaluating `T.toPositiveLinearMap hT` at `x` returns `T x`. -/
@[simp, grind =] lemma toPositiveLinearMap_apply (T : OrderBoundedLinearMap R E F) (hT : 0 ≤ T)
    (x : E) : T.toPositiveLinearMap hT x = T x := rfl

/-- The underlying linear map of `T.toPositiveLinearMap hT` is `T.toLinearMap`. -/
@[simp, grind =] lemma toLinearMap_toPositiveLinearMap (T : OrderBoundedLinearMap R E F)
    (hT : 0 ≤ T) : (T.toPositiveLinearMap hT).toLinearMap = T.toLinearMap := rfl

omit [IsOrderedAddMonoid F] in
/-- Every `PositiveLinearMap` embeds as a nonnegative element of `OrderBoundedLinearMap R E F`. -/
@[simp] theorem ofPositiveLinearMap_nonneg (T : E →ₚ[R] F) : 0 ≤ ofPositiveLinearMap T :=
  fun _ hx ↦ T.map_nonneg hx

/-- Every nonnegative `OrderBoundedLinearMap` (`0 ≤ T`) is monotone on `E`. -/
theorem monotone_of_nonneg {T : OrderBoundedLinearMap R E F} (hT : 0 ≤ T) : Monotone T :=
  OrderHomClass.mono (T.toPositiveLinearMap hT)

/-- Translation-invariant ordered additive monoid structure on `OrderBoundedLinearMap R E F`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid (OrderBoundedLinearMap R E F) where
  add_le_add_left _ _ h C _ hx := add_le_add_left (h hx) (C _)
end PartialOrderCone

section ConeExtension
variable {K E F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module K E] [PosSMulMono K E]
  [AddCommGroup F] [PartialOrder F] [IsOrderedAddMonoid F] [Module K F]

/-- Extend an additive, positively homogeneous map `τ : E → F` on `E⁺` to `E →ₚ[K] F`. -/
@[expose] noncomputable def extendConeMap (τ : E → F) (h0 : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ τ x)
    (hadd : ∀ ⦃x y : E⦄, 0 ≤ x → 0 ≤ y → τ (x + y) = τ x + τ y)
    (hsmul : ∀ ⦃c : K⦄, 0 ≤ c → ∀ ⦃x : E⦄, 0 ≤ x → τ (c • x) = c • τ x) : E →ₚ[K] F := by
  have hzero : τ 0 = 0 := by simpa using hsmul (le_refl (0 : K)) (le_refl (0 : E))
  have hdiff : ∀ ⦃u v : E⦄, 0 ≤ u → 0 ≤ v → τ (u - v)⁺ - τ (u - v)⁻ = τ u - τ v := fun u v hu hv ↦
    sub_eq_sub_iff_add_eq_add.mpr <| by
      have h1 := sub_eq_iff_eq_add.mp (posPart_sub_negPart (u - v))
      have hτ := congr_arg τ (show (u - v)⁺ + v = u + (u - v)⁻ by rw [h1]; abel)
      rwa [hadd (posPart_nonneg _) hv, hadd hu (negPart_nonneg _)] at hτ
  refine _root_.PositiveLinearMap.mk₀
    { toFun := fun x ↦ τ x⁺ - τ x⁻
      map_add' := fun x y ↦ by
        have hxy : x + y = (x⁺ + y⁺) - (x⁻ + y⁻) := by
          conv_lhs => rw [← posPart_sub_negPart x, ← posPart_sub_negPart y]
          abel
        rw [hxy, hdiff (add_nonneg (posPart_nonneg x) (posPart_nonneg y))
            (add_nonneg (negPart_nonneg x) (negPart_nonneg y)),
          hadd (posPart_nonneg x) (posPart_nonneg y),
          hadd (negPart_nonneg x) (negPart_nonneg y)]; abel
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply]; rcases le_total 0 c with hc | hc
        · rw [show c • x = c • x⁺ - c • x⁻ by rw [← smul_sub, posPart_sub_negPart],
            hdiff (smul_nonneg hc (posPart_nonneg x)) (smul_nonneg hc (negPart_nonneg x)),
            hsmul hc (posPart_nonneg x), hsmul hc (negPart_nonneg x), smul_sub]
        · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
          rw [show c • x = (-c) • x⁻ - (-c) • x⁺ by
              conv_lhs => rw [← posPart_sub_negPart x]
              rw [smul_sub, neg_smul, neg_smul, sub_neg_eq_add, sub_eq_add_neg, add_comm],
            hdiff (smul_nonneg hnc (negPart_nonneg x)) (smul_nonneg hnc (posPart_nonneg x)),
            hsmul hnc (negPart_nonneg x), hsmul hnc (posPart_nonneg x)]
          simp [neg_smul, sub_eq_add_neg, add_comm] }
    (fun x hx ↦ by
      change 0 ≤ τ x⁺ - τ x⁻
      rw [posPart_eq_self.mpr hx, negPart_eq_zero.mpr hx, hzero, sub_zero]; exact h0 hx)

/-- On nonnegative elements `0 ≤ x`, `OrderBoundedLinearMap.extendConeMap` agrees with `τ`. -/
lemma extendConeMap_apply_of_nonneg (τ : E → F) (h0 : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ τ x)
    (hadd : ∀ ⦃x y : E⦄, 0 ≤ x → 0 ≤ y → τ (x + y) = τ x + τ y)
    (hsmul : ∀ ⦃c : K⦄, 0 ≤ c → ∀ ⦃x : E⦄, 0 ≤ x → τ (c • x) = c • τ x)
    {x : E} (hx : 0 ≤ x) : extendConeMap τ h0 hadd hsmul x = τ x := by
  have hzero : τ 0 = 0 := by simpa using hsmul (le_refl (0 : K)) (le_refl (0 : E))
  change τ x⁺ - τ x⁻ = τ x; rw [posPart_eq_self.mpr hx, negPart_eq_zero.mpr hx, hzero, sub_zero]
end ConeExtension

section Kantorovich
variable {K E F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module K E] [PosSMulMono K E]
  [AddCommGroup F] [ConditionallyCompleteLattice F] [IsOrderedAddMonoid F]
  [Module K F] [PosSMulMono K F]

/-- Nonnegative `K`-scalar monotonicity on `OrderBoundedLinearMap K E F`. -/
instance instPosSMulMono : PosSMulMono K (OrderBoundedLinearMap K E F) where
  smul_le_smul_of_nonneg_left _ hc _ _ hST _ hx := smul_le_smul_of_nonneg_left (hST hx) hc

omit [LinearOrder K] [IsStrictOrderedRing K] [IsOrderedAddMonoid E] [PosSMulMono K E]
  [IsOrderedAddMonoid F] [PosSMulMono K F] in
/-- For `0 ≤ x`, the image `T '' Set.Icc 0 x` is nonempty (containing `T 0`). -/
lemma nonempty_Icc0 (T : OrderBoundedLinearMap K E F) {x : E} (hx : 0 ≤ x) :
    (T '' Set.Icc 0 x).Nonempty := ⟨T 0, 0, ⟨le_rfl, hx⟩, rfl⟩

omit [LinearOrder K] [IsStrictOrderedRing K] [IsOrderedAddMonoid E] [PosSMulMono K E]
  [IsOrderedAddMonoid F] [PosSMulMono K F] in
/-- For `0 ≤ x`, the image `T '' Set.Icc 0 x` of an order-bounded linear map is bounded above. -/
lemma bddAbove_Icc0 (T : OrderBoundedLinearMap K E F) {x : E} (hx : 0 ≤ x) :
    BddAbove (T '' Set.Icc 0 x) := T.isOrderBounded'.bddAbove_image_Icc hx

/-- Kantorovich positive-part operator `T ⊔ 0` constructed by extending `x ↦ sSup (T '' [0, x])`. -/
@[expose] noncomputable def kantorovichPosOp (T : OrderBoundedLinearMap K E F) :
    OrderBoundedLinearMap K E F :=
  ofPositiveLinearMap <| extendConeMap (K := K) (fun x ↦ sSup (T '' Set.Icc 0 x))
    (fun _ hx ↦ by
      simpa only [map_zero] using le_csSup (bddAbove_Icc0 T hx) ⟨0, ⟨le_rfl, hx⟩, rfl⟩)
    (fun x₁ x₂ hx₁ hx₂ ↦ by
      rw [show T '' Set.Icc 0 (x₁ + x₂) = (T '' Set.Icc 0 x₁) + (T '' Set.Icc 0 x₂) by
        rw [HasRieszDecomposition.Icc_zero_add hx₁ hx₂]; ext w
        simp only [Set.mem_image, Set.mem_add]
        exact ⟨by rintro ⟨_, ⟨y₁, hy₁, y₂, hy₂, rfl⟩, rfl⟩
                  exact ⟨T y₁, ⟨y₁, hy₁, rfl⟩, T y₂, ⟨y₂, hy₂, rfl⟩, (map_add T y₁ y₂).symm⟩,
               by rintro ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, rfl⟩
                  exact ⟨y₁ + y₂, ⟨y₁, hy₁, y₂, hy₂, rfl⟩, map_add T y₁ y₂⟩⟩]
      exact csSup_add (nonempty_Icc0 T hx₁) (bddAbove_Icc0 T hx₁)
        (nonempty_Icc0 T hx₂) (bddAbove_Icc0 T hx₂))
    (fun c hc x hx ↦ by
      rcases hc.eq_or_lt with rfl | hc_pos
      · simp
      · rw [show T '' Set.Icc 0 (c • x) = c • (T '' Set.Icc 0 x) by
          ext w; simp only [Set.mem_image, Set.mem_Icc, Set.mem_smul_set]; refine ⟨?_, ?_⟩
          · rintro ⟨y, ⟨hy0, hycx⟩, rfl⟩
            have hz : c⁻¹ • y ≤ x := by
              simpa [hc_pos.ne'] using smul_le_smul_of_nonneg_left hycx (inv_nonneg.mpr hc_pos.le)
            exact ⟨T (c⁻¹ • y), ⟨c⁻¹ • y, ⟨smul_nonneg (inv_nonneg.mpr hc_pos.le) hy0, hz⟩, rfl⟩,
              by rw [← map_smul, smul_inv_smul₀ hc_pos.ne']⟩
          · rintro ⟨_, ⟨z, ⟨hz0, hzx⟩, rfl⟩, rfl⟩
            exact ⟨c • z, ⟨smul_nonneg hc_pos.le hz0, smul_le_smul_of_nonneg_left hzx hc_pos.le⟩,
              map_smul T c z⟩]
        exact ((OrderIso.smulRight hc_pos).map_csSup'
          (nonempty_Icc0 T hx) (bddAbove_Icc0 T hx)).symm)

/-- On nonnegative elements `0 ≤ x`, `kantorovichPosOp T x` equals `sSup (T '' Set.Icc 0 x)`. -/
lemma kantorovichPosOp_apply_nonneg (T : OrderBoundedLinearMap K E F) {x : E} (hx : 0 ≤ x) :
    kantorovichPosOp T x = sSup (T '' Set.Icc 0 x) := by
  rw [kantorovichPosOp, ofPositiveLinearMap_apply]; exact extendConeMap_apply_of_nonneg _ _ _ _ hx

/-- `kantorovichPosOp T` is nonnegative (`0 ≤ kantorovichPosOp T`). -/
lemma zero_le_kantorovichPosOp (T : OrderBoundedLinearMap K E F) : 0 ≤ kantorovichPosOp T :=
  ofPositiveLinearMap_nonneg _

/-- `kantorovichPosOp T` dominates `T` (`T ≤ kantorovichPosOp T`). -/
lemma self_le_kantorovichPosOp (T : OrderBoundedLinearMap K E F) : T ≤ kantorovichPosOp T :=
  fun _ hx ↦ (kantorovichPosOp_apply_nonneg T hx).symm ▸
    le_csSup (bddAbove_Icc0 T hx) (Set.mem_image_of_mem T ⟨hx, le_rfl⟩)

/-- Universal least-upper-bound property of `kantorovichPosOp T` above `T` and `0`. -/
lemma kantorovichPosOp_le (T U : OrderBoundedLinearMap K E F) (hTU : T ≤ U) (h0U : 0 ≤ U) :
    kantorovichPosOp T ≤ U := fun _ hx ↦ (kantorovichPosOp_apply_nonneg T hx).symm ▸
  csSup_le (nonempty_Icc0 T hx) (by
    rintro _ ⟨y, ⟨hy0, hyx⟩, rfl⟩; exact (hTU hy0).trans (monotone_of_nonneg h0U hyx))

/-- Explicit Riesz–Kantorovich lattice witness on `OrderBoundedLinearMap K E F`. -/
@[expose, instance_reducible]
noncomputable def kantorovichLattice : Lattice (OrderBoundedLinearMap K E F) where
  sup S T := S + kantorovichPosOp (T - S)
  le_sup_left S T := by
    simpa only [add_zero] using add_le_add_right (zero_le_kantorovichPosOp (T - S)) S
  le_sup_right S T := (add_sub_cancel S T).symm.le.trans
    (add_le_add_right (self_le_kantorovichPosOp (T - S)) S)
  sup_le S T U hSU hTU := le_sub_iff_add_le'.mp <|
    kantorovichPosOp_le (T - S) (U - S) (sub_le_sub_right hTU S) (sub_nonneg.mpr hSU)
  inf S T := -(-S + kantorovichPosOp (-T - -S))
  inf_le_left S T := neg_le.mpr <| by
    simpa only [add_zero] using add_le_add_right (zero_le_kantorovichPosOp (-T - -S)) (-S)
  inf_le_right S T := neg_le.mpr <| (add_sub_cancel (-S) (-T)).symm.le.trans
    (add_le_add_right (self_le_kantorovichPosOp (-T - -S)) (-S))
  le_inf U S T hUS hUT := le_neg.mpr <| le_sub_iff_add_le'.mp <|
    kantorovichPosOp_le (-T - -S) (-U - -S)
      (sub_le_sub_right (neg_le_neg hUT) (-S)) (sub_nonneg.mpr (neg_le_neg hUS))

/-- Canonical Riesz–Kantorovich `Lattice` instance on `OrderBoundedLinearMap K E F`. -/
noncomputable instance instLattice : Lattice (OrderBoundedLinearMap K E F) := kantorovichLattice

/-- Least-upper-bound characterization of `T⁺ x` over `T '' Set.Icc 0 x` for `0 ≤ x`. -/
theorem isLUB_posPart_apply (T : OrderBoundedLinearMap K E F) {x : E} (hx : 0 ≤ x) :
    IsLUB (T '' Set.Icc 0 x) (T⁺ x) := by
  have heq : T⁺ = kantorovichPosOp T :=
    le_antisymm (sup_le (self_le_kantorovichPosOp T) (zero_le_kantorovichPosOp T))
      (kantorovichPosOp_le T T⁺ (le_posPart T) (posPart_nonneg T))
  rw [heq, kantorovichPosOp_apply_nonneg T hx]
  exact isLUB_csSup (nonempty_Icc0 T hx) (bddAbove_Icc0 T hx)

/-- **Kantorovich positive-part formula**: for `0 ≤ x` in `E`, `T⁺ x = sSup (T '' Set.Icc 0 x)`. -/
theorem posPart_apply_of_nonneg (T : OrderBoundedLinearMap K E F) {x : E} (hx : 0 ≤ x) :
    T⁺ x = sSup (T '' Set.Icc 0 x) :=
  (isLUB_posPart_apply T hx).sSup_eq.symm

/-- Least-upper-bound characterization of `T⁻ x` over `(fun y ↦ -T y) '' Set.Icc 0 x` for
`0 ≤ x`. -/
theorem isLUB_negPart_apply (T : OrderBoundedLinearMap K E F) {x : E} (hx : 0 ≤ x) :
    IsLUB ((fun y ↦ -T y) '' Set.Icc 0 x) (T⁻ x) := by
  rw [← posPart_neg]; exact isLUB_posPart_apply (-T) hx

/-- **Kantorovich negative-part formula**: `T⁻ x = sSup ((fun y ↦ -T y) '' Set.Icc 0 x)`. -/
theorem negPart_apply_of_nonneg (T : OrderBoundedLinearMap K E F) {x : E} (hx : 0 ≤ x) :
    T⁻ x = sSup ((fun y ↦ -T y) '' Set.Icc 0 x) := by
  rw [← posPart_neg, posPart_apply_of_nonneg (-T) hx]; rfl

/-- Pointwise decomposition `|T| x = T⁺ x + T⁻ x` for every `x : E`. -/
theorem abs_apply_eq_add (T : OrderBoundedLinearMap K E F) (x : E) : |T| x = T⁺ x + T⁻ x := by
  rw [← posPart_add_negPart T, add_apply]

/-- Least-upper-bound characterization of `|T| x` over `{|T y| | |y| ≤ x}` for `0 ≤ x`. -/
theorem isLUB_abs_apply (T : OrderBoundedLinearMap K E F) {x : E} (hx : 0 ≤ x) :
    IsLUB ((fun y ↦ |T y|) '' {y : E | |y| ≤ x}) (|T| x) := by
  rw [abs_apply_eq_add]; refine ⟨?_, fun c hc ↦ ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hyp : y⁺ ∈ Set.Icc 0 x :=
      ⟨posPart_nonneg y, (sup_le (le_abs_self y) (abs_nonneg y)).trans hy⟩
    have hyn : y⁻ ∈ Set.Icc 0 x :=
      ⟨negPart_nonneg y, (sup_le (neg_le_abs y) (abs_nonneg y)).trans hy⟩
    exact sup_le
      ((show T y = T y⁺ + (-T) y⁻ by
          conv_lhs => rw [← posPart_sub_negPart y]
          rw [map_sub, neg_apply, sub_eq_add_neg]).trans_le
        (add_le_add ((isLUB_posPart_apply T hx).1 ⟨y⁺, hyp, rfl⟩)
          ((isLUB_negPart_apply T hx).1 ⟨y⁻, hyn, rfl⟩)))
      ((show -T y = T y⁻ + (-T) y⁺ by
          conv_lhs => rw [← posPart_sub_negPart y]
          rw [map_sub, neg_sub, neg_apply, sub_eq_add_neg]).trans_le
        (add_le_add ((isLUB_posPart_apply T hx).1 ⟨y⁻, hyn, rfl⟩)
          ((isLUB_negPart_apply T hx).1 ⟨y⁺, hyp, rfl⟩)))
  · rw [posPart_apply_of_nonneg T hx, negPart_apply_of_nonneg T hx, ← le_sub_iff_add_le]
    refine csSup_le (nonempty_Icc0 T hx) ?_; rintro _ ⟨u, ⟨hu0, hux⟩, rfl⟩
    rw [le_sub_iff_add_le', ← le_sub_iff_add_le]
    refine csSup_le (nonempty_Icc0 (-T) hx) ?_; rintro _ ⟨v, ⟨hv0, hvx⟩, rfl⟩
    exact le_sub_iff_add_le'.mpr <|
      (show T u + (-T) v = T (u - v) by rw [map_sub, neg_apply, sub_eq_add_neg]).trans_le <|
        (le_abs_self _).trans <| hc ⟨u - v, sup_le ((sub_le_self u hv0).trans hux)
          ((neg_sub u v).trans_le ((sub_le_self v hu0).trans hvx)), rfl⟩

/-- **Kantorovich modulus formula**: `|T| x = sSup ((fun y ↦ |T y|) '' {y : E | |y| ≤ x})`. -/
theorem abs_apply_of_nonneg (T : OrderBoundedLinearMap K E F) {x : E} (hx : 0 ≤ x) :
    |T| x = sSup ((fun y ↦ |T y|) '' {y : E | |y| ≤ x}) :=
  (isLUB_abs_apply T hx).sSup_eq.symm

/-- Least-upper-bound characterization of `(S ⊔ T) x` over additive decompositions `y + z = x`
(`0 ≤ y, z`). -/
theorem isLUB_sup_apply (S T : OrderBoundedLinearMap K E F) {x : E} (hx : 0 ≤ x) :
    IsLUB {w : F | ∃ y z : E, 0 ≤ y ∧ 0 ≤ z ∧ y + z = x ∧ S y + T z = w} ((S ⊔ T) x) := by
  rw [show (S ⊔ T) x = S x + (T - S)⁺ x by rw [sup_comm, sup_eq_add_posPart_sub, add_apply],
      show {w : F | ∃ y z : E, 0 ≤ y ∧ 0 ≤ z ∧ y + z = x ∧ S y + T z = w} =
        (OrderIso.addLeft (S x)) '' ((T - S) '' Set.Icc 0 x) by
        ext w; simp only [Set.mem_ofPred_eq, Set.mem_image, OrderIso.addLeft_apply]; refine ⟨?_, ?_⟩
        · rintro ⟨y, z, hy0, hz0, hyz, rfl⟩
          exact ⟨(T - S) z, ⟨z, ⟨hz0, hyz ▸ le_add_of_nonneg_left hy0⟩, rfl⟩,
            by rw [← hyz, map_add, sub_apply]; abel⟩
        · rintro ⟨_, ⟨z, ⟨hz0, hzx⟩, rfl⟩, rfl⟩
          exact ⟨x - z, z, sub_nonneg.mpr hzx, hz0, sub_add_cancel x z,
            by rw [map_sub, sub_apply]; abel⟩]
  exact (OrderIso.addLeft (S x)).isLUB_image'.mpr (isLUB_posPart_apply (T - S) hx)

/-- **Kantorovich binary-join formula**: for `0 ≤ x` in `E`,
`(S ⊔ T) x = sSup {w : F | ∃ y z : E, 0 ≤ y ∧ 0 ≤ z ∧ y + z = x ∧ S y + T z = w}`. -/
theorem sup_apply_of_nonneg (S T : OrderBoundedLinearMap K E F) {x : E} (hx : 0 ≤ x) :
    (S ⊔ T) x = sSup {w : F | ∃ y z : E, 0 ≤ y ∧ 0 ≤ z ∧ y + z = x ∧ S y + T z = w} :=
  (isLUB_sup_apply S T hx).sSup_eq.symm

/-- Greatest-lower-bound characterization of `(S ⊓ T) x` over additive decompositions `y + z = x`
(`0 ≤ y, z`). -/
theorem isGLB_inf_apply (S T : OrderBoundedLinearMap K E F) {x : E} (hx : 0 ≤ x) :
    IsGLB {w : F | ∃ y z : E, 0 ≤ y ∧ 0 ≤ z ∧ y + z = x ∧ S y + T z = w} ((S ⊓ T) x) := by
  have hinf : (S ⊓ T) x = -((-S ⊔ -T) x) := by
    rw [show S ⊓ T = -(-S ⊔ -T) by rw [neg_sup, neg_neg, neg_neg], neg_apply]
  have hL := isLUB_sup_apply (-S) (-T) hx; refine ⟨?_, fun c hc ↦ ?_⟩
  · rintro _ ⟨y, z, hy0, hz0, hyz, rfl⟩
    rw [hinf, neg_le]; refine hL.1 ⟨y, z, hy0, hz0, hyz, by simp only [neg_apply]; abel⟩
  · rw [hinf, le_neg]; refine hL.2 ?_; rintro _ ⟨y, z, hy0, hz0, hyz, rfl⟩
    exact (show (-S) y + (-T) z = -(S y + T z) by simp only [neg_apply]; abel) ▸
      neg_le_neg (hc ⟨y, z, hy0, hz0, hyz, rfl⟩)

/-- **Kantorovich binary-meet formula**: for `0 ≤ x` in `E`,
`(S ⊓ T) x = sInf {w : F | ∃ y z : E, 0 ≤ y ∧ 0 ≤ z ∧ y + z = x ∧ S y + T z = w}`. -/
theorem inf_apply_of_nonneg (S T : OrderBoundedLinearMap K E F) {x : E} (hx : 0 ≤ x) :
    (S ⊓ T) x = sInf {w : F | ∃ y z : E, 0 ≤ y ∧ 0 ≤ z ∧ y + z = x ∧ S y + T z = w} :=
  (isGLB_inf_apply S T hx).sInf_eq.symm

/-- **Modulus domination**: `|T x| ≤ |T| |x|` for all `T : OrderBoundedLinearMap K E F`, `x : E`. -/
theorem abs_apply_le_abs_abs (T : OrderBoundedLinearMap K E F) (x : E) : |T x| ≤ |T| |x| :=
  (isLUB_abs_apply T (abs_nonneg x)).1 ⟨x, le_rfl, rfl⟩

/-- Jordan decomposition `T⁺ - T⁻ = T` in the Riesz–Kantorovich lattice `𝓛_b(E, F)`. -/
theorem posPart_sub_negPart_eq (T : OrderBoundedLinearMap K E F) : T⁺ - T⁻ = T :=
  posPart_sub_negPart T

/-- Disjointness `T⁺ ⊓ T⁻ = 0` of the Jordan parts in `𝓛_b(E, F)`. -/
theorem posPart_inf_negPart_eq (T : OrderBoundedLinearMap K E F) : T⁺ ⊓ T⁻ = 0 :=
  posPart_inf_negPart_eq_zero T

/-- **Minimal Jordan decomposition (`T⁺`)**: `T = T₁ - T₂ → T⁺ ≤ ofPositiveLinearMap T₁`. -/
theorem posPart_le_of_eq_sub (T : OrderBoundedLinearMap K E F) {T₁ T₂ : E →ₚ[K] F}
    (h : T.toLinearMap = T₁.toLinearMap - T₂.toLinearMap) :
    T⁺ ≤ ofPositiveLinearMap T₁ := by
  have hsub : T = ofPositiveLinearMap T₁ - ofPositiveLinearMap T₂ :=
    ext fun x ↦ _root_.LinearMap.congr_fun h x
  exact sup_le (hsub ▸ sub_le_self (ofPositiveLinearMap T₁) (ofPositiveLinearMap_nonneg T₂))
    (ofPositiveLinearMap_nonneg T₁)

/-- **Minimal Jordan decomposition (`T⁻`)**: `T = T₁ - T₂ → T⁻ ≤ ofPositiveLinearMap T₂`. -/
theorem negPart_le_of_eq_sub (T : OrderBoundedLinearMap K E F) {T₁ T₂ : E →ₚ[K] F}
    (h : T.toLinearMap = T₁.toLinearMap - T₂.toLinearMap) :
    T⁻ ≤ ofPositiveLinearMap T₂ := by
  simpa only [posPart_neg] using posPart_le_of_eq_sub (-T)
    (show (-T).toLinearMap = T₂.toLinearMap - T₁.toLinearMap by rw [toLinearMap_neg, h, neg_sub])

/-! #### Dedekind Completeness of `OrderBoundedLinearMap K E F` -/

omit [LinearOrder K] [IsStrictOrderedRing K] [PosSMulMono K E]
  [IsOrderedAddMonoid F] [PosSMulMono K F] in
/-- For a bounded-above set `𝒜` of order-bounded maps and `0 ≤ x`, the evaluations `{T x | T ∈ 𝒜}`
are bounded above in `F`. -/
lemma bddAbove_eval_of_bddAbove {𝒜 : Set (OrderBoundedLinearMap K E F)} (h𝒜 : BddAbove 𝒜)
    {x : E} (hx : 0 ≤ x) : BddAbove ((fun T : OrderBoundedLinearMap K E F ↦ T x) '' 𝒜) := by
  obtain ⟨U, hU⟩ := h𝒜; exact ⟨U x, by rintro _ ⟨T, hT, rfl⟩; exact hU hT hx⟩

/-- Every nonempty, bounded-above, upward-directed set `𝒜` in `OrderBoundedLinearMap K E F` has a
least upper bound whose value at `0 ≤ x` is the pointwise least upper bound. -/
lemma exists_lub_of_directed {𝒜 : Set (OrderBoundedLinearMap K E F)}
    (hne : 𝒜.Nonempty) (hbdd : BddAbove 𝒜) (hdir : DirectedOn (· ≤ ·) 𝒜) :
    ∃ S : OrderBoundedLinearMap K E F, IsLUB 𝒜 S ∧ ∀ ⦃x : E⦄, 0 ≤ x →
      IsLUB ((fun T : OrderBoundedLinearMap K E F ↦ T x) '' 𝒜) (S x) := by
  obtain ⟨T₀, hT₀⟩ := hne; have hne' : 𝒜.Nonempty := ⟨T₀, hT₀⟩
  let σ : E → F := fun x ↦ sSup ((fun T : OrderBoundedLinearMap K E F ↦ T x) '' 𝒜)
  have hσ : ∀ ⦃x : E⦄, 0 ≤ x → IsLUB ((fun T : OrderBoundedLinearMap K E F ↦ T x) '' 𝒜) (σ x) :=
    fun _ hx ↦ isLUB_csSup (hne'.image _) (bddAbove_eval_of_bddAbove hbdd hx)
  have hσ_add : ∀ ⦃x₁ x₂ : E⦄, 0 ≤ x₁ → 0 ≤ x₂ → σ (x₁ + x₂) = σ x₁ + σ x₂ := fun x₁ x₂ hx₁ hx₂ ↦
    le_antisymm ((hσ (add_nonneg hx₁ hx₂)).2 (by
      rintro _ ⟨T, hT, rfl⟩; change T (x₁ + x₂) ≤ σ x₁ + σ x₂; rw [map_add]
      exact add_le_add ((hσ hx₁).1 ⟨T, hT, rfl⟩) ((hσ hx₂).1 ⟨T, hT, rfl⟩))) (by
      rw [← le_sub_iff_add_le']; refine (hσ hx₂).2 ?_; rintro _ ⟨T₂, hT₂, rfl⟩
      rw [le_sub_iff_add_le', ← le_sub_iff_add_le]; refine (hσ hx₁).2 ?_
      rintro _ ⟨T₁, hT₁, rfl⟩; obtain ⟨T₃, hT₃, h13, h23⟩ := hdir T₁ hT₁ T₂ hT₂
      exact le_sub_iff_add_le'.mpr <| (add_comm (T₂ x₂) (T₁ x₁)).trans_le <|
        (add_le_add (h13 hx₁) (h23 hx₂)).trans <|
          (map_add T₃ x₁ x₂).symm.trans_le ((hσ (add_nonneg hx₁ hx₂)).1 ⟨T₃, hT₃, rfl⟩))
  have hσ_smul : ∀ ⦃c : K⦄, 0 ≤ c → ∀ ⦃x : E⦄, 0 ≤ x → σ (c • x) = c • σ x := fun c hc x hx ↦ by
    rcases hc.eq_or_lt with rfl | hc_pos
    · change sSup ((fun T : OrderBoundedLinearMap K E F ↦ T ((0 : K) • x)) '' 𝒜) = (0 : K) • σ x
      rw [zero_smul, zero_smul, show (fun T : OrderBoundedLinearMap K E F ↦ T 0) '' 𝒜 = {0} by
        ext w; simp only [Set.mem_image, map_zero, Set.mem_singleton_iff]
        exact ⟨by rintro ⟨_, _, rfl⟩; rfl, fun hw ↦ ⟨T₀, hT₀, hw.symm⟩⟩, csSup_singleton]
    · change sSup ((fun T : OrderBoundedLinearMap K E F ↦ T (c • x)) '' 𝒜) = c • σ x
      rw [show (fun T : OrderBoundedLinearMap K E F ↦ T (c • x)) '' 𝒜 =
            c • ((fun T : OrderBoundedLinearMap K E F ↦ T x) '' 𝒜) by
          ext w; simp only [Set.mem_image, Set.mem_smul_set]
          exact ⟨by rintro ⟨T, hT, rfl⟩; exact ⟨T x, ⟨T, hT, rfl⟩, (map_smul T c x).symm⟩,
                 by rintro ⟨_, ⟨T, hT, rfl⟩, rfl⟩; exact ⟨T, hT, map_smul T c x⟩⟩]
      exact ((OrderIso.smulRight hc_pos).map_csSup' (hne'.image _)
        (bddAbove_eval_of_bddAbove hbdd hx)).symm
  let D := extendConeMap (K := K) (fun x ↦ σ x - T₀ x)
    (fun _ hx ↦ sub_nonneg.mpr ((hσ hx).1 ⟨T₀, hT₀, rfl⟩))
    (fun x₁ x₂ hx₁ hx₂ ↦ by simp only [hσ_add hx₁ hx₂, map_add]; abel)
    (fun c hc x hx ↦ by simp only [hσ_smul hc hx, map_smul, smul_sub])
  let S : OrderBoundedLinearMap K E F := T₀ + ofPositiveLinearMap D
  have hS : ∀ ⦃x : E⦄, 0 ≤ x → S x = σ x := fun x hx ↦ by
    change T₀ x + D x = σ x
    rw [extendConeMap_apply_of_nonneg _ _ _ _ hx]; exact add_sub_cancel (T₀ x) (σ x)
  exact ⟨S, ⟨fun T hT _ hx ↦ (hS hx).symm ▸ (hσ hx).1 ⟨T, hT, rfl⟩,
    fun W hW _ hx ↦ (hS hx).symm ▸ (hσ hx).2 (by rintro _ ⟨T, hT, rfl⟩; exact hW hT hx)⟩,
    fun _ hx ↦ hS hx ▸ hσ hx⟩

/-- Every nonempty bounded-above subset `𝒜` of `OrderBoundedLinearMap K E F` admits a least upper
bound in `OrderBoundedLinearMap K E F`. -/
lemma exists_isLUB_of_bddAbove {𝒜 : Set (OrderBoundedLinearMap K E F)}
    (hne : 𝒜.Nonempty) (hbdd : BddAbove 𝒜) : ∃ S : OrderBoundedLinearMap K E F, IsLUB 𝒜 S := by
  classical
  let 𝒜fin : Set (OrderBoundedLinearMap K E F) :=
    {S | ∃ (s : Finset (OrderBoundedLinearMap K E F)) (hs : s.Nonempty),
      (↑s : Set (OrderBoundedLinearMap K E F)) ⊆ 𝒜 ∧ S = s.sup' hs id}
  obtain ⟨T₀, hT₀⟩ := hne; obtain ⟨U, hU⟩ := hbdd
  have hne_f : 𝒜fin.Nonempty :=
    ⟨T₀, {T₀}, Finset.singleton_nonempty T₀, by simp [hT₀], (Finset.sup'_singleton id).symm⟩
  have hbdd_f : BddAbove 𝒜fin :=
    ⟨U, by rintro _ ⟨s, hs, hs𝒜, rfl⟩; exact Finset.sup'_le hs id fun T hT ↦ hU (hs𝒜 hT)⟩
  have hdir_f : DirectedOn (· ≤ ·) 𝒜fin := by
    rintro _ ⟨s₁, hs₁, h1, rfl⟩ _ ⟨s₂, hs₂, h2, rfl⟩
    exact ⟨(s₁ ∪ s₂).sup' (hs₁.mono Finset.subset_union_left) id,
      ⟨s₁ ∪ s₂, hs₁.mono Finset.subset_union_left,
        by rw [Finset.coe_union]; exact Set.union_subset h1 h2, rfl⟩,
      Finset.sup'_mono id Finset.subset_union_left hs₁,
      Finset.sup'_mono id Finset.subset_union_right hs₂⟩
  obtain ⟨S, hS, _⟩ := exists_lub_of_directed hne_f hbdd_f hdir_f
  exact ⟨S, ⟨fun T hT ↦ hS.1 ⟨{T}, Finset.singleton_nonempty T, by simp [hT],
      (Finset.sup'_singleton id).symm⟩,
    fun W hW ↦ hS.2 <| by
      rintro _ ⟨s, hs, hs𝒜, rfl⟩; exact Finset.sup'_le hs id fun T hT ↦ hW (hs𝒜 hT)⟩⟩

/-- Explicit `SupSet` witness on `OrderBoundedLinearMap K E F`. -/
@[expose, instance_reducible]
noncomputable def kantorovichSupSet : SupSet (OrderBoundedLinearMap K E F) where
  sSup 𝒜 := by
    classical
    exact if h : 𝒜.Nonempty ∧ BddAbove 𝒜 then (exists_isLUB_of_bddAbove h.1 h.2).choose else 0

/-- Canonical `SupSet` instance on `OrderBoundedLinearMap K E F`. -/
noncomputable instance instSupSet : SupSet (OrderBoundedLinearMap K E F) := kantorovichSupSet

/-- Explicit `InfSet` witness on `OrderBoundedLinearMap K E F` dualizing `sSup` via `-sSup (-𝒜)`. -/
@[expose, instance_reducible]
noncomputable def kantorovichInfSet : InfSet (OrderBoundedLinearMap K E F) := ⟨fun 𝒜 ↦ -sSup (-𝒜)⟩

/-- Canonical `InfSet` instance on `OrderBoundedLinearMap K E F`. -/
noncomputable instance instInfSet : InfSet (OrderBoundedLinearMap K E F) := kantorovichInfSet

/-- `sSup 𝒜` is the least upper bound of any nonempty bounded-above subset `𝒜`. -/
lemma isLUB_kantorovichSupSet {𝒜 : Set (OrderBoundedLinearMap K E F)}
    (hne : 𝒜.Nonempty) (hbdd : BddAbove 𝒜) : IsLUB 𝒜 (sSup 𝒜) := by
  have hcond : 𝒜.Nonempty ∧ BddAbove 𝒜 := ⟨hne, hbdd⟩
  change IsLUB 𝒜 (by classical
    exact if h : 𝒜.Nonempty ∧ BddAbove 𝒜 then (exists_isLUB_of_bddAbove h.1 h.2).choose else 0)
  split_ifs; exact (exists_isLUB_of_bddAbove hne hbdd).choose_spec

/-- **Dedekind completeness of `OrderBoundedLinearMap K E F`**: explicit
`ConditionallyCompleteLattice` witness on `OrderBoundedLinearMap K E F`. -/
@[expose, instance_reducible]
noncomputable def kantorovichConditionallyCompleteLattice :
    ConditionallyCompleteLattice (OrderBoundedLinearMap K E F) where
  isLUB_sSup_of_isLUB 𝒜 a h := by
    rcases 𝒜.eq_empty_or_nonempty with rfl | hne
    · have ha0 : a = 0 :=
        le_antisymm (h.2 (by simp)) ((le_add_iff_nonneg_left a).mp (h.2 (by simp)))
      have hs0 : sSup (∅ : Set (OrderBoundedLinearMap K E F)) = 0 := dite_eq_right (by simp)
      rwa [hs0, ← ha0]
    · exact isLUB_kantorovichSupSet hne h.bddAbove
  isGLB_sInf_of_isGLB 𝒜 a h := by
    rcases 𝒜.eq_empty_or_nonempty with rfl | hne
    · have ha0 : a = 0 :=
        le_antisymm (add_le_iff_nonpos_left.mp (h.2 (by simp))) (h.2 (by simp))
      have hs0 : sInf (∅ : Set (OrderBoundedLinearMap K E F)) = 0 := by
        change -sSup (-(∅ : Set (OrderBoundedLinearMap K E F))) = 0
        rw [Set.neg_empty, show sSup (∅ : Set (OrderBoundedLinearMap K E F)) = 0 from
          dite_eq_right (by simp), neg_zero]
      rwa [hs0, ← ha0]
    · obtain ⟨L, hL⟩ := h.bddBelow
      let hLUB := isLUB_kantorovichSupSet hne.neg ⟨-L, fun _ hT ↦ by
        rw [Set.mem_neg] at hT; simpa only [neg_neg] using neg_le_neg (hL hT)⟩
      exact ⟨fun _ hT ↦ neg_le.mp (hLUB.1 (Set.neg_mem_neg.mpr hT)), fun _ hW ↦ le_neg.mpr <|
        hLUB.2 fun _ hT ↦ by rw [Set.mem_neg] at hT; simpa only [neg_neg] using neg_le_neg (hW hT)⟩
  exists_isLUB_of_nonempty_bddAbove _ hne hbdd := ⟨_, isLUB_kantorovichSupSet hne hbdd⟩
  exists_isGLB_of_nonempty_bddBelow _ hne := fun ⟨L, hL⟩ ↦
    let hLUB := isLUB_kantorovichSupSet hne.neg ⟨-L, fun _ hT ↦ by
      rw [Set.mem_neg] at hT; simpa only [neg_neg] using neg_le_neg (hL hT)⟩
    ⟨_, fun _ hT ↦ neg_le.mp (hLUB.1 (Set.neg_mem_neg.mpr hT)), fun _ hW ↦ le_neg.mpr <|
      hLUB.2 fun _ hT ↦ by rw [Set.mem_neg] at hT; simpa only [neg_neg] using neg_le_neg (hW hT)⟩

/-- Canonical `ConditionallyCompleteLattice` instance on `OrderBoundedLinearMap K E F`. -/
noncomputable instance instConditionallyCompleteLattice :
    ConditionallyCompleteLattice (OrderBoundedLinearMap K E F) :=
  kantorovichConditionallyCompleteLattice

/-- **Upward-directed supremum evaluation (`IsLUB` form)**: `(sSup 𝒜) x` is the least upper bound
of `{T x | T ∈ 𝒜}` for `0 ≤ x` when `𝒜` is nonempty, bounded above, and directed upward. -/
theorem isLUB_csSup_apply_directed {𝒜 : Set (OrderBoundedLinearMap K E F)}
    (hne : 𝒜.Nonempty) (hbdd : BddAbove 𝒜) (hdir : DirectedOn (· ≤ ·) 𝒜) {x : E} (hx : 0 ≤ x) :
    IsLUB ((fun T : OrderBoundedLinearMap K E F ↦ T x) '' 𝒜) ((sSup 𝒜) x) := by
  obtain ⟨S, hS_lub, hS_eval⟩ := exists_lub_of_directed hne hbdd hdir
  exact ((isLUB_kantorovichSupSet hne hbdd).unique hS_lub) ▸ hS_eval hx

/-- **Upward-directed supremum evaluation (`sSup` form)**: `(sSup 𝒜) x = sSup ((fun T ↦ T x) '' 𝒜)`
for `0 ≤ x` when `𝒜` is nonempty, bounded above, and directed upward. -/
theorem csSup_apply_of_directed {𝒜 : Set (OrderBoundedLinearMap K E F)}
    (hne : 𝒜.Nonempty) (hbdd : BddAbove 𝒜) (hdir : DirectedOn (· ≤ ·) 𝒜) {x : E} (hx : 0 ≤ x) :
    (sSup 𝒜) x = sSup ((fun T : OrderBoundedLinearMap K E F ↦ T x) '' 𝒜) :=
  (isLUB_csSup_apply_directed hne hbdd hdir hx).sSup_eq.symm
end Kantorovich
end OrderBoundedLinearMap

namespace LinearMap

section KantorovichRegularity
variable {K E F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module K E] [PosSMulMono K E]
  [AddCommGroup F] [ConditionallyCompleteLattice F] [IsOrderedAddMonoid F]
  [Module K F] [PosSMulMono K F]

/-- **Regularity equivalence**: a `K`-linear map `T : E →ₗ[K] F` is order-bounded iff regular. -/
theorem isOrderBounded_iff_isRegular {T : E →ₗ[K] F} :
    IsOrderBounded T ↔ IsRegular T :=
  ⟨fun hT ↦ let Tb : OrderBoundedLinearMap K E F := ⟨T, hT⟩
    isRegular_iff.mpr
      ⟨Tb⁺.toPositiveLinearMap (posPart_nonneg Tb), Tb⁻.toPositiveLinearMap (negPart_nonneg Tb),
        (congr_arg OrderBoundedLinearMap.toLinearMap (posPart_sub_negPart Tb)).symm⟩,
   fun hReg ↦ hReg.isOrderBounded⟩
end KantorovichRegularity

end LinearMap

/-! ### Kantorovich Calculus on Finitely Supported Extensive Quantities -/

namespace Finsupp
section KantorovichExtensive
variable {K X : Type*} [Field K] [ConditionallyCompleteLinearOrder K] [IsStrictOrderedRing K]

/-- Over a Dedekind-complete linearly ordered field `K`, every `w : X →₀ K` induces an
order-bounded extensive quantity `toOrderBoundedExtensive w` lifting `Finsupp.toExtensive w`. -/
@[expose] noncomputable def toOrderBoundedExtensive :
    (X →₀ K) →ₗ[K] OrderBoundedLinearMap K (X → K) K where
  toFun w := ⟨Finsupp.toExtensive w, LinearMap.IsRegular.isOrderBounded <|
    LinearMap.isRegular_iff.mpr
      ⟨toPositiveExtensive (w⁺) fun x ↦ (posPart_nonneg w) x,
       toPositiveExtensive (w⁻) fun x ↦ (negPart_nonneg w) x, by
        simp only [toLinearMap_toPositiveExtensive, ← map_sub, posPart_sub_negPart]⟩⟩
  map_add' w₁ w₂ := by
    ext f; exact _root_.LinearMap.congr_fun (Finsupp.toExtensive.map_add w₁ w₂) f
  map_smul' c w := by
    ext f; exact _root_.LinearMap.congr_fun (Finsupp.toExtensive.map_smul c w) f

/-- The underlying linear map of `Finsupp.toOrderBoundedExtensive w` is `Finsupp.toExtensive w`. -/
@[simp, grind =] lemma toLinearMap_toOrderBoundedExtensive (w : X →₀ K) :
    (toOrderBoundedExtensive w).toLinearMap = Finsupp.toExtensive w := rfl

/-- Evaluating `Finsupp.toOrderBoundedExtensive w` at `f` agrees with `Finsupp.toExtensive w f`. -/
@[simp, grind =] lemma toOrderBoundedExtensive_apply (w : X →₀ K) (f : X → K) :
    toOrderBoundedExtensive w f = Finsupp.toExtensive w f := rfl

/-- `Finsupp.toOrderBoundedExtensive` is injective on `X →₀ K`. -/
theorem toOrderBoundedExtensive_injective :
    Function.Injective (toOrderBoundedExtensive (K := K) (X := X)) := fun _ _ h ↦
  Finsupp.toExtensive_injective (congr_arg OrderBoundedLinearMap.toLinearMap h)

/-- `Finsupp.toOrderBoundedExtensive w` is nonnegative iff `0 ≤ w`. -/
@[simp] theorem toOrderBoundedExtensive_nonneg_iff {w : X →₀ K} :
    0 ≤ toOrderBoundedExtensive w ↔ 0 ≤ w :=
  OrderBoundedLinearMap.nonneg_iff.trans Finsupp.nonneg_toExtensive_iff

/-- **Kantorovich positive part**: `(toOrderBoundedExtensive w)⁺ = toOrderBoundedExtensive (w⁺)`. -/
@[simp] theorem posPart_toOrderBoundedExtensive (w : X →₀ K) :
    (toOrderBoundedExtensive w)⁺ = toOrderBoundedExtensive (w⁺) := by
  have hdecomp : (toOrderBoundedExtensive w).toLinearMap =
      (toPositiveExtensive (w⁺) fun x ↦ (posPart_nonneg w) x).toLinearMap -
        (toPositiveExtensive (w⁻) fun x ↦ (negPart_nonneg w) x).toLinearMap := by
    simp only [toLinearMap_toOrderBoundedExtensive, toLinearMap_toPositiveExtensive,
      ← map_sub, posPart_sub_negPart]
  refine le_antisymm ?_ (fun f hf ↦ ?_)
  · have hle := OrderBoundedLinearMap.posPart_le_of_eq_sub (toOrderBoundedExtensive w) hdecomp
    exact (show OrderBoundedLinearMap.ofPositiveLinearMap
        (toPositiveExtensive (w⁺) fun x ↦ (posPart_nonneg w) x) =
        toOrderBoundedExtensive (w⁺) by ext g; simp) ▸ hle
  · classical
    let g : X → K := fun x ↦ if 0 ≤ w x then f x else 0
    have hg_mem : g ∈ Set.Icc (0 : X → K) f :=
      ⟨fun x ↦ by dsimp only [g]; split_ifs <;> [exact hf x; exact le_rfl],
       fun x ↦ by dsimp only [g]; split_ifs <;> [exact le_rfl; exact hf x]⟩
    have heval : toOrderBoundedExtensive (w⁺) f = toOrderBoundedExtensive w g := by
      rw [toOrderBoundedExtensive_apply, toOrderBoundedExtensive_apply,
        Finsupp.toExtensive_apply, Finsupp.toExtensive_apply]
      have hsupp : (w⁺).support ⊆ w.support := fun x hx ↦ by
        rw [_root_.Finsupp.mem_support_iff] at hx ⊢
        intro hwx; apply hx; change w x ⊔ 0 = 0; rw [hwx, sup_idem]
      rw [_root_.Finsupp.sum_of_support_subset (w⁺) hsupp (fun x r ↦ r * f x)
          (fun _ _ ↦ zero_mul _),
        _root_.Finsupp.sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [g]; rw [show (w⁺) x = w x ⊔ 0 from rfl]; split_ifs with hw
      · rw [sup_eq_left.mpr hw]
      · rw [sup_eq_right.mpr (le_of_not_ge hw), zero_mul, mul_zero]
    exact heval ▸ (OrderBoundedLinearMap.isLUB_posPart_apply (toOrderBoundedExtensive w) hf).1
      ⟨g, hg_mem, rfl⟩

/-- **Kantorovich negative part**: `(toOrderBoundedExtensive w)⁻ = toOrderBoundedExtensive (w⁻)`. -/
@[simp] theorem negPart_toOrderBoundedExtensive (w : X →₀ K) :
    (toOrderBoundedExtensive w)⁻ = toOrderBoundedExtensive (w⁻) := by
  rw [← posPart_neg, ← map_neg, posPart_toOrderBoundedExtensive, posPart_neg]

/-- **Kantorovich modulus**: `|toOrderBoundedExtensive w| = toOrderBoundedExtensive |w|`. -/
@[simp] theorem abs_toOrderBoundedExtensive (w : X →₀ K) :
    |toOrderBoundedExtensive w| = toOrderBoundedExtensive |w| := by
  rw [← posPart_add_negPart (toOrderBoundedExtensive w), posPart_toOrderBoundedExtensive,
    negPart_toOrderBoundedExtensive, ← map_add, posPart_add_negPart]

/-- **Total variation (`Finsupp.sum`)**: `|toOrderBoundedExtensive w| 1 = |w|.sum fun _ r ↦ r`. -/
theorem abs_toOrderBoundedExtensive_apply_one (w : X →₀ K) :
    |toOrderBoundedExtensive w| 1 = |w|.sum fun _ r ↦ r := by
  rw [abs_toOrderBoundedExtensive, toOrderBoundedExtensive_apply, Finsupp.toExtensive_apply_one]

/-- **Total variation (`w.support` sum form)**:
`|toOrderBoundedExtensive w| 1 = ∑ x ∈ w.support, |w x|`. -/
theorem abs_toOrderBoundedExtensive_apply_one_eq_sum_support (w : X →₀ K) :
    |toOrderBoundedExtensive w| 1 = ∑ x ∈ w.support, |w x| := by
  rw [abs_toOrderBoundedExtensive_apply_one, _root_.Finsupp.sum, show |w|.support = w.support by
    ext x; simp only [_root_.Finsupp.mem_support_iff]; exact abs_ne_zero]; rfl
end KantorovichExtensive
end Finsupp

end PaperLib

end
