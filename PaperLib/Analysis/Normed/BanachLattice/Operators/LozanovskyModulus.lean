module

public import PaperLib.Analysis.Normed.BanachLattice.Operators.Defs

import PaperLib.Analysis.Normed.BanachLattice.BandProjection
import TauCeti.Analysis.LocallyConvex.Mazur

/-!
# Order-Interval Dedekind Completeness, Lozanovsky's Criterion, and Chen–Wickstead's Modulus Theorem

This module develops order-interval Dedekind completeness of Banach lattices with order-continuous
norm, the Riesz–Kantorovich modulus of regular operators into order-continuous Banach lattices,
Lozanovsky's characterization of order-continuous operator norm via L- and M-weak compactness, and
Chen–Wickstead's regularity and modulus theorem for L-weakly compact operators from AL-spaces:

1. **Order-interval Dedekind completeness** (`thm:blo-lm-dedekind`):
   - `BanachLattice.exists_isLUB_of_bddAbove_of_hasOrderContinuousNorm`,
     `BanachLattice.exists_isGLB_of_bddBelow_of_hasOrderContinuousNorm`: every nonempty
     order-bounded subset of a real Banach lattice with order-continuous norm admits a least upper
     bound (respectively, greatest lower bound).
2. **Riesz–Kantorovich operator modulus** (`thm:blo-lm-riesz-kantorovich`):
   - `ContinuousLinearMap.IsOperatorModulus`,
     `ContinuousLinearMap.exists_modulus_of_isRegularOperator`,
     `ContinuousLinearMap.modulusOfRegular`: unique operator modulus `|T|` of any regular operator
     `T : E →L[ℝ] F` into an order-continuous Banach lattice `F`, satisfying
     `IsLUB ((fun y ↦ |T y|) '' Set.Icc (-x) x) (modulusOfRegular hT x)` for all `0 ≤ x`.
3. **Lozanovsky's order-continuous operator norm theorem** (`thm:blo-lm-lozanovsky`):
   - `ContinuousLinearMap.HasOrderContinuousOpNorm`: order-continuity of the operator norm on order
     intervals `[0, |T|]`.
   - `ContinuousLinearMap.hasOrderContinuousOpNorm_of_isOperatorModulus`,
     `ContinuousLinearMap.hasOrderContinuousOpNorm_iff_modulusOfRegular`,
     `HasOrderContinuousOpNorm.isLWeaklyCompactOperator_and_isMWeaklyCompactOperator`,
     `ContinuousLinearMap.hasOrderContinuousOpNorm_iff_of_nonneg`.
4. **Chen–Wickstead's modulus theorem** (`thm:blo-lm-chen-wickstead`):
   - `ContinuousLinearMap.exists_modulus_norm_eq_isLWeaklyCompactOperator_of_hasALNorm`,
     `ContinuousLinearMap.IsLWeaklyCompactOperator.isRegularOperator_of_hasALNorm`,
     `ContinuousLinearMap.IsLWeaklyCompactOperator.norm_modulusOfRegular_of_hasALNorm`,
     `IsLWeaklyCompactOperator.isLWeaklyCompactOperator_modulusOfRegular_of_hasALNorm`.

## Main declarations

- `BanachLattice.exists_isLUB_of_bddAbove_of_hasOrderContinuousNorm`
- `BanachLattice.exists_isGLB_of_bddBelow_of_hasOrderContinuousNorm`
- `ContinuousLinearMap.IsOperatorModulus`
- `ContinuousLinearMap.exists_modulus_of_isRegularOperator`
- `ContinuousLinearMap.modulusOfRegular`
- `ContinuousLinearMap.HasOrderContinuousOpNorm`
- `ContinuousLinearMap.hasOrderContinuousOpNorm_iff_modulusOfRegular`
- `HasOrderContinuousOpNorm.isLWeaklyCompactOperator_and_isMWeaklyCompactOperator`
- `ContinuousLinearMap.hasOrderContinuousOpNorm_iff_of_nonneg`
- `ContinuousLinearMap.exists_modulus_norm_eq_isLWeaklyCompactOperator_of_hasALNorm`
- `ContinuousLinearMap.IsLWeaklyCompactOperator.isRegularOperator_of_hasALNorm`
- `ContinuousLinearMap.IsLWeaklyCompactOperator.norm_modulusOfRegular_of_hasALNorm`
- `IsLWeaklyCompactOperator.isLWeaklyCompactOperator_modulusOfRegular_of_hasALNorm`

## References

* Safak Alpay, Svetlana Gorokhova, *On limited and almost limited operators between Banach
  lattices*, arXiv:2402.09123 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter Metric Set Topology
open scoped Pointwise

/-! ### 1. Order-Interval Dedekind Completeness Under Order-Continuous Norm -/

namespace BanachLattice

section OrderIntervalDedekindCompleteness

private lemma isDirectedOrder_of_directedOn_le {α : Type*} [PartialOrder α] {S : Set α}
    (hdir : DirectedOn (· ≤ ·) S) : IsDirectedOrder S where
  directed a b := by
    obtain ⟨c, hcS, hac, hbc⟩ := hdir a.val a.property b.val b.property
    exact ⟨⟨c, hcS⟩, hac, hbc⟩

/-- Every nonempty bounded-above subset `D` of a real Banach lattice `F` with order-continuous norm
admits a least upper bound in `F`. -/
theorem exists_isLUB_of_bddAbove_of_hasOrderContinuousNorm {F : Type*} [NormedAddCommGroup F]
    [Lattice F] [IsOrderedAddMonoid F] [HasSolidNorm F] [HasOrderContinuousNorm F]
    {D : Set F} (hne : D.Nonempty) (hbdd : BddAbove D) : ∃ u : F, IsLUB D u := by
  classical
  obtain ⟨d₀, hd₀⟩ := hne
  obtain ⟨b, hb⟩ := hbdd
  let S : Set F := {z : F | ∃ (s : Finset F) (hs : s.Nonempty),
    (↑s : Set F) ⊆ D ∧ d₀ ∈ s ∧ z = s.sup' hs id - d₀}
  have hSne : S.Nonempty := ⟨0, {d₀}, Finset.singleton_nonempty d₀,
    by simpa using hd₀, Finset.mem_singleton_self d₀, by simp⟩
  have hS0 : ∀ z ∈ S, 0 ≤ z := by
    rintro _ ⟨s, hs, _, hd₀s, rfl⟩
    exact sub_nonneg.mpr (Finset.le_sup' (f := id) hd₀s)
  have hSdir : DirectedOn (· ≤ ·) S := by
    rintro _ ⟨s₁, hs₁, h₁D, hd₀₁, rfl⟩ _ ⟨s₂, _, h₂D, _, rfl⟩
    have hune : (s₁ ∪ s₂).Nonempty := hs₁.mono Finset.subset_union_left
    refine ⟨(s₁ ∪ s₂).sup' hune id - d₀, ⟨s₁ ∪ s₂, hune, ?_, Finset.mem_union_left s₂ hd₀₁, rfl⟩,
      sub_le_sub_right (Finset.sup'_le _ _ fun x hx ↦
        Finset.le_sup' (f := id) (Finset.mem_union_left s₂ hx)) d₀,
      sub_le_sub_right (Finset.sup'_le _ _ fun x hx ↦
        Finset.le_sup' (f := id) (Finset.mem_union_right s₁ hx)) d₀⟩
    rw [Finset.coe_union]
    exact union_subset h₁D h₂D
  have hSbdd : BddAbove S := ⟨b - d₀, by
    rintro _ ⟨s, hs, hsD, _, rfl⟩
    exact sub_le_sub_right (Finset.sup'_le hs id fun x hx ↦ hb (hsD hx)) d₀⟩
  obtain ⟨v, hv⟩ := HasOrderContinuousNorm.exists_tendsto hSne hS0 hSdir hSbdd
  have : Nonempty S := hSne.to_subtype
  have : IsDirectedOrder S := isDirectedOrder_of_directedOn_le hSdir
  have hSlub : IsLUB S v := by
    have h1 := isLUB_of_tendsto_atTop (f := (Subtype.val : S → F)) (fun _ _ h ↦ h) hv
    rwa [Subtype.range_coe] at h1
  refine ⟨v + d₀, ⟨fun d hd ↦ ?_, fun w hw ↦ ?_⟩⟩
  · let s : Finset F := insert d {d₀}
    have hs : s.Nonempty := Finset.insert_nonempty d {d₀}
    have hmem : s.sup' hs id - d₀ ∈ S := ⟨s, hs, fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hd
      · rw [Finset.mem_singleton.mp hx']; exact hd₀,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self d₀), rfl⟩
    exact (Finset.le_sup' (f := id) (Finset.mem_insert_self d {d₀})).trans
      (sub_le_iff_le_add.mp (hSlub.1 hmem))
  · exact add_le_of_le_sub_right (hSlub.2 fun _ ⟨s, hs, hsD, _, hz⟩ ↦
      hz ▸ sub_le_sub_right (Finset.sup'_le hs id fun x hx ↦ hw (hsD hx)) d₀)

/-- Every nonempty bounded-below subset `D` of a real Banach lattice `F` with order-continuous norm
admits a greatest lower bound in `F`. -/
theorem exists_isGLB_of_bddBelow_of_hasOrderContinuousNorm {F : Type*} [NormedAddCommGroup F]
    [Lattice F] [IsOrderedAddMonoid F] [HasSolidNorm F] [HasOrderContinuousNorm F]
    {D : Set F} (hne : D.Nonempty) (hbdd : BddBelow D) : ∃ l : F, IsGLB D l := by
  obtain ⟨a, ha⟩ := hbdd
  obtain ⟨u, hu⟩ := exists_isLUB_of_bddAbove_of_hasOrderContinuousNorm
    (hne.image (fun x : F ↦ -x)) ⟨-a, by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (ha hx)⟩
  refine ⟨-u, ⟨fun x hx ↦ neg_le.mp (hu.1 ⟨x, hx, rfl⟩), fun w hw ↦ le_neg.mpr (hu.2 ?_)⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  exact neg_le_neg (hw hx)

end OrderIntervalDedekindCompleteness

end BanachLattice

/-! ### 2. Internal Cone-Extension and Lattice Helpers -/

section InternalConeHelpers

private lemma monotone_of_map_nonneg {E F M : Type*} [AddCommGroup E] [Preorder E]
    [IsOrderedAddMonoid E] [AddCommGroup F] [Preorder F] [IsOrderedAddMonoid F]
    [FunLike M E F] [AddMonoidHomClass M E F] (T : M) (hT : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T x) :
    Monotone T := fun a b hab ↦ by
  have := hT (sub_nonneg.mpr hab); rwa [map_sub, sub_nonneg] at this

private lemma exists_extendConeBoundedCLM {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [HasSolidNorm F]
    (σ : E → F) (hzero : σ 0 = 0)
    (hnonneg : ∀ ⦃u : E⦄, 0 ≤ u → 0 ≤ σ u)
    (hadd : ∀ ⦃u v : E⦄, 0 ≤ u → 0 ≤ v → σ (u + v) = σ u + σ v)
    (hsmul : ∀ ⦃c : ℝ⦄, 0 ≤ c → ∀ ⦃u : E⦄, 0 ≤ u → σ (c • u) = c • σ u)
    {C : ℝ} (hC : 0 ≤ C) (hnorm : ∀ ⦃u : E⦄, 0 ≤ u → ‖σ u‖ ≤ C * ‖u‖) :
    ∃ M : E →L[ℝ] F, (∀ ⦃u : E⦄, 0 ≤ u → M u = σ u) ∧ ‖M‖ ≤ C := by
  let L : E →ₗ[ℝ] F :=
    { toFun := fun x ↦ σ x⁺ - σ x⁻
      map_add' := fun x y ↦ by
        have h : (x + y)⁺ + (x⁻ + y⁻) = (x⁺ + y⁺) + (x + y)⁻ :=
          sub_eq_sub_iff_add_eq_add.mp <| by
            rw [posPart_sub_negPart]
            conv_lhs => rw [← posPart_sub_negPart x, ← posPart_sub_negPart y]
            abel
        have hσ := congrArg σ h
        rw [hadd (posPart_nonneg _) (add_nonneg (negPart_nonneg x) (negPart_nonneg y)),
          hadd (negPart_nonneg x) (negPart_nonneg y),
          hadd (add_nonneg (posPart_nonneg x) (posPart_nonneg y)) (negPart_nonneg _),
          hadd (posPart_nonneg x) (posPart_nonneg y)] at hσ
        exact (sub_eq_sub_iff_add_eq_add.mpr hσ).trans (by abel)
      map_smul' := fun c x ↦ by
        have hpos {a : ℝ} (ha : 0 ≤ a) (z : E) : (a • z)⁺ = a • z⁺ := by
          rcases ha.eq_or_lt with rfl | hapos
          · simp
          · simpa only [posPart_def, OrderIso.smulRight_apply, smul_zero] using
              ((OrderIso.smulRight (β := E) hapos).map_sup z 0).symm
        have hneg {a : ℝ} (ha : 0 ≤ a) (z : E) : (a • z)⁻ = a • z⁻ := by
          rw [← posPart_neg, ← smul_neg, hpos ha, posPart_neg]
        simp only [RingHom.id_apply]
        rcases le_total 0 c with hc | hc
        · rw [hpos hc, hneg hc, hsmul hc (posPart_nonneg x), hsmul hc (negPart_nonneg x), smul_sub]
        · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
          rw [show c • x = (-c) • (-x) by simp, hpos hnc, hneg hnc, posPart_neg, negPart_neg,
            hsmul hnc (negPart_nonneg x), hsmul hnc (posPart_nonneg x)]
          simp [neg_smul, sub_eq_add_neg, add_comm] }
  have hbound : ∀ x : E, ‖L x‖ ≤ C * ‖x‖ := fun x ↦ by
    change ‖σ x⁺ - σ x⁻‖ ≤ C * ‖x‖
    have hp0 := hnonneg (posPart_nonneg x)
    have hn0 := hnonneg (negPart_nonneg x)
    have habs : |σ x⁺ - σ x⁻| ≤ σ |x| := by
      rw [← posPart_add_negPart x, hadd (posPart_nonneg x) (negPart_nonneg x), abs]
      refine sup_le ((sub_le_self _ hn0).trans (le_add_of_nonneg_right hn0)) ?_
      rw [neg_sub]; exact (sub_le_self _ hp0).trans (le_add_of_nonneg_left hp0)
    exact (HasSolidNorm.solid (habs.trans (le_abs_self _))).trans
      ((hnorm (abs_nonneg x)).trans_eq (by rw [norm_abs_eq_norm]))
  refine ⟨L.mkContinuous C hbound, fun u hu ↦ ?_, LinearMap.mkContinuous_norm_le L hC hbound⟩
  change σ u⁺ - σ u⁻ = σ u
  rw [posPart_eq_self.mpr hu, negPart_eq_zero.mpr hu, hzero, sub_zero]

private lemma abs_add_abs_le_sup_abs {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] (a b : G) : |a| + |b| ≤ |a + b| ⊔ |a - b| := by
  have h1 : |a| + b ≤ |a + b| ⊔ |a - b| := by
    rw [abs, sup_add]
    refine sup_le ((le_abs_self (a + b)).trans le_sup_left) ?_
    rw [show -a + b = -(a - b) by abel]
    exact (neg_le_abs (a - b)).trans le_sup_right
  have h2 : |a| + (-b) ≤ |a + b| ⊔ |a - b| := by
    rw [abs, sup_add]
    refine sup_le ?_ ?_
    · rw [← sub_eq_add_neg]; exact (le_abs_self (a - b)).trans le_sup_right
    · rw [show -a + -b = -(a + b) by abel]
      exact (neg_le_abs (a + b)).trans le_sup_left
  calc |a| + |b| = |a| + (b ⊔ -b) := rfl
    _ = (|a| + b) ⊔ (|a| + -b) := add_sup b (-b) |a|
    _ ≤ |a + b| ⊔ |a - b| := sup_le h1 h2

end InternalConeHelpers

/-! ### 3. Riesz–Kantorovich Operator Modulus -/

namespace ContinuousLinearMap

open BanachLattice

section OperatorModulusBasic

/-- `M : E →L[ℝ] F` is the *operator modulus* (`|T|`) of `T : E →L[ℝ] F` if `M` is positive on
`E_+`, dominates both `T` and `-T` on `E_+`, and is the least continuous linear operator in the
cone order dominating `T` and `-T` on `E_+`. -/
def IsOperatorModulus {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Preorder E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [Preorder F] (T M : E →L[ℝ] F) : Prop :=
  (∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ M x) ∧
    (∀ ⦃x : E⦄, 0 ≤ x → T x ≤ M x) ∧
    (∀ ⦃x : E⦄, 0 ≤ x → -T x ≤ M x) ∧
    ∀ ⦃S : E →L[ℝ] F⦄, (∀ ⦃x : E⦄, 0 ≤ x → T x ≤ S x) →
      (∀ ⦃x : E⦄, 0 ≤ x → -T x ≤ S x) → ∀ ⦃x : E⦄, 0 ≤ x → M x ≤ S x

theorem isOperatorModulus_def {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] [Preorder F] (T M : E →L[ℝ] F) :
    IsOperatorModulus T M ↔
      (∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ M x) ∧
        (∀ ⦃x : E⦄, 0 ≤ x → T x ≤ M x) ∧
        (∀ ⦃x : E⦄, 0 ≤ x → -T x ≤ M x) ∧
        ∀ ⦃S : E →L[ℝ] F⦄, (∀ ⦃x : E⦄, 0 ≤ x → T x ≤ S x) →
          (∀ ⦃x : E⦄, 0 ≤ x → -T x ≤ S x) → ∀ ⦃x : E⦄, 0 ≤ x → M x ≤ S x := Iff.rfl

@[grind =]
theorem isOperatorModulus_iff {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] [Preorder F] {T M : E →L[ℝ] F} :
    IsOperatorModulus T M ↔
      (∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ M x) ∧
        (∀ ⦃x : E⦄, 0 ≤ x → T x ≤ M x) ∧
        (∀ ⦃x : E⦄, 0 ≤ x → -T x ≤ M x) ∧
        ∀ ⦃S : E →L[ℝ] F⦄, (∀ ⦃x : E⦄, 0 ≤ x → T x ≤ S x) →
          (∀ ⦃x : E⦄, 0 ≤ x → -T x ≤ S x) → ∀ ⦃x : E⦄, 0 ≤ x → M x ≤ S x := Iff.rfl

/-- Uniqueness of the operator modulus of `T : E →L[ℝ] F`. -/
theorem IsOperatorModulus.unique {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    [PartialOrder F] {T M₁ M₂ : E →L[ℝ] F} (h₁ : IsOperatorModulus T M₁)
    (h₂ : IsOperatorModulus T M₂) : M₁ = M₂ := by
  ext x
  have hpos {u : E} (hu : 0 ≤ u) : M₁ u = M₂ u :=
    le_antisymm (h₁.2.2.2 h₂.2.1 h₂.2.2.1 hu) (h₂.2.2.2 h₁.2.1 h₁.2.2.1 hu)
  rw [← posPart_sub_negPart x, map_sub, map_sub, hpos (posPart_nonneg x), hpos (negPart_nonneg x)]

/-- Every operator possessing an operator modulus is regular. -/
theorem IsOperatorModulus.isRegularOperator {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [Preorder E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] [Preorder F]
    [IsOrderedAddMonoid F] {T M : E →L[ℝ] F} (hM : IsOperatorModulus T M) :
    T.IsRegularOperator :=
  ⟨M, M - T, hM.1, fun _ hx ↦ sub_nonneg.mpr (hM.2.1 hx), by ext x; simp⟩

/-- Pointwise modulus domination `|T x| ≤ M |x|` whenever `IsOperatorModulus T M`. -/
theorem IsOperatorModulus.abs_apply_le {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    [IsOrderedAddMonoid F] {T M : E →L[ℝ] F} (hM : IsOperatorModulus T M) (x : E) :
    |T x| ≤ M |x| := by
  have hp1 : T x⁺ ≤ M x⁺ := hM.2.1 (posPart_nonneg x)
  have hp2 : -T x⁺ ≤ M x⁺ := hM.2.2.1 (posPart_nonneg x)
  have hn1 : T x⁻ ≤ M x⁻ := hM.2.1 (negPart_nonneg x)
  have hn2 : -T x⁻ ≤ M x⁻ := hM.2.2.1 (negPart_nonneg x)
  rw [← posPart_sub_negPart x, map_sub, posPart_sub_negPart, ← posPart_add_negPart x, map_add, abs]
  refine sup_le ?_ ?_
  · rw [sub_eq_add_neg]; exact add_le_add hp1 hn2
  · rw [neg_sub, sub_eq_add_neg]; exact (add_le_add hn1 hp2).trans_eq (add_comm _ _)

/-- Any positive continuous linear operator is its own operator modulus. -/
theorem isOperatorModulus_self_of_nonneg {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [Preorder E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] [Preorder F]
    [IsOrderedAddMonoid F] {T : E →L[ℝ] F} (hT : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T x) :
    IsOperatorModulus T T :=
  ⟨hT, fun _ _ ↦ le_rfl, fun _ hx ↦ (neg_nonpos.mpr (hT hx)).trans (hT hx),
    fun _ hTS _ _ hx ↦ hTS hx⟩

/-- The zero operator is its own operator modulus. -/
@[simp]
theorem isOperatorModulus_zero {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] [Preorder F] [IsOrderedAddMonoid F] :
    IsOperatorModulus (0 : E →L[ℝ] F) 0 :=
  isOperatorModulus_self_of_nonneg fun _ _ ↦ le_rfl

end OperatorModulusBasic

section RieszKantorovichModulus

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
  [PosSMulMono ℝ E] [HasSolidNorm E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
  [PosSMulMono ℝ F] [HasSolidNorm F]

private lemma exists_modulus_of_coneLUB (T : E →L[ℝ] F) (σ : E → F)
    (hlub : ∀ ⦃x : E⦄, 0 ≤ x → IsLUB ((fun y : E ↦ |T y|) '' Set.Icc (-x) x) (σ x))
    {C : ℝ} (hC : 0 ≤ C) (hnorm : ∀ ⦃x : E⦄, 0 ≤ x → ‖σ x‖ ≤ C * ‖x‖) :
    ∃ M : E →L[ℝ] F, IsOperatorModulus T M ∧ (∀ ⦃x : E⦄, 0 ≤ x → M x = σ x) ∧ ‖M‖ ≤ C := by
  have hzero : σ 0 = 0 := le_antisymm
    ((hlub le_rfl).2 (by
      rintro _ ⟨y, hy, rfl⟩
      obtain rfl : y = 0 := le_antisymm hy.2 (by simpa using hy.1)
      simp))
    ((hlub le_rfl).1 ⟨0, ⟨by simp, le_rfl⟩, by simp⟩)
  have hnonneg : ∀ ⦃u : E⦄, 0 ≤ u → 0 ≤ σ u := fun u hu ↦
    (hlub hu).1 ⟨0, ⟨neg_nonpos.mpr hu, hu⟩, by simp⟩
  have hadd : ∀ ⦃u v : E⦄, 0 ≤ u → 0 ≤ v → σ (u + v) = σ u + σ v := fun u v hu hv ↦ by
    refine le_antisymm ((hlub (add_nonneg hu hv)).2 ?_) ?_
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨hy₁_mem, habs_rem⟩ := abs_sub_inf_sup_neg hu y
      let y₁ := (y ⊓ u) ⊔ (-u)
      let y₂ := y - y₁
      have hy_abs : |y| ≤ u + v := sup_le hy.2 (neg_le.mp hy.1)
      have hy₂_abs : |y₂| ≤ v := by
        dsimp [y₂]; rw [habs_rem]
        exact sup_le (sub_le_iff_le_add'.mpr hy_abs) hv
      have hy₂_mem : y₂ ∈ Set.Icc (-v) v :=
        ⟨neg_le.mp ((neg_le_abs y₂).trans hy₂_abs), (le_abs_self y₂).trans hy₂_abs⟩
      have hsplit : T y = T y₁ + T y₂ := by rw [← map_add]; congr 1; dsimp [y₂]; abel
      exact (hsplit ▸ abs_add_le (T y₁) (T y₂)).trans
        (add_le_add ((hlub hu).1 ⟨y₁, hy₁_mem, rfl⟩) ((hlub hv).1 ⟨y₂, hy₂_mem, rfl⟩))
    · have hpair : ∀ y₁ ∈ Set.Icc (-u) u, ∀ y₂ ∈ Set.Icc (-v) v,
          |T y₁| + |T y₂| ≤ σ (u + v) := fun y₁ hy₁ y₂ hy₂ ↦ by
        have hsum_mem : y₁ + y₂ ∈ Set.Icc (-(u + v)) (u + v) :=
          ⟨by rw [neg_add]; exact add_le_add hy₁.1 hy₂.1, add_le_add hy₁.2 hy₂.2⟩
        have hdiff_mem : y₁ - y₂ ∈ Set.Icc (-(u + v)) (u + v) :=
          ⟨by rw [neg_add, sub_eq_add_neg]; exact add_le_add hy₁.1 (neg_le_neg hy₂.2),
            by rw [sub_eq_add_neg]; exact add_le_add hy₁.2 (neg_le.mp hy₂.1)⟩
        calc |T y₁| + |T y₂| ≤ |T y₁ + T y₂| ⊔ |T y₁ - T y₂| := abs_add_abs_le_sup_abs _ _
          _ = |T (y₁ + y₂)| ⊔ |T (y₁ - y₂)| := by rw [← map_add, ← map_sub]
          _ ≤ σ (u + v) := sup_le ((hlub (add_nonneg hu hv)).1 ⟨y₁ + y₂, hsum_mem, rfl⟩)
              ((hlub (add_nonneg hu hv)).1 ⟨y₁ - y₂, hdiff_mem, rfl⟩)
      have h1 : ∀ y₂ ∈ Set.Icc (-v) v, σ u + |T y₂| ≤ σ (u + v) := fun y₂ hy₂ ↦
        add_le_of_le_sub_right ((hlub hu).2 fun _ ⟨y₁, hy₁, hr⟩ ↦
          hr ▸ le_sub_iff_add_le.mpr (hpair y₁ hy₁ y₂ hy₂))
      have h2 : σ v ≤ σ (u + v) - σ u := (hlub hv).2 fun _ ⟨y₂, hy₂, hr⟩ ↦
        hr ▸ le_sub_iff_add_le'.mpr (h1 y₂ hy₂)
      exact add_comm (σ v) (σ u) ▸ le_sub_iff_add_le.mp h2
  have hsmul : ∀ ⦃c : ℝ⦄, 0 ≤ c → ∀ ⦃u : E⦄, 0 ≤ u → σ (c • u) = c • σ u := fun c hc u hu ↦ by
    rcases hc.eq_or_lt with rfl | hcpos
    · simp [hzero]
    · refine le_antisymm ((hlub (smul_nonneg hcpos.le hu)).2 ?_) ?_
      · rintro _ ⟨y, hy, rfl⟩
        have hy_mem : c⁻¹ • y ∈ Set.Icc (-u) u :=
          ⟨by
            have h1 := smul_le_smul_of_nonneg_left hy.1 (inv_nonneg.mpr hcpos.le)
            rwa [smul_neg, inv_smul_smul₀ hcpos.ne'] at h1,
           by
            have h1 := smul_le_smul_of_nonneg_left hy.2 (inv_nonneg.mpr hcpos.le)
            rwa [inv_smul_smul₀ hcpos.ne'] at h1⟩
        have heq : |T y| = c • |T (c⁻¹ • y)| := by
          conv_lhs => rw [← smul_inv_smul₀ hcpos.ne' y, map_smul, abs_smul_real, abs_of_pos hcpos]
        exact heq.trans_le
          (smul_le_smul_of_nonneg_left ((hlub hu).1 ⟨c⁻¹ • y, hy_mem, rfl⟩) hcpos.le)
      · have hle : σ u ≤ c⁻¹ • σ (c • u) := (hlub hu).2 <| by
          rintro _ ⟨z, hz, rfl⟩
          have hz_mem : c • z ∈ Set.Icc (-(c • u)) (c • u) :=
            ⟨by rw [← smul_neg]; exact smul_le_smul_of_nonneg_left hz.1 hcpos.le,
              smul_le_smul_of_nonneg_left hz.2 hcpos.le⟩
          have h1 : c⁻¹ • |T (c • z)| ≤ c⁻¹ • σ (c • u) :=
            smul_le_smul_of_nonneg_left
              ((hlub (smul_nonneg hcpos.le hu)).1 ⟨c • z, hz_mem, rfl⟩) (inv_nonneg.mpr hcpos.le)
          rwa [map_smul, abs_smul_real, abs_of_pos hcpos, inv_smul_smul₀ hcpos.ne'] at h1
        simpa [smul_inv_smul₀ hcpos.ne'] using smul_le_smul_of_nonneg_left hle hcpos.le
  obtain ⟨M, hM_eq, hM_norm⟩ :=
    exists_extendConeBoundedCLM σ hzero hnonneg hadd hsmul hC hnorm
  refine ⟨M, ⟨fun x hx ↦ hM_eq hx ▸ hnonneg hx,
    fun x hx ↦ hM_eq hx ▸ (le_abs_self (T x)).trans
      ((hlub hx).1 ⟨x, ⟨neg_le_self hx, le_rfl⟩, rfl⟩),
    fun x hx ↦ hM_eq hx ▸ (neg_le_abs (T x)).trans
      ((hlub hx).1 ⟨x, ⟨neg_le_self hx, le_rfl⟩, rfl⟩),
    fun S hTS hnegTS x hx ↦ ?_⟩, hM_eq, hM_norm⟩
  rw [hM_eq hx]
  refine (hlub hx).2 ?_
  rintro _ ⟨y, hy, rfl⟩
  have hS0 : ∀ ⦃z : E⦄, 0 ≤ z → 0 ≤ S z := fun z hz ↦ by
    have h2 : (0 : F) ≤ (2 : ℝ) • S z := by
      rw [two_smul]; simpa using add_le_add (hTS hz) (hnegTS hz)
    simpa using smul_le_smul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2⁻¹)
  have hle_abs : S |y| ≤ S x := monotone_of_map_nonneg S hS0 (sup_le hy.2 (neg_le.mp hy.1))
  refine sup_le ?_ ?_
  · calc T y = T y⁺ + (-T y⁻) := by rw [← sub_eq_add_neg, ← map_sub, posPart_sub_negPart]
      _ ≤ S y⁺ + S y⁻ := add_le_add (hTS (posPart_nonneg y)) (hnegTS (negPart_nonneg y))
      _ = S |y| := by rw [← map_add, posPart_add_negPart]
      _ ≤ S x := hle_abs
  · calc -T y = -T y⁺ + T y⁻ := by
          conv_lhs => rw [← posPart_sub_negPart y, map_sub, neg_sub, sub_eq_add_neg, add_comm]
      _ ≤ S y⁺ + S y⁻ := add_le_add (hnegTS (posPart_nonneg y)) (hTS (negPart_nonneg y))
      _ = S |y| := by rw [← map_add, posPart_add_negPart]
      _ ≤ S x := hle_abs

variable [HasOrderContinuousNorm F]

/-- **Riesz–Kantorovich operator modulus**: every regular continuous linear operator
`T : E →L[ℝ] F` into a real Banach lattice `F` with order-continuous norm possesses a unique
operator modulus `M : E →L[ℝ] F` satisfying `IsLUB ((fun y ↦ |T y|) '' Set.Icc (-x) x) (M x)` for
all `0 ≤ x`. -/
theorem exists_modulus_of_isRegularOperator {T : E →L[ℝ] F} (hT : T.IsRegularOperator) :
    ∃ M : E →L[ℝ] F, IsOperatorModulus T M ∧
      ∀ ⦃x : E⦄, 0 ≤ x → IsLUB ((fun y : E ↦ |T y|) '' Set.Icc (-x) x) (M x) := by
  classical
  obtain ⟨T₁, T₂, hT₁, hT₂, hTeq⟩ := hT
  let B : E →L[ℝ] F := T₁ + T₂
  have hdom : ∀ ⦃x : E⦄, 0 ≤ x → ∀ w ∈ (fun y : E ↦ |T y|) '' Set.Icc (-x) x, w ≤ B x := by
    intro x _; rintro _ ⟨y, hy, rfl⟩; subst hTeq
    have hy_abs : |y| ≤ x := sup_le hy.2 (neg_le.mp hy.1)
    have hm₁ := monotone_of_map_nonneg T₁ hT₁
    have hm₂ := monotone_of_map_nonneg T₂ hT₂
    calc |(T₁ - T₂) y| ≤ |T₁ y| + |T₂ y| := by
          simpa [sub_eq_add_neg] using abs_add_le (T₁ y) (-T₂ y)
      _ ≤ T₁ x + T₂ x := add_le_add
          ((sup_le (hm₁ (le_abs_self y)) (map_neg T₁ y ▸ hm₁ (neg_le_abs y))).trans (hm₁ hy_abs))
          ((sup_le (hm₂ (le_abs_self y)) (map_neg T₂ y ▸ hm₂ (neg_le_abs y))).trans (hm₂ hy_abs))
  have hex : ∀ x : E, 0 ≤ x → ∃ u : F, IsLUB ((fun y : E ↦ |T y|) '' Set.Icc (-x) x) u :=
    fun x hx ↦ exists_isLUB_of_bddAbove_of_hasOrderContinuousNorm
      ⟨0, 0, ⟨neg_nonpos.mpr hx, hx⟩, by simp⟩ ⟨B x, hdom hx⟩
  let σ : E → F := fun x ↦ if hx : 0 ≤ x then Classical.choose (hex x hx) else 0
  have hlub : ∀ ⦃x : E⦄, 0 ≤ x → IsLUB ((fun y : E ↦ |T y|) '' Set.Icc (-x) x) (σ x) :=
    fun x hx ↦ by dsimp [σ]; split_ifs; exact Classical.choose_spec (hex x hx)
  have hnorm : ∀ ⦃x : E⦄, 0 ≤ x → ‖σ x‖ ≤ ‖B‖ * ‖x‖ := fun x hx ↦
    (norm_le_norm_of_nonneg_of_le ((hlub hx).1 ⟨0, ⟨neg_nonpos.mpr hx, hx⟩, by simp⟩)
      ((hlub hx).2 (hdom hx))).trans (B.le_opNorm x)
  obtain ⟨M, hMod, hM_eq, _⟩ := exists_modulus_of_coneLUB T σ hlub (norm_nonneg B) hnorm
  exact ⟨M, hMod, fun x hx ↦ hM_eq hx ▸ hlub hx⟩

/-- The canonical Riesz–Kantorovich modulus `|T| : E →L[ℝ] F` of a regular operator
`T : E →L[ℝ] F` into a real Banach lattice `F` with order-continuous norm. -/
noncomputable def modulusOfRegular {T : E →L[ℝ] F} (hT : T.IsRegularOperator) : E →L[ℝ] F :=
  Classical.choose (exists_modulus_of_isRegularOperator hT)

theorem modulusOfRegular_spec {T : E →L[ℝ] F} (hT : T.IsRegularOperator) :
    IsOperatorModulus T (modulusOfRegular hT) ∧
      ∀ ⦃x : E⦄, 0 ≤ x → IsLUB ((fun y : E ↦ |T y|) '' Set.Icc (-x) x) (modulusOfRegular hT x) :=
  Classical.choose_spec (exists_modulus_of_isRegularOperator hT)

theorem isOperatorModulus_modulusOfRegular {T : E →L[ℝ] F} (hT : T.IsRegularOperator) :
    IsOperatorModulus T (modulusOfRegular hT) := (modulusOfRegular_spec hT).1

theorem isLUB_modulusOfRegular_of_nonneg {T : E →L[ℝ] F} (hT : T.IsRegularOperator)
    {x : E} (hx : 0 ≤ x) :
    IsLUB ((fun y : E ↦ |T y|) '' Set.Icc (-x) x) (modulusOfRegular hT x) :=
  (modulusOfRegular_spec hT).2 hx

theorem modulusOfRegular_nonneg {T : E →L[ℝ] F} (hT : T.IsRegularOperator) {x : E} (hx : 0 ≤ x) :
    0 ≤ modulusOfRegular hT x := (isOperatorModulus_modulusOfRegular hT).1 hx

theorem le_modulusOfRegular {T : E →L[ℝ] F} (hT : T.IsRegularOperator) {x : E} (hx : 0 ≤ x) :
    T x ≤ modulusOfRegular hT x := (isOperatorModulus_modulusOfRegular hT).2.1 hx

theorem neg_le_modulusOfRegular {T : E →L[ℝ] F} (hT : T.IsRegularOperator) {x : E} (hx : 0 ≤ x) :
    -T x ≤ modulusOfRegular hT x := (isOperatorModulus_modulusOfRegular hT).2.2.1 hx

theorem abs_apply_le_modulusOfRegular {T : E →L[ℝ] F} (hT : T.IsRegularOperator) (x : E) :
    |T x| ≤ modulusOfRegular hT |x| := (isOperatorModulus_modulusOfRegular hT).abs_apply_le x

theorem modulusOfRegular_eq_of_isOperatorModulus {T M : E →L[ℝ] F} (hT : T.IsRegularOperator)
    (hM : IsOperatorModulus T M) : modulusOfRegular hT = M :=
  (isOperatorModulus_modulusOfRegular hT).unique hM

theorem modulusOfRegular_eq_self_of_nonneg {T : E →L[ℝ] F} (hT : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T x) :
    modulusOfRegular ⟨T, 0, hT, fun _ _ ↦ le_rfl, (sub_zero T).symm⟩ = T :=
  modulusOfRegular_eq_of_isOperatorModulus _ (isOperatorModulus_self_of_nonneg hT)

@[simp]
theorem modulusOfRegular_zero (h0 : (0 : E →L[ℝ] F).IsRegularOperator) :
    modulusOfRegular h0 = 0 :=
  modulusOfRegular_eq_of_isOperatorModulus h0 isOperatorModulus_zero

end RieszKantorovichModulus

/-! ### 4. Lozanovsky's Order-Continuous Operator Norm Criterion (`thm:blo-lm-lozanovsky`) -/

section Lozanovsky

/-- An operator `T : E →L[ℝ] F` has *order-continuous operator norm* if `T` possesses an operator
modulus `M` (`IsOperatorModulus T M`) such that every nonempty family `𝒟 ⊆ [0, M]` that is
downward-directed in the `E_+`-cone order and has greatest lower bound `0` among regular operators
satisfies `∀ ε > 0, ∃ S ∈ 𝒟, ‖S‖ ≤ ε`. -/
def HasOrderContinuousOpNorm {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] [Preorder F]
    (T : E →L[ℝ] F) : Prop :=
  ∃ M : E →L[ℝ] F, IsOperatorModulus T M ∧
    ∀ ⦃𝒟 : Set (E →L[ℝ] F)⦄, 𝒟.Nonempty →
      (∀ S ∈ 𝒟, (∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ S x) ∧ (∀ ⦃x : E⦄, 0 ≤ x → S x ≤ M x)) →
      (∀ S₁ ∈ 𝒟, ∀ S₂ ∈ 𝒟, ∃ S₃ ∈ 𝒟,
        (∀ ⦃x : E⦄, 0 ≤ x → S₃ x ≤ S₁ x) ∧ (∀ ⦃x : E⦄, 0 ≤ x → S₃ x ≤ S₂ x)) →
      (∀ L : E →L[ℝ] F, L.IsRegularOperator →
        (∀ S ∈ 𝒟, ∀ ⦃x : E⦄, 0 ≤ x → L x ≤ S x) → ∀ ⦃x : E⦄, 0 ≤ x → L x ≤ 0) →
      ∀ ε > 0, ∃ S ∈ 𝒟, ‖S‖ ≤ ε

theorem hasOrderContinuousOpNorm_def {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] [Preorder F] (T : E →L[ℝ] F) :
    T.HasOrderContinuousOpNorm ↔ ∃ M : E →L[ℝ] F, IsOperatorModulus T M ∧
      ∀ ⦃𝒟 : Set (E →L[ℝ] F)⦄, 𝒟.Nonempty →
        (∀ S ∈ 𝒟, (∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ S x) ∧ (∀ ⦃x : E⦄, 0 ≤ x → S x ≤ M x)) →
        (∀ S₁ ∈ 𝒟, ∀ S₂ ∈ 𝒟, ∃ S₃ ∈ 𝒟,
          (∀ ⦃x : E⦄, 0 ≤ x → S₃ x ≤ S₁ x) ∧ (∀ ⦃x : E⦄, 0 ≤ x → S₃ x ≤ S₂ x)) →
        (∀ L : E →L[ℝ] F, L.IsRegularOperator →
          (∀ S ∈ 𝒟, ∀ ⦃x : E⦄, 0 ≤ x → L x ≤ S x) → ∀ ⦃x : E⦄, 0 ≤ x → L x ≤ 0) →
        ∀ ε > 0, ∃ S ∈ 𝒟, ‖S‖ ≤ ε := Iff.rfl

@[grind =]
theorem hasOrderContinuousOpNorm_iff {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] [Preorder F] {T : E →L[ℝ] F} :
    T.HasOrderContinuousOpNorm ↔ ∃ M : E →L[ℝ] F, IsOperatorModulus T M ∧
      ∀ ⦃𝒟 : Set (E →L[ℝ] F)⦄, 𝒟.Nonempty →
        (∀ S ∈ 𝒟, (∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ S x) ∧ (∀ ⦃x : E⦄, 0 ≤ x → S x ≤ M x)) →
        (∀ S₁ ∈ 𝒟, ∀ S₂ ∈ 𝒟, ∃ S₃ ∈ 𝒟,
          (∀ ⦃x : E⦄, 0 ≤ x → S₃ x ≤ S₁ x) ∧ (∀ ⦃x : E⦄, 0 ≤ x → S₃ x ≤ S₂ x)) →
        (∀ L : E →L[ℝ] F, L.IsRegularOperator →
          (∀ S ∈ 𝒟, ∀ ⦃x : E⦄, 0 ≤ x → L x ≤ S x) → ∀ ⦃x : E⦄, 0 ≤ x → L x ≤ 0) →
        ∀ ε > 0, ∃ S ∈ 𝒟, ‖S‖ ≤ ε := Iff.rfl

@[simp]
theorem hasOrderContinuousOpNorm_zero {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [PartialOrder F] [IsOrderedAddMonoid F] : (0 : E →L[ℝ] F).HasOrderContinuousOpNorm := by
  refine ⟨0, isOperatorModulus_zero, fun 𝒟 hne hsub _ _ ε hε ↦ ?_⟩
  obtain ⟨S, hS⟩ := hne
  have hS0 : S = 0 := by
    ext x
    have hp : ∀ {u : E}, 0 ≤ u → S u = 0 := fun {u} hu ↦
      le_antisymm ((hsub S hS).2 hu) ((hsub S hS).1 hu)
    rw [← posPart_sub_negPart x, map_sub, hp (posPart_nonneg x), hp (negPart_nonneg x),
      sub_zero, zero_apply]
  exact ⟨S, hS, by rw [hS0, norm_zero]; exact hε.le⟩

section LozanovskyForward

private lemma mem_orderContinuousPart_of_isLWeaklyCompactOperator {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F]
    {M : E →L[ℝ] F} (hLwc : M.IsLWeaklyCompactOperator) (x : E) :
    M x ∈ orderContinuousPart F := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [map_zero]; exact (orderContinuousPart F).zero_mem
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hunit : ‖x‖⁻¹ • x ∈ Metric.closedBall (0 : E) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
        inv_mul_cancel₀ hpos.ne']
    have hsmul := (orderContinuousPart F).smul_mem ‖x‖
      (hLwc.subset_orderContinuousPart ⟨‖x‖⁻¹ • x, hunit, rfl⟩)
    rwa [map_smul, smul_inv_smul₀ hpos.ne'] at hsmul

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
  [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
  [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F]

/-- Forward direction of Lozanovsky's theorem (valid in any complete Banach lattice `F` without
requiring `HasOrderContinuousNorm F` globally): if `IsOperatorModulus T M` and `M` is both
L-weakly compact and M-weakly compact, then `T.HasOrderContinuousOpNorm`. -/
theorem hasOrderContinuousOpNorm_of_isOperatorModulus {T M : E →L[ℝ] F}
    (hMod : IsOperatorModulus T M) (hLwc : M.IsLWeaklyCompactOperator)
    (hMwc : M.IsMWeaklyCompactOperator) : T.HasOrderContinuousOpNorm := by
  classical
  refine ⟨M, hMod, fun 𝒟 hne hsub hdir hglb ε hε ↦ ?_⟩
  have hMmono := monotone_of_map_nonneg M hMod.1
  obtain ⟨r, x_fin, _, happrox⟩ := exists_le_solidSeminorm_sub_posPart
    (A := Metric.closedBall (0 : E) 1) isBounded_closedBall (ρ := fun x ↦ ‖M |x|‖)
    (fun x y ↦ (norm_le_norm_of_nonneg_of_le (hMod.1 (abs_nonneg _))
      (hMmono (abs_add_le x y))).trans (by rw [map_add]; exact norm_add_le _ _))
    (fun x y hxy ↦ norm_le_norm_of_nonneg_of_le (hMod.1 (abs_nonneg x)) (hMmono hxy))
    ⟨‖M‖, norm_nonneg M, fun x ↦ (M.le_opNorm |x|).trans_eq (by rw [norm_abs_eq_norm])⟩
    (fun d hd hdisj ↦ hMwc hdisj.abs <| isBounded_iff_forall_norm_le.mpr ⟨1, by
      rintro _ ⟨n, rfl⟩; obtain ⟨z, hz, hdz⟩ := hd n
      exact (norm_abs_eq_norm _).trans_le
        ((HasSolidNorm.solid hdz).trans (mem_closedBall_zero_iff.mp hz))⟩)
    (half_pos hε)
  let u : E := (4 : ℝ) ^ r • ∑ j : Fin r, |x_fin j|
  have hu0 : 0 ≤ u := smul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hmem_oc : ∀ S ∈ 𝒟, ∀ ⦃x : E⦄, 0 ≤ x → S x ∈ orderContinuousPart F :=
    fun S hS x hx ↦ orderContinuousPart_solid
      (mem_orderContinuousPart_of_isLWeaklyCompactOperator hLwc x)
      ((abs_of_nonneg ((hsub S hS).1 hx)).trans_le (((hsub S hS).2 hx).trans (le_abs_self (M x))))
  let A_set : ∀ (x : E), 0 ≤ x → Set (orderContinuousPart F) := fun x _ ↦
    {w : orderContinuousPart F | ∃ S ∈ 𝒟, (w : F) = S x}
  have hAne : ∀ {x : E} (hx : 0 ≤ x), (A_set x hx).Nonempty := fun {x} hx ↦ by
    obtain ⟨S₀, hS₀⟩ := hne; exact ⟨⟨S₀ x, hmem_oc S₀ hS₀ hx⟩, S₀, hS₀, rfl⟩
  have hAbdd : ∀ {x : E} (hx : 0 ≤ x), BddBelow (A_set x hx) := fun {x} hx ↦
    ⟨0, fun w ⟨S, hS, hw⟩ ↦
      Subtype.coe_le_coe.mp (by change (0 : F) ≤ w.val; rw [hw]; exact (hsub S hS).1 hx)⟩
  have hex_glb : ∀ (x : E) (hx : 0 ≤ x), ∃ l : orderContinuousPart F, IsGLB (A_set x hx) l :=
    fun x hx ↦ exists_isGLB_of_bddBelow_of_hasOrderContinuousNorm (hAne hx) (hAbdd hx)
  let τ' : ∀ (x : E), 0 ≤ x → orderContinuousPart F := fun x hx ↦ Classical.choose (hex_glb x hx)
  have hτ'_spec : ∀ {x : E} (hx : 0 ≤ x), IsGLB (A_set x hx) (τ' x hx) :=
    fun {x} hx ↦ Classical.choose_spec (hex_glb x hx)
  have hτ'_le_S : ∀ S ∈ 𝒟, ∀ {x : E} (hx : 0 ≤ x), (τ' x hx : F) ≤ S x :=
    fun S hS {x} hx ↦ Subtype.coe_le_coe.mpr
      ((hτ'_spec hx).1 (show ⟨S x, hmem_oc S hS hx⟩ ∈ A_set x hx from ⟨S, hS, rfl⟩))
  have hτ'_ge : ∀ {x : E} (hx : 0 ≤ x) (b : orderContinuousPart F),
      (∀ S ∈ 𝒟, (b : F) ≤ S x) → (b : F) ≤ (τ' x hx : F) :=
    fun {x} hx b hb ↦ Subtype.coe_le_coe.mpr
      ((hτ'_spec hx).2 fun w ⟨S, hS, hw⟩ ↦ Subtype.coe_le_coe.mp (hw ▸ hb S hS))
  let τ : E → F := fun x ↦ if hx : 0 ≤ x then (τ' x hx : F) else 0
  have hτ_eq : ∀ {x : E} (hx : 0 ≤ x), τ x = (τ' x hx : F) := fun {x} hx ↦ by
    dsimp [τ]; split_ifs; rfl
  have hτ_nonneg : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ τ x := fun x hx ↦
    hτ_eq hx ▸ hτ'_ge hx 0 fun S hS ↦ (hsub S hS).1 hx
  have hτ_zero : τ 0 = 0 := by
    obtain ⟨S₀, hS₀⟩ := hne
    exact le_antisymm (by simpa [hτ_eq le_rfl] using hτ'_le_S S₀ hS₀ le_rfl) (hτ_nonneg le_rfl)
  have hτ_add : ∀ ⦃x y : E⦄, 0 ≤ x → 0 ≤ y → τ (x + y) = τ x + τ y := fun x y hx hy ↦ by
    have hxy := add_nonneg hx hy
    rw [hτ_eq hxy, hτ_eq hx, hτ_eq hy]
    refine le_antisymm ?_ (hτ'_ge hxy (τ' x hx + τ' y hy) fun S hS ↦
      (map_add S x y).symm ▸ add_le_add (hτ'_le_S S hS hx) (hτ'_le_S S hS hy))
    have hpair : ∀ S₁ ∈ 𝒟, ∀ S₂ ∈ 𝒟, (τ' (x + y) hxy : F) ≤ S₁ x + S₂ y := fun S₁ hS₁ S₂ hS₂ ↦ by
      obtain ⟨S₃, hS₃, h₃₁, h₃₂⟩ := hdir S₁ hS₁ S₂ hS₂
      exact (hτ'_le_S S₃ hS₃ hxy).trans ((map_add S₃ x y).trans_le (add_le_add (h₃₁ hx) (h₃₂ hy)))
    have h1 : ∀ S₂ ∈ 𝒟, (τ' (x + y) hxy : F) - S₂ y ≤ (τ' x hx : F) := fun S₂ hS₂ ↦
      hτ'_ge hx (τ' (x + y) hxy - ⟨S₂ y, hmem_oc S₂ hS₂ hy⟩) fun S₁ hS₁ ↦
        sub_le_iff_le_add.mpr (hpair S₁ hS₁ S₂ hS₂)
    exact le_add_of_sub_left_le <| hτ'_ge hy (τ' (x + y) hxy - τ' x hx) fun S₂ hS₂ ↦
      sub_le_iff_le_add'.mpr (sub_le_iff_le_add.mp (h1 S₂ hS₂))
  have hτ_smul : ∀ ⦃c : ℝ⦄, 0 ≤ c → ∀ ⦃x : E⦄, 0 ≤ x → τ (c • x) = c • τ x := fun c hc x hx ↦ by
    rcases hc.eq_or_lt with rfl | hcpos
    · simp [hτ_zero]
    · have hle_gen : ∀ {a : ℝ} (ha : 0 < a) {z : E} (hz : 0 ≤ z), a • τ z ≤ τ (a • z) :=
        fun {a} ha {z} hz ↦ by
          have haz := smul_nonneg ha.le hz
          rw [hτ_eq hz, hτ_eq haz]
          exact hτ'_ge haz (a • τ' z hz) fun S hS ↦
            (map_smul S a z).symm ▸ smul_le_smul_of_nonneg_left (hτ'_le_S S hS hz) ha.le
      refine le_antisymm ?_ (hle_gen hcpos hx)
      have hinv := hle_gen (inv_pos.mpr hcpos) (smul_nonneg hcpos.le hx)
      rw [inv_smul_smul₀ hcpos.ne'] at hinv
      simpa [smul_inv_smul₀ hcpos.ne'] using smul_le_smul_of_nonneg_left hinv hcpos.le
  have hτ_norm : ∀ ⦃x : E⦄, 0 ≤ x → ‖τ x‖ ≤ ‖M‖ * ‖x‖ := fun x hx ↦ by
    obtain ⟨S₀, hS₀⟩ := hne
    exact (norm_le_norm_of_nonneg_of_le (hτ_nonneg hx)
      ((hτ_eq hx ▸ hτ'_le_S S₀ hS₀ hx).trans ((hsub S₀ hS₀).2 hx))).trans (M.le_opNorm x)
  obtain ⟨L, hL_eq, _⟩ :=
    exists_extendConeBoundedCLM τ hτ_zero hτ_nonneg hτ_add hτ_smul (norm_nonneg M) hτ_norm
  have hL_reg : L.IsRegularOperator :=
    ⟨L, 0, fun x hx ↦ hL_eq hx ▸ hτ_nonneg hx, fun _ _ ↦ le_rfl, (sub_zero L).symm⟩
  have hL_le_zero : ∀ ⦃x : E⦄, 0 ≤ x → L x ≤ 0 :=
    hglb L hL_reg fun S hS x hx ↦ hL_eq hx ▸ hτ_eq hx ▸ hτ'_le_S S hS hx
  have hτ'_u_zero : τ' u hu0 = 0 := Subtype.ext <|
    le_antisymm (hτ_eq hu0 ▸ hL_eq hu0 ▸ hL_le_zero hu0) (hτ_eq hu0 ▸ hτ_nonneg hu0)
  have hAu_dir : DirectedOn (· ≥ ·) (A_set u hu0) := by
    rintro _ ⟨S₁, hS₁, hw₁⟩ _ ⟨S₂, hS₂, hw₂⟩
    obtain ⟨S₃, hS₃, h₃₁, h₃₂⟩ := hdir S₁ hS₁ S₂ hS₂
    exact ⟨⟨S₃ u, hmem_oc S₃ hS₃ hu0⟩, ⟨S₃, hS₃, rfl⟩,
      Subtype.coe_le_coe.mp (hw₁ ▸ h₃₁ hu0), Subtype.coe_le_coe.mp (hw₂ ▸ h₃₂ hu0)⟩
  have hsInf0 : sInf ((fun w : orderContinuousPart F ↦ ‖w‖) '' A_set u hu0) = 0 :=
    (hasOrderContinuousNorm_iff_forall_isGLB_zero (E := orderContinuousPart F)).mp inferInstance
      (hAne hu0) hAu_dir (hτ'_u_zero ▸ hτ'_spec hu0)
  obtain ⟨_, ⟨w₀, ⟨S₀, hS₀, hw₀⟩, rfl⟩, hw₀_lt⟩ := exists_lt_of_csInf_lt
    ((hAne hu0).image _) (hsInf0 ▸ half_pos hε)
  have hS₀u_norm : ‖S₀ u‖ ≤ ε / 2 := by have : ‖w₀‖ = ‖S₀ u‖ := hw₀ ▸ rfl; linarith
  refine ⟨S₀, hS₀, S₀.opNorm_le_bound hε.le fun x ↦ ?_⟩
  rcases eq_or_ne ‖x‖ 0 with hx0 | hx0
  · rw [hx0, mul_zero, norm_eq_zero.mp hx0, map_zero, norm_zero]
  · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
    let z : E := ‖x‖⁻¹ • x
    have hz_ball : z ∈ Metric.closedBall (0 : E) 1 := by
      dsimp [z]; rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hxpos), inv_mul_cancel₀ hx0]
    have hS₀_mono := monotone_of_map_nonneg S₀ (hsub S₀ hS₀).1
    have habs_S₀ : |S₀ z| ≤ S₀ u + M ((|z| - u)⁺) := calc
      |S₀ z| ≤ S₀ |z| := sup_le (hS₀_mono (le_abs_self z)) (map_neg S₀ z ▸ hS₀_mono (neg_le_abs z))
      _ ≤ S₀ (u + (|z| - u)⁺) := hS₀_mono (le_add_of_sub_left_le (le_posPart _))
      _ = S₀ u + S₀ ((|z| - u)⁺) := map_add S₀ _ _
      _ ≤ S₀ u + M ((|z| - u)⁺) := add_le_add_right ((hsub S₀ hS₀).2 (posPart_nonneg _)) _
    have hrem : ‖M ((|z| - u)⁺)‖ ≤ ε / 2 := by
      simpa only [abs_of_nonneg (posPart_nonneg _)] using happrox z hz_ball
    have hSz_norm : ‖S₀ z‖ ≤ ε :=
      ((HasSolidNorm.solid (habs_S₀.trans (le_abs_self _))).trans (norm_add_le _ _)).trans
        (by linarith)
    dsimp [z] at hSz_norm
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos),
      inv_mul_le_iff₀ hxpos] at hSz_norm
    exact hSz_norm.trans_eq (mul_comm _ _)

end LozanovskyForward

section LozanovskyConverse

private lemma opNorm_mono_of_nonneg {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [HasSolidNorm F]
    {A B : E →L[ℝ] F} (hA : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ A x) (hAB : ∀ ⦃x : E⦄, 0 ≤ x → A x ≤ B x) :
    ‖A‖ ≤ ‖B‖ := by
  have hB : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ B x := fun x hx ↦ (hA hx).trans (hAB hx)
  rw [opNorm_eq_sSup_nonneg_closedBall A hA, opNorm_eq_sSup_nonneg_closedBall B hB]
  refine csSup_le (nonempty_norm_image_nonneg_closedBall A) ?_
  rintro _ ⟨x, hx0, hx1, rfl⟩
  exact (norm_le_norm_of_nonneg_of_le (hA hx0) (hAB hx0)).trans
    (le_csSup (bddAbove_norm_image_nonneg_closedBall B) ⟨x, hx0, hx1, rfl⟩)

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
  [PosSMulMono ℝ E] [HasSolidNorm E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
  [PosSMulMono ℝ F] [HasSolidNorm F] [HasOrderContinuousNorm F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- Domain carrier projection existence: for `S ≥ 0` and `w ≥ 0` in `E`, there exists
`P : E →L[ℝ] F` such that `P x = lim_{m → ∞} S (x ⊓ m • w)` for all `x ≥ 0`. -/
theorem exists_domainCarrierOp (S : E →L[ℝ] F) (hS : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ S x)
    {w : E} (hw : 0 ≤ w) :
    ∃ P : E →L[ℝ] F, ∀ ⦃x : E⦄, 0 ≤ x → Tendsto (fun m : ℕ ↦ S (x ⊓ m • w)) atTop (𝓝 (P x)) := by
  classical
  have hSmono := monotone_of_map_nonneg S hS
  have hex : ∀ x : E, 0 ≤ x → ∃ v : F, Tendsto (fun m : ℕ ↦ S (x ⊓ m • w)) atTop (𝓝 v) :=
    fun x _ ↦ tendsto_of_monotone_bddAbove_of_hasOrderContinuousNorm
      (fun m n hmn ↦ hSmono (inf_le_inf_left x (nsmul_le_nsmul_left hw hmn)))
      ⟨S x, by rintro _ ⟨m, rfl⟩; exact hSmono inf_le_left⟩
  let σ : E → F := fun x ↦ if hx : 0 ≤ x then Classical.choose (hex x hx) else 0
  have hlim : ∀ {x : E} (hx : 0 ≤ x), Tendsto (fun m : ℕ ↦ S (x ⊓ m • w)) atTop (𝓝 (σ x)) :=
    fun {x} hx ↦ by dsimp [σ]; split_ifs; exact Classical.choose_spec (hex x hx)
  have hzero : σ 0 = 0 := tendsto_nhds_unique (hlim le_rfl)
    (tendsto_const_nhds.congr fun m ↦ by simp [nsmul_nonneg hw m])
  have hnonneg : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ σ x := fun x hx ↦
    ge_of_tendsto' (hlim hx) fun m ↦ hS (le_inf hx (nsmul_nonneg hw m))
  have hle_S : ∀ ⦃x : E⦄, 0 ≤ x → σ x ≤ S x := fun x hx ↦
    le_of_tendsto' (hlim hx) fun _ ↦ hSmono inf_le_left
  have hadd : ∀ ⦃x y : E⦄, 0 ≤ x → 0 ≤ y → σ (x + y) = σ x + σ y := fun x y hx hy ↦ by
    have hxy := hlim (add_nonneg hx hy)
    have hsum := (hlim hx).add (hlim hy)
    refine le_antisymm
      (le_of_tendsto_of_tendsto hxy hsum <| Eventually.of_forall fun m ↦ by
        simpa only [map_add] using hSmono (add_inf_le_add_inf hx hy (nsmul_nonneg hw m))) ?_
    have hxy2 : Tendsto (fun m : ℕ ↦ S ((x + y) ⊓ (2 * m) • w)) atTop (𝓝 (σ (x + y))) :=
      hxy.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩)
    exact le_of_tendsto_of_tendsto hsum hxy2 <| Eventually.of_forall fun m ↦ by
      change S (x ⊓ m • w) + S (y ⊓ m • w) ≤ S ((x + y) ⊓ (2 * m) • w)
      rw [← map_add]; refine hSmono (le_inf (add_le_add inf_le_left inf_le_left) ?_)
      rw [two_mul, add_nsmul]; exact add_le_add inf_le_right inf_le_right
  have hsmul : ∀ ⦃c : ℝ⦄, 0 ≤ c → ∀ ⦃x : E⦄, 0 ≤ x → σ (c • x) = c • σ x := fun c hc x hx ↦ by
    rcases hc.eq_or_lt with rfl | hcpos
    · simp [hzero]
    · have hle_gen : ∀ {a : ℝ} (ha : 0 < a) {z : E} (hz : 0 ≤ z), a • σ z ≤ σ (a • z) :=
        fun {a} ha {z} hz ↦ by
          obtain ⟨k, hk⟩ := exists_nat_ge a
          have hk0 : 0 < k := by
            by_contra h0; push Not at h0; have hk' : k = 0 := by omega
            rw [hk'] at hk; norm_cast at hk; linarith
          have h1 : Tendsto (fun m : ℕ ↦ a • S (z ⊓ m • w)) atTop (𝓝 (a • σ z)) :=
            (hlim hz).const_smul a
          have h2 : Tendsto (fun m : ℕ ↦ S ((a • z) ⊓ (k * m) • w)) atTop (𝓝 (σ (a • z))) :=
            (hlim (smul_nonneg ha.le hz)).comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦
              (by simpa using hm : N ≤ 1 * m).trans (Nat.mul_le_mul_right m hk0)⟩)
          refine le_of_tendsto_of_tendsto h1 h2 <| Eventually.of_forall fun m ↦ ?_
          change a • S (z ⊓ m • w) ≤ S ((a • z) ⊓ (k * m) • w)
          have hinf : a • (z ⊓ m • w) = (a • z) ⊓ (a • (m • w)) :=
            (OrderIso.smulRight (β := E) ha).map_inf z (m • w)
          rw [← map_smul, hinf]; refine hSmono (inf_le_inf_left (a • z) ?_)
          rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
          refine smul_le_smul_of_nonneg_right ?_ hw
          calc a * (m : ℝ) ≤ (k : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg m)
            _ = ((k * m : ℕ) : ℝ) := by push_cast; ring
      refine le_antisymm ?_ (hle_gen hcpos hx)
      have hinv := hle_gen (inv_pos.mpr hcpos) (smul_nonneg hcpos.le hx)
      rw [inv_smul_smul₀ hcpos.ne'] at hinv
      simpa [smul_inv_smul₀ hcpos.ne'] using smul_le_smul_of_nonneg_left hinv hcpos.le
  have hnorm : ∀ ⦃x : E⦄, 0 ≤ x → ‖σ x‖ ≤ ‖S‖ * ‖x‖ := fun x hx ↦
    (norm_le_norm_of_nonneg_of_le (hnonneg hx) (hle_S hx)).trans (S.le_opNorm x)
  obtain ⟨P, hP_eq, _⟩ :=
    exists_extendConeBoundedCLM σ hzero hnonneg hadd hsmul (norm_nonneg S) hnorm
  exact ⟨P, fun x hx ↦ hP_eq hx ▸ hlim hx⟩

private lemma isLWeaklyCompact_and_isMWeaklyCompact_of_hasOrderContinuousOpNorm
    {T M : E →L[ℝ] F} (hMod : IsOperatorModulus T M) (hOC_op : T.HasOrderContinuousOpNorm) :
    M.IsLWeaklyCompactOperator ∧ M.IsMWeaklyCompactOperator := by
  obtain ⟨M', hMod', hOC⟩ := hOC_op
  have hMeq : M' = M := hMod'.unique hMod; subst hMeq
  have hM0 : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ M' x := hMod.1
  have hMmono := monotone_of_map_nonneg M' hM0
  have hOC_anti : ∀ (Q : ℕ → E →L[ℝ] F),
      (∀ n ⦃x : E⦄, 0 ≤ x → 0 ≤ Q n x) → (∀ n ⦃x : E⦄, 0 ≤ x → Q n x ≤ M' x) →
      (∀ {m n : ℕ}, m ≤ n → ∀ ⦃x : E⦄, 0 ≤ x → Q n x ≤ Q m x) →
      (∀ L : E →L[ℝ] F, (∀ n ⦃x : E⦄, 0 ≤ x → L x ≤ Q n x) → ∀ ⦃x : E⦄, 0 ≤ x → L x ≤ 0) →
      Tendsto (fun n ↦ ‖Q n‖) atTop (𝓝 0) :=
    fun Q hQ0 hQM hQanti hQglb ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ by
      have hnorm_anti : Antitone (fun n ↦ ‖Q n‖) := fun m n hmn ↦
        opNorm_mono_of_nonneg (hQ0 n) (hQanti hmn)
      obtain ⟨_, ⟨n₀, rfl⟩, hn₀⟩ := hOC (range_nonempty Q)
        (by rintro _ ⟨n, rfl⟩; exact ⟨hQ0 n, hQM n⟩)
        (by rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩; exact ⟨Q (max m n), ⟨max m n, rfl⟩,
          hQanti (le_max_left m n), hQanti (le_max_right m n)⟩)
        (fun L _ hL ↦ hQglb L fun n x hx ↦ hL (Q n) ⟨n, rfl⟩ hx)
        (ε / 2) (half_pos hε)
      refine eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      exact ((hnorm_anti hn).trans hn₀).trans_lt (half_lt_self hε)
  refine ⟨?_, ?_⟩
  · rw [isLWeaklyCompactOperator_iff, isLWeaklyCompactSet_iff]
    refine ⟨M'.lipschitzWith.isBounded_image isBounded_closedBall, fun d₀ hd₀ hdisj₀ ↦ ?_⟩
    let d : ℕ → F := fun n ↦ |d₀ n|
    have hd_nonneg : ∀ n, 0 ≤ d n := fun _ ↦ abs_nonneg _
    have hd_disj : IsDisjointSeq d := hdisj₀.abs
    have hex_z : ∀ n, ∃ z : E, 0 ≤ z ∧ ‖z‖ ≤ 1 ∧ d n ≤ M' z := fun n ↦ by
      obtain ⟨_, ⟨x, hx, rfl⟩, hdx⟩ := hd₀ n
      exact ⟨|x|, abs_nonneg x, (norm_abs_eq_norm x).trans_le (mem_closedBall_zero_iff.mp hx),
        hdx.trans (sup_le (hMmono (le_abs_self x)) (map_neg M' x ▸ hMmono (neg_le_abs x)))⟩
    choose z _ hz1 hdz using hex_z
    let wt : ℕ → ℝ := fun j ↦ (2 : ℝ)⁻¹ ^ (j + 1) * (‖d j‖ + 1)⁻¹
    have hwt_pos : ∀ j, 0 < wt j := fun _ ↦ by dsimp [wt]; positivity
    have hsum_all : Summable (fun j : ℕ ↦ wt j • d j) :=
      Summable.of_norm_bounded (g := fun j ↦ (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ j)
        (by simpa only [one_div] using summable_geometric_two.mul_left (2 : ℝ)⁻¹) fun j ↦ by
          dsimp [wt]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← pow_succ',
            mul_assoc]
          refine mul_le_of_le_one_right (by positivity) ?_
          rw [inv_mul_le_iff₀ (by positivity)]; linarith [norm_nonneg (d j)]
    let e : ℕ → F := fun k ↦ ∑' m : ℕ, wt (k + m) • d (k + m)
    have hsum_shift : ∀ k, Summable (fun m : ℕ ↦ wt (k + m) • d (k + m)) := fun k ↦ by
      simpa only [add_comm _ k] using (summable_nat_add_iff k).mpr hsum_all
    have he0 : ∀ k, 0 ≤ e k := fun _ ↦ tsum_nonneg fun _ ↦ smul_nonneg (hwt_pos _).le (hd_nonneg _)
    let f : ℕ → F := fun k ↦ ∑ m ∈ Finset.range k, wt m • d m
    have he_anti : Antitone e := antitone_nat_of_succ_le fun k ↦ by
      have h1 := (hsum_shift k).sum_add_tsum_nat_add 1
      simp only [Finset.range_one, Finset.sum_singleton, add_zero] at h1
      have h2 : wt k • d k + e (k + 1) = e k := by simpa only [e, add_assoc, add_comm 1] using h1
      exact le_of_add_le_of_nonneg_right h2.le (smul_nonneg (hwt_pos k).le (hd_nonneg k))
    have hfk_disj_ek : ∀ k, f k ⊓ e k = 0 := fun k ↦ by
      refine tendsto_nhds_unique (tendsto_const_nhds.inf_nhds (hsum_shift k).hasSum.tendsto_sum_nat)
        (tendsto_const_nhds.congr fun N ↦ (?_ : _ = (0 : F)).symm)
      refine inf_finset_sum_eq_zero_of_disj (Finset.range N)
        (Finset.sum_nonneg fun m _ ↦ smul_nonneg (hwt_pos m).le (hd_nonneg m))
        (fun _ _ ↦ smul_nonneg (hwt_pos _).le (hd_nonneg _)) fun m _ ↦ ?_
      rw [inf_comm]
      refine inf_finset_sum_eq_zero_of_disj (Finset.range k)
        (smul_nonneg (hwt_pos _).le (hd_nonneg _))
        (fun j _ ↦ smul_nonneg (hwt_pos j).le (hd_nonneg j)) fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      have hne_idx : k + m ≠ j := by omega
      let c_max : ℝ := max (wt (k + m)) (wt j)
      have hc_pos : 0 < c_max := lt_of_lt_of_le (hwt_pos (k + m)) (le_max_left _ _)
      refine le_antisymm ?_ (le_inf (smul_nonneg (hwt_pos _).le (hd_nonneg _))
        (smul_nonneg (hwt_pos j).le (hd_nonneg j)))
      have hd0' : |d (k + m)| ⊓ |d j| = 0 := hd_disj hne_idx
      rw [abs_of_nonneg (hd_nonneg _), abs_of_nonneg (hd_nonneg _)] at hd0'
      calc (wt (k + m) • d (k + m)) ⊓ (wt j • d j)
          ≤ (c_max • d (k + m)) ⊓ (c_max • d j) := inf_le_inf
            (smul_le_smul_of_nonneg_right (le_max_left _ _) (hd_nonneg _))
            (smul_le_smul_of_nonneg_right (le_max_right _ _) (hd_nonneg _))
        _ = c_max • (d (k + m) ⊓ d j) := ((OrderIso.smulRight (β := F) hc_pos).map_inf _ _).symm
        _ = 0 := by rw [hd0', smul_zero]
    let P : ∀ k, F →L[ℝ] F := fun k ↦ principalBandProj (he0 k)
    let S_seq : ℕ → (E →L[ℝ] F) := fun k ↦ (P k).comp M'
    have hP_anti : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → ∀ ⦃y : F⦄, 0 ≤ y → P k₂ y ≤ P k₁ y :=
      fun {k₁ k₂} hk y hy ↦ le_of_tendsto_of_tendsto
        (tendsto_principalBandProj_of_nonneg (he0 k₂) hy)
        (tendsto_principalBandProj_of_nonneg (he0 k₁) hy)
        (Eventually.of_forall fun n ↦ inf_le_inf_left y (nsmul_le_nsmul_right (he_anti hk) n))
    have hnorm_lim : Tendsto (fun k ↦ ‖S_seq k‖) atTop (𝓝 0) :=
      hOC_anti S_seq (fun k x hx ↦ principalBandProj_nonneg (he0 k) (hM0 hx))
        (fun k x hx ↦ principalBandProj_le (he0 k) (hM0 hx))
        (fun hk x hx ↦ hP_anti hk (hM0 hx)) fun L hL x hx ↦ by
          let v : F := (L x)⁺
          have hv0 : 0 ≤ v := posPart_nonneg (L x)
          have hv_le_Pk : ∀ k, v ≤ P k (M' x) := fun k ↦
            sup_le (hL k hx) (principalBandProj_nonneg (he0 k) (hM0 hx))
          have hv_disj_fk : ∀ n k : ℕ, v ⊓ (n • f k) = 0 := fun n k ↦ by
            have hfk0 : 0 ≤ f k := Finset.sum_nonneg fun m _ ↦
              smul_nonneg (hwt_pos m).le (hd_nonneg m)
            have hPk_disj : P k (M' x) ⊓ (n • f k) = 0 := by
              refine tendsto_nhds_unique
                ((tendsto_principalBandProj_of_nonneg (he0 k) (hM0 hx)).inf_nhds tendsto_const_nhds)
                (tendsto_const_nhds.congr fun m ↦ (?_ : _ = (0 : F)).symm)
              refine le_antisymm ?_
                (le_inf (le_inf (hM0 hx) (nsmul_nonneg (he0 k) m)) (nsmul_nonneg hfk0 n))
              have h1 : (m • e k) ⊓ f k = 0 :=
                inf_comm (f k) (m • e k) ▸ inf_nsmul_eq_zero hfk0 (he0 k) (hfk_disj_ek k) m
              exact (inf_le_inf_right _ inf_le_right).trans_eq
                (inf_nsmul_eq_zero (nsmul_nonneg (he0 k) m) hfk0 h1 n)
            exact le_antisymm ((inf_le_inf_right _ (hv_le_Pk k)).trans_eq hPk_disj)
              (le_inf hv0 (nsmul_nonneg hfk0 n))
          have hv_disj_e0 : ∀ n : ℕ, v ⊓ (n • e 0) = 0 := fun n ↦ by
            have hnsmul : Tendsto (fun k : ℕ ↦ n • f k) atTop (𝓝 (n • e 0)) := by
              simpa only [Nat.cast_smul_eq_nsmul ℝ, f, e, zero_add] using
                (hsum_shift 0).hasSum.tendsto_sum_nat.const_smul (n : ℝ)
            exact tendsto_nhds_unique (tendsto_const_nhds.inf_nhds hnsmul)
              (tendsto_const_nhds.congr fun k ↦ (hv_disj_fk n k).symm)
          have h1 : v ⊓ P 0 (M' x) = 0 := tendsto_nhds_unique
            (tendsto_const_nhds.inf_nhds (tendsto_principalBandProj_of_nonneg (he0 0) (hM0 hx)))
            (tendsto_const_nhds.congr fun n ↦ (le_antisymm
              ((inf_le_inf_left v inf_le_right).trans_eq (hv_disj_e0 n))
              (le_inf hv0 (le_inf (hM0 hx) (nsmul_nonneg (he0 0) n)))).symm)
          rw [inf_eq_left.mpr (hv_le_Pk 0)] at h1
          exact posPart_eq_zero.mp h1
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hnorm_lim
    have hterm : wt n • d n ≤ e n := by
      simpa only [add_zero] using
        Summable.le_tsum (hsum_shift n) 0 fun m _ ↦ smul_nonneg (hwt_pos _).le (hd_nonneg _)
    obtain ⟨N, hN⟩ := exists_nat_ge (wt n)⁻¹
    have hdn_le_Nen : d n ≤ N • e n := by
      have h1 := smul_le_smul_of_nonneg_left hterm (inv_nonneg.mpr (hwt_pos n).le)
      rw [inv_smul_smul₀ (hwt_pos n).ne'] at h1
      exact h1.trans ((smul_le_smul_of_nonneg_right hN (he0 n)).trans_eq
        (Nat.cast_smul_eq_nsmul ℝ N (e n)))
    have hPn_dn : P n (d n) = d n := tendsto_nhds_unique
      (tendsto_principalBandProj_of_nonneg (he0 n) (hd_nonneg n))
      (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun m hm ↦
        (inf_eq_left.mpr (hdn_le_Nen.trans (nsmul_le_nsmul_left (he0 n) hm))).symm⟩))
    have hPn_mono := monotone_of_map_nonneg (P n) fun y hy ↦ principalBandProj_nonneg (he0 n) hy
    calc ‖d₀ n‖ = ‖d n‖ := (norm_abs_eq_norm _).symm
      _ ≤ ‖S_seq n (z n)‖ := norm_le_norm_of_nonneg_of_le (hd_nonneg n) (hPn_dn ▸ hPn_mono (hdz n))
      _ ≤ ‖S_seq n‖ * ‖z n‖ := (S_seq n).le_opNorm (z n)
      _ ≤ ‖S_seq n‖ := mul_le_of_le_one_right (norm_nonneg _) (hz1 n)
  · rw [isMWeaklyCompactOperator_iff]
    intro x_seq hx_disj hx_bdd
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hx_bdd
    let B_norm : ℝ := max C 1
    let z : ℕ → E := fun n ↦ |x_seq n|
    have hz0 : ∀ n, 0 ≤ z n := fun _ ↦ abs_nonneg _
    have hz_norm : ∀ n, ‖z n‖ ≤ B_norm := fun n ↦
      (norm_abs_eq_norm _).trans_le ((hC _ (mem_range_self n)).trans (le_max_left C 1))
    have hz_disj : IsDisjointSeq z := hx_disj.abs
    let w : ℕ → E := fun n ↦ ∑ j ∈ Finset.range n, z j
    have hw0 : ∀ n, 0 ≤ w n := fun _ ↦ Finset.sum_nonneg fun j _ ↦ hz0 j
    have hw_mono : Monotone w := monotone_nat_of_le_succ fun n ↦ by
      dsimp [w]; rw [Finset.sum_range_succ]; exact le_add_of_nonneg_right (hz0 n)
    choose P_dom hP_dom using fun n ↦ exists_domainCarrierOp M' hM0 (hw0 n)
    let R : ℕ → (E →L[ℝ] F) := fun n ↦ M' - P_dom n
    have hP_nonneg : ∀ n ⦃x : E⦄, 0 ≤ x → 0 ≤ P_dom n x := fun n x hx ↦
      ge_of_tendsto' (hP_dom n hx) fun m ↦ hM0 (le_inf hx (nsmul_nonneg (hw0 n) m))
    have hP_le_M : ∀ n ⦃x : E⦄, 0 ≤ x → P_dom n x ≤ M' x := fun n x hx ↦
      le_of_tendsto' (hP_dom n hx) fun _ ↦ hMmono inf_le_left
    have hR0 : ∀ n ⦃x : E⦄, 0 ≤ x → 0 ≤ R n x := fun n x hx ↦ sub_nonneg.mpr (hP_le_M n hx)
    have hR_le_M : ∀ n ⦃x : E⦄, 0 ≤ x → R n x ≤ M' x := fun n x hx ↦
      sub_le_self _ (hP_nonneg n hx)
    have hR_anti : ∀ {m n : ℕ}, m ≤ n → ∀ ⦃x : E⦄, 0 ≤ x → R n x ≤ R m x :=
      fun {m n} hmn x hx ↦ sub_le_sub_left
        (le_of_tendsto_of_tendsto (hP_dom m hx) (hP_dom n hx) <| Eventually.of_forall fun k ↦
          hMmono (inf_le_inf_left x (nsmul_le_nsmul_right (hw_mono hmn) k))) (M' x)
    have hRn_zn : ∀ n, R n (z n) = M' (z n) := fun n ↦ by
      change M' (z n) - P_dom n (z n) = M' (z n)
      have hdisj_w : z n ⊓ w n = 0 :=
        inf_finset_sum_eq_zero_of_disj (Finset.range n) (hz0 n) (fun j _ ↦ hz0 j) fun j hj ↦ by
          simpa only [abs_of_nonneg (hz0 n), abs_of_nonneg (hz0 j)] using
            hz_disj (Finset.mem_range.mp hj).ne'
      have hPz0 : P_dom n (z n) = 0 := tendsto_nhds_unique (hP_dom n (hz0 n))
        (tendsto_const_nhds.congr fun m ↦ by
          change 0 = M' (z n ⊓ m • w n); rw [inf_nsmul_eq_zero (hz0 n) (hw0 n) hdisj_w m, map_zero])
      rw [hPz0, sub_zero]
    have hRsucc_zn : ∀ n, R (n + 1) (z n) = 0 := fun n ↦ by
      change M' (z n) - P_dom (n + 1) (z n) = 0
      have hle_w : z n ≤ w (n + 1) :=
        Finset.single_le_sum (fun j _ ↦ hz0 j) (Finset.mem_range.mpr (Nat.lt_succ_self n))
      have hPzM : P_dom (n + 1) (z n) = M' (z n) := tendsto_nhds_unique
        (hP_dom (n + 1) (hz0 n))
        (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun m hm ↦ by
          change M' (z n) = M' (z n ⊓ m • w (n + 1))
          have hle := hle_w.trans (by simpa using nsmul_le_nsmul_left (hw0 (n + 1)) hm)
          rw [inf_eq_left.mpr hle]⟩))
      rw [hPzM, sub_self]
    classical
    have hex_U : ∀ x : E, 0 ≤ x → ∃ u : F, Tendsto (fun n : ℕ ↦ R n x) atTop (𝓝 u) :=
      fun x hx ↦ by
        obtain ⟨v, hv⟩ := tendsto_of_monotone_bddAbove_of_hasOrderContinuousNorm
          (x := fun n : ℕ ↦ M' x - R n x)
          (fun m n hmn ↦ sub_le_sub_left (hR_anti hmn hx) (M' x))
          ⟨M' x, by rintro _ ⟨n, rfl⟩; exact sub_le_self _ (hR0 n hx)⟩
        exact ⟨M' x - v, by simpa [sub_sub_cancel] using (tendsto_const_nhds (x := M' x)).sub hv⟩
    let u₀ : E → F := fun x ↦ if hx : 0 ≤ x then Classical.choose (hex_U x hx) else 0
    have hu₀_lim : ∀ {x : E} (hx : 0 ≤ x), Tendsto (fun n : ℕ ↦ R n x) atTop (𝓝 (u₀ x)) :=
      fun {x} hx ↦ by dsimp [u₀]; split_ifs; exact Classical.choose_spec (hex_U x hx)
    have hu₀_zero : u₀ 0 = 0 :=
      tendsto_nhds_unique (hu₀_lim le_rfl) (tendsto_const_nhds.congr fun _ ↦ by simp)
    have hu₀_nonneg : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ u₀ x := fun x hx ↦
      ge_of_tendsto' (hu₀_lim hx) fun n ↦ hR0 n hx
    have hu₀_le_Rn : ∀ n ⦃x : E⦄, 0 ≤ x → u₀ x ≤ R n x := fun n x hx ↦
      le_of_tendsto (hu₀_lim hx) (eventually_atTop.mpr ⟨n, fun m hm ↦ hR_anti hm hx⟩)
    have hu₀_add : ∀ ⦃x y : E⦄, 0 ≤ x → 0 ≤ y → u₀ (x + y) = u₀ x + u₀ y := fun x y hx hy ↦
      tendsto_nhds_unique (hu₀_lim (add_nonneg hx hy))
        (((hu₀_lim hx).add (hu₀_lim hy)).congr fun n ↦ (map_add (R n) x y).symm)
    have hu₀_smul : ∀ ⦃c : ℝ⦄, 0 ≤ c → ∀ ⦃x : E⦄, 0 ≤ x → u₀ (c • x) = c • u₀ x :=
      fun c hc x hx ↦ tendsto_nhds_unique (hu₀_lim (smul_nonneg hc hx))
        (((hu₀_lim hx).const_smul c).congr fun n ↦ (map_smul (R n) c x).symm)
    have hu₀_norm : ∀ ⦃x : E⦄, 0 ≤ x → ‖u₀ x‖ ≤ ‖M'‖ * ‖x‖ := fun x hx ↦
      (norm_le_norm_of_nonneg_of_le (hu₀_nonneg hx)
        ((hu₀_le_Rn 0 hx).trans (hR_le_M 0 hx))).trans (M'.le_opNorm x)
    obtain ⟨U, hU_eq, _⟩ :=
      exists_extendConeBoundedCLM u₀ hu₀_zero hu₀_nonneg hu₀_add hu₀_smul (norm_nonneg M') hu₀_norm
    let D_seq : ℕ → (E →L[ℝ] F) := fun n ↦ R n - U
    have hnorm_lim : Tendsto (fun n ↦ ‖D_seq n‖) atTop (𝓝 0) :=
      hOC_anti D_seq (fun n x hx ↦ sub_nonneg.mpr (hU_eq hx ▸ hu₀_le_Rn n hx))
        (fun n x hx ↦ (sub_le_self _ (hU_eq hx ▸ hu₀_nonneg hx)).trans (hR_le_M n hx))
        (fun hmn x hx ↦ sub_le_sub_right (hR_anti hmn hx) (U x)) fun L hL x hx ↦ by
          have hdlim : Tendsto (fun n ↦ D_seq n x) atTop (𝓝 0) := by
            simpa [D_seq, hU_eq hx, sub_self] using
              (hu₀_lim hx).sub (tendsto_const_nhds (x := u₀ x))
          exact ge_of_tendsto' hdlim fun n ↦ hL n hx
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using hnorm_lim.mul_const B_norm)
    have hU_zn : U (z n) = 0 := le_antisymm
      ((hU_eq (hz0 n) ▸ hu₀_le_Rn (n + 1) (hz0 n)).trans_eq (hRsucc_zn n))
      (hU_eq (hz0 n) ▸ hu₀_nonneg (hz0 n))
    have hD_zn : D_seq n (z n) = M' (z n) := by
      change R n (z n) - U (z n) = M' (z n); rw [hRn_zn n, hU_zn, sub_zero]
    have habs_Mx : |M' (x_seq n)| ≤ M' (z n) :=
      sup_le (hMmono (le_abs_self _)) (map_neg M' _ ▸ hMmono (neg_le_abs _))
    calc ‖M' (x_seq n)‖ ≤ ‖M' (z n)‖ := HasSolidNorm.solid (habs_Mx.trans (le_abs_self _))
      _ = ‖D_seq n (z n)‖ := by rw [hD_zn]
      _ ≤ ‖D_seq n‖ * ‖z n‖ := (D_seq n).le_opNorm (z n)
      _ ≤ ‖D_seq n‖ * B_norm := mul_le_mul_of_nonneg_left (hz_norm n) (norm_nonneg _)

/-- **Lozanovsky's order-continuous operator norm theorem**: for a regular operator
`T : E →L[ℝ] F` from a real Banach lattice `E` into a real Banach lattice `F` with
order-continuous norm, `T` has order-continuous operator norm if and only if its Riesz–Kantorovich
modulus `modulusOfRegular hT` is both L-weakly compact and M-weakly compact. -/
theorem hasOrderContinuousOpNorm_iff_modulusOfRegular [CompleteSpace E] {T : E →L[ℝ] F}
    (hT : T.IsRegularOperator) :
    T.HasOrderContinuousOpNorm ↔
      (modulusOfRegular hT).IsLWeaklyCompactOperator ∧
        (modulusOfRegular hT).IsMWeaklyCompactOperator :=
  ⟨isLWeaklyCompact_and_isMWeaklyCompact_of_hasOrderContinuousOpNorm
      (isOperatorModulus_modulusOfRegular hT),
    fun ⟨hL, hM⟩ ↦ hasOrderContinuousOpNorm_of_isOperatorModulus
      (isOperatorModulus_modulusOfRegular hT) hL hM⟩

/-- Every operator `T : E →L[ℝ] F` with `T.HasOrderContinuousOpNorm` into an order-continuous
Banach lattice `F` is itself both L-weakly compact and M-weakly compact. -/
theorem HasOrderContinuousOpNorm.isLWeaklyCompactOperator_and_isMWeaklyCompactOperator
    {T : E →L[ℝ] F} (hT : T.HasOrderContinuousOpNorm) :
    T.IsLWeaklyCompactOperator ∧ T.IsMWeaklyCompactOperator := by
  obtain ⟨M, hMod, _⟩ := id hT
  obtain ⟨hML, hMM⟩ := isLWeaklyCompact_and_isMWeaklyCompact_of_hasOrderContinuousOpNorm hMod hT
  refine ⟨?_, ?_⟩
  · refine (isLWeaklyCompactSet_solidHull_iff.mpr hML).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx_abs : |x| ∈ Metric.closedBall (0 : E) 1 :=
      mem_closedBall_zero_iff.mpr ((norm_abs_eq_norm x).trans_le (mem_closedBall_zero_iff.mp hx))
    exact ⟨M |x|, ⟨|x|, hx_abs, rfl⟩, (hMod.abs_apply_le x).trans (le_abs_self _)⟩
  · rw [isMWeaklyCompactOperator_iff]
    intro x hx hbdd
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
    have hbdd_abs : Bornology.IsBounded (range fun n ↦ |x n|) :=
      isBounded_iff_forall_norm_le.mpr ⟨C, by
        rintro _ ⟨n, rfl⟩; rw [norm_abs_eq_norm]; exact hC _ (mem_range_self n)⟩
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ HasSolidNorm.solid ((hMod.abs_apply_le (x n)).trans (le_abs_self _)))
      (hMM hx.abs hbdd_abs)

/-- **Lozanovsky's theorem for positive operators**: a positive operator `T : E →L[ℝ] F` into an
order-continuous Banach lattice `F` has order-continuous operator norm if and only if `T` is both
L-weakly compact and M-weakly compact. -/
theorem hasOrderContinuousOpNorm_iff_of_nonneg [CompleteSpace E] {T : E →L[ℝ] F}
    (hT : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T x) :
    T.HasOrderContinuousOpNorm ↔ T.IsLWeaklyCompactOperator ∧ T.IsMWeaklyCompactOperator := by
  have hreg : T.IsRegularOperator := ⟨T, 0, hT, fun _ _ ↦ le_rfl, (sub_zero T).symm⟩
  rw [hasOrderContinuousOpNorm_iff_modulusOfRegular hreg, modulusOfRegular_eq_self_of_nonneg hT]

end LozanovskyConverse

end Lozanovsky

/-! ### 5. Chen–Wickstead's Modulus Theorem (`thm:blo-lm-chen-wickstead`) -/

section ChenWickstead

private lemma riesz_refinement_two {G : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G] :
    ∀ (n : ℕ) {a b : G} (_ : 0 ≤ a) (_ : 0 ≤ b) (v : Fin n → G) (_ : ∀ j, 0 ≤ v j)
      (_ : a + b = ∑ j : Fin n, v j),
      ∃ c d : Fin n → G, (∀ j, 0 ≤ c j) ∧ (∀ j, 0 ≤ d j) ∧
        (∀ j, c j + d j = v j) ∧ ∑ j : Fin n, c j = a ∧ ∑ j : Fin n, d j = b
  | 0, a, b, ha, hb, _, _, hsum => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    exact ⟨Fin.elim0, Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0,
      (le_antisymm (le_of_add_le_of_nonneg_left hsum.le hb) ha).symm,
      (le_antisymm (le_of_add_le_of_nonneg_right hsum.le ha) hb).symm⟩
  | n + 1, a, b, ha, hb, v, hv, hsum => by
    rw [Fin.sum_univ_succ] at hsum
    let c₀ : G := a ⊓ v 0
    let d₀ : G := v 0 - c₀
    let a' : G := a - c₀
    let b' : G := b - d₀
    have hc₀ : 0 ≤ c₀ := le_inf ha (hv 0)
    have hd₀ : 0 ≤ d₀ := sub_nonneg.mpr inf_le_right
    have ha' : 0 ≤ a' := sub_nonneg.mpr inf_le_left
    have hb' : 0 ≤ b' := by
      dsimp [b', d₀, c₀]
      rw [sub_sub_eq_add_sub, add_inf]
      refine sub_nonneg.mpr (le_inf ?_ (le_add_of_nonneg_left hb))
      calc v 0 ≤ v 0 + ∑ i : Fin n, v i.succ :=
            le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hv i.succ)
        _ = b + a := by rw [← hsum, add_comm]
    have hsum' : a' + b' = ∑ i : Fin n, v i.succ := by
      dsimp [a', b', d₀, c₀]
      calc (a - a ⊓ v 0) + (b - (v 0 - a ⊓ v 0)) = (a + b) - v 0 := by abel
        _ = ∑ i : Fin n, v i.succ := by rw [hsum, add_sub_cancel_left]
    obtain ⟨c', d', hc', hd', hcd', hsumc', hsumd'⟩ :=
      riesz_refinement_two n ha' hb' (fun i ↦ v i.succ) (fun i ↦ hv i.succ) hsum'
    refine ⟨Fin.cons c₀ c', Fin.cons d₀ d', Fin.cases hc₀ hc', Fin.cases hd₀ hd',
      Fin.cases (add_sub_cancel c₀ (v 0)) hcd', ?_, ?_⟩
    · rw [Fin.sum_univ_succ, Fin.cons_zero]
      simpa only [Fin.cons_succ, hsumc'] using add_sub_cancel c₀ a
    · rw [Fin.sum_univ_succ, Fin.cons_zero]
      simpa only [Fin.cons_succ, hsumd'] using add_sub_cancel d₀ b

private lemma riesz_refinement_matrix {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] :
    ∀ (m n : ℕ) (u : Fin m → G) (_ : ∀ i, 0 ≤ u i) (v : Fin n → G) (_ : ∀ j, 0 ≤ v j)
      (_ : ∑ i : Fin m, u i = ∑ j : Fin n, v j),
      ∃ w : Fin m → Fin n → G, (∀ i j, 0 ≤ w i j) ∧
        (∀ i, ∑ j : Fin n, w i j = u i) ∧ (∀ j, ∑ i : Fin m, w i j = v j)
  | 0, n, _, _, v, hv, hsum => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    have hv0 : ∀ j : Fin n, v j = 0 := fun j ↦
      le_antisymm ((Finset.single_le_sum (fun k _ ↦ hv k) (Finset.mem_univ j)).trans_eq hsum.symm)
        (hv j)
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun j ↦ by simp [hv0 j]⟩
  | m + 1, n, u, hu, v, hv, hsum => by
    rw [Fin.sum_univ_succ] at hsum
    obtain ⟨c, d, hc, hd, hcd, hsumc, hsumd⟩ := riesz_refinement_two n (hu 0)
      (Finset.sum_nonneg fun i _ ↦ hu i.succ) v hv hsum
    obtain ⟨w', hw'0, hw'r, hw'c⟩ := riesz_refinement_matrix m n (fun i ↦ u i.succ)
      (fun i ↦ hu i.succ) d hd hsumd.symm
    refine ⟨Fin.cons c w', Fin.cases hc hw'0, Fin.cases hsumc hw'r, fun j ↦ ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simpa only [Fin.cons_succ, hw'c j] using hcd j

private lemma abs_fin_sum_le {G : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G] :
    ∀ (m : ℕ) (g : Fin m → G), |∑ i : Fin m, g i| ≤ ∑ i : Fin m, |g i|
  | 0, _ => by simp
  | m + 1, g => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    exact (abs_add_le _ _).trans (add_le_add_right (abs_fin_sum_le m _) _)

private lemma sum_abs_le_of_forall_sign_sum_le {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] :
    ∀ (m : ℕ) (v : Fin m → G) {b : G}
      (_ : ∀ s : Fin m → Bool, (∑ i : Fin m, if s i then v i else -v i) ≤ b),
      ∑ i : Fin m, |v i| ≤ b
  | 0, _, _, hsign => by simpa using hsign Fin.elim0
  | m + 1, v, b, hsign => by
    rw [Fin.sum_univ_succ]
    have hpos : ∑ i : Fin m, |v i.succ| ≤ b - v 0 :=
      sum_abs_le_of_forall_sign_sum_le m (fun i ↦ v i.succ) fun s ↦ by
        have h := hsign (Fin.cons true s)
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ↓reduceIte] at h
        exact le_sub_iff_add_le'.mpr h
    have hneg : ∑ i : Fin m, |v i.succ| ≤ b - (-v 0) :=
      sum_abs_le_of_forall_sign_sum_le m (fun i ↦ v i.succ) fun s ↦ by
        have h := hsign (Fin.cons false s)
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true,
          ↓reduceIte] at h
        exact le_sub_iff_add_le'.mpr h
    have hv0 : |v 0| ≤ b - ∑ i : Fin m, |v i.succ| := sup_le
      (le_sub_iff_add_le'.mpr (le_sub_iff_add_le.mp hpos))
      (le_sub_iff_add_le'.mpr (le_sub_iff_add_le.mp hneg))
    exact add_le_of_le_sub_right hv0

private lemma norm_fin_sum_eq_sum_norm_of_hasALNorm {E : Type*} [SeminormedAddCommGroup E]
    [PartialOrder E] [IsOrderedAddMonoid E] [HasALNorm E] :
    ∀ (m : ℕ) (u : Fin m → E) (_ : ∀ i, 0 ≤ u i), ‖∑ i : Fin m, u i‖ = ∑ i : Fin m, ‖u i‖
  | 0, _, _ => by simp
  | m + 1, u, hu => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ,
      HasALNorm.norm_add_eq_add (hu 0) (Finset.sum_nonneg fun i _ ↦ hu i.succ),
      norm_fin_sum_eq_sum_norm_of_hasALNorm m (fun i ↦ u i.succ) (fun i ↦ hu i.succ)]

private lemma tendsto_of_mapClusterPt_toWeakSpace_directed' {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
    {S : Set F} (hne : S.Nonempty) (hdir : DirectedOn (· ≤ ·) S) {u : F}
    (hcl : MapClusterPt (toWeakSpace ℝ F u) (atTop : Filter S)
      (fun a : S ↦ toWeakSpace ℝ F (a : F))) :
    Tendsto (Subtype.val : S → F) atTop (𝓝 u) ∧ IsLUB S u := by
  have : Nonempty S := hne.to_subtype
  have : IsDirectedOrder S := isDirectedOrder_of_directedOn_le hdir
  have hle : ∀ a : S, (a : F) ≤ u := fun a ↦ by
    have hclosed : IsClosed (toWeakSpace ℝ F '' Ici (a : F)) := by
      rw [← (isClosed_Ici (a := (a : F))).closure_eq, (convex_Ici (a : F)).toWeakSpace_closure ℝ]
      exact isClosed_closure
    have hmem : toWeakSpace ℝ F u ∈ closure (toWeakSpace ℝ F '' Ici (a : F)) := by
      rw [mem_closure_iff_clusterPt]
      refine ClusterPt.mono hcl (Filter.le_principal_iff.mpr ?_)
      rw [Filter.mem_map]
      exact Filter.mem_of_superset (Filter.eventually_ge_atTop a) fun b hb ↦
        mem_image_of_mem (toWeakSpace ℝ F) hb
    rw [hclosed.closure_eq] at hmem
    exact (toWeakSpace ℝ F).injective.mem_set_image.mp hmem
  have hu_mem : u ∈ closure (convexHull ℝ S) := by
    have hmem : toWeakSpace ℝ F u ∈ closure (toWeakSpace ℝ F '' convexHull ℝ S) := by
      rw [mem_closure_iff_clusterPt]
      refine ClusterPt.mono hcl (Filter.le_principal_iff.mpr ?_)
      rw [Filter.mem_map]
      exact Eventually.of_forall fun (a : S) ↦
        mem_image_of_mem (toWeakSpace ℝ F) (subset_convexHull ℝ S a.property)
    rw [← (convex_convexHull ℝ S).toWeakSpace_closure ℝ] at hmem
    exact (toWeakSpace ℝ F).injective.mem_set_image.mp hmem
  have hlim : Tendsto (Subtype.val : S → F) atTop (𝓝 u) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨y, hy, hyu⟩ := Metric.mem_closure_iff.mp hu_mem ε hε
    rw [convexHull_eq] at hy
    obtain ⟨ι, s, w, z, hw, hsum, hzS, rfl⟩ := hy
    have hex : ∀ (t : Finset ι), t.Nonempty → (∀ i ∈ t, z i ∈ S) →
        ∃ a₀ ∈ S, ∀ i ∈ t, z i ≤ a₀ := fun t ↦ by
      classical
      induction t using Finset.induction_on with
      | empty => intro h; exact (h.ne_empty rfl).elim
      | insert i t _ ih =>
        intro _ htS
        by_cases ht : t.Nonempty
        · obtain ⟨b, hbS, hbt⟩ := ih ht fun j hj ↦ htS j (Finset.mem_insert_of_mem hj)
          obtain ⟨c, hcS, hic, hbc⟩ := hdir (z i) (htS i (Finset.mem_insert_self i t)) b hbS
          exact ⟨c, hcS, fun j hj ↦ (Finset.mem_insert.mp hj).elim (fun h ↦ h ▸ hic)
            fun hjt ↦ (hbt j hjt).trans hbc⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht
          exact ⟨z i, htS i (Finset.mem_insert_self i ∅), fun j hj ↦
            by rw [Finset.mem_singleton.mp hj]⟩
    have hs_ne : s.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; simp [h] at hsum
    obtain ⟨a₀, ha₀S, ha₀⟩ := hex s hs_ne hzS
    have hy_le_a₀ : s.centerMass w z ≤ a₀ := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hsum]
      have hsmul : ∑ i ∈ s, w i • z i ≤ ∑ i ∈ s, w i • a₀ :=
        Finset.sum_le_sum fun i hi ↦ smul_le_smul_of_nonneg_left (ha₀ i hi) (hw i hi)
      rwa [← Finset.sum_smul, hsum, one_smul] at hsmul
    refine eventually_atTop.mpr ⟨⟨a₀, ha₀S⟩, fun b hb ↦ ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    rw [dist_eq_norm] at hyu
    exact (norm_le_norm_of_nonneg_of_le (sub_nonneg.mpr (hle b))
      (sub_le_sub_left (hy_le_a₀.trans hb) u)).trans_lt hyu
  have hlub : IsLUB S u := by
    have h1 := isLUB_of_tendsto_atTop (f := (Subtype.val : S → F)) (fun _ _ h ↦ h) hlim
    rwa [Subtype.range_coe] at h1
  exact ⟨hlim, hlub⟩

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
  [PosSMulMono ℝ E] [HasSolidNorm E] [HasALNorm E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
  [PosSMulMono ℝ F] [HasSolidNorm F] [HasOrderContinuousNorm F] [CompleteSpace F]

/-- **Chen–Wickstead's modulus theorem**: every L-weakly compact operator `T : E →L[ℝ] F` from an
AL-space `E` into a real Banach lattice `F` with order-continuous norm is regular and possesses an
operator modulus `M : E →L[ℝ] F` satisfying `‖M‖ = ‖T‖` and `M.IsLWeaklyCompactOperator`. -/
theorem exists_modulus_norm_eq_isLWeaklyCompactOperator_of_hasALNorm {T : E →L[ℝ] F}
    (hT : T.IsLWeaklyCompactOperator) :
    T.IsRegularOperator ∧
      ∃ M : E →L[ℝ] F, IsOperatorModulus T M ∧ ‖M‖ = ‖T‖ ∧ M.IsLWeaklyCompactOperator := by
  classical
  let A₀ : Set F := {w : F | ∃ z : E, 0 ≤ z ∧ ‖z‖ ≤ 1 ∧ w = |T z|}
  have h0_mem_A₀ : (0 : F) ∈ A₀ := ⟨0, le_rfl, by simp, by simp⟩
  have hA₀_lwc : IsLWeaklyCompactSet A₀ :=
    (isLWeaklyCompactSet_solidHull_iff.mpr hT).subset fun _ ⟨z, _, hz1, hw⟩ ↦
      hw ▸ ⟨T z, ⟨z, mem_closedBall_zero_iff.mpr hz1, rfl⟩, (abs_abs (T z)).le⟩
  have hconv_lwc : IsLWeaklyCompactSet (convexHull ℝ A₀) := by
    rw [isLWeaklyCompactSet_iff_isAlmostOrderBoundedSet]
    intro ε hε
    obtain ⟨v, hv0, hA₀v⟩ := hA₀_lwc.isAlmostOrderBoundedSet ε hε
    exact ⟨v, hv0, convexHull_min hA₀v ((convex_Icc (-v) v).add (convex_closedBall 0 ε))⟩
  have hcl_conv_lwc : IsLWeaklyCompactSet (closure (convexHull ℝ A₀)) :=
    isLWeaklyCompactSet_of_forall_subset_add_closedBall fun ε hε ↦
      ⟨convexHull ℝ A₀, hconv_lwc, fun y hy ↦ by
        obtain ⟨w, hw, hyw⟩ := Metric.mem_closure_iff.mp hy ε hε
        rw [dist_eq_norm] at hyw
        exact ⟨w, hw, y - w, mem_closedBall_zero_iff.mpr hyw.le, add_sub_cancel w y⟩⟩
  have hconv_wcpt : IsCompact (closure (toWeakSpace ℝ F '' convexHull ℝ A₀)) :=
    hconv_lwc.isCompact_closure_toWeakSpace
  have hconv_norm : ∀ w ∈ convexHull ℝ A₀, ‖w‖ ≤ ‖T‖ := by
    have hball : convexHull ℝ A₀ ⊆ Metric.closedBall (0 : F) ‖T‖ :=
      convexHull_min (by
        rintro _ ⟨z, _, hz1, rfl⟩
        rw [mem_closedBall_zero_iff, norm_abs_eq_norm]
        exact (T.le_opNorm z).trans (mul_le_of_le_one_right (norm_nonneg T) hz1))
        (convex_closedBall 0 ‖T‖)
    exact fun w hw ↦ mem_closedBall_zero_iff.mp (hball hw)
  let D_set : E → Set F := fun x ↦
    {w : F | ∃ (m : ℕ) (u : Fin m → E), (∀ i, 0 ≤ u i) ∧ ∑ i : Fin m, u i = x ∧
      w = ∑ i : Fin m, |T (u i)|}
  have hD_ne : ∀ {x : E}, 0 ≤ x → (D_set x).Nonempty := fun {x} hx ↦
    ⟨|T x|, 1, fun _ ↦ x, fun _ ↦ hx, by simp, by simp⟩
  have hD_dir : ∀ {x : E}, 0 ≤ x → DirectedOn (· ≤ ·) (D_set x) := fun {x} _ ↦ by
    rintro _ ⟨m, u, hu0, hsum_u, rfl⟩ _ ⟨n, v, hv0, hsum_v, rfl⟩
    obtain ⟨w, hw0, hwr, hwc⟩ :=
      riesz_refinement_matrix m n u hu0 v hv0 (hsum_u.trans hsum_v.symm)
    let e := finProdFinEquiv (m := m) (n := n)
    let flat : Fin (m * n) → E := fun k ↦ w (e.symm k).1 (e.symm k).2
    have hflat_sum : ∑ k : Fin (m * n), flat k = x := by
      calc ∑ k : Fin (m * n), flat k = ∑ p : Fin m × Fin n, w p.1 p.2 :=
            e.symm.sum_comp (fun p ↦ w p.1 p.2)
        _ = ∑ i : Fin m, ∑ j : Fin n, w i j := Fintype.sum_prod_type _
        _ = ∑ i : Fin m, u i := Finset.sum_congr rfl fun i _ ↦ hwr i
        _ = x := hsum_u
    have hflat_T : ∑ k : Fin (m * n), |T (flat k)| = ∑ i : Fin m, ∑ j : Fin n, |T (w i j)| := by
      calc ∑ k : Fin (m * n), |T (flat k)| = ∑ p : Fin m × Fin n, |T (w p.1 p.2)| :=
            e.symm.sum_comp (fun p ↦ |T (w p.1 p.2)|)
        _ = ∑ i : Fin m, ∑ j : Fin n, |T (w i j)| := Fintype.sum_prod_type _
    refine ⟨∑ k : Fin (m * n), |T (flat k)|,
      ⟨m * n, flat, fun k ↦ hw0 _ _, hflat_sum, rfl⟩, ?_, ?_⟩
    · rw [hflat_T]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← hwr i, map_sum]
      exact abs_fin_sum_le n (fun j ↦ T (w i j))
    · rw [hflat_T, Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← hwc j, map_sum]
      exact abs_fin_sum_le m (fun i ↦ T (w i j))
  have hD_sub_smul : ∀ {x : E}, 0 ≤ x →
      D_set x ⊆ (fun w : F ↦ ‖x‖ • w) '' convexHull ℝ A₀ := fun {x} _ ↦ by
    rintro _ ⟨m, u, hu0, hsum_u, rfl⟩
    rcases eq_or_ne ‖x‖ 0 with hx0 | hx0
    · obtain rfl : x = 0 := norm_eq_zero.mp hx0
      have hu_eq0 : ∀ i : Fin m, u i = 0 := fun i ↦
        le_antisymm ((Finset.single_le_sum (fun j _ ↦ hu0 j) (Finset.mem_univ i)).trans_eq hsum_u)
          (hu0 i)
      exact ⟨0, subset_convexHull ℝ A₀ h0_mem_A₀, by simp [hu_eq0]⟩
    · have hnorm_sum : ∑ i : Fin m, ‖u i‖ = ‖x‖ := by
        rw [← hsum_u]; exact (norm_fin_sum_eq_sum_norm_of_hasALNorm m u hu0).symm
      let t : Fin m → ℝ := fun i ↦ ‖u i‖ / ‖x‖
      let z : Fin m → E := fun i ↦ if ‖u i‖ = 0 then 0 else ‖u i‖⁻¹ • u i
      have ht0 : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ t i := fun i _ ↦ by dsimp [t]; positivity
      have htsum : ∑ i : Fin m, t i = 1 := by
        dsimp [t]; rw [← Finset.sum_div, hnorm_sum, div_self hx0]
      have hz_mem : ∀ i ∈ (Finset.univ : Finset (Fin m)), |T (z i)| ∈ A₀ := fun i _ ↦ by
        dsimp [z]; split_ifs with h0
        · simpa using h0_mem_A₀
        · have hipos : 0 < ‖u i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
          refine ⟨‖u i‖⁻¹ • u i, smul_nonneg (inv_nonneg.mpr hipos.le) (hu0 i), ?_, rfl⟩
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hipos), inv_mul_cancel₀ h0]
      have hcomb_mem : ∑ i : Fin m, t i • |T (z i)| ∈ convexHull ℝ A₀ := by
        rw [convexHull_eq]
        exact ⟨Fin m, Finset.univ, t, fun i ↦ |T (z i)|, ht0, htsum, hz_mem,
          Finset.centerMass_eq_of_sum_1 _ _ htsum⟩
      refine ⟨∑ i : Fin m, t i • |T (z i)|, hcomb_mem, ?_⟩
      dsimp only; rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [t, z]; split_ifs with h0
      · simp [norm_eq_zero.mp h0]
      · have hipos : 0 < ‖u i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        rw [smul_smul, mul_div_cancel₀ _ hx0, map_smul, abs_smul_real,
          abs_of_pos (inv_pos.mpr hipos), smul_inv_smul₀ h0]
  have hex_lub_D : ∀ (x : E), 0 ≤ x →
      ∃ u : F, Tendsto (Subtype.val : D_set x → F) atTop (𝓝 u) ∧ IsLUB (D_set x) u :=
    fun x hx ↦ by
      have : Nonempty (D_set x) := (hD_ne hx).to_subtype
      have : IsDirectedOrder (D_set x) := isDirectedOrder_of_directedOn_le (hD_dir hx)
      let S_scale : F →L[ℝ] F := ‖x‖ • ContinuousLinearMap.id ℝ F
      let K_x : Set (WeakSpace ℝ F) :=
        WeakSpace.map S_scale '' closure (toWeakSpace ℝ F '' convexHull ℝ A₀)
      have hKx_cpt : IsCompact K_x := hconv_wcpt.image (WeakSpace.map S_scale).continuous
      have hmap : Filter.map (fun a : D_set x ↦ toWeakSpace ℝ F (a : F)) atTop ≤
          Filter.principal K_x := by
        rw [Filter.le_principal_iff, Filter.mem_map]
        refine Eventually.of_forall fun a ↦ ?_
        obtain ⟨w, hw, hwa⟩ := hD_sub_smul hx a.property
        exact ⟨toWeakSpace ℝ F w, subset_closure ⟨w, hw, rfl⟩, by
          change toWeakSpace ℝ F (S_scale w) = toWeakSpace ℝ F (a : F)
          simpa [S_scale] using congrArg (toWeakSpace ℝ F) hwa⟩
      obtain ⟨w_cl, _, hcl⟩ := hKx_cpt.exists_mapClusterPt hmap
      let u : F := (toWeakSpace ℝ F).symm w_cl
      exact ⟨u, tendsto_of_mapClusterPt_toWeakSpace_directed' (hD_ne hx) (hD_dir hx)
        (by simpa [u] using hcl)⟩
  let σ : E → F := fun x ↦ if hx : 0 ≤ x then Classical.choose (hex_lub_D x hx) else 0
  have hσ_spec : ∀ {x : E} (hx : 0 ≤ x),
      Tendsto (Subtype.val : D_set x → F) atTop (𝓝 (σ x)) ∧ IsLUB (D_set x) (σ x) :=
    fun {x} hx ↦ by dsimp [σ]; split_ifs; exact Classical.choose_spec (hex_lub_D x hx)
  have hlub_Icc : ∀ ⦃x : E⦄, 0 ≤ x → IsLUB ((fun y : E ↦ |T y|) '' Set.Icc (-x) x) (σ x) :=
    fun x hx ↦ by
      have hDlub := (hσ_spec hx).2
      refine ⟨?_, fun b hb ↦ hDlub.2 ?_⟩
      · rintro _ ⟨y, hy, rfl⟩
        have hy_abs : |y| ≤ x := sup_le hy.2 (neg_le.mp hy.1)
        let u : Fin 3 → E := Fin.cons y⁺ (Fin.cons y⁻ (Fin.cons (x - |y|) Fin.elim0))
        have hu0 : ∀ i, 0 ≤ u i :=
          Fin.cases (posPart_nonneg y) (Fin.cases (negPart_nonneg y)
            (Fin.cases (sub_nonneg.mpr hy_abs) fun i ↦ i.elim0))
        have hsum_u : ∑ i : Fin 3, u i = x := by
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, u, Fin.cons_zero, Fin.cons_succ,
            add_zero, ← add_assoc, posPart_add_negPart, add_sub_cancel]
        have hTy : |T y| ≤ ∑ i : Fin 3, |T (u i)| := by
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, u, Fin.cons_zero, Fin.cons_succ,
            add_zero, ← add_assoc]
          have h1 : |T y| ≤ |T y⁺| + |T y⁻| := by
            conv_lhs => rw [← posPart_sub_negPart y, map_sub]
            simpa [sub_eq_add_neg] using abs_add_le (T y⁺) (-T y⁻)
          exact h1.trans (le_add_of_nonneg_right (abs_nonneg _))
        exact hTy.trans (hDlub.1 ⟨3, u, hu0, hsum_u, rfl⟩)
      · rintro _ ⟨m, u, hu0, hsum_u, rfl⟩
        refine sum_abs_le_of_forall_sign_sum_le m (fun i ↦ T (u i)) fun s ↦ ?_
        let y_s : E := ∑ i : Fin m, if s i then u i else -u i
        have hys_abs : |y_s| ≤ x :=
          (abs_fin_sum_le m (fun i ↦ if s i then u i else -u i)).trans_eq <|
            (Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp [abs_of_nonneg (hu0 i)]).trans
              hsum_u
        have hys_Icc : y_s ∈ Set.Icc (-x) x :=
          ⟨neg_le.mp ((neg_le_abs y_s).trans hys_abs), (le_abs_self y_s).trans hys_abs⟩
        have hTs : (∑ i : Fin m, if s i then T (u i) else -T (u i)) = T y_s := by
          dsimp [y_s]; rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
        exact hTs ▸ (le_abs_self (T y_s)).trans (hb ⟨y_s, hys_Icc, rfl⟩)
  have hnorm_σ : ∀ ⦃x : E⦄, 0 ≤ x → ‖σ x‖ ≤ ‖T‖ * ‖x‖ := fun x hx ↦ by
    have : Nonempty (D_set x) := (hD_ne hx).to_subtype
    have : IsDirectedOrder (D_set x) := isDirectedOrder_of_directedOn_le (hD_dir hx)
    refine le_of_tendsto' ((hσ_spec hx).1.norm) fun a ↦ ?_
    obtain ⟨w, hw, hwa⟩ := hD_sub_smul hx a.property
    rw [← hwa, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x), mul_comm]
    exact mul_le_mul_of_nonneg_right (hconv_norm w hw) (norm_nonneg x)
  obtain ⟨M, hMod, hM_eq_σ, hM_norm_le⟩ :=
    exists_modulus_of_coneLUB T σ hlub_Icc (norm_nonneg T) hnorm_σ
  have hT_le_M : ‖T‖ ≤ ‖M‖ := T.opNorm_le_bound (norm_nonneg M) fun x ↦
    (HasSolidNorm.solid ((hMod.abs_apply_le x).trans (le_abs_self _))).trans
      ((M.le_opNorm |x|).trans_eq (by rw [norm_abs_eq_norm]))
  have hM_lwc : M.IsLWeaklyCompactOperator := by
    refine (isLWeaklyCompactSet_solidHull_iff.mpr hcl_conv_lwc).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx_norm : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    have hMmono := monotone_of_map_nonneg M hMod.1
    have habs_Mx : |M x| ≤ M |x| :=
      sup_le (hMmono (le_abs_self x)) (map_neg M x ▸ hMmono (neg_le_abs x))
    have hD_sub_conv : D_set |x| ⊆ convexHull ℝ A₀ := fun y hy ↦ by
      obtain ⟨w, hw, rfl⟩ := hD_sub_smul (abs_nonneg x) hy; rw [norm_abs_eq_norm]
      simpa using convex_convexHull ℝ A₀ hw (subset_convexHull ℝ A₀ h0_mem_A₀)
        (norm_nonneg x) (sub_nonneg.mpr hx_norm) (add_sub_cancel _ _)
    have : Nonempty (D_set |x|) := (hD_ne (abs_nonneg x)).to_subtype
    have : IsDirectedOrder (D_set |x|) := isDirectedOrder_of_directedOn_le (hD_dir (abs_nonneg x))
    have hσ_mem : σ |x| ∈ closure (convexHull ℝ A₀) :=
      isClosed_closure.mem_of_tendsto (hσ_spec (abs_nonneg x)).1
        (Eventually.of_forall fun a ↦ subset_closure (hD_sub_conv a.property))
    exact ⟨M |x|, hM_eq_σ (abs_nonneg x) ▸ hσ_mem, habs_Mx.trans (le_abs_self _)⟩
  exact ⟨hMod.isRegularOperator, M, hMod, le_antisymm hM_norm_le hT_le_M, hM_lwc⟩

/-- Every L-weakly compact operator from an AL-space `E` into an order-continuous Banach lattice
`F` is regular. -/
theorem IsLWeaklyCompactOperator.isRegularOperator_of_hasALNorm {T : E →L[ℝ] F}
    (hT : T.IsLWeaklyCompactOperator) : T.IsRegularOperator :=
  (exists_modulus_norm_eq_isLWeaklyCompactOperator_of_hasALNorm hT).1

/-- For an L-weakly compact operator `T : E →L[ℝ] F` from an AL-space `E` into an
order-continuous Banach lattice `F`, its Riesz–Kantorovich modulus preserves the operator norm:
`‖modulusOfRegular hT.isRegularOperator_of_hasALNorm‖ = ‖T‖`. -/
theorem IsLWeaklyCompactOperator.norm_modulusOfRegular_of_hasALNorm {T : E →L[ℝ] F}
    (hT : T.IsLWeaklyCompactOperator) :
    ‖modulusOfRegular hT.isRegularOperator_of_hasALNorm‖ = ‖T‖ := by
  obtain ⟨_, M, hMod, hnorm, _⟩ :=
    exists_modulus_norm_eq_isLWeaklyCompactOperator_of_hasALNorm hT
  rwa [modulusOfRegular_eq_of_isOperatorModulus _ hMod]

/-- For an L-weakly compact operator `T : E →L[ℝ] F` from an AL-space `E` into an
order-continuous Banach lattice `F`, its Riesz–Kantorovich modulus is also L-weakly compact. -/
theorem IsLWeaklyCompactOperator.isLWeaklyCompactOperator_modulusOfRegular_of_hasALNorm
    {T : E →L[ℝ] F} (hT : T.IsLWeaklyCompactOperator) :
    (modulusOfRegular hT.isRegularOperator_of_hasALNorm).IsLWeaklyCompactOperator := by
  obtain ⟨_, M, hMod, _, hMlwc⟩ :=
    exists_modulus_norm_eq_isLWeaklyCompactOperator_of_hasALNorm hT
  rwa [modulusOfRegular_eq_of_isOperatorModulus _ hMod]

end ChenWickstead

end ContinuousLinearMap

end
