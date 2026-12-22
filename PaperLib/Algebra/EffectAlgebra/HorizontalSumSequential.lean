module

public import PaperLib.Algebra.EffectAlgebra.HorizontalSum
public import PaperLib.Algebra.EffectAlgebra.PartialMultiple
public import Mathlib.Data.Nat.Cast.Order.Ring


/-!
# Sequential Effect Algebra Structure on Horizontal Sums of Unit Intervals

This module equips the horizontal sum `HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)`
over any linearly ordered unital ring `R` with its canonical non-commutative sequential effect
algebra structure (`QuantumLogic.HorizontalSumEA.instSequentialEffectAlgebraIccSum`), extending
the sequential product of `Set.Icc (0 : R) 1` across summands via the canonical folding map
`QuantumLogic.HorizontalSumEA.fold`.

## Main declarations

- `QuantumLogic.HorizontalSumEA.fold`, `QuantumLogic.HorizontalSumEA.foldHom`: canonical folding
  effect-algebra morphism `HorizontalSumEA E E → E` identifying the two summands.
- `QuantumLogic.HorizontalSumEA.instSequentialEffectAlgebraIccSum`: non-commutative sequential
  effect algebra structure on `HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)`.
- `QuantumLogic.HorizontalSumEA.sprod_ofLeft_ofLeft`,
  `QuantumLogic.HorizontalSumEA.sprod_ofLeft_ofRight`,
  `QuantumLogic.HorizontalSumEA.sprod_ofRight_ofLeft`,
  `QuantumLogic.HorizontalSumEA.sprod_ofRight_ofRight`: embedding formulas for the sequential
  product.
- `QuantumLogic.HorizontalSumEA.nsmulOpt_ofLeft_eq_some`,
  `QuantumLogic.HorizontalSumEA.nsmulOpt_ofRight_eq_some`,
  `QuantumLogic.HorizontalSumEA.nsmulOpt_ofLeft_icc_eq_some`,
  `QuantumLogic.HorizontalSumEA.nsmulOpt_ofRight_icc_eq_some`: partial natural-number multiple
  formulas in horizontal sums.
- `QuantumLogic.HorizontalSumEA.not_seqIndep_ofLeft_ofRight`,
  `QuantumLogic.HorizontalSumEA.not_seqIndep_half_left_right`,
  `QuantumLogic.HorizontalSumEA.not_isCommutative_icc_sum`: non-commutativity witnesses for
  horizontal sums of ordered-ring unit intervals.

## References

* Shen Jun, Wu Junde, *Remarks on the sequential effect algebras*, arXiv:0903.5116 (2009)
  (source licensed under CC BY 3.0).
-/

public section

universe u v

namespace QuantumLogic

namespace HorizontalSumEA

section Fold

variable {E : Type u} [EffectAlgebra E]

/-- Canonical folding map `HorizontalSumEA E E → E` sending both summands identically to `E`. -/
@[expose] def fold : HorizontalSumEA E E → E :=
  HorizontalSumEA.cases 0 1 (fun x _ _ ↦ x) (fun y _ _ ↦ y)

/-- Normalization of `fold 0`. -/
@[simp]
theorem fold_zero : fold (0 : HorizontalSumEA E E) = 0 :=
  rfl

/-- Normalization of `fold 1`. -/
@[simp]
theorem fold_one : fold (1 : HorizontalSumEA E E) = 1 :=
  rfl

/-- `fold (ofLeft x) = x`. -/
@[simp]
theorem fold_ofLeft (x : E) : fold (ofLeft x : HorizontalSumEA E E) = x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [ofLeft_zero, fold_zero]
  · have : Nontrivial E := ⟨⟨x, 0, hx0⟩⟩
    rcases eq_or_ne x 1 with rfl | hx1
    · rw [ofLeft_one, fold_one]
    · rw [ofLeft_eq_inl hx0 hx1]; rfl

/-- `fold (ofRight y) = y`. -/
@[simp]
theorem fold_ofRight (y : E) : fold (ofRight y : HorizontalSumEA E E) = y := by
  rcases eq_or_ne y 0 with rfl | hy0
  · rw [ofRight_zero, fold_zero]
  · have : Nontrivial E := ⟨⟨y, 0, hy0⟩⟩
    rcases eq_or_ne y 1 with rfl | hy1
    · rw [ofRight_one, fold_one]
    · rw [ofRight_eq_inr hy0 hy1]; rfl

/-- When `E` is nontrivial, `fold u = 0 ↔ u = 0`. -/
@[simp]
theorem fold_eq_zero_iff [Nontrivial E] {u : HorizontalSumEA E E} : fold u = 0 ↔ u = 0 := by
  cases u using HorizontalSumEA.cases with
  | zero => exact iff_of_true rfl rfl
  | one => exact iff_of_false EffectAlgebra.one_ne_zero (fun h ↦ by cases h)
  | inl x hx0 _ => exact iff_of_false hx0 (fun h ↦ by cases h)
  | inr y hy0 _ => exact iff_of_false hy0 (fun h ↦ by cases h)

/-- `fold` preserves defined partial orthogonal sums. -/
theorem oadd_fold {u v w : HorizontalSumEA E E} (h : EffectAlgebra.oadd u v = some w) :
    EffectAlgebra.oadd (fold u) (fold v) = some (fold w) := by
  cases u using HorizontalSumEA.cases with
  | zero =>
    change EffectAlgebra.oadd (0 : HorizontalSumEA E E) v = some w at h
    rw [EffectAlgebra.zero_oadd] at h
    obtain rfl := Option.some.inj h
    exact EffectAlgebra.zero_oadd (fold v)
  | one =>
    change EffectAlgebra.oadd (1 : HorizontalSumEA E E) v = some w at h
    rw [EffectAlgebra.one_oadd_eq_some_iff] at h
    obtain ⟨rfl, rfl⟩ := h
    exact EffectAlgebra.oadd_zero (1 : E)
  | inl x₁ hx₁0 hx₁1 =>
    cases v using HorizontalSumEA.cases with
    | zero =>
      change EffectAlgebra.oadd _ (0 : HorizontalSumEA E E) = some w at h
      rw [EffectAlgebra.oadd_zero] at h
      obtain rfl := Option.some.inj h
      exact EffectAlgebra.oadd_zero x₁
    | one =>
      change EffectAlgebra.oadd _ (1 : HorizontalSumEA E E) = some w at h
      rw [EffectAlgebra.oadd_one_eq_some_iff] at h
      cases h.1
    | inl x₂ hx₂0 hx₂1 =>
      rw [← ofLeft_eq_inl hx₁0 hx₁1, ← ofLeft_eq_inl hx₂0 hx₂1, oadd_ofLeft,
        Option.map_eq_some_iff] at h
      rcases h with ⟨s, hs, rfl⟩
      rw [fold_ofLeft]
      exact hs
    | inr y₂ hy₂0 hy₂1 =>
      rw [← ofLeft_eq_inl hx₁0 hx₁1, ← ofRight_eq_inr hy₂0 hy₂1,
        oadd_ofLeft_ofRight hx₁0 hy₂0] at h
      cases h
  | inr y₁ hy₁0 hy₁1 =>
    cases v using HorizontalSumEA.cases with
    | zero =>
      change EffectAlgebra.oadd _ (0 : HorizontalSumEA E E) = some w at h
      rw [EffectAlgebra.oadd_zero] at h
      obtain rfl := Option.some.inj h
      exact EffectAlgebra.oadd_zero y₁
    | one =>
      change EffectAlgebra.oadd _ (1 : HorizontalSumEA E E) = some w at h
      rw [EffectAlgebra.oadd_one_eq_some_iff] at h
      cases h.1
    | inl x₂ hx₂0 hx₂1 =>
      rw [← ofRight_eq_inr hy₁0 hy₁1, ← ofLeft_eq_inl hx₂0 hx₂1,
        oadd_ofRight_ofLeft hy₁0 hx₂0] at h
      cases h
    | inr y₂ hy₂0 hy₂1 =>
      rw [← ofRight_eq_inr hy₁0 hy₁1, ← ofRight_eq_inr hy₂0 hy₂1, oadd_ofRight,
        Option.map_eq_some_iff] at h
      rcases h with ⟨s, hs, rfl⟩
      rw [fold_ofRight]
      exact hs

/-- Canonical folding effect-algebra morphism `HorizontalSumEA E E →+o E`. -/
@[expose] def foldHom : EffectHom (HorizontalSumEA E E) E where
  toFun := fold
  map_one' := fold_one
  map_oadd?_some' := fun _ _ _ h ↦ oadd_fold h

@[simp]
theorem coe_foldHom : (foldHom : HorizontalSumEA E E → E) = fold :=
  rfl

@[simp]
theorem foldHom_apply (u : HorizontalSumEA E E) : (foldHom : HorizontalSumEA E E → E) u = fold u :=
  rfl

end Fold

section PartialMultiple

variable {E₁ : Type u} {E₂ : Type v} [EffectAlgebra E₁] [EffectAlgebra E₂]

/-- `ofLeft` preserves partial natural-number multiples when defined in `E₁`. -/
theorem nsmulOpt_ofLeft_eq_some {n : ℕ} {x z : E₁} (h : EffectAlgebra.nsmulOpt n x = some z) :
    EffectAlgebra.nsmulOpt n (ofLeft x : HorizontalSumEA E₁ E₂) = some (ofLeft z) := by
  induction n generalizing z with
  | zero =>
    rw [EffectAlgebra.nsmulOpt_zero] at h ⊢
    obtain rfl := Option.some.inj h
    rw [ofLeft_zero]
  | succ k ih =>
    rw [EffectAlgebra.nsmulOpt_succ] at h ⊢
    cases hk : EffectAlgebra.nsmulOpt k x with
    | none => rw [hk] at h; cases h
    | some s =>
      rw [hk, Option.bind_some] at h
      rw [ih hk, Option.bind_some, oadd_ofLeft, h, Option.map_some]

/-- `ofRight` preserves partial natural-number multiples when defined in `E₂`. -/
theorem nsmulOpt_ofRight_eq_some {n : ℕ} {y z : E₂} (h : EffectAlgebra.nsmulOpt n y = some z) :
    EffectAlgebra.nsmulOpt n (ofRight y : HorizontalSumEA E₁ E₂) = some (ofRight z) := by
  induction n generalizing z with
  | zero =>
    rw [EffectAlgebra.nsmulOpt_zero] at h ⊢
    obtain rfl := Option.some.inj h
    rw [ofRight_zero]
  | succ k ih =>
    rw [EffectAlgebra.nsmulOpt_succ] at h ⊢
    cases hk : EffectAlgebra.nsmulOpt k y with
    | none => rw [hk] at h; cases h
    | some s =>
      rw [hk, Option.bind_some] at h
      rw [ih hk, Option.bind_some, oadd_ofRight, h, Option.map_some]

end PartialMultiple

section SequentialUnitInterval

variable {R : Type u} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

private noncomputable def iccSumSprod
    (u v : HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)) :
    HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1) :=
  HorizontalSumEA.cases 0 v
    (fun x _ _ ↦ ofLeft (SequentialEffectAlgebra.sprod x (fold v)))
    (fun y _ _ ↦ ofRight (SequentialEffectAlgebra.sprod y (fold v))) u

private lemma iccSumSprod_zero_left
    (v : HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)) :
    iccSumSprod 0 v = 0 :=
  rfl

private lemma iccSumSprod_one_left
    (v : HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)) :
    iccSumSprod 1 v = v :=
  rfl

private lemma iccSumSprod_one_right
    (u : HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)) :
    iccSumSprod u 1 = u := by
  cases u using HorizontalSumEA.cases with
  | zero => rfl
  | one => rfl
  | inl x hx0 hx1 =>
    dsimp only [iccSumSprod, HorizontalSumEA.cases]
    rw [fold_one, SequentialEffectAlgebra.sprod_one, ofLeft_eq_inl hx0 hx1]
  | inr y hy0 hy1 =>
    dsimp only [iccSumSprod, HorizontalSumEA.cases]
    rw [fold_one, SequentialEffectAlgebra.sprod_one, ofRight_eq_inr hy0 hy1]

private lemma iccSumSprod_ofLeft_of_ne_one {x : Set.Icc (0 : R) 1} (hx : x ≠ 1)
    (v : HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)) :
    iccSumSprod (ofLeft x) v = ofLeft (SequentialEffectAlgebra.sprod x (fold v)) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [ofLeft_zero, iccSumSprod_zero_left, SequentialEffectAlgebra.zero_sprod, ofLeft_zero]
  · rw [ofLeft_eq_inl hx0 hx]; rfl

private lemma iccSumSprod_ofRight_of_ne_one {y : Set.Icc (0 : R) 1} (hy : y ≠ 1)
    (v : HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)) :
    iccSumSprod (ofRight y) v = ofRight (SequentialEffectAlgebra.sprod y (fold v)) := by
  rcases eq_or_ne y 0 with rfl | hy0
  · rw [ofRight_zero, iccSumSprod_zero_left, SequentialEffectAlgebra.zero_sprod, ofRight_zero]
  · rw [ofRight_eq_inr hy0 hy]; rfl

private lemma fold_iccSumSprod
    (u v : HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)) :
    fold (iccSumSprod u v) = SequentialEffectAlgebra.sprod (fold u) (fold v) := by
  cases u using HorizontalSumEA.cases with
  | zero => exact (SequentialEffectAlgebra.zero_sprod (fold v)).symm
  | one => exact (SequentialEffectAlgebra.one_sprod_eq (fold v)).symm
  | inl x _ _ => exact fold_ofLeft _
  | inr y _ _ => exact fold_ofRight _

private lemma coe_sprod_icc_lt_one {x y : Set.Icc (0 : R) 1} (hx1 : x ≠ 1) :
    SequentialEffectAlgebra.sprod x y ≠ 1 := by
  intro heq
  have hv : (x : R) * y = 1 := congrArg Subtype.val heq
  have hxlt : (x : R) < 1 := lt_of_le_of_ne x.property.2 (Subtype.coe_ne_coe.mpr hx1)
  have hle : (x : R) * y ≤ x :=
    (mul_le_mul_of_nonneg_left y.property.2 x.property.1).trans_eq (mul_one (x : R))
  rw [hv] at hle
  exact absurd hle (not_le_of_gt hxlt)

private lemma coe_sprod_icc_ne_zero {x y : Set.Icc (0 : R) 1} (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    SequentialEffectAlgebra.sprod x y ≠ 0 := by
  intro heq
  have hv : (x : R) * y = 0 := congrArg Subtype.val heq
  rcases mul_eq_zero.mp hv with h | h
  · exact hx0 (Subtype.ext h)
  · exact hy0 (Subtype.ext h)

private lemma not_iccSumSprod_inl_eq_inr
    {x : Set.Icc (0 : R) 1} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    {y : Set.Icc (0 : R) 1} (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    iccSumSprod (inl x hx0 hx1) (inr y hy0 hy1) ≠
      iccSumSprod (inr y hy0 hy1) (inl x hx0 hx1) := by
  intro h
  have hL0 : SequentialEffectAlgebra.sprod x y ≠ 0 := coe_sprod_icc_ne_zero hx0 hy0
  have hL1 : SequentialEffectAlgebra.sprod x y ≠ 1 := coe_sprod_icc_lt_one hx1
  have hR0 : SequentialEffectAlgebra.sprod y x ≠ 0 := coe_sprod_icc_ne_zero hy0 hx0
  have hR1 : SequentialEffectAlgebra.sprod y x ≠ 1 := coe_sprod_icc_lt_one hy1
  change ofLeft (SequentialEffectAlgebra.sprod x y) =
    ofRight (SequentialEffectAlgebra.sprod y x) at h
  rw [ofLeft_eq_inl hL0 hL1, ofRight_eq_inr hR0 hR1] at h
  cases h

private lemma iccSumSprod_oadd
    {a b c d : HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)}
    (h : EffectAlgebra.oadd b c = some d) :
    EffectAlgebra.oadd (iccSumSprod a b) (iccSumSprod a c) = some (iccSumSprod a d) := by
  cases a using HorizontalSumEA.cases with
  | zero =>
    exact EffectAlgebra.zero_oadd (0 : HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1))
  | one => exact h
  | inl x _ _ =>
    change EffectAlgebra.oadd
      (ofLeft (SequentialEffectAlgebra.sprod x (fold b)))
      (ofLeft (SequentialEffectAlgebra.sprod x (fold c))) =
      some (ofLeft (SequentialEffectAlgebra.sprod x (fold d)))
    rw [oadd_ofLeft, SequentialEffectAlgebra.oadd_sprod (oadd_fold h), Option.map_some]
  | inr y _ _ =>
    change EffectAlgebra.oadd
      (ofRight (SequentialEffectAlgebra.sprod y (fold b)))
      (ofRight (SequentialEffectAlgebra.sprod y (fold c))) =
      some (ofRight (SequentialEffectAlgebra.sprod y (fold d)))
    rw [oadd_ofRight, SequentialEffectAlgebra.oadd_sprod (oadd_fold h), Option.map_some]

private lemma iccSumSprod_comm_of_eq_zero
    {a b : HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)}
    (h : iccSumSprod a b = 0) : iccSumSprod b a = 0 := by
  have : Nontrivial (Set.Icc (0 : R) 1) := EffectAlgebra.nontrivial_icc
  have hf : SequentialEffectAlgebra.sprod (fold a) (fold b) = 0 := by
    rw [← fold_iccSumSprod, h, fold_zero]
  have hf' := SequentialEffectAlgebra.sprod_comm_of_eq_zero hf
  rw [← fold_iccSumSprod, fold_eq_zero_iff] at hf'
  exact hf'

private lemma iccSumSprod_ocompl_comm
    {a b : HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)}
    (h : iccSumSprod a b = iccSumSprod b a) :
    iccSumSprod a (EffectAlgebra.ocompl b) = iccSumSprod (EffectAlgebra.ocompl b) a := by
  have : Nontrivial (Set.Icc (0 : R) 1) := EffectAlgebra.nontrivial_icc
  cases b using HorizontalSumEA.cases with
  | zero =>
    change iccSumSprod a (EffectAlgebra.ocompl 0) = iccSumSprod (EffectAlgebra.ocompl 0) a
    rw [EffectAlgebra.ocompl_zero, iccSumSprod_one_right, iccSumSprod_one_left]
  | one =>
    change iccSumSprod a (EffectAlgebra.ocompl 1) = iccSumSprod (EffectAlgebra.ocompl 1) a
    rw [EffectAlgebra.ocompl_one, iccSumSprod_zero_left, ← fold_eq_zero_iff,
      fold_iccSumSprod, fold_zero, SequentialEffectAlgebra.sprod_zero]
  | inl y hy0 hy1 =>
    have hyc1 : EffectAlgebra.ocompl y ≠ 1 :=
      fun heq ↦ hy0 (by simpa using congrArg EffectAlgebra.ocompl heq)
    have hbc : EffectAlgebra.ocompl (inl y hy0 hy1 :
        HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)) =
        ofLeft (EffectAlgebra.ocompl y) := by
      rw [← ofLeft_eq_inl hy0 hy1, ocompl_ofLeft]
    rw [hbc]
    cases a using HorizontalSumEA.cases with
    | zero =>
      change iccSumSprod 0 _ = iccSumSprod _ 0
      rw [iccSumSprod_zero_left]
      symm
      rw [← fold_eq_zero_iff, fold_iccSumSprod, fold_zero, SequentialEffectAlgebra.sprod_zero]
    | one =>
      change iccSumSprod 1 _ = iccSumSprod _ 1
      rw [iccSumSprod_one_left, iccSumSprod_ofLeft_of_ne_one hyc1, fold_one,
        SequentialEffectAlgebra.sprod_one]
    | inl x hx0 hx1 =>
      rw [iccSumSprod_ofLeft_of_ne_one hyc1, ← ofLeft_eq_inl hx0 hx1,
        iccSumSprod_ofLeft_of_ne_one hx1]
      have hcomm : SequentialEffectAlgebra.sprod x y = SequentialEffectAlgebra.sprod y x := by
        have hf := congrArg fold h
        rwa [fold_iccSumSprod, fold_iccSumSprod] at hf
      exact congrArg ofLeft (by
        rw [fold_ofLeft, fold_ofLeft]
        exact SequentialEffectAlgebra.seqIndep_ocompl hcomm)
    | inr z hz0 hz1 => exact absurd h.symm (not_iccSumSprod_inl_eq_inr hy0 hy1 hz0 hz1)
  | inr y hy0 hy1 =>
    have hyc1 : EffectAlgebra.ocompl y ≠ 1 :=
      fun heq ↦ hy0 (by simpa using congrArg EffectAlgebra.ocompl heq)
    have hbc : EffectAlgebra.ocompl (inr y hy0 hy1 :
        HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)) =
        ofRight (EffectAlgebra.ocompl y) := by
      rw [← ofRight_eq_inr hy0 hy1, ocompl_ofRight]
    rw [hbc]
    cases a using HorizontalSumEA.cases with
    | zero =>
      change iccSumSprod 0 _ = iccSumSprod _ 0
      rw [iccSumSprod_zero_left]
      symm
      rw [← fold_eq_zero_iff, fold_iccSumSprod, fold_zero, SequentialEffectAlgebra.sprod_zero]
    | one =>
      change iccSumSprod 1 _ = iccSumSprod _ 1
      rw [iccSumSprod_one_left, iccSumSprod_ofRight_of_ne_one hyc1, fold_one,
        SequentialEffectAlgebra.sprod_one]
    | inl z hz0 hz1 => exact absurd h (not_iccSumSprod_inl_eq_inr hz0 hz1 hy0 hy1)
    | inr x hx0 hx1 =>
      rw [iccSumSprod_ofRight_of_ne_one hyc1, ← ofRight_eq_inr hx0 hx1,
        iccSumSprod_ofRight_of_ne_one hx1]
      have hcomm : SequentialEffectAlgebra.sprod x y = SequentialEffectAlgebra.sprod y x := by
        have hf := congrArg fold h
        rwa [fold_iccSumSprod, fold_iccSumSprod] at hf
      exact congrArg ofRight (by
        rw [fold_ofRight, fold_ofRight]
        exact SequentialEffectAlgebra.seqIndep_ocompl hcomm)

private lemma iccSumSprod_assoc
    (a b c : HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)) :
    iccSumSprod a (iccSumSprod b c) = iccSumSprod (iccSumSprod a b) c := by
  cases a using HorizontalSumEA.cases with
  | zero => rfl
  | one => rfl
  | inl x _ hx1 =>
    have hx1' : SequentialEffectAlgebra.sprod x (fold b) ≠ 1 := coe_sprod_icc_lt_one hx1
    change ofLeft (SequentialEffectAlgebra.sprod x (fold (iccSumSprod b c))) =
      iccSumSprod (ofLeft (SequentialEffectAlgebra.sprod x (fold b))) c
    rw [iccSumSprod_ofLeft_of_ne_one hx1' c, fold_iccSumSprod]
    exact congrArg ofLeft (Subtype.ext
      (mul_assoc (x : R) ((fold b : Set.Icc (0 : R) 1) : R)
        ((fold c : Set.Icc (0 : R) 1) : R)).symm)
  | inr y _ hy1 =>
    have hy1' : SequentialEffectAlgebra.sprod y (fold b) ≠ 1 := coe_sprod_icc_lt_one hy1
    change ofRight (SequentialEffectAlgebra.sprod y (fold (iccSumSprod b c))) =
      iccSumSprod (ofRight (SequentialEffectAlgebra.sprod y (fold b))) c
    rw [iccSumSprod_ofRight_of_ne_one hy1' c, fold_iccSumSprod]
    exact congrArg ofRight (Subtype.ext
      (mul_assoc (y : R) ((fold b : Set.Icc (0 : R) 1) : R)
        ((fold c : Set.Icc (0 : R) 1) : R)).symm)

private lemma iccSumSprod_comm_ofLeft {z : Set.Icc (0 : R) 1} (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    {u : HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)}
    (hu : ∃ w, u = ofLeft w)
    (hcomm : SequentialEffectAlgebra.sprod z (fold u) =
      SequentialEffectAlgebra.sprod (fold u) z) :
    iccSumSprod (inl z hz0 hz1) u = iccSumSprod u (inl z hz0 hz1) := by
  have : Nontrivial (Set.Icc (0 : R) 1) := EffectAlgebra.nontrivial_icc
  rcases hu with ⟨w, rfl⟩
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [ofLeft_zero, iccSumSprod_zero_left, ← fold_eq_zero_iff, fold_iccSumSprod, fold_zero,
      SequentialEffectAlgebra.sprod_zero]
  · rcases eq_or_ne w 1 with rfl | hw1
    · rw [ofLeft_one, iccSumSprod_one_left, ← ofLeft_eq_inl hz0 hz1,
        iccSumSprod_ofLeft_of_ne_one hz1, fold_one, SequentialEffectAlgebra.sprod_one]
    · rw [← ofLeft_eq_inl hz0 hz1, iccSumSprod_ofLeft_of_ne_one hz1,
        iccSumSprod_ofLeft_of_ne_one hw1, fold_ofLeft, fold_ofLeft]
      rw [fold_ofLeft] at hcomm
      exact congrArg ofLeft hcomm

private lemma iccSumSprod_comm_ofRight {z : Set.Icc (0 : R) 1} (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    {u : HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)}
    (hu : ∃ w, u = ofRight w)
    (hcomm : SequentialEffectAlgebra.sprod z (fold u) =
      SequentialEffectAlgebra.sprod (fold u) z) :
    iccSumSprod (inr z hz0 hz1) u = iccSumSprod u (inr z hz0 hz1) := by
  have : Nontrivial (Set.Icc (0 : R) 1) := EffectAlgebra.nontrivial_icc
  rcases hu with ⟨w, rfl⟩
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [ofRight_zero, iccSumSprod_zero_left, ← fold_eq_zero_iff, fold_iccSumSprod, fold_zero,
      SequentialEffectAlgebra.sprod_zero]
  · rcases eq_or_ne w 1 with rfl | hw1
    · rw [ofRight_one, iccSumSprod_one_left, ← ofRight_eq_inr hz0 hz1,
        iccSumSprod_ofRight_of_ne_one hz1, fold_one, SequentialEffectAlgebra.sprod_one]
    · rw [← ofRight_eq_inr hz0 hz1, iccSumSprod_ofRight_of_ne_one hz1,
        iccSumSprod_ofRight_of_ne_one hw1, fold_ofRight, fold_ofRight]
      rw [fold_ofRight] at hcomm
      exact congrArg ofRight hcomm

private lemma in_left_of_comm_inl {z : Set.Icc (0 : R) 1} (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    {a : HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)}
    (ha : iccSumSprod (inl z hz0 hz1) a = iccSumSprod a (inl z hz0 hz1)) :
    ∃ x : Set.Icc (0 : R) 1, a = ofLeft x := by
  have : Nontrivial (Set.Icc (0 : R) 1) := EffectAlgebra.nontrivial_icc
  rcases eq_ofLeft_or_ofRight a with h | ⟨y, rfl⟩
  · exact h
  · rcases eq_or_ne y 0 with rfl | hy0
    · exact ⟨0, by rw [ofRight_zero, ofLeft_zero]⟩
    · rcases eq_or_ne y 1 with rfl | hy1
      · exact ⟨1, by rw [ofRight_one, ofLeft_one]⟩
      · rw [ofRight_eq_inr hy0 hy1] at ha
        exact absurd ha (not_iccSumSprod_inl_eq_inr hz0 hz1 hy0 hy1)

private lemma in_right_of_comm_inr {z : Set.Icc (0 : R) 1} (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    {a : HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)}
    (ha : iccSumSprod (inr z hz0 hz1) a = iccSumSprod a (inr z hz0 hz1)) :
    ∃ y : Set.Icc (0 : R) 1, a = ofRight y := by
  have : Nontrivial (Set.Icc (0 : R) 1) := EffectAlgebra.nontrivial_icc
  rcases eq_ofLeft_or_ofRight a with ⟨x, rfl⟩ | h
  · rcases eq_or_ne x 0 with rfl | hx0
    · exact ⟨0, by rw [ofLeft_zero, ofRight_zero]⟩
    · rcases eq_or_ne x 1 with rfl | hx1
      · exact ⟨1, by rw [ofLeft_one, ofRight_one]⟩
      · rw [ofLeft_eq_inl hx0 hx1] at ha
        exact absurd ha.symm (not_iccSumSprod_inl_eq_inr hx0 hx1 hz0 hz1)
  · exact h

private lemma iccSumSprod_sprod_comm
    {a b c : HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)}
    (ha : iccSumSprod c a = iccSumSprod a c) (hb : iccSumSprod c b = iccSumSprod b c) :
    iccSumSprod c (iccSumSprod a b) = iccSumSprod (iccSumSprod a b) c := by
  have : Nontrivial (Set.Icc (0 : R) 1) := EffectAlgebra.nontrivial_icc
  have hfa : SequentialEffectAlgebra.sprod (fold c) (fold a) =
      SequentialEffectAlgebra.sprod (fold a) (fold c) := by
    have h := congrArg fold ha
    rwa [fold_iccSumSprod, fold_iccSumSprod] at h
  have hfb : SequentialEffectAlgebra.sprod (fold c) (fold b) =
      SequentialEffectAlgebra.sprod (fold b) (fold c) := by
    have h := congrArg fold hb
    rwa [fold_iccSumSprod, fold_iccSumSprod] at h
  have hfab := SequentialEffectAlgebra.seqIndep_sprod hfa hfb
  rw [← fold_iccSumSprod] at hfab
  cases c using HorizontalSumEA.cases with
  | zero =>
    change iccSumSprod 0 _ = iccSumSprod _ 0
    rw [iccSumSprod_zero_left]
    symm
    rw [← fold_eq_zero_iff, fold_iccSumSprod, fold_zero, SequentialEffectAlgebra.sprod_zero]
  | one =>
    change iccSumSprod 1 _ = iccSumSprod _ 1
    rw [iccSumSprod_one_left]
    exact (iccSumSprod_one_right _).symm
  | inl z hz0 hz1 =>
    refine iccSumSprod_comm_ofLeft hz0 hz1 ?_ hfab
    rcases in_left_of_comm_inl hz0 hz1 ha with ⟨x, rfl⟩
    rcases in_left_of_comm_inl hz0 hz1 hb with ⟨y, rfl⟩
    rcases eq_or_ne x 0 with rfl | hx0
    · exact ⟨0, by rw [ofLeft_zero, iccSumSprod_zero_left]⟩
    · rcases eq_or_ne x 1 with rfl | hx1
      · exact ⟨y, by rw [ofLeft_one, iccSumSprod_one_left]⟩
      · rw [iccSumSprod_ofLeft_of_ne_one hx1]
        exact ⟨_, rfl⟩
  | inr z hz0 hz1 =>
    refine iccSumSprod_comm_ofRight hz0 hz1 ?_ hfab
    rcases in_right_of_comm_inr hz0 hz1 ha with ⟨x, rfl⟩
    rcases in_right_of_comm_inr hz0 hz1 hb with ⟨y, rfl⟩
    rcases eq_or_ne x 0 with rfl | hx0
    · exact ⟨0, by rw [ofRight_zero, iccSumSprod_zero_left]⟩
    · rcases eq_or_ne x 1 with rfl | hx1
      · exact ⟨y, by rw [ofRight_one, iccSumSprod_one_left]⟩
      · rw [iccSumSprod_ofRight_of_ne_one hx1]
        exact ⟨_, rfl⟩

private lemma iccSumSprod_osum_comm
    {a b c : HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)}
    (hab : EffectAlgebra.Orth a b)
    (ha : iccSumSprod c a = iccSumSprod a c) (hb : iccSumSprod c b = iccSumSprod b c) :
    iccSumSprod c (EffectAlgebra.osum a b) = iccSumSprod (EffectAlgebra.osum a b) c := by
  have : Nontrivial (Set.Icc (0 : R) 1) := EffectAlgebra.nontrivial_icc
  have hoadd := EffectAlgebra.oadd_eq_some_osum hab
  have hfa : SequentialEffectAlgebra.sprod (fold c) (fold a) =
      SequentialEffectAlgebra.sprod (fold a) (fold c) := by
    have h := congrArg fold ha
    rw [fold_iccSumSprod, fold_iccSumSprod] at h
    exact h
  have hfb : SequentialEffectAlgebra.sprod (fold c) (fold b) =
      SequentialEffectAlgebra.sprod (fold b) (fold c) := by
    have h := congrArg fold hb
    rw [fold_iccSumSprod, fold_iccSumSprod] at h
    exact h
  have hfab := SequentialEffectAlgebra.seqIndep_osum (c := fold c)
    (EffectAlgebra.orth_iff_exists.mpr ⟨_, oadd_fold hoadd⟩) hfa hfb
  rw [EffectAlgebra.osum_of_oadd_eq_some (oadd_fold hoadd)] at hfab
  cases c using HorizontalSumEA.cases with
  | zero =>
    change iccSumSprod 0 _ = iccSumSprod _ 0
    rw [iccSumSprod_zero_left]
    symm
    rw [← fold_eq_zero_iff, fold_iccSumSprod, fold_zero, SequentialEffectAlgebra.sprod_zero]
  | one =>
    change iccSumSprod 1 _ = iccSumSprod _ 1
    rw [iccSumSprod_one_left]
    exact (iccSumSprod_one_right _).symm
  | inl z hz0 hz1 =>
    refine iccSumSprod_comm_ofLeft hz0 hz1 ?_ hfab
    rcases in_left_of_comm_inl hz0 hz1 ha with ⟨x, rfl⟩
    rcases in_left_of_comm_inl hz0 hz1 hb with ⟨y, rfl⟩
    rw [oadd_ofLeft, Option.map_eq_some_iff] at hoadd
    rcases hoadd with ⟨w, _, hw⟩
    exact ⟨w, hw.symm⟩
  | inr z hz0 hz1 =>
    refine iccSumSprod_comm_ofRight hz0 hz1 ?_ hfab
    rcases in_right_of_comm_inr hz0 hz1 ha with ⟨x, rfl⟩
    rcases in_right_of_comm_inr hz0 hz1 hb with ⟨y, rfl⟩
    rw [oadd_ofRight, Option.map_eq_some_iff] at hoadd
    rcases hoadd with ⟨w, _, hw⟩
    exact ⟨w, hw.symm⟩

/-- Non-commutative sequential effect algebra structure on the horizontal sum
`HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)` over any linearly ordered unital ring
`R`. -/
noncomputable instance instSequentialEffectAlgebraIccSum :
    SequentialEffectAlgebra (HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)) where
  sprod u v :=
    HorizontalSumEA.cases 0 v
      (fun x _ _ ↦ ofLeft (SequentialEffectAlgebra.sprod x (fold v)))
      (fun y _ _ ↦ ofRight (SequentialEffectAlgebra.sprod y (fold v))) u
  oadd_sprod h := by exact iccSumSprod_oadd h
  one_sprod _ := rfl
  sprod_comm_of_eq_zero h := by exact iccSumSprod_comm_of_eq_zero h
  seqIndep_ocompl h := by exact iccSumSprod_ocompl_comm h
  sprod_assoc_of_seqIndep c _ := by exact iccSumSprod_assoc _ _ c
  seqIndep_sprod ha hb := by exact iccSumSprod_sprod_comm ha hb
  seqIndep_osum hab ha hb := by exact iccSumSprod_osum_comm hab ha hb

private lemma sprod_eq_iccSumSprod
    (u v : HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)) :
    SequentialEffectAlgebra.sprod u v = iccSumSprod u v :=
  rfl

/-- Sequential product formula for two elements from the left summand. -/
@[simp]
theorem sprod_ofLeft_ofLeft (x y : Set.Icc (0 : R) 1) :
    SequentialEffectAlgebra.sprod
      (ofLeft x : HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)) (ofLeft y) =
      ofLeft (SequentialEffectAlgebra.sprod x y) := by
  have : Nontrivial (Set.Icc (0 : R) 1) := EffectAlgebra.nontrivial_icc
  rcases eq_or_ne x 1 with rfl | hx1
  · rw [ofLeft_one, SequentialEffectAlgebra.one_sprod_eq, SequentialEffectAlgebra.one_sprod_eq]
  · rw [sprod_eq_iccSumSprod, iccSumSprod_ofLeft_of_ne_one hx1, fold_ofLeft]

/-- Sequential product formula for a left-summand element (`x ≠ 1`) followed by a right-summand
element. -/
@[simp]
theorem sprod_ofLeft_ofRight {x : Set.Icc (0 : R) 1} (hx : x ≠ 1) (y : Set.Icc (0 : R) 1) :
    SequentialEffectAlgebra.sprod
      (ofLeft x : HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)) (ofRight y) =
      ofLeft (SequentialEffectAlgebra.sprod x y) := by
  rw [sprod_eq_iccSumSprod, iccSumSprod_ofLeft_of_ne_one hx, fold_ofRight]

/-- Sequential product formula for a right-summand element (`x ≠ 1`) followed by a left-summand
element. -/
@[simp]
theorem sprod_ofRight_ofLeft {x : Set.Icc (0 : R) 1} (hx : x ≠ 1) (y : Set.Icc (0 : R) 1) :
    SequentialEffectAlgebra.sprod
      (ofRight x : HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)) (ofLeft y) =
      ofRight (SequentialEffectAlgebra.sprod x y) := by
  rw [sprod_eq_iccSumSprod, iccSumSprod_ofRight_of_ne_one hx, fold_ofLeft]

/-- Sequential product formula for two elements from the right summand. -/
@[simp]
theorem sprod_ofRight_ofRight (x y : Set.Icc (0 : R) 1) :
    SequentialEffectAlgebra.sprod
      (ofRight x : HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)) (ofRight y) =
      ofRight (SequentialEffectAlgebra.sprod x y) := by
  have : Nontrivial (Set.Icc (0 : R) 1) := EffectAlgebra.nontrivial_icc
  rcases eq_or_ne x 1 with rfl | hx1
  · rw [ofRight_one, SequentialEffectAlgebra.one_sprod_eq, SequentialEffectAlgebra.one_sprod_eq]
  · rw [sprod_eq_iccSumSprod, iccSumSprod_ofRight_of_ne_one hx1, fold_ofRight]

private lemma nsmulOpt_icc_eq_some_of_le_aux {n : ℕ} {x : Set.Icc (0 : R) 1}
    (h : (n : R) * x ≤ 1) :
    EffectAlgebra.nsmulOpt n x =
      some ⟨(n : R) * x, ⟨mul_nonneg (Nat.cast_nonneg n) x.property.1, h⟩⟩ := by
  induction n with
  | zero =>
    rw [EffectAlgebra.nsmulOpt_zero]
    congr 1; ext; simp
  | succ k ih =>
    have hk : (k : R) * x ≤ 1 := by
      have hk_le : (k : R) * x ≤ ((k + 1 : ℕ) : R) * x := by
        have h1 : (k : R) ≤ ((k + 1 : ℕ) : R) := by
          push_cast
          exact le_add_of_nonneg_right zero_le_one
        exact mul_le_mul_of_nonneg_right h1 x.property.1
      exact hk_le.trans h
    rw [EffectAlgebra.nsmulOpt_succ, ih hk, Option.bind_some]
    have heq : (k : R) * x + x = ((k + 1 : ℕ) : R) * x := by
      push_cast
      rw [add_mul, one_mul]
    have hadd : (⟨(k : R) * x, ⟨mul_nonneg (Nat.cast_nonneg k) x.property.1, hk⟩⟩ :
        Set.Icc (0 : R) 1).val + x.val ≤ 1 := by
      change (k : R) * x + x ≤ 1
      exact heq ▸ h
    rw [EffectAlgebra.oadd_icc_of_add_le_one hadd]
    congr 1; ext
    exact heq

/-- Defined partial natural-number multiple formula for left-summand elements of
`HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)`. -/
theorem nsmulOpt_ofLeft_icc_eq_some {n : ℕ} {x : Set.Icc (0 : R) 1} (h : (n : R) * x ≤ 1) :
    EffectAlgebra.nsmulOpt n
        (ofLeft x : HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)) =
      some (ofLeft ⟨(n : R) * x, ⟨mul_nonneg (Nat.cast_nonneg n) x.property.1, h⟩⟩) :=
  nsmulOpt_ofLeft_eq_some (nsmulOpt_icc_eq_some_of_le_aux h)

/-- Defined partial natural-number multiple formula for right-summand elements of
`HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)`. -/
theorem nsmulOpt_ofRight_icc_eq_some {n : ℕ} {y : Set.Icc (0 : R) 1} (h : (n : R) * y ≤ 1) :
    EffectAlgebra.nsmulOpt n
        (ofRight y : HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)) =
      some (ofRight ⟨(n : R) * y, ⟨mul_nonneg (Nat.cast_nonneg n) y.property.1, h⟩⟩) :=
  nsmulOpt_ofRight_eq_some (nsmulOpt_icc_eq_some_of_le_aux h)

/-- Any two nontrivial interior elements from opposite summands of
`HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)` fail to be sequentially independent. -/
theorem not_seqIndep_ofLeft_ofRight {x y : Set.Icc (0 : R) 1}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    ¬ SequentialEffectAlgebra.SeqIndep
      (ofLeft x : HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)) (ofRight y) := by
  intro hind
  rw [SequentialEffectAlgebra.seqIndep_iff, sprod_ofLeft_ofRight hx1,
    sprod_ofRight_ofLeft hy1] at hind
  rw [ofLeft_eq_inl (coe_sprod_icc_ne_zero hx0 hy0) (coe_sprod_icc_lt_one hx1),
    ofRight_eq_inr (coe_sprod_icc_ne_zero hy0 hx0) (coe_sprod_icc_lt_one hy1)] at hind
  cases hind

end SequentialUnitInterval

section NonCommutativityWitnesses

/-- In `HorizontalSumEA (Set.Icc (0 : S) 1) (Set.Icc (0 : S) 1)` over any linearly ordered division
ring `S`, `ofLeft (1 / 2)` and `ofRight (1 / 2)` are not sequentially independent. -/
theorem not_seqIndep_half_left_right {S : Type u}
    [DivisionRing S] [LinearOrder S] [IsStrictOrderedRing S] :
    let h : Set.Icc (0 : S) 1 :=
      ⟨1 / 2, div_nonneg zero_le_one zero_le_two, div_le_one_of_le₀ one_le_two zero_le_two⟩
    ¬ SequentialEffectAlgebra.SeqIndep
      (ofLeft h : HorizontalSumEA (Set.Icc (0 : S) 1) (Set.Icc (0 : S) 1)) (ofRight h) := by
  intro h
  have hh0 : h ≠ 0 := fun e ↦
    ne_of_gt (div_pos (one_pos : (0 : S) < 1) two_pos) (congrArg Subtype.val e)
  have hh1 : h ≠ 1 := by
    intro e
    have hv : (1 / 2 : S) = 1 := congrArg Subtype.val e
    rw [one_div] at hv
    exact ne_of_lt (inv_lt_one_of_one_lt₀ (one_lt_two : (1 : S) < 2)) hv
  exact not_seqIndep_ofLeft_ofRight hh0 hh1 hh0 hh1

/-- The horizontal sum `HorizontalSumEA (Set.Icc (0 : S) 1) (Set.Icc (0 : S) 1)` over any linearly
ordered division ring `S` is not commutative. -/
theorem not_isCommutative_icc_sum {S : Type u}
    [DivisionRing S] [LinearOrder S] [IsStrictOrderedRing S] :
    ¬ SequentialEffectAlgebra.IsCommutative
      (HorizontalSumEA (Set.Icc (0 : S) 1) (Set.Icc (0 : S) 1)) := by
  intro hc
  exact not_seqIndep_half_left_right (S := S)
    (SequentialEffectAlgebra.seqIndep_of_isCommutative hc _ _)

end NonCommutativityWitnesses

end HorizontalSumEA

end QuantumLogic
