module

public import PaperLib.Algebra.PseudoMVAlgebra.Basic

/-!
# Carry Calculus, Good Pairs, and Braid Equations in Pseudo MV-Algebras

This module develops Dvurečenskij's overflow carry operation `PseudoMVAlgebra.pCarry`, good pairs
`PseudoMVAlgebra.IsGoodPair`, their four-way equational characterization, unit-interval group-sum
splitting in $\Gamma(G, u)$, and the three-variable braid (Yang–Baxter) equations governing carry
normalization on an arbitrary (not necessarily commutative) Georgescu–Iorgulescu pseudo MV-algebra.

## Main declarations

- `PseudoMVAlgebra.pCarry`, `PseudoMVAlgebra.pCarry_eq_zero_iff`, `map_pCarry`,
  `UnitIntervalPseudoMV.val_pCarry`, `UnitIntervalPseudoMV.val_add_add_val_pCarry`: overflow carry
  $x^{\sim\sim} \odot y = (y^- \oplus x^\sim)^\sim$, equivalence of vanishing carry with
  `PseudoMVAlgebra.IsPartialAddDefined`, homomorphism preservation, and exact group-sum splitting
  $(x \oplus y) + \mathrm{pCarry}(x, y) = x + y$ in $\Gamma(G, u)$.
- `PseudoMVAlgebra.IsGoodPair`, `PseudoMVAlgebra.isGoodPair_tfae`,
  `PseudoMVAlgebra.isGoodPair_add_pCarry`: good-pair orthogonality $a^\sim \sqcap b = 0$, its
  four-way `List.TFAE` equivalence, and automatic goodness of $(x \oplus y, \mathrm{pCarry}(x, y))$.
- `PseudoMVAlgebra.pCarry_braid_fst`, `PseudoMVAlgebra.pCarry_braid_snd`,
  `PseudoMVAlgebra.pCarry_braid_thd`, `PseudoMVAlgebra.IsGoodPair.add_pCarry_add`,
  `PseudoMVAlgebra.pCarry_op_eq`: the three-variable braid equations for
  $(x, y) \mapsto (x \oplus y, \mathrm{pCarry}(x, y))$, good-pair preservation under carry
  insertion, and the opposite-algebra carry bridge on `Mᵃᵒᵖ`.

## References

* Jean B. Nganou, *MV-frames*, arXiv:2405.03604 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

section CarryAndGoodPairs

variable {M : Type*} [PseudoMVAlgebra M]

namespace PseudoMVAlgebra

/-- Overflow carry operation $\mathrm{pCarry}(x, y) = x^{\sim\sim} \odot y =$
$(y^- \oplus x^\sim)^\sim$ accompanying truncated addition $x \oplus y$ in a pseudo MV-algebra. -/
def pCarry (x y : M) : M :=
  pMul (pNegR (pNegR x)) y

/-- Definitional unfolding of `pCarry x y` as `pMul (pNegR (pNegR x)) y`. -/
lemma pCarry_def (x y : M) : pCarry x y = pMul (pNegR (pNegR x)) y := rfl

/-- Negation-addition formula expressing `pCarry x y` as `pNegR (pNegL y + pNegR x)`. -/
lemma pCarry_eq_pNegR_add (x y : M) : pCarry x y = pNegR (pNegL y + pNegR x) := by
  rw [pCarry_def, pMul_def, pNegL_pNegR_eq]

/-- Left negation of an overflow carry: `pNegL (pCarry x y) = pNegL y + pNegR x`. -/
@[simp, grind =]
lemma pNegL_pCarry (x y : M) : pNegL (pCarry x y) = pNegL y + pNegR x := by
  rw [pCarry_eq_pNegR_add, pNegL_pNegR_eq]

/-- Left zero absorption for overflow carry: `pCarry 0 y = 0`. -/
@[simp, grind =]
lemma pCarry_zero_left (y : M) : pCarry 0 y = 0 := by
  rw [pCarry_def, pNegR_zero, pNegR_one_eq_zero, zero_pMul]

/-- Right zero absorption for overflow carry: `pCarry x 0 = 0`. -/
@[simp, grind =]
lemma pCarry_zero_right (x : M) : pCarry x 0 = 0 := by
  rw [pCarry_def, pMul_zero]

/-- Left identity law at `1` for overflow carry: `pCarry 1 y = y`. -/
@[simp, grind =]
lemma pCarry_one_left (y : M) : pCarry 1 y = y := by
  rw [pCarry_def, pNegR_one_eq_zero, pNegR_zero, one_pMul]

/-- Evaluation of overflow carry with right argument `1`: `pCarry x 1 = pNegR (pNegR x)`. -/
@[simp, grind =]
lemma pCarry_one_right (x : M) : pCarry x 1 = pNegR (pNegR x) := by
  rw [pCarry_def, pMul_one]

/-- Overflow carry vanishes on `(x, pNegR x)`. -/
@[simp, grind =]
lemma pCarry_pNegR_self (x : M) : pCarry x (pNegR x) = 0 := by
  rw [← pNegL_eq_one_iff, pNegL_pCarry, pNegL_pNegR_eq, add_pNegR_self]

/-- Overflow carry vanishes on `(pNegL x, x)`. -/
@[simp, grind =]
lemma pCarry_pNegL_self (x : M) : pCarry (pNegL x) x = 0 := by
  rw [← pNegL_eq_one_iff, pNegL_pCarry, pNegR_pNegL_eq, pNegL_add_self]

/-- `pCarry x y = 0` holds if and only if partial addition `IsPartialAddDefined x y` is defined. -/
theorem pCarry_eq_zero_iff (x y : M) : pCarry x y = 0 ↔ IsPartialAddDefined x y := by
  rw [← pNegL_eq_one_iff, pNegL_pCarry, ← le_iff_add_pNegR_eq_one,
    isPartialAddDefined_iff_le_pNegL]

/-- Monotonicity of `pCarry` in both arguments. -/
lemma pCarry_mono {x₁ x₂ y₁ y₂ : M} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    pCarry x₁ y₁ ≤ pCarry x₂ y₂ :=
  pMul_mono ((pNegR_le_pNegR_iff _ _).mpr ((pNegR_le_pNegR_iff x₁ x₂).mpr hx)) hy

/-- The overflow carry `pCarry x y` is bounded above by its right argument `y`. -/
lemma pCarry_le_right (x y : M) : pCarry x y ≤ y :=
  pMul_le_right _ y

/-- Overflow carry distributes over binary joins in its left argument. -/
lemma pCarry_sup_left (x₁ x₂ y : M) : pCarry (x₁ ⊔ x₂) y = pCarry x₁ y ⊔ pCarry x₂ y := by
  rw [pCarry_def, pNegR_sup, pNegR_inf, sup_pMul, ← pCarry_def, ← pCarry_def]

/-- Overflow carry distributes over binary meets in its left argument. -/
lemma pCarry_inf_left (x₁ x₂ y : M) : pCarry (x₁ ⊓ x₂) y = pCarry x₁ y ⊓ pCarry x₂ y := by
  rw [pCarry_def, pNegR_inf, pNegR_sup, inf_pMul, ← pCarry_def, ← pCarry_def]

/-- Overflow carry distributes over binary joins in its right argument. -/
lemma pCarry_sup_right (x y₁ y₂ : M) : pCarry x (y₁ ⊔ y₂) = pCarry x y₁ ⊔ pCarry x y₂ :=
  pMul_sup _ y₁ y₂

/-- Overflow carry distributes over binary meets in its right argument. -/
lemma pCarry_inf_right (x y₁ y₂ : M) : pCarry x (y₁ ⊓ y₂) = pCarry x y₁ ⊓ pCarry x y₂ :=
  pMul_inf _ y₁ y₂

/-- On a symmetric pseudo MV-algebra (`IsSymmetricPseudoMV M`), `pCarry` coincides with `pMul`. -/
theorem IsSymmetricPseudoMV.pCarry_eq_pMul (hsym : IsSymmetricPseudoMV M) (x y : M) :
    pCarry x y = pMul x y := by
  rw [pCarry_def, ← hsym (pNegR x), pNegL_pNegR_eq]

/-- A pair $(a, b) \in M \times M$ is a *good pair* (`IsGoodPair a b`) if $a^\sim \sqcap b = 0$. -/
def IsGoodPair (a b : M) : Prop :=
  pNegR a ⊓ b = 0

/-- Definitional `@[simp, grind =]` characterization of `IsGoodPair`. -/
@[simp, grind =]
lemma isGoodPair_iff (a b : M) : IsGoodPair a b ↔ pNegR a ⊓ b = 0 := Iff.rfl

/-- Every pair `(1, b)` is a good pair. -/
lemma isGoodPair_one_left (b : M) : IsGoodPair 1 b := by
  rw [isGoodPair_iff, pNegR_one_eq_zero, inf_eq_left.mpr (zero_le b)]

/-- Every pair `(a, 0)` is a good pair. -/
lemma isGoodPair_zero_right (a : M) : IsGoodPair a 0 := by
  rw [isGoodPair_iff, inf_eq_right.mpr (zero_le _)]

/-- In any nontrivial pseudo MV-algebra, `(0, 1)` is not a good pair. -/
theorem not_isGoodPair_zero_one [Nontrivial M] : ¬ IsGoodPair (0 : M) 1 := by
  rw [isGoodPair_iff, pNegR_zero, inf_idem]
  exact nontrivial_iff_one_ne_zero.mp ‹Nontrivial M›

/-- Positive witness for `IsGoodPair` on a nontrivial carrier (`ThreeChain`) with distinct
elements. -/
theorem isGoodPair_one_zero_threeChain :
    IsGoodPair (1 : ThreeChain) 0 :=
  isGoodPair_zero_right 1

/-- Negative witness for `IsGoodPair` on a nontrivial carrier (`ThreeChain`). -/
theorem not_isGoodPair_zero_one_threeChain : ¬ IsGoodPair (0 : ThreeChain) 1 :=
  not_isGoodPair_zero_one

/-- Every good pair `(a, b)` is antitone (`b ≤ a`). -/
theorem IsGoodPair.le {a b : M} (h : IsGoodPair a b) : b ≤ a := by
  rw [le_iff_pNegR_pMul_eq_zero]
  exact le_antisymm ((le_inf (pMul_le_left _ _) (pMul_le_right _ _)).trans_eq h) (zero_le _)

/-- A pair `(a, b)` is good if and only if `a ⊔ pNegL b = 1`. -/
lemma isGoodPair_iff_sup_pNegL_eq_one (a b : M) :
    IsGoodPair a b ↔ a ⊔ pNegL b = 1 := by
  rw [isGoodPair_iff, ← pNegL_eq_one_iff, pNegL_inf, pNegL_pNegR_eq]

/-- A pair `(a, b)` is good if and only if `a + b = a`. -/
lemma isGoodPair_iff_add_eq_left (a b : M) :
    IsGoodPair a b ↔ a + b = a := by
  rw [isGoodPair_iff]
  have hinf : pNegR a ⊓ b = pMul (pNegR a) (a + b) := by
    simpa [pNegL_pNegR_eq] using inf_eq_pMul_pNegL_add (pNegR a) b
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [hinf, h, pNegR_pMul_self]⟩
  calc a + b = a + pMul (pNegR a) (a + b) := (add_pMul_pNegR_of_le (le_add_right a b)).symm
    _ = a + 0 := by rw [← hinf, h]
    _ = a := add_zero a

/-- A pair `(a, b)` is good if and only if `pCarry a b = b`. -/
lemma isGoodPair_iff_pCarry_eq_right (a b : M) :
    IsGoodPair a b ↔ pCarry a b = b := by
  rw [isGoodPair_iff]
  have hdecomp : (pNegR a ⊓ b) + pCarry a b = b := inf_add_pMul_pNegR (pNegR a) b
  refine ⟨fun h ↦ by rwa [h, zero_add] at hdecomp, fun h ↦ ?_⟩
  have hdef1 : IsPartialAddDefined (pNegR a ⊓ b) (pCarry a b) := by
    rw [isPartialAddDefined_iff_le_pNegL, pNegL_pCarry]
    exact inf_le_left.trans (le_add_left _ _)
  have hdef2 : IsPartialAddDefined 0 (pCarry a b) := isPartialAddDefined_zero_left _
  refine partialAdd_right_cancel hdef1 hdef2 ?_
  rw [hdecomp, zero_add, h]

/-- Four-way `List.TFAE` equivalence characterizing good pairs `(a, b)` in a pseudo MV-algebra. -/
theorem isGoodPair_tfae (a b : M) :
    [IsGoodPair a b,
     a ⊔ pNegL b = 1,
     a + b = a,
     pCarry a b = b].TFAE := by
  tfae_have 1 ↔ 2 := isGoodPair_iff_sup_pNegL_eq_one a b
  tfae_have 1 ↔ 3 := isGoodPair_iff_add_eq_left a b
  tfae_have 1 ↔ 4 := isGoodPair_iff_pCarry_eq_right a b
  tfae_finish

/-- Normalization of any pair `(x, y)` into `(x + y, pCarry x y)` produces a good pair. -/
theorem isGoodPair_add_pCarry (x y : M) : IsGoodPair (x + y) (pCarry x y) := by
  rw [isGoodPair_iff, pNegR_add, pCarry_def, inf_comm]
  exact pMul_pNegR_inf_pMul_pNegR y (pNegR x)

/-- Componentwise join preserves `IsGoodPair`. -/
lemma IsGoodPair.sup {a₁ b₁ a₂ b₂ : M} (h₁ : IsGoodPair a₁ b₁) (h₂ : IsGoodPair a₂ b₂) :
    IsGoodPair (a₁ ⊔ a₂) (b₁ ⊔ b₂) := by
  rw [isGoodPair_iff] at h₁ h₂ ⊢
  rw [pNegR_sup, inf_sup_left]
  refine le_antisymm (sup_le ?_ ?_) (zero_le _)
  · exact (inf_le_inf inf_le_left le_rfl).trans_eq h₁
  · exact (inf_le_inf inf_le_right le_rfl).trans_eq h₂

/-- Componentwise meet preserves `IsGoodPair`. -/
lemma IsGoodPair.inf {a₁ b₁ a₂ b₂ : M} (h₁ : IsGoodPair a₁ b₁) (h₂ : IsGoodPair a₂ b₂) :
    IsGoodPair (a₁ ⊓ a₂) (b₁ ⊓ b₂) := by
  rw [isGoodPair_iff] at h₁ h₂ ⊢
  rw [pNegR_inf, inf_sup_right]
  refine le_antisymm (sup_le ?_ ?_) (zero_le _)
  · exact (inf_le_inf le_rfl inf_le_left).trans_eq h₁
  · exact (inf_le_inf le_rfl inf_le_right).trans_eq h₂

end PseudoMVAlgebra

end CarryAndGoodPairs

section CarryHomAndUnitInterval

/-- Any `PseudoMVHomClass` morphism preserves `PseudoMVAlgebra.pCarry`. -/
@[simp, grind =]
theorem map_pCarry {F M N : Type*} [PseudoMVAlgebra M] [PseudoMVAlgebra N]
    [FunLike F M N] [PseudoMVHomClass F M N] (f : F) (x y : M) :
    f (PseudoMVAlgebra.pCarry x y) = PseudoMVAlgebra.pCarry (f x) (f y) := by
  rw [PseudoMVAlgebra.pCarry_def, map_pMul, map_pNegR, map_pNegR, PseudoMVAlgebra.pCarry_def]

/-- Homomorphisms preserve `PseudoMVAlgebra.IsGoodPair`. -/
theorem PseudoMVAlgebra.IsGoodPair.map {F M N : Type*} [PseudoMVAlgebra M] [PseudoMVAlgebra N]
    [FunLike F M N] [PseudoMVHomClass F M N] {a b : M} (h : PseudoMVAlgebra.IsGoodPair a b)
    (f : F) : PseudoMVAlgebra.IsGoodPair (f a) (f b) := by
  rw [PseudoMVAlgebra.isGoodPair_iff, ← map_pNegR, ← map_inf, h, map_zero]

namespace UnitIntervalPseudoMV

variable {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]
  {u : G} [Fact (0 ≤ u)]

/-- In $\Gamma(G, u)$, the carry `pCarry x y` evaluates to `(-u + x.val + y.val) ⊔ 0`. -/
@[simp, grind =]
theorem val_pCarry (x y : UnitIntervalPseudoMV G u) :
    (PseudoMVAlgebra.pCarry x y).val = (-u + x.val + y.val) ⊔ 0 := by
  rw [PseudoMVAlgebra.pCarry_def, val_pMul, val_pNegR, val_pNegR]
  simp [sub_eq_add_neg, add_assoc]

/-- Exact carry decomposition of group addition in $G$: for all $x, y \in \Gamma(G, u)$,
`(x + y).val + (pCarry x y).val = x.val + y.val`. -/
theorem val_add_add_val_pCarry (x y : UnitIntervalPseudoMV G u) :
    (x + y).val + (PseudoMVAlgebra.pCarry x y).val = x.val + y.val := by
  rw [val_add, val_pCarry]
  have h : (-u + x.val + y.val) ⊔ 0 = -((x.val + y.val) ⊓ u) + (x.val + y.val) := by
    rw [neg_inf, sup_add, neg_add_cancel, sup_comm]
    simp [add_assoc]
  rw [h, add_neg_cancel_left]

end UnitIntervalPseudoMV

end CarryHomAndUnitInterval

section BraidEquations

variable {M : Type*} [PseudoMVAlgebra M]

namespace PseudoMVAlgebra

private lemma inf_add_eq_inf_of_inf_eq_zero {u v c : M} (h : u ⊓ v = 0) :
    v ⊓ (u + c) = v ⊓ c := by
  refine le_antisymm (le_inf inf_le_left ?_) (inf_le_inf_left v (le_add_left u c))
  calc v ⊓ (u + c) ≤ (v + c) ⊓ (u + c) := inf_le_inf_right _ (le_add_right v c)
    _ = (v ⊓ u) + c := (inf_add_pMV v u c).symm
    _ = c := by rw [inf_comm, h, zero_add]

private lemma pMul_pNegL_add_pMul_inf_eq (a y c : M) :
    pMul a (pNegL y) + pMul (a ⊓ y) (pNegL y + c) = pMul a (pNegL y + c) := by
  set d := pNegL y + c
  set u := pMul a (pNegL y)
  set v := pMul y (pNegL a)
  set X := pMul a d
  set Y := pMul y d
  have huv : u ⊓ v = 0 := pMul_pNegL_inf_pMul_pNegL a y
  have hYX : (u + X) ⊓ Y ≤ X := by
    have had : a ≤ X + pNegR d := by
      have hs := sup_eq_pMul_pNegL_add a (pNegR d)
      rw [pNegL_pNegR_eq] at hs
      exact le_sup_left.trans_eq hs
    have hvX : Y ≤ v + X := by
      have hyva : y ≤ v + a := le_sup_left.trans_eq (sup_eq_pMul_pNegL_add y a)
      exact (pMul_mono hyva le_rfl).trans ((pMul_le_iff_le_pImpR (v + a) d (v + X)).mpr
        ((add_mono le_rfl had).trans_eq (add_assoc v X (pNegR d)).symm))
    calc (u + X) ⊓ Y ≤ (u + X) ⊓ (v + X) := inf_le_inf_left _ hvX
      _ = (u ⊓ v) + X := (inf_add_pMV u v X).symm
      _ = X := by rw [huv, zero_add]
  have hc1 : u + Y = X ⊔ Y := by
    have hu_eq : pMul (a ⊔ y) (pNegL y) = u := by
      rw [sup_pMul, pMul_pNegL_self, sup_eq_left.mpr (zero_le _)]
    have hYd : Y = y ⊓ c := (inf_eq_pMul_pNegL_add y c).symm
    have hsup : a ⊔ y = pMul (a ⊔ y) (pNegL y) + y := (pMul_pNegL_add_of_le le_sup_right).symm
    rw [← hu_eq, hYd]
    calc pMul (a ⊔ y) (pNegL y) + (y ⊓ c)
        = (pMul (a ⊔ y) (pNegL y) + y) ⊓ (pMul (a ⊔ y) (pNegL y) + c) := add_inf_pMV _ _ _
      _ = (a ⊔ y) ⊓ (pMul (a ⊔ y) (pNegL y) + c) := by rw [← hsup]
      _ = pMul (a ⊔ y) (pNegL (a ⊔ y) + (pMul (a ⊔ y) (pNegL y) + c)) := inf_eq_pMul_pNegL_add _ _
      _ = pMul (a ⊔ y) ((pNegL (a ⊔ y) + pMul (a ⊔ y) (pNegL y)) + c) := by rw [add_assoc]
      _ = pMul (a ⊔ y) d := by rw [pNegL_add_pMul_pNegL_of_le le_sup_right]
      _ = X ⊔ Y := sup_pMul a y d
      _ = X ⊔ (y ⊓ c) := by rw [hYd]
  calc u + pMul (a ⊓ y) d
      = u + (X ⊓ Y) := by rw [inf_pMul]
    _ = (u + X) ⊓ (u + Y) := add_inf_pMV u X Y
    _ = (u + X) ⊓ (X ⊔ Y) := by rw [hc1]
    _ = ((u + X) ⊓ X) ⊔ ((u + X) ⊓ Y) := inf_sup_left _ _ _
    _ = X := by rw [inf_eq_right.mpr (le_add_left u X), sup_eq_left.mpr hYX]

private lemma pMul_add_pNegR_pMul_pNegL_eq (a y c : M) :
    pMul a (pNegL y + c) + pMul (pNegR y) c =
      pMul (a + pNegR y) (pMul a (pNegL y) + c) := by
  set u := pMul a (pNegL y)
  set v := pMul y (pNegL a)
  set L := pMul a (pNegL y + c) + pMul (pNegR y) c
  set R := pMul (a + pNegR y) (u + c)
  have huv : u ⊓ v = 0 := pMul_pNegL_inf_pMul_pNegL a y
  have hvc_eq : v ⊓ (u + c) = v ⊓ c := inf_add_eq_inf_of_inf_eq_zero huv
  have hpv : pNegR v = a + pNegR y := by
    rw [pNegR_pMul, pNegR_pNegL_eq]
  have hdefR : IsPartialAddDefined (v ⊓ c) R := by
    rw [isPartialAddDefined_iff_le_pNegL]
    dsimp only [R]
    rw [← hpv, pNegL_pMul, pNegL_pNegR_eq]
    exact inf_le_left.trans (le_add_left _ v)
  have hdefL : IsPartialAddDefined (v ⊓ c) L := by
    rw [isPartialAddDefined_iff_le_pNegL]
    have hL_le : L ≤ a + pMul (pNegR y) c := add_mono (pMul_le_left _ _) le_rfl
    have hneg_ge : pNegL (a + pMul (pNegR y) c) ≤ pNegL L :=
      (pNegL_le_pNegL_iff L _).mpr hL_le
    have hv_le : v ≤ pNegL (a + pMul (pNegR y) c) := by
      rw [pNegL_add, pNegL_pMul, pNegL_pNegR_eq]
      exact pMul_mono (le_add_left (pNegL c) y) le_rfl
    exact (inf_le_left.trans hv_le).trans hneg_ge
  have hsumR : (v ⊓ c) + R = u + c := by
    dsimp only [R]
    rw [← hvc_eq, ← hpv]
    exact inf_add_pMul_pNegR v (u + c)
  have hmid : (v ⊓ c) + pMul (a ⊓ y) (pNegL y + c) = y ⊓ c := by
    have hvy : v ⊓ (y ⊓ c) = v ⊓ c := by
      rw [← inf_assoc, inf_eq_left.mpr (pMul_le_left y (pNegL a))]
    have hmul : pMul (pNegR v) (y ⊓ c) = pMul (a ⊓ y) (pNegL y + c) := by
      rw [hpv, inf_eq_pMul_pNegL_add y c, ← pMul_assoc, ← inf_eq_add_pNegR_pMul a y]
    rw [← hvy, ← hmul]
    exact inf_add_pMul_pNegR v (y ⊓ c)
  have hcomm : (v ⊓ c) + u = u + (v ⊓ c) := by
    have horth : (v ⊓ c) ⊓ u = 0 :=
      le_antisymm ((inf_le_inf_right u inf_le_left).trans_eq (inf_comm u v ▸ huv)) (zero_le _)
    rw [add_eq_sup_of_inf_eq_zero horth, sup_comm,
      ← add_eq_sup_of_inf_eq_zero (inf_comm (v ⊓ c) u ▸ horth)]
  have hsumL : (v ⊓ c) + L = u + c := by
    calc (v ⊓ c) + L
        = (v ⊓ c) + (u + pMul (a ⊓ y) (pNegL y + c)) + pMul (pNegR y) c := by
          rw [pMul_pNegL_add_pMul_inf_eq, add_assoc]
      _ = ((v ⊓ c) + u) + pMul (a ⊓ y) (pNegL y + c) + pMul (pNegR y) c := by
          rw [add_assoc (v ⊓ c) u]
      _ = (u + ((v ⊓ c) + pMul (a ⊓ y) (pNegL y + c))) + pMul (pNegR y) c := by
          rw [hcomm, add_assoc u]
      _ = u + ((y ⊓ c) + pMul (pNegR y) c) := by rw [hmid, add_assoc]
      _ = u + c := by rw [inf_add_pMul_pNegR]
  exact partialAdd_left_cancel hdefL hdefR (hsumL.trans hsumR.symm)

/-- First braid (Yang–Baxter) equation for carry normalization:
`(x + y) + (pCarry x y + z) = x + (y + z)`. -/
theorem pCarry_braid_fst (x y z : M) :
    (x + y) + (pCarry x y + z) = x + (y + z) := by
  rw [← add_assoc (x + y), (isGoodPair_iff_add_eq_left _ _).mp (isGoodPair_add_pCarry x y),
    add_assoc]

/-- Second braid (Yang–Baxter) equation for carry normalization:
`pCarry (x + y) (pCarry x y + z) = pCarry x (y + z) + pCarry y z`. -/
theorem pCarry_braid_snd (x y z : M) :
    pCarry (x + y) (pCarry x y + z) = pCarry x (y + z) + pCarry y z := by
  rw [← pNegL_inj, pNegL_pCarry, pNegL_add (pCarry x y) z, pNegL_pCarry, pNegR_add x y,
    pNegL_add (pCarry x (y + z)), pNegL_pCarry, pNegL_pCarry, pNegL_add y z]
  exact pMul_add_pNegR_pMul_pNegL_eq (pNegL z) y (pNegR x)

/-- Third braid (Yang–Baxter) equation for carry normalization:
`pCarry (pCarry x y) z = pCarry (pCarry x (y + z)) (pCarry y z)`. -/
theorem pCarry_braid_thd (x y z : M) :
    pCarry (pCarry x y) z = pCarry (pCarry x (y + z)) (pCarry y z) := by
  rw [← pNegL_inj, pNegL_pCarry, pNegL_pCarry, pNegL_pCarry y z]
  have h1 : pNegR (pCarry x y) = pNegR y + pNegR (pNegR (pNegR x)) := by
    rw [pCarry_def, pNegR_pMul]
  have h2 : pNegR (pCarry x (y + z)) = pNegR (y + z) + pNegR (pNegR (pNegR x)) := by
    rw [pCarry_def, pNegR_pMul]
  have hgood : (pNegL z + pNegR y) + pNegR (y + z) = pNegL z + pNegR y := by
    rw [← pNegL_pCarry y z, ← isGoodPair_iff_add_eq_left, isGoodPair_iff, pNegR_pNegL_eq,
      inf_comm]
    exact isGoodPair_add_pCarry y z
  rw [h1, h2, ← add_assoc, ← add_assoc, hgood]

/-- Good-pair preservation across carry insertion: if `IsGoodPair a b`, then
`IsGoodPair (x + a) (pCarry x a + b)` holds for every `x : M`. -/
theorem IsGoodPair.add_pCarry_add {a b : M} (hab : IsGoodPair a b) (x : M) :
    IsGoodPair (x + a) (pCarry x a + b) := by
  have ha : a + b = a := (isGoodPair_iff_add_eq_left a b).mp hab
  have hb : pCarry a b = b := (isGoodPair_iff_pCarry_eq_right a b).mp hab
  have h1 : (x + a) + (pCarry x a + b) = x + a := by
    rw [pCarry_braid_fst, ha]
  exact (isGoodPair_iff_add_eq_left _ _).mpr h1

/-- Opposite-algebra carry bridge: in `Mᵃᵒᵖ`, normalizing `(op y, op x)` agrees with normalizing
`(op (pCarry x y), op (x + y))`. -/
theorem pCarry_op_eq (x y : M) :
    pCarry (AddOpposite.op (pCarry x y)) (AddOpposite.op (x + y)) =
      pCarry (AddOpposite.op y) (AddOpposite.op x) := by
  apply AddOpposite.unop_injective
  have hgood : (pNegL y + pNegR x) + pNegR (x + y) = pNegL y + pNegR x := by
    rw [← pNegL_pCarry x y, ← isGoodPair_iff_add_eq_left, isGoodPair_iff, pNegR_pNegL_eq,
      inf_comm]
    exact isGoodPair_add_pCarry x y
  rw [pCarry_eq_pNegR_add (AddOpposite.op (pCarry x y)),
    pCarry_eq_pNegR_add (AddOpposite.op y), AddOpposite.unop_pNegR, AddOpposite.unop_pNegR]
  apply congr_arg pNegL
  simp only [AddOpposite.unop_add, AddOpposite.unop_pNegL, AddOpposite.unop_pNegR,
    AddOpposite.unop_op, pNegL_pCarry]
  exact hgood

end PseudoMVAlgebra

end BraidEquations
