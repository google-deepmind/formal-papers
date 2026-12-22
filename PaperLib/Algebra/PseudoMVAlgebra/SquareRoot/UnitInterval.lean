module

public import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.Decomposition

import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.Basic

/-!
# Unit-Interval Square Roots, Separation Witnesses, and Non-Commutative Chains

This module develops square roots on Dvurečenskij's unit-interval pseudo MV-algebras
$\Gamma(G, u)$ (`UnitIntervalPseudoMV`), proves explicit halving constructions alongside necessary
group-doubling and group-center equations, characterizes the unique strict square root
$r(x) = (x + 1)/2$ on the real unit interval $\Gamma(\mathbb{R}, 1)$, and formalizes the rational
Heisenberg-lexicographic chain $\Gamma(\mathrm{HeisenbergLex4Q}, u)$ admitting a strict square root
while refuting general non-commutative submultiplicativity and implication sub-preservation.

## Main declarations

- `UnitIntervalPseudoMV.halfSquareRoot`, `UnitIntervalPseudoMV.isStrictSquareRoot_halfSquareRoot`,
  `UnitIntervalPseudoMV.halfSquareRootBundle`: explicit strict square root `x ↦ half (x + u)` on
  $\Gamma(G, u)$ constructed from a root-monotone halving map with `half u ∈ AddSubgroup.center G`.
- `UnitIntervalPseudoMV.two_nsmul_val_apply_zero_of_isStrictSquareRoot`,
  `UnitIntervalPseudoMV.two_nsmul_val_apply_of_isStrictSquareRoot`,
  `UnitIntervalPseudoMV.two_nsmul_sub_val_apply_pNegL_of_isStrictSquareRoot`,
  `UnitIntervalPseudoMV.two_nsmul_val_apply_zero_eq_sub_booleanSquareRootPart`,
  `UnitIntervalPseudoMV.val_apply_zero_mem_center_of_strongUnit`,
  `UnitIntervalPseudoMV.unit_mem_center_of_strongUnit_of_isStrictSquareRoot`: ambient $\ell$-group
  doubling formulas and group-center membership of $r(0)$ and $u$.
- `UnitIntervalPseudoMV.realSquareRoot`, `UnitIntervalPseudoMV.isStrictSquareRoot_realSquareRoot`,
  `UnitIntervalPseudoMV.hasStrictSquareRoot_real`,
  `UnitIntervalPseudoMV.eq_realSquareRoot_of_isWeakSquareRoot`: the canonical strict square root
  $r(x) = (x + 1)/2$ on $\Gamma(\mathbb{R}, 1)$ and its uniqueness among weak square roots.
- `HeisenbergLex4Q`, `HeisenbergLex4Q.squareRoot`,
  `HeisenbergLex4Q.isStrictSquareRoot_squareRoot`,
  `HeisenbergLex4Q.hasStrictSquareRoot_unitInterval`,
  `HeisenbergLex4Q.not_forall_pMul_squareRoot_le`,
  `HeisenbergLex4Q.not_forall_squareRoot_pMul_le_sup`,
  `HeisenbergLex4Q.not_forall_pImpL_squareRoot_le`,
  `HeisenbergLex4Q.not_forall_pImpR_squareRoot_le`: $2$-divisible non-abelian rational
  Heisenberg-lexicographic $\ell$-group whose unit interval is a symmetric non-commutative chain
  with strict square root refuting general submultiplicativity and implication inequalities.

## References

* Anatolij Dvurečenskij, Omid Zahiri, *Representation and Embedding of Pseudo MV-algebras with
  Square Roots I. Strict Square Roots*, arXiv:2306.04623 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

section UnitIntervalSquareRootConstruction

namespace UnitIntervalPseudoMV

variable {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]
  {u : G} [Fact (0 ≤ u)]

/-- Explicit strict square root candidate `x ↦ ⟨half (x.val + u), ...⟩` on
`UnitIntervalPseudoMV G u` constructed from a halving map `half : G → G`. -/
def halfSquareRoot (half : G → G) (hhalf : ∀ g : G, 2 • half g = g)
    (hmono : ∀ ⦃a b : G⦄, 2 • a ≤ 2 • b → a ≤ b) (x : UnitIntervalPseudoMV G u) :
    UnitIntervalPseudoMV G u where
  val := half (x.val + u)
  val_nonneg := hmono <| by
    rw [nsmul_zero, hhalf]
    exact add_nonneg x.val_nonneg (Fact.out : 0 ≤ u)
  val_le_unit := hmono <| by
    rw [hhalf, two_nsmul]
    exact add_le_add x.val_le_unit le_rfl

/-- Underlying group value of `halfSquareRoot half hhalf hmono x`. -/
@[simp, grind =]
lemma val_halfSquareRoot (half : G → G) (hhalf : ∀ g : G, 2 • half g = g)
    (hmono : ∀ ⦃a b : G⦄, 2 • a ≤ 2 • b → a ≤ b) (x : UnitIntervalPseudoMV G u) :
    (halfSquareRoot half hhalf hmono x).val = half (x.val + u) :=
  rfl

/-- Definitional equality for `halfSquareRoot half hhalf hmono x`. -/
lemma halfSquareRoot_def (half : G → G) (hhalf : ∀ g : G, 2 • half g = g)
    (hmono : ∀ ⦃a b : G⦄, 2 • a ≤ 2 • b → a ≤ b) (x : UnitIntervalPseudoMV G u) :
    halfSquareRoot half hhalf hmono x =
      ⟨half (x.val + u), (halfSquareRoot half hhalf hmono x).val_nonneg,
        (halfSquareRoot half hhalf hmono x).val_le_unit⟩ :=
  rfl

/-- If `half : G → G` satisfies `∀ g, 2 • half g = g`, `∀ a b, 2 • a ≤ 2 • b → a ≤ b`, and
`half u ∈ AddSubgroup.center G`, then `halfSquareRoot half hhalf hmono` is the unique strict square
root on `UnitIntervalPseudoMV G u`. -/
theorem isStrictSquareRoot_halfSquareRoot (half : G → G) (hhalf : ∀ g : G, 2 • half g = g)
    (hmono : ∀ ⦃a b : G⦄, 2 • a ≤ 2 • b → a ≤ b) (hcent : half u ∈ AddSubgroup.center G) :
    IsStrictSquareRoot (halfSquareRoot half hhalf hmono : UnitIntervalPseudoMV G u → _) := by
  have hinj : ∀ {a b : G}, 2 • a = 2 • b → a = b :=
    fun h ↦ le_antisymm (hmono h.le) (hmono h.ge)
  let c := half u
  have hc_comm : ∀ g : G, g + c = c + g := AddSubgroup.mem_center_iff.mp hcent
  have hu_eq : c + c = u := by rw [← two_nsmul, hhalf]
  have hu_comm : ∀ g : G, g + u = u + g := fun g ↦ by
    rw [← hu_eq, ← add_assoc, hc_comm g, add_assoc, hc_comm g, ← add_assoc]
  have hneg_u : ∀ g : G, g - u = -u + g := fun g ↦ by
    have h := congr_arg (fun z ↦ -u + z - u) (hu_comm g)
    simpa [sub_eq_add_neg, add_assoc] using h.symm
  set r : UnitIntervalPseudoMV G u → UnitIntervalPseudoMV G u := halfSquareRoot half hhalf hmono
  have hr0 : (r 0).val = c := by rw [val_halfSquareRoot, val_zero, zero_add]
  have hweak : IsWeakSquareRoot r := by
    rw [PseudoMVAlgebra.isWeakSquareRoot_iff]
    refine ⟨fun x ↦ ext ?_, fun {x y} hxy ↦ ?_⟩
    · rw [val_pMul, val_halfSquareRoot, hneg_u]
      have hsq : -u + half (x.val + u) + half (x.val + u) = x.val := by
        rw [add_assoc, ← two_nsmul, hhalf, hu_comm x.val, neg_add_cancel_left]
      rw [hsq, sup_eq_left.mpr x.val_nonneg]
    · rw [le_def, val_halfSquareRoot]
      refine hmono ?_
      rw [hhalf, two_nsmul]
      have hm : y.val - u + y.val ≤ x.val :=
        le_sup_left.trans (by simpa only [le_def, val_pMul] using hxy)
      calc
        y.val + y.val = -u + (u + (y.val + y.val)) := (neg_add_cancel_left u _).symm
        _ = -u + ((y.val + y.val) + u) := by rw [hu_comm (y.val + y.val)]
        _ = (-u + y.val + y.val) + u := by simp only [add_assoc]
        _ = (y.val - u + y.val) + u := by rw [hneg_u]
        _ ≤ x.val + u := add_le_add hm le_rfl
  have hL : ∀ x : UnitIntervalPseudoMV G u, r (pNegL x) = pImpL (r x) (r 0) := fun x ↦ ext <| by
    have hc_le : c ≤ (r x).val := by
      rw [← hr0, ← le_def]
      exact hweak.apply_zero_le x
    have hle : u - (r x).val + c ≤ u :=
      (add_le_add (sub_le_sub_left hc_le u) le_rfl).trans_eq (sub_add_cancel u c)
    rw [val_halfSquareRoot, val_pNegL, val_pImpL, hr0, inf_eq_left.mpr hle]
    refine hinj ?_
    rw [hhalf, two_nsmul]
    have hmid : (u - (r x).val + c) + (u - (r x).val + c) = u - x.val + u := by
      calc
        (u - (r x).val + c) + (u - (r x).val + c)
          = u + ((-(r x).val + c) + u) - (r x).val + c := by simp [sub_eq_add_neg, add_assoc]
        _ = u + (u + (-(r x).val + c)) - (r x).val + c := by rw [hu_comm]
        _ = u + u + (-(r x).val + c) - (r x).val + c := by simp [sub_eq_add_neg, add_assoc]
        _ = u + u + (c + -(r x).val) - (r x).val + c := by rw [hc_comm (-(r x).val)]
        _ = u + u + c + (-(r x).val + -(r x).val) + c := by simp [sub_eq_add_neg, add_assoc]
        _ = u + u + c + -(2 • (r x).val) + c := by rw [two_nsmul, neg_add_rev]
        _ = u + u + c + -(x.val + u) + c := by rw [val_halfSquareRoot, hhalf]
        _ = (u + u) + (c + -(x.val + u)) + c := by simp only [add_assoc]
        _ = (u + u) + (-(x.val + u) + c) + c := by rw [hc_comm (-(x.val + u))]
        _ = (u + u) + -(x.val + u) + (c + c) := by simp only [add_assoc]
        _ = (u + u) + (-u + -x.val) + u := by rw [hu_eq, neg_add_rev]
        _ = u - x.val + u := by simp [sub_eq_add_neg, add_assoc]
    exact hmid.symm
  have hsym : IsSymmetricPseudoMV (UnitIntervalPseudoMV G u) :=
    isSymmetricPseudoMV_iff_comm_unit.mpr fun z _ _ ↦ hu_comm z
  rw [PseudoMVAlgebra.isStrictSquareRoot_iff, PseudoMVAlgebra.isSquareRoot_iff]
  refine ⟨⟨hweak, fun x ↦ ⟨hL x, ?_⟩⟩, ext ?_⟩
  · rw [← PseudoMVAlgebra.isSymmetricPseudoMV_iff.mp hsym x, hL x]
    ext
    rw [val_pImpL, val_pImpR, hr0]
    congr 1
    calc
      u - (r x).val + c = c + (u - (r x).val) := hc_comm _
      _ = c + (-(r x).val + u) := by
        congr 1
        have h := hu_comm (-(r x).val)
        simpa [sub_eq_add_neg] using h.symm
      _ = c - (r x).val + u := by simp [sub_eq_add_neg, add_assoc]
  · rw [hr0, val_pNegL, hr0, ← hu_eq, add_sub_cancel_right]

/-- Bundled `SquareRoot (UnitIntervalPseudoMV G u)` constructed from `halfSquareRoot`. -/
def halfSquareRootBundle (half : G → G) (hhalf : ∀ g : G, 2 • half g = g)
    (hmono : ∀ ⦃a b : G⦄, 2 • a ≤ 2 • b → a ≤ b) (hcent : half u ∈ AddSubgroup.center G) :
    SquareRoot (UnitIntervalPseudoMV G u) :=
  (isStrictSquareRoot_halfSquareRoot (u := u) half hhalf hmono hcent).isSquareRoot.toSquareRoot

/-- Underlying group value of `halfSquareRootBundle half hhalf hmono hcent x`. -/
@[simp, grind =]
lemma val_halfSquareRootBundle (half : G → G) (hhalf : ∀ g : G, 2 • half g = g)
    (hmono : ∀ ⦃a b : G⦄, 2 • a ≤ 2 • b → a ≤ b) (hcent : half u ∈ AddSubgroup.center G)
    (x : UnitIntervalPseudoMV G u) :
    (halfSquareRootBundle half hhalf hmono hcent x).val = half (x.val + u) :=
  rfl

/-- Underlying function of `halfSquareRootBundle half hhalf hmono hcent`. -/
lemma halfSquareRootBundle_def (half : G → G) (hhalf : ∀ g : G, 2 • half g = g)
    (hmono : ∀ ⦃a b : G⦄, 2 • a ≤ 2 • b → a ≤ b) (hcent : half u ∈ AddSubgroup.center G) :
    ⇑(halfSquareRootBundle (u := u) half hhalf hmono hcent) = halfSquareRoot half hhalf hmono :=
  rfl

end UnitIntervalPseudoMV

end UnitIntervalSquareRootConstruction

section UnitIntervalGroupEquations

namespace UnitIntervalPseudoMV

variable {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]
  {u : G} [Fact (0 ≤ u)]

/-- For any strict square root `r` on `UnitIntervalPseudoMV G u`, `2 • (r 0).val = u` in `G`. -/
theorem two_nsmul_val_apply_zero_of_isStrictSquareRoot
    {r : UnitIntervalPseudoMV G u → UnitIntervalPseudoMV G u} (hr : IsStrictSquareRoot r) :
    2 • (r 0).val = u := by
  have h := congr_arg val hr.apply_zero_eq_pNegL
  rw [val_pNegL, eq_sub_iff_add_eq, ← two_nsmul] at h
  exact h

/-- For any square root `r` on `UnitIntervalPseudoMV G u`,
`2 • (r 0).val = u - (booleanSquareRootPart r).val` in `G`. -/
theorem two_nsmul_val_apply_zero_eq_sub_booleanSquareRootPart
    {r : UnitIntervalPseudoMV G u → UnitIntervalPseudoMV G u} (hr : IsSquareRoot r) :
    2 • (r 0).val = u - (PseudoMVAlgebra.booleanSquareRootPart r).val := by
  have hdef : IsPartialAddDefined (r 0) (r 0) :=
    (PseudoMVAlgebra.isPartialAddDefined_iff (r 0) (r 0)).mpr
      hr.isWeakSquareRoot.pMul_apply_zero_self
  have h := congr_arg val hr.pNegL_booleanSquareRootPart
  rw [val_pNegL, val_add_of_isPartialAddDefined hdef, ← two_nsmul] at h
  exact h.symm

/-- For any square root `r` on `UnitIntervalPseudoMV G u` and every `x ∈ [0, u]`,
`x.val` commutes with `(r 0).val` in `G`. -/
theorem val_add_val_apply_zero_comm
    {r : UnitIntervalPseudoMV G u → UnitIntervalPseudoMV G u} (hr : IsSquareRoot r)
    (x : UnitIntervalPseudoMV G u) :
    x.val + (r 0).val = (r 0).val + x.val := by
  let y := pNegL (r (pNegR x))
  have hy_le : y ≤ pNegL (r 0) := hr.pNegL_apply_pNegR_le_pNegL_apply_zero x
  have hdef_yr : IsPartialAddDefined y (r 0) :=
    (PseudoMVAlgebra.isPartialAddDefined_iff_le_pNegL y (r 0)).mpr hy_le
  have hdef_ry : IsPartialAddDefined (r 0) y :=
    (PseudoMVAlgebra.isPartialAddDefined_iff_le_pNegR (r 0) y).mpr
      (hy_le.trans_eq hr.isWeakSquareRoot.pNegL_apply_zero_eq_pNegR)
  have hy_comm : y.val + (r 0).val = (r 0).val + y.val := by
    rw [← val_add_of_isPartialAddDefined hdef_yr, ← val_add_of_isPartialAddDefined hdef_ry,
      hr.add_apply_zero_comm y]
  have hyy_eq : y + y = x := hr.add_self_pNegL_apply_pNegR x
  have hu_comm : ∀ z : G, 0 ≤ z → z ≤ u → z + u = u + z :=
    isSymmetricPseudoMV_iff_comm_unit.mp hr.isSymmetricPseudoMV
  rw [← hyy_eq, val_add, inf_add, add_inf]
  congr 1
  · calc
      y.val + y.val + (r 0).val = y.val + (y.val + (r 0).val) := add_assoc _ _ _
      _ = y.val + ((r 0).val + y.val) := by rw [hy_comm]
      _ = (y.val + (r 0).val) + y.val := (add_assoc _ _ _).symm
      _ = ((r 0).val + y.val) + y.val := by rw [hy_comm]
      _ = (r 0).val + (y.val + y.val) := add_assoc _ _ _
  · exact (hu_comm (r 0).val (r 0).val_nonneg (r 0).val_le_unit).symm

/-- For any strict square root `r` on `UnitIntervalPseudoMV G u`, every `x ∈ [0, u]` satisfies
`2 • (r x).val = x.val + u` in `G`. -/
theorem two_nsmul_val_apply_of_isStrictSquareRoot
    {r : UnitIntervalPseudoMV G u → UnitIntervalPseudoMV G u} (hr : IsStrictSquareRoot r)
    (x : UnitIntervalPseudoMV G u) :
    2 • (r x).val = x.val + u := by
  have hs := hr.isSquareRoot
  let y := pNegL (r (pNegR x))
  have hyc : y ≤ r 0 :=
    (hs.pNegL_apply_pNegR_le_pNegL_apply_zero x).trans_eq hr.apply_zero_eq_pNegL.symm
  have hdef_yy : IsPartialAddDefined y y :=
    (PseudoMVAlgebra.isPartialAddDefined_iff y y).mpr
      ((hs.isWeakSquareRoot.le_apply_zero_iff y).mp hyc)
  have hdef_yr : IsPartialAddDefined y (r 0) :=
    (PseudoMVAlgebra.isPartialAddDefined_iff_le_pNegL y (r 0)).mpr
      (hs.pNegL_apply_pNegR_le_pNegL_apply_zero x)
  have hrx_val : (r x).val = y.val + (r 0).val := by
    rw [← hs.pNegL_apply_pNegR_add_apply_zero x, val_add_of_isPartialAddDefined hdef_yr]
  have hx_val : x.val = 2 • y.val := by
    rw [← hs.add_self_pNegL_apply_pNegR x, val_add_of_isPartialAddDefined hdef_yy, two_nsmul]
  have hy_comm : y.val + (r 0).val = (r 0).val + y.val := val_add_val_apply_zero_comm hs y
  calc
    2 • (r x).val = (y.val + (r 0).val) + (y.val + (r 0).val) := by rw [two_nsmul, hrx_val]
    _ = y.val + ((r 0).val + y.val) + (r 0).val := by simp only [add_assoc]
    _ = y.val + (y.val + (r 0).val) + (r 0).val := by rw [hy_comm]
    _ = (2 • y.val) + (2 • (r 0).val) := by simp only [two_nsmul, add_assoc]
    _ = x.val + u := by rw [hx_val, two_nsmul_val_apply_zero_of_isStrictSquareRoot hr]

/-- For any strict square root `r` on `UnitIntervalPseudoMV G u`, every `x ∈ [0, u]` satisfies
`2 • (u - (r (pNegL x)).val) = x.val` in `G`. -/
theorem two_nsmul_sub_val_apply_pNegL_of_isStrictSquareRoot
    {r : UnitIntervalPseudoMV G u → UnitIntervalPseudoMV G u} (hr : IsStrictSquareRoot r)
    (x : UnitIntervalPseudoMV G u) :
    2 • (u - (r (pNegL x)).val) = x.val := by
  have hs := hr.isSquareRoot
  let y := pNegL (r (pNegR x))
  have hy_eq : pNegL (r (pNegL x)) = y := by
    rw [PseudoMVAlgebra.isSymmetricPseudoMV_iff.mp hs.isSymmetricPseudoMV x]
  have hyc : y ≤ r 0 :=
    (hs.pNegL_apply_pNegR_le_pNegL_apply_zero x).trans_eq hr.apply_zero_eq_pNegL.symm
  have hdef_yy : IsPartialAddDefined y y :=
    (PseudoMVAlgebra.isPartialAddDefined_iff y y).mpr
      ((hs.isWeakSquareRoot.le_apply_zero_iff y).mp hyc)
  have hy_val : u - (r (pNegL x)).val = y.val := by
    rw [← val_pNegL, hy_eq]
  rw [hy_val, two_nsmul, ← val_add_of_isPartialAddDefined hdef_yy,
    hs.add_self_pNegL_apply_pNegR x]

/-- When `u` is a strong unit of `G` (`∀ g : G, 0 ≤ g → ∃ n : ℕ, g ≤ n • u`) and `r` is any square
root on `UnitIntervalPseudoMV G u`, `(r 0).val` belongs to the group center
`AddSubgroup.center G`. -/
theorem val_apply_zero_mem_center_of_strongUnit
    (hstrong : ∀ g : G, 0 ≤ g → ∃ n : ℕ, g ≤ n • u)
    {r : UnitIntervalPseudoMV G u → UnitIntervalPseudoMV G u} (hr : IsSquareRoot r) :
    (r 0).val ∈ AddSubgroup.center G := by
  have hcomm_bdd : ∀ (n : ℕ) {g : G}, 0 ≤ g → g ≤ n • u → g + (r 0).val = (r 0).val + g := by
    intro n
    induction n with
    | zero =>
      intro g hg0 hgu
      have hg : g = 0 := le_antisymm (by simpa only [zero_nsmul] using hgu) hg0
      rw [hg, zero_add, add_zero]
    | succ n ih =>
      intro g hg0 hgu
      let z₁ := g ⊓ (n • u)
      let z₂ := -z₁ + g
      have hz₁0 : 0 ≤ z₁ := le_inf hg0 (nsmul_nonneg (Fact.out : 0 ≤ u) n)
      have hz₁u : z₁ ≤ n • u := inf_le_right
      have hz₂0 : 0 ≤ z₂ := (neg_add_cancel z₁).symm.trans_le (add_le_add le_rfl inf_le_left)
      have hz₂u : z₂ ≤ u := by
        have hrew : z₂ = 0 ⊔ (-(n • u) + g) := by
          dsimp only [z₂, z₁]
          rw [neg_inf, sup_add, neg_add_cancel]
        rw [hrew]
        refine sup_le (Fact.out : 0 ≤ u) ?_
        rw [neg_add_le_iff_le_add]
        simpa only [succ_nsmul] using hgu
      have hc₁ := ih hz₁0 hz₁u
      have hc₂ := val_add_val_apply_zero_comm hr ⟨z₂, hz₂0, hz₂u⟩
      have hsum : z₁ + z₂ = g := add_neg_cancel_left z₁ g
      calc
        g + (r 0).val = z₁ + (z₂ + (r 0).val) := by rw [← add_assoc, hsum]
        _ = z₁ + ((r 0).val + z₂) := by rw [hc₂]
        _ = (z₁ + (r 0).val) + z₂ := (add_assoc _ _ _).symm
        _ = ((r 0).val + z₁) + z₂ := by rw [hc₁]
        _ = (r 0).val + g := by rw [add_assoc, hsum]
  have hcomm_nonneg : ∀ {g : G}, 0 ≤ g → g + (r 0).val = (r 0).val + g := fun {g} hg ↦ by
    obtain ⟨n, hn⟩ := hstrong g hg
    exact hcomm_bdd n hg hn
  rw [AddSubgroup.mem_center_iff]
  intro g
  let p := g ⊔ 0
  let q := -g + p
  have hp0 : 0 ≤ p := le_sup_right
  have hq0 : 0 ≤ q := (neg_add_cancel g).symm.trans_le (add_le_add le_rfl le_sup_left)
  have hp_comm := hcomm_nonneg hp0
  have hq_comm := hcomm_nonneg hq0
  have hnq_comm : -q + (r 0).val = (r 0).val + -q := by
    have h := congr_arg (fun z ↦ -q + z + -q) hq_comm
    simpa only [add_assoc, neg_add_cancel_left, add_neg_cancel_right, add_neg_cancel,
      add_zero] using h.symm
  have hg_eq : p + -q = g := by
    have hgp : g + q = p := add_neg_cancel_left g p
    rw [← hgp, add_neg_cancel_right]
  calc
    g + (r 0).val = p + (-q + (r 0).val) := by rw [← add_assoc, hg_eq]
    _ = p + ((r 0).val + -q) := by rw [hnq_comm]
    _ = (p + (r 0).val) + -q := (add_assoc _ _ _).symm
    _ = ((r 0).val + p) + -q := by rw [hp_comm]
    _ = (r 0).val + g := by rw [add_assoc, hg_eq]

/-- When `u` is a strong unit of `G` and `UnitIntervalPseudoMV G u` has a strict square root `r`,
`u` itself belongs to `AddSubgroup.center G`. -/
theorem unit_mem_center_of_strongUnit_of_isStrictSquareRoot
    (hstrong : ∀ g : G, 0 ≤ g → ∃ n : ℕ, g ≤ n • u)
    {r : UnitIntervalPseudoMV G u → UnitIntervalPseudoMV G u} (hr : IsStrictSquareRoot r) :
    u ∈ AddSubgroup.center G := by
  rw [← two_nsmul_val_apply_zero_of_isStrictSquareRoot hr, two_nsmul]
  exact add_mem (val_apply_zero_mem_center_of_strongUnit hstrong hr.isSquareRoot)
    (val_apply_zero_mem_center_of_strongUnit hstrong hr.isSquareRoot)

/-- When `Order.IsStrongOrderUnit u` holds in `G` and `r` is any square root on
`UnitIntervalPseudoMV G u`, `(r 0).val` belongs to `AddSubgroup.center G`. -/
theorem val_apply_zero_mem_center_of_isStrongOrderUnit (hu : Order.IsStrongOrderUnit u)
    {r : UnitIntervalPseudoMV G u → UnitIntervalPseudoMV G u} (hr : IsSquareRoot r) :
    (r 0).val ∈ AddSubgroup.center G :=
  val_apply_zero_mem_center_of_strongUnit
    ((Order.isStrongOrderUnit_iff_nonneg.mp hu).2) hr

/-- When `Order.IsStrongOrderUnit u` holds in `G` and `UnitIntervalPseudoMV G u` has a strict
square root `r`, `u` belongs to `AddSubgroup.center G`. -/
theorem unit_mem_center_of_isStrongOrderUnit_of_isStrictSquareRoot
    (hu : Order.IsStrongOrderUnit u)
    {r : UnitIntervalPseudoMV G u → UnitIntervalPseudoMV G u} (hr : IsStrictSquareRoot r) :
    u ∈ AddSubgroup.center G :=
  unit_mem_center_of_strongUnit_of_isStrictSquareRoot
    ((Order.isStrongOrderUnit_iff_nonneg.mp hu).2) hr

end UnitIntervalPseudoMV

end UnitIntervalGroupEquations

section RealUnitIntervalSquareRoot

namespace UnitIntervalPseudoMV

/-- Canonical strict square root `x ↦ (x + 1) / 2` on the standard real unit interval
`UnitIntervalPseudoMV ℝ (1 : ℝ)`. -/
noncomputable def realSquareRoot (x : UnitIntervalPseudoMV ℝ (1 : ℝ)) :
    UnitIntervalPseudoMV ℝ (1 : ℝ) :=
  halfSquareRoot (fun g : ℝ ↦ g / 2) (fun g ↦ by ring) (fun _ _ h ↦ by
    simp only [two_nsmul] at h; linarith) x

/-- Underlying real value of `realSquareRoot x` is `(x.val + 1) / 2`. -/
@[simp, grind =]
lemma val_realSquareRoot (x : UnitIntervalPseudoMV ℝ (1 : ℝ)) :
    (realSquareRoot x).val = (x.val + 1) / 2 :=
  rfl

/-- Definitional equality for `realSquareRoot x`. -/
lemma realSquareRoot_def (x : UnitIntervalPseudoMV ℝ (1 : ℝ)) :
    realSquareRoot x = ⟨(x.val + 1) / 2, (realSquareRoot x).val_nonneg,
      (realSquareRoot x).val_le_unit⟩ :=
  rfl

/-- `realSquareRoot` (`x ↦ (x + 1) / 2`) is the unique strict square root on
`UnitIntervalPseudoMV ℝ (1 : ℝ)`. -/
theorem isStrictSquareRoot_realSquareRoot : IsStrictSquareRoot realSquareRoot :=
  isStrictSquareRoot_halfSquareRoot (fun g : ℝ ↦ g / 2) (fun g ↦ by ring)
    (fun _ _ h ↦ by simp only [two_nsmul] at h; linarith)
    (AddSubgroup.mem_center_iff.mpr fun g ↦ add_comm g _)

/-- The standard real unit interval `UnitIntervalPseudoMV ℝ (1 : ℝ)` admits a strict square
root. -/
theorem hasStrictSquareRoot_real : HasStrictSquareRoot (UnitIntervalPseudoMV ℝ (1 : ℝ)) :=
  ⟨realSquareRoot, isStrictSquareRoot_realSquareRoot⟩

/-- Every weak square root on `UnitIntervalPseudoMV ℝ (1 : ℝ)` equals `realSquareRoot`
(`x ↦ (x + 1) / 2`). -/
theorem eq_realSquareRoot_of_isWeakSquareRoot
    {r : UnitIntervalPseudoMV ℝ (1 : ℝ) → UnitIntervalPseudoMV ℝ (1 : ℝ)}
    (hr : IsWeakSquareRoot r) : r = realSquareRoot :=
  hr.eq_of_isWeakSquareRoot isStrictSquareRoot_realSquareRoot.isWeakSquareRoot

end UnitIntervalPseudoMV

end RealUnitIntervalSquareRoot

section HeisenbergLex4QOrderedGroup

/-- Rational lexicographic Heisenberg $4$-tuple group $\mathbb{Q} \times_{\mathrm{lex}}
\mathrm{Heis}(\mathbb{Q})$ with addition
$(a_1, b_1, c_1, d_1) + (a_2, b_2, c_2, d_2) = (a_1 + a_2, b_1 + b_2, c_1 + c_2,
d_1 + d_2 + b_1 c_2)$, forming a $2$-divisible non-abelian linearly ordered $\ell$-group. -/
structure HeisenbergLex4Q : Type where
  /-- Leading central rational coordinate. -/
  a : ℚ
  /-- First Heisenberg rational coordinate. -/
  b : ℚ
  /-- Second Heisenberg rational coordinate. -/
  c : ℚ
  /-- Central commutator rational coordinate. -/
  d : ℚ

namespace HeisenbergLex4Q

/-- Extensionality for `HeisenbergLex4Q`. -/
@[ext]
lemma ext {p q : HeisenbergLex4Q} (ha : p.a = q.a) (hb : p.b = q.b) (hc : p.c = q.c)
    (hd : p.d = q.d) : p = q := by
  cases p; cases q; subst ha hb hc hd; rfl

/-- Zero element `(0, 0, 0, 0)` of `HeisenbergLex4Q`. -/
instance : Zero HeisenbergLex4Q := ⟨⟨0, 0, 0, 0⟩⟩

/-- Group addition on `HeisenbergLex4Q`. -/
instance : Add HeisenbergLex4Q :=
  ⟨fun p q ↦ ⟨p.a + q.a, p.b + q.b, p.c + q.c, p.d + q.d + p.b * q.c⟩⟩

/-- Group negation on `HeisenbergLex4Q`. -/
instance : Neg HeisenbergLex4Q := ⟨fun p ↦ ⟨-p.a, -p.b, -p.c, -p.d + p.b * p.c⟩⟩

/-- Group subtraction on `HeisenbergLex4Q`. -/
instance : Sub HeisenbergLex4Q :=
  ⟨fun p q ↦ ⟨p.a - q.a, p.b - q.b, p.c - q.c, p.d - q.d + q.b * q.c - p.b * q.c⟩⟩

/-- First coordinate `a` of `0 : HeisenbergLex4Q`. -/
@[simp, grind =] lemma zero_a : (0 : HeisenbergLex4Q).a = 0 := rfl

/-- Second coordinate `b` of `0 : HeisenbergLex4Q`. -/
@[simp, grind =] lemma zero_b : (0 : HeisenbergLex4Q).b = 0 := rfl

/-- Third coordinate `c` of `0 : HeisenbergLex4Q`. -/
@[simp, grind =] lemma zero_c : (0 : HeisenbergLex4Q).c = 0 := rfl

/-- Fourth coordinate `d` of `0 : HeisenbergLex4Q`. -/
@[simp, grind =] lemma zero_d : (0 : HeisenbergLex4Q).d = 0 := rfl

/-- First coordinate `a` of `p + q` in `HeisenbergLex4Q`. -/
@[simp, grind =] lemma add_a (p q : HeisenbergLex4Q) : (p + q).a = p.a + q.a := rfl

/-- Second coordinate `b` of `p + q` in `HeisenbergLex4Q`. -/
@[simp, grind =] lemma add_b (p q : HeisenbergLex4Q) : (p + q).b = p.b + q.b := rfl

/-- Third coordinate `c` of `p + q` in `HeisenbergLex4Q`. -/
@[simp, grind =] lemma add_c (p q : HeisenbergLex4Q) : (p + q).c = p.c + q.c := rfl

/-- Fourth coordinate `d` of `p + q` in `HeisenbergLex4Q`. -/
@[simp, grind =] lemma add_d (p q : HeisenbergLex4Q) : (p + q).d = p.d + q.d + p.b * q.c := rfl

/-- First coordinate `a` of `-p` in `HeisenbergLex4Q`. -/
@[simp, grind =] lemma neg_a (p : HeisenbergLex4Q) : (-p).a = -p.a := rfl

/-- Second coordinate `b` of `-p` in `HeisenbergLex4Q`. -/
@[simp, grind =] lemma neg_b (p : HeisenbergLex4Q) : (-p).b = -p.b := rfl

/-- Third coordinate `c` of `-p` in `HeisenbergLex4Q`. -/
@[simp, grind =] lemma neg_c (p : HeisenbergLex4Q) : (-p).c = -p.c := rfl

/-- Fourth coordinate `d` of `-p` in `HeisenbergLex4Q`. -/
@[simp, grind =] lemma neg_d (p : HeisenbergLex4Q) : (-p).d = -p.d + p.b * p.c := rfl

/-- First coordinate `a` of `p - q` in `HeisenbergLex4Q`. -/
@[simp, grind =] lemma sub_a (p q : HeisenbergLex4Q) : (p - q).a = p.a - q.a := rfl

/-- Second coordinate `b` of `p - q` in `HeisenbergLex4Q`. -/
@[simp, grind =] lemma sub_b (p q : HeisenbergLex4Q) : (p - q).b = p.b - q.b := rfl

/-- Third coordinate `c` of `p - q` in `HeisenbergLex4Q`. -/
@[simp, grind =] lemma sub_c (p q : HeisenbergLex4Q) : (p - q).c = p.c - q.c := rfl

/-- Fourth coordinate `d` of `p - q` in `HeisenbergLex4Q`. -/
@[simp, grind =] lemma sub_d (p q : HeisenbergLex4Q) :
    (p - q).d = p.d - q.d + q.b * q.c - p.b * q.c := rfl

/-- Non-abelian additive group structure on `HeisenbergLex4Q`. -/
instance : AddGroup HeisenbergLex4Q where
  zero := 0
  add := (· + ·)
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg p q := by ext <;> simp <;> ring
  add_assoc p q r := by ext <;> simp <;> ring
  zero_add p := by ext <;> simp
  add_zero p := by ext <;> simp
  neg_add_cancel p := by ext <;> simp
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

/-- Decidable equality on `HeisenbergLex4Q`. -/
@[instance_reducible]
def instDecidableEq : DecidableEq HeisenbergLex4Q :=
  fun p q ↦ decidable_of_iff (p.a = q.a ∧ p.b = q.b ∧ p.c = q.c ∧ p.d = q.d)
    ⟨fun ⟨ha, hb, hc, hd⟩ ↦ ext ha hb hc hd, fun h ↦ h ▸ ⟨rfl, rfl, rfl, rfl⟩⟩

attribute [instance] instDecidableEq

/-- Strict lexicographic order on `HeisenbergLex4Q`. -/
instance : LE HeisenbergLex4Q where
  le p q :=
    p.a < q.a ∨ (p.a = q.a ∧ (p.b < q.b ∨ (p.b = q.b ∧ (p.c < q.c ∨ (p.c = q.c ∧ p.d ≤ q.d)))))

/-- Unfolding characterization of the lexicographic order on `HeisenbergLex4Q`. -/
@[grind =]
lemma le_def (p q : HeisenbergLex4Q) :
    p ≤ q ↔ p.a < q.a ∨
      (p.a = q.a ∧ (p.b < q.b ∨ (p.b = q.b ∧ (p.c < q.c ∨ (p.c = q.c ∧ p.d ≤ q.d))))) :=
  Iff.rfl

private lemma lexStep_trans {x₁ x₂ x₃ : ℚ} {P₁₂ P₂₃ P₁₃ : Prop}
    (hrec : P₁₂ → P₂₃ → P₁₃)
    (h1 : x₁ < x₂ ∨ (x₁ = x₂ ∧ P₁₂)) (h2 : x₂ < x₃ ∨ (x₂ = x₃ ∧ P₂₃)) :
    x₁ < x₃ ∨ (x₁ = x₃ ∧ P₁₃) := by
  rcases h1 with ha | ⟨ha, hp1⟩ <;> rcases h2 with hb | ⟨hb, hp2⟩
  · exact Or.inl (ha.trans hb)
  · exact Or.inl (hb ▸ ha)
  · exact Or.inl (ha.symm ▸ hb)
  · exact Or.inr ⟨ha.trans hb, hrec hp1 hp2⟩

private lemma lexStep_antisymm {x₁ x₂ : ℚ} {P₁₂ P₂₁ : Prop}
    (h1 : x₁ < x₂ ∨ (x₁ = x₂ ∧ P₁₂)) (h2 : x₂ < x₁ ∨ (x₂ = x₁ ∧ P₂₁)) :
    x₁ = x₂ ∧ P₁₂ ∧ P₂₁ := by
  rcases h1 with ha | ⟨ha, hp1⟩ <;> rcases h2 with hb | ⟨hb, hp2⟩
  · exact absurd (ha.trans hb) (lt_irrefl _)
  · exact absurd (hb ▸ ha) (lt_irrefl _)
  · exact absurd (ha ▸ hb) (lt_irrefl _)
  · exact ⟨ha, hp1, hp2⟩

private lemma lexStep_total (x₁ x₂ : ℚ) {P₁₂ P₂₁ : Prop} (htot : P₁₂ ∨ P₂₁) :
    (x₁ < x₂ ∨ (x₁ = x₂ ∧ P₁₂)) ∨ (x₂ < x₁ ∨ (x₂ = x₁ ∧ P₂₁)) := by
  rcases lt_trichotomy x₁ x₂ with h | h | h
  · exact Or.inl (Or.inl h)
  · exact htot.imp (fun h1 ↦ Or.inr ⟨h, h1⟩) (fun h2 ↦ Or.inr ⟨h.symm, h2⟩)
  · exact Or.inr (Or.inl h)

private lemma lexStep_add {x₁ x₂ y₁ y₂ : ℚ} {P Q R : Prop}
    (hrec : x₁ = x₂ → y₁ = y₂ → P → Q → R)
    (h1 : x₁ < x₂ ∨ (x₁ = x₂ ∧ P)) (h2 : y₁ < y₂ ∨ (y₁ = y₂ ∧ Q)) :
    x₁ + y₁ < x₂ + y₂ ∨ (x₁ + y₁ = x₂ + y₂ ∧ R) := by
  rcases h1 with ha | ⟨ha, hp⟩ <;> rcases h2 with hb | ⟨hb, hq⟩
  · exact Or.inl (add_lt_add ha hb)
  · exact Or.inl (hb ▸ add_lt_add_of_lt_of_le ha le_rfl)
  · exact Or.inl (ha ▸ add_lt_add_of_le_of_lt le_rfl hb)
  · exact Or.inr ⟨congr_arg₂ (· + ·) ha hb, hrec ha hb hp hq⟩

/-- Strict lexicographic linear order on `HeisenbergLex4Q`. -/
instance : LinearOrder HeisenbergLex4Q where
  le_refl p := Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, le_rfl⟩⟩⟩
  le_trans p q r hpq hqr := by
    exact lexStep_trans (lexStep_trans (lexStep_trans le_trans)) hpq hqr
  le_antisymm p q hpq hqp := by
    obtain ⟨ha, hp1, hp2⟩ := lexStep_antisymm hpq hqp
    obtain ⟨hb, hp1, hp2⟩ := lexStep_antisymm hp1 hp2
    obtain ⟨hc, hd1, hd2⟩ := lexStep_antisymm hp1 hp2
    exact ext ha hb hc (le_antisymm hd1 hd2)
  le_total p q := by
    exact lexStep_total p.a q.a (lexStep_total p.b q.b (lexStep_total p.c q.c (le_total p.d q.d)))
  toDecidableLE p q := decidable_of_iff _ (le_def p q).symm
  toDecidableEq := inferInstance

private lemma add_le_add_aux {p₁ p₂ q₁ q₂ : HeisenbergLex4Q} (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂) :
    p₁ + q₁ ≤ p₂ + q₂ :=
  lexStep_add (fun _ _ ↦ lexStep_add fun hb _ ↦ lexStep_add fun _ hc hd1 hd2 ↦ by
    dsimp only [add_d]; rw [hb, hc]; linarith) hp hq

/-- Left translation invariance of `HeisenbergLex4Q`. -/
instance : AddLeftMono HeisenbergLex4Q where
  elim p _ _ hqr := add_le_add_aux (le_refl p) hqr

/-- Right translation invariance of `HeisenbergLex4Q`. -/
instance : AddRightMono HeisenbergLex4Q where
  elim p _ _ hqr := add_le_add_aux hqr (le_refl p)

end HeisenbergLex4Q

end HeisenbergLex4QOrderedGroup

section HeisenbergLex4QCounterexamples

namespace HeisenbergLex4Q

/-- Explicit halving map $(a, b, c, d) \mapsto (a/2, b/2, c/2, (4d - bc)/8)$ witnessing
$2$-divisibility of `HeisenbergLex4Q`. -/
def half (p : HeisenbergLex4Q) : HeisenbergLex4Q :=
  ⟨p.a / 2, p.b / 2, p.c / 2, (4 * p.d - p.b * p.c) / 8⟩

/-- First coordinate `a` of `HeisenbergLex4Q.half p`. -/
@[simp, grind =] lemma half_a (p : HeisenbergLex4Q) : (half p).a = p.a / 2 := rfl

/-- Second coordinate `b` of `HeisenbergLex4Q.half p`. -/
@[simp, grind =] lemma half_b (p : HeisenbergLex4Q) : (half p).b = p.b / 2 := rfl

/-- Third coordinate `c` of `HeisenbergLex4Q.half p`. -/
@[simp, grind =] lemma half_c (p : HeisenbergLex4Q) : (half p).c = p.c / 2 := rfl

/-- Fourth coordinate `d` of `HeisenbergLex4Q.half p`. -/
@[simp, grind =] lemma half_d (p : HeisenbergLex4Q) :
    (half p).d = (4 * p.d - p.b * p.c) / 8 := rfl

/-- Definitional equality for `HeisenbergLex4Q.half p`. -/
lemma half_def (p : HeisenbergLex4Q) :
    half p = ⟨p.a / 2, p.b / 2, p.c / 2, (4 * p.d - p.b * p.c) / 8⟩ := rfl

/-- Doubling `half p` recovers `p` for every `p : HeisenbergLex4Q`. -/
theorem two_nsmul_half (p : HeisenbergLex4Q) : 2 • half p = p := by
  rw [two_nsmul]
  ext <;> simp
  ring

/-- Root monotonicity of doubling in `HeisenbergLex4Q`: `2 • p ≤ 2 • q` implies `p ≤ q`. -/
theorem le_of_two_nsmul_le {p q : HeisenbergLex4Q} (h : 2 • p ≤ 2 • q) : p ≤ q := by
  refine not_lt.mp fun hlt ↦ ?_
  have h1 : q + q < p + q :=
    lt_of_le_of_ne (add_le_add_left hlt.le q) fun heq ↦ hlt.ne (add_right_cancel heq)
  have h2 : p + q < p + p :=
    lt_of_le_of_ne (add_le_add_right hlt.le p) fun heq ↦ hlt.ne (add_left_cancel heq)
  rw [two_nsmul, two_nsmul] at h
  exact not_lt_of_ge h (h1.trans h2)

/-- Central strong unit $u = (1, 0, 0, 0)$ in `HeisenbergLex4Q`. -/
def unit : HeisenbergLex4Q := ⟨1, 0, 0, 0⟩

/-- First coordinate `a` of `HeisenbergLex4Q.unit`. -/
@[simp, grind =] lemma unit_a : unit.a = 1 := rfl

/-- Second coordinate `b` of `HeisenbergLex4Q.unit`. -/
@[simp, grind =] lemma unit_b : unit.b = 0 := rfl

/-- Third coordinate `c` of `HeisenbergLex4Q.unit`. -/
@[simp, grind =] lemma unit_c : unit.c = 0 := rfl

/-- Fourth coordinate `d` of `HeisenbergLex4Q.unit`. -/
@[simp, grind =] lemma unit_d : unit.d = 0 := rfl

/-- Definitional equality for `HeisenbergLex4Q.unit`. -/
lemma unit_def : HeisenbergLex4Q.unit = ⟨1, 0, 0, 0⟩ := rfl

/-- Nonnegativity fact `0 ≤ unit` in `HeisenbergLex4Q`. -/
instance instFactZeroLeUnit : Fact ((0 : HeisenbergLex4Q) ≤ unit) :=
  ⟨Or.inl (by simp)⟩

/-- `UnitIntervalPseudoMV HeisenbergLex4Q unit` is nontrivial (`0 ≠ 1`). -/
instance : Nontrivial (UnitIntervalPseudoMV HeisenbergLex4Q unit) := by
  refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
  have ha := congr_arg (fun z ↦ z.val.a) h
  exact absurd ha (by simp)

/-- `half unit = (1/2, 0, 0, 0)` belongs to `AddSubgroup.center HeisenbergLex4Q`. -/
theorem half_unit_mem_center : half unit ∈ AddSubgroup.center HeisenbergLex4Q := by
  rw [AddSubgroup.mem_center_iff]
  intro g
  ext <;> simp
  ring

/-- Canonical strict square root `x ↦ half (x + unit)` on
`UnitIntervalPseudoMV HeisenbergLex4Q unit`. -/
def squareRoot :
    UnitIntervalPseudoMV HeisenbergLex4Q unit → UnitIntervalPseudoMV HeisenbergLex4Q unit :=
  UnitIntervalPseudoMV.halfSquareRoot half two_nsmul_half fun _ _ ↦ le_of_two_nsmul_le

/-- Underlying `HeisenbergLex4Q` value of `HeisenbergLex4Q.squareRoot x`. -/
@[simp, grind =]
lemma val_squareRoot (x : UnitIntervalPseudoMV HeisenbergLex4Q unit) :
    (squareRoot x).val = half (x.val + unit) :=
  rfl

/-- Definitional equality for `HeisenbergLex4Q.squareRoot`. -/
lemma squareRoot_def :
    squareRoot =
      UnitIntervalPseudoMV.halfSquareRoot (u := unit) half two_nsmul_half
        fun _ _ ↦ le_of_two_nsmul_le :=
  rfl

/-- `squareRoot` is a strict square root on `UnitIntervalPseudoMV HeisenbergLex4Q unit`. -/
theorem isStrictSquareRoot_squareRoot : IsStrictSquareRoot squareRoot :=
  UnitIntervalPseudoMV.isStrictSquareRoot_halfSquareRoot half two_nsmul_half
    (fun _ _ ↦ le_of_two_nsmul_le) half_unit_mem_center

/-- `UnitIntervalPseudoMV HeisenbergLex4Q unit` admits a strict square root. -/
theorem hasStrictSquareRoot_unitInterval :
    HasStrictSquareRoot (UnitIntervalPseudoMV HeisenbergLex4Q unit) :=
  ⟨squareRoot, isStrictSquareRoot_squareRoot⟩

/-- `UnitIntervalPseudoMV HeisenbergLex4Q unit` is a linearly ordered pseudo MV-chain. -/
theorem isPseudoMVChain_unitInterval :
    IsPseudoMVChain (UnitIntervalPseudoMV HeisenbergLex4Q unit) :=
  ⟨fun h ↦ by
      have ha := congr_arg (fun z ↦ z.val.a) h
      exact absurd ha (by simp),
    fun x y ↦ le_total x.val y.val⟩

/-- Addition `⊕` on `UnitIntervalPseudoMV HeisenbergLex4Q unit` is non-commutative. -/
theorem not_add_comm_unitInterval :
    ¬ ∀ x y : UnitIntervalPseudoMV HeisenbergLex4Q unit, x + y = y + x := by
  intro hcomm
  let x : UnitIntervalPseudoMV HeisenbergLex4Q unit :=
    ⟨⟨0, 1, 0, 0⟩, Or.inr ⟨rfl, Or.inl (by norm_num)⟩, Or.inl (by norm_num)⟩
  let y : UnitIntervalPseudoMV HeisenbergLex4Q unit :=
    ⟨⟨0, 0, 1, 0⟩, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl (by norm_num)⟩⟩, Or.inl (by norm_num)⟩
  have hxy := congr_arg (fun z ↦ z.val.d) (hcomm x y)
  have hs1 : (⟨0, 1, 0, 0⟩ : HeisenbergLex4Q) + ⟨0, 0, 1, 0⟩ ≤ unit :=
    Or.inl (by simp)
  have hs2 : (⟨0, 0, 1, 0⟩ : HeisenbergLex4Q) + ⟨0, 1, 0, 0⟩ ≤ unit :=
    Or.inl (by simp)
  rw [UnitIntervalPseudoMV.val_add, UnitIntervalPseudoMV.val_add,
    inf_eq_left.mpr hs1, inf_eq_left.mpr hs2] at hxy
  dsimp only [add_d] at hxy
  norm_num at hxy

private lemma not_le_of_eq_abc_gt_d {p q : HeisenbergLex4Q} (ha : p.a = q.a) (hb : p.b = q.b)
    (hc : p.c = q.c) (hd : q.d < p.d) : ¬ p ≤ q := by
  rw [le_def]
  rintro (hlt | ⟨_, hblt | ⟨_, hclt | ⟨_, hdle⟩⟩⟩)
  · exact absurd hlt (ha ▸ lt_irrefl _)
  · exact absurd hblt (hb ▸ lt_irrefl _)
  · exact absurd hclt (hc ▸ lt_irrefl _)
  · linarith

/-- Counterexample on $\Gamma(\mathrm{HeisenbergLex4Q}, u)$: `r(x) ⊙ r(y) ≤ r(x ⊙ y)` fails in
general even on a symmetric linearly ordered pseudo MV-chain with strict square root. -/
theorem not_forall_pMul_squareRoot_le :
    ¬ ∀ x y : UnitIntervalPseudoMV HeisenbergLex4Q unit,
      pMul (squareRoot x) (squareRoot y) ≤ squareRoot (pMul x y) := by
  intro h
  let x : UnitIntervalPseudoMV HeisenbergLex4Q unit :=
    ⟨⟨1 / 2, 0, 2, 0⟩, Or.inl (by norm_num), Or.inl (by norm_num)⟩
  let y : UnitIntervalPseudoMV HeisenbergLex4Q unit :=
    ⟨⟨1 / 2, 2, 0, 0⟩, Or.inl (by norm_num), Or.inl (by norm_num)⟩
  have hxy := h x y
  rw [UnitIntervalPseudoMV.le_def, UnitIntervalPseudoMV.val_pMul, val_squareRoot, val_squareRoot,
    val_squareRoot, UnitIntervalPseudoMV.val_pMul] at hxy
  have hpos1 : (0 : HeisenbergLex4Q) ≤ x.val - unit + y.val :=
    Or.inr ⟨by simp [x, y]; norm_num, Or.inl (by simp [x, y])⟩
  have hpos2 : (0 : HeisenbergLex4Q) ≤ half (x.val + unit) - unit + half (y.val + unit) :=
    Or.inl (by simp [x, y]; norm_num)
  rw [sup_eq_left.mpr hpos1, sup_eq_left.mpr hpos2] at hxy
  exact not_le_of_eq_abc_gt_d
    (by simp [x, y]; norm_num) (by simp [x, y]) (by simp [x, y])
    (by simp [x, y]; norm_num) hxy

/-- Counterexample on $\Gamma(\mathrm{HeisenbergLex4Q}, u)$:
`r(x ⊙ y) ≤ (r(x) ⊙ r(y)) ⊔ r(0)` fails in general on non-commutative pseudo MV-chains with
strict square root. -/
theorem not_forall_squareRoot_pMul_le_sup :
    ¬ ∀ x y : UnitIntervalPseudoMV HeisenbergLex4Q unit,
      squareRoot (pMul x y) ≤ pMul (squareRoot x) (squareRoot y) ⊔ squareRoot 0 := by
  intro h
  let x : UnitIntervalPseudoMV HeisenbergLex4Q unit :=
    ⟨⟨1 / 2, 2, 0, 0⟩, Or.inl (by norm_num), Or.inl (by norm_num)⟩
  let y : UnitIntervalPseudoMV HeisenbergLex4Q unit :=
    ⟨⟨1 / 2, 0, 2, 0⟩, Or.inl (by norm_num), Or.inl (by norm_num)⟩
  have hxy := h x y
  have hr0_le : squareRoot 0 ≤ pMul (squareRoot x) (squareRoot y) := by
    rw [UnitIntervalPseudoMV.le_def, val_squareRoot, UnitIntervalPseudoMV.val_zero, zero_add,
      UnitIntervalPseudoMV.val_pMul, val_squareRoot, val_squareRoot]
    have hpos : (0 : HeisenbergLex4Q) ≤ half (x.val + unit) - unit + half (y.val + unit) :=
      Or.inl (by simp [x, y]; norm_num)
    rw [sup_eq_left.mpr hpos]
    exact Or.inr ⟨by simp [x, y]; norm_num, Or.inl (by simp [x, y])⟩
  rw [sup_eq_left.mpr hr0_le, UnitIntervalPseudoMV.le_def, val_squareRoot,
    UnitIntervalPseudoMV.val_pMul, UnitIntervalPseudoMV.val_pMul, val_squareRoot,
    val_squareRoot] at hxy
  have hpos1 : (0 : HeisenbergLex4Q) ≤ x.val - unit + y.val :=
    Or.inr ⟨by simp [x, y]; norm_num, Or.inl (by simp [x, y])⟩
  have hpos2 : (0 : HeisenbergLex4Q) ≤ half (x.val + unit) - unit + half (y.val + unit) :=
    Or.inl (by simp [x, y]; norm_num)
  rw [sup_eq_left.mpr hpos1, sup_eq_left.mpr hpos2] at hxy
  exact not_le_of_eq_abc_gt_d
    (by simp [x, y]; norm_num) (by simp [x, y]) (by simp [x, y])
    (by simp [x, y]; norm_num) hxy

/-- Counterexample on $\Gamma(\mathrm{HeisenbergLex4Q}, u)$:
`r(x) → r(y) ≤ r(x → y)` fails in general on non-commutative pseudo MV-chains with strict square
root. -/
theorem not_forall_pImpL_squareRoot_le :
    ¬ ∀ x y : UnitIntervalPseudoMV HeisenbergLex4Q unit,
      pImpL (squareRoot x) (squareRoot y) ≤ squareRoot (pImpL x y) := by
  intro h
  refine not_forall_squareRoot_pMul_le_sup fun u v ↦ ?_
  simpa only [PseudoMVAlgebra.pNegR_pNegL_eq] using
    (isStrictSquareRoot_squareRoot.isSquareRoot.pImpL_le_apply_pImpL_iff v (pNegL u)).mp
      (h v (pNegL u))

/-- Counterexample on $\Gamma(\mathrm{HeisenbergLex4Q}, u)$:
`r(x) ⇝ r(y) ≤ r(x ⇝ y)` fails in general on non-commutative pseudo MV-chains with strict square
root. -/
theorem not_forall_pImpR_squareRoot_le :
    ¬ ∀ x y : UnitIntervalPseudoMV HeisenbergLex4Q unit,
      pImpR (squareRoot x) (squareRoot y) ≤ squareRoot (pImpR x y) := by
  intro h
  refine not_forall_squareRoot_pMul_le_sup fun u v ↦ ?_
  simpa only [PseudoMVAlgebra.pNegL_pNegR_eq] using
    (isStrictSquareRoot_squareRoot.isSquareRoot.pImpR_le_apply_pImpR_iff u (pNegR v)).mp
      (h u (pNegR v))

end HeisenbergLex4Q

end HeisenbergLex4QCounterexamples
