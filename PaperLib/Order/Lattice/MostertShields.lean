/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Lattice.ArchimedeanTNorm

/-!
# Mostert–Shields Ordinal Sum Decomposition and Off-Diagonal Continuity of Residuation

This module formalizes subinterval component order-isomorphisms (`TNorm.IsComponentIso`), adjacent
bounding idempotents (`TNorm.lowerIdempotent` and `TNorm.upperIdempotent`), affine rescaling of
continuous triangular norms on closed idempotent intervals
(`Order.ContinuousTNorm.subintervalTNorm`), the Mostert–Shields ordinal sum component theorem
(`Order.ContinuousTNorm.mostert_shields`), off-diagonal continuity of residuation
(`TNorm.HasOffDiagContinuousResid`, Condition $(\mathrm{S})$), its characterization via product
components strictly above $0$, and the left-meet join identity for residuation.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `TNorm.IsComponentIso`: $S$-isomorphic component of a triangular norm $T$ on an idempotent
  subinterval $[a^-, a^+]$.
* `TNorm.affineIccOrderIso`: canonical affine order-isomorphism $[0, 1] \simeq_o [a^-, a^+]$ for
  $a^- < a^+$.
* `Order.ContinuousTNorm.subintervalTNorm`: rescaled continuous triangular norm on $[0, 1]$
  obtained by conjugating $T|_{[a^-, a^+]}$ along `TNorm.affineIccOrderIso`.
* `TNorm.lowerIdempotent`, `TNorm.upperIdempotent`: greatest idempotent $a^- \le a$ and least
  idempotent $a^+ \ge a$ bounding $a \in [0, 1]$.
* `TNorm.HasOffDiagContinuousResid`, `Order.ContinuousTNorm.HasOffDiagContinuousResid`:
  off-diagonal continuity of the residuum $(x, y) \mapsto R_T(x, y)$ at all pairs $x \ne y$
  (Condition $(\mathrm{S})$).

## Main results

* `TNorm.componentOrderIso_zero`, `TNorm.componentOrderIso_one`,
  `Order.ContinuousTNorm.resid_componentOrderIso_of_lt`: endpoint preservation and internal
  residuation transport under component order-isomorphisms.
* `TNorm.isComponentIso_zero_one_iff_isIso`, `TNorm.isComponentIso_ordinalGlue_left`,
  `TNorm.isComponentIso_ordinalGlue_right`,
  `Order.ContinuousTNorm.isComponentIso_iff_isIso_subintervalTNorm`,
  `Order.ContinuousTNorm.isArchimedean_subintervalTNorm`: full-interval, binary ordinal-gluing, and
  affine-rescaling characterizations of components, and Archimedeanity on idempotent-free intervals.
* `Order.ContinuousTNorm.mostert_shields`: Mostert–Shields ordinal sum component theorem — for every
  continuous triangular norm $T$ and every non-idempotent $a$, the bounding interval $[a^-, a^+]$ is
  component-isomorphic either to the Łukasiewicz or to the product triangular norm.
* `Order.ContinuousTNorm.hasOffDiagContinuousResid_iff_isComponentIso_product`: characterization of
  off-diagonal continuity of residuation by every irreducible component strictly above $0$ being
  product-isomorphic.
* `TNorm.hasOffDiagContinuousResid_godel`, `TNorm.hasOffDiagContinuousResid_product`,
  `TNorm.hasOffDiagContinuousResid_lukasiewicz`,
  `TNorm.hasOffDiagContinuousResid_ordinalGlue_product_product`,
  `TNorm.not_hasOffDiagContinuousResid_ordinalGlue_lukasiewicz_right`: canonical examples and
  counterexample for off-diagonal continuity.
* `Order.ContinuousTNorm.resid_sSup_eq_biInf_biSup`: left-meet join identity
  $R_T(p, \sup A) = \inf_{q < p} \sup_{a \in A} R_T(q, a)$ under off-diagonal continuity.

## References

* P. S. Mostert and A. L. Shields, *On the structure of semigroups on a compact manifold with
  boundary*, Annals of Mathematics **65** (1957), 117–143, doi:10.2307/1969668.
* C.-H. Ling, *Representation of associative functions*, Publ. Math. Debrecen **12** (1965),
  189–212.
* P. Hájek, *Metamathematics of Fuzzy Logic*, Kluwer Academic Publishers (1998),
  doi:10.1007/978-94-011-5300-3.
* E. P. Klement, R. Mesiar, and E. Pap, *Triangular Norms*, Trends in Logic, Kluwer Academic
  Publishers (2000), doi:10.1007/978-94-015-9540-7.
* H. Lai and D. Zhang, *Completely distributive enriched categories are not always continuous*,
  Theory and Applications of Categories **35** (2020), 64–88, doi:10.70930/tac/bp2ff6uy.
* Junche Yu, Dexue Zhang, *Continuous [0,1]-lattices and injective [0,1]-approach spaces*,
  arXiv:2102.02939 (2021) (source licensed under CC BY 4.0).

## Tags

triangular norm, t-norm, Mostert–Shields theorem, ordinal sum, residuation, off-diagonal continuity
-/

public section

open unitInterval Set.Icc

namespace TNorm

/-! ### Subinterval component order-isomorphisms and affine rescaling -/

/-- A triangular norm $T$ has an $S$-isomorphic component on $[a^-, a^+]$ if $a^- < a^+$, both
$a^-$ and $a^+$ are idempotents of $T$, and there exists an order isomorphism
$\varphi : [0, 1] \simeq_o [a^-, a^+]$ intertwining $S$ with the restriction of $T$. -/
def IsComponentIso (T : TNorm) (aMinus aPlus : unitInterval) (S : TNorm) : Prop :=
  aMinus < aPlus ∧ T aMinus aMinus = aMinus ∧ T aPlus aPlus = aPlus ∧
    ∃ φ : unitInterval ≃o Set.Icc aMinus aPlus,
      ∀ x y : unitInterval, (φ (S x y)).val = T (φ x).val (φ y).val

/-- Definitional unfolding of `TNorm.IsComponentIso`. -/
theorem isComponentIso_def (T : TNorm) (aMinus aPlus : unitInterval) (S : TNorm) :
    T.IsComponentIso aMinus aPlus S =
      (aMinus < aPlus ∧ T aMinus aMinus = aMinus ∧ T aPlus aPlus = aPlus ∧
        ∃ φ : unitInterval ≃o Set.Icc aMinus aPlus,
          ∀ x y : unitInterval, (φ (S x y)).val = T (φ x).val (φ y).val) := by
  rfl

/-- Equivalence characterization of `TNorm.IsComponentIso`. -/
theorem isComponentIso_iff {T : TNorm} {aMinus aPlus : unitInterval} {S : TNorm} :
    T.IsComponentIso aMinus aPlus S ↔
      aMinus < aPlus ∧ T aMinus aMinus = aMinus ∧ T aPlus aPlus = aPlus ∧
        ∃ φ : unitInterval ≃o Set.Icc aMinus aPlus,
          ∀ x y : unitInterval, (φ (S x y)).val = T (φ x).val (φ y).val := by
  rfl

/-- Every order isomorphism $\varphi : [0, 1] \simeq_o [a^-, a^+]$ maps $0$ to $a^-$. -/
theorem componentOrderIso_zero {aMinus aPlus : unitInterval} (hab : aMinus ≤ aPlus)
    (φ : unitInterval ≃o Set.Icc aMinus aPlus) :
    φ 0 = ⟨aMinus, Set.left_mem_Icc.mpr hab⟩ := by
  apply le_antisymm
  · rw [← φ.le_symm_apply]
    exact nonneg'
  · exact Subtype.coe_le_coe.mp (φ 0).property.1

/-- Every order isomorphism $\varphi : [0, 1] \simeq_o [a^-, a^+]$ maps $1$ to $a^+$. -/
theorem componentOrderIso_one {aMinus aPlus : unitInterval} (hab : aMinus ≤ aPlus)
    (φ : unitInterval ≃o Set.Icc aMinus aPlus) :
    φ 1 = ⟨aPlus, Set.right_mem_Icc.mpr hab⟩ := by
  apply le_antisymm
  · exact Subtype.coe_le_coe.mp (φ 1).property.2
  · rw [← φ.symm_apply_le]
    exact le_one'

/-- Component isomorphism on the full unit interval $[0, 1]$ coincides with `TNorm.IsIso`. -/
theorem isComponentIso_zero_one_iff_isIso {T S : TNorm} :
    T.IsComponentIso 0 1 S ↔ S.IsIso T := by
  let e : unitInterval ≃o Set.Icc (0 : unitInterval) 1 :=
    { toFun := fun x ↦ ⟨x, nonneg', le_one'⟩
      invFun := fun y ↦ y.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  rw [isComponentIso_iff, isIso_iff]
  refine ⟨fun ⟨_, _, _, φ, hφ⟩ ↦ ⟨φ.trans e.symm, fun x y ↦ hφ x y⟩,
    fun ⟨ψ, hψ⟩ ↦ ⟨zero_lt_one, T.zero_left 0, T.one_left 1, ψ.trans e, hψ⟩⟩

private lemma affineIcc_val_mem_Icc_real {aMinus aPlus : unitInterval}
    (hab : aMinus ≤ aPlus) (x : unitInterval) :
    (aMinus : ℝ) + ((aPlus : ℝ) - (aMinus : ℝ)) * (x : ℝ) ∈ Set.Icc (aMinus : ℝ) (aPlus : ℝ) := by
  have hd : 0 ≤ (aPlus : ℝ) - (aMinus : ℝ) := sub_nonneg.mpr (Subtype.coe_le_coe.mpr hab)
  refine ⟨le_add_of_nonneg_right (mul_nonneg hd x.property.1), ?_⟩
  have hle : (aMinus : ℝ) + ((aPlus : ℝ) - (aMinus : ℝ)) * (x : ℝ) ≤
      (aMinus : ℝ) + ((aPlus : ℝ) - (aMinus : ℝ)) * 1 :=
    add_le_add_right (mul_le_mul_of_nonneg_left x.property.2 hd) _
  linarith

private lemma affineIcc_val_mem_unitInterval {aMinus aPlus : unitInterval}
    (hab : aMinus ≤ aPlus) (x : unitInterval) :
    (aMinus : ℝ) + ((aPlus : ℝ) - (aMinus : ℝ)) * (x : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
  let ⟨hlo, hhi⟩ := affineIcc_val_mem_Icc_real hab x
  ⟨aMinus.property.1.trans hlo, hhi.trans aPlus.property.2⟩

private lemma affineIcc_mem_Icc {aMinus aPlus : unitInterval} (hab : aMinus ≤ aPlus)
    (x : unitInterval) :
    (⟨(aMinus : ℝ) + ((aPlus : ℝ) - (aMinus : ℝ)) * (x : ℝ),
      affineIcc_val_mem_unitInterval hab x⟩ : unitInterval) ∈ Set.Icc aMinus aPlus :=
  let ⟨hlo, hhi⟩ := affineIcc_val_mem_Icc_real hab x
  ⟨Subtype.coe_le_coe.mp hlo, Subtype.coe_le_coe.mp hhi⟩

private lemma affineIcc_inv_mem_unitInterval {aMinus aPlus : unitInterval}
    (y : Set.Icc aMinus aPlus) :
    ((y.val : ℝ) - (aMinus : ℝ)) / ((aPlus : ℝ) - (aMinus : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
  unitInterval.div_mem (sub_nonneg.mpr (Subtype.coe_le_coe.mpr y.property.1))
    (sub_nonneg.mpr (Subtype.coe_le_coe.mpr (y.property.1.trans y.property.2)))
    (sub_le_sub_right (Subtype.coe_le_coe.mpr y.property.2) _)

/-- The canonical affine order isomorphism $\alpha : [0, 1] \simeq_o [a^-, a^+]$ given by
$\alpha(x) = a^- + (a^+ - a^-) x$ for $a^- < a^+$. -/
noncomputable def affineIccOrderIso {aMinus aPlus : unitInterval} (hab : aMinus < aPlus) :
    unitInterval ≃o Set.Icc aMinus aPlus where
  toFun x :=
    ⟨⟨(aMinus : ℝ) + ((aPlus : ℝ) - (aMinus : ℝ)) * (x : ℝ),
      affineIcc_val_mem_unitInterval hab.le x⟩,
      affineIcc_mem_Icc hab.le x⟩
  invFun y :=
    ⟨((y.val : ℝ) - (aMinus : ℝ)) / ((aPlus : ℝ) - (aMinus : ℝ)),
      affineIcc_inv_mem_unitInterval y⟩
  left_inv x := by
    have hd : (aPlus : ℝ) - (aMinus : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (Subtype.coe_lt_coe.mpr hab).ne'
    apply Subtype.ext
    dsimp only
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hd]
  right_inv y := by
    have hd : (aPlus : ℝ) - (aMinus : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (Subtype.coe_lt_coe.mpr hab).ne'
    apply Subtype.ext
    apply Subtype.ext
    dsimp only
    rw [mul_div_cancel₀ _ hd, add_sub_cancel]
  map_rel_iff' {x₁ x₂} := by
    have hd : 0 < (aPlus : ℝ) - (aMinus : ℝ) :=
      sub_pos.mpr (Subtype.coe_lt_coe.mpr hab)
    change (aMinus : ℝ) + ((aPlus : ℝ) - (aMinus : ℝ)) * (x₁ : ℝ) ≤
        (aMinus : ℝ) + ((aPlus : ℝ) - (aMinus : ℝ)) * (x₂ : ℝ) ↔ x₁ ≤ x₂
    rw [add_le_add_iff_left, mul_le_mul_iff_right₀ hd, Subtype.coe_le_coe]

/-- Real value of `TNorm.affineIccOrderIso`. -/
@[simp, grind =]
theorem coe_affineIccOrderIso {aMinus aPlus : unitInterval} (hab : aMinus < aPlus)
    (x : unitInterval) :
    (((affineIccOrderIso hab x).val : unitInterval) : ℝ) =
      (aMinus : ℝ) + ((aPlus : ℝ) - (aMinus : ℝ)) * (x : ℝ) := by
  rfl

/-- Real value of the inverse of `TNorm.affineIccOrderIso`. -/
@[simp, grind =]
theorem coe_affineIccOrderIso_symm {aMinus aPlus : unitInterval} (hab : aMinus < aPlus)
    (y : Set.Icc aMinus aPlus) :
    ((affineIccOrderIso hab).symm y : ℝ) =
      ((y.val : ℝ) - (aMinus : ℝ)) / ((aPlus : ℝ) - (aMinus : ℝ)) := by
  rfl

/-- `TNorm.affineIccOrderIso` maps $0$ to $a^-$. -/
@[simp, grind =]
theorem affineIccOrderIso_zero {aMinus aPlus : unitInterval} (hab : aMinus < aPlus) :
    affineIccOrderIso hab 0 = ⟨aMinus, Set.left_mem_Icc.mpr hab.le⟩ :=
  componentOrderIso_zero hab.le (affineIccOrderIso hab)

/-- `TNorm.affineIccOrderIso` maps $1$ to $a^+$. -/
@[simp, grind =]
theorem affineIccOrderIso_one {aMinus aPlus : unitInterval} (hab : aMinus < aPlus) :
    affineIccOrderIso hab 1 = ⟨aPlus, Set.right_mem_Icc.mpr hab.le⟩ :=
  componentOrderIso_one hab.le (affineIccOrderIso hab)

/-- Left component isomorphism of a binary ordinal gluing `TNorm.ordinalGlue T₁ T₂ p hp0 hp1`
on $[0, p]$ with $T_1$. -/
theorem isComponentIso_ordinalGlue_left (T₁ T₂ : TNorm) (p : unitInterval) (hp0 : 0 < p)
    (hp1 : p < 1) :
    (ordinalGlue T₁ T₂ p hp0 hp1).IsComponentIso 0 p T₁ := by
  refine ⟨hp0, (ordinalGlue T₁ T₂ p hp0 hp1).zero_left 0,
    ordinalGlue_apply_pivot T₁ T₂ p hp0 hp1, affineIccOrderIso hp0, fun x y ↦ ?_⟩
  set α := affineIccOrderIso hp0
  have hp_ne : (p : ℝ) ≠ 0 := (coe_pos.mpr hp0).ne'
  have hcoord : ∀ u : unitInterval,
      (⟨((α u).val : ℝ) / (p : ℝ),
        unitInterval.div_mem (α u).val.property.1 p.property.1
            (α u).property.2⟩ : unitInterval) = u := fun u ↦ by
    apply Subtype.ext
    dsimp only
    rw [coe_affineIccOrderIso, coe_zero, zero_add, sub_zero, mul_div_cancel_left₀ _ hp_ne]
  apply Subtype.ext
  rw [coe_ordinalGlue_le T₁ T₂ p hp0 hp1 (α x).property.2 (α y).property.2, coe_affineIccOrderIso,
    hcoord x, hcoord y, coe_zero, zero_add, sub_zero]

/-- Right component isomorphism of a binary ordinal gluing `TNorm.ordinalGlue T₁ T₂ p hp0 hp1`
on $[p, 1]$ with $T_2$. -/
theorem isComponentIso_ordinalGlue_right (T₁ T₂ : TNorm) (p : unitInterval) (hp0 : 0 < p)
    (hp1 : p < 1) :
    (ordinalGlue T₁ T₂ p hp0 hp1).IsComponentIso p 1 T₂ := by
  refine ⟨hp1, ordinalGlue_apply_pivot T₁ T₂ p hp0 hp1,
    (ordinalGlue T₁ T₂ p hp0 hp1).one_left 1, affineIccOrderIso hp1, fun x y ↦ ?_⟩
  set α := affineIccOrderIso hp1
  have hp_ne : 1 - (p : ℝ) ≠ 0 := sub_ne_zero.mpr (coe_lt_one.mpr hp1).ne'
  have hcoord : ∀ u : unitInterval,
      (⟨(((α u).val : ℝ) - (p : ℝ)) / (1 - (p : ℝ)),
        unitInterval.div_mem (sub_nonneg.mpr (α u).property.1) (unitInterval.one_sub_nonneg p)
          (sub_le_sub_right (α u).val.property.2 (p : ℝ))⟩ : unitInterval) = u := fun u ↦ by
    apply Subtype.ext
    dsimp only
    rw [coe_affineIccOrderIso, coe_one, add_sub_cancel_left, mul_div_cancel_left₀ _ hp_ne]
  apply Subtype.ext
  rw [coe_ordinalGlue_ge T₁ T₂ p hp0 hp1 (α x).property.1 (α y).property.1, coe_affineIccOrderIso,
    hcoord x, hcoord y, coe_one]

/-! ### Bounding idempotents and off-diagonal continuity predicate -/

/-- Greatest idempotent of $T$ less than or equal to $a$:
$a^- := \sup (\{p \mid T(p, p) = p\} \cap [0, a])$. -/
noncomputable def lowerIdempotent (T : TNorm) (a : unitInterval) : unitInterval :=
  sSup ({p : unitInterval | T p p = p} ∩ Set.Iic a)

/-- Definitional unfolding of `TNorm.lowerIdempotent`. -/
theorem lowerIdempotent_def (T : TNorm) (a : unitInterval) :
    T.lowerIdempotent a = sSup ({p : unitInterval | T p p = p} ∩ Set.Iic a) := by
  rfl

/-- Least idempotent of $T$ greater than or equal to $a$:
$a^+ := \inf (\{p \mid T(p, p) = p\} \cap [a, 1])$. -/
noncomputable def upperIdempotent (T : TNorm) (a : unitInterval) : unitInterval :=
  sInf ({p : unitInterval | T p p = p} ∩ Set.Ici a)

/-- Definitional unfolding of `TNorm.upperIdempotent`. -/
theorem upperIdempotent_def (T : TNorm) (a : unitInterval) :
    T.upperIdempotent a = sInf ({p : unitInterval | T p p = p} ∩ Set.Ici a) := by
  rfl

/-- `T.lowerIdempotent a` never exceeds $a$. -/
theorem lowerIdempotent_le_self (T : TNorm) (a : unitInterval) : T.lowerIdempotent a ≤ a :=
  sSup_le fun _ hx ↦ hx.2

/-- `T.upperIdempotent a` is always at least $a$. -/
theorem self_le_upperIdempotent (T : TNorm) (a : unitInterval) : a ≤ T.upperIdempotent a :=
  le_sInf fun _ hx ↦ hx.2

/-- Every idempotent $p \le a$ satisfies $p \le T.\mathrm{lowerIdempotent}(a)$. -/
theorem le_lowerIdempotent_of_idempotent {T : TNorm} {p a : unitInterval} (hp : T p p = p)
    (hpa : p ≤ a) :
    p ≤ T.lowerIdempotent a :=
  le_sSup ⟨hp, hpa⟩

/-- Every idempotent $p \ge a$ satisfies $T.\mathrm{upperIdempotent}(a) \le p$. -/
theorem upperIdempotent_le_of_idempotent {T : TNorm} {p a : unitInterval} (hp : T p p = p)
    (hap : a ≤ p) :
    T.upperIdempotent a ≤ p :=
  sInf_le ⟨hp, hap⟩

/-- For any triangular norm $T$ and any $a$, the open interval
$(T.\mathrm{lowerIdempotent}(a), T.\mathrm{upperIdempotent}(a))$ contains no idempotent of $T$. -/
theorem not_idempotent_of_mem_Ioo_idempotents (T : TNorm) (a : unitInterval) :
    ∀ x ∈ Set.Ioo (T.lowerIdempotent a) (T.upperIdempotent a), T x x ≠ x := by
  intro x hx hid
  rcases le_total x a with hxa | hax
  · exact hx.1.not_ge (le_lowerIdempotent_of_idempotent hid hxa)
  · exact hx.2.not_ge (upperIdempotent_le_of_idempotent hid hax)

/-- A triangular norm $T$ satisfies off-diagonal continuity of residuation (Condition $(\mathrm{S})$
of Lai and Zhang) if $(x, y) \mapsto R_T(x, y)$ is continuous at every off-diagonal pair
$(x, y) \in [0, 1]^2$ with $x \ne y$. -/
def HasOffDiagContinuousResid (T : TNorm) : Prop :=
  ∀ x y : unitInterval, x ≠ y →
    ContinuousAt (fun q : unitInterval × unitInterval ↦ T.resid q.1 q.2) (x, y)

/-- Definitional unfolding of `TNorm.HasOffDiagContinuousResid`. -/
theorem hasOffDiagContinuousResid_def (T : TNorm) :
    T.HasOffDiagContinuousResid =
      ∀ x y : unitInterval, x ≠ y →
        ContinuousAt (fun q : unitInterval × unitInterval ↦ T.resid q.1 q.2) (x, y) := by
  rfl

/-- Equivalence characterization of `TNorm.HasOffDiagContinuousResid`. -/
theorem hasOffDiagContinuousResid_iff {T : TNorm} :
    T.HasOffDiagContinuousResid ↔
      ∀ x y : unitInterval, x ≠ y →
        ContinuousAt (fun q : unitInterval × unitInterval ↦ T.resid q.1 q.2) (x, y) := by
  rfl

end TNorm

namespace Order

namespace ContinuousTNorm

/-! ### Continuous subinterval rescaling and internal residuation transport -/

private lemma continuous_affineIccOrderIso {aMinus aPlus : unitInterval} (hab : aMinus < aPlus) :
    Continuous (TNorm.affineIccOrderIso hab) := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  exact continuous_const.add (continuous_const.mul continuous_subtypeVal)

private lemma continuous_affineIccOrderIso_symm {aMinus aPlus : unitInterval}
    (hab : aMinus < aPlus) :
    Continuous (TNorm.affineIccOrderIso hab).symm := by
  refine Continuous.subtype_mk ?_ _
  exact ((continuous_subtypeVal.comp continuous_subtypeVal).sub continuous_const).div_const _

private lemma continuous_componentOrderIso_val {aMinus aPlus : unitInterval}
    (hab : aMinus < aPlus) (φ : unitInterval ≃o Set.Icc aMinus aPlus) :
    Continuous (fun x : unitInterval ↦ (φ x).val) := by
  let ψ : unitInterval ≃o unitInterval := φ.trans (TNorm.affineIccOrderIso hab).symm
  refine (continuous_subtypeVal.comp
    ((continuous_affineIccOrderIso hab).comp ψ.toHomeomorph.continuous)).congr fun x ↦ ?_
  exact congrArg Subtype.val ((TNorm.affineIccOrderIso hab).apply_symm_apply (φ x))

private lemma continuous_componentOrderIso_symm {aMinus aPlus : unitInterval}
    (hab : aMinus < aPlus) (φ : unitInterval ≃o Set.Icc aMinus aPlus) :
    Continuous φ.symm := by
  let ψ : unitInterval ≃o unitInterval := φ.trans (TNorm.affineIccOrderIso hab).symm
  refine (ψ.symm.toHomeomorph.continuous.comp (continuous_affineIccOrderIso_symm hab)).congr
    fun y ↦ ?_
  change φ.symm (TNorm.affineIccOrderIso hab ((TNorm.affineIccOrderIso hab).symm y)) = φ.symm y
  rw [OrderIso.apply_symm_apply]

private lemma mul_mem_Icc_of_idempotent {T : TNorm} {p q x y : unitInterval}
    (hp : T p p = p) (hq : T q q = q) (hx : x ∈ Set.Icc p q) (hy : y ∈ Set.Icc p q) :
    T x y ∈ Set.Icc p q :=
  ⟨hp ▸ T.mono hx.1 hy.1, hq ▸ T.mono hx.2 hy.2⟩

/-- Internal residuation transport on a component $[a^-, a^+]$: if $T$ is a continuous triangular
norm, $a^+$ is an idempotent of $T$, $S$ is residuated, and $\varphi : [0, 1] \simeq_o [a^-, a^+]$
intertwines $S$ and $T$, then $R_T(\varphi(x), \varphi(y)) = \varphi(R_S(x, y))$ whenever
$y < x$. -/
theorem resid_componentOrderIso_of_lt (T : ContinuousTNorm) {S : TNorm} (hS : S.IsResiduated)
    {aMinus aPlus : unitInterval} (haP : T aPlus aPlus = aPlus)
    (φ : unitInterval ≃o Set.Icc aMinus aPlus)
    (hφ : ∀ u v : unitInterval, (φ (S u v)).val = T (φ u).val (φ v).val)
    {x y : unitInterval} (hyx : y < x) :
    T.resid (φ x).val (φ y).val = (φ (S.resid x y)).val := by
  have hlt_φ : (φ y).val < (φ x).val := Subtype.coe_lt_coe.mpr (φ.lt_iff_lt.mpr hyx)
  have hle_low : (φ (S.resid x y)).val ≤ T.resid (φ x).val (φ y).val := by
    rw [T.resid_apply]
    apply T.toTNorm.le_resid_of_mul_le
    rw [← T.coe_toTNorm] at hφ
    rw [← hφ]
    exact Subtype.coe_le_coe.mpr (φ.monotone (hS.resid_mul_le x y))
  apply le_antisymm _ hle_low
  set z := T.resid (φ x).val (φ y).val
  have hz_mul : T z (φ x).val ≤ (φ y).val := T.isResiduated.resid_mul_le (φ x).val (φ y).val
  have hz_lt_aP : z < aPlus := by
    by_contra hge
    have haP_le_z : aPlus ≤ z := le_of_not_gt hge
    have hfx : T aPlus (φ x).val = (φ x).val :=
      T.mul_eq_right_of_le_idempotent haP (φ x).property.2
    have hcontra : (φ x).val ≤ (φ y).val :=
      (hfx.symm.trans_le (T.toTNorm.mono haP_le_z le_rfl)).trans hz_mul
    exact hlt_φ.not_ge hcontra
  have hz_mem : z ∈ Set.Icc aMinus aPlus :=
    ⟨(φ (S.resid x y)).property.1.trans hle_low, hz_lt_aP.le⟩
  set w := φ.symm ⟨z, hz_mem⟩
  have hfw : φ w = ⟨z, hz_mem⟩ := φ.apply_symm_apply ⟨z, hz_mem⟩
  have hSw : S w x ≤ y := by
    rw [← φ.le_iff_le, ← Subtype.coe_le_coe, hφ, hfw]
    exact hz_mul
  have hzw : z = (φ w).val := congrArg Subtype.val hfw.symm
  rw [hzw]
  exact Subtype.coe_le_coe.mpr (φ.monotone (S.le_resid_of_mul_le hSw))

/-- Rescaling a continuous triangular norm $T$ from a closed subinterval $[a^-, a^+]$ bounded by
idempotents $a^- < a^+$ along `TNorm.affineIccOrderIso` produces a bundled continuous triangular
norm on $[0, 1]$. -/
noncomputable def subintervalTNorm (T : ContinuousTNorm) {aMinus aPlus : unitInterval}
    (haM : T aMinus aMinus = aMinus) (haP : T aPlus aPlus = aPlus)
    (hab : aMinus < aPlus) : ContinuousTNorm :=
  let toTN : TNorm :=
    { toFun := fun x y ↦
        (TNorm.affineIccOrderIso hab).symm
          ⟨T (TNorm.affineIccOrderIso hab x).val (TNorm.affineIccOrderIso hab y).val,
            mul_mem_Icc_of_idempotent haM haP (TNorm.affineIccOrderIso hab x).property
              (TNorm.affineIccOrderIso hab y).property⟩
      assoc' := fun x y z ↦ by
        apply (TNorm.affineIccOrderIso hab).injective
        apply Subtype.ext
        simp only [OrderIso.apply_symm_apply]
        exact T.toTNorm.assoc _ _ _
      comm' := fun x y ↦ by
        apply (TNorm.affineIccOrderIso hab).injective
        apply Subtype.ext
        simp only [OrderIso.apply_symm_apply]
        exact T.toTNorm.comm _ _
      mono' := fun _ _ _ _ h₁ h₂ ↦ by
        rw [← (TNorm.affineIccOrderIso hab).le_iff_le, OrderIso.apply_symm_apply,
          OrderIso.apply_symm_apply]
        exact Subtype.coe_le_coe.mp
          (T.toTNorm.mono (Subtype.coe_le_coe.mpr ((TNorm.affineIccOrderIso hab).monotone h₁))
            (Subtype.coe_le_coe.mpr ((TNorm.affineIccOrderIso hab).monotone h₂)))
      one_left' := fun x ↦ by
        apply (TNorm.affineIccOrderIso hab).injective
        apply Subtype.ext
        simp only [OrderIso.apply_symm_apply, TNorm.affineIccOrderIso_one]
        exact T.mul_eq_right_of_le_idempotent haP (TNorm.affineIccOrderIso hab x).property.2 }
  have hcont : Continuous fun p : unitInterval × unitInterval ↦ toTN p.1 p.2 := by
    have hα : Continuous fun x : unitInterval ↦ (TNorm.affineIccOrderIso hab x).val :=
      continuous_subtypeVal.comp (continuous_affineIccOrderIso hab)
    have hinner : Continuous fun p : unitInterval × unitInterval ↦
        (⟨T (TNorm.affineIccOrderIso hab p.1).val (TNorm.affineIccOrderIso hab p.2).val,
          mul_mem_Icc_of_idempotent haM haP (TNorm.affineIccOrderIso hab p.1).property
            (TNorm.affineIccOrderIso hab p.2).property⟩ : Set.Icc aMinus aPlus) :=
      Continuous.subtype_mk
        (T.continuous.comp ((hα.comp continuous_fst).prodMk (hα.comp continuous_snd))) _
    exact (continuous_affineIccOrderIso_symm hab).comp hinner
  ofContinuous toTN hcont

/-- Intertwining identity for `Order.ContinuousTNorm.subintervalTNorm`. -/
theorem affineIccOrderIso_subintervalTNorm (T : ContinuousTNorm) {aMinus aPlus : unitInterval}
    (haM : T aMinus aMinus = aMinus) (haP : T aPlus aPlus = aPlus)
    (hab : aMinus < aPlus) (x y : unitInterval) :
    (TNorm.affineIccOrderIso hab (T.subintervalTNorm haM haP hab x y)).val =
      T (TNorm.affineIccOrderIso hab x).val (TNorm.affineIccOrderIso hab y).val := by
  change (TNorm.affineIccOrderIso hab ((TNorm.affineIccOrderIso hab).symm _)).val = _
  rw [OrderIso.apply_symm_apply]

/-- Component isomorphism on $[a^-, a^+]$ is equivalent to order-isomorphism with the rescaled
subinterval triangular norm. -/
theorem isComponentIso_iff_isIso_subintervalTNorm (T : ContinuousTNorm) {S : TNorm}
    {aMinus aPlus : unitInterval} (haM : T aMinus aMinus = aMinus) (haP : T aPlus aPlus = aPlus)
    (hab : aMinus < aPlus) :
    T.toTNorm.IsComponentIso aMinus aPlus S ↔
      S.IsIso (T.subintervalTNorm haM haP hab).toTNorm := by
  set α := TNorm.affineIccOrderIso hab
  set S₀ := T.subintervalTNorm haM haP hab
  rw [TNorm.isComponentIso_iff, TNorm.isIso_iff]
  refine ⟨fun ⟨_, _, _, φ, hφ⟩ ↦ ⟨φ.trans α.symm, fun x y ↦ ?_⟩,
    fun ⟨ψ, hψ⟩ ↦ ⟨hab, haM, haP, ψ.trans α, fun x y ↦ ?_⟩⟩
  · apply α.injective
    apply Subtype.ext
    change (α (α.symm (φ (S x y)))).val = (α (S₀ (α.symm (φ x)) (α.symm (φ y)))).val
    rw [α.apply_symm_apply, T.affineIccOrderIso_subintervalTNorm, α.apply_symm_apply,
      α.apply_symm_apply, hφ]
    rfl
  · change (α (ψ (S x y))).val = T (α (ψ x)).val (α (ψ y)).val
    rw [hψ, S₀.coe_toTNorm, T.affineIccOrderIso_subintervalTNorm]

/-- If $(a^-, a^+)$ contains no idempotent elements of a continuous triangular norm $T$, then the
rescaled subinterval triangular norm on $[0, 1]$ is Archimedean. -/
theorem isArchimedean_subintervalTNorm (T : ContinuousTNorm) {aMinus aPlus : unitInterval}
    (haM : T aMinus aMinus = aMinus) (haP : T aPlus aPlus = aPlus)
    (hab : aMinus < aPlus) (hno : ∀ u ∈ Set.Ioo aMinus aPlus, T u u ≠ u) :
    (T.subintervalTNorm haM haP hab).toTNorm.IsArchimedean := by
  set α := TNorm.affineIccOrderIso hab
  set S₀ := T.subintervalTNorm haM haP hab
  rw [TNorm.isArchimedean_iff]
  intro x
  refine ⟨fun hx ↦ ?_, ?_⟩
  · by_contra hne
    push Not at hne
    have hx0 : 0 < x := lt_of_le_of_ne nonneg' hne.1.symm
    have hx1 : x < 1 := lt_of_le_of_ne le_one' hne.2
    have hmem : (α x).val ∈ Set.Ioo aMinus aPlus := by
      refine ⟨?_, ?_⟩
      · have h0 := α.lt_iff_lt.mpr hx0
        rwa [TNorm.affineIccOrderIso_zero, ← Subtype.coe_lt_coe] at h0
      · have h1 := α.lt_iff_lt.mpr hx1
        rwa [TNorm.affineIccOrderIso_one, ← Subtype.coe_lt_coe] at h1
    have hid : T (α x).val (α x).val = (α x).val := by
      have hsq : S₀ x x = x := hx
      rw [← T.affineIccOrderIso_subintervalTNorm haM haP hab x x, hsq]
    exact hno (α x).val hmem hid
  · rintro (rfl | rfl)
    · exact S₀.toTNorm.zero_left 0
    · exact S₀.toTNorm.one_left 1

/-! ### Bounding idempotents and the Mostert–Shields decomposition theorem -/

/-- For a continuous triangular norm $T$, `T.toTNorm.lowerIdempotent a` is always idempotent. -/
theorem idempotent_lowerIdempotent (T : ContinuousTNorm) (a : unitInterval) :
    T (T.toTNorm.lowerIdempotent a) (T.toTNorm.lowerIdempotent a) =
      T.toTNorm.lowerIdempotent a := by
  have hclosed : IsClosed ({p : unitInterval | T p p = p} ∩ Set.Iic a) :=
    T.isClosed_idempotent_set.inter isClosed_Iic
  have hne : ({p : unitInterval | T p p = p} ∩ Set.Iic a).Nonempty :=
    ⟨0, T.toTNorm.zero_left 0, nonneg'⟩
  have hmem : T.toTNorm.lowerIdempotent a ∈
      closure ({p : unitInterval | T p p = p} ∩ Set.Iic a) :=
    (isLUB_sSup ({p : unitInterval | T p p = p} ∩ Set.Iic a)).mem_closure hne
  rw [hclosed.closure_eq] at hmem
  exact hmem.1

/-- For a continuous triangular norm $T$, `T.toTNorm.upperIdempotent a` is always idempotent. -/
theorem idempotent_upperIdempotent (T : ContinuousTNorm) (a : unitInterval) :
    T (T.toTNorm.upperIdempotent a) (T.toTNorm.upperIdempotent a) =
      T.toTNorm.upperIdempotent a := by
  have hclosed : IsClosed ({p : unitInterval | T p p = p} ∩ Set.Ici a) :=
    T.isClosed_idempotent_set.inter isClosed_Ici
  have hne : ({p : unitInterval | T p p = p} ∩ Set.Ici a).Nonempty :=
    ⟨1, T.toTNorm.one_left 1, le_one'⟩
  have hmem : T.toTNorm.upperIdempotent a ∈
      closure ({p : unitInterval | T p p = p} ∩ Set.Ici a) :=
    (isGLB_sInf ({p : unitInterval | T p p = p} ∩ Set.Ici a)).mem_closure hne
  rw [hclosed.closure_eq] at hmem
  exact hmem.1

/-- For a continuous triangular norm $T$ and a non-idempotent $a$,
`T.toTNorm.lowerIdempotent a < a`. -/
theorem lowerIdempotent_lt_self (T : ContinuousTNorm) {a : unitInterval} (ha : T a a ≠ a) :
    T.toTNorm.lowerIdempotent a < a :=
  lt_of_le_of_ne (T.toTNorm.lowerIdempotent_le_self a) fun heq ↦
    ha (heq ▸ T.idempotent_lowerIdempotent a)

/-- For a continuous triangular norm $T$ and a non-idempotent $a$,
`a < T.toTNorm.upperIdempotent a`. -/
theorem self_lt_upperIdempotent (T : ContinuousTNorm) {a : unitInterval} (ha : T a a ≠ a) :
    a < T.toTNorm.upperIdempotent a :=
  lt_of_le_of_ne (T.toTNorm.self_le_upperIdempotent a) fun heq ↦
    ha (heq.symm ▸ T.idempotent_upperIdempotent a)

/-- Mostert–Shields ordinal sum component theorem: for any continuous triangular norm $T$ on
$[0, 1]$ and any non-idempotent element $a \in [0, 1]$, the restriction of $T$ to the bounding
idempotent interval $[a^-, a^+]$ is component-isomorphic either to the Łukasiewicz triangular norm
or to the product triangular norm. -/
theorem mostert_shields (T : ContinuousTNorm) {a : unitInterval} (ha : T a a ≠ a) :
    T.toTNorm.IsComponentIso (T.toTNorm.lowerIdempotent a) (T.toTNorm.upperIdempotent a)
        TNorm.lukasiewicz ∨
      T.toTNorm.IsComponentIso (T.toTNorm.lowerIdempotent a) (T.toTNorm.upperIdempotent a)
        TNorm.product := by
  have haM := T.idempotent_lowerIdempotent a
  have haP := T.idempotent_upperIdempotent a
  have hab := (T.lowerIdempotent_lt_self ha).trans (T.self_lt_upperIdempotent ha)
  have hS_arch := T.isArchimedean_subintervalTNorm haM haP hab
    (T.toTNorm.not_idempotent_of_mem_Ioo_idempotents a)
  rcases (T.subintervalTNorm haM haP hab).isIso_product_or_lukasiewicz_of_isArchimedean hS_arch with
      hprod | hluk
  · exact Or.inr ((T.isComponentIso_iff_isIso_subintervalTNorm haM haP hab).mpr hprod)
  · exact Or.inl ((T.isComponentIso_iff_isIso_subintervalTNorm haM haP hab).mpr hluk)

/-! ### Off-diagonal continuity of residuation (Condition (S)) and join preservation -/

/-- Off-diagonal continuity of residuation for a bundled `Order.ContinuousTNorm`. -/
def HasOffDiagContinuousResid (T : ContinuousTNorm) : Prop :=
  T.toTNorm.HasOffDiagContinuousResid

/-- Definitional unfolding of `Order.ContinuousTNorm.HasOffDiagContinuousResid`. -/
theorem hasOffDiagContinuousResid_def (T : ContinuousTNorm) :
    T.HasOffDiagContinuousResid = T.toTNorm.HasOffDiagContinuousResid := by
  rfl

/-- Equivalence characterization of `Order.ContinuousTNorm.HasOffDiagContinuousResid`. -/
theorem hasOffDiagContinuousResid_iff {T : ContinuousTNorm} :
    T.HasOffDiagContinuousResid ↔ T.toTNorm.HasOffDiagContinuousResid := by
  rfl

private lemma mem_closure_Iio_of_pos {p : unitInterval} (hp : 0 < p) :
    p ∈ closure (Set.Iio p) := by
  have hp_eq : sSup (Set.Iio p) = p := by
    refine le_antisymm (sSup_le fun _ hx ↦ le_of_lt hx) ?_
    by_contra hlt
    obtain ⟨m, hm1, hm2⟩ := exists_between (lt_of_not_ge hlt)
    exact hm1.not_ge (le_sSup hm2)
  exact (hp_eq ▸ isLUB_sSup (Set.Iio p)).mem_closure ⟨0, hp⟩

private lemma eq_self_of_continuousAt_of_eq_on_Iio {f : unitInterval → unitInterval}
    {p : unitInterval} (hp : 0 < p) (hf : ContinuousAt f p)
    (heq : ∀ y : unitInterval, y < p → f y = y) :
    f p = p := by
  have hcl := mem_closure_Iio_of_pos hp
  rcases lt_trichotomy (f p) p with hlt | h | hgt
  · obtain ⟨c, hfc, hcp⟩ := exists_between hlt
    have hnhds : f ⁻¹' Set.Iio c ∩ Set.Ioi c ∈ nhds p :=
      Filter.inter_mem (hf.preimage_mem_nhds (isOpen_Iio.mem_nhds hfc))
        (isOpen_Ioi.mem_nhds hcp)
    obtain ⟨y, ⟨hfy : f y < c, hcy : c < y⟩, hyp : y < p⟩ :=
      mem_closure_iff_nhds.mp hcl _ hnhds
    rw [heq y hyp] at hfy
    exact False.elim (hcy.trans hfy).false
  · exact h
  · have hnhds : f ⁻¹' Set.Ioi p ∈ nhds p :=
      hf.preimage_mem_nhds (isOpen_Ioi.mem_nhds hgt)
    obtain ⟨y, hfy : p < f y, hyp : y < p⟩ := mem_closure_iff_nhds.mp hcl _ hnhds
    rw [heq y hyp] at hfy
    exact False.elim (hyp.trans hfy).false

/-- Shared midpoint obstruction: a Łukasiewicz component on `[aM, aP]` with `0 < aM` where
`R_T(φ(1/2), y) = y` for all `y < aM` prevents off-diagonal continuity at `(φ(1/2), aM)`. -/
private lemma not_hasOffDiagContinuousResid_of_lukasiewicz_component {T : TNorm}
    {aM aP : unitInterval} (haM_pos : 0 < aM) (hab : aM < aP)
    (φ : unitInterval ≃o Set.Icc aM aP)
    (hφ : ∀ u v : unitInterval, (φ (TNorm.lukasiewicz u v)).val = T (φ u).val (φ v).val)
    (hbelow : aM < (φ halfUnitInterval).val →
      ∀ y : unitInterval, y < aM → T.resid (φ halfUnitInterval).val y = y) :
    ¬ T.HasOffDiagContinuousResid := by
  intro hOff
  have hφ0 : φ 0 = ⟨aM, Set.left_mem_Icc.mpr hab.le⟩ := TNorm.componentOrderIso_zero hab.le φ
  have hhalf0 : 0 < halfUnitInterval := by
    rw [← coe_pos, coe_halfUnitInterval]; norm_num
  set m := (φ halfUnitInterval).val
  have haM_lt_m : aM < m := by
    have hlt := φ.lt_iff_lt.mpr hhalf0
    rwa [hφ0, ← Subtype.coe_lt_coe] at hlt
  have hluk_half : TNorm.lukasiewicz halfUnitInterval halfUnitInterval = 0 := by
    apply Subtype.ext
    rw [TNorm.coe_lukasiewicz, coe_halfUnitInterval, coe_zero]
    norm_num
  have hTmm : T m m = aM := by
    have h := hφ halfUnitInterval halfUnitInterval
    rw [hluk_half, hφ0] at h
    exact h.symm
  have hm_le_res : m ≤ T.resid m aM := T.le_resid_of_mul_le hTmm.le
  have hcont_m : ContinuousAt (T.resid m) aM :=
    (hOff m aM haM_lt_m.ne').comp (continuousAt_const.prodMk continuousAt_id)
  have hres_eq : T.resid m aM = aM :=
    eq_self_of_continuousAt_of_eq_on_Iio haM_pos hcont_m (hbelow haM_lt_m)
  exact (haM_lt_m.trans_le hm_le_res).ne' hres_eq

private lemma coe_product_resid_of_lt {u v : unitInterval} (hvu : v < u) :
    (TNorm.product.resid u v : ℝ) = (v : ℝ) / (u : ℝ) := by
  have hu0 : 0 < (u : ℝ) := coe_pos.mpr (nonneg'.trans_lt hvu)
  set w : unitInterval := ⟨(v : ℝ) / (u : ℝ), unitInterval.div_mem v.property.1 u.property.1 hvu.le⟩
  have heq : TNorm.product.resid u v = w := by
    apply le_antisymm
    · rw [← Subtype.coe_le_coe]
      change (TNorm.product.resid u v : ℝ) ≤ (v : ℝ) / (u : ℝ)
      rw [le_div_iff₀ hu0]
      simpa only [TNorm.coe_product] using
        Subtype.coe_le_coe.mpr (TNorm.isResiduated_product.resid_mul_le u v)
    · apply TNorm.product.le_resid_of_mul_le
      rw [← Subtype.coe_le_coe, TNorm.coe_product]
      exact le_of_eq (div_mul_cancel₀ (v : ℝ) hu0.ne')
  exact congrArg Subtype.val heq

private lemma coe_lukasiewicz_resid_of_lt {u v : unitInterval} (hvu : v < u) :
    (TNorm.lukasiewicz.resid u v : ℝ) = 1 - (u : ℝ) + (v : ℝ) := by
  have hmem : 1 - (u : ℝ) + (v : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [u.property.2, v.property.1], by linarith [Subtype.coe_lt_coe.mpr hvu]⟩
  set w : unitInterval := ⟨1 - (u : ℝ) + (v : ℝ), hmem⟩
  have heq : TNorm.lukasiewicz.resid u v = w := by
    apply le_antisymm
    · rw [← Subtype.coe_le_coe]
      change (TNorm.lukasiewicz.resid u v : ℝ) ≤ 1 - (u : ℝ) + (v : ℝ)
      have hmul : max 0 ((TNorm.lukasiewicz.resid u v : ℝ) + (u : ℝ) - 1) ≤ (v : ℝ) := by
        simpa only [TNorm.coe_lukasiewicz] using
          Subtype.coe_le_coe.mpr (TNorm.isResiduated_lukasiewicz.resid_mul_le u v)
      linarith [le_max_right 0 ((TNorm.lukasiewicz.resid u v : ℝ) + (u : ℝ) - 1)]
    · apply TNorm.lukasiewicz.le_resid_of_mul_le
      rw [← Subtype.coe_le_coe, TNorm.coe_lukasiewicz]
      change max 0 (1 - (u : ℝ) + (v : ℝ) + (u : ℝ) - 1) ≤ (v : ℝ)
      have hring : 1 - (u : ℝ) + (v : ℝ) + (u : ℝ) - 1 = (v : ℝ) := by ring
      rw [hring, max_eq_right v.property.1]
  exact congrArg Subtype.val heq

private def clampIcc {aMinus aPlus : unitInterval} (hab : aMinus ≤ aPlus)
    (z : unitInterval) : Set.Icc aMinus aPlus :=
  ⟨max aMinus (min aPlus z), le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma continuous_clampIcc {aMinus aPlus : unitInterval} (hab : aMinus ≤ aPlus) :
    Continuous (clampIcc hab) :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

private noncomputable def clampedU {aM aP : unitInterval} (hab : aM < aP)
    (φ : unitInterval ≃o Set.Icc aM aP) (aPt : Set.Icc aM aP) (x : unitInterval) : unitInterval :=
  max (φ.symm aPt) (φ.symm (clampIcc hab.le x))

private noncomputable def clampedV {aM aP : unitInterval} (hab : aM < aP)
    (φ : unitInterval ≃o Set.Icc aM aP) (aPt : Set.Icc aM aP)
    (q : unitInterval × unitInterval) : unitInterval :=
  min (clampedU hab φ aPt q.1) (φ.symm (clampIcc hab.le q.2))

private lemma continuous_clampedU {aM aP : unitInterval} (hab : aM < aP)
    (φ : unitInterval ≃o Set.Icc aM aP) (aPt : Set.Icc aM aP) :
    Continuous (clampedU hab φ aPt) :=
  continuous_const.max
    ((continuous_componentOrderIso_symm hab φ).comp (continuous_clampIcc hab.le))

private lemma continuous_clampedV {aM aP : unitInterval} (hab : aM < aP)
    (φ : unitInterval ≃o Set.Icc aM aP) (aPt : Set.Icc aM aP) :
    Continuous (clampedV hab φ aPt) :=
  ((continuous_clampedU hab φ aPt).comp continuous_fst).min
    (((continuous_componentOrderIso_symm hab φ).comp (continuous_clampIcc hab.le)).comp
      continuous_snd)

private lemma clampedU_eq_of_gt {aM aP a : unitInterval} (haM_lt_a : aM < a) (ha_lt_aP : a < aP)
    (φ : unitInterval ≃o Set.Icc aM aP) {x : unitInterval} (hx : a < x) :
    clampedU (haM_lt_a.trans ha_lt_aP) φ ⟨a, haM_lt_a.le, ha_lt_aP.le⟩ x =
      φ.symm (clampIcc (haM_lt_a.trans ha_lt_aP).le x) := by
  have hcx_ge : (⟨a, haM_lt_a.le, ha_lt_aP.le⟩ : Set.Icc aM aP) ≤
      clampIcc (haM_lt_a.trans ha_lt_aP).le x := by
    change a ≤ max aM (min aP x)
    exact le_max_of_le_right (_root_.le_min ha_lt_aP.le hx.le)
  exact max_eq_right (φ.symm.monotone hcx_ge)

private lemma clamped_lt_of_mem {aM aP a : unitInterval} (haM_lt_a : aM < a) (ha_lt_aP : a < aP)
    (φ : unitInterval ≃o Set.Icc aM aP) {x y : unitInterval} (hx : a < x) (hy : y < a)
    (haMy : aM ≤ y) :
    φ.symm (clampIcc (haM_lt_a.trans ha_lt_aP).le y) <
      φ.symm (clampIcc (haM_lt_a.trans ha_lt_aP).le x) := by
  have hcy : (clampIcc (haM_lt_a.trans ha_lt_aP).le y).val = y := by
    change max aM (min aP y) = y
    rw [min_eq_right (hy.trans ha_lt_aP).le, max_eq_right haMy]
  have hcx : a ≤ (clampIcc (haM_lt_a.trans ha_lt_aP).le x).val :=
    le_max_of_le_right (_root_.le_min ha_lt_aP.le hx.le)
  exact φ.symm.lt_iff_lt.mpr (Subtype.coe_lt_coe.mp (hcy.trans_lt (hy.trans_le hcx)))

private lemma clampedV_le_clampedU {aM aP : unitInterval} (hab : aM < aP)
    (φ : unitInterval ≃o Set.Icc aM aP) (aPt : Set.Icc aM aP)
    (q : unitInterval × unitInterval) :
    clampedV hab φ aPt q ≤ clampedU hab φ aPt q.1 :=
  min_le_left _ _

private lemma lukasiewiczCompResid_mem {aM aP : unitInterval} (hab : aM < aP)
    (φ : unitInterval ≃o Set.Icc aM aP) (aPt : Set.Icc aM aP)
    (q : unitInterval × unitInterval) :
    1 - (clampedU hab φ aPt q.1 : ℝ) + (clampedV hab φ aPt q : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by linarith [(clampedU hab φ aPt q.1).property.2, (clampedV hab φ aPt q).property.1],
    by linarith [Subtype.coe_le_coe.mpr (clampedV_le_clampedU hab φ aPt q)]⟩

private noncomputable def lukasiewiczCompResid {aM aP : unitInterval} (hab : aM < aP)
    (φ : unitInterval ≃o Set.Icc aM aP) (aPt : Set.Icc aM aP)
    (q : unitInterval × unitInterval) : unitInterval :=
  (φ ⟨1 - (clampedU hab φ aPt q.1 : ℝ) + (clampedV hab φ aPt q : ℝ),
    lukasiewiczCompResid_mem hab φ aPt q⟩).val

private lemma continuous_lukasiewiczCompResid {aM aP : unitInterval} (hab : aM < aP)
    (φ : unitInterval ≃o Set.Icc aM aP) (aPt : Set.Icc aM aP) :
    Continuous (lukasiewiczCompResid hab φ aPt) := by
  refine (continuous_componentOrderIso_val hab φ).comp (Continuous.subtype_mk ?_ _)
  exact (continuous_const.sub
    (continuous_subtypeVal.comp ((continuous_clampedU hab φ aPt).comp continuous_fst))).add
    (continuous_subtypeVal.comp (continuous_clampedV hab φ aPt))

private lemma lukasiewiczCompResid_eq_resid (T : ContinuousTNorm) {aM aP a : unitInterval}
    (haP : T aP aP = aP) (haM_lt_a : aM < a) (ha_lt_aP : a < aP)
    (φ : unitInterval ≃o Set.Icc aM aP)
    (hφ : ∀ u v : unitInterval, (φ (TNorm.lukasiewicz u v)).val = T (φ u).val (φ v).val)
    {x y : unitInterval} (hx : a < x) (hy : y < a) (haMy : aM ≤ y) :
    lukasiewiczCompResid (haM_lt_a.trans ha_lt_aP) φ ⟨a, haM_lt_a.le, ha_lt_aP.le⟩ (x, y) =
      T.resid (clampIcc (haM_lt_a.trans ha_lt_aP).le x).val y := by
  set hab := haM_lt_a.trans ha_lt_aP
  set aPt : Set.Icc aM aP := ⟨a, haM_lt_a.le, ha_lt_aP.le⟩
  have hcy : (clampIcc hab.le y).val = y := by
    change max aM (min aP y) = y
    rw [min_eq_right (hy.trans ha_lt_aP).le, max_eq_right haMy]
  have hu_eq : clampedU hab φ aPt x = φ.symm (clampIcc hab.le x) :=
    clampedU_eq_of_gt haM_lt_a ha_lt_aP φ hx
  have hvu_lt : φ.symm (clampIcc hab.le y) < φ.symm (clampIcc hab.le x) :=
    clamped_lt_of_mem haM_lt_a ha_lt_aP φ hx hy haMy
  have hv_eq : clampedV hab φ aPt (x, y) = φ.symm (clampIcc hab.le y) := by
    dsimp only [clampedV]
    rw [hu_eq]
    exact min_eq_right hvu_lt.le
  have hw_eq : (⟨1 - (clampedU hab φ aPt x : ℝ) + (clampedV hab φ aPt (x, y) : ℝ),
      lukasiewiczCompResid_mem hab φ aPt (x, y)⟩ : unitInterval) =
      TNorm.lukasiewicz.resid (φ.symm (clampIcc hab.le x)) (φ.symm (clampIcc hab.le y)) := by
    apply Subtype.ext
    rw [coe_lukasiewicz_resid_of_lt hvu_lt]
    dsimp only
    rw [hu_eq, hv_eq]
  dsimp only [lukasiewiczCompResid]
  rw [hw_eq, ← T.resid_componentOrderIso_of_lt TNorm.isResiduated_lukasiewicz haP φ hφ hvu_lt,
    φ.apply_symm_apply, φ.apply_symm_apply, hcy]

private noncomputable def productCompResid {aM aP : unitInterval} (hab : aM < aP)
    (φ : unitInterval ≃o Set.Icc aM aP) (aPt : Set.Icc aM aP)
    (q : unitInterval × unitInterval) : unitInterval :=
  let u := clampedU hab φ aPt q.1
  let v := clampedV hab φ aPt q
  (φ ⟨(v : ℝ) / (u : ℝ), unitInterval.div_mem v.property.1 u.property.1
      (clampedV_le_clampedU hab φ aPt q)⟩).val

private lemma continuous_productCompResid {aM aP : unitInterval} (hab : aM < aP)
    (φ : unitInterval ≃o Set.Icc aM aP) (aPt : Set.Icc aM aP) (haM_lt : aM < aPt.val) :
    Continuous (productCompResid hab φ aPt) := by
  have hu₀_pos : 0 < φ.symm aPt := by
    have h0 : φ.symm ⟨aM, Set.left_mem_Icc.mpr hab.le⟩ = 0 :=
      φ.symm_apply_eq.mpr (TNorm.componentOrderIso_zero hab.le φ).symm
    rw [← h0]
    exact φ.symm.lt_iff_lt.mpr (Subtype.coe_lt_coe.mp haM_lt)
  refine (continuous_componentOrderIso_val hab φ).comp (Continuous.subtype_mk ?_ _)
  refine (continuous_subtypeVal.comp (continuous_clampedV hab φ aPt)).div
    (continuous_subtypeVal.comp ((continuous_clampedU hab φ aPt).comp continuous_fst)) fun q ↦ ?_
  exact ne_of_gt ((coe_pos.mpr hu₀_pos).trans_le (Subtype.coe_le_coe.mpr (le_max_left _ _)))

private lemma productCompResid_eq_left_of_eq {aM aP : unitInterval} (hab : aM < aP)
    (φ : unitInterval ≃o Set.Icc aM aP) (aPt : Set.Icc aM aP)
    {q : unitInterval × unitInterval} (hq : q.2 = aM) :
    productCompResid hab φ aPt q = aM := by
  have hφ0 : φ 0 = ⟨aM, Set.left_mem_Icc.mpr hab.le⟩ := TNorm.componentOrderIso_zero hab.le φ
  have hsymm_aM : φ.symm ⟨aM, Set.left_mem_Icc.mpr hab.le⟩ = 0 :=
    φ.symm_apply_eq.mpr hφ0.symm
  have hclamp_aM : clampIcc hab.le q.2 = ⟨aM, Set.left_mem_Icc.mpr hab.le⟩ := by
    apply Subtype.ext
    change max aM (min aP q.2) = aM
    rw [hq, min_eq_right hab.le, max_self]
  have hv0 : clampedV hab φ aPt q = 0 := by
    dsimp only [clampedV]
    rw [hclamp_aM, hsymm_aM, min_eq_right nonneg']
  have hw0 : (⟨(clampedV hab φ aPt q : ℝ) / (clampedU hab φ aPt q.1 : ℝ),
      unitInterval.div_mem (clampedV hab φ aPt q).property.1 (clampedU hab φ aPt q.1).property.1
        (clampedV_le_clampedU hab φ aPt q)⟩ : unitInterval) = 0 := by
    apply Subtype.ext
    dsimp only
    rw [hv0, coe_zero, zero_div]
  dsimp only [productCompResid]
  rw [hw0, hφ0]

private lemma productCompResid_eq_resid (T : ContinuousTNorm) {aM aP a : unitInterval}
    (haP : T aP aP = aP) (haM_lt_a : aM < a) (ha_lt_aP : a < aP)
    (φ : unitInterval ≃o Set.Icc aM aP)
    (hφ : ∀ u v : unitInterval, (φ (TNorm.product u v)).val = T (φ u).val (φ v).val)
    {x y : unitInterval} (hx : a < x) (hy : y < a) (haMy : aM ≤ y) :
    productCompResid (haM_lt_a.trans ha_lt_aP) φ ⟨a, haM_lt_a.le, ha_lt_aP.le⟩ (x, y) =
      T.resid (clampIcc (haM_lt_a.trans ha_lt_aP).le x).val y := by
  set hab := haM_lt_a.trans ha_lt_aP
  set aPt : Set.Icc aM aP := ⟨a, haM_lt_a.le, ha_lt_aP.le⟩
  have hcy : (clampIcc hab.le y).val = y := by
    change max aM (min aP y) = y
    rw [min_eq_right (hy.trans ha_lt_aP).le, max_eq_right haMy]
  have hu_eq : clampedU hab φ aPt x = φ.symm (clampIcc hab.le x) :=
    clampedU_eq_of_gt haM_lt_a ha_lt_aP φ hx
  have hvu_lt : φ.symm (clampIcc hab.le y) < φ.symm (clampIcc hab.le x) :=
    clamped_lt_of_mem haM_lt_a ha_lt_aP φ hx hy haMy
  have hv_eq : clampedV hab φ aPt (x, y) = φ.symm (clampIcc hab.le y) := by
    dsimp only [clampedV]
    rw [hu_eq]
    exact min_eq_right hvu_lt.le
  have hw_eq : (⟨(clampedV hab φ aPt (x, y) : ℝ) / (clampedU hab φ aPt x : ℝ),
      unitInterval.div_mem (clampedV hab φ aPt (x, y)).property.1 (clampedU hab φ aPt x).property.1
        (clampedV_le_clampedU hab φ aPt (x, y))⟩ : unitInterval) =
      TNorm.product.resid (φ.symm (clampIcc hab.le x)) (φ.symm (clampIcc hab.le y)) := by
    apply Subtype.ext
    rw [coe_product_resid_of_lt hvu_lt]
    dsimp only
    rw [hu_eq, hv_eq]
  dsimp only [productCompResid]
  rw [hw_eq, ← T.resid_componentOrderIso_of_lt TNorm.isResiduated_product haP φ hφ hvu_lt,
    φ.apply_symm_apply, φ.apply_symm_apply, hcy]

private lemma continuousAt_resid_of_no_idempotent_between (T : ContinuousTNorm)
    (hcomp : ∀ a : unitInterval, T a a ≠ a → 0 < T.toTNorm.lowerIdempotent a →
      T.toTNorm.IsComponentIso (T.toTNorm.lowerIdempotent a) (T.toTNorm.upperIdempotent a)
        TNorm.product)
    {x₀ y₀ : unitInterval} (hy₀x₀ : y₀ < x₀)
    (hno : ∀ p : unitInterval, T p p = p → ¬ (y₀ < p ∧ p < x₀)) :
    ContinuousAt (fun q : unitInterval × unitInterval ↦ T.resid q.1 q.2) (x₀, y₀) := by
  -- Step 1: Pick a non-idempotent midpoint `a ∈ (y₀, x₀)` and establish clamping invariance on
  -- the open neighborhood `W = (a, 1] × [0, a)` of `(x₀, y₀)`.
  obtain ⟨a, hay₀, hax₀⟩ := exists_between hy₀x₀
  have ha : T a a ≠ a := fun hid ↦ hno a hid ⟨hay₀, hax₀⟩
  set aM := T.toTNorm.lowerIdempotent a
  set aP := T.toTNorm.upperIdempotent a
  have haM : T aM aM = aM := T.idempotent_lowerIdempotent a
  have haP : T aP aP = aP := T.idempotent_upperIdempotent a
  have haM_lt_a : aM < a := T.lowerIdempotent_lt_self ha
  have ha_lt_aP : a < aP := T.self_lt_upperIdempotent ha
  have hab : aM < aP := haM_lt_a.trans ha_lt_aP
  set aPt : Set.Icc aM aP := ⟨a, haM_lt_a.le, ha_lt_aP.le⟩
  have hW_mem : Set.Ioi a ×ˢ Set.Iio a ∈ nhds (x₀, y₀) :=
    (isOpen_Ioi.prod isOpen_Iio).mem_nhds ⟨hax₀, hay₀⟩
  have hclamp_x_resid : ∀ x y : unitInterval, a < x → y < a →
      T.resid x y = T.resid (clampIcc hab.le x).val y := by
    intro x y hx hy
    dsimp only [clampIcc]
    rcases le_total x aP with hxaP | haPx
    · rw [min_eq_right hxaP, max_eq_right (haM_lt_a.le.trans hx.le)]
    · rw [min_eq_left haPx, max_eq_right hab.le]
      have hyaP : y < aP := hy.trans ha_lt_aP
      rw [T.resid_eq_of_lt_idempotent_le haP hyaP haPx,
        T.resid_eq_of_lt_idempotent_le haP hyaP le_rfl]
  rcases eq_or_lt_of_le (nonneg' : 0 ≤ aM) with haM0 | haM_pos
  · -- Step 2: Bottom component (`aM = 0`) — Łukasiewicz or product formula agrees on `W`.
    have haM_le : ∀ y : unitInterval, aM ≤ y := fun _ ↦ haM0 ▸ nonneg'
    rcases T.mostert_shields ha with ⟨_, _, _, φ, hφ⟩ | ⟨_, _, _, φ, hφ⟩
    · refine (continuous_lukasiewiczCompResid hab φ aPt).continuousAt.congr
        (Filter.eventuallyEq_of_mem hW_mem ?_)
      rintro ⟨x, y⟩ ⟨hx : a < x, hy : y < a⟩
      dsimp only
      rw [hclamp_x_resid x y hx hy]
      exact lukasiewiczCompResid_eq_resid T haP haM_lt_a ha_lt_aP φ hφ hx hy (haM_le y)
    · refine (continuous_productCompResid hab φ aPt haM_lt_a).continuousAt.congr
        (Filter.eventuallyEq_of_mem hW_mem ?_)
      rintro ⟨x, y⟩ ⟨hx : a < x, hy : y < a⟩
      dsimp only
      rw [hclamp_x_resid x y hx hy]
      exact productCompResid_eq_resid T haP haM_lt_a ha_lt_aP φ hφ hx hy (haM_le y)
  · -- Step 3: Upper component (`0 < aM`) — glue `y` below `aM` with the product residuum above.
    obtain ⟨_, _, _, φ, hφ⟩ := hcomp a ha haM_pos
    let G : unitInterval × unitInterval → unitInterval := fun q ↦
      if q.2 ≤ aM then q.2 else productCompResid hab φ aPt q
    have hG_cont : Continuous G :=
      Continuous.if_le continuous_snd (continuous_productCompResid hab φ aPt haM_lt_a)
        continuous_snd continuous_const fun q hq ↦
          hq.trans (productCompResid_eq_left_of_eq hab φ aPt hq).symm
    refine hG_cont.continuousAt.congr (Filter.eventuallyEq_of_mem hW_mem ?_)
    rintro ⟨x, y⟩ ⟨hx : a < x, hy : y < a⟩
    have haM_lt_cx : aM < (clampIcc hab.le x).val :=
      haM_lt_a.trans_le (le_max_of_le_right (_root_.le_min ha_lt_aP.le hx.le))
    dsimp only [G]
    split_ifs with hyaM
    · rcases lt_or_eq_of_le hyaM with hlt | rfl
      · rw [hclamp_x_resid x y hx hy, T.resid_eq_of_lt_idempotent_le haM hlt haM_lt_cx.le]
      · rw [hclamp_x_resid x aM hx hy,
          ← productCompResid_eq_resid T haP haM_lt_a ha_lt_aP φ hφ hx hy le_rfl]
        exact (productCompResid_eq_left_of_eq hab φ aPt rfl).symm
    · rw [hclamp_x_resid x y hx hy]
      exact productCompResid_eq_resid T haP haM_lt_a ha_lt_aP φ hφ hx hy (le_of_not_ge hyaM)

/-- Characterization of off-diagonal continuity of residuation (Lai and Zhang): a continuous
triangular norm $T$ satisfies `Order.ContinuousTNorm.HasOffDiagContinuousResid` if and only if
every irreducible ordinal-sum component $[a^-, a^+]$ strictly above $0$ ($a^- > 0$) is isomorphic
to the product triangular norm. -/
theorem hasOffDiagContinuousResid_iff_isComponentIso_product (T : ContinuousTNorm) :
    T.HasOffDiagContinuousResid ↔
      ∀ a : unitInterval, T a a ≠ a → 0 < T.toTNorm.lowerIdempotent a →
        T.toTNorm.IsComponentIso (T.toTNorm.lowerIdempotent a) (T.toTNorm.upperIdempotent a)
          TNorm.product := by
  rw [hasOffDiagContinuousResid_iff, TNorm.hasOffDiagContinuousResid_iff]
  refine ⟨fun hOff a ha ha0 ↦ ?_, fun hcomp x₀ y₀ hne ↦ ?_⟩
  · rcases T.mostert_shields ha with hluk | hprod
    · obtain ⟨hab, haM, _, φ, hφ⟩ := hluk
      exact absurd (TNorm.hasOffDiagContinuousResid_iff.mpr hOff)
        (not_hasOffDiagContinuousResid_of_lukasiewicz_component ha0 hab φ hφ
          fun hlt y hy ↦ T.resid_eq_of_lt_idempotent_le haM hy hlt.le)
    · exact hprod
  · rcases lt_or_gt_of_ne hne with hxlt | hylt
    · have hU : {q : unitInterval × unitInterval | q.1 < q.2} ∈ nhds (x₀, y₀) :=
        (isOpen_lt continuous_fst continuous_snd).mem_nhds hxlt
      refine (continuousAt_const (y := (1 : unitInterval))).congr
        (Filter.eventuallyEq_of_mem hU fun q hq ↦ ?_)
      exact (T.isResiduated.le_iff_resid_eq_one.mp (le_of_lt hq)).symm
    · by_cases hex : ∃ p : unitInterval, T p p = p ∧ y₀ < p ∧ p < x₀
      · obtain ⟨p, hp, hyp, hpx⟩ := hex
        have hU : Set.Ioi p ×ˢ Set.Iio p ∈ nhds (x₀, y₀) :=
          (isOpen_Ioi.prod isOpen_Iio).mem_nhds ⟨hpx, hyp⟩
        refine continuous_snd.continuousAt.congr (Filter.eventuallyEq_of_mem hU ?_)
        rintro ⟨x, y⟩ ⟨hx : p < x, hy : y < p⟩
        exact (T.resid_eq_of_lt_idempotent_le hp hy hx.le).symm
      · push Not at hex
        exact continuousAt_resid_of_no_idempotent_between T hcomp hylt
          fun p hp ⟨h₁, h₂⟩ ↦ not_lt_of_ge (hex p hp h₁) h₂

/-- Condition-$(\mathrm{S})$ left-meet join identity for residuation: if $T$ is a continuous
triangular norm satisfying off-diagonal continuity of residuation, $p \in [0, 1]$, and
$A \subseteq [0, 1]$ is nonempty, then
$R_T(p, \sup A) = \inf_{q \in [0, p)} \sup_{a \in A} R_T(q, a)$. -/
theorem resid_sSup_eq_biInf_biSup (T : ContinuousTNorm) (hS : T.HasOffDiagContinuousResid)
    (p : unitInterval) {A : Set unitInterval} (hA : A.Nonempty) :
    T.resid p (sSup A) = ⨅ q ∈ Set.Iio p, ⨆ a ∈ A, T.resid q a := by
  have hS' : T.toTNorm.HasOffDiagContinuousResid := hasOffDiagContinuousResid_iff.mp hS
  have hres_mono : ∀ (q u v : unitInterval), u ≤ v → T.resid q u ≤ T.resid q v :=
    fun q u v hu ↦ T.toTNorm.le_resid_of_mul_le ((T.isResiduated.resid_mul_le q u).trans hu)
  have hres_anti : ∀ (q₁ q₂ v : unitInterval), q₁ ≤ q₂ → T.resid q₂ v ≤ T.resid q₁ v :=
    fun q₁ q₂ v hq ↦
      T.toTNorm.le_resid_of_mul_le ((T.toTNorm.mono le_rfl hq).trans
        (T.isResiduated.resid_mul_le q₂ v))
  apply le_antisymm
  · refine le_iInf₂ fun q (hq : q < p) ↦ ?_
    by_cases hex : ∃ a₀ ∈ A, q ≤ a₀
    · obtain ⟨a₀, ha₀, hqa₀⟩ := hex
      have h1 : T.resid q a₀ = 1 := T.isResiduated.le_iff_resid_eq_one.mp hqa₀
      exact le_one'.trans (h1.symm.trans_le (le_biSup (fun a ↦ T.resid q a) ha₀))
    · push Not at hex
      have hsSup_le : sSup A ≤ q := sSup_le fun a ha ↦ (hex a ha).le
      obtain ⟨r, hqr, hrp⟩ := exists_between hq
      have hr_ne : r ≠ sSup A := (hsSup_le.trans_lt hqr).ne'
      have hcont_r : ContinuousAt (T.resid r) (sSup A) :=
        (hS' r (sSup A) hr_ne).comp (continuousAt_const.prodMk continuousAt_id)
      set M := ⨆ a ∈ A, T.resid q a
      have hr_le_M : T.resid r (sSup A) ≤ M := by
        by_contra hgt
        have hlt : M < T.resid r (sSup A) := lt_of_not_ge hgt
        have hnhds : T.resid r ⁻¹' Set.Ioi M ∈ nhds (sSup A) :=
          hcont_r.preimage_mem_nhds (isOpen_Ioi.mem_nhds hlt)
        have hcl : sSup A ∈ closure A := (isLUB_sSup A).mem_closure hA
        obtain ⟨a₀, ha₀_gt, ha₀A⟩ := mem_closure_iff_nhds.mp hcl _ hnhds
        have ha₀_le : T.resid r a₀ ≤ M :=
          (hres_anti q r a₀ hqr.le).trans (le_biSup (fun a ↦ T.resid q a) ha₀A)
        exact ha₀_le.not_gt ha₀_gt
      exact (hres_anti r p (sSup A) hrp.le).trans hr_le_M
  · calc
      (⨅ q ∈ Set.Iio p, ⨆ a ∈ A, T.resid q a) ≤ ⨅ q ∈ Set.Iio p, T.resid q (sSup A) :=
        iInf₂_mono fun q _ ↦ iSup₂_le fun a ha ↦ hres_mono q a (sSup A) (le_sSup ha)
      _ = T.resid p (sSup A) := T.sInf_Iio_resid p (sSup A)

end ContinuousTNorm

end Order

namespace TNorm

/-! ### Canonical examples and counterexample for off-diagonal continuity -/

private lemma hasOffDiagContinuousResid_of_isArchimedean (T : Order.ContinuousTNorm)
    (hA : T.toTNorm.IsArchimedean) :
    T.toTNorm.HasOffDiagContinuousResid := by
  change T.HasOffDiagContinuousResid
  rw [Order.ContinuousTNorm.hasOffDiagContinuousResid_iff_isComponentIso_product]
  intro a ha ha0
  have ha1 : a < 1 := lt_of_le_of_ne le_one' fun h1 ↦ ha (h1 ▸ T.toTNorm.one_left 1)
  have hlow0 : T.toTNorm.lowerIdempotent a = 0 := by
    refine le_antisymm (sSup_le fun p hp ↦ ?_) nonneg'
    rcases (isArchimedean_iff.mp hA p).mp hp.1 with rfl | rfl
    · exact le_rfl
    · exact absurd (hp.2.trans_lt ha1) (lt_irrefl 1)
  exact absurd (hlow0 ▸ ha0) (lt_irrefl 0)

/-- The Gödel (minimum) triangular norm satisfies off-diagonal continuity of residuation. -/
theorem hasOffDiagContinuousResid_godel : godel.HasOffDiagContinuousResid := by
  change Order.ContinuousTNorm.godel.HasOffDiagContinuousResid
  rw [Order.ContinuousTNorm.hasOffDiagContinuousResid_iff_isComponentIso_product]
  intro a ha
  exact absurd (by rw [Order.ContinuousTNorm.godel_apply, min_self]) ha

/-- The product triangular norm satisfies off-diagonal continuity of residuation. -/
theorem hasOffDiagContinuousResid_product : product.HasOffDiagContinuousResid :=
  hasOffDiagContinuousResid_of_isArchimedean Order.ContinuousTNorm.product isArchimedean_product

/-- The Łukasiewicz triangular norm satisfies off-diagonal continuity of residuation. -/
theorem hasOffDiagContinuousResid_lukasiewicz : lukasiewicz.HasOffDiagContinuousResid :=
  hasOffDiagContinuousResid_of_isArchimedean Order.ContinuousTNorm.lukasiewicz
    isArchimedean_lukasiewicz

/-- Binary ordinal gluing of two product triangular norms across any interior pivot $0 < p < 1$
satisfies off-diagonal continuity of residuation. -/
theorem hasOffDiagContinuousResid_ordinalGlue_product_product (p : unitInterval) (hp0 : 0 < p)
    (hp1 : p < 1) :
    (ordinalGlue product product p hp0 hp1).HasOffDiagContinuousResid := by
  let G := Order.ContinuousTNorm.ordinalGlue
    Order.ContinuousTNorm.product Order.ContinuousTNorm.product p hp0 hp1
  change G.HasOffDiagContinuousResid
  rw [Order.ContinuousTNorm.hasOffDiagContinuousResid_iff_isComponentIso_product]
  obtain ⟨_, _, _, φ₁, hφ₁⟩ := isComponentIso_ordinalGlue_left product product p hp0 hp1
  obtain ⟨_, _, _, φ₂, hφ₂⟩ := isComponentIso_ordinalGlue_right product product p hp0 hp1
  have hcomp_id : ∀ {a b z : unitInterval}, a ≤ b → ∀ (φ : unitInterval ≃o Set.Icc a b),
      (∀ x y : unitInterval, (φ (product x y)).val = G (φ x).val (φ y).val) →
      z ∈ Set.Icc a b → G z z = z → z = a ∨ z = b := by
    intro a b z hab φ hφ hz_mem hz
    set u := φ.symm ⟨z, hz_mem⟩
    have hφu : (φ u).val = z := congrArg Subtype.val (φ.apply_symm_apply ⟨z, hz_mem⟩)
    have hu_id : product u u = u := by
      apply φ.injective
      apply Subtype.ext
      rw [hφ, hφu]
      exact hz
    rcases (isArchimedean_iff.mp isArchimedean_product u).mp hu_id with hu0 | hu1
    · left; rw [← hφu, hu0, componentOrderIso_zero hab φ]
    · right; rw [← hφu, hu1, componentOrderIso_one hab φ]
  have hid_iff : ∀ z : unitInterval, G z z = z ↔ z = 0 ∨ z = p ∨ z = 1 := by
    intro z
    refine ⟨fun hz ↦ ?_, ?_⟩
    · rcases le_total z p with hzp | hpz
      · rcases hcomp_id hp0.le φ₁ hφ₁ ⟨nonneg', hzp⟩ hz with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (hcomp_id hp1.le φ₂ hφ₂ ⟨hpz, le_one'⟩ hz)
    · rintro (rfl | hzp | rfl)
      · exact G.toTNorm.zero_left 0
      · rw [hzp]; exact ordinalGlue_apply_pivot product product p hp0 hp1
      · exact G.toTNorm.one_left 1
  intro a ha ha0
  rcases lt_trichotomy a p with hap | hap_eq | hpa
  · have hlow0 : G.toTNorm.lowerIdempotent a = 0 := by
      refine le_antisymm (sSup_le fun z hz ↦ ?_) nonneg'
      rcases (hid_iff z).mp hz.1 with rfl | hzp | rfl
      · exact le_rfl
      · rw [hzp] at hz; exact absurd (hz.2.trans_lt hap) (lt_irrefl p)
      · exact absurd (hz.2.trans_lt (hap.trans hp1)) (lt_irrefl 1)
    exact absurd (hlow0 ▸ ha0) (lt_irrefl 0)
  · rw [hap_eq] at ha
    exact absurd (ordinalGlue_apply_pivot product product p hp0 hp1) ha
  · have ha1 : a < 1 := lt_of_le_of_ne le_one' fun h1 ↦ ha (h1 ▸ G.toTNorm.one_left 1)
    have hlow_p : G.toTNorm.lowerIdempotent a = p := by
      apply le_antisymm
      · refine sSup_le fun z hz ↦ ?_
        rcases (hid_iff z).mp hz.1 with rfl | hzp | rfl
        · exact nonneg'
        · rw [hzp]
        · exact absurd (hz.2.trans_lt ha1) (lt_irrefl 1)
      · exact le_lowerIdempotent_of_idempotent
          (ordinalGlue_apply_pivot product product p hp0 hp1) hpa.le
    have hupp_1 : G.toTNorm.upperIdempotent a = 1 := by
      apply le_antisymm le_one'
      refine le_sInf fun z hz ↦ ?_
      rcases (hid_iff z).mp hz.1 with rfl | hzp | rfl
      · exact absurd ((hp0.trans hpa).trans_le hz.2) (lt_irrefl 0)
      · rw [hzp] at hz; exact absurd (hpa.trans_le hz.2) (lt_irrefl p)
      · exact le_rfl
    rw [hlow_p, hupp_1]
    exact isComponentIso_ordinalGlue_right product product p hp0 hp1

/-- Binary ordinal gluing with the Łukasiewicz triangular norm as the upper component $[p, 1]$ at
any interior pivot $0 < p < 1$ fails off-diagonal continuity of residuation. -/
theorem not_hasOffDiagContinuousResid_ordinalGlue_lukasiewicz_right (T₁ : TNorm)
    (p : unitInterval) (hp0 : 0 < p) (hp1 : p < 1) :
    ¬ (ordinalGlue T₁ lukasiewicz p hp0 hp1).HasOffDiagContinuousResid := by
  set G := ordinalGlue T₁ lukasiewicz p hp0 hp1
  obtain ⟨_, hp_id, _, φ, hφ⟩ := isComponentIso_ordinalGlue_right T₁ lukasiewicz p hp0 hp1
  refine Order.ContinuousTNorm.not_hasOffDiagContinuousResid_of_lukasiewicz_component
    hp0 hp1 φ hφ fun hp_lt_m y hy ↦ ?_
  set m := (φ halfUnitInterval).val
  apply le_antisymm
  · rw [← Subtype.coe_le_coe, G.coe_resid]
    refine csSup_le (G.residSet_nonempty m y) ?_
    rintro _ ⟨z, hz : G z m ≤ y, rfl⟩
    rw [Subtype.coe_le_coe]
    have hzp : z < p := by
      by_contra hge
      have hpz : p ≤ z := le_of_not_gt hge
      have hpp : p ≤ G z m := hp_id.symm.trans_le (G.mono hpz hp_lt_m.le)
      exact hy.not_ge (hpp.trans hz)
    have hGzm : G z m = z := by
      rw [ordinalGlue_apply_mixed T₁ lukasiewicz p hp0 hp1
        ((min_le_left z m).trans hzp.le) (hp_lt_m.le.trans (le_max_right z m)),
        min_eq_left (hzp.trans hp_lt_m).le]
    rwa [hGzm] at hz
  · apply G.le_resid_of_mul_le
    rw [ordinalGlue_apply_mixed T₁ lukasiewicz p hp0 hp1
      ((min_le_left y m).trans hy.le) (hp_lt_m.le.trans (le_max_right y m)),
      min_eq_left (hy.trans hp_lt_m).le]

end TNorm
