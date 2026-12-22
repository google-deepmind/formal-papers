module

public import PaperLib.Order.Lattice.TriangularNormDuality
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Basic

import Mathlib.Basic.ENNReal.Real

/-!
# Parametric Triangular Norms and Iterated Conjunctions

This module constructs three classical parametric families of triangular norms on the real unit
interval $[0, 1]$ together with finite iterated conjunctions:

- **Hamacher product** (`TNorm.hamacherProduct`): the $0$-parameter Hamacher t-norm
  $T_{\mathrm{H}_0}(a, b) = \frac{ab}{a + b - ab}$ (with $T_{\mathrm{H}_0}(0, 0) = 0$), proved
  associative via its additive generator $q(x) = (1 - x) / x$ on $(0, 1]$ and placed in the
  dominance chain $T_{\mathrm{L}} \le T_{\mathrm{P}} \le T_{\mathrm{H}_0} \le T_{\mathrm{G}}$.
- **Sugeno--Weber family** (`TNorm.sugenoWeber`, `TNorm.sugenoWeberExt`): the parametric family
  $T_p^{\mathrm{SW}}(a, b) = \max\{0, \frac{a + b - 1 + pab}{1 + p}\}$ for $p > -1$, proved
  associative via the symmetric cubic numerator
  $a + b + c - 2 - p + p(ab + bc + ca) + p^2 abc$ and the factorization identity
  $(1 + pa)(1 + pb) - (1 + p) = p(a + b - 1 + pab)$, together with its monotone extension to
  $p \in [-1, \infty]$ (`WithTop ℝ`) interpolating from $T_{\mathrm{D}}$ ($p = -1$) through
  $T_{\mathrm{L}}$ ($p = 0$) to $T_{\mathrm{P}}$ ($p = \infty$).
- **Acz\'el--Alsina family** (`TNorm.aczelAlsina`, `TNorm.aczelAlsinaENNReal`): the strict
  Archimedean family $T_p^{\mathrm{AA}}(a, b) = \exp(-(|\log a|^p + |\log b|^p)^{1/p})$ for
  $p > 0$ (and $0$ when $a = 0$ or $b = 0$), proved associative via the additive generator
  $\varphi_p(x) = (-\log x)^p$ on $(0, 1]$, together with its monotone extension to
  $p \in [0, \infty]$ (`ℝ≥0∞`) interpolating from $T_{\mathrm{D}}$ ($p = 0$) through
  $T_{\mathrm{P}}$ ($p = 1$) to $T_{\mathrm{G}}$ ($p = \infty$).
- **Iterated conjunctions** (`TNorm.prodList`): finite list folding `List.foldr T 1` of a
  t-norm $T$, establishing boundary identities, append compatibility, permutation invariance,
  elementwise upper bounds, characterization of unit value, and pointwise monotonicity.

## Main declarations

- `TNorm.hamacherProduct`, `TNorm.coe_hamacherProduct`, `TNorm.hamacherDenom_pos`,
  `TNorm.product_le_hamacherProduct`, `TNorm.lukasiewicz_le_hamacherProduct`,
  `TNorm.hamacherProduct_le_godel`, `TNorm.not_hamacherProduct_le_product`: Hamacher product t-norm
  and its ordering comparisons against Łukasiewicz, product, and Gödel t-norms.
- `TNorm.sugenoWeber`, `TNorm.coe_sugenoWeber`, `TNorm.sugenoWeber_zero`,
  `TNorm.sugenoWeberExt`, `TNorm.sugenoWeberExt_neg_one`, `TNorm.sugenoWeberExt_coe`,
  `TNorm.sugenoWeberExt_top`, `TNorm.sugenoWeberExt_mono`: Sugeno--Weber t-norms on $(-1, \infty)$
  and extended parameter space $[-1, \infty]$.
- `TNorm.aczelAlsina`, `TNorm.coe_aczelAlsina`, `TNorm.aczelAlsina_one`,
  `TNorm.aczelAlsinaENNReal`, `TNorm.aczelAlsinaENNReal_zero`,
  `TNorm.aczelAlsinaENNReal_of_pos_of_lt_top`, `TNorm.aczelAlsinaENNReal_top`,
  `TNorm.aczelAlsinaENNReal_mono`: Acz\'el--Alsina t-norms on $(0, \infty)$ and extended parameter
  space $[0, \infty]$.
- `TNorm.prodList`, `TNorm.prodList_nil`, `TNorm.prodList_singleton`, `TNorm.prodList_cons`,
  `TNorm.prodList_append`, `TNorm.prodList_perm`, `TNorm.prodList_le_of_mem`,
  `TNorm.prodList_eq_one_iff`, `TNorm.prodList_mono`: $n$-ary iterated t-norm conjunctions on lists.

## References

* Amir Saki, Usef Faghihi, *A Fundamental Probabilistic Fuzzy Logic Framework Suitable for
  Causal Reasoning*, arXiv:2205.15016 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open unitInterval
open scoped ENNReal

namespace TNorm

section HamacherProduct

/-- For any $(a, b) \in [0, 1]^2 \setminus \{(0, 0)\}$, the Hamacher denominator $a + b - ab$
is strictly positive. -/
lemma hamacherDenom_pos {a b : unitInterval} (hab : ¬ (a = 0 ∧ b = 0)) :
    0 < (a : ℝ) + (b : ℝ) - (a : ℝ) * (b : ℝ) := by
  have h1 : 0 ≤ (a : ℝ) * (1 - (b : ℝ)) := mul_nonneg a.property.1 (sub_nonneg.mpr b.property.2)
  have hrew : (a : ℝ) + (b : ℝ) - (a : ℝ) * (b : ℝ) = (a : ℝ) * (1 - (b : ℝ)) + (b : ℝ) := by
    ring
  rw [hrew]
  by_cases hb : (b : ℝ) = 0
  · have hb0 : b = 0 := Subtype.ext hb
    have ha0 : a ≠ 0 := fun ha0 ↦ hab ⟨ha0, hb0⟩
    have ha_pos : 0 < (a : ℝ) := lt_of_le_of_ne a.property.1 (fun h ↦ ha0 (Subtype.ext h.symm))
    rw [hb, sub_zero, mul_one, add_zero]
    exact ha_pos
  · have hb_pos : 0 < (b : ℝ) := lt_of_le_of_ne b.property.1 (Ne.symm hb)
    linarith

/-- For all $a, b \in [0, 1]$, the Hamacher denominator satisfies $a + b - ab \le 1$. -/
lemma hamacherDenom_le_one (a b : unitInterval) :
    (a : ℝ) + (b : ℝ) - (a : ℝ) * (b : ℝ) ≤ 1 := by
  have h : 0 ≤ (1 - (a : ℝ)) * (1 - (b : ℝ)) :=
    mul_nonneg (sub_nonneg.mpr a.property.2) (sub_nonneg.mpr b.property.2)
  linarith

/-- For $(a, b) \in [0, 1]^2 \setminus \{(0, 0)\}$, the quotient $\frac{ab}{a + b - ab}$ lies in
$[0, 1]$. -/
lemma hamacher_div_mem_unitInterval {a b : unitInterval} (hab : ¬ (a = 0 ∧ b = 0)) :
    ((a : ℝ) * (b : ℝ)) / ((a : ℝ) + (b : ℝ) - (a : ℝ) * (b : ℝ)) ∈ unitInterval := by
  refine ⟨div_nonneg (mul_nonneg a.property.1 b.property.1) (hamacherDenom_pos hab).le,
    (div_le_one (hamacherDenom_pos hab)).mpr ?_⟩
  have h1 : 0 ≤ (a : ℝ) * (1 - (b : ℝ)) := mul_nonneg a.property.1 (sub_nonneg.mpr b.property.2)
  have h2 : 0 ≤ (b : ℝ) * (1 - (a : ℝ)) := mul_nonneg b.property.1 (sub_nonneg.mpr a.property.2)
  linarith

private noncomputable def hamacherFun (a b : unitInterval) : unitInterval := by
  classical
  exact if h : a = 0 ∧ b = 0 then 0
    else ⟨((a : ℝ) * (b : ℝ)) / ((a : ℝ) + (b : ℝ) - (a : ℝ) * (b : ℝ)),
      hamacher_div_mem_unitInterval h⟩

private lemma coe_hamacherFun (a b : unitInterval) :
    (hamacherFun a b : ℝ) = if a = 0 ∧ b = 0 then 0
      else ((a : ℝ) * (b : ℝ)) / ((a : ℝ) + (b : ℝ) - (a : ℝ) * (b : ℝ)) := by
  classical dsimp [hamacherFun]; split_ifs <;> rfl

private lemma coe_hamacherFun_eq_div (a b : unitInterval) :
    (hamacherFun a b : ℝ) = ((a : ℝ) * (b : ℝ)) / ((a : ℝ) + (b : ℝ) - (a : ℝ) * (b : ℝ)) := by
  rw [coe_hamacherFun]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; simp
  · rfl

private lemma hamacherFun_comm (a b : unitInterval) : hamacherFun a b = hamacherFun b a := by
  apply Subtype.ext
  rw [coe_hamacherFun_eq_div, coe_hamacherFun_eq_div, mul_comm (a : ℝ) (b : ℝ),
    add_comm (a : ℝ) (b : ℝ)]

private lemma hamacherFun_one_left (a : unitInterval) : hamacherFun 1 a = a := by
  apply Subtype.ext
  rw [coe_hamacherFun_eq_div]
  change (1 * (a : ℝ)) / (1 + (a : ℝ) - 1 * (a : ℝ)) = (a : ℝ)
  have hden : (1 : ℝ) + (a : ℝ) - 1 * (a : ℝ) = 1 := by ring
  rw [hden, div_one, one_mul]

private lemma hamacherFun_zero_left (a : unitInterval) : hamacherFun 0 a = 0 := by
  apply Subtype.ext; rw [coe_hamacherFun_eq_div]; simp

private lemma hamacherFun_zero_right (a : unitInterval) : hamacherFun a 0 = 0 := by
  rw [hamacherFun_comm, hamacherFun_zero_left]

private lemma hamacherFun_pos_iff (a b : unitInterval) : 0 < hamacherFun a b ↔ 0 < a ∧ 0 < b := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨ha, hb⟩ ↦ ?_⟩
  · by_contra ha0
    have ha' : a = 0 := le_antisymm (not_lt.mp ha0) nonneg'
    rw [ha', hamacherFun_zero_left] at h
    exact lt_irrefl 0 h
  · by_contra hb0
    have hb' : b = 0 := le_antisymm (not_lt.mp hb0) nonneg'
    rw [hb', hamacherFun_zero_right] at h
    exact lt_irrefl 0 h
  · rw [← Subtype.coe_lt_coe, coe_hamacherFun_eq_div]
    have ha' : (0 : ℝ) < a := ha
    have hb' : (0 : ℝ) < b := hb
    have hab : ¬ (a = 0 ∧ b = 0) := fun h ↦ ha'.ne' (congrArg Subtype.val h.1)
    exact div_pos (mul_pos ha' hb') (hamacherDenom_pos hab)

private noncomputable def hamacherGen (x : ℝ) : ℝ := (1 - x) / x

private lemma hamacherGen_inv {x : ℝ} (hx₀ : 0 < x) : 1 / (1 + hamacherGen x) = x := by
  dsimp [hamacherGen]
  have hx : x ≠ 0 := hx₀.ne'
  field_simp
  ring

private lemma hamacherGen_anti {x y : ℝ} (hx₀ : 0 < x) (hxy : x ≤ y) :
    hamacherGen y ≤ hamacherGen x := by
  dsimp [hamacherGen]
  rw [div_le_div_iff₀ (lt_of_lt_of_le hx₀ hxy) hx₀]
  nlinarith

private lemma hamacherGen_hamacherFun {a b : unitInterval} (ha : 0 < a) (hb : 0 < b) :
    hamacherGen (hamacherFun a b : ℝ) = hamacherGen (a : ℝ) + hamacherGen (b : ℝ) := by
  have ha' : (0 : ℝ) < a := ha
  have hb' : (0 : ℝ) < b := hb
  have hab : ¬ (a = 0 ∧ b = 0) := fun h ↦ ha'.ne' (congrArg Subtype.val h.1)
  have hden : (a : ℝ) + (b : ℝ) - (a : ℝ) * (b : ℝ) ≠ 0 := (hamacherDenom_pos hab).ne'
  have ha_ne : (a : ℝ) ≠ 0 := ha'.ne'
  have hb_ne : (b : ℝ) ≠ 0 := hb'.ne'
  rw [coe_hamacherFun_eq_div]
  dsimp [hamacherGen]
  field_simp
  ring

private lemma hamacherFun_mono {a₁ a₂ b₁ b₂ : unitInterval} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    hamacherFun a₁ b₁ ≤ hamacherFun a₂ b₂ := by
  by_cases ha₁ : a₁ = 0
  · rw [ha₁, hamacherFun_zero_left]; exact nonneg'
  · by_cases hb₁ : b₁ = 0
    · rw [hb₁, hamacherFun_zero_right]; exact nonneg'
    · have ha₁_pos : 0 < a₁ := lt_of_le_of_ne nonneg' (Ne.symm ha₁)
      have hb₁_pos : 0 < b₁ := lt_of_le_of_ne nonneg' (Ne.symm hb₁)
      have ha₂_pos : 0 < a₂ := lt_of_lt_of_le ha₁_pos ha
      have hb₂_pos : 0 < b₂ := lt_of_lt_of_le hb₁_pos hb
      have hc₁_pos : (0 : ℝ) < hamacherFun a₁ b₁ :=
        (hamacherFun_pos_iff a₁ b₁).mpr ⟨ha₁_pos, hb₁_pos⟩
      have hc₂_pos : (0 : ℝ) < hamacherFun a₂ b₂ :=
        (hamacherFun_pos_iff a₂ b₂).mpr ⟨ha₂_pos, hb₂_pos⟩
      have hgen : hamacherGen (hamacherFun a₂ b₂ : ℝ) ≤ hamacherGen (hamacherFun a₁ b₁ : ℝ) := by
        rw [hamacherGen_hamacherFun ha₂_pos hb₂_pos, hamacherGen_hamacherFun ha₁_pos hb₁_pos]
        exact add_le_add (hamacherGen_anti ha₁_pos ha) (hamacherGen_anti hb₁_pos hb)
      have hgen_nonneg : 0 ≤ hamacherGen (hamacherFun a₂ b₂ : ℝ) :=
        div_nonneg (sub_nonneg.mpr (hamacherFun a₂ b₂).property.2) hc₂_pos.le
      rw [← Subtype.coe_le_coe, ← hamacherGen_inv hc₁_pos, ← hamacherGen_inv hc₂_pos]
      exact one_div_le_one_div_of_le (by linarith) (add_le_add_right hgen 1)

private lemma hamacherFun_assoc (a b c : unitInterval) :
    hamacherFun (hamacherFun a b) c = hamacherFun a (hamacherFun b c) := by
  by_cases ha : a = 0
  · rw [ha, hamacherFun_zero_left, hamacherFun_zero_left, hamacherFun_zero_left]
  · by_cases hb : b = 0
    · rw [hb, hamacherFun_zero_right, hamacherFun_zero_left, hamacherFun_zero_right]
    · by_cases hc : c = 0
      · rw [hc, hamacherFun_zero_right, hamacherFun_zero_right, hamacherFun_zero_right]
      · have ha_pos : 0 < a := lt_of_le_of_ne nonneg' (Ne.symm ha)
        have hb_pos : 0 < b := lt_of_le_of_ne nonneg' (Ne.symm hb)
        have hc_pos : 0 < c := lt_of_le_of_ne nonneg' (Ne.symm hc)
        have hab_pos : 0 < hamacherFun a b := (hamacherFun_pos_iff a b).mpr ⟨ha_pos, hb_pos⟩
        have hbc_pos : 0 < hamacherFun b c := (hamacherFun_pos_iff b c).mpr ⟨hb_pos, hc_pos⟩
        have hlhs_pos : (0 : ℝ) < hamacherFun (hamacherFun a b) c :=
          (hamacherFun_pos_iff (hamacherFun a b) c).mpr ⟨hab_pos, hc_pos⟩
        have hrhs_pos : (0 : ℝ) < hamacherFun a (hamacherFun b c) :=
          (hamacherFun_pos_iff a (hamacherFun b c)).mpr ⟨ha_pos, hbc_pos⟩
        have hgen : hamacherGen (hamacherFun (hamacherFun a b) c : ℝ) =
            hamacherGen (hamacherFun a (hamacherFun b c) : ℝ) := by
          rw [hamacherGen_hamacherFun hab_pos hc_pos, hamacherGen_hamacherFun ha_pos hb_pos,
            hamacherGen_hamacherFun ha_pos hbc_pos, hamacherGen_hamacherFun hb_pos hc_pos,
            add_assoc]
        apply Subtype.ext
        rw [← hamacherGen_inv hlhs_pos, ← hamacherGen_inv hrhs_pos, hgen]

/-- The Hamacher product t-norm $T_{\mathrm{H}_0}$ on $[0, 1]$, defined as $0$ when $a = 0$ and
$b = 0$, and $\frac{ab}{a + b - ab}$ otherwise. -/
noncomputable def hamacherProduct : TNorm where
  toFun a b := by
    classical
    exact if h : a = 0 ∧ b = 0 then 0
      else ⟨((a : ℝ) * (b : ℝ)) / ((a : ℝ) + (b : ℝ) - (a : ℝ) * (b : ℝ)),
        hamacher_div_mem_unitInterval h⟩
  assoc' a b c := by exact hamacherFun_assoc a b c
  comm' a b := by exact hamacherFun_comm a b
  mono' _ _ _ _ ha hb := by exact hamacherFun_mono ha hb
  one_left' a := by exact hamacherFun_one_left a

/-- Real-valued piecewise formula for the Hamacher product $T_{\mathrm{H}_0}$. -/
@[simp, grind =]
lemma coe_hamacherProduct (a b : unitInterval) [Decidable (a = 0 ∧ b = 0)] :
    (hamacherProduct a b : ℝ) = if a = 0 ∧ b = 0 then 0
      else ((a : ℝ) * (b : ℝ)) / ((a : ℝ) + (b : ℝ) - (a : ℝ) * (b : ℝ)) := by
  rw [← toFun_eq_coe]; dsimp [hamacherProduct]; split_ifs <;> rfl

/-- Real-valued formula for the Hamacher product away from $(0, 0)$. -/
lemma coe_hamacherProduct_of_ne {a b : unitInterval} (hab : ¬ (a = 0 ∧ b = 0)) :
    (hamacherProduct a b : ℝ) =
      ((a : ℝ) * (b : ℝ)) / ((a : ℝ) + (b : ℝ) - (a : ℝ) * (b : ℝ)) := by
  classical rw [coe_hamacherProduct, ite_eq_right]; intro h; exact absurd h hab

/-- Unconditional real-valued quotient formula for `hamacherProduct` (using $0 / 0 = 0$). -/
lemma coe_hamacherProduct_eq_div (a b : unitInterval) :
    (hamacherProduct a b : ℝ) =
      ((a : ℝ) * (b : ℝ)) / ((a : ℝ) + (b : ℝ) - (a : ℝ) * (b : ℝ)) :=
  coe_hamacherFun_eq_div a b

/-- The Hamacher product $T_{\mathrm{H}_0}(a, b)$ vanishes iff $a = 0$ or $b = 0$. -/
@[simp]
lemma hamacherProduct_eq_zero_iff (a b : unitInterval) :
    hamacherProduct a b = 0 ↔ a = 0 ∨ b = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hne
    rcases not_or.mp hne with ⟨ha, hb⟩
    have ha_pos : 0 < a := lt_of_le_of_ne nonneg' (Ne.symm ha)
    have hb_pos : 0 < b := lt_of_le_of_ne nonneg' (Ne.symm hb)
    have hpos : 0 < hamacherProduct a b := (hamacherFun_pos_iff a b).mpr ⟨ha_pos, hb_pos⟩
    rw [h] at hpos
    exact lt_irrefl 0 hpos
  · rintro (rfl | rfl)
    · exact hamacherProduct.zero_left b
    · exact hamacherProduct.zero_right a

/-- Additive generator identity for the Hamacher product on $(0, 1]$: for $q(x) = (1 - x) / x$,
$q(T_{\mathrm{H}_0}(a, b)) = q(a) + q(b)$. -/
lemma hamacherGen_hamacherProduct {a b : unitInterval} (ha : 0 < a) (hb : 0 < b) :
    (1 - (hamacherProduct a b : ℝ)) / (hamacherProduct a b : ℝ) =
      (1 - (a : ℝ)) / (a : ℝ) + (1 - (b : ℝ)) / (b : ℝ) :=
  hamacherGen_hamacherFun ha hb

/-- The product t-norm is weaker than the Hamacher product:
$T_{\mathrm{P}} \le T_{\mathrm{H}_0}$. -/
theorem product_le_hamacherProduct : product ≤ hamacherProduct := by
  intro a b
  rw [← Subtype.coe_le_coe, coe_product, coe_hamacherProduct_eq_div]
  by_cases hab : a = 0 ∧ b = 0
  · rcases hab with ⟨rfl, rfl⟩; simp
  · have hden : 0 < (a : ℝ) + (b : ℝ) - (a : ℝ) * (b : ℝ) := hamacherDenom_pos hab
    rw [le_div_iff₀ hden]
    have h : 0 ≤ (a : ℝ) * (b : ℝ) * (1 - (a : ℝ)) * (1 - (b : ℝ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg a.property.1 b.property.1) (sub_nonneg.mpr a.property.2))
        (sub_nonneg.mpr b.property.2)
    have hid : (a : ℝ) * (b : ℝ) - (a : ℝ) * (b : ℝ) *
        ((a : ℝ) + (b : ℝ) - (a : ℝ) * (b : ℝ)) =
        (a : ℝ) * (b : ℝ) * (1 - (a : ℝ)) * (1 - (b : ℝ)) := by ring
    linarith

/-- The Łukasiewicz t-norm is weaker than the Hamacher product:
$T_{\mathrm{L}} \le T_{\mathrm{H}_0}$. -/
theorem lukasiewicz_le_hamacherProduct : lukasiewicz ≤ hamacherProduct :=
  le_trans lukasiewicz_le_product product_le_hamacherProduct

/-- The Hamacher product is weaker than the Gödel t-norm: $T_{\mathrm{H}_0} \le T_{\mathrm{G}}$. -/
theorem hamacherProduct_le_godel : hamacherProduct ≤ godel :=
  le_godel hamacherProduct

/-- The Hamacher product is strictly stronger than the product t-norm:
$T_{\mathrm{H}_0} \not\le T_{\mathrm{P}}$, witnessed at $(1/2, 1/2)$. -/
theorem not_hamacherProduct_le_product : ¬ hamacherProduct ≤ product := by
  intro h
  have hval : (hamacherProduct halfUnitInterval halfUnitInterval : ℝ) ≤
      (product halfUnitInterval halfUnitInterval : ℝ) := h halfUnitInterval halfUnitInterval
  rw [coe_hamacherProduct_eq_div, coe_product, coe_halfUnitInterval] at hval
  norm_num at hval

end HamacherProduct

section SugenoWeber

/-- Factorization identity relating $(1 + pa)(1 + pb) - (1 + p)$ to the Sugeno--Weber numerator
$a + b - 1 + pab$. -/
lemma sugenoWeber_factor_identity (p a b : ℝ) :
    (1 + p * a) * (1 + p * b) - (1 + p) = p * (a + b - 1 + p * a * b) := by
  ring

/-- Symmetric cubic numerator governing associativity of the Sugeno--Weber t-norm. -/
lemma sugenoWeber_assoc_num (p a b c : ℝ) :
    (a + b - 1 + p * a * b) + (1 + p) * (c - 1) + p * c * (a + b - 1 + p * a * b) =
      a + b + c - 2 - p + p * (a * b + b * c + c * a) + p ^ 2 * a * b * c := by
  ring

private lemma one_add_mul_pos {p a : ℝ} (hp : -1 < p) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    0 < 1 + p * a := by
  by_cases ha : a = 1
  · subst ha; linarith
  · have h1 : 0 < 1 - a := sub_pos.mpr (lt_of_le_of_ne ha₁ ha)
    have h2 : 0 ≤ a * (1 + p) := mul_nonneg ha₀ (by linarith)
    linarith [show 1 + p * a = (1 - a) + a * (1 + p) by ring]

private lemma sugenoWeber_div_le_one {p a b : ℝ} (hp : -1 < p)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hb₁ : b ≤ 1) :
    (a + b - 1 + p * a * b) / (1 + p) ≤ 1 := by
  rw [div_le_one (by linarith)]
  have h1 : 0 ≤ (1 + p) * (1 - a) := mul_nonneg (by linarith) (sub_nonneg.mpr ha₁)
  have h2 : 0 ≤ (1 + p * a) * (1 - b) :=
    mul_nonneg (one_add_mul_pos hp ha₀ ha₁).le (sub_nonneg.mpr hb₁)
  linarith [show (1 + p) - (a + b - 1 + p * a * b) =
    (1 + p) * (1 - a) + (1 + p * a) * (1 - b) by ring]

private lemma sugenoWeber_div_le_right {p a b : ℝ} (hp : -1 < p)
    (ha₁ : a ≤ 1) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) :
    (a + b - 1 + p * a * b) / (1 + p) ≤ b := by
  rw [div_le_iff₀ (by linarith)]
  have h : 0 ≤ (1 - a) * (1 + p * b) :=
    mul_nonneg (sub_nonneg.mpr ha₁) (one_add_mul_pos hp hb₀ hb₁).le
  linarith [show b * (1 + p) - (a + b - 1 + p * a * b) = (1 - a) * (1 + p * b) by ring]

private noncomputable def sugenoWeberRaw (p a b : ℝ) : ℝ :=
  max 0 ((a + b - 1 + p * a * b) / (1 + p))

private lemma sugenoWeberRaw_mem_unitInterval {p a b : ℝ} (hp : -1 < p)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hb₁ : b ≤ 1) :
    sugenoWeberRaw p a b ∈ unitInterval :=
  ⟨le_max_left 0 _, max_le zero_le_one (sugenoWeber_div_le_one hp ha₀ ha₁ hb₁)⟩

private lemma sugenoWeberRaw_comm (p a b : ℝ) :
    sugenoWeberRaw p a b = sugenoWeberRaw p b a := by
  dsimp [sugenoWeberRaw]
  congr 2
  ring

private lemma sugenoWeberRaw_zero_left {p b : ℝ} (hp : -1 < p) (hb₁ : b ≤ 1) :
    sugenoWeberRaw p 0 b = 0 := by
  dsimp [sugenoWeberRaw]
  exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

private lemma sugenoWeberRaw_zero_right {p a : ℝ} (hp : -1 < p) (ha₁ : a ≤ 1) :
    sugenoWeberRaw p a 0 = 0 := by
  rw [sugenoWeberRaw_comm, sugenoWeberRaw_zero_left hp ha₁]

private lemma sugenoWeberRaw_le_right {p a b : ℝ} (hp : -1 < p)
    (ha₁ : a ≤ 1) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) :
    sugenoWeberRaw p a b ≤ b :=
  max_le hb₀ (sugenoWeber_div_le_right hp ha₁ hb₀ hb₁)

private lemma sugenoWeberRaw_le_left {p a b : ℝ} (hp : -1 < p)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hb₁ : b ≤ 1) :
    sugenoWeberRaw p a b ≤ a := by
  rw [sugenoWeberRaw_comm]
  exact sugenoWeberRaw_le_right hp hb₁ ha₀ ha₁

private lemma sugenoWeberRaw_mono {p a₁ a₂ b₁ b₂ : ℝ} (hp : -1 < p)
    (ha₁₀ : 0 ≤ a₁) (ha₂₁ : a₂ ≤ 1) (hb₁₀ : 0 ≤ b₁) (hb₁₁ : b₁ ≤ 1)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    sugenoWeberRaw p a₁ b₁ ≤ sugenoWeberRaw p a₂ b₂ := by
  dsimp [sugenoWeberRaw]
  refine max_le_max_left 0 (div_le_div_of_nonneg_right ?_ (by linarith))
  have h1 : 0 ≤ (a₂ - a₁) * (1 + p * b₁) :=
    mul_nonneg (sub_nonneg.mpr ha) (one_add_mul_pos hp hb₁₀ hb₁₁).le
  have h2 : 0 ≤ (b₂ - b₁) * (1 + p * a₂) :=
    mul_nonneg (sub_nonneg.mpr hb) (one_add_mul_pos hp (le_trans ha₁₀ ha) ha₂₁).le
  linarith [show (a₂ + b₂ - 1 + p * a₂ * b₂) - (a₁ + b₁ - 1 + p * a₁ * b₁) =
    (a₂ - a₁) * (1 + p * b₁) + (b₂ - b₁) * (1 + p * a₂) by ring]

private lemma sugenoWeberRaw_assoc {p a b c : ℝ} (hp : -1 < p)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    sugenoWeberRaw p (sugenoWeberRaw p a b) c = sugenoWeberRaw p a (sugenoWeberRaw p b c) := by
  have hp_pos : 0 < 1 + p := by linarith
  have hp_ne : 1 + p ≠ 0 := hp_pos.ne'
  by_cases hab : (a + b - 1 + p * a * b) / (1 + p) < 0
  · have hab0 : sugenoWeberRaw p a b = 0 := max_eq_left hab.le
    have hbc_le : sugenoWeberRaw p b c ≤ b := sugenoWeberRaw_le_left hp hb₀ hb₁ hc₁
    have hbc_mem := sugenoWeberRaw_mem_unitInterval hp hb₀ hb₁ hc₁
    have hrhs_le : sugenoWeberRaw p a (sugenoWeberRaw p b c) ≤ sugenoWeberRaw p a b :=
      sugenoWeberRaw_mono hp ha₀ ha₁ hbc_mem.1 hbc_mem.2 le_rfl hbc_le
    rw [hab0, sugenoWeberRaw_zero_left hp hc₁]
    exact (le_antisymm (hrhs_le.trans hab0.le) (le_max_left 0 _)).symm
  · by_cases hbc : (b + c - 1 + p * b * c) / (1 + p) < 0
    · have hbc0 : sugenoWeberRaw p b c = 0 := max_eq_left hbc.le
      have hab_le : sugenoWeberRaw p a b ≤ b := sugenoWeberRaw_le_right hp ha₁ hb₀ hb₁
      have hab_mem := sugenoWeberRaw_mem_unitInterval hp ha₀ ha₁ hb₁
      have hlhs_le : sugenoWeberRaw p (sugenoWeberRaw p a b) c ≤ sugenoWeberRaw p b c := by
        rw [sugenoWeberRaw_comm p _ c, sugenoWeberRaw_comm p b c]
        exact sugenoWeberRaw_mono hp hc₀ hc₁ hab_mem.1 hab_mem.2 le_rfl hab_le
      rw [hbc0, sugenoWeberRaw_zero_right hp ha₁]
      exact le_antisymm (hlhs_le.trans hbc0.le) (le_max_left 0 _)
    · push Not at hab hbc
      have hab_eq : sugenoWeberRaw p a b = (a + b - 1 + p * a * b) / (1 + p) := max_eq_right hab
      have hbc_eq : sugenoWeberRaw p b c = (b + c - 1 + p * b * c) / (1 + p) := max_eq_right hbc
      change max 0 ((sugenoWeberRaw p a b + c - 1 + p * sugenoWeberRaw p a b * c) / (1 + p)) =
        max 0 ((a + sugenoWeberRaw p b c - 1 + p * a * sugenoWeberRaw p b c) / (1 + p))
      rw [hab_eq, hbc_eq]
      congr 1
      have hlhs : ((a + b - 1 + p * a * b) / (1 + p) + c - 1 +
          p * ((a + b - 1 + p * a * b) / (1 + p)) * c) / (1 + p) =
          (a + b + c - 2 - p + p * (a * b + b * c + c * a) + p ^ 2 * a * b * c) /
            (1 + p) ^ 2 := by
        have hnum := sugenoWeber_assoc_num p a b c
        field_simp
        linarith
      have hrhs : (a + (b + c - 1 + p * b * c) / (1 + p) - 1 +
          p * a * ((b + c - 1 + p * b * c) / (1 + p))) / (1 + p) =
          (c + b + a - 2 - p + p * (c * b + b * a + a * c) + p ^ 2 * c * b * a) /
            (1 + p) ^ 2 := by
        have hnum := sugenoWeber_assoc_num p c b a
        field_simp
        linarith
      rw [hlhs, hrhs]
      congr 1
      ring

/-- The Sugeno--Weber t-norm $T_p^{\mathrm{SW}}(a, b) = \max\left\{0, \frac{a + b - 1 + pab}{1 + p}
\right\}$ on $[0, 1]$ for $p > -1$. -/
noncomputable def sugenoWeber (p : ℝ) (hp : -1 < p) : TNorm where
  toFun a b :=
    ⟨max 0 (((a : ℝ) + (b : ℝ) - 1 + p * (a : ℝ) * (b : ℝ)) / (1 + p)),
      le_max_left 0 _,
      max_le zero_le_one
        (by exact sugenoWeber_div_le_one hp a.property.1 a.property.2 b.property.2)⟩
  assoc' a b c := by
    exact Subtype.ext
      (sugenoWeberRaw_assoc hp a.property.1 a.property.2 b.property.1 b.property.2
        c.property.1 c.property.2)
  comm' a b := by exact Subtype.ext (sugenoWeberRaw_comm p a b)
  mono' a₁ a₂ b₁ _ ha hb := by
    exact sugenoWeberRaw_mono hp a₁.property.1 a₂.property.2 b₁.property.1 b₁.property.2 ha hb
  one_left' a := by
    apply Subtype.ext
    dsimp
    have h : (1 + (a : ℝ) - 1 + p * 1 * (a : ℝ)) / (1 + p) = (a : ℝ) := by
      have hp_ne : 1 + p ≠ 0 := by linarith
      field_simp
      ring
    rw [h, max_eq_right a.property.1]

/-- Real-valued formula for the Sugeno--Weber t-norm $T_p^{\mathrm{SW}}$. -/
@[simp, grind =]
lemma coe_sugenoWeber (p : ℝ) (hp : -1 < p) (a b : unitInterval) :
    (sugenoWeber p hp a b : ℝ) =
      max 0 (((a : ℝ) + (b : ℝ) - 1 + p * (a : ℝ) * (b : ℝ)) / (1 + p)) := rfl

/-- At $p = 0$, the Sugeno--Weber t-norm coincides with the Łukasiewicz t-norm
$T_{\mathrm{L}}$. -/
@[simp, grind =]
lemma sugenoWeber_zero (hp : -1 < (0 : ℝ) := by norm_num) :
    sugenoWeber 0 hp = lukasiewicz := by
  ext a b
  simp [coe_sugenoWeber, coe_lukasiewicz]

/-- For every $p > -1$, the Sugeno--Weber t-norm $T_p^{\mathrm{SW}}$ is jointly continuous on
$[0, 1]^2$. -/
lemma continuous_sugenoWeber (p : ℝ) (hp : -1 < p) :
    Continuous (fun q : unitInterval × unitInterval ↦ sugenoWeber p hp q.1 q.2) := by
  refine Continuous.subtype_mk ?_ _
  have ha : Continuous (fun q : unitInterval × unitInterval ↦ (q.1 : ℝ)) :=
    continuous_fst.subtypeVal
  have hb : Continuous (fun q : unitInterval × unitInterval ↦ (q.2 : ℝ)) :=
    continuous_snd.subtypeVal
  exact continuous_const.max
    ((((ha.add hb).sub continuous_const).add ((continuous_const.mul ha).mul hb)).div_const
      (1 + p))

/-- The Sugeno--Weber family is monotone in its parameter $p \in (-1, \infty)$:
$p_1 \le p_2 \implies T_{p_1}^{\mathrm{SW}} \le T_{p_2}^{\mathrm{SW}}$. -/
theorem sugenoWeber_mono_param {p₁ p₂ : ℝ} (hp₁ : -1 < p₁) (hp₁₂ : p₁ ≤ p₂) :
    sugenoWeber p₁ hp₁ ≤ sugenoWeber p₂ (lt_of_lt_of_le hp₁ hp₁₂) := by
  intro a b
  rw [← Subtype.coe_le_coe, coe_sugenoWeber, coe_sugenoWeber]
  refine max_le_max_left 0 ?_
  have hp₂ : -1 < p₂ := lt_of_lt_of_le hp₁ hp₁₂
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have h : 0 ≤ (p₂ - p₁) * (1 - (a : ℝ)) * (1 - (b : ℝ)) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hp₁₂) (sub_nonneg.mpr a.property.2))
      (sub_nonneg.mpr b.property.2)
  linarith [show ((a : ℝ) + (b : ℝ) - 1 + p₂ * (a : ℝ) * (b : ℝ)) * (1 + p₁) -
      ((a : ℝ) + (b : ℝ) - 1 + p₁ * (a : ℝ) * (b : ℝ)) * (1 + p₂) =
      (p₂ - p₁) * (1 - (a : ℝ)) * (1 - (b : ℝ)) by ring]

/-- Every Sugeno--Weber t-norm $T_p^{\mathrm{SW}}$ ($p > -1$) is weaker than the product t-norm:
$T_p^{\mathrm{SW}} \le T_{\mathrm{P}}$. -/
theorem sugenoWeber_le_product (p : ℝ) (hp : -1 < p) : sugenoWeber p hp ≤ product := by
  intro a b
  rw [← Subtype.coe_le_coe, coe_sugenoWeber, coe_product]
  refine max_le (mul_nonneg a.property.1 b.property.1) ?_
  rw [div_le_iff₀ (by linarith)]
  have h : 0 ≤ (1 - (a : ℝ)) * (1 - (b : ℝ)) :=
    mul_nonneg (sub_nonneg.mpr a.property.2) (sub_nonneg.mpr b.property.2)
  linarith [show (a : ℝ) * (b : ℝ) * (1 + p) - ((a : ℝ) + (b : ℝ) - 1 + p * (a : ℝ) * (b : ℝ)) =
    (1 - (a : ℝ)) * (1 - (b : ℝ)) by ring]

/-- For $p \ge 0$, the Sugeno--Weber t-norm strengthens the Łukasiewicz t-norm:
$T_{\mathrm{L}} \le T_p^{\mathrm{SW}}$. -/
theorem lukasiewicz_le_sugenoWeber {p : ℝ} (hp : 0 ≤ p) :
    lukasiewicz ≤ sugenoWeber p (by linarith) := by
  rw [← sugenoWeber_zero]
  exact sugenoWeber_mono_param (by norm_num) hp

/-- For $-1 < p \le 0$, the Sugeno--Weber t-norm is weaker than the Łukasiewicz t-norm:
$T_p^{\mathrm{SW}} \le T_{\mathrm{L}}$. -/
theorem sugenoWeber_le_lukasiewicz {p : ℝ} (hp₁ : -1 < p) (hp₀ : p ≤ 0) :
    sugenoWeber p hp₁ ≤ lukasiewicz := by
  rw [← sugenoWeber_zero]
  exact sugenoWeber_mono_param hp₁ hp₀

/-- Every Sugeno--Weber t-norm $T_p^{\mathrm{SW}}$ ($p > -1$) strengthens the drastic t-norm:
$T_{\mathrm{D}} \le T_p^{\mathrm{SW}}$. -/
theorem drastic_le_sugenoWeber (p : ℝ) (hp : -1 < p) : drastic ≤ sugenoWeber p hp :=
  drastic_le (sugenoWeber p hp)

/-- The extended Sugeno--Weber family $T_p^{\mathrm{SW}}$ for $p \in [-1, \infty]$ (`WithTop ℝ`),
matching $T_{\mathrm{D}}$ at $p = -1$, $T_p^{\mathrm{SW}}$ for finite $p > -1$, and
$T_{\mathrm{P}}$ at $p = \infty$. -/
noncomputable def sugenoWeberExt (p : WithTop ℝ) (hp : (-1 : ℝ) ≤ p) : TNorm :=
  if htop : p = ⊤ then product
  else if hneg : p = (-1 : ℝ) then drastic
  else sugenoWeber (p.untop htop)
    (lt_of_le_of_ne
      (WithTop.coe_le_coe.mp (by simpa [WithTop.coe_untop p htop] using hp))
      (fun h ↦ hneg (by rw [← WithTop.coe_untop p htop, h])))

/-- At $p = -1$, the extended Sugeno--Weber t-norm equals the drastic t-norm $T_{\mathrm{D}}$. -/
@[simp, grind =]
lemma sugenoWeberExt_neg_one (hp : (-1 : ℝ) ≤ (-1 : WithTop ℝ) := le_rfl) :
    sugenoWeberExt (-1 : WithTop ℝ) hp = drastic := by
  dsimp [sugenoWeberExt]
  exact dite_eq_left rfl

/-- For finite $p > -1$, `sugenoWeberExt` agrees with `sugenoWeber p`. -/
@[simp, grind =]
lemma sugenoWeberExt_coe {p : ℝ} (hp : -1 < p)
    (hp' : (-1 : ℝ) ≤ (p : WithTop ℝ) := WithTop.coe_le_coe.mpr hp.le) :
    sugenoWeberExt p hp' = sugenoWeber p hp := by
  dsimp [sugenoWeberExt]
  exact dite_eq_right (mt WithTop.coe_eq_coe.mp hp.ne')

/-- At $p = \infty$, the extended Sugeno--Weber t-norm equals the product t-norm
$T_{\mathrm{P}}$. -/
@[simp, grind =]
lemma sugenoWeberExt_top (hp : (-1 : ℝ) ≤ (⊤ : WithTop ℝ) := le_top) :
    sugenoWeberExt ⊤ hp = product :=
  rfl

/-- At $p = 0$, the extended Sugeno--Weber t-norm equals the Łukasiewicz t-norm
$T_{\mathrm{L}}$. -/
@[simp, grind =]
lemma sugenoWeberExt_zero (hp : (-1 : ℝ) ≤ (0 : WithTop ℝ) := by norm_num) :
    sugenoWeberExt (0 : WithTop ℝ) hp = lukasiewicz := by
  have h0 : (0 : WithTop ℝ) = ((0 : ℝ) : WithTop ℝ) := WithTop.coe_zero.symm
  have h1 : (-1 : ℝ) < 0 := by norm_num
  have h : sugenoWeberExt ((0 : ℝ) : WithTop ℝ) (WithTop.coe_le_coe.mpr h1.le) =
      sugenoWeber 0 h1 := sugenoWeberExt_coe h1
  simpa [← h0] using h

/-- For any $p \in \mathrm{WithTop}\,\mathbb{R}$ with $-1 < p$ and $p \neq \infty$,
`sugenoWeberExt p` reduces to `sugenoWeber p.untop`. -/
lemma sugenoWeberExt_of_gt_of_ne_top {p : WithTop ℝ} (hp₁ : (-1 : ℝ) < p) (hp₂ : p ≠ ⊤) :
    sugenoWeberExt p hp₁.le =
      sugenoWeber (p.untop hp₂) (WithTop.coe_lt_coe.mp (by simpa using hp₁)) := by
  lift p to ℝ using hp₂
  exact sugenoWeberExt_coe (WithTop.coe_lt_coe.mp hp₁)

/-- Every member of the extended Sugeno--Weber family strengthens the drastic t-norm:
$T_{\mathrm{D}} \le T_p^{\mathrm{SW}}$ for all $p \in [-1, \infty]$. -/
theorem drastic_le_sugenoWeberExt (p : WithTop ℝ) (hp : (-1 : ℝ) ≤ p) :
    drastic ≤ sugenoWeberExt p hp :=
  drastic_le (sugenoWeberExt p hp)

/-- Every member of the extended Sugeno--Weber family is weaker than the product t-norm:
$T_p^{\mathrm{SW}} \le T_{\mathrm{P}}$ for all $p \in [-1, \infty]$. -/
theorem sugenoWeberExt_le_product (p : WithTop ℝ) (hp : (-1 : ℝ) ≤ p) :
    sugenoWeberExt p hp ≤ product := by
  induction p with
  | top => exact le_rfl
  | coe r =>
    by_cases hr : r = -1
    · subst hr
      simp only [WithTop.LinearOrderedAddCommGroup.coe_neg, WithTop.coe_one, sugenoWeberExt_neg_one]
      exact drastic_le product
    · have hr' : -1 < r := lt_of_le_of_ne (WithTop.coe_le_coe.mp hp) (Ne.symm hr)
      rw [sugenoWeberExt_coe hr']
      exact sugenoWeber_le_product r hr'

/-- The extended Sugeno--Weber family is monotone in $p \in [-1, \infty]$:
$p_1 \le p_2 \implies T_{p_1}^{\mathrm{SW}} \le T_{p_2}^{\mathrm{SW}}$. -/
theorem sugenoWeberExt_mono {p₁ p₂ : WithTop ℝ} (hp₁ : (-1 : ℝ) ≤ p₁) (hp₁₂ : p₁ ≤ p₂) :
    sugenoWeberExt p₁ hp₁ ≤ sugenoWeberExt p₂ (le_trans hp₁ hp₁₂) := by
  induction p₂ with
  | top => exact sugenoWeberExt_le_product p₁ hp₁
  | coe r₂ =>
    induction p₁ with
    | top => exact absurd hp₁₂ (not_le_of_gt (WithTop.coe_lt_top r₂))
    | coe r₁ =>
      by_cases hr₁ : r₁ = -1
      · subst hr₁
        simp only [WithTop.LinearOrderedAddCommGroup.coe_neg, WithTop.coe_one,
          sugenoWeberExt_neg_one]
        exact drastic_le_sugenoWeberExt _ _
      · have hr₁_gt : -1 < r₁ := lt_of_le_of_ne (WithTop.coe_le_coe.mp hp₁) (Ne.symm hr₁)
        have hr₁₂ : r₁ ≤ r₂ := WithTop.coe_le_coe.mp hp₁₂
        have hr₂_gt : -1 < r₂ := lt_of_lt_of_le hr₁_gt hr₁₂
        rw [sugenoWeberExt_coe hr₁_gt, sugenoWeberExt_coe hr₂_gt]
        exact sugenoWeber_mono_param hr₁_gt hr₁₂

end SugenoWeber

section AczelAlsina

private lemma abs_log_eq_neg_log {x : ℝ} (hx₀ : 0 < x) (hx₁ : x ≤ 1) :
    |Real.log x| = -Real.log x :=
  abs_of_nonpos (Real.log_nonpos hx₀.le hx₁)

private lemma aczelAlsina_exp_mem_unitInterval {p : ℝ} (a b : ℝ) :
    Real.exp (-((|Real.log a| ^ p + |Real.log b| ^ p) ^ (1 / p))) ∈ unitInterval := by
  refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
  exact neg_nonpos.mpr (Real.rpow_nonneg
    (add_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (abs_nonneg _) p))
    (1 / p))

private noncomputable def aczelAlsinaFun (p : ℝ) (a b : unitInterval) : unitInterval := by
  classical
  exact if a = 0 ∨ b = 0 then 0
    else ⟨Real.exp (-((|Real.log (a : ℝ)| ^ p + |Real.log (b : ℝ)| ^ p) ^ (1 / p))),
      aczelAlsina_exp_mem_unitInterval a b⟩

private lemma coe_aczelAlsinaFun (p : ℝ) (a b : unitInterval) :
    (aczelAlsinaFun p a b : ℝ) = if a = 0 ∨ b = 0 then 0
      else Real.exp (-((|Real.log (a : ℝ)| ^ p + |Real.log (b : ℝ)| ^ p) ^ (1 / p))) := by
  classical dsimp [aczelAlsinaFun]; split_ifs <;> rfl

private lemma coe_aczelAlsinaFun_of_ne {p : ℝ} {a b : unitInterval} (ha : a ≠ 0) (hb : b ≠ 0) :
    (aczelAlsinaFun p a b : ℝ) =
      Real.exp (-((|Real.log (a : ℝ)| ^ p + |Real.log (b : ℝ)| ^ p) ^ (1 / p))) := by
  rw [coe_aczelAlsinaFun, ite_eq_right]
  intro h; exact absurd h (not_or.mpr ⟨ha, hb⟩)

private lemma aczelAlsinaFun_comm (p : ℝ) (a b : unitInterval) :
    aczelAlsinaFun p a b = aczelAlsinaFun p b a := by
  apply Subtype.ext
  rw [coe_aczelAlsinaFun, coe_aczelAlsinaFun]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rw [add_comm]

private lemma aczelAlsinaFun_zero_left (p : ℝ) (a : unitInterval) :
    aczelAlsinaFun p 0 a = 0 := by
  apply Subtype.ext
  rw [coe_aczelAlsinaFun]
  split_ifs with h
  · rfl
  · exact absurd (Or.inl rfl) h

private lemma aczelAlsinaFun_zero_right (p : ℝ) (a : unitInterval) :
    aczelAlsinaFun p a 0 = 0 := by
  rw [aczelAlsinaFun_comm, aczelAlsinaFun_zero_left]

private lemma aczelAlsinaFun_one_left {p : ℝ} (hp : 0 < p) (a : unitInterval) :
    aczelAlsinaFun p 1 a = a := by
  by_cases ha : a = 0
  · subst ha; exact aczelAlsinaFun_zero_right p 1
  · apply Subtype.ext
    rw [coe_aczelAlsinaFun_of_ne one_ne_zero ha]
    have ha_pos : (0 : ℝ) < a := lt_of_le_of_ne a.property.1 (fun h ↦ ha (Subtype.ext h.symm))
    change Real.exp (-((|Real.log 1| ^ p + |Real.log (a : ℝ)| ^ p) ^ (1 / p))) = (a : ℝ)
    rw [Real.log_one, abs_zero, Real.zero_rpow hp.ne', zero_add,
      ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one,
      abs_log_eq_neg_log ha_pos a.property.2, neg_neg, Real.exp_log ha_pos]

private lemma aczelAlsinaFun_pos_iff (p : ℝ) (a b : unitInterval) :
    0 < aczelAlsinaFun p a b ↔ 0 < a ∧ 0 < b := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨ha, hb⟩ ↦ ?_⟩
  · by_contra ha0
    have ha' : a = 0 := le_antisymm (not_lt.mp ha0) nonneg'
    rw [ha', aczelAlsinaFun_zero_left] at h
    exact lt_irrefl 0 h
  · by_contra hb0
    have hb' : b = 0 := le_antisymm (not_lt.mp hb0) nonneg'
    rw [hb', aczelAlsinaFun_zero_right] at h
    exact lt_irrefl 0 h
  · have ha' : a ≠ 0 := fun h ↦ lt_irrefl 0 (h ▸ ha)
    have hb' : b ≠ 0 := fun h ↦ lt_irrefl 0 (h ▸ hb)
    rw [← Subtype.coe_lt_coe, coe_aczelAlsinaFun_of_ne ha' hb']
    exact Real.exp_pos _

private noncomputable def aczelAlsinaGen (p x : ℝ) : ℝ := (-Real.log x) ^ p

private lemma aczelAlsinaGen_injOn {p : ℝ} (hp : 0 < p) :
    Set.InjOn (aczelAlsinaGen p) (Set.Ioc 0 1) := by
  intro x hx y hy hxy
  change (-Real.log x) ^ p = (-Real.log y) ^ p at hxy
  have hx_nonneg : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2)
  have hy_nonneg : 0 ≤ -Real.log y := neg_nonneg.mpr (Real.log_nonpos hy.1.le hy.2)
  have hpow := congrArg (fun t : ℝ ↦ t ^ (1 / p)) hxy
  rw [← Real.rpow_mul hx_nonneg, mul_one_div_cancel hp.ne', Real.rpow_one,
    ← Real.rpow_mul hy_nonneg, mul_one_div_cancel hp.ne', Real.rpow_one] at hpow
  have hlog : Real.log x = Real.log y := neg_inj.mp hpow
  rw [← Real.exp_log hx.1, ← Real.exp_log hy.1, hlog]

private lemma aczelAlsinaGen_aczelAlsinaFun {p : ℝ} (hp : 0 < p) {a b : unitInterval}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    aczelAlsinaGen p (aczelAlsinaFun p a b : ℝ) =
      aczelAlsinaGen p (a : ℝ) + aczelAlsinaGen p (b : ℝ) := by
  have ha_pos : (0 : ℝ) < a := lt_of_le_of_ne a.property.1 (fun h ↦ ha (Subtype.ext h.symm))
  have hb_pos : (0 : ℝ) < b := lt_of_le_of_ne b.property.1 (fun h ↦ hb (Subtype.ext h.symm))
  rw [coe_aczelAlsinaFun_of_ne ha hb]
  change
    (-Real.log (Real.exp (-((|Real.log (a : ℝ)| ^ p + |Real.log (b : ℝ)| ^ p) ^ (1 / p))))) ^ p =
      (-Real.log (a : ℝ)) ^ p + (-Real.log (b : ℝ)) ^ p
  rw [Real.log_exp, neg_neg, ← Real.rpow_mul (add_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
      (Real.rpow_nonneg (abs_nonneg _) p)),
    one_div_mul_cancel hp.ne', Real.rpow_one,
    abs_log_eq_neg_log ha_pos a.property.2, abs_log_eq_neg_log hb_pos b.property.2]

private lemma aczelAlsinaFun_mono {p : ℝ} (hp : 0 < p) {a₁ a₂ b₁ b₂ : unitInterval}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    aczelAlsinaFun p a₁ b₁ ≤ aczelAlsinaFun p a₂ b₂ := by
  by_cases ha₁ : a₁ = 0
  · rw [ha₁, aczelAlsinaFun_zero_left]; exact nonneg'
  · by_cases hb₁ : b₁ = 0
    · rw [hb₁, aczelAlsinaFun_zero_right]; exact nonneg'
    · have ha₁_pos : 0 < a₁ := lt_of_le_of_ne nonneg' (Ne.symm ha₁)
      have hb₁_pos : 0 < b₁ := lt_of_le_of_ne nonneg' (Ne.symm hb₁)
      have ha₂_pos : 0 < a₂ := lt_of_lt_of_le ha₁_pos ha
      have hb₂_pos : 0 < b₂ := lt_of_lt_of_le hb₁_pos hb
      have ha₂ : a₂ ≠ 0 := ha₂_pos.ne'
      have hb₂ : b₂ ≠ 0 := hb₂_pos.ne'
      rw [← Subtype.coe_le_coe, coe_aczelAlsinaFun_of_ne ha₁ hb₁,
        coe_aczelAlsinaFun_of_ne ha₂ hb₂]
      refine Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow
        (add_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (abs_nonneg _) p))
        (add_le_add ?_ ?_) (one_div_nonneg.mpr hp.le)))
      · refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp.le
        rw [abs_log_eq_neg_log ha₂_pos a₂.property.2, abs_log_eq_neg_log ha₁_pos a₁.property.2]
        exact neg_le_neg (Real.log_le_log ha₁_pos ha)
      · refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp.le
        rw [abs_log_eq_neg_log hb₂_pos b₂.property.2, abs_log_eq_neg_log hb₁_pos b₁.property.2]
        exact neg_le_neg (Real.log_le_log hb₁_pos hb)

private lemma aczelAlsinaFun_assoc {p : ℝ} (hp : 0 < p) (a b c : unitInterval) :
    aczelAlsinaFun p (aczelAlsinaFun p a b) c = aczelAlsinaFun p a (aczelAlsinaFun p b c) := by
  by_cases ha : a = 0
  · rw [ha, aczelAlsinaFun_zero_left, aczelAlsinaFun_zero_left, aczelAlsinaFun_zero_left]
  · by_cases hb : b = 0
    · rw [hb, aczelAlsinaFun_zero_right, aczelAlsinaFun_zero_left, aczelAlsinaFun_zero_right]
    · by_cases hc : c = 0
      · rw [hc, aczelAlsinaFun_zero_right, aczelAlsinaFun_zero_right, aczelAlsinaFun_zero_right]
      · have ha_pos : 0 < a := lt_of_le_of_ne nonneg' (Ne.symm ha)
        have hb_pos : 0 < b := lt_of_le_of_ne nonneg' (Ne.symm hb)
        have hc_pos : 0 < c := lt_of_le_of_ne nonneg' (Ne.symm hc)
        have hab_pos : 0 < aczelAlsinaFun p a b :=
          (aczelAlsinaFun_pos_iff p a b).mpr ⟨ha_pos, hb_pos⟩
        have hbc_pos : 0 < aczelAlsinaFun p b c :=
          (aczelAlsinaFun_pos_iff p b c).mpr ⟨hb_pos, hc_pos⟩
        have hab : aczelAlsinaFun p a b ≠ 0 := hab_pos.ne'
        have hbc : aczelAlsinaFun p b c ≠ 0 := hbc_pos.ne'
        have hlhs_pos : (0 : ℝ) < aczelAlsinaFun p (aczelAlsinaFun p a b) c :=
          (aczelAlsinaFun_pos_iff p (aczelAlsinaFun p a b) c).mpr ⟨hab_pos, hc_pos⟩
        have hrhs_pos : (0 : ℝ) < aczelAlsinaFun p a (aczelAlsinaFun p b c) :=
          (aczelAlsinaFun_pos_iff p a (aczelAlsinaFun p b c)).mpr ⟨ha_pos, hbc_pos⟩
        have hgen : aczelAlsinaGen p (aczelAlsinaFun p (aczelAlsinaFun p a b) c : ℝ) =
            aczelAlsinaGen p (aczelAlsinaFun p a (aczelAlsinaFun p b c) : ℝ) := by
          rw [aczelAlsinaGen_aczelAlsinaFun hp hab hc, aczelAlsinaGen_aczelAlsinaFun hp ha hb,
            aczelAlsinaGen_aczelAlsinaFun hp ha hbc, aczelAlsinaGen_aczelAlsinaFun hp hb hc,
            add_assoc]
        exact Subtype.ext (aczelAlsinaGen_injOn hp
          ⟨hlhs_pos, (aczelAlsinaFun p (aczelAlsinaFun p a b) c).property.2⟩
          ⟨hrhs_pos, (aczelAlsinaFun p a (aczelAlsinaFun p b c)).property.2⟩ hgen)

/-- The Acz\'el--Alsina t-norm $T_p^{\mathrm{AA}}$ on $[0, 1]$ for $p > 0$, defined as $0$ when
$a = 0 \lor b = 0$ and $\exp(-(|\log a|^p + |\log b|^p)^{1/p})$ otherwise. -/
noncomputable def aczelAlsina (p : ℝ) (hp : 0 < p) : TNorm where
  toFun a b := by
    classical
    exact if a = 0 ∨ b = 0 then 0
      else ⟨Real.exp (-((|Real.log (a : ℝ)| ^ p + |Real.log (b : ℝ)| ^ p) ^ (1 / p))),
        by exact aczelAlsina_exp_mem_unitInterval a b⟩
  assoc' a b c := by exact aczelAlsinaFun_assoc hp a b c
  comm' a b := by exact aczelAlsinaFun_comm p a b
  mono' _ _ _ _ ha hb := by exact aczelAlsinaFun_mono hp ha hb
  one_left' a := by exact aczelAlsinaFun_one_left hp a

/-- Real-valued piecewise formula for the Acz\'el--Alsina t-norm $T_p^{\mathrm{AA}}$. -/
@[simp, grind =]
lemma coe_aczelAlsina (p : ℝ) (hp : 0 < p) (a b : unitInterval) [Decidable (a = 0 ∨ b = 0)] :
    (aczelAlsina p hp a b : ℝ) = if a = 0 ∨ b = 0 then 0
      else Real.exp (-((|Real.log (a : ℝ)| ^ p + |Real.log (b : ℝ)| ^ p) ^ (1 / p))) := by
  rw [← toFun_eq_coe]; dsimp [aczelAlsina]; split_ifs <;> rfl

/-- Real-valued formula for the Acz\'el--Alsina t-norm on $(0, 1]^2$. -/
lemma coe_aczelAlsina_of_ne_zero {p : ℝ} (hp : 0 < p) {a b : unitInterval}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (aczelAlsina p hp a b : ℝ) =
      Real.exp (-((|Real.log (a : ℝ)| ^ p + |Real.log (b : ℝ)| ^ p) ^ (1 / p))) :=
  coe_aczelAlsinaFun_of_ne ha hb

/-- The Acz\'el--Alsina t-norm $T_p^{\mathrm{AA}}(a, b)$ vanishes iff $a = 0$ or $b = 0$. -/
@[simp]
lemma aczelAlsina_eq_zero_iff (p : ℝ) (hp : 0 < p) (a b : unitInterval) :
    aczelAlsina p hp a b = 0 ↔ a = 0 ∨ b = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hne
    rcases not_or.mp hne with ⟨ha, hb⟩
    have ha_pos : 0 < a := lt_of_le_of_ne nonneg' (Ne.symm ha)
    have hb_pos : 0 < b := lt_of_le_of_ne nonneg' (Ne.symm hb)
    have hpos : 0 < aczelAlsina p hp a b :=
      (aczelAlsinaFun_pos_iff p a b).mpr ⟨ha_pos, hb_pos⟩
    rw [h] at hpos
    exact lt_irrefl 0 hpos
  · rintro (rfl | rfl)
    · exact (aczelAlsina p hp).zero_left b
    · exact (aczelAlsina p hp).zero_right a

/-- Additive generator identity for the Acz\'el--Alsina t-norm on $(0, 1]$: for
$\varphi_p(x) = (-\log x)^p$, $\varphi_p(T_p^{\mathrm{AA}}(a, b)) = \varphi_p(a) + \varphi_p(b)$. -/
lemma aczelAlsinaGen_aczelAlsina {p : ℝ} (hp : 0 < p) {a b : unitInterval}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (-Real.log (aczelAlsina p hp a b : ℝ)) ^ p =
      (-Real.log (a : ℝ)) ^ p + (-Real.log (b : ℝ)) ^ p :=
  aczelAlsinaGen_aczelAlsinaFun hp ha hb

/-- At $p = 1$, the Acz\'el--Alsina t-norm coincides with the product t-norm
$T_{\mathrm{P}}$. -/
@[simp, grind =]
lemma aczelAlsina_one (hp : 0 < (1 : ℝ) := zero_lt_one) :
    aczelAlsina 1 hp = product := by
  ext a b
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · have ha_pos : (0 : ℝ) < a := lt_of_le_of_ne a.property.1 (fun h ↦ ha (Subtype.ext h.symm))
      have hb_pos : (0 : ℝ) < b := lt_of_le_of_ne b.property.1 (fun h ↦ hb (Subtype.ext h.symm))
      rw [coe_aczelAlsina_of_ne_zero hp ha hb, coe_product, div_one, Real.rpow_one,
        Real.rpow_one, Real.rpow_one, abs_log_eq_neg_log ha_pos a.property.2,
        abs_log_eq_neg_log hb_pos b.property.2,
        show -(-Real.log (a : ℝ) + -Real.log (b : ℝ)) =
          Real.log ((a : ℝ) * (b : ℝ)) by rw [Real.log_mul ha_pos.ne' hb_pos.ne']; ring,
        Real.exp_log (mul_pos ha_pos hb_pos)]

private lemma rpow_le_rpow_of_exponent_ge_of_nonneg {x p₁ p₂ : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1)
    (hp₁ : 0 < p₁) (hp₁₂ : p₁ ≤ p₂) : x ^ p₂ ≤ x ^ p₁ := by
  by_cases hx : x = 0
  · rw [hx, Real.zero_rpow (lt_of_lt_of_le hp₁ hp₁₂).ne', Real.zero_rpow hp₁.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hx₀ (Ne.symm hx)) hx₁ hp₁₂

private lemma lp_norm_two_anti {u v p₁ p₂ : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp₁ : 0 < p₁) (hp₁₂ : p₁ ≤ p₂) :
    (u ^ p₂ + v ^ p₂) ^ (1 / p₂) ≤ (u ^ p₁ + v ^ p₁) ^ (1 / p₁) := by
  have hp₂ : 0 < p₂ := lt_of_lt_of_le hp₁ hp₁₂
  set s := (u ^ p₁ + v ^ p₁) ^ (1 / p₁)
  have hs_nonneg : 0 ≤ s :=
    Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg hu p₁) (Real.rpow_nonneg hv p₁)) (1 / p₁)
  have hs_pow : s ^ p₁ = u ^ p₁ + v ^ p₁ := by
    dsimp [s]
    rw [← Real.rpow_mul (add_nonneg (Real.rpow_nonneg hu p₁) (Real.rpow_nonneg hv p₁)),
      one_div_mul_cancel hp₁.ne', Real.rpow_one]
  by_cases hs0 : s = 0
  · have hsum0 : u ^ p₁ + v ^ p₁ = 0 := by rw [← hs_pow, hs0, Real.zero_rpow hp₁.ne']
    have hu0 : u = 0 := (Real.rpow_eq_zero hu hp₁.ne').mp
      (le_antisymm (by linarith [Real.rpow_nonneg hv p₁]) (Real.rpow_nonneg hu p₁))
    have hv0 : v = 0 := (Real.rpow_eq_zero hv hp₁.ne').mp
      (le_antisymm (by linarith [Real.rpow_nonneg hu p₁]) (Real.rpow_nonneg hv p₁))
    rw [hs0, hu0, hv0, Real.zero_rpow hp₂.ne', add_zero, Real.zero_rpow (one_div_pos.mpr hp₂).ne']
  · have hs_pos : 0 < s := lt_of_le_of_ne hs_nonneg (Ne.symm hs0)
    have hsp₂_pos : 0 < s ^ p₂ := Real.rpow_pos_of_pos hs_pos p₂
    have hu_div_le : u / s ≤ 1 := by
      have h1 : (u / s) ^ p₁ ≤ 1 := by
        rw [Real.div_rpow hu hs_pos.le, div_le_one (Real.rpow_pos_of_pos hs_pos p₁), hs_pow]
        linarith [Real.rpow_nonneg hv p₁]
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hu hs_pos.le) p₁) h1
        (one_div_nonneg.mpr hp₁.le)
      rwa [← Real.rpow_mul (div_nonneg hu hs_pos.le), mul_one_div_cancel hp₁.ne',
        Real.rpow_one, Real.one_rpow] at h2
    have hv_div_le : v / s ≤ 1 := by
      have h1 : (v / s) ^ p₁ ≤ 1 := by
        rw [Real.div_rpow hv hs_pos.le, div_le_one (Real.rpow_pos_of_pos hs_pos p₁), hs_pow]
        linarith [Real.rpow_nonneg hu p₁]
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hv hs_pos.le) p₁) h1
        (one_div_nonneg.mpr hp₁.le)
      rwa [← Real.rpow_mul (div_nonneg hv hs_pos.le), mul_one_div_cancel hp₁.ne',
        Real.rpow_one, Real.one_rpow] at h2
    have hsum_le : (u / s) ^ p₂ + (v / s) ^ p₂ ≤ 1 := by
      calc
        (u / s) ^ p₂ + (v / s) ^ p₂ ≤ (u / s) ^ p₁ + (v / s) ^ p₁ :=
          add_le_add
            (rpow_le_rpow_of_exponent_ge_of_nonneg (div_nonneg hu hs_pos.le) hu_div_le hp₁ hp₁₂)
            (rpow_le_rpow_of_exponent_ge_of_nonneg (div_nonneg hv hs_pos.le) hv_div_le hp₁ hp₁₂)
        _ = (u ^ p₁ + v ^ p₁) / s ^ p₁ := by
          rw [Real.div_rpow hu hs_pos.le, Real.div_rpow hv hs_pos.le, add_div]
        _ = 1 := by rw [← hs_pow, div_self (Real.rpow_pos_of_pos hs_pos p₁).ne']
    have hmul_le : u ^ p₂ + v ^ p₂ ≤ s ^ p₂ := by
      rw [Real.div_rpow hu hs_pos.le, Real.div_rpow hv hs_pos.le, ← add_div,
        div_le_one hsp₂_pos] at hsum_le
      exact hsum_le
    calc
      (u ^ p₂ + v ^ p₂) ^ (1 / p₂) ≤ (s ^ p₂) ^ (1 / p₂) :=
        Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg hu p₂) (Real.rpow_nonneg hv p₂))
          hmul_le (one_div_nonneg.mpr hp₂.le)
      _ = s := by
        rw [← Real.rpow_mul hs_pos.le, mul_one_div_cancel hp₂.ne', Real.rpow_one]

/-- The Acz\'el--Alsina family is monotone in its parameter $p \in (0, \infty)$:
$0 < p_1 \le p_2 \implies T_{p_1}^{\mathrm{AA}} \le T_{p_2}^{\mathrm{AA}}$. -/
theorem aczelAlsina_mono_param {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ ≤ p₂) :
    aczelAlsina p₁ hp₁ ≤ aczelAlsina p₂ (lt_of_lt_of_le hp₁ hp₁₂) := by
  intro a b
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · rw [← Subtype.coe_le_coe, coe_aczelAlsina_of_ne_zero hp₁ ha hb,
        coe_aczelAlsina_of_ne_zero (lt_of_lt_of_le hp₁ hp₁₂) ha hb]
      exact Real.exp_le_exp.mpr (neg_le_neg (lp_norm_two_anti (abs_nonneg _) (abs_nonneg _)
        hp₁ hp₁₂))

/-- For $0 < p \le 1$, the Acz\'el--Alsina t-norm is weaker than the product t-norm:
$T_p^{\mathrm{AA}} \le T_{\mathrm{P}}$. -/
theorem aczelAlsina_le_product {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    aczelAlsina p hp₀ ≤ product := by
  rw [← aczelAlsina_one]
  exact aczelAlsina_mono_param hp₀ hp₁

/-- For $p \ge 1$, the Acz\'el--Alsina t-norm strengthens the product t-norm:
$T_{\mathrm{P}} \le T_p^{\mathrm{AA}}$. -/
theorem product_le_aczelAlsina {p : ℝ} (hp : 1 ≤ p) :
    product ≤ aczelAlsina p (lt_of_lt_of_le zero_lt_one hp) := by
  rw [← aczelAlsina_one]
  exact aczelAlsina_mono_param zero_lt_one hp

/-- Every Acz\'el--Alsina t-norm $T_p^{\mathrm{AA}}$ ($p > 0$) strengthens the drastic t-norm:
$T_{\mathrm{D}} \le T_p^{\mathrm{AA}}$. -/
theorem drastic_le_aczelAlsina (p : ℝ) (hp : 0 < p) : drastic ≤ aczelAlsina p hp :=
  drastic_le (aczelAlsina p hp)

/-- Every Acz\'el--Alsina t-norm $T_p^{\mathrm{AA}}$ ($p > 0$) is weaker than the Gödel t-norm:
$T_p^{\mathrm{AA}} \le T_{\mathrm{G}}$. -/
theorem aczelAlsina_le_godel (p : ℝ) (hp : 0 < p) : aczelAlsina p hp ≤ godel :=
  le_godel (aczelAlsina p hp)

/-- The extended Acz\'el--Alsina family $T_p^{\mathrm{AA}}$ for $p \in [0, \infty]$ (`ℝ≥0∞`),
matching $T_{\mathrm{D}}$ at $p = 0$, $T_p^{\mathrm{AA}}$ for $0 < p < \infty$, and $T_{\mathrm{G}}$
at $p = \infty$. -/
noncomputable def aczelAlsinaENNReal (p : ℝ≥0∞) : TNorm :=
  if hp0 : p = 0 then drastic
  else if hptop : p = ⊤ then godel
  else aczelAlsina p.toReal (ENNReal.toReal_pos hp0 hptop)

/-- At $p = 0$, the extended Acz\'el--Alsina t-norm equals the drastic t-norm $T_{\mathrm{D}}$. -/
@[simp, grind =]
lemma aczelAlsinaENNReal_zero : aczelAlsinaENNReal 0 = drastic := by
  dsimp [aczelAlsinaENNReal]
  split_ifs with h0
  · rfl
  · exact absurd rfl h0

/-- For $0 < p < \infty$, `aczelAlsinaENNReal p` agrees with `aczelAlsina p.toReal`. -/
lemma aczelAlsinaENNReal_of_pos_of_lt_top {p : ℝ≥0∞} (hp₀ : 0 < p) (hp_top : p < ⊤) :
    aczelAlsinaENNReal p = aczelAlsina p.toReal (ENNReal.toReal_pos hp₀.ne' hp_top.ne) := by
  dsimp [aczelAlsinaENNReal]
  split_ifs with h0 htop
  · exact absurd h0 hp₀.ne'
  · exact absurd htop hp_top.ne
  · rfl

/-- At $p = 1$, the extended Acz\'el--Alsina t-norm equals the product t-norm
$T_{\mathrm{P}}$. -/
@[simp, grind =]
lemma aczelAlsinaENNReal_one : aczelAlsinaENNReal 1 = product := by
  rw [aczelAlsinaENNReal_of_pos_of_lt_top zero_lt_one ENNReal.one_lt_top]
  simp only [ENNReal.toReal_one, aczelAlsina_one]

/-- At $p = \infty$, the extended Acz\'el--Alsina t-norm equals the Gödel t-norm
$T_{\mathrm{G}}$. -/
@[simp, grind =]
lemma aczelAlsinaENNReal_top : aczelAlsinaENNReal ⊤ = godel :=
  rfl

/-- For positive real $r > 0$, `aczelAlsinaENNReal (ENNReal.ofReal r)` agrees with
`aczelAlsina r`. -/
lemma aczelAlsinaENNReal_ofReal {r : ℝ} (hr : 0 < r) :
    aczelAlsinaENNReal (ENNReal.ofReal r) = aczelAlsina r hr := by
  rw [aczelAlsinaENNReal_of_pos_of_lt_top (ENNReal.ofReal_pos.mpr hr) ENNReal.ofReal_lt_top]
  simp only [ENNReal.toReal_ofReal hr.le]

/-- The extended Acz\'el--Alsina family is monotone on $[0, \infty]$:
$p_1 \le p_2 \implies T_{p_1}^{\mathrm{AA}} \le T_{p_2}^{\mathrm{AA}}$. -/
theorem aczelAlsinaENNReal_mono {p₁ p₂ : ℝ≥0∞} (hp : p₁ ≤ p₂) :
    aczelAlsinaENNReal p₁ ≤ aczelAlsinaENNReal p₂ := by
  by_cases hp₁0 : p₁ = 0
  · subst hp₁0; rw [aczelAlsinaENNReal_zero]; exact drastic_le _
  · by_cases hp₂top : p₂ = ⊤
    · subst hp₂top; rw [aczelAlsinaENNReal_top]; exact le_godel _
    · have hp₁top : p₁ ≠ ⊤ := ne_top_of_le_ne_top hp₂top hp
      have hp₂0 : p₂ ≠ 0 := (lt_of_lt_of_le (pos_iff_ne_zero.mpr hp₁0) hp).ne'
      rw [aczelAlsinaENNReal_of_pos_of_lt_top (pos_iff_ne_zero.mpr hp₁0)
          (lt_top_iff_ne_top.mpr hp₁top),
        aczelAlsinaENNReal_of_pos_of_lt_top (pos_iff_ne_zero.mpr hp₂0)
          (lt_top_iff_ne_top.mpr hp₂top)]
      exact aczelAlsina_mono_param (ENNReal.toReal_pos hp₁0 hp₁top)
        (ENNReal.toReal_mono hp₂top hp)

end AczelAlsina

section IteratedConjunction

/-- Iterated $n$-ary conjunction of a list of truth values in $[0, 1]$ under a t-norm $T$,
defined by right-folding $T$ from the neutral element $1$. -/
def prodList (T : TNorm) (xs : List unitInterval) : unitInterval :=
  xs.foldr T 1

/-- The iterated conjunction of the empty list is $1$. -/
@[simp, grind =]
lemma prodList_nil (T : TNorm) : T.prodList [] = 1 := rfl

/-- The iterated conjunction of `x :: xs` applies $T$ to $x$ and `T.prodList xs`. -/
@[simp, grind =]
lemma prodList_cons (T : TNorm) (x : unitInterval) (xs : List unitInterval) :
    T.prodList (x :: xs) = T x (T.prodList xs) := rfl

/-- The iterated conjunction of a singleton list $[x]$ is $x$. -/
lemma prodList_singleton (T : TNorm) (x : unitInterval) : T.prodList [x] = x :=
  T.one_right x

/-- Iterated conjunction distributes over list concatenation via $T$:
$T(x_1, \dots, x_m, y_1, \dots, y_n) = T(T(x_1, \dots, x_m), T(y_1, \dots, y_n))$. -/
@[simp, grind =]
lemma prodList_append (T : TNorm) (xs ys : List unitInterval) :
    T.prodList (xs ++ ys) = T (T.prodList xs) (T.prodList ys) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, T.assoc]

/-- Iterated conjunction under any t-norm is invariant under permutation of its arguments. -/
lemma prodList_perm (T : TNorm) {xs ys : List unitInterval} (h : xs.Perm ys) :
    T.prodList xs = T.prodList ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y zs => simp only [prodList_cons, ← T.assoc, T.comm x y]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The iterated conjunction of a list is bounded above by every element in the list. -/
lemma prodList_le_of_mem (T : TNorm) {x : unitInterval} {xs : List unitInterval} (hx : x ∈ xs) :
    T.prodList xs ≤ x := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact T.le_left x (T.prodList ys)
    · exact le_trans (T.le_right y (T.prodList ys)) (ih hx)

/-- If $0$ appears in the list, the iterated conjunction under any t-norm equals $0$. -/
lemma prodList_eq_zero_of_zero_mem (T : TNorm) {xs : List unitInterval}
    (hx : (0 : unitInterval) ∈ xs) :
    T.prodList xs = 0 :=
  le_antisymm (T.prodList_le_of_mem hx) nonneg'

/-- An iterated conjunction under $T$ equals $1$ if and only if every element of the list equals
$1$. -/
@[simp]
lemma prodList_eq_one_iff (T : TNorm) {xs : List unitInterval} :
    T.prodList xs = 1 ↔ ∀ x ∈ xs, x = 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [prodList_cons, T.eq_one_iff, ih, List.mem_cons, forall_eq_or_imp]

/-- Iterated conjunction is monotone in the triangular norm: $T_1 \le T_2$ implies
`T₁.prodList xs ≤ T₂.prodList xs` for every list `xs`. -/
lemma prodList_mono {T₁ T₂ : TNorm} (hT : T₁ ≤ T₂) (xs : List unitInterval) :
    T₁.prodList xs ≤ T₂.prodList xs := by
  induction xs with
  | nil => simp
  | cons x xs ih => exact le_trans (hT x (T₁.prodList xs)) (T₂.mono le_rfl ih)

/-- Iterated conjunction is monotone in its list of arguments under elementwise comparison. -/
lemma prodList_le_prodList_of_forall₂ (T : TNorm) {xs ys : List unitInterval}
    (h : List.Forall₂ (· ≤ ·) xs ys) :
    T.prodList xs ≤ T.prodList ys := by
  induction h with
  | nil => simp
  | cons hxy _ ih => exact T.mono hxy ih

/-- For every t-norm $T$ and list `xs`, `drastic.prodList xs ≤ T.prodList xs`. -/
lemma drastic_prodList_le (T : TNorm) (xs : List unitInterval) :
    drastic.prodList xs ≤ T.prodList xs :=
  prodList_mono (drastic_le T) xs

/-- For every t-norm $T$ and list `xs`, `T.prodList xs ≤ godel.prodList xs`. -/
lemma prodList_le_godel (T : TNorm) (xs : List unitInterval) :
    T.prodList xs ≤ godel.prodList xs :=
  prodList_mono (le_godel T) xs

end IteratedConjunction

end TNorm
