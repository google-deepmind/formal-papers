module

public import PaperLib.Order.Lattice.TriangularNorm

/-!
# Canonical Triangular Norms, Conorms, and Pointwise Dominance Hierarchy

This module constructs the five canonical triangular norms on $[0, 1]$ (Łukasiewicz, Gödel,
product, drastic, and Fodor's nilpotent minimum) and the four canonical triangular conorms,
establishes their continuity and discontinuity properties, proves their De Morgan duality pairings
and bounded-order pointwise dominance hierarchies, and exhibits explicit counterexamples ruling out
the zero-default expression for the drastic triangular conorm.

## Main declarations

- `TNorm.lukasiewicz`, `SNorm.lukasiewicz`: Łukasiewicz t-norm $T_{\mathrm{L}}$ and s-norm
  $S_{\mathrm{L}}$, together with joint continuity and De Morgan duality.
- `TNorm.godel`, `SNorm.godel`: Gödel (minimum/maximum) t-norm $T_{\mathrm{G}}$ and s-norm
  $S_{\mathrm{G}}$, together with joint continuity and De Morgan duality.
- `TNorm.product`, `SNorm.product`: product t-norm $T_{\mathrm{P}}$ and probabilistic sum s-norm
  $S_{\mathrm{P}}$, together with joint continuity and De Morgan duality.
- `TNorm.drastic`, `SNorm.drastic`, `TNorm.nilpotentMin`: drastic t-norm $T_{\mathrm{D}}$ and
  s-norm $S_{\mathrm{D}}$, and Fodor's discontinuous nilpotent minimum t-norm $T_{\mathrm{NM}}$.
- `drasticSNormLiteral`, `not_isSNorm_drasticSNormLiteral`: zero-default expression on the open
  square $\min(x, y) \neq 0$ and counterexamples to monotonicity, duality, and Gödel dominance.
- `TNorm.instBoundedOrder`, `SNorm.instBoundedOrder`, `TNorm.lukasiewicz_le_product`,
  `TNorm.lukasiewicz_le_nilpotentMin`, `SNorm.product_le_lukasiewicz`: bounded-order structures and
  pointwise dominance chains $T_{\mathrm{D}} \le T_{\mathrm{L}} \le T_{\mathrm{P}} \le
  T_{\mathrm{G}}$ and $T_{\mathrm{L}} \le T_{\mathrm{NM}} \le T_{\mathrm{G}}$.

## References

* Delavar Varasteh Tafti, Mahdi Azhini, *Bounded linear operators in PN-spaces*,
  arXiv:1807.02767 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

section StandardExamples

open unitInterval

namespace TNorm

/-- The Łukasiewicz t-norm $T_{\mathrm{L}}(x, y) = \max\{0, x + y - 1\}$ on $[0, 1]$. -/
def lukasiewicz : TNorm where
  toFun x y := ⟨max 0 ((x : ℝ) + (y : ℝ) - 1),
    le_max_left 0 _, max_le zero_le_one (by linarith [x.property.2, y.property.2])⟩
  assoc' x y z := by
    apply Subtype.ext; simp only [max_def]
    split_ifs <;> linarith [x.property.1, x.property.2, y.property.1, y.property.2, z.property.1,
      z.property.2]
  comm' x y := by apply Subtype.ext; dsimp; rw [add_comm]
  mono' x₁ x₂ y₁ y₂ hx hy := by
    rw [← Subtype.coe_le_coe]
    have hx' : (x₁ : ℝ) ≤ x₂ := hx
    have hy' : (y₁ : ℝ) ≤ y₂ := hy
    dsimp; exact max_le_max le_rfl (by linarith)
  one_left' x := by apply Subtype.ext; dsimp; rw [add_sub_cancel_left, max_eq_right (nonneg x)]

/-- Real-valued formula for the Łukasiewicz t-norm: $T_{\mathrm{L}}(x, y) = \max(0, x + y - 1)$. -/
@[simp, grind =]
lemma coe_lukasiewicz (x y : unitInterval) :
    (lukasiewicz x y : ℝ) = max 0 ((x : ℝ) + (y : ℝ) - 1) := rfl

/-- The Łukasiewicz t-norm $T_{\mathrm{L}}$ is continuous on $[0, 1]^2$. -/
lemma continuous_lukasiewicz :
    Continuous (fun p : unitInterval × unitInterval ↦ lukasiewicz p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_const.max
    ((continuous_fst.subtypeVal.add continuous_snd.subtypeVal).sub continuous_const)

/-- The Gödel (minimum) t-norm $T_{\mathrm{G}}(x, y) = \min\{x, y\}$ on $[0, 1]$. -/
def godel : TNorm where
  toFun := min
  assoc' := min_assoc
  comm' := min_comm
  mono' _ _ _ _ hx hy := min_le_min hx hy
  one_left' x := min_eq_right (le_one x)

/-- Pointwise formula for the Gödel t-norm: $T_{\mathrm{G}}(x, y) = \min(x, y)$. -/
@[simp, grind =]
lemma godel_apply (x y : unitInterval) : godel x y = min x y := rfl

/-- Real-valued formula for the Gödel t-norm: $T_{\mathrm{G}}(x, y) = \min(x, y)$. -/
@[simp, grind =]
lemma coe_godel (x y : unitInterval) : (godel x y : ℝ) = min (x : ℝ) (y : ℝ) := rfl

/-- The Gödel t-norm $T_{\mathrm{G}}$ is continuous on $[0, 1]^2$. -/
lemma continuous_godel : Continuous (fun p : unitInterval × unitInterval ↦ godel p.1 p.2) :=
  continuous_fst.min continuous_snd

/-- The product t-norm $T_{\mathrm{P}}(x, y) = x \cdot y$ on $[0, 1]$. -/
def product : TNorm where
  toFun x y := x * y
  assoc' := mul_assoc
  comm' := mul_comm
  mono' _ _ _ _ hx hy := mul_le_mul hx hy (nonneg _) (nonneg _)
  one_left' := one_mul

/-- Pointwise formula for the product t-norm: $T_{\mathrm{P}}(x, y) = x \cdot y$. -/
@[simp, grind =]
lemma product_apply (x y : unitInterval) : product x y = x * y := rfl

/-- Real-valued formula for the product t-norm: $T_{\mathrm{P}}(x, y) = x \cdot y$. -/
@[simp, grind =]
lemma coe_product (x y : unitInterval) : (product x y : ℝ) = (x : ℝ) * (y : ℝ) := rfl

/-- The product t-norm $T_{\mathrm{P}}$ is continuous on $[0, 1]^2$. -/
lemma continuous_product : Continuous (fun p : unitInterval × unitInterval ↦ product p.1 p.2) :=
  Continuous.subtype_mk (continuous_fst.subtypeVal.mul continuous_snd.subtypeVal) _

private noncomputable def drasticFun (x y : unitInterval) : unitInterval := by
  classical exact if max x y = 1 then min x y else 0

@[simp]
private lemma drasticFun_one_left (y : unitInterval) : drasticFun 1 y = y := by
  classical dsimp [drasticFun]
  have hmax : max (1 : unitInterval) y = 1 := max_eq_left le_one'
  simp only [hmax, ↓reduceIte, min_eq_right le_one']

private lemma drasticFun_comm (x y : unitInterval) : drasticFun x y = drasticFun y x := by
  classical dsimp [drasticFun]; rw [max_comm, min_comm]

@[simp]
private lemma drasticFun_one_right (x : unitInterval) : drasticFun x 1 = x := by
  rw [drasticFun_comm, drasticFun_one_left]

private lemma drasticFun_of_ne_one {x y : unitInterval} (hx : x ≠ 1) (hy : y ≠ 1) :
    drasticFun x y = 0 := by
  classical dsimp [drasticFun]
  have hmax : max x y ≠ 1 := mt max_eq_one_iff.mp (not_or.mpr ⟨hx, hy⟩)
  simp only [hmax, ↓reduceIte]

private lemma drasticFun_assoc (x y z : unitInterval) :
    drasticFun (drasticFun x y) z = drasticFun x (drasticFun y z) := by
  by_cases hx : x = 1
  · subst hx; simp only [drasticFun_one_left]
  · by_cases hz : z = 1
    · subst hz; simp only [drasticFun_one_right]
    · by_cases hy : y = 1
      · subst hy; simp only [drasticFun_one_right, drasticFun_one_left]
      · rw [drasticFun_of_ne_one hx hy, drasticFun_of_ne_one hy hz,
          drasticFun_of_ne_one zero_ne_one hz, drasticFun_of_ne_one hx zero_ne_one]

private lemma drasticFun_mono {x₁ x₂ y₁ y₂ : unitInterval} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    drasticFun x₁ y₁ ≤ drasticFun x₂ y₂ := by
  classical dsimp [drasticFun]; split_ifs with h₁ h₂ h₂
  · exact min_le_min hx hy
  · exfalso; exact h₂ (le_antisymm le_one' (h₁ ▸ max_le_max hx hy))
  · exact nonneg'
  · exact le_rfl

/-- The drastic t-norm $T_{\mathrm{D}}(x, y)$, equal to $\min\{x, y\}$ if $\max\{x, y\} = 1$ and
$0$ otherwise. -/
noncomputable def drastic : TNorm where
  toFun x y := by classical exact if max x y = 1 then min x y else 0
  assoc' x y z := by exact drasticFun_assoc x y z
  comm' x y := by exact drasticFun_comm x y
  mono' _ _ _ _ hx hy := by exact drasticFun_mono hx hy
  one_left' x := by exact drasticFun_one_left x

/-- Pointwise formula for the drastic t-norm $T_{\mathrm{D}}$. -/
@[simp, grind =]
lemma drastic_apply (x y : unitInterval) [Decidable (max x y = 1)] :
    drastic x y = if max x y = 1 then min x y else 0 := by
  rw [← toFun_eq_coe]; dsimp [drastic]; split_ifs <;> rfl

/-- The drastic t-norm vanishes whenever $\max(x, y) \neq 1$. -/
lemma drastic_eq_zero_of_max_ne_one {x y : unitInterval} (h : max x y ≠ 1) :
    drastic x y = 0 := by classical simp only [drastic_apply, h, ↓reduceIte]

private noncomputable def nilpotentMinFun (x y : unitInterval) : unitInterval := by
  classical exact if (x : ℝ) + (y : ℝ) ≤ 1 then 0 else min x y

private lemma coe_nilpotentMinFun (x y : unitInterval) :
    (nilpotentMinFun x y : ℝ) = if (x : ℝ) + (y : ℝ) ≤ 1 then 0 else min (x : ℝ) (y : ℝ) := by
  classical dsimp [nilpotentMinFun]; split_ifs <;> rfl

private lemma nilpotentMinFun_comm (x y : unitInterval) :
    nilpotentMinFun x y = nilpotentMinFun y x := by
  classical dsimp [nilpotentMinFun]; rw [add_comm, min_comm]

private lemma nilpotentMinFun_one_left (x : unitInterval) : nilpotentMinFun 1 x = x := by
  apply Subtype.ext; rw [coe_nilpotentMinFun]
  split_ifs with h
  · have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
    have hx0 : (x : ℝ) ≤ 0 := by linarith
    exact le_antisymm (nonneg x) hx0
  · exact min_eq_right (le_one x)

private lemma nilpotentMinFun_mono {x₁ x₂ y₁ y₂ : unitInterval} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    nilpotentMinFun x₁ y₁ ≤ nilpotentMinFun x₂ y₂ := by
  classical dsimp [nilpotentMinFun]
  have hx' : (x₁ : ℝ) ≤ x₂ := hx
  have hy' : (y₁ : ℝ) ≤ y₂ := hy
  split_ifs with h₁ h₂ h₂
  · exact le_rfl
  · exact nonneg'
  · exfalso; linarith
  · exact min_le_min hx hy

private lemma nilpotentMinFun_assoc (x y z : unitInterval) :
    nilpotentMinFun (nilpotentMinFun x y) z = nilpotentMinFun x (nilpotentMinFun y z) := by
  apply Subtype.ext; simp only [coe_nilpotentMinFun, min_def]
  split_ifs <;> linarith [x.property.1, x.property.2, y.property.1, y.property.2, z.property.1,
    z.property.2]

/-- Fodor's nilpotent minimum t-norm $T_{\mathrm{NM}}(x, y)$ on $[0, 1]$, defined as $0$ when
$x + y \le 1$ and $\min(x, y)$ when $x + y > 1$. -/
noncomputable def nilpotentMin : TNorm where
  toFun x y := by classical exact if (x : ℝ) + (y : ℝ) ≤ 1 then 0 else min x y
  assoc' x y z := by exact nilpotentMinFun_assoc x y z
  comm' x y := by exact nilpotentMinFun_comm x y
  mono' _ _ _ _ hx hy := by exact nilpotentMinFun_mono hx hy
  one_left' x := by exact nilpotentMinFun_one_left x

/-- Pointwise formula for Fodor's nilpotent minimum t-norm $T_{\mathrm{NM}}$. -/
@[simp, grind =]
lemma nilpotentMin_apply (x y : unitInterval) [Decidable ((x : ℝ) + (y : ℝ) ≤ 1)] :
    nilpotentMin x y = if (x : ℝ) + (y : ℝ) ≤ 1 then 0 else min x y := by
  rw [← toFun_eq_coe]; dsimp [nilpotentMin]; split_ifs <;> rfl

/-- Real-valued formula for Fodor's nilpotent minimum t-norm $T_{\mathrm{NM}}$. -/
lemma coe_nilpotentMin (x y : unitInterval) [Decidable ((x : ℝ) + (y : ℝ) ≤ 1)] :
    (nilpotentMin x y : ℝ) = if (x : ℝ) + (y : ℝ) ≤ 1 then 0 else min (x : ℝ) (y : ℝ) := by
  rw [nilpotentMin_apply]; split_ifs <;> rfl

end TNorm

namespace SNorm

/-- The Łukasiewicz s-norm $S_{\mathrm{L}}(x, y) = \min\{1, x + y\}$ on $[0, 1]$. -/
def lukasiewicz : SNorm where
  toFun x y := ⟨min 1 ((x : ℝ) + (y : ℝ)),
    le_min zero_le_one (add_nonneg (nonneg x) (nonneg y)), min_le_left 1 _⟩
  assoc' x y z := by
    apply Subtype.ext; simp only [min_def]
    split_ifs <;> linarith [x.property.1, x.property.2, y.property.1, y.property.2, z.property.1,
      z.property.2]
  comm' x y := by apply Subtype.ext; dsimp; rw [add_comm]
  mono' x₁ x₂ y₁ y₂ hx hy := by
    rw [← Subtype.coe_le_coe]
    have hx' : (x₁ : ℝ) ≤ x₂ := hx
    have hy' : (y₁ : ℝ) ≤ y₂ := hy
    dsimp; exact min_le_min le_rfl (by linarith)
  zero_left' x := by apply Subtype.ext; dsimp; rw [zero_add, min_eq_right (le_one x)]

/-- Real-valued formula for the Łukasiewicz s-norm: $S_{\mathrm{L}}(x, y) = \min(1, x + y)$. -/
@[simp, grind =]
lemma coe_lukasiewicz (x y : unitInterval) :
    (lukasiewicz x y : ℝ) = min 1 ((x : ℝ) + (y : ℝ)) := rfl

/-- The Łukasiewicz s-norm $S_{\mathrm{L}}$ is continuous on $[0, 1]^2$. -/
lemma continuous_lukasiewicz :
    Continuous (fun p : unitInterval × unitInterval ↦ lukasiewicz p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_const.min (continuous_fst.subtypeVal.add continuous_snd.subtypeVal)

/-- The Gödel (maximum) s-norm $S_{\mathrm{G}}(x, y) = \max\{x, y\}$ on $[0, 1]$. -/
def godel : SNorm where
  toFun := max
  assoc' := max_assoc
  comm' := max_comm
  mono' _ _ _ _ hx hy := max_le_max hx hy
  zero_left' _ := max_eq_right nonneg'

/-- Pointwise formula for the Gödel s-norm: $S_{\mathrm{G}}(x, y) = \max(x, y)$. -/
@[simp, grind =]
lemma godel_apply (x y : unitInterval) : godel x y = max x y := rfl

/-- Real-valued formula for the Gödel s-norm: $S_{\mathrm{G}}(x, y) = \max(x, y)$. -/
@[simp, grind =]
lemma coe_godel (x y : unitInterval) : (godel x y : ℝ) = max (x : ℝ) (y : ℝ) := rfl

/-- The Gödel s-norm $S_{\mathrm{G}}$ is continuous on $[0, 1]^2$. -/
lemma continuous_godel : Continuous (fun p : unitInterval × unitInterval ↦ godel p.1 p.2) :=
  continuous_fst.max continuous_snd

/-- The product (probabilistic sum) s-norm $S_{\mathrm{P}}(x, y) = x + y - x \cdot y$ on
$[0, 1]$. -/
def product : SNorm where
  toFun x y := ⟨(x : ℝ) + (y : ℝ) - (x : ℝ) * (y : ℝ),
    by nlinarith [x.property.1, x.property.2, y.property.1, y.property.2],
      by nlinarith [x.property.1, x.property.2, y.property.1, y.property.2]⟩
  assoc' x y z := by apply Subtype.ext; dsimp; ring
  comm' x y := by apply Subtype.ext; dsimp; ring
  mono' x₁ x₂ y₁ y₂ hx hy := by
    rw [← Subtype.coe_le_coe]
    have hx' : (x₁ : ℝ) ≤ x₂ := hx
    have hy' : (y₁ : ℝ) ≤ y₂ := hy
    dsimp; nlinarith [x₁.property.1, x₁.property.2, x₂.property.1, x₂.property.2, y₁.property.1,
      y₁.property.2, y₂.property.1, y₂.property.2]
  zero_left' x := by apply Subtype.ext; dsimp; ring

/-- Real-valued formula for the product s-norm: $S_{\mathrm{P}}(x, y) = x + y - x \cdot y$. -/
@[simp, grind =]
lemma coe_product (x y : unitInterval) :
    (product x y : ℝ) = (x : ℝ) + (y : ℝ) - (x : ℝ) * (y : ℝ) := rfl

/-- The product s-norm $S_{\mathrm{P}}$ is continuous on $[0, 1]^2$. -/
lemma continuous_product : Continuous (fun p : unitInterval × unitInterval ↦ product p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  exact (continuous_fst.subtypeVal.add continuous_snd.subtypeVal).sub
    (continuous_fst.subtypeVal.mul continuous_snd.subtypeVal)

private noncomputable def drasticFun (x y : unitInterval) : unitInterval := by
  classical exact if min x y = 0 then max x y else 1

private lemma drasticFun_eq_toSNorm (x y : unitInterval) :
    drasticFun x y = TNorm.drastic.toSNorm x y := by
  classical dsimp [drasticFun]; simp only [TNorm.drastic_apply]
  have hcond : max (σ x) (σ y) = 1 ↔ min x y = 0 := by
    rw [← symm_min, ← symm_zero]; exact ⟨fun h ↦ by simpa using congrArg σ h, fun h ↦ by rw [h]⟩
  by_cases h : min x y = 0
  · simp only [h, hcond.mpr h, ↓reduceIte, symm_min, symm_symm]
  · simp only [h, mt hcond.mp h, ↓reduceIte, symm_zero]

/-- The drastic s-norm $S_{\mathrm{D}}(x, y)$, equal to $\max\{x, y\}$ if $\min\{x, y\} = 0$ and
$1$ otherwise. -/
noncomputable def drastic : SNorm where
  toFun x y := by classical exact if min x y = 0 then max x y else 1
  assoc' x y z := by
    change drasticFun (drasticFun x y) z = drasticFun x (drasticFun y z)
    simp only [drasticFun_eq_toSNorm, SNorm.assoc]
  comm' x y := by
    change drasticFun x y = drasticFun y x
    simp only [drasticFun_eq_toSNorm, SNorm.comm]
  mono' _ _ _ _ hx hy := by
    change drasticFun _ _ ≤ drasticFun _ _
    simp only [drasticFun_eq_toSNorm]; exact TNorm.drastic.toSNorm.mono hx hy
  zero_left' x := by
    change drasticFun 0 x = x
    simp only [drasticFun_eq_toSNorm, SNorm.zero_left]

/-- Pointwise formula for the drastic s-norm $S_{\mathrm{D}}$. -/
@[simp, grind =]
lemma drastic_apply (x y : unitInterval) [Decidable (min x y = 0)] :
    drastic x y = if min x y = 0 then max x y else 1 := by
  rw [← toFun_eq_coe]; dsimp [drastic]; split_ifs <;> rfl

end SNorm

/-- The Łukasiewicz t-norm $T_{\mathrm{L}}$ and s-norm $S_{\mathrm{L}}$ are dual. -/
lemma isDualTSNorm_lukasiewicz : IsDualTSNorm TNorm.lukasiewicz SNorm.lukasiewicz := by
  intro x y; apply Subtype.ext
  simp only [SNorm.coe_lukasiewicz, coe_symm_eq, TNorm.coe_lukasiewicz, min_def, max_def]
  split_ifs <;> linarith

/-- The dual s-norm of the Łukasiewicz t-norm is the Łukasiewicz s-norm. -/
@[simp, grind =]
lemma TNorm.toSNorm_lukasiewicz : TNorm.lukasiewicz.toSNorm = SNorm.lukasiewicz :=
  (isDualTSNorm_iff_eq_toSNorm.mp isDualTSNorm_lukasiewicz).symm

/-- The dual t-norm of the Łukasiewicz s-norm is the Łukasiewicz t-norm. -/
@[simp, grind =]
lemma SNorm.toTNorm_lukasiewicz : SNorm.lukasiewicz.toTNorm = TNorm.lukasiewicz :=
  (isDualTSNorm_iff_eq_toTNorm.mp isDualTSNorm_lukasiewicz).symm

/-- The Gödel t-norm $T_{\mathrm{G}}$ and s-norm $S_{\mathrm{G}}$ are dual. -/
lemma isDualTSNorm_godel : IsDualTSNorm TNorm.godel SNorm.godel :=
  fun x y ↦ by simp only [SNorm.godel_apply, TNorm.godel_apply, symm_min, symm_symm]

/-- The dual s-norm of the Gödel t-norm is the Gödel s-norm. -/
@[simp, grind =]
lemma TNorm.toSNorm_godel : TNorm.godel.toSNorm = SNorm.godel :=
  (isDualTSNorm_iff_eq_toSNorm.mp isDualTSNorm_godel).symm

/-- The dual t-norm of the Gödel s-norm is the Gödel t-norm. -/
@[simp, grind =]
lemma SNorm.toTNorm_godel : SNorm.godel.toTNorm = TNorm.godel :=
  (isDualTSNorm_iff_eq_toTNorm.mp isDualTSNorm_godel).symm

/-- The product t-norm $T_{\mathrm{P}}$ and s-norm $S_{\mathrm{P}}$ are dual. -/
lemma isDualTSNorm_product : IsDualTSNorm TNorm.product SNorm.product := by
  intro x y; apply Subtype.ext; simp only [SNorm.coe_product, coe_symm_eq, TNorm.coe_product]; ring

/-- The dual s-norm of the product t-norm is the product s-norm. -/
@[simp, grind =]
lemma TNorm.toSNorm_product : TNorm.product.toSNorm = SNorm.product :=
  (isDualTSNorm_iff_eq_toSNorm.mp isDualTSNorm_product).symm

/-- The dual t-norm of the product s-norm is the product t-norm. -/
@[simp, grind =]
lemma SNorm.toTNorm_product : SNorm.product.toTNorm = TNorm.product :=
  (isDualTSNorm_iff_eq_toTNorm.mp isDualTSNorm_product).symm

/-- The drastic t-norm $T_{\mathrm{D}}$ and drastic s-norm $S_{\mathrm{D}}$ are dual. -/
lemma isDualTSNorm_drastic : IsDualTSNorm TNorm.drastic SNorm.drastic :=
  fun x y ↦ SNorm.drasticFun_eq_toSNorm x y

/-- The dual s-norm of the drastic t-norm is the drastic s-norm. -/
@[simp, grind =]
lemma TNorm.toSNorm_drastic : TNorm.drastic.toSNorm = SNorm.drastic :=
  (isDualTSNorm_iff_eq_toSNorm.mp isDualTSNorm_drastic).symm

/-- The dual t-norm of the drastic s-norm is the drastic t-norm. -/
@[simp, grind =]
lemma SNorm.toTNorm_drastic : SNorm.drastic.toTNorm = TNorm.drastic :=
  (isDualTSNorm_iff_eq_toTNorm.mp isDualTSNorm_drastic).symm

end StandardExamples

section DrasticSNormZeroDefault

open unitInterval

/-- The piecewise formula placing $0$ instead of $1$ in the $\min\{x, y\} \neq 0$ branch of the
drastic conorm. -/
noncomputable def drasticSNormLiteral (x y : unitInterval) : unitInterval := by
  classical exact if min x y = 0 then max x y else 0

/-- Pointwise formula for `drasticSNormLiteral`. -/
@[simp, grind =]
lemma drasticSNormLiteral_apply (x y : unitInterval) [Decidable (min x y = 0)] :
    drasticSNormLiteral x y = if min x y = 0 then max x y else 0 := by
  dsimp only [drasticSNormLiteral]; split_ifs <;> rfl

/-- The midpoint $1/2 \in [0, 1]$ used as a concrete witness in counterexamples. -/
noncomputable def halfUnitInterval : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Coercion of `halfUnitInterval` to $\mathbb{R}$ equals $1/2$. -/
@[simp, grind =]
lemma coe_halfUnitInterval : (halfUnitInterval : ℝ) = 1 / 2 := rfl

/-- The midpoint $1/2 \in [0, 1]$ is nonzero. -/
lemma halfUnitInterval_ne_zero : halfUnitInterval ≠ 0 := by norm_num [Subtype.ext_iff]

/-- The midpoint $1/2 \in [0, 1]$ is distinct from $1$. -/
lemma halfUnitInterval_ne_one : halfUnitInterval ≠ 1 := by norm_num [Subtype.ext_iff]

private lemma symm_halfUnitInterval_ne_one : σ halfUnitInterval ≠ 1 := by norm_num [Subtype.ext_iff]

/-- Counterexample showing that `drasticSNormLiteral` is not non-decreasing, hence fails `IsSNorm`:
at $(0, 1/2) \le (1/2, 1/2)$ it drops from $1/2$ to $0$. -/
theorem not_isSNorm_drasticSNormLiteral : ¬ IsSNorm drasticSNormLiteral := by
  classical rw [isSNorm_iff]; rintro ⟨-, -, hmono, -⟩
  have hle : (0 : unitInterval) ≤ halfUnitInterval := nonneg _
  have h := hmono hle (le_refl halfUnitInterval)
  have hmin0 : min (0 : unitInterval) halfUnitInterval = 0 := min_eq_left hle
  have hmax0 : max (0 : unitInterval) halfUnitInterval = halfUnitInterval := max_eq_right hle
  have hminHalf : min halfUnitInterval halfUnitInterval ≠ 0 := by
    rw [min_self]; exact halfUnitInterval_ne_zero
  simp only [drasticSNormLiteral_apply, hmin0, hmax0, hminHalf, ↓reduceIte] at h
  exact halfUnitInterval_ne_zero (le_antisymm h hle)

/-- Counterexample showing that `drasticSNormLiteral` is not dual to the drastic t-norm
`TNorm.drastic`. -/
theorem not_isDualTSNorm_drastic_drasticSNormLiteral :
    ¬ IsDualTSNorm TNorm.drastic drasticSNormLiteral := by
  classical intro h
  have hval := h halfUnitInterval halfUnitInterval
  have hminHalf : min halfUnitInterval halfUnitInterval ≠ 0 := by
    rw [min_self]; exact halfUnitInterval_ne_zero
  have hmaxHalf : max (σ halfUnitInterval) (σ halfUnitInterval) ≠ 1 := by
    rw [max_self]; exact symm_halfUnitInterval_ne_one
  simp only [drasticSNormLiteral_apply, TNorm.drastic_apply, hminHalf, hmaxHalf,
    ↓reduceIte, symm_zero] at hval
  exact zero_ne_one hval

/-- Counterexample showing that `drasticSNormLiteral` violates the inequality
$S_{\mathrm{G}} \le S_{\mathrm{D}}$. -/
theorem not_godel_le_drasticSNormLiteral : ¬ ∀ x y, SNorm.godel x y ≤ drasticSNormLiteral x y := by
  classical intro h
  have hval := h halfUnitInterval halfUnitInterval
  have hminHalf : min halfUnitInterval halfUnitInterval ≠ 0 := by
    rw [min_self]; exact halfUnitInterval_ne_zero
  simp only [SNorm.godel_apply, max_self, drasticSNormLiteral_apply, hminHalf, ↓reduceIte] at hval
  exact halfUnitInterval_ne_zero (le_antisymm hval (nonneg _))

end DrasticSNormZeroDefault

section InequalitiesAndBounds

open unitInterval

/-- The point $1/4 \in [0, 1]$ used as a concrete witness for the nilpotent minimum t-norm. -/
noncomputable def quarterUnitInterval : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩

/-- The point $3/4 \in [0, 1]$ used as a concrete witness for the nilpotent minimum t-norm. -/
noncomputable def threeQuartersUnitInterval : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩

/-- Coercion of `quarterUnitInterval` to $\mathbb{R}$ equals $1/4$. -/
@[simp, grind =]
lemma coe_quarterUnitInterval : (quarterUnitInterval : ℝ) = 1 / 4 := rfl

/-- Coercion of `threeQuartersUnitInterval` to $\mathbb{R}$ equals $3/4$. -/
@[simp, grind =]
lemma coe_threeQuartersUnitInterval : (threeQuartersUnitInterval : ℝ) = 3 / 4 := rfl

namespace TNorm

/-- For every $z \in [0, 1]$, $T_{\mathrm{NM}}(z, 3/4) \neq 1/4$. -/
lemma nilpotentMin_threeQuarters_ne_quarter (z : unitInterval) :
    nilpotentMin z threeQuartersUnitInterval ≠ quarterUnitInterval := by
  classical intro h
  have hval : (nilpotentMin z threeQuartersUnitInterval : ℝ) = (quarterUnitInterval : ℝ) :=
    congrArg Subtype.val h
  rw [coe_nilpotentMin, coe_threeQuartersUnitInterval, coe_quarterUnitInterval, min_def] at hval
  split_ifs at hval <;> linarith

/-- The nilpotent minimum t-norm $T_{\mathrm{NM}}$ is not continuous on $[0, 1]^2$. -/
theorem not_continuous_nilpotentMin :
    ¬ Continuous (fun p : unitInterval × unitInterval ↦ nilpotentMin p.1 p.2) := by
  intro hcont
  have hslice : Continuous (fun z : unitInterval ↦ nilpotentMin z threeQuartersUnitInterval) :=
    hcont.comp (continuous_id.prodMk continuous_const)
  have hivt : Set.Icc (nilpotentMin 0 threeQuartersUnitInterval)
      (nilpotentMin 1 threeQuartersUnitInterval) ⊆
      (fun z : unitInterval ↦ nilpotentMin z threeQuartersUnitInterval) '' Set.Icc 0 1 :=
    intermediate_value_Icc nonneg' hslice.continuousOn
  have hmem : quarterUnitInterval ∈
      Set.Icc (nilpotentMin 0 threeQuartersUnitInterval)
        (nilpotentMin 1 threeQuartersUnitInterval) := by
    rw [nilpotentMin.zero_left, nilpotentMin.one_left]
    refine ⟨nonneg', ?_⟩
    rw [← Subtype.coe_le_coe, coe_quarterUnitInterval, coe_threeQuartersUnitInterval]
    norm_num
  rcases hivt hmem with ⟨z, -, hz⟩
  exact nilpotentMin_threeQuarters_ne_quarter z hz

/-- Every t-norm $T$ is stronger than or equal to the drastic t-norm: $T_{\mathrm{D}} \le T$. -/
theorem drastic_le (T : TNorm) : drastic ≤ T := by
  classical intro x y
  rw [drastic_apply]; split_ifs with h
  · rcases max_eq_one_iff.mp h with rfl | rfl
    · rw [min_eq_right le_one', T.one_left]
    · rw [min_eq_left le_one', T.one_right]
  · exact nonneg'

/-- Every t-norm $T$ is weaker than or equal to the Gödel t-norm: $T \le T_{\mathrm{G}}$. -/
theorem le_godel (T : TNorm) : T ≤ godel := T.le_min

/-- Bounded order structure on `TNorm` with bottom `TNorm.drastic` and top `TNorm.godel`. -/
noncomputable instance instBoundedOrder : BoundedOrder TNorm where
  bot := drastic
  bot_le := drastic_le
  top := godel
  le_top := le_godel

/-- The least triangular norm in the pointwise order is `TNorm.drastic`. -/
@[simp, grind =]
lemma bot_eq_drastic : (⊥ : TNorm) = drastic := rfl

/-- The greatest triangular norm in the pointwise order is `TNorm.godel`. -/
@[simp, grind =]
lemma top_eq_godel : (⊤ : TNorm) = godel := rfl

/-- The drastic t-norm is weaker than the Łukasiewicz t-norm:
$T_{\mathrm{D}} \le T_{\mathrm{L}}$. -/
theorem drastic_le_lukasiewicz : drastic ≤ lukasiewicz := drastic_le lukasiewicz

/-- The Łukasiewicz t-norm is weaker than the product t-norm:
$T_{\mathrm{L}} \le T_{\mathrm{P}}$. -/
theorem lukasiewicz_le_product : lukasiewicz ≤ product := by
  intro x y; rw [← Subtype.coe_le_coe, coe_lukasiewicz, coe_product]
  exact max_le (mul_nonneg (nonneg x) (nonneg y)) (by nlinarith [x.property.2, y.property.2])

/-- The product t-norm is weaker than the Gödel t-norm: $T_{\mathrm{P}} \le T_{\mathrm{G}}$. -/
theorem product_le_godel : product ≤ godel := le_godel product

/-- The Łukasiewicz t-norm is weaker than the nilpotent minimum t-norm:
$T_{\mathrm{L}} \le T_{\mathrm{NM}}$. -/
theorem lukasiewicz_le_nilpotentMin : lukasiewicz ≤ nilpotentMin := by
  classical intro x y
  rw [← Subtype.coe_le_coe, coe_lukasiewicz, coe_nilpotentMin, max_def, min_def]
  split_ifs <;> linarith [x.property.1, x.property.2, y.property.1, y.property.2]

/-- The nilpotent minimum t-norm is weaker than the Gödel t-norm:
$T_{\mathrm{NM}} \le T_{\mathrm{G}}$. -/
theorem nilpotentMin_le_godel : nilpotentMin ≤ godel := le_godel nilpotentMin

/-- The bottom and top triangular norms are distinct: $T_{\mathrm{D}} \neq T_{\mathrm{G}}$. -/
lemma drastic_ne_godel : drastic ≠ godel := by
  classical intro h
  have hval := congrFun₂ (congrArg TNorm.toFun h) halfUnitInterval halfUnitInterval
  have hmax : max halfUnitInterval halfUnitInterval ≠ 1 := by
    rw [max_self]; exact halfUnitInterval_ne_one
  simp only [toFun_eq_coe, drastic_apply, hmax, ↓reduceIte, godel_apply, min_self] at hval
  exact halfUnitInterval_ne_zero hval.symm

end TNorm

namespace SNorm

/-- Every s-norm $S$ is stronger than or equal to the Gödel s-norm: $S_{\mathrm{G}} \le S$. -/
theorem godel_le (S : SNorm) : godel ≤ S := S.max_le

/-- Every s-norm $S$ is weaker than or equal to the drastic s-norm: $S \le S_{\mathrm{D}}$. -/
theorem le_drastic (S : SNorm) : S ≤ drastic := by
  classical intro x y
  rw [drastic_apply]; split_ifs with h
  · rcases min_eq_zero_iff.mp h with rfl | rfl
    · rw [max_eq_right nonneg', S.zero_left]
    · rw [max_eq_left nonneg', S.zero_right]
  · exact le_one'

/-- Bounded order structure on `SNorm` with bottom `SNorm.godel` and top `SNorm.drastic`. -/
noncomputable instance instBoundedOrder : BoundedOrder SNorm where
  bot := godel
  bot_le := godel_le
  top := drastic
  le_top := le_drastic

/-- The least triangular conorm in the pointwise order is `SNorm.godel`. -/
@[simp, grind =]
lemma bot_eq_godel : (⊥ : SNorm) = godel := rfl

/-- The greatest triangular conorm in the pointwise order is `SNorm.drastic`. -/
@[simp, grind =]
lemma top_eq_drastic : (⊤ : SNorm) = drastic := rfl

/-- The Gödel s-norm is weaker than the product s-norm: $S_{\mathrm{G}} \le S_{\mathrm{P}}$. -/
theorem godel_le_product : godel ≤ product := godel_le product

/-- The product s-norm is weaker than the Łukasiewicz s-norm:
$S_{\mathrm{P}} \le S_{\mathrm{L}}$. -/
theorem product_le_lukasiewicz : product ≤ lukasiewicz := by
  intro x y; rw [← Subtype.coe_le_coe, coe_product, coe_lukasiewicz]
  exact le_min (by nlinarith [x.property.2, y.property.2]) (by nlinarith [x.property.1,
    y.property.1])

/-- The Łukasiewicz s-norm is weaker than the drastic s-norm:
$S_{\mathrm{L}} \le S_{\mathrm{D}}$. -/
theorem lukasiewicz_le_drastic : lukasiewicz ≤ drastic := le_drastic lukasiewicz

/-- The bottom and top triangular conorms are distinct: $S_{\mathrm{G}} \neq S_{\mathrm{D}}$. -/
lemma godel_ne_drastic : godel ≠ drastic := fun h ↦
  TNorm.drastic_ne_godel (by rw [← toTNorm_drastic, ← toTNorm_godel, h])

end SNorm

/-- There exists a binary operation on $[0, 1]$ satisfying `IsTNorm`. -/
lemma exists_isTNorm : ∃ T : unitInterval → unitInterval → unitInterval, IsTNorm T :=
  ⟨TNorm.godel, TNorm.godel.isTNorm⟩

/-- Not every binary operation on $[0, 1]$ satisfies `IsTNorm`. -/
lemma exists_not_isTNorm : ∃ T : unitInterval → unitInterval → unitInterval, ¬ IsTNorm T := by
  refine ⟨fun _ _ ↦ 1, ?_⟩; rw [isTNorm_iff]; rintro ⟨-, -, -, h1⟩; exact zero_ne_one (h1 0).symm

/-- There exists a binary operation on $[0, 1]$ satisfying `IsSNorm`. -/
lemma exists_isSNorm : ∃ S : unitInterval → unitInterval → unitInterval, IsSNorm S :=
  ⟨SNorm.godel, SNorm.godel.isSNorm⟩

/-- Not every binary operation on $[0, 1]$ satisfies `IsSNorm`. -/
lemma exists_not_isSNorm : ∃ S : unitInterval → unitInterval → unitInterval, ¬ IsSNorm S :=
  ⟨drasticSNormLiteral, not_isSNorm_drasticSNormLiteral⟩

/-- There exists a De Morgan dual pair of binary operations on $[0, 1]$. -/
lemma exists_isDualTSNorm : ∃ T S : unitInterval → unitInterval → unitInterval, IsDualTSNorm T S :=
  ⟨TNorm.godel, SNorm.godel, isDualTSNorm_godel⟩

/-- Not every pair of binary operations on $[0, 1]$ is De Morgan dual. -/
lemma exists_not_isDualTSNorm :
    ∃ T S : unitInterval → unitInterval → unitInterval, ¬ IsDualTSNorm T S :=
  ⟨TNorm.drastic, drasticSNormLiteral, not_isDualTSNorm_drastic_drasticSNormLiteral⟩

end InequalitiesAndBounds
