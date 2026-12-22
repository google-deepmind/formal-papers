module

public import PaperLib.AlgebraicGeometry.EllipticCurve.SpecialAut
public import Mathlib.FieldTheory.IsSepClosed
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalPairModel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Twist.Classification

import TauCeti.Algebra.Ring.TwoPowMulThreePow

/-!
# Explicit Short Weierstrass Twists and $K$-Isomorphism Classification

This module formalizes Silverman's explicit twist parameterization and $K$-isomorphism
classification for elliptic curves over fields of characteristic different from $2$ and $3$
(Silverman, *The Arithmetic of Elliptic Curves*, Proposition X.5.4 and Corollary X.5.4.1), together
with functoriality, injectivity, and exact integral short-equation height scaling for explicit
short twists.

## Main declarations

- `WeierstrassCurve.twistDegree`, `WeierstrassCurve.twistHeightExp`,
  `WeierstrassCurve.twistHeightExp_mul_twistDegree`: twist degree $n(j) \in \{2, 4, 6\}$ and
  height exponent $m(j) \in \{2, 3, 6\}$ satisfying $m(j) \, n(j) = 12$.
- `WeierstrassCurve.shortTwist`, `WeierstrassCurve.instIsShortNFShortTwist`,
  `WeierstrassCurve.map_shortTwist`, `WeierstrassCurve.baseChange_shortTwist`,
  `WeierstrassCurve.isElliptic_shortTwist`, `WeierstrassCurve.j_shortTwist`,
  `WeierstrassCurve.shortTwist_injective`, `WeierstrassCurve.shortEquationHeight_shortTwist`:
  explicit short Weierstrass twist, base-change functoriality, $j$-invariance, injectivity over
  integral domains, and exact integral short-equation height scaling.
- `WeierstrassCurve.exists_scaleHom_smul_shortTwist_baseChange_eq`,
  `WeierstrassCurve.exists_variableChange_shortTwist_eq_iff`,
  `WeierstrassCurve.exists_variableChange_shortTwist_eq_of_j_eq`,
  `WeierstrassCurve.shortPointedTwist`, `WeierstrassCurve.pointedTwistShortEquiv`,
  `WeierstrassCurve.pointedTwistEquivQuotientPow`: Silverman's Proposition X.5.4 classifying
  $K$-isomorphism classes of twists and `PointedTwist E (SeparableClosure K)` by
  $K^\times / (K^\times)^{n(j(E))}$.
- `WeierstrassCurve.shortOfJ`, `WeierstrassCurve.silvermanTwistSetoid`,
  `WeierstrassCurve.ellipticIsoSetoid`,
  `WeierstrassCurve.ellipticIsoQuotientEquivSilvermanTwistQuotient`: Silverman's Corollary X.5.4.1
  classifying global $K$-isomorphism classes of elliptic curves by $(K \times K^\times) / {\sim}$,
  preserving the $j$-invariant, together with rational quartic, sextic, and quadratic witnesses.

## References

* Adrian Barquero-Sanchez, Jimmy Calvo-Monge, *The density and distribution of CM elliptic
  curves over $\mathbb{Q}$*, arXiv:2411.13526 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace WeierstrassCurve

/-! ### 1. Twist Degree $n(j)$ and Equation-Height Exponent $m(j)$ -/

section TwistDegree

variable {K : Type*} [Ring K]

/-- For $j \in K$, the twist degree $n(j)$ of an elliptic curve of modular invariant $j$:
$n(0) = 6$, $n(1728) = 4$ (when $1728 \ne 0$), and $n(j) = 2$ for $j \notin \{0, 1728\}$. -/
noncomputable def twistDegree (j : K) : ℕ := by
  classical
  exact if j = 0 then 6 else if j = 1728 then 4 else 2

/-- Unfolding identity for `twistDegree` with classical decidability. -/
theorem twistDegree_def (j : K) :
    twistDegree j = @ite ℕ (j = 0) (Classical.propDecidable _) 6
      (@ite ℕ (j = 1728) (Classical.propDecidable _) 4 2) := by
  unfold twistDegree
  congr!

/-- At $j = 0$, the twist degree equals $6$. -/
@[simp, grind =]
theorem twistDegree_zero : twistDegree (0 : K) = 6 := by simp [twistDegree]

/-- At $j = 1728$, the twist degree equals $4$ whenever $(1728 : K) \ne 0$. -/
@[simp, grind =]
theorem twistDegree_1728 (h1728 : (1728 : K) ≠ 0) : twistDegree (1728 : K) = 4 := by
  simp [twistDegree, h1728]

/-- Over a ring without zero divisors in which $2 \ne 0$ and $3 \ne 0$, the twist degree at
$j = 1728$ equals $4$. -/
theorem twistDegree_1728_of_ne_zero [NoZeroDivisors K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    twistDegree (1728 : K) = 4 :=
  twistDegree_1728 <| by
    rw [show (1728 : K) = 2 ^ 6 * 3 ^ 3 by norm_num]
    exact mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 3 h3)

/-- Away from $j = 0$ and $j = 1728$, the twist degree equals $2$. -/
@[simp, grind =]
theorem twistDegree_of_ne {j : K} (hj0 : j ≠ 0) (hj1728 : j ≠ 1728) : twistDegree j = 2 := by
  simp [twistDegree, hj0, hj1728]

/-- For every $j \in K$, `twistDegree j` is even. -/
theorem even_twistDegree (j : K) : Even (twistDegree j) := by
  classical simp only [twistDegree]; split_ifs <;> decide

/-- For every $j \in K$, $2 \le \text{twistDegree } j$. -/
theorem two_le_twistDegree (j : K) : 2 ≤ twistDegree j := by
  classical simp only [twistDegree]; split_ifs <;> omega

/-- For every $j \in K$, $1 \le \text{twistDegree } j$. -/
theorem one_le_twistDegree (j : K) : 1 ≤ twistDegree j :=
  le_trans (by decide : 1 ≤ 2) (two_le_twistDegree j)

/-- Injective ring homomorphisms preserve `twistDegree`. -/
theorem twistDegree_map {L : Type*} [Ring L] {f : K →+* L} (hf : Function.Injective f) (j : K) :
    twistDegree (f j) = twistDegree j := by
  classical
  have h0 : f j = 0 ↔ j = 0 := by rw [← map_zero f, hf.eq_iff]
  have h1728 : f j = 1728 ↔ j = 1728 := by rw [← map_ofNat f 1728, hf.eq_iff]
  simp only [twistDegree, h0, h1728]

/-- For $j \in K$, the short-twist equation-height exponent $m(j) = 12 / n(j)$:
$m(0) = 2$, $m(1728) = 3$ (when $1728 \ne 0$), and $m(j) = 6$ for $j \notin \{0, 1728\}$. -/
noncomputable def twistHeightExp (j : K) : ℕ := by
  classical
  exact if j = 0 then 2 else if j = 1728 then 3 else 6

/-- Unfolding identity for `twistHeightExp` with classical decidability. -/
theorem twistHeightExp_def (j : K) :
    twistHeightExp j = @ite ℕ (j = 0) (Classical.propDecidable _) 2
      (@ite ℕ (j = 1728) (Classical.propDecidable _) 3 6) := by
  unfold twistHeightExp
  congr!

/-- At $j = 0$, the short-twist height exponent equals $2$. -/
@[simp, grind =]
theorem twistHeightExp_zero : twistHeightExp (0 : K) = 2 := by simp [twistHeightExp]

/-- At $j = 1728$, the short-twist height exponent equals $3$ whenever $(1728 : K) \ne 0$. -/
@[simp, grind =]
theorem twistHeightExp_1728 (h1728 : (1728 : K) ≠ 0) : twistHeightExp (1728 : K) = 3 := by
  simp [twistHeightExp, h1728]

/-- Over a ring without zero divisors in which $2 \ne 0$ and $3 \ne 0$, the height exponent at
$j = 1728$ equals $3$. -/
theorem twistHeightExp_1728_of_ne_zero [NoZeroDivisors K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    twistHeightExp (1728 : K) = 3 :=
  twistHeightExp_1728 <| by
    rw [show (1728 : K) = 2 ^ 6 * 3 ^ 3 by norm_num]
    exact mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 3 h3)

/-- Away from $j = 0$ and $j = 1728$, the short-twist height exponent equals $6$. -/
@[simp, grind =]
theorem twistHeightExp_of_ne {j : K} (hj0 : j ≠ 0) (hj1728 : j ≠ 1728) : twistHeightExp j = 6 := by
  simp [twistHeightExp, hj0, hj1728]

/-- For every $j \in K$, $2 \le \text{twistHeightExp } j$. -/
theorem two_le_twistHeightExp (j : K) : 2 ≤ twistHeightExp j := by
  classical simp only [twistHeightExp]; split_ifs <;> omega

/-- For every $j \in K$, the product `twistHeightExp j * twistDegree j` equals $12$. -/
@[simp, grind =]
theorem twistHeightExp_mul_twistDegree (j : K) : twistHeightExp j * twistDegree j = 12 := by
  classical simp only [twistHeightExp, twistDegree]; split_ifs <;> rfl

/-- Commuted form of `twistHeightExp_mul_twistDegree`. -/
@[simp, grind =]
theorem twistDegree_mul_twistHeightExp (j : K) : twistDegree j * twistHeightExp j = 12 := by
  rw [mul_comm, twistHeightExp_mul_twistDegree]

/-- Dividing $12$ by `twistHeightExp j` recovers `twistDegree j` unconditionally. -/
@[simp, grind =]
theorem twelve_div_twistHeightExp (j : K) : 12 / twistHeightExp j = twistDegree j := by
  have hpos : 0 < twistHeightExp j := lt_of_lt_of_le (by decide : 0 < 2) (two_le_twistHeightExp j)
  rw [← twistHeightExp_mul_twistDegree j, Nat.mul_div_cancel_left _ hpos]

/-- Injective ring homomorphisms preserve `twistHeightExp`. -/
theorem twistHeightExp_map {L : Type*} [Ring L] {f : K →+* L} (hf : Function.Injective f) (j : K) :
    twistHeightExp (f j) = twistHeightExp j := by
  classical
  have h0 : f j = 0 ↔ j = 0 := by rw [← map_zero f, hf.eq_iff]
  have h1728 : f j = 1728 ↔ j = 1728 := by rw [← map_ofNat f 1728, hf.eq_iff]
  simp only [twistHeightExp, h0, h1728]

end TwistDegree

/-! ### 2. Explicit Short Weierstrass Twist `shortTwist` and Integral Height Scaling -/

section ShortTwistCommRing

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Explicit short Weierstrass twist of `W` by `D`:
- `shortCurve 0 (D * W.a₆)` if `W.a₄ = 0`,
- `shortCurve (D * W.a₄) 0` if `W.a₄ ≠ 0` and `W.a₆ = 0`,
- `shortCurve (D ^ 2 * W.a₄) (D ^ 3 * W.a₆)` if `W.a₄ ≠ 0` and `W.a₆ ≠ 0`. -/
noncomputable def shortTwist (W : WeierstrassCurve R) (D : R) : WeierstrassCurve R := by
  classical
  exact if W.a₄ = 0 then shortCurve 0 (D * W.a₆)
    else if W.a₆ = 0 then shortCurve (D * W.a₄) 0
    else shortCurve (D ^ 2 * W.a₄) (D ^ 3 * W.a₆)

/-- Unfolding identity for `shortTwist` with classical decidability. -/
theorem shortTwist_def (W : WeierstrassCurve R) (D : R) :
    W.shortTwist D = @ite _ (W.a₄ = 0) (Classical.propDecidable _) (shortCurve 0 (D * W.a₆))
      (@ite _ (W.a₆ = 0) (Classical.propDecidable _) (shortCurve (D * W.a₄) 0)
        (shortCurve (D ^ 2 * W.a₄) (D ^ 3 * W.a₆))) := by
  unfold shortTwist
  congr!

/-- Every `W.shortTwist D` is in short Weierstrass normal form. -/
instance instIsShortNFShortTwist (W : WeierstrassCurve R) (D : R) :
    (W.shortTwist D).IsShortNF := by
  classical simp only [shortTwist]; split_ifs <;> infer_instance

/-- When `W.a₄ = 0`, `W.shortTwist D` is `shortCurve 0 (D * W.a₆)`. -/
theorem shortTwist_of_a₄_eq_zero {W : WeierstrassCurve R} (h₄ : W.a₄ = 0) (D : R) :
    W.shortTwist D = shortCurve 0 (D * W.a₆) := by
  simp [shortTwist, h₄]

/-- When `W.a₆ = 0`, `W.shortTwist D` is `shortCurve (D * W.a₄) 0`. -/
theorem shortTwist_of_a₆_eq_zero {W : WeierstrassCurve R} (h₆ : W.a₆ = 0) (D : R) :
    W.shortTwist D = shortCurve (D * W.a₄) 0 := by
  classical
  simp only [shortTwist, h₆, ↓reduceIte, mul_zero]
  split_ifs with h₄ <;> simp [h₄]

/-- When `W.a₄ ≠ 0` and `W.a₆ ≠ 0`, `W.shortTwist D` is `shortCurve (D ^ 2 * W.a₄) (D ^ 3 * W.a₆)`.
-/
theorem shortTwist_of_a₄_ne_zero_of_a₆_ne_zero {W : WeierstrassCurve R} (h₄ : W.a₄ ≠ 0)
    (h₆ : W.a₆ ≠ 0) (D : R) :
    W.shortTwist D = shortCurve (D ^ 2 * W.a₄) (D ^ 3 * W.a₆) := by
  simp [shortTwist, h₄, h₆]

/-- Twisting a short Weierstrass curve by `1` leaves it unchanged. -/
@[simp, grind =]
theorem shortTwist_one (W : WeierstrassCurve R) [W.IsShortNF] : W.shortTwist 1 = W := by
  classical
  simp only [shortTwist, one_pow, one_mul]
  split_ifs with h₄ h₆
  · rw [← h₄, shortCurve_a₄_a₆]
  · rw [← h₆, shortCurve_a₄_a₆]
  · exact shortCurve_a₄_a₆ W

/-- Twisting any Weierstrass curve by `0` gives the cuspidal short equation `shortCurve 0 0`. -/
@[simp, grind =]
theorem shortTwist_zero (W : WeierstrassCurve R) : W.shortTwist 0 = shortCurve 0 0 := by
  classical simp only [shortTwist]; split_ifs <;> simp

/-- Iterated short twisting by a unit `D₁ : Rˣ` and any `D₂ : R` composes multiplicatively. -/
@[simp, grind =]
theorem shortTwist_shortTwist_units (W : WeierstrassCurve R) (D₁ : Rˣ) (D₂ : R) :
    (W.shortTwist (D₁ : R)).shortTwist D₂ = W.shortTwist ((D₁ : R) * D₂) := by
  by_cases h₄ : W.a₄ = 0
  · rw [shortTwist_of_a₄_eq_zero h₄, shortTwist_of_a₄_eq_zero (shortCurve_a₄ _ _),
      shortTwist_of_a₄_eq_zero h₄, shortCurve_a₆]
    congr 1; ring
  · by_cases h₆ : W.a₆ = 0
    · rw [shortTwist_of_a₆_eq_zero h₆, shortTwist_of_a₆_eq_zero (shortCurve_a₆ _ _),
        shortTwist_of_a₆_eq_zero h₆, shortCurve_a₄]
      congr 1; ring
    · have hD₁₄ : (D₁ : R) ^ 2 * W.a₄ ≠ 0 := mt (D₁.isUnit.pow 2).mul_right_eq_zero.mp h₄
      have hD₁₆ : (D₁ : R) ^ 3 * W.a₆ ≠ 0 := mt (D₁.isUnit.pow 3).mul_right_eq_zero.mp h₆
      rw [shortTwist_of_a₄_ne_zero_of_a₆_ne_zero h₄ h₆,
        shortTwist_of_a₄_ne_zero_of_a₆_ne_zero h₄ h₆,
        shortTwist_of_a₄_ne_zero_of_a₆_ne_zero (by simpa using hD₁₄) (by simpa using hD₁₆),
        shortCurve_a₄, shortCurve_a₆]
      congr 1 <;> ring

/-- Injective ring homomorphisms commute with `shortTwist`. -/
theorem map_shortTwist {f : R →+* S} (hf : Function.Injective f) (W : WeierstrassCurve R) (D : R) :
    (W.shortTwist D).map f = (W.map f).shortTwist (f D) := by
  classical
  have h₄ : (W.map f).a₄ = 0 ↔ W.a₄ = 0 := by rw [map_a₄, ← map_zero f, hf.eq_iff]
  have h₆ : (W.map f).a₆ = 0 ↔ W.a₆ = 0 := by rw [map_a₆, ← map_zero f, hf.eq_iff]
  simp only [shortTwist, h₄, h₆]
  split_ifs <;> simp

/-- Base change along an injective `algebraMap` commutes with `shortTwist`. -/
theorem baseChange_shortTwist [Algebra R S] (hRS : Function.Injective (algebraMap R S))
    (W : WeierstrassCurve R) (D : R) :
    (W.shortTwist D).baseChange S = (W.baseChange S).shortTwist (algebraMap R S D) :=
  map_shortTwist hRS W D

/-- Twisting an elliptic short Weierstrass curve over a commutative ring by a unit preserves
ellipticity. -/
instance instIsEllipticShortTwistUnits (W : WeierstrassCurve R) [W.IsShortNF] [W.IsElliptic]
    (D : Rˣ) : (W.shortTwist (D : R)).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  by_cases h₄ : W.a₄ = 0
  · have hΔ : (W.shortTwist (D : R)).Δ = (D : R) ^ 2 * W.Δ := by
      rw [shortTwist_of_a₄_eq_zero h₄, Δ_of_isShortNF, W.Δ_of_isShortNF, h₄, shortCurve_a₄,
        shortCurve_a₆]
      ring
    rw [hΔ]; exact (D.isUnit.pow 2).mul W.isUnit_Δ
  · by_cases h₆ : W.a₆ = 0
    · have hΔ : (W.shortTwist (D : R)).Δ = (D : R) ^ 3 * W.Δ := by
        rw [shortTwist_of_a₆_eq_zero h₆, Δ_of_isShortNF, W.Δ_of_isShortNF, h₆, shortCurve_a₄,
          shortCurve_a₆]
        ring
      rw [hΔ]; exact (D.isUnit.pow 3).mul W.isUnit_Δ
    · have hΔ : (W.shortTwist (D : R)).Δ = (D : R) ^ 6 * W.Δ := by
        rw [shortTwist_of_a₄_ne_zero_of_a₆_ne_zero h₄ h₆, Δ_of_isShortNF, W.Δ_of_isShortNF,
          shortCurve_a₄, shortCurve_a₆]
        ring
      rw [hΔ]; exact (D.isUnit.pow 6).mul W.isUnit_Δ

end ShortTwistCommRing

section ShortTwistField

variable {K : Type*} [Field K]

private lemma a₄_eq_zero_iff_j_eq_zero (W : WeierstrassCurve K) [W.IsShortNF] [W.IsElliptic]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    W.a₄ = 0 ↔ W.j = 0 := by
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  let _ : Invertible (3 : K) := invertibleOfNonzero h3
  have h48 : (-48 : K) ≠ 0 := neg_ne_zero.mpr <|
    TauCeti.ne_zero_of_eq_two_pow_mul_three_pow (m := 4) (n := 1) (by norm_num)
  rw [W.j_eq_zero_iff, W.c₄_of_isShortNF, mul_eq_zero, or_iff_right h48]

private lemma a₆_eq_zero_iff_j_eq_1728 (W : WeierstrassCurve K) [W.IsShortNF] [W.IsElliptic]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    W.a₆ = 0 ↔ W.j = 1728 := by
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  let _ : Invertible (3 : K) := invertibleOfNonzero h3
  have h864 : (-864 : K) ≠ 0 := neg_ne_zero.mpr <|
    TauCeti.ne_zero_of_eq_two_pow_mul_three_pow (m := 5) (n := 3) (by norm_num)
  rw [W.j_eq_1728_iff, W.c₆_of_isShortNF, mul_eq_zero, or_iff_right h864]

private lemma a₄_ne_zero_or_a₆_ne_zero_of_isShortNF {R : Type*} [CommRing R] [Nontrivial R]
    (W : WeierstrassCurve R) [W.IsShortNF] [W.IsElliptic] :
    W.a₄ ≠ 0 ∨ W.a₆ ≠ 0 := by
  by_contra! h
  exact W.isUnit_Δ.ne_zero (by rw [W.Δ_of_isShortNF, h.1, h.2]; norm_num)

/-- Over a field of characteristic different from $2$ and $3$, an elliptic short Weierstrass curve
with $j(W) = 0$ has explicit short twist `shortCurve 0 (D * W.a₆)`. -/
theorem shortTwist_of_j_eq_zero (W : WeierstrassCurve K) [W.IsShortNF] [W.IsElliptic]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hj : W.j = 0) (D : K) :
    W.shortTwist D = shortCurve 0 (D * W.a₆) :=
  shortTwist_of_a₄_eq_zero ((a₄_eq_zero_iff_j_eq_zero W h2 h3).mpr hj) D

/-- Over a field of characteristic different from $2$ and $3$, an elliptic short Weierstrass curve
with $j(W) = 1728$ has explicit short twist `shortCurve (D * W.a₄) 0`. -/
theorem shortTwist_of_j_eq_1728 (W : WeierstrassCurve K) [W.IsShortNF] [W.IsElliptic]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hj : W.j = 1728) (D : K) :
    W.shortTwist D = shortCurve (D * W.a₄) 0 :=
  shortTwist_of_a₆_eq_zero ((a₆_eq_zero_iff_j_eq_1728 W h2 h3).mpr hj) D

/-- Over a field of characteristic different from $2$ and $3$, an elliptic short Weierstrass curve
with $j(W) \notin \{0, 1728\}$ has explicit short twist
`shortCurve (D ^ 2 * W.a₄) (D ^ 3 * W.a₆)`. -/
theorem shortTwist_of_j_ne (W : WeierstrassCurve K) [W.IsShortNF] [W.IsElliptic]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hj0 : W.j ≠ 0) (hj1728 : W.j ≠ 1728) (D : K) :
    W.shortTwist D = shortCurve (D ^ 2 * W.a₄) (D ^ 3 * W.a₆) :=
  shortTwist_of_a₄_ne_zero_of_a₆_ne_zero
    (mt (a₄_eq_zero_iff_j_eq_zero W h2 h3).mp hj0)
    (mt (a₆_eq_zero_iff_j_eq_1728 W h2 h3).mp hj1728) D

/-- Over a field of characteristic different from $2$ and $3$, `shortTwist D` scales the
discriminant of an elliptic short Weierstrass curve by `D ^ twistHeightExp W.j`. -/
theorem Δ_shortTwist (W : WeierstrassCurve K) [W.IsShortNF] [W.IsElliptic]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (D : K) :
    (W.shortTwist D).Δ = D ^ twistHeightExp W.j * W.Δ := by
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  let _ : Invertible (3 : K) := invertibleOfNonzero h3
  have h1728 : (1728 : K) ≠ 0 :=
    TauCeti.ne_zero_of_eq_two_pow_mul_three_pow (m := 6) (n := 3) (by norm_num)
  by_cases hj0 : W.j = 0
  · have h₄ : W.a₄ = 0 := (a₄_eq_zero_iff_j_eq_zero W h2 h3).mpr hj0
    rw [shortTwist_of_j_eq_zero W h2 h3 hj0, hj0, twistHeightExp_zero, Δ_of_isShortNF,
      W.Δ_of_isShortNF, h₄, shortCurve_a₄, shortCurve_a₆]; ring
  · by_cases hj1728 : W.j = 1728
    · have h₆ : W.a₆ = 0 := (a₆_eq_zero_iff_j_eq_1728 W h2 h3).mpr hj1728
      rw [shortTwist_of_j_eq_1728 W h2 h3 hj1728, hj1728, twistHeightExp_1728 h1728,
        Δ_of_isShortNF, W.Δ_of_isShortNF, h₆, shortCurve_a₄, shortCurve_a₆]; ring
    · rw [shortTwist_of_j_ne W h2 h3 hj0 hj1728, twistHeightExp_of_ne hj0 hj1728,
        Δ_of_isShortNF, W.Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆]; ring

/-- Twisting an elliptic short Weierstrass curve over a field by any nonzero `D` preserves
ellipticity. -/
theorem isElliptic_shortTwist (W : WeierstrassCurve K) [W.IsShortNF] [W.IsElliptic]
    {D : K} (hD : D ≠ 0) : (W.shortTwist D).IsElliptic :=
  W.instIsEllipticShortTwistUnits (Units.mk0 D hD)

/-- Whenever `W.shortTwist D` is elliptic, its $j$-invariant coincides with `W.j`. -/
@[simp, grind =]
theorem j_shortTwist (W : WeierstrassCurve K) [W.IsShortNF] [W.IsElliptic] (D : K)
    [(W.shortTwist D).IsElliptic] :
    (W.shortTwist D).j = W.j := by
  have hD : D ≠ 0 := by
    rintro rfl
    exact (W.shortTwist 0).isUnit_Δ.ne_zero
      (by rw [shortTwist_zero, Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆]; norm_num)
  have hΔ0 : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  by_cases h₄ : W.a₄ = 0
  · rw [W.j_eq, (W.shortTwist D).j_eq, shortTwist_of_a₄_eq_zero h₄, c₄_of_isShortNF,
      W.c₄_of_isShortNF, h₄, shortCurve_a₄]; simp
  · by_cases h₆ : W.a₆ = 0
    · have hΔ : (W.shortTwist D).Δ = D ^ 3 * W.Δ := by
        rw [shortTwist_of_a₆_eq_zero h₆, Δ_of_isShortNF, W.Δ_of_isShortNF, h₆, shortCurve_a₄,
          shortCurve_a₆]; ring
      have hc₄ : (W.shortTwist D).c₄ = D * W.c₄ := by
        rw [shortTwist_of_a₆_eq_zero h₆, c₄_of_isShortNF, W.c₄_of_isShortNF, shortCurve_a₄]; ring
      rw [(W.shortTwist D).j_eq, W.j_eq, hΔ, hc₄]; field_simp
    · have hΔ : (W.shortTwist D).Δ = D ^ 6 * W.Δ := by
        rw [shortTwist_of_a₄_ne_zero_of_a₆_ne_zero h₄ h₆, Δ_of_isShortNF, W.Δ_of_isShortNF,
          shortCurve_a₄, shortCurve_a₆]; ring
      have hc₄ : (W.shortTwist D).c₄ = D ^ 2 * W.c₄ := by
        rw [shortTwist_of_a₄_ne_zero_of_a₆_ne_zero h₄ h₆, c₄_of_isShortNF, W.c₄_of_isShortNF,
          shortCurve_a₄]; ring
      rw [(W.shortTwist D).j_eq, W.j_eq, hΔ, hc₄]; field_simp

/-- Explicit `D ≠ 0` form of `j_shortTwist` equipping `W.shortTwist D` with
`isElliptic_shortTwist`. -/
theorem j_shortTwist_of_ne_zero (W : WeierstrassCurve K) [W.IsShortNF] [W.IsElliptic]
    {D : K} (hD : D ≠ 0) :
    @WeierstrassCurve.j K _ (W.shortTwist D) (W.isElliptic_shortTwist hD) = W.j := by
  let _ : (W.shortTwist D).IsElliptic := W.isElliptic_shortTwist hD
  exact W.j_shortTwist D

end ShortTwistField

section ShortTwistDomainAndHeight

/-- Over an integral domain `R`, if `W.a₄ ≠ 0` or `W.a₆ ≠ 0`, then `W.shortTwist` is injective. -/
theorem shortTwist_injective {R : Type*} [CommRing R] [IsDomain R] {W : WeierstrassCurve R}
    (hW : W.a₄ ≠ 0 ∨ W.a₆ ≠ 0) : Function.Injective W.shortTwist := by
  intro D₁ D₂ h
  by_cases h₄ : W.a₄ = 0
  · have h₆ : W.a₆ ≠ 0 := hW.resolve_left (not_not.mpr h₄)
    have ha₆ := congrArg a₆ h
    rw [shortTwist_of_a₄_eq_zero h₄, shortTwist_of_a₄_eq_zero h₄, shortCurve_a₆,
      shortCurve_a₆] at ha₆
    exact mul_right_cancel₀ h₆ ha₆
  · by_cases h₆ : W.a₆ = 0
    · have ha₄ := congrArg a₄ h
      rw [shortTwist_of_a₆_eq_zero h₆, shortTwist_of_a₆_eq_zero h₆, shortCurve_a₄,
        shortCurve_a₄] at ha₄
      exact mul_right_cancel₀ h₄ ha₄
    · have ha₄ := congrArg a₄ h
      have ha₆ := congrArg a₆ h
      rw [shortTwist_of_a₄_ne_zero_of_a₆_ne_zero h₄ h₆,
        shortTwist_of_a₄_ne_zero_of_a₆_ne_zero h₄ h₆, shortCurve_a₄, shortCurve_a₄] at ha₄
      rw [shortTwist_of_a₄_ne_zero_of_a₆_ne_zero h₄ h₆,
        shortTwist_of_a₄_ne_zero_of_a₆_ne_zero h₄ h₆, shortCurve_a₆, shortCurve_a₆] at ha₆
      have hsq : D₁ ^ 2 = D₂ ^ 2 := mul_right_cancel₀ h₄ ha₄
      have hcube : D₁ ^ 3 = D₂ ^ 3 := mul_right_cancel₀ h₆ ha₆
      by_cases hD₂ : D₂ = 0
      · rw [hD₂, zero_pow two_ne_zero, sq_eq_zero_iff] at hsq
        exact hsq.trans hD₂.symm
      · apply mul_right_cancel₀ (pow_ne_zero 2 hD₂)
        linear_combination hcube - D₁ * hsq

/-- Over an integral domain `R` admitting an algebra map to a field `K` on which `W.baseChange K`
is elliptic, `W.shortTwist` is injective for every short Weierstrass curve `W`. -/
theorem shortTwist_injective_of_isElliptic_baseChange {R K : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] (W : WeierstrassCurve R) [W.IsShortNF] [(W.baseChange K).IsElliptic] :
    Function.Injective W.shortTwist := by
  refine shortTwist_injective ?_
  rcases a₄_ne_zero_or_a₆_ne_zero_of_isShortNF (W.baseChange K) with h₄ | h₆
  · exact .inl fun h ↦ h₄ (by simp [baseChange, h])
  · exact .inr fun h ↦ h₆ (by simp [baseChange, h])

/-- **Exact integral short-equation height scaling**: for any short Weierstrass curve `W` over `ℤ`
whose base change `W.baseChange ℚ` is elliptic and any `D : ℤ`,
`shortEquationHeight (W.shortTwist D)` equals
`D.natAbs ^ twistHeightExp (W.baseChange ℚ).j * W.shortEquationHeight`. -/
@[grind =]
theorem shortEquationHeight_shortTwist (W : WeierstrassCurve ℤ) [W.IsShortNF]
    [(W.baseChange ℚ).IsElliptic] (D : ℤ) :
    (W.shortTwist D).shortEquationHeight =
      D.natAbs ^ twistHeightExp (W.baseChange ℚ).j * W.shortEquationHeight := by
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have h3 : (3 : ℚ) ≠ 0 := by norm_num
  have h1728 : (1728 : ℚ) ≠ 0 := by norm_num
  by_cases h₄ : W.a₄ = 0
  · have hj0 : (W.baseChange ℚ).j = 0 :=
      (a₄_eq_zero_iff_j_eq_zero (W.baseChange ℚ) h2 h3).mp (by simp [baseChange, h₄])
    rw [shortTwist_of_a₄_eq_zero h₄, hj0, twistHeightExp_zero, shortEquationHeight_def,
      shortEquationHeight_def, h₄, shortCurve_a₄, shortCurve_a₆, Int.natAbs_zero,
      Int.natAbs_mul, zero_pow three_ne_zero, mul_zero, Nat.zero_max, Nat.zero_max]; ring
  · by_cases h₆ : W.a₆ = 0
    · have hj1728 : (W.baseChange ℚ).j = 1728 :=
        (a₆_eq_zero_iff_j_eq_1728 (W.baseChange ℚ) h2 h3).mp (by simp [baseChange, h₆])
      rw [shortTwist_of_a₆_eq_zero h₆, hj1728, twistHeightExp_1728 h1728, shortEquationHeight_def,
        shortEquationHeight_def, h₆, shortCurve_a₄, shortCurve_a₆, Int.natAbs_zero,
        Int.natAbs_mul, zero_pow two_ne_zero, mul_zero, Nat.max_zero, Nat.max_zero]; ring
    · have hj0 : (W.baseChange ℚ).j ≠ 0 :=
        mt (a₄_eq_zero_iff_j_eq_zero (W.baseChange ℚ) h2 h3).mpr (by simpa [baseChange] using h₄)
      have hj1728 : (W.baseChange ℚ).j ≠ 1728 :=
        mt (a₆_eq_zero_iff_j_eq_1728 (W.baseChange ℚ) h2 h3).mpr (by simpa [baseChange] using h₆)
      rw [shortTwist_of_a₄_ne_zero_of_a₆_ne_zero h₄ h₆, twistHeightExp_of_ne hj0 hj1728,
        shortEquationHeight_def, shortEquationHeight_def, shortCurve_a₄, shortCurve_a₆,
        Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
      have hA : 4 * (D.natAbs ^ 2 * W.a₄.natAbs) ^ 3 = D.natAbs ^ 6 * (4 * W.a₄.natAbs ^ 3) := by
        ring
      have hB : 27 * (D.natAbs ^ 3 * W.a₆.natAbs) ^ 2 = D.natAbs ^ 6 * (27 * W.a₆.natAbs ^ 2) := by
        ring
      rw [hA, hB, Nat.mul_max_mul_left]

end ShortTwistDomainAndHeight

/-! ### 3. Silverman Proposition X.5.4: Pointed Twists in Characteristic $\ne 2, 3$ -/

section SilvermanPropX54

variable {K : Type*} [Field K]

private lemma baseChange_j {L : Type*} [CommRing L] [Algebra K L] (E : WeierstrassCurve K)
    [E.IsElliptic] : (E.baseChange L).j = algebraMap K L E.j :=
  E.map_j (algebraMap K L)

/-- Over a field `K` with `2 ≠ 0` and `3 ≠ 0`, the pure scaling `scaleHom u` untwists
`E.shortTwist ((u : K) ^ twistDegree E.j)` back to `E`. -/
@[simp]
theorem scaleHom_smul_shortTwist_pow (E : WeierstrassCurve K) [E.IsShortNF] [E.IsElliptic]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (u : Kˣ) :
    VariableChange.scaleHom u • E.shortTwist ((u : K) ^ twistDegree E.j) = E := by
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  let _ : Invertible (3 : K) := invertibleOfNonzero h3
  have h1728 : (1728 : K) ≠ 0 :=
    TauCeti.ne_zero_of_eq_two_pow_mul_three_pow (m := 6) (n := 3) (by norm_num)
  have hu4 : ((u⁻¹ : Kˣ) : K) ^ 4 * (u : K) ^ 4 = 1 := by rw [← mul_pow, Units.inv_mul, one_pow]
  have hu6 : ((u⁻¹ : Kˣ) : K) ^ 6 * (u : K) ^ 6 = 1 := by rw [← mul_pow, Units.inv_mul, one_pow]
  by_cases hj0 : E.j = 0
  · have h₄ : E.a₄ = 0 := (a₄_eq_zero_iff_j_eq_zero E h2 h3).mpr hj0
    rw [shortTwist_of_j_eq_zero E h2 h3 hj0, hj0, twistDegree_zero,
      VariableChange.scaleHom_smul_shortCurve, mul_zero, ← mul_assoc, hu6, one_mul, ← h₄,
      shortCurve_a₄_a₆]
  · by_cases hj1728 : E.j = 1728
    · have h₆ : E.a₆ = 0 := (a₆_eq_zero_iff_j_eq_1728 E h2 h3).mpr hj1728
      rw [shortTwist_of_j_eq_1728 E h2 h3 hj1728, hj1728, twistDegree_1728 h1728,
        VariableChange.scaleHom_smul_shortCurve, mul_zero, ← mul_assoc, hu4, one_mul, ← h₆,
        shortCurve_a₄_a₆]
    · rw [shortTwist_of_j_ne E h2 h3 hj0 hj1728, twistDegree_of_ne hj0 hj1728,
        VariableChange.scaleHom_smul_shortCurve, ← pow_mul, ← pow_mul, ← mul_assoc, ← mul_assoc,
        hu4, hu6, one_mul, one_mul, shortCurve_a₄_a₆]

/-- Over any separably closed `K`-algebra field `Ω` (in particular `SeparableClosure K`), every
short twist `E.shortTwist (D : K)` is trivialised over `Ω` by a pure scaling `scaleHom u` with
`u ^ twistDegree E.j = D`. -/
theorem exists_scaleHom_smul_shortTwist_baseChange_eq {Ω : Type*} [Field Ω] [Algebra K Ω]
    [IsSepClosed Ω] (E : WeierstrassCurve K) [E.IsShortNF] [E.IsElliptic]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (D : Kˣ) :
    ∃ u : Ωˣ, (u : Ω) ^ twistDegree E.j = algebraMap K Ω (D : K) ∧
      VariableChange.scaleHom u • (E.shortTwist (D : K)).baseChange Ω = E.baseChange Ω := by
  have hinj : Function.Injective (algebraMap K Ω) := RingHom.injective _
  have h2Ω : (2 : Ω) ≠ 0 := by
    rw [← map_ofNat (algebraMap K Ω) 2]; exact (map_ne_zero_iff _ hinj).mpr h2
  have h3Ω : (3 : Ω) ≠ 0 := by
    rw [← map_ofNat (algebraMap K Ω) 3]; exact (map_ne_zero_iff _ hinj).mpr h3
  have hnΩ : NeZero ((twistDegree E.j : ℕ) : Ω) := ⟨by
    classical
    simp only [twistDegree]
    split_ifs
    · rw [show ((6 : ℕ) : Ω) = 2 * 3 by norm_num]; exact mul_ne_zero h2Ω h3Ω
    · rw [show ((4 : ℕ) : Ω) = 2 ^ 2 by norm_num]; exact pow_ne_zero 2 h2Ω
    · rw [Nat.cast_two]; exact h2Ω⟩
  obtain ⟨v, hv⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap K Ω (D : K)) (twistDegree E.j)
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [zero_pow (lt_of_lt_of_le (by decide : 0 < 2) (two_le_twistDegree E.j)).ne'] at hv
    exact ((map_ne_zero_iff (algebraMap K Ω) hinj).mpr D.ne_zero) hv.symm
  let u : Ωˣ := Units.mk0 v hv0
  have hu : (u : Ω) ^ twistDegree E.j = algebraMap K Ω (D : K) := hv
  refine ⟨u, hu, ?_⟩
  have hjΩ : twistDegree (E.baseChange Ω).j = twistDegree E.j := by
    rw [baseChange_j, twistDegree_map hinj]
  rw [baseChange_shortTwist hinj, ← hu, ← hjΩ]
  exact scaleHom_smul_shortTwist_pow (E.baseChange Ω) h2Ω h3Ω u

/-- Over a field `K` with `2 ≠ 0` and `3 ≠ 0`, for an elliptic short Weierstrass curve `E` and
`D₁, D₂ : Kˣ`, `E.shortTwist D₁` and `E.shortTwist D₂` are isomorphic over `K` if and only if
`D₁ / D₂ ∈ MonoidHom.range (powMonoidHom (twistDegree E.j))`. -/
theorem exists_variableChange_shortTwist_eq_iff (E : WeierstrassCurve K) [E.IsShortNF]
    [E.IsElliptic] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (D₁ D₂ : Kˣ) :
    (∃ C : VariableChange K, C • E.shortTwist (D₁ : K) = E.shortTwist (D₂ : K)) ↔
      D₁ / D₂ ∈ MonoidHom.range (powMonoidHom (twistDegree E.j)) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  let _ : Invertible (3 : K) := invertibleOfNonzero h3
  have h1728 : (1728 : K) ≠ 0 :=
    TauCeti.ne_zero_of_eq_two_pow_mul_three_pow (m := 6) (n := 3) (by norm_num)
  have h2reg : IsRegular (2 : K) := isRegular_iff_ne_zero.mpr h2
  have h3reg : IsRegular (3 : K) := isRegular_iff_ne_zero.mpr h3
  constructor
  · rintro ⟨C, hC⟩
    have : (C • E.shortTwist (D₁ : K)).IsShortNF := by rw [hC]; infer_instance
    have ha4 := congrArg a₄ hC
    have ha6 := congrArg a₆ hC
    rw [variableChange_a₄_of_isShortNF (E.shortTwist (D₁ : K)) C h2reg] at ha4
    rw [variableChange_a₆_of_isShortNF (E.shortTwist (D₁ : K)) C h2reg h3reg] at ha6
    have hu4 : (C.u : K) ^ 4 * ((C.u⁻¹ : Kˣ) : K) ^ 4 = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    have hu6 : (C.u : K) ^ 6 * ((C.u⁻¹ : Kˣ) : K) ^ 6 = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    by_cases hj0 : E.j = 0
    · have h₄ : E.a₄ = 0 := (a₄_eq_zero_iff_j_eq_zero E h2 h3).mpr hj0
      have h₆ : E.a₆ ≠ 0 := (a₄_ne_zero_or_a₆_ne_zero_of_isShortNF E).resolve_left (not_not.mpr h₄)
      rw [shortTwist_of_j_eq_zero E h2 h3 hj0, shortTwist_of_j_eq_zero E h2 h3 hj0,
        shortCurve_a₆, shortCurve_a₆] at ha6
      have hval : (D₁ : K) = (C.u : K) ^ 6 * (D₂ : K) :=
        mul_right_cancel₀ h₆ (by linear_combination (C.u : K) ^ 6 * ha6 - (D₁ : K) * E.a₆ * hu6)
      rw [hj0, twistDegree_zero]
      exact ⟨C.u, Units.ext (by simp [powMonoidHom_apply, hval])⟩
    · by_cases hj1728 : E.j = 1728
      · have h₄ : E.a₄ ≠ 0 := mt (a₄_eq_zero_iff_j_eq_zero E h2 h3).mp hj0
        rw [shortTwist_of_j_eq_1728 E h2 h3 hj1728, shortTwist_of_j_eq_1728 E h2 h3 hj1728,
          shortCurve_a₄, shortCurve_a₄] at ha4
        have hval : (D₁ : K) = (C.u : K) ^ 4 * (D₂ : K) :=
          mul_right_cancel₀ h₄ (by linear_combination (C.u : K) ^ 4 * ha4 - (D₁ : K) * E.a₄ * hu4)
        rw [hj1728, twistDegree_1728 h1728]
        exact ⟨C.u, Units.ext (by simp [powMonoidHom_apply, hval])⟩
      · have h₄ : E.a₄ ≠ 0 := mt (a₄_eq_zero_iff_j_eq_zero E h2 h3).mp hj0
        have h₆ : E.a₆ ≠ 0 := mt (a₆_eq_zero_iff_j_eq_1728 E h2 h3).mp hj1728
        rw [shortTwist_of_j_ne E h2 h3 hj0 hj1728, shortTwist_of_j_ne E h2 h3 hj0 hj1728,
          shortCurve_a₄, shortCurve_a₄] at ha4
        rw [shortTwist_of_j_ne E h2 h3 hj0 hj1728, shortTwist_of_j_ne E h2 h3 hj0 hj1728,
          shortCurve_a₆, shortCurve_a₆] at ha6
        have hv2 : (D₁ : K) ^ 2 = (C.u : K) ^ 4 * (D₂ : K) ^ 2 :=
          mul_right_cancel₀ h₄
            (by linear_combination (C.u : K) ^ 4 * ha4 - (D₁ : K) ^ 2 * E.a₄ * hu4)
        have hv3 : (D₁ : K) ^ 3 = (C.u : K) ^ 6 * (D₂ : K) ^ 3 :=
          mul_right_cancel₀ h₆
            (by linear_combination (C.u : K) ^ 6 * ha6 - (D₁ : K) ^ 3 * E.a₆ * hu6)
        have hsq : (D₁ / D₂) ^ 2 = C.u ^ 4 :=
          Units.ext (by simp [Units.val_div_eq_div_val, div_pow, hv2])
        have hcube : (D₁ / D₂) ^ 3 = C.u ^ 6 :=
          Units.ext (by simp [Units.val_div_eq_div_val, div_pow, hv3])
        rw [twistDegree_of_ne hj0 hj1728]
        refine ⟨C.u, ?_⟩
        rw [powMonoidHom_apply]
        calc C.u ^ 2 = C.u ^ 6 * (C.u ^ 4)⁻¹ := by group
          _ = (D₁ / D₂) ^ 3 * ((D₁ / D₂) ^ 2)⁻¹ := by rw [← hcube, ← hsq]
          _ = D₁ / D₂ := by group
  · rintro ⟨u, hu⟩
    rw [powMonoidHom_apply] at hu
    have hD₁ : (D₁ : K) = (D₂ : K) * (u : K) ^ twistDegree E.j := by
      have hmul : D₁ = D₂ * u ^ twistDegree E.j := div_eq_iff_eq_mul'.mp hu.symm
      exact_mod_cast hmul
    refine ⟨VariableChange.scaleHom u, ?_⟩
    rw [hD₁, ← shortTwist_shortTwist_units E D₂ ((u : K) ^ twistDegree E.j),
      ← j_shortTwist E (D₂ : K)]
    exact scaleHom_smul_shortTwist_pow (E.shortTwist (D₂ : K)) h2 h3 u

/-- Over a field `K` with `2 ≠ 0` and `3 ≠ 0`, any two elliptic short Weierstrass curves sharing the
same $j$-invariant are related on the nose by `shortTwist` for some `D : Kˣ`. -/
theorem exists_shortTwist_eq_of_isShortNF_of_j_eq (E E' : WeierstrassCurve K)
    [E.IsShortNF] [E.IsElliptic] [E'.IsShortNF] [E'.IsElliptic]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hj : E'.j = E.j) :
    ∃ D : Kˣ, E.shortTwist (D : K) = E' := by
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  let _ : Invertible (3 : K) := invertibleOfNonzero h3
  by_cases hj0 : E.j = 0
  · have hE4 : E.a₄ = 0 := (a₄_eq_zero_iff_j_eq_zero E h2 h3).mpr hj0
    have hE6 : E.a₆ ≠ 0 := (a₄_ne_zero_or_a₆_ne_zero_of_isShortNF E).resolve_left (not_not.mpr hE4)
    have hE'4 : E'.a₄ = 0 := (a₄_eq_zero_iff_j_eq_zero E' h2 h3).mpr (hj.trans hj0)
    have hE'6 : E'.a₆ ≠ 0 :=
      (a₄_ne_zero_or_a₆_ne_zero_of_isShortNF E').resolve_left (not_not.mpr hE'4)
    refine ⟨Units.mk0 (E'.a₆ / E.a₆) (div_ne_zero hE'6 hE6), ?_⟩
    rw [shortTwist_of_j_eq_zero E h2 h3 hj0, Units.val_mk0, div_mul_cancel₀ _ hE6, ← hE'4,
      shortCurve_a₄_a₆]
  · by_cases hj1728 : E.j = 1728
    · have hE4 : E.a₄ ≠ 0 := mt (a₄_eq_zero_iff_j_eq_zero E h2 h3).mp hj0
      have hE'4 : E'.a₄ ≠ 0 := mt (a₄_eq_zero_iff_j_eq_zero E' h2 h3).mp (hj ▸ hj0)
      have hE'6 : E'.a₆ = 0 := (a₆_eq_zero_iff_j_eq_1728 E' h2 h3).mpr (hj.trans hj1728)
      refine ⟨Units.mk0 (E'.a₄ / E.a₄) (div_ne_zero hE'4 hE4), ?_⟩
      rw [shortTwist_of_j_eq_1728 E h2 h3 hj1728, Units.val_mk0, div_mul_cancel₀ _ hE4, ← hE'6,
        shortCurve_a₄_a₆]
    · have hE4 : E.a₄ ≠ 0 := mt (a₄_eq_zero_iff_j_eq_zero E h2 h3).mp hj0
      have hE6 : E.a₆ ≠ 0 := mt (a₆_eq_zero_iff_j_eq_1728 E h2 h3).mp hj1728
      have hE'4 : E'.a₄ ≠ 0 := mt (a₄_eq_zero_iff_j_eq_zero E' h2 h3).mp (hj ▸ hj0)
      have hE'6 : E'.a₆ ≠ 0 := mt (a₆_eq_zero_iff_j_eq_1728 E' h2 h3).mp (hj ▸ hj1728)
      have hrel : E.a₆ ^ 2 * E'.a₄ ^ 3 = E'.a₆ ^ 2 * E.a₄ ^ 3 := by
        have hj' := hj
        rw [E'.j_eq, E.j_eq, inv_mul_eq_div, inv_mul_eq_div,
          div_eq_div_iff E'.isUnit_Δ.ne_zero E.isUnit_Δ.ne_zero] at hj'
        have hc : 1728 * (E'.c₄ ^ 3 * E.Δ) = 1728 * (E.c₄ ^ 3 * E'.Δ) := by rw [hj']
        have hc'' : E.c₆ ^ 2 * E'.c₄ ^ 3 = E'.c₆ ^ 2 * E.c₄ ^ 3 := by
          linear_combination E'.c₄ ^ 3 * E.c_relation - E.c₄ ^ 3 * E'.c_relation - hc
        rw [E.c₄_of_isShortNF, E.c₆_of_isShortNF, E'.c₄_of_isShortNF, E'.c₆_of_isShortNF] at hc''
        have hconst : ((-864 : K) ^ 2 * (-48 : K) ^ 3) ≠ 0 :=
          mul_ne_zero
            (pow_ne_zero 2 (neg_ne_zero.mpr <|
              TauCeti.ne_zero_of_eq_two_pow_mul_three_pow (m := 5) (n := 3) (by norm_num)))
            (pow_ne_zero 3 (neg_ne_zero.mpr <|
              TauCeti.ne_zero_of_eq_two_pow_mul_three_pow (m := 4) (n := 1) (by norm_num)))
        exact mul_left_cancel₀ hconst (by linear_combination hc'')
      let d : K := E'.a₆ * E.a₄ / (E.a₆ * E'.a₄)
      have hd : d ≠ 0 := div_ne_zero (mul_ne_zero hE'6 hE4) (mul_ne_zero hE6 hE'4)
      refine ⟨Units.mk0 d hd, ?_⟩
      rw [shortTwist_of_j_ne E h2 h3 hj0 hj1728, Units.val_mk0]
      have hd4 : d ^ 2 * E.a₄ = E'.a₄ := by
        dsimp only [d]
        rw [div_pow, mul_pow, mul_pow, div_mul_eq_mul_div,
          div_eq_iff (mul_ne_zero (pow_ne_zero 2 hE6) (pow_ne_zero 2 hE'4))]
        linear_combination -hrel
      have hd6 : d ^ 3 * E.a₆ = E'.a₆ := by
        dsimp only [d]
        rw [div_pow, mul_pow, mul_pow, div_mul_eq_mul_div,
          div_eq_iff (mul_ne_zero (pow_ne_zero 3 hE6) (pow_ne_zero 3 hE'4))]
        linear_combination -E'.a₆ * E.a₆ * hrel
      rw [hd4, hd6, shortCurve_a₄_a₆]

/-- Over a field `K` with `2 ≠ 0` and `3 ≠ 0`, for an elliptic short Weierstrass curve `E` and any
elliptic curve `E'` over `K` with `E'.j = E.j`, `E'` is $K$-isomorphic to `E.shortTwist (D : K)`
for some `D : Kˣ`. -/
theorem exists_variableChange_shortTwist_eq_of_j_eq (E E' : WeierstrassCurve K)
    [E.IsShortNF] [E.IsElliptic] [E'.IsElliptic] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hj : E'.j = E.j) :
    ∃ D : Kˣ, ∃ C : VariableChange K, C • E.shortTwist (D : K) = E' := by
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  let _ : Invertible (3 : K) := invertibleOfNonzero h3
  obtain ⟨D, hD⟩ := exists_shortTwist_eq_of_isShortNF_of_j_eq E (E'.toShortNF • E') h2 h3
    (by rw [variableChange_j, hj])
  exact ⟨D, E'.toShortNF⁻¹, by rw [hD, inv_smul_smul]⟩

/-- The pointed-twist class in `PointedTwist E (SeparableClosure K)` represented by
`E.shortTwist (D : K)`. -/
noncomputable def shortPointedTwist (E : WeierstrassCurve K) [E.IsShortNF] [E.IsElliptic]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (D : Kˣ) :
    PointedTwist E (SeparableClosure K) :=
  let htriv := exists_scaleHom_smul_shortTwist_baseChange_eq (Ω := SeparableClosure K) E h2 h3 D
  PointedTwist.mk E (SeparableClosure K) (E.shortTwist (D : K))
    (VariableChange.scaleHom htriv.choose) htriv.choose_spec.2

/-- Definitional unfolding of `shortPointedTwist`. -/
theorem shortPointedTwist_def (E : WeierstrassCurve K) [E.IsShortNF] [E.IsElliptic]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (D : Kˣ) :
    shortPointedTwist E h2 h3 D =
      PointedTwist.mk E (SeparableClosure K) (E.shortTwist (D : K))
        (VariableChange.scaleHom
          (exists_scaleHom_smul_shortTwist_baseChange_eq
            (Ω := SeparableClosure K) E h2 h3 D).choose)
        (exists_scaleHom_smul_shortTwist_baseChange_eq
          (Ω := SeparableClosure K) E h2 h3 D).choose_spec.2 := by
  rfl

/-- `shortPointedTwist E h2 h3 D` agrees with `PointedTwist.mk` for any trivialisation `C` of
`E.shortTwist (D : K)` over `SeparableClosure K`. -/
theorem shortPointedTwist_eq_mk (E : WeierstrassCurve K) [E.IsShortNF] [E.IsElliptic]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (D : Kˣ)
    (C : VariableChange (SeparableClosure K))
    (hC : C • (E.shortTwist (D : K)).baseChange (SeparableClosure K) =
      E.baseChange (SeparableClosure K)) :
    shortPointedTwist E h2 h3 D =
      PointedTwist.mk E (SeparableClosure K) (E.shortTwist (D : K)) C hC := by
  rw [shortPointedTwist_def]
  exact PointedTwist.mk_eq_mk_iff.mpr ⟨1, one_smul _ _⟩

/-- Twisting by `1 : Kˣ` represents the base point `1 : PointedTwist E (SeparableClosure K)`. -/
@[simp]
theorem shortPointedTwist_one (E : WeierstrassCurve K) [E.IsShortNF] [E.IsElliptic]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    shortPointedTwist E h2 h3 1 = 1 := by
  rw [shortPointedTwist_def, PointedTwist.one_def, PointedTwist.mk_eq_mk_iff]
  exact ⟨1, by simp⟩

/-- Every pointed twist of an elliptic short Weierstrass curve `E` split by `SeparableClosure K`
is represented by `E.shortTwist (D : K)` for some `D : Kˣ`. -/
theorem exists_shortPointedTwist_eq (E : WeierstrassCurve K) [E.IsShortNF] [E.IsElliptic]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (T : PointedTwist E (SeparableClosure K)) :
    ∃ D : Kˣ, shortPointedTwist E h2 h3 D = T := by
  induction T using PointedTwist.induction_on with
  | mk V C hC =>
    have hinj : Function.Injective (algebraMap K (SeparableClosure K)) := RingHom.injective _
    have hVΔ : V.Δ ≠ 0 := by
      intro h0
      have hEΔ : (C • V.baseChange (SeparableClosure K)).IsElliptic := by rw [hC]; infer_instance
      exact hEΔ.isUnit.ne_zero
        (by rw [variableChange_Δ, show (V.baseChange (SeparableClosure K)).Δ =
          algebraMap K (SeparableClosure K) V.Δ from V.map_Δ _, h0, map_zero, mul_zero])
    let _ : V.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hVΔ⟩
    have hjV : V.j = E.j := by
      apply hinj
      rw [← baseChange_j, ← baseChange_j]
      simp_rw [← hC, variableChange_j]
    obtain ⟨D, B, hB⟩ := exists_variableChange_shortTwist_eq_of_j_eq E V h2 h3 hjV
    refine ⟨D, ?_⟩
    rw [shortPointedTwist_def]
    exact PointedTwist.mk_eq_mk_iff.mpr ⟨B, hB⟩

private noncomputable def pointedTwistShortMap (E : WeierstrassCurve K) [E.IsShortNF]
    [E.IsElliptic] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (Kˣ ⧸ MonoidHom.range (powMonoidHom (twistDegree E.j))) →
      PointedTwist E (SeparableClosure K) :=
  Quotient.lift (shortPointedTwist E h2 h3) fun D₁ D₂ h ↦ by
    have hdiv : D₁ / D₂ ∈ MonoidHom.range (powMonoidHom (twistDegree E.j)) :=
      QuotientGroup.eq_iff_div_mem.mp (Quotient.sound h)
    rw [shortPointedTwist_def, shortPointedTwist_def, PointedTwist.mk_eq_mk_iff]
    exact (exists_variableChange_shortTwist_eq_iff E h2 h3 D₁ D₂).mpr hdiv

private lemma pointedTwistShortMap_bijective (E : WeierstrassCurve K) [E.IsShortNF] [E.IsElliptic]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    Function.Bijective (pointedTwistShortMap E h2 h3) := by
  refine ⟨fun x₁ x₂ hx ↦ ?_, fun T ↦ ?_⟩
  · induction x₁ using QuotientGroup.induction_on with
    | H D₁ =>
      induction x₂ using QuotientGroup.induction_on with
      | H D₂ =>
        change shortPointedTwist E h2 h3 D₁ = shortPointedTwist E h2 h3 D₂ at hx
        rw [shortPointedTwist_def, shortPointedTwist_def, PointedTwist.mk_eq_mk_iff] at hx
        exact QuotientGroup.eq_iff_div_mem.mpr
          ((exists_variableChange_shortTwist_eq_iff E h2 h3 D₁ D₂).mp hx)
  · obtain ⟨D, hD⟩ := exists_shortPointedTwist_eq E h2 h3 T
    exact ⟨QuotientGroup.mk D, hD⟩

/-- Over a field `K` with `2 ≠ 0` and `3 ≠ 0`, `D ↦ shortPointedTwist E h2 h3 D` descends to a
bijection `(Kˣ ⧸ MonoidHom.range (powMonoidHom (twistDegree E.j))) ≃
PointedTwist E (SeparableClosure K)`. -/
noncomputable def pointedTwistShortEquiv (E : WeierstrassCurve K) [E.IsShortNF] [E.IsElliptic]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (Kˣ ⧸ MonoidHom.range (powMonoidHom (twistDegree E.j))) ≃
      PointedTwist E (SeparableClosure K) :=
  Equiv.ofBijective (pointedTwistShortMap E h2 h3) (pointedTwistShortMap_bijective E h2 h3)

/-- Evaluating `pointedTwistShortEquiv` on `QuotientGroup.mk D` gives `shortPointedTwist E h2 h3 D`.
-/
@[simp]
theorem pointedTwistShortEquiv_mk (E : WeierstrassCurve K) [E.IsShortNF] [E.IsElliptic]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (D : Kˣ) :
    pointedTwistShortEquiv E h2 h3 (QuotientGroup.mk D) = shortPointedTwist E h2 h3 D := by
  rfl

/-- `pointedTwistShortEquiv` preserves the base point `1`. -/
@[simp]
theorem pointedTwistShortEquiv_one (E : WeierstrassCurve K) [E.IsShortNF] [E.IsElliptic]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    pointedTwistShortEquiv E h2 h3 1 = 1 := by
  change shortPointedTwist E h2 h3 1 = 1
  exact shortPointedTwist_one E h2 h3

/-- An admissible change of variables `B • W₁ = W₂` over `K` induces a pointed equivalence between
`PointedTwist W₁ L` and `PointedTwist W₂ L`. -/
def PointedTwist.congrOfVariableChange {W₁ W₂ : WeierstrassCurve K} (L : Type*) [Field L]
    [Algebra K L] (B : VariableChange K) (hB : B • W₁ = W₂) :
    PointedTwist W₁ L ≃ PointedTwist W₂ L where
  toFun := PointedTwist.lift
    (fun V C hC ↦ PointedTwist.mk W₂ L V (B.baseChange L * C)
      (by rw [mul_smul, hC, baseChange_smul_baseChange, hB]))
    (fun _ _ _ _ _ _ h ↦ PointedTwist.mk_eq_mk_iff.mpr h)
  invFun := PointedTwist.lift
    (fun V C hC ↦ PointedTwist.mk W₁ L V (B⁻¹.baseChange L * C)
      (by rw [mul_smul, hC, baseChange_smul_baseChange, ← hB, inv_smul_smul]))
    (fun _ _ _ _ _ _ h ↦ PointedTwist.mk_eq_mk_iff.mpr h)
  left_inv T := by
    induction T using PointedTwist.induction_on with
    | mk V C hC =>
      simp only [PointedTwist.lift_mk]
      exact PointedTwist.mk_eq_mk_iff.mpr ⟨1, one_smul _ _⟩
  right_inv T := by
    induction T using PointedTwist.induction_on with
    | mk V C hC =>
      simp only [PointedTwist.lift_mk]
      exact PointedTwist.mk_eq_mk_iff.mpr ⟨1, one_smul _ _⟩

/-- Computing `PointedTwist.congrOfVariableChange` on a representative `PointedTwist.mk`. -/
@[simp]
theorem PointedTwist.congrOfVariableChange_mk {W₁ W₂ : WeierstrassCurve K} (L : Type*) [Field L]
    [Algebra K L] (B : VariableChange K) (hB : B • W₁ = W₂)
    (V : WeierstrassCurve K) (C : VariableChange L)
    (hC : C • V.baseChange L = W₁.baseChange L) :
    PointedTwist.congrOfVariableChange L B hB (PointedTwist.mk W₁ L V C hC) =
      PointedTwist.mk W₂ L V (B.baseChange L * C)
        (by rw [mul_smul, hC, baseChange_smul_baseChange, hB]) := by
  simp [PointedTwist.congrOfVariableChange]

/-- `PointedTwist.congrOfVariableChange` maps `1` to `1`. -/
@[simp]
theorem PointedTwist.congrOfVariableChange_one {W₁ W₂ : WeierstrassCurve K} (L : Type*) [Field L]
    [Algebra K L] (B : VariableChange K) (hB : B • W₁ = W₂) :
    PointedTwist.congrOfVariableChange L B hB 1 = 1 := by
  rw [PointedTwist.one_def, PointedTwist.congrOfVariableChange_mk, PointedTwist.one_def,
    PointedTwist.mk_eq_mk_iff]
  exact ⟨B, hB⟩

/-- Over any field `K` with `2 ≠ 0` and `3 ≠ 0` and any elliptic curve `E / K`,
`PointedTwist E (SeparableClosure K)` is in bijection with
`Kˣ ⧸ MonoidHom.range (powMonoidHom (twistDegree E.j))`. -/
noncomputable def pointedTwistEquivQuotientPow (E : WeierstrassCurve K) [E.IsElliptic]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    PointedTwist E (SeparableClosure K) ≃
      (Kˣ ⧸ MonoidHom.range (powMonoidHom (twistDegree E.j))) :=
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  let _ : Invertible (3 : K) := invertibleOfNonzero h3
  (PointedTwist.congrOfVariableChange (SeparableClosure K) E.toShortNF rfl).trans <|
    (pointedTwistShortEquiv (E.toShortNF • E) h2 h3).symm.trans
      (QuotientGroup.quotientMulEquivOfEq (by rw [variableChange_j])).toEquiv

/-- Definitional unfolding of `pointedTwistEquivQuotientPow`. -/
theorem pointedTwistEquivQuotientPow_def (E : WeierstrassCurve K) [E.IsElliptic]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    let _ : Invertible (2 : K) := invertibleOfNonzero h2
    let _ : Invertible (3 : K) := invertibleOfNonzero h3
    pointedTwistEquivQuotientPow E h2 h3 =
      ((PointedTwist.congrOfVariableChange (SeparableClosure K) E.toShortNF rfl).trans <|
        (pointedTwistShortEquiv (E.toShortNF • E) h2 h3).symm.trans
          (QuotientGroup.quotientMulEquivOfEq (by rw [variableChange_j])).toEquiv) := by
  rfl

/-- `pointedTwistEquivQuotientPow` maps the base point `1` to `1`. -/
@[simp]
theorem pointedTwistEquivQuotientPow_one (E : WeierstrassCurve K) [E.IsElliptic]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    pointedTwistEquivQuotientPow E h2 h3 1 = 1 := by
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  let _ : Invertible (3 : K) := invertibleOfNonzero h3
  have hsymm : (pointedTwistShortEquiv (E.toShortNF • E) h2 h3).symm 1 = 1 :=
    (pointedTwistShortEquiv (E.toShortNF • E) h2 h3).symm_apply_eq.mpr
      (pointedTwistShortEquiv_one _ h2 h3).symm
  simp [pointedTwistEquivQuotientPow, hsymm]

/-- The inverse of `pointedTwistEquivQuotientPow` maps `1` to `1`. -/
@[simp]
theorem pointedTwistEquivQuotientPow_symm_one (E : WeierstrassCurve K) [E.IsElliptic]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (pointedTwistEquivQuotientPow E h2 h3).symm 1 = 1 :=
  (pointedTwistEquivQuotientPow E h2 h3).symm_apply_eq.mpr
    (pointedTwistEquivQuotientPow_one E h2 h3).symm

end SilvermanPropX54

/-! ### 4. Silverman Corollary X.5.4.1: Global $K$-Isomorphism Classification & Witnesses -/

section SilvermanCorX541

/-- Explicit denominator-free reference short Weierstrass curve associated to $j \in R$:
- `shortCurve 0 1` ($y^2 = x^3 + 1$) at $j = 0$,
- `shortCurve 1 0` ($y^2 = x^3 + x$) at $j = 1728$ (when $1728 \ne 0$),
- `shortCurve (-3 * j * (j - 1728)) (-2 * j * (j - 1728) ^ 2)` otherwise. -/
noncomputable def shortOfJ {R : Type*} [CommRing R] (j : R) : WeierstrassCurve R := by
  classical
  exact if j = 0 then shortCurve 0 1
    else if j = 1728 then shortCurve 1 0
    else shortCurve (-3 * j * (j - 1728)) (-2 * j * (j - 1728) ^ 2)

/-- Unfolding identity for `shortOfJ` with classical decidability. -/
theorem shortOfJ_def {R : Type*} [CommRing R] (j : R) :
    shortOfJ j = @ite _ (j = 0) (Classical.propDecidable _) (shortCurve 0 1)
      (@ite _ (j = 1728) (Classical.propDecidable _) (shortCurve 1 0)
        (shortCurve (-3 * j * (j - 1728)) (-2 * j * (j - 1728) ^ 2))) := by
  unfold shortOfJ
  congr!

/-- `shortOfJ j` is always in short Weierstrass normal form. -/
instance instIsShortNFShortOfJ {R : Type*} [CommRing R] (j : R) : (shortOfJ j).IsShortNF := by
  classical simp only [shortOfJ]; split_ifs <;> infer_instance

/-- At $j = 0$, `shortOfJ` is `shortCurve 0 1`. -/
@[simp, grind =]
theorem shortOfJ_zero {R : Type*} [CommRing R] : shortOfJ (0 : R) = shortCurve 0 1 := by
  simp [shortOfJ]

/-- At $j = 1728$ with $(1728 : R) \ne 0$, `shortOfJ` is `shortCurve 1 0`. -/
@[simp, grind =]
theorem shortOfJ_1728 {R : Type*} [CommRing R] (h1728 : (1728 : R) ≠ 0) :
    shortOfJ (1728 : R) = shortCurve 1 0 := by
  simp [shortOfJ, h1728]

/-- Away from $j = 0$ and $j = 1728$, `shortOfJ j` is
`shortCurve (-3 * j * (j - 1728)) (-2 * j * (j - 1728) ^ 2)`. -/
@[simp, grind =]
theorem shortOfJ_of_ne {R : Type*} [CommRing R] {j : R} (hj0 : j ≠ 0) (hj1728 : j ≠ 1728) :
    shortOfJ j = shortCurve (-3 * j * (j - 1728)) (-2 * j * (j - 1728) ^ 2) := by
  simp [shortOfJ, hj0, hj1728]

/-- Over a field `K` with `2 ≠ 0` and `3 ≠ 0`, `shortOfJ j` is an elliptic curve for every `j : K`.
-/
theorem isElliptic_shortOfJ {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (j : K) :
    (shortOfJ j).IsElliptic := by
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  let _ : Invertible (3 : K) := invertibleOfNonzero h3
  have h1728 : (1728 : K) ≠ 0 :=
    TauCeti.ne_zero_of_eq_two_pow_mul_three_pow (m := 6) (n := 3) (by norm_num)
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  by_cases hj0 : j = 0
  · rw [hj0, shortOfJ_zero, Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆,
      show (-16 * (4 * (0 : K) ^ 3 + 27 * 1 ^ 2)) = -(432 : K) by norm_num]
    exact neg_ne_zero.mpr
      (TauCeti.ne_zero_of_eq_two_pow_mul_three_pow (m := 4) (n := 3) (by norm_num))
  · by_cases hj1728 : j = 1728
    · rw [hj1728, shortOfJ_1728 h1728, Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆,
        show (-16 * (4 * (1 : K) ^ 3 + 27 * 0 ^ 2)) = -(2 ^ 6 : K) by norm_num]
      exact neg_ne_zero.mpr (pow_ne_zero 6 h2)
    · rw [shortOfJ_of_ne hj0 hj1728, Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆]
      have hfac : -16 * (4 * (-3 * j * (j - 1728)) ^ 3 + 27 * (-2 * j * (j - 1728) ^ 2) ^ 2) =
          (1728 : K) ^ 2 * j ^ 2 * (j - 1728) ^ 3 := by ring
      rw [hfac]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h1728) (pow_ne_zero 2 hj0))
        (pow_ne_zero 3 (sub_ne_zero.mpr hj1728))

/-- Over a field `K` with `2 ≠ 0` and `3 ≠ 0`, the $j$-invariant of `shortOfJ j` is `j`. -/
theorem j_shortOfJ {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (j : K) :
    @WeierstrassCurve.j K _ (shortOfJ j) (isElliptic_shortOfJ h2 h3 j) = j := by
  let _ : (shortOfJ j).IsElliptic := isElliptic_shortOfJ h2 h3 j
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  let _ : Invertible (3 : K) := invertibleOfNonzero h3
  have h1728 : (1728 : K) ≠ 0 :=
    TauCeti.ne_zero_of_eq_two_pow_mul_three_pow (m := 6) (n := 3) (by norm_num)
  by_cases hj0 : j = 0
  · subst hj0
    exact (a₄_eq_zero_iff_j_eq_zero (shortOfJ (0 : K)) h2 h3).mp (by simp)
  · by_cases hj1728 : j = 1728
    · subst hj1728
      exact (a₆_eq_zero_iff_j_eq_1728 (shortOfJ (1728 : K)) h2 h3).mp
        (by rw [shortOfJ_1728 h1728, shortCurve_a₆])
    · rw [(shortOfJ j).j_eq, inv_mul_eq_div, div_eq_iff (shortOfJ j).isUnit_Δ.ne_zero,
        shortOfJ_of_ne hj0 hj1728, c₄_of_isShortNF, Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆]
      ring

/-- Twist equivalence relation on `K × Kˣ`: `p ≈ q` if and only if `p.1 = q.1` and
`p.2 / q.2 ∈ MonoidHom.range (powMonoidHom (twistDegree p.1))`. -/
@[expose] noncomputable def silvermanTwistSetoid (K : Type*) [Field K] : Setoid (K × Kˣ) where
  r p q := p.1 = q.1 ∧ p.2 / q.2 ∈ MonoidHom.range (powMonoidHom (twistDegree p.1))
  iseqv :=
    { refl := fun p ↦ ⟨rfl, by rw [div_self']; exact (MonoidHom.range _).one_mem⟩
      symm := fun {p q} ⟨hj, hdiv⟩ ↦ ⟨hj.symm, by
        rw [← hj, ← inv_div]; exact (MonoidHom.range _).inv_mem hdiv⟩
      trans := fun {p q r} ⟨hj1, hdiv1⟩ ⟨hj2, hdiv2⟩ ↦ ⟨hj1.trans hj2, by
        rw [← hj1] at hdiv2
        have hmul := (MonoidHom.range _).mul_mem hdiv1 hdiv2
        rwa [div_mul_div_cancel] at hmul⟩ }

/-- Unfolding identity for `silvermanTwistSetoid`. -/
theorem silvermanTwistSetoid_def (K : Type*) [Field K] :
    silvermanTwistSetoid K =
      { r := fun p q ↦
          p.1 = q.1 ∧ p.2 / q.2 ∈ MonoidHom.range (powMonoidHom (α := Kˣ) (twistDegree p.1))
        iseqv := (silvermanTwistSetoid K).iseqv } := by
  rfl

/-- Characterization of `(silvermanTwistSetoid K).r`. -/
@[simp, grind =]
theorem silvermanTwistSetoid_r_iff {K : Type*} [Field K] (p q : K × Kˣ) :
    (silvermanTwistSetoid K).r p q ↔
      p.1 = q.1 ∧ p.2 / q.2 ∈ MonoidHom.range (powMonoidHom (twistDegree p.1)) :=
  Iff.rfl

/-- Equality in `Quotient (silvermanTwistSetoid K)` unpacked into modular-invariant equality and
power-coset equivalence. -/
@[simp, grind =]
theorem silvermanTwistSetoid_mk_eq_iff {K : Type*} [Field K] (p q : K × Kˣ) :
    Quotient.mk (silvermanTwistSetoid K) p = Quotient.mk (silvermanTwistSetoid K) q ↔
      p.1 = q.1 ∧ p.2 / q.2 ∈ MonoidHom.range (powMonoidHom (twistDegree p.1)) :=
  Quotient.eq

/-- First-coordinate modular-invariant projection `Quotient (silvermanTwistSetoid K) → K`. -/
noncomputable def silvermanTwistJ {K : Type*} [Field K] :
    Quotient (silvermanTwistSetoid K) → K :=
  Quotient.lift Prod.fst fun _ _ h ↦ h.1

/-- Unfolding identity for `silvermanTwistJ`. -/
theorem silvermanTwistJ_def {K : Type*} [Field K] :
    silvermanTwistJ (K := K) =
      Quotient.lift (s := silvermanTwistSetoid K) Prod.fst (fun _ _ h ↦ h.1) := by
  rfl

/-- Evaluating `silvermanTwistJ` on `Quotient.mk (silvermanTwistSetoid K) p` gives `p.1`. -/
@[simp, grind =]
theorem silvermanTwistJ_mk {K : Type*} [Field K] (p : K × Kˣ) :
    silvermanTwistJ (Quotient.mk (silvermanTwistSetoid K) p) = p.1 := by
  rfl

/-- Equivalence relation of $K$-isomorphism via `VariableChange K` on elliptic Weierstrass curves
`{E : WeierstrassCurve K // E.IsElliptic}`. -/
@[expose] def ellipticIsoSetoid (K : Type*) [Field K] :
    Setoid {E : WeierstrassCurve K // E.IsElliptic} where
  r E₁ E₂ := ∃ C : VariableChange K, C • E₁.val = E₂.val
  iseqv :=
    { refl := fun E ↦ ⟨1, one_smul _ E.val⟩
      symm := fun ⟨C, hC⟩ ↦ ⟨C⁻¹, by rw [← hC, inv_smul_smul]⟩
      trans := fun ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ ↦ ⟨C₂ * C₁, by rw [mul_smul, h₁, h₂]⟩ }

/-- Unfolding identity for `ellipticIsoSetoid`. -/
theorem ellipticIsoSetoid_def (K : Type*) [Field K] :
    ellipticIsoSetoid K =
      { r := fun E₁ E₂ ↦ ∃ C : VariableChange K, C • E₁.val = E₂.val
        iseqv := (ellipticIsoSetoid K).iseqv } := by
  rfl

/-- Characterization of `(ellipticIsoSetoid K).r`. -/
@[simp, grind =]
theorem ellipticIsoSetoid_r_iff {K : Type*} [Field K]
    (E₁ E₂ : {E : WeierstrassCurve K // E.IsElliptic}) :
    (ellipticIsoSetoid K).r E₁ E₂ ↔ ∃ C : VariableChange K, C • E₁.val = E₂.val :=
  Iff.rfl

/-- Equality in `Quotient (ellipticIsoSetoid K)` corresponds to $K$-isomorphism. -/
@[simp, grind =]
theorem ellipticIsoSetoid_mk_eq_iff {K : Type*} [Field K]
    (E₁ E₂ : {E : WeierstrassCurve K // E.IsElliptic}) :
    Quotient.mk (ellipticIsoSetoid K) E₁ = Quotient.mk (ellipticIsoSetoid K) E₂ ↔
      ∃ C : VariableChange K, C • E₁.val = E₂.val :=
  Quotient.eq

/-- The $j$-invariant descended to $K$-isomorphism classes `Quotient (ellipticIsoSetoid K)`. -/
noncomputable def ellipticIsoJ {K : Type*} [Field K] :
    Quotient (ellipticIsoSetoid K) → K :=
  Quotient.lift (fun E : {E : WeierstrassCurve K // E.IsElliptic} ↦
    @WeierstrassCurve.j K _ E.val E.property) fun E₁ E₂ ⟨C, hC⟩ ↦ by
      let _ : E₁.val.IsElliptic := E₁.property
      let _ : E₂.val.IsElliptic := E₂.property
      change E₁.val.j = E₂.val.j
      simp_rw [← hC, variableChange_j]

/-- Unfolding identity for `ellipticIsoJ`. -/
theorem ellipticIsoJ_def {K : Type*} [Field K] :
    ellipticIsoJ (K := K) =
      Quotient.lift (s := ellipticIsoSetoid K)
        (fun E : {E : WeierstrassCurve K // E.IsElliptic} ↦ @WeierstrassCurve.j K _ E.val
            E.property)
        (fun E₁ E₂ ⟨C, hC⟩ ↦ by
          let _ : E₁.val.IsElliptic := E₁.property
          let _ : E₂.val.IsElliptic := E₂.property
          change E₁.val.j = E₂.val.j
          simp_rw [← hC, variableChange_j]) := by
  rfl

/-- Evaluating `ellipticIsoJ` on `Quotient.mk (ellipticIsoSetoid K) E` gives `E.1.j`. -/
@[simp, grind =]
theorem ellipticIsoJ_mk {K : Type*} [Field K] (E : {E : WeierstrassCurve K // E.IsElliptic}) :
    ellipticIsoJ (Quotient.mk (ellipticIsoSetoid K) E) =
        @WeierstrassCurve.j K _ E.val E.property := by
  rfl

private noncomputable def silvermanTwistToEllipticIso {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    Quotient (silvermanTwistSetoid K) → Quotient (ellipticIsoSetoid K) :=
  Quotient.lift
    (fun p : K × Kˣ ↦
      let _ : (shortOfJ p.1).IsElliptic := isElliptic_shortOfJ h2 h3 p.1
      Quotient.mk (ellipticIsoSetoid K)
        ⟨(shortOfJ p.1).shortTwist (p.2 : K), inferInstance⟩)
    fun p q ⟨hj, hdiv⟩ ↦ by
      rcases p with ⟨j₁, D₁⟩
      rcases q with ⟨j₂, D₂⟩
      dsimp only at hj hdiv
      subst hj
      let _ : (shortOfJ j₁).IsElliptic := isElliptic_shortOfJ h2 h3 j₁
      rw [ellipticIsoSetoid_mk_eq_iff]
      refine (exists_variableChange_shortTwist_eq_iff (shortOfJ j₁) h2 h3 D₁ D₂).mpr ?_
      rwa [j_shortOfJ h2 h3 j₁]

private lemma silvermanTwistToEllipticIso_bijective {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    Function.Bijective (silvermanTwistToEllipticIso h2 h3) := by
  refine ⟨fun x₁ x₂ hx ↦ ?_, fun c ↦ ?_⟩
  · induction x₁ using Quotient.inductionOn with
    | h p =>
      induction x₂ using Quotient.inductionOn with
      | h q =>
        rcases p with ⟨j₁, D₁⟩
        rcases q with ⟨j₂, D₂⟩
        let _ : (shortOfJ j₁).IsElliptic := isElliptic_shortOfJ h2 h3 j₁
        let _ : (shortOfJ j₂).IsElliptic := isElliptic_shortOfJ h2 h3 j₂
        have hj_eq : j₁ = j₂ := by
          have hJ := congrArg ellipticIsoJ hx
          simpa only [silvermanTwistToEllipticIso, Quotient.lift_mk, ellipticIsoJ_mk,
            j_shortTwist (shortOfJ j₁) (D₁ : K), j_shortTwist (shortOfJ j₂) (D₂ : K),
            j_shortOfJ h2 h3] using hJ
        subst hj_eq
        change Quotient.mk (ellipticIsoSetoid K) ⟨(shortOfJ j₁).shortTwist (D₁ : K), _⟩ =
          Quotient.mk (ellipticIsoSetoid K) ⟨(shortOfJ j₁).shortTwist (D₂ : K), _⟩ at hx
        rw [ellipticIsoSetoid_mk_eq_iff] at hx
        have hdiv := (exists_variableChange_shortTwist_eq_iff (shortOfJ j₁) h2 h3 D₁ D₂).mp hx
        rw [j_shortOfJ h2 h3 j₁] at hdiv
        exact (silvermanTwistSetoid_mk_eq_iff _ _).mpr ⟨rfl, hdiv⟩
  · induction c using Quotient.inductionOn with
    | h E =>
      let _ : E.val.IsElliptic := E.property
      let j := E.val.j
      let _ : (shortOfJ j).IsElliptic := isElliptic_shortOfJ h2 h3 j
      obtain ⟨D, C, hC⟩ := exists_variableChange_shortTwist_eq_of_j_eq (shortOfJ j) E.val h2 h3
        (j_shortOfJ h2 h3 j).symm
      exact ⟨Quotient.mk (silvermanTwistSetoid K) (j, D),
        (ellipticIsoSetoid_mk_eq_iff _ _).mpr ⟨C, hC⟩⟩

/-- Over any field `K` with `2 ≠ 0` and `3 ≠ 0`, $K$-isomorphism classes of elliptic Weierstrass
curves over `K` are in bijection with `Quotient (silvermanTwistSetoid K)`. -/
noncomputable def ellipticIsoQuotientEquivSilvermanTwistQuotient {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    Quotient (ellipticIsoSetoid K) ≃ Quotient (silvermanTwistSetoid K) :=
  (Equiv.ofBijective (silvermanTwistToEllipticIso h2 h3)
    (silvermanTwistToEllipticIso_bijective h2 h3)).symm

/-- Evaluating `(ellipticIsoQuotientEquivSilvermanTwistQuotient h2 h3).symm` on the class of
`(j, D)` produces the $K$-isomorphism class of `(shortOfJ j).shortTwist (D : K)`. -/
@[simp]
theorem ellipticIsoQuotientEquivSilvermanTwistQuotient_symm_mk {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (p : K × Kˣ) :
    (ellipticIsoQuotientEquivSilvermanTwistQuotient h2 h3).symm
        (Quotient.mk (silvermanTwistSetoid K) p) =
      let _ : (shortOfJ p.1).IsElliptic := isElliptic_shortOfJ h2 h3 p.1
      Quotient.mk (ellipticIsoSetoid K)
        ⟨(shortOfJ p.1).shortTwist (p.2 : K), inferInstance⟩ := by
  rfl

/-- Evaluating `ellipticIsoQuotientEquivSilvermanTwistQuotient` on the $K$-isomorphism class of
`(shortOfJ j).shortTwist (D : K)` recovers the class of `(j, D)`. -/
@[simp]
theorem ellipticIsoQuotientEquivSilvermanTwistQuotient_mk_shortTwist {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (j : K) (D : Kˣ)
    (hEll : ((shortOfJ j).shortTwist (D : K)).IsElliptic) :
    ellipticIsoQuotientEquivSilvermanTwistQuotient h2 h3
        (Quotient.mk (ellipticIsoSetoid K) ⟨(shortOfJ j).shortTwist (D : K), hEll⟩) =
      Quotient.mk (silvermanTwistSetoid K) (j, D) :=
  (ellipticIsoQuotientEquivSilvermanTwistQuotient h2 h3).apply_symm_apply
    (Quotient.mk (silvermanTwistSetoid K) (j, D))

/-- `ellipticIsoQuotientEquivSilvermanTwistQuotient.symm` preserves the $j$-invariant projection.
-/
@[simp]
theorem ellipticIsoJ_ellipticIsoQuotientEquivSilvermanTwistQuotient_symm {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (x : Quotient (silvermanTwistSetoid K)) :
    ellipticIsoJ ((ellipticIsoQuotientEquivSilvermanTwistQuotient h2 h3).symm x) =
      silvermanTwistJ x := by
  induction x using Quotient.inductionOn with
  | h p =>
    let _ : (shortOfJ p.1).IsElliptic := isElliptic_shortOfJ h2 h3 p.1
    rw [ellipticIsoQuotientEquivSilvermanTwistQuotient_symm_mk, ellipticIsoJ_mk, silvermanTwistJ_mk]
    exact (j_shortTwist (shortOfJ p.1) (p.2 : K)).trans (j_shortOfJ h2 h3 p.1)

/-- `ellipticIsoQuotientEquivSilvermanTwistQuotient` preserves the $j$-invariant projection. -/
@[simp]
theorem silvermanTwistJ_ellipticIsoQuotientEquivSilvermanTwistQuotient {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (c : Quotient (ellipticIsoSetoid K)) :
    silvermanTwistJ (ellipticIsoQuotientEquivSilvermanTwistQuotient h2 h3 c) =
      ellipticIsoJ c := by
  simpa using (ellipticIsoJ_ellipticIsoQuotientEquivSilvermanTwistQuotient_symm h2 h3
    (ellipticIsoQuotientEquivSilvermanTwistQuotient h2 h3 c)).symm

end SilvermanCorX541

/-! ### 5. Concrete Rational and Integral Twist Witnesses -/

section RationalWitnesses

/-- Over `ℚ`, the quartic twists `shortCurve (-1 : ℚ) 0` ($y^2 = x^3 - x$) and
`shortCurve (1 : ℚ) 0` ($y^2 = x^3 + x$) are both elliptic with $j$-invariant $1728$, yet are not
isomorphic over `ℚ` since $-1 \notin (\mathbb{Q}^\times)^4$. -/
theorem not_exists_variableChange_shortCurve_neg_one_zero_rat :
    ∃ (h₁ : (shortCurve (-1 : ℚ) 0).IsElliptic) (h₂ : (shortCurve (1 : ℚ) 0).IsElliptic),
      @WeierstrassCurve.j ℚ _ (shortCurve (-1 : ℚ) 0) h₁ = 1728 ∧
      @WeierstrassCurve.j ℚ _ (shortCurve (1 : ℚ) 0) h₂ = 1728 ∧
      ¬ ∃ C : VariableChange ℚ, C • shortCurve (-1 : ℚ) 0 = shortCurve (1 : ℚ) 0 := by
  have h₂ : (shortCurve (1 : ℚ) 0).IsElliptic := by
    simpa using isElliptic_shortOfJ (K := ℚ) (by norm_num) (by norm_num) 1728
  let _ : (shortCurve (1 : ℚ) 0).IsElliptic := h₂
  have htw : (shortCurve (1 : ℚ) 0).shortTwist (-1 : ℚ) = shortCurve (-1 : ℚ) 0 := by
    rw [shortTwist_of_a₆_eq_zero (shortCurve_a₆ _ _), shortCurve_a₄, mul_one]
  have h₁ : (shortCurve (-1 : ℚ) 0).IsElliptic :=
    htw ▸ isElliptic_shortTwist (shortCurve (1 : ℚ) 0) (by norm_num)
  let _ : (shortCurve (-1 : ℚ) 0).IsElliptic := h₁
  have hj₂ : (shortCurve (1 : ℚ) 0).j = 1728 :=
    (a₆_eq_zero_iff_j_eq_1728 (shortCurve (1 : ℚ) 0) (by norm_num) (by norm_num)).mp
      (shortCurve_a₆ _ _)
  have hj₁ : (shortCurve (-1 : ℚ) 0).j = 1728 :=
    (a₆_eq_zero_iff_j_eq_1728 (shortCurve (-1 : ℚ) 0) (by norm_num) (by norm_num)).mp
      (shortCurve_a₆ _ _)
  refine ⟨h₁, h₂, hj₁, hj₂, ?_⟩
  have hiff : (∃ C : VariableChange ℚ, C • shortCurve (-1 : ℚ) 0 = shortCurve (1 : ℚ) 0) ↔
      (-1 : ℚˣ) / 1 ∈ MonoidHom.range (powMonoidHom (twistDegree (shortCurve (1 : ℚ) 0).j)) := by
    simpa only [htw, Units.val_neg, Units.val_one, shortTwist_one] using
      exists_variableChange_shortTwist_eq_iff (shortCurve (1 : ℚ) 0) (by norm_num) (by norm_num)
        (-1 : ℚˣ) (1 : ℚˣ)
  rw [hiff, hj₂, twistDegree_1728 (by norm_num)]
  rintro ⟨u, hu⟩
  have hval : (u : ℚ) ^ 4 = -1 := by simpa [powMonoidHom_apply] using congrArg Units.val hu
  nlinarith [sq_nonneg ((u : ℚ) ^ 2)]

/-- Over `ℚ`, the sextic twists `shortCurve (0 : ℚ) (-1)` ($y^2 = x^3 - 1$) and
`shortCurve (0 : ℚ) 1` ($y^2 = x^3 + 1$) are both elliptic with $j$-invariant $0$, yet are not
isomorphic over `ℚ` since $-1 \notin (\mathbb{Q}^\times)^6$. -/
theorem not_exists_variableChange_shortCurve_zero_neg_one_rat :
    ∃ (h₁ : (shortCurve (0 : ℚ) (-1)).IsElliptic) (h₂ : (shortCurve (0 : ℚ) 1).IsElliptic),
      @WeierstrassCurve.j ℚ _ (shortCurve (0 : ℚ) (-1)) h₁ = 0 ∧
      @WeierstrassCurve.j ℚ _ (shortCurve (0 : ℚ) 1) h₂ = 0 ∧
      ¬ ∃ C : VariableChange ℚ, C • shortCurve (0 : ℚ) (-1) = shortCurve (0 : ℚ) 1 := by
  have h₂ : (shortCurve (0 : ℚ) 1).IsElliptic := by
    simpa using isElliptic_shortOfJ (K := ℚ) (by norm_num) (by norm_num) 0
  let _ : (shortCurve (0 : ℚ) 1).IsElliptic := h₂
  have htw : (shortCurve (0 : ℚ) 1).shortTwist (-1 : ℚ) = shortCurve (0 : ℚ) (-1) := by
    rw [shortTwist_of_a₄_eq_zero (shortCurve_a₄ _ _), shortCurve_a₆, mul_one]
  have h₁ : (shortCurve (0 : ℚ) (-1)).IsElliptic :=
    htw ▸ isElliptic_shortTwist (shortCurve (0 : ℚ) 1) (by norm_num)
  let _ : (shortCurve (0 : ℚ) (-1)).IsElliptic := h₁
  have hj₂ : (shortCurve (0 : ℚ) 1).j = 0 :=
    (a₄_eq_zero_iff_j_eq_zero (shortCurve (0 : ℚ) 1) (by norm_num) (by norm_num)).mp
      (shortCurve_a₄ _ _)
  have hj₁ : (shortCurve (0 : ℚ) (-1)).j = 0 :=
    (a₄_eq_zero_iff_j_eq_zero (shortCurve (0 : ℚ) (-1)) (by norm_num) (by norm_num)).mp
      (shortCurve_a₄ _ _)
  refine ⟨h₁, h₂, hj₁, hj₂, ?_⟩
  have hiff : (∃ C : VariableChange ℚ, C • shortCurve (0 : ℚ) (-1) = shortCurve (0 : ℚ) 1) ↔
      (-1 : ℚˣ) / 1 ∈ MonoidHom.range (powMonoidHom (twistDegree (shortCurve (0 : ℚ) 1).j)) := by
    simpa only [htw, Units.val_neg, Units.val_one, shortTwist_one] using
      exists_variableChange_shortTwist_eq_iff (shortCurve (0 : ℚ) 1) (by norm_num) (by norm_num)
        (-1 : ℚˣ) (1 : ℚˣ)
  rw [hiff, hj₂, twistDegree_zero]
  rintro ⟨u, hu⟩
  have hval : (u : ℚ) ^ 6 = -1 := by simpa [powMonoidHom_apply] using congrArg Units.val hu
  nlinarith [sq_nonneg ((u : ℚ) ^ 3)]

/-- Generic $j \notin \{0, 1728\}$ witness over `ℚ` and `ℤ`: `shortCurve (1 : ℚ) (-1)` and
`shortCurve (1 : ℚ) 1` are both elliptic with $j = 6912 / 31$, are not isomorphic over `ℚ`, and on
the integral model `shortCurve (1 : ℤ) 1` twisting by `-2` scales `shortEquationHeight` from $27$
to $2^6 \cdot 27 = 1728$. -/
theorem not_exists_variableChange_shortCurve_one_neg_one_rat :
    ∃ (h₁ : (shortCurve (1 : ℚ) (-1)).IsElliptic) (h₂ : (shortCurve (1 : ℚ) 1).IsElliptic),
      @WeierstrassCurve.j ℚ _ (shortCurve (1 : ℚ) (-1)) h₁ = 6912 / 31 ∧
      @WeierstrassCurve.j ℚ _ (shortCurve (1 : ℚ) 1) h₂ = 6912 / 31 ∧
      (¬ ∃ C : VariableChange ℚ, C • shortCurve (1 : ℚ) (-1) = shortCurve (1 : ℚ) 1) ∧
      ((shortCurve (1 : ℤ) 1).shortTwist (-2)).shortEquationHeight = 1728 := by
  have h₂ : (shortCurve (1 : ℚ) 1).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆]; norm_num
  let _ : (shortCurve (1 : ℚ) 1).IsElliptic := h₂
  have htw : (shortCurve (1 : ℚ) 1).shortTwist (-1 : ℚ) = shortCurve (1 : ℚ) (-1) := by
    rw [shortTwist_of_a₄_ne_zero_of_a₆_ne_zero (by norm_num) (by norm_num)]; norm_num
  have h₁ : (shortCurve (1 : ℚ) (-1)).IsElliptic :=
    htw ▸ isElliptic_shortTwist (shortCurve (1 : ℚ) 1) (by norm_num)
  let _ : (shortCurve (1 : ℚ) (-1)).IsElliptic := h₁
  have hj₂ : (shortCurve (1 : ℚ) 1).j = 6912 / 31 := by
    rw [j_of_isShortNF, shortCurve_a₄, shortCurve_a₆]; norm_num
  have hj₁ : (shortCurve (1 : ℚ) (-1)).j = 6912 / 31 := by
    rw [j_of_isShortNF, shortCurve_a₄, shortCurve_a₆]; norm_num
  refine ⟨h₁, h₂, hj₁, hj₂, ?_, ?_⟩
  · have hiff : (∃ C : VariableChange ℚ, C • shortCurve (1 : ℚ) (-1) = shortCurve (1 : ℚ) 1) ↔
        (-1 : ℚˣ) / 1 ∈ MonoidHom.range (powMonoidHom (twistDegree (shortCurve (1 : ℚ) 1).j)) := by
      simpa only [htw, Units.val_neg, Units.val_one, shortTwist_one] using
        exists_variableChange_shortTwist_eq_iff (shortCurve (1 : ℚ) 1) (by norm_num) (by norm_num)
          (-1 : ℚˣ) (1 : ℚˣ)
    rw [hiff, hj₂, twistDegree_of_ne (by norm_num) (by norm_num)]
    rintro ⟨u, hu⟩
    have hval : (u : ℚ) ^ 2 = -1 := by simpa [powMonoidHom_apply] using congrArg Units.val hu
    nlinarith [sq_nonneg (u : ℚ)]
  · have hEllZ : ((shortCurve (1 : ℤ) 1).baseChange ℚ).IsElliptic := by simpa using h₂
    let _ : ((shortCurve (1 : ℤ) 1).baseChange ℚ).IsElliptic := hEllZ
    have hjZ : ((shortCurve (1 : ℤ) 1).baseChange ℚ).j = 6912 / 31 := by simpa using hj₂
    rw [shortEquationHeight_shortTwist, hjZ, twistHeightExp_of_ne (by norm_num) (by norm_num),
      shortEquationHeight_def, shortCurve_a₄, shortCurve_a₆]
    decide

end RationalWitnesses

end WeierstrassCurve

end
