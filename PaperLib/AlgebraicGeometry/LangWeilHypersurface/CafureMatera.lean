module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AffineHypersurface

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.CafureMateraProof
import Mathlib.Tactic.NormNum.Prime

/-!
# The Cafure--Matera and Lang--Weil Affine Hypersurface Point-Count Theorems

This module formalizes the pointwise Cafure--Matera bound predicate
`MvPolynomial.SatisfiesCafureMateraBound`, its symmetry invariance, base cases in Lean with standard
axioms (hyperplanes
of total degree $1$, dimension $d = 1$, and the nonlinear plane parabola $X_0^2 - X_1$), (Lean with
standard axioms)
reducible quadratic sharpness counterexamples showing that geometric irreducibility cannot be
omitted, the Cafure--Matera affine hypersurface point-count theorem
`MvPolynomial.cafureMatera_bound`, and its proved consequences: the scheme-theoretic variety
formulation on `AlgebraicGeometry.affineHypersurface`, the explicit dimension-free Lang--Weil
theorem with constant $C(\delta) = (\delta - 1)(\delta - 2) + 5 \delta^{13/3}$, Gow's two-sided
quantitative sandwich $q^{d - 1} \le 4 N_F(f) \le 7 q^{d - 1}$ ($\delta \ge 4$, $q > \delta^6$),
the cubic lower bound $5 q^{d - 1} < 54 N_F(f)$, and the existence of at least two rational points
and a nonzero rational zero on geometrically irreducible general and homogeneous hypersurfaces of
degree $\delta \ge 3$ in dimension $d \ge 2$ for $q > \delta^6$.

## Proof architecture

In total degree $\delta = 1$, in dimension $d = 1$, and on the degree-$2$ plane parabola
$X_0^2 - X_1$, the Cafure--Matera inequality holds unconditionally under standard Lean axioms via
exact affine
hyperplane counting, univariate root factorization over an algebraic closure, and direct
parameterization (`MvPolynomial.satisfiesCafureMateraBound_of_totalDegree_eq_one`,
`MvPolynomial.satisfiesCafureMateraBound_of_card_eq_one`,
`MvPolynomial.satisfiesCafureMateraBound_X_zero_sq_sub_X_one`). In general dimension $d \ge 2$ and
degree $\delta \ge 2$, `MvPolynomial.cafureMatera_bound` is proved under standard Lean axioms via
`CafureMateraProof`, combining the Bombieri--Stepanov--Aubry--Perret plane curve bound with
effective Kaltofen--Cafure--Matera Bertini affine $2$-plane slicing and second-moment variance
control.

## Main declarations

* `MvPolynomial.SatisfiesCafureMateraBound`, `MvPolynomial.satisfiesCafureMateraBound_iff`:
  pointwise Cafure--Matera inequality and unfolding equivalence.
* `MvPolynomial.satisfiesCafureMateraBound_rename_equiv_iff`,
  `MvPolynomial.satisfiesCafureMateraBound_map_ringEquiv_iff`,
  `MvPolynomial.satisfiesCafureMateraBound_smul_iff_of_ne_zero`,
  `MvPolynomial.isAbsolutelyIrreducible_map_ringEquiv_iff`: symmetry invariance under coordinate
  bijections, field isomorphisms, and nonzero scalars.
* `MvPolynomial.satisfiesCafureMateraBound_of_totalDegree_eq_one`,
  `MvPolynomial.satisfiesCafureMateraBound_of_card_eq_one`,
  `MvPolynomial.satisfiesCafureMateraBound_X_zero_sq_sub_X_one`: proved in Lean with standard
  axioms, unconditional base cases
  for hyperplanes, dimension $1$, and the nonlinear parabola $X_0^2 - X_1$.
* `MvPolynomial.not_satisfiesCafureMateraBound_X_zero_mul_X_zero_sub_one`,
  `MvPolynomial.not_satisfiesCafureMateraBound_reducible_zmod_107`,
  `MvPolynomial.exists_nontrivial_not_satisfiesCafureMateraBound`: sharpness in Lean with standard
  axioms
  counterexamples for the reducible quadratic $X_0 (X_0 - 1)$.
* `MvPolynomial.cafureMatera_bound`: explicit Cafure--Matera affine hypersurface point-count bound
  over arbitrary finite fields and finite variable types.
* `MvPolynomial.abs_affineHypersurfaceCard_sub_pow_le_cafureMateraError`,
  `MvPolynomial.abs_numberOfRationalPoints_affineHypersurface_sub_pow_le`,
  `MvPolynomial.abs_affineHypersurfaceCard_sub_pow_le_mul_rpow`,
  `MvPolynomial.exists_langWeil_constant`: direct, scheme-theoretic variety, explicit
  dimension-free Lang--Weil, and existential Lang--Weil consequences.
* `MvPolynomial.pow_card_sub_one_le_four_mul_affineHypersurfaceCard`,
  `MvPolynomial.four_mul_affineHypersurfaceCard_le_seven_mul_pow`,
  `MvPolynomial.five_mul_pow_lt_fiftyFour_mul_affineHypersurfaceCard_of_deg_eq_three`,
  `MvPolynomial.two_le_affineHypersurfaceCard_of_three_le`,
  `MvPolynomial.exists_ne_zero_eval_eq_zero_of_three_le`,
  `MvPolynomial.two_le_affineHypersurfaceCard_of_isHomogeneous`,
  `MvPolynomial.exists_ne_zero_eval_eq_zero_of_isHomogeneous`: Gow's quantitative sandwich, cubic
  lower bound, and existence of nonzero rational zeros on general and homogeneous hypersurfaces.
-/

@[expose] public section

universe u v

namespace MvPolynomial

/-! ### 1. Pointwise Cafure--Matera predicate, invariance, base cases, and sharpness -/

section SatisfiesCafureMateraBound

/-- A polynomial $f \in F[X_i \mid i \in \sigma]$ over a finite field $F$ satisfies the
**Cafure--Matera point-count bound** if its rational zero count $N_F(f)$ deviates from
$|F|^{|\sigma| - 1}$ by at most `MvPolynomial.cafureMateraError` evaluated at
$(|F|, |\sigma|, \deg f)$. -/
def SatisfiesCafureMateraBound (F : Type*) [Field F] [Fintype F] {σ : Type*} [Fintype σ]
    (f : MvPolynomial σ F) : Prop :=
  |(affineHypersurfaceCard F f : ℝ) - (Fintype.card F : ℝ) ^ (Fintype.card σ - 1)| ≤
    cafureMateraError (Fintype.card F) (Fintype.card σ) f.totalDegree

/-- Definitional equivalence unfolding `MvPolynomial.SatisfiesCafureMateraBound` to the explicit
`MvPolynomial.cafureMateraError` inequality. -/
@[simp, grind =]
theorem satisfiesCafureMateraBound_iff (F : Type*) [Field F] [Fintype F] {σ : Type*} [Fintype σ]
    (f : MvPolynomial σ F) :
    SatisfiesCafureMateraBound F f ↔
      |(affineHypersurfaceCard F f : ℝ) - (Fintype.card F : ℝ) ^ (Fintype.card σ - 1)| ≤
        cafureMateraError (Fintype.card F) (Fintype.card σ) f.totalDegree :=
  Iff.rfl

/-- Renaming variables along a bijection $e : \sigma \simeq \tau$ preserves
`MvPolynomial.SatisfiesCafureMateraBound`. -/
theorem satisfiesCafureMateraBound_rename_equiv_iff (F : Type*) [Field F] [Fintype F]
    {σ τ : Type*} [Fintype σ] [Fintype τ] (e : σ ≃ τ) (f : MvPolynomial σ F) :
    SatisfiesCafureMateraBound F (rename e f) ↔ SatisfiesCafureMateraBound F f := by
  have hdeg : (rename e f).totalDegree = f.totalDegree := by
    simpa only [renameEquiv_apply] using totalDegree_renameEquiv e f
  simp [Fintype.card_congr e.symm, hdeg]

/-- Applying `MvPolynomial.renameEquiv` along a bijection $e : \sigma \simeq \tau$ preserves
`MvPolynomial.SatisfiesCafureMateraBound`. -/
theorem satisfiesCafureMateraBound_renameEquiv_iff (F : Type*) [Field F] [Fintype F]
    {σ τ : Type*} [Fintype σ] [Fintype τ] (e : σ ≃ τ) (f : MvPolynomial σ F) :
    SatisfiesCafureMateraBound F (renameEquiv F e f) ↔ SatisfiesCafureMateraBound F f :=
  satisfiesCafureMateraBound_rename_equiv_iff F e f

/-- Mapping coefficients along a field isomorphism $e : F \simeq+* K$ preserves
`MvPolynomial.SatisfiesCafureMateraBound`. -/
theorem satisfiesCafureMateraBound_map_ringEquiv_iff {F K : Type*} [Field F] [Field K]
    [Fintype F] [Fintype K] {σ : Type*} [Fintype σ] (e : F ≃+* K) (f : MvPolynomial σ F) :
    SatisfiesCafureMateraBound K (MvPolynomial.map (e : F →+* K) f) ↔
      SatisfiesCafureMateraBound F f := by
  simp [Fintype.card_congr e.toEquiv.symm]

/-- Applying `MvPolynomial.mapEquiv` along a field isomorphism $e : F \simeq+* K$ preserves
`MvPolynomial.SatisfiesCafureMateraBound`. -/
theorem satisfiesCafureMateraBound_mapEquiv_iff {F K : Type*} [Field F] [Field K]
    [Fintype F] [Fintype K] {σ : Type*} [Fintype σ] (e : F ≃+* K) (f : MvPolynomial σ F) :
    SatisfiesCafureMateraBound K (mapEquiv σ e f) ↔ SatisfiesCafureMateraBound F f :=
  satisfiesCafureMateraBound_map_ringEquiv_iff e f

/-- Scaling a polynomial by a nonzero scalar $c \in F \setminus \{0\}$ preserves
`MvPolynomial.SatisfiesCafureMateraBound`. -/
theorem satisfiesCafureMateraBound_smul_iff_of_ne_zero {F : Type*} [Field F] [Fintype F]
    {σ : Type*} [Fintype σ] {c : F} (hc : c ≠ 0) (f : MvPolynomial σ F) :
    SatisfiesCafureMateraBound F (c • f) ↔ SatisfiesCafureMateraBound F f := by
  simp [hc]

/-- Multiplying a polynomial by a nonzero constant $C(c)$ preserves
`MvPolynomial.SatisfiesCafureMateraBound`. -/
theorem satisfiesCafureMateraBound_C_mul_iff_of_ne_zero {F : Type*} [Field F] [Fintype F]
    {σ : Type*} [Fintype σ] {c : F} (hc : c ≠ 0) (f : MvPolynomial σ F) :
    SatisfiesCafureMateraBound F (C c * f) ↔ SatisfiesCafureMateraBound F f := by
  rw [← smul_eq_C_mul]
  exact satisfiesCafureMateraBound_smul_iff_of_ne_zero hc f

/-- Absolute irreducibility is invariant under mapping coefficients along a field isomorphism
$e : F \simeq+* K$. -/
theorem isAbsolutelyIrreducible_map_ringEquiv_iff {F K σ : Type*} [Field F] [Field K]
    (e : F ≃+* K) (f : MvPolynomial σ F) :
    (MvPolynomial.map (e : F →+* K) f).IsAbsolutelyIrreducible ↔ f.IsAbsolutelyIrreducible := by
  let _ : Algebra F K := e.toRingHom.toAlgebra
  exact isAbsolutelyIrreducible_map_iff

/-- **Unconditional Hyperplane Base Case**: every polynomial $f \in F[X_i \mid i \in \sigma]$ of
total degree $1$ over a finite field $F$ satisfies `MvPolynomial.SatisfiesCafureMateraBound`
with zero deviation $|N_F(f) - |F|^{|\sigma| - 1}| = 0$. -/
theorem satisfiesCafureMateraBound_of_totalDegree_eq_one {F : Type*} [Field F] [Fintype F]
    {σ : Type*} [Fintype σ] {f : MvPolynomial σ F} (hf : f.totalDegree = 1) :
    SatisfiesCafureMateraBound F f := by
  rw [satisfiesCafureMateraBound_iff, affineHypersurfaceCard_of_totalDegree_eq_one hf]
  simpa using cafureMateraError_nonneg _ _ _

/-- **Unconditional $d = 1$ Degree Collapse**: in one variable ($|\sigma| = 1$), every
absolutely irreducible polynomial $f \in F[X_i \mid i \in \sigma]$ has total degree $1$. -/
theorem totalDegree_eq_one_of_card_eq_one {F σ : Type*} [Field F] [Fintype σ]
    (hd : Fintype.card σ = 1) {f : MvPolynomial σ F} (hf : f.IsAbsolutelyIrreducible) :
    f.totalDegree = 1 := by
  let eσ : σ ≃ Fin 1 := Fintype.equivFinOfCardEq hd
  have hirr : (rename eσ f).IsAbsolutelyIrreducible := isAbsolutelyIrreducible_rename_iff.mpr hf
  have hdeg : (rename eσ f).totalDegree = f.totalDegree := by
    simpa only [renameEquiv_apply] using totalDegree_renameEquiv eσ f
  rw [← hdeg]
  exact isAbsolutelyIrreducible_iff_totalDegree_eq_one.mp hirr

/-- In one variable ($|\sigma| = 1$), every absolutely irreducible polynomial
$f \in F[X_i \mid i \in \sigma]$ over a finite field $F$ has a unique rational zero
($|V_F(f)| = 1$). -/
theorem affineHypersurfaceCard_eq_one_of_card_eq_one {F : Type*} [Field F] [Fintype F]
    {σ : Type*} [Fintype σ] (hd : Fintype.card σ = 1) {f : MvPolynomial σ F}
    (hf : f.IsAbsolutelyIrreducible) :
    affineHypersurfaceCard F f = 1 := by
  rw [affineHypersurfaceCard_of_totalDegree_eq_one (totalDegree_eq_one_of_card_eq_one hd hf), hd]
  simp

/-- **Unconditional $d = 1$ Base Case**: in one variable ($|\sigma| = 1$), every absolutely
irreducible polynomial $f \in F[X_i \mid i \in \sigma]$ over a finite field $F$ satisfies
`MvPolynomial.SatisfiesCafureMateraBound` unconditionally. -/
theorem satisfiesCafureMateraBound_of_card_eq_one {F : Type*} [Field F] [Fintype F]
    {σ : Type*} [Fintype σ] (hd : Fintype.card σ = 1) {f : MvPolynomial σ F}
    (hf : f.IsAbsolutelyIrreducible) :
    SatisfiesCafureMateraBound F f :=
  satisfiesCafureMateraBound_of_totalDegree_eq_one (totalDegree_eq_one_of_card_eq_one hd hf)

/-- **Unconditional Nonlinear Parabola Base Case**: over every finite field $F$, the degree-$2$
parabola $X_0^2 - X_1 \in F[X_0, X_1]$ satisfies `MvPolynomial.SatisfiesCafureMateraBound`
unconditionally with zero deviation. -/
theorem satisfiesCafureMateraBound_X_zero_sq_sub_X_one (F : Type*) [Field F] [Fintype F] :
    SatisfiesCafureMateraBound F (X 0 ^ 2 - X 1 : MvPolynomial (Fin 2) F) := by
  rw [satisfiesCafureMateraBound_iff, affineHypersurfaceCard_X_zero_sq_sub_X_one,
    totalDegree_X_zero_sq_sub_X_one, Fintype.card_fin]
  simpa using cafureMateraError_nonneg (Fintype.card F) 2 2

/-- Concrete positive `Nontrivial` witness for `MvPolynomial.SatisfiesCafureMateraBound`: the
coordinate hyperplane $X_0 = 0$ in $\mathbb{A}^2(\mathbb{F}_2)$ satisfies the bound. -/
theorem satisfiesCafureMateraBound_X_zero_fin_two_zmod_two :
    SatisfiesCafureMateraBound (ZMod 2) (X 0 : MvPolynomial (Fin 2) (ZMod 2)) :=
  satisfiesCafureMateraBound_of_totalDegree_eq_one (totalDegree_X 0)

private lemma rpow_div_three_pow_three {a m : ℝ} (ha : 0 ≤ a) :
    (a ^ (m / 3)) ^ 3 = a ^ m := by
  have hexp : m / 3 * ((3 : ℕ) : ℝ) = m := by push_cast; ring
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha, hexp]

private lemma lt_of_cube_lt {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 3 < y ^ 3) : x < y := by
  by_contra! hle
  linarith [pow_le_pow_left₀ hy hle 3]

private lemma lt_rpow_div_three_of_pow_three_lt {a b m : ℝ} (hb : 0 ≤ b)
    (h : a ^ 3 < b ^ m) : a < b ^ (m / 3) :=
  lt_of_cube_lt (by positivity) (by rwa [rpow_div_three_pow_three hb])

private lemma rpow_div_three_lt_of_lt_pow_three {a b m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ m < b ^ 3) : a ^ (m / 3) < b :=
  lt_of_cube_lt hb (by rwa [rpow_div_three_pow_three ha])

/-- Over every finite field $F$ of cardinality $|F| \ge 105$, the reducible quadratic curve
$X_0 (X_0 - 1) = 0$ in $\mathbb{A}^2(F)$ violates `MvPolynomial.SatisfiesCafureMateraBound`,
demonstrating that absolute irreducibility cannot be omitted from the Cafure--Matera bound. -/
theorem not_satisfiesCafureMateraBound_X_zero_mul_X_zero_sub_one {F : Type*} [Field F] [Fintype F]
    (hq : 105 ≤ Fintype.card F) :
    ¬ SatisfiesCafureMateraBound F (X 0 * (X 0 - 1) : MvPolynomial (Fin 2) F) := by
  rw [satisfiesCafureMateraBound_iff, affineHypersurfaceCard_X_zero_mul_X_zero_sub_one,
    totalDegree_X_zero_mul_X_zero_sub_one, Fintype.card_fin]
  have h2_lt : (2 : ℝ) ^ ((13 : ℝ) / 3) < 21 :=
    rpow_div_three_lt_of_lt_pow_three (by norm_num) (by norm_num) (by norm_num)
  have herr : cafureMateraError (Fintype.card F) 2 2 < 105 := by
    rw [cafureMateraError_two_right]
    have hr0 : ((Fintype.card F : ℝ) ^ ((2 : ℕ) - 2 : ℝ)) = 1 := by norm_num
    rw [hr0, mul_one]
    linarith
  have hq_real : (105 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq
  have habs :
      (Fintype.card F : ℝ) ≤
        |((2 * Fintype.card F : ℕ) : ℝ) - (Fintype.card F : ℝ) ^ (2 - 1)| := by
    push_cast
    have hsub :
        2 * (Fintype.card F : ℝ) - (Fintype.card F : ℝ) ^ 1 = (Fintype.card F : ℝ) := by
      ring
    rw [hsub, abs_of_nonneg (Nat.cast_nonneg _)]
  linarith

section ConcreteWitness107

/-- Primality witness for `107`, used locally for the concrete `ZMod 107` counterexample. -/
local instance instFactPrime107 : Fact (Nat.Prime 107) := ⟨by norm_num⟩

/-- Concrete negative `Nontrivial` witness for `MvPolynomial.SatisfiesCafureMateraBound` over
$\mathbb{F}_{107}$. -/
theorem not_satisfiesCafureMateraBound_reducible_zmod_107 :
    ¬ SatisfiesCafureMateraBound (ZMod 107)
      (X 0 * (X 0 - 1) : MvPolynomial (Fin 2) (ZMod 107)) := by
  apply not_satisfiesCafureMateraBound_X_zero_mul_X_zero_sub_one
  rw [ZMod.card]
  omega

/-- Unconditional negative `Nontrivial` witness showing that
`MvPolynomial.SatisfiesCafureMateraBound` is non-tautological without absolute irreducibility. -/
theorem exists_nontrivial_not_satisfiesCafureMateraBound :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (σ : Type) (_ : Fintype σ) (_ : Nontrivial σ)
      (f : MvPolynomial σ F), ¬ SatisfiesCafureMateraBound F f :=
  ⟨ZMod 107, inferInstance, inferInstance, Fin 2, inferInstance, inferInstance,
    X 0 * (X 0 - 1), not_satisfiesCafureMateraBound_reducible_zmod_107⟩

end ConcreteWitness107

/-- Elementary fractional-power inequality $10 < 4^{5/3}$ (equivalent upon cubing to
$1000 < 1024 = 4^5$). -/
lemma ten_lt_four_rpow_five_div_three : (10 : ℝ) < (4 : ℝ) ^ ((5 : ℝ) / 3) :=
  lt_rpow_div_three_of_pow_three_lt (by norm_num) (by norm_num)

private lemma cafureMateraError_lt_of_pow_six_lt {q d δ : ℕ} (hd : 1 ≤ d) (hδ : 3 ≤ δ)
    (hq : δ ^ 6 < q) :
    cafureMateraError q d δ <
      (((δ : ℝ) - 1) * ((δ : ℝ) - 2) * ((δ : ℝ) ^ 3)⁻¹ +
        5 * ((δ : ℝ) ^ ((5 : ℝ) / 3))⁻¹) * (q : ℝ) ^ (d - 1) := by
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast (by omega : 0 < δ)
  have hδ3 : (3 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  have hq_gt : (δ : ℝ) ^ 6 < (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := lt_trans (by positivity) hq_gt
  rw [cafureMateraError_eq]
  have hr1 :
      (q : ℝ) ^ ((d : ℝ) - 3 / 2) = (q : ℝ) ^ (d - 1) * (Real.sqrt (q : ℝ))⁻¹ := by
    have hexp : (d : ℝ) - 3 / 2 = ((d - 1 : ℕ) : ℝ) + (-(1 / 2 : ℝ)) := by
      rw [Nat.cast_sub hd]
      ring
    rw [hexp, Real.rpow_add hq_pos, Real.rpow_natCast, Real.rpow_neg hq_pos.le, Real.sqrt_eq_rpow]
  have hr2 : (q : ℝ) ^ ((d : ℝ) - 2) = (q : ℝ) ^ (d - 1) * (q : ℝ)⁻¹ := by
    have hexp : (d : ℝ) - 2 = ((d - 1 : ℕ) : ℝ) + (-1 : ℝ) := by
      rw [Nat.cast_sub hd]
      ring
    rw [hexp, Real.rpow_add hq_pos, Real.rpow_natCast, Real.rpow_neg_one]
  rw [hr1, hr2]
  have hsqrt : (δ : ℝ) ^ 3 < Real.sqrt (q : ℝ) := by
    have hsq : ((δ : ℝ) ^ 3) ^ 2 = (δ : ℝ) ^ 6 := by ring
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (δ : ℝ) ^ 3), hsq]
    exact Real.sqrt_lt_sqrt (by positivity) hq_gt
  have hterm1 : ((δ : ℝ) - 1) * ((δ : ℝ) - 2) * (Real.sqrt (q : ℝ))⁻¹ <
      ((δ : ℝ) - 1) * ((δ : ℝ) - 2) * ((δ : ℝ) ^ 3)⁻¹ :=
    mul_lt_mul_of_pos_left (inv_strictAnti₀ (by positivity) hsqrt) (by nlinarith)
  have hinv_q : (q : ℝ)⁻¹ < ((δ : ℝ) ^ 6)⁻¹ := inv_strictAnti₀ (by positivity) hq_gt
  have hrpow6 : ((δ : ℝ) ^ 6)⁻¹ = (δ : ℝ) ^ (-6 : ℝ) := by
    have h6 : (-6 : ℝ) = -((6 : ℕ) : ℝ) := by norm_num
    rw [h6, Real.rpow_neg hδ_pos.le, Real.rpow_natCast]
  have hprod_rpow : (δ : ℝ) ^ ((13 : ℝ) / 3) * (δ : ℝ) ^ (-6 : ℝ) =
      ((δ : ℝ) ^ ((5 : ℝ) / 3))⁻¹ := by
    rw [← Real.rpow_add hδ_pos]
    have hexp : ((13 : ℝ) / 3) + (-6 : ℝ) = -((5 : ℝ) / 3) := by norm_num
    rw [hexp, Real.rpow_neg hδ_pos.le]
  have hterm2 : 5 * (δ : ℝ) ^ ((13 : ℝ) / 3) * (q : ℝ)⁻¹ <
      5 * ((δ : ℝ) ^ ((5 : ℝ) / 3))⁻¹ := by
    calc
      5 * (δ : ℝ) ^ ((13 : ℝ) / 3) * (q : ℝ)⁻¹ <
          5 * (δ : ℝ) ^ ((13 : ℝ) / 3) * ((δ : ℝ) ^ 6)⁻¹ :=
        mul_lt_mul_of_pos_left hinv_q (by positivity)
      _ = 5 * ((δ : ℝ) ^ ((5 : ℝ) / 3))⁻¹ := by rw [hrpow6, mul_assoc, hprod_rpow]
  have hpow_pos : (0 : ℝ) < (q : ℝ) ^ (d - 1) := by positivity
  calc
    ((δ : ℝ) - 1) * ((δ : ℝ) - 2) * ((q : ℝ) ^ (d - 1) * (Real.sqrt (q : ℝ))⁻¹) +
        5 * (δ : ℝ) ^ ((13 : ℝ) / 3) * ((q : ℝ) ^ (d - 1) * (q : ℝ)⁻¹) =
        (((δ : ℝ) - 1) * ((δ : ℝ) - 2) * (Real.sqrt (q : ℝ))⁻¹ +
          5 * (δ : ℝ) ^ ((13 : ℝ) / 3) * (q : ℝ)⁻¹) * (q : ℝ) ^ (d - 1) := by ring
    _ < (((δ : ℝ) - 1) * ((δ : ℝ) - 2) * ((δ : ℝ) ^ 3)⁻¹ +
          5 * ((δ : ℝ) ^ ((5 : ℝ) / 3))⁻¹) * (q : ℝ) ^ (d - 1) :=
      mul_lt_mul_of_pos_right (add_lt_add hterm1 hterm2) hpow_pos

/-- Whenever $d \ge 1$, $\delta \ge 4$, and $q > \delta^6$, the Cafure--Matera error term satisfies
$E_{\mathrm{CM}}(q, d, \delta) < \frac{3}{4} q^{d - 1}$. -/
theorem cafureMateraError_lt_three_div_four_mul_pow {q d δ : ℕ} (hd : 1 ≤ d) (hδ : 4 ≤ δ)
    (hq : δ ^ 6 < q) :
    cafureMateraError q d δ < (3 / 4 : ℝ) * (q : ℝ) ^ (d - 1) := by
  refine (cafureMateraError_lt_of_pow_six_lt hd (by omega) hq).trans_le
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hδ4 : (4 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  have h1 : ((δ : ℝ) - 1) * ((δ : ℝ) - 2) * ((δ : ℝ) ^ 3)⁻¹ ≤ 1 / 4 := by
    have hquad : ((δ : ℝ) - 1) * ((δ : ℝ) - 2) ≤ (δ : ℝ) ^ 2 := by nlinarith
    calc
      ((δ : ℝ) - 1) * ((δ : ℝ) - 2) * ((δ : ℝ) ^ 3)⁻¹ ≤
          (δ : ℝ) ^ 2 * ((δ : ℝ) ^ 3)⁻¹ :=
        mul_le_mul_of_nonneg_right hquad (by positivity)
      _ = (δ : ℝ)⁻¹ := by
        have hne : (δ : ℝ) ≠ 0 := by linarith
        field_simp [hne]
      _ ≤ 1 / 4 := by
        rw [one_div]
        exact inv_anti₀ (by norm_num) hδ4
  have h2 : 5 * ((δ : ℝ) ^ ((5 : ℝ) / 3))⁻¹ ≤ 1 / 2 := by
    have h10 : (10 : ℝ) ≤ (δ : ℝ) ^ ((5 : ℝ) / 3) :=
      ten_lt_four_rpow_five_div_three.le.trans
        (Real.rpow_le_rpow (by norm_num) hδ4 (by positivity))
    have hinv : ((δ : ℝ) ^ ((5 : ℝ) / 3))⁻¹ ≤ (10 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) h10
    linarith
  linarith

/-- Elementary fractional-power inequality $6 < 3^{5/3}$ (equivalent upon cubing to
$216 < 243 = 3^5$). -/
lemma six_lt_three_rpow_five_div_three : (6 : ℝ) < (3 : ℝ) ^ ((5 : ℝ) / 3) :=
  lt_rpow_div_three_of_pow_three_lt (by norm_num) (by norm_num)

/-- At degree $\delta = 3$, whenever $d \ge 1$ and $q > 3^6 = 729$, the Cafure--Matera error term
satisfies $E_{\mathrm{CM}}(q, d, 3) < \frac{49}{54} q^{d - 1}$. -/
theorem cafureMateraError_three_lt_mul_pow {q d : ℕ} (hd : 1 ≤ d) (hq : 3 ^ 6 < q) :
    cafureMateraError q d 3 < (49 / 54 : ℝ) * (q : ℝ) ^ (d - 1) := by
  refine (cafureMateraError_lt_of_pow_six_lt hd le_rfl hq).trans_le
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  push_cast
  have hinv : ((3 : ℝ) ^ ((5 : ℝ) / 3))⁻¹ ≤ (6 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) six_lt_three_rpow_five_div_three.le
  linarith [show ((3 : ℝ) - 1) * ((3 : ℝ) - 2) * ((3 : ℝ) ^ 3)⁻¹ = 2 / 27 by norm_num]

end SatisfiesCafureMateraBound

/-! ### 2. Cafure--Matera affine hypersurface point-count theorem -/

section CafureMateraTheorem

/-- **Cafure--Matera Explicit Affine Hypersurface Point-Count Theorem**: for every finite field $F$,
every finite variable index type $\sigma$, and every absolutely irreducible polynomial
$f \in F[X_i \mid i \in \sigma]$ of total degree $\delta = \deg(f)$ (automatically satisfying
$\delta \ge 1$ and $|\sigma| \ge 1$), the rational zero count $N_F(f)$ satisfies
$$
\bigl||V_F(f)| - |F|^{|\sigma| - 1}\bigr|
  \le (\delta - 1)(\delta - 2)\, |F|^{|\sigma| - 3/2} + 5\, \delta^{13/3}\, |F|^{|\sigma| - 2}.
$$ -/
theorem cafureMatera_bound {F : Type u} [Field F] [Fintype F]
    {σ : Type v} [Fintype σ] {f : MvPolynomial σ F}
    (hf : f.IsAbsolutelyIrreducible) :
    SatisfiesCafureMateraBound F f := by
  have hσ1 : 1 ≤ Fintype.card σ := one_le_card_of_one_le_totalDegree hf.totalDegree_pos
  have hd1 : 1 ≤ f.totalDegree := hf.totalDegree_pos
  rcases eq_or_lt_of_le hσ1 with hσ_eq | hσ_ge2
  · exact satisfiesCafureMateraBound_of_card_eq_one hσ_eq.symm hf
  · rcases eq_or_lt_of_le hd1 with hd_eq | hd_ge2
    · exact satisfiesCafureMateraBound_of_totalDegree_eq_one hd_eq.symm
    · exact abs_affineHypersurfaceCard_sub_pow_le_cafureMateraError_of_two_le hf hσ_ge2 hd_ge2

end CafureMateraTheorem

/-! ### 3. Lang--Weil, scheme-theoretic variety, Gow sandwich, and nonzero-zero corollaries -/

section CafureMateraCorollaries

/-- Direct Cafure--Matera inequality for the rational point count of any absolutely irreducible
polynomial $f \in F[X_\sigma]$ over a finite field $F$. -/
theorem abs_affineHypersurfaceCard_sub_pow_le_cafureMateraError
    {F : Type u} [Field F] [Fintype F] {σ : Type v} [Fintype σ] {f : MvPolynomial σ F}
    (hf : f.IsAbsolutelyIrreducible) :
    |(affineHypersurfaceCard F f : ℝ) - (Fintype.card F : ℝ) ^ (Fintype.card σ - 1)| ≤
      cafureMateraError (Fintype.card F) (Fintype.card σ) f.totalDegree :=
  cafureMatera_bound hf

section SchemeVariety
open AlgebraicGeometry

/-- **Scheme-Theoretic Cafure--Matera Variety Bound**: for any nonzero polynomial
$f \in F[X_\sigma]$ over a finite field $F$ whose affine hypersurface scheme
$V(f) \to \mathrm{Spec}(F)$ is a geometrically integral variety over $F$, the rational section
count $|V(f)(F)|$ satisfies the explicit Cafure--Matera point-count bound. -/
theorem abs_numberOfRationalPoints_affineHypersurface_sub_pow_le
    {F σ : Type u} [Field F] [Fintype F] [Fintype σ] {f : MvPolynomial σ F} (hf : f ≠ 0)
    [hvar : (affineHypersurface f).IsGeometricallyIntegralVarietyOver F] :
    |((affineHypersurface f ↘ Spec (.of F)).numberOfRationalPoints F : ℝ) -
        (Fintype.card F : ℝ) ^ (Fintype.card σ - 1)| ≤
      cafureMateraError (Fintype.card F) (Fintype.card σ) f.totalDegree := by
  rw [affineHypersurface.numberOfRationalPoints_eq_affineHypersurfaceCard]
  exact abs_affineHypersurfaceCard_sub_pow_le_cafureMateraError
    ((affineHypersurface.isGeometricallyIntegralVarietyOver_iff hf).mp hvar)

end SchemeVariety

/-- Explicit degree-only Lang--Weil upper bound with dimension-independent constant
$C(\delta) = (\delta - 1)(\delta - 2) + 5 \delta^{13/3}$ for any absolutely irreducible polynomial
$f \in F[X_\sigma]$ over a finite field $F$. -/
theorem abs_affineHypersurfaceCard_sub_pow_le_mul_rpow
    {F : Type u} [Field F] [Fintype F] {σ : Type v} [Fintype σ] {f : MvPolynomial σ F}
    (hf : f.IsAbsolutelyIrreducible) :
    |(affineHypersurfaceCard F f : ℝ) - (Fintype.card F : ℝ) ^ (Fintype.card σ - 1)| ≤
      (((f.totalDegree : ℝ) - 1) * ((f.totalDegree : ℝ) - 2) +
        5 * (f.totalDegree : ℝ) ^ ((13 : ℝ) / 3)) *
          (Fintype.card F : ℝ) ^ ((Fintype.card σ : ℝ) - 3 / 2) :=
  (abs_affineHypersurfaceCard_sub_pow_le_cafureMateraError hf).trans
    (cafureMateraError_le_mul_rpow (Nat.one_le_of_lt Fintype.one_lt_card))

/-- **Lang--Weil Affine Hypersurface Point-Count Theorem**: for every finite index type $\sigma$
and every degree $\delta \in \mathbb{N}$, there exists a uniform constant $C \ge 0$ such that
every absolutely irreducible polynomial $f \in F[X_\sigma]$ of total degree $\delta$ over any
finite field $F$ satisfies $\bigl||V_F(f)| - |F|^{|\sigma| - 1}\bigr| \le C |F|^{|\sigma| - 3/2}$.
-/
theorem exists_langWeil_constant (σ : Type v) [Fintype σ] (δ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (F : Type u) [Field F] [Fintype F] (f : MvPolynomial σ F),
        f.totalDegree = δ → f.IsAbsolutelyIrreducible →
        |(affineHypersurfaceCard F f : ℝ) - (Fintype.card F : ℝ) ^ (Fintype.card σ - 1)| ≤
          C * (Fintype.card F : ℝ) ^ ((Fintype.card σ : ℝ) - 3 / 2) := by
  refine ⟨((δ : ℝ) - 1) * ((δ : ℝ) - 2) + 5 * (δ : ℝ) ^ ((13 : ℝ) / 3),
    add_nonneg (sub_one_mul_sub_two_natCast_nonneg δ) (by positivity),
    fun F _ _ f hf hirr ↦ ?_⟩
  simpa [hf] using abs_affineHypersurfaceCard_sub_pow_le_mul_rpow hirr

private theorem abs_affineHypersurfaceCard_sub_pow_lt_three_div_four_mul_pow
    {F : Type u} [Field F] [Fintype F] {σ : Type v} [Fintype σ] {f : MvPolynomial σ F}
    (hf : f.IsAbsolutelyIrreducible) (hdeg : 4 ≤ f.totalDegree)
    (hq : f.totalDegree ^ 6 < Fintype.card F) :
    |(affineHypersurfaceCard F f : ℝ) - (Fintype.card F : ℝ) ^ (Fintype.card σ - 1)| <
      (3 / 4 : ℝ) * (Fintype.card F : ℝ) ^ (Fintype.card σ - 1) :=
  (abs_affineHypersurfaceCard_sub_pow_le_cafureMateraError hf).trans_lt
    (cafureMateraError_lt_three_div_four_mul_pow
      (one_le_card_of_one_le_totalDegree hf.totalDegree_pos) hdeg hq)

/-- **Gow's Quantitative Lower Bound**: for every absolutely irreducible polynomial
$f \in F[X_i \mid i \in \sigma]$ of total degree $\delta \ge 4$ over a finite field $F$ with
$|F| > \delta^6$, one has $|F|^{|\sigma| - 1} \le 4 |V_F(f)|$. -/
theorem pow_card_sub_one_le_four_mul_affineHypersurfaceCard
    {F : Type u} [Field F] [Fintype F] {σ : Type v} [Fintype σ] {f : MvPolynomial σ F}
    (hf : f.IsAbsolutelyIrreducible) (hdeg : 4 ≤ f.totalDegree)
    (hq : f.totalDegree ^ 6 < Fintype.card F) :
    Fintype.card F ^ (Fintype.card σ - 1) ≤ 4 * affineHypersurfaceCard F f := by
  have hlow :=
    (abs_lt.mp (abs_affineHypersurfaceCard_sub_pow_lt_three_div_four_mul_pow hf hdeg hq)).1
  exact le_of_lt (by exact_mod_cast show ((Fintype.card F ^ (Fintype.card σ - 1) : ℕ) : ℝ) <
    ((4 * affineHypersurfaceCard F f : ℕ) : ℝ) by push_cast; linarith)

/-- **Gow's Quantitative Upper Bound**: for every absolutely irreducible polynomial
$f \in F[X_i \mid i \in \sigma]$ of total degree $\delta \ge 4$ over a finite field $F$ with
$|F| > \delta^6$, one has $4 |V_F(f)| \le 7 |F|^{|\sigma| - 1}$. -/
theorem four_mul_affineHypersurfaceCard_le_seven_mul_pow
    {F : Type u} [Field F] [Fintype F] {σ : Type v} [Fintype σ] {f : MvPolynomial σ F}
    (hf : f.IsAbsolutelyIrreducible) (hdeg : 4 ≤ f.totalDegree)
    (hq : f.totalDegree ^ 6 < Fintype.card F) :
    4 * affineHypersurfaceCard F f ≤ 7 * Fintype.card F ^ (Fintype.card σ - 1) := by
  have hhigh :=
    (abs_lt.mp (abs_affineHypersurfaceCard_sub_pow_lt_three_div_four_mul_pow hf hdeg hq)).2
  exact le_of_lt (by exact_mod_cast show ((4 * affineHypersurfaceCard F f : ℕ) : ℝ) <
    ((7 * Fintype.card F ^ (Fintype.card σ - 1) : ℕ) : ℝ) by push_cast; linarith)

/-- Every absolutely irreducible cubic polynomial ($\deg(f) = 3$) over a finite field $F$ with
$|F| > 3^6$ satisfies $5 |F|^{|\sigma| - 1} < 54 |V_F(f)|$. -/
theorem five_mul_pow_lt_fiftyFour_mul_affineHypersurfaceCard_of_deg_eq_three
    {F : Type u} [Field F] [Fintype F] {σ : Type v} [Fintype σ] {f : MvPolynomial σ F}
    (hf : f.IsAbsolutelyIrreducible) (hdeg : f.totalDegree = 3)
    (hq : 3 ^ 6 < Fintype.card F) :
    5 * Fintype.card F ^ (Fintype.card σ - 1) < 54 * affineHypersurfaceCard F f := by
  have habs := abs_affineHypersurfaceCard_sub_pow_le_cafureMateraError hf
  rw [hdeg] at habs
  have hlow := (abs_lt.mp (habs.trans_lt
    (cafureMateraError_three_lt_mul_pow
      (one_le_card_of_one_le_totalDegree hf.totalDegree_pos) hq))).1
  exact_mod_cast show ((5 * Fintype.card F ^ (Fintype.card σ - 1) : ℕ) : ℝ) <
    ((54 * affineHypersurfaceCard F f : ℕ) : ℝ) by push_cast; linarith

/-- Every absolutely irreducible polynomial $f \in F[X_i \mid i \in \sigma]$ of total degree
$\delta \ge 3$ in dimension $|\sigma| \ge 2$ over a finite field of size $|F| > \delta^6$ has at
least $2$ rational zeros. -/
theorem two_le_affineHypersurfaceCard_of_three_le
    {F : Type u} [Field F] [Fintype F] {σ : Type v} [Fintype σ] {f : MvPolynomial σ F}
    (hf : f.IsAbsolutelyIrreducible) (hdeg : 3 ≤ f.totalDegree) (hd : 2 ≤ Fintype.card σ)
    (hq : f.totalDegree ^ 6 < Fintype.card F) :
    2 ≤ affineHypersurfaceCard F f := by
  have hpow_ge : Fintype.card F ≤ Fintype.card F ^ (Fintype.card σ - 1) := by
    simpa using Nat.pow_le_pow_right Fintype.card_pos (show 1 ≤ Fintype.card σ - 1 by omega)
  rcases eq_or_lt_of_le hdeg with h3 | h4
  · have hq3 : 3 ^ 6 < Fintype.card F := by simpa [← h3] using hq
    have hbound :=
      five_mul_pow_lt_fiftyFour_mul_affineHypersurfaceCard_of_deg_eq_three hf h3.symm hq3
    omega
  · have hbound := pow_card_sub_one_le_four_mul_affineHypersurfaceCard hf h4 hq
    have h4097 : 4 ^ 6 < Fintype.card F := lt_of_le_of_lt (Nat.pow_le_pow_left h4 6) hq
    omega

/-- Every absolutely irreducible polynomial $f \in F[X_i \mid i \in \sigma]$ of total degree
$\delta \ge 3$ in dimension $|\sigma| \ge 2$ over a finite field of size $|F| > \delta^6$ admits a
nonzero rational zero $x \in F^\sigma \setminus \{0\}$ with $f(x) = 0$. -/
theorem exists_ne_zero_eval_eq_zero_of_three_le
    {F : Type u} [Field F] [Fintype F] {σ : Type v} [Fintype σ] {f : MvPolynomial σ F}
    (hf : f.IsAbsolutelyIrreducible) (hdeg : 3 ≤ f.totalDegree) (hd : 2 ≤ Fintype.card σ)
    (hq : f.totalDegree ^ 6 < Fintype.card F) :
    ∃ x : σ → F, x ≠ 0 ∧ eval x f = 0 :=
  exists_ne_zero_eval_eq_zero_of_two_le_affineHypersurfaceCard
    (two_le_affineHypersurfaceCard_of_three_le hf hdeg hd hq)

/-- If $f \in F[X_i \mid i \in \sigma]$ is homogeneous of degree $\delta \ge 3$ and absolutely
irreducible with $|\sigma| \ge 2$ and $|F| > \delta^6$, then $|V_F(f)| \ge 2$. -/
theorem two_le_affineHypersurfaceCard_of_isHomogeneous
    {F : Type u} [Field F] [Fintype F] {σ : Type v} [Fintype σ] {f : MvPolynomial σ F} {δ : ℕ}
    (hhom : f.IsHomogeneous δ) (hf : f.IsAbsolutelyIrreducible)
    (hδ : 3 ≤ δ) (hd : 2 ≤ Fintype.card σ) (hq : δ ^ 6 < Fintype.card F) :
    2 ≤ affineHypersurfaceCard F f := by
  have hdeg : f.totalDegree = δ := hhom.totalDegree hf.ne_zero
  exact two_le_affineHypersurfaceCard_of_three_le hf (hdeg ▸ hδ) hd (hdeg ▸ hq)

/-- **Existence of Nonzero Rational Zeros on Homogeneous Hypersurfaces**: if
$f \in F[X_i \mid i \in \sigma]$ is homogeneous of degree $\delta \ge 3$ and absolutely irreducible
with $|\sigma| \ge 2$ and $|F| > \delta^6$, then $f$ admits a nonzero rational zero
$x \in F^\sigma \setminus \{0\}$ with $f(x) = 0$. -/
theorem exists_ne_zero_eval_eq_zero_of_isHomogeneous
    {F : Type u} [Field F] [Fintype F] {σ : Type v} [Fintype σ] {f : MvPolynomial σ F} {δ : ℕ}
    (hhom : f.IsHomogeneous δ) (hf : f.IsAbsolutelyIrreducible)
    (hδ : 3 ≤ δ) (hd : 2 ≤ Fintype.card σ) (hq : δ ^ 6 < Fintype.card F) :
    ∃ x : σ → F, x ≠ 0 ∧ eval x f = 0 :=
  exists_ne_zero_eval_eq_zero_of_two_le_affineHypersurfaceCard
    (two_le_affineHypersurfaceCard_of_isHomogeneous hhom hf hδ hd hq)

end CafureMateraCorollaries

end MvPolynomial
