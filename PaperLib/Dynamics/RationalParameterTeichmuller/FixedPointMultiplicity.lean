module

public import PaperLib.Dynamics.RationalParameterTeichmuller.ProjectiveMultiplier

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Projective Fixed-Point Multiplicity, Dynamical Classes, and Reciprocal Charts

Canonical embedding of nonzero polynomials into $\mathrm{Rat}_{\deg P}(K)$ (`Polynomial.toRatMap`),
non-identity rational maps (`Dynamics.RatMap.IsNotIdentity`), projective fixed-point multiplicity
(`Dynamics.RatMap.fixedPtMultiplicity`), multiple, superattracting, and weakly repelling fixed
points (`Dynamics.RatMap.IsMultipleFixedPt`, `Dynamics.IsWeaklyRepellingFixedPt`,
`Dynamics.RatMap.IsSuperattractingFixedPt`, `Dynamics.RatMap.IsWeaklyRepellingFixedPt`), the
reciprocal chart at $\infty$ (`Polynomial.reciprocalChartMap`), $\mathrm{GL}_2$/$\mathrm{PGL}_2$
invariance, Beardon's count $\sum_{z \in \mathrm{Fix}(f)} m(f, z) = d + 1$,
and $\mathbb{Q}$/$\mathbb{C}$ witnesses.

## Main declarations
- `Polynomial.isRationalMapPair_one`, `Polynomial.toRatMap`,
  `Polynomial.fixedPtPoly_pairMobiusConj`, `Polynomial.fixedPtPoly_reflect`,
  `Polynomial.reciprocalChartMap`, `Polynomial.reciprocalChartMap_eq_eval_reflect_div`.
- `Dynamics.IsWeaklyRepellingFixedPt`, `Dynamics.IsRepellingFixedPt.isWeaklyRepellingFixedPt`.
- `Dynamics.RatMap.IsNotIdentity`, `Dynamics.RatMap.IsNotIdentity.of_two_le`,
  `Dynamics.RatMap.isNotIdentity_gl_smul_iff`, `Dynamics.RatMap.isNotIdentity_smul_iff`,
  `Dynamics.RatMap.isNotIdentity_iff_exists_evalP1_ne`.
- `Dynamics.RatMap.fixedPtMultiplicity`, `Dynamics.RatMap.IsMultipleFixedPt`,
  `Dynamics.RatMap.fixedPtMultiplicity_pos_iff`, `Dynamics.RatMap.fixedPtMultiplicity_eq_one_iff`,
  `Dynamics.RatMap.isMultipleFixedPt_iff_projMultiplier_eq_one`,
  `Dynamics.RatMap.fixedPtMultiplicity_gl_smul`, `Dynamics.RatMap.fixedPtMultiplicity_smul`,
  `Dynamics.RatMap.IsNotIdentity.finite_fixedPoints`,
  `Dynamics.RatMap.IsNotIdentity.sum_fixedPtMultiplicity_eq`,
  `Dynamics.RatMap.IsNotIdentity.ncard_fixedPoints_le`.
- `Dynamics.RatMap.IsSuperattractingFixedPt`, `Dynamics.RatMap.IsWeaklyRepellingFixedPt`,
  `Dynamics.RatMap.isSuperattractingFixedPt_finite_iff`,
  `Dynamics.RatMap.isWeaklyRepellingFixedPt_finite_iff`,
  `Dynamics.RatMap.eventuallyEq_reciprocalChartMap_nhds_zero`,
  `Dynamics.RatMap.hasDerivAt_reciprocalChartMap_zero`.

## References

* Mohd Vaseem, *Real non-attractive fixed point conjecture for complex harmonic functions*,
  arXiv:2507.18414 (2025) (source licensed under CC BY 4.0).
-/
@[expose] public section
open Filter Topology
open scoped Matrix MatrixGroups Pointwise Polynomial

namespace Polynomial
section PolyToRatMap
variable {K : Type*} [Field K]
/-- Every nonzero polynomial $P \in K[X]$ forms a rational map pair $(P, 1)$ of formal degree
$\deg P$. -/
lemma isRationalMapPair_one (P : K[X]) (hP : P ≠ 0) : IsRationalMapPair P.natDegree P 1 :=
  (isRationalMapPair_iff P.natDegree P 1).mpr ⟨Or.inl hP, by simp, isCoprime_one_right⟩

/-- Canonical embedding of a nonzero polynomial $P \in K[X]$ as $[P : 1]_{\deg P} \in
\mathrm{Rat}_{\deg P}(K)$. -/
noncomputable def toRatMap (P : K[X]) (hP : P ≠ 0) : Dynamics.RatMap P.natDegree K :=
  Dynamics.RatMap.mkPair P 1 (P.isRationalMapPair_one hP)

/-- Definitional unfolding of `Polynomial.toRatMap`. -/
lemma toRatMap_def (P : K[X]) (hP : P ≠ 0) :
    P.toRatMap hP = Dynamics.RatMap.mkPair P 1 (P.isRationalMapPair_one hP) := rfl

/-- Evaluating `P.toRatMap hP` at an affine point `P1.finite x` gives `P1.finite (P.eval x)`. -/
@[simp, grind =] lemma evalP1_toRatMap_finite (P : K[X]) (hP : P ≠ 0) (x : K) :
    (P.toRatMap hP).evalP1 (P1.finite x) = P1.finite (P.eval x) := by
  rw [toRatMap_def, Dynamics.RatMap.evalP1_mkPair, evalP1_one_right_finite le_rfl]; simp

/-- When $\deg P \ge 1$, `P.toRatMap hP` fixes $\infty \in \mathbb{P}^1(K)$. -/
@[simp, grind =] lemma evalP1_toRatMap_infty {P : K[X]} (hP : P ≠ 0) (hd : 1 ≤ P.natDegree) :
    (P.toRatMap hP).evalP1 P1.infty = P1.infty := by
  have hc1 : (1 : K[X]).coeff P.natDegree = 0 := by rw [coeff_one]; exact ite_eq_right (by omega)
  rw [toRatMap_def, Dynamics.RatMap.evalP1_mkPair, evalP1_infty, Algebra.algebraMap_self,
    RingHom.id_apply, RingHom.id_apply, hc1, P1.mkHom_zero_right]

/-- An affine point `P1.finite x` is fixed by `P.toRatMap hP` iff $P(x) = x$. -/
@[grind =] lemma finite_mem_fixedPoints_toRatMap_iff (P : K[X]) (hP : P ≠ 0) (x : K) :
    P1.finite x ∈ (P.toRatMap hP).fixedPoints ↔ Function.IsFixedPt P.eval x := by
  rw [Dynamics.RatMap.mem_fixedPoints_iff, evalP1_toRatMap_finite, P1.finite_inj,
    Function.IsFixedPt]

/-- When $\deg P \ge 1$, $\infty$ belongs to `(P.toRatMap hP).fixedPoints`. -/
lemma infty_mem_fixedPoints_toRatMap {P : K[X]} (hP : P ≠ 0) (hd : 1 ≤ P.natDegree) :
    P1.infty ∈ (P.toRatMap hP).fixedPoints := by
  rw [Dynamics.RatMap.mem_fixedPoints_iff, evalP1_toRatMap_infty hP hd]

/-- At an affine fixed point $x$ of $P$, the projective multiplier of `P.toRatMap hP` equals
$P'(x)$. -/
lemma projMultiplier_toRatMap_finite {P : K[X]} (hP : P ≠ 0) {x : K}
    (hx : Function.IsFixedPt P.eval x) :
    (P.toRatMap hP).projMultiplier (P1.finite x) = P.derivative.eval x := by
  have hmem : P1.finite x ∈ (P.toRatMap hP).fixedPoints :=
    (finite_mem_fixedPoints_toRatMap_iff P hP x).mpr hx
  rw [toRatMap_def] at hmem ⊢
  rw [Dynamics.RatMap.projMultiplier_mkPair_finite_of_mem hmem]; simp

/-- When $\deg P \ge 2$, the projective multiplier of `P.toRatMap hP` at $\infty$ vanishes. -/
lemma projMultiplier_toRatMap_infty {P : K[X]} (hP : P ≠ 0) (hd : 2 ≤ P.natDegree) :
    (P.toRatMap hP).projMultiplier P1.infty = 0 := by
  have hmem : P1.infty ∈ (P.toRatMap hP).fixedPoints :=
    infty_mem_fixedPoints_toRatMap hP (by omega)
  have hc1 : (1 : K[X]).coeff (P.natDegree - 1) = 0 := by
    rw [coeff_one]; exact ite_eq_right (by omega)
  rw [toRatMap_def] at hmem ⊢
  rw [Dynamics.RatMap.projMultiplier_mkPair_infty_of_mem hmem, hc1, zero_div]
end PolyToRatMap

section FixedPtPolyMobiusConj
variable {R : Type*} [CommRing R]
private lemma homComp_succ_of_natDegree_le {d : ℕ} {p : R[X]} (hp : p.natDegree ≤ d) (A B : R[X]) :
    homComp (d + 1) p A B = B * homComp d p A B := by
  rw [homComp_def, Finset.sum_range_succ, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hp),
    C_0, zero_mul, zero_mul, add_zero, homComp_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [show d + 1 - i = (d - i) + 1 by omega, pow_succ]; ring

/-- Universal $\mathrm{GL}_2(R)$ transformation law for the affine fixed-point polynomial:
$H_{g \star_d (p, q)}(X) = (\det g)\, \Phi_{d + 1}(H_{p, q}; L_{g^{-1}}(X), D_{g^{-1}}(X))$ whenever
$\deg p, \deg q \le d$. -/
theorem fixedPtPoly_pairMobiusConj {d : ℕ} (g : GL (Fin 2) R) {p q : R[X]}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    fixedPtPoly (pairMobiusConj d g (p, q)).1 (pairMobiusConj d g (p, q)).2 =
      C (g.det : R) * homComp (d + 1) (fixedPtPoly p q)
        (mobiusNum (↑g⁻¹ : Matrix (Fin 2) (Fin 2) R))
        (mobiusDen (↑g⁻¹ : Matrix (Fin 2) (Fin 2) R)) := by
  let A := mobiusNum (↑g⁻¹ : Matrix (Fin 2) (Fin 2) R)
  let B := mobiusDen (↑g⁻¹ : Matrix (Fin 2) (Fin 2) R)
  have h1 := homComp_one_mobiusNum_mobius (g : Matrix (Fin 2) (Fin 2) R)
    (↑g⁻¹ : Matrix (Fin 2) (Fin 2) R)
  have h2 := homComp_one_mobiusDen_mobius (g : Matrix (Fin 2) (Fin 2) R)
    (↑g⁻¹ : Matrix (Fin 2) (Fin 2) R)
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mobiusNum_one, homComp_one_mobiusNum] at h1
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mobiusDen_one, homComp_one_mobiusDen] at h2
  have hdet : (g.det : R) = g 0 0 * g 1 1 - g 0 1 * g 1 0 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  have hhom : homComp (d + 1) (fixedPtPoly p q) A B =
      A * homComp d q A B - B * homComp d p A B := by
    rw [fixedPtPoly_def, homComp_sub, show d + 1 = 1 + d by omega,
      homComp_mul natDegree_X_le hq, homComp_one_X, show 1 + d = d + 1 by omega,
      homComp_succ_of_natDegree_le hp]
  rw [hhom, fixedPtPoly_def, pairMobiusConj_fst, pairMobiusConj_snd, hdet]; simp only [C_sub, C_mul]
  linear_combination -(C (g 1 0) * homComp d p A B + C (g 1 1) * homComp d q A B) * h1 +
    (C (g 0 0) * homComp d p A B + C (g 0 1) * homComp d q A B) * h2

private lemma homComp_one_X_eq_reflect {m : ℕ} {r : R[X]} (hr : r.natDegree ≤ m) :
    homComp m r 1 X = reflect m r := by
  ext j; rw [homComp_def, finsetSum_coeff, coeff_reflect]
  by_cases hjm : j ≤ m
  · rw [Finset.sum_eq_single (m - j)]
    · simp [revAt_le hjm, Nat.sub_sub_self hjm, coeff_X_pow]
    · intro i hi _; have := Finset.mem_range.mp hi; simp [coeff_X_pow, show j ≠ m - i by omega]
    · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h
  · rw [revAt_eq_self_of_lt (by omega), coeff_eq_zero_of_natDegree_lt (hr.trans_lt (by omega))]
    exact Finset.sum_eq_zero fun i hi ↦ by
      have := Finset.mem_range.mp hi; simp [coeff_X_pow, show j ≠ m - i by omega]

/-- Reflection identity $H_{\mathcal{R}_d(q), \mathcal{R}_d(p)} = -\mathcal{R}_{d + 1}(H_{p, q})$
for pairs $(p, q)$ of degree at most $d$. -/
lemma fixedPtPoly_reflect {d : ℕ} {p q : R[X]} (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    fixedPtPoly (reflect d q) (reflect d p) = -reflect (d + 1) (fixedPtPoly p q) := by
  have hswap := pairMobiusConj_swapGL hp hq
  have hconj := fixedPtPoly_pairMobiusConj (Dynamics.swapGL R) hp hq
  rw [congrArg Prod.fst hswap, congrArg Prod.snd hswap, Dynamics.swapGL_inv,
    Dynamics.mobiusNum_swapGL, Dynamics.mobiusDen_swapGL, Dynamics.det_swapGL, Units.val_neg,
    Units.val_one, C_neg, C_1, neg_one_mul,
    homComp_one_X_eq_reflect (natDegree_fixedPtPoly_le (hp.trans (Nat.le_succ d)) hq)] at hconj
  exact hconj
end FixedPtPolyMobiusConj

section ReciprocalChart
variable {K : Type*} [Field K]
/-- Reciprocal coordinate chart $h_{p, q}(z) := (p(z^{-1}) / q(z^{-1}))^{-1}$ (with $h_{p, q}(0) :=
0$) associated to $(p, q) \in K[X]^2$ around $\infty \in \mathbb{P}^1(K)$. -/
noncomputable def reciprocalChartMap (p q : K[X]) (z : K) : K := by
  classical exact if z = 0 then 0 else (p.eval z⁻¹ / q.eval z⁻¹)⁻¹

/-- Definitional unfolding of `Polynomial.reciprocalChartMap`. -/
lemma reciprocalChartMap_def (p q : K[X]) (z : K) :
    reciprocalChartMap p q z = by
      classical exact if z = 0 then 0 else (p.eval z⁻¹ / q.eval z⁻¹)⁻¹ := rfl

/-- At the chart origin $0$, `Polynomial.reciprocalChartMap p q` evaluates to $0$. -/
@[simp, grind =] lemma reciprocalChartMap_zero (p q : K[X]) :
    reciprocalChartMap p q (0 : K) = 0 := by rw [reciprocalChartMap_def]; simp

/-- Away from $0$, `Polynomial.reciprocalChartMap p q z` equals `(p.eval z⁻¹ / q.eval z⁻¹)⁻¹`. -/
lemma reciprocalChartMap_of_ne_zero (p q : K[X]) {z : K} (hz : z ≠ 0) :
    reciprocalChartMap p q z = (p.eval z⁻¹ / q.eval z⁻¹)⁻¹ := by
  rw [reciprocalChartMap_def]; classical exact ite_eq_right hz

private lemma eval_reflect_eq_pow_mul_eval_inv {d : ℕ} {r : K[X]} (hr : r.natDegree ≤ d)
    {z : K} (hz : z ≠ 0) :
    (reflect d r).eval z = z ^ d * r.eval z⁻¹ := by
  conv_rhs => rw [r.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hr)]
  rw [← homComp_one_X_eq_reflect hr, homComp_def, eval_finsetSum, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [eval_mul, eval_C, one_pow, mul_one, eval_pow, eval_X]
  rw [inv_pow, show z ^ d = z ^ i * z ^ (d - i) by rw [← pow_add, Nat.add_sub_of_le hi_le],
    ← mul_assoc]
  field_simp [pow_ne_zero i hz]

/-- When $\infty \in \mathrm{Fix}([p : q]_d)$, `Polynomial.reciprocalChartMap p q` agrees pointwise
with $z \mapsto \mathcal{R}_d(q)(z) / \mathcal{R}_d(p)(z)$ on all of $K$. -/
theorem reciprocalChartMap_eq_eval_reflect_div {d : ℕ} {p q : K[X]} (h : IsRationalMapPair d p q)
    (hinf : P1.infty ∈ (Dynamics.RatMap.mkPair p q h).fixedPoints) (z : K) :
    reciprocalChartMap p q z = (reflect d q).eval z / (reflect d p).eval z := by
  by_cases hz : z = 0
  · subst hz
    have hqd := (Dynamics.RatMap.infty_mem_fixedPoints_mkPair_iff p q h).mp hinf
    rw [reciprocalChartMap_zero, ← coeff_zero_eq_eval_zero, coeff_reflect, revAt_zero, hqd,
      zero_div]
  · rw [reciprocalChartMap_of_ne_zero p q hz, inv_div,
      eval_reflect_eq_pow_mul_eval_inv h.natDegree_right_le hz,
      eval_reflect_eq_pow_mul_eval_inv h.natDegree_left_le hz,
      mul_div_mul_left _ _ (pow_ne_zero d hz)]
end ReciprocalChart
end Polynomial

namespace Dynamics
section WeaklyRepelling
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
/-- A weakly repelling fixed point $z \in \mathbb{K}$ of $f \colon \mathbb{K} \to \mathbb{K}$
satisfies $f(z) = z$, differentiability at $z$, and either $1 < \lVert f'(z) \rVert$ or
$f'(z) = 1$. -/
def IsWeaklyRepellingFixedPt (f : 𝕜 → 𝕜) (z : 𝕜) : Prop :=
  Function.IsFixedPt f z ∧ DifferentiableAt 𝕜 f z ∧ (1 < ‖deriv f z‖ ∨ deriv f z = 1)

/-- Definitional unfolding of `Dynamics.IsWeaklyRepellingFixedPt`. -/
lemma isWeaklyRepellingFixedPt_def (f : 𝕜 → 𝕜) (z : 𝕜) :
    IsWeaklyRepellingFixedPt f z =
      (Function.IsFixedPt f z ∧ DifferentiableAt 𝕜 f z ∧ (1 < ‖deriv f z‖ ∨ deriv f z = 1)) := rfl

/-- Characterization of `Dynamics.IsWeaklyRepellingFixedPt`. -/
@[simp, grind =] lemma isWeaklyRepellingFixedPt_iff {f : 𝕜 → 𝕜} {z : 𝕜} :
    IsWeaklyRepellingFixedPt f z ↔
      Function.IsFixedPt f z ∧ DifferentiableAt 𝕜 f z ∧ (1 < ‖deriv f z‖ ∨ deriv f z = 1) :=
  Iff.rfl

/-- A weakly repelling fixed point $z$ of $f$ is fixed by $f$. -/
lemma IsWeaklyRepellingFixedPt.isFixedPt {f : 𝕜 → 𝕜} {z : 𝕜} (h : IsWeaklyRepellingFixedPt f z) :
    Function.IsFixedPt f z := h.1

/-- A weakly repelling fixed point $z$ of $f$ is a point of differentiability of $f$. -/
lemma IsWeaklyRepellingFixedPt.differentiableAt {f : 𝕜 → 𝕜} {z : 𝕜}
    (h : IsWeaklyRepellingFixedPt f z) : DifferentiableAt 𝕜 f z := h.2.1

/-- Every repelling fixed point of $f \colon \mathbb{K} \to \mathbb{K}$ is weakly repelling. -/
lemma IsRepellingFixedPt.isWeaklyRepellingFixedPt {f : 𝕜 → 𝕜} {z : 𝕜}
    (h : IsRepellingFixedPt f z) : IsWeaklyRepellingFixedPt f z :=
  ⟨h.1, h.2.1, Or.inl h.2.2⟩
end WeaklyRepelling

namespace RatMap
section IsNotIdentity
open Polynomial
variable {K : Type*} [Field K] {d : ℕ}
/-- Predicate stating that $f = [p : q]_d \in \mathrm{Rat}_d(K)$ is not the identity map, defined
by algebraic non-vanishing $H_{p, q}(X) = X q(X) - p(X) \neq 0$. -/
def IsNotIdentity (f : RatMap d K) : Prop :=
  Quotient.liftOn f (fun pq ↦ fixedPtPoly pq.val.1 pq.val.2 ≠ 0) fun pq₁ _ ⟨u, hp, hq⟩ ↦
    propext (by simp [hp, hq, fixedPtPoly_C_mul, u.ne_zero])

/-- Definitional unfolding of `Dynamics.RatMap.IsNotIdentity` on `mkPair p q h`. -/
lemma isNotIdentity_def (p q : K[X]) (h : IsRationalMapPair d p q) :
    (mkPair p q h).IsNotIdentity = (fixedPtPoly p q ≠ 0) := rfl

/-- Characterization of `Dynamics.RatMap.IsNotIdentity` on `mkPair p q h`. -/
@[simp, grind =] lemma isNotIdentity_mkPair_iff {p q : K[X]} (h : IsRationalMapPair d p q) :
    (mkPair p q h).IsNotIdentity ↔ fixedPtPoly p q ≠ 0 := Iff.rfl

/-- Every rational map $f \in \mathrm{Rat}_d(K)$ of degree $d \ge 2$ satisfies `IsNotIdentity`. -/
theorem IsNotIdentity.of_two_le (hd : 2 ≤ d) (f : RatMap d K) : f.IsNotIdentity :=
  RatMap.induction_on f fun _ _ h ↦ h.fixedPtPoly_ne_zero hd

/-- For a nonzero polynomial $P \in K[X]$, `P.toRatMap hP` is non-identity iff $P \neq X$. -/
@[simp, grind =] lemma isNotIdentity_toRatMap_iff {P : K[X]} (hP : P ≠ 0) :
    (P.toRatMap hP).IsNotIdentity ↔ P ≠ X := by
  rw [toRatMap_def, isNotIdentity_mkPair_iff, fixedPtPoly_def, mul_one, sub_ne_zero, ne_comm]

/-- If $P \in K[X]$ is nonzero and $P \neq X$, then `P.toRatMap hP` satisfies `IsNotIdentity`. -/
lemma isNotIdentity_toRatMap {P : K[X]} (hP : P ≠ 0) (hPX : P ≠ X) :
    (P.toRatMap hP).IsNotIdentity :=
  (isNotIdentity_toRatMap_iff hP).mpr hPX

/-- Every polynomial $P \in K[X]$ of degree $\deg P \ge 2$ embeds as a non-identity rational map. -/
lemma isNotIdentity_toRatMap_of_two_le {P : K[X]} (hP : P ≠ 0) (hd : 2 ≤ P.natDegree) :
    (P.toRatMap hP).IsNotIdentity :=
  IsNotIdentity.of_two_le hd (P.toRatMap hP)

/-- $\mathrm{GL}_2(K)$-conjugacy invariance of `Dynamics.RatMap.IsNotIdentity` for $d \ge 1$. -/
@[simp] theorem isNotIdentity_gl_smul_iff (hd : 1 ≤ d) (g : GL (Fin 2) K) (f : RatMap d K) :
    (g • f).IsNotIdentity ↔ f.IsNotIdentity := by
  have imp : ∀ (g₀ : GL (Fin 2) K) (f₀ : RatMap d K),
      ¬ f₀.IsNotIdentity → ¬ (g₀ • f₀).IsNotIdentity := by
    intro g₀ f₀ hf₀
    rcases eq_or_lt_of_le hd with rfl | hd2
    · induction f₀ using RatMap.induction_on with | mk p q h =>
      rw [isNotIdentity_mkPair_iff, not_not] at hf₀
      rw [gl_smul_mkPair, isNotIdentity_mkPair_iff, not_not,
        fixedPtPoly_pairMobiusConj g₀ h.natDegree_left_le h.natDegree_right_le, hf₀,
        homComp_zero, mul_zero]
    · exact absurd (IsNotIdentity.of_two_le hd2 f₀) hf₀
  exact ⟨fun hg ↦ by_contra fun hf ↦ imp g f hf hg,
    fun hf ↦ by_contra fun hg ↦ imp g⁻¹ (g • f) hg (by rwa [inv_smul_smul])⟩

/-- $\mathrm{PGL}_2(K)$-conjugacy invariance of `Dynamics.RatMap.IsNotIdentity` for $d \ge 1$. -/
@[simp] theorem isNotIdentity_smul_iff (hd : 1 ≤ d) (γ : PGL(2, K)) (f : RatMap d K) :
    (γ • f).IsNotIdentity ↔ f.IsNotIdentity :=
  Matrix.ProjGenLinGroup.induction_on γ fun g ↦ isNotIdentity_gl_smul_iff hd g f

/-- Over any infinite field $K$ for $d \ge 1$, $f \in \mathrm{Rat}_d(K)$ satisfies `IsNotIdentity`
if and only if there exists $z \in \mathbb{P}^1(K)$ with `f.evalP1 z ≠ z`. -/
theorem isNotIdentity_iff_exists_evalP1_ne [Infinite K] (hd : 1 ≤ d) (f : RatMap d K) :
    f.IsNotIdentity ↔ ∃ z : P1 K, f.evalP1 z ≠ z := by
  induction f using RatMap.induction_on with | mk p q h =>
  rw [isNotIdentity_mkPair_iff]
  refine ⟨fun hH ↦ ?_, ?_⟩
  · classical
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (fixedPtPoly p q).roots.toFinset
    refine ⟨P1.finite x, fun hfix ↦ hx ?_⟩
    exact Multiset.mem_toFinset.mpr ((mem_roots hH).mpr
      ((finite_mem_fixedPoints_mkPair_iff p q h x).mp hfix))
  · rintro ⟨z, hz⟩ hH0
    apply hz; rw [← mem_fixedPoints_iff]
    cases z with
    | finite x => rw [finite_mem_fixedPoints_mkPair_iff p q h x, hH0, eval_zero]
    | infty =>
      have hp_eq : p = X * q := (sub_eq_zero.mp hH0).symm
      obtain ⟨a, b, hab⟩ := hp_eq ▸ h.isCoprime
      have hunit : IsUnit q := .of_mul_eq_one (a * X + b) (by linear_combination hab)
      have hq0 : q.natDegree = 0 := natDegree_eq_zero_of_isUnit hunit
      rw [infty_mem_fixedPoints_mkPair_iff p q h]
      exact coeff_eq_zero_of_natDegree_lt (hq0 ▸ hd)
end IsNotIdentity

section Multiplicity
open Polynomial
variable {K : Type*} [Field K] {d : ℕ}

private lemma rootMultiplicity_C_mul {c : K} (hc : c ≠ 0) (H : K[X]) (x : K) :
    (C c * H).rootMultiplicity x = H.rootMultiplicity x := by
  by_cases hH : H = 0
  · simp [hH]
  · have hcH : C c * H ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc) hH
    have hu : IsUnit (C c) := isUnit_C.mpr (Units.mk0 c hc).isUnit
    refine le_antisymm ?_ ?_
    · rw [rootMultiplicity_le_iff hcH, hu.dvd_mul_left, ← rootMultiplicity_le_iff hH]
    · rw [le_rootMultiplicity_iff hcH, hu.dvd_mul_left, ← le_rootMultiplicity_iff hH]

/-- Projective fixed-point multiplicity $m(f, z) \in \mathbb{N}$ of $f = [p : q]_d \in
\mathrm{Rat}_d(K)$ at $z \in \mathbb{P}^1(K)$, equal to $\mathrm{mult}_x(H_{p, q})$ at
`P1.finite x` and $\mathrm{mult}_0(H_{\mathcal{R}_d(q), \mathcal{R}_d(p)})$ at `P1.infty`. -/
noncomputable def fixedPtMultiplicity (f : RatMap d K) (z : P1 K) : ℕ :=
  Quotient.liftOn f
    (fun pq ↦ match z with
      | P1.finite x => (fixedPtPoly pq.val.1 pq.val.2).rootMultiplicity x
      | P1.infty => (fixedPtPoly (reflect d pq.val.2) (reflect d pq.val.1)).rootMultiplicity 0)
    fun pq₁ _ ⟨u, hp, hq⟩ ↦ by
      cases z with
      | finite x => dsimp only; rw [hp, hq, fixedPtPoly_C_mul, rootMultiplicity_C_mul u.ne_zero]
      | infty =>
        dsimp only
        have hr (r : K[X]) : reflect d (C (u : K) * r) = C (u : K) * reflect d r := by
          ext j; simp [coeff_reflect]
        rw [hp, hq, hr, hr, fixedPtPoly_C_mul, rootMultiplicity_C_mul u.ne_zero]

/-- Formula for `RatMap.fixedPtMultiplicity` of `[p : q]_d` at `P1.finite x`. -/
@[simp, grind =] lemma fixedPtMultiplicity_mkPair_finite (p q : K[X]) (h : IsRationalMapPair d p q)
    (x : K) :
    (mkPair p q h).fixedPtMultiplicity (P1.finite x) = (fixedPtPoly p q).rootMultiplicity x := rfl

/-- Formula for `RatMap.fixedPtMultiplicity` of `[p : q]_d` at `P1.infty`. -/
@[simp, grind =] lemma fixedPtMultiplicity_mkPair_infty (p q : K[X]) (h : IsRationalMapPair d p q) :
    (mkPair p q h).fixedPtMultiplicity P1.infty =
      (fixedPtPoly (reflect d q) (reflect d p)).rootMultiplicity 0 := rfl

/-- Conjugating $f \in \mathrm{Rat}_d(K)$ by `Dynamics.swapGL K` transports `fixedPtMultiplicity`
at `P1.infty` to `P1.finite 0`. -/
theorem fixedPtMultiplicity_swapGL_infty (f : RatMap d K) :
    (swapGL K • f).fixedPtMultiplicity (P1.finite 0) = f.fixedPtMultiplicity P1.infty := by
  induction f using RatMap.induction_on with | mk p q h =>
  have hpq := pairMobiusConj_swapGL h.natDegree_left_le h.natDegree_right_le
  rw [gl_smul_mkPair, fixedPtMultiplicity_mkPair_finite, fixedPtMultiplicity_mkPair_infty,
    congrArg Prod.fst hpq, congrArg Prod.snd hpq]

/-- Degree-defect formula at $\infty$: whenever $H_{p, q} \neq 0$, the multiplicity of $[p : q]_d$
at $\infty$ equals $(d + 1) - \deg H_{p, q}$. -/
theorem fixedPtMultiplicity_mkPair_infty_eq_sub_natDegree {p q : K[X]}
    (h : IsRationalMapPair d p q) (hH : fixedPtPoly p q ≠ 0) :
    (mkPair p q h).fixedPtMultiplicity P1.infty = d + 1 - (fixedPtPoly p q).natDegree := by
  set H := fixedPtPoly p q
  have hdeg : H.natDegree ≤ d + 1 :=
    natDegree_fixedPtPoly_le (h.natDegree_left_le.trans (Nat.le_succ d)) h.natDegree_right_le
  set k := d + 1 - H.natDegree
  have hck : (-reflect (d + 1) H).coeff k ≠ 0 := by
    rw [coeff_neg, neg_ne_zero, coeff_reflect, revAt_le (Nat.sub_le _ _),
      show d + 1 - k = H.natDegree by omega]
    exact leadingCoeff_ne_zero.mpr hH
  have hne : -reflect (d + 1) H ≠ 0 := fun h0 ↦ hck (by simp [h0])
  rw [fixedPtMultiplicity_mkPair_infty,
    fixedPtPoly_reflect h.natDegree_left_le h.natDegree_right_le]
  refine le_antisymm ?_ ?_
  · rw [rootMultiplicity_le_iff hne, C_0, sub_zero, X_pow_dvd_iff]; push Not
    exact ⟨k, Nat.lt_succ_self k, hck⟩
  · rw [le_rootMultiplicity_iff hne, C_0, sub_zero, X_pow_dvd_iff]
    intro i hi; rw [coeff_neg, neg_eq_zero, coeff_reflect, revAt_le (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- Predicate stating that $z \in \mathbb{P}^1(K)$ is a multiple fixed point ($m(f, z) \ge 2$) of
$f \in \mathrm{Rat}_d(K)$. -/
def IsMultipleFixedPt (f : RatMap d K) (z : P1 K) : Prop := 2 ≤ f.fixedPtMultiplicity z

/-- Definitional unfolding of `Dynamics.RatMap.IsMultipleFixedPt`. -/
lemma isMultipleFixedPt_def (f : RatMap d K) (z : P1 K) :
    f.IsMultipleFixedPt z = (2 ≤ f.fixedPtMultiplicity z) := rfl

/-- Characterization of `Dynamics.RatMap.IsMultipleFixedPt`. -/
@[simp, grind =] lemma isMultipleFixedPt_iff {f : RatMap d K} {z : P1 K} :
    f.IsMultipleFixedPt z ↔ 2 ≤ f.fixedPtMultiplicity z := Iff.rfl

/-- For $d \ge 1$ and non-identity $f \in \mathrm{Rat}_d(K)$, $m(f, z) > 0$ iff
$z \in \mathrm{Fix}(f)$. -/
theorem fixedPtMultiplicity_pos_iff (hd : 1 ≤ d) {f : RatMap d K} (hf : f.IsNotIdentity)
    (z : P1 K) : 0 < f.fixedPtMultiplicity z ↔ z ∈ f.fixedPoints := by
  have hfin : ∀ {f₀ : RatMap d K}, f₀.IsNotIdentity → ∀ x : K,
      0 < f₀.fixedPtMultiplicity (P1.finite x) ↔ P1.finite x ∈ f₀.fixedPoints := by
    intro f₀ hf₀ x; induction f₀ using RatMap.induction_on with | mk p q h =>
    rw [isNotIdentity_mkPair_iff] at hf₀
    rw [fixedPtMultiplicity_mkPair_finite, rootMultiplicity_pos hf₀, IsRoot.def,
      finite_mem_fixedPoints_mkPair_iff p q h x]
  cases z with
  | finite x => exact hfin hf x
  | infty =>
    rw [← fixedPtMultiplicity_swapGL_infty,
      hfin ((isNotIdentity_gl_smul_iff hd (swapGL K) f).mpr hf),
      ← P1.swapGL_smul_infty, fixedPoints_gl_smul, Set.smul_mem_smul_set_iff]

/-- For $d \ge 1$ and non-identity $f \in \mathrm{Rat}_d(K)$, $m(f, z) = 0$ iff
$z \notin \mathrm{Fix}(f)$. -/
theorem fixedPtMultiplicity_eq_zero_iff (hd : 1 ≤ d) {f : RatMap d K} (hf : f.IsNotIdentity)
    (z : P1 K) : f.fixedPtMultiplicity z = 0 ↔ z ∉ f.fixedPoints := by
  rw [← not_iff_not, ← ne_eq, ← Nat.pos_iff_ne_zero, fixedPtMultiplicity_pos_iff hd hf, not_not]

/-- For $d \ge 1$ and non-identity $f \in \mathrm{Rat}_d(K)$, $m(f, z) = 1$ iff $z$ is a simple
fixed point of $f$. -/
theorem fixedPtMultiplicity_eq_one_iff (hd : 1 ≤ d) {f : RatMap d K} (hf : f.IsNotIdentity)
    (z : P1 K) : f.fixedPtMultiplicity z = 1 ↔ f.IsSimpleFixedPt z := by
  have hfin : ∀ {f₀ : RatMap d K}, f₀.IsNotIdentity → ∀ x : K,
      f₀.fixedPtMultiplicity (P1.finite x) = 1 ↔ f₀.IsSimpleFixedPt (P1.finite x) := by
    intro f₀ hf₀ x; induction f₀ using RatMap.induction_on with | mk p q h =>
    exact rootMultiplicity_fixedPtPoly_eq_one_iff h hf₀ x
  cases z with
  | finite x => exact hfin hf x
  | infty =>
    rw [← fixedPtMultiplicity_swapGL_infty,
      hfin ((isNotIdentity_gl_smul_iff hd (swapGL K) f).mpr hf),
      ← P1.swapGL_smul_infty, isSimpleFixedPt_gl_smul hd]

/-- Every multiple fixed point of a non-identity rational map ($d \ge 1$) is precisely a fixed
point with projective multiplier $1$. -/
theorem isMultipleFixedPt_iff_projMultiplier_eq_one (hd : 1 ≤ d) {f : RatMap d K}
    (hf : f.IsNotIdentity) (z : P1 K) :
    f.IsMultipleFixedPt z ↔ z ∈ f.fixedPoints ∧ f.projMultiplier z = 1 := by
  have h2 : 2 ≤ f.fixedPtMultiplicity z ↔
      0 < f.fixedPtMultiplicity z ∧ f.fixedPtMultiplicity z ≠ 1 := by omega
  rw [isMultipleFixedPt_iff, h2, fixedPtMultiplicity_pos_iff hd hf, ne_eq,
    fixedPtMultiplicity_eq_one_iff hd hf, isSimpleFixedPt_iff]; tauto

private lemma eval_homComp_div_local {m : ℕ} {r A B : K[X]} (hr : r.natDegree ≤ m) {y : K}
    (hB : B.eval y ≠ 0) :
    (homComp m r A B).eval y = (B.eval y) ^ m * r.eval (A.eval y / B.eval y) := by
  conv_rhs => rw [r.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hr)]
  rw [homComp_def, eval_finsetSum, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [eval_mul, eval_C, eval_pow, eval_X, div_pow]
  rw [show B.eval y ^ m = B.eval y ^ i * B.eval y ^ (m - i) by
    rw [← pow_add, Nat.add_sub_of_le hi_le], ← mul_assoc]; field_simp [pow_ne_zero i hB]

private lemma fixedPtMultiplicity_gl_smul_finite_finite (hd : 1 ≤ d) (g : GL (Fin 2) K)
    (f : RatMap d K) {x y : K} (hgy : g • P1.finite x = P1.finite y) :
    (g • f).fixedPtMultiplicity (P1.finite y) = f.fixedPtMultiplicity (P1.finite x) := by
  by_cases hf : f.IsNotIdentity
  · have hgf : (g • f).IsNotIdentity := (isNotIdentity_gl_smul_iff hd g f).mpr hf
    induction f using RatMap.induction_on with | mk p q h =>
    rw [isNotIdentity_mkPair_iff] at hf
    rw [gl_smul_mkPair] at hgf ⊢
    rw [isNotIdentity_mkPair_iff] at hgf
    rw [fixedPtMultiplicity_mkPair_finite, fixedPtMultiplicity_mkPair_finite]
    set H := fixedPtPoly p q
    set k := H.rootMultiplicity x
    have hdeg_H : H.natDegree ≤ d + 1 :=
      natDegree_fixedPtPoly_le (h.natDegree_left_le.trans (Nat.le_succ d)) h.natDegree_right_le
    obtain ⟨G, hHG⟩ := pow_rootMultiplicity_dvd H x
    have hG0 : G ≠ 0 := fun h0 ↦ hf (by rw [hHG, h0, mul_zero])
    have hG_deg : k ≤ H.natDegree ∧ G.natDegree ≤ d + 1 - k := by
      have h1 := natDegree_mul (pow_ne_zero k (X_sub_C_ne_zero x)) hG0
      rw [← hHG, natDegree_pow, natDegree_X_sub_C, mul_one] at h1; omega
    have hGx : G.eval x ≠ 0 := fun h0 ↦ by
      obtain ⟨W, hW⟩ := dvd_iff_isRoot.mpr (IsRoot.def.mpr h0)
      have hdvd : (X - C x) ^ (k + 1) ∣ H := ⟨W, by rw [hHG, hW, pow_succ, mul_assoc]⟩
      exact absurd ((le_rootMultiplicity_iff hf).mpr hdvd) (by omega)
    let A := mobiusNum (↑g⁻¹ : Matrix (Fin 2) (Fin 2) K)
    let B := mobiusDen (↑g⁻¹ : Matrix (Fin 2) (Fin 2) K)
    have hgy' : g⁻¹ • P1.finite y = P1.finite x := by rw [← hgy, inv_smul_smul]
    have hB_eval : B.eval y = (↑g⁻¹ : Matrix (Fin 2) (Fin 2) K) 1 0 * y +
        (↑g⁻¹ : Matrix (Fin 2) (Fin 2) K) 1 1 := by simp [B, mobiusDen_def]
    have hA_eval : A.eval y = (↑g⁻¹ : Matrix (Fin 2) (Fin 2) K) 0 0 * y +
        (↑g⁻¹ : Matrix (Fin 2) (Fin 2) K) 0 1 := by simp [A, mobiusNum_def]
    have hBy0 : B.eval y ≠ 0 := fun h0 ↦ P1.infty_ne_finite x
      ((P1.smul_finite_of_eq_zero (hB_eval ▸ h0)).symm.trans hgy')
    have hAB : A.eval y / B.eval y = x := P1.finite_inj.mp
      (by rw [← hgy', P1.smul_finite_of_ne_zero (hB_eval ▸ hBy0), hA_eval, hB_eval])
    let L := A - C x * B
    have hLy : L.eval y = 0 := by
      simp only [L, eval_sub, eval_mul, eval_C]; rw [← hAB, div_mul_cancel₀ _ hBy0, sub_self]
    have hL_deg : L.natDegree ≤ 1 := (natDegree_sub_le _ _).trans (max_le
      (natDegree_mobiusNum_le _) ((natDegree_C_mul_le _ _).trans (natDegree_mobiusDen_le _)))
    have hL_ne : L ≠ 0 := fun hL0 ↦ by
      have hA_eq : A = C x * B := sub_eq_zero.mp hL0
      have hc1 : (↑g⁻¹ : Matrix (Fin 2) (Fin 2) K) 0 0 =
          x * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) K) 1 0 := by
        simpa [A, B, mobiusNum_def, mobiusDen_def] using congrArg (fun P : K[X] ↦ P.coeff 1) hA_eq
      have hc0 : (↑g⁻¹ : Matrix (Fin 2) (Fin 2) K) 0 1 =
          x * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) K) 1 1 := by
        simpa [A, B, mobiusNum_def, mobiusDen_def] using congrArg (fun P : K[X] ↦ P.coeff 0) hA_eq
      have hdet0 : (↑g⁻¹ : Matrix (Fin 2) (Fin 2) K).det = 0 := by
        rw [Matrix.det_fin_two, hc1, hc0]; ring
      exact (Matrix.GeneralLinearGroup.val_det_apply g⁻¹ ▸ g⁻¹.det.ne_zero) hdet0
    obtain ⟨U, hLU⟩ := dvd_iff_isRoot.mpr (IsRoot.def.mpr hLy)
    have hU0 : U ≠ 0 := fun h0 ↦ hL_ne (by simp [hLU, h0])
    have hU_deg : U.natDegree = 0 := by
      have h1 := natDegree_mul (X_sub_C_ne_zero y) hU0; rw [← hLU, natDegree_X_sub_C] at h1; omega
    obtain ⟨c, hcU⟩ := natDegree_eq_zero.mp hU_deg
    have hc0 : c ≠ 0 := fun hc ↦ hU0 (by simp [← hcU, hc])
    have hL_fac : L = C c * (X - C y) := by rw [hLU, ← hcU, mul_comm]
    have hpow_deg : ((X - C x) ^ k).natDegree ≤ k := by
      rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    have hconj : fixedPtPoly (pairMobiusConj d g (p, q)).1 (pairMobiusConj d g (p, q)).2 =
        (X - C y) ^ k * (C ((g.det : K) * c ^ k) * homComp (d + 1 - k) G A B) := by
      conv_lhs =>
        rw [fixedPtPoly_pairMobiusConj g h.natDegree_left_le h.natDegree_right_le,
          show fixedPtPoly p q = (X - C x) ^ k * G from hHG,
          show d + 1 = k + (d + 1 - k) by omega,
          homComp_mul hpow_deg hG_deg.2, homComp_X_sub_C_pow_eq]
      change C (g.det : K) * (L ^ k * homComp (d + 1 - k) G A B) = _
      rw [hL_fac, mul_pow, C_mul, C_pow]; ring
    have hrem_y : (C ((g.det : K) * c ^ k) * homComp (d + 1 - k) G A B).eval y ≠ 0 := by
      rw [eval_mul, eval_C, eval_homComp_div_local hG_deg.2 hBy0, hAB]
      exact mul_ne_zero (mul_ne_zero g.det.ne_zero (pow_ne_zero k hc0))
        (mul_ne_zero (pow_ne_zero _ hBy0) hGx)
    refine le_antisymm ?_ ((le_rootMultiplicity_iff hgf).mpr ⟨_, hconj⟩)
    rw [rootMultiplicity_le_iff hgf]
    rintro ⟨W, hW⟩
    rw [hconj, pow_succ, mul_assoc] at hW
    have hcancel := mul_left_cancel₀ (pow_ne_zero k (X_sub_C_ne_zero y)) hW
    have hev := congrArg (eval y) hcancel
    exact hrem_y (hev.trans (by simp))
  · have hgf : ¬ (g • f).IsNotIdentity := mt (isNotIdentity_gl_smul_iff hd g f).mp hf
    induction f using RatMap.induction_on with | mk p q h =>
    rw [gl_smul_mkPair] at hgf ⊢; rw [isNotIdentity_mkPair_iff, not_not] at hf hgf
    rw [fixedPtMultiplicity_mkPair_finite, fixedPtMultiplicity_mkPair_finite, hf, hgf,
      rootMultiplicity_zero, rootMultiplicity_zero]

/-- $\mathrm{GL}_2(K)$-conjugacy invariance of `RatMap.fixedPtMultiplicity` for $d \ge 1$. -/
@[simp] theorem fixedPtMultiplicity_gl_smul (hd : 1 ≤ d) (g : GL (Fin 2) K) (f : RatMap d K)
    (z : P1 K) : (g • f).fixedPtMultiplicity (g • z) = f.fixedPtMultiplicity z := by
  have heq0 (w : P1 K) : ∃ h : GL (Fin 2) K, h • w = P1.finite 0 := by
    cases w with
    | infty => exact ⟨swapGL K, P1.swapGL_smul_infty⟩
    | finite x => exact ⟨Matrix.GeneralLinearGroup.trans2 (-x), by simp⟩
  have h0 (h : GL (Fin 2) K) (f₀ : RatMap d K) (w : P1 K) (hw : h • w = P1.finite 0) :
      (h • f₀).fixedPtMultiplicity (P1.finite 0) = f₀.fixedPtMultiplicity w := by
    cases w with
    | finite x => exact fixedPtMultiplicity_gl_smul_finite_finite hd h f₀ hw
    | infty =>
      have hj : (h * swapGL K) • P1.finite (0 : K) = P1.finite 0 := by
        rw [mul_smul, P1.swapGL_smul_finite_zero, hw]
      have h1 := fixedPtMultiplicity_gl_smul_finite_finite hd (h * swapGL K) (swapGL K • f₀) hj
      rwa [← mul_smul, mul_assoc, swapGL_mul_self, mul_one, fixedPtMultiplicity_swapGL_infty] at h1
  obtain ⟨h₁, hh₁⟩ := heq0 z; obtain ⟨h₂, hh₂⟩ := heq0 (g • z)
  rw [← h0 h₂ (g • f) (g • z) hh₂, ← h0 h₁ f z hh₁]
  have hact : (h₂ * g * h₁⁻¹) • (h₁ • f) = h₂ • (g • f) := by
    rw [← mul_smul, mul_assoc, inv_mul_cancel, mul_one, mul_smul]
  have hpt : (h₂ * g * h₁⁻¹) • P1.finite (0 : K) = P1.finite 0 := by
    calc (h₂ * g * h₁⁻¹) • P1.finite (0 : K) = (h₂ * g) • (h₁⁻¹ • (h₁ • z)) := by
          rw [← mul_smul, hh₁]
      _ = P1.finite 0 := by rw [inv_smul_smul, mul_smul, hh₂]
  rw [← hact]; exact fixedPtMultiplicity_gl_smul_finite_finite hd (h₂ * g * h₁⁻¹) (h₁ • f) hpt

/-- $\mathrm{PGL}_2(K)$-conjugacy invariance of `RatMap.fixedPtMultiplicity` for $d \ge 1$. -/
@[simp] theorem fixedPtMultiplicity_smul (hd : 1 ≤ d) (γ : PGL(2, K)) (f : RatMap d K) (z : P1 K) :
    (γ • f).fixedPtMultiplicity (γ • z) = f.fixedPtMultiplicity z :=
  Matrix.ProjGenLinGroup.induction_on γ fun g ↦ fixedPtMultiplicity_gl_smul hd g f z

/-- $\mathrm{GL}_2(K)$-conjugacy invariance of `RatMap.IsMultipleFixedPt` for $d \ge 1$. -/
theorem isMultipleFixedPt_gl_smul (hd : 1 ≤ d) (g : GL (Fin 2) K) (f : RatMap d K) (z : P1 K) :
    (g • f).IsMultipleFixedPt (g • z) ↔ f.IsMultipleFixedPt z := by
  rw [isMultipleFixedPt_iff, isMultipleFixedPt_iff, fixedPtMultiplicity_gl_smul hd]

/-- $\mathrm{PGL}_2(K)$-conjugacy invariance of `RatMap.IsMultipleFixedPt` for $d \ge 1$. -/
theorem isMultipleFixedPt_smul (hd : 1 ≤ d) (γ : PGL(2, K)) (f : RatMap d K) (z : P1 K) :
    (γ • f).IsMultipleFixedPt (γ • z) ↔ f.IsMultipleFixedPt z :=
  Matrix.ProjGenLinGroup.induction_on γ fun g ↦ isMultipleFixedPt_gl_smul hd g f z

private lemma finite_and_ncard_fixedPoints_of_isNotIdentity {f : RatMap d K}
    (hf : f.IsNotIdentity) : f.fixedPoints.Finite ∧ f.fixedPoints.ncard ≤ d + 1 := by
  classical
  induction f using RatMap.induction_on with | mk p q h =>
  rw [isNotIdentity_mkPair_iff] at hf
  let Rfin : Finset K := (fixedPtPoly p q).roots.toFinset
  have hcard_R : Rfin.card ≤ (fixedPtPoly p q).natDegree :=
    (Multiset.toFinset_card_le _).trans (card_roots' _)
  by_cases hinf : P1.infty ∈ (mkPair p q h).fixedPoints
  · have hqd := (infty_mem_fixedPoints_mkPair_iff p q h).mp hinf
    have hdeg_le : (fixedPtPoly p q).natDegree ≤ d := by
      have hm := fixedPtMultiplicity_mkPair_infty_eq_sub_natDegree h hf
      have hpos : 0 < (mkPair p q h).fixedPtMultiplicity P1.infty := by
        rw [fixedPtMultiplicity_mkPair_infty]
        have hne : fixedPtPoly (reflect d q) (reflect d p) ≠ 0 := by
          rw [fixedPtPoly_reflect h.natDegree_left_le h.natDegree_right_le, neg_ne_zero]
          intro hr0
          have hc := congrArg (fun P : K[X] ↦ P.coeff (d + 1 - (fixedPtPoly p q).natDegree)) hr0
          have hdH := natDegree_fixedPtPoly_le (h.natDegree_left_le.trans (Nat.le_succ d))
            h.natDegree_right_le
          rw [coeff_reflect, revAt_le (Nat.sub_le _ _),
            show d + 1 - (d + 1 - (fixedPtPoly p q).natDegree) = (fixedPtPoly p q).natDegree by
              omega, coeff_zero] at hc
          exact leadingCoeff_ne_zero.mpr hf hc
        rw [rootMultiplicity_pos hne, IsRoot.def, eval_fixedPtPoly, zero_mul,
          zero_sub, neg_eq_zero, ← coeff_zero_eq_eval_zero, coeff_reflect, revAt_zero, hqd]
      omega
    let T : Finset (P1 K) := insert P1.infty (Rfin.image P1.finite)
    have hsub : (mkPair p q h).fixedPoints ⊆ (T : Set (P1 K)) := fun z hz ↦ by
      cases z with
      | infty => exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
      | finite x =>
        exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
          (Multiset.mem_toFinset.mpr ((mem_roots hf).mpr
            ((finite_mem_fixedPoints_mkPair_iff p q h x).mp hz)))))
    exact ⟨T.finite_toSet.subset hsub, (Set.ncard_le_ncard hsub T.finite_toSet).trans (by
      simpa using (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right (Finset.card_image_le.trans (hcard_R.trans hdeg_le)) 1))⟩
  · have hdeg_le :=
      natDegree_fixedPtPoly_le (h.natDegree_left_le.trans (Nat.le_succ d)) h.natDegree_right_le
    let T : Finset (P1 K) := Rfin.image P1.finite
    have hsub : (mkPair p q h).fixedPoints ⊆ (T : Set (P1 K)) := fun z hz ↦ by
      cases z with
      | infty => exact absurd hz hinf
      | finite x =>
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _
          (Multiset.mem_toFinset.mpr ((mem_roots hf).mpr
            ((finite_mem_fixedPoints_mkPair_iff p q h x).mp hz))))
    exact ⟨T.finite_toSet.subset hsub, (Set.ncard_le_ncard hsub T.finite_toSet).trans (by
      simpa using Finset.card_image_le.trans (hcard_R.trans hdeg_le))⟩

/-- Every non-identity rational map $f \in \mathrm{Rat}_d(K)$ has finitely many fixed points in
$\mathbb{P}^1(K)$. -/
theorem IsNotIdentity.finite_fixedPoints {f : RatMap d K} (hf : f.IsNotIdentity) :
    f.fixedPoints.Finite :=
  (finite_and_ncard_fixedPoints_of_isNotIdentity hf).1

/-- Every non-identity rational map $f \in \mathrm{Rat}_d(K)$ has at most $d + 1$ fixed points in
$\mathbb{P}^1(K)$. -/
theorem IsNotIdentity.ncard_fixedPoints_le {f : RatMap d K} (hf : f.IsNotIdentity) :
    f.fixedPoints.ncard ≤ d + 1 :=
  (finite_and_ncard_fixedPoints_of_isNotIdentity hf).2

/-- Beardon's exact fixed-point multiplicity count: over an algebraically closed field $K$ for
$d \ge 1$, the multiplicities of any non-identity $f \in \mathrm{Rat}_d(K)$ sum over
$\mathrm{Fix}(f)$ to $d + 1$. -/
theorem IsNotIdentity.sum_fixedPtMultiplicity_eq [IsAlgClosed K] (hd : 1 ≤ d) {f : RatMap d K}
    (hf : f.IsNotIdentity) :
    ∑ z ∈ hf.finite_fixedPoints.toFinset, f.fixedPtMultiplicity z = d + 1 := by
  classical
  revert hf
  induction f using RatMap.induction_on with | mk p q h =>
  intro hf
  have hH0 : fixedPtPoly p q ≠ 0 := hf
  have hdeg_le : (fixedPtPoly p q).natDegree ≤ d + 1 :=
    natDegree_fixedPtPoly_le (h.natDegree_left_le.trans (Nat.le_succ d)) h.natDegree_right_le
  let Rfin : Finset K := (fixedPtPoly p q).roots.toFinset
  have hsum_R : ∑ x ∈ Rfin, (fixedPtPoly p q).rootMultiplicity x =
      (fixedPtPoly p q).natDegree := by
    calc ∑ x ∈ Rfin, (fixedPtPoly p q).rootMultiplicity x
        = ∑ x ∈ (fixedPtPoly p q).roots.toFinset, (fixedPtPoly p q).roots.count x :=
            Finset.sum_congr rfl fun x _ ↦ (count_roots _).symm
      _ = (fixedPtPoly p q).roots.card := Multiset.toFinset_sum_count_eq _
      _ = (fixedPtPoly p q).natDegree :=
            (IsAlgClosed.splits (fixedPtPoly p q)).natDegree_eq_card_roots.symm
  have hminf := fixedPtMultiplicity_mkPair_infty_eq_sub_natDegree h hH0
  by_cases hinf : P1.infty ∈ (mkPair p q h).fixedPoints
  · have hfin_eq : hf.finite_fixedPoints.toFinset = insert P1.infty (Rfin.image P1.finite) := by
      ext z; cases z with
      | infty => simp [hinf]
      | finite x =>
        rw [Set.Finite.mem_toFinset, finite_mem_fixedPoints_mkPair_iff p q h x]
        simp [Rfin, mem_roots hH0, IsRoot.def]
    rw [hfin_eq, Finset.sum_insert (by simp),
      Finset.sum_image (fun _ _ _ _ heq ↦ P1.finite_injective heq)]
    simp only [fixedPtMultiplicity_mkPair_finite]
    rw [hsum_R, hminf]; omega
  · have hm0 : (mkPair p q h).fixedPtMultiplicity P1.infty = 0 :=
      (fixedPtMultiplicity_eq_zero_iff hd hf P1.infty).mpr hinf
    have hfin_eq : hf.finite_fixedPoints.toFinset = Rfin.image P1.finite := by
      ext z; cases z with
      | infty => simp [hinf]
      | finite x =>
        rw [Set.Finite.mem_toFinset, finite_mem_fixedPoints_mkPair_iff p q h x]
        simp [Rfin, mem_roots hH0, IsRoot.def]
    rw [hfin_eq, Finset.sum_image (fun _ _ _ _ heq ↦ P1.finite_injective heq)]
    simp only [fixedPtMultiplicity_mkPair_finite]
    rw [hsum_R]; omega
end Multiplicity

section ProjectiveSuperattracting
open Polynomial
variable {K : Type*} [Field K] {d : ℕ}
/-- A point $z \in \mathbb{P}^1(K)$ is a projective superattracting fixed point of
$f \in \mathrm{Rat}_d(K)$ if $z \in \mathrm{Fix}(f)$ and $\lambda(f, z) = 0$. -/
def IsSuperattractingFixedPt (f : RatMap d K) (z : P1 K) : Prop :=
  z ∈ f.fixedPoints ∧ f.projMultiplier z = 0

/-- Definitional unfolding of `Dynamics.RatMap.IsSuperattractingFixedPt`. -/
lemma isSuperattractingFixedPt_def (f : RatMap d K) (z : P1 K) :
    f.IsSuperattractingFixedPt z = (z ∈ f.fixedPoints ∧ f.projMultiplier z = 0) := rfl

/-- Characterization of `Dynamics.RatMap.IsSuperattractingFixedPt`. -/
@[simp, grind =] lemma isSuperattractingFixedPt_iff {f : RatMap d K} {z : P1 K} :
    f.IsSuperattractingFixedPt z ↔ z ∈ f.fixedPoints ∧ f.projMultiplier z = 0 := Iff.rfl

/-- Every projective superattracting fixed point belongs to `f.fixedPoints`. -/
lemma IsSuperattractingFixedPt.mem_fixedPoints {f : RatMap d K} {z : P1 K}
    (h : f.IsSuperattractingFixedPt z) : z ∈ f.fixedPoints := h.1

/-- Every projective superattracting fixed point has `projMultiplier` equal to $0$. -/
lemma IsSuperattractingFixedPt.projMultiplier_eq_zero {f : RatMap d K} {z : P1 K}
    (h : f.IsSuperattractingFixedPt z) : f.projMultiplier z = 0 := h.2

/-- Every projective superattracting fixed point is automatically a simple fixed point. -/
lemma IsSuperattractingFixedPt.isSimpleFixedPt {f : RatMap d K} {z : P1 K}
    (h : f.IsSuperattractingFixedPt z) : f.IsSimpleFixedPt z :=
  ⟨h.1, h.2 ▸ zero_ne_one⟩

/-- $\mathrm{GL}_2(K)$-conjugacy invariance of `RatMap.IsSuperattractingFixedPt` for $d \ge 1$. -/
theorem isSuperattractingFixedPt_gl_smul (hd : 1 ≤ d) (g : GL (Fin 2) K) (f : RatMap d K)
    (z : P1 K) : (g • f).IsSuperattractingFixedPt (g • z) ↔ f.IsSuperattractingFixedPt z := by
  rw [isSuperattractingFixedPt_iff, isSuperattractingFixedPt_iff, fixedPoints_gl_smul,
    Set.smul_mem_smul_set_iff, projMultiplier_gl_smul hd]

/-- $\mathrm{PGL}_2(K)$-conjugacy invariance of `RatMap.IsSuperattractingFixedPt` for $d \ge 1$. -/
theorem isSuperattractingFixedPt_smul (hd : 1 ≤ d) (γ : PGL(2, K)) (f : RatMap d K) (z : P1 K) :
    (γ • f).IsSuperattractingFixedPt (γ • z) ↔ f.IsSuperattractingFixedPt z :=
  Matrix.ProjGenLinGroup.induction_on γ fun g ↦ isSuperattractingFixedPt_gl_smul hd g f z

/-- For every polynomial $P \in K[X]$ of degree $\deg P \ge 2$, $\infty \in \mathbb{P}^1(K)$ is a
projective superattracting fixed point of `P.toRatMap hP`. -/
theorem isSuperattractingFixedPt_toRatMap_infty {P : K[X]} (hP : P ≠ 0) (hd : 2 ≤ P.natDegree) :
    (P.toRatMap hP).IsSuperattractingFixedPt P1.infty :=
  ⟨infty_mem_fixedPoints_toRatMap hP (by omega), projMultiplier_toRatMap_infty hP hd⟩
end ProjectiveSuperattracting

section NormedProjectiveClassesAndReciprocalChart
open Polynomial
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {d : ℕ}
/-- A point $z \in \mathbb{P}^1(\mathbb{K})$ is a projective weakly repelling fixed point of
$f \in \mathrm{Rat}_d(\mathbb{K})$ if $z \in \mathrm{Fix}(f)$ and either
$1 < \lVert \lambda(f, z) \rVert$ or $\lambda(f, z) = 1$. -/
def IsWeaklyRepellingFixedPt (f : RatMap d 𝕜) (z : P1 𝕜) : Prop :=
  z ∈ f.fixedPoints ∧ (1 < ‖f.projMultiplier z‖ ∨ f.projMultiplier z = 1)

/-- Definitional unfolding of `Dynamics.RatMap.IsWeaklyRepellingFixedPt`. -/
lemma isWeaklyRepellingFixedPt_def (f : RatMap d 𝕜) (z : P1 𝕜) :
    f.IsWeaklyRepellingFixedPt z =
      (z ∈ f.fixedPoints ∧ (1 < ‖f.projMultiplier z‖ ∨ f.projMultiplier z = 1)) := rfl

/-- Characterization of `Dynamics.RatMap.IsWeaklyRepellingFixedPt`. -/
@[simp, grind =] lemma isWeaklyRepellingFixedPt_iff {f : RatMap d 𝕜} {z : P1 𝕜} :
    f.IsWeaklyRepellingFixedPt z ↔
      z ∈ f.fixedPoints ∧ (1 < ‖f.projMultiplier z‖ ∨ f.projMultiplier z = 1) := Iff.rfl

/-- $\mathrm{GL}_2(\mathbb{K})$-conjugacy invariance of `RatMap.IsWeaklyRepellingFixedPt` for
$d \ge 1$. -/
theorem isWeaklyRepellingFixedPt_gl_smul (hd : 1 ≤ d) (g : GL (Fin 2) 𝕜) (f : RatMap d 𝕜)
    (z : P1 𝕜) : (g • f).IsWeaklyRepellingFixedPt (g • z) ↔ f.IsWeaklyRepellingFixedPt z := by
  rw [isWeaklyRepellingFixedPt_iff, isWeaklyRepellingFixedPt_iff, fixedPoints_gl_smul,
    Set.smul_mem_smul_set_iff, projMultiplier_gl_smul hd]

/-- $\mathrm{PGL}_2(\mathbb{K})$-conjugacy invariance of `RatMap.IsWeaklyRepellingFixedPt` for
$d \ge 1$. -/
theorem isWeaklyRepellingFixedPt_smul (hd : 1 ≤ d) (γ : PGL(2, 𝕜)) (f : RatMap d 𝕜) (z : P1 𝕜) :
    (γ • f).IsWeaklyRepellingFixedPt (γ • z) ↔ f.IsWeaklyRepellingFixedPt z :=
  Matrix.ProjGenLinGroup.induction_on γ fun g ↦ isWeaklyRepellingFixedPt_gl_smul hd g f z

private lemma eval_right_ne_zero_of_differentiableAt_div (hd : 1 ≤ d) {p q : 𝕜[X]}
    (h : IsRationalMapPair d p q) {x : 𝕜}
    (hdif : DifferentiableAt 𝕜 (fun w : 𝕜 ↦ p.eval w / q.eval w) x) : q.eval x ≠ 0 := by
  intro hqx
  have hq0 : q ≠ 0 := fun hq0 ↦ by
    subst hq0; obtain ⟨a, b, hab⟩ := h.isCoprime
    have hu : IsUnit p := .of_mul_eq_one a (by linear_combination hab)
    have hmax := h.max_natDegree
    rw [natDegree_eq_zero_of_isUnit hu, natDegree_zero] at hmax; omega
  have hpx : p.eval x ≠ 0 := fun hpx ↦ by
    obtain ⟨a, b, hab⟩ := h.isCoprime; have h1 := congrArg (eval x) hab; simp [hpx, hqx] at h1
  classical
  have hfin : ({w : 𝕜 | q.eval w = 0} \ {x}).Finite :=
    (q.roots.toFinset.finite_toSet.subset fun w hw ↦
      Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((mem_roots hq0).mpr hw))).sdiff
  have hev : ∀ᶠ w in 𝓝[≠] x, q.eval w ≠ 0 := by
    have hcompl : ({w : 𝕜 | q.eval w = 0} \ {x})ᶜ ∈ 𝓝 x := hfin.isClosed.isOpen_compl.mem_nhds
      fun hm ↦ hm.2 rfl
    exact eventually_nhdsWithin_iff.mpr ((Filter.eventually_of_mem hcompl) fun w hw hne hqw ↦
      hw ⟨hqw, hne⟩)
  have hmul_eq : (fun w : 𝕜 ↦ (p.eval w / q.eval w) * q.eval w) =ᶠ[𝓝[≠] x] fun w ↦ p.eval w :=
    hev.mono fun w hw ↦ div_mul_cancel₀ _ hw
  have ht1 : Tendsto (fun w : 𝕜 ↦ (p.eval w / q.eval w) * q.eval w) (𝓝[≠] x)
      (𝓝 ((p.eval x / q.eval x) * q.eval x)) :=
    (hdif.continuousAt.mul (q.hasDerivAt x).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto (fun w : 𝕜 ↦ p.eval w) (𝓝[≠] x) (𝓝 (p.eval x)) :=
    (p.hasDerivAt x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have heq := tendsto_nhds_unique (ht1.congr' hmul_eq) ht2
  rw [hqx, mul_zero] at heq; exact hpx heq.symm

/-- Affine-chart bridge ($d \ge 1$): `P1.finite x` is projectively superattracting for `[p : q]_d`
iff $x$ is a superattracting fixed point of $w \mapsto p(w) / q(w)$. -/
theorem isSuperattractingFixedPt_finite_iff (hd : 1 ≤ d) {p q : 𝕜[X]}
    (h : IsRationalMapPair d p q) (x : 𝕜) :
    (mkPair p q h).IsSuperattractingFixedPt (P1.finite x) ↔
      Dynamics.IsSuperattractingFixedPt (fun w : 𝕜 ↦ p.eval w / q.eval w) x := by
  refine ⟨fun ⟨hx, hm⟩ ↦ ?_, fun ⟨hfix, hdif, hd0⟩ ↦ ?_⟩
  · have hqx := eval_right_ne_zero_of_finite_mem_fixedPoints hx
    have hev := (finite_mem_fixedPoints_mkPair_iff p q h x).mp hx
    rw [eval_fixedPtPoly, sub_eq_zero] at hev
    have hfp : Function.IsFixedPt (fun w : 𝕜 ↦ p.eval w / q.eval w) x := by
      change p.eval x / q.eval x = x; rw [← hev, mul_div_cancel_right₀ _ hqx]
    have hder := hasDerivAt_div_projMultiplier hx; rw [hm] at hder
    exact hder.isSuperattractingFixedPt hfp
  · have hqx := eval_right_ne_zero_of_differentiableAt_div hd h hdif
    have hx : P1.finite x ∈ (mkPair p q h).fixedPoints := by
      rw [finite_mem_fixedPoints_mkPair_iff p q h x, eval_fixedPtPoly,
        (div_eq_iff hqx).mp hfix, sub_self]
    exact ⟨hx, (hasDerivAt_div_projMultiplier hx).deriv.symm.trans hd0⟩

/-- Affine-chart bridge ($d \ge 1$): `P1.finite x` is projectively weakly repelling for `[p : q]_d`
iff $x$ is a weakly repelling fixed point of $w \mapsto p(w) / q(w)$. -/
theorem isWeaklyRepellingFixedPt_finite_iff (hd : 1 ≤ d) {p q : 𝕜[X]}
    (h : IsRationalMapPair d p q) (x : 𝕜) :
    (mkPair p q h).IsWeaklyRepellingFixedPt (P1.finite x) ↔
      Dynamics.IsWeaklyRepellingFixedPt (fun w : 𝕜 ↦ p.eval w / q.eval w) x := by
  refine ⟨fun ⟨hx, hm⟩ ↦ ?_, fun ⟨hfix, hdif, hm⟩ ↦ ?_⟩
  · have hqx := eval_right_ne_zero_of_finite_mem_fixedPoints hx
    have hev := (finite_mem_fixedPoints_mkPair_iff p q h x).mp hx
    rw [eval_fixedPtPoly, sub_eq_zero] at hev
    have hfp : Function.IsFixedPt (fun w : 𝕜 ↦ p.eval w / q.eval w) x := by
      change p.eval x / q.eval x = x; rw [← hev, mul_div_cancel_right₀ _ hqx]
    have hder := hasDerivAt_div_projMultiplier hx
    exact ⟨hfp, hder.differentiableAt, hder.deriv.symm ▸ hm⟩
  · have hqx := eval_right_ne_zero_of_differentiableAt_div hd h hdif
    have hx : P1.finite x ∈ (mkPair p q h).fixedPoints := by
      rw [finite_mem_fixedPoints_mkPair_iff p q h x, eval_fixedPtPoly,
        (div_eq_iff hqx).mp hfix, sub_self]
    exact ⟨hx, (hasDerivAt_div_projMultiplier hx).deriv ▸ hm⟩

/-- Near $0 \in \mathbb{K}$, `Polynomial.reciprocalChartMap p q` agrees with
$z \mapsto \mathcal{R}_d(q)(z) / \mathcal{R}_d(p)(z)$ when $\infty \in \mathrm{Fix}([p : q]_d)$. -/
theorem eventuallyEq_reciprocalChartMap_nhds_zero {p q : 𝕜[X]} (h : IsRationalMapPair d p q)
    (hinf : P1.infty ∈ (mkPair p q h).fixedPoints) :
    Polynomial.reciprocalChartMap p q =ᶠ[𝓝 (0 : 𝕜)]
      fun z ↦ (reflect d q).eval z / (reflect d p).eval z :=
  Filter.Eventually.of_forall (reciprocalChartMap_eq_eval_reflect_div h hinf)

/-- When $d \ge 1$ and $\infty \in \mathrm{Fix}([p : q]_d)$, `Polynomial.reciprocalChartMap p q`
has derivative `(mkPair p q h).projMultiplier P1.infty` at $0$. -/
theorem hasDerivAt_reciprocalChartMap_zero (hd : 1 ≤ d) {p q : 𝕜[X]} (h : IsRationalMapPair d p q)
    (hinf : P1.infty ∈ (mkPair p q h).fixedPoints) :
    HasDerivAt (Polynomial.reciprocalChartMap p q)
      ((mkPair p q h).projMultiplier P1.infty) 0 := by
  have hgz : P1.finite (0 : 𝕜) ∈ (swapGL 𝕜 • mkPair p q h).fixedPoints := by
    rw [← P1.swapGL_smul_infty, fixedPoints_gl_smul]; exact Set.smul_mem_smul_set hinf
  have hpq := pairMobiusConj_swapGL h.natDegree_left_le h.natDegree_right_le
  have hmul : (swapGL 𝕜 • mkPair p q h).projMultiplier (P1.finite 0) =
      (mkPair p q h).projMultiplier P1.infty := by
    rw [← P1.swapGL_smul_infty, projMultiplier_gl_smul hd]
  rw [gl_smul_mkPair] at hgz hmul
  have hd_ref := hasDerivAt_div_projMultiplier hgz
  rw [hmul, congrArg Prod.fst hpq, congrArg Prod.snd hpq] at hd_ref
  exact hd_ref.congr_of_eventuallyEq (eventuallyEq_reciprocalChartMap_nhds_zero h hinf)
end NormedProjectiveClassesAndReciprocalChart
end RatMap
section BenchmarkWitnesses
open Polynomial
/-- Negative witness for `IsNotIdentity`: the identity polynomial $X \in \mathbb{Q}[X]$ embeds as a
degree-$1$ rational map failing `IsNotIdentity`. -/
theorem not_isNotIdentity_X_toRatMap_rat : ¬ ((X : ℚ[X]).toRatMap X_ne_zero).IsNotIdentity := by
  simp

/-- Positive and negative multiplicity and superattracting benchmark checks on `ratMapSq`
($[X^2 : 1]_2$ over $\mathbb{Q}$) at `P1.finite 0`, `P1.infty`, and `P1.finite 2`. -/
theorem ratMapSq_multiplicity_and_classes :
    ratMapSq.IsNotIdentity ∧ ratMapSq.fixedPtMultiplicity (P1.finite 0) = 1 ∧
      ¬ ratMapSq.IsMultipleFixedPt (P1.finite 0) ∧
      ratMapSq.IsSuperattractingFixedPt (P1.finite 0) ∧
      ratMapSq.fixedPtMultiplicity P1.infty = 1 ∧ ¬ ratMapSq.IsMultipleFixedPt P1.infty ∧
      ratMapSq.IsSuperattractingFixedPt P1.infty ∧
      ratMapSq.fixedPtMultiplicity (P1.finite 2) = 0 ∧
      ¬ ratMapSq.IsSuperattractingFixedPt (P1.finite 2) := by
  have hsq : ratMapSq = RatMap.mkPair (X ^ 2 : ℚ[X]) 1 isRationalMapPair_X_sq_one := rfl
  have hni : ratMapSq.IsNotIdentity := RatMap.IsNotIdentity.of_two_le (by decide) ratMapSq
  have hm0 : ratMapSq.fixedPtMultiplicity (P1.finite 0) = 1 :=
    (RatMap.fixedPtMultiplicity_eq_one_iff (by decide) hni _).mpr isSimpleFixedPt_ratMapSq_zero
  have hinf_fix : P1.infty ∈ ratMapSq.fixedPoints := by
    rw [hsq, RatMap.infty_mem_fixedPoints_mkPair_iff]; simp [coeff_one]
  have hinf_mul : ratMapSq.projMultiplier P1.infty = 0 := by
    rw [hsq] at hinf_fix ⊢
    rw [RatMap.projMultiplier_mkPair_infty_of_mem hinf_fix]; simp [coeff_one]
  have hsup_inf : ratMapSq.IsSuperattractingFixedPt P1.infty := ⟨hinf_fix, hinf_mul⟩
  have hminf : ratMapSq.fixedPtMultiplicity P1.infty = 1 :=
    (RatMap.fixedPtMultiplicity_eq_one_iff (by decide) hni _).mpr hsup_inf.isSimpleFixedPt
  have h0_fix : P1.finite (0 : ℚ) ∈ ratMapSq.fixedPoints := isSimpleFixedPt_ratMapSq_zero.1
  have h0_mul : ratMapSq.projMultiplier (P1.finite 0) = 0 := by
    rw [hsq] at h0_fix ⊢; rw [RatMap.projMultiplier_mkPair_finite_of_mem h0_fix]; simp
  have hn2 : P1.finite (2 : ℚ) ∉ ratMapSq.fixedPoints := by
    rw [hsq, RatMap.finite_mem_fixedPoints_mkPair_iff, eval_fixedPtPoly]; norm_num
  refine ⟨hni, hm0, by rw [RatMap.isMultipleFixedPt_iff, hm0]; decide, ⟨h0_fix, h0_mul⟩,
    hminf, by rw [RatMap.isMultipleFixedPt_iff, hminf]; decide, hsup_inf,
    (RatMap.fixedPtMultiplicity_eq_zero_iff (by decide) hni _).mpr hn2, fun h ↦ hn2 h.1⟩

/-- Multiple fixed-point witness on `ratMapSqAddX` ($[X^2 + X : 1]_2$ over $\mathbb{Q}$):
`P1.finite 0` has multiplicity $2$ (hence `IsMultipleFixedPt` and not superattracting), while
`P1.infty` has multiplicity $1$ and is superattracting. -/
theorem ratMapSqAddX_multiplicity_and_classes :
    ratMapSqAddX.fixedPtMultiplicity (P1.finite 0) = 2 ∧
      ratMapSqAddX.IsMultipleFixedPt (P1.finite 0) ∧
      ¬ ratMapSqAddX.IsSuperattractingFixedPt (P1.finite 0) ∧
      ratMapSqAddX.fixedPtMultiplicity P1.infty = 1 ∧
      ¬ ratMapSqAddX.IsMultipleFixedPt P1.infty ∧
      ratMapSqAddX.IsSuperattractingFixedPt P1.infty := by
  have hsqx : ratMapSqAddX =
      RatMap.mkPair (X ^ 2 + X : ℚ[X]) 1 isRationalMapPair_X_sq_add_X_one := rfl
  have hni : ratMapSqAddX.IsNotIdentity := RatMap.IsNotIdentity.of_two_le (by decide) ratMapSqAddX
  have h0_fix : P1.finite (0 : ℚ) ∈ ratMapSqAddX.fixedPoints := by
    rw [hsqx, RatMap.finite_mem_fixedPoints_mkPair_iff, eval_fixedPtPoly]; simp
  have hm0_ge : 2 ≤ ratMapSqAddX.fixedPtMultiplicity (P1.finite 0) :=
    RatMap.isMultipleFixedPt_iff.mp ((RatMap.isMultipleFixedPt_iff_projMultiplier_eq_one
      (by decide) hni _).mpr ⟨h0_fix, by
        rw [hsqx] at h0_fix ⊢; rw [RatMap.projMultiplier_mkPair_finite_of_mem h0_fix]; simp⟩)
  have hm0_le : ratMapSqAddX.fixedPtMultiplicity (P1.finite 0) ≤ 2 := by
    rw [hsqx, RatMap.fixedPtMultiplicity_mkPair_finite]
    have hdvd := natDegree_le_of_dvd (pow_rootMultiplicity_dvd _ (0 : ℚ))
      (hni : fixedPtPoly (X ^ 2 + X : ℚ[X]) 1 ≠ 0)
    have hdeg : (fixedPtPoly (X ^ 2 + X : ℚ[X]) 1).natDegree = 2 := by
      rw [show fixedPtPoly (X ^ 2 + X : ℚ[X]) 1 = -(X ^ 2) by rw [fixedPtPoly_def]; ring,
        natDegree_neg, natDegree_X_pow]
    rwa [natDegree_pow, natDegree_X_sub_C, mul_one, hdeg] at hdvd
  have hm0 : ratMapSqAddX.fixedPtMultiplicity (P1.finite 0) = 2 := le_antisymm hm0_le hm0_ge
  have hinf_fix : P1.infty ∈ ratMapSqAddX.fixedPoints := by
    rw [hsqx, RatMap.infty_mem_fixedPoints_mkPair_iff]; simp [coeff_one]
  have hinf_mul : ratMapSqAddX.projMultiplier P1.infty = 0 := by
    rw [hsqx] at hinf_fix ⊢
    rw [RatMap.projMultiplier_mkPair_infty_of_mem hinf_fix]; simp [coeff_one]
  have hsup_inf : ratMapSqAddX.IsSuperattractingFixedPt P1.infty := ⟨hinf_fix, hinf_mul⟩
  have hminf : ratMapSqAddX.fixedPtMultiplicity P1.infty = 1 :=
    (RatMap.fixedPtMultiplicity_eq_one_iff (by decide) hni _).mpr hsup_inf.isSimpleFixedPt
  refine ⟨hm0, hm0_ge, fun hsup ↦ not_isSimpleFixedPt_ratMapSqAddX_zero hsup.isSimpleFixedPt,
    hminf, by rw [RatMap.isMultipleFixedPt_iff, hminf]; decide, hsup_inf⟩

/-- Complex benchmark witness $P(X) = \mathrm{i} X + X^2 \in \mathbb{C}[X]$ at $0$: $0$ is a simple
rationally indifferent fixed point with multiplier $\mathrm{i}$ ($\lVert \mathrm{i} \rVert = 1$,
$\mathrm{i}^4 = 1$, $m = 1$), neither multiple nor weakly repelling, whereas $(X^2 : \mathbb{C}[X])$
at $1$ is weakly repelling. -/
theorem complex_I_mul_X_add_X_sq_witness :
    ∃ (hP : (C Complex.I * X + X ^ 2 : ℂ[X]) ≠ 0) (hQ : (X ^ 2 : ℂ[X]) ≠ 0),
      let P : ℂ[X] := C Complex.I * X + X ^ 2
      let f := P.toRatMap hP
      P1.finite 0 ∈ f.fixedPoints ∧ f.projMultiplier (P1.finite 0) = Complex.I ∧
        ‖f.projMultiplier (P1.finite 0)‖ = 1 ∧ f.projMultiplier (P1.finite 0) ^ 4 = 1 ∧
        f.IsSimpleFixedPt (P1.finite 0) ∧ f.fixedPtMultiplicity (P1.finite 0) = 1 ∧
        ¬ f.IsMultipleFixedPt (P1.finite 0) ∧ ¬ f.IsWeaklyRepellingFixedPt (P1.finite 0) ∧
        ((X ^ 2 : ℂ[X]).toRatMap hQ).IsWeaklyRepellingFixedPt (P1.finite 1) := by
  let P : ℂ[X] := C Complex.I * X + X ^ 2
  have hdegP : P.natDegree = 2 := by
    dsimp only [P]; rw [add_comm, natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow 2
    · rw [natDegree_X_pow]
      exact ((natDegree_C_mul_le _ _).trans natDegree_X_le).trans_lt (by decide)
  have hP : P ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdegP; exact absurd hdegP (by decide)
  have hQ : (X ^ 2 : ℂ[X]) ≠ 0 := pow_ne_zero 2 X_ne_zero
  refine ⟨hP, hQ, ?_⟩; dsimp only
  have hfp0 : Function.IsFixedPt P.eval 0 := by simp [P, Function.IsFixedPt]
  have hmem0 : P1.finite 0 ∈ (P.toRatMap hP).fixedPoints :=
    (finite_mem_fixedPoints_toRatMap_iff P hP 0).mpr hfp0
  have hmul0 : (P.toRatMap hP).projMultiplier (P1.finite 0) = Complex.I := by
    rw [projMultiplier_toRatMap_finite hP hfp0]; simp [P]
  have hIne1 : (Complex.I : ℂ) ≠ 1 := fun h1 ↦ by have him := congrArg Complex.im h1; simp at him
  have hsimp0 : (P.toRatMap hP).IsSimpleFixedPt (P1.finite 0) := ⟨hmem0, hmul0 ▸ hIne1⟩
  have hniP : (P.toRatMap hP).IsNotIdentity :=
    RatMap.isNotIdentity_toRatMap_of_two_le hP (by omega)
  have hm0 : (P.toRatMap hP).fixedPtMultiplicity (P1.finite 0) = 1 :=
    (RatMap.fixedPtMultiplicity_eq_one_iff (by omega) hniP _).mpr hsimp0
  have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
  have hfp1 : Function.IsFixedPt (X ^ 2 : ℂ[X]).eval 1 := by simp [Function.IsFixedPt]
  have hmem1 : P1.finite 1 ∈ ((X ^ 2 : ℂ[X]).toRatMap hQ).fixedPoints :=
    (finite_mem_fixedPoints_toRatMap_iff (X ^ 2 : ℂ[X]) hQ 1).mpr hfp1
  have hmul1 : ((X ^ 2 : ℂ[X]).toRatMap hQ).projMultiplier (P1.finite 1) = 2 := by
    rw [projMultiplier_toRatMap_finite hQ hfp1, derivative_X_pow]; norm_num
  refine ⟨hmem0, hmul0, by rw [hmul0, Complex.norm_I], by rw [hmul0, hI4], hsimp0, hm0,
    by rw [RatMap.isMultipleFixedPt_iff, hm0]; decide, ?_,
    ⟨hmem1, Or.inl (by rw [hmul1]; norm_num)⟩⟩
  rw [RatMap.isWeaklyRepellingFixedPt_iff, hmul0, Complex.norm_I]
  rintro ⟨_, hlt | heq⟩
  · exact lt_irrefl _ hlt
  · exact hIne1 heq
end BenchmarkWitnesses
end Dynamics
