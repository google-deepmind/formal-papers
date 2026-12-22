module

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerPositivity
public import PaperLib.NumericalAnalysis.SphericalDesign.Basic
public import TauCeti.Analysis.CompletelyMonotone.Basic

import PaperLib.Geometry.SpherePacking.GegenbauerDelsarte
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.RingTheory.MvPolynomial.Harmonic

/-!
# Sharp Spherical Configurations and Gegenbauer Linear Programming Bounds

Gegenbauer polynomial basis expansions, sharp point configurations on the unit sphere
$S^d \subseteq \mathbb{R}^{d+1}$, Delsarte–Goethals–Seidel distance-count lower bounds, and
Delsarte–Yudin / Cohn–Kumar linear programming bounds for pairwise chordal energies under
standard Lean axioms:

1. **Spherical Gegenbauer basis coordinates (`Polynomial`)**:
   `Polynomial.sphericalGegenbauerCoeff`, degree truncation
   `Polynomial.sphericalGegenbauerCoeff_eq_zero_of_natDegree_lt`, basis expansion
   `Polynomial.eq_sum_sphericalGegenbauerCoeff`, and uniqueness
   `Polynomial.sphericalGegenbauerCoeff_unique` for ambient dimension $D \ge 2$.
2. **Pairwise inner products, sharp configurations, and chordal energy (`Quadrature`)**:
   `Quadrature.pairInnerProducts`, `Quadrature.IsSharpConfiguration`, and
   `Quadrature.pairChordalEnergy` with inner-product and additive-constant identities.
3. **Gegenbauer spherical-design criterion and Delsarte–Yudin energy bounds**:
   `Quadrature.isSphericalDesign_iff_sum_sphericalGegenbauerPoly_eq_zero`, polynomial energy
   lower bound `Quadrature.pairChordalEnergy_poly_le_of_gegenbauerCoeff_nonneg`, and equality
   rigidity `Quadrature.isSphericalDesign_of_pairChordalEnergy_poly_eq`.
4. **Delsarte–Goethals–Seidel distance bound, cross-polytope witness, and $m = 1$ optimality**:
   `Quadrature.card_pairInnerProducts_ge_of_odd_design`, the regular cross-polytope sharp
   configuration `Quadrature.crossPolytopeSphereConfig` ($m = 2$), the $m = 1$ completely
   monotone optimality theorem `Quadrature.pairChordalEnergy_le_of_isSharpConfiguration_one`,
   and two hypothesis-sharpness counterexamples.

## Main declarations

* `Polynomial.sphericalGegenbauerCoeff`, `Polynomial.eq_sum_sphericalGegenbauerCoeff`,
  `Polynomial.sphericalGegenbauerCoeff_unique`.
* `Quadrature.pairInnerProducts`, `Quadrature.IsSharpConfiguration`,
  `Quadrature.pairChordalEnergy`.
* `Quadrature.isSphericalDesign_iff_sum_sphericalGegenbauerPoly_eq_zero`,
  `Quadrature.pairChordalEnergy_poly_le_of_gegenbauerCoeff_nonneg`,
  `Quadrature.isSphericalDesign_of_pairChordalEnergy_poly_eq`.
* `Quadrature.card_pairInnerProducts_ge_of_odd_design`,
  `Quadrature.crossPolytopeSphereConfig`,
  `Quadrature.isSharpConfiguration_two_crossPolytopeSphereConfig`,
  `Quadrature.pairChordalEnergy_le_of_isSharpConfiguration_one`,
  `Quadrature.exists_not_pairChordalEnergy_le_of_not_completelyMonotone`,
  `Quadrature.exists_not_pairChordalEnergy_le_of_not_isSharpConfiguration`.

## References

* Sergiy Borodachov, *Min-Max Polarization for Certain Classes of Sharp Configurations on the
  Sphere*, arXiv:2203.13756 (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset MeasureTheory Metric Set TauCeti TauCeti.Probability
open scoped ContDiff Polynomial RealInnerProductSpace Topology

attribute [local instance 10] Classical.propDecidable

namespace Polynomial

/-! ### 1. Spherical Gegenbauer Basis Coordinates ($D \ge 2$) -/

private noncomputable def gegenbauerCoordAux (D : ℕ) : ℕ → ℝ[X] → ℕ → ℝ
  | 0, p, k => if k = 0 then p.coeff 0 else 0
  | n + 1, p, k =>
    let c := p.coeff (n + 1) / (sphericalGegenbauerPoly ℝ D (n + 1)).coeff (n + 1)
    if k = n + 1 then c
    else gegenbauerCoordAux D n (p - C c * sphericalGegenbauerPoly ℝ D (n + 1)) k

private lemma coeff_sphericalGegenbauerPoly_self_ne_zero {D : ℕ} (hD : 2 ≤ D) (k : ℕ) :
    (sphericalGegenbauerPoly ℝ D k).coeff k ≠ 0 := by
  have hne : sphericalGegenbauerPoly ℝ D k ≠ 0 := fun h0 ↦ by
    have hev := eval_one_sphericalGegenbauerPoly ℝ hD k
    rw [h0, eval_zero] at hev
    exact zero_ne_one hev
  have hlead : (sphericalGegenbauerPoly ℝ D k).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hne
  rwa [leadingCoeff, natDegree_sphericalGegenbauerPoly ℝ hD k] at hlead

private lemma gegenbauerCoordAux_eq_zero_of_lt (D M : ℕ) (p : ℝ[X]) {k : ℕ} (hk : M < k) :
    gegenbauerCoordAux D M p k = 0 := by
  induction M generalizing p with
  | zero => simp [gegenbauerCoordAux, show k ≠ 0 by omega]
  | succ n ih =>
    simp only [gegenbauerCoordAux, show k ≠ n + 1 by omega, ↓reduceIte]
    exact ih _ (by omega)

private lemma eq_sum_gegenbauerCoordAux {D : ℕ} (hD : 2 ≤ D) (M : ℕ) (p : ℝ[X])
    (hM : p.natDegree ≤ M) :
    p = ∑ k ∈ Finset.range (M + 1),
      C (gegenbauerCoordAux D M p k) * sphericalGegenbauerPoly ℝ D k := by
  induction M generalizing p with
  | zero =>
    conv_lhs => rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hM)]
    simp [gegenbauerCoordAux]
  | succ n ih =>
    set g := sphericalGegenbauerPoly ℝ D (n + 1)
    set c := p.coeff (n + 1) / g.coeff (n + 1)
    set q := p - C c * g
    have hg_deg : g.natDegree = n + 1 := natDegree_sphericalGegenbauerPoly ℝ hD (n + 1)
    have hg_ne : g.coeff (n + 1) ≠ 0 := coeff_sphericalGegenbauerPoly_self_ne_zero hD (n + 1)
    have hq_deg : q.natDegree ≤ n := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
      simp only [q, coeff_sub, coeff_C_mul]
      by_cases hm_eq : m = n + 1
      · subst hm_eq; simp [c, div_mul_cancel₀ _ hg_ne]
      · simp [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < m),
          coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < m)]
    have hlow : ∀ k ∈ Finset.range (n + 1),
        gegenbauerCoordAux D (n + 1) p k = gegenbauerCoordAux D n q k := fun k hk ↦ by
      have hkne : k ≠ n + 1 := by have := Finset.mem_range.mp hk; omega
      simp [gegenbauerCoordAux, hkne, q, c, g]
    rw [Finset.sum_range_succ, show gegenbauerCoordAux D (n + 1) p (n + 1) = c by
      simp [gegenbauerCoordAux, c, g],
      Finset.sum_congr rfl fun k hk ↦ by rw [hlow k hk], ← ih q hq_deg]
    simp [q, g]

private lemma sum_C_mul_sphericalGegenbauerPoly_eq_zero_imp {D : ℕ} (hD : 2 ≤ D) :
    ∀ (M : ℕ) (b : ℕ → ℝ),
      (∑ k ∈ Finset.range (M + 1), C (b k) * sphericalGegenbauerPoly ℝ D k) = 0 →
      ∀ k ≤ M, b k = 0
  | 0, b, hsum, k, hk => by
    obtain rfl : k = 0 := by omega
    simpa using congrArg (fun q : ℝ[X] ↦ q.coeff 0) hsum
  | n + 1, b, hsum, k, hk => by
    have hcoeff := congrArg (lcoeff ℝ (n + 1)) hsum
    rw [Finset.sum_range_succ, map_add, map_sum, map_zero, lcoeff_apply, coeff_C_mul] at hcoeff
    have hlow : ∑ j ∈ Finset.range (n + 1),
        (lcoeff ℝ (n + 1)) (C (b j) * sphericalGegenbauerPoly ℝ D j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ coeff_eq_zero_of_natDegree_lt ?_
      have hj_lt : j < n + 1 := Finset.mem_range.mp hj
      exact natDegree_mul_le.trans_lt (by
        have := natDegree_sphericalGegenbauerPoly_le ℝ D j
        have := natDegree_C (b j)
        omega)
    rw [hlow, zero_add] at hcoeff
    have hb_top : b (n + 1) = 0 :=
      (mul_eq_zero.mp hcoeff).resolve_right
        (coeff_sphericalGegenbauerPoly_self_ne_zero hD (n + 1))
    by_cases hk_eq : k = n + 1
    · rwa [hk_eq]
    · rw [Finset.sum_range_succ, hb_top, map_zero, zero_mul, add_zero] at hsum
      exact sum_C_mul_sphericalGegenbauerPoly_eq_zero_imp hD n b hsum k (by omega)

/-- Coordinate $c_k(p)$ of a real polynomial $p \in \mathbb{R}[X]$ in the normalized spherical
Gegenbauer basis $\{P_k^{(D)}\}_{k \ge 0}$ for ambient dimension $D \ge 2$ (returning $0$ when
$D < 2$). -/
noncomputable def sphericalGegenbauerCoeff (D : ℕ) (p : ℝ[X]) (k : ℕ) : ℝ :=
  if D < 2 then 0 else gegenbauerCoordAux D p.natDegree p k

/-- Above the polynomial degree of $p$, all spherical Gegenbauer coordinates vanish. -/
theorem sphericalGegenbauerCoeff_eq_zero_of_natDegree_lt {D : ℕ} {p : ℝ[X]} {k : ℕ}
    (hk : p.natDegree < k) : sphericalGegenbauerCoeff D p k = 0 := by
  simp only [sphericalGegenbauerCoeff]
  split_ifs with hD
  · rfl
  · exact gegenbauerCoordAux_eq_zero_of_lt D p.natDegree p hk

/-- **Spherical Gegenbauer Basis Expansion**: for $D \ge 2$ and $\deg p \le M$, $p$ expands as
$\sum_{k=0}^M c_k(p) P_k^{(D)}$. -/
theorem eq_sum_sphericalGegenbauerCoeff {D : ℕ} (hD : 2 ≤ D) (p : ℝ[X]) {M : ℕ}
    (hM : p.natDegree ≤ M) :
    p = ∑ k ∈ Finset.range (M + 1),
      C (sphericalGegenbauerCoeff D p k) * sphericalGegenbauerPoly ℝ D k := by
  have hbase : p = ∑ k ∈ Finset.range (p.natDegree + 1),
      C (sphericalGegenbauerCoeff D p k) * sphericalGegenbauerPoly ℝ D k := by
    simpa [sphericalGegenbauerCoeff, show ¬ D < 2 by omega] using
      eq_sum_gegenbauerCoordAux hD p.natDegree p le_rfl
  conv_lhs => rw [hbase]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hM)) fun k _ hknot ↦ ?_
  have hk_gt : p.natDegree < k := by
    have hk_ge : p.natDegree + 1 ≤ k := Nat.le_of_not_lt (Finset.mem_range.not.mp hknot)
    omega
  rw [sphericalGegenbauerCoeff_eq_zero_of_natDegree_lt hk_gt, map_zero, zero_mul]

/-- **Uniqueness of Spherical Gegenbauer Coordinates**: for $D \ge 2$, if
$p = \sum_{k=0}^M a_k P_k^{(D)}$, then $c_k(p) = a_k$ for every $k \le M$. -/
theorem sphericalGegenbauerCoeff_unique {D M : ℕ} (hD : 2 ≤ D) {p : ℝ[X]} {a : ℕ → ℝ}
    (hp : p = ∑ k ∈ Finset.range (M + 1), C (a k) * sphericalGegenbauerPoly ℝ D k)
    {k : ℕ} (hk : k ≤ M) :
    sphericalGegenbauerCoeff D p k = a k := by
  have hp_deg : p.natDegree ≤ M := by
    rw [hp]
    refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
    have hj_le : j ≤ M := by have := Finset.mem_range.mp hj; omega
    exact natDegree_mul_le.trans (by
      have := natDegree_sphericalGegenbauerPoly_le ℝ D j
      have := natDegree_C (a j)
      omega)
  have hexp := eq_sum_sphericalGegenbauerCoeff hD p hp_deg
  have hdiff : ∑ j ∈ Finset.range (M + 1),
      C (sphericalGegenbauerCoeff D p j - a j) * sphericalGegenbauerPoly ℝ D j = 0 := by
    have h1 : (∑ j ∈ Finset.range (M + 1),
        C (sphericalGegenbauerCoeff D p j - a j) * sphericalGegenbauerPoly ℝ D j) =
      (∑ j ∈ Finset.range (M + 1),
        C (sphericalGegenbauerCoeff D p j) * sphericalGegenbauerPoly ℝ D j) -
      (∑ j ∈ Finset.range (M + 1), C (a j) * sphericalGegenbauerPoly ℝ D j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_sub, sub_mul]
    rw [h1, ← hexp, ← hp, sub_self]
  exact sub_eq_zero.mp (sum_C_mul_sphericalGegenbauerPoly_eq_zero_imp hD M _ hdiff k hk)

end Polynomial

namespace Quadrature

/-! ### 2. Pair Inner Products, Sharp Configurations, and Pair Chordal Energy -/

private lemma norm_sub_sq_unitSphere {d : ℕ} (u v : UnitSphere d) :
    ‖u.val - v.val‖ ^ 2 = 2 - 2 * ⟪u.val, v.val⟫ := by
  rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp u.property, mem_sphere_zero_iff_norm.mp
      v.property]
  ring

private lemma inner_mem_Ico_of_ne {d : ℕ} {u v : UnitSphere d} (huv : u ≠ v) :
    ⟪u.val, v.val⟫ ∈ Set.Ico (-1 : ℝ) 1 := by
  constructor
  · have hadd : 0 ≤ ‖u.val + v.val‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real, mem_sphere_zero_iff_norm.mp u.property,
      mem_sphere_zero_iff_norm.mp v.property] at hadd
    linarith
  · have hsub_pos : 0 < ‖u.val - v.val‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ huv (Subtype.ext h)))
    rw [norm_sub_sq_unitSphere] at hsub_pos
    linarith

/-- Finite set of pairwise inner products $\langle x_i, x_j \rangle$ occurring between distinct
points $x_i \ne x_j$ ($i \ne j$) of a configuration $x : \mathrm{Fin}\,N \to S^d$. -/
noncomputable def pairInnerProducts {d N : ℕ} (x : Fin N → UnitSphere d) : Finset ℝ :=
  (Finset.univ.offDiag.filter fun ij : Fin N × Fin N ↦ x ij.1 ≠ x ij.2).image fun ij ↦
    ⟪(x ij.1 : EuclideanSpace ℝ (Fin (d + 1))), (x ij.2 : EuclideanSpace ℝ (Fin (d + 1)))⟫

/-- Definitional unfolding of `Quadrature.pairInnerProducts`. -/
theorem pairInnerProducts_def {d N : ℕ} (x : Fin N → UnitSphere d) :
    pairInnerProducts x =
      (Finset.univ.offDiag.filter fun ij : Fin N × Fin N ↦ x ij.1 ≠ x ij.2).image fun ij ↦
        ⟪(x ij.1 : EuclideanSpace ℝ (Fin (d + 1))),
          (x ij.2 : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
  rfl

/-- Membership characterization for `Quadrature.pairInnerProducts`. -/
@[simp, grind =]
theorem mem_pairInnerProducts_iff {d N : ℕ} {x : Fin N → UnitSphere d} {t : ℝ} :
    t ∈ pairInnerProducts x ↔
      ∃ i j : Fin N, i ≠ j ∧ x i ≠ x j ∧
        ⟪(x i : EuclideanSpace ℝ (Fin (d + 1))),
          (x j : EuclideanSpace ℝ (Fin (d + 1)))⟫ = t := by
  simp [pairInnerProducts_def, Prod.exists, and_assoc]

/-- Every pairwise inner product between distinct points on $S^d$ lies in $[-1, 1)$. -/
theorem mem_Ico_of_mem_pairInnerProducts {d N : ℕ} {x : Fin N → UnitSphere d} {t : ℝ}
    (ht : t ∈ pairInnerProducts x) : t ∈ Set.Ico (-1) 1 := by
  obtain ⟨i, j, _, hne, rfl⟩ := mem_pairInnerProducts_iff.mp ht
  exact inner_mem_Ico_of_ne hne

/-- **Sharp Spherical Configuration** (Cohn–Kumar): an injective $N$-point configuration on $S^d$
that is a spherical $(2m - 1)$-design and realizes exactly $m$ pairwise inner products between
distinct points. -/
def IsSharpConfiguration (d m : ℕ) {N : ℕ} (x : Fin N → UnitSphere d) : Prop :=
  Function.Injective x ∧ IsSphericalDesign d (2 * m - 1) x ∧ (pairInnerProducts x).card = m

/-- Propositional equality unfolding of `Quadrature.IsSharpConfiguration`. -/
theorem isSharpConfiguration_def (d m : ℕ) {N : ℕ} (x : Fin N → UnitSphere d) :
    IsSharpConfiguration d m x =
      (Function.Injective x ∧ IsSphericalDesign d (2 * m - 1) x ∧
        (pairInnerProducts x).card = m) := by
  rfl

/-- Equivalence characterization of `Quadrature.IsSharpConfiguration`. -/
@[simp, grind =]
theorem isSharpConfiguration_iff (d m : ℕ) {N : ℕ} (x : Fin N → UnitSphere d) :
    IsSharpConfiguration d m x ↔
      Function.Injective x ∧ IsSphericalDesign d (2 * m - 1) x ∧
        (pairInnerProducts x).card = m := by
  rfl

/-- Injectivity projection from `Quadrature.IsSharpConfiguration`. -/
theorem IsSharpConfiguration.injective {d m N : ℕ} {x : Fin N → UnitSphere d}
    (h : IsSharpConfiguration d m x) : Function.Injective x := by
  exact h.1

/-- Spherical $(2m - 1)$-design projection from `Quadrature.IsSharpConfiguration`. -/
theorem IsSharpConfiguration.isSphericalDesign {d m N : ℕ} {x : Fin N → UnitSphere d}
    (h : IsSharpConfiguration d m x) : IsSphericalDesign d (2 * m - 1) x := by
  exact h.2.1

/-- Distance-count projection $|\mathrm{pairInnerProducts}(x)| = m$ from
`Quadrature.IsSharpConfiguration`. -/
theorem IsSharpConfiguration.card_pairInnerProducts {d m N : ℕ} {x : Fin N → UnitSphere d}
    (h : IsSharpConfiguration d m x) : (pairInnerProducts x).card = m := by
  exact h.2.2

/-- Nonemptiness bound $1 \le N$ for any sharp configuration. -/
theorem IsSharpConfiguration.one_le_card {d m N : ℕ} {x : Fin N → UnitSphere d}
    (h : IsSharpConfiguration d m x) : 1 ≤ N :=
  h.isSphericalDesign.one_le_card

/-- Pairwise squared-chordal potential energy
$E_f(x) = \sum_{i \ne j} f(\|x_i - x_j\|^2)$ of a configuration $x : \mathrm{Fin}\,N \to S^d$. -/
noncomputable def pairChordalEnergy {d N : ℕ} (f : ℝ → ℝ) (x : Fin N → UnitSphere d) : ℝ :=
  ∑ ij ∈ Finset.univ.offDiag,
    f (‖(x ij.1 : EuclideanSpace ℝ (Fin (d + 1))) -
      (x ij.2 : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2)

/-- Unapplied definitional equality for `Quadrature.pairChordalEnergy`. -/
theorem pairChordalEnergy_def {d N : ℕ} :
    pairChordalEnergy (d := d) (N := N) = fun f x ↦
      ∑ ij ∈ Finset.univ.offDiag,
        f (‖(x ij.1 : EuclideanSpace ℝ (Fin (d + 1))) -
          (x ij.2 : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2) := by
  rfl

/-- Pointwise evaluation formula for `Quadrature.pairChordalEnergy`. -/
@[simp, grind =]
theorem pairChordalEnergy_apply {d N : ℕ} (f : ℝ → ℝ) (x : Fin N → UnitSphere d) :
    pairChordalEnergy f x =
      ∑ ij ∈ Finset.univ.offDiag,
        f (‖(x ij.1 : EuclideanSpace ℝ (Fin (d + 1))) -
          (x ij.2 : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2) := by
  rfl

/-- Representation of `Quadrature.pairChordalEnergy` in terms of pairwise inner products via
$\|x_i - x_j\|^2 = 2 - 2\langle x_i, x_j\rangle$. -/
theorem pairChordalEnergy_eq_sum_inner {d N : ℕ} (f : ℝ → ℝ) (x : Fin N → UnitSphere d) :
    pairChordalEnergy f x =
      ∑ ij ∈ Finset.univ.offDiag,
        f (2 - 2 * ⟪(x ij.1 : EuclideanSpace ℝ (Fin (d + 1))),
          (x ij.2 : EuclideanSpace ℝ (Fin (d + 1)))⟫) := by
  rw [pairChordalEnergy_apply]
  exact Finset.sum_congr rfl fun ij _ ↦ by rw [norm_sub_sq_unitSphere]

/-- Shifting the potential $f$ by an additive constant $c$ shifts `Quadrature.pairChordalEnergy`
by $N(N - 1)c$. -/
theorem pairChordalEnergy_add_const {d N : ℕ} (f : ℝ → ℝ) (c : ℝ) (x : Fin N → UnitSphere d) :
    pairChordalEnergy (fun r ↦ f r + c) x =
      pairChordalEnergy f x + ((N * (N - 1) : ℕ) : ℝ) * c := by
  rw [pairChordalEnergy_apply, Finset.sum_add_distrib, ← pairChordalEnergy_apply,
    Finset.sum_const, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    show N * N - N = N * (N - 1) by rw [Nat.mul_sub_left_distrib, Nat.mul_one]]

/-! ### 3. Gegenbauer Spherical-Design Characterization and Delsarte–Yudin LP Bound -/

private lemma finrank_harmonic_pos {D : ℕ} (hD : 2 ≤ D) (k : ℕ) :
    0 < (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin D) ℝ k) : ℝ) := by
  have hpos := Polynomial.eval_one_orthonormalSphericalGegenbauer_pos hD k
  rw [Polynomial.eval_one_orthonormalSphericalGegenbauer hD k] at hpos
  exact Real.sqrt_pos.mp hpos

private lemma sum_sphericalGegenbauerPoly_eq_zero_iff_forall_harmonic {d N : ℕ} (hd : 1 ≤ d)
    (k : ℕ) (x : Fin N → UnitSphere d) :
    (∑ i : Fin N, ∑ j : Fin N,
        (Polynomial.sphericalGegenbauerPoly ℝ (d + 1) k).eval ⟪(x i).val, (x j).val⟫ = 0) ↔
      ∀ f ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) k,
        ∑ i : Fin N, f (x i) = 0 := by
  have hD : 2 ≤ d + 1 := by omega
  set m : ℝ := (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ k) : ℝ)
  have hm_pos : 0 < m := finrank_harmonic_pos hD k
  obtain ⟨b⟩ : Nonempty
      (OrthonormalBasis (Fin (Module.finrank ℝ
        (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) k))) ℝ
        (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) k)) :=
    ⟨stdOrthonormalBasis ℝ _⟩
  let Y := fun r ↦ ((MvPolynomial.sphericalHarmonicEquivLp k).symm (b r) : C(UnitSphere d, ℝ))
  have hmul : m * (∑ i : Fin N, ∑ j : Fin N,
        (Polynomial.sphericalGegenbauerPoly ℝ (d + 1) k).eval ⟪(x i).val, (x j).val⟫) =
      ∑ r, (∑ i : Fin N, Y r (x i)) ^ 2 := by
    calc m * (∑ i : Fin N, ∑ j : Fin N,
          (Polynomial.sphericalGegenbauerPoly ℝ (d + 1) k).eval ⟪(x i).val, (x j).val⟫)
        = ∑ i : Fin N, ∑ j : Fin N,
            m * (Polynomial.sphericalGegenbauerPoly ℝ (d + 1) k).eval ⟪(x i).val, (x j).val⟫ := by
          simp_rw [Finset.mul_sum]
      _ = ∑ i : Fin N, ∑ j : Fin N, ∑ r, Y r (x i) * Y r (x j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← InnerProductSpace.zonalHarmonic_apply_eq_finrank_mul_sphericalGegenbauerPoly
            hD k (x j) (x i),
            MvPolynomial.zonalHarmonic_apply_eq_sum_orthonormalBasis k b (x j) (x i)]
      _ = ∑ r, (∑ i : Fin N, Y r (x i)) ^ 2 := by
          have hswap : ∀ i : Fin N,
              (∑ j : Fin N, ∑ r, Y r (x i) * Y r (x j)) =
                ∑ r, ∑ j : Fin N, Y r (x i) * Y r (x j) := fun _ ↦ Finset.sum_comm
          simp_rw [hswap]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  constructor
  · intro hsum f hf
    have hsq_zero : ∑ r, (∑ i : Fin N, Y r (x i)) ^ 2 = 0 := by rw [← hmul, hsum, mul_zero]
    have hY_zero : ∀ r, ∑ i : Fin N, Y r (x i) = 0 := fun r ↦
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsq_zero r
        (Finset.mem_univ r))
    let Φ : MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) k → ℝ := fun w ↦
      ∑ i : Fin N, ((MvPolynomial.sphericalHarmonicEquivLp k).symm w).val (x i)
    have hΦ_sum : ∀ (s : Finset (Fin (Module.finrank ℝ
          (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) k)))) (c : _ → ℝ),
        Φ (∑ r ∈ s, c r • b r) = 0 := by
      intro s c
      induction s using Finset.induction_on with
      | empty =>
        simp only [Φ, Finset.sum_empty, map_zero, Submodule.coe_zero, zero_apply,
          Finset.sum_const_zero]
      | insert r s hr ih =>
        have hadd : Φ (c r • b r + ∑ j ∈ s, c j • b j) =
            c r * Φ (b r) + Φ (∑ j ∈ s, c j • b j) := by
          simp only [Φ, map_add, map_smul, Submodule.coe_add, SetLike.val_smul,
            add_apply, smul_apply, smul_eq_mul,
            Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [Finset.sum_insert hr, hadd, ih, add_zero, show Φ (b r) = 0 from hY_zero r, mul_zero]
    let v := MvPolynomial.sphericalHarmonicEquivLp k ⟨f, hf⟩
    have hv_zero : Φ v = 0 := by
      rw [← b.sum_repr v]
      exact hΦ_sum Finset.univ (b.repr v)
    have hv_eq : Φ v = ∑ i : Fin N, f (x i) := by
      simp only [Φ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(MvPolynomial.sphericalHarmonicEquivLp k).symm_apply_apply ⟨f, hf⟩]
    rwa [hv_eq] at hv_zero
  · intro hall
    have hsq_zero : ∑ r, (∑ i : Fin N, Y r (x i)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        rw [hall (Y r) ((MvPolynomial.sphericalHarmonicEquivLp k).symm
            (b r)).property, sq, mul_zero]
    exact (mul_eq_zero.mp (hmul.trans hsq_zero)).resolve_left hm_pos.ne'

private lemma integral_sphericalHarmonic_eq_zero {d k : ℕ} (hk : 1 ≤ k)
    {f : C(UnitSphere d, ℝ)}
    (hf : f ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) k) :
    ∫ u, f u ∂(sphereProbMeasure d) = 0 := by
  obtain ⟨Q, hQ, rfl⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hf
  have h1 : (1 : MvPolynomial (Fin (d + 1)) ℝ) ∈
      MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ 0 := by
    rw [MvPolynomial.harmonicSubmodule_eq_of_le_one (by omega),
      MvPolynomial.mem_homogeneousSubmodule]
    exact MvPolynomial.isHomogeneous_one (Fin (d + 1)) ℝ
  rw [sphereProbMeasure_def]
  simpa using MvPolynomial.integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne hQ h1
    (by omega)

/-- **Gegenbauer Characterization of Spherical $L$-Designs**: for $d \ge 1$ and $N \ge 1$, a
configuration $x : \mathrm{Fin}\,N \to S^d$ is a spherical $L$-design if and only if
$\sum_{i=1}^N \sum_{j=1}^N P_k^{(d+1)}(\langle x_i, x_j \rangle) = 0$ for all $1 \le k \le L$. -/
theorem isSphericalDesign_iff_sum_sphericalGegenbauerPoly_eq_zero {d L N : ℕ} (hd : 1 ≤ d)
    (hN : 1 ≤ N) (x : Fin N → UnitSphere d) :
    IsSphericalDesign d L x ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ L →
        ∑ i : Fin N, ∑ j : Fin N,
          (Polynomial.sphericalGegenbauerPoly ℝ (d + 1) k).eval
            ⟪(x i : EuclideanSpace ℝ (Fin (d + 1))),
              (x j : EuclideanSpace ℝ (Fin (d + 1)))⟫ = 0 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · intro hx k hk1 hkL
    rw [sum_sphericalGegenbauerPoly_eq_zero_iff_forall_harmonic hd k x]
    intro f hf
    have hint0 := integral_sphericalHarmonic_eq_zero hk1 hf
    obtain ⟨Q, hQ, rfl⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hf
    have hQ_deg : Q.totalDegree ≤ L :=
      ((MvPolynomial.mem_harmonicSubmodule_iff.mp hQ).1.totalDegree_le).trans hkL
    have hdes := ((isSphericalDesign_iff d L x).mp hx).2 Q hQ_deg
    rw [hint0] at hdes
    exact (mul_eq_zero.mp hdes.symm).resolve_left (inv_ne_zero hN_ne)
  · intro hsum
    rw [isSphericalDesign_iff]
    refine ⟨hN, ?_⟩
    let empMap : C(UnitSphere d, ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun g ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, g (x i)
        map_add' := fun g₁ g₂ ↦ by simp [Finset.sum_add_distrib, mul_add]
        map_smul' := fun c g ↦ by simp [Finset.mul_sum]; ring }
    let exactSub : Submodule ℝ C(UnitSphere d, ℝ) :=
      LinearMap.ker (sphereMeanLinearMap d - empMap)
    have hmem_iff : ∀ g : C(UnitSphere d, ℝ),
        g ∈ exactSub ↔ ∫ y, g y ∂(sphereProbMeasure d) = (N : ℝ)⁻¹ * ∑ i : Fin N, g (x i) :=
      fun g ↦ by simp [exactSub, empMap, sub_eq_zero]
    have hle : (⨆ (k : ℕ) (_ : k ≤ L),
        MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) k) ≤ exactSub := by
      refine iSup₂_le fun k hkL f hf ↦ (hmem_iff f).mpr ?_
      by_cases hk0 : k = 0
      · subst hk0
        obtain ⟨Q, hQ, rfl⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hf
        have hQ_const : Q = MvPolynomial.C (MvPolynomial.constantCoeff Q) :=
          MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
            (Nat.eq_zero_of_le_zero
              (MvPolynomial.mem_harmonicSubmodule_iff.mp hQ).1.totalDegree_le)
        rw [hQ_const]; simp [integral_const, hN_ne]
      · have hk1 : 1 ≤ k := by omega
        rw [integral_sphericalHarmonic_eq_zero hk1 hf,
          (sum_sphericalGegenbauerPoly_eq_zero_iff_forall_harmonic hd k x).mp
            (hsum k hk1 hkL) f hf, mul_zero]
    exact fun P hP ↦ (hmem_iff (MvPolynomial.sphereEval P)).mp
      (hle (MvPolynomial.sphereEval_mem_biSup_sphericalHarmonicSubmodule hP))

private lemma sum_sphericalGegenbauerPoly_univ_nonneg {d N : ℕ} (hd : 1 ≤ d) (k : ℕ)
    (y : Fin N → UnitSphere d) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N,
      (Polynomial.sphericalGegenbauerPoly ℝ (d + 1) k).eval ⟪(y i).val, (y j).val⟫ := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1 :=
    finrank_euclideanSpace_fin
  have hD : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) := by omega
  simpa [hfin] using InnerProductSpace.sum_sphericalGegenbauerPoly_nonneg hD k Finset.univ
    (fun _ : Fin N ↦ (1 : ℝ)) (fun i : Fin N ↦ (y i).val)
    (fun i _ ↦ mem_sphere_zero_iff_norm.mp (y i).property)

private lemma sum_offDiag_eval_inner_eq {d N : ℕ} (p : ℝ[X]) (z : Fin N → UnitSphere d) :
    (∑ ij ∈ Finset.univ.offDiag, p.eval ⟪(z ij.1).val, (z ij.2).val⟫) =
      (∑ i : Fin N, ∑ j : Fin N, p.eval ⟪(z i).val, (z j).val⟫) - (N : ℝ) * p.eval 1 := by
  have hsplit : (∑ i : Fin N, ∑ j : Fin N, p.eval ⟪(z i).val, (z j).val⟫) =
      (∑ ij ∈ (Finset.univ : Finset (Fin N)).diag, p.eval ⟪(z ij.1).val, (z ij.2).val⟫) +
        ∑ ij ∈ (Finset.univ : Finset (Fin N)).offDiag, p.eval ⟪(z ij.1).val, (z ij.2).val⟫ := by
    symm
    rw [← Finset.sum_union (Finset.disjoint_diag_offDiag Finset.univ),
      Finset.diag_union_offDiag, Finset.sum_product]
  have hdiag : (∑ ij ∈ (Finset.univ : Finset (Fin N)).diag, p.eval ⟪(z ij.1).val, (z ij.2).val⟫) =
      (N : ℝ) * p.eval 1 := by
    have hcongr : ∀ ij ∈ (Finset.univ : Finset (Fin N)).diag,
        p.eval ⟪(z ij.1).val, (z ij.2).val⟫ = p.eval 1 := fun ij hij ↦ by
      rw [(Finset.mem_diag.mp hij).2, real_inner_self_eq_norm_sq,
        mem_sphere_zero_iff_norm.mp (z ij.2).property, one_pow]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.diag_card, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  linarith

private lemma sum_offDiag_poly_sub_eq_sum_gegenbauer {d L N : ℕ} (hd : 1 ≤ d)
    {x : Fin N → UnitSphere d} (hx : IsSphericalDesign d L x) {p : ℝ[X]}
    (hp_deg : p.natDegree ≤ L) (y : Fin N → UnitSphere d) :
    (∑ ij ∈ Finset.univ.offDiag, p.eval ⟪(y ij.1).val, (y ij.2).val⟫) -
      (∑ ij ∈ Finset.univ.offDiag, p.eval ⟪(x ij.1).val, (x ij.2).val⟫) =
      ∑ k ∈ Finset.Icc 1 L, Polynomial.sphericalGegenbauerCoeff (d + 1) p k *
        ∑ i : Fin N, ∑ j : Fin N,
          (Polynomial.sphericalGegenbauerPoly ℝ (d + 1) k).eval ⟪(y i).val, (y j).val⟫ := by
  have hD : 2 ≤ d + 1 := by omega
  have hexp := Polynomial.eq_sum_sphericalGegenbauerCoeff hD p hp_deg
  have hdouble : ∀ z : Fin N → UnitSphere d,
      (∑ i : Fin N, ∑ j : Fin N, p.eval ⟪(z i).val, (z j).val⟫) =
        Polynomial.sphericalGegenbauerCoeff (d + 1) p 0 * (N : ℝ) ^ 2 +
          ∑ k ∈ Finset.Icc 1 L, Polynomial.sphericalGegenbauerCoeff (d + 1) p k *
            ∑ i : Fin N, ∑ j : Fin N,
              (Polynomial.sphericalGegenbauerPoly ℝ (d + 1) k).eval ⟪(z i).val, (z j).val⟫ := by
    intro z
    have hp_eval : ∀ t : ℝ, p.eval t = ∑ k ∈ Finset.range (L + 1),
        Polynomial.sphericalGegenbauerCoeff (d + 1) p k *
          (Polynomial.sphericalGegenbauerPoly ℝ (d + 1) k).eval t := fun t ↦ by
      conv_lhs => rw [hexp]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by simp
    simp_rw [hp_eval]
    have hswap : ∀ i : Fin N,
        (∑ j : Fin N, ∑ k ∈ Finset.range (L + 1),
            Polynomial.sphericalGegenbauerCoeff (d + 1) p k *
              (Polynomial.sphericalGegenbauerPoly ℝ (d + 1) k).eval ⟪(z i).val, (z j).val⟫) =
          ∑ k ∈ Finset.range (L + 1), ∑ j : Fin N,
            Polynomial.sphericalGegenbauerCoeff (d + 1) p k *
              (Polynomial.sphericalGegenbauerPoly ℝ (d + 1) k).eval ⟪(z i).val, (z j).val⟫ :=
      fun _ ↦ Finset.sum_comm
    simp_rw [hswap]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have hrange : Finset.range (L + 1) = insert 0 (Finset.Icc 1 L) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    congr 1
    simp only [Polynomial.sphericalGegenbauerPoly_zero, Polynomial.eval_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sq]
  have hx_zero : ∑ k ∈ Finset.Icc 1 L, Polynomial.sphericalGegenbauerCoeff (d + 1) p k *
      ∑ i : Fin N, ∑ j : Fin N,
        (Polynomial.sphericalGegenbauerPoly ℝ (d + 1) k).eval ⟪(x i).val, (x j).val⟫ = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      obtain ⟨hk1, hkL⟩ := Finset.mem_Icc.mp hk
      rw [(isSphericalDesign_iff_sum_sphericalGegenbauerPoly_eq_zero hd hx.one_le_card x).mp
        hx k hk1 hkL, mul_zero]
  rw [sum_offDiag_eval_inner_eq p y, sum_offDiag_eval_inner_eq p x, hdouble y, hdouble x, hx_zero]
  ring

/-- **Delsarte–Yudin Polynomial Energy Lower Bound**: if $x : \mathrm{Fin}\,N \to S^d$ ($d \ge 1$)
is a spherical $L$-design and $p \in \mathbb{R}[X]$ of degree $\le L$ has nonnegative spherical
Gegenbauer coefficients $c_k(p) \ge 0$ for $1 \le k \le L$, then $x$ minimizes
$\sum_{i \ne j} p(\langle y_i, y_j \rangle)$ over all $N$-point configurations $y$ on $S^d$. -/
theorem pairChordalEnergy_poly_le_of_gegenbauerCoeff_nonneg {d L N : ℕ} (hd : 1 ≤ d)
    {x : Fin N → UnitSphere d} (hx : IsSphericalDesign d L x) {p : ℝ[X]}
    (hp_deg : p.natDegree ≤ L)
    (hp_nonneg : ∀ k : ℕ, 1 ≤ k → k ≤ L → 0 ≤ Polynomial.sphericalGegenbauerCoeff (d + 1) p k)
    (y : Fin N → UnitSphere d) :
    ∑ ij ∈ Finset.univ.offDiag,
      p.eval ⟪(x ij.1 : EuclideanSpace ℝ (Fin (d + 1))),
        (x ij.2 : EuclideanSpace ℝ (Fin (d + 1)))⟫ ≤
    ∑ ij ∈ Finset.univ.offDiag,
      p.eval ⟪(y ij.1 : EuclideanSpace ℝ (Fin (d + 1))),
        (y ij.2 : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
  rw [← sub_nonneg, sum_offDiag_poly_sub_eq_sum_gegenbauer hd hx hp_deg y]
  refine Finset.sum_nonneg fun k hk ↦ ?_
  obtain ⟨hk1, hkL⟩ := Finset.mem_Icc.mp hk
  exact mul_nonneg (hp_nonneg k hk1 hkL) (sum_sphericalGegenbauerPoly_univ_nonneg hd k y)

/-- **Equality Rigidity in the Delsarte–Yudin Bound**: if $x$ is a spherical $L$-design,
$p \in \mathbb{R}[X]$ of degree $\le L$ has strictly positive spherical Gegenbauer coefficients
$c_k(p) > 0$ for all $1 \le k \le L$, and $y$ attains equality in the off-diagonal $p$-energy with
$x$, then $y$ is also a spherical $L$-design. -/
theorem isSphericalDesign_of_pairChordalEnergy_poly_eq {d L N : ℕ} (hd : 1 ≤ d)
    {x y : Fin N → UnitSphere d} (hx : IsSphericalDesign d L x) {p : ℝ[X]}
    (hp_deg : p.natDegree ≤ L)
    (hp_pos : ∀ k : ℕ, 1 ≤ k → k ≤ L → 0 < Polynomial.sphericalGegenbauerCoeff (d + 1) p k)
    (heq :
      ∑ ij ∈ Finset.univ.offDiag,
        p.eval ⟪(y ij.1 : EuclideanSpace ℝ (Fin (d + 1))),
          (y ij.2 : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
      ∑ ij ∈ Finset.univ.offDiag,
        p.eval ⟪(x ij.1 : EuclideanSpace ℝ (Fin (d + 1))),
          (x ij.2 : EuclideanSpace ℝ (Fin (d + 1)))⟫) :
    IsSphericalDesign d L y := by
  have hsub0 : ∑ k ∈ Finset.Icc 1 L, Polynomial.sphericalGegenbauerCoeff (d + 1) p k *
      ∑ i : Fin N, ∑ j : Fin N,
        (Polynomial.sphericalGegenbauerPoly ℝ (d + 1) k).eval ⟪(y i).val, (y j).val⟫ = 0 := by
    rw [← sum_offDiag_poly_sub_eq_sum_gegenbauer hd hx hp_deg y, heq, sub_self]
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦
    mul_nonneg (hp_pos k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2).le
      (sum_sphericalGegenbauerPoly_univ_nonneg hd k y)).mp hsub0
  rw [isSphericalDesign_iff_sum_sphericalGegenbauerPoly_eq_zero hd hx.one_le_card y]
  intro k hk1 hkL
  exact (mul_eq_zero.mp (hterm0 k (Finset.mem_Icc.mpr ⟨hk1, hkL⟩))).resolve_left
    (hp_pos k hk1 hkL).ne'

/-! ### 4. Delsarte–Goethals–Seidel Distance Bound, Witnesses, $m = 1$ Base Case, and Sharpness -/

private lemma exists_unit_ortho_on_sphere {d : ℕ} (hd : 1 ≤ d) (u : UnitSphere d) :
    ∃ v : EuclideanSpace ℝ (Fin (d + 1)), ‖v‖ = 1 ∧ ⟪u.val, v⟫ = 0 := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))) := Submodule.span ℝ {u.val}
  have hW_le : Module.finrank ℝ W ≤ 1 := by
    simpa using finrank_span_le_card ({u.val} : Set (EuclideanSpace ℝ (Fin (d + 1))))
  have hsum := Submodule.finrank_add_finrank_orthogonal W
  rw [finrank_euclideanSpace_fin] at hsum
  have horth_pos : 0 < Module.finrank ℝ Wᗮ := by omega
  obtain ⟨⟨w, hw⟩, hw_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp horth_pos
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun h ↦ hw_ne (Subtype.ext h)
  refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnorm_pos.ne']
  · rw [inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw, mul_zero]

private lemma mvPoly_totalDegree_sum_le {ι σ : Type*} (s : Finset ι)
    (g : ι → MvPolynomial σ ℝ) (M : ℕ) (hM : ∀ i ∈ s, (g i).totalDegree ≤ M) :
    (∑ i ∈ s, g i).totalDegree ≤ M := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hM i (Finset.mem_insert_self i s))
        (ih fun j hj ↦ hM j (Finset.mem_insert_of_mem hj)))

private lemma totalDegree_aeval_linear_le {d : ℕ}
    {L_poly : MvPolynomial (Fin (d + 1)) ℝ} (hL : L_poly.totalDegree ≤ 1) (q : ℝ[X]) :
    (Polynomial.aeval L_poly q).totalDegree ≤ q.natDegree := by
  conv_lhs => rw [q.as_sum_range_C_mul_X_pow]
  rw [map_sum]
  refine mvPoly_totalDegree_sum_le _ _ _ fun k hk ↦ ?_
  have hk_le : k ≤ q.natDegree := by have := Finset.mem_range.mp hk; omega
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_pow L_poly k).trans
    ((Nat.mul_le_mul_left k hL).trans (by simp [hk_le]))

/-- **Delsarte–Goethals–Seidel Distance-Count Lower Bound**: for $d \ge 1$, every injective
spherical $(2m - 1)$-design on $S^d$ realizes at least $m$ distinct pairwise inner products. -/
theorem card_pairInnerProducts_ge_of_odd_design {d m N : ℕ} (hd : 1 ≤ d)
    {y : Fin N → UnitSphere d} (hinj : Function.Injective y)
    (hdes : IsSphericalDesign d (2 * m - 1) y) :
    m ≤ (pairInnerProducts y).card := by
  by_cases hm0 : m = 0
  · subst hm0; exact Nat.zero_le _
  by_contra hlt
  push Not at hlt
  set S := pairInnerProducts y
  let R : ℝ[X] := (1 - Polynomial.X) * ∏ s ∈ S, (Polynomial.X - Polynomial.C s) ^ 2
  have hR_deg : R.natDegree ≤ 2 * m - 1 := by
    have h1 : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le 1 Polynomial.X).trans (by simp)
    have hprod : (∏ s ∈ S, (Polynomial.X - Polynomial.C s) ^ 2).natDegree ≤ 2 * S.card := by
      refine (Polynomial.natDegree_prod_le S
        fun s ↦ (Polynomial.X - Polynomial.C s) ^ 2).trans ?_
      have hsq : ∀ s ∈ S, ((Polynomial.X - Polynomial.C s) ^ 2).natDegree ≤ 2 := fun s _ ↦ by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
      exact (Finset.sum_le_sum hsq).trans (by simp [mul_comm])
    exact Polynomial.natDegree_mul_le.trans (by omega)
  let i₀ : Fin N := ⟨0, hdes.one_le_card⟩
  let y₀ : UnitSphere d := y i₀
  let L_poly : MvPolynomial (Fin (d + 1)) ℝ :=
    ∑ r : Fin (d + 1), MvPolynomial.C (y₀.val r) * MvPolynomial.X r
  have hL_deg : L_poly.totalDegree ≤ 1 :=
    mvPoly_totalDegree_sum_le _ _ _ fun r _ ↦
      (MvPolynomial.totalDegree_mul _ _).trans
        (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
  have hL_eval : ∀ u : UnitSphere d, MvPolynomial.sphereEval L_poly u = ⟪y₀.val, u.val⟫ :=
      fun u ↦ by
    simp only [L_poly, map_sum, map_mul, sum_apply, mul_apply,
      MvPolynomial.sphereEval_apply, MvPolynomial.eval_C, MvPolynomial.eval_X,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  let P : MvPolynomial (Fin (d + 1)) ℝ := Polynomial.aeval L_poly R
  have hP_deg : P.totalDegree ≤ 2 * m - 1 :=
    (totalDegree_aeval_linear_le hL_deg R).trans hR_deg
  have hP_eval : ∀ u : UnitSphere d, MvPolynomial.sphereEval P u = R.eval ⟪y₀.val, u.val⟫ :=
    fun u ↦ by
      change MvPolynomial.sphereEval (Polynomial.aeval L_poly R) u = R.eval ⟪y₀.val, u.val⟫
      conv_lhs => rw [R.as_sum_range_C_mul_X_pow]
      conv_rhs => rw [R.as_sum_range_C_mul_X_pow, ← Polynomial.coe_evalRingHom]
      simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        MvPolynomial.algebraMap_eq, sum_apply, mul_apply,
        pow_apply, hL_eval u, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        Polynomial.eval_X]
      exact Finset.sum_congr rfl fun k _ ↦ by simp
  have hR_eval : ∀ t : ℝ, R.eval t = (1 - t) * ∏ s ∈ S, (t - s) ^ 2 := fun t ↦ by
    simp only [R, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_prod]
    congr 1
    exact Finset.prod_congr rfl fun s _ ↦ by simp
  have hP_nodes : ∀ j : Fin N, MvPolynomial.sphereEval P (y j) = 0 := fun j ↦ by
    rw [hP_eval (y j), hR_eval]
    by_cases hj : j = i₀
    · subst hj
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp y₀.property, one_pow, sub_self,
        zero_mul]
    · have hmem : ⟪y₀.val, (y j).val⟫ ∈ S :=
        mem_pairInnerProducts_iff.mpr ⟨i₀, j, Ne.symm hj, hinj.ne (Ne.symm hj), rfl⟩
      rw [Finset.prod_eq_zero hmem (by simp), mul_zero]
  have hint0 : ∫ u, R.eval ⟪y₀.val, u.val⟫ ∂(sphereProbMeasure d) = 0 := by
    have hcongr : (fun u : UnitSphere d ↦ R.eval ⟪y₀.val, u.val⟫) = MvPolynomial.sphereEval P :=
      funext fun u ↦ (hP_eval u).symm
    rw [hcongr, ((isSphericalDesign_iff d (2 * m - 1) y).mp hdes).2 P hP_deg]
    simp [hP_nodes]
  have hR_nonneg : ∀ u : UnitSphere d, 0 ≤ R.eval ⟪y₀.val, u.val⟫ := fun u ↦ by
    rw [hR_eval]
    have hcs : ⟪y₀.val, u.val⟫ ≤ 1 := by
      have := real_inner_le_norm y₀.val u.val
      rwa [mem_sphere_zero_iff_norm.mp y₀.property, mem_sphere_zero_iff_norm.mp u.property,
          mul_one] at this
    exact mul_nonneg (sub_nonneg.mpr hcs) (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
  have hcont : Continuous (fun u : UnitSphere d ↦ R.eval ⟪y₀.val, u.val⟫) := by
    rw [show (fun u : UnitSphere d ↦ R.eval ⟪y₀.val, u.val⟫) = MvPolynomial.sphereEval P from
      funext fun u ↦ (hP_eval u).symm]
    exact (MvPolynomial.sphereEval P).continuous
  have hae := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hR_nonneg)
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hint0
  have hall_u := eq_zero_of_continuous_ae_eq_zero hcont hae
  obtain ⟨v, hv_norm, hv_orth⟩ := exists_unit_ortho_on_sphere hd y₀
  have hall_Icc : ∀ t ∈ Set.Icc (-1 : ℝ) 1, R.eval t = 0 := fun t ht ↦ by
    have ht_sq : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    let w : EuclideanSpace ℝ (Fin (d + 1)) := t • y₀.val + Real.sqrt (1 - t ^ 2) • v
    have hw_norm : ‖w‖ = 1 := by
      have hsq : ‖w‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          mem_sphere_zero_iff_norm.mp y₀.property, hv_norm, mul_one, mul_one, inner_smul_left,
          inner_smul_right, RCLike.conj_to_real, hv_orth, mul_zero, mul_zero, mul_zero, add_zero,
          sq_abs, sq_abs, Real.sq_sqrt ht_sq]
        ring
      nlinarith [norm_nonneg w]
    let u_t : UnitSphere d := ⟨w, mem_sphere_zero_iff_norm.mpr hw_norm⟩
    have hinner : ⟪y₀.val, u_t.val⟫ = t := by
      rw [show u_t.val = w from rfl, inner_add_right, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp y₀.property, hv_orth]
      ring
    simpa [hinner] using hall_u u_t
  have hR_ne : R ≠ 0 :=
    mul_ne_zero (fun h0 ↦ by simpa using congrArg (Polynomial.eval 0) h0)
      (Finset.prod_ne_zero_iff.mpr fun s _ ↦ pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero s))
  let pts : Finset ℝ := (Finset.range (R.natDegree + 1)).image
    fun k : ℕ ↦ (k : ℝ) / ((R.natDegree : ℝ) + 2)
  have hden_pos : (0 : ℝ) < (R.natDegree : ℝ) + 2 := by positivity
  have hpts_card : pts.card = R.natDegree + 1 := by
    rw [Finset.card_image_of_injective, Finset.card_range]
    exact fun a b hab ↦ Nat.cast_injective ((div_left_inj₀ hden_pos.ne').mp hab)
  have hpts_zero : ∀ t ∈ pts, R.eval t = 0 := fun t ht ↦ by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
    refine hall_Icc _ ⟨?_, (div_le_one hden_pos).mpr ?_⟩
    · exact le_trans (by norm_num : (-1 : ℝ) ≤ 0) (by positivity)
    · have hk_lt : k < R.natDegree + 1 := Finset.mem_range.mp hk
      exact_mod_cast (show k ≤ R.natDegree + 2 by omega)
  exact hR_ne
    (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' R pts hpts_zero (by omega))

/-- Canonical $2(d + 1)$-point regular cross-polytope configuration
$(\pm e_0, \dots, \pm e_d)$ on $S^d$. -/
noncomputable def crossPolytopeSphereConfig (d : ℕ) (i : Fin (2 * (d + 1))) : UnitSphere d :=
  if h : i.val < d + 1 then
    ⟨EuclideanSpace.single ⟨i.val, h⟩ (1 : ℝ), mem_sphere_zero_iff_norm.mpr (by simp)⟩
  else
    ⟨-EuclideanSpace.single ⟨i.val - (d + 1), by omega⟩ (1 : ℝ),
      mem_sphere_zero_iff_norm.mpr (by simp)⟩

/-- Unapplied definitional equality for `Quadrature.crossPolytopeSphereConfig`. -/
theorem crossPolytopeSphereConfig_def (d : ℕ) :
    crossPolytopeSphereConfig d = fun i : Fin (2 * (d + 1)) ↦
      if h : i.val < d + 1 then
        ⟨EuclideanSpace.single ⟨i.val, h⟩ (1 : ℝ), mem_sphere_zero_iff_norm.mpr (by simp)⟩
      else
        ⟨-EuclideanSpace.single ⟨i.val - (d + 1), by omega⟩ (1 : ℝ),
          mem_sphere_zero_iff_norm.mpr (by simp)⟩ := by
  rfl

private lemma injective_crossPolytopeSphereConfig (d : ℕ) :
    Function.Injective (crossPolytopeSphereConfig d) := by
  intro i j hij
  have hval := congrArg Subtype.val hij
  simp only [crossPolytopeSphereConfig] at hval
  split_ifs at hval with hi hj hj
  · have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v ⟨i.val, hi⟩) hval
    simp only [EuclideanSpace.single, PiLp.single_apply, ite_true] at hcoord
    by_cases heq : (⟨i.val, hi⟩ : Fin (d + 1)) = ⟨j.val, hj⟩
    · exact Fin.ext (Fin.mk.inj heq)
    · simp [heq] at hcoord
  · exfalso
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v ⟨i.val, hi⟩) hval
    simp only [EuclideanSpace.single, PiLp.single_apply, PiLp.neg_apply, ite_true] at hcoord
    split_ifs at hcoord <;> linarith
  · exfalso
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v ⟨j.val, hj⟩) hval
    simp only [EuclideanSpace.single, PiLp.single_apply, PiLp.neg_apply, ite_true] at hcoord
    split_ifs at hcoord <;> linarith
  · have hcoord := congrArg
      (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v ⟨i.val - (d + 1), by omega⟩) (neg_injective hval)
    simp only [EuclideanSpace.single, PiLp.single_apply, ite_true] at hcoord
    by_cases heq : (⟨i.val - (d + 1), by omega⟩ : Fin (d + 1)) = ⟨j.val - (d + 1), by omega⟩
    · have := Fin.mk.inj heq; exact Fin.ext (by omega)
    · simp [heq] at hcoord

private lemma sum_crossPolytopeSphereConfig (d : ℕ) (F : UnitSphere d → ℝ) :
    (∑ i : Fin (2 * (d + 1)), F (crossPolytopeSphereConfig d i)) =
      ∑ r : Fin (d + 1),
        (F ⟨EuclideanSpace.single r (1 : ℝ), mem_sphere_zero_iff_norm.mpr (by simp)⟩ +
          F ⟨-EuclideanSpace.single r (1 : ℝ), mem_sphere_zero_iff_norm.mpr (by simp)⟩) := by
  let φ : Fin (d + 1) ⊕ Fin (d + 1) ≃ Fin (2 * (d + 1)) :=
    finSumFinEquiv.trans (finCongr (Nat.two_mul (d + 1)).symm)
  rw [← φ.sum_comp, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hinl : (φ (Sum.inl r)).val = r.val := rfl
  have hinr : (φ (Sum.inr r)).val = d + 1 + r.val := rfl
  congr 1
  · congr 1; simp [crossPolytopeSphereConfig, hinl, r.isLt]
  · congr 1
    have hnot : ¬ (φ (Sum.inr r)).val < d + 1 := by rw [hinr]; omega
    have hsub : (⟨(φ (Sum.inr r)).val - (d + 1), by omega⟩ : Fin (d + 1)) = r := by
      ext; simp [hinr]
    simp [crossPolytopeSphereConfig, hnot, hsub]

/-- **Cross-Polytope Sharp Configuration**: for every $d \ge 1$, the regular cross-polytope
`crossPolytopeSphereConfig d` of $2(d + 1)$ vertices on $S^d$ is a sharp configuration with
$m = 2$ (a spherical $3$-design with inner products $\{-1, 0\}$). -/
theorem isSharpConfiguration_two_crossPolytopeSphereConfig {d : ℕ} (hd : 1 ≤ d) :
    IsSharpConfiguration d 2 (crossPolytopeSphereConfig d) := by
  refine ⟨injective_crossPolytopeSphereConfig d, ?_, ?_⟩
  · change IsSphericalDesign d 3 (crossPolytopeSphereConfig d)
    rw [isSphericalDesign_iff_sum_sphericalGegenbauerPoly_eq_zero hd (by omega)]
    intro k hk1 hk3
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [sum_crossPolytopeSphereConfig d (fun v ↦
      (Polynomial.sphericalGegenbauerPoly ℝ (d + 1) k).eval
        ⟪(crossPolytopeSphereConfig d i).val, v.val⟫)]
    set u := (crossPolytopeSphereConfig d i).val
    have hs1 : ∀ r : Fin (d + 1), ⟪u, EuclideanSpace.single r (1 : ℝ)⟫ = u r := fun r ↦ by
      rw [EuclideanSpace.inner_single_right]
      simp
    have hs2 : ∀ r : Fin (d + 1), ⟪u, -EuclideanSpace.single r (1 : ℝ)⟫ = -u r := fun r ↦ by
      rw [inner_neg_right, hs1]
    simp_rw [hs1, hs2]
    interval_cases k
    · exact Finset.sum_eq_zero fun r _ ↦ by
        rw [Polynomial.sphericalGegenbauerPoly_eval_neg]; ring
    · simp_rw [Polynomial.sphericalGegenbauerPoly_two, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one, neg_sq, ← two_mul]
      have hnorm : ∑ r : Fin (d + 1), u r ^ 2 = 1 := by
        have hu : ‖u‖ ^ 2 = 1 := by
          rw [mem_sphere_zero_iff_norm.mp (crossPolytopeSphereConfig d i).property, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at hu
        simpa [Real.norm_eq_abs, sq_abs] using hu
      have hterm : ∀ r : Fin (d + 1),
          2 * ((((d + 1 : ℕ) : ℝ) * u r ^ 2 - 1) * (((d + 1 : ℕ) : ℝ) - 1)⁻¹) =
          (2 * (((d + 1 : ℕ) : ℝ) - 1)⁻¹ * ((d + 1 : ℕ) : ℝ)) * u r ^ 2 -
            2 * (((d + 1 : ℕ) : ℝ) - 1)⁻¹ := fun r ↦ by ring
      have hsum_eq : (∑ r : Fin (d + 1),
          2 * ((((d + 1 : ℕ) : ℝ) * u r ^ 2 - 1) * (((d + 1 : ℕ) : ℝ) - 1)⁻¹)) =
          2 * (((d + 1 : ℕ) : ℝ) - 1)⁻¹ *
            (((d + 1 : ℕ) : ℝ) * (∑ r : Fin (d + 1), u r ^ 2) - ((d + 1 : ℕ) : ℝ)) := by
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hsum_eq, hnorm, mul_one, sub_self, mul_zero]
    · exact Finset.sum_eq_zero fun r _ ↦ by
        rw [Polynomial.sphericalGegenbauerPoly_eval_neg]; ring
  · have hpair_eq : pairInnerProducts (crossPolytopeSphereConfig d) = {-1, 0} := by
      ext t
      simp only [mem_pairInnerProducts_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨i, j, hij, _, rfl⟩
        simp only [crossPolytopeSphereConfig]
        split_ifs with hi hj hj
        · right
          have hne : (⟨i.val, hi⟩ : Fin (d + 1)) ≠ ⟨j.val, hj⟩ := fun h ↦
            hij (Fin.ext (Fin.mk.inj h))
          simp [EuclideanSpace.inner_single_right, EuclideanSpace.single, hne]
        · by_cases heq : (⟨i.val, hi⟩ : Fin (d + 1)) = ⟨j.val - (d + 1), by omega⟩
          · left; simp [inner_neg_right, heq]
          · right
            simp [inner_neg_right, EuclideanSpace.inner_single_right, EuclideanSpace.single, heq]
        · by_cases heq : (⟨i.val - (d + 1), by omega⟩ : Fin (d + 1)) = ⟨j.val, hj⟩
          · left; simp [inner_neg_left, heq]
          · right
            simp [inner_neg_left, EuclideanSpace.inner_single_right, EuclideanSpace.single, heq]
        · right
          have hne : (⟨i.val - (d + 1), by omega⟩ : Fin (d + 1)) ≠ ⟨j.val - (d + 1), by omega⟩ :=
            fun h ↦ hij (Fin.ext (by have := Fin.mk.inj h; omega))
          simp [inner_neg_left, inner_neg_right, EuclideanSpace.inner_single_right,
            EuclideanSpace.single, hne]
      · rintro (rfl | rfl)
        · let i₀ : Fin (2 * (d + 1)) := ⟨0, by omega⟩
          let j₀ : Fin (2 * (d + 1)) := ⟨d + 1, by omega⟩
          have hij : i₀ ≠ j₀ := fun h ↦ by have := Fin.mk.inj h; omega
          refine ⟨i₀, j₀, hij, (injective_crossPolytopeSphereConfig d).ne hij, ?_⟩
          have hi₀ : i₀.val < d + 1 := by change 0 < d + 1; omega
          simp [crossPolytopeSphereConfig, hi₀, i₀, j₀, inner_neg_right]
        · let i₀ : Fin (2 * (d + 1)) := ⟨0, by omega⟩
          let j₁ : Fin (2 * (d + 1)) := ⟨1, by omega⟩
          have hij : i₀ ≠ j₁ := fun h ↦ by have := Fin.mk.inj h; omega
          refine ⟨i₀, j₁, hij, (injective_crossPolytopeSphereConfig d).ne hij, ?_⟩
          have hi₀ : i₀.val < d + 1 := by change 0 < d + 1; omega
          have hj₁ : j₁.val < d + 1 := by change 1 < d + 1; omega
          simp [crossPolytopeSphereConfig, hi₀, hj₁, i₀, j₁, EuclideanSpace.inner_single_right,
            EuclideanSpace.single]
    rw [hpair_eq, Finset.card_pair (by norm_num)]

private lemma deriv_props_of_completelyMonotoneOn_Ioc {f : ℝ → ℝ}
    (hf : TauCeti.CompletelyMonotoneOn f (Set.Ioc 0 4)) :
    (∀ u ∈ Set.Ioo (0 : ℝ) 4, deriv f u ≤ 0) ∧
      AntitoneOn f (Set.Ioc (0 : ℝ) 4) ∧
      (∀ r₁ ∈ Set.Ioo (0 : ℝ) 4, ∀ r ∈ Set.Ioc (0 : ℝ) 4,
        f r₁ + deriv f r₁ * (r - r₁) ≤ f r) := by
  have hs_ud : UniqueDiffOn ℝ (Set.Ioc (0 : ℝ) 4) := uniqueDiffOn_Ioc 0 4
  have hf_open : ContDiffOn ℝ ∞ f (Set.Ioo (0 : ℝ) 4) :=
    hf.contDiffOn.mono Set.Ioo_subset_Ioc_self
  have hiter_eq : ∀ (n : ℕ) {u : ℝ}, u ∈ Set.Ioo (0 : ℝ) 4 →
      iteratedDerivWithin n f (Set.Ioc (0 : ℝ) 4) u = iteratedDeriv n f u := fun n u hu ↦
    iteratedDerivWithin_eq_iteratedDeriv hs_ud
      ((hf_open.contDiffAt (isOpen_Ioo.mem_nhds hu)).of_le (by simp))
      (Set.Ioo_subset_Ioc_self hu)
  have hd1_nonpos : ∀ u ∈ Set.Ioo (0 : ℝ) 4, deriv f u ≤ 0 := fun u hu ↦ by
    have h := hf.neg_one_pow_mul_iteratedDerivWithin_nonneg hs_ud 1 (Set.Ioo_subset_Ioc_self hu)
    rw [hiter_eq 1 hu, pow_one, iteratedDeriv_one] at h
    linarith
  have hd2_nonneg : ∀ u ∈ Set.Ioo (0 : ℝ) 4, 0 ≤ deriv (deriv f) u := fun u hu ↦ by
    have h := hf.neg_one_pow_mul_iteratedDerivWithin_nonneg hs_ud 2 (Set.Ioo_subset_Ioc_self hu)
    rw [hiter_eq 2 hu, iteratedDeriv_eq_iterate] at h
    simpa using h
  have hderiv_smooth : ContDiffOn ℝ ∞ (deriv f) (Set.Ioo (0 : ℝ) 4) :=
    hf_open.deriv_of_isOpen isOpen_Ioo (by simp)
  have hmono_deriv : MonotoneOn (deriv f) (Set.Ioo (0 : ℝ) 4) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 4) hderiv_smooth.continuousOn ?_ ?_
    · rw [interior_Ioo]; exact hderiv_smooth.differentiableOn (by simp)
    · rw [interior_Ioo]; exact hd2_nonneg
  have hanti_f : AntitoneOn f (Set.Ioc (0 : ℝ) 4) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 4) hf.contDiffOn.continuousOn ?_ ?_
    · rw [interior_Ioc]; exact hf_open.differentiableOn (by simp)
    · rw [interior_Ioc]; exact hd1_nonpos
  refine ⟨hd1_nonpos, hanti_f, fun r₁ hr₁ r hr ↦ ?_⟩
  rcases lt_trichotomy r r₁ with hlt | rfl | hgt
  · have hsub_Icc : Set.Icc r r₁ ⊆ Set.Ioc (0 : ℝ) 4 := fun z hz ↦
      ⟨lt_of_lt_of_le hr.1 hz.1, hz.2.trans hr₁.2.le⟩
    have hsub_Ioo : Set.Ioo r r₁ ⊆ Set.Ioo (0 : ℝ) 4 := fun z hz ↦
      ⟨lt_trans hr.1 hz.1, lt_trans hz.2 hr₁.2⟩
    obtain ⟨ξ, hξ, hslope⟩ :=
      exists_deriv_eq_slope f hlt (hf.contDiffOn.continuousOn.mono hsub_Icc)
        ((hf_open.mono hsub_Ioo).differentiableOn (by simp))
    have hd_le : deriv f ξ ≤ deriv f r₁ := hmono_deriv (hsub_Ioo hξ) hr₁ hξ.2.le
    have heq := (eq_div_iff (sub_pos.mpr hlt).ne').mp hslope
    nlinarith [sub_pos.mpr hlt]
  · ring_nf; exact le_rfl
  · have hsub_Icc : Set.Icc r₁ r ⊆ Set.Ioc (0 : ℝ) 4 := fun z hz ↦
      ⟨lt_of_lt_of_le hr₁.1 hz.1, hz.2.trans hr.2⟩
    have hsub_Ioo : Set.Ioo r₁ r ⊆ Set.Ioo (0 : ℝ) 4 := fun z hz ↦
      ⟨lt_trans hr₁.1 hz.1, lt_of_lt_of_le hz.2 hr.2⟩
    obtain ⟨ξ, hξ, hslope⟩ :=
      exists_deriv_eq_slope f hgt (hf.contDiffOn.continuousOn.mono hsub_Icc)
        ((hf_open.mono hsub_Ioo).differentiableOn (by simp))
    have hd_le : deriv f r₁ ≤ deriv f ξ := hmono_deriv hr₁ (hsub_Ioo hξ) hξ.1.le
    have heq := (eq_div_iff (sub_pos.mpr hgt).ne').mp hslope
    nlinarith [sub_pos.mpr hgt]

/-- **$m = 1$ Cohn–Kumar Universal Optimality Base Case**: for $d \ge 1$, every sharp spherical
configuration $x : \mathrm{Fin}\,N \to S^d$ with $m = 1$ (equidistant spherical $1$-design, i.e.,
antipodal pair or regular simplex) minimizes `pairChordalEnergy f` among all injective $N$-point
configurations $y$ on $S^d$ for every potential $f$ completely monotone on $(0, 4]$. -/
theorem pairChordalEnergy_le_of_isSharpConfiguration_one {d N : ℕ} (hd : 1 ≤ d)
    {x y : Fin N → UnitSphere d} (hx : IsSharpConfiguration d 1 x) (hy : Function.Injective y)
    {f : ℝ → ℝ} (hf : TauCeti.CompletelyMonotoneOn f (Set.Ioc 0 4)) :
    pairChordalEnergy f x ≤ pairChordalEnergy f y := by
  obtain ⟨hd1_nonpos, hanti_f, htan⟩ := deriv_props_of_completelyMonotoneOn_Ioc hf
  obtain ⟨t₁, ht₁_eq⟩ := Finset.card_eq_one.mp hx.card_pairInnerProducts
  have ht₁_mem : t₁ ∈ Set.Ico (-1 : ℝ) 1 :=
    mem_Ico_of_mem_pairInnerProducts (ht₁_eq ▸ Finset.mem_singleton_self t₁)
  set r₁ : ℝ := 2 - 2 * t₁
  have hr₁_mem : r₁ ∈ Set.Ioc (0 : ℝ) 4 := ⟨by linarith [ht₁_mem.2], by linarith [ht₁_mem.1]⟩
  have hx_inner : ∀ ij ∈ (Finset.univ : Finset (Fin N)).offDiag, ⟪(x ij.1).val, (x ij.2).val⟫ =
      t₁ :=
    fun ij hij ↦ by
      have hne : ij.1 ≠ ij.2 := (Finset.mem_offDiag.mp hij).2.2
      have hmem : ⟪(x ij.1).val, (x ij.2).val⟫ ∈ pairInnerProducts x :=
        mem_pairInnerProducts_iff.mpr ⟨ij.1, ij.2, hne, hx.injective.ne hne, rfl⟩
      rwa [ht₁_eq, Finset.mem_singleton] at hmem
  by_cases hr₁4 : r₁ = 4
  · rw [pairChordalEnergy_eq_sum_inner, pairChordalEnergy_eq_sum_inner]
    refine Finset.sum_le_sum fun ij hij ↦ ?_
    have hy_mem := inner_mem_Ico_of_ne (hy.ne (Finset.mem_offDiag.mp hij).2.2)
    have hry_mem : 2 - 2 * ⟪(y ij.1).val, (y ij.2).val⟫ ∈ Set.Ioc (0 : ℝ) 4 :=
      ⟨by linarith [hy_mem.2], by linarith [hy_mem.1]⟩
    rw [hx_inner ij hij]
    change f r₁ ≤ f (2 - 2 * ⟪(y ij.1).val, (y ij.2).val⟫)
    rw [hr₁4]
    exact hanti_f hry_mem ⟨by norm_num, le_rfl⟩ hry_mem.2
  · have hr₁_open : r₁ ∈ Set.Ioo (0 : ℝ) 4 := ⟨hr₁_mem.1, lt_of_le_of_ne hr₁_mem.2 hr₁4⟩
    set a₀ : ℝ := f r₁ + 2 * deriv f r₁ * t₁
    set a₁ : ℝ := -2 * deriv f r₁
    let p : ℝ[X] := Polynomial.C a₀ * Polynomial.sphericalGegenbauerPoly ℝ (d + 1) 0 +
      Polynomial.C a₁ * Polynomial.sphericalGegenbauerPoly ℝ (d + 1) 1
    have hp_sum : p = ∑ k ∈ Finset.range (1 + 1),
        Polynomial.C (if k = 0 then a₀ else a₁) *
          Polynomial.sphericalGegenbauerPoly ℝ (d + 1) k := by
      simp [p, Finset.sum_range_succ]
    have hp_deg : p.natDegree ≤ 1 := by
      simp only [p, Polynomial.sphericalGegenbauerPoly_zero,
        Polynomial.sphericalGegenbauerPoly_one, mul_one]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact Polynomial.natDegree_mul_le.trans (by simp)
    have hp_nonneg : ∀ k : ℕ, 1 ≤ k → k ≤ 1 →
        0 ≤ Polynomial.sphericalGegenbauerCoeff (d + 1) p k := by
      intro k hk1 hk1'
      obtain rfl : k = 1 := by omega
      rw [Polynomial.sphericalGegenbauerCoeff_unique (by omega) hp_sum le_rfl]
      simp only [one_ne_zero, ↓reduceIte, a₁]
      linarith [hd1_nonpos r₁ hr₁_open]
    have hp_eval : ∀ t : ℝ, p.eval t = f r₁ + deriv f r₁ * ((2 - 2 * t) - r₁) := fun t ↦ by
      simp only [p, a₀, a₁, r₁, Polynomial.sphericalGegenbauerPoly_zero,
        Polynomial.sphericalGegenbauerPoly_one, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_X]
      ring
    rw [pairChordalEnergy_eq_sum_inner, pairChordalEnergy_eq_sum_inner]
    have hx_eq : (∑ ij ∈ Finset.univ.offDiag, f (2 - 2 * ⟪(x ij.1).val, (x ij.2).val⟫)) =
        ∑ ij ∈ Finset.univ.offDiag, p.eval ⟪(x ij.1).val, (x ij.2).val⟫ :=
      Finset.sum_congr rfl fun ij hij ↦ by
        rw [hx_inner ij hij, hp_eval t₁]
        change f r₁ = f r₁ + deriv f r₁ * (r₁ - r₁)
        ring
    have hy_le : (∑ ij ∈ Finset.univ.offDiag, p.eval ⟪(y ij.1).val, (y ij.2).val⟫) ≤
        ∑ ij ∈ Finset.univ.offDiag, f (2 - 2 * ⟪(y ij.1).val, (y ij.2).val⟫) :=
      Finset.sum_le_sum fun ij hij ↦ by
        have hy_mem := inner_mem_Ico_of_ne (hy.ne (Finset.mem_offDiag.mp hij).2.2)
        rw [hp_eval]
        exact htan r₁ hr₁_open _ ⟨by linarith [hy_mem.2], by linarith [hy_mem.1]⟩
    exact hx_eq.trans_le
      ((pairChordalEnergy_poly_le_of_gegenbauerCoeff_nonneg hd hx.isSphericalDesign
        hp_deg hp_nonneg y).trans hy_le)

private noncomputable def circleAntipodalConfig : Fin 2 → UnitSphere 1 :=
  ![⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩,
    ⟨-EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩]

private noncomputable def circleOrthogonalConfig : Fin 2 → UnitSphere 1 :=
  ![⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩,
    ⟨EuclideanSpace.single 1 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩]

private lemma injective_circleAntipodalConfig : Function.Injective circleAntipodalConfig := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exfalso
    have h0 := congrArg (fun z : UnitSphere 1 ↦ z.val 0) hij
    simp [circleAntipodalConfig, EuclideanSpace.single] at h0; linarith
  · exfalso
    have h0 := congrArg (fun z : UnitSphere 1 ↦ z.val 0) hij
    simp [circleAntipodalConfig, EuclideanSpace.single] at h0; linarith
  · rfl

private lemma injective_circleOrthogonalConfig : Function.Injective circleOrthogonalConfig := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exfalso
    have h0 := congrArg (fun z : UnitSphere 1 ↦ z.val 0) hij
    simp [circleOrthogonalConfig, EuclideanSpace.single] at h0
  · exfalso
    have h0 := congrArg (fun z : UnitSphere 1 ↦ z.val 0) hij
    simp [circleOrthogonalConfig, EuclideanSpace.single] at h0
  · rfl

private lemma isSharpConfiguration_circleAntipodalConfig :
    IsSharpConfiguration 1 1 circleAntipodalConfig := by
  refine ⟨injective_circleAntipodalConfig, ?_, ?_⟩
  · change IsSphericalDesign 1 1 circleAntipodalConfig
    rw [isSphericalDesign_iff_sum_sphericalGegenbauerPoly_eq_zero le_rfl (by omega)]
    intro k hk1 hk1'
    obtain rfl : k = 1 := by omega
    simp [Fin.sum_univ_two, circleAntipodalConfig]
  · have hpair : pairInnerProducts circleAntipodalConfig = {-1} := by
      ext t
      simp only [mem_pairInnerProducts_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨i, j, hij, _, rfl⟩
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · simp [circleAntipodalConfig]
        · simp [circleAntipodalConfig]
        · exact (hij rfl).elim
      · rintro rfl
        refine ⟨0, 1, by decide, injective_circleAntipodalConfig.ne (by decide), ?_⟩
        simp [circleAntipodalConfig]
    rw [hpair, Finset.card_singleton]

private lemma offDiag_fin_two_sum {g : Fin 2 × Fin 2 → ℝ} :
    ∑ ij ∈ (Finset.univ : Finset (Fin 2)).offDiag, g ij = g (0, 1) + g (1, 0) := by
  have hoff : (Finset.univ : Finset (Fin 2)).offDiag = {(0, 1), (1, 0)} := by decide
  rw [hoff, Finset.sum_pair (by decide)]

/-- **Sharpness of Complete Monotonicity**: without complete monotonicity of $f$ on $(0, 4]$, a
sharp $m = 1$ configuration on $S^1$ need not minimize `pairChordalEnergy f` among injective
$2$-point configurations. -/
theorem exists_not_pairChordalEnergy_le_of_not_completelyMonotone :
    ∃ (x y : Fin 2 → UnitSphere 1) (f : ℝ → ℝ),
      IsSharpConfiguration 1 1 x ∧ Function.Injective y ∧
        ¬ TauCeti.CompletelyMonotoneOn f (Set.Ioc 0 4) ∧
        pairChordalEnergy f y < pairChordalEnergy f x := by
  refine ⟨circleAntipodalConfig, circleOrthogonalConfig, fun r ↦ r,
    isSharpConfiguration_circleAntipodalConfig, injective_circleOrthogonalConfig, ?_, ?_⟩
  · intro hf
    have hs_ud : UniqueDiffOn ℝ (Set.Ioc (0 : ℝ) 4) := uniqueDiffOn_Ioc 0 4
    have hmem : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 4 := ⟨by norm_num, by norm_num⟩
    have h1 := hf.neg_one_pow_mul_iteratedDerivWithin_nonneg hs_ud 1 hmem
    have heq : iteratedDerivWithin 1 (fun r : ℝ ↦ r) (Set.Ioc (0 : ℝ) 4) 1 = 1 := by
      rw [iteratedDerivWithin_one]
      exact (hasDerivAt_id (1 : ℝ)).hasDerivWithinAt.derivWithin (hs_ud 1 hmem)
    rw [heq, pow_one] at h1
    linarith
  · rw [pairChordalEnergy_eq_sum_inner, pairChordalEnergy_eq_sum_inner, offDiag_fin_two_sum,
      offDiag_fin_two_sum]
    simp [circleAntipodalConfig, circleOrthogonalConfig, EuclideanSpace.inner_single_right,
      EuclideanSpace.single]

/-- **Sharpness of the Sharp-Configuration Hypothesis**: even for the completely monotone Gaussian
potential $f(r) = e^{-r}$ on $(0, 4]$, an injective $2$-point configuration on $S^1$ that is not a
sharp $m = 1$ configuration fails to minimize `pairChordalEnergy f`. -/
theorem exists_not_pairChordalEnergy_le_of_not_isSharpConfiguration :
    ∃ (x y : Fin 2 → UnitSphere 1) (f : ℝ → ℝ),
      Function.Injective x ∧ Function.Injective y ∧
        ¬ IsSharpConfiguration 1 1 x ∧
        TauCeti.CompletelyMonotoneOn f (Set.Ioc 0 4) ∧
        pairChordalEnergy f y < pairChordalEnergy f x := by
  refine ⟨circleOrthogonalConfig, circleAntipodalConfig, fun r ↦ Real.exp (-r),
    injective_circleOrthogonalConfig, injective_circleAntipodalConfig, ?_, ?_, ?_⟩
  · intro hx
    have hdes := (isSphericalDesign_iff_sum_sphericalGegenbauerPoly_eq_zero le_rfl (by omega)
      circleOrthogonalConfig).mp hx.isSphericalDesign 1 le_rfl le_rfl
    simp [Fin.sum_univ_two, circleOrthogonalConfig, EuclideanSpace.inner_single_right,
      EuclideanSpace.single] at hdes
  · have hcm : IsCompletelyMonotone (fun r : ℝ ↦ Real.exp (-r)) := by
      simpa using TauCeti.isCompletelyMonotone_exp_neg_mul (by norm_num : (0 : ℝ) ≤ 1)
    exact TauCeti.CompletelyMonotoneOn.of_contDiff (Real.contDiff_exp.comp contDiff_neg)
      fun n r hr ↦ hcm.isCompletelyMonotoneOnIoi.neg_one_pow_mul_iteratedDeriv_nonneg n hr.1
  · rw [pairChordalEnergy_eq_sum_inner, pairChordalEnergy_eq_sum_inner, offDiag_fin_two_sum,
      offDiag_fin_two_sum]
    have horth : ⟪(circleOrthogonalConfig 0).val, (circleOrthogonalConfig 1).val⟫ = 0 := by
      simp [circleOrthogonalConfig, EuclideanSpace.inner_single_right, EuclideanSpace.single]
    have horth' : ⟪(circleOrthogonalConfig 1).val, (circleOrthogonalConfig 0).val⟫ = 0 := by
      rw [real_inner_comm, horth]
    have hant : ⟪(circleAntipodalConfig 0).val, (circleAntipodalConfig 1).val⟫ = -1 := by
      simp [circleAntipodalConfig]
    have hant' : ⟪(circleAntipodalConfig 1).val, (circleAntipodalConfig 0).val⟫ = -1 := by
      rw [real_inner_comm, hant]
    rw [horth, horth', hant, hant']
    have hexp : Real.exp (-4 : ℝ) < Real.exp (-2 : ℝ) := Real.exp_lt_exp.mpr (by norm_num)
    norm_num
    linarith

end Quadrature
