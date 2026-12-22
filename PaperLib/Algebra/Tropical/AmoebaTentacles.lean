/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Tropical.Amoeba
public import PaperLib.Algebra.Tropical.NewtonPolytope
public import PaperLib.Algebra.Tropical.Patchworking
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Caratheodory

/-!
# Amoeba Recession Directions, Exposed Faces, and the Bergman–GKZ Tentacle Theorem

This module develops logarithmic limit (recession) directions of complex torus subvarieties,
linear-pairing exposed faces and edge outer normals of multivariate Newton polytopes, and the
Bergman–Gelfand–Kapranov–Zelevinsky (GKZ) tentacle theorem identifying the recession directions and
unit tentacle directions of a bivariate complex polynomial zero locus with the edge outer normals of
its Newton polygon, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Affine Polynomial Zero Loci (`MvPolynomial.polyZeroLocus`)**:
   `p.polyZeroLocus = {z | MvPolynomial.eval z p = 0}` with `polyZeroLocus_zero`,
   `polyZeroLocus_C_of_ne_zero`, and torus disjointness
   `disjoint_polyZeroLocus_monomial_algebraicTorus`.
2. **Parametrized Torus Logarithms, Recession Directions, and Unit Tentacles**:
   `Complex.paramTorusLog t z i = Real.logb t ‖z i‖`, `Complex.recessionDir V` (limits of
   `paramTorusLog (t n) (z n)` along `t n → atTop`, `1 < t n`, `z n ∈ V ∩ algebraicTorus ι`),
   and `Complex.unitTentacleDirections V` on `EuclideanSpace ℝ (Fin n)`.
3. **Maximum Linear Pairings, Exposed Faces, and Edge Outer Normals**:
   Guarded `MvPolynomial.maxLinearPairing`, compact convex `MvPolynomial.exposedFace` with
   `exposedFace_eq_convexHull_active`, and `MvPolynomial.IsEdgeOuterNormal` /
   `MvPolynomial.IsUnitEdgeOuterNormal` in `Fin 2`, with
   `polytopeDim_exposedFace_eq_one_of_isEdgeOuterNormal`.
4. **Bergman–GKZ Bivariate Tentacle Theorem and Witnesses**:
   `MvPolynomial.recessionDir_polyZeroLocus_eq_edgeOuterNormals` and
   `MvPolynomial.unitTentacleDirections_polyZeroLocus_eq_unitEdgeOuterNormals` for nonzero
   `p : MvPolynomial (Fin 2) ℂ` via an elementary root-proximity bound on
   `Q_t(z) = t^(-M) p(z t^(w₀), t^(w₁))`, plus the planar tropical line witness `1 + X 0 + X 1`
   and the `p = 0` sharpness counterexample.

## Main definitions

* `MvPolynomial.polyZeroLocus`: affine zero locus `{z | MvPolynomial.eval z p = 0}` of a
  multivariate polynomial.
* `Complex.paramTorusLog`: base-`t` coordinatewise logarithmic map on `ι → ℂ`.
* `Complex.recessionDir`: logarithmic recession (tentacle) directions of a subset of `ι → ℂ`.
* `Complex.unitTentacleDirections`: unit tentacle directions in `EuclideanSpace ℝ (Fin n)`.
* `MvPolynomial.maxLinearPairing`: maximum linear pairing of a weight vector against `p.support`.
* `MvPolynomial.exposedFace`: exposed face of `p.newtonPolytope` in a given direction.
* `MvPolynomial.IsEdgeOuterNormal`, `MvPolynomial.IsUnitEdgeOuterNormal`: edge outer normals and
  unit edge outer normals of a bivariate Newton polygon.

## Main results

* `MvPolynomial.polyZeroLocus_zero`, `MvPolynomial.polyZeroLocus_C_of_ne_zero`,
  `MvPolynomial.disjoint_polyZeroLocus_monomial_algebraicTorus`
* `Complex.paramTorusLog_eq_inv_log_smul_torusLog`, `Complex.recessionDir_mono`,
  `Complex.recessionDir_smul_pos`, `Complex.recessionDir_empty`, `Complex.recessionDir_univ`
* `MvPolynomial.dotProduct_le_maxLinearPairing_of_mem_support`,
  `MvPolynomial.dotProduct_le_maxLinearPairing_of_mem_newtonPolytope`,
  `MvPolynomial.exists_mem_support_dotProduct_eq_maxLinearPairing`
* `MvPolynomial.convex_exposedFace`, `MvPolynomial.isCompact_exposedFace`,
  `MvPolynomial.exposedFace_subset_newtonPolytope`, `MvPolynomial.exposedFace_eq_convexHull_active`
* `MvPolynomial.isEdgeOuterNormal_iff_exists_two_support`,
  `MvPolynomial.polytopeDim_exposedFace_eq_one_of_isEdgeOuterNormal`,
  `MvPolynomial.isEdgeOuterNormal_smul_pos`, `MvPolynomial.not_isEdgeOuterNormal_zero`,
  `MvPolynomial.not_isEdgeOuterNormal_monomial`
* `MvPolynomial.recessionDir_polyZeroLocus_eq_edgeOuterNormals`,
  `MvPolynomial.unitTentacleDirections_polyZeroLocus_eq_unitEdgeOuterNormals`
* `MvPolynomial.isEdgeOuterNormal_tropicalLine_iff`,
  `MvPolynomial.recessionDir_polyZeroLocus_tropicalLine_iff`,
  `MvPolynomial.exists_tropicalLine_tentacleDirections`,
  `MvPolynomial.exists_zero_recessionDir_not_isEdgeOuterNormal`

## References

* G. M. Bergman, *The logarithmic limit-set of an algebraic variety*, Trans. Amer. Math. Soc.
  **157** (1971), 459–469, `doi:10.1090/s0002-9947-1971-0280489-8`.
* I. M. Gelfand, M. M. Kapranov, and A. V. Zelevinsky, *Discriminants, Resultants, and
  Multidimensional Determinants*, Birkhäuser, Boston, 1994, `doi:10.1007/978-0-8176-4771-1`.
* D. Maclagan and B. Sturmfels, *Introduction to Tropical Geometry*, Graduate Studies in
  Mathematics, Vol. 161, Amer. Math. Soc., 2015, `doi:10.1090/gsm/161`.
* Ayan Banerjee, Rimika Jaiswal, Madhusudan Manjunath, Awadhesh Narayan, *A Tropical Geometric
  Approach To Exceptional Points*, arXiv:2301.13485 (2023) (source licensed under CC BY 4.0).

## Tags

tropical geometry, amoeba, tentacle direction, recession direction, Newton polytope, exposed face
-/

public section

open scoped Finset Polynomial

/-! ### Affine zero loci of multivariate polynomials -/

namespace MvPolynomial

section ZeroLocus

variable {ι R : Type*}

/-- The affine zero locus `V(p) = {z : ι → R | MvPolynomial.eval z p = 0}` of `p`. -/
@[expose] def polyZeroLocus [CommSemiring R] (p : MvPolynomial ι R) : Set (ι → R) :=
  {z | MvPolynomial.eval z p = 0}

/-- Explicit defining formula for `MvPolynomial.polyZeroLocus`. -/
theorem polyZeroLocus_def [CommSemiring R] (p : MvPolynomial ι R) :
    p.polyZeroLocus = {z : ι → R | MvPolynomial.eval z p = 0} := rfl

/-- Membership in `MvPolynomial.polyZeroLocus` holds iff `MvPolynomial.eval z p = 0`. -/
@[simp, grind =] theorem mem_polyZeroLocus_iff [CommSemiring R] {p : MvPolynomial ι R}
    {z : ι → R} :
    z ∈ p.polyZeroLocus ↔ MvPolynomial.eval z p = 0 := Iff.rfl

/-- The affine zero locus of the zero polynomial is `Set.univ`. -/
@[simp] theorem polyZeroLocus_zero [CommSemiring R] :
    (0 : MvPolynomial ι R).polyZeroLocus = Set.univ := by ext z; simp

/-- The affine zero locus of a nonzero constant polynomial `C c` is empty. -/
theorem polyZeroLocus_C_of_ne_zero [CommSemiring R] {c : R} (hc : c ≠ 0) :
    (C c : MvPolynomial ι R).polyZeroLocus = ∅ := by ext z; simp [hc]

/-- The affine zero locus of any nonzero complex monomial `monomial u c` is disjoint from
`Complex.algebraicTorus ι`. -/
theorem disjoint_polyZeroLocus_monomial_algebraicTorus (u : ι →₀ ℕ) {c : ℂ} (hc : c ≠ 0) :
    Disjoint (monomial u c : MvPolynomial ι ℂ).polyZeroLocus (Complex.algebraicTorus ι) := by
  rw [Set.disjoint_left]
  intro z hz0 hzT
  rw [mem_polyZeroLocus_iff, eval_monomial] at hz0
  exact mul_ne_zero hc (Finsupp.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hzT i)) hz0

end ZeroLocus

end MvPolynomial

/-! ### Parametrized torus logarithms, recession directions, and unit tentacle directions -/

namespace Complex

section RecessionDirections

variable {ι : Type*} {n : ℕ}

/-- Base-`t` coordinatewise logarithmic map `fun i ↦ Real.logb t ‖z i‖` on `ι → ℂ`. -/
@[expose] noncomputable def paramTorusLog (t : ℝ) (z : ι → ℂ) : ι → ℝ :=
  fun i ↦ Real.logb t ‖z i‖

/-- Explicit defining formula for `Complex.paramTorusLog`. -/
theorem paramTorusLog_def (t : ℝ) (z : ι → ℂ) :
    paramTorusLog t z = fun i ↦ Real.logb t ‖z i‖ := rfl

/-- Coordinatewise evaluation formula for `Complex.paramTorusLog`. -/
@[simp, grind =] theorem paramTorusLog_apply (t : ℝ) (z : ι → ℂ) (i : ι) :
    paramTorusLog t z i = Real.logb t ‖z i‖ := rfl

/-- Relationship between `Complex.paramTorusLog` and `Complex.torusLog`:
`paramTorusLog t z = (Real.log t)⁻¹ • torusLog z`. -/
theorem paramTorusLog_eq_inv_log_smul_torusLog (t : ℝ) (z : ι → ℂ) :
    paramTorusLog t z = (Real.log t)⁻¹ • torusLog z := by
  ext i; simp [Real.logb, div_eq_inv_mul]

private lemma paramTorusLog_rpow_base {t c : ℝ} (ht : 1 < t) (z : ι → ℂ) :
    paramTorusLog (t ^ c⁻¹) z = c • paramTorusLog t z := by
  ext i
  simp only [paramTorusLog_apply, Pi.smul_apply, smul_eq_mul, Real.logb,
    Real.log_rpow (by linarith : 0 < t), div_eq_inv_mul, mul_inv, inv_inv]; ring

/-- The *recession direction set* of `V : Set (ι → ℂ)`, consisting of all nonzero vectors
`w : ι → ℝ` realized as limits of `paramTorusLog (t n) (z n)` along sequences `t n → atTop` with
`1 < t n` and `z n ∈ V ∩ algebraicTorus ι`. -/
@[expose] def recessionDir (V : Set (ι → ℂ)) : Set (ι → ℝ) :=
  {w : ι → ℝ | w ≠ 0 ∧ ∃ (t : ℕ → ℝ) (z : ℕ → ι → ℂ),
    Filter.Tendsto t Filter.atTop Filter.atTop ∧ (∀ n, 1 < t n) ∧
    (∀ n, z n ∈ V ∩ algebraicTorus ι) ∧
    Filter.Tendsto (fun n ↦ paramTorusLog (t n) (z n)) Filter.atTop (nhds w)}

/-- Explicit defining formula for `Complex.recessionDir`. -/
theorem recessionDir_def (V : Set (ι → ℂ)) : recessionDir V = {w : ι → ℝ | w ≠ 0 ∧
    ∃ (t : ℕ → ℝ) (z : ℕ → ι → ℂ), Filter.Tendsto t Filter.atTop Filter.atTop ∧
      (∀ n, 1 < t n) ∧ (∀ n, z n ∈ V ∩ algebraicTorus ι) ∧
      Filter.Tendsto (fun n ↦ paramTorusLog (t n) (z n)) Filter.atTop (nhds w)} := rfl

/-- Membership characterization for `Complex.recessionDir`. -/
@[grind =] theorem mem_recessionDir_iff {V : Set (ι → ℂ)} {w : ι → ℝ} : w ∈ recessionDir V ↔
    w ≠ 0 ∧ ∃ (t : ℕ → ℝ) (z : ℕ → ι → ℂ), Filter.Tendsto t Filter.atTop Filter.atTop ∧
      (∀ n, 1 < t n) ∧ (∀ n, z n ∈ V ∩ algebraicTorus ι) ∧
      Filter.Tendsto (fun n ↦ paramTorusLog (t n) (z n)) Filter.atTop (nhds w) := Iff.rfl

/-- Monotonicity of `Complex.recessionDir` under set inclusion. -/
theorem recessionDir_mono {U V : Set (ι → ℂ)} (h : U ⊆ V) :
    recessionDir U ⊆ recessionDir V := by
  rintro w ⟨hw, t, z, ht_top, ht_gt, hz, hlim⟩
  exact ⟨hw, t, z, ht_top, ht_gt, fun n ↦ ⟨h (hz n).1, (hz n).2⟩, hlim⟩

/-- Positive scalar invariance of `Complex.recessionDir`: if `0 < c` and `w ∈ recessionDir V`,
then `c • w ∈ recessionDir V`. -/
theorem recessionDir_smul_pos {V : Set (ι → ℂ)} {w : ι → ℝ} {c : ℝ} (hc : 0 < c)
    (hw : w ∈ recessionDir V) : c • w ∈ recessionDir V := by
  rcases mem_recessionDir_iff.mp hw with ⟨hw_ne, t, z, ht_top, ht_gt, hz, hlim⟩
  refine ⟨smul_ne_zero hc.ne' hw_ne, fun n ↦ (t n) ^ c⁻¹, z,
    (tendsto_rpow_atTop (inv_pos.mpr hc)).comp ht_top,
    fun n ↦ Real.one_lt_rpow (ht_gt n) (inv_pos.mpr hc), hz, ?_⟩
  rw [show (fun n ↦ paramTorusLog ((t n) ^ c⁻¹) (z n)) = fun n ↦ c • paramTorusLog (t n) (z n) from
    funext fun n ↦ paramTorusLog_rpow_base (ht_gt n) (z n)]
  exact hlim.const_smul c

/-- The recession direction set of the empty set is empty. -/
@[simp] theorem recessionDir_empty : recessionDir (∅ : Set (ι → ℂ)) = ∅ := by
  ext w; simp [mem_recessionDir_iff]

/-- The recession direction set of `Set.univ : Set (ι → ℂ)` is `{w : ι → ℝ | w ≠ 0}`. -/
@[simp] theorem recessionDir_univ :
    recessionDir (Set.univ : Set (ι → ℂ)) = {w : ι → ℝ | w ≠ 0} := by
  ext w; rw [mem_recessionDir_iff, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ h.1, fun hw ↦ ⟨hw, fun m ↦ Real.exp ((m : ℝ) + 1),
    fun m i ↦ (Real.exp (((m : ℝ) + 1) * w i) : ℂ), Real.tendsto_exp_atTop.comp
      (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop),
    fun m ↦ Real.one_lt_exp_iff.mpr (by positivity), fun m ↦ ⟨Set.mem_univ _,
      (mem_algebraicTorus_iff).mpr fun i ↦ ofReal_ne_zero.mpr (Real.exp_ne_zero _)⟩, ?_⟩⟩
  rw [show (fun m : ℕ ↦ paramTorusLog (Real.exp ((m : ℝ) + 1))
      (fun i ↦ (Real.exp (((m : ℝ) + 1) * w i) : ℂ))) = fun _ ↦ w from funext fun m ↦
    funext fun i ↦ by rw [paramTorusLog_apply, Real.logb, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.log_exp, Real.log_exp,
      mul_div_cancel_left₀ _ (by positivity)]]
  exact tendsto_const_nhds

/-- The *unit tentacle directions* of `V : Set (Fin n → ℂ)`, consisting of unit vectors in
`EuclideanSpace ℝ (Fin n)` whose underlying vectors in `Fin n → ℝ` lie in `recessionDir V`. -/
@[expose] def unitTentacleDirections (V : Set (Fin n → ℂ)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {w | ‖w‖ = 1 ∧ (w : Fin n → ℝ) ∈ recessionDir V}

/-- Explicit defining formula for `Complex.unitTentacleDirections`. -/
theorem unitTentacleDirections_def (V : Set (Fin n → ℂ)) :
    unitTentacleDirections V =
      {w : EuclideanSpace ℝ (Fin n) | ‖w‖ = 1 ∧ (w : Fin n → ℝ) ∈ recessionDir V} := rfl

/-- Membership characterization for `Complex.unitTentacleDirections`. -/
@[simp, grind =] theorem mem_unitTentacleDirections_iff {V : Set (Fin n → ℂ)}
    {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ unitTentacleDirections V ↔ ‖w‖ = 1 ∧ (w : Fin n → ℝ) ∈ recessionDir V := Iff.rfl

end RecessionDirections

end Complex

/-! ### Maximum linear pairings, exposed faces, and edge outer normals -/

namespace MvPolynomial

section ExposedFaces

variable {ι R : Type*} [Fintype ι] [CommSemiring R]

/-- Maximum linear pairing `max_{u ∈ p.support} ⟨w, exponentCast u⟩` of a weight vector
`w : ι → ℝ` against the support of `p : MvPolynomial ι R` (guarded to `0` when `p = 0`). -/
@[expose] noncomputable def maxLinearPairing (p : MvPolynomial ι R) (w : ι → ℝ) : ℝ := by
  classical exact if hp : p = 0 then 0
    else p.support.sup' (support_nonempty.mpr hp) (fun u ↦ dotProduct w (exponentCast u))

/-- Explicit defining formula for `MvPolynomial.maxLinearPairing`. -/
theorem maxLinearPairing_def (p : MvPolynomial ι R) (w : ι → ℝ) : p.maxLinearPairing w = by
    classical exact if hp : p = 0 then 0
      else p.support.sup' (support_nonempty.mpr hp) (fun u ↦ dotProduct w (exponentCast u)) := rfl

/-- The maximum linear pairing of the zero polynomial is `0`. -/
@[simp] theorem maxLinearPairing_zero (w : ι → ℝ) :
    (0 : MvPolynomial ι R).maxLinearPairing w = 0 := by classical simp [maxLinearPairing]

private lemma maxLinearPairing_eq_sup' {p : MvPolynomial ι R} (hp : p ≠ 0) (w : ι → ℝ) :
    p.maxLinearPairing w =
      p.support.sup' (support_nonempty.mpr hp) (fun u ↦ dotProduct w (exponentCast u)) := by
  classical simp [maxLinearPairing, hp]

/-- Every support exponent `u ∈ p.support` satisfies
`dotProduct w (exponentCast u) ≤ p.maxLinearPairing w`. -/
theorem dotProduct_le_maxLinearPairing_of_mem_support {p : MvPolynomial ι R} {u : ι →₀ ℕ}
    (hu : u ∈ p.support) (w : ι → ℝ) :
    dotProduct w (exponentCast u) ≤ p.maxLinearPairing w := by
  rw [maxLinearPairing_eq_sup' (support_nonempty.mp ⟨u, hu⟩)]
  exact Finset.le_sup' (fun v ↦ dotProduct w (exponentCast v)) hu

/-- Every point `x ∈ p.newtonPolytope` satisfies `dotProduct w x ≤ p.maxLinearPairing w`. -/
theorem dotProduct_le_maxLinearPairing_of_mem_newtonPolytope {p : MvPolynomial ι R} {x : ι → ℝ}
    (hx : x ∈ p.newtonPolytope) (w : ι → ℝ) : dotProduct w x ≤ p.maxLinearPairing w := by
  have hconv : Convex ℝ {y : ι → ℝ | dotProduct w y ≤ p.maxLinearPairing w} := by
    intro a ha b hb s t hs ht hst
    simp only [Set.mem_ofPred_eq, dotProduct_add, dotProduct_smul, smul_eq_mul] at ha hb ⊢
    calc s * dotProduct w a + t * dotProduct w b
        ≤ s * p.maxLinearPairing w + t * p.maxLinearPairing w :=
          add_le_add (mul_le_mul_of_nonneg_left ha hs) (mul_le_mul_of_nonneg_left hb ht)
      _ = p.maxLinearPairing w := by rw [← add_mul, hst, one_mul]
  rw [newtonPolytope_def] at hx
  refine convexHull_min ?_ hconv hx; rintro y ⟨u, hu, rfl⟩
  exact dotProduct_le_maxLinearPairing_of_mem_support hu w

/-- For every nonzero `p : MvPolynomial ι R` and `w : ι → ℝ`, some support exponent `u ∈ p.support`
attains `dotProduct w (exponentCast u) = p.maxLinearPairing w`. -/
theorem exists_mem_support_dotProduct_eq_maxLinearPairing {p : MvPolynomial ι R} (hp : p ≠ 0)
    (w : ι → ℝ) : ∃ u ∈ p.support, dotProduct w (exponentCast u) = p.maxLinearPairing w := by
  obtain ⟨u, hu, hmax⟩ := p.support.exists_max_image (fun v ↦ dotProduct w (exponentCast v))
    (support_nonempty.mpr hp)
  exact ⟨u, hu, le_antisymm (dotProduct_le_maxLinearPairing_of_mem_support hu w)
    ((maxLinearPairing_eq_sup' hp w).symm ▸ Finset.sup'_le (support_nonempty.mpr hp) _ hmax)⟩

private lemma maxLinearPairing_smul_pos (p : MvPolynomial ι R) (w : ι → ℝ) {c : ℝ} (hc : 0 < c) :
    p.maxLinearPairing (c • w) = c * p.maxLinearPairing w := by
  by_cases hp : p = 0
  · subst hp; simp
  · obtain ⟨u, hu, hmax⟩ := exists_mem_support_dotProduct_eq_maxLinearPairing hp w
    refine le_antisymm ?_ ?_
    · rw [maxLinearPairing_eq_sup' hp]
      refine Finset.sup'_le (support_nonempty.mpr hp) _ fun v hv ↦ ?_
      rw [smul_dotProduct, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (dotProduct_le_maxLinearPairing_of_mem_support hv w) hc.le
    · rw [← hmax, ← smul_eq_mul, ← smul_dotProduct]
      exact dotProduct_le_maxLinearPairing_of_mem_support hu (c • w)

/-- The *exposed face* `F_w(p) = {x ∈ p.newtonPolytope | ⟨w, x⟩ = p.maxLinearPairing w}` of the
Newton polytope of `p : MvPolynomial ι R` in direction `w : ι → ℝ`. -/
@[expose] noncomputable def exposedFace (p : MvPolynomial ι R) (w : ι → ℝ) : Set (ι → ℝ) :=
  {x ∈ p.newtonPolytope | dotProduct w x = p.maxLinearPairing w}

/-- Explicit defining formula for `MvPolynomial.exposedFace`. -/
theorem exposedFace_def (p : MvPolynomial ι R) (w : ι → ℝ) :
    p.exposedFace w = {x ∈ p.newtonPolytope | dotProduct w x = p.maxLinearPairing w} := rfl

/-- Membership characterization for `MvPolynomial.exposedFace`. -/
@[simp, grind =] theorem mem_exposedFace_iff {p : MvPolynomial ι R} {w x : ι → ℝ} :
    x ∈ p.exposedFace w ↔ x ∈ p.newtonPolytope ∧ dotProduct w x = p.maxLinearPairing w :=
  Iff.rfl

/-- Every exposed face `p.exposedFace w` is contained in `p.newtonPolytope`. -/
theorem exposedFace_subset_newtonPolytope (p : MvPolynomial ι R) (w : ι → ℝ) :
    p.exposedFace w ⊆ p.newtonPolytope := fun _ hx ↦ hx.1

/-- Every exposed face `p.exposedFace w` is convex over `ℝ`. -/
theorem convex_exposedFace (p : MvPolynomial ι R) (w : ι → ℝ) : Convex ℝ (p.exposedFace w) := by
  intro a ha b hb s t hs ht hst
  refine ⟨p.convex_newtonPolytope ha.1 hb.1 hs ht hst, ?_⟩
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, ha.2, hb.2, ← add_mul, hst, one_mul]

/-- Every exposed face `p.exposedFace w` is compact in the product topology on `ι → ℝ`. -/
theorem isCompact_exposedFace (p : MvPolynomial ι R) (w : ι → ℝ) : IsCompact (p.exposedFace w) :=
  p.isCompact_newtonPolytope.inter_right (isClosed_eq (continuous_finsetSum Finset.univ
    fun i _ ↦ continuous_const.mul (continuous_apply i)) continuous_const)

/-- **Active-Vertex Convex Hull Theorem**: the exposed face `p.exposedFace w` equals the convex
hull of `{x ∈ p.exponentSupport | dotProduct w x = p.maxLinearPairing w}`. -/
theorem exposedFace_eq_convexHull_active (p : MvPolynomial ι R) (w : ι → ℝ) : p.exposedFace w =
    convexHull ℝ {x ∈ p.exponentSupport | dotProduct w x = p.maxLinearPairing w} := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (convexHull_min
    (fun _ ⟨hs, hd⟩ ↦ ⟨p.subset_newtonPolytope hs, hd⟩) (p.convex_exposedFace w))
  obtain ⟨κ, _, z, c, hz_sub, _, hc_pos, hc_sum, hc_eq⟩ :=
    eq_pos_convex_span_of_mem_convexHull (by simpa [newtonPolytope_def] using hx.1)
  have hdot : ∑ i : κ, c i * dotProduct w (z i) = p.maxLinearPairing w := by
    simp_rw [← smul_eq_mul, ← dotProduct_smul]; rw [← dotProduct_sum, hc_eq, hx.2]
  have hsum_zero : ∑ i : κ, c i * (p.maxLinearPairing w - dotProduct w (z i)) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hc_sum, one_mul, hdot, sub_self]
  have hzero_all := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hc_pos i).le
    (sub_nonneg.mpr (dotProduct_le_maxLinearPairing_of_mem_newtonPolytope
      (p.subset_newtonPolytope (hz_sub ⟨i, rfl⟩)) w))).mp hsum_zero
  have hz_act : ∀ i : κ,
      z i ∈ {y ∈ p.exponentSupport | dotProduct w y = p.maxLinearPairing w} := fun i ↦
    ⟨hz_sub ⟨i, rfl⟩, ((mul_eq_zero.mp (hzero_all i (Finset.mem_univ i))).resolve_left
      (hc_pos i).ne' |> sub_eq_zero.mp).symm⟩
  exact convexHull_mono (Set.range_subset_iff.mpr hz_act) (hc_eq ▸
    (convex_convexHull ℝ _).sum_mem (fun i _ ↦ (hc_pos i).le) hc_sum
      fun i _ ↦ subset_convexHull ℝ _ ⟨i, rfl⟩)

private lemma exposedFace_smul_pos (p : MvPolynomial ι R) (w : ι → ℝ) {c : ℝ} (hc : 0 < c) :
    p.exposedFace (c • w) = p.exposedFace w := by
  ext x
  simp only [mem_exposedFace_iff, smul_dotProduct, smul_eq_mul, maxLinearPairing_smul_pos p w hc]
  exact and_congr_right fun _ ↦ mul_left_cancel_iff_of_pos hc

end ExposedFaces

section EdgeOuterNormals

variable {R : Type*} [CommSemiring R]

/-- A vector `w : Fin 2 → ℝ` is an *edge outer normal* of `p : MvPolynomial (Fin 2) R` if `w ≠ 0`
and its exposed face `p.exposedFace w` is not a subsingleton. -/
@[expose] def IsEdgeOuterNormal (p : MvPolynomial (Fin 2) R) (w : Fin 2 → ℝ) : Prop :=
  w ≠ 0 ∧ ¬ (p.exposedFace w).Subsingleton

/-- Explicit defining formula for `MvPolynomial.IsEdgeOuterNormal`. -/
theorem isEdgeOuterNormal_def (p : MvPolynomial (Fin 2) R) (w : Fin 2 → ℝ) :
    p.IsEdgeOuterNormal w = (w ≠ 0 ∧ ¬ (p.exposedFace w).Subsingleton) := rfl

/-- Membership-style characterization of `MvPolynomial.IsEdgeOuterNormal`. -/
@[grind =] theorem isEdgeOuterNormal_iff {p : MvPolynomial (Fin 2) R} {w : Fin 2 → ℝ} :
    p.IsEdgeOuterNormal w ↔ w ≠ 0 ∧ ¬ (p.exposedFace w).Subsingleton := Iff.rfl

private lemma subsingleton_convexHull_of_subsingleton {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hS : S.Subsingleton) : (convexHull ℝ S).Subsingleton := by
  rcases hS.eq_empty_or_singleton with rfl | ⟨x, rfl⟩ <;> simp

/-- Support characterization of `MvPolynomial.IsEdgeOuterNormal`: `p.IsEdgeOuterNormal w` holds iff
`w ≠ 0` and there exist two distinct exponents `u₁, u₂ ∈ p.support` both attaining
`p.maxLinearPairing w`. -/
theorem isEdgeOuterNormal_iff_exists_two_support {p : MvPolynomial (Fin 2) R} {w : Fin 2 → ℝ} :
    p.IsEdgeOuterNormal w ↔ w ≠ 0 ∧ ∃ u₁ ∈ p.support, ∃ u₂ ∈ p.support, u₁ ≠ u₂ ∧
      dotProduct w (exponentCast u₁) = p.maxLinearPairing w ∧
      dotProduct w (exponentCast u₂) = p.maxLinearPairing w := by
  rw [isEdgeOuterNormal_iff, and_congr_right_iff]; intro _; rw [exposedFace_eq_convexHull_active]
  refine ⟨fun hnot ↦ ?_, fun ⟨u₁, hu₁, u₂, hu₂, hu_ne, hd₁, hd₂⟩ hsub ↦ hu_ne
    (exponentCast_injective (hsub (subset_convexHull ℝ _ ⟨(exponentCast_mem_exponentSupport_iff).mpr
      hu₁, hd₁⟩) (subset_convexHull ℝ _ ⟨(exponentCast_mem_exponentSupport_iff).mpr hu₂, hd₂⟩)))⟩
  rcases Set.not_subsingleton_iff.mp fun hsub ↦
      hnot (subsingleton_convexHull_of_subsingleton hsub) with
    ⟨_, ⟨hx₁_s, hx₁_d⟩, _, ⟨hx₂_s, hx₂_d⟩, hx_ne⟩
  rcases (mem_exponentSupport_iff).mp hx₁_s with ⟨u₁, hu₁, rfl⟩
  rcases (mem_exponentSupport_iff).mp hx₂_s with ⟨u₂, hu₂, rfl⟩
  exact ⟨u₁, hu₁, u₂, hu₂, fun heq ↦ hx_ne (heq ▸ rfl), hx₁_d, hx₂_d⟩

/-- Every exposed face of `p : MvPolynomial (Fin 2) R` in an edge outer normal direction `w` has
polytope dimension `1`. -/
theorem polytopeDim_exposedFace_eq_one_of_isEdgeOuterNormal {p : MvPolynomial (Fin 2) R}
    {w : Fin 2 → ℝ} (hw : p.IsEdgeOuterNormal w) :
    TropicalPolynomial.polytopeDim (p.exposedFace w) = 1 := by
  rw [TropicalPolynomial.polytopeDim_eq_finrank_vectorSpan]
  have hge1 : 1 ≤ Module.finrank ℝ (vectorSpan ℝ (p.exposedFace w)) := by
    by_contra hlt
    have hbot : vectorSpan ℝ (p.exposedFace w) = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    refine hw.2 fun x hx y hy ↦ ?_
    have hv : x -ᵥ y ∈ vectorSpan ℝ (p.exposedFace w) := vsub_mem_vectorSpan ℝ hx hy
    rwa [hbot, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hv
  have hle1 : Module.finrank ℝ (vectorSpan ℝ (p.exposedFace w)) ≤ 1 := by
    let φ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
      ⟨⟨dotProduct w, dotProduct_add w⟩, fun c x ↦ dotProduct_smul c w x⟩
    have hle_ker : vectorSpan ℝ (p.exposedFace w) ≤ LinearMap.ker φ := by
      rw [vectorSpan_def, Submodule.span_le]; rintro v ⟨x, hx, y, hy, rfl⟩
      change dotProduct w (x -ᵥ y) = 0; rw [vsub_eq_sub, dotProduct_sub, hx.2, hy.2, sub_self]
    have hsurj : Function.Surjective φ := by
      obtain ⟨i, hi⟩ : ∃ i : Fin 2, w i ≠ 0 := by
        by_contra hall; push Not at hall; exact hw.1 (funext hall)
      refine fun r ↦ ⟨fun j ↦ if j = i then r / w i else 0, ?_⟩
      change dotProduct w (fun j ↦ if j = i then r / w i else 0) = r
      rw [dotProduct, Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj])
        (fun hnot ↦ absurd (Finset.mem_univ i) hnot)]; simp [mul_div_cancel₀ _ hi]
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_fin_fun] at hrk
    exact (Submodule.finrank_mono hle_ker).trans_eq (by omega)
  omega

/-- Positive scalar multiples of an edge outer normal are edge outer normals. -/
theorem isEdgeOuterNormal_smul_pos {p : MvPolynomial (Fin 2) R} {w : Fin 2 → ℝ} {c : ℝ}
    (hc : 0 < c) (hw : p.IsEdgeOuterNormal w) : p.IsEdgeOuterNormal (c • w) :=
  ⟨smul_ne_zero hc.ne' hw.1, by simpa [exposedFace_smul_pos p w hc] using hw.2⟩

/-- The zero polynomial has no edge outer normals. -/
@[simp] theorem not_isEdgeOuterNormal_zero (w : Fin 2 → ℝ) :
    ¬ (0 : MvPolynomial (Fin 2) R).IsEdgeOuterNormal w := by
  rintro ⟨_, hnot⟩
  exact hnot (Set.subsingleton_empty.anti (by simpa using exposedFace_subset_newtonPolytope 0 w))

/-- Any monomial `monomial u c` has no edge outer normals. -/
theorem not_isEdgeOuterNormal_monomial (u : Fin 2 →₀ ℕ) (c : R) (w : Fin 2 → ℝ) :
    ¬ (monomial u c : MvPolynomial (Fin 2) R).IsEdgeOuterNormal w := by
  rintro ⟨_, hnot⟩
  refine hnot (Set.subsingleton_singleton.anti ((exposedFace_subset_newtonPolytope _ w).trans
    (convexHull_min ?_ (convex_singleton (exponentCast u)))))
  rintro x ⟨v, hv, rfl⟩
  rw [Finset.mem_singleton.mp (support_monomial_subset hv)]; exact Set.mem_singleton _

/-- A unit vector `w : EuclideanSpace ℝ (Fin 2)` is a *unit edge outer normal* of
`p : MvPolynomial (Fin 2) R` if `‖w‖ = 1` and its underlying vector in `Fin 2 → ℝ` satisfies
`p.IsEdgeOuterNormal w`. -/
@[expose] def IsUnitEdgeOuterNormal (p : MvPolynomial (Fin 2) R)
    (w : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ‖w‖ = 1 ∧ p.IsEdgeOuterNormal w

/-- Explicit defining formula for `MvPolynomial.IsUnitEdgeOuterNormal`. -/
theorem isUnitEdgeOuterNormal_def (p : MvPolynomial (Fin 2) R) (w : EuclideanSpace ℝ (Fin 2)) :
    p.IsUnitEdgeOuterNormal w = (‖w‖ = 1 ∧ p.IsEdgeOuterNormal w) := rfl

/-- Membership-style characterization of `MvPolynomial.IsUnitEdgeOuterNormal`. -/
@[simp, grind =] theorem isUnitEdgeOuterNormal_iff {p : MvPolynomial (Fin 2) R}
    {w : EuclideanSpace ℝ (Fin 2)} :
    p.IsUnitEdgeOuterNormal w ↔ ‖w‖ = 1 ∧ p.IsEdgeOuterNormal w := Iff.rfl

end EdgeOuterNormals

/-! ### Bergman–GKZ Bivariate Amoeba Tentacle Theorem -/

section BergmanGKZTentacles

private lemma multiset_map_prod_le_prod_mul {α : Type*} (S : Multiset α) (f g : α → ℝ) (R : ℝ)
    (hR : 0 ≤ R) (hg : ∀ r ∈ S, 0 ≤ g r) (hf : ∀ r ∈ S, 0 ≤ f r ∧ f r ≤ R * g r) :
    (S.map f).prod ≤ R ^ S.card * (S.map g).prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons r S ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    have hr := hf r (Multiset.mem_cons_self r S)
    have hS : 0 ≤ (S.map f).prod := Multiset.prod_nonneg fun x hx ↦ by
      rcases Multiset.mem_map.mp hx with ⟨y, hy, rfl⟩; exact (hf y (Multiset.mem_cons_of_mem hy)).1
    exact (mul_le_mul hr.2 (ih (fun y hy ↦ hg y (Multiset.mem_cons_of_mem hy))
      (fun y hy ↦ hf y (Multiset.mem_cons_of_mem hy)))
      hS (mul_nonneg hR (hg r (Multiset.mem_cons_self r S)))).trans_eq (by ring)

private lemma multiset_map_prod_le_pow {α : Type*} (S : Multiset α) (f : α → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hf : ∀ r ∈ S, 0 ≤ f r ∧ f r ≤ C) : (S.map f).prod ≤ C ^ S.card :=
  (multiset_map_prod_le_prod_mul S f (fun _ ↦ 1) C hC (fun _ _ ↦ zero_le_one)
    (by simpa using hf)).trans_eq (by simp)

private lemma pow_card_le_multiset_map_prod {α : Type*} (S : Multiset α) (f : α → ℝ) (c : ℝ)
    (hc : 0 ≤ c) (hf : ∀ r ∈ S, c ≤ f r) : c ^ S.card ≤ (S.map f).prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons r S ih =>
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, pow_succ']
    have hr := hf r (Multiset.mem_cons_self r S)
    exact mul_le_mul hr (ih fun y hy ↦ hf y (Multiset.mem_cons_of_mem hy))
      (pow_nonneg hc S.card) (hc.trans hr)

private lemma norm_prod_rpow_paramTorusLog {t : ℝ} (ht : 1 < t) {z : Fin 2 → ℂ}
    (hz : z ∈ Complex.algebraicTorus (Fin 2)) (u : Fin 2 →₀ ℕ) :
    ‖∏ i : Fin 2, z i ^ u i‖ = t ^ dotProduct (Complex.paramTorusLog t z) (exponentCast u) := by
  have ht_pos : 0 < t := by linarith
  have hc : ∀ i : Fin 2, ‖z i‖ = t ^ Complex.paramTorusLog t z i := fun i ↦ (Real.rpow_logb
    ht_pos ht.ne' (norm_pos_iff.mpr ((Complex.mem_algebraicTorus_iff).mp hz i))).symm
  rw [Fin.prod_univ_two, norm_mul, norm_pow, norm_pow, hc 0, hc 1, ← Real.rpow_natCast,
    ← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le, ← Real.rpow_mul ht_pos.le,
    ← Real.rpow_add ht_pos, dotProduct, Fin.sum_univ_two, exponentCast_apply, exponentCast_apply]

private lemma isEdgeOuterNormal_of_mem_recessionDir_polyZeroLocus {p : MvPolynomial (Fin 2) ℂ}
    (hp : p ≠ 0) {w : Fin 2 → ℝ} (hw : w ∈ Complex.recessionDir p.polyZeroLocus) :
    p.IsEdgeOuterNormal w := by
  rcases (Complex.mem_recessionDir_iff).mp hw with ⟨hw_ne, t, z, ht_top, ht_gt, hz_mem, hx_lim⟩
  obtain ⟨u₀, hu₀, hu₀_max⟩ := exists_mem_support_dotProduct_eq_maxLinearPairing hp w
  by_contra hnot
  have hstrict : ∀ u ∈ p.support, u ≠ u₀ → dotProduct w (exponentCast u) < p.maxLinearPairing w :=
    fun u hu hune ↦ lt_of_le_of_ne (dotProduct_le_maxLinearPairing_of_mem_support hu w) fun heq ↦
      hnot ((isEdgeOuterNormal_iff_exists_two_support).mpr
        ⟨hw_ne, u₀, hu₀, u, hu, hune.symm, hu₀_max, heq⟩)
  let x : ℕ → Fin 2 → ℝ := fun n ↦ Complex.paramTorusLog (t n) (z n)
  let S : Finset (Fin 2 →₀ ℕ) := p.support.erase u₀
  let ratio : (Fin 2 →₀ ℕ) → ℕ → ℝ := fun u n ↦ (‖p.coeff u‖ / ‖p.coeff u₀‖) *
    (t n) ^ (dotProduct (x n) (exponentCast u) - dotProduct (x n) (exponentCast u₀))
  have hratio_lim : ∀ u ∈ S, Filter.Tendsto (ratio u) Filter.atTop (nhds 0) := by
    intro u hu
    set δ := p.maxLinearPairing w - dotProduct w (exponentCast u)
    have hδ : 0 < δ :=
      sub_pos.mpr (hstrict u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu))
    have hexp_lim : Filter.Tendsto
        (fun n ↦ dotProduct (x n) (exponentCast u) - dotProduct (x n) (exponentCast u₀))
        Filter.atTop (nhds (-δ)) := by
      have hx := tendsto_pi_nhds.mp hx_lim
      have hdot_lim : ∀ v : Fin 2 →₀ ℕ, Filter.Tendsto
          (fun n ↦ dotProduct (x n) (exponentCast v)) Filter.atTop
          (nhds (dotProduct w (exponentCast v))) := fun v ↦ by
        simp only [dotProduct, Fin.sum_univ_two, exponentCast_apply]
        exact ((hx 0).mul_const _).add ((hx 1).mul_const _)
      simpa [δ, hu₀_max, neg_sub] using (hdot_lim u).sub (hdot_lim u₀)
    have hrpow_lim : Filter.Tendsto
        (fun n ↦ (t n) ^ (dotProduct (x n) (exponentCast u) - dotProduct (x n) (exponentCast u₀)))
        Filter.atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((tendsto_rpow_neg_atTop (by linarith : 0 < δ / 2)).comp ht_top)
        (Filter.Eventually.of_forall fun n ↦ Real.rpow_nonneg (by linarith [ht_gt n]) _) ?_
      filter_upwards [hexp_lim (Iic_mem_nhds (by linarith : -δ < -δ / 2))] with n hn
      rw [show -(δ / 2) = -δ / 2 by ring]; exact Real.rpow_le_rpow_of_exponent_le (ht_gt n).le hn
    simpa [ratio] using hrpow_lim.const_mul (‖p.coeff u‖ / ‖p.coeff u₀‖)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((by simpa using tendsto_finsetSum S hratio_lim :
    Filter.Tendsto (fun n ↦ ∑ u ∈ S, ratio u n) Filter.atTop (nhds 0)) (Iio_mem_nhds zero_lt_one))
  let term : (Fin 2 →₀ ℕ) → ℂ := fun u ↦ p.coeff u * ∏ i : Fin 2, z N i ^ u i
  have hnorm_u₀ : ‖term u₀‖ ≤ ∑ u ∈ S, ‖term u‖ := by
    have hz0 : z N ∈ p.polyZeroLocus := (hz_mem N).1
    rw [mem_polyZeroLocus_iff, eval_eq', ← Finset.add_sum_erase p.support term hu₀] at hz0
    rw [eq_neg_of_add_eq_zero_left hz0, norm_neg]; exact norm_sum_le S term
  have hterm_norm : ∀ u, ‖term u‖ = ‖p.coeff u‖ * (t N) ^ dotProduct (x N) (exponentCast u) :=
    fun u ↦ by rw [norm_mul, norm_prod_rpow_paramTorusLog (ht_gt N) (hz_mem N).2 u]
  have htN_pos : 0 < t N := by linarith [ht_gt N]
  have hu₀_pos : 0 < ‖term u₀‖ := hterm_norm u₀ ▸
    mul_pos (norm_pos_iff.mpr ((mem_support_iff).mp hu₀)) (Real.rpow_pos_of_pos htN_pos _)
  have hterm_ratio : ∀ u ∈ S, ‖term u‖ = ‖term u₀‖ * ratio u N := fun u _ ↦ by
    rw [hterm_norm u, hterm_norm u₀, show (t N) ^ dotProduct (x N) (exponentCast u) =
      (t N) ^ dotProduct (x N) (exponentCast u₀) *
        (t N) ^ (dotProduct (x N) (exponentCast u) - dotProduct (x N) (exponentCast u₀)) by
      rw [← Real.rpow_add htN_pos, add_sub_cancel]]
    simp only [ratio]; field_simp [norm_ne_zero_iff.mpr ((mem_support_iff).mp hu₀)]
  rw [Finset.sum_congr rfl hterm_ratio, ← Finset.mul_sum] at hnorm_u₀
  linarith [mul_lt_mul_of_pos_left (hN N le_rfl) hu₀_pos]

private lemma coeff_multiset_prod_X_sub_C_norm_le (S : Multiset ℂ) (k : ℕ) :
    ‖(S.map fun r ↦ Polynomial.X - Polynomial.C r).prod.coeff k‖ ≤
      (S.map fun r ↦ 1 + ‖r‖).prod := by
  induction S using Multiset.induction_on generalizing k with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one]; split_ifs <;> norm_num
  | cons r S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, sub_mul]
    set P : ℂ[X] := (S.map fun s ↦ Polynomial.X - Polynomial.C s).prod
    set M : ℝ := (S.map fun s ↦ 1 + ‖s‖).prod
    have hM : 0 ≤ M := Multiset.prod_nonneg fun x hx ↦ by
      rcases Multiset.mem_map.mp hx with ⟨s, _, rfl⟩; positivity
    cases k with
    | zero =>
      simp only [Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, zero_sub,
        Polynomial.coeff_C_mul, norm_neg, norm_mul]
      exact (mul_le_mul_of_nonneg_left (ih 0) (norm_nonneg r)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hM)
    | succ k =>
      simp only [Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      calc ‖P.coeff k - r * P.coeff (k + 1)‖
          ≤ ‖P.coeff k‖ + ‖r‖ * ‖P.coeff (k + 1)‖ := (norm_sub_le _ _).trans_eq (by rw [norm_mul])
        _ ≤ M + ‖r‖ * M :=
          add_le_add (ih k) (mul_le_mul_of_nonneg_left (ih (k + 1)) (norm_nonneg r))
        _ = (1 + ‖r‖) * M := by ring

private lemma exists_root_near_of_coeff_tendsto {Q : ℕ → ℂ[X]} {Q₀ : ℂ[X]} {D : ℕ}
    (hdeg : ∀ n, (Q n).natDegree ≤ D) (hdeg₀ : Q₀.natDegree ≤ D)
    (hconv : ∀ k ≤ D, Filter.Tendsto (fun n ↦ (Q n).coeff k) Filter.atTop (nhds (Q₀.coeff k)))
    (hQ₀_ne : Q₀ ≠ 0) {z₀ : ℂ} (hz₀ : Q₀.eval z₀ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, ∃ r : ℂ, (Q n).eval r = 0 ∧ ‖r - z₀‖ < ε := by
  let d := Q₀.natDegree; let ε' := min ε 1; let R := ‖z₀‖ + 2
  let K := ((d : ℝ) + 1) * (1 + R) ^ D * R ^ D
  have hcd_pos : 0 < ‖Q₀.coeff d‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQ₀_ne)
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hR_ge1 : 1 ≤ R := by linarith [norm_nonneg z₀]
  have hev_coeff : ∀ᶠ n in Filter.atTop, ‖Q₀.coeff d‖ / 2 ≤ ‖(Q n).coeff d‖ :=
    (hconv d hdeg₀).norm (Ici_mem_nhds (by linarith))
  have heval_lim : Filter.Tendsto (fun n ↦ (Q n).eval z₀) Filter.atTop (nhds 0) := by
    simp_rw [fun n ↦ Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg n)) z₀]
    rw [show (0 : ℂ) = ∑ k ∈ Finset.range (D + 1), Q₀.coeff k * z₀ ^ k from
      hz₀ ▸ Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg₀) z₀]
    exact tendsto_finsetSum (Finset.range (D + 1)) fun k hk ↦
      (hconv k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).mul_const (z₀ ^ k)
  have hev_eval : ∀ᶠ n in Filter.atTop, K * ‖(Q n).eval z₀‖ < (‖Q₀.coeff d‖ / 2) * ε' ^ D :=
    (heval_lim.norm.const_mul K) (Iio_mem_nhds (by rw [norm_zero, mul_zero]; positivity))
  filter_upwards [hev_coeff, hev_eval] with n hcoeff_n heval_n
  set f : ℂ[X] := Q n
  let S_le := f.roots.filter (fun r : ℂ ↦ ‖r‖ ≤ R)
  let S_gt := f.roots.filter (fun r : ℂ ↦ ¬ ‖r‖ ≤ R)
  let A : ℂ[X] := (S_le.map fun r ↦ Polynomial.X - Polynomial.C r).prod
  let B : ℂ[X] :=
    Polynomial.C f.leadingCoeff * (S_gt.map fun r ↦ Polynomial.X - Polynomial.C r).prod
  have hf_eq : f = A * B := by
    conv_lhs => rw [(IsAlgClosed.splits f).eq_prod_roots]
    rw [show (f.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod =
      (S_le.map fun r ↦ Polynomial.X - Polynomial.C r).prod *
        (S_gt.map fun r ↦ Polynomial.X - Polynomial.C r).prod by
      rw [← Multiset.prod_add, ← Multiset.map_add, Multiset.filter_add_not]]; ring
  have hcard : ∀ S : Multiset ℂ, S ≤ f.roots → S.card ≤ D :=
    fun S hS ↦ (Multiset.card_le_card hS).trans ((Polynomial.card_roots' f).trans (hdeg n))
  have hA_coeff : ∀ j : ℕ, ‖A.coeff j‖ ≤ (1 + R) ^ D := fun j ↦
    (coeff_multiset_prod_X_sub_C_norm_le S_le j).trans ((multiset_map_prod_le_pow S_le
      (fun r ↦ 1 + ‖r‖) (1 + R) (by positivity) fun r hr ↦ ⟨by positivity,
        by linarith [(Multiset.mem_filter.mp hr).2]⟩).trans
      (pow_le_pow_right₀ (by linarith) (hcard S_le (Multiset.filter_le _ _))))
  have hB_eval_norm : ‖B.eval z₀‖ = ‖f.leadingCoeff‖ * (S_gt.map fun r ↦ ‖z₀ - r‖).prod := by
    simp only [B, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, norm_mul,
      Multiset.norm_prod]
  have hB_coeff : ∀ i : ℕ, ‖B.coeff i‖ ≤ R ^ D * ‖B.eval z₀‖ := fun i ↦ by
    rw [Polynomial.coeff_C_mul, norm_mul]
    have hprod_le :
        (S_gt.map fun r ↦ 1 + ‖r‖).prod ≤ R ^ D * (S_gt.map fun r ↦ ‖z₀ - r‖).prod := by
      refine (multiset_map_prod_le_prod_mul S_gt (fun r ↦ 1 + ‖r‖) (fun r ↦ ‖z₀ - r‖) R
        (by positivity) (fun r _ ↦ norm_nonneg _) fun r hr ↦ ⟨by positivity, ?_⟩).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR_ge1 (hcard S_gt (Multiset.filter_le _ _)))
          (Multiset.prod_nonneg fun x hx ↦ by
            rcases Multiset.mem_map.mp hx with ⟨r, _, rfl⟩; exact norm_nonneg _))
      have hr_gt : R < ‖r‖ := lt_of_not_ge (Multiset.mem_filter.mp hr).2
      have htri : ‖r‖ - ‖z₀‖ ≤ ‖z₀ - r‖ := norm_sub_rev z₀ r ▸ norm_sub_norm_le r z₀
      have hnn : 0 ≤ ‖z₀‖ * (‖r‖ - ‖z₀‖ - 2) := mul_nonneg (norm_nonneg z₀) (by linarith [hr_gt])
      nlinarith [mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ R),
        show R = ‖z₀‖ + 2 from rfl]
    calc ‖f.leadingCoeff‖ * ‖((S_gt.map fun r ↦ Polynomial.X - Polynomial.C r).prod).coeff i‖
        ≤ ‖f.leadingCoeff‖ * (S_gt.map fun r ↦ 1 + ‖r‖).prod :=
          mul_le_mul_of_nonneg_left (coeff_multiset_prod_X_sub_C_norm_le S_gt i) (norm_nonneg _)
      _ ≤ ‖f.leadingCoeff‖ * (R ^ D * (S_gt.map fun r ↦ ‖z₀ - r‖).prod) :=
          mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
      _ = R ^ D * ‖B.eval z₀‖ := by rw [hB_eval_norm]; ring
  have hcoeff_bound : ‖f.coeff d‖ ≤ K * ‖B.eval z₀‖ := by
    rw [hf_eq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j i ↦ A.coeff j * B.coeff i)]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ show ‖A.coeff j * B.coeff (d - j)‖
        ≤ (1 + R) ^ D * (R ^ D * ‖B.eval z₀‖) from by
      rw [norm_mul]; exact mul_le_mul (hA_coeff j) (hB_coeff (d - j)) (norm_nonneg _)
        (by positivity)).trans ?_)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ]
    exact le_of_eq (by simp only [K]; ring)
  by_contra hno; push Not at hno
  have hA_eval_lb : ε' ^ D ≤ ‖A.eval z₀‖ := by
    rw [show ‖A.eval z₀‖ = (S_le.map fun r ↦ ‖z₀ - r‖).prod by
      simp only [A, Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Multiset.norm_prod]]
    exact (pow_le_pow_of_le_one hε'_pos.le (min_le_right ε 1)
      (hcard S_le (Multiset.filter_le _ _))).trans
      (pow_card_le_multiset_map_prod S_le (fun r ↦ ‖z₀ - r‖) ε' hε'_pos.le fun r hr ↦
        norm_sub_rev z₀ r ▸ (min_le_left ε 1).trans
          (hno r (Polynomial.isRoot_of_mem_roots (Multiset.mem_filter.mp hr).1).eq_zero))
  have hprod_lb : (‖Q₀.coeff d‖ / 2) * ε' ^ D ≤ K * ‖f.eval z₀‖ := by
    rw [hf_eq, Polynomial.eval_mul, norm_mul]
    exact (mul_le_mul (hcoeff_n.trans hcoeff_bound) hA_eval_lb (by positivity) (by positivity)
      ).trans_eq (by ring)
  linarith

private noncomputable def activeEdgePoly (p : MvPolynomial (Fin 2) ℂ) (w : Fin 2 → ℝ) : ℂ[X] := by
  classical
  exact ∑ u ∈ p.support.filter (fun u ↦ dotProduct w (exponentCast u) = p.maxLinearPairing w),
    Polynomial.C (p.coeff u) * Polynomial.X ^ u 0

private noncomputable def scaledEdgePoly (p : MvPolynomial (Fin 2) ℂ) (w : Fin 2 → ℝ) (t : ℝ) :
    ℂ[X] := ∑ u ∈ p.support, Polynomial.C (p.coeff u *
  (((t : ℝ) ^ (dotProduct w (exponentCast u) - p.maxLinearPairing w) : ℝ) : ℂ)) * Polynomial.X ^ u 0

private lemma exists_nonzero_root_limit_poly {p : MvPolynomial (Fin 2) ℂ} {w : Fin 2 → ℝ}
    (hw : p.IsEdgeOuterNormal w) (hw1 : w 1 ≠ 0) :
    activeEdgePoly p w ≠ 0 ∧ (activeEdgePoly p w).natDegree ≤ p.degreeOf 0 ∧
      ∃ z₀ : ℂ, z₀ ≠ 0 ∧ (activeEdgePoly p w).eval z₀ = 0 := by
  classical
  set Q₀ := activeEdgePoly p w
  let A := p.support.filter (fun u ↦ dotProduct w (exponentCast u) = p.maxLinearPairing w)
  have hQ₀_def : Q₀ = ∑ u ∈ A, Polynomial.C (p.coeff u) * Polynomial.X ^ u 0 := rfl
  obtain ⟨_, u₁, hu₁, u₂, hu₂, hune, hdot₁, hdot₂⟩ :=
    (isEdgeOuterNormal_iff_exists_two_support).mp hw
  have hu₁A : u₁ ∈ A := Finset.mem_filter.mpr ⟨hu₁, hdot₁⟩
  have hu₂A : u₂ ∈ A := Finset.mem_filter.mpr ⟨hu₂, hdot₂⟩
  have hinj : Set.InjOn (fun u : Fin 2 →₀ ℕ ↦ u 0) (A : Set (Fin 2 →₀ ℕ)) := by
    intro v₁ hv₁ v₂ hv₂ heq0
    have h1 := (Finset.mem_filter.mp hv₁).2; have h2 := (Finset.mem_filter.mp hv₂).2
    simp only [dotProduct, Fin.sum_univ_two, exponentCast_apply, heq0] at h1 h2
    have heq1 : v₁ 1 = v₂ 1 := Nat.cast_injective (mul_left_cancel₀ hw1 (by linarith))
    ext i; fin_cases i <;> assumption
  have hcoeff_single : ∀ (f : (Fin 2 →₀ ℕ) → ℕ) (u₀ : Fin 2 →₀ ℕ), u₀ ∈ A →
      (∀ v ∈ A, f v = f u₀ → v = u₀) →
      (∑ u ∈ A, Polynomial.C (p.coeff u) * Polynomial.X ^ f u).coeff (f u₀) = p.coeff u₀ := by
    intro f u₀ hu₀ huniq
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single u₀ (fun v hv hvne ↦ ite_eq_right fun h ↦ hvne (huniq v hv h.symm))
      (fun hnot ↦ absurd hu₀ hnot)]; simp
  have hQ₀_ne : Q₀ ≠ 0 := fun hzero ↦ by
    have hc1 := hcoeff_single (fun u ↦ u 0) u₁ hu₁A (fun v hv h ↦ hinj hv hu₁A h)
    rw [← hQ₀_def, hzero, Polynomial.coeff_zero] at hc1; exact (mem_support_iff).mp hu₁ hc1.symm
  have hQ₀_deg : Q₀.natDegree ≤ p.degreeOf 0 := hQ₀_def ▸ Polynomial.natDegree_sum_le_of_forall_le
    A _ fun u hu ↦ (Polynomial.natDegree_C_mul_X_pow_le (p.coeff u) (u 0)).trans
      (monomial_le_degreeOf 0 (Finset.mem_filter.mp hu).1)
  let degs : Finset ℕ := A.image (fun u ↦ u 0)
  obtain ⟨u_min, hu_minA, ha_min_eq⟩ := Finset.mem_image.mp
    (Finset.min'_mem degs ⟨u₁ 0, Finset.mem_image_of_mem _ hu₁A⟩)
  let a_min : ℕ := degs.min' ⟨u₁ 0, Finset.mem_image_of_mem _ hu₁A⟩
  have ha_min_le : ∀ u ∈ A, a_min ≤ u 0 := fun u hu ↦
    Finset.min'_le degs (u 0) (Finset.mem_image_of_mem _ hu)
  let Q_tilde : ℂ[X] := ∑ u ∈ A, Polynomial.C (p.coeff u) * Polynomial.X ^ (u 0 - a_min)
  have hQ₀_factor : Q₀ = Polynomial.X ^ a_min * Q_tilde := by
    rw [hQ₀_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun u hu ↦ by
      rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le (ha_min_le u hu)]
  have hsub_inj : ∀ u₀ ∈ A, ∀ v ∈ A, v 0 - a_min = u₀ 0 - a_min → v = u₀ :=
    fun u₀ hu₀ v hv h ↦ hinj hv hu₀ (by
      have hvle := ha_min_le v hv; have hule := ha_min_le u₀ hu₀; change v 0 = u₀ 0; omega)
  have hQt_coeff0_ne : Q_tilde.coeff 0 ≠ 0 := by
    have h0 := hcoeff_single (fun u ↦ u 0 - a_min) u_min hu_minA (hsub_inj u_min hu_minA)
    have hsub0 : u_min 0 - a_min = 0 := by dsimp only [a_min]; rw [ha_min_eq, Nat.sub_self]
    rw [hsub0] at h0; change Q_tilde.coeff 0 = p.coeff u_min at h0
    rw [h0]; exact (mem_support_iff).mp (Finset.mem_filter.mp hu_minA).1
  obtain ⟨u_hi, hu_hiA, ha_lt⟩ : ∃ u_hi ∈ A, a_min < u_hi 0 := by
    have h0_ne : u₁ 0 ≠ u₂ 0 := fun h ↦ hune (hinj hu₁A hu₂A h)
    by_cases h1 : u₁ 0 = a_min
    · exact ⟨u₂, hu₂A, lt_of_le_of_ne (ha_min_le u₂ hu₂A) (by omega)⟩
    · exact ⟨u₁, hu₁A, lt_of_le_of_ne (ha_min_le u₁ hu₁A) (Ne.symm h1)⟩
  have hQt_deg_pos : 0 < Q_tilde.natDegree := lt_of_lt_of_le (Nat.sub_pos_of_lt ha_lt)
    (Polynomial.le_natDegree_of_ne_zero (((hcoeff_single (fun u ↦ u 0 - a_min) u_hi hu_hiA
      (hsub_inj u_hi hu_hiA) : Q_tilde.coeff (u_hi 0 - a_min) = p.coeff u_hi)) ▸
      (mem_support_iff).mp (Finset.mem_filter.mp hu_hiA).1))
  obtain ⟨z₀, hz₀⟩ := IsAlgClosed.exists_root Q_tilde fun hdeg0 ↦ by
    have hnat0 : Q_tilde.natDegree = 0 := by rw [Polynomial.natDegree, hdeg0]; rfl
    omega
  have hz₀_ne : z₀ ≠ 0 := by
    rintro rfl; rw [Polynomial.coeff_zero_eq_eval_zero] at hQt_coeff0_ne
    exact hQt_coeff0_ne hz₀.eq_zero
  exact ⟨hQ₀_ne, hQ₀_deg, z₀, hz₀_ne, by simp [hQ₀_factor, hz₀.eq_zero]⟩

private lemma tendsto_scaledPoly_coeff (p : MvPolynomial (Fin 2) ℂ) (w : Fin 2 → ℝ) (k : ℕ) :
    Filter.Tendsto (fun t : ℝ ↦ (scaledEdgePoly p w t).coeff k) Filter.atTop
      (nhds ((activeEdgePoly p w).coeff k)) := by
  classical
  have hQ_eq : ∀ t : ℝ, (scaledEdgePoly p w t).coeff k =
      ∑ u ∈ p.support.filter (fun u ↦ u 0 = k),
        p.coeff u * (((t : ℝ) ^ (dotProduct w (exponentCast u) - p.maxLinearPairing w) : ℝ) : ℂ) :=
    fun t ↦ by
      simp only [scaledEdgePoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ ↦ ?_; by_cases h2 : k = u 0 <;> simp [h2, eq_comm]
  have hQ₀_eq : (activeEdgePoly p w).coeff k = ∑ u ∈ p.support.filter (fun u ↦ u 0 = k),
      if dotProduct w (exponentCast u) = p.maxLinearPairing w then p.coeff u else 0 := by
    simp only [activeEdgePoly, Finset.sum_filter, Polynomial.finsetSum_coeff,
      dotProduct, Fin.sum_univ_two, exponentCast_apply]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs with h1 h2 h2
    · simp [h2]
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right fun h ↦ h2 h.symm]
    · simp
    · simp
  simp_rw [hQ_eq]; rw [hQ₀_eq]
  refine tendsto_finsetSum _ fun u hu ↦ ?_
  have hu_supp : u ∈ p.support := (Finset.mem_filter.mp hu).1
  by_cases hact : dotProduct w (exponentCast u) = p.maxLinearPairing w
  · simp only [hact, sub_self, ↓reduceIte]
    exact tendsto_const_nhds.congr'
      (by filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t _; simp)
  · simp only [hact, ↓reduceIte]
    have hneg : 0 < p.maxLinearPairing w - dotProduct w (exponentCast u) :=
      sub_pos.mpr (lt_of_le_of_ne (dotProduct_le_maxLinearPairing_of_mem_support hu_supp w) hact)
    simpa [neg_sub] using ((Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_rpow_neg_atTop hneg)).const_mul (p.coeff u)

private lemma eval_scaledPoly_eq (p : MvPolynomial (Fin 2) ℂ) (w : Fin 2 → ℝ) {t : ℝ}
    (ht : 0 < t) (r : ℂ) :
    eval ![r * (((t : ℝ) ^ (w 0) : ℝ) : ℂ), (((t : ℝ) ^ (w 1) : ℝ) : ℂ)] p =
      (((t : ℝ) ^ (p.maxLinearPairing w) : ℝ) : ℂ) * (scaledEdgePoly p w t).eval r := by
  rw [eval_eq']; dsimp only [scaledEdgePoly]
  rw [← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
  have hpow : ∀ (a : ℕ) (b : ℝ), ((((t : ℝ) ^ b : ℝ) : ℂ) ^ a) =
      (((t : ℝ) ^ ((a : ℝ) * b) : ℝ) : ℂ) := fun a b ↦ by
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le, mul_comm]
  have hcomb : (((t : ℝ) ^ (p.maxLinearPairing w) : ℝ) : ℂ) *
      (((t : ℝ) ^ (dotProduct w (exponentCast u) - p.maxLinearPairing w) : ℝ) : ℂ) =
      (((t : ℝ) ^ ((u 0 : ℝ) * w 0) : ℝ) : ℂ) * (((t : ℝ) ^ ((u 1 : ℝ) * w 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.rpow_add ht, ← Real.rpow_add ht]
    congr 2; simp only [dotProduct, Fin.sum_univ_two, exponentCast_apply]; ring
  rw [hpow (u 0) (w 0), hpow (u 1) (w 1), mul_assoc (r ^ u 0), ← hcomb]; ring

private lemma mem_recessionDir_polyZeroLocus_of_isEdgeOuterNormal_of_ne_zero
    {p : MvPolynomial (Fin 2) ℂ} {w : Fin 2 → ℝ} (hw : p.IsEdgeOuterNormal w) (hw1 : w 1 ≠ 0) :
    w ∈ Complex.recessionDir p.polyZeroLocus := by
  classical
  obtain ⟨hQ₀_ne, hQ₀_deg, z₀, hz₀_ne, hz₀_eval⟩ := exists_nonzero_root_limit_poly hw hw1
  have hQ_deg : ∀ t : ℝ, (scaledEdgePoly p w t).natDegree ≤ p.degreeOf 0 := fun t ↦
    Polynomial.natDegree_sum_le_of_forall_le p.support _ fun u hu ↦
      (Polynomial.natDegree_C_mul_X_pow_le _ (u 0)).trans (monomial_le_degreeOf 0 hu)
  have hseq_nat : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) + 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop
  have hnear : ∀ k : ℕ, ∃ N : ℕ, ∀ m ≥ N, ∃ r : ℂ,
      (scaledEdgePoly p w ((m : ℝ) + 2)).eval r = 0 ∧
        ‖r - z₀‖ < min (‖z₀‖ / 2) (1 / ((k : ℝ) + 1)) := fun k ↦
    Filter.eventually_atTop.mp (exists_root_near_of_coeff_tendsto
      (fun m ↦ hQ_deg ((m : ℝ) + 2)) hQ₀_deg
      (fun j _ ↦ (tendsto_scaledPoly_coeff p w j).comp hseq_nat)
      hQ₀_ne hz₀_eval (lt_min (half_pos (norm_pos_iff.mpr hz₀_ne)) (by positivity)))
  choose N hN using hnear
  let m : ℕ → ℕ := Nat.rec (N 0) fun k mk ↦ max (mk + 1) (N (k + 1))
  have hm_ge_N : ∀ k : ℕ, N k ≤ m k := fun k ↦ by
    cases k with | zero => exact le_rfl | succ k => exact le_max_right _ _
  have hm_ge_self : ∀ k : ℕ, k ≤ m k := fun k ↦ by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact (Nat.succ_le_succ ih).trans (le_max_left _ _)
  let t : ℕ → ℝ := fun k ↦ (Nat.cast (m k) : ℝ) + 2
  have ht_gt : ∀ k, 1 < t k := fun k ↦ by
    have : (0 : ℝ) ≤ (Nat.cast (m k) : ℝ) := Nat.cast_nonneg _
    change 1 < (Nat.cast (m k) : ℝ) + 2; linarith
  have ht_top : Filter.Tendsto t Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun k ↦ by
      change (k : ℝ) + 2 ≤ (Nat.cast (m k) : ℝ) + 2
      linarith [show (k : ℝ) ≤ (Nat.cast (m k) : ℝ) from Nat.cast_le.mpr (hm_ge_self k)]) hseq_nat
  choose r hr_eval hr_dist using fun k : ℕ ↦ hN k (m k) (hm_ge_N k)
  have hr_ne : ∀ k : ℕ, r k ≠ 0 := fun k hk0 ↦ by
    have hlt := (hr_dist k).trans_le (min_le_left _ _)
    rw [hk0, zero_sub, norm_neg] at hlt; linarith [norm_nonneg z₀]
  have hr_lim : Filter.Tendsto r Filter.atTop (nhds z₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ((hr_dist k).trans_le (min_le_right _ _)).le) (by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat :
          Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0)))
  let z : ℕ → Fin 2 → ℂ :=
    fun k ↦ ![r k * (((t k) ^ (w 0) : ℝ) : ℂ), (((t k) ^ (w 1) : ℝ) : ℂ)]
  have hz_mem : ∀ k, z k ∈ p.polyZeroLocus ∩ Complex.algebraicTorus (Fin 2) := fun k ↦ by
    have ht_pos : 0 < t k := by linarith [ht_gt k]
    refine ⟨?_, (Complex.mem_algebraicTorus_iff).mpr fun i ↦ ?_⟩
    · rw [mem_polyZeroLocus_iff, eval_scaledPoly_eq p w ht_pos (r k), hr_eval k, mul_zero]
    · fin_cases i
      · exact mul_ne_zero (hr_ne k) (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht_pos _).ne')
      · exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht_pos _).ne'
  have hnorm_rpow : ∀ (k : ℕ) (c : ℝ), ‖(((t k : ℝ) ^ c : ℝ) : ℂ)‖ = (t k) ^ c := fun k c ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos (by linarith [ht_gt k]) _).le]
  have hx_lim : Filter.Tendsto (fun k ↦ Complex.paramTorusLog (t k) (z k))
      Filter.atTop (nhds w) := by
    rw [tendsto_pi_nhds]; intro i; fin_cases i
    · change Filter.Tendsto (fun k ↦ Complex.paramTorusLog (t k) (z k) 0) Filter.atTop (nhds (w 0))
      rw [show (fun k ↦ Complex.paramTorusLog (t k) (z k) 0) =
          fun k ↦ Real.log ‖r k‖ / Real.log (t k) + w 0 from funext fun k ↦ by
        have ht_pos : 0 < t k := by linarith [ht_gt k]
        simp only [Complex.paramTorusLog_apply, z, Matrix.cons_val_zero, norm_mul, hnorm_rpow,
          Real.logb]
        rw [Real.log_mul (norm_ne_zero_iff.mpr (hr_ne k)) (Real.rpow_pos_of_pos ht_pos _).ne',
          Real.log_rpow ht_pos, add_div, mul_div_cancel_right₀ _ (Real.log_pos (ht_gt k)).ne']]
      have hlogr := (Real.continuousAt_log (norm_ne_zero_iff.mpr hz₀_ne)).tendsto.comp hr_lim.norm
      simpa using (hlogr.div_atTop (Real.tendsto_log_atTop.comp ht_top)).add_const (w 0)
    · refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun k ↦ ?_)
      have ht_pos : 0 < t k := by linarith [ht_gt k]
      simp [Complex.paramTorusLog_apply, z, Real.logb, Real.log_rpow ht_pos,
        mul_div_cancel_right₀ _ (Real.log_pos (ht_gt k)).ne']
  exact (Complex.mem_recessionDir_iff).mpr ⟨hw.1, t, z, ht_top, ht_gt, hz_mem, hx_lim⟩

private lemma isEdgeOuterNormal_rename_swap {p : MvPolynomial (Fin 2) ℂ} {w : Fin 2 → ℝ}
    (hw : p.IsEdgeOuterNormal w) :
    (rename (Equiv.swap (0 : Fin 2) 1) p).IsEdgeOuterNormal
      (fun i ↦ w (Equiv.swap (0 : Fin 2) 1 i)) := by
  let σ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  let w' : Fin 2 → ℝ := fun i ↦ w (σ i)
  have hdot_eq : ∀ u : Fin 2 →₀ ℕ,
      dotProduct w' (exponentCast (Finsupp.mapDomain σ u)) = dotProduct w (exponentCast u) := by
    intro u; have h0 : (Finsupp.mapDomain σ u) 0 = u 1 := by simp [σ]
    have h1 : (Finsupp.mapDomain σ u) 1 = u 0 := by simp [σ]
    simp only [dotProduct, Fin.sum_univ_two, exponentCast_apply, w', h0, h1, σ,
      Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
  have hsupp_eq : (rename σ p).support = p.support.image (Finsupp.mapDomain σ) :=
    support_rename_of_injective σ.injective
  have hmax_eq : (rename σ p).maxLinearPairing w' = p.maxLinearPairing w := by
    by_cases hp : p = 0
    · subst hp; simp
    · have hp' : rename σ p ≠ 0 := fun hzero ↦ hp (by
        have h1 : rename σ.symm (rename σ p) = rename σ.symm 0 := congrArg (rename σ.symm) hzero
        rwa [rename_rename, Equiv.symm_comp_self, rename_id, map_zero] at h1)
      obtain ⟨u, hu, hu_max⟩ := exists_mem_support_dotProduct_eq_maxLinearPairing hp w
      obtain ⟨v', hv', hv'_max⟩ := exists_mem_support_dotProduct_eq_maxLinearPairing hp' w'
      rw [hsupp_eq, Finset.mem_image] at hv'; rcases hv' with ⟨v, hv, rfl⟩
      exact le_antisymm
        (hv'_max ▸ hdot_eq v ▸ dotProduct_le_maxLinearPairing_of_mem_support hv w)
        (hu_max ▸ (hdot_eq u).symm ▸ dotProduct_le_maxLinearPairing_of_mem_support
          (hsupp_eq ▸ Finset.mem_image_of_mem _ hu) w')
  obtain ⟨hw_ne, u₁, hu₁, u₂, hu₂, hune, hdot₁, hdot₂⟩ :=
    (isEdgeOuterNormal_iff_exists_two_support).mp hw
  refine (isEdgeOuterNormal_iff_exists_two_support).mpr
    ⟨fun hw'0 ↦ hw_ne (by ext i; simpa [w', σ] using congrFun hw'0 (σ i)),
      Finsupp.mapDomain σ u₁, hsupp_eq ▸ Finset.mem_image_of_mem _ hu₁,
      Finsupp.mapDomain σ u₂, hsupp_eq ▸ Finset.mem_image_of_mem _ hu₂,
      fun heq ↦ hune (Finsupp.mapDomain_injective σ.injective heq),
      by rw [hdot_eq, hdot₁, hmax_eq], by rw [hdot_eq, hdot₂, hmax_eq]⟩

/-- **Bergman–GKZ Bivariate Amoeba Tentacle Theorem**: for every nonzero bivariate complex
polynomial `p : MvPolynomial (Fin 2) ℂ`, `Complex.recessionDir p.polyZeroLocus` equals
`{w | p.IsEdgeOuterNormal w}`. -/
theorem recessionDir_polyZeroLocus_eq_edgeOuterNormals {p : MvPolynomial (Fin 2) ℂ}
    (hp : p ≠ 0) :
    Complex.recessionDir p.polyZeroLocus = {w | p.IsEdgeOuterNormal w} := by
  ext w; rw [Set.mem_ofPred_eq]
  refine ⟨isEdgeOuterNormal_of_mem_recessionDir_polyZeroLocus hp, fun hw ↦ ?_⟩
  by_cases hw1 : w 1 ≠ 0
  · exact mem_recessionDir_polyZeroLocus_of_isEdgeOuterNormal_of_ne_zero hw hw1
  · push Not at hw1
    have hw0 : w 0 ≠ 0 := fun h0 ↦ hw.1 (by ext i; fin_cases i <;> assumption)
    let σ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
    let w' : Fin 2 → ℝ := fun i ↦ w (σ i)
    rcases (Complex.mem_recessionDir_iff).mp
        (mem_recessionDir_polyZeroLocus_of_isEdgeOuterNormal_of_ne_zero
          (isEdgeOuterNormal_rename_swap hw) (by simpa [w', σ] using hw0)) with
      ⟨_, t, z', ht_top, ht_gt, hz'_mem, hx'_lim⟩
    refine (Complex.mem_recessionDir_iff).mpr ⟨hw.1, t, fun n i ↦ z' n (σ i), ht_top, ht_gt,
      fun n ↦ ⟨?_, fun i ↦ (Complex.mem_algebraicTorus_iff).mp (hz'_mem n).2 (σ i)⟩, ?_⟩
    · have hz'0 : eval (z' n) (rename σ p) = 0 := (mem_polyZeroLocus_iff).mp (hz'_mem n).1
      rwa [eval_rename] at hz'0
    · rw [tendsto_pi_nhds]; intro i
      simpa [w', σ, Complex.paramTorusLog_apply] using (tendsto_pi_nhds.mp hx'_lim) (σ i)

/-- **Unit-Circle Bergman–GKZ Tentacle Theorem**: for every nonzero bivariate complex polynomial
`p : MvPolynomial (Fin 2) ℂ`, `Complex.unitTentacleDirections p.polyZeroLocus` coincides with
`{w | p.IsUnitEdgeOuterNormal w}`. -/
theorem unitTentacleDirections_polyZeroLocus_eq_unitEdgeOuterNormals
    {p : MvPolynomial (Fin 2) ℂ} (hp : p ≠ 0) :
    Complex.unitTentacleDirections p.polyZeroLocus = {w | p.IsUnitEdgeOuterNormal w} := by
  ext w
  simp only [Complex.mem_unitTentacleDirections_iff, Set.mem_ofPred_eq,
    isUnitEdgeOuterNormal_iff, recessionDir_polyZeroLocus_eq_edgeOuterNormals hp]

end BergmanGKZTentacles

/-! ### Tropical line witness and `p = 0` sharpness counterexample -/

section Witnesses

private lemma tropicalLine_spec :
    let p : MvPolynomial (Fin 2) ℂ := 1 + X 0 + X 1
    p ≠ 0 ∧ p.support = {0, Finsupp.single 0 1, Finsupp.single 1 1} := by
  classical
  intro p
  have hu01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 :=
    fun h ↦ by simpa using Finsupp.ext_iff.mp h 0
  have hu02 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 :=
    fun h ↦ by simpa using Finsupp.ext_iff.mp h 1
  have hu12 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 :=
    fun h ↦ by simpa using Finsupp.ext_iff.mp h 0
  have hcoeff : ∀ u : Fin 2 →₀ ℕ,
      p.coeff u = if u = 0 ∨ u = Finsupp.single 0 1 ∨ u = Finsupp.single 1 1 then 1 else 0 := by
    intro u
    simp only [p, AddMonoidAlgebra.coeff_add, FunLike.coe_add, Pi.add_apply, ← C_1, coeff_C,
      coeff_X]
    split_ifs <;> simp_all [eq_comm]
  refine ⟨fun h0 ↦ by
    simpa [hcoeff 0] using congrArg (fun q : MvPolynomial (Fin 2) ℂ ↦ q.coeff 0) h0, ?_⟩
  ext u; simp only [mem_support_iff, hcoeff, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> simp_all

private lemma maxLinearPairing_tropicalLine (w : Fin 2 → ℝ) :
    (1 + X 0 + X 1 : MvPolynomial (Fin 2) ℂ).maxLinearPairing w = max 0 (max (w 0) (w 1)) := by
  obtain ⟨hp_ne, hsupp⟩ := tropicalLine_spec
  have hd0 : dotProduct w (exponentCast (0 : Fin 2 →₀ ℕ)) = 0 := by simp
  have hd1 : dotProduct w (exponentCast (Finsupp.single (0 : Fin 2) 1)) = w 0 := by
    simp [dotProduct, Fin.sum_univ_two, exponentCast_apply]
  have hd2 : dotProduct w (exponentCast (Finsupp.single (1 : Fin 2) 1)) = w 1 := by
    simp [dotProduct, Fin.sum_univ_two, exponentCast_apply]
  refine le_antisymm ?_ (max_le (hd0 ▸ dotProduct_le_maxLinearPairing_of_mem_support
      (hsupp ▸ by simp) w) (max_le (hd1 ▸ dotProduct_le_maxLinearPairing_of_mem_support
      (hsupp ▸ by simp) w) (hd2 ▸ dotProduct_le_maxLinearPairing_of_mem_support
      (hsupp ▸ by simp) w)))
  rw [maxLinearPairing_eq_sup' hp_ne]
  refine Finset.sup'_le (support_nonempty.mpr hp_ne) _ fun u hu ↦ ?_
  rw [hsupp, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl <;> simp [hd1, hd2, le_max_iff]

/-- Complete characterization of edge outer normals of the planar tropical line `1 + X 0 + X 1`:
`w : Fin 2 → ℝ` is an edge outer normal iff `w` is a positive scalar multiple of `(-1, 0)`,
`(0, -1)`, or `(1, 1)`. -/
theorem isEdgeOuterNormal_tropicalLine_iff (w : Fin 2 → ℝ) :
    (1 + X 0 + X 1 : MvPolynomial (Fin 2) ℂ).IsEdgeOuterNormal w ↔
      (∃ c : ℝ, 0 < c ∧ w = c • ![(-1 : ℝ), 0]) ∨
      (∃ c : ℝ, 0 < c ∧ w = c • ![(0 : ℝ), -1]) ∨
      (∃ c : ℝ, 0 < c ∧ w = c • ![(1 : ℝ), 1]) := by
  let p : MvPolynomial (Fin 2) ℂ := 1 + X 0 + X 1
  obtain ⟨_, hsupp⟩ := tropicalLine_spec
  let u₀ : Fin 2 →₀ ℕ := 0; let u₁ : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let u₂ : Fin 2 →₀ ℕ := Finsupp.single 1 1
  have hd0 : ∀ v : Fin 2 → ℝ, dotProduct v (exponentCast u₀) = 0 := fun v ↦ by simp [u₀]
  have hd1 : ∀ v : Fin 2 → ℝ, dotProduct v (exponentCast u₁) = v 0 := fun v ↦ by
    simp [u₁, dotProduct, Fin.sum_univ_two, exponentCast_apply]
  have hd2 : ∀ v : Fin 2 → ℝ, dotProduct v (exponentCast u₂) = v 1 := fun v ↦ by
    simp [u₂, dotProduct, Fin.sum_univ_two, exponentCast_apply]
  have hu01 : u₀ ≠ u₁ := fun h ↦ by simpa [u₀, u₁] using Finsupp.ext_iff.mp h 0
  have hu02 : u₀ ≠ u₂ := fun h ↦ by simpa [u₀, u₂] using Finsupp.ext_iff.mp h 1
  have hu12 : u₁ ≠ u₂ := fun h ↦ by simpa [u₁, u₂] using Finsupp.ext_iff.mp h 0
  constructor
  · intro hw
    rcases (isEdgeOuterNormal_iff_exists_two_support).mp hw with
      ⟨hw_ne, a, ha, b, hb, hab, hda, hdb⟩
    rw [maxLinearPairing_tropicalLine] at hda hdb
    set M := max 0 (max (w 0) (w 1))
    have hM1 : w 0 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hM2 : w 1 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    have hpair : (0 = M ∧ w 0 = M) ∨ (0 = M ∧ w 1 = M) ∨ (w 0 = M ∧ w 1 = M) := by
      rw [hsupp, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact Or.inl ⟨hd0 w ▸ hda, hd1 w ▸ hdb⟩
      · exact Or.inr (Or.inl ⟨hd0 w ▸ hda, hd2 w ▸ hdb⟩)
      · exact Or.inl ⟨hd0 w ▸ hdb, hd1 w ▸ hda⟩
      · exact absurd rfl hab
      · exact Or.inr (Or.inr ⟨hd1 w ▸ hda, hd2 w ▸ hdb⟩)
      · exact Or.inr (Or.inl ⟨hd0 w ▸ hdb, hd2 w ▸ hda⟩)
      · exact Or.inr (Or.inr ⟨hd1 w ▸ hdb, hd2 w ▸ hda⟩)
      · exact absurd rfl hab
    rcases hpair with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
    · refine Or.inr (Or.inl ⟨-w 1, neg_pos.mpr (lt_of_le_of_ne (by linarith) fun h0' ↦
        hw_ne (by ext i; fin_cases i <;> simp [show w 0 = 0 by linarith, h0'])),
        by ext i; fin_cases i <;> simp [show w 0 = 0 by linarith]⟩)
    · refine Or.inl ⟨-w 0, neg_pos.mpr (lt_of_le_of_ne (by linarith) fun h0' ↦
        hw_ne (by ext i; fin_cases i <;> simp [h0', show w 1 = 0 by linarith])),
        by ext i; fin_cases i <;> simp [show w 1 = 0 by linarith]⟩
    · refine Or.inr (Or.inr ⟨w 0, lt_of_le_of_ne (by linarith [le_max_left 0 (max (w 0) (w 1))])
        fun h0' ↦ hw_ne (by ext i; fin_cases i <;> simp [← h0', show w 1 = w 0 by linarith]),
        by ext i; fin_cases i <;> simp [show w 1 = w 0 by linarith]⟩)
  · have hray : ∀ (v : Fin 2 → ℝ) (a b : Fin 2 →₀ ℕ), v ≠ 0 → a ∈ p.support → b ∈ p.support →
        a ≠ b → dotProduct v (exponentCast a) = p.maxLinearPairing v →
        dotProduct v (exponentCast b) = p.maxLinearPairing v →
        ∀ c : ℝ, 0 < c → p.IsEdgeOuterNormal (c • v) :=
      fun v a b hv ha hb hab hda hdb c hc ↦
        isEdgeOuterNormal_smul_pos hc ((isEdgeOuterNormal_iff_exists_two_support).mpr
          ⟨hv, a, ha, b, hb, hab, hda, hdb⟩)
    rintro (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
    · exact hray ![(-1 : ℝ), 0] u₀ u₂ (fun h ↦ by simpa using congrFun h 0)
        (hsupp ▸ by simp [u₀]) (hsupp ▸ by simp [u₂]) hu02
        (by rw [hd0, maxLinearPairing_tropicalLine]; norm_num)
        (by rw [hd2, maxLinearPairing_tropicalLine]; norm_num) c hc
    · exact hray ![(0 : ℝ), -1] u₀ u₁ (fun h ↦ by simpa using congrFun h 1)
        (hsupp ▸ by simp [u₀]) (hsupp ▸ by simp [u₁]) hu01
        (by rw [hd0, maxLinearPairing_tropicalLine]; norm_num)
        (by rw [hd1, maxLinearPairing_tropicalLine]; norm_num) c hc
    · exact hray ![(1 : ℝ), 1] u₁ u₂ (fun h ↦ by simpa using congrFun h 0)
        (hsupp ▸ by simp [u₁]) (hsupp ▸ by simp [u₂]) hu12
        (by rw [hd1, maxLinearPairing_tropicalLine]; norm_num)
        (by rw [hd2, maxLinearPairing_tropicalLine]; norm_num) c hc

/-- Complete characterization of recession directions of the planar tropical line zero locus
`V(1 + X 0 + X 1)`: `w ∈ Complex.recessionDir (1 + X 0 + X 1).polyZeroLocus` iff `w` is a
positive scalar multiple of `(-1, 0)`, `(0, -1)`, or `(1, 1)`. -/
theorem recessionDir_polyZeroLocus_tropicalLine_iff (w : Fin 2 → ℝ) :
    w ∈ Complex.recessionDir (1 + X 0 + X 1 : MvPolynomial (Fin 2) ℂ).polyZeroLocus ↔
      (∃ c : ℝ, 0 < c ∧ w = c • ![(-1 : ℝ), 0]) ∨
      (∃ c : ℝ, 0 < c ∧ w = c • ![(0 : ℝ), -1]) ∨
      (∃ c : ℝ, 0 < c ∧ w = c • ![(1 : ℝ), 1]) := by
  rw [recessionDir_polyZeroLocus_eq_edgeOuterNormals tropicalLine_spec.1]
  exact isEdgeOuterNormal_tropicalLine_iff w

/-- Concrete intended-domain witness for the planar tropical line `p = 1 + X 0 + X 1`:
`(-1, 0)`, `(0, -1)`, and `(1, 1)` are edge outer normals and tentacle directions of `V(p)`
(with corresponding unit tentacle directions in `EuclideanSpace ℝ (Fin 2)`), and every outer normal
of `p` is a positive scalar multiple of one of these three directions. -/
theorem exists_tropicalLine_tentacleDirections :
    let p : MvPolynomial (Fin 2) ℂ := 1 + X 0 + X 1
    p ≠ 0 ∧
      ![(-1 : ℝ), 0] ∈ Complex.recessionDir p.polyZeroLocus ∧
      ![(0 : ℝ), -1] ∈ Complex.recessionDir p.polyZeroLocus ∧
      ![(1 : ℝ), 1] ∈ Complex.recessionDir p.polyZeroLocus ∧
      WithLp.toLp 2 ![(-1 : ℝ), 0] ∈ Complex.unitTentacleDirections p.polyZeroLocus ∧
      WithLp.toLp 2 ![(0 : ℝ), -1] ∈ Complex.unitTentacleDirections p.polyZeroLocus ∧
      (1 / Real.sqrt 2) • WithLp.toLp 2 ![(1 : ℝ), 1] ∈
        Complex.unitTentacleDirections p.polyZeroLocus ∧
      ∀ w : Fin 2 → ℝ, p.IsEdgeOuterNormal w →
        (∃ c : ℝ, 0 < c ∧ w = c • ![(-1 : ℝ), 0]) ∨
        (∃ c : ℝ, 0 < c ∧ w = c • ![(0 : ℝ), -1]) ∨
        (∃ c : ℝ, 0 < c ∧ w = c • ![(1 : ℝ), 1]) := by
  intro p
  have hr1 : ![(-1 : ℝ), 0] ∈ Complex.recessionDir p.polyZeroLocus :=
    (recessionDir_polyZeroLocus_tropicalLine_iff _).mpr (Or.inl ⟨1, zero_lt_one, by simp⟩)
  have hr2 : ![(0 : ℝ), -1] ∈ Complex.recessionDir p.polyZeroLocus :=
    (recessionDir_polyZeroLocus_tropicalLine_iff _).mpr
      (Or.inr (Or.inl ⟨1, zero_lt_one, by simp⟩))
  have hr3 : ![(1 : ℝ), 1] ∈ Complex.recessionDir p.polyZeroLocus :=
    (recessionDir_polyZeroLocus_tropicalLine_iff _).mpr
      (Or.inr (Or.inr ⟨1, zero_lt_one, by simp⟩))
  have hunit : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 →
      ‖(WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2))‖ = 1 := fun x y hxy ↦ by
    rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, sq_abs, hxy]
  have hn3 :
      ‖(1 / Real.sqrt 2) • (WithLp.toLp 2 ![(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_pow]; norm_num
  refine ⟨tropicalLine_spec.1, hr1, hr2, hr3, ⟨hunit (-1) 0 (by norm_num), hr1⟩,
    ⟨hunit 0 (-1) (by norm_num), hr2⟩,
    ⟨hn3, by simpa using Complex.recessionDir_smul_pos (by positivity : 0 < 1 / Real.sqrt 2) hr3⟩,
    fun w hw ↦ (isEdgeOuterNormal_tropicalLine_iff w).mp hw⟩

/-- Sharpness counterexample for `p = 0`: `![1, 0]` belongs to
`Complex.recessionDir (0 : MvPolynomial (Fin 2) ℂ).polyZeroLocus`, whereas
`(0 : MvPolynomial (Fin 2) ℂ).IsEdgeOuterNormal w` fails for every `w`. -/
theorem exists_zero_recessionDir_not_isEdgeOuterNormal :
    ∃ w : Fin 2 → ℝ,
      w ∈ Complex.recessionDir (0 : MvPolynomial (Fin 2) ℂ).polyZeroLocus ∧
        ¬ (0 : MvPolynomial (Fin 2) ℂ).IsEdgeOuterNormal w := by
  refine ⟨![1, 0], ?_, not_isEdgeOuterNormal_zero ![1, 0]⟩
  rw [polyZeroLocus_zero, Complex.recessionDir_univ, Set.mem_ofPred_eq]
  intro h; have h0 := congrFun h 0; norm_num at h0

end Witnesses

end MvPolynomial
