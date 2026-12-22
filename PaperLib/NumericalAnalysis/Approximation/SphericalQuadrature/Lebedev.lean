module

public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import PaperLib.NumericalAnalysis.Approximation.SphericalQuadrature.Hyperinterpolation
public import PaperLib.NumericalAnalysis.Approximation.SphericalQuadrature.Octahedral
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Spherical Quadrature Rules, Lebedev Exactness, and Hyperinterpolation Bridge on $S^2$

This module defines spherical quadrature rules on the Euclidean unit sphere
$S^2 \subset \mathbb{R}^3$, their positivity, octahedral ($B_3$) invariance, and algebraic
exactness of degree $L$, and bridges degree-$L$ exactness to the general discrete
hyperinterpolation theory of `Hyperinterpolation.lean` and the spherical harmonic subspaces of
`SphericalHarmonic.lean`.

## Main declarations

* `Quadrature.SphericalQuadratureRule`, `Quadrature.SphericalQuadratureRule.quadInner`,
  `Quadrature.SphericalQuadratureRule.IsPositive`,
  `Quadrature.SphericalQuadratureRule.IsOctahedrallyInvariant`,
  `Quadrature.SphericalQuadratureRule.IsExactOfDegree`: spherical quadrature rules on $S^2$ and
  their structural predicates.
* `Quadrature.SphericalQuadratureRule.IsOctahedrallyInvariant.sum_comp_toSphereEquiv`,
  `Quadrature.SphericalQuadratureRule.IsOctahedrallyInvariant.sum_monomial_eq_zero_of_odd`:
  octahedral invariance of quadrature sums and vanishing on odd-exponent monomials.
* `Quadrature.spherePolySubmodule`, `Quadrature.mem_spherePolySubmodule_iff`,
  `Quadrature.harmonicSubmodule_eval_mem_spherePolySubmodule`,
  `Quadrature.sphericalHarmonicSubmodule_coe_mem_spherePolySubmodule`: polynomial restriction
  subspace $\mathcal{P}_d(S^2)$ and inclusion of degree-$\le d$ spherical harmonics.
* `Quadrature.SphericalQuadratureRule.IsExactOfDegree.isQuadratureExactOn`,
  `Quadrature.SphericalQuadratureRule.IsExactOfDegree.isQuadOrthonormal`,
  `Quadrature.SphericalQuadratureRule.IsExactOfDegree.hyperinterp_idempotent`,
  `Quadrature.SphericalQuadratureRule.IsExactOfDegree.l2_error_sub_hyperinterp_le`:
  bridge from degree-$L$ exactness on $S^2$ to exactness on
  $\mathcal{P}_{\lfloor L/2 \rfloor}(S^2)$, quadrature orthonormality, hyperinterpolation
  idempotence, and Sloan's $L^2(S^2)$ error bound.
* `Quadrature.lebedevAxialRule6`, `Quadrature.lebedevAxialRule6_isPositive`,
  `Quadrature.lebedevAxialRule6_isOctahedrallyInvariant`,
  `Quadrature.lebedevAxialRule6_isExactOfDegree_three`,
  `Quadrature.not_lebedevAxialRule6_isExactOfDegree_four`,
  `Quadrature.sphereLinearOrthonormalBasis`,
  `Quadrature.isQuadOrthonormal_lebedevAxialRule6_linearBasis`,
  `Quadrature.not_isOctahedrallyInvariant_antipodalRule2`,
  `Quadrature.not_isPositive_signedRule2`: concrete positive and negative witnesses on $S^2$.
-/

@[expose] public section

open MeasureTheory Metric
open scoped ENNReal

namespace Quadrature

/-! ### Section 1: Spherical quadrature rules and structural predicates -/

/-- A spherical quadrature rule on the Euclidean unit sphere $S^2 \subset \mathbb{R}^3$ indexed by
`κ`, consisting of nodes on $S^2$ and real weights. -/
@[ext]
structure SphericalQuadratureRule (κ : Type*) where
  /-- Quadrature nodes on the unit sphere $S^2 \subset \mathbb{R}^3$. -/
  nodes : κ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  /-- Real quadrature weights associated with `nodes`. -/
  weights : κ → ℝ

namespace SphericalQuadratureRule

section Predicates

variable {κ : Type*}

/-- Positivity of a spherical quadrature rule: every quadrature weight is strictly positive. -/
def IsPositive (Q : SphericalQuadratureRule κ) : Prop :=
  ∀ k : κ, 0 < Q.weights k

/-- Definitional unfolding of `SphericalQuadratureRule.IsPositive`. -/
theorem isPositive_def (Q : SphericalQuadratureRule κ) :
    Q.IsPositive = ∀ k : κ, 0 < Q.weights k := rfl

@[simp, grind =]
theorem isPositive_iff {Q : SphericalQuadratureRule κ} :
    Q.IsPositive ↔ ∀ k : κ, 0 < Q.weights k := Iff.rfl

/-- Under `Q.IsPositive`, every weight `Q.weights k` is strictly positive. -/
theorem IsPositive.weights_pos {Q : SphericalQuadratureRule κ} (hQ : Q.IsPositive) (k : κ) :
    0 < Q.weights k := hQ k

/-- Under `Q.IsPositive`, every weight `Q.weights k` is nonnegative. -/
theorem IsPositive.weights_nonneg {Q : SphericalQuadratureRule κ} (hQ : Q.IsPositive) (k : κ) :
    0 ≤ Q.weights k := (hQ k).le

/-- Octahedral ($B_3$) invariance of a spherical quadrature rule: every signed permutation
`g : EuclideanGeometry.SignedPerm 3` induces an index permutation `σ` preserving nodes and
weights. -/
def IsOctahedrallyInvariant (Q : SphericalQuadratureRule κ) : Prop :=
  ∀ g : EuclideanGeometry.SignedPerm 3,
    ∃ σ : Equiv.Perm κ, ∀ k : κ,
      g.toSphereEquiv 1 (Q.nodes k) = Q.nodes (σ k) ∧ Q.weights (σ k) = Q.weights k

/-- Definitional unfolding of `SphericalQuadratureRule.IsOctahedrallyInvariant`. -/
theorem isOctahedrallyInvariant_def (Q : SphericalQuadratureRule κ) :
    Q.IsOctahedrallyInvariant =
      ∀ g : EuclideanGeometry.SignedPerm 3,
        ∃ σ : Equiv.Perm κ, ∀ k : κ,
          g.toSphereEquiv 1 (Q.nodes k) = Q.nodes (σ k) ∧ Q.weights (σ k) = Q.weights k := rfl

@[simp, grind =]
theorem isOctahedrallyInvariant_iff {Q : SphericalQuadratureRule κ} :
    Q.IsOctahedrallyInvariant ↔
      ∀ g : EuclideanGeometry.SignedPerm 3,
        ∃ σ : Equiv.Perm κ, ∀ k : κ,
          g.toSphereEquiv 1 (Q.nodes k) = Q.nodes (σ k) ∧ Q.weights (σ k) = Q.weights k := Iff.rfl

section FiniteIndex

variable [Fintype κ]

/-- Algebraic exactness of degree `L` on $S^2$: every real polynomial in `3` variables of total
degree at most `L` is integrated exactly against `volume.toSphere`. -/
def IsExactOfDegree (Q : SphericalQuadratureRule κ) (L : ℕ) : Prop :=
  ∀ p : MvPolynomial (Fin 3) ℝ, p.totalDegree ≤ L →
    ∑ k : κ, Q.weights k * MvPolynomial.eval (Q.nodes k).val p =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        MvPolynomial.eval u.val p ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere

/-- Definitional unfolding of `SphericalQuadratureRule.IsExactOfDegree`. -/
theorem isExactOfDegree_def (Q : SphericalQuadratureRule κ) (L : ℕ) :
    Q.IsExactOfDegree L =
      (∀ p : MvPolynomial (Fin 3) ℝ, p.totalDegree ≤ L →
        ∑ k : κ, Q.weights k * MvPolynomial.eval (Q.nodes k).val p =
          ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            MvPolynomial.eval u.val p ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) :=
  rfl

@[simp, grind =]
theorem isExactOfDegree_iff {Q : SphericalQuadratureRule κ} {L : ℕ} :
    Q.IsExactOfDegree L ↔
      ∀ p : MvPolynomial (Fin 3) ℝ, p.totalDegree ≤ L →
        ∑ k : κ, Q.weights k * MvPolynomial.eval (Q.nodes k).val p =
          ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            MvPolynomial.eval u.val p ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
  Iff.rfl

/-- Exactness of degree `L₂` implies exactness of every lower degree `L₁ ≤ L₂`. -/
theorem IsExactOfDegree.mono {Q : SphericalQuadratureRule κ} {L₁ L₂ : ℕ}
    (hQ : Q.IsExactOfDegree L₂) (hle : L₁ ≤ L₂) : Q.IsExactOfDegree L₁ :=
  fun p hp ↦ hQ p (hp.trans hle)

/-- Any spherical quadrature rule exact of degree `L` has total weight equal to `4π`. -/
theorem IsExactOfDegree.sum_weights {Q : SphericalQuadratureRule κ} {L : ℕ}
    (hQ : Q.IsExactOfDegree L) : ∑ k : κ, Q.weights k = 4 * Real.pi := by
  have h1 := hQ 1 (by simp)
  simp only [map_one, mul_one, integral_const, smul_eq_mul,
    EuclideanGeometry.toSphere_volume_finThree_real_univ] at h1
  exact h1

/-- Discrete quadrature inner product associated with `Q : SphericalQuadratureRule κ`. -/
def quadInner (Q : SphericalQuadratureRule κ)
    (u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) : ℝ :=
  Quadrature.quadInner Q.weights Q.nodes u v

/-- Definitional bridge from `Q.quadInner` to `Quadrature.quadInner Q.weights Q.nodes`. -/
theorem quadInner_def (Q : SphericalQuadratureRule κ)
    (u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) :
    Q.quadInner u v = Quadrature.quadInner Q.weights Q.nodes u v := rfl

@[simp, grind =]
theorem quadInner_apply (Q : SphericalQuadratureRule κ)
    (u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) :
    Q.quadInner u v = ∑ k : κ, Q.weights k * u (Q.nodes k) * v (Q.nodes k) := rfl

/-- **Quadrature sum invariance**: an octahedrally invariant spherical quadrature rule leaves
`∑ k, Q.weights k * f (Q.nodes k)` invariant under every `g : EuclideanGeometry.SignedPerm 3`. -/
theorem IsOctahedrallyInvariant.sum_comp_toSphereEquiv {Q : SphericalQuadratureRule κ}
    (hQ : Q.IsOctahedrallyInvariant) (g : EuclideanGeometry.SignedPerm 3)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) :
    ∑ k : κ, Q.weights k * f (g.toSphereEquiv 1 (Q.nodes k)) =
      ∑ k : κ, Q.weights k * f (Q.nodes k) := by
  obtain ⟨σ, hσ⟩ := hQ g
  calc ∑ k : κ, Q.weights k * f (g.toSphereEquiv 1 (Q.nodes k))
      = ∑ k : κ, Q.weights (σ k) * f (Q.nodes (σ k)) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [(hσ k).1, (hσ k).2]
    _ = ∑ k : κ, Q.weights k * f (Q.nodes k) :=
        Equiv.sum_comp σ fun k ↦ Q.weights k * f (Q.nodes k)

/-- Octahedral invariance preserves the discrete quadrature inner product `Q.quadInner`. -/
theorem IsOctahedrallyInvariant.quadInner_comp_toSphereEquiv {Q : SphericalQuadratureRule κ}
    (hQ : Q.IsOctahedrallyInvariant) (g : EuclideanGeometry.SignedPerm 3)
    (u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) :
    Q.quadInner (fun x ↦ u (g.toSphereEquiv 1 x)) (fun x ↦ v (g.toSphereEquiv 1 x)) =
      Q.quadInner u v := by
  simpa only [quadInner_apply, mul_assoc] using
    hQ.sum_comp_toSphereEquiv g (fun x ↦ u x * v x)

/-- Every monomial with at least one odd coordinate exponent has zero quadrature sum under any
octahedrally invariant spherical quadrature rule on $S^2$. -/
theorem IsOctahedrallyInvariant.sum_monomial_eq_zero_of_odd {Q : SphericalQuadratureRule κ}
    (hQ : Q.IsOctahedrallyInvariant) (α : Fin 3 → ℕ) (hodd : ∃ i, Odd (α i)) :
    ∑ k : κ, Q.weights k * (∏ j : Fin 3, (Q.nodes k).val j ^ α j) = 0 := by
  obtain ⟨i, hi⟩ := hodd
  have hflip (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      (∏ j : Fin 3, ((EuclideanGeometry.SignedPerm.coordFlip i).toSphereEquiv 1 u).val j ^ α j) =
        -(∏ j : Fin 3, u.val j ^ α j) := by
    have hterm (j : Fin 3) :
        ((EuclideanGeometry.SignedPerm.coordFlip i).toSphereEquiv 1 u).val j ^ α j =
          if j = i then -(u.val i ^ α i) else u.val j ^ α j := by
      rw [EuclideanGeometry.SignedPerm.coe_toSphereEquiv_apply,
        EuclideanGeometry.SignedPerm.toLinearIsometryEquiv_coordFlip_apply]
      split_ifs with hj
      · subst hj; exact hi.neg_pow _
      · rfl
    simp_rw [hterm]
    rw [← Finset.mul_prod_erase Finset.univ
        (fun j ↦ if j = i then -(u.val i ^ α i) else u.val j ^ α j) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ u.val j ^ α j) (Finset.mem_univ i)]
    have hrest :
        (∏ j ∈ Finset.univ.erase i, if j = i then -(u.val i ^ α i) else u.val j ^ α j) =
          ∏ j ∈ Finset.univ.erase i, u.val j ^ α j :=
      Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
    simp [hrest]
  have hinv := hQ.sum_comp_toSphereEquiv (EuclideanGeometry.SignedPerm.coordFlip i)
    (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ ∏ j : Fin 3, u.val j ^ α j)
  simp_rw [hflip, mul_neg, Finset.sum_neg_distrib] at hinv
  linarith

end FiniteIndex

end Predicates

end SphericalQuadratureRule

/-! ### Section 2: Spherical polynomial subspace and harmonic inclusion -/

section SpherePolynomials

/-- The subspace $\mathcal{P}_d(S^2)$ of real functions on $S^2$ given by restricting
multivariate polynomials of total degree at most `d`. -/
noncomputable def spherePolySubmodule (d : ℕ) :
    Submodule ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) :=
  (MvPolynomial.restrictTotalDegree (Fin 3) ℝ d).map
    ((FunLike.coeLinearMap ℝ _).comp MvPolynomial.sphereEval.toLinearMap)

/-- Definitional unfolding of `Quadrature.spherePolySubmodule`. -/
theorem spherePolySubmodule_def (d : ℕ) :
    spherePolySubmodule d = (MvPolynomial.restrictTotalDegree (Fin 3) ℝ d).map
      ((FunLike.coeLinearMap ℝ _).comp MvPolynomial.sphereEval.toLinearMap) := rfl

@[simp, grind =]
theorem mem_spherePolySubmodule_iff {d : ℕ}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ} :
    f ∈ spherePolySubmodule d ↔
      ∃ p : MvPolynomial (Fin 3) ℝ, p.totalDegree ≤ d ∧
        ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, f u = MvPolynomial.eval u.val p := by
  rw [spherePolySubmodule_def, Submodule.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p, (MvPolynomial.mem_restrictTotalDegree (σ := Fin 3) (R := ℝ) (m := d) p).mp hp,
      fun u ↦ ?_⟩
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, FunLike.coeLinearMap_apply,
      MvPolynomial.sphereEval_apply, Algebra.algebraMap_self, RingHom.id_apply]
  · rintro ⟨p, hp, hfeq⟩
    refine ⟨p, (MvPolynomial.mem_restrictTotalDegree (σ := Fin 3) (R := ℝ) (m := d) p).mpr hp, ?_⟩
    ext u
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, FunLike.coeLinearMap_apply,
      MvPolynomial.sphereEval_apply, Algebra.algebraMap_self, RingHom.id_apply, hfeq u]

/-- Monotonicity of `spherePolySubmodule` in the polynomial degree bound. -/
theorem spherePolySubmodule_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    spherePolySubmodule d₁ ≤ spherePolySubmodule d₂ := fun _ hf ↦ by
  rcases mem_spherePolySubmodule_iff.mp hf with ⟨p, hp, hfeq⟩
  exact mem_spherePolySubmodule_iff.mpr ⟨p, hp.trans h, hfeq⟩

/-- The constant function `1` belongs to `spherePolySubmodule d` for every degree `d`. -/
theorem one_mem_spherePolySubmodule (d : ℕ) :
    (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (1 : ℝ)) ∈
      spherePolySubmodule d :=
  mem_spherePolySubmodule_iff.mpr ⟨1, by simp, fun _ ↦ by simp⟩

/-- Every coordinate function `u ↦ u.val i` belongs to `spherePolySubmodule d` whenever `1 ≤ d`. -/
theorem coord_mem_spherePolySubmodule {d : ℕ} (hd : 1 ≤ d) (i : Fin 3) :
    (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ u.val i) ∈
      spherePolySubmodule d :=
  mem_spherePolySubmodule_iff.mpr
    ⟨MvPolynomial.X i, (MvPolynomial.totalDegree_X i).le.trans hd, fun _ ↦ by simp⟩

/-- Every function in `spherePolySubmodule d` is continuous on $S^2$. -/
theorem continuous_of_mem_spherePolySubmodule {d : ℕ}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ} (hf : f ∈ spherePolySubmodule d) :
    Continuous f := by
  rcases Submodule.mem_map.mp hf with ⟨p, -, rfl⟩
  exact (MvPolynomial.sphereEval p).continuous

/-- Every harmonic polynomial in `MvPolynomial.harmonicSubmodule (Fin 3) ℝ k` with `k ≤ d`
restricts to a function in `spherePolySubmodule d`. -/
theorem harmonicSubmodule_eval_mem_spherePolySubmodule {k d : ℕ} (hkd : k ≤ d)
    {p : MvPolynomial (Fin 3) ℝ} (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ k) :
    (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ MvPolynomial.eval u.val p) ∈
      spherePolySubmodule d :=
  mem_spherePolySubmodule_iff.mpr
    ⟨p, (MvPolynomial.mem_harmonicSubmodule_iff.mp hp).1.totalDegree_le.trans hkd, fun _ ↦ rfl⟩

/-- Every spherical harmonic in `MvPolynomial.sphericalHarmonicSubmodule (Fin 3) k` with `k ≤ d`
coerces into `spherePolySubmodule d`. -/
theorem sphericalHarmonicSubmodule_coe_mem_spherePolySubmodule {k d : ℕ} (hkd : k ≤ d)
    {Y : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin 3) k) :
    (Y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) ∈ spherePolySubmodule d := by
  rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY with ⟨p, hp, rfl⟩
  exact Submodule.mem_map_of_mem
    ((MvPolynomial.mem_restrictTotalDegree (σ := Fin 3) (R := ℝ) (m := d) p).mpr
      ((MvPolynomial.mem_harmonicSubmodule_iff.mp hp).1.totalDegree_le.trans hkd))

end SpherePolynomials

/-! ### Section 3: Bridge to `Hyperinterpolation.lean` -/

namespace SphericalQuadratureRule

section HyperinterpolationBridge

variable {κ : Type*} [Fintype κ]

/-- **Polynomial exactness bridge**: if `Q` is exact of degree `L`, then `(Q.weights, Q.nodes)` is
quadrature-exact for `volume.toSphere` on `spherePolySubmodule d` whenever `2 * d ≤ L`. -/
theorem IsExactOfDegree.isQuadratureExactOn_of_two_mul_le {Q : SphericalQuadratureRule κ}
    {L d : ℕ} (hQ : Q.IsExactOfDegree L) (hd : 2 * d ≤ L) :
    Quadrature.IsQuadratureExactOn Q.weights Q.nodes
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere (spherePolySubmodule d) := by
  intro u hu v hv
  rcases mem_spherePolySubmodule_iff.mp hu with ⟨p, hp, hup⟩
  rcases mem_spherePolySubmodule_iff.mp hv with ⟨q, hq, hvq⟩
  have hcont : Continuous (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ u x * v x) :=
    (continuous_of_mem_spherePolySubmodule hu).mul (continuous_of_mem_spherePolySubmodule hv)
  refine ⟨hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), ?_⟩
  have hdeg : (p * q).totalDegree ≤ L :=
    (MvPolynomial.totalDegree_mul p q).trans (by omega)
  have hexact := hQ (p * q) hdeg
  have hlhs : Quadrature.quadInner Q.weights Q.nodes u v =
      ∑ k : κ, Q.weights k * MvPolynomial.eval (Q.nodes k).val (p * q) := by
    rw [Quadrature.quadInner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, ← hup (Q.nodes k), ← hvq (Q.nodes k), mul_assoc]
  have hrhs :
      (∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          MvPolynomial.eval x.val (p * q) ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) =
        ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          u x * v x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [map_mul, ← hup x, ← hvq x])
  rw [hlhs, hexact, hrhs]

/-- **Half-degree exactness bridge**: if `Q` is exact of degree `L`, then `(Q.weights, Q.nodes)` is
quadrature-exact for `volume.toSphere` on `spherePolySubmodule (L / 2)`. -/
theorem IsExactOfDegree.isQuadratureExactOn {Q : SphericalQuadratureRule κ} {L : ℕ}
    (hQ : Q.IsExactOfDegree L) :
    Quadrature.IsQuadratureExactOn Q.weights Q.nodes
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere (spherePolySubmodule (L / 2)) :=
  hQ.isQuadratureExactOn_of_two_mul_le (Nat.mul_div_le L 2)

/-- Every spherical harmonic of degree `k ≤ L / 2` lies in `spherePolySubmodule (L / 2)`, where a
degree-`L` exact rule is exact. -/
theorem IsExactOfDegree.quadInner_sphericalHarmonic_eq_integral {Q : SphericalQuadratureRule κ}
    {L k₁ k₂ : ℕ} (hQ : Q.IsExactOfDegree L) (hk₁ : k₁ ≤ L / 2) (hk₂ : k₂ ≤ L / 2)
    {Y₁ Y₂ : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)}
    (hY₁ : Y₁ ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin 3) k₁)
    (hY₂ : Y₂ ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin 3) k₂) :
    Q.quadInner Y₁ Y₂ =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        Y₁ u * Y₂ u ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
  hQ.isQuadratureExactOn.quadInner_eq_integral
    (sphericalHarmonicSubmodule_coe_mem_spherePolySubmodule hk₁ hY₁)
    (sphericalHarmonicSubmodule_coe_mem_spherePolySubmodule hk₂ hY₂)

/-- **Orthonormality transfer on $S^2$**: if `Q` is exact of degree `L` and `Y` is an
$L^2(S^2)$-orthonormal family in `spherePolySubmodule (L / 2)`, then `Y` is quadrature-orthonormal
for `(Q.weights, Q.nodes)`. -/
theorem IsExactOfDegree.isQuadOrthonormal {ι : Type*} {Q : SphericalQuadratureRule κ} {L : ℕ}
    (hQ : Q.IsExactOfDegree L)
    {Y : ι → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ}
    (hYV : ∀ i, Y i ∈ spherePolySubmodule (L / 2))
    (hnorm : ∀ i, ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Y i u * Y i u ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere = 1)
    (horth : Pairwise fun i j ↦ ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Y i u * Y j u ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere = 0) :
    Quadrature.IsQuadOrthonormal Q.weights Q.nodes Y :=
  hQ.isQuadratureExactOn.isQuadOrthonormal hYV hnorm horth

/-- Kronecker-delta form of $L^2(S^2)$-to-quadrature orthonormality transfer on $S^2$. -/
theorem IsExactOfDegree.isQuadOrthonormal_of_ite {ι : Type*} [DecidableEq ι]
    {Q : SphericalQuadratureRule κ} {L : ℕ} (hQ : Q.IsExactOfDegree L)
    {Y : ι → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ}
    (hYV : ∀ i, Y i ∈ spherePolySubmodule (L / 2))
    (horth : ∀ i j, ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Y i u * Y j u ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
        if i = j then 1 else 0) :
    Quadrature.IsQuadOrthonormal Q.weights Q.nodes Y :=
  hQ.isQuadratureExactOn.isQuadOrthonormal_of_ite hYV horth

/-- **Hyperinterpolation idempotence on $S^2$**: for a degree-`L` exact rule `Q` and a finite
$L^2(S^2)$-orthonormal family `Y` in `spherePolySubmodule (L / 2)`, Sloan's hyperinterpolation
operator is a projection (`P² = P`). -/
theorem IsExactOfDegree.hyperinterp_idempotent {ι : Type*} [Fintype ι]
    {Q : SphericalQuadratureRule κ} {L : ℕ} (hQ : Q.IsExactOfDegree L)
    {Y : ι → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ}
    (hYV : ∀ i, Y i ∈ spherePolySubmodule (L / 2))
    (hnorm : ∀ i, ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Y i u * Y i u ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere = 1)
    (horth : Pairwise fun i j ↦ ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Y i u * Y j u ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere = 0)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) :
    Quadrature.hyperinterp Q.weights Q.nodes Y (Quadrature.hyperinterp Q.weights Q.nodes Y f) =
      Quadrature.hyperinterp Q.weights Q.nodes Y f :=
  Quadrature.hyperinterp_idempotent (hQ.isQuadOrthonormal hYV hnorm horth) f

/-- **Sloan's $L^2(S^2)$ hyperinterpolation error bound for spherical quadrature rules**:
if `Q` has positive weights and is exact of degree `L`, and `Y` is a finite $L^2(S^2)$-orthonormal
family spanning `spherePolySubmodule (L / 2)`, then for every `AEStronglyMeasurable` function `f`
and every `p ∈ spherePolySubmodule (L / 2)` with uniform error `|f u - p u| ≤ M` (`0 ≤ M`), the
$L^2(S^2)$ hyperinterpolation error is at most `4 * Real.sqrt Real.pi * M`. -/
theorem IsExactOfDegree.l2_error_sub_hyperinterp_le {ι : Type*} [Fintype ι]
    {Q : SphericalQuadratureRule κ} {L : ℕ} (hpos : Q.IsPositive) (hQ : Q.IsExactOfDegree L)
    {Y : ι → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ}
    (hspan : Submodule.span ℝ (Set.range Y) = spherePolySubmodule (L / 2))
    (hnorm : ∀ i, ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Y i u * Y i u ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere = 1)
    (horth : Pairwise fun i j ↦ ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Y i u * Y j u ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere = 0)
    {f p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere)
    (hp : p ∈ spherePolySubmodule (L / 2)) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ u, |f u - p u| ≤ M) :
    Real.sqrt (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (f u - Quadrature.hyperinterp Q.weights Q.nodes Y f u) ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) ≤
      4 * Real.sqrt Real.pi * M := by
  have hYV : ∀ i, Y i ∈ spherePolySubmodule (L / 2) := fun i ↦
    hspan ▸ Submodule.subset_span ⟨i, rfl⟩
  have hexact_span : Quadrature.IsQuadratureExactOn Q.weights Q.nodes
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere (Submodule.span ℝ (Set.range Y)) := by
    rw [hspan]; exact hQ.isQuadratureExactOn
  have hY : Quadrature.IsQuadOrthonormal Q.weights Q.nodes Y :=
    hQ.isQuadOrthonormal hYV hnorm horth
  have hone : (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (1 : ℝ)) ∈
      Submodule.span ℝ (Set.range Y) := by
    rw [hspan]; exact one_mem_spherePolySubmodule (L / 2)
  have hbound' := Quadrature.l2_error_sub_hyperinterp_le_of_aestronglyMeasurable
    hpos.weights_nonneg hexact_span hY hone hf_meas (hspan ▸ hp) hM hbound
  have hconst : 2 * Real.sqrt ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real Set.univ)
      * M = 4 * Real.sqrt Real.pi * M := by
    rw [EuclideanGeometry.toSphere_volume_finThree_real_univ,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  rwa [hconst] at hbound'

end HyperinterpolationBridge

end SphericalQuadratureRule

/-! ### Section 4: Canonical 6-node axial Lebedev witness and negative witnesses -/

section CanonicalWitnesses

/-- The canonical 6-node axial octahedral Lebedev rule on $S^2$ with nodes `±e₀, ±e₁, ±e₂` and
equal weights `2π / 3`. -/
noncomputable def lebedevAxialRule6 : SphericalQuadratureRule (Fin 6) where
  nodes := EuclideanGeometry.lebedevAxialNodes
  weights := fun _ ↦ EuclideanGeometry.lebedevAxialWeight

/-- Definitional equation for `lebedevAxialRule6.nodes`. -/
@[simp, grind =]
theorem lebedevAxialRule6_nodes (k : Fin 6) :
    lebedevAxialRule6.nodes k = EuclideanGeometry.lebedevAxialNodes k := rfl

/-- Definitional equation for `lebedevAxialRule6.weights`. -/
@[simp, grind =]
theorem lebedevAxialRule6_weights (k : Fin 6) :
    lebedevAxialRule6.weights k = EuclideanGeometry.lebedevAxialWeight := rfl

/-- **Positive witness**: all weights of `lebedevAxialRule6` are strictly positive. -/
theorem lebedevAxialRule6_isPositive : lebedevAxialRule6.IsPositive :=
  fun _ ↦ EuclideanGeometry.lebedevAxialWeight_pos

/-- **Positive witness**: `lebedevAxialRule6` is octahedrally ($B_3$) invariant. -/
theorem lebedevAxialRule6_isOctahedrallyInvariant :
    lebedevAxialRule6.IsOctahedrallyInvariant := fun g ↦
  ⟨EuclideanGeometry.lebedevAxialFinEquiv g, fun k ↦
    ⟨EuclideanGeometry.toSphereEquiv_lebedevAxialNodes g k, rfl⟩⟩

/-- **Positive witness**: `lebedevAxialRule6` is exact of degree `3` on $S^2$. -/
theorem lebedevAxialRule6_isExactOfDegree_three : lebedevAxialRule6.IsExactOfDegree 3 :=
  fun p hp ↦ EuclideanGeometry.sum_lebedevAxialWeight_mul_eval_eq_integral_of_totalDegree_le_three
    p hp

/-- **Negative sharpness witness**: `lebedevAxialRule6` is not exact of degree `4` on $S^2$. -/
theorem not_lebedevAxialRule6_isExactOfDegree_four : ¬ lebedevAxialRule6.IsExactOfDegree 4 := by
  intro h
  obtain ⟨p, hdeg, hne⟩ := EuclideanGeometry.exists_mvPolynomial_totalDegree_four_ne_integral
  exact hne (h p hdeg.le)

/-- `lebedevAxialRule6` is quadrature-exact for `volume.toSphere` on `spherePolySubmodule 1`. -/
theorem lebedevAxialRule6_isQuadratureExactOn_one :
    Quadrature.IsQuadratureExactOn lebedevAxialRule6.weights lebedevAxialRule6.nodes
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere (spherePolySubmodule 1) :=
  lebedevAxialRule6_isExactOfDegree_three.isQuadratureExactOn

/-- Explicit `4`-element $L^2(S^2)$-orthonormal basis of `spherePolySubmodule 1`:
`{1 / √(4π), √(3/(4π)) x, √(3/(4π)) y, √(3/(4π)) z}`. -/
noncomputable def sphereLinearOrthonormalBasis :
    Fin 4 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ
  | 0 => fun _ ↦ 1 / Real.sqrt (4 * Real.pi)
  | 1 => fun u ↦ Real.sqrt (3 / (4 * Real.pi)) * u.val 0
  | 2 => fun u ↦ Real.sqrt (3 / (4 * Real.pi)) * u.val 1
  | 3 => fun u ↦ Real.sqrt (3 / (4 * Real.pi)) * u.val 2

@[simp, grind =]
theorem sphereLinearOrthonormalBasis_zero (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphereLinearOrthonormalBasis 0 u = 1 / Real.sqrt (4 * Real.pi) := rfl

@[simp, grind =]
theorem sphereLinearOrthonormalBasis_one (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphereLinearOrthonormalBasis 1 u = Real.sqrt (3 / (4 * Real.pi)) * u.val 0 := rfl

@[simp, grind =]
theorem sphereLinearOrthonormalBasis_two (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphereLinearOrthonormalBasis 2 u = Real.sqrt (3 / (4 * Real.pi)) * u.val 1 := rfl

@[simp, grind =]
theorem sphereLinearOrthonormalBasis_three (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphereLinearOrthonormalBasis 3 u = Real.sqrt (3 / (4 * Real.pi)) * u.val 2 := rfl

/-- Every element of `sphereLinearOrthonormalBasis` belongs to `spherePolySubmodule 1`. -/
theorem sphereLinearOrthonormalBasis_mem (i : Fin 4) :
    sphereLinearOrthonormalBasis i ∈ spherePolySubmodule 1 := by
  fin_cases i
  · exact mem_spherePolySubmodule_iff.mpr
      ⟨MvPolynomial.C (1 / Real.sqrt (4 * Real.pi)), by rw [MvPolynomial.totalDegree_C]; omega,
        fun _ ↦ by simp⟩
  · exact mem_spherePolySubmodule_iff.mpr
      ⟨MvPolynomial.C (Real.sqrt (3 / (4 * Real.pi))) * MvPolynomial.X 0,
        (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X]),
        fun _ ↦ by simp⟩
  · exact mem_spherePolySubmodule_iff.mpr
      ⟨MvPolynomial.C (Real.sqrt (3 / (4 * Real.pi))) * MvPolynomial.X 1,
        (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X]),
        fun _ ↦ by simp⟩
  · exact mem_spherePolySubmodule_iff.mpr
      ⟨MvPolynomial.C (Real.sqrt (3 / (4 * Real.pi))) * MvPolynomial.X 2,
        (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X]),
        fun _ ↦ by simp⟩

/-- `sphereLinearOrthonormalBasis` spans `spherePolySubmodule 1`. -/
theorem span_sphereLinearOrthonormalBasis :
    Submodule.span ℝ (Set.range sphereLinearOrthonormalBasis) = spherePolySubmodule 1 := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i, rfl⟩; exact sphereLinearOrthonormalBasis_mem i
  · intro f hf
    rcases mem_spherePolySubmodule_iff.mp hf with ⟨p, hp, hfeq⟩
    have hc0 : Real.sqrt (4 * Real.pi) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    have hc1 : Real.sqrt (3 / (4 * Real.pi)) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    have h1_mem : (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (1 : ℝ)) ∈
        Submodule.span ℝ (Set.range sphereLinearOrthonormalBasis) := by
      have heq : (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (1 : ℝ)) =
          Real.sqrt (4 * Real.pi) • sphereLinearOrthonormalBasis 0 := by
        ext u
        rw [Pi.smul_apply, smul_eq_mul, sphereLinearOrthonormalBasis_zero,
          mul_one_div_cancel hc0]
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    have hcoord_mem (j : Fin 3) :
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ u.val j) ∈
          Submodule.span ℝ (Set.range sphereLinearOrthonormalBasis) := by
      have hidx : ∃ i : Fin 4, ∀ u, sphereLinearOrthonormalBasis i u =
          Real.sqrt (3 / (4 * Real.pi)) * u.val j := by
        fin_cases j
        · exact ⟨1, fun _ ↦ rfl⟩
        · exact ⟨2, fun _ ↦ rfl⟩
        · exact ⟨3, fun _ ↦ rfl⟩
      obtain ⟨i, hi⟩ := hidx
      have heq : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ u.val j) =
          (Real.sqrt (3 / (4 * Real.pi)))⁻¹ • sphereLinearOrthonormalBasis i := by
        ext u
        rw [Pi.smul_apply, smul_eq_mul, hi u, inv_mul_cancel_left₀ hc1]
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hf_sum : f = ∑ α ∈ p.support,
        p.coeff α • (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          ∏ j : Fin 3, u.val j ^ α j) := by
      ext u; rw [hfeq u, MvPolynomial.eval_eq', Finset.sum_apply]
      simp [Pi.smul_apply, smul_eq_mul]
    rw [hf_sum]
    refine Submodule.sum_mem _ fun α hα ↦ Submodule.smul_mem _ _ ?_
    have hdeg : ∑ j : Fin 3, α j ≤ 1 := by
      have hlt := MvPolynomial.le_totalDegree hα
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hlt
      exact hlt.trans hp
    rw [Fin.sum_univ_three] at hdeg
    by_cases h0 : α 0 + α 1 + α 2 = 0
    · have hα0 : ∀ j : Fin 3, α j = 0
        | 0 => by omega
        | 1 => by omega
        | 2 => by omega
      have hfun : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          ∏ j : Fin 3, u.val j ^ α j) = fun _ ↦ 1 := by
        ext u; simp [hα0]
      rwa [hfun]
    · have hsingle : ∃ j : Fin 3, α j = 1 ∧ ∀ l ≠ j, α l = 0 := by
        rcases eq_or_ne (α 0) 1 with hα0 | hα0
        · exact ⟨0, hα0, fun | 0 => by simp | 1 => by omega | 2 => by omega⟩
        · rcases eq_or_ne (α 1) 1 with hα1 | hα1
          · exact ⟨1, hα1, fun | 0 => by omega | 1 => by simp | 2 => by omega⟩
          · exact ⟨2, by omega, fun | 0 => by omega | 1 => by omega | 2 => by simp⟩
      obtain ⟨j, hj1, hj0⟩ := hsingle
      have hfun : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          ∏ l : Fin 3, u.val l ^ α l) = fun u ↦ u.val j := by
        ext u
        rw [Finset.prod_eq_single j (fun l _ hl ↦ by rw [hj0 l hl, pow_zero])
          (fun hj' ↦ (hj' (Finset.mem_univ j)).elim), hj1, pow_one]
      rw [hfun]; exact hcoord_mem j

private lemma integral_coord_toSphere_finThree (j : Fin 3) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        u.val j ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere = 0 := by
  have h := EuclideanGeometry.integral_monomial_toSphere_eq_zero_of_odd (n := 3)
    (fun l ↦ if l = j then 1 else 0) ⟨j, by simp⟩
  refine Eq.trans ?_ h
  congr 1; funext u
  rw [Finset.prod_eq_single j (fun l _ hl ↦ by simp [hl]) (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
  simp

private lemma integral_coord_mul_coord_toSphere_finThree {j l : Fin 3} (hjl : j ≠ l) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        u.val j * u.val l ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere = 0 := by
  have h := EuclideanGeometry.integral_monomial_toSphere_eq_zero_of_odd (n := 3)
    (fun r ↦ if r = j ∨ r = l then 1 else 0) ⟨j, by simp⟩
  refine Eq.trans ?_ h
  congr 1; funext u
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase (Finset.univ.erase j) _
      (Finset.mem_erase.mpr ⟨hjl.symm, Finset.mem_univ l⟩)]
  have hrest :
      ∏ r ∈ (Finset.univ.erase j).erase l, u.val r ^ (if r = j ∨ r = l then 1 else 0) = 1 :=
    Finset.prod_eq_one fun r hr ↦ by
      have hrl : r ≠ l := (Finset.mem_erase.mp hr).1
      have hrj : r ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      simp [hrj, hrl]
  rw [hrest]; simp

private lemma integral_const_mul_coord_toSphere (c : ℝ) (j : Fin 3) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        c * u.val j ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere = 0 := by
  rw [integral_const_mul, integral_coord_toSphere_finThree j, mul_zero]

private lemma integral_linearBasis_coord_pair (j l : Fin 3) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (Real.sqrt (3 / (4 * Real.pi)) * u.val j) * (Real.sqrt (3 / (4 * Real.pi)) * u.val l)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      if j = l then 1 else 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h4pi : (4 * Real.pi) ≠ 0 := by positivity
  have hfac : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (Real.sqrt (3 / (4 * Real.pi)) * u.val j) * (Real.sqrt (3 / (4 * Real.pi)) * u.val l) =
        (Real.sqrt (3 / (4 * Real.pi)) * Real.sqrt (3 / (4 * Real.pi))) * (u.val j * u.val l) :=
    fun _ ↦ by ring
  simp_rw [hfac, integral_const_mul]
  by_cases hjl : j = l
  · subst hjl
    simp only [↓reduceIte, ← sq, Real.sq_sqrt (by positivity : 0 ≤ 3 / (4 * Real.pi)),
      EuclideanGeometry.integral_coord_sq_toSphere_finThree j]
    field_simp [h4pi]
  · simp only [hjl, ↓reduceIte, integral_coord_mul_coord_toSphere_finThree hjl, mul_zero]

/-- $L^2(S^2)$-orthonormality of `sphereLinearOrthonormalBasis` against `volume.toSphere`. -/
theorem integral_sphereLinearOrthonormalBasis_mul (i j : Fin 4) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        sphereLinearOrthonormalBasis i u * sphereLinearOrthonormalBasis j u
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      if i = j then 1 else 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h4pi : (4 * Real.pi) ≠ 0 := by positivity
  match i, j with
  | 0, 0 =>
    simp only [sphereLinearOrthonormalBasis_zero, ↓reduceIte, integral_const, smul_eq_mul,
      EuclideanGeometry.toSphere_volume_finThree_real_univ]
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by positivity)]
    field_simp [h4pi]
  | 0, 1 =>
    simpa [sphereLinearOrthonormalBasis_zero, sphereLinearOrthonormalBasis_one, mul_assoc] using
      integral_const_mul_coord_toSphere
        (1 / Real.sqrt (4 * Real.pi) * Real.sqrt (3 / (4 * Real.pi))) 0
  | 0, 2 =>
    simpa [sphereLinearOrthonormalBasis_zero, sphereLinearOrthonormalBasis_two, mul_assoc] using
      integral_const_mul_coord_toSphere
        (1 / Real.sqrt (4 * Real.pi) * Real.sqrt (3 / (4 * Real.pi))) 1
  | 0, 3 =>
    simpa [sphereLinearOrthonormalBasis_zero, sphereLinearOrthonormalBasis_three, mul_assoc] using
      integral_const_mul_coord_toSphere
        (1 / Real.sqrt (4 * Real.pi) * Real.sqrt (3 / (4 * Real.pi))) 2
  | 1, 0 =>
    simpa [sphereLinearOrthonormalBasis_zero, sphereLinearOrthonormalBasis_one,
      mul_right_comm] using
      integral_const_mul_coord_toSphere
        (Real.sqrt (3 / (4 * Real.pi)) * (1 / Real.sqrt (4 * Real.pi))) 0
  | 2, 0 =>
    simpa [sphereLinearOrthonormalBasis_zero, sphereLinearOrthonormalBasis_two,
      mul_right_comm] using
      integral_const_mul_coord_toSphere
        (Real.sqrt (3 / (4 * Real.pi)) * (1 / Real.sqrt (4 * Real.pi))) 1
  | 3, 0 =>
    simpa [sphereLinearOrthonormalBasis_zero, sphereLinearOrthonormalBasis_three,
      mul_right_comm] using
      integral_const_mul_coord_toSphere
        (Real.sqrt (3 / (4 * Real.pi)) * (1 / Real.sqrt (4 * Real.pi))) 2
  | 1, 1 => simpa using integral_linearBasis_coord_pair 0 0
  | 1, 2 => simpa using integral_linearBasis_coord_pair 0 1
  | 1, 3 => simpa using integral_linearBasis_coord_pair 0 2
  | 2, 1 => simpa using integral_linearBasis_coord_pair 1 0
  | 2, 2 => simpa using integral_linearBasis_coord_pair 1 1
  | 2, 3 => simpa using integral_linearBasis_coord_pair 1 2
  | 3, 1 => simpa using integral_linearBasis_coord_pair 2 0
  | 3, 2 => simpa using integral_linearBasis_coord_pair 2 1
  | 3, 3 => simpa using integral_linearBasis_coord_pair 2 2

/-- **Concrete $N = 1$ quadrature orthonormality witness**: the `4`-element orthonormal linear
polynomial basis on $S^2$ is quadrature-orthonormal for the 6-node axial Lebedev rule. -/
theorem isQuadOrthonormal_lebedevAxialRule6_linearBasis :
    Quadrature.IsQuadOrthonormal lebedevAxialRule6.weights lebedevAxialRule6.nodes
      sphereLinearOrthonormalBasis :=
  lebedevAxialRule6_isExactOfDegree_three.isQuadOrthonormal_of_ite
    sphereLinearOrthonormalBasis_mem integral_sphereLinearOrthonormalBasis_mul

/-- **Concrete hyperinterpolation idempotence witness** for `lebedevAxialRule6` on degree-`≤ 1`
spherical polynomials. -/
theorem hyperinterp_idempotent_lebedevAxialRule6
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) :
    Quadrature.hyperinterp lebedevAxialRule6.weights lebedevAxialRule6.nodes
        sphereLinearOrthonormalBasis
        (Quadrature.hyperinterp lebedevAxialRule6.weights lebedevAxialRule6.nodes
          sphereLinearOrthonormalBasis f) =
      Quadrature.hyperinterp lebedevAxialRule6.weights lebedevAxialRule6.nodes
        sphereLinearOrthonormalBasis f :=
  Quadrature.hyperinterp_idempotent isQuadOrthonormal_lebedevAxialRule6_linearBasis f

/-- **Concrete Sloan $L^2(S^2)$ error bound witness** for `lebedevAxialRule6` on degree-`≤ 1`
spherical polynomials. -/
theorem l2_error_sub_hyperinterp_lebedevAxialRule6_le
    {f p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere)
    (hp : p ∈ spherePolySubmodule 1) {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ u, |f u - p u| ≤ M) :
    Real.sqrt (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (f u - Quadrature.hyperinterp lebedevAxialRule6.weights lebedevAxialRule6.nodes
          sphereLinearOrthonormalBasis f u) ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) ≤
      4 * Real.sqrt Real.pi * M :=
  lebedevAxialRule6_isExactOfDegree_three.l2_error_sub_hyperinterp_le
    lebedevAxialRule6_isPositive span_sphereLinearOrthonormalBasis
    (fun i ↦ by simpa using integral_sphereLinearOrthonormalBasis_mul i i)
    (fun i j hij ↦ by simpa [hij] using integral_sphereLinearOrthonormalBasis_mul i j)
    hf_meas hp hM hbound

/-- Two-node antipodal pole rule on `Fin 2` placing equal weights `2π` at the north and south poles
`±e₂` on $S^2$. -/
noncomputable def antipodalPoleRule2 : SphericalQuadratureRule (Fin 2) where
  nodes k := EuclideanGeometry.lebedevAxialNodes (if k = 0 then 4 else 5)
  weights _ := 2 * Real.pi

/-- **Negative witness for octahedral invariance**: the `[Nontrivial]` `Fin 2` antipodal pole rule
at `±e₂` is not octahedrally invariant (swapping axes `0` and `2` maps `+e₂` to `+e₀`). -/
theorem not_isOctahedrallyInvariant_antipodalRule2 :
    ¬ antipodalPoleRule2.IsOctahedrallyInvariant := by
  intro h
  obtain ⟨σ, hσ⟩ := h (EuclideanGeometry.SignedPerm.ofPerm (Equiv.swap 0 2))
  have h0 := congrArg (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ u.val 0)
    (hσ 0).1
  have hlhs :
      (((EuclideanGeometry.SignedPerm.ofPerm (Equiv.swap (0 : Fin 3) 2)).toSphereEquiv 1
        (antipodalPoleRule2.nodes 0)) : EuclideanSpace ℝ (Fin 3)) 0 = 1 := by
    rw [EuclideanGeometry.SignedPerm.coe_toSphereEquiv_apply,
      EuclideanGeometry.SignedPerm.toLinearIsometryEquiv_apply_apply]
    simp only [EuclideanGeometry.SignedPerm.ofPerm_sign, EuclideanGeometry.SignedPerm.ofPerm_perm,
      Equiv.symm_swap, Equiv.swap_apply_left, one_mul, antipodalPoleRule2, ↓reduceIte,
      EuclideanGeometry.coe_lebedevAxialNodes_apply]
    have hidx : EuclideanGeometry.lebedevAxialIndexEquiv 4 = (2, false) := by decide
    simp [hidx]
  have hrhs : (antipodalPoleRule2.nodes (σ 0) : EuclideanSpace ℝ (Fin 3)) 0 = 0 := by
    have h4 : EuclideanGeometry.lebedevAxialIndexEquiv 4 = (2, false) := by decide
    have h5 : EuclideanGeometry.lebedevAxialIndexEquiv 5 = (2, true) := by decide
    match hσ0 : σ 0 with
    | 0 => simp [antipodalPoleRule2, EuclideanGeometry.coe_lebedevAxialNodes_apply, h4]
    | 1 => simp [antipodalPoleRule2, EuclideanGeometry.coe_lebedevAxialNodes_apply, h5]
  linarith

/-- **Negative witness for positivity**: a `[Nontrivial]` `Fin 2` spherical quadrature rule with
mixed-sign weights fails `SphericalQuadratureRule.IsPositive`. -/
theorem not_isPositive_signedRule2 :
    ¬ (⟨fun k : Fin 2 ↦ EuclideanGeometry.lebedevAxialNodes (if k = 0 then 4 else 5),
        fun k : Fin 2 ↦ if k = 0 then (1 : ℝ) else -1⟩ :
      SphericalQuadratureRule (Fin 2)).IsPositive := by
  intro h
  have h1 := h 1
  norm_num at h1

end CanonicalWitnesses

end Quadrature

end
