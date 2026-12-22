module

public import PaperLib.Analysis.Complex.PolynomialHull.DegreeHull
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TauCeti.Topology.FilledHull

import PaperLib.Analysis.BanachAlgebra.ExponentialSurjectivity
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Degree-1 Characterizations and Planar Degree-Bounded Polynomial Hulls

This module proves that the $1$-polynomial hull of a compact set $K \subseteq \mathbb{C}^\iota$
($\iota$ finite) equals its real convex hull (`Complex.polyHullDeg_one_eq_convexHull`), defines the
univariate planar degree-bounded hulls (`Complex.polyHullDeg₁`, `Complex.geomPolyHullDeg₁`,
`Complex.okaPolyHullDeg₁`)
and finite polynomial convexity (`Complex.IsFinitelyPolynomiallyConvex₁`),
and characterizes the planar Oka $1$-polynomial hull as the filled hull
$\widehat{K} = \mathbb{C} \setminus V$ (`Complex.okaPolyHullDeg₁_one_eq_filledHull`).

## Main declarations

* `Complex.polyHullDeg_one_eq_convexHull`, `Complex.isPolynomiallyConvexDeg_one_iff_convex`:
  degree-$1$ characterization as the real convex hull in $\mathbb{C}^\iota$.
* `Complex.toFinOne`, `Complex.polyHullDeg₁`, `Complex.IsPolynomiallyConvexDeg₁`,
  `Complex.geomPolyHullDeg₁`, `Complex.okaPolyHullDeg₁`, `Complex.IsOkaPolynomiallyConvexDeg₁`,
  `Complex.IsFinitelyPolynomiallyConvex₁`: planar specializations on $\mathbb{C}$.
* `Complex.okaPolyHullDeg₁_one_eq_filledHull`, `Complex.isOkaPolynomiallyConvexDeg₁_one_iff`:
  planar Oka $1$-hull equals the filled hull $\widehat{K} = \mathbb{C} \setminus V$.
* `Complex.polyHullDeg₁_sphere_mem_zero`: unit-circle witness showing
  $0 \in \mathcal{P}_d(S^1) \setminus S^1$ for all $d \in \mathbb{N}$.

## References

* Marko Slapar, *Polynomial convexity with degree bounds*, arXiv:2403.14529 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric MvPolynomial Set Topology
open scoped Polynomial

namespace Complex

/-! ### Section 1: Degree-1 Real Convex Hull in $\mathbb{C}^\iota$ -/

section DegreeOneMultivariate

variable {ι : Type*}

/-- Any multivariate polynomial of total degree at most $1$ evaluates as an affine linear map. -/
theorem eval_affine_of_totalDegree_le_one [Fintype ι] {P : MvPolynomial ι ℂ}
    (hP : P.totalDegree ≤ 1) :
    ∃ (c₀ : ℂ) (a : ι → ℂ), ∀ z : ι → ℂ, eval z P = c₀ + ∑ i, a i * z i := by
  classical
  refine ⟨P.coeff 0, fun i ↦ P.coeff (Finsupp.single i 1), fun z ↦ ?_⟩
  rw [eval_eq']
  have hsub : P.support ⊆ insert 0 (Finset.univ.image (fun i ↦ Finsupp.single i 1)) := by
    intro m hm
    have hm_le : m.sum (fun _ e ↦ e) ≤ 1 := (MvPolynomial.le_totalDegree hm).trans hP
    by_cases hm0 : m = 0
    · exact hm0 ▸ Finset.mem_insert_self _ _
    · refine Finset.mem_insert.mpr (Or.inr ?_)
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hm0
      have hmi : 1 ≤ m i := Nat.pos_of_ne_zero (by simpa using hi)
      have hsum_eq : m.sum (fun _ e ↦ e) = m i := by
        have hle1 : m i ≤ ∑ j ∈ m.support, m j :=
          Finset.single_le_sum (f := fun j ↦ m j) (fun _ _ ↦ Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr (by simpa using hi))
        have hsum_def : m.sum (fun _ e ↦ e) = ∑ j ∈ m.support, m j := rfl
        omega
      have hmi1 : m i = 1 := by omega
      have hsupp : ∀ j, j ≠ i → m j = 0 := fun j hji ↦ by
        by_contra hmj
        have h1 : m i + m j ≤ ∑ k ∈ m.support, m k :=
          Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr (by simpa using hi))
            (Finsupp.mem_support_iff.mpr hmj) hji.symm
        have hsum_def : m.sum (fun _ e ↦ e) = ∑ k ∈ m.support, m k := rfl
        omega
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, Finsupp.ext fun j ↦ ?_⟩
      by_cases hji : j = i
      · subst hji; simp [hmi1]
      · simp [Finsupp.single_eq_of_ne hji, hsupp j hji]
  rw [Finset.sum_subset hsub (fun m _ hm ↦ by simp [MvPolynomial.notMem_support_iff.mp hm])]
  have h0_not : (0 : ι →₀ ℕ) ∉ Finset.univ.image (fun i : ι ↦ Finsupp.single i 1) := by
    simp [Finsupp.single_eq_zero]
  rw [Finset.sum_insert h0_not, Finset.sum_image (fun i _ j _ hij ↦
    Finsupp.single_left_injective one_ne_zero hij)]
  simp only [FunLike.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_eq_single i (fun j _ hji ↦ by simp [Finsupp.single_eq_of_ne hji])
    (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
  simp [mul_comm]

theorem polyHullDeg_one_eq_convexHull [Finite ι] {K : Set (ι → ℂ)} (hK : IsCompact K) :
    polyHullDeg 1 K = convexHull ℝ K := by
  classical
  cases nonempty_fintype ι
  refine Subset.antisymm ?_ ?_
  · intro z₀ hz₀
    by_contra hnot
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp at hz₀
    have hconv_compact : IsCompact (convexHull ℝ K) := hK.convexHull
    obtain ⟨φ, u, hφK, huφz⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ K) hconv_compact.isClosed hnot
    let ℓ : StrongDual ℂ (ι → ℂ) := φ.extendRCLike
    let coeffs : ι → ℂ := fun i ↦ ℓ (Pi.single i 1)
    have hℓ_eq : ∀ w : ι → ℂ, ℓ w = ∑ i, coeffs i * w i := fun w ↦ by
      have hw : w = ∑ i, w i • (Pi.single i (1 : ℂ) : ι → ℂ) := by
        ext j
        rw [Finset.sum_apply, Finset.sum_eq_single j
          (fun i _ hij ↦ by simp [Pi.single_eq_of_ne hij.symm])
          (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
        simp
      conv_lhs => rw [hw, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hre : ∀ w : ι → ℂ, (ℓ w).re = φ w := StrongDual.re_extendRCLike_apply (𝕜 := ℂ) φ
    obtain ⟨B₁, hB₁⟩ := hK.bddAbove_image
      (by fun_prop : Continuous fun w : ι → ℂ ↦ |(ℓ w - ℓ z₀).im|).continuousOn
    obtain ⟨B₀, hB₀⟩ := hK.bddAbove_image
      (by fun_prop : Continuous fun w : ι → ℂ ↦ |φ w - φ z₀|).continuousOn
    set δ : ℝ := φ z₀ - u
    have hδ : 0 < δ := by linarith
    set B : ℝ := max B₁ 0
    set M : ℝ := max (B₀ + δ) ((B ^ 2 + δ ^ 2) / δ)
    have hB₀_nn : 0 ≤ B₀ := by
      obtain ⟨w₀, hw₀⟩ := hKne
      exact (abs_nonneg _).trans (hB₀ (mem_image_of_mem _ hw₀))
    have hM_pos : 0 < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    let P : MvPolynomial ι ℂ := (∑ i, C (coeffs i) * X i) + C ((M : ℂ) - ℓ z₀)
    have hP_deg : (P.totalDegree : ℕ∞) ≤ 1 := by
      refine Nat.cast_le.mpr ((MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_))
      · refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        simp
      · rw [MvPolynomial.totalDegree_C]; norm_num
    have heval : ∀ w : ι → ℂ, eval w P = ℓ w - ℓ z₀ + M := fun w ↦ by
      simp [P, hℓ_eq w]; ring
    have hPz₀ : ‖eval z₀ P‖ = M := by
      rw [heval z₀, sub_self, zero_add, Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
    have hPK : ∀ w ∈ K, ‖eval w P‖ ≤ M - δ / 2 := fun w hwK ↦ by
      have hφ_lt : φ w < u := hφK w (subset_convexHull ℝ K hwK)
      have hre_val : (eval w P).re = φ w - φ z₀ + M := by
        rw [heval w, Complex.add_re, Complex.sub_re, hre w, hre z₀, Complex.ofReal_re]
      have hre_le : (eval w P).re ≤ M - δ := by linarith
      have hre_nn : 0 ≤ (eval w P).re := by
        have hle_B₀ : |φ w - φ z₀| ≤ B₀ := hB₀ (mem_image_of_mem _ hwK)
        have hle_M : B₀ + δ ≤ M := le_max_left _ _
        linarith [neg_le_of_abs_le hle_B₀]
      have him_val : |(eval w P).im| ≤ B := by
        have : (eval w P).im = (ℓ w - ℓ z₀).im := by simp [heval w]
        rw [this]
        exact (hB₁ (mem_image_of_mem _ hwK)).trans (le_max_left _ _)
      have hsq : ‖eval w P‖ ^ 2 ≤ (M - δ / 2) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
        have hre_sq : (eval w P).re ^ 2 ≤ (M - δ) ^ 2 := by nlinarith
        have him_sq : (eval w P).im ^ 2 ≤ B ^ 2 := by
          rw [← sq_abs ((eval w P).im)]
          exact sq_le_sq' (by linarith [abs_nonneg (eval w P).im]) him_val
        have hmul : B ^ 2 + δ ^ 2 ≤ M * δ := by
          rw [← div_le_iff₀ hδ]
          exact le_max_right _ _
        have hkey : (M - δ) ^ 2 + B ^ 2 ≤ (M - δ / 2) ^ 2 := by
          nlinarith [sq_nonneg δ]
        linarith
      have hnonneg : 0 ≤ M - δ / 2 := by linarith [le_max_left (B₀ + δ) ((B ^ 2 + δ ^ 2) / δ)]
      exact (sq_le_sq₀ (norm_nonneg _) hnonneg).mp hsq
    have hcontra := hz₀ P hP_deg (M - δ / 2) hPK
    linarith
  · intro z₀ hz₀ P hP c hc
    have hP' : P.totalDegree ≤ 1 := by exact_mod_cast hP
    obtain ⟨c₀, a, heval⟩ := eval_affine_of_totalDegree_le_one hP'
    let f : (ι → ℂ) →ᵃ[ℝ] ℂ :=
      { toFun := fun w ↦ c₀ + ∑ i, a i * w i
        linear :=
          { toFun := fun w ↦ ∑ i, a i * w i
            map_add' := fun x y ↦ by simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]
            map_smul' := fun r x ↦ by
              simp [Complex.real_smul, mul_left_comm, Finset.mul_sum] }
        map_vadd' := fun v w ↦ by
          simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, mul_add,
            Finset.sum_add_distrib]
          ring }
    have hconv : Convex ℝ {w : ι → ℂ | ‖eval w P‖ ≤ c} := by
      have heq : {w : ι → ℂ | ‖eval w P‖ ≤ c} = f ⁻¹' Metric.closedBall (0 : ℂ) c := by
        ext w; simp [f, heval w, dist_zero_right]
      rw [heq]
      exact (convex_closedBall (0 : ℂ) c).affine_preimage f
    exact convexHull_min (fun w hw ↦ hc w hw) hconv hz₀

theorem isPolynomiallyConvexDeg_one_iff_convex [Finite ι] {K : Set (ι → ℂ)} (hK : IsCompact K) :
    IsPolynomiallyConvexDeg 1 K ↔ Convex ℝ K := by
  rw [isPolynomiallyConvexDeg_iff, polyHullDeg_one_eq_convexHull hK]
  exact ⟨fun h ↦ (h.antisymm (subset_convexHull ℝ K)) ▸ convex_convexHull ℝ K,
    fun h ↦ convexHull_min Subset.rfl h⟩

end DegreeOneMultivariate

/-! ### Section 2: Planar One-Variable Bridges and Oka 1-Convexity -/

section Planar

/-- Embedding of $\mathbb{C}$ into $\mathbb{C}^1 = \mathrm{Fin}\, 1 \to \mathbb{C}$. -/
def toFinOne (z : ℂ) : Fin 1 → ℂ := fun _ ↦ z

@[simp, grind =]
theorem toFinOne_apply (z : ℂ) (i : Fin 1) : toFinOne z i = z := rfl

theorem toFinOne_injective : Function.Injective toFinOne :=
  fun _ _ h ↦ congrFun h 0

theorem continuous_toFinOne : Continuous toFinOne :=
  continuous_pi fun _ ↦ continuous_id

/-- Planar degree-$d$ polynomial hull $\mathcal{P}_d(K) \subseteq \mathbb{C}$ via univariate
polynomials. -/
def polyHullDeg₁ (d : ℕ∞) (K : Set ℂ) : Set ℂ :=
  {z | ∀ (P : ℂ[X]), (P.natDegree : ℕ∞) ≤ d → ∀ c : ℝ,
    (∀ w ∈ K, ‖P.eval w‖ ≤ c) → ‖P.eval z‖ ≤ c}

@[simp, grind =]
theorem mem_polyHullDeg₁_iff {d : ℕ∞} {K : Set ℂ} {z : ℂ} :
    z ∈ polyHullDeg₁ d K ↔ ∀ (P : ℂ[X]), (P.natDegree : ℕ∞) ≤ d → ∀ c : ℝ,
      (∀ w ∈ K, ‖P.eval w‖ ≤ c) → ‖P.eval z‖ ≤ c :=
  Iff.rfl

/-- Planar $d$-polynomial convexity for $K \subseteq \mathbb{C}$. -/
def IsPolynomiallyConvexDeg₁ (d : ℕ∞) (K : Set ℂ) : Prop :=
  polyHullDeg₁ d K ⊆ K

@[simp, grind =]
theorem isPolynomiallyConvexDeg₁_iff {d : ℕ∞} {K : Set ℂ} :
    IsPolynomiallyConvexDeg₁ d K ↔ polyHullDeg₁ d K ⊆ K :=
  Iff.rfl

/-- Planar geometric $d$-polynomial hull $\mathcal{P}^g_d(K) \subseteq \mathbb{C}$. -/
def geomPolyHullDeg₁ (d : ℕ∞) (K : Set ℂ) : Set ℂ :=
  {z₀ | ∀ (P : ℂ[X]), (P.natDegree : ℕ∞) ≤ d → P.eval z₀ = 0 →
    ∃ r : ℝ, 0 ≤ r ∧ ({z | P.eval z = (r : ℂ)} ∩ K).Nonempty}

@[simp, grind =]
theorem mem_geomPolyHullDeg₁_iff {d : ℕ∞} {K : Set ℂ} {z₀ : ℂ} :
    z₀ ∈ geomPolyHullDeg₁ d K ↔ ∀ (P : ℂ[X]), (P.natDegree : ℕ∞) ≤ d → P.eval z₀ = 0 →
      ∃ r : ℝ, 0 ≤ r ∧ ({z | P.eval z = (r : ℂ)} ∩ K).Nonempty :=
  Iff.rfl

/-- Planar Oka $d$-polynomial hull $\mathcal{P}^{\mathrm{Oka}}_d(K) \subseteq \mathbb{C}$
via `Complex.okaPolyHullDeg` on $\mathbb{C}^1$. -/
def okaPolyHullDeg₁ (d : ℕ∞) (K : Set ℂ) : Set ℂ :=
  toFinOne ⁻¹' okaPolyHullDeg d (toFinOne '' K)

@[simp, grind =]
theorem mem_okaPolyHullDeg₁_iff {d : ℕ∞} {K : Set ℂ} {z₀ : ℂ} :
    z₀ ∈ okaPolyHullDeg₁ d K ↔ toFinOne z₀ ∈ okaPolyHullDeg d (toFinOne '' K) :=
  Iff.rfl

/-- Planar Oka $d$-polynomial convexity for $K \subseteq \mathbb{C}$. -/
def IsOkaPolynomiallyConvexDeg₁ (d : ℕ∞) (K : Set ℂ) : Prop :=
  okaPolyHullDeg₁ d K ⊆ K

@[simp, grind =]
theorem isOkaPolynomiallyConvexDeg₁_iff {d : ℕ∞} {K : Set ℂ} :
    IsOkaPolynomiallyConvexDeg₁ d K ↔ okaPolyHullDeg₁ d K ⊆ K :=
  Iff.rfl

/-- Planar finite polynomial convexity for $K \subseteq \mathbb{C}$. -/
def IsFinitelyPolynomiallyConvex₁ (K : Set ℂ) : Prop :=
  ∃ d : ℕ, IsPolynomiallyConvexDeg₁ (d : ℕ∞) K

@[simp, grind =]
theorem isFinitelyPolynomiallyConvex₁_iff {K : Set ℂ} :
    IsFinitelyPolynomiallyConvex₁ K ↔ ∃ d : ℕ, IsPolynomiallyConvexDeg₁ (d : ℕ∞) K :=
  Iff.rfl

private lemma totalDegree_uniqueAlgEquiv_symm (P : ℂ[X]) :
    ((MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm P).totalDegree = P.natDegree := by
  classical
  have h1 : ((MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm P).totalDegree ≤ P.natDegree := by
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun m hm ↦ ?_
    have hm' : P.coeff (m default) ≠ 0 := by
      rw [← MvPolynomial.coeff_uniqueAlgEquiv_symm ℂ P m]
      exact MvPolynomial.mem_support_iff.mp hm
    have hle : m default ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero hm'
    have hsum : m.sum (fun _ e ↦ e) = m default := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_one]
      rfl
    simpa [hsum] using hle
  refine le_antisymm h1 ?_
  by_cases hP : P = 0
  · simp [hP]
  have hlead : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hm_mem : Finsupp.single (default : Fin 1) P.natDegree ∈
      ((MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm P).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_uniqueAlgEquiv_symm]
    simpa using hlead
  simpa using MvPolynomial.le_totalDegree hm_mem

private lemma natDegree_uniqueAlgEquiv (P : MvPolynomial (Fin 1) ℂ) :
    (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) P).natDegree = P.totalDegree := by
  have h := totalDegree_uniqueAlgEquiv_symm (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) P)
  rw [AlgEquiv.symm_apply_apply] at h
  exact h.symm

private lemma eval_uniqueAlgEquiv (P : MvPolynomial (Fin 1) ℂ) (z : ℂ) :
    (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) P).eval z = MvPolynomial.eval (toFinOne z) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, Polynomial.eval_add, map_add, hp, hq]
  | mul_X p i hp =>
    have hi : i = default := Subsingleton.elim i default
    subst hi
    have hX : MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) (X default) = Polynomial.X := by
      simp [MvPolynomial.uniqueAlgEquiv_apply]
    rw [map_mul, hX, Polynomial.eval_mul, Polynomial.eval_X, hp, map_mul, MvPolynomial.eval_X,
      toFinOne_apply]

private lemma eval_uniqueAlgEquiv_symm (P : ℂ[X]) (z : ℂ) :
    MvPolynomial.eval (toFinOne z) ((MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm P) = P.eval z := by
  have h := eval_uniqueAlgEquiv ((MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm P) z
  rw [AlgEquiv.apply_symm_apply] at h
  exact h.symm

theorem mem_polyHullDeg_toFinOne_iff {d : ℕ∞} {K : Set ℂ} {z : ℂ} :
    toFinOne z ∈ polyHullDeg d (toFinOne '' K) ↔ z ∈ polyHullDeg₁ d K := by
  constructor
  · intro hz P hP c hc
    have hres := hz ((MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm P)
      (by rwa [totalDegree_uniqueAlgEquiv_symm]) c (by
        rintro _ ⟨w, hwK, rfl⟩
        rw [eval_uniqueAlgEquiv_symm]
        exact hc w hwK)
    rwa [eval_uniqueAlgEquiv_symm] at hres
  · intro hz P hP c hc
    have hres := hz (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) P)
      (by rwa [natDegree_uniqueAlgEquiv]) c (fun w hwK ↦ by
        rw [eval_uniqueAlgEquiv]
        exact hc _ (mem_image_of_mem _ hwK))
    rwa [eval_uniqueAlgEquiv] at hres

theorem subset_polyHullDeg₁ (d : ℕ∞) (K : Set ℂ) : K ⊆ polyHullDeg₁ d K :=
  fun _ hz _ _ _ hc ↦ hc _ hz

theorem polyHullDeg₁_mono (d : ℕ∞) {K L : Set ℂ} (h : K ⊆ L) :
    polyHullDeg₁ d K ⊆ polyHullDeg₁ d L :=
  fun _ hz P hP c hc ↦ hz P hP c fun w hw ↦ hc w (h hw)

theorem polyHullDeg₁_anti {d₁ d₂ : ℕ∞} (h : d₁ ≤ d₂) (K : Set ℂ) :
    polyHullDeg₁ d₂ K ⊆ polyHullDeg₁ d₁ K :=
  fun _ hz P hP ↦ hz P (hP.trans h)

theorem polyHullDeg₁_idem (d : ℕ∞) (K : Set ℂ) :
    polyHullDeg₁ d (polyHullDeg₁ d K) = polyHullDeg₁ d K :=
  (subset_polyHullDeg₁ d _).antisymm' fun _ hz P hP c hc ↦ hz P hP c fun _ hw ↦ hw P hP c hc

theorem polyHullDeg₁_insert_eq_of_mem {d : ℕ∞} {K : Set ℂ} {w : ℂ}
    (hw : w ∈ polyHullDeg₁ d K) : polyHullDeg₁ d (insert w K) = polyHullDeg₁ d K :=
  Subset.antisymm
    (by rw [← polyHullDeg₁_idem d K]
        exact polyHullDeg₁_mono d (Set.insert_subset_iff.mpr ⟨hw, subset_polyHullDeg₁ d K⟩))
    (polyHullDeg₁_mono d (Set.subset_insert w K))

theorem mem_polyHullDeg₁_image_affine {d : ℕ∞} {K : Set ℂ} {a b : ℂ} (ha : a ≠ 0) {z : ℂ} :
    a * z + b ∈ polyHullDeg₁ d ((fun w ↦ a * w + b) '' K) ↔ z ∈ polyHullDeg₁ d K := by
  have him : toFinOne '' ((fun w ↦ a * w + b) '' K) =
      (fun w i ↦ a * w i + toFinOne b i) '' (toFinOne '' K) := by
    ext x
    simp only [Set.mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨w, hwK, rfl⟩
      exact ⟨w, hwK, funext fun i ↦ by simp [toFinOne]⟩
    · rintro ⟨w, hwK, rfl⟩
      exact ⟨w, hwK, funext fun i ↦ by simp [toFinOne]⟩
  rw [← mem_polyHullDeg_toFinOne_iff, him]
  have hpt : toFinOne (a * z + b) = fun i ↦ a * toFinOne z i + toFinOne b i := rfl
  rw [hpt, mem_polyHullDeg_image_affine ha, mem_polyHullDeg_toFinOne_iff]

theorem mem_polyHullDeg₁_image_conj {d : ℕ∞} {K : Set ℂ} {z : ℂ} :
    starRingEnd ℂ z ∈ polyHullDeg₁ d (starRingEnd ℂ '' K) ↔ z ∈ polyHullDeg₁ d K := by
  have hconj : ∀ P : ℂ[X], ∃ Q : ℂ[X], Q.natDegree = P.natDegree ∧
      ∀ w : ℂ, Q.eval (starRingEnd ℂ w) = starRingEnd ℂ (P.eval w) := fun P ↦ by
    refine ⟨P.map (starRingEnd ℂ), Polynomial.natDegree_map_eq_of_injective
      (starRingEnd ℂ).injective P, fun w ↦ ?_⟩
    rw [Polynomial.eval_map, Polynomial.eval₂_hom]
  constructor
  · intro hz P hP c hc
    obtain ⟨Q, hQdeg, hQeval⟩ := hconj P
    have hres := hz Q (hQdeg ▸ hP) c (by
      rintro _ ⟨w, hwK, rfl⟩
      rw [hQeval w, Complex.norm_conj]
      exact hc w hwK)
    simpa [hQeval z] using hres
  · intro hz P hP c hc
    obtain ⟨Q, hQdeg, hQeval⟩ := hconj P
    have hinv : ∀ w : ℂ, Q.eval w = starRingEnd ℂ (P.eval (starRingEnd ℂ w)) := fun w ↦ by
      have h := hQeval (starRingEnd ℂ w)
      rw [Complex.conj_conj] at h
      exact h
    have hres := hz Q (hQdeg ▸ hP) c fun w hwK ↦ by
      rw [hinv w, Complex.norm_conj]
      exact hc _ (mem_image_of_mem _ hwK)
    simpa [hinv z] using hres

theorem polyHullDeg₁_one_eq_convexHull {K : Set ℂ} (hK : IsCompact K) :
    polyHullDeg₁ 1 K = convexHull ℝ K := by
  have him : convexHull ℝ (toFinOne '' K) = toFinOne '' convexHull ℝ K := by
    let e : ℂ ≃ₗ[ℝ] (Fin 1 → ℂ) :=
      { toFun := toFinOne
        invFun := fun f ↦ f 0
        left_inv := fun _ ↦ rfl
        right_inv := fun f ↦ funext fun i ↦ congrArg f (Subsingleton.elim 0 i)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact (e.image_convexHull K).symm
  ext z
  rw [← mem_polyHullDeg_toFinOne_iff,
    polyHullDeg_one_eq_convexHull (hK.image continuous_toFinOne), him]
  exact toFinOne_injective.mem_set_image

theorem isPolynomiallyConvexDeg₁_one_iff_convex {K : Set ℂ} (hK : IsCompact K) :
    IsPolynomiallyConvexDeg₁ 1 K ↔ Convex ℝ K := by
  rw [isPolynomiallyConvexDeg₁_iff, polyHullDeg₁_one_eq_convexHull hK]
  exact ⟨fun h ↦ (h.antisymm (subset_convexHull ℝ K)) ▸ convex_convexHull ℝ K,
    fun h ↦ convexHull_min Subset.rfl h⟩

theorem okaPolyHullDeg₁_one_eq_filledHull {K : Set ℂ} (hK : IsCompact K) :
    okaPolyHullDeg₁ 1 K = TauCeti.filledHull K := by
  refine Subset.antisymm ?_ ?_
  · intro z₀ hz₀
    by_contra hnot
    obtain ⟨φ, hφ_cont, hφ0, hφK, hφ_tend⟩ :=
      exists_continuousOn_ray_avoiding_of_notMem_filledHull hK.isClosed hK.isBounded hnot
    let F : ℝ → (Fin 1 → ℂ) → ℂ := fun t z ↦ z 0 - φ t
    have hF_cont : ContinuousOn (fun p : ℝ × (Fin 1 → ℂ) ↦ F p.1 p.2) (Set.Ici 0 ×ˢ Set.univ) :=
      (continuous_apply (0 : Fin 1)).comp continuous_snd |>.continuousOn.sub
        (hφ_cont.comp continuous_fst.continuousOn fun _ hp ↦ hp.1)
    have hF : IsAlgebraicHypersurfaceCurve 1 0 F := by
      refine ⟨hF_cont, fun t _ ↦ ⟨X 0 - C (φ t), ?_, funext fun z ↦ by simp [F]⟩⟩
      refine Nat.cast_le.mpr ((MvPolynomial.totalDegree_sub _ _).trans ?_)
      exact max_le (by simp) (by simp)
    have hinf : CurveTendsToInfinity (fun t ↦ {z | F t z = 0}) 0 := by
      intro R
      have hmem : (closedBall (0 : ℂ) R)ᶜ ∈ Bornology.cobounded ℂ :=
        Metric.cobounded_eq_cocompact (α := ℂ) ▸
          (isCompact_closedBall (0 : ℂ) R).compl_mem_cocompact
      obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (hφ_tend hmem)
      refine ⟨max T₀ 0, le_max_right _ _, fun t ht z hz ↦ ?_⟩
      have hzt : z 0 = φ t := sub_eq_zero.mp (by simpa [F] using hz)
      have hφt_out := hT₀ t (le_trans (le_max_left _ _) ht)
      simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hφt_out
      have hnorm : ‖φ t‖ ≤ ‖z‖ := by
        simpa [hzt] using norm_le_pi_norm z (0 : Fin 1)
      exact hφt_out.trans_le hnorm
    obtain ⟨t, ht0, z, hzF, hzK⟩ := hz₀ 0 F hF (by simp [F, hφ0]) hinf
    obtain ⟨w, hwK, rfl⟩ := hzK
    have hwt : w = φ t := sub_eq_zero.mp (by simpa [F] using hzF)
    exact hφK t ht0 (hwt ▸ hwK)
  · intro z₀ hz₀ s F hF hFs hinf
    by_contra! hdisj
    rcases K.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
    · have hbdd : Bornology.IsBounded (Set.univ : Set ℂ) := by
        have hcomp : connectedComponentIn (∅ : Set ℂ)ᶜ z₀ = Set.univ := by
          rw [compl_empty]
          exact Subset.antisymm (subset_univ _)
            (isPreconnected_univ.subset_connectedComponentIn (mem_univ z₀) Subset.rfl)
        have h := TauCeti.mem_filledHull_iff.mp hz₀
        rwa [hcomp] at h
      obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℂ)
      have hmem : ((max R 0 + 1 : ℝ) : ℂ) ∈ closedBall (0 : ℂ) R := hR (mem_univ _)
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hmem
      linarith [le_max_left R 0]
    have hmem_slice : ∀ t ≥ s, ∃ a b : ℂ, F t = fun z ↦ a * z 0 + b := fun t ht ↦ by
      obtain ⟨P, hP, hFt⟩ := hF.2 t ht
      have hP' : P.totalDegree ≤ 1 := by exact_mod_cast hP
      obtain ⟨c₀, a, heval⟩ := eval_affine_of_totalDegree_le_one hP'
      refine ⟨a 0, c₀, funext fun z ↦ ?_⟩
      have hFt_z : F t z = eval z P := congrFun hFt z
      rw [hFt_z, heval z, Fin.sum_univ_one]
      ring
    let b : ℝ → ℂ := fun t ↦ F t (fun _ ↦ 0)
    let a : ℝ → ℂ := fun t ↦ F t (fun _ ↦ 1) - b t
    have hab : ∀ t ≥ s, ∀ z : Fin 1 → ℂ, F t z = a t * z 0 + b t := fun t ht z ↦ by
      obtain ⟨a', b', hFt⟩ := hmem_slice t ht
      have hb' : b t = b' := by simp [b, hFt]
      have ha' : a t = a' := by simp [a, b, hFt]
      rw [ha', hb', hFt]
    have ha_cont : ContinuousOn a (Set.Ici s) := by
      have h1 : ContinuousOn (fun t ↦ F t (fun _ ↦ (1 : ℂ))) (Set.Ici s) :=
        hF.1.comp (continuous_id.prodMk continuous_const).continuousOn
          fun t ht ↦ ⟨ht, Set.mem_univ _⟩
      have h0 : ContinuousOn (fun t ↦ F t (fun _ ↦ (0 : ℂ))) (Set.Ici s) :=
        hF.1.comp (continuous_id.prodMk continuous_const).continuousOn
          fun t ht ↦ ⟨ht, Set.mem_univ _⟩
      exact h1.sub h0
    have hb_cont : ContinuousOn b (Set.Ici s) :=
      hF.1.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht ↦ ⟨ht, Set.mem_univ _⟩
    have hne_both : ∀ t ≥ s, a t ≠ 0 ∨ b t ≠ 0 := fun t ht ↦ by
      by_contra! hzero
      have hmem : toFinOne w₀ ∈ {z | F t z = 0} ∩ (toFinOne '' K) :=
        ⟨by simp [hab t ht, hzero.1, hzero.2], mem_image_of_mem _ hw₀⟩
      exact Set.eq_empty_iff_forall_notMem.mp (hdisj t ht) (toFinOne w₀) hmem
    have has_ne : a s ≠ 0 := by
      intro has0
      have hbs0 : b s = 0 := by
        have := hab s le_rfl (toFinOne z₀)
        rw [hFs, has0, zero_mul, zero_add] at this
        exact this.symm
      rcases hne_both s le_rfl with h | h <;> contradiction
    by_cases hall : ∀ t ≥ s, a t ≠ 0
    · let γ : ℝ → ℂ := fun t ↦ -b t / a t
      have hγ_cont : ContinuousOn γ (Set.Ici s) :=
        hb_cont.neg.div ha_cont fun t ht ↦ hall t ht
      have hγs : γ s = z₀ := by
        have hs0 := hab s le_rfl (toFinOne z₀)
        rw [hFs, toFinOne_apply] at hs0
        have hb_eq : -b s = z₀ * a s := by
          apply add_left_cancel (a := b s)
          rw [add_neg_cancel, add_comm, mul_comm]
          exact hs0
        exact div_eq_of_eq_mul (hall s le_rfl) hb_eq
      have hγK : ∀ t ≥ s, γ t ∈ Kᶜ := fun t ht hw ↦ by
        have hFt : F t (toFinOne (γ t)) = 0 := by
          rw [hab t ht, toFinOne_apply]
          simp [γ, mul_div_cancel₀ _ (hall t ht)]
        exact Set.eq_empty_iff_forall_notMem.mp (hdisj t ht) (toFinOne (γ t))
          ⟨hFt, mem_image_of_mem _ hw⟩
      have hγ_conn : IsPreconnected (γ '' Set.Ici s) :=
        isPreconnected_Ici.image γ hγ_cont
      have hγ_sub : γ '' Set.Ici s ⊆ connectedComponentIn Kᶜ z₀ :=
        hγ_conn.subset_connectedComponentIn (⟨s, le_rfl, hγs⟩)
          (by rintro _ ⟨t, ht, rfl⟩; exact hγK t ht)
      have hγ_unbdd : ¬ Bornology.IsBounded (γ '' Set.Ici s) := by
        intro hb
        obtain ⟨R, hR⟩ := hb.subset_closedBall 0
        obtain ⟨T, hTs, hT⟩ := hinf (max R 0 + 1)
        have hFT : F T (toFinOne (γ T)) = 0 := by
          rw [hab T hTs, toFinOne_apply]
          simp [γ, mul_div_cancel₀ _ (hall T hTs)]
        have hnorm_gt : max R 0 + 1 < ‖toFinOne (γ T)‖ := hT T le_rfl (toFinOne (γ T)) hFT
        have hnorm_le : ‖toFinOne (γ T)‖ ≤ R := by
          have : ‖γ T‖ ≤ R := mem_closedBall_zero_iff.mp (hR (mem_image_of_mem _ hTs))
          simpa [toFinOne, Pi.norm_def] using this
        linarith [le_max_left R 0]
      exact hγ_unbdd ((TauCeti.mem_filledHull_iff.mp hz₀).subset hγ_sub)
    · push Not at hall
      let Z : Set ℝ := {t ∈ Set.Ici s | a t = 0}
      have hZ_ne : Z.Nonempty := hall
      have hZ_bdd : BddBelow Z := ⟨s, fun _ ht ↦ ht.1⟩
      let t₀ : ℝ := sInf Z
      have ht₀_ge : s ≤ t₀ := le_csInf hZ_ne fun _ ht ↦ ht.1
      have hZ_closed : IsClosed Z :=
        ha_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
      have ht₀_mem : t₀ ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
      have hat₀ : a t₀ = 0 := ht₀_mem.2
      have hbt₀ : b t₀ ≠ 0 := (hne_both t₀ ht₀_ge).resolve_left (not_not.mpr hat₀)
      have hst₀ : s < t₀ := lt_of_le_of_ne ht₀_ge fun heq ↦ has_ne (heq ▸ hat₀)
      have ha_ne_Ico : ∀ t ∈ Set.Ico s t₀, a t ≠ 0 := fun t ht hat ↦
        (csInf_le hZ_bdd ⟨ht.1, hat⟩).not_gt ht.2
      let γ : ℝ → ℂ := fun t ↦ -b t / a t
      have hγ_cont : ContinuousOn γ (Set.Ico s t₀) :=
        (hb_cont.mono Set.Ico_subset_Ici_self).neg.div
          (ha_cont.mono Set.Ico_subset_Ici_self) ha_ne_Ico
      have hγs : γ s = z₀ := by
        have hs0 := hab s le_rfl (toFinOne z₀)
        rw [hFs, toFinOne_apply] at hs0
        have hb_eq : -b s = z₀ * a s := by
          apply add_left_cancel (a := b s)
          rw [add_neg_cancel, add_comm, mul_comm]
          exact hs0
        exact div_eq_of_eq_mul has_ne hb_eq
      have hγK : ∀ t ∈ Set.Ico s t₀, γ t ∈ Kᶜ := fun t ht hw ↦ by
        have hFt : F t (toFinOne (γ t)) = 0 := by
          rw [hab t ht.1, toFinOne_apply]
          simp [γ, mul_div_cancel₀ _ (ha_ne_Ico t ht)]
        exact Set.eq_empty_iff_forall_notMem.mp (hdisj t ht.1) (toFinOne (γ t))
          ⟨hFt, mem_image_of_mem _ hw⟩
      have hγ_sub : γ '' Set.Ico s t₀ ⊆ connectedComponentIn Kᶜ z₀ :=
        (isPreconnected_Ico.image γ hγ_cont).subset_connectedComponentIn
          ⟨s, ⟨le_rfl, hst₀⟩, hγs⟩ (by rintro _ ⟨t, ht, rfl⟩; exact hγK t ht)
      have hγ_unbdd : ¬ Bornology.IsBounded (γ '' Set.Ico s t₀) := by
        intro hb
        obtain ⟨R, hR⟩ := hb.subset_closedBall 0
        have hb_lim : Filter.Tendsto b (𝓝[Set.Ico s t₀] t₀) (𝓝 (b t₀)) :=
          (hb_cont t₀ ht₀_ge).mono_left (nhdsWithin_mono t₀ Set.Ico_subset_Ici_self)
        have ha_lim : Filter.Tendsto a (𝓝[Set.Ico s t₀] t₀) (𝓝 0) :=
          hat₀ ▸ (ha_cont t₀ ht₀_ge).mono_left (nhdsWithin_mono t₀ Set.Ico_subset_Ici_self)
        have hnorm_lim : Filter.Tendsto (fun t ↦ ‖b t‖) (𝓝[Set.Ico s t₀] t₀) (𝓝 ‖b t₀‖) :=
          hb_lim.norm
        have ha_norm_lim : Filter.Tendsto (fun t ↦ ‖a t‖) (𝓝[Set.Ico s t₀] t₀) (𝓝 0) := by
          simpa using ha_lim.norm
        have hpos : 0 < ‖b t₀‖ / 2 := half_pos (norm_pos_iff.mpr hbt₀)
        have h_ev1 : ∀ᶠ t in 𝓝[Set.Ico s t₀] t₀, ‖b t₀‖ / 2 < ‖b t‖ :=
          hnorm_lim.eventually (lt_mem_nhds (by linarith))
        have h_ev2 : ∀ᶠ t in 𝓝[Set.Ico s t₀] t₀, ‖a t‖ < ‖b t₀‖ / (2 * (max R 0 + 1)) :=
          ha_norm_lim.eventually (gt_mem_nhds (by positivity))
        have h_nebot : (𝓝[Set.Ico s t₀] t₀).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp (closure_Ico hst₀.ne ▸ Set.right_mem_Icc.mpr hst₀.le)
        obtain ⟨t, hbt_gt, hat_lt, ht_ico⟩ := (h_ev1.and (h_ev2.and self_mem_nhdsWithin)).exists
        have hat_pos : 0 < ‖a t‖ := norm_pos_iff.mpr (ha_ne_Ico t ht_ico)
        have hnorm_γ : R < ‖γ t‖ := by
          rw [show ‖γ t‖ = ‖b t‖ / ‖a t‖ by simp [γ]]
          have h1 : (max R 0 + 1) * ‖a t‖ < ‖b t₀‖ / 2 := by
            have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (max R 0 + 1))).mp hat_lt
            linarith
          have h2 : max R 0 + 1 < ‖b t‖ / ‖a t‖ :=
            (lt_div_iff₀ hat_pos).mpr (by linarith)
          linarith [le_max_left R 0]
        have hnorm_le : ‖γ t‖ ≤ R := mem_closedBall_zero_iff.mp (hR (mem_image_of_mem _ ht_ico))
        linarith
      exact hγ_unbdd ((TauCeti.mem_filledHull_iff.mp hz₀).subset hγ_sub)

theorem isOkaPolynomiallyConvexDeg₁_one_iff {K : Set ℂ} (hK : IsCompact K) :
    IsOkaPolynomiallyConvexDeg₁ 1 K ↔ TauCeti.filledHull K = K := by
  rw [isOkaPolynomiallyConvexDeg₁_iff, okaPolyHullDeg₁_one_eq_filledHull hK]
  exact ⟨fun h ↦ h.antisymm TauCeti.subset_filledHull, fun h ↦ h.subset⟩

theorem polyHullDeg₁_sphere_mem_zero (d : ℕ∞) :
    (0 : ℂ) ∈ polyHullDeg₁ d (Metric.sphere (0 : ℂ) 1) := by
  intro P _ c hc
  have hd : DiffContOnCl ℂ (fun w ↦ P.eval w) (Metric.ball (0 : ℂ) 1) :=
    P.differentiable.diffContOnCl
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (fun w hw ↦ ?_)
    (subset_closure (Metric.mem_ball_self zero_lt_one))
  rw [frontier_ball (0 : ℂ) one_ne_zero] at hw
  exact hc w hw

end Planar

end Complex
