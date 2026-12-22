module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.RingTheory.Polynomial.Bernstein

/-!
# Triangular Bézier Patches and Bivariate Bernstein Basis on the Standard 2-Simplex

Bivariate Bernstein basis polynomials `Polynomial.triBernstein` on the standard 2-simplex
`Polynomial.stdSimplex2D`, partition-of-unity and non-negativity properties, triangular Bézier
patch evaluation `Polynomial.triBezierPatch` in arbitrary real vector spaces, affine equivariance,
convex-hull containment, boundary-curve reductions to univariate Bernstein polynomials, and
explicit degree-`2` evaluation.

## Main declarations

- `Polynomial.stdSimplex2D`, `Polynomial.mem_stdSimplex2D`,
  `Polynomial.eta_zero_mem_stdSimplex2D_iff`, `Polynomial.xi_zero_mem_stdSimplex2D_iff`,
  `Polynomial.diag_mem_stdSimplex2D_iff`: standard 2-simplex in `\mathbb{R} \times \mathbb{R}` and
  its three boundary edges.
- `Polynomial.triBernstein`, `Polynomial.triBernstein_def`, `Polynomial.triBernstein_apply`,
  `Polynomial.triBernstein_of_sum_ne`, `Polynomial.triBernstein_eq_choose_mul`,
  `Polynomial.triBernstein_nonneg`, `Polynomial.sum_triBernstein_eq_one`,
  `Polynomial.triBernstein_two_apply`: bivariate Bernstein basis polynomials of total degree `d`.
- `Polynomial.triBezierPatch`, `Polynomial.triBezierPatch_def`, `Polynomial.triBezierPatch_apply`,
  `Polynomial.triBezierPatch_const`, `Polynomial.triBezierPatch_map`,
  `Polynomial.triBezierPatch_affineMap`, `Polynomial.triBezierPatch_mem_convexHull`,
  `Polynomial.triBezierPatch_zero_zero`, `Polynomial.triBezierPatch_one_zero`,
  `Polynomial.triBezierPatch_zero_one`, `Polynomial.triBezierPatch_edge_eta_zero`,
  `Polynomial.triBezierPatch_edge_xi_zero`, `Polynomial.triBezierPatch_edge_diag`,
  `Polynomial.triBezierPatch_two_apply`: triangular Bézier patch evaluation and boundary properties.

## References

* Ema Češek, Aleš Vavpetič, *A Quadratic $G^1$ Spline Approximation of the Sphere over Uniform
  Polyhedra*, arXiv:2606.25697 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Polynomial

/-- The standard 2-simplex
`\Delta = \{(\xi, \eta) \in \mathbb{R}^2 \mid \xi \ge 0,\ \eta \ge 0,\ \xi + \eta \le 1\}`. -/
@[expose] def stdSimplex2D : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

lemma stdSimplex2D_def :
    stdSimplex2D = {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} :=
  rfl

@[simp]
lemma mem_stdSimplex2D {p : ℝ × ℝ} :
    p ∈ stdSimplex2D ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1 :=
  Iff.rfl

/-- A point `(\xi, 0)` lies in `stdSimplex2D` if and only if `\xi \in [0, 1]`. -/
lemma eta_zero_mem_stdSimplex2D_iff {ξ : ℝ} :
    (ξ, (0 : ℝ)) ∈ stdSimplex2D ↔ ξ ∈ Set.Icc (0 : ℝ) 1 := by
  simp [Set.mem_Icc]

/-- A point `(0, \eta)` lies in `stdSimplex2D` if and only if `\eta \in [0, 1]`. -/
lemma xi_zero_mem_stdSimplex2D_iff {η : ℝ} :
    ((0 : ℝ), η) ∈ stdSimplex2D ↔ η ∈ Set.Icc (0 : ℝ) 1 := by
  simp [Set.mem_Icc]

/-- A diagonal edge point `(\eta, 1 - \eta)` lies in `stdSimplex2D` if and only if
`\eta \in [0, 1]`. -/
lemma diag_mem_stdSimplex2D_iff {η : ℝ} :
    (η, 1 - η) ∈ stdSimplex2D ↔ η ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [mem_stdSimplex2D, sub_nonneg, add_sub_cancel, le_refl, and_true, Set.mem_Icc]

/-- Bivariate Bernstein basis polynomial
`B^d_{i,j,k}(\xi, \eta) = \frac{d!}{i!\,j!\,k!} \xi^i \eta^j (1-\xi-\eta)^k` for `i + j + k = d`,
extended by `0` outside the degree-`d` multi-index simplex. -/
@[expose] noncomputable def triBernstein (d i j k : ℕ) (ξ η : ℝ) : ℝ :=
  if i + j + k = d then
    (d.factorial : ℝ) / ((i.factorial * j.factorial * k.factorial : ℕ) : ℝ) *
      ξ ^ i * η ^ j * (1 - ξ - η) ^ k
  else 0

lemma triBernstein_def (d i j k : ℕ) :
    triBernstein d i j k = fun ξ η ↦
      if i + j + k = d then
        (d.factorial : ℝ) / ((i.factorial * j.factorial * k.factorial : ℕ) : ℝ) *
          ξ ^ i * η ^ j * (1 - ξ - η) ^ k
      else 0 :=
  rfl

@[simp]
lemma triBernstein_apply {d i j k : ℕ} (h : i + j + k = d) (ξ η : ℝ) :
    triBernstein d i j k ξ η =
      (d.factorial : ℝ) / ((i.factorial * j.factorial * k.factorial : ℕ) : ℝ) *
        ξ ^ i * η ^ j * (1 - ξ - η) ^ k := by
  simp [triBernstein, h]

@[simp]
lemma triBernstein_of_sum_ne {d i j k : ℕ} (h : i + j + k ≠ d) (ξ η : ℝ) :
    triBernstein d i j k ξ η = 0 :=
  ite_eq_right fun heq ↦ absurd heq h

private lemma factorial_div_eq_choose_mul {d i j : ℕ} (hij : i + j ≤ d) :
    (d.factorial : ℝ) / ((i.factorial * j.factorial * (d - i - j).factorial : ℕ) : ℝ) =
      (d.choose i : ℝ) * ((d - i).choose j : ℝ) := by
  have hi : i ≤ d := by omega
  have hj : j ≤ d - i := by omega
  have h1 : d.choose i * i.factorial * (d - i).factorial = d.factorial :=
    Nat.choose_mul_factorial_mul_factorial hi
  have h2 : (d - i).choose j * j.factorial * (d - i - j).factorial = (d - i).factorial :=
    Nat.choose_mul_factorial_mul_factorial hj
  have hnat :
      d.choose i * (d - i).choose j * (i.factorial * j.factorial * (d - i - j).factorial) =
        d.factorial := by
    calc
      d.choose i * (d - i).choose j * (i.factorial * j.factorial * (d - i - j).factorial) =
          d.choose i * i.factorial *
            ((d - i).choose j * j.factorial * (d - i - j).factorial) := by ring
      _ = d.choose i * i.factorial * (d - i).factorial := by rw [h2]
      _ = d.factorial := h1
  have hpos : (0 : ℝ) < ((i.factorial * j.factorial * (d - i - j).factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos i) (Nat.factorial_pos j))
      (Nat.factorial_pos (d - i - j))
  rw [div_eq_iff (ne_of_gt hpos)]
  exact_mod_cast hnat.symm

/-- Factorization of `triBernstein d i j (d - i - j)` into binomial coefficients
for `i + j \le d`. -/
theorem triBernstein_eq_choose_mul {d i j : ℕ} (hij : i + j ≤ d) (ξ η : ℝ) :
    triBernstein d i j (d - i - j) ξ η =
      (d.choose i : ℝ) * ((d - i).choose j : ℝ) * ξ ^ i * η ^ j * (1 - ξ - η) ^ (d - i - j) := by
  have hsum : i + j + (d - i - j) = d := by omega
  rw [triBernstein_apply hsum, factorial_div_eq_choose_mul hij]

/-- Non-negativity of the bivariate Bernstein basis on the standard 2-simplex `stdSimplex2D`. -/
theorem triBernstein_nonneg (d i j k : ℕ) {ξ η : ℝ} (h : (ξ, η) ∈ stdSimplex2D) :
    0 ≤ triBernstein d i j k ξ η := by
  by_cases hsum : i + j + k = d
  · rw [triBernstein_apply hsum]
    rcases mem_stdSimplex2D.mp h with ⟨hξ, hη, hξη⟩
    have h1 : 0 ≤ 1 - ξ - η := by linarith
    positivity
  · rw [triBernstein_of_sum_ne hsum]

/-- Partition of unity for the bivariate Bernstein basis of degree `d`. -/
theorem sum_triBernstein_eq_one (d : ℕ) (ξ η : ℝ) :
    ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1 - i),
      triBernstein d i j (d - i - j) ξ η = 1 := by
  have hinner : ∀ i ∈ Finset.range (d + 1),
      (∑ j ∈ Finset.range (d + 1 - i), triBernstein d i j (d - i - j) ξ η) =
        (d.choose i : ℝ) * ξ ^ i * (1 - ξ) ^ (d - i) := by
    intro i hi
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hrange : d + 1 - i = d - i + 1 := by omega
    have hterm : ∀ j ∈ Finset.range (d - i + 1),
        triBernstein d i j (d - i - j) ξ η =
          ((d.choose i : ℝ) * ξ ^ i) *
            (η ^ j * (1 - ξ - η) ^ ((d - i) - j) * ((d - i).choose j : ℝ)) := by
      intro j hj
      have hj' : j < d - i + 1 := Finset.mem_range.mp hj
      have hij : i + j ≤ d := by omega
      rw [triBernstein_eq_choose_mul hij]
      have hsub : d - i - j = (d - i) - j := by omega
      rw [hsub]
      ring
    rw [hrange, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hbinom := (add_pow η (1 - ξ - η) (d - i)).symm
    have hadd : η + (1 - ξ - η) = 1 - ξ := by ring
    rw [hadd] at hbinom
    rw [hbinom]
  rw [Finset.sum_congr rfl hinner]
  have houter := (add_pow ξ (1 - ξ) d).symm
  have hadd : ξ + (1 - ξ) = 1 := by ring
  rw [hadd] at houter
  have hterm2 : ∀ i ∈ Finset.range (d + 1),
      (d.choose i : ℝ) * ξ ^ i * (1 - ξ) ^ (d - i) =
        ξ ^ i * (1 - ξ) ^ (d - i) * (d.choose i : ℝ) := by
    intro i _
    ring
  rw [Finset.sum_congr rfl hterm2, houter, one_pow]

/-- Explicit formulas for the six quadratic (`d = 2`) bivariate Bernstein basis polynomials. -/
theorem triBernstein_two_apply (ξ η : ℝ) :
    triBernstein 2 2 0 0 ξ η = ξ ^ 2 ∧
    triBernstein 2 0 2 0 ξ η = η ^ 2 ∧
    triBernstein 2 0 0 2 ξ η = (1 - ξ - η) ^ 2 ∧
    triBernstein 2 1 1 0 ξ η = 2 * ξ * η ∧
    triBernstein 2 1 0 1 ξ η = 2 * ξ * (1 - ξ - η) ∧
    triBernstein 2 0 1 1 ξ η = 2 * η * (1 - ξ - η) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [triBernstein_apply (by decide)]; norm_num [Nat.factorial]
  · rw [triBernstein_apply (by decide)]; norm_num [Nat.factorial]
  · rw [triBernstein_apply (by decide)]; norm_num [Nat.factorial]
  · rw [triBernstein_apply (by decide)]; norm_num [Nat.factorial]
  · rw [triBernstein_apply (by decide)]; norm_num [Nat.factorial]
  · rw [triBernstein_apply (by decide)]; norm_num [Nat.factorial]

section Patch

universe u

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- Degree-`d` triangular Bézier patch
`p(\xi, \eta) = \sum_{i+j+k=d} B^d_{i,j,k}(\xi, \eta) b_{i,j,k}` defined by control points
`b : \mathbb{N} \times \mathbb{N} \times \mathbb{N} \to E`. -/
@[expose] noncomputable def triBezierPatch (d : ℕ) (b : ℕ × ℕ × ℕ → E) (ξ η : ℝ) : E :=
  ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1 - i),
    triBernstein d i j (d - i - j) ξ η • b (i, j, d - i - j)

lemma triBezierPatch_def (d : ℕ) (b : ℕ × ℕ × ℕ → E) :
    triBezierPatch d b = fun ξ η ↦
      ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1 - i),
        triBernstein d i j (d - i - j) ξ η • b (i, j, d - i - j) :=
  rfl

lemma triBezierPatch_apply (d : ℕ) (b : ℕ × ℕ × ℕ → E) (ξ η : ℝ) :
    triBezierPatch d b ξ η =
      ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1 - i),
        triBernstein d i j (d - i - j) ξ η • b (i, j, d - i - j) :=
  rfl

/-- Constant control points produce the constant patch `v`. -/
theorem triBezierPatch_const (d : ℕ) (v : E) (ξ η : ℝ) :
    triBezierPatch d (fun _ ↦ v) ξ η = v := by
  rw [triBezierPatch_apply]
  have hsum : ∀ i ∈ Finset.range (d + 1),
      (∑ j ∈ Finset.range (d + 1 - i), triBernstein d i j (d - i - j) ξ η • v) =
        (∑ j ∈ Finset.range (d + 1 - i), triBernstein d i j (d - i - j) ξ η) • v := by
    intro i _
    rw [← Finset.sum_smul]
  rw [Finset.sum_congr rfl hsum, ← Finset.sum_smul, sum_triBernstein_eq_one, one_smul]

/-- A linear map commutes with triangular Bézier patch evaluation. -/
theorem triBezierPatch_map {F : Type*} [AddCommGroup F] [Module ℝ F]
    (f : E →ₗ[ℝ] F) (d : ℕ) (b : ℕ × ℕ × ℕ → E) (ξ η : ℝ) :
    f (triBezierPatch d b ξ η) = triBezierPatch d (f ∘ b) ξ η := by
  simp only [triBezierPatch_apply, map_sum, map_smul, Function.comp_apply]

/-- An affine map commutes with triangular Bézier patch evaluation. -/
theorem triBezierPatch_affineMap {F : Type*} [AddCommGroup F] [Module ℝ F]
    (f : E →ᵃ[ℝ] F) (d : ℕ) (b : ℕ × ℕ × ℕ → E) (ξ η : ℝ) :
    f (triBezierPatch d b ξ η) = triBezierPatch d (f ∘ b) ξ η := by
  have hdiff : ∀ x : E, f x = f 0 + f.linear x := fun x ↦ by
    simpa [vadd_eq_add, add_comm] using f.map_vadd 0 x
  calc
    f (triBezierPatch d b ξ η) = f 0 + f.linear (triBezierPatch d b ξ η) := hdiff _
    _ = f 0 + triBezierPatch d (f.linear ∘ b) ξ η := by rw [triBezierPatch_map]
    _ = triBezierPatch d (fun _ ↦ f 0) ξ η + triBezierPatch d (f.linear ∘ b) ξ η := by
      rw [triBezierPatch_const]
    _ = triBezierPatch d (f ∘ b) ξ η := by
      simp only [triBezierPatch_apply, ← Finset.sum_add_distrib, ← smul_add, Function.comp_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hdiff]

/-- Convex-hull containment: for `(\xi, \eta) \in \Delta`, `triBezierPatch d b \xi \eta` lies in the
convex hull of the degree-`d` control net. -/
theorem triBezierPatch_mem_convexHull (d : ℕ) (b : ℕ × ℕ × ℕ → E) {ξ η : ℝ}
    (h : (ξ, η) ∈ stdSimplex2D) :
    triBezierPatch d b ξ η ∈
      convexHull ℝ (Set.range fun q : {p : ℕ × ℕ × ℕ // p.1 + p.2.1 + p.2.2 = d} ↦ b q.val) := by
  let S := Finset.univ.sigma fun i : Fin (d + 1) ↦ Finset.univ (α := Fin (d + 1 - i))
  let w : (i : Fin (d + 1)) × Fin (d + 1 - i) → ℝ := fun p ↦
    triBernstein d p.1 p.2 (d - p.1 - p.2) ξ η
  let z : (i : Fin (d + 1)) × Fin (d + 1 - i) → E := fun p ↦ b (p.1, p.2, d - p.1 - p.2)
  have hw0 : ∀ p ∈ S, 0 ≤ w p := fun p _ ↦ triBernstein_nonneg d p.1 p.2 (d - p.1 - p.2) h
  have hw1 : ∑ p ∈ S, w p = 1 := by
    rw [Finset.sum_sigma]
    simp only [Finset.sum_fin_eq_sum_range]
    convert sum_triBernstein_eq_one d ξ η using 2 with i hi
    have hid : i < d + 1 := Finset.mem_range.mp hi
    simp only [hid, ↓reduceDIte]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjd : j < d + 1 - i := Finset.mem_range.mp hj
    simp only [hjd, ↓reduceDIte]
    rfl
  have hz : ∀ p ∈ S,
      z p ∈ convexHull ℝ
        (Set.range fun q : {p : ℕ × ℕ × ℕ // p.1 + p.2.1 + p.2.2 = d} ↦ b q.val) := by
    intro p _
    have hp : (p.1 : ℕ) + (p.2 : ℕ) + (d - (p.1 : ℕ) - (p.2 : ℕ)) = d := by
      have := p.1.isLt
      have := p.2.isLt
      omega
    exact subset_convexHull ℝ _ ⟨⟨((p.1 : ℕ), (p.2 : ℕ), d - (p.1 : ℕ) - (p.2 : ℕ)), hp⟩, rfl⟩
  have hmem := (convex_convexHull ℝ
    (Set.range fun q : {p : ℕ × ℕ × ℕ // p.1 + p.2.1 + p.2.2 = d} ↦ b q.val)).sum_mem hw0 hw1 hz
  have heq : ∑ p ∈ S, w p • z p = triBezierPatch d b ξ η := by
    rw [Finset.sum_sigma, triBezierPatch_apply]
    simp only [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hid : i < d + 1 := Finset.mem_range.mp hi
    simp only [hid, ↓reduceDIte]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjd : j < d + 1 - i := Finset.mem_range.mp hj
    simp only [hjd, ↓reduceDIte]
    rfl
  rwa [heq] at hmem

/-- Along the boundary edge `\eta = 0`, `triBezierPatch` restricts to the univariate Bernstein
polynomial curve determined by the boundary control points `b(i, 0, d - i)`. -/
theorem triBezierPatch_edge_eta_zero (d : ℕ) (b : ℕ × ℕ × ℕ → E) (ξ : ℝ) :
    triBezierPatch d b ξ 0 =
      ∑ i ∈ Finset.range (d + 1), (bernsteinPolynomial ℝ d i).eval ξ • b (i, 0, d - i) := by
  rw [triBezierPatch_apply]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hd1 : 0 < d + 1 - i := by omega
  rw [Finset.sum_eq_single 0]
  · rw [triBernstein_eq_choose_mul (by omega), bernsteinPolynomial]
    simp
  · intro j hj hj0
    have hjlt : j < d + 1 - i := Finset.mem_range.mp hj
    rw [triBernstein_apply (by omega), zero_pow hj0]
    simp
  · intro h0
    exact absurd (Finset.mem_range.mpr hd1) h0

/-- Along the boundary edge `\xi = 0`, `triBezierPatch` restricts to the univariate Bernstein
polynomial curve determined by the boundary control points `b(0, j, d - j)`. -/
theorem triBezierPatch_edge_xi_zero (d : ℕ) (b : ℕ × ℕ × ℕ → E) (η : ℝ) :
    triBezierPatch d b 0 η =
      ∑ j ∈ Finset.range (d + 1), (bernsteinPolynomial ℝ d j).eval η • b (0, j, d - j) := by
  rw [triBezierPatch_apply, Finset.sum_eq_single 0]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [triBernstein_eq_choose_mul (by omega), bernsteinPolynomial]
    simp
  · intro i _ hi0
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hij : i + j ≤ d := by
      have := Finset.mem_range.mp hj
      omega
    rw [triBernstein_apply (by omega), zero_pow hi0]
    simp
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos d)) h0

/-- Along the hypotenuse `\xi + \eta = 1`, `triBezierPatch` restricts to the univariate Bernstein
polynomial curve determined by the boundary control points `b(i, d - i, 0)`. -/
theorem triBezierPatch_edge_diag (d : ℕ) (b : ℕ × ℕ × ℕ → E) (η : ℝ) :
    triBezierPatch d b η (1 - η) =
      ∑ i ∈ Finset.range (d + 1), (bernsteinPolynomial ℝ d i).eval η • b (i, d - i, 0) := by
  rw [triBezierPatch_apply]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Finset.sum_eq_single (d - i)]
  · have hsub : d - i - (d - i) = 0 := Nat.sub_self (d - i)
    have hsum : i + (d - i) + 0 = d := by omega
    have hfac := factorial_div_eq_choose_mul (d := d) (i := i) (j := d - i) (by omega)
    simp only [Nat.sub_self, Nat.factorial_zero, mul_one] at hfac
    rw [hsub, triBernstein_apply hsum]
    simp only [Nat.factorial_zero, mul_one]
    rw [hfac, bernsteinPolynomial]
    simp
  · intro j hj hjne
    have hjlt : j < d + 1 - i := Finset.mem_range.mp hj
    have hpos : d - i - j ≠ 0 := by omega
    have hzero : (1 - η - (1 - η)) ^ (d - i - j) = 0 := by
      have : (1 : ℝ) - η - (1 - η) = 0 := by ring
      rw [this, zero_pow hpos]
    rw [triBernstein_apply (by omega), hzero]
    simp
  · intro hmem
    exact absurd (Finset.mem_range.mpr (by omega)) hmem

/-- Vertex interpolation at `(0, 0)`: `triBezierPatch d b 0 0 = b(0, 0, d)`. -/
@[simp]
theorem triBezierPatch_zero_zero (d : ℕ) (b : ℕ × ℕ × ℕ → E) :
    triBezierPatch d b 0 0 = b (0, 0, d) := by
  rw [triBezierPatch_edge_eta_zero, Finset.sum_eq_single 0]
  · rw [bernsteinPolynomial.eval_at_0]
    simp
  · intro i _ hi0
    rw [bernsteinPolynomial.eval_at_0, ite_eq_right fun h ↦ absurd h hi0, zero_smul]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos d)) h0

/-- Vertex interpolation at `(1, 0)`: `triBezierPatch d b 1 0 = b(d, 0, 0)`. -/
@[simp]
theorem triBezierPatch_one_zero (d : ℕ) (b : ℕ × ℕ × ℕ → E) :
    triBezierPatch d b 1 0 = b (d, 0, 0) := by
  rw [triBezierPatch_edge_eta_zero, Finset.sum_eq_single d]
  · simp [bernsteinPolynomial]
  · intro i hi hid
    have hilt : i < d := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hid
    have hpos : d - i ≠ 0 := by omega
    simp [bernsteinPolynomial, zero_pow hpos]
  · intro hd
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd

/-- Vertex interpolation at `(0, 1)`: `triBezierPatch d b 0 1 = b(0, d, 0)`. -/
@[simp]
theorem triBezierPatch_zero_one (d : ℕ) (b : ℕ × ℕ × ℕ → E) :
    triBezierPatch d b 0 1 = b (0, d, 0) := by
  rw [triBezierPatch_edge_xi_zero, Finset.sum_eq_single d]
  · simp [bernsteinPolynomial]
  · intro j hj hjd
    have hjlt : j < d := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjd
    have hpos : d - j ≠ 0 := by omega
    simp [bernsteinPolynomial, zero_pow hpos]
  · intro hd
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd

/-- Explicit 6-term expansion of a quadratic (`d = 2`) triangular Bézier patch. -/
theorem triBezierPatch_two_apply (b : ℕ × ℕ × ℕ → E) (ξ η : ℝ) :
    triBezierPatch 2 b ξ η =
      (1 - ξ - η) ^ 2 • b (0, 0, 2) +
      (2 * ξ * (1 - ξ - η)) • b (1, 0, 1) +
      ξ ^ 2 • b (2, 0, 0) +
      (2 * η * (1 - ξ - η)) • b (0, 1, 1) +
      (2 * ξ * η) • b (1, 1, 0) +
      η ^ 2 • b (0, 2, 0) := by
  rw [triBezierPatch_apply, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [Nat.reduceSubDiff, Finset.sum_range_succ, Finset.sum_range_zero]
  have hB := triBernstein_two_apply ξ η
  rcases hB with ⟨h200, h020, h002, h110, h101, h011⟩
  rw [h200, h020, h002, h110, h101, h011]
  abel

/-- Non-degenerate quadratic triangular Bézier patch witness in `EuclideanSpace ℝ (Fin 3)`
interpolating the standard basis triangle at `(0, 0)`, `(1, 0)`, and `(0, 1)` with midpoint
evaluation `(1/4, 1/4, 1/2)` at `(1/3, 1/3)`. -/
theorem exists_nondegenerate_quadBezier_euclideanThree :
    ∃ b : ℕ × ℕ × ℕ → EuclideanSpace ℝ (Fin 3),
      triBezierPatch 2 b 0 0 = EuclideanSpace.single 2 1 ∧
      triBezierPatch 2 b 1 0 = EuclideanSpace.single 0 1 ∧
      triBezierPatch 2 b 0 1 = EuclideanSpace.single 1 1 ∧
      triBezierPatch 2 b (1 / 3) (1 / 3) ∈
        convexHull ℝ (Set.range fun q : {p : ℕ × ℕ × ℕ // p.1 + p.2.1 + p.2.2 = 2} ↦ b q.val) := by
  let b : ℕ × ℕ × ℕ → EuclideanSpace ℝ (Fin 3) := fun p ↦
    match p with
    | (0, 0, 2) => EuclideanSpace.single 2 1
    | (2, 0, 0) => EuclideanSpace.single 0 1
    | (0, 2, 0) => EuclideanSpace.single 1 1
    | (1, 0, 1) => (1 / 2 : ℝ) • (EuclideanSpace.single 2 1 + EuclideanSpace.single 0 1)
    | (0, 1, 1) => (1 / 2 : ℝ) • (EuclideanSpace.single 2 1 + EuclideanSpace.single 1 1)
    | (1, 1, 0) => (1 / 2 : ℝ) • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)
    | _ => 0
  refine ⟨b, triBezierPatch_zero_zero 2 b, triBezierPatch_one_zero 2 b, triBezierPatch_zero_one 2 b,
    triBezierPatch_mem_convexHull 2 b ?_⟩
  simp [stdSimplex2D]
  norm_num

end Patch

end Polynomial
