module

public import PaperLib.Probability.TreeHeatKernel.Boundary
public import PaperLib.Probability.TreeHeatKernel.Spherical

/-!
# Harish-Chandra Integral Representation and Helgason–Fourier Transform on Regular Trees

Harish-Chandra boundary integral representations of real and imaginary spherical functions over the
harmonic measure `SimpleGraph.harmonicMeasure` on `SimpleGraph.TreeBoundary`, Poisson
Radon–Nikodym basepoint change, symmetric two-point integral representation of the ground spherical
function, radial convolution `SimpleGraph.treeRadialConv`, and the Helgason–Fourier and spherical
Fourier transforms (`SimpleGraph.helgasonTransform`, `SimpleGraph.sphericalTransform`) with radial
reduction on $\ell^1(V)$.

## Main declarations

* `SimpleGraph.helgasonTransform`, `SimpleGraph.sphericalTransform`, `SimpleGraph.treeRadialConv`
  (with `_def` and `@[simp]` APIs).
* `SimpleGraph.hasSum_levelFinset`: sphere decomposition of absolutely summable vertex series on a
  locally finite tree.
* `SimpleGraph.imaginarySphericalFun_eq_integral_busemann`: Harish-Chandra boundary integral
  representation of `ProbabilityTheory.imaginarySphericalFun`.
* `SimpleGraph.sphericalFun_eq_integral_busemann`: Harish-Chandra boundary integral representation
  of `ProbabilityTheory.sphericalFun`.
* `SimpleGraph.integral_busemann_basepoint_change`: Poisson Radon–Nikodym basepoint change on
  `SimpleGraph.TreeBoundary`.
* `SimpleGraph.groundSphericalFun_eq_integral_busemann_pair`: symmetric boundary integral
  representation of `sphericalFun q 0 (T.dist x y)`.
* `SimpleGraph.treeRadialConv_eq_tsum_sphere`: sphere-sum decomposition of `treeRadialConv`.
* `SimpleGraph.helgasonTransform_eq_sphericalTransform_of_radial`: reduction of
  `helgasonTransform` to `sphericalTransform` on radial $\ell^1$ functions.
* `SimpleGraph.cubicTree_helgasonFourier_witness`: non-vacuity witness on the cubic tree
  `SimpleGraph.regularTreeGraph 3` (`q = 2`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Real BigOperators

namespace SimpleGraph

private lemma cpow_q_eq_exp {q : ℕ} (hq : 2 ≤ q) (w : ℂ) :
    (q : ℂ) ^ w = Complex.exp (w * (Real.log q : ℂ)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hq0.ne'), mul_comm]
  congr 2; rw [← Complex.ofReal_natCast, Complex.ofReal_log hq0.le]

private lemma finset_sum_range_succ_succ {E : Type*} [AddCommMonoid E] (g : ℕ → E) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 2), g k) = g 0 + (∑ j ∈ Finset.range m, g (j + 1)) + g (m + 1) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ' g m, add_comm (∑ j ∈ Finset.range m, g (j + 1))]

private lemma sphericalFun_zero_le_two {q : ℕ} (hq : 2 ≤ q) (n : ℕ) : sphericalFun q 0 n ≤ 2 := by
  have hsq : ((1 : ℝ) + n) ^ 2 ≤ 4 * (2 : ℝ) ^ n := by
    induction n with
    | zero => norm_num
    | succ k ih =>
      rcases lt_or_ge k 3 with hk | hk
      · interval_cases k <;> norm_num
      · have hk_cast : (3 : ℝ) ≤ k := by exact_mod_cast hk
        calc ((1 : ℝ) + ((k + 1 : ℕ) : ℝ)) ^ 2 = ((k : ℝ) + 2) ^ 2 := by push_cast; ring
          _ ≤ 2 * ((1 : ℝ) + k) ^ 2 := by nlinarith
          _ ≤ 2 * (4 * (2 : ℝ) ^ k) := by linarith
          _ = 4 * (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hpow_ge : (2 : ℝ) ^ n ≤ (q : ℝ) ^ n :=
    pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq) n
  have hprod_sq : (((1 : ℝ) + n) * (q : ℝ) ^ (-(n : ℝ) / 2)) ^ 2 ≤ 4 := by
    rw [mul_pow, sq ((q : ℝ) ^ _), ← Real.rpow_add hq0,
      show -(n : ℝ) / 2 + -(n : ℝ) / 2 = -(n : ℝ) by ring, Real.rpow_neg hq0.le, Real.rpow_natCast,
      ← div_eq_mul_inv, div_le_iff₀ (pow_pos hq0 n)]; linarith
  exact (sphericalFun_zero_comparison hq n).1.trans
    (by nlinarith [Real.rpow_pos_of_pos hq0 (-(n : ℝ) / 2)])

private lemma mem_treeCylinder_iff_treeBusemann_eq {V : Type*} {T : SimpleGraph V}
    (hTree : T.IsTree) (u v : V) (ω : T.TreeBoundary) :
    ω ∈ T.treeCylinder u v ↔ T.treeBusemann u ω v = (T.dist u v : ℤ) := by
  rw [T.mem_treeCylinder_iff_le_rayConfluence hTree, T.treeBusemann_def]
  have hle := T.rayConfluence_le_dist u ω v; omega

private lemma treeCylinder_eq_of_dist_le {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree)
    {o x z : V} (hoz : T.dist o x ≤ T.dist o z) (hxz : T.dist x o ≤ T.dist x z) :
    T.treeCylinder o z = T.treeCylinder x z := by
  ext ω; refine ⟨fun hω ↦ ?_, fun hω ↦ ?_⟩
  · have h1 := (mem_treeCylinder_iff_treeBusemann_eq hTree o z ω).mp hω
    have h2 := T.treeBusemann_eq_of_mem_treeCylinder hTree hoz hω
    have h3 := T.treeBusemann_cocycle hTree o z x ω
    exact (mem_treeCylinder_iff_treeBusemann_eq hTree x z ω).mpr (by omega)
  · have h1 := (mem_treeCylinder_iff_treeBusemann_eq hTree x z ω).mp hω
    have h2 := T.treeBusemann_eq_of_mem_treeCylinder hTree hxz hω
    have h3 := T.treeBusemann_cocycle hTree x z o ω
    exact (mem_treeCylinder_iff_treeBusemann_eq hTree o z ω).mpr (by omega)

/-- Sphere decomposition of an absolutely summable vertex series on a locally finite tree. -/
theorem hasSum_levelFinset {V E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (T : SimpleGraph V) [∀ v, Fintype (T.neighborSet v)] (hTree : T.IsTree) (o : V)
    (g : V → E) (hg : Summable fun x : V ↦ ‖g x‖) :
    HasSum (fun n : ℕ ↦ ∑ x ∈ hTree.levelFinset o n, g x) (∑' x : V, g x) := by
  refine ((Equiv.sigmaFiberEquiv (T.dist o)).hasSum_iff.mpr (Summable.of_norm hg).hasSum).sigma
    fun n ↦ ?_
  rw [← Finset.sum_coe_sort (hTree.levelFinset o n)]
  exact (Equiv.subtypeEquivRight fun _ ↦ hTree.mem_levelFinset_iff.symm).hasSum_iff.mpr
    (hasSum_fintype _)

section Transforms

variable {V : Type*} (T : SimpleGraph V)

/-- **Helgason–Fourier transform** $\widehat{f}(z, \omega)$ on a tree. -/
noncomputable def helgasonTransform (q : ℕ) (o : V) (f : V → ℂ) (z : ℂ) (ω : T.TreeBoundary) : ℂ :=
  ∑' x : V, f x * (q : ℂ) ^ ((1 / 2 + Complex.I * z) * (T.treeBusemann o ω x : ℂ))

/-- Definitional unfolding of `SimpleGraph.helgasonTransform`. -/
theorem helgasonTransform_def (q : ℕ) (o : V) (f : V → ℂ) (z : ℂ) (ω : T.TreeBoundary) :
    T.helgasonTransform q o f z ω =
      ∑' x : V, f x * (q : ℂ) ^ ((1 / 2 + Complex.I * z) * (T.treeBusemann o ω x : ℂ)) := rfl

@[simp, grind =] theorem helgasonTransform_zero (q : ℕ) (o : V) (z : ℂ) (ω : T.TreeBoundary) :
    T.helgasonTransform q o 0 z ω = 0 := by simp [helgasonTransform_def]

@[simp] theorem helgasonTransform_single [DecidableEq V] (q : ℕ) (o x : V) (c z : ℂ)
    (ω : T.TreeBoundary) : T.helgasonTransform q o (Pi.single x c) z ω =
      c * (q : ℂ) ^ ((1 / 2 + Complex.I * z) * (T.treeBusemann o ω x : ℂ)) := by
  rw [helgasonTransform_def, tsum_eq_single x]; · simp
  · intro y hy; simp [hy]

/-- **Spherical Fourier transform** $\mathcal{H} f(\lambda) = \sum_x f(x) \varphi_\lambda(d(o, x))$
on a tree. -/
noncomputable def sphericalTransform (q : ℕ) (o : V) (f : V → ℂ) (lam : ℝ) : ℂ :=
  ∑' x : V, f x * (sphericalFun q lam (T.dist o x) : ℂ)

/-- Definitional unfolding of `SimpleGraph.sphericalTransform`. -/
theorem sphericalTransform_def (q : ℕ) (o : V) (f : V → ℂ) (lam : ℝ) :
    T.sphericalTransform q o f lam = ∑' x : V, f x * (sphericalFun q lam (T.dist o x) : ℂ) := rfl

@[simp, grind =] theorem sphericalTransform_zero (q : ℕ) (o : V) (lam : ℝ) :
    T.sphericalTransform q o 0 lam = 0 := by simp [sphericalTransform_def]

@[simp] theorem sphericalTransform_single [DecidableEq V] (q : ℕ) (o x : V) (c : ℂ) (lam : ℝ) :
    T.sphericalTransform q o (Pi.single x c) lam = c * (sphericalFun q lam (T.dist o x) : ℂ) := by
  rw [sphericalTransform_def, tsum_eq_single x]; · simp
  · intro y hy; simp [hy]

/-- **Radial convolution** $(f \ast g)(x) = \sum_y f(y) g(d(x, y))$. -/
noncomputable def treeRadialConv (f : V → ℝ) (g : ℕ → ℝ) (x : V) : ℝ :=
  ∑' y : V, f y * g (T.dist x y)

/-- Definitional unfolding of `SimpleGraph.treeRadialConv`. -/
theorem treeRadialConv_def (f : V → ℝ) (g : ℕ → ℝ) (x : V) :
    T.treeRadialConv f g x = ∑' y : V, f y * g (T.dist x y) := rfl

@[simp, grind =] theorem treeRadialConv_zero_left (g : ℕ → ℝ) (x : V) :
    T.treeRadialConv 0 g x = 0 := by simp [treeRadialConv_def]

@[simp, grind =] theorem treeRadialConv_zero_right (f : V → ℝ) (x : V) :
    T.treeRadialConv f 0 x = 0 := by simp [treeRadialConv_def]

@[simp] theorem treeRadialConv_single_left [DecidableEq V] (y : V) (c : ℝ) (g : ℕ → ℝ) (x : V) :
    T.treeRadialConv (Pi.single y c) g x = c * g (T.dist x y) := by
  rw [treeRadialConv_def, tsum_eq_single y]; · simp [T.dist_comm (u := x) (v := y)]
  · intro z hz; simp [hz]

end Transforms

variable {V : Type*} (T : SimpleGraph V) [∀ v, Fintype (T.neighborSet v)]

private lemma integral_busemann_cpow_eq {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o x : V) (z : ℂ) :
    ∫ ω, (q : ℂ) ^ ((1 / 2 + z) * (T.treeBusemann o ω x : ℂ)) ∂(T.harmonicMeasure o) =
      if T.dist o x = 0 then 1
      else let m := T.dist o x - 1
        (((q : ℝ) ^ (-((m + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
          ((((q : ℝ) / (q + 1) : ℝ) : ℂ) *
              ((q : ℂ) ^ (((m + 1 : ℕ) : ℂ) * z) + (q : ℂ) ^ (-(((m + 1 : ℕ) : ℂ) * z))) +
            ((((q : ℝ) - 1) / (q + 1) : ℝ) : ℂ) *
              ∑ j ∈ Finset.range m, (q : ℂ) ^ ((((m - 1 : ℤ) : ℂ) - 2 * (j : ℂ)) * z)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hcpow (b : ℤ) : (q : ℂ) ^ ((1 / 2 + z) * (b : ℂ)) =
      (((q : ℝ) ^ ((b : ℝ) / 2) : ℝ) : ℂ) * (q : ℂ) ^ ((b : ℂ) * z) := by
    rw [cpow_q_eq_exp hq, cpow_q_eq_exp hq, show ((1 / 2 + z) * (b : ℂ)) * (Real.log q : ℂ) =
      (((b : ℝ) / 2 * Real.log q : ℝ) : ℂ) + ((b : ℂ) * z) * (Real.log q : ℂ) by push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp, mul_comm ((b : ℝ) / 2) (Real.log q),
      ← Real.rpow_def_of_pos hq0]
  rw [T.integral_treeBusemann_level_sum (by omega) hTree hReg o x
    (fun b : ℤ ↦ (q : ℂ) ^ ((1 / 2 + z) * (b : ℂ)))]
  rcases eq_zero_or_pos (T.dist o x) with hn0 | hn_pos
  · rw [hn0]; simp
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, T.dist o x = m + 1 := ⟨T.dist o x - 1, by omega⟩
    rw [hm, finset_sum_range_succ_succ]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Complex.real_smul, hcpow]
    let p₀ : ℝ := (q : ℝ) ^ (-((m + 1 : ℕ) : ℝ) / 2); let P : ℂ := (p₀ : ℂ)
    have hpk (k : ℕ) : ((q : ℝ) ^ k)⁻¹ *
        (q : ℝ) ^ ((((2 * (k : ℤ) - ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) / 2)) = p₀ := by
      rw [← Real.rpow_natCast (q : ℝ) k, ← Real.rpow_neg hq0.le, ← Real.rpow_add hq0]
      dsimp [p₀]; congr 1; push_cast; ring
    have hend0 : ((((q : ℝ) / ((q : ℝ) + 1) : ℝ) : ℂ) *
        ((((q : ℝ) ^ ((((2 * ((0 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) / 2)) : ℝ) : ℂ) *
          (q : ℂ) ^ (((2 * ((0 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) : ℤ) : ℂ) * z))) =
        P * ((((q : ℝ) / (q + 1) : ℝ) : ℂ) * (q : ℂ) ^ (-(((m + 1 : ℕ) : ℂ) * z))) := by
      have h0 := hpk 0; simp only [pow_zero, inv_one, one_mul] at h0
      rw [h0, show ((2 * ((0 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) : ℤ) : ℂ) * z =
        -(((m + 1 : ℕ) : ℂ) * z) by push_cast; ring]; dsimp [P]; push_cast; ring
    have hend1 : ((((((q : ℝ) + 1) * (q : ℝ) ^ m)⁻¹ : ℝ) : ℂ) *
        ((((q : ℝ) ^ ((((2 * ((m + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) / 2)) : ℝ) : ℂ) *
          (q : ℂ) ^ (((2 * ((m + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) : ℤ) : ℂ) * z))) =
        P * ((((q : ℝ) / (q + 1) : ℝ) : ℂ) * (q : ℂ) ^ (((m + 1 : ℕ) : ℂ) * z)) := by
      have h1 : (((q : ℝ) + 1) * (q : ℝ) ^ m)⁻¹ *
          (q : ℝ) ^ ((((2 * ((m + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) / 2)) =
          ((q : ℝ) / (q + 1)) * p₀ := by
        set X := (q : ℝ) ^ ((((2 * ((m + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) / 2))
        have hm1 : ((q : ℝ) ^ m)⁻¹ * (q : ℝ)⁻¹ * X = p₀ := by
          have hk := hpk (m + 1); rwa [pow_succ, mul_inv] at hk
        rw [mul_inv, show (((q : ℝ) + 1)⁻¹ * ((q : ℝ) ^ m)⁻¹) * X =
          ((q : ℝ) / (q + 1)) * (((q : ℝ) ^ m)⁻¹ * (q : ℝ)⁻¹ * X) by field_simp [hq0.ne'], hm1]
      rw [← mul_assoc, ← Complex.ofReal_mul, h1, Complex.ofReal_mul,
        show ((2 * ((m + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) : ℤ) : ℂ) * z =
          ((m + 1 : ℕ) : ℂ) * z by push_cast; ring]; dsimp [P]; push_cast; ring
    have hmid1 : (∑ j ∈ Finset.range m, (((if j + 1 = m + 1 then (((q : ℝ) + 1) * (q : ℝ) ^ m)⁻¹
            else ((q : ℝ) - 1) / (((q : ℝ) + 1) * (q : ℝ) ^ (j + 1))) : ℝ) : ℂ) *
          ((((q : ℝ) ^ ((((2 * ((j + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) / 2)) : ℝ) : ℂ) *
            (q : ℂ) ^ (((2 * ((j + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) : ℤ) : ℂ) * z))) =
        (P * ((((q : ℝ) - 1) / (q + 1) : ℝ) : ℂ)) *
          ∑ j ∈ Finset.range m, (q : ℂ) ^ ((2 * (j : ℂ) - ((m - 1 : ℤ) : ℂ)) * z) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt := Finset.mem_range.mp hj
      have hj1 : ((q : ℝ) - 1) / (((q : ℝ) + 1) * (q : ℝ) ^ (j + 1)) *
          (q : ℝ) ^ ((((2 * ((j + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) / 2)) =
          p₀ * (((q : ℝ) - 1) / (q + 1)) := by
        rw [div_mul_eq_div_div, div_eq_mul_inv, mul_assoc, hpk (j + 1)]; ring
      rw [ite_eq_right (by omega), ← mul_assoc, ← Complex.ofReal_mul, hj1, Complex.ofReal_mul]
      dsimp [P]; congr 1; congr 1; push_cast; ring
    have hrefl : (∑ j ∈ Finset.range m, (q : ℂ) ^ ((2 * (j : ℂ) - ((m - 1 : ℤ) : ℂ)) * z)) =
        ∑ j ∈ Finset.range m, (q : ℂ) ^ ((((m - 1 : ℤ) : ℂ) - 2 * (j : ℂ)) * z) := by
      rw [← Finset.sum_range_reflect]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt := Finset.mem_range.mp hj
      rw [Nat.cast_sub (by omega : j ≤ m - 1), Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      congr 1; push_cast; ring
    rw [hend0, hmid1, hrefl, hend1]; dsimp [P]; ring

/-- **Harish-Chandra boundary integral representation of `imaginarySphericalFun`**. -/
theorem imaginarySphericalFun_eq_integral_busemann {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o x : V) (δ : ℝ) :
    imaginarySphericalFun q δ (T.dist o x) =
      ∫ ω, (q : ℝ) ^ ((1 / 2 + δ) * (T.treeBusemann o ω x : ℝ)) ∂(T.harmonicMeasure o) := by
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  apply Complex.ofReal_injective
  have hint := T.integrable_comp_treeBusemann (by omega) hTree hReg o x
    (fun b : ℤ ↦ (q : ℝ) ^ ((1 / 2 + δ) * (b : ℝ)))
  change (imaginarySphericalFun q δ (T.dist o x) : ℂ) = Complex.ofRealCLM _
  rw [← ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hint]
  have hcast (r : ℝ) : (((q : ℝ) ^ r : ℝ) : ℂ) = (q : ℂ) ^ (r : ℂ) := by
    rw [Complex.ofReal_cpow hq0, Complex.ofReal_natCast]
  rw [show (fun ω : T.TreeBoundary ↦
      Complex.ofRealCLM ((q : ℝ) ^ ((1 / 2 + δ) * (T.treeBusemann o ω x : ℝ)))) =
      fun ω ↦ (q : ℂ) ^ ((1 / 2 + (δ : ℂ)) * (T.treeBusemann o ω x : ℂ)) from funext fun ω ↦ by
    change (((q : ℝ) ^ ((1 / 2 + δ) * (T.treeBusemann o ω x : ℝ)) : ℝ) : ℂ) = _
    rw [hcast]; congr 1; push_cast; ring, integral_busemann_cpow_eq T hq hTree hReg o x (δ : ℂ)]
  rcases eq_zero_or_pos (T.dist o x) with hn0 | hn_pos
  · rw [hn0, imaginarySphericalFun_zero_dist hq]; simp
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, T.dist o x = m + 1 := ⟨T.dist o x - 1, by omega⟩
    rw [hm, imaginarySphericalFun_succ_eq_sum hq δ m]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; push_cast; simp only [hcast]
    congr 2
    · congr 1; congr 1 <;> congr 1 <;> push_cast <;> ring
    · congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1; push_cast; ring

/-- **Harish-Chandra boundary integral representation of `sphericalFun`**
. -/
theorem sphericalFun_eq_integral_busemann {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o x : V) (lam : ℝ) :
    (sphericalFun q lam (T.dist o x) : ℂ) =
      ∫ ω, (q : ℂ) ^ ((1 / 2 + Complex.I * (lam : ℂ)) * (T.treeBusemann o ω x : ℂ))
        ∂(T.harmonicMeasure o) := by
  have hcos_pair (w₁ w₂ : ℂ) (r : ℝ) (hw₁ : w₁ = (r : ℂ) * (Complex.I * (lam : ℂ)))
      (hw₂ : w₂ = (-(r : ℂ)) * (Complex.I * (lam : ℂ))) :
      (q : ℂ) ^ w₁ + (q : ℂ) ^ w₂ = ((2 * Real.cos (r * (lam * Real.log q)) : ℝ) : ℂ) := by
    rw [hw₁, hw₂, cpow_q_eq_exp hq, cpow_q_eq_exp hq,
      show ((r : ℂ) * (Complex.I * (lam : ℂ))) * (Real.log q : ℂ) =
        (((r * (lam * Real.log q) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      show (-(r : ℂ) * (Complex.I * (lam : ℂ))) * (Real.log q : ℂ) =
        (((-(r * (lam * Real.log q)) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [integral_busemann_cpow_eq T hq hTree hReg o x (Complex.I * (lam : ℂ))]
  rcases eq_zero_or_pos (T.dist o x) with hn0 | hn_pos
  · rw [hn0, sphericalFun_zero_dist]; simp
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, T.dist o x = m + 1 := ⟨T.dist o x - 1, by omega⟩
    rw [hm, sphericalFun_succ_eq_sum_cos q lam m]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hends := hcos_pair (((m + 1 : ℕ) : ℂ) * (Complex.I * (lam : ℂ)))
      (-(((m + 1 : ℕ) : ℂ) * (Complex.I * (lam : ℂ)))) ((m + 1 : ℕ) : ℝ)
      (by push_cast; ring) (by push_cast; ring)
    let S : ℂ := ∑ j ∈ Finset.range m,
      (q : ℂ) ^ ((((m - 1 : ℤ) : ℂ) - 2 * (j : ℂ)) * (Complex.I * (lam : ℂ)))
    have hrefl : S = ∑ j ∈ Finset.range m,
        (q : ℂ) ^ ((-(((m - 1 : ℤ) : ℂ) - 2 * (j : ℂ))) * (Complex.I * (lam : ℂ))) := by
      dsimp [S]; rw [← Finset.sum_range_reflect]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt := Finset.mem_range.mp hj
      rw [Nat.cast_sub (by omega : j ≤ m - 1), Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      congr 1; push_cast; ring
    have hsum_cos : S = ((∑ j ∈ Finset.range m,
        Real.cos ((((m - 1 : ℤ) : ℝ) - 2 * (j : ℝ)) * (lam * Real.log q)) : ℝ) : ℂ) := by
      refine mul_left_cancel₀ (two_ne_zero' ℂ) ?_
      calc 2 * S = S + S := two_mul S
        _ = (∑ j ∈ Finset.range m,
              (q : ℂ) ^ ((((m - 1 : ℤ) : ℂ) - 2 * (j : ℂ)) * (Complex.I * (lam : ℂ)))) +
            ∑ j ∈ Finset.range m,
              (q : ℂ) ^ ((-(((m - 1 : ℤ) : ℂ) - 2 * (j : ℂ))) * (Complex.I * (lam : ℂ))) := by
              conv_rhs => rw [← hrefl]
        _ = ∑ j ∈ Finset.range m, ((2 * Real.cos
              ((((m - 1 : ℤ) : ℝ) - 2 * (j : ℝ)) * (lam * Real.log q)) : ℝ) : ℂ) := by
              rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦
                hcos_pair _ _ (((m - 1 : ℤ) : ℝ) - 2 * (j : ℝ)) (by push_cast; ring)
                  (by push_cast; ring)
        _ = _ := by push_cast; rw [← Finset.mul_sum]
    change _ = _ * (_ + _ * S); rw [hends, hsum_cos]; push_cast; ring

private lemma integral_harmonicMeasure_eq_sum_levelFinset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {q : ℕ} (hq : 1 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (v u : V) (N : ℕ) {G : T.TreeBoundary → E} {val : V → E}
    (hval : ∀ z ∈ hTree.levelFinset u N, ∀ ω ∈ T.treeCylinder u z, G ω = val z) :
    ∫ ω, G ω ∂(T.harmonicMeasure v) =
      ∑ z ∈ hTree.levelFinset u N, (T.harmonicMeasure v).real (T.treeCylinder u z) • val z := by
  classical
  let hprob := T.isProbabilityMeasure_harmonicMeasure hq hTree hReg v
  have hpart (ω : T.TreeBoundary) : ∃! z, z ∈ hTree.levelFinset u N ∧ ω ∈ T.treeCylinder u z :=
    ⟨T.rayFrom u ω N, ⟨hTree.mem_levelFinset_iff.mpr (T.dist_rayFrom hTree u ω N),
      by rw [T.mem_treeCylinder_iff, T.dist_rayFrom hTree]⟩, fun z ⟨hzS, hωz⟩ ↦ by
        rw [T.mem_treeCylinder_iff, hTree.mem_levelFinset_iff.mp hzS] at hωz; exact hωz.symm⟩
  have hG : G = fun ω ↦ ∑ z ∈ hTree.levelFinset u N,
      (T.treeCylinder u z).indicator (fun _ ↦ val z) ω := funext fun ω ↦ by
    obtain ⟨z₀, ⟨hz₀, hω₀⟩, huniq⟩ := hpart ω
    rw [Finset.sum_eq_single z₀, Set.indicator_of_mem hω₀, hval z₀ hz₀ ω hω₀]
    · exact fun z hz hne ↦ Set.indicator_of_notMem (fun hω ↦ hne (huniq z ⟨hz, hω⟩)) _
    · exact fun hnot ↦ (hnot hz₀).elim
  rw [hG, integral_finsetSum _
    (fun z _ ↦ (integrable_const _).indicator (T.measurableSet_treeCylinder u z))]
  exact Finset.sum_congr rfl fun z _ ↦ by
    rw [integral_indicator (T.measurableSet_treeCylinder u z), setIntegral_const]

/-- **Poisson Radon–Nikodym basepoint change on `TreeBoundary T`**. -/
theorem integral_busemann_basepoint_change {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {q : ℕ} (hq : 1 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o x y : V) (F : ℤ → E) :
    ∫ ω, ((q : ℝ) ^ (T.treeBusemann o ω x : ℝ)) • F (T.treeBusemann x ω y) ∂(T.harmonicMeasure o) =
      ∫ ω, F (T.treeBusemann x ω y) ∂(T.harmonicMeasure x) := by
  classical
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  let N : ℕ := 2 * T.dist o x + T.dist x y + 1
  have hgeom (z : V) (hz : z ∈ hTree.levelFinset x N) : T.dist o x ≤ T.dist o z ∧
      T.dist x o ≤ T.dist x z ∧ z ≠ o ∧ z ≠ x ∧ T.dist x y ≤ T.dist x z := by
    have hdz : T.dist x z = N := hTree.mem_levelFinset_iff.mp hz
    have htri := hTree.connected.dist_triangle (u := x) (v := o) (w := z)
    have hcomm := T.dist_comm (u := x) (v := o)
    exact ⟨by omega, by omega, fun hzo ↦ by subst hzo; omega,
      fun hzx ↦ by subst hzx; rw [T.dist_self] at hdz; omega, by omega⟩
  rw [integral_harmonicMeasure_eq_sum_levelFinset T hq hTree hReg o x N
      (val := fun z ↦ ((q : ℝ) ^ ((T.dist o z : ℝ) - (N : ℝ))) • F ((N : ℤ) - (T.dist y z : ℤ)))
      (fun z hzS ω hωz ↦ by
        obtain ⟨hoz, hxz, -, -, hxy⟩ := hgeom z hzS
        have hωo : ω ∈ T.treeCylinder o z := by rwa [treeCylinder_eq_of_dist_le hTree hoz hxz]
        rw [T.treeBusemann_eq_of_mem_treeCylinder hTree hoz hωo,
          T.treeBusemann_eq_of_mem_treeCylinder hTree hxy hωz, hTree.mem_levelFinset_iff.mp hzS]
        push_cast; rfl),
    integral_harmonicMeasure_eq_sum_levelFinset T hq hTree hReg x x N
      (val := fun z ↦ F ((N : ℤ) - (T.dist y z : ℤ))) (fun z hzS ω hωz ↦ by
        rw [T.treeBusemann_eq_of_mem_treeCylinder hTree (hgeom z hzS).2.2.2.2 hωz,
          hTree.mem_levelFinset_iff.mp hzS])]
  refine Finset.sum_congr rfl fun z hzS ↦ ?_
  obtain ⟨hoz, hxz, hzo, hzx, -⟩ := hgeom z hzS
  have hdz : T.dist x z = N := hTree.mem_levelFinset_iff.mp hzS
  rw [smul_smul, Measure.real, Measure.real, T.harmonicMeasure_treeCylinder hq hTree hReg x hzx,
    ← treeCylinder_eq_of_dist_le hTree hoz hxz,
    T.harmonicMeasure_treeCylinder hq hTree hReg o hzo, hdz]; congr 1
  have htoReal (m : ℕ) : ((((q + 1) * q ^ m : ℕ) : ℝ≥0∞)⁻¹).toReal =
      (((q : ℝ) + 1) * (q : ℝ) ^ m)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]; push_cast; rfl
  have hdoz_pos : 1 ≤ T.dist o z := by
    by_contra hlt; exact hzo (hTree.connected.dist_eq_zero_iff.mp (by omega)).symm
  rw [htoReal, htoReal, show (q : ℝ) ^ (T.dist o z - 1) = (q : ℝ) ^ ((T.dist o z : ℝ) - 1) by
        rw [← Real.rpow_natCast, Nat.cast_sub hdoz_pos, Nat.cast_one],
    show (q : ℝ) ^ (N - 1) = (q : ℝ) ^ ((N : ℝ) - 1) by
        rw [← Real.rpow_natCast, Nat.cast_sub (show 1 ≤ N by dsimp [N]; omega), Nat.cast_one],
    mul_inv, mul_inv, ← Real.rpow_neg hq0.le, ← Real.rpow_neg hq0.le, mul_assoc,
    ← Real.rpow_add hq0]; congr 1; congr 1; ring

/-- **Symmetric boundary integral representation of `sphericalFun q 0`**
. -/
theorem groundSphericalFun_eq_integral_busemann_pair {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o x y : V) :
    sphericalFun q 0 (T.dist x y) = ∫ ω, (q : ℝ) ^ ((1 / 2 : ℝ) * (T.treeBusemann o ω x : ℝ)) *
      (q : ℝ) ^ ((1 / 2 : ℝ) * (T.treeBusemann o ω y : ℝ)) ∂(T.harmonicMeasure o) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  simp_rw [show ∀ ω : T.TreeBoundary, (q : ℝ) ^ ((1 / 2 : ℝ) * (T.treeBusemann o ω x : ℝ)) *
      (q : ℝ) ^ ((1 / 2 : ℝ) * (T.treeBusemann o ω y : ℝ)) = (q : ℝ) ^ (T.treeBusemann o ω x : ℝ) *
        (q : ℝ) ^ ((1 / 2 : ℝ) * (T.treeBusemann x ω y : ℝ)) from fun ω ↦ by
    rw [← Real.rpow_add hq0, ← Real.rpow_add hq0]; congr 1
    have hc : (T.treeBusemann o ω y : ℝ) - (T.treeBusemann o ω x : ℝ) =
      (T.treeBusemann x ω y : ℝ) := by exact_mod_cast T.treeBusemann_cocycle hTree o y x ω
    linarith]
  have hbase := T.integral_busemann_basepoint_change (E := ℝ) (by omega) hTree hReg o x y
    (fun b : ℤ ↦ (q : ℝ) ^ ((1 / 2 : ℝ) * (b : ℝ)))
  simp only [smul_eq_mul] at hbase
  rw [hbase, ← imaginarySphericalFun_zero_param,
    T.imaginarySphericalFun_eq_integral_busemann hq hTree hReg x y 0, add_zero]

private lemma sum_levelFinset_treeBusemann_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {q : ℕ} (hq : 1 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (ω : T.TreeBoundary) (n : ℕ) (F : ℤ → E) :
    (∑ z ∈ hTree.levelFinset o n, F (T.treeBusemann o ω z)) =
      ((hTree.levelFinset o n).card : ℝ) •
        ∫ ω', F (T.treeBusemann o ω' (T.rayFrom o ω n)) ∂(T.harmonicMeasure o) := by
  classical
  let hprob := T.isProbabilityMeasure_harmonicMeasure hq hTree hReg o
  let x₀ := T.rayFrom o ω n
  have hx₀ : T.dist o x₀ = n := T.dist_rayFrom hTree o ω n
  have hωx₀ : ω ∈ T.treeCylinder o x₀ := by rw [T.mem_treeCylinder_iff, hx₀]
  rw [Finset.sum_congr rfl (fun z hz ↦ show F _ = F ((n : ℤ) - (T.dist x₀ z : ℤ)) by
      have hdz : T.dist o z = n := hTree.mem_levelFinset_iff.mp hz
      rw [T.treeBusemann_eq_of_mem_treeCylinder hTree (by omega : T.dist o z ≤ T.dist o x₀) hωx₀,
        hx₀, T.dist_comm (u := z) (v := x₀)]),
    integral_harmonicMeasure_eq_sum_levelFinset T hq hTree hReg o o n
      (val := fun z ↦ F ((n : ℤ) - (T.dist x₀ z : ℤ))) (fun z hzS ω' hω'z ↦ by
        have hdz : T.dist o z = n := hTree.mem_levelFinset_iff.mp hzS
        rw [T.treeBusemann_eq_of_mem_treeCylinder hTree (by omega : T.dist o x₀ ≤ T.dist o z) hω'z,
          hdz]), Finset.smul_sum]
  refine Finset.sum_congr rfl fun z hzS ↦ ?_
  have hdz : T.dist o z = n := hTree.mem_levelFinset_iff.mp hzS
  rw [smul_smul]; suffices hone : ((hTree.levelFinset o n).card : ℝ) *
      (T.harmonicMeasure o).real (T.treeCylinder o z) = 1 by rw [hone, one_smul]
  rw [T.card_treeSphere hTree hReg o n, Measure.real]
  rcases eq_zero_or_pos n with rfl | hn_pos
  · obtain rfl : o = z := hTree.connected.dist_eq_zero_iff.mp hdz
    rw [T.treeCylinder_self hTree, measure_univ]; simp
  · have hzo : z ≠ o := fun h ↦ by rw [h, T.dist_self] at hdz; omega
    rw [ite_eq_right hn_pos.ne', T.harmonicMeasure_treeCylinder hq hTree hReg o hzo, hdz,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, mul_inv_cancel₀]
    exact_mod_cast (show 0 < (q + 1) * q ^ (n - 1) by positivity).ne'

/-- Sphere-sum representation of `SimpleGraph.treeRadialConv`. -/
theorem treeRadialConv_eq_tsum_sphere (hTree : T.IsTree) {f : V → ℝ} {g : ℕ → ℝ} (x : V)
    (hsum : Summable fun y : V ↦ |f y * g (T.dist x y)|) :
    T.treeRadialConv f g x = ∑' n : ℕ, g n * ∑ y ∈ hTree.levelFinset x n, f y := by
  rw [T.treeRadialConv_def]
  refine (T.hasSum_levelFinset hTree x (fun y ↦ f y * g (T.dist x y))
    (by simpa [Real.norm_eq_abs] using hsum)).tsum_eq.symm.trans (tsum_congr fun n ↦ ?_)
  rw [Finset.sum_congr rfl fun y hy ↦ by rw [hTree.mem_levelFinset_iff.mp hy, mul_comm],
    ← Finset.mul_sum]

/-- **Reduction of `helgasonTransform` to `sphericalTransform` on radial $\ell^1$ functions**. -/
theorem helgasonTransform_eq_sphericalTransform_of_radial {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) {f : V → ℂ}
    (hf_rad : ∀ x y : V, T.dist o x = T.dist o y → f x = f y)
    (hf_sum : Summable f) (lam : ℝ) (ω : T.TreeBoundary) :
    T.helgasonTransform q o f (lam : ℂ) ω = T.sphericalTransform q o f lam := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  let g : ℕ → ℂ := fun n ↦ f (T.rayFrom o ω n)
  have hfg (x : V) : f x = g (T.dist o x) :=
    hf_rad x (T.rayFrom o ω (T.dist o x)) (T.dist_rayFrom hTree o ω _).symm
  have hnh (x : V) :
      ‖f x * (q : ℂ) ^ ((1 / 2 + Complex.I * (lam : ℂ)) * (T.treeBusemann o ω x : ℂ))‖ =
        ‖f x‖ * (q : ℝ) ^ ((1 / 2 : ℝ) * (T.treeBusemann o ω x : ℝ)) := by
    rw [norm_mul, cpow_q_eq_exp hq,
      show ((1 / 2 + Complex.I * (lam : ℂ)) * (T.treeBusemann o ω x : ℂ)) * (Real.log q : ℂ) =
        (((1 / 2 : ℝ) * (T.treeBusemann o ω x : ℝ) * Real.log q : ℝ) : ℂ) +
          ((((T.treeBusemann o ω x : ℝ) * (lam * Real.log q) : ℝ) : ℂ) * Complex.I) by
            push_cast; ring,
      Complex.exp_add, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_exp,
      mul_comm ((1 / 2 : ℝ) * (T.treeBusemann o ω x : ℝ)) (Real.log q), ← Real.rpow_def_of_pos hq0,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hq0.le _)]
  have hsum_h : Summable (fun x : V ↦
      ‖f x * (q : ℂ) ^ ((1 / 2 + Complex.I * (lam : ℂ)) * (T.treeBusemann o ω x : ℂ))‖) := by
    classical
    refine summable_of_sum_le (fun _ ↦ norm_nonneg _) (c := 2 * ∑' x : V, ‖f x‖) fun s ↦ ?_
    let S := (Finset.range (s.sup (T.dist o) + 1)).biUnion (hTree.levelFinset o)
    have hsS : s ⊆ S := fun x hx ↦ Finset.mem_biUnion.mpr
      ⟨T.dist o x, Finset.mem_range.mpr (Nat.lt_succ_of_le (s.le_sup hx)),
        hTree.mem_levelFinset_iff.mpr rfl⟩
    have hdisj : (Finset.range (s.sup (T.dist o) + 1) : Set ℕ).PairwiseDisjoint
        (hTree.levelFinset o) := fun m _ n _ hmn ↦ Finset.disjoint_left.mpr fun x hxm hxn ↦
      hmn ((hTree.mem_levelFinset_iff.mp hxm).symm.trans (hTree.mem_levelFinset_iff.mp hxn))
    calc ∑ x ∈ s, ‖f x * (q : ℂ) ^ ((1 / 2 + Complex.I * (lam : ℂ)) *
            (T.treeBusemann o ω x : ℂ))‖
      _ ≤ ∑ x ∈ S, ‖f x * (q : ℂ) ^ ((1 / 2 + Complex.I * (lam : ℂ)) *
            (T.treeBusemann o ω x : ℂ))‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsS fun _ _ _ ↦ norm_nonneg _
      _ = ∑ n ∈ Finset.range (s.sup (T.dist o) + 1), ∑ x ∈ hTree.levelFinset o n,
            ‖f x‖ * (q : ℝ) ^ ((1 / 2 : ℝ) * (T.treeBusemann o ω x : ℝ)) := by
          rw [Finset.sum_biUnion hdisj]; simp_rw [hnh]
      _ ≤ ∑ n ∈ Finset.range (s.sup (T.dist o) + 1), 2 * ∑ x ∈ hTree.levelFinset o n, ‖f x‖ :=
          Finset.sum_le_sum fun n _ ↦ by
            rw [Finset.sum_congr rfl fun x hx ↦ show ‖f x‖ * _ = ‖g n‖ * _ by
                  rw [hfg x, hTree.mem_levelFinset_iff.mp hx], ← Finset.mul_sum,
              sum_levelFinset_treeBusemann_eq T (by omega) hTree hReg o ω n
                (fun b : ℤ ↦ (q : ℝ) ^ ((1 / 2 : ℝ) * (b : ℝ))), ← add_zero (1 / 2 : ℝ),
              ← T.imaginarySphericalFun_eq_integral_busemann hq hTree hReg o (T.rayFrom o ω n) 0,
              imaginarySphericalFun_zero_param, T.dist_rayFrom hTree o ω n, smul_eq_mul,
              Finset.sum_congr rfl fun x hx ↦ show ‖f x‖ = ‖g n‖ by
                rw [hfg x, hTree.mem_levelFinset_iff.mp hx], Finset.sum_const, nsmul_eq_mul]
            linarith [mul_le_mul_of_nonneg_left (sphericalFun_zero_le_two hq n)
              (mul_nonneg (norm_nonneg (g n)) (Nat.cast_nonneg (hTree.levelFinset o n).card))]
      _ = 2 * ∑ x ∈ S, ‖f x‖ := by rw [← Finset.mul_sum, ← Finset.sum_biUnion hdisj]
      _ ≤ 2 * ∑' x : V, ‖f x‖ := mul_le_mul_of_nonneg_left
          (hf_sum.norm.sum_le_tsum S fun _ _ ↦ norm_nonneg _) (by norm_num)
  have hsum_s : Summable (fun x : V ↦ ‖f x * (sphericalFun q lam (T.dist o x) : ℂ)‖) :=
    (hf_sum.norm.mul_right 2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun x ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((abs_sphericalFun_le (q := q) (by omega) lam
        (T.dist o x)).trans (sphericalFun_zero_le_two hq (T.dist o x))) (norm_nonneg _)
  rw [T.helgasonTransform_def, T.sphericalTransform_def,
    ← (T.hasSum_levelFinset hTree o _ hsum_h).tsum_eq,
    ← (T.hasSum_levelFinset hTree o _ hsum_s).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [Finset.sum_congr rfl fun x hx ↦ show f x * _ = g n * _ by
      rw [hfg x, hTree.mem_levelFinset_iff.mp hx], ← Finset.mul_sum,
    sum_levelFinset_treeBusemann_eq T (by omega) hTree hReg o ω n
      (fun b : ℤ ↦ (q : ℂ) ^ ((1 / 2 + Complex.I * (lam : ℂ)) * (b : ℂ))),
    ← T.sphericalFun_eq_integral_busemann hq hTree hReg o (T.rayFrom o ω n) lam,
    T.dist_rayFrom hTree o ω n, Complex.real_smul, Finset.sum_congr rfl fun x hx ↦
      show f x * _ = g n * (sphericalFun q lam n : ℂ) by
        rw [hfg x, hTree.mem_levelFinset_iff.mp hx], Finset.sum_const, nsmul_eq_mul]
  push_cast; ring

/-- Non-vacuity witness on the cubic tree `SimpleGraph.regularTreeGraph 3` (`q = 2`). -/
theorem cubicTree_helgasonFourier_witness :
    Nontrivial (TreeBoundary (regularTreeGraph 3)) ∧
      ∀ (x : RegularTreeVertex 3) (lam : ℝ),
        (sphericalFun 2 lam ((regularTreeGraph 3).dist (regularTreeRoot 3) x) : ℂ) =
          ∫ ω, (2 : ℂ) ^ ((1 / 2 + Complex.I * (lam : ℂ)) *
            ((regularTreeGraph 3).treeBusemann (regularTreeRoot 3) ω x : ℂ))
            ∂((regularTreeGraph 3).harmonicMeasure (regularTreeRoot 3)) := by
  have hTree := isTree_regularTreeGraph 3; have hReg := isRegularOfDegree_regularTreeGraph 3
  exact ⟨(regularTreeGraph 3).nontrivial_treeBoundary (by decide : 1 ≤ 2) hTree hReg
      (regularTreeRoot 3),
    fun x lam ↦ (regularTreeGraph 3).sphericalFun_eq_integral_busemann le_rfl hTree hReg
      (regularTreeRoot 3) x lam⟩

end SimpleGraph

end
