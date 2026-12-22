module

public import PaperLib.Geometry.GeometricFlowsMinMax.ShiEvolution
public import PaperLib.Geometry.GeometricFlowsMinMax.TensorLaplacian

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Shi's Higher-Derivative Curvature Estimates in Dimension 3

Using the Hamilton–Shi parabolic differential inequalities (`ShiEvolution`) and the weak parabolic
maximum principle (`parabolic_upper_bound_of_le_laplaceBeltrami` in `TensorLaplacian`), this module
proves both the **classic interior Bernstein–Shi derivative estimates** (with an explicit universal
constant independent of initial curvature derivatives) and the **global uniform derivative bounds**
on compact boundaryless 3-manifolds along any smooth Ricci flow `∂_t g = -2 Ric`:

1. `shiInteriorBound K T m`: explicit universal constant depending only on `(K, T, m)`.
2. `IsSmoothRicciFlowOn.shi_interior_estimate_dim_three`:
   `(t - a)^m * |∇^m Ric_{g(t)}(x)|² ≤ shiInteriorBound K (b - a) m` on `[a, b] × M`.
3. `IsSmoothRicciFlowOn.shi_interior_estimate_of_pos_dim_three`:
   `|∇^m Ric_{g(t)}(x)|² ≤ shiInteriorBound K (b - a) m / (t - a)^m` on `(a, b] × M`.
4. `IsSmoothRicciFlowOn.shi_global_estimate_dim_three`:
   for every `m : ℕ`, `∃ C > 0`, `|∇^m Ric_{g(t)}(x)|² ≤ C` uniformly on `[a, b] × M`.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set Topology
open ContinuousLinearMap
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

public noncomputable section

namespace TauCeti.Manifold

/-- Factorial telescoping weight `A_{m, j} = m! / (j! · 2^{m - j})` in the Bernstein–Shi
test function `∑_{j=0}^m A_{m, j} (t - a)^j |∇^j Ric|²`. -/
def shiWeight (m j : ℕ) : ℝ :=
  (m.factorial : ℝ) / ((j.factorial : ℝ) * (2 : ℝ) ^ (m - j))

theorem shiWeight_pos (m j : ℕ) : 0 < shiWeight m j := by
  dsimp only [shiWeight]
  have hf1 : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hf2 : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
  positivity

theorem shiWeight_self (m : ℕ) : shiWeight m m = 1 := by
  dsimp only [shiWeight]
  have hf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  simp [hf]

theorem shiWeight_zero (m : ℕ) : shiWeight m 0 = (m.factorial : ℝ) / (2 : ℝ) ^ m := by
  dsimp only [shiWeight]; simp

/-- Exact telescoping cancellation `(j + 1) * shiWeight m (j + 1) = 2 * shiWeight m j` for
`j < m`. -/
theorem succ_mul_shiWeight_succ {m j : ℕ} (hjm : j < m) :
    ((j + 1 : ℕ) : ℝ) * shiWeight m (j + 1) = 2 * shiWeight m j := by
  dsimp only [shiWeight]
  have hf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  have hpow : (2 : ℝ) ^ (m - j) = 2 * (2 : ℝ) ^ (m - (j + 1)) := by
    have hsub : m - j = (m - (j + 1)) + 1 := by omega
    rw [hsub, pow_succ]; ring
  rw [Nat.factorial_succ, Nat.cast_mul, hpow]
  have hp2 : (2 : ℝ) ^ (m - (j + 1)) ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp [hf, hj1, hp2]

/-- Explicit universal Bernstein–Shi interior bound `C(K, T, m)` depending only on the Ricci
bound `K`, time span `T`, and derivative order `m`. -/
def shiInteriorBound (K T : ℝ) : ℕ → ℝ
  | 0 => (max |K| 1) ^ 2
  | m + 1 =>
      let Cm : ℝ := shiConst (m + 1)
      let B0 : ℝ := Real.sqrt (shiInteriorBound K T 0)
      let Dm : ℝ := Cm * (2 * B0 + (m : ℝ)) + 1
      let Em : ℝ :=
        Cm * (∑ i : Fin m,
          (Real.sqrt (shiInteriorBound K T (i.val + 1)) *
            Real.sqrt (shiInteriorBound K T (m - i.val))) ^ 2) +
        ∑ j : Fin (m + 1),
          shiWeight (m + 1) j.val * shiConst j.val *
            (∑ i : Fin (j.val + 1),
              Real.sqrt (shiInteriorBound K T i.val) *
                Real.sqrt (shiInteriorBound K T (j.val - i.val))) *
            Real.sqrt (shiInteriorBound K T j.val)
      (shiWeight (m + 1) 0 * (max |K| 1) ^ 2 + Em / Dm) * Real.exp (Dm * max T 0)
termination_by n => n
decreasing_by all_goals omega

theorem shiInteriorBound_pos (K T : ℝ) : ∀ m : ℕ, 0 < shiInteriorBound K T m
  | 0 => by
      rw [shiInteriorBound]
      have h1 : (0 : ℝ) < max |K| 1 := lt_of_lt_of_le zero_lt_one (le_max_right |K| 1)
      positivity
  | m + 1 => by
      rw [shiInteriorBound]
      have hCm : 0 < shiConst (m + 1) := shiConst_pos (m + 1)
      have hDm : 0 < shiConst (m + 1) * (2 * Real.sqrt (shiInteriorBound K T 0) + (m : ℝ)) + 1 :=
        by positivity
      have hEm : 0 ≤ shiConst (m + 1) *
          (∑ i : Fin m, (Real.sqrt (shiInteriorBound K T (i.val + 1)) *
            Real.sqrt (shiInteriorBound K T (m - i.val))) ^ 2) +
          ∑ j : Fin (m + 1),
            shiWeight (m + 1) j.val * shiConst j.val *
              (∑ i : Fin (j.val + 1), Real.sqrt (shiInteriorBound K T i.val) *
                Real.sqrt (shiInteriorBound K T (j.val - i.val))) *
              Real.sqrt (shiInteriorBound K T j.val) := by
        refine add_nonneg (mul_nonneg hCm.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
          (Finset.sum_nonneg fun j _ ↦ ?_)
        refine mul_nonneg (mul_nonneg (mul_nonneg (shiWeight_pos _ _).le (shiConst_pos _).le)
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
          (Real.sqrt_nonneg _)
      have hA0 : 0 < shiWeight (m + 1) 0 := shiWeight_pos (m + 1) 0
      have hK1 : 0 < max |K| 1 := lt_of_lt_of_le zero_lt_one (le_max_right |K| 1)
      have hpre : 0 < shiWeight (m + 1) 0 * (max |K| 1) ^ 2 + _ / _ :=
        add_pos_of_pos_of_nonneg (by positivity) (div_nonneg hEm hDm.le)
      exact mul_pos hpre (Real.exp_pos _)

private theorem shi_telescoping_nonpos (m : ℕ) {τ : ℝ} (hτ : 0 ≤ τ)
    (u : ℕ → ℝ) (hu : ∀ j, 0 ≤ u j) :
    ∑ j : Fin (m + 2),
      shiWeight (m + 1) j.val *
        (((j.val : ℝ) * τ ^ (j.val - 1)) * u j.val - 2 * τ ^ j.val * u (j.val + 1)) ≤ 0 := by
  have hsplit :
      ∑ j : Fin (m + 2),
          shiWeight (m + 1) j.val *
            (((j.val : ℝ) * τ ^ (j.val - 1)) * u j.val - 2 * τ ^ j.val * u (j.val + 1)) =
        (∑ j : Fin (m + 2), shiWeight (m + 1) j.val * ((j.val : ℝ) * τ ^ (j.val - 1)) * u j.val) -
        (∑ j : Fin (m + 2), shiWeight (m + 1) j.val * (2 * τ ^ j.val * u (j.val + 1))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit]
  have hfirst :
      ∑ j : Fin (m + 2), shiWeight (m + 1) j.val * ((j.val : ℝ) * τ ^ (j.val - 1)) * u j.val =
        ∑ j : Fin (m + 1),
          ((j.val + 1 : ℕ) : ℝ) * shiWeight (m + 1) (j.val + 1) * τ ^ j.val * u (j.val + 1) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, mul_zero, zero_add, Fin.val_succ,
      Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hsecond :
      ∑ j : Fin (m + 2), shiWeight (m + 1) j.val * (2 * τ ^ j.val * u (j.val + 1)) =
        (∑ j : Fin (m + 1), 2 * shiWeight (m + 1) j.val * τ ^ j.val * u (j.val + 1)) +
        2 * shiWeight (m + 1) (m + 1) * τ ^ (m + 1) * u (m + 2) := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ by simp only [Fin.val_castSucc]; ring
    · simp only [Fin.val_last]; ring
  have hcancel :
      ∑ j : Fin (m + 1),
          ((j.val + 1 : ℕ) : ℝ) * shiWeight (m + 1) (j.val + 1) * τ ^ j.val * u (j.val + 1) =
        ∑ j : Fin (m + 1), 2 * shiWeight (m + 1) j.val * τ ^ j.val * u (j.val + 1) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [succ_mul_shiWeight_succ j.isLt]
  rw [hfirst, hsecond, hcancel]
  have hlast_nn : 0 ≤ 2 * shiWeight (m + 1) (m + 1) * τ ^ (m + 1) * u (m + 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (shiWeight_pos _ _).le)
      (pow_nonneg hτ _)) (hu (m + 2))
  linarith

private theorem sqrt_pow_mul_product_le {τ : ℝ} (hτ : 0 ≤ τ) (u : ℕ → ℝ)
    {j i : ℕ} (hij : i ≤ j) :
    τ ^ j * Real.sqrt (u i) * Real.sqrt (u (j - i)) * Real.sqrt (u j) =
      Real.sqrt (τ ^ i * u i) * Real.sqrt (τ ^ (j - i) * u (j - i)) *
        Real.sqrt (τ ^ j * u j) := by
  rw [Real.sqrt_mul (pow_nonneg hτ i), Real.sqrt_mul (pow_nonneg hτ (j - i)),
    Real.sqrt_mul (pow_nonneg hτ j)]
  have hpow : Real.sqrt (τ ^ i) * Real.sqrt (τ ^ (j - i)) * Real.sqrt (τ ^ j) = τ ^ j := by
    rw [← Real.sqrt_mul (pow_nonneg hτ i), ← pow_add, Nat.add_sub_of_le hij,
      Real.mul_self_sqrt (pow_nonneg hτ j)]
  calc τ ^ j * Real.sqrt (u i) * Real.sqrt (u (j - i)) * Real.sqrt (u j)
      = (Real.sqrt (τ ^ i) * Real.sqrt (τ ^ (j - i)) * Real.sqrt (τ ^ j)) *
          Real.sqrt (u i) * Real.sqrt (u (j - i)) * Real.sqrt (u j) := by rw [hpow]
    _ = _ := by ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

omit [T2Space M] in
private theorem laplaceBeltrami_finset_sum
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {ι : Type*} (s : Finset ι) {f : ι → M → ℝ}
    (hf : ∀ i ∈ s, ContMDiff I 𝓘(ℝ) 2 (f i)) (x : M) :
    laplaceBeltrami I (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, laplaceBeltrami I (f i) x := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      exact laplaceBeltrami_zero I x
  | insert a s ha ih =>
      have hfs : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ ∑ i ∈ s, f i y) :=
        contMDiff_finsetSum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hfa : ContMDiff I 𝓘(ℝ) 2 (f a) := hf a (Finset.mem_insert_self a s)
      have hfun : (fun y ↦ ∑ i ∈ insert a s, f i y) = f a + (fun y ↦ ∑ i ∈ s, f i y) := by
        ext y; simp [Finset.sum_insert ha]
      rw [hfun, laplaceBeltrami_add I hfa hfs x, Finset.sum_insert ha,
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

omit [T2Space M] in
private theorem affine_parabolic_upper_bound [CompactSpace M] [I.Boundaryless]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b : ℝ} (hab : a ≤ b) {u u_t : ℝ → M → ℝ} {A₀ D B : ℝ}
    (hA₀ : 0 ≤ A₀) (hD : 0 < D) (hB : 0 ≤ B)
    (hu_cont : ContinuousOn (fun p : ℝ × M ↦ u p.1 p.2) (Icc a b ×ˢ univ))
    (hu_space : ∀ t ∈ Ioc a b, ContMDiff I 𝓘(ℝ) 2 (u t))
    (hu_time : ∀ t ∈ Ioc a b, ∀ x : M,
      HasDerivWithinAt (fun τ ↦ u τ x) (u_t t x) (Icc a b) t)
    (hinit : ∀ x : M, u a x ≤ A₀)
    (hpde : ∀ t ∈ Ioc a b, ∀ x : M,
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      u_t t x ≤ laplaceBeltrami I (u t) x + D * u t x + B) :
    ∀ t ∈ Icc a b, ∀ x : M,
      u t x ≤ (A₀ + B / D) * Real.exp (D * (b - a)) := by
  let φ : ℝ → ℝ := fun t ↦ (A₀ + B / D) * Real.exp (D * (t - a)) - B / D
  let φ' : ℝ → ℝ := fun t ↦ D * (A₀ + B / D) * Real.exp (D * (t - a))
  have hφ_cont : ContinuousOn φ (Icc a b) :=
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))).sub
        continuous_const).continuousOn
  have hφ_time : ∀ t ∈ Ioc a b, HasDerivWithinAt φ (φ' t) (Icc a b) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun τ : ℝ ↦ D * (τ - a)) D t := by
      simpa using ((hasDerivAt_id' t).sub_const a).const_mul D
    have h2 : HasDerivAt (fun τ : ℝ ↦ Real.exp (D * (τ - a))) (Real.exp (D * (t - a)) * D) t :=
      (Real.hasDerivAt_exp _).comp t h1
    have h3 : HasDerivAt φ (φ' t) t := by
      refine (((h2.const_mul (A₀ + B / D)).sub_const (B / D))).congr_deriv ?_
      dsimp only [φ']; ring
    exact h3.hasDerivWithinAt
  have hle : ∀ t ∈ Icc a b, ∀ x : M, u t x ≤ φ t :=
    parabolic_upper_bound_of_le_laplaceBeltrami (g := g) hab (u := u) (u_t := u_t)
      (X := fun _ _ ↦ 0) (φ := φ) (φ' := φ') (F := fun _ r ↦ D * r + B)
      hu_cont hu_space hu_time hφ_cont hφ_time
      (fun x ↦ by simpa [φ, sub_self, mul_zero, Real.exp_zero] using hinit x)
      (fun t _ ↦ by
        dsimp only [φ, φ']
        have hBD : D * (B / D) = B := mul_div_cancel₀ B hD.ne'
        nlinarith)
      (fun t ht x ↦ by
        dsimp only
        let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
        have h0 := hpde t ht x
        dsimp only at h0
        simpa only [inner_zero_left, add_zero, add_assoc] using h0)
      ⟨D, fun _ _ _ _ ↦ by ring_nf; exact le_rfl⟩
  intro t ht x
  have h1 := hle t ht x
  have hBD : 0 ≤ B / D := div_nonneg hB hD.le
  have hpos : 0 ≤ A₀ + B / D := add_nonneg hA₀ hBD
  have hexp : Real.exp (D * (t - a)) ≤ Real.exp (D * (b - a)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hD.le)
  calc u t x ≤ (A₀ + B / D) * Real.exp (D * (t - a)) - B / D := h1
    _ ≤ (A₀ + B / D) * Real.exp (D * (t - a)) := by linarith
    _ ≤ (A₀ + B / D) * Real.exp (D * (b - a)) := mul_le_mul_of_nonneg_left hexp hpos

/-- **Classic Shi Interior Higher-Derivative Estimate in Dimension 3**:
along a smooth 3D Ricci flow on `[a, c)` of a compact boundaryless manifold with uniform Ricci
bound `|Ric_{g(t)}|² ≤ K²` on `[a, b]` (`a ≤ b < c`), every covariant derivative `∇^m Ric` obeys
`(t - a)^m |∇^m Ric_{g(t)}(x)|² ≤ shiInteriorBound K (b - a) m`, with an explicit universal
constant independent of `M`, `g`, and all initial curvature derivatives. -/
theorem IsSmoothRicciFlowOn.shi_interior_estimate_dim_three [CompactSpace M] [I.Boundaryless]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b c K : ℝ} (hab : a ≤ b) (hbc : b < c)
    (hg : IsSmoothRicciFlowOn g (Ico a c)) (hdim : finrank ℝ E = 3)
    (hRic : ∀ t ∈ Icc a b, ∀ x : M, metricRicciNormSq (g t) x ≤ K ^ 2) :
    ∀ (m : ℕ) (t : ℝ), t ∈ Icc a b → ∀ x : M,
      (t - a) ^ m * metricIteratedRicciNormSq (g t) m x ≤ shiInteriorBound K (b - a) m := by
  have hK2 : K ^ 2 ≤ (max |K| 1) ^ 2 := by
    have h1 : |K| ≤ max |K| 1 := le_max_left |K| 1
    have hnn : 0 ≤ |K| := abs_nonneg K
    rw [← sq_abs K]
    exact sq_le_sq' (by linarith) h1
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      rcases m with _ | m
      · intro t ht x
        rw [pow_zero, one_mul, metricIteratedRicciNormSq_zero, shiInteriorBound]
        exact le_trans (hRic t ht x) hK2
      · let B : ℕ → ℝ := fun j ↦ Real.sqrt (shiInteriorBound K (b - a) j)
        have hB_nn (j : ℕ) : 0 ≤ B j := Real.sqrt_nonneg _
        have hih_sqrt : ∀ j ≤ m, ∀ t ∈ Icc a b, ∀ x : M,
            Real.sqrt ((t - a) ^ j * metricIteratedRicciNormSq (g t) j x) ≤ B j := fun j hj t ht x ↦
          Real.sqrt_le_sqrt (ih j (Nat.lt_succ_of_le hj) t ht x)
        let Cm : ℝ := shiConst (m + 1)
        have hCm_pos : 0 < Cm := shiConst_pos (m + 1)
        let Dm : ℝ := Cm * (2 * B 0 + (m : ℝ)) + 1
        have hDm_pos : 0 < Dm := by
          have : 0 ≤ Cm * (2 * B 0 + (m : ℝ)) := by
            have := hB_nn 0; positivity
          linarith
        let Em : ℝ :=
          Cm * (∑ i : Fin m, (B (i.val + 1) * B (m - i.val)) ^ 2) +
          ∑ j : Fin (m + 1),
            shiWeight (m + 1) j.val * shiConst j.val *
              (∑ i : Fin (j.val + 1), B i.val * B (j.val - i.val)) * B j.val
        have hEm_nn : 0 ≤ Em := by
          refine add_nonneg (mul_nonneg hCm_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
            (Finset.sum_nonneg fun j _ ↦ ?_)
          exact mul_nonneg (mul_nonneg (mul_nonneg (shiWeight_pos _ _).le (shiConst_pos _).le)
            (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hB_nn _) (hB_nn _))) (hB_nn _)
        let F : ℝ → M → ℝ := fun t x ↦
          ∑ j : Fin (m + 2),
            shiWeight (m + 1) j.val * (t - a) ^ j.val * metricIteratedRicciNormSq (g t) j.val x
        have hF_cont : ContinuousOn (fun p : ℝ × M ↦ F p.1 p.2) (Icc a b ×ˢ univ) := by
          have hterm_cont (j : Fin (m + 2)) :
              ContinuousOn (fun p : ℝ × M ↦
                shiWeight (m + 1) j.val * (p.1 - a) ^ j.val *
                  metricIteratedRicciNormSq (g p.1) j.val p.2) (Icc a b ×ˢ univ) :=
            ((continuous_const.mul
              ((continuous_fst.sub continuous_const).pow j.val)).continuousOn).mul
              ((continuousOn_metricIteratedRicciNormSq_Ico (lt_of_le_of_lt hab hbc)
                hg.smooth j.val).mono (prod_mono (Icc_subset_Ico_right hbc) subset_rfl))
          have hsum_cont : ∀ s : Finset (Fin (m + 2)),
              ContinuousOn (fun p : ℝ × M ↦ ∑ j ∈ s,
                shiWeight (m + 1) j.val * (p.1 - a) ^ j.val *
                  metricIteratedRicciNormSq (g p.1) j.val p.2) (Icc a b ×ˢ univ) := by
            intro s
            classical
            induction s using Finset.induction with
            | empty => simp only [Finset.sum_empty]; exact continuousOn_const
            | insert k s hk ihs =>
                simp_rw [Finset.sum_insert hk]
                exact (hterm_cont k).add ihs
          exact hsum_cont Finset.univ
        have hF_space : ∀ t ∈ Ioc a b, ContMDiff I 𝓘(ℝ) 2 (F t) := fun t _ ↦
          contMDiff_finsetSum fun j _ ↦
            contMDiff_const.mul ((contMDiff_metricIteratedRicciNormSq (g t) j.val).of_le (by simp))
        have hderiv_ex : ∀ t ∈ Ioc a b, ∀ x : M, ∀ j : Fin (m + 2),
            ∃ d : ℝ,
              HasDerivAt (fun r ↦ metricIteratedRicciNormSq (g r) j.val x) d t ∧
              (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
                  ⟨(g t).toRiemannianMetric⟩;
                d ≤ laplaceBeltrami I (fun y ↦ covFormNormSq I M (1 + j.val)
                      (iteratedRicci I M j.val y)) x -
                    2 * covFormNormSq I M (1 + (j.val + 1)) (iteratedRicci I M (j.val + 1) x) +
                    shiConst j.val *
                      (∑ i : Fin (j.val + 1),
                        Real.sqrt (covFormNormSq I M (1 + i.val) (iteratedRicci I M i.val x)) *
                          Real.sqrt (covFormNormSq I M (1 + (j.val - i.val))
                            (iteratedRicci I M (j.val - i.val) x))) *
                      Real.sqrt (covFormNormSq I M (1 + j.val) (iteratedRicci I M j.val x))) := by
          intro t ht x j
          let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
          exact (hg.mono Ioo_subset_Ico_self).hasDerivAt_metricIteratedRicciNormSq_le_dim_three
            isOpen_Ioo ⟨ht.1, lt_of_le_of_lt ht.2 hbc⟩ (fun _ _ _ ↦ rfl) hdim j.val x
        classical
        let d_j (t : ℝ) (x : M) (j : Fin (m + 2)) : ℝ :=
          if ht : t ∈ Ioc a b then (hderiv_ex t ht x j).choose else 0
        let F_t (t : ℝ) (x : M) : ℝ :=
          ∑ j : Fin (m + 2),
            shiWeight (m + 1) j.val *
              (((j.val : ℝ) * (t - a) ^ (j.val - 1)) * metricIteratedRicciNormSq (g t) j.val x +
                (t - a) ^ j.val * d_j t x j)
        have hF_time : ∀ t ∈ Ioc a b, ∀ x : M,
            HasDerivWithinAt (fun τ ↦ F τ x) (F_t t x) (Icc a b) t := by
          intro t ht x
          refine (HasDerivAt.fun_sum fun j _ ↦ ?_).hasDerivWithinAt
          have hdj : HasDerivAt (fun r ↦ metricIteratedRicciNormSq (g r) j.val x)
              (d_j t x j) t := by
            simp only [d_j, ht, ↓reduceDIte]
            exact (hderiv_ex t ht x j).choose_spec.1
          have hpow :
              HasDerivAt (fun r : ℝ ↦ (r - a) ^ j.val) ((j.val : ℝ) * (t - a) ^ (j.val - 1)) t := by
            have h1 := (hasDerivAt_pow j.val (t - a)).comp t ((hasDerivAt_id t).sub_const a)
            simpa only [Function.comp_def, id_eq, mul_one] using h1
          have hterm := (hpow.mul hdj).const_mul (shiWeight (m + 1) j.val)
          refine (hterm.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by
            simp only [Pi.mul_apply]; ring)).congr_deriv (by ring)
        have hF_init : ∀ x : M, F a x ≤ shiWeight (m + 1) 0 * (max |K| 1) ^ 2 := by
          intro x
          have hsum : F a x = shiWeight (m + 1) 0 * metricRicciNormSq (g a) x := by
            dsimp only [F]
            rw [Fin.sum_univ_succ]
            have htail : ∑ j : Fin (m + 1),
                shiWeight (m + 1) j.succ.val * (a - a) ^ j.succ.val *
                  metricIteratedRicciNormSq (g a) j.succ.val x = 0 :=
              Finset.sum_eq_zero fun j _ ↦ by simp [sub_self, zero_pow (Nat.succ_ne_zero j.val)]
            rw [htail, add_zero, Fin.val_zero, pow_zero, mul_one, metricIteratedRicciNormSq_zero]
          rw [hsum]
          exact mul_le_mul_of_nonneg_left
            (le_trans (hRic a (left_mem_Icc.mpr hab) x) hK2) (shiWeight_pos _ _).le
        have hF_pde : ∀ t ∈ Ioc a b, ∀ x : M,
            let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
            F_t t x ≤ laplaceBeltrami I (F t) x + Dm * F t x + Em := by
          intro t ht x
          let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
          let τ : ℝ := t - a
          have hτ : 0 ≤ τ := sub_nonneg.mpr ht.1.le
          have ht_icc : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
          let u : ℕ → ℝ := fun j ↦ metricIteratedRicciNormSq (g t) j x
          have hu_nn (j : ℕ) : 0 ≤ u j := metricIteratedRicciNormSq_nonneg (g t) j x
          have hu_eq (j : ℕ) (y : M) :
              metricIteratedRicciNormSq (g t) j y =
                covFormNormSq I M (1 + j) (iteratedRicci I M j y) :=
            metricIteratedRicciNormSq_eq_covFormNormSq (g t) (fun _ _ _ ↦ rfl) j y
          have hlap_F :
              laplaceBeltrami I (F t) x =
                ∑ j : Fin (m + 2),
                  shiWeight (m + 1) j.val * τ ^ j.val *
                    laplaceBeltrami I (fun y ↦ metricIteratedRicciNormSq (g t) j.val y) x := by
            have h1 := laplaceBeltrami_finset_sum (I := I) (Finset.univ : Finset (Fin (m + 2)))
              (f := fun j y ↦ shiWeight (m + 1) j.val * τ ^ j.val *
                metricIteratedRicciNormSq (g t) j.val y)
              (fun j _ ↦ contMDiff_const.mul
                ((contMDiff_metricIteratedRicciNormSq (g t) j.val).of_le (by simp))) x
            rw [show F t = fun y ↦ ∑ j : Fin (m + 2),
                shiWeight (m +
                    1) j.val * τ ^ j.val * metricIteratedRicciNormSq (g t) j.val y from rfl,
              h1]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hfn :
                (fun y ↦ shiWeight (m +
                    1) j.val * τ ^ j.val * metricIteratedRicciNormSq (g t) j.val y) =
                  (shiWeight (m + 1) j.val * τ ^ j.val) •
                    (fun y ↦ metricIteratedRicciNormSq (g t) j.val y) := by
              ext y; simp [smul_eq_mul]
            rw [hfn]
            exact laplaceBeltrami_smul I (shiWeight (m + 1) j.val * τ ^ j.val)
              ((contMDiff_metricIteratedRicciNormSq (g t) j.val).of_le (by simp)) x
          have hdj_le (j : Fin (m + 2)) :
              d_j t x j ≤
                laplaceBeltrami I (fun y ↦ metricIteratedRicciNormSq (g t) j.val y) x -
                  2 * u (j.val + 1) +
                  shiConst j.val *
                    (∑ i : Fin (j.val + 1), Real.sqrt (u i.val) * Real.sqrt (u (j.val - i.val))) *
                    Real.sqrt (u j.val) := by
            have h0 := (hderiv_ex t ht x j).choose_spec.2
            simp only [d_j, ht, ↓reduceDIte]
            dsimp only at h0
            have hlap_eq :
                laplaceBeltrami I
                  (fun y ↦ covFormNormSq I M (1 + j.val) (iteratedRicci I M j.val y)) x =
                  laplaceBeltrami I (fun y ↦ metricIteratedRicciNormSq (g t) j.val y) x :=
              congrArg (fun f ↦ laplaceBeltrami I f x) (funext fun y ↦ (hu_eq j.val y).symm)
            rw [← hlap_eq]
            simpa only [u, hu_eq] using h0
          have hsum_le :
              F_t t x ≤
                laplaceBeltrami I (F t) x +
                (∑ j : Fin (m + 2),
                  shiWeight (m + 1) j.val *
                    (((j.val : ℝ) * τ ^ (j.val - 1)) * u j.val - 2 * τ ^ j.val * u (j.val + 1))) +
                (∑ j : Fin (m + 2),
                  shiWeight (m + 1) j.val * shiConst j.val * τ ^ j.val *
                    (∑ i : Fin (j.val + 1), Real.sqrt (u i.val) * Real.sqrt (u (j.val - i.val))) *
                    Real.sqrt (u j.val)) := by
            rw [hlap_F, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hwt : 0 ≤ shiWeight (m + 1) j.val * τ ^ j.val :=
              mul_nonneg (shiWeight_pos _ _).le (pow_nonneg hτ _)
            have h1 := mul_le_mul_of_nonneg_left (hdj_le j) hwt
            dsimp only [τ, u] at h1 ⊢
            linarith
          have htele := shi_telescoping_nonpos m hτ u hu_nn
          have hF_ge_last : τ ^ (m + 1) * u (m + 1) ≤ F t x := by
            have hmem := Finset.single_le_sum
              (f := fun j : Fin (m + 2) ↦
                shiWeight (m + 1) j.val * τ ^ j.val * u j.val)
              (fun j _ ↦ mul_nonneg (mul_nonneg (shiWeight_pos _ _).le (pow_nonneg hτ _)) (hu_nn _))
              (Finset.mem_univ (Fin.last (m + 1)))
            simpa only [Fin.val_last, shiWeight_self, one_mul, F, τ, u] using hmem
          have hF_nn : 0 ≤ F t x := le_trans (mul_nonneg (pow_nonneg hτ _) (hu_nn _)) hF_ge_last
          have hreact_le :
              ∑ j : Fin (m + 2),
                shiWeight (m + 1) j.val * shiConst j.val * τ ^ j.val *
                  (∑ i : Fin (j.val + 1), Real.sqrt (u i.val) * Real.sqrt (u (j.val - i.val))) *
                  Real.sqrt (u j.val) ≤
                Dm * F t x + Em := by
            rw [Fin.sum_univ_castSucc]
            have hlow :
                ∑ j : Fin (m + 1),
                  shiWeight (m + 1) j.val * shiConst j.val * τ ^ j.val *
                    (∑ i : Fin (j.val + 1), Real.sqrt (u i.val) * Real.sqrt (u (j.val - i.val))) *
                    Real.sqrt (u j.val) ≤
                ∑ j : Fin (m + 1),
                  shiWeight (m + 1) j.val * shiConst j.val *
                    (∑ i : Fin (j.val + 1), B i.val * B (j.val - i.val)) * B j.val := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hj_le : j.val ≤ m := Nat.lt_succ_iff.mp j.isLt
              have hfac :
                  shiWeight (m + 1) j.val * shiConst j.val * τ ^ j.val *
                      (∑ i : Fin (j.val + 1), Real.sqrt (u i.val) * Real.sqrt (u (j.val - i.val))) *
                      Real.sqrt (u j.val) =
                    shiWeight (m + 1) j.val * shiConst j.val *
                      ∑ i : Fin (j.val + 1),
                        τ ^ j.val * Real.sqrt (u i.val) * Real.sqrt (u (j.val - i.val)) *
                          Real.sqrt (u j.val) := by
                rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ by ring
              have hrhs_fac :
                  shiWeight (m + 1) j.val * shiConst j.val *
                      (∑ i : Fin (j.val + 1), B i.val * B (j.val - i.val)) * B j.val =
                    shiWeight (m + 1) j.val * shiConst j.val *
                      ∑ i : Fin (j.val + 1), B i.val * B (j.val - i.val) * B j.val := by
                rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ by ring
              rw [hfac, hrhs_fac]
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
                (mul_nonneg (shiWeight_pos _ _).le (shiConst_pos _).le)
              have hij : i.val ≤ j.val := Nat.lt_succ_iff.mp i.isLt
              rw [sqrt_pow_mul_product_le hτ u hij]
              have h1 := hih_sqrt i.val (le_trans hij hj_le) t ht_icc x
              have h2 := hih_sqrt (j.val - i.val) (le_trans (Nat.sub_le _ _) hj_le) t ht_icc x
              have h3 := hih_sqrt j.val hj_le t ht_icc x
              exact mul_le_mul (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (hB_nn _)) h3
                (Real.sqrt_nonneg _) (mul_nonneg (hB_nn _) (hB_nn _))
            have htop :
                shiWeight (m + 1) (m + 1) * shiConst (m + 1) * τ ^ (m + 1) *
                    (∑ i : Fin (m + 2), Real.sqrt (u i.val) * Real.sqrt (u (m + 1 - i.val))) *
                    Real.sqrt (u (m + 1)) ≤
                  Dm * F t x + Cm * (∑ i : Fin m, (B (i.val + 1) * B (m - i.val)) ^ 2) := by
              rw [shiWeight_self, one_mul]
              have hsum_top :
                  τ ^ (m + 1) *
                      (∑ i : Fin (m + 2), Real.sqrt (u i.val) * Real.sqrt (u (m + 1 - i.val))) *
                      Real.sqrt (u (m + 1)) ≤
                    (2 * B 0 + (m : ℝ)) * F t x +
                      ∑ i : Fin m, (B (i.val + 1) * B (m - i.val)) ^ 2 := by
                have hsplit_i :
                    ∑ i : Fin (m + 2), Real.sqrt (u i.val) * Real.sqrt (u (m + 1 - i.val)) =
                      2 * Real.sqrt (u 0) * Real.sqrt (u (m + 1)) +
                        ∑ i : Fin m, Real.sqrt (u (i.val + 1)) * Real.sqrt (u (m - i.val)) := by
                  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
                  simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Fin.val_castSucc,
                    Fin.val_last, Nat.sub_self]
                  have hsub (i : Fin m) : m + 1 - (i.val + 1) = m - i.val := by omega
                  simp_rw [hsub]
                  ring
                rw [hsplit_i]
                have hB0 : Real.sqrt (u 0) ≤ B 0 := by
                  simpa only [pow_zero, one_mul, u] using hih_sqrt 0 (Nat.zero_le m) t ht_icc x
                have hend :
                    τ ^ (m + 1) * (2 * Real.sqrt (u 0) * Real.sqrt (u (m + 1))) *
                        Real.sqrt (u (m + 1)) ≤
                      2 * B 0 * F t x := by
                  have hsq : Real.sqrt (u (m + 1)) * Real.sqrt (u (m + 1)) = u (m + 1) :=
                    Real.mul_self_sqrt (hu_nn (m + 1))
                  have heq :
                      τ ^ (m + 1) * (2 * Real.sqrt (u 0) * Real.sqrt (u (m + 1))) *
                          Real.sqrt (u (m + 1)) =
                        2 * Real.sqrt (u 0) * (τ ^ (m + 1) * u (m + 1)) := by
                    calc τ ^ (m + 1) * (2 * Real.sqrt (u 0) * Real.sqrt (u (m + 1))) *
                            Real.sqrt (u (m + 1))
                        = 2 * Real.sqrt (u 0) * (τ ^ (m + 1) *
                            (Real.sqrt (u (m + 1)) * Real.sqrt (u (m + 1)))) := by ring
                      _ = 2 * Real.sqrt (u 0) * (τ ^ (m + 1) * u (m + 1)) := by rw [hsq]
                  rw [heq]
                  exact mul_le_mul (by linarith) hF_ge_last
                    (mul_nonneg (pow_nonneg hτ _) (hu_nn _)) (by linarith [hB_nn 0])
                have hmid :
                    τ ^ (m + 1) *
                        (∑ i : Fin m, Real.sqrt (u (i.val + 1)) * Real.sqrt (u (m - i.val))) *
                        Real.sqrt (u (m + 1)) ≤
                      (m : ℝ) * F t x + ∑ i : Fin m, (B (i.val + 1) * B (m - i.val)) ^ 2 := by
                  have hfac :
                      τ ^ (m + 1) *
                          (∑ i : Fin m, Real.sqrt (u (i.val + 1)) * Real.sqrt (u (m - i.val))) *
                          Real.sqrt (u (m + 1)) =
                        ∑ i : Fin m,
                          τ ^ (m + 1) * Real.sqrt (u (i.val + 1)) *
                            Real.sqrt (u (m + 1 - (i.val + 1))) * Real.sqrt (u (m + 1)) := by
                    rw [Finset.mul_sum, Finset.sum_mul]
                    refine Finset.sum_congr rfl fun i _ ↦ ?_
                    have hsub : m + 1 - (i.val + 1) = m - i.val := by omega
                    rw [hsub]; ring
                  rw [hfac]
                  have hcard : (m : ℝ) * F t x = ∑ _i : Fin m, F t x := by
                    simp [Finset.sum_const, nsmul_eq_mul]
                  rw [hcard, ← Finset.sum_add_distrib]
                  refine Finset.sum_le_sum fun i _ ↦ ?_
                  have hi_le : i.val + 1 ≤ m + 1 := by omega
                  rw [sqrt_pow_mul_product_le hτ u hi_le]
                  have hsub : m + 1 - (i.val + 1) = m - i.val := by omega
                  rw [hsub]
                  have h1 := hih_sqrt (i.val + 1) (Nat.succ_le_of_lt i.isLt) t ht_icc x
                  have h2 := hih_sqrt (m - i.val) (Nat.sub_le m i.val) t ht_icc x
                  have hprod := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (hB_nn _)
                  have hsq_m : Real.sqrt (τ ^ (m + 1) * u (m + 1)) ^ 2 = τ ^ (m + 1) * u (m + 1) :=
                    Real.sq_sqrt (mul_nonneg (pow_nonneg hτ _) (hu_nn _))
                  have hamgm :
                      B (i.val + 1) * B (m - i.val) * Real.sqrt (τ ^ (m + 1) * u (m + 1)) ≤
                        τ ^ (m + 1) * u (m + 1) + (B (i.val + 1) * B (m - i.val)) ^ 2 := by
                    nlinarith [sq_nonneg (B (i.val + 1) * B (m - i.val) -
                      Real.sqrt (τ ^ (m + 1) * u (m + 1))), hsq_m]
                  calc Real.sqrt (τ ^ (i.val + 1) * u (i.val + 1)) *
                          Real.sqrt (τ ^ (m - i.val) * u (m - i.val)) *
                          Real.sqrt (τ ^ (m + 1) * u (m + 1))
                      ≤ B (i.val + 1) * B (m - i.val) * Real.sqrt (τ ^ (m + 1) * u (m + 1)) :=
                        mul_le_mul_of_nonneg_right hprod (Real.sqrt_nonneg _)
                    _ ≤ τ ^ (m + 1) * u (m + 1) + (B (i.val + 1) * B (m - i.val)) ^ 2 := hamgm
                    _ ≤ F t x + (B (i.val + 1) * B (m - i.val)) ^ 2 := by linarith
                linarith
              have hmul := mul_le_mul_of_nonneg_left hsum_top hCm_pos.le
              have heq_l :
                  shiConst (m + 1) * τ ^ (m + 1) *
                      (∑ i : Fin (m + 2), Real.sqrt (u i.val) * Real.sqrt (u (m + 1 - i.val))) *
                      Real.sqrt (u (m + 1)) =
                    Cm * (τ ^ (m + 1) *
                      (∑ i : Fin (m + 2), Real.sqrt (u i.val) * Real.sqrt (u (m + 1 - i.val))) *
                      Real.sqrt (u (m + 1))) := by dsimp only [Cm]; ring
              rw [heq_l]
              dsimp only [Dm]
              nlinarith
            simp only [Fin.val_last, Fin.val_castSucc]
            dsimp only [Em]
            linarith
          linarith
        have hA0_nn : 0 ≤ shiWeight (m + 1) 0 * (max |K| 1) ^ 2 :=
          mul_nonneg (shiWeight_pos _ _).le (sq_nonneg _)
        have hbound := affine_parabolic_upper_bound (g := g) hab hA0_nn hDm_pos hEm_nn
          hF_cont hF_space hF_time hF_init hF_pde
        intro t ht x
        have hF_ge : (t - a) ^ (m + 1) * metricIteratedRicciNormSq (g t) (m + 1) x ≤ F t x := by
          have hmem := Finset.single_le_sum
            (f := fun j : Fin (m + 2) ↦
              shiWeight (m + 1) j.val * (t - a) ^ j.val * metricIteratedRicciNormSq (g t) j.val x)
            (fun j _ ↦ mul_nonneg (mul_nonneg (shiWeight_pos _ _).le
              (pow_nonneg (sub_nonneg.mpr ht.1) _)) (metricIteratedRicciNormSq_nonneg _ _ _))
            (Finset.mem_univ (Fin.last (m + 1)))
          simpa only [Fin.val_last, shiWeight_self, one_mul, F] using hmem
        have hmax_T : max (b - a) 0 = b - a := max_eq_left (sub_nonneg.mpr hab)
        rw [shiInteriorBound, hmax_T]
        exact le_trans hF_ge (hbound t ht x)

/-- Interior Shi estimate on `(a, b] × M` in standard `C_m / (t - a)^m` form. -/
theorem IsSmoothRicciFlowOn.shi_interior_estimate_of_pos_dim_three [CompactSpace M] [I.Boundaryless]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b c K : ℝ} (hab : a ≤ b) (hbc : b < c)
    (hg : IsSmoothRicciFlowOn g (Ico a c)) (hdim : finrank ℝ E = 3)
    (hRic : ∀ t ∈ Icc a b, ∀ x : M, metricRicciNormSq (g t) x ≤ K ^ 2)
    (m : ℕ) {t : ℝ} (ht : t ∈ Ioc a b) (x : M) :
    metricIteratedRicciNormSq (g t) m x ≤ shiInteriorBound K (b - a) m / (t - a) ^ m := by
  have hpow : 0 < (t - a) ^ m := pow_pos (sub_pos.mpr ht.1) m
  rw [le_div_iff₀ hpow, mul_comm]
  exact hg.shi_interior_estimate_dim_three hab hbc hdim hRic m t ⟨ht.1.le, ht.2⟩ x

/-- **Global Bernstein–Shi Higher-Derivative Estimate in Dimension 3**:
along a smooth 3D Ricci flow on `[a, c)` of a compact boundaryless manifold with uniform Ricci
bound `|Ric_{g(t)}|² ≤ K²` on `[a, b]` (`a ≤ b < c`), every iterated covariant derivative
`|∇^m Ric_{g(t)}(x)|²` is uniformly bounded on the entire closed slab `[a, b] × M` (including
`t = a`). -/
theorem IsSmoothRicciFlowOn.shi_global_estimate_dim_three [CompactSpace M] [I.Boundaryless]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b c K : ℝ} (hab : a ≤ b) (hbc : b < c)
    (hg : IsSmoothRicciFlowOn g (Ico a c)) (hdim : finrank ℝ E = 3)
    (hRic : ∀ t ∈ Icc a b, ∀ x : M, metricRicciNormSq (g t) x ≤ K ^ 2) :
    ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ t ∈ Icc a b, ∀ x : M, metricIteratedRicciNormSq (g t) m x ≤ C := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      rcases m with _ | m
      · refine ⟨K ^ 2 + 1, by positivity, fun t ht x ↦ ?_⟩
        rw [metricIteratedRicciNormSq_zero]
        linarith [hRic t ht x]
      · choose C_k hCk_pos hCk_le using fun k : Fin (m + 1) ↦ ih k.val k.isLt
        let B : Fin (m + 1) → ℝ := fun k ↦ Real.sqrt (C_k k)
        have hB_nn (k : Fin (m + 1)) : 0 ≤ B k := Real.sqrt_nonneg _
        obtain ⟨A₀, hA₀_nn, hA₀_ge⟩ : ∃ A₀ : ℝ, 0 ≤ A₀ ∧
            ∀ x : M, metricIteratedRicciNormSq (g a) (m + 1) x ≤ A₀ := by
          by_cases hne : Nonempty M
          · obtain ⟨x₀⟩ := hne
            obtain ⟨xm, _, hxm⟩ := isCompact_univ.exists_isMaxOn ⟨x₀, mem_univ x₀⟩
              (contMDiff_metricIteratedRicciNormSq (g a) (m + 1)).continuous.continuousOn
            exact ⟨max (metricIteratedRicciNormSq (g a) (m + 1) xm) 0, le_max_right _ _,
              fun x ↦ le_trans (hxm (mem_univ x)) (le_max_left _ _)⟩
          · exact ⟨0, le_rfl, fun x ↦ (hne ⟨x⟩).elim⟩
        let Cm : ℝ := shiConst (m + 1)
        have hCm_pos : 0 < Cm := shiConst_pos (m + 1)
        let D : ℝ := Cm * (2 * B 0 + (m : ℝ)) + 1
        have hD_pos : 0 < D := by
          have : 0 ≤ Cm * (2 * B 0 + (m : ℝ)) := by
            have := hB_nn 0; positivity
          linarith
        let Bconst : ℝ :=
          Cm * ∑ i : Fin m, (B ⟨i.val + 1, by omega⟩ * B ⟨m - i.val, by omega⟩) ^ 2
        have hBconst_nn : 0 ≤ Bconst :=
          mul_nonneg hCm_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have hu_cont :
            ContinuousOn (fun p : ℝ × M ↦ metricIteratedRicciNormSq (g p.1) (m + 1) p.2)
              (Icc a b ×ˢ univ) :=
          (continuousOn_metricIteratedRicciNormSq_Ico (lt_of_le_of_lt hab hbc)
            hg.smooth (m + 1)).mono (prod_mono (Icc_subset_Ico_right hbc) subset_rfl)
        have hu_space : ∀ t ∈ Ioc a b,
            ContMDiff I 𝓘(ℝ) 2 (fun x : M ↦ metricIteratedRicciNormSq (g t) (m + 1) x) :=
          fun t _ ↦ (contMDiff_metricIteratedRicciNormSq (g t) (m + 1)).of_le (by simp)
        have hderiv_ex : ∀ t ∈ Ioc a b, ∀ x : M,
            ∃ d : ℝ,
              HasDerivAt (fun r ↦ metricIteratedRicciNormSq (g r) (m + 1) x) d t ∧
              (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
                  ⟨(g t).toRiemannianMetric⟩;
                d ≤ laplaceBeltrami I (fun y ↦ covFormNormSq I M (1 + (m + 1))
                      (iteratedRicci I M (m + 1) y)) x -
                    2 * covFormNormSq I M (1 + (m + 2)) (iteratedRicci I M (m + 2) x) +
                    shiConst (m + 1) *
                      (∑ i : Fin (m + 2),
                        Real.sqrt (covFormNormSq I M (1 + i.val) (iteratedRicci I M i.val x)) *
                          Real.sqrt (covFormNormSq I M (1 + (m + 1 - i.val))
                            (iteratedRicci I M (m + 1 - i.val) x))) *
                      Real.sqrt (covFormNormSq I M (1 + (m + 1))
                        (iteratedRicci I M (m + 1) x))) := by
          intro t ht x
          let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
          exact (hg.mono Ioo_subset_Ico_self).hasDerivAt_metricIteratedRicciNormSq_le_dim_three
            isOpen_Ioo ⟨ht.1, lt_of_le_of_lt ht.2 hbc⟩ (fun _ _ _ ↦ rfl) hdim (m + 1) x
        classical
        let u_t (t : ℝ) (x : M) : ℝ :=
          if ht : t ∈ Ioc a b then (hderiv_ex t ht x).choose else 0
        have hu_time : ∀ t ∈ Ioc a b, ∀ x : M,
            HasDerivWithinAt (fun r ↦ metricIteratedRicciNormSq (g r) (m + 1) x)
              (u_t t x) (Icc a b) t := fun t ht x ↦ by
          simp only [u_t, ht, ↓reduceDIte]
          exact (hderiv_ex t ht x).choose_spec.1.hasDerivWithinAt
        have hu_pde : ∀ t ∈ Ioc a b, ∀ x : M,
            let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
            u_t t x ≤
              laplaceBeltrami I (fun y ↦ metricIteratedRicciNormSq (g t) (m + 1) y) x +
                D * metricIteratedRicciNormSq (g t) (m + 1) x + Bconst := by
          intro t ht x
          let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
          have ht_icc : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
          let v : ℕ → ℝ := fun j ↦ metricIteratedRicciNormSq (g t) j x
          have hv_nn (j : ℕ) : 0 ≤ v j := metricIteratedRicciNormSq_nonneg (g t) j x
          have hv_eq (j : ℕ) (y : M) :
              metricIteratedRicciNormSq (g t) j y =
                covFormNormSq I M (1 + j) (iteratedRicci I M j y) :=
            metricIteratedRicciNormSq_eq_covFormNormSq (g t) (fun _ _ _ ↦ rfl) j y
          have h0 := (hderiv_ex t ht x).choose_spec.2
          simp only [u_t, ht, ↓reduceDIte]
          dsimp only at h0
          have hlap_eq :
              laplaceBeltrami I (fun y ↦ covFormNormSq I M (1 + (m + 1))
                (iteratedRicci I M (m + 1) y)) x =
              laplaceBeltrami I (fun y ↦ metricIteratedRicciNormSq (g t) (m + 1) y) x :=
            congrArg (fun f ↦ laplaceBeltrami I f x) (funext fun y ↦ (hv_eq (m + 1) y).symm)
          have h0' :
              (hderiv_ex t ht x).choose ≤
                laplaceBeltrami I (fun y ↦ metricIteratedRicciNormSq (g t) (m + 1) y) x +
                  Cm * (∑ i : Fin (m + 2), Real.sqrt (v i.val) * Real.sqrt (v (m + 1 - i.val))) *
                    Real.sqrt (v (m + 1)) := by
            have hneg : 0 ≤ 2 * covFormNormSq I M (1 + (m + 2)) (iteratedRicci I M (m + 2) x) :=
              mul_nonneg (by norm_num) (covFormNormSq_nonneg I M _ _)
            have h0'' : (hderiv_ex t ht x).choose ≤
                laplaceBeltrami I (fun y ↦ covFormNormSq I M (1 + (m + 1))
                  (iteratedRicci I M (m + 1) y)) x -
                  2 * covFormNormSq I M (1 + (m + 2)) (iteratedRicci I M (m + 2) x) +
                  Cm * (∑ i : Fin (m + 2), Real.sqrt (v i.val) * Real.sqrt (v (m + 1 - i.val))) *
                    Real.sqrt (v (m + 1)) := by
              simpa only [v, hv_eq, Cm] using h0
            linarith [h0'', hlap_eq, hneg]
          have hsplit_i :
              ∑ i : Fin (m + 2), Real.sqrt (v i.val) * Real.sqrt (v (m + 1 - i.val)) =
                2 * Real.sqrt (v 0) * Real.sqrt (v (m + 1)) +
                  ∑ i : Fin m, Real.sqrt (v (i.val + 1)) * Real.sqrt (v (m - i.val)) := by
            rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
            simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Fin.val_castSucc,
              Fin.val_last, Nat.sub_self]
            have hsub (i : Fin m) : m + 1 - (i.val + 1) = m - i.val := by omega
            simp_rw [hsub]; ring
          have hB_le (k : Fin (m + 1)) : Real.sqrt (v k.val) ≤ B k :=
            Real.sqrt_le_sqrt (hCk_le k t ht_icc x)
          have hsq : Real.sqrt (v (m + 1)) * Real.sqrt (v (m + 1)) = v (m + 1) :=
            Real.mul_self_sqrt (hv_nn (m + 1))
          have hsum_bd :
              (∑ i : Fin (m + 2), Real.sqrt (v i.val) * Real.sqrt (v (m + 1 - i.val))) *
                  Real.sqrt (v (m + 1)) ≤
                (2 * B 0 + (m : ℝ)) * v (m + 1) +
                  ∑ i : Fin m, (B ⟨i.val + 1, by omega⟩ * B ⟨m - i.val, by omega⟩) ^ 2 := by
            rw [hsplit_i, add_mul]
            have hend :
                2 * Real.sqrt (v 0) * Real.sqrt (v (m + 1)) * Real.sqrt (v (m + 1)) ≤
                  2 * B 0 * v (m + 1) := by
              have h0b : Real.sqrt (v 0) ≤ B 0 := hB_le 0
              have heq : 2 * Real.sqrt (v 0) * Real.sqrt (v (m + 1)) * Real.sqrt (v (m + 1)) =
                  2 * Real.sqrt (v 0) * v (m + 1) := by rw [mul_assoc, hsq]
              rw [heq]; exact mul_le_mul_of_nonneg_right (by linarith) (hv_nn _)
            have hmid :
                (∑ i : Fin m, Real.sqrt (v (i.val + 1)) * Real.sqrt (v (m - i.val))) *
                    Real.sqrt (v (m + 1)) ≤
                  (m : ℝ) * v (m + 1) +
                    ∑ i : Fin m, (B ⟨i.val + 1, by omega⟩ * B ⟨m - i.val, by omega⟩) ^ 2 := by
              rw [Finset.sum_mul]
              have hcard : (m : ℝ) * v (m + 1) = ∑ _i : Fin m, v (m + 1) := by
                simp [Finset.sum_const, nsmul_eq_mul]
              rw [hcard, ← Finset.sum_add_distrib]
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have h1 := hB_le ⟨i.val + 1, by omega⟩
              have h2 := hB_le ⟨m - i.val, by omega⟩
              have hprod := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (hB_nn _)
              have hsq_r : Real.sqrt (v (m + 1)) ^ 2 = v (m + 1) := Real.sq_sqrt (hv_nn (m + 1))
              have hamgm :
                  B ⟨i.val + 1, by omega⟩ * B ⟨m - i.val, by omega⟩ * Real.sqrt (v (m + 1)) ≤
                    v (m + 1) + (B ⟨i.val + 1, by omega⟩ * B ⟨m - i.val, by omega⟩) ^ 2 := by
                nlinarith [sq_nonneg (B ⟨i.val + 1, by omega⟩ * B ⟨m - i.val, by omega⟩ -
                  Real.sqrt (v (m + 1))), hsq_r]
              exact le_trans (mul_le_mul_of_nonneg_right hprod (Real.sqrt_nonneg _)) hamgm
            linarith
          have hmul := mul_le_mul_of_nonneg_left hsum_bd hCm_pos.le
          have hmul_eq :
              Cm * (∑ i : Fin (m + 2), Real.sqrt (v i.val) * Real.sqrt (v (m + 1 - i.val))) *
                  Real.sqrt (v (m + 1)) =
                Cm * ((∑ i : Fin (m + 2), Real.sqrt (v i.val) * Real.sqrt (v (m + 1 - i.val))) *
                  Real.sqrt (v (m + 1))) := by ring
          dsimp only [D, Bconst, v] at hmul ⊢
          nlinarith [hv_nn (m + 1)]
        have hbound := affine_parabolic_upper_bound (g := g) hab hA₀_nn hD_pos hBconst_nn
          hu_cont hu_space hu_time hA₀_ge hu_pde
        refine ⟨(A₀ + Bconst / D) * Real.exp (D * (b - a)) + 1, ?_, fun t ht x ↦ ?_⟩
        · have : 0 ≤ (A₀ + Bconst / D) * Real.exp (D * (b - a)) :=
            mul_nonneg (add_nonneg hA₀_nn (div_nonneg hBconst_nn hD_pos.le)) (Real.exp_pos _).le
          linarith
        · linarith [hbound t ht x]

end TauCeti.Manifold
