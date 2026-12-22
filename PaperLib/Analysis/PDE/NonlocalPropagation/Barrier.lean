module

public import PaperLib.Analysis.PDE.NonlocalPropagation.Kernel

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Subadditive Slow-Growth Barriers for Lévy Tails

Construction of smooth even coercive subadditive slow-growth barriers
$\psi \in C^\infty(\mathbb{R})$ adapted to arbitrary symmetric nonnegative Lévy jump kernels
$J \colon \mathbb{R} \to [0, \infty)$. Summing dyadic-tail translates
$\chi(\sqrt{1 + x^2} - R_n)$ of a smooth transition function along rapidly growing radii $R_n$
chosen so that $\int_{|y| \ge R_n - 1} J(y)\,\mathrm{d}y \le 2^{-n}$ yields a globally Lipschitz
barrier with bounded second derivative, subadditivity up to $+1$, uniformly bounded
principal-value dispersal $|\mathcal{D}_J[\psi](x)| \le C_J$, and uniformly integrable outer tail
increments $\int_{|y| \ge 1} |\psi(x - y) - \psi(x)| J(y)\,\mathrm{d}y \le C_J$.

## Main declarations

* `NonlocalPropagation.exists_subadditive_levy_barrier`: smooth even coercive subadditive
  slow-growth
  barrier $\psi \in C^\infty(\mathbb{R})$ with bounded first and second derivatives, uniform
  principal-value dispersal bound, and uniform outer tail variation bound.

## References

* Emeric Bouin, Jérôme Coville, Xi Zhang, *Acceleration or finite speed propagation in
  integro-differential equations with logarithmic Allee effect*, arXiv:2412.06505 (2024) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace NonlocalPropagation

open Filter _root_.MeasureTheory Set
open scoped ContDiff ENNReal Topology

private lemma measurableSet_le_abs (r : ℝ) : MeasurableSet {y : ℝ | r ≤ |y|} :=
  measurableSet_le measurable_const continuous_abs.measurable

private def smoothHypot (x : ℝ) : ℝ := √(1 + x ^ 2)

private lemma smoothHypot_pos (x : ℝ) : 0 < smoothHypot x := Real.sqrt_pos.mpr (by positivity)

private lemma one_le_smoothHypot (x : ℝ) : 1 ≤ smoothHypot x := by
  rw [smoothHypot, Real.le_sqrt zero_le_one (by positivity)]; nlinarith [sq_nonneg x]

private lemma abs_le_smoothHypot (x : ℝ) : |x| ≤ smoothHypot x := by
  rw [smoothHypot, Real.le_sqrt (abs_nonneg x) (by positivity), sq_abs]; linarith

private lemma smoothHypot_le_abs_add_one (x : ℝ) : smoothHypot x ≤ |x| + 1 := by
  rw [smoothHypot, Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith [abs_nonneg x, sq_abs x]⟩

private lemma smoothHypot_even (x : ℝ) : smoothHypot (-x) = smoothHypot x := by simp [smoothHypot]

private lemma smoothHypot_subadditive (x y : ℝ) :
    smoothHypot (x + y) ≤ smoothHypot x + smoothHypot y := by
  have h1 := smoothHypot_pos x
  have h2 := smoothHypot_pos y
  have hx2 : smoothHypot x ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hy2 : smoothHypot y ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hxy : x * y ≤ smoothHypot x * smoothHypot y :=
    (le_abs_self _).trans <| (abs_mul x y).le.trans <|
      mul_le_mul (abs_le_smoothHypot x) (abs_le_smoothHypot y) (abs_nonneg y) h1.le
  rw [smoothHypot, Real.sqrt_le_iff]; exact ⟨(add_pos h1 h2).le, by nlinarith⟩

private lemma contDiff_smoothHypot {n : ℕ∞} : ContDiff ℝ n smoothHypot :=
  (contDiff_const.add (contDiff_id.pow 2)).sqrt fun _ ↦ by positivity

private lemma hasDerivAt_smoothHypot (x : ℝ) :
    HasDerivAt smoothHypot (x / smoothHypot x) x := by
  have hinner : HasDerivAt (fun z : ℝ ↦ 1 + z ^ 2) (0 + 2 * x ^ (2 - 1)) x :=
    (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_pow 2 x)
  have hsqrt := hinner.sqrt (by positivity : (1 : ℝ) + x ^ 2 ≠ 0)
  have heq : (0 + 2 * x ^ (2 - 1)) / (2 * √(1 + x ^ 2)) = x / smoothHypot x := by
    have hpos : √(1 + x ^ 2) ≠ 0 := (smoothHypot_pos x).ne'
    change (0 + 2 * x ^ (2 - 1)) / (2 * √(1 + x ^ 2)) = x / √(1 + x ^ 2)
    field_simp [hpos]; ring
  exact heq ▸ hsqrt

private lemma abs_deriv_smoothHypot_le_one (x : ℝ) : |deriv smoothHypot x| ≤ 1 := by
  rw [(hasDerivAt_smoothHypot x).deriv, abs_div, abs_of_pos (smoothHypot_pos x)]
  exact (div_le_one (smoothHypot_pos x)).mpr (abs_le_smoothHypot x)

private lemma abs_deriv_deriv_smoothHypot_le_one (x : ℝ) :
    |deriv (deriv smoothHypot) x| ≤ 1 := by
  have hd : HasDerivAt (deriv smoothHypot) (((smoothHypot x) ^ 3)⁻¹) x := by
    rw [show deriv smoothHypot = fun z ↦ z / smoothHypot z from
      funext fun z ↦ (hasDerivAt_smoothHypot z).deriv]
    have hdiv := (hasDerivAt_id x).div (hasDerivAt_smoothHypot x) (smoothHypot_pos x).ne'
    have heq : (1 * smoothHypot x - x * (x / smoothHypot x)) / smoothHypot x ^ 2 =
        (smoothHypot x ^ 3)⁻¹ := by
      have hpos := (smoothHypot_pos x).ne'
      have hsq : smoothHypot x ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
      field_simp [hpos]; nlinarith
    exact heq ▸ hdiv
  rw [hd.deriv, abs_of_pos (inv_pos.mpr (pow_pos (smoothHypot_pos x) 3))]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_smoothHypot x))

private lemma exists_tail_threshold {J : ℝ → ℝ} (hJ : IsSymmetricLevyKernel J)
    (ε : ℝ) (hε : 0 < ε) (R₀ : ℝ) (hR₀ : 1 ≤ R₀) :
    ∃ R : ℝ, R₀ ≤ R ∧ ∫ y in {y : ℝ | R ≤ |y|}, J y ≤ ε := by
  let S : ℕ → Set ℝ := fun m ↦ {y : ℝ | R₀ + m ≤ |y|}
  have hmeasS : ∀ m, MeasurableSet (S m) := fun m ↦ measurableSet_le_abs (R₀ + m)
  have hsub : ∀ m, S m ⊆ {y : ℝ | 1 ≤ |y|} := fun m y (hy : R₀ + m ≤ |y|) ↦ by
    change 1 ≤ |y|; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have htend : Tendsto (fun m : ℕ ↦ ∫ y in S m, J y) atTop (𝓝 0) := by
    have heq : (fun m : ℕ ↦ ∫ y in S m, J y) =
        fun m : ℕ ↦ ∫ y in {y : ℝ | 1 ≤ |y|}, (S m).indicator J y := by
      ext m; rw [setIntegral_indicator (hmeasS m), Set.inter_eq_right.mpr (hsub m)]
    rw [heq, show (0 : ℝ) = ∫ _ in {y : ℝ | 1 ≤ |y|}, (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun y ↦ J y)
      (fun m ↦ hJ.aestronglyMeasurable.restrict.indicator (hmeasS m))
      hJ.integrableOn_outer (fun m ↦ Eventually.of_forall fun y ↦ ?_)
      (Eventually.of_forall fun y ↦ ?_)
    · rw [Real.norm_eq_abs]
      by_cases hy : y ∈ S m <;> simp [hy, abs_of_nonneg (hJ.nonneg y), hJ.nonneg y]
    · obtain ⟨m₀, hm₀⟩ := exists_nat_gt (|y| - R₀)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop m₀] with m hm
      have hnot : y ∉ S m := by
        dsimp [S]; push Not; linarith [show (m₀ : ℝ) ≤ m from Nat.cast_le.mpr hm]
      simp [hnot]
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp htend ε hε
  refine ⟨R₀ + m, by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)], ?_⟩
  have hm0 := hm m le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun y ↦ hJ.nonneg y)] at hm0
  exact hm0.le

private def buildLevyRadii {J : ℝ → ℝ} (hJ : IsSymmetricLevyKernel J) : ℕ → ℝ
  | 0 =>
      (exists_tail_threshold hJ ((1 / 2 : ℝ) ^ (1 : ℕ)) (by positivity) 2 (by norm_num)).choose + 1
  | n + 1 =>
      (exists_tail_threshold hJ ((1 / 2 : ℝ) ^ (n + 2)) (by positivity)
        (max 2 (2 * buildLevyRadii hJ n + 2))
        (by linarith [le_max_left (2 : ℝ) (2 * buildLevyRadii hJ n + 2)])).choose + 1

private lemma buildLevyRadii_ge_three {J : ℝ → ℝ} (hJ : IsSymmetricLevyKernel J) (n : ℕ) :
    3 ≤ buildLevyRadii hJ n := by
  cases n with
  | zero =>
    have h := (exists_tail_threshold hJ ((1 / 2 : ℝ) ^ (1 : ℕ)) (by positivity) 2
      (by norm_num)).choose_spec.1
    dsimp [buildLevyRadii]; linarith
  | succ n =>
    have h := (exists_tail_threshold hJ ((1 / 2 : ℝ) ^ (n + 2)) (by positivity)
      (max 2 (2 * buildLevyRadii hJ n + 2))
      (by linarith [le_max_left (2 : ℝ) (2 * buildLevyRadii hJ n + 2)])).choose_spec.1
    dsimp [buildLevyRadii]; linarith [le_max_left (2 : ℝ) (2 * buildLevyRadii hJ n + 2)]

private lemma buildLevyRadii_step {J : ℝ → ℝ} (hJ : IsSymmetricLevyKernel J) (n : ℕ) :
    2 * buildLevyRadii hJ n + 3 ≤ buildLevyRadii hJ (n + 1) := by
  have h := (exists_tail_threshold hJ ((1 / 2 : ℝ) ^ (n + 2)) (by positivity)
    (max 2 (2 * buildLevyRadii hJ n + 2))
    (by linarith [le_max_left (2 : ℝ) (2 * buildLevyRadii hJ n + 2)])).choose_spec.1
  dsimp [buildLevyRadii]; linarith [le_max_right (2 : ℝ) (2 * buildLevyRadii hJ n + 2)]

private lemma buildLevyRadii_strictMono {J : ℝ → ℝ} (hJ : IsSymmetricLevyKernel J) :
    StrictMono (buildLevyRadii hJ) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    linarith [buildLevyRadii_ge_three hJ n, buildLevyRadii_step hJ n]

private lemma buildLevyRadii_ge_add_three {J : ℝ → ℝ} (hJ : IsSymmetricLevyKernel J) (n : ℕ) :
    (n : ℝ) + 3 ≤ buildLevyRadii hJ n := by
  induction n with
  | zero => simpa using buildLevyRadii_ge_three hJ 0
  | succ n ih => have hst := buildLevyRadii_step hJ n; push_cast; linarith

private lemma buildLevyRadii_tail_le {J : ℝ → ℝ} (hJ : IsSymmetricLevyKernel J) (n : ℕ) :
    ∫ y in {y : ℝ | buildLevyRadii hJ n - 1 ≤ |y|}, J y ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  cases n with
  | zero =>
    simpa [buildLevyRadii] using
      (exists_tail_threshold hJ ((1 / 2 : ℝ) ^ (1 : ℕ)) (by positivity) 2
        (by norm_num)).choose_spec.2
  | succ n =>
    simpa [buildLevyRadii] using
      (exists_tail_threshold hJ ((1 / 2 : ℝ) ^ (n + 2)) (by positivity)
        (max 2 (2 * buildLevyRadii hJ n + 2))
        (by linarith [le_max_left (2 : ℝ) (2 * buildLevyRadii hJ n + 2)])).choose_spec.2

private lemma deriv_const_outside_Icc {f : ℝ → ℝ} {a b x₀ : ℝ}
    (hcont : Continuous f) (hor : f x₀ < a ∨ b < f x₀) (ha : a ≤ 0) (hb : 1 ≤ b) :
    deriv (fun z ↦ Real.smoothTransition (f z)) x₀ = 0 ∧
      deriv (deriv (fun z ↦ Real.smoothTransition (f z))) x₀ = 0 := by
  rcases hor with hlt | hgt
  · have hopen : IsOpen {x : ℝ | f x < a} := isOpen_lt hcont continuous_const
    have hev : (fun z ↦ Real.smoothTransition (f z)) =ᶠ[𝓝 x₀] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hlt] with x (hx : f x < a)
      exact Real.smoothTransition.zero_of_nonpos (by linarith)
    have hev1 : deriv (fun z ↦ Real.smoothTransition (f z)) =ᶠ[𝓝 x₀] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hlt] with x hx
      have hev' : (fun z ↦ Real.smoothTransition (f z)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hx] with y (hy : f y < a)
        exact Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [hev'.deriv_eq, deriv_const]
    exact ⟨by rw [hev.deriv_eq, deriv_const], by rw [hev1.deriv_eq, deriv_const]⟩
  · have hopen : IsOpen {x : ℝ | b < f x} := isOpen_lt continuous_const hcont
    have hev : (fun z ↦ Real.smoothTransition (f z)) =ᶠ[𝓝 x₀] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hopen.mem_nhds hgt] with x (hx : b < f x)
      exact Real.smoothTransition.one_of_one_le (by linarith)
    have hev1 : deriv (fun z ↦ Real.smoothTransition (f z)) =ᶠ[𝓝 x₀] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hgt] with x hx
      have hev' : (fun z ↦ Real.smoothTransition (f z)) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
        filter_upwards [hopen.mem_nhds hx] with y (hy : b < f y)
        exact Real.smoothTransition.one_of_one_le (by linarith)
      rw [hev'.deriv_eq, deriv_const]
    exact ⟨by rw [hev.deriv_eq, deriv_const], by rw [hev1.deriv_eq, deriv_const]⟩

/-- Smooth subadditive slow-growth barrier adapted to a symmetric nonnegative Lévy kernel $J$:
there exists $\psi \in C^\infty(\mathbb{R})$ that is nonnegative, even, coercive at $+\infty$,
globally Lipschitz with bounded second derivative, subadditive up to $+1$, and has uniformly
bounded principal-value dispersal $|\mathcal{D}_J[\psi](x)| \le C_J$ and uniform outer tail
variation $\int_{|y| \ge 1} |\psi(x - y) - \psi(x)| J(y)\,\mathrm{d}y \le C_J$. -/
theorem exists_subadditive_levy_barrier {J : ℝ → ℝ} (hJ : IsSymmetricLevyKernel J) :
    ∃ ψ : ℝ → ℝ,
      ContDiff ℝ ∞ ψ ∧ (∀ x, 0 ≤ ψ x) ∧ (∀ x, ψ (-x) = ψ x) ∧ Tendsto ψ atTop atTop ∧
      (∃ L₁ L₂, (∀ x, |deriv ψ x| ≤ L₁) ∧ (∀ x, |deriv (deriv ψ) x| ≤ L₂)) ∧
      (∀ x y, ψ (x + y) ≤ ψ x + ψ y + 1) ∧
      ∃ C_J ≥ 0, (∀ x, |nonlocalPVOp J ψ x| ≤ C_J) ∧
        (∀ x, IntegrableOn (fun y ↦ |ψ (x - y) - ψ x| * J y) {y : ℝ | 1 ≤ |y|} volume) ∧
        (∀ x, ∫ y in {y : ℝ | 1 ≤ |y|}, |ψ (x - y) - ψ x| * J y ≤ C_J) := by
  let R : ℕ → ℝ := buildLevyRadii hJ
  let g : ℕ → ℝ → ℝ := fun n x ↦ Real.smoothTransition (smoothHypot x - R n)
  let ψ : ℝ → ℝ := fun x ↦ ∑' n : ℕ, g n x
  have hg_cd : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (g n) := fun n ↦
    Real.smoothTransition.contDiff.comp (contDiff_smoothHypot.sub contDiff_const)
  have hg_nn : ∀ n x, 0 ≤ g n x := fun n x ↦ Real.smoothTransition.nonneg _
  have hg_le1 : ∀ n x, g n x ≤ 1 := fun n x ↦ Real.smoothTransition.le_one _
  have hloc : ∀ x₀ : ℝ, ∃ N : ℕ, ∀ x ∈ Metric.ball x₀ 1,
      (∀ n ≥ N, g n x = 0) ∧ ψ x = ∑ n ∈ Finset.range N, g n x := fun x₀ ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (smoothHypot x₀ + 2)
    refine ⟨N, fun x hx ↦ ?_⟩
    have hx_lt : smoothHypot x < R N := by
      have hdist : |x - x₀| < 1 := by simpa [Real.dist_eq] using hx
      have h1 : smoothHypot x ≤ smoothHypot x₀ + smoothHypot (x - x₀) := by
        simpa using smoothHypot_subadditive x₀ (x - x₀)
      linarith [smoothHypot_le_abs_add_one (x - x₀), buildLevyRadii_ge_add_three hJ N]
    have hvan : ∀ n ≥ N, g n x = 0 := fun n hn ↦
      Real.smoothTransition.zero_of_nonpos
        (by linarith [(buildLevyRadii_strictMono hJ).monotone hn])
    exact ⟨hvan, tsum_eq_sum fun n hn ↦ hvan n (not_lt.mp (Finset.mem_range.not.mp hn))⟩
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    rw [contDiff_iff_contDiffAt]; intro x₀; obtain ⟨N, hN⟩ := hloc x₀
    refine (ContDiff.sum fun n (_ : n ∈ Finset.range N) ↦
      hg_cd n).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx; exact (hN x hx).2
  have hψ_nn : ∀ x, 0 ≤ ψ x := fun x ↦ tsum_nonneg fun n ↦ hg_nn n x
  have hψ_even : ∀ x, ψ (-x) = ψ x := fun x ↦ by dsimp [ψ, g]; simp_rw [smoothHypot_even]
  have hψ_coercive : Tendsto ψ atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro b
    obtain ⟨K, hK⟩ := exists_nat_ge (max b 0)
    refine ⟨R K + 1, fun x hx ↦ ?_⟩
    obtain ⟨N, hN⟩ := hloc x
    have hx_self : x ∈ Metric.ball x 1 := Metric.mem_ball_self zero_lt_one
    have hx1 : R K + 1 ≤ smoothHypot x := hx.trans ((le_abs_self x).trans (abs_le_smoothHypot x))
    have hK_lt_N : K < N := by
      by_contra! hle
      have hg1 : g K x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      linarith [(hN x hx_self).1 K hle]
    rw [(hN x hx_self).2]
    have hall1 : ∀ n ∈ Finset.range (K + 1), (1 : ℝ) ≤ g n x := fun n hn ↦ by
      have hRn := (buildLevyRadii_strictMono hJ).monotone
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
      exact (Real.smoothTransition.one_of_one_le (by linarith)).ge
    exact (by linarith [le_max_left b 0] : b ≤ (K : ℝ) + 1).trans <|
      (by simp : (K : ℝ) + 1 = ∑ _ ∈ Finset.range (K + 1), (1 : ℝ)).le.trans <|
      (Finset.sum_le_sum hall1).trans <|
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_of_lt hK_lt_N))
        fun n _ _ ↦ hg_nn n x
  have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  have hχ_d1_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv Real.smoothTransition) :=
    (contDiff_infty_iff_deriv.mp hχ_cd).2
  have hχ_d2_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv Real.smoothTransition)) :=
    (contDiff_infty_iff_deriv.mp hχ_d1_cd).2
  obtain ⟨K₁, hK₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hχ_d1_cd.continuous.continuousOn
    (s := Set.Icc (0 : ℝ) 1)
  obtain ⟨K₂, hK₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hχ_d2_cd.continuous.continuousOn
    (s := Set.Icc (0 : ℝ) 1)
  let M₁ : ℝ := max K₁ 0
  let M₂ : ℝ := max K₂ 0
  have hχ_out : ∀ x₀ : ℝ, x₀ < 0 ∨ 1 < x₀ →
      deriv Real.smoothTransition x₀ = 0 ∧ deriv (deriv Real.smoothTransition) x₀ = 0 :=
    fun x₀ hor ↦ deriv_const_outside_Icc (f := fun z ↦ z) continuous_id hor le_rfl le_rfl
  have hχ_d1 : ∀ s, |deriv Real.smoothTransition s| ≤ M₁ := fun s ↦ by
    rcases lt_or_ge s 0 with hs0 | hs0
    · rw [(hχ_out s (Or.inl hs0)).1, abs_zero]; exact le_max_right _ _
    · rcases lt_or_ge 1 s with hs1 | hs1
      · rw [(hχ_out s (Or.inr hs1)).1, abs_zero]; exact le_max_right _ _
      · exact (Real.norm_eq_abs _ ▸ hK₁ s ⟨hs0, hs1⟩).trans (le_max_left _ _)
  have hχ_d2 : ∀ s, |deriv (deriv Real.smoothTransition) s| ≤ M₂ := fun s ↦ by
    rcases lt_or_ge s 0 with hs0 | hs0
    · rw [(hχ_out s (Or.inl hs0)).2, abs_zero]; exact le_max_right _ _
    · rcases lt_or_ge 1 s with hs1 | hs1
      · rw [(hχ_out s (Or.inr hs1)).2, abs_zero]; exact le_max_right _ _
      · exact (Real.norm_eq_abs _ ▸ hK₂ s ⟨hs0, hs1⟩).trans (le_max_left _ _)
  have hg_out : ∀ n x₀, (smoothHypot x₀ < R n ∨ R n + 1 < smoothHypot x₀) →
      deriv (g n) x₀ = 0 ∧ deriv (deriv (g n)) x₀ = 0 := fun n x₀ hor ↦
    deriv_const_outside_Icc (f := fun z ↦ smoothHypot z - R n)
      ((contDiff_smoothHypot (n := 0)).continuous.sub continuous_const)
      (hor.imp (fun h ↦ by linarith) (fun h ↦ by linarith)) le_rfl le_rfl
  have hg_d1_eq : ∀ n x,
      deriv (g n) x = deriv Real.smoothTransition (smoothHypot x - R n) * deriv smoothHypot x :=
    fun n x ↦ by
      simpa only [g, Function.comp_def] using
        ((hχ_cd.differentiable (by simp) (smoothHypot x - R n)).hasDerivAt.comp x
          ((hasDerivAt_smoothHypot x).deriv ▸ (hasDerivAt_smoothHypot x).sub_const (R n))).deriv
  have hg_d1_bd : ∀ n x, |deriv (g n) x| ≤ M₁ := fun n x ↦ by
    rw [hg_d1_eq n x, abs_mul]
    exact (mul_le_mul (hχ_d1 _) (abs_deriv_smoothHypot_le_one x) (abs_nonneg _)
      (le_max_right _ _)).trans_eq (mul_one _)
  have hg_d2_bd : ∀ n x, |deriv (deriv (g n)) x| ≤ M₂ + M₁ := fun n x ↦ by
    have hd_sub : HasDerivAt (fun z ↦ smoothHypot z - R n) (deriv smoothHypot x) x :=
      (hasDerivAt_smoothHypot x).deriv ▸ (hasDerivAt_smoothHypot x).sub_const (R n)
    have hd_χ' : HasDerivAt (fun z ↦ deriv Real.smoothTransition (smoothHypot z - R n))
        (deriv (deriv Real.smoothTransition) (smoothHypot x - R n) * deriv smoothHypot x) x := by
      simpa only [Function.comp_def] using
        (hχ_d1_cd.differentiable (by simp) (smoothHypot x - R n)).hasDerivAt.comp x hd_sub
    have hd_h' : HasDerivAt (deriv smoothHypot) (deriv (deriv smoothHypot) x) x :=
      ((contDiff_infty_iff_deriv.mp (contDiff_smoothHypot (n := (⊤ : ℕ∞)))).2.differentiable
        (by simp) x).hasDerivAt
    have hprod := (hd_χ'.mul hd_h').deriv
    change deriv (fun z ↦ deriv Real.smoothTransition (smoothHypot z - R n) *
        deriv smoothHypot z) x = _ at hprod
    rw [funext (hg_d1_eq n), hprod, mul_assoc, ← sq]
    have hsq1 : |deriv smoothHypot x| ^ 2 ≤ 1 := by
      nlinarith [abs_deriv_smoothHypot_le_one x, abs_nonneg (deriv smoothHypot x)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_pow]
    linarith [mul_le_mul (hχ_d2 (smoothHypot x - R n)) hsq1 (sq_nonneg _) (le_max_right K₂ 0),
      mul_le_mul (hχ_d1 (smoothHypot x - R n)) (abs_deriv_deriv_smoothHypot_le_one x)
        (abs_nonneg _) (le_max_right K₁ 0)]
  have hsub_act : ∀ x,
      Set.Subsingleton {n : ℕ | R n ≤ smoothHypot x ∧ smoothHypot x ≤ R n + 1} := by
    intro x n₁ hn₁ n₂ hn₂; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hn₁.2, hn₂.1, (buildLevyRadii_strictMono hJ).monotone (Nat.succ_le_of_lt hlt),
        show 2 * R n₁ + 3 ≤ R (n₁ + 1) from buildLevyRadii_step hJ n₁,
        show 3 ≤ R n₁ from buildLevyRadii_ge_three hJ n₁]
    · linarith [hn₂.2, hn₁.1, (buildLevyRadii_strictMono hJ).monotone (Nat.succ_le_of_lt hgt),
        show 2 * R n₂ + 3 ≤ R (n₂ + 1) from buildLevyRadii_step hJ n₂,
        show 3 ≤ R n₂ from buildLevyRadii_ge_three hJ n₂]
  have hdsum : ∀ (N : ℕ) (f : ℕ → ℝ → ℝ),
      (∀ n ∈ Finset.range N, Differentiable ℝ (f n)) →
      ∀ x, deriv (fun z ↦ ∑ n ∈ Finset.range N, f n z) x =
        ∑ n ∈ Finset.range N, deriv (f n) x := fun N f hf x ↦ by
    have h := (HasDerivAt.sum fun n hn ↦ (hf n hn x).hasDerivAt).deriv
    rwa [show (∑ n ∈ Finset.range N, f n) = fun z ↦ ∑ n ∈ Finset.range N, f n z from
      funext fun z ↦ Finset.sum_apply z _ _] at h
  have hψ_dbounds : (∀ x, |deriv ψ x| ≤ M₁) ∧ (∀ x, |deriv (deriv ψ) x| ≤ M₂ + M₁) := by
    refine ⟨fun x₀ ↦ ?_, fun x₀ ↦ ?_⟩
    · obtain ⟨N, hN⟩ := hloc x₀
      have hev : ψ =ᶠ[𝓝 x₀] fun x ↦ ∑ n ∈ Finset.range N, g n x := by
        filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx; exact (hN x hx).2
      rw [hev.deriv_eq, hdsum N g (fun n _ ↦ (hg_cd n).differentiable (by simp)) x₀]
      by_cases hex : ∃ m ∈ Finset.range N, R m ≤ smoothHypot x₀ ∧ smoothHypot x₀ ≤ R m + 1
      · obtain ⟨m, hm_mem, hm⟩ := hex
        rw [Finset.sum_eq_single m (fun n _ hnm ↦ (hg_out n x₀ (by
          by_contra! hb; exact hnm (hsub_act x₀ hb hm))).1) (fun h ↦ False.elim (h hm_mem))]
        exact hg_d1_bd m x₀
      · push Not at hex
        rw [Finset.sum_eq_zero (fun n hn ↦
          (hg_out n x₀ ((lt_or_ge (smoothHypot x₀) (R n)).imp_right (hex n hn))).1), abs_zero]
        exact le_max_right _ _
    · obtain ⟨N, hN⟩ := hloc x₀
      have hev2 : deriv ψ =ᶠ[𝓝 x₀] fun x ↦ deriv (fun z ↦ ∑ n ∈ Finset.range N, g n z) x := by
        filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
        have hev' : ψ =ᶠ[𝓝 x] fun z ↦ ∑ n ∈ Finset.range N, g n z := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz; exact (hN z hz).2
        exact hev'.deriv_eq
      rw [hev2.deriv_eq, funext (hdsum N g (fun n _ ↦ (hg_cd n).differentiable (by simp))),
        hdsum N (fun n ↦ deriv (g n)) (fun n _ ↦
          (contDiff_infty_iff_deriv.mp (hg_cd n)).2.differentiable (by simp)) x₀]
      by_cases hex : ∃ m ∈ Finset.range N, R m ≤ smoothHypot x₀ ∧ smoothHypot x₀ ≤ R m + 1
      · obtain ⟨m, hm_mem, hm⟩ := hex
        rw [Finset.sum_eq_single m (fun n _ hnm ↦ (hg_out n x₀ (by
          by_contra! hb; exact hnm (hsub_act x₀ hb hm))).2) (fun h ↦ False.elim (h hm_mem))]
        exact hg_d2_bd m x₀
      · push Not at hex
        rw [Finset.sum_eq_zero (fun n hn ↦
          (hg_out n x₀ ((lt_or_ge (smoothHypot x₀) (R n)).imp_right (hex n hn))).2), abs_zero]
        exact add_nonneg (le_max_right _ _) (le_max_right _ _)
  have hψ_subadd : ∀ x y, ψ (x + y) ≤ ψ x + ψ y + 1 := by
    have haux : ∀ x y, smoothHypot y ≤ smoothHypot x → ψ (x + y) ≤ ψ x + ψ y + 1 :=
      fun x y hyx ↦ by
        obtain ⟨N, hN⟩ := hloc (x + y); obtain ⟨Nx, hNx⟩ := hloc x
        let M := max N Nx
        have hxy_sum : ψ (x + y) = ∑ n ∈ Finset.range M, g n (x + y) := by
          rw [(hN (x + y) (Metric.mem_ball_self zero_lt_one)).2]
          exact Finset.sum_subset (Finset.range_mono (le_max_left N Nx)) fun n _ hn ↦
            (hN (x + y) (Metric.mem_ball_self zero_lt_one)).1 n
              (not_lt.mp (Finset.mem_range.not.mp hn))
        have hx_sum : ψ x = ∑ n ∈ Finset.range M, g n x := by
          rw [(hNx x (Metric.mem_ball_self zero_lt_one)).2]
          exact Finset.sum_subset (Finset.range_mono (le_max_right N Nx)) fun n _ hn ↦
            (hNx x (Metric.mem_ball_self zero_lt_one)).1 n (not_lt.mp (Finset.mem_range.not.mp hn))
        by_cases hall : ∀ n ∈ Finset.range M, smoothHypot (x + y) ≤ R n
        · rw [hxy_sum, Finset.sum_eq_zero fun n hn ↦
            Real.smoothTransition.zero_of_nonpos (by linarith [hall n hn])]
          linarith [hψ_nn x, hψ_nn y]
        · push Not at hall
          let S : Finset ℕ := (Finset.range M).filter fun n ↦ R n < smoothHypot (x + y)
          have hS_ne : S.Nonempty := let ⟨n, hnM, hn⟩ := hall; ⟨n, Finset.mem_filter.mpr ⟨hnM, hn⟩⟩
          let k := S.max' hS_ne
          have hk_mem : k ∈ S := Finset.max'_mem S hS_ne
          have hkM : k < M := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
          have hk_gt : R k < smoothHypot (x + y) := (Finset.mem_filter.mp hk_mem).2
          have hxy_le : ψ (x + y) ≤ (k : ℝ) + 1 := by
            rw [hxy_sum, (Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hkM))
              fun n hnM hn ↦ by
                have hkn := Nat.lt_of_succ_le (not_lt.mp (Finset.mem_range.not.mp hn))
                have hle : smoothHypot (x + y) ≤ R n := not_lt.mp fun hlt ↦
                  (Finset.le_max' S n (Finset.mem_filter.mpr ⟨hnM, hlt⟩)).not_gt hkn
                exact Real.smoothTransition.zero_of_nonpos (by linarith)).symm]
            exact (Finset.sum_le_sum fun n _ ↦ hg_le1 n (x + y)).trans_eq (by simp)
          rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
          · rw [hk0, Nat.cast_zero, zero_add] at hxy_le; linarith [hxy_le, hψ_nn x, hψ_nn y]
          · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
            have hmM : m + 1 ≤ M := by omega
            have hm_gt : R (m + 1) < smoothHypot (x + y) := by rwa [hm_eq] at hk_gt
            have hx_Rm : R m + 1 ≤ smoothHypot x := by
              linarith [smoothHypot_subadditive x y,
                show 2 * R m + 3 ≤ R (m + 1) from buildLevyRadii_step hJ m,
                show 3 ≤ R m from buildLevyRadii_ge_three hJ m]
            have hall1 : ∀ n ∈ Finset.range (m + 1), (1 : ℝ) ≤ g n x := fun n hn ↦ by
              have hRn := (buildLevyRadii_strictMono hJ).monotone
                (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
              exact (Real.smoothTransition.one_of_one_le (by linarith)).ge
            have hx_ge : (m : ℝ) + 1 ≤ ψ x := by
              rw [hx_sum]
              exact (by simp : (m : ℝ) + 1 = ∑ _ ∈ Finset.range (m + 1), (1 : ℝ)).le.trans <|
                (Finset.sum_le_sum hall1).trans <|
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmM) fun n _ _ ↦ hg_nn n x
            rw [hm_eq, Nat.cast_succ] at hxy_le; linarith [hxy_le, hx_ge, hψ_nn y]
    intro x y
    rcases le_total (smoothHypot y) (smoothHypot x) with h | h
    · exact haux x y h
    · rw [add_comm x y, add_comm (ψ x) (ψ y)]; exact haux y x h
  have hψ_inc : ∀ x y, |ψ (x - y) - ψ x| ≤ ψ y + 1 := fun x y ↦ by
    rw [abs_le]; refine ⟨?_, ?_⟩
    · linarith [show ψ x ≤ ψ (x - y) + ψ y + 1 by simpa [sub_add_cancel] using hψ_subadd (x - y) y]
    · have h2 : ψ (x - y) ≤ ψ x + ψ (-y) + 1 := by simpa [sub_eq_add_neg] using hψ_subadd x (-y)
      rw [hψ_even y] at h2; linarith
  let Sout : Set ℝ := {y : ℝ | 1 ≤ |y|}
  have hmeas_out := measurableSet_le_abs 1
  let μ_out : Measure ℝ := volume.restrict Sout
  have hg_le_ind : ∀ n y, g n y * J y ≤ {z : ℝ | R n - 1 ≤ |z|}.indicator J y := fun n y ↦ by
    by_cases hy : R n - 1 ≤ |y|
    · rw [Set.indicator_of_mem hy]; exact mul_le_of_le_one_left (hJ.nonneg y) (hg_le1 n y)
    · rw [Set.indicator_of_notMem hy]
      have hlt : smoothHypot y ≤ R n := by linarith [smoothHypot_le_abs_add_one y]
      rw [show g n y = 0 from Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  have hgJ_int : ∀ n, Integrable (fun y ↦ g n y * J y) μ_out := fun n ↦ by
    refine hJ.integrableOn_outer.mono'
      (((hg_cd n).continuous.measurable.mul hJ.measurable).aestronglyMeasurable.restrict) ?_
    rw [ae_restrict_iff' hmeas_out]
    exact Eventually.of_forall fun y _ ↦
      (Real.norm_of_nonneg (mul_nonneg (hg_nn n y) (hJ.nonneg y))).le.trans
        (mul_le_of_le_one_left (hJ.nonneg y) (hg_le1 n y))
  have hgJ_int_le : ∀ n, ∫ y, ‖g n y * J y‖ ∂μ_out ≤ (1 / 2 : ℝ) ^ (n + 1) := fun n ↦ by
    have hmeas_Rn := measurableSet_le_abs (R n - 1)
    have hsub : {z : ℝ | R n - 1 ≤ |z|} ⊆ Sout := fun z (hz : R n - 1 ≤ |z|) ↦ by
      have h3 : 3 ≤ R n := buildLevyRadii_ge_three hJ n; change 1 ≤ |z|; linarith
    calc ∫ y, ‖g n y * J y‖ ∂μ_out
      _ = ∫ y, g n y * J y ∂μ_out := integral_congr_ae (Eventually.of_forall fun y ↦
          Real.norm_of_nonneg (mul_nonneg (hg_nn n y) (hJ.nonneg y)))
      _ ≤ ∫ y, {z : ℝ | R n - 1 ≤ |z|}.indicator J y ∂μ_out :=
          integral_mono (hgJ_int n) (hJ.integrableOn_outer.indicator hmeas_Rn) (hg_le_ind n)
      _ = ∫ y in {z : ℝ | R n - 1 ≤ |z|}, J y := by
          dsimp [μ_out]; rw [setIntegral_indicator hmeas_Rn, Set.inter_eq_right.mpr hsub]
      _ ≤ (1 / 2 : ℝ) ^ (n + 1) := buildLevyRadii_tail_le hJ n
  have hsum_norms : Summable (fun n : ℕ ↦ ∫ y, ‖g n y * J y‖ ∂μ_out) :=
    Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun y ↦ norm_nonneg _) hgJ_int_le
      ((summable_geometric_two.mul_right (1 / 2 : ℝ)).congr fun n ↦ by ring)
  have hψJ_eq : ∀ y, ψ y * J y = ∑' n : ℕ, g n y * J y := fun y ↦ tsum_mul_right.symm
  have hψJ_int : IntegrableOn (fun y ↦ ψ y * J y) Sout volume := by
    change Integrable (fun y ↦ ψ y * J y) μ_out
    refine ⟨(hψ_cd.continuous.measurable.mul hJ.measurable).aestronglyMeasurable.restrict, ?_⟩
    dsimp [HasFiniteIntegral]
    have hlin_eq : ∀ y, (‖ψ y * J y‖ₑ : ℝ≥0∞) = ∑' n : ℕ, ‖g n y * J y‖ₑ := fun y ↦ by
      rw [hψJ_eq y]; obtain ⟨N, hN⟩ := hloc y
      have hy_b := Metric.mem_ball_self (x := y) zero_lt_one
      rw [tsum_eq_sum (s := Finset.range N) fun n hn ↦ by
          rw [(hN y hy_b).1 n (not_lt.mp (Finset.mem_range.not.mp hn)), zero_mul],
        tsum_eq_sum (s := Finset.range N) fun n hn ↦ by
          rw [(hN y hy_b).1 n (not_lt.mp (Finset.mem_range.not.mp hn)), zero_mul, eNorm_zero],
        Real.eNorm_eq_ofReal (Finset.sum_nonneg fun n _ ↦ mul_nonneg (hg_nn n y) (hJ.nonneg y)),
        ENNReal.ofReal_sum_of_nonneg fun n _ ↦ mul_nonneg (hg_nn n y) (hJ.nonneg y)]
      exact Finset.sum_congr rfl fun n _ ↦
        (Real.eNorm_eq_ofReal (mul_nonneg (hg_nn n y) (hJ.nonneg y))).symm
    simp_rw [hlin_eq]
    rw [lintegral_tsum fun n ↦ (hgJ_int n).1.eNorm]
    simp_rw [show ∀ n, (∫⁻ y, ‖g n y * J y‖ₑ ∂μ_out) =
        ENNReal.ofReal (∫ y, ‖g n y * J y‖ ∂μ_out) from
      fun n ↦ (ofReal_integral_norm_eq_lintegral_eNorm (hgJ_int n)).symm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ integral_nonneg fun y ↦ norm_nonneg _) hsum_norms]
    exact ENNReal.ofReal_lt_top
  have hψJ_bound : ∫ y in Sout, ψ y * J y ≤ 1 := by
    change ∫ y, ψ y * J y ∂μ_out ≤ 1
    simp_rw [hψJ_eq]
    rw [← integral_tsum_of_summable_integral_norm hgJ_int hsum_norms]
    have hle_g : ∀ n : ℕ, ∫ y, g n y * J y ∂μ_out ≤ (1 / 2 : ℝ) ^ (n + 1) := fun n ↦
      (integral_mono (hgJ_int n) (hgJ_int n).norm fun y ↦ Real.le_norm_self _).trans (hgJ_int_le n)
    have hsum_r : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
      (summable_geometric_two.mul_right (1 / 2 : ℝ)).congr fun n ↦ by ring
    have hsum_l : Summable (fun n : ℕ ↦ ∫ y, g n y * J y ∂μ_out) :=
      Summable.of_nonneg_of_le
        (fun n ↦ integral_nonneg fun y ↦ mul_nonneg (hg_nn n y) (hJ.nonneg y)) hle_g hsum_r
    calc ∑' n : ℕ, ∫ y, g n y * J y ∂μ_out
      _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) := hsum_l.tsum_le_tsum hle_g hsum_r
      _ = (∑' n : ℕ, (1 / 2 : ℝ) ^ n) * (1 / 2 : ℝ) := by
          rw [← tsum_mul_right]; exact tsum_congr fun n ↦ by ring
      _ = 1 := by rw [tsum_geometric_two]; norm_num
  have hmaj_int : IntegrableOn (fun y ↦ ψ y * J y + J y) Sout volume :=
    hψJ_int.add hJ.integrableOn_outer
  have hout_abs_int : ∀ x, IntegrableOn (fun y ↦ |ψ (x - y) - ψ x| * J y) Sout volume := fun x ↦ by
    refine hmaj_int.mono' ((((hψ_cd.continuous.comp (continuous_const.sub continuous_id)).sub
      continuous_const).abs.measurable.mul hJ.measurable).aestronglyMeasurable.restrict) ?_
    rw [ae_restrict_iff' hmeas_out]
    refine Eventually.of_forall fun y _ ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hJ.nonneg y))]
    exact (mul_le_mul_of_nonneg_right (hψ_inc x y) (hJ.nonneg y)).trans_eq (add_one_mul (ψ y) (J y))
  have hout_abs_bd : ∀ x, ∫ y in Sout, |ψ (x - y) - ψ x| * J y ≤ 1 + ∫ y in Sout, J y := fun x ↦
    (setIntegral_mono_on (hout_abs_int x) hmaj_int hmeas_out fun y _ ↦
      (mul_le_mul_of_nonneg_right (hψ_inc x y) (hJ.nonneg y)).trans_eq
        (add_one_mul (ψ y) (J y))).trans
      ((integral_add hψJ_int hJ.integrableOn_outer).trans_le (add_le_add_left hψJ_bound _))
  let C_J : ℝ := ((M₂ + M₁) / 2) * (∫ y in Set.Icc (-1) 1, y ^ 2 * J y) + (1 + ∫ y in Sout, J y)
  have hin_nn : 0 ≤ ((M₂ + M₁) / 2) * ∫ y in Set.Icc (-1) 1, y ^ 2 * J y :=
    mul_nonneg (div_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _)) (by norm_num))
      (integral_nonneg fun y ↦ mul_nonneg (sq_nonneg y) (hJ.nonneg y))
  have hCJ_nn : 0 ≤ C_J :=
    add_nonneg hin_nn (add_nonneg zero_le_one (integral_nonneg fun y ↦ hJ.nonneg y))
  refine ⟨ψ, hψ_cd, hψ_nn, hψ_even, hψ_coercive, ⟨M₁, M₂ + M₁, hψ_dbounds.1, hψ_dbounds.2⟩,
    hψ_subadd, C_J, hCJ_nn, fun x ↦ ?_, hout_abs_int,
    fun x ↦ (hout_abs_bd x).trans (by dsimp [C_J]; linarith)⟩
  have hin_le := hJ.abs_nonlocalInnerOp_le (r := 1) x zero_lt_one
    (hψ_cd.of_le (by norm_num : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))).contDiffOn fun z _ ↦ hψ_dbounds.2 z
  have hout_le : |nonlocalOuterOp J 1 ψ x| ≤ 1 + ∫ y in Sout, J y := by
    rw [nonlocalOuterOp_def, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans
      ((setIntegral_congr_fun hmeas_out fun y _ ↦ ?_).le.trans (hout_abs_bd x))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ.nonneg y)]
  rw [nonlocalPVOp_def]; exact (abs_add_le _ _).trans (add_le_add hin_le hout_le)

end NonlocalPropagation
