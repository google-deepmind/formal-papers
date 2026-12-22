module

public import PaperLib.Topology.BorsukUlam.SphereCap

/-!
# Low-Dimensional Borsuk–Ulam via Discrete Winding Degree

This module develops discrete principal-argument winding-number obstructions via `Complex.arg`
along uniform partitions of $[0, 2\pi]$, proves the low-dimensional Borsuk–Ulam non-existence
theorems in dimensions $0$, $1$, and $2$ without singular homology or covering-space machinery, and
introduces the `AntipodalSphere.BorsukUlamFor` non-existence predicate together with its
low-dimensional instances and the complementary existence theorem for $m \le n$.

## Main declarations

* `no_antipodal_map_sphere_one_to_zero`, `sphereOneUpperSemicircle`, and
  `no_antipodal_map_sphere_two_to_one`: zero- and one-dimensional Borsuk–Ulam theorems.
* `windingStep`, `windingAngleSum`, `exp_windingAngleSum_mul_I`,
  `no_continuous_family_const_to_halfPeriod_neg`, and
  `no_continuous_family_const_to_quarterPeriod_neg`: discrete `Complex.arg` winding-number theory
  and half-period / quarter-period antipodal loop obstructions.
* `sphereOneToComplex`, `upperHemisphereLoop`, and `no_antipodal_map_sphere_three_to_two`:
  two-dimensional Borsuk–Ulam theorem ($S^2 \not\to_{\mathbb{Z}/2\mathbb{Z}} S^1$).
* `AntipodalSphere.BorsukUlamFor`, `AntipodalSphere.borsukUlamFor_zero`,
  `AntipodalSphere.borsukUlamFor_one`, `AntipodalSphere.borsukUlamFor_two`, and
  `nonempty_equivariantMap_sphere_of_le`: the `AntipodalSphere.BorsukUlamFor` predicate, its
  low-dimensional instances, and non-emptiness of equivariant sphere maps when $m \le n$.
-/

@[expose] public section

section LowDimBorsukUlamAndWindingDegree

open unitInterval

/-- There is no map $S^0 \to S^{-1}$ (`AntipodalSphere 1 → AntipodalSphere 0`) because $S^0$ is
nonempty while $S^{-1}$ is empty. -/
theorem no_antipodal_map_sphere_one_to_zero (f : AntipodalSphere 1 → AntipodalSphere 0) :
    False :=
  isEmptyElim (f (AntipodalSphere.northPole 0))

/-- `sphereOneUpperSemicircle` is the upper-semicircle path `t ↦ (cos(π t), sin(π t))` in
$S^1 = \mathrm{AntipodalSphere}\ 2$ connecting `northPole 1 = (1, 0)` to
`southPole 1 = (-1, 0)`. -/
noncomputable def sphereOneUpperSemicircle (t : I) : AntipodalSphere 2 :=
  ⟨AntipodalSphere.euclideanCons (Real.cos (Real.pi * ↑t))
    (AntipodalSphere.euclideanCons (Real.sin (Real.pi * ↑t)) 0), by
    simp only [AntipodalSphere.mem_sphere_iff_sum_sq, AntipodalSphere.sum_sq_euclideanCons,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero, Real.cos_sq_add_sin_sq]⟩

lemma sphereOneUpperSemicircle_def (t : I) :
    (sphereOneUpperSemicircle t).val =
      AntipodalSphere.euclideanCons (Real.cos (Real.pi * ↑t))
        (AntipodalSphere.euclideanCons (Real.sin (Real.pi * ↑t)) 0) := rfl

/-- Coordinate `0` of `sphereOneUpperSemicircle t` equals `Real.cos (Real.pi * ↑t)`. -/
@[simp, grind =]
lemma sphereOneUpperSemicircle_apply_zero (t : I) :
    (sphereOneUpperSemicircle t).val 0 = Real.cos (Real.pi * ↑t) := rfl

/-- Coordinate `1` of `sphereOneUpperSemicircle t` equals `Real.sin (Real.pi * ↑t)`. -/
@[simp, grind =]
lemma sphereOneUpperSemicircle_apply_one (t : I) :
    (sphereOneUpperSemicircle t).val 1 = Real.sin (Real.pi * ↑t) := rfl

/-- `sphereOneUpperSemicircle` is continuous on `I`. -/
lemma continuous_sphereOneUpperSemicircle : Continuous sphereOneUpperSemicircle := by
  have hθ : Continuous (fun t : I ↦ Real.pi * (t : ℝ)) :=
    continuous_const.mul continuous_subtypeVal
  refine Continuous.subtype_mk ?_ _
  exact AntipodalSphere.continuous_euclideanCons (Real.continuous_cos.comp hθ)
    (AntipodalSphere.continuous_euclideanCons (Real.continuous_sin.comp hθ) continuous_const)

/-- At `t = 0`, `sphereOneUpperSemicircle 0 = northPole 1`. -/
@[simp, grind =]
lemma sphereOneUpperSemicircle_zero :
    sphereOneUpperSemicircle 0 = AntipodalSphere.northPole 1 := by
  ext i
  fin_cases i <;> simp

/-- At `t = 1`, `sphereOneUpperSemicircle 1 = southPole 1`. -/
@[simp, grind =]
lemma sphereOneUpperSemicircle_one :
    sphereOneUpperSemicircle 1 = AntipodalSphere.southPole 1 := by
  ext i
  fin_cases i <;> simp

/-- There is no continuous $\mathbb{Z}/2\mathbb{Z}$-equivariant map $S^1 \to S^0$
(`AntipodalSphere 2 → AntipodalSphere 1`). -/
theorem no_antipodal_map_sphere_two_to_one
    (f : AntipodalSphere 2 → AntipodalSphere 1) (hf_cont : Continuous f)
    (hf_anti : ∀ g : Multiplicative (ZMod 2), ∀ x : AntipodalSphere 2, f (g • x) = g • f x) :
    False := by
  let q : I → Multiplicative (ZMod 2) :=
    fun t ↦ AntipodalSphere.sphereToZMod2Fun (f (sphereOneUpperSemicircle t))
  have hq_cont : Continuous q :=
    AntipodalSphere.continuous_sphereToZMod2Fun.comp
      (hf_cont.comp continuous_sphereOneUpperSemicircle)
  have hconn := isPreconnected_univ.image _ hq_cont.continuousOn
  have heq : q 0 = q 1 := hconn.subsingleton ⟨0, trivial, rfl⟩ ⟨1, trivial, rfl⟩
  have h1 : q 1 = Multiplicative.ofAdd (1 : ZMod 2) * q 0 := by
    change AntipodalSphere.sphereToZMod2Fun (f (sphereOneUpperSemicircle 1)) =
      Multiplicative.ofAdd (1 : ZMod 2) *
        AntipodalSphere.sphereToZMod2Fun (f (sphereOneUpperSemicircle 0))
    rw [sphereOneUpperSemicircle_one, sphereOneUpperSemicircle_zero,
      ← AntipodalSphere.gen_smul_northPole, hf_anti, AntipodalSphere.sphereToZMod2Fun_smul,
      smul_eq_mul]
  exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1)
    (mul_right_cancel ((heq.trans h1).symm.trans (one_mul _).symm))

/-- For any unit complex number `w` (`‖w‖ = 1`), `w * star w = 1`. -/
lemma mul_star_self_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) : w * star w = 1 := by
  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]

/-- If `w : ℂ` has `‖w‖ = 1` and `‖w - 1‖ < 1`, then `0 < w.re`. -/
lemma re_pos_of_norm_eq_one_of_norm_sub_one_lt_one {w : ℂ} (hw : ‖w‖ = 1) (hsub : ‖w - 1‖ < 1) :
    0 < w.re := by
  have h1 : Complex.normSq w = 1 := by simp [Complex.normSq_eq_norm_sq, hw]
  have h2 : Complex.normSq (w - 1) < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (w - 1)]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
    sub_zero] at h1 h2
  nlinarith

/-- If `w : ℂ` has `‖w‖ = 1` and `‖w - 1‖ < 1`, then `w ∈ Complex.slitPlane`. -/
lemma mem_slitPlane_of_norm_eq_one_of_norm_sub_one_lt_one {w : ℂ}
    (hw : ‖w‖ = 1) (hsub : ‖w - 1‖ < 1) : w ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (re_pos_of_norm_eq_one_of_norm_sub_one_lt_one hw hsub))

/-- For any unit complex number `w` (`‖w‖ = 1`), `Complex.exp (Complex.arg w * Complex.I) = w`. -/
lemma exp_arg_mul_I_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) :
    Complex.exp (Complex.arg w * Complex.I) = w := by
  simpa [hw] using Complex.norm_mul_exp_arg_mul_I w

/-- If a continuous real-valued function `ψ : I → ℝ` takes only integer values, then
`ψ 1 = ψ 0`. -/
lemma apply_one_eq_apply_zero_of_forall_exists_int {ψ : I → ℝ} (hψ : Continuous ψ)
    (hint : ∀ t : I, ∃ n : ℤ, ψ t = n) : ψ 1 = ψ 0 := by
  have haux {a b : I} {k l : ℤ} (ha : ψ a = k) (hb : ψ b = l) (hkl : k < l) : False := by
    have hle : (k : ℝ) + 1 ≤ l := by exact_mod_cast Int.add_one_le_iff.mpr hkl
    have hmem : (k : ℝ) + 1 / 2 ∈ Set.Icc (ψ a) (ψ b) := by
      rw [ha, hb]; constructor <;> linarith
    obtain ⟨t, _, ht⟩ := isPreconnected_univ.intermediate_value (Set.mem_univ a) (Set.mem_univ b)
      hψ.continuousOn hmem
    obtain ⟨n, hn⟩ := hint t
    have heq : ((2 * n : ℤ) : ℝ) = ((2 * k + 1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_injective heq
    omega
  obtain ⟨n₀, hn₀⟩ := hint 0
  obtain ⟨n₁, hn₁⟩ := hint 1
  rcases lt_trichotomy n₀ n₁ with hlt | rfl | hgt
  · exact (haux hn₀ hn₁ hlt).elim
  · exact hn₁.trans hn₀.symm
  · exact (haux hn₁ hn₀ hgt).elim

/-- If a continuous function `Φ : I → ℝ` satisfies `Complex.exp (Φ t * Complex.I) = 1` for all
`t : I`, then `Φ 1 = Φ 0`. -/
lemma apply_one_eq_apply_zero_of_exp_mul_I_eq_one {Φ : I → ℝ} (hΦ_cont : Continuous Φ)
    (hΦ_exp : ∀ t : I, Complex.exp (Φ t * Complex.I) = 1) : Φ 1 = Φ 0 := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hdiv : Φ 1 / (2 * Real.pi) = Φ 0 / (2 * Real.pi) := by
    refine apply_one_eq_apply_zero_of_forall_exists_int (hΦ_cont.div_const (2 * Real.pi)) ?_
    intro t
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (hΦ_exp t)
    refine ⟨n, ?_⟩
    have him : Φ t = (n : ℝ) * (2 * Real.pi) := by
      have h := congrArg Complex.im hn
      simpa [mul_assoc] using h
    rw [him, mul_div_cancel_right₀ _ hpi]
  exact (div_left_inj₀ hpi).mp hdiv

/-- `windingStep z hN t k` is the discrete step ratio
$w(t, k) = z(t, (k+1)\pi/N) \cdot \overline{z(t, k\pi/N)}$ along a partition of step size
$\pi / N$ for positive $N$. -/
noncomputable def windingStep (z : I → ℝ → ℂ) {N : ℕ} (hN : 0 < N) (t : I) (k : ℕ) : ℂ :=
  let uN : ℝˣ := Units.mk0 (N : ℝ) (Nat.cast_ne_zero.mpr hN.ne')
  z t (((k + 1 : ℕ) : ℝ) * Real.pi / (uN : ℝ)) *
    star (z t ((k : ℝ) * Real.pi / (uN : ℝ)))

/-- Explicit formula for `windingStep z hN t k`. -/
lemma windingStep_eq (z : I → ℝ → ℂ) {N : ℕ} (hN : 0 < N) (t : I) (k : ℕ) :
    windingStep z hN t k =
      z t (((k + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) * star (z t ((k : ℝ) * Real.pi / (N : ℝ))) :=
  rfl

/-- `windingAngleSum z hN m t` is the cumulative discrete angle sum
$\Phi_m(t) = \sum_{k < m} \arg(w(t, k))$ for positive $N$. -/
noncomputable def windingAngleSum (z : I → ℝ → ℂ) {N : ℕ} (hN : 0 < N) (m : ℕ) (t : I) : ℝ :=
  ∑ k ∈ Finset.range m, Complex.arg (windingStep z hN t k)

lemma windingAngleSum_def (z : I → ℝ → ℂ) {N : ℕ} (hN : 0 < N) (m : ℕ) (t : I) :
    windingAngleSum z hN m t = ∑ k ∈ Finset.range m, Complex.arg (windingStep z hN t k) := rfl

/-- At `m = 0`, `windingAngleSum z hN 0 t = 0`. -/
@[simp, grind =]
lemma windingAngleSum_zero (z : I → ℝ → ℂ) {N : ℕ} (hN : 0 < N) (t : I) :
    windingAngleSum z hN 0 t = 0 := by simp [windingAngleSum]

/-- Stepping `m` by `1` appends `Complex.arg (windingStep z hN t m)` to `windingAngleSum`. -/
lemma windingAngleSum_succ (z : I → ℝ → ℂ) {N : ℕ} (hN : 0 < N) (m : ℕ) (t : I) :
    windingAngleSum z hN (m + 1) t =
      windingAngleSum z hN m t + Complex.arg (windingStep z hN t m) :=
  Finset.sum_range_succ _ m

/-- Every `windingStep z hN t k` has unit norm when `z` takes values on the unit circle. -/
lemma norm_windingStep {z : I → ℝ → ℂ} (hz_norm : ∀ t s, ‖z t s‖ = 1)
    {N : ℕ} (hN : 0 < N) (t : I) (k : ℕ) : ‖windingStep z hN t k‖ = 1 := by
  simp [windingStep_eq, hz_norm]

/-- Whenever `z` takes values on the unit circle and `0 < N`, `‖windingStep z hN t k - 1‖` equals
the chordal step distance `‖z t s_{k+1} - z t s_k‖`. -/
lemma norm_windingStep_sub_one {z : I → ℝ → ℂ} (hz_norm : ∀ t s, ‖z t s‖ = 1)
    {N : ℕ} (hN : 0 < N) (t : I) (k : ℕ) :
    ‖windingStep z hN t k - 1‖ =
      ‖z t (((k + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) - z t ((k : ℝ) * Real.pi / (N : ℝ))‖ := by
  have h1 : (1 : ℂ) =
      z t ((k : ℝ) * Real.pi / (N : ℝ)) * star (z t ((k : ℝ) * Real.pi / (N : ℝ))) :=
    (mul_star_self_of_norm_eq_one (hz_norm t _)).symm
  calc
    ‖windingStep z hN t k - 1‖ =
        ‖(z t (((k + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) - z t ((k : ℝ) * Real.pi / (N : ℝ))) *
          star (z t ((k : ℝ) * Real.pi / (N : ℝ)))‖ := by
      rw [windingStep_eq, sub_mul, ← h1]
    _ = ‖z t (((k + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) - z t ((k : ℝ) * Real.pi / (N : ℝ))‖ := by
      rw [norm_mul, norm_star, hz_norm, mul_one]

/-- Whenever `z` takes values on the unit circle and `0 < N`,
$\exp(\Phi_m(t) i) = z(t, m\pi / N) \cdot \overline{z(t, 0)}$ for all $m \in \mathbb{N}$. -/
lemma exp_windingAngleSum_mul_I {z : I → ℝ → ℂ} (hz_norm : ∀ t s, ‖z t s‖ = 1)
    {N : ℕ} (hN : 0 < N) (t : I) :
    ∀ m : ℕ,
      Complex.exp ((windingAngleSum z hN m t : ℂ) * Complex.I) =
        z t ((m : ℝ) * Real.pi / (N : ℝ)) * star (z t 0)
  | 0 => by simpa using (mul_star_self_of_norm_eq_one (hz_norm t 0)).symm
  | m + 1 => by
    rw [windingAngleSum_succ, Complex.ofReal_add, add_mul, Complex.exp_add,
      exp_windingAngleSum_mul_I hz_norm hN t m,
      exp_arg_mul_I_of_norm_eq_one (norm_windingStep hz_norm hN t m), windingStep_eq]
    calc
      z t ((m : ℝ) * Real.pi / (N : ℝ)) * star (z t 0) *
          (z t (((m + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) *
            star (z t ((m : ℝ) * Real.pi / (N : ℝ))))
        = z t (((m + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) *
            (z t ((m : ℝ) * Real.pi / (N : ℝ)) *
              star (z t ((m : ℝ) * Real.pi / (N : ℝ)))) * star (z t 0) := by ring
      _ = z t (((m + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) * star (z t 0) := by
        rw [mul_star_self_of_norm_eq_one (hz_norm t _), mul_one]

/-- `windingAngleSum z hN m` is continuous when every step ratio for `k < m` lies at distance
`< 1` from `1`. -/
lemma continuous_windingAngleSum {z : I → ℝ → ℂ} (hz_cont : Continuous (Function.uncurry z))
    (hz_norm : ∀ t s, ‖z t s‖ = 1) {N m : ℕ} (hN : 0 < N)
    (hstep : ∀ t : I, ∀ k < m, ‖windingStep z hN t k - 1‖ < 1) :
    Continuous (windingAngleSum z hN m) := by
  refine continuous_finsetSum _ fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hw_cont : Continuous (fun t : I ↦ windingStep z hN t k) :=
    (hz_cont.comp (continuous_id.prodMk continuous_const)).mul
      (continuous_star.comp (hz_cont.comp (continuous_id.prodMk continuous_const)))
  rw [continuous_iff_continuousAt]
  intro t₀
  have hslit : windingStep z hN t₀ k ∈ Complex.slitPlane :=
    mem_slitPlane_of_norm_eq_one_of_norm_sub_one_lt_one
      (norm_windingStep hz_norm hN t₀ k) (hstep t₀ k hk)
  exact ContinuousAt.comp (f := fun t ↦ windingStep z hN t k)
    (Complex.continuousAt_arg hslit) hw_cont.continuousAt

/-- By compactness of `I × [0, 2π]` and uniform continuity, there exists a positive integer `N`
such that all step ratios at mesh `2 * N` over `[0, 2π]` have distance `< 1` from `1`. -/
lemma exists_nat_norm_windingStep_sub_one_lt_one {z : I → ℝ → ℂ}
    (hz_cont : Continuous (Function.uncurry z)) (hz_norm : ∀ t s, ‖z t s‖ = 1) :
    ∃ (N : ℕ) (hN : 0 < N),
      ∀ t : I, ∀ k < 4 * N, ‖windingStep z (Nat.mul_pos zero_lt_two hN) t k - 1‖ < 1 := by
  let K : Set (I × ℝ) := Set.univ ×ˢ Set.Icc 0 (2 * Real.pi)
  have hK : IsCompact K := isCompact_univ.prod isCompact_Icc
  have huc : UniformContinuousOn (Function.uncurry z) K :=
    hK.uniformContinuousOn_of_continuous hz_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc 1 zero_lt_one
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (Real.pi / δ)
  let N := max n₀ 1
  have hN1 : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_right n₀ 1)
  have hN_pos : (0 : ℝ) < (2 * N : ℝ) := by positivity
  refine ⟨N, hN1, fun t k hk ↦ ?_⟩
  rw [norm_windingStep_sub_one hz_norm (Nat.mul_pos zero_lt_two hN1), ← dist_eq_norm]
  push_cast
  have hs₁ : ((k : ℝ) + 1) * Real.pi / (2 * (N : ℝ)) ∈ Set.Icc 0 (2 * Real.pi) := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hN_pos]
    have hle : (k : ℝ) + 1 ≤ 4 * (N : ℝ) := by exact_mod_cast hk
    nlinarith [Real.pi_pos]
  have hs₀ : (k : ℝ) * Real.pi / (2 * (N : ℝ)) ∈ Set.Icc 0 (2 * Real.pi) := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hN_pos]
    have hle : (k : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast le_of_lt hk
    nlinarith [Real.pi_pos]
  refine hδ (t, ((k : ℝ) + 1) * Real.pi / (2 * (N : ℝ))) ⟨trivial, hs₁⟩
    (t, (k : ℝ) * Real.pi / (2 * (N : ℝ))) ⟨trivial, hs₀⟩ ?_
  rw [Prod.dist_eq, dist_self, max_eq_right_iff.mpr dist_nonneg, Real.dist_eq]
  have hsub : ((k : ℝ) + 1) * Real.pi / (2 * (N : ℝ)) - (k : ℝ) * Real.pi / (2 * (N : ℝ)) =
      Real.pi / (2 * (N : ℝ)) := by ring
  rw [hsub, abs_of_pos (by positivity), div_lt_iff₀ hN_pos]
  have hn₀_lt : Real.pi < (n₀ : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hn₀
  have hn₀_le : (n₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left n₀ 1
  nlinarith

/-- `windingAngleSum z hN (m₁ + m₂) t` splits into `windingAngleSum z hN m₁ t` plus the shifted sum
over `k < m₂`. -/
lemma windingAngleSum_add (z : I → ℝ → ℂ) {N : ℕ} (hN : 0 < N) (m₁ m₂ : ℕ) (t : I) :
    windingAngleSum z hN (m₁ + m₂) t =
      windingAngleSum z hN m₁ t +
        ∑ k ∈ Finset.range m₂, Complex.arg (windingStep z hN t (m₁ + k)) :=
  Finset.sum_range_add _ m₁ m₂

/-- If `windingStep z hN t` is periodic with period `M`, then
`windingAngleSum z hN (2 * M) t = 2 * windingAngleSum z hN M t`. -/
lemma windingAngleSum_two_mul_of_shift {z : I → ℝ → ℂ} {N M : ℕ} (hN : 0 < N) {t : I}
    (hshift : ∀ k : ℕ, windingStep z hN t (M + k) = windingStep z hN t k) :
    windingAngleSum z hN (2 * M) t = 2 * windingAngleSum z hN M t := by
  rw [two_mul M, windingAngleSum_add]
  have hsum2 : (∑ k ∈ Finset.range M, Complex.arg (windingStep z hN t (M + k))) =
      windingAngleSum z hN M t :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hshift k]
  rw [hsum2, ← two_mul]

/-- For any continuous unit-circle family `z : I → ℝ → ℂ` with `z t (2π) = z t 0` and
`z 0 s = z 0 0`, if all step ratios up to `2 * N` lie within distance `< 1` of `1`, then
`windingAngleSum z hN_pos (2 * N) 1 = 0`. -/
lemma windingAngleSum_two_mul_eq_zero {z : I → ℝ → ℂ} {N : ℕ} (hN_pos : 0 < N)
    (hz_cont : Continuous (Function.uncurry z)) (hz_norm : ∀ t s, ‖z t s‖ = 1)
    (hz_period : ∀ t, z t (2 * Real.pi) = z t 0) (hz_zero : ∀ s, z 0 s = z 0 0)
    (hstep : ∀ t : I, ∀ k < 2 * N, ‖windingStep z hN_pos t k - 1‖ < 1) :
    windingAngleSum z hN_pos (2 * N) 1 = 0 := by
  have hN_ne : (N : ℝ) ≠ 0 := by positivity
  have hΦ_cont : Continuous (windingAngleSum z hN_pos (2 * N)) :=
    continuous_windingAngleSum hz_cont hz_norm hN_pos hstep
  have hΦ_exp : ∀ t : I, Complex.exp (windingAngleSum z hN_pos (2 * N) t * Complex.I) = 1 := by
    intro t
    rw [exp_windingAngleSum_mul_I hz_norm hN_pos t (2 * N)]
    have h2pi : ((2 * N : ℕ) : ℝ) * Real.pi / (N : ℝ) = 2 * Real.pi := by
      push_cast; field_simp
    rw [h2pi, hz_period t, mul_star_self_of_norm_eq_one (hz_norm t 0)]
  have hΦ0 : windingAngleSum z hN_pos (2 * N) 0 = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hw0 : windingStep z hN_pos 0 k = 1 := by
      rw [windingStep_eq, hz_zero (((k + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)),
        hz_zero ((k : ℝ) * Real.pi / (N : ℝ)), mul_star_self_of_norm_eq_one (hz_norm 0 0)]
    rw [hw0, Complex.arg_one]
  exact (apply_one_eq_apply_zero_of_exp_mul_I_eq_one hΦ_cont hΦ_exp).trans hΦ0

private lemma windingStep_add_eq_of_neg_shift {z : I → ℝ → ℂ} {N M : ℕ} (hN : 0 < N)
    (hz_shift : ∀ s, z 1 (s + (M : ℝ) * Real.pi / (N : ℝ)) = -z 1 s) (k : ℕ) :
    windingStep z hN 1 (M + k) = windingStep z hN 1 k := by
  rw [windingStep_eq, windingStep_eq]
  have hs1 : ((M + k + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) =
      ((k + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) + (M : ℝ) * Real.pi / (N : ℝ) := by
    push_cast; ring
  have hs0 : ((M + k : ℕ) : ℝ) * Real.pi / (N : ℝ) =
      (k : ℝ) * Real.pi / (N : ℝ) + (M : ℝ) * Real.pi / (N : ℝ) := by
    push_cast; ring
  rw [hs1, hs0, hz_shift, hz_shift, star_neg, neg_mul_neg]

private lemma false_of_windingAngleSum_eq_zero_of_neg_shift
    {z : I → ℝ → ℂ} (hz_norm : ∀ t s, ‖z t s‖ = 1) {N M : ℕ} (hN : 0 < N)
    (hΦM : windingAngleSum z hN M 1 = 0)
    (hneg : z 1 ((M : ℝ) * Real.pi / (N : ℝ)) = -z 1 0) : False := by
  have hexp := exp_windingAngleSum_mul_I hz_norm hN 1 M
  rw [hΦM, Complex.ofReal_zero, zero_mul, Complex.exp_zero, hneg, neg_mul,
    mul_star_self_of_norm_eq_one (hz_norm 1 0)] at hexp
  have hre : (1 : ℝ) = -1 := by simpa using congrArg Complex.re hexp
  linarith

/-- There is no continuous family `z : I → ℝ → ℂ` on the unit circle satisfying
`z t (2π) = z t 0` for all `t`, `z 0 s = z 0 0` for all `s`, and `z 1 (s + π) = -z 1 s` for
all `s`. -/
theorem no_continuous_family_const_to_halfPeriod_neg (z : I → ℝ → ℂ)
    (hz_cont : Continuous (Function.uncurry z)) (hz_norm : ∀ t s, ‖z t s‖ = 1)
    (hz_period : ∀ t, z t (2 * Real.pi) = z t 0) (hz_zero : ∀ s, z 0 s = z 0 0)
    (hz_half : ∀ s, z 1 (s + Real.pi) = -z 1 s) : False := by
  obtain ⟨N₀, hN₀, hstep₀⟩ := exists_nat_norm_windingStep_sub_one_lt_one hz_cont hz_norm
  let N := 2 * N₀
  have hN_pos : 0 < N := Nat.mul_pos zero_lt_two hN₀
  have hpi : (N : ℝ) * Real.pi / (N : ℝ) = Real.pi := mul_div_cancel_left₀ Real.pi (by positivity)
  have hΦ1 : windingAngleSum z hN_pos (2 * N) 1 = 0 :=
    windingAngleSum_two_mul_eq_zero hN_pos hz_cont hz_norm hz_period hz_zero
      (fun t k hk ↦ hstep₀ t k (by omega))
  have hdouble := windingAngleSum_two_mul_of_shift hN_pos
    (windingStep_add_eq_of_neg_shift hN_pos (M := N) (by simpa [hpi] using hz_half))
  exact false_of_windingAngleSum_eq_zero_of_neg_shift hz_norm hN_pos (by linarith)
    (by simpa [hpi] using hz_half 0)

/-- There is no continuous family `z : I → ℝ → ℂ` on the unit circle satisfying
`z t (2π) = z t 0` for all `t`, `z 0 s = z 0 0` for all `s`, and `z 1 (s + π / 2) = -z 1 s`
for all `s`. -/
theorem no_continuous_family_const_to_quarterPeriod_neg (z : I → ℝ → ℂ)
    (hz_cont : Continuous (Function.uncurry z)) (hz_norm : ∀ t s, ‖z t s‖ = 1)
    (hz_period : ∀ t, z t (2 * Real.pi) = z t 0) (hz_zero : ∀ s, z 0 s = z 0 0)
    (hz_quarter : ∀ s, z 1 (s + Real.pi / 2) = -z 1 s) : False := by
  obtain ⟨N₀, hN₀, hstep₀⟩ := exists_nat_norm_windingStep_sub_one_lt_one hz_cont hz_norm
  let N := 2 * N₀
  have hN₀_ne : (N₀ : ℝ) ≠ 0 := by positivity
  have hN_pos : 0 < N := Nat.mul_pos zero_lt_two hN₀
  have hpi2 : (N₀ : ℝ) * Real.pi / (N : ℝ) = Real.pi / 2 := by
    dsimp [N]; push_cast; field_simp
  have hΦ1 : windingAngleSum z hN_pos (2 * N) 1 = 0 :=
    windingAngleSum_two_mul_eq_zero hN_pos hz_cont hz_norm hz_period hz_zero
      (fun t k hk ↦ hstep₀ t k (by omega))
  have hw_shift := windingStep_add_eq_of_neg_shift hN_pos (M := N₀)
    (by simpa [hpi2] using hz_quarter)
  have hdouble0 := windingAngleSum_two_mul_of_shift hN_pos hw_shift
  have hdouble1 : windingAngleSum z hN_pos (2 * N) 1 = 2 * windingAngleSum z hN_pos N 1 :=
    windingAngleSum_two_mul_of_shift hN_pos fun k ↦ by
      rw [show N + k = N₀ + (N₀ + k) by omega, hw_shift, hw_shift]
  exact false_of_windingAngleSum_eq_zero_of_neg_shift hz_norm hN_pos (by linarith)
    (by simpa [hpi2] using hz_quarter 0)

/-- `sphereOneToComplex` is the isometric map `AntipodalSphere 2 → ℂ` sending `y ∈ S¹ ⊂ ℝ²` to
`⟨y.1 0, y.1 1⟩`. -/
def sphereOneToComplex (y : AntipodalSphere 2) : ℂ :=
  ⟨y.val 0, y.val 1⟩

lemma sphereOneToComplex_def (y : AntipodalSphere 2) :
    sphereOneToComplex y = ⟨y.val 0, y.val 1⟩ := rfl

/-- The real part of `sphereOneToComplex y` equals coordinate `0` of `y`. -/
@[simp, grind =]
lemma sphereOneToComplex_re (y : AntipodalSphere 2) : (sphereOneToComplex y).re = y.val 0 := rfl

/-- The imaginary part of `sphereOneToComplex y` equals coordinate `1` of `y`. -/
@[simp, grind =]
lemma sphereOneToComplex_im (y : AntipodalSphere 2) : (sphereOneToComplex y).im = y.val 1 := rfl

/-- `Complex.normSq (sphereOneToComplex y) = 1` for every `y : AntipodalSphere 2`. -/
@[simp, grind =]
lemma normSq_sphereOneToComplex (y : AntipodalSphere 2) :
    Complex.normSq (sphereOneToComplex y) = 1 := by
  have h := AntipodalSphere.sum_sq_val y
  rw [Fin.sum_univ_two] at h
  simpa [Complex.normSq_apply, sq] using h

/-- `‖sphereOneToComplex y‖ = 1` for every `y : AntipodalSphere 2`. -/
@[simp, grind =]
lemma norm_sphereOneToComplex (y : AntipodalSphere 2) : ‖sphereOneToComplex y‖ = 1 := by
  have h := normSq_sphereOneToComplex y
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (sphereOneToComplex y)]

/-- `sphereOneToComplex` is continuous. -/
lemma continuous_sphereOneToComplex : Continuous sphereOneToComplex :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (((EuclideanSpace.proj 0).continuous.comp AntipodalSphere.continuous_val).prodMk
      ((EuclideanSpace.proj 1).continuous.comp AntipodalSphere.continuous_val))

/-- `sphereOneToComplex` intertwines the generator `Multiplicative.ofAdd 1` with negation on `ℂ`. -/
@[simp, grind =]
lemma sphereOneToComplex_gen_smul (y : AntipodalSphere 2) :
    sphereOneToComplex (Multiplicative.ofAdd (1 : ZMod 2) • y) = -sphereOneToComplex y := by
  apply Complex.ext <;> simp

/-- `upperHemisphereLoop` is the upper-hemisphere loop parameterization
`I → ℝ → AntipodalSphere 3` sending `(t, s)` to
`![cos(t π / 2), sin(t π / 2) cos s, sin(t π / 2) sin s] ∈ S² ⊂ ℝ³`. -/
noncomputable def upperHemisphereLoop (t : I) (s : ℝ) : AntipodalSphere 3 :=
  ⟨AntipodalSphere.euclideanCons (Real.cos (↑t * (Real.pi / 2)))
    (AntipodalSphere.euclideanCons (Real.sin (↑t * (Real.pi / 2)) * Real.cos s)
      (AntipodalSphere.euclideanCons (Real.sin (↑t * (Real.pi / 2)) * Real.sin s) 0)), by
    simp only [AntipodalSphere.mem_sphere_iff_sum_sq, AntipodalSphere.sum_sq_euclideanCons,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    linear_combination Real.sin (↑t * (Real.pi / 2)) ^ 2 * Real.cos_sq_add_sin_sq s +
      Real.cos_sq_add_sin_sq (↑t * (Real.pi / 2))⟩

lemma upperHemisphereLoop_def (t : I) (s : ℝ) :
    (upperHemisphereLoop t s).val =
      AntipodalSphere.euclideanCons (Real.cos (↑t * (Real.pi / 2)))
        (AntipodalSphere.euclideanCons (Real.sin (↑t * (Real.pi / 2)) * Real.cos s)
          (AntipodalSphere.euclideanCons (Real.sin (↑t * (Real.pi / 2)) * Real.sin s) 0)) := rfl

/-- Coordinate `0` of `upperHemisphereLoop t s` equals `Real.cos (↑t * (Real.pi / 2))`. -/
@[simp, grind =]
lemma upperHemisphereLoop_apply_zero (t : I) (s : ℝ) :
    (upperHemisphereLoop t s).val 0 = Real.cos (↑t * (Real.pi / 2)) := rfl

/-- Coordinate `1` of `upperHemisphereLoop t s` equals
`Real.sin (↑t * (Real.pi / 2)) * Real.cos s`. -/
@[simp, grind =]
lemma upperHemisphereLoop_apply_one (t : I) (s : ℝ) :
    (upperHemisphereLoop t s).val 1 = Real.sin (↑t * (Real.pi / 2)) * Real.cos s := rfl

/-- Coordinate `2` of `upperHemisphereLoop t s` equals
`Real.sin (↑t * (Real.pi / 2)) * Real.sin s`. -/
@[simp, grind =]
lemma upperHemisphereLoop_apply_two (t : I) (s : ℝ) :
    (upperHemisphereLoop t s).val 2 = Real.sin (↑t * (Real.pi / 2)) * Real.sin s := rfl

/-- `Function.uncurry upperHemisphereLoop` is continuous on `I × ℝ`. -/
lemma continuous_upperHemisphereLoop : Continuous (Function.uncurry upperHemisphereLoop) := by
  have hθ : Continuous (fun p : I × ℝ ↦ (p.1 : ℝ) * (Real.pi / 2)) :=
    (continuous_subtypeVal.comp continuous_fst).mul continuous_const
  have hsin : Continuous (fun p : I × ℝ ↦ Real.sin ((p.1 : ℝ) * (Real.pi / 2))) :=
    Real.continuous_sin.comp hθ
  refine Continuous.subtype_mk ?_ _
  exact AntipodalSphere.continuous_euclideanCons (Real.continuous_cos.comp hθ)
    (AntipodalSphere.continuous_euclideanCons (hsin.mul (Real.continuous_cos.comp continuous_snd))
      (AntipodalSphere.continuous_euclideanCons
        (hsin.mul (Real.continuous_sin.comp continuous_snd)) continuous_const))

/-- At `t = 0`, `upperHemisphereLoop 0 s = northPole 2` for every `s : ℝ`. -/
@[simp, grind =]
lemma upperHemisphereLoop_zero (s : ℝ) :
    upperHemisphereLoop 0 s = AntipodalSphere.northPole 2 := by
  ext i
  fin_cases i <;> simp

/-- `upperHemisphereLoop t` is periodic with period `2 * Real.pi`. -/
@[simp, grind =]
lemma upperHemisphereLoop_add_two_pi (t : I) (s : ℝ) :
    upperHemisphereLoop t (s + 2 * Real.pi) = upperHemisphereLoop t s := by
  ext i
  fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- At the equator `t = 1`, shifting `s` by `π` applies the antipodal action on
`AntipodalSphere 3`. -/
lemma upperHemisphereLoop_one_add_pi (s : ℝ) :
    upperHemisphereLoop 1 (s + Real.pi) =
      Multiplicative.ofAdd (1 : ZMod 2) • upperHemisphereLoop 1 s := by
  ext i
  fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]

/-- There is no continuous $\mathbb{Z}/2\mathbb{Z}$-equivariant map $S^2 \to S^1$
(`AntipodalSphere 3 → AntipodalSphere 2`). -/
theorem no_antipodal_map_sphere_three_to_two
    (f : AntipodalSphere 3 → AntipodalSphere 2) (hf_cont : Continuous f)
    (hf_anti : ∀ g : Multiplicative (ZMod 2), ∀ x : AntipodalSphere 3, f (g • x) = g • f x) :
    False := by
  let z : I → ℝ → ℂ := fun t s ↦ sphereOneToComplex (f (upperHemisphereLoop t s))
  have hz_cont : Continuous (Function.uncurry z) :=
    continuous_sphereOneToComplex.comp (hf_cont.comp continuous_upperHemisphereLoop)
  have hz_norm : ∀ t s, ‖z t s‖ = 1 :=
    fun t s ↦ norm_sphereOneToComplex (f (upperHemisphereLoop t s))
  have hz_period : ∀ t, z t (2 * Real.pi) = z t 0 := fun t ↦ by
    simpa [z] using congrArg (fun x ↦ sphereOneToComplex (f x)) (upperHemisphereLoop_add_two_pi t 0)
  have hz_zero : ∀ s, z 0 s = z 0 0 := fun s ↦ by simp [z]
  have hz_half : ∀ s, z 1 (s + Real.pi) = -z 1 s := fun s ↦ by
    dsimp [z]
    rw [upperHemisphereLoop_one_add_pi, hf_anti, sphereOneToComplex_gen_smul]
  exact no_continuous_family_const_to_halfPeriod_neg z hz_cont hz_norm hz_period hz_zero hz_half

namespace AntipodalSphere

/-- `BorsukUlamFor n` holds when there is no $\mathbb{Z}/2\mathbb{Z}$-equivariant continuous map
$S^n \to S^{n-1}$ (`AntipodalSphere (n + 1) → AntipodalSphere n`). -/
def BorsukUlamFor (n : ℕ) : Prop :=
  IsEmpty (EquivariantMap (Multiplicative (ZMod 2)) (AntipodalSphere (n + 1)) (AntipodalSphere n))

/-- The predicate `BorsukUlamFor n` holds if and only if there is no
$\mathbb{Z}/2\mathbb{Z}$-equivariant continuous map from `AntipodalSphere (n + 1)` to
`AntipodalSphere n`. -/
@[simp, grind =]
lemma borsukUlamFor_iff (n : ℕ) :
    BorsukUlamFor n ↔
      IsEmpty (EquivariantMap (Multiplicative (ZMod 2))
        (AntipodalSphere (n + 1)) (AntipodalSphere n)) := Iff.rfl

/-- There is no $\mathbb{Z}/2\mathbb{Z}$-equivariant continuous map $S^0 \to S^{-1}$
(`BorsukUlamFor 0`). -/
theorem borsukUlamFor_zero : BorsukUlamFor 0 :=
  ⟨fun f ↦ no_antipodal_map_sphere_one_to_zero f⟩

/-- There is no $\mathbb{Z}/2\mathbb{Z}$-equivariant continuous map $S^1 \to S^0$
(`BorsukUlamFor 1`). -/
theorem borsukUlamFor_one : BorsukUlamFor 1 :=
  ⟨fun f ↦ no_antipodal_map_sphere_two_to_one f f.continuous f.map_smul⟩

/-- There is no $\mathbb{Z}/2\mathbb{Z}$-equivariant continuous map $S^2 \to S^1$
(`BorsukUlamFor 2`). -/
theorem borsukUlamFor_two : BorsukUlamFor 2 :=
  ⟨fun f ↦ no_antipodal_map_sphere_three_to_two f f.continuous f.map_smul⟩

end AntipodalSphere

/-- Whenever `m ≤ n`, the equatorial $\mathbb{Z}/2\mathbb{Z}$-equivariant inclusion
`AntipodalSphere.castLe` witnesses that
`EquivariantMap (Multiplicative (ZMod 2)) (AntipodalSphere m) (AntipodalSphere n)` is nonempty. -/
theorem nonempty_equivariantMap_sphere_of_le {m n : ℕ} (h : m ≤ n) :
    Nonempty (EquivariantMap (Multiplicative (ZMod 2)) (AntipodalSphere m) (AntipodalSphere n)) :=
  ⟨AntipodalSphere.castLe h⟩

end LowDimBorsukUlamAndWindingDegree
