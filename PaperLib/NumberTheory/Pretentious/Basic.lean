module

public import PaperLib.NumberTheory.ArithmeticFunction.CompletelyMultiplicative

import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.Real.Sqrt

/-!
# Granville–Soundararajan Pretentious Distance and Multiplicative Twists

Foundational infrastructure for pretentious analytic number theory on `ArithmeticFunction ℂ`:
* Archimedean twists `Pretentious.archTwist` ($n \mapsto n^{it}$) and Dirichlet twists
  `Pretentious.dirichletTwist` ($n \mapsto \chi(n) n^{it}$) as completely multiplicative arithmetic
  functions, with norm identities and coprime level-change agreement.
* The finite prime range `Pretentious.primesInRange`, pretentious distances
  `Pretentious.distanceSqOn`, `Pretentious.distanceOn`, `Pretentious.distanceSq`,
  `Pretentious.distance`, and the pretentiousness predicate `Pretentious.IsPretentious`, with
  symmetry, monotonicity, range splitting, boundedness characterizations, and uniform tail decay.
* Pointwise and finite-range Granville–Soundararajan triangle and multiplicative inequalities,
  level-change bounds for Dirichlet twists, norm divergence for pretentious functions, and the
  logarithmic two-point correlation sum `Pretentious.logCorrelationSum` on `ArithmeticFunction ℂ`.

## Main declarations

* `Pretentious.archTwist`, `Pretentious.isCompletelyMultiplicative_archTwist`,
  `Pretentious.dirichletTwist`, `Pretentious.isCompletelyMultiplicative_dirichletTwist`,
  `Pretentious.dirichletTwist_changeLevel_eq_of_coprime`,
  `Pretentious.dirichletTwist_primitiveCharacter_eq_of_coprime`.
* `Pretentious.primesInRange`, `Pretentious.distanceSqOn`, `Pretentious.distanceOn`,
  `Pretentious.distanceSq`, `Pretentious.distance`, `Pretentious.IsPretentious`,
  `Pretentious.distanceSqOn_split`, `Pretentious.isPretentious_iff_bddAbove_distanceSq`,
  `Pretentious.isPretentious_iff_bddAbove_distance`,
  `Pretentious.tendsto_distanceOn_zero_of_isPretentious`.
* `Pretentious.sqrt_one_sub_re_mul_conj_le`, `Pretentious.distanceOn_triangle`,
  `Pretentious.distance_triangle`, `Pretentious.isPretentious_trans`,
  `Pretentious.sqrt_one_sub_re_mul_le`, `Pretentious.distanceOn_mul_le`,
  `Pretentious.distanceOn_one_mul_le`, `Pretentious.distanceOn_one_pow_le`,
  `Pretentious.distance_one_pow_le`.
* `Pretentious.distanceSqOn_dirichletTwist_changeLevel_sub_le`,
  `Pretentious.distanceSqOn_dirichletTwist_primitiveCharacter_le`,
  `Pretentious.isPretentious_dirichletTwist_primitiveCharacter_iff`,
  `Pretentious.not_summable_norm_of_isPretentious`,
  `Pretentious.exists_sum_Icc_norm_ge_of_isPretentious`.
* `Pretentious.logCorrelationSum`, `Pretentious.logCorrelationSum_def`,
  `Pretentious.logCorrelationSum_of_lt_one`, `Pretentious.norm_logCorrelationSum_le`,
  `Pretentious.isPretentious_one_one`, `Pretentious.not_isPretentious_one_neg_one`.

## References

* Pierre-Alexandre Bazin, Ihor Pylaiev, Fred Tyrrell, *Bounded Exponential Sums with
  Multiplicative Coefficients*, arXiv:2506.12845 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Pretentious

/-! ### Archimedean and Dirichlet twists -/

section Twists

/-- The Archimedean twist $n \mapsto n^{it}$ ($n \ge 1$) as an `ArithmeticFunction ℂ`, vanishing
at `0`. -/
noncomputable def archTwist (t : ℝ) : ArithmeticFunction ℂ where
  toFun n := if n = 0 then 0 else (n : ℂ) ^ (Complex.I * t)
  map_zero' := ite_eq_left rfl

theorem archTwist_def (t : ℝ) (n : ℕ) :
    archTwist t n = if n = 0 then 0 else (n : ℂ) ^ (Complex.I * t) := rfl

@[simp]
theorem archTwist_apply_of_ne_zero (t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    archTwist t n = (n : ℂ) ^ (Complex.I * t) := ite_eq_right hn

theorem archTwist_zero (t : ℝ) : archTwist t 0 = 0 := rfl

/-- `Pretentious.archTwist t` maps `1` to `1`. -/
theorem archTwist_one (t : ℝ) : archTwist t 1 = 1 := by simp [archTwist_apply_of_ne_zero]

@[simp]
theorem archTwist_zero_param : archTwist 0 = (ArithmeticFunction.zeta : ArithmeticFunction ℂ) := by
  ext n; by_cases hn : n = 0 <;> simp [archTwist_apply_of_ne_zero, hn]

/-- For every `t : ℝ`, `Pretentious.archTwist t` is completely multiplicative. -/
theorem isCompletelyMultiplicative_archTwist (t : ℝ) :
    (archTwist t).IsCompletelyMultiplicative := by
  refine ArithmeticFunction.IsCompletelyMultiplicative.iff_ne_zero.mpr ⟨archTwist_one t, ?_⟩
  intro m n hm hn
  rw [archTwist_apply_of_ne_zero t (mul_ne_zero hm hn), archTwist_apply_of_ne_zero t hm,
    archTwist_apply_of_ne_zero t hn, Nat.cast_mul]
  simpa only [Complex.ofReal_natCast] using
    Complex.ofReal_mul_cpow (Nat.cast_nonneg m) (n : ℂ) (Complex.I * t)

/-- At every nonzero `n : ℕ`, `Pretentious.archTwist t n` has norm `1`. -/
theorem norm_archTwist_of_ne_zero (t : ℝ) {n : ℕ} (hn : n ≠ 0) : ‖archTwist t n‖ = 1 := by
  rw [archTwist_apply_of_ne_zero t hn, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
  simp

/-- Every value of `Pretentious.archTwist` has norm at most `1`. -/
theorem norm_archTwist_le_one (t : ℝ) (n : ℕ) : ‖archTwist t n‖ ≤ 1 := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [norm_archTwist_of_ne_zero t hn]

/-- Additivity of `Pretentious.archTwist` in the real parameter `t`. -/
theorem archTwist_add (s t : ℝ) (n : ℕ) :
    archTwist (s + t) n = archTwist s n * archTwist t n := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [archTwist_apply_of_ne_zero _ hn, archTwist_apply_of_ne_zero _ hn,
      archTwist_apply_of_ne_zero _ hn, Complex.ofReal_add, mul_add,
      Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn)]

/-- Negating the real parameter conjugates `Pretentious.archTwist`. -/
theorem archTwist_neg (t : ℝ) (n : ℕ) : archTwist (-t) n = starRingEnd ℂ (archTwist t n) := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [archTwist_apply_of_ne_zero _ hn, archTwist_apply_of_ne_zero _ hn]
    have harg : (n : ℂ).arg ≠ Real.pi := by
      rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n)]
      exact Real.pi_ne_zero.symm
    have hconj := Complex.cpow_conj (n : ℂ) (Complex.I * (t : ℂ)) harg
    rw [map_natCast] at hconj; rw [← hconj]; congr 1; simp [Complex.conj_ofReal]

@[simp]
theorem star_archTwist (t : ℝ) (n : ℕ) :
    starRingEnd ℂ (archTwist t n) = archTwist (-t) n := (archTwist_neg t n).symm

/-- The twisted Dirichlet character $n \mapsto \chi(n) n^{it}$ ($n \ge 1$) as an
`ArithmeticFunction ℂ`, vanishing at `0`. -/
noncomputable def dirichletTwist {m : ℕ} (χ : DirichletCharacter ℂ m) (t : ℝ) :
    ArithmeticFunction ℂ where
  toFun n := if n = 0 then 0 else χ (n : ZMod m) * (n : ℂ) ^ (Complex.I * t)
  map_zero' := ite_eq_left rfl

theorem dirichletTwist_def {m : ℕ} (χ : DirichletCharacter ℂ m) (t : ℝ) (n : ℕ) :
    dirichletTwist χ t n = if n = 0 then 0 else χ (n : ZMod m) * (n : ℂ) ^ (Complex.I * t) := rfl

@[simp]
theorem dirichletTwist_apply_of_ne_zero {m : ℕ} (χ : DirichletCharacter ℂ m) (t : ℝ)
    {n : ℕ} (hn : n ≠ 0) :
    dirichletTwist χ t n = χ (n : ZMod m) * (n : ℂ) ^ (Complex.I * t) := ite_eq_right hn

theorem dirichletTwist_zero {m : ℕ} (χ : DirichletCharacter ℂ m) (t : ℝ) :
    dirichletTwist χ t 0 = 0 := rfl

/-- `Pretentious.dirichletTwist χ t` maps `1` to `1`. -/
theorem dirichletTwist_one {m : ℕ} (χ : DirichletCharacter ℂ m) (t : ℝ) :
    dirichletTwist χ t 1 = 1 := by simp [dirichletTwist_apply_of_ne_zero]

/-- `Pretentious.dirichletTwist χ t` is the pointwise product of `χ` and `archTwist t`. -/
theorem dirichletTwist_eq_pmul {m : ℕ} (χ : DirichletCharacter ℂ m) (t : ℝ) :
    dirichletTwist χ t =
      (toArithmeticFunction (fun n : ℕ ↦ χ (n : ZMod m))).pmul (archTwist t) := by
  ext n; by_cases hn : n = 0
  · subst hn; simp
  · rw [ArithmeticFunction.pmul_apply, dirichletTwist_apply_of_ne_zero χ t hn,
      archTwist_apply_of_ne_zero t hn, ← χ.apply_eq_toArithmeticFunction_apply hn]

@[simp]
theorem dirichletTwist_zero_param {m : ℕ} (χ : DirichletCharacter ℂ m) :
    dirichletTwist χ 0 = toArithmeticFunction (fun n : ℕ ↦ χ (n : ZMod m)) := by
  ext n; by_cases hn : n = 0
  · subst hn; simp [toArithmeticFunction]
  · simp [dirichletTwist_apply_of_ne_zero, toArithmeticFunction, hn]

/-- For every Dirichlet character `χ` and `t : ℝ`, `dirichletTwist χ t` is completely
multiplicative. -/
theorem isCompletelyMultiplicative_dirichletTwist {m : ℕ} (χ : DirichletCharacter ℂ m) (t : ℝ) :
    (dirichletTwist χ t).IsCompletelyMultiplicative := by
  rw [dirichletTwist_eq_pmul]
  exact χ.isCompletelyMultiplicative_toArithmeticFunction.pmul
    (isCompletelyMultiplicative_archTwist t)

/-- Every value of `Pretentious.dirichletTwist` has norm at most `1`. -/
theorem norm_dirichletTwist_le_one {m : ℕ} (χ : DirichletCharacter ℂ m) (t : ℝ) (n : ℕ) :
    ‖dirichletTwist χ t n‖ ≤ 1 := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [dirichletTwist_apply_of_ne_zero χ t hn, norm_mul, ← archTwist_apply_of_ne_zero t hn,
      norm_archTwist_of_ne_zero t hn, mul_one]
    exact χ.norm_le_one (n : ZMod m)

/-- For every nonzero `n` coprime to `m`, `dirichletTwist χ t n` has norm `1`. -/
theorem norm_dirichletTwist_eq_one_of_coprime {m : ℕ} (χ : DirichletCharacter ℂ m) (t : ℝ)
    {n : ℕ} (hn : n ≠ 0) (hcop : n.Coprime m) : ‖dirichletTwist χ t n‖ = 1 := by
  rw [dirichletTwist_apply_of_ne_zero χ t hn, norm_mul, ← archTwist_apply_of_ne_zero t hn,
    norm_archTwist_of_ne_zero t hn, mul_one]
  have hunit : IsUnit (n : ZMod m) := by
    rcases eq_or_ne m 0 with rfl | hm
    · have hn1 : n = 1 := by simpa [Nat.Coprime] using hcop
      subst hn1; exact isUnit_one
    · have : NeZero m := ⟨hm⟩; exact (ZMod.isUnit_iff_coprime n m).mpr hcop
  simpa only [IsUnit.unit_spec] using χ.unit_norm_eq_one hunit.unit

/-- Lifting `χ₀` from level `d` to `q` (`d ∣ q`) preserves `dirichletTwist` on arguments coprime
to `q`. -/
theorem dirichletTwist_changeLevel_eq_of_coprime {d q : ℕ} (hd : d ∣ q)
    (χ₀ : DirichletCharacter ℂ d) (t : ℝ) {n : ℕ} (hcop : n.Coprime q) :
    dirichletTwist (DirichletCharacter.changeLevel hd χ₀) t n = dirichletTwist χ₀ t n := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [dirichletTwist_apply_of_ne_zero _ t hn, dirichletTwist_apply_of_ne_zero _ t hn]
    have heq : (DirichletCharacter.changeLevel hd χ₀) (n : ZMod q) = χ₀ (n : ZMod d) := by
      simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₀ hd
        (Nat.isCoprime_iff_coprime.mpr hcop)
    rw [heq]

/-- A Dirichlet character `χ` modulo `q` and its primitive character induce the same
`dirichletTwist` on arguments coprime to `q`. -/
theorem dirichletTwist_primitiveCharacter_eq_of_coprime {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) {n : ℕ} (hcop : n.Coprime q) :
    dirichletTwist χ.primitiveCharacter t n = dirichletTwist χ t n := by
  have h := dirichletTwist_changeLevel_eq_of_coprime χ.conductor_dvd_level
    χ.primitiveCharacter t hcop
  simpa only [DirichletCharacter.changeLevel_primitiveCharacter] using h.symm

end Twists

/-! ### Pretentious distance and pretentiousness -/

section PretentiousDistance

private lemma mul_le_one_of_le_one {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) :
    a * b ≤ 1 := by simpa only [mul_one] using mul_le_mul ha hb hb0 zero_le_one

private lemma norm_mul_conj_le_one {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖u * starRingEnd ℂ v‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_conj]; exact mul_le_one_of_le_one hu (norm_nonneg _) hv

private lemma re_mul_conj_comm (u v : ℂ) :
    (u * starRingEnd ℂ v).re = (v * starRingEnd ℂ u).re := by
  have h : starRingEnd ℂ (u * starRingEnd ℂ v) = v * starRingEnd ℂ u := by simp [mul_comm]
  rw [← h, Complex.conj_re]

private lemma re_mul_conj_self_eq_one {z : ℂ} (hz : ‖z‖ = 1) : (z * starRingEnd ℂ z).re = 1 := by
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, hz, one_pow]

private lemma one_sub_re_mul_conj_nonneg {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    0 ≤ 1 - (u * starRingEnd ℂ v).re :=
  Complex.one_sub_re_mul_conj_nonneg_of_norm_le_one hu hv

private lemma one_sub_re_mul_conj_le_two {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    1 - (u * starRingEnd ℂ v).re ≤ 2 := by
  linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans (norm_mul_conj_le_one hu hv))).1]

/-- The finite set of primes $p$ satisfying $y < p \le x$. -/
noncomputable def primesInRange (y x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ y < (p : ℝ))

theorem primesInRange_def (y x : ℝ) :
    primesInRange y x = (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ y < (p : ℝ)) := rfl

@[simp]
theorem mem_primesInRange {y x : ℝ} {p : ℕ} :
    p ∈ primesInRange y x ↔ p.Prime ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ x := by
  simp only [primesInRange, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨⟨hp1, hpx⟩, hp, hpy⟩ ↦ ⟨hp, hpy, ?_⟩,
    fun ⟨hp, hpy, hpx⟩ ↦ ⟨⟨hp.one_lt.le, ?_⟩, hp, hpy⟩⟩
  · have hx0 : 0 ≤ x := by
      by_contra hx; push Not at hx; rw [Nat.floor_of_nonpos hx.le] at hpx; omega
    exact (Nat.le_floor_iff hx0).mp hpx
  · exact (Nat.le_floor_iff ((Nat.cast_nonneg p).trans hpx)).mpr hpx

/-- Since every prime is at least `2`, `primesInRange 0 x = primesInRange 1 x`. -/
theorem primesInRange_zero_eq_one (x : ℝ) : primesInRange 0 x = primesInRange 1 x := by
  ext p; simp only [mem_primesInRange]
  refine and_congr_right fun hp ↦ and_congr_left fun _ ↦ ?_
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  exact ⟨fun _ ↦ hp1, fun _ ↦ zero_lt_one.trans hp1⟩

/-- `Pretentious.primesInRange y x` is antitone in `y` and monotone in `x`. -/
theorem primesInRange_subset_primesInRange {y₁ y₂ x₁ x₂ : ℝ} (hy : y₂ ≤ y₁) (hx : x₁ ≤ x₂) :
    primesInRange y₁ x₁ ⊆ primesInRange y₂ x₂ := fun _ hp ↦ by
  rcases mem_primesInRange.mp hp with ⟨hprime, hpy, hpx⟩
  exact mem_primesInRange.mpr ⟨hprime, hy.trans_lt hpy, hpx.trans hx⟩

/-- Splitting `Pretentious.primesInRange y x` at an intermediate cutoff `z ∈ [y, x]`. -/
theorem primesInRange_union_primesInRange {y z x : ℝ} (hyz : y ≤ z) (hzx : z ≤ x) :
    primesInRange y z ∪ primesInRange z x = primesInRange y x := by
  ext p; simp only [Finset.mem_union, mem_primesInRange]
  refine ⟨?_, fun ⟨hp, hpy, hpx⟩ ↦ ?_⟩
  · rintro (⟨hp, hpy, hpz⟩ | ⟨hp, hpz, hpx⟩)
    · exact ⟨hp, hpy, hpz.trans hzx⟩
    · exact ⟨hp, hyz.trans_lt hpz, hpx⟩
  · rcases le_or_gt (p : ℝ) z with hpz | hpz
    · exact Or.inl ⟨hp, hpy, hpz⟩
    · exact Or.inr ⟨hp, hpz, hpx⟩

/-- The prime ranges `(y, z]` and `(z, x]` are disjoint. -/
theorem disjoint_primesInRange (y z x : ℝ) : Disjoint (primesInRange y z) (primesInRange z x) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦
    by linarith [(mem_primesInRange.mp h1).2.2, (mem_primesInRange.mp h2).2.1]

/-- The squared Granville–Soundararajan pretentious distance
$\mathbb{D}^2(f, g; y, x) = \sum_{y < p \le x} \frac{1 - \mathrm{Re}(f(p)\overline{g(p)})}{p}$. -/
noncomputable def distanceSqOn (f g : ℕ → ℂ) (y x : ℝ) : ℝ :=
  ∑ p ∈ primesInRange y x, (1 - (f p * starRingEnd ℂ (g p)).re) / (p : ℝ)

theorem distanceSqOn_def (f g : ℕ → ℂ) (y x : ℝ) :
    distanceSqOn f g y x =
      ∑ p ∈ primesInRange y x, (1 - (f p * starRingEnd ℂ (g p)).re) / (p : ℝ) := rfl

/-- The Granville–Soundararajan pretentious distance
$\mathbb{D}(f, g; y, x) = \sqrt{\mathbb{D}^2(f, g; y, x)}$. -/
noncomputable def distanceOn (f g : ℕ → ℂ) (y x : ℝ) : ℝ := Real.sqrt (distanceSqOn f g y x)

theorem distanceOn_def (f g : ℕ → ℂ) (y x : ℝ) :
    distanceOn f g y x = Real.sqrt (distanceSqOn f g y x) := rfl

/-- The squared pretentious distance up to $x$: $\mathbb{D}^2(f, g; 0, x)$. -/
noncomputable def distanceSq (f g : ℕ → ℂ) (x : ℝ) : ℝ := distanceSqOn f g 0 x

theorem distanceSq_def (f g : ℕ → ℂ) (x : ℝ) : distanceSq f g x = distanceSqOn f g 0 x := rfl

/-- The pretentious distance up to $x$: $\mathbb{D}(f, g; 0, x)$. -/
noncomputable def distance (f g : ℕ → ℂ) (x : ℝ) : ℝ := distanceOn f g 0 x

theorem distance_def (f g : ℕ → ℂ) (x : ℝ) : distance f g x = distanceOn f g 0 x := rfl

/-- `distanceSq f g x` agrees with `distanceSqOn f g 1 x` since all primes are at least `2`. -/
theorem distanceSq_eq_distanceSqOn_one (f g : ℕ → ℂ) (x : ℝ) :
    distanceSq f g x = distanceSqOn f g 1 x := by
  simp only [distanceSq, distanceSqOn, primesInRange_zero_eq_one]

/-- `distance f g x` agrees with `distanceOn f g 1 x` since all primes are at least `2`. -/
theorem distance_eq_distanceOn_one (f g : ℕ → ℂ) (x : ℝ) :
    distance f g x = distanceOn f g 1 x := by
  simp only [distance, distanceOn, distanceSqOn, primesInRange_zero_eq_one]

/-- A function $f : \mathbb{N} \to \mathbb{C}$ is *$g$-pretentious* ($\mathbb{D}(f, g; \infty) <
\infty$) if $\sum_p \frac{1 - \mathrm{Re}(f(p)\overline{g(p)})}{p}$ is summable over
`Nat.Primes`. -/
def IsPretentious (f g : ℕ → ℂ) : Prop :=
  Summable (fun p : Nat.Primes ↦ (1 - (f p.val * starRingEnd ℂ (g p.val)).re) / (p.val : ℝ))

theorem isPretentious_def (f g : ℕ → ℂ) :
    IsPretentious f g =
      Summable (fun p : Nat.Primes ↦ (1 -
          (f p.val * starRingEnd ℂ (g p.val)).re) / (p.val : ℝ)) := rfl

@[simp]
theorem isPretentious_iff (f g : ℕ → ℂ) :
    IsPretentious f g ↔
      Summable (fun p : Nat.Primes ↦ (1 - (f p.val * starRingEnd ℂ (g p.val)).re) / (p.val : ℝ)) :=
  Iff.rfl

/-- `IsPretentious f g` is equivalent to summability over `ℕ` extended by `0` on non-primes. -/
theorem isPretentious_iff_summable_ite (f g : ℕ → ℂ) :
    IsPretentious f g ↔
      Summable (fun n : ℕ ↦
        if n.Prime then (1 - (f n * starRingEnd ℂ (g n)).re) / (n : ℝ) else 0) :=
  Nat.Primes.summable_iff_summable_ite
    (fun n : ℕ ↦ (1 - (f n * starRingEnd ℂ (g n)).re) / (n : ℝ))

/-- If `‖f p‖ = 1` on `primesInRange y x`, then `distanceSqOn f f y x = 0`. -/
theorem distanceSqOn_self_of_norm_eq_one {f : ℕ → ℂ} {y x : ℝ}
    (hf : ∀ p ∈ primesInRange y x, ‖f p‖ = 1) : distanceSqOn f f y x = 0 :=
  Finset.sum_eq_zero fun p hp ↦ by rw [re_mul_conj_self_eq_one (hf p hp), sub_self, zero_div]

/-- If `‖f p‖ = 1` on `primesInRange y x`, then `distanceOn f f y x = 0`. -/
theorem distanceOn_self_of_norm_eq_one {f : ℕ → ℂ} {y x : ℝ}
    (hf : ∀ p ∈ primesInRange y x, ‖f p‖ = 1) : distanceOn f f y x = 0 := by
  rw [distanceOn, distanceSqOn_self_of_norm_eq_one hf, Real.sqrt_zero]

/-- Symmetry of `Pretentious.distanceSqOn`. -/
theorem distanceSqOn_symm (f g : ℕ → ℂ) (y x : ℝ) : distanceSqOn f g y x = distanceSqOn g f y x :=
  Finset.sum_congr rfl fun _ _ ↦ by rw [re_mul_conj_comm]

/-- Symmetry of `Pretentious.distanceOn`. -/
theorem distanceOn_symm (f g : ℕ → ℂ) (y x : ℝ) : distanceOn f g y x = distanceOn g f y x := by
  rw [distanceOn, distanceOn, distanceSqOn_symm]

/-- Nonnegativity of `Pretentious.distanceSqOn` on `1`-bounded functions. -/
theorem distanceSqOn_nonneg {f g : ℕ → ℂ} {y x : ℝ}
    (hf : ∀ p ∈ primesInRange y x, ‖f p‖ ≤ 1) (hg : ∀ p ∈ primesInRange y x, ‖g p‖ ≤ 1) :
    0 ≤ distanceSqOn f g y x :=
  Finset.sum_nonneg fun p hp ↦
    div_nonneg (one_sub_re_mul_conj_nonneg (hf p hp) (hg p hp)) (Nat.cast_nonneg p)

/-- `Pretentious.distanceOn` is always nonnegative. -/
theorem distanceOn_nonneg (f g : ℕ → ℂ) (y x : ℝ) : 0 ≤ distanceOn f g y x := Real.sqrt_nonneg _

/-- `Pretentious.distance` is always nonnegative. -/
theorem distance_nonneg (f g : ℕ → ℂ) (x : ℝ) : 0 ≤ distance f g x := Real.sqrt_nonneg _

/-- Squaring `Pretentious.distanceOn` recovers `Pretentious.distanceSqOn` on `1`-bounded
functions. -/
theorem sq_distanceOn {f g : ℕ → ℂ} {y x : ℝ}
    (hf : ∀ p ∈ primesInRange y x, ‖f p‖ ≤ 1) (hg : ∀ p ∈ primesInRange y x, ‖g p‖ ≤ 1) :
    (distanceOn f g y x) ^ 2 = distanceSqOn f g y x := Real.sq_sqrt (distanceSqOn_nonneg hf hg)

/-- `Pretentious.distanceSqOn` is antitone in `y` and monotone in `x` on `1`-bounded functions. -/
theorem distanceSqOn_mono {f g : ℕ → ℂ} {y₁ y₂ x₁ x₂ : ℝ} (hy : y₂ ≤ y₁) (hx : x₁ ≤ x₂)
    (hf : ∀ p ∈ primesInRange y₂ x₂, ‖f p‖ ≤ 1) (hg : ∀ p ∈ primesInRange y₂ x₂, ‖g p‖ ≤ 1) :
    distanceSqOn f g y₁ x₁ ≤ distanceSqOn f g y₂ x₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg (primesInRange_subset_primesInRange hy hx) fun p hp _ ↦
    div_nonneg (one_sub_re_mul_conj_nonneg (hf p hp) (hg p hp)) (Nat.cast_nonneg p)

/-- `Pretentious.distanceOn` is antitone in `y` and monotone in `x` on `1`-bounded functions. -/
theorem distanceOn_mono {f g : ℕ → ℂ} {y₁ y₂ x₁ x₂ : ℝ} (hy : y₂ ≤ y₁) (hx : x₁ ≤ x₂)
    (hf : ∀ p ∈ primesInRange y₂ x₂, ‖f p‖ ≤ 1) (hg : ∀ p ∈ primesInRange y₂ x₂, ‖g p‖ ≤ 1) :
    distanceOn f g y₁ x₁ ≤ distanceOn f g y₂ x₂ :=
  Real.sqrt_le_sqrt (distanceSqOn_mono hy hx hf hg)

/-- Additivity of `Pretentious.distanceSqOn` under splitting `(y, x]` at `z ∈ [y, x]`. -/
theorem distanceSqOn_split (f g : ℕ → ℂ) {y z x : ℝ} (hyz : y ≤ z) (hzx : z ≤ x) :
    distanceSqOn f g y z + distanceSqOn f g z x = distanceSqOn f g y x := by
  rw [distanceSqOn, distanceSqOn, distanceSqOn,
    ← Finset.sum_union (disjoint_primesInRange y z x), primesInRange_union_primesInRange hyz hzx]

private lemma primeTerm_nonneg {f g : ℕ → ℂ}
    (hf : ∀ p : ℕ, p.Prime → ‖f p‖ ≤ 1) (hg : ∀ p : ℕ, p.Prime → ‖g p‖ ≤ 1) (n : ℕ) :
    0 ≤ if n.Prime then (1 - (f n * starRingEnd ℂ (g n)).re) / (n : ℝ) else 0 := by
  split_ifs with hn
  · exact div_nonneg (one_sub_re_mul_conj_nonneg (hf n hn) (hg n hn)) (Nat.cast_nonneg n)
  · exact le_rfl

private lemma distanceSq_natCast_eq_sum_range (f g : ℕ → ℂ) (N : ℕ) :
    distanceSq f g (N : ℝ) = ∑ n ∈ Finset.range (N + 1),
      if n.Prime then (1 - (f n * starRingEnd ℂ (g n)).re) / (n : ℝ) else 0 := by
  have hfilter : primesInRange 0 (N : ℝ) = (Finset.range (N + 1)).filter Nat.Prime := by
    ext p; simp only [mem_primesInRange, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨hp, _, h⟩ ↦ ⟨Nat.lt_succ_of_le (by exact_mod_cast h), hp⟩,
      fun ⟨h, hp⟩ ↦ ⟨hp, by exact_mod_cast hp.pos, by exact_mod_cast Nat.le_of_lt_succ h⟩⟩
  rw [distanceSq, distanceSqOn, hfilter, Finset.sum_filter]

/-- On functions `1`-bounded on primes, `IsPretentious f g` holds iff `distanceSq f g x` is
bounded above over `x : ℝ`. -/
theorem isPretentious_iff_bddAbove_distanceSq {f g : ℕ → ℂ}
    (hf : ∀ p : ℕ, p.Prime → ‖f p‖ ≤ 1) (hg : ∀ p : ℕ, p.Prime → ‖g p‖ ≤ 1) :
    IsPretentious f g ↔ BddAbove (Set.range (distanceSq f g)) := by
  rw [isPretentious_iff_summable_ite]
  refine ⟨fun hsum ↦ ⟨∑' n, (if n.Prime then (1 - (f n * starRingEnd ℂ (g n)).re) / (n : ℝ)
      else 0), ?_⟩, fun ⟨B, hB⟩ ↦ summable_of_sum_range_le (primeTerm_nonneg hf hg) (c := B) ?_⟩
  · rintro _ ⟨x, rfl⟩
    refine (distanceSqOn_mono le_rfl (Nat.le_ceil x)
      (fun p hp ↦ hf p (mem_primesInRange.mp hp).1)
      (fun p hp ↦ hg p (mem_primesInRange.mp hp).1)).trans ?_
    rw [← distanceSq_def, distanceSq_natCast_eq_sum_range]
    exact hsum.sum_le_tsum (Finset.range (⌈x⌉₊ + 1)) fun n _ ↦ primeTerm_nonneg hf hg n
  · intro N
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N))
      fun n _ _ ↦ primeTerm_nonneg hf hg n).trans ?_
    rw [← distanceSq_natCast_eq_sum_range]; exact hB ⟨(N : ℝ), rfl⟩

/-- On functions `1`-bounded on primes, `IsPretentious f g` holds iff `distance f g x` is bounded
above over `x : ℝ`. -/
theorem isPretentious_iff_bddAbove_distance {f g : ℕ → ℂ}
    (hf : ∀ p : ℕ, p.Prime → ‖f p‖ ≤ 1) (hg : ∀ p : ℕ, p.Prime → ‖g p‖ ≤ 1) :
    IsPretentious f g ↔ BddAbove (Set.range (distance f g)) := by
  rw [isPretentious_iff_bddAbove_distanceSq hf hg]
  refine ⟨fun ⟨B, hB⟩ ↦ ⟨Real.sqrt B, by rintro _ ⟨x, rfl⟩; exact Real.sqrt_le_sqrt (hB ⟨x, rfl⟩)⟩,
    fun ⟨B, hB⟩ ↦ ⟨(max B 0) ^ 2, ?_⟩⟩
  rintro _ ⟨x, rfl⟩
  rw [distanceSq, ← sq_distanceOn (fun p hp ↦ hf p (mem_primesInRange.mp hp).1)
    (fun p hp ↦ hg p (mem_primesInRange.mp hp).1)]
  exact pow_le_pow_left₀ (distance_nonneg f g x) ((hB ⟨x, rfl⟩).trans (le_max_left B 0)) 2

/-- Symmetry of `Pretentious.IsPretentious`. -/
theorem isPretentious_symm {f g : ℕ → ℂ} (h : IsPretentious f g) : IsPretentious g f :=
  h.congr fun _ ↦ by rw [re_mul_conj_comm]

/-- Uniform tail smallness of `Pretentious.distanceOn` under `IsPretentious f g`. -/
theorem exists_distanceOn_le_of_isPretentious {f g : ℕ → ℂ}
    (hf : ∀ p : ℕ, p.Prime → ‖f p‖ ≤ 1) (hg : ∀ p : ℕ, p.Prime → ‖g p‖ ≤ 1)
    (hpret : IsPretentious f g) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Y : ℝ, ∀ y : ℝ, Y ≤ y → ∀ x : ℝ, distanceOn f g y x ≤ δ := by
  let term : ℕ → ℝ := fun n ↦
    if n.Prime then (1 - (f n * starRingEnd ℂ (g n)).re) / (n : ℝ) else 0
  have hsum : Summable term := (isPretentious_iff_summable_ite f g).mp hpret
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hsum.hasSum.tendsto_sum_nat (δ ^ 2) (sq_pos_of_pos hδ)
  have htail : ∑' n, term n - ∑ n ∈ Finset.range (N₀ + 1), term n ≤ δ ^ 2 := by
    have hdist := hN₀ (N₀ + 1) (Nat.le_succ N₀); rw [Real.dist_eq] at hdist
    linarith [(abs_lt.mp hdist).1]
  refine ⟨(N₀ : ℝ), fun y hy x ↦ ?_⟩
  have hdisj : Disjoint (Finset.range (N₀ + 1)) (primesInRange y x) :=
    Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      have hlt : p < N₀ + 1 := Finset.mem_range.mp h1
      have hgt : N₀ < p := by exact_mod_cast hy.trans_lt (mem_primesInRange.mp h2).2.1
      omega
  have hS_eq : distanceSqOn f g y x = ∑ p ∈ primesInRange y x, term p :=
    Finset.sum_congr rfl fun p hp ↦ by simp [term, (mem_primesInRange.mp hp).1]
  have hadd_le : ∑ n ∈ Finset.range (N₀ + 1), term n + distanceSqOn f g y x ≤ ∑' n, term n := by
    rw [hS_eq, ← Finset.sum_union hdisj]
    exact hsum.sum_le_tsum _ fun n _ ↦ primeTerm_nonneg hf hg n
  exact (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq hδ.le)

/-- If `f` and `g` are `1`-bounded on primes and `IsPretentious f g`, then `distanceOn f g y x`
tends to `0` as `y → ∞`, uniformly in `x : ℝ`. -/
theorem tendsto_distanceOn_zero_of_isPretentious {f g : ℕ → ℂ}
    (hf : ∀ p : ℕ, p.Prime → ‖f p‖ ≤ 1) (hg : ∀ p : ℕ, p.Prime → ‖g p‖ ≤ 1)
    (hpret : IsPretentious f g) :
    Tendsto (fun p : ℝ × ℝ ↦ distanceOn f g p.1 p.2) (atTop ×ˢ ⊤) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨Y, hY⟩ := exists_distanceOn_le_of_isPretentious hf hg hpret (half_pos hε)
  rw [Filter.eventually_prod_iff]
  refine ⟨fun y ↦ Y ≤ y, Filter.eventually_ge_atTop Y, fun _ ↦ True,
    Filter.Eventually.of_forall fun _ ↦ trivial, fun {y} hy {x} _ ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (distanceOn_nonneg f g y x)]
  exact (hY y hy x).trans_lt (half_lt_self hε)

end PretentiousDistance

/-! ### Granville–Soundararajan triangle and multiplicative inequalities -/

section TriangleAndMultiplicative

/-- Pointwise unit-disk triangle inequality: for $u, v, w \in \mathbb{C}$ with $\|u\|, \|v\|, \|w\|
\le 1$, $\sqrt{1 - \mathrm{Re}(u\bar{w})} \le \sqrt{1 - \mathrm{Re}(u\bar{v})} +
\sqrt{1 - \mathrm{Re}(v\bar{w})}$. -/
theorem sqrt_one_sub_re_mul_conj_le {u v w : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    Real.sqrt (1 - (u * starRingEnd ℂ w).re) ≤
      Real.sqrt (1 - (u * starRingEnd ℂ v).re) + Real.sqrt (1 - (v * starRingEnd ℂ w).re) :=
  Complex.sqrt_one_sub_re_mul_conj_le hu hv hw

private lemma distanceOn_le_add_of_pointwise {f₁ g₁ f₂ g₂ f₃ g₃ : ℕ → ℂ} {y x : ℝ}
    (h1 : ∀ p ∈ primesInRange y x, ‖f₁ p‖ ≤ 1 ∧ ‖g₁ p‖ ≤ 1)
    (h2 : ∀ p ∈ primesInRange y x, ‖f₂ p‖ ≤ 1 ∧ ‖g₂ p‖ ≤ 1)
    (hpt : ∀ p ∈ primesInRange y x,
      Real.sqrt (1 - (f₃ p * starRingEnd ℂ (g₃ p)).re) ≤
        Real.sqrt (1 - (f₁ p * starRingEnd ℂ (g₁ p)).re) +
          Real.sqrt (1 - (f₂ p * starRingEnd ℂ (g₂ p)).re)) :
    distanceOn f₃ g₃ y x ≤ distanceOn f₁ g₁ y x + distanceOn f₂ g₂ y x :=
  Real.sqrt_sum_le_sqrt_sum_add_sqrt_sum
    (fun p hp ↦ div_nonneg (one_sub_re_mul_conj_nonneg (h1 p hp).1 (h1 p hp).2) (Nat.cast_nonneg p))
    (fun p hp ↦ div_nonneg (one_sub_re_mul_conj_nonneg (h2 p hp).1 (h2 p hp).2) (Nat.cast_nonneg p))
    fun p hp ↦ Real.sqrt_div_le_sqrt_div_add_sqrt_div (hpt p hp) (Nat.cast_nonneg p)

/-- **Granville–Soundararajan triangle inequality** on `(y, x]`:
$\mathbb{D}(f, h; y, x) \le \mathbb{D}(f, g; y, x) + \mathbb{D}(g, h; y, x)$. -/
theorem distanceOn_triangle {f g h : ℕ → ℂ} {y x : ℝ}
    (hf : ∀ p ∈ primesInRange y x, ‖f p‖ ≤ 1) (hg : ∀ p ∈ primesInRange y x, ‖g p‖ ≤ 1)
    (hh : ∀ p ∈ primesInRange y x, ‖h p‖ ≤ 1) :
    distanceOn f h y x ≤ distanceOn f g y x + distanceOn g h y x :=
  distanceOn_le_add_of_pointwise (fun p hp ↦ ⟨hf p hp, hg p hp⟩) (fun p hp ↦ ⟨hg p hp, hh p hp⟩)
    fun p hp ↦ Complex.sqrt_one_sub_re_mul_conj_le (hf p hp) (hg p hp) (hh p hp)

/-- **Granville–Soundararajan triangle inequality** up to `x`:
$\mathbb{D}(f, h; x) \le \mathbb{D}(f, g; x) + \mathbb{D}(g, h; x)$. -/
theorem distance_triangle {f g h : ℕ → ℂ} {x : ℝ}
    (hf : ∀ p ∈ primesInRange 0 x, ‖f p‖ ≤ 1) (hg : ∀ p ∈ primesInRange 0 x, ‖g p‖ ≤ 1)
    (hh : ∀ p ∈ primesInRange 0 x, ‖h p‖ ≤ 1) :
    distance f h x ≤ distance f g x + distance g h x := distanceOn_triangle hf hg hh

/-- Transitivity of `Pretentious.IsPretentious` on functions `1`-bounded on primes. -/
theorem isPretentious_trans {f g h : ℕ → ℂ}
    (hf : ∀ p : ℕ, p.Prime → ‖f p‖ ≤ 1) (hg : ∀ p : ℕ, p.Prime → ‖g p‖ ≤ 1)
    (hh : ∀ p : ℕ, p.Prime → ‖h p‖ ≤ 1)
    (hfg : IsPretentious f g) (hgh : IsPretentious g h) : IsPretentious f h := by
  refine ((hfg.mul_left 2).add (hgh.mul_left 2)).of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_)
  · exact div_nonneg (one_sub_re_mul_conj_nonneg (hf p.val p.property) (hh p.val p.property))
      (Nat.cast_nonneg p.val)
  · change (1 - (f p.val * starRingEnd ℂ (h p.val)).re) / (p.val : ℝ) ≤
      2 * ((1 - (f p.val * starRingEnd ℂ (g p.val)).re) / (p.val : ℝ)) +
        2 * ((1 - (g p.val * starRingEnd ℂ (h p.val)).re) / (p.val : ℝ))
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg p.val)
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (Complex.sqrt_one_sub_re_mul_conj_le (hf p.val p.property) (hg p.val p.property)
        (hh p.val p.property)) 2
    have hsq : Real.sqrt (1 - (f p.val * starRingEnd ℂ (h p.val)).re) ^ 2 ≤
        2 * Real.sqrt (1 - (f p.val * starRingEnd ℂ (g p.val)).re) ^ 2 +
          2 * Real.sqrt (1 - (g p.val * starRingEnd ℂ (h p.val)).re) ^ 2 := by
      nlinarith [sq_nonneg (Real.sqrt (1 - (f p.val * starRingEnd ℂ (g p.val)).re) -
        Real.sqrt (1 - (g p.val * starRingEnd ℂ (h p.val)).re))]
    rwa [Real.sq_sqrt (one_sub_re_mul_conj_nonneg (hf p.val p.property) (hh p.val p.property)),
      Real.sq_sqrt (one_sub_re_mul_conj_nonneg (hf p.val p.property) (hg p.val p.property)),
      Real.sq_sqrt (one_sub_re_mul_conj_nonneg (hg p.val p.property) (hh p.val p.property))] at hsq

/-- Pointwise multiplicative inequality on the closed unit disk: for $\|u\|, \|v\| \le 1$,
$\sqrt{1 - \mathrm{Re}(u v)} \le \sqrt{1 - \mathrm{Re}(u)} + \sqrt{1 - \mathrm{Re}(v)}$. -/
theorem sqrt_one_sub_re_mul_le {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    Real.sqrt (1 - (u * v).re) ≤ Real.sqrt (1 - u.re) + Real.sqrt (1 - v.re) :=
  Complex.sqrt_one_sub_re_mul_le hu hv

/-- **Multiplicative triangle inequality** for `Pretentious.distanceOn`:
$\mathbb{D}(f_1 f_2, g_1 g_2; y, x) \le \mathbb{D}(f_1, g_1; y, x) + \mathbb{D}(f_2, g_2; y, x)$. -/
theorem distanceOn_mul_le {f₁ f₂ g₁ g₂ : ℕ → ℂ} {y x : ℝ}
    (hf₁ : ∀ p ∈ primesInRange y x, ‖f₁ p‖ ≤ 1) (hf₂ : ∀ p ∈ primesInRange y x, ‖f₂ p‖ ≤ 1)
    (hg₁ : ∀ p ∈ primesInRange y x, ‖g₁ p‖ ≤ 1) (hg₂ : ∀ p ∈ primesInRange y x, ‖g₂ p‖ ≤ 1) :
    distanceOn (fun n ↦ f₁ n * f₂ n) (fun n ↦ g₁ n * g₂ n) y x ≤
      distanceOn f₁ g₁ y x + distanceOn f₂ g₂ y x := by
  refine distanceOn_le_add_of_pointwise (fun p hp ↦ ⟨hf₁ p hp, hg₁ p hp⟩)
    (fun p hp ↦ ⟨hf₂ p hp, hg₂ p hp⟩) fun p hp ↦ ?_
  have hfac : (f₁ p * f₂ p) * starRingEnd ℂ (g₁ p * g₂ p) =
      (f₁ p * starRingEnd ℂ (g₁ p)) * (f₂ p * starRingEnd ℂ (g₂ p)) := by rw [map_mul]; ring
  rw [hfac]
  exact Complex.sqrt_one_sub_re_mul_le (norm_mul_conj_le_one (hf₁ p hp) (hg₁ p hp))
    (norm_mul_conj_le_one (hf₂ p hp) (hg₂ p hp))

/-- Multiplicative subadditivity of pretentious distance from `1`:
$\mathbb{D}(1, f g; y, x) \le \mathbb{D}(1, f; y, x) + \mathbb{D}(1, g; y, x)$. -/
theorem distanceOn_one_mul_le {f g : ℕ → ℂ} {y x : ℝ}
    (hf : ∀ p ∈ primesInRange y x, ‖f p‖ ≤ 1) (hg : ∀ p ∈ primesInRange y x, ‖g p‖ ≤ 1) :
    distanceOn (fun _ ↦ 1) (fun n ↦ f n * g n) y x ≤
      distanceOn (fun _ ↦ 1) f y x + distanceOn (fun _ ↦ 1) g y x := by
  simpa only [mul_one] using distanceOn_mul_le (f₁ := fun _ ↦ 1) (f₂ := fun _ ↦ 1)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) hf hg

/-- Power inequality for pretentious distance from `1` on `(y, x]`:
$\mathbb{D}(1, g^k; y, x) \le k \cdot \mathbb{D}(1, g; y, x)$. -/
theorem distanceOn_one_pow_le {g : ℕ → ℂ} {y x : ℝ}
    (hg : ∀ p ∈ primesInRange y x, ‖g p‖ ≤ 1) (k : ℕ) :
    distanceOn (fun _ ↦ 1) (fun n ↦ g n ^ k) y x ≤ (k : ℝ) * distanceOn (fun _ ↦ 1) g y x := by
  induction k with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    rw [distanceOn_self_of_norm_eq_one (fun _ _ ↦ norm_one)]
  | succ k ih =>
    have hpow : ∀ p ∈ primesInRange y x, ‖g p ^ k‖ ≤ 1 := fun p hp ↦ by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hg p hp)
    have hstep := distanceOn_one_mul_le hpow hg
    simp_rw [pow_succ]; push_cast; linarith

/-- Power inequality for pretentious distance from `1` up to `x`:
$\mathbb{D}(1, g^k; x) \le k \cdot \mathbb{D}(1, g; x)$. -/
theorem distance_one_pow_le {g : ℕ → ℂ} {x : ℝ}
    (hg : ∀ p ∈ primesInRange 0 x, ‖g p‖ ≤ 1) (k : ℕ) :
    distance (fun _ ↦ 1) (fun n ↦ g n ^ k) x ≤ (k : ℝ) * distance (fun _ ↦ 1) g x :=
  distanceOn_one_pow_le hg k

end TriangleAndMultiplicative

/-! ### Level-change invariance and pretentious norm divergence -/

section LevelChangeAndNormDivergence

private lemma changeLevel_apply_prime_eq_zero {d q p : ℕ} (hd : d ∣ q)
    (χ₀ : DirichletCharacter ℂ d) (hprime : p.Prime) (hpq : p ∣ q) :
    (DirichletCharacter.changeLevel hd χ₀) (p : ZMod q) = 0 := by
  have hcop : ¬ IsCoprime (p : ℤ) (q : ℤ) := by
    rw [Nat.isCoprime_iff_coprime, hprime.coprime_iff_not_dvd]; exact not_not.mpr hpq
  simpa using (DirichletCharacter.apply_eq_zero_iff
    (DirichletCharacter.changeLevel hd χ₀) (p : ℤ)).mpr hcop

/-- Changing the level of a Dirichlet character from `d` to `q` (`d ∣ q`, `q ≠ 0`) shifts
`distanceSqOn` against any `1`-bounded function by at most $\sum_{p \mid q} \frac{1}{p}$. -/
theorem distanceSqOn_dirichletTwist_changeLevel_sub_le {d q : ℕ} (hq : q ≠ 0) (hd : d ∣ q)
    (χ₀ : DirichletCharacter ℂ d) (t : ℝ) {f : ℕ → ℂ} {y x : ℝ}
    (hf : ∀ p ∈ primesInRange y x, ‖f p‖ ≤ 1) :
    |distanceSqOn f (dirichletTwist (DirichletCharacter.changeLevel hd χ₀) t) y x -
      distanceSqOn f (dirichletTwist χ₀ t) y x| ≤ ∑ p ∈ q.primeFactors, (1 : ℝ) / p := by
  rw [distanceSqOn, distanceSqOn, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (Finset.sum_le_sum_of_subset_of_nonneg (s := (primesInRange y x).filter (· ∣ q))
      (fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨h1, h2⟩
        exact Nat.mem_primeFactors.mpr ⟨(mem_primesInRange.mp h1).1, h2, hq⟩)
      fun _ _ _ ↦ by positivity))
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hprime : p.Prime := (mem_primesInRange.mp hp).1
  split_ifs with hpq
  · rw [dirichletTwist_apply_of_ne_zero (DirichletCharacter.changeLevel hd χ₀) t hprime.ne_zero,
      changeLevel_apply_prime_eq_zero hd χ₀ hprime hpq, zero_mul, map_zero, mul_zero,
      Complex.zero_re, sub_zero, ← sub_div, sub_sub_cancel, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans
      (norm_mul_conj_le_one (hf p hp) (norm_dirichletTwist_le_one χ₀ t p))) (Nat.cast_nonneg p)
  · rw [dirichletTwist_changeLevel_eq_of_coprime hd χ₀ t (hprime.coprime_iff_not_dvd.mpr hpq),
      sub_self, abs_zero]

/-- Lifting `χ₀` from level `d` to `q` (`d ∣ q`) decreases `distanceSqOn` by at most a factor of
`2`. -/
theorem distanceSqOn_dirichletTwist_changeLevel_le {d q : ℕ} (hd : d ∣ q)
    (χ₀ : DirichletCharacter ℂ d) (t : ℝ) {f : ℕ → ℂ} {y x : ℝ}
    (hf : ∀ p ∈ primesInRange y x, ‖f p‖ ≤ 1) :
    distanceSqOn f (dirichletTwist χ₀ t) y x ≤
      2 * distanceSqOn f (dirichletTwist (DirichletCharacter.changeLevel hd χ₀) t) y x := by
  rw [distanceSqOn, distanceSqOn, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hprime : p.Prime := (mem_primesInRange.mp hp).1
  rw [← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg p)
  by_cases hpq : p ∣ q
  · rw [dirichletTwist_apply_of_ne_zero (DirichletCharacter.changeLevel hd χ₀) t hprime.ne_zero,
      changeLevel_apply_prime_eq_zero hd χ₀ hprime hpq, zero_mul, map_zero, mul_zero,
      Complex.zero_re, sub_zero, mul_one]
    exact one_sub_re_mul_conj_le_two (hf p hp) (norm_dirichletTwist_le_one χ₀ t p)
  · rw [dirichletTwist_changeLevel_eq_of_coprime hd χ₀ t (hprime.coprime_iff_not_dvd.mpr hpq)]
    linarith [one_sub_re_mul_conj_nonneg (hf p hp) (norm_dirichletTwist_le_one χ₀ t p)]

/-- Passing from `χ` to `χ.primitiveCharacter` increases `distanceSqOn` by at most a factor of
`2`. -/
theorem distanceSqOn_dirichletTwist_primitiveCharacter_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) {f : ℕ → ℂ} {y x : ℝ} (hf : ∀ p ∈ primesInRange y x, ‖f p‖ ≤ 1) :
    distanceSqOn f (dirichletTwist χ.primitiveCharacter t) y x ≤
      2 * distanceSqOn f (dirichletTwist χ t) y x := by
  simpa only [DirichletCharacter.changeLevel_primitiveCharacter] using
    distanceSqOn_dirichletTwist_changeLevel_le χ.conductor_dvd_level χ.primitiveCharacter t hf

/-- Passing from `χ` to `χ.primitiveCharacter` increases `distanceOn` by at most a factor of
`√2`. -/
theorem distanceOn_dirichletTwist_primitiveCharacter_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) {f : ℕ → ℂ} {y x : ℝ} (hf : ∀ p ∈ primesInRange y x, ‖f p‖ ≤ 1) :
    distanceOn f (dirichletTwist χ.primitiveCharacter t) y x ≤
      Real.sqrt 2 * distanceOn f (dirichletTwist χ t) y x := by
  rw [distanceOn, distanceOn, ← Real.sqrt_mul zero_le_two]
  exact Real.sqrt_le_sqrt (distanceSqOn_dirichletTwist_primitiveCharacter_le χ t hf)

/-- If `g₁` and `g₂` agree on all primes not dividing `q ≠ 0`, then `IsPretentious f g₁ ↔
IsPretentious f g₂`. -/
theorem isPretentious_iff_of_eq_of_not_dvd {f g₁ g₂ : ℕ → ℂ} {q : ℕ} (hq : q ≠ 0)
    (heq : ∀ p : ℕ, p.Prime → ¬ p ∣ q → g₁ p = g₂ p) :
    IsPretentious f g₁ ↔ IsPretentious f g₂ := by
  rw [isPretentious_iff_summable_ite, isPretentious_iff_summable_ite]
  refine summable_congr_cofinite ?_
  rw [Filter.EventuallyEq, Filter.eventually_cofinite]
  refine q.primeFactors.finite_toSet.subset fun p hp ↦ ?_
  simp only [Set.mem_ofPred_eq] at hp
  split_ifs at hp with hprime
  · have hpq : p ∣ q := by by_contra hnot; exact hp (by rw [heq p hprime hnot])
    exact Nat.mem_primeFactors.mpr ⟨hprime, hpq, hq⟩
  · exact (hp rfl).elim

/-- For `d ∣ q` with `q ≠ 0`, pretentiousness to `dirichletTwist (changeLevel hd χ₀) t` is
equivalent to pretentiousness to `dirichletTwist χ₀ t`. -/
theorem isPretentious_dirichletTwist_changeLevel_iff {d q : ℕ} (hq : q ≠ 0) (hd : d ∣ q)
    (χ₀ : DirichletCharacter ℂ d) (t : ℝ) (f : ℕ → ℂ) :
    IsPretentious f (dirichletTwist (DirichletCharacter.changeLevel hd χ₀) t) ↔
      IsPretentious f (dirichletTwist χ₀ t) :=
  isPretentious_iff_of_eq_of_not_dvd hq fun _ hp hpq ↦
    dirichletTwist_changeLevel_eq_of_coprime hd χ₀ t (hp.coprime_iff_not_dvd.mpr hpq)

/-- For `q ≠ 0` and any `χ : DirichletCharacter ℂ q`, `IsPretentious f (dirichletTwist χ t)` is
equivalent to `IsPretentious f (dirichletTwist χ.primitiveCharacter t)`. -/
theorem isPretentious_dirichletTwist_primitiveCharacter_iff {q : ℕ} (hq : q ≠ 0)
    (χ : DirichletCharacter ℂ q) (t : ℝ) (f : ℕ → ℂ) :
    IsPretentious f (dirichletTwist χ t) ↔
      IsPretentious f (dirichletTwist χ.primitiveCharacter t) := by
  simpa only [DirichletCharacter.changeLevel_primitiveCharacter] using
    isPretentious_dirichletTwist_changeLevel_iff hq χ.conductor_dvd_level χ.primitiveCharacter t f

/-- If `f` is pretentious to a function `g` with `‖g p‖ ≤ 1` on primes, then
$\sum_{n=0}^\infty \|f(n)\| = \infty$. -/
theorem not_summable_norm_of_isPretentious {f g : ℕ → ℂ}
    (hg : ∀ p : ℕ, p.Prime → ‖g p‖ ≤ 1) (hpret : IsPretentious f g) :
    ¬ Summable (fun n : ℕ ↦ ‖f n‖) := by
  intro hsum
  refine Nat.Primes.not_summable_one_div
    ((hpret.add (hsum.comp_injective Subtype.val_injective)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun p ↦ ?_)
  have hp1 : (1 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast p.property.one_lt.le
  have hre : (f p.val * starRingEnd ℂ (g p.val)).re ≤ ‖f p.val‖ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hg p.val p.property) (norm_nonneg _)
  have hdiv1 : (1 - ‖f p.val‖) / (p.val : ℝ) ≤
      (1 - (f p.val * starRingEnd ℂ (g p.val)).re) / (p.val : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg p.val)
  have hsplit : 1 / (p.val : ℝ) = (1 - ‖f p.val‖) / (p.val : ℝ) + ‖f p.val‖ / (p.val : ℝ) := by ring
  change 1 / (p.val : ℝ) ≤ (1 - (f p.val * starRingEnd ℂ (g p.val)).re) / (p.val : ℝ) + ‖f p.val‖
  linarith [div_le_self (norm_nonneg (f p.val)) hp1]

/-- If `f` is pretentious to a function `g` with `‖g p‖ ≤ 1` on primes, then for every `B : ℝ`
there exists `H ≥ 1` such that $B \le \sum_{j=1}^H \|f(j)\|$. -/
theorem exists_sum_Icc_norm_ge_of_isPretentious {f g : ℕ → ℂ}
    (hg : ∀ p : ℕ, p.Prime → ‖g p‖ ≤ 1) (hpret : IsPretentious f g) (B : ℝ) :
    ∃ H : ℕ, 1 ≤ H ∧ B ≤ ∑ j ∈ Finset.Icc 1 H, ‖f j‖ := by
  have htend : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ‖f n‖) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun n ↦ norm_nonneg (f n)).mp
      (not_summable_norm_of_isPretentious hg hpret)
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp htend (B + ‖f 0‖)
  let H := max N 1
  have hle := hN (H + 1) ((le_max_left N 1).trans (Nat.le_add_right H 1))
  have hrange : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), ‖f j‖ =
      ‖f 0‖ + ∑ j ∈ Finset.Icc 1 n, ‖f j‖ := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), add_assoc]
  exact ⟨H, le_max_right N 1, by linarith [hrange H]⟩

end LevelChangeAndNormDivergence

/-! ### Logarithmic two-point correlations -/

section LogCorrelationSum

/-- The logarithmic two-point correlation sum
$\sum_{1 \le n \le x} \frac{f(n) \overline{f(n + h)}}{n}$ of $f : \mathbb{N} \to \mathbb{C}$ at
shift $h \in \mathbb{N}$ up to $x \in \mathbb{R}$. -/
noncomputable def logCorrelationSum (f : ℕ → ℂ) (h : ℕ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * starRingEnd ℂ (f (n + h)) / (n : ℂ)

theorem logCorrelationSum_def (f : ℕ → ℂ) (h : ℕ) (x : ℝ) :
    logCorrelationSum f h x =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * starRingEnd ℂ (f (n + h)) / (n : ℂ) := rfl

@[simp]
theorem logCorrelationSum_of_lt_one (f : ℕ → ℂ) (h : ℕ) {x : ℝ} (hx : x < 1) :
    logCorrelationSum f h x = 0 := by
  have hfl : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx
  simp [logCorrelationSum, hfl]

/-- Trivial harmonic upper bound on `‖logCorrelationSum f h x‖` when `f` is `1`-bounded. -/
theorem norm_logCorrelationSum_le {f : ℕ → ℂ} (hf : ∀ n : ℕ, ‖f n‖ ≤ 1) (h : ℕ) (x : ℝ) :
    ‖logCorrelationSum f h x‖ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) / n := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  rw [norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_mul_conj_le_one (hf n) (hf (n + h))) (Nat.cast_nonneg n)

end LogCorrelationSum

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Non-vacuity witness for `Pretentious.IsPretentious`: `1` is pretentious to itself. -/
theorem isPretentious_one_one : IsPretentious (fun _ : ℕ ↦ 1) (fun _ : ℕ ↦ 1) :=
  summable_zero.congr fun _ ↦ by simp

/-- Non-tautology witness for `Pretentious.IsPretentious`: `1` is not pretentious to `-1`, since
$\sum_p \frac{2}{p} = \infty$. -/
theorem not_isPretentious_one_neg_one : ¬ IsPretentious (fun _ : ℕ ↦ 1) (fun _ : ℕ ↦ -1) := by
  intro h
  refine Nat.Primes.not_summable_one_div ((h.mul_left (1 / 2 : ℝ)).congr fun p ↦ ?_)
  simp only [one_mul, map_neg, map_one, Complex.neg_re, Complex.one_re, sub_neg_eq_add]; ring

/-- Every Archimedean twist `Pretentious.archTwist t` is pretentious to itself. -/
theorem isPretentious_archTwist_self (t : ℝ) : IsPretentious (archTwist t) (archTwist t) :=
  summable_zero.congr fun p ↦ by
    rw [re_mul_conj_self_eq_one (norm_archTwist_of_ne_zero t p.property.ne_zero)]; simp

end Witnesses

end Pretentious
