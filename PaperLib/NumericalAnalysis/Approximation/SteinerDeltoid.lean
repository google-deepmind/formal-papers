module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Generalized $A_2$ Chebyshev Polynomials and the Steiner Deltoid

This module develops the algebraic, spectral, geometric, and dynamical theory of the normalized
$A_2$ exponential invariant $\varphi_1(\theta_1, \theta_2)$, the compact three-cusped Steiner
deltoid region $\Delta \subset \mathbb{C}$, the bivariate $A_2$ Chebyshev polynomials
$F_m(x, y)$, and their conjugate-slice specializations $f_m(z) = F_m(z, \bar{z})$.

We prove the Newton--Waring power-sum formula, complex bivariate and real torus functional
equations, hyperbolic diagonal evaluation, semigroup composition laws, the three-way equivalence
characterizing $\Delta$ via unit-circle roots of the spectral cubic
$Q_z(T) = T^3 - 3z T^2 + 3\bar{z} T - 1$ and nonnegativity of Steiner's quartic discriminant
$D(z) = 1 - 6\|z\|^2 + 8\,\mathrm{Re}(z^3) - 3\|z\|^4$, the conjugate-reciprocal root splitting
outside $\Delta$, sharp inscribed and circumscribed discs with three cube-root-of-unity cusps,
complete forward and backward invariance of $\Delta$ under $f_m$ ($m \ge 1$), non-vanishing and
exponential escape on $\mathbb{C} \setminus \Delta$, and quantitative growth bounds.

## Main declarations

* `Complex.a2Cosine`: the normalized $A_2$ exponential invariant
  $\varphi_1(\theta_1, \theta_2) = (e^{2\pi i\theta_1} + e^{-2\pi i\theta_2} +
  e^{2\pi i(\theta_2 - \theta_1)}) / 3$ on $\mathbb{C} \times \mathbb{C}$.
* `Complex.steinerDeltoid`: the Steiner deltoid region
  $\Delta = \{\varphi_1(\theta_1, \theta_2) : (\theta_1, \theta_2) \in \mathbb{R}^2\} \subset
  \mathbb{C}$, with `Complex.isCompact_steinerDeltoid` and `Complex.isClosed_steinerDeltoid`.
* `Complex.chebyshevA2Bivar`, `Complex.chebyshevA2MvPoly`, `Complex.chebyshevA2`: bivariate $A_2$
  Chebyshev maps $F_m(x, y)$, their polynomial representatives in `MvPolynomial (Fin 2) ℂ`, and
  the conjugate slice $f_m(z) = F_m(z, \bar{z})$.
* `Complex.chebyshevA2Bivar_eq_power_sum`, `Complex.chebyshevA2Bivar_a2Cosine`,
  `Complex.chebyshevA2_a2Cosine_real`, `Complex.chebyshevA2_hyperbolic`,
  `Complex.chebyshevA2Bivar_comp`, `Complex.chebyshevA2_comp`: Newton--Waring power-sum identity,
  functional equations, hyperbolic diagonal formula, and semigroup composition laws.
* `Complex.steinerCubic`, `Complex.steinerDiscriminant`,
  `Complex.mem_steinerDeltoid_iff_forall_root_norm_eq_one`,
  `Complex.exists_roots_steinerCubic_of_notMem_steinerDeltoid`,
  `Complex.mem_steinerDeltoid_iff_steinerDiscriminant_nonneg`: spectral cubic, quartic
  discriminant, unit-circle root and quartic characterizations of $\Delta$, and root factorization
  outside $\Delta$.
* `Complex.mem_steinerDeltoid_of_norm_le_one_third`,
  `Complex.neg_ofReal_notMem_steinerDeltoid_of_one_third_lt`,
  `Complex.norm_le_one_of_mem_steinerDeltoid`, `Complex.mem_steinerDeltoid_and_norm_eq_one_iff`,
  `Complex.chebyshevA2_mem_steinerDeltoid_iff`, `Complex.image_chebyshevA2_steinerDeltoid`,
  `Complex.chebyshevA2_ne_zero_of_notMem_steinerDeltoid`,
  `Complex.tendsto_norm_chebyshevA2_atTop_of_notMem_steinerDeltoid`,
  `Complex.norm_chebyshevA2_le_four_pow`,
  `Complex.seven_pow_sub_two_div_three_le_norm_chebyshevA2`: sharp inscribed and circumscribed
  discs, complete invariance of $\Delta$, exterior non-vanishing and escape, and quantitative
  bounds.

## References

* Nurgül Gökgöz, *Generalized Chebyshev acceleration on the unit disc*, arXiv:2512.18848 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace Complex

private lemma nat_ind3 (P : ℕ → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (hstep : ∀ m, P m → P (m + 1) → P (m + 2) → P (m + 3)) (m : ℕ) : P m := by
  suffices hall : ∀ n, P n ∧ P (n + 1) ∧ P (n + 2) from (hall m).1
  intro n
  induction n with
  | zero => exact ⟨h0, h1, h2⟩
  | succ k ih => exact ⟨ih.2.1, ih.2.2, hstep k ih.1 ih.2.1 ih.2.2⟩

private lemma star_exp_eq (z : ℂ) : star (exp z) = exp (star z) := by
  simpa only [Complex.star_def] using (Complex.exp_conj z).symm

private lemma star_ofReal_eq (r : ℝ) : star (r : ℂ) = r := by
  rw [Complex.star_def, conj_ofReal]

private lemma star_I_eq : star (I : ℂ) = -I := by
  rw [Complex.star_def, conj_I]

private lemma mul_star_self (z : ℂ) : z * star z = (‖z‖ : ℂ) ^ 2 := by
  rw [Complex.star_def, mul_conj']

/-! ### Normalized $A_2$ exponential invariant and the Steiner deltoid -/

/-- The normalized $A_2$ exponential invariant
$\varphi_1(\theta_1, \theta_2) = (e^{2\pi i\theta_1} + e^{-2\pi i\theta_2} +
e^{2\pi i(\theta_2 - \theta_1)}) / 3$ on $\mathbb{C} \times \mathbb{C}$. -/
noncomputable def a2Cosine (θ : ℂ × ℂ) : ℂ :=
  (exp (2 * Real.pi * I * θ.1) + exp (-2 * Real.pi * I * θ.2) +
    exp (2 * Real.pi * I * (θ.2 - θ.1))) / 3

/-- Explicit formula for `Complex.a2Cosine`. -/
theorem a2Cosine_def (θ : ℂ × ℂ) :
    a2Cosine θ =
      (exp (2 * Real.pi * I * θ.1) + exp (-2 * Real.pi * I * θ.2) +
        exp (2 * Real.pi * I * (θ.2 - θ.1))) / 3 := by
  rfl

/-- At the origin $(0, 0)$, the normalized $A_2$ exponential invariant evaluates to $1$. -/
@[simp, grind =]
theorem a2Cosine_zero : a2Cosine 0 = 1 := by
  norm_num [a2Cosine]

/-- On $\mathbb{R}^2$, negating the angle pair conjugates `Complex.a2Cosine`:
$\varphi_1(-\theta_1, -\theta_2) = \overline{\varphi_1(\theta_1, \theta_2)}$. -/
theorem a2Cosine_neg_real (θ₁ θ₂ : ℝ) :
    a2Cosine (-(θ₁ : ℂ), -(θ₂ : ℂ)) = star (a2Cosine (θ₁, θ₂)) := by
  rw [a2Cosine_def, a2Cosine_def]
  have h3 : star (3 : ℂ) = 3 := by simp
  rw [star_div₀, h3, star_add, star_add, star_exp_eq, star_exp_eq, star_exp_eq]
  congr 2
  · congr 1
    · congr 1
      simp only [star_mul, star_ofReal_eq, star_I_eq, star_ofNat]
      ring
    · congr 1
      simp only [star_mul, star_neg, star_ofReal_eq, star_I_eq, star_ofNat]
      ring
  · congr 1
    simp only [star_mul, star_sub, star_ofReal_eq, star_I_eq, star_ofNat]
    ring

/-- Along the imaginary diagonal $\theta = (\alpha / (2\pi i), \alpha / (2\pi i))$ with
$\alpha \in \mathbb{R}$, `Complex.a2Cosine` evaluates to the real hyperbolic average
$(e^\alpha + e^{-\alpha} + 1) / 3$. -/
theorem a2Cosine_hyperbolic (α : ℝ) :
    a2Cosine ((α : ℂ) / (2 * Real.pi * I), (α : ℂ) / (2 * Real.pi * I)) =
      ((Real.exp α + Real.exp (-α) + 1 : ℝ) : ℂ) / 3 := by
  have hpi : (2 : ℂ) * Real.pi * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have h1 : (2 : ℂ) * Real.pi * I * ((α : ℂ) / (2 * Real.pi * I)) = α := mul_div_cancel₀ _ hpi
  have h2 : (-2 : ℂ) * Real.pi * I * ((α : ℂ) / (2 * Real.pi * I)) = -(α : ℂ) := by
    calc
      (-2 : ℂ) * Real.pi * I * ((α : ℂ) / (2 * Real.pi * I))
        = -((2 : ℂ) * Real.pi * I * ((α : ℂ) / (2 * Real.pi * I))) := by ring
      _ = -(α : ℂ) := by rw [h1]
  rw [a2Cosine_def]
  simp only [h1, h2, sub_self, mul_zero, exp_zero]
  rw [← ofReal_neg, ← ofReal_exp, ← ofReal_exp]
  push_cast
  rfl

/-- The Steiner deltoid region $\Delta = \{\varphi_1(\theta_1, \theta_2) : (\theta_1, \theta_2) \in
\mathbb{R}^2\} \subset \mathbb{C}$. -/
def steinerDeltoid : Set ℂ := {z : ℂ | ∃ θ : ℝ × ℝ, a2Cosine (θ.1, θ.2) = z}

/-- Explicit range definition of `Complex.steinerDeltoid`. -/
theorem steinerDeltoid_def :
    steinerDeltoid = Set.range fun θ : ℝ × ℝ ↦ a2Cosine (θ.1, θ.2) := by
  rfl

/-- Membership characterization for `Complex.steinerDeltoid`. -/
theorem mem_steinerDeltoid_iff {z : ℂ} :
    z ∈ steinerDeltoid ↔ ∃ θ₁ θ₂ : ℝ, a2Cosine (θ₁, θ₂) = z := by
  rw [steinerDeltoid_def, Set.mem_range, Prod.exists]

/-- Every real-angle value of `Complex.a2Cosine` belongs to `Complex.steinerDeltoid`. -/
@[simp]
theorem a2Cosine_ofReal_mem_steinerDeltoid (θ₁ θ₂ : ℝ) :
    a2Cosine (θ₁, θ₂) ∈ steinerDeltoid :=
  ⟨(θ₁, θ₂), rfl⟩

/-- The cusp $1$ belongs to `Complex.steinerDeltoid`. -/
@[simp]
theorem one_mem_steinerDeltoid : (1 : ℂ) ∈ steinerDeltoid := by
  refine mem_steinerDeltoid_iff.mpr ⟨0, 0, ?_⟩
  rw [ofReal_zero, Prod.mk_zero_zero, a2Cosine_zero]

/-- The origin $0$ belongs to `Complex.steinerDeltoid`. -/
@[simp]
theorem zero_mem_steinerDeltoid : (0 : ℂ) ∈ steinerDeltoid := by
  refine mem_steinerDeltoid_iff.mpr ⟨0, 1 / 3, ?_⟩
  rw [a2Cosine_def]
  simp only [ofReal_zero, mul_zero, exp_zero, sub_zero]
  have hcos : exp ((2 * Real.pi / 3 : ℝ) * I) + exp (-((2 * Real.pi / 3 : ℝ) * I)) =
      2 * (Real.cos (2 * Real.pi / 3) : ℂ) := by
    rw [ofReal_cos, Complex.cos, neg_mul]
    ring
  have hexp1 : exp (-2 * (Real.pi : ℂ) * I * ((1 / 3 : ℝ) : ℂ)) =
      exp (-((2 * Real.pi / 3 : ℝ) * I)) := by
    congr 1; push_cast; ring
  have hexp2 : exp (2 * (Real.pi : ℂ) * I * ((1 / 3 : ℝ) : ℂ)) =
      exp ((2 * Real.pi / 3 : ℝ) * I) := by
    congr 1; push_cast; ring
  have hval : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    have hsplit : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
    rw [hsplit, Real.cos_pi_sub, Real.cos_pi_div_three]
  rw [hexp1, hexp2]
  calc
    (1 + exp (-((2 * Real.pi / 3 : ℝ) * I)) + exp ((2 * Real.pi / 3 : ℝ) * I)) / 3
      = (1 + (exp ((2 * Real.pi / 3 : ℝ) * I) + exp (-((2 * Real.pi / 3 : ℝ) * I)))) / 3 := by ring
    _ = (1 + 2 * (Real.cos (2 * Real.pi / 3) : ℂ)) / 3 := by rw [hcos]
    _ = 0 := by rw [hval]; push_cast; norm_num

/-- `Complex.steinerDeltoid` is invariant under complex conjugation. -/
@[grind =]
theorem star_mem_steinerDeltoid_iff {z : ℂ} :
    star z ∈ steinerDeltoid ↔ z ∈ steinerDeltoid := by
  have haux : ∀ w : ℂ, w ∈ steinerDeltoid → star w ∈ steinerDeltoid := by
    intro w hw
    rcases mem_steinerDeltoid_iff.mp hw with ⟨θ₁, θ₂, rfl⟩
    refine mem_steinerDeltoid_iff.mpr ⟨-θ₁, -θ₂, ?_⟩
    simpa only [ofReal_neg] using a2Cosine_neg_real θ₁ θ₂
  exact ⟨fun h ↦ star_star z ▸ haux (star z) h, haux z⟩

private lemma exp_two_pi_I_add_int (x : ℝ) (n : ℤ) :
    exp (2 * Real.pi * I * ((x : ℂ) + n)) = exp (2 * Real.pi * I * x) := by
  have h : (2 : ℂ) * Real.pi * I * ((x : ℂ) + n) =
      2 * Real.pi * I * x + n * (2 * Real.pi * I) := by ring
  rw [h, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

private lemma a2Cosine_add_int (θ₁ θ₂ : ℝ) (n₁ n₂ : ℤ) :
    a2Cosine (↑(θ₁ + n₁), ↑(θ₂ + n₂)) = a2Cosine (θ₁, θ₂) := by
  rw [a2Cosine_def, a2Cosine_def]
  have h1 : exp (2 * Real.pi * I * ↑(θ₁ + n₁)) = exp (2 * Real.pi * I * θ₁) := by
    push_cast
    exact exp_two_pi_I_add_int θ₁ n₁
  have h2 : exp (-2 * Real.pi * I * ↑(θ₂ + n₂)) = exp (-2 * Real.pi * I * θ₂) := by
    have heq : (-2 : ℂ) * Real.pi * I * ↑(θ₂ + n₂) =
        2 * Real.pi * I * (((-θ₂ : ℝ) : ℂ) + (-n₂ : ℤ)) := by push_cast; ring
    have heq' : (-2 : ℂ) * Real.pi * I * θ₂ = 2 * Real.pi * I * ((-θ₂ : ℝ) : ℂ) := by
      push_cast; ring
    rw [heq, exp_two_pi_I_add_int (-θ₂) (-n₂), heq']
  have h3 : exp (2 * Real.pi * I * ((↑(θ₂ + n₂) : ℂ) - ↑(θ₁ + n₁))) =
      exp (2 * Real.pi * I * ((θ₂ : ℂ) - θ₁)) := by
    have heq : ((↑(θ₂ + n₂) : ℂ) - ↑(θ₁ + n₁)) =
        (((θ₂ - θ₁ : ℝ) : ℂ) + (n₂ - n₁ : ℤ)) := by push_cast; ring
    have heq' : ((θ₂ - θ₁ : ℝ) : ℂ) = (θ₂ : ℂ) - θ₁ := by push_cast; rfl
    rw [heq, exp_two_pi_I_add_int (θ₂ - θ₁) (n₂ - n₁), heq']
  rw [h1, h2, h3]

/-- The Steiner deltoid $\Delta \subset \mathbb{C}$ is compact. -/
theorem isCompact_steinerDeltoid : IsCompact steinerDeltoid := by
  have hEq : steinerDeltoid =
      (fun θ : ℝ × ℝ ↦ a2Cosine (θ.1, θ.2)) '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    ext z
    simp only [mem_steinerDeltoid_iff, Set.mem_image, Set.mem_prod, Set.mem_Icc, Prod.exists]
    constructor
    · rintro ⟨θ₁, θ₂, rfl⟩
      refine ⟨Int.fract θ₁, Int.fract θ₂,
        ⟨⟨Int.fract_nonneg θ₁, (Int.fract_lt_one θ₁).le⟩,
          ⟨Int.fract_nonneg θ₂, (Int.fract_lt_one θ₂).le⟩⟩, ?_⟩
      have h1 : Int.fract θ₁ + (⌊θ₁⌋ : ℝ) = θ₁ := Int.fract_add_floor θ₁
      have h2 : Int.fract θ₂ + (⌊θ₂⌋ : ℝ) = θ₂ := Int.fract_add_floor θ₂
      simpa only [h1, h2] using (a2Cosine_add_int (Int.fract θ₁) (Int.fract θ₂) ⌊θ₁⌋ ⌊θ₂⌋).symm
    · rintro ⟨θ₁, θ₂, -, rfl⟩
      exact ⟨θ₁, θ₂, rfl⟩
  rw [hEq]
  refine (isCompact_Icc.prod isCompact_Icc).image ?_
  unfold a2Cosine
  fun_prop

/-- The Steiner deltoid $\Delta \subset \mathbb{C}$ is closed. -/
theorem isClosed_steinerDeltoid : IsClosed steinerDeltoid :=
  isCompact_steinerDeltoid.isClosed

/-! ### Bivariate $A_2$ Chebyshev polynomials and conjugate slice -/

/-- The bivariate $A_2$ Chebyshev family $F_m(x, y)$ defined recursively by $F_0 = 1$, $F_1 = x$,
$F_2 = 3x^2 - 2y$, and $F_{m+3} = 3x F_{m+2} - 3y F_{m+1} + F_m$. -/
def chebyshevA2Bivar : ℕ → ℂ → ℂ → ℂ
  | 0, _, _ => 1
  | 1, x, _ => x
  | 2, x, y => 3 * x ^ 2 - 2 * y
  | m + 3, x, y =>
      3 * x * chebyshevA2Bivar (m + 2) x y - 3 * y * chebyshevA2Bivar (m + 1) x y +
        chebyshevA2Bivar m x y

@[simp, grind =]
theorem chebyshevA2Bivar_zero (x y : ℂ) : chebyshevA2Bivar 0 x y = 1 := by
  rfl

@[simp, grind =]
theorem chebyshevA2Bivar_one (x y : ℂ) : chebyshevA2Bivar 1 x y = x := by
  rfl

@[simp, grind =]
theorem chebyshevA2Bivar_two (x y : ℂ) : chebyshevA2Bivar 2 x y = 3 * x ^ 2 - 2 * y := by
  rfl

/-- Three-term recurrence for `Complex.chebyshevA2Bivar`. -/
theorem chebyshevA2Bivar_add_three (m : ℕ) (x y : ℂ) :
    chebyshevA2Bivar (m + 3) x y =
      3 * x * chebyshevA2Bivar (m + 2) x y - 3 * y * chebyshevA2Bivar (m + 1) x y +
        chebyshevA2Bivar m x y := by
  rfl

/-- Explicit degree-$3$ formula $F_3(x, y) = 9x^3 - 9xy + 1$. -/
theorem chebyshevA2Bivar_three (x y : ℂ) :
    chebyshevA2Bivar 3 x y = 9 * x ^ 3 - 9 * x * y + 1 := by
  rw [chebyshevA2Bivar_add_three 0 x y, chebyshevA2Bivar_two, chebyshevA2Bivar_one,
    chebyshevA2Bivar_zero]
  ring

/-- Normalization $F_m(1, 1) = 1$ for every $m \in \mathbb{N}$. -/
@[simp, grind =]
theorem chebyshevA2Bivar_one_one (m : ℕ) : chebyshevA2Bivar m 1 1 = 1 := by
  refine nat_ind3 (fun n ↦ chebyshevA2Bivar n 1 1 = 1) rfl rfl (by norm_num)
    (fun k hk0 hk1 hk2 ↦ ?_) m
  rw [chebyshevA2Bivar_add_three, hk2, hk1, hk0]
  ring

/-- Conjugation equivariance $\overline{F_m(x, y)} = F_m(\bar{x}, \bar{y})$. -/
@[grind =]
theorem star_chebyshevA2Bivar (m : ℕ) (x y : ℂ) :
    star (chebyshevA2Bivar m x y) = chebyshevA2Bivar m (star x) (star y) := by
  refine nat_ind3 (fun n ↦ star (chebyshevA2Bivar n x y) = chebyshevA2Bivar n (star x) (star y))
    (by simp) (by simp) (by simp) (fun k hk0 hk1 hk2 ↦ ?_) m
  rw [chebyshevA2Bivar_add_three, chebyshevA2Bivar_add_three]
  simp only [star_add, star_sub, star_mul, star_ofNat, hk0, hk1, hk2]
  ring

/-- Polynomial representative of $F_m$ in `MvPolynomial (Fin 2) ℂ`. -/
noncomputable def chebyshevA2MvPoly : ℕ → MvPolynomial (Fin 2) ℂ
  | 0 => 1
  | 1 => MvPolynomial.X 0
  | 2 => 3 * MvPolynomial.X 0 ^ 2 - 2 * MvPolynomial.X 1
  | m + 3 =>
      3 * MvPolynomial.X 0 * chebyshevA2MvPoly (m + 2) -
        3 * MvPolynomial.X 1 * chebyshevA2MvPoly (m + 1) + chebyshevA2MvPoly m

@[simp, grind =]
theorem chebyshevA2MvPoly_zero : chebyshevA2MvPoly 0 = 1 := by
  rfl

@[simp, grind =]
theorem chebyshevA2MvPoly_one : chebyshevA2MvPoly 1 = MvPolynomial.X 0 := by
  rfl

@[simp, grind =]
theorem chebyshevA2MvPoly_two :
    chebyshevA2MvPoly 2 = 3 * MvPolynomial.X 0 ^ 2 - 2 * MvPolynomial.X 1 := by
  rfl

/-- Three-term recurrence for `Complex.chebyshevA2MvPoly`. -/
theorem chebyshevA2MvPoly_add_three (m : ℕ) :
    chebyshevA2MvPoly (m + 3) =
      3 * MvPolynomial.X 0 * chebyshevA2MvPoly (m + 2) -
        3 * MvPolynomial.X 1 * chebyshevA2MvPoly (m + 1) + chebyshevA2MvPoly m := by
  rfl

/-- Evaluating `Complex.chebyshevA2MvPoly m` at `![x, y]` recovers
`Complex.chebyshevA2Bivar m x y`. -/
@[simp, grind =]
theorem eval_chebyshevA2MvPoly (m : ℕ) (x y : ℂ) :
    MvPolynomial.eval ![x, y] (chebyshevA2MvPoly m) = chebyshevA2Bivar m x y := by
  refine nat_ind3
    (fun n ↦ MvPolynomial.eval ![x, y] (chebyshevA2MvPoly n) = chebyshevA2Bivar n x y)
    (by simp) (by simp) (by simp) (fun k hk0 hk1 hk2 ↦ ?_) m
  simp only [chebyshevA2MvPoly_add_three, chebyshevA2Bivar_add_three, map_add, map_sub, map_mul,
    map_ofNat, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, hk0, hk1, hk2]

/-- The conjugate-slice $A_2$ Chebyshev map $f_m(z) = F_m(z, \bar{z})$ on $\mathbb{C}$. -/
def chebyshevA2 (m : ℕ) (z : ℂ) : ℂ := chebyshevA2Bivar m z (star z)

/-- Explicit definition of `Complex.chebyshevA2`. -/
theorem chebyshevA2_def (m : ℕ) (z : ℂ) : chebyshevA2 m z = chebyshevA2Bivar m z (star z) := by
  rfl

@[simp, grind =]
theorem chebyshevA2_zero (z : ℂ) : chebyshevA2 0 z = 1 := by
  rfl

@[simp, grind =]
theorem chebyshevA2_one_left (z : ℂ) : chebyshevA2 1 z = z := by
  rfl

@[simp, grind =]
theorem chebyshevA2_two (z : ℂ) : chebyshevA2 2 z = 3 * z ^ 2 - 2 * star z := by
  rfl

/-- Explicit degree-$3$ conjugate-slice formula $f_3(z) = 9z^3 - 9z\bar{z} + 1$. -/
theorem chebyshevA2_three (z : ℂ) : chebyshevA2 3 z = 9 * z ^ 3 - 9 * z * star z + 1 :=
  chebyshevA2Bivar_three z (star z)

/-- Three-term recurrence for `Complex.chebyshevA2`. -/
theorem chebyshevA2_add_three (m : ℕ) (z : ℂ) :
    chebyshevA2 (m + 3) z =
      3 * z * chebyshevA2 (m + 2) z - 3 * star z * chebyshevA2 (m + 1) z + chebyshevA2 m z := by
  rfl

/-- Every $A_2$ Chebyshev map $f_m$ fixes the cusp $1$. -/
@[simp, grind =]
theorem chebyshevA2_one (m : ℕ) : chebyshevA2 m 1 = 1 := by
  simp [chebyshevA2_def]

/-- Conjugation equivariance $\overline{f_m(z)} = f_m(\bar{z})$ of `Complex.chebyshevA2`. -/
@[grind =]
theorem star_chebyshevA2 (m : ℕ) (z : ℂ) : star (chebyshevA2 m z) = chebyshevA2 m (star z) := by
  rw [chebyshevA2_def, star_chebyshevA2Bivar, chebyshevA2_def, star_star]

/-! ### Newton--Waring power-sum formula, functional equations, and semigroup composition -/

/-- Newton--Waring power-sum identity for `Complex.chebyshevA2Bivar`: if $u + v + w = 3x$,
$uv + vw + wu = 3y$, and $uvw = 1$, then $F_m(x, y) = (u^m + v^m + w^m) / 3$. -/
theorem chebyshevA2Bivar_eq_power_sum (m : ℕ) {x y u v w : ℂ}
    (h₁ : u + v + w = 3 * x) (h₂ : u * v + v * w + w * u = 3 * y) (h₃ : u * v * w = 1) :
    chebyshevA2Bivar m x y = (u ^ m + v ^ m + w ^ m) / 3 := by
  refine nat_ind3 (fun n ↦ chebyshevA2Bivar n x y = (u ^ n + v ^ n + w ^ n) / 3)
    (by norm_num) ?_ ?_ (fun k hk0 hk1 hk2 ↦ ?_) m
  · rw [chebyshevA2Bivar_one, pow_one, pow_one, pow_one, h₁]
    ring
  · rw [chebyshevA2Bivar_two]
    linear_combination -((u + v + w + 3 * x) / 3) * h₁ + (2 / 3 : ℂ) * h₂
  · rw [chebyshevA2Bivar_add_three, hk2, hk1, hk0]
    linear_combination
      -(u ^ (k + 2) + v ^ (k + 2) + w ^ (k + 2)) / 3 * h₁ +
        (u ^ (k + 1) + v ^ (k + 1) + w ^ (k + 1)) / 3 * h₂ -
        (u ^ k + v ^ k + w ^ k) / 3 * h₃

/-- Complex bivariate functional equation $F_m(\varphi_1(\theta), \varphi_1(-\theta)) =
\varphi_1(m\theta)$ for all $\theta \in \mathbb{C} \times \mathbb{C}$ and $m \in \mathbb{N}$. -/
theorem chebyshevA2Bivar_a2Cosine (m : ℕ) (θ : ℂ × ℂ) :
    chebyshevA2Bivar m (a2Cosine θ) (a2Cosine (-θ)) = a2Cosine ((m : ℂ) * θ.1, (m : ℂ) * θ.2) := by
  let u : ℂ := exp (2 * Real.pi * I * θ.1)
  let v : ℂ := exp (-2 * Real.pi * I * θ.2)
  let w : ℂ := exp (2 * Real.pi * I * (θ.2 - θ.1))
  have h₁ : u + v + w = 3 * a2Cosine θ := by
    rw [a2Cosine_def]
    ring
  have h₂ : u * v + v * w + w * u = 3 * a2Cosine (-θ) := by
    have huv : u * v = exp (2 * Real.pi * I * (-θ.2 - -θ.1)) := by
      dsimp [u, v]
      rw [← exp_add]
      congr 1; ring
    have hvw : v * w = exp (2 * Real.pi * I * (-θ.1)) := by
      dsimp [v, w]
      rw [← exp_add]
      congr 1; ring
    have hwu : w * u = exp (-2 * Real.pi * I * (-θ.2)) := by
      dsimp [w, u]
      rw [← exp_add]
      congr 1; ring
    rw [a2Cosine_def, Prod.fst_neg, Prod.snd_neg, huv, hvw, hwu]
    ring
  have h₃ : u * v * w = 1 := by
    dsimp [u, v, w]
    rw [← exp_add, ← exp_add]
    have hexp0 : 2 * Real.pi * I * θ.1 + -2 * Real.pi * I * θ.2 +
        2 * Real.pi * I * (θ.2 - θ.1) = 0 := by ring
    rw [hexp0, exp_zero]
  rw [chebyshevA2Bivar_eq_power_sum m h₁ h₂ h₃, a2Cosine_def]
  have hu : u ^ m = exp (2 * Real.pi * I * ((m : ℂ) * θ.1)) := by
    dsimp [u]; rw [← exp_natCast_mul]; congr 1; ring
  have hv : v ^ m = exp (-2 * Real.pi * I * ((m : ℂ) * θ.2)) := by
    dsimp [v]; rw [← exp_natCast_mul]; congr 1; ring
  have hw : w ^ m = exp (2 * Real.pi * I * ((m : ℂ) * θ.2 - (m : ℂ) * θ.1)) := by
    dsimp [w]; rw [← exp_natCast_mul]; congr 1; ring
  rw [hu, hv, hw]

/-- Real torus functional equation $f_m(\varphi_1(\theta_1, \theta_2)) =
\varphi_1(m\theta_1, m\theta_2)$ for all $\theta_1, \theta_2 \in \mathbb{R}$ and $m \in
\mathbb{N}$. -/
theorem chebyshevA2_a2Cosine_real (m : ℕ) (θ₁ θ₂ : ℝ) :
    chebyshevA2 m (a2Cosine (θ₁, θ₂)) = a2Cosine (↑(m * θ₁), ↑(m * θ₂)) := by
  rw [chebyshevA2_def, ← a2Cosine_neg_real]
  have h := chebyshevA2Bivar_a2Cosine m ((θ₁ : ℂ), (θ₂ : ℂ))
  simpa [Prod.neg_mk, ofReal_mul, ofReal_natCast] using h

/-- Real hyperbolic evaluation formula
$f_m((e^\alpha + e^{-\alpha} + 1) / 3) = (e^{m\alpha} + e^{-m\alpha} + 1) / 3$ for all
$\alpha \in \mathbb{R}$ and $m \in \mathbb{N}$. -/
theorem chebyshevA2_hyperbolic (m : ℕ) (α : ℝ) :
    chebyshevA2 m (((Real.exp α + Real.exp (-α) + 1 : ℝ) : ℂ) / 3) =
      ((Real.exp (m * α) + Real.exp (-(m * α)) + 1 : ℝ) : ℂ) / 3 := by
  let t : ℂ := (α : ℂ) / (2 * Real.pi * I)
  have ht : ((Real.exp α + Real.exp (-α) + 1 : ℝ) : ℂ) / 3 = a2Cosine (t, t) :=
    (a2Cosine_hyperbolic α).symm
  have hstar : star (a2Cosine (t, t)) = a2Cosine (-t, -t) := by
    rw [← ht]
    have hneg : (-t, -t) = (((-α : ℝ) : ℂ) / (2 * Real.pi * I),
        ((-α : ℝ) : ℂ) / (2 * Real.pi * I)) := by
      dsimp [t]
      ext <;> push_cast <;> ring
    rw [hneg, a2Cosine_hyperbolic (-α), neg_neg]
    have h3 : star (3 : ℂ) = 3 := by simp
    rw [star_div₀, h3, star_ofReal_eq]
    push_cast
    ring
  rw [ht, chebyshevA2_def, hstar]
  have hfn := chebyshevA2Bivar_a2Cosine m (t, t)
  simp only [Prod.neg_mk] at hfn
  rw [hfn]
  have hmt : ((m : ℂ) * t, (m : ℂ) * t) =
      (((m * α : ℝ) : ℂ) / (2 * Real.pi * I), ((m * α : ℝ) : ℂ) / (2 * Real.pi * I)) := by
    dsimp [t]
    ext <;> push_cast <;> ring
  rw [hmt, a2Cosine_hyperbolic (m * α)]

private lemma exists_monic_deg_one_eq {q : Polynomial ℂ} (hm : q.Monic) (hd : q.natDegree = 1) :
    ∃ w : ℂ, q = Polynomial.X - Polynomial.C w := by
  refine ⟨-q.coeff 0, ?_⟩
  ext k
  rcases k with _ | _ | k
  · simp
  · have h1 : q.coeff 1 = 1 := by rw [← hd]; exact hm.leadingCoeff
    simp [h1]
  · rw [q.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp [Polynomial.coeff_X]

private lemma cubic_monic_and_natDegree (a b : ℂ) :
    (Polynomial.X ^ 3 - Polynomial.C a * Polynomial.X ^ 2 +
        Polynomial.C b * Polynomial.X - 1).Monic ∧
      (Polynomial.X ^ 3 - Polynomial.C a * Polynomial.X ^ 2 +
        Polynomial.C b * Polynomial.X - 1).natDegree = 3 := by
  let p : Polynomial ℂ :=
    Polynomial.X ^ 3 - Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X - 1
  have hc3 : p.coeff 3 = 1 := by
    dsimp [p]
    simp [Polynomial.coeff_one]
  have hdeg : p.natDegree = 3 := by
    refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_)
      (Polynomial.le_natDegree_of_ne_zero (hc3 ▸ one_ne_zero))
    dsimp [p]
    have hk3 : k ≠ 3 := by omega
    have hk2 : k ≠ 2 := by omega
    have hk1 : k ≠ 1 := by omega
    have hk0 : k ≠ 0 := by omega
    simp [Polynomial.coeff_one, Polynomial.coeff_X, hk3, hk2, hk1, hk0]
  have hmonic : p.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hc3]
  exact ⟨hmonic, hdeg⟩

private lemma exists_cubic_factorization (a b : ℂ) :
    ∃ u₁ u₂ u₃ : ℂ,
      Polynomial.X ^ 3 - Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X - 1 =
        (Polynomial.X - Polynomial.C u₁) * (Polynomial.X - Polynomial.C u₂) *
          (Polynomial.X - Polynomial.C u₃) := by
  let p : Polynomial ℂ :=
    Polynomial.X ^ 3 - Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X - 1
  obtain ⟨hp_monic, hp_deg⟩ := cubic_monic_and_natDegree a b
  have hp_dne : p.degree ≠ 0 := fun h0 ↦ by
    have hnd : p.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le
    dsimp [p] at hnd
    omega
  obtain ⟨u₁, hu₁⟩ := IsAlgClosed.exists_root p hp_dne
  obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.mpr hu₁
  have hlin₁_monic : (Polynomial.X - Polynomial.C u₁).Monic := Polynomial.monic_X_sub_C u₁
  have hlin₁_deg : (Polynomial.X - Polynomial.C u₁).natDegree = 1 :=
    Polynomial.natDegree_X_sub_C u₁
  have hq₁_monic : q₁.Monic := hlin₁_monic.of_mul_monic_left (hq₁ ▸ hp_monic)
  have hq₁_deg : q₁.natDegree = 2 := by
    have hdeg := hlin₁_monic.natDegree_mul hq₁_monic
    rw [← hq₁] at hdeg
    dsimp [p] at hdeg
    rw [hp_deg, hlin₁_deg] at hdeg
    omega
  have hq₁_dne : q₁.degree ≠ 0 := fun h0 ↦ by
    have hnd : q₁.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le
    omega
  obtain ⟨u₂, hu₂⟩ := IsAlgClosed.exists_root q₁ hq₁_dne
  obtain ⟨q₂, hq₂⟩ := Polynomial.dvd_iff_isRoot.mpr hu₂
  have hlin₂_monic : (Polynomial.X - Polynomial.C u₂).Monic := Polynomial.monic_X_sub_C u₂
  have hlin₂_deg : (Polynomial.X - Polynomial.C u₂).natDegree = 1 :=
    Polynomial.natDegree_X_sub_C u₂
  have hq₂_monic : q₂.Monic := hlin₂_monic.of_mul_monic_left (hq₂ ▸ hq₁_monic)
  have hq₂_deg : q₂.natDegree = 1 := by
    have hdeg := hlin₂_monic.natDegree_mul hq₂_monic
    rw [← hq₂, hq₁_deg, hlin₂_deg] at hdeg
    omega
  obtain ⟨u₃, rfl⟩ := exists_monic_deg_one_eq hq₂_monic hq₂_deg
  refine ⟨u₁, u₂, u₃, ?_⟩
  dsimp [p] at hq₁
  rw [hq₁, hq₂, mul_assoc]

private lemma cubic_eq_factors_iff {a b u₁ u₂ u₃ : ℂ} :
    Polynomial.X ^ 3 - Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X - 1 =
        (Polynomial.X - Polynomial.C u₁) * (Polynomial.X - Polynomial.C u₂) *
          (Polynomial.X - Polynomial.C u₃) ↔
      u₁ + u₂ + u₃ = a ∧ u₁ * u₂ + u₂ * u₃ + u₃ * u₁ = b ∧ u₁ * u₂ * u₃ = 1 := by
  have hexpand :
      (Polynomial.X - Polynomial.C u₁) * (Polynomial.X - Polynomial.C u₂) *
          (Polynomial.X - Polynomial.C u₃) =
        Polynomial.X ^ 3 - Polynomial.C (u₁ + u₂ + u₃) * Polynomial.X ^ 2 +
          Polynomial.C (u₁ * u₂ + u₂ * u₃ + u₃ * u₁) * Polynomial.X -
          Polynomial.C (u₁ * u₂ * u₃) := by
    simp only [map_add, map_mul]
    ring
  rw [hexpand]
  constructor
  · intro h
    have hc2 := congr_arg (fun p : Polynomial ℂ ↦ p.coeff 2) h
    have hc1 := congr_arg (fun p : Polynomial ℂ ↦ p.coeff 1) h
    have hc0 := congr_arg (fun p : Polynomial ℂ ↦ p.coeff 0) h
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_one,
      Polynomial.coeff_C] at hc2 hc1 hc0
    norm_num at hc2 hc1 hc0
    exact ⟨by linear_combination hc2, hc1.symm, hc0.symm⟩
  · rintro ⟨rfl, rfl, h₃⟩
    rw [h₃, map_one]

/-- Bivariate semigroup composition law
$F_m(F_k(x, y), F_k(y, x)) = F_{mk}(x, y)$ for all $m, k \in \mathbb{N}$ and $x, y \in
\mathbb{C}$. -/
theorem chebyshevA2Bivar_comp (m k : ℕ) (x y : ℂ) :
    chebyshevA2Bivar m (chebyshevA2Bivar k x y) (chebyshevA2Bivar k y x) =
      chebyshevA2Bivar (m * k) x y := by
  obtain ⟨u, v, w, hfac⟩ := exists_cubic_factorization (3 * x) (3 * y)
  obtain ⟨h₁, h₂, h₃⟩ := cubic_eq_factors_iff.mp hfac
  have hkx : chebyshevA2Bivar k x y = (u ^ k + v ^ k + w ^ k) / 3 :=
    chebyshevA2Bivar_eq_power_sum k h₁ h₂ h₃
  have h₁' : v * w + w * u + u * v = 3 * y := by linear_combination h₂
  have h₂' : (v * w) * (w * u) + (w * u) * (u * v) + (u * v) * (v * w) = 3 * x := by
    calc
      (v * w) * (w * u) + (w * u) * (u * v) + (u * v) * (v * w)
        = (u * v * w) * (u + v + w) := by ring
      _ = 1 * (3 * x) := by rw [h₃, h₁]
      _ = 3 * x := one_mul _
  have h₃' : (v * w) * (w * u) * (u * v) = 1 := by
    calc
      (v * w) * (w * u) * (u * v) = (u * v * w) ^ 2 := by ring
      _ = 1 := by rw [h₃, one_pow]
  have hky : chebyshevA2Bivar k y x = ((v * w) ^ k + (w * u) ^ k + (u * v) ^ k) / 3 :=
    chebyshevA2Bivar_eq_power_sum k h₁' h₂' h₃'
  have hU₁ : u ^ k + v ^ k + w ^ k = 3 * chebyshevA2Bivar k x y := by
    rw [hkx]; ring
  have hU₂ : u ^ k * v ^ k + v ^ k * w ^ k + w ^ k * u ^ k = 3 * chebyshevA2Bivar k y x := by
    rw [hky, mul_pow, mul_pow, mul_pow]; ring
  have hU₃ : u ^ k * v ^ k * w ^ k = 1 := by
    rw [← mul_pow, ← mul_pow, h₃, one_pow]
  rw [chebyshevA2Bivar_eq_power_sum m hU₁ hU₂ hU₃, chebyshevA2Bivar_eq_power_sum (m * k) h₁ h₂ h₃]
  simp only [← pow_mul, mul_comm k m]

/-- Conjugate-slice semigroup composition law $f_m(f_k(z)) = f_{mk}(z)$ for all $m, k \in
\mathbb{N}$ and $z \in \mathbb{C}$. -/
theorem chebyshevA2_comp (m k : ℕ) (z : ℂ) :
    chebyshevA2 m (chebyshevA2 k z) = chebyshevA2 (m * k) z := by
  rw [chebyshevA2_def, chebyshevA2_def k z, star_chebyshevA2Bivar, star_star, chebyshevA2Bivar_comp,
    chebyshevA2_def]

/-! ### Steiner spectral cubic and quartic discriminant -/

/-- The Steiner spectral cubic $Q_z(T) = T^3 - 3z T^2 + 3\bar{z} T - 1 \in \mathbb{C}[T]$. -/
noncomputable def steinerCubic (z : ℂ) : Polynomial ℂ :=
  Polynomial.X ^ 3 - Polynomial.C (3 * z) * Polynomial.X ^ 2 +
    Polynomial.C (3 * star z) * Polynomial.X - 1

/-- Explicit definition of `Complex.steinerCubic`. -/
theorem steinerCubic_def (z : ℂ) :
    steinerCubic z =
      Polynomial.X ^ 3 - Polynomial.C (3 * z) * Polynomial.X ^ 2 +
        Polynomial.C (3 * star z) * Polynomial.X - 1 := by
  rfl

/-- Pointwise evaluation of `Complex.steinerCubic z`. -/
@[simp, grind =]
theorem eval_steinerCubic (z u : ℂ) :
    (steinerCubic z).eval u = u ^ 3 - 3 * z * u ^ 2 + 3 * star z * u - 1 := by
  simp [steinerCubic_def]

/-- Steiner's quartic discriminant $D(z) = 1 - 6\|z\|^2 + 8\,\mathrm{Re}(z^3) - 3\|z\|^4$. -/
noncomputable def steinerDiscriminant (z : ℂ) : ℝ :=
  1 - 6 * ‖z‖ ^ 2 + 8 * (z ^ 3).re - 3 * ‖z‖ ^ 4

/-- Explicit formula for `Complex.steinerDiscriminant`. -/
theorem steinerDiscriminant_def (z : ℂ) :
    steinerDiscriminant z = 1 - 6 * ‖z‖ ^ 2 + 8 * (z ^ 3).re - 3 * ‖z‖ ^ 4 := by
  rfl

@[simp, grind =]
theorem steinerDiscriminant_zero : steinerDiscriminant 0 = 1 := by
  norm_num [steinerDiscriminant]

@[simp, grind =]
theorem steinerDiscriminant_one : steinerDiscriminant 1 = 0 := by
  norm_num [steinerDiscriminant]

@[grind =]
theorem steinerDiscriminant_star (z : ℂ) :
    steinerDiscriminant (star z) = steinerDiscriminant z := by
  rw [steinerDiscriminant_def, steinerDiscriminant_def, norm_star, ← star_pow]
  rfl

private lemma isRoot_steinerCubic_ne_zero {z u : ℂ} (hu : (steinerCubic z).IsRoot u) : u ≠ 0 := by
  rintro rfl
  rw [Polynomial.IsRoot.def, eval_steinerCubic] at hu
  norm_num at hu

private lemma isRoot_steinerCubic_inv_star {z u : ℂ} (hu : (steinerCubic z).IsRoot u) :
    (steinerCubic z).IsRoot (star u)⁻¹ := by
  have hu0 : u ≠ 0 := isRoot_steinerCubic_ne_zero hu
  have hsu0 : star u ≠ 0 := star_ne_zero.mpr hu0
  rw [Polynomial.IsRoot.def, eval_steinerCubic] at hu ⊢
  have hconj : (star u) ^ 3 - 3 * star z * (star u) ^ 2 + 3 * z * star u - 1 = 0 := by
    have h := congr_arg star hu
    simp only [star_sub, star_add, star_mul, star_pow, star_star, star_one, star_zero,
      star_ofNat] at h
    linear_combination h
  field_simp [hsu0]
  linear_combination -hconj

/-- Spectral-cubic characterization of `Complex.steinerDeltoid`: $z \in \Delta$ if and only if
every complex root of `Complex.steinerCubic z` lies on the unit circle $\|u\| = 1$. -/
theorem mem_steinerDeltoid_iff_forall_root_norm_eq_one {z : ℂ} :
    z ∈ steinerDeltoid ↔ ∀ u : ℂ, (steinerCubic z).IsRoot u → ‖u‖ = 1 := by
  constructor
  · intro hz u hu
    rcases mem_steinerDeltoid_iff.mp hz with ⟨θ₁, θ₂, rfl⟩
    let u₁ : ℂ := exp (2 * Real.pi * I * θ₁)
    let u₂ : ℂ := exp (-2 * Real.pi * I * θ₂)
    let u₃ : ℂ := exp (2 * Real.pi * I * ((θ₂ : ℂ) - θ₁))
    have hfac : steinerCubic (a2Cosine (θ₁, θ₂)) =
        (Polynomial.X - Polynomial.C u₁) * (Polynomial.X - Polynomial.C u₂) *
          (Polynomial.X - Polynomial.C u₃) := by
      rw [steinerCubic_def, cubic_eq_factors_iff]
      refine ⟨?_, ?_, ?_⟩
      · rw [a2Cosine_def]; dsimp [u₁, u₂, u₃]; ring
      · rw [← a2Cosine_neg_real, a2Cosine_def]
        have h12 : u₁ * u₂ = exp (2 * Real.pi * I * (-(θ₂ : ℂ) - -(θ₁ : ℂ))) := by
          dsimp [u₁, u₂]; rw [← exp_add]; congr 1; ring
        have h23 : u₂ * u₃ = exp (2 * Real.pi * I * -(θ₁ : ℂ)) := by
          dsimp [u₂, u₃]; rw [← exp_add]; congr 1; ring
        have h31 : u₃ * u₁ = exp (-2 * Real.pi * I * -(θ₂ : ℂ)) := by
          dsimp [u₃, u₁]; rw [← exp_add]; congr 1; ring
        rw [h12, h23, h31]; ring
      · dsimp [u₁, u₂, u₃]
        rw [← exp_add, ← exp_add]
        have h0 : 2 * Real.pi * I * (θ₁ : ℂ) + -2 * Real.pi * I * θ₂ +
            2 * Real.pi * I * ((θ₂ : ℂ) - θ₁) = 0 := by ring
        rw [h0, exp_zero]
    rw [Polynomial.IsRoot.def, hfac] at hu
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      mul_eq_zero, sub_eq_zero] at hu
    have hnorm_ofReal : ∀ r : ℝ, ‖exp ((r : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
    rcases hu with (rfl | rfl) | rfl
    · dsimp [u₁]
      have h : (2 : ℂ) * Real.pi * I * θ₁ = ((2 * Real.pi * θ₁ : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [h, hnorm_ofReal]
    · dsimp [u₂]
      have h : (-2 : ℂ) * Real.pi * I * θ₂ = ((-2 * Real.pi * θ₂ : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [h, hnorm_ofReal]
    · dsimp [u₃]
      have h : (2 : ℂ) * Real.pi * I * ((θ₂ : ℂ) - θ₁) =
          ((2 * Real.pi * (θ₂ - θ₁) : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [h, hnorm_ofReal]
  · intro hall
    obtain ⟨u₁, u₂, u₃, hfac⟩ := exists_cubic_factorization (3 * z) (3 * star z)
    have hsc : steinerCubic z =
        (Polynomial.X - Polynomial.C u₁) * (Polynomial.X - Polynomial.C u₂) *
          (Polynomial.X - Polynomial.C u₃) := by
      simpa only [steinerCubic_def] using hfac
    obtain ⟨h₁, _, h₃⟩ := cubic_eq_factors_iff.mp hfac
    have hu₁_norm : ‖u₁‖ = 1 := hall u₁ (by rw [Polynomial.IsRoot.def, hsc]; simp)
    have hu₂_norm : ‖u₂‖ = 1 := hall u₂ (by rw [Polynomial.IsRoot.def, hsc]; simp)
    let θ₁ : ℝ := arg u₁ / (2 * Real.pi)
    let θ₂ : ℝ := -arg u₂ / (2 * Real.pi)
    have hpi : (2 : ℂ) * Real.pi ≠ 0 :=
      mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hu₁_eq : exp (2 * Real.pi * I * θ₁) = u₁ := by
      have he : (2 : ℂ) * Real.pi * I * θ₁ = (arg u₁ : ℂ) * I := by
        dsimp [θ₁]; push_cast; field_simp [hpi]
      rw [he]
      simpa [hu₁_norm] using norm_mul_exp_arg_mul_I u₁
    have hu₂_eq : exp (-2 * Real.pi * I * θ₂) = u₂ := by
      have he : (-2 : ℂ) * Real.pi * I * θ₂ = (arg u₂ : ℂ) * I := by
        dsimp [θ₂]; push_cast; field_simp [hpi]
      rw [he]
      simpa [hu₂_norm] using norm_mul_exp_arg_mul_I u₂
    have hu₃_eq : exp (2 * Real.pi * I * ((θ₂ : ℂ) - θ₁)) = u₃ := by
      have hprod : u₁ * u₂ * exp (2 * Real.pi * I * ((θ₂ : ℂ) - θ₁)) = 1 := by
        rw [← hu₁_eq, ← hu₂_eq, ← exp_add, ← exp_add]
        have h0 : 2 * Real.pi * I * (θ₁ : ℂ) + -2 * Real.pi * I * θ₂ +
            2 * Real.pi * I * ((θ₂ : ℂ) - θ₁) = 0 := by ring
        rw [h0, exp_zero]
      have hu12 : u₁ * u₂ ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at h₃
        exact zero_ne_one h₃
      exact mul_left_cancel₀ hu12 (hprod.trans h₃.symm)
    refine mem_steinerDeltoid_iff.mpr ⟨θ₁, θ₂, ?_⟩
    rw [a2Cosine_def, hu₁_eq, hu₂_eq, hu₃_eq, h₁]
    ring

/-- Conjugate-reciprocal root splitting outside `Complex.steinerDeltoid`: if $z \notin \Delta$,
then `Complex.steinerCubic z` factors as $(X - u_1)(X - \bar{u}_1^{-1})(X - u_3)$ for roots
$u_1, u_3 \in \mathbb{C}$ satisfying $\|u_1\| > 1$ and $\|u_3\| = 1$. -/
theorem exists_roots_steinerCubic_of_notMem_steinerDeltoid {z : ℂ} (hz : z ∉ steinerDeltoid) :
    ∃ u₁ u₃ : ℂ,
      1 < ‖u₁‖ ∧ ‖u₃‖ = 1 ∧
        steinerCubic z =
          (Polynomial.X - Polynomial.C u₁) * (Polynomial.X - Polynomial.C (star u₁)⁻¹) *
            (Polynomial.X - Polynomial.C u₃) := by
  have hex : ∃ u : ℂ, (steinerCubic z).IsRoot u ∧ ‖u‖ ≠ 1 := by
    by_contra! hall
    exact hz (mem_steinerDeltoid_iff_forall_root_norm_eq_one.mpr hall)
  rcases hex with ⟨u, hu_root, hu_ne⟩
  have hex_gt : ∃ u₁ : ℂ, (steinerCubic z).IsRoot u₁ ∧ 1 < ‖u₁‖ := by
    rcases lt_or_gt_of_ne hu_ne with hu_lt | hu_gt
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (isRoot_steinerCubic_ne_zero hu_root)
      refine ⟨(star u)⁻¹, isRoot_steinerCubic_inv_star hu_root, ?_⟩
      rw [norm_inv, norm_star]
      exact (one_lt_inv₀ hu_pos).mpr hu_lt
    · exact ⟨u, hu_root, hu_gt⟩
  rcases hex_gt with ⟨u₁, hu₁_root, hu₁_gt⟩
  let u₂ : ℂ := (star u₁)⁻¹
  have hu₂_root : (steinerCubic z).IsRoot u₂ := isRoot_steinerCubic_inv_star hu₁_root
  have hu₂_lt : ‖u₂‖ < 1 := by
    change ‖(star u₁)⁻¹‖ < 1
    rw [norm_inv, norm_star]
    exact inv_lt_one_of_one_lt₀ hu₁_gt
  have hu₁₂_ne : u₂ ≠ u₁ := by
    intro heq
    rw [heq] at hu₂_lt
    linarith
  obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.mpr hu₁_root
  obtain ⟨hp_monic_raw, hp_deg_raw⟩ := cubic_monic_and_natDegree (3 * z) (3 * star z)
  have hp_monic : (steinerCubic z).Monic := steinerCubic_def z ▸ hp_monic_raw
  have hp_deg : (steinerCubic z).natDegree = 3 := steinerCubic_def z ▸ hp_deg_raw
  have hlin₁_monic : (Polynomial.X - Polynomial.C u₁).Monic := Polynomial.monic_X_sub_C u₁
  have hq₁_monic : q₁.Monic := hlin₁_monic.of_mul_monic_left (hq₁ ▸ hp_monic)
  have hq₁_deg : q₁.natDegree = 2 := by
    have hdeg := hlin₁_monic.natDegree_mul hq₁_monic
    rw [← hq₁, hp_deg, Polynomial.natDegree_X_sub_C] at hdeg
    omega
  have hq₁_u₂ : q₁.IsRoot u₂ := by
    have hev := hu₂_root
    rw [Polynomial.IsRoot.def, hq₁, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, mul_eq_zero] at hev
    exact hev.resolve_left (sub_ne_zero.mpr hu₁₂_ne)
  obtain ⟨q₂, hq₂⟩ := Polynomial.dvd_iff_isRoot.mpr hq₁_u₂
  have hlin₂_monic : (Polynomial.X - Polynomial.C u₂).Monic := Polynomial.monic_X_sub_C u₂
  have hq₂_monic : q₂.Monic := hlin₂_monic.of_mul_monic_left (hq₂ ▸ hq₁_monic)
  have hq₂_deg : q₂.natDegree = 1 := by
    have hdeg := hlin₂_monic.natDegree_mul hq₂_monic
    rw [← hq₂, hq₁_deg, Polynomial.natDegree_X_sub_C] at hdeg
    omega
  obtain ⟨u₃, rfl⟩ := exists_monic_deg_one_eq hq₂_monic hq₂_deg
  have hfac : steinerCubic z =
      (Polynomial.X - Polynomial.C u₁) * (Polynomial.X - Polynomial.C u₂) *
        (Polynomial.X - Polynomial.C u₃) := by
    rw [hq₁, hq₂, mul_assoc]
  obtain ⟨_, _, hprod⟩ := cubic_eq_factors_iff.mp (steinerCubic_def z ▸ hfac)
  have hu₃_norm : ‖u₃‖ = 1 := by
    have hnorm := congr_arg Norm.norm hprod
    change ‖u₁ * (star u₁)⁻¹ * u₃‖ = ‖(1 : ℂ)‖ at hnorm
    rw [norm_mul, norm_mul, norm_inv, norm_star, norm_one,
      mul_inv_cancel₀ (zero_lt_one.trans hu₁_gt).ne', one_mul] at hnorm
    exact hnorm
  exact ⟨u₁, u₃, hu₁_gt, hu₃_norm, hfac⟩

private lemma neg_twenty_seven_mul_steinerDiscriminant_eq {z u₁ u₂ u₃ : ℂ}
    (h₁ : u₁ + u₂ + u₃ = 3 * z) (h₂ : u₁ * u₂ + u₂ * u₃ + u₃ * u₁ = 3 * star z)
    (h₃ : u₁ * u₂ * u₃ = 1) :
    ((-27 * steinerDiscriminant z : ℝ) : ℂ) =
      (u₁ - u₂) ^ 2 * (u₂ - u₃) ^ 2 * (u₃ - u₁) ^ 2 := by
  have hzz : (‖z‖ : ℂ) ^ 2 = z * star z := (mul_star_self z).symm
  have hre3 : 2 * ((z ^ 3).re : ℂ) = z ^ 3 + (star z) ^ 3 := by
    have h := (Complex.add_conj (z ^ 3)).symm
    rw [← Complex.star_def, star_pow] at h
    push_cast at h
    exact h
  have hdisc_c : ((-27 * steinerDiscriminant z : ℝ) : ℂ) =
      (3 * z) ^ 2 * (3 * star z) ^ 2 - 4 * (3 * star z) ^ 3 - 4 * (3 * z) ^ 3 +
        18 * (3 * z) * (3 * star z) - 27 := by
    rw [steinerDiscriminant_def]
    push_cast
    linear_combination (162 + 81 * ((‖z‖ : ℂ) ^ 2 + z * star z)) * hzz - 108 * hre3
  rw [hdisc_c, ← h₁, ← h₂]
  linear_combination (4 * (u₁ + u₂ + u₃) ^ 3 - 18 * (u₁ + u₂ + u₃) * (u₁ * u₂ + u₂ * u₃ + u₃ * u₁) +
    27 * (u₁ * u₂ * u₃ + 1)) * h₃

private lemma unit_diff_sq_div {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (u - v) ^ 2 = -(u * v * ((‖u - v‖ ^ 2 : ℝ) : ℂ)) := by
  have hu_conj : u * star u = 1 := by
    rw [mul_star_self, hu, ofReal_one, one_pow]
  have hv_conj : v * star v = 1 := by
    rw [mul_star_self, hv, ofReal_one, one_pow]
  have huv_norm : ((‖u - v‖ ^ 2 : ℝ) : ℂ) = (u - v) * (star u - star v) := by
    rw [← star_sub, mul_star_self]
    push_cast
    rfl
  rw [huv_norm]
  linear_combination (v * (u - v)) * hu_conj - (u * (u - v)) * hv_conj

/-- Steiner's quartic characterization of `Complex.steinerDeltoid`: $z \in \Delta$ if and only if
$D(z) = 1 - 6\|z\|^2 + 8\,\mathrm{Re}(z^3) - 3\|z\|^4 \ge 0$. -/
theorem mem_steinerDeltoid_iff_steinerDiscriminant_nonneg {z : ℂ} :
    z ∈ steinerDeltoid ↔ 0 ≤ steinerDiscriminant z := by
  constructor
  · intro hz
    have hall := mem_steinerDeltoid_iff_forall_root_norm_eq_one.mp hz
    obtain ⟨u₁, u₂, u₃, hfac⟩ := exists_cubic_factorization (3 * z) (3 * star z)
    have hsc : steinerCubic z =
        (Polynomial.X - Polynomial.C u₁) * (Polynomial.X - Polynomial.C u₂) *
          (Polynomial.X - Polynomial.C u₃) := by
      simpa only [steinerCubic_def] using hfac
    obtain ⟨h₁, h₂, h₃⟩ := cubic_eq_factors_iff.mp hfac
    have hn₁ : ‖u₁‖ = 1 := hall u₁ (by rw [Polynomial.IsRoot.def, hsc]; simp)
    have hn₂ : ‖u₂‖ = 1 := hall u₂ (by rw [Polynomial.IsRoot.def, hsc]; simp)
    have hn₃ : ‖u₃‖ = 1 := hall u₃ (by rw [Polynomial.IsRoot.def, hsc]; simp)
    have hdisc := neg_twenty_seven_mul_steinerDiscriminant_eq h₁ h₂ h₃
    rw [unit_diff_sq_div hn₁ hn₂, unit_diff_sq_div hn₂ hn₃, unit_diff_sq_div hn₃ hn₁] at hdisc
    have hprod_eq :
        -(u₁ * u₂ * ((‖u₁ - u₂‖ ^ 2 : ℝ) : ℂ)) * -(u₂ * u₃ * ((‖u₂ - u₃‖ ^ 2 : ℝ) : ℂ)) *
            -(u₃ * u₁ * ((‖u₃ - u₁‖ ^ 2 : ℝ) : ℂ)) =
          -((u₁ * u₂ * u₃) ^ 2 *
            ((‖u₁ - u₂‖ ^ 2 * ‖u₂ - u₃‖ ^ 2 * ‖u₃ - u₁‖ ^ 2 : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hprod_eq, h₃, one_pow, one_mul, ← ofReal_neg] at hdisc
    have hreal : -27 * steinerDiscriminant z =
        -(‖u₁ - u₂‖ ^ 2 * ‖u₂ - u₃‖ ^ 2 * ‖u₃ - u₁‖ ^ 2) := ofReal_injective hdisc
    have hnn : 0 ≤ ‖u₁ - u₂‖ ^ 2 * ‖u₂ - u₃‖ ^ 2 * ‖u₃ - u₁‖ ^ 2 := by positivity
    linarith
  · intro hnn
    by_contra hz
    obtain ⟨u₁, u₃, hu₁_gt, hu₃_eq, hfac⟩ := exists_roots_steinerCubic_of_notMem_steinerDeltoid hz
    obtain ⟨h₁, h₂, h₃⟩ := cubic_eq_factors_iff.mp (steinerCubic_def z ▸ hfac)
    have hdisc := neg_twenty_seven_mul_steinerDiscriminant_eq h₁ h₂ h₃
    have hu₁_pos : 0 < ‖u₁‖ := zero_lt_one.trans hu₁_gt
    have hu₁_ne : u₁ ≠ 0 := norm_ne_zero_iff.mp hu₁_pos.ne'
    have hsu₁_ne : star u₁ ≠ 0 := star_ne_zero.mpr hu₁_ne
    have hu₃_ne : u₃ ≠ 0 := norm_ne_zero_iff.mp (hu₃_eq ▸ one_ne_zero)
    have hu₁_conj : u₁ * star u₁ = ((‖u₁‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_star_self]; push_cast; rfl
    have hu₃_conj : u₃ * star u₃ = 1 := by
      rw [mul_star_self, hu₃_eq, ofReal_one, one_pow]
    have hdiff12 : u₁ - (star u₁)⁻¹ = (((‖u₁‖ ^ 2 - 1 : ℝ) : ℂ)) / star u₁ := by
      rw [eq_div_iff hsu₁_ne, sub_mul, inv_mul_cancel₀ hsu₁_ne, hu₁_conj]
      push_cast; rfl
    have hbar_prod : star u₁ * star u₃ = u₁ := by
      have h3' : u₁ * u₃ = star u₁ := by
        have hmul : (u₁ * (star u₁)⁻¹ * u₃) * star u₁ = 1 * star u₁ := congr_arg (· * star u₁) h₃
        have hlhs : (u₁ * (star u₁)⁻¹ * u₃) * star u₁ = u₁ * u₃ * ((star u₁)⁻¹ * star u₁) := by
          ring
        rw [hlhs, inv_mul_cancel₀ hsu₁_ne, mul_one, one_mul] at hmul
        exact hmul
      calc
        star u₁ * star u₃ = u₁ * (u₃ * star u₃) := by rw [← h3', mul_assoc]
        _ = u₁ := by rw [hu₃_conj, mul_one]
    have hdiff23 : (star u₁)⁻¹ - u₃ = star (u₃ - u₁) / u₁ := by
      have hsu₃_ne : star u₃ ≠ 0 := star_ne_zero.mpr hu₃_ne
      have hu₃_inv : u₃ = (star u₃)⁻¹ := eq_inv_of_mul_eq_one_left hu₃_conj
      conv_lhs => rw [hu₃_inv]
      have hsub : (star u₁)⁻¹ - (star u₃)⁻¹ = (star u₃ - star u₁) / (star u₁ * star u₃) := by
        field_simp [hsu₁_ne, hsu₃_ne]
      rw [hsub, hbar_prod, star_sub]
    have hnorm31 : (u₃ - u₁) * star (u₃ - u₁) = ((‖u₃ - u₁‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_star_self]; push_cast; rfl
    have hrhs :
        (u₁ - (star u₁)⁻¹) ^ 2 * ((star u₁)⁻¹ - u₃) ^ 2 * (u₃ - u₁) ^ 2 =
          ((((‖u₁‖ ^ 2 - 1) ^ 2 * ‖u₃ - u₁‖ ^ 4 / ‖u₁‖ ^ 4 : ℝ) : ℂ)) := by
      rw [hdiff12, hdiff23]
      calc
        (((‖u₁‖ ^ 2 - 1 : ℝ) : ℂ) / star u₁) ^ 2 * (star (u₃ - u₁) / u₁) ^ 2 * (u₃ - u₁) ^ 2
          = (((‖u₁‖ ^ 2 - 1 : ℝ) : ℂ) ^ 2 * ((u₃ - u₁) * star (u₃ - u₁)) ^ 2) /
              (u₁ * star u₁) ^ 2 := by ring
        _ = (((‖u₁‖ ^ 2 - 1 : ℝ) : ℂ) ^ 2 * ((‖u₃ - u₁‖ ^ 2 : ℝ) : ℂ) ^ 2) /
              ((‖u₁‖ ^ 2 : ℝ) : ℂ) ^ 2 := by rw [hnorm31, hu₁_conj]
        _ = ((((‖u₁‖ ^ 2 - 1) ^ 2 * ‖u₃ - u₁‖ ^ 4 / ‖u₁‖ ^ 4 : ℝ) : ℂ)) := by
            push_cast; ring
    rw [hrhs] at hdisc
    have hreal : -27 * steinerDiscriminant z =
        (‖u₁‖ ^ 2 - 1) ^ 2 * ‖u₃ - u₁‖ ^ 4 / ‖u₁‖ ^ 4 := ofReal_injective hdisc
    have hsq_gt : 1 < ‖u₁‖ ^ 2 := by nlinarith
    have h31_pos : 0 < ‖u₃ - u₁‖ := by
      have htri : ‖u₁‖ - ‖u₃‖ ≤ ‖u₃ - u₁‖ := by
        rw [norm_sub_rev]
        exact norm_sub_norm_le u₁ u₃
      linarith
    have hpos : 0 < (‖u₁‖ ^ 2 - 1) ^ 2 * ‖u₃ - u₁‖ ^ 4 / ‖u₁‖ ^ 4 :=
      div_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr hsq_gt)) (pow_pos h31_pos 4))
        (pow_pos hu₁_pos 4)
    linarith

/-! ### Geometric bounds, complete invariance, and dynamical growth -/

/-- Sharp inscribed disc of `Complex.steinerDeltoid`: every $z \in \mathbb{C}$ with
$\|z\| \le 1 / 3$ belongs to $\Delta$. -/
theorem mem_steinerDeltoid_of_norm_le_one_third {z : ℂ} (hz : ‖z‖ ≤ 1 / 3) :
    z ∈ steinerDeltoid := by
  rw [mem_steinerDeltoid_iff_steinerDiscriminant_nonneg, steinerDiscriminant_def]
  have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hre : -‖z‖ ^ 3 ≤ (z ^ 3).re := by
    have habs : |(z ^ 3).re| ≤ ‖z ^ 3‖ := abs_re_le_norm (z ^ 3)
    rw [norm_pow] at habs
    exact (abs_le.mp habs).1
  have hfac : 1 - 6 * ‖z‖ ^ 2 + 8 * (-‖z‖ ^ 3) - 3 * ‖z‖ ^ 4 =
      (1 - 3 * ‖z‖) * (1 + ‖z‖) ^ 3 := by ring
  have hpos : 0 ≤ (1 - 3 * ‖z‖) * (1 + ‖z‖) ^ 3 :=
    mul_nonneg (by linarith) (pow_nonneg (by linarith) 3)
  linarith

/-- Sharpness of the inscribed disc $\|z\| \le 1 / 3$: for every real $r > 1 / 3$, the negative
real point $-r$ lies outside `Complex.steinerDeltoid`. -/
theorem neg_ofReal_notMem_steinerDeltoid_of_one_third_lt {r : ℝ} (hr : 1 / 3 < r) :
    (-(r : ℂ)) ∉ steinerDeltoid := by
  rw [mem_steinerDeltoid_iff_steinerDiscriminant_nonneg, steinerDiscriminant_def]
  have hr0 : 0 < r := by linarith
  have hnorm : ‖(-(r : ℂ))‖ = r := by simp [abs_of_pos hr0]
  have hre : ((-(r : ℂ)) ^ 3).re = -r ^ 3 := by
    have hpow : (-(r : ℂ)) ^ 3 = ((-r ^ 3 : ℝ) : ℂ) := by push_cast; ring
    rw [hpow, ofReal_re]
  rw [hnorm, hre]
  have hfac : 1 - 6 * r ^ 2 + 8 * (-r ^ 3) - 3 * r ^ 4 = (1 - 3 * r) * (1 + r) ^ 3 := by ring
  have hneg : (1 - 3 * r) * (1 + r) ^ 3 < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (pow_pos (by linarith) 3)
  linarith

/-- Circumscribed unit disc of `Complex.steinerDeltoid`: every $z \in \Delta$ satisfies
$\|z\| \le 1$. -/
theorem norm_le_one_of_mem_steinerDeltoid {z : ℂ} (hz : z ∈ steinerDeltoid) : ‖z‖ ≤ 1 := by
  rcases mem_steinerDeltoid_iff.mp hz with ⟨θ₁, θ₂, rfl⟩
  rw [a2Cosine_def, norm_div, Complex.norm_ofNat]
  simp only
  have h1 : ‖exp (2 * Real.pi * I * θ₁)‖ = 1 := by
    have h : (2 : ℂ) * Real.pi * I * θ₁ = ((2 * Real.pi * θ₁ : ℝ) : ℂ) * I := by push_cast; ring
    rw [h, norm_exp_ofReal_mul_I]
  have h2 : ‖exp (-2 * Real.pi * I * θ₂)‖ = 1 := by
    have h : (-2 : ℂ) * Real.pi * I * θ₂ = ((-2 * Real.pi * θ₂ : ℝ) : ℂ) * I := by push_cast; ring
    rw [h, norm_exp_ofReal_mul_I]
  have h3 : ‖exp (2 * Real.pi * I * ((θ₂ : ℂ) - θ₁))‖ = 1 := by
    have h : (2 : ℂ) * Real.pi * I * ((θ₂ : ℂ) - θ₁) =
        ((2 * Real.pi * (θ₂ - θ₁) : ℝ) : ℂ) * I := by push_cast; ring
    rw [h, norm_exp_ofReal_mul_I]
  have htri : ‖exp (2 * Real.pi * I * θ₁) + exp (-2 * Real.pi * I * θ₂) +
      exp (2 * Real.pi * I * ((θ₂ : ℂ) - θ₁))‖ ≤
      ‖exp (2 * Real.pi * I * θ₁)‖ + ‖exp (-2 * Real.pi * I * θ₂)‖ +
        ‖exp (2 * Real.pi * I * ((θ₂ : ℂ) - θ₁))‖ := norm_add₃_le
  linarith

/-- Boundary-cusp characterization on the circumscribed unit circle: $z \in \Delta$ with
$\|z\| = 1$ if and only if $z^3 = 1$. -/
theorem mem_steinerDeltoid_and_norm_eq_one_iff {z : ℂ} :
    z ∈ steinerDeltoid ∧ ‖z‖ = 1 ↔ z ^ 3 = 1 := by
  constructor
  · rintro ⟨hz, hnorm⟩
    have hd := mem_steinerDeltoid_iff_steinerDiscriminant_nonneg.mp hz
    rw [steinerDiscriminant_def, hnorm] at hd
    have hre_ge : 1 ≤ (z ^ 3).re := by linarith
    have hnsq : (z ^ 3).re ^ 2 + (z ^ 3).im ^ 2 = 1 := by
      have hn3 : ‖z ^ 3‖ = 1 := by rw [norm_pow, hnorm, one_pow]
      have hsq := normSq_eq_norm_sq (z ^ 3)
      rw [hn3, one_pow, normSq_apply] at hsq
      linarith
    have hre_eq : (z ^ 3).re = 1 := by nlinarith [sq_nonneg (z ^ 3).im]
    have him_eq : (z ^ 3).im = 0 := by nlinarith
    exact Complex.ext hre_eq him_eq
  · intro hz3
    have hnorm3 : ‖z‖ ^ 3 = 1 := by rw [← norm_pow, hz3, norm_one]
    have hnorm : ‖z‖ = 1 := by
      have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
      nlinarith [sq_nonneg (‖z‖ - 1)]
    refine ⟨?_, hnorm⟩
    rw [mem_steinerDeltoid_iff_steinerDiscriminant_nonneg, steinerDiscriminant_def, hnorm, hz3]
    norm_num

private lemma steinerCubic_chebyshevA2_eq_factors {z u₁ u₂ u₃ : ℂ} (m : ℕ)
    (hfac : steinerCubic z =
      (Polynomial.X - Polynomial.C u₁) * (Polynomial.X - Polynomial.C u₂) *
        (Polynomial.X - Polynomial.C u₃)) :
    chebyshevA2 m z = (u₁ ^ m + u₂ ^ m + u₃ ^ m) / 3 ∧
      steinerCubic (chebyshevA2 m z) =
        (Polynomial.X - Polynomial.C (u₁ ^ m)) * (Polynomial.X - Polynomial.C (u₂ ^ m)) *
          (Polynomial.X - Polynomial.C (u₃ ^ m)) := by
  obtain ⟨h₁, h₂, h₃⟩ := cubic_eq_factors_iff.mp (steinerCubic_def z ▸ hfac)
  have hfm : chebyshevA2 m z = (u₁ ^ m + u₂ ^ m + u₃ ^ m) / 3 := by
    rw [chebyshevA2_def]
    exact chebyshevA2Bivar_eq_power_sum m h₁ h₂ h₃
  have h₁' : u₂ * u₃ + u₃ * u₁ + u₁ * u₂ = 3 * star z := by linear_combination h₂
  have h₂' : (u₂ * u₃) * (u₃ * u₁) + (u₃ * u₁) * (u₁ * u₂) + (u₁ * u₂) * (u₂ * u₃) = 3 * z := by
    calc
      (u₂ * u₃) * (u₃ * u₁) + (u₃ * u₁) * (u₁ * u₂) + (u₁ * u₂) * (u₂ * u₃)
        = (u₁ * u₂ * u₃) * (u₁ + u₂ + u₃) := by ring
      _ = 1 * (3 * z) := by rw [h₃, h₁]
      _ = 3 * z := one_mul _
  have h₃' : (u₂ * u₃) * (u₃ * u₁) * (u₁ * u₂) = 1 := by
    calc
      (u₂ * u₃) * (u₃ * u₁) * (u₁ * u₂) = (u₁ * u₂ * u₃) ^ 2 := by ring
      _ = 1 := by rw [h₃, one_pow]
  have hstar_fm : star (chebyshevA2 m z) =
      ((u₂ * u₃) ^ m + (u₃ * u₁) ^ m + (u₁ * u₂) ^ m) / 3 := by
    rw [chebyshevA2_def, star_chebyshevA2Bivar, star_star]
    exact chebyshevA2Bivar_eq_power_sum m h₁' h₂' h₃'
  refine ⟨hfm, ?_⟩
  rw [steinerCubic_def, cubic_eq_factors_iff]
  refine ⟨by rw [hfm]; ring, ?_, ?_⟩
  · rw [hstar_fm, mul_pow, mul_pow, mul_pow]; ring
  · rw [← mul_pow, ← mul_pow, h₃, one_pow]

/-- Complete invariance of `Complex.steinerDeltoid` under `Complex.chebyshevA2 m` for $m > 0$:
$f_m(z) \in \Delta \leftrightarrow z \in \Delta$. -/
theorem chebyshevA2_mem_steinerDeltoid_iff {m : ℕ} (hm : 0 < m) {z : ℂ} :
    chebyshevA2 m z ∈ steinerDeltoid ↔ z ∈ steinerDeltoid := by
  constructor
  · intro hfz
    by_contra hz
    obtain ⟨u₁, u₃, hu₁_gt, _, hfac⟩ := exists_roots_steinerCubic_of_notMem_steinerDeltoid hz
    obtain ⟨_, hfac_m⟩ := steinerCubic_chebyshevA2_eq_factors m hfac
    have hall := mem_steinerDeltoid_iff_forall_root_norm_eq_one.mp hfz
    have hroot : (steinerCubic (chebyshevA2 m z)).IsRoot (u₁ ^ m) := by
      rw [Polynomial.IsRoot.def, hfac_m]
      simp
    have hnorm1 : ‖u₁ ^ m‖ = 1 := hall (u₁ ^ m) hroot
    rw [norm_pow] at hnorm1
    have hgt : 1 < ‖u₁‖ ^ m := one_lt_pow₀ hu₁_gt hm.ne'
    linarith
  · intro hz
    rcases mem_steinerDeltoid_iff.mp hz with ⟨θ₁, θ₂, rfl⟩
    rw [chebyshevA2_a2Cosine_real]
    exact a2Cosine_ofReal_mem_steinerDeltoid (m * θ₁) (m * θ₂)

/-- Surjective forward invariance $f_m(\Delta) = \Delta$ for every integer $m > 0$. -/
theorem image_chebyshevA2_steinerDeltoid {m : ℕ} (hm : 0 < m) :
    chebyshevA2 m '' steinerDeltoid = steinerDeltoid := by
  ext w
  simp only [Set.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (chebyshevA2_mem_steinerDeltoid_iff hm).mpr hz
  · intro hw
    rcases mem_steinerDeltoid_iff.mp hw with ⟨θ₁, θ₂, rfl⟩
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    refine ⟨a2Cosine (↑(θ₁ / m), ↑(θ₂ / m)),
      a2Cosine_ofReal_mem_steinerDeltoid (θ₁ / m) (θ₂ / m), ?_⟩
    rw [chebyshevA2_a2Cosine_real, mul_div_cancel₀ θ₁ hm_ne, mul_div_cancel₀ θ₂ hm_ne]

/-- Zero-free exterior property: for every $z \notin \Delta$ and every $m \in \mathbb{N}$,
`Complex.chebyshevA2 m z` is nonzero. -/
theorem chebyshevA2_ne_zero_of_notMem_steinerDeltoid {z : ℂ} (hz : z ∉ steinerDeltoid) (m : ℕ) :
    chebyshevA2 m z ≠ 0 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · intro hzero
    have hmem : chebyshevA2 m z ∈ steinerDeltoid := hzero ▸ zero_mem_steinerDeltoid
    exact hz ((chebyshevA2_mem_steinerDeltoid_iff (Nat.pos_of_ne_zero hm0)).mp hmem)

private lemma norm_chebyshevA2_ge_of_roots {z u₁ u₃ : ℂ} (hu₁ : 1 < ‖u₁‖) (hu₃ : ‖u₃‖ = 1)
    (hfac : steinerCubic z =
      (Polynomial.X - Polynomial.C u₁) * (Polynomial.X - Polynomial.C (star u₁)⁻¹) *
        (Polynomial.X - Polynomial.C u₃))
    (m : ℕ) :
    (‖u₁‖ ^ m - 2) / 3 ≤ ‖chebyshevA2 m z‖ := by
  obtain ⟨hfm, _⟩ := steinerCubic_chebyshevA2_eq_factors m hfac
  rw [hfm, norm_div, Complex.norm_ofNat]
  have hu₂_le : ‖(star u₁)⁻¹ ^ m‖ ≤ 1 := by
    rw [norm_pow, norm_inv, norm_star]
    exact pow_le_one₀ (inv_nonneg.mpr (norm_nonneg u₁)) (inv_le_one_of_one_le₀ hu₁.le)
  have hu₃_eq : ‖u₃ ^ m‖ = 1 := by rw [norm_pow, hu₃, one_pow]
  have hsum23 : ‖(star u₁)⁻¹ ^ m + u₃ ^ m‖ ≤ 2 := by
    have htri := norm_add_le ((star u₁)⁻¹ ^ m) (u₃ ^ m)
    linarith
  have hrev : ‖u₁‖ ^ m - ‖(star u₁)⁻¹ ^ m + u₃ ^ m‖ ≤ ‖u₁ ^ m + (star u₁)⁻¹ ^ m + u₃ ^ m‖ := by
    rw [add_assoc, ← norm_pow u₁ m]
    have h := norm_sub_norm_le (u₁ ^ m) (-((star u₁)⁻¹ ^ m + u₃ ^ m))
    simpa only [norm_neg, sub_neg_eq_add] using h
  linarith

/-- Exponential escape on the exterior $\mathbb{C} \setminus \Delta$: for every $z \notin \Delta$,
$\|f_m(z)\| \to +\infty$ as $m \to \infty$. -/
theorem tendsto_norm_chebyshevA2_atTop_of_notMem_steinerDeltoid {z : ℂ}
    (hz : z ∉ steinerDeltoid) :
    Filter.Tendsto (fun m : ℕ ↦ ‖chebyshevA2 m z‖) Filter.atTop Filter.atTop := by
  obtain ⟨u₁, u₃, hu₁_gt, hu₃_eq, hfac⟩ := exists_roots_steinerCubic_of_notMem_steinerDeltoid hz
  have hpow : Filter.Tendsto (fun m : ℕ ↦ ‖u₁‖ ^ m) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hu₁_gt
  have hsub : Filter.Tendsto (fun m : ℕ ↦ ‖u₁‖ ^ m - 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop (-2) hpow
  have hdiv : Filter.Tendsto (fun m : ℕ ↦ (‖u₁‖ ^ m - 2) / 3) Filter.atTop Filter.atTop :=
    hsub.atTop_div_const (by norm_num)
  exact Filter.tendsto_atTop_mono (norm_chebyshevA2_ge_of_roots hu₁_gt hu₃_eq hfac) hdiv

/-- Quantitative upper bound on the closed unit disc: if $\|z\| \le 1$, then
$\|f_m(z)\| \le 4^m$ for every $m \in \mathbb{N}$. -/
theorem norm_chebyshevA2_le_four_pow {z : ℂ} (hz : ‖z‖ ≤ 1) (m : ℕ) :
    ‖chebyshevA2 m z‖ ≤ 4 ^ m := by
  refine nat_ind3 (fun n ↦ ‖chebyshevA2 n z‖ ≤ 4 ^ n) (by simp)
    (by simpa using hz.trans (by norm_num)) ?_ (fun k hk0 hk1 hk2 ↦ ?_) m
  · rw [chebyshevA2_two]
    have htri : ‖3 * z ^ 2 - 2 * star z‖ ≤ 3 * ‖z‖ ^ 2 + 2 * ‖z‖ := by
      calc
        ‖3 * z ^ 2 - 2 * star z‖ ≤ ‖3 * z ^ 2‖ + ‖2 * star z‖ := norm_sub_le _ _
        _ = 3 * ‖z‖ ^ 2 + 2 * ‖z‖ := by simp [norm_pow]
    have hz2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    linarith [norm_nonneg z]
  · rw [chebyshevA2_add_three]
    have htri : ‖3 * z * chebyshevA2 (k + 2) z - 3 * star z * chebyshevA2 (k + 1) z +
        chebyshevA2 k z‖ ≤
        3 * ‖z‖ * ‖chebyshevA2 (k + 2) z‖ + 3 * ‖z‖ * ‖chebyshevA2 (k + 1) z‖ +
          ‖chebyshevA2 k z‖ := by
      calc
        ‖3 * z * chebyshevA2 (k + 2) z - 3 * star z * chebyshevA2 (k + 1) z + chebyshevA2 k z‖
          ≤ ‖3 * z * chebyshevA2 (k + 2) z - 3 * star z * chebyshevA2 (k + 1) z‖ +
              ‖chebyshevA2 k z‖ := norm_add_le _ _
        _ ≤ ‖3 * z * chebyshevA2 (k + 2) z‖ + ‖3 * star z * chebyshevA2 (k + 1) z‖ +
              ‖chebyshevA2 k z‖ := by gcongr; exact norm_sub_le _ _
        _ = 3 * ‖z‖ * ‖chebyshevA2 (k + 2) z‖ + 3 * ‖z‖ * ‖chebyshevA2 (k + 1) z‖ +
              ‖chebyshevA2 k z‖ := by simp
    have h1 : 3 * ‖z‖ * ‖chebyshevA2 (k + 2) z‖ ≤ 3 * 1 * (4 : ℝ) ^ (k + 2) := by
      gcongr
    have h2 : 3 * ‖z‖ * ‖chebyshevA2 (k + 1) z‖ ≤ 3 * 1 * (4 : ℝ) ^ (k + 1) := by
      gcongr
    have hpow : 3 * 1 * (4 : ℝ) ^ (k + 2) + 3 * 1 * (4 : ℝ) ^ (k + 1) + (4 : ℝ) ^ k ≤
        (4 : ℝ) ^ (k + 3) := by
      have h4k : 0 ≤ (4 : ℝ) ^ k := by positivity
      have heq : 3 * 1 * (4 : ℝ) ^ (k + 2) + 3 * 1 * (4 : ℝ) ^ (k + 1) + (4 : ℝ) ^ k =
          61 * (4 : ℝ) ^ k := by ring
      have heq' : (4 : ℝ) ^ (k + 3) = 64 * (4 : ℝ) ^ k := by ring
      linarith
    linarith

/-- Quantitative lower bound for $\|w\| \ge 3$: every $m \in \mathbb{N}$ satisfies
$(7^m - 2) / 3 \le \|f_m(w)\|$. -/
theorem seven_pow_sub_two_div_three_le_norm_chebyshevA2 {w : ℂ} (hw : 3 ≤ ‖w‖) (m : ℕ) :
    ((7 : ℝ) ^ m - 2) / 3 ≤ ‖chebyshevA2 m w‖ := by
  have hw_not : w ∉ steinerDeltoid := by
    intro hmem
    linarith [norm_le_one_of_mem_steinerDeltoid hmem]
  obtain ⟨u₁, u₃, hu₁_gt, hu₃_eq, hfac⟩ :=
    exists_roots_steinerCubic_of_notMem_steinerDeltoid hw_not
  obtain ⟨h₁, _, _⟩ := cubic_eq_factors_iff.mp (steinerCubic_def w ▸ hfac)
  have hu₂_le : ‖(star u₁)⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_star]
    exact inv_le_one_of_one_le₀ hu₁_gt.le
  have h3w : 9 ≤ ‖u₁ + (star u₁)⁻¹ + u₃‖ := by
    rw [h₁, norm_mul, Complex.norm_ofNat]
    linarith
  have htri : ‖u₁ + (star u₁)⁻¹ + u₃‖ ≤ ‖u₁‖ + ‖(star u₁)⁻¹‖ + ‖u₃‖ := norm_add₃_le
  have hu₁_ge : 7 ≤ ‖u₁‖ := by linarith
  have hpow : (7 : ℝ) ^ m ≤ ‖u₁‖ ^ m := pow_le_pow_left₀ (by norm_num) hu₁_ge m
  have hbase := norm_chebyshevA2_ge_of_roots hu₁_gt hu₃_eq hfac m
  linarith

end Complex
