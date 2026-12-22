module

public import PaperLib.NumberTheory.GaussSum.JacobiKloosterman

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries

/-!
# Kloosterman Dirichlet Series, Abel Difference Series, and Sub-Convex Continuation

Sub-convex Abel-summation continuation for general and $\eta^{-3}$-multiplier Kloosterman Dirichlet
series across $\mathrm{Re}(s) = 1$ past $s = 3/4$:

- Totient and linear modulus bounds for the $\eta^{-3}$-multiplier Kloosterman sum
  `GaussSum.etaInvCubeKloostermanSum`.
- Kloosterman Dirichlet series (`AutomorphicForm.kloostermanZetaTerm`,
  `AutomorphicForm.kloostermanZetaPartialSum`, `AutomorphicForm.kloostermanZetaSeries`),
  Abel difference series (`AutomorphicForm.kloostermanZetaAbelTerm`,
  `AutomorphicForm.kloostermanZetaAbelSeries`), and the $\Gamma_0(N)$ level-twist sequence
  `AutomorphicForm.etaInvCubeLevelSeq`.
- Exponent-$2$ multiplier congruence $d^2 \equiv 1 \pmod{h}$ for $h \mid \gcd(N, 24)$ and
  $\gcd(|d|, N) = 1$, absolute convergence and holomorphy on $\{\mathrm{Re}(s) > 1\}$, and
  pointwise and polynomially uniform Abel continuation across $\mathrm{Re}(s) = 1$ past $s = 3/4$.

## Main declarations

- `GaussSum.norm_etaInvCubeKloostermanSum_le_totient`, `GaussSum.norm_etaInvCubeKloostermanSum_le`.
- `AutomorphicForm.kloostermanZetaTerm`, `AutomorphicForm.kloostermanZetaPartialSum`,
  `AutomorphicForm.kloostermanZetaSeries`, `AutomorphicForm.kloostermanZetaAbelTerm`,
  `AutomorphicForm.kloostermanZetaAbelSeries`, `AutomorphicForm.levelTwistWeight`,
  `AutomorphicForm.etaInvCubeLevelSeq`, `AutomorphicForm.HasLinearModulusGrowth`,
  `AutomorphicForm.HasSubconvexKloostermanCancellation`,
  `AutomorphicForm.HasKloostermanZetaContinuation`, `AutomorphicForm.HasPolyUniformModulusGrowth`,
  `AutomorphicForm.HasPolyUniformSubconvexCancellation`,
  `AutomorphicForm.HasPolyUniformKloostermanContinuation`.
- `AutomorphicForm.sq_modEq_one_of_dvd_gcd_twentyFour_of_coprime`,
  `AutomorphicForm.norm_etaInvCubeLevelSeq_le`,
  `AutomorphicForm.hasPolyUniformModulusGrowth_etaInvCubeLevelSeq`,
  `AutomorphicForm.hasLinearModulusGrowth_etaInvCubeLevelSeq`,
  `AutomorphicForm.summable_norm_kloostermanZetaTerm_of_one_lt_re`,
  `AutomorphicForm.differentiableOn_kloostermanZetaSeries_re_gt_one`,
  `AutomorphicForm.summable_etaInvCubeLevelSeq_of_one_lt_re`,
  `AutomorphicForm.differentiableOn_etaInvCubeLevelSeq_re_gt_one`,
  `AutomorphicForm.summable_kloostermanZetaAbelTerm`,
  `AutomorphicForm.differentiableOn_kloostermanZetaAbelSeries`,
  `AutomorphicForm.tendsto_kloostermanZetaPartialSum_kloostermanZetaAbelSeries`,
  `AutomorphicForm.kloostermanZetaAbelSeries_eq_kloostermanZetaSeries`,
  `AutomorphicForm.hasKloostermanZetaContinuation_of_subconvex`,
  `AutomorphicForm.hasPolyUniformKloostermanContinuation_of_subconvex`.
-/

public section

open Complex Filter Finset
open scoped Topology

namespace GaussSum

/-- Totient norm bound: if $\|\psi(d)\| \le 1$ on reduced residues modulo $c$, then
$\|S_{\eta^{-3}}(k, c; \psi)\| \le \varphi(c)$. -/
theorem norm_etaInvCubeKloostermanSum_le_totient (k : ℤ) (c : ℕ) {ψ : ℤ → ℂ}
    (hψ : ∀ d ∈ (range c).filter (·.Coprime c), ‖ψ (d : ℤ)‖ ≤ 1) :
    ‖etaInvCubeKloostermanSum k c ψ‖ ≤ (c.totient : ℝ) := by
  rw [etaInvCubeKloostermanSum_def]
  have hcard : #((range c).filter (·.Coprime c)) = c.totient := by
    rw [Nat.totient_eq_card_coprime]; congr 1; ext d; simp [Nat.coprime_comm]
  have hterm : ∀ d ∈ (range c).filter (·.Coprime c),
      ‖exp (-3 * Real.pi * I * (TauCeti.dedekindSum (d : ℤ) (c : ℤ) : ℂ)) * ψ (d : ℤ) *
        modAddExp (c : ℤ) (k * (d : ℤ))‖ ≤ 1 := fun d hd ↦ by
    have hexp : ‖exp (-3 * Real.pi * I * (TauCeti.dedekindSum (d : ℤ) (c : ℤ) : ℂ))‖ = 1 := by
      rw [show -3 * Real.pi * I * (TauCeti.dedekindSum (d : ℤ) (c : ℤ) : ℂ) =
        ((-3 * Real.pi * (TauCeti.dedekindSum (d : ℤ) (c : ℤ) : ℝ) : ℝ) : ℂ) * I by
          push_cast; ring,
        norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, hexp, norm_modAddExp, one_mul, mul_one]; exact hψ d hd
  exact (norm_sum_le _ _).trans
    ((sum_le_sum hterm).trans (by rw [sum_const, hcard, nsmul_eq_mul, mul_one]))

/-- Linear modulus bound $\|S_{\eta^{-3}}(k, c; \psi)\| \le c$ when $\|\psi(d)\| \le 1$ on reduced
residues modulo $c$. -/
theorem norm_etaInvCubeKloostermanSum_le (k : ℤ) (c : ℕ) {ψ : ℤ → ℂ}
    (hψ : ∀ d ∈ (range c).filter (·.Coprime c), ‖ψ (d : ℤ)‖ ≤ 1) :
    ‖etaInvCubeKloostermanSum k c ψ‖ ≤ (c : ℝ) :=
  (norm_etaInvCubeKloostermanSum_le_totient k c hψ).trans (Nat.cast_le.mpr (Nat.totient_le c))

end GaussSum

namespace AutomorphicForm

/-- The $(j + 1)$-st Kloosterman Dirichlet term $t_{N, a}(s, j) = ((j + 1)N)^{-2s} a(j + 1)$. -/
noncomputable def kloostermanZetaTerm (N : ℕ) (a : ℕ → ℂ) (s : ℂ) (j : ℕ) : ℂ :=
  (((j + 1) * N : ℕ) : ℂ) ^ (-2 * s) * a (j + 1)

/-- Defining formula for `AutomorphicForm.kloostermanZetaTerm`. -/
theorem kloostermanZetaTerm_def (N : ℕ) (a : ℕ → ℂ) (s : ℂ) (j : ℕ) :
    kloostermanZetaTerm N a s j = (((j + 1) * N : ℕ) : ℂ) ^ (-2 * s) * a (j + 1) := by rfl

/-- The Kloosterman Dirichlet term vanishes identically for the zero sequence. -/
@[simp, grind =]
theorem kloostermanZetaTerm_zero_seq (N : ℕ) (s : ℂ) (j : ℕ) :
    kloostermanZetaTerm N (fun _ ↦ 0) s j = 0 := by simp [kloostermanZetaTerm_def]

/-- The $M$-th partial sum $Z_M(s; N, a) = \sum_{j=0}^{M-1} t_{N, a}(s, j)$. -/
noncomputable def kloostermanZetaPartialSum (N : ℕ) (a : ℕ → ℂ) (s : ℂ) (M : ℕ) : ℂ :=
  ∑ j ∈ range M, kloostermanZetaTerm N a s j

/-- Defining sum expansion for `AutomorphicForm.kloostermanZetaPartialSum`. -/
theorem kloostermanZetaPartialSum_def (N : ℕ) (a : ℕ → ℂ) (s : ℂ) (M : ℕ) :
    kloostermanZetaPartialSum N a s M = ∑ j ∈ range M, kloostermanZetaTerm N a s j := by rfl

/-- The $0$-th Kloosterman Dirichlet partial sum is $0$. -/
@[simp, grind =]
theorem kloostermanZetaPartialSum_zero (N : ℕ) (a : ℕ → ℂ) (s : ℂ) :
    kloostermanZetaPartialSum N a s 0 = 0 := by simp [kloostermanZetaPartialSum_def]

/-- Successor recurrence for `AutomorphicForm.kloostermanZetaPartialSum`. -/
@[simp, grind =]
theorem kloostermanZetaPartialSum_succ (N : ℕ) (a : ℕ → ℂ) (s : ℂ) (M : ℕ) :
    kloostermanZetaPartialSum N a s (M + 1) =
      kloostermanZetaPartialSum N a s M + kloostermanZetaTerm N a s M := by
  rw [kloostermanZetaPartialSum_def, kloostermanZetaPartialSum_def, sum_range_succ]

/-- The Kloosterman zeta Dirichlet series $Z(s; N, a) = \sum_{j=0}^\infty t_{N, a}(s, j)$. -/
noncomputable def kloostermanZetaSeries (N : ℕ) (a : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑' j : ℕ, kloostermanZetaTerm N a s j

/-- Defining `tsum` expansion for `AutomorphicForm.kloostermanZetaSeries`. -/
theorem kloostermanZetaSeries_def (N : ℕ) (a : ℕ → ℂ) (s : ℂ) :
    kloostermanZetaSeries N a s = ∑' j : ℕ, kloostermanZetaTerm N a s j := by rfl

/-- The Kloosterman zeta Dirichlet series vanishes identically for the zero sequence. -/
@[simp, grind =]
theorem kloostermanZetaSeries_zero_seq (N : ℕ) (s : ℂ) :
    kloostermanZetaSeries N (fun _ ↦ 0) s = 0 := by simp [kloostermanZetaSeries_def]

/-- The $(j + 1)$-st Abel difference term
$(\sum_{m=0}^j a(m + 1))\,((j + 1)^{-2s} - (j + 2)^{-2s})$. -/
noncomputable def kloostermanZetaAbelTerm (a : ℕ → ℂ) (s : ℂ) (j : ℕ) : ℂ :=
  (∑ m ∈ range (j + 1), a (m + 1)) *
    (((j + 1 : ℕ) : ℂ) ^ (-2 * s) - ((j + 2 : ℕ) : ℂ) ^ (-2 * s))

/-- Defining formula for `AutomorphicForm.kloostermanZetaAbelTerm`. -/
theorem kloostermanZetaAbelTerm_def (a : ℕ → ℂ) (s : ℂ) (j : ℕ) :
    kloostermanZetaAbelTerm a s j = (∑ m ∈ range (j + 1), a (m + 1)) *
      (((j + 1 : ℕ) : ℂ) ^ (-2 * s) - ((j + 2 : ℕ) : ℂ) ^ (-2 * s)) := by rfl

/-- The Abel difference term vanishes identically for the zero sequence. -/
@[simp, grind =]
theorem kloostermanZetaAbelTerm_zero_seq (s : ℂ) (j : ℕ) :
    kloostermanZetaAbelTerm (fun _ ↦ 0) s j = 0 := by simp [kloostermanZetaAbelTerm_def]

/-- The Abel-summed Kloosterman continuation series $Z_{\mathrm{Abel}}(s; N, a)$. -/
noncomputable def kloostermanZetaAbelSeries (N : ℕ) (a : ℕ → ℂ) (s : ℂ) : ℂ :=
  (N : ℂ) ^ (-2 * s) * ∑' j : ℕ, kloostermanZetaAbelTerm a s j

/-- Defining formula for `AutomorphicForm.kloostermanZetaAbelSeries`. -/
theorem kloostermanZetaAbelSeries_def (N : ℕ) (a : ℕ → ℂ) (s : ℂ) :
    kloostermanZetaAbelSeries N a s =
      (N : ℂ) ^ (-2 * s) * ∑' j : ℕ, kloostermanZetaAbelTerm a s j := by rfl

/-- The Abel-summed Kloosterman continuation series vanishes identically for the zero sequence. -/
@[simp, grind =]
theorem kloostermanZetaAbelSeries_zero_seq (N : ℕ) (s : ℂ) :
    kloostermanZetaAbelSeries N (fun _ ↦ 0) s = 0 := by simp [kloostermanZetaAbelSeries_def]

/-- The $\Gamma_0(N)$ level-twist multiplier weight $\psi_{N, h, c}(d) = e_{N h}(-c d)$. -/
noncomputable def levelTwistWeight (N h c : ℕ) (d : ℤ) : ℂ :=
  GaussSum.modAddExp ((N : ℤ) * (h : ℤ)) (-((c : ℤ) * d))

/-- Defining formula for `AutomorphicForm.levelTwistWeight`. -/
theorem levelTwistWeight_def (N h c : ℕ) (d : ℤ) :
    levelTwistWeight N h c d = GaussSum.modAddExp ((N : ℤ) * (h : ℤ)) (-((c : ℤ) * d)) := by rfl

/-- Evaluation of `AutomorphicForm.levelTwistWeight` at $d = 0$ equals $1$. -/
@[simp, grind =]
theorem levelTwistWeight_zero_right (N h c : ℕ) :
    levelTwistWeight N h c 0 = 1 := by simp [levelTwistWeight_def]

/-- Evaluation of `AutomorphicForm.levelTwistWeight` at modulus $c = 0$ equals $1$. -/
@[simp, grind =]
theorem levelTwistWeight_zero_modulus (N h : ℕ) (d : ℤ) :
    levelTwistWeight N h 0 d = 1 := by simp [levelTwistWeight_def]

/-- Unit-modulus identity $\|\psi_{N, h, c}(d)\| = 1$ for `AutomorphicForm.levelTwistWeight`. -/
@[simp, grind =]
theorem norm_levelTwistWeight (N h c : ℕ) (d : ℤ) :
    ‖levelTwistWeight N h c d‖ = 1 := by simp [levelTwistWeight_def]

/-- The $\eta^{-3}$ level-$N$ Kloosterman sequence
$a_{k, N, h}(j) = S_{\eta^{-3}}(k, j N; \psi_{N, h, j N})$. -/
noncomputable def etaInvCubeLevelSeq (k : ℤ) (N h j : ℕ) : ℂ :=
  GaussSum.etaInvCubeKloostermanSum k (j * N) (levelTwistWeight N h (j * N))

/-- Defining formula for `AutomorphicForm.etaInvCubeLevelSeq`. -/
theorem etaInvCubeLevelSeq_def (k : ℤ) (N h j : ℕ) :
    etaInvCubeLevelSeq k N h j =
      GaussSum.etaInvCubeKloostermanSum k (j * N) (levelTwistWeight N h (j * N)) := by rfl

/-- Evaluation of `AutomorphicForm.etaInvCubeLevelSeq` at index $j = 0$ equals $0$. -/
@[simp, grind =]
theorem etaInvCubeLevelSeq_zero_right (k : ℤ) (N h : ℕ) :
    etaInvCubeLevelSeq k N h 0 = 0 := by simp [etaInvCubeLevelSeq_def]

/-- Evaluation of `AutomorphicForm.etaInvCubeLevelSeq` at level $N = 0$ equals $0$. -/
@[simp, grind =]
theorem etaInvCubeLevelSeq_zero_level (k : ℤ) (h j : ℕ) :
    etaInvCubeLevelSeq k 0 h j = 0 := by simp [etaInvCubeLevelSeq_def]

/-- Linear modulus growth of $a : \mathbb{N} \to \mathbb{C}$: $\exists B \ge 0$, $\|a(j)\| \le B j$
for all $j \ge 1$. -/
def HasLinearModulusGrowth (a : ℕ → ℂ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ j : ℕ, 1 ≤ j → ‖a j‖ ≤ B * (j : ℝ)

/-- Defining equality for `AutomorphicForm.HasLinearModulusGrowth`. -/
theorem hasLinearModulusGrowth_def (a : ℕ → ℂ) :
    HasLinearModulusGrowth a = ∃ B : ℝ, 0 ≤ B ∧ ∀ j : ℕ, 1 ≤ j → ‖a j‖ ≤ B * (j : ℝ) := by rfl

/-- Equivalence characterization of `AutomorphicForm.HasLinearModulusGrowth`. -/
@[simp, grind =]
theorem hasLinearModulusGrowth_iff (a : ℕ → ℂ) :
    HasLinearModulusGrowth a ↔ ∃ B : ℝ, 0 ≤ B ∧ ∀ j : ℕ, 1 ≤ j → ‖a j‖ ≤ B * (j : ℝ) := by rfl

/-- Sub-convex Kloosterman summatory cancellation: $\exists \delta \in (0, 3/2)$, $C > 0$ with
$\|\sum_{j=0}^{M-1} a(j + 1)\| \le C M^{3/2 - \delta}$ for all $M \in \mathbb{N}$. -/
def HasSubconvexKloostermanCancellation (a : ℕ → ℂ) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ δ < 3 / 2 ∧ 0 < C ∧
    ∀ M : ℕ, ‖∑ j ∈ range M, a (j + 1)‖ ≤ C * (M : ℝ) ^ ((3 : ℝ) / 2 - δ)

/-- Defining equality for `AutomorphicForm.HasSubconvexKloostermanCancellation`. -/
theorem hasSubconvexKloostermanCancellation_def (a : ℕ → ℂ) :
    HasSubconvexKloostermanCancellation a = ∃ δ C : ℝ, 0 < δ ∧ δ < 3 / 2 ∧ 0 < C ∧
      ∀ M : ℕ, ‖∑ j ∈ range M, a (j + 1)‖ ≤ C * (M : ℝ) ^ ((3 : ℝ) / 2 - δ) := by rfl

/-- Equivalence characterization of `AutomorphicForm.HasSubconvexKloostermanCancellation`. -/
@[simp, grind =]
theorem hasSubconvexKloostermanCancellation_iff (a : ℕ → ℂ) :
    HasSubconvexKloostermanCancellation a ↔ ∃ δ C : ℝ, 0 < δ ∧ δ < 3 / 2 ∧ 0 < C ∧
      ∀ M : ℕ, ‖∑ j ∈ range M, a (j + 1)‖ ≤ C * (M : ℝ) ^ ((3 : ℝ) / 2 - δ) := by rfl

/-- Analytic continuation of $Z(s; N, a)$ past $s = 3/4$ with
$\lim_{M \to \infty} Z_M(3/4; N, a) = F(3/4)$. -/
def HasKloostermanZetaContinuation (N : ℕ) (a : ℕ → ℂ) : Prop :=
  ∃ (σ₀ : ℝ) (F : ℂ → ℂ), σ₀ < 3 / 4 ∧ DifferentiableOn ℂ F {s : ℂ | σ₀ < s.re} ∧
    (∀ s : ℂ, 1 < s.re → F s = kloostermanZetaSeries N a s) ∧
    Tendsto (kloostermanZetaPartialSum N a (3 / 4)) atTop (𝓝 (F (3 / 4)))

/-- Defining equality for `AutomorphicForm.HasKloostermanZetaContinuation`. -/
theorem hasKloostermanZetaContinuation_def (N : ℕ) (a : ℕ → ℂ) :
    HasKloostermanZetaContinuation N a = ∃ (σ₀ : ℝ) (F : ℂ → ℂ), σ₀ < 3 / 4 ∧
      DifferentiableOn ℂ F {s : ℂ | σ₀ < s.re} ∧
      (∀ s : ℂ, 1 < s.re → F s = kloostermanZetaSeries N a s) ∧
      Tendsto (kloostermanZetaPartialSum N a (3 / 4)) atTop (𝓝 (F (3 / 4))) := by rfl

/-- Equivalence characterization of `AutomorphicForm.HasKloostermanZetaContinuation`. -/
@[simp, grind =]
theorem hasKloostermanZetaContinuation_iff (N : ℕ) (a : ℕ → ℂ) :
    HasKloostermanZetaContinuation N a ↔ ∃ (σ₀ : ℝ) (F : ℂ → ℂ), σ₀ < 3 / 4 ∧
      DifferentiableOn ℂ F {s : ℂ | σ₀ < s.re} ∧
      (∀ s : ℂ, 1 < s.re → F s = kloostermanZetaSeries N a s) ∧
      Tendsto (kloostermanZetaPartialSum N a (3 / 4)) atTop (𝓝 (F (3 / 4))) := by rfl

/-- Polynomially uniform modulus growth for $a : \mathbb{Z} \to \mathbb{N} \to \mathbb{C}$:
$\exists B, A_0 \ge 0$, $\|a_k(j)\| \le B (1 + |k|)^{A_0} j$ ($j \ge 1$). -/
def HasPolyUniformModulusGrowth (a : ℤ → ℕ → ℂ) : Prop :=
  ∃ B A₀ : ℝ, 0 ≤ B ∧ 0 ≤ A₀ ∧
    ∀ (k : ℤ) (j : ℕ), 1 ≤ j → ‖a k j‖ ≤ B * (1 + |(k : ℝ)|) ^ A₀ * (j : ℝ)

/-- Defining equality for `AutomorphicForm.HasPolyUniformModulusGrowth`. -/
theorem hasPolyUniformModulusGrowth_def (a : ℤ → ℕ → ℂ) :
    HasPolyUniformModulusGrowth a = ∃ B A₀ : ℝ, 0 ≤ B ∧ 0 ≤ A₀ ∧
      ∀ (k : ℤ) (j : ℕ), 1 ≤ j → ‖a k j‖ ≤ B * (1 + |(k : ℝ)|) ^ A₀ * (j : ℝ) := by rfl

/-- Equivalence characterization of `AutomorphicForm.HasPolyUniformModulusGrowth`. -/
@[simp, grind =]
theorem hasPolyUniformModulusGrowth_iff (a : ℤ → ℕ → ℂ) :
    HasPolyUniformModulusGrowth a ↔ ∃ B A₀ : ℝ, 0 ≤ B ∧ 0 ≤ A₀ ∧
      ∀ (k : ℤ) (j : ℕ), 1 ≤ j → ‖a k j‖ ≤ B * (1 + |(k : ℝ)|) ^ A₀ * (j : ℝ) := by rfl

/-- Polynomially uniform sub-convex cancellation for $a : \mathbb{Z} \to \mathbb{N} \to \mathbb{C}$.
-/
def HasPolyUniformSubconvexCancellation (a : ℤ → ℕ → ℂ) : Prop :=
  ∃ δ C A : ℝ, 0 < δ ∧ δ < 3 / 2 ∧ 0 < C ∧ 0 ≤ A ∧ ∀ (k : ℤ) (M : ℕ),
    ‖∑ j ∈ range M, a k (j + 1)‖ ≤ C * (1 + |(k : ℝ)|) ^ A * (M : ℝ) ^ ((3 : ℝ) / 2 - δ)

/-- Defining equality for `AutomorphicForm.HasPolyUniformSubconvexCancellation`. -/
theorem hasPolyUniformSubconvexCancellation_def (a : ℤ → ℕ → ℂ) :
    HasPolyUniformSubconvexCancellation a = ∃ δ C A : ℝ, 0 < δ ∧ δ < 3 / 2 ∧ 0 < C ∧ 0 ≤ A ∧
      ∀ (k : ℤ) (M : ℕ), ‖∑ j ∈ range M, a k (j + 1)‖ ≤
        C * (1 + |(k : ℝ)|) ^ A * (M : ℝ) ^ ((3 : ℝ) / 2 - δ) := by rfl

/-- Equivalence characterization of `AutomorphicForm.HasPolyUniformSubconvexCancellation`. -/
@[simp, grind =]
theorem hasPolyUniformSubconvexCancellation_iff (a : ℤ → ℕ → ℂ) :
    HasPolyUniformSubconvexCancellation a ↔ ∃ δ C A : ℝ, 0 < δ ∧ δ < 3 / 2 ∧ 0 < C ∧ 0 ≤ A ∧
      ∀ (k : ℤ) (M : ℕ), ‖∑ j ∈ range M, a k (j + 1)‖ ≤
        C * (1 + |(k : ℝ)|) ^ A * (M : ℝ) ^ ((3 : ℝ) / 2 - δ) := by rfl

/-- Polynomially uniform continuation past $3/4$ for $a : \mathbb{Z} \to \mathbb{N} \to \mathbb{C}$.
-/
def HasPolyUniformKloostermanContinuation (N : ℕ) (a : ℤ → ℕ → ℂ) : Prop :=
  ∃ (σ₀ C₁ A₁ : ℝ) (F : ℤ → ℂ → ℂ), σ₀ < 3 / 4 ∧ 0 ≤ C₁ ∧ 0 ≤ A₁ ∧
    (∀ k : ℤ, DifferentiableOn ℂ (F k) {s : ℂ | σ₀ < s.re}) ∧
    (∀ (k : ℤ) (s : ℂ), 1 < s.re → F k s = kloostermanZetaSeries N (a k) s) ∧
    (∀ k : ℤ, Tendsto (kloostermanZetaPartialSum N (a k) (3 / 4)) atTop (𝓝 (F k (3 / 4)))) ∧
    (∀ k : ℤ, ‖F k (3 / 4)‖ ≤ C₁ * (1 + |(k : ℝ)|) ^ A₁)

/-- Defining equality for `AutomorphicForm.HasPolyUniformKloostermanContinuation`. -/
theorem hasPolyUniformKloostermanContinuation_def (N : ℕ) (a : ℤ → ℕ → ℂ) :
    HasPolyUniformKloostermanContinuation N a =
      ∃ (σ₀ C₁ A₁ : ℝ) (F : ℤ → ℂ → ℂ), σ₀ < 3 / 4 ∧ 0 ≤ C₁ ∧ 0 ≤ A₁ ∧
        (∀ k : ℤ, DifferentiableOn ℂ (F k) {s : ℂ | σ₀ < s.re}) ∧
        (∀ (k : ℤ) (s : ℂ), 1 < s.re → F k s = kloostermanZetaSeries N (a k) s) ∧
        (∀ k : ℤ, Tendsto (kloostermanZetaPartialSum N (a k) (3 / 4)) atTop (𝓝 (F k (3 / 4)))) ∧
        (∀ k : ℤ, ‖F k (3 / 4)‖ ≤ C₁ * (1 + |(k : ℝ)|) ^ A₁) := by rfl

/-- Equivalence characterization of `AutomorphicForm.HasPolyUniformKloostermanContinuation`. -/
@[simp, grind =]
theorem hasPolyUniformKloostermanContinuation_iff (N : ℕ) (a : ℤ → ℕ → ℂ) :
    HasPolyUniformKloostermanContinuation N a ↔
      ∃ (σ₀ C₁ A₁ : ℝ) (F : ℤ → ℂ → ℂ), σ₀ < 3 / 4 ∧ 0 ≤ C₁ ∧ 0 ≤ A₁ ∧
        (∀ k : ℤ, DifferentiableOn ℂ (F k) {s : ℂ | σ₀ < s.re}) ∧
        (∀ (k : ℤ) (s : ℂ), 1 < s.re → F k s = kloostermanZetaSeries N (a k) s) ∧
        (∀ k : ℤ, Tendsto (kloostermanZetaPartialSum N (a k) (3 / 4)) atTop (𝓝 (F k (3 / 4)))) ∧
        (∀ k : ℤ, ‖F k (3 / 4)‖ ≤ C₁ * (1 + |(k : ℝ)|) ^ A₁) := by rfl

/-- Exponent-$2$ multiplier congruence: whenever $h \mid \gcd(N, 24)$ and $\gcd(|d|, N) = 1$,
$d^2 \equiv 1 \pmod{h}$. -/
theorem sq_modEq_one_of_dvd_gcd_twentyFour_of_coprime {N h : ℕ} (hh : h ∣ Nat.gcd N 24) {d : ℤ}
    (hd : Nat.Coprime d.natAbs N) : d ^ 2 ≡ 1 [ZMOD (h : ℤ)] := by
  have hhN : h ∣ N := hh.trans (Nat.gcd_dvd_left N 24)
  have hh24 : h ∣ 24 := hh.trans (Nat.gcd_dvd_right N 24)
  have hd_h : Nat.Coprime d.natAbs h := hd.coprime_dvd_right hhN
  set g8 := Nat.gcd h 8; set g3 := Nat.gcd h 3
  have hdvd_prod : h ∣ g8 * g3 := dvd_of_eq ((Nat.gcd_eq_left hh24).symm.trans
    (Nat.Coprime.gcd_mul h (by decide : Nat.Coprime 8 3)))
  have hg8_dvd : (g8 : ℤ) ∣ d ^ 2 - 1 := by
    by_cases h2 : 2 ∣ g8
    · have hnot2 : ¬ (2 : ℤ) ∣ d := fun h2d ↦
        (Nat.prime_two.coprime_iff_not_dvd.mp
          (hd_h.coprime_dvd_right (h2.trans (Nat.gcd_dvd_left h 8))).symm) (Int.natCast_dvd.mp h2d)
      obtain ⟨m, rfl⟩ : Odd d := Int.not_even_iff_odd.mp fun he ↦ hnot2 (even_iff_two_dvd.mp he)
      have h8 : (8 : ℤ) ∣ (2 * m + 1) ^ 2 - 1 := by
        rcases Int.even_or_odd m with ⟨u, rfl⟩ | ⟨u, rfl⟩
        · exact ⟨u * (2 * u + 1), by ring⟩
        · exact ⟨(2 * u + 1) * (u + 1), by ring⟩
      exact (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right h 8)).trans h8
    · have hg8_eq : g8 = 1 := by
        by_contra hne1
        obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne1
        have hg8_8 : g8 ∣ 2 ^ 3 := Nat.gcd_dvd_right h 8
        have hp2 : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp
          (hp.dvd_of_dvd_pow (hpg.trans hg8_8))).resolve_left hp.ne_one
        exact h2 (hp2 ▸ hpg)
      rw [hg8_eq]; simp
  have hg3_dvd : (g3 : ℤ) ∣ d ^ 2 - 1 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (Nat.gcd_dvd_right h 3) with hg1 | hg3_eq
    · dsimp only [g3]; rw [hg1]; simp
    · have hnot3 : ¬ (3 : ℤ) ∣ d := fun h3d ↦
        ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mp
          (hd_h.coprime_dvd_right (hg3_eq ▸ Nat.gcd_dvd_left h 3)).symm) (Int.natCast_dvd.mp h3d)
      dsimp only [g3]; rw [hg3_eq]
      rcases (by omega : d % 3 = 1 ∨ d % 3 = 2) with hr1 | hr2
      · obtain ⟨q, hq⟩ : (3 : ℤ) ∣ d - 1 := ⟨d / 3, by omega⟩
        exact ⟨q * (d + 1), by linear_combination (d + 1) * hq⟩
      · obtain ⟨q, hq⟩ : (3 : ℤ) ∣ d + 1 := ⟨(d + 1) / 3, by omega⟩
        exact ⟨q * (d - 1), by linear_combination (d - 1) * hq⟩
  have hcop_g : IsCoprime (g8 : ℤ) (g3 : ℤ) :=
    Nat.Coprime.isCoprime ((Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right h 8)
      (by decide : Nat.Coprime 8 3)).coprime_dvd_right (Nat.gcd_dvd_right h 3))
  have hprod_dvd : ((g8 * g3 : ℕ) : ℤ) ∣ d ^ 2 - 1 := by
    rw [Nat.cast_mul]; exact hcop_g.mul_dvd hg8_dvd hg3_dvd
  obtain ⟨w, hw⟩ := (Int.natCast_dvd_natCast.mpr hdvd_prod).trans hprod_dvd
  exact Int.modEq_iff_dvd.mpr ⟨-w, by linarith⟩

/-- Explicit polynomially uniform linear modulus bound $\|a_{k, N, h}(j)\| \le N (1 + |k|)^0 j$. -/
theorem norm_etaInvCubeLevelSeq_le (k : ℤ) (N h j : ℕ) :
    ‖etaInvCubeLevelSeq k N h j‖ ≤ (N : ℝ) * (1 + |(k : ℝ)|) ^ (0 : ℝ) * (j : ℝ) := by
  rw [Real.rpow_zero, mul_one, etaInvCubeLevelSeq_def]
  exact (GaussSum.norm_etaInvCubeKloostermanSum_le k (j * N) fun d _ ↦
    (norm_levelTwistWeight N h (j * N) d).le).trans_eq (by push_cast; ring)

/-- `AutomorphicForm.etaInvCubeLevelSeq` satisfies `AutomorphicForm.HasPolyUniformModulusGrowth`
with constant $N$ and exponent $A_0 = 0$. -/
theorem hasPolyUniformModulusGrowth_etaInvCubeLevelSeq (N h : ℕ) :
    HasPolyUniformModulusGrowth (fun k j ↦ etaInvCubeLevelSeq k N h j) :=
  ⟨(N : ℝ), 0, Nat.cast_nonneg N, le_rfl, fun k j _ ↦ norm_etaInvCubeLevelSeq_le k N h j⟩

/-- `AutomorphicForm.etaInvCubeLevelSeq k N h` has linear modulus growth. -/
theorem hasLinearModulusGrowth_etaInvCubeLevelSeq (k : ℤ) (N h : ℕ) :
    HasLinearModulusGrowth (etaInvCubeLevelSeq k N h) :=
  ⟨(N : ℝ), Nat.cast_nonneg N, fun j _ ↦ by simpa using norm_etaInvCubeLevelSeq_le k N h j⟩

private lemma summable_shift_nat_rpow {p : ℝ} (hp : p < -1) :
    Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ p) :=
  (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hp)

private lemma sub_le_re_of_mem_ball {s₀ w : ℂ} {r : ℝ} (hw : w ∈ Metric.ball s₀ r) :
    s₀.re - r ≤ w.re := by
  have hdist := (Complex.abs_re_le_norm (w - s₀)).trans_lt (mem_ball_iff_norm.mp hw)
  rw [Complex.sub_re] at hdist; linarith [(abs_lt.mp hdist).1]

private lemma norm_kloostermanZetaTerm_le_of_re_ge {N : ℕ} (hN : 0 < N) {a : ℕ → ℂ} {B : ℝ}
    (hB : ∀ j : ℕ, 1 ≤ j → ‖a j‖ ≤ B * (j : ℝ)) {σ₁ : ℝ} {s : ℂ} (hs : σ₁ ≤ s.re) (j : ℕ) :
    ‖kloostermanZetaTerm N a s j‖ ≤
      (max B 0 * (N : ℝ) ^ (-2 * σ₁)) * ((j + 1 : ℕ) : ℝ) ^ (1 - 2 * σ₁) := by
  have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [kloostermanZetaTerm_def, norm_mul, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  have hrpow_le : (((j + 1) * N : ℕ) : ℝ) ^ (-2 * s).re ≤ (((j + 1) * N : ℕ) : ℝ) ^ (-2 * σ₁) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos j) hN)
      (by simp; linarith)
  have ha_le : ‖a (j + 1)‖ ≤ max B 0 * ((j + 1 : ℕ) : ℝ) :=
    (hB (j + 1) (Nat.succ_le_succ (Nat.zero_le j))).trans
      (mul_le_mul_of_nonneg_right (le_max_left B 0) hj1_pos.le)
  calc (((j + 1) * N : ℕ) : ℝ) ^ (-2 * s).re * ‖a (j + 1)‖
    _ ≤ (((j + 1) * N : ℕ) : ℝ) ^ (-2 * σ₁) * (max B 0 * ((j + 1 : ℕ) : ℝ)) :=
        mul_le_mul hrpow_le ha_le (norm_nonneg _) (by positivity)
    _ = (max B 0 * (N : ℝ) ^ (-2 * σ₁)) * (((j + 1 : ℕ) : ℝ) ^ (-2 * σ₁) * ((j + 1 : ℕ) : ℝ)) := by
        rw [Nat.cast_mul, Real.mul_rpow hj1_pos.le hN_pos.le]; ring
    _ = (max B 0 * (N : ℝ) ^ (-2 * σ₁)) * ((j + 1 : ℕ) : ℝ) ^ (1 - 2 * σ₁) := by
        rw [← Real.rpow_add_one hj1_pos.ne' (-2 * σ₁)]; congr 2; ring

/-- Absolute convergence of `AutomorphicForm.kloostermanZetaTerm` on $\{\mathrm{Re}(s) > 1\}$ under
`AutomorphicForm.HasLinearModulusGrowth` for $N > 0$. -/
theorem summable_norm_kloostermanZetaTerm_of_one_lt_re {N : ℕ} (hN : 0 < N) {a : ℕ → ℂ}
    (ha : HasLinearModulusGrowth a) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun j : ℕ ↦ ‖kloostermanZetaTerm N a s j‖) := by
  obtain ⟨B, _, hB⟩ := ha
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun j ↦ norm_kloostermanZetaTerm_le_of_re_ge hN hB le_rfl j)
    ((summable_shift_nat_rpow (by linarith : 1 - 2 * s.re < -1)).mul_left _)

/-- Holomorphy of `AutomorphicForm.kloostermanZetaSeries` on $\{\mathrm{Re}(s) > 1\}$ under
`AutomorphicForm.HasLinearModulusGrowth` for $N > 0$. -/
theorem differentiableOn_kloostermanZetaSeries_re_gt_one {N : ℕ} (hN : 0 < N) {a : ℕ → ℂ}
    (ha : HasLinearModulusGrowth a) :
    DifferentiableOn ℂ (kloostermanZetaSeries N a) {s : ℂ | 1 < s.re} := by
  obtain ⟨B, _, hB⟩ := ha
  intro s₀ hs₀
  have hs₀' : 1 < s₀.re := hs₀
  let r : ℝ := (s₀.re - 1) / 2
  have hr : 0 < r := by dsimp only [r]; linarith
  let σ₁ : ℝ := s₀.re - r
  have hsum : Summable (fun j : ℕ ↦
      (max B 0 * (N : ℝ) ^ (-2 * σ₁)) * ((j + 1 : ℕ) : ℝ) ^ (1 - 2 * σ₁)) :=
    (summable_shift_nat_rpow (by dsimp only [σ₁, r]; linarith : 1 - 2 * σ₁ < -1)).mul_left _
  have hdiff_term : ∀ j : ℕ,
      DifferentiableOn ℂ (fun w : ℂ ↦ kloostermanZetaTerm N a w j) (Metric.ball s₀ r) := fun j ↦ by
    have hc_ne : (((j + 1) * N : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.succ_pos j) hN).ne'
    simp_rw [kloostermanZetaTerm_def]
    exact (((differentiable_id.const_mul (-2)).const_cpow (Or.inl hc_ne)).mul_const
      (a (j + 1))).differentiableOn
  have hball : DifferentiableOn ℂ (kloostermanZetaSeries N a) (Metric.ball s₀ r) := by
    rw [funext (kloostermanZetaSeries_def N a)]
    exact differentiableOn_tsum_of_summable_norm hsum hdiff_term Metric.isOpen_ball
      fun j _ hw ↦ norm_kloostermanZetaTerm_le_of_re_ge hN hB (sub_le_re_of_mem_ball hw) j
  exact (hball.differentiableAt (Metric.ball_mem_nhds s₀ hr)).differentiableWithinAt

/-- Absolute convergence of $Z(s; N, a_{k, N, h})$ on $\{\mathrm{Re}(s) > 1\}$ for $N > 0$. -/
theorem summable_etaInvCubeLevelSeq_of_one_lt_re (k : ℤ) {N : ℕ} (hN : 0 < N) (h : ℕ)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun j : ℕ ↦ ‖kloostermanZetaTerm N (etaInvCubeLevelSeq k N h) s j‖) :=
  summable_norm_kloostermanZetaTerm_of_one_lt_re hN
    (hasLinearModulusGrowth_etaInvCubeLevelSeq k N h) hs

/-- Holomorphy of $Z(s; N, a_{k, N, h})$ on $\{\mathrm{Re}(s) > 1\}$ for $N > 0$. -/
theorem differentiableOn_etaInvCubeLevelSeq_re_gt_one (k : ℤ) {N : ℕ} (hN : 0 < N) (h : ℕ) :
    DifferentiableOn ℂ (kloostermanZetaSeries N (etaInvCubeLevelSeq k N h)) {s : ℂ | 1 < s.re} :=
  differentiableOn_kloostermanZetaSeries_re_gt_one hN
    (hasLinearModulusGrowth_etaInvCubeLevelSeq k N h)

private lemma sum_cpow_mul_eq_abel (a : ℕ → ℂ) (s : ℂ) (M : ℕ) :
    ∑ j ∈ range (M + 1), ((j + 1 : ℕ) : ℂ) ^ (-2 * s) * a (j + 1) =
      (∑ m ∈ range (M + 1), a (m + 1)) * ((M + 1 : ℕ) : ℂ) ^ (-2 * s) +
        ∑ j ∈ range M, kloostermanZetaAbelTerm a s j := by
  induction M with
  | zero => simp [kloostermanZetaAbelTerm_def, mul_comm]
  | succ M ih =>
    rw [sum_range_succ (fun j ↦ ((j + 1 : ℕ) : ℂ) ^ (-2 * s) * a (j + 1)) (M + 1), ih,
      sum_range_succ (fun j ↦ kloostermanZetaAbelTerm a s j) M,
      sum_range_succ (fun m ↦ a (m + 1)) (M + 1), kloostermanZetaAbelTerm_def]; ring

private lemma norm_natCast_cpow_sub_succ_le {s : ℂ} (hs : 0 < s.re) (j : ℕ) :
    ‖((j + 1 : ℕ) : ℂ) ^ (-2 * s) - ((j + 2 : ℕ) : ℂ) ^ (-2 * s)‖ ≤
      2 * ‖s‖ * ((j + 1 : ℕ) : ℝ) ^ (-2 * s.re - 1) := by
  have hs_ne : -2 * s ≠ 0 := fun h0 ↦ by linarith [show -2 * s.re = 0 by simpa using congrArg re h0]
  have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
  let a₀ : ℝ := ((j + 1 : ℕ) : ℝ); let b₀ : ℝ := ((j + 2 : ℕ) : ℝ)
  have hab : a₀ ≤ b₀ := by dsimp only [a₀, b₀]; exact_mod_cast Nat.le_succ (j + 1)
  have hderiv : ∀ t ∈ Set.Icc a₀ b₀, HasDerivWithinAt (fun x : ℝ ↦ (x : ℂ) ^ (-2 * s))
      ((-2 * s) * (t : ℂ) ^ (-2 * s - 1)) (Set.Icc a₀ b₀) t := fun t ht ↦
    (hasDerivAt_ofReal_cpow_const (by linarith [ht.1]) hs_ne).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc a₀ b₀,
      ‖(-2 * s) * (t : ℂ) ^ (-2 * s - 1)‖ ≤ 2 * ‖s‖ * a₀ ^ (-2 * s.re - 1) := fun t ht ↦ by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
      Complex.norm_cpow_eq_rpow_re_of_pos (lt_of_lt_of_le hj1_pos ht.1),
      show (-2 * s - 1).re = -2 * s.re - 1 by simp]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hj1_pos ht.1 (by linarith))
      (by positivity)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc a₀ b₀) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
  rw [show b₀ - a₀ = 1 by dsimp only [a₀, b₀]; push_cast; ring, norm_one, mul_one,
    norm_sub_rev] at hmvt
  simpa [a₀, b₀] using hmvt

private lemma norm_kloostermanZetaAbelTerm_le {a : ℕ → ℂ} {δ C : ℝ} (hδ32 : δ < 3 / 2) (hC : 0 < C)
    (hsum : ∀ M : ℕ, ‖∑ m ∈ range M, a (m + 1)‖ ≤ C * (M : ℝ) ^ ((3 : ℝ) / 2 - δ))
    {σ₁ R : ℝ} (hσ₁ : 3 / 4 - δ / 2 < σ₁) {s : ℂ} (hs_re : σ₁ ≤ s.re) (hs_norm : ‖s‖ ≤ R)
    (j : ℕ) :
    ‖kloostermanZetaAbelTerm a s j‖ ≤
      (2 * C * max R 0) * ((j + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - δ - 2 * σ₁) := by
  have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
  rw [kloostermanZetaAbelTerm_def, norm_mul]
  have h2' : ‖((j + 1 : ℕ) : ℂ) ^ (-2 * s) - ((j + 2 : ℕ) : ℂ) ^ (-2 * s)‖ ≤
      (2 * max R 0) * ((j + 1 : ℕ) : ℝ) ^ (-2 * σ₁ - 1) :=
    (norm_natCast_cpow_sub_succ_le (by linarith) j).trans (mul_le_mul
      (by linarith [le_max_left R 0]) (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast Nat.succ_pos j) (by linarith)) (by positivity) (by positivity))
  calc ‖∑ m ∈ range (j + 1), a (m + 1)‖ *
        ‖((j + 1 : ℕ) : ℂ) ^ (-2 * s) - ((j + 2 : ℕ) : ℂ) ^ (-2 * s)‖
    _ ≤ (C * ((j + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2 - δ)) *
          ((2 * max R 0) * ((j + 1 : ℕ) : ℝ) ^ (-2 * σ₁ - 1)) :=
        mul_le_mul (hsum (j + 1)) h2' (norm_nonneg _) (by positivity)
    _ = (2 * C * max R 0) * (((j + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2 - δ) *
          ((j + 1 : ℕ) : ℝ) ^ (-2 * σ₁ - 1)) := by ring
    _ = (2 * C * max R 0) * ((j + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - δ - 2 * σ₁) := by
        rw [← Real.rpow_add hj1_pos]; congr 2; ring

/-- Absolute convergence of `AutomorphicForm.kloostermanZetaAbelTerm` on
$\{\mathrm{Re}(s) > 3/4 - \delta / 2\}$ under sub-convex summatory cancellation. -/
theorem summable_kloostermanZetaAbelTerm {a : ℕ → ℂ} {δ C : ℝ} (hδ32 : δ < 3 / 2) (hC : 0 < C)
    (hsum : ∀ M : ℕ, ‖∑ m ∈ range M, a (m + 1)‖ ≤ C * (M : ℝ) ^ ((3 : ℝ) / 2 - δ))
    {s : ℂ} (hs : 3 / 4 - δ / 2 < s.re) :
    Summable (fun j : ℕ ↦ ‖kloostermanZetaAbelTerm a s j‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun j ↦ norm_kloostermanZetaAbelTerm_le hδ32 hC hsum hs le_rfl le_rfl j)
    ((summable_shift_nat_rpow (by linarith : (1 : ℝ) / 2 - δ - 2 * s.re < -1)).mul_left _)

/-- Holomorphy of `AutomorphicForm.kloostermanZetaAbelSeries` on
$\{\mathrm{Re}(s) > 3/4 - \delta / 2\}$ for $N > 0$ under sub-convex summatory cancellation. -/
theorem differentiableOn_kloostermanZetaAbelSeries {N : ℕ} (hN : 0 < N) {a : ℕ → ℂ} {δ C : ℝ}
    (hδ32 : δ < 3 / 2) (hC : 0 < C)
    (hsum : ∀ M : ℕ, ‖∑ m ∈ range M, a (m + 1)‖ ≤ C * (M : ℝ) ^ ((3 : ℝ) / 2 - δ)) :
    DifferentiableOn ℂ (kloostermanZetaAbelSeries N a) {s : ℂ | 3 / 4 - δ / 2 < s.re} := by
  have hN_diff : DifferentiableOn ℂ (fun w : ℂ ↦ (N : ℂ) ^ (-2 * w))
      {s : ℂ | 3 / 4 - δ / 2 < s.re} :=
    ((differentiable_id.const_mul (-2)).const_cpow
      (Or.inl (Nat.cast_ne_zero.mpr hN.ne'))).differentiableOn
  rw [funext (kloostermanZetaAbelSeries_def N a)]
  refine hN_diff.mul fun s₀ hs₀ ↦ ?_
  have hs₀' : 3 / 4 - δ / 2 < s₀.re := hs₀
  let r : ℝ := (s₀.re - (3 / 4 - δ / 2)) / 2
  have hr : 0 < r := by dsimp only [r]; linarith
  let σ₁ : ℝ := s₀.re - r; let R : ℝ := ‖s₀‖ + r
  have hσ₁ : 3 / 4 - δ / 2 < σ₁ := by dsimp only [σ₁, r]; linarith
  have hmaj : Summable (fun j : ℕ ↦
      (2 * C * max R 0) * ((j + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - δ - 2 * σ₁)) :=
    (summable_shift_nat_rpow (by linarith : (1 : ℝ) / 2 - δ - 2 * σ₁ < -1)).mul_left _
  have hterm_diff : ∀ j : ℕ,
      DifferentiableOn ℂ (fun w : ℂ ↦ kloostermanZetaAbelTerm a w j) (Metric.ball s₀ r) :=
    fun j ↦ by
    have hj1 : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_pos j).ne'
    have hj2 : ((j + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_pos (j + 1)).ne'
    simp_rw [kloostermanZetaAbelTerm_def]
    exact ((differentiable_const _).mul
      (((differentiable_id.const_mul (-2)).const_cpow (Or.inl hj1)).sub
        ((differentiable_id.const_mul (-2)).const_cpow (Or.inl hj2)))).differentiableOn
  have hball : DifferentiableOn ℂ (fun w : ℂ ↦ ∑' j : ℕ, kloostermanZetaAbelTerm a w j)
      (Metric.ball s₀ r) :=
    differentiableOn_tsum_of_summable_norm hmaj hterm_diff Metric.isOpen_ball fun j w hw ↦
      norm_kloostermanZetaAbelTerm_le hδ32 hC hsum hσ₁ (sub_le_re_of_mem_ball hw)
        (by dsimp only [R]; linarith [norm_sub_norm_le w s₀, mem_ball_iff_norm.mp hw]) j
  exact (hball.differentiableAt (Metric.ball_mem_nhds s₀ hr)).differentiableWithinAt

/-- Ordered Dirichlet partial sums $Z_M(s; N, a)$ converge to $Z_{\mathrm{Abel}}(s; N, a)$
throughout $\{\mathrm{Re}(s) > 3/4 - \delta / 2\}$. -/
theorem tendsto_kloostermanZetaPartialSum_kloostermanZetaAbelSeries (N : ℕ) {a : ℕ → ℂ} {δ C : ℝ}
    (hδ32 : δ < 3 / 2) (hC : 0 < C)
    (hsum : ∀ M : ℕ, ‖∑ m ∈ range M, a (m + 1)‖ ≤ C * (M : ℝ) ^ ((3 : ℝ) / 2 - δ))
    {s : ℂ} (hs : 3 / 4 - δ / 2 < s.re) :
    Tendsto (kloostermanZetaPartialSum N a s) atTop (𝓝 (kloostermanZetaAbelSeries N a s)) := by
  have hbnd_zero : Tendsto (fun M : ℕ ↦
      (∑ m ∈ range (M + 1), a (m + 1)) * ((M + 1 : ℕ) : ℂ) ^ (-2 * s)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun M ↦ ?_)
      (by simpa using ((tendsto_rpow_neg_atTop
        (by linarith : 0 < 2 * s.re + δ - (3 : ℝ) / 2)).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul C)
    have hM_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos M)
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hM_pos,
      show (-2 * s).re = -2 * s.re by simp]
    exact (mul_le_mul_of_nonneg_right (hsum (M + 1)) (by positivity)).trans_eq (by
      rw [mul_assoc, ← Real.rpow_add hM_pos, Nat.cast_add, Nat.cast_one]; congr 2; ring)
  have htsum := (summable_kloostermanZetaAbelTerm hδ32 hC hsum hs).of_norm.hasSum.tendsto_sum_nat
  have hshift : Tendsto (fun M : ℕ ↦ kloostermanZetaPartialSum N a s (M + 1)) atTop
      (𝓝 (kloostermanZetaAbelSeries N a s)) := by
    have heq : (fun M : ℕ ↦ kloostermanZetaPartialSum N a s (M + 1)) =
        fun M : ℕ ↦ (N : ℂ) ^ (-2 * s) *
          ((∑ m ∈ range (M + 1), a (m + 1)) * ((M + 1 : ℕ) : ℂ) ^ (-2 * s) +
            ∑ j ∈ range M, kloostermanZetaAbelTerm a s j) := by
      ext M; rw [kloostermanZetaPartialSum_def, ← sum_cpow_mul_eq_abel, mul_sum]
      exact sum_congr rfl fun j _ ↦ by
        rw [kloostermanZetaTerm_def, Nat.cast_mul, Complex.natCast_mul_cpow]; ring
    rw [heq, kloostermanZetaAbelSeries_def]
    simpa using (hbnd_zero.add htsum).const_mul ((N : ℂ) ^ (-2 * s))
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-- Agreement $Z_{\mathrm{Abel}}(s; N, a) = Z(s; N, a)$ on $\{\mathrm{Re}(s) > 1\}$ for $N > 0$
under linear modulus growth and sub-convex cancellation. -/
theorem kloostermanZetaAbelSeries_eq_kloostermanZetaSeries {N : ℕ} (hN : 0 < N) {a : ℕ → ℂ}
    (hlin : HasLinearModulusGrowth a) {δ C : ℝ} (hδ0 : 0 < δ) (hδ32 : δ < 3 / 2) (hC : 0 < C)
    (hsum : ∀ M : ℕ, ‖∑ m ∈ range M, a (m + 1)‖ ≤ C * (M : ℝ) ^ ((3 : ℝ) / 2 - δ))
    {s : ℂ} (hs : 1 < s.re) :
    kloostermanZetaAbelSeries N a s = kloostermanZetaSeries N a s := by
  have ht1 := tendsto_kloostermanZetaPartialSum_kloostermanZetaAbelSeries N hδ32 hC hsum
    (by linarith : 3 / 4 - δ / 2 < s.re)
  have ht2 : Tendsto (kloostermanZetaPartialSum N a s) atTop (𝓝 (kloostermanZetaSeries N a s)) := by
    rw [funext (kloostermanZetaPartialSum_def N a s), kloostermanZetaSeries_def]
    exact (summable_norm_kloostermanZetaTerm_of_one_lt_re hN hlin hs).of_norm.hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique ht1 ht2

/-- **Pointwise Abel Continuation**: if $N > 0$ and $a : \mathbb{N} \to \mathbb{C}$ satisfies
`AutomorphicForm.HasLinearModulusGrowth` and `AutomorphicForm.HasSubconvexKloostermanCancellation`,
then $(N, a)$ satisfies `AutomorphicForm.HasKloostermanZetaContinuation`. -/
theorem hasKloostermanZetaContinuation_of_subconvex {N : ℕ} (hN : 0 < N) {a : ℕ → ℂ}
    (hlin : HasLinearModulusGrowth a) (hsub : HasSubconvexKloostermanCancellation a) :
    HasKloostermanZetaContinuation N a := by
  rw [hasSubconvexKloostermanCancellation_iff] at hsub
  obtain ⟨δ, C, hδ0, hδ32, hC, hsum⟩ := hsub
  rw [hasKloostermanZetaContinuation_iff]
  refine ⟨3 / 4 - δ / 2, kloostermanZetaAbelSeries N a, by linarith,
    differentiableOn_kloostermanZetaAbelSeries hN hδ32 hC hsum,
    fun s hs ↦ kloostermanZetaAbelSeries_eq_kloostermanZetaSeries hN hlin hδ0 hδ32 hC hsum hs, ?_⟩
  have hre34 : (3 / 4 : ℂ).re = 3 / 4 := by norm_num
  exact tendsto_kloostermanZetaPartialSum_kloostermanZetaAbelSeries N hδ32 hC hsum
    (by linarith [hre34])

/-- **Polynomially Uniform Abel Continuation**: if $N > 0$ and
$a : \mathbb{Z} \to \mathbb{N} \to \mathbb{C}$ satisfies
`AutomorphicForm.HasPolyUniformModulusGrowth` and
`AutomorphicForm.HasPolyUniformSubconvexCancellation`, then $(N, a)$ satisfies
`AutomorphicForm.HasPolyUniformKloostermanContinuation`. -/
theorem hasPolyUniformKloostermanContinuation_of_subconvex {N : ℕ} (hN : 0 < N)
    {a : ℤ → ℕ → ℂ} (hlin : HasPolyUniformModulusGrowth a)
    (hsub : HasPolyUniformSubconvexCancellation a) :
    HasPolyUniformKloostermanContinuation N a := by
  rw [hasPolyUniformModulusGrowth_iff] at hlin; rw [hasPolyUniformSubconvexCancellation_iff] at hsub
  obtain ⟨B, A₀, hB0, _, hB⟩ := hlin; obtain ⟨δ, C, A, hδ0, hδ32, hC, hA, hsum⟩ := hsub
  let S : ℝ := ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-1 - δ)
  have hS_sum : Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ (-1 - δ)) :=
    summable_shift_nat_rpow (by linarith)
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  let C₁ : ℝ := (3 / 2) * C * (N : ℝ) ^ (-(3 : ℝ) / 2) * S
  have hCk : ∀ k : ℤ, 0 < C * (1 + |(k : ℝ)|) ^ A := fun k ↦ by positivity
  have hre34 : (3 / 4 : ℂ).re = 3 / 4 := by norm_num
  have hnorm34 : ‖(3 / 4 : ℂ)‖ = 3 / 4 := by norm_num
  rw [hasPolyUniformKloostermanContinuation_iff]
  refine ⟨3 / 4 - δ / 2, C₁, A, fun k s ↦ kloostermanZetaAbelSeries N (a k) s, by linarith,
    by dsimp only [C₁]; positivity, hA,
    fun k ↦ differentiableOn_kloostermanZetaAbelSeries hN hδ32 (hCk k) (hsum k),
    fun k s hs ↦ kloostermanZetaAbelSeries_eq_kloostermanZetaSeries hN
      (hasLinearModulusGrowth_iff _ |>.mpr ⟨B * (1 + |(k : ℝ)|) ^ A₀, by positivity, hB k⟩)
      hδ0 hδ32 (hCk k) (hsum k) hs,
    fun k ↦ tendsto_kloostermanZetaPartialSum_kloostermanZetaAbelSeries N hδ32 (hCk k) (hsum k)
      (by linarith [hre34]), fun k ↦ ?_⟩
  dsimp only
  have hN_norm : ‖(N : ℂ) ^ (-2 * (3 / 4 : ℂ))‖ = (N : ℝ) ^ (-(3 : ℝ) / 2) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hN),
      show (-2 * (3 / 4 : ℂ)).re = -(3 : ℝ) / 2 by norm_num]
  have hterm : ∀ j : ℕ, ‖kloostermanZetaAbelTerm (a k) (3 / 4) j‖ ≤
      ((3 / 2) * C * (1 + |(k : ℝ)|) ^ A) * ((j + 1 : ℕ) : ℝ) ^ (-1 - δ) := fun j ↦ by
    have hb := norm_kloostermanZetaAbelTerm_le hδ32 (hCk k) (hsum k)
      (σ₁ := 3 / 4) (R := 3 / 4) (s := (3 / 4 : ℂ)) (by linarith) hre34.ge hnorm34.le j
    rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 3 / 4),
      show (1 : ℝ) / 2 - δ - 2 * (3 / 4) = -1 - δ by ring] at hb
    exact hb.trans_eq (by ring)
  have hmaj := hS_sum.mul_left ((3 / 2) * C * (1 + |(k : ℝ)|) ^ A)
  have hnorm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hmaj
  have htsum_le : ‖∑' j : ℕ, kloostermanZetaAbelTerm (a k) (3 / 4) j‖ ≤
      ((3 / 2) * C * (1 + |(k : ℝ)|) ^ A) * S :=
    (norm_tsum_le_tsum_norm hnorm_sum).trans
      ((hnorm_sum.tsum_le_tsum hterm hmaj).trans_eq tsum_mul_left)
  rw [kloostermanZetaAbelSeries_def, norm_mul, hN_norm]
  exact (mul_le_mul_of_nonneg_left htsum_le (by positivity)).trans_eq (by dsimp only [C₁]; ring)

end AutomorphicForm

end
