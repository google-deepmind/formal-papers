module

public import TauCeti.Analysis.Complex.CanonicalProduct.ElementaryFactor
public import TauCeti.Analysis.Complex.DivisorFactorization

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Weierstrass Primary Factors, Canonical Divisors, and Global Quotient Factorization

This module develops the genus-$p$ Weierstrass primary factors $E_p(z)$ on $\mathbb{C}$, proves
their exact derivative, simple-zero, and quadratic-exponential tail estimates, constructs entire
functions realizing arbitrary locally finitely supported effective divisors on $\mathbb{C}$ up to
exponential factors, solves the global signed-divisor problem via coprime entire functions, and
establishes the global holomorphic quotient representation $f = g / h$ along the codiscrete filter
for every meromorphic function on $\mathbb{C}$, following.

## Main declarations

- `Complex.weierstrassPrimaryFactor`, `Complex.deriv_weierstrassPrimaryFactor`,
  `Complex.analyticOrderAt_weierstrassPrimaryFactor_one`,
  `Complex.norm_weierstrassPrimaryFactor_sub_one_le`: genus-$p$ Weierstrass primary factor
  $E_p(z)$, exact derivative, simple zero at $z = 1$, and tail bound on $\|z\| \le 1 / 2$.
- `Complex.analyticOrderAt_weierstrassPrimaryFactor_div_pow_self`,
  `Complex.meromorphicOrderAt_weierstrassPrimaryFactor_div_pow`: order and vanishing of rescaled
  primary factor powers $z \mapsto E_p(z / a)^m$ ($a \neq 0$).
- `Complex.exists_differentiable_divisor_eq_natCast`,
  `Complex.exists_differentiable_divisor_eq_of_nonneg`,
  `Complex.differentiable_divisor_eq_iff_exists_exp`: Weierstrass theorem for prescribed effective
  divisors on $\mathbb{C}$ and uniqueness up to $\exp(L(z))$.
- `Complex.exists_coprime_entire_divisor_eq`: realization of any locally finitely supported signed
  divisor $D : \mathbb{C} \to \mathbb{Z}$ via coprime entire functions $g, h$.
- `Meromorphic.exists_entire_div_codiscrete`,
  `Meromorphic.exists_coprime_entire_div_codiscrete_of_not_eventuallyEq_zero`: global quotient
  representation $f = g / h$ along `Filter.codiscrete ℂ` and normal-form evaluation.
- `Complex.signedIntLatticeDivisor`, `Complex.exists_coprime_entire_signedIntLatticeDivisor`,
  `Meromorphic.exists_entire_div_codiscrete_inv_sin`: concrete non-vacuity witnesses.
-/

public section

open Complex Finset Filter Metric Set
open scoped Topology

namespace Complex

/-! ### Genus-$p$ Weierstrass Primary Factors -/

section PrimaryFactor

/-- For $p \in \mathbb{N}$ and $z \in \mathbb{C}$, the **genus-$p$ Weierstrass primary factor** is
the entire function $E_p(z) = (1 - z) \exp\bigl(\sum_{j=1}^p z^j / j\bigr)$, where the empty sum
for $p = 0$ vanishes so that $E_0(z) = 1 - z$ and $E_1(z) = (1 - z) e^z$. -/
noncomputable def weierstrassPrimaryFactor (p : ℕ) (z : ℂ) : ℂ :=
  (1 - z) * Complex.exp (∑ j ∈ Finset.Icc 1 p, z ^ j / (j : ℂ))

/-- Definitional formula for `Complex.weierstrassPrimaryFactor`. -/
theorem weierstrassPrimaryFactor_def (p : ℕ) (z : ℂ) :
    weierstrassPrimaryFactor p z =
      (1 - z) * Complex.exp (∑ j ∈ Finset.Icc 1 p, z ^ j / (j : ℂ)) :=
  (rfl)

/-- Of genus $0$, the Weierstrass primary factor is the affine factor $E_0(z) = 1 - z$. -/
@[simp, grind =]
theorem weierstrassPrimaryFactor_zero_left (z : ℂ) :
    weierstrassPrimaryFactor 0 z = 1 - z := by
  simp [weierstrassPrimaryFactor_def]

/-- Of genus $1$, `Complex.weierstrassPrimaryFactor 1` coincides with
`Complex.weierstrassFactor 1` ($z \mapsto (1 - z) e^z$). -/
theorem weierstrassPrimaryFactor_one_left (z : ℂ) :
    weierstrassPrimaryFactor 1 z = weierstrassFactor 1 z := by
  rw [weierstrassPrimaryFactor_def, weierstrassFactor_one_left]; simp

/-- Every Weierstrass primary factor is normalized to $E_p(0) = 1$ at the origin. -/
@[simp, grind =]
theorem weierstrassPrimaryFactor_zero_right (p : ℕ) :
    weierstrassPrimaryFactor p 0 = 1 := by
  rw [weierstrassPrimaryFactor_def]
  have hsum : ∑ j ∈ Finset.Icc 1 p, (0 : ℂ) ^ j / (j : ℂ) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [zero_pow (by rw [Finset.mem_Icc] at hj; omega : j ≠ 0)]
  rw [sub_zero, one_mul, hsum, Complex.exp_zero]

/-- Every Weierstrass primary factor vanishes at $z = 1$: $E_p(1) = 0$. -/
@[simp]
theorem weierstrassPrimaryFactor_one_right (p : ℕ) :
    weierstrassPrimaryFactor p 1 = 0 := by
  rw [weierstrassPrimaryFactor_def, sub_self, zero_mul]

/-- The Weierstrass primary factor $E_p(z)$ vanishes if and only if $z = 1$. -/
@[simp, grind =]
theorem weierstrassPrimaryFactor_eq_zero_iff {p : ℕ} {z : ℂ} :
    weierstrassPrimaryFactor p z = 0 ↔ z = 1 := by
  rw [weierstrassPrimaryFactor_def, mul_eq_zero, or_iff_left (Complex.exp_ne_zero _), sub_eq_zero]
  exact eq_comm

/-- Exact derivative of the genus-$p$ Weierstrass primary factor via geometric telescoping:
$E_p'(z) = -z^p \exp\bigl(\sum_{j=1}^p z^j / j\bigr)$. -/
theorem hasDerivAt_weierstrassPrimaryFactor (p : ℕ) (z : ℂ) :
    HasDerivAt (weierstrassPrimaryFactor p)
      (-z ^ p * Complex.exp (∑ j ∈ Finset.Icc 1 p, z ^ j / (j : ℂ))) z := by
  have hsum_deriv : HasDerivAt (fun w : ℂ ↦ ∑ j ∈ Finset.Icc 1 p, w ^ j / (j : ℂ))
      (∑ j ∈ Finset.Icc 1 p, z ^ (j - 1)) z := by
    refine HasDerivAt.fun_sum fun j hj ↦ ?_
    have hj_ne : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith [(Finset.mem_Icc.mp hj).1])
    convert ((hasDerivAt_pow j z).div_const (j : ℂ)) using 1
    field_simp [hj_ne]
  have hprod :
      HasDerivAt (fun w : ℂ ↦ (1 - w) * Complex.exp (∑ j ∈ Finset.Icc 1 p, w ^ j / (j : ℂ)))
        ((0 - 1) * Complex.exp (∑ j ∈ Finset.Icc 1 p, z ^ j / (j : ℂ)) +
          (1 - z) * (Complex.exp (∑ j ∈ Finset.Icc 1 p, z ^ j / (j : ℂ)) *
            ∑ j ∈ Finset.Icc 1 p, z ^ (j - 1))) z :=
    ((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z)).mul hsum_deriv.cexp
  have htelesc : (1 - z) * ∑ j ∈ Finset.Icc 1 p, z ^ (j - 1) = 1 - z ^ p := by
    have hsum : ∑ j ∈ Finset.Icc 1 p, z ^ (j - 1) = ∑ k ∈ Finset.range p, z ^ k := by
      rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]; simp
    rw [hsum]; linear_combination -(mul_geom_sum z p)
  convert hprod using 1
  · exact funext (weierstrassPrimaryFactor_def p)
  · linear_combination -Complex.exp (∑ j ∈ Finset.Icc 1 p, z ^ j / (j : ℂ)) * htelesc

/-- For every $p \in \mathbb{N}$, `Complex.weierstrassPrimaryFactor p` is entire on $\mathbb{C}$. -/
@[fun_prop]
theorem differentiable_weierstrassPrimaryFactor (p : ℕ) :
    Differentiable ℂ (weierstrassPrimaryFactor p) :=
  fun z ↦ (hasDerivAt_weierstrassPrimaryFactor p z).differentiableAt

/-- For every $p \in \mathbb{N}$ and $z \in \mathbb{C}$, `Complex.weierstrassPrimaryFactor p` is
complex analytic at $z$. -/
@[fun_prop]
theorem analyticAt_weierstrassPrimaryFactor (p : ℕ) (z : ℂ) :
    AnalyticAt ℂ (weierstrassPrimaryFactor p) z :=
  (differentiable_weierstrassPrimaryFactor p).analyticAt z

/-- For every $p \in \mathbb{N}$ and $U \subseteq \mathbb{C}$, `Complex.weierstrassPrimaryFactor p`
is analytic on a neighborhood of every point of $U$. -/
theorem analyticOnNhd_weierstrassPrimaryFactor (p : ℕ) (U : Set ℂ) :
    AnalyticOnNhd ℂ (weierstrassPrimaryFactor p) U :=
  fun z _ ↦ analyticAt_weierstrassPrimaryFactor p z

/-- Exact derivative formula for the genus-$p$ Weierstrass primary factor:
$\mathrm{deriv}(E_p)(z) = -z^p \exp\bigl(\sum_{j=1}^p z^j / j\bigr)$. -/
@[simp]
theorem deriv_weierstrassPrimaryFactor (p : ℕ) (z : ℂ) :
    deriv (weierstrassPrimaryFactor p) z =
      -z ^ p * Complex.exp (∑ j ∈ Finset.Icc 1 p, z ^ j / (j : ℂ)) :=
  (hasDerivAt_weierstrassPrimaryFactor p z).deriv

/-- At $z = 1$, the derivative $E_p'(1) = -\exp\bigl(\sum_{j=1}^p 1 / j\bigr)$ is nonzero. -/
theorem deriv_weierstrassPrimaryFactor_one_ne_zero (p : ℕ) :
    deriv (weierstrassPrimaryFactor p) 1 ≠ 0 := by
  rw [deriv_weierstrassPrimaryFactor, one_pow]
  exact mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)

/-- The unique zero of `Complex.weierstrassPrimaryFactor p` at $z = 1$ is simple:
`analyticOrderAt (weierstrassPrimaryFactor p) 1 = 1`. -/
theorem analyticOrderAt_weierstrassPrimaryFactor_one (p : ℕ) :
    analyticOrderAt (weierstrassPrimaryFactor p) 1 = 1 :=
  (analyticAt_weierstrassPrimaryFactor p 1).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    (weierstrassPrimaryFactor_one_right p) (deriv_weierstrassPrimaryFactor_one_ne_zero p)

/-- The meromorphic order of `Complex.weierstrassPrimaryFactor p` at $z = 1$ equals $1$. -/
theorem meromorphicOrderAt_weierstrassPrimaryFactor_one (p : ℕ) :
    meromorphicOrderAt (weierstrassPrimaryFactor p) 1 = 1 := by
  rw [(analyticAt_weierstrassPrimaryFactor p 1).meromorphicOrderAt_eq,
    analyticOrderAt_weierstrassPrimaryFactor_one]; rfl

private lemma logTaylor_succ_neg_eq_neg_sum (p : ℕ) (z : ℂ) :
    Complex.logTaylor (p + 1) (-z) = -∑ j ∈ Finset.Icc 1 p, z ^ j / (j : ℂ) := by
  induction p with
  | zero => simp [Complex.logTaylor_succ, Complex.logTaylor_zero]
  | succ n ih =>
    rw [Complex.logTaylor_succ, Pi.add_apply, ih, Finset.sum_Icc_succ_top (Nat.succ_pos n),
      neg_add, ← sub_eq_add_neg]
    have hterm : (-1 : ℂ) ^ (n + 1 + 1) * (-z) ^ (n + 1) = -z ^ (n + 1) := by
      calc (-1 : ℂ) ^ (n + 1 + 1) * (-z) ^ (n + 1)
          = -((-1 : ℂ) ^ (n + 1) * (-z) ^ (n + 1)) := by rw [pow_succ (-1 : ℂ) (n + 1)]; ring
        _ = -(((-1 : ℂ) * (-z)) ^ (n + 1)) := by rw [← mul_pow]
        _ = -z ^ (n + 1) := by simp
    rw [hterm, neg_div]; rfl

/-- Quadratic-exponential tail bound for the genus-$p$ Weierstrass primary factor: whenever
$\|z\| \le 1 / 2$, one has $\|E_p(z) - 1\| \le 4 \|z\|^{p+1}$. -/
theorem norm_weierstrassPrimaryFactor_sub_one_le (p : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖weierstrassPrimaryFactor p z - 1‖ ≤ 4 * ‖z‖ ^ (p + 1) := by
  have hz_lt : ‖-z‖ < 1 := by rw [norm_neg]; exact lt_of_le_of_lt hz (by norm_num)
  have h1z_ne : 1 - z ≠ 0 := fun h ↦ by
    have hz1 : z = 1 := (sub_eq_zero.mp h).symm
    rw [hz1, norm_one] at hz; norm_num at hz
  have hexp : weierstrassPrimaryFactor p z =
      Complex.exp (Complex.log (1 + -z) - Complex.logTaylor (p + 1) (-z)) := by
    rw [weierstrassPrimaryFactor_def, logTaylor_succ_neg_eq_neg_sum p z, sub_neg_eq_add,
      Complex.exp_add, ← sub_eq_add_neg, Complex.exp_log h1z_ne]
  rw [hexp]
  have hinv : (1 - ‖-z‖)⁻¹ ≤ 2 := by
    rw [norm_neg, inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hp1 : (1 : ℝ) ≤ (p : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) p]
  have hlog_le :
      ‖Complex.log (1 + -z) - Complex.logTaylor (p + 1) (-z)‖ ≤ 2 * ‖z‖ ^ (p + 1) := by
    calc ‖Complex.log (1 + -z) - Complex.logTaylor (p + 1) (-z)‖
        ≤ ‖-z‖ ^ (p + 1) * (1 - ‖-z‖)⁻¹ / ((p : ℝ) + 1) :=
          Complex.norm_log_sub_logTaylor_le p hz_lt
      _ ≤ ‖-z‖ ^ (p + 1) * 2 / 1 := by gcongr
      _ = 2 * ‖z‖ ^ (p + 1) := by rw [norm_neg, div_one, mul_comm]
  have hpow_le : ‖z‖ ^ (p + 1) ≤ 1 / 2 :=
    (pow_le_pow_left₀ (norm_nonneg z) hz (p + 1)).trans
      ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos p)).trans_eq (pow_one _))
  calc ‖Complex.exp (Complex.log (1 + -z) - Complex.logTaylor (p + 1) (-z)) - 1‖
      ≤ 2 * ‖Complex.log (1 + -z) - Complex.logTaylor (p + 1) (-z)‖ :=
        Complex.norm_exp_sub_one_le (hlog_le.trans (by linarith))
    _ ≤ 2 * (2 * ‖z‖ ^ (p + 1)) := by gcongr
    _ = 4 * ‖z‖ ^ (p + 1) := by ring

/-- For every $p, m \in \mathbb{N}$ and $a \in \mathbb{C}$, the rescaled primary factor power
$z \mapsto E_p(z / a)^m$ is entire on $\mathbb{C}$. -/
@[fun_prop]
theorem differentiable_weierstrassPrimaryFactor_div_pow (p m : ℕ) (a : ℂ) :
    Differentiable ℂ (fun z : ℂ ↦ weierstrassPrimaryFactor p (z / a) ^ m) :=
  ((differentiable_weierstrassPrimaryFactor p).comp (differentiable_id.div_const a)).pow m

/-- For every $p, m \in \mathbb{N}$, $a \in \mathbb{C}$, and $U \subseteq \mathbb{C}$, the
rescaled primary factor power $z \mapsto E_p(z / a)^m$ is analytic on a neighborhood of $U$. -/
theorem analyticOnNhd_weierstrassPrimaryFactor_div_pow (p m : ℕ) (a : ℂ) (U : Set ℂ) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ weierstrassPrimaryFactor p (z / a) ^ m) U :=
  fun z _ ↦ (differentiable_weierstrassPrimaryFactor_div_pow p m a).analyticAt z

/-- At $z = 0$, the rescaled primary factor power $z \mapsto E_p(z / a)^m$ evaluates to $1$. -/
theorem weierstrassPrimaryFactor_div_pow_zero (p m : ℕ) (a : ℂ) :
    weierstrassPrimaryFactor p ((0 : ℂ) / a) ^ m = 1 := by
  rw [zero_div, weierstrassPrimaryFactor_zero_right, one_pow]

/-- For $a \neq 0$, the rescaled primary factor power $E_p(z / a)^m$ vanishes if and only if
$m \neq 0$ and $z = a$. -/
theorem weierstrassPrimaryFactor_div_pow_eq_zero_iff (p m : ℕ) {a z : ℂ} (ha : a ≠ 0) :
    weierstrassPrimaryFactor p (z / a) ^ m = 0 ↔ m ≠ 0 ∧ z = a := by
  rw [pow_eq_zero_iff', weierstrassPrimaryFactor_eq_zero_iff, div_eq_one_iff_eq ha, and_comm]

/-- For $a \neq 0$ and $m \in \mathbb{N}$, the rescaled primary factor power
$z \mapsto E_p(z / a)^m$ has analytic vanishing order $m$ at $z = a$. -/
theorem analyticOrderAt_weierstrassPrimaryFactor_div_pow_self (p m : ℕ) {a : ℂ} (ha : a ≠ 0) :
    analyticOrderAt (fun z : ℂ ↦ weierstrassPrimaryFactor p (z / a) ^ m) a = m := by
  have hcomp : AnalyticAt ℂ (fun z : ℂ ↦ z / a) a := (differentiable_id.div_const a).analyticAt a
  have hderiv : deriv (fun z : ℂ ↦ z / a) a ≠ 0 := by
    have hd : HasDerivAt (fun z : ℂ ↦ z / a) (1 / a) a := by
      simpa using (hasDerivAt_id a).div_const a
    rw [hd.deriv]; exact one_div_ne_zero ha
  have hbase : analyticOrderAt (fun z : ℂ ↦ weierstrassPrimaryFactor p (z / a)) a = 1 := by
    change analyticOrderAt (weierstrassPrimaryFactor p ∘ fun z : ℂ ↦ z / a) a = 1
    rw [analyticOrderAt_comp_of_deriv_ne_zero hcomp hderiv, div_self ha,
      analyticOrderAt_weierstrassPrimaryFactor_one]
  have han : AnalyticAt ℂ (fun z : ℂ ↦ weierstrassPrimaryFactor p (z / a)) a :=
    ((differentiable_weierstrassPrimaryFactor p).comp (differentiable_id.div_const a)).analyticAt a
  simpa [Pi.pow_def, hbase] using analyticOrderAt_pow han m

/-- For $a \neq 0$ and $m \in \mathbb{N}$, the meromorphic order of $z \mapsto E_p(z / a)^m$ at
$z \in \mathbb{C}$ equals $m$ when $z = a$ and $0$ otherwise. -/
theorem meromorphicOrderAt_weierstrassPrimaryFactor_div_pow (p m : ℕ) {a : ℂ} (ha : a ≠ 0)
    (z : ℂ) :
    meromorphicOrderAt (fun w : ℂ ↦ weierstrassPrimaryFactor p (w / a) ^ m) z =
      if z = a then (m : WithTop ℤ) else 0 := by
  have han : AnalyticAt ℂ (fun w : ℂ ↦ weierstrassPrimaryFactor p (w / a) ^ m) z :=
    (differentiable_weierstrassPrimaryFactor_div_pow p m a).analyticAt z
  rw [han.meromorphicOrderAt_eq]
  split_ifs with hza
  · subst hza; rw [analyticOrderAt_weierstrassPrimaryFactor_div_pow_self p m ha]; rfl
  · have hne : weierstrassPrimaryFactor p (z / a) ^ m ≠ 0 := by
      rw [Ne, weierstrassPrimaryFactor_div_pow_eq_zero_iff p m ha]
      rintro ⟨_, rfl⟩; exact hza rfl
    rw [han.analyticOrderAt_eq_zero.mpr hne]; rfl

end PrimaryFactor

/-! ### Weierstrass Factorization Theorem for Prescribed Effective Divisors on $\mathbb{C}$ -/

section EffectiveDivisor

private lemma exists_nat_pow_sub_one_le (m k : ℕ) :
    ∃ p : ℕ, ∀ u : ℂ, ‖u‖ ≤ 4 * (1 / 2 : ℝ) ^ (p + 1) →
      ‖(1 + u) ^ m - 1‖ ≤ (1 / 2 : ℝ) ^ k := by
  have hcont : ContinuousAt (fun u : ℂ ↦ (1 + u) ^ m - 1) 0 := by fun_prop
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont ((1 / 2 : ℝ) ^ k) (by positivity)
  have htend : Tendsto (fun p : ℕ ↦ 4 * (1 / 2 : ℝ) ^ (p + 1)) atTop (𝓝 0) := by
    simpa [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1)
        |>.comp (tendsto_add_atTop_nat 1)).const_mul 4
  obtain ⟨p, hp⟩ := (htend.eventually (gt_mem_nhds hδ_pos)).exists
  refine ⟨p, fun u hu ↦ ?_⟩
  have hlt := hδ (by rw [dist_zero_right]; exact lt_of_le_of_lt hu hp)
  simpa [dist_zero_right] using hlt.le

private lemma countable_nonzero_pos_support (D : Function.locallyFinsupp ℂ ℕ) :
    Countable {a : ℂ // a ≠ 0 ∧ 0 < D a} := by
  have hset : ({a : ℂ | a ≠ 0 ∧ 0 < D a}).Countable := by
    have hsub : {a : ℂ | a ≠ 0 ∧ 0 < D a} ⊆ D.support := fun _ ha ↦
      Function.mem_support.mpr ha.2.ne'
    have hunion : D.support = ⋃ n : ℕ, Metric.closedBall (0 : ℂ) n ∩ D.support := by
      ext z
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
      exact ⟨fun hz ↦ ⟨⌈‖z‖⌉₊, Nat.le_ceil ‖z‖, hz⟩, fun ⟨_, _, hz⟩ ↦ hz⟩
    exact Set.Countable.mono hsub (hunion ▸ Set.countable_iUnion fun n ↦
      (LocallyFiniteSupport.finite_inter_support_of_isCompact D.locallyFiniteSupport
        (isCompact_closedBall 0 n)).countable)
  exact hset.to_subtype

private lemma finite_nonzero_pos_support_norm_lt (D : Function.locallyFinsupp ℂ ℕ) (B : ℝ) :
    {s : {a : ℂ // a ≠ 0 ∧ 0 < D a} | ‖(s : ℂ)‖ < B}.Finite := by
  have hcomp := LocallyFiniteSupport.finite_inter_support_of_isCompact D.locallyFiniteSupport
    (isCompact_closedBall (0 : ℂ) B)
  refine (Set.finite_image_iff (f := fun s : {a : ℂ // a ≠ 0 ∧ 0 < D a} ↦ (s : ℂ))
    Subtype.coe_injective.injOn).mp (hcomp.subset ?_)
  rintro z ⟨s, hs, rfl⟩
  exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using le_of_lt (hs : ‖(s : ℂ)‖ < B),
    Function.mem_support.mpr s.property.2.ne'⟩

private lemma differentiableOn_tprod_compl_of_summable {ι : Type*} {F : ι → ℂ → ℂ}
    {u : ι → ℝ} (hu : Summable u) {U K : Set ℂ} (hU : IsOpen U) (hK : IsCompact K) (hUK : U ⊆ K)
    (s : Finset ι)
    (hF_diff : ∀ i : ↑((s : Set ι)ᶜ), Differentiable ℂ (F i.val))
    (hF_bound : ∀ i : ↑((s : Set ι)ᶜ), ∀ z ∈ K, ‖F i.val z - 1‖ ≤ u i.val)
    (hF_ne : ∀ i : ↑((s : Set ι)ᶜ), ∀ z ∈ K, F i.val z ≠ 0) :
    DifferentiableOn ℂ (fun z ↦ ∏' i : ↑((s : Set ι)ᶜ), F i.val z) U ∧
      ∀ z ∈ K, (∏' i : ↑((s : Set ι)ᶜ), F i.val z) ≠ 0 := by
  have hu_sub : Summable (fun i : ↑((s : Set ι)ᶜ) ↦ u i.val) :=
    hu.comp_injective Subtype.coe_injective
  let g : ↑((s : Set ι)ᶜ) → ℂ → ℂ := fun i z ↦ F i.val z - 1
  have hg_ev : ∀ᶠ i : ↑((s : Set ι)ᶜ) in cofinite, ∀ z ∈ K, ‖g i z‖ ≤ u i.val :=
    Eventually.of_forall fun i z hz ↦ hF_bound i z hz
  have hg_cts : ∀ i : ↑((s : Set ι)ᶜ), ContinuousOn (g i) K := fun i ↦
    ((hF_diff i).sub (differentiable_const 1)).continuous.continuousOn
  have hprod_K : HasProdUniformlyOn (fun i : ↑((s : Set ι)ᶜ) ↦ F i.val)
      (fun z ↦ ∏' i : ↑((s : Set ι)ᶜ), F i.val z) K := by
    have hp := Summable.hasProdUniformlyOn_one_add hK hu_sub hg_ev hg_cts
    have h1 : (fun (i : ↑((s : Set ι)ᶜ)) z ↦ 1 + g i z) = (fun i z ↦ F i.val z) := by
      ext i z; simp [g]
    have h2 : (fun z ↦ ∏' i : ↑((s : Set ι)ᶜ), (1 + g i z)) =
        (fun z ↦ ∏' i : ↑((s : Set ι)ᶜ), F i.val z) := by ext z; simp [g]
    rwa [h1, h2] at hp
  have hloc_U : TendstoLocallyUniformlyOn
      (fun (T : Finset ↑((s : Set ι)ᶜ)) z ↦ ∏ i ∈ T, F i.val z)
      (fun z ↦ ∏' i : ↑((s : Set ι)ᶜ), F i.val z) atTop U :=
    (hprod_K.mono hUK).tendstoUniformlyOn.tendstoLocallyUniformlyOn
  refine ⟨hloc_U.differentiableOn (Eventually.of_forall fun _ ↦
      (Differentiable.fun_finsetProd fun i _ ↦ hF_diff i).differentiableOn) hU, fun z hz ↦ ?_⟩
  have hsum_z : Summable (fun i : ↑((s : Set ι)ᶜ) ↦ ‖g i z‖) :=
    hu_sub.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ hF_bound i z hz)
  simpa [g] using
    tprod_one_add_ne_zero_of_summable (fun i ↦ by simpa [g] using hF_ne i z hz) hsum_z

/-- **Weierstrass Factorization Theorem (prescribed $\mathbb{N}$-valued divisor on $\mathbb{C}$).**
For every locally finitely supported multiplicity function $D : \mathbb{C} \to \mathbb{N}$, there
exists an entire function $f : \mathbb{C} \to \mathbb{C}$, not identically zero, whose meromorphic
divisor on $\mathbb{C}$ has value $(D(z) : \mathbb{Z})$ at every $z \in \mathbb{C}$, with
$\mathrm{ord}_z(f) = D(z)$ and $f(z) = 0 \iff 0 < D(z)$. -/
theorem exists_differentiable_divisor_eq_natCast (D : Function.locallyFinsupp ℂ ℕ) :
    ∃ f : ℂ → ℂ,
      Differentiable ℂ f ∧ (∃ z : ℂ, f z ≠ 0) ∧ (∀ z : ℂ, meromorphicOrderAt f z ≠ ⊤) ∧
      MeromorphicOn.divisor f Set.univ = D.mapRange Nat.cast Nat.cast_zero ∧
      (∀ z : ℂ, meromorphicOrderAt f z = (D z : WithTop ℤ)) ∧
      (∀ z : ℂ, f z = 0 ↔ 0 < D z) := by
  classical
  let S := {a : ℂ // a ≠ 0 ∧ 0 < D a}
  have _ : Countable S := countable_nonzero_pos_support D
  obtain ⟨ν, hν⟩ := exists_injective_nat S
  choose p hp using fun s : S ↦ exists_nat_pow_sub_one_le (D s.val) (ν s)
  let F : S → ℂ → ℂ := fun s z ↦ weierstrassPrimaryFactor (p s) (z / s.val) ^ D s.val
  have hF_diff : ∀ s : S, Differentiable ℂ (F s) := fun s ↦
    differentiable_weierstrassPrimaryFactor_div_pow (p s) (D s.val) s.val
  have hF_bound_half : ∀ (s : S) {z : ℂ}, ‖z / s.val‖ ≤ 1 / 2 →
      ‖F s z - 1‖ ≤ (1 / 2 : ℝ) ^ ν s := fun s {z} hz ↦ by
    let u : ℂ := weierstrassPrimaryFactor (p s) (z / s.val) - 1
    have hu_eq : weierstrassPrimaryFactor (p s) (z / s.val) = 1 + u := by simp [u]
    have hu_norm : ‖u‖ ≤ 4 * (1 / 2 : ℝ) ^ (p s + 1) :=
      (norm_weierstrassPrimaryFactor_sub_one_le (p s) hz).trans (by gcongr)
    simpa [F, hu_eq] using hp s u hu_norm
  have hu_sum : Summable (fun s : S ↦ (1 / 2 : ℝ) ^ ν s) :=
    summable_geometric_two.comp_injective hν
  let P : ℂ → ℂ := fun z ↦ ∏' s : S, F s z
  have hP_loc : HasProdLocallyUniformlyOn F P Set.univ := by
    refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun K _ hK ↦ ?_
    obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
    let R : ℝ := max R₀ 0
    have hKR : ∀ z ∈ K, ‖z‖ ≤ R := fun z hz ↦ by
      have hd : dist z 0 ≤ R₀ := Metric.mem_closedBall.mp (hR₀ hz)
      rw [dist_zero_right] at hd; exact hd.trans (le_max_left R₀ 0)
    have hfin := finite_nonzero_pos_support_norm_lt D (2 * R + 1)
    have hev_ge : ∀ᶠ s : S in cofinite, 2 * R + 1 ≤ ‖(s : ℂ)‖ := by
      rw [eventually_cofinite]
      exact hfin.subset fun s hs ↦ not_le.mp hs
    have hev : ∀ᶠ s : S in cofinite, ∀ z ∈ K, ‖F s z - 1‖ ≤ (1 / 2 : ℝ) ^ ν s :=
      hev_ge.mono fun s hs_ge z hz ↦ by
        have hR_nonneg : 0 ≤ R := le_max_right R₀ 0
        have hs_pos : 0 < ‖(s : ℂ)‖ := by linarith
        exact hF_bound_half s (by rw [norm_div, div_le_iff₀ hs_pos]; linarith [hKR z hz])
    have hcts : ∀ s : S, ContinuousOn (fun z ↦ F s z - 1) K := fun s ↦
      ((hF_diff s).sub (differentiable_const 1)).continuous.continuousOn
    have hp_unif := Summable.hasProdUniformlyOn_one_add hK hu_sum hev hcts
    have h1 : (fun (s : S) z ↦ 1 + (F s z - 1)) = F := by ext s z; simp
    have h2 : (fun z ↦ ∏' s : S, (1 + (F s z - 1))) = P := by ext z; simp [P]
    rwa [h1, h2] at hp_unif
  have hP_diff : Differentiable ℂ P :=
    differentiableOn_univ.mp <| hP_loc.differentiableOn
      (Eventually.of_forall fun _ ↦
        (Differentiable.fun_finsetProd fun s _ ↦ hF_diff s).differentiableOn) isOpen_univ
  have hP_ord : ∀ z₀ : ℂ, analyticOrderAt P z₀ = (if z₀ = 0 then 0 else (D z₀ : ℕ∞)) := by
    intro z₀
    let R : ℝ := ‖z₀‖ + 1
    have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) R := by simp [Metric.mem_ball, dist_zero_right, R]
    let S_R : Finset S := (finite_nonzero_pos_support_norm_lt D (2 * R + 1)).toFinset
    have hs_ge_of_compl : ∀ s : ↑((S_R : Set S)ᶜ), 2 * R + 1 ≤ ‖(s.val : ℂ)‖ := fun s ↦ by
      have hnot : s.val ∉ S_R := s.property
      rw [Set.Finite.mem_toFinset] at hnot
      exact not_lt.mp hnot
    have htail_bound : ∀ s : ↑((S_R : Set S)ᶜ), ∀ z ∈ Metric.closedBall (0 : ℂ) R,
        ‖F s.val z - 1‖ ≤ (1 / 2 : ℝ) ^ ν s.val := fun s z hz ↦ by
      have hs_ge := hs_ge_of_compl s
      have hz_le : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hR_pos : 0 < R := by positivity
      have hs_pos : 0 < ‖(s.val : ℂ)‖ := by linarith
      exact hF_bound_half s.val (by rw [norm_div, div_le_iff₀ hs_pos]; linarith)
    have htail_ne_fac : ∀ s : ↑((S_R : Set S)ᶜ), ∀ z ∈ Metric.closedBall (0 : ℂ) R,
        F s.val z ≠ 0 := fun s z hz h0 ↦ by
      have hs_ge := hs_ge_of_compl s
      have hz_le : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hR_pos : 0 < R := by positivity
      rw [weierstrassPrimaryFactor_div_pow_eq_zero_iff (p s.val)
        (D s.val.val) s.val.property.1] at h0
      rw [h0.2] at hz_le; linarith
    obtain ⟨htail_diff, htail_ne⟩ := differentiableOn_tprod_compl_of_summable hu_sum
      isOpen_ball (isCompact_closedBall (0 : ℂ) R) ball_subset_closedBall S_R
      (fun s ↦ hF_diff s.val) htail_bound htail_ne_fac
    let Q : ℂ → ℂ := fun z ↦ ∏' s : ↑((S_R : Set S)ᶜ), F s.val z
    have hQ_an : AnalyticAt ℂ Q z₀ := htail_diff.analyticAt (isOpen_ball.mem_nhds hz₀_ball)
    have hQ_ne : Q z₀ ≠ 0 := htail_ne z₀ (ball_subset_closedBall hz₀_ball)
    have hP_ev : P =ᶠ[𝓝 z₀] (fun z ↦ (∏ s ∈ S_R, F s z) * Q z) := by
      refine Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz₀_ball) fun z hz ↦ ?_
      have hzb := ball_subset_closedBall hz
      have hsum_z : Summable (fun s : ↑((S_R : Set S)ᶜ) ↦ ‖F s.val z - 1‖) :=
        (hu_sum.comp_injective Subtype.coe_injective).of_nonneg_of_le
          (fun _ ↦ norm_nonneg _) (fun s ↦ htail_bound s z hzb)
      have hmul_z : Multipliable (fun s : ↑((S_R : Set S)ᶜ) ↦ F s.val z) := by
        simpa using multipliable_one_add_of_summable hsum_z
      exact ((S_R.hasProd fun s ↦ F s z).mul_compl hmul_z.hasProd).tprod_eq
    rw [analyticOrderAt_congr hP_ev]
    change analyticOrderAt ((fun z ↦ ∏ s ∈ S_R, F s z) * Q) z₀ = _
    rw [analyticOrderAt_mul (Finset.analyticAt_fun_prod _ fun s _ ↦ (hF_diff s).analyticAt z₀)
      hQ_an, hQ_an.analyticOrderAt_eq_zero.mpr hQ_ne, add_zero, ← Finset.prod_fn,
      TauCeti.analyticOrderAt_prod fun s _ ↦ (hF_diff s).analyticAt z₀]
    have hterm_ord : ∀ s ∈ S_R,
        analyticOrderAt (F s) z₀ = if z₀ = s.val then (D s.val : ℕ∞) else 0 := fun s _ ↦ by
      split_ifs with hzs
      · subst hzs
        exact analyticOrderAt_weierstrassPrimaryFactor_div_pow_self (p s) (D s.val) s.property.1
      · refine ((hF_diff s).analyticAt z₀).analyticOrderAt_eq_zero.mpr ?_
        rw [Ne, weierstrassPrimaryFactor_div_pow_eq_zero_iff (p s) (D s.val) s.property.1]
        rintro ⟨_, rfl⟩; exact hzs rfl
    rw [Finset.sum_congr rfl hterm_ord]
    by_cases hz₀ : z₀ = 0
    · subst hz₀; rw [ite_eq_left rfl]
      exact Finset.sum_eq_zero fun s _ ↦ ite_eq_right s.property.1.symm
    · rw [ite_eq_right hz₀]
      by_cases hpos : 0 < D z₀
      · let s₀ : S := ⟨z₀, hz₀, hpos⟩
        have hs₀_mem : s₀ ∈ S_R := by
          rw [Set.Finite.mem_toFinset]
          change ‖z₀‖ < 2 * R + 1
          dsimp only [R]; linarith [norm_nonneg z₀]
        rw [← Finset.add_sum_erase _ _ hs₀_mem, ite_eq_left rfl]
        have herase : ∑ s ∈ S_R.erase s₀,
            (if z₀ = s.val then (D s.val : ℕ∞) else 0) = 0 :=
          Finset.sum_eq_zero fun s hs ↦
            ite_eq_right fun hval ↦ (Finset.mem_erase.mp hs).1 (Subtype.ext hval.symm)
        rw [herase, add_zero]
      · rw [Nat.eq_zero_of_not_pos hpos, ENat.natCast_zero]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        split_ifs with hzs
        · exact False.elim (hpos (hzs ▸ s.property.2))
        · rfl
  let f : ℂ → ℂ := fun z ↦ z ^ D 0 * P z
  have hf_diff : Differentiable ℂ f := (differentiable_id.pow (D 0)).mul hP_diff
  have hf_an : AnalyticOnNhd ℂ f Set.univ := hf_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hf_ord_an : ∀ z : ℂ, analyticOrderAt f z = (D z : ℕ∞) := fun z ↦ by
    have hmul := analyticOrderAt_mul (f := fun w : ℂ ↦ w ^ D 0) (g := P)
      ((differentiable_id.pow (D 0)).analyticAt z) (hP_diff.analyticAt z)
    change analyticOrderAt ((fun w : ℂ ↦ w ^ D 0) * P) z = (D z : ℕ∞)
    rw [hmul, hP_ord z]
    by_cases hz : z = 0
    · subst hz
      have hpow0 : analyticOrderAt (fun w : ℂ ↦ w ^ D 0) 0 = (D 0 : ℕ∞) := by
        have hm := analyticOrderAt_centeredMonomial (𝕜 := ℂ) (z₀ := 0) (n := D 0)
        have hfun : ((· - (0 : ℂ)) ^ D 0) = (fun w : ℂ ↦ w ^ D 0) := by ext w; simp
        rwa [hfun] at hm
      rw [hpow0, ite_eq_left rfl, add_zero]
    · have hpow_ne : analyticOrderAt (fun w : ℂ ↦ w ^ D 0) z = 0 :=
        ((differentiable_id.pow (D 0)).analyticAt z).analyticOrderAt_eq_zero.mpr
          (pow_ne_zero (D 0) hz)
      rw [hpow_ne, ite_eq_right hz, zero_add]
  have hf_ord_mero : ∀ z : ℂ, meromorphicOrderAt f z = (D z : WithTop ℤ) := fun z ↦ by
    rw [(hf_an z (mem_univ z)).meromorphicOrderAt_eq, hf_ord_an z]; rfl
  have hf_ne_top : ∀ z : ℂ, meromorphicOrderAt f z ≠ ⊤ := fun z ↦
    hf_ord_mero z ▸ WithTop.coe_ne_top
  have hf_exists_ne_zero : ∃ z : ℂ, f z ≠ 0 := by
    by_contra! hall
    exact hf_ne_top 0 (meromorphicOrderAt_eq_top_iff.mpr (Eventually.of_forall hall))
  have hf_div : MeromorphicOn.divisor f Set.univ = D.mapRange Nat.cast Nat.cast_zero := by
    ext z
    rw [hf_an.meromorphicOn.divisor_apply (mem_univ z), hf_ord_mero z, ← WithTop.coe_natCast,
      WithTop.untop₀_coe, Function.locallyFinsuppWithin.mapRange_apply]
  have hf_zero_iff : ∀ z : ℂ, f z = 0 ↔ 0 < D z := fun z ↦ by
    rw [← not_iff_not, not_lt, Nat.le_zero, ← Ne,
      ← (hf_an z (mem_univ z)).analyticOrderAt_eq_zero, hf_ord_an z, Nat.cast_eq_zero]
  exact ⟨f, hf_diff, hf_exists_ne_zero, hf_ne_top, hf_div, hf_ord_mero, hf_zero_iff⟩

/-- **Weierstrass Factorization Theorem (prescribed effective $\mathbb{Z}$-valued divisor on
$\mathbb{C}$).** For every locally finitely supported divisor $D : \mathbb{C} \to \mathbb{Z}$
satisfying $0 \le D$, there exists an entire function $f : \mathbb{C} \to \mathbb{C}$, not
identically zero, whose meromorphic divisor on $\mathbb{C}$ equals $D$, with
$\mathrm{ord}_z(f) = D(z)$ and $f(z) = 0 \iff 0 < D(z)$ for all $z \in \mathbb{C}$. -/
theorem exists_differentiable_divisor_eq_of_nonneg {D : Function.locallyFinsupp ℂ ℤ}
    (hD : 0 ≤ D) :
    ∃ f : ℂ → ℂ,
      Differentiable ℂ f ∧ (∃ z : ℂ, f z ≠ 0) ∧ (∀ z : ℂ, meromorphicOrderAt f z ≠ ⊤) ∧
      MeromorphicOn.divisor f Set.univ = D ∧
      (∀ z : ℂ, meromorphicOrderAt f z = (D z : WithTop ℤ)) ∧
      (∀ z : ℂ, f z = 0 ↔ 0 < D z) := by
  let D_nat : Function.locallyFinsupp ℂ ℕ := D.mapRange Int.toNat rfl
  obtain ⟨f, hf_diff, hf_ne, hf_fin, hf_div, hf_ord, hf_zero⟩ :=
    exists_differentiable_divisor_eq_natCast D_nat
  have hcast : ∀ z : ℂ, ((D_nat z : ℕ) : ℤ) = D z := fun z ↦ Int.toNat_of_nonneg (hD z)
  have hmap_eq : D_nat.mapRange Nat.cast Nat.cast_zero = D := by ext z; exact hcast z
  refine ⟨f, hf_diff, hf_ne, hf_fin, hf_div.trans hmap_eq, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [hf_ord z, ← hcast z]; rfl
  · rw [hf_zero z, ← Nat.cast_pos (α := ℤ), hcast z]

/-- **Exponential-factor uniqueness for entire functions with the same divisor on $\mathbb{C}$.**
Let $f : \mathbb{C} \to \mathbb{C}$ be an entire function, not identically zero, with divisor
$\mathrm{div}_{\mathbb{C}}(f) = D$. For any entire function $g : \mathbb{C} \to \mathbb{C}$, $g$ is
not identically zero and has $\mathrm{div}_{\mathbb{C}}(g) = D$ if and only if there exists an
entire function $L : \mathbb{C} \to \mathbb{C}$ such that $g(z) = f(z) \exp(L(z))$ for every
$z \in \mathbb{C}$. -/
theorem differentiable_divisor_eq_iff_exists_exp {f g : ℂ → ℂ} {D : Function.locallyFinsupp ℂ ℤ}
    (hf : Differentiable ℂ f) (hf0 : ∃ z : ℂ, f z ≠ 0)
    (hfD : MeromorphicOn.divisor f Set.univ = D) (hg : Differentiable ℂ g) :
    ((∃ z : ℂ, g z ≠ 0) ∧ MeromorphicOn.divisor g Set.univ = D) ↔
      ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ z : ℂ, g z = f z * Complex.exp (L z) := by
  have hf_an : AnalyticOnNhd ℂ f Set.univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  have hg_an : AnalyticOnNhd ℂ g Set.univ := hg.differentiableOn.analyticOnNhd isOpen_univ
  constructor
  · rintro ⟨⟨w, hgw⟩, hgD⟩
    obtain ⟨z₀, hfz₀⟩ := hf0
    obtain ⟨L, hL_on, heq⟩ := TauCeti.exists_differentiableOn_eqOn_mul_exp_of_divisor_eq
      (convex_univ.isSimplyConnected Set.univ_nonempty) isOpen_univ hg_an hf_an
      ⟨w, mem_univ w, hgw⟩ ⟨z₀, mem_univ z₀, hfz₀⟩ (hgD.trans hfD.symm)
    exact ⟨L, differentiableOn_univ.mp hL_on, fun z ↦ heq (mem_univ z)⟩
  · rintro ⟨L, hL, hgf⟩
    obtain ⟨z₀, hfz₀⟩ := hf0
    refine ⟨⟨z₀, by rw [hgf z₀]; exact mul_ne_zero hfz₀ (Complex.exp_ne_zero _)⟩, ?_⟩
    have hf_fin : ∀ z ∈ (Set.univ : Set ℂ), meromorphicOrderAt f z ≠ ⊤ := fun z hz ↦
      hf_an.meromorphicOrderAt_ne_top_of_exists_ne_zero isConnected_univ ⟨z₀, mem_univ z₀, hfz₀⟩ hz
    have hexp_an : AnalyticOnNhd ℂ (fun z ↦ Complex.exp (L z)) Set.univ :=
      hL.cexp.differentiableOn.analyticOnNhd isOpen_univ
    have hexp_ord : ∀ z : ℂ, meromorphicOrderAt (fun w ↦ Complex.exp (L w)) z = 0 := fun z ↦ by
      rw [(hexp_an z (mem_univ z)).meromorphicOrderAt_eq,
        (hexp_an z (mem_univ z)).analyticOrderAt_eq_zero.mpr (Complex.exp_ne_zero _)]; rfl
    have hexp_fin : ∀ z ∈ (Set.univ : Set ℂ),
        meromorphicOrderAt (fun w ↦ Complex.exp (L w)) z ≠ ⊤ := fun z _ ↦
      hexp_ord z ▸ WithTop.zero_ne_top
    have hexp_div : MeromorphicOn.divisor (fun w ↦ Complex.exp (L w)) Set.univ = 0 := by
      ext z; rw [hexp_an.meromorphicOn.divisor_apply (mem_univ z), hexp_ord z]; rfl
    have hfun : g = f * (fun w ↦ Complex.exp (L w)) := funext hgf
    rw [hfun, MeromorphicOn.divisor_mul hf_an.meromorphicOn hexp_an.meromorphicOn hf_fin hexp_fin,
      hfD, hexp_div, add_zero]

end EffectiveDivisor

/-! ### Prescribed Signed Divisors on $\mathbb{C}$ -/

section SignedDivisor

private lemma divisor_div_univ {f₁ f₂ : ℂ → ℂ} (h₁f₁ : MeromorphicOn f₁ Set.univ)
    (h₁f₂ : MeromorphicOn f₂ Set.univ)
    (h₂f₁ : ∀ z : ℂ, meromorphicOrderAt f₁ z ≠ ⊤)
    (h₂f₂ : ∀ z : ℂ, meromorphicOrderAt f₂ z ≠ ⊤) :
    MeromorphicOn.divisor (f₁ / f₂) Set.univ =
      MeromorphicOn.divisor f₁ Set.univ - MeromorphicOn.divisor f₂ Set.univ := by
  have hinv_ord : ∀ z ∈ (Set.univ : Set ℂ), meromorphicOrderAt f₂⁻¹ z ≠ ⊤ := fun z _ ↦ by
    rw [meromorphicOrderAt_inv]; simpa using h₂f₂ z
  rw [div_eq_mul_inv, MeromorphicOn.divisor_mul h₁f₁ h₁f₂.inv (fun z _ ↦ h₂f₁ z) hinv_ord,
    MeromorphicOn.divisor_inv, sub_eq_add_neg]

/-- **Prescribed Signed Divisor Theorem on $\mathbb{C}$.**
For every locally finitely supported integer-valued divisor $D : \mathbb{C} \to \mathbb{Z}$, there
exist entire functions $g, h : \mathbb{C} \to \mathbb{C}$, neither identically zero and having no
common zeros on $\mathbb{C}$, such that $\mathrm{div}_{\mathbb{C}}(g) = D^+$,
$\mathrm{div}_{\mathbb{C}}(h) = D^-$, and the normal-form quotient
$f := \mathcal{N}(g / h) = \mathrm{toMeromorphicNFOn}(g / h, \mathbb{C})$ is meromorphic in normal
form on $\mathbb{C}$ with finite order everywhere and $\mathrm{div}_{\mathbb{C}}(f) = D$. -/
theorem exists_coprime_entire_divisor_eq (D : Function.locallyFinsupp ℂ ℤ) :
    ∃ g h : ℂ → ℂ,
      Differentiable ℂ g ∧ Differentiable ℂ h ∧
      (∃ z : ℂ, g z ≠ 0) ∧ (∃ z : ℂ, h z ≠ 0) ∧ (∀ z : ℂ, g z ≠ 0 ∨ h z ≠ 0) ∧
      MeromorphicOn.divisor g Set.univ = D⁺ ∧
      MeromorphicOn.divisor h Set.univ = D⁻ ∧
      MeromorphicNFOn (toMeromorphicNFOn (g / h) Set.univ) Set.univ ∧
      (∀ z : ℂ, meromorphicOrderAt (toMeromorphicNFOn (g / h) Set.univ) z = (D z : WithTop ℤ)) ∧
      MeromorphicOn.divisor (toMeromorphicNFOn (g / h) Set.univ) Set.univ = D := by
  obtain ⟨g, hg_diff, hg_ne, hg_fin, hg_div, hg_ord, hg_zero⟩ :=
    exists_differentiable_divisor_eq_of_nonneg (D := D⁺) (fun z ↦ posPart_nonneg (D z))
  obtain ⟨h, hh_diff, hh_ne, hh_fin, hh_div, hh_ord, hh_zero⟩ :=
    exists_differentiable_divisor_eq_of_nonneg (D := D⁻) (fun z ↦ negPart_nonneg (D z))
  have hg_mero : MeromorphicOn g Set.univ :=
    (hg_diff.differentiableOn.analyticOnNhd isOpen_univ).meromorphicOn
  have hh_mero : MeromorphicOn h Set.univ :=
    (hh_diff.differentiableOn.analyticOnNhd isOpen_univ).meromorphicOn
  have hq_mero : MeromorphicOn (g / h) Set.univ := hg_mero.div hh_mero
  have hcop : ∀ z : ℂ, g z ≠ 0 ∨ h z ≠ 0 := fun z ↦ by
    by_contra! hboth
    have hp : 1 ≤ (D z)⁺ := (hg_zero z).mp hboth.1
    have hn : 1 ≤ (D z)⁻ := (hh_zero z).mp hboth.2
    have hle : (1 : ℤ) ≤ 0 := posPart_inf_negPart_eq_zero (D z) ▸ le_inf hp hn
    omega
  have hord_nf : ∀ z : ℂ,
      meromorphicOrderAt (toMeromorphicNFOn (g / h) Set.univ) z = (D z : WithTop ℤ) := fun z ↦ by
    rw [meromorphicOrderAt_toMeromorphicNFOn hq_mero (mem_univ z),
      meromorphicOrderAt_div (hg_mero z (mem_univ z)) (hh_mero z (mem_univ z)),
      hg_ord z, hh_ord z, ← WithTop.LinearOrderedAddCommGroup.coe_sub]
    exact congrArg (fun n : ℤ ↦ (n : WithTop ℤ)) (posPart_sub_negPart (D z))
  have hdiv_nf : MeromorphicOn.divisor (toMeromorphicNFOn (g / h) Set.univ) Set.univ = D := by
    rw [MeromorphicOn.divisor_of_toMeromorphicNFOn hq_mero,
      divisor_div_univ hg_mero hh_mero hg_fin hh_fin, hg_div, hh_div]
    ext z; exact posPart_sub_negPart (D z)
  exact ⟨g, h, hg_diff, hh_diff, hg_ne, hh_ne, hcop, hg_div, hh_div,
    meromorphicNFOn_toMeromorphicNFOn (g / h) Set.univ, hord_nf, hdiv_nf⟩

end SignedDivisor

end Complex

/-! ### Global Holomorphic Quotient Representation of Meromorphic Functions on $\mathbb{C}$ -/

namespace Meromorphic

/-- **Global Holomorphic Quotient Representation on $\mathbb{C}$ (nonzero codiscrete class).**
Every meromorphic function $f : \mathbb{C} \to \mathbb{C}$ that is not codiscretely zero on
$\mathbb{C}$ is codiscretely equal to a quotient $g / h$ of two entire functions
$g, h : \mathbb{C} \to \mathbb{C}$, neither identically zero and having no common zeros on
$\mathbb{C}$, with $\mathrm{div}_{\mathbb{C}}(g) = \mathrm{div}_{\mathbb{C}}(f)^+$,
$\mathrm{div}_{\mathbb{C}}(h) = \mathrm{div}_{\mathbb{C}}(f)^-$, and
$\mathcal{N}(f)(z) = g(z) / h(z)$ whenever $h(z) \neq 0$. -/
theorem exists_coprime_entire_div_codiscrete_of_not_eventuallyEq_zero {f : ℂ → ℂ}
    (hf : Meromorphic f) (hf0 : ¬ f =ᶠ[Filter.codiscrete ℂ] 0) :
    ∃ g h : ℂ → ℂ,
      Differentiable ℂ g ∧ Differentiable ℂ h ∧
      (∃ z : ℂ, g z ≠ 0) ∧ (∃ z : ℂ, h z ≠ 0) ∧ (∀ z : ℂ, g z ≠ 0 ∨ h z ≠ 0) ∧
      MeromorphicOn.divisor g Set.univ = (MeromorphicOn.divisor f Set.univ)⁺ ∧
      MeromorphicOn.divisor h Set.univ = (MeromorphicOn.divisor f Set.univ)⁻ ∧
      f =ᶠ[Filter.codiscrete ℂ] g / h ∧
      (∀ z : ℂ, h z ≠ 0 → toMeromorphicNFOn f Set.univ z = g z / h z) := by
  have hf_on : MeromorphicOn f Set.univ := meromorphicOn_univ.mpr hf
  let D := MeromorphicOn.divisor f Set.univ
  obtain ⟨g₀, h, hg₀, hh, hg₀_ne, hh_ne, hcop, hdiv_g₀, hdiv_h, -, -, -⟩ :=
    Complex.exists_coprime_entire_divisor_eq D
  have hg₀_an : AnalyticOnNhd ℂ g₀ Set.univ := hg₀.differentiableOn.analyticOnNhd isOpen_univ
  have hh_an : AnalyticOnNhd ℂ h Set.univ := hh.differentiableOn.analyticOnNhd isOpen_univ
  have hf_fin : ∀ z : ℂ, meromorphicOrderAt f z ≠ ⊤ := fun z htop ↦
    hf0 ((hf.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩)
  have hg₀_fin : ∀ z : ℂ, meromorphicOrderAt g₀ z ≠ ⊤ := fun z ↦
    hg₀_an.meromorphicOrderAt_ne_top_of_exists_ne_zero isConnected_univ
      (let ⟨w, hw⟩ := hg₀_ne; ⟨w, mem_univ w, hw⟩) (mem_univ z)
  have hh_fin : ∀ z : ℂ, meromorphicOrderAt h z ≠ ⊤ := fun z ↦
    hh_an.meromorphicOrderAt_ne_top_of_exists_ne_zero isConnected_univ
      (let ⟨w, hw⟩ := hh_ne; ⟨w, mem_univ w, hw⟩) (mem_univ z)
  let q : ℂ → ℂ := (f * h) / g₀
  have hfh_mero : MeromorphicOn (f * h) Set.univ := hf_on.mul hh_an.meromorphicOn
  have hq_mero : MeromorphicOn q Set.univ := hfh_mero.div hg₀_an.meromorphicOn
  let u : ℂ → ℂ := toMeromorphicNFOn q Set.univ
  have hu_nf : MeromorphicNFOn u Set.univ := meromorphicNFOn_toMeromorphicNFOn q Set.univ
  have hu_ord : ∀ z : ℂ, meromorphicOrderAt u z = 0 := fun z ↦ by
    rw [meromorphicOrderAt_toMeromorphicNFOn hq_mero (mem_univ z)]
    dsimp only [q]
    rw [meromorphicOrderAt_div (hfh_mero z (mem_univ z)) (hg₀_an z (mem_univ z)).meromorphicAt,
      meromorphicOrderAt_mul (hf z) (hh_an z (mem_univ z)).meromorphicAt]
    have hfz_eq : meromorphicOrderAt f z = ((D z : ℤ) : WithTop ℤ) :=
      (WithTop.coe_untop₀_of_ne_top (hf_fin z)).symm.trans
        (congrArg (fun n : ℤ ↦ (n : WithTop ℤ)) (hf_on.divisor_apply (mem_univ z)).symm)
    have hhz_eq : meromorphicOrderAt h z = ((D⁻ z : ℤ) : WithTop ℤ) := by
      have h1 : MeromorphicOn.divisor h Set.univ z = D⁻ z := by rw [hdiv_h]
      rw [hh_an.meromorphicOn.divisor_apply (mem_univ z)] at h1
      exact (WithTop.coe_untop₀_of_ne_top (hh_fin z)).symm.trans
        (congrArg (fun n : ℤ ↦ (n : WithTop ℤ)) h1)
    have hg₀z_eq : meromorphicOrderAt g₀ z = ((D⁺ z : ℤ) : WithTop ℤ) := by
      have h1 : MeromorphicOn.divisor g₀ Set.univ z = D⁺ z := by rw [hdiv_g₀]
      rw [hg₀_an.meromorphicOn.divisor_apply (mem_univ z)] at h1
      exact (WithTop.coe_untop₀_of_ne_top (hg₀_fin z)).symm.trans
        (congrArg (fun n : ℤ ↦ (n : WithTop ℤ)) h1)
    rw [hfz_eq, hhz_eq, hg₀z_eq, ← WithTop.coe_add, ← WithTop.LinearOrderedAddCommGroup.coe_sub]
    have hsub : D⁺ z - D⁻ z = D z := posPart_sub_negPart (D z)
    have hzero : D z + D⁻ z - D⁺ z = 0 := by omega
    rw [hzero, WithTop.coe_zero]
  have hu_an : AnalyticOnNhd ℂ u Set.univ := fun z hz ↦
    (hu_nf hz).meromorphicOrderAt_nonneg_iff_analyticAt.mp (hu_ord z).symm.le
  have hu_diff : Differentiable ℂ u := differentiableOn_univ.mp hu_an.differentiableOn
  have hu_ne : ∀ z : ℂ, u z ≠ 0 := fun z ↦
    (hu_nf (mem_univ z)).meromorphicOrderAt_eq_zero_iff.mp (hu_ord z)
  have hu_div : MeromorphicOn.divisor u Set.univ = 0 := by
    ext z; rw [hu_an.meromorphicOn.divisor_apply (mem_univ z), hu_ord z]; rfl
  have hu_fin : ∀ z ∈ (Set.univ : Set ℂ), meromorphicOrderAt u z ≠ ⊤ := fun z _ ↦
    hu_ord z ▸ WithTop.zero_ne_top
  refine ⟨u * g₀, h, hu_diff.mul hg₀, hh, ?_, hh_ne, fun z ↦ ?_, ?_, hdiv_h, ?_, fun z hhz ↦ ?_⟩
  · obtain ⟨w, hw⟩ := hg₀_ne; exact ⟨w, mul_ne_zero (hu_ne w) hw⟩
  · exact (hcop z).imp_left (mul_ne_zero (hu_ne z))
  · rw [MeromorphicOn.divisor_mul hu_an.meromorphicOn hg₀_an.meromorphicOn hu_fin
      (fun z _ ↦ hg₀_fin z), hu_div, zero_add, hdiv_g₀]
  · have hq_cod : q =ᶠ[Filter.codiscrete ℂ] u := by
      simpa [Filter.codiscrete] using toMeromorphicNFOn_eqOn_codiscrete hq_mero
    have hg₀_cod : ∀ᶠ z in Filter.codiscrete ℂ, g₀ z ≠ 0 := by
      simpa [Filter.codiscrete] using
        hg₀_an.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero (fun z _ ↦ hg₀_fin z)
    have hh_cod : ∀ᶠ z in Filter.codiscrete ℂ, h z ≠ 0 := by
      simpa [Filter.codiscrete] using
        hh_an.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero (fun z _ ↦ hh_fin z)
    filter_upwards [hq_cod, hg₀_cod, hh_cod] with z hqz hg₀z hhz
    exact eq_div_of_mul_eq hhz ((div_eq_iff hg₀z).mp hqz)
  · have hgh_nf : MeromorphicNFAt ((u * g₀) / h) z :=
      (((hu_an z (mem_univ z)).mul (hg₀_an z (mem_univ z))).div
        (hh_an z (mem_univ z)) hhz).meromorphicNFAt
    have hf_nf : MeromorphicNFAt (toMeromorphicNFOn f Set.univ) z :=
      meromorphicNFOn_toMeromorphicNFOn f Set.univ (mem_univ z)
    have hev_ne : toMeromorphicNFOn f Set.univ =ᶠ[𝓝[≠] z] (u * g₀) / h := by
      filter_upwards [hf_on.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z),
        hq_mero.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z),
        (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
          (hg₀_an z (mem_univ z)).meromorphicAt).mp (hg₀_fin z),
        (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
          (hh_an z (mem_univ z)).meromorphicAt).mp (hh_fin z)]
        with w hfw hqw hg₀w hhw
      rw [hfw]; exact eq_div_of_mul_eq hhw ((div_eq_iff hg₀w).mp hqw.symm)
    exact ((hf_nf.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hgh_nf).mp hev_ne).eq_of_nhds

/-- **Global Holomorphic Quotient Representation on $\mathbb{C}$.**
Every meromorphic function $f : \mathbb{C} \to \mathbb{C}$ is codiscretely equivalent on
$\mathbb{C}$ to a quotient $g / h$ of two entire functions $g, h : \mathbb{C} \to \mathbb{C}$ such
that $h$ is not identically zero, $g$ and $h$ have no common zeros on $\mathbb{C}$, and
$\mathcal{N}(f)(z) = g(z) / h(z)$ for every $z \in \mathbb{C}$ with $h(z) \neq 0$. -/
theorem exists_entire_div_codiscrete {f : ℂ → ℂ} (hf : Meromorphic f) :
    ∃ g h : ℂ → ℂ,
      Differentiable ℂ g ∧ Differentiable ℂ h ∧
      (∃ z : ℂ, h z ≠ 0) ∧ (∀ z : ℂ, g z ≠ 0 ∨ h z ≠ 0) ∧
      f =ᶠ[Filter.codiscrete ℂ] g / h ∧
      (∀ z : ℂ, h z ≠ 0 → toMeromorphicNFOn f Set.univ z = g z / h z) := by
  by_cases hf0 : f =ᶠ[Filter.codiscrete ℂ] 0
  · refine ⟨0, 1, differentiable_const 0, differentiable_const 1, ⟨0, one_ne_zero⟩,
      fun _ ↦ Or.inr one_ne_zero, hf0.trans (Eventually.of_forall fun _ ↦ by simp), fun z _ ↦ ?_⟩
    have htop : meromorphicOrderAt f z = ⊤ :=
      ((hf.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mpr hf0).elim
        (fun u hu ↦ (hf.exists_meromorphicOrderAt_eq_top_iff_forall.mp ⟨u, hu⟩) z)
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt (meromorphicOn_univ.mpr hf) (mem_univ z),
      toMeromorphicNFAt_of_meromorphicOrderAt_ne_zero (by rw [htop]; exact WithTop.top_ne_zero)]
    simp
  · obtain ⟨g, h, hg, hh, -, hh_ne, hcop, -, -, hcod, hnf⟩ :=
      exists_coprime_entire_div_codiscrete_of_not_eventuallyEq_zero hf hf0
    exact ⟨g, h, hg, hh, hh_ne, hcop, hcod, hnf⟩

end Meromorphic

/-! ### Non-Vacuity Witnesses with Infinitely Many Zeros and Poles -/

namespace Complex

private noncomputable def signedIntLatticeFun (z : ℂ) : ℤ := by
  classical
  exact if ∃ n : ℕ, 1 ≤ n ∧ z = (n : ℂ) then 1
    else if ∃ n : ℕ, 1 ≤ n ∧ z = -(n : ℂ) then -1
    else 0

private lemma signedIntLatticeFun_locallyFinite :
    ∀ z ∈ (Set.univ : Set ℂ),
      ∃ t ∈ 𝓝 z, Set.Finite (t ∩ Function.support signedIntLatticeFun) := by
  classical
  intro z _
  refine ⟨Metric.ball z 1, Metric.ball_mem_nhds z zero_lt_one, ?_⟩
  let R : ℕ := ⌈‖z‖ + 1⌉₊
  let F : Finset ℂ := (Finset.Icc 1 R).image (fun n : ℕ ↦ (n : ℂ)) ∪
    (Finset.Icc 1 R).image (fun n : ℕ ↦ -(n : ℂ))
  refine F.finite_toSet.subset fun w ⟨hw_ball, hw_supp⟩ ↦ ?_
  have hw_norm : ‖w‖ < ‖z‖ + 1 := by
    have hd : ‖w - z‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw_ball
    calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ < 1 + ‖z‖ := by linarith
      _ = ‖z‖ + 1 := add_comm _ _
  have hw_le_R : ‖w‖ ≤ (R : ℝ) := hw_norm.le.trans (Nat.le_ceil _)
  rw [Function.mem_support] at hw_supp
  dsimp only [signedIntLatticeFun] at hw_supp
  split_ifs at hw_supp with hpos hneg
  · obtain ⟨n, hn1, rfl⟩ := hpos
    have hnR : n ≤ R := by exact_mod_cast (by simpa using hw_le_R : (n : ℝ) ≤ R)
    exact Finset.mem_coe.mpr (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨n, Finset.mem_Icc.mpr ⟨hn1, hnR⟩, rfl⟩))
  · obtain ⟨n, hn1, rfl⟩ := hneg
    have hnR : n ≤ R := by exact_mod_cast (by simpa using hw_le_R : (n : ℝ) ≤ R)
    exact Finset.mem_coe.mpr (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨n, Finset.mem_Icc.mpr ⟨hn1, hnR⟩, rfl⟩))
  · exact absurd rfl hw_supp

/-- Concrete locally finitely supported signed divisor on $\mathbb{C}$ taking value $+1$ at every
positive integer $n \ge 1$, value $-1$ at every negative integer $-n$ ($n \ge 1$), and $0$
elsewhere (in particular having both infinitely many positive zeros and infinitely many negative
poles). -/
noncomputable def signedIntLatticeDivisor : Function.locallyFinsupp ℂ ℤ where
  toFun := signedIntLatticeFun
  supportWithinDomain' := subset_univ _
  supportLocallyFiniteWithinDomain' := signedIntLatticeFun_locallyFinite

/-- Evaluation of `Complex.signedIntLatticeDivisor` at positive integers $n \ge 1$. -/
theorem signedIntLatticeDivisor_natCast {n : ℕ} (hn : 1 ≤ n) :
    signedIntLatticeDivisor (n : ℂ) = 1 := by
  classical
  change signedIntLatticeFun (n : ℂ) = 1
  dsimp only [signedIntLatticeFun]
  split_ifs with h1
  · rfl
  all_goals exact False.elim (h1 ⟨n, hn, rfl⟩)

/-- Evaluation of `Complex.signedIntLatticeDivisor` at negative integers $-n$ ($n \ge 1$). -/
theorem signedIntLatticeDivisor_neg_natCast {n : ℕ} (hn : 1 ≤ n) :
    signedIntLatticeDivisor (-(n : ℂ)) = -1 := by
  classical
  change signedIntLatticeFun (-(n : ℂ)) = -1
  dsimp only [signedIntLatticeFun]
  split_ifs with h1 h2
  · rcases h1 with ⟨m, hm, heq⟩
    have hre := congrArg Complex.re heq
    simp only [neg_re, natCast_re] at hre
    linarith [show (0 : ℝ) < n by exact_mod_cast hn, show (0 : ℝ) < m by exact_mod_cast hm]
  · rfl
  · exact False.elim (h2 ⟨n, hn, rfl⟩)

/-- At the origin, `Complex.signedIntLatticeDivisor` evaluates to $0$. -/
@[simp, grind =]
theorem signedIntLatticeDivisor_zero : signedIntLatticeDivisor 0 = 0 := by
  classical
  change signedIntLatticeFun 0 = 0
  dsimp only [signedIntLatticeFun]
  split_ifs with h1 h2
  · rcases h1 with ⟨n, hn, heq⟩
    exact False.elim (by have := Nat.cast_eq_zero.mp heq.symm; omega)
  · rcases h2 with ⟨n, hn, heq⟩
    exact False.elim (by have := Nat.cast_eq_zero.mp (neg_eq_zero.mp heq.symm); omega)
  · rfl

private lemma entire_apply_eq_zero_of_divisor_eq_one {f : ℂ → ℂ} {z : ℂ}
    (hf_an : AnalyticOnNhd ℂ f Set.univ) (hf_fin : meromorphicOrderAt f z ≠ ⊤)
    (hdiv : MeromorphicOn.divisor f Set.univ z = 1) : f z = 0 := by
  rw [hf_an.meromorphicOn.divisor_apply (mem_univ z)] at hdiv
  have hord : meromorphicOrderAt f z = 1 :=
    (WithTop.coe_untop₀_of_ne_top hf_fin).symm.trans (congrArg (fun k : ℤ ↦ (k : WithTop ℤ)) hdiv)
  by_contra hne
  exact one_ne_zero (hord.symm.trans
    ((hf_an.meromorphicNFOn (mem_univ z)).meromorphicOrderAt_eq_zero_iff.mpr hne))

private lemma entire_apply_ne_zero_of_divisor_eq_zero {f : ℂ → ℂ} {z : ℂ}
    (hf_an : AnalyticOnNhd ℂ f Set.univ) (hf_fin : meromorphicOrderAt f z ≠ ⊤)
    (hdiv : MeromorphicOn.divisor f Set.univ z = 0) : f z ≠ 0 := by
  rw [hf_an.meromorphicOn.divisor_apply (mem_univ z)] at hdiv
  have hord : meromorphicOrderAt f z = 0 :=
    (WithTop.coe_untop₀_of_ne_top hf_fin).symm.trans (congrArg (fun k : ℤ ↦ (k : WithTop ℤ)) hdiv)
  exact (hf_an.meromorphicNFOn (mem_univ z)).meromorphicOrderAt_eq_zero_iff.mp hord

/-- Concrete non-vacuity witness for `Complex.exists_coprime_entire_divisor_eq`: there exist
coprime entire functions $g, h : \mathbb{C} \to \mathbb{C}$ such that $g$ vanishes at every
positive integer $n \ge 1$, $h$ vanishes at every negative integer $-n$ ($n \ge 1$), neither
vanishes at $0$, and $\mathcal{N}(g / h)$ has divisor `Complex.signedIntLatticeDivisor` (hence both
infinitely many zeros and infinitely many poles). -/
theorem exists_coprime_entire_signedIntLatticeDivisor :
    ∃ g h : ℂ → ℂ,
      Differentiable ℂ g ∧ Differentiable ℂ h ∧ (∀ z : ℂ, g z ≠ 0 ∨ h z ≠ 0) ∧
      Set.Infinite {z : ℂ | g z = 0} ∧ Set.Infinite {z : ℂ | h z = 0} ∧
      g 0 ≠ 0 ∧ h 0 ≠ 0 ∧
      MeromorphicOn.divisor (toMeromorphicNFOn (g / h) Set.univ) Set.univ =
        signedIntLatticeDivisor := by
  obtain ⟨g, h, hg, hh, hg_ne, hh_ne, hcop, hg_div, hh_div, -, -, hdiv⟩ :=
    exists_coprime_entire_divisor_eq signedIntLatticeDivisor
  have hg_an : AnalyticOnNhd ℂ g Set.univ := hg.differentiableOn.analyticOnNhd isOpen_univ
  have hh_an : AnalyticOnNhd ℂ h Set.univ := hh.differentiableOn.analyticOnNhd isOpen_univ
  have hg_fin : ∀ z : ℂ, meromorphicOrderAt g z ≠ ⊤ := fun z ↦
    hg_an.meromorphicOrderAt_ne_top_of_exists_ne_zero isConnected_univ
      (let ⟨w, hw⟩ := hg_ne; ⟨w, mem_univ w, hw⟩) (mem_univ z)
  have hh_fin : ∀ z : ℂ, meromorphicOrderAt h z ≠ ⊤ := fun z ↦
    hh_an.meromorphicOrderAt_ne_top_of_exists_ne_zero isConnected_univ
      (let ⟨w, hw⟩ := hh_ne; ⟨w, mem_univ w, hw⟩) (mem_univ z)
  have hg_inf : Set.Infinite {z : ℂ | g z = 0} :=
    Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ))
      (fun _ _ hab ↦ Nat.add_right_cancel (Nat.cast_injective hab)) fun k ↦
      entire_apply_eq_zero_of_divisor_eq_one hg_an (hg_fin _)
        (by rw [hg_div, Function.locallyFinsuppWithin.posPart_apply,
              signedIntLatticeDivisor_natCast (Nat.succ_pos k)]; rfl)
  have hh_inf : Set.Infinite {z : ℂ | h z = 0} :=
    Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ -(((k + 1 : ℕ) : ℂ)))
      (fun _ _ hab ↦ Nat.add_right_cancel (Nat.cast_injective (neg_inj.mp hab))) fun k ↦
      entire_apply_eq_zero_of_divisor_eq_one hh_an (hh_fin _)
        (by rw [hh_div, Function.locallyFinsuppWithin.negPart_apply,
              signedIntLatticeDivisor_neg_natCast (Nat.succ_pos k)]; rfl)
  have hg0 : g 0 ≠ 0 :=
    entire_apply_ne_zero_of_divisor_eq_zero hg_an (hg_fin 0)
      (by rw [hg_div, Function.locallyFinsuppWithin.posPart_apply, signedIntLatticeDivisor_zero]
          rfl)
  have hh0 : h 0 ≠ 0 :=
    entire_apply_ne_zero_of_divisor_eq_zero hh_an (hh_fin 0)
      (by rw [hh_div, Function.locallyFinsuppWithin.negPart_apply, signedIntLatticeDivisor_zero]
          rfl)
  exact ⟨g, h, hg, hh, hcop, hg_inf, hh_inf, hg0, hh0, hdiv⟩

end Complex

namespace Meromorphic

/-- Concrete non-vacuity witness for `Meromorphic.exists_entire_div_codiscrete` on the
meromorphic function $z \mapsto (\sin z)^{-1}$, which has infinitely many poles on $\mathbb{C}$. -/
theorem exists_entire_div_codiscrete_inv_sin :
    ∃ g h : ℂ → ℂ,
      Differentiable ℂ g ∧ Differentiable ℂ h ∧
      (∃ z : ℂ, h z ≠ 0) ∧ (∀ z : ℂ, g z ≠ 0 ∨ h z ≠ 0) ∧
      (fun z : ℂ ↦ (Complex.sin z)⁻¹) =ᶠ[Filter.codiscrete ℂ] g / h ∧
      (∀ z : ℂ, h z ≠ 0 →
        toMeromorphicNFOn (fun w : ℂ ↦ (Complex.sin w)⁻¹) Set.univ z = g z / h z) := by
  have hsin_an : AnalyticOnNhd ℂ Complex.sin Set.univ :=
    Complex.differentiable_sin.differentiableOn.analyticOnNhd isOpen_univ
  exact exists_entire_div_codiscrete (meromorphicOn_univ.mp hsin_an.meromorphicOn).inv

end Meromorphic
