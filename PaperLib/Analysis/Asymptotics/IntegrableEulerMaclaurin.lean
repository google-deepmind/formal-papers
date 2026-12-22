module

public import PaperLib.Analysis.Asymptotics.EulerMaclaurin
public import TauCeti.Analysis.SpecialFunctions.CantorFunction

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Euler–Maclaurin Summation for Functions with Interior $L^1$ Derivatives

Extending `PaperLib.Analysis.Asymptotics.EulerMaclaurin` (`Asymptotics` namespace) from
$C^1([a, b])$ to functions that are continuous on $[a, b]$, differentiable on the open interior
$(a, b)$, and have an $L^1$-interval-integrable derivative on $[a, b]$ (covering functions whose
derivatives blow up integrably at the endpoints, such as $x \mapsto \sqrt{x - 1}$ at $x = 1$).

## Main declarations

* `Asymptotics.sum_Ioc_mul_eq_partialSumIoc_mul_sub_integral_of_continuousOn`,
  `Asymptotics.sum_Ioc_mul_eq_partialSumIoc_mul_sub_integral_of_differentiableOn`:
  continuous-integral Abel summation by parts over `[RCLike 𝕜]` for functions continuous on
  $[a, b]$ and differentiable on $(a, b)$ with interval-integrable derivative on $[a, b]$.
* `IntervalIntegrable.periodicBernoulli_mul`,
  `Asymptotics.intervalIntegrable_periodicBernoulli_mul_of_intervalIntegrable`:
  interval integrability of $x \mapsto \tilde{B}_n(x) g(x)$ for any interval-integrable
  $g : \mathbb{R} \to \mathbb{R}$.
* `Asymptotics.sum_Ioc_floor_eq_integral_of_continuousOn`,
  `Asymptotics.sum_Ioc_eq_integral_first_order_of_continuousOn`,
  `Asymptotics.sum_Icc_eq_integral_first_order_of_continuousOn`,
  `Asymptotics.sum_Icc_one_eq_integral_first_order_of_continuousOn`,
  `Asymptotics.sum_Icc_eq_integral_first_order_of_continuousOn_deriv`,
  `Asymptotics.sum_Icc_one_eq_integral_first_order_of_continuousOn_deriv`:
  first-order Euler–Maclaurin summation formulas on real and integer intervals under interior
  $L^1$ differentiability.
* `Asymptotics.abs_integral_periodicBernoulli_one_mul_le`,
  `Asymptotics.abs_sum_Icc_sub_integral_sub_avg_le`:
  explicit $L^1$ remainder bounds for $\tilde{B}_1$-weighted integrals and closed integer sums.
* `Asymptotics.not_differentiableAt_sqrt_sub_one_one`,
  `Asymptotics.sum_Icc_one_sqrt_sub_one_eq_integral`:
  positive singular-endpoint benchmark for $f(x) = \sqrt{x - 1}$ on $[1, m]$ ($m \ge 1$).
* `Asymptotics.not_euler_maclaurin_of_continuousOn_ae_deriv`:
  negative sharpness witness via `TauCeti.cantorFunction` showing that almost-everywhere
  differentiability on $(1, 2)$ does not suffice for the first-order Euler–Maclaurin identity.

## References

* Łukasz Płociniczak, *On a discrete composition of the fractional integral and Caputo
  derivative*, arXiv:2107.10489 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology intervalIntegral

namespace Asymptotics

/-! ### 1. Abel Summation by Parts with Interior $L^1$ Derivative -/

private lemma partialSumIoc_const_one {a x : ℝ} (hax : a ≤ x) :
    partialSumIoc (fun _ : ℤ ↦ (1 : ℝ)) a x = (⌊x⌋ : ℝ) - ⌊a⌋ := by
  rw [partialSumIoc_apply, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul, mul_one]
  exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr (Int.floor_mono hax))

private lemma partialSumIoc_eq_sum_ite_of_mem_Icc {M : Type*} [AddCommMonoid M] (c : ℤ → M)
    {a b x : ℝ} (hx : x ∈ Icc a b) :
    partialSumIoc c a x = ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, if (n : ℝ) ≤ x then c n else 0 := by
  rw [partialSumIoc_apply, ← Finset.sum_filter]
  congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_Ioc]
  exact ⟨fun ⟨han, hnx⟩ ↦ ⟨⟨han, hnx.trans (Int.floor_mono hx.2)⟩,
    (Int.cast_le.mpr hnx).trans (Int.floor_le x)⟩, fun ⟨⟨h, _⟩, hnx⟩ ↦ ⟨h, Int.le_floor.mpr hnx⟩⟩

private lemma cast_mem_Ioc_of_mem_Ioc_floor {a b : ℝ} {n : ℤ} (hn : n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋) :
    (n : ℝ) ∈ Ioc a b := by
  rw [Finset.mem_Ioc] at hn
  have h1 : (⌊a⌋ : ℝ) + 1 ≤ n := mod_cast Int.add_one_le_iff.mpr hn.1
  exact ⟨by linarith [Int.lt_floor_add_one a], (Int.cast_le.mpr hn.2).trans (Int.floor_le b)⟩

private lemma intervalIntegrable_ite_le_mul {𝕜 : Type*} [RCLike 𝕜] (c : 𝕜) {a b u : ℝ}
    {g : ℝ → 𝕜} (hau : a ≤ u) (hub : u ≤ b) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun x ↦ (if u ≤ x then c else 0) * g x) volume a b := by
  have hsub : uIcc u b ⊆ uIcc a b :=
    uIcc_of_le hub ▸ uIcc_of_le (hau.trans hub) ▸ Icc_subset_Icc_left hau
  refine (IntervalIntegrable.congr_ae IntervalIntegrable.zero ?_).trans
    (((hg.mono_set hsub).const_mul c).congr_ae ?_)
  · rw [uIoc_of_le hau, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx; simp [not_le_of_gt hx.2]
  · rw [uIoc_of_le hub, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx; simp [hx.1.le]

private lemma integral_ite_le_mul {𝕜 : Type*} [RCLike 𝕜] (c : 𝕜) {a b u : ℝ} {g : ℝ → 𝕜}
    (hau : a ≤ u) (hub : u ≤ b) (hg : IntervalIntegrable g volume a b) :
    ∫ x in a..b, (if u ≤ x then c else 0) * g x = c * ∫ x in u..b, g x := by
  have hl := intervalIntegrable_ite_le_mul c hau le_rfl (hg.mono_set
    (uIcc_of_le hau ▸ uIcc_of_le (hau.trans hub) ▸ Icc_subset_Icc_right hub))
  have hr := intervalIntegrable_ite_le_mul c le_rfl hub (hg.mono_set
    (uIcc_of_le hub ▸ uIcc_of_le (hau.trans hub) ▸ Icc_subset_Icc_left hau))
  rw [← integral_add_adjacent_intervals hl hr,
    (integral_congr_Ioo_of_le hau fun x hx ↦ by simp [not_le_of_gt hx.2]).trans integral_zero,
    (integral_congr_Ioo_of_le hub fun x hx ↦ by simp [hx.1.le]).trans
      (intervalIntegral.integral_const_mul c g), zero_add]

private lemma integral_partialSumIoc_mul {𝕜 : Type*} [RCLike 𝕜] (c : ℤ → 𝕜) {g : ℝ → 𝕜} {a b : ℝ}
    (hab : a ≤ b) (hg : IntervalIntegrable g volume a b) :
    ∫ x in a..b, partialSumIoc c a x * g x =
      ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, c n * ∫ x in (n : ℝ)..b, g x := by
  rw [integral_congr_Ioo_of_le hab fun x hx ↦ by
    rw [partialSumIoc_eq_sum_ite_of_mem_Icc c ⟨hx.1.le, hx.2.le⟩, Finset.sum_mul],
    intervalIntegral.integral_finsetSum fun n hn ↦ intervalIntegrable_ite_le_mul (c n)
      (cast_mem_Ioc_of_mem_Ioc_floor hn).1.le (cast_mem_Ioc_of_mem_Ioc_floor hn).2 hg]
  exact Finset.sum_congr rfl fun n hn ↦ integral_ite_le_mul (c n)
    (cast_mem_Ioc_of_mem_Ioc_floor hn).1.le (cast_mem_Ioc_of_mem_Ioc_floor hn).2 hg

/-- **Continuous-integral Abel summation by parts** on $(a, b]$ ($a \le b$) over `[RCLike 𝕜]`
for functions continuous on $[a, b]$ and differentiable on $(a, b)$ with interval-integrable
derivative $g'$ on $[a, b]$:
$\sum_{\lfloor a \rfloor < n \le \lfloor b \rfloor} c_n g(n) =
C(b) g(b) - \int_a^b C(x) g'(x)\,dx$. -/
theorem sum_Ioc_mul_eq_partialSumIoc_mul_sub_integral_of_continuousOn {𝕜 : Type*} [RCLike 𝕜]
    (c : ℤ → 𝕜) {g g' : ℝ → 𝕜} {a b : ℝ} (hab : a ≤ b)
    (hg_cont : ContinuousOn g (Icc a b)) (hg_deriv : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hg' : IntervalIntegrable g' volume a b) :
    ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, c n * g n =
      partialSumIoc c a b * g b - ∫ x in a..b, partialSumIoc c a x * g' x := by
  have hint_eq : ∫ x in a..b, partialSumIoc c a x * g' x =
      ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, c n * (g b - g n) := by
    rw [integral_partialSumIoc_mul c hab hg']
    refine Finset.sum_congr rfl fun n hn ↦ congrArg (c n * ·) ?_
    have hn_m := cast_mem_Ioc_of_mem_Ioc_floor hn
    exact integral_eq_sub_of_hasDerivAt_of_le hn_m.2
      (hg_cont.mono (Icc_subset_Icc_left hn_m.1.le))
      (fun x hx ↦ hg_deriv x ⟨hn_m.1.trans hx.1, hx.2⟩)
      (hg'.mono_set (uIcc_of_le hn_m.2 ▸ uIcc_of_le hab ▸ Icc_subset_Icc_left hn_m.1.le))
  rw [hint_eq]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, partialSumIoc_apply]
  ring

/-- **Continuous-integral Abel summation by parts** on $(a, b]$ ($a \le b$) over `[RCLike 𝕜]`
expressed in terms of `deriv g` for functions continuous on $[a, b]$ and `DifferentiableOn` on
$(a, b)$ with interval-integrable `deriv g` on $[a, b]$. -/
theorem sum_Ioc_mul_eq_partialSumIoc_mul_sub_integral_of_differentiableOn {𝕜 : Type*} [RCLike 𝕜]
    (c : ℤ → 𝕜) {g : ℝ → 𝕜} {a b : ℝ} (hab : a ≤ b)
    (hg_cont : ContinuousOn g (Icc a b)) (hg_diff : DifferentiableOn ℝ g (Ioo a b))
    (hg' : IntervalIntegrable (deriv g) volume a b) :
    ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, c n * g n =
      partialSumIoc c a b * g b - ∫ x in a..b, partialSumIoc c a x * deriv g x :=
  sum_Ioc_mul_eq_partialSumIoc_mul_sub_integral_of_continuousOn c hab hg_cont
    (fun _ hx ↦ (hg_diff.differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt) hg'

/-! ### 2. Integrability of Periodic Bernoulli Products -/

/-- If $g : \mathbb{R} \to \mathbb{R}$ is interval-integrable on $[a, b]$, then
$x \mapsto \tilde{B}_n(x) g(x)$ is interval-integrable on $[a, b]$ for every $n \in \mathbb{N}$. -/
theorem _root_.IntervalIntegrable.periodicBernoulli_mul {g : ℝ → ℝ} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) (n : ℕ) :
    IntervalIntegrable (fun x ↦ periodicBernoulli n x * g x) volume a b := by
  have hm : Measurable (periodicBernoulli n) := measurable_periodicBernoulli n
  have hb : ∀ x : ℝ, ‖periodicBernoulli n x‖ ≤ bernoulliPolyBound n := fun x ↦ by
    simpa only [Real.norm_eq_abs] using abs_periodicBernoulli_le_bernoulliPolyBound n x
  exact ⟨hg.1.bdd_mul hm.aestronglyMeasurable (Eventually.of_forall hb),
    hg.2.bdd_mul hm.aestronglyMeasurable (Eventually.of_forall hb)⟩

/-- Standalone form of `IntervalIntegrable.periodicBernoulli_mul`: for any $n \in \mathbb{N}$
and any interval-integrable $g : \mathbb{R} \to \mathbb{R}$ on $[a, b]$,
$x \mapsto \tilde{B}_n(x) g(x)$ is interval-integrable on $[a, b]$. -/
theorem intervalIntegrable_periodicBernoulli_mul_of_intervalIntegrable (n : ℕ) {g : ℝ → ℝ}
    {a b : ℝ} (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun x ↦ periodicBernoulli n x * g x) volume a b :=
  hg.periodicBernoulli_mul n

/-! ### 3. First-Order Euler–Maclaurin Formula with Interior $L^1$ Derivative -/

/-- **First-order Euler–Maclaurin formula on arbitrary real intervals $(a, b]$** ($a \le b$) for
functions continuous on $[a, b]$ and differentiable on $(a, b)$ with interval-integrable
derivative $f'$ on $[a, b]$:
$\sum_{\lfloor a \rfloor < n \le \lfloor b \rfloor} f(n) =
\int_a^b f(x)\,dx - \tilde{B}_1(b) f(b) + \tilde{B}_1(a) f(a) +
\int_a^b \tilde{B}_1(x) f'(x)\,dx$. -/
theorem sum_Ioc_floor_eq_integral_of_continuousOn {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : IntervalIntegrable f' volume a b) :
    ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, f n =
      (∫ x in a..b, f x) - periodicBernoulli 1 b * f b + periodicBernoulli 1 a * f a +
        ∫ x in a..b, periodicBernoulli 1 x * f' x := by
  have habel := sum_Ioc_mul_eq_partialSumIoc_mul_sub_integral_of_continuousOn
    (fun _ : ℤ ↦ (1 : ℝ)) hab hcont hderiv hf'
  simp only [one_mul, partialSumIoc_const_one hab] at habel
  let G : ℝ → ℝ := fun x ↦ (x - a + periodicBernoulli 1 a) * f x
  have hG_cont : ContinuousOn G (Icc a b) :=
    ((continuousOn_id.sub continuousOn_const).add continuousOn_const).mul hcont
  have hG_deriv : ∀ x ∈ Ioo a b, HasDerivAt G
      (f x + partialSumIoc (fun _ : ℤ ↦ (1 : ℝ)) a x * f' x + periodicBernoulli 1 x * f' x) x :=
    fun x hx ↦ by
      have hp : HasDerivAt (fun y : ℝ ↦ y - a + periodicBernoulli 1 a) 1 x := by
        simpa using ((hasDerivAt_id x).sub_const a).add_const (periodicBernoulli 1 a)
      refine (hp.mul (hderiv x hx)).congr_deriv ?_
      rw [one_mul, partialSumIoc_const_one hx.1.le, periodicBernoulli_one_eq,
        periodicBernoulli_one_eq, Int.fract, Int.fract]
      ring
  have hint_f : IntervalIntegrable f volume a b := hcont.intervalIntegrable_of_Icc hab
  have hint_fl := intervalIntegrable_partialSumIoc_mul (fun _ : ℤ ↦ (1 : ℝ)) hab hf'
  have hint_pb := hf'.periodicBernoulli_mul 1
  have hftc := integral_eq_sub_of_hasDerivAt_of_le hab hG_cont hG_deriv
    ((hint_f.add hint_fl).add hint_pb)
  rw [integral_add (hint_f.add hint_fl) hint_pb, integral_add hint_f hint_fl] at hftc
  have hfl : (⌊b⌋ : ℝ) - ⌊a⌋ = (b - a) - (periodicBernoulli 1 b - periodicBernoulli 1 a) := by
    rw [periodicBernoulli_one_eq, periodicBernoulli_one_eq, Int.fract, Int.fract]
    ring
  dsimp only [G] at hftc
  rw [habel, hfl]
  linarith

/-- **First-order half-open integer-endpoint Euler–Maclaurin formula** ($a, b \in \mathbb{Z}$,
$a \le b$) for functions continuous on $[a, b]$ and differentiable on $(a, b)$ with
interval-integrable derivative $f'$ on $[a, b]$. -/
theorem sum_Ioc_eq_integral_first_order_of_continuousOn {f f' : ℝ → ℝ} {a b : ℤ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc (a : ℝ) (b : ℝ)))
    (hderiv : ∀ x ∈ Ioo (a : ℝ) (b : ℝ), HasDerivAt f (f' x) x)
    (hf' : IntervalIntegrable f' volume (a : ℝ) (b : ℝ)) :
    ∑ n ∈ Finset.Ioc a b, f n =
      (∫ x in (a : ℝ)..(b : ℝ), f x) + (f b - f a) / 2 +
        ∫ x in (a : ℝ)..(b : ℝ), periodicBernoulli 1 x * f' x := by
  have h := sum_Ioc_floor_eq_integral_of_continuousOn (by exact_mod_cast hab) hcont hderiv hf'
  simp only [Int.floor_intCast, periodicBernoulli_intCast, bernoulli_one, Rat.cast_neg] at h
  linarith

/-- **First-order closed integer-endpoint Euler–Maclaurin formula** ($a, b \in \mathbb{Z}$,
$a \le b$) for functions continuous on $[a, b]$ and differentiable on $(a, b)$ with
interval-integrable derivative $f'$ on $[a, b]$:
$\sum_{n=a}^{b} f(n) = \int_a^b f(x)\,dx + \frac{f(a) + f(b)}{2} +
\int_a^b \tilde{B}_1(x) f'(x)\,dx$. -/
theorem sum_Icc_eq_integral_first_order_of_continuousOn {f f' : ℝ → ℝ} {a b : ℤ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc (a : ℝ) (b : ℝ)))
    (hderiv : ∀ x ∈ Ioo (a : ℝ) (b : ℝ), HasDerivAt f (f' x) x)
    (hf' : IntervalIntegrable f' volume (a : ℝ) (b : ℝ)) :
    ∑ n ∈ Finset.Icc a b, f n =
      (∫ x in (a : ℝ)..(b : ℝ), f x) + (f a + f b) / 2 +
        ∫ x in (a : ℝ)..(b : ℝ), periodicBernoulli 1 x * f' x := by
  have hsplit : ∑ n ∈ Finset.Icc a b, f n = f a + ∑ n ∈ Finset.Ioc a b, f n := by
    rw [show Finset.Icc a b = insert a (Finset.Ioc a b) by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega,
      Finset.sum_insert (by simp)]
  rw [hsplit, sum_Ioc_eq_integral_first_order_of_continuousOn hab hcont hderiv hf']
  ring

private lemma sum_Icc_one_nat_eq_int (f : ℝ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, f k = ∑ n ∈ Finset.Icc (1 : ℤ) (m : ℤ), f n := by
  refine Finset.sum_bij (fun k _ ↦ (k : ℤ))
    (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
    (fun k₁ _ k₂ _ h ↦ Int.natCast_inj.mp h)
    (fun n hn ↦ ⟨n.toNat, by rw [Finset.mem_Icc] at hn ⊢; omega, by
      rw [Finset.mem_Icc] at hn; omega⟩)
    (fun k _ ↦ by simp)

/-- **First-order natural-number closed-sum Euler–Maclaurin formula** ($m \ge 1$) on $[1, m]$
for functions continuous on $[1, m]$ and differentiable on $(1, m)$ with interval-integrable
derivative $f'$ on $[1, m]$. -/
theorem sum_Icc_one_eq_integral_first_order_of_continuousOn {f f' : ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hcont : ContinuousOn f (Icc (1 : ℝ) (m : ℝ)))
    (hderiv : ∀ x ∈ Ioo (1 : ℝ) (m : ℝ), HasDerivAt f (f' x) x)
    (hf' : IntervalIntegrable f' volume (1 : ℝ) (m : ℝ)) :
    ∑ k ∈ Finset.Icc 1 m, f k =
      (∫ x in (1 : ℝ)..(m : ℝ), f x) + (f 1 + f m) / 2 +
        ∫ x in (1 : ℝ)..(m : ℝ), periodicBernoulli 1 x * f' x := by
  rw [sum_Icc_one_nat_eq_int]
  simpa using sum_Icc_eq_integral_first_order_of_continuousOn (a := 1) (b := (m : ℤ))
    (by exact_mod_cast hm) (by simpa using hcont) (by simpa using hderiv) (by simpa using hf')

/-- **First-order closed integer-endpoint Euler–Maclaurin formula** ($a, b \in \mathbb{Z}$,
$a \le b$) expressed with `deriv f` under `ContinuousOn f (Icc a b)`,
`DifferentiableOn ℝ f (Ioo a b)`, and `IntervalIntegrable (deriv f) volume a b`. -/
theorem sum_Icc_eq_integral_first_order_of_continuousOn_deriv {f : ℝ → ℝ} {a b : ℤ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc (a : ℝ) (b : ℝ)))
    (hdiff : DifferentiableOn ℝ f (Ioo (a : ℝ) (b : ℝ)))
    (hf' : IntervalIntegrable (deriv f) volume (a : ℝ) (b : ℝ)) :
    ∑ n ∈ Finset.Icc a b, f n =
      (∫ x in (a : ℝ)..(b : ℝ), f x) + (f a + f b) / 2 +
        ∫ x in (a : ℝ)..(b : ℝ), periodicBernoulli 1 x * deriv f x :=
  sum_Icc_eq_integral_first_order_of_continuousOn hab hcont
    (fun _ hx ↦ (hdiff.differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt) hf'

/-- **First-order natural-number closed-sum Euler–Maclaurin formula** ($m \ge 1$) on $[1, m]$
expressed with `deriv f` under `ContinuousOn f (Icc 1 m)`, `DifferentiableOn ℝ f (Ioo 1 m)`,
and `IntervalIntegrable (deriv f) volume 1 m`. -/
theorem sum_Icc_one_eq_integral_first_order_of_continuousOn_deriv {f : ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hcont : ContinuousOn f (Icc (1 : ℝ) (m : ℝ)))
    (hdiff : DifferentiableOn ℝ f (Ioo (1 : ℝ) (m : ℝ)))
    (hf' : IntervalIntegrable (deriv f) volume (1 : ℝ) (m : ℝ)) :
    ∑ k ∈ Finset.Icc 1 m, f k =
      (∫ x in (1 : ℝ)..(m : ℝ), f x) + (f 1 + f m) / 2 +
        ∫ x in (1 : ℝ)..(m : ℝ), periodicBernoulli 1 x * deriv f x :=
  sum_Icc_one_eq_integral_first_order_of_continuousOn hm hcont
    (fun _ hx ↦ (hdiff.differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt) hf'

/-! ### 4. $L^1$ Remainder Bounds -/

/-- **$L^1$ bound for the first-order periodic Bernoulli remainder integral**: for $a \le b$ and
any interval-integrable $g : \mathbb{R} \to \mathbb{R}$ on $[a, b]$,
$\bigl|\int_a^b \tilde{B}_1(x) g(x)\,dx\bigr| \le \frac{1}{2} \int_a^b |g(x)|\,dx$. -/
theorem abs_integral_periodicBernoulli_one_mul_le {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b) :
    |∫ x in a..b, periodicBernoulli 1 x * g x| ≤ (1 / 2) * ∫ x in a..b, |g x| := by
  rw [← intervalIntegral.integral_const_mul]
  exact (abs_integral_le_integral_abs hab).trans
    (integral_mono_on hab (hg.periodicBernoulli_mul 1).abs (hg.abs.const_mul (1 / 2))
      fun x _ ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_periodicBernoulli_one_le x) (abs_nonneg _))

/-- **$L^1$ remainder bound for closed integer sums** ($a, b \in \mathbb{Z}$, $a \le b$): for
$f$ continuous on $[a, b]$ and differentiable on $(a, b)$ with interval-integrable derivative $f'$
on $[a, b]$,
$\bigl|\sum_{n=a}^b f(n) - \int_a^b f(x)\,dx - \frac{f(a) + f(b)}{2}\bigr| \le
\frac{1}{2} \int_a^b |f'(x)|\,dx$. -/
theorem abs_sum_Icc_sub_integral_sub_avg_le {f f' : ℝ → ℝ} {a b : ℤ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc (a : ℝ) (b : ℝ)))
    (hderiv : ∀ x ∈ Ioo (a : ℝ) (b : ℝ), HasDerivAt f (f' x) x)
    (hf' : IntervalIntegrable f' volume (a : ℝ) (b : ℝ)) :
    |(∑ n ∈ Finset.Icc a b, f n) - (∫ x in (a : ℝ)..(b : ℝ), f x) - (f a + f b) / 2| ≤
      (1 / 2) * ∫ x in (a : ℝ)..(b : ℝ), |f' x| := by
  have heq : (∑ n ∈ Finset.Icc a b, f n) - (∫ x in (a : ℝ)..(b : ℝ), f x) - (f a + f b) / 2 =
      ∫ x in (a : ℝ)..(b : ℝ), periodicBernoulli 1 x * f' x := by
    linarith [sum_Icc_eq_integral_first_order_of_continuousOn hab hcont hderiv hf']
  rw [heq]
  exact abs_integral_periodicBernoulli_one_mul_le (by exact_mod_cast hab) hf'

/-! ### 5. Singular-Endpoint Benchmark and Cantor Sharpness Witness -/

/-- The square-root kernel $x \mapsto \sqrt{x - 1}$ is not differentiable at $x = 1$, so
$C^1([1, m])$ and endpoint-differentiable Euler–Maclaurin hypotheses fail on $[1, m]$. -/
theorem not_differentiableAt_sqrt_sub_one_one :
    ¬ DifferentiableAt ℝ (fun x : ℝ ↦ √(x - 1)) 1 := by
  intro hd
  have hslope := hd.hasDerivAt.tendsto_slope_zero_right
  have ht_pos : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨?_, Eventually.of_forall fun n ↦ mem_Ioi.mpr (by positivity)⟩
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hinv
  have hcomp := hslope.comp ht_pos
  have heval : ((fun t : ℝ ↦ t⁻¹ • (√(1 + t - 1) - √(1 - 1))) ∘
      fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2) = fun n : ℕ ↦ (n : ℝ) + 1 := by
    ext n
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simp only [Function.comp_apply, smul_eq_mul, add_sub_cancel_left, sub_self, Real.sqrt_zero,
      sub_zero, one_div, inv_inv, Real.sqrt_inv, Real.sqrt_sq hn_pos.le]
    field_simp
  rw [heval] at hcomp
  exact not_tendsto_nhds_of_tendsto_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) _ hcomp

/-- **Positive singular-endpoint benchmark**: for every integer $m \ge 1$, the first-order
Euler–Maclaurin formula holds for $f(x) = \sqrt{x - 1}$ on $[1, m]$ with integrable interior
derivative $f'(x) = \frac{1}{2\sqrt{x - 1}}$, even though $f$ fails to be differentiable at
$x = 1$. -/
theorem sum_Icc_one_sqrt_sub_one_eq_integral {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 m, √((k : ℝ) - 1) =
      (∫ x in (1 : ℝ)..(m : ℝ), √(x - 1)) + √((m : ℝ) - 1) / 2 +
        ∫ x in (1 : ℝ)..(m : ℝ), periodicBernoulli 1 x * (1 / (2 * √(x - 1))) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hcont : ContinuousOn (fun x : ℝ ↦ √(x - 1)) (Icc (1 : ℝ) (m : ℝ)) :=
    (continuous_id.sub continuous_const).sqrt.continuousOn
  have hderiv : ∀ x ∈ Ioo (1 : ℝ) (m : ℝ),
      HasDerivAt (fun x : ℝ ↦ √(x - 1)) (1 / (2 * √(x - 1))) x := fun x hx ↦
    ((hasDerivAt_id x).sub_const 1).sqrt (by dsimp; linarith [hx.1])
  have hr : IntervalIntegrable (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ)) volume 0 ((m : ℝ) - 1) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hr_shift : IntervalIntegrable (fun x : ℝ ↦ (1 / 2 : ℝ) * (x - 1) ^ (-1 / 2 : ℝ))
      volume (1 : ℝ) (m : ℝ) := by
    simpa only [zero_add, sub_add_cancel] using (hr.comp_sub_right 1).const_mul (1 / 2 : ℝ)
  have hf' : IntervalIntegrable (fun x : ℝ ↦ 1 / (2 * √(x - 1))) volume (1 : ℝ) (m : ℝ) := by
    refine hr_shift.congr_ae ?_
    rw [uIoc_of_le hm1, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
    have hx1 : 0 < x - 1 := sub_pos.mpr hx.1
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hx1.le, ← Real.sqrt_eq_rpow]
    ring
  have hres := sum_Icc_one_eq_integral_first_order_of_continuousOn hm hcont hderiv hf'
  simpa only [sub_self, Real.sqrt_zero, zero_add] using hres

/-- **Negative sharpness witness (Cantor–Lebesgue function)**:
$f(x) = C(4(x - 1))$ is continuous on $[0, 2]$ and satisfies $f'(x) = 0$ almost everywhere
(so $f'$ is interval-integrable on $[1, 2]$), yet the first-order Euler–Maclaurin formula fails
on $[1, 2]$. Thus almost-everywhere differentiability on $(a, b)$ cannot replace everywhere
differentiability on $(a, b)$. -/
theorem not_euler_maclaurin_of_continuousOn_ae_deriv :
    let f : ℝ → ℝ := fun x ↦ TauCeti.cantorFunction (4 * (x - 1))
    ContinuousOn f (Icc 0 2) ∧ (∀ᵐ x, HasDerivAt f 0 x) ∧
      ∑ k ∈ Finset.Icc (1 : ℕ) 2, f k ≠
        (∫ x in (1 : ℝ)..2, f x) + (f 1 + f 2) / 2 +
          ∫ x in (1 : ℝ)..2, deriv f x * periodicBernoulli 1 x := by
  intro f
  have hf_cont : Continuous f :=
    TauCeti.continuous_cantorFunction.comp
      (continuous_const.mul (continuous_id.sub continuous_const))
  have hnull_pre : volume {x : ℝ | 4 * (x - 1) ∈ cantorSet} = 0 := by
    have hsub : {x : ℝ | 4 * (x - 1) ∈ cantorSet} =
        (fun x : ℝ ↦ x - 1) ⁻¹' ((4 * ·) ⁻¹' cantorSet) := rfl
    have hmul0 : volume ((4 * ·) ⁻¹' cantorSet) = 0 := by
      rw [Real.volume_preimage_mul_left (by norm_num : (4 : ℝ) ≠ 0), TauCeti.volume_cantorSet,
        mul_zero]
    rw [hsub, (measurePreserving_sub_right volume (1 : ℝ)).measure_preimage
      ((measurable_const_mul 4) isClosed_cantorSet.measurableSet).nullMeasurableSet]
    exact hmul0
  have hae : ∀ᵐ x, HasDerivAt f 0 x := by
    refine (measure_eq_zero_iff_ae_notMem.mp hnull_pre).mono fun x hx ↦ ?_
    have haff : HasDerivAt (fun y : ℝ ↦ 4 * (y - 1)) 4 x := by
      simpa using ((hasDerivAt_id x).sub_const 1).const_mul (4 : ℝ)
    simpa only [Function.comp_def, zero_mul] using
      (TauCeti.hasDerivAt_cantorFunction_of_notMem hx).comp x haff
  refine ⟨hf_cont.continuousOn, hae, ?_⟩
  have hf1 : f 1 = 0 := by simp [f]
  have hf2 : f 2 = 1 := TauCeti.cantorFunction_of_one_le (by norm_num)
  have hsum : ∑ k ∈ Finset.Icc (1 : ℕ) 2, f k = 1 := by
    rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
    simp only [Nat.cast_one, Nat.cast_ofNat, hf1, hf2, zero_add]
  have hrem : ∫ x in (1 : ℝ)..2, deriv f x * periodicBernoulli 1 x = 0 :=
    intervalIntegral.integral_zero_ae (hae.mono fun x hx _ ↦ by rw [hx.deriv, zero_mul])
  have hint_ge : (3 / 4 : ℝ) ≤ ∫ x in (1 : ℝ)..2, f x := by
    have hi1 : IntervalIntegrable f volume 1 (5 / 4) := hf_cont.intervalIntegrable 1 (5 / 4)
    have hi2 : IntervalIntegrable f volume (5 / 4) 2 := hf_cont.intervalIntegrable (5 / 4) 2
    have hnonneg : 0 ≤ ∫ x in (1 : ℝ)..(5 / 4), f x :=
      intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ TauCeti.cantorFunction_nonneg _
    have hconst : ∫ x in (5 / 4 : ℝ)..2, f x = 3 / 4 := by
      have hcongr : ∫ x in (5 / 4 : ℝ)..2, f x = ∫ _ in (5 / 4 : ℝ)..2, (1 : ℝ) :=
        intervalIntegral.integral_congr fun x hx ↦ by
          rw [uIcc_of_le (by norm_num : (5 / 4 : ℝ) ≤ 2)] at hx
          exact TauCeti.cantorFunction_of_one_le (by linarith [hx.1])
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
      norm_num
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hconst]
    linarith
  rw [hsum, hf1, hf2, hrem]
  linarith

end Asymptotics
