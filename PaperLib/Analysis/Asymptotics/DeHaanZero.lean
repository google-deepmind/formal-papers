module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Mathlib.NumberTheory.Harmonic.GammaDeriv

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# De Haan's Class at Zero and Laplace–Stieltjes Remainder Theorems

This module develops de Haan's class $\Pi$ at $0^+$ with signed slowly varying auxiliary
functions, establishing:

1. **Signed slow variation at $0^+$** (`Asymptotics.IsSignedSlowlyVaryingAtZero`): closure
   under negation, eventual nonvanishing, slow variation of the modulus, and signed slow variation
   of logarithmic powers $(\log x)^m$ ($m \in \mathbb{N}$).
2. **De Haan's class at $0^+$** (`Asymptotics.IsDeHaanAtZero`): sign duality
   $(\ell, c) \mapsto (-\ell, -c)$ and invariance under $o(\ell)$ (and bounded) perturbations.
3. **Bingham–Goldie–Teugels Theorem 3.8.6 at $0^+$**
   (`Asymptotics.IsDeHaanAtZero.exists_potter_bound_of_antitone`): global Potter-type bounds for
   $|(f(\lambda x) - f(x)) / \ell(x)|$ across $\lambda \in (0, 1]$ and $\lambda \in [1, \infty)$
   and for $f(x) / \ell(x)$ when $f$ is nonnegative and nonincreasing on $(0, \infty)$.
4. **Bingham–Goldie–Teugels Theorem 3.9.1 at $0^+$**
   (`Asymptotics.IsDeHaanAtZero.integrableOn_exp_neg_mul`,
   `Asymptotics.IsDeHaanAtZero.tendsto_laplace_sub_div`,
   `Asymptotics.IsDeHaanAtZero.tendsto_mul_laplace_div_zero`,
   `Asymptotics.IsDeHaanAtZero.tendsto_laplace_div_zero`): global Laplace integrability, the
   Euler–Mascheroni remainder asymptotic
   $(x^{-1} \int_0^\infty \mathrm{e}^{-y/x} f(y)\,\mathrm{d}y - f(x)) / \ell(x) \to -c \gamma$,
   and the vanishing-integral corollary $\int_0^\infty \mathrm{e}^{-y/x} f(y)\,\mathrm{d}y =
   o(\ell(x))$.
5. **Examples and counterexamples**: the logarithmic profile $\max(0, -\log x)$ and the
   dyadic staircase $\lfloor \max(0, -\log x / \log 2) \rfloor$.

## Main declarations

- `Asymptotics.IsSignedSlowlyVaryingAtZero`,
  `Asymptotics.isSignedSlowlyVaryingAtZero_def`,
  `Asymptotics.isSignedSlowlyVaryingAtZero_iff`,
  `Asymptotics.IsSlowlyVaryingAtZero.isSignedSlowlyVaryingAtZero`,
  `Asymptotics.IsSignedSlowlyVaryingAtZero.neg`,
  `Asymptotics.IsSignedSlowlyVaryingAtZero.eventually_ne_zero`,
  `Asymptotics.IsSignedSlowlyVaryingAtZero.abs`,
  `Asymptotics.isSignedSlowlyVaryingAtZero_log`,
  `Asymptotics.isSignedSlowlyVaryingAtZero_log_pow`,
  `Asymptotics.exists_isSignedSlowlyVaryingAtZero`,
  `Asymptotics.exists_not_isSignedSlowlyVaryingAtZero`.
- `Asymptotics.IsDeHaanAtZero`, `Asymptotics.isDeHaanAtZero_def`,
  `Asymptotics.isDeHaanAtZero_iff`,
  `Asymptotics.IsDeHaanAtZero.isSignedSlowlyVaryingAtZero`,
  `Asymptotics.IsDeHaanAtZero.tendsto_sub_div`,
  `Asymptotics.IsDeHaanAtZero.neg_aux`,
  `Asymptotics.IsDeHaanAtZero.congr_of_isLittleO`,
  `Asymptotics.IsDeHaanAtZero.of_abs_sub_le`.
- `Asymptotics.IsDeHaanAtZero.exists_potter_bound_of_antitone`.
- `Asymptotics.IsDeHaanAtZero.integrableOn_exp_neg_mul`,
  `Asymptotics.IsDeHaanAtZero.tendsto_laplace_sub_div`,
  `Asymptotics.IsDeHaanAtZero.tendsto_mul_laplace_div_zero`,
  `Asymptotics.IsDeHaanAtZero.tendsto_laplace_div_zero`.
- `Asymptotics.max_zero_neg_log_isDeHaanAtZero`,
  `Asymptotics.tendsto_laplace_max_zero_neg_log`,
  `Asymptotics.not_isDeHaanAtZero_floor_log_div`.

## References

* Pierpaolo De Blasi, Ramsés H. Mena, Igor Prünster, *Asymptotic behavior of the number of
  distinct values in a sample from the geometric stick-breaking process*, arXiv:2101.07607
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace Asymptotics

/-! ### 1. Signed Slow Variation at $0^+$ -/

/-- A function $\ell : \mathbb{R} \to \mathbb{R}$ is signed slowly varying at $0^+$ if either
$\ell$ or $-\ell$ is slowly varying at $0^+$. -/
@[expose]
def IsSignedSlowlyVaryingAtZero (ℓ : ℝ → ℝ) : Prop :=
  IsSlowlyVaryingAtZero ℓ ∨ IsSlowlyVaryingAtZero (fun x ↦ -ℓ x)

/-- Characterization of `IsSignedSlowlyVaryingAtZero ℓ` as slow variation of $\ell$ or $-\ell$
at $0^+$. -/
lemma isSignedSlowlyVaryingAtZero_iff {ℓ : ℝ → ℝ} :
    IsSignedSlowlyVaryingAtZero ℓ ↔
      IsSlowlyVaryingAtZero ℓ ∨ IsSlowlyVaryingAtZero (fun x ↦ -ℓ x) := Iff.rfl

/-- Definitional unfolding of `IsSignedSlowlyVaryingAtZero ℓ`. -/
lemma isSignedSlowlyVaryingAtZero_def (ℓ : ℝ → ℝ) :
    IsSignedSlowlyVaryingAtZero ℓ =
      (IsSlowlyVaryingAtZero ℓ ∨ IsSlowlyVaryingAtZero (fun x ↦ -ℓ x)) := rfl

/-- Every function slowly varying at $0^+$ is signed slowly varying at $0^+$. -/
lemma IsSlowlyVaryingAtZero.isSignedSlowlyVaryingAtZero {ℓ : ℝ → ℝ}
    (hℓ : IsSlowlyVaryingAtZero ℓ) : IsSignedSlowlyVaryingAtZero ℓ :=
  Or.inl hℓ

/-- Signed slow variation at $0^+$ is closed under negation. -/
lemma IsSignedSlowlyVaryingAtZero.neg {ℓ : ℝ → ℝ} (hℓ : IsSignedSlowlyVaryingAtZero ℓ) :
    IsSignedSlowlyVaryingAtZero (fun x ↦ -ℓ x) := by
  rcases hℓ with h | h
  · exact Or.inr (h.congr (Eventually.of_forall fun _ ↦ (neg_neg _).symm))
  · exact Or.inl h

/-- A signed slowly varying function at $0^+$ is eventually nonzero along `𝓝[>] 0`. -/
lemma IsSignedSlowlyVaryingAtZero.eventually_ne_zero {ℓ : ℝ → ℝ}
    (hℓ : IsSignedSlowlyVaryingAtZero ℓ) : ∀ᶠ x in 𝓝[>] (0 : ℝ), ℓ x ≠ 0 := by
  rcases hℓ with h | h
  · exact h.eventually_ne_zero
  · exact h.eventually_ne_zero.mono fun _ hx ↦ neg_ne_zero.mp hx

/-- The modulus of a signed slowly varying function at $0^+$ is slowly varying at $0^+$. -/
theorem IsSignedSlowlyVaryingAtZero.abs {ℓ : ℝ → ℝ} (hℓ : IsSignedSlowlyVaryingAtZero ℓ) :
    IsSlowlyVaryingAtZero (fun x ↦ |ℓ x|) := by
  rcases hℓ with h | h
  · exact h.congr (h.eventually_pos.mono fun _ hx ↦ (abs_of_pos hx).symm)
  · exact h.congr (h.eventually_pos.mono fun _ hx ↦ (abs_of_neg (neg_pos.mp hx)).symm)

/-- The logarithm $x \mapsto \log x$ is signed slowly varying at $0^+$. -/
theorem isSignedSlowlyVaryingAtZero_log : IsSignedSlowlyVaryingAtZero Real.log := by
  refine Or.inr ?_
  have hlog : IsSlowlyVaryingAtZero (fun x ↦ Real.log x⁻¹) :=
    isSlowlyVarying_iff_isSlowlyVaryingAtZero_inv.mp isSlowlyVarying_log
  exact hlog.congr (Eventually.of_forall fun x ↦ by simp [Real.log_inv])

/-- Every integer power $x \mapsto (\log x)^m$ ($m \in \mathbb{N}$) is signed slowly varying at
$0^+$. -/
theorem isSignedSlowlyVaryingAtZero_log_pow (m : ℕ) :
    IsSignedSlowlyVaryingAtZero (fun x ↦ Real.log x ^ m) := by
  have hbase : IsSlowlyVaryingAtZero (fun x ↦ Real.log x⁻¹) :=
    isSlowlyVarying_iff_isSlowlyVaryingAtZero_inv.mp isSlowlyVarying_log
  have hpow : IsSlowlyVaryingAtZero (fun x ↦ Real.log x⁻¹ ^ m) := by
    induction m with
    | zero => simpa only [pow_zero] using isSlowlyVaryingAtZero_const zero_lt_one
    | succ k ih =>
      have hmul : IsSlowlyVarying (fun u ↦ Real.log (u⁻¹)⁻¹ ^ k * Real.log (u⁻¹)⁻¹) :=
        (isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp ih).mul
          (isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp hbase)
      have hm : IsSlowlyVaryingAtZero (fun x ↦ Real.log x⁻¹ ^ k * Real.log x⁻¹) :=
        isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mpr <| by simpa only [inv_inv] using hmul
      exact hm.congr (Eventually.of_forall fun x ↦ (pow_succ (Real.log x⁻¹) k).symm)
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · refine Or.inl (hpow.congr (Eventually.of_forall fun x ↦ ?_))
    dsimp only
    rw [Real.log_inv, ← two_mul, pow_mul, neg_sq, ← pow_mul]
  · refine Or.inr (hpow.congr (Eventually.of_forall fun x ↦ ?_))
    dsimp only
    rw [Real.log_inv, pow_add, pow_one, pow_mul, neg_sq, ← pow_mul, pow_add, pow_one, mul_neg]

/-- There exists a function that is signed slowly varying at $0^+$. -/
theorem exists_isSignedSlowlyVaryingAtZero : ∃ ℓ : ℝ → ℝ, IsSignedSlowlyVaryingAtZero ℓ :=
  ⟨Real.log, isSignedSlowlyVaryingAtZero_log⟩

/-- Not every real function is signed slowly varying at $0^+$. -/
theorem exists_not_isSignedSlowlyVaryingAtZero : ∃ ℓ : ℝ → ℝ, ¬ IsSignedSlowlyVaryingAtZero ℓ := by
  refine ⟨fun x ↦ Real.exp x⁻¹, fun h ↦ ?_⟩
  have habs : IsSlowlyVarying (fun u ↦ |Real.exp (u⁻¹)⁻¹|) :=
    isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp h.abs
  exact not_isSlowlyVarying_exp
    (habs.congr (Eventually.of_forall fun u ↦ by simp [abs_of_pos (Real.exp_pos u)]))

/-! ### 2. De Haan's Class at $0^+$, Sign Duality, and Perturbation Invariance -/

/-- A function $f : \mathbb{R} \to \mathbb{R}$ belongs to de Haan's class at $0^+$ with auxiliary
function $\ell : \mathbb{R} \to \mathbb{R}$ and index $c \in \mathbb{R}$ if $\ell$ is signed
slowly varying at $0^+$ and $\lim_{x \to 0^+} (f(\lambda x) - f(x)) / \ell(x) = c \log \lambda$
for every $\lambda > 0$. -/
@[expose]
def IsDeHaanAtZero (f ℓ : ℝ → ℝ) (c : ℝ) : Prop :=
  IsSignedSlowlyVaryingAtZero ℓ ∧
    ∀ lam > 0, Tendsto (fun x ↦ (f (lam * x) - f x) / ℓ x) (𝓝[>] (0 : ℝ)) (𝓝 (c * Real.log lam))

/-- Characterization of `IsDeHaanAtZero f ℓ c` by signed slow variation of $\ell$ and difference
quotient limits. -/
lemma isDeHaanAtZero_iff {f ℓ : ℝ → ℝ} {c : ℝ} :
    IsDeHaanAtZero f ℓ c ↔ IsSignedSlowlyVaryingAtZero ℓ ∧
      ∀ lam > 0,
        Tendsto (fun x ↦ (f (lam * x) - f x) / ℓ x) (𝓝[>] (0 : ℝ)) (𝓝 (c * Real.log lam)) :=
  Iff.rfl

/-- Definitional unfolding of `IsDeHaanAtZero f ℓ c`. -/
lemma isDeHaanAtZero_def (f ℓ : ℝ → ℝ) (c : ℝ) :
    IsDeHaanAtZero f ℓ c = (IsSignedSlowlyVaryingAtZero ℓ ∧ ∀ lam > 0,
      Tendsto (fun x ↦ (f (lam * x) - f x) / ℓ x) (𝓝[>] (0 : ℝ)) (𝓝 (c * Real.log lam))) := rfl

/-- The auxiliary function of a de Haan function at $0^+$ is signed slowly varying at $0^+$. -/
lemma IsDeHaanAtZero.isSignedSlowlyVaryingAtZero {f ℓ : ℝ → ℝ} {c : ℝ}
    (hf : IsDeHaanAtZero f ℓ c) : IsSignedSlowlyVaryingAtZero ℓ := hf.1

/-- Difference quotient limit $(f(\lambda x) - f(x)) / \ell(x) \to c \log \lambda$ as
$x \to 0^+$ for $\lambda > 0$. -/
lemma IsDeHaanAtZero.tendsto_sub_div {f ℓ : ℝ → ℝ} {c : ℝ}
    (hf : IsDeHaanAtZero f ℓ c) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun x ↦ (f (lam * x) - f x) / ℓ x) (𝓝[>] (0 : ℝ)) (𝓝 (c * Real.log lam)) :=
  hf.2 lam hlam

/-- Sign duality for de Haan's class at $0^+$: negating the auxiliary function $\ell$ negates the
index $c$. -/
theorem IsDeHaanAtZero.neg_aux {f ℓ : ℝ → ℝ} {c : ℝ} (hf : IsDeHaanAtZero f ℓ c) :
    IsDeHaanAtZero f (fun x ↦ -ℓ x) (-c) := by
  refine ⟨hf.isSignedSlowlyVaryingAtZero.neg, fun lam hlam ↦ ?_⟩
  simpa only [div_neg, neg_mul] using (hf.tendsto_sub_div hlam).neg

private lemma tendsto_const_mul_nhdsGT_zero {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun x : ℝ ↦ lam * x) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa only [mul_zero] using (continuous_const_mul lam).tendsto (0 : ℝ)),
    eventually_mem_nhdsWithin.mono fun _ hx ↦ mul_pos hlam hx⟩

/-- Little-$o$ perturbation invariance: if $f$ belongs to de Haan's class at $0^+$ with auxiliary
function $\ell$ and index $c$, and $g(x) - f(x) = o(\ell(x))$ as $x \to 0^+$, then $g$ also
belongs to de Haan's class at $0^+$ with auxiliary function $\ell$ and index $c$. -/
theorem IsDeHaanAtZero.congr_of_isLittleO {f g ℓ : ℝ → ℝ} {c : ℝ}
    (hf : IsDeHaanAtZero f ℓ c) (hdiff : (fun x ↦ g x - f x) =o[𝓝[>] (0 : ℝ)] ℓ) :
    IsDeHaanAtZero g ℓ c := by
  refine ⟨hf.isSignedSlowlyVaryingAtZero, fun lam hlam ↦ ?_⟩
  have hℓ_ne := hf.isSignedSlowlyVaryingAtZero.eventually_ne_zero
  have hℓ_lam_ne : ∀ᶠ x in 𝓝[>] (0 : ℝ), ℓ (lam * x) ≠ 0 :=
    (tendsto_const_mul_nhdsGT_zero hlam).eventually hℓ_ne
  have hlim0 : Tendsto (fun x ↦ (g x - f x) / ℓ x) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (Asymptotics.isLittleO_iff_tendsto' (hℓ_ne.mono fun _ hx h0 ↦ absurd h0 hx)).mp hdiff
  have hlim_lam : Tendsto (fun x ↦ (g (lam * x) - f (lam * x)) / ℓ x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hprod := (hlim0.comp (tendsto_const_mul_nhdsGT_zero hlam)).mul
      (hf.isSignedSlowlyVaryingAtZero.abs.tendsto_div hlam)
    rw [zero_mul] at hprod
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [Metric.tendsto_nhds.mp hprod ε hε, hℓ_ne, hℓ_lam_ne] with x hx hℓx hℓlx
    have habs_eq : |(g (lam * x) - f (lam * x)) / ℓ x| =
        |((g (lam * x) - f (lam * x)) / ℓ (lam * x)) * (|ℓ (lam * x)| / |ℓ x|)| := by
      rw [abs_mul, abs_div, abs_div, abs_div, abs_abs, abs_abs]
      field_simp [abs_pos.mpr hℓx, abs_pos.mpr hℓlx]
    simpa only [Function.comp_apply, Real.dist_eq, sub_zero, habs_eq] using hx
  have hcomb := ((hf.tendsto_sub_div hlam).add hlim_lam).sub hlim0
  rw [add_zero, sub_zero] at hcomb
  exact hcomb.congr fun x ↦ by ring

/-- Bounded perturbation corollary: if $|g(x) - f(x)| \le C$ eventually as $x \to 0^+$ and
$|\ell(x)| \to +\infty$ as $x \to 0^+$, then de Haan membership transfers from $f$ to $g$. -/
theorem IsDeHaanAtZero.of_abs_sub_le {f g ℓ : ℝ → ℝ} {c C : ℝ}
    (hf : IsDeHaanAtZero f ℓ c) (hbd : ∀ᶠ x in 𝓝[>] (0 : ℝ), |g x - f x| ≤ C)
    (hℓ_top : Tendsto (fun x ↦ |ℓ x|) (𝓝[>] (0 : ℝ)) atTop) : IsDeHaanAtZero g ℓ c := by
  refine hf.congr_of_isLittleO (Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_)
  filter_upwards [hbd, hℓ_top.eventually_ge_atTop (max C 0 / ε)] with x hxbd hxℓ
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact hxbd.trans ((le_max_left C 0).trans ((div_le_iff₀' hε).mp hxℓ))

/-! ### 3. BGT Theorem 3.8.6 Global Dominance Bound at $0^+$ -/

private lemma potter_zero_of_sv {ℓ : ℝ → ℝ} (hℓ_meas : Measurable ℓ)
    (hℓ_pos : IsSlowlyVaryingAtZero ℓ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T > 0, (∀ y ∈ Ioc (0 : ℝ) T⁻¹, 0 < ℓ y) ∧
      ∀ y ∈ Ioc (0 : ℝ) T⁻¹, ∀ z ∈ Ioc (0 : ℝ) T⁻¹,
        ℓ y / ℓ z ≤ 2 * max ((y / z) ^ δ) ((y / z) ^ (-δ)) := by
  let L : ℝ → ℝ := fun u ↦ ℓ u⁻¹
  have hL : IsSlowlyVarying L := isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp hℓ_pos
  obtain ⟨T, hT, hL_pos, hL_pot⟩ :=
    hL.exists_potter_bound (hℓ_meas.comp measurable_inv) one_lt_two hδ
  refine ⟨T, hT, fun y hy ↦ by
      simpa only [L, inv_inv] using hL_pos y⁻¹ ((le_inv_comm₀ hy.1 hT).mp hy.2),
    fun y hy z hz ↦ ?_⟩
  have hp := hL_pot z⁻¹ ((le_inv_comm₀ hz.1 hT).mp hz.2) y⁻¹ ((le_inv_comm₀ hy.1 hT).mp hy.2)
  dsimp only [L] at hp
  rw [inv_inv, inv_inv, show y⁻¹ / z⁻¹ = (y / z)⁻¹ by field_simp [hy.1.ne', hz.1.ne']] at hp
  have hyz : 0 < y / z := div_pos hy.1 hz.1
  rwa [Real.inv_rpow hyz.le, Real.inv_rpow hyz.le, ← Real.rpow_neg hyz.le,
    Real.rpow_neg hyz.le, inv_inv, ← Real.rpow_neg hyz.le, max_comm] at hp

private lemma exists_const_div_le_rpow_neg_of_sv {f ℓ : ℝ → ℝ} (hf_nn : ∀ x > 0, 0 ≤ f x)
    (hℓ_meas : Measurable ℓ) (hℓ_pos : IsSlowlyVaryingAtZero ℓ) {x₀ T δ : ℝ}
    (hx₀_pos : 0 < x₀) (hx₀_le_T : x₀ ≤ T⁻¹) (hδ : 0 < δ)
    (hℓ_pos_x₀ : ∀ x ∈ Ioc (0 : ℝ) x₀, 0 < ℓ x)
    (hpot_zero : ∀ y ∈ Ioc (0 : ℝ) T⁻¹, ∀ z ∈ Ioc (0 : ℝ) T⁻¹,
      ℓ y / ℓ z ≤ 2 * max ((y / z) ^ (δ / 2)) ((y / z) ^ (-(δ / 2)))) :
    ∃ C₁ > 0, ∀ x ∈ Ioc (0 : ℝ) x₀, f x₀ / ℓ x ≤ C₁ * x ^ (-δ) := by
  let L : ℝ → ℝ := fun u ↦ ℓ u⁻¹
  have hL : IsSlowlyVarying L := isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp hℓ_pos
  have hinv_decay : Tendsto (fun x : ℝ ↦ x ^ δ / ℓ x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hL_inv_decay := (hL.inv.tendsto_rpow_neg_mul_nhds_zero (hℓ_meas.comp measurable_inv).inv
      hδ).comp tendsto_inv_nhdsGT_zero
    refine hL_inv_decay.congr' (eventually_mem_nhdsWithin.mono fun x (hx : 0 < x) ↦ ?_)
    dsimp only [Function.comp_apply, L]
    rw [inv_inv, Real.inv_rpow hx.le, Real.rpow_neg hx.le, inv_inv, div_eq_mul_inv]
  obtain ⟨x₁, hx₁_pos, hx₁_sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (Metric.tendsto_nhds.mp hinv_decay 1 zero_lt_one)
  have hx₁_min : 0 < min x₀ x₁ := lt_min hx₀_pos hx₁_pos
  have hℓx₀_pos : 0 < ℓ x₀ := hℓ_pos_x₀ x₀ ⟨hx₀_pos, le_rfl⟩
  let B : ℝ := 2 * (x₀ / min x₀ x₁) ^ (δ / 2) * (ℓ x₀)⁻¹
  let C₁ : ℝ := max (f x₀) 1 * max (x₀ ^ δ * B) 1
  have hB_pos : 0 < B :=
    mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos (div_pos hx₀_pos hx₁_min) _))
      (inv_pos.mpr hℓx₀_pos)
  have hC₁_pos : 0 < C₁ :=
    mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  refine ⟨C₁, hC₁_pos, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := hx.1
  have hℓx_pos : 0 < ℓ x := hℓ_pos_x₀ x hx
  have hfx₀_nn : 0 ≤ f x₀ := hf_nn x₀ hx₀_pos
  by_cases hx_lt : x ≤ x₁
  · have hdist : |x ^ δ / ℓ x| < 1 := by
      have hmem : x ^ δ / ℓ x ∈ Metric.ball (0 : ℝ) 1 := hx₁_sub ⟨hx_pos, hx_lt⟩
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hmem
    rw [abs_of_pos (div_pos (Real.rpow_pos_of_pos hx_pos δ) hℓx_pos)] at hdist
    have hinvℓ : (ℓ x)⁻¹ ≤ x ^ (-δ) := by
      rw [Real.rpow_neg hx_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hx_pos δ) ((div_lt_one hℓx_pos).mp hdist).le
    calc f x₀ / ℓ x = f x₀ * (ℓ x)⁻¹ := div_eq_mul_inv _ _
      _ ≤ max (f x₀) 1 * x ^ (-δ) :=
          mul_le_mul (le_max_left _ _) hinvℓ (inv_nonneg.mpr hℓx_pos.le) (by positivity)
      _ ≤ C₁ * x ^ (-δ) :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (le_max_right _ _))
            (Real.rpow_nonneg hx_pos.le _)
  · push Not at hx_lt
    have hx_ge_min : min x₀ x₁ ≤ x := (min_le_right _ _).trans hx_lt.le
    have hp := hpot_zero x₀ ⟨hx₀_pos, hx₀_le_T⟩ x ⟨hx₁_min.trans_le hx_ge_min, hx.2.trans hx₀_le_T⟩
    rw [max_rpow_eq_of_one_le ((one_le_div hx_pos).mpr hx.2) (half_pos hδ)] at hp
    have hle_B : (ℓ x)⁻¹ ≤ B := by
      rw [show (ℓ x)⁻¹ = (ℓ x₀ / ℓ x) * (ℓ x₀)⁻¹ by field_simp [hℓx₀_pos.ne']]
      have hrp_le : (x₀ / x) ^ (δ / 2) ≤ (x₀ / min x₀ x₁) ^ (δ / 2) :=
        Real.rpow_le_rpow (div_pos hx₀_pos hx_pos).le
          (div_le_div_of_nonneg_left hx₀_pos.le hx₁_min hx_ge_min) (half_pos hδ).le
      exact mul_le_mul_of_nonneg_right (hp.trans (by linarith)) (inv_nonneg.mpr hℓx₀_pos.le)
    have hx_pow_le : 1 ≤ x₀ ^ δ * x ^ (-δ) := by
      rw [Real.rpow_neg hx_pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hx_pos δ)]
      exact Real.rpow_le_rpow hx_pos.le hx.2 hδ.le
    calc f x₀ / ℓ x = f x₀ * (ℓ x)⁻¹ := div_eq_mul_inv _ _
      _ ≤ max (f x₀) 1 * B := mul_le_mul (le_max_left _ _) hle_B (inv_nonneg.mpr hℓx_pos.le)
          (by positivity)
      _ ≤ max (f x₀) 1 * (B * (x₀ ^ δ * x ^ (-δ))) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hB_pos.le hx_pow_le) (by positivity)
      _ = max (f x₀) 1 * (x₀ ^ δ * B) * x ^ (-δ) := by ring
      _ ≤ C₁ * x ^ (-δ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
            (Real.rpow_nonneg hx_pos.le _)

private lemma two_rpow_nat_mul_half {δ : ℝ} (j : ℕ) :
    ((1 / 2 : ℝ) ^ j) ^ (-(δ / 2)) = ((2 : ℝ) ^ (δ / 2)) ^ j := by
  rw [one_div, inv_pow, Real.inv_rpow (pow_nonneg zero_le_two j),
    ← Real.rpow_neg (pow_nonneg zero_le_two j), neg_neg, ← Real.rpow_natCast,
    ← Real.rpow_mul zero_le_two, mul_comm, Real.rpow_mul zero_le_two, Real.rpow_natCast]

private lemma two_rpow_nat_half {δ : ℝ} (j : ℕ) :
    ((2 : ℝ) ^ j) ^ (δ / 2) = ((2 : ℝ) ^ (δ / 2)) ^ j := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm,
    Real.rpow_mul zero_le_two, Real.rpow_natCast]

private lemma potter_bound_down_of_antitone {f ℓ : ℝ → ℝ}
    (hf_anti : AntitoneOn f (Ioi 0)) {x₀ T M δ : ℝ}
    (hx₀_le_T : x₀ ≤ T⁻¹) (hM_pos : 0 < M) (hδ : 0 < δ)
    (hℓ_pos_x₀ : ∀ x ∈ Ioc (0 : ℝ) x₀, 0 < ℓ x)
    (hpot_zero : ∀ y ∈ Ioc (0 : ℝ) T⁻¹, ∀ z ∈ Ioc (0 : ℝ) T⁻¹,
      ℓ y / ℓ z ≤ 2 * max ((y / z) ^ (δ / 2)) ((y / z) ^ (-(δ / 2))))
    (hhalf_bd : ∀ x ∈ Ioc (0 : ℝ) x₀, 0 ≤ f ((1 / 2) * x) - f x ∧
      f ((1 / 2) * x) - f x ≤ M * ℓ x) :
    let C₀ : ℝ := 2 * M * ((2 : ℝ) ^ (δ / 2) / ((2 : ℝ) ^ (δ / 2) - 1))
    0 < C₀ ∧ ∀ x ∈ Ioc (0 : ℝ) x₀, ∀ lam ∈ Ioc (0 : ℝ) 1,
      |(f (lam * x) - f x) / ℓ x| ≤ C₀ * lam ^ (-δ) := by
  have hε : 0 < δ / 2 := half_pos hδ
  have h2ε_gt : 1 < (2 : ℝ) ^ (δ / 2) := Real.one_lt_rpow one_lt_two hε
  let C₀ : ℝ := 2 * M * ((2 : ℝ) ^ (δ / 2) / ((2 : ℝ) ^ (δ / 2) - 1))
  have hC₀_pos : 0 < C₀ :=
    mul_pos (mul_pos two_pos hM_pos)
      (div_pos (Real.rpow_pos_of_pos two_pos (δ / 2)) (sub_pos.mpr h2ε_gt))
  refine ⟨hC₀_pos, fun x hx lam hlam ↦ ?_⟩
  have hx_pos : 0 < x := hx.1
  have hℓx_pos : 0 < ℓ x := hℓ_pos_x₀ x hx
  have hlam_pos : 0 < lam := hlam.1
  have hlam_le1 : lam ≤ 1 := hlam.2
  have hlog_nn : 0 ≤ Real.log lam⁻¹ / Real.log 2 :=
    div_nonneg (Real.log_nonneg ((one_le_inv₀ hlam_pos).mpr hlam_le1)) (Real.log_pos one_lt_two).le
  let k : ℕ := ⌊Real.log lam⁻¹ / Real.log 2⌋₊
  have h2k_le : (2 : ℝ) ^ k ≤ lam⁻¹ := by
    rw [← Real.log_le_log_iff (pow_pos two_pos k) (inv_pos.mpr hlam_pos), Real.log_pow]
    exact (le_div_iff₀ (Real.log_pos one_lt_two)).mp (Nat.floor_le hlog_nn)
  have hlam_gt_2k1 : (2 : ℝ) ^ (-((k : ℝ) + 1)) < lam := by
    have hlt_pow : lam⁻¹ < (2 : ℝ) ^ ((k : ℝ) + 1) := by
      rw [← Real.log_lt_log_iff (inv_pos.mpr hlam_pos) (Real.rpow_pos_of_pos two_pos _),
        Real.log_rpow two_pos]
      exact (div_lt_iff₀ (Real.log_pos one_lt_two)).mp (Nat.lt_floor_add_one _)
    rw [Real.rpow_neg zero_le_two]
    exact inv_lt_of_inv_lt₀ hlam_pos hlt_pow
  have hy_mem : ∀ j : ℕ, (1 / 2 : ℝ) ^ j * x ∈ Ioc (0 : ℝ) x₀ := fun j ↦
    ⟨mul_pos (pow_pos (by norm_num) j) hx_pos,
      (mul_le_of_le_one_left hx_pos.le (pow_le_one₀ (by norm_num) (by norm_num))).trans hx.2⟩
  have h_low_mul : (1 / 2 : ℝ) ^ (k + 1) * x ≤ lam * x := by
    rw [show (1 / 2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (-((k : ℝ) + 1)) by
      rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two, Nat.cast_add,
        Nat.cast_one]]
    exact mul_le_mul_of_nonneg_right hlam_gt_2k1.le hx_pos.le
  have hanti_step : f (lam * x) - f x ≤ f ((1 / 2 : ℝ) ^ (k + 1) * x) - f x :=
    sub_le_sub_right (hf_anti (hy_mem (k + 1)).1 (mul_pos hlam_pos hx_pos) h_low_mul) (f x)
  have hstep_sum : f ((1 / 2 : ℝ) ^ (k + 1) * x) - f x ≤
      ∑ j ∈ Finset.range (k + 1), M * ℓ ((1 / 2 : ℝ) ^ j * x) := by
    rw [show f ((1 / 2 : ℝ) ^ (k + 1) * x) - f x =
        ∑ j ∈ Finset.range (k + 1), (f ((1 / 2 : ℝ) ^ (j + 1) * x) - f ((1 / 2 : ℝ) ^ j * x)) by
      simpa using (Finset.sum_range_sub (fun j ↦ f ((1 / 2 : ℝ) ^ j * x)) (k + 1)).symm]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [show (1 / 2 : ℝ) ^ (j + 1) * x = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ j * x) by
      rw [pow_succ']; ring]
    exact (hhalf_bd _ (hy_mem j)).2
  have hpot_sum : ∑ j ∈ Finset.range (k + 1), ℓ ((1 / 2 : ℝ) ^ j * x) / ℓ x ≤
      ∑ j ∈ Finset.range (k + 1), 2 * ((2 : ℝ) ^ (δ / 2)) ^ j := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hp := hpot_zero ((1 / 2 : ℝ) ^ j * x) ⟨(hy_mem j).1, (hy_mem j).2.trans hx₀_le_T⟩
      x ⟨hx_pos, hx.2.trans hx₀_le_T⟩
    rwa [show ((1 / 2 : ℝ) ^ j * x) / x = (1 / 2 : ℝ) ^ j by field_simp [hx_pos.ne'],
      max_rpow_eq_of_le_one (pow_pos (by norm_num) j)
        (pow_le_one₀ (by norm_num) (by norm_num)) hε,
      two_rpow_nat_mul_half] at hp
  have hgeom : ∑ j ∈ Finset.range (k + 1), ((2 : ℝ) ^ (δ / 2)) ^ j ≤
      (2 ^ (δ / 2) / (2 ^ (δ / 2) - 1)) * ((2 : ℝ) ^ (δ / 2)) ^ k := by
    rw [geom_sum_eq h2ε_gt.ne']
    calc (((2 : ℝ) ^ (δ / 2)) ^ (k + 1) - 1) / ((2 : ℝ) ^ (δ / 2) - 1)
        ≤ (((2 : ℝ) ^ (δ / 2)) ^ (k + 1)) / ((2 : ℝ) ^ (δ / 2) - 1) :=
          div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr h2ε_gt).le
      _ = (2 ^ (δ / 2) / (2 ^ (δ / 2) - 1)) * ((2 : ℝ) ^ (δ / 2)) ^ k := by
          rw [pow_succ']; ring
  have hlam_pow : ((2 : ℝ) ^ (δ / 2)) ^ k ≤ lam ^ (-δ) := by
    rw [← two_rpow_nat_half k]
    calc ((2 : ℝ) ^ k) ^ (δ / 2) ≤ (lam⁻¹) ^ (δ / 2) :=
          Real.rpow_le_rpow (pow_nonneg zero_le_two k) h2k_le hε.le
      _ = lam ^ (-(δ / 2)) := by rw [Real.inv_rpow hlam_pos.le, ← Real.rpow_neg hlam_pos.le]
      _ ≤ lam ^ (-δ) := Real.rpow_le_rpow_of_exponent_ge hlam_pos hlam_le1 (by linarith)
  have hf_sub_nn : 0 ≤ f (lam * x) - f x :=
    sub_nonneg.mpr (hf_anti (mul_pos hlam_pos hx_pos) hx_pos
      (mul_le_of_le_one_left hx_pos.le hlam_le1))
  rw [abs_of_nonneg (div_nonneg hf_sub_nn hℓx_pos.le)]
  calc (f (lam * x) - f x) / ℓ x
      ≤ (f ((1 / 2 : ℝ) ^ (k + 1) * x) - f x) / ℓ x :=
        div_le_div_of_nonneg_right hanti_step hℓx_pos.le
    _ ≤ (∑ j ∈ Finset.range (k + 1), M * ℓ ((1 / 2 : ℝ) ^ j * x)) / ℓ x :=
        div_le_div_of_nonneg_right hstep_sum hℓx_pos.le
    _ = M * ∑ j ∈ Finset.range (k + 1), ℓ ((1 / 2 : ℝ) ^ j * x) / ℓ x := by
        rw [Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [mul_div_assoc]
    _ ≤ M * ∑ j ∈ Finset.range (k + 1), 2 * ((2 : ℝ) ^ (δ / 2)) ^ j :=
        mul_le_mul_of_nonneg_left hpot_sum hM_pos.le
    _ = 2 * M * ∑ j ∈ Finset.range (k + 1), ((2 : ℝ) ^ (δ / 2)) ^ j := by
        rw [← Finset.mul_sum]; ring
    _ ≤ 2 * M * ((2 ^ (δ / 2) / (2 ^ (δ / 2) - 1)) * ((2 : ℝ) ^ (δ / 2)) ^ k) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = C₀ * ((2 : ℝ) ^ (δ / 2)) ^ k := by dsimp only [C₀]; ring
    _ ≤ C₀ * lam ^ (-δ) := mul_le_mul_of_nonneg_left hlam_pow hC₀_pos.le

private lemma potter_bound_up_small_of_antitone {f ℓ : ℝ → ℝ}
    (hf_anti : AntitoneOn f (Ioi 0)) {x₀ T M δ : ℝ}
    (hx₀_le_T : x₀ ≤ T⁻¹) (hM_pos : 0 < M) (hδ : 0 < δ)
    (hℓ_pos_x₀ : ∀ x ∈ Ioc (0 : ℝ) x₀, 0 < ℓ x)
    (hpot_zero : ∀ y ∈ Ioc (0 : ℝ) T⁻¹, ∀ z ∈ Ioc (0 : ℝ) T⁻¹,
      ℓ y / ℓ z ≤ 2 * max ((y / z) ^ (δ / 2)) ((y / z) ^ (-(δ / 2))))
    (hhalf_bd : ∀ x ∈ Ioc (0 : ℝ) x₀, 0 ≤ f ((1 / 2) * x) - f x ∧
      f ((1 / 2) * x) - f x ≤ M * ℓ x) :
    let C_up : ℝ := 2 * M * (1 + 1 / (1 - (1 / 2 : ℝ) ^ (δ / 2)))
    0 < C_up ∧ ∀ x ∈ Ioc (0 : ℝ) x₀, ∀ lam ∈ Ici (1 : ℝ), lam * x ≤ x₀ →
      |(f (lam * x) - f x) / ℓ x| ≤ C_up * lam ^ δ := by
  have hε : 0 < δ / 2 := half_pos hδ
  have h2m_gt : (1 / 2 : ℝ) ^ (δ / 2) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hε
  let C_up : ℝ := 2 * M * (1 + 1 / (1 - (1 / 2 : ℝ) ^ (δ / 2)))
  have hC_up_pos : 0 < C_up := by
    have h1 : 0 < 1 - (1 / 2 : ℝ) ^ (δ / 2) := sub_pos.mpr h2m_gt
    positivity
  refine ⟨hC_up_pos, fun x hx lam hlam hlamx ↦ ?_⟩
  have hx_pos : 0 < x := hx.1
  have hℓx_pos : 0 < ℓ x := hℓ_pos_x₀ x hx
  have hlam_ge1 : 1 ≤ lam := hlam
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam_ge1
  have hlog_nn : 0 ≤ Real.log lam / Real.log 2 :=
    div_nonneg (Real.log_nonneg hlam_ge1) (Real.log_pos one_lt_two).le
  let m : ℕ := ⌊Real.log lam / Real.log 2⌋₊
  have h2m_le : (2 : ℝ) ^ m ≤ lam := by
    rw [← Real.log_le_log_iff (pow_pos two_pos m) hlam_pos, Real.log_pow]
    exact (le_div_iff₀ (Real.log_pos one_lt_two)).mp (Nat.floor_le hlog_nn)
  have hlam_lt_2m1 : lam < (2 : ℝ) ^ (m + 1) := by
    rw [← Real.log_lt_log_iff hlam_pos (pow_pos two_pos (m + 1)), Real.log_pow,
      Nat.cast_add, Nat.cast_one]
    exact (div_lt_iff₀ (Real.log_pos one_lt_two)).mp (Nat.lt_floor_add_one _)
  have hy_mem : ∀ j ≤ m, (2 : ℝ) ^ j * x ∈ Ioc (0 : ℝ) x₀ := fun j hj ↦
    ⟨mul_pos (pow_pos two_pos j) hx_pos,
      (mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ one_le_two hj).trans h2m_le)
        hx_pos.le).trans hlamx⟩
  have hlamx_mem : lam * x ∈ Ioc (0 : ℝ) x₀ := ⟨mul_pos hlam_pos hx_pos, hlamx⟩
  have hstep_le : ∀ j ∈ Finset.range m,
      f ((2 : ℝ) ^ j * x) - f ((2 : ℝ) ^ (j + 1) * x) ≤ M * ℓ ((2 : ℝ) ^ (j + 1) * x) := by
    intro j hj
    rw [show (2 : ℝ) ^ j * x = (1 / 2 : ℝ) * ((2 : ℝ) ^ (j + 1) * x) by rw [pow_succ']; ring]
    exact (hhalf_bd _ (hy_mem (j + 1) (Finset.mem_range.mp hj))).2
  have hrem_le : f ((2 : ℝ) ^ m * x) - f (lam * x) ≤ M * ℓ (lam * x) := by
    have hlow : (1 / 2 : ℝ) * (lam * x) ≤ (2 : ℝ) ^ m * x := by
      calc (1 / 2 : ℝ) * (lam * x) = (lam / 2) * x := by ring
        _ ≤ ((2 : ℝ) ^ (m + 1) / 2) * x :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlam_lt_2m1.le two_pos.le)
              hx_pos.le
        _ = (2 : ℝ) ^ m * x := by rw [pow_succ']; ring
    exact (sub_le_sub_right (hf_anti (mul_pos (by norm_num) hlamx_mem.1) (hy_mem m le_rfl).1 hlow)
      _).trans (hhalf_bd _ hlamx_mem).2
  have hf_sub_nn : 0 ≤ f x - f (lam * x) :=
    sub_nonneg.mpr (hf_anti hx_pos (mul_pos hlam_pos hx_pos)
      (le_mul_of_one_le_left hx_pos.le hlam_ge1))
  rw [← abs_neg, ← neg_div, neg_sub, abs_of_nonneg (div_nonneg hf_sub_nn hℓx_pos.le)]
  have hdecomp : f x - f (lam * x) =
      (∑ j ∈ Finset.range m, (f ((2 : ℝ) ^ j * x) - f ((2 : ℝ) ^ (j + 1) * x))) +
        (f ((2 : ℝ) ^ m * x) - f (lam * x)) := by
    have htele : ∑ j ∈ Finset.range m, (f ((2 : ℝ) ^ j * x) - f ((2 : ℝ) ^ (j + 1) * x)) =
        f x - f ((2 : ℝ) ^ m * x) := by
      simpa using Finset.sum_range_sub' (fun j ↦ f ((2 : ℝ) ^ j * x)) m
    linarith
  have hpot_sum : (∑ j ∈ Finset.range m, ℓ ((2 : ℝ) ^ (j + 1) * x) / ℓ x) + ℓ (lam * x) / ℓ x ≤
      (∑ j ∈ Finset.range m, 2 * ((2 : ℝ) ^ (δ / 2)) ^ (j + 1)) + 2 * lam ^ (δ / 2) := by
    refine add_le_add (Finset.sum_le_sum fun j hj ↦ ?_) ?_
    · have hj1 : j + 1 ≤ m := Finset.mem_range.mp hj
      have hp := hpot_zero ((2 : ℝ) ^ (j + 1) * x) ⟨(hy_mem (j + 1) hj1).1,
        (hy_mem (j + 1) hj1).2.trans hx₀_le_T⟩ x ⟨hx_pos, hx.2.trans hx₀_le_T⟩
      rwa [show ((2 : ℝ) ^ (j + 1) * x) / x = (2 : ℝ) ^ (j + 1) by field_simp [hx_pos.ne'],
        max_rpow_eq_of_one_le (one_le_pow₀ one_le_two) hε, two_rpow_nat_half] at hp
    · have hp := hpot_zero (lam * x) ⟨hlamx_mem.1, hlamx_mem.2.trans hx₀_le_T⟩
        x ⟨hx_pos, hx.2.trans hx₀_le_T⟩
      rwa [show (lam * x) / x = lam by field_simp [hx_pos.ne'],
        max_rpow_eq_of_one_le hlam_ge1 hε] at hp
  have hgeom : (∑ j ∈ Finset.range m, ((2 : ℝ) ^ (δ / 2)) ^ (j + 1)) + lam ^ (δ / 2) ≤
      (1 + 1 / (1 - (1 / 2 : ℝ) ^ (δ / 2))) * lam ^ (δ / 2) := by
    have h2m_pow : ((2 : ℝ) ^ (δ / 2)) ^ m ≤ lam ^ (δ / 2) := by
      rw [← two_rpow_nat_half m]
      exact Real.rpow_le_rpow (pow_nonneg zero_le_two m) h2m_le hε.le
    have h_inv_base : ((2 : ℝ) ^ (δ / 2))⁻¹ = (1 / 2 : ℝ) ^ (δ / 2) := by
      rw [← Real.inv_rpow zero_le_two, one_div]
    have hterm : ∑ j ∈ Finset.range m, ((2 : ℝ) ^ (δ / 2)) ^ (j + 1) =
        ((2 : ℝ) ^ (δ / 2)) ^ m * ∑ r ∈ Finset.range m, ((1 / 2 : ℝ) ^ (δ / 2)) ^ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ ↦ m - 1 - j)
        (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          have h1 := Finset.mem_range.mp hj₁; have h2 := Finset.mem_range.mp hj₂; omega)
        (fun r hr ↦ ⟨m - 1 - r, Finset.mem_range.mpr (by
          have := Finset.mem_range.mp hr; omega), by
          have := Finset.mem_range.mp hr; omega⟩)
        (fun j hj ↦ ?_)
      have hj_lt : j < m := Finset.mem_range.mp hj
      have hm_ge : m - 1 - j ≤ m := by omega
      have hj_eq : m - (m - 1 - j) = j + 1 := by omega
      rw [← h_inv_base, inv_pow, ← div_eq_mul_inv, ← hj_eq,
        pow_sub₀ ((2 : ℝ) ^ (δ / 2)) (Real.rpow_pos_of_pos two_pos _).ne' hm_ge]
      ring
    have hsum_le : ∑ j ∈ Finset.range m, ((2 : ℝ) ^ (δ / 2)) ^ (j + 1) ≤
        (1 / (1 - (1 / 2 : ℝ) ^ (δ / 2))) * ((2 : ℝ) ^ (δ / 2)) ^ m := by
      rw [hterm, mul_comm (((2 : ℝ) ^ (δ / 2)) ^ m)]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by positivity) m)
      rw [geom_sum_eq h2m_gt.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
      exact div_le_div_of_nonneg_right
        (by linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (δ / 2)) m])
        (sub_pos.mpr h2m_gt).le
    have h1_sub_pos : 0 < 1 - (1 / 2 : ℝ) ^ (δ / 2) := sub_pos.mpr h2m_gt
    calc (∑ j ∈ Finset.range m, ((2 : ℝ) ^ (δ / 2)) ^ (j + 1)) + lam ^ (δ / 2)
        ≤ (1 / (1 - (1 / 2 : ℝ) ^ (δ / 2))) * ((2 : ℝ) ^ (δ / 2)) ^ m + lam ^ (δ / 2) := by
          gcongr
      _ ≤ (1 / (1 - (1 / 2 : ℝ) ^ (δ / 2))) * lam ^ (δ / 2) + lam ^ (δ / 2) := by gcongr
      _ = (1 + 1 / (1 - (1 / 2 : ℝ) ^ (δ / 2))) * lam ^ (δ / 2) := by ring
  calc (f x - f (lam * x)) / ℓ x
      = ((∑ j ∈ Finset.range m, (f ((2 : ℝ) ^ j * x) - f ((2 : ℝ) ^ (j + 1) * x))) +
          (f ((2 : ℝ) ^ m * x) - f (lam * x))) / ℓ x := by rw [hdecomp]
    _ ≤ ((∑ j ∈ Finset.range m, M * ℓ ((2 : ℝ) ^ (j + 1) * x)) + M * ℓ (lam * x)) / ℓ x :=
        div_le_div_of_nonneg_right (add_le_add (Finset.sum_le_sum hstep_le) hrem_le) hℓx_pos.le
    _ = M * ((∑ j ∈ Finset.range m, ℓ ((2 : ℝ) ^ (j + 1) * x) / ℓ x) + ℓ (lam * x) / ℓ x) := by
        rw [add_div, Finset.sum_div, mul_add, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ by rw [mul_div_assoc]
        · rw [mul_div_assoc]
    _ ≤ M * ((∑ j ∈ Finset.range m, 2 * ((2 : ℝ) ^ (δ / 2)) ^ (j + 1)) + 2 * lam ^ (δ / 2)) :=
        mul_le_mul_of_nonneg_left hpot_sum hM_pos.le
    _ = 2 * M * ((∑ j ∈ Finset.range m, ((2 : ℝ) ^ (δ / 2)) ^ (j + 1)) + lam ^ (δ / 2)) := by
        rw [mul_add, Finset.mul_sum, mul_add, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ by ring
        · ring
    _ ≤ 2 * M * ((1 + 1 / (1 - (1 / 2 : ℝ) ^ (δ / 2))) * lam ^ (δ / 2)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = C_up * lam ^ (δ / 2) := by dsimp only [C_up]; ring
    _ ≤ C_up * lam ^ δ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hlam_ge1 (by linarith)) hC_up_pos.le

/-- **Bingham–Goldie–Teugels Theorem 3.8.6 at $0^+$**: if $f$ is nonnegative and nonincreasing
on $(0, \infty)$, $\ell$ is Borel measurable and slowly varying at $0^+$, and $f$ belongs to
de Haan's class at $0^+$ with auxiliary function $\ell$ and index $c$, then for every $\delta > 0$
there exist $x_0 > 0$ and $C > 0$ such that $\ell > 0$ on $(0, x_0]$,
$|(f(\lambda x) - f(x)) / \ell(x)| \le C \lambda^{-\delta}$ for $x \in (0, x_0]$ and
$\lambda \in (0, 1]$, $|(f(\lambda x) - f(x)) / \ell(x)| \le C \lambda^{\delta}$ for
$x \in (0, x_0]$ and $\lambda \in [1, \infty)$, and $f(x) / \ell(x) \le C x^{-\delta}$ for
$x \in (0, x_0]$. -/
theorem IsDeHaanAtZero.exists_potter_bound_of_antitone {f ℓ : ℝ → ℝ} {c : ℝ}
    (hf_anti : AntitoneOn f (Ioi 0)) (hf_nn : ∀ x > 0, 0 ≤ f x)
    (hℓ_meas : Measurable ℓ) (hℓ_pos : IsSlowlyVaryingAtZero ℓ)
    (hdeHaan : IsDeHaanAtZero f ℓ c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x₀ > 0, ∃ C > 0,
      (∀ x ∈ Ioc (0 : ℝ) x₀, 0 < ℓ x) ∧
      (∀ x ∈ Ioc (0 : ℝ) x₀, ∀ lam ∈ Ioc (0 : ℝ) 1,
        |(f (lam * x) - f x) / ℓ x| ≤ C * lam ^ (-δ)) ∧
      (∀ x ∈ Ioc (0 : ℝ) x₀, ∀ lam ∈ Ici (1 : ℝ),
        |(f (lam * x) - f x) / ℓ x| ≤ C * lam ^ δ) ∧
      (∀ x ∈ Ioc (0 : ℝ) x₀, f x / ℓ x ≤ C * x ^ (-δ)) := by
  obtain ⟨T, hT, hℓ_pos_T, hpot_zero⟩ := potter_zero_of_sv hℓ_meas hℓ_pos (half_pos hδ)
  have hhalf_ev : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      |(f ((1 / 2) * x) - f x) / ℓ x| ≤ |c * Real.log (1 / 2)| + 1 := by
    filter_upwards [Metric.tendsto_nhds.mp (hdeHaan.tendsto_sub_div (by norm_num : (0 : ℝ) < 1 / 2))
      1 zero_lt_one] with x hx
    rw [Real.dist_eq] at hx
    linarith [abs_sub_abs_le_abs_sub ((f ((1 / 2) * x) - f x) / ℓ x) (c * Real.log (1 / 2))]
  obtain ⟨x₀, hx₀_pos, hx₀_sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (Filter.inter_mem (Ioc_mem_nhdsGT (inv_pos.mpr hT)) hhalf_ev)
  have hx₀_le_T : x₀ ≤ T⁻¹ := (hx₀_sub ⟨hx₀_pos, le_rfl⟩).1.2
  have hℓ_pos_x₀ : ∀ x ∈ Ioc (0 : ℝ) x₀, 0 < ℓ x :=
    fun x hx ↦ hℓ_pos_T x ⟨hx.1, hx.2.trans hx₀_le_T⟩
  let M : ℝ := |c * Real.log (1 / 2)| + 1
  have hM_pos : 0 < M := by positivity
  have hhalf_bd : ∀ x ∈ Ioc (0 : ℝ) x₀, 0 ≤ f ((1 / 2) * x) - f x ∧
      f ((1 / 2) * x) - f x ≤ M * ℓ x := fun x hx ↦ by
    have hℓx : 0 < ℓ x := hℓ_pos_x₀ x hx
    have hsub_nn : 0 ≤ f ((1 / 2) * x) - f x :=
      sub_nonneg.mpr (hf_anti (mul_pos (by norm_num) hx.1) hx.1 (by linarith [hx.1]))
    have hbd : |(f ((1 / 2) * x) - f x) / ℓ x| ≤ M := (hx₀_sub hx).2
    rw [abs_of_nonneg (div_nonneg hsub_nn hℓx.le)] at hbd
    exact ⟨hsub_nn, (div_le_iff₀ hℓx).mp hbd⟩
  obtain ⟨C₁, hC₁_pos, hfx₀_le⟩ := exists_const_div_le_rpow_neg_of_sv hf_nn hℓ_meas hℓ_pos
    hx₀_pos hx₀_le_T hδ hℓ_pos_x₀ hpot_zero
  obtain ⟨hC₀_pos, hdown⟩ :=
    potter_bound_down_of_antitone hf_anti hx₀_le_T hM_pos hδ hℓ_pos_x₀ hpot_zero hhalf_bd
  obtain ⟨hC_up_pos, hup_small⟩ :=
    potter_bound_up_small_of_antitone hf_anti hx₀_le_T hM_pos hδ hℓ_pos_x₀ hpot_zero hhalf_bd
  let C₀ : ℝ := 2 * M * ((2 : ℝ) ^ (δ / 2) / ((2 : ℝ) ^ (δ / 2) - 1))
  let C_up : ℝ := 2 * M * (1 + 1 / (1 - (1 / 2 : ℝ) ^ (δ / 2)))
  let C : ℝ := max C₀ (max (C_up + C₁ * x₀ ^ (-δ)) (C_up * x₀ ^ δ + C₁))
  refine ⟨x₀, hx₀_pos, C, lt_of_lt_of_le hC₀_pos (le_max_left _ _), hℓ_pos_x₀, ?_, ?_, ?_⟩
  · intro x hx lam hlam
    exact (hdown x hx lam hlam).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hlam.1.le _))
  · intro x hx lam hlam
    have hx_pos : 0 < x := hx.1
    have hℓx_pos : 0 < ℓ x := hℓ_pos_x₀ x hx
    have hlam_ge1 : 1 ≤ lam := hlam
    have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam_ge1
    by_cases hlamx : lam * x ≤ x₀
    · refine (hup_small x hx lam hlam hlamx).trans (mul_le_mul_of_nonneg_right ?_
        (Real.rpow_nonneg hlam_pos.le _))
      have hnonneg : 0 ≤ C₁ * x₀ ^ (-δ) := mul_nonneg hC₁_pos.le (Real.rpow_nonneg hx₀_pos.le _)
      exact ((le_add_of_nonneg_right hnonneg).trans (le_max_left _ _)).trans (le_max_right _ _)
    · push Not at hlamx
      have hx₀_div_ge1 : 1 ≤ x₀ / x := (one_le_div hx_pos).mpr hx.2
      have hx₀_div_le : x₀ / x ≤ lam := (div_le_iff₀ hx_pos).mpr hlamx.le
      have hup_x₀ := hup_small x hx (x₀ / x) hx₀_div_ge1 (by rw [div_mul_cancel₀ _ hx_pos.ne'])
      rw [div_mul_cancel₀ _ hx_pos.ne', ← abs_neg, ← neg_div, neg_sub,
        abs_of_nonneg (div_nonneg (sub_nonneg.mpr (hf_anti hx_pos hx₀_pos hx.2)) hℓx_pos.le)]
        at hup_x₀
      have hf_sub_nn : 0 ≤ f x - f (lam * x) :=
        sub_nonneg.mpr (hf_anti hx_pos (mul_pos hlam_pos hx_pos)
          (le_mul_of_one_le_left hx_pos.le hlam_ge1))
      rw [← abs_neg, ← neg_div, neg_sub, abs_of_nonneg (div_nonneg hf_sub_nn hℓx_pos.le)]
      have h_le_fx : (f x - f (lam * x)) / ℓ x ≤ (f x - f x₀) / ℓ x + f x₀ / ℓ x := by
        have hnum : f x - f (lam * x) ≤ (f x - f x₀) + f x₀ := by
          linarith [hf_nn (lam * x) (mul_pos hlam_pos hx_pos)]
        simpa only [add_div] using div_le_div_of_nonneg_right hnum hℓx_pos.le
      have h1 : (x₀ / x) ^ δ ≤ lam ^ δ :=
        Real.rpow_le_rpow (div_pos hx₀_pos hx_pos).le hx₀_div_le hδ.le
      have h2 : x ^ (-δ) ≤ x₀ ^ (-δ) * lam ^ δ := by
        have hmul : x⁻¹ ≤ x₀⁻¹ * lam := by
          rw [inv_eq_one_div, inv_eq_one_div, one_div_mul_eq_div]
          calc 1 / x = (x₀ / x) / x₀ := by field_simp [hx_pos.ne', hx₀_pos.ne']
            _ ≤ lam / x₀ := div_le_div_of_nonneg_right hx₀_div_le hx₀_pos.le
        calc x ^ (-δ) = (x⁻¹) ^ δ := by rw [Real.inv_rpow hx_pos.le, Real.rpow_neg hx_pos.le]
          _ ≤ (x₀⁻¹ * lam) ^ δ := Real.rpow_le_rpow (inv_nonneg.mpr hx_pos.le) hmul hδ.le
          _ = x₀ ^ (-δ) * lam ^ δ := by
              rw [Real.mul_rpow (inv_nonneg.mpr hx₀_pos.le) hlam_pos.le,
                Real.inv_rpow hx₀_pos.le, Real.rpow_neg hx₀_pos.le]
      calc (f x - f (lam * x)) / ℓ x
          ≤ (f x - f x₀) / ℓ x + f x₀ / ℓ x := h_le_fx
        _ ≤ C_up * (x₀ / x) ^ δ + C₁ * x ^ (-δ) := add_le_add hup_x₀ (hfx₀_le x hx)
        _ ≤ C_up * lam ^ δ + C₁ * (x₀ ^ (-δ) * lam ^ δ) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 hC_up_pos.le)
              (mul_le_mul_of_nonneg_left h2 hC₁_pos.le)
        _ = (C_up + C₁ * x₀ ^ (-δ)) * lam ^ δ := by ring
        _ ≤ C * lam ^ δ :=
            mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
              (Real.rpow_nonneg hlam_pos.le _)
  · intro x hx
    have hx_pos : 0 < x := hx.1
    have hℓx_pos : 0 < ℓ x := hℓ_pos_x₀ x hx
    have hup_x₀ := hup_small x hx (x₀ / x) ((one_le_div hx_pos).mpr hx.2)
      (by rw [div_mul_cancel₀ _ hx_pos.ne'])
    rw [div_mul_cancel₀ _ hx_pos.ne', ← abs_neg, ← neg_div, neg_sub,
      abs_of_nonneg (div_nonneg (sub_nonneg.mpr (hf_anti hx_pos hx₀_pos hx.2)) hℓx_pos.le)]
      at hup_x₀
    have hpow_le : (x₀ / x) ^ δ = x₀ ^ δ * x ^ (-δ) := by
      rw [Real.div_rpow hx₀_pos.le hx_pos.le, div_eq_mul_inv, ← Real.rpow_neg hx_pos.le]
    calc f x / ℓ x = (f x - f x₀) / ℓ x + f x₀ / ℓ x := by rw [← add_div, sub_add_cancel]
      _ ≤ C_up * (x₀ / x) ^ δ + C₁ * x ^ (-δ) := add_le_add hup_x₀ (hfx₀_le x hx)
      _ = (C_up * x₀ ^ δ + C₁) * x ^ (-δ) := by rw [hpow_le]; ring
      _ ≤ C * x ^ (-δ) :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
            (Real.rpow_nonneg hx_pos.le _)

/-! ### 4. BGT Theorem 3.9.1 Laplace–Stieltjes Remainder Theorem at $0^+$ -/

private lemma integrableOn_exp_neg_mul_of_sv {f ℓ : ℝ → ℝ} {c : ℝ}
    (hf_anti : AntitoneOn f (Ioi 0)) (hf_nn : ∀ x > 0, 0 ≤ f x)
    (hℓ_meas : Measurable ℓ) (hℓ_sv : IsSlowlyVaryingAtZero ℓ)
    (hdeHaan : IsDeHaanAtZero f ℓ c) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun y ↦ Real.exp (-(t * y)) * f y) (Ioi 0) volume := by
  obtain ⟨x₀, hx₀_pos, C, _, hℓ_pos, _, _, hf_bd⟩ :=
    hdeHaan.exists_potter_bound_of_antitone hf_anti hf_nn hℓ_meas hℓ_sv
      (by norm_num : (0 : ℝ) < 1 / 4)
  let L : ℝ → ℝ := fun u ↦ ℓ u⁻¹
  have hL : IsSlowlyVarying L := isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp hℓ_sv
  obtain ⟨T, hT_pos, _, hL_pot⟩ :=
    hL.exists_potter_bound (hℓ_meas.comp measurable_inv) one_lt_two (by norm_num : (0 : ℝ) < 1 / 4)
  let x₁ : ℝ := min x₀ T⁻¹
  have hx₁_pos : 0 < x₁ := lt_min hx₀_pos (inv_pos.mpr hT_pos)
  have hx₁_le_x₀ : x₁ ≤ x₀ := min_le_left _ _
  have hx₁_inv_ge : T ≤ x₁⁻¹ := (le_inv_comm₀ hx₁_pos hT_pos).mp (min_le_right _ _)
  have hℓx₁_pos : 0 < ℓ x₁ := hℓ_pos x₁ ⟨hx₁_pos, hx₁_le_x₀⟩
  have hf_aem : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))) :=
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioi hf_anti).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ Real.exp (-(t * y)) * f y)
      (volume.restrict (Ioi (0 : ℝ))) :=
    ((continuous_const.mul continuous_id).neg.rexp.aestronglyMeasurable).mul hf_aem
  rw [← Ioc_union_Ioi_eq_Ioi hx₁_pos.le, integrableOn_union]
  refine ⟨?_, ?_⟩
  · let K : ℝ := C * (2 * x₁ ^ (1 / 4 : ℝ) * ℓ x₁)
    have hdom : IntegrableOn (fun y : ℝ ↦ K * y ^ (-(1 / 2 : ℝ))) (Ioc (0 : ℝ) x₁) volume := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      exact ((intervalIntegral.integrableOn_Ioo_rpow_iff hx₁_pos).mpr (by norm_num)).const_mul K
    refine hdom.mono' (hmeas.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hy_pos : 0 < y := hy.1
    have hy_x₀ : y ∈ Ioc (0 : ℝ) x₀ := ⟨hy_pos, hy.2.trans hx₁_le_x₀⟩
    have hp := hL_pot x₁⁻¹ hx₁_inv_ge y⁻¹
      ((le_inv_comm₀ hy_pos hT_pos).mp (hy.2.trans (min_le_right _ _)))
    dsimp only [L] at hp
    rw [inv_inv, inv_inv, show y⁻¹ / x₁⁻¹ = x₁ / y by field_simp [hy_pos.ne', hx₁_pos.ne'],
      max_rpow_eq_of_one_le ((one_le_div hy_pos).mpr hy.2) (by norm_num)] at hp
    have hℓy_le : ℓ y ≤ 2 * (x₁ / y) ^ (1 / 4 : ℝ) * ℓ x₁ := (div_le_iff₀ hℓx₁_pos).mp hp
    have hfy_le : f y ≤ C * y ^ (-(1 / 4 : ℝ)) * ℓ y := (div_le_iff₀ (hℓ_pos y hy_x₀)).mp
      (hf_bd y hy_x₀)
    have hexp_le : Real.exp (-(t * y)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hf_nn y hy_pos)]
    calc Real.exp (-(t * y)) * f y
        ≤ 1 * (C * y ^ (-(1 / 4 : ℝ)) * (2 * (x₁ / y) ^ (1 / 4 : ℝ) * ℓ x₁)) :=
          mul_le_mul hexp_le
            (hfy_le.trans (mul_le_mul_of_nonneg_left hℓy_le (by positivity)))
            (hf_nn y hy_pos) zero_le_one
      _ = K * (y ^ (-(1 / 4 : ℝ)) * y ^ (-(1 / 4 : ℝ))) := by
          dsimp only [K]; rw [Real.div_rpow hx₁_pos.le hy_pos.le,
            Real.rpow_neg hy_pos.le, div_eq_mul_inv]; ring
      _ = K * y ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hy_pos]; norm_num
  · have hdom : IntegrableOn (fun y : ℝ ↦ f x₁ * Real.exp ((-t) * y)) (Ioi x₁) volume :=
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos ht) x₁).const_mul (f x₁)
    refine hdom.mono' (hmeas.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi hx₁_pos.le)
      le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy_pos : 0 < y := hx₁_pos.trans hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hf_nn y hy_pos),
      neg_mul, mul_comm (f x₁)]
    exact mul_le_mul_of_nonneg_left (hf_anti hx₁_pos hy_pos hy.le) (Real.exp_nonneg _)

/-- Global Laplace integrability for nonnegative nonincreasing de Haan functions at $0^+$:
for every $t > 0$, $y \mapsto \mathrm{e}^{-t y} f(y)$ is integrable on $(0, \infty)$. -/
theorem IsDeHaanAtZero.integrableOn_exp_neg_mul {f ℓ : ℝ → ℝ} {c : ℝ}
    (hf_anti : AntitoneOn f (Ioi 0)) (hf_nn : ∀ x > 0, 0 ≤ f x)
    (hℓ_meas : Measurable ℓ) (hdeHaan : IsDeHaanAtZero f ℓ c) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun y ↦ Real.exp (-(t * y)) * f y) (Ioi 0) volume := by
  rcases hdeHaan.isSignedSlowlyVaryingAtZero with hℓ_sv | hℓ_neg_sv
  · exact integrableOn_exp_neg_mul_of_sv hf_anti hf_nn hℓ_meas hℓ_sv hdeHaan ht
  · exact integrableOn_exp_neg_mul_of_sv hf_anti hf_nn hℓ_meas.neg hℓ_neg_sv hdeHaan.neg_aux ht

private lemma tendsto_laplace_sub_div_of_sv {f ℓ : ℝ → ℝ} {c : ℝ}
    (hf_anti : AntitoneOn f (Ioi 0)) (hf_nn : ∀ x > 0, 0 ≤ f x)
    (hℓ_meas : Measurable ℓ) (hℓ_sv : IsSlowlyVaryingAtZero ℓ)
    (hdeHaan : IsDeHaanAtZero f ℓ c) :
    Tendsto
      (fun x : ℝ ↦ ((x⁻¹ * ∫ y in Ioi (0 : ℝ), Real.exp (-(x⁻¹ * y)) * f y) - f x) / ℓ x)
      (𝓝[>] (0 : ℝ)) (𝓝 (-c * Real.eulerMascheroniConstant)) := by
  obtain ⟨x₀, hx₀_pos, C, _, _, hdown, hup, _⟩ :=
    hdeHaan.exists_potter_bound_of_antitone hf_anti hf_nn hℓ_meas hℓ_sv
      (by norm_num : (0 : ℝ) < 1 / 2)
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun x u ↦ Real.exp (-u) * ((f (x * u) - f x) / ℓ x)
  let bound : ℝ → ℝ := fun u ↦
    Real.exp (-u) * (C * u ^ (-(1 / 2 : ℝ)) + C * u ^ (1 / 2 : ℝ))
  have h_bound_int : Integrable bound μ := by
    have h1 : Integrable (fun u : ℝ ↦ Real.exp (-u) * u ^ (-(1 / 2 : ℝ))) μ :=
      (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1 / 2)).congr_fun
        (fun u _ ↦ by norm_num) measurableSet_Ioi
    have h2 : Integrable (fun u : ℝ ↦ Real.exp (-u) * u ^ (1 / 2 : ℝ)) μ :=
      (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 3 / 2)).congr_fun
        (fun u _ ↦ by norm_num) measurableSet_Ioi
    exact ((h1.const_mul C).add (h2.const_mul C)).congr (Eventually.of_forall fun u ↦ by
      dsimp only [Pi.add_apply, bound]; ring)
  have hF_meas : ∀ᶠ x in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F x) μ := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have h_comp : IntegrableOn (fun u ↦ Real.exp (-(x⁻¹ * (x * u))) * f (x * u))
        (Ioi (0 : ℝ)) volume :=
      (integrableOn_Ioi_comp_mul_left_iff (fun y ↦ Real.exp (-(x⁻¹ * y)) * f y) 0 hx).mpr
        (by simpa only [mul_zero] using
          hdeHaan.integrableOn_exp_neg_mul hf_anti hf_nn hℓ_meas (inv_pos.mpr hx))
    have h_f_int : Integrable (fun u ↦ Real.exp (-u) * f (x * u)) μ :=
      h_comp.congr_fun (fun u _ ↦ by
        dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hx.ne', one_mul]) measurableSet_Ioi
    exact ((h_f_int.sub ((integrableOn_exp_neg_Ioi 0).mul_const (f x))).div_const
      (ℓ x)).aestronglyMeasurable.congr
      (Eventually.of_forall fun u ↦ by dsimp only [Pi.sub_apply, F]; ring)
  have hF_bound : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ᵐ u ∂μ, ‖F x u‖ ≤ bound u := by
    filter_upwards [Ioc_mem_nhdsGT hx₀_pos] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    dsimp only [F, bound]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    have hCu1 : 0 ≤ C * u ^ (-(1 / 2 : ℝ)) := by positivity
    have hCu2 : 0 ≤ C * u ^ (1 / 2 : ℝ) := by positivity
    rw [mul_comm x u]
    by_cases hu1 : u ≤ 1
    · exact (hdown x hx u ⟨hu, hu1⟩).trans (le_add_of_nonneg_right hCu2)
    · exact (hup x hx u (le_of_not_ge hu1)).trans (le_add_of_nonneg_left hCu1)
  have hF_lim : ∀ᵐ u ∂μ, Tendsto (fun x ↦ F x u) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.exp (-u) * (c * Real.log u))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    exact tendsto_const_nhds.mul ((hdeHaan.tendsto_sub_div hu).congr fun x ↦ by
      rw [mul_comm x u])
  have h_dct :=
    tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bound h_bound_int hF_lim
  have h_lim_eq : ∫ u, Real.exp (-u) * (c * Real.log u) ∂μ =
      -c * Real.eulerMascheroniConstant := by
    change ∫ u in Ioi (0 : ℝ), Real.exp (-u) * (c * Real.log u) =
      -c * Real.eulerMascheroniConstant
    rw [show (fun u : ℝ ↦ Real.exp (-u) * (c * Real.log u)) =
        fun u ↦ c * (Real.log u * Real.exp (-u)) by ext u; ring,
      integral_const_mul, Real.eulerMascheroniConstant_eq_neg_integral_log]
    ring
  rw [h_lim_eq] at h_dct
  refine h_dct.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hℓ_sv.eventually_ne_zero] with x (hx : 0 < x) _
  change ∫ u in Ioi (0 : ℝ), Real.exp (-u) * ((f (x * u) - f x) / ℓ x) =
    ((x⁻¹ * ∫ y in Ioi (0 : ℝ), Real.exp (-(x⁻¹ * y)) * f y) - f x) / ℓ x
  have h_int_exp := hdeHaan.integrableOn_exp_neg_mul hf_anti hf_nn hℓ_meas (inv_pos.mpr hx)
  have h_cov := integral_comp_mul_left_Ioi (fun y ↦ Real.exp (-(x⁻¹ * y)) * f y) 0 hx
  rw [mul_zero, smul_eq_mul] at h_cov
  have h_lhs1 : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * f (x * u) =
      x⁻¹ * ∫ y in Ioi (0 : ℝ), Real.exp (-(x⁻¹ * y)) * f y := by
    rw [← h_cov]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [← mul_assoc, inv_mul_cancel₀ hx.ne', one_mul]
  have h_comp : Integrable (fun u ↦ Real.exp (-u) * f (x * u)) μ := by
    have hc := (integrableOn_Ioi_comp_mul_left_iff
      (fun y ↦ Real.exp (-(x⁻¹ * y)) * f y) 0 hx).mpr (by simpa only [mul_zero] using h_int_exp)
    exact hc.congr_fun (fun u _ ↦ by
      dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hx.ne', one_mul]) measurableSet_Ioi
  rw [show (fun u : ℝ ↦ Real.exp (-u) * ((f (x * u) - f x) / ℓ x)) =
      fun u ↦ (Real.exp (-u) * f (x * u) - Real.exp (-u) * f x) / ℓ x by ext u; ring,
    integral_div, integral_sub h_comp ((integrableOn_exp_neg_Ioi 0).mul_const (f x)),
    h_lhs1, integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]

/-- **Bingham–Goldie–Teugels Theorem 3.9.1 at $0^+$**: for nonnegative nonincreasing $f$ on
$(0, \infty)$ belonging to de Haan's class at $0^+$ with Borel measurable signed slowly varying
auxiliary function $\ell$ and index $c$,
$$
  \frac{x^{-1} \int_0^\infty \mathrm{e}^{-y / x} f(y)\,\mathrm{d}y - f(x)}{\ell(x)}
  \longrightarrow -c\,\gamma \qquad (x \to 0^+).
$$ -/
theorem IsDeHaanAtZero.tendsto_laplace_sub_div {f ℓ : ℝ → ℝ} {c : ℝ}
    (hf_anti : AntitoneOn f (Ioi 0)) (hf_nn : ∀ x > 0, 0 ≤ f x)
    (hℓ_meas : Measurable ℓ) (hdeHaan : IsDeHaanAtZero f ℓ c) :
    Tendsto
      (fun x : ℝ ↦ ((x⁻¹ * ∫ y in Ioi (0 : ℝ), Real.exp (-(x⁻¹ * y)) * f y) - f x) / ℓ x)
      (𝓝[>] (0 : ℝ)) (𝓝 (-c * Real.eulerMascheroniConstant)) := by
  rcases hdeHaan.isSignedSlowlyVaryingAtZero with hℓ_sv | hℓ_neg_sv
  · exact tendsto_laplace_sub_div_of_sv hf_anti hf_nn hℓ_meas hℓ_sv hdeHaan
  · have h_neg :=
      (tendsto_laplace_sub_div_of_sv hf_anti hf_nn hℓ_meas.neg hℓ_neg_sv hdeHaan.neg_aux).neg
    rw [neg_mul, neg_neg] at h_neg
    exact h_neg.congr fun x ↦ by dsimp only [Pi.neg_apply]; rw [div_neg, neg_neg]

private lemma tendsto_mul_laplace_div_zero_of_sv {f ℓ : ℝ → ℝ} {c : ℝ}
    (hf_anti : AntitoneOn f (Ioi 0)) (hf_nn : ∀ x > 0, 0 ≤ f x)
    (hℓ_meas : Measurable ℓ) (hℓ_sv : IsSlowlyVaryingAtZero ℓ)
    (hdeHaan : IsDeHaanAtZero f ℓ c) :
    Tendsto
      (fun x : ℝ ↦ (x * (x⁻¹ * ∫ y in Ioi (0 : ℝ), Real.exp (-(x⁻¹ * y)) * f y)) / ℓ x)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨x₀, hx₀_pos, C, _, _, _, _, hf_bd⟩ :=
    hdeHaan.exists_potter_bound_of_antitone hf_anti hf_nn hℓ_meas hℓ_sv
      (by norm_num : (0 : ℝ) < 1 / 2)
  have hxf_zero : Tendsto (fun x : ℝ ↦ x * f x / ℓ x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h_half_lim : Tendsto (fun x : ℝ ↦ C * x ^ (1 / 2 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc := (Real.continuousAt_rpow_const 0 (1 / 2 : ℝ) (Or.inr (by norm_num))).tendsto
      rw [Real.zero_rpow (by norm_num)] at hc
      simpa only [mul_zero] using (hc.mono_left nhdsWithin_le_nhds).const_mul C
    refine squeeze_zero_norm' ?_ h_half_lim
    filter_upwards [Ioc_mem_nhdsGT hx₀_pos, hℓ_sv.eventually_pos] with x hx hℓx
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hx.1, abs_of_nonneg (hf_nn x hx.1),
      abs_of_pos hℓx, mul_div_assoc]
    calc x * (f x / ℓ x) ≤ x * (C * x ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hf_bd x hx) hx.1.le
      _ = C * (x * x ^ (-(1 / 2 : ℝ))) := by ring
      _ = C * x ^ (1 / 2 : ℝ) := by
          congr 1; conv_lhs => arg 1; rw [← Real.rpow_one x]
          rw [← Real.rpow_add hx.1]; norm_num
  have h_id_lim : Tendsto (fun x : ℝ ↦ x) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h_comb := (h_id_lim.mul (hdeHaan.tendsto_laplace_sub_div hf_anti hf_nn hℓ_meas)).add
    hxf_zero
  rw [zero_mul, zero_add] at h_comb
  exact h_comb.congr fun x ↦ by ring

/-- Normalized Laplace average $x \cdot (x^{-1} \int_0^\infty \mathrm{e}^{-y/x} f(y)\,\mathrm{d}y)$
is $o(\ell(x))$ as $x \to 0^+$ under the hypotheses of Theorem 3.9.1. -/
theorem IsDeHaanAtZero.tendsto_mul_laplace_div_zero {f ℓ : ℝ → ℝ} {c : ℝ}
    (hf_anti : AntitoneOn f (Ioi 0)) (hf_nn : ∀ x > 0, 0 ≤ f x)
    (hℓ_meas : Measurable ℓ) (hdeHaan : IsDeHaanAtZero f ℓ c) :
    Tendsto
      (fun x : ℝ ↦ (x * (x⁻¹ * ∫ y in Ioi (0 : ℝ), Real.exp (-(x⁻¹ * y)) * f y)) / ℓ x)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rcases hdeHaan.isSignedSlowlyVaryingAtZero with hℓ_sv | hℓ_neg_sv
  · exact tendsto_mul_laplace_div_zero_of_sv hf_anti hf_nn hℓ_meas hℓ_sv hdeHaan
  · have h_neg := (tendsto_mul_laplace_div_zero_of_sv hf_anti hf_nn hℓ_meas.neg hℓ_neg_sv
      hdeHaan.neg_aux).neg
    rw [neg_zero] at h_neg
    exact h_neg.congr fun x ↦ by dsimp only [Pi.neg_apply]; rw [div_neg, neg_neg]

/-- Direct unnormalized Laplace integral corollary:
$(\int_0^\infty \mathrm{e}^{-y/x} f(y)\,\mathrm{d}y) / \ell(x) \to 0$ as $x \to 0^+$. -/
theorem IsDeHaanAtZero.tendsto_laplace_div_zero {f ℓ : ℝ → ℝ} {c : ℝ}
    (hf_anti : AntitoneOn f (Ioi 0)) (hf_nn : ∀ x > 0, 0 ≤ f x)
    (hℓ_meas : Measurable ℓ) (hdeHaan : IsDeHaanAtZero f ℓ c) :
    Tendsto
      (fun x : ℝ ↦ (∫ y in Ioi (0 : ℝ), Real.exp (-(x⁻¹ * y)) * f y) / ℓ x)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine (hdeHaan.tendsto_mul_laplace_div_zero hf_anti hf_nn hℓ_meas).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul]

/-! ### 5. Examples and Counterexamples -/

/-- Positive non-vacuity witness: $f(x) = \max(0, -\log x)$ is nonnegative and nonincreasing on
$(0, \infty)$ and belongs to de Haan's class at $0^+$ with auxiliary function $\ell(x) \equiv 1$
and index $c = -1$. -/
theorem max_zero_neg_log_isDeHaanAtZero :
    AntitoneOn (fun x : ℝ ↦ max 0 (-Real.log x)) (Ioi 0) ∧
      (∀ x > 0, 0 ≤ max 0 (-Real.log x)) ∧
      IsDeHaanAtZero (fun x : ℝ ↦ max 0 (-Real.log x)) (fun _ ↦ 1) (-1) := by
  refine ⟨fun x hx y hy hxy ↦ max_le_max_left 0 (neg_le_neg (Real.log_le_log hx hxy)),
    fun _ _ ↦ le_max_left _ _,
    (isSlowlyVaryingAtZero_const zero_lt_one).isSignedSlowlyVaryingAtZero, fun lam hlam ↦ ?_⟩
  have h_ev : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      (max 0 (-Real.log (lam * x)) - max 0 (-Real.log x)) / 1 = (-1) * Real.log lam := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one (inv_pos.mpr hlam))] with x hx
    have hx0 : 0 < x := hx.1
    have hlx1 : lam * x < 1 := by
      calc lam * x < lam * lam⁻¹ := mul_lt_mul_of_pos_left (hx.2.trans_le (min_le_right _ _)) hlam
        _ = 1 := mul_inv_cancel₀ hlam.ne'
    have h1 : 0 ≤ -Real.log x :=
      neg_nonneg.mpr (Real.log_nonpos hx0.le (hx.2.trans_le (min_le_left _ _)).le)
    have h2 : 0 ≤ -Real.log (lam * x) :=
      neg_nonneg.mpr (Real.log_nonpos (mul_pos hlam hx0).le hlx1.le)
    rw [div_one, max_eq_right h1, max_eq_right h2, Real.log_mul hlam.ne' hx0.ne']
    ring
  exact tendsto_const_nhds.congr' (h_ev.mono fun _ h ↦ h.symm)

/-- Applying `tendsto_laplace_sub_div` to $f(x) = \max(0, -\log x)$ evaluates the remainder limit
at $0^+$ to Euler–Mascheroni's constant $\gamma$. -/
theorem tendsto_laplace_max_zero_neg_log :
    Tendsto
      (fun x : ℝ ↦
        (x⁻¹ * ∫ y in Ioi (0 : ℝ), Real.exp (-(x⁻¹ * y)) * max 0 (-Real.log y)) -
          max 0 (-Real.log x))
      (𝓝[>] (0 : ℝ)) (𝓝 Real.eulerMascheroniConstant) := by
  obtain ⟨hanti, hnn, hdh⟩ := max_zero_neg_log_isDeHaanAtZero
  simpa only [div_one, neg_neg, one_mul] using
    hdh.tendsto_laplace_sub_div hanti hnn measurable_const

private lemma floor_dyadic_step_eval {k : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (⌊max 0 (-Real.log ((2 : ℝ) ^ (-(k : ℝ) - r)) / Real.log 2)⌋ : ℝ) = k := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hev : -Real.log ((2 : ℝ) ^ (-(k : ℝ) - r)) / Real.log 2 = (k : ℝ) + r := by
    rw [Real.log_rpow two_pos]; field_simp [hlog2.ne']; ring
  rw [hev, max_eq_right (by positivity)]
  have hfl : ⌊(k : ℝ) + r⌋ = (k : ℤ) := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  rw [hfl]; norm_cast

/-- Sharpness witness: the dyadic staircase
$g(x) = \lfloor \max(0, -\log x / \log 2) \rfloor$ is nonnegative and nonincreasing on
$(0, \infty)$, yet belongs to de Haan's class with auxiliary function $\ell \equiv 1$ for no
index $c \in \mathbb{R}$. -/
theorem not_isDeHaanAtZero_floor_log_div :
    AntitoneOn (fun x : ℝ ↦ (⌊max 0 (-Real.log x / Real.log 2)⌋ : ℝ)) (Ioi 0) ∧
      (∀ x > 0, 0 ≤ (⌊max 0 (-Real.log x / Real.log 2)⌋ : ℝ)) ∧
      ¬ ∃ c : ℝ, IsDeHaanAtZero
        (fun x : ℝ ↦ (⌊max 0 (-Real.log x / Real.log 2)⌋ : ℝ)) (fun _ ↦ 1) c := by
  refine ⟨fun x hx y hy hxy ↦ Int.cast_le.mpr (Int.floor_mono (max_le_max_left 0
      (div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log hx hxy))
        (Real.log_pos one_lt_two).le))),
    fun _ _ ↦ Int.cast_nonneg (Int.floor_nonneg.mpr (le_max_left _ _)), ?_⟩
  rintro ⟨c, hdh⟩
  have hlim := hdh.tendsto_sub_div (Real.sqrt_pos.mpr zero_lt_two)
  have h_zero : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℝ))) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).congr fun k ↦ by
      dsimp only [Function.comp_apply]
      rw [← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
  have hseq : ∀ r : ℝ, 0 ≤ r →
      Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℝ) - r)) atTop (𝓝[>] (0 : ℝ)) := fun r hr ↦
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_zero
        (fun k ↦ (Real.rpow_pos_of_pos two_pos _).le)
        (fun k ↦ Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)),
      Eventually.of_forall fun k ↦ Real.rpow_pos_of_pos two_pos _⟩
  have hsqrt_mul : ∀ k : ℕ, ∀ r : ℝ,
      Real.sqrt 2 * (2 : ℝ) ^ (-(k : ℝ) - r) = (2 : ℝ) ^ (-(k : ℝ) - (r - 1 / 2)) := fun k r ↦ by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add two_pos]; congr 1; ring
  have h1 : Tendsto (fun _ : ℕ ↦ (-1 : ℝ)) atTop (𝓝 (c * Real.log (Real.sqrt 2))) :=
    (hlim.comp (hseq 1 zero_le_one)).congr fun k ↦ by
      dsimp only [Function.comp_apply]
      rw [hsqrt_mul k 1, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        floor_dyadic_step_eval (by norm_num) (by norm_num)]
      have hev1 : (⌊max 0 (-Real.log ((2 : ℝ) ^ (-(k : ℝ) - 1)) / Real.log 2)⌋ : ℝ) =
          (k : ℝ) + 1 := by
        have hfl := floor_dyadic_step_eval (k := k + 1) (r := 0) le_rfl zero_lt_one
        have harg : -((k + 1 : ℕ) : ℝ) - 0 = -(k : ℝ) - 1 := by push_cast; ring
        rw [harg] at hfl; push_cast at hfl; exact hfl
      rw [hev1, div_one]; ring
  have h2 : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 (c * Real.log (Real.sqrt 2))) :=
    (hlim.comp (hseq (3 / 4) (by norm_num))).congr fun k ↦ by
      dsimp only [Function.comp_apply]
      rw [hsqrt_mul k (3 / 4), show (3 / 4 : ℝ) - 1 / 2 = 1 / 4 by norm_num,
        floor_dyadic_step_eval (by norm_num) (by norm_num),
        floor_dyadic_step_eval (by norm_num) (by norm_num), sub_self, zero_div]
  have hc1 : (-1 : ℝ) = c * Real.log (Real.sqrt 2) := tendsto_nhds_unique tendsto_const_nhds h1
  have hc2 : (0 : ℝ) = c * Real.log (Real.sqrt 2) := tendsto_nhds_unique tendsto_const_nhds h2
  linarith

end Asymptotics
