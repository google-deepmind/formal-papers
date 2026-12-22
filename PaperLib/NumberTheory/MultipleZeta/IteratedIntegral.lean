module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Straight-Line Iterated Path Integrals, Logarithmic Kernels, and Canonical One-Forms

Straight-line iterated path integrals (`MultipleZeta.pathIntStep`, `MultipleZeta.iteratedIntegral`),
linearity and series-interchange rules, exact integration of monomials and logarithmic-power
kernels, path reversal symmetry, and canonical complex $1$-forms (`MultipleZeta.invForm`,
`MultipleZeta.oneSubForm`, `MultipleZeta.mplBlockForms`, `MultipleZeta.singleMplForms`).

## Main declarations

- `MultipleZeta.pathIntStep`, `MultipleZeta.iteratedIntegral`: straight-line single-step and
  arbitrary-depth iterated path integrals over $\mathbb{C}$
- `MultipleZeta.iteratedIntegral_real_concat`, `MultipleZeta.iteratedIntegral_scale`,
  `MultipleZeta.iteratedIntegral_congr`: real-interval recurrence, scaling invariance, and segment
  congruence
- `MultipleZeta.FoldlStepIntegrableOn`, `MultipleZeta.foldl_pathIntStep_add`,
  `MultipleZeta.foldl_pathIntStep_const_mul`, `MultipleZeta.foldl_pathIntStep_linear`,
  `MultipleZeta.foldl_pathIntStep_sum`, `MultipleZeta.pathIntStep_tsum_left`: stepwise
  integrability, seed linearity, and series interchange for `pathIntStep`
- `MultipleZeta.pathIntStep_zero_pow`, `MultipleZeta.pathIntStep_zero_inv_mul_pow`,
  `MultipleZeta.foldl_pathIntStep_inv_pow`, `MultipleZeta.pathIntStep_zero_oneSubForm_pow`,
  `MultipleZeta.integral_neg_log_pow_div_factorial_mul_pow`,
  `MultipleZeta.iterated_inv_neg_log_pow_mul_pow`: exact evaluations of monomial, geometric, and
  logarithmic-power kernels
- `MultipleZeta.iteratedIntegral_reverse`: path reversal symmetry along closed segments
- `MultipleZeta.invForm`, `MultipleZeta.oneSubForm`, `MultipleZeta.mplBlockForms`,
  `MultipleZeta.singleMplForms`, `MultipleZeta.singleMplForms_cons`: canonical complex $1$-forms
  and block-concatenation words for polylogarithmic iterated integrals
- `MultipleZeta.iteratedIntegral_zero_one_pair_const`,
  `MultipleZeta.iteratedIntegral_zero_oneHalf_oneSubForm`: concrete evaluations of iterated path
  integrals

## References

* Ce Xu, Jianqiang Zhao, *Explicit Relations of Some Variants of Convoluted Multiple Zeta
  Values*, arXiv:2103.01377 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MultipleZeta

open Filter Finset MeasureTheory Set
open scoped Topology

section BasicAPI

/-- Single straight-line path integration step from $a$ to $z$ integrating the seed $g$ against the
$1$-form $f(t)\,dt$. -/
noncomputable def pathIntStep (a : ℂ) (f g : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..1, g (a + (u : ℂ) * (z - a)) * f (a + (u : ℂ) * (z - a)) * (z - a)

/-- Explicit definition of `MultipleZeta.pathIntStep`. -/
theorem pathIntStep_def (a : ℂ) (f g : ℂ → ℂ) (z : ℂ) :
    pathIntStep a f g z =
      ∫ u in (0 : ℝ)..1, g (a + (u : ℂ) * (z - a)) * f (a + (u : ℂ) * (z - a)) * (z - a) := rfl

@[simp, grind =] theorem pathIntStep_self (a : ℂ) (f g : ℂ → ℂ) :
    pathIntStep a f g a = 0 := by simp [pathIntStep_def]

@[simp, grind =] theorem pathIntStep_zero_left (a : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    pathIntStep a f (fun _ ↦ 0) z = 0 := by simp [pathIntStep_def]

@[simp, grind =] theorem pathIntStep_zero_right (a : ℂ) (g : ℂ → ℂ) (z : ℂ) :
    pathIntStep a (fun _ ↦ 0) g z = 0 := by simp [pathIntStep_def]

/-- Straight-line iterated path integral $\int_a^b f_p(t)\,dt \cdots f_1(t)\,dt$ of a list of
complex $1$-forms `fs = [f_p, ..., f_1]` from $a$ to $b$, with $f_p$ innermost and $f_1$
outermost. -/
noncomputable def iteratedIntegral (a b : ℂ) (fs : List (ℂ → ℂ)) : ℂ :=
  (fs.foldl (fun g f ↦ pathIntStep a f g) (fun _ ↦ 1)) b

/-- Explicit definition of `MultipleZeta.iteratedIntegral`. -/
theorem iteratedIntegral_def (a b : ℂ) (fs : List (ℂ → ℂ)) :
    iteratedIntegral a b fs = (fs.foldl (fun g f ↦ pathIntStep a f g) (fun _ ↦ 1)) b := rfl

@[simp, grind =] theorem iteratedIntegral_nil (a b : ℂ) :
    iteratedIntegral a b [] = 1 := rfl

@[simp, grind =] theorem iteratedIntegral_singleton (a b : ℂ) (f : ℂ → ℂ) :
    iteratedIntegral a b [f] = ∫ u in (0 : ℝ)..1, f (a + (u : ℂ) * (b - a)) * (b - a) := by
  simp [iteratedIntegral_def, pathIntStep_def]

@[simp, grind =] theorem iteratedIntegral_concat (a b : ℂ) (fs : List (ℂ → ℂ)) (f : ℂ → ℂ) :
    iteratedIntegral a b (fs ++ [f]) = pathIntStep a f (fun z ↦ iteratedIntegral a z fs) b := by
  simp [iteratedIntegral_def]

/-- For a nonempty list of $1$-forms, the straight-line iterated integral from $a$ to $a$ is $0$. -/
theorem iteratedIntegral_self_eq_zero (a : ℂ) {fs : List (ℂ → ℂ)} (hfs : fs ≠ []) :
    iteratedIntegral a a fs = 0 := by
  obtain ⟨f, fs', hrev⟩ := List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hfs)
  have heq : fs = fs'.reverse ++ [f] := by simpa using congrArg List.reverse hrev
  rw [heq, iteratedIntegral_concat, pathIntStep_self]

/-- On real endpoints $a, b \in \mathbb{R}$, `pathIntStep` agrees with the real interval integral
from $a$ to $b$. -/
theorem pathIntStep_ofReal (a : ℝ) (f g : ℂ → ℂ) (b : ℝ) :
    pathIntStep (a : ℂ) f g (b : ℂ) = ∫ t in a..b, g (t : ℂ) * f (t : ℂ) := by
  rw [pathIntStep_def]
  have heq : (fun u : ℝ ↦ g ((a : ℂ) + (u : ℂ) * ((b : ℂ) - (a : ℂ))) *
        f ((a : ℂ) + (u : ℂ) * ((b : ℂ) - (a : ℂ))) * ((b : ℂ) - (a : ℂ))) =
      fun u : ℝ ↦ (b - a) • (g (((a + (b - a) * u : ℝ) : ℂ)) *
        f (((a + (b - a) * u : ℝ) : ℂ))) := by
    ext u; rw [Complex.real_smul]
    have harg : (a : ℂ) + (u : ℂ) * ((b : ℂ) - (a : ℂ)) = ((a + (b - a) * u : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg]; push_cast; ring
  rw [heq, intervalIntegral.integral_smul,
    intervalIntegral.smul_integral_comp_add_mul (f := fun t : ℝ ↦ g (t : ℂ) * f (t : ℂ)) (b - a) a]
  simp [add_sub_cancel]

/-- Real-interval recurrence for `iteratedIntegral`: for $a, b \in \mathbb{R}$, appending an
outermost $1$-form $f$ integrates `t ↦ iteratedIntegral a t fs * f t` over $a..b$. -/
theorem iteratedIntegral_real_concat (a b : ℝ) (fs : List (ℂ → ℂ)) (f : ℂ → ℂ) :
    iteratedIntegral (a : ℂ) (b : ℂ) (fs ++ [f]) =
      ∫ t in a..b, iteratedIntegral (a : ℂ) (t : ℂ) fs * f (t : ℂ) := by
  rw [iteratedIntegral_concat, pathIntStep_ofReal]

private lemma foldl_pathIntStep_scale (x : ℂ) (fs : List (ℂ → ℂ)) (g : ℂ → ℂ) (w : ℂ) :
    (fs.foldl (fun h f ↦ pathIntStep 0 f h) g) (x * w) =
      ((fs.map fun f t ↦ x * f (x * t)).foldl (fun h f ↦ pathIntStep 0 f h)
        (fun t ↦ g (x * t))) w := by
  induction fs generalizing g w with
  | nil => rfl
  | cons f rest ih =>
    simp only [List.foldl_cons, List.map_cons]
    refine (ih (pathIntStep 0 f g) w).trans
      (congrFun (congrArg (fun h₀ ↦ (rest.map fun f t ↦ x * f (x * t)).foldl
        (fun h f ↦ pathIntStep 0 f h) h₀) ?_) w)
    ext v; simp only [pathIntStep_def, sub_zero, zero_add]
    exact intervalIntegral.integral_congr fun u _ ↦ by
      rw [show (u : ℂ) * (x * v) = x * ((u : ℂ) * v) by ring]; ring

/-- Scaling invariance of straight-line iterated integrals from $0$ to $x$:
$\int_0^x f_p(t)\,dt \cdots f_1(t)\,dt = \int_0^1 (x\,f_p(xt)\,dt) \cdots (x\,f_1(xt)\,dt)$. -/
theorem iteratedIntegral_scale (x : ℂ) (fs : List (ℂ → ℂ)) :
    iteratedIntegral 0 x fs = iteratedIntegral 0 1 (fs.map fun f t ↦ x * f (x * t)) := by
  simpa only [iteratedIntegral_def, mul_one] using foldl_pathIntStep_scale x fs (fun _ ↦ 1) 1

private lemma pathIntStep_congr_segment {a b : ℂ} {f₁ f₂ g₁ g₂ : ℂ → ℂ}
    (hf : ∀ u ∈ Set.Ioo (0 : ℝ) 1, f₁ (a + (u : ℂ) * (b - a)) = f₂ (a + (u : ℂ) * (b - a)))
    (hg : ∀ u ∈ Set.Ioo (0 : ℝ) 1, g₁ (a + (u : ℂ) * (b - a)) = g₂ (a + (u : ℂ) * (b - a))) :
    pathIntStep a f₁ g₁ b = pathIntStep a f₂ g₂ b := by
  rw [pathIntStep_def, pathIntStep_def, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by rw [hf u hu, hg u hu]

private lemma foldl_pathIntStep_congr {a b : ℂ} {fs₁ fs₂ : List (ℂ → ℂ)} {g₁ g₂ : ℂ → ℂ}
    (hlen : fs₁.length = fs₂.length)
    (hfs : ∀ (i : ℕ) (hi₁ : i < fs₁.length) (hi₂ : i < fs₂.length),
      ∀ u ∈ Set.Ioo (0 : ℝ) 1, fs₁[i] (a + (u : ℂ) * (b - a)) = fs₂[i] (a + (u : ℂ) * (b - a)))
    (hg : ∀ v ∈ Set.Icc (0 : ℝ) 1, g₁ (a + (v : ℂ) * (b - a)) = g₂ (a + (v : ℂ) * (b - a))) :
    ∀ v ∈ Set.Icc (0 : ℝ) 1,
      (fs₁.foldl (fun h f ↦ pathIntStep a f h) g₁) (a + (v : ℂ) * (b - a)) =
        (fs₂.foldl (fun h f ↦ pathIntStep a f h) g₂) (a + (v : ℂ) * (b - a)) := by
  induction fs₁ generalizing fs₂ g₁ g₂ with
  | nil =>
    cases fs₂ with
    | nil => exact hg
    | cons _ _ => simp at hlen
  | cons f₁ rest₁ ih =>
    cases fs₂ with
    | nil => simp at hlen
    | cons f₂ rest₂ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.foldl_cons]
      refine ih hlen (fun i hi₁ hi₂ u hu ↦
        hfs (i + 1) (Nat.succ_lt_succ hi₁) (Nat.succ_lt_succ hi₂) u hu) (fun w hw ↦ ?_)
      by_cases hw0 : w = 0
      · subst hw0; simp
      · have hw_pos : 0 < w := lt_of_le_of_ne hw.1 (Ne.symm hw0)
        refine pathIntStep_congr_segment (fun u hu ↦ ?_) (fun u hu ↦ ?_)
        · rw [show a + (u : ℂ) * (a + (w : ℂ) * (b - a) - a) =
            a + (((u * w : ℝ) : ℂ)) * (b - a) by push_cast; ring]
          exact hfs 0 (Nat.succ_pos _) (Nat.succ_pos _) (u * w)
            ⟨mul_pos hu.1 hw_pos, (mul_le_of_le_one_right hu.1.le hw.2).trans_lt hu.2⟩
        · rw [show a + (u : ℂ) * (a + (w : ℂ) * (b - a) - a) =
            a + (((u * w : ℝ) : ℂ)) * (b - a) by push_cast; ring]
          exact hg (u * w)
            ⟨mul_nonneg hu.1.le hw.1, (mul_le_of_le_one_right hu.1.le hw.2).trans hu.2.le⟩

/-- Segment congruence for `iteratedIntegral`: if two lists of $1$-forms of equal length agree at
every interior point $a + u(b - a)$ ($u \in (0, 1)$), their iterated integrals from $a$ to $b$
coincide. -/
theorem iteratedIntegral_congr {a b : ℂ} {fs₁ fs₂ : List (ℂ → ℂ)}
    (hlen : fs₁.length = fs₂.length)
    (hfs : ∀ (i : ℕ) (hi₁ : i < fs₁.length) (hi₂ : i < fs₂.length),
      ∀ u ∈ Set.Ioo (0 : ℝ) 1, fs₁[i] (a + (u : ℂ) * (b - a)) = fs₂[i] (a + (u : ℂ) * (b - a))) :
    iteratedIntegral a b fs₁ = iteratedIntegral a b fs₂ := by
  simpa only [Complex.ofReal_one, one_mul, add_sub_cancel, iteratedIntegral_def] using
    foldl_pathIntStep_congr (g₁ := fun _ ↦ 1) (g₂ := fun _ ↦ 1) hlen hfs (fun _ _ ↦ rfl) 1
      ⟨zero_le_one, le_rfl⟩

end BasicAPI

section LinearityAndSeries

/-- Left scalar linearity of `pathIntStep` in the seed $g$. -/
theorem pathIntStep_const_mul_left (a c : ℂ) (f g : ℂ → ℂ) (z : ℂ) :
    pathIntStep a f (fun t ↦ c * g t) z = c * pathIntStep a f g z := by
  simp only [pathIntStep_def, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun u _ ↦ by ring

/-- Right scalar linearity of `pathIntStep` in the $1$-form $f$. -/
theorem pathIntStep_const_mul_right (a c : ℂ) (f g : ℂ → ℂ) (z : ℂ) :
    pathIntStep a (fun t ↦ c * f t) g z = c * pathIntStep a f g z := by
  simp only [pathIntStep_def, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun u _ ↦ by ring

/-- Left additivity of `pathIntStep` in the seed $g$ under interval integrability. -/
theorem pathIntStep_add_left (a : ℂ) (f g₁ g₂ : ℂ → ℂ) (z : ℂ)
    (hg₁ : IntervalIntegrable
      (fun u : ℝ ↦ g₁ (a + (u : ℂ) * (z - a)) * f (a + (u : ℂ) * (z - a)) * (z - a)) volume 0 1)
    (hg₂ : IntervalIntegrable
      (fun u : ℝ ↦ g₂ (a + (u : ℂ) * (z - a)) * f (a + (u : ℂ) * (z - a)) * (z - a)) volume 0 1) :
    pathIntStep a f (fun t ↦ g₁ t + g₂ t) z = pathIntStep a f g₁ z + pathIntStep a f g₂ z := by
  simp only [pathIntStep_def, ← intervalIntegral.integral_add hg₁ hg₂]
  exact intervalIntegral.integral_congr fun u _ ↦ by ring

/-- Right additivity of `pathIntStep` in the $1$-form $f$ under interval integrability. -/
theorem pathIntStep_add_right (a : ℂ) (f₁ f₂ g : ℂ → ℂ) (z : ℂ)
    (hf₁ : IntervalIntegrable
      (fun u : ℝ ↦ g (a + (u : ℂ) * (z - a)) * f₁ (a + (u : ℂ) * (z - a)) * (z - a)) volume 0 1)
    (hf₂ : IntervalIntegrable
      (fun u : ℝ ↦ g (a + (u : ℂ) * (z - a)) * f₂ (a + (u : ℂ) * (z - a)) * (z - a)) volume 0 1) :
    pathIntStep a (fun t ↦ f₁ t + f₂ t) g z = pathIntStep a f₁ g z + pathIntStep a f₂ g z := by
  simp only [pathIntStep_def, ← intervalIntegral.integral_add hf₁ hf₂]
  exact intervalIntegral.integral_congr fun u _ ↦ by ring

/-- Left subtractivity of `pathIntStep` in the seed $g$ under interval integrability. -/
theorem pathIntStep_sub_left (a : ℂ) (f g₁ g₂ : ℂ → ℂ) (z : ℂ)
    (hg₁ : IntervalIntegrable
      (fun u : ℝ ↦ g₁ (a + (u : ℂ) * (z - a)) * f (a + (u : ℂ) * (z - a)) * (z - a)) volume 0 1)
    (hg₂ : IntervalIntegrable
      (fun u : ℝ ↦ g₂ (a + (u : ℂ) * (z - a)) * f (a + (u : ℂ) * (z - a)) * (z - a)) volume 0 1) :
    pathIntStep a f (fun t ↦ g₁ t - g₂ t) z = pathIntStep a f g₁ z - pathIntStep a f g₂ z := by
  simp only [pathIntStep_def, ← intervalIntegral.integral_sub hg₁ hg₂]
  exact intervalIntegral.integral_congr fun u _ ↦ by ring

/-- Right subtractivity of `pathIntStep` in the $1$-form $f$ under interval integrability. -/
theorem pathIntStep_sub_right (a : ℂ) (f₁ f₂ g : ℂ → ℂ) (z : ℂ)
    (hf₁ : IntervalIntegrable
      (fun u : ℝ ↦ g (a + (u : ℂ) * (z - a)) * f₁ (a + (u : ℂ) * (z - a)) * (z - a)) volume 0 1)
    (hf₂ : IntervalIntegrable
      (fun u : ℝ ↦ g (a + (u : ℂ) * (z - a)) * f₂ (a + (u : ℂ) * (z - a)) * (z - a)) volume 0 1) :
    pathIntStep a (fun t ↦ f₁ t - f₂ t) g z = pathIntStep a f₁ g z - pathIntStep a f₂ g z := by
  simp only [pathIntStep_def, ← intervalIntegral.integral_sub hf₁ hf₂]
  exact intervalIntegral.integral_congr fun u _ ↦ by ring

/-- Left finite-sum linearity of `pathIntStep` in the seed $g$. -/
theorem pathIntStep_sum_left {ι : Type*} (s : Finset ι) (a : ℂ) (f : ℂ → ℂ) (g : ι → ℂ → ℂ)
    (z : ℂ) (hg : ∀ i ∈ s, IntervalIntegrable
      (fun u : ℝ ↦ g i (a + (u : ℂ) * (z - a)) * f (a + (u : ℂ) * (z - a)) * (z - a))
      volume 0 1) :
    pathIntStep a f (fun t ↦ ∑ i ∈ s, g i t) z = ∑ i ∈ s, pathIntStep a f (g i) z := by
  simp only [pathIntStep_def, ← intervalIntegral.integral_finsetSum hg]
  exact intervalIntegral.integral_congr fun u _ ↦ by simp [sum_mul]

/-- Right finite-sum linearity of `pathIntStep` in the $1$-form $f$. -/
theorem pathIntStep_sum_right {ι : Type*} (s : Finset ι) (a : ℂ) (f : ι → ℂ → ℂ) (g : ℂ → ℂ)
    (z : ℂ) (hf : ∀ i ∈ s, IntervalIntegrable
      (fun u : ℝ ↦ g (a + (u : ℂ) * (z - a)) * f i (a + (u : ℂ) * (z - a)) * (z - a))
      volume 0 1) :
    pathIntStep a (fun t ↦ ∑ i ∈ s, f i t) g z = ∑ i ∈ s, pathIntStep a (f i) g z := by
  simp only [pathIntStep_def, ← intervalIntegral.integral_finsetSum hf]
  exact intervalIntegral.integral_congr fun u _ ↦ by simp [mul_sum, sum_mul]

/-- Scalar multiplication commutes unconditionally with `List.foldl` of `pathIntStep` in the seed
function $g$. -/
theorem foldl_pathIntStep_const_mul (a c : ℂ) (fs : List (ℂ → ℂ)) (g : ℂ → ℂ) (b : ℂ) :
    (fs.foldl (fun h f ↦ pathIntStep a f h) (fun t ↦ c * g t)) b =
      c * (fs.foldl (fun h f ↦ pathIntStep a f h) g) b := by
  induction fs generalizing g b with
  | nil => rfl
  | cons f rest ih =>
    simp only [List.foldl_cons]
    rw [show pathIntStep a f (fun t ↦ c * g t) = fun z ↦ c * pathIntStep a f g z from
      funext fun z ↦ pathIntStep_const_mul_left a c f g z, ih]

private lemma segment_trans {a b z : ℂ} (hz : z ∈ segment ℝ a b)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    a + (u : ℂ) * (z - a) ∈ segment ℝ a b := by
  rw [segment_eq_image'] at hz ⊢
  rcases hz with ⟨v, hv, rfl⟩
  refine ⟨u * v, ⟨mul_nonneg hu.1 hv.1, (mul_le_of_le_one_right hu.1 hv.2).trans hu.2⟩, ?_⟩
  simp only [Complex.real_smul]; push_cast; ring

/-- Stepwise integrability along `segment ℝ a b`: at each step $i$ of `fs`, the partial fold
integrated against `fs[i]` is interval-integrable from $a$ to every
$z \in \mathrm{segment}\,\mathbb{R}\,a\,b$. -/
def FoldlStepIntegrableOn (a b : ℂ) (fs : List (ℂ → ℂ)) (g : ℂ → ℂ) : Prop :=
  ∀ (i : ℕ) (hi : i < fs.length), ∀ z ∈ segment ℝ a b,
    IntervalIntegrable (fun u : ℝ ↦
      ((fs.take i).foldl (fun h f ↦ pathIntStep a f h) g) (a + (u : ℂ) * (z - a)) *
        fs[i] (a + (u : ℂ) * (z - a)) * (z - a)) volume 0 1

/-- Explicit definition of `MultipleZeta.FoldlStepIntegrableOn`. -/
theorem foldlStepIntegrableOn_def (a b : ℂ) (fs : List (ℂ → ℂ)) (g : ℂ → ℂ) :
    FoldlStepIntegrableOn a b fs g ↔
      ∀ (i : ℕ) (hi : i < fs.length), ∀ z ∈ segment ℝ a b,
        IntervalIntegrable (fun u : ℝ ↦
          ((fs.take i).foldl (fun h f ↦ pathIntStep a f h) g) (a + (u : ℂ) * (z - a)) *
            fs[i] (a + (u : ℂ) * (z - a)) * (z - a)) volume 0 1 := Iff.rfl

@[simp] theorem foldlStepIntegrableOn_nil (a b : ℂ) (g : ℂ → ℂ) :
    FoldlStepIntegrableOn a b [] g := fun _ hi ↦ (Nat.not_lt_zero _ hi).elim

/-- Scalar multiplication preserves `FoldlStepIntegrableOn`. -/
theorem foldlStepIntegrableOn_const_mul {a b : ℂ} (c : ℂ) {fs : List (ℂ → ℂ)} {g : ℂ → ℂ}
    (hg : FoldlStepIntegrableOn a b fs g) :
    FoldlStepIntegrableOn a b fs (fun t ↦ c * g t) := fun i hi z hz ↦ by
  refine ((hg i hi z hz).const_mul c).congr fun u _ ↦ ?_
  rw [foldl_pathIntStep_const_mul]; ring

/-- The identically zero seed satisfies `FoldlStepIntegrableOn` unconditionally. -/
theorem foldlStepIntegrableOn_zero (a b : ℂ) (fs : List (ℂ → ℂ)) :
    FoldlStepIntegrableOn a b fs (fun _ ↦ 0) := by
  simpa only [zero_mul] using foldlStepIntegrableOn_const_mul 0 (g := fun _ ↦ 0)
    fun i _ z _ ↦ by
      have h0 : ∀ t, ((fs.take i).foldl (fun h f ↦ pathIntStep a f h) (fun _ ↦ 0)) t = 0 :=
        fun t ↦ by simpa using foldl_pathIntStep_const_mul a 0 (fs.take i) (fun _ ↦ 0) t
      simp [h0]

private lemma continuousOn_pathIntStep_of_continuousOn {a b : ℂ} {f g : ℂ → ℂ}
    (hf : ContinuousOn f (segment ℝ a b)) (hg : ContinuousOn g (segment ℝ a b)) :
    ContinuousOn (pathIntStep a f g) (segment ℝ a b) := by
  have hseg_compact : IsCompact (segment ℝ a b) :=
    segment_eq_image' ℝ a b ▸ isCompact_Icc.image (by fun_prop)
  obtain ⟨Cf, hCf⟩ := hseg_compact.exists_bound_of_continuousOn hf
  obtain ⟨Cg, hCg⟩ := hseg_compact.exists_bound_of_continuousOn hg
  intro z₀ hz₀
  refine intervalIntegral.continuousWithinAt_of_dominated_interval
    (F := fun z (u : ℝ) ↦ g (a + (u : ℂ) * (z - a)) * f (a + (u : ℂ) * (z - a)) * (z - a))
    (bound := fun _ ↦ |Cg| * |Cf| * ‖b - a‖ + 1) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have hcont : ContinuousOn
        (fun u : ℝ ↦ g (a + (u : ℂ) * (z - a)) * f (a + (u : ℂ) * (z - a)) * (z - a))
        (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      exact ((hg.comp (by fun_prop) fun u hu ↦ segment_trans hz hu).mul
        (hf.comp (by fun_prop) fun u hu ↦ segment_trans hz hu)).mul continuousOn_const
    exact (hcont.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [self_mem_nhdsWithin] with z hz
    refine Eventually.of_forall fun u hu ↦ ?_
    have hu_cc : u ∈ Set.Icc (0 : ℝ) 1 :=
      Set.uIcc_of_le (zero_le_one' ℝ) ▸ Set.uIoc_subset_uIcc hu
    have hpt := segment_trans hz hu_cc
    have hza : ‖z - a‖ ≤ ‖b - a‖ := by
      rw [segment_eq_image'] at hz; rcases hz with ⟨v, hv, rfl⟩
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hv.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hv.2
    calc ‖g (a + (u : ℂ) * (z - a)) * f (a + (u : ℂ) * (z - a)) * (z - a)‖
        = ‖g (a + (u : ℂ) * (z - a))‖ * ‖f (a + (u : ℂ) * (z - a))‖ * ‖z - a‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ |Cg| * |Cf| * ‖b - a‖ :=
          mul_le_mul (mul_le_mul ((hCg _ hpt).trans (le_abs_self Cg))
            ((hCf _ hpt).trans (le_abs_self Cf)) (norm_nonneg _) (abs_nonneg Cg))
            hza (norm_nonneg _) (mul_nonneg (abs_nonneg Cg) (abs_nonneg Cf))
      _ ≤ |Cg| * |Cf| * ‖b - a‖ + 1 := by linarith
  · refine Eventually.of_forall fun u hu ↦ ?_
    have hu_cc : u ∈ Set.Icc (0 : ℝ) 1 :=
      Set.uIcc_of_le (zero_le_one' ℝ) ▸ Set.uIoc_subset_uIcc hu
    exact (((hg.comp (by fun_prop) fun z hz ↦ segment_trans hz hu_cc).mul
      (hf.comp (by fun_prop) fun z hz ↦ segment_trans hz hu_cc)).mul
      (continuous_id.sub continuous_const).continuousOn) z₀ hz₀

private lemma continuousOn_foldl_pathIntStep {a b : ℂ} {fs : List (ℂ → ℂ)} {g : ℂ → ℂ}
    (hfs : ∀ f ∈ fs, ContinuousOn f (segment ℝ a b)) (hg : ContinuousOn g (segment ℝ a b)) :
    ContinuousOn (fs.foldl (fun h f ↦ pathIntStep a f h) g) (segment ℝ a b) := by
  induction fs generalizing g with
  | nil => exact hg
  | cons f rest ih =>
    exact ih (fun f' hf' ↦ hfs f' (List.mem_cons_of_mem f hf'))
      (continuousOn_pathIntStep_of_continuousOn (hfs f List.mem_cons_self) hg)

/-- If every $1$-form in `fs` and the seed $g$ are continuous on `segment ℝ a b`, then
`FoldlStepIntegrableOn a b fs g` holds automatically. -/
theorem foldlStepIntegrableOn_of_continuousOn {a b : ℂ} {fs : List (ℂ → ℂ)} {g : ℂ → ℂ}
    (hfs : ∀ f ∈ fs, ContinuousOn f (segment ℝ a b)) (hg : ContinuousOn g (segment ℝ a b)) :
    FoldlStepIntegrableOn a b fs g := fun i hi z hz ↦ by
  have hfold_cont := continuousOn_foldl_pathIntStep (fs := fs.take i)
    (fun f hf ↦ hfs f (List.mem_of_mem_take hf)) hg
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le zero_le_one]
  exact ((hfold_cont.comp (by fun_prop) fun u hu ↦ segment_trans hz hu).mul
    ((hfs fs[i] (List.getElem_mem hi)).comp (by fun_prop) fun u hu ↦ segment_trans hz hu)).mul
    continuousOn_const

private lemma foldl_pathIntStep_add_on_segment {a b : ℂ} {fs : List (ℂ → ℂ)} {g₁ g₂ : ℂ → ℂ}
    (hg₁ : FoldlStepIntegrableOn a b fs g₁) (hg₂ : FoldlStepIntegrableOn a b fs g₂) :
    ∀ z ∈ segment ℝ a b,
      (fs.foldl (fun h f ↦ pathIntStep a f h) (fun t ↦ g₁ t + g₂ t)) z =
        (fs.foldl (fun h f ↦ pathIntStep a f h) g₁) z +
          (fs.foldl (fun h f ↦ pathIntStep a f h) g₂) z := by
  induction fs generalizing g₁ g₂ with
  | nil => intro _ _; rfl
  | cons f rest ih =>
    intro z hz
    rw [segment_eq_image'] at hz; rcases hz with ⟨v, hv, rfl⟩
    simp only [List.foldl_cons, Complex.real_smul]
    refine (foldl_pathIntStep_congr (a := a) (b := b) (fs₁ := rest) (fs₂ := rest)
      (g₁ := pathIntStep a f (fun t ↦ g₁ t + g₂ t))
      (g₂ := fun t ↦ pathIntStep a f g₁ t + pathIntStep a f g₂ t)
      rfl (fun _ _ _ _ _ ↦ rfl) (fun w hw ↦ ?_) v hv).trans ?_
    · have hw_seg : a + (w : ℂ) * (b - a) ∈ segment ℝ a b := by
        rw [segment_eq_image']; exact ⟨w, hw, by simp [Complex.real_smul]⟩
      exact pathIntStep_add_left a f g₁ g₂ _
        (hg₁ 0 (Nat.succ_pos _) _ hw_seg) (hg₂ 0 (Nat.succ_pos _) _ hw_seg)
    · exact ih (fun i hi z hz ↦ hg₁ (i + 1) (Nat.succ_lt_succ hi) z hz)
        (fun i hi z hz ↦ hg₂ (i + 1) (Nat.succ_lt_succ hi) z hz) _
        (by rw [segment_eq_image']; exact ⟨v, hv, by simp [Complex.real_smul]⟩)

/-- Additivity of `List.foldl` of `pathIntStep` in the seed function $g$ under stepwise
integrability along `segment ℝ a b`. -/
theorem foldl_pathIntStep_add {a b : ℂ} {fs : List (ℂ → ℂ)} {g₁ g₂ : ℂ → ℂ}
    (hg₁ : FoldlStepIntegrableOn a b fs g₁) (hg₂ : FoldlStepIntegrableOn a b fs g₂) :
    (fs.foldl (fun h f ↦ pathIntStep a f h) (fun t ↦ g₁ t + g₂ t)) b =
      (fs.foldl (fun h f ↦ pathIntStep a f h) g₁) b +
        (fs.foldl (fun h f ↦ pathIntStep a f h) g₂) b :=
  foldl_pathIntStep_add_on_segment hg₁ hg₂ b (right_mem_segment ℝ a b)

/-- Linear-combination law for `List.foldl` of `pathIntStep` in the seed function $g$. -/
theorem foldl_pathIntStep_linear {a b : ℂ} (c₁ c₂ : ℂ) {fs : List (ℂ → ℂ)} {g₁ g₂ : ℂ → ℂ}
    (hg₁ : FoldlStepIntegrableOn a b fs g₁) (hg₂ : FoldlStepIntegrableOn a b fs g₂) :
    (fs.foldl (fun h f ↦ pathIntStep a f h) (fun t ↦ c₁ * g₁ t + c₂ * g₂ t)) b =
      c₁ * (fs.foldl (fun h f ↦ pathIntStep a f h) g₁) b +
        c₂ * (fs.foldl (fun h f ↦ pathIntStep a f h) g₂) b := by
  rw [foldl_pathIntStep_add (foldlStepIntegrableOn_const_mul c₁ hg₁)
      (foldlStepIntegrableOn_const_mul c₂ hg₂),
    foldl_pathIntStep_const_mul, foldl_pathIntStep_const_mul]

/-- Subtractivity of `List.foldl` of `pathIntStep` in the seed function $g$. -/
theorem foldl_pathIntStep_sub {a b : ℂ} {fs : List (ℂ → ℂ)} {g₁ g₂ : ℂ → ℂ}
    (hg₁ : FoldlStepIntegrableOn a b fs g₁) (hg₂ : FoldlStepIntegrableOn a b fs g₂) :
    (fs.foldl (fun h f ↦ pathIntStep a f h) (fun t ↦ g₁ t - g₂ t)) b =
      (fs.foldl (fun h f ↦ pathIntStep a f h) g₁) b -
        (fs.foldl (fun h f ↦ pathIntStep a f h) g₂) b := by
  simpa only [one_mul, neg_one_mul, ← sub_eq_add_neg] using
    foldl_pathIntStep_linear (1 : ℂ) (-1 : ℂ) hg₁ hg₂

/-- Pointwise addition preserves `FoldlStepIntegrableOn`. -/
theorem foldlStepIntegrableOn_add {a b : ℂ} {fs : List (ℂ → ℂ)} {g₁ g₂ : ℂ → ℂ}
    (hg₁ : FoldlStepIntegrableOn a b fs g₁) (hg₂ : FoldlStepIntegrableOn a b fs g₂) :
    FoldlStepIntegrableOn a b fs (fun t ↦ g₁ t + g₂ t) := fun i hi z hz ↦ by
  have hg_take : ∀ {g}, FoldlStepIntegrableOn a b fs g →
      FoldlStepIntegrableOn a b (fs.take i) g := fun hg j hj w hw ↦ by
    have hj_lt : j < i := by simpa [Nat.min_eq_left hi.le] using hj
    simpa [List.take_take, Nat.min_eq_left hj_lt.le] using hg j (hj_lt.trans hi) w hw
  refine ((hg₁ i hi z hz).add (hg₂ i hi z hz)).congr fun u hu ↦ ?_
  have hu_cc : u ∈ Set.Icc (0 : ℝ) 1 :=
    Set.uIcc_of_le (zero_le_one' ℝ) ▸ Set.uIoc_subset_uIcc hu
  rw [foldl_pathIntStep_add_on_segment (hg_take hg₁) (hg_take hg₂) _ (segment_trans hz hu_cc)]
  ring

/-- Finite-sum linearity of `List.foldl` of `pathIntStep` in the seed function $g$. -/
theorem foldl_pathIntStep_sum {ι : Type*} (s : Finset ι) {a b : ℂ} {fs : List (ℂ → ℂ)}
    {g : ι → ℂ → ℂ} (hg : ∀ i ∈ s, FoldlStepIntegrableOn a b fs (g i)) :
    (fs.foldl (fun h f ↦ pathIntStep a f h) (fun t ↦ ∑ i ∈ s, g i t)) b =
      ∑ i ∈ s, (fs.foldl (fun h f ↦ pathIntStep a f h) (g i)) b := by
  classical
  have hboth : ∀ s' : Finset ι, (∀ i ∈ s', FoldlStepIntegrableOn a b fs (g i)) →
      FoldlStepIntegrableOn a b fs (fun t ↦ ∑ i ∈ s', g i t) ∧
        (fs.foldl (fun h f ↦ pathIntStep a f h) (fun t ↦ ∑ i ∈ s', g i t)) b =
          ∑ i ∈ s', (fs.foldl (fun h f ↦ pathIntStep a f h) (g i)) b := by
    intro s'
    induction s' using Finset.induction_on with
    | empty =>
      exact fun _ ↦ ⟨by simpa using foldlStepIntegrableOn_zero a b fs,
        by simpa using foldl_pathIntStep_const_mul a 0 fs (fun _ ↦ 0) b⟩
    | insert i₀ t hi₀ ih =>
      intro hgs
      obtain ⟨hint', heq'⟩ := ih fun i hi ↦ hgs i (mem_insert_of_mem hi)
      have hg₀ := hgs i₀ (mem_insert_self i₀ t)
      simp_rw [sum_insert hi₀]
      exact ⟨foldlStepIntegrableOn_add hg₀ hint', by rw [foldl_pathIntStep_add hg₀ hint', heq']⟩
  exact (hboth s hg).2

/-- Series-interchange law for `pathIntStep`: swapping $\sum'_{n}$ inside the seed of
`pathIntStep a f (fun z ↦ ∑' n, g n z) b` under dominated interval integrability. -/
theorem pathIntStep_tsum_left {ι : Type*} [Countable ι] (a : ℂ) (f : ℂ → ℂ) (g : ι → ℂ → ℂ)
    (b : ℂ) (bound : ι → ℝ → ℝ)
    (hmeas : ∀ n : ι, AEStronglyMeasurable
      (fun u : ℝ ↦ g n (a + (u : ℂ) * (b - a)) * f (a + (u : ℂ) * (b - a)) * (b - a))
      (volume.restrict (uIoc 0 1)))
    (hbound : ∀ (n : ι) (u : ℝ), u ∈ uIoc (0 : ℝ) 1 →
      ‖g n (a + (u : ℂ) * (b - a)) * f (a + (u : ℂ) * (b - a)) * (b - a)‖ ≤ bound n u)
    (hsum_bound : ∀ u ∈ uIoc (0 : ℝ) 1, Summable fun n ↦ bound n u)
    (hint_bound : IntervalIntegrable (fun u ↦ ∑' n, bound n u) volume 0 1)
    (hsum_g : ∀ u ∈ uIoc (0 : ℝ) 1, Summable fun n ↦ g n (a + (u : ℂ) * (b - a))) :
    pathIntStep a f (fun z ↦ ∑' n, g n z) b = ∑' n, pathIntStep a f (g n) b := by
  simp only [pathIntStep_def]
  refine (intervalIntegral.hasSum_integral_of_dominated_convergence bound hmeas
    (fun n ↦ Eventually.of_forall (hbound n)) (Eventually.of_forall hsum_bound) hint_bound
    (Eventually.of_forall fun u hu ↦ ?_)).tsum_eq.symm
  exact (((hsum_g u hu).hasSum.mul_right (f (a + (u : ℂ) * (b - a)))).mul_right (b - a))

end LinearityAndSeries

section ExactKernels

private lemma integral_zero_one_complex_pow (n : ℕ) :
    (∫ u in (0 : ℝ)..1, (u : ℂ) ^ n) = 1 / (n + 1 : ℂ) := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (n + 1) / (n + 1 : ℂ)) ((u : ℂ) ^ n) u := fun u _ ↦ by
    have hn1 : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    refine (((Complex.ofRealCLM.hasDerivAt (x := u)).pow (n + 1)).div_const (n + 1 : ℂ)).congr_deriv
      ?_
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one, Nat.add_sub_cancel]
    push_cast; field_simp [hn1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun u : ℝ ↦ (u : ℂ) ^ n).intervalIntegrable 0 1)]
  simp [zero_pow (Nat.succ_ne_zero n)]

/-- Integrating $t^n\,dt$ from $0$ to $z$ yields $z^{n+1} / (n + 1)$. -/
theorem pathIntStep_zero_pow (n : ℕ) (z : ℂ) :
    pathIntStep 0 (fun t ↦ t ^ n) (fun _ ↦ 1) z = z ^ (n + 1) / (n + 1 : ℂ) := by
  rw [pathIntStep_def, show (fun u : ℝ ↦ (1 : ℂ) * ((0 + (u : ℂ) * (z - 0)) ^ n) * (z - 0)) =
      fun u : ℝ ↦ z ^ (n + 1) * (u : ℂ) ^ n by
    ext u; simp only [zero_add, sub_zero, one_mul, mul_pow, pow_succ]; ring,
    intervalIntegral.integral_const_mul, integral_zero_one_complex_pow, mul_one_div]

/-- Integrating $(n + 1) t^n\,dt$ from $0$ to $z$ yields $z^{n+1}$. -/
theorem pathIntStep_zero_succ_mul_pow (n : ℕ) (z : ℂ) :
    pathIntStep 0 (fun t ↦ (n + 1 : ℂ) * t ^ n) (fun _ ↦ 1) z = z ^ (n + 1) := by
  have hn1 : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [pathIntStep_const_mul_right, pathIntStep_zero_pow, mul_div_cancel₀ _ hn1]

/-- Integrating seed $t^{n+1}$ against $\frac{dt}{t}$ from $0$ to $z$ yields $z^{n+1} / (n + 1)$. -/
theorem pathIntStep_zero_inv_mul_pow (n : ℕ) (z : ℂ) :
    pathIntStep 0 (fun t ↦ 1 / t) (fun t ↦ t ^ (n + 1)) z = z ^ (n + 1) / (n + 1 : ℂ) := by
  by_cases hz : z = 0
  · subst hz; simp [zero_pow (Nat.succ_ne_zero n)]
  · rw [pathIntStep_def, ← pathIntStep_zero_pow n z, pathIntStep_def,
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    simp only [zero_add, sub_zero, one_mul]
    rw [pow_succ, one_div,
      mul_inv_cancel_right₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hu.1.ne') hz)]

/-- Iterating the $\frac{dt}{t}$ integration step $m$ times starting from $t^{n+1}$ yields
$z^{n+1} / (n + 1)^m$. -/
theorem foldl_pathIntStep_inv_pow (m n : ℕ) (z : ℂ) :
    ((List.replicate m (fun t : ℂ ↦ 1 / t)).foldl (fun h f ↦ pathIntStep 0 f h)
      (fun t ↦ t ^ (n + 1))) z = z ^ (n + 1) / ((n + 1 : ℂ) ^ m) := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ', List.foldl_concat,
      show (List.replicate m (fun t : ℂ ↦ 1 / t)).foldl (fun h f ↦ pathIntStep 0 f h)
        (fun t ↦ t ^ (n + 1)) = fun w ↦ (((n + 1 : ℂ) ^ m)⁻¹) * w ^ (n + 1) by
        ext w; rw [ih w, div_eq_inv_mul],
      pathIntStep_const_mul_left, pathIntStep_zero_inv_mul_pow, pow_succ (n + 1 : ℂ) m]
    have hn1 : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp [hn1]

/-- Integrating seed $t^n$ against $\frac{\sigma\,dt}{1 - \sigma t}$ from $0$ to $z$ for
$\|\sigma z\| < 1$ yields $\sum_{k=0}^\infty \sigma^{k+1} z^{n+k+1} / (n + k + 1)$. -/
theorem pathIntStep_zero_oneSubForm_pow {σ z : ℂ} (hσz : ‖σ * z‖ < 1) (n : ℕ) :
    pathIntStep 0 (fun t ↦ σ / (1 - σ * t)) (fun t ↦ t ^ n) z =
      ∑' k : ℕ, σ ^ (k + 1) * z ^ (n + k + 1) / (n + k + 1 : ℂ) := by
  rw [pathIntStep_def]
  let F : ℕ → ℝ → ℂ := fun k u ↦ σ ^ (k + 1) * z ^ (n + k + 1) * (u : ℂ) ^ (n + k)
  let bound : ℕ → ℝ → ℝ := fun k _ ↦ ‖σ‖ * ‖z‖ ^ (n + 1) * ‖σ * z‖ ^ k
  have hsum_b : Summable fun k : ℕ ↦ ‖σ‖ * ‖z‖ ^ (n + 1) * ‖σ * z‖ ^ k :=
    (summable_geometric_of_lt_one (norm_nonneg _) hσz).mul_left _
  have hF_bound : ∀ k : ℕ, ∀ᵐ u ∂volume, u ∈ uIoc (0 : ℝ) 1 → ‖F k u‖ ≤ bound k u := fun k ↦
    Eventually.of_forall fun u hu ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hu; dsimp only [F, bound]
      rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hu.1.le, norm_mul, mul_pow]
      calc ‖σ‖ ^ (k + 1) * ‖z‖ ^ (n + k + 1) * u ^ (n + k)
          ≤ ‖σ‖ ^ (k + 1) * ‖z‖ ^ (n + k + 1) * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ hu.1.le hu.2) (by positivity)
        _ = ‖σ‖ * ‖z‖ ^ (n + 1) * (‖σ‖ ^ k * ‖z‖ ^ k) := by
            rw [mul_one, pow_succ', show n + k + 1 = (n + 1) + k by omega, pow_add]; ring
  have hlim : ∀ᵐ u ∂volume, u ∈ uIoc (0 : ℝ) 1 →
      HasSum (fun k : ℕ ↦ F k u)
        ((0 + (u : ℂ) * (z - 0)) ^ n * (σ / (1 - σ * (0 + (u : ℂ) * (z - 0)))) * (z - 0)) :=
    Eventually.of_forall fun u hu ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hu; simp only [zero_add, sub_zero]
      have hnorm_u : ‖σ * ((u : ℂ) * z)‖ < 1 := by
        rw [show σ * ((u : ℂ) * z) = (u : ℂ) * (σ * z) by ring, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hu.1.le]
        exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans_lt hσz
      have hg := (hasSum_geometric_of_norm_lt_one hnorm_u).mul_left (σ * z ^ (n + 1) * (u : ℂ) ^ n)
      rw [show ((u : ℂ) * z) ^ n * (σ / (1 - σ * ((u : ℂ) * z))) * z =
        σ * z ^ (n + 1) * (u : ℂ) ^ n * (1 - σ * ((u : ℂ) * z))⁻¹ by
        rw [div_eq_mul_inv, mul_pow]; ring]
      exact hg.congr_fun fun k ↦ by
        dsimp only [F]
        rw [mul_pow, mul_pow, pow_succ', show n + k + 1 = (n + 1) + k by omega, pow_add, pow_add]
        ring
  have hint_const : IntervalIntegrable (fun u : ℝ ↦ ∑' k : ℕ, bound k u) volume 0 1 := by
    dsimp only [bound]; exact intervalIntegrable_const
  have hint := intervalIntegral.hasSum_integral_of_dominated_convergence bound
    (fun k ↦ (by fun_prop : Continuous (F k)).aestronglyMeasurable) hF_bound
    (Eventually.of_forall fun _ _ ↦ hsum_b) hint_const hlim
  rw [← hint.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  dsimp only [F]
  rw [intervalIntegral.integral_const_mul, integral_zero_one_complex_pow, Nat.cast_add, mul_one_div]

private lemma integrableOn_Ioi_pow_mul_exp_neg_mul_real (s : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun x : ℝ ↦ x ^ s * Real.exp (-(b * x))) (Set.Ioi 0) := by
  have hgam : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ s) (Set.Ioi 0) := by
    simpa only [add_sub_cancel_right, Real.rpow_natCast] using
      Real.GammaIntegral_convergent (s := (s : ℝ) + 1) (by positivity)
  have hcomp := (integrableOn_Ioi_comp_mul_left_iff
    (fun x : ℝ ↦ Real.exp (-x) * x ^ s) 0 hb).mpr (by simpa only [mul_zero] using hgam)
  refine IntegrableOn.congr_fun (hcomp.const_mul (b ^ s)⁻¹) (fun x _ ↦ ?_) measurableSet_Ioi
  change (b ^ s)⁻¹ * (Real.exp (-(b * x)) * (b * x) ^ s) = x ^ s * Real.exp (-(b * x))
  rw [mul_pow, ← mul_assoc, mul_comm ((b ^ s)⁻¹), mul_assoc,
    inv_mul_cancel_left₀ (pow_ne_zero s hb.ne'), mul_comm]

private lemma intervalIntegrable_neg_log_pow_mul_pow_Icc (s n : ℕ) {v : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    IntervalIntegrable (fun u : ℝ ↦ (-Real.log u) ^ s * u ^ n) volume 0 v := by
  suffices hfull : IntegrableOn (fun u : ℝ ↦ (-Real.log u) ^ s * u ^ n) (Set.Ioo (0 : ℝ) 1) from
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hv0).mpr
      (hfull.mono_set (Set.Ioo_subset_Ioo_right hv1))
  have himg : (fun x : ℝ ↦ Real.exp (-x)) '' Set.Ioi 0 = Set.Ioo 0 1 := by
    ext t; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩,
      fun ⟨h0, h1⟩ ↦ ⟨-Real.log t, neg_pos.mpr (Real.log_neg h0 h1),
        by rw [neg_neg, Real.exp_log h0]⟩⟩
  have hd : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) (Set.Ioi 0) x :=
    fun x _ ↦ (((hasDerivAt_neg x).exp).congr_deriv (by ring)).hasDerivWithinAt
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd
    (fun _ _ _ _ h ↦ neg_injective (Real.exp_injective h))]
  refine (integrableOn_Ioi_pow_mul_exp_neg_mul_real s (b := (n + 1 : ℝ)) (by positivity)).congr_fun
    (fun x _ ↦ ?_) measurableSet_Ioi
  simp only [smul_eq_mul, abs_neg, abs_of_pos (Real.exp_pos (-x)), Real.log_exp, neg_neg]
  rw [← Real.exp_natCast_mul, mul_comm (Real.exp (-x)), mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma tendsto_neg_log_pow_mul_pow_succ_nhdsGT_zero (s n : ℕ) :
    Tendsto (fun u : ℝ ↦ (-Real.log u) ^ s * u ^ (n + 1)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ ↦ (-Real.log u) ^ s * u) (𝓝[>] 0) (𝓝 0) := by
    cases s with
    | zero =>
      exact ((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).congr fun u ↦ by simp
    | succ s =>
      have hbase : Tendsto (fun u : ℝ ↦ (-Real.log u) * u ^ (1 / (s + 1 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
        have h := (tendsto_log_mul_rpow_nhdsGT_zero
          (by positivity : (0 : ℝ) < 1 / (s + 1 : ℝ))).neg
        rw [neg_zero] at h
        exact h.congr fun u ↦ by ring
      have hp := hbase.pow (s + 1)
      rw [zero_pow (Nat.succ_ne_zero s)] at hp
      refine hp.congr' (eventually_nhdsWithin_of_forall fun u hu ↦ ?_)
      rw [mul_pow, ← Real.rpow_natCast (u ^ (1 / (s + 1 : ℝ))) (s + 1),
        ← Real.rpow_mul (Set.mem_Ioi.mp hu).le, Nat.cast_add, Nat.cast_one,
        one_div_mul_cancel (by positivity : (s + 1 : ℝ) ≠ 0), Real.rpow_one]
  simpa only [zero_mul] using (h1.mul
    (((continuous_pow n).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)).congr
    fun u ↦ by rw [pow_succ']; ring

/-- Exact integral of $\frac{(-\log u)^s}{s!} u^n$ on $[0, v]$ for $v \in (0, 1)$:
$\int_0^v \frac{(-\log u)^s}{s!} u^n\,du = \sum_{i=0}^s \frac{(-\log v)^{s-i}}{(s-i)!}
\frac{v^{n+1}}{(n+1)^{i+1}}$. -/
theorem integral_neg_log_pow_div_factorial_mul_pow {v : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1) (n s : ℕ) :
    (∫ u in (0 : ℝ)..v, (-Real.log u) ^ s / (s.factorial : ℝ) * u ^ n) =
      ∑ i ∈ range (s + 1),
        (-Real.log v) ^ (s - i) / ((s - i).factorial : ℝ) *
          (v ^ (n + 1) / ((n + 1 : ℝ) ^ (i + 1))) := by
  let P : ℝ → ℝ := fun u ↦ ∑ i ∈ range (s + 1),
    (-Real.log u) ^ (s - i) / ((s - i).factorial : ℝ) * (u ^ (n + 1) / ((n + 1 : ℝ) ^ (i + 1)))
  have hP_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt P ((-Real.log u) ^ s / (s.factorial : ℝ) * u ^ n) u := fun u hu ↦ by
    have hu0 : u ≠ 0 := hu.1.ne'
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    have hterm : ∀ i ∈ range (s + 1), HasDerivAt
        (fun x : ℝ ↦ (-Real.log x) ^ (s - i) / ((s - i).factorial : ℝ) *
          (x ^ (n + 1) / ((n + 1 : ℝ) ^ (i + 1))))
        ((if i < s then -((-Real.log u) ^ (s - i - 1) / ((s - i - 1).factorial : ℝ) *
            (u ^ n / ((n + 1 : ℝ) ^ (i + 1)))) else 0) +
          (-Real.log u) ^ (s - i) / ((s - i).factorial : ℝ) *
            (u ^ n / ((n + 1 : ℝ) ^ i))) u := fun i hi ↦ by
      have hi_le : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hd_pow : HasDerivAt (fun x : ℝ ↦ x ^ (n + 1) / ((n + 1 : ℝ) ^ (i + 1)))
          (u ^ n / ((n + 1 : ℝ) ^ i)) u := by
        refine ((hasDerivAt_pow (n + 1) u).div_const ((n + 1 : ℝ) ^ (i + 1))).congr_deriv ?_
        rw [Nat.add_sub_cancel, pow_succ' (n + 1 : ℝ) i]; push_cast; field_simp [hn1]
      rcases eq_or_lt_of_le hi_le with rfl | hlt
      · simp only [Nat.sub_self, lt_irrefl, ↓reduceIte, pow_zero, Nat.factorial_zero,
          Nat.cast_one, div_one, one_mul, zero_add]; exact hd_pow
      · simp only [hlt, ↓reduceIte]
        obtain ⟨k, hk⟩ : ∃ k, s - i = k + 1 := ⟨s - i - 1, by omega⟩
        have hd_log : HasDerivAt
            (fun x : ℝ ↦ (-Real.log x) ^ (s - i) / ((s - i).factorial : ℝ))
            (-((-Real.log u) ^ (s - i - 1) / ((s - i - 1).factorial : ℝ) / u)) u := by
          rw [show s - i - 1 = k by omega, hk]
          have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
          have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          have hd_neg_log : HasDerivAt (fun x : ℝ ↦ -Real.log x) (-(u⁻¹)) u :=
            (Real.hasDerivAt_log hu0).neg
          refine ((hd_neg_log.pow (k + 1)).div_const _).congr_deriv ?_
          simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
          field_simp [hk1, hfac, hu0]
        refine (hd_log.mul hd_pow).congr_deriv ?_
        conv_lhs => rw [pow_succ u n]
        field_simp [hu0, pow_ne_zero (i + 1) hn1]
    refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
    rw [sum_add_distrib, sum_range_succ, sum_range_succ' (f := fun i ↦
      (-Real.log u) ^ (s - i) / ((s - i).factorial : ℝ) * (u ^ n / ((n + 1 : ℝ) ^ i)))]
    simp only [lt_irrefl, ↓reduceIte, add_zero, Nat.sub_zero, pow_zero, div_one]
    have hcancel : (∑ i ∈ range s,
        if i < s then -((-Real.log u) ^ (s - i - 1) / ((s - i - 1).factorial : ℝ) *
          (u ^ n / ((n + 1 : ℝ) ^ (i + 1)))) else 0) =
        -(∑ i ∈ range s, (-Real.log u) ^ (s - (i + 1)) / ((s - (i + 1)).factorial : ℝ) *
          (u ^ n / ((n + 1 : ℝ) ^ (i + 1)))) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i hi ↦ by
        simp only [Finset.mem_range.mp hi, ↓reduceIte, show s - i - 1 = s - (i + 1) by omega]
    rw [hcancel]; ring
  have hf_int : IntervalIntegrable
      (fun u : ℝ ↦ (-Real.log u) ^ s / (s.factorial : ℝ) * u ^ n) volume 0 v :=
    ((intervalIntegrable_neg_log_pow_mul_pow_Icc s n hv.1.le hv.2.le).const_mul
      ((s.factorial : ℝ)⁻¹)).congr fun _ _ ↦ by ring
  let ε : ℕ → ℝ := fun m ↦ v / ((m : ℝ) + 2)
  have hε_pos : ∀ m : ℕ, 0 < ε m ∧ ε m < v := fun m ↦
    ⟨div_pos hv.1 (by linarith [Nat.cast_nonneg (α := ℝ) m]),
      div_lt_self hv.1 (by linarith [Nat.cast_nonneg (α := ℝ) m])⟩
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop)
  have hP0 : Tendsto P (𝓝[>] 0) (𝓝 0) := by
    have hsum_lim : ∀ S : Finset ℕ,
        Tendsto (fun u : ℝ ↦ ∑ i ∈ S, (-Real.log u) ^ (s - i) / ((s - i).factorial : ℝ) *
          (u ^ (n + 1) / ((n + 1 : ℝ) ^ (i + 1)))) (𝓝[>] 0) (𝓝 0) := fun S ↦ by
      induction S using Finset.induction_on with
      | empty => simp
      | insert i₀ S' hi₀ ihS =>
        simp_rw [sum_insert hi₀]
        have hlim_i := (tendsto_neg_log_pow_mul_pow_succ_nhdsGT_zero (s - i₀) n).div_const
          (((s - i₀).factorial : ℝ) * ((n + 1 : ℝ) ^ (i₀ + 1)))
        rw [zero_div] at hlim_i
        simpa only [add_zero] using (hlim_i.congr fun u ↦ by rw [div_mul_div_comm]).add ihS
    exact hsum_lim (range (s + 1))
  have hint_sub : ∀ a b : ℝ, a ∈ Set.Icc 0 v → b ∈ Set.Icc 0 v →
      IntervalIntegrable (fun u : ℝ ↦ (-Real.log u) ^ s / (s.factorial : ℝ) * u ^ n)
        volume a b := fun a b ha hb ↦
    hf_int.mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le hv.1.le]; exact ha) (by rw [Set.uIcc_of_le hv.1.le]; exact hb))
  have hint_lim : Tendsto
      (fun m : ℕ ↦ ∫ u in ε m..v, (-Real.log u) ^ s / (s.factorial : ℝ) * u ^ n)
      atTop (𝓝 (∫ u in (0 : ℝ)..v, (-Real.log u) ^ s / (s.factorial : ℝ) * u ^ n)) := by
    have hprim := intervalIntegral.continuousWithinAt_primitive (μ := volume) (a := 0)
      (b₁ := 0) (b₂ := v) (b₀ := 0) (by simp)
      (by simpa [min_self, max_eq_right hv.1.le] using hf_int)
    have hsplit : ∀ a ∈ Set.Icc (0 : ℝ) v,
        (∫ u in a..v, (-Real.log u) ^ s / (s.factorial : ℝ) * u ^ n) =
          (∫ u in (0 : ℝ)..v, (-Real.log u) ^ s / (s.factorial : ℝ) * u ^ n) -
            (∫ u in (0 : ℝ)..a, (-Real.log u) ^ s / (s.factorial : ℝ) * u ^ n) := fun a ha ↦ by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint_sub 0 a ⟨le_rfl, hv.1.le⟩ ha) (hint_sub a v ha ⟨hv.1.le, le_rfl⟩),
        add_sub_cancel_left]
    exact ((continuousWithinAt_const.sub hprim).congr hsplit
      (hsplit 0 ⟨le_rfl, hv.1.le⟩)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_lim
        (Eventually.of_forall fun m ↦ ⟨(hε_pos m).1.le, (hε_pos m).2.le⟩))
  have heq_m : ∀ m : ℕ,
      (∫ u in ε m..v, (-Real.log u) ^ s / (s.factorial : ℝ) * u ^ n) = P v - P (ε m) := fun m ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu ↦ hP_deriv u (by
        rw [Set.uIcc_of_le (hε_pos m).2.le] at hu
        exact ⟨(hε_pos m).1.trans_le hu.1, hu.2.trans_lt hv.2⟩))
      (hint_sub (ε m) v ⟨(hε_pos m).1.le, (hε_pos m).2.le⟩ ⟨hv.1.le, le_rfl⟩)
  have hP_lim : Tendsto (fun m : ℕ ↦ P v - P (ε m)) atTop (𝓝 (P v)) := by
    simpa only [Function.comp_def, sub_zero] using tendsto_const_nhds.sub
      (hP0.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_lim
        (Eventually.of_forall fun m ↦ Set.mem_Ioi.mpr (hε_pos m).1)))
  exact tendsto_nhds_unique hint_lim (by simpa only [heq_m] using hP_lim)

/-- Iterating $g \mapsto \bigl(v \mapsto \int_0^v \frac{g(u)}{u}\,du\bigr)$ $m$ times after the
initial $\frac{(-\log u)^s}{s!} u^n\,du$ integration (total $m + 1$ integrations) yields
$\sum_{i=0}^s \binom{m + i}{i} \frac{(-\log v)^{s - i}}{(s - i)!}
\frac{v^{n + 1}}{(n + 1)^{m + i + 1}}$ for $v \in (0, 1)$. -/
theorem iterated_inv_neg_log_pow_mul_pow (m n s : ℕ) {v : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    ((fun g (w : ℝ) ↦ ∫ u in (0 : ℝ)..w, g u / u)^[m]
      (fun w : ℝ ↦ ∫ u in (0 : ℝ)..w, (-Real.log u) ^ s / (s.factorial : ℝ) * u ^ n)) v =
      ∑ i ∈ range (s + 1), (Nat.choose (m + i) i : ℝ) *
        (-Real.log v) ^ (s - i) / ((s - i).factorial : ℝ) *
        (v ^ (n + 1) / ((n + 1 : ℝ) ^ (m + i + 1))) := by
  induction m generalizing v with
  | zero =>
    simpa only [Function.iterate_zero_apply, zero_add, Nat.choose_self, Nat.cast_one, one_mul]
      using integral_neg_log_pow_div_factorial_mul_pow hv n s
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    let F_m : ℝ → ℝ := (fun g (w : ℝ) ↦ ∫ u in (0 : ℝ)..w, g u / u)^[m]
      (fun w : ℝ ↦ ∫ u in (0 : ℝ)..w, (-Real.log u) ^ s / (s.factorial : ℝ) * u ^ n)
    change ∫ u in (0 : ℝ)..v, F_m u / u = _
    have hcongr : EqOn (fun u : ℝ ↦ F_m u / u)
        (fun u : ℝ ↦ ∑ j ∈ range (s + 1),
          ((Nat.choose (m + j) j : ℝ) / ((n + 1 : ℝ) ^ (m + j + 1))) *
            ((-Real.log u) ^ (s - j) / ((s - j).factorial : ℝ) * u ^ n)) (Set.Ioo 0 v) :=
      fun u hu ↦ by
        dsimp only [F_m]
        rw [ih ⟨hu.1, hu.2.trans hv.2⟩, sum_div]
        exact sum_congr rfl fun j _ ↦ by rw [pow_succ u n]; field_simp [hu.1.ne']
    have hint_j : ∀ j ∈ range (s + 1), IntervalIntegrable
        (fun u : ℝ ↦ ((Nat.choose (m + j) j : ℝ) / ((n + 1 : ℝ) ^ (m + j + 1))) *
          ((-Real.log u) ^ (s - j) / ((s - j).factorial : ℝ) * u ^ n)) volume 0 v := fun j _ ↦
      ((intervalIntegrable_neg_log_pow_mul_pow_Icc (s - j) n hv.1.le hv.2.le).const_mul
        (((Nat.choose (m + j) j : ℝ) / ((n + 1 : ℝ) ^ (m + j + 1))) /
          ((s - j).factorial : ℝ))).congr fun _ _ ↦ by ring
    rw [intervalIntegral.integral_of_le hv.1.le, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hv.1.le, intervalIntegral.integral_finsetSum hint_j]
    simp_rw [intervalIntegral.integral_const_mul]
    let T : ℕ → ℕ → ℝ := fun j i ↦ (Nat.choose (m + j) j : ℝ) *
      ((-Real.log v) ^ (s - i) / ((s - i).factorial : ℝ) *
        (v ^ (n + 1) / ((n + 1 : ℝ) ^ (m + i + 2))))
    have hinner : ∀ j ∈ range (s + 1),
        ((Nat.choose (m + j) j : ℝ) / ((n + 1 : ℝ) ^ (m + j + 1))) *
          (∫ u in (0 : ℝ)..v, (-Real.log u) ^ (s - j) / ((s - j).factorial : ℝ) * u ^ n) =
          ∑ i ∈ range (s + 1), if j ≤ i then T j i else 0 := fun j hj ↦ by
      rw [integral_neg_log_pow_div_factorial_mul_pow hv n (s - j), mul_sum, ← sum_filter]
      refine sum_bij (fun k _ ↦ j + k)
        (fun k hk ↦ mem_filter.mpr ⟨Finset.mem_range.mpr
          (by have := Finset.mem_range.mp hk; have := Finset.mem_range.mp hj; omega), by omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun i hi ↦ ⟨i - j, Finset.mem_range.mpr
          (by rcases mem_filter.mp hi with ⟨hr, hji⟩; have := Finset.mem_range.mp hr; omega),
          by rcases mem_filter.mp hi with ⟨_, hji⟩; omega⟩) fun k _ ↦ ?_
      dsimp only [T]
      have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
      rw [show s - (j + k) = s - j - k by omega,
        show m + (j + k) + 2 = (m + j + 1) + (k + 1) by omega,
        pow_add (n + 1 : ℝ) (m + j + 1) (k + 1)]
      field_simp [pow_ne_zero _ hn1]
    rw [sum_congr rfl hinner, sum_comm]
    refine sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hfilt : (∑ j ∈ range (s + 1), if j ≤ i then T j i else 0) =
        ∑ j ∈ range (i + 1), T j i := by
      rw [← sum_filter]; refine sum_congr (by ext j; simp [Finset.mem_range]; omega) fun _ _ ↦ rfl
    have hchoose : (∑ j ∈ range (i + 1), (Nat.choose (m + j) j : ℝ)) =
        (Nat.choose (m + 1 + i) i : ℝ) := by
      norm_cast
      rw [show (∑ j ∈ range (i + 1), (m + j).choose j) = ∑ j ∈ range (i + 1), (j + m).choose m from
        sum_congr rfl fun j _ ↦ by rw [add_comm m j, Nat.choose_symm_add],
        Nat.sum_range_add_choose i m, show i + m + 1 = (m + 1) + i by omega, Nat.choose_symm_add]
    rw [hfilt]; dsimp only [T]; rw [← sum_mul, hchoose, show m + 1 + i + 1 = m + i + 2 by omega]
    ring

end ExactKernels

section PathReversal

private noncomputable def segStep (φ g : ℝ → ℂ) (x y : ℝ) : ℂ :=
  ∫ u in (0 : ℝ)..1, g (x + u * (y - x)) * φ (x + u * (y - x)) * (y - x)

private noncomputable def segIter (φs : List (ℝ → ℂ)) (x y : ℝ) : ℂ :=
  (φs.foldl (fun g φ ↦ segStep φ g x) (fun _ ↦ 1)) y

private noncomputable def segIterRight : List (ℝ → ℂ) → ℝ → ℝ → ℂ
  | [], _, _ => 1
  | φ :: φs, x, y => ∫ t in x..y, φ t * segIterRight φs t y

private lemma segStep_eq_integral (φ g : ℝ → ℂ) (x y : ℝ) :
    segStep φ g x y = ∫ t in x..y, g t * φ t := by
  rw [segStep, show (fun u : ℝ ↦ g (x + u * (y - x)) * φ (x + u * (y - x)) * (y - x)) =
      fun u : ℝ ↦ (y - x) • (g (x + (y - x) * u) * φ (x + (y - x) * u)) by
    ext u; rw [Complex.real_smul, mul_comm (y - x) u]; push_cast; ring,
    intervalIntegral.integral_smul,
    intervalIntegral.smul_integral_comp_add_mul (f := fun t ↦ g t * φ t) (y - x) x]
  simp [add_sub_cancel]

private lemma continuousOn_segIter_prod {φs : List (ℝ → ℂ)}
    (hφs : ∀ φ ∈ φs, ContinuousOn φ (Set.Icc 0 1)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ segIter φs p.1 p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
  suffices hgen : ∀ g : ℝ → ℝ → ℂ,
      ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) →
      ContinuousOn (fun p : ℝ × ℝ ↦ (φs.foldl (fun h φ ↦ segStep φ h p.1) (g p.1)) p.2)
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) from hgen (fun _ _ ↦ 1) continuousOn_const
  induction φs with
  | nil => exact fun _ hg ↦ hg
  | cons φ rest ih =>
    intro g hg
    refine ih (fun f hf ↦ hφs f (List.mem_cons_of_mem φ hf)) (fun x y ↦ segStep φ (g x) x y) ?_
    have hφ := hφs φ List.mem_cons_self
    obtain ⟨Cφ, hCφ⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
    obtain ⟨Cg, hCg⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg
    have hmem : ∀ {x y u : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
        u ∈ Set.Icc (0 : ℝ) 1 → x + u * (y - x) ∈ Set.Icc (0 : ℝ) 1 := fun hx hy hu ↦
      ⟨by nlinarith [hx.1, hy.1, hu.1, hu.2], by nlinarith [hx.2, hy.2, hu.1, hu.2]⟩
    intro p₀ hp₀
    refine intervalIntegral.continuousWithinAt_of_dominated_interval
      (F := fun (p : ℝ × ℝ) (u : ℝ) ↦
        g p.1 (p.1 + u * (p.2 - p.1)) * φ (p.1 + u * (p.2 - p.1)) * (p.2 - p.1 : ℂ))
      (bound := fun _ ↦ |Cg| * |Cφ| + 1) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with p hp
      have hc : ContinuousOn
          (fun u : ℝ ↦ g p.1 (p.1 + u * (p.2 - p.1)) * φ (p.1 + u * (p.2 - p.1)) *
            (p.2 - p.1 : ℂ)) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        refine ((hg.comp (by fun_prop : ContinuousOn (fun u : ℝ ↦ (p.1, p.1 + u * (p.2 - p.1)))
          (Set.Icc 0 1)) fun u hu ↦
            show (p.1, p.1 + u * (p.2 - p.1)) ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1 from
              ⟨hp.1, hmem hp.1 hp.2 hu⟩).mul
          (hφ.comp (by fun_prop : ContinuousOn (fun u : ℝ ↦ p.1 + u * (p.2 - p.1)) (Set.Icc 0 1))
            fun u hu ↦ hmem hp.1 hp.2 hu)).mul continuousOn_const
      exact (hc.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · filter_upwards [self_mem_nhdsWithin] with p hp
      refine Eventually.of_forall fun u hu ↦ ?_
      have hu_cc : u ∈ Set.Icc (0 : ℝ) 1 :=
        Set.uIcc_of_le (zero_le_one' ℝ) ▸ Set.uIoc_subset_uIcc hu
      have hpt := hmem hp.1 hp.2 hu_cc
      have hprod_pt : (p.1, p.1 + u * (p.2 - p.1)) ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1 := ⟨hp.1, hpt⟩
      have hsub : ‖(p.2 - p.1 : ℂ)‖ ≤ 1 := by
        rw [show (p.2 - p.1 : ℂ) = ((p.2 - p.1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [hp.1.2, hp.2.1], by linarith [hp.1.1, hp.2.2]⟩
      calc ‖g p.1 (p.1 + u * (p.2 - p.1)) * φ (p.1 + u * (p.2 - p.1)) * (p.2 - p.1 : ℂ)‖
          = ‖g p.1 (p.1 + u * (p.2 - p.1))‖ * ‖φ (p.1 + u * (p.2 - p.1))‖ *
              ‖(p.2 - p.1 : ℂ)‖ := by rw [norm_mul, norm_mul]
        _ ≤ |Cg| * |Cφ| * 1 := mul_le_mul (mul_le_mul ((hCg _ hprod_pt).trans (le_abs_self Cg))
            ((hCφ _ hpt).trans (le_abs_self Cφ)) (norm_nonneg _) (abs_nonneg Cg))
            hsub (norm_nonneg _) (mul_nonneg (abs_nonneg Cg) (abs_nonneg Cφ))
        _ ≤ |Cg| * |Cφ| + 1 := by linarith
    · refine Eventually.of_forall fun u hu ↦ ?_
      have hu_cc : u ∈ Set.Icc (0 : ℝ) 1 :=
        Set.uIcc_of_le (zero_le_one' ℝ) ▸ Set.uIoc_subset_uIcc hu
      have hcont_p : ContinuousOn
          (fun p : ℝ × ℝ ↦ g p.1 (p.1 + u * (p.2 - p.1)) * φ (p.1 + u * (p.2 - p.1)) *
            (p.2 - p.1 : ℂ))
          (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
        ((hg.comp (by fun_prop : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, p.1 + u * (p.2 - p.1)))
            (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
            fun p (hp : p ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1) ↦
              show (p.1, p.1 + u * (p.2 - p.1)) ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1 from
                ⟨hp.1, hmem hp.1 hp.2 hu_cc⟩).mul
          (hφ.comp (by fun_prop : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 + u * (p.2 - p.1))
              (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
            fun p (hp : p ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1) ↦ hmem hp.1 hp.2 hu_cc)).mul
          (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.2 - p.1 : ℂ)).continuousOn
      exact hcont_p p₀ hp₀

private lemma segIter_cons {φ : ℝ → ℂ} {φs : List (ℝ → ℂ)}
    (hφ : ContinuousOn φ (Set.Icc 0 1)) (hφs : ∀ f ∈ φs, ContinuousOn f (Set.Icc 0 1))
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hxy : x ≤ y) :
    segIter (φ :: φs) x y = ∫ u in x..y, φ u * segIter φs u y := by
  induction φs using List.reverseRecOn generalizing x y with
  | nil =>
    simp only [segIter, List.foldl_cons, List.foldl_nil, segStep_eq_integral, one_mul, mul_one]
  | append_singleton mid ψ ih =>
    have hmid_c : ∀ f ∈ mid, ContinuousOn f (Set.Icc 0 1) :=
      fun f hf ↦ hφs f (List.mem_append_left _ hf)
    have hψ_c : ContinuousOn ψ (Set.Icc 0 1) :=
      hφs ψ (List.mem_append_right _ (List.mem_singleton_self ψ))
    rw [← List.cons_append, segIter, List.foldl_append, List.foldl_cons, List.foldl_nil,
      segStep_eq_integral]
    change (∫ t in x..y, segIter (φ :: mid) x t * ψ t) = _
    let G : ℝ → ℝ → ℂ := fun u t ↦ if u < t then φ u * (segIter mid u t * ψ t) else 0
    have hlhs : (∫ t in x..y, segIter (φ :: mid) x t * ψ t) =
        ∫ t in x..y, ∫ u in x..y, G u t := by
      rw [intervalIntegral.integral_of_le hxy, integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le hxy, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.trans ht.1.le, ht.2.le.trans hy.2⟩
      rw [ih hmid_c hx ht_cc ht.1.le, ← intervalIntegral.integral_mul_const,
        intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le hxy, integral_Ioc_eq_integral_Ioo]
      have hind := setIntegral_indicator (μ := volume) (s := Set.Ioo x y) (t := Set.Ioo x t)
        (f := fun u ↦ φ u * segIter mid u t * ψ t) measurableSet_Ioo
      rw [Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo_right ht.2.le)] at hind
      refine hind.symm.trans (setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_)
      have hu_ioo : u ∈ Set.Ioo x y := hu
      dsimp only [G]
      by_cases hut : u < t
      · rw [Set.indicator_of_mem (show u ∈ Set.Ioo x t from ⟨hu_ioo.1, hut⟩)]
        simp [hut, mul_assoc]
      · rw [Set.indicator_of_notMem (fun h : u ∈ Set.Ioo x t ↦ hut h.2)]
        simp [hut]
    have hrhs : (∫ u in x..y, φ u * segIter (mid ++ [ψ]) u y) =
        ∫ u in x..y, ∫ t in x..y, G u t := by
      rw [intervalIntegral.integral_of_le hxy, integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le hxy, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      rw [segIter, List.foldl_append, List.foldl_cons, List.foldl_nil, segStep_eq_integral]
      change φ u * (∫ t in u..y, segIter mid u t * ψ t) = _
      rw [← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le hu.2.le, integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le hxy, integral_Ioc_eq_integral_Ioo]
      have hind := setIntegral_indicator (μ := volume) (s := Set.Ioo x y) (t := Set.Ioo u y)
        (f := fun t ↦ φ u * (segIter mid u t * ψ t)) measurableSet_Ioo
      rw [Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo_left hu.1.le)] at hind
      refine hind.symm.trans (setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_)
      have ht_ioo : t ∈ Set.Ioo x y := ht
      dsimp only [G]
      by_cases hut : u < t
      · rw [Set.indicator_of_mem (show t ∈ Set.Ioo u y from ⟨hut, ht_ioo.2⟩)]
        simp [hut]
      · rw [Set.indicator_of_notMem (fun h : t ∈ Set.Ioo u y ↦ hut h.1)]
        simp [hut]
    have hG_int : IntegrableOn G.uncurry (uIoc x y ×ˢ uIoc x y) := by
      rw [Set.uIoc_of_le hxy]
      let H : ℝ × ℝ → ℂ := fun p ↦ φ p.1 * (segIter mid p.1 p.2 * ψ p.2)
      have hH_c : ContinuousOn H (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
        (hφ.comp continuous_fst.continuousOn
          fun p (hp : p ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1) ↦ hp.1).mul
          ((continuousOn_segIter_prod hmid_c).mul
            (hψ_c.comp continuous_snd.continuousOn
              fun p (hp : p ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1) ↦ hp.2))
      have hH_int : IntegrableOn H (Set.Ioc x y ×ˢ Set.Ioc x y) :=
        (hH_c.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc hx.1 hy.2))
            (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc hx.1 hy.2)))
      exact (hH_int.indicator (measurableSet_lt measurable_fst measurable_snd)).congr_fun
        (fun p _ ↦ by dsimp only [Function.uncurry, G, H]; simp [Set.indicator_apply])
        (measurableSet_Ioc.prod measurableSet_Ioc)
    rw [hlhs, hrhs, intervalIntegral_intervalIntegral_swap hG_int]

private lemma segIter_eq_segIterRight (φs : List (ℝ → ℂ))
    (hφs : ∀ φ ∈ φs, ContinuousOn φ (Set.Icc 0 1))
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hxy : x ≤ y) :
    segIter φs x y = segIterRight φs x y := by
  induction φs generalizing x y with
  | nil => rfl
  | cons φ rest ih =>
    rw [segIter_cons (hφs φ List.mem_cons_self)
        (fun f hf ↦ hφs f (List.mem_cons_of_mem φ hf)) hx hy hxy,
      segIterRight, intervalIntegral.integral_of_le hxy, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hxy, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
      rw [ih (fun f hf ↦ hφs f (List.mem_cons_of_mem φ hf))
        ⟨hx.1.trans hu.1.le, hu.2.le.trans hy.2⟩ hy hu.2.le]

private lemma segIter_reverse_comp_sub (φs : List (ℝ → ℂ)) (x y : ℝ) :
    segIter (φs.reverse.map fun φ u ↦ φ (1 - u)) (1 - y) (1 - x) =
      segIterRight φs x y := by
  induction φs generalizing x y with
  | nil => rfl
  | cons φ rest ih =>
    simp only [List.reverse_cons, List.map_append, List.map_singleton, segIter,
      List.foldl_append, List.foldl_cons, List.foldl_nil, segStep_eq_integral, segIterRight]
    change (∫ t in (1 - y)..(1 - x),
      segIter (rest.reverse.map fun ψ u ↦ ψ (1 - u)) (1 - y) t * φ (1 - t)) = _
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun s ↦ segIter (rest.reverse.map fun ψ u ↦ ψ (1 - u)) (1 - y) (1 - s) * φ s) (1 : ℝ)
      (a := 1 - y) (b := 1 - x)
    simp only [sub_sub_cancel] at hcomp
    rw [hcomp]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [ih s y, mul_comm]

private lemma foldl_pathIntStep_eq_segIter (a b : ℂ) (fs : List (ℂ → ℂ)) (v : ℝ) :
    (fs.foldl (fun g f ↦ pathIntStep a f g) (fun _ ↦ 1)) (a + (v : ℂ) * (b - a)) =
      segIter (fs.map fun f u ↦ f (a + (u : ℂ) * (b - a)) * (b - a)) 0 v := by
  suffices hgen : ∀ (g : ℂ → ℂ) (G : ℝ → ℂ),
      (∀ w : ℝ, g (a + (w : ℂ) * (b - a)) = G w) →
      ∀ v : ℝ, (fs.foldl (fun h f ↦ pathIntStep a f h) g) (a + (v : ℂ) * (b - a)) =
        ((fs.map fun f u ↦ f (a + (u : ℂ) * (b - a)) * (b - a)).foldl
          (fun h φ ↦ segStep φ h 0) G) v from
    hgen (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ rfl) v
  induction fs with
  | nil => exact fun _ _ h v ↦ h v
  | cons f rest ih =>
    intro g G hG v
    simp only [List.foldl_cons, List.map_cons]
    refine ih (pathIntStep a f g) (segStep (fun u ↦ f (a + (u : ℂ) * (b - a)) * (b - a)) G 0)
      (fun w ↦ ?_) v
    simp only [pathIntStep_def, segStep, zero_add, sub_zero]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have harg : a + (u : ℂ) * (a + (w : ℂ) * (b - a) - a) =
        a + (((u * w : ℝ) : ℂ)) * (b - a) := by push_cast; ring
    rw [harg, hG (u * w)]; push_cast; ring

/-- Path reversal identity for straight-line iterated integrals: if every $1$-form in `fs` is
continuous on `segment ℝ a b`, reversing `fs` and pulling back via $t \mapsto a + b - t$
preserves the iterated integral from $a$ to $b$. -/
theorem iteratedIntegral_reverse {a b : ℂ} {fs : List (ℂ → ℂ)}
    (hfs : ∀ f ∈ fs, ContinuousOn f (segment ℝ a b)) :
    iteratedIntegral a b fs =
      iteratedIntegral a b (fs.reverse.map fun f t ↦ f (a + b - t)) := by
  let φs : List (ℝ → ℂ) := fs.map fun f u ↦ f (a + (u : ℂ) * (b - a)) * (b - a)
  have hφs_c : ∀ φ ∈ φs, ContinuousOn φ (Set.Icc 0 1) := by
    intro φ hφ
    rcases List.mem_map.mp hφ with ⟨f, hf, rfl⟩
    refine ((hfs f hf).comp (by fun_prop) fun u hu ↦ ?_).mul continuousOn_const
    rw [segment_eq_image']; exact ⟨u, hu, by simp [Complex.real_smul]⟩
  have hlhs : iteratedIntegral a b fs = segIter φs 0 1 := by
    simpa only [Complex.ofReal_one, one_mul, add_sub_cancel, iteratedIntegral_def] using
      foldl_pathIntStep_eq_segIter a b fs 1
  have hrhs : iteratedIntegral a b (fs.reverse.map fun f t ↦ f (a + b - t)) =
      segIter (φs.reverse.map fun φ u ↦ φ (1 - u)) 0 1 := by
    have h := foldl_pathIntStep_eq_segIter a b (fs.reverse.map fun f t ↦ f (a + b - t)) 1
    simp only [Complex.ofReal_one, one_mul, add_sub_cancel] at h
    rw [iteratedIntegral_def, h]
    congr 1
    simp only [φs, List.map_reverse, List.map_map]
    refine congrArg List.reverse (List.map_congr_left fun f _ ↦ funext fun u ↦ ?_)
    simp only [Function.comp_apply]
    congr 1; congr 1; push_cast; ring
  rw [hlhs, hrhs, segIter_eq_segIterRight φs hφs_c ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    zero_le_one]
  simpa only [sub_self, sub_zero] using (segIter_reverse_comp_sub φs 0 1).symm

end PathReversal

section SingleVariableMPL

/-- Canonical complex $1$-form $\omega_0(t) = \frac{1}{t}$. -/
noncomputable def invForm : ℂ → ℂ := fun t ↦ 1 / t

/-- Explicit definition of `MultipleZeta.invForm`. -/
theorem invForm_def : invForm = fun t : ℂ ↦ 1 / t := rfl

@[simp, grind =] theorem invForm_apply (t : ℂ) : invForm t = 1 / t := rfl

/-- Canonical complex $1$-form $\omega_\sigma(t) = \frac{\sigma}{1 - \sigma t}$. -/
noncomputable def oneSubForm (σ : ℂ) : ℂ → ℂ := fun t ↦ σ / (1 - σ * t)

/-- Explicit definition of `MultipleZeta.oneSubForm`. -/
theorem oneSubForm_def (σ : ℂ) : oneSubForm σ = fun t : ℂ ↦ σ / (1 - σ * t) := rfl

@[simp, grind =] theorem oneSubForm_apply (σ t : ℂ) : oneSubForm σ t = σ / (1 - σ * t) := rfl

/-- Block of $k$ complex $1$-forms $\bigl[\frac{\sigma}{1 - \sigma t}, \frac{1}{t}, \dots,
\frac{1}{t}\bigr]$ (`oneSubForm σ` followed by $k - 1$ copies of `invForm`). -/
noncomputable def mplBlockForms (k : ℕ) (σ : ℂ) : List (ℂ → ℂ) :=
  oneSubForm σ :: List.replicate (k - 1) invForm

/-- Explicit definition of `MultipleZeta.mplBlockForms`. -/
theorem mplBlockForms_def (k : ℕ) (σ : ℂ) :
    mplBlockForms k σ = oneSubForm σ :: List.replicate (k - 1) invForm := rfl

@[simp] theorem mplBlockForms_one (σ : ℂ) : mplBlockForms 1 σ = [oneSubForm σ] := rfl

/-- Canonical $1$-form word for the single-variable multiple polylogarithm $\mathrm{Li}_k(x)$,
concatenating `mplBlockForms kj 1` in reverse index order `k.reverse`. -/
noncomputable def singleMplForms (k : List ℕ) : List (ℂ → ℂ) :=
  (k.reverse.map fun kj ↦ mplBlockForms kj 1).flatten

/-- Explicit definition of `MultipleZeta.singleMplForms`. -/
theorem singleMplForms_def (k : List ℕ) :
    singleMplForms k = (k.reverse.map fun kj ↦ mplBlockForms kj 1).flatten := rfl

@[simp, grind =] theorem singleMplForms_nil : singleMplForms [] = [] := rfl

@[simp] theorem singleMplForms_singleton (a : ℕ) :
    singleMplForms [a] = mplBlockForms a 1 := by simp [singleMplForms_def]

/-- Prepending $a$ to $k$ appends `mplBlockForms a 1` at the outer end of `singleMplForms`. -/
theorem singleMplForms_cons (a : ℕ) (k : List ℕ) :
    singleMplForms (a :: k) = singleMplForms k ++ mplBlockForms a 1 := by
  simp [singleMplForms_def]

/-- Concrete non-vacuity witness: $\int_0^1 1\,dt\,1\,dt = \frac{1}{2}$. -/
theorem iteratedIntegral_zero_one_pair_const :
    iteratedIntegral 0 1 [fun _ ↦ 1, fun _ ↦ 1] = 1 / 2 := by
  have h1 : pathIntStep 0 (fun _ ↦ 1) (fun _ ↦ 1) = fun z : ℂ ↦ z := by
    ext z
    simpa only [pow_zero, pow_one, Nat.cast_zero, zero_add, div_one] using pathIntStep_zero_pow 0 z
  have h2 := pathIntStep_zero_pow 1 1
  norm_num at h2
  rw [iteratedIntegral_def, List.foldl_cons, List.foldl_cons, List.foldl_nil, h1, ← h2,
    pathIntStep_def, pathIntStep_def]
  exact intervalIntegral.integral_congr fun u _ ↦ by ring

/-- Concrete non-vacuity witness: $\int_0^{1/2} \frac{dt}{1 - t} = -\log(1/2)$. -/
theorem iteratedIntegral_zero_oneHalf_oneSubForm :
    iteratedIntegral 0 (1 / 2 : ℂ) [oneSubForm 1] = -Complex.log (1 / 2 : ℂ) := by
  have hreal : iteratedIntegral 0 (1 / 2 : ℂ) [oneSubForm 1] =
      ((∫ t in (0 : ℝ)..(1 / 2 : ℝ), (1 - t)⁻¹ : ℝ) : ℂ) := by
    have h := iteratedIntegral_real_concat 0 (1 / 2) [] (oneSubForm 1)
    rw [List.nil_append, Complex.ofReal_zero,
      show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by push_cast; rfl] at h
    rw [h, ← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) (1 / 2),
      HasDerivAt (fun t : ℝ ↦ -Real.log (1 - t)) ((1 - u)⁻¹) u := fun u hu ↦ by
    rw [Set.uIcc_of_le (by norm_num)] at hu
    exact (((Real.hasDerivAt_log (by linarith [hu.2] : 1 - u ≠ 0)).comp u
      ((hasDerivAt_id u).const_sub 1)).neg).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun u : ℝ ↦ (1 - u)⁻¹) volume 0 (1 / 2) :=
    ((continuousOn_const.sub continuousOn_id).inv₀ fun u hu ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hu; dsimp; linarith [hu.2]).intervalIntegrable
  rw [hreal, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num
  simpa using Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 1 / 2)

end SingleVariableMPL

end MultipleZeta
