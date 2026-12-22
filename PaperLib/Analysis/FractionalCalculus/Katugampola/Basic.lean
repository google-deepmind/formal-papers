module

public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative

/-!
# Hadamard and Katugampola Fractional Integrals and Weighted $X_c^p$ Spaces

Develops left- and right-sided Hadamard fractional integrals, logarithmic-weighted Lebesgue spaces
$X_c^p(a, b)$, and left- and right-sided Katugampola fractional integrals on real normed and Banach
spaces $E$ inside `namespace MeasureTheory.Katugampola`:

- Left- and right-sided Hadamard integrals `hadamardIntegral`, `hadamardIntegralRight` and
  integrability predicates `HadamardIntegrable`, `HadamardIntegrableRight`, with algebraic/locality
  APIs, log-exponential reductions to `MeasureTheory.riemannLiouvilleIntegral` and
  `MeasureTheory.riemannLiouvilleIntegralRight`, compact-interval continuity integrability,
  constant evaluation, and `[Nontrivial]` witnesses;
- Weighted spaces $X_c^p(a, b)$ via `xcpMeasure`, `xcpENorm`, `xcpNorm`, and `MemXcp`, including
  exact integral and essential-supremum norm formulas and the isometric identification
  $X_{1/p}^p(a, b) = L^p(a, b)$ (with $X_0^\infty(a, b) = L^\infty(a, b)$);
- Left- and right-sided Katugampola integrals `katugampolaIntegral`, `katugampolaIntegralRight` and
  integrability predicates `KatugampolaIntegrable`, `KatugampolaIntegrableRight`, kernel rewrites,
  algebraic/locality APIs, power-substitution reductions to Riemann–Liouville operators for
  $\rho > 0$, $\rho = 1$ specializations, constant/power rules, and `[Nontrivial]` witnesses.

## Main declarations

All declarations below reside in `namespace MeasureTheory.Katugampola`:
- Hadamard: `hadamardIntegral`, `hadamardIntegralRight`, `HadamardIntegrable`,
  `HadamardIntegrableRight`, `ContinuousOn.hadamardIntegrable`,
  `ContinuousOn.hadamardIntegrableRight`
- Weighted $X_c^p$: `xcpMeasure`, `xcpENorm`, `xcpNorm`, `MemXcp`, `xcpNorm_eq_integral_rpow`,
  `xcpNorm_eq_essSup`, `memXcp_inv_iff_memLp`, `xcpNorm_inv_eq_eLpNorm_toReal`
- Katugampola: `katugampolaIntegral`, `katugampolaIntegralRight`, `KatugampolaIntegrable`,
  `KatugampolaIntegrableRight`, `katugampolaIntegrable_iff_riemannLiouvilleIntegrable`,
  `katugampolaIntegral_eq_riemannLiouvilleIntegral`,
  `katugampolaIntegral_comp_rpow_eq_riemannLiouvilleIntegral`,
  `katugampolaIntegrableRight_iff_riemannLiouvilleIntegrableRight`,
  `katugampolaIntegralRight_eq_riemannLiouvilleIntegralRight`,
  `katugampolaIntegralRight_comp_rpow_eq_riemannLiouvilleIntegralRight`,
  `ContinuousOn.katugampolaIntegrable`, `ContinuousOn.katugampolaIntegrableRight`,
  `katugampolaIntegral_one_eq_riemannLiouvilleIntegral`, `katugampolaIntegral_const`,
  `katugampolaIntegralRight_const`

## References

* Peter Olamide Olanipekun, *Fractional Integral Estimates of Hermite-Hadamard type in Global
  Nonpositive Curvature Spaces*, arXiv:2404.09400 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory.Katugampola

private lemma kernel_int_const_smul' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (k : ℝ → ℝ) (c : ℝ) (f : ℝ → E) :
    (∫ t in Ioo a b, k t • (c • f t)) = c • ∫ t in Ioo a b, k t • f t := by
  rw [← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ smul_comm _ c _

/-! ### Left- and Right-Sided Hadamard Fractional Integrals -/

section Hadamard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left-sided Hadamard fractional integral of order $\alpha$ anchored at $a$:
$(\mathcal{H}_{a^+}^\alpha f)(x) =
\int_{(a, x)} \frac{(\log(x / t))^{\alpha - 1}}{\Gamma(\alpha) t} f(t)\,\mathrm{d}t$. -/
noncomputable def hadamardIntegral (α a : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  ∫ t in Ioo a x, ((Real.log (x / t)) ^ (α - 1) / (Real.Gamma α * t)) • f t

/-- Definitional unfolding of `MeasureTheory.Katugampola.hadamardIntegral`. -/
lemma hadamardIntegral_def (α a : ℝ) (f : ℝ → E) (x : ℝ) :
    hadamardIntegral α a f x =
      ∫ t in Ioo a x, ((Real.log (x / t)) ^ (α - 1) / (Real.Gamma α * t)) • f t := by
  rw [hadamardIntegral]

/-- Integrability predicate for `MeasureTheory.Katugampola.hadamardIntegral`. -/
def HadamardIntegrable (α a : ℝ) (f : ℝ → E) (x : ℝ) : Prop :=
  IntegrableOn (fun t ↦ ((Real.log (x / t)) ^ (α - 1) / (Real.Gamma α * t)) • f t) (Ioo a x)

@[simp, grind =] theorem hadamardIntegrable_iff {α a : ℝ} {f : ℝ → E} {x : ℝ} :
    HadamardIntegrable α a f x ↔
      IntegrableOn (fun t ↦ ((Real.log (x / t)) ^ (α - 1) / (Real.Gamma α * t)) • f t)
        (Ioo a x) := by rw [HadamardIntegrable]

/-- Right-sided Hadamard fractional integral of order $\alpha$ anchored at $b$:
$(\mathcal{H}_{b^-}^\alpha f)(x) =
\int_{(x, b)} \frac{(\log(t / x))^{\alpha - 1}}{\Gamma(\alpha) t} f(t)\,\mathrm{d}t$. -/
noncomputable def hadamardIntegralRight (α b : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  ∫ t in Ioo x b, ((Real.log (t / x)) ^ (α - 1) / (Real.Gamma α * t)) • f t

/-- Definitional unfolding of `MeasureTheory.Katugampola.hadamardIntegralRight`. -/
lemma hadamardIntegralRight_def (α b : ℝ) (f : ℝ → E) (x : ℝ) :
    hadamardIntegralRight α b f x =
      ∫ t in Ioo x b, ((Real.log (t / x)) ^ (α - 1) / (Real.Gamma α * t)) • f t := by
  rw [hadamardIntegralRight]

/-- Integrability predicate for `MeasureTheory.Katugampola.hadamardIntegralRight`. -/
def HadamardIntegrableRight (α b : ℝ) (f : ℝ → E) (x : ℝ) : Prop :=
  IntegrableOn (fun t ↦ ((Real.log (t / x)) ^ (α - 1) / (Real.Gamma α * t)) • f t) (Ioo x b)

@[simp, grind =] theorem hadamardIntegrableRight_iff {α b : ℝ} {f : ℝ → E} {x : ℝ} :
    HadamardIntegrableRight α b f x ↔
      IntegrableOn (fun t ↦ ((Real.log (t / x)) ^ (α - 1) / (Real.Gamma α * t)) • f t)
        (Ioo x b) := by rw [HadamardIntegrableRight]

/-- Whenever $x \le a$, every function is vacuously left-sided Hadamard integrable. -/
theorem hadamardIntegrable_of_le {α a x : ℝ} (h : x ≤ a) (f : ℝ → E) :
    HadamardIntegrable α a f x := by
  rw [hadamardIntegrable_iff, Ioo_eq_empty_of_le h]; exact integrableOn_empty

/-- Whenever $x \le a$, `hadamardIntegral α a f x = 0`. -/
@[grind =] theorem hadamardIntegral_of_le {α a x : ℝ} (h : x ≤ a) (f : ℝ → E) :
    hadamardIntegral α a f x = 0 := by
  rw [hadamardIntegral_def, Ioo_eq_empty_of_le h, setIntegral_empty]

@[simp, grind =] theorem hadamardIntegral_same (α a : ℝ) (f : ℝ → E) :
    hadamardIntegral α a f a = 0 := hadamardIntegral_of_le le_rfl f

/-- The zero function is left-sided Hadamard integrable everywhere. -/
theorem hadamardIntegrable_zero (α a x : ℝ) : HadamardIntegrable α a (0 : ℝ → E) x := by
  simp [hadamardIntegrable_iff]

/-- `HadamardIntegrable` is closed under negation. -/
theorem HadamardIntegrable.neg {α a x : ℝ} {f : ℝ → E} (hf : HadamardIntegrable α a f x) :
    HadamardIntegrable α a (-f) x := by
  rw [hadamardIntegrable_iff] at hf ⊢; simp_rw [Pi.neg_apply, smul_neg]; exact hf.neg

/-- `HadamardIntegrable` is closed under real scalar multiplication. -/
theorem HadamardIntegrable.smul {α a x : ℝ} {f : ℝ → E} (c : ℝ)
    (hf : HadamardIntegrable α a f x) : HadamardIntegrable α a (c • f) x := by
  rw [hadamardIntegrable_iff] at hf ⊢; simp_rw [Pi.smul_apply, smul_comm _ c]; exact hf.smul c

/-- `HadamardIntegrable` is closed under addition. -/
theorem HadamardIntegrable.add {α a x : ℝ} {f g : ℝ → E}
    (hf : HadamardIntegrable α a f x) (hg : HadamardIntegrable α a g x) :
    HadamardIntegrable α a (f + g) x := by
  rw [hadamardIntegrable_iff] at hf hg ⊢; simp_rw [Pi.add_apply, smul_add]; exact hf.add hg

/-- `HadamardIntegrable` is closed under subtraction. -/
theorem HadamardIntegrable.sub {α a x : ℝ} {f g : ℝ → E}
    (hf : HadamardIntegrable α a f x) (hg : HadamardIntegrable α a g x) :
    HadamardIntegrable α a (f - g) x := by
  rw [hadamardIntegrable_iff] at hf hg ⊢; simp_rw [Pi.sub_apply, smul_sub]; exact hf.sub hg

@[simp, grind =] theorem hadamardIntegral_zero (α a x : ℝ) :
    hadamardIntegral α a (0 : ℝ → E) x = 0 := by simp [hadamardIntegral_def]

@[simp, grind =] theorem hadamardIntegral_neg (α a : ℝ) (f : ℝ → E) (x : ℝ) :
    hadamardIntegral α a (-f) x = -hadamardIntegral α a f x := by
  simp [hadamardIntegral_def, integral_neg]

@[simp, grind =] theorem hadamardIntegral_const_smul (α a c : ℝ) (f : ℝ → E) (x : ℝ) :
    hadamardIntegral α a (c • f) x = c • hadamardIntegral α a f x := by
  simp only [hadamardIntegral_def, Pi.smul_apply, kernel_int_const_smul']

/-- Additivity of `hadamardIntegral` on Hadamard-integrable functions. -/
theorem hadamardIntegral_add {α a x : ℝ} {f g : ℝ → E} (hf : HadamardIntegrable α a f x)
    (hg : HadamardIntegrable α a g x) :
    hadamardIntegral α a (f + g) x = hadamardIntegral α a f x + hadamardIntegral α a g x := by
  simp only [hadamardIntegral_def, Pi.add_apply, smul_add]; exact integral_add hf hg

/-- Subtractivity of `hadamardIntegral` on Hadamard-integrable functions. -/
theorem hadamardIntegral_sub {α a x : ℝ} {f g : ℝ → E} (hf : HadamardIntegrable α a f x)
    (hg : HadamardIntegrable α a g x) :
    hadamardIntegral α a (f - g) x = hadamardIntegral α a f x - hadamardIntegral α a g x := by
  simp only [hadamardIntegral_def, Pi.sub_apply, smul_sub]; exact integral_sub hf hg

/-- `hadamardIntegral α a f x` depends only on `f` on `Set.Ioo a x`. -/
theorem hadamardIntegral_congr {α a x : ℝ} {f g : ℝ → E} (h : EqOn f g (Ioo a x)) :
    hadamardIntegral α a f x = hadamardIntegral α a g x :=
  setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [h ht]

/-- For $\alpha > 0$ and $a \ge 0$, `hadamardIntegral` preserves nonnegativity on $(a, x)$. -/
theorem hadamardIntegral_nonneg {α a x : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (ha : 0 ≤ a) (hf : ∀ t ∈ Ioo a x, 0 ≤ f t) : 0 ≤ hadamardIntegral α a f x := by
  refine setIntegral_nonneg measurableSet_Ioo fun t ht ↦ ?_
  have ht_pos : 0 < t := ha.trans_lt ht.1
  have hlog : 0 < Real.log (x / t) := Real.log_pos ((one_lt_div ht_pos).mpr ht.2)
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hft : 0 ≤ f t := hf t ht
  rw [smul_eq_mul]; positivity

/-- For $\alpha > 0$ and $a \ge 0$, `hadamardIntegral` is monotone on $(a, x)$. -/
theorem hadamardIntegral_mono_on {α a x : ℝ} {f g : ℝ → ℝ}
    (hα : 0 < α) (ha : 0 ≤ a) (hf : HadamardIntegrable α a f x) (hg : HadamardIntegrable α a g x)
    (hfg : ∀ t ∈ Ioo a x, f t ≤ g t) : hadamardIntegral α a f x ≤ hadamardIntegral α a g x := by
  rw [← sub_nonneg, ← hadamardIntegral_sub hg hf]
  exact hadamardIntegral_nonneg hα ha fun t ht ↦ sub_nonneg.mpr (hfg t ht)

/-- Whenever $b \le x$, every function is vacuously right-sided Hadamard integrable. -/
theorem hadamardIntegrableRight_of_le {α b x : ℝ} (h : b ≤ x) (f : ℝ → E) :
    HadamardIntegrableRight α b f x := by
  rw [hadamardIntegrableRight_iff, Ioo_eq_empty_of_le h]; exact integrableOn_empty

/-- Whenever $b \le x$, `hadamardIntegralRight α b f x = 0`. -/
@[grind =] theorem hadamardIntegralRight_of_le {α b x : ℝ} (h : b ≤ x) (f : ℝ → E) :
    hadamardIntegralRight α b f x = 0 := by
  rw [hadamardIntegralRight_def, Ioo_eq_empty_of_le h, setIntegral_empty]

@[simp, grind =] theorem hadamardIntegralRight_same (α b : ℝ) (f : ℝ → E) :
    hadamardIntegralRight α b f b = 0 := hadamardIntegralRight_of_le le_rfl f

/-- The zero function is right-sided Hadamard integrable everywhere. -/
theorem hadamardIntegrableRight_zero (α b x : ℝ) :
    HadamardIntegrableRight α b (0 : ℝ → E) x := by simp [hadamardIntegrableRight_iff]

/-- `HadamardIntegrableRight` is closed under negation. -/
theorem HadamardIntegrableRight.neg {α b x : ℝ} {f : ℝ → E}
    (hf : HadamardIntegrableRight α b f x) : HadamardIntegrableRight α b (-f) x := by
  rw [hadamardIntegrableRight_iff] at hf ⊢; simp_rw [Pi.neg_apply, smul_neg]; exact hf.neg

/-- `HadamardIntegrableRight` is closed under real scalar multiplication. -/
theorem HadamardIntegrableRight.smul {α b x : ℝ} {f : ℝ → E} (c : ℝ)
    (hf : HadamardIntegrableRight α b f x) : HadamardIntegrableRight α b (c • f) x := by
  rw [hadamardIntegrableRight_iff] at hf ⊢; simp_rw [Pi.smul_apply, smul_comm _ c]
  exact hf.smul c

/-- `HadamardIntegrableRight` is closed under addition. -/
theorem HadamardIntegrableRight.add {α b x : ℝ} {f g : ℝ → E}
    (hf : HadamardIntegrableRight α b f x) (hg : HadamardIntegrableRight α b g x) :
    HadamardIntegrableRight α b (f + g) x := by
  rw [hadamardIntegrableRight_iff] at hf hg ⊢; simp_rw [Pi.add_apply, smul_add]; exact hf.add hg

/-- `HadamardIntegrableRight` is closed under subtraction. -/
theorem HadamardIntegrableRight.sub {α b x : ℝ} {f g : ℝ → E}
    (hf : HadamardIntegrableRight α b f x) (hg : HadamardIntegrableRight α b g x) :
    HadamardIntegrableRight α b (f - g) x := by
  rw [hadamardIntegrableRight_iff] at hf hg ⊢; simp_rw [Pi.sub_apply, smul_sub]; exact hf.sub hg

@[simp, grind =] theorem hadamardIntegralRight_zero (α b x : ℝ) :
    hadamardIntegralRight α b (0 : ℝ → E) x = 0 := by simp [hadamardIntegralRight_def]

@[simp, grind =] theorem hadamardIntegralRight_neg (α b : ℝ) (f : ℝ → E) (x : ℝ) :
    hadamardIntegralRight α b (-f) x = -hadamardIntegralRight α b f x := by
  simp [hadamardIntegralRight_def, integral_neg]

@[simp, grind =] theorem hadamardIntegralRight_const_smul (α b c : ℝ) (f : ℝ → E) (x : ℝ) :
    hadamardIntegralRight α b (c • f) x = c • hadamardIntegralRight α b f x := by
  simp only [hadamardIntegralRight_def, Pi.smul_apply, kernel_int_const_smul']

/-- Additivity of `hadamardIntegralRight` on right-Hadamard-integrable functions. -/
theorem hadamardIntegralRight_add {α b x : ℝ} {f g : ℝ → E}
    (hf : HadamardIntegrableRight α b f x) (hg : HadamardIntegrableRight α b g x) :
    hadamardIntegralRight α b (f + g) x =
      hadamardIntegralRight α b f x + hadamardIntegralRight α b g x := by
  simp only [hadamardIntegralRight_def, Pi.add_apply, smul_add]; exact integral_add hf hg

/-- Subtractivity of `hadamardIntegralRight` on right-Hadamard-integrable functions. -/
theorem hadamardIntegralRight_sub {α b x : ℝ} {f g : ℝ → E}
    (hf : HadamardIntegrableRight α b f x) (hg : HadamardIntegrableRight α b g x) :
    hadamardIntegralRight α b (f - g) x =
      hadamardIntegralRight α b f x - hadamardIntegralRight α b g x := by
  simp only [hadamardIntegralRight_def, Pi.sub_apply, smul_sub]; exact integral_sub hf hg

/-- `hadamardIntegralRight α b f x` depends only on `f` on `Set.Ioo x b`. -/
theorem hadamardIntegralRight_congr {α b x : ℝ} {f g : ℝ → E} (h : EqOn f g (Ioo x b)) :
    hadamardIntegralRight α b f x = hadamardIntegralRight α b g x :=
  setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [h ht]

/-- For $\alpha > 0$ and $x \ge 0$, `hadamardIntegralRight` preserves nonnegativity on $(x, b)$. -/
theorem hadamardIntegralRight_nonneg {α b x : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (hx : 0 ≤ x) (hf : ∀ t ∈ Ioo x b, 0 ≤ f t) :
    0 ≤ hadamardIntegralRight α b f x := by
  refine setIntegral_nonneg measurableSet_Ioo fun t ht ↦ ?_
  have ht_pos : 0 < t := hx.trans_lt ht.1
  have hlog : 0 ≤ Real.log (t / x) := hx.eq_or_lt.elim (fun h ↦ by simp [← h]) fun hx_pos ↦
    (Real.log_pos ((one_lt_div hx_pos).mpr ht.1)).le
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hft : 0 ≤ f t := hf t ht
  rw [smul_eq_mul]; positivity

/-- For $\alpha > 0$ and $x \ge 0$, `hadamardIntegralRight` is monotone on $(x, b)$. -/
theorem hadamardIntegralRight_mono_on {α b x : ℝ} {f g : ℝ → ℝ}
    (hα : 0 < α) (hx : 0 ≤ x)
    (hf : HadamardIntegrableRight α b f x) (hg : HadamardIntegrableRight α b g x)
    (hfg : ∀ t ∈ Ioo x b, f t ≤ g t) :
    hadamardIntegralRight α b f x ≤ hadamardIntegralRight α b g x := by
  rw [← sub_nonneg, ← hadamardIntegralRight_sub hg hf]
  exact hadamardIntegralRight_nonneg hα hx fun t ht ↦ sub_nonneg.mpr (hfg t ht)

private lemma exp_image_Ioo_log {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Real.exp '' Ioo (Real.log p) (Real.log q) = Ioo p q := by
  ext t; refine ⟨fun ⟨u, hu, hut⟩ ↦ ?_, fun ht ↦ ?_⟩
  · subst hut
    exact ⟨by simpa [Real.exp_log hp] using Real.exp_lt_exp.mpr hu.1,
      by simpa [Real.exp_log hq] using Real.exp_lt_exp.mpr hu.2⟩
  · exact ⟨Real.log t, ⟨Real.log_lt_log hp ht.1, Real.log_lt_log (hp.trans ht.1) ht.2⟩,
      Real.exp_log (hp.trans ht.1)⟩

/-- Log-exponential integrability reduction for `HadamardIntegrable` ($a > 0$, $x > 0$). -/
theorem hadamardIntegrable_iff_riemannLiouvilleIntegrable {α a x : ℝ} (ha : 0 < a) (hx : 0 < x)
    (f : ℝ → E) :
    HadamardIntegrable α a f x ↔
      RiemannLiouvilleIntegrable α (Real.log a) (fun u ↦ f (Real.exp u)) (Real.log x) := by
  rw [hadamardIntegrable_iff, riemannLiouvilleIntegrable_iff, ← exp_image_Ioo_log ha hx,
    integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo
      (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) (Real.exp_monotone.monotoneOn _)]
  refine integrableOn_congr_fun (fun u _ ↦ by
    rw [smul_smul, Real.log_div hx.ne' (Real.exp_pos u).ne', Real.log_exp]; congr 1
    field_simp [(Real.exp_pos u).ne']) measurableSet_Ioo

/-- Log-exponential reduction for `hadamardIntegral` ($a > 0$, $x > 0$). -/
theorem hadamardIntegral_eq_riemannLiouvilleIntegral {α a x : ℝ} (ha : 0 < a) (hx : 0 < x)
    (f : ℝ → E) :
    hadamardIntegral α a f x =
      riemannLiouvilleIntegral α (Real.log a) (fun u ↦ f (Real.exp u)) (Real.log x) := by
  rw [hadamardIntegral_def, riemannLiouvilleIntegral_def, ← exp_image_Ioo_log ha hx,
    integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo
      (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) (Real.exp_monotone.monotoneOn _)]
  exact setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by
    rw [smul_smul, Real.log_div hx.ne' (Real.exp_pos u).ne', Real.log_exp]; congr 1
    field_simp [(Real.exp_pos u).ne']

/-- Log-exponential integrability reduction for `HadamardIntegrableRight` ($x > 0$, $b > 0$). -/
theorem hadamardIntegrableRight_iff_riemannLiouvilleIntegrableRight {α b x : ℝ}
    (hx : 0 < x) (hb : 0 < b) (f : ℝ → E) :
    HadamardIntegrableRight α b f x ↔
      RiemannLiouvilleIntegrableRight α (Real.log b) (fun u ↦ f (Real.exp u)) (Real.log x) := by
  rw [hadamardIntegrableRight_iff, riemannLiouvilleIntegrableRight_iff, ← exp_image_Ioo_log hx hb,
    integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo
      (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) (Real.exp_monotone.monotoneOn _)]
  exact integrableOn_congr_fun (fun u _ ↦ by
    rw [smul_smul, Real.log_div (Real.exp_pos u).ne' hx.ne', Real.log_exp]; congr 1
    field_simp [(Real.exp_pos u).ne']) measurableSet_Ioo

/-- Log-exponential reduction for `hadamardIntegralRight` ($x > 0$, $b > 0$). -/
theorem hadamardIntegralRight_eq_riemannLiouvilleIntegralRight {α b x : ℝ}
    (hx : 0 < x) (hb : 0 < b) (f : ℝ → E) :
    hadamardIntegralRight α b f x =
      riemannLiouvilleIntegralRight α (Real.log b) (fun u ↦ f (Real.exp u)) (Real.log x) := by
  rw [hadamardIntegralRight_def, riemannLiouvilleIntegralRight_def, ← exp_image_Ioo_log hx hb,
    integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo
      (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) (Real.exp_monotone.monotoneOn _)]
  exact setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by
    rw [smul_smul, Real.log_div (Real.exp_pos u).ne' hx.ne', Real.log_exp]; congr 1
    field_simp [(Real.exp_pos u).ne']

/-- For $\alpha > 0$ and $a > 0$, continuous functions on $[a, x]$ are Hadamard integrable. -/
theorem ContinuousOn.hadamardIntegrable {α a x : ℝ} {f : ℝ → E} (hα : 0 < α) (ha : 0 < a)
    (hf : ContinuousOn f (Icc a x)) : HadamardIntegrable α a f x := by
  rcases le_or_gt x a with hle | hlt
  · exact hadamardIntegrable_of_le hle f
  · have hx : 0 < x := ha.trans hlt
    rw [hadamardIntegrable_iff_riemannLiouvilleIntegrable ha hx]
    refine ContinuousOn.riemannLiouvilleIntegrable hα
      (hf.comp Real.continuous_exp.continuousOn fun u hu ↦
        ⟨by simpa [Real.exp_log ha] using Real.exp_le_exp.mpr hu.1,
         by simpa [Real.exp_log hx] using Real.exp_le_exp.mpr hu.2⟩)

/-- For $\alpha > 0$ and $x > 0$, continuous functions on $[x, b]$ are right-Hadamard
integrable. -/
theorem ContinuousOn.hadamardIntegrableRight {α b x : ℝ} {f : ℝ → E} (hα : 0 < α) (hx : 0 < x)
    (hf : ContinuousOn f (Icc x b)) : HadamardIntegrableRight α b f x := by
  rcases le_or_gt b x with hle | hlt
  · exact hadamardIntegrableRight_of_le hle f
  · have hb : 0 < b := hx.trans hlt
    rw [hadamardIntegrableRight_iff_riemannLiouvilleIntegrableRight hx hb,
      riemannLiouvilleIntegrableRight_iff_left_comp_sub α (Real.log x) (Real.log b),
      add_sub_cancel_left]
    refine ContinuousOn.riemannLiouvilleIntegrable hα (hf.comp
      (Real.continuous_exp.continuousOn.comp (continuousOn_const.sub continuousOn_id)
        (mapsTo_univ _ _)) fun s hs ↦ ?_)
    have hm : Real.log x + Real.log b - s ∈ Icc (Real.log x) (Real.log b) :=
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    exact ⟨by simpa [Real.exp_log hx] using Real.exp_le_exp.mpr hm.1,
      by simpa [Real.exp_log hb] using Real.exp_le_exp.mpr hm.2⟩

/-- Constant evaluation of `hadamardIntegral` on a Banach space ($\alpha > 0$, $0 < a \le x$). -/
theorem hadamardIntegral_const [CompleteSpace E] {α a x : ℝ} (hα : 0 < α) (ha : 0 < a)
    (hax : a ≤ x) (c : E) :
    hadamardIntegral α a (fun _ ↦ c) x =
      ((Real.log (x / a)) ^ α / Real.Gamma (α + 1)) • c := by
  have hx : 0 < x := ha.trans_le hax
  rw [hadamardIntegral_eq_riemannLiouvilleIntegral ha hx,
    riemannLiouvilleIntegral_const hα (Real.log_le_log ha hax) c, ← Real.log_div hx.ne' ha.ne']

/-- Positive non-vacuity witness for `HadamardIntegrable` ($\alpha > 0$, $a > 0$). -/
theorem exists_hadamardIntegrable [Nontrivial E] {α a x : ℝ} (hα : 0 < α) (ha : 0 < a) :
    ∃ f : ℝ → E, f ≠ 0 ∧ HadamardIntegrable α a f x := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact ⟨fun _ ↦ v, fun h ↦ hv (congrFun h 0),
    ContinuousOn.hadamardIntegrable hα ha continuousOn_const⟩

/-- Negative non-tautology witness for `HadamardIntegrable` ($\alpha > 0$, $0 < a < x$). -/
theorem exists_not_hadamardIntegrable [Nontrivial E] {α a x : ℝ} (hα : 0 < α) (ha : 0 < a)
    (hax : a < x) : ∃ f : ℝ → E, ¬ HadamardIntegrable α a f x := by
  obtain ⟨g, hg⟩ := exists_not_riemannLiouvilleIntegrable (E := E) hα (Real.log_lt_log ha hax)
  refine ⟨fun t ↦ g (Real.log t), fun h ↦ hg ?_⟩
  rw [hadamardIntegrable_iff_riemannLiouvilleIntegrable ha (ha.trans hax)] at h
  simpa [Real.log_exp] using h

/-- Positive non-vacuity witness for `HadamardIntegrableRight` ($\alpha > 0$, $x > 0$). -/
theorem exists_hadamardIntegrableRight [Nontrivial E] {α b x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    ∃ f : ℝ → E, f ≠ 0 ∧ HadamardIntegrableRight α b f x := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact ⟨fun _ ↦ v, fun h ↦ hv (congrFun h 0),
    ContinuousOn.hadamardIntegrableRight hα hx continuousOn_const⟩

/-- Negative non-tautology witness for `HadamardIntegrableRight` ($\alpha > 0$, $0 < x < b$). -/
theorem exists_not_hadamardIntegrableRight [Nontrivial E] {α b x : ℝ} (hα : 0 < α) (hx : 0 < x)
    (hxb : x < b) : ∃ f : ℝ → E, ¬ HadamardIntegrableRight α b f x := by
  obtain ⟨g, hg⟩ := exists_not_riemannLiouvilleIntegrableRight (E := E) hα (Real.log_lt_log hx hxb)
  refine ⟨fun t ↦ g (Real.log t), fun h ↦ hg ?_⟩
  rw [hadamardIntegrableRight_iff_riemannLiouvilleIntegrableRight hx (hx.trans hxb),
    riemannLiouvilleIntegrableRight_iff] at h
  rw [riemannLiouvilleIntegrableRight_iff]
  exact h.congr_fun (fun u _ ↦ by dsimp only; rw [Real.log_exp]) measurableSet_Ioo

end Hadamard

/-! ### Weighted Space $X_c^p(a, b)$ -/

section XcpSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Logarithmic-weighted measure $\mathrm{d}t / t$ restricted to $(a, b)$. -/
noncomputable def xcpMeasure (a b : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo a b)).withDensity (fun t ↦ ENNReal.ofReal t⁻¹)

/-- Definitional unfolding of `MeasureTheory.Katugampola.xcpMeasure`. -/
lemma xcpMeasure_def (a b : ℝ) :
    xcpMeasure a b = (volume.restrict (Ioo a b)).withDensity (fun t ↦ ENNReal.ofReal t⁻¹) := by
  rw [xcpMeasure]

instance instSigmaFiniteXcpMeasure (a b : ℝ) : SigmaFinite (xcpMeasure a b) := by
  rw [xcpMeasure_def]; exact inferInstance

/-- Extended $X_c^p(a, b)$ seminorm $\|t \mapsto t^c \bullet f(t)\|_{L^p(\mathrm{d}t/t)}$. -/
noncomputable def xcpENorm (c : ℝ) (p : ℝ≥0∞) (a b : ℝ) (f : ℝ → E) : ℝ≥0∞ :=
  eLpNorm (fun t ↦ (t ^ c) • f t) p (xcpMeasure a b)

/-- Definitional unfolding of `MeasureTheory.Katugampola.xcpENorm`. -/
lemma xcpENorm_def (c : ℝ) (p : ℝ≥0∞) (a b : ℝ) (f : ℝ → E) :
    xcpENorm c p a b f = eLpNorm (fun t ↦ (t ^ c) • f t) p (xcpMeasure a b) := by rw [xcpENorm]

/-- Real-valued $X_c^p(a, b)$ norm `(xcpENorm c p a b f).toReal`. -/
noncomputable def xcpNorm (c : ℝ) (p : ℝ≥0∞) (a b : ℝ) (f : ℝ → E) : ℝ :=
  (xcpENorm c p a b f).toReal

/-- Definitional unfolding of `MeasureTheory.Katugampola.xcpNorm`. -/
lemma xcpNorm_def (c : ℝ) (p : ℝ≥0∞) (a b : ℝ) (f : ℝ → E) :
    xcpNorm c p a b f = (xcpENorm c p a b f).toReal := by rw [xcpNorm]

/-- Membership predicate for the weighted space $X_c^p(a, b)$. -/
def MemXcp (c : ℝ) (p : ℝ≥0∞) (a b : ℝ) (f : ℝ → E) : Prop :=
  AEStronglyMeasurable f (volume.restrict (Ioo a b)) ∧ xcpENorm c p a b f < ⊤

@[simp, grind =] theorem memXcp_iff {c : ℝ} {p : ℝ≥0∞} {a b : ℝ} {f : ℝ → E} :
    MemXcp c p a b f ↔
      AEStronglyMeasurable f (volume.restrict (Ioo a b)) ∧ xcpENorm c p a b f < ⊤ := by
  rw [MemXcp]

@[simp, grind =] theorem xcpMeasure_of_le {a b : ℝ} (h : b ≤ a) : xcpMeasure a b = 0 := by
  rw [xcpMeasure_def, Ioo_eq_empty_of_le h, Measure.restrict_empty, withDensity_zero_left]

@[grind =] theorem xcpENorm_of_le {c : ℝ} {p : ℝ≥0∞} {a b : ℝ} (h : b ≤ a) (f : ℝ → E) :
    xcpENorm c p a b f = 0 := by rw [xcpENorm_def, xcpMeasure_of_le h, eLpNorm_measure_zero]

@[grind =] theorem xcpNorm_of_le {c : ℝ} {p : ℝ≥0∞} {a b : ℝ} (h : b ≤ a) (f : ℝ → E) :
    xcpNorm c p a b f = 0 := by rw [xcpNorm_def, xcpENorm_of_le h, ENNReal.toReal_zero]

/-- Whenever $b \le a$, every function belongs vacuously to $X_c^p(a, b)$. -/
theorem memXcp_of_le {c : ℝ} {p : ℝ≥0∞} {a b : ℝ} (h : b ≤ a) (f : ℝ → E) :
    MemXcp c p a b f := by
  rw [memXcp_iff, Ioo_eq_empty_of_le h, Measure.restrict_empty]
  exact ⟨aestronglyMeasurable_zero_measure f, by rw [xcpENorm_of_le h]; exact ENNReal.zero_lt_top⟩

/-- `xcpMeasure a b` is absolutely continuous with respect to `volume.restrict (Ioo a b)`. -/
theorem xcpMeasure_absolutelyContinuous (a b : ℝ) :
    xcpMeasure a b ≪ volume.restrict (Ioo a b) := by
  rw [xcpMeasure_def]; exact withDensity_absolutelyContinuous _ _

/-- For $a \ge 0$, `volume.restrict (Ioo a b)` is absolutely continuous with respect to
`xcpMeasure a b`. -/
theorem volume_restrict_absolutelyContinuous_xcpMeasure {a b : ℝ} (ha : 0 ≤ a) :
    volume.restrict (Ioo a b) ≪ xcpMeasure a b := by
  rw [xcpMeasure_def]
  refine withDensity_absolutelyContinuous'
    (ENNReal.continuous_ofReal.measurable.comp measurable_inv).aemeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr (ha.trans_lt ht.1))).ne'

/-- For $a \ge 0$, almost-everywhere predicates coincide for `xcpMeasure a b` and
`volume.restrict (Ioo a b)`. -/
theorem ae_xcpMeasure_iff {a b : ℝ} (ha : 0 ≤ a) {P : ℝ → Prop} :
    (∀ᵐ t ∂xcpMeasure a b, P t) ↔ ∀ᵐ t ∂volume.restrict (Ioo a b), P t :=
  ⟨fun h ↦ (volume_restrict_absolutelyContinuous_xcpMeasure ha).ae_le h,
    fun h ↦ (xcpMeasure_absolutelyContinuous a b).ae_le h⟩

/-- For $a \ge 0$, `xcpMeasure` integrability reduces to $\mathrm{d}t / t$-integrability on
$(a, b)$. -/
theorem integrable_xcpMeasure_iff {a b : ℝ} (ha : 0 ≤ a) {g : ℝ → E} :
    Integrable g (xcpMeasure a b) ↔ IntegrableOn (fun t ↦ t⁻¹ • g t) (Ioo a b) := by
  rw [xcpMeasure_def, integrable_withDensity_iff_integrable_smul'
    (f := fun t : ℝ ↦ ENNReal.ofReal t⁻¹)
    (ENNReal.continuous_ofReal.measurable.comp measurable_inv)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (ha.trans_lt ht.1).le)]

/-- For $a \ge 0$, `xcpMeasure` Bochner integrals convert to weighted integrals on $(a, b)$. -/
theorem integral_xcpMeasure_eq {a b : ℝ} (ha : 0 ≤ a) (g : ℝ → E) :
    ∫ t, g t ∂xcpMeasure a b = ∫ t in Ioo a b, t⁻¹ • g t := by
  rw [xcpMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (f := fun t : ℝ ↦ ENNReal.ofReal t⁻¹)
    (ENNReal.continuous_ofReal.measurable.comp measurable_inv)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (ha.trans_lt ht.1).le)]

/-- For $a \ge 0$, `AEStronglyMeasurable (fun t ↦ (t ^ c) • f t) (xcpMeasure a b)` is equivalent
to `AEStronglyMeasurable f (volume.restrict (Ioo a b))`. -/
theorem aestronglyMeasurable_xcpMeasure_iff {c a b : ℝ} (ha : 0 ≤ a) {f : ℝ → E} :
    AEStronglyMeasurable (fun t ↦ (t ^ c) • f t) (xcpMeasure a b) ↔
      AEStronglyMeasurable f (volume.restrict (Ioo a b)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ (measurable_id.pow_const c).aestronglyMeasurable.smul
    (h.mono_ac (xcpMeasure_absolutelyContinuous a b))⟩
  have hmul : AEStronglyMeasurable (fun t ↦ (t ^ (-c)) • ((t ^ c) • f t))
      (volume.restrict (Ioo a b)) :=
    (measurable_id.pow_const (-c)).aestronglyMeasurable.smul
      (h.mono_ac (volume_restrict_absolutelyContinuous_xcpMeasure ha))
  refine hmul.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [smul_smul, ← Real.rpow_add (ha.trans_lt ht.1), neg_add_cancel, Real.rpow_zero, one_smul]

/-- For $a \ge 0$ and $p \ne 0$, `MemXcp c p a b f` is equivalent to
`MemLp (fun t ↦ (t ^ c) • f t) p (xcpMeasure a b)`. -/
theorem memXcp_iff_memLp {c : ℝ} {p : ℝ≥0∞} {a b : ℝ} (ha : 0 ≤ a) (hp : p ≠ 0) {f : ℝ → E} :
    MemXcp c p a b f ↔ MemLp (fun t ↦ (t ^ c) • f t) p (xcpMeasure a b) := by
  rw [memXcp_iff, memLp_iff_eLpNorm_of_ne_zero hp, xcpENorm_def]
  exact ⟨fun h ↦ h.2, fun h ↦
    ⟨(aestronglyMeasurable_xcpMeasure_iff ha).mp (aestronglyMeasurable_of_eLpNorm_ne_top h.ne), h⟩⟩

/-- `xcpNorm` is always nonnegative. -/
theorem xcpNorm_nonneg (c : ℝ) (p : ℝ≥0∞) (a b : ℝ) (f : ℝ → E) : 0 ≤ xcpNorm c p a b f :=
  ENNReal.toReal_nonneg

@[simp, grind =] theorem xcpENorm_zero (c : ℝ) (p : ℝ≥0∞) (a b : ℝ) :
    xcpENorm c p a b (0 : ℝ → E) = 0 := by simp [xcpENorm_def]

@[simp, grind =] theorem xcpNorm_zero (c : ℝ) (p : ℝ≥0∞) (a b : ℝ) :
    xcpNorm c p a b (0 : ℝ → E) = 0 := by simp [xcpNorm_def]

/-- The zero function belongs to $X_c^p(a, b)$. -/
theorem memXcp_zero (c : ℝ) (p : ℝ≥0∞) (a b : ℝ) : MemXcp c p a b (0 : ℝ → E) :=
  ⟨aestronglyMeasurable_zero, by simp⟩

@[simp, grind =] theorem xcpENorm_neg (c : ℝ) (p : ℝ≥0∞) (a b : ℝ) (f : ℝ → E) :
    xcpENorm c p a b (-f) = xcpENorm c p a b f := by
  rw [xcpENorm_def, xcpENorm_def, show (fun t ↦ (t ^ c) • (-f) t) = -(fun t ↦ (t ^ c) • f t)
    from funext fun _ ↦ smul_neg _ _, eLpNorm_neg]

@[simp, grind =] theorem xcpNorm_neg (c : ℝ) (p : ℝ≥0∞) (a b : ℝ) (f : ℝ → E) :
    xcpNorm c p a b (-f) = xcpNorm c p a b f := by simp [xcpNorm_def]

/-- `MemXcp` is closed under negation. -/
theorem MemXcp.neg {c : ℝ} {p : ℝ≥0∞} {a b : ℝ} {f : ℝ → E} (hf : MemXcp c p a b f) :
    MemXcp c p a b (-f) := ⟨hf.1.neg, by simpa using hf.2⟩

/-- `xcpENorm` scales by `‖k‖ₑ` under scalar multiplication. -/
theorem xcpENorm_const_smul (c : ℝ) (p : ℝ≥0∞) (a b k : ℝ) (f : ℝ → E) :
    xcpENorm c p a b (k • f) = ‖k‖ₑ * xcpENorm c p a b f := by
  rw [xcpENorm_def, xcpENorm_def, show (fun t ↦ (t ^ c) • (k • f) t) =
    k • (fun t ↦ (t ^ c) • f t) from funext fun _ ↦ smul_comm _ k _, eLpNorm_const_smul]

/-- `xcpNorm` scales by `|k|` under scalar multiplication. -/
theorem xcpNorm_const_smul (c : ℝ) (p : ℝ≥0∞) (a b k : ℝ) (f : ℝ → E) :
    xcpNorm c p a b (k • f) = |k| * xcpNorm c p a b f := by
  rw [xcpNorm_def, xcpENorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
    ENNReal.toReal_ofReal (abs_nonneg k), xcpNorm_def]

/-- `MemXcp` is closed under real scalar multiplication. -/
theorem MemXcp.const_smul {c : ℝ} {p : ℝ≥0∞} {a b : ℝ} {f : ℝ → E} (k : ℝ)
    (hf : MemXcp c p a b f) : MemXcp c p a b (k • f) :=
  ⟨hf.1.const_smul k, by rw [xcpENorm_const_smul]; exact ENNReal.mul_lt_top (by simp) hf.2⟩

/-- Triangle inequality for `xcpENorm` when $1 \le p$ and $a \ge 0$. -/
theorem xcpENorm_add_le {c : ℝ} {p : ℝ≥0∞} {a b : ℝ} {f g : ℝ → E}
    (ha : 0 ≤ a) (hp : 1 ≤ p) (hf : AEStronglyMeasurable f (volume.restrict (Ioo a b)))
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo a b))) :
    xcpENorm c p a b (f + g) ≤ xcpENorm c p a b f + xcpENorm c p a b g := by
  let _ := (aestronglyMeasurable_xcpMeasure_iff (c := c) ha).mpr hf
  let _ := (aestronglyMeasurable_xcpMeasure_iff (c := c) ha).mpr hg
  rw [xcpENorm_def, xcpENorm_def, xcpENorm_def,
    show (fun t ↦ (t ^ c) • (f + g) t) =
      (fun t ↦ (t ^ c) • f t) + (fun t ↦ (t ^ c) • g t) from funext fun _ ↦ smul_add _ _ _]
  exact eLpNorm_add_le hp

/-- Triangle inequality for `xcpNorm` when $1 \le p$ and $a \ge 0$. -/
theorem xcpNorm_add_le {c : ℝ} {p : ℝ≥0∞} {a b : ℝ} {f g : ℝ → E}
    (ha : 0 ≤ a) (hp : 1 ≤ p) (hf : MemXcp c p a b f) (hg : MemXcp c p a b g) :
    xcpNorm c p a b (f + g) ≤ xcpNorm c p a b f + xcpNorm c p a b g := by
  rw [xcpNorm_def, xcpNorm_def, xcpNorm_def, ← ENNReal.toReal_add hf.2.ne hg.2.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.2.ne, hg.2.ne⟩)
    (xcpENorm_add_le ha hp hf.1 hg.1)

/-- `MemXcp` is closed under addition when $a \ge 0$. -/
theorem MemXcp.add {c : ℝ} {p : ℝ≥0∞} {a b : ℝ} {f g : ℝ → E}
    (ha : 0 ≤ a) (hf : MemXcp c p a b f) (hg : MemXcp c p a b g) : MemXcp c p a b (f + g) := by
  rcases eq_or_ne p 0 with rfl | hp
  · refine ⟨hf.1.add hg.1, ?_⟩
    rw [xcpENorm_def,
      eLpNorm_exponent_zero ((aestronglyMeasurable_xcpMeasure_iff ha).mpr (hf.1.add hg.1))]
    exact ENNReal.zero_lt_top
  · rw [memXcp_iff_memLp ha hp] at hf hg ⊢
    rw [show (fun t ↦ (t ^ c) • (f + g) t) =
      (fun t ↦ (t ^ c) • f t) + (fun t ↦ (t ^ c) • g t) from funext fun _ ↦ smul_add _ _ _]
    exact hf.add hg

/-- `MemXcp` is closed under subtraction when $a \ge 0$. -/
theorem MemXcp.sub {c : ℝ} {p : ℝ≥0∞} {a b : ℝ} {f g : ℝ → E}
    (ha : 0 ≤ a) (hf : MemXcp c p a b f) (hg : MemXcp c p a b g) : MemXcp c p a b (f - g) := by
  simpa [sub_eq_add_neg] using hf.add ha hg.neg

/-- `xcpENorm` depends only on the a.e. equivalence class on `Ioo a b`. -/
theorem xcpENorm_congr_ae {c : ℝ} {p : ℝ≥0∞} {a b : ℝ} {f g : ℝ → E}
    (h : f =ᵐ[volume.restrict (Ioo a b)] g) : xcpENorm c p a b f = xcpENorm c p a b g := by
  rw [xcpENorm_def, xcpENorm_def]
  refine eLpNorm_congr_ae ?_
  filter_upwards [(xcpMeasure_absolutelyContinuous a b).ae_le h] with t ht
  rw [ht]

/-- `xcpNorm` depends only on the a.e. equivalence class on `Ioo a b`. -/
theorem xcpNorm_congr_ae {c : ℝ} {p : ℝ≥0∞} {a b : ℝ} {f g : ℝ → E}
    (h : f =ᵐ[volume.restrict (Ioo a b)] g) : xcpNorm c p a b f = xcpNorm c p a b g := by
  simp only [xcpNorm_def, xcpENorm_congr_ae h]

/-- `MemXcp` is invariant under a.e. equality on `Ioo a b`. -/
theorem MemXcp.congr_ae {c : ℝ} {p : ℝ≥0∞} {a b : ℝ} {f g : ℝ → E}
    (hf : MemXcp c p a b f) (h : f =ᵐ[volume.restrict (Ioo a b)] g) : MemXcp c p a b g :=
  ⟨hf.1.congr h, by rw [← xcpENorm_congr_ae h]; exact hf.2⟩

private lemma lintegral_enorm_rpow_smul_eq {c a b q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q)
    {f : ℝ → E} (hgm : AEStronglyMeasurable (fun t ↦ (t ^ c) • f t) (xcpMeasure a b)) :
    ∫⁻ t, ‖(t ^ c) • f t‖ₑ ^ q ∂xcpMeasure a b =
      ∫⁻ t in Ioo a b, ‖(t ^ c * ‖f t‖) ^ q / t‖ₑ := by
  have hmeas_d : AEMeasurable (fun t : ℝ ↦ ENNReal.ofReal t⁻¹) (volume.restrict (Ioo a b)) :=
    (ENNReal.continuous_ofReal.measurable.comp measurable_inv).aemeasurable
  rw [xcpMeasure_def, lintegral_withDensity_eq_lintegral_mul₀' hmeas_d (hgm.eNorm.pow_const q)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht_pos : 0 < t := ha.trans_lt ht.1
  rw [Pi.mul_apply, Real.eNorm_of_nonneg (by positivity), eNorm_smul,
    Real.eNorm_of_nonneg (Real.rpow_pos_of_pos ht_pos c).le,
    ENNReal.mul_rpow_of_nonneg _ _ hq, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht_pos c),
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.rpow_pos_of_pos ht_pos c).le _),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr ht_pos.le),
    ← Real.mul_rpow (Real.rpow_pos_of_pos ht_pos c).le (norm_nonneg _), mul_comm t⁻¹,
    ← div_eq_mul_inv]

/-- For $a \ge 0$ and $0 < p < \infty$, `MemXcp c p a b f` is equivalent to a.e. strong
measurability together with integrability of $t \mapsto (t^c \|f(t)\|)^p / t$ on $(a, b)$. -/
theorem memXcp_iff_integrableOn_rpow {c a b : ℝ} {p : ℝ≥0∞} {f : ℝ → E}
    (ha : 0 ≤ a) (hp : 0 < p.toReal) :
    MemXcp c p a b f ↔
      AEStronglyMeasurable f (volume.restrict (Ioo a b)) ∧
        IntegrableOn (fun t ↦ (t ^ c * ‖f t‖) ^ p.toReal / t) (Ioo a b) := by
  obtain ⟨hp0, hp_top⟩ := ENNReal.toReal_pos_iff.mp hp
  refine ⟨fun ⟨hf_m, hf_lt⟩ ↦ ⟨hf_m, ?_⟩, fun ⟨hf_m, hf_int⟩ ↦ ⟨hf_m, ?_⟩⟩
  · have hgm := (aestronglyMeasurable_xcpMeasure_iff (c := c) ha).mpr hf_m
    have hlin : ∫⁻ t, ‖(t ^ c) • f t‖ₑ ^ p.toReal ∂xcpMeasure a b < ⊤ :=
      lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0.ne' hp_top.ne hf_lt
    rw [lintegral_enorm_rpow_smul_eq ha hp.le hgm] at hlin
    exact ⟨((((measurable_id.pow_const c).aemeasurable.mul hf_m.norm.aemeasurable).pow_const
      p.toReal).div measurable_id.aemeasurable).aestronglyMeasurable, hlin⟩
  · have hgm := (aestronglyMeasurable_xcpMeasure_iff (c := c) ha).mpr hf_m
    rw [xcpENorm_def, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0.ne' hp_top.ne hgm,
      lintegral_enorm_rpow_smul_eq ha hp.le hgm]
    exact hf_int.2

/-- Exact integral formula for `xcpNorm` when $a \ge 0$, $a \le b$, and
$0 < p.\mathrm{toReal} < \infty$:
$\|f\|_{X_c^p(a, b)} = \left(\int_{(a, b)} \frac{(t^c \|f(t)\|)^p}{t}\,\mathrm{d}t\right)^{1/p}$. -/
theorem xcpNorm_eq_integral_rpow {c a b : ℝ} {p : ℝ≥0∞} {f : ℝ → E}
    (ha : 0 ≤ a) (hab : a ≤ b) (hp : 0 < p.toReal) (hf : MemXcp c p a b f) :
    xcpNorm c p a b f =
      (∫ t in Ioo a b, (t ^ c * ‖f t‖) ^ p.toReal / t) ^ (1 / p.toReal) := by
  let _ := hab
  obtain ⟨hp0, hp_top⟩ := ENNReal.toReal_pos_iff.mp hp
  have hgm := (aestronglyMeasurable_xcpMeasure_iff (c := c) ha).mpr hf.1
  have hint := ((memXcp_iff_integrableOn_rpow ha hp).mp hf).2
  have hI_nn : 0 ≤ ∫ t in Ioo a b, (t ^ c * ‖f t‖) ^ p.toReal / t :=
    setIntegral_nonneg measurableSet_Ioo fun t ht ↦ by have ht_pos := ha.trans_lt ht.1; positivity
  have hlin_eq : ∫⁻ t, ‖(t ^ c) • f t‖ₑ ^ p.toReal ∂xcpMeasure a b =
      ENNReal.ofReal (∫ t in Ioo a b, (t ^ c * ‖f t‖) ^ p.toReal / t) := by
    rw [lintegral_enorm_rpow_smul_eq ha hp.le hgm, ofReal_integral_eq_lintegral_ofReal hint
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have ht_pos := ha.trans_lt ht.1; positivity)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.eNorm_of_nonneg (by have ht_pos := ha.trans_lt ht.1; positivity)]
  rw [xcpNorm_def, xcpENorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0.ne' hp_top.ne hgm,
    hlin_eq, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hI_nn]

/-- Product-power form of `xcpNorm_eq_integral_rpow`:
$\|f\|_{X_c^p(a, b)} = \left(\int_{(a, b)} t^{c p - 1} \|f(t)\|^p\,\mathrm{d}t\right)^{1/p}$. -/
theorem xcpNorm_eq_integral_rpow_mul {c a b : ℝ} {p : ℝ≥0∞} {f : ℝ → E}
    (ha : 0 ≤ a) (hab : a ≤ b) (hp : 0 < p.toReal) (hf : MemXcp c p a b f) :
    xcpNorm c p a b f =
      (∫ t in Ioo a b, t ^ (c * p.toReal - 1) * ‖f t‖ ^ p.toReal) ^ (1 / p.toReal) := by
  rw [xcpNorm_eq_integral_rpow ha hab hp hf]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have ht_pos : 0 < t := ha.trans_lt ht.1
  rw [Real.mul_rpow (Real.rpow_pos_of_pos ht_pos c).le (norm_nonneg _), ← Real.rpow_mul ht_pos.le,
    div_eq_mul_inv, ← Real.rpow_neg_one, mul_right_comm, ← Real.rpow_add ht_pos, ← sub_eq_add_neg]

/-- Exact essential-supremum formula for `xcpNorm` at $p = \infty$ when $0 < a \le b$ and
$f \in X_c^\infty(a, b)$. -/
theorem xcpNorm_eq_essSup {c a b : ℝ} {f : ℝ → E}
    (ha : 0 < a) (hab : a ≤ b) (hf : MemXcp c ⊤ a b f) :
    xcpNorm c ⊤ a b f = essSup (fun t ↦ t ^ c * ‖f t‖) (volume.restrict (Ioo a b)) := by
  let _ := hab
  have ha0 : 0 ≤ a := ha.le
  have hgm := (aestronglyMeasurable_xcpMeasure_iff (c := c) ha0).mpr hf.1
  have hlt : xcpENorm c ⊤ a b f < ⊤ := hf.2
  rw [xcpENorm_def, eLpNorm_exponent_top hgm] at hlt
  have hle_ae : ∀ᵐ t ∂xcpMeasure a b, ‖(t ^ c) • f t‖ₑ ≤
      essSup (fun s ↦ ‖(s ^ c) • f s‖ₑ) (xcpMeasure a b) := ENNReal.ae_le_essSup _
  have hbdd : IsBoundedUnder (· ≤ ·) (ae (xcpMeasure a b))
      (fun t ↦ (‖(t ^ c) • f t‖ₑ).toReal) :=
    ⟨(essSup (fun s ↦ ‖(s ^ c) • f s‖ₑ) (xcpMeasure a b)).toReal,
      hle_ae.mono fun _ ht ↦ ENNReal.toReal_mono hlt.ne ht⟩
  have hae_eq : ae (xcpMeasure a b) = ae (volume.restrict (Ioo a b)) :=
    le_antisymm
      (Measure.ae_le_iff_absolutelyContinuous.mpr (xcpMeasure_absolutelyContinuous a b))
      (Measure.ae_le_iff_absolutelyContinuous.mpr
        (volume_restrict_absolutelyContinuous_xcpMeasure ha0))
  have hnorm_ae : (fun t ↦ (‖(t ^ c) • f t‖ₑ).toReal) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ t ^ c * ‖f t‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos (ha.trans ht.1) c)]
  rw [xcpNorm_def, xcpENorm_def, eLpNorm_exponent_top hgm, eLpNormEssSup_eq_essSup_eNorm,
    ENNReal.toReal_essSup (Eventually.of_forall fun _ ↦ eNorm_ne_top) hbdd, essSup, hae_eq]
  exact essSup_congr_ae hnorm_ae

/-- Extended norm equality for the isometric identification $X_{1/p}^p(a, b) = L^p(a, b)$
(with $0^{-1} = 0$ at $p = \infty$) when $a \ge 0$. -/
theorem xcpENorm_inv_eq_eLpNorm {p : ℝ≥0∞} {a b : ℝ} (ha : 0 ≤ a) (f : ℝ → E) :
    xcpENorm (p.toReal⁻¹) p a b f = eLpNorm f p (volume.restrict (Ioo a b)) := by
  by_cases hf_m : AEStronglyMeasurable f (volume.restrict (Ioo a b))
  · have hgm := (aestronglyMeasurable_xcpMeasure_iff (c := p.toReal⁻¹) ha).mpr hf_m
    rcases eq_or_ne p 0 with rfl | hp0
    · simp only [xcpENorm_def, ENNReal.toReal_zero, inv_zero, Real.rpow_zero, one_smul] at hgm ⊢
      simp [hf_m, hgm]
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · have hae_eq : ae (xcpMeasure a b) = ae (volume.restrict (Ioo a b)) :=
        le_antisymm
          (Measure.ae_le_iff_absolutelyContinuous.mpr (xcpMeasure_absolutelyContinuous a b))
          (Measure.ae_le_iff_absolutelyContinuous.mpr
            (volume_restrict_absolutelyContinuous_xcpMeasure ha))
      simp only [xcpENorm_def, ENNReal.toReal_top, inv_zero, Real.rpow_zero, one_smul] at hgm ⊢
      rw [eLpNorm_exponent_top hgm, eLpNorm_exponent_top hf_m, eLpNormEssSup_eq_essSup_eNorm,
        eLpNormEssSup_eq_essSup_eNorm, essSup, essSup, hae_eq]
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
      have hmeas_d : AEMeasurable (fun t : ℝ ↦ ENNReal.ofReal t⁻¹) (volume.restrict (Ioo a b)) :=
        (ENNReal.continuous_ofReal.measurable.comp measurable_inv).aemeasurable
      rw [xcpENorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hgm,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf_m]
      congr 1
      rw [xcpMeasure_def, lintegral_withDensity_eq_lintegral_mul₀' hmeas_d
        (hgm.eNorm.pow_const p.toReal)]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht_pos : 0 < t := ha.trans_lt ht.1
      rw [Pi.mul_apply, eNorm_smul, Real.eNorm_of_nonneg (Real.rpow_pos_of_pos ht_pos _).le,
        ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← mul_assoc,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht_pos _),
        Real.rpow_inv_rpow ht_pos.le hp_pos.ne',
        ← ENNReal.ofReal_mul (inv_nonneg.mpr ht_pos.le), inv_mul_cancel₀ ht_pos.ne',
        ENNReal.ofReal_one, one_mul]
  · have hngm : ¬ AEStronglyMeasurable (fun t ↦ (t ^ p.toReal⁻¹) • f t) (xcpMeasure a b) := by
      rwa [aestronglyMeasurable_xcpMeasure_iff ha]
    rw [xcpENorm_def, eLpNorm_of_not_aestronglyMeasurable hngm,
      eLpNorm_of_not_aestronglyMeasurable hf_m]

/-- Membership equivalence $f \in X_{1/p}^p(a, b) \iff f \in L^p(a, b)$ when $a \ge 0$. -/
theorem memXcp_inv_iff_memLp {p : ℝ≥0∞} {a b : ℝ} (ha : 0 ≤ a) (f : ℝ → E) :
    MemXcp (p.toReal⁻¹) p a b f ↔ MemLp f p (volume.restrict (Ioo a b)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
  rw [memXcp_iff, memLp_iff_eLpNorm_of_isFiniteMeasure, xcpENorm_inv_eq_eLpNorm ha]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨aestronglyMeasurable_of_eLpNorm_ne_top h.ne, h⟩⟩

/-- Real norm equality $\|f\|_{X_{1/p}^p(a, b)} = \|f\|_{L^p(a, b)}$ when $a \ge 0$. -/
theorem xcpNorm_inv_eq_eLpNorm_toReal {p : ℝ≥0∞} {a b : ℝ} (ha : 0 ≤ a) (f : ℝ → E) :
    xcpNorm (p.toReal⁻¹) p a b f = (eLpNorm f p (volume.restrict (Ioo a b))).toReal := by
  rw [xcpNorm_def, xcpENorm_inv_eq_eLpNorm ha]

/-- Membership equivalence $f \in X_0^\infty(a, b) \iff f \in L^\infty(a, b)$ when $a \ge 0$. -/
theorem memXcp_zero_top_iff_memLp {a b : ℝ} (ha : 0 ≤ a) (f : ℝ → E) :
    MemXcp 0 ⊤ a b f ↔ MemLp f ⊤ (volume.restrict (Ioo a b)) := by
  simpa using memXcp_inv_iff_memLp (p := ⊤) ha f

/-- Real norm equality $\|f\|_{X_0^\infty(a, b)} = \|f\|_{L^\infty(a, b)}$ when $a \ge 0$. -/
theorem xcpNorm_zero_top_eq_eLpNorm_toReal {a b : ℝ} (ha : 0 ≤ a) (f : ℝ → E) :
    xcpNorm 0 ⊤ a b f = (eLpNorm f ⊤ (volume.restrict (Ioo a b))).toReal := by
  simpa using xcpNorm_inv_eq_eLpNorm_toReal (p := ⊤) ha f

/-- For $0 < a$, every function continuous on $[a, b]$ belongs to $X_c^p(a, b)$. -/
theorem ContinuousOn.memXcp {c a b : ℝ} {p : ℝ≥0∞} {f : ℝ → E}
    (ha : 0 < a) (hf : ContinuousOn f (Icc a b)) : MemXcp c p a b f := by
  rcases le_or_gt b a with hle | hlt
  · exact memXcp_of_le hle f
  · have hmeas : AEStronglyMeasurable f (volume.restrict (Ioo a b)) :=
      (hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
    refine ⟨hmeas, ?_⟩
    have hpow : ContinuousOn (fun t : ℝ ↦ t ^ c) (Icc a b) :=
      continuousOn_id.rpow_const fun t ht ↦ Or.inl (ha.trans_le ht.1).ne'
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hpow.smul hf)
    have hbound : ∀ᵐ t ∂xcpMeasure a b, ‖(t ^ c) • f t‖ₑ ≤ ENNReal.ofReal M := by
      filter_upwards [(xcpMeasure_absolutelyContinuous a b).ae_le
        (ae_restrict_mem measurableSet_Ioo)] with t ht
      rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
      exact ENNReal.ofReal_le_ofReal (hM t (Ioo_subset_Icc_self ht))
    have hxcp_fin : xcpMeasure a b univ < ⊤ := by
      rw [xcpMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      calc ∫⁻ t in Ioo a b, ENNReal.ofReal t⁻¹
          ≤ ∫⁻ _ in Ioo a b, ENNReal.ofReal a⁻¹ := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            exact ENNReal.ofReal_le_ofReal (inv_anti₀ ha ht.1.le)
        _ = ENNReal.ofReal a⁻¹ * volume (Ioo a b) := setLIntegral_const _ _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioo_lt_top
    have hgm := (aestronglyMeasurable_xcpMeasure_iff (c := c) ha.le).mpr hmeas
    rcases eq_or_ne p 0 with rfl | hp0
    · simp [xcpENorm_def, hgm]
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · rw [xcpENorm_def, eLpNorm_exponent_top hgm, eLpNormEssSup_eq_essSup_eNorm]
      exact (essSup_le_of_ae_le (ENNReal.ofReal M) hbound).trans_lt ENNReal.ofReal_lt_top
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
      rw [xcpENorm_def, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hp_top hgm]
      calc ∫⁻ t, ‖(t ^ c) • f t‖ₑ ^ p.toReal ∂xcpMeasure a b
          ≤ ∫⁻ _, (ENNReal.ofReal M) ^ p.toReal ∂xcpMeasure a b :=
            lintegral_mono_ae (hbound.mono fun _ ht ↦ ENNReal.rpow_le_rpow ht hp_pos.le)
        _ = (ENNReal.ofReal M) ^ p.toReal * xcpMeasure a b univ := lintegral_const _
        _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp_pos.le (by simp)) hxcp_fin

/-- Positive non-vacuity witness for `MemXcp` ($0 < a$). -/
theorem exists_memXcp [Nontrivial E] (c : ℝ) (p : ℝ≥0∞) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ f : ℝ → E, f ≠ 0 ∧ MemXcp c p a b f := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact ⟨fun _ ↦ v, fun h ↦ hv (congrFun h 0), ContinuousOn.memXcp ha continuousOn_const⟩

/-- Negative non-tautology witness for `MemXcp` ($0 \le a < b$, $1 \le p$). -/
theorem exists_not_memXcp [Nontrivial E] (c : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) : ∃ f : ℝ → E, ¬ MemXcp c p a b f := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨fun t ↦ (t ^ (-c) * (t - a) ^ (-1 : ℝ)) • v, fun h ↦ ?_⟩
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · rw [memXcp_iff, xcpENorm_def,
      eLpNorm_exponent_top ((aestronglyMeasurable_xcpMeasure_iff ha).mpr h.1),
      eLpNormEssSup_eq_essSup_eNorm] at h
    set φ : ℝ → ℝ≥0∞ := fun s ↦ ‖(s ^ c) • ((s ^ (-c) * (s - a) ^ (-1 : ℝ)) • v)‖ₑ
    set M := essSup φ (xcpMeasure a b)
    have hbound : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖v‖ * (t - a)⁻¹ ≤ M.toReal := by
      filter_upwards [(volume_restrict_absolutelyContinuous_xcpMeasure ha).ae_le
        (ENNReal.ae_le_essSup φ), ae_restrict_mem measurableSet_Ioo] with t ht_le ht
      have hta : 0 < t - a := sub_pos.mpr ht.1
      dsimp only [φ] at ht_le
      rw [smul_smul, ← mul_assoc (t ^ c), ← Real.rpow_add (ha.trans_lt ht.1), add_neg_cancel,
        Real.rpow_zero, one_mul, Real.rpow_neg_one, eNorm_smul,
        Real.eNorm_of_nonneg (inv_nonneg.mpr hta.le), eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal,
        coe_nnNorm, ← ENNReal.ofReal_mul (inv_nonneg.mpr hta.le)] at ht_le
      have h1 := ENNReal.toReal_mono h.2.ne ht_le
      rwa [ENNReal.toReal_ofReal (by positivity), mul_comm] at h1
    have hsub : Ioo a (min b (a + ‖v‖ / (M.toReal + 1))) ⊆
        {t | ¬ (t ∈ Ioo a b → ‖v‖ * (t - a)⁻¹ ≤ M.toReal)} := fun t ht ↦ by
      simp only [mem_ofPred_eq, not_imp, not_le]
      refine ⟨⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩, ?_⟩
      have hta : 0 < t - a := sub_pos.mpr ht.1
      have htb : t - a < ‖v‖ / (M.toReal + 1) := by linarith [ht.2.trans_le (min_le_right _ _)]
      have hMnn : 0 ≤ M.toReal := ENNReal.toReal_nonneg
      calc M.toReal < M.toReal + 1 := lt_add_one _
        _ = ‖v‖ / (‖v‖ / (M.toReal + 1)) := by field_simp [hv_pos.ne']
        _ < ‖v‖ / (t - a) := div_lt_div_of_pos_left hv_pos hta htb
        _ = ‖v‖ * (t - a)⁻¹ := div_eq_mul_inv _ _
    have hnull := measure_mono_null hsub
      (ae_iff.mp ((ae_restrict_iff' measurableSet_Ioo).mp hbound))
    have hMnn : 0 ≤ M.toReal := ENNReal.toReal_nonneg
    have hpos : 0 < min b (a + ‖v‖ / (M.toReal + 1)) - a :=
      sub_pos.mpr (lt_min hab (by linarith [div_pos hv_pos (by linarith : 0 < M.toReal + 1)]))
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hnull; linarith
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le hp).ne' hp_top
    have hp_ge : 1 ≤ p.toReal := (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_top).mpr hp
    have hint := ((memXcp_iff_integrableOn_rpow ha hp_pos).mp h).2
    have hcongr : IntegrableOn (fun t : ℝ ↦ (‖v‖ ^ p.toReal / b) * (t - a) ^ (-p.toReal))
        (Ioo a b) := by
      have hmeas : AEStronglyMeasurable
          (fun t : ℝ ↦ (‖v‖ ^ p.toReal / b) * (t - a) ^ (-p.toReal))
          (volume.restrict (Ioo a b)) :=
        ContinuousOn.aestronglyMeasurable (continuousOn_const.mul
          ((continuousOn_id.sub continuousOn_const).rpow_const
            fun t ht ↦ Or.inl (sub_pos.mpr ht.1).ne')) measurableSet_Ioo
      refine hint.mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht_pos : 0 < t := ha.trans_lt ht.1
      have hta : 0 < t - a := sub_pos.mpr ht.1
      have h_eq : t ^ c * ‖(t ^ (-c) * (t - a) ^ (-1 : ℝ)) • v‖ = (t - a) ^ (-1 : ℝ) * ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos ht_pos _).le
          (Real.rpow_pos_of_pos hta _).le), ← mul_assoc (t ^ c), ← mul_assoc (t ^ c),
          ← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero, one_mul]
      have h1 : ‖‖v‖ ^ p.toReal / b * (t - a) ^ (-p.toReal)‖ =
          ‖v‖ ^ p.toReal / b * (t - a) ^ (-p.toReal) :=
        Real.norm_of_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg hv_pos.le _)
          (ha.trans_lt hab).le) (Real.rpow_nonneg hta.le _))
      rw [h1, h_eq, Real.mul_rpow (Real.rpow_pos_of_pos hta _).le hv_pos.le,
        ← Real.rpow_mul hta.le, neg_one_mul]
      calc ‖v‖ ^ p.toReal / b * (t - a) ^ (-p.toReal)
          ≤ ‖v‖ ^ p.toReal / t * (t - a) ^ (-p.toReal) := by gcongr; exact ht.2.le
        _ = (t - a) ^ (-p.toReal) * ‖v‖ ^ p.toReal / t := by ring
    have hpow_int : IntegrableOn (fun t : ℝ ↦ (t - a) ^ (-p.toReal)) (Ioo a b) :=
      (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (div_ne_zero (Real.rpow_pos_of_pos hv_pos
        _).ne' (ha.trans_lt hab).ne')) _).mp hcongr
    have hIoo : IntegrableOn (fun u : ℝ ↦ u ^ (-p.toReal)) (Ioo 0 (b - a)) := by
      have him : (fun u : ℝ ↦ u + a) '' Ioo 0 (b - a) = Ioo a b := by
        ext t; exact ⟨fun ⟨u, hu, hut⟩ ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩,
          fun ht ↦ ⟨t - a, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by ring⟩⟩
      rw [← him, integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo
        (fun u _ ↦ ((hasDerivAt_id' u).add_const a).hasDerivWithinAt)
        (fun _ _ _ _ h ↦ by gcongr)] at hpow_int
      simpa using hpow_int
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff (sub_pos.mpr hab)] at hIoo; linarith

end XcpSpace

/-! ### Left- and Right-Sided Katugampola Fractional Integrals and Reductions -/

section KatugampolaOps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left-sided Katugampola fractional integral of order $\alpha$ and parameter $\rho$ anchored at
$a$: $({}^\rho I_{a^+}^\alpha f)(x) =
\int_{(a, x)} \frac{\rho^{1 - \alpha}}{\Gamma(\alpha)} t^{\rho - 1}
(x^\rho - t^\rho)^{\alpha - 1} f(t)\,\mathrm{d}t$. -/
noncomputable def katugampolaIntegral (ρ α a : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  ∫ t in Ioo a x,
    (ρ ^ (1 - α) / Real.Gamma α * t ^ (ρ - 1) * (x ^ ρ - t ^ ρ) ^ (α - 1)) • f t

/-- Definitional unfolding of `MeasureTheory.Katugampola.katugampolaIntegral`. -/
lemma katugampolaIntegral_def (ρ α a : ℝ) (f : ℝ → E) (x : ℝ) : katugampolaIntegral ρ α a f x =
    ∫ t in Ioo a x, (ρ ^ (1 - α) / Real.Gamma α * t ^ (ρ - 1) * (x ^ ρ - t ^ ρ) ^ (α - 1)) •
      f t := by rw [katugampolaIntegral]

/-- Integrability predicate for `MeasureTheory.Katugampola.katugampolaIntegral`. -/
def KatugampolaIntegrable (ρ α a : ℝ) (f : ℝ → E) (x : ℝ) : Prop :=
  IntegrableOn (fun t ↦
    (ρ ^ (1 - α) / Real.Gamma α * t ^ (ρ - 1) * (x ^ ρ - t ^ ρ) ^ (α - 1)) • f t) (Ioo a x)

@[simp, grind =] theorem katugampolaIntegrable_iff {ρ α a : ℝ} {f : ℝ → E} {x : ℝ} :
    KatugampolaIntegrable ρ α a f x ↔ IntegrableOn (fun t ↦ (ρ ^ (1 - α) / Real.Gamma α *
      t ^ (ρ - 1) * (x ^ ρ - t ^ ρ) ^ (α - 1)) • f t) (Ioo a x) := by rw [KatugampolaIntegrable]

/-- Right-sided Katugampola fractional integral of order $\alpha$ and parameter $\rho$ anchored at
$b$: $({}^\rho I_{b^-}^\alpha f)(x) = \int_{(x, b)} \frac{\rho^{1 - \alpha}}{\Gamma(\alpha)}
t^{\rho - 1} (t^\rho - x^\rho)^{\alpha - 1} f(t)\,\mathrm{d}t$. -/
noncomputable def katugampolaIntegralRight (ρ α b : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  ∫ t in Ioo x b,
    (ρ ^ (1 - α) / Real.Gamma α * t ^ (ρ - 1) * (t ^ ρ - x ^ ρ) ^ (α - 1)) • f t

/-- Definitional unfolding of `MeasureTheory.Katugampola.katugampolaIntegralRight`. -/
lemma katugampolaIntegralRight_def (ρ α b : ℝ) (f : ℝ → E) (x : ℝ) :
    katugampolaIntegralRight ρ α b f x = ∫ t in Ioo x b,
      (ρ ^ (1 - α) / Real.Gamma α * t ^ (ρ - 1) * (t ^ ρ - x ^ ρ) ^ (α - 1)) • f t := by
  rw [katugampolaIntegralRight]

/-- Integrability predicate for `MeasureTheory.Katugampola.katugampolaIntegralRight`. -/
def KatugampolaIntegrableRight (ρ α b : ℝ) (f : ℝ → E) (x : ℝ) : Prop :=
  IntegrableOn (fun t ↦
    (ρ ^ (1 - α) / Real.Gamma α * t ^ (ρ - 1) * (t ^ ρ - x ^ ρ) ^ (α - 1)) • f t) (Ioo x b)

@[simp, grind =] theorem katugampolaIntegrableRight_iff {ρ α b : ℝ} {f : ℝ → E} {x : ℝ} :
    KatugampolaIntegrableRight ρ α b f x ↔ IntegrableOn (fun t ↦ (ρ ^ (1 - α) / Real.Gamma α *
      t ^ (ρ - 1) * (t ^ ρ - x ^ ρ) ^ (α - 1)) • f t) (Ioo x b) := by
  rw [KatugampolaIntegrableRight]

/-- Kernel rewrite: $(x^\rho - t^\rho)^{\alpha - 1} = ((x^\rho - t^\rho)^{1 - \alpha})^{-1}$. -/
theorem sub_rpow_sub_one_eq_inv_rpow {ρ α a t x : ℝ}
    (ha : 0 ≤ a) (hat : a ≤ t) (htx : t < x) (hρ : 0 < ρ) :
    (x ^ ρ - t ^ ρ) ^ (α - 1) = ((x ^ ρ - t ^ ρ) ^ (1 - α))⁻¹ := by
  rw [show α - 1 = -(1 - α) by ring,
    Real.rpow_neg (sub_nonneg.mpr (Real.rpow_le_rpow (ha.trans hat) htx.le hρ.le))]

/-- Right-sided kernel rewrite:
$(t^\rho - x^\rho)^{\alpha - 1} = ((t^\rho - x^\rho)^{1 - \alpha})^{-1}$. -/
theorem sub_rpow_sub_one_eq_inv_rpow_right {ρ α t x : ℝ} (hx : 0 ≤ x) (hxt : x < t) (hρ : 0 < ρ) :
    (t ^ ρ - x ^ ρ) ^ (α - 1) = ((t ^ ρ - x ^ ρ) ^ (1 - α))⁻¹ := by
  rw [show α - 1 = -(1 - α) by ring,
    Real.rpow_neg (sub_nonneg.mpr (Real.rpow_le_rpow hx hxt.le hρ.le))]

/-- Whenever $x \le a$, every function is vacuously left-sided Katugampola integrable. -/
theorem katugampolaIntegrable_of_le {ρ α a x : ℝ} (h : x ≤ a) (f : ℝ → E) :
    KatugampolaIntegrable ρ α a f x := by
  rw [katugampolaIntegrable_iff, Ioo_eq_empty_of_le h]; exact integrableOn_empty

/-- Whenever $x \le a$, `katugampolaIntegral ρ α a f x = 0`. -/
@[grind =] theorem katugampolaIntegral_of_le {ρ α a x : ℝ} (h : x ≤ a) (f : ℝ → E) :
    katugampolaIntegral ρ α a f x = 0 := by
  rw [katugampolaIntegral_def, Ioo_eq_empty_of_le h, setIntegral_empty]

@[simp, grind =] theorem katugampolaIntegral_same (ρ α a : ℝ) (f : ℝ → E) :
    katugampolaIntegral ρ α a f a = 0 := katugampolaIntegral_of_le le_rfl f

/-- The zero function is left-sided Katugampola integrable everywhere. -/
theorem katugampolaIntegrable_zero (ρ α a x : ℝ) :
    KatugampolaIntegrable ρ α a (0 : ℝ → E) x := by simp [katugampolaIntegrable_iff]

/-- `KatugampolaIntegrable` is closed under negation. -/
theorem KatugampolaIntegrable.neg {ρ α a x : ℝ} {f : ℝ → E}
    (hf : KatugampolaIntegrable ρ α a f x) : KatugampolaIntegrable ρ α a (-f) x := by
  rw [katugampolaIntegrable_iff] at hf ⊢; simp_rw [Pi.neg_apply, smul_neg]; exact hf.neg

/-- `KatugampolaIntegrable` is closed under real scalar multiplication. -/
theorem KatugampolaIntegrable.smul {ρ α a x : ℝ} {f : ℝ → E} (c : ℝ)
    (hf : KatugampolaIntegrable ρ α a f x) : KatugampolaIntegrable ρ α a (c • f) x := by
  rw [katugampolaIntegrable_iff] at hf ⊢; simp_rw [Pi.smul_apply, smul_comm _ c]; exact hf.smul c

/-- `KatugampolaIntegrable` is closed under addition. -/
theorem KatugampolaIntegrable.add {ρ α a x : ℝ} {f g : ℝ → E}
    (hf : KatugampolaIntegrable ρ α a f x) (hg : KatugampolaIntegrable ρ α a g x) :
    KatugampolaIntegrable ρ α a (f + g) x := by
  rw [katugampolaIntegrable_iff] at hf hg ⊢; simp_rw [Pi.add_apply, smul_add]; exact hf.add hg

/-- `KatugampolaIntegrable` is closed under subtraction. -/
theorem KatugampolaIntegrable.sub {ρ α a x : ℝ} {f g : ℝ → E}
    (hf : KatugampolaIntegrable ρ α a f x) (hg : KatugampolaIntegrable ρ α a g x) :
    KatugampolaIntegrable ρ α a (f - g) x := by
  rw [katugampolaIntegrable_iff] at hf hg ⊢; simp_rw [Pi.sub_apply, smul_sub]; exact hf.sub hg

@[simp, grind =] theorem katugampolaIntegral_zero (ρ α a x : ℝ) :
    katugampolaIntegral ρ α a (0 : ℝ → E) x = 0 := by simp [katugampolaIntegral_def]

@[simp, grind =] theorem katugampolaIntegral_neg (ρ α a : ℝ) (f : ℝ → E) (x : ℝ) :
    katugampolaIntegral ρ α a (-f) x = -katugampolaIntegral ρ α a f x := by
  simp [katugampolaIntegral_def, integral_neg]

@[simp, grind =] theorem katugampolaIntegral_const_smul (ρ α a c : ℝ) (f : ℝ → E) (x : ℝ) :
    katugampolaIntegral ρ α a (c • f) x = c • katugampolaIntegral ρ α a f x := by
  simp only [katugampolaIntegral_def, Pi.smul_apply, kernel_int_const_smul']

/-- Additivity of `katugampolaIntegral` on Katugampola-integrable functions. -/
theorem katugampolaIntegral_add {ρ α a x : ℝ} {f g : ℝ → E}
    (hf : KatugampolaIntegrable ρ α a f x) (hg : KatugampolaIntegrable ρ α a g x) :
    katugampolaIntegral ρ α a (f + g) x =
      katugampolaIntegral ρ α a f x + katugampolaIntegral ρ α a g x := by
  simp only [katugampolaIntegral_def, Pi.add_apply, smul_add]; exact integral_add hf hg

/-- Subtractivity of `katugampolaIntegral` on Katugampola-integrable functions. -/
theorem katugampolaIntegral_sub {ρ α a x : ℝ} {f g : ℝ → E}
    (hf : KatugampolaIntegrable ρ α a f x) (hg : KatugampolaIntegrable ρ α a g x) :
    katugampolaIntegral ρ α a (f - g) x =
      katugampolaIntegral ρ α a f x - katugampolaIntegral ρ α a g x := by
  simp only [katugampolaIntegral_def, Pi.sub_apply, smul_sub]; exact integral_sub hf hg

/-- `katugampolaIntegral ρ α a f x` depends only on `f` on `Set.Ioo a x`. -/
theorem katugampolaIntegral_congr {ρ α a x : ℝ} {f g : ℝ → E} (h : EqOn f g (Ioo a x)) :
    katugampolaIntegral ρ α a f x = katugampolaIntegral ρ α a g x :=
  setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [h ht]

/-- For $\rho > 0$, $\alpha > 0$, and $a \ge 0$, `katugampolaIntegral` preserves nonnegativity
on $(a, x)$. -/
theorem katugampolaIntegral_nonneg {ρ α a x : ℝ} {f : ℝ → ℝ}
    (hρ : 0 < ρ) (hα : 0 < α) (ha : 0 ≤ a) (hf : ∀ t ∈ Ioo a x, 0 ≤ f t) :
    0 ≤ katugampolaIntegral ρ α a f x := by
  refine setIntegral_nonneg measurableSet_Ioo fun t ht ↦ ?_
  have ht_pos : 0 < t := ha.trans_lt ht.1
  have hsub : 0 < x ^ ρ - t ^ ρ := sub_pos.mpr (Real.rpow_lt_rpow ht_pos.le ht.2 hρ)
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hft : 0 ≤ f t := hf t ht
  rw [smul_eq_mul]; positivity

/-- For $\rho > 0$, $\alpha > 0$, and $a \ge 0$, `katugampolaIntegral` is monotone on $(a, x)$. -/
theorem katugampolaIntegral_mono_on {ρ α a x : ℝ} {f g : ℝ → ℝ}
    (hρ : 0 < ρ) (hα : 0 < α) (ha : 0 ≤ a)
    (hf : KatugampolaIntegrable ρ α a f x) (hg : KatugampolaIntegrable ρ α a g x)
    (hfg : ∀ t ∈ Ioo a x, f t ≤ g t) :
    katugampolaIntegral ρ α a f x ≤ katugampolaIntegral ρ α a g x := by
  rw [← sub_nonneg, ← katugampolaIntegral_sub hg hf]
  exact katugampolaIntegral_nonneg hρ hα ha fun t ht ↦ sub_nonneg.mpr (hfg t ht)

/-- Whenever $b \le x$, every function is vacuously right-sided Katugampola integrable. -/
theorem katugampolaIntegrableRight_of_le {ρ α b x : ℝ} (h : b ≤ x) (f : ℝ → E) :
    KatugampolaIntegrableRight ρ α b f x := by
  rw [katugampolaIntegrableRight_iff, Ioo_eq_empty_of_le h]; exact integrableOn_empty

/-- Whenever $b \le x$, `katugampolaIntegralRight ρ α b f x = 0`. -/
@[grind =] theorem katugampolaIntegralRight_of_le {ρ α b x : ℝ} (h : b ≤ x) (f : ℝ → E) :
    katugampolaIntegralRight ρ α b f x = 0 := by
  rw [katugampolaIntegralRight_def, Ioo_eq_empty_of_le h, setIntegral_empty]

@[simp, grind =] theorem katugampolaIntegralRight_same (ρ α b : ℝ) (f : ℝ → E) :
    katugampolaIntegralRight ρ α b f b = 0 := katugampolaIntegralRight_of_le le_rfl f

/-- The zero function is right-sided Katugampola integrable everywhere. -/
theorem katugampolaIntegrableRight_zero (ρ α b x : ℝ) :
    KatugampolaIntegrableRight ρ α b (0 : ℝ → E) x := by simp [katugampolaIntegrableRight_iff]

/-- `KatugampolaIntegrableRight` is closed under negation. -/
theorem KatugampolaIntegrableRight.neg {ρ α b x : ℝ} {f : ℝ → E}
    (hf : KatugampolaIntegrableRight ρ α b f x) : KatugampolaIntegrableRight ρ α b (-f) x := by
  rw [katugampolaIntegrableRight_iff] at hf ⊢; simp_rw [Pi.neg_apply, smul_neg]; exact hf.neg

/-- `KatugampolaIntegrableRight` is closed under real scalar multiplication. -/
theorem KatugampolaIntegrableRight.smul {ρ α b x : ℝ} {f : ℝ → E} (c : ℝ)
    (hf : KatugampolaIntegrableRight ρ α b f x) : KatugampolaIntegrableRight ρ α b (c • f) x := by
  rw [katugampolaIntegrableRight_iff] at hf ⊢; simp_rw [Pi.smul_apply, smul_comm _ c]
  exact hf.smul c

/-- `KatugampolaIntegrableRight` is closed under addition. -/
theorem KatugampolaIntegrableRight.add {ρ α b x : ℝ} {f g : ℝ → E}
    (hf : KatugampolaIntegrableRight ρ α b f x) (hg : KatugampolaIntegrableRight ρ α b g x) :
    KatugampolaIntegrableRight ρ α b (f + g) x := by
  rw [katugampolaIntegrableRight_iff] at hf hg ⊢; simp_rw [Pi.add_apply, smul_add]; exact hf.add hg

/-- `KatugampolaIntegrableRight` is closed under subtraction. -/
theorem KatugampolaIntegrableRight.sub {ρ α b x : ℝ} {f g : ℝ → E}
    (hf : KatugampolaIntegrableRight ρ α b f x) (hg : KatugampolaIntegrableRight ρ α b g x) :
    KatugampolaIntegrableRight ρ α b (f - g) x := by
  rw [katugampolaIntegrableRight_iff] at hf hg ⊢; simp_rw [Pi.sub_apply, smul_sub]; exact hf.sub hg

@[simp, grind =] theorem katugampolaIntegralRight_zero (ρ α b x : ℝ) :
    katugampolaIntegralRight ρ α b (0 : ℝ → E) x = 0 := by simp [katugampolaIntegralRight_def]

@[simp, grind =] theorem katugampolaIntegralRight_neg (ρ α b : ℝ) (f : ℝ → E) (x : ℝ) :
    katugampolaIntegralRight ρ α b (-f) x = -katugampolaIntegralRight ρ α b f x := by
  simp [katugampolaIntegralRight_def, integral_neg]

@[simp, grind =] theorem katugampolaIntegralRight_const_smul (ρ α b c : ℝ) (f : ℝ → E) (x : ℝ) :
    katugampolaIntegralRight ρ α b (c • f) x = c • katugampolaIntegralRight ρ α b f x := by
  simp only [katugampolaIntegralRight_def, Pi.smul_apply, kernel_int_const_smul']

/-- Additivity of `katugampolaIntegralRight` on right-Katugampola-integrable functions. -/
theorem katugampolaIntegralRight_add {ρ α b x : ℝ} {f g : ℝ → E}
    (hf : KatugampolaIntegrableRight ρ α b f x) (hg : KatugampolaIntegrableRight ρ α b g x) :
    katugampolaIntegralRight ρ α b (f + g) x =
      katugampolaIntegralRight ρ α b f x + katugampolaIntegralRight ρ α b g x := by
  simp only [katugampolaIntegralRight_def, Pi.add_apply, smul_add]; exact integral_add hf hg

/-- Subtractivity of `katugampolaIntegralRight` on right-Katugampola-integrable functions. -/
theorem katugampolaIntegralRight_sub {ρ α b x : ℝ} {f g : ℝ → E}
    (hf : KatugampolaIntegrableRight ρ α b f x) (hg : KatugampolaIntegrableRight ρ α b g x) :
    katugampolaIntegralRight ρ α b (f - g) x =
      katugampolaIntegralRight ρ α b f x - katugampolaIntegralRight ρ α b g x := by
  simp only [katugampolaIntegralRight_def, Pi.sub_apply, smul_sub]; exact integral_sub hf hg

/-- `katugampolaIntegralRight ρ α b f x` depends only on `f` on `Set.Ioo x b`. -/
theorem katugampolaIntegralRight_congr {ρ α b x : ℝ} {f g : ℝ → E} (h : EqOn f g (Ioo x b)) :
    katugampolaIntegralRight ρ α b f x = katugampolaIntegralRight ρ α b g x :=
  setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [h ht]

/-- For $\rho > 0$, $\alpha > 0$, and $x \ge 0$, `katugampolaIntegralRight` preserves
nonnegativity on $(x, b)$. -/
theorem katugampolaIntegralRight_nonneg {ρ α b x : ℝ} {f : ℝ → ℝ}
    (hρ : 0 < ρ) (hα : 0 < α) (hx : 0 ≤ x) (hf : ∀ t ∈ Ioo x b, 0 ≤ f t) :
    0 ≤ katugampolaIntegralRight ρ α b f x := by
  refine setIntegral_nonneg measurableSet_Ioo fun t ht ↦ ?_
  have ht_pos : 0 < t := hx.trans_lt ht.1
  have hsub : 0 < t ^ ρ - x ^ ρ := sub_pos.mpr (Real.rpow_lt_rpow hx ht.1 hρ)
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hft : 0 ≤ f t := hf t ht
  rw [smul_eq_mul]; positivity

/-- For $\rho > 0$, $\alpha > 0$, and $x \ge 0$, `katugampolaIntegralRight` is monotone on
$(x, b)$. -/
theorem katugampolaIntegralRight_mono_on {ρ α b x : ℝ} {f g : ℝ → ℝ}
    (hρ : 0 < ρ) (hα : 0 < α) (hx : 0 ≤ x)
    (hf : KatugampolaIntegrableRight ρ α b f x) (hg : KatugampolaIntegrableRight ρ α b g x)
    (hfg : ∀ t ∈ Ioo x b, f t ≤ g t) :
    katugampolaIntegralRight ρ α b f x ≤ katugampolaIntegralRight ρ α b g x := by
  rw [← sub_nonneg, ← katugampolaIntegralRight_sub hg hf]
  exact katugampolaIntegralRight_nonneg hρ hα hx fun t ht ↦ sub_nonneg.mpr (hfg t ht)

private lemma rpow_image_Ioo {ρ p q : ℝ} (hρ : 0 < ρ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (fun t : ℝ ↦ t ^ ρ) '' Ioo p q = Ioo (p ^ ρ) (q ^ ρ) := by
  ext u; refine ⟨fun ⟨t, ht, htu⟩ ↦ htu ▸ ⟨Real.rpow_lt_rpow hp ht.1 hρ,
    Real.rpow_lt_rpow (hp.trans ht.1.le) ht.2 hρ⟩, fun hu ↦ ?_⟩
  have hu_pos : 0 < u := (Real.rpow_nonneg hp ρ).trans_lt hu.1
  refine ⟨u ^ ρ⁻¹, ⟨?_, ?_⟩, Real.rpow_inv_rpow hu_pos.le hρ.ne'⟩
  · simpa [Real.rpow_rpow_inv hp hρ.ne'] using
      Real.rpow_lt_rpow (Real.rpow_nonneg hp ρ) hu.1 (inv_pos.mpr hρ)
  · simpa [Real.rpow_rpow_inv hq hρ.ne'] using
      Real.rpow_lt_rpow hu_pos.le hu.2 (inv_pos.mpr hρ)

private lemma rpow_hasDerivWithinAt_Ioo {ρ p q : ℝ} (hp : 0 ≤ p) :
    ∀ t ∈ Ioo p q, HasDerivWithinAt (fun s : ℝ ↦ s ^ ρ) (ρ * t ^ (ρ - 1)) (Ioo p q) t :=
  fun _ ht ↦ (Real.hasDerivAt_rpow_const (Or.inl (hp.trans_lt ht.1).ne')).hasDerivWithinAt

private lemma rpow_monotoneOn_Ioo {ρ p q : ℝ} (hρ : 0 < ρ) (hp : 0 ≤ p) :
    MonotoneOn (fun s : ℝ ↦ s ^ ρ) (Ioo p q) :=
  fun _ ht₁ _ _ h12 ↦ Real.rpow_le_rpow (hp.trans_lt ht₁.1).le h12 hρ.le

private lemma katugampola_kernel_scale {ρ α t d : ℝ} (hρ : 0 < ρ) :
    (ρ * t ^ (ρ - 1)) * (d ^ (α - 1) / Real.Gamma α) =
      ρ ^ α * (ρ ^ (1 - α) / Real.Gamma α * t ^ (ρ - 1) * d ^ (α - 1)) := by
  have h1 : ρ ^ (1 : ℝ) * ρ ^ (-α) = ρ ^ (1 - α) := by rw [← Real.rpow_add hρ, ← sub_eq_add_neg]
  calc (ρ * t ^ (ρ - 1)) * (d ^ (α - 1) / Real.Gamma α)
      = (ρ ^ (1 : ℝ) * (ρ ^ α * ρ ^ (-α))) * (t ^ (ρ - 1) * d ^ (α - 1) / Real.Gamma α) := by
        rw [← Real.rpow_add hρ, add_neg_cancel, Real.rpow_zero, mul_one, Real.rpow_one]; ring
    _ = ρ ^ α * ((ρ ^ (1 : ℝ) * ρ ^ (-α)) / Real.Gamma α * t ^ (ρ - 1) * d ^ (α - 1)) := by ring
    _ = ρ ^ α * (ρ ^ (1 - α) / Real.Gamma α * t ^ (ρ - 1) * d ^ (α - 1)) := by rw [h1]

/-- Left-sided Katugampola–Riemann–Liouville integrability reduction ($\rho > 0$, $a \ge 0$,
$x \ge 0$). -/
theorem katugampolaIntegrable_iff_riemannLiouvilleIntegrable {ρ α a x : ℝ}
    (hρ : 0 < ρ) (ha : 0 ≤ a) (hx : 0 ≤ x) (f : ℝ → E) :
    KatugampolaIntegrable ρ α a f x ↔
      RiemannLiouvilleIntegrable α (a ^ ρ) (fun u ↦ f (u ^ ρ⁻¹)) (x ^ ρ) := by
  rcases le_or_gt x a with hle | _
  · exact ⟨fun _ ↦ riemannLiouvilleIntegrable_of_le (Real.rpow_le_rpow hx hle hρ.le) _,
      fun _ ↦ katugampolaIntegrable_of_le hle _⟩
  · rw [katugampolaIntegrable_iff, riemannLiouvilleIntegrable_iff, ← rpow_image_Ioo hρ ha hx,
      integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo
        (rpow_hasDerivWithinAt_Ioo ha) (rpow_monotoneOn_Ioo hρ ha)]
    have hcongr : IntegrableOn (fun t ↦ (ρ * t ^ (ρ - 1)) •
        (((x ^ ρ - t ^ ρ) ^ (α - 1) / Real.Gamma α) • f ((t ^ ρ) ^ ρ⁻¹))) (Ioo a x) ↔
        IntegrableOn (fun t ↦ (ρ ^ α) • ((ρ ^ (1 - α) / Real.Gamma α * t ^ (ρ - 1) *
          (x ^ ρ - t ^ ρ) ^ (α - 1)) • f t)) (Ioo a x) := by
      refine integrableOn_congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
      rw [Real.rpow_rpow_inv (ha.trans_lt ht.1).le hρ.ne', smul_smul, smul_smul,
        katugampola_kernel_scale hρ]
    rw [hcongr]
    exact (integrable_fun_smul_iff (Real.rpow_pos_of_pos hρ α).ne' (fun t ↦ (ρ ^ (1 - α) /
      Real.Gamma α * t ^ (ρ - 1) * (x ^ ρ - t ^ ρ) ^ (α - 1)) • f t)).symm

/-- Left-sided Katugampola–Riemann–Liouville reduction identity ($\rho > 0$, $a \ge 0$,
$x \ge 0$). -/
theorem katugampolaIntegral_eq_riemannLiouvilleIntegral {ρ α a x : ℝ}
    (hρ : 0 < ρ) (ha : 0 ≤ a) (hx : 0 ≤ x) (f : ℝ → E) :
    katugampolaIntegral ρ α a f x =
      (ρ ^ (-α)) • riemannLiouvilleIntegral α (a ^ ρ) (fun u ↦ f (u ^ ρ⁻¹)) (x ^ ρ) := by
  rcases le_or_gt x a with hle | _
  · rw [katugampolaIntegral_of_le hle,
      riemannLiouvilleIntegral_of_le (Real.rpow_le_rpow hx hle hρ.le), smul_zero]
  · rw [katugampolaIntegral_def, riemannLiouvilleIntegral_def, ← rpow_image_Ioo hρ ha hx,
      integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo
        (rpow_hasDerivWithinAt_Ioo ha) (rpow_monotoneOn_Ioo hρ ha), ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [Real.rpow_rpow_inv (ha.trans_lt ht.1).le hρ.ne', smul_smul, smul_smul]
    congr 1; rw [show 1 - α = (-α) + 1 by ring, Real.rpow_add hρ, Real.rpow_one]; ring

/-- Left-sided Katugampola evaluation on a $\rho$-power composition $t \mapsto g(t^\rho)$. -/
theorem katugampolaIntegral_comp_rpow_eq_riemannLiouvilleIntegral {ρ α a x : ℝ}
    (hρ : 0 < ρ) (ha : 0 ≤ a) (hx : 0 ≤ x) (g : ℝ → E) :
    katugampolaIntegral ρ α a (fun t ↦ g (t ^ ρ)) x =
      (ρ ^ (-α)) • riemannLiouvilleIntegral α (a ^ ρ) g (x ^ ρ) := by
  rw [katugampolaIntegral_eq_riemannLiouvilleIntegral hρ ha hx]
  congr 1
  exact riemannLiouvilleIntegral_congr fun u hu ↦ by
    rw [Real.rpow_inv_rpow ((Real.rpow_nonneg ha ρ).trans hu.1.le) hρ.ne']

/-- Right-sided Katugampola–Riemann–Liouville integrability reduction ($\rho > 0$, $x \ge 0$,
$b \ge 0$). -/
theorem katugampolaIntegrableRight_iff_riemannLiouvilleIntegrableRight {ρ α b x : ℝ}
    (hρ : 0 < ρ) (hx : 0 ≤ x) (hb : 0 ≤ b) (f : ℝ → E) :
    KatugampolaIntegrableRight ρ α b f x ↔
      RiemannLiouvilleIntegrableRight α (b ^ ρ) (fun u ↦ f (u ^ ρ⁻¹)) (x ^ ρ) := by
  rcases le_or_gt b x with hle | _
  · exact ⟨fun _ ↦ riemannLiouvilleIntegrableRight_of_le (Real.rpow_le_rpow hb hle hρ.le) _,
      fun _ ↦ katugampolaIntegrableRight_of_le hle _⟩
  · rw [katugampolaIntegrableRight_iff, riemannLiouvilleIntegrableRight_iff,
      ← rpow_image_Ioo hρ hx hb,
      integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo
        (rpow_hasDerivWithinAt_Ioo hx) (rpow_monotoneOn_Ioo hρ hx)]
    have hcongr : IntegrableOn (fun t ↦ (ρ * t ^ (ρ - 1)) •
        (((t ^ ρ - x ^ ρ) ^ (α - 1) / Real.Gamma α) • f ((t ^ ρ) ^ ρ⁻¹))) (Ioo x b) ↔
        IntegrableOn (fun t ↦ (ρ ^ α) • ((ρ ^ (1 - α) / Real.Gamma α * t ^ (ρ - 1) *
          (t ^ ρ - x ^ ρ) ^ (α - 1)) • f t)) (Ioo x b) := by
      refine integrableOn_congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
      rw [Real.rpow_rpow_inv (hx.trans_lt ht.1).le hρ.ne', smul_smul, smul_smul,
        katugampola_kernel_scale hρ]
    rw [hcongr]
    exact (integrable_fun_smul_iff (Real.rpow_pos_of_pos hρ α).ne' (fun t ↦ (ρ ^ (1 - α) /
      Real.Gamma α * t ^ (ρ - 1) * (t ^ ρ - x ^ ρ) ^ (α - 1)) • f t)).symm

/-- Right-sided Katugampola–Riemann–Liouville reduction identity ($\rho > 0$, $x \ge 0$,
$b \ge 0$). -/
theorem katugampolaIntegralRight_eq_riemannLiouvilleIntegralRight {ρ α b x : ℝ}
    (hρ : 0 < ρ) (hx : 0 ≤ x) (hb : 0 ≤ b) (f : ℝ → E) :
    katugampolaIntegralRight ρ α b f x =
      (ρ ^ (-α)) • riemannLiouvilleIntegralRight α (b ^ ρ) (fun u ↦ f (u ^ ρ⁻¹)) (x ^ ρ) := by
  rcases le_or_gt b x with hle | _
  · rw [katugampolaIntegralRight_of_le hle,
      riemannLiouvilleIntegralRight_of_le (Real.rpow_le_rpow hb hle hρ.le), smul_zero]
  · rw [katugampolaIntegralRight_def, riemannLiouvilleIntegralRight_def,
      ← rpow_image_Ioo hρ hx hb,
      integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo
        (rpow_hasDerivWithinAt_Ioo hx) (rpow_monotoneOn_Ioo hρ hx), ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [Real.rpow_rpow_inv (hx.trans_lt ht.1).le hρ.ne', smul_smul, smul_smul]
    congr 1; rw [show 1 - α = (-α) + 1 by ring, Real.rpow_add hρ, Real.rpow_one]; ring

/-- Right-sided Katugampola evaluation on a $\rho$-power composition $t \mapsto g(t^\rho)$. -/
theorem katugampolaIntegralRight_comp_rpow_eq_riemannLiouvilleIntegralRight {ρ α b x : ℝ}
    (hρ : 0 < ρ) (hx : 0 ≤ x) (hb : 0 ≤ b) (g : ℝ → E) :
    katugampolaIntegralRight ρ α b (fun t ↦ g (t ^ ρ)) x =
      (ρ ^ (-α)) • riemannLiouvilleIntegralRight α (b ^ ρ) g (x ^ ρ) := by
  rw [katugampolaIntegralRight_eq_riemannLiouvilleIntegralRight hρ hx hb]
  congr 1
  exact riemannLiouvilleIntegralRight_congr fun u hu ↦ by
    rw [Real.rpow_inv_rpow ((Real.rpow_nonneg hx ρ).trans hu.1.le) hρ.ne']

/-- For $\alpha > 0$, $\rho > 0$, and $a \ge 0$, continuous functions on $[a, x]$ are Katugampola
integrable. -/
theorem ContinuousOn.katugampolaIntegrable {ρ α a x : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 ≤ a) (hf : ContinuousOn f (Icc a x)) :
    KatugampolaIntegrable ρ α a f x := by
  rcases le_or_gt x a with hle | hlt
  · exact katugampolaIntegrable_of_le hle f
  · have hx : 0 ≤ x := ha.trans hlt.le
    rw [katugampolaIntegrable_iff_riemannLiouvilleIntegrable hρ ha hx]
    refine ContinuousOn.riemannLiouvilleIntegrable hα
      (hf.comp (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (inv_pos.mpr hρ).le)
        fun u hu ↦ ?_)
    exact ⟨by simpa [Real.rpow_rpow_inv ha hρ.ne'] using
        Real.rpow_le_rpow (Real.rpow_nonneg ha ρ) hu.1 (inv_pos.mpr hρ).le,
      by simpa [Real.rpow_rpow_inv hx hρ.ne'] using
        Real.rpow_le_rpow ((Real.rpow_nonneg ha ρ).trans hu.1) hu.2 (inv_pos.mpr hρ).le⟩

/-- For $\alpha > 0$, $\rho > 0$, and $x \ge 0$, continuous functions on $[x, b]$ are
right-Katugampola integrable. -/
theorem ContinuousOn.katugampolaIntegrableRight {ρ α b x : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hρ : 0 < ρ) (hx : 0 ≤ x) (hf : ContinuousOn f (Icc x b)) :
    KatugampolaIntegrableRight ρ α b f x := by
  rcases le_or_gt b x with hle | hlt
  · exact katugampolaIntegrableRight_of_le hle f
  · have hb : 0 ≤ b := hx.trans hlt.le
    rw [katugampolaIntegrableRight_iff_riemannLiouvilleIntegrableRight hρ hx hb,
      riemannLiouvilleIntegrableRight_iff_left_comp_sub α (x ^ ρ) (b ^ ρ), add_sub_cancel_left]
    refine ContinuousOn.riemannLiouvilleIntegrable hα (hf.comp
      ((continuousOn_const.sub continuousOn_id).rpow_const
        fun _ _ ↦ Or.inr (inv_pos.mpr hρ).le) fun s hs ↦ ?_)
    have hm : x ^ ρ + b ^ ρ - s ∈ Icc (x ^ ρ) (b ^ ρ) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    exact ⟨by simpa [Real.rpow_rpow_inv hx hρ.ne'] using
        Real.rpow_le_rpow (Real.rpow_nonneg hx ρ) hm.1 (inv_pos.mpr hρ).le,
      by simpa [Real.rpow_rpow_inv hb hρ.ne'] using
        Real.rpow_le_rpow ((Real.rpow_nonneg hx ρ).trans hm.1) hm.2 (inv_pos.mpr hρ).le⟩

/-- At $\rho = 1$, `KatugampolaIntegrable` coincides with `RiemannLiouvilleIntegrable`. -/
theorem katugampolaIntegrable_one_iff (α a : ℝ) (f : ℝ → E) (x : ℝ) :
    KatugampolaIntegrable 1 α a f x ↔ RiemannLiouvilleIntegrable α a f x := by
  rw [katugampolaIntegrable_iff, riemannLiouvilleIntegrable_iff]; simp [div_eq_mul_inv, mul_comm]

@[simp, grind =] theorem katugampolaIntegral_one_eq_riemannLiouvilleIntegral
    (α a : ℝ) (f : ℝ → E) (x : ℝ) :
    katugampolaIntegral 1 α a f x = riemannLiouvilleIntegral α a f x := by
  rw [katugampolaIntegral_def, riemannLiouvilleIntegral_def]; simp [div_eq_mul_inv, mul_comm]

/-- At $\rho = 1$, `KatugampolaIntegrableRight` coincides with `RiemannLiouvilleIntegrableRight`. -/
theorem katugampolaIntegrableRight_one_iff (α b : ℝ) (f : ℝ → E) (x : ℝ) :
    KatugampolaIntegrableRight 1 α b f x ↔ RiemannLiouvilleIntegrableRight α b f x := by
  rw [katugampolaIntegrableRight_iff, riemannLiouvilleIntegrableRight_iff]
  simp [div_eq_mul_inv, mul_comm]

@[simp, grind =] theorem katugampolaIntegralRight_one_eq_riemannLiouvilleIntegralRight
    (α b : ℝ) (f : ℝ → E) (x : ℝ) :
    katugampolaIntegralRight 1 α b f x = riemannLiouvilleIntegralRight α b f x := by
  rw [katugampolaIntegralRight_def, riemannLiouvilleIntegralRight_def]
  simp [div_eq_mul_inv, mul_comm]

/-- Constant evaluation of `katugampolaIntegral` on a Banach space
($\rho > 0$, $\alpha > 0$, $0 \le a \le x$). -/
theorem katugampolaIntegral_const [CompleteSpace E] {ρ α a x : ℝ} (hρ : 0 < ρ) (hα : 0 < α)
    (ha : 0 ≤ a) (hax : a ≤ x) (c : E) :
    katugampolaIntegral ρ α a (fun _ ↦ c) x =
      ((x ^ ρ - a ^ ρ) ^ α / (ρ ^ α * Real.Gamma (α + 1))) • c := by
  rw [katugampolaIntegral_eq_riemannLiouvilleIntegral hρ ha (ha.trans hax),
    riemannLiouvilleIntegral_const hα (Real.rpow_le_rpow ha hax hρ.le) c, smul_smul,
    Real.rpow_neg hρ.le]; congr 1; ring

/-- Constant evaluation of `katugampolaIntegralRight` on a Banach space
($\rho > 0$, $\alpha > 0$, $0 \le x \le b$). -/
theorem katugampolaIntegralRight_const [CompleteSpace E] {ρ α b x : ℝ} (hρ : 0 < ρ) (hα : 0 < α)
    (hx : 0 ≤ x) (hxb : x ≤ b) (c : E) :
    katugampolaIntegralRight ρ α b (fun _ ↦ c) x =
      ((b ^ ρ - x ^ ρ) ^ α / (ρ ^ α * Real.Gamma (α + 1))) • c := by
  rw [katugampolaIntegralRight_eq_riemannLiouvilleIntegralRight hρ hx (hx.trans hxb),
    riemannLiouvilleIntegralRight_eq_left_comp_sub α (x ^ ρ) (b ^ ρ), add_sub_cancel_left,
    riemannLiouvilleIntegral_const hα (Real.rpow_le_rpow hx hxb hρ.le) c, smul_smul,
    Real.rpow_neg hρ.le]; congr 1; ring

/-- Power integrability from basepoint $a = 0$ ($\rho > 0$, $\alpha > 0$, $\gamma > -\rho$). -/
theorem katugampolaIntegrable_rpow_zero {ρ α γ x : ℝ} (hρ : 0 < ρ) (hα : 0 < α) (hγ : -ρ < γ)
    (hx : 0 ≤ x) : KatugampolaIntegrable ρ α 0 (fun t : ℝ ↦ t ^ γ) x := by
  rw [katugampolaIntegrable_iff_riemannLiouvilleIntegrable hρ le_rfl hx, Real.zero_rpow hρ.ne',
    riemannLiouvilleIntegrable_iff]
  have hβ : -1 < γ / ρ := by rw [lt_div_iff₀ hρ]; linarith
  refine ((riemannLiouvilleIntegrable_iff).mp (riemannLiouvilleIntegrable_sub_rpow hα hβ 0
    (x ^ ρ))).congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
  dsimp only; rw [sub_zero, ← Real.rpow_mul hu.1.le, show ρ⁻¹ * γ = γ / ρ by ring]

/-- Power-evaluation rule from basepoint $a = 0$ ($\rho > 0$, $\alpha > 0$, $\gamma > -\rho$,
$x > 0$). -/
theorem katugampolaIntegral_rpow_zero {ρ α γ x : ℝ} (hρ : 0 < ρ) (hα : 0 < α) (hγ : -ρ < γ)
    (hx : 0 < x) :
    katugampolaIntegral ρ α 0 (fun t : ℝ ↦ t ^ γ) x =
      ρ ^ (-α) * (Real.Gamma (γ / ρ + 1) / Real.Gamma (α + γ / ρ + 1)) * x ^ (ρ * α + γ) := by
  have hcongr : katugampolaIntegral ρ α 0 (fun t ↦ t ^ γ) x =
      katugampolaIntegral ρ α 0 (fun t ↦ (t ^ ρ) ^ (γ / ρ)) x :=
    katugampolaIntegral_congr fun t ht ↦ by rw [← Real.rpow_mul ht.1.le, mul_div_cancel₀ _ hρ.ne']
  rw [hcongr, katugampolaIntegral_comp_rpow_eq_riemannLiouvilleIntegral (g := fun u : ℝ ↦
    u ^ (γ / ρ)) hρ le_rfl hx.le, Real.zero_rpow hρ.ne']
  have heq : riemannLiouvilleIntegral α 0 (fun u : ℝ ↦ u ^ (γ / ρ)) (x ^ ρ) =
      riemannLiouvilleIntegral α 0 (fun u : ℝ ↦ (u - 0) ^ (γ / ρ)) (x ^ ρ) :=
    riemannLiouvilleIntegral_congr fun _ _ ↦ by simp
  have hβ : -1 < γ / ρ := by rw [lt_div_iff₀ hρ]; linarith
  rw [heq, riemannLiouvilleIntegral_sub_rpow hα hβ (Real.rpow_pos_of_pos hx ρ), sub_zero,
    smul_eq_mul, ← Real.rpow_mul hx.le, show ρ * (α + γ / ρ) = ρ * α + γ by field_simp [hρ.ne']]
  ring

/-- Positive non-vacuity witness for `KatugampolaIntegrable`. -/
theorem exists_katugampolaIntegrable [Nontrivial E] {ρ α a x : ℝ} (hρ : 0 < ρ) (hα : 0 < α)
    (ha : 0 ≤ a) : ∃ f : ℝ → E, f ≠ 0 ∧ KatugampolaIntegrable ρ α a f x := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact ⟨fun _ ↦ v, fun h ↦ hv (congrFun h 0),
    ContinuousOn.katugampolaIntegrable hα hρ ha continuousOn_const⟩

/-- Negative non-tautology witness for `KatugampolaIntegrable` ($0 \le a < x$). -/
theorem exists_not_katugampolaIntegrable [Nontrivial E] {ρ α a x : ℝ} (hρ : 0 < ρ) (hα : 0 < α)
    (ha : 0 ≤ a) (hax : a < x) : ∃ f : ℝ → E, ¬ KatugampolaIntegrable ρ α a f x := by
  obtain ⟨g, hg⟩ := exists_not_riemannLiouvilleIntegrable (E := E) hα
    (Real.rpow_lt_rpow ha hax hρ)
  refine ⟨fun t ↦ g (t ^ ρ), fun h ↦ hg ?_⟩
  rw [katugampolaIntegrable_iff_riemannLiouvilleIntegrable hρ ha (ha.trans hax.le),
    riemannLiouvilleIntegrable_iff] at h
  rw [riemannLiouvilleIntegrable_iff]
  exact h.congr_fun (fun u hu ↦ by dsimp only; rw [Real.rpow_inv_rpow
    ((Real.rpow_nonneg ha ρ).trans hu.1.le) hρ.ne']) measurableSet_Ioo

/-- Positive non-vacuity witness for `KatugampolaIntegrableRight`. -/
theorem exists_katugampolaIntegrableRight [Nontrivial E] {ρ α b x : ℝ} (hρ : 0 < ρ) (hα : 0 < α)
    (hx : 0 ≤ x) : ∃ f : ℝ → E, f ≠ 0 ∧ KatugampolaIntegrableRight ρ α b f x := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact ⟨fun _ ↦ v, fun h ↦ hv (congrFun h 0),
    ContinuousOn.katugampolaIntegrableRight hα hρ hx continuousOn_const⟩

/-- Negative non-tautology witness for `KatugampolaIntegrableRight` ($0 \le x < b$). -/
theorem exists_not_katugampolaIntegrableRight [Nontrivial E] {ρ α b x : ℝ} (hρ : 0 < ρ)
    (hα : 0 < α) (hx : 0 ≤ x) (hxb : x < b) :
    ∃ f : ℝ → E, ¬ KatugampolaIntegrableRight ρ α b f x := by
  obtain ⟨g, hg⟩ := exists_not_riemannLiouvilleIntegrableRight (E := E) hα
    (Real.rpow_lt_rpow hx hxb hρ)
  refine ⟨fun t ↦ g (t ^ ρ), fun h ↦ hg ?_⟩
  rw [katugampolaIntegrableRight_iff_riemannLiouvilleIntegrableRight hρ hx (hx.trans hxb.le),
    riemannLiouvilleIntegrableRight_iff] at h
  rw [riemannLiouvilleIntegrableRight_iff]
  exact h.congr_fun (fun u hu ↦ by dsimp only; rw [Real.rpow_inv_rpow
    ((Real.rpow_nonneg hx ρ).trans hu.1.le) hρ.ne']) measurableSet_Ioo

end KatugampolaOps
end MeasureTheory.Katugampola
