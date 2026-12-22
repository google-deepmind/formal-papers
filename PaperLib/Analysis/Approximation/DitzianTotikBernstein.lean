module

public import PaperLib.Algebra.Polynomial.ConstructiveApproximationCarleman.BernsteinOperator
public import PaperLib.Analysis.Polynomial.Bernstein
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Ditzian--Totik Weighted Sobolev Spaces and Iterated Bernstein Boolean Sums

Ditzian--Totik step weights $\varphi_{a, b}(x) = \sqrt{(x - a)(b - x)}$ and weighted Sobolev
spaces $W_r([a, b])$ ($r \ge 1$) on compact intervals $[a, b]$, together with iterated Boolean sums
$B_{m, \ell}^{[a, b]} = I - (I - B_m^{[a, b]})^\ell$ of interval Bernstein operators, their
collocation matrix representation $C_{m, \ell} = \sum_{s = 0}^{\ell - 1} (I - A)^s$, dyadic
fast-evaluation recurrences, row-sum stability $\|C_{m, \ell}\|_\infty \le 2^\ell - 1$, and exact
quadratic saturation on $[0, 1]$.

## Main declarations
- `Approximation.ditzianTotikWeight`, `Approximation.intervalSupNorm`,
  `Approximation.ditzianTotikSeminorm`, `Approximation.ditzianTotikSobolevNorm`,
  `Approximation.InDitzianTotikSobolev`.
- `Approximation.InDitzianTotikSobolev.zero`, `Approximation.InDitzianTotikSobolev.add`,
  `Approximation.InDitzianTotikSobolev.smul`, `Approximation.InDitzianTotikSobolev.sub`,
  `Approximation.InDitzianTotikSobolev.of_contDiffOn`,
  `Approximation.exists_not_differentiableAt_inDitzianTotikSobolev`.
- `Approximation.bernsteinGridNode`, `Approximation.iteratedBernsteinOp`,
  `Approximation.bernsteinCollocationMatrix`, `Approximation.iteratedBernsteinMatrix`,
  `Approximation.iteratedBernsteinOp_eq_sum_matrix`,
  `Approximation.iteratedBernsteinMatrix_two_pow`, `Approximation.iteratedBernsteinOp_two_pow`,
  `Approximation.row_abs_sum_iteratedBernsteinMatrix_le`,
  `Approximation.iteratedBernsteinOp_unit_sq`.

## References

* Luisa Fermo, Domenico Mezzanotte, Donatella Occorsio, *A product integration rule on
  equispaced nodes for highly oscillating integrals*, arXiv:2207.08881 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Approximation

/-! ### Ditzian--Totik Step Weight and Weighted Sobolev Spaces -/

/-- The Ditzian--Totik step weight $\varphi_{a, b}(x) = \sqrt{(x - a)(b - x)}$ on $[a, b]$. -/
noncomputable def ditzianTotikWeight (a b x : ℝ) : ℝ :=
  Real.sqrt ((x - a) * (b - x))

/-- Definitional unfolding of `Approximation.ditzianTotikWeight`. -/
lemma ditzianTotikWeight_def (a b x : ℝ) :
    ditzianTotikWeight a b x = Real.sqrt ((x - a) * (b - x)) := rfl

/-- Left-endpoint vanishing of `ditzianTotikWeight`. -/
@[simp, grind =]
theorem ditzianTotikWeight_left (a b : ℝ) : ditzianTotikWeight a b a = 0 := by
  simp [ditzianTotikWeight_def]

/-- Right-endpoint vanishing of `ditzianTotikWeight`. -/
@[simp, grind =]
theorem ditzianTotikWeight_right (a b : ℝ) : ditzianTotikWeight a b b = 0 := by
  simp [ditzianTotikWeight_def]

/-- Nonnegativity of `ditzianTotikWeight` everywhere on $\mathbb{R}$. -/
theorem ditzianTotikWeight_nonneg (a b x : ℝ) : 0 ≤ ditzianTotikWeight a b x :=
  Real.sqrt_nonneg _

/-- Strict positivity of `ditzianTotikWeight a b x` on the open interval $(a, b)$. -/
theorem ditzianTotikWeight_pos_of_mem_Ioo {a b x : ℝ} (hx : x ∈ Set.Ioo a b) :
    0 < ditzianTotikWeight a b x :=
  Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))

/-- Square identity $(\varphi_{a, b}(x))^2 = (x - a)(b - x)$ on $[a, b]$. -/
theorem ditzianTotikWeight_sq_of_mem_Icc {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    ditzianTotikWeight a b x ^ 2 = (x - a) * (b - x) :=
  Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2))

/-- AM--GM upper bound $\varphi_{a, b}(x) \le (b - a) / 2$ for $x \in [a, b]$. -/
theorem ditzianTotikWeight_le_half_length {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    ditzianTotikWeight a b x ≤ (b - a) / 2 := by
  rw [ditzianTotikWeight_def, Real.sqrt_le_iff]
  refine ⟨by linarith [hx.1, hx.2], ?_⟩
  nlinarith [sq_nonneg ((x - a) - (b - x))]

/-- Affine pullback identity $\varphi_{a, b}(a + u(b - a)) = (b - a)\,\varphi_{0, 1}(u)$
for $a \le b$. -/
theorem ditzianTotikWeight_affine_pullback {a b : ℝ} (hab : a ≤ b) (u : ℝ) :
    ditzianTotikWeight a b (a + u * (b - a)) = (b - a) * ditzianTotikWeight 0 1 u := by
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hprod : (a + u * (b - a) - a) * (b - (a + u * (b - a))) =
      (b - a) ^ 2 * ((u - 0) * (1 - u)) := by ring
  rw [ditzianTotikWeight_def, ditzianTotikWeight_def, hprod,
    Real.sqrt_mul (sq_nonneg (b - a)), Real.sqrt_sq hba]

/-- Uniform supremum norm $\|f\|_{C([a, b])} = \sup_{x \in [a, b]} |f(x)|$. -/
noncomputable def intervalSupNorm (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ |f x|) '' Set.Icc a b)

/-- Definitional unfolding of `Approximation.intervalSupNorm`. -/
lemma intervalSupNorm_def (a b : ℝ) (f : ℝ → ℝ) :
    intervalSupNorm a b f = sSup ((fun x ↦ |f x|) '' Set.Icc a b) := rfl

/-- Nonnegativity of `intervalSupNorm a b f`. -/
theorem intervalSupNorm_nonneg (a b : ℝ) (f : ℝ → ℝ) : 0 ≤ intervalSupNorm a b f :=
  Real.sSup_nonneg <| by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _

/-- Pointwise bound $|f(x)| \le \|f\|_{C([a, b])}$ for continuous $f$ on $[a, b]$. -/
theorem abs_le_intervalSupNorm {a b x : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hx : x ∈ Set.Icc a b) : |f x| ≤ intervalSupNorm a b f :=
  le_csSup (isCompact_Icc.image_of_continuousOn hf.abs).bddAbove ⟨x, hx, rfl⟩

/-- Upper bound $\|f\|_{C([a, b])} \le M$ when $0 \le M$ and $|f(x)| \le M$ on $[a, b]$. -/
theorem intervalSupNorm_le {a b M : ℝ} (hM : 0 ≤ M) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc a b, |f x| ≤ M) : intervalSupNorm a b f ≤ M :=
  Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact hf x hx) hM

/-- Zero function has zero `intervalSupNorm`. -/
@[simp]
theorem intervalSupNorm_zero (a b : ℝ) : intervalSupNorm a b (fun _ ↦ 0) = 0 :=
  le_antisymm (intervalSupNorm_le le_rfl (by simp)) (intervalSupNorm_nonneg a b _)

/-- Homogeneity of `intervalSupNorm` under scalar multiplication on continuous functions. -/
theorem intervalSupNorm_smul {a b : ℝ} (c : ℝ) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    intervalSupNorm a b (fun x ↦ c * f x) = |c| * intervalSupNorm a b f := by
  refine le_antisymm ?_ ?_
  · refine intervalSupNorm_le (mul_nonneg (abs_nonneg c) (intervalSupNorm_nonneg a b f))
      fun x hx ↦ ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le_intervalSupNorm hf hx) (abs_nonneg c)
  · by_cases hc : c = 0
    · simp [hc]
    · have hc_pos : 0 < |c| := abs_pos.mpr hc
      rw [mul_comm, ← le_div_iff₀ hc_pos]
      refine intervalSupNorm_le
        (div_nonneg (intervalSupNorm_nonneg a b _) hc_pos.le) fun x hx ↦ ?_
      rw [le_div_iff₀ hc_pos, mul_comm, ← abs_mul]
      exact abs_le_intervalSupNorm (continuousOn_const.mul hf) hx

/-- Triangle inequality for `intervalSupNorm` on continuous functions. -/
theorem intervalSupNorm_add_le {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) :
    intervalSupNorm a b (fun x ↦ f x + g x) ≤ intervalSupNorm a b f + intervalSupNorm a b g := by
  refine intervalSupNorm_le
    (add_nonneg (intervalSupNorm_nonneg a b f) (intervalSupNorm_nonneg a b g)) fun x hx ↦ ?_
  calc |f x + g x| ≤ |f x| + |g x| := abs_add_le _ _
    _ ≤ intervalSupNorm a b f + intervalSupNorm a b g :=
      add_le_add (abs_le_intervalSupNorm hf hx) (abs_le_intervalSupNorm hg hx)

/-- Ditzian--Totik weighted $r$-th Sobolev seminorm
$|f|_{W_r([a, b])} = \|\varphi_{a, b}^r f^{(r)}\|_{L^\infty(a, b)}$. -/
noncomputable def ditzianTotikSeminorm (a b : ℝ) (r : ℕ) (f : ℝ → ℝ) : ℝ :=
  (eLpNorm (fun x ↦ ditzianTotikWeight a b x ^ r * iteratedDeriv r f x) ⊤
    (volume.restrict (Set.Ioo a b))).toReal

/-- Definitional unfolding of `Approximation.ditzianTotikSeminorm`. -/
lemma ditzianTotikSeminorm_def (a b : ℝ) (r : ℕ) (f : ℝ → ℝ) :
    ditzianTotikSeminorm a b r f =
      (eLpNorm (fun x ↦ ditzianTotikWeight a b x ^ r * iteratedDeriv r f x) ⊤
        (volume.restrict (Set.Ioo a b))).toReal := rfl

/-- Nonnegativity of `ditzianTotikSeminorm`. -/
theorem ditzianTotikSeminorm_nonneg (a b : ℝ) (r : ℕ) (f : ℝ → ℝ) :
    0 ≤ ditzianTotikSeminorm a b r f :=
  ENNReal.toReal_nonneg

/-- Ditzian--Totik weighted Sobolev norm
$\|f\|_{W_r([a, b])} = \|f\|_{C([a, b])} + |f|_{W_r([a, b])}$. -/
noncomputable def ditzianTotikSobolevNorm (a b : ℝ) (r : ℕ) (f : ℝ → ℝ) : ℝ :=
  intervalSupNorm a b f + ditzianTotikSeminorm a b r f

/-- Definitional unfolding of `Approximation.ditzianTotikSobolevNorm`. -/
lemma ditzianTotikSobolevNorm_def (a b : ℝ) (r : ℕ) (f : ℝ → ℝ) :
    ditzianTotikSobolevNorm a b r f = intervalSupNorm a b f + ditzianTotikSeminorm a b r f := rfl

/-- Nonnegativity of `ditzianTotikSobolevNorm`. -/
theorem ditzianTotikSobolevNorm_nonneg (a b : ℝ) (r : ℕ) (f : ℝ → ℝ) :
    0 ≤ ditzianTotikSobolevNorm a b r f :=
  add_nonneg (intervalSupNorm_nonneg a b f) (ditzianTotikSeminorm_nonneg a b r f)

/-- Membership predicate $f \in W_r([a, b])$ ($r \ge 1$) for the Ditzian--Totik weighted Sobolev
space on $[a, b]$: $f$ is continuous on $[a, b]$, $(r - 1)$-times continuously differentiable on
$(a, b)$, and admits a measurable locally integrable $r$-th weak derivative $g$ on $(a, b)$
satisfying $f^{(r - 1)}(x) - f^{(r - 1)}(c) = \int_c^x g(t)\,\mathrm{d}t$ on every compact
subinterval $[c, d] \subseteq (a, b)$ with $\varphi_{a, b}^r g \in L^\infty(a, b)$. -/
def InDitzianTotikSobolev (a b : ℝ) (r : ℕ) (f : ℝ → ℝ) : Prop :=
  1 ≤ r ∧
  ContinuousOn f (Set.Icc a b) ∧
  ContDiffOn ℝ (r - 1) f (Set.Ioo a b) ∧
  ∃ g : ℝ → ℝ,
    AEStronglyMeasurable (fun x ↦ ditzianTotikWeight a b x ^ r * g x)
      (volume.restrict (Set.Ioo a b)) ∧
    (∀ c d : ℝ, a < c → c ≤ d → d < b → IntervalIntegrable g volume c d) ∧
    (∀ c d : ℝ, a < c → c ≤ d → d < b → ∀ x ∈ Set.Icc c d,
      iteratedDeriv (r - 1) f x - iteratedDeriv (r - 1) f c = ∫ t in c..x, g t) ∧
    eLpNorm (fun x ↦ ditzianTotikWeight a b x ^ r * g x) ⊤
      (volume.restrict (Set.Ioo a b)) ≠ ⊤

/-- Definitional unfolding of `Approximation.InDitzianTotikSobolev`. -/
lemma inDitzianTotikSobolev_def (a b : ℝ) (r : ℕ) (f : ℝ → ℝ) :
    InDitzianTotikSobolev a b r f =
      (1 ≤ r ∧
       ContinuousOn f (Set.Icc a b) ∧
       ContDiffOn ℝ (r - 1) f (Set.Ioo a b) ∧
       ∃ g : ℝ → ℝ,
         AEStronglyMeasurable (fun x ↦ ditzianTotikWeight a b x ^ r * g x)
           (volume.restrict (Set.Ioo a b)) ∧
         (∀ c d : ℝ, a < c → c ≤ d → d < b → IntervalIntegrable g volume c d) ∧
         (∀ c d : ℝ, a < c → c ≤ d → d < b → ∀ x ∈ Set.Icc c d,
           iteratedDeriv (r - 1) f x - iteratedDeriv (r - 1) f c = ∫ t in c..x, g t) ∧
         eLpNorm (fun x ↦ ditzianTotikWeight a b x ^ r * g x) ⊤
           (volume.restrict (Set.Ioo a b)) ≠ ⊤) := rfl

namespace InDitzianTotikSobolev

/-- The zero function belongs to $W_r([a, b])$ for every $r \ge 1$. -/
theorem zero (a b : ℝ) {r : ℕ} (hr : 1 ≤ r) : InDitzianTotikSobolev a b r (fun _ ↦ 0) := by
  refine ⟨hr, continuousOn_const, contDiffOn_const, fun _ ↦ 0,
    by simpa using (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ ↦ (0 : ℝ)) _),
    fun _ _ _ _ _ ↦ intervalIntegrable_const, fun _ _ _ _ _ x _ ↦ ?_, by simp⟩
  by_cases hr1 : r - 1 = 0 <;> simp [hr1]

private lemma iteratedDeriv_add_on_Ioo {f g : ℝ → ℝ} {a b : ℝ} {k : ℕ}
    (hf : ContDiffOn ℝ k f (Set.Ioo a b)) (hg : ContDiffOn ℝ k g (Set.Ioo a b))
    {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    iteratedDeriv k (fun y ↦ f y + g y) x = iteratedDeriv k f x + iteratedDeriv k g x := by
  rw [← iteratedDerivWithin_of_isOpen isOpen_Ioo hx,
    ← iteratedDerivWithin_of_isOpen isOpen_Ioo hx,
    ← iteratedDerivWithin_of_isOpen isOpen_Ioo hx]
  exact iteratedDerivWithin_add (hf := hf.contDiffWithinAt hx) (hg := hg.contDiffWithinAt hx)
    hx isOpen_Ioo.uniqueDiffOn

private lemma iteratedDeriv_smul_on_Ioo (c : ℝ) {f : ℝ → ℝ} {a b : ℝ} {k : ℕ}
    {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    iteratedDeriv k (fun y ↦ c * f y) x = c * iteratedDeriv k f x := by
  rw [← iteratedDerivWithin_of_isOpen isOpen_Ioo hx,
    ← iteratedDerivWithin_of_isOpen isOpen_Ioo hx]
  simp

/-- Sum closure of $W_r([a, b])$. -/
theorem add {a b : ℝ} {r : ℕ} {f g : ℝ → ℝ}
    (hf : InDitzianTotikSobolev a b r f) (hg : InDitzianTotikSobolev a b r g) :
    InDitzianTotikSobolev a b r (fun x ↦ f x + g x) := by
  rcases hf with ⟨hr, hf_cont, hf_cd, df, hdf_meas, hdf_int, hdf_ftc, hdf_lp⟩
  rcases hg with ⟨_, hg_cont, hg_cd, dg, hdg_meas, hdg_int, hdg_ftc, hdg_lp⟩
  have hsum : (fun x ↦ ditzianTotikWeight a b x ^ r * (df x + dg x)) =
      (fun x ↦ ditzianTotikWeight a b x ^ r * df x) +
        (fun x ↦ ditzianTotikWeight a b x ^ r * dg x) := by
    ext x; simp [mul_add]
  refine ⟨hr, hf_cont.add hg_cont, hf_cd.add hg_cd, fun x ↦ df x + dg x,
    hsum ▸ hdf_meas.add hdg_meas,
    fun c d hac hcd hdb ↦ (hdf_int c d hac hcd hdb).add (hdg_int c d hac hcd hdb),
    fun c d hac hcd hdb x hx ↦ ?_, ?_⟩
  · have hc_mem : c ∈ Set.Ioo a b := ⟨hac, lt_of_le_of_lt hcd hdb⟩
    have hx_mem : x ∈ Set.Ioo a b := ⟨lt_of_lt_of_le hac hx.1, lt_of_le_of_lt hx.2 hdb⟩
    have hsub_u : Set.uIcc c x ⊆ Set.uIcc c d := by
      rw [Set.uIcc_of_le hx.1, Set.uIcc_of_le hcd]
      exact Set.Icc_subset_Icc_right hx.2
    rw [iteratedDeriv_add_on_Ioo hf_cd hg_cd hx_mem,
      iteratedDeriv_add_on_Ioo hf_cd hg_cd hc_mem,
      intervalIntegral.integral_add
        ((hdf_int c d hac hcd hdb).mono_set hsub_u)
        ((hdg_int c d hac hcd hdb).mono_set hsub_u),
      ← hdf_ftc c d hac hcd hdb x hx, ← hdg_ftc c d hac hcd hdb x hx]
    ring
  · rw [hsum]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hdf_lp, hdg_lp⟩)
      (eLpNorm_add_le (by norm_num))

/-- Scalar-multiplication closure of $W_r([a, b])$. -/
theorem smul {a b : ℝ} {r : ℕ} (c : ℝ) {f : ℝ → ℝ} (hf : InDitzianTotikSobolev a b r f) :
    InDitzianTotikSobolev a b r (fun x ↦ c * f x) := by
  rcases hf with ⟨hr, hf_cont, hf_cd, df, hdf_meas, hdf_int, hdf_ftc, hdf_lp⟩
  have hmul : (fun x ↦ ditzianTotikWeight a b x ^ r * (c * df x)) =
      c • (fun x ↦ ditzianTotikWeight a b x ^ r * df x) := by
    ext x; simp [smul_eq_mul]; ring
  refine ⟨hr, continuousOn_const.mul hf_cont, contDiffOn_const.mul hf_cd, fun x ↦ c * df x,
    hmul ▸ hdf_meas.const_smul c,
    fun u v hau huv hvb ↦ (hdf_int u v hau huv hvb).const_mul c,
    fun u v hau huv hvb x hx ↦ ?_, ?_⟩
  · have hu_mem : u ∈ Set.Ioo a b := ⟨hau, lt_of_le_of_lt huv hvb⟩
    have hx_mem : x ∈ Set.Ioo a b := ⟨lt_of_lt_of_le hau hx.1, lt_of_le_of_lt hx.2 hvb⟩
    rw [iteratedDeriv_smul_on_Ioo c hx_mem, iteratedDeriv_smul_on_Ioo c hu_mem,
      intervalIntegral.integral_const_mul, ← hdf_ftc u v hau huv hvb x hx]
    ring
  · rw [hmul, eLpNorm_const_smul]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hdf_lp

/-- Difference closure of $W_r([a, b])$. -/
theorem sub {a b : ℝ} {r : ℕ} {f g : ℝ → ℝ}
    (hf : InDitzianTotikSobolev a b r f) (hg : InDitzianTotikSobolev a b r g) :
    InDitzianTotikSobolev a b r (fun x ↦ f x - g x) := by
  have hsub : (fun x ↦ f x - g x) = (fun x ↦ f x + (-1) * g x) := by ext x; ring
  rw [hsub]; exact hf.add (hg.smul (-1))

/-- Any function $f \in C^r([a, b])$ belongs to $W_r([a, b])$ for $r \ge 1$, with explicit
seminorm bound $|f|_{W_r([a, b])} \le ((b - a)/2)^r \|f^{(r)}\|_{C([a, b])}$. -/
theorem of_contDiffOn {a b : ℝ} (hab : a < b) {r : ℕ} (hr : 1 ≤ r) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ r f (Set.Icc a b)) :
    InDitzianTotikSobolev a b r f ∧
      ditzianTotikSeminorm a b r f ≤
        ((b - a) / 2) ^ r * intervalSupNorm a b (iteratedDerivWithin r f (Set.Icc a b)) := by
  have hf_cont : ContinuousOn f (Set.Icc a b) := hf.continuousOn
  have hf_sub : ContDiffOn ℝ (r - 1) f (Set.Ioo a b) :=
    (hf.mono Set.Ioo_subset_Icc_self).of_le (Nat.cast_le.mpr (Nat.sub_le r 1))
  have hf_r_within : ContinuousOn (iteratedDerivWithin r f (Set.Icc a b)) (Set.Icc a b) :=
    hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)
  have heq_Ioo : Set.EqOn (iteratedDeriv r f) (iteratedDerivWithin r f (Set.Icc a b))
      (Set.Ioo a b) := fun x hx ↦ by
    have hcdAt : ContDiffAt ℝ r f x :=
      (hf.contDiffWithinAt (Set.Ioo_subset_Icc_self hx)).contDiffAt (Icc_mem_nhds hx.1 hx.2)
    exact (iteratedDerivWithin_eq_iteratedDeriv
      (uniqueDiffOn_Icc hab) hcdAt (Set.Ioo_subset_Icc_self hx)).symm
  have hf_r_Ioo : ContinuousOn (iteratedDeriv r f) (Set.Ioo a b) :=
    (hf_r_within.mono Set.Ioo_subset_Icc_self).congr heq_Ioo
  have hwt_cont : Continuous (fun x ↦ ditzianTotikWeight a b x ^ r) :=
    ((continuous_id.sub continuous_const).mul
      (continuous_const.sub continuous_id)).sqrt.pow r
  have hmeas : AEStronglyMeasurable (fun x ↦ ditzianTotikWeight a b x ^ r * iteratedDeriv r f x)
      (volume.restrict (Set.Ioo a b)) :=
    ((hwt_cont.continuousOn.mul hf_r_Ioo).aestronglyMeasurable measurableSet_Ioo)
  have hM_nonneg : 0 ≤ ((b - a) / 2) ^ r *
      intervalSupNorm a b (iteratedDerivWithin r f (Set.Icc a b)) :=
    mul_nonneg (pow_nonneg (by linarith) r) (intervalSupNorm_nonneg a b _)
  have hpt : ∀ x ∈ Set.Ioo a b,
      ‖ditzianTotikWeight a b x ^ r * iteratedDeriv r f x‖ ≤
        ((b - a) / 2) ^ r * intervalSupNorm a b (iteratedDerivWithin r f (Set.Icc a b)) := by
    intro x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (ditzianTotikWeight_nonneg a b x) r),
      heq_Ioo hx]
    exact mul_le_mul
      (pow_le_pow_left₀ (ditzianTotikWeight_nonneg a b x)
        (ditzianTotikWeight_le_half_length (Set.Ioo_subset_Icc_self hx)) r)
      (abs_le_intervalSupNorm hf_r_within (Set.Ioo_subset_Icc_self hx))
      (abs_nonneg _) (pow_nonneg (by linarith) r)
  have hae_bound : ∀ᵐ x ∂(volume.restrict (Set.Ioo a b)),
      ‖ditzianTotikWeight a b x ^ r * iteratedDeriv r f x‖ ≤
        ((b - a) / 2) ^ r * intervalSupNorm a b (iteratedDerivWithin r f (Set.Icc a b)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hpt x hx
  have hlp_le : eLpNorm (fun x ↦ ditzianTotikWeight a b x ^ r * iteratedDeriv r f x) ⊤
      (volume.restrict (Set.Ioo a b)) ≤
      ENNReal.ofReal (((b - a) / 2) ^ r *
        intervalSupNorm a b (iteratedDerivWithin r f (Set.Icc a b))) := by
    rw [eLpNorm_exponent_top hmeas]
    exact eLpNormEssSup_le_of_ae_bound hae_bound
  refine ⟨⟨hr, hf_cont, hf_sub, iteratedDeriv r f, hmeas, ?_, ?_,
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlp_le⟩, ?_⟩
  · intro c d hac hcd hdb
    refine (hf_r_Ioo.mono ?_).intervalIntegrable_of_Icc hcd
    exact Set.Icc_subset_Ioo hac hdb
  · intro c d hac hcd hdb x hx
    have hsub_Ioo : Set.Icc c x ⊆ Set.Ioo a b :=
      Set.Icc_subset_Ioo hac (lt_of_le_of_lt hx.2 hdb)
    have hdiffOn_within :
        DifferentiableOn ℝ (iteratedDerivWithin (r - 1) f (Set.Ioo a b)) (Set.Ioo a b) :=
      (hf.mono Set.Ioo_subset_Icc_self).differentiableOn_iteratedDerivWithin
        (Nat.cast_lt.mpr (Nat.sub_lt hr zero_lt_one)) isOpen_Ioo.uniqueDiffOn
    have hderiv : ∀ t ∈ Set.Icc c x,
        HasDerivAt (iteratedDeriv (r - 1) f) (iteratedDeriv r f t) t := by
      intro t ht
      have ht_Ioo : t ∈ Set.Ioo a b := hsub_Ioo ht
      have hdiff_w : DifferentiableAt ℝ (iteratedDerivWithin (r - 1) f (Set.Ioo a b)) t :=
        (hdiffOn_within t ht_Ioo).differentiableAt (isOpen_Ioo.mem_nhds ht_Ioo)
      have hev_eq : iteratedDeriv (r - 1) f =ᶠ[𝓝 t]
          iteratedDerivWithin (r - 1) f (Set.Ioo a b) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht_Ioo] with y hy
        exact (iteratedDerivWithin_of_isOpen isOpen_Ioo hy).symm
      have hdiff : DifferentiableAt ℝ (iteratedDeriv (r - 1) f) t :=
        hdiff_w.congr_of_eventuallyEq hev_eq
      have hsucc : deriv (iteratedDeriv (r - 1) f) t = iteratedDeriv r f t := by
        rw [← iteratedDeriv_succ, Nat.sub_add_cancel hr]
      rw [← hsucc]
      exact hdiff.hasDerivAt
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := c) (b := x)
      (fun t ht ↦ hderiv t (Set.uIcc_of_le hx.1 ▸ ht))
      ((hf_r_Ioo.mono hsub_Ioo).intervalIntegrable_of_Icc hx.1)
    exact hint.symm
  · calc ditzianTotikSeminorm a b r f
        ≤ (ENNReal.ofReal (((b - a) / 2) ^ r *
            intervalSupNorm a b (iteratedDerivWithin r f (Set.Icc a b)))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hlp_le
      _ = ((b - a) / 2) ^ r *
            intervalSupNorm a b (iteratedDerivWithin r f (Set.Icc a b)) :=
          ENNReal.toReal_ofReal hM_nonneg

end InDitzianTotikSobolev

/-- Non-constant endpoint-singular witness: $f(x) = \sqrt{x - a}$ on $[a, b]$ ($a < b$) satisfies
$f(a) \neq f(b)$ and belongs to $W_1([a, b])$ even though $f$ fails to be differentiable at the
left endpoint $x = a$. -/
theorem exists_not_differentiableAt_inDitzianTotikSobolev {a b : ℝ} (hab : a < b) :
    ∃ f : ℝ → ℝ, InDitzianTotikSobolev a b 1 f ∧ f a ≠ f b ∧ ¬ DifferentiableAt ℝ f a := by
  let f : ℝ → ℝ := fun x ↦ Real.sqrt (x - a)
  let g : ℝ → ℝ := fun x ↦ (2 * Real.sqrt (x - a))⁻¹
  have hf_cont : ContinuousOn f (Set.Icc a b) :=
    (continuous_id.sub continuous_const).sqrt.continuousOn
  have hderiv_Ioo : ∀ x ∈ Set.Ioo a b, HasDerivAt f (g x) x := by
    intro x hx
    have hpos : 0 < x - a := sub_pos.mpr hx.1
    simpa [f, g, one_div] using HasDerivAt.sqrt ((hasDerivAt_id x).sub_const a) hpos.ne'
  have hg_cont_Ioo : ContinuousOn g (Set.Ioo a b) := by
    intro x hx
    have hpos : 0 < x - a := sub_pos.mpr hx.1
    have hcontAt : ContinuousAt g x := by
      refine (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).sqrt)).inv₀ ?_
      exact mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.mpr hpos)
    exact hcontAt.continuousWithinAt
  have hwt_cont : Continuous (fun x ↦ ditzianTotikWeight a b x ^ 1) :=
    ((continuous_id.sub continuous_const).mul (continuous_const.sub continuous_id)).sqrt.pow 1
  have hmeas : AEStronglyMeasurable (fun x ↦ ditzianTotikWeight a b x ^ 1 * g x)
      (volume.restrict (Set.Ioo a b)) :=
    ((hwt_cont.continuousOn.mul hg_cont_Ioo).aestronglyMeasurable measurableSet_Ioo)
  have hae_bound : ∀ᵐ x ∂(volume.restrict (Set.Ioo a b)),
      ‖ditzianTotikWeight a b x ^ 1 * g x‖ ≤ Real.sqrt (b - a) / 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hxa : 0 < x - a := sub_pos.mpr hx.1
    have hsimpl : ditzianTotikWeight a b x ^ 1 * g x = Real.sqrt (b - x) / 2 := by
      rw [pow_one, ditzianTotikWeight_def, Real.sqrt_mul hxa.le]
      dsimp only [g]
      have hsq : Real.sqrt (x - a) ≠ 0 := Real.sqrt_ne_zero'.mpr hxa
      field_simp [hsq]
    rw [hsimpl, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith [hx.1])) zero_le_two
  have hlp_le : eLpNorm (fun x ↦ ditzianTotikWeight a b x ^ 1 * g x) ⊤
      (volume.restrict (Set.Ioo a b)) ≤ ENNReal.ofReal (Real.sqrt (b - a) / 2) := by
    rw [eLpNorm_exponent_top hmeas]
    exact eLpNormEssSup_le_of_ae_bound hae_bound
  refine ⟨f, ⟨le_rfl, hf_cont, ?_, g, hmeas, ?_, ?_,
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlp_le⟩, ?_, ?_⟩
  · simpa using hf_cont.mono Set.Ioo_subset_Icc_self
  · intro c d hac hcd hdb
    exact (hg_cont_Ioo.mono (Set.Icc_subset_Ioo hac hdb)).intervalIntegrable_of_Icc hcd
  · intro c d hac hcd hdb x hx
    simp only [Nat.sub_self, iteratedDeriv_zero]
    have hsub : Set.Icc c x ⊆ Set.Ioo a b := Set.Icc_subset_Ioo hac (lt_of_le_of_lt hx.2 hdb)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := c) (b := x)
      (fun t ht ↦ hderiv_Ioo t (hsub (Set.uIcc_of_le hx.1 ▸ ht)))
      ((hg_cont_Ioo.mono hsub).intervalIntegrable_of_Icc hx.1)
    exact hint.symm
  · simp only [f, sub_self, Real.sqrt_zero]
    exact (Real.sqrt_pos.mpr (sub_pos.mpr hab)).ne
  · intro hdiff
    have htend : Tendsto (fun h : ℝ ↦ h⁻¹ * (f (a + h) - f a)) (𝓝[>] 0) (𝓝 (deriv f a)) := by
      have h0 : Tendsto (fun h : ℝ ↦ h⁻¹ • (f (a + h) - f a)) (𝓝[≠] 0) (𝓝 (deriv f a)) :=
        hdiff.hasDerivAt.tendsto_slope_zero
      simpa [smul_eq_mul] using h0.mono_left (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h)
    let B : ℝ := max 2 (deriv f a + 1)
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
    have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), B ≤ h⁻¹ * (f (a + h) - f a) := by
      filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < (1 / B) ^ 2)] with h hh
      have hh0 : 0 < h := hh.1
      have hfa : f a = 0 := by simp [f]
      have hfah : f (a + h) = Real.sqrt h := by simp [f]
      rw [hfa, hfah, sub_zero]
      have hsqrt_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh0
      have hsqrt_lt : Real.sqrt h < 1 / B := by
        rw [Real.sqrt_lt' (by positivity)]; exact hh.2
      have hmul : h⁻¹ * Real.sqrt h = (Real.sqrt h)⁻¹ := by
        calc h⁻¹ * Real.sqrt h
            = (Real.sqrt h * Real.sqrt h)⁻¹ * Real.sqrt h := by rw [Real.mul_self_sqrt hh0.le]
          _ = (Real.sqrt h)⁻¹ := by field_simp [hsqrt_pos.ne']
      rw [hmul]
      exact (le_inv_comm₀ hB_pos hsqrt_pos).mpr (by simpa [one_div] using hsqrt_lt.le)
    have hle : B ≤ deriv f a := ge_of_tendsto htend hev
    linarith [le_max_right 2 (deriv f a + 1)]

/-! ### Iterated Boolean Sums of Bernstein Operators and Collocation Matrices -/

/-- Equispaced Bernstein interpolation node $t_i = a + \frac{i}{m}(b - a)$ on $[a, b]$
(defaulting to $a$ at $m = 0$). -/
noncomputable def bernsteinGridNode (a b : ℝ) (m : ℕ) (i : Fin (m + 1)) : ℝ :=
  if m = 0 then a else a + (i : ℝ) / m * (b - a)

/-- Definitional unfolding of `Approximation.bernsteinGridNode`. -/
lemma bernsteinGridNode_def (a b : ℝ) (m : ℕ) (i : Fin (m + 1)) :
    bernsteinGridNode a b m i = if m = 0 then a else a + (i : ℝ) / m * (b - a) := rfl

/-- Every equispaced Bernstein node belongs to $[a, b]$ when $a \le b$. -/
theorem bernsteinGridNode_mem_Icc {a b : ℝ} (hab : a ≤ b) (m : ℕ) (i : Fin (m + 1)) :
    bernsteinGridNode a b m i ∈ Set.Icc a b := by
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  rw [bernsteinGridNode_def]
  split_ifs with hm
  · exact Set.left_mem_Icc.mpr hab
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hi_le : (i : ℝ) ≤ m := Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)
    refine ⟨by nlinarith [show (0 : ℝ) ≤ (i : ℝ) / m by positivity], ?_⟩
    have hdiv : (i : ℝ) / m ≤ 1 := (div_le_one hm_pos).mpr hi_le
    nlinarith

/-- The $\ell$-iterated Boolean sum $B_{m, \ell}^{[a, b]} = I - (I - B_m^{[a, b]})^\ell$ of
interval Bernstein operators on $[a, b]$ (defined recursively with $B_{m, 0}^{[a, b]} = 0$ and
$B_{m, \ell + 1}^{[a, b]} f = B_m^{[a, b]} f + (I - B_m^{[a, b]})(B_{m, \ell}^{[a, b]} f)$). -/
noncomputable def iteratedBernsteinOp (a b : ℝ) (m : ℕ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, _, _ => 0
  | ℓ + 1, f, x =>
      Polynomial.intervalBernsteinApprox a b m f x +
        (iteratedBernsteinOp a b m ℓ f x -
          Polynomial.intervalBernsteinApprox a b m (iteratedBernsteinOp a b m ℓ f) x)

/-- At $\ell = 0$, `iteratedBernsteinOp a b m 0` vanishes identically. -/
@[simp, grind =]
theorem iteratedBernsteinOp_zero (a b : ℝ) (m : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedBernsteinOp a b m 0 f x = 0 := rfl

/-- At $\ell = 1$, `iteratedBernsteinOp a b m 1` reduces to `Polynomial.intervalBernsteinApprox`. -/
@[simp, grind =]
theorem iteratedBernsteinOp_one (a b : ℝ) (m : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedBernsteinOp a b m 1 f x = Polynomial.intervalBernsteinApprox a b m f x := by
  simp [iteratedBernsteinOp]

/-- Recursive unfolding of `iteratedBernsteinOp` at $\ell + 1$. -/
theorem iteratedBernsteinOp_succ (a b : ℝ) (m ℓ : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedBernsteinOp a b m (ℓ + 1) f x =
      Polynomial.intervalBernsteinApprox a b m f x +
        (iteratedBernsteinOp a b m ℓ f x -
          Polynomial.intervalBernsteinApprox a b m (iteratedBernsteinOp a b m ℓ f) x) := rfl

/-- Continuity of $B_{m, \ell}^{[a, b]} f$ everywhere on $\mathbb{R}$. -/
theorem continuous_iteratedBernsteinOp (a b : ℝ) (m ℓ : ℕ) (f : ℝ → ℝ) :
    Continuous (iteratedBernsteinOp a b m ℓ f) := by
  induction ℓ with
  | zero => exact continuous_zero
  | succ ℓ ih =>
      have hB : ∀ g : ℝ → ℝ, Continuous (Polynomial.intervalBernsteinApprox a b m g) := fun g ↦ by
        have heq : Polynomial.intervalBernsteinApprox a b m g =
            fun x ↦ ∑ ν ∈ Finset.range (m + 1),
              g (if m = 0 then a else a + (ν : ℝ) / m * (b - a)) *
                Polynomial.intervalBernstein a b m ν x := by
          ext x; exact Polynomial.intervalBernsteinApprox_apply a b m g x
        rw [heq]
        induction Finset.range (m + 1) using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact continuous_const
        | @insert ν s hν ihs =>
            simp only [Finset.sum_insert hν]
            exact (continuous_const.mul (Polynomial.continuous_intervalBernstein a b m ν)).add ihs
      exact (hB f).add (ih.sub (hB _))

private lemma intervalBernsteinApprox_add (a b : ℝ) (m : ℕ) (f g : ℝ → ℝ) (x : ℝ) :
    Polynomial.intervalBernsteinApprox a b m (fun t ↦ f t + g t) x =
      Polynomial.intervalBernsteinApprox a b m f x +
        Polynomial.intervalBernsteinApprox a b m g x := by
  simp only [Polynomial.intervalBernsteinApprox_apply, add_mul, Finset.sum_add_distrib]

private lemma intervalBernsteinApprox_sub (a b : ℝ) (m : ℕ) (f g : ℝ → ℝ) (x : ℝ) :
    Polynomial.intervalBernsteinApprox a b m (fun t ↦ f t - g t) x =
      Polynomial.intervalBernsteinApprox a b m f x -
        Polynomial.intervalBernsteinApprox a b m g x := by
  simp only [Polynomial.intervalBernsteinApprox_apply, sub_mul, Finset.sum_sub_distrib]

private lemma intervalBernsteinApprox_smul (a b : ℝ) (m : ℕ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    Polynomial.intervalBernsteinApprox a b m (fun t ↦ c * f t) x =
      c * Polynomial.intervalBernsteinApprox a b m f x := by
  simp only [Polynomial.intervalBernsteinApprox_apply, mul_assoc, Finset.mul_sum]

/-- Right-factoring identity $B_{m, \ell + 1} f = B_{m, \ell} f + (I - B_{m, \ell})(B_m f)$. -/
theorem iteratedBernsteinOp_succ_right (a b : ℝ) (m ℓ : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedBernsteinOp a b m (ℓ + 1) f x =
      iteratedBernsteinOp a b m ℓ f x +
        (Polynomial.intervalBernsteinApprox a b m f x -
          iteratedBernsteinOp a b m ℓ (Polynomial.intervalBernsteinApprox a b m f) x) := by
  induction ℓ generalizing f x with
  | zero => simp
  | succ ℓ ih =>
      have h1 : iteratedBernsteinOp a b m (ℓ + 1) f =
          fun t ↦ iteratedBernsteinOp a b m ℓ f t +
            (Polynomial.intervalBernsteinApprox a b m f t -
              iteratedBernsteinOp a b m ℓ (Polynomial.intervalBernsteinApprox a b m f) t) := by
        ext t; exact ih f t
      calc iteratedBernsteinOp a b m (ℓ + 1 + 1) f x
          = Polynomial.intervalBernsteinApprox a b m f x +
              (iteratedBernsteinOp a b m (ℓ + 1) f x -
                Polynomial.intervalBernsteinApprox a b m (iteratedBernsteinOp a b m (ℓ + 1) f) x) :=
            iteratedBernsteinOp_succ a b m (ℓ + 1) f x
        _ = Polynomial.intervalBernsteinApprox a b m f x +
              (iteratedBernsteinOp a b m ℓ f x +
                (Polynomial.intervalBernsteinApprox a b m f x -
                  iteratedBernsteinOp a b m ℓ (Polynomial.intervalBernsteinApprox a b m f) x) -
                (Polynomial.intervalBernsteinApprox a b m (iteratedBernsteinOp a b m ℓ f) x +
                  (Polynomial.intervalBernsteinApprox a b m
                      (Polynomial.intervalBernsteinApprox a b m f) x -
                    Polynomial.intervalBernsteinApprox a b m
                      (iteratedBernsteinOp a b m ℓ
                        (Polynomial.intervalBernsteinApprox a b m f)) x))) := by
            rw [h1, intervalBernsteinApprox_add, intervalBernsteinApprox_sub]
        _ = iteratedBernsteinOp a b m (ℓ + 1) f x +
              (Polynomial.intervalBernsteinApprox a b m f x -
                iteratedBernsteinOp a b m (ℓ + 1)
                  (Polynomial.intervalBernsteinApprox a b m f) x) := by
            rw [iteratedBernsteinOp_succ (ℓ := ℓ) (f := f),
              iteratedBernsteinOp_succ (ℓ := ℓ) (f := Polynomial.intervalBernsteinApprox a b m f)]
            ring

/-- Additive composition law
$B_{m, \ell_1 + \ell_2} f = B_{m, \ell_1} f + (I - B_{m, \ell_1})(B_{m, \ell_2} f)$. -/
theorem iteratedBernsteinOp_add (a b : ℝ) (m ℓ₁ ℓ₂ : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedBernsteinOp a b m (ℓ₁ + ℓ₂) f x =
      iteratedBernsteinOp a b m ℓ₁ f x +
        (iteratedBernsteinOp a b m ℓ₂ f x -
          iteratedBernsteinOp a b m ℓ₁ (iteratedBernsteinOp a b m ℓ₂ f) x) := by
  induction ℓ₁ generalizing f x with
  | zero => simp
  | succ ℓ₁ ih =>
      have h1 : iteratedBernsteinOp a b m (ℓ₁ + ℓ₂) f =
          fun t ↦ iteratedBernsteinOp a b m ℓ₁ f t +
            (iteratedBernsteinOp a b m ℓ₂ f t -
              iteratedBernsteinOp a b m ℓ₁ (iteratedBernsteinOp a b m ℓ₂ f) t) := by
        ext t; exact ih f t
      have hstep : ℓ₁ + 1 + ℓ₂ = (ℓ₁ + ℓ₂) + 1 := by omega
      rw [hstep, iteratedBernsteinOp_succ, h1, intervalBernsteinApprox_add,
        intervalBernsteinApprox_sub, iteratedBernsteinOp_succ (ℓ := ℓ₁) (f := f),
        iteratedBernsteinOp_succ (ℓ := ℓ₁) (f := iteratedBernsteinOp a b m ℓ₂ f)]
      ring

/-- Dyadic fast-evaluation recurrence
$B_{m, 2^{p + 1}}^{[a, b]}(f, x) = 2 B_{m, 2^p}^{[a, b]}(f, x) - (B_{m, 2^p}^{[a, b]})^2(f, x)$. -/
theorem iteratedBernsteinOp_two_pow (a b : ℝ) (m p : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedBernsteinOp a b m (2 ^ (p + 1)) f x =
      2 * iteratedBernsteinOp a b m (2 ^ p) f x -
        iteratedBernsteinOp a b m (2 ^ p) (iteratedBernsteinOp a b m (2 ^ p) f) x := by
  rw [pow_succ', two_mul, iteratedBernsteinOp_add]
  ring

/-- The $(m + 1) \times (m + 1)$ Bernstein collocation matrix $A_{i, j} = b_{m, j}^{[a, b]}(t_i)$
at the equispaced nodes $t_i$. -/
noncomputable def bernsteinCollocationMatrix (a b : ℝ) (m : ℕ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun (i j : Fin (m + 1)) ↦
    Polynomial.intervalBernstein a b m j (bernsteinGridNode a b m i)

/-- Definitional unfolding of `Approximation.bernsteinCollocationMatrix`. -/
lemma bernsteinCollocationMatrix_def (a b : ℝ) (m : ℕ) :
    bernsteinCollocationMatrix a b m =
      Matrix.of fun (i j : Fin (m + 1)) ↦
        Polynomial.intervalBernstein a b m j (bernsteinGridNode a b m i) := rfl

/-- The $(m + 1) \times (m + 1)$ Boolean sum coefficient matrix
$C_{m, \ell} = \sum_{s = 0}^{\ell - 1} (I - A)^s$ defined recursively by $C_{m, 0} = 0$ and
$C_{m, \ell + 1} = I + (I - A) C_{m, \ell}$. -/
noncomputable def iteratedBernsteinMatrix (a b : ℝ) (m : ℕ) :
    ℕ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ
  | 0 => 0
  | ℓ + 1 => 1 + (1 - bernsteinCollocationMatrix a b m) * iteratedBernsteinMatrix a b m ℓ

/-- At $\ell = 0$, `iteratedBernsteinMatrix a b m 0 = 0`. -/
@[simp, grind =]
theorem iteratedBernsteinMatrix_zero (a b : ℝ) (m : ℕ) :
    iteratedBernsteinMatrix a b m 0 = 0 := rfl

/-- At $\ell = 1$, `iteratedBernsteinMatrix a b m 1 = 1`. -/
@[simp, grind =]
theorem iteratedBernsteinMatrix_one (a b : ℝ) (m : ℕ) :
    iteratedBernsteinMatrix a b m 1 = 1 := by
  simp [iteratedBernsteinMatrix]

/-- Recursive unfolding of `iteratedBernsteinMatrix` at $\ell + 1$. -/
theorem iteratedBernsteinMatrix_succ (a b : ℝ) (m ℓ : ℕ) :
    iteratedBernsteinMatrix a b m (ℓ + 1) =
      1 + (1 - bernsteinCollocationMatrix a b m) * iteratedBernsteinMatrix a b m ℓ := rfl

/-- Matrix addition identity
$C_{m, \ell_1 + \ell_2} = C_{m, \ell_1} + (I - A)^{\ell_1} C_{m, \ell_2}$. -/
theorem iteratedBernsteinMatrix_add (a b : ℝ) (m ℓ₁ ℓ₂ : ℕ) :
    iteratedBernsteinMatrix a b m (ℓ₁ + ℓ₂) =
      iteratedBernsteinMatrix a b m ℓ₁ +
        (1 - bernsteinCollocationMatrix a b m) ^ ℓ₁ * iteratedBernsteinMatrix a b m ℓ₂ := by
  induction ℓ₁ with
  | zero => simp
  | succ ℓ₁ ih =>
      rw [Nat.succ_add, iteratedBernsteinMatrix_succ, ih, iteratedBernsteinMatrix_succ,
        pow_succ', mul_add, mul_assoc, add_assoc]

/-- Dyadic matrix recurrence $C_{m, 2^{p + 1}} = C_{m, 2^p} + (I - A)^{2^p} C_{m, 2^p}$. -/
theorem iteratedBernsteinMatrix_two_pow (a b : ℝ) (m p : ℕ) :
    iteratedBernsteinMatrix a b m (2 ^ (p + 1)) =
      iteratedBernsteinMatrix a b m (2 ^ p) +
        (1 - bernsteinCollocationMatrix a b m) ^ (2 ^ p) *
          iteratedBernsteinMatrix a b m (2 ^ p) := by
  rw [pow_succ', two_mul, iteratedBernsteinMatrix_add]

/-- Matrix representation of the $\ell$-iterated Bernstein Boolean sum:
$(B_{m, \ell}^{[a, b]} f)(x) =
\sum_{j = 0}^m f(t_j) \sum_{i = 0}^m C_{m, \ell}(i, j)\,b_{m, i}^{[a, b]}(x)$. -/
theorem iteratedBernsteinOp_eq_sum_matrix (a b : ℝ) (m ℓ : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedBernsteinOp a b m ℓ f x =
      ∑ j : Fin (m + 1), f (bernsteinGridNode a b m j) *
        ∑ i : Fin (m + 1),
          iteratedBernsteinMatrix a b m ℓ i j * Polynomial.intervalBernstein a b m i x := by
  induction ℓ generalizing x with
  | zero => simp
  | succ ℓ ih =>
      have hB : ∀ g : ℝ → ℝ, Polynomial.intervalBernsteinApprox a b m g x =
          ∑ k : Fin (m + 1), g (bernsteinGridNode a b m k) *
            Polynomial.intervalBernstein a b m k x := fun g ↦ by
        rw [Polynomial.intervalBernsteinApprox_apply,
          ← Fin.sum_univ_eq_sum_range (n := m + 1) (fun ν : ℕ ↦
            g (if m = 0 then a else a + (ν : ℝ) / m * (b - a)) *
              Polynomial.intervalBernstein a b m ν x)]
        rfl
      rw [iteratedBernsteinOp_succ, hB f, ih x, hB (iteratedBernsteinOp a b m ℓ f)]
      have hterm3 : ∑ k : Fin (m + 1),
          (iteratedBernsteinOp a b m ℓ f (bernsteinGridNode a b m k)) *
            Polynomial.intervalBernstein a b m k x =
          ∑ j : Fin (m + 1), f (bernsteinGridNode a b m j) *
            ∑ i : Fin (m + 1),
              (∑ k : Fin (m + 1),
                bernsteinCollocationMatrix a b m i k * iteratedBernsteinMatrix a b m ℓ k j) *
              Polynomial.intervalBernstein a b m i x := by
        simp_rw [ih, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [mul_assoc, Finset.mul_sum, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [bernsteinCollocationMatrix_def, Matrix.of_apply]
        ring
      rw [hterm3]
      simp only [iteratedBernsteinMatrix_succ, Matrix.add_apply, Matrix.one_apply,
        Matrix.mul_apply, Matrix.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hdelta : f (bernsteinGridNode a b m j) * Polynomial.intervalBernstein a b m j x =
          ∑ i : Fin (m + 1), f (bernsteinGridNode a b m j) *
            ((if i = j then (1 : ℝ) else 0) * Polynomial.intervalBernstein a b m i x) := by
        simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      rw [hdelta, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrow : ∑ k : Fin (m + 1),
          ((if i = k then (1 : ℝ) else 0) - bernsteinCollocationMatrix a b m i k) *
            iteratedBernsteinMatrix a b m ℓ k j =
          iteratedBernsteinMatrix a b m ℓ i j -
            ∑ k : Fin (m + 1),
              bernsteinCollocationMatrix a b m i k * iteratedBernsteinMatrix a b m ℓ k j := by
        simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [hrow]
      split_ifs with hij <;> ring

/-- Uniform $\ell^\infty$ row-sum stability $\|C_{m, \ell}\|_\infty \le 2^\ell - 1$ on $[a, b]$
for $a < b$. -/
theorem row_abs_sum_iteratedBernsteinMatrix_le {a b : ℝ} (hab : a < b) (m ℓ : ℕ)
    (i : Fin (m + 1)) :
    ∑ j : Fin (m + 1), |iteratedBernsteinMatrix a b m ℓ i j| ≤ (2 : ℝ) ^ ℓ - 1 := by
  have hA_nonneg : ∀ r c : Fin (m + 1), 0 ≤ bernsteinCollocationMatrix a b m r c := fun r c ↦
    Polynomial.intervalBernstein_nonneg hab m c (bernsteinGridNode_mem_Icc hab.le m r)
  have hA_row : ∀ r : Fin (m + 1), ∑ c : Fin (m + 1), bernsteinCollocationMatrix a b m r c = 1 :=
    fun r ↦ by
      rw [bernsteinCollocationMatrix_def]
      simp only [Matrix.of_apply]
      rw [Fin.sum_univ_eq_sum_range (n := m + 1) (fun c : ℕ ↦
        Polynomial.intervalBernstein a b m c (bernsteinGridNode a b m r))]
      exact Polynomial.sum_intervalBernstein a b m _
  have hIA_row : ∀ r : Fin (m + 1),
      ∑ k : Fin (m + 1), |(1 - bernsteinCollocationMatrix a b m) r k| ≤ 2 := fun r ↦ by
    calc ∑ k : Fin (m + 1), |(1 - bernsteinCollocationMatrix a b m) r k|
        ≤ ∑ k : Fin (m + 1), ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) r k +
            bernsteinCollocationMatrix a b m r k) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [Matrix.sub_apply]
          calc |(1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) r k -
                  bernsteinCollocationMatrix a b m r k|
              ≤ |(1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) r k| +
                  |bernsteinCollocationMatrix a b m r k| := abs_sub _ _
            _ = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) r k +
                  bernsteinCollocationMatrix a b m r k := by
                congr 1
                · rw [Matrix.one_apply]; split_ifs <;> simp
                · exact abs_of_nonneg (hA_nonneg r k)
      _ = (∑ k : Fin (m + 1), (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) r k) +
            (∑ k : Fin (m + 1), bernsteinCollocationMatrix a b m r k) := Finset.sum_add_distrib
      _ = 1 + 1 := by
          simp only [Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hA_row r]
      _ = 2 := by norm_num
  induction ℓ generalizing i with
  | zero => simp
  | succ ℓ ih =>
      calc ∑ j : Fin (m + 1), |iteratedBernsteinMatrix a b m (ℓ + 1) i j|
          ≤ ∑ j : Fin (m + 1), ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j +
              |((1 - bernsteinCollocationMatrix a b m) *
                iteratedBernsteinMatrix a b m ℓ) i j|) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [iteratedBernsteinMatrix_succ, Matrix.add_apply]
            calc |(1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j +
                    ((1 - bernsteinCollocationMatrix a b m) *
                      iteratedBernsteinMatrix a b m ℓ) i j|
                ≤ |(1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j| +
                    |((1 - bernsteinCollocationMatrix a b m) *
                      iteratedBernsteinMatrix a b m ℓ) i j| := abs_add_le _ _
              _ = _ := by
                congr 1
                rw [Matrix.one_apply]; split_ifs <;> simp
        _ = (∑ j : Fin (m + 1), (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j) +
              ∑ j : Fin (m + 1),
                |((1 - bernsteinCollocationMatrix a b m) *
                  iteratedBernsteinMatrix a b m ℓ) i j| :=
            Finset.sum_add_distrib
        _ ≤ 1 + ∑ j : Fin (m + 1), ∑ k : Fin (m + 1),
              |(1 - bernsteinCollocationMatrix a b m) i k| *
                |iteratedBernsteinMatrix a b m ℓ k j| := by
            simp only [Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
              Matrix.mul_apply]
            gcongr with j _
            calc |∑ k : Fin (m + 1), (1 - bernsteinCollocationMatrix a b m) i k *
                    iteratedBernsteinMatrix a b m ℓ k j|
                ≤ ∑ k : Fin (m + 1), |(1 - bernsteinCollocationMatrix a b m) i k *
                    iteratedBernsteinMatrix a b m ℓ k j| := Finset.abs_sum_le_sum_abs _ _
              _ = ∑ k : Fin (m + 1), |(1 - bernsteinCollocationMatrix a b m) i k| *
                    |iteratedBernsteinMatrix a b m ℓ k j| := by simp only [abs_mul]
        _ = 1 + ∑ k : Fin (m + 1), |(1 - bernsteinCollocationMatrix a b m) i k| *
              (∑ j : Fin (m + 1), |iteratedBernsteinMatrix a b m ℓ k j|) := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
        _ ≤ 1 + (∑ k : Fin (m + 1), |(1 - bernsteinCollocationMatrix a b m) i k|) *
              ((2 : ℝ) ^ ℓ - 1) := by
            rw [Finset.sum_mul]
            gcongr with k _
            exact ih k
        _ ≤ 1 + 2 * ((2 : ℝ) ^ ℓ - 1) := by
            have hnonneg : 0 ≤ (2 : ℝ) ^ ℓ - 1 := by
              have : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
              linarith
            gcongr
            exact hIA_row i
        _ = (2 : ℝ) ^ (ℓ + 1) - 1 := by rw [pow_succ']; ring

/-- Exact quadratic saturation identity on $[0, 1]$:
$x^2 - B_{m, \ell}^{[0, 1]}(t \mapsto t^2)(x) = - m^{-\ell} x(1 - x)$
for all $m \ge 1$ and $\ell \ge 1$. -/
theorem iteratedBernsteinOp_unit_sq {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ) (x : ℝ) :
    x ^ 2 - iteratedBernsteinOp 0 1 m ℓ (fun t ↦ t ^ 2) x =
      -((1 / (m : ℝ)) ^ ℓ * (x * (1 - x))) := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  have heq01 : ∀ (g : ℝ → ℝ) (y : ℝ), Polynomial.intervalBernsteinApprox 0 1 m g y =
      (PaperLib.Polynomial.bernsteinOperator m g).eval y := fun g y ↦ by
    simp [Polynomial.intervalBernsteinApprox_def]
  have hB_quad : ∀ (c y : ℝ),
      Polynomial.intervalBernsteinApprox 0 1 m (fun t ↦ c * (t * (1 - t))) y =
        c * (1 - 1 / (m : ℝ)) * (y * (1 - y)) := fun c y ↦ by
    have hfun : (fun t : ℝ ↦ c * (t * (1 - t))) = (fun t : ℝ ↦ c * id t + (-c) * t ^ 2) := by
      ext t; simp; ring
    rw [hfun, intervalBernsteinApprox_add, intervalBernsteinApprox_smul,
      intervalBernsteinApprox_smul, heq01 id y, heq01 (fun t ↦ t ^ 2) y,
      PaperLib.Polynomial.bernsteinOperator_id hm0, PaperLib.Polynomial.bernsteinOperator_sq hm0]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one]
    ring
  have hbase : ∀ y : ℝ, y ^ 2 - Polynomial.intervalBernsteinApprox 0 1 m (fun t ↦ t ^ 2) y =
      -(1 / (m : ℝ)) * (y * (1 - y)) := fun y ↦ by
    rw [heq01 (fun t ↦ t ^ 2) y, PaperLib.Polynomial.bernsteinOperator_sq hm0]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one]
    ring
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hℓ)
  clear hℓ
  rcases k with _ | k
  · simp only [pow_one, iteratedBernsteinOp_one]
    have hb := hbase x
    linarith
  · induction k generalizing x with
    | zero =>
        rw [iteratedBernsteinOp_succ]
        have hdecomp : iteratedBernsteinOp 0 1 m 1 (fun t ↦ t ^ 2) =
            fun t ↦ t ^ 2 + (1 / (m : ℝ)) * (t * (1 - t)) := by
          ext t
          rw [iteratedBernsteinOp_one]
          have hb := hbase t
          linarith
        rw [hdecomp, intervalBernsteinApprox_add, intervalBernsteinApprox_smul]
        have hb := hbase x
        have hq := hB_quad (1 / (m : ℝ)) x
        calc x ^ 2 -
              (Polynomial.intervalBernsteinApprox 0 1 m (fun t ↦ t ^ 2) x +
                (x ^ 2 + (1 / (m : ℝ)) * (x * (1 - x)) -
                  (Polynomial.intervalBernsteinApprox 0 1 m (fun t ↦ t ^ 2) x +
                    (1 / (m : ℝ)) * Polynomial.intervalBernsteinApprox 0 1 m
                      (fun t ↦ t * (1 - t)) x)))
            = -(1 / (m : ℝ)) * (x * (1 - x)) +
                Polynomial.intervalBernsteinApprox 0 1 m
                  (fun t ↦ (1 / (m : ℝ)) * (t * (1 - t))) x := by
              rw [intervalBernsteinApprox_smul]; ring
          _ = -((1 / (m : ℝ)) ^ (0 + 1 + 1) * (x * (1 - x))) := by
              rw [hq]; ring
    | succ k ih =>
        rw [iteratedBernsteinOp_succ]
        have hdecomp : iteratedBernsteinOp 0 1 m (k + 1 + 1) (fun t ↦ t ^ 2) =
            fun t ↦ t ^ 2 + (1 / (m : ℝ)) ^ (k + 1 + 1) * (t * (1 - t)) := by
          ext t
          have iht := ih t
          rw [Nat.succ_eq_add_one] at iht
          linarith
        rw [hdecomp, intervalBernsteinApprox_add, intervalBernsteinApprox_smul]
        have iht := ih x
        rw [Nat.succ_eq_add_one] at iht ⊢
        have hq := hB_quad ((1 / (m : ℝ)) ^ (k + 1 + 1)) x
        calc x ^ 2 -
              (Polynomial.intervalBernsteinApprox 0 1 m (fun t ↦ t ^ 2) x +
                (x ^ 2 + (1 / (m : ℝ)) ^ (k + 1 + 1) * (x * (1 - x)) -
                  (Polynomial.intervalBernsteinApprox 0 1 m (fun t ↦ t ^ 2) x +
                    (1 / (m : ℝ)) ^ (k + 1 + 1) * Polynomial.intervalBernsteinApprox 0 1 m
                      (fun t ↦ t * (1 - t)) x)))
            = -((1 / (m : ℝ)) ^ (k + 1 + 1) * (x * (1 - x))) +
                Polynomial.intervalBernsteinApprox 0 1 m
                  (fun t ↦ (1 / (m : ℝ)) ^ (k + 1 + 1) * (t * (1 - t))) x := by
              rw [intervalBernsteinApprox_smul]; ring
          _ = -((1 / (m : ℝ)) ^ (k + 1 + 1 + 1) * (x * (1 - x))) := by
              rw [hq, pow_succ']; ring

end Approximation
