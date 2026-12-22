module

public import PaperLib.InformationTheory.Entropy.ParametricEntropy.Domains
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Parametric Fundamental Equation of Information and General Solution

This module develops under standard Lean axioms the algebraic theory of the parametric fundamental
equation of information of degree $\alpha \in \mathbb{R}$ on the open triangle $D_2$
(`PaperLib.InformationTheory.openTriangle`) and the half-closed triangle $\overline{D}_2$
(`PaperLib.InformationTheory.closedTriangle`):
$$f(x) + (1 - x)^\alpha f\!\left(\frac{y}{1 - x}\right)
  = f(y) + (1 - y)^\alpha f\!\left(\frac{x}{1 - y}\right).$$
Without imposing continuity, measurability, boundedness, or symmetry hypotheses on $f$, we
develop the coboundary defect $G_f$, its degree-$\alpha$ $2$-cocycle identity on the open
tetrahedron $D_3$, the three-term antisymmetric cancellation law and defect bound, the complete
Maksa–Kannappan–Ng general solution theorem for $\alpha \in \mathbb{R} \setminus \{0, 1\}$ on
both $D_2$ and $\overline{D}_2$, parameter uniqueness, and sharpness counterexamples at $\alpha = 0$
and $\alpha = 1$.

## Main definitions

- `PaperLib.InformationTheory.parametricInfoLHS`.
- `PaperLib.InformationTheory.IsParametricInfoSolution`.
- `PaperLib.InformationTheory.IsClosedParametricInfoSolution`.
- `PaperLib.InformationTheory.parametricInfoModel`,
  `PaperLib.InformationTheory.closedParametricInfoModel`.
- `PaperLib.InformationTheory.parametricInfoDefect`.

## Main results

- `PaperLib.InformationTheory.parametricInfoLHS_def`,
  `PaperLib.InformationTheory.parametricInfoLHS_apply`,
  `PaperLib.InformationTheory.parametricInfoLHS_zero`,
  `PaperLib.InformationTheory.parametricInfoLHS_add`,
  `PaperLib.InformationTheory.parametricInfoLHS_sub`,
  `PaperLib.InformationTheory.parametricInfoLHS_smul`.
- `PaperLib.InformationTheory.isParametricInfoSolution_def`,
  `PaperLib.InformationTheory.isParametricInfoSolution_iff`,
  `PaperLib.InformationTheory.isParametricInfoSolution_iff_parametricInfoLHS_eq`,
  `PaperLib.InformationTheory.IsParametricInfoSolution.eq_of_mem_openTriangle`,
  `PaperLib.InformationTheory.isParametricInfoSolution_congr`,
  `PaperLib.InformationTheory.isParametricInfoSolution_zero`,
  `PaperLib.InformationTheory.IsParametricInfoSolution.add`,
  `PaperLib.InformationTheory.IsParametricInfoSolution.sub`,
  `PaperLib.InformationTheory.IsParametricInfoSolution.const_mul`,
  `PaperLib.InformationTheory.exists_isParametricInfoSolution`,
  `PaperLib.InformationTheory.exists_not_isParametricInfoSolution`.
- `PaperLib.InformationTheory.isClosedParametricInfoSolution_def`,
  `PaperLib.InformationTheory.isClosedParametricInfoSolution_iff`,
  `PaperLib.InformationTheory.IsClosedParametricInfoSolution.isParametricInfoSolution`,
  `PaperLib.InformationTheory.IsClosedParametricInfoSolution.eq_of_mem_closedTriangle`,
  `PaperLib.InformationTheory.isClosedParametricInfoSolution_congr`,
  `PaperLib.InformationTheory.isClosedParametricInfoSolution_zero`,
  `PaperLib.InformationTheory.IsClosedParametricInfoSolution.add`,
  `PaperLib.InformationTheory.IsClosedParametricInfoSolution.sub`,
  `PaperLib.InformationTheory.IsClosedParametricInfoSolution.const_mul`,
  `PaperLib.InformationTheory.exists_isClosedParametricInfoSolution`,
  `PaperLib.InformationTheory.exists_not_isClosedParametricInfoSolution`.
- `PaperLib.InformationTheory.parametricInfoModel_def`,
  `PaperLib.InformationTheory.parametricInfoModel_apply`,
  `PaperLib.InformationTheory.closedParametricInfoModel_def`,
  `PaperLib.InformationTheory.closedParametricInfoModel_zero`,
  `PaperLib.InformationTheory.closedParametricInfoModel_one`,
  `PaperLib.InformationTheory.closedParametricInfoModel_of_ne`,
  `PaperLib.InformationTheory.closedParametricInfoModel_of_mem_Ioo`.
- `PaperLib.InformationTheory.parametricInfoDefect_def`,
  `PaperLib.InformationTheory.parametricInfoDefect_eq_parametricInfoLHS_sub`,
  `PaperLib.InformationTheory.parametricInfoDefect_zero`,
  `PaperLib.InformationTheory.parametricInfoDefect_add`,
  `PaperLib.InformationTheory.parametricInfoDefect_sub`,
  `PaperLib.InformationTheory.parametricInfoDefect_smul`,
  `PaperLib.InformationTheory.parametricInfoDefect_sub_swap`,
  `PaperLib.InformationTheory.abs_parametricInfoDefect_sub_swap`,
  `PaperLib.InformationTheory.isParametricInfoSolution_iff_parametricInfoDefect_comm`.
- `PaperLib.InformationTheory.parametricInfoDefect_cocycle`,
  `PaperLib.InformationTheory.parametricInfoDefect_sub_mul_eq`,
  `PaperLib.InformationTheory.parametricInfoDefect_smul_sub_eq`,
  `PaperLib.InformationTheory.abs_parametricInfoDefect_sub_mul_le`,
  `PaperLib.InformationTheory.abs_parametricInfoDefect_smul_sub_le`,
  `PaperLib.InformationTheory.parametricInfoDefect_smul_of_isParametricInfoSolution`.
- `PaperLib.InformationTheory.isParametricInfoSolution_rpow`,
  `PaperLib.InformationTheory.isParametricInfoSolution_one_sub_rpow_sub_one`,
  `PaperLib.InformationTheory.isParametricInfoSolution_parametricInfoModel`,
  `PaperLib.InformationTheory.isParametricInfoSolution_of_eq_parametricInfoModel`,
  `PaperLib.InformationTheory.isClosedParametricInfoSolution_closedParametricInfoModel`,
  `PaperLib.InformationTheory.closedParametricInfoModel_corner_eq`,
  `PaperLib.InformationTheory.isClosedParametricInfoSolution_of_eq_closedParametricInfoModel`,
  `PaperLib.InformationTheory.exists_eq_parametricInfoModel_of_isParametricInfoSolution`,
  `PaperLib.InformationTheory.isParametricInfoSolution_iff_exists_eq`,
  `PaperLib.InformationTheory.isParametricInfoSolution_iff_exists_eq_of_neg`,
  `PaperLib.InformationTheory.isClosedParametricInfoSolution_iff_exists_eq`,
`PaperLib.InformationTheory.exists_eq_closedParametricInfoModel_of_isClosedParametricInfoSolution`.
- `PaperLib.InformationTheory.fst_eq_of_parametricInfoModel_eq_on_Ioo`,
  `PaperLib.InformationTheory.snd_eq_of_parametricInfoModel_eq_on_Ioo`,
  `PaperLib.InformationTheory.isParametricInfoSolution_zero_of_mul_add`,
  `PaperLib.InformationTheory.isParametricInfoSolution_zero_log_one_sub`,
  `PaperLib.InformationTheory.not_exists_eq_parametricInfoModel_zero_log_one_sub`,
  `PaperLib.InformationTheory.isParametricInfoSolution_one_binEntropy`,
  `PaperLib.InformationTheory.not_exists_eq_parametricInfoModel_one_binEntropy`.

## References

- Z. Daróczy, *Generalized information functions*, Information and Control (1970).
  `doi:10.1016/s0019-9958(70)80040-7`
- J. Aczél and Z. Daróczy, *On Measures of Information and their Characterizations*, Academic
  Press, 1975. `doi:10.1016/s0076-5392(08)x6157-0`
- C. Tsallis, *Possible generalization of Boltzmann-Gibbs statistics*, Journal of Statistical
  Physics (1988). `doi:10.1007/bf01016429`
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, Wiley-Interscience, 2006.
  `ISBN 978-0-471-24195-9`
- I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless
  Systems*, Cambridge University Press, 2011. `ISBN 978-0-521-19681-9`
* Eszter Gselmann, *Hyperstability of a functional equation*, arXiv:1307.0631 (2013) (source
  licensed under CC BY 3.0).
-/

public section

noncomputable section

namespace PaperLib.InformationTheory

section FundamentalEquation

/-- The left-hand side expression $f(x) + (1 - x)^\alpha f(y / (1 - x))$ of the parametric
fundamental equation of information of degree $\alpha$. -/
def parametricInfoLHS (α : ℝ) (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  f x + (1 - x) ^ α * f (y / (1 - x))

/-- Definitional unfolding of `parametricInfoLHS`. -/
lemma parametricInfoLHS_def (α : ℝ) (f : ℝ → ℝ) (x y : ℝ) :
    parametricInfoLHS α f x y = f x + (1 - x) ^ α * f (y / (1 - x)) := by
  rfl

/-- Evaluation form of `parametricInfoLHS`. -/
@[grind =]
lemma parametricInfoLHS_apply (α : ℝ) (f : ℝ → ℝ) (x y : ℝ) :
    parametricInfoLHS α f x y = f x + (1 - x) ^ α * f (y / (1 - x)) := by
  rfl

/-- The left-hand expression vanishes on the zero function. -/
lemma parametricInfoLHS_zero (α x y : ℝ) : parametricInfoLHS α 0 x y = 0 := by
  simp [parametricInfoLHS_apply]

/-- Additivity of `parametricInfoLHS` in the function argument. -/
lemma parametricInfoLHS_add (α : ℝ) (f g : ℝ → ℝ) (x y : ℝ) :
    parametricInfoLHS α (f + g) x y =
      parametricInfoLHS α f x y + parametricInfoLHS α g x y := by
  simp only [parametricInfoLHS_apply, Pi.add_apply]
  ring

/-- Subtractivity of `parametricInfoLHS` in the function argument. -/
lemma parametricInfoLHS_sub (α : ℝ) (f g : ℝ → ℝ) (x y : ℝ) :
    parametricInfoLHS α (f - g) x y =
      parametricInfoLHS α f x y - parametricInfoLHS α g x y := by
  simp only [parametricInfoLHS_apply, Pi.sub_apply]
  ring

/-- Homogeneity of `parametricInfoLHS` under scalar multiplication of the function. -/
lemma parametricInfoLHS_smul (α c : ℝ) (f : ℝ → ℝ) (x y : ℝ) :
    parametricInfoLHS α (c • f) x y = c * parametricInfoLHS α f x y := by
  simp only [parametricInfoLHS_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- A function $f : \mathbb{R} \to \mathbb{R}$ satisfies the parametric fundamental equation of
information of degree $\alpha$ on the open triangle $D_2$ if
$f(x) + (1 - x)^\alpha f(y / (1 - x)) = f(y) + (1 - y)^\alpha f(x / (1 - y))$ for all
$(x, y) \in D_2$. -/
def IsParametricInfoSolution (α : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃x y : ℝ⦄, (x, y) ∈ openTriangle →
    f x + (1 - x) ^ α * f (y / (1 - x)) = f y + (1 - y) ^ α * f (x / (1 - y))

/-- Definitional unfolding of `IsParametricInfoSolution`. -/
lemma isParametricInfoSolution_def (α : ℝ) (f : ℝ → ℝ) :
    IsParametricInfoSolution α f ↔
      ∀ ⦃x y : ℝ⦄, (x, y) ∈ openTriangle →
        f x + (1 - x) ^ α * f (y / (1 - x)) = f y + (1 - y) ^ α * f (x / (1 - y)) := by
  rfl

/-- Unfolded coordinate characterization of `IsParametricInfoSolution`. -/
@[grind =]
lemma isParametricInfoSolution_iff {α : ℝ} {f : ℝ → ℝ} :
    IsParametricInfoSolution α f ↔
      ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → x + y < 1 →
        f x + (1 - x) ^ α * f (y / (1 - x)) = f y + (1 - y) ^ α * f (x / (1 - y)) := by
  simp [isParametricInfoSolution_def, mem_openTriangle_iff, and_imp]

/-- Expresses `IsParametricInfoSolution` as symmetry of `parametricInfoLHS` on `openTriangle`. -/
theorem isParametricInfoSolution_iff_parametricInfoLHS_eq {α : ℝ} {f : ℝ → ℝ} :
    IsParametricInfoSolution α f ↔
      ∀ ⦃x y : ℝ⦄, (x, y) ∈ openTriangle →
        parametricInfoLHS α f x y = parametricInfoLHS α f y x := by
  rfl

/-- Evaluates a solution `IsParametricInfoSolution α f` at a point `(x, y) ∈ openTriangle`. -/
lemma IsParametricInfoSolution.eq_of_mem_openTriangle {α : ℝ} {f : ℝ → ℝ}
    (hf : IsParametricInfoSolution α f) {x y : ℝ} (hxy : (x, y) ∈ openTriangle) :
    f x + (1 - x) ^ α * f (y / (1 - x)) = f y + (1 - y) ^ α * f (x / (1 - y)) := by
  exact hf hxy

/-- Congruence on $(0, 1)$ for `IsParametricInfoSolution`. -/
theorem isParametricInfoSolution_congr {α : ℝ} {f g : ℝ → ℝ}
    (h : ∀ x ∈ Set.Ioo (0 : ℝ) 1, f x = g x) :
    IsParametricInfoSolution α f ↔ IsParametricInfoSolution α g := by
  constructor <;> intro hf x y hxy
  · have hfg := hf hxy
    rw [h x (fst_mem_Ioo_of_mem_openTriangle hxy),
      h (y / (1 - x)) (div_one_sub_fst_mem_Ioo_of_mem_openTriangle hxy),
      h y (snd_mem_Ioo_of_mem_openTriangle hxy),
      h (x / (1 - y)) (div_one_sub_snd_mem_Ioo_of_mem_openTriangle hxy)] at hfg
    exact hfg
  · have hfg := hf hxy
    rw [← h x (fst_mem_Ioo_of_mem_openTriangle hxy),
      ← h (y / (1 - x)) (div_one_sub_fst_mem_Ioo_of_mem_openTriangle hxy),
      ← h y (snd_mem_Ioo_of_mem_openTriangle hxy),
      ← h (x / (1 - y)) (div_one_sub_snd_mem_Ioo_of_mem_openTriangle hxy)] at hfg
    exact hfg

/-- The zero function satisfies `IsParametricInfoSolution α` for every $\alpha \in \mathbb{R}$. -/
lemma isParametricInfoSolution_zero (α : ℝ) : IsParametricInfoSolution α 0 := by
  intro x y _
  simp

/-- Sums of solutions to `IsParametricInfoSolution α` are solutions. -/
lemma IsParametricInfoSolution.add {α : ℝ} {f g : ℝ → ℝ}
    (hf : IsParametricInfoSolution α f) (hg : IsParametricInfoSolution α g) :
    IsParametricInfoSolution α (f + g) := by
  intro x y hxy
  have h1 := hf hxy
  have h2 := hg hxy
  simp only [Pi.add_apply]
  linarith

/-- Differences of solutions to `IsParametricInfoSolution α` are solutions. -/
lemma IsParametricInfoSolution.sub {α : ℝ} {f g : ℝ → ℝ}
    (hf : IsParametricInfoSolution α f) (hg : IsParametricInfoSolution α g) :
    IsParametricInfoSolution α (f - g) := by
  intro x y hxy
  have h1 := hf hxy
  have h2 := hg hxy
  simp only [Pi.sub_apply]
  linarith

/-- Scalar multiples of solutions to `IsParametricInfoSolution α` are solutions. -/
lemma IsParametricInfoSolution.const_mul {α : ℝ} {f : ℝ → ℝ}
    (hf : IsParametricInfoSolution α f) (c : ℝ) :
    IsParametricInfoSolution α (fun x ↦ c * f x) := by
  intro x y hxy
  have h1 := hf hxy
  linear_combination c * h1

/-- Non-vacuity witness: there exists a solution to `IsParametricInfoSolution α` for every
$\alpha \in \mathbb{R}$. -/
theorem exists_isParametricInfoSolution (α : ℝ) : ∃ f : ℝ → ℝ, IsParametricInfoSolution α f := by
  exact ⟨0, isParametricInfoSolution_zero α⟩

/-- Non-tautology witness: for every $\alpha \in \mathbb{R}$, the indicator of $\{1/2\}$ fails to
satisfy `IsParametricInfoSolution α`. -/
theorem exists_not_isParametricInfoSolution (α : ℝ) :
    ∃ f : ℝ → ℝ, ¬ IsParametricInfoSolution α f := by
  refine ⟨fun x ↦ if x = (1 : ℝ) / 2 then 1 else 0, fun hf ↦ ?_⟩
  have htri : ((1 : ℝ) / 2, (1 : ℝ) / 4) ∈ openTriangle := by
    rw [mem_openTriangle_iff]
    norm_num
  have heq := hf htri
  norm_num at heq
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  linarith

/-- A function $f : \mathbb{R} \to \mathbb{R}$ satisfies the parametric fundamental equation of
information of degree $\alpha$ on the half-closed triangle $\overline{D}_2$ if
$f(x) + (1 - x)^\alpha f(y / (1 - x)) = f(y) + (1 - y)^\alpha f(x / (1 - y))$ for all
$(x, y) \in \overline{D}_2$. -/
def IsClosedParametricInfoSolution (α : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃x y : ℝ⦄, (x, y) ∈ closedTriangle →
    f x + (1 - x) ^ α * f (y / (1 - x)) = f y + (1 - y) ^ α * f (x / (1 - y))

/-- Definitional unfolding of `IsClosedParametricInfoSolution`. -/
lemma isClosedParametricInfoSolution_def (α : ℝ) (f : ℝ → ℝ) :
    IsClosedParametricInfoSolution α f ↔
      ∀ ⦃x y : ℝ⦄, (x, y) ∈ closedTriangle →
        f x + (1 - x) ^ α * f (y / (1 - x)) = f y + (1 - y) ^ α * f (x / (1 - y)) := by
  rfl

/-- Unfolded coordinate characterization of `IsClosedParametricInfoSolution`. -/
@[grind =]
lemma isClosedParametricInfoSolution_iff {α : ℝ} {f : ℝ → ℝ} :
    IsClosedParametricInfoSolution α f ↔
      ∀ ⦃x y : ℝ⦄, 0 ≤ x → x < 1 → 0 ≤ y → y < 1 → x + y ≤ 1 →
        f x + (1 - x) ^ α * f (y / (1 - x)) = f y + (1 - y) ^ α * f (x / (1 - y)) := by
  simp [isClosedParametricInfoSolution_def, mem_closedTriangle_iff, and_imp]

/-- Any solution on $\overline{D}_2$ restricts to a solution on $D_2$. -/
theorem IsClosedParametricInfoSolution.isParametricInfoSolution {α : ℝ} {f : ℝ → ℝ}
    (hf : IsClosedParametricInfoSolution α f) : IsParametricInfoSolution α f := by
  intro _ _ hxy
  exact hf (openTriangle_subset_closedTriangle hxy)

/-- Evaluates `IsClosedParametricInfoSolution α f` at a point `(x, y) ∈ closedTriangle`. -/
lemma IsClosedParametricInfoSolution.eq_of_mem_closedTriangle {α : ℝ} {f : ℝ → ℝ}
    (hf : IsClosedParametricInfoSolution α f) {x y : ℝ} (hxy : (x, y) ∈ closedTriangle) :
    f x + (1 - x) ^ α * f (y / (1 - x)) = f y + (1 - y) ^ α * f (x / (1 - y)) := by
  exact hf hxy

/-- Congruence on $[0, 1]$ for `IsClosedParametricInfoSolution`. -/
theorem isClosedParametricInfoSolution_congr {α : ℝ} {f g : ℝ → ℝ}
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = g x) :
    IsClosedParametricInfoSolution α f ↔ IsClosedParametricInfoSolution α g := by
  have hxy_Icc : ∀ {u v : ℝ}, (u, v) ∈ closedTriangle → u ∈ Set.Icc (0 : ℝ) 1 :=
    fun huv ↦ ⟨(mem_closedTriangle_iff.mp huv).1, (mem_closedTriangle_iff.mp huv).2.1.le⟩
  constructor <;> intro hf x y hxy
  · have hfg := hf hxy
    rw [h x (hxy_Icc hxy),
      h (y / (1 - x)) (div_one_sub_fst_mem_Icc_of_mem_closedTriangle hxy),
      h y (hxy_Icc (swap_mem_closedTriangle_of_mem_closedTriangle hxy)),
      h (x / (1 - y))
        (div_one_sub_fst_mem_Icc_of_mem_closedTriangle
          (swap_mem_closedTriangle_of_mem_closedTriangle hxy))] at hfg
    exact hfg
  · have hfg := hf hxy
    rw [← h x (hxy_Icc hxy),
      ← h (y / (1 - x)) (div_one_sub_fst_mem_Icc_of_mem_closedTriangle hxy),
      ← h y (hxy_Icc (swap_mem_closedTriangle_of_mem_closedTriangle hxy)),
      ← h (x / (1 - y))
        (div_one_sub_fst_mem_Icc_of_mem_closedTriangle
          (swap_mem_closedTriangle_of_mem_closedTriangle hxy))] at hfg
    exact hfg

/-- The zero function satisfies `IsClosedParametricInfoSolution α` for every
$\alpha \in \mathbb{R}$. -/
lemma isClosedParametricInfoSolution_zero (α : ℝ) : IsClosedParametricInfoSolution α 0 := by
  intro x y _
  simp

/-- Sums of solutions to `IsClosedParametricInfoSolution α` are solutions. -/
lemma IsClosedParametricInfoSolution.add {α : ℝ} {f g : ℝ → ℝ}
    (hf : IsClosedParametricInfoSolution α f) (hg : IsClosedParametricInfoSolution α g) :
    IsClosedParametricInfoSolution α (f + g) := by
  intro x y hxy
  have h1 := hf hxy
  have h2 := hg hxy
  simp only [Pi.add_apply]
  linarith

/-- Differences of solutions to `IsClosedParametricInfoSolution α` are solutions. -/
lemma IsClosedParametricInfoSolution.sub {α : ℝ} {f g : ℝ → ℝ}
    (hf : IsClosedParametricInfoSolution α f) (hg : IsClosedParametricInfoSolution α g) :
    IsClosedParametricInfoSolution α (f - g) := by
  intro x y hxy
  have h1 := hf hxy
  have h2 := hg hxy
  simp only [Pi.sub_apply]
  linarith

/-- Scalar multiples of solutions to `IsClosedParametricInfoSolution α` are solutions. -/
lemma IsClosedParametricInfoSolution.const_mul {α : ℝ} {f : ℝ → ℝ}
    (hf : IsClosedParametricInfoSolution α f) (c : ℝ) :
    IsClosedParametricInfoSolution α (fun x ↦ c * f x) := by
  intro x y hxy
  have h1 := hf hxy
  linear_combination c * h1

/-- Non-vacuity witness for `IsClosedParametricInfoSolution α`. -/
theorem exists_isClosedParametricInfoSolution (α : ℝ) :
    ∃ f : ℝ → ℝ, IsClosedParametricInfoSolution α f := by
  exact ⟨0, isClosedParametricInfoSolution_zero α⟩

/-- Non-tautology witness for `IsClosedParametricInfoSolution α`. -/
theorem exists_not_isClosedParametricInfoSolution (α : ℝ) :
    ∃ f : ℝ → ℝ, ¬ IsClosedParametricInfoSolution α f := by
  obtain ⟨f, hf⟩ := exists_not_isParametricInfoSolution α
  exact ⟨f, fun h ↦ hf h.isParametricInfoSolution⟩

/-- The two-parameter degree-$\alpha$ model family $x \mapsto c x^\alpha + d(1 - x)^\alpha - d$.
For $\alpha \ne 1$, setting $c = \frac{a}{1 - \alpha}$ and $d = \frac{a}{1 - \alpha} + b$
recovers $f_{a,b,\alpha}(x) = \frac{a}{1 - \alpha}(x^\alpha + (1 - x)^\alpha - 1)
+ b((1 - x)^\alpha - 1)$. -/
def parametricInfoModel (α c d x : ℝ) : ℝ :=
  c * x ^ α + d * (1 - x) ^ α - d

/-- Definitional unfolding of `parametricInfoModel`. -/
lemma parametricInfoModel_def (α c d x : ℝ) :
    parametricInfoModel α c d x = c * x ^ α + d * (1 - x) ^ α - d := by
  rfl

/-- Evaluation form of `parametricInfoModel`. -/
@[grind =]
lemma parametricInfoModel_apply (α c d x : ℝ) :
    parametricInfoModel α c d x = c * x ^ α + d * (1 - x) ^ α - d := by
  rfl

/-- Closed-interval extension of `parametricInfoModel` on $[0, 1]$ with boundary values
$0$ at $x = 0$ and $c - d$ at $x = 1$ (agreeing with `parametricInfoModel` at $0$ and $1$
whenever $\alpha \ne 0$, and yielding a closed-domain solution even at $\alpha = 0$). -/
def closedParametricInfoModel (α c d x : ℝ) : ℝ :=
  if x = 0 then 0 else if x = 1 then c - d else c * x ^ α + d * (1 - x) ^ α - d

/-- Definitional unfolding of `closedParametricInfoModel`. -/
lemma closedParametricInfoModel_def (α c d x : ℝ) :
    closedParametricInfoModel α c d x =
      if x = 0 then 0 else if x = 1 then c - d else c * x ^ α + d * (1 - x) ^ α - d := by
  rfl

/-- Value of `closedParametricInfoModel` at `0`. -/
@[simp, grind =]
lemma closedParametricInfoModel_zero (α c d : ℝ) :
    closedParametricInfoModel α c d 0 = 0 := by
  simp [closedParametricInfoModel_def]

/-- Value of `closedParametricInfoModel` at `1`. -/
@[simp, grind =]
lemma closedParametricInfoModel_one (α c d : ℝ) :
    closedParametricInfoModel α c d 1 = c - d := by
  simp [closedParametricInfoModel_def]

/-- Off the endpoints `0` and `1`, `closedParametricInfoModel` agrees with
`parametricInfoModel`. -/
lemma closedParametricInfoModel_of_ne {α c d x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    closedParametricInfoModel α c d x = parametricInfoModel α c d x := by
  simp [closedParametricInfoModel_def, parametricInfoModel_def, hx0, hx1]

/-- On $(0, 1)$, `closedParametricInfoModel` agrees with `parametricInfoModel`. -/
@[simp, grind =]
lemma closedParametricInfoModel_of_mem_Ioo {α c d x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    closedParametricInfoModel α c d x = parametricInfoModel α c d x := by
  exact closedParametricInfoModel_of_ne hx.1.ne' hx.2.ne

end FundamentalEquation

section DefectAndCocycle

/-- The two-variable coboundary defect
$G_f(x, y) = f(x) + (1 - x)^\alpha f(y / (1 - x)) - f(x + y)$. -/
def parametricInfoDefect (α : ℝ) (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  f x + (1 - x) ^ α * f (y / (1 - x)) - f (x + y)

/-- Definitional unfolding of `parametricInfoDefect`. -/
lemma parametricInfoDefect_def (α : ℝ) (f : ℝ → ℝ) (x y : ℝ) :
    parametricInfoDefect α f x y = f x + (1 - x) ^ α * f (y / (1 - x)) - f (x + y) := by
  rfl

/-- Expresses `parametricInfoDefect` in terms of `parametricInfoLHS`. -/
lemma parametricInfoDefect_eq_parametricInfoLHS_sub (α : ℝ) (f : ℝ → ℝ) (x y : ℝ) :
    parametricInfoDefect α f x y = parametricInfoLHS α f x y - f (x + y) := by
  rfl

/-- The coboundary defect of the zero function vanishes identically. -/
@[simp, grind =]
lemma parametricInfoDefect_zero (α x y : ℝ) : parametricInfoDefect α 0 x y = 0 := by
  simp [parametricInfoDefect_def]

/-- Additivity of `parametricInfoDefect` in the function argument. -/
lemma parametricInfoDefect_add (α : ℝ) (f g : ℝ → ℝ) (x y : ℝ) :
    parametricInfoDefect α (f + g) x y =
      parametricInfoDefect α f x y + parametricInfoDefect α g x y := by
  simp only [parametricInfoDefect_def, Pi.add_apply]
  ring

/-- Subtractivity of `parametricInfoDefect` in the function argument. -/
lemma parametricInfoDefect_sub (α : ℝ) (f g : ℝ → ℝ) (x y : ℝ) :
    parametricInfoDefect α (f - g) x y =
      parametricInfoDefect α f x y - parametricInfoDefect α g x y := by
  simp only [parametricInfoDefect_def, Pi.sub_apply]
  ring

/-- Homogeneity of `parametricInfoDefect` under scalar multiplication of the function. -/
lemma parametricInfoDefect_smul (α c : ℝ) (f : ℝ → ℝ) (x y : ℝ) :
    parametricInfoDefect α (c • f) x y = c * parametricInfoDefect α f x y := by
  simp only [parametricInfoDefect_def, Pi.smul_apply, smul_eq_mul]
  ring

/-- Expresses the antisymmetric defect $G_f(x, y) - G_f(y, x)$ directly in terms of the
fundamental equation difference. -/
theorem parametricInfoDefect_sub_swap (α : ℝ) (f : ℝ → ℝ) (x y : ℝ) :
    parametricInfoDefect α f x y - parametricInfoDefect α f y x =
      f x + (1 - x) ^ α * f (y / (1 - x)) - f y - (1 - y) ^ α * f (x / (1 - y)) := by
  simp only [parametricInfoDefect_def, add_comm y x]
  ring

/-- The absolute antisymmetric defect $|G_f(x, y) - G_f(y, x)|$ equals the absolute
fundamental-equation defect. -/
theorem abs_parametricInfoDefect_sub_swap (α : ℝ) (f : ℝ → ℝ) (x y : ℝ) :
    |parametricInfoDefect α f x y - parametricInfoDefect α f y x| =
      |f x + (1 - x) ^ α * f (y / (1 - x)) - f y - (1 - y) ^ α * f (x / (1 - y))| := by
  rw [parametricInfoDefect_sub_swap]

/-- A function $f$ solves the degree-$\alpha$ fundamental equation on $D_2$ if and only if its
coboundary defect $G_f$ is symmetric on $D_2$. -/
theorem isParametricInfoSolution_iff_parametricInfoDefect_comm {α : ℝ} {f : ℝ → ℝ} :
    IsParametricInfoSolution α f ↔
      ∀ ⦃x y : ℝ⦄, (x, y) ∈ openTriangle →
        parametricInfoDefect α f x y = parametricInfoDefect α f y x := by
  rw [isParametricInfoSolution_def]
  refine forall₃_congr fun x y _ ↦ ?_
  rw [← sub_eq_zero, ← sub_eq_zero (b := parametricInfoDefect α f y x),
    parametricInfoDefect_sub_swap]
  ring_nf

/-- Degree-$\alpha$ $2$-cocycle identity for `parametricInfoDefect` on `openTetrahedron`:
for every $(x, y, z) \in D_3$,
$G_f(x, y) + G_f(x + y, z) = G_f(x, y + z) + (1 - x)^\alpha G_f(y / (1 - x), z / (1 - x))$. -/
theorem parametricInfoDefect_cocycle (α : ℝ) (f : ℝ → ℝ) {x y z : ℝ}
    (h : (x, y, z) ∈ openTetrahedron) :
    parametricInfoDefect α f x y + parametricInfoDefect α f (x + y) z =
      parametricInfoDefect α f x (y + z) +
        (1 - x) ^ α * parametricInfoDefect α f (y / (1 - x)) (z / (1 - x)) := by
  obtain ⟨hx, hy, hz, hxyz⟩ := mem_openTetrahedron_iff.mp h
  have hx1 : 0 < 1 - x := by linarith
  have hxy1 : 0 < 1 - x - y := by linarith
  have hdiv : 1 - y / (1 - x) = (1 - x - y) / (1 - x) := by
    field_simp [hx1.ne']
  have harg : (z / (1 - x)) / (1 - y / (1 - x)) = z / (1 - x - y) := by
    rw [hdiv]
    field_simp [hx1.ne', hxy1.ne']
  have hpow : (1 - x) ^ α * (1 - y / (1 - x)) ^ α = (1 - (x + y)) ^ α := by
    rw [← Real.mul_rpow hx1.le (by rw [hdiv]; exact div_nonneg hxy1.le hx1.le), hdiv]
    congr 1
    field_simp [hx1.ne']
    ring
  have hsum_div : y / (1 - x) + z / (1 - x) = (y + z) / (1 - x) := (add_div y z (1 - x)).symm
  have hsub_assoc : 1 - (x + y) = 1 - x - y := by ring
  have hsum_assoc : x + (y + z) = x + y + z := by ring
  simp only [parametricInfoDefect_def, harg, hsum_div, hsub_assoc, hsum_assoc]
  rw [mul_sub, mul_add, ← mul_assoc, hpow, hsub_assoc]
  ring

/-- Three-term antisymmetric cancellation identity on `openTetrahedron`:
for every $(x, y, z) \in D_3$,
$G_f(y, z) - (1 - x)^\alpha G_f(y / (1 - x), z / (1 - x))$ is a linear combination of three
antisymmetric defects $G_f(u, v) - G_f(v, u)$ on $D_2$. -/
theorem parametricInfoDefect_sub_mul_eq (α : ℝ) (f : ℝ → ℝ) {x y z : ℝ}
    (h : (x, y, z) ∈ openTetrahedron) :
    parametricInfoDefect α f y z -
        (1 - x) ^ α * parametricInfoDefect α f (y / (1 - x)) (z / (1 - x)) =
      (parametricInfoDefect α f x (y + z) - parametricInfoDefect α f (y + z) x) -
        (parametricInfoDefect α f x y - parametricInfoDefect α f y x) -
        (1 - y) ^ α *
          (parametricInfoDefect α f (x / (1 - y)) (z / (1 - y)) -
            parametricInfoDefect α f (z / (1 - y)) (x / (1 - y))) := by
  have h1 := parametricInfoDefect_cocycle α f h
  have h2 := parametricInfoDefect_cocycle α f (swap_first_second_mem_openTetrahedron h)
  have h3 := parametricInfoDefect_cocycle α f (rotate_mem_openTetrahedron h)
  rw [add_comm y x] at h2
  rw [add_comm z x] at h3
  linarith

/-- Scaled cancellation identity on $D_2$: for every $(u, v) \in D_2$ and $t \in (0, 1)$,
$t^\alpha G_f(u, v) - G_f(t u, t v)$ decomposes into three antisymmetric defects at
$(1 - t, t u, t v) \in D_3$. -/
theorem parametricInfoDefect_smul_sub_eq (α : ℝ) (f : ℝ → ℝ) {t u v : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (huv : (u, v) ∈ openTriangle) :
    t ^ α * parametricInfoDefect α f u v - parametricInfoDefect α f (t * u) (t * v) =
      (parametricInfoDefect α f (1 - t) (t * u) - parametricInfoDefect α f (t * u) (1 - t)) +
        (1 - t * u) ^ α *
          (parametricInfoDefect α f ((1 - t) / (1 - t * u)) (t * v / (1 - t * u)) -
            parametricInfoDefect α f (t * v / (1 - t * u)) ((1 - t) / (1 - t * u))) -
        (parametricInfoDefect α f (1 - t) (t * (u + v)) -
          parametricInfoDefect α f (t * (u + v)) (1 - t)) := by
  have h := parametricInfoDefect_sub_mul_eq α f (ray_mem_openTetrahedron ht huv)
  have ht_ne : t ≠ 0 := ht.1.ne'
  have h1t : 1 - (1 - t) = t := by ring
  have hmul : t * u + t * v = t * (u + v) := by ring
  rw [h1t, mul_div_cancel_left₀ u ht_ne, mul_div_cancel_left₀ v ht_ne, hmul] at h
  linarith

/-- Quantitative defect bound on `openTetrahedron`: if $|G_f(u, v) - G_f(v, u)| \le \varepsilon$
for all $(u, v) \in D_2$, then
$|G_f(y, z) - (1 - x)^\alpha G_f(y / (1 - x), z / (1 - x))| \le (2 + (1 - y)^\alpha)\varepsilon$
for all $(x, y, z) \in D_3$. -/
theorem abs_parametricInfoDefect_sub_mul_le {α : ℝ} {f : ℝ → ℝ} {ε : ℝ}
    (hε : ∀ ⦃u v : ℝ⦄, (u, v) ∈ openTriangle →
      |parametricInfoDefect α f u v - parametricInfoDefect α f v u| ≤ ε)
    {x y z : ℝ} (h : (x, y, z) ∈ openTetrahedron) :
    |parametricInfoDefect α f y z -
        (1 - x) ^ α * parametricInfoDefect α f (y / (1 - x)) (z / (1 - x))| ≤
      (2 + (1 - y) ^ α) * ε := by
  rw [parametricInfoDefect_sub_mul_eq α f h]
  have h1 := hε (fst_add_snd_mem_openTriangle_of_mem_openTetrahedron h)
  have h2 := hε (fst_snd_mem_openTriangle_of_mem_openTetrahedron h)
  have h3 := hε (div_one_sub_fst_mem_openTriangle_of_mem_openTetrahedron
    (swap_first_second_mem_openTetrahedron h))
  have hy1 : 0 ≤ 1 - y :=
    (one_sub_fst_pos_of_mem_openTriangle (snd_thd_mem_openTriangle_of_mem_openTetrahedron h)).le
  have hpow_nn : 0 ≤ (1 - y) ^ α := Real.rpow_nonneg hy1 α
  set A := parametricInfoDefect α f x (y + z) - parametricInfoDefect α f (y + z) x
  set B := parametricInfoDefect α f x y - parametricInfoDefect α f y x
  set C := (1 - y) ^ α *
    (parametricInfoDefect α f (x / (1 - y)) (z / (1 - y)) -
      parametricInfoDefect α f (z / (1 - y)) (x / (1 - y)))
  have htri1 : |A - B - C| ≤ |A - B| + |C| := abs_sub _ _
  have htri2 : |A - B| ≤ |A| + |B| := abs_sub _ _
  have hC : |C| ≤ (1 - y) ^ α * ε := by
    rw [abs_mul, abs_of_nonneg hpow_nn]
    exact mul_le_mul_of_nonneg_left h3 hpow_nn
  linarith

/-- Scaled quantitative defect bound on $D_2$: if $|G_f(u, v) - G_f(v, u)| \le \varepsilon$
for all $(u, v) \in D_2$, then
$|G_f(t u, t v) - t^\alpha G_f(u, v)| \le (2 + (1 - t u)^\alpha)\varepsilon$ for all
$(u, v) \in D_2$ and $t \in (0, 1)$. -/
theorem abs_parametricInfoDefect_smul_sub_le {α : ℝ} {f : ℝ → ℝ} {ε : ℝ}
    (hε : ∀ ⦃u v : ℝ⦄, (u, v) ∈ openTriangle →
      |parametricInfoDefect α f u v - parametricInfoDefect α f v u| ≤ ε)
    {t u v : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (huv : (u, v) ∈ openTriangle) :
    |parametricInfoDefect α f (t * u) (t * v) - t ^ α * parametricInfoDefect α f u v| ≤
      (2 + (1 - t * u) ^ α) * ε := by
  have hbound := abs_parametricInfoDefect_sub_mul_le hε (ray_mem_openTetrahedron ht huv)
  have ht_ne : t ≠ 0 := ht.1.ne'
  have h1t : 1 - (1 - t) = t := by ring
  simpa only [h1t, mul_div_cancel_left₀ u ht_ne, mul_div_cancel_left₀ v ht_ne] using hbound

/-- For any solution $f$ of the degree-$\alpha$ fundamental equation on $D_2$, the coboundary
defect $G_f$ is $\alpha$-homogeneous: $G_f(t u, t v) = t^\alpha G_f(u, v)$ for all
$t \in (0, 1)$ and $(u, v) \in D_2$. -/
theorem parametricInfoDefect_smul_of_isParametricInfoSolution {α : ℝ} {f : ℝ → ℝ}
    (hf : IsParametricInfoSolution α f) {t u v : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (huv : (u, v) ∈ openTriangle) :
    parametricInfoDefect α f (t * u) (t * v) = t ^ α * parametricInfoDefect α f u v := by
  have hsym := isParametricInfoSolution_iff_parametricInfoDefect_comm.mp hf
  have hzero : ∀ ⦃a b : ℝ⦄, (a, b) ∈ openTriangle →
      |parametricInfoDefect α f a b - parametricInfoDefect α f b a| ≤ 0 := fun a b hab ↦ by
    rw [hsym hab, sub_self, abs_zero]
  have hle := abs_parametricInfoDefect_smul_sub_le hzero ht huv
  rw [mul_zero, abs_nonpos_iff, sub_eq_zero] at hle
  exact hle

end DefectAndCocycle

section GeneralSolution

/-- For every $\alpha \in \mathbb{R}$, the power function $x \mapsto x^\alpha$ satisfies the
parametric fundamental equation of degree $\alpha$ on $D_2$. -/
theorem isParametricInfoSolution_rpow (α : ℝ) :
    IsParametricInfoSolution α (fun x ↦ x ^ α) := by
  intro x y hxy
  obtain ⟨hx, hy, _⟩ := mem_openTriangle_iff.mp hxy
  have hx1 := one_sub_fst_pos_of_mem_openTriangle hxy
  have hy1 := one_sub_snd_pos_of_mem_openTriangle hxy
  dsimp only
  rw [Real.div_rpow hy.le hx1.le, Real.div_rpow hx.le hy1.le,
    mul_div_cancel₀ _ (Real.rpow_pos_of_pos hx1 α).ne',
    mul_div_cancel₀ _ (Real.rpow_pos_of_pos hy1 α).ne', add_comm]

/-- For every $\alpha \in \mathbb{R}$, the function $x \mapsto (1 - x)^\alpha - 1$ satisfies the
parametric fundamental equation of degree $\alpha$ on $D_2$. -/
theorem isParametricInfoSolution_one_sub_rpow_sub_one (α : ℝ) :
    IsParametricInfoSolution α (fun x ↦ (1 - x) ^ α - 1) := by
  intro x y hxy
  obtain ⟨_, _, hsum⟩ := mem_openTriangle_iff.mp hxy
  have hx1 := one_sub_fst_pos_of_mem_openTriangle hxy
  have hy1 := one_sub_snd_pos_of_mem_openTriangle hxy
  have hxy1 : 0 < 1 - x - y := by linarith
  have hL : 1 - y / (1 - x) = (1 - x - y) / (1 - x) := by
    field_simp [hx1.ne']
  have hR : 1 - x / (1 - y) = (1 - x - y) / (1 - y) := by
    field_simp [hy1.ne']
    ring
  dsimp only
  rw [hL, hR, Real.div_rpow hxy1.le hx1.le, Real.div_rpow hxy1.le hy1.le,
    mul_sub, mul_one, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hx1 α).ne',
    mul_sub, mul_one, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hy1 α).ne']
  ring

/-- For every $\alpha, c, d \in \mathbb{R}$, `parametricInfoModel α c d` solves the degree-$\alpha$
fundamental equation on $D_2$. -/
theorem isParametricInfoSolution_parametricInfoModel (α c d : ℝ) :
    IsParametricInfoSolution α (parametricInfoModel α c d) := by
  have hsol := ((isParametricInfoSolution_rpow α).const_mul c).add
    ((isParametricInfoSolution_one_sub_rpow_sub_one α).const_mul d)
  intro x y hxy
  simpa only [parametricInfoModel_apply, Pi.add_apply, mul_sub, mul_one, ← add_sub_assoc]
    using hsol hxy

/-- Any function agreeing with `parametricInfoModel α c d` on $(0, 1)$ satisfies
`IsParametricInfoSolution α`. -/
theorem isParametricInfoSolution_of_eq_parametricInfoModel {α c d : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Ioo (0 : ℝ) 1, f x = parametricInfoModel α c d x) :
    IsParametricInfoSolution α f := by
  exact (isParametricInfoSolution_congr hf).mpr (isParametricInfoSolution_parametricInfoModel α c d)

/-- For every $\alpha, c, d \in \mathbb{R}$, `closedParametricInfoModel α c d` solves the
degree-$\alpha$ fundamental equation on $\overline{D}_2$. -/
theorem isClosedParametricInfoSolution_closedParametricInfoModel (α c d : ℝ) :
    IsClosedParametricInfoSolution α (closedParametricInfoModel α c d) := by
  intro x y hxy
  obtain ⟨hx0, hx1, hy0, hy1, hsum⟩ := mem_closedTriangle_iff.mp hxy
  rcases hx0.eq_or_lt with rfl | hx_pos
  · simp [closedParametricInfoModel_zero]
  rcases hy0.eq_or_lt with rfl | hy_pos
  · simp [closedParametricInfoModel_zero]
  rcases hsum.eq_or_lt with hdiag | hstrict
  · have hxe : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx_pos, hx1⟩
    have hye : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hy_pos, hy1⟩
    have h1x : 1 - x = y := by linarith
    have h1y : 1 - y = x := by linarith
    have hd1 : y / (1 - x) = 1 := by rw [h1x, div_self hy_pos.ne']
    have hd2 : x / (1 - y) = 1 := by rw [h1y, div_self hx_pos.ne']
    rw [closedParametricInfoModel_of_mem_Ioo hxe, closedParametricInfoModel_of_mem_Ioo hye,
      hd1, hd2, closedParametricInfoModel_one, parametricInfoModel_apply,
      parametricInfoModel_apply, h1x, h1y]
    ring
  · have hopen : (x, y) ∈ openTriangle := mem_openTriangle_iff.mpr ⟨hx_pos, hy_pos, hstrict⟩
    have hsol := isParametricInfoSolution_parametricInfoModel α c d hopen
    rw [closedParametricInfoModel_of_mem_Ioo (fst_mem_Ioo_of_mem_openTriangle hopen),
      closedParametricInfoModel_of_mem_Ioo (div_one_sub_fst_mem_Ioo_of_mem_openTriangle hopen),
      closedParametricInfoModel_of_mem_Ioo (snd_mem_Ioo_of_mem_openTriangle hopen),
      closedParametricInfoModel_of_mem_Ioo (div_one_sub_snd_mem_Ioo_of_mem_openTriangle hopen)]
    exact hsol

/-- Corner-point identity on the full topological closure $\overline{D}_2^{\mathrm{cl}}$:
under Lean's totalized conventions $0 / 0 = 0$ and $0^\alpha$, `closedParametricInfoModel α c d`
satisfies the degree-$\alpha$ fundamental equation at $(1, 0)$ and $(0, 1)$. -/
theorem closedParametricInfoModel_corner_eq (α c d : ℝ) :
    parametricInfoLHS α (closedParametricInfoModel α c d) 1 0 =
      parametricInfoLHS α (closedParametricInfoModel α c d) 0 1 := by
  simp [parametricInfoLHS_apply, closedParametricInfoModel_zero, closedParametricInfoModel_one]

/-- Any function agreeing with `closedParametricInfoModel α c d` on $[0, 1]$ satisfies
`IsClosedParametricInfoSolution α`. -/
theorem isClosedParametricInfoSolution_of_eq_closedParametricInfoModel {α c d : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = closedParametricInfoModel α c d x) :
    IsClosedParametricInfoSolution α f := by
  exact (isClosedParametricInfoSolution_congr hf).mpr
    (isClosedParametricInfoSolution_closedParametricInfoModel α c d)

private lemma one_sub_two_mul_half_rpow_ne_zero {α : ℝ} (hα1 : α ≠ 1) :
    (1 : ℝ) - 2 * (1 / 2 : ℝ) ^ α ≠ 0 := by
  intro heq
  have hpow : (1 / 2 : ℝ) ^ α = (1 / 2 : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    linarith
  exact hα1 ((Real.rpow_right_inj (by norm_num) (by norm_num)).mp hpow)

private lemma half_rpow_ne_one {α : ℝ} (hα0 : α ≠ 0) : (1 / 2 : ℝ) ^ α ≠ 1 := by
  intro heq
  have hpow : (1 / 2 : ℝ) ^ α = (1 / 2 : ℝ) ^ (0 : ℝ) := by
    rw [Real.rpow_zero]
    exact heq
  exact hα0 ((Real.rpow_right_inj (by norm_num) (by norm_num)).mp hpow)

private lemma parametricInfoDefect_cocycle_of_isParametricInfoSolution {α : ℝ} {f : ℝ → ℝ}
    (hf : IsParametricInfoSolution α f) {x y z : ℝ} (h : (x, y, z) ∈ openTetrahedron) :
    parametricInfoDefect α f x y + parametricInfoDefect α f (x + y) z =
      parametricInfoDefect α f x (y + z) + parametricInfoDefect α f y z := by
  have hx1 : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := by
    obtain ⟨hx, hy, hz, hxyz⟩ := mem_openTetrahedron_iff.mp h
    exact ⟨by linarith, by linarith⟩
  have hdiv := div_one_sub_fst_mem_openTriangle_of_mem_openTetrahedron h
  have hhom := parametricInfoDefect_smul_of_isParametricInfoSolution hf hx1 hdiv
  have hx1_ne : 1 - x ≠ 0 := (by linarith [hx1.1] : 0 < 1 - x).ne'
  rw [mul_div_cancel₀ _ hx1_ne, mul_div_cancel₀ _ hx1_ne] at hhom
  rw [parametricInfoDefect_cocycle α f h, hhom]

private lemma parametricInfoDefect_diag_eq {α : ℝ} {f : ℝ → ℝ}
    (hf : IsParametricInfoSolution α f) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    parametricInfoDefect α f s s =
      4 ^ α * parametricInfoDefect α f (1 / 4) (1 / 4) * s ^ α := by
  have hss : (s, s) ∈ openTriangle := mem_openTriangle_iff.mpr ⟨hs.1, hs.1, by linarith [hs.2]⟩
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have h2s : 2 * s ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h1 := parametricInfoDefect_smul_of_isParametricInfoSolution hf hhalf hss
  have h2 := parametricInfoDefect_smul_of_isParametricInfoSolution hf h2s
    quarter_pair_mem_openTriangle
  have harg1 : (1 / 2 : ℝ) * s = 2 * s * (1 / 4) := by ring
  rw [harg1, h2] at h1
  have hhalf_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  have h4_eq : (2 * s) ^ α / (1 / 2 : ℝ) ^ α = 4 ^ α * s ^ α := by
    rw [← Real.div_rpow (by linarith [hs.1]) (by norm_num)]
    have h4s : 2 * s / (1 / 2 : ℝ) = 4 * s := by ring
    rw [h4s, Real.mul_rpow (by norm_num) hs.1.le]
  have h1' : parametricInfoDefect α f s s * (1 / 2 : ℝ) ^ α =
      (2 * s) ^ α * parametricInfoDefect α f (1 / 4) (1 / 4) := by
    linarith
  calc
    parametricInfoDefect α f s s
      = (2 * s) ^ α * parametricInfoDefect α f (1 / 4) (1 / 4) / (1 / 2 : ℝ) ^ α :=
        eq_div_of_mul_eq hhalf_pos.ne' h1'
    _ = ((2 * s) ^ α / (1 / 2 : ℝ) ^ α) * parametricInfoDefect α f (1 / 4) (1 / 4) := by ring
    _ = 4 ^ α * parametricInfoDefect α f (1 / 4) (1 / 4) * s ^ α := by rw [h4_eq]; ring

private lemma parametricInfoDefect_eq_of_isParametricInfoSolution {α : ℝ} {f : ℝ → ℝ}
    (hα1 : α ≠ 1) (hf : IsParametricInfoSolution α f) :
    ∃ c : ℝ, ∀ ⦃x y : ℝ⦄, (x, y) ∈ openTriangle →
      parametricInfoDefect α f x y = c * (x ^ α + y ^ α - (x + y) ^ α) := by
  let k : ℝ := -(2 ^ α * parametricInfoDefect α f (1 / 4) (1 / 4)) /
    (1 - 2 * (1 / 2 : ℝ) ^ α)
  refine ⟨k, fun x y hxy ↦ ?_⟩
  obtain ⟨hx, hy, hsum⟩ := mem_openTriangle_iff.mp hxy
  let u : ℝ := x / 2
  let v : ℝ := y / 2
  have hu : 0 < u := by simp only [u]; linarith
  have hv : 0 < v := by simp only [v]; linarith
  have huv_lt : u + v < 1 / 2 := by simp only [u, v]; linarith
  have ht1 : (u, u, 2 * v) ∈ openTetrahedron := by
    rw [mem_openTetrahedron_iff]
    dsimp only
    exact ⟨hu, hu, by linarith, by linarith⟩
  have ht2 : (u + v, v, u) ∈ openTetrahedron := by
    rw [mem_openTetrahedron_iff]
    dsimp only
    exact ⟨by linarith, hv, hu, by linarith⟩
  have ht3 : (u, v, v) ∈ openTetrahedron := by
    rw [mem_openTetrahedron_iff]
    dsimp only
    exact ⟨hu, hv, hv, by linarith⟩
  have hc1 := parametricInfoDefect_cocycle_of_isParametricInfoSolution hf ht1
  have hc2 := parametricInfoDefect_cocycle_of_isParametricInfoSolution hf ht2
  have hc3 := parametricInfoDefect_cocycle_of_isParametricInfoSolution hf ht3
  have hsym := isParametricInfoSolution_iff_parametricInfoDefect_comm.mp hf
  have hsym1 : parametricInfoDefect α f u (u + 2 * v) =
      parametricInfoDefect α f (u + v + v) u := by
    have htri : (u, u + 2 * v) ∈ openTriangle := by
      rw [mem_openTriangle_iff]
      dsimp only
      exact ⟨hu, by linarith, by linarith⟩
    rw [hsym htri, show u + 2 * v = u + v + v by ring]
  have hsym2 : parametricInfoDefect α f v u = parametricInfoDefect α f u v := by
    apply hsym
    rw [mem_openTriangle_iff]
    dsimp only
    exact ⟨hv, hu, by linarith⟩
  have huu : u + u = x := by simp only [u]; ring
  have h2v : 2 * v = y := by simp only [v]; ring
  have hvv : v + v = 2 * v := by ring
  have hvu : v + u = u + v := by ring
  rw [hsym1, huu, h2v] at hc1
  rw [hvu, hsym2] at hc2
  rw [hvv, h2v] at hc3
  have hGxy : parametricInfoDefect α f x y =
      2 * parametricInfoDefect α f u v - parametricInfoDefect α f u u -
        parametricInfoDefect α f v v + parametricInfoDefect α f (u + v) (u + v) := by
    linarith
  have hhom : parametricInfoDefect α f u v =
      (1 / 2 : ℝ) ^ α * parametricInfoDefect α f x y := by
    simpa [u, v, one_div, inv_mul_eq_div] using
      parametricInfoDefect_smul_of_isParametricInfoSolution hf
        (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1) hxy
  have hscaled : (1 - 2 * (1 / 2 : ℝ) ^ α) * parametricInfoDefect α f x y =
      parametricInfoDefect α f (u + v) (u + v) - parametricInfoDefect α f u u -
        parametricInfoDefect α f v v := by
    linarith
  have hu_diag := parametricInfoDefect_diag_eq hf ⟨hu, by linarith⟩
  have hv_diag := parametricInfoDefect_diag_eq hf ⟨hv, by linarith⟩
  have huv_diag := parametricInfoDefect_diag_eq hf ⟨by linarith, huv_lt⟩
  have h4half : (4 : ℝ) ^ α * (1 / 2 : ℝ) ^ α = 2 ^ α := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have hu_pow : (4 : ℝ) ^ α * u ^ α = 2 ^ α * x ^ α := by
    rw [show u = 1 / 2 * x by simp only [u]; ring,
      Real.mul_rpow (by norm_num) hx.le, ← mul_assoc, h4half]
  have hv_pow : (4 : ℝ) ^ α * v ^ α = 2 ^ α * y ^ α := by
    rw [show v = 1 / 2 * y by simp only [v]; ring,
      Real.mul_rpow (by norm_num) hy.le, ← mul_assoc, h4half]
  have huv_pow : (4 : ℝ) ^ α * (u + v) ^ α = 2 ^ α * (x + y) ^ α := by
    rw [show u + v = 1 / 2 * (x + y) by simp only [u, v]; ring,
      Real.mul_rpow (by norm_num) (by linarith), ← mul_assoc, h4half]
  have hrhs : parametricInfoDefect α f (u + v) (u + v) - parametricInfoDefect α f u u -
      parametricInfoDefect α f v v =
      -(2 ^ α * parametricInfoDefect α f (1 / 4) (1 / 4)) *
        (x ^ α + y ^ α - (x + y) ^ α) := by
    rw [huv_diag, hu_diag, hv_diag]
    linear_combination parametricInfoDefect α f (1 / 4) (1 / 4) * (huv_pow - hu_pow - hv_pow)
  rw [hrhs] at hscaled
  have hne := one_sub_two_mul_half_rpow_ne_zero hα1
  calc
    parametricInfoDefect α f x y
      = ((1 - 2 * (1 / 2 : ℝ) ^ α) * parametricInfoDefect α f x y) /
          (1 - 2 * (1 / 2 : ℝ) ^ α) := (mul_div_cancel_left₀ _ hne).symm
    _ = k * (x ^ α + y ^ α - (x + y) ^ α) := by rw [hscaled]; dsimp [k]; ring

private lemma parametricInfoDefect_sym_component {α c x y : ℝ} (hxy : (x, y) ∈ openTriangle) :
    parametricInfoDefect α (fun t ↦ c * (t ^ α + (1 - t) ^ α - 1)) x y =
      c * (x ^ α + y ^ α - (x + y) ^ α) := by
  obtain ⟨hx, hy, hsum⟩ := mem_openTriangle_iff.mp hxy
  have hx1 := one_sub_fst_pos_of_mem_openTriangle hxy
  have hxy1 : 0 < 1 - x - y := by linarith
  have h1 : 1 - y / (1 - x) = (1 - x - y) / (1 - x) := by
    field_simp [hx1.ne']
  rw [parametricInfoDefect_def, h1, Real.div_rpow hy.le hx1.le, Real.div_rpow hxy1.le hx1.le]
  have hpow : (1 - x) ^ α ≠ 0 := (Real.rpow_pos_of_pos hx1 α).ne'
  field_simp [hpow]
  have hsum' : 1 - (x + y) = 1 - x - y := by ring
  rw [hsum']
  ring

private lemma asym_remainder_eq {α : ℝ} {h : ℝ → ℝ} (hα0 : α ≠ 0)
    (hh : ∀ ⦃x y : ℝ⦄, (x, y) ∈ openTriangle → parametricInfoDefect α h x y = 0) :
    ∃ b : ℝ, ∀ x ∈ Set.Ioo (0 : ℝ) 1, h x = b * ((1 - x) ^ α - 1) := by
  let k : ℝ → ℝ := fun u ↦ h (1 - u)
  have hk_mul : ∀ {u v : ℝ}, u ∈ Set.Ioo (0 : ℝ) 1 → v ∈ Set.Ioo (0 : ℝ) 1 →
      k (u * v) = k u + u ^ α * k v := by
    intro u v hu hv
    have hv1 : 1 - v ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
    have htri : (1 - u, u * (1 - v)) ∈ openTriangle := one_sub_smul_mem_openTriangle hu hv1
    have hdef := hh htri
    have h1u : 1 - (1 - u) = u := by ring
    have hdiv : u * (1 - v) / u = 1 - v := mul_div_cancel_left₀ _ hu.1.ne'
    have hsum : 1 - u + u * (1 - v) = 1 - u * v := by ring
    rw [parametricInfoDefect_def, h1u, hdiv, hsum, sub_eq_zero] at hdef
    exact hdef.symm
  have hk_comm : ∀ {u v : ℝ}, u ∈ Set.Ioo (0 : ℝ) 1 → v ∈ Set.Ioo (0 : ℝ) 1 →
      (u ^ α - 1) * k v = (v ^ α - 1) * k u := by
    intro u v hu hv
    have h1 := hk_mul hu hv
    have h2 := hk_mul hv hu
    rw [mul_comm u v] at h1
    linarith
  let b : ℝ := k (1 / 2) / ((1 / 2 : ℝ) ^ α - 1)
  refine ⟨b, fun x hx ↦ ?_⟩
  have h1x : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have heq := hk_comm h1x (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
  have hne : (1 / 2 : ℝ) ^ α - 1 ≠ 0 := sub_ne_zero.mpr (half_rpow_ne_one hα0)
  have hk_val : k (1 - x) = b * ((1 - x) ^ α - 1) := by
    dsimp [b]
    field_simp [hne]
    linarith
  simpa [k] using hk_val

/-- **Maksa–Kannappan–Ng general solution theorem on $D_2$**: for $\alpha \in \mathbb{R} \setminus
\{0, 1\}$, every solution $f : \mathbb{R} \to \mathbb{R}$ of the degree-$\alpha$ fundamental
equation on `openTriangle` agrees on $(0, 1)$ with `parametricInfoModel α c d` for some
$c, d \in \mathbb{R}$. -/
theorem exists_eq_parametricInfoModel_of_isParametricInfoSolution {α : ℝ} {f : ℝ → ℝ}
    (hα0 : α ≠ 0) (hα1 : α ≠ 1) (hf : IsParametricInfoSolution α f) :
    ∃ c d : ℝ, ∀ x ∈ Set.Ioo (0 : ℝ) 1, f x = parametricInfoModel α c d x := by
  obtain ⟨c, hc⟩ := parametricInfoDefect_eq_of_isParametricInfoSolution hα1 hf
  let fSym : ℝ → ℝ := fun t ↦ c * (t ^ α + (1 - t) ^ α - 1)
  let h : ℝ → ℝ := f - fSym
  have hh : ∀ ⦃x y : ℝ⦄, (x, y) ∈ openTriangle → parametricInfoDefect α h x y = 0 := by
    intro x y hxy
    dsimp [h]
    rw [parametricInfoDefect_sub, hc hxy, parametricInfoDefect_sym_component hxy, sub_self]
  obtain ⟨b, hb⟩ := asym_remainder_eq hα0 hh
  refine ⟨c, c + b, fun x hx ↦ ?_⟩
  have hbx := hb x hx
  simp only [h, fSym, Pi.sub_apply] at hbx
  rw [parametricInfoModel_apply]
  linarith

/-- Characterization of degree-$\alpha$ solutions on $D_2$ for $\alpha \ne 0, 1$. -/
theorem isParametricInfoSolution_iff_exists_eq {α : ℝ} {f : ℝ → ℝ}
    (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    IsParametricInfoSolution α f ↔
      ∃ c d : ℝ, ∀ x ∈ Set.Ioo (0 : ℝ) 1, f x = parametricInfoModel α c d x := by
  exact ⟨exists_eq_parametricInfoModel_of_isParametricInfoSolution hα0 hα1,
    fun ⟨_, _, h⟩ ↦ isParametricInfoSolution_of_eq_parametricInfoModel h⟩

/-- Characterization of degree-$\alpha$ solutions on $D_2$ when $\alpha < 0$. -/
theorem isParametricInfoSolution_iff_exists_eq_of_neg {α : ℝ} {f : ℝ → ℝ} (hα : α < 0) :
    IsParametricInfoSolution α f ↔
      ∃ c d : ℝ, ∀ x ∈ Set.Ioo (0 : ℝ) 1, f x = parametricInfoModel α c d x := by
  exact isParametricInfoSolution_iff_exists_eq hα.ne (by linarith)

/-- General solution on $\overline{D}_2$: for $\alpha \in \mathbb{R} \setminus \{0, 1\}$, every
solution $f$ of `IsClosedParametricInfoSolution α f` agrees on $[0, 1]$ with
`closedParametricInfoModel α c d` for some $c, d \in \mathbb{R}$. -/
theorem exists_eq_closedParametricInfoModel_of_isClosedParametricInfoSolution {α : ℝ}
    {f : ℝ → ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) (hf : IsClosedParametricInfoSolution α f) :
    ∃ c d : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = closedParametricInfoModel α c d x := by
  obtain ⟨c, d, hIoo⟩ :=
    exists_eq_parametricInfoModel_of_isParametricInfoSolution hα0 hα1 hf.isParametricInfoSolution
  have hf0 : f 0 = 0 := by
    have hpt : ((1 : ℝ) / 2, (0 : ℝ)) ∈ closedTriangle :=
      mk_zero_mem_closedTriangle (by norm_num)
    have heq := hf hpt
    have h12 : (1 : ℝ) - 0 = 1 := by ring
    have h12' : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
    have h0div : (0 : ℝ) / (1 / 2 : ℝ) = 0 := by norm_num
    have hhalf : (1 / 2 : ℝ) / 1 = 1 / 2 := by norm_num
    rw [h12, h12', h0div, hhalf, Real.one_rpow, one_mul] at heq
    have hmul : ((1 / 2 : ℝ) ^ α - 1) * f 0 = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (half_rpow_ne_one hα0))
  have hf1 : f 1 = c - d := by
    have hpt : ((1 : ℝ) / 3, (2 : ℝ) / 3) ∈ closedTriangle := by
      have h13_mem : (1 / 3 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
      have htri := mk_one_sub_mem_closedTriangle h13_mem
      rwa [show (1 : ℝ) - 1 / 3 = 2 / 3 by ring] at htri
    have heq := hf hpt
    have hdiv1 : ((2 : ℝ) / 3) / (1 - (1 : ℝ) / 3) = 1 := by norm_num
    have hdiv2 : ((1 : ℝ) / 3) / (1 - (2 : ℝ) / 3) = 1 := by norm_num
    have h13 : (1 : ℝ) - 1 / 3 = 2 / 3 := by ring
    have h23 : (1 : ℝ) - 2 / 3 = 1 / 3 := by ring
    rw [hdiv1, hdiv2, h13, h23] at heq
    rw [hIoo (1 / 3) (by norm_num), hIoo (2 / 3) (by norm_num),
      parametricInfoModel_apply, parametricInfoModel_apply, h13, h23] at heq
    have hmul : ((2 / 3 : ℝ) ^ α - (1 / 3 : ℝ) ^ α) * (f 1 - (c - d)) = 0 := by linarith
    have hne : (2 / 3 : ℝ) ^ α - (1 / 3 : ℝ) ^ α ≠ 0 := by
      intro hz
      have hinj : (2 / 3 : ℝ) = 1 / 3 :=
        (Real.rpow_left_inj (by norm_num) (by norm_num) hα0).mp (sub_eq_zero.mp hz)
      norm_num at hinj
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hne)
  refine ⟨c, d, fun x hx ↦ ?_⟩
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · simp [hf0]
  rcases hx.2.eq_or_lt with rfl | hx_lt
  · simp [hf1]
  rw [closedParametricInfoModel_of_mem_Ioo ⟨hx_pos, hx_lt⟩]
  exact hIoo x ⟨hx_pos, hx_lt⟩

/-- Characterization of degree-$\alpha$ solutions on $\overline{D}_2$ for $\alpha \ne 0, 1$. -/
theorem isClosedParametricInfoSolution_iff_exists_eq {α : ℝ} {f : ℝ → ℝ}
    (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    IsClosedParametricInfoSolution α f ↔
      ∃ c d : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = closedParametricInfoModel α c d x := by
  exact ⟨exists_eq_closedParametricInfoModel_of_isClosedParametricInfoSolution hα0 hα1,
    fun ⟨_, _, h⟩ ↦ isClosedParametricInfoSolution_of_eq_closedParametricInfoModel h⟩

end GeneralSolution

section UniquenessAndCounterexamples

private lemma parametricInfoModel_params_eq_of_eq_on_Ioo {α c₁ d₁ c₂ d₂ : ℝ}
    (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    (h : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      parametricInfoModel α c₁ d₁ x = parametricInfoModel α c₂ d₂ x) :
    c₁ = c₂ ∧ d₁ = d₂ := by
  have hdiff : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      (c₁ - c₂) * x ^ α + (d₁ - d₂) * (1 - x) ^ α - (d₁ - d₂) = 0 := by
    intro x hx
    have hfx := h x hx
    simp only [parametricInfoModel_apply] at hfx
    linarith
  have h13 := hdiff (1 / 3) (by norm_num)
  have h23 := hdiff (2 / 3) (by norm_num)
  have h12 := hdiff (1 / 2) (by norm_num)
  have h13' : (1 : ℝ) - 1 / 3 = 2 / 3 := by ring
  have h23' : (1 : ℝ) - 2 / 3 = 1 / 3 := by ring
  have h12' : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
  rw [h13'] at h13
  rw [h23'] at h23
  rw [h12'] at h12
  have hsub : ((c₁ - c₂) - (d₁ - d₂)) * ((1 / 3 : ℝ) ^ α - (2 / 3 : ℝ) ^ α) = 0 := by
    linarith
  have hpow_ne : (1 / 3 : ℝ) ^ α - (2 / 3 : ℝ) ^ α ≠ 0 := by
    intro hz
    have hinj : (1 / 3 : ℝ) = 2 / 3 :=
      (Real.rpow_left_inj (by norm_num) (by norm_num) hα0).mp (sub_eq_zero.mp hz)
    norm_num at hinj
  have hcd : c₁ - c₂ = d₁ - d₂ :=
    sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hpow_ne)
  rw [hcd] at h12
  have hd_mul : (d₁ - d₂) * (1 - 2 * (1 / 2 : ℝ) ^ α) = 0 := by linarith
  have hd_eq : d₁ = d₂ :=
    sub_eq_zero.mp ((mul_eq_zero.mp hd_mul).resolve_right (one_sub_two_mul_half_rpow_ne_zero hα1))
  have hc_eq : c₁ = c₂ := sub_eq_zero.mp (hcd.trans (sub_eq_zero.mpr hd_eq))
  exact ⟨hc_eq, hd_eq⟩

/-- Uniqueness of the first parameter $c$ in `parametricInfoModel α c d` on $(0, 1)$ when
$\alpha \ne 0, 1$. -/
theorem fst_eq_of_parametricInfoModel_eq_on_Ioo {α c₁ d₁ c₂ d₂ : ℝ}
    (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    (h : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      parametricInfoModel α c₁ d₁ x = parametricInfoModel α c₂ d₂ x) :
    c₁ = c₂ := by
  exact (parametricInfoModel_params_eq_of_eq_on_Ioo hα0 hα1 h).1

/-- Uniqueness of the second parameter $d$ in `parametricInfoModel α c d` on $(0, 1)$ when
$\alpha \ne 0, 1$. -/
theorem snd_eq_of_parametricInfoModel_eq_on_Ioo {α c₁ d₁ c₂ d₂ : ℝ}
    (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    (h : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      parametricInfoModel α c₁ d₁ x = parametricInfoModel α c₂ d₂ x) :
    d₁ = d₂ := by
  exact (parametricInfoModel_params_eq_of_eq_on_Ioo hα0 hα1 h).2

/-- At $\alpha = 0$, every multiplicative-to-additive function $g$ on $(0, 1)$ and constant $c$
yield a solution $x \mapsto g(1 - x) + c$ to the degree-$0$ fundamental equation on $D_2$. -/
theorem isParametricInfoSolution_zero_of_mul_add {g : ℝ → ℝ}
    (hg : ∀ ⦃u v : ℝ⦄, u ∈ Set.Ioo (0 : ℝ) 1 → v ∈ Set.Ioo (0 : ℝ) 1 → g (u * v) = g u + g v)
    (c : ℝ) :
    IsParametricInfoSolution 0 (fun x ↦ g (1 - x) + c) := by
  intro x y hxy
  have hx : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := by
    have := fst_mem_Ioo_of_mem_openTriangle hxy
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  have hy : 1 - y ∈ Set.Ioo (0 : ℝ) 1 := by
    have := snd_mem_Ioo_of_mem_openTriangle hxy
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  have h1x : 1 - y / (1 - x) ∈ Set.Ioo (0 : ℝ) 1 := by
    have := div_one_sub_fst_mem_Ioo_of_mem_openTriangle hxy
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  have h1y : 1 - x / (1 - y) ∈ Set.Ioo (0 : ℝ) 1 := by
    have := div_one_sub_snd_mem_Ioo_of_mem_openTriangle hxy
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  have hx_ne : 1 - x ≠ 0 := one_sub_fst_ne_zero_of_mem_openTriangle hxy
  have hy_ne : 1 - y ≠ 0 := one_sub_snd_ne_zero_of_mem_openTriangle hxy
  have hL : (1 - x) * (1 - y / (1 - x)) = 1 - x - y := by
    field_simp [hx_ne]
  have hR : (1 - y) * (1 - x / (1 - y)) = 1 - x - y := by
    field_simp [hy_ne]
    ring
  simp only [Real.rpow_zero, one_mul]
  have hmL := hg hx h1x
  have hmR := hg hy h1y
  rw [hL] at hmL
  rw [hR] at hmR
  linarith

/-- Sharpness counterexample at $\alpha = 0$: $x \mapsto \log(1 - x)$ solves the degree-$0$
fundamental equation on $D_2$. -/
theorem isParametricInfoSolution_zero_log_one_sub :
    IsParametricInfoSolution 0 (fun x ↦ Real.log (1 - x)) := by
  have h := isParametricInfoSolution_zero_of_mul_add
    (fun u v hu hv ↦ Real.log_mul hu.1.ne' hv.1.ne') 0
  simpa only [add_zero] using h

/-- Sharpness at $\alpha = 0$: $x \mapsto \log(1 - x)$ does not agree on $(0, 1)$ with any
`parametricInfoModel 0 c d`. -/
theorem not_exists_eq_parametricInfoModel_zero_log_one_sub :
    ¬ ∃ c d : ℝ, ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      Real.log (1 - x) = parametricInfoModel 0 c d x := by
  rintro ⟨c, d, h⟩
  have h1 := h (1 / 4) (by norm_num)
  have h2 := h (1 / 2) (by norm_num)
  simp only [parametricInfoModel_apply, Real.rpow_zero, mul_one, add_sub_cancel_right] at h1 h2
  have hlog : Real.log (1 / 2) < Real.log (3 / 4) := Real.log_lt_log (by norm_num) (by norm_num)
  norm_num at h1 h2
  linarith

private lemma parametricInfoLHS_one_binEntropy {x y : ℝ} (hxy : (x, y) ∈ openTriangle) :
    parametricInfoLHS 1 (fun t ↦ -t * Real.log t - (1 - t) * Real.log (1 - t)) x y =
      -x * Real.log x - y * Real.log y - (1 - x - y) * Real.log (1 - x - y) := by
  obtain ⟨hx, hy, hsum⟩ := mem_openTriangle_iff.mp hxy
  have hx1 := one_sub_fst_pos_of_mem_openTriangle hxy
  have hxy1 : 0 < 1 - x - y := by linarith
  have h1div : 1 - y / (1 - x) = (1 - x - y) / (1 - x) := by
    field_simp [hx1.ne']
  rw [parametricInfoLHS_apply, Real.rpow_one, h1div, Real.log_div hy.ne' hx1.ne',
    Real.log_div hxy1.ne' hx1.ne']
  field_simp [hx1.ne']
  ring

/-- Sharpness counterexample at $\alpha = 1$: the Shannon binary entropy function
$x \mapsto -x \log x - (1 - x) \log(1 - x)$ solves the degree-$1$ fundamental equation on $D_2$. -/
theorem isParametricInfoSolution_one_binEntropy :
    IsParametricInfoSolution 1 (fun x ↦ -x * Real.log x - (1 - x) * Real.log (1 - x)) := by
  rw [isParametricInfoSolution_iff_parametricInfoLHS_eq]
  intro x y hxy
  rw [parametricInfoLHS_one_binEntropy hxy,
    parametricInfoLHS_one_binEntropy (swap_mem_openTriangle_of_mem_openTriangle hxy)]
  have hcomm : 1 - y - x = 1 - x - y := by ring
  rw [hcomm]
  ring

/-- Sharpness at $\alpha = 1$: the Shannon binary entropy function does not agree on $(0, 1)$
with any `parametricInfoModel 1 c d`. -/
theorem not_exists_eq_parametricInfoModel_one_binEntropy :
    ¬ ∃ c d : ℝ, ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      -x * Real.log x - (1 - x) * Real.log (1 - x) = parametricInfoModel 1 c d x := by
  rintro ⟨c, d, h⟩
  have h1 := h (1 / 2) (by norm_num)
  have h2 := h (1 / 4) (by norm_num)
  simp only [parametricInfoModel_apply, Real.rpow_one] at h1 h2
  have hlin : (-(1 / 2 : ℝ) * Real.log (1 / 2) - (1 - 1 / 2) * Real.log (1 - 1 / 2)) =
      2 * (-(1 / 4 : ℝ) * Real.log (1 / 4) - (1 - 1 / 4) * Real.log (1 - 1 / 4)) := by
    linarith
  have h14 : Real.log (1 / 4 : ℝ) = 2 * Real.log (1 / 2) := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.log_pow]
    ring
  norm_num at hlin
  rw [h14] at hlin
  have h34_zero : Real.log (3 / 4 : ℝ) = 0 := by linarith
  have h34_neg : Real.log (3 / 4 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  linarith

end UniquenessAndCounterexamples

end PaperLib.InformationTheory

end
