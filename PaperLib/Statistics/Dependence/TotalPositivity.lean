module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Lattice
public import Mathlib.Topology.ContinuousMap.CompactlySupported

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Bivariate and Multivariate Total Positivity of Order Two ($\mathrm{TP}_2$ / $\mathrm{MTP}_2$)

Bivariate total positivity of order two ($\mathrm{TP}_2$, Karlin 1968), multivariate total
positivity of order two ($\mathrm{MTP}_2$) and pairwise $\mathrm{TP}_2$ on product lattices
(Karlin and Rinott 1980), the Karlin–Rinott equivalence between pairwise $\mathrm{TP}_2$ and
$\mathrm{MTP}_2$ for strictly positive functions, and a continuous compactly supported
probability-density counterexample on $\mathbb{R}^3$ showing that strict positivity cannot be
omitted.

Following the algebraic formulation of the ordered $2 \times 2$ minor inequality, the predicates
`IsTotallyPositiveTwo`, `IsMultivariateTP2`, and `IsPairwiseTP2` do not bundle pointwise
nonnegativity ($0 \le f$); nonnegativity is supplied as an explicit hypothesis wherever required.

## Main declarations

* Bivariate $\mathrm{TP}_2$: `ProbabilityTheory.IsTotallyPositiveTwo`,
  `ProbabilityTheory.isTotallyPositiveTwo_def`, `ProbabilityTheory.isTotallyPositiveTwo_iff`,
  `ProbabilityTheory.IsTotallyPositiveTwo.swap`, `ProbabilityTheory.isTotallyPositiveTwo_swap_iff`,
  `ProbabilityTheory.IsTotallyPositiveTwo.mul_const`,
  `ProbabilityTheory.IsTotallyPositiveTwo.const_mul`,
  `ProbabilityTheory.IsTotallyPositiveTwo.comp_monotone`,
  `ProbabilityTheory.isTotallyPositiveTwo_of_nonneg_prod`,
  `ProbabilityTheory.isTotallyPositiveTwo_exp_mul`.
* Multivariate $\mathrm{MTP}_2$ and pairwise $\mathrm{TP}_2$:
  `ProbabilityTheory.IsMultivariateTP2`, `ProbabilityTheory.isMultivariateTP2_def`,
  `ProbabilityTheory.isMultivariateTP2_iff`, `ProbabilityTheory.isMultivariateTP2_of_subsingleton`,
  `ProbabilityTheory.IsMultivariateTP2.comp_equiv`, `ProbabilityTheory.IsMultivariateTP2.mul`,
  `ProbabilityTheory.IsMultivariateTP2.comp_monotone`,
  `ProbabilityTheory.isMultivariateTP2_pi_prod`, `ProbabilityTheory.IsPairwiseTP2`,
  `ProbabilityTheory.isPairwiseTP2_def`, `ProbabilityTheory.isPairwiseTP2_iff`,
  `ProbabilityTheory.IsMultivariateTP2.isPairwiseTP2`,
  `ProbabilityTheory.IsPairwiseTP2.comp_equiv`, `ProbabilityTheory.IsPairwiseTP2.mul`,
  `ProbabilityTheory.IsPairwiseTP2.comp_monotone`.
* Karlin–Rinott equivalence and counterexample:
  `ProbabilityTheory.IsPairwiseTP2.isMultivariateTP2_of_pos`,
  `ProbabilityTheory.isMultivariateTP2_iff_isPairwiseTP2_of_pos`,
  `ProbabilityTheory.exists_isPairwiseTP2_and_not_isMultivariateTP2`.

## References

* Enrique de Amo, José Juan Quesada-Molina, Manuel Úbeda-Flores, *Total positivity and
  dependence of order statistics*, arXiv:2501.08939 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

open MeasureTheory Set
open scoped BigOperators

/-! ### 1. Bivariate Total Positivity of Order Two ($\mathrm{TP}_2$) -/

section BivariateTP2

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- A real-valued kernel $f : \alpha \times \beta \to \mathbb{R}$ on linearly ordered sets is
**totally positive of order two** ($\mathrm{TP}_2$) if every $2 \times 2$ minor with ordered
arguments is nonnegative: $f(x', y) f(x, y') \le f(x', y') f(x, y)$ whenever $x \le x'$ and
$y \le y'$.

Note: this predicate expresses only the $2 \times 2$ minor inequality and does not bundle pointwise
nonnegativity ($0 \le f$), which is supplied separately where needed. -/
@[expose] def IsTotallyPositiveTwo (f : α → β → ℝ) : Prop :=
  ∀ ⦃x x' : α⦄, x ≤ x' → ∀ ⦃y y' : β⦄, y ≤ y' → f x' y * f x y' ≤ f x' y' * f x y

/-- Definitional unfolding of `IsTotallyPositiveTwo`. -/
theorem isTotallyPositiveTwo_def (f : α → β → ℝ) :
    IsTotallyPositiveTwo f =
      ∀ ⦃x x' : α⦄, x ≤ x' → ∀ ⦃y y' : β⦄, y ≤ y' → f x' y * f x y' ≤ f x' y' * f x y := rfl

/-- Characterization of `IsTotallyPositiveTwo` via ordered $2 \times 2$ determinants. -/
theorem isTotallyPositiveTwo_iff {f : α → β → ℝ} :
    IsTotallyPositiveTwo f ↔
      ∀ ⦃x x' : α⦄, x ≤ x' → ∀ ⦃y y' : β⦄, y ≤ y' → f x' y * f x y' ≤ f x' y' * f x y := Iff.rfl

/-- Argument transposition preserves bivariate $\mathrm{TP}_2$. -/
theorem IsTotallyPositiveTwo.swap {f : α → β → ℝ} (hf : IsTotallyPositiveTwo f) :
    IsTotallyPositiveTwo (fun y x ↦ f x y) := by
  intro y y' hy x x' hx
  have h := hf hx hy
  linarith [mul_comm (f x' y) (f x y'), mul_comm (f x' y') (f x y)]

/-- Transposing the arguments of a kernel preserves and reflects $\mathrm{TP}_2$. -/
theorem isTotallyPositiveTwo_swap_iff (f : α → β → ℝ) :
    IsTotallyPositiveTwo (fun y x ↦ f x y) ↔ IsTotallyPositiveTwo f :=
  ⟨fun h ↦ h.swap, fun h ↦ h.swap⟩

/-- Multiplying a $\mathrm{TP}_2$ kernel on the right by a nonnegative scalar preserves
$\mathrm{TP}_2$. -/
theorem IsTotallyPositiveTwo.mul_const {f : α → β → ℝ} (hf : IsTotallyPositiveTwo f)
    {c : ℝ} (hc : 0 ≤ c) :
    IsTotallyPositiveTwo (fun x y ↦ f x y * c) := by
  intro x x' hx y y' hy
  have hmul : (f x' y * f x y') * (c * c) ≤ (f x' y' * f x y) * (c * c) :=
    mul_le_mul_of_nonneg_right (hf hx hy) (mul_nonneg hc hc)
  linarith [show (f x' y * c) * (f x y' * c) = (f x' y * f x y') * (c * c) by ring,
    show (f x' y' * c) * (f x y * c) = (f x' y' * f x y) * (c * c) by ring]

/-- Multiplying a $\mathrm{TP}_2$ kernel on the left by a nonnegative scalar preserves
$\mathrm{TP}_2$. -/
theorem IsTotallyPositiveTwo.const_mul {f : α → β → ℝ} (hf : IsTotallyPositiveTwo f)
    {c : ℝ} (hc : 0 ≤ c) :
    IsTotallyPositiveTwo (fun x y ↦ c * f x y) := by
  simpa only [mul_comm c] using hf.mul_const hc

/-- Precomposing the arguments of a $\mathrm{TP}_2$ kernel with monotone maps preserves
$\mathrm{TP}_2$. -/
theorem IsTotallyPositiveTwo.comp_monotone {α' β' : Type*} [LinearOrder α'] [LinearOrder β']
    {f : α → β → ℝ} (hf : IsTotallyPositiveTwo f) {g₁ : α' → α} {g₂ : β' → β}
    (hg₁ : Monotone g₁) (hg₂ : Monotone g₂) :
    IsTotallyPositiveTwo (fun x y ↦ f (g₁ x) (g₂ y)) :=
  fun _ _ hx _ _ hy ↦ hf (hg₁ hx) (hg₂ hy)

/-- Every rank-one product kernel $(x, y) \mapsto a(x) b(y)$ is $\mathrm{TP}_2$ (with equality
in every $2 \times 2$ minor). -/
theorem isTotallyPositiveTwo_of_nonneg_prod (a : α → ℝ) (b : β → ℝ) :
    IsTotallyPositiveTwo (fun x y ↦ a x * b y) :=
  fun _ _ _ _ _ _ ↦ le_of_eq (by ring)

/-- The canonical exponential kernel $(x, y) \mapsto \exp(x y)$ on $\mathbb{R} \times \mathbb{R}$
is $\mathrm{TP}_2$. -/
theorem isTotallyPositiveTwo_exp_mul :
    IsTotallyPositiveTwo (fun x y : ℝ ↦ Real.exp (x * y)) := by
  intro x x' hx y y' hy
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [sub_nonneg.mpr hx, sub_nonneg.mpr hy]

end BivariateTP2

/-! ### 2. Multivariate $\mathrm{MTP}_2$ and Pairwise $\mathrm{TP}_2$ -/

section MultivariateTP2

variable {ι α : Type*} [LinearOrder α]

/-- A real-valued function $f : \alpha^\iota \to \mathbb{R}$ on a product of linearly ordered sets
is **multivariate totally positive of order two** ($\mathrm{MTP}_2$) if
$f(x) f(y) \le f(x \sqcup y) f(x \sqcap y)$ for all $x, y \in \alpha^\iota$.

Note: this predicate expresses only the lattice supermultiplicative inequality and does not bundle
pointwise nonnegativity ($0 \le f$), which is supplied separately where needed. -/
@[expose] def IsMultivariateTP2 (f : (ι → α) → ℝ) : Prop :=
  ∀ x y : ι → α, f x * f y ≤ f (x ⊔ y) * f (x ⊓ y)

/-- Definitional unfolding of `IsMultivariateTP2`. -/
theorem isMultivariateTP2_def (f : (ι → α) → ℝ) :
    IsMultivariateTP2 f = ∀ x y : ι → α, f x * f y ≤ f (x ⊔ y) * f (x ⊓ y) := rfl

/-- Characterization of `IsMultivariateTP2` by the lattice supermultiplicative inequality. -/
theorem isMultivariateTP2_iff {f : (ι → α) → ℝ} :
    IsMultivariateTP2 f ↔ ∀ x y : ι → α, f x * f y ≤ f (x ⊔ y) * f (x ⊓ y) := Iff.rfl

/-- Every function on a product indexed by a `Subsingleton` type is automatically
$\mathrm{MTP}_2$. -/
theorem isMultivariateTP2_of_subsingleton [Subsingleton ι] (f : (ι → α) → ℝ) :
    IsMultivariateTP2 f := by
  intro x y
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · have hxy : x = y := funext fun i ↦ (IsEmpty.false i).elim
    subst hxy; simp
  · rcases le_total (x i₀) (y i₀) with h | h
    · have hxy : x ≤ y := fun i ↦ Subsingleton.elim i i₀ ▸ h
      rw [sup_eq_right.mpr hxy, inf_eq_left.mpr hxy, mul_comm]
    · have hyx : y ≤ x := fun i ↦ Subsingleton.elim i i₀ ▸ h
      rw [sup_eq_left.mpr hyx, inf_eq_right.mpr hyx]

/-- Reindexing coordinates along an equivalence preserves $\mathrm{MTP}_2$. -/
theorem IsMultivariateTP2.comp_equiv {ι' : Type*} (e : ι' ≃ ι)
    {f : (ι → α) → ℝ} (hf : IsMultivariateTP2 f) :
    IsMultivariateTP2 (fun x : ι' → α ↦ f (x ∘ e.symm)) := by
  intro x y
  dsimp only
  have hsup : (x ⊔ y) ∘ e.symm = (x ∘ e.symm) ⊔ (y ∘ e.symm) := rfl
  have hinf : (x ⊓ y) ∘ e.symm = (x ∘ e.symm) ⊓ (y ∘ e.symm) := rfl
  rw [hsup, hinf]
  exact hf (x ∘ e.symm) (y ∘ e.symm)

/-- The pointwise product of two nonnegative $\mathrm{MTP}_2$ functions is $\mathrm{MTP}_2$. -/
theorem IsMultivariateTP2.mul {f g : (ι → α) → ℝ}
    (hf : IsMultivariateTP2 f) (hg : IsMultivariateTP2 g)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x) :
    IsMultivariateTP2 (fun x ↦ f x * g x) := by
  intro x y
  calc (f x * g x) * (f y * g y)
      = (f x * f y) * (g x * g y) := by ring
    _ ≤ (f (x ⊔ y) * f (x ⊓ y)) * (g (x ⊔ y) * g (x ⊓ y)) :=
      mul_le_mul (hf x y) (hg x y) (mul_nonneg (hg₀ x) (hg₀ y)) (mul_nonneg (hf₀ _) (hf₀ _))
    _ = (f (x ⊔ y) * g (x ⊔ y)) * (f (x ⊓ y) * g (x ⊓ y)) := by ring

/-- Precomposing every coordinate with a monotone map preserves $\mathrm{MTP}_2$. -/
theorem IsMultivariateTP2.comp_monotone {β : Type*} [LinearOrder β] {g : β → α}
    (hg : Monotone g) {f : (ι → α) → ℝ} (hf : IsMultivariateTP2 f) :
    IsMultivariateTP2 (fun x : ι → β ↦ f (g ∘ x)) := by
  intro x y
  dsimp only
  have hsup : g ∘ (x ⊔ y) = (g ∘ x) ⊔ (g ∘ y) := funext fun i ↦ hg.map_sup (x i) (y i)
  have hinf : g ∘ (x ⊓ y) = (g ∘ x) ⊓ (g ∘ y) := funext fun i ↦ hg.map_inf (x i) (y i)
  rw [hsup, hinf]
  exact hf (g ∘ x) (g ∘ y)

/-- Every separable product $x \mapsto \prod_{i \in \iota} g_i(x_i)$ is $\mathrm{MTP}_2$. -/
theorem isMultivariateTP2_pi_prod [Fintype ι] (g : ι → α → ℝ) :
    IsMultivariateTP2 (fun x : ι → α ↦ ∏ i, g i (x i)) := by
  intro x y
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine le_of_eq (Finset.prod_congr rfl fun i _ ↦ ?_)
  rcases le_total (x i) (y i) with h | h
  · simp [sup_eq_right.mpr h, inf_eq_left.mpr h, mul_comm]
  · simp [sup_eq_left.mpr h, inf_eq_right.mpr h]

/-- A function $f : \alpha^\iota \to \mathbb{R}$ is **pairwise $\mathrm{TP}_2$** if every
two-coordinate section obtained by fixing the remaining $\iota \setminus \{i, j\}$ coordinates is
bivariate $\mathrm{TP}_2$.

Note: like `IsTotallyPositiveTwo` and `IsMultivariateTP2`, this predicate expresses only the
$2 \times 2$ minor inequality and does not bundle pointwise nonnegativity ($0 \le f$). -/
@[expose] def IsPairwiseTP2 [DecidableEq ι] (f : (ι → α) → ℝ) : Prop :=
  ∀ (i j : ι), i ≠ j → ∀ (z : ι → α) ⦃u u' v v' : α⦄, u ≤ u' → v ≤ v' →
    f (Function.update (Function.update z i u') j v) *
      f (Function.update (Function.update z i u) j v') ≤
    f (Function.update (Function.update z i u) j v) *
      f (Function.update (Function.update z i u') j v')

/-- Definitional unfolding of `IsPairwiseTP2`. -/
theorem isPairwiseTP2_def [DecidableEq ι] (f : (ι → α) → ℝ) :
    IsPairwiseTP2 f =
      ∀ (i j : ι), i ≠ j → ∀ (z : ι → α) ⦃u u' v v' : α⦄, u ≤ u' → v ≤ v' →
        f (Function.update (Function.update z i u') j v) *
          f (Function.update (Function.update z i u) j v') ≤
        f (Function.update (Function.update z i u) j v) *
          f (Function.update (Function.update z i u') j v') := rfl

/-- Characterization of `IsPairwiseTP2` via two-coordinate updates. -/
theorem isPairwiseTP2_iff [DecidableEq ι] {f : (ι → α) → ℝ} :
    IsPairwiseTP2 f ↔
      ∀ (i j : ι), i ≠ j → ∀ (z : ι → α) ⦃u u' v v' : α⦄, u ≤ u' → v ≤ v' →
        f (Function.update (Function.update z i u') j v) *
          f (Function.update (Function.update z i u) j v') ≤
        f (Function.update (Function.update z i u) j v) *
          f (Function.update (Function.update z i u') j v') := Iff.rfl

/-- Every $\mathrm{MTP}_2$ function is pairwise $\mathrm{TP}_2$. -/
theorem IsMultivariateTP2.isPairwiseTP2 [DecidableEq ι] {f : (ι → α) → ℝ}
    (hf : IsMultivariateTP2 f) : IsPairwiseTP2 f := by
  intro i j hij z u u' v v' hu hv
  set x := Function.update (Function.update z i u') j v
  set y := Function.update (Function.update z i u) j v'
  have hsup : x ⊔ y = Function.update (Function.update z i u') j v' := by
    ext k
    by_cases hkj : k = j
    · subst hkj; simp [x, y, sup_eq_right.mpr hv]
    · by_cases hki : k = i
      · subst hki; simp [x, y, hij, sup_eq_left.mpr hu]
      · simp [x, y, hkj, hki]
  have hinf : x ⊓ y = Function.update (Function.update z i u) j v := by
    ext k
    by_cases hkj : k = j
    · subst hkj; simp [x, y, inf_eq_left.mpr hv]
    · by_cases hki : k = i
      · subst hki; simp [x, y, hij, inf_eq_right.mpr hu]
      · simp [x, y, hkj, hki]
  have hxy := hf x y
  rw [hsup, hinf, mul_comm (f (Function.update (Function.update z i u') j v'))] at hxy
  exact hxy

/-- Reindexing coordinates along an equivalence preserves pairwise $\mathrm{TP}_2$. -/
theorem IsPairwiseTP2.comp_equiv [DecidableEq ι] {ι' : Type*} [DecidableEq ι'] (e : ι' ≃ ι)
    {f : (ι → α) → ℝ} (hf : IsPairwiseTP2 f) :
    IsPairwiseTP2 (fun x : ι' → α ↦ f (x ∘ e.symm)) := by
  intro i' j' hij' z u u' v v' hu hv
  have hupd (a b : α) :
      (Function.update (Function.update z i' a) j' b) ∘ e.symm =
        Function.update (Function.update (z ∘ e.symm) (e i') a) (e j') b := by
    ext k
    simp only [Function.comp_apply, Function.update_apply, e.symm_apply_eq]
  simpa only [hupd] using hf (e i') (e j') (e.injective.ne hij') (z ∘ e.symm) hu hv

/-- The pointwise product of two nonnegative pairwise $\mathrm{TP}_2$ functions is
pairwise $\mathrm{TP}_2$. -/
theorem IsPairwiseTP2.mul [DecidableEq ι] {f g : (ι → α) → ℝ}
    (hf : IsPairwiseTP2 f) (hg : IsPairwiseTP2 g)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x) :
    IsPairwiseTP2 (fun x ↦ f x * g x) := by
  intro i j hij z u u' v v' hu hv
  calc (f (Function.update (Function.update z i u') j v) *
        g (Function.update (Function.update z i u') j v)) *
        (f (Function.update (Function.update z i u) j v') *
        g (Function.update (Function.update z i u) j v'))
      = (f (Function.update (Function.update z i u') j v) *
          f (Function.update (Function.update z i u) j v')) *
        (g (Function.update (Function.update z i u') j v) *
          g (Function.update (Function.update z i u) j v')) := by ring
    _ ≤ (f (Function.update (Function.update z i u) j v) *
          f (Function.update (Function.update z i u') j v')) *
        (g (Function.update (Function.update z i u) j v) *
          g (Function.update (Function.update z i u') j v')) :=
      mul_le_mul (hf i j hij z hu hv) (hg i j hij z hu hv)
        (mul_nonneg (hg₀ _) (hg₀ _)) (mul_nonneg (hf₀ _) (hf₀ _))
    _ = (f (Function.update (Function.update z i u) j v) *
          g (Function.update (Function.update z i u) j v)) *
        (f (Function.update (Function.update z i u') j v') *
          g (Function.update (Function.update z i u') j v')) := by ring

/-- Precomposing every coordinate with a monotone map preserves pairwise $\mathrm{TP}_2$. -/
theorem IsPairwiseTP2.comp_monotone [DecidableEq ι] {β : Type*} [LinearOrder β] {g : β → α}
    (hg : Monotone g) {f : (ι → α) → ℝ} (hf : IsPairwiseTP2 f) :
    IsPairwiseTP2 (fun x : ι → β ↦ f (g ∘ x)) := by
  intro i j hij z u u' v v' hu hv
  have hupd (a b : β) :
      g ∘ Function.update (Function.update z i a) j b =
        Function.update (Function.update (g ∘ z) i (g a)) j (g b) := by
    ext k
    simp only [Function.comp_apply, Function.update_apply]
    split_ifs <;> rfl
  simpa only [hupd] using hf i j hij (g ∘ z) (hg hu) (hg hv)

end MultivariateTP2

/-! ### 3. Karlin–Rinott Equivalence for Strictly Positive Functions & Counterexample -/

section KarlinRinottEquivalence

/-- **Karlin–Rinott theorem (1980)**: every strictly positive pairwise $\mathrm{TP}_2$ function
$f : \alpha^d \to (0, \infty)$ is $\mathrm{MTP}_2$. -/
theorem IsPairwiseTP2.isMultivariateTP2_of_pos :
    ∀ {d : ℕ} {α : Type*} [LinearOrder α] {f : (Fin d → α) → ℝ},
      IsPairwiseTP2 f → (∀ x, 0 < f x) → IsMultivariateTP2 f
  | 0, _, _, f, _, _ => isMultivariateTP2_of_subsingleton f
  | d + 1, α, _, f, hf, hpos => by
    have hf_tail (a : α) : IsPairwiseTP2 (fun u : Fin d → α ↦ f (Fin.cons a u)) := by
      intro i j hij z u u' v v' hu hv
      have hupd (p q : α) :
          (Fin.cons a (Function.update (Function.update z i p) j q) : Fin (d + 1) → α) =
            Function.update (Function.update (Fin.cons a z : Fin (d + 1) → α) i.succ p)
              j.succ q := by
        ext k; refine Fin.cases ?_ ?_ k
        · simp [(Fin.succ_ne_zero j).symm, (Fin.succ_ne_zero i).symm]
        · intro r; simp [Function.update_apply]
      simpa only [hupd] using hf i.succ j.succ ((Fin.succ_injective _).ne hij)
        (Fin.cons a z) hu hv
    intro x y
    suffices h_ordered : ∀ u v : Fin (d + 1) → α, v 0 ≤ u 0 →
        f u * f v ≤ f (u ⊔ v) * f (u ⊓ v) by
      rcases le_total (y 0) (x 0) with hyx | hxy
      · exact h_ordered x y hyx
      · simpa only [mul_comm (f x), sup_comm, inf_comm] using h_ordered y x hxy
    intro u v huv0
    set x₀ := u 0
    set y₀ := v 0
    set x' := Fin.tail u
    set y' := Fin.tail v
    have hu_eq : u = Fin.cons x₀ x' := (Fin.cons_self_tail u).symm
    have hv_eq : v = Fin.cons y₀ y' := (Fin.cons_self_tail v).symm
    have hsup_eq : u ⊔ v = Fin.cons x₀ (x' ⊔ y') := by
      ext k; refine Fin.cases ?_ ?_ k
      · simp [x₀, y₀, sup_eq_left.mpr huv0]
      · intro i; simp [x', y', Fin.tail]
    have hinf_eq : u ⊓ v = Fin.cons y₀ (x' ⊓ y') := by
      ext k; refine Fin.cases ?_ ?_ k
      · simp [x₀, y₀, inf_eq_right.mpr huv0]
      · intro i; simp [x', y', Fin.tail]
    rw [hsup_eq, hinf_eq, hu_eq, hv_eq]
    let r : (Fin d → α) → ℝ := fun w ↦ f (Fin.cons x₀ w) / f (Fin.cons y₀ w)
    have hr_mono : Monotone r := by
      intro a b hab
      let w : ℕ → Fin d → α := fun m i ↦ if i.val < m then b i else a i
      have hw0 : w 0 = a := funext fun i ↦ by simp [w]
      have hwd : w d = b := funext fun i ↦ by simp [w, i.isLt]
      rw [← hw0, ← hwd]
      suffices h_ind : ∀ m : ℕ, m ≤ d → r (w 0) ≤ r (w m) from h_ind d le_rfl
      intro m
      induction m with
      | zero => intro _; exact le_rfl
      | succ m ihm =>
        intro hm
        refine (ihm (Nat.le_of_succ_le hm)).trans ?_
        let k : Fin d := ⟨m, hm⟩
        have hk_val : k.val = m := rfl
        have hw_succ : w (m + 1) = Function.update (w m) k (b k) := by
          ext i; simp only [w, Function.update_apply]
          by_cases hik : i = k
          · subst hik; simp [hk_val]
          · by_cases h1 : i.val < m
            · have h2 : i.val < m + 1 := Nat.lt_succ_of_lt h1
              simp [hik, h1, h2]
            · have hne : i.val ≠ m := fun h ↦ hik (Fin.ext h)
              have h2 : ¬ i.val < m + 1 := by omega
              simp [hik, h1, h2]
        have h_pair := hf 0 k.succ (Fin.succ_ne_zero k).symm (Fin.cons y₀ (w m)) huv0 (hab k)
        have hupd1 : Function.update (Function.update (Fin.cons y₀ (w m)) 0 x₀) k.succ (b k) =
            (Fin.cons x₀ (w (m + 1)) : Fin (d + 1) → α) := by
          rw [hw_succ]; ext i; refine Fin.cases ?_ ?_ i
          · simp [(Fin.succ_ne_zero k).symm]
          · intro j; simp [Function.update_apply]
        have hupd2 : Function.update (Function.update (Fin.cons y₀ (w m)) 0 y₀) k.succ (b k) =
            (Fin.cons y₀ (w (m + 1)) : Fin (d + 1) → α) := by
          rw [hw_succ]; ext i; refine Fin.cases ?_ ?_ i
          · simp [(Fin.succ_ne_zero k).symm]
          · intro j; simp [Function.update_apply]
        have hupd3 : Function.update (Function.update (Fin.cons y₀ (w m)) 0 y₀) k.succ (a k) =
            (Fin.cons y₀ (w m) : Fin (d + 1) → α) := by
          ext i; refine Fin.cases ?_ ?_ i
          · simp [(Fin.succ_ne_zero k).symm]
          · intro j
            simp only [Fin.cons_succ, Function.update_apply, Fin.succ_inj, Fin.succ_ne_zero,
              ↓reduceIte]
            split_ifs with hjk
            · subst hjk; simp [w, hk_val]
            · rfl
        have hupd4 : Function.update (Function.update (Fin.cons y₀ (w m)) 0 x₀) k.succ (a k) =
            (Fin.cons x₀ (w m) : Fin (d + 1) → α) := by
          ext i; refine Fin.cases ?_ ?_ i
          · simp [(Fin.succ_ne_zero k).symm]
          · intro j
            simp only [Fin.cons_succ, Function.update_apply, Fin.succ_inj, Fin.succ_ne_zero,
              ↓reduceIte]
            split_ifs with hjk
            · subst hjk; simp [w, hk_val]
            · rfl
        rw [hupd1, hupd2, hupd3, hupd4] at h_pair
        dsimp [r]; rw [div_le_div_iff₀ (hpos _) (hpos _)]
        linarith [mul_comm (f (Fin.cons x₀ (w (m + 1)))) (f (Fin.cons y₀ (w m)))]
    have h_ih : IsMultivariateTP2 (fun w : Fin d → α ↦ f (Fin.cons y₀ w)) :=
      IsPairwiseTP2.isMultivariateTP2_of_pos (hf_tail y₀) (fun w ↦ hpos _)
    have h_lo := h_ih x' y'
    have h_ratio : r x' ≤ r (x' ⊔ y') := hr_mono le_sup_left
    have hr_pos : 0 < r x' := div_pos (hpos _) (hpos _)
    have h_prod : r x' * (f (Fin.cons y₀ x') * f (Fin.cons y₀ y')) ≤
        r (x' ⊔ y') * (f (Fin.cons y₀ (x' ⊔ y')) * f (Fin.cons y₀ (x' ⊓ y'))) :=
      mul_le_mul h_ratio h_lo (mul_nonneg (hpos _).le (hpos _).le) (hr_pos.trans_le h_ratio).le
    have h_cancel (w : Fin d → α) : r w * f (Fin.cons y₀ w) = f (Fin.cons x₀ w) :=
      div_mul_cancel₀ _ (hpos _).ne'
    calc f (Fin.cons x₀ x') * f (Fin.cons y₀ y')
        = r x' * (f (Fin.cons y₀ x') * f (Fin.cons y₀ y')) := by rw [← mul_assoc, h_cancel x']
      _ ≤ r (x' ⊔ y') * (f (Fin.cons y₀ (x' ⊔ y')) * f (Fin.cons y₀ (x' ⊓ y'))) := h_prod
      _ = f (Fin.cons x₀ (x' ⊔ y')) * f (Fin.cons y₀ (x' ⊓ y')) := by
          rw [← mul_assoc, h_cancel (x' ⊔ y')]

/-- For strictly positive functions on $\alpha^d$, $\mathrm{MTP}_2$ and pairwise $\mathrm{TP}_2$
coincide. -/
theorem isMultivariateTP2_iff_isPairwiseTP2_of_pos {d : ℕ} {α : Type*} [LinearOrder α]
    {f : (Fin d → α) → ℝ} (hpos : ∀ x, 0 < f x) :
    IsMultivariateTP2 f ↔ IsPairwiseTP2 f :=
  ⟨fun h ↦ h.isPairwiseTP2, fun h ↦ h.isMultivariateTP2_of_pos hpos⟩

private noncomputable def unitQuadraticBump (t : ℝ) : ℝ :=
  max 0 ((9 / 4 : ℝ) * (1 - 9 * t ^ 2))

private lemma unitQuadraticBump_nonneg (t : ℝ) : 0 ≤ unitQuadraticBump t := le_max_left _ _

private lemma continuous_unitQuadraticBump : Continuous unitQuadraticBump :=
  continuous_const.max
    (continuous_const.mul (continuous_const.sub (continuous_const.mul (continuous_pow 2))))

private lemma unitQuadraticBump_eq_zero_of_abs_ge {t : ℝ} (ht : 1 / 3 ≤ |t|) :
    unitQuadraticBump t = 0 := by
  dsimp [unitQuadraticBump]; rw [max_eq_left_iff]
  have hsq : (1 / 3 : ℝ) ^ 2 ≤ |t| ^ 2 := by gcongr
  rw [sq_abs] at hsq; nlinarith

private lemma unitQuadraticBump_eq_zero_of_le {t : ℝ} (ht : t ≤ -1 / 3) :
    unitQuadraticBump t = 0 :=
  unitQuadraticBump_eq_zero_of_abs_ge (by rw [abs_of_nonpos (by linarith)]; linarith)

private lemma unitQuadraticBump_eq_zero_of_ge {t : ℝ} (ht : 1 / 3 ≤ t) :
    unitQuadraticBump t = 0 :=
  unitQuadraticBump_eq_zero_of_abs_ge (by rw [abs_of_nonneg (by linarith)]; linarith)

private lemma unitQuadraticBump_zero : unitQuadraticBump 0 = 9 / 4 := by
  dsimp [unitQuadraticBump]; norm_num

private lemma integral_unitQuadraticBump : ∫ t : ℝ, unitQuadraticBump t ∂volume = 1 := by
  have hsupp : ∀ t ∉ Ioc (-1 / 3 : ℝ) (1 / 3), unitQuadraticBump t = 0 := by
    intro t ht; rw [mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with hle | hgt
    · exact unitQuadraticBump_eq_zero_of_le hle
    · exact unitQuadraticBump_eq_zero_of_ge hgt.le
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 / 3 : ℝ) ≤ 1 / 3)]
  have hcongr : EqOn unitQuadraticBump (fun t : ℝ ↦ (9 / 4 : ℝ) * (1 - 9 * t ^ 2))
      (uIcc (-1 / 3 : ℝ) (1 / 3)) := by
    intro t ht
    rw [uIcc_of_le (by norm_num : (-1 / 3 : ℝ) ≤ 1 / 3), mem_Icc] at ht
    dsimp [unitQuadraticBump]; rw [max_eq_right]; nlinarith [ht.1, ht.2]
  have hint_sq : IntervalIntegrable (fun t : ℝ ↦ t ^ 2) volume (-1 / 3) (1 / 3) :=
    (continuous_pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const (hint_sq.const_mul 9),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
  norm_num

private noncomputable def karlinRinottCounterexample (x : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (unitQuadraticBump (x 0 - 1) * unitQuadraticBump (x 1) * unitQuadraticBump (x 2)) +
  (1 / 2 : ℝ) *
    (unitQuadraticBump (x 0) * unitQuadraticBump (x 1 - 1) * unitQuadraticBump (x 2 - 1))

/-- **Necessity of strict positivity in the Karlin–Rinott theorem**: there exists a nonnegative,
continuous, compactly supported probability density on $\mathbb{R}^3$ (supported near $(1, 0, 0)$
and $(0, 1, 1)$) that is pairwise $\mathrm{TP}_2$ yet fails to be $\mathrm{MTP}_2$. -/
theorem exists_isPairwiseTP2_and_not_isMultivariateTP2 :
    ∃ f : (Fin 3 → ℝ) → ℝ,
      (∀ x, 0 ≤ f x) ∧ Continuous f ∧ HasCompactSupport f ∧
        (∫ x, f x ∂volume = 1) ∧ IsPairwiseTP2 f ∧ ¬ IsMultivariateTP2 f := by
  refine ⟨karlinRinottCounterexample, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    unfold karlinRinottCounterexample
    exact add_nonneg
      (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (unitQuadraticBump_nonneg _)
        (unitQuadraticBump_nonneg _)) (unitQuadraticBump_nonneg _)))
      (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (unitQuadraticBump_nonneg _)
        (unitQuadraticBump_nonneg _)) (unitQuadraticBump_nonneg _)))
  · unfold karlinRinottCounterexample
    have hc (c : ℝ) (i : Fin 3) : Continuous fun x : Fin 3 → ℝ ↦ unitQuadraticBump (x i - c) :=
      continuous_unitQuadraticBump.comp ((continuous_apply i).sub continuous_const)
    have hc₀ (i : Fin 3) : Continuous fun x : Fin 3 → ℝ ↦ unitQuadraticBump (x i) :=
      continuous_unitQuadraticBump.comp (continuous_apply i)
    exact (continuous_const.mul (((hc 1 0).mul (hc₀ 1)).mul (hc₀ 2))).add
      (continuous_const.mul (((hc₀ 0).mul (hc 1 1)).mul (hc 1 2)))
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ_pi fun _ : Fin 3 ↦ isCompact_Icc (a := (-1 / 3 : ℝ)) (b := 4 / 3)) ?_
    intro x hx; rw [Function.mem_support] at hx; simp only [mem_univ_pi, mem_Icc]; intro i
    by_contra hnot; rw [not_and_or, not_le, not_le] at hnot
    apply hx; unfold karlinRinottCounterexample
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hnot <;>
      rcases hnot with hlt | hgt
    · have ha : unitQuadraticBump (x 0 - 1) = 0 := unitQuadraticBump_eq_zero_of_le (by linarith)
      have hb : unitQuadraticBump (x 0) = 0 := unitQuadraticBump_eq_zero_of_le (by linarith)
      rw [ha, hb]; ring
    · have ha : unitQuadraticBump (x 0 - 1) = 0 := unitQuadraticBump_eq_zero_of_ge (by linarith)
      have hb : unitQuadraticBump (x 0) = 0 := unitQuadraticBump_eq_zero_of_ge (by linarith)
      rw [ha, hb]; ring
    · have ha : unitQuadraticBump (x 1) = 0 := unitQuadraticBump_eq_zero_of_le (by linarith)
      have hb : unitQuadraticBump (x 1 - 1) = 0 := unitQuadraticBump_eq_zero_of_le (by linarith)
      rw [ha, hb]; ring
    · have ha : unitQuadraticBump (x 1) = 0 := unitQuadraticBump_eq_zero_of_ge (by linarith)
      have hb : unitQuadraticBump (x 1 - 1) = 0 := unitQuadraticBump_eq_zero_of_ge (by linarith)
      rw [ha, hb]; ring
    · have ha : unitQuadraticBump (x 2) = 0 := unitQuadraticBump_eq_zero_of_le (by linarith)
      have hb : unitQuadraticBump (x 2 - 1) = 0 := unitQuadraticBump_eq_zero_of_le (by linarith)
      rw [ha, hb]; ring
    · have ha : unitQuadraticBump (x 2) = 0 := unitQuadraticBump_eq_zero_of_ge (by linarith)
      have hb : unitQuadraticBump (x 2 - 1) = 0 := unitQuadraticBump_eq_zero_of_ge (by linarith)
      rw [ha, hb]; ring
  · have hint_bump : Integrable unitQuadraticBump volume :=
      continuous_unitQuadraticBump.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact
          (isCompact_Icc (a := (-1 / 3 : ℝ)) (b := 1 / 3)) fun t ht ↦ by
            rw [Function.mem_support] at ht
            by_contra hnot; rw [mem_Icc, not_and_or, not_le, not_le] at hnot
            apply ht
            rcases hnot with hlt | hgt
            · exact unitQuadraticBump_eq_zero_of_le hlt.le
            · exact unitQuadraticBump_eq_zero_of_ge hgt.le)
    have hint_shift : Integrable (fun t : ℝ ↦ unitQuadraticBump (t - 1)) volume :=
      (continuous_unitQuadraticBump.comp (continuous_sub_right 1)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact
          (isCompact_Icc (a := (2 / 3 : ℝ)) (b := 4 / 3)) fun t ht ↦ by
            rw [Function.mem_support] at ht
            by_contra hnot; rw [mem_Icc, not_and_or, not_le, not_le] at hnot
            apply ht
            rcases hnot with hlt | hgt
            · exact unitQuadraticBump_eq_zero_of_le (by linarith)
            · exact unitQuadraticBump_eq_zero_of_ge (by linarith))
    let gA : Fin 3 → ℝ → ℝ :=
      ![fun t ↦ unitQuadraticBump (t - 1), unitQuadraticBump, unitQuadraticBump]
    let gB : Fin 3 → ℝ → ℝ :=
      ![unitQuadraticBump, fun t ↦ unitQuadraticBump (t - 1), fun t ↦ unitQuadraticBump (t - 1)]
    have hgA_int : ∀ i, Integrable (gA i) volume := fun i ↦ by fin_cases i <;> assumption
    have hgB_int : ∀ i, Integrable (gB i) volume := fun i ↦ by fin_cases i <;> assumption
    have heqA (x : Fin 3 → ℝ) :
        unitQuadraticBump (x 0 - 1) * unitQuadraticBump (x 1) * unitQuadraticBump (x 2) =
          ∏ i, gA i (x i) := by
      simp [gA, Fin.prod_univ_three, mul_assoc]
    have heqB (x : Fin 3 → ℝ) :
        unitQuadraticBump (x 0) * unitQuadraticBump (x 1 - 1) * unitQuadraticBump (x 2 - 1) =
          ∏ i, gB i (x i) := by
      simp [gB, Fin.prod_univ_three, mul_assoc]
    have hprodA : Integrable (fun x : Fin 3 → ℝ ↦ ∏ i, gA i (x i)) volume :=
      Integrable.fintype_prod (μ := fun _ : Fin 3 ↦ (volume : Measure ℝ)) hgA_int
    have hprodB : Integrable (fun x : Fin 3 → ℝ ↦ ∏ i, gB i (x i)) volume :=
      Integrable.fintype_prod (μ := fun _ : Fin 3 ↦ (volume : Measure ℝ)) hgB_int
    have hint_bump_shift : ∫ t : ℝ, unitQuadraticBump (t - 1) ∂volume = 1 := by
      have hsupp : ∀ t ∉ Ioc (2 / 3 : ℝ) (4 / 3), unitQuadraticBump (t - 1) = 0 := by
        intro t ht; rw [mem_Ioc, not_and_or, not_lt, not_le] at ht
        rcases ht with hle | hgt
        · exact unitQuadraticBump_eq_zero_of_le (by linarith)
        · exact unitQuadraticBump_eq_zero_of_ge (by linarith)
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
        ← intervalIntegral.integral_of_le (by norm_num : (2 / 3 : ℝ) ≤ 4 / 3)]
      have hcongr : EqOn (fun t : ℝ ↦ unitQuadraticBump (t - 1))
          (fun t : ℝ ↦ (9 / 4 : ℝ) * (1 - 9 * (t - 1) ^ 2))
          (uIcc (2 / 3 : ℝ) (4 / 3)) := by
        intro t ht
        rw [uIcc_of_le (by norm_num : (2 / 3 : ℝ) ≤ 4 / 3), mem_Icc] at ht
        dsimp [unitQuadraticBump]; rw [max_eq_right]; nlinarith [ht.1, ht.2]
      have hint_poly : IntervalIntegrable (fun t : ℝ ↦ (9 / 4 : ℝ) * (1 - 9 * (t - 1) ^ 2))
          volume (2 / 3) (4 / 3) :=
        ((continuous_const.sub (continuous_const.mul
          ((continuous_sub_right 1).pow 2))).const_mul _).intervalIntegrable _ _
      rw [intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ by
            convert ((hasDerivAt_id t).sub_const 1 |>.pow 3 |>.const_mul (-27 / 4 : ℝ) |>.add
              ((hasDerivAt_id t).const_mul (9 / 4 : ℝ))) using 1
            dsimp only [id]; ring) hint_poly]
      norm_num
    unfold karlinRinottCounterexample
    simp_rw [heqA, heqB]
    rw [integral_add (hprodA.const_mul _) (hprodB.const_mul _),
      integral_const_mul, integral_const_mul,
      integral_fintype_prod_volume_eq_prod gA, integral_fintype_prod_volume_eq_prod gB]
    simp [gA, gB, Fin.prod_univ_three, hint_bump_shift, integral_unitQuadraticBump]
    norm_num
  · intro i j hij z u u' v v' hu hv
    set prodA : (Fin 3 → ℝ) → ℝ := fun x ↦
      (1 / 2 : ℝ) *
        (unitQuadraticBump (x 0 - 1) * unitQuadraticBump (x 1) * unitQuadraticBump (x 2))
    set prodB : (Fin 3 → ℝ) → ℝ := fun x ↦
      (1 / 2 : ℝ) *
        (unitQuadraticBump (x 0) * unitQuadraticBump (x 1 - 1) * unitQuadraticBump (x 2 - 1))
    have hprod_pw (g : Fin 3 → ℝ → ℝ) :
        IsPairwiseTP2 (fun x : Fin 3 → ℝ ↦ (1 / 2 : ℝ) * ∏ k, g k (x k)) := by
      refine IsMultivariateTP2.isPairwiseTP2 fun x y ↦ ?_
      have hmtp := isMultivariateTP2_pi_prod g x y
      nlinarith
    have hA_pw : IsPairwiseTP2 prodA := by
      convert hprod_pw ![fun t ↦ unitQuadraticBump (t - 1), unitQuadraticBump, unitQuadraticBump]
        using 2 with x
      simp [prodA, Fin.prod_univ_three, mul_assoc]
    have hB_pw : IsPairwiseTP2 prodB := by
      convert hprod_pw ![unitQuadraticBump, fun t ↦ unitQuadraticBump (t - 1),
        fun t ↦ unitQuadraticBump (t - 1)] using 2 with x
      simp [prodB, Fin.prod_univ_three, mul_assoc]
    have h_either (k : Fin 3) (hki : k ≠ i) (hkj : k ≠ j) :
        (∀ a b : ℝ, prodA (Function.update (Function.update z i a) j b) = 0) ∨
        (∀ a b : ℝ, prodB (Function.update (Function.update z i a) j b) = 0) := by
      have hcoord (a b : ℝ) : Function.update (Function.update z i a) j b k = z k := by
        simp [hkj, hki]
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hcoord
      · by_cases hz0 : z 0 ≤ 2 / 3
        · left; intro a b; dsimp [prodA]; simp only [hcoord]
          have h0 : unitQuadraticBump (z 0 - 1) = 0 := unitQuadraticBump_eq_zero_of_le (by linarith)
          rw [h0]; ring
        · right; intro a b; dsimp [prodB]; simp only [hcoord]
          have h0 : unitQuadraticBump (z 0) = 0 := unitQuadraticBump_eq_zero_of_ge (by linarith)
          rw [h0]; ring
      · by_cases hz1 : z 1 ≤ 2 / 3
        · right; intro a b; dsimp [prodB]; simp only [hcoord]
          have h1 : unitQuadraticBump (z 1 - 1) = 0 := unitQuadraticBump_eq_zero_of_le (by linarith)
          rw [h1]; ring
        · left; intro a b; dsimp [prodA]; simp only [hcoord]
          have h1 : unitQuadraticBump (z 1) = 0 := unitQuadraticBump_eq_zero_of_ge (by linarith)
          rw [h1]; ring
      · by_cases hz2 : z 2 ≤ 2 / 3
        · right; intro a b; dsimp [prodB]; simp only [hcoord]
          have h2 : unitQuadraticBump (z 2 - 1) = 0 := unitQuadraticBump_eq_zero_of_le (by linarith)
          rw [h2]; ring
        · left; intro a b; dsimp [prodA]; simp only [hcoord]
          have h2 : unitQuadraticBump (z 2) = 0 := unitQuadraticBump_eq_zero_of_ge (by linarith)
          rw [h2]; ring
    have hex_k : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
      fin_cases i <;> fin_cases j <;> simp at hij
      all_goals first | exact ⟨2, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ |
        exact ⟨0, by decide, by decide⟩
    obtain ⟨k, hki, hkj⟩ := hex_k
    have hf_split (w : Fin 3 → ℝ) : karlinRinottCounterexample w = prodA w + prodB w := rfl
    rcases h_either k hki hkj with hA0 | hB0
    · simp only [hf_split, hA0, zero_add]; exact hB_pw i j hij z hu hv
    · simp only [hf_split, hB0, add_zero]; exact hA_pw i j hij z hu hv
  · intro hmtp
    let x : Fin 3 → ℝ := ![1, 0, 0]
    let y : Fin 3 → ℝ := ![0, 1, 1]
    have hxy := hmtp x y
    have hsup : x ⊔ y = ![1, 1, 1] := by ext i; fin_cases i <;> simp [x, y]
    have hinf : x ⊓ y = ![0, 0, 0] := by ext i; fin_cases i <;> simp [x, y]
    rw [hsup, hinf] at hxy
    have hb1 : unitQuadraticBump 1 = 0 := unitQuadraticBump_eq_zero_of_ge (by norm_num)
    have hbm1 : unitQuadraticBump (-1) = 0 := unitQuadraticBump_eq_zero_of_le (by norm_num)
    unfold karlinRinottCounterexample at hxy
    simp [x, y, hb1, hbm1, unitQuadraticBump_zero] at hxy
    norm_num at hxy

end KarlinRinottEquivalence

end ProbabilityTheory
