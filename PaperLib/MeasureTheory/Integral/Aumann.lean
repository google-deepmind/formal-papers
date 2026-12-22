module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Aumann Integration of Set-Valued Maps

Develops the theory of the **Aumann integral** (R. J. Aumann, *Integrals of set-valued functions*,
J. Math. Anal. Appl. **12** (1965), 1–12) for set-valued maps (multifunctions)
$F : \Omega \to \mathcal{P}(E)$ taking values in subsets of a real normed vector space $E$.

Given a measure $\mu$ on $\Omega$, an integrable selection of $F$ is a Bochner integrable map
$f : \Omega \to E$ satisfying $f(\omega) \in F(\omega)$ pointwise, and the Aumann integral of $F$
is the set of Bochner integrals of all integrable selections of $F$.

## Main declarations

- Integrable selections and Aumann integrals:
  `MeasureTheory.IsIntegrableSelection`, `MeasureTheory.isIntegrableSelection_def`,
  `MeasureTheory.isIntegrableSelection_iff`, `MeasureTheory.IsIntegrableSelectionOn`,
  `MeasureTheory.isIntegrableSelectionOn_def`, `MeasureTheory.isIntegrableSelectionOn_iff`,
  `MeasureTheory.aumannIntegral`, `MeasureTheory.aumannIntegral_def`,
  `MeasureTheory.mem_aumannIntegral_iff`, `MeasureTheory.setAumannIntegral`,
  `MeasureTheory.setAumannIntegral_def`, `MeasureTheory.mem_setAumannIntegral_iff`,
  `MeasureTheory.IsAumannIntegrable`, `MeasureTheory.isAumannIntegrable_def`,
  `MeasureTheory.isAumannIntegrable_iff`, `MeasureTheory.IsAumannIntegrableOn`,
  `MeasureTheory.isAumannIntegrableOn_def`, `MeasureTheory.isAumannIntegrableOn_iff`,
  `MeasureTheory.intervalAumannIntegral`, `MeasureTheory.intervalAumannIntegral_def`,
  `MeasureTheory.mem_intervalAumannIntegral_iff`,
  `MeasureTheory.mem_intervalAumannIntegral_iff_intervalIntegral`.
- Monotonicity and singleton multifunctions:
  `MeasureTheory.aumannIntegral_mono`, `MeasureTheory.setAumannIntegral_mono`,
  `MeasureTheory.intervalAumannIntegral_mono`, `MeasureTheory.IsAumannIntegrableOn.mono`,
  `MeasureTheory.aumannIntegral_eq_empty_of_exists_eq_empty`,
  `MeasureTheory.setAumannIntegral_eq_empty_of_exists_eq_empty`,
  `MeasureTheory.aumannIntegral_singleton_of_integrable`,
  `MeasureTheory.setAumannIntegral_singleton_of_integrableOn`,
  `MeasureTheory.intervalAumannIntegral_singleton_of_intervalIntegrable`,
  `MeasureTheory.setAumannIntegral_const_singleton`,
  `MeasureTheory.intervalAumannIntegral_const_singleton`.
- Minkowski superadditivity, scalar homogeneity, convexity, and affine combinations:
  `MeasureTheory.add_subset_aumannIntegral_add`,
  `MeasureTheory.add_subset_setAumannIntegral_add`,
  `MeasureTheory.add_subset_intervalAumannIntegral_add`,
  `MeasureTheory.smul_subset_aumannIntegral_smul`,
  `MeasureTheory.smul_subset_setAumannIntegral_smul`,
  `MeasureTheory.smul_subset_intervalAumannIntegral_smul`,
  `MeasureTheory.aumannIntegral_smul_eq`, `MeasureTheory.setAumannIntegral_smul_eq`,
  `MeasureTheory.intervalAumannIntegral_smul_eq`,
  `MeasureTheory.convex_aumannIntegral`, `MeasureTheory.convex_setAumannIntegral`,
  `MeasureTheory.convex_intervalAumannIntegral`,
  `MeasureTheory.half_smul_add_subset_intervalAumannIntegral`.
- Exact real-interval multifunction formulas and reciprocal harmonic change of variables:
  `MeasureTheory.intervalAumannIntegral_Icc`, `MeasureTheory.intervalAumannIntegral_Ioo`,
  `MeasureTheory.intervalAumannIntegral_comp_one_sub`,
  `MeasureTheory.intervalAumannIntegral_harmonic_change_of_variables`,
  `MeasureTheory.intervalAumannIntegral_harmonic_change_of_variables_symm`.
- Atomless Lyapunov convexification versus atomic Dirac witnesses:
  `MeasureTheory.intervalAumannIntegral_pair_zero_one`,
  `MeasureTheory.aumannIntegral_dirac`, `MeasureTheory.aumannIntegral_dirac_const`,
  `MeasureTheory.aumannIntegral_dirac_pair_zero_one`,
  `MeasureTheory.not_convex_aumannIntegral_dirac_pair_zero_one`,
  `MeasureTheory.intervalAumannIntegral_Ioo_same`.

## References

* Gabriel Santana, Maira Valera-López, *Harmonically $m$-convex set-valued function*,
  arXiv:2201.07380 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MeasureTheory

open Set
open scoped Pointwise

/-! ### Part 1: Integrable selections and Aumann integrals -/

section Selections

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]

/-- An integrable selection of a set-valued map $F : \Omega \to \mathcal{P}(E)$ with respect to a
measure $\mu$ is a $\mu$-integrable function $f : \Omega \to E$ satisfying $f(\omega) \in F(\omega)$
for every $\omega \in \Omega$. -/
def IsIntegrableSelection (μ : Measure Ω) (F : Ω → Set E) (f : Ω → E) : Prop :=
  Integrable f μ ∧ ∀ ω, f ω ∈ F ω

lemma isIntegrableSelection_def (μ : Measure Ω) (F : Ω → Set E) (f : Ω → E) :
    IsIntegrableSelection μ F f = (Integrable f μ ∧ ∀ ω, f ω ∈ F ω) := rfl

@[simp, grind =]
lemma isIntegrableSelection_iff {μ : Measure Ω} {F : Ω → Set E} {f : Ω → E} :
    IsIntegrableSelection μ F f ↔ Integrable f μ ∧ ∀ ω, f ω ∈ F ω := Iff.rfl

/-- An integrable selection of $F$ is Bochner integrable. -/
lemma IsIntegrableSelection.integrable {μ : Measure Ω} {F : Ω → Set E} {f : Ω → E}
    (hf : IsIntegrableSelection μ F f) : Integrable f μ := hf.1

/-- An integrable selection of $F$ belongs to $F(\omega)$ at every point $\omega$. -/
lemma IsIntegrableSelection.mem {μ : Measure Ω} {F : Ω → Set E} {f : Ω → E}
    (hf : IsIntegrableSelection μ F f) (ω : Ω) : f ω ∈ F ω := hf.2 ω

/-- Pointwise inclusion of set-valued maps preserves integrable selections. -/
lemma IsIntegrableSelection.mono {μ : Measure Ω} {F₁ F₂ : Ω → Set E} {f : Ω → E}
    (hf : IsIntegrableSelection μ F₁ f) (hsub : ∀ ω, F₁ ω ⊆ F₂ ω) :
    IsIntegrableSelection μ F₂ f :=
  ⟨hf.1, fun ω ↦ hsub ω (hf.2 ω)⟩

/-- An integrable selection of a set-valued map $F : \Omega \to \mathcal{P}(E)$ on a domain
$s \subseteq \Omega$ with respect to $\mu$ is a function $f : \Omega \to E$ integrable on $s$
satisfying $f(\omega) \in F(\omega)$ for every $\omega \in s$. -/
def IsIntegrableSelectionOn (s : Set Ω) (μ : Measure Ω) (F : Ω → Set E) (f : Ω → E) : Prop :=
  IntegrableOn f s μ ∧ ∀ ω ∈ s, f ω ∈ F ω

lemma isIntegrableSelectionOn_def (s : Set Ω) (μ : Measure Ω) (F : Ω → Set E) (f : Ω → E) :
    IsIntegrableSelectionOn s μ F f = (IntegrableOn f s μ ∧ ∀ ω ∈ s, f ω ∈ F ω) := rfl

@[simp, grind =]
lemma isIntegrableSelectionOn_iff {s : Set Ω} {μ : Measure Ω} {F : Ω → Set E} {f : Ω → E} :
    IsIntegrableSelectionOn s μ F f ↔ IntegrableOn f s μ ∧ ∀ ω ∈ s, f ω ∈ F ω := Iff.rfl

/-- Characterization of `IsIntegrableSelectionOn` on the whole space `univ`. -/
lemma isIntegrableSelectionOn_univ {μ : Measure Ω} {F : Ω → Set E} {f : Ω → E} :
    IsIntegrableSelectionOn univ μ F f ↔ IsIntegrableSelection μ F f := by simp

/-- An integrable selection on $s$ is `IntegrableOn` $s$. -/
lemma IsIntegrableSelectionOn.integrableOn {s : Set Ω} {μ : Measure Ω} {F : Ω → Set E}
    {f : Ω → E} (hf : IsIntegrableSelectionOn s μ F f) : IntegrableOn f s μ := hf.1

/-- An integrable selection on $s$ takes values in $F(\omega)$ for every $\omega \in s$. -/
lemma IsIntegrableSelectionOn.mem {s : Set Ω} {μ : Measure Ω} {F : Ω → Set E} {f : Ω → E}
    (hf : IsIntegrableSelectionOn s μ F f) {ω : Ω} (hω : ω ∈ s) : f ω ∈ F ω := hf.2 ω hω

/-- Pointwise inclusion on $s$ preserves integrable selections on $s$. -/
lemma IsIntegrableSelectionOn.mono {s : Set Ω} {μ : Measure Ω} {F₁ F₂ : Ω → Set E} {f : Ω → E}
    (hf : IsIntegrableSelectionOn s μ F₁ f) (hsub : ∀ ω ∈ s, F₁ ω ⊆ F₂ ω) :
    IsIntegrableSelectionOn s μ F₂ f :=
  ⟨hf.1, fun ω hω ↦ hsub ω hω (hf.2 ω hω)⟩

end Selections

section Defs

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **Aumann integral** $\int_\Omega F\,d\mu$ of a set-valued map
$F : \Omega \to \mathcal{P}(E)$ with respect to $\mu$, defined as the set of Bochner integrals of
all $\mu$-integrable selections of $F$. -/
def aumannIntegral (μ : Measure Ω) (F : Ω → Set E) : Set E :=
  { y | ∃ f, IsIntegrableSelection μ F f ∧ (∫ ω, f ω ∂μ) = y }

lemma aumannIntegral_def (μ : Measure Ω) (F : Ω → Set E) :
    aumannIntegral μ F = { y | ∃ f, IsIntegrableSelection μ F f ∧ (∫ ω, f ω ∂μ) = y } := rfl

@[simp, grind =]
lemma mem_aumannIntegral_iff {μ : Measure Ω} {F : Ω → Set E} {y : E} :
    y ∈ aumannIntegral μ F ↔ ∃ f, IsIntegrableSelection μ F f ∧ (∫ ω, f ω ∂μ) = y := Iff.rfl

/-- The **set Aumann integral** $\int_s F\,d\mu$ of a set-valued map
$F : \Omega \to \mathcal{P}(E)$ over a domain $s \subseteq \Omega$ with respect to $\mu$, defined
as the set of Bochner set integrals $\int_s f\,d\mu$ over all integrable selections of $F$ on
$s$. -/
def setAumannIntegral (F : Ω → Set E) (s : Set Ω) (μ : Measure Ω) : Set E :=
  { y | ∃ f, IsIntegrableSelectionOn s μ F f ∧ (∫ ω in s, f ω ∂μ) = y }

lemma setAumannIntegral_def (F : Ω → Set E) (s : Set Ω) (μ : Measure Ω) :
    setAumannIntegral F s μ =
      { y | ∃ f, IsIntegrableSelectionOn s μ F f ∧ (∫ ω in s, f ω ∂μ) = y } := rfl

@[simp, grind =]
lemma mem_setAumannIntegral_iff {F : Ω → Set E} {s : Set Ω} {μ : Measure Ω} {y : E} :
    y ∈ setAumannIntegral F s μ ↔
      ∃ f, IsIntegrableSelectionOn s μ F f ∧ (∫ ω in s, f ω ∂μ) = y := Iff.rfl

/-- Over `Set.univ`, the set Aumann integral coincides with the global Aumann integral. -/
@[simp]
lemma setAumannIntegral_univ (F : Ω → Set E) (μ : Measure Ω) :
    setAumannIntegral F univ μ = aumannIntegral μ F := by ext y; simp

/-- Over the empty set, the set Aumann integral of any set-valued map is `{0}`. -/
@[simp]
lemma setAumannIntegral_empty (F : Ω → Set E) (μ : Measure Ω) :
    setAumannIntegral F ∅ μ = {0} := by
  ext y
  simp only [mem_setAumannIntegral_iff, isIntegrableSelectionOn_iff, mem_empty_iff_false,
    IsEmpty.forall_iff, implies_true, and_true, setIntegral_empty, mem_singleton_iff]
  exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨0, integrableOn_empty, hy.symm⟩⟩

/-- A set-valued map $F : \Omega \to \mathcal{P}(E)$ is **Aumann integrable** with respect to
$\mu$ if its Aumann integral $\int_\Omega F\,d\mu$ is nonempty. -/
def IsAumannIntegrable (μ : Measure Ω) (F : Ω → Set E) : Prop := (aumannIntegral μ F).Nonempty

lemma isAumannIntegrable_def (μ : Measure Ω) (F : Ω → Set E) :
    IsAumannIntegrable μ F = (aumannIntegral μ F).Nonempty := rfl

@[simp, grind =]
lemma isAumannIntegrable_iff {μ : Measure Ω} {F : Ω → Set E} :
    IsAumannIntegrable μ F ↔ (aumannIntegral μ F).Nonempty := Iff.rfl

/-- Equivalently, $F$ is Aumann integrable with respect to $\mu$ iff $F$ admits at least one
$\mu$-integrable selection. -/
lemma isAumannIntegrable_iff_exists_isIntegrableSelection {μ : Measure Ω} {F : Ω → Set E} :
    IsAumannIntegrable μ F ↔ ∃ f, IsIntegrableSelection μ F f :=
  ⟨fun ⟨_, f, hf, _⟩ ↦ ⟨f, hf⟩, fun ⟨f, hf⟩ ↦ ⟨∫ ω, f ω ∂μ, f, hf, rfl⟩⟩

/-- A set-valued map $F : \Omega \to \mathcal{P}(E)$ is **Aumann integrable on $s$** with respect
to $\mu$ if its set Aumann integral $\int_s F\,d\mu$ is nonempty. -/
def IsAumannIntegrableOn (s : Set Ω) (μ : Measure Ω) (F : Ω → Set E) : Prop :=
  (setAumannIntegral F s μ).Nonempty

lemma isAumannIntegrableOn_def (s : Set Ω) (μ : Measure Ω) (F : Ω → Set E) :
    IsAumannIntegrableOn s μ F = (setAumannIntegral F s μ).Nonempty := rfl

@[simp, grind =]
lemma isAumannIntegrableOn_iff {s : Set Ω} {μ : Measure Ω} {F : Ω → Set E} :
    IsAumannIntegrableOn s μ F ↔ (setAumannIntegral F s μ).Nonempty := Iff.rfl

/-- Equivalently, $F$ is Aumann integrable on $s$ iff $F$ admits an integrable selection on $s$. -/
lemma isAumannIntegrableOn_iff_exists_isIntegrableSelectionOn {s : Set Ω} {μ : Measure Ω}
    {F : Ω → Set E} :
    IsAumannIntegrableOn s μ F ↔ ∃ f, IsIntegrableSelectionOn s μ F f :=
  ⟨fun ⟨_, f, hf, _⟩ ↦ ⟨f, hf⟩, fun ⟨f, hf⟩ ↦ ⟨∫ ω in s, f ω ∂μ, f, hf, rfl⟩⟩

end Defs

section IntervalDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **interval Aumann integral** $\int_a^b F(x)\,dx$ of a set-valued map
$F : \mathbb{R} \to \mathcal{P}(E)$ over the compact interval $[a, b]$ with respect to
one-dimensional Lebesgue measure. -/
noncomputable def intervalAumannIntegral (F : ℝ → Set E) (a b : ℝ) : Set E :=
  setAumannIntegral F (Icc a b) volume

lemma intervalAumannIntegral_def (F : ℝ → Set E) (a b : ℝ) :
    intervalAumannIntegral F a b = setAumannIntegral F (Icc a b) volume := rfl

@[simp, grind =]
lemma mem_intervalAumannIntegral_iff {F : ℝ → Set E} {a b : ℝ} {y : E} :
    y ∈ intervalAumannIntegral F a b ↔
      ∃ f, IsIntegrableSelectionOn (Icc a b) volume F f ∧ (∫ x in Icc a b, f x) = y := Iff.rfl

/-- For $a \le b$, a vector $y \in E$ belongs to $\int_a^b F(x)\,dx$ if and only if $y$ is the
oriented interval integral $\int_a^b f(x)\,dx$ of an interval-integrable selection $f$ of $F$ on
$[a, b]$. -/
theorem mem_intervalAumannIntegral_iff_intervalIntegral {F : ℝ → Set E} {a b : ℝ} (hab : a ≤ b)
    {y : E} :
    y ∈ intervalAumannIntegral F a b ↔
      ∃ f : ℝ → E, IntervalIntegrable f volume a b ∧
        (∀ x ∈ Icc a b, f x ∈ F x) ∧ (∫ x in a..b, f x) = y := by
  rw [mem_intervalAumannIntegral_iff]
  refine exists_congr fun f ↦ ?_
  rw [isIntegrableSelectionOn_iff, intervalIntegrable_iff_integrableOn_Icc_of_le hab,
    intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc, and_assoc]

/-- On a degenerate interval $[a, a]$ with nonempty fiber $F(a)$, the interval Aumann integral
equals $\{0\}$. -/
theorem intervalAumannIntegral_same {F : ℝ → Set E} {a : ℝ} (hne : (F a).Nonempty) :
    intervalAumannIntegral F a a = {0} := by
  ext y
  rw [mem_intervalAumannIntegral_iff_intervalIntegral le_rfl]
  simp only [Icc_self, mem_singleton_iff, forall_eq, intervalIntegral.integral_same]
  refine ⟨fun ⟨_, _, _, hy⟩ ↦ hy.symm, fun hy ↦ ?_⟩
  obtain ⟨v, hv⟩ := hne
  exact ⟨fun _ ↦ v, intervalIntegrable_const, hv, hy.symm⟩

end IntervalDefs

/-! ### Part 2: Monotonicity and singleton multifunctions -/

section MonoAndSingletons

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise inclusion $F_1(\omega) \subseteq F_2(\omega)$ implies inclusion of global Aumann
integrals. -/
theorem aumannIntegral_mono {μ : Measure Ω} {F₁ F₂ : Ω → Set E} (h : ∀ ω, F₁ ω ⊆ F₂ ω) :
    aumannIntegral μ F₁ ⊆ aumannIntegral μ F₂ := by
  rintro y ⟨f, hf, rfl⟩
  exact ⟨f, hf.mono h, rfl⟩

/-- Pointwise inclusion $F_1(\omega) \subseteq F_2(\omega)$ for $\omega \in s$ implies inclusion of
set Aumann integrals over $s$. -/
theorem setAumannIntegral_mono {F₁ F₂ : Ω → Set E} {s : Set Ω} {μ : Measure Ω}
    (h : ∀ ω ∈ s, F₁ ω ⊆ F₂ ω) :
    setAumannIntegral F₁ s μ ⊆ setAumannIntegral F₂ s μ := by
  rintro y ⟨f, hf, rfl⟩
  exact ⟨f, hf.mono h, rfl⟩

/-- Pointwise inclusion $F_1(x) \subseteq F_2(x)$ on $[a, b]$ implies inclusion of interval Aumann
integrals. -/
theorem intervalAumannIntegral_mono {F₁ F₂ : ℝ → Set E} {a b : ℝ}
    (h : ∀ x ∈ Icc a b, F₁ x ⊆ F₂ x) :
    intervalAumannIntegral F₁ a b ⊆ intervalAumannIntegral F₂ a b :=
  setAumannIntegral_mono h

/-- Pointwise inclusion on $s$ preserves Aumann integrability on $s$. -/
theorem IsAumannIntegrableOn.mono {F₁ F₂ : Ω → Set E} {s : Set Ω} {μ : Measure Ω}
    (h₁ : IsAumannIntegrableOn s μ F₁) (hsub : ∀ ω ∈ s, F₁ ω ⊆ F₂ ω) :
    IsAumannIntegrableOn s μ F₂ :=
  Set.Nonempty.mono (setAumannIntegral_mono hsub) h₁

/-- If some fiber $F(\omega)$ is empty, the global Aumann integral of $F$ is empty. -/
theorem aumannIntegral_eq_empty_of_exists_eq_empty {μ : Measure Ω} {F : Ω → Set E}
    (h : ∃ ω, F ω = ∅) : aumannIntegral μ F = ∅ := by
  obtain ⟨ω, hω⟩ := h
  ext y
  simp only [mem_aumannIntegral_iff, isIntegrableSelection_iff, mem_empty_iff_false, iff_false,
    not_exists, not_and]
  rintro f ⟨_, hf⟩ _
  have hmem := hf ω
  rw [hω] at hmem
  exact hmem

/-- If $F(\omega) = \emptyset$ for some $\omega \in s$, the set Aumann integral of $F$ on $s$ is
empty. -/
theorem setAumannIntegral_eq_empty_of_exists_eq_empty {F : Ω → Set E} {s : Set Ω} {μ : Measure Ω}
    (h : ∃ ω ∈ s, F ω = ∅) : setAumannIntegral F s μ = ∅ := by
  obtain ⟨ω, hωs, hω⟩ := h
  ext y
  simp only [mem_setAumannIntegral_iff, isIntegrableSelectionOn_iff, mem_empty_iff_false, iff_false,
    not_exists, not_and]
  rintro f ⟨_, hf⟩ _
  have hmem := hf ω hωs
  rw [hω] at hmem
  exact hmem

/-- The global Aumann integral of a singleton-valued integrable map $\omega \mapsto \{g(\omega)\}$
is the singleton $\{\int_\Omega g\,d\mu\}$. -/
theorem aumannIntegral_singleton_of_integrable {μ : Measure Ω} {g : Ω → E} (hg : Integrable g μ) :
    aumannIntegral μ (fun ω ↦ {g ω}) = {∫ ω, g ω ∂μ} := by
  ext y
  simp only [mem_aumannIntegral_iff, isIntegrableSelection_iff, mem_singleton_iff]
  refine ⟨fun ⟨f, ⟨_, hfg⟩, hy⟩ ↦ ?_, fun hy ↦ ⟨g, ⟨hg, fun _ ↦ rfl⟩, hy.symm⟩⟩
  rw [← hy, funext fun ω ↦ mem_singleton_iff.mp (hfg ω)]

/-- The set Aumann integral on $s$ of a singleton-valued map $\omega \mapsto \{g(\omega)\}$
integrable on $s$ equals $\{\int_s g\,d\mu\}$, without any measurability assumption on $s$. -/
theorem setAumannIntegral_singleton_of_integrableOn {g : Ω → E} {s : Set Ω} {μ : Measure Ω}
    (hg : IntegrableOn g s μ) :
    setAumannIntegral (fun ω ↦ {g ω}) s μ = {∫ ω in s, g ω ∂μ} := by
  ext y
  simp only [mem_setAumannIntegral_iff, isIntegrableSelectionOn_iff, mem_singleton_iff]
  refine ⟨fun ⟨f, ⟨hf, hfg⟩, hy⟩ ↦ ?_, fun hy ↦ ⟨g, ⟨hg, fun _ _ ↦ rfl⟩, hy.symm⟩⟩
  have h_ae : f =ᵐ[μ.restrict s] g :=
    (ae_restrict_iff₀ (hf.aestronglyMeasurable.nullMeasurableSet_eq_fun hg.aestronglyMeasurable)).2
      (Filter.Eventually.of_forall hfg)
  rw [← hy, integral_congr_ae h_ae]

/-- For $a \le b$ and an interval-integrable map $g : \mathbb{R} \to E$, the interval Aumann
integral of $x \mapsto \{g(x)\}$ over $[a, b]$ equals $\{\int_a^b g(x)\,dx\}$. -/
theorem intervalAumannIntegral_singleton_of_intervalIntegrable {g : ℝ → E} {a b : ℝ}
    (hab : a ≤ b) (hg : IntervalIntegrable g volume a b) :
    intervalAumannIntegral (fun x ↦ {g x}) a b = {∫ x in a..b, g x} := by
  have hg_on : IntegrableOn g (Icc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hg
  rw [intervalAumannIntegral_def, setAumannIntegral_singleton_of_integrableOn hg_on,
    intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]

end MonoAndSingletons

section ConstSingletons

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E]

/-- On a finite-measure subset $s$ with $\mu(s) < \infty$ and a real Banach space $E$, the set
Aumann integral of a constant singleton multifunction $\omega \mapsto \{v\}$ equals
$\{\mu^{\mathrm{real}}(s) \cdot v\}$. -/
theorem setAumannIntegral_const_singleton {s : Set Ω} {μ : Measure Ω} {v : E} (hs : μ s < ⊤) :
    setAumannIntegral (fun _ ↦ ({v} : Set E)) s μ = {μ.real s • v} := by
  rw [setAumannIntegral_singleton_of_integrableOn (integrableOn_const hs.ne), setIntegral_const]

/-- For $a \le b$ and a vector $v$ in a real Banach space $E$, the interval Aumann integral of the
constant singleton multifunction $x \mapsto \{v\}$ over $[a, b]$ equals $\{(b - a) \cdot v\}$. -/
theorem intervalAumannIntegral_const_singleton {v : E} {a b : ℝ} (hab : a ≤ b) :
    intervalAumannIntegral (fun _ ↦ ({v} : Set E)) a b = {(b - a) • v} := by
  rw [intervalAumannIntegral_singleton_of_intervalIntegrable hab intervalIntegrable_const,
    intervalIntegral.integral_const]

end ConstSingletons

/-! ### Part 3: Minkowski superadditivity, scalar homogeneity, and convexity -/

section AlgebraAndConvexity

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Minkowski superadditivity of the global Aumann integral:
$\int_\Omega F_1\,d\mu + \int_\Omega F_2\,d\mu \subseteq \int_\Omega (F_1 + F_2)\,d\mu$. -/
theorem add_subset_aumannIntegral_add {μ : Measure Ω} (F₁ F₂ : Ω → Set E) :
    aumannIntegral μ F₁ + aumannIntegral μ F₂ ⊆ aumannIntegral μ (fun ω ↦ F₁ ω + F₂ ω) := by
  rintro _ ⟨y₁, ⟨f₁, ⟨hf₁, hmem₁⟩, rfl⟩, y₂, ⟨f₂, ⟨hf₂, hmem₂⟩, rfl⟩, rfl⟩
  exact ⟨f₁ + f₂, ⟨hf₁.add hf₂, fun ω ↦ add_mem_add (hmem₁ ω) (hmem₂ ω)⟩, integral_add hf₁ hf₂⟩

/-- Minkowski superadditivity of the set Aumann integral:
$\int_s F_1\,d\mu + \int_s F_2\,d\mu \subseteq \int_s (F_1 + F_2)\,d\mu$. -/
theorem add_subset_setAumannIntegral_add (F₁ F₂ : Ω → Set E) (s : Set Ω) (μ : Measure Ω) :
    setAumannIntegral F₁ s μ + setAumannIntegral F₂ s μ ⊆
      setAumannIntegral (fun ω ↦ F₁ ω + F₂ ω) s μ := by
  rintro _ ⟨y₁, ⟨f₁, ⟨hf₁, hmem₁⟩, rfl⟩, y₂, ⟨f₂, ⟨hf₂, hmem₂⟩, rfl⟩, rfl⟩
  exact ⟨f₁ + f₂, ⟨hf₁.add hf₂, fun ω hω ↦ add_mem_add (hmem₁ ω hω) (hmem₂ ω hω)⟩,
    integral_add hf₁ hf₂⟩

/-- Minkowski superadditivity of the interval Aumann integral:
$\int_a^b F_1(x)\,dx + \int_a^b F_2(x)\,dx \subseteq \int_a^b (F_1(x) + F_2(x))\,dx$. -/
theorem add_subset_intervalAumannIntegral_add (F₁ F₂ : ℝ → Set E) (a b : ℝ) :
    intervalAumannIntegral F₁ a b + intervalAumannIntegral F₂ a b ⊆
      intervalAumannIntegral (fun x ↦ F₁ x + F₂ x) a b :=
  add_subset_setAumannIntegral_add F₁ F₂ (Icc a b) volume

/-- Scalar inclusion for the global Aumann integral:
$c \cdot \int_\Omega F\,d\mu \subseteq \int_\Omega (c \cdot F)\,d\mu$ for every $c \in \mathbb{R}$.
-/
theorem smul_subset_aumannIntegral_smul (c : ℝ) (μ : Measure Ω) (F : Ω → Set E) :
    c • aumannIntegral μ F ⊆ aumannIntegral μ (fun ω ↦ c • F ω) := by
  rintro _ ⟨y, ⟨f, ⟨hf, hmem⟩, rfl⟩, rfl⟩
  exact ⟨fun ω ↦ c • f ω, ⟨hf.smul c, fun ω ↦ smul_mem_smul_set (hmem ω)⟩, integral_smul c f⟩

/-- Scalar inclusion for the set Aumann integral:
$c \cdot \int_s F\,d\mu \subseteq \int_s (c \cdot F)\,d\mu$ for every $c \in \mathbb{R}$. -/
theorem smul_subset_setAumannIntegral_smul (c : ℝ) (F : Ω → Set E) (s : Set Ω) (μ : Measure Ω) :
    c • setAumannIntegral F s μ ⊆ setAumannIntegral (fun ω ↦ c • F ω) s μ := by
  rintro _ ⟨y, ⟨f, ⟨hf, hmem⟩, rfl⟩, rfl⟩
  exact ⟨fun ω ↦ c • f ω, ⟨hf.smul c, fun ω hω ↦ smul_mem_smul_set (hmem ω hω)⟩,
    integral_smul c f⟩

/-- Scalar inclusion for the interval Aumann integral:
$c \cdot \int_a^b F(x)\,dx \subseteq \int_a^b c \cdot F(x)\,dx$ for every $c \in \mathbb{R}$. -/
theorem smul_subset_intervalAumannIntegral_smul (c : ℝ) (F : ℝ → Set E) (a b : ℝ) :
    c • intervalAumannIntegral F a b ⊆ intervalAumannIntegral (fun x ↦ c • F x) a b :=
  smul_subset_setAumannIntegral_smul c F (Icc a b) volume

/-- Nonzero scalar homogeneity of the global Aumann integral: for $c \ne 0$,
$\int_\Omega (c \cdot F)\,d\mu = c \cdot \int_\Omega F\,d\mu$. -/
theorem aumannIntegral_smul_eq {c : ℝ} (hc : c ≠ 0) (μ : Measure Ω) (F : Ω → Set E) :
    aumannIntegral μ (fun ω ↦ c • F ω) = c • aumannIntegral μ F := by
  apply Subset.antisymm _ (smul_subset_aumannIntegral_smul c μ F)
  rintro z ⟨g, ⟨hg, hmem⟩, rfl⟩
  refine mem_smul_set.mpr
    ⟨∫ ω, c⁻¹ • g ω ∂μ, ⟨fun ω ↦ c⁻¹ • g ω, ⟨hg.smul c⁻¹, fun ω ↦ ?_⟩, rfl⟩, ?_⟩
  · obtain ⟨v, hv, hcv⟩ := mem_smul_set.mp (hmem ω)
    dsimp only
    rw [← hcv, inv_smul_smul₀ hc]
    exact hv
  · rw [integral_smul, smul_inv_smul₀ hc]

/-- Nonzero scalar homogeneity of the set Aumann integral: for $c \ne 0$,
$\int_s (c \cdot F)\,d\mu = c \cdot \int_s F\,d\mu$. -/
theorem setAumannIntegral_smul_eq {c : ℝ} (hc : c ≠ 0) (F : Ω → Set E) (s : Set Ω)
    (μ : Measure Ω) :
    setAumannIntegral (fun ω ↦ c • F ω) s μ = c • setAumannIntegral F s μ := by
  apply Subset.antisymm _ (smul_subset_setAumannIntegral_smul c F s μ)
  rintro z ⟨g, ⟨hg, hmem⟩, rfl⟩
  refine mem_smul_set.mpr
    ⟨∫ ω in s, c⁻¹ • g ω ∂μ, ⟨fun ω ↦ c⁻¹ • g ω, ⟨hg.smul c⁻¹, fun ω hω ↦ ?_⟩, rfl⟩, ?_⟩
  · obtain ⟨v, hv, hcv⟩ := mem_smul_set.mp (hmem ω hω)
    dsimp only
    rw [← hcv, inv_smul_smul₀ hc]
    exact hv
  · rw [integral_smul, smul_inv_smul₀ hc]

/-- Nonzero scalar homogeneity of the interval Aumann integral: for $c \ne 0$,
$\int_a^b c \cdot F(x)\,dx = c \cdot \int_a^b F(x)\,dx$. -/
theorem intervalAumannIntegral_smul_eq {c : ℝ} (hc : c ≠ 0) (F : ℝ → Set E) (a b : ℝ) :
    intervalAumannIntegral (fun x ↦ c • F x) a b = c • intervalAumannIntegral F a b :=
  setAumannIntegral_smul_eq hc F (Icc a b) volume

/-- Pointwise convexity of $F(\omega)$ implies convexity of the global Aumann integral
$\int_\Omega F\,d\mu$. -/
theorem convex_aumannIntegral {μ : Measure Ω} {F : Ω → Set E} (hF : ∀ ω, Convex ℝ (F ω)) :
    Convex ℝ (aumannIntegral μ F) := by
  rintro y₁ ⟨f₁, ⟨hf₁, hmem₁⟩, rfl⟩ y₂ ⟨f₂, ⟨hf₂, hmem₂⟩, rfl⟩ a b ha hb hab
  have ha₁ : Integrable (fun ω ↦ a • f₁ ω) μ := hf₁.smul a
  have hb₂ : Integrable (fun ω ↦ b • f₂ ω) μ := hf₂.smul b
  refine ⟨fun ω ↦ a • f₁ ω + b • f₂ ω,
    ⟨ha₁.add hb₂, fun ω ↦ hF ω (hmem₁ ω) (hmem₂ ω) ha hb hab⟩, ?_⟩
  rw [integral_add ha₁ hb₂, integral_smul, integral_smul]

/-- Pointwise convexity of $F(\omega)$ for $\omega \in s$ implies convexity of the set Aumann
integral $\int_s F\,d\mu$. -/
theorem convex_setAumannIntegral {F : Ω → Set E} {s : Set Ω} {μ : Measure Ω}
    (hF : ∀ ω ∈ s, Convex ℝ (F ω)) :
    Convex ℝ (setAumannIntegral F s μ) := by
  rintro y₁ ⟨f₁, ⟨hf₁, hmem₁⟩, rfl⟩ y₂ ⟨f₂, ⟨hf₂, hmem₂⟩, rfl⟩ a b ha hb hab
  have ha₁ : IntegrableOn (fun ω ↦ a • f₁ ω) s μ := hf₁.smul a
  have hb₂ : IntegrableOn (fun ω ↦ b • f₂ ω) s μ := hf₂.smul b
  refine ⟨fun ω ↦ a • f₁ ω + b • f₂ ω,
    ⟨ha₁.add hb₂, fun ω hω ↦ hF ω hω (hmem₁ ω hω) (hmem₂ ω hω) ha hb hab⟩, ?_⟩
  rw [integral_add ha₁ hb₂, integral_smul, integral_smul]

/-- Pointwise convexity of $F(x)$ on $[a, b]$ implies convexity of the interval Aumann integral
$\int_a^b F(x)\,dx$. -/
theorem convex_intervalAumannIntegral {F : ℝ → Set E} {a b : ℝ}
    (hF : ∀ x ∈ Icc a b, Convex ℝ (F x)) :
    Convex ℝ (intervalAumannIntegral F a b) :=
  convex_setAumannIntegral hF

end AlgebraAndConvexity

section AffineCombination

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma intervalIntegral_id_zero_one : ∫ t in (0 : ℝ)..1, t = (2⁻¹ : ℝ) := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
    intro t _
    convert ((hasDerivAt_pow 2 t).div_const 2) using 1
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 1 :=
    continuous_id.intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

private lemma intervalIntegral_one_sub_zero_one : ∫ t in (0 : ℝ)..1, (1 - t) = (2⁻¹ : ℝ) := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 1 :=
    continuous_id.intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint,
    intervalIntegral.integral_const, intervalIntegral_id_zero_one]
  norm_num

/-- For any subsets $A, B \subseteq E$ of a real Banach space $E$ and any scalar $c \in \mathbb{R}$,
integrating the affine selections $t \mapsto t b + c(1 - t) a$ ($b \in B$, $a \in A$) over $[0, 1]$
yields the inclusion $\frac{1}{2}(B + c A) \subseteq \int_0^1 (t B + c(1 - t) A)\,dt$. -/
theorem half_smul_add_subset_intervalAumannIntegral (A B : Set E) (c : ℝ) :
    (2⁻¹ : ℝ) • (B + c • A) ⊆
      intervalAumannIntegral (fun t : ℝ ↦ t • B + (c * (1 - t)) • A) 0 1 := by
  rintro _ ⟨_, ⟨b, hb, _, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
  rw [mem_intervalAumannIntegral_iff_intervalIntegral zero_le_one]
  refine ⟨fun t : ℝ ↦ t • b + (c * (1 - t)) • a, ?_, ?_, ?_⟩
  · exact (continuous_id.smul continuous_const).add
      ((continuous_const.mul (continuous_const.sub continuous_id)).smul continuous_const)
      |>.intervalIntegrable 0 1
  · intro t _
    exact add_mem_add (smul_mem_smul_set hb) (smul_mem_smul_set ha)
  · have h1 : IntervalIntegrable (fun t : ℝ ↦ t • b) volume 0 1 :=
      (continuous_id.smul continuous_const).intervalIntegrable 0 1
    have h2 : IntervalIntegrable (fun t : ℝ ↦ (c * (1 - t)) • a) volume 0 1 :=
      ((continuous_const.mul (continuous_const.sub continuous_id)).smul
        continuous_const).intervalIntegrable 0 1
    dsimp only
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_smul_const,
      intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul,
      intervalIntegral_id_zero_one, intervalIntegral_one_sub_zero_one, smul_add, mul_comm c (2⁻¹),
      mul_smul]

end AffineCombination

/-! ### Part 4: Exact formulas for real interval multifunctions -/

section RealIntervalMultifunctions

/-- For $a \le b$ and interval-integrable real functions $f_1, f_2 : \mathbb{R} \to \mathbb{R}$
satisfying $f_1(x) \le f_2(x)$ on $[a, b]$, the interval Aumann integral of the closed-interval
multifunction $x \mapsto [f_1(x), f_2(x)]$ is the closed interval of endpoint integrals
$\bigl[\int_a^b f_1(x)\,dx,\, \int_a^b f_2(x)\,dx\bigr]$. -/
theorem intervalAumannIntegral_Icc {f₁ f₂ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf₁ : IntervalIntegrable f₁ volume a b) (hf₂ : IntervalIntegrable f₂ volume a b)
    (hle : ∀ x ∈ Icc a b, f₁ x ≤ f₂ x) :
    intervalAumannIntegral (fun x ↦ Icc (f₁ x) (f₂ x)) a b =
      Icc (∫ x in a..b, f₁ x) (∫ x in a..b, f₂ x) := by
  apply Subset.antisymm
  · intro y hy
    rw [mem_intervalAumannIntegral_iff_intervalIntegral hab] at hy
    obtain ⟨f, hf, hmem, rfl⟩ := hy
    exact ⟨intervalIntegral.integral_mono_on hab hf₁ hf (fun x hx ↦ (hmem x hx).1),
      intervalIntegral.integral_mono_on hab hf hf₂ (fun x hx ↦ (hmem x hx).2)⟩
  · have hI₁ : (∫ x in a..b, f₁ x) ∈ intervalAumannIntegral (fun x ↦ Icc (f₁ x) (f₂ x)) a b := by
      rw [mem_intervalAumannIntegral_iff_intervalIntegral hab]
      exact ⟨f₁, hf₁, fun x hx ↦ ⟨le_rfl, hle x hx⟩, rfl⟩
    have hI₂ : (∫ x in a..b, f₂ x) ∈ intervalAumannIntegral (fun x ↦ Icc (f₁ x) (f₂ x)) a b := by
      rw [mem_intervalAumannIntegral_iff_intervalIntegral hab]
      exact ⟨f₂, hf₂, fun x hx ↦ ⟨hle x hx, le_rfl⟩, rfl⟩
    have hconv : Convex ℝ (intervalAumannIntegral (fun x ↦ Icc (f₁ x) (f₂ x)) a b) :=
      convex_intervalAumannIntegral fun x _ ↦ convex_Icc (f₁ x) (f₂ x)
    exact hconv.ordConnected.out hI₁ hI₂

private lemma setIntegral_lt_of_forall_mem_Icc_lt {g₁ g₂ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg₁ : IntegrableOn g₁ (Icc a b) volume) (hg₂ : IntegrableOn g₂ (Icc a b) volume)
    (hlt : ∀ x ∈ Icc a b, g₁ x < g₂ x) :
    (∫ x in Icc a b, g₁ x) < ∫ x in Icc a b, g₂ x := by
  have hsub_int : IntegrableOn (fun x ↦ g₂ x - g₁ x) (Icc a b) volume := hg₂.sub hg₁
  have hsub_nn : 0 ≤ᵐ[volume.restrict (Icc a b)] (fun x ↦ g₂ x - g₁ x) :=
    ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ sub_nonneg.mpr (hlt x hx).le
  have hsupp : Function.support (fun x ↦ g₂ x - g₁ x) ∩ Icc a b = Icc a b := by
    ext x
    simp only [mem_inter_iff, Function.mem_support, ne_eq, sub_eq_zero, and_iff_right_iff_imp]
    exact fun hx ↦ (hlt x hx).ne'
  have hpos : 0 < ∫ x in Icc a b, (g₂ x - g₁ x) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hsub_nn hsub_int, hsupp, Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  rw [integral_sub hg₂ hg₁, sub_pos] at hpos
  exact hpos

/-- For $a < b$ and interval-integrable real functions $f_1, f_2 : \mathbb{R} \to \mathbb{R}$
satisfying $f_1(x) < f_2(x)$ on $[a, b]$, the interval Aumann integral of the open-interval
multifunction $x \mapsto (f_1(x), f_2(x))$ is the open interval of endpoint integrals
$\bigl(\int_a^b f_1(x)\,dx,\, \int_a^b f_2(x)\,dx\bigr)$. -/
theorem intervalAumannIntegral_Ioo {f₁ f₂ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf₁ : IntervalIntegrable f₁ volume a b) (hf₂ : IntervalIntegrable f₂ volume a b)
    (hlt : ∀ x ∈ Icc a b, f₁ x < f₂ x) :
    intervalAumannIntegral (fun x ↦ Ioo (f₁ x) (f₂ x)) a b =
      Ioo (∫ x in a..b, f₁ x) (∫ x in a..b, f₂ x) := by
  have hf₁_on : IntegrableOn f₁ (Icc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp hf₁
  have hf₂_on : IntegrableOn f₂ (Icc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp hf₂
  have hI₁_eq : (∫ x in a..b, f₁ x) = ∫ x in Icc a b, f₁ x := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Icc_eq_integral_Ioc]
  have hI₂_eq : (∫ x in a..b, f₂ x) = ∫ x in Icc a b, f₂ x := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Icc_eq_integral_Ioc]
  apply Subset.antisymm
  · rintro y ⟨f, ⟨hf_on, hmem⟩, rfl⟩
    rw [mem_Ioo, hI₁_eq, hI₂_eq]
    exact ⟨setIntegral_lt_of_forall_mem_Icc_lt hab hf₁_on hf_on fun x hx ↦ (hmem x hx).1,
      setIntegral_lt_of_forall_mem_Icc_lt hab hf_on hf₂_on fun x hx ↦ (hmem x hx).2⟩
  · intro y hy
    rw [mem_Ioo] at hy
    set I₁ := ∫ x in a..b, f₁ x
    set I₂ := ∫ x in a..b, f₂ x
    have hdiff : 0 < I₂ - I₁ := sub_pos.mpr (hy.1.trans hy.2)
    let θ : ℝ := (y - I₁) / (I₂ - I₁)
    have hθ₀ : 0 < θ := div_pos (sub_pos.mpr hy.1) hdiff
    have hθ₁ : θ < 1 := (div_lt_one hdiff).mpr (sub_lt_sub_right hy.2 I₁)
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ₁
    rw [mem_intervalAumannIntegral_iff_intervalIntegral hab.le]
    refine ⟨fun x ↦ (1 - θ) * f₁ x + θ * f₂ x,
      (hf₁.const_mul (1 - θ)).add (hf₂.const_mul θ), fun x hx ↦ ?_, ?_⟩
    · have hfx := hlt x hx
      constructor <;> nlinarith
    · rw [intervalIntegral.integral_add (hf₁.const_mul (1 - θ)) (hf₂.const_mul θ),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      change (1 - θ) * I₁ + θ * I₂ = y
      have hne : I₂ - I₁ ≠ 0 := hdiff.ne'
      dsimp only [θ]
      field_simp [hne]
      ring

end RealIntervalMultifunctions

/-! ### Part 5: Reflection invariance and reciprocal harmonic change of variables -/

section HarmonicChangeOfVariables

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma intervalAumannIntegral_comp_one_sub_subset (F : ℝ → Set E) :
    intervalAumannIntegral (fun t : ℝ ↦ F (1 - t)) 0 1 ⊆ intervalAumannIntegral F 0 1 := by
  rintro y ⟨f, ⟨hf_int, hmem⟩, rfl⟩
  let g : ℝ → E := fun u ↦ f (1 - u)
  have hcont : ContinuousOn (fun t : ℝ ↦ 1 - t) (Icc 0 1) := by fun_prop
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
    intro t _
    convert (hasDerivAt_const (𝕜 := ℝ) t (1 : ℝ)).sub (hasDerivAt_id (𝕜 := ℝ) t) using 1
    · rfl
    · norm_num
  have hnonpos : ∀ t ∈ Ioo (0 : ℝ) 1, (-1 : ℝ) ≤ 0 := fun _ _ ↦ by norm_num
  have hg_smul_int : IntegrableOn (fun t : ℝ ↦ (-1 : ℝ) • g (1 - t)) (Icc 0 1) volume := by
    have hcongr : (fun t : ℝ ↦ (-1 : ℝ) • g (1 - t)) = fun t ↦ -f t := by
      ext t
      simp [g]
    rw [hcongr]
    exact hf_int.neg
  have hg_int : IntegrableOn g (Icc 0 1) volume := by
    have hiff := integrableOn_Icc_deriv_smul_iff_of_deriv_nonpos hcont hderiv hnonpos zero_le_one
      (g := g)
    simpa using hiff.mp hg_smul_int
  have hg_mem : ∀ u ∈ Icc (0 : ℝ) 1, g u ∈ F u := by
    intro u hu
    have h1u : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hu.2, sub_le_self 1 hu.1⟩
    simpa [g] using hmem (1 - u) h1u
  have hg_eq : (∫ u in Icc (0 : ℝ) 1, g u) = ∫ t in Icc (0 : ℝ) 1, f t := by
    have heq := integral_Icc_deriv_smul_of_deriv_nonpos hcont hderiv hnonpos zero_le_one (g := g)
    simp only [sub_self, sub_zero, neg_one_smul, integral_neg, neg_inj, g, sub_sub_cancel] at heq
    exact heq.symm
  exact ⟨g, ⟨hg_int, hg_mem⟩, hg_eq⟩

/-- Reflection invariance of the unit-interval Aumann integral under $t \mapsto 1 - t$:
$\int_0^1 F(1 - t)\,dt = \int_0^1 F(t)\,dt$. -/
theorem intervalAumannIntegral_comp_one_sub (F : ℝ → Set E) :
    intervalAumannIntegral (fun t : ℝ ↦ F (1 - t)) 0 1 = intervalAumannIntegral F 0 1 := by
  apply Subset.antisymm (intervalAumannIntegral_comp_one_sub_subset F)
  have h := intervalAumannIntegral_comp_one_sub_subset (fun t : ℝ ↦ F (1 - t))
  simpa [sub_sub_cancel] using h

private noncomputable def harmonicMap (a b t : ℝ) : ℝ := a * b / (t * a + (1 - t) * b)

private noncomputable def harmonicMapDeriv (a b t : ℝ) : ℝ :=
  a * b * (b - a) / (t * a + (1 - t) * b) ^ 2

private noncomputable def harmonicInv (a b x : ℝ) : ℝ := b * (x - a) / (x * (b - a))

private lemma harmonicDenom_pos {a b t : ℝ} (ha : 0 < a) (hab : a < b) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < t * a + (1 - t) * b := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hba : 0 < b - a := sub_pos.mpr hab
  have heq : t * a + (1 - t) * b = a + (1 - t) * (b - a) := by ring
  rw [heq]; positivity

private lemma harmonicMap_zero {a b : ℝ} (hb : 0 < b) : harmonicMap a b 0 = a := by
  unfold harmonicMap; field_simp [hb.ne']; ring

private lemma harmonicMap_one {a b : ℝ} (ha : 0 < a) : harmonicMap a b 1 = b := by
  unfold harmonicMap; field_simp [ha.ne']; ring

private lemma harmonicMap_mem_Icc {a b t : ℝ} (ha : 0 < a) (hab : a < b)
    (ht : t ∈ Icc (0 : ℝ) 1) : harmonicMap a b t ∈ Icc a b := by
  have hb : 0 < b := ha.trans hab
  have hd : 0 < t * a + (1 - t) * b := harmonicDenom_pos ha hab ht
  have hd_ge : a ≤ t * a + (1 - t) * b := by nlinarith [ht.2]
  have hd_le : t * a + (1 - t) * b ≤ b := by nlinarith [ht.1]
  unfold harmonicMap
  exact ⟨(le_div_iff₀ hd).mpr (by nlinarith), (div_le_iff₀ hd).mpr (by nlinarith)⟩

private lemma continuousOn_harmonicMap {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ContinuousOn (harmonicMap a b) (Icc 0 1) := by
  unfold harmonicMap
  exact continuousOn_const.div (by fun_prop) fun t ht ↦ (harmonicDenom_pos ha hab ht).ne'

private lemma hasDerivAt_harmonicMap {a b t : ℝ} (ha : 0 < a) (hab : a < b)
    (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt (harmonicMap a b) (harmonicMapDeriv a b t) t := by
  have hd_ne : t * a + (1 - t) * b ≠ 0 :=
    (harmonicDenom_pos ha hab (Ioo_subset_Icc_self ht)).ne'
  have hd_deriv : HasDerivAt (fun s : ℝ ↦ s * a + (1 - s) * b) (a - b) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s * a) (1 * a) t := (hasDerivAt_id t).mul_const a
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) * b) ((0 - 1) * b) t :=
      ((hasDerivAt_const (𝕜 := ℝ) t (1 : ℝ)).sub (hasDerivAt_id (𝕜 := ℝ) t)).mul_const b
    convert h1.add h2 using 1; ring
  unfold harmonicMap harmonicMapDeriv
  convert HasDerivAt.div (hasDerivAt_const (𝕜 := ℝ) t (a * b)) hd_deriv hd_ne using 1; ring

private lemma harmonicMapDeriv_nonneg {a b t : ℝ} (ha : 0 < a) (hab : a < b) :
    0 ≤ harmonicMapDeriv a b t := by
  have hb : 0 < b := ha.trans hab
  have hba : 0 < b - a := sub_pos.mpr hab
  unfold harmonicMapDeriv; positivity

private lemma harmonicInv_mem_Icc {a b x : ℝ} (ha : 0 < a) (hab : a < b) (hx : x ∈ Icc a b) :
    harmonicInv a b x ∈ Icc (0 : ℝ) 1 := by
  have hb : 0 < b := ha.trans hab
  have hx_pos : 0 < x := ha.trans_le hx.1
  have hba : 0 < b - a := sub_pos.mpr hab
  have hxa : 0 ≤ x - a := sub_nonneg.mpr hx.1
  unfold harmonicInv
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by nlinarith [hx.2])⟩

private lemma harmonicInv_comp_harmonicMap {a b t : ℝ} (ha : 0 < a) (hab : a < b)
    (ht : t ∈ Icc (0 : ℝ) 1) : harmonicInv a b (harmonicMap a b t) = t := by
  have hb : 0 < b := ha.trans hab
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hd : t * a + (1 - t) * b ≠ 0 := (harmonicDenom_pos ha hab ht).ne'
  unfold harmonicInv harmonicMap
  set d := t * a + (1 - t) * b
  field_simp [hd, hba, ha.ne', hb.ne']; dsimp only [d]; ring

private lemma harmonicMap_comp_harmonicInv {a b x : ℝ} (ha : 0 < a) (hab : a < b)
    (hx : x ∈ Icc a b) : harmonicMap a b (harmonicInv a b x) = x := by
  have hb : 0 < b := ha.trans hab
  have hx_ne : x ≠ 0 := (ha.trans_le hx.1).ne'
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hden : harmonicInv a b x * a + (1 - harmonicInv a b x) * b = a * b / x := by
    unfold harmonicInv; field_simp [hx_ne, hba]; ring
  unfold harmonicMap; rw [hden]; field_simp [hx_ne, ha.ne', hb.ne']

private lemma harmonicMapDeriv_mul_inv_sq {a b t : ℝ} (ha : 0 < a) (hab : a < b)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    harmonicMapDeriv a b t * ((harmonicMap a b t) ^ 2)⁻¹ = (b - a) / (a * b) := by
  have hb : 0 < b := ha.trans hab
  have hd : t * a + (1 - t) * b ≠ 0 := (harmonicDenom_pos ha hab ht).ne'
  have hd' : a * t + b * (1 - t) ≠ 0 := by linarith [harmonicDenom_pos ha hab ht]
  unfold harmonicMapDeriv harmonicMap
  field_simp [hd, hd', ha.ne', hb.ne']

/-- **Reciprocal harmonic change of variables for vector-valued Aumann integrals**: for any real
normed space $E$, $0 < a < b$, and set-valued map $F : \mathbb{R} \to \mathcal{P}(E)$,
$$\int_0^1 F\!\left(\frac{a b}{t a + (1 - t) b}\right) dt
  = \frac{a b}{b - a} \int_a^b x^{-2} F(x)\,dx.$$ -/
theorem intervalAumannIntegral_harmonic_change_of_variables {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (F : ℝ → Set E) :
    intervalAumannIntegral (fun t : ℝ ↦ F (a * b / (t * a + (1 - t) * b))) 0 1 =
      (a * b / (b - a)) • intervalAumannIntegral (fun x : ℝ ↦ (x ^ 2)⁻¹ • F x) a b := by
  have hb : 0 < b := ha.trans hab
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hab_ne : a * b ≠ 0 := (mul_pos ha hb).ne'
  have hba_ne : b - a ≠ 0 := hba_pos.ne'
  have hcont := continuousOn_harmonicMap ha hab
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (harmonicMap a b) (harmonicMapDeriv a b t) t :=
    fun t ht ↦ hasDerivAt_harmonicMap ha hab ht
  have hnonneg : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ harmonicMapDeriv a b t :=
    fun t _ ↦ harmonicMapDeriv_nonneg ha hab
  change intervalAumannIntegral (fun t : ℝ ↦ F (harmonicMap a b t)) 0 1 = _
  apply Subset.antisymm
  · rintro y ⟨f, ⟨hf_int, hf_mem⟩, rfl⟩
    let h : ℝ → E := fun x ↦ (x ^ 2)⁻¹ • f (harmonicInv a b x)
    have h_eqOn : EqOn (fun t ↦ harmonicMapDeriv a b t • h (harmonicMap a b t))
        (fun t ↦ ((b - a) / (a * b)) • f t) (Icc 0 1) := by
      intro t ht
      dsimp only [h]
      rw [harmonicInv_comp_harmonicMap ha hab ht, smul_smul, harmonicMapDeriv_mul_inv_sq ha hab ht]
    have hh_int : IntegrableOn h (Icc a b) volume := by
      have h_int_smul : IntegrableOn (fun t ↦ harmonicMapDeriv a b t • h (harmonicMap a b t))
          (Icc 0 1) volume :=
        IntegrableOn.congr_fun (hf_int.smul ((b - a) / (a * b))) h_eqOn.symm measurableSet_Icc
      have hiff := integrableOn_Icc_deriv_smul_iff_of_deriv_nonneg hcont hderiv hnonneg
        zero_le_one (g := h)
      rw [harmonicMap_zero hb, harmonicMap_one ha] at hiff
      exact hiff.mp h_int_smul
    have hh_mem : ∀ x ∈ Icc a b, h x ∈ (x ^ 2)⁻¹ • F x := by
      intro x hx
      have hτ := harmonicInv_mem_Icc ha hab hx
      have hmem_x : f (harmonicInv a b x) ∈ F (harmonicMap a b (harmonicInv a b x)) :=
        hf_mem (harmonicInv a b x) hτ
      rw [harmonicMap_comp_harmonicInv ha hab hx] at hmem_x
      exact smul_mem_smul_set hmem_x
    have hh_eq : (a * b / (b - a)) • (∫ x in Icc a b, h x) = ∫ t in Icc (0 : ℝ) 1, f t := by
      have heq := integral_Icc_deriv_smul_of_deriv_nonneg hcont hderiv hnonneg zero_le_one (g := h)
      rw [harmonicMap_zero hb, harmonicMap_one ha] at heq
      rw [← heq, setIntegral_congr_fun measurableSet_Icc h_eqOn, integral_smul, smul_smul]
      have hmul : a * b / (b - a) * ((b - a) / (a * b)) = 1 := by field_simp [hab_ne, hba_ne]
      rw [hmul, one_smul]
    exact ⟨∫ x in Icc a b, h x, ⟨h, ⟨hh_int, hh_mem⟩, rfl⟩, hh_eq⟩
  · rintro _ ⟨w, ⟨h, ⟨hh_int, hh_mem⟩, rfl⟩, rfl⟩
    let f : ℝ → E := fun t ↦ (harmonicMap a b t) ^ 2 • h (harmonicMap a b t)
    have hf_eqOn : EqOn (fun t ↦ ((b - a) / (a * b)) • f t)
        (fun t ↦ harmonicMapDeriv a b t • h (harmonicMap a b t)) (Icc 0 1) := by
      intro t ht
      dsimp only [f]
      rw [smul_smul]
      congr 1
      have hd : t * a + (1 - t) * b ≠ 0 := (harmonicDenom_pos ha hab ht).ne'
      unfold harmonicMap harmonicMapDeriv
      field_simp [hab_ne, hd]
    have h_deriv_int : IntegrableOn (fun t ↦ harmonicMapDeriv a b t • h (harmonicMap a b t))
        (Icc 0 1) volume := by
      have hiff := integrableOn_Icc_deriv_smul_iff_of_deriv_nonneg hcont hderiv hnonneg
        zero_le_one (g := h)
      rw [harmonicMap_zero hb, harmonicMap_one ha] at hiff
      exact hiff.mpr hh_int
    have hf_int : IntegrableOn f (Icc 0 1) volume := by
      have h_scaled : IntegrableOn (fun t ↦ ((b - a) / (a * b)) • f t) (Icc 0 1) volume :=
        IntegrableOn.congr_fun h_deriv_int hf_eqOn.symm measurableSet_Icc
      have hf_eq : EqOn f (fun t ↦ (a * b / (b - a)) • (((b - a) / (a * b)) • f t)) (Icc 0 1) := by
        intro t _
        dsimp only
        rw [smul_smul]
        have hmul : a * b / (b - a) * ((b - a) / (a * b)) = 1 := by field_simp [hab_ne, hba_ne]
        rw [hmul, one_smul]
      exact IntegrableOn.congr_fun (h_scaled.smul (a * b / (b - a))) hf_eq.symm measurableSet_Icc
    have hf_mem : ∀ t ∈ Icc (0 : ℝ) 1, f t ∈ F (harmonicMap a b t) := by
      intro t ht
      have hφt := harmonicMap_mem_Icc ha hab ht
      have hφt_sq_ne : (harmonicMap a b t) ^ 2 ≠ 0 := pow_ne_zero 2 (ha.trans_le hφt.1).ne'
      obtain ⟨u, hu, hux⟩ := mem_smul_set.mp (hh_mem (harmonicMap a b t) hφt)
      dsimp only [f]
      rw [← hux, smul_inv_smul₀ hφt_sq_ne]
      exact hu
    have hf_eq : (∫ t in Icc (0 : ℝ) 1, f t) = (a * b / (b - a)) • ∫ x in Icc a b, h x := by
      have heq := integral_Icc_deriv_smul_of_deriv_nonneg hcont hderiv hnonneg zero_le_one (g := h)
      rw [harmonicMap_zero hb, harmonicMap_one ha] at heq
      rw [← heq, ← setIntegral_congr_fun measurableSet_Icc hf_eqOn, integral_smul, smul_smul]
      have hmul : a * b / (b - a) * ((b - a) / (a * b)) = 1 := by field_simp [hab_ne, hba_ne]
      rw [hmul, one_smul]
    exact ⟨f, ⟨hf_int, hf_mem⟩, hf_eq⟩

/-- Symmetric form of the reciprocal harmonic change of variables under $t \mapsto 1 - t$: for
$0 < a < b$ and $F : \mathbb{R} \to \mathcal{P}(E)$,
$$\int_0^1 F\!\left(\frac{a b}{t b + (1 - t) a}\right) dt
  = \frac{a b}{b - a} \int_a^b x^{-2} F(x)\,dx.$$ -/
theorem intervalAumannIntegral_harmonic_change_of_variables_symm {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (F : ℝ → Set E) :
    intervalAumannIntegral (fun t : ℝ ↦ F (a * b / (t * b + (1 - t) * a))) 0 1 =
      (a * b / (b - a)) • intervalAumannIntegral (fun x : ℝ ↦ (x ^ 2)⁻¹ • F x) a b := by
  let G : ℝ → Set E := fun u ↦ F (a * b / (u * a + (1 - u) * b))
  have hfun : (fun t : ℝ ↦ F (a * b / (t * b + (1 - t) * a))) = fun t : ℝ ↦ G (1 - t) := by
    funext t
    dsimp only [G]
    congr 1
    ring
  rw [hfun, intervalAumannIntegral_comp_one_sub G,
    intervalAumannIntegral_harmonic_change_of_variables ha hab]

end HarmonicChangeOfVariables

/-! ### Part 6: Atomless Lyapunov convexification versus atomic Dirac witnesses -/

section Witnesses

/-- Over the atomless unit interval $[0, 1]$ equipped with Lebesgue measure, the Aumann integral of
the non-convex two-point multifunction $t \mapsto \{0, 1\}$ is the full closed interval $[0, 1]$. -/
theorem intervalAumannIntegral_pair_zero_one :
    intervalAumannIntegral (fun _ : ℝ ↦ ({(0 : ℝ), 1} : Set ℝ)) 0 1 = Icc 0 1 := by
  apply Subset.antisymm
  · have hsub : intervalAumannIntegral (fun _ : ℝ ↦ ({(0 : ℝ), 1} : Set ℝ)) 0 1 ⊆
        intervalAumannIntegral (fun _ : ℝ ↦ Icc (0 : ℝ) 1) 0 1 := by
      apply intervalAumannIntegral_mono
      rintro _ _ y (rfl | rfl)
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
    refine hsub.trans ?_
    rw [intervalAumannIntegral_Icc zero_le_one intervalIntegrable_const intervalIntegrable_const
      (fun _ _ ↦ zero_le_one)]
    simp
  · intro c hc
    let f : ℝ → ℝ := (Icc 0 c).indicator (fun _ ↦ (1 : ℝ))
    have hf_int : IntegrableOn f (Icc 0 1) volume := by
      have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 1) volume :=
        integrableOn_const isCompact_Icc.measure_lt_top.ne
      exact h1.indicator measurableSet_Icc
    have hf_mem : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ ({(0 : ℝ), 1} : Set ℝ) := by
      intro x _
      dsimp only [f]
      by_cases hx : x ∈ Icc 0 c
      · simp [hx]
      · simp [hx]
    have hf_eq : (∫ x in Icc (0 : ℝ) 1, f x) = c := by
      dsimp only [f]
      rw [setIntegral_indicator measurableSet_Icc,
        inter_eq_self_of_subset_right (Icc_subset_Icc_right hc.2), setIntegral_const,
        Real.volume_real_Icc_of_le hc.1, sub_zero, smul_eq_mul, mul_one]
    exact ⟨f, ⟨hf_int, hf_mem⟩, hf_eq⟩

/-- Over a Dirac point mass $\delta_a$ on a measurable singleton space $\Omega$ and a real Banach
space $E$, the Aumann integral of a multifunction $F : \Omega \to \mathcal{P}(E)$ with everywhere
nonempty fibers equals the fiber $F(a)$. -/
theorem aumannIntegral_dirac {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (a : Ω) {F : Ω → Set E}
    (hne : ∀ ω, (F ω).Nonempty) :
    aumannIntegral (Measure.dirac a) F = F a := by
  classical
  ext y
  rw [mem_aumannIntegral_iff]
  constructor
  · rintro ⟨f, ⟨_, hf_mem⟩, rfl⟩
    rw [integral_dirac]
    exact hf_mem a
  · intro hya
    let f : Ω → E := Function.update (fun ω ↦ (hne ω).some) a y
    refine ⟨f, ⟨integrable_dirac eNorm_lt_top, fun ω ↦ ?_⟩, ?_⟩
    · by_cases hω : ω = a
      · subst hω
        simpa [f] using hya
      · simp [f, hω, (hne ω).some_mem]
    · simp [f]

/-- Over a Dirac point mass $\delta_a$ on a measurable singleton space $\Omega$ and a real Banach
space $E$, the Aumann integral of any constant multifunction $\omega \mapsto S$ equals $S$. -/
theorem aumannIntegral_dirac_const {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (a : Ω) (S : Set E) :
    aumannIntegral (Measure.dirac a) (fun _ : Ω ↦ S) = S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact aumannIntegral_eq_empty_of_exists_eq_empty ⟨a, rfl⟩
  · exact aumannIntegral_dirac a (fun _ ↦ hne)

/-- Contrasting with `intervalAumannIntegral_pair_zero_one`, over the atomic Dirac measure
$\delta_0$ on $\mathbb{R}$, the Aumann integral of $x \mapsto \{0, 1\}$ is the discrete two-point
set $\{0, 1\}$. -/
theorem aumannIntegral_dirac_pair_zero_one :
    aumannIntegral (Measure.dirac (0 : ℝ)) (fun _ : ℝ ↦ ({(0 : ℝ), 1} : Set ℝ)) = {0, 1} :=
  aumannIntegral_dirac_const 0 {0, 1}

/-- Over an atomic measure such as $\delta_0$, the Aumann integral of a non-convex multifunction
need not be convex: $\int_{\mathbb{R}} \{0, 1\}\,d\delta_0 = \{0, 1\}$ fails to be convex in
$\mathbb{R}$. -/
theorem not_convex_aumannIntegral_dirac_pair_zero_one :
    ¬ Convex ℝ (aumannIntegral (Measure.dirac (0 : ℝ)) (fun _ : ℝ ↦ ({(0 : ℝ), 1} : Set ℝ))) := by
  rw [aumannIntegral_dirac_pair_zero_one]
  intro hconv
  have hmem : (2⁻¹ : ℝ) • (0 : ℝ) + (2⁻¹ : ℝ) • (1 : ℝ) ∈ ({(0 : ℝ), 1} : Set ℝ) :=
    hconv (Or.inl rfl) (Or.inr rfl) (by positivity) (by positivity) (by norm_num)
  norm_num at hmem

/-- Sharpness of $a < b$ in `intervalAumannIntegral_Ioo`: on a degenerate singleton interval
$[a, a]$ with $f_1(a) < f_2(a)$, $\int_a^a (f_1(x), f_2(x))\,dx = \{0\}$, whereas
$\bigl(\int_a^a f_1(x)\,dx,\, \int_a^a f_2(x)\,dx\bigr) = (0, 0) = \emptyset$. -/
theorem intervalAumannIntegral_Ioo_same {f₁ f₂ : ℝ → ℝ} {a : ℝ} (hlt : f₁ a < f₂ a) :
    intervalAumannIntegral (fun x ↦ Ioo (f₁ x) (f₂ x)) a a = {0} ∧
      Ioo (∫ x in a..a, f₁ x) (∫ x in a..a, f₂ x) = ∅ := by
  refine ⟨intervalAumannIntegral_same ⟨(f₁ a + f₂ a) / 2, by linarith, by linarith⟩, ?_⟩
  simp

end Witnesses

end MeasureTheory
