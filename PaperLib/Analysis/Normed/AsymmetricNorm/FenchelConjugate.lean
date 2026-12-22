module

public import PaperLib.Analysis.Normed.AsymmetricNorm.DualCone
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Data.EReal.Operations
import TauCeti.Data.EReal.Quantale

/-!
# Asymmetric Fenchel Conjugates, Preconjugates, and Right Cone Derivatives

This module develops convex conjugation and directional/Fréchet differentiation on normed cones
and asymmetrically normed real vector spaces:

1. **Properness and epigraph convexity (`PaperLib.Metric.IsProperEReal`,
   `PaperLib.Metric.IsEpigraphConvex`)**: properness of extended-real functionals
   $f : \alpha \to \overline{\mathbb{R}}$ (never taking $-\infty$ and finite somewhere),
   $\mathbb{R}_{\ge 0}$-epigraph convexity on cones, and equivalence with standard
   $\mathbb{R}$-epigraph convexity on real vector spaces
   (`PaperLib.Metric.isEpigraphConvex_iff_convex_real`).
2. **Asymmetric Fenchel conjugate and preconjugate (`PaperLib.Metric.AsymmetricNorm.fenchelConj`,
   `PaperLib.Metric.AsymmetricNorm.fenchelPreconj`)**: the dual-cone Fenchel transform
   $f^*(\varphi) = \sup_{x \in E} (\varphi(x) - f(x))$ for $\varphi \in \mathrm{DualCone}(p^*)$
   and preconjugate $g^*(x) = \sup_{\varphi \in \mathrm{DualCone}(p^*)} (\varphi(x) - g(\varphi))$,
   Fenchel–Young inequalities, the antitone Galois connection, biconjugate inequality
   $f^{**} \le f$, linear-shift and constant-shift formulas, and $\mathbb{R}_{\ge 0}$-epigraph
   convexity and lower semicontinuity of both $f^*$ and $g^*$
   (`PaperLib.Metric.AsymmetricNorm.isEpigraphConvex_fenchelConj`,
   `PaperLib.Metric.AsymmetricNorm.lowerSemicontinuous_fenchelConj`,
   `PaperLib.Metric.AsymmetricNorm.isEpigraphConvex_fenchelPreconj`,
   `PaperLib.Metric.AsymmetricNorm.lowerSemicontinuous_fenchelPreconj`).
3. **Continuous cone-linear functionals and right cone derivatives
   (`PaperLib.Metric.IsContinuousConeLinearReal`,
   `PaperLib.Metric.NormedCone.HasRightGateauxDerivAt`,
   `PaperLib.Metric.NormedCone.HasRightFrechetDerivAt`)**: characterization of continuous
   $\mathbb{R}_{\ge 0}$-linear functionals $L : X \to \mathbb{R}$ via two-sided cone-norm
   boundedness (`PaperLib.Metric.isContinuousConeLinearReal_iff_abs_bounded`), evaluation
   functionals on dual cones (`PaperLib.Metric.AsymmetricNorm.DualCone.evalConeLinear`),
   real-quotient characterization of right Gâteaux derivatives
   (`PaperLib.Metric.NormedCone.hasRightGateauxDerivAt_iff_real`), sphere-supremum
   characterization of right Fréchet derivatives
   (`PaperLib.Metric.NormedCone.hasRightFrechetDerivAt_iff_sphere_sup`), and uniqueness of right
   derivatives (`PaperLib.Metric.NormedCone.HasRightGateauxDerivAt.unique`,
   `PaperLib.Metric.NormedCone.HasRightFrechetDerivAt.unique`).
4. **Concrete witness on $\mathbb{R}_{\ge 0}$
   (`PaperLib.Metric.hasRightFrechetDerivAt_sq_nnrealNormedCone`)**: right Fréchet
   differentiability of $q \mapsto q^2$ on `PaperLib.Metric.nnrealNormedCone` with derivative
   $u \mapsto 2 x u$.

## Main definitions

- `PaperLib.Metric.IsProperEReal`, `PaperLib.Metric.IsEpigraphConvex`.
- `PaperLib.Metric.AsymmetricNorm.fenchelConj`, `PaperLib.Metric.AsymmetricNorm.fenchelPreconj`.
- `PaperLib.Metric.IsContinuousConeLinearReal`,
  `PaperLib.Metric.AsymmetricNorm.DualCone.evalConeLinear`.
- `PaperLib.Metric.NormedCone.HasRightGateauxDerivAt`,
  `PaperLib.Metric.NormedCone.HasRightFrechetDerivAt`,
  `PaperLib.Metric.NormedCone.HasRightFrechetDerivAt.of_real`.

## Main results

- `PaperLib.Metric.IsProperEReal.iInf_lt_top`, `PaperLib.Metric.IsProperEReal.of_iInf_ne_top`,
  `PaperLib.Metric.IsProperEReal.of_min_eq_iInf`,
  `PaperLib.Metric.isEpigraphConvex_iff_convex_real`, `PaperLib.Metric.IsEpigraphConvex.le_coe`,
  `PaperLib.Metric.IsEpigraphConvex.convex_dom`, `PaperLib.Metric.isEpigraphConvex_iSup`.
- `PaperLib.Metric.AsymmetricNorm.sub_le_fenchelConj`,
  `PaperLib.Metric.AsymmetricNorm.fenchelConj_le_iff`,
  `PaperLib.Metric.AsymmetricNorm.sub_le_fenchelPreconj`,
  `PaperLib.Metric.AsymmetricNorm.fenchelPreconj_le_iff`,
  `PaperLib.Metric.AsymmetricNorm.le_add_fenchelConj`,
  `PaperLib.Metric.AsymmetricNorm.le_toReal_add_toReal_fenchelConj`,
  `PaperLib.Metric.AsymmetricNorm.fenchelConj_le_iff_fenchelPreconj_le`,
  `PaperLib.Metric.AsymmetricNorm.fenchelConj_antitone`,
  `PaperLib.Metric.AsymmetricNorm.fenchelPreconj_antitone`,
  `PaperLib.Metric.AsymmetricNorm.fenchelPreconj_fenchelConj_le`,
  `PaperLib.Metric.AsymmetricNorm.fenchelConj_fenchelPreconj_fenchelConj`,
  `PaperLib.Metric.AsymmetricNorm.coe_add_le_fenchelPreconj_fenchelConj`,
  `PaperLib.Metric.AsymmetricNorm.fenchelConj_sub_linear`,
  `PaperLib.Metric.AsymmetricNorm.fenchelConj_add_const`,
  `PaperLib.Metric.AsymmetricNorm.fenchelPreconj_add_const`,
  `PaperLib.Metric.AsymmetricNorm.isEpigraphConvex_fenchelConj`,
  `PaperLib.Metric.AsymmetricNorm.lowerSemicontinuous_fenchelConj`,
  `PaperLib.Metric.AsymmetricNorm.isEpigraphConvex_fenchelPreconj`,
  `PaperLib.Metric.AsymmetricNorm.lowerSemicontinuous_fenchelPreconj`.
- `PaperLib.Metric.isContinuousConeLinearReal_iff_abs_bounded`,
  `PaperLib.Metric.AsymmetricNorm.isContinuousConeLinearReal_evalConeLinear`.
- `PaperLib.Metric.NormedCone.hasRightGateauxDerivAt_iff_real`,
  `PaperLib.Metric.NormedCone.HasRightGateauxDerivAt.unique`,
  `PaperLib.Metric.NormedCone.hasRightFrechetDerivAt_iff_sphere_sup`,
  `PaperLib.Metric.NormedCone.HasRightFrechetDerivAt.unique`,
  `PaperLib.Metric.IsEpigraphConvex.le_sub_of_hasRightGateauxDerivAt`.
- `PaperLib.Metric.hasRightFrechetDerivAt_sq_nnrealNormedCone`.

## References

- Ș. Cobzaș, *Functional Analysis in Asymmetric Normed Spaces*, Frontiers in Mathematics,
  Springer Basel, 2013, DOI: `10.1007/978-3-0348-0478-3`.
- L. M. García-Raffi, S. Romaguera, and E. A. Sánchez-Pérez, *The Dual Space of an Asymmetric
  Normed Linear Space*, Quaestiones Mathematicae (2003), DOI: `10.2989/16073600309486046`.
- S. Romaguera and M. Sanchis, *Properties of the normed cone of semi-Lipschitz functions*,
  Acta Math. Hungar. 108 (2005), 55–70, DOI: `10.1007/s10474-005-0208-9`.
* Jan Fischer, Jobst Ziebell, *Tikhonov Well-Posedness and Differentiability on Asymmetrically
  Normed Spaces*, arXiv:2504.00675 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set TopologicalSpace
open scoped BigOperators NNReal Topology

namespace PaperLib.Metric

/-! ### Properness and Epigraph Convexity on Cones and Vector Spaces -/

section ProperAndEpigraphConvex

/-- An extended-real function $f : \alpha \to \overline{\mathbb{R}}$ is *proper* if it never
attains $-\infty$ ($\forall x,\ f(x) \ne \bot$) and is finite (not $+\infty$) at some point
($\exists x,\ f(x) \ne \top$). -/
@[expose]
def IsProperEReal {α : Type*} (f : α → EReal) : Prop :=
  (∀ x, f x ≠ ⊥) ∧ ∃ x, f x ≠ ⊤

lemma isProperEReal_def {α : Type*} (f : α → EReal) :
    IsProperEReal f = ((∀ x, f x ≠ ⊥) ∧ ∃ x, f x ≠ ⊤) := rfl

lemma isProperEReal_iff {α : Type*} {f : α → EReal} :
    IsProperEReal f ↔ (∀ x, f x ≠ ⊥) ∧ ∃ x, f x ≠ ⊤ := Iff.rfl

/-- A proper extended-real function never takes the value $-\infty$. -/
theorem IsProperEReal.ne_bot {α : Type*} {f : α → EReal} (hf : IsProperEReal f) (x : α) :
    f x ≠ ⊥ :=
  hf.1 x

/-- A proper extended-real function is not identically $+\infty$. -/
theorem IsProperEReal.exists_ne_top {α : Type*} {f : α → EReal} (hf : IsProperEReal f) :
    ∃ x, f x ≠ ⊤ :=
  hf.2

/-- The global infimum of a proper extended-real function is strictly less than $+\infty$. -/
theorem IsProperEReal.iInf_lt_top {α : Type*} {f : α → EReal} (hf : IsProperEReal f) :
    (⨅ x, f x) < ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hf.exists_ne_top
  exact lt_of_le_of_lt (iInf_le f x₀) (lt_top_iff_ne_top.mpr hx₀)

/-- If $f : \alpha \to \overline{\mathbb{R}}$ never takes $-\infty$ and $\inf_{x} f(x) \ne \top$,
then $f$ is proper. -/
theorem IsProperEReal.of_iInf_ne_top {α : Type*} {f : α → EReal}
    (hbot : ∀ x, f x ≠ ⊥) (htop : (⨅ x, f x) ≠ ⊤) : IsProperEReal f := by
  refine ⟨hbot, ?_⟩
  by_contra! hall
  exact htop (iInf_eq_top.mpr hall)

/-- If $f : \alpha \to \overline{\mathbb{R}}$ never takes $-\infty$ and attains a finite global
minimum $f(x_0) = \inf_x f(x) \ne \top$, then $f$ is proper. -/
theorem IsProperEReal.of_min_eq_iInf {α : Type*} {f : α → EReal} {x₀ : α}
    (hbot : ∀ x, f x ≠ ⊥) (hmin : f x₀ = ⨅ x, f x) (htop : (⨅ x, f x) ≠ ⊤) :
    IsProperEReal f :=
  ⟨hbot, ⟨x₀, hmin.symm ▸ htop⟩⟩

/-- Epigraph convexity of an extended-real function $f : X \to \overline{\mathbb{R}}$ on an
$\mathbb{R}_{\ge 0}$-module $X$: the real epigraph $\{(x, r) \in X \times \mathbb{R} :
f(x) \le r\}$ is $\mathbb{R}_{\ge 0}$-convex. -/
@[expose]
def IsEpigraphConvex {X : Type*} [AddCommMonoid X] [Module ℝ≥0 X] (f : X → EReal) : Prop :=
  Convex ℝ≥0 {q : X × ℝ | f q.1 ≤ (q.2 : EReal)}

lemma isEpigraphConvex_def {X : Type*} [AddCommMonoid X] [Module ℝ≥0 X] (f : X → EReal) :
    IsEpigraphConvex f = Convex ℝ≥0 {q : X × ℝ | f q.1 ≤ (q.2 : EReal)} := rfl

lemma isEpigraphConvex_iff {X : Type*} [AddCommMonoid X] [Module ℝ≥0 X] {f : X → EReal} :
    IsEpigraphConvex f ↔ Convex ℝ≥0 {q : X × ℝ | f q.1 ≤ (q.2 : EReal)} := Iff.rfl

/-- On a real vector space $E$, $\mathbb{R}_{\ge 0}$-epigraph convexity coincides with standard
$\mathbb{R}$-convexity of the real epigraph $\{(x, r) \in E \times \mathbb{R} : f(x) \le r\}$. -/
theorem isEpigraphConvex_iff_convex_real {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → EReal) :
    IsEpigraphConvex f ↔ Convex ℝ {q : E × ℝ | f q.1 ≤ (q.2 : EReal)} := by
  refine ⟨fun h q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ ?_, fun h q₁ hq₁ q₂ hq₂ a b _ _ hab ↦ ?_⟩
  · let a' : ℝ≥0 := ⟨a, ha⟩
    let b' : ℝ≥0 := ⟨b, hb⟩
    have hab' : a' + b' = 1 := NNReal.eq hab
    have hmem := h hq₁ hq₂ a'.coe_nonneg b'.coe_nonneg hab'
    have hsmul : a' • q₁ + b' • q₂ = a • q₁ + b • q₂ := rfl
    rwa [hsmul] at hmem
  · have hab' : (a : ℝ) + (b : ℝ) = 1 := congrArg NNReal.toReal hab
    have hmem := h hq₁ hq₂ a.coe_nonneg b.coe_nonneg hab'
    have hsmul : (a : ℝ) • q₁ + (b : ℝ) • q₂ = a • q₁ + b • q₂ := rfl
    rwa [hsmul] at hmem

/-- An $\mathbb{R}_{\ge 0}$-epigraph-convex function $f : X \to \overline{\mathbb{R}}$ satisfies
the convex combination bound $f(a x + b y) \le a \, f(x) + b \, f(y)$ at finite points. -/
theorem IsEpigraphConvex.le_coe {X : Type*} [AddCommMonoid X] [Module ℝ≥0 X]
    {f : X → EReal} (hf : IsEpigraphConvex f) {x y : X} (hx : f x ≠ ⊤) (hy : f y ≠ ⊤)
    {a b : ℝ≥0} (hab : a + b = 1) :
    f (a • x + b • y) ≤ (((a : ℝ) * (f x).toReal + (b : ℝ) * (f y).toReal : ℝ) : EReal) := by
  simpa [NNReal.smul_def, smul_eq_mul] using hf (x := (x, (f x).toReal)) (y := (y, (f y).toReal))
    (EReal.le_coe_toReal hx) (EReal.le_coe_toReal hy) a.coe_nonneg b.coe_nonneg hab

/-- The effective domain $\{x \in X : f(x) \ne \top\}$ of an $\mathbb{R}_{\ge 0}$-epigraph-convex
function on an $\mathbb{R}_{\ge 0}$-module is $\mathbb{R}_{\ge 0}$-convex. -/
theorem IsEpigraphConvex.convex_dom {X : Type*} [AddCommMonoid X] [Module ℝ≥0 X]
    {f : X → EReal} (hf : IsEpigraphConvex f) :
    Convex ℝ≥0 {x : X | f x ≠ ⊤} := fun _ hx _ hy _ _ _ _ hab ↦
  ne_top_of_le_ne_top (EReal.coe_ne_top _) (hf.le_coe hx hy hab)

/-- The pointwise supremum of any family of $\mathbb{R}_{\ge 0}$-epigraph-convex functions is
$\mathbb{R}_{\ge 0}$-epigraph-convex. -/
theorem isEpigraphConvex_iSup {ι : Sort*} {X : Type*} [AddCommMonoid X] [Module ℝ≥0 X]
    {f : ι → X → EReal} (hf : ∀ i, IsEpigraphConvex (f i)) :
    IsEpigraphConvex (fun x ↦ ⨆ i, f i x) := by
  have hset : {q : X × ℝ | (⨆ i, f i q.1) ≤ (q.2 : EReal)} =
      ⋂ i, {q : X × ℝ | f i q.1 ≤ (q.2 : EReal)} := by
    ext q
    simp [iSup_le_iff]
  rw [isEpigraphConvex_def, hset]
  exact convex_iInter hf

end ProperAndEpigraphConvex

/-! ### Asymmetric Fenchel Conjugate and Preconjugate -/

section AsymmetricFenchel

namespace AsymmetricNorm

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The *asymmetric Fenchel conjugate* $f^* : \mathrm{DualCone}(p^*) \to \overline{\mathbb{R}}$
of $f : E \to \overline{\mathbb{R}}$ with respect to an asymmetric norm $p$, defined by
$f^*(\varphi) = \sup_{x \in E} (\varphi(x) - f(x))$. -/
@[expose]
noncomputable def fenchelConj (p : AsymmetricNorm E) (f : E → EReal) (φ : DualCone (conj p)) :
    EReal :=
  ⨆ x : E, ((φ x : EReal) - f x)

lemma fenchelConj_def (p : AsymmetricNorm E) (f : E → EReal) :
    fenchelConj p f = fun φ : DualCone (conj p) ↦ ⨆ x : E, ((φ x : EReal) - f x) := rfl

@[simp, grind =]
lemma fenchelConj_apply (p : AsymmetricNorm E) (f : E → EReal) (φ : DualCone (conj p)) :
    fenchelConj p f φ = ⨆ x : E, ((φ x : EReal) - f x) := rfl

/-- The *asymmetric Fenchel preconjugate* $g^* : E \to \overline{\mathbb{R}}$ of
$g : \mathrm{DualCone}(p^*) \to \overline{\mathbb{R}}$, defined by
$g^*(x) = \sup_{\varphi \in \mathrm{DualCone}(p^*)} (\varphi(x) - g(\varphi))$. -/
@[expose]
noncomputable def fenchelPreconj (p : AsymmetricNorm E) (g : DualCone (conj p) → EReal) (x : E) :
    EReal :=
  ⨆ φ : DualCone (conj p), ((φ x : EReal) - g φ)

lemma fenchelPreconj_def (p : AsymmetricNorm E) (g : DualCone (conj p) → EReal) :
    fenchelPreconj p g = fun x : E ↦ ⨆ φ : DualCone (conj p), ((φ x : EReal) - g φ) := rfl

@[simp, grind =]
lemma fenchelPreconj_apply (p : AsymmetricNorm E) (g : DualCone (conj p) → EReal) (x : E) :
    fenchelPreconj p g x = ⨆ φ : DualCone (conj p), ((φ x : EReal) - g φ) := rfl

/-- **Fenchel–Young inequality** (subtraction form): $\varphi(x) - f(x) \le f^*(\varphi)$ for all
$x \in E$ and $\varphi \in \mathrm{DualCone}(p^*)$, with no finiteness hypothesis. -/
theorem sub_le_fenchelConj (p : AsymmetricNorm E) (f : E → EReal) (x : E)
    (φ : DualCone (conj p)) :
    ((φ x : EReal) - f x) ≤ fenchelConj p f φ :=
  le_iSup (fun x' ↦ ((φ x' : EReal) - f x')) x

/-- Upper bound characterization for `AsymmetricNorm.fenchelConj`:
$f^*(\varphi) \le a \iff \forall x \in E,\ \varphi(x) - f(x) \le a$. -/
theorem fenchelConj_le_iff (p : AsymmetricNorm E) {f : E → EReal} {φ : DualCone (conj p)}
    {a : EReal} :
    fenchelConj p f φ ≤ a ↔ ∀ x : E, ((φ x : EReal) - f x) ≤ a :=
  iSup_le_iff

/-- A uniform upper bound on $\varphi(x) - f(x)$ bounds $f^*(\varphi)$. -/
theorem fenchelConj_le (p : AsymmetricNorm E) {f : E → EReal} {φ : DualCone (conj p)} {a : EReal}
    (h : ∀ x : E, ((φ x : EReal) - f x) ≤ a) : fenchelConj p f φ ≤ a :=
  iSup_le h

/-- **Preconjugate Fenchel–Young inequality**: $\varphi(x) - g(\varphi) \le g^*(x)$ for all
$x \in E$ and $\varphi \in \mathrm{DualCone}(p^*)$. -/
theorem sub_le_fenchelPreconj (p : AsymmetricNorm E) (g : DualCone (conj p) → EReal)
    (φ : DualCone (conj p)) (x : E) :
    ((φ x : EReal) - g φ) ≤ fenchelPreconj p g x :=
  le_iSup (fun φ' : DualCone (conj p) ↦ ((φ' x : EReal) - g φ')) φ

/-- Upper bound characterization for `AsymmetricNorm.fenchelPreconj`:
$g^*(x) \le a \iff \forall \varphi \in \mathrm{DualCone}(p^*),\ \varphi(x) - g(\varphi) \le a$. -/
theorem fenchelPreconj_le_iff (p : AsymmetricNorm E) {g : DualCone (conj p) → EReal} {x : E}
    {a : EReal} :
    fenchelPreconj p g x ≤ a ↔ ∀ φ : DualCone (conj p), ((φ x : EReal) - g φ) ≤ a :=
  iSup_le_iff

/-- A uniform upper bound on $\varphi(x) - g(\varphi)$ bounds $g^*(x)$. -/
theorem fenchelPreconj_le (p : AsymmetricNorm E) {g : DualCone (conj p) → EReal} {x : E}
    {a : EReal}
    (h : ∀ φ : DualCone (conj p), ((φ x : EReal) - g φ) ≤ a) : fenchelPreconj p g x ≤ a :=
  iSup_le h

/-- If $f$ takes the value $-\infty$ at some point, then $f^* \equiv \top$. -/
theorem fenchelConj_eq_top_of_eq_bot (p : AsymmetricNorm E) {f : E → EReal} {x : E}
    (hx : f x = ⊥) (φ : DualCone (conj p)) : fenchelConj p f φ = ⊤ :=
  top_le_iff.mp <| by
    have h := sub_le_fenchelConj p f x φ
    rwa [hx, EReal.coe_sub_bot] at h

/-- $f^*(\varphi) = \bot$ if and only if $f \equiv \top$. -/
theorem fenchelConj_eq_bot_iff (p : AsymmetricNorm E) (f : E → EReal) (φ : DualCone (conj p)) :
    fenchelConj p f φ = ⊥ ↔ ∀ x : E, f x = ⊤ := by
  simp only [fenchelConj_apply, iSup_eq_bot, sub_eq_add_neg, EReal.add_eq_bot_iff,
    EReal.coe_ne_bot, false_or, EReal.neg_eq_bot_iff]

/-- If $f$ is finite or $-\infty$ at some point, then $f^*(\varphi) \ne \bot$. -/
theorem fenchelConj_ne_bot (p : AsymmetricNorm E) {f : E → EReal} {x : E} (hx : f x ≠ ⊤)
    (φ : DualCone (conj p)) : fenchelConj p f φ ≠ ⊥ :=
  fun h ↦ hx ((fenchelConj_eq_bot_iff p f φ).mp h x)

/-- **Fenchel–Young inequality** (additive form): $\varphi(x) \le f(x) + f^*(\varphi)$ whenever
neither summand is $-\infty$. -/
theorem le_add_fenchelConj (p : AsymmetricNorm E) {f : E → EReal} {x : E} {φ : DualCone (conj p)}
    (hx : f x ≠ ⊥) (hφ : fenchelConj p f φ ≠ ⊥) :
    (φ x : EReal) ≤ f x + fenchelConj p f φ := by
  rcases eq_or_ne (f x) ⊤ with hx' | hx'
  · rw [hx', EReal.top_add_of_ne_bot hφ]
    exact le_top
  · rw [add_comm]
    exact (EReal.sub_le_iff_le_add (.inl hx) (.inl hx')).mp (sub_le_fenchelConj p f x φ)

/-- **Fenchel–Young inequality** for real representatives:
$\varphi(x) \le (f(x)).\mathrm{toReal} + (f^*(\varphi)).\mathrm{toReal}$ at finite points. -/
theorem le_toReal_add_toReal_fenchelConj (p : AsymmetricNorm E) {f : E → EReal} {x : E}
    {φ : DualCone (conj p)} (hx : f x ≠ ⊤) (hφ : fenchelConj p f φ ≠ ⊤) :
    φ x ≤ (f x).toReal + (fenchelConj p f φ).toReal := by
  have hbot : f x ≠ ⊥ := fun h ↦ hφ (fenchelConj_eq_top_of_eq_bot p h φ)
  have hne := fenchelConj_ne_bot p hx φ
  have h := le_add_fenchelConj p hbot hne
  rwa [← EReal.coe_toReal hx hbot, ← EReal.coe_toReal hφ hne, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at h

/-- The conjugate of the constant $\top$ is $\bot$. -/
theorem fenchelConj_top (p : AsymmetricNorm E) (φ : DualCone (conj p)) :
    fenchelConj p (⊤ : E → EReal) φ = ⊥ :=
  (fenchelConj_eq_bot_iff p _ φ).mpr fun _ ↦ rfl

/-- The conjugate of the constant $\bot$ is $\top$. -/
theorem fenchelConj_bot (p : AsymmetricNorm E) (φ : DualCone (conj p)) :
    fenchelConj p (⊥ : E → EReal) φ = ⊤ :=
  fenchelConj_eq_top_of_eq_bot p (x := 0) rfl φ

/-- The preconjugate of the constant $\top$ is $\bot$. -/
theorem fenchelPreconj_top (p : AsymmetricNorm E) (x : E) :
    fenchelPreconj p (⊤ : DualCone (conj p) → EReal) x = ⊥ := by
  simp only [fenchelPreconj_apply, Pi.top_apply, iSup_eq_bot, sub_eq_add_neg,
    EReal.add_eq_bot_iff, EReal.coe_ne_bot, false_or, EReal.neg_eq_bot_iff, implies_true]

/-- The preconjugate of the constant $\bot$ is $\top$. -/
theorem fenchelPreconj_bot (p : AsymmetricNorm E) (x : E) :
    fenchelPreconj p (⊥ : DualCone (conj p) → EReal) x = ⊤ :=
  top_le_iff.mp <| by
    have h := sub_le_fenchelPreconj p (⊥ : DualCone (conj p) → EReal) 0 x
    change ((0 : DualCone (conj p)) x : EReal) - ⊥ ≤
      fenchelPreconj p (⊥ : DualCone (conj p) → EReal) x at h
    rwa [EReal.coe_sub_bot] at h

/-- **Galois connection equivalence**: $f^* \le g \iff g^* \le f$ for all
$f : E \to \overline{\mathbb{R}}$ and $g : \mathrm{DualCone}(p^*) \to \overline{\mathbb{R}}$. -/
theorem fenchelConj_le_iff_fenchelPreconj_le (p : AsymmetricNorm E) {f : E → EReal}
    {g : DualCone (conj p) → EReal} :
    fenchelConj p f ≤ g ↔ fenchelPreconj p g ≤ f := by
  refine ⟨fun h x ↦ fenchelPreconj_le p fun φ ↦ ?_, fun h φ ↦ fenchelConj_le p fun x ↦ ?_⟩
  · exact EReal.coe_sub_le_comm.mp ((sub_le_fenchelConj p f x φ).trans (h φ))
  · exact EReal.coe_sub_le_comm.mp ((sub_le_fenchelPreconj p g φ x).trans (h x))

/-- The asymmetric Fenchel conjugate is antitone: $f_1 \le f_2 \implies f_2^* \le f_1^*$. -/
theorem fenchelConj_antitone (p : AsymmetricNorm E) : Antitone (fenchelConj p) :=
  fun f₁ _ hle φ ↦ fenchelConj_le p fun x ↦
    (EReal.sub_le_sub le_rfl (hle x)).trans (sub_le_fenchelConj p f₁ x φ)

/-- The asymmetric Fenchel preconjugate is antitone: $g_1 \le g_2 \implies g_2^* \le g_1^*$. -/
theorem fenchelPreconj_antitone (p : AsymmetricNorm E) : Antitone (fenchelPreconj p) :=
  fun g₁ _ hle x ↦ fenchelPreconj_le p fun φ ↦
    (EReal.sub_le_sub le_rfl (hle φ)).trans (sub_le_fenchelPreconj p g₁ φ x)

/-- **Biconjugate inequality**: $f^{**} \le f$ for every $f : E \to \overline{\mathbb{R}}$. -/
theorem fenchelPreconj_fenchelConj_le (p : AsymmetricNorm E) (f : E → EReal) :
    fenchelPreconj p (fenchelConj p f) ≤ f :=
  (fenchelConj_le_iff_fenchelPreconj_le p (f := f) (g := fenchelConj p f)).mp le_rfl

/-- **Triple-conjugate identity**: $f^{***} = f^*$ for every $f : E \to \overline{\mathbb{R}}$. -/
theorem fenchelConj_fenchelPreconj_fenchelConj (p : AsymmetricNorm E) (f : E → EReal) :
    fenchelConj p (fenchelPreconj p (fenchelConj p f)) = fenchelConj p f :=
  le_antisymm
    ((fenchelConj_le_iff_fenchelPreconj_le p
      (f := fenchelPreconj p (fenchelConj p f)) (g := fenchelConj p f)).mpr le_rfl)
    (fenchelConj_antitone p (fenchelPreconj_fenchelConj_le p f))

/-- Every $\tau_p$-lower semicontinuous affine minorant $x \mapsto \varphi(x) + c$
($\varphi \in \mathrm{DualCone}(p^*)$, $c \in \mathbb{R}$) of $f$ lies below the biconjugate
$f^{**}$. -/
theorem coe_add_le_fenchelPreconj_fenchelConj (p : AsymmetricNorm E) {f : E → EReal}
    {φ : DualCone (conj p)} {c : ℝ} (h : ∀ x : E, ((φ x + c : ℝ) : EReal) ≤ f x) (x : E) :
    ((φ x + c : ℝ) : EReal) ≤ fenchelPreconj p (fenchelConj p f) x := by
  have hφ : fenchelConj p f φ ≤ ((-c : ℝ) : EReal) := fenchelConj_le p fun x' ↦ by
    rw [EReal.coe_sub_le_comm, ← EReal.coe_sub, sub_neg_eq_add]
    exact h x'
  refine le_trans ?_ (sub_le_fenchelPreconj p (fenchelConj p f) φ x)
  rw [← sub_neg_eq_add, EReal.coe_sub]
  exact EReal.sub_le_sub le_rfl hφ

/-- Subtracting a dual-cone functional $\varphi \in \mathrm{DualCone}(p^*)$ translates the conjugate
argument: $(f - \varphi)^*(\psi) = f^*(\varphi + \psi)$ for all
$\varphi, \psi \in \mathrm{DualCone}(p^*)$. -/
theorem fenchelConj_sub_linear (p : AsymmetricNorm E) (f : E → EReal)
    (φ ψ : DualCone (conj p)) :
    fenchelConj p (fun x ↦ f x - (φ x : EReal)) ψ = fenchelConj p f (φ + ψ) := by
  simp only [fenchelConj_apply]
  refine iSup_congr fun x ↦ ?_
  rw [DualCone.add_apply]
  generalize f x = z
  induction z with
  | bot => simp
  | coe s =>
    rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    ring
  | top => simp

/-- Adding a real constant $r$ to $f$ subtracts $r$ from the asymmetric Fenchel conjugate:
$(f + r)^*(\varphi) = f^*(\varphi) - r$. -/
theorem fenchelConj_add_const (p : AsymmetricNorm E) (f : E → EReal) (r : ℝ)
    (φ : DualCone (conj p)) :
    fenchelConj p (fun x ↦ f x + (r : EReal)) φ = fenchelConj p f φ - (r : EReal) := by
  simp only [fenchelConj_apply]
  conv_rhs => rw [sub_eq_add_neg, AddQuantale.iSup_add_distrib]
  exact iSup_congr fun x ↦ (EReal.coe_sub_add_coe (f x) (φ x) r).trans (sub_eq_add_neg _ _)

/-- Adding a real constant $r$ to $g$ subtracts $r$ from the asymmetric Fenchel preconjugate:
$(g + r)^*(x) = g^*(x) - r$. -/
theorem fenchelPreconj_add_const (p : AsymmetricNorm E) (g : DualCone (conj p) → EReal) (r : ℝ)
    (x : E) :
    fenchelPreconj p (fun φ ↦ g φ + (r : EReal)) x = fenchelPreconj p g x - (r : EReal) := by
  simp only [fenchelPreconj_apply]
  conv_rhs => rw [sub_eq_add_neg, AddQuantale.iSup_add_distrib]
  exact iSup_congr fun φ ↦ (EReal.coe_sub_add_coe (g φ) (φ x) r).trans (sub_eq_add_neg _ _)

/-- The asymmetric Fenchel conjugate $f^*$ has $\mathbb{R}_{\ge 0}$-convex real epigraph on
$\mathrm{DualCone}(p^*)$ for every $f : E \to \overline{\mathbb{R}}$. -/
theorem isEpigraphConvex_fenchelConj (p : AsymmetricNorm E) (f : E → EReal) :
    IsEpigraphConvex (fenchelConj p f) := by
  have hset : {q : DualCone (conj p) × ℝ | fenchelConj p f q.1 ≤ (q.2 : EReal)} =
      ⋂ x : E, {q : DualCone (conj p) × ℝ | ((q.1 x - q.2 : ℝ) : EReal) ≤ f x} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, fenchelConj_le_iff, EReal.coe_sub,
      EReal.coe_sub_le_comm]
  rw [isEpigraphConvex_def, hset]
  refine convex_iInter fun x ↦ ?_
  generalize f x = z
  induction z with
  | bot =>
    simp only [le_bot_iff, EReal.coe_ne_bot, Set.ofPred_false]
    exact convex_empty
  | coe s =>
    simp only [EReal.coe_le_coe_iff]
    rintro ⟨φ₁, r₁⟩ h₁ ⟨φ₂, r₂⟩ h₂ a b _ _ hab
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      DualCone.add_apply, DualCone.smul_apply] at h₁ h₂ ⊢
    have hab' : (a : ℝ) + (b : ℝ) = 1 := congrArg NNReal.toReal hab
    calc (a : ℝ) * φ₁ x + (b : ℝ) * φ₂ x - ((a : ℝ) * r₁ + (b : ℝ) * r₂)
        = (a : ℝ) * (φ₁ x - r₁) + (b : ℝ) * (φ₂ x - r₂) := by ring
      _ ≤ (a : ℝ) * s + (b : ℝ) * s := by gcongr
      _ = ((a : ℝ) + (b : ℝ)) * s := by ring
      _ = s := by rw [hab', one_mul]
  | top =>
    simp only [le_top, Set.ofPred_true]
    exact convex_univ

/-- The asymmetric Fenchel conjugate $f^*$ is lower semicontinuous on $\mathrm{DualCone}(p^*)$
with respect to the forward dual-cone topology `(dualConeNorm (conj p)).toTopologicalSpace`. -/
theorem lowerSemicontinuous_fenchelConj (p : AsymmetricNorm E) (f : E → EReal) :
    @LowerSemicontinuous (DualCone (conj p)) EReal (dualConeNorm (conj p)).toTopologicalSpace _
      (fenchelConj p f) := by
  let _ : TopologicalSpace (DualCone (conj p)) := (dualConeNorm (conj p)).toTopologicalSpace
  refine lowerSemicontinuous_iSup fun x ↦ ?_
  simpa only [sub_eq_add_neg, Function.comp_def] using EReal.lowerSemicontinuous_add.comp
    ((continuous_coe_real_ereal.comp (continuous_eval_dualCone_conj p x)).prodMk
      (continuous_const (y := -f x)))

/-- The asymmetric Fenchel preconjugate $g^*$ has $\mathbb{R}_{\ge 0}$-convex (and hence
$\mathbb{R}$-convex) real epigraph on $E$ for every
$g : \mathrm{DualCone}(p^*) \to \overline{\mathbb{R}}$. -/
theorem isEpigraphConvex_fenchelPreconj (p : AsymmetricNorm E) (g : DualCone (conj p) → EReal) :
    IsEpigraphConvex (fenchelPreconj p g) := by
  have hset : {q : E × ℝ | fenchelPreconj p g q.1 ≤ (q.2 : EReal)} =
      ⋂ φ : DualCone (conj p), {q : E × ℝ | ((φ q.1 - q.2 : ℝ) : EReal) ≤ g φ} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, fenchelPreconj_le_iff, EReal.coe_sub,
      EReal.coe_sub_le_comm]
  rw [isEpigraphConvex_def, hset]
  refine convex_iInter fun φ ↦ ?_
  generalize g φ = z
  induction z with
  | bot =>
    simp only [le_bot_iff, EReal.coe_ne_bot, Set.ofPred_false]
    exact convex_empty
  | coe s =>
    simp only [EReal.coe_le_coe_iff]
    rintro ⟨x₁, r₁⟩ h₁ ⟨x₂, r₂⟩ h₂ a b _ _ hab
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      NNReal.smul_def, smul_eq_mul, φ.map_add, φ.map_smul] at h₁ h₂ ⊢
    have hab' : (a : ℝ) + (b : ℝ) = 1 := congrArg NNReal.toReal hab
    calc (a : ℝ) * φ x₁ + (b : ℝ) * φ x₂ - ((a : ℝ) * r₁ + (b : ℝ) * r₂)
        = (a : ℝ) * (φ x₁ - r₁) + (b : ℝ) * (φ x₂ - r₂) := by ring
      _ ≤ (a : ℝ) * s + (b : ℝ) * s := by gcongr
      _ = ((a : ℝ) + (b : ℝ)) * s := by ring
      _ = s := by rw [hab', one_mul]
  | top =>
    simp only [le_top, Set.ofPred_true]
    exact convex_univ

private lemma lowerSemicontinuous_eval_dualCone_conj (p : AsymmetricNorm E)
    (φ : DualCone (conj p)) :
    @LowerSemicontinuous E ℝ (toTopologicalSpace p) _ (fun x : E ↦ φ x) := by
  let _ : TopologicalSpace E := toTopologicalSpace p
  let ψ : DualCone p := (DualCone.negEquiv p).symm φ
  have husc : UpperSemicontinuous (fun x : E ↦ ψ x) :=
    (mem_dualCone_iff_upperSemicontinuous p ψ.toLinearMap).mpr ψ.bounded
  have hneg : (fun x : E ↦ φ x) = (fun x : E ↦ -ψ x) := by
    ext x
    change φ x = -(-φ x)
    ring
  rw [hneg]
  exact husc.neg

/-- The asymmetric Fenchel preconjugate $g^*$ is lower semicontinuous on $E$ with respect to the
forward asymmetric-norm topology `AsymmetricNorm.toTopologicalSpace p`. -/
theorem lowerSemicontinuous_fenchelPreconj (p : AsymmetricNorm E) (g : DualCone (conj p) → EReal) :
    @LowerSemicontinuous E EReal (toTopologicalSpace p) _ (fenchelPreconj p g) := by
  let _ : TopologicalSpace E := toTopologicalSpace p
  refine lowerSemicontinuous_iSup fun φ ↦ ?_
  generalize g φ = z
  induction z with
  | bot =>
    simp only [EReal.coe_sub_bot]
    exact lowerSemicontinuous_const
  | top =>
    have hbot : (fun x : E ↦ (φ x : EReal) - ⊤) = fun _ ↦ ⊥ := by
      ext x
      simp [sub_eq_add_neg]
    rw [hbot]
    exact lowerSemicontinuous_const
  | coe c =>
    intro x b hb
    dsimp only at hb ⊢
    induction b with
    | bot =>
      refine Eventually.of_forall fun x' ↦ ?_
      rw [← EReal.coe_sub]
      exact EReal.bot_lt_coe _
    | top => exact absurd hb (not_lt_of_ge le_top)
    | coe r =>
      rw [← EReal.coe_sub] at hb
      have hrc : r < φ x - c := EReal.coe_lt_coe_iff.mp hb
      have hlsc := lowerSemicontinuous_eval_dualCone_conj p φ x (r + c) (by linarith)
      refine hlsc.mono fun x' hx' ↦ ?_
      rw [← EReal.coe_sub]
      exact EReal.coe_lt_coe_iff.mpr (by linarith)

end AsymmetricNorm

end AsymmetricFenchel

/-! ### Continuous Cone-Linear Functionals and Right Cone Derivatives -/

section ConeDerivatives

/-- A real-valued functional $L : X \to \mathbb{R}$ on a normed cone $(X, p)$ is *continuous
cone-linear* if it is additive, $\mathbb{R}_{\ge 0}$-homogeneous, and continuous from
$(X, \tau_p)$ to $\mathbb{R}$. -/
def IsContinuousConeLinearReal {X : Type*} [AddCommMonoid X] [Module ℝ≥0 X]
    (p : NormedCone X) (L : X → ℝ) : Prop :=
  (∀ u v, L (u + v) = L u + L v) ∧
    (∀ (r : ℝ≥0) u, L (r • u) = (r : ℝ) * L u) ∧
    @Continuous X ℝ p.toTopologicalSpace inferInstance L

theorem isContinuousConeLinearReal_iff {X : Type*} [AddCommMonoid X] [Module ℝ≥0 X]
    {p : NormedCone X} {L : X → ℝ} :
    IsContinuousConeLinearReal p L ↔
      (∀ u v, L (u + v) = L u + L v) ∧
      (∀ (r : ℝ≥0) u, L (r • u) = (r : ℝ) * L u) ∧
      @Continuous X ℝ p.toTopologicalSpace inferInstance L := Iff.rfl

theorem IsContinuousConeLinearReal.map_add {X : Type*} [AddCommMonoid X] [Module ℝ≥0 X]
    {p : NormedCone X} {L : X → ℝ} (hL : IsContinuousConeLinearReal p L) (u v : X) :
    L (u + v) = L u + L v :=
  hL.1 u v

theorem IsContinuousConeLinearReal.map_smul {X : Type*} [AddCommMonoid X] [Module ℝ≥0 X]
    {p : NormedCone X} {L : X → ℝ} (hL : IsContinuousConeLinearReal p L) (r : ℝ≥0) (u : X) :
    L (r • u) = (r : ℝ) * L u :=
  hL.2.1 r u

theorem IsContinuousConeLinearReal.map_zero {X : Type*} [AddCommMonoid X] [Module ℝ≥0 X]
    {p : NormedCone X} {L : X → ℝ} (hL : IsContinuousConeLinearReal p L) :
    L 0 = 0 := by
  simpa using hL.map_smul 0 0

theorem IsContinuousConeLinearReal.continuous {X : Type*} [AddCommMonoid X] [Module ℝ≥0 X]
    {p : NormedCone X} {L : X → ℝ} (hL : IsContinuousConeLinearReal p L) :
    @Continuous X ℝ p.toTopologicalSpace inferInstance L :=
  hL.2.2

/-- Characterization of continuous real-valued cone-linear functionals on $(X, p)$ via two-sided
cone-norm boundedness $\exists C \ge 0,\ \forall u \in X,\ |L(u)| \le C \, p(u)$. -/
theorem isContinuousConeLinearReal_iff_abs_bounded {X : Type*} [AddCommMonoid X] [Module ℝ≥0 X]
    (p : NormedCone X) (L : X → ℝ) :
    IsContinuousConeLinearReal p L ↔
      (∀ u v, L (u + v) = L u + L v) ∧
      (∀ (r : ℝ≥0) u, L (r • u) = (r : ℝ) * L u) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u : X, |L u| ≤ C * p u := by
  let _ : TopologicalSpace X := p.toTopologicalSpace
  have : FirstCountableTopology X := p.firstCountableTopology
  refine ⟨fun hL ↦ ⟨hL.map_add, hL.map_smul, ?_⟩, fun ⟨hadd, hsmul, C, hC, hbound⟩ ↦ ?_⟩
  · have hnhds : ∀ᶠ z in nhds (0 : X), |L z| < 1 := by
      have h0 : L 0 = 0 := hL.map_zero
      have hcont : ∀ᶠ z in nhds (0 : X), L z ∈ _root_.Metric.ball (L 0) 1 :=
        continuousAt_def.mp (hL.continuous.continuousAt (x := 0))
          (_root_.Metric.ball (L 0) 1) (_root_.Metric.ball_mem_nhds (L 0) zero_lt_one)
      refine hcont.mono fun z hz ↦ ?_
      rw [_root_.Metric.mem_ball, Real.dist_eq, h0, sub_zero] at hz
      exact hz
    obtain ⟨r, hr, hball⟩ := p.mem_nhds_iff.mp hnhds
    refine ⟨2 / r, by positivity, fun u ↦ ?_⟩
    rcases eq_or_lt_of_le (p.nonneg u) with hpu0 | hpu
    · have hu0 : u = 0 := p.eq_zero_of_eq_zero hpu0.symm
      simp [hu0, hL.map_zero]
    · let c : ℝ≥0 := (1 / (2 * p u)).toNNReal
      have hc : (c : ℝ) = 1 / (2 * p u) := Real.coe_toNNReal _ (by positivity)
      have hpcu : p (c • u) < 1 := by
        rw [p.map_smul_of_nonneg, hc]
        have hmul : 1 / (2 * p u) * p u = 1 / 2 := by
          field_simp [hpu.ne']
        linarith
      have hlt1 : |L (r.toNNReal • (c • u))| < 1 :=
        hball (p.mem_coneBall_iff.mpr ⟨hr, c • u, hpcu, (zero_add _).symm⟩)
      rw [hL.map_smul, hL.map_smul, abs_mul, abs_mul, abs_of_nonneg (NNReal.coe_nonneg _),
        abs_of_nonneg c.coe_nonneg, Real.coe_toNNReal r hr.le, hc] at hlt1
      have hmul : r * (1 / (2 * p u) * |L u|) = (r * |L u|) / (2 * p u) := by ring
      rw [hmul, div_lt_one (by positivity)] at hlt1
      have hle1 : |L u| ≤ (2 * p u) / r := (le_div_iff₀ hr).mpr (by linarith)
      calc |L u| ≤ (2 * p u) / r := hle1
        _ = (2 / r) * p u := by ring
  · refine ⟨hadd, hsmul, ?_⟩
    rw [continuous_iff_seqContinuous]
    intro u x hu
    rw [_root_.Metric.tendsto_nhds]
    intro ε hε
    have hC1 : 0 < C + 1 := by linarith
    let r : ℝ := ε / (C + 1)
    have hr : 0 < r := div_pos hε hC1
    refine ((p.tendsto_nhds_iff.mp hu) r hr).mono fun n hn ↦ ?_
    obtain ⟨_, v, hpv, heq⟩ := p.mem_coneBall_iff.mp hn
    have hdiff : L (u n) - L x = (r.toNNReal : ℝ) * L v := by
      rw [heq, hadd, hsmul]
      ring
    rw [Real.dist_eq, Function.comp_apply, hdiff, abs_mul, abs_of_nonneg (NNReal.coe_nonneg _),
      Real.coe_toNNReal r hr.le]
    calc r * |L v| ≤ r * (C * p v) := mul_le_mul_of_nonneg_left (hbound v) hr.le
      _ ≤ r * (C * 1) := by gcongr
      _ < r * (C + 1) := mul_lt_mul_of_pos_left (by linarith) hr
      _ = ε := div_mul_cancel₀ ε hC1.ne'

/-- Point evaluation $\varphi \mapsto \varphi(x)$ viewed as a real-valued cone-linear functional
on $\mathrm{DualCone}(p)$. -/
def AsymmetricNorm.DualCone.evalConeLinear {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : AsymmetricNorm E) (x : E) : AsymmetricNorm.DualCone p → ℝ :=
  fun φ ↦ φ x

/-- Point evaluation `AsymmetricNorm.DualCone.evalConeLinear p x` is a continuous real-valued
cone-linear functional on `(DualCone p, dualConeNorm p)`. -/
theorem AsymmetricNorm.isContinuousConeLinearReal_evalConeLinear {E : Type*} [AddCommGroup E]
    [Module ℝ E] (p : AsymmetricNorm E) (x : E) :
    IsContinuousConeLinearReal (dualConeNorm p)
      (AsymmetricNorm.DualCone.evalConeLinear p x) :=
  ⟨fun φ ψ ↦ AsymmetricNorm.DualCone.add_apply φ ψ x,
   fun r φ ↦ AsymmetricNorm.DualCone.smul_apply r φ x,
   AsymmetricNorm.continuous_eval_dualCone p x⟩

namespace NormedCone

variable {X : Type*} [AddCommMonoid X] [Module ℝ≥0 X]

/-- **Right Gâteaux derivative** of $f : X \to \overline{\mathbb{R}}$ at $x \in X$ on a normed
cone $(X, p)$: $f(x)$ is finite ($f(x) \ne \bot, \top$), $L : X \to \mathbb{R}$ is continuous
cone-linear, and for every direction $y \in X$,
$\lim_{t \downarrow 0} t^{-1}\bigl(f(x + t y) - f(x) - t\,L(y)\bigr) = 0$ in
$\overline{\mathbb{R}}$. -/
def HasRightGateauxDerivAt (p : NormedCone X) (f : X → EReal) (x : X) (L : X → ℝ) : Prop :=
  f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ IsContinuousConeLinearReal p L ∧
    ∀ y : X, Filter.Tendsto
      (fun t : ℝ ↦
        ((t⁻¹ : ℝ) : EReal) * (f (x + t.toNNReal • y) - f x - ((t * L y : ℝ) : EReal)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 : EReal))

theorem HasRightGateauxDerivAt.ne_bot {p : NormedCone X} {f : X → EReal} {x : X} {L : X → ℝ}
    (h : HasRightGateauxDerivAt p f x L) : f x ≠ ⊥ := h.1

theorem HasRightGateauxDerivAt.ne_top {p : NormedCone X} {f : X → EReal} {x : X} {L : X → ℝ}
    (h : HasRightGateauxDerivAt p f x L) : f x ≠ ⊤ := h.2.1

theorem HasRightGateauxDerivAt.isContinuousConeLinearReal {p : NormedCone X} {f : X → EReal}
    {x : X} {L : X → ℝ} (h : HasRightGateauxDerivAt p f x L) :
    IsContinuousConeLinearReal p L := h.2.2.1

private lemma tendsto_zero_ereal_iff_Ioo {α : Type*} {l : Filter α} {g : α → EReal} :
    Filter.Tendsto g l (nhds (0 : EReal)) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ a in l, ((-ε : ℝ) : EReal) < g a ∧ g a < ((ε : ℝ) : EReal) := by
  refine ⟨fun h ε hε ↦ ?_, fun h ↦ ?_⟩
  · have hmem : Set.Ioo ((-ε : ℝ) : EReal) ((ε : ℝ) : EReal) ∈ nhds (0 : EReal) :=
      Ioo_mem_nhds (EReal.coe_lt_coe_iff.mpr (by linarith)) (EReal.coe_lt_coe_iff.mpr hε)
    exact h hmem
  · rw [tendsto_order]
    refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
    · induction b with
      | bot =>
        refine (h 1 zero_lt_one).mono fun _ ha ↦ ?_
        exact lt_of_lt_of_le (EReal.bot_lt_coe (-1)) ha.1.le
      | coe r =>
        have hr : r < 0 := EReal.coe_lt_coe_iff.mp hb
        refine (h (-r) (by linarith)).mono fun a ha ↦ ?_
        have hneg : ((-(-r) : ℝ) : EReal) = (r : EReal) := by simp
        exact hneg ▸ ha.1
      | top => exact absurd hb (not_lt_of_ge le_top)
    · induction b with
      | bot => exact absurd hb (not_lt_of_ge bot_le)
      | coe r =>
        have hr : 0 < r := EReal.coe_lt_coe_iff.mp hb
        exact (h r hr).mono fun _ ha ↦ ha.2
      | top =>
        refine (h 1 zero_lt_one).mono fun _ ha ↦ ?_
        exact lt_of_le_of_lt ha.2.le (EReal.coe_lt_top 1)

private lemma coe_max_ereal (a b : ℝ) :
    max (a : EReal) (b : EReal) = ((max a b : ℝ) : EReal) := by
  rcases le_total a b with h | h
  · simp [max_eq_right h, max_eq_right (EReal.coe_le_coe_iff.mpr h)]
  · simp [max_eq_left h, max_eq_left (EReal.coe_le_coe_iff.mpr h)]

/-- Real-valued $\varepsilon$-$\delta$ characterization of `NormedCone.HasRightGateauxDerivAt`,
avoiding extended-real arithmetic: $f(x) = r \in \mathbb{R}$, $L$ is continuous cone-linear, and
for every $y \in X$ and $\varepsilon > 0$ there exists $\delta > 0$ such that for $0 < t < \delta$,
$f(x + t y) = s \in \mathbb{R}$ is finite with $|s - r - t\,L(y)| \le \varepsilon\,t$. -/
theorem hasRightGateauxDerivAt_iff_real (p : NormedCone X) (f : X → EReal) (x : X) (L : X → ℝ) :
    HasRightGateauxDerivAt p f x L ↔
      ∃ r : ℝ, f x = (r : EReal) ∧ IsContinuousConeLinearReal p L ∧
        ∀ y : X, ∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ →
          ∃ s : ℝ, f (x + t.toNNReal • y) = (s : EReal) ∧ |s - r - t * L y| ≤ ε * t := by
  refine ⟨fun h ↦ ?_, fun ⟨r, hfx, hL, hdiff⟩ ↦ ?_⟩
  · refine ⟨(f x).toReal, (EReal.coe_toReal h.ne_top h.ne_bot).symm, h.2.2.1, fun y ε hε ↦ ?_⟩
    have hev := (tendsto_zero_ereal_iff_Ioo.mp (h.2.2.2 y)) ε hε
    rw [eventually_nhdsWithin_iff, _root_.Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hδ_ball⟩ := hev
    refine ⟨δ, hδ, fun t ht0 htδ ↦ ?_⟩
    have ht_dist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
      exact htδ
    obtain ⟨hlt1, hlt2⟩ := hδ_ball ht_dist ht0
    have hfx_eq : f x = ((f x).toReal : EReal) := (EReal.coe_toReal h.ne_top h.ne_bot).symm
    rw [hfx_eq] at hlt1 hlt2
    generalize hz : f (x + t.toNNReal • y) = z at hlt1 hlt2
    induction z with
    | bot =>
      rw [EReal.bot_sub, EReal.bot_sub, EReal.coe_mul_bot_of_pos (inv_pos.mpr ht0)] at hlt1
      exact absurd hlt1 (not_lt_of_ge bot_le)
    | top =>
      rw [EReal.top_sub_coe, EReal.top_sub_coe, EReal.coe_mul_top_of_pos (inv_pos.mpr ht0)] at hlt2
      exact absurd hlt2 (not_lt_of_ge le_top)
    | coe s =>
      refine ⟨s, rfl, ?_⟩
      rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hlt1 hlt2
      have habs : |t⁻¹ * (s - (f x).toReal - t * L y)| ≤ ε :=
        abs_le.mpr ⟨hlt1.le, hlt2.le⟩
      rw [abs_mul, abs_of_pos (inv_pos.mpr ht0)] at habs
      have hmul := mul_le_mul_of_nonneg_left habs ht0.le
      rw [← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul, mul_comm t ε] at hmul
      exact hmul
  · refine ⟨by simp [hfx], by simp [hfx], hL, fun y ↦ ?_⟩
    rw [tendsto_zero_ereal_iff_Ioo]
    intro ε hε
    obtain ⟨δ, hδ, hδ_prop⟩ := hdiff y (ε / 2) (half_pos hε)
    rw [eventually_nhdsWithin_iff, _root_.Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun t ht_dist ht_pos ↦ ?_⟩
    have ht0 : 0 < t := ht_pos
    have htδ : t < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht0] at ht_dist
      exact ht_dist
    obtain ⟨s, hs, hs_bound⟩ := hδ_prop t ht0 htδ
    rw [hs, hfx, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul,
      EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
    have habs : |t⁻¹ * (s - r - t * L y)| < ε := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr ht0)]
      calc t⁻¹ * |s - r - t * L y| ≤ t⁻¹ * ((ε / 2) * t) :=
            mul_le_mul_of_nonneg_left hs_bound (inv_nonneg.mpr ht0.le)
        _ = ε / 2 := by field_simp [ht0.ne']
        _ < ε := half_lt_self hε
    exact abs_lt.mp habs

/-- **Uniqueness of the right Gâteaux derivative** on a normed cone $(X, p)$: if $L_1$ and $L_2$
are both right Gâteaux derivatives of $f$ at $x$, then $L_1 = L_2$. -/
theorem HasRightGateauxDerivAt.unique {p : NormedCone X} {f : X → EReal} {x : X} {L₁ L₂ : X → ℝ}
    (h₁ : HasRightGateauxDerivAt p f x L₁) (h₂ : HasRightGateauxDerivAt p f x L₂) :
    L₁ = L₂ := by
  ext y
  obtain ⟨r₁, hfx₁, _, hd₁⟩ := (p.hasRightGateauxDerivAt_iff_real f x L₁).mp h₁
  obtain ⟨r₂, hfx₂, _, hd₂⟩ := (p.hasRightGateauxDerivAt_iff_real f x L₂).mp h₂
  have hr : r₁ = r₂ := EReal.coe_eq_coe_iff.mp (hfx₁.symm.trans hfx₂)
  subst hr
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨δ₁, hδ₁, hprop₁⟩ := hd₁ y (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hprop₂⟩ := hd₂ y (ε / 2) (half_pos hε)
  let t : ℝ := min δ₁ δ₂ / 2
  have ht0 : 0 < t := by positivity
  have ht₁ : t < δ₁ := by
    have hmin : min δ₁ δ₂ ≤ δ₁ := min_le_left δ₁ δ₂
    have hhalf : min δ₁ δ₂ / 2 < min δ₁ δ₂ := half_lt_self (lt_min hδ₁ hδ₂)
    exact lt_of_lt_of_le hhalf hmin
  have ht₂ : t < δ₂ := by
    have hmin : min δ₁ δ₂ ≤ δ₂ := min_le_right δ₁ δ₂
    have hhalf : min δ₁ δ₂ / 2 < min δ₁ δ₂ := half_lt_self (lt_min hδ₁ hδ₂)
    exact lt_of_lt_of_le hhalf hmin
  obtain ⟨s₁, hs₁, hb₁⟩ := hprop₁ t ht0 ht₁
  obtain ⟨s₂, hs₂, hb₂⟩ := hprop₂ t ht0 ht₂
  have hs : s₁ = s₂ := EReal.coe_eq_coe_iff.mp (hs₁.symm.trans hs₂)
  subst hs
  have hdiff : t * dist (L₁ y) (L₂ y) ≤ ε * t := by
    rw [Real.dist_eq]
    have hid : t * (L₁ y - L₂ y) = (s₁ - r₁ - t * L₂ y) - (s₁ - r₁ - t * L₁ y) := by ring
    calc t * |L₁ y - L₂ y| = |t * (L₁ y - L₂ y)| := by
          rw [abs_mul, abs_of_pos ht0]
      _ = |(s₁ - r₁ - t * L₂ y) - (s₁ - r₁ - t * L₁ y)| := by rw [hid]
      _ ≤ |s₁ - r₁ - t * L₂ y| + |s₁ - r₁ - t * L₁ y| := abs_sub _ _
      _ ≤ (ε / 2) * t + (ε / 2) * t := add_le_add hb₂ hb₁
      _ = ε * t := by ring
  have hmul := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr ht0.le)
  rw [← mul_assoc, inv_mul_cancel₀ ht0.ne', one_mul, mul_comm ε t, ← mul_assoc,
    inv_mul_cancel₀ ht0.ne', one_mul] at hmul
  exact hmul

/-- **Right Fréchet derivative** of $f : X \to \overline{\mathbb{R}}$ at $x \in X$ on a normed
cone $(X, p)$: $L : X \to \mathbb{R}$ is a right Gâteaux derivative of $f$ at $x$ satisfying the
uniform first-order remainder estimate $|f(x + y) - f(x) - L(y)| \le \varepsilon \, p(y)$ for
small $p(y) \le \delta$. -/
def HasRightFrechetDerivAt (p : NormedCone X) (f : X → EReal) (x : X) (L : X → ℝ) : Prop :=
  HasRightGateauxDerivAt p f x L ∧
    ∀ ε > 0, ∃ δ > 0, ∀ y : X, p y ≤ δ →
      ∃ s : ℝ, f (x + y) = (s : EReal) ∧ |s - (f x).toReal - L y| ≤ ε * p y

theorem HasRightFrechetDerivAt.hasRightGateauxDerivAt {p : NormedCone X} {f : X → EReal}
    {x : X} {L : X → ℝ} (h : HasRightFrechetDerivAt p f x L) :
    HasRightGateauxDerivAt p f x L := h.1

/-- Constructor for `NormedCone.HasRightFrechetDerivAt` directly from a real value $f(x) = r$,
continuous cone-linearity of $L$, and the uniform ball remainder bound. -/
theorem HasRightFrechetDerivAt.of_real {p : NormedCone X} {f : X → EReal} {x : X} {L : X → ℝ}
    {r : ℝ} (hfx : f x = (r : EReal)) (hL : IsContinuousConeLinearReal p L)
    (hdiff : ∀ ε > 0, ∃ δ > 0, ∀ y : X, p y ≤ δ →
      ∃ s : ℝ, f (x + y) = (s : EReal) ∧ |s - r - L y| ≤ ε * p y) :
    HasRightFrechetDerivAt p f x L := by
  have htoReal : (f x).toReal = r := by simp [hfx]
  refine ⟨(p.hasRightGateauxDerivAt_iff_real f x L).mpr ⟨r, hfx, hL, fun y ε hε ↦ ?_⟩, ?_⟩
  · have hC : 0 < p y + 1 := by linarith [p.nonneg y]
    obtain ⟨δ₁, hδ₁, hball⟩ := hdiff (ε / (p y + 1)) (div_pos hε hC)
    refine ⟨δ₁ / (p y + 1), div_pos hδ₁ hC, fun t ht0 htδ ↦ ?_⟩
    have hpty : p (t.toNNReal • y) ≤ δ₁ := by
      rw [p.map_smul_of_nonneg, Real.coe_toNNReal t ht0.le]
      calc t * p y ≤ t * (p y + 1) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
        _ ≤ (δ₁ / (p y + 1)) * (p y + 1) := mul_le_mul_of_nonneg_right htδ.le hC.le
        _ = δ₁ := div_mul_cancel₀ δ₁ hC.ne'
    obtain ⟨s, hs, hb⟩ := hball (t.toNNReal • y) hpty
    refine ⟨s, hs, ?_⟩
    rw [hL.map_smul, Real.coe_toNNReal t ht0.le, p.map_smul_of_nonneg,
      Real.coe_toNNReal t ht0.le] at hb
    calc |s - r - t * L y| ≤ (ε / (p y + 1)) * (t * p y) := hb
      _ = t * ((ε * p y) / (p y + 1)) := by ring
      _ ≤ t * ε := by
          gcongr
          rw [div_le_iff₀ hC]
          nlinarith [p.nonneg y]
      _ = ε * t := mul_comm t ε
  · simpa [htoReal] using hdiff

/-- **Sphere-supremum characterization of the right Fréchet derivative** on a nontrivial normed
cone $(X, p)$: $L$ is the right Fréchet derivative of $f$ at $x$ if and only if $f(x)$ is finite,
$L$ is continuous cone-linear, and
$\lim_{t \downarrow 0} \sup_{p(y) = t} t^{-1} |f(x + y) - f(x) - L(y)| = 0$. -/
theorem hasRightFrechetDerivAt_iff_sphere_sup [Nontrivial X] (p : NormedCone X) (f : X → EReal)
    (x : X) (L : X → ℝ) :
    HasRightFrechetDerivAt p f x L ↔
      f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ IsContinuousConeLinearReal p L ∧
      Filter.Tendsto
        (fun t : ℝ ↦ ⨆ (y : X) (_ : p y = t),
          ((t⁻¹ : ℝ) : EReal) *
            max (f (x + y) - f x - ((L y : ℝ) : EReal))
              (-(f (x + y) - f x - ((L y : ℝ) : EReal))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 : EReal)) := by
  refine ⟨fun h ↦ ?_, fun ⟨hbot, htop, hL, htend⟩ ↦ ?_⟩
  · refine ⟨h.1.ne_bot, h.1.ne_top, h.1.isContinuousConeLinearReal, ?_⟩
    rw [tendsto_zero_ereal_iff_Ioo]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := h.2 (ε / 2) (half_pos hε)
    rw [eventually_nhdsWithin_iff, _root_.Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun t ht_dist ht_pos ↦ ?_⟩
    have ht0 : 0 < t := ht_pos
    have htδ : t < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht0] at ht_dist
      exact ht_dist
    have hfx_eq : f x = ((f x).toReal : EReal) := (EReal.coe_toReal h.1.ne_top h.1.ne_bot).symm
    refine ⟨?_, ?_⟩
    · obtain ⟨y₀, hy₀⟩ := exists_ne (0 : X)
      have hpy₀ : 0 < p y₀ := p.pos_of_ne_zero hy₀
      let y_t : X := (t / p y₀).toNNReal • y₀
      have hpyt : p y_t = t := by
        dsimp [y_t]
        rw [p.map_smul_of_nonneg, Real.coe_toNNReal _ (div_nonneg ht0.le hpy₀.le),
          div_mul_cancel₀ t hpy₀.ne']
      have hnonneg : (0 : EReal) ≤
          ⨆ (y : X) (_ : p y = t),
            ((t⁻¹ : ℝ) : EReal) *
              max (f (x + y) - f x - ((L y : ℝ) : EReal))
                (-(f (x + y) - f x - ((L y : ℝ) : EReal))) := by
        refine le_trans ?_ (le_iSup (fun y : X ↦ ⨆ (_ : p y = t),
          ((t⁻¹ : ℝ) : EReal) *
            max (f (x + y) - f x - ((L y : ℝ) : EReal))
              (-(f (x + y) - f x - ((L y : ℝ) : EReal)))) y_t)
        rw [iSup_pos hpyt]
        refine mul_nonneg (EReal.coe_nonneg.mpr (inv_nonneg.mpr ht0.le)) ?_
        rcases le_total 0 (f (x + y_t) - f x - ((L y_t : ℝ) : EReal)) with hle | hle
        · exact le_max_of_le_left hle
        · exact le_max_of_le_right (EReal.neg_nonneg.mpr hle)
      exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hnonneg
    · refine lt_of_le_of_lt (iSup₂_le fun y hy ↦ ?_)
        (EReal.coe_lt_coe_iff.mpr (half_lt_self hε))
      obtain ⟨s, hs, hb⟩ := hball y (hy ▸ htδ.le)
      rw [hy] at hb
      rw [hs, hfx_eq, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_neg,
        coe_max_ereal, ← EReal.coe_mul, EReal.coe_le_coe_iff]
      calc t⁻¹ * max (s - (f x).toReal - L y) (-(s - (f x).toReal - L y))
          = t⁻¹ * |s - (f x).toReal - L y| := by rw [abs_eq_max_neg]
        _ ≤ t⁻¹ * ((ε / 2) * t) := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr ht0.le)
        _ = ε / 2 := by field_simp [ht0.ne']
  · set r : ℝ := (f x).toReal
    have hfx : f x = (r : EReal) := (EReal.coe_toReal htop hbot).symm
    refine HasRightFrechetDerivAt.of_real hfx hL fun ε hε ↦ ?_
    have hev := (tendsto_zero_ereal_iff_Ioo.mp htend) ε hε
    rw [eventually_nhdsWithin_iff, _root_.Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hδ_ball⟩ := hev
    refine ⟨δ / 2, half_pos hδ, fun y hpy ↦ ?_⟩
    rcases eq_or_lt_of_le (p.nonneg y) with hpy0 | hpy_pos
    · have hy0 : y = 0 := p.eq_zero_of_eq_zero hpy0.symm
      refine ⟨r, by simp [hy0, hfx], ?_⟩
      simp [hy0, hL.map_zero]
    · set t : ℝ := p y
      have ht_dist : dist t 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hpy_pos]
        linarith
      have hsup_lt : (⨆ (y' : X) (_ : p y' = t),
          ((t⁻¹ : ℝ) : EReal) *
            max (f (x + y') - f x - ((L y' : ℝ) : EReal))
              (-(f (x + y') - f x - ((L y' : ℝ) : EReal)))) < (ε : EReal) :=
        (hδ_ball ht_dist hpy_pos).2
      have hterm_lt : ((t⁻¹ : ℝ) : EReal) *
          max (f (x + y) - f x - ((L y : ℝ) : EReal))
            (-(f (x + y) - f x - ((L y : ℝ) : EReal))) < (ε : EReal) := by
        have hle := le_iSup (fun y' : X ↦ ⨆ (_ : p y' = t),
          ((t⁻¹ : ℝ) : EReal) *
            max (f (x + y') - f x - ((L y' : ℝ) : EReal))
              (-(f (x + y') - f x - ((L y' : ℝ) : EReal)))) y
        rw [iSup_pos rfl] at hle
        exact lt_of_le_of_lt hle hsup_lt
      rw [hfx] at hterm_lt
      generalize hz : f (x + y) = z at hterm_lt
      induction z with
      | bot =>
        rw [EReal.bot_sub, EReal.bot_sub, EReal.neg_bot, max_top_right,
          EReal.coe_mul_top_of_pos (inv_pos.mpr hpy_pos)] at hterm_lt
        exact absurd hterm_lt (not_lt_of_ge le_top)
      | top =>
        rw [EReal.top_sub_coe, EReal.top_sub_coe, max_top_left,
          EReal.coe_mul_top_of_pos (inv_pos.mpr hpy_pos)] at hterm_lt
        exact absurd hterm_lt (not_lt_of_ge le_top)
      | coe s =>
        refine ⟨s, rfl, ?_⟩
        rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_neg, coe_max_ereal,
          ← abs_eq_max_neg, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hterm_lt
        have hmul := mul_le_mul_of_nonneg_left hterm_lt.le hpy_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ hpy_pos.ne', one_mul, mul_comm t ε] at hmul
        exact hmul

/-- **Uniqueness of the right Fréchet derivative** on a normed cone $(X, p)$. -/
theorem HasRightFrechetDerivAt.unique {p : NormedCone X} {f : X → EReal} {x : X} {L₁ L₂ : X → ℝ}
    (h₁ : HasRightFrechetDerivAt p f x L₁) (h₂ : HasRightFrechetDerivAt p f x L₂) :
    L₁ = L₂ :=
  h₁.1.unique h₂.1

end NormedCone

/-- **Subgradient inequality from right Gâteaux differentiability**: if
$f : X \to \overline{\mathbb{R}}$ is $\mathbb{R}_{\ge 0}$-epigraph-convex, never takes
$-\infty$, and has right Gâteaux derivative $L$ at $x \in X$, then
$L(y) \le f(x + y) - f(x)$ for every $y \in X$. -/
theorem IsEpigraphConvex.le_sub_of_hasRightGateauxDerivAt {X : Type*} [AddCommMonoid X]
    [Module ℝ≥0 X] {p : NormedCone X} {f : X → EReal} {x : X} {L : X → ℝ}
    (hf : IsEpigraphConvex f) (hbot : ∀ z, f z ≠ ⊥)
    (hderiv : NormedCone.HasRightGateauxDerivAt p f x L) (y : X) :
    ((L y : ℝ) : EReal) ≤ f (x + y) - f x := by
  obtain ⟨r, hfx, _, hd⟩ := (p.hasRightGateauxDerivAt_iff_real f x L).mp hderiv
  rw [hfx]
  generalize hz : f (x + y) = z
  induction z with
  | bot => exact absurd hz (hbot (x + y))
  | top =>
    rw [EReal.top_sub_coe]
    exact le_top
  | coe w =>
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hprop⟩ := hd y ε hε
    let t : ℝ := min (δ / 2) (1 / 2)
    have ht0 : 0 < t := by positivity
    have htδ : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have ht1 : t ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
    obtain ⟨s, hs, hb⟩ := hprop t ht0 htδ
    let a : ℝ≥0 := (1 - t).toNNReal
    let b : ℝ≥0 := t.toNNReal
    have ha : (a : ℝ) = 1 - t := Real.coe_toNNReal _ (by linarith)
    have hb_coe : (b : ℝ) = t := Real.coe_toNNReal _ ht0.le
    have hab : a + b = 1 := by
      ext
      simp [ha, hb_coe]
    have hcomb : a • x + b • (x + y) = x + t.toNNReal • y := by
      rw [smul_add, ← add_assoc, ← add_smul, hab, one_smul]
    have hconv := hf.le_coe (x := x) (y := x + y) (by simp [hfx]) (by simp [hz]) hab
    rw [hcomb, hs, hfx, hz, EReal.toReal_coe, EReal.toReal_coe, EReal.coe_le_coe_iff] at hconv
    have hsec : s - r ≤ t * (w - r) := by
      have ha_eq : (a : ℝ) * r + (b : ℝ) * w = r + t * (w - r) := by
        rw [ha, hb_coe]
        ring
      linarith
    have hlin : t * L y ≤ s - r + ε * t := by
      have h1 := (abs_le.mp hb).1
      linarith
    have hmul : t * L y ≤ t * (w - r + ε) := by linarith
    exact le_of_mul_le_mul_left hmul ht0

end ConeDerivatives

/-! ### Concrete Non-Vacuity Witness on $\mathbb{R}_{\ge 0}$ -/

section ConcreteWitness

/-- **Concrete right Fréchet derivative witness**: on `PaperLib.Metric.nnrealNormedCone`
($\mathbb{R}_{\ge 0}$), the quadratic functional $q \mapsto q^2$ is right Fréchet
differentiable at every $x \in \mathbb{R}_{\ge 0}$ with continuous cone-linear derivative
$u \mapsto 2 x u$. -/
theorem hasRightFrechetDerivAt_sq_nnrealNormedCone (x : ℝ≥0) :
    NormedCone.HasRightFrechetDerivAt nnrealNormedCone
      (fun q : ℝ≥0 ↦ (((q : ℝ) ^ 2 : ℝ) : EReal)) x
      (fun u : ℝ≥0 ↦ 2 * (x : ℝ) * (u : ℝ)) := by
  have hL : IsContinuousConeLinearReal nnrealNormedCone
      (fun u : ℝ≥0 ↦ 2 * (x : ℝ) * (u : ℝ)) := by
    rw [isContinuousConeLinearReal_iff_abs_bounded]
    refine ⟨fun u v ↦ ?_, fun r u ↦ ?_, 2 * (x : ℝ), by positivity, fun u ↦ ?_⟩
    · simp only [NNReal.coe_add]
      ring
    · simp only [smul_eq_mul, NNReal.coe_mul]
      ring
    · rw [nnrealNormedCone_apply, abs_of_nonneg (by positivity)]
  refine NormedCone.HasRightFrechetDerivAt.of_real rfl hL fun ε hε ↦ ?_
  refine ⟨ε, hε, fun u hu ↦ ?_⟩
  rw [nnrealNormedCone_apply] at hu
  refine ⟨((x + u : ℝ≥0) : ℝ) ^ 2, rfl, ?_⟩
  simp only [NNReal.coe_add, nnrealNormedCone_apply]
  have hid : ((x : ℝ) + (u : ℝ)) ^ 2 - (x : ℝ) ^ 2 - 2 * (x : ℝ) * (u : ℝ) = (u : ℝ) ^ 2 := by
    ring
  rw [hid, abs_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right hu u.coe_nonneg

end ConcreteWitness

end PaperLib.Metric
