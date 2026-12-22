module

public import PaperLib.Topology.Algebra.PontryaginDual.CompactAbelian
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import PaperLib.Analysis.Fourier.CompactAbelianProjection.FourierProjection
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.PrimeFin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Group.Subgroup

/-!
# Dirichlet Groups, Ergodic Mean-Value Formula, and Canonical Examples

Given a commutative topological group $G$, a map $\beta : \mathbb{R} \to G$ is a *Dirichlet map*
(`DirichletGroup.IsDirichletMap`) if $\beta$ is a continuous group homomorphism from
$(\mathbb{R}, +)$ into $G$ with dense range. For a real frequency family $\omega : \iota \to
\mathbb{R}$, $\beta$ is *$\omega$-adapted* (`DirichletGroup.IsAdaptedDirichletMap`) if every
imaginary-axis exponential $t \mapsto e^{-i \omega_j t}$ extends along $\beta$ to a continuous
circle-valued character $h_{\omega_j} \in \widehat{G}$ (`DirichletGroup.adaptedChar`).

Building on `PaperLib.Topology.Algebra.PontryaginDual.CompactAbelian` and
`PaperLib.Analysis.Fourier.CompactAbelianProjection.FourierProjection`, this module establishes:

1. **Dirichlet maps, unique character lifts, and separating witnesses**: `IsDirichletMap`,
   `IsAdaptedDirichletMap`, character-lift uniqueness `charLift_unique` (without compactness or
   Hausdorffness on $G$), `adaptedChar`, injectivity `adaptedChar_injective` for injective
   frequency families, and nontrivial positive and negative witnesses on `Circle`.
2. **Uniform-norm preservation and continuous character classification on $\mathbb{R}$**:
   bounded-continuous pullback `pullbackBCF` preserving uniform norms (`norm_pullbackBCF`,
   `sSup_range_norm_comp_eq_norm`), classification of continuous homomorphisms
   $(\mathbb{R}, +) \to \mathbb{T}$ as $t \mapsto e^{-i \xi t}$ via local integration and the
   fundamental theorem of calculus (`existsUnique_freq_of_continuous_hom`), and injective frequency
   extraction `freqOf : \widehat{G} \to \mathbb{R}` on any Dirichlet group.
3. **Ergodic mean-value theorem**: for every compact commutative topological group $G$ with
   normalized Haar probability measure $\mu_G = \mathrm{haarProb}\,G$ and Dirichlet map
   $\beta : \mathbb{R} \to G$, time averages $\frac{1}{2T}\int_{-T}^T f(\beta(t))\,dt$ converge as
   $T \to \infty$ to $\int_G f\,d\mu_G$ (`tendsto_ergodic_mean_complex`,
   `tendsto_ergodic_mean_real`).
4. **Canonical Dirichlet groups**: the circle group $(\mathbb{T}, \beta_{\mathbb{T}})$ for integer
   and natural frequencies (`circleDirichletMap`), the universal Bohr compactification
   $\overline{\mathbb{R}} = \widehat{\mathbb{R}_{\mathrm{disc}}}$ (`DiscreteReal`, `BohrReal`,
   `bohrMap`), arbitrary product Kronecker tori $(\mathbb{T}^\iota, \beta_s)$ for
   $\mathbb{Q}$-linearly independent families (`kroneckerTorusMap`), and the countable
   prime-logarithm Kronecker torus for ordinary Dirichlet frequencies $\log n$
   (`linearIndependent_rat_log_nth_prime`, `primeExpVec`, `ordinaryKroneckerMap`).

## Main declarations

- `DirichletGroup.IsDirichletMap`, `DirichletGroup.isDirichletMap_iff`,
  `DirichletGroup.IsAdaptedDirichletMap`, `DirichletGroup.isAdaptedDirichletMap_iff`,
  `DirichletGroup.charLift_unique`, `DirichletGroup.adaptedChar`,
  `DirichletGroup.adaptedChar_apply_map`, `DirichletGroup.adaptedChar_eq_iff`,
  `DirichletGroup.adaptedChar_injective`
- `DirichletGroup.pullbackBCF`, `DirichletGroup.norm_pullbackBCF`,
  `DirichletGroup.sSup_range_norm_comp_eq_norm`,
  `DirichletGroup.existsUnique_freq_of_continuous_hom`,
  `DirichletGroup.existsUnique_freq_of_pontryaginDual`, `DirichletGroup.freqOf`,
  `DirichletGroup.freqOf_spec`, `DirichletGroup.freqOf_injective`,
  `DirichletGroup.freqOf_eq_zero_iff`
- `DirichletGroup.tendsto_ergodic_mean_circle_exp`,
  `DirichletGroup.tendsto_ergodic_mean_complex`, `DirichletGroup.tendsto_ergodic_mean_real`,
  `DirichletGroup.denseRange_iff_forall_pontryaginDual_comp_eq_one`
- `DirichletGroup.circleDirichletMap`, `DirichletGroup.DiscreteReal`, `DirichletGroup.BohrReal`,
  `DirichletGroup.bohrMap`, `DirichletGroup.kroneckerTorusMap`,
  `DirichletGroup.linearIndependent_rat_log_nth_prime`, `DirichletGroup.primeExpVec`,
  `DirichletGroup.log_eq_sum_primeExpVec`, `DirichletGroup.ordinaryKroneckerMap`

## References

* Andreas Defant, Daniel Galicer, Martín Mansilla, Mieczysław Mastyło, Santiago Muro,
  *Projection constants for spaces of Dirichlet polynomials*, arXiv:2302.00231 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ComplexConjugate Interval Real

namespace DirichletGroup

/-! ### 1. Dirichlet Maps, Adapted Character Lifts, and Separating Witnesses -/

private lemma eq_of_forall_circle_exp_neg_mul_eq {ξ₁ ξ₂ : ℝ}
    (h : ∀ t : ℝ, Circle.exp (-ξ₁ * t) = Circle.exp (-ξ₂ * t)) : ξ₁ = ξ₂ := by
  by_contra hne
  have hd : ξ₂ - ξ₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  let t : ℝ := Real.pi / (ξ₂ - ξ₁)
  have hsub : -ξ₁ * t - -ξ₂ * t = Real.pi := by dsimp [t]; field_simp [hd]; ring
  exact Circle.exp_pi_ne_one (by rw [← hsub, Circle.exp_sub, h t, div_self'])

section Defs

variable {ι G : Type*} [CommGroup G] [TopologicalSpace G]

/-- A map $\beta : \mathbb{R} \to G$ into a commutative topological group $G$ is a *Dirichlet map*
if it is a continuous homomorphism from $(\mathbb{R}, +)$ into $G$ with dense range. -/
class IsDirichletMap (β : ℝ → G) : Prop where
  /-- Identity preservation $\beta(0) = 1$. -/
  map_zero : β 0 = 1
  /-- Additive-to-multiplicative homomorphism law $\beta(s + t) = \beta(s)\beta(t)$. -/
  map_add : ∀ s t : ℝ, β (s + t) = β s * β t
  /-- Continuity of $\beta : \mathbb{R} \to G$. -/
  continuous_map : Continuous β
  /-- Density of the image $\beta(\mathbb{R})$ in $G$. -/
  denseRange_map : DenseRange β

/-- Characterization of `IsDirichletMap` in terms of its four defining properties. -/
@[grind =]
theorem isDirichletMap_iff {β : ℝ → G} :
    IsDirichletMap β ↔
      β 0 = 1 ∧ (∀ s t : ℝ, β (s + t) = β s * β t) ∧ Continuous β ∧ DenseRange β :=
  ⟨fun h ↦ ⟨h.map_zero, h.map_add, h.continuous_map, h.denseRange_map⟩,
   fun ⟨h0, hadd, hcont, hdense⟩ ↦ ⟨h0, hadd, hcont, hdense⟩⟩

/-- Inversion law $\beta(-t) = \beta(t)^{-1}$ for a Dirichlet map. -/
theorem IsDirichletMap.map_neg {β : ℝ → G} [IsDirichletMap β] (t : ℝ) : β (-t) = (β t)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by
    rw [← IsDirichletMap.map_add (β := β), neg_add_cancel, IsDirichletMap.map_zero (β := β)]

/-- Subtraction law $\beta(s - t) = \beta(s) / \beta(t)$ for a Dirichlet map. -/
theorem IsDirichletMap.map_sub {β : ℝ → G} [IsDirichletMap β] (s t : ℝ) :
    β (s - t) = β s / β t := by
  rw [sub_eq_add_neg, IsDirichletMap.map_add (β := β), IsDirichletMap.map_neg (β := β),
    div_eq_mul_inv]

/-- A Dirichlet map $\beta : \mathbb{R} \to G$ is *$\omega$-adapted* for a frequency family
$\omega : \iota \to \mathbb{R}$ if for every $i \in \iota$ there exists a continuous character
$\chi \in \widehat{G}$ satisfying $\chi(\beta(t)) = e^{-i \omega(i) t}$ for all
$t \in \mathbb{R}$. -/
class IsAdaptedDirichletMap (ω : ι → ℝ) (β : ℝ → G) : Prop extends IsDirichletMap β where
  /-- Existence of a continuous character lift on $G$ for each frequency $\omega(i)$. -/
  exists_char_lift : ∀ i : ι, ∃ χ : PontryaginDual G, ∀ t : ℝ, χ (β t) = Circle.exp (-ω i * t)

/-- Characterization of `IsAdaptedDirichletMap` via `IsDirichletMap` and character lifts. -/
@[grind =]
theorem isAdaptedDirichletMap_iff {ω : ι → ℝ} {β : ℝ → G} :
    IsAdaptedDirichletMap ω β ↔
      IsDirichletMap β ∧
        ∀ i : ι, ∃ χ : PontryaginDual G, ∀ t : ℝ, χ (β t) = Circle.exp (-ω i * t) :=
  ⟨fun h ↦ ⟨h.toIsDirichletMap, h.exists_char_lift⟩,
   fun ⟨hβ, hlift⟩ ↦ { toIsDirichletMap := hβ, exists_char_lift := hlift }⟩

/-- **Uniqueness of character lifts along a Dirichlet map**: two continuous characters of $G$
agreeing on $\beta(\mathbb{R})$ are equal (without requiring `[T2Space G]`). -/
theorem charLift_unique {β : ℝ → G} [IsDirichletMap β] {χ₁ χ₂ : PontryaginDual G}
    (h : ∀ t : ℝ, χ₁ (β t) = χ₂ (β t)) : χ₁ = χ₂ :=
  PontryaginDual.ext <| congrFun <|
    (IsDirichletMap.denseRange_map (β := β)).equalizer
      (map_continuous χ₁) (map_continuous χ₂) (funext h)

/-- The unique continuous character $h_{\omega(i)} \in \widehat{G}$ satisfying
$h_{\omega(i)}(\beta(t)) = e^{-i \omega(i) t}$ for all $t \in \mathbb{R}$. -/
def adaptedChar (ω : ι → ℝ) (β : ℝ → G) [IsAdaptedDirichletMap ω β] (i : ι) : PontryaginDual G :=
  Classical.choose (IsAdaptedDirichletMap.exists_char_lift (ω := ω) (β := β) i)

lemma adaptedChar_def (ω : ι → ℝ) (β : ℝ → G) [IsAdaptedDirichletMap ω β] (i : ι) :
    adaptedChar ω β i =
      Classical.choose (IsAdaptedDirichletMap.exists_char_lift (ω := ω) (β := β) i) := by rfl

/-- Evaluation of `adaptedChar ω β i` along $\beta(t)$ recovers $e^{-i \omega(i) t}$. -/
@[simp]
theorem adaptedChar_apply_map (ω : ι → ℝ) (β : ℝ → G) [IsAdaptedDirichletMap ω β]
    (i : ι) (t : ℝ) : adaptedChar ω β i (β t) = Circle.exp (-ω i * t) :=
  Classical.choose_spec (IsAdaptedDirichletMap.exists_char_lift (ω := ω) (β := β) i) t

/-- Uniqueness characterization of `adaptedChar ω β i`. -/
theorem adaptedChar_eq_iff (ω : ι → ℝ) (β : ℝ → G) [IsAdaptedDirichletMap ω β]
    (i : ι) (χ : PontryaginDual G) :
    adaptedChar ω β i = χ ↔ ∀ t : ℝ, χ (β t) = Circle.exp (-ω i * t) :=
  ⟨fun h t ↦ h ▸ adaptedChar_apply_map ω β i t,
   fun h ↦ charLift_unique fun t ↦ (adaptedChar_apply_map ω β i t).trans (h t).symm⟩

/-- When $\omega : \iota \to \mathbb{R}$ is injective, `adaptedChar ω β` is injective. -/
theorem adaptedChar_injective {ω : ι → ℝ} (β : ℝ → G) [IsAdaptedDirichletMap ω β]
    (hω : Function.Injective ω) : Function.Injective (adaptedChar ω β) := fun i j hij ↦
  hω <| eq_of_forall_circle_exp_neg_mul_eq fun t ↦ by
    rw [← adaptedChar_apply_map ω β i t, hij, adaptedChar_apply_map]

end Defs

/-- The canonical circle Dirichlet homomorphism $\beta_{\mathbb{T}}(t) = e^{-it}$. -/
def circleDirichletMap (t : ℝ) : Circle := Circle.exp (-t)

lemma circleDirichletMap_def (t : ℝ) : circleDirichletMap t = Circle.exp (-t) := by rfl

@[simp, grind =]
lemma circleDirichletMap_apply (t : ℝ) : circleDirichletMap t = Circle.exp (-t) := by rfl

/-- `circleDirichletMap` is surjective onto `Circle`. -/
theorem surjective_circleDirichletMap : Function.Surjective circleDirichletMap := fun z ↦
  ⟨-Complex.arg z, by simp [circleDirichletMap_apply]⟩

/-- `(Circle, circleDirichletMap)` is a Dirichlet group (`IsDirichletMap` positive witness). -/
instance isDirichletMap_circleDirichletMap : IsDirichletMap circleDirichletMap where
  map_zero := by simp [circleDirichletMap_apply]
  map_add s t := by
    rw [circleDirichletMap_apply, circleDirichletMap_apply, circleDirichletMap_apply, neg_add,
      Circle.exp_add]
  continuous_map := Circle.exp.continuous.comp continuous_neg
  denseRange_map := surjective_circleDirichletMap.denseRange

/-- Negative witness for `IsDirichletMap`: the trivial continuous homomorphism
$t \mapsto (1 : \mathrm{Circle})$ on the nontrivial group `Circle` does not have dense range. -/
theorem not_isDirichletMap_const_one : ¬ IsDirichletMap (fun _ : ℝ ↦ (1 : Circle)) := fun h ↦ by
  have hcl : closure (Set.range fun _ : ℝ ↦ (1 : Circle)) = {(1 : Circle)} := by
    rw [Set.range_const, isClosed_singleton.closure_eq]
  have hmem := h.denseRange_map (Circle.exp Real.pi)
  rw [hcl, Set.mem_singleton_iff] at hmem
  exact Circle.exp_pi_ne_one hmem

private lemma not_exists_circle_char_lift_half :
    ¬ ∃ χ : PontryaginDual Circle, ∀ t : ℝ, χ (circleDirichletMap t) = Circle.exp (-(1 / 2) * t) :=
  by
  rintro ⟨χ, hχ⟩
  have h2pi : circleDirichletMap (2 * Real.pi) = 1 := by
    rw [circleDirichletMap_apply, Circle.exp_neg, Circle.exp_two_pi, inv_one]
  have h1 : χ (circleDirichletMap (2 * Real.pi)) = 1 := by rw [h2pi, OneHomClass.map_one]
  have harg : -(1 / 2 : ℝ) * (2 * Real.pi) = -Real.pi := by ring
  have h2 : χ (circleDirichletMap (2 * Real.pi)) = (Circle.exp Real.pi)⁻¹ := by
    rw [hχ (2 * Real.pi), harg, Circle.exp_neg]
  exact Circle.exp_pi_ne_one (inv_eq_one.mp (h2.symm.trans h1))

/-- Negative witness for `IsAdaptedDirichletMap` on `Unit`: frequency $1/2$ admits no continuous
character lift along `circleDirichletMap`. -/
theorem not_isAdaptedDirichletMap_half_circleDirichletMap :
    ¬ IsAdaptedDirichletMap (fun _ : Unit ↦ (1 : ℝ) / 2) circleDirichletMap := fun h ↦
  not_exists_circle_char_lift_half (h.exists_char_lift ())

/-- Negative witness for `IsAdaptedDirichletMap` with an injective frequency family on $\mathbb{Z}$:
the half-integer family $n \mapsto n / 2$ is not adapted to `circleDirichletMap`. -/
theorem not_isAdaptedDirichletMap_half_int_circleDirichletMap :
    ¬ IsAdaptedDirichletMap (fun n : ℤ ↦ (n : ℝ) / 2) circleDirichletMap := fun h ↦
  not_exists_circle_char_lift_half <|
    let ⟨χ, hχ⟩ := h.exists_char_lift 1
    ⟨χ, fun t ↦ by simpa using hχ t⟩

/-! ### 2. Bounded-Continuous Pullback, Norm Preservation, and Character Classification on `ℝ` -/

section PullbackBCF

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- Bounded continuous pullback $f \mapsto f \circ \beta$ from $C(X, \mathbb{C})$ into
$\mathbb{R} \to_b \mathbb{C}$ along a continuous map $\beta : \mathbb{R} \to X$ into a compact
space $X$. -/
def pullbackBCF (β : ℝ → X) (hβ : Continuous β) (f : C(X, ℂ)) : ℝ →ᵇ ℂ :=
  (BoundedContinuousFunction.mkOfCompact f).compContinuous ⟨β, hβ⟩

lemma pullbackBCF_def (β : ℝ → X) (hβ : Continuous β) (f : C(X, ℂ)) :
    pullbackBCF β hβ f = (BoundedContinuousFunction.mkOfCompact f).compContinuous ⟨β, hβ⟩ := by rfl

@[simp, grind =]
lemma pullbackBCF_apply (β : ℝ → X) (hβ : Continuous β) (f : C(X, ℂ)) (t : ℝ) :
    pullbackBCF β hβ f t = f (β t) := by rfl

@[simp] lemma pullbackBCF_zero (β : ℝ → X) (hβ : Continuous β) : pullbackBCF β hβ 0 = 0 := by
  ext; rfl

@[simp] lemma pullbackBCF_one (β : ℝ → X) (hβ : Continuous β) : pullbackBCF β hβ 1 = 1 := by
  ext; rfl

@[simp] lemma pullbackBCF_add (β : ℝ → X) (hβ : Continuous β) (f g : C(X, ℂ)) :
    pullbackBCF β hβ (f + g) = pullbackBCF β hβ f + pullbackBCF β hβ g := by ext; rfl

@[simp] lemma pullbackBCF_sub (β : ℝ → X) (hβ : Continuous β) (f g : C(X, ℂ)) :
    pullbackBCF β hβ (f - g) = pullbackBCF β hβ f - pullbackBCF β hβ g := by ext; rfl

@[simp] lemma pullbackBCF_neg (β : ℝ → X) (hβ : Continuous β) (f : C(X, ℂ)) :
    pullbackBCF β hβ (-f) = -pullbackBCF β hβ f := by ext; rfl

@[simp] lemma pullbackBCF_smul (β : ℝ → X) (hβ : Continuous β) (c : ℂ) (f : C(X, ℂ)) :
    pullbackBCF β hβ (c • f) = c • pullbackBCF β hβ f := by ext; rfl

@[simp] lemma pullbackBCF_mul (β : ℝ → X) (hβ : Continuous β) (f g : C(X, ℂ)) :
    pullbackBCF β hβ (f * g) = pullbackBCF β hβ f * pullbackBCF β hβ g := by ext; rfl

end PullbackBCF

section NormPullback

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [CompactSpace G]

/-- **Uniform-norm preservation under Dirichlet pullback**: for every $f \in C(G, \mathbb{C})$ on a
compact commutative group $G$ with Dirichlet map $\beta$,
$\|f \circ \beta\|_\infty = \|f\|_\infty$. -/
@[simp]
theorem norm_pullbackBCF (β : ℝ → G) [IsDirichletMap β] (f : C(G, ℂ)) :
    ‖pullbackBCF β IsDirichletMap.continuous_map f‖ = ‖f‖ := by
  set F : ℝ →ᵇ ℂ := pullbackBCF β IsDirichletMap.continuous_map f
  refine le_antisymm ((BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun t ↦ ?_) ?_
  · rw [pullbackBCF_apply]; exact f.norm_coe_le_norm (β t)
  · refine (ContinuousMap.norm_le f (norm_nonneg F)).mpr fun x ↦ ?_
    have hcl : IsClosed {y : G | ‖f y‖ ≤ ‖F‖} := isClosed_le f.continuous.norm continuous_const
    exact hcl.closure_subset_iff.mpr (by rintro _ ⟨t, rfl⟩; exact F.norm_coe_le_norm t)
      (IsDirichletMap.denseRange_map (β := β) x)

/-- Supremum-range form of uniform-norm preservation along a Dirichlet map:
$\sup_{t \in \mathbb{R}} \|f(\beta(t))\| = \|f\|_\infty$. -/
theorem sSup_range_norm_comp_eq_norm (β : ℝ → G) [IsDirichletMap β] (f : C(G, ℂ)) :
    sSup (Set.range fun t : ℝ ↦ ‖f (β t)‖) = ‖f‖ := by
  have hbdd : BddAbove (Set.range fun t : ℝ ↦ ‖f (β t)‖) :=
    ⟨‖f‖, by rintro _ ⟨t, rfl⟩; exact f.norm_coe_le_norm (β t)⟩
  refine le_antisymm (csSup_le ⟨‖f (β 0)‖, 0, rfl⟩
    (by rintro _ ⟨t, rfl⟩; exact f.norm_coe_le_norm (β t))) ?_
  have hnonneg : 0 ≤ sSup (Set.range fun t : ℝ ↦ ‖f (β t)‖) :=
    (norm_nonneg (f (β 0))).trans (le_csSup hbdd ⟨0, rfl⟩)
  rw [← norm_pullbackBCF β f]
  exact (BoundedContinuousFunction.norm_le hnonneg).mpr fun t ↦ le_csSup hbdd ⟨t, rfl⟩

end NormPullback

/-- **Classification of continuous characters of $(\mathbb{R}, +)$**: every continuous homomorphism
$\psi : (\mathbb{R}, +) \to \mathrm{Circle}$ has the form $\psi(t) = e^{-i \xi t}$ for a unique
real frequency $\xi \in \mathbb{R}$. -/
theorem existsUnique_freq_of_continuous_hom {ψ : ℝ → Circle}
    (h0 : ψ 0 = 1) (hadd : ∀ s t : ℝ, ψ (s + t) = ψ s * ψ t) (hcont : Continuous ψ) :
    ∃! ξ : ℝ, ∀ t : ℝ, ψ t = Circle.exp (-ξ * t) := by
  let φ : ℝ → ℂ := fun t ↦ (ψ t : ℂ)
  have hφ0 : φ 0 = 1 := by simp [φ, h0]
  have hφ_add : ∀ s t : ℝ, φ (s + t) = φ s * φ t := fun s t ↦ by simp [φ, hadd]
  have hφ_cont : Continuous φ := continuous_subtypeVal.comp hcont
  let fre : ℝ → ℝ := fun u ↦ (φ u).re
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp
    ((Complex.continuous_re.comp hφ_cont).continuousAt : ContinuousAt fre 0) (1 / 2) (by norm_num)
  set δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have hre_ge : ∀ u ∈ Set.Icc (0 : ℝ) δ, (1 / 2 : ℝ) ≤ (φ u).re := fun u hu ↦ by
    have hdist : dist u 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
      exact lt_of_le_of_lt hu.2 (half_lt_self hδ₀_pos)
    have hlt := hδ₀ hdist; dsimp [fre] at hlt
    rw [hφ0, Complex.one_re, Real.dist_eq] at hlt; linarith [(abs_lt.mp hlt).1]
  set I : ℂ := ∫ u in (0 : ℝ)..δ, φ u
  have hI_ne : I ≠ 0 := fun hI0 ↦ by
    have hI_re : I.re = 0 := by rw [hI0, Complex.zero_re]
    have hre_eq : I.re = ∫ u in (0 : ℝ)..δ, (φ u).re :=
      (intervalIntegral.intervalIntegral_re (hφ_cont.intervalIntegrable 0 δ)).symm
    have hmono : ∫ _ in (0 : ℝ)..δ, (1 / 2 : ℝ) ≤ ∫ u in (0 : ℝ)..δ, (φ u).re :=
      intervalIntegral.integral_mono_on hδ_pos.le intervalIntegrable_const
        ((Complex.continuous_re.comp hφ_cont).intervalIntegrable 0 δ) hre_ge
    have hconst : ∫ _ in (0 : ℝ)..δ, (1 / 2 : ℝ) = δ * (1 / 2) := by simp [smul_eq_mul]
    linarith
  have hconv : ∀ t : ℝ, φ t = I⁻¹ * ∫ v in t..(t + δ), φ v := fun t ↦ by
    have hmul : I * φ t = ∫ v in t..(t + δ), φ v :=
      calc I * φ t = φ t * ∫ u in (0 : ℝ)..δ, φ u := mul_comm _ _
        _ = ∫ u in (0 : ℝ)..δ, φ t * φ u := (intervalIntegral.integral_const_mul (φ t) _).symm
        _ = ∫ u in (0 : ℝ)..δ, φ (t + u) := by simp_rw [← hφ_add]
        _ = ∫ v in (t + 0)..(t + δ), φ v := intervalIntegral.integral_comp_add_left φ t
        _ = ∫ v in t..(t + δ), φ v := by rw [add_zero]
    rw [← hmul, inv_mul_cancel_left₀ hI_ne]
  let c : ℂ := I⁻¹ * (φ δ - 1)
  have hderiv_φ : ∀ t : ℝ, HasDerivAt φ (c * φ t) t := fun t ↦ by
    have hprim : ∀ x : ℝ, HasDerivAt (fun u : ℝ ↦ ∫ v in (0 : ℝ)..u, φ v) (φ x) x := fun x ↦
      intervalIntegral.integral_hasDerivAt_right (hφ_cont.intervalIntegrable 0 x)
        hφ_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hφ_cont.continuousAt
    have hshift : HasDerivAt (fun u : ℝ ↦ ∫ v in (0 : ℝ)..(u + δ), φ v) (φ (t + δ)) t := by
      have hs := (hprim (t + δ)).scomp t ((hasDerivAt_id' t).add_const δ)
      rwa [one_smul] at hs
    have hdiff_eq : φ = fun u : ℝ ↦ I⁻¹ *
        ((∫ v in (0 : ℝ)..(u + δ), φ v) - ∫ v in (0 : ℝ)..u, φ v) := by
      ext u; rw [hconv u]; congr 1
      exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
        (hφ_cont.intervalIntegrable (μ := volume) 0 u)
        (hφ_cont.intervalIntegrable (μ := volume) u (u + δ)))
    have hraw : HasDerivAt
        (fun u : ℝ ↦ I⁻¹ * ((∫ v in (0 : ℝ)..(u + δ), φ v) - ∫ v in (0 : ℝ)..u, φ v))
        (I⁻¹ * (φ (t + δ) - φ t)) t := HasDerivAt.const_mul I⁻¹ (hshift.sub (hprim t))
    rw [← hdiff_eq] at hraw
    have halg : I⁻¹ * (φ (t + δ) - φ t) = c * φ t := by dsimp [c]; rw [hφ_add t δ]; ring
    rwa [halg] at hraw
  have hc_re : c.re = 0 := by
    have hd0 : HasDerivAt φ c 0 := by simpa [hφ0] using hderiv_φ 0
    have hd_re : HasDerivAt (fun t : ℝ ↦ (φ t).re) c.re 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd0
    have hd_im : HasDerivAt (fun t : ℝ ↦ (φ t).im) c.im 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hd0
    have hd_sq : HasDerivAt (fun t : ℝ ↦ (φ t).re * (φ t).re + (φ t).im * (φ t).im)
        ((c.re * (φ 0).re + (φ 0).re * c.re) + (c.im * (φ 0).im + (φ 0).im * c.im)) 0 :=
      (HasDerivAt.mul hd_re hd_re).add (HasDerivAt.mul hd_im hd_im)
    have hnorm1 : (fun t : ℝ ↦ (φ t).re * (φ t).re + (φ t).im * (φ t).im) = fun _ ↦ 1 := by
      ext t; have hn : Complex.normSq (φ t) = 1 := by
        rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
      simpa [Complex.normSq_apply] using hn
    rw [hnorm1, hφ0, Complex.one_re, Complex.one_im] at hd_sq
    linarith [hd_sq.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))]
  set ξ : ℝ := -c.im
  have hc_eq : c = (-ξ : ℂ) * Complex.I := Complex.ext (by simp [hc_re]) (by simp [ξ])
  have hψ_eq : ∀ t : ℝ, ψ t = Circle.exp (-ξ * t) := fun t ↦ by
    let F : ℝ → ℂ := fun t ↦ φ t * Complex.exp (-c * t)
    have hderiv_F : ∀ x : ℝ, HasDerivAt F 0 x := fun x ↦ by
      have hlin : HasDerivAt (fun u : ℝ ↦ -c * (u : ℂ)) (-c) x := by
        simpa using HasDerivAt.const_mul (-c)
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id' x))
      convert HasDerivAt.mul (hderiv_φ x) (HasDerivAt.cexp hlin) using 1; ring
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := 0) (b := t) (fun x _ ↦ hderiv_F x) intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hsub
    have hFt : F t = 1 := by
      have hF0 : F 0 = 1 := by simp [F, hφ0]
      linear_combination -hsub + hF0
    apply Circle.ext; change φ t = (Circle.exp (-ξ * t) : ℂ)
    calc φ t = F t * Complex.exp (c * t) := by
          dsimp [F]
          rw [mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = Complex.exp (c * t) := by rw [hFt, one_mul]
      _ = (Circle.exp (-ξ * t) : ℂ) := by rw [hc_eq, Circle.coe_exp]; congr 1; push_cast; ring
  exact ⟨ξ, hψ_eq,
    fun η hη ↦ eq_of_forall_circle_exp_neg_mul_eq fun t ↦ (hη t).symm.trans (hψ_eq t)⟩

section FreqOf

variable {ι G : Type*} [CommGroup G] [TopologicalSpace G]

/-- **Frequency representation of continuous characters on a Dirichlet group**: for every
$\gamma \in \widehat{G}$ there exists a unique $\xi \in \mathbb{R}$ such that
$\gamma(\beta(t)) = e^{-i \xi t}$ for all $t \in \mathbb{R}$. -/
theorem existsUnique_freq_of_pontryaginDual {β : ℝ → G} [IsDirichletMap β]
    (γ : PontryaginDual G) : ∃! ξ : ℝ, ∀ t : ℝ, γ (β t) = Circle.exp (-ξ * t) :=
  existsUnique_freq_of_continuous_hom
    (by rw [IsDirichletMap.map_zero (β := β), OneHomClass.map_one])
    (fun s t ↦ by rw [IsDirichletMap.map_add (β := β), MulHomClass.map_mul])
    ((map_continuous γ).comp (IsDirichletMap.continuous_map (β := β)))

/-- The real frequency $\xi(\gamma) \in \mathbb{R}$ associated with $\gamma \in \widehat{G}$ along
a Dirichlet map $\beta : \mathbb{R} \to G$, satisfying $\gamma(\beta(t)) = e^{-i \xi(\gamma) t}$. -/
def freqOf (β : ℝ → G) [IsDirichletMap β] (γ : PontryaginDual G) : ℝ :=
  (existsUnique_freq_of_pontryaginDual (β := β) γ).choose

lemma freqOf_def (β : ℝ → G) [IsDirichletMap β] (γ : PontryaginDual G) :
    freqOf β γ = (existsUnique_freq_of_pontryaginDual (β := β) γ).choose := by rfl

/-- Defining identity $\gamma(\beta(t)) = e^{-i\,\mathrm{freqOf}\,\beta\,\gamma \cdot t}$. -/
theorem freqOf_spec (β : ℝ → G) [IsDirichletMap β] (γ : PontryaginDual G) (t : ℝ) :
    γ (β t) = Circle.exp (-freqOf β γ * t) :=
  (existsUnique_freq_of_pontryaginDual (β := β) γ).choose_spec.1 t

/-- Uniqueness characterization of `freqOf β γ`. -/
theorem freqOf_eq_iff (β : ℝ → G) [IsDirichletMap β] (γ : PontryaginDual G) (ξ : ℝ) :
    freqOf β γ = ξ ↔ ∀ t : ℝ, γ (β t) = Circle.exp (-ξ * t) :=
  ⟨fun h t ↦ h ▸ freqOf_spec β γ t,
   fun h ↦ ((existsUnique_freq_of_pontryaginDual (β := β) γ).choose_spec.2 ξ h).symm⟩

/-- Injectivity of the dual frequency map $\gamma \mapsto \mathrm{freqOf}\,\beta\,\gamma$. -/
theorem freqOf_injective (β : ℝ → G) [IsDirichletMap β] : Function.Injective (freqOf β) :=
  fun γ₁ γ₂ h ↦ charLift_unique fun t ↦ by rw [freqOf_spec β γ₁ t, h, ← freqOf_spec β γ₂ t]

@[simp] lemma freqOf_one (β : ℝ → G) [IsDirichletMap β] : freqOf β 1 = 0 :=
  (freqOf_eq_iff β 1 0).mpr fun _ ↦ by simp

@[simp] lemma freqOf_mul (β : ℝ → G) [IsDirichletMap β] (γ₁ γ₂ : PontryaginDual G) :
    freqOf β (γ₁ * γ₂) = freqOf β γ₁ + freqOf β γ₂ :=
  (freqOf_eq_iff β (γ₁ * γ₂) _).mpr fun t ↦ by
    rw [PontryaginDual.mul_apply, freqOf_spec, freqOf_spec, ← Circle.exp_add]
    exact congrArg Circle.exp (by ring)

@[simp] lemma freqOf_inv (β : ℝ → G) [IsDirichletMap β] (γ : PontryaginDual G) :
    freqOf β γ⁻¹ = -freqOf β γ :=
  (freqOf_eq_iff β γ⁻¹ _).mpr fun t ↦ by
    rw [PontryaginDual.inv_apply, freqOf_spec, ← Circle.exp_neg]
    exact congrArg Circle.exp (by ring)

/-- The frequency of a continuous character vanishes if and only if the character is trivial. -/
@[simp, grind =]
theorem freqOf_eq_zero_iff (β : ℝ → G) [IsDirichletMap β] {γ : PontryaginDual G} :
    freqOf β γ = 0 ↔ γ = 1 :=
  ⟨fun h ↦ freqOf_injective β (h.trans (freqOf_one β).symm), fun h ↦ h ▸ freqOf_one β⟩

@[simp] lemma freqOf_adaptedChar (ω : ι → ℝ) (β : ℝ → G) [IsAdaptedDirichletMap ω β] (i : ι) :
    freqOf β (adaptedChar ω β i) = ω i :=
  (freqOf_eq_iff β (adaptedChar ω β i) (ω i)).mpr (adaptedChar_apply_map ω β i)

end FreqOf

/-! ### 3. Ergodic Mean-Value Formula on Compact Dirichlet Groups -/

/-- **Mean-value orthogonality of imaginary-axis exponentials**:
$\lim_{T \to \infty} \frac{1}{2T} \int_{-T}^T e^{-i \xi t}\,dt$ equals $1$ if $\xi = 0$ and $0$ if
$\xi \ne 0$. -/
theorem tendsto_ergodic_mean_circle_exp (ξ : ℝ) [Decidable (ξ = 0)] :
    Tendsto (fun T : ℝ ↦ ((2 * T : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, (Circle.exp (-ξ * t) : ℂ))
      atTop (𝓝 (if ξ = 0 then 1 else 0)) := by
  split_ifs with hξ
  · subst hξ; refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have h2T : ((2 * T : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    simp only [neg_zero, zero_mul, Circle.exp_zero, Circle.coe_one,
      intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul, Complex.real_smul, mul_one]
    exact (inv_mul_cancel₀ h2T).symm
  · let c : ℂ := (-ξ : ℂ) * Complex.I
    have hc_ne : c ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hξ)) Complex.I_ne_zero
    let F : ℝ → ℂ := fun t ↦ c⁻¹ * Complex.exp (c * t)
    have hderiv : ∀ t : ℝ, HasDerivAt F (Circle.exp (-ξ * t) : ℂ) t := fun t ↦ by
      have hlin : HasDerivAt (fun u : ℝ ↦ c * (u : ℂ)) c t := by
        simpa using HasDerivAt.const_mul c
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id' t))
      convert HasDerivAt.const_mul c⁻¹ (HasDerivAt.cexp hlin) using 1
      rw [← mul_assoc, mul_comm c⁻¹ (Complex.exp (c * t)), mul_assoc,
        inv_mul_cancel₀ hc_ne, mul_one, Circle.coe_exp]
      congr 1; dsimp [c]; push_cast; ring
    have hint_eq : ∀ T : ℝ, ∫ t in (-T)..T, (Circle.exp (-ξ * t) : ℂ) = F T - F (-T) := fun T ↦
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
        ((continuous_subtypeVal.comp
          (Circle.exp.continuous.comp
            (continuous_const.mul continuous_id))).intervalIntegrable _ _)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' ?_ (by simpa using tendsto_inv_atTop_zero.const_mul |ξ|⁻¹)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hint_eq T]
    have hFT_norm : ∀ u : ℝ, ‖Complex.exp (c * u)‖ = 1 := fun u ↦ by
      have heq : Complex.exp (c * u) = (Circle.exp (-ξ * u) : ℂ) := by
        rw [Circle.coe_exp]; congr 1; dsimp [c]; push_cast; ring
      rw [heq, Circle.norm_coe]
    have hnum : ‖F T - F (-T)‖ ≤ 2 * |ξ|⁻¹ := by
      dsimp [F]; rw [← mul_sub, norm_mul, norm_inv]
      have hc_norm : ‖c‖ = |ξ| := by simp [c, Complex.norm_real]
      rw [hc_norm]
      have htri : ‖Complex.exp (c * T) - Complex.exp (c * (-T : ℝ))‖ ≤ 2 :=
        (norm_sub_le _ _).trans_eq (by rw [hFT_norm, hFT_norm]; norm_num)
      nlinarith [inv_pos.mpr (abs_pos.mpr hξ)]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc (2 * T)⁻¹ * ‖F T - F (-T)‖
        ≤ (2 * T)⁻¹ * (2 * |ξ|⁻¹) := mul_le_mul_of_nonneg_left hnum (by positivity)
      _ = |ξ|⁻¹ * T⁻¹ := by field_simp [hT.ne']

section ErgodicMean

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {β : ℝ → G} [IsDirichletMap β]

/-- **Ergodic mean-value theorem on compact Dirichlet groups (complex-valued version)**: for every
$f \in C(G, \mathbb{C})$, $\lim_{T \to \infty} \frac{1}{2T} \int_{-T}^T f(\beta(t))\,dt =
\int_G f(x)\,d\mu_G(x)$ with respect to `TauCeti.haarProb G`. -/
theorem tendsto_ergodic_mean_complex (f : C(G, ℂ)) :
    Tendsto (fun T : ℝ ↦ ((2 * T : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, f (β t))
      atTop (𝓝 (∫ x : G, f x ∂TauCeti.haarProb G)) := by
  classical
  let avg : C(G, ℂ) → ℝ → ℂ := fun g T ↦ ((2 * T : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, g (β t)
  let haarInt : C(G, ℂ) → ℂ := fun g ↦ ∫ x : G, g x ∂TauCeti.haarProb G
  have hint_R : ∀ (g : C(G, ℂ)) (T : ℝ),
      IntervalIntegrable (fun t : ℝ ↦ g (β t)) volume (-T) T := fun g T ↦
    (g.continuous.comp IsDirichletMap.continuous_map).intervalIntegrable (-T) T
  have hint_G : ∀ g : C(G, ℂ), Integrable g (TauCeti.haarProb G) := fun g ↦
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have havg_bound : ∀ (g : C(G, ℂ)) {T : ℝ}, 0 < T → ‖avg g T‖ ≤ ‖g‖ := fun g {T} hT ↦ by
    dsimp [avg]; rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hle : ‖∫ t in (-T)..T, g (β t)‖ ≤ ‖g‖ * (2 * T) := by
      simpa [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity : 0 < 2 * T)] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := -T) (b := T)
          fun t _ ↦ g.norm_coe_le_norm (β t)
    calc (2 * T)⁻¹ * ‖∫ t in (-T)..T, g (β t)‖
        ≤ (2 * T)⁻¹ * (‖g‖ * (2 * T)) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ‖g‖ := by field_simp [hT.ne']
  have hhaar_bound : ∀ g : C(G, ℂ), ‖haarInt g‖ ≤ ‖g‖ := fun g ↦
    (norm_integral_le_integral_norm _).trans <|
      (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_const _)
        (Eventually.of_forall fun x ↦ g.norm_coe_le_norm x)).trans_eq (by simp)
  have hspan : ∀ P ∈ Submodule.span ℂ (Set.range (PontryaginDual.toContinuousMap (G := G))),
      Tendsto (avg P) atTop (𝓝 (haarInt P)) := by
    intro P hP
    induction hP using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨γ, rfl⟩
      have heq_avg : avg (PontryaginDual.toContinuousMap γ) =
          fun T : ℝ ↦ ((2 * T : ℝ) : ℂ)⁻¹ *
            ∫ t in (-T)..T, (Circle.exp (-freqOf β γ * t) : ℂ) := by
        ext T; dsimp [avg]; congr 1
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [PontryaginDual.toContinuousMap_apply, freqOf_spec β γ, Circle.coe_exp]
      have heq_haar : haarInt (PontryaginDual.toContinuousMap γ) =
          if freqOf β γ = 0 then 1 else 0 := by
        dsimp [haarInt]; simp_rw [PontryaginDual.toContinuousMap_apply]
        rw [PontryaginDual.integral_eq_ite γ]
        by_cases hγ : γ = 1 <;> simp [hγ, freqOf_eq_zero_iff]
      rw [heq_avg, heq_haar]; exact tendsto_ergodic_mean_circle_exp (freqOf β γ)
    | zero =>
      have h0 : avg 0 = fun _ ↦ 0 := by ext T; simp [avg]
      have hh0 : haarInt 0 = 0 := by simp [haarInt]
      rw [h0, hh0]; exact tendsto_const_nhds
    | add u v _ _ hu hv =>
      have hadd_avg : avg (u + v) = fun T ↦ avg u T + avg v T := by
        ext T; dsimp [avg]; simp only [add_apply]
        rw [intervalIntegral.integral_add (hint_R u T) (hint_R v T), mul_add]
      rw [hadd_avg, show haarInt (u + v) = haarInt u + haarInt v from
        integral_add (hint_G u) (hint_G v)]
      exact hu.add hv
    | smul c u _ hu =>
      have hsmul_avg : avg (c • u) = fun T ↦ c * avg u T := by
        ext T; dsimp [avg]; simp only [smul_apply, smul_eq_mul]
        rw [intervalIntegral.integral_const_mul]; ring
      rw [hsmul_avg, show haarInt (c • u) = c * haarInt u from integral_const_mul c _]
      exact hu.const_mul c
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨P, hdist, hP_mem⟩ := Metric.dense_iff.mp
    (PaperLib.PontryaginDual.dense_span_toContinuousMap_of_compactSpace (G := G)) f (ε / 3)
    (by positivity)
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hdist
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp (hspan P hP_mem) (ε / 3) (by positivity)
  refine ⟨max T₀ 1, fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_right T₀ 1).trans hT)
  have hTP : dist (avg P T) (haarInt P) < ε / 3 := hT₀ T ((le_max_left T₀ 1).trans hT)
  rw [dist_eq_norm] at hTP ⊢
  have hsub_avg : avg f T - avg P T = avg (f - P) T := by
    dsimp [avg]; simp only [sub_apply]
    rw [← mul_sub, ← intervalIntegral.integral_sub (hint_R f T) (hint_R P T)]
  have hsub_haar : haarInt f - haarInt P = haarInt (f - P) :=
    (integral_sub (hint_G f) (hint_G P)).symm
  have hsplit : avg f T - haarInt f =
      (avg f T - avg P T) + (avg P T - haarInt P) - (haarInt f - haarInt P) := by ring
  rw [hsplit, hsub_avg, hsub_haar]
  calc ‖avg (f - P) T + (avg P T - haarInt P) - haarInt (f - P)‖
      ≤ ‖avg (f - P) T + (avg P T - haarInt P)‖ + ‖haarInt (f - P)‖ := norm_sub_le _ _
    _ ≤ ‖avg (f - P) T‖ + ‖avg P T - haarInt P‖ + ‖haarInt (f - P)‖ := by
        linarith [norm_add_le (avg (f - P) T) (avg P T - haarInt P)]
    _ ≤ ‖f - P‖ + ‖avg P T - haarInt P‖ + ‖f - P‖ :=
        add_le_add (add_le_add (havg_bound (f - P) hT_pos) le_rfl) (hhaar_bound (f - P))
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add hdist hTP) hdist
    _ = ε := by ring

/-- **Ergodic mean-value theorem on compact Dirichlet groups (real-valued version)**: for every
$f \in C(G, \mathbb{R})$, $\lim_{T \to \infty} \frac{1}{2T} \int_{-T}^T f(\beta(t))\,dt =
\int_G f(x)\,d\mu_G(x)$ with respect to `TauCeti.haarProb G`. -/
theorem tendsto_ergodic_mean_real (f : C(G, ℝ)) :
    Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ t in (-T)..T, f (β t))
      atTop (𝓝 (∫ x : G, f x ∂TauCeti.haarProb G)) := by
  let fC : C(G, ℂ) := ⟨fun x ↦ (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hlim :=
    Complex.continuous_re.continuousAt.tendsto.comp (tendsto_ergodic_mean_complex (β := β) fC)
  have hfun : (Complex.re ∘ fun T : ℝ ↦ ((2 * T : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, fC (β t)) =
      fun T : ℝ ↦ (2 * T)⁻¹ * ∫ t in (-T)..T, f (β t) := by
    ext T; dsimp [fC]
    rw [intervalIntegral.integral_ofReal, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  have hrhs : (∫ x : G, fC x ∂TauCeti.haarProb G).re = ∫ x : G, f x ∂TauCeti.haarProb G := by
    dsimp [fC]; rw [integral_complex_ofReal, Complex.ofReal_re]
  rwa [hfun, hrhs] at hlim

end ErgodicMean

/-! ### 4. Harmonic-Analysis Criterion for Dense Range and Canonical Examples -/

/-- **Pontryagin character criterion for dense range on compact commutative groups**: a group
homomorphism $\beta : (\mathbb{R}, +) \to G$ into a compact commutative topological group $G$ has
dense range if and only if every continuous character $\Psi \in \widehat{G}$ trivial on
$\beta(\mathbb{R})$ is trivial on $G$. -/
theorem denseRange_iff_forall_pontryaginDual_comp_eq_one {G : Type*} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {β : ℝ → G}
    (h0 : β 0 = 1) (hadd : ∀ s t : ℝ, β (s + t) = β s * β t) :
    DenseRange β ↔ ∀ Ψ : PontryaginDual G, (∀ t : ℝ, Ψ (β t) = 1) → Ψ = 1 := by
  refine ⟨fun hdense Ψ hΨ ↦ PontryaginDual.ext <| congrFun <|
    hdense.equalizer (map_continuous Ψ) continuous_const (funext hΨ), fun htriv ↦ ?_⟩
  let βHom : Multiplicative ℝ →* G :=
    { toFun := fun x ↦ β (Multiplicative.toAdd x)
      map_one' := h0
      map_mul' := fun x y ↦ hadd (Multiplicative.toAdd x) (Multiplicative.toAdd y) }
  let H : Subgroup G := (MonoidHom.range βHom).topologicalClosure
  have hH_closed : IsClosed (H : Set G) := Subgroup.isClosed_topologicalClosure _
  have hrng : ((MonoidHom.range βHom : Subgroup G) : Set G) = Set.range β := by
    ext y; exact ⟨fun ⟨z, hz⟩ ↦ ⟨Multiplicative.toAdd z, hz⟩,
      fun ⟨t, ht⟩ ↦ ⟨Multiplicative.ofAdd t, ht⟩⟩
  intro x; rw [← hrng, ← Subgroup.topologicalClosure_coe]; change x ∈ H
  by_contra hx
  obtain ⟨χbar, hχbar⟩ := PontryaginDual.exists_apply_ne_one
    (fun hq : (x : G ⧸ H) = 1 ↦ hx ((QuotientGroup.eq_one_iff x).mp hq))
  let Ψ : PontryaginDual G :=
    PontryaginDual.map ⟨QuotientGroup.mk' H, QuotientGroup.continuous_mk⟩ χbar
  have hΨ_beta : ∀ t : ℝ, Ψ (β t) = 1 := fun t ↦ by
    have hmem : β t ∈ H := by
      rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe]
      exact subset_closure ⟨Multiplicative.ofAdd t, rfl⟩
    change χbar (β t : G ⧸ H) = 1
    rw [(QuotientGroup.eq_one_iff (β t)).mpr hmem, OneHomClass.map_one]
  exact hχbar (congrArg (fun φ : PontryaginDual G ↦ φ x) (htriv Ψ hΨ_beta))

/-! #### 4(i). Circle Group for Integer and Natural Frequencies -/

/-- `(Circle, circleDirichletMap)` is adapted to $n \mapsto (n : \mathbb{R})$ (`n : ℤ`). -/
instance isAdaptedDirichletMap_int_circleDirichletMap :
    IsAdaptedDirichletMap (fun n : ℤ ↦ (n : ℝ)) circleDirichletMap where
  exists_char_lift n := ⟨PontryaginDual.zpowHom n, fun t ↦ by
    rw [PontryaginDual.zpowHom_apply, circleDirichletMap_apply, ← Circle.exp_intCast_mul]
    exact congrArg Circle.exp (by ring)⟩

/-- `(Circle, circleDirichletMap)` is adapted to $n \mapsto (n : \mathbb{R})$ (`n : ℕ`). -/
instance isAdaptedDirichletMap_nat_circleDirichletMap :
    IsAdaptedDirichletMap (fun n : ℕ ↦ (n : ℝ)) circleDirichletMap where
  exists_char_lift n := ⟨PontryaginDual.zpowHom (n : ℤ), fun t ↦ by
    rw [PontryaginDual.zpowHom_apply, circleDirichletMap_apply, ← Circle.exp_intCast_mul]
    exact congrArg Circle.exp (by push_cast; ring)⟩

/-- Character lifts on `Circle` for integer frequencies coincide with `PontryaginDual.zpowHom`. -/
@[simp, grind =]
theorem adaptedChar_int_circleDirichletMap (n : ℤ) :
    adaptedChar (fun k : ℤ ↦ (k : ℝ)) circleDirichletMap n = PontryaginDual.zpowHom n :=
  (adaptedChar_eq_iff _ _ _ _).mpr fun t ↦ by
    rw [PontryaginDual.zpowHom_apply, circleDirichletMap_apply, ← Circle.exp_intCast_mul]
    exact congrArg Circle.exp (by ring)

/-- Character lifts on `Circle` for natural frequencies coincide with `PontryaginDual.zpowHom`. -/
@[simp, grind =]
theorem adaptedChar_nat_circleDirichletMap (n : ℕ) :
    adaptedChar (fun k : ℕ ↦ (k : ℝ)) circleDirichletMap n = PontryaginDual.zpowHom (n : ℤ) :=
  (adaptedChar_eq_iff _ _ _ _).mpr fun t ↦ by
    rw [PontryaginDual.zpowHom_apply, circleDirichletMap_apply, ← Circle.exp_intCast_mul]
    exact congrArg Circle.exp (by push_cast; ring)

/-! #### 4(ii). Universal Bohr Compactification of `ℝ` -/

/-- `Multiplicative ℝ` endowed with the discrete topology, whose Pontryagin dual is `BohrReal`. -/
@[expose]
def DiscreteReal : Type := Multiplicative ℝ

/-- Commutative group structure on `DiscreteReal`. -/
instance instCommGroupDiscreteReal : CommGroup DiscreteReal :=
  inferInstanceAs (CommGroup (Multiplicative ℝ))

/-- Discrete topology `⊥` on `DiscreteReal`. -/
instance instTopologicalSpaceDiscreteReal : TopologicalSpace DiscreteReal := ⊥

/-- `DiscreteTopology` witness for `DiscreteReal`. -/
instance instDiscreteTopologyDiscreteReal : DiscreteTopology DiscreteReal := ⟨rfl⟩

/-- Topological group structure on `DiscreteReal`. -/
instance instIsTopologicalGroupDiscreteReal : IsTopologicalGroup DiscreteReal where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

/-- Borel measurable space on `PontryaginDual DiscreteReal`. -/
instance instMeasurableSpacePontryaginDualDiscreteReal :
    MeasurableSpace (PontryaginDual DiscreteReal) := borel (PontryaginDual DiscreteReal)

/-- `BorelSpace` witness on `PontryaginDual DiscreteReal`. -/
instance instBorelSpacePontryaginDualDiscreteReal :
    BorelSpace (PontryaginDual DiscreteReal) := ⟨rfl⟩

/-- The **Bohr compactification** $\overline{\mathbb{R}} = \widehat{\mathbb{R}_{\mathrm{disc}}}$ of
the real line, realized as the compact Hausdorff Pontryagin dual of `DiscreteReal`. -/
abbrev BohrReal : Type := PontryaginDual DiscreteReal

/-- The canonical dense-range Bohr homomorphism $\beta_{\mathrm{Bohr}} : \mathbb{R} \to
\overline{\mathbb{R}}$, sending $t \in \mathbb{R}$ to $\xi \mapsto e^{-i t \xi}$. -/
def bohrMap (t : ℝ) : BohrReal where
  toFun ξ := Circle.exp (-t * Multiplicative.toAdd ξ)
  map_one' := by change Circle.exp (-t * Multiplicative.toAdd (1 : Multiplicative ℝ)) = 1; simp
  map_mul' ξ₁ ξ₂ := by
    let x₁ : Multiplicative ℝ := ξ₁; let x₂ : Multiplicative ℝ := ξ₂
    change Circle.exp (-t * Multiplicative.toAdd (x₁ * x₂)) =
      Circle.exp (-t * Multiplicative.toAdd x₁) * Circle.exp (-t * Multiplicative.toAdd x₂)
    rw [toAdd_mul, mul_add, Circle.exp_add]
  continuous_toFun := continuous_of_discreteTopology

lemma bohrMap_def (t : ℝ) :
    (bohrMap t : DiscreteReal → Circle) = fun ξ ↦ Circle.exp (-t * Multiplicative.toAdd ξ) := by
  rfl

@[simp, grind =]
lemma bohrMap_apply (t : ℝ) (ξ : DiscreteReal) :
    bohrMap t ξ = Circle.exp (-t * Multiplicative.toAdd ξ) := by rfl

@[simp]
lemma bohrMap_zero : bohrMap 0 = 1 := PontryaginDual.ext fun ξ ↦ by simp [bohrMap_apply]

lemma bohrMap_add (s t : ℝ) : bohrMap (s + t) = bohrMap s * bohrMap t :=
  PontryaginDual.ext fun ξ ↦ by
    rw [PontryaginDual.mul_apply, bohrMap_apply, bohrMap_apply, bohrMap_apply, ← Circle.exp_add]
    exact congrArg Circle.exp (by ring)

/-- `(BohrReal, bohrMap)` is a Dirichlet group. -/
instance isDirichletMap_bohrMap : IsDirichletMap bohrMap where
  map_zero := bohrMap_zero
  map_add := bohrMap_add
  continuous_map :=
    ContinuousMonoidHom.continuous_of_continuous_uncurry bohrMap <|
      continuous_prod_of_discrete_right.mpr fun _ ↦
        Circle.exp.continuous.comp (continuous_neg.mul continuous_const)
  denseRange_map := by
    refine (denseRange_iff_forall_pontryaginDual_comp_eq_one bohrMap_zero bohrMap_add).mpr
      fun Ψ hΨ ↦ ?_
    obtain ⟨ξ, rfl⟩ := (PontryaginDual.evalContinuousMulEquivOfDiscrete DiscreteReal).surjective Ψ
    let r : ℝ := Multiplicative.toAdd (ξ : Multiplicative ℝ)
    have hr0 : r = 0 := eq_of_forall_circle_exp_neg_mul_eq fun t ↦ by
      have ht := hΨ t
      rw [PontryaginDual.evalContinuousMulEquivOfDiscrete_apply, bohrMap_apply] at ht
      have heq : Circle.exp (-r * t) = Circle.exp (-t * Multiplicative.toAdd ξ) :=
        congrArg Circle.exp (by dsimp [r]; ring)
      simpa only [neg_zero, zero_mul, Circle.exp_zero] using heq.trans ht
    have hξ1 : ξ = 1 := by
      change (ξ : Multiplicative ℝ) = (1 : Multiplicative ℝ)
      exact Multiplicative.toAdd.injective (hr0.trans (toAdd_one (α := ℝ)).symm)
    subst hξ1; exact map_one (PontryaginDual.evalContinuousMulEquivOfDiscrete DiscreteReal)

/-- Canonical constructor embedding $(\mathbb{R}, +)$ into `DiscreteReal`. -/
def DiscreteReal.ofAdd (r : ℝ) : DiscreteReal := Multiplicative.ofAdd r

lemma DiscreteReal.ofAdd_def (r : ℝ) : DiscreteReal.ofAdd r = Multiplicative.ofAdd r := by rfl

@[simp, grind =]
lemma DiscreteReal.toAdd_ofAdd (r : ℝ) : Multiplicative.toAdd (DiscreteReal.ofAdd r) = r :=
  _root_.toAdd_ofAdd r

/-- Point-evaluation character $\chi \mapsto \chi(\lambda)$ on `BohrReal` for
$\lambda \in \mathbb{R}$. -/
def bohrEvalChar (r : ℝ) : PontryaginDual BohrReal :=
  PontryaginDual.evalHom DiscreteReal (DiscreteReal.ofAdd r)

lemma bohrEvalChar_def (r : ℝ) :
    bohrEvalChar r = PontryaginDual.evalHom DiscreteReal (DiscreteReal.ofAdd r) := by rfl

@[simp, grind =]
lemma bohrEvalChar_apply (r : ℝ) (χ : BohrReal) :
    bohrEvalChar r χ = χ (DiscreteReal.ofAdd r) := by
  rw [bohrEvalChar_def, PontryaginDual.evalHom_apply]

private lemma bohrEvalChar_bohrMap_eq (r t : ℝ) :
    bohrEvalChar r (bohrMap t) = Circle.exp (-r * t) := by
  rw [bohrEvalChar_apply, bohrMap_apply, DiscreteReal.toAdd_ofAdd]
  exact congrArg Circle.exp (by ring)

/-- **Universal adaptation of `BohrReal`**: `(BohrReal, bohrMap)` is $\omega$-adapted for *every*
index type $\iota$ and *every* frequency family $\omega : \iota \to \mathbb{R}$. -/
instance isAdaptedDirichletMap_bohrMap {ι : Type*} (ω : ι → ℝ) :
    IsAdaptedDirichletMap ω bohrMap where
  exists_char_lift i := ⟨bohrEvalChar (ω i), bohrEvalChar_bohrMap_eq (ω i)⟩

/-- Character lifts on `BohrReal` coincide with point evaluation `bohrEvalChar (ω i)`. -/
@[simp, grind =]
theorem adaptedChar_bohrMap {ι : Type*} (ω : ι → ℝ) (i : ι) :
    adaptedChar ω bohrMap i = bohrEvalChar (ω i) :=
  (adaptedChar_eq_iff ω bohrMap i _).mpr (bohrEvalChar_bohrMap_eq (ω i))

/-! #### 4(iii)(a). Kronecker Torus for `ℚ`-Linearly Independent Frequencies -/

/-- The Kronecker torus homomorphism $\beta_s : \mathbb{R} \to (\iota \to \mathrm{Circle})$,
$\beta_s(t)_j = e^{-i s(j) t}$, associated with $s : \iota \to \mathbb{R}$. -/
def kroneckerTorusMap {ι : Type*} (s : ι → ℝ) (t : ℝ) : ι → Circle :=
  fun j ↦ Circle.exp (-s j * t)

lemma kroneckerTorusMap_def {ι : Type*} (s : ι → ℝ) (t : ℝ) :
    kroneckerTorusMap s t = fun j ↦ Circle.exp (-s j * t) := by rfl

@[simp, grind =]
lemma kroneckerTorusMap_apply {ι : Type*} (s : ι → ℝ) (t : ℝ) (j : ι) :
    kroneckerTorusMap s t j = Circle.exp (-s j * t) := by rfl

/-- Evaluation of `PontryaginDual.piCircleMonomial e` along `kroneckerTorusMap s`. -/
@[grind =]
theorem piCircleMonomial_kroneckerTorusMap_apply {ι : Type*} (s : ι → ℝ) (e : ι →₀ ℤ) (t : ℝ) :
    PontryaginDual.piCircleMonomial e (kroneckerTorusMap s t) =
      Circle.exp (-(e.sum fun j k ↦ (k : ℝ) * s j) * t) := by
  classical
  rw [PontryaginDual.piCircleMonomial_apply, Finsupp.prod, Finsupp.sum]
  have hprod : ∀ F : Finset ι, ∏ j ∈ F, kroneckerTorusMap s t j ^ e j =
      Circle.exp (-(∑ j ∈ F, (e j : ℝ) * s j) * t) := fun F ↦ by
    induction F using Finset.induction_on with
    | empty => simp
    | insert a F ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, kroneckerTorusMap_apply,
        ← Circle.exp_intCast_mul, ← Circle.exp_add]
      exact congrArg Circle.exp (by ring)
  exact hprod e.support

@[simp]
lemma kroneckerTorusMap_zero {ι : Type*} (s : ι → ℝ) : kroneckerTorusMap s 0 = 1 :=
  funext fun j ↦ by simp [kroneckerTorusMap_apply]

lemma kroneckerTorusMap_add {ι : Type*} (s : ι → ℝ) (u v : ℝ) :
    kroneckerTorusMap s (u + v) = kroneckerTorusMap s u * kroneckerTorusMap s v :=
  funext fun j ↦ by
    rw [Pi.mul_apply, kroneckerTorusMap_apply, kroneckerTorusMap_apply, kroneckerTorusMap_apply,
      ← Circle.exp_add]
    exact congrArg Circle.exp (by ring)

/-- **Kronecker torus theorem (arbitrary index type)**: if $s : \iota \to \mathbb{R}$ is
$\mathbb{Q}$-linearly independent, then `kroneckerTorusMap s` is a Dirichlet map into
$\iota \to \mathrm{Circle}$. -/
theorem isDirichletMap_kroneckerTorusMap {ι : Type*} {s : ι → ℝ}
    (hs : LinearIndependent ℚ s) : IsDirichletMap (kroneckerTorusMap s) where
  map_zero := kroneckerTorusMap_zero s
  map_add := kroneckerTorusMap_add s
  continuous_map := continuous_pi fun _ ↦
    Circle.exp.continuous.comp (continuous_const.mul continuous_id)
  denseRange_map := by
    refine (denseRange_iff_forall_pontryaginDual_comp_eq_one
      (kroneckerTorusMap_zero s) (kroneckerTorusMap_add s)).mpr fun Ψ hΨ ↦ ?_
    obtain ⟨e, rfl⟩ := PontryaginDual.surjective_piCircleMonomial Ψ
    have hsum0 : (e.sum fun j k ↦ (k : ℝ) * s j) = 0 :=
      eq_of_forall_circle_exp_neg_mul_eq fun t ↦ by
        have ht := hΨ t; rw [piCircleMonomial_kroneckerTorusMap_apply] at ht
        simpa only [neg_zero, zero_mul, Circle.exp_zero] using ht
    let eQ : ι →₀ ℚ := e.mapRange (Int.cast : ℤ → ℚ) Int.cast_zero
    have hcomb : Finsupp.linearCombination ℚ s eQ = 0 := by
      rw [Finsupp.linearCombination_apply]
      have hsupp : (eQ.sum fun j q ↦ q • s j) = e.sum fun j k ↦ (k : ℝ) * s j :=
        (Finsupp.sum_mapRange_index (fun _ ↦ by simp)).trans <|
          Finsupp.sum_congr fun _ _ ↦ by rw [Rat.smul_def, Rat.cast_intCast]
      rw [hsupp, hsum0]
    have heQ0 : eQ = 0 := linearIndependent_iff.mp hs eQ hcomb
    have he0 : e = 0 := by
      ext j; exact Int.cast_eq_zero.mp (congrArg (fun f : ι →₀ ℚ ↦ f j) heQ0)
    rw [he0, PontryaginDual.piCircleMonomial_zero]

/-- When $s : \iota \to \mathbb{R}$ is $\mathbb{Q}$-linearly independent, `kroneckerTorusMap s` is
an $s$-adapted Dirichlet map. -/
theorem isAdaptedDirichletMap_kroneckerTorusMap {ι : Type*} {s : ι → ℝ}
    (hs : LinearIndependent ℚ s) : IsAdaptedDirichletMap s (kroneckerTorusMap s) :=
  { toIsDirichletMap := isDirichletMap_kroneckerTorusMap hs
    exists_char_lift := fun j ↦
      ⟨PontryaginDual.piCircleMonomial (Finsupp.single j 1), fun t ↦ by
        rw [piCircleMonomial_kroneckerTorusMap_apply, Finsupp.sum_single_index (by simp)]; simp⟩ }

/-- Coordinate character-lift identification on a Kronecker torus. -/
theorem adaptedChar_kroneckerTorusMap {ι : Type*} {s : ι → ℝ}
    (hs : LinearIndependent ℚ s) (j : ι) :
    @adaptedChar _ _ _ _ s (kroneckerTorusMap s) (isAdaptedDirichletMap_kroneckerTorusMap hs) j =
      PontryaginDual.piCircleMonomial (Finsupp.single j 1) := by
  let inst := isAdaptedDirichletMap_kroneckerTorusMap hs
  refine (adaptedChar_eq_iff s (kroneckerTorusMap s) j _).mpr fun t ↦ ?_
  rw [piCircleMonomial_kroneckerTorusMap_apply, Finsupp.sum_single_index (by simp)]; simp

/-! #### 4(iii)(b). Prime Logarithms and the Countable Kronecker Torus -/

private lemma prime_nth_prime (k : ℕ) : (Nat.nth Nat.Prime k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k

private lemma factorization_prod_nth_prime_pow (S : Finset ℕ) [DecidableEq ℕ]
    (f : ℕ → ℕ) (k₀ : ℕ) :
    (∏ k ∈ S, Nat.nth Nat.Prime k ^ f k).factorization (Nat.nth Nat.Prime k₀) =
      if k₀ ∈ S then f k₀ else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hpow_ne : ∀ k : ℕ, Nat.nth Nat.Prime k ^ f k ≠ 0 := fun k ↦
      pow_ne_zero _ (prime_nth_prime k).ne_zero
    have hprod_ne : ∏ k ∈ S, Nat.nth Nat.Prime k ^ f k ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ hpow_ne k
    rw [Finset.prod_insert ha, Nat.factorization_mul (hpow_ne a) hprod_ne, add_apply,
      (prime_nth_prime a).factorization_pow, Finsupp.single_apply, ih]
    by_cases hka : k₀ = a
    · subst hka; simp [ha]
    · have hne : Nat.nth Nat.Prime k₀ ≠ Nat.nth Nat.Prime a := fun heq ↦
        hka (Nat.nth_injective Nat.infinite_setOfPred_prime heq)
      simp [hka, hne]

/-- **$\mathbb{Q}$-linear independence of prime logarithms** ($\log 2, \log 3, \log 5, \dots$):
the family $k \mapsto \log p_k$ ($p_k = \mathrm{Nat.nth}\,\mathrm{Nat.Prime}\,k$) is linearly
independent over $\mathbb{Q}$ in $\mathbb{R}$. -/
theorem linearIndependent_rat_log_nth_prime :
    LinearIndependent ℚ (fun k : ℕ ↦ Real.log (Nat.nth Nat.Prime k : ℝ)) := by
  classical
  rw [linearIndependent_iff]; intro c hc; rw [Finsupp.linearCombination_apply, Finsupp.sum] at hc
  let D : ℕ := ∏ k ∈ c.support, (c k).den
  have hD_pos : 0 < D := Finset.prod_pos fun k _ ↦ (c k).pos
  let m : ℕ → ℤ := fun k ↦ (c k).num * ((D / (c k).den : ℕ) : ℤ)
  have hm_cast : ∀ k ∈ c.support, (m k : ℚ) = (D : ℚ) * c k := fun k hk ↦ by
    set q : ℚ := c k
    have hdvd : q.den ∣ D := Finset.dvd_prod_of_mem (fun j ↦ (c j).den) hk
    have hD_eq : ((D / q.den : ℕ) : ℚ) * (q.den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    calc (m k : ℚ) = (q.num : ℚ) * ((D / q.den : ℕ) : ℚ) := by dsimp [m, q]; push_cast; rfl
      _ = (D : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by
          field_simp [hden_ne]; linear_combination (q.num : ℚ) * hD_eq
      _ = (D : ℚ) * q := by rw [q.num_div_den]
  have hsum_int : ∑ k ∈ c.support, (m k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ) = 0 := by
    have hmul : (D : ℝ) * ∑ k ∈ c.support, c k • Real.log (Nat.nth Nat.Prime k : ℝ) = 0 := by
      rw [hc, mul_zero]
    rw [Finset.mul_sum] at hmul
    refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans hmul
    rw [Rat.smul_def, ← mul_assoc]; congr 1; exact_mod_cast hm_cast k hk
  let a : ℕ → ℕ := fun k ↦ (max (m k) 0).toNat
  let b : ℕ → ℕ := fun k ↦ (max (-m k) 0).toNat
  have hab_diff : ∀ k : ℕ, m k = (a k : ℤ) - (b k : ℤ) := fun k ↦ by dsimp [a, b]; omega
  have hsum_eq : ∑ k ∈ c.support, (a k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ) =
      ∑ k ∈ c.support, (b k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ) := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hsum_int]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← sub_mul]; congr 1; exact_mod_cast (hab_diff k).symm
  have hexp_prod : ∀ f : ℕ → ℕ,
      Real.exp (∑ k ∈ c.support, (f k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ)) =
        ((∏ k ∈ c.support, Nat.nth Nat.Prime k ^ f k : ℕ) : ℝ) := fun f ↦ by
    rw [Real.exp_sum, Nat.cast_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [Real.exp_natCast_mul, Real.exp_log (Nat.cast_pos.mpr (prime_nth_prime k).pos), Nat.cast_pow]
  have hprod_nat : ∏ k ∈ c.support, Nat.nth Nat.Prime k ^ a k =
      ∏ k ∈ c.support, Nat.nth Nat.Prime k ^ b k :=
    Nat.cast_injective (R := ℝ) (by rw [← hexp_prod a, ← hexp_prod b, hsum_eq])
  ext k₀; rw [FunLike.coe_zero, Pi.zero_apply]
  by_cases hk₀ : k₀ ∈ c.support
  · have ha_eq_b : a k₀ = b k₀ := by
      have hfac := congrArg (fun N : ℕ ↦ N.factorization (Nat.nth Nat.Prime k₀)) hprod_nat
      simpa [factorization_prod_nth_prime_pow, hk₀] using hfac
    have hm0 : m k₀ = 0 := by rw [hab_diff k₀, ha_eq_b, sub_self]
    have hmul0 : (D : ℚ) * c k₀ = 0 := by rw [← hm_cast k₀ hk₀, hm0, Int.cast_zero]
    exact (mul_eq_zero.mp hmul0).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')
  · exact Finsupp.notMem_support_iff.mp hk₀

/-- Finitely supported prime-exponent vector $\alpha(n) \in \mathbb{N} \to_0 \mathbb{Z}$ sending
$k \mapsto \mathrm{ord}_{p_k}(n)$ ($p_k = \mathrm{Nat.nth}\,\mathrm{Nat.Prime}\,k$). -/
def primeExpVec (n : ℕ) : ℕ →₀ ℤ :=
  Finsupp.comapDomain (Nat.nth Nat.Prime)
    (n.factorization.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero)
    (Nat.nth_injective Nat.infinite_setOfPred_prime).injOn

lemma primeExpVec_def (n : ℕ) :
    primeExpVec n = Finsupp.comapDomain (Nat.nth Nat.Prime)
      (n.factorization.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero)
      (Nat.nth_injective Nat.infinite_setOfPred_prime).injOn := by rfl

/-- Coordinate evaluation of `primeExpVec n` at prime index $k$. -/
@[simp, grind =]
theorem primeExpVec_apply (n k : ℕ) :
    primeExpVec n k = (n.factorization (Nat.nth Nat.Prime k) : ℤ) := by
  rw [primeExpVec_def, Finsupp.comapDomain_apply, Finsupp.mapRange_apply]

@[simp] lemma primeExpVec_zero : primeExpVec 0 = 0 := by ext k; simp [primeExpVec_apply]

/-- `primeExpVec 1 = 0`. -/
@[simp] theorem primeExpVec_one : primeExpVec 1 = 0 := by ext k; simp [primeExpVec_apply]

/-- Additivity of `primeExpVec` on products of nonzero natural numbers. -/
theorem primeExpVec_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    primeExpVec (a * b) = primeExpVec a + primeExpVec b := by
  ext k; simp [primeExpVec_apply, Nat.factorization_mul ha hb]

/-- Expansion of $\log n$ ($n \ge 1$) in the prime-logarithm basis via `primeExpVec n`. -/
theorem log_eq_sum_primeExpVec {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) =
      (primeExpVec n).sum fun k e ↦ (e : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ) := by
  classical
  have hn0 : n ≠ 0 := by omega
  have hprod_self : ∏ k ∈ (primeExpVec n).support,
      Nat.nth Nat.Prime k ^ n.factorization (Nat.nth Nat.Prime k) = n := by
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Finsupp.prod]
    refine Finset.prod_nbij (Nat.nth Nat.Prime) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro k hk; rw [Finsupp.mem_support_iff, primeExpVec_apply, Nat.cast_ne_zero] at hk
      exact Finsupp.mem_support_iff.mpr hk
    · exact (Nat.nth_injective Nat.infinite_setOfPred_prime).injOn
    · intro p hp; rw [Finset.mem_coe] at hp
      obtain ⟨k, rfl⟩ := Nat.subset_range_nth
        (Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp))
      refine ⟨k, Finset.mem_coe.mpr ?_, rfl⟩
      rw [Finsupp.mem_support_iff, primeExpVec_apply, Nat.cast_ne_zero]
      exact Finsupp.mem_support_iff.mp hp
  have hcast : (n : ℝ) = ∏ k ∈ (primeExpVec n).support,
      (Nat.nth Nat.Prime k : ℝ) ^ n.factorization (Nat.nth Nat.Prime k) := by
    have hc := congrArg (Nat.cast : ℕ → ℝ) hprod_self.symm; push_cast at hc; exact hc
  rw [hcast, Real.log_prod (fun k _ ↦ pow_ne_zero _
    (Nat.cast_ne_zero.mpr (prime_nth_prime k).ne_zero)), Finsupp.sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.log_pow, primeExpVec_apply, Int.cast_natCast]

/-- The **countable Kronecker homomorphism** $\beta_{\mathrm{Kron}} : \mathbb{R} \to
(\mathbb{N} \to \mathrm{Circle})$, sending $t \mapsto (e^{-i t \log p_k})_{k \in \mathbb{N}}$. -/
def ordinaryKroneckerMap : ℝ → (ℕ → Circle) :=
  kroneckerTorusMap (fun k : ℕ ↦ Real.log (Nat.nth Nat.Prime k : ℝ))

lemma ordinaryKroneckerMap_def :
    ordinaryKroneckerMap = kroneckerTorusMap (fun k : ℕ ↦ Real.log (Nat.nth Nat.Prime k : ℝ)) := by
  rfl

@[simp, grind =]
lemma ordinaryKroneckerMap_apply (t : ℝ) (k : ℕ) :
    ordinaryKroneckerMap t k = Circle.exp (-Real.log (Nat.nth Nat.Prime k : ℝ) * t) := by rfl

/-- `(ℕ → Circle, ordinaryKroneckerMap)` is a Dirichlet group. -/
instance isDirichletMap_ordinaryKroneckerMap : IsDirichletMap ordinaryKroneckerMap :=
  isDirichletMap_kroneckerTorusMap linearIndependent_rat_log_nth_prime

/-- Evaluation of `piCircleMonomial (primeExpVec n)` along `ordinaryKroneckerMap` ($n \ge 1$). -/
theorem piCircleMonomial_primeExpVec_ordinaryKroneckerMap {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    PontryaginDual.piCircleMonomial (primeExpVec n) (ordinaryKroneckerMap t) =
      Circle.exp (-Real.log (n : ℝ) * t) := by
  rw [ordinaryKroneckerMap_def, piCircleMonomial_kroneckerTorusMap_apply,
    ← log_eq_sum_primeExpVec hn]

/-- `(ℕ → Circle, ordinaryKroneckerMap)` is adapted to $n \mapsto \log n$ on `ℕ+`. -/
instance isAdaptedDirichletMap_pnat_ordinaryKroneckerMap :
    IsAdaptedDirichletMap (fun n : ℕ+ ↦ Real.log (n : ℝ)) ordinaryKroneckerMap where
  exists_char_lift n :=
    ⟨PontryaginDual.piCircleMonomial (primeExpVec n),
      piCircleMonomial_primeExpVec_ordinaryKroneckerMap n.pos⟩

/-- `(ℕ → Circle, ordinaryKroneckerMap)` is adapted to $n \mapsto \log n$ on `{n : ℕ // 1 ≤ n}`. -/
instance isAdaptedDirichletMap_subtype_ordinaryKroneckerMap :
    IsAdaptedDirichletMap (fun n : {n : ℕ // 1 ≤ n} ↦ Real.log (n.val : ℝ))
      ordinaryKroneckerMap where
  exists_char_lift n :=
    ⟨PontryaginDual.piCircleMonomial (primeExpVec n.val),
      piCircleMonomial_primeExpVec_ordinaryKroneckerMap n.property⟩

/-- Character lifts on `ℕ → Circle` for `ℕ+`-indexed logarithmic frequencies. -/
@[simp, grind =]
theorem adaptedChar_pnat_ordinaryKroneckerMap (n : ℕ+) :
    adaptedChar (fun m : ℕ+ ↦ Real.log (m : ℝ)) ordinaryKroneckerMap n =
      PontryaginDual.piCircleMonomial (primeExpVec n) :=
  (adaptedChar_eq_iff _ _ _ _).mpr (piCircleMonomial_primeExpVec_ordinaryKroneckerMap n.pos)

/-- Character lifts on `ℕ → Circle` for `{n : ℕ // 1 ≤ n}`-indexed logarithmic frequencies. -/
@[simp, grind =]
theorem adaptedChar_subtype_ordinaryKroneckerMap (n : {m : ℕ // 1 ≤ m}) :
    adaptedChar (fun m : {m : ℕ // 1 ≤ m} ↦ Real.log (m.val : ℝ)) ordinaryKroneckerMap n =
      PontryaginDual.piCircleMonomial (primeExpVec n.val) :=
  (adaptedChar_eq_iff _ _ _ _).mpr (piCircleMonomial_primeExpVec_ordinaryKroneckerMap n.property)

end DirichletGroup

end
