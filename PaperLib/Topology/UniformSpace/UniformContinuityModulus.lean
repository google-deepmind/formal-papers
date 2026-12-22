module

public import Mathlib.NumberTheory.Real.Irrational
public import TauCeti.Analysis.BoxIntegral.IntervalIntegral

/-!
# Moduli of Uniform Continuity and Quantitative Riemann Integrability

This module develops quantitative dyadic moduli of uniform continuity
(`IsModulusOfUniformContinuityOn`) and effective uniform continuity
(`EffectivelyUniformlyContinuousOn`) for maps between pseudo-metric spaces, their functoriality and
algebraic closure properties for maps into seminormed additive commutative groups, classical
equivalences with `UniformContinuousOn` and (on compact subsets) `ContinuousOn`, explicit moduli
for dyadic-Lipschitz maps and for monomial, polynomial, and square-root functions on $[0, 1]$, and
quantitative Riemann box-integral error and Cauchy bounds on `TauCeti.BoxIntegral.intervalBox`.

## Main declarations

- `IsModulusOfUniformContinuityOn`, `EffectivelyUniformlyContinuousOn`,
  `EffectivelyUniformlyContinuousOn.modulus`: dyadic moduli of uniform continuity and effective
  uniform continuity on subsets of pseudo-metric spaces.
- `effectivelyUniformlyContinuousOn_iff_uniformContinuousOn`,
  `effectivelyUniformlyContinuousOn_iff_continuousOn`: equivalence with metric uniform continuity
  on arbitrary sets and with continuity on compact sets.
- `isModulusOfUniformContinuityOn_pow_Icc`, `exists_lipschitz_two_pow_polynomial_eval_Icc`,
  `effectivelyUniformlyContinuousOn_polynomial_eval_Icc`,
  `isModulusOfUniformContinuityOn_sqrt_Icc`: explicit moduli on $[0, 1]$ for monomials,
  polynomials, and $\sqrt{\cdot}$.
- `IsModulusOfUniformContinuityOn.hasIntegral_riemann_intervalBox`,
  `IsModulusOfUniformContinuityOn.abs_integralSum_sub_integral_le_of_mesh_lt`,
  `IsModulusOfUniformContinuityOn.abs_integralSum_sub_integralSum_le_of_mesh_lt`,
  `IsModulusOfUniformContinuityOn.abs_integralSum_sub_integralSum_lt_of_mesh_lt`: Riemann box
  integrability and quantitative Henstock–Riemann sum error and Cauchy discrepancy bounds on
  `TauCeti.BoxIntegral.intervalBox`.
- `ratIndicator`, `not_integrable_riemann_ratIndicator_unitIntervalBox`,
  `not_effectivelyUniformlyContinuousOn_ratIndicator_Icc`,
  `exists_not_effectivelyUniformlyContinuousOn_Icc`: Dirichlet's rational indicator and its
  non-Riemann-integrability on $(0, 1]$ and non-effective-uniform-continuity on $[0, 1]$.
-/

public section

section DyadicPowHelpers

private lemma two_zpow_neg_le_of_le {a b : ℕ} (hab : a ≤ b) :
    (2 : ℝ) ^ (-(b : ℤ)) ≤ (2 : ℝ) ^ (-(a : ℤ)) :=
  zpow_le_zpow_right₀ (by norm_num) (by omega)

private lemma two_zpow_neg_succ_add_self (n : ℕ) :
    (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) + (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(n : ℤ)) := by
  have h1 : (-((n + 1 : ℕ) : ℤ)) = -(n : ℤ) - 1 := by omega
  rw [h1, zpow_sub₀ two_ne_zero, zpow_one]; ring

private lemma two_pow_mul_two_zpow_neg_add (n k : ℕ) :
    (2 : ℝ) ^ k * (2 : ℝ) ^ (-((n + k : ℕ) : ℤ)) = (2 : ℝ) ^ (-(n : ℤ)) := by
  rw [← zpow_natCast (2 : ℝ) k, ← zpow_add₀ two_ne_zero]; congr 1; omega

private lemma exists_two_zpow_neg_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, (2 : ℝ) ^ (-(n : ℤ)) < ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (2 : ℝ)⁻¹ < 1 by norm_num)
  exact ⟨n, by simpa [zpow_neg, inv_pow] using hn⟩

end DyadicPowHelpers

section PseudoMetricSpace

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A function $\omega : \mathbb{N} \to \mathbb{N}$ is a dyadic modulus of uniform continuity for
$f : X \to Y$ on $s \subseteq X$ between pseudo-metric spaces if $d(x, y) < 2^{-\omega(n)}$ implies
$d(f(x), f(y)) < 2^{-n}$ for all $n \in \mathbb{N}$ and $x, y \in s$. -/
@[expose]
def IsModulusOfUniformContinuityOn (f : X → Y) (s : Set X) (ω : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) ⦃x y : X⦄, x ∈ s → y ∈ s →
    dist x y < (2 : ℝ) ^ (-(ω n : ℤ)) → dist (f x) (f y) < (2 : ℝ) ^ (-(n : ℤ))

/-- Unfolding characterization of `IsModulusOfUniformContinuityOn`. -/
lemma isModulusOfUniformContinuityOn_iff {f : X → Y} {s : Set X} {ω : ℕ → ℕ} :
    IsModulusOfUniformContinuityOn f s ω ↔
      ∀ (n : ℕ) ⦃x y : X⦄, x ∈ s → y ∈ s →
        dist x y < (2 : ℝ) ^ (-(ω n : ℤ)) → dist (f x) (f y) < (2 : ℝ) ^ (-(n : ℤ)) := Iff.rfl

/-- A map $f : X \to Y$ between pseudo-metric spaces is effectively uniformly continuous on
$s \subseteq X$ if it admits a dyadic modulus of uniform continuity $\omega : \mathbb{N} \to
\mathbb{N}$ on $s$. -/
@[expose]
def EffectivelyUniformlyContinuousOn (f : X → Y) (s : Set X) : Prop :=
  ∃ ω : ℕ → ℕ, IsModulusOfUniformContinuityOn f s ω

/-- Unfolding characterization of `EffectivelyUniformlyContinuousOn`. -/
lemma effectivelyUniformlyContinuousOn_iff {f : X → Y} {s : Set X} :
    EffectivelyUniformlyContinuousOn f s ↔ ∃ ω : ℕ → ℕ, IsModulusOfUniformContinuityOn f s ω := .rfl

/-- Chosen modulus of uniform continuity for an effectively uniformly continuous map on $s$. -/
@[expose]
noncomputable def EffectivelyUniformlyContinuousOn.modulus {f : X → Y} {s : Set X}
    (hf : EffectivelyUniformlyContinuousOn f s) : ℕ → ℕ := hf.choose

/-- Definitional unfolding of `EffectivelyUniformlyContinuousOn.modulus`. -/
lemma EffectivelyUniformlyContinuousOn.modulus_def {f : X → Y} {s : Set X}
    (hf : EffectivelyUniformlyContinuousOn f s) : hf.modulus = hf.choose := rfl

/-- The chosen modulus `hf.modulus` satisfies `IsModulusOfUniformContinuityOn`. -/
lemma EffectivelyUniformlyContinuousOn.isModulusOfUniformContinuityOn_modulus {f : X → Y}
    {s : Set X} (hf : EffectivelyUniformlyContinuousOn f s) :
    IsModulusOfUniformContinuityOn f s hf.modulus := hf.choose_spec

/-- Any two points $x, y \in s$ within $2^{-\mathrm{modulus}(n)}$ have images within $2^{-n}$. -/
lemma EffectivelyUniformlyContinuousOn.dist_lt {f : X → Y} {s : Set X}
    (hf : EffectivelyUniformlyContinuousOn f s) (n : ℕ) {x y : X} (hx : x ∈ s) (hy : y ∈ s)
    (hxy : dist x y < (2 : ℝ) ^ (-(hf.modulus n : ℤ))) :
    dist (f x) (f y) < (2 : ℝ) ^ (-(n : ℤ)) :=
  hf.isModulusOfUniformContinuityOn_modulus n hx hy hxy

/-- Pointwise larger functions preserve `IsModulusOfUniformContinuityOn`. -/
lemma IsModulusOfUniformContinuityOn.mono {f : X → Y} {s : Set X} {ω ω' : ℕ → ℕ}
    (hω : IsModulusOfUniformContinuityOn f s ω) (hle : ∀ n, ω n ≤ ω' n) :
    IsModulusOfUniformContinuityOn f s ω' :=
  fun n _ _ hx hy hxy ↦ hω n hx hy (lt_of_lt_of_le hxy (two_zpow_neg_le_of_le (hle n)))

/-- Restricting to a subset preserves `IsModulusOfUniformContinuityOn`. -/
lemma IsModulusOfUniformContinuityOn.mono_set {f : X → Y} {s t : Set X} {ω : ℕ → ℕ}
    (hω : IsModulusOfUniformContinuityOn f s ω) (hts : t ⊆ s) :
    IsModulusOfUniformContinuityOn f t ω :=
  fun n _ _ hx hy hxy ↦ hω n (hts hx) (hts hy) hxy

/-- Restricting to a subset preserves `EffectivelyUniformlyContinuousOn`. -/
lemma EffectivelyUniformlyContinuousOn.mono_set {f : X → Y} {s t : Set X}
    (hf : EffectivelyUniformlyContinuousOn f s) (hts : t ⊆ s) :
    EffectivelyUniformlyContinuousOn f t :=
  ⟨hf.modulus, hf.isModulusOfUniformContinuityOn_modulus.mono_set hts⟩

/-- Pointwise equality on $s$ transfers `IsModulusOfUniformContinuityOn`. -/
lemma IsModulusOfUniformContinuityOn.congr {f g : X → Y} {s : Set X} {ω : ℕ → ℕ}
    (hf : IsModulusOfUniformContinuityOn f s ω) (hfg : Set.EqOn f g s) :
    IsModulusOfUniformContinuityOn g s ω := by
  intro n x y hx hy hxy; rw [← hfg hx, ← hfg hy]; exact hf n hx hy hxy

/-- Maps agreeing on $s$ admit the same moduli of uniform continuity on $s$. -/
lemma isModulusOfUniformContinuityOn_congr {f g : X → Y} {s : Set X} {ω : ℕ → ℕ}
    (hfg : Set.EqOn f g s) :
    IsModulusOfUniformContinuityOn f s ω ↔ IsModulusOfUniformContinuityOn g s ω :=
  ⟨fun hf ↦ hf.congr hfg, fun hg ↦ hg.congr hfg.symm⟩

/-- Maps agreeing on $s$ are equivalently effectively uniformly continuous on $s$. -/
lemma effectivelyUniformlyContinuousOn_congr {f g : X → Y} {s : Set X} (hfg : Set.EqOn f g s) :
    EffectivelyUniformlyContinuousOn f s ↔ EffectivelyUniformlyContinuousOn g s :=
  exists_congr fun _ ↦ isModulusOfUniformContinuityOn_congr hfg

/-- Any function $\omega : \mathbb{N} \to \mathbb{N}$ is a modulus of uniform continuity for a
constant map. -/
lemma isModulusOfUniformContinuityOn_const (c : Y) (s : Set X) (ω : ℕ → ℕ) :
    IsModulusOfUniformContinuityOn (fun _ ↦ c) s ω := by
  intro _ _ _ _ _ _; rw [dist_self]; positivity

/-- Every constant map $x \mapsto c$ is effectively uniformly continuous on $s$. -/
lemma effectivelyUniformlyContinuousOn_const (c : Y) (s : Set X) :
    EffectivelyUniformlyContinuousOn (fun _ ↦ c) s :=
  ⟨fun _ ↦ 0, isModulusOfUniformContinuityOn_const c s (fun _ ↦ 0)⟩

/-- The identity function $n \mapsto n$ is a modulus of uniform continuity for $\mathrm{id}_X$ on
$s$. -/
lemma isModulusOfUniformContinuityOn_id (s : Set X) :
    IsModulusOfUniformContinuityOn (id : X → X) s id :=
  fun _ _ _ _ _ hxy ↦ hxy

/-- The identity map $\mathrm{id}_X$ is effectively uniformly continuous on every subset
$s \subseteq X$. -/
lemma effectivelyUniformlyContinuousOn_id (s : Set X) :
    EffectivelyUniformlyContinuousOn (id : X → X) s :=
  ⟨id, isModulusOfUniformContinuityOn_id s⟩

/-- Composition of moduli of uniform continuity: if $\omega_f$ is a modulus for $f : X \to Y$ on
$s$, $\omega_g$ is a modulus for $g : Y \to Z$ on $t$, and $f(s) \subseteq t$, then
$\omega_f \circ \omega_g$ is a modulus for $g \circ f$ on $s$. -/
lemma IsModulusOfUniformContinuityOn.comp {Z : Type*} [PseudoMetricSpace Z] {g : Y → Z} {f : X → Y}
    {s : Set X} {t : Set Y} {ωg ωf : ℕ → ℕ} (hg : IsModulusOfUniformContinuityOn g t ωg)
    (hf : IsModulusOfUniformContinuityOn f s ωf) (hst : Set.MapsTo f s t) :
    IsModulusOfUniformContinuityOn (g ∘ f) s (ωf ∘ ωg) :=
  fun n _ _ hx hy hxy ↦ hg n (hst hx) (hst hy) (hf (ωg n) hx hy hxy)

/-- Effectively uniformly continuous maps between pseudo-metric spaces are closed under composition
along `Set.MapsTo`. -/
lemma EffectivelyUniformlyContinuousOn.comp {Z : Type*} [PseudoMetricSpace Z] {g : Y → Z}
    {f : X → Y} {s : Set X} {t : Set Y} (hg : EffectivelyUniformlyContinuousOn g t)
    (hf : EffectivelyUniformlyContinuousOn f s) (hst : Set.MapsTo f s t) :
    EffectivelyUniformlyContinuousOn (g ∘ f) s :=
  ⟨hf.modulus ∘ hg.modulus, hg.isModulusOfUniformContinuityOn_modulus.comp
    hf.isModulusOfUniformContinuityOn_modulus hst⟩

/-- If $f : X \to Y$ satisfies $d(f(x), f(y)) \le 2^k d(x, y)$ on $s$, then $n \mapsto n + k$ is a
modulus of uniform continuity for $f$ on $s$. -/
lemma isModulusOfUniformContinuityOn_of_lipschitz_two_pow {f : X → Y} {s : Set X} (k : ℕ)
    (hlip : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ (2 : ℝ) ^ k * dist x y) :
    IsModulusOfUniformContinuityOn f s (fun n ↦ n + k) := by
  intro n x y hx hy hxy
  have h1 := hlip x hx y hy
  have h2 : (2 : ℝ) ^ k * dist x y < (2 : ℝ) ^ k * (2 : ℝ) ^ (-((n + k : ℕ) : ℤ)) :=
    mul_lt_mul_of_pos_left hxy (by positivity)
  linarith [two_pow_mul_two_zpow_neg_add n k]

/-- Any map admitting a dyadic modulus of uniform continuity on $s$ is `UniformContinuousOn` $s$. -/
lemma IsModulusOfUniformContinuityOn.uniformContinuousOn {f : X → Y} {s : Set X} {ω : ℕ → ℕ}
    (hω : IsModulusOfUniformContinuityOn f s ω) : UniformContinuousOn f s := by
  rw [Metric.uniformContinuousOn_iff]; intro ε hε; obtain ⟨n, hn⟩ := exists_two_zpow_neg_lt hε
  exact ⟨(2 : ℝ) ^ (-(ω n : ℤ)), by positivity, fun x hx y hy hxy ↦ lt_trans (hω n hx hy hxy) hn⟩

/-- Any map admitting a dyadic modulus of uniform continuity on $s$ is `ContinuousOn` $s$. -/
lemma IsModulusOfUniformContinuityOn.continuousOn {f : X → Y} {s : Set X} {ω : ℕ → ℕ}
    (hω : IsModulusOfUniformContinuityOn f s ω) : ContinuousOn f s :=
  hω.uniformContinuousOn.continuousOn

/-- Every effectively uniformly continuous map on $s$ is `UniformContinuousOn` $s$. -/
lemma EffectivelyUniformlyContinuousOn.uniformContinuousOn {f : X → Y} {s : Set X}
    (hf : EffectivelyUniformlyContinuousOn f s) : UniformContinuousOn f s :=
  hf.isModulusOfUniformContinuityOn_modulus.uniformContinuousOn

/-- Every effectively uniformly continuous map on $s$ is `ContinuousOn` $s$. -/
lemma EffectivelyUniformlyContinuousOn.continuousOn {f : X → Y} {s : Set X}
    (hf : EffectivelyUniformlyContinuousOn f s) : ContinuousOn f s :=
  hf.uniformContinuousOn.continuousOn

/-- Every `UniformContinuousOn` map between pseudo-metric spaces is effectively uniformly
continuous on $s$. -/
lemma _root_.UniformContinuousOn.effectivelyUniformlyContinuousOn {f : X → Y} {s : Set X}
    (hf : UniformContinuousOn f s) : EffectivelyUniformlyContinuousOn f s := by
  rw [Metric.uniformContinuousOn_iff] at hf
  have hex : ∀ n : ℕ, ∃ m : ℕ, ∀ ⦃x y : X⦄, x ∈ s → y ∈ s →
      dist x y < (2 : ℝ) ^ (-(m : ℤ)) → dist (f x) (f y) < (2 : ℝ) ^ (-(n : ℤ)) := by
    intro n
    obtain ⟨δ, hδ, hosc⟩ := hf ((2 : ℝ) ^ (-(n : ℤ))) (by positivity)
    obtain ⟨m, hm⟩ := exists_two_zpow_neg_lt hδ
    exact ⟨m, fun x y hx hy hxy ↦ hosc x hx y hy (lt_trans hxy hm)⟩
  choose ω hω using hex; exact ⟨ω, hω⟩

/-- A map between pseudo-metric spaces is effectively uniformly continuous on $s$ if and only if it
is uniformly continuous on $s$. -/
theorem effectivelyUniformlyContinuousOn_iff_uniformContinuousOn {f : X → Y} {s : Set X} :
    EffectivelyUniformlyContinuousOn f s ↔ UniformContinuousOn f s :=
  ⟨EffectivelyUniformlyContinuousOn.uniformContinuousOn,
    UniformContinuousOn.effectivelyUniformlyContinuousOn⟩

/-- On a compact subset $s$ of a pseudo-metric space, a map into a pseudo-metric space is
effectively uniformly continuous on $s$ if and only if it is continuous on $s$. -/
theorem effectivelyUniformlyContinuousOn_iff_continuousOn {f : X → Y} {s : Set X}
    (hs : IsCompact s) :
    EffectivelyUniformlyContinuousOn f s ↔ ContinuousOn f s :=
  ⟨EffectivelyUniformlyContinuousOn.continuousOn,
    fun hcont ↦ (hs.uniformContinuousOn_of_continuous hcont).effectivelyUniformlyContinuousOn⟩

end PseudoMetricSpace

section SeminormedAddCommGroup

variable {X E : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E]

/-- If $\omega$ is a modulus of uniform continuity for $f : X \to E$ on $s$, then $\omega$ is also a
modulus of uniform continuity for $-f$ on $s$. -/
lemma IsModulusOfUniformContinuityOn.neg {f : X → E} {s : Set X} {ω : ℕ → ℕ}
    (hf : IsModulusOfUniformContinuityOn f s ω) :
    IsModulusOfUniformContinuityOn (fun x ↦ -f x) s ω := by
  intro n x y hx hy hxy; rw [dist_neg_neg]; exact hf n hx hy hxy

/-- Effectively uniformly continuous maps into a seminormed additive commutative group are closed
under negation. -/
lemma EffectivelyUniformlyContinuousOn.neg {f : X → E} {s : Set X}
    (hf : EffectivelyUniformlyContinuousOn f s) :
    EffectivelyUniformlyContinuousOn (fun x ↦ -f x) s :=
  ⟨hf.modulus, hf.isModulusOfUniformContinuityOn_modulus.neg⟩

/-- If $\omega_f$ and $\omega_g$ are moduli of uniform continuity for $f, g : X \to E$ on $s$, then
$n \mapsto \max(\omega_f(n + 1), \omega_g(n + 1))$ is a modulus of uniform continuity for $f + g$
on $s$. -/
lemma IsModulusOfUniformContinuityOn.add {f g : X → E} {s : Set X} {ωf ωg : ℕ → ℕ}
    (h₁ : IsModulusOfUniformContinuityOn f s ωf)
    (h₂ : IsModulusOfUniformContinuityOn g s ωg) :
    IsModulusOfUniformContinuityOn (fun x ↦ f x + g x) s
      (fun n ↦ max (ωf (n + 1)) (ωg (n + 1))) := by
  intro n x y hx hy hxy
  have hlt₁ := h₁ (n + 1) hx hy (lt_of_lt_of_le hxy (two_zpow_neg_le_of_le (le_max_left _ _)))
  have hlt₂ := h₂ (n + 1) hx hy (lt_of_lt_of_le hxy (two_zpow_neg_le_of_le (le_max_right _ _)))
  calc
    dist (f x + g x) (f y + g y) ≤ dist (f x) (f y) + dist (g x) (g y) := dist_add_add_le _ _ _ _
    _ < (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) + (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := add_lt_add hlt₁ hlt₂
    _ = (2 : ℝ) ^ (-(n : ℤ)) := two_zpow_neg_succ_add_self n

/-- Effectively uniformly continuous maps into a seminormed additive commutative group are closed
under addition. -/
lemma EffectivelyUniformlyContinuousOn.add {f g : X → E} {s : Set X}
    (hf : EffectivelyUniformlyContinuousOn f s) (hg : EffectivelyUniformlyContinuousOn g s) :
    EffectivelyUniformlyContinuousOn (fun x ↦ f x + g x) s :=
  ⟨_, hf.isModulusOfUniformContinuityOn_modulus.add hg.isModulusOfUniformContinuityOn_modulus⟩

/-- If $\omega_f$ and $\omega_g$ are moduli of uniform continuity for $f, g : X \to E$ on $s$, then
$n \mapsto \max(\omega_f(n + 1), \omega_g(n + 1))$ is a modulus of uniform continuity for $f - g$
on $s$. -/
lemma IsModulusOfUniformContinuityOn.sub {f g : X → E} {s : Set X} {ωf ωg : ℕ → ℕ}
    (h₁ : IsModulusOfUniformContinuityOn f s ωf)
    (h₂ : IsModulusOfUniformContinuityOn g s ωg) :
    IsModulusOfUniformContinuityOn (fun x ↦ f x - g x) s
      (fun n ↦ max (ωf (n + 1)) (ωg (n + 1))) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Effectively uniformly continuous maps into a seminormed additive commutative group are closed
under subtraction. -/
lemma EffectivelyUniformlyContinuousOn.sub {f g : X → E} {s : Set X}
    (hf : EffectivelyUniformlyContinuousOn f s) (hg : EffectivelyUniformlyContinuousOn g s) :
    EffectivelyUniformlyContinuousOn (fun x ↦ f x - g x) s :=
  ⟨_, hf.isModulusOfUniformContinuityOn_modulus.sub hg.isModulusOfUniformContinuityOn_modulus⟩

/-- If $\omega$ is a modulus of uniform continuity for $f : X \to E$ on $s$ and $\|c\| \le 2^k$ for
a scalar $c$ acting with bounded scalar multiplication on $E$, then $n \mapsto \omega(n + k)$ is a
modulus of uniform continuity for $x \mapsto c \cdot f(x)$ on $s$. -/
lemma IsModulusOfUniformContinuityOn.const_smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 E]
    [IsBoundedSMul 𝕜 E] {f : X → E} {s : Set X} {ω : ℕ → ℕ}
    (hω : IsModulusOfUniformContinuityOn f s ω) (c : 𝕜) (k : ℕ) (hc : ‖c‖ ≤ (2 : ℝ) ^ k) :
    IsModulusOfUniformContinuityOn (fun x ↦ c • f x) s (fun n ↦ ω (n + k)) := by
  intro n x y hx hy hxy
  have hlt := hω (n + k) hx hy hxy
  have h0 : dist (c • f x) (c • f y) ≤ ‖c‖ * dist (f x) (f y) := dist_smul_le c (f x) (f y)
  have h1 : ‖c‖ * dist (f x) (f y) ≤ (2 : ℝ) ^ k * dist (f x) (f y) :=
    mul_le_mul_of_nonneg_right hc dist_nonneg
  have h2 : (2 : ℝ) ^ k * dist (f x) (f y) < (2 : ℝ) ^ k * (2 : ℝ) ^ (-((n + k : ℕ) : ℤ)) :=
    mul_lt_mul_of_pos_left hlt (by positivity)
  linarith [two_pow_mul_two_zpow_neg_add n k]

/-- Effectively uniformly continuous maps into a seminormed module with bounded scalar
multiplication are closed under left scalar multiplication. -/
lemma EffectivelyUniformlyContinuousOn.const_smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 E]
    [IsBoundedSMul 𝕜 E] {f : X → E} {s : Set X}
    (hf : EffectivelyUniformlyContinuousOn f s) (c : 𝕜) :
    EffectivelyUniformlyContinuousOn (fun x ↦ c • f x) s := by
  obtain ⟨k, hk⟩ := exists_nat_gt ‖c‖
  have hc : ‖c‖ ≤ (2 : ℝ) ^ k := le_trans hk.le (by exact_mod_cast k.lt_two_pow_self.le)
  exact ⟨fun n ↦ hf.modulus (n + k), hf.isModulusOfUniformContinuityOn_modulus.const_smul c k hc⟩

end SeminormedAddCommGroup

section UnitIntervalAndRiemannBoxIntegral

open MeasureTheory Set BoxIntegral
open scoped BoxIntegral

/-- On $\mathbb{R}$, `IsModulusOfUniformContinuityOn` unfolds directly in terms of Euclidean
distance $|x - y|$ and $|f(x) - f(y)|$. -/
theorem isModulusOfUniformContinuityOn_real_iff {f : ℝ → ℝ} {s : Set ℝ} {ω : ℕ → ℕ} :
    IsModulusOfUniformContinuityOn f s ω ↔
      ∀ (n : ℕ) ⦃x y : ℝ⦄, x ∈ s → y ∈ s →
        |x - y| < (2 : ℝ) ^ (-(ω n : ℤ)) → |f x - f y| < (2 : ℝ) ^ (-(n : ℤ)) := by
  simp only [isModulusOfUniformContinuityOn_iff, Real.dist_eq]

/-- Real-valued specialization of `EffectivelyUniformlyContinuousOn.dist_lt` via $|x - y|$. -/
lemma EffectivelyUniformlyContinuousOn.abs_sub_lt {f : ℝ → ℝ} {s : Set ℝ}
    (hf : EffectivelyUniformlyContinuousOn f s) (n : ℕ) {x y : ℝ}
    (hx : x ∈ s) (hy : y ∈ s) (hxy : |x - y| < (2 : ℝ) ^ (-(hf.modulus n : ℤ))) :
    |f x - f y| < (2 : ℝ) ^ (-(n : ℤ)) := by
  simpa only [Real.dist_eq] using hf.dist_lt n hx hy (by rwa [Real.dist_eq])

/-- If $\omega$ is a modulus of uniform continuity for $f : \mathbb{R} \to \mathbb{R}$ on $s$ and
$|c| \le 2^k$, then $n \mapsto \omega(n + k)$ is a modulus for $x \mapsto c f(x)$ on $s$. -/
lemma IsModulusOfUniformContinuityOn.const_mul {f : ℝ → ℝ} {s : Set ℝ} {ω : ℕ → ℕ}
    (hω : IsModulusOfUniformContinuityOn f s ω) (c : ℝ) (k : ℕ) (hc : |c| ≤ (2 : ℝ) ^ k) :
    IsModulusOfUniformContinuityOn (fun x ↦ c * f x) s (fun n ↦ ω (n + k)) := by
  simpa only [smul_eq_mul] using hω.const_smul c k (by rwa [Real.norm_eq_abs])

/-- Effectively uniformly continuous real-valued functions on $s \subseteq \mathbb{R}$ are closed
under multiplication by constants. -/
lemma EffectivelyUniformlyContinuousOn.const_mul {f : ℝ → ℝ} {s : Set ℝ}
    (hf : EffectivelyUniformlyContinuousOn f s) (c : ℝ) :
    EffectivelyUniformlyContinuousOn (fun x ↦ c * f x) s := by
  simpa only [smul_eq_mul] using hf.const_smul c

/-- If $f : \mathbb{R} \to \mathbb{R}$ satisfies $|f(x) - f(y)| \le 2^k |x - y|$ on $s$, then
$n \mapsto n + k$ is a modulus of uniform continuity for $f$ on $s$. -/
lemma isModulusOfUniformContinuityOn_of_lipschitz_two_pow_real {f : ℝ → ℝ} {s : Set ℝ} (k : ℕ)
    (hlip : ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ (2 : ℝ) ^ k * |x - y|) :
    IsModulusOfUniformContinuityOn f s (fun n ↦ n + k) :=
  isModulusOfUniformContinuityOn_of_lipschitz_two_pow k fun x hx y hy ↦ by
    simpa only [Real.dist_eq] using hlip x hx y hy

private lemma abs_pow_sub_pow_le_of_mem_Icc (d : ℕ) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |x ^ d - y ^ d| ≤ (d : ℝ) * |x - y| := by
  have hm : max |x| |y| ≤ 1 := by simpa [abs_of_nonneg hx.1, abs_of_nonneg hy.1] using ⟨hx.2, hy.2⟩
  calc |x ^ d - y ^ d| ≤ |x - y| * d * max |x| |y| ^ (d - 1) := abs_pow_sub_pow_le x y d
    _ ≤ |x - y| * d * 1 := by gcongr; exact pow_le_one₀ (by positivity) hm
    _ = (d : ℝ) * |x - y| := by ring

/-- For every $d \in \mathbb{N}$, $n \mapsto n + d$ is a modulus of uniform continuity for the
monomial $x \mapsto x^d$ on $[0, 1]$. -/
theorem isModulusOfUniformContinuityOn_pow_Icc (d : ℕ) :
    IsModulusOfUniformContinuityOn (fun x : ℝ ↦ x ^ d) (Set.Icc 0 1) (fun n ↦ n + d) := by
  refine isModulusOfUniformContinuityOn_of_lipschitz_two_pow_real d fun x hx y hy ↦ ?_
  have hd : (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast d.lt_two_pow_self.le
  exact le_trans (abs_pow_sub_pow_le_of_mem_Icc d hx hy)
    (mul_le_mul_of_nonneg_right hd (abs_nonneg _))

/-- Every monomial $x \mapsto x^d$ is effectively uniformly continuous on $[0, 1]$. -/
theorem effectivelyUniformlyContinuousOn_pow_Icc (d : ℕ) :
    EffectivelyUniformlyContinuousOn (fun x : ℝ ↦ x ^ d) (Set.Icc 0 1) :=
  ⟨fun n ↦ n + d, isModulusOfUniformContinuityOn_pow_Icc d⟩

/-- Every real polynomial $p \in \mathbb{R}[X]$ admits a dyadic Lipschitz exponent
$k \in \mathbb{N}$ such that $|p(x) - p(y)| \le 2^k |x - y|$ for all $x, y \in [0, 1]$. -/
theorem exists_lipschitz_two_pow_polynomial_eval_Icc (p : Polynomial ℝ) :
    ∃ k : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |p.eval x - p.eval y| ≤ (2 : ℝ) ^ k * |x - y| := by
  refine Polynomial.induction_on p (fun _ ↦ ⟨0, fun _ _ _ _ ↦ by simp⟩) ?_ ?_
  · intro p q ⟨kp, hkp⟩ ⟨kq, hkq⟩
    refine ⟨max kp kq + 1, fun x hx y hy ↦ ?_⟩
    simp only [Polynomial.eval_add]
    have hsub : (p.eval x + q.eval x) - (p.eval y + q.eval y) =
        (p.eval x - p.eval y) + (q.eval x - q.eval y) := by ring
    have hp : (2 : ℝ) ^ kp ≤ (2 : ℝ) ^ max kp kq :=
      pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
    have hq' : (2 : ℝ) ^ kq ≤ (2 : ℝ) ^ max kp kq :=
      pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
    calc
      |(p.eval x + q.eval x) - (p.eval y + q.eval y)| ≤
          |p.eval x - p.eval y| + |q.eval x - q.eval y| := by
        rw [hsub]
        exact abs_add_le _ _
      _ ≤ (2 : ℝ) ^ kp * |x - y| + (2 : ℝ) ^ kq * |x - y| :=
        add_le_add (hkp x hx y hy) (hkq x hx y hy)
      _ ≤ (2 : ℝ) ^ max kp kq * |x - y| + (2 : ℝ) ^ max kp kq * |x - y| :=
        add_le_add (mul_le_mul_of_nonneg_right hp (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hq' (abs_nonneg _))
      _ = (2 : ℝ) ^ (max kp kq + 1) * |x - y| := by rw [pow_succ]; ring
  · intro d a _
    obtain ⟨m, hm⟩ := exists_nat_gt |a|
    have ha : |a| ≤ (2 : ℝ) ^ m := le_trans hm.le (by exact_mod_cast m.lt_two_pow_self.le)
    refine ⟨m + (d + 1), fun x hx y hy ↦ ?_⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hsub : a * x ^ (d + 1) - a * y ^ (d + 1) = a * (x ^ (d + 1) - y ^ (d + 1)) := by ring
    have hd : |x ^ (d + 1) - y ^ (d + 1)| ≤ (2 : ℝ) ^ (d + 1) * |x - y| := by
      have h2 : ((d + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (d + 1) := by
        exact_mod_cast (d + 1).lt_two_pow_self.le
      exact le_trans (abs_pow_sub_pow_le_of_mem_Icc (d + 1) hx hy)
        (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
    calc
      |a * x ^ (d + 1) - a * y ^ (d + 1)| = |a| * |x ^ (d + 1) - y ^ (d + 1)| := by
        rw [hsub, abs_mul]
      _ ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ (d + 1) * |x - y|) :=
        mul_le_mul ha hd (abs_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (m + (d + 1)) * |x - y| := by rw [← mul_assoc, ← pow_add]

/-- Every polynomial function $x \mapsto p(x)$ is effectively uniformly continuous on $[0, 1]$. -/
theorem effectivelyUniformlyContinuousOn_polynomial_eval_Icc (p : Polynomial ℝ) :
    EffectivelyUniformlyContinuousOn (fun x ↦ p.eval x) (Set.Icc 0 1) := by
  obtain ⟨k, hk⟩ := exists_lipschitz_two_pow_polynomial_eval_Icc p
  exact ⟨fun n ↦ n + k, isModulusOfUniformContinuityOn_of_lipschitz_two_pow_real k hk⟩

/-- The square-root function $x \mapsto \sqrt{x}$ has modulus of uniform continuity
$\omega(n) = 2 n$ on $[0, 1]$. -/
theorem isModulusOfUniformContinuityOn_sqrt_Icc :
    IsModulusOfUniformContinuityOn Real.sqrt (Set.Icc 0 1) (fun n ↦ 2 * n) := by
  rw [isModulusOfUniformContinuityOn_real_iff]
  intro n x y hx hy hxy
  by_contra! hge
  have hx0 : 0 ≤ √x := Real.sqrt_nonneg x
  have hy0 : 0 ≤ √y := Real.sqrt_nonneg y
  have hsum_ge : |√x - √y| ≤ √x + √y := abs_le.mpr ⟨by linarith, by linarith⟩
  have hprod : |x - y| = |√x - √y| * (√x + √y) := by
    have hxy_eq : x - y = (√x - √y) * (√x + √y) := by
      calc
        x - y = (√x) ^ 2 - (√y) ^ 2 := by rw [Real.sq_sqrt hx.1, Real.sq_sqrt hy.1]
        _ = (√x - √y) * (√x + √y) := by ring
    rw [hxy_eq, abs_mul, abs_of_nonneg (add_nonneg hx0 hy0)]
  have hpow : (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ (-(n : ℤ)) = (2 : ℝ) ^ (-((2 * n : ℕ) : ℤ)) := by
    rw [← zpow_add₀ two_ne_zero]; congr 1; omega
  have hge_prod : (2 : ℝ) ^ (-((2 * n : ℕ) : ℤ)) ≤ |x - y| := by
    rw [hprod, ← hpow]
    exact mul_le_mul hge (le_trans hge hsum_ge) (by positivity) (abs_nonneg _)
  linarith

/-- The square-root function $x \mapsto \sqrt{x}$ is effectively uniformly continuous on
$[0, 1]$. -/
theorem effectivelyUniformlyContinuousOn_sqrt_Icc :
    EffectivelyUniformlyContinuousOn Real.sqrt (Set.Icc 0 1) :=
  ⟨fun n ↦ 2 * n, isModulusOfUniformContinuityOn_sqrt_Icc⟩

/-- On $[a, b] \subseteq \mathbb{R}$, effective uniform continuity coincides with
`UniformContinuousOn`. -/
theorem effectivelyUniformlyContinuousOn_Icc_iff_uniformContinuousOn {a b : ℝ} {f : ℝ → ℝ} :
    EffectivelyUniformlyContinuousOn f (Set.Icc a b) ↔ UniformContinuousOn f (Set.Icc a b) :=
  effectivelyUniformlyContinuousOn_iff_uniformContinuousOn

/-- On any compact interval $[a, b] \subseteq \mathbb{R}$, effective uniform continuity coincides
with `ContinuousOn`. -/
theorem effectivelyUniformlyContinuousOn_Icc_iff_continuousOn {a b : ℝ} {f : ℝ → ℝ} :
    EffectivelyUniformlyContinuousOn f (Set.Icc a b) ↔ ContinuousOn f (Set.Icc a b) :=
  effectivelyUniformlyContinuousOn_iff_continuousOn isCompact_Icc

/-- Every continuous function $f : \mathbb{R} \to \mathbb{R}$ on $[a, b]$ ($a < b$) has Riemann box
integral $\int_a^b f(x)\,dx$ on `TauCeti.BoxIntegral.intervalBox a b hab`. -/
theorem _root_.ContinuousOn.hasIntegral_riemann_intervalBox {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    HasIntegral (TauCeti.BoxIntegral.intervalBox a b hab) IntegrationParams.Riemann
      (fun x ↦ f (x 0)) BoxAdditiveMap.volume (∫ x in a..b, f x) := by
  have hc : ContinuousOn (fun x : Fin 1 → ℝ ↦ f (x 0))
      (Box.Icc (TauCeti.BoxIntegral.intervalBox a b hab)) :=
    hf.comp (continuous_apply 0).continuousOn
      fun _ hx ↦ TauCeti.BoxIntegral.mem_Icc_intervalBox.mp hx
  rw [← TauCeti.BoxIntegral.setIntegral_intervalBox hab f]
  exact hc.hasBoxIntegral (volume : Measure (Fin 1 → ℝ)) IntegrationParams.Riemann

/-- Every continuous function $f : \mathbb{R} \to \mathbb{R}$ on $[a, b]$ ($a < b$) is Riemann box
integrable on `TauCeti.BoxIntegral.intervalBox a b hab`. -/
theorem _root_.ContinuousOn.integrable_riemann_intervalBox {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    BoxIntegral.Integrable (TauCeti.BoxIntegral.intervalBox a b hab) IntegrationParams.Riemann
      (fun x ↦ f (x 0)) BoxAdditiveMap.volume :=
  ⟨∫ x in a..b, f x, hf.hasIntegral_riemann_intervalBox hab⟩

/-- Any function $f : \mathbb{R} \to \mathbb{R}$ admitting a modulus of uniform continuity on
$[a, b]$ ($a < b$) has Riemann box integral $\int_a^b f(x)\,dx$ on
`TauCeti.BoxIntegral.intervalBox a b hab`. -/
theorem IsModulusOfUniformContinuityOn.hasIntegral_riemann_intervalBox {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} {ω : ℕ → ℕ} (hω : IsModulusOfUniformContinuityOn f (Set.Icc a b) ω) :
    HasIntegral (TauCeti.BoxIntegral.intervalBox a b hab) IntegrationParams.Riemann
      (fun x ↦ f (x 0)) BoxAdditiveMap.volume (∫ x in a..b, f x) :=
  hω.continuousOn.hasIntegral_riemann_intervalBox hab

/-- Any function $f : \mathbb{R} \to \mathbb{R}$ admitting a modulus of uniform continuity on
$[a, b]$ ($a < b$) is Riemann box integrable on `TauCeti.BoxIntegral.intervalBox a b hab`. -/
theorem IsModulusOfUniformContinuityOn.integrable_riemann_intervalBox {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} {ω : ℕ → ℕ} (hω : IsModulusOfUniformContinuityOn f (Set.Icc a b) ω) :
    BoxIntegral.Integrable (TauCeti.BoxIntegral.intervalBox a b hab) IntegrationParams.Riemann
      (fun x ↦ f (x 0)) BoxAdditiveMap.volume :=
  ⟨∫ x in a..b, f x, hω.hasIntegral_riemann_intervalBox hab⟩

/-- Every effectively uniformly continuous function on $[a, b]$ ($a < b$) has Riemann box integral
$\int_a^b f(x)\,dx$ on `TauCeti.BoxIntegral.intervalBox a b hab`. -/
theorem EffectivelyUniformlyContinuousOn.hasIntegral_riemann_intervalBox {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf : EffectivelyUniformlyContinuousOn f (Set.Icc a b)) :
    HasIntegral (TauCeti.BoxIntegral.intervalBox a b hab) IntegrationParams.Riemann
      (fun x ↦ f (x 0)) BoxAdditiveMap.volume (∫ x in a..b, f x) :=
  hf.continuousOn.hasIntegral_riemann_intervalBox hab

/-- Every effectively uniformly continuous function on $[a, b]$ ($a < b$) is Riemann box integrable
on `TauCeti.BoxIntegral.intervalBox a b hab`. -/
theorem EffectivelyUniformlyContinuousOn.integrable_riemann_intervalBox {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf : EffectivelyUniformlyContinuousOn f (Set.Icc a b)) :
    BoxIntegral.Integrable (TauCeti.BoxIntegral.intervalBox a b hab) IntegrationParams.Riemann
      (fun x ↦ f (x 0)) BoxAdditiveMap.volume :=
  ⟨∫ x in a..b, f x, hf.hasIntegral_riemann_intervalBox hab⟩

/-- Every globally continuous function $f : \mathbb{R} \to \mathbb{R}$ has Riemann box integral
$\int_0^1 f(x)\,dx$ on the unit interval box `(0, 1]`. -/
theorem _root_.Continuous.hasIntegral_riemann_unitIntervalBox {f : ℝ → ℝ} (hf : Continuous f) :
    HasIntegral (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one) IntegrationParams.Riemann
      (fun x ↦ f (x 0)) BoxAdditiveMap.volume (∫ x in (0 : ℝ)..1, f x) :=
  hf.continuousOn.hasIntegral_riemann_intervalBox zero_lt_one

/-- The identity map $x \mapsto x$ has Riemann box integral $\int_0^1 x\,dx$ on `(0, 1]`. -/
theorem hasIntegral_riemann_id_unitIntervalBox :
    HasIntegral (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one) IntegrationParams.Riemann
      (fun x ↦ x 0) BoxAdditiveMap.volume (∫ x in (0 : ℝ)..1, x) :=
  (isModulusOfUniformContinuityOn_id (Set.Icc 0 1)).hasIntegral_riemann_intervalBox zero_lt_one

/-- Every monomial $x \mapsto x^d$ has Riemann box integral $\int_0^1 x^d\,dx$ on `(0, 1]`. -/
theorem hasIntegral_riemann_pow_unitIntervalBox (d : ℕ) :
    HasIntegral (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one) IntegrationParams.Riemann
      (fun x ↦ x 0 ^ d) BoxAdditiveMap.volume (∫ x in (0 : ℝ)..1, x ^ d) :=
  (isModulusOfUniformContinuityOn_pow_Icc d).hasIntegral_riemann_intervalBox zero_lt_one

/-- Every polynomial function $x \mapsto p(x)$ has Riemann box integral $\int_0^1 p(x)\,dx$ on
`(0, 1]`. -/
theorem hasIntegral_riemann_polynomial_eval_unitIntervalBox (p : Polynomial ℝ) :
    HasIntegral (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one) IntegrationParams.Riemann
      (fun x ↦ p.eval (x 0)) BoxAdditiveMap.volume (∫ x in (0 : ℝ)..1, p.eval x) :=
  (effectivelyUniformlyContinuousOn_polynomial_eval_Icc p).hasIntegral_riemann_intervalBox
    zero_lt_one

/-- The square-root function $x \mapsto \sqrt{x}$ has Riemann box integral $\int_0^1 \sqrt{x}\,dx$
on `(0, 1]`. -/
theorem hasIntegral_riemann_sqrt_unitIntervalBox :
    HasIntegral (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one) IntegrationParams.Riemann
      (fun x ↦ √(x 0)) BoxAdditiveMap.volume (∫ x in (0 : ℝ)..1, √x) :=
  isModulusOfUniformContinuityOn_sqrt_Icc.hasIntegral_riemann_intervalBox zero_lt_one

/-- Subbox oscillation bound for Riemann sums on `TauCeti.BoxIntegral.intervalBox a b hab`: if $f$
is continuous on $[a, b]$, $\pi$ is a partition of $(a, b]$, and $|f(\pi.\mathrm{tag}(J)_0) -
f(x_0)| \le \varepsilon$ on each closed subbox $\overline{J}$, then the Riemann sum of $f$ along
$\pi$ is within $\varepsilon (b - a)$ of $\int_a^b f(x)\,dx$. -/
theorem _root_.ContinuousOn.abs_integralSum_sub_integral_le_of_oscillation {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) {ε : ℝ}
    {π : TaggedPrepartition (TauCeti.BoxIntegral.intervalBox a b hab)} (hπp : π.IsPartition)
    (hosc : ∀ J ∈ π, ∀ x ∈ Box.Icc J, |f (π.tag J 0) - f (x 0)| ≤ ε) :
    |integralSum (fun x ↦ f (x 0)) BoxAdditiveMap.volume π - ∫ x in a..b, f x| ≤ ε * (b - a) := by
  let I := TauCeti.BoxIntegral.intervalBox a b hab
  have hc : ContinuousOn (fun x : Fin 1 → ℝ ↦ f (x 0)) (Box.Icc I) :=
    hf.comp (continuous_apply 0).continuousOn
      fun _ hx ↦ TauCeti.BoxIntegral.mem_Icc_intervalBox.mp hx
  have hintI : IntegrableOn (fun x : Fin 1 → ℝ ↦ f (x 0)) I volume :=
    (hc.integrableOn_compact I.isCompact_Icc).mono_set Box.coe_subset_Icc
  have hintJ : ∀ J ∈ π, IntegrableOn (fun x : Fin 1 → ℝ ↦ f (x 0)) J volume :=
    fun J hJ ↦ hintI.mono_set (π.le_of_mem' J hJ)
  have hvolI : (volume : Measure (Fin 1 → ℝ)).real (I : Set (Fin 1 → ℝ)) = b - a := by
    rw [measureReal_def, I.volume_apply', Fin.prod_univ_one]; simp [I]
  have hsum_vol : ∑ J ∈ π.boxes, (volume : Measure (Fin 1 → ℝ)).real (J : Set (Fin 1 → ℝ)) =
      b - a := by
    rw [← π.toPrepartition.measure_iUnion_toReal volume, hπp.iUnion_eq, hvolI]
  have hint_eq : ∫ x in a..b, f x =
      ∑ J ∈ π.boxes, ∫ x in (J : Set (Fin 1 → ℝ)), f (x 0) := by
    rw [← TauCeti.BoxIntegral.setIntegral_intervalBox hab f, ← hπp.iUnion_eq,
      Prepartition.iUnion_def',
      integral_biUnion_finset π.boxes (fun J _ ↦ J.measurableSet_coe) π.pairwiseDisjoint hintJ]
  have hsum_diff :
      integralSum (fun x ↦ f (x 0)) BoxAdditiveMap.volume π - ∫ x in a..b, f x =
        ∑ J ∈ π.boxes, ∫ x in (J : Set (Fin 1 → ℝ)), (f (π.tag J 0) - f (x 0)) := by
    rw [hint_eq, integralSum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    have hconst : IntegrableOn (fun _ : Fin 1 → ℝ ↦ f (π.tag J 0)) J volume :=
      integrableOn_const (hs := (J.measure_coe_lt_top volume).ne)
    rw [integral_sub hconst (hintJ J hJ), setIntegral_const,
      BoxAdditiveMap.volume, BoxAdditiveMap.toSMul_apply, Measure.toBoxAdditive_apply]
  rw [hsum_diff]
  calc
    |∑ J ∈ π.boxes, ∫ x in (J : Set (Fin 1 → ℝ)), (f (π.tag J 0) - f (x 0))|
      ≤ ∑ J ∈ π.boxes, |∫ x in (J : Set (Fin 1 → ℝ)), (f (π.tag J 0) - f (x 0))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ J ∈ π.boxes, ε * (volume : Measure (Fin 1 → ℝ)).real (J : Set (Fin 1 → ℝ)) := by
        refine Finset.sum_le_sum fun J hJ ↦ ?_
        rw [← Real.norm_eq_abs]
        refine norm_setIntegral_le_of_norm_le_const (J.measure_coe_lt_top volume) fun x hx ↦ ?_
        rw [Real.norm_eq_abs]; exact hosc J hJ x (J.coe_subset_Icc hx)
    _ = ε * ∑ J ∈ π.boxes, (volume : Measure (Fin 1 → ℝ)).real (J : Set (Fin 1 → ℝ)) :=
        (Finset.mul_sum _ _ _).symm
    _ = ε * (b - a) := by rw [hsum_vol]

/-- Quantitative Riemann sum error bound on a general interval $[a, b]$ ($a < b$): if $\omega$ is a
modulus of uniform continuity for $f$ on $[a, b]$ and $\pi$ is a Henstock partition of
`intervalBox a b hab` of mesh $< 2^{-\omega(m)}$, then
$|S_\pi(f) - \int_a^b f(x)\,dx| \le 2^{-m} (b - a)$. -/
theorem IsModulusOfUniformContinuityOn.abs_integralSum_sub_integral_le_of_mesh_lt_intervalBox
    {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} {ω : ℕ → ℕ}
    (hω : IsModulusOfUniformContinuityOn f (Set.Icc a b) ω) (m : ℕ)
    {π : TaggedPrepartition (TauCeti.BoxIntegral.intervalBox a b hab)}
    (hπp : π.IsPartition) (hπh : π.IsHenstock)
    (hmesh : ∀ J ∈ π, J.upper 0 - J.lower 0 < (2 : ℝ) ^ (-(ω m : ℤ))) :
    |integralSum (fun x ↦ f (x 0)) BoxAdditiveMap.volume π - ∫ x in a..b, f x| ≤
      (2 : ℝ) ^ (-(m : ℤ)) * (b - a) := by
  refine hω.continuousOn.abs_integralSum_sub_integral_le_of_oscillation hab hπp fun J hJ x hxJ ↦ ?_
  have htagJ : π.tag J ∈ Box.Icc J := hπh J hJ
  have htagI : π.tag J 0 ∈ Set.Icc a b :=
    TauCeti.BoxIntegral.mem_Icc_intervalBox.mp (π.tag_mem_Icc J)
  have hxI : x 0 ∈ Set.Icc a b :=
    TauCeti.BoxIntegral.mem_Icc_intervalBox.mp (Box.le_iff_Icc.mp (π.le_of_mem' J hJ) hxJ)
  have hdist : |π.tag J 0 - x 0| ≤ J.upper 0 - J.lower 0 := by
    rw [abs_sub_le_iff]
    exact ⟨by linarith [(htagJ.2 0), (hxJ.1 0)], by linarith [(hxJ.2 0), (htagJ.1 0)]⟩
  have hlt : |π.tag J 0 - x 0| < (2 : ℝ) ^ (-(ω m : ℤ)) := lt_of_le_of_lt hdist (hmesh J hJ)
  exact (isModulusOfUniformContinuityOn_real_iff.mp hω m htagI hxI hlt).le

/-- Quantitative Riemann sum error bound on $[0, 1]$: if $\omega$ is a modulus of uniform
continuity for $f$ on $[0, 1]$ and $\pi$ is a Henstock partition of `(0, 1]` with mesh
$< 2^{-\omega(n + 1)}$, then $|S_\pi(f) - \int_0^1 f(x)\,dx| \le 2^{-(n + 1)}$. -/
theorem IsModulusOfUniformContinuityOn.abs_integralSum_sub_integral_le_of_mesh_lt
    {f : ℝ → ℝ} {ω : ℕ → ℕ} (hω : IsModulusOfUniformContinuityOn f (Set.Icc 0 1) ω) (n : ℕ)
    {π : TaggedPrepartition (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one)}
    (hπp : π.IsPartition) (hπh : π.IsHenstock)
    (hmesh : ∀ J ∈ π, J.upper 0 - J.lower 0 < (2 : ℝ) ^ (-(ω (n + 1) : ℤ))) :
    |integralSum (fun x ↦ f (x 0)) BoxAdditiveMap.volume π - ∫ x in (0 : ℝ)..1, f x| ≤
      (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by
  simpa only [sub_zero, mul_one] using
    hω.abs_integralSum_sub_integral_le_of_mesh_lt_intervalBox zero_lt_one (n + 1) hπp hπh hmesh

/-- Quantitative Cauchy discrepancy bound on $[0, 1]$: for any modulus of uniform continuity
$\omega$ for $f$ on $[0, 1]$ and any two Henstock partitions $\pi_1, \pi_2$ of `(0, 1]` with mesh
$< 2^{-\omega(n + 1)}$, their Riemann sums satisfy $|S_{\pi_1}(f) - S_{\pi_2}(f)| \le 2^{-n}$. -/
theorem IsModulusOfUniformContinuityOn.abs_integralSum_sub_integralSum_le_of_mesh_lt
    {f : ℝ → ℝ} {ω : ℕ → ℕ} (hω : IsModulusOfUniformContinuityOn f (Set.Icc 0 1) ω) (n : ℕ)
    {π₁ π₂ : TaggedPrepartition (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one)}
    (hπ₁p : π₁.IsPartition) (hπ₁h : π₁.IsHenstock)
    (hmesh₁ : ∀ J ∈ π₁, J.upper 0 - J.lower 0 < (2 : ℝ) ^ (-(ω (n + 1) : ℤ)))
    (hπ₂p : π₂.IsPartition) (hπ₂h : π₂.IsHenstock)
    (hmesh₂ : ∀ J ∈ π₂, J.upper 0 - J.lower 0 < (2 : ℝ) ^ (-(ω (n + 1) : ℤ))) :
    |integralSum (fun x ↦ f (x 0)) BoxAdditiveMap.volume π₁ -
        integralSum (fun x ↦ f (x 0)) BoxAdditiveMap.volume π₂| ≤
      (2 : ℝ) ^ (-(n : ℤ)) := by
  have hb₁ := hω.abs_integralSum_sub_integral_le_of_mesh_lt n hπ₁p hπ₁h hmesh₁
  have hb₂ := hω.abs_integralSum_sub_integral_le_of_mesh_lt n hπ₂p hπ₂h hmesh₂
  calc
    |integralSum (fun x ↦ f (x 0)) BoxAdditiveMap.volume π₁ -
        integralSum (fun x ↦ f (x 0)) BoxAdditiveMap.volume π₂|
      = |(integralSum (fun x ↦ f (x 0)) BoxAdditiveMap.volume π₁ - ∫ x in (0 : ℝ)..1, f x) -
          (integralSum (fun x ↦ f (x 0)) BoxAdditiveMap.volume π₂ - ∫ x in (0 : ℝ)..1, f x)| := by
        ring_nf
    _ ≤ |integralSum (fun x ↦ f (x 0)) BoxAdditiveMap.volume π₁ - ∫ x in (0 : ℝ)..1, f x| +
          |integralSum (fun x ↦ f (x 0)) BoxAdditiveMap.volume π₂ - ∫ x in (0 : ℝ)..1, f x| :=
        abs_sub _ _
    _ ≤ (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) + (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := add_le_add hb₁ hb₂
    _ = (2 : ℝ) ^ (-(n : ℤ)) := two_zpow_neg_succ_add_self n

/-- Strict dyadic Cauchy discrepancy bound $|S_{\pi_1}(f) - S_{\pi_2}(f)| < 2^{-n + 1}$ for
Henstock partitions of `(0, 1]` with mesh $< 2^{-\omega(n + 1)}$. -/
theorem IsModulusOfUniformContinuityOn.abs_integralSum_sub_integralSum_lt_of_mesh_lt
    {f : ℝ → ℝ} {ω : ℕ → ℕ} (hω : IsModulusOfUniformContinuityOn f (Set.Icc 0 1) ω) (n : ℕ)
    {π₁ π₂ : TaggedPrepartition (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one)}
    (hπ₁p : π₁.IsPartition) (hπ₁h : π₁.IsHenstock)
    (hmesh₁ : ∀ J ∈ π₁, J.upper 0 - J.lower 0 < (2 : ℝ) ^ (-(ω (n + 1) : ℤ)))
    (hπ₂p : π₂.IsPartition) (hπ₂h : π₂.IsHenstock)
    (hmesh₂ : ∀ J ∈ π₂, J.upper 0 - J.lower 0 < (2 : ℝ) ^ (-(ω (n + 1) : ℤ))) :
    |integralSum (fun x ↦ f (x 0)) BoxAdditiveMap.volume π₁ -
        integralSum (fun x ↦ f (x 0)) BoxAdditiveMap.volume π₂| <
      (2 : ℝ) ^ (-(n : ℤ) + 1) :=
  lt_of_le_of_lt
    (hω.abs_integralSum_sub_integralSum_le_of_mesh_lt n hπ₁p hπ₁h hmesh₁ hπ₂p hπ₂h hmesh₂)
    (zpow_lt_zpow_right₀ (by norm_num) (by omega))

/-- Explicit Riemann sum error bound for $\sqrt{x}$ on $[0, 1]$ with rate $n \mapsto 2(n + 1)$. -/
theorem abs_integralSum_sqrt_sub_integral_le_of_mesh_lt (n : ℕ)
    {π : TaggedPrepartition (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one)}
    (hπp : π.IsPartition) (hπh : π.IsHenstock)
    (hmesh : ∀ J ∈ π, J.upper 0 - J.lower 0 < (2 : ℝ) ^ (-((2 * (n + 1) : ℕ) : ℤ))) :
    |integralSum (fun x ↦ √(x 0)) BoxAdditiveMap.volume π - ∫ x in (0 : ℝ)..1, √x| ≤
      (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) :=
  isModulusOfUniformContinuityOn_sqrt_Icc.abs_integralSum_sub_integral_le_of_mesh_lt n hπp hπh hmesh

/-- Explicit Cauchy discrepancy bound for $\sqrt{x}$ on $[0, 1]$ with rate $n \mapsto 2(n + 1)$. -/
theorem abs_integralSum_sqrt_sub_integralSum_lt_of_mesh_lt (n : ℕ)
    {π₁ π₂ : TaggedPrepartition (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one)}
    (hπ₁p : π₁.IsPartition) (hπ₁h : π₁.IsHenstock)
    (hmesh₁ : ∀ J ∈ π₁, J.upper 0 - J.lower 0 < (2 : ℝ) ^ (-((2 * (n + 1) : ℕ) : ℤ)))
    (hπ₂p : π₂.IsPartition) (hπ₂h : π₂.IsHenstock)
    (hmesh₂ : ∀ J ∈ π₂, J.upper 0 - J.lower 0 < (2 : ℝ) ^ (-((2 * (n + 1) : ℕ) : ℤ))) :
    |integralSum (fun x ↦ √(x 0)) BoxAdditiveMap.volume π₁ -
        integralSum (fun x ↦ √(x 0)) BoxAdditiveMap.volume π₂| <
      (2 : ℝ) ^ (-(n : ℤ) + 1) :=
  isModulusOfUniformContinuityOn_sqrt_Icc.abs_integralSum_sub_integralSum_lt_of_mesh_lt n
    hπ₁p hπ₁h hmesh₁ hπ₂p hπ₂h hmesh₂

/-- Dirichlet's rational indicator $\mathbf{1}_{\mathbb{Q}} : \mathbb{R} \to \mathbb{R}$, equal to
$1$ on $\mathbb{Q}$ and $0$ on $\mathbb{R} \setminus \mathbb{Q}$. -/
@[expose]
noncomputable def ratIndicator : ℝ → ℝ :=
  Set.indicator (Set.range ((↑) : ℚ → ℝ)) 1

/-- Definitional unfolding of `ratIndicator` as the indicator function of the range of
$\mathbb{Q} \hookrightarrow \mathbb{R}$. -/
lemma ratIndicator_def : ratIndicator = Set.indicator (Set.range ((↑) : ℚ → ℝ)) 1 := rfl

/-- `ratIndicator` evaluates to $1$ on every rational real number. -/
@[simp, grind =]
lemma ratIndicator_ratCast (q : ℚ) : ratIndicator (q : ℝ) = 1 :=
  Set.indicator_of_mem (Set.mem_range_self q) 1

/-- `ratIndicator` evaluates to $0$ on every irrational real number. -/
lemma ratIndicator_of_irrational {x : ℝ} (hx : Irrational x) : ratIndicator x = 0 :=
  Set.indicator_of_notMem (fun h ↦ hx h) 1

/-- `ratIndicator x = 0` if and only if $x$ is irrational. -/
@[simp, grind =]
lemma ratIndicator_eq_zero_iff {x : ℝ} : ratIndicator x = 0 ↔ Irrational x := by
  by_cases h : ∃ q : ℚ, (q : ℝ) = x
  · obtain ⟨q, rfl⟩ := h; simp [Irrational]
  · exact ⟨fun _ ↦ h, fun _ ↦ ratIndicator_of_irrational h⟩

/-- No function $\omega : \mathbb{N} \to \mathbb{N}$ is a modulus of uniform continuity for
Dirichlet's rational indicator `ratIndicator` on $[0, 1]$. -/
theorem not_isModulusOfUniformContinuityOn_ratIndicator_Icc (ω : ℕ → ℕ) :
    ¬ IsModulusOfUniformContinuityOn ratIndicator (Set.Icc 0 1) ω := by
  intro hω
  set δ : ℝ := min 1 ((2 : ℝ) ^ (-(ω 0 : ℤ)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδ_le_pow : δ ≤ (2 : ℝ) ^ (-(ω 0 : ℤ)) := min_le_right _ _
  obtain ⟨z, hz_irr, hz_gt, hz_lt⟩ := exists_irrational_btwn hδ_pos
  have hz_mem : z ∈ Set.Icc (0 : ℝ) 1 := ⟨hz_gt.le, (hz_lt.trans_le hδ_le_one).le⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hdist : |(0 : ℝ) - z| < (2 : ℝ) ^ (-(ω 0 : ℤ)) := by
    rw [zero_sub, abs_neg, abs_of_pos hz_gt]; exact lt_of_lt_of_le hz_lt hδ_le_pow
  have hval := isModulusOfUniformContinuityOn_real_iff.mp hω 0 h0_mem hz_mem hdist
  have h0_val : ratIndicator 0 = 1 := by exact_mod_cast ratIndicator_ratCast 0
  rw [h0_val, ratIndicator_of_irrational hz_irr] at hval; norm_num at hval

/-- Dirichlet's indicator function `ratIndicator` is not effectively uniformly continuous on
$[0, 1]$. -/
theorem not_effectivelyUniformlyContinuousOn_ratIndicator_Icc :
    ¬ EffectivelyUniformlyContinuousOn ratIndicator (Set.Icc 0 1) :=
  fun ⟨ω, hω⟩ ↦ not_isModulusOfUniformContinuityOn_ratIndicator_Icc ω hω

/-- Dirichlet's rational indicator `ratIndicator` is not Riemann box integrable on the unit
interval box $(0, 1]$. -/
theorem not_integrable_riemann_ratIndicator_unitIntervalBox :
    ¬ BoxIntegral.Integrable (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one)
        IntegrationParams.Riemann (fun x ↦ ratIndicator (x 0)) BoxAdditiveMap.volume := by
  let I : Box (Fin 1) := TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one
  intro hint
  rcases (BoxIntegral.integrable_iff_cauchy_basis.mp hint) (1 / 2) (by norm_num) with
    ⟨r, hr, hcauchy⟩
  set δ : ℝ := (r 0 0 : ℝ)
  have hδ : 0 < δ := (r 0 0).property
  have hr_const : ∀ x : Fin 1 → ℝ, (r 0 x : ℝ) = δ := fun x ↦
    congrArg Subtype.val (hr 0 rfl x)
  let rHalf : (Fin 1 → ℝ) → Set.Ioi (0 : ℝ) := fun _ ↦ ⟨δ / 2, half_pos hδ⟩
  rcases (⊤ : Prepartition I).exists_tagged_le_isHenstock_isSubordinate_iUnion_eq rHalf with
    ⟨π₀, -, _, hSub₀, -, hU₀⟩
  have hP₀ : π₀.IsPartition :=
    π₀.isPartition_iff_iUnion_eq.mpr (hU₀.trans Prepartition.iUnion_top)
  have hwidth : ∀ J : Box (Fin 1), J ∈ π₀ → J.upper 0 - J.lower 0 ≤ δ := by
    intro J hJ
    have hl : (fun _ : Fin 1 ↦ J.lower 0) ∈ Metric.closedBall (π₀.tag J) (rHalf (π₀.tag J)) :=
      hSub₀ J hJ ⟨fun i ↦ by rw [Fin.eq_zero i],
        fun i ↦ by rw [Fin.eq_zero i]; exact (J.lower_lt_upper 0).le⟩
    have hu : (fun _ : Fin 1 ↦ J.upper 0) ∈ Metric.closedBall (π₀.tag J) (rHalf (π₀.tag J)) :=
      hSub₀ J hJ ⟨fun i ↦ by rw [Fin.eq_zero i]; exact (J.lower_lt_upper 0).le,
        fun i ↦ by rw [Fin.eq_zero i]⟩
    have hl0 : dist (J.lower 0) (π₀.tag J 0) ≤ δ / 2 :=
      (dist_pi_le_iff (half_pos hδ).le).mp (Metric.mem_closedBall.mp hl) 0
    have hu0 : dist (J.upper 0) (π₀.tag J 0) ≤ δ / 2 :=
      (dist_pi_le_iff (half_pos hδ).le).mp (Metric.mem_closedBall.mp hu) 0
    rw [Real.dist_eq] at hl0 hu0
    linarith [abs_le.mp hl0, abs_le.mp hu0]
  have hrat : ∀ J : Box (Fin 1), ∃ q : ℚ, (q : ℝ) ∈ Set.Icc (J.lower 0) (J.upper 0) ∧
      (J ≤ I → (fun _ : Fin 1 ↦ (q : ℝ)) ∈ Box.Icc I) := by
    intro J
    rcases exists_rat_btwn (J.lower_lt_upper 0) with ⟨q, hql, hqu⟩
    refine ⟨q, ⟨hql.le, hqu.le⟩, fun hJI ↦ Box.le_iff_Icc.mp hJI ?_⟩
    exact ⟨fun i ↦ by rw [Fin.eq_zero i]; exact hql.le,
      fun i ↦ by rw [Fin.eq_zero i]; exact hqu.le⟩
  have hirr : ∀ J : Box (Fin 1), ∃ z : ℝ, Irrational z ∧ z ∈ Set.Icc (J.lower 0) (J.upper 0) ∧
      (J ≤ I → (fun _ : Fin 1 ↦ z) ∈ Box.Icc I) := by
    intro J
    rcases exists_irrational_btwn (J.lower_lt_upper 0) with ⟨z, hz, hzl, hzu⟩
    refine ⟨z, hz, ⟨hzl.le, hzu.le⟩, fun hJI ↦ Box.le_iff_Icc.mp hJI ?_⟩
    exact ⟨fun i ↦ by rw [Fin.eq_zero i]; exact hzl.le,
      fun i ↦ by rw [Fin.eq_zero i]; exact hzu.le⟩
  choose qFun hqMem hqI using hrat
  choose zFun hzIrr hzMem hzI using hirr
  classical
  let πRat : TaggedPrepartition I :=
    { toPrepartition := π₀.toPrepartition
      tag := fun J ↦ if J ∈ π₀ then fun _ ↦ (qFun J : ℝ) else fun _ ↦ 0
      tag_mem_Icc := fun J ↦ by
        by_cases hJ : J ∈ π₀
        · rw [ite_eq_left hJ]; exact hqI J (π₀.le_of_mem' J hJ)
        · rw [ite_eq_right hJ]
          exact TauCeti.BoxIntegral.mem_Icc_intervalBox.mpr ⟨le_rfl, zero_le_one⟩ }
  let πIrr : TaggedPrepartition I :=
    { toPrepartition := π₀.toPrepartition
      tag := fun J ↦ if J ∈ π₀ then fun _ ↦ zFun J else fun _ ↦ 0
      tag_mem_Icc := fun J ↦ by
        by_cases hJ : J ∈ π₀
        · rw [ite_eq_left hJ]; exact hzI J (π₀.le_of_mem' J hJ)
        · rw [ite_eq_right hJ]
          exact TauCeti.BoxIntegral.mem_Icc_intervalBox.mpr ⟨le_rfl, zero_le_one⟩ }
  have htagRat : ∀ J : Box (Fin 1), J ∈ π₀ → πRat.tag J = fun _ ↦ (qFun J : ℝ) := fun J hJ ↦
    ite_eq_left hJ
  have htagIrr : ∀ J : Box (Fin 1), J ∈ π₀ → πIrr.tag J = fun _ ↦ zFun J := fun J hJ ↦
    ite_eq_left hJ
  have hBaseRat : IntegrationParams.Riemann.MemBaseSet I 0 (r 0) πRat := by
    refine ⟨?_, fun _ J hJ ↦ ?_, fun h ↦ Bool.noConfusion h, fun h ↦ Bool.noConfusion h⟩
    · intro J hJ x hx
      have hJ₀ : J ∈ π₀ := hJ
      rw [Metric.mem_closedBall, hr_const, dist_pi_le_iff hδ.le, htagRat J hJ₀]
      intro i; rw [Fin.eq_zero i, Real.dist_eq]
      exact (abs_sub_le_of_le_of_le (hx.1 0) (hx.2 0) (hqMem J).1 (hqMem J).2).trans (hwidth J hJ₀)
    · rw [htagRat J hJ]
      exact ⟨fun i ↦ by rw [Fin.eq_zero i]; exact (hqMem J).1,
        fun i ↦ by rw [Fin.eq_zero i]; exact (hqMem J).2⟩
  have hBaseIrr : IntegrationParams.Riemann.MemBaseSet I 0 (r 0) πIrr := by
    refine ⟨?_, fun _ J hJ ↦ ?_, fun h ↦ Bool.noConfusion h, fun h ↦ Bool.noConfusion h⟩
    · intro J hJ x hx
      have hJ₀ : J ∈ π₀ := hJ
      rw [Metric.mem_closedBall, hr_const, dist_pi_le_iff hδ.le, htagIrr J hJ₀]
      intro i; rw [Fin.eq_zero i, Real.dist_eq]
      exact (abs_sub_le_of_le_of_le (hx.1 0) (hx.2 0) (hzMem J).1 (hzMem J).2).trans (hwidth J hJ₀)
    · rw [htagIrr J hJ]
      exact ⟨fun i ↦ by rw [Fin.eq_zero i]; exact (hzMem J).1,
        fun i ↦ by rw [Fin.eq_zero i]; exact (hzMem J).2⟩
  have hSumRat : integralSum (fun x ↦ ratIndicator (x 0)) BoxAdditiveMap.volume πRat = 1 := by
    have hvolI : (volume : Measure (Fin 1 → ℝ)).real (I : Set (Fin 1 → ℝ)) = 1 - 0 := by
      rw [measureReal_def, I.volume_apply', Fin.prod_univ_one]; simp [I]
    have hsum_vol : ∑ J ∈ π₀.boxes, (volume : Measure (Fin 1 → ℝ)).real (J : Set (Fin 1 → ℝ)) = 1 :=
      by rw [← π₀.toPrepartition.measure_iUnion_toReal volume, hP₀.iUnion_eq, hvolI]; norm_num
    rw [integralSum]
    calc ∑ J ∈ πRat.boxes, BoxAdditiveMap.volume J (ratIndicator (πRat.tag J 0))
        = ∑ J ∈ π₀.boxes, (volume : Measure (Fin 1 → ℝ)).real (J : Set (Fin 1 → ℝ)) := by
          refine Finset.sum_congr rfl fun J hJ ↦ ?_
          rw [htagRat J hJ, ratIndicator_ratCast, BoxAdditiveMap.volume,
            BoxAdditiveMap.toSMul_apply, Measure.toBoxAdditive_apply, smul_eq_mul, mul_one]
      _ = 1 := hsum_vol
  have hSumIrr : integralSum (fun x ↦ ratIndicator (x 0)) BoxAdditiveMap.volume πIrr = 0 := by
    rw [integralSum]
    refine Finset.sum_eq_zero fun J hJ ↦ ?_
    rw [htagIrr J hJ, ratIndicator_of_irrational (hzIrr J), map_zero]
  have hdist := hcauchy 0 0 πRat πIrr hBaseRat hP₀ hBaseIrr hP₀
  rw [hSumRat, hSumIrr, Real.dist_eq] at hdist; norm_num at hdist

/-- There exists a function $f : \mathbb{R} \to \mathbb{R}$ that is not effectively uniformly
continuous on $[0, 1]$. -/
theorem exists_not_effectivelyUniformlyContinuousOn_Icc :
    ∃ f : ℝ → ℝ, ¬ EffectivelyUniformlyContinuousOn f (Set.Icc 0 1) :=
  ⟨ratIndicator, not_effectivelyUniformlyContinuousOn_ratIndicator_Icc⟩

/-- Every continuous function $f : \mathbb{R} \to \mathbb{R}$ on $[a, b]$ is bounded on $[a, b]$. -/
theorem exists_abs_le_Icc_of_continuousOn {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ M :=
  isCompact_Icc.exists_bound_of_continuousOn hf

/-- Every effectively uniformly continuous function on $[a, b]$ is bounded on $[a, b]$. -/
theorem EffectivelyUniformlyContinuousOn.exists_abs_le_Icc {a b : ℝ} {f : ℝ → ℝ}
    (hf : EffectivelyUniformlyContinuousOn f (Set.Icc a b)) :
    ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ M :=
  exists_abs_le_Icc_of_continuousOn hf.continuousOn

end UnitIntervalAndRiemannBoxIntegral
