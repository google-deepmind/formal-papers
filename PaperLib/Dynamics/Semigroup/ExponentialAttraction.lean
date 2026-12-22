module

public import PaperLib.Dynamics.Semigroup.Defs

/-!
# Continuous-Time Exponential Attraction, Rate Uniformization, and Transitivity

This module develops continuous-time exponential attraction at a prescribed rate and exponentially
attracting sets for one-parameter dynamical families `S : ℝ → H → H` on pseudometric spaces,
seminormed additive commutative groups, and real normed spaces:
1. Forward invariance of direct images under semiconjugacies
   (`Dynamics.Semigroup.isForwardInvariant_image_of_semiconjugacy`) and two-parameter `t = a + b`
   exponential decay balancing (`Dynamics.Semigroup.exp_decay_of_add_split_le`,
   `Dynamics.Semigroup.hausdorffESemidist_le_of_add_split_le`,
   `Dynamics.Semigroup.exponentiallyAttractsAtRate_of_add_split_le`).
2. Exponential attraction at rate `ω ∈ ℝ` (`Dynamics.Semigroup.ExponentiallyAttractsAtRate`) in the
   extended asymmetric Hausdorff semidistance `Metric.hausdorffESemidist`, its monotonicity,
   closure invariance, nonemptiness, uniform attraction bridge, real-valued
   `Metric.hausdorffSemidist` equivalence on bounded sets, and full forward-orbit boundedness.
3. Exponentially attracting sets (`Dynamics.Semigroup.IsExponentiallyAttractingSet`), closed
   `infEDist`-neighborhood absorbing sets, ultimate dissipativity, upgrade from set-dependent
   exponential rates to a single uniform rate
   (`Dynamics.Semigroup.isExponentiallyAttractingSet_of_forall_isBounded_exists_rate`),
   absorbing-set extension (`Dynamics.Semigroup.exponentiallyAttractsAtRate_of_isAbsorbingSet`,
   `Dynamics.Semigroup.isExponentiallyAttractingSet_of_isAbsorbingSet`), pre-entering spatial Hölder
   bounds, and local-Hölder transitivity of exponential attraction
   (`Dynamics.Semigroup.isExponentiallyAttractingSet_trans_of_local_holder`).
4. Monotone positive norm-radius and closed-ball characterizations and closed-ball rate
   uniformization on seminormed additive commutative groups
   (`Dynamics.Semigroup.isExponentiallyAttractingSet_iff_monotone_radius`,
   `Dynamics.Semigroup.isExponentiallyAttractingSet_iff_closedBall`,
   `Dynamics.Semigroup.isExponentiallyAttractingSet_of_forall_closedBall_exists_rate`), together
   with positive and `[Nontrivial]` negative witnesses via
   `PaperLib.Dynamics.Semigroup.expContractionFlow`.

## Main declarations

- `Dynamics.Semigroup.isForwardInvariant_image_of_semiconjugacy`,
  `Dynamics.Semigroup.exp_decay_of_add_split_le`: semiconjugacy forward invariance and two-parameter
  `t = a + b` exponential decay balancing.
- `Dynamics.Semigroup.ExponentiallyAttractsAtRate`,
  `Dynamics.Semigroup.exponentiallyAttractsAtRate_iff_hausdorffSemidist`,
  `Dynamics.Semigroup.ExponentiallyAttractsAtRate.uniformlyAttracts`,
  `Dynamics.Semigroup.ExponentiallyAttractsAtRate.isBounded_biUnion_orbit`: exponential attraction
  at rate `ω`, real Hausdorff semidistance equivalence, uniform attraction, and forward-orbit
  boundedness.
- `Dynamics.Semigroup.IsExponentiallyAttractingSet`,
  `Dynamics.Semigroup.IsExponentiallyAttractingSet.isUltimatelyDissipative`,
  `Dynamics.Semigroup.isExponentiallyAttractingSet_of_forall_isBounded_exists_rate`,
  `Dynamics.Semigroup.isExponentiallyAttractingSet_of_isAbsorbingSet`,
  `Dynamics.Semigroup.isExponentiallyAttractingSet_trans_of_local_holder`: exponentially attracting
  sets, ultimate dissipativity, rate uniformization, absorbing-set extension, and local-Hölder
  transitivity.
- `Dynamics.Semigroup.isExponentiallyAttractingSet_iff_monotone_radius`,
  `Dynamics.Semigroup.isExponentiallyAttractingSet_iff_closedBall`,
  `Dynamics.Semigroup.isExponentiallyAttractingSet_of_forall_closedBall_exists_rate`: monotone
  norm-radius and closed-ball characterizations and rate upgrade on seminormed groups.
- `Dynamics.Semigroup.exponentiallyAttractsAtRate_singleton_zero_expContractionFlow_closedBall`,
  `Dynamics.Semigroup.isExponentiallyAttractingSet_singleton_zero_expContractionFlow`,
  `Dynamics.Semigroup.not_exponentiallyAttractsAtRate_singleton_zero_expContractionFlow_zero`,
  `Dynamics.Semigroup.not_isExponentiallyAttractingSet_singleton_zero_expContractionFlow_zero`:
  positive and `[Nontrivial]` negative witnesses on real normed spaces.

## References

* Radoslaw Czaja, Stefanie Sonner, *A panoramic view of exponential attractors*,
  arXiv:2506.10388 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics.Semigroup

open PaperLib.Dynamics.Semigroup

/-! ### Semiconjugacy forward invariance and two-parameter exponential decay balancing -/

section SemiconjugacyAndSplitDecay

/-- If $E \subseteq \alpha$ is forward invariant under $S : \mathbb{R} \to \alpha \to \alpha$ and
$S'_t(\Lambda(z)) = \Lambda(S_t(z))$ for all $t \ge 0$ and $z \in E$, then the direct image
$\Lambda(E) \subseteq V$ is forward invariant under $S'$. -/
lemma isForwardInvariant_image_of_semiconjugacy {α V : Type*} {S : ℝ → α → α} {S' : ℝ → V → V}
    {Λ : α → V} {E : Set α} (hE_inv : IsForwardInvariant S E)
    (hconj : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ z ∈ E, S' t (Λ z) = Λ (S t z)) :
    IsForwardInvariant S' (Λ '' E) := by
  rintro t ht _ ⟨z, hz, rfl⟩
  rw [hconj ht z hz]
  exact ⟨S t z, IsForwardInvariant.mem_of_mem hE_inv ht hz, rfl⟩

/-- **Two-parameter $t = a + b$ exponential decay balancing**: for any
$f : \mathbb{R} \to \mathbb{R}$, $\ell \ge 0$, $\mu > 0$, $\omega > 0$, and
$C_1, C_2 \in \mathbb{R}$, if $f(a + b) \le C_1 e^{\ell a - \mu b} + C_2 e^{-\omega a}$ for all
$a, b \ge 0$, then $f(t) \le (C_1 + C_2) \exp\bigl(-\frac{\mu \omega}{\mu + \omega + \ell} t\bigr)$
for all $t \ge 0$. -/
theorem exp_decay_of_add_split_le {f : ℝ → ℝ} {C₁ C₂ ℓ μ ω : ℝ} (hℓ : 0 ≤ ℓ) (hμ : 0 < μ)
    (hω : 0 < ω)
    (h_split : ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b →
      f (a + b) ≤ C₁ * Real.exp (ℓ * a - μ * b) + C₂ * Real.exp (-ω * a))
    {t : ℝ} (ht : 0 ≤ t) :
    f t ≤ (C₁ + C₂) * Real.exp (-(μ * ω / (μ + ω + ℓ)) * t) := by
  have hden : 0 < μ + ω + ℓ := by linarith
  let a : ℝ := μ / (μ + ω + ℓ) * t
  let b : ℝ := (ω + ℓ) / (μ + ω + ℓ) * t
  have ha : 0 ≤ a := mul_nonneg (div_nonneg hμ.le hden.le) ht
  have hb : 0 ≤ b := mul_nonneg (div_nonneg (by linarith) hden.le) ht
  have hab : a + b = t := by
    dsimp [a, b]
    field_simp [hden.ne']
    ring
  have hexp₁ : ℓ * a - μ * b = -(μ * ω / (μ + ω + ℓ)) * t := by
    dsimp [a, b]
    field_simp [hden.ne']
    ring
  have hexp₂ : -ω * a = -(μ * ω / (μ + ω + ℓ)) * t := by
    dsimp [a]
    ring
  calc
    f t = f (a + b) := by rw [hab]
    _ ≤ C₁ * Real.exp (ℓ * a - μ * b) + C₂ * Real.exp (-ω * a) := h_split ha hb
    _ = (C₁ + C₂) * Real.exp (-(μ * ω / (μ + ω + ℓ)) * t) := by
      rw [hexp₁, hexp₂]
      ring

/-- Helper bound shifting a post-entry exponential factor $C_0 e^{-\omega(t - t_0)}$ to
$\max(C_0, D) e^{\omega t_0} e^{-\omega t}$ for $C_0 \in \mathbb{R}$. -/
private lemma mul_exp_sub_le_max_mul_exp (C₀ D ω t₀ t : ℝ) :
    C₀ * Real.exp (-ω * (t - t₀)) ≤
      max C₀ D * Real.exp (ω * t₀) * Real.exp (-ω * t) := by
  have heq : C₀ * Real.exp (-ω * (t - t₀)) = C₀ * Real.exp (ω * t₀) * Real.exp (-ω * t) := by
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  rw [heq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left C₀ D) (Real.exp_pos _).le) (Real.exp_pos _).le

/-- Helper bound dominating a pre-entry constant $D$ on $[0, t_0]$ by
$\max(C_0, D) e^{\omega t_0} e^{-\omega t}$ when $C_0 \ge 0$, $\omega \ge 0$, and $t \le t_0$. -/
private lemma le_max_mul_exp_of_le {C₀ D ω t t₀ : ℝ} (hC₀ : 0 ≤ C₀) (hω : 0 ≤ ω) (ht : t ≤ t₀) :
    D ≤ max C₀ D * Real.exp (ω * t₀) * Real.exp (-ω * t) := by
  calc
    D = D * Real.exp (ω * t) * Real.exp (-ω * t) := by
      have h0 : ω * t + -ω * t = 0 := by ring
      rw [mul_assoc, ← Real.exp_add, h0, Real.exp_zero, mul_one]
    _ ≤ max C₀ D * Real.exp (ω * t₀) * Real.exp (-ω * t) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_right C₀ D) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hω))
          (Real.exp_pos _).le (hC₀.trans (le_max_left C₀ D)))
        (Real.exp_pos _).le

end SemiconjugacyAndSplitDecay

/-! ### Exponential attraction at a prescribed rate and real Hausdorff semidistance bridges -/

section ExponentialAttractionPseudoMetric

open Set Filter Bornology Topology
open scoped ENNReal

variable {H : Type*} [PseudoMetricSpace H]

/-- A subset $M \subseteq H$ of a pseudometric space $H$ exponentially attracts $D \subseteq H$
under $S : \mathbb{R} \to H \to H$ at rate $\omega \in \mathbb{R}$ if there exists $C \ge 0$ such
that $d_H^{\mathrm{ext}}(S_t(D), M) \le \mathrm{ofReal}(C e^{-\omega t})$ for all $t \ge 0$. -/
def ExponentiallyAttractsAtRate (S : ℝ → H → H) (M D : Set H) (ω : ℝ) : Prop :=
  ∃ C ≥ 0, ∀ ⦃t : ℝ⦄, 0 ≤ t →
    Metric.hausdorffESemidist (S t '' D) M ≤ ENNReal.ofReal (C * Real.exp (-ω * t))

/-- Function-level definitional equality for `Dynamics.Semigroup.ExponentiallyAttractsAtRate`. -/
lemma exponentiallyAttractsAtRate_def :
    ExponentiallyAttractsAtRate (H := H) =
      fun S M D ω ↦ ∃ C ≥ 0, ∀ ⦃t : ℝ⦄, 0 ≤ t →
        Metric.hausdorffESemidist (S t '' D) M ≤ ENNReal.ofReal (C * Real.exp (-ω * t)) :=
  rfl

/-- Unfolding characterization of `Dynamics.Semigroup.ExponentiallyAttractsAtRate`. -/
@[simp, grind =]
lemma exponentiallyAttractsAtRate_iff {S : ℝ → H → H} {M D : Set H} {ω : ℝ} :
    ExponentiallyAttractsAtRate S M D ω ↔
      ∃ C ≥ 0, ∀ ⦃t : ℝ⦄, 0 ≤ t →
        Metric.hausdorffESemidist (S t '' D) M ≤ ENNReal.ofReal (C * Real.exp (-ω * t)) :=
  Iff.rfl

/-- Every subset $M \subseteq H$ exponentially attracts the empty set $\emptyset$ at any rate
$\omega \in \mathbb{R}$. -/
lemma exponentiallyAttractsAtRate_empty (S : ℝ → H → H) (M : Set H) (ω : ℝ) :
    ExponentiallyAttractsAtRate S M (∅ : Set H) ω :=
  ⟨0, le_rfl, fun _ _ ↦ by simp⟩

/-- Monotonicity of `Dynamics.Semigroup.ExponentiallyAttractsAtRate` in the attracted set: if $M$
exponentially attracts $D_2$ at rate $\omega$ and $D_1 \subseteq D_2$, then $M$ exponentially
attracts $D_1$ at rate $\omega$. -/
lemma ExponentiallyAttractsAtRate.mono_right {S : ℝ → H → H} {M D₁ D₂ : Set H} {ω : ℝ}
    (h : ExponentiallyAttractsAtRate S M D₂ ω) (hD : D₁ ⊆ D₂) :
    ExponentiallyAttractsAtRate S M D₁ ω :=
  let ⟨C, hC, h_le⟩ := h
  ⟨C, hC, fun _ ht ↦ (Metric.hausdorffESemidist_mono_left (image_mono hD)).trans (h_le ht)⟩

/-- Monotonicity of `Dynamics.Semigroup.ExponentiallyAttractsAtRate` in the attracting set: if $M_1$
exponentially attracts $D$ at rate $\omega$ and $M_1 \subseteq M_2$, then $M_2$ exponentially
attracts $D$ at rate $\omega$. -/
lemma ExponentiallyAttractsAtRate.mono_left {S : ℝ → H → H} {M₁ M₂ D : Set H} {ω : ℝ}
    (h : ExponentiallyAttractsAtRate S M₁ D ω) (hM : M₁ ⊆ M₂) :
    ExponentiallyAttractsAtRate S M₂ D ω :=
  let ⟨C, hC, h_le⟩ := h
  ⟨C, hC, fun _ ht ↦ (Metric.hausdorffESemidist_anti_right hM).trans (h_le ht)⟩

/-- Antitonicity of `Dynamics.Semigroup.ExponentiallyAttractsAtRate` in the decay rate: if $M$
exponentially attracts $D$ at rate $\omega_2$ and $\omega_1 \le \omega_2$, then $M$ exponentially
attracts $D$ at rate $\omega_1$. -/
lemma ExponentiallyAttractsAtRate.anti_rate {S : ℝ → H → H} {M D : Set H} {ω₁ ω₂ : ℝ}
    (h : ExponentiallyAttractsAtRate S M D ω₂) (hω : ω₁ ≤ ω₂) :
    ExponentiallyAttractsAtRate S M D ω₁ :=
  let ⟨C, hC, h_le⟩ := h
  ⟨C, hC, fun _ ht ↦ (h_le ht).trans
    (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC))⟩

/-- Exponential attraction to $\overline{M}$ at rate $\omega$ is equivalent to exponential
attraction to $M$ at rate $\omega$. -/
@[grind =]
lemma exponentiallyAttractsAtRate_closure_right {S : ℝ → H → H} {M D : Set H} {ω : ℝ} :
    ExponentiallyAttractsAtRate S (closure M) D ω ↔ ExponentiallyAttractsAtRate S M D ω := by
  simp only [exponentiallyAttractsAtRate_iff, Metric.hausdorffESemidist_closure_right]

/-- If $M \subseteq H$ exponentially attracts a nonempty subset $D \subseteq H$ at rate $\omega$,
then $M$ is nonempty. -/
lemma ExponentiallyAttractsAtRate.nonempty_of_nonempty {S : ℝ → H → H} {M D : Set H} {ω : ℝ}
    (h : ExponentiallyAttractsAtRate S M D ω) (hD : D.Nonempty) :
    M.Nonempty := by
  by_contra hM
  rw [not_nonempty_iff_eq_empty] at hM
  subst hM
  rcases h with ⟨_, -, h_le⟩
  have htop := h_le (le_rfl : (0 : ℝ) ≤ 0)
  rw [Metric.hausdorffESemidist_empty_right (hD.image (S 0))] at htop
  exact ENNReal.ofReal_ne_top (top_unique htop)

/-- Exponential attraction at a strictly positive rate $\omega > 0$ implies uniform attraction
(`PaperLib.Dynamics.Semigroup.UniformlyAttracts`). -/
theorem ExponentiallyAttractsAtRate.uniformlyAttracts {S : ℝ → H → H} {M D : Set H} {ω : ℝ}
    (h : ExponentiallyAttractsAtRate S M D ω) (hω : 0 < ω) :
    UniformlyAttracts S M D := by
  rcases h with ⟨C, -, h_le⟩
  rw [uniformlyAttracts_iff]
  have htend : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (C * Real.exp (-ω * t))) atTop (𝓝 0) :=
    ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_const_mul_exp_neg_mul_atTop_nhds_zero hω C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using h_le ht

/-- In a pseudometric space $H$, for any nonempty bounded set $M \subseteq H$ and
$R \in \mathbb{R}$, the closed neighborhood
$\{x \in H : \mathrm{infEDist}(x, M) \le \mathrm{ofReal}(R)\}$ is bounded.
-/
lemma isBounded_of_infEDist_le_ofReal {M : Set H} (hM_bdd : IsBounded M) (hM_ne : M.Nonempty)
    (R : ℝ) :
    IsBounded {x : H | Metric.infEDist x M ≤ ENNReal.ofReal R} := by
  rcases hM_ne with ⟨m₀, hm₀⟩
  let R' := max R 0 + 1
  have hR'_pos : 0 < R' := by
    dsimp [R']
    positivity
  refine Metric.isBounded_iff.mpr ⟨2 * (Metric.diam M + R'), fun x hx y hy ↦ ?_⟩
  have hbound : ∀ z ∈ {w : H | Metric.infEDist w M ≤ ENNReal.ofReal R},
      dist z m₀ ≤ Metric.diam M + R' := fun z hz ↦ by
    have hlt : Metric.infEDist z M < ENNReal.ofReal R' :=
      hz.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR'_pos).mpr
        (by dsimp [R']; linarith [le_max_left R 0]))
    rcases (Metric.infEDist_lt_iff (x := z) (s := M)).mp hlt with ⟨m, hm, hzm⟩
    have hd : dist z m < R' :=
      (dist_edist z m) ▸ (ENNReal.lt_ofReal_iff_toReal_lt (edist_ne_top z m)).mp hzm
    linarith [dist_triangle z m m₀, Metric.dist_le_diam_of_mem hM_bdd hm hm₀]
  linarith [hbound x hx, hbound y hy, dist_triangle_right x y m₀]

/-- If $M \subseteq H$ is nonempty and bounded and
$d_H^{\mathrm{ext}}(A, M) \le \mathrm{ofReal}(R)$ for some $R \in \mathbb{R}$, then $A$ is bounded.
-/
lemma isBounded_of_hausdorffESemidist_le_ofReal {A M : Set H} (hM_bdd : IsBounded M)
    (hM_ne : M.Nonempty) {R : ℝ} (h : Metric.hausdorffESemidist A M ≤ ENNReal.ofReal R) :
    IsBounded A :=
  (isBounded_of_infEDist_le_ofReal hM_bdd hM_ne R).subset
    fun _ ha ↦ (Metric.infEDist_le_hausdorffESemidist ha).trans h

/-- When $M \subseteq H$ is nonempty and bounded and $R \ge 0$, the extended estimate
$d_H^{\mathrm{ext}}(A, M) \le \mathrm{ofReal}(R)$ holds if and only if $A$ is bounded and the real
Hausdorff semidistance satisfies $d_H(A, M) \le R$. -/
theorem hausdorffESemidist_le_ofReal_iff_hausdorffSemidist {A M : Set H} (hM_bdd : IsBounded M)
    (hM_ne : M.Nonempty) {R : ℝ} (hR : 0 ≤ R) :
    Metric.hausdorffESemidist A M ≤ ENNReal.ofReal R ↔
      IsBounded A ∧ Metric.hausdorffSemidist A M ≤ R := by
  constructor
  · intro h
    refine ⟨isBounded_of_hausdorffESemidist_le_ofReal hM_bdd hM_ne h, ?_⟩
    rw [← Metric.toReal_hausdorffESemidist A M, ← ENNReal.toReal_ofReal hR]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  · rintro ⟨hA_bdd, h_le⟩
    rw [← Metric.ofReal_hausdorffSemidist hA_bdd hM_ne]
    exact ENNReal.ofReal_le_ofReal h_le

/-- When $M \subseteq H$ is nonempty and bounded, `Dynamics.Semigroup.ExponentiallyAttractsAtRate`
is equivalent to boundedness of $S_t(D)$ paired with real Hausdorff semidistance decay
$d_H(S_t(D), M) \le C e^{-\omega t}$ for all $t \ge 0$. -/
theorem exponentiallyAttractsAtRate_iff_hausdorffSemidist {S : ℝ → H → H} {M D : Set H}
    (hM_bdd : IsBounded M) (hM_ne : M.Nonempty) {ω : ℝ} :
    ExponentiallyAttractsAtRate S M D ω ↔
      ∃ C ≥ 0, ∀ ⦃t : ℝ⦄, 0 ≤ t →
        IsBounded (S t '' D) ∧
          Metric.hausdorffSemidist (S t '' D) M ≤ C * Real.exp (-ω * t) := by
  simp only [exponentiallyAttractsAtRate_iff]
  refine exists_congr fun C ↦ and_congr_right fun hC ↦ forall₂_congr fun t _ ↦ ?_
  exact hausdorffESemidist_le_ofReal_iff_hausdorffSemidist hM_bdd hM_ne
    (mul_nonneg hC (Real.exp_pos _).le)

/-- When $M \subseteq H$ is nonempty and $S_t(D)$ is bounded for all $t \ge 0$, a real Hausdorff
semidistance bound $d_H(S_t(D), M) \le C e^{-\omega t}$ ($C \ge 0$) implies
`Dynamics.Semigroup.ExponentiallyAttractsAtRate`. -/
theorem exponentiallyAttractsAtRate_of_hausdorffSemidist {S : ℝ → H → H} {M D : Set H}
    (hM_ne : M.Nonempty) (hbdd : ∀ ⦃t : ℝ⦄, 0 ≤ t → IsBounded (S t '' D)) {C ω : ℝ}
    (hC : 0 ≤ C)
    (h_le : ∀ ⦃t : ℝ⦄, 0 ≤ t → Metric.hausdorffSemidist (S t '' D) M ≤ C * Real.exp (-ω * t)) :
    ExponentiallyAttractsAtRate S M D ω :=
  ⟨C, hC, fun _ ht ↦ (Metric.ofReal_hausdorffSemidist (hbdd ht) hM_ne).symm.trans_le
    (ENNReal.ofReal_le_ofReal (h_le ht))⟩

/-- If $M \subseteq H$ is nonempty and bounded and exponentially attracts $D \subseteq H$ at rate
$\omega \ge 0$, then the full forward orbit $\bigcup_{t \ge 0} S_t(D)$ is bounded in $H$. -/
lemma ExponentiallyAttractsAtRate.isBounded_biUnion_orbit {S : ℝ → H → H} {M D : Set H} {ω : ℝ}
    (h : ExponentiallyAttractsAtRate S M D ω) (hM_bdd : IsBounded M) (hM_ne : M.Nonempty)
    (hω : 0 ≤ ω) :
    IsBounded (⋃ t ≥ (0 : ℝ), S t '' D) := by
  rcases h with ⟨C, hC, h_le⟩
  refine (isBounded_of_infEDist_le_ofReal hM_bdd hM_ne C).subset fun y hy ↦ ?_
  rcases mem_iUnion₂.mp hy with ⟨t, ht, hyt⟩
  have hexp : C * Real.exp (-ω * t) ≤ C :=
    mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr (by nlinarith))
  exact (Metric.infEDist_le_hausdorffESemidist hyt).trans
    ((h_le ht).trans (ENNReal.ofReal_le_ofReal hexp))

/-- Extended Hausdorff semidistance form of two-parameter $t = a + b$ exponential decay balancing
with explicit prefactor $C_1 + C_2$ for $C_1, C_2 \ge 0$, $\ell \ge 0$, and $\mu, \omega > 0$. -/
theorem hausdorffESemidist_le_of_add_split_le {S : ℝ → H → H} {M D : Set H}
    {C₁ C₂ ℓ μ ω : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hℓ : 0 ≤ ℓ) (hμ : 0 < μ) (hω : 0 < ω)
    (h_split : ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b →
      Metric.hausdorffESemidist (S (a + b) '' D) M ≤
        ENNReal.ofReal (C₁ * Real.exp (ℓ * a - μ * b) + C₂ * Real.exp (-ω * a)))
    {t : ℝ} (ht : 0 ≤ t) :
    Metric.hausdorffESemidist (S t '' D) M ≤
      ENNReal.ofReal ((C₁ + C₂) * Real.exp (-(μ * ω / (μ + ω + ℓ)) * t)) := by
  let g : ℝ → ℝ := fun u ↦ Metric.hausdorffSemidist (S u '' D) M
  have hfin : Metric.hausdorffESemidist (S t '' D) M ≠ ⊤ := by
    have h0 := h_split ht le_rfl
    rw [add_zero] at h0
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h0
  have hg_split : ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b →
      g (a + b) ≤ C₁ * Real.exp (ℓ * a - μ * b) + C₂ * Real.exp (-ω * a) := fun a b ha hb ↦ by
    dsimp only [g]
    have hrhs : 0 ≤ C₁ * Real.exp (ℓ * a - μ * b) + C₂ * Real.exp (-ω * a) := by positivity
    rw [← ENNReal.toReal_ofReal hrhs, ← Metric.toReal_hausdorffESemidist]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (h_split ha hb)
  rw [← Metric.ofReal_hausdorffSemidist_of_ne_top hfin]
  exact ENNReal.ofReal_le_ofReal (exp_decay_of_add_split_le hℓ hμ hω hg_split ht)

/-- Two-parameter $t = a + b$ exponential decay balancing packaged as
`Dynamics.Semigroup.ExponentiallyAttractsAtRate` at rate $\frac{\mu \omega}{\mu + \omega + \ell}$.
-/
theorem exponentiallyAttractsAtRate_of_add_split_le {S : ℝ → H → H} {M D : Set H}
    {C₁ C₂ ℓ μ ω : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hℓ : 0 ≤ ℓ) (hμ : 0 < μ) (hω : 0 < ω)
    (h_split : ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b →
      Metric.hausdorffESemidist (S (a + b) '' D) M ≤
        ENNReal.ofReal (C₁ * Real.exp (ℓ * a - μ * b) + C₂ * Real.exp (-ω * a))) :
    ExponentiallyAttractsAtRate S M D (μ * ω / (μ + ω + ℓ)) :=
  ⟨C₁ + C₂, add_nonneg hC₁ hC₂,
    fun _ ht ↦ hausdorffESemidist_le_of_add_split_le hC₁ hC₂ hℓ hμ hω h_split ht⟩

/-! ### Exponentially attracting sets, rate uniformization, and local-Hölder transitivity -/

/-- A subset $M \subseteq H$ of a pseudometric space $H$ is an exponentially attracting set for
$S : \mathbb{R} \to H \to H$ if there exists a single uniform rate $\omega > 0$ at which $M$
exponentially attracts every bounded subset $B \subseteq H$. -/
def IsExponentiallyAttractingSet (S : ℝ → H → H) (M : Set H) : Prop :=
  ∃ ω > 0, ∀ B : Set H, IsBounded B → ExponentiallyAttractsAtRate S M B ω

/-- Function-level definitional equality for `Dynamics.Semigroup.IsExponentiallyAttractingSet`. -/
lemma isExponentiallyAttractingSet_def :
    IsExponentiallyAttractingSet (H := H) =
      fun S M ↦ ∃ ω > 0, ∀ B : Set H, IsBounded B → ExponentiallyAttractsAtRate S M B ω :=
  rfl

/-- Unfolding characterization of `Dynamics.Semigroup.IsExponentiallyAttractingSet`. -/
@[simp, grind =]
lemma isExponentiallyAttractingSet_iff {S : ℝ → H → H} {M : Set H} :
    IsExponentiallyAttractingSet S M ↔
      ∃ ω > 0, ∀ B : Set H, IsBounded B → ExponentiallyAttractsAtRate S M B ω :=
  Iff.rfl

/-- Every exponentially attracting set $M \subseteq H$ uniformly attracts every bounded subset
$B \subseteq H$. -/
theorem IsExponentiallyAttractingSet.uniformlyAttracts {S : ℝ → H → H} {M B : Set H}
    (hM : IsExponentiallyAttractingSet S M) (hB : IsBounded B) :
    UniformlyAttracts S M B :=
  let ⟨_, hω, hattr⟩ := hM
  (hattr B hB).uniformlyAttracts hω

/-- On a nonempty pseudometric space $H$, every exponentially attracting set is nonempty. -/
lemma IsExponentiallyAttractingSet.nonempty [Nonempty H] {S : ℝ → H → H} {M : Set H}
    (hM : IsExponentiallyAttractingSet S M) :
    M.Nonempty := by
  rcases hM with ⟨_, -, hattr⟩
  obtain ⟨x₀⟩ := ‹Nonempty H›
  exact (hattr {x₀} isBounded_singleton).nonempty_of_nonempty (singleton_nonempty x₀)

/-- Enlarging an exponentially attracting set preserves
`Dynamics.Semigroup.IsExponentiallyAttractingSet`. -/
lemma IsExponentiallyAttractingSet.mono {S : ℝ → H → H} {M₁ M₂ : Set H}
    (hM₁ : IsExponentiallyAttractingSet S M₁) (hsub : M₁ ⊆ M₂) :
    IsExponentiallyAttractingSet S M₂ :=
  let ⟨ω, hω, hattr⟩ := hM₁
  ⟨ω, hω, fun B hB ↦ (hattr B hB).mono_left hsub⟩

/-- A subset $M \subseteq H$ is an exponentially attracting set for $S$ if and only if its closure
$\overline{M}$ is an exponentially attracting set for $S$. -/
@[grind =]
lemma isExponentiallyAttractingSet_closure {S : ℝ → H → H} {M : Set H} :
    IsExponentiallyAttractingSet S (closure M) ↔ IsExponentiallyAttractingSet S M := by
  simp only [isExponentiallyAttractingSet_iff, exponentiallyAttractsAtRate_closure_right]

/-- If $M \subseteq H$ uniformly attracts every bounded subset of $H$, then for every
$\varepsilon > 0$ the closed neighborhood
$\{x \in H : \mathrm{infEDist}(x, M) \le \mathrm{ofReal}(\varepsilon)\}$ is an absorbing set for
$S$. -/
theorem isAbsorbingSet_infEDist_le_of_forall_uniformlyAttracts {S : ℝ → H → H} {M : Set H}
    (hattr : ∀ B : Set H, IsBounded B → UniformlyAttracts S M B) {ε : ℝ} (hε : 0 < ε) :
    IsAbsorbingSet S {x : H | Metric.infEDist x M ≤ ENNReal.ofReal ε} := by
  rw [isAbsorbingSet_iff]
  intro B hB
  have hlim := uniformlyAttracts_iff.mp (hattr B hB)
  have hev := (ENNReal.tendsto_nhds_zero.mp hlim) (ENNReal.ofReal (ε / 2))
    (ENNReal.ofReal_pos.mpr (half_pos hε))
  rcases eventually_atTop.mp ((eventually_ge_atTop (0 : ℝ)).and hev) with ⟨T, hT⟩
  refine ⟨T, (hT T le_rfl).1, fun t ht ↦ ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hmem : S t x ∈ S t '' B := ⟨x, hx, rfl⟩
  exact (Metric.infEDist_le_hausdorffESemidist hmem).trans
    ((hT t ht).2.trans (ENNReal.ofReal_le_ofReal (half_lt_self hε).le))

/-- Every dynamical family $S : \mathbb{R} \to H \to H$ admitting a nonempty bounded exponentially
attracting set is ultimately dissipative
(`PaperLib.Dynamics.Semigroup.IsUltimatelyDissipative`). -/
theorem IsExponentiallyAttractingSet.isUltimatelyDissipative {S : ℝ → H → H} {M : Set H}
    (hM : IsExponentiallyAttractingSet S M) (hM_bdd : IsBounded M) (hM_ne : M.Nonempty) :
    IsUltimatelyDissipative S :=
  isUltimatelyDissipative_iff.mpr ⟨{x : H | Metric.infEDist x M ≤ ENNReal.ofReal 1},
    isBounded_of_infEDist_le_ofReal hM_bdd hM_ne 1,
    isAbsorbingSet_infEDist_le_of_forall_uniformlyAttracts
      (fun _ hB ↦ hM.uniformlyAttracts hB) zero_lt_one⟩

/-- **Rate uniformization for exponential attraction**: if $S_{t + s}(B) \subseteq S_t(S_s(B))$ for
every bounded set $B \subseteq H$ and all $t, s \ge 0$, $M \subseteq H$ is nonempty and bounded, and
every bounded set $B \subseteq H$ is exponentially attracted to $M$ at some (possibly $B$-dependent)
rate $\omega_B > 0$, then $M$ is an exponentially attracting set for $S$ with a single uniform rate
$\omega > 0$ independent of $B$. -/
theorem isExponentiallyAttractingSet_of_forall_isBounded_exists_rate {S : ℝ → H → H} {M : Set H}
    (hS_sub : ∀ {B : Set H}, IsBounded B →
      ∀ ⦃t s : ℝ⦄, 0 ≤ t → 0 ≤ s → S (t + s) '' B ⊆ S t '' (S s '' B))
    (hM_bdd : IsBounded M) (hM_ne : M.Nonempty)
    (hattr : ∀ B : Set H, IsBounded B → ∃ ω > 0, ExponentiallyAttractsAtRate S M B ω) :
    IsExponentiallyAttractingSet S M := by
  let B₀ : Set H := {x : H | Metric.infEDist x M ≤ ENNReal.ofReal 1}
  rcases hattr B₀ (isBounded_of_infEDist_le_ofReal hM_bdd hM_ne 1) with
    ⟨ω₀, hω₀, C₀, hC₀, hB₀_attr⟩
  refine ⟨ω₀, hω₀, fun B hB ↦ ?_⟩
  rcases hattr B hB with ⟨ωB, hωB, CB, hCB, hB_attr⟩
  let tB : ℝ := max 0 (Real.log (CB + 1) / ωB)
  have htB : 0 ≤ tB := le_max_left 0 _
  have hCB_pos : 0 < CB + 1 := by linarith
  have hexp_le : CB * Real.exp (-ωB * tB) ≤ 1 := by
    have hlog : Real.log (CB + 1) ≤ ωB * tB := by
      linarith [(div_le_iff₀ hωB).mp (le_max_right 0 (Real.log (CB + 1) / ωB)), mul_comm tB ωB]
    have h1 : CB + 1 ≤ Real.exp (ωB * tB) :=
      (Real.exp_log hCB_pos).symm.trans_le (Real.exp_le_exp.mpr hlog)
    rw [neg_mul, Real.exp_neg]
    exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
  have hStB_sub : S tB '' B ⊆ B₀ := fun y hy ↦
    (Metric.infEDist_le_hausdorffESemidist hy).trans
      ((hB_attr htB).trans (ENNReal.ofReal_le_ofReal hexp_le))
  refine ⟨max C₀ CB * Real.exp (ω₀ * tB),
    mul_nonneg (hC₀.trans (le_max_left C₀ CB)) (Real.exp_pos _).le, fun t ht ↦ ?_⟩
  rcases le_or_gt tB t with ht_ge | ht_lt
  · have hsub : S t '' B ⊆ S (t - tB) '' B₀ := by
      have h1 : S (t - tB + tB) '' B ⊆ S (t - tB) '' B₀ :=
        (hS_sub hB (sub_nonneg.mpr ht_ge) htB).trans (image_mono hStB_sub)
      rwa [sub_add_cancel] at h1
    exact (Metric.hausdorffESemidist_mono_left hsub).trans
      ((hB₀_attr (sub_nonneg.mpr ht_ge)).trans
        (ENNReal.ofReal_le_ofReal (mul_exp_sub_le_max_mul_exp C₀ CB ω₀ tB t)))
  · have hCB_le : CB * Real.exp (-ωB * t) ≤ CB :=
      mul_le_of_le_one_right hCB (Real.exp_le_one_iff.mpr (by nlinarith))
    exact (hB_attr ht).trans (ENNReal.ofReal_le_ofReal
      (hCB_le.trans (le_max_mul_exp_of_le hC₀ hω₀.le ht_lt.le)))

/-- **Absorbing-set extension at the exact rate $\omega$**: if $S$ satisfies the additive semigroup
law for $t, s \ge 0$, $B_0 \subseteq H$ is an absorbing set exponentially attracted to a nonempty
set $M \subseteq H$ at rate $\omega \ge 0$, and finite-time trajectories
$\bigcup_{t \in [0, T]} S_t(B)$ of bounded sets are bounded for every $T \ge 0$, then every bounded
subset $B \subseteq H$ is exponentially attracted to $M$ at the same rate $\omega$. -/
theorem exponentiallyAttractsAtRate_of_isAbsorbingSet {S : ℝ → H → H} {B₀ M : Set H} {ω : ℝ}
    (hS_add : ∀ ⦃t s : ℝ⦄, 0 ≤ t → 0 ≤ s → ∀ x : H, S (t + s) x = S t (S s x))
    (habs : IsAbsorbingSet S B₀) (hB₀_attr : ExponentiallyAttractsAtRate S M B₀ ω)
    (hM_ne : M.Nonempty) (hω : 0 ≤ ω)
    (hfin_bdd : ∀ ⦃B : Set H⦄, IsBounded B → ∀ ⦃T : ℝ⦄, 0 ≤ T →
      IsBounded (⋃ t ∈ Icc (0 : ℝ) T, S t '' B))
    {B : Set H} (hB : IsBounded B) :
    ExponentiallyAttractsAtRate S M B ω := by
  rcases (isAbsorbingSet_iff.mp habs) B hB with ⟨t₀, ht₀, hSt₀⟩
  rcases hB₀_attr with ⟨C₀, hC₀, hB₀_le⟩
  rcases hM_ne with ⟨m₀, hm₀⟩
  let U := ⋃ t ∈ Icc (0 : ℝ) t₀, S t '' B
  have hU_bdd : IsBounded (insert m₀ U) := (hfin_bdd hB ht₀).insert m₀
  let D : ℝ := Metric.diam (insert m₀ U)
  refine ⟨max C₀ D * Real.exp (ω * t₀),
    mul_nonneg (hC₀.trans (le_max_left C₀ D)) (Real.exp_pos _).le, fun t ht ↦ ?_⟩
  rcases le_or_gt t₀ t with ht_ge | ht_lt
  · have hsub : S t '' B ⊆ S (t - t₀) '' B₀ := by
      have h1 : S (t - t₀ + t₀) '' B ⊆ S (t - t₀) '' B₀ :=
        (Metric.semigroup_image_add_subset hS_add B (sub_nonneg.mpr ht_ge) ht₀).trans
          (image_mono (hSt₀ le_rfl))
      rwa [sub_add_cancel] at h1
    exact (Metric.hausdorffESemidist_mono_left hsub).trans
      ((hB₀_le (sub_nonneg.mpr ht_ge)).trans
        (ENNReal.ofReal_le_ofReal (mul_exp_sub_le_max_mul_exp C₀ D ω t₀ t)))
  · refine Metric.hausdorffESemidist_le_iff.mpr fun y hy ↦ ?_
    have hyU : y ∈ insert m₀ U := mem_insert_of_mem _ (mem_iUnion₂.mpr ⟨t, ⟨ht, ht_lt.le⟩, hy⟩)
    have hdist : dist y m₀ ≤ D := Metric.dist_le_diam_of_mem hU_bdd hyU (mem_insert m₀ U)
    exact (Metric.infEDist_le_edist_of_mem hm₀).trans ((edist_dist y m₀).trans_le
      (ENNReal.ofReal_le_ofReal (hdist.trans (le_max_mul_exp_of_le hC₀ hω ht_lt.le))))

/-- **Absorbing-set extension of exponential attraction**: if $S$ satisfies the additive semigroup
law for $t, s \ge 0$, $B_0 \subseteq H$ is an absorbing set exponentially attracted to a nonempty
set $M \subseteq H$ at rate $\omega > 0$, and finite-time trajectories
$\bigcup_{t \in [0, T]} S_t(B)$ of bounded sets are bounded for every $T \ge 0$, then $M$ is an
exponentially attracting set (`Dynamics.Semigroup.IsExponentiallyAttractingSet`). -/
theorem isExponentiallyAttractingSet_of_isAbsorbingSet {S : ℝ → H → H} {B₀ M : Set H} {ω : ℝ}
    (hS_add : ∀ ⦃t s : ℝ⦄, 0 ≤ t → 0 ≤ s → ∀ x : H, S (t + s) x = S t (S s x))
    (habs : IsAbsorbingSet S B₀) (hB₀_attr : ExponentiallyAttractsAtRate S M B₀ ω)
    (hM_ne : M.Nonempty) (hω : 0 < ω)
    (hfin_bdd : ∀ ⦃B : Set H⦄, IsBounded B → ∀ ⦃T : ℝ⦄, 0 ≤ T →
      IsBounded (⋃ t ∈ Icc (0 : ℝ) T, S t '' B)) :
    IsExponentiallyAttractingSet S M :=
  ⟨ω, hω, fun _ hB ↦
    exponentiallyAttractsAtRate_of_isAbsorbingSet hS_add habs hB₀_attr hM_ne hω.le hfin_bdd hB⟩

/-- Pre-entering Hausdorff semidistance bound on $[0, T]$ from forward invariance of a nonempty
bounded set $M \subseteq H$ and spatial $(L, \kappa)$-Hölder continuity ($L, \kappa \ge 0$) between
a bounded set $B \subseteq H$ and $M$. -/
lemma hausdorffESemidist_le_of_isForwardInvariant_of_holderOn {S : ℝ → H → H} {M B : Set H}
    (hM_ne : M.Nonempty) (hM_bdd : IsBounded M) (hM_inv : IsForwardInvariant S M)
    (hB_bdd : IsBounded B) {L κ T : ℝ} (hL : 0 ≤ L) (hκ : 0 ≤ κ)
    (h_holder : ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ T → ∀ x ∈ B, ∀ y ∈ M,
      dist (S t x) (S t y) ≤ L * dist x y ^ κ)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    Metric.hausdorffESemidist (S t '' B) M ≤
      ENNReal.ofReal (L * Metric.diam (B ∪ M) ^ κ) := by
  rcases hM_ne with ⟨m₀, hm₀⟩
  have hBM_bdd : IsBounded (B ∪ M) := hB_bdd.union hM_bdd
  refine Metric.hausdorffESemidist_le_iff.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  have hd_le : dist x m₀ ≤ Metric.diam (B ∪ M) :=
    Metric.dist_le_diam_of_mem hBM_bdd (mem_union_left M hx) (mem_union_right B hm₀)
  have hSt_le : dist (S t x) (S t m₀) ≤ L * Metric.diam (B ∪ M) ^ κ :=
    (h_holder ht0 htT x hx m₀ hm₀).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hd_le hκ) hL)
  exact (Metric.infEDist_le_edist_of_mem (IsForwardInvariant.mem_of_mem hM_inv ht0 hm₀)).trans
    ((edist_dist (S t x) (S t m₀)).trans_le (ENNReal.ofReal_le_ofReal hSt_le))

/-- **Local-Hölder transitivity of exponential attraction with uniform rate**: if $S$ satisfies the
additive semigroup law for $t, s \ge 0$, $M_1, M_2 \subseteq H$ are nonempty and bounded, every
bounded set $B \subseteq H$ is exponentially attracted to $M_1$ at some (possibly $B$-dependent)
rate $\omega_1(B) > 0$, $M_1$ is exponentially attracted to $M_2$ at rate $\omega_2 > 0$, and $S$
satisfies an exponentially growing spatial $\kappa$-Hölder bound ($\kappa > 0$) between every
bounded set $U \subseteq H$ and $M_1$, then $M_2$ is an exponentially attracting set
(`Dynamics.Semigroup.IsExponentiallyAttractingSet`) with a single uniform rate $\omega > 0$. -/
theorem isExponentiallyAttractingSet_trans_of_local_holder {S : ℝ → H → H} {M₁ M₂ : Set H}
    (hS_add : ∀ ⦃t s : ℝ⦄, 0 ≤ t → 0 ≤ s → ∀ x : H, S (t + s) x = S t (S s x))
    (hM₁_bdd : IsBounded M₁) (hM₁_ne : M₁.Nonempty)
    (hM₂_bdd : IsBounded M₂) (hM₂_ne : M₂.Nonempty)
    (hattr₁ : ∀ B : Set H, IsBounded B → ∃ ω₁ > 0, ExponentiallyAttractsAtRate S M₁ B ω₁)
    {ω₂ : ℝ} (hω₂ : 0 < ω₂) (hattr₂ : ExponentiallyAttractsAtRate S M₂ M₁ ω₂)
    (hS_holder : ∀ U : Set H, IsBounded U → ∃ L₀ ≥ 0, ∃ K ≥ 0, ∃ κ : ℝ, 0 < κ ∧
      ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x ∈ U, ∀ y ∈ M₁,
        dist (S t x) (S t y) ≤ L₀ * Real.exp (K * t) * dist x y ^ κ) :
    IsExponentiallyAttractingSet S M₂ := by
  refine isExponentiallyAttractingSet_of_forall_isBounded_exists_rate
    (fun {_} _ ↦ Metric.semigroup_image_add_subset hS_add _) hM₂_bdd hM₂_ne fun B hB ↦ ?_
  rcases hattr₁ B hB with ⟨α, hα, hB_attr⟩
  have hU_bdd : IsBounded (⋃ t ≥ (0 : ℝ), S t '' B) :=
    hB_attr.isBounded_biUnion_orbit hM₁_bdd hM₁_ne hα.le
  rcases hS_holder (⋃ t ≥ (0 : ℝ), S t '' B) hU_bdd with ⟨L₀, hL₀, K, hK, κ, hκ, h_hold⟩
  rcases hB_attr with ⟨C₁, hC₁, h_le₁⟩
  rcases hattr₂ with ⟨C₂, hC₂, h_le₂⟩
  refine ⟨κ * α * ω₂ / (K + κ * α + ω₂),
    Metric.holder_transitivity_rate_pos hK hκ hα hω₂,
    L₀ * C₁ ^ κ + C₂, add_nonneg (mul_nonneg hL₀ (Real.rpow_nonneg hC₁ κ)) hC₂, fun t ht ↦ ?_⟩
  exact Metric.hausdorffESemidist_exp_attraction_trans_of_holderOn_zero
    (Metric.semigroup_image_add_subset hS_add B) hL₀ hK hκ hC₁ hC₂ hα hω₂ h_hold
    (fun s hs y hy ↦ mem_iUnion₂.mpr ⟨s, hs, hy⟩) Subset.rfl h_le₁ h_le₂ ht

end ExponentialAttractionPseudoMetric

/-! ### Monotone norm-radius characterizations on seminormed additive commutative groups -/

section ExponentialAttractionNormed

open Set Bornology

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Every bounded subset $B \subseteq E$ of a seminormed additive commutative group is contained in
the closed ball $\overline{B}_E(0, \max(\sup_{b \in B} \|b\|, 0))$ (with
$\sup_{b \in \emptyset} \|b\| = 0$). -/
lemma subset_closedBall_sSup_norm {B : Set E} (hB : IsBounded B) :
    B ⊆ Metric.closedBall 0 (max (sSup (norm '' B)) 0) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  rcases isBounded_iff_forall_norm_le.mp hB with ⟨C, hC⟩
  have hbdd : BddAbove (norm '' B) := ⟨C, by rintro _ ⟨y, hy, rfl⟩; exact hC y hy⟩
  exact (le_csSup hbdd ⟨x, hx, rfl⟩).trans (le_max_left _ _)

/-- **Monotone positive norm-radius characterization** on a seminormed additive commutative group
$E$: a nonempty bounded set $M \subseteq E$ is an exponentially attracting set for $S$ if and only
if there exist $\omega > 0$ and a monotone positive function $Q : \mathbb{R} \to \mathbb{R}$ such
that for every bounded set $B \subseteq E$ and $t \ge 0$, $S_t(B)$ is bounded and
$d_H(S_t(B), M) \le Q(\sup_{b \in B} \|b\|) e^{-\omega t}$ (where $\sup_{b \in B} \|b\|$ is bounded
above on bounded $B$ and equals $0$ on $B = \emptyset$). -/
theorem isExponentiallyAttractingSet_iff_monotone_radius {S : ℝ → E → E} {M : Set E}
    (hM_bdd : IsBounded M) (hM_ne : M.Nonempty) :
    IsExponentiallyAttractingSet S M ↔
      ∃ ω > 0, ∃ Q : ℝ → ℝ, Monotone Q ∧ (∀ r, 0 < Q r) ∧
        ∀ B : Set E, IsBounded B → ∀ ⦃t : ℝ⦄, 0 ≤ t →
          IsBounded (S t '' B) ∧
            Metric.hausdorffSemidist (S t '' B) M ≤
              Q (sSup (norm '' B)) * Real.exp (-ω * t) := by
  constructor
  · rintro ⟨ω, hω, hattr⟩
    have hball : ∀ n : ℕ, ∃ c ≥ 0, ∀ ⦃t : ℝ⦄, 0 ≤ t →
        IsBounded (S t '' Metric.closedBall 0 (n : ℝ)) ∧
          Metric.hausdorffSemidist (S t '' Metric.closedBall 0 (n : ℝ)) M ≤
            c * Real.exp (-ω * t) :=
      fun n ↦ (exponentiallyAttractsAtRate_iff_hausdorffSemidist hM_bdd hM_ne).mp
        (hattr _ Metric.isBounded_closedBall)
    choose c hc_nonneg hc_le using hball
    let Q : ℝ → ℝ := fun r ↦ 1 + ∑ k ∈ Finset.range (⌊max r 0⌋₊ + 2), c k
    have hQ_mono : Monotone Q := fun r₁ r₂ hr ↦ by
      dsimp [Q]
      have hsub : Finset.range (⌊max r₁ 0⌋₊ + 2) ⊆ Finset.range (⌊max r₂ 0⌋₊ + 2) :=
        Finset.range_mono (Nat.add_le_add_right (Nat.floor_mono (max_le_max_right 0 hr)) 2)
      linarith [Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hc_nonneg k]
    have hQ_pos : ∀ r, 0 < Q r := fun r ↦ by
      dsimp [Q]
      linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range (⌊max r 0⌋₊ + 2)) ↦ hc_nonneg k]
    refine ⟨ω, hω, Q, hQ_mono, hQ_pos, fun B hB t ht ↦ ?_⟩
    let r : ℝ := sSup (norm '' B)
    let N : ℕ := ⌊max r 0⌋₊ + 1
    have hB_sub : B ⊆ Metric.closedBall 0 (N : ℝ) :=
      (subset_closedBall_sSup_norm hB).trans
        (Metric.closedBall_subset_closedBall
          (by dsimp [N, r]; exact_mod_cast (Nat.lt_floor_add_one (max r 0)).le))
    have hcN_le : c N ≤ Q r := by
      dsimp [Q, r]
      have hmem : N ∈ Finset.range (⌊max r 0⌋₊ + 2) := Finset.mem_range.mpr (by dsimp [N]; omega)
      linarith [Finset.single_le_sum (fun k _ ↦ hc_nonneg k) hmem]
    refine ⟨(hc_le N ht).1.subset (image_mono hB_sub), ?_⟩
    exact (Metric.hausdorffSemidist_mono_left (image_mono hB_sub) (hc_le N ht).1).trans
      ((hc_le N ht).2.trans (mul_le_mul_of_nonneg_right hcN_le (Real.exp_pos _).le))
  · rintro ⟨ω, hω, Q, -, hQ_pos, h_le⟩
    exact ⟨ω, hω, fun B hB ↦
      (exponentiallyAttractsAtRate_iff_hausdorffSemidist hM_bdd hM_ne).mpr
        ⟨Q (sSup (norm '' B)), (hQ_pos _).le, fun _ ht ↦ h_le B hB ht⟩⟩

/-- Closed-ball characterization of `Dynamics.Semigroup.IsExponentiallyAttractingSet` on a
seminormed additive commutative group $E$ via a monotone positive function
$Q : \mathbb{R} \to \mathbb{R}$ controlling $S_t(\overline{B}_E(0, r))$ for all $r \ge 0$. -/
theorem isExponentiallyAttractingSet_iff_closedBall {S : ℝ → E → E} {M : Set E}
    (hM_bdd : IsBounded M) (hM_ne : M.Nonempty) :
    IsExponentiallyAttractingSet S M ↔
      ∃ ω > 0, ∃ Q : ℝ → ℝ, Monotone Q ∧ (∀ r, 0 < Q r) ∧
        ∀ r : ℝ, 0 ≤ r → ∀ ⦃t : ℝ⦄, 0 ≤ t →
          IsBounded (S t '' Metric.closedBall 0 r) ∧
            Metric.hausdorffSemidist (S t '' Metric.closedBall 0 r) M ≤
              Q r * Real.exp (-ω * t) := by
  constructor
  · intro hM
    rcases (isExponentiallyAttractingSet_iff_monotone_radius hM_bdd hM_ne).mp hM with
      ⟨ω, hω, Q, hQ_mono, hQ_pos, h_le⟩
    refine ⟨ω, hω, Q, hQ_mono, hQ_pos, fun r hr t ht ↦ ?_⟩
    have hsup_le : sSup (norm '' Metric.closedBall (0 : E) r) ≤ r := by
      rcases (norm '' Metric.closedBall (0 : E) r).eq_empty_or_nonempty with hemp | hne
      · rw [hemp, Real.sSup_empty]
        exact hr
      · exact csSup_le hne (by rintro _ ⟨x, hx, rfl⟩; simpa using hx)
    exact ⟨(h_le _ Metric.isBounded_closedBall ht).1,
      (h_le _ Metric.isBounded_closedBall ht).2.trans
        (mul_le_mul_of_nonneg_right (hQ_mono hsup_le) (Real.exp_pos _).le)⟩
  · rintro ⟨ω, hω, Q, -, hQ_pos, h_le⟩
    refine ⟨ω, hω, fun B hB ↦ ?_⟩
    rcases hB.subset_closedBall 0 with ⟨R, hR⟩
    let r := max R 0
    exact ((exponentiallyAttractsAtRate_iff_hausdorffSemidist hM_bdd hM_ne).mpr
      ⟨Q r, (hQ_pos r).le, fun _ ht ↦ h_le r (le_max_right R 0) ht⟩).mono_right
        (hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0)))

/-- **Radius-dependent to uniform rate upgrade on closed balls**: on a seminormed additive
commutative group $E$, if $S$ satisfies the additive semigroup law for $t, s \ge 0$,
$M \subseteq E$ is nonempty and bounded, and every closed ball $\overline{B}_E(0, r)$ ($r \ge 0$) is
exponentially attracted to $M$ at some (possibly $r$-dependent) rate $\omega_r > 0$, then $M$ is an
exponentially attracting set for $S$ with a single uniform rate $\omega > 0$ independent of $r$. -/
theorem isExponentiallyAttractingSet_of_forall_closedBall_exists_rate {S : ℝ → E → E} {M : Set E}
    (hS_add : ∀ ⦃t s : ℝ⦄, 0 ≤ t → 0 ≤ s → ∀ x : E, S (t + s) x = S t (S s x))
    (hM_bdd : IsBounded M) (hM_ne : M.Nonempty)
    (hattr : ∀ r : ℝ, 0 ≤ r →
      ∃ ω > 0, ExponentiallyAttractsAtRate S M (Metric.closedBall 0 r) ω) :
    IsExponentiallyAttractingSet S M := by
  refine isExponentiallyAttractingSet_of_forall_isBounded_exists_rate
    (fun {_} _ ↦ Metric.semigroup_image_add_subset hS_add _) hM_bdd hM_ne fun B hB ↦ ?_
  rcases hB.subset_closedBall 0 with ⟨R, hR⟩
  rcases hattr (max R 0) (le_max_right R 0) with ⟨ω, hω, h_ball⟩
  exact ⟨ω, hω, h_ball.mono_right
    (hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0)))⟩

end ExponentialAttractionNormed

/-! ### Concrete positive and `[Nontrivial]` negative witnesses on real normed spaces -/

section ExponentialAttractionWitnesses

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive witness for `Dynamics.Semigroup.ExponentiallyAttractsAtRate`: on any real normed space
$E$, for every $\gamma \in \mathbb{R}$ and $R \ge 0$, $\{0\}$ exponentially attracts
$\overline{B}_E(0, R)$ under `PaperLib.Dynamics.Semigroup.expContractionFlow` $\gamma$ at rate
$\gamma$. -/
theorem exponentiallyAttractsAtRate_singleton_zero_expContractionFlow_closedBall (γ : ℝ) {R : ℝ}
    (hR : 0 ≤ R) :
    ExponentiallyAttractsAtRate (expContractionFlow (E := E) γ) {0}
      (Metric.closedBall 0 R) γ := by
  refine ⟨R, hR, fun t _ ↦ Metric.hausdorffESemidist_le_iff.mpr ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine (Metric.infEDist_le_edist_of_mem (mem_singleton 0)).trans ?_
  rw [edist_dist, dist_zero_right, norm_expContractionFlow, mul_comm]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hx) (Real.exp_pos _).le)

/-- Positive witness for `Dynamics.Semigroup.IsExponentiallyAttractingSet`: on any real normed space
$E$ and for every $\gamma > 0$, $\{0\}$ is an exponentially attracting set for
`PaperLib.Dynamics.Semigroup.expContractionFlow` $\gamma$. -/
theorem isExponentiallyAttractingSet_singleton_zero_expContractionFlow {γ : ℝ} (hγ : 0 < γ) :
    IsExponentiallyAttractingSet (expContractionFlow (E := E) γ) {0} := by
  refine ⟨γ, hγ, fun B hB ↦ ?_⟩
  rcases hB.subset_closedBall 0 with ⟨R, hR⟩
  exact (exponentiallyAttractsAtRate_singleton_zero_expContractionFlow_closedBall γ
    (le_max_right R 0)).mono_right
    (hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0)))

/-- Negative witness on any nontrivial real normed space `[Nontrivial E]`: under the stationary flow
`PaperLib.Dynamics.Semigroup.expContractionFlow` $0$, $\{0\}$ does not exponentially attract
$\overline{B}_E(0, 1)$ at any positive rate $\omega > 0$. -/
theorem not_exponentiallyAttractsAtRate_singleton_zero_expContractionFlow_zero [Nontrivial E]
    {ω : ℝ} (hω : 0 < ω) :
    ¬ ExponentiallyAttractsAtRate (expContractionFlow (E := E) 0) {0}
      (Metric.closedBall 0 1) ω := by
  rintro ⟨C, hC, hattr⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let x₁ : E := ‖v‖⁻¹ • v
  have hx₁_norm : ‖x₁‖ = 1 := by
    dsimp [x₁]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hx₁_mem : x₁ ∈ Metric.closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff, hx₁_norm]
  have hle : ∀ n : ℕ, (1 : ℝ) ≤ C * Real.exp (-ω * (n : ℝ)) := fun n ↦ by
    have hn := hattr (Nat.cast_nonneg n)
    have hx₁_img : x₁ ∈ expContractionFlow (E := E) 0 (n : ℝ) '' Metric.closedBall 0 1 :=
      ⟨x₁, hx₁_mem, by simp⟩
    have hinf := (Metric.infEDist_le_hausdorffESemidist hx₁_img).trans hn
    rw [Metric.infEDist_singleton, edist_dist, dist_zero_right, hx₁_norm] at hinf
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (Real.exp_pos _).le)).mp hinf
  have htend : Tendsto (fun n : ℕ ↦ C * Real.exp (-ω * (n : ℝ))) atTop (𝓝 0) :=
    (tendsto_const_mul_exp_neg_mul_atTop_nhds_zero hω C).comp tendsto_natCast_atTop_atTop
  linarith [ge_of_tendsto htend (Eventually.of_forall hle)]

/-- Negative witness on any nontrivial real normed space `[Nontrivial E]`: under the stationary flow
`PaperLib.Dynamics.Semigroup.expContractionFlow` $0$, $\{0\}$ is not an exponentially attracting
set. -/
theorem not_isExponentiallyAttractingSet_singleton_zero_expContractionFlow_zero [Nontrivial E] :
    ¬ IsExponentiallyAttractingSet (expContractionFlow (E := E) 0) {0} := by
  rintro ⟨ω, hω, hattr⟩
  exact not_exponentiallyAttractsAtRate_singleton_zero_expContractionFlow_zero hω
    (hattr _ Metric.isBounded_closedBall)

end ExponentialAttractionWitnesses

end Dynamics.Semigroup
