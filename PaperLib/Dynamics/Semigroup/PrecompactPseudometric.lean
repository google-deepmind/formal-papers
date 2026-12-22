module

public import PaperLib.Dynamics.Semigroup.EventualSemiflow
public import PaperLib.Dynamics.Semigroup.PsiCriterion

import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Sequentially Precompact Pseudometrics and Contractive-Plus-Precompact Smoothness

This module develops sequentially precompact pseudometrics on subsets
(`Dynamics.Semigroup.IsPrecompactPseudometricOn`), their algebraic closure properties, pullbacks
from totally bounded or relatively compact pseudometric images, vanishing iterated sequential lower
limits, and the Chueshov–Lasiecka contractive-plus-precompact criteria for asymptotic smoothness and
relative compact global attractors on eventual invariant cores:
1. Definition and projection API for sequentially precompact pseudometrics
   (`Dynamics.Semigroup.IsPrecompactPseudometricOn`), together with stability under subset
   restriction, map pullbacks, the zero functional, nonnegative scalar multiplication, addition,
   nonnegative linear combinations, finite sums over arbitrary `Finset`s and `Finset.range`, and
   Euclidean combinations $\sqrt{d_1^2 + d_2^2}$.
2. Vanishing iterated sequential lower limit
   (`Dynamics.Semigroup.IsPrecompactPseudometricOn.hasZeroIteratedLiminfOn`) and pullbacks
   $(z_1, z_2) \mapsto C \cdot d_Y(M z_1, M z_2)$ from totally bounded or relatively compact images
   in pseudometric spaces
   (`Dynamics.Semigroup.isPrecompactPseudometricOn_const_mul_dist_of_totallyBounded`,
   `Dynamics.Semigroup.isPrecompactPseudometricOn_const_mul_dist_of_isCompact_closure`).
3. Two-point iterate bounds (`Dynamics.Semigroup.dist_iterate_le_pow_add_sum_of_isSemiflowOn`),
   verification of the Khanmamedov–Chueshov–Lasiecka $\Psi$-criterion on the eventual invariant
   core (`Dynamics.Semigroup.satisfiesPsiCriterion_restrictSemigroup_of_precompactPseudometric`),
   asymptotic smoothness of the restricted core semigroup under linear or squared
   contractive-plus-precompact estimates, and existence and connectedness of $\omega(X)$ as the
   unique compact global attractor relative to $X$.
4. Infinite-dimensional witnesses and counterexamples on the Banach space
   $\ell^\infty(\mathbb{N}, \mathbb{R})$
   (`Dynamics.Semigroup.isPrecompactPseudometricOn_coord_zero_lInfty`,
   `Dynamics.Semigroup.not_isPrecompactPseudometricOn_dist_lInfty`).

## Main declarations

- `Dynamics.Semigroup.IsPrecompactPseudometricOn`,
  `Dynamics.Semigroup.isPrecompactPseudometricOn_sum`,
  `Dynamics.Semigroup.IsPrecompactPseudometricOn.sqrt_add_sq`,
  `Dynamics.Semigroup.IsPrecompactPseudometricOn.hasZeroIteratedLiminfOn`: sequentially precompact
  pseudometrics on subsets, finite-sum and Euclidean closure, and vanishing iterated lower limit.
- `Dynamics.Semigroup.isPrecompactPseudometricOn_const_mul_dist_of_totallyBounded`,
  `Dynamics.Semigroup.isPrecompactPseudometricOn_const_mul_dist_of_isCompact_closure`: pullbacks of
  pseudometric distances from totally bounded or relatively compact images.
- `Dynamics.Semigroup.dist_iterate_le_pow_add_sum_of_isSemiflowOn`,
  `Dynamics.Semigroup.satisfiesPsiCriterion_restrictSemigroup_of_precompactPseudometric`,
  `Dynamics.Semigroup.isAsymptoticallySmooth_restrictSemigroup_of_precompactPseudometric`,
  `Dynamics.Semigroup.isAsymptoticallySmooth_restrictSemigroup_of_sq_precompactPseudometric`,
  `Dynamics.Semigroup.isCompactGlobalAttractorOn_omegaLimit_of_precompactPseudometric`,
  `Dynamics.Semigroup.isCompactGlobalAttractorOn_omegaLimit_of_sq_precompactPseudometric`,
  `Dynamics.Semigroup.isConnected_omegaLimit_of_precompactPseudometric`: iterate bounds,
  $\Psi$-criterion, asymptotic smoothness on the eventual core, and relative compact global
  attractor existence and connectedness under contractive-plus-precompact estimates.
- `Dynamics.Semigroup.isPrecompactPseudometricOn_coord_zero_lInfty`,
  `Dynamics.Semigroup.not_isPrecompactPseudometricOn_dist_lInfty`: infinite-dimensional
  $\ell^\infty(\mathbb{N}, \mathbb{R})$ witnesses and counterexamples.

## References

* Radoslaw Czaja, Stefanie Sonner, *A panoramic view of exponential attractors*,
  arXiv:2506.10388 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics.Semigroup

open PaperLib.Dynamics.Semigroup

/-! ### Sequentially precompact pseudometrics and algebraic closure -/

section PrecompactPseudometricBase

open Set

variable {E : Type*}

/-- A two-point functional $d_0 : E \to E \to \mathbb{R}$ is a sequentially precompact pseudometric
on $X \subseteq E$ if on $X$ it vanishes on the diagonal, is nonnegative, symmetric, and satisfies
the triangle inequality, and every sequence in $X$ admits a $d_0$-Cauchy subsequence. -/
def IsPrecompactPseudometricOn (d₀ : E → E → ℝ) (X : Set E) : Prop :=
  (∀ x ∈ X, d₀ x x = 0) ∧ (∀ x ∈ X, ∀ y ∈ X, 0 ≤ d₀ x y) ∧
    (∀ x ∈ X, ∀ y ∈ X, d₀ x y = d₀ y x) ∧ (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, d₀ x z ≤ d₀ x y + d₀ y z) ∧
    ∀ u : ℕ → E, (∀ n, u n ∈ X) → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ k ≥ N, d₀ (u (φ m)) (u (φ k)) < ε

/-- Function-level definitional equality for `Dynamics.Semigroup.IsPrecompactPseudometricOn`. -/
lemma isPrecompactPseudometricOn_def :
    IsPrecompactPseudometricOn (E := E) = fun d₀ X ↦
      (∀ x ∈ X, d₀ x x = 0) ∧ (∀ x ∈ X, ∀ y ∈ X, 0 ≤ d₀ x y) ∧
        (∀ x ∈ X, ∀ y ∈ X, d₀ x y = d₀ y x) ∧
        (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, d₀ x z ≤ d₀ x y + d₀ y z) ∧
        ∀ u : ℕ → E, (∀ n, u n ∈ X) → ∃ φ : ℕ → ℕ, StrictMono φ ∧
          ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ k ≥ N, d₀ (u (φ m)) (u (φ k)) < ε :=
  rfl

/-- Unfolding characterization of `Dynamics.Semigroup.IsPrecompactPseudometricOn`. -/
@[simp, grind =]
lemma isPrecompactPseudometricOn_iff {d₀ : E → E → ℝ} {X : Set E} :
    IsPrecompactPseudometricOn d₀ X ↔ (∀ x ∈ X, d₀ x x = 0) ∧ (∀ x ∈ X, ∀ y ∈ X, 0 ≤ d₀ x y) ∧
      (∀ x ∈ X, ∀ y ∈ X, d₀ x y = d₀ y x) ∧
      (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, d₀ x z ≤ d₀ x y + d₀ y z) ∧
      ∀ u : ℕ → E, (∀ n, u n ∈ X) → ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ k ≥ N, d₀ (u (φ m)) (u (φ k)) < ε :=
  Iff.rfl

/-- A sequentially precompact pseudometric $d_0$ on $X$ vanishes on the diagonal of $X$. -/
lemma IsPrecompactPseudometricOn.self_eq_zero {d₀ : E → E → ℝ} {X : Set E}
    (h : IsPrecompactPseudometricOn d₀ X) {x : E} (hx : x ∈ X) : d₀ x x = 0 :=
  h.1 x hx

/-- A sequentially precompact pseudometric $d_0$ on $X$ is nonnegative on $X \times X$. -/
lemma IsPrecompactPseudometricOn.nonneg {d₀ : E → E → ℝ} {X : Set E}
    (h : IsPrecompactPseudometricOn d₀ X) {x y : E} (hx : x ∈ X) (hy : y ∈ X) : 0 ≤ d₀ x y :=
  h.2.1 x hx y hy

/-- A sequentially precompact pseudometric $d_0$ on $X$ is symmetric on $X \times X$. -/
lemma IsPrecompactPseudometricOn.symm {d₀ : E → E → ℝ} {X : Set E}
    (h : IsPrecompactPseudometricOn d₀ X) {x y : E} (hx : x ∈ X) (hy : y ∈ X) :
    d₀ x y = d₀ y x :=
  h.2.2.1 x hx y hy

/-- A sequentially precompact pseudometric $d_0$ on $X$ satisfies the triangle inequality on $X$. -/
lemma IsPrecompactPseudometricOn.triangle {d₀ : E → E → ℝ} {X : Set E}
    (h : IsPrecompactPseudometricOn d₀ X) {x y z : E} (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) :
    d₀ x z ≤ d₀ x y + d₀ y z :=
  h.2.2.2.1 x hx y hy z hz

/-- Every sequence in $X$ admits a strictly increasing $d_0$-Cauchy subsequence when $d_0$ is a
sequentially precompact pseudometric on $X$. -/
lemma IsPrecompactPseudometricOn.exists_subseq_cauchy {d₀ : E → E → ℝ} {X : Set E}
    (h : IsPrecompactPseudometricOn d₀ X) (u : ℕ → E) (hu : ∀ n, u n ∈ X) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ k ≥ N, d₀ (u (φ m)) (u (φ k)) < ε :=
  h.2.2.2.2 u hu

/-- If $d_0$ is a sequentially precompact pseudometric on $X$ and $Y \subseteq X$, then $d_0$ is
sequentially precompact on $Y$. -/
lemma IsPrecompactPseudometricOn.mono {d₀ : E → E → ℝ} {X Y : Set E}
    (h : IsPrecompactPseudometricOn d₀ X) (hYX : Y ⊆ X) : IsPrecompactPseudometricOn d₀ Y :=
  ⟨fun _ hx ↦ h.self_eq_zero (hYX hx), fun _ hx _ hy ↦ h.nonneg (hYX hx) (hYX hy),
    fun _ hx _ hy ↦ h.symm (hYX hx) (hYX hy),
    fun _ hx _ hy _ hz ↦ h.triangle (hYX hx) (hYX hy) (hYX hz),
    fun u hu ↦ h.exists_subseq_cauchy u fun n ↦ hYX (hu n)⟩

/-- Pulling back a sequentially precompact pseudometric on $X$ along $f : E_1 \to E$ with
$f(Y) \subseteq X$ yields a sequentially precompact pseudometric on $Y$. -/
lemma IsPrecompactPseudometricOn.comp_mapsTo {E₁ : Type*} {d₀ : E → E → ℝ} {Y : Set E₁}
    {X : Set E} (h : IsPrecompactPseudometricOn d₀ X) {f : E₁ → E} (hf : MapsTo f Y X) :
    IsPrecompactPseudometricOn (fun z₁ z₂ ↦ d₀ (f z₁) (f z₂)) Y :=
  ⟨fun _ hx ↦ h.self_eq_zero (hf hx), fun _ hx _ hy ↦ h.nonneg (hf hx) (hf hy),
    fun _ hx _ hy ↦ h.symm (hf hx) (hf hy),
    fun _ hx _ hy _ hz ↦ h.triangle (hf hx) (hf hy) (hf hz),
    fun u hu ↦ h.exists_subseq_cauchy (fun n ↦ f (u n)) fun n ↦ hf (hu n)⟩

/-- The identically zero functional is a sequentially precompact pseudometric on any set $X$. -/
lemma isPrecompactPseudometricOn_const_zero (X : Set E) :
    IsPrecompactPseudometricOn (fun _ _ ↦ (0 : ℝ)) X :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ by simp,
    fun _ _ ↦ ⟨id, strictMono_id, fun _ hε ↦ ⟨0, fun _ _ _ _ ↦ hε⟩⟩⟩

/-- Scaling a sequentially precompact pseudometric on $X$ by $c \ge 0$ preserves
`Dynamics.Semigroup.IsPrecompactPseudometricOn`. -/
lemma IsPrecompactPseudometricOn.const_mul {d₀ : E → E → ℝ} {X : Set E}
    (h : IsPrecompactPseudometricOn d₀ X) {c : ℝ} (hc : 0 ≤ c) :
    IsPrecompactPseudometricOn (fun z₁ z₂ ↦ c * d₀ z₁ z₂) X := by
  refine ⟨fun _ hx ↦ by simp [h.self_eq_zero hx], fun _ hx _ hy ↦ mul_nonneg hc (h.nonneg hx hy),
    fun _ hx _ hy ↦ by simp [h.symm hx hy],
    fun _ hx _ hy _ hz ↦ by linarith [mul_le_mul_of_nonneg_left (h.triangle hx hy hz) hc],
    fun u hu ↦ ?_⟩
  rcases hc.eq_or_lt with rfl | hc_pos
  · exact ⟨id, strictMono_id, fun _ hε ↦ ⟨0, fun _ _ _ _ ↦ by simpa using hε⟩⟩
  · rcases h.exists_subseq_cauchy u hu with ⟨φ, hφ, h_cauchy⟩
    refine ⟨φ, hφ, fun ε hε ↦ ?_⟩
    rcases h_cauchy (ε / c) (div_pos hε hc_pos) with ⟨N, hN⟩
    exact ⟨N, fun m hm k hk ↦
      (mul_lt_mul_of_pos_left (hN m hm k hk) hc_pos).trans_eq (mul_div_cancel₀ ε hc_pos.ne')⟩

/-- The sum of two sequentially precompact pseudometrics on $X$ is a sequentially precompact
pseudometric on $X$. -/
lemma IsPrecompactPseudometricOn.add {d₁ d₂ : E → E → ℝ} {X : Set E}
    (hd₁ : IsPrecompactPseudometricOn d₁ X) (hd₂ : IsPrecompactPseudometricOn d₂ X) :
    IsPrecompactPseudometricOn (fun z₁ z₂ ↦ d₁ z₁ z₂ + d₂ z₁ z₂) X := by
  refine ⟨fun _ hx ↦ by simp [hd₁.self_eq_zero hx, hd₂.self_eq_zero hx],
    fun _ hx _ hy ↦ add_nonneg (hd₁.nonneg hx hy) (hd₂.nonneg hx hy),
    fun _ hx _ hy ↦ by simp [hd₁.symm hx hy, hd₂.symm hx hy],
    fun _ hx _ hy _ hz ↦ by linarith [hd₁.triangle hx hy hz, hd₂.triangle hx hy hz], fun u hu ↦ ?_⟩
  rcases hd₁.exists_subseq_cauchy u hu with ⟨φ₁, hφ₁, hc₁⟩
  rcases hd₂.exists_subseq_cauchy (fun n ↦ u (φ₁ n)) (fun n ↦ hu (φ₁ n)) with ⟨φ₂, hφ₂, hc₂⟩
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, fun ε hε ↦ ?_⟩
  rcases hc₁ (ε / 2) (half_pos hε) with ⟨N₁, hN₁⟩
  rcases hc₂ (ε / 2) (half_pos hε) with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun m hm k hk ↦ ?_⟩
  have h1 := hN₁ (φ₂ m) (((le_max_left N₁ N₂).trans hm).trans (hφ₂.id_le m))
    (φ₂ k) (((le_max_left N₁ N₂).trans hk).trans (hφ₂.id_le k))
  have h2 := hN₂ m ((le_max_right N₁ N₂).trans hm) k ((le_max_right N₁ N₂).trans hk)
  simp only [Function.comp_apply]
  linarith

/-- Any nonnegative linear combination $c_1 d_1 + c_2 d_2$ ($c_1, c_2 \ge 0$) of sequentially
precompact pseudometrics on $X$ is a sequentially precompact pseudometric on $X$. -/
lemma IsPrecompactPseudometricOn.linear_comb {d₁ d₂ : E → E → ℝ} {X : Set E}
    (hd₁ : IsPrecompactPseudometricOn d₁ X) (hd₂ : IsPrecompactPseudometricOn d₂ X)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    IsPrecompactPseudometricOn (fun z₁ z₂ ↦ c₁ * d₁ z₁ z₂ + c₂ * d₂ z₁ z₂) X :=
  (hd₁.const_mul hc₁).add (hd₂.const_mul hc₂)

/-- Any finite sum $\sum_{i \in s} d_i$ of sequentially precompact pseudometrics on $X$ over a
`Finset` $s$ is a sequentially precompact pseudometric on $X$. -/
lemma isPrecompactPseudometricOn_sum {ι : Type*} (s : Finset ι) {d : ι → E → E → ℝ} {X : Set E}
    (hd : ∀ i ∈ s, IsPrecompactPseudometricOn (d i) X) :
    IsPrecompactPseudometricOn (fun z₁ z₂ ↦ ∑ i ∈ s, d i z₁ z₂) X := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isPrecompactPseudometricOn_const_zero X
  | insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using
      (hd a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hd i (Finset.mem_insert_of_mem hi))

/-- Any finite sum $\sum_{j=0}^{k-1} d_j$ of sequentially precompact pseudometrics on $X$ is a
sequentially precompact pseudometric on $X$. -/
lemma isPrecompactPseudometricOn_sum_range {d : ℕ → E → E → ℝ} {X : Set E} (k : ℕ)
    (hd : ∀ j < k, IsPrecompactPseudometricOn (d j) X) :
    IsPrecompactPseudometricOn (fun z₁ z₂ ↦ ∑ j ∈ Finset.range k, d j z₁ z₂) X :=
  isPrecompactPseudometricOn_sum (Finset.range k) fun j hj ↦ hd j (Finset.mem_range.mp hj)

/-- The Euclidean combination $\sqrt{d_1(z_1, z_2)^2 + d_2(z_1, z_2)^2}$ of two sequentially
precompact pseudometrics on $X$ is a sequentially precompact pseudometric on $X$. -/
theorem IsPrecompactPseudometricOn.sqrt_add_sq {d₁ d₂ : E → E → ℝ} {X : Set E}
    (hd₁ : IsPrecompactPseudometricOn d₁ X) (hd₂ : IsPrecompactPseudometricOn d₂ X) :
    IsPrecompactPseudometricOn (fun z₁ z₂ ↦ Real.sqrt (d₁ z₁ z₂ ^ 2 + d₂ z₁ z₂ ^ 2)) X := by
  refine ⟨fun _ hx ↦ by simp [hd₁.self_eq_zero hx, hd₂.self_eq_zero hx],
    fun _ _ _ _ ↦ Real.sqrt_nonneg _, fun _ hx _ hy ↦ by simp [hd₁.symm hx hy, hd₂.symm hx hy],
    fun x hx y hy z hz ↦ ?_, fun u hu ↦ ?_⟩
  · have ha₁ := hd₁.nonneg hx hy
    have hb₁ := hd₁.nonneg hy hz
    have hc₁ := hd₁.nonneg hx hz
    have ha₂ := hd₂.nonneg hx hy
    have hb₂ := hd₂.nonneg hy hz
    have hc₂ := hd₂.nonneg hx hz
    have ht₁ := hd₁.triangle hx hy hz
    have ht₂ := hd₂.triangle hx hy hz
    let A := Real.sqrt (d₁ x y ^ 2 + d₂ x y ^ 2)
    let B := Real.sqrt (d₁ y z ^ 2 + d₂ y z ^ 2)
    refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
    have hA_sq : A ^ 2 = d₁ x y ^ 2 + d₂ x y ^ 2 := Real.sq_sqrt (by positivity)
    have hB_sq : B ^ 2 = d₁ y z ^ 2 + d₂ y z ^ 2 := Real.sq_sqrt (by positivity)
    have h_cs : d₁ x y * d₁ y z + d₂ x y * d₂ y z ≤ A * B := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (d₁ x y * d₂ y z - d₂ x y * d₁ y z)])
    nlinarith [mul_le_mul ht₁ ht₁ hc₁ (add_nonneg ha₁ hb₁),
      mul_le_mul ht₂ ht₂ hc₂ (add_nonneg ha₂ hb₂)]
  · rcases (hd₁.add hd₂).exists_subseq_cauchy u hu with ⟨φ, hφ, h_cauchy⟩
    refine ⟨φ, hφ, fun ε hε ↦ ?_⟩
    rcases h_cauchy ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    have h1 := hd₁.nonneg (hu (φ m)) (hu (φ k))
    have h2 := hd₂.nonneg (hu (φ m)) (hu (φ k))
    exact (Real.sqrt_le_iff.mpr ⟨add_nonneg h1 h2, by nlinarith⟩).trans_lt (hN m hm k hk)

/-- Every sequentially precompact pseudometric on $X$ has vanishing iterated lower limit on $X$. -/
theorem IsPrecompactPseudometricOn.hasZeroIteratedLiminfOn {d₀ : E → E → ℝ} {X : Set E}
    (hd₀ : IsPrecompactPseudometricOn d₀ X) : HasZeroIteratedLiminfOn X d₀ := by
  rw [hasZeroIteratedLiminfOn_iff]
  intro u hu
  rcases hd₀.exists_subseq_cauchy u hu with ⟨φ, hφ, h_cauchy⟩
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
  rw [zero_add]
  rcases h_cauchy (ε : ℝ) (NNReal.coe_pos.mpr hε) with ⟨N, hN⟩
  refine Filter.liminf_le_of_frequently_le' (Filter.frequently_atTop.mpr fun M ↦
    ⟨φ (max M N), (le_max_left M N).trans (hφ.id_le _),
      Filter.liminf_le_of_frequently_le' (Filter.frequently_atTop.mpr fun M' ↦
        ⟨φ (max M' N), (le_max_left M' N).trans (hφ.id_le _), ?_⟩)⟩)
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (hN _ (le_max_right M N) _ (le_max_right M' N)).le

end PrecompactPseudometricBase

/-! ### Pullbacks from totally bounded or relatively compact images -/

section PrecompactPseudometricPullback

open Set UniformSpace

variable {E Y : Type*} [PseudoMetricSpace Y]

/-- If $M : E \to Y$ maps $X$ into a totally bounded subset $M(X)$ of a pseudometric space $Y$ and
$C \ge 0$, then $(z_1, z_2) \mapsto C \cdot d_Y(M z_1, M z_2)$ is a sequentially precompact
pseudometric on $X$. -/
theorem isPrecompactPseudometricOn_const_mul_dist_of_totallyBounded {M : E → Y} {X : Set E}
    (hM : TotallyBounded (M '' X)) {C : ℝ} (hC : 0 ≤ C) :
    IsPrecompactPseudometricOn (fun z₁ z₂ ↦ C * dist (M z₁) (M z₂)) X := by
  refine IsPrecompactPseudometricOn.const_mul (d₀ := fun z₁ z₂ ↦ dist (M z₁) (M z₂))
    ⟨fun _ _ ↦ dist_self _, fun _ _ _ _ ↦ dist_nonneg, fun _ _ _ _ ↦ dist_comm _ _,
      fun _ _ _ _ _ _ ↦ dist_triangle _ _ _, fun u hu ↦ ?_⟩ hC
  let s_comp : Set (Completion Y) := ((↑) : Y → Completion Y) '' (M '' X)
  have h_comp : IsCompact (closure s_comp) := isCompact_iff_totallyBounded_isComplete.mpr
    ⟨(hM.image (Completion.uniformContinuous_coe Y)).closure, isClosed_closure.isComplete⟩
  rcases h_comp.isSeqCompact (fun n ↦ subset_closure ⟨M (u n), ⟨u n, hu n, rfl⟩, rfl⟩) with
    ⟨a, -, φ, hφ, h_lim⟩
  refine ⟨φ, hφ, fun ε hε ↦ ?_⟩
  rcases Metric.cauchySeq_iff.mp h_lim.cauchySeq ε hε with ⟨N, hN⟩
  refine ⟨N, fun m hm k hk ↦ ?_⟩
  have h := hN m hm k hk
  rwa [Function.comp_apply, Function.comp_apply, Completion.dist_eq] at h

/-- If $\overline{M(X)}$ is compact in a pseudometric space $Y$ and $C \ge 0$, then
$(z_1, z_2) \mapsto C \cdot d_Y(M z_1, M z_2)$ is a sequentially precompact pseudometric on $X$. -/
theorem isPrecompactPseudometricOn_const_mul_dist_of_isCompact_closure {M : E → Y} {X : Set E}
    (hM : IsCompact (closure (M '' X))) {C : ℝ} (hC : 0 ≤ C) :
    IsPrecompactPseudometricOn (fun z₁ z₂ ↦ C * dist (M z₁) (M z₂)) X :=
  isPrecompactPseudometricOn_const_mul_dist_of_totallyBounded
    (hM.totallyBounded.subset subset_closure) hC

end PrecompactPseudometricPullback

/-! ### Contractive-plus-precompact $\Psi$-criterion and asymptotic smoothness -/

section ContractivePrecompactSmoothness

open Set Filter Topology

variable {E : Type*} [PseudoMetricSpace E]

/-- Iterating a two-point estimate $d(S_T z_1, S_T z_2) \le \eta d(z_1, z_2) + d_T(z_1, z_2)$
along a forward-invariant semiflow subset $C \subseteq X$ bounds $d(S_{kT} z_1, S_{kT} z_2)$ by
$\eta^k d(z_1, z_2) + \sum_{j = 0}^{k - 1} \eta^{k - 1 - j} d_T(S_{jT} z_1, S_{jT} z_2)$. -/
lemma dist_iterate_le_pow_add_sum_of_isSemiflowOn {S : ℝ → E → E} {C X : Set E}
    (hS : IsSemiflowOn S C) (hC_inv : IsForwardInvariant S C) (hCX : C ⊆ X) {T η : ℝ}
    (hT : 0 ≤ T) (hη : 0 ≤ η) {d_T : E → E → ℝ}
    (h_est : ∀ z₁ ∈ X, ∀ z₂ ∈ X, dist (S T z₁) (S T z₂) ≤ η * dist z₁ z₂ + d_T z₁ z₂)
    {z₁ z₂ : E} (hz₁ : z₁ ∈ C) (hz₂ : z₂ ∈ C) (k : ℕ) :
    dist (S ((k : ℝ) * T) z₁) (S ((k : ℝ) * T) z₂) ≤
      η ^ k * dist z₁ z₂ + ∑ j ∈ Finset.range k,
        η ^ (k - 1 - j) * d_T (S ((j : ℝ) * T) z₁) (S ((j : ℝ) * T) z₂) := by
  induction k with
  | zero => simp [hS.map_zero hz₁, hS.map_zero hz₂]
  | succ k h_ih =>
    have hkT : 0 ≤ (k : ℝ) * T := mul_nonneg (Nat.cast_nonneg k) hT
    have hk_cast : ((k + 1 : ℕ) : ℝ) * T = T + (k : ℝ) * T := by push_cast; ring
    rw [hk_cast, hS.map_add hT hkT hz₁, hS.map_add hT hkT hz₂]
    have h1 := h_est _ (hCX (IsForwardInvariant.mem_of_mem hC_inv hkT hz₁)) _
      (hCX (IsForwardInvariant.mem_of_mem hC_inv hkT hz₂))
    have h_mul := mul_le_mul_of_nonneg_left h_ih hη
    have h_sum_eq :
        η * ∑ j ∈ Finset.range k,
            η ^ (k - 1 - j) * d_T (S ((j : ℝ) * T) z₁) (S ((j : ℝ) * T) z₂) +
          d_T (S ((k : ℝ) * T) z₁) (S ((k : ℝ) * T) z₂) =
        ∑ j ∈ Finset.range (k + 1),
          η ^ (k - j) * d_T (S ((j : ℝ) * T) z₁) (S ((j : ℝ) * T) z₂) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      have hsub : k - j = (k - 1 - j) + 1 := by omega
      rw [hsub, pow_succ', mul_assoc]
    calc dist (S T (S ((k : ℝ) * T) z₁)) (S T (S ((k : ℝ) * T) z₂))
        ≤ η * (η ^ k * dist z₁ z₂ + ∑ j ∈ Finset.range k,
            η ^ (k - 1 - j) * d_T (S ((j : ℝ) * T) z₁) (S ((j : ℝ) * T) z₂)) +
            d_T (S ((k : ℝ) * T) z₁) (S ((k : ℝ) * T) z₂) := by linarith
      _ = η ^ (k + 1) * dist z₁ z₂ + (η * ∑ j ∈ Finset.range k,
            η ^ (k - 1 - j) * d_T (S ((j : ℝ) * T) z₁) (S ((j : ℝ) * T) z₂) +
            d_T (S ((k : ℝ) * T) z₁) (S ((k : ℝ) * T) z₂)) := by ring
      _ = _ := by simp [h_sum_eq]

/-- If $S$ is a semiflow on a closed set $X$ eventually self-absorbing at $t_0 \ge 0$, and at time
$T > 0$ satisfies $d(S_T z_1, S_T z_2) \le \eta d(z_1, z_2) + d_T(z_1, z_2)$ on $X$ with
$\eta \in [0, 1)$ and a sequentially precompact pseudometric $d_T$, then the restricted semigroup on
`Dynamics.Semigroup.eventualInvariantCore` satisfies the $\Psi$-criterion. -/
theorem satisfiesPsiCriterion_restrictSemigroup_of_precompactPseudometric {S : ℝ → E → E}
    {X : Set E} (hS : IsSemiflowOn S X) (hX_closed : IsClosed X) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (h_abs : ∀ ⦃t : ℝ⦄, t₀ ≤ t → MapsTo (S t) X X) {T η : ℝ} (hT : 0 < T)
    (hη : η ∈ Ico (0 : ℝ) 1) {d_T : E → E → ℝ} (hd_T : IsPrecompactPseudometricOn d_T X)
    (h_est : ∀ z₁ ∈ X, ∀ z₂ ∈ X, dist (S T z₁) (S T z₂) ≤ η * dist z₁ z₂ + d_T z₁ z₂) :
    SatisfiesPsiCriterion (restrictSemigroup S (eventualInvariantCore S X t₀)
      (isForwardInvariant_eventualInvariantCore_of_isSemiflowOn hS hX_closed ht₀ h_abs)) := by
  let C := eventualInvariantCore S X t₀
  have hCX : C ⊆ X := eventualInvariantCore_subset hX_closed h_abs
  have hC_inv := isForwardInvariant_eventualInvariantCore_of_isSemiflowOn hS hX_closed ht₀ h_abs
  rw [satisfiesPsiCriterion_iff]
  rintro D hD_bdd - ε hε
  rcases Metric.isBounded_iff.mp hD_bdd with ⟨M, hM⟩
  have h_pow : Tendsto (fun k : ℕ ↦ η ^ k * max M 0) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hη.1 hη.2).mul_const (max M 0)
  rcases ((Metric.tendsto_nhds.mp h_pow) ε hε).exists with ⟨k, hk⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hη.1 k) (le_max_right M 0))]
    at hk
  have hkT : 0 ≤ (k : ℝ) * T := mul_nonneg (Nat.cast_nonneg k) hT.le
  let Ψ_C : C → C → ℝ := fun z₁ z₂ ↦
    ∑ j ∈ Finset.range k, η ^ (k - 1 - j) * d_T (S ((j : ℝ) * T) z₁.val) (S ((j : ℝ) * T) z₂.val)
  have hΨ_prec : IsPrecompactPseudometricOn Ψ_C univ :=
    isPrecompactPseudometricOn_sum_range k fun j _ ↦
      (hd_T.comp_mapsTo (f := fun z : C ↦ S ((j : ℝ) * T) z.val)
        (fun z _ ↦ hCX (IsForwardInvariant.mem_of_mem hC_inv
          (mul_nonneg (Nat.cast_nonneg j) hT.le) z.property))).const_mul
        (pow_nonneg hη.1 _)
  refine ⟨(k : ℝ) * T, hkT, Ψ_C, (hΨ_prec.mono (subset_univ D)).hasZeroIteratedLiminfOn,
    fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  rw [Subtype.dist_eq, coe_restrictSemigroup_of_nonneg S C hC_inv hkT,
    coe_restrictSemigroup_of_nonneg S C hC_inv hkT]
  have h_iter := dist_iterate_le_pow_add_sum_of_isSemiflowOn (hS.mono hCX) hC_inv hCX hT.le hη.1
    h_est y₁.property y₂.property k
  have h_contr : η ^ k * dist y₁.val y₂.val ≤ ε :=
    (mul_le_mul_of_nonneg_left ((hM hy₁ hy₂).trans (le_max_left M 0)) (pow_nonneg hη.1 k)).trans
      hk.le
  linarith

end ContractivePrecompactSmoothness

section CompleteContractivePrecompactSmoothness

open Set

variable {E : Type*} [PseudoMetricSpace E] [CompleteSpace E]

/-- On a complete pseudometric space $E$, a contractive-plus-precompact estimate on an eventually
self-absorbing closed subset $X$ implies that the restricted semigroup on
`Dynamics.Semigroup.eventualInvariantCore` is asymptotically smooth. -/
theorem isAsymptoticallySmooth_restrictSemigroup_of_precompactPseudometric {S : ℝ → E → E}
    {X : Set E} (hS : IsSemiflowOn S X) (hX_closed : IsClosed X) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (h_abs : ∀ ⦃t : ℝ⦄, t₀ ≤ t → MapsTo (S t) X X) {T η : ℝ} (hT : 0 < T)
    (hη : η ∈ Ico (0 : ℝ) 1) {d_T : E → E → ℝ} (hd_T : IsPrecompactPseudometricOn d_T X)
    (h_est : ∀ z₁ ∈ X, ∀ z₂ ∈ X, dist (S T z₁) (S T z₂) ≤ η * dist z₁ z₂ + d_T z₁ z₂) :
    IsAsymptoticallySmooth (restrictSemigroup S (eventualInvariantCore S X t₀)
      (isForwardInvariant_eventualInvariantCore_of_isSemiflowOn hS hX_closed ht₀ h_abs)) :=
  @isAsymptoticallySmooth_of_satisfiesPsiCriterion (eventualInvariantCore S X t₀) _
    (isClosed_eventualInvariantCore S X t₀).completeSpace_coe _
    (isContinuousSemigroup_restrictSemigroup
      (hS.mono (eventualInvariantCore_subset hX_closed h_abs))
      (isForwardInvariant_eventualInvariantCore_of_isSemiflowOn hS hX_closed ht₀ h_abs))
    (satisfiesPsiCriterion_restrictSemigroup_of_precompactPseudometric
      hS hX_closed ht₀ h_abs hT hη hd_T h_est)

/-- On a complete pseudometric space $E$, a squared contractive-plus-precompact estimate
$d(S_T z_1, S_T z_2)^2 \le \eta_2 d(z_1, z_2)^2 + d_T(z_1, z_2)^2$ ($\eta_2 \in [0, 1)$) on an
eventually self-absorbing closed set $X$ implies asymptotic smoothness on the eventual core. -/
theorem isAsymptoticallySmooth_restrictSemigroup_of_sq_precompactPseudometric {S : ℝ → E → E}
    {X : Set E} (hS : IsSemiflowOn S X) (hX_closed : IsClosed X) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (h_abs : ∀ ⦃t : ℝ⦄, t₀ ≤ t → MapsTo (S t) X X) {T η₂ : ℝ} (hT : 0 < T)
    (hη₂ : η₂ ∈ Ico (0 : ℝ) 1) {d_T : E → E → ℝ} (hd_T : IsPrecompactPseudometricOn d_T X)
    (h_est : ∀ z₁ ∈ X, ∀ z₂ ∈ X,
      dist (S T z₁) (S T z₂) ^ 2 ≤ η₂ * dist z₁ z₂ ^ 2 + d_T z₁ z₂ ^ 2) :
    IsAsymptoticallySmooth (restrictSemigroup S (eventualInvariantCore S X t₀)
      (isForwardInvariant_eventualInvariantCore_of_isSemiflowOn hS hX_closed ht₀ h_abs)) := by
  refine isAsymptoticallySmooth_restrictSemigroup_of_precompactPseudometric hS hX_closed ht₀ h_abs
    hT ⟨Real.sqrt_nonneg η₂, by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hη₂.1 hη₂.2⟩ hd_T
    fun z₁ hz₁ z₂ hz₂ ↦ ?_
  have hb : 0 ≤ dist z₁ z₂ := dist_nonneg
  have hc : 0 ≤ d_T z₁ z₂ := hd_T.nonneg hz₁ hz₂
  have h_rhs : 0 ≤ Real.sqrt η₂ * dist z₁ z₂ + d_T z₁ z₂ := by positivity
  have h_sq' : dist (S T z₁) (S T z₂) ^ 2 ≤ (Real.sqrt η₂ * dist z₁ z₂ + d_T z₁ z₂) ^ 2 := by
    nlinarith [h_est z₁ hz₁ z₂ hz₂, Real.sq_sqrt hη₂.1,
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg η₂) hb) hc]
  exact (le_abs_self _).trans ((sq_le_sq.mp h_sq').trans_eq (abs_of_nonneg h_rhs))

end CompleteContractivePrecompactSmoothness

/-! ### Relative compact global attractors and connectedness on complete metric spaces -/

section ContractivePrecompactAttractor

open Set Filter Bornology

variable {E : Type*} [MetricSpace E] [CompleteSpace E]

/-- On a complete metric space $E$, a contractive-plus-precompact estimate on an eventually
self-absorbing bounded closed subset $X$ yields that $\omega(X) \subseteq X$ is the compact global
attractor of $S$ relative to $X$. -/
theorem isCompactGlobalAttractorOn_omegaLimit_of_precompactPseudometric {S : ℝ → E → E} {X : Set E}
    (hS : IsSemiflowOn S X) (hX_bdd : IsBounded X) (hX_closed : IsClosed X) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (h_abs : ∀ ⦃t : ℝ⦄, t₀ ≤ t → MapsTo (S t) X X) {T η : ℝ} (hT : 0 < T)
    (hη : η ∈ Ico (0 : ℝ) 1) {d_T : E → E → ℝ} (hd_T : IsPrecompactPseudometricOn d_T X)
    (h_est : ∀ z₁ ∈ X, ∀ z₂ ∈ X, dist (S T z₁) (S T z₂) ≤ η * dist z₁ z₂ + d_T z₁ z₂) :
    IsCompactGlobalAttractorOn S X (omegaLimit atTop S X) :=
  isCompactGlobalAttractorOn_omegaLimit_of_eventualInvariantCore hS hX_bdd hX_closed ht₀ h_abs
    (isAsymptoticallySmooth_restrictSemigroup_of_precompactPseudometric
      hS hX_closed ht₀ h_abs hT hη hd_T h_est)

/-- On a complete metric space $E$, a squared contractive-plus-precompact estimate
$d(S_T z_1, S_T z_2)^2 \le \eta_2 d(z_1, z_2)^2 + d_T(z_1, z_2)^2$ ($\eta_2 \in [0, 1)$) on an
eventually self-absorbing bounded closed subset $X$ yields that $\omega(X) \subseteq X$ is the
compact global attractor of $S$ relative to $X$. -/
theorem isCompactGlobalAttractorOn_omegaLimit_of_sq_precompactPseudometric {S : ℝ → E → E}
    {X : Set E} (hS : IsSemiflowOn S X) (hX_bdd : IsBounded X) (hX_closed : IsClosed X) {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (h_abs : ∀ ⦃t : ℝ⦄, t₀ ≤ t → MapsTo (S t) X X) {T η₂ : ℝ} (hT : 0 < T)
    (hη₂ : η₂ ∈ Ico (0 : ℝ) 1) {d_T : E → E → ℝ} (hd_T : IsPrecompactPseudometricOn d_T X)
    (h_est : ∀ z₁ ∈ X, ∀ z₂ ∈ X,
      dist (S T z₁) (S T z₂) ^ 2 ≤ η₂ * dist z₁ z₂ ^ 2 + d_T z₁ z₂ ^ 2) :
    IsCompactGlobalAttractorOn S X (omegaLimit atTop S X) :=
  isCompactGlobalAttractorOn_omegaLimit_of_eventualInvariantCore hS hX_bdd hX_closed ht₀ h_abs
    (isAsymptoticallySmooth_restrictSemigroup_of_sq_precompactPseudometric
      hS hX_closed ht₀ h_abs hT hη₂ hd_T h_est)

/-- On a complete metric space $E$, if $X$ is connected, bounded, closed, and eventually
self-absorbing and satisfies a contractive-plus-precompact estimate, then $\omega(X)$ is
connected. -/
theorem isConnected_omegaLimit_of_precompactPseudometric {S : ℝ → E → E} {X : Set E}
    (hS : IsSemiflowOn S X) (hX_conn : IsConnected X) (hX_bdd : IsBounded X)
    (hX_closed : IsClosed X) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (h_abs : ∀ ⦃t : ℝ⦄, t₀ ≤ t → MapsTo (S t) X X)
    {T η : ℝ} (hT : 0 < T) (hη : η ∈ Ico (0 : ℝ) 1) {d_T : E → E → ℝ}
    (hd_T : IsPrecompactPseudometricOn d_T X)
    (h_est : ∀ z₁ ∈ X, ∀ z₂ ∈ X, dist (S T z₁) (S T z₂) ≤ η * dist z₁ z₂ + d_T z₁ z₂) :
    IsConnected (omegaLimit atTop S X) :=
  isConnected_omegaLimit_of_eventualInvariantCore hS hX_conn hX_bdd hX_closed ht₀ h_abs
    (isAsymptoticallySmooth_restrictSemigroup_of_precompactPseudometric
      hS hX_closed ht₀ h_abs hT hη hd_T h_est)

end ContractivePrecompactAttractor

/-! ### Concrete infinite-dimensional witnesses on $\ell^\infty(\mathbb{N}, \mathbb{R})$ -/

section LpPrecompactWitnesses

open Metric Bornology
open scoped ENNReal

/-- On the infinite-dimensional Banach space $\ell^\infty(\mathbb{N}, \mathbb{R})$, coordinate-$0$
distance $|x_0 - y_0|$ is a sequentially precompact pseudometric on $\overline{B}(0, 1)$. -/
theorem isPrecompactPseudometricOn_coord_zero_lInfty :
    IsPrecompactPseudometricOn (fun (x y : lp (fun _ : ℕ ↦ ℝ) ⊤) ↦ dist (x 0) (y 0))
      (closedBall (0 : lp (fun _ : ℕ ↦ ℝ) ⊤) 1) := by
  have h_bdd : IsBounded ((fun x : lp (fun _ : ℕ ↦ ℝ) ⊤ ↦ x 0) '' closedBall 0 1) := by
    refine Metric.isBounded_iff.mpr ⟨2, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [mem_closedBall_zero_iff] at hx hy
    have hx0 : ‖x 0‖ ≤ 1 := (lp.norm_apply_le_norm ENNReal.top_ne_zero x 0).trans hx
    have hy0 : ‖y 0‖ ≤ 1 := (lp.norm_apply_le_norm ENNReal.top_ne_zero y 0).trans hy
    calc dist (x 0) (y 0) = ‖x 0 - y 0‖ := dist_eq_norm _ _
      _ ≤ ‖x 0‖ + ‖y 0‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith
  simpa only [one_mul] using
    isPrecompactPseudometricOn_const_mul_dist_of_isCompact_closure h_bdd.isCompact_closure
      zero_le_one

/-- On $\ell^\infty(\mathbb{N}, \mathbb{R})$, the ambient $\ell^\infty$ metric fails to be
sequentially precompact on $\overline{B}(0, 1)$. -/
theorem not_isPrecompactPseudometricOn_dist_lInfty :
    ¬ IsPrecompactPseudometricOn (dist : lp (fun _ : ℕ ↦ ℝ) ⊤ → lp (fun _ : ℕ ↦ ℝ) ⊤ → ℝ)
      (closedBall (0 : lp (fun _ : ℕ ↦ ℝ) ⊤) 1) := by
  intro hd
  rcases exists_lt_of_hasZeroIteratedLiminfOn hd.hasZeroIteratedLiminfOn
      (x := fun n ↦ lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ n 1)
      (fun n ↦ mem_closedBall_zero_iff.mpr (norm_lp_single_top_le_one n))
      (by positivity : (0 : ℝ) < 1 / 2) with ⟨m, n, hmn, hlt⟩
  linarith [dist_lp_single_top_ge_one hmn]

end LpPrecompactWitnesses

end Dynamics.Semigroup
