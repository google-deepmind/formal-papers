module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.ProjectedSubgradient
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Nonmonotone Backtracking Line Search and Subgradient Smoothness

Domain-agnostic theory of Grippo–Lampariello–Lucidi (1986) and La Cruz–Martínez–Raydan (2006)
nonmonotone backtracking line search on real inner product spaces, together with directional
Hilbert subgradients and global $C^{1,1}$ smoothness of Lipschitz subdifferentials.

## Main declarations

- `PaperLib.Optimization.windowMax`, `PaperLib.Optimization.fullWindowMax`,
  `PaperLib.Optimization.windowMax_eq_fullWindowMax_of_le`,
  `PaperLib.Optimization.le_windowMax_self`, `PaperLib.Optimization.windowMax_zero_left`,
  `PaperLib.Optimization.windowMax_le_iff`, `PaperLib.Optimization.le_windowMax_of_le`,
  `PaperLib.Optimization.windowMax_mono_memory`, `PaperLib.Optimization.windowMax_succ_le`,
  `PaperLib.Optimization.fullWindowMax_succ_le`, `PaperLib.Optimization.windowMax_add_block_le`,
  `PaperLib.Optimization.fullWindowMax_add_block_le`.
- `PaperLib.Optimization.lineSlice`, `PaperLib.Optimization.mul_inner_le_lineSlice_sub`,
  `PaperLib.Optimization.inner_mem_hilbertSubdiff_lineSlice`,
  `PaperLib.Optimization.eq_of_mem_hilbertSubdiff_of_hasFDerivAt`,
  `PaperLib.Optimization.eq_of_mem_hilbertSubdiff_of_hasGradientAt`,
  `PaperLib.Optimization.HasLipschitzSubdiffOn`, `PaperLib.Optimization.HasLipschitzSubdiff`,
  `PaperLib.Optimization.HasLipschitzSubdiffOn.subsingleton_hilbertSubdiff`,
  `PaperLib.Optimization.HasLipschitzSubdiffOn.exists_pos_hasBoundedSubgradOn_of_isCompact`,
  `PaperLib.Optimization.abs_sub_sub_inner_le_of_isSubdifferentiable_of_hasLipschitzSubdiff`,
  `PaperLib.Optimization.hasLipschitzGrad_of_isSubdifferentiable_of_hasLipschitzSubdiff`,
  `PaperLib.Optimization.hasLipschitzSubdiff_of_convexOn_of_hasLipschitzGrad`.
- `PaperLib.Optimization.SatisfiesNonmonotoneStep`,
  `PaperLib.Optimization.SatisfiesNonmonotoneArmijo`,
  `PaperLib.Optimization.exists_pow_satisfiesNonmonotoneStep_of_continuousAt`,
  `PaperLib.Optimization.exists_pow_satisfiesNonmonotoneStep_of_quad_bound`,
  `PaperLib.Optimization.exists_pow_satisfiesNonmonotoneStep`,
  `PaperLib.Optimization.IsMinimalBacktrackExp`, `PaperLib.Optimization.nonmonotoneBacktrackExp`,
  `PaperLib.Optimization.nonmonotoneBacktrackStep`,
  `PaperLib.Optimization.one_or_ge_of_isMinimalBacktrackExp`,
  `PaperLib.Optimization.one_or_ge_half_of_isMinimalBacktrackExp`.
- `PaperLib.Optimization.windowMax_succ_le_add_eta`,
  `PaperLib.Optimization.windowMax_le_init_add_sum`,
  `PaperLib.Optimization.exists_tendsto_windowMax_of_bddBelow`,
  `PaperLib.Optimization.summable_windowMax_sub_succ_add_eta`,
  `PaperLib.Optimization.summable_neg_descent_of_memory_zero`,
  `PaperLib.Optimization.forall_ge_of_sublevel_ge`,
  `PaperLib.Optimization.liminf_norm_subgrad_eq_zero_of_fullWindowMax_backtrack`,
  `PaperLib.Optimization.liminf_norm_subgrad_eq_zero_of_nonmonotone_backtrack`,
  `PaperLib.Optimization.liminf_norm_subgrad_eq_zero_of_nonmonotoneBacktrackStep`,
  `PaperLib.Optimization.exists_quad_nonmonotone_not_summable_window_drop`.

## References

- L. Grippo, F. Lampariello, and S. Lucidi, "A nonmonotone line search technique for Newton's
  method", *SIAM J. Numer. Anal.* 23(4), 1986, 707–716, DOI: 10.1137/0723046.
- W. La Cruz, J. M. Martínez, and M. Raydan, "Spectral residual method without gradient
  information for solving large-scale nonlinear systems of equations", *Math. Comp.* 75(255),
  2006, 1429–1448, DOI: 10.1090/S0025-5718-06-01840-0.
- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren math. Wiss. 317,
  Springer, 1998, DOI: 10.1007/978-3-642-02431-3.
* Milagros Loreto, Thomas Humphries, Chella Raghavan, Kenneth Wu, Sam Kwak, *A New Spectral
  Conjugate Subgradient Method with Application in Computed Tomography Image Reconstruction*,
  arXiv:2309.15266 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set BigOperators Optimization
open scoped InnerProductSpace NNReal ENNReal Topology

namespace PaperLib.Optimization

/-! ### 1. Windowed objective maxima and multi-step block descent -/

section WindowMax
variable {E : Type*}

/-- Truncated windowed objective maximum `max_{0 ≤ j ≤ min k M} f (x (k - j))`. -/
@[expose] noncomputable def windowMax (f : E → ℝ) (x : ℕ → E) (M k : ℕ) : ℝ :=
  (Finset.range (min k M + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ f (x (k - j)))

theorem windowMax_def (f : E → ℝ) (x : ℕ → E) (M k : ℕ) :
    windowMax f x M k =
      (Finset.range (min k M + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ f (x (k - j))) :=
  rfl

/-- Fixed-width `(M + 1)`-term objective maximum `max_{0 ≤ j ≤ M} f (x (k - j))`. -/
@[expose] noncomputable def fullWindowMax (f : E → ℝ) (x : ℕ → E) (M k : ℕ) : ℝ :=
  (Finset.range (M + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ f (x (k - j)))

theorem fullWindowMax_def (f : E → ℝ) (x : ℕ → E) (M k : ℕ) :
    fullWindowMax f x M k =
      (Finset.range (M + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ f (x (k - j))) := rfl

private lemma sup_range_lag_le_iff {f : E → ℝ} {x : ℕ → E} {N k : ℕ} {c : ℝ} :
    (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ f (x (k - j))) ≤ c ↔
      ∀ j ≤ N, f (x (k - j)) ≤ c := by
  rw [Finset.sup'_le_iff]
  exact ⟨fun h j hj ↦ h j (Finset.mem_range.mpr (by omega)),
    fun h j hj ↦ h j (by have := Finset.mem_range.mp hj; omega)⟩

/-- Once `k ≥ M`, `windowMax f x M k` coincides with `fullWindowMax f x M k`. -/
theorem windowMax_eq_fullWindowMax_of_le (f : E → ℝ) (x : ℕ → E) {M k : ℕ} (hMk : M ≤ k) :
    windowMax f x M k = fullWindowMax f x M k := by
  rw [windowMax_def, fullWindowMax_def, min_eq_right hMk]

/-- Upper-bound characterization of `windowMax f x M k`. -/
theorem windowMax_le_iff {f : E → ℝ} {x : ℕ → E} {M k : ℕ} {c : ℝ} :
    windowMax f x M k ≤ c ↔ ∀ j ≤ min k M, f (x (k - j)) ≤ c := sup_range_lag_le_iff

/-- Upper-bound characterization of `fullWindowMax f x M k`. -/
theorem fullWindowMax_le_iff {f : E → ℝ} {x : ℕ → E} {M k : ℕ} {c : ℝ} :
    fullWindowMax f x M k ≤ c ↔ ∀ j ≤ M, f (x (k - j)) ≤ c := sup_range_lag_le_iff

/-- Every lagged value `f (x (k - j))` (`j ≤ min k M`) is at most `windowMax f x M k`. -/
theorem le_windowMax_of_le (f : E → ℝ) (x : ℕ → E) {M k j : ℕ} (hj : j ≤ min k M) :
    f (x (k - j)) ≤ windowMax f x M k := (windowMax_le_iff.mp le_rfl) j hj

/-- Every lagged value `f (x (k - j))` (`j ≤ M`) is at most `fullWindowMax f x M k`. -/
theorem le_fullWindowMax_of_le (f : E → ℝ) (x : ℕ → E) {M k j : ℕ} (hj : j ≤ M) :
    f (x (k - j)) ≤ fullWindowMax f x M k := (fullWindowMax_le_iff.mp le_rfl) j hj

/-- The current objective value `f (x k)` never exceeds `windowMax f x M k`. -/
theorem le_windowMax_self (f : E → ℝ) (x : ℕ → E) (M k : ℕ) : f (x k) ≤ windowMax f x M k := by
  simpa using le_windowMax_of_le f x (Nat.zero_le (min k M))

/-- The current objective value `f (x k)` never exceeds `fullWindowMax f x M k`. -/
theorem le_fullWindowMax_self (f : E → ℝ) (x : ℕ → E) (M k : ℕ) :
    f (x k) ≤ fullWindowMax f x M k := by
  simpa using le_fullWindowMax_of_le f x (Nat.zero_le M)

@[simp, grind =] theorem windowMax_zero_left (f : E → ℝ) (x : ℕ → E) (k : ℕ) :
    windowMax f x 0 k = f (x k) :=
  le_antisymm (windowMax_le_iff.mpr fun j hj ↦ by obtain rfl : j = 0 := by omega
                                                  simp) (le_windowMax_self f x 0 k)

@[simp, grind =] theorem windowMax_zero_right (f : E → ℝ) (x : ℕ → E) (M : ℕ) :
    windowMax f x M 0 = f (x 0) :=
  le_antisymm (windowMax_le_iff.mpr fun j hj ↦ by obtain rfl : j = 0 := by omega
                                                  simp) (le_windowMax_self f x M 0)

@[simp, grind =] theorem fullWindowMax_zero_left (f : E → ℝ) (x : ℕ → E) (k : ℕ) :
    fullWindowMax f x 0 k = f (x k) :=
  le_antisymm (fullWindowMax_le_iff.mpr fun j hj ↦ by obtain rfl : j = 0 := by omega
                                                      simp) (le_fullWindowMax_self f x 0 k)

/-- Enlarging the memory length `M₁ ≤ M₂` can only increase `windowMax`. -/
theorem windowMax_mono_memory (f : E → ℝ) (x : ℕ → E) {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (k : ℕ) :
    windowMax f x M₁ k ≤ windowMax f x M₂ k :=
  windowMax_le_iff.mpr fun _ hj ↦ le_windowMax_of_le f x (hj.trans (min_le_min_left k hM))

/-- Enlarging the memory length `M₁ ≤ M₂` can only increase `fullWindowMax`. -/
theorem fullWindowMax_mono_memory (f : E → ℝ) (x : ℕ → E) {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (k : ℕ) :
    fullWindowMax f x M₁ k ≤ fullWindowMax f x M₂ k :=
  fullWindowMax_le_iff.mpr fun _ hj ↦ le_fullWindowMax_of_le f x (hj.trans hM)

/-- **One-step window bound** for `windowMax`. -/
theorem windowMax_succ_le (f : E → ℝ) (x : ℕ → E) (M k : ℕ) :
    windowMax f x M (k + 1) ≤ max (windowMax f x M k) (f (x (k + 1))) := by
  rw [windowMax_le_iff]; rintro (_ | j) hj
  · exact le_max_right _ _
  · rw [Nat.succ_sub_succ_eq_sub]
    exact (le_windowMax_of_le f x (by omega)).trans (le_max_left _ _)

/-- **One-step full-window bound** for `fullWindowMax`. -/
theorem fullWindowMax_succ_le (f : E → ℝ) (x : ℕ → E) (M k : ℕ) :
    fullWindowMax f x M (k + 1) ≤ max (fullWindowMax f x M k) (f (x (k + 1))) := by
  rw [fullWindowMax_le_iff]; rintro (_ | j) hj
  · exact le_max_right _ _
  · rw [Nat.succ_sub_succ_eq_sub]
    exact (le_fullWindowMax_of_le f x (by omega)).trans (le_max_left _ _)

private lemma block_le_of_succ_le {f : E → ℝ} {x : ℕ → E} {W : ℕ → ℝ} {M K : ℕ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hsucc : ∀ k, W (k + 1) ≤ max (W k) (f (x (k + 1))))
    (hbound : (∀ j ≤ M, f (x (K + M + 1 - j)) ≤ W K - δ) → W (K + M + 1) ≤ W K - δ)
    (hblock : ∀ k, K ≤ k → k ≤ K + M → f (x (k + 1)) ≤ W k - δ) :
    W (K + M + 1) ≤ W K - δ := by
  have hmono : ∀ m ≤ M, W (K + m) ≤ W K := fun m hm ↦ by
    induction m with
    | zero => simp
    | succ r ih =>
      have hr := ih (by omega)
      exact (hsucc (K + r)).trans (max_le hr (by linarith [hblock (K + r) (by omega) (by omega)]))
  refine hbound fun j hjM ↦ ?_
  rw [show K + M + 1 - j = (K + (M - j)) + 1 by omega]
  linarith [hblock (K + (M - j)) (by omega) (by omega), hmono (M - j) (by omega)]

/-- **Multi-step block-descent inequality (`windowMax`)**: if `0 ≤ δ` and
`f (x (k + 1)) ≤ windowMax f x M k - δ` for `K ≤ k ≤ K + M`, then
`windowMax f x M (K + M + 1) ≤ windowMax f x M K - δ`. -/
theorem windowMax_add_block_le {f : E → ℝ} {x : ℕ → E} {M K : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hblock : ∀ k, K ≤ k → k ≤ K + M → f (x (k + 1)) ≤ windowMax f x M k - δ) :
    windowMax f x M (K + M + 1) ≤ windowMax f x M K - δ :=
  block_le_of_succ_le hδ (windowMax_succ_le f x M)
    (fun h ↦ windowMax_le_iff.mpr fun j hj ↦ h j (hj.trans (min_le_right _ _))) hblock

/-- **Multi-step block-descent inequality (`fullWindowMax`)**: if `0 ≤ δ` and
`f (x (k + 1)) ≤ fullWindowMax f x M k - δ` for `K ≤ k ≤ K + M`, then
`fullWindowMax f x M (K + M + 1) ≤ fullWindowMax f x M K - δ`. -/
theorem fullWindowMax_add_block_le {f : E → ℝ} {x : ℕ → E} {M K : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hblock : ∀ k, K ≤ k → k ≤ K + M → f (x (k + 1)) ≤ fullWindowMax f x M k - δ) :
    fullWindowMax f x M (K + M + 1) ≤ fullWindowMax f x M K - δ :=
  block_le_of_succ_le hδ (fullWindowMax_succ_le f x M) fullWindowMax_le_iff.mpr hblock

/-- Lower boundedness on `{z | f z ≤ f x₀}` implies global lower boundedness on `E`. -/
theorem forall_ge_of_sublevel_ge {f : E → ℝ} {x₀ : E} {C : ℝ}
    (hC : ∀ z, f z ≤ f x₀ → C ≤ f z) (z : E) : C ≤ f z :=
  (le_or_gt (f z) (f x₀)).elim (hC z) fun hgt ↦ (hC x₀ le_rfl).trans hgt.le

end WindowMax

/-! ### 2. Directional subgradients and Lipschitz subdifferential smoothness -/

section LineSlice
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- One-dimensional affine slice `t ↦ f (x + t • p)` of `f` along direction `p` from `x`. -/
@[expose] def lineSlice (f : E → ℝ) (x p : E) (t : ℝ) : ℝ := f (x + t • p)

theorem lineSlice_def (f : E → ℝ) (x p : E) (t : ℝ) : lineSlice f x p t = f (x + t • p) := rfl

@[grind =] theorem lineSlice_apply (f : E → ℝ) (x p : E) (t : ℝ) :
    lineSlice f x p t = f (x + t • p) := rfl

end LineSlice

section DirectionalSubgrad
variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Scalar directional subgradient inequality along `lineSlice f x p`. -/
theorem mul_inner_le_lineSlice_sub {f : E → ℝ} {x p g : E} {t : ℝ}
    (hg : g ∈ hilbertSubdiff f (x + t • p)) (s : ℝ) :
    (s - t) * ⟪g, p⟫_ℝ ≤ lineSlice f x p s - lineSlice f x p t := by
  have h := mem_hilbertSubdiff_iff.mp hg (x + s • p)
  rw [add_sub_add_left_eq_sub, ← sub_smul, real_inner_smul_right] at h
  simp only [lineSlice_apply]; linarith

/-- Expanded affine-ray subgradient bound `f (x + t • p) + (s - t) * ⟪g, p⟫_ℝ ≤ f (x + s • p)`. -/
theorem add_mul_inner_le_of_mem_hilbertSubdiff {f : E → ℝ} {x p g : E} {t : ℝ}
    (hg : g ∈ hilbertSubdiff f (x + t • p)) (s : ℝ) :
    f (x + t • p) + (s - t) * ⟪g, p⟫_ℝ ≤ f (x + s • p) := by
  have h := mul_inner_le_lineSlice_sub hg s; simp only [lineSlice_apply] at h; linarith

/-- **Directional subgradient rule**: `g ∈ hilbertSubdiff f (x + t • p)` implies
`⟪g, p⟫_ℝ ∈ hilbertSubdiff (lineSlice f x p) t`. -/
theorem inner_mem_hilbertSubdiff_lineSlice {f : E → ℝ} {x p g : E} {t : ℝ}
    (hg : g ∈ hilbertSubdiff f (x + t • p)) : ⟪g, p⟫_ℝ ∈ hilbertSubdiff (lineSlice f x p) t := by
  rw [mem_hilbertSubdiff_iff]; intro s
  have h := mul_inner_le_lineSlice_sub hg s
  simp only [RCLike.inner_apply, RCLike.conj_to_real]; linarith

end DirectionalSubgrad

section LipschitzSubdiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Subgradient–gradient uniqueness** (`HasFDerivAt` form). -/
theorem eq_of_mem_hilbertSubdiff_of_hasFDerivAt {f : E → ℝ} {x grad g : E}
    (hd : HasFDerivAt f (innerSL ℝ grad) x) (hg : g ∈ hilbertSubdiff f x) : g = grad := by
  have hloc : IsLocalMin (fun z ↦ f z - ⟪g, z⟫_ℝ) x :=
    (mem_hilbertSubdiff_iff_isMinOn_sub.mp hg).isLocalMin Filter.univ_mem
  have hd_sub : HasFDerivAt (fun z ↦ f z - ⟪g, z⟫_ℝ) (innerSL ℝ grad - innerSL ℝ g) x :=
    hd.sub (innerSL ℝ g).hasFDerivAt
  exact (innerSL_inj.mp (sub_eq_zero.mp (IsLocalMin.hasFDerivAt_eq_zero hloc hd_sub))).symm

/-- **Subgradient–gradient uniqueness** (`HasGradientAt` form on a Hilbert space). -/
theorem eq_of_mem_hilbertSubdiff_of_hasGradientAt [CompleteSpace E] {f : E → ℝ} {x grad g : E}
    (hd : HasGradientAt f grad x) (hg : g ∈ hilbertSubdiff f x) : g = grad :=
  eq_of_mem_hilbertSubdiff_of_hasFDerivAt (hasGradientAt_iff_hasFDerivAt.mp hd) hg

/-- `f : E → ℝ` has an `L`-Lipschitz Hilbert subdifferential on `Ω : Set E`. -/
@[expose] def HasLipschitzSubdiffOn (L : ℝ) (Ω : Set E) (f : E → ℝ) : Prop :=
  0 ≤ L ∧ ∀ x ∈ Ω, ∀ gx ∈ hilbertSubdiff f x, ∀ y ∈ Ω, ∀ gy ∈ hilbertSubdiff f y,
    ‖gx - gy‖ ≤ L * ‖x - y‖

theorem hasLipschitzSubdiffOn_def (L : ℝ) (Ω : Set E) (f : E → ℝ) :
    HasLipschitzSubdiffOn L Ω f =
      (0 ≤ L ∧ ∀ x ∈ Ω, ∀ gx ∈ hilbertSubdiff f x, ∀ y ∈ Ω, ∀ gy ∈ hilbertSubdiff f y,
        ‖gx - gy‖ ≤ L * ‖x - y‖) := rfl

@[grind =] theorem hasLipschitzSubdiffOn_iff {L : ℝ} {Ω : Set E} {f : E → ℝ} :
    HasLipschitzSubdiffOn L Ω f ↔
      0 ≤ L ∧ ∀ x ∈ Ω, ∀ gx ∈ hilbertSubdiff f x, ∀ y ∈ Ω, ∀ gy ∈ hilbertSubdiff f y,
        ‖gx - gy‖ ≤ L * ‖x - y‖ := Iff.rfl

/-- `HasLipschitzSubdiffOn L Ω f` implies `0 ≤ L`. -/
theorem HasLipschitzSubdiffOn.nonneg {L : ℝ} {Ω : Set E} {f : E → ℝ}
    (h : HasLipschitzSubdiffOn L Ω f) : 0 ≤ L := h.1

/-- Restriction of `HasLipschitzSubdiffOn` to a subset `Ω₁ ⊆ Ω₂`. -/
theorem HasLipschitzSubdiffOn.mono_set {L : ℝ} {Ω₁ Ω₂ : Set E} {f : E → ℝ}
    (h : HasLipschitzSubdiffOn L Ω₂ f) (hsub : Ω₁ ⊆ Ω₂) : HasLipschitzSubdiffOn L Ω₁ f :=
  ⟨h.1, fun x hx gx hgx y hy gy hgy ↦ h.2 x (hsub hx) gx hgx y (hsub hy) gy hgy⟩

/-- Monotonicity of `HasLipschitzSubdiffOn` in `L₁ ≤ L₂`. -/
theorem HasLipschitzSubdiffOn.mono_const {L₁ L₂ : ℝ} {Ω : Set E} {f : E → ℝ}
    (h : HasLipschitzSubdiffOn L₁ Ω f) (hL : L₁ ≤ L₂) : HasLipschitzSubdiffOn L₂ Ω f :=
  ⟨h.1.trans hL, fun x hx gx hgx y hy gy hgy ↦
    (h.2 x hx gx hgx y hy gy hgy).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))⟩

/-- At every `x ∈ Ω`, `HasLipschitzSubdiffOn L Ω f` forces `(hilbertSubdiff f x).Subsingleton`. -/
theorem HasLipschitzSubdiffOn.subsingleton_hilbertSubdiff {L : ℝ} {Ω : Set E} {f : E → ℝ}
    (h : HasLipschitzSubdiffOn L Ω f) {x : E} (hx : x ∈ Ω) :
    (hilbertSubdiff f x).Subsingleton := fun g₁ hg₁ g₂ hg₂ ↦ by
  have hle := h.2 x hx g₁ hg₁ x hx g₂ hg₂; rw [sub_self, norm_zero, mul_zero] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- On a compact set `Ω` containing a subdifferentiable point `x₀ ∈ Ω`, an `L`-Lipschitz
subdifferential satisfies `HasBoundedSubgradOn Ω f G` for some `G > 0`. -/
theorem HasLipschitzSubdiffOn.exists_pos_hasBoundedSubgradOn_of_isCompact
    {L : ℝ} {Ω : Set E} {f : E → ℝ} {x₀ : E} (hΩ : IsCompact Ω) (hx₀ : x₀ ∈ Ω)
    (hg₀ : (hilbertSubdiff f x₀).Nonempty) (hL : HasLipschitzSubdiffOn L Ω f) :
    ∃ G > 0, HasBoundedSubgradOn Ω f G := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hΩ.isBounded
  obtain ⟨g₀, hg₀_mem⟩ := hg₀; have hL0 : 0 ≤ L := hL.1
  refine ⟨‖g₀‖ + L * (max R 0 + ‖x₀‖) + 1, by positivity, fun x hx g hg ↦ ?_⟩
  have hx_norm : ‖x - x₀‖ ≤ max R 0 + ‖x₀‖ :=
    (norm_sub_le x x₀).trans (add_le_add ((hR x hx).trans (le_max_left R 0)) le_rfl)
  have hdiff : ‖g - g₀‖ ≤ L * (max R 0 + ‖x₀‖) :=
    (hL.2 x hx g hg x₀ hx₀ g₀ hg₀_mem).trans (mul_le_mul_of_nonneg_left hx_norm hL0)
  have htri : ‖g‖ ≤ ‖g₀‖ + ‖g - g₀‖ := by simpa [add_comm] using norm_le_insert' g g₀
  linarith

/-- Global `L`-Lipschitz Hilbert subdifferential predicate `HasLipschitzSubdiffOn L Set.univ f`. -/
@[expose] def HasLipschitzSubdiff (L : ℝ) (f : E → ℝ) : Prop := HasLipschitzSubdiffOn L Set.univ f

theorem hasLipschitzSubdiff_def (L : ℝ) (f : E → ℝ) :
    HasLipschitzSubdiff L f = HasLipschitzSubdiffOn L Set.univ f := rfl

@[grind =] theorem hasLipschitzSubdiff_iff {L : ℝ} {f : E → ℝ} :
    HasLipschitzSubdiff L f ↔
      0 ≤ L ∧ ∀ x, ∀ gx ∈ hilbertSubdiff f x, ∀ y, ∀ gy ∈ hilbertSubdiff f y,
        ‖gx - gy‖ ≤ L * ‖x - y‖ := by simp [hasLipschitzSubdiff_def, hasLipschitzSubdiffOn_iff]

/-- `HasLipschitzSubdiff L f` implies `0 ≤ L`. -/
theorem HasLipschitzSubdiff.nonneg {L : ℝ} {f : E → ℝ} (h : HasLipschitzSubdiff L f) : 0 ≤ L := h.1

/-- Pairwise subgradient Lipschitz estimate under `HasLipschitzSubdiff L f`. -/
theorem HasLipschitzSubdiff.norm_sub_le {L : ℝ} {f : E → ℝ} (h : HasLipschitzSubdiff L f)
    {x gx y gy : E} (hgx : gx ∈ hilbertSubdiff f x) (hgy : gy ∈ hilbertSubdiff f y) :
    ‖gx - gy‖ ≤ L * ‖x - y‖ := h.2 x (mem_univ x) gx hgx y (mem_univ y) gy hgy

private lemma sum_range_cast_add_one (m : ℕ) :
    ∑ j ∈ Finset.range m, ((j : ℝ) + 1) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ r ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- **Global quadratic Taylor/subgradient sandwich**: if `IsSubdifferentiableOn Set.univ f` and
`HasLipschitzSubdiff L f`, then `|f (x + p) - f x - ⟪g, p⟫_ℝ| ≤ L / 2 * ‖p‖ ^ 2` for every
`g ∈ hilbertSubdiff f x` and `p : E`. -/
theorem abs_sub_sub_inner_le_of_isSubdifferentiable_of_hasLipschitzSubdiff
    {L : ℝ} {f : E → ℝ} (hsub : IsSubdifferentiableOn Set.univ f) (hL : HasLipschitzSubdiff L f)
    {x g : E} (hg : g ∈ hilbertSubdiff f x) (p : E) :
    |f (x + p) - f x - ⟪g, p⟫_ℝ| ≤ L / 2 * ‖p‖ ^ 2 := by
  have hL_nn : 0 ≤ L := hL.nonneg
  have hlow : 0 ≤ f (x + p) - f x - ⟪g, p⟫_ℝ := by
    have h := mem_hilbertSubdiff_iff.mp hg (x + p); rw [add_sub_cancel_left] at h; linarith
  refine abs_le.mpr ⟨by nlinarith [sq_nonneg ‖p‖], le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  set K : ℝ := L / 2 * ‖p‖ ^ 2
  obtain ⟨n, hn⟩ := exists_nat_ge (K / ε)
  set N : ℝ := (n : ℝ) + 1
  have hN_pos : 0 < N := Nat.cast_add_one_pos n
  have hN_cast : ((n + 1 : ℕ) : ℝ) = N := by push_cast; rfl
  let z : ℕ → E := fun j ↦ x + ((j : ℝ) / N) • p
  let ξ : ℕ → E := fun j ↦ (hsub (z j) (mem_univ _)).choose
  have hξ : ∀ j, ξ j ∈ hilbertSubdiff f (z j) := fun j ↦ (hsub (z j) (mem_univ _)).choose_spec
  have hstep : ∀ j, (f (z (j + 1)) - f (z j)) - (1 / N) * ⟪g, p⟫_ℝ ≤
      (L * ‖p‖ ^ 2 / N ^ 2) * ((j : ℝ) + 1) := fun j ↦ by
    have hz_diff : z j - z (j + 1) = -((1 / N) • p) := by
      dsimp only [z]
      rw [add_sub_add_left_eq_sub, ← sub_smul, Nat.cast_add, Nat.cast_one, ← neg_smul]
      congr 1; ring
    have hsub_j := mem_hilbertSubdiff_iff.mp (hξ (j + 1)) (z j)
    rw [hz_diff, inner_neg_right, real_inner_smul_right] at hsub_j
    have hinner : (f (z (j + 1)) - f (z j)) - (1 / N) * ⟪g, p⟫_ℝ ≤
        (1 / N) * ⟪ξ (j + 1) - g, p⟫_ℝ := by rw [inner_sub_left]; linarith
    have hzx : z (j + 1) - x = (((j : ℝ) + 1) / N) • p := by
      dsimp only [z]; rw [add_sub_cancel_left, Nat.cast_add, Nat.cast_one]
    have hlip : ‖ξ (j + 1) - g‖ ≤ L * ((((j : ℝ) + 1) / N) * ‖p‖) := by
      refine (hL.norm_sub_le (hξ (j + 1)) hg).trans_eq ?_
      rw [hzx, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 := (real_inner_le_norm (ξ (j + 1) - g) p).trans
      (mul_le_mul_of_nonneg_right hlip (norm_nonneg p))
    have h2 : (1 / N) * ⟪ξ (j + 1) - g, p⟫_ℝ ≤ (L * ‖p‖ ^ 2 / N ^ 2) * ((j : ℝ) + 1) :=
      (mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 / N by positivity)).trans_eq
        (show 1 / N * (L * ((((j : ℝ) + 1) / N) * ‖p‖) * ‖p‖) =
          L * ‖p‖ ^ 2 / N ^ 2 * ((j : ℝ) + 1) by field_simp [hN_pos.ne'])
    exact hinner.trans h2
  have hsum := Finset.sum_le_sum (s := Finset.range (n + 1)) fun j _ ↦ hstep j
  rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun j ↦ f (z j)) (n + 1), Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, sum_range_cast_add_one (n + 1), hN_cast]
    at hsum
  have hz0 : z 0 = x := by simp [z]
  have hzN : z (n + 1) = x + p := by dsimp only [z]; rw [hN_cast, div_self hN_pos.ne', one_smul]
  have hcancel1 : N * (1 / N * ⟪g, p⟫_ℝ) = ⟪g, p⟫_ℝ := by field_simp [hN_pos.ne']
  have hcancel2 : L * ‖p‖ ^ 2 / N ^ 2 * (N * (N + 1) / 2) = K + K / N := by
    dsimp only [K]; rw [eq_comm]; field_simp [hN_pos.ne']
  rw [hz0, hzN, hcancel1, hcancel2] at hsum
  have hN_ge : K / ε ≤ N := hn.trans (by linarith : (n : ℝ) ≤ N)
  have hKN : K / N ≤ ε := (div_le_iff₀ hN_pos).mpr (by linarith [(div_le_iff₀ hε).mp hN_ge])
  linarith

/-- **Global $C^{1,1}_L$ smoothness of Lipschitz subdifferentials**: under
`IsSubdifferentiableOn Set.univ f` and `HasLipschitzSubdiff L f`, any subgradient selection
`g : E → E` (`∀ x, g x ∈ hilbertSubdiff f x`) satisfies `TauCeti.HasLipschitzGrad L f g`. -/
theorem hasLipschitzGrad_of_isSubdifferentiable_of_hasLipschitzSubdiff
    {L : ℝ} {f : E → ℝ} {g : E → E} (hsub : IsSubdifferentiableOn Set.univ f)
    (hL : HasLipschitzSubdiff L f) (hg : ∀ x, g x ∈ hilbertSubdiff f x) :
    TauCeti.HasLipschitzGrad L f g := by
  refine ⟨hL.nonneg, fun x ↦ ?_, fun x y ↦ hL.norm_sub_le (hg x) (hg y)⟩
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
  have hL1 : 0 < L + 1 := by linarith [hL.nonneg]
  filter_upwards [Metric.ball_mem_nhds x (div_pos hc hL1)] with y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hsand := abs_sub_sub_inner_le_of_isSubdifferentiable_of_hasLipschitzSubdiff
    hsub hL (hg x) (y - x)
  rw [add_sub_cancel] at hsand; rw [Real.norm_eq_abs, innerSL_apply_apply]
  have hmul1 : L / 2 * ‖y - x‖ ≤ c := by
    have hbound : (L + 1) * ‖y - x‖ ≤ c := (le_div_iff₀' hL1).mp hy.le
    nlinarith [hL.nonneg, norm_nonneg (y - x)]
  exact hsand.trans (by simpa [sq, mul_assoc] using
    mul_le_mul_of_nonneg_right hmul1 (norm_nonneg (y - x)))

/-- Converse smoothness bridge: every globally convex `L`-smooth function satisfies
`IsSubdifferentiableOn Set.univ f` and `HasLipschitzSubdiff L f`. -/
theorem hasLipschitzSubdiff_of_convexOn_of_hasLipschitzGrad
    {L : ℝ} {f : E → ℝ} {g : E → E} (hconv : ConvexOn ℝ Set.univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) :
    IsSubdifferentiableOn Set.univ f ∧ HasLipschitzSubdiff L f := by
  refine ⟨fun x _ ↦ ⟨g x, mem_hilbertSubdiff_iff.mpr (hconv.add_inner_le_of_hasFDerivAt
    (hsmooth.hasFDerivAt x))⟩, hsmooth.nonneg, fun x _ gx hgx y _ gy hgy ↦ ?_⟩
  rw [eq_of_mem_hilbertSubdiff_of_hasFDerivAt (hsmooth.hasFDerivAt x) hgx,
    eq_of_mem_hilbertSubdiff_of_hasFDerivAt (hsmooth.hasFDerivAt y) hgy]
  exact hsmooth.lipschitz x y

end LipschitzSubdiff

/-! ### 3. Nonmonotone Armijo–Grippo–La Cruz line search and backtracking lower bounds -/

section Backtracking
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Single-step nonmonotone Armijo–La Cruz acceptance condition
`0 < α ∧ f (x + α • d) ≤ W + γ * α * ⟪g, d⟫_ℝ + η`. -/
@[expose] def SatisfiesNonmonotoneStep (f : E → ℝ) (W γ η : ℝ) (x g d : E) (α : ℝ) : Prop :=
  0 < α ∧ f (x + α • d) ≤ W + γ * α * ⟪g, d⟫_ℝ + η

theorem satisfiesNonmonotoneStep_def (f : E → ℝ) (W γ η : ℝ) (x g d : E) (α : ℝ) :
    SatisfiesNonmonotoneStep f W γ η x g d α =
      (0 < α ∧ f (x + α • d) ≤ W + γ * α * ⟪g, d⟫_ℝ + η) := rfl

@[grind =] theorem satisfiesNonmonotoneStep_iff {f : E → ℝ} {W γ η : ℝ} {x g d : E} {α : ℝ} :
    SatisfiesNonmonotoneStep f W γ η x g d α ↔
      0 < α ∧ f (x + α • d) ≤ W + γ * α * ⟪g, d⟫_ℝ + η := Iff.rfl

/-- Sequence-level nonmonotone Armijo condition at iteration `k` with memory `M` and slack `η`. -/
@[expose] def SatisfiesNonmonotoneArmijo (f : E → ℝ) (x : ℕ → E) (M : ℕ) (γ : ℝ) (η : ℕ → ℝ)
    (g d : ℕ → E) (k : ℕ) (α : ℝ) : Prop :=
  SatisfiesNonmonotoneStep f (windowMax f x M k) γ (η k) (x k) (g k) (d k) α

theorem satisfiesNonmonotoneArmijo_def (f : E → ℝ) (x : ℕ → E) (M : ℕ) (γ : ℝ) (η : ℕ → ℝ)
    (g d : ℕ → E) (k : ℕ) (α : ℝ) :
    SatisfiesNonmonotoneArmijo f x M γ η g d k α =
      SatisfiesNonmonotoneStep f (windowMax f x M k) γ (η k) (x k) (g k) (d k) α := rfl

@[grind =] theorem satisfiesNonmonotoneArmijo_iff {f : E → ℝ} {x : ℕ → E} {M : ℕ} {γ : ℝ}
    {η : ℕ → ℝ} {g d : ℕ → E} {k : ℕ} {α : ℝ} :
    SatisfiesNonmonotoneArmijo f x M γ η g d k α ↔
      0 < α ∧ f (x k + α • d k) ≤ windowMax f x M k + γ * α * ⟪g k, d k⟫_ℝ + η k := Iff.rfl

/-- **Backtracking termination under positive slack (`η > 0`) and continuity at `x`**. -/
theorem exists_pow_satisfiesNonmonotoneStep_of_continuousAt {f : E → ℝ} {W σ γ η : ℝ}
    {x g d : E} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hfW : f x ≤ W) (hcont : ContinuousAt f x)
    (hη : 0 < η) : ∃ h : ℕ, SatisfiesNonmonotoneStep f W γ η x g d (σ ^ h) := by
  have hpow : Tendsto (fun h : ℕ ↦ σ ^ h) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hσ0.le hσ1
  have hpath : Tendsto (fun h : ℕ ↦ x + (σ ^ h) • d) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.add (hpow.smul_const d)
  have hf_lim : Tendsto (fun h : ℕ ↦ f (x + (σ ^ h) • d) - γ * (σ ^ h) * ⟪g, d⟫_ℝ) atTop
      (𝓝 (f x)) := by
    simpa using (hcont.tendsto.comp hpath).sub ((hpow.const_mul γ).mul_const ⟪g, d⟫_ℝ)
  obtain ⟨h, hh⟩ := (hf_lim.eventually (Iio_mem_nhds (by linarith : f x < W + η))).exists
  exact ⟨h, pow_pos hσ0 h, by linarith [show f (x + (σ ^ h) • d) - γ * (σ ^ h) * ⟪g, d⟫_ℝ < W + η
    from hh]⟩

/-- **Backtracking termination under a global quadratic Taylor bound (`γ < 1`, `0 ≤ η`)**. -/
theorem exists_pow_satisfiesNonmonotoneStep_of_quad_bound {f : E → ℝ} {W L σ γ η : ℝ}
    {x g d : E} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hfW : f x ≤ W)
    (hquad : ∀ p, |f (x + p) - f x - ⟪g, p⟫_ℝ| ≤ L / 2 * ‖p‖ ^ 2) (hγ1 : γ < 1) (hη : 0 ≤ η)
    (hdesc : ⟪g, d⟫_ℝ < 0 ∨ d = 0) :
    ∃ h : ℕ, SatisfiesNonmonotoneStep f W γ η x g d (σ ^ h) := by
  rcases hdesc with hneg | rfl
  · have hpow : Tendsto (fun h : ℕ ↦ σ ^ h) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hσ0.le hσ1
    have hlim : Tendsto (fun h : ℕ ↦ (1 - γ) * ⟪g, d⟫_ℝ + L / 2 * (σ ^ h) * ‖d‖ ^ 2) atTop
        (𝓝 ((1 - γ) * ⟪g, d⟫_ℝ)) := by
      simpa using tendsto_const_nhds.add ((hpow.const_mul (L / 2)).mul_const (‖d‖ ^ 2))
    obtain ⟨h, hh⟩ := (hlim.eventually (Iio_mem_nhds
      (mul_neg_of_pos_of_neg (sub_pos.mpr hγ1) hneg))).exists
    have hα : 0 < σ ^ h := pow_pos hσ0 h
    have hq := (abs_le.mp (hquad ((σ ^ h) • d))).2
    rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg hα.le, mul_pow] at hq
    exact ⟨h, hα, by nlinarith [mul_neg_of_pos_of_neg hα hh]⟩
  · exact ⟨0, zero_lt_one, by simp; linarith⟩

/-- **Unified backtracking termination**: a backtracking exponent `h : ℕ` exists under either
(a) continuity at `x` with `0 < η`, or (b) a quadratic Taylor bound with `γ < 1`, `0 ≤ η`, and
`⟪g, d⟫_ℝ < 0 ∨ d = 0`. -/
theorem exists_pow_satisfiesNonmonotoneStep {f : E → ℝ} {W L σ γ η : ℝ} {x g d : E}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hfW : f x ≤ W)
    (hcond : (ContinuousAt f x ∧ 0 < η) ∨
      ((∀ p, |f (x + p) - f x - ⟪g, p⟫_ℝ| ≤ L / 2 * ‖p‖ ^ 2) ∧ γ < 1 ∧ 0 ≤ η ∧
        (⟪g, d⟫_ℝ < 0 ∨ d = 0))) :
    ∃ h : ℕ, SatisfiesNonmonotoneStep f W γ η x g d (σ ^ h) :=
  hcond.elim (fun ⟨hcont, hη⟩ ↦ exists_pow_satisfiesNonmonotoneStep_of_continuousAt hσ0 hσ1 hfW
    hcont hη) fun ⟨hquad, hγ1, hη, hdesc⟩ ↦
      exists_pow_satisfiesNonmonotoneStep_of_quad_bound hσ0 hσ1 hfW hquad hγ1 hη hdesc

/-- Smallest nonnegative integer backtracking exponent `h` at which `σ ^ h` is accepted. -/
@[expose] def IsMinimalBacktrackExp (f : E → ℝ) (W σ γ η : ℝ) (x g d : E) (h : ℕ) : Prop :=
  f (x + (σ ^ h) • d) ≤ W + γ * (σ ^ h) * ⟪g, d⟫_ℝ + η ∧
    ∀ m < h, W + γ * (σ ^ m) * ⟪g, d⟫_ℝ + η < f (x + (σ ^ m) • d)

theorem isMinimalBacktrackExp_def (f : E → ℝ) (W σ γ η : ℝ) (x g d : E) (h : ℕ) :
    IsMinimalBacktrackExp f W σ γ η x g d h =
      (f (x + (σ ^ h) • d) ≤ W + γ * (σ ^ h) * ⟪g, d⟫_ℝ + η ∧
        ∀ m < h, W + γ * (σ ^ m) * ⟪g, d⟫_ℝ + η < f (x + (σ ^ m) • d)) := rfl

@[grind =] theorem isMinimalBacktrackExp_iff {f : E → ℝ} {W σ γ η : ℝ} {x g d : E} {h : ℕ} :
    IsMinimalBacktrackExp f W σ γ η x g d h ↔
      f (x + (σ ^ h) • d) ≤ W + γ * (σ ^ h) * ⟪g, d⟫_ℝ + η ∧
        ∀ m < h, W + γ * (σ ^ m) * ⟪g, d⟫_ℝ + η < f (x + (σ ^ m) • d) := Iff.rfl

/-- Uniqueness of the minimal backtracking exponent `h`. -/
theorem IsMinimalBacktrackExp.unique {f : E → ℝ} {W σ γ η : ℝ} {x g d : E} {h₁ h₂ : ℕ}
    (hh₁ : IsMinimalBacktrackExp f W σ γ η x g d h₁)
    (hh₂ : IsMinimalBacktrackExp f W σ γ η x g d h₂) : h₁ = h₂ := by
  rcases lt_trichotomy h₁ h₂ with hlt | rfl | hgt
  · exact absurd hh₁.1 (not_le.mpr (hh₂.2 h₁ hlt))
  · rfl
  · exact absurd hh₂.1 (not_le.mpr (hh₁.2 h₂ hgt))

/-- For `0 < σ`, any minimal backtracking exponent yields `SatisfiesNonmonotoneStep` at `σ ^ h`. -/
theorem IsMinimalBacktrackExp.satisfiesNonmonotoneStep {f : E → ℝ} {W σ γ η : ℝ} {x g d : E}
    {h : ℕ} (hσ0 : 0 < σ) (hh : IsMinimalBacktrackExp f W σ γ η x g d h) :
    SatisfiesNonmonotoneStep f W γ η x g d (σ ^ h) := ⟨pow_pos hσ0 h, hh.1⟩

/-- Canonical minimal backtracking exponent via `Nat.find` (defaulting to `0` if none exists). -/
@[expose] noncomputable def nonmonotoneBacktrackExp (f : E → ℝ) (W σ γ η : ℝ) (x g d : E) : ℕ := by
  classical
  exact if hex : ∃ h : ℕ, f (x + (σ ^ h) • d) ≤ W + γ * (σ ^ h) * ⟪g, d⟫_ℝ + η
    then Nat.find hex else 0

theorem nonmonotoneBacktrackExp_def (f : E → ℝ) (W σ γ η : ℝ) (x g d : E) :
    nonmonotoneBacktrackExp f W σ γ η x g d = by
      classical
      exact if hex : ∃ h : ℕ, f (x + (σ ^ h) • d) ≤ W + γ * (σ ^ h) * ⟪g, d⟫_ℝ + η
        then Nat.find hex else 0 := rfl

/-- Whenever an acceptable exponent exists, `nonmonotoneBacktrackExp` satisfies
`IsMinimalBacktrackExp`. -/
theorem nonmonotoneBacktrackExp_spec {f : E → ℝ} {W σ γ η : ℝ} {x g d : E}
    (hex : ∃ h : ℕ, f (x + (σ ^ h) • d) ≤ W + γ * (σ ^ h) * ⟪g, d⟫_ℝ + η) :
    IsMinimalBacktrackExp f W σ γ η x g d (nonmonotoneBacktrackExp f W σ γ η x g d) := by
  classical
  simp only [nonmonotoneBacktrackExp_def, hex, ↓reduceDIte]
  exact ⟨Nat.find_spec hex, fun m hm ↦ not_le.mp (Nat.find_min hex hm)⟩

/-- When no acceptable exponent exists, `nonmonotoneBacktrackExp` evaluates to `0`. -/
theorem nonmonotoneBacktrackExp_of_not_exists {f : E → ℝ} {W σ γ η : ℝ} {x g d : E}
    (hnot : ¬ ∃ h : ℕ, f (x + (σ ^ h) • d) ≤ W + γ * (σ ^ h) * ⟪g, d⟫_ℝ + η) :
    nonmonotoneBacktrackExp f W σ γ η x g d = 0 := by
  classical
  simp only [nonmonotoneBacktrackExp_def, hnot, ↓reduceDIte]

/-- Canonical accepted stepsize `σ ^ nonmonotoneBacktrackExp` (defaulting to `1`). -/
@[expose] noncomputable def nonmonotoneBacktrackStep (f : E → ℝ) (W σ γ η : ℝ) (x g d : E) : ℝ :=
  σ ^ nonmonotoneBacktrackExp f W σ γ η x g d

theorem nonmonotoneBacktrackStep_def (f : E → ℝ) (W σ γ η : ℝ) (x g d : E) :
    nonmonotoneBacktrackStep f W σ γ η x g d = σ ^ nonmonotoneBacktrackExp f W σ γ η x g d := rfl

/-- For `0 < σ` and an existing acceptable exponent, `nonmonotoneBacktrackStep` satisfies
`SatisfiesNonmonotoneStep`. -/
theorem nonmonotoneBacktrackStep_spec {f : E → ℝ} {W σ γ η : ℝ} {x g d : E} (hσ0 : 0 < σ)
    (hex : ∃ h : ℕ, f (x + (σ ^ h) • d) ≤ W + γ * (σ ^ h) * ⟪g, d⟫_ℝ + η) :
    SatisfiesNonmonotoneStep f W γ η x g d (nonmonotoneBacktrackStep f W σ γ η x g d) :=
  (nonmonotoneBacktrackExp_spec hex).satisfiesNonmonotoneStep hσ0

/-- When no acceptable exponent exists, `nonmonotoneBacktrackStep` defaults to `1`. -/
theorem nonmonotoneBacktrackStep_of_not_exists {f : E → ℝ} {W σ γ η : ℝ} {x g d : E}
    (hnot : ¬ ∃ h : ℕ, f (x + (σ ^ h) • d) ≤ W + γ * (σ ^ h) * ⟪g, d⟫_ℝ + η) :
    nonmonotoneBacktrackStep f W σ γ η x g d = 1 := by
  rw [nonmonotoneBacktrackStep_def, nonmonotoneBacktrackExp_of_not_exists hnot, pow_zero]

/-- **General backtracking stepsize lower bound**: under `0 < σ`, `0 < L`, `0 ≤ η`, `f x ≤ W`, a
global quadratic Taylor bound, and `IsMinimalBacktrackExp f W σ γ η x g d h`, either `σ ^ h = 1` or
`2 * σ * (γ - 1) / L * (⟪g, d⟫_ℝ / ‖d‖ ^ 2) ≤ σ ^ h`. -/
theorem one_or_ge_of_isMinimalBacktrackExp {f : E → ℝ} {W L σ γ η : ℝ} {x g d : E} {h : ℕ}
    (hσ0 : 0 < σ) (hL : 0 < L) (hη : 0 ≤ η) (hfW : f x ≤ W)
    (hquad : ∀ p, |f (x + p) - f x - ⟪g, p⟫_ℝ| ≤ L / 2 * ‖p‖ ^ 2)
    (hmin : IsMinimalBacktrackExp f W σ γ η x g d h) :
    σ ^ h = 1 ∨ 2 * σ * (γ - 1) / L * (⟪g, d⟫_ℝ / ‖d‖ ^ 2) ≤ σ ^ h := by
  cases h with
  | zero => exact Or.inl (pow_zero σ)
  | succ m =>
    refine Or.inr ?_
    have hfail := hmin.2 m (Nat.lt_succ_self m)
    have hd_ne : d ≠ 0 := fun hd0 ↦ by subst hd0; simp at hfail; linarith
    have hd_sq_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
    have hσm : 0 < σ ^ m := pow_pos hσ0 m
    have hq := (abs_le.mp (hquad ((σ ^ m) • d))).2
    rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg hσm.le, mul_pow] at hq
    have hcomb : (σ ^ m) * ((γ - 1) * ⟪g, d⟫_ℝ) < (σ ^ m) * (L / 2 * σ ^ m * ‖d‖ ^ 2) := by
      nlinarith
    have hmulσ := mul_lt_mul_of_pos_left (lt_of_mul_lt_mul_left hcomb hσm.le) hσ0
    have hrew : σ * (L / 2 * σ ^ m * ‖d‖ ^ 2) = L / 2 * (σ ^ (m + 1) * ‖d‖ ^ 2) := by
      rw [pow_succ]; ring
    rw [hrew] at hmulσ
    rw [div_mul_div_comm, div_le_iff₀ (mul_pos hL hd_sq_pos)]; linarith

/-- Dyadic (`σ = 1 / 2`) specialization of `one_or_ge_of_isMinimalBacktrackExp`. -/
theorem one_or_ge_half_of_isMinimalBacktrackExp {f : E → ℝ} {W L γ η : ℝ} {x g d : E} {h : ℕ}
    (hL : 0 < L) (hη : 0 ≤ η) (hfW : f x ≤ W)
    (hquad : ∀ p, |f (x + p) - f x - ⟪g, p⟫_ℝ| ≤ L / 2 * ‖p‖ ^ 2)
    (hmin : IsMinimalBacktrackExp f W (1 / 2) γ η x g d h) :
    (1 / 2 : ℝ) ^ h = 1 ∨ (γ - 1) / L * (⟪g, d⟫_ℝ / ‖d‖ ^ 2) ≤ (1 / 2 : ℝ) ^ h := by
  simpa [show (2 : ℝ) * (1 / 2) * (γ - 1) = γ - 1 by ring] using
    one_or_ge_of_isMinimalBacktrackExp (by norm_num : (0 : ℝ) < 1 / 2) hL hη hfW hquad hmin

end Backtracking

/-! ### 4. Window quasi-monotonicity, window convergence, and global stationarity -/

section WindowConvergence
variable {E : Type*}

section ScalarWindow

/-- If `0 ≤ η` and `f (x (k + 1)) ≤ windowMax f x M k + η`, then
`windowMax f x M (k + 1) ≤ windowMax f x M k + η`. -/
theorem windowMax_succ_le_add_of_le {f : E → ℝ} {x : ℕ → E} {M k : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (hstep : f (x (k + 1)) ≤ windowMax f x M k + η) :
    windowMax f x M (k + 1) ≤ windowMax f x M k + η :=
  (windowMax_succ_le f x M k).trans (max_le (by linarith) hstep)

/-- Cumulative quasi-monotonicity bound `f (x k) ≤ windowMax f x M k ≤ f (x 0) + ∑_{i < k} η i`. -/
theorem windowMax_le_init_add_sum {f : E → ℝ} {x : ℕ → E} {M : ℕ} {η : ℕ → ℝ} {k : ℕ}
    (hstep : ∀ i < k, windowMax f x M (i + 1) ≤ windowMax f x M i + η i) :
    f (x k) ≤ windowMax f x M k ∧ windowMax f x M k ≤ f (x 0) + ∑ i ∈ Finset.range k, η i := by
  refine ⟨le_windowMax_self f x M k, ?_⟩
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    linarith [ih (fun i hi ↦ hstep i (by omega)), hstep m (Nat.lt_succ_self m)]

/-- **Convergence of nonmonotone window maxima** under lower boundedness and summable slack `η`. -/
theorem exists_tendsto_windowMax_of_bddBelow {f : E → ℝ} {x : ℕ → E} {M : ℕ} {η : ℕ → ℝ} {C : ℝ}
    (hC : ∀ k, C ≤ f (x k)) (hstep : ∀ k, windowMax f x M (k + 1) ≤ windowMax f x M k + η k)
    (hη_nn : ∀ k, 0 ≤ η k) (hη_sum : Summable η) :
    ∃ W_star : ℝ, Tendsto (windowMax f x M) atTop (𝓝 W_star) := by
  let V : ℕ → ℝ := fun k ↦ windowMax f x M k - ∑ i ∈ Finset.range k, η i
  have hV_anti : Antitone V := antitone_nat_of_succ_le fun k ↦ by
    dsimp only [V]; rw [Finset.sum_range_succ]; linarith [hstep k]
  have hV_bdd : BddBelow (Set.range V) := ⟨C - ∑' i, η i, by
    rintro _ ⟨k, rfl⟩; dsimp only [V]
    linarith [(hC k).trans (le_windowMax_self f x M k),
      hη_sum.sum_le_tsum (Finset.range k) fun i _ ↦ hη_nn i]⟩
  refine ⟨(⨅ k, V k) + ∑' i, η i, ?_⟩
  have heq : windowMax f x M = fun k ↦ V k + ∑ i ∈ Finset.range k, η i := by
    ext k; dsimp only [V]; ring
  rw [heq]; exact (tendsto_atTop_ciInf hV_anti hV_bdd).add hη_sum.hasSum.tendsto_sum_nat

/-- **Telescoping summability** of `k ↦ windowMax f x M k - windowMax f x M (k + 1) + η k`. -/
theorem summable_windowMax_sub_succ_add_eta {f : E → ℝ} {x : ℕ → E} {M : ℕ} {η : ℕ → ℝ} {C : ℝ}
    (hC : ∀ k, C ≤ f (x k)) (hstep : ∀ k, windowMax f x M (k + 1) ≤ windowMax f x M k + η k)
    (hη_nn : ∀ k, 0 ≤ η k) (hη_sum : Summable η) :
    Summable (fun k ↦ windowMax f x M k - windowMax f x M (k + 1) + η k) := by
  let V : ℕ → ℝ := fun k ↦ windowMax f x M k - ∑ i ∈ Finset.range k, η i
  refine summable_of_sum_range_le (c := V 0 - (C - ∑' i, η i)) (fun k ↦ by linarith [hstep k]) ?_
  intro N
  have hrew : ∀ k, windowMax f x M k - windowMax f x M (k + 1) + η k = V k - V (k + 1) :=
    fun k ↦ by dsimp only [V]; rw [Finset.sum_range_succ]; ring
  simp_rw [hrew]
  have htel : ∑ k ∈ Finset.range N, (V k - V (k + 1)) = V 0 - V N := by
    simpa only [neg_sub] using (Finset.sum_range_sub' V N)
  rw [htel]; dsimp only [V]
  linarith [(hC N).trans (le_windowMax_self f x M N),
    hη_sum.sum_le_tsum (Finset.range N) fun i _ ↦ hη_nn i]

end ScalarWindow

section NormedLiminf
variable [NormedAddCommGroup E]

private lemma liminf_norm_zero_and_bounds_of_freq_lt {g : ℕ → E} {B : ℝ}
    (hu_le : ∀ k, ‖g k‖ ≤ B) (hfreq : ∀ δ > 0, ∀ N : ℕ, ∃ k ≥ N, ‖g k‖ < δ) :
    (IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ‖g k‖) ∧
        IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖g k‖)) ∧
      liminf (fun k ↦ ‖g k‖) atTop = 0 ∧ liminf (fun k ↦ (‖g k‖₊ : ℝ≥0∞)) atTop = 0 := by
  have hbdd_le : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ‖g k‖) :=
    ⟨B, eventually_map.mpr (Eventually.of_forall hu_le)⟩
  have hcobdd_ge : IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖g k‖) := hbdd_le.isCobounded_ge
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ ‖g k‖) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun k ↦ norm_nonneg (g k))⟩
  have hliminf_real : liminf (fun k ↦ ‖g k‖) atTop = 0 := by
    refine le_antisymm ?_ (le_liminf_of_le hcobdd_ge (Eventually.of_forall fun k ↦ norm_nonneg _))
    rw [liminf_le_iff hcobdd_ge hbdd_ge]; exact fun y hy ↦ frequently_atTop.mpr (hfreq y hy)
  have hliminf_enn : liminf (fun k ↦ (‖g k‖₊ : ℝ≥0∞)) atTop = 0 := by
    refine le_antisymm ?_ bot_le
    rw [liminf_le_iff]; intro y hy; rw [frequently_atTop]; intro N
    by_cases hy_top : y = ⊤
    · subst hy_top; exact ⟨N, le_rfl, ENNReal.coe_lt_top⟩
    · set y₀ : ℝ≥0 := y.toNNReal
      have hy_coe : (y₀ : ℝ≥0∞) = y := ENNReal.coe_toNNReal hy_top
      have hy₀_pos : (0 : ℝ) < y₀ := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp (by rwa [hy_coe]))
      obtain ⟨k, hkN, hku⟩ := hfreq (y₀ : ℝ) hy₀_pos N
      exact ⟨k, hkN, by rw [← hy_coe]; exact ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp hku)⟩
  exact ⟨⟨hbdd_le, hcobdd_ge⟩, hliminf_real, hliminf_enn⟩

section InnerWindow
variable [InnerProductSpace ℝ E]

/-- **Window quasi-monotonicity** for descent steps (`0 ≤ γ`, `0 ≤ α`, `⟪g, d⟫_ℝ ≤ 0`, `0 ≤ η`). -/
theorem windowMax_succ_le_add_eta {f : E → ℝ} {x : ℕ → E} {M k : ℕ} {γ α η : ℝ} {g d : E}
    (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hgd : ⟪g, d⟫_ℝ ≤ 0) (hη : 0 ≤ η)
    (harm : f (x (k + 1)) ≤ windowMax f x M k + γ * α * ⟪g, d⟫_ℝ + η) :
    windowMax f x M (k + 1) ≤ windowMax f x M k + η :=
  windowMax_succ_le_add_of_le hη
    (by linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hγ hα) hgd])

/-- **Monotone (`M = 0`) summability** of `k ↦ -γ * α k * ⟪g k, d k⟫_ℝ`. -/
theorem summable_neg_descent_of_memory_zero {f : E → ℝ} {x g d : ℕ → E} {α η : ℕ → ℝ}
    {C γ : ℝ} (hC : ∀ k, C ≤ f (x k)) (hγ : 0 ≤ γ) (hα : ∀ k, 0 ≤ α k)
    (hgd : ∀ k, ⟪g k, d k⟫_ℝ ≤ 0) (hη_nn : ∀ k, 0 ≤ η k) (hη_sum : Summable η)
    (harm : ∀ k, f (x (k + 1)) ≤ windowMax f x 0 k + γ * α k * ⟪g k, d k⟫_ℝ + η k) :
    Summable (fun k ↦ -γ * α k * ⟪g k, d k⟫_ℝ) := by
  have hstep : ∀ k, windowMax f x 0 (k + 1) ≤ windowMax f x 0 k + η k := fun k ↦
    windowMax_succ_le_add_eta hγ (hα k) (hgd k) (hη_nn k) (harm k)
  refine (summable_windowMax_sub_succ_add_eta hC hstep hη_nn hη_sum).of_nonneg_of_le
    (fun k ↦ by linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hγ (hα k)) (hgd k)])
    fun k ↦ by have hk := harm k; simp only [windowMax_zero_left] at hk ⊢; linarith

/-- **Global nonmonotone stationarity theorem (`fullWindowMax` tail form)**: for globally
subdifferentiable `f` with `L`-Lipschitz subdifferential (`0 < L`) bounded below on
`{z | f z ≤ f (x 0)}`, summable `η ≥ 0`, angle-conditioned bounded directions `d k`, and minimal
backtracking updates against `fullWindowMax f x M k` for `k ≥ M`, `‖g k‖` is bounded above and
`liminf_{k → ∞} ‖g k‖ = 0` in both `ℝ` and `ℝ≥0∞`. -/
theorem liminf_norm_subgrad_eq_zero_of_fullWindowMax_backtrack
    {f : E → ℝ} {x g d : ℕ → E} {η : ℕ → ℝ} {h : ℕ → ℕ} {M : ℕ} {L C σ γ μ ν ε : ℝ}
    (hsub : IsSubdifferentiableOn Set.univ f) (hL : HasLipschitzSubdiff L f) (hL_pos : 0 < L)
    (hC : ∀ z, f z ≤ f (x 0) → C ≤ f z) (hσ0 : 0 < σ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hη_nn : ∀ k, 0 ≤ η k) (hη_sum : Summable η) (hg : ∀ k, g k ∈ hilbertSubdiff f (x k))
    (hμ : 0 < μ) (hν : 0 < ν) (hε : 0 < ε) (hd_norm : ∀ k, μ * ‖g k‖ ≤ ‖d k‖ ∧ ‖d k‖ ≤ ν)
    (hd_angle : ∀ k, ⟪d k, g k⟫_ℝ ≤ -ε * (‖d k‖ * ‖g k‖))
    (hx_step : ∀ k ≥ M, x (k + 1) = x k + (σ ^ h k) • d k)
    (hmin : ∀ k ≥ M, IsMinimalBacktrackExp f (fullWindowMax f x M k) σ γ (η k) (x k) (g k) (d k)
      (h k)) :
    (IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ‖g k‖) ∧
        IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖g k‖)) ∧
      liminf (fun k ↦ ‖g k‖) atTop = 0 ∧ liminf (fun k ↦ (‖g k‖₊ : ℝ≥0∞)) atTop = 0 ∧
      ∀ δ > 0, ∀ N : ℕ, ∃ k ≥ N, ‖g k‖ < δ := by
  have hfreq : ∀ δ > 0, ∀ N : ℕ, ∃ k ≥ N, ‖g k‖ < δ := by
    intro δ hδ N₀; by_contra! hge
    set α_min : ℝ := min 1 (2 * σ * (1 - γ) * ε * δ / (L * ν))
    set c : ℝ := (1 / 2) * γ * α_min * ε * μ * δ ^ 2
    have hc_pos : 0 < c := by positivity
    obtain ⟨N₁, hN₁⟩ :=
      eventually_atTop.mp (hη_sum.tendsto_atTop_zero.eventually (Iio_mem_nhds hc_pos))
    set K₀ : ℕ := max (max N₀ M) N₁
    have hstep_dec : ∀ k ≥ K₀, f (x (k + 1)) ≤ fullWindowMax f x M k - c := fun k hk ↦ by
      have hkN₀ : N₀ ≤ k := (le_max_left N₀ M).trans ((le_max_left _ _).trans hk)
      have hkM : M ≤ k := (le_max_right N₀ M).trans ((le_max_left _ _).trans hk)
      have hkN₁ : N₁ ≤ k := (le_max_right _ _).trans hk
      have hg_ge : δ ≤ ‖g k‖ := hge k hkN₀
      have hd_ge : μ * δ ≤ ‖d k‖ := (mul_le_mul_of_nonneg_left hg_ge hμ.le).trans (hd_norm k).1
      have hd_pos : 0 < ‖d k‖ := (mul_pos hμ hδ).trans_le hd_ge
      have hgd_le : ⟪g k, d k⟫_ℝ ≤ -ε * (‖d k‖ * ‖g k‖) := by
        rw [real_inner_comm]; exact hd_angle k
      have hneg_gd_ge : ε * μ * δ ^ 2 ≤ -⟪g k, d k⟫_ℝ := by
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul hd_ge hg_ge hδ.le (norm_nonneg _)) hε.le
        nlinarith
      have hor := one_or_ge_of_isMinimalBacktrackExp hσ0 hL_pos (hη_nn k)
        (le_fullWindowMax_self f x M k)
        (abs_sub_sub_inner_le_of_isSubdifferentiable_of_hasLipschitzSubdiff hsub hL (hg k))
        (hmin k hkM)
      have hα_ge : α_min ≤ σ ^ h k := by
        rcases hor with hone | hlow
        · rw [hone]; exact min_le_left _ _
        · refine (min_le_right _ _).trans (le_trans ?_ hlow)
          have hfrac : ε * δ / ν ≤ -⟪g k, d k⟫_ℝ / ‖d k‖ ^ 2 := by
            rw [div_le_div_iff₀ hν (sq_pos_of_pos hd_pos)]
            have h1 := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hg_ge hd_pos.le) hε.le
            have hnn_gd : 0 ≤ -⟪g k, d k⟫_ℝ := by
              linarith [mul_pos (mul_pos hε hμ) (sq_pos_of_pos hδ)]
            nlinarith [mul_le_mul_of_nonneg_left (hd_norm k).2 hnn_gd]
          have hscale := mul_le_mul_of_nonneg_left hfrac
            (show 0 ≤ 2 * σ * (1 - γ) / L by positivity)
          exact (by ring : 2 * σ * (1 - γ) * ε * δ / (L * ν) =
            (2 * σ * (1 - γ) / L) * (ε * δ / ν)).trans_le (hscale.trans_eq (by ring))
      have harm_k := (hmin k hkM).1; rw [← hx_step k hkM] at harm_k
      have hηk : η k < c := hN₁ k hkN₁
      have h1 : α_min * (ε * μ * δ ^ 2) ≤ (σ ^ h k) * (-⟪g k, d k⟫_ℝ) :=
        mul_le_mul hα_ge hneg_gd_ge (by positivity) (pow_nonneg hσ0.le _)
      have h2 := mul_le_mul_of_nonneg_left h1 hγ0.le
      dsimp only [c] at hηk ⊢; linarith
    have hiter : ∀ m : ℕ,
        fullWindowMax f x M (K₀ + m * (M + 1)) ≤ fullWindowMax f x M K₀ - (m : ℝ) * c := by
      intro m; induction m with
      | zero => simp
      | succ r ih =>
        have hblk := fullWindowMax_add_block_le (K := K₀ + r * (M + 1)) hc_pos.le
          fun k hk1 _ ↦ hstep_dec k (by omega)
        rw [show K₀ + (r + 1) * (M + 1) = (K₀ + r * (M + 1)) + M + 1 by ring, Nat.cast_add,
          Nat.cast_one]; linarith
    obtain ⟨m, hm⟩ := exists_nat_gt ((fullWindowMax f x M K₀ - C) / c)
    have hlow_m : C ≤ fullWindowMax f x M (K₀ + m * (M + 1)) :=
      (forall_ge_of_sublevel_ge hC _).trans (le_fullWindowMax_self f x M _)
    linarith [hiter m, (div_lt_iff₀ hc_pos).mp hm]
  have hu_le : ∀ k, ‖g k‖ ≤ ν / μ := fun k ↦
    (le_div_iff₀' hμ).mpr ((hd_norm k).1.trans (hd_norm k).2)
  have hlims := liminf_norm_zero_and_bounds_of_freq_lt hu_le hfreq
  exact ⟨hlims.1, hlims.2.1, hlims.2.2, hfreq⟩

/-- **Global nonmonotone stationarity theorem (`windowMax` form)**: global stationarity
`liminf_{k → ∞} ‖g k‖ = 0` for trajectories driven by minimal backtracking against
`windowMax f x M k`. -/
theorem liminf_norm_subgrad_eq_zero_of_nonmonotone_backtrack
    {f : E → ℝ} {x g d : ℕ → E} {η : ℕ → ℝ} {h : ℕ → ℕ} {M : ℕ} {L C σ γ μ ν ε : ℝ}
    (hsub : IsSubdifferentiableOn Set.univ f) (hL : HasLipschitzSubdiff L f) (hL_pos : 0 < L)
    (hC : ∀ z, f z ≤ f (x 0) → C ≤ f z) (hσ0 : 0 < σ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hη_nn : ∀ k, 0 ≤ η k) (hη_sum : Summable η) (hg : ∀ k, g k ∈ hilbertSubdiff f (x k))
    (hμ : 0 < μ) (hν : 0 < ν) (hε : 0 < ε) (hd_norm : ∀ k, μ * ‖g k‖ ≤ ‖d k‖ ∧ ‖d k‖ ≤ ν)
    (hd_angle : ∀ k, ⟪d k, g k⟫_ℝ ≤ -ε * (‖d k‖ * ‖g k‖))
    (hx_step : ∀ k, x (k + 1) = x k + (σ ^ h k) • d k)
    (hmin : ∀ k, IsMinimalBacktrackExp f (windowMax f x M k) σ γ (η k) (x k) (g k) (d k) (h k)) :
    (IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ‖g k‖) ∧
        IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖g k‖)) ∧
      liminf (fun k ↦ ‖g k‖) atTop = 0 ∧ liminf (fun k ↦ (‖g k‖₊ : ℝ≥0∞)) atTop = 0 ∧
      ∀ δ > 0, ∀ N : ℕ, ∃ k ≥ N, ‖g k‖ < δ :=
  liminf_norm_subgrad_eq_zero_of_fullWindowMax_backtrack hsub hL hL_pos hC hσ0 hγ0 hγ1 hη_nn
    hη_sum hg hμ hν hε hd_norm hd_angle (fun k _ ↦ hx_step k) fun k hk ↦ by
      rw [← windowMax_eq_fullWindowMax_of_le f x hk]; exact hmin k

/-- Algorithmic specialization of `liminf_norm_subgrad_eq_zero_of_nonmonotone_backtrack` to
trajectories generated directly by `nonmonotoneBacktrackStep` with `0 < σ < 1` and `0 < η k`. -/
theorem liminf_norm_subgrad_eq_zero_of_nonmonotoneBacktrackStep
    {f : E → ℝ} {x g d : ℕ → E} {η : ℕ → ℝ} {M : ℕ} {L C σ γ μ ν ε : ℝ}
    (hsub : IsSubdifferentiableOn Set.univ f) (hL : HasLipschitzSubdiff L f) (hL_pos : 0 < L)
    (hC : ∀ z, f z ≤ f (x 0) → C ≤ f z) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hη_pos : ∀ k, 0 < η k) (hη_sum : Summable η)
    (hg : ∀ k, g k ∈ hilbertSubdiff f (x k))
    (hμ : 0 < μ) (hν : 0 < ν) (hε : 0 < ε) (hd_norm : ∀ k, μ * ‖g k‖ ≤ ‖d k‖ ∧ ‖d k‖ ≤ ν)
    (hd_angle : ∀ k, ⟪d k, g k⟫_ℝ ≤ -ε * (‖d k‖ * ‖g k‖))
    (hx_step : ∀ k, x (k + 1) = x k +
      nonmonotoneBacktrackStep f (windowMax f x M k) σ γ (η k) (x k) (g k) (d k) • d k) :
    (IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ‖g k‖) ∧
        IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖g k‖)) ∧
      liminf (fun k ↦ ‖g k‖) atTop = 0 ∧ liminf (fun k ↦ (‖g k‖₊ : ℝ≥0∞)) atTop = 0 ∧
      ∀ δ > 0, ∀ N : ℕ, ∃ k ≥ N, ‖g k‖ < δ := by
  have hsmooth : TauCeti.HasLipschitzGrad L f (fun z ↦ (hsub z (mem_univ z)).choose) :=
    hasLipschitzGrad_of_isSubdifferentiable_of_hasLipschitzSubdiff hsub hL
      fun z ↦ (hsub z (mem_univ z)).choose_spec
  refine liminf_norm_subgrad_eq_zero_of_nonmonotone_backtrack
    (h := fun k ↦ nonmonotoneBacktrackExp f (windowMax f x M k) σ γ (η k) (x k) (g k) (d k))
    hsub hL hL_pos hC hσ0 hγ0 hγ1 (fun k ↦ (hη_pos k).le) hη_sum hg hμ hν hε hd_norm hd_angle
    hx_step fun k ↦ nonmonotoneBacktrackExp_spec ?_
  obtain ⟨m, hm⟩ := exists_pow_satisfiesNonmonotoneStep_of_continuousAt
    (W := windowMax f x M k) (γ := γ) (g := g k) (d := d k) hσ0 hσ1
    (le_windowMax_self f x M k) hsmooth.continuous.continuousAt (hη_pos k)
  exact ⟨m, hm.2⟩

end InnerWindow
end NormedLiminf
end WindowConvergence

/-! ### 5. Sharpness counterexample: non-summability of raw window drops for `M = 1` -/

section SharpnessCounterexample

private noncomputable def quadLevelSeq (m : ℕ) : ℝ := 1 / 4 + 1 / (4 * ((m : ℝ) + 1))

private noncomputable def quadValleySeq (m : ℕ) : ℝ := 1 / (16 * ((m : ℝ) + 1) * ((m : ℝ) + 2))

private noncomputable def quadScalarSeq (k : ℕ) : ℝ :=
  if k % 2 = 0 then (-1 : ℝ) ^ (k / 2) * Real.sqrt (2 * quadLevelSeq (k / 2))
  else (-1 : ℝ) ^ (k / 2) * quadValleySeq (k / 2)

private lemma quadScalarSeq_even (m : ℕ) :
    quadScalarSeq (2 * m) = (-1 : ℝ) ^ m * Real.sqrt (2 * quadLevelSeq m) := by
  simp [quadScalarSeq, show (2 * m) % 2 = 0 by omega, show (2 * m) / 2 = m by omega]

private lemma quadScalarSeq_odd (m : ℕ) :
    quadScalarSeq (2 * m + 1) = (-1 : ℝ) ^ m * quadValleySeq m := by
  simp [quadScalarSeq, show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega]

private lemma abs_neg_one_pow_mul (m : ℕ) (r : ℝ) : |(-1 : ℝ) ^ m * r| = |r| := by
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

private lemma neg_one_pow_mul_mul (m : ℕ) (a b : ℝ) :
    ((-1 : ℝ) ^ m * a) * ((-1 : ℝ) ^ m * b) = a * b := by
  have hsq : ((-1 : ℝ) ^ m) ^ 2 = 1 := by simp [← pow_mul]
  calc ((-1 : ℝ) ^ m * a) * ((-1 : ℝ) ^ m * b) = ((-1 : ℝ) ^ m) ^ 2 * (a * b) := by ring
    _ = a * b := by rw [hsq, one_mul]

private lemma quadLevelSeq_bounds (m : ℕ) :
    1 / 4 < quadLevelSeq m ∧ quadLevelSeq m ≤ 1 / 2 := by
  dsimp only [quadLevelSeq]
  have hpos : 0 < 1 / (4 * ((m : ℝ) + 1)) := by positivity
  have hle : 1 / (4 * ((m : ℝ) + 1)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  exact ⟨by linarith, by linarith⟩

private lemma quadValleySeq_bounds (m : ℕ) :
    0 < quadValleySeq m ∧ quadValleySeq m ≤ 1 / 32 := by
  dsimp only [quadValleySeq]
  exact ⟨by positivity, by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith⟩

private lemma quadLevelSeq_sub_succ (m : ℕ) :
    quadLevelSeq m - quadLevelSeq (m + 1) = 4 * quadValleySeq m := by
  dsimp only [quadLevelSeq, quadValleySeq]; push_cast
  have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
  have h2' : (m : ℝ) + 2 ≠ 0 := by positivity
  field_simp; ring

private lemma sqrt_two_quadLevelSeq_bounds (m : ℕ) :
    1 / 2 < Real.sqrt (2 * quadLevelSeq m) ∧ Real.sqrt (2 * quadLevelSeq m) ≤ 1 := by
  obtain ⟨hgt, hle⟩ := quadLevelSeq_bounds m
  exact ⟨by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            exact Real.sqrt_lt_sqrt (by norm_num) (by linarith),
    by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)⟩

private lemma ne_zero_and_div_abs_eq_neg_one {a b : ℝ} (hneg : a * b < 0) :
    |b| ≠ 0 ∧ |a| ≠ 0 ∧ a * b / (|a| * |b|) = -1 := by
  have hab : a * b ≠ 0 := hneg.ne
  have ha : |a| ≠ 0 := abs_ne_zero.mpr (left_ne_zero_of_mul hab)
  have hb : |b| ≠ 0 := abs_ne_zero.mpr (right_ne_zero_of_mul hab)
  exact ⟨hb, ha, by rw [div_eq_iff (mul_ne_zero ha hb), ← abs_mul, abs_of_neg hneg]; ring⟩

private lemma quadScalarSeq_step_estimates (k : ℕ) :
    (1 / 2) * (quadScalarSeq (k + 1)) ^ 2 ≤ quadLevelSeq (k / 2) +
        (1 / 4) * ((quadScalarSeq (k + 1) - quadScalarSeq k) * quadScalarSeq k) ∧
      ((1 / 2) * |quadScalarSeq k| ≤ |quadScalarSeq (k + 1) - quadScalarSeq k| ∧
        |quadScalarSeq (k + 1) - quadScalarSeq k| ≤ 2) ∧
      (quadScalarSeq (k + 1) - quadScalarSeq k) * quadScalarSeq k < 0 := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · obtain ⟨hA_gt, _⟩ := quadLevelSeq_bounds m
    obtain ⟨hS_gt, hS_le⟩ := sqrt_two_quadLevelSeq_bounds m
    obtain ⟨hδ_pos, hδ_le⟩ := quadValleySeq_bounds m
    have hdiff_eq : quadScalarSeq (2 * m + 1) - quadScalarSeq (2 * m) =
        (-1 : ℝ) ^ m * (quadValleySeq m - Real.sqrt (2 * quadLevelSeq m)) := by
      rw [quadScalarSeq_even, quadScalarSeq_odd]; ring
    have habs_x : |quadScalarSeq (2 * m)| = Real.sqrt (2 * quadLevelSeq m) := by
      rw [quadScalarSeq_even, abs_neg_one_pow_mul, abs_of_pos (by linarith)]
    have habs_d : |quadScalarSeq (2 * m + 1) - quadScalarSeq (2 * m)| =
        Real.sqrt (2 * quadLevelSeq m) - quadValleySeq m := by
      rw [hdiff_eq, abs_neg_one_pow_mul, abs_of_neg (by linarith), neg_sub]
    have hprod_eq : (quadScalarSeq (2 * m + 1) - quadScalarSeq (2 * m)) * quadScalarSeq (2 * m) =
        (quadValleySeq m - Real.sqrt (2 * quadLevelSeq m)) * Real.sqrt (2 * quadLevelSeq m) := by
      rw [hdiff_eq, quadScalarSeq_even, neg_one_pow_mul_mul]
    have hsq_S := Real.sq_sqrt (show 0 ≤ 2 * quadLevelSeq m by linarith)
    refine ⟨?_, ⟨by linarith, by linarith⟩, ?_⟩
    · rw [hprod_eq, quadScalarSeq_odd, sq, neg_one_pow_mul_mul, ← sq,
        show (2 * m) / 2 = m by omega]
      nlinarith [show (1 / 2) * (quadValleySeq m) ^ 2 ≤ 1 / 2048 by nlinarith]
    · rw [hprod_eq]; exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
  · obtain ⟨hA1_gt, _⟩ := quadLevelSeq_bounds (m + 1)
    obtain ⟨hS_gt, hS_le⟩ := sqrt_two_quadLevelSeq_bounds (m + 1)
    obtain ⟨hδ_pos, hδ_le⟩ := quadValleySeq_bounds m
    have hs2 : quadScalarSeq (2 * m + 1 + 1) =
        (-1 : ℝ) ^ m * (-Real.sqrt (2 * quadLevelSeq (m + 1))) := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, quadScalarSeq_even, pow_succ]; ring
    have hdiff_eq : quadScalarSeq (2 * m + 1 + 1) - quadScalarSeq (2 * m + 1) =
        (-1 : ℝ) ^ m * (-(Real.sqrt (2 * quadLevelSeq (m + 1)) + quadValleySeq m)) := by
      rw [hs2, quadScalarSeq_odd]; ring
    have habs_x : |quadScalarSeq (2 * m + 1)| = quadValleySeq m := by
      rw [quadScalarSeq_odd, abs_neg_one_pow_mul, abs_of_pos hδ_pos]
    have habs_d : |quadScalarSeq (2 * m + 1 + 1) - quadScalarSeq (2 * m + 1)| =
        Real.sqrt (2 * quadLevelSeq (m + 1)) + quadValleySeq m := by
      rw [hdiff_eq, abs_neg_one_pow_mul, abs_neg, abs_of_pos (by linarith)]
    have hprod_eq : (quadScalarSeq (2 * m + 1 + 1) - quadScalarSeq (2 * m + 1)) *
        quadScalarSeq (2 * m + 1) =
        -(Real.sqrt (2 * quadLevelSeq (m + 1)) + quadValleySeq m) * quadValleySeq m := by
      rw [hdiff_eq, quadScalarSeq_odd, neg_one_pow_mul_mul]
    have hsq_2 : (1 / 2) * (quadScalarSeq (2 * m + 1 + 1)) ^ 2 = quadLevelSeq (m + 1) := by
      rw [hs2, sq, neg_one_pow_mul_mul, neg_mul_neg, ← sq, Real.sq_sqrt (by linarith)]; ring
    refine ⟨?_, ⟨by linarith, by linarith⟩, by rw [hprod_eq]; nlinarith⟩
    rw [hsq_2, show (2 * m + 1) / 2 = m by omega, hprod_eq]
    nlinarith [quadLevelSeq_sub_succ m]

/-- **Sharpness counterexample for `M ≥ 1` non-telescoping window drops**: on
`EuclideanSpace ℝ (Fin 1)` with `f z = (1 / 2) * ‖z‖ ^ 2`, `M = 1`, `σ = 1 / 2`, and `γ = 1 / 4`,
for every nonnegative summable `η : ℕ → ℝ`, there exist explicit nonzero sequences `x, d` starting
at `‖x 0‖ = 1` inside `{z | f z ≤ f (x 0)}` with unit-step minimal backtracking (`h_k = 0`) at
every step, `(1 / 2) * ‖x k‖ ≤ ‖d k‖ ≤ 2`, `⟪d k, x k⟫_ℝ / (‖d k‖ * ‖x k‖) = -1`, summable shifted
window increments, and nonnegative yet non-summable raw window drops. -/
theorem exists_quad_nonmonotone_not_summable_window_drop
    {η : ℕ → ℝ} (hη_nn : ∀ k, 0 ≤ η k) (hη_sum : Summable η) :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (1 / 2) * ‖z‖ ^ 2
    ∃ x d : ℕ → EuclideanSpace ℝ (Fin 1),
      ‖x 0‖ = 1 ∧ (∀ k, f (x k) ≤ f (x 0)) ∧ (∀ k, x (k + 1) = x k + d k) ∧
      (∀ k, IsMinimalBacktrackExp f (windowMax f x 1 k) (1 / 2) (1 / 4) (η k) (x k) (x k) (d k)
        0) ∧
      (∀ k, (1 / 2) * ‖x k‖ ≤ ‖d k‖ ∧ ‖d k‖ ≤ 2) ∧ (∀ k, x k ≠ 0 ∧ d k ≠ 0) ∧
      (∀ k, ⟪d k, x k⟫_ℝ / (‖d k‖ * ‖x k‖) = -1) ∧
      Summable (fun k ↦ windowMax f x 1 k - windowMax f x 1 (k + 1) + η k) ∧
      (∀ k, 0 ≤ windowMax f x 1 k - f (x (k + 1))) ∧
      (∀ k, 0 ≤ fullWindowMax f x 1 (k + 1) - f (x (k + 2))) ∧
      ¬ Summable (fun k ↦ windowMax f x 1 k - f (x (k + 1))) ∧
      ¬ Summable (fun k ↦ fullWindowMax f x 1 (k + 1) - f (x (k + 2))) := by
  intro f
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ quadScalarSeq k • e₀
  let d : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ (quadScalarSeq (k + 1) - quadScalarSeq k) • e₀
  have hnorm_smul : ∀ c : ℝ, ‖c • e₀‖ = |c| := fun c ↦ by
    rw [norm_smul, Real.norm_eq_abs, he₀, mul_one]
  have hinner_smul : ∀ a b : ℝ, ⟪a • e₀, b • e₀⟫_ℝ = a * b := fun a b ↦ by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he₀]; ring
  have hf_val : ∀ k, f (x k) = (1 / 2) * (quadScalarSeq k) ^ 2 := fun k ↦ by
    dsimp only [f, x]; rw [hnorm_smul, sq_abs]
  have hf_even : ∀ m, f (x (2 * m)) = quadLevelSeq m := fun m ↦ by
    rw [hf_val, quadScalarSeq_even, sq, neg_one_pow_mul_mul, ← sq,
      Real.sq_sqrt (by linarith [(quadLevelSeq_bounds m).1])]; ring
  have hf_odd_ub : ∀ m, f (x (2 * m + 1)) ≤ 1 / 2048 := fun m ↦ by
    rw [hf_val, quadScalarSeq_odd, sq, neg_one_pow_mul_mul, ← sq]
    obtain ⟨hpos, hle⟩ := quadValleySeq_bounds m; nlinarith
  have hW_val : ∀ k, windowMax f x 1 k = quadLevelSeq (k / 2) := by
    intro k; rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rcases eq_or_ne m 0 with rfl | _
      · simp [hf_even 0]
      · rw [show (2 * m) / 2 = m by omega]
        refine le_antisymm (windowMax_le_iff.mpr fun j hj ↦ ?_)
          (by simpa [hf_even m] using le_windowMax_self f x 1 (2 * m))
        rcases eq_or_lt_of_le (hj.trans (min_le_right _ _)) with rfl | hj0
        · rw [show 2 * m - 1 = 2 * (m - 1) + 1 by omega]
          linarith [hf_odd_ub (m - 1), (quadLevelSeq_bounds m).1]
        · obtain rfl : j = 0 := by omega
          simp [hf_even m]
    · rw [show (2 * m + 1) / 2 = m by omega]
      refine le_antisymm (windowMax_le_iff.mpr fun j hj ↦ ?_)
        (by simpa [hf_even m] using
          le_windowMax_of_le f x (M := 1) (k := 2 * m + 1) (j := 1) (by omega))
      rcases eq_or_lt_of_le (hj.trans (min_le_right _ _)) with rfl | hj0
      · simp [hf_even m]
      · obtain rfl : j = 0 := by omega
        linarith [show f (x (2 * m + 1 - 0)) = f (x (2 * m + 1)) from rfl,
          hf_odd_ub m, (quadLevelSeq_bounds m).1]
  have hx0_norm : ‖x 0‖ = 1 := by
    dsimp only [x]
    rw [show (0 : ℕ) = 2 * 0 from rfl, quadScalarSeq_even, hnorm_smul, abs_neg_one_pow_mul]
    norm_num [quadLevelSeq]
  have hf0 : f (x 0) = 1 / 2 := by dsimp only [f]; rw [hx0_norm]; norm_num
  have hsublevel : ∀ k, f (x k) ≤ f (x 0) := fun k ↦ by
    rw [hf0]; rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rw [hf_even]; exact (quadLevelSeq_bounds m).2
    · linarith [hf_odd_ub m]
  have hstep_vec : ∀ k, x (k + 1) = x k + d k := fun k ↦ by
    dsimp only [x, d]; rw [← add_smul, add_sub_cancel]
  have harm_all : ∀ k, f (x (k + 1)) ≤ windowMax f x 1 k + (1 / 4) * ⟪x k, d k⟫_ℝ + η k :=
    fun k ↦ by
      rw [hf_val (k + 1), hW_val k]; dsimp only [x, d]
      rw [hinner_smul, mul_comm (quadScalarSeq k)]
      linarith [(quadScalarSeq_step_estimates k).1, hη_nn k]
  have hdrop_nn : ∀ k, 0 ≤ windowMax f x 1 k - f (x (k + 1)) := fun k ↦ by
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rw [hW_val, show (2 * m) / 2 = m by omega]; linarith [hf_odd_ub m, (quadLevelSeq_bounds m).1]
    · rw [hW_val, show (2 * m + 1) / 2 = m by omega, show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
        hf_even (m + 1), quadLevelSeq_sub_succ m]; linarith [(quadValleySeq_bounds m).1]
  have hfull_eq : ∀ k, fullWindowMax f x 1 (k + 1) - f (x (k + 2)) =
      windowMax f x 1 (k + 1) - f (x (k + 1 + 1)) := fun k ↦ by
    rw [windowMax_eq_fullWindowMax_of_le f x (by omega)]
  have hnot_sum_win : ¬ Summable (fun k ↦ windowMax f x 1 k - f (x (k + 1))) := fun hsum ↦ by
    have h18 : (0 : ℝ) < 1 / 8 := by norm_num
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hsum.tendsto_atTop_zero.eventually (Iio_mem_nhds h18))
    have hlt : windowMax f x 1 (2 * N) - f (x (2 * N + 1)) < 1 / 8 := hN (2 * N) (by omega)
    rw [hW_val, show (2 * N) / 2 = N by omega] at hlt
    linarith [hf_odd_ub N, (quadLevelSeq_bounds N).1]
  refine ⟨x, d, hx0_norm, hsublevel, hstep_vec, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_,
    ?_, hdrop_nn, fun k ↦ by rw [hfull_eq]; exact hdrop_nn (k + 1), hnot_sum_win, fun hsum ↦
      hnot_sum_win ((summable_nat_add_iff (f := fun n ↦ windowMax f x 1 n - f (x (n + 1))) 1).mp
        (by simpa only [hfull_eq] using hsum))⟩
  · rw [isMinimalBacktrackExp_iff, pow_zero, one_smul, mul_one, ← hstep_vec k]
    exact ⟨harm_all k, fun m hm ↦ absurd hm (Nat.not_lt_zero m)⟩
  · dsimp only [x, d]; rw [hnorm_smul, hnorm_smul]; exact (quadScalarSeq_step_estimates k).2.1
  · obtain ⟨hx_ne, hd_ne, _⟩ := ne_zero_and_div_abs_eq_neg_one (quadScalarSeq_step_estimates k).2.2
    exact ⟨by rw [← norm_ne_zero_iff]; dsimp only [x]; rwa [hnorm_smul],
      by rw [← norm_ne_zero_iff]; dsimp only [d]; rwa [hnorm_smul]⟩
  · dsimp only [x, d]; rw [hinner_smul, hnorm_smul, hnorm_smul]
    exact (ne_zero_and_div_abs_eq_neg_one (quadScalarSeq_step_estimates k).2.2).2.2
  · refine summable_windowMax_sub_succ_add_eta (C := 0)
      (fun k ↦ by dsimp only [f]; positivity) (fun k ↦ ?_) hη_nn hη_sum
    refine windowMax_succ_le_add_eta (γ := 1 / 4) (α := 1) (g := x k) (d := d k)
      (by norm_num) zero_le_one ?_ (hη_nn k) (by simpa using harm_all k)
    dsimp only [x, d]; rw [hinner_smul, mul_comm]; exact (quadScalarSeq_step_estimates k).2.2.le

end SharpnessCounterexample

end PaperLib.Optimization
