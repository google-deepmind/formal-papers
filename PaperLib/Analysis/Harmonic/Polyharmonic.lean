module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Polyharmonic Functions and Iterated Laplacians

This module extends Mathlib's theory of harmonic functions on finite-dimensional real inner product
spaces (`Mathlib.Analysis.InnerProductSpace.Harmonic.Basic`) to polyharmonic functions of arbitrary
order $m \in \mathbb{N}$ with values in a real normed vector space $F$.

For a finite-dimensional real inner product space $E$ and a real normed space $F$, the **$m$-fold
iterated Laplacian** of $f : E \to F$ is defined by $m$-fold iteration $\Delta^m f =
(\Delta)^{[m]} f$. A function $f : E \to F$ is **$m$-polyharmonic at $x \in E$** if it is $2m$
times continuously differentiable at $x$ and $\Delta^m f = 0$ on a neighborhood of $x$, and
**$m$-polyharmonic on a neighborhood of $s \subseteq E$** if it is $m$-polyharmonic at every
$x \in s$.

## Main declarations

* `InnerProductSpace.iteratedLaplacian`: the $m$-fold iterated Laplacian $\Delta^m f$ on a
  finite-dimensional real inner product space $E$.
* `InnerProductSpace.iteratedLaplacian_def`, `InnerProductSpace.iteratedLaplacian_zero`,
  `InnerProductSpace.iteratedLaplacian_one`, `InnerProductSpace.iteratedLaplacian_succ`,
  `InnerProductSpace.iteratedLaplacian_succ'`, `InnerProductSpace.iteratedLaplacian_add`,
  `InnerProductSpace.iteratedLaplacian_congr_nhds`: base, stepping, semigroup, and local congruence
  identities for $\Delta^m$.
* `ContDiffAt.laplacian`, `ContDiffOn.laplacian`, `ContDiffAt.iteratedLaplacian`,
  `ContDiffOn.iteratedLaplacian`, `ContDiff.iteratedLaplacian`: regularity transfer across $\Delta$
  and $\Delta^m$ at a point, on an open set, and globally.
* `InnerProductSpace.iteratedLaplacian_add_nhds`, `InnerProductSpace.iteratedLaplacian_sub_nhds`,
  `InnerProductSpace.iteratedLaplacian_neg`, `InnerProductSpace.iteratedLaplacian_smul_nhds`,
  `InnerProductSpace.iteratedLaplacian_zero_fun`, `InnerProductSpace.iteratedLaplacian_const`,
  `InnerProductSpace.iteratedLaplacian_comp_CLM_nhds`: local linearity and constant annihilation
  for $\Delta^m$.
* `InnerProductSpace.iteratedLaplacian_comp_linearIsometryEquiv_right`,
  `InnerProductSpace.iteratedLaplacian_comp_add_right`,
  `InnerProductSpace.iteratedLaplacian_comp_smul_right`: orthogonal, translation, and homothety
  covariance of $\Delta^m$.
* `InnerProductSpace.PolyharmonicAt`, `InnerProductSpace.PolyharmonicOnNhd`: pointwise and
  neighborhood-set polyharmonicity predicates of order $m \in \mathbb{N}$.
* `InnerProductSpace.polyharmonicAt_def`, `InnerProductSpace.polyharmonicOnNhd_def`,
  `InnerProductSpace.polyharmonicAt_zero_iff`,
  `InnerProductSpace.polyharmonicAt_one_iff_harmonicAt`,
  `InnerProductSpace.polyharmonicOnNhd_one_iff_harmonicOnNhd`: definitional and low-order
  characterizations identifying $1$-polyharmonicity with harmonicity.
* `InnerProductSpace.PolyharmonicAt.contDiffAt`,
  `InnerProductSpace.PolyharmonicAt.eventuallyEq_zero`,
  `InnerProductSpace.PolyharmonicAt.iteratedLaplacian_eq_zero`,
  `InnerProductSpace.PolyharmonicAt.eventually`,
  `InnerProductSpace.isOpen_setOfPred_polyharmonicAt`,
  `InnerProductSpace.polyharmonicAt_congr_nhds`,
  `InnerProductSpace.PolyharmonicOnNhd.contDiffOn`,
  `InnerProductSpace.PolyharmonicOnNhd.continuousOn`,
  `InnerProductSpace.PolyharmonicOnNhd.mono`: regularity, openness, congruence, and monotonicity.
* `InnerProductSpace.PolyharmonicAt.laplacian`,
  `InnerProductSpace.PolyharmonicOnNhd.laplacian`,
  `InnerProductSpace.PolyharmonicAt.iteratedLaplacian`,
  `InnerProductSpace.PolyharmonicOnNhd.iteratedLaplacian`: order reduction under $\Delta$ and
  $\Delta^k$.
* `InnerProductSpace.PolyharmonicAt.add`, `InnerProductSpace.PolyharmonicAt.sub`,
  `InnerProductSpace.PolyharmonicAt.neg`, `InnerProductSpace.PolyharmonicAt.const_smul`,
  `InnerProductSpace.PolyharmonicAt.sum`, `InnerProductSpace.PolyharmonicAt.comp_CLM`,
  `InnerProductSpace.polyharmonicAt_comp_CLE_iff`,
  `InnerProductSpace.polyharmonicAt_const`,
  `InnerProductSpace.PolyharmonicOnNhd.add`, `InnerProductSpace.PolyharmonicOnNhd.sub`,
  `InnerProductSpace.PolyharmonicOnNhd.neg`, `InnerProductSpace.PolyharmonicOnNhd.const_smul`,
  `InnerProductSpace.PolyharmonicOnNhd.sum`, `InnerProductSpace.PolyharmonicOnNhd.comp_CLM`,
  `InnerProductSpace.polyharmonicOnNhd_comp_CLE_iff`,
  `InnerProductSpace.polyharmonicOnNhd_const`: vector-space and continuous-linear-map closure.
* `InnerProductSpace.polyharmonicAt_comp_linearIsometryEquiv_right_iff`,
  `InnerProductSpace.polyharmonicAt_comp_add_right_iff`,
  `InnerProductSpace.polyharmonicAt_comp_smul_right_iff`: invariance of polyharmonicity under
  orthogonal maps, translations, and nonzero dilations.
* `InnerProductSpace.polyharmonicOnNhd_one_sq_sub_sq`,
  `InnerProductSpace.polyharmonicOnNhd_two_norm_sq`,
  `InnerProductSpace.not_harmonicAt_norm_sq_zero`,
  `InnerProductSpace.polyharmonicOnNhd_three_norm_sq_sq`,
  `InnerProductSpace.not_polyharmonicAt_two_norm_sq_sq_zero`: non-vacuity and strict-hierarchy
  separation witnesses on $\mathbb{R}^2$.

## Source correspondence

* `subsec:harmonic-polyharmonic` — module overview and polyharmonic hierarchy on finite-dimensional
  real inner product spaces.
* `def:harmonic-polyharmonic` — `InnerProductSpace.iteratedLaplacian`,
  `InnerProductSpace.iteratedLaplacian_def`, `InnerProductSpace.PolyharmonicAt`,
  `InnerProductSpace.PolyharmonicOnNhd`, `InnerProductSpace.polyharmonicAt_def`,
  `InnerProductSpace.polyharmonicOnNhd_def`.
* `prop:harmonic-iterated-laplacian` — `InnerProductSpace.iteratedLaplacian_zero`,
  `InnerProductSpace.iteratedLaplacian_one`, `InnerProductSpace.iteratedLaplacian_succ`,
  `InnerProductSpace.iteratedLaplacian_succ'`, `InnerProductSpace.iteratedLaplacian_add`,
  `InnerProductSpace.iteratedLaplacian_congr_nhds`, `ContDiffAt.laplacian`, `ContDiffOn.laplacian`,
  `ContDiffAt.iteratedLaplacian`, `ContDiffOn.iteratedLaplacian`, `ContDiff.iteratedLaplacian`,
  `InnerProductSpace.iteratedLaplacian_zero_fun`, `InnerProductSpace.iteratedLaplacian_const`,
  `InnerProductSpace.iteratedLaplacian_neg`, `InnerProductSpace.iteratedLaplacian_add_nhds`,
  `InnerProductSpace.iteratedLaplacian_sub_nhds`, `InnerProductSpace.iteratedLaplacian_smul_nhds`,
  `InnerProductSpace.iteratedLaplacian_comp_CLM_nhds`,
  `InnerProductSpace.iteratedLaplacian_comp_linearIsometryEquiv_right`,
  `InnerProductSpace.iteratedLaplacian_comp_add_right`,
  `InnerProductSpace.iteratedLaplacian_comp_smul_right`.
* `thm:harmonic-polyharmonic-structure` — `InnerProductSpace.polyharmonicAt_zero_iff`,
  `InnerProductSpace.polyharmonicAt_one_iff_harmonicAt`,
  `InnerProductSpace.polyharmonicOnNhd_one_iff_harmonicOnNhd`,
  `InnerProductSpace.PolyharmonicAt.contDiffAt`,
  `InnerProductSpace.PolyharmonicAt.eventuallyEq_zero`,
  `InnerProductSpace.PolyharmonicAt.iteratedLaplacian_eq_zero`,
  `InnerProductSpace.PolyharmonicAt.eventually`,
  `InnerProductSpace.isOpen_setOfPred_polyharmonicAt`,
  `InnerProductSpace.polyharmonicAt_congr_nhds`,
  `InnerProductSpace.PolyharmonicOnNhd.contDiffOn`,
  `InnerProductSpace.PolyharmonicOnNhd.continuousOn`,
  `InnerProductSpace.PolyharmonicOnNhd.mono`,
  `InnerProductSpace.PolyharmonicAt.laplacian`,
  `InnerProductSpace.PolyharmonicOnNhd.laplacian`,
  `InnerProductSpace.PolyharmonicAt.iteratedLaplacian`,
  `InnerProductSpace.PolyharmonicOnNhd.iteratedLaplacian`,
  `InnerProductSpace.polyharmonicAt_zero_fun`, `InnerProductSpace.polyharmonicOnNhd_zero_fun`,
  `InnerProductSpace.polyharmonicAt_const`, `InnerProductSpace.polyharmonicOnNhd_const`,
  `InnerProductSpace.PolyharmonicAt.add`, `InnerProductSpace.PolyharmonicAt.sub`,
  `InnerProductSpace.PolyharmonicAt.neg`, `InnerProductSpace.PolyharmonicAt.const_smul`,
  `InnerProductSpace.PolyharmonicAt.sum`, `InnerProductSpace.PolyharmonicAt.comp_CLM`,
  `InnerProductSpace.polyharmonicAt_comp_CLE_iff`,
  `InnerProductSpace.PolyharmonicOnNhd.add`, `InnerProductSpace.PolyharmonicOnNhd.sub`,
  `InnerProductSpace.PolyharmonicOnNhd.neg`, `InnerProductSpace.PolyharmonicOnNhd.const_smul`,
  `InnerProductSpace.PolyharmonicOnNhd.sum`, `InnerProductSpace.PolyharmonicOnNhd.comp_CLM`,
  `InnerProductSpace.polyharmonicOnNhd_comp_CLE_iff`,
  `InnerProductSpace.polyharmonicAt_comp_linearIsometryEquiv_right_iff`,
  `InnerProductSpace.polyharmonicAt_comp_add_right_iff`,
  `InnerProductSpace.polyharmonicAt_comp_smul_right_iff`.
* `prop:harmonic-polyharmonic-hierarchy` — `InnerProductSpace.polyharmonicOnNhd_one_sq_sub_sq`,
  `InnerProductSpace.polyharmonicOnNhd_two_norm_sq`,
  `InnerProductSpace.not_harmonicAt_norm_sq_zero`,
  `InnerProductSpace.polyharmonicOnNhd_three_norm_sq_sq`,
  `InnerProductSpace.not_polyharmonicAt_two_norm_sq_sq_zero`.
-/

@[expose] public section

open Filter Laplacian

open scoped Topology

namespace InnerProductSpace

variable
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f f₁ f₂ : E → F} {x : E} {s t : Set E}

/-!
## Iterated Laplacian
-/

/-- The `m`-fold iterated Laplacian `Δ^[m] f` of a map `f : E → F` on a finite-dimensional real
inner product space `E`. -/
noncomputable def iteratedLaplacian (m : ℕ) (f : E → F) : E → F :=
  (Laplacian.laplacian)^[m] f

/-- Definitional unfolding of `iteratedLaplacian` as `m`-fold iteration of `Laplacian.laplacian`. -/
theorem iteratedLaplacian_def (m : ℕ) (f : E → F) :
    iteratedLaplacian m f = (Laplacian.laplacian)^[m] f :=
  rfl

/-- The zeroth iterated Laplacian is the identity operator. -/
@[simp, grind =]
theorem iteratedLaplacian_zero (f : E → F) : iteratedLaplacian 0 f = f :=
  rfl

/-- The first iterated Laplacian is the Laplacian `Δ`. -/
@[simp, grind =]
theorem iteratedLaplacian_one (f : E → F) : iteratedLaplacian 1 f = Δ f :=
  rfl

/-- Stepping the iterated Laplacian on the outside: `Δ^[m + 1] f = Δ (Δ^[m] f)`. -/
theorem iteratedLaplacian_succ (m : ℕ) (f : E → F) :
    iteratedLaplacian (m + 1) f = Δ (iteratedLaplacian m f) :=
  Function.iterate_succ_apply' Laplacian.laplacian m f

/-- Stepping the iterated Laplacian on the inside: `Δ^[m + 1] f = Δ^[m] (Δ f)`. -/
theorem iteratedLaplacian_succ' (m : ℕ) (f : E → F) :
    iteratedLaplacian (m + 1) f = iteratedLaplacian m (Δ f) :=
  Function.iterate_succ_apply Laplacian.laplacian m f

/-- Additive semigroup law for the iterated Laplacian: `Δ^[m + k] f = Δ^[m] (Δ^[k] f)`. -/
theorem iteratedLaplacian_add (m k : ℕ) (f : E → F) :
    iteratedLaplacian (m + k) f = iteratedLaplacian m (iteratedLaplacian k f) :=
  Function.iterate_add_apply Laplacian.laplacian m k f

/-- If two functions agree on a neighborhood of `x`, then their `m`-fold iterated Laplacians
agree on a neighborhood of `x`. -/
theorem iteratedLaplacian_congr_nhds (m : ℕ) (h : f₁ =ᶠ[𝓝 x] f₂) :
    iteratedLaplacian m f₁ =ᶠ[𝓝 x] iteratedLaplacian m f₂ := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [iteratedLaplacian_succ, iteratedLaplacian_succ]
    exact laplacian_congr_nhds ih

/-!
## Regularity under the Laplacian and Iterated Laplacian
-/

/-- The Laplacian lowers local `ContDiffAt` regularity by two orders on a finite-dimensional real
inner product space. -/
theorem _root_.ContDiffAt.laplacian {n k : WithTop ℕ∞} {f : E → F} {x : E}
    (hf : ContDiffAt ℝ n f x) (hk : k + 2 ≤ n) : ContDiffAt ℝ k (Δ f) x := by
  have hD1 : ContDiffAt ℝ (k + 1) (fderiv ℝ f) x :=
    hf.fderiv_right (by convert hk using 1; norm_num [add_assoc])
  have hD2 : ContDiffAt ℝ k (fderiv ℝ (fderiv ℝ f)) x := hD1.fderiv_right le_rfl
  have hΔ : Δ f = TauCeti.traceL ∘ fderiv ℝ (fderiv ℝ f) := funext (TauCeti.laplacian_eq_traceL f)
  rw [hΔ]
  exact TauCeti.traceL.contDiff.contDiffAt.comp x hD2

/-- The Laplacian lowers `ContDiffOn` regularity on an open set by two orders. -/
theorem _root_.ContDiffOn.laplacian {n k : WithTop ℕ∞} {f : E → F} {s : Set E}
    (hf : ContDiffOn ℝ n f s) (hs : IsOpen s) (hk : k + 2 ≤ n) : ContDiffOn ℝ k (Δ f) s :=
  fun _ hx ↦ ((hf.contDiffAt (hs.mem_nhds hx)).laplacian hk).contDiffWithinAt

/-- The `m`-fold iterated Laplacian lowers local `ContDiffAt` regularity by `2 * m` orders. -/
theorem _root_.ContDiffAt.iteratedLaplacian {n k : WithTop ℕ∞} {m : ℕ} {f : E → F} {x : E}
    (hf : ContDiffAt ℝ n f x) (hk : k + (2 * m : ℕ) ≤ n) :
    ContDiffAt ℝ k (iteratedLaplacian m f) x := by
  induction m generalizing k with
  | zero =>
    rw [iteratedLaplacian_zero]
    exact hf.of_le (by simpa using hk)
  | succ m ih =>
    rw [iteratedLaplacian_succ]
    have hstep : (k + 2) + (2 * m : ℕ) ≤ n := by
      have hcast : (2 * (m + 1) : ℕ) = (2 : ℕ) + (2 * m : ℕ) := by omega
      have hcast' : ((2 * (m + 1) : ℕ) : WithTop ℕ∞) = 2 + ((2 * m : ℕ) : WithTop ℕ∞) := by
        rw [hcast, Nat.cast_add]
        rfl
      rwa [add_assoc, ← hcast']
    exact (ih hstep).laplacian le_rfl

/-- The `m`-fold iterated Laplacian lowers `ContDiffOn` regularity on an open set by `2 * m`
orders. -/
theorem _root_.ContDiffOn.iteratedLaplacian {n k : WithTop ℕ∞} {m : ℕ} {f : E → F} {s : Set E}
    (hf : ContDiffOn ℝ n f s) (hs : IsOpen s) (hk : k + (2 * m : ℕ) ≤ n) :
    ContDiffOn ℝ k (iteratedLaplacian m f) s :=
  fun _ hx ↦ ((hf.contDiffAt (hs.mem_nhds hx)).iteratedLaplacian hk).contDiffWithinAt

/-- The `m`-fold iterated Laplacian lowers global `ContDiff` regularity by `2 * m` orders. -/
theorem _root_.ContDiff.iteratedLaplacian {n k : WithTop ℕ∞} {m : ℕ} {f : E → F}
    (hf : ContDiff ℝ n f) (hk : k + (2 * m : ℕ) ≤ n) :
    ContDiff ℝ k (iteratedLaplacian m f) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ hf.contDiffAt.iteratedLaplacian hk

/-!
## Algebraic Linearity and Covariance of the Iterated Laplacian
-/

/-- The iterated Laplacian of the zero function is identically zero for every order `m`. -/
@[simp, grind =]
theorem iteratedLaplacian_zero_fun (m : ℕ) :
    iteratedLaplacian m (0 : E → F) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iteratedLaplacian_succ, ih]
    exact laplacian_const (c := (0 : F))

/-- The iterated Laplacian of order `m ≥ 1` annihilates every constant function. -/
theorem iteratedLaplacian_const {m : ℕ} (hm : 1 ≤ m) (c : F) :
    iteratedLaplacian m (fun _ : E ↦ c) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [iteratedLaplacian_succ', laplacian_const, iteratedLaplacian_zero_fun]

/-- The iterated Laplacian commutes globally with negation, with no smoothness hypothesis. -/
@[simp, grind =]
theorem iteratedLaplacian_neg (m : ℕ) (f : E → F) :
    iteratedLaplacian m (-f) = -iteratedLaplacian m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iteratedLaplacian_succ, ih, laplacian_neg, ← iteratedLaplacian_succ]

omit [FiniteDimensional ℝ E] in
private lemma contDiffAt_two_mul_of_succ {m : ℕ} (h : ContDiffAt ℝ (2 * (m + 1) : ℕ) f x) :
    ContDiffAt ℝ (2 * m : ℕ) f x :=
  h.of_le (by exact_mod_cast (show 2 * m ≤ 2 * (m + 1) by omega))

private lemma contDiffAt_two_iteratedLaplacian_of_succ {m : ℕ}
    (h : ContDiffAt ℝ (2 * (m + 1) : ℕ) f x) :
    ContDiffAt ℝ 2 (iteratedLaplacian m f) x := by
  refine h.iteratedLaplacian ?_
  have hcast : 2 + 2 * m = 2 * (m + 1) := by omega
  have hcast' : (2 : WithTop ℕ∞) + ((2 * m : ℕ) : WithTop ℕ∞) =
      ((2 * (m + 1) : ℕ) : WithTop ℕ∞) := by
    rw [← hcast, Nat.cast_add]
    rfl
  exact hcast'.le

/-- The `m`-fold iterated Laplacian commutes with addition on a neighborhood of `x` whenever both
summands are `C^{2m}` at `x`. -/
theorem iteratedLaplacian_add_nhds {m : ℕ}
    (h₁ : ContDiffAt ℝ (2 * m : ℕ) f₁ x) (h₂ : ContDiffAt ℝ (2 * m : ℕ) f₂ x) :
    iteratedLaplacian m (f₁ + f₂) =ᶠ[𝓝 x] iteratedLaplacian m f₁ + iteratedLaplacian m f₂ := by
  induction m with
  | zero => exact EventuallyEq.rfl
  | succ m ih =>
    rw [iteratedLaplacian_succ, iteratedLaplacian_succ, iteratedLaplacian_succ]
    exact (laplacian_congr_nhds
      (ih (contDiffAt_two_mul_of_succ h₁) (contDiffAt_two_mul_of_succ h₂))).trans
      ((contDiffAt_two_iteratedLaplacian_of_succ h₁).laplacian_add_nhds
        (contDiffAt_two_iteratedLaplacian_of_succ h₂))

/-- The `m`-fold iterated Laplacian commutes with subtraction on a neighborhood of `x` whenever
both functions are `C^{2m}` at `x`. -/
theorem iteratedLaplacian_sub_nhds {m : ℕ}
    (h₁ : ContDiffAt ℝ (2 * m : ℕ) f₁ x) (h₂ : ContDiffAt ℝ (2 * m : ℕ) f₂ x) :
    iteratedLaplacian m (f₁ - f₂) =ᶠ[𝓝 x] iteratedLaplacian m f₁ - iteratedLaplacian m f₂ := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← iteratedLaplacian_neg]
  exact iteratedLaplacian_add_nhds h₁ h₂.neg

/-- The `m`-fold iterated Laplacian commutes with real scalar multiplication on a neighborhood of
`x` whenever `f` is `C^{2m}` at `x`. -/
theorem iteratedLaplacian_smul_nhds {m : ℕ} (c : ℝ) (h : ContDiffAt ℝ (2 * m : ℕ) f x) :
    iteratedLaplacian m (c • f) =ᶠ[𝓝 x] c • iteratedLaplacian m f := by
  induction m with
  | zero => exact EventuallyEq.rfl
  | succ m ih =>
    rw [iteratedLaplacian_succ, iteratedLaplacian_succ]
    exact (laplacian_congr_nhds (ih (contDiffAt_two_mul_of_succ h))).trans
      (laplacian_smul_nhds c (contDiffAt_two_iteratedLaplacian_of_succ h))

/-- The `m`-fold iterated Laplacian commutes with left composition by a continuous `ℝ`-linear map
on a neighborhood of `x` whenever `f` is `C^{2m}` at `x`. -/
theorem iteratedLaplacian_comp_CLM_nhds {m : ℕ} (l : F →L[ℝ] G)
    (h : ContDiffAt ℝ (2 * m : ℕ) f x) :
    iteratedLaplacian m (l ∘ f) =ᶠ[𝓝 x] l ∘ iteratedLaplacian m f := by
  induction m with
  | zero => exact EventuallyEq.rfl
  | succ m ih =>
    rw [iteratedLaplacian_succ, iteratedLaplacian_succ]
    exact (laplacian_congr_nhds (ih (contDiffAt_two_mul_of_succ h))).trans
      ((contDiffAt_two_iteratedLaplacian_of_succ h).laplacian_CLM_comp_left_nhds (l := l))

/-- The iterated Laplacian commutes with right composition by a linear isometry equivalence. -/
theorem iteratedLaplacian_comp_linearIsometryEquiv_right (m : ℕ) (l : E ≃ₗᵢ[ℝ] E') (f : E' → F) :
    iteratedLaplacian m (f ∘ l) = (iteratedLaplacian m f) ∘ l := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iteratedLaplacian_succ, ih, TauCeti.laplacian_comp_linearIsometryEquiv_right,
      ← iteratedLaplacian_succ]

/-- The iterated Laplacian is invariant under translations of the domain. -/
theorem iteratedLaplacian_comp_add_right (m : ℕ) (f : E → F) (a : E) :
    iteratedLaplacian m (fun y ↦ f (y + a)) = fun y ↦ iteratedLaplacian m f (y + a) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iteratedLaplacian_succ, ih, TauCeti.laplacian_comp_add_right, ← iteratedLaplacian_succ]

/-- Under origin-centered dilation `x ↦ c • x`, the `m`-fold iterated Laplacian scales by
`c ^ (2 * m)`. -/
theorem iteratedLaplacian_comp_smul_right (m : ℕ) (c : ℝ) (f : E → F) :
    iteratedLaplacian m (fun y ↦ f (c • y)) =
      fun y ↦ c ^ (2 * m) • iteratedLaplacian m f (c • y) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedLaplacian_succ, ih]
    have hsmul : (fun y ↦ c ^ (2 * m) • iteratedLaplacian m f (c • y)) =
        c ^ (2 * m) • (fun y ↦ iteratedLaplacian m f (c • y)) := rfl
    have hlin : ∀ g : E → F, Δ (c ^ (2 * m) • g) = c ^ (2 * m) • Δ g := fun g ↦ by
      by_cases hc : c ^ (2 * m) = 0
      · simp only [hc, zero_smul]
        exact laplacian_const (c := (0 : F))
      · have hclm : (c ^ (2 * m) • g) =
            (ContinuousLinearEquiv.smulLeft (Units.mk0 (c ^ (2 * m)) hc) : F ≃L[ℝ] F) ∘ g := by
          funext y
          simp
        ext y
        rw [hclm, laplacian_CLE_comp_left]
        simp
    rw [hsmul, hlin, TauCeti.laplacian_comp_smul_right]
    ext y
    simp only [Pi.smul_apply, iteratedLaplacian_succ, smul_smul]
    congr 1
    ring

/-!
## Polyharmonic Functions
-/

/-- A map `f : E → F` on a finite-dimensional real inner product space `E` is `m`-polyharmonic at
`x` if it is `2 * m` times continuously differentiable at `x` and its `m`-fold iterated Laplacian
vanishes on a neighborhood of `x`. -/
def PolyharmonicAt (m : ℕ) (f : E → F) (x : E) : Prop :=
  ContDiffAt ℝ (2 * m : ℕ) f x ∧ iteratedLaplacian m f =ᶠ[𝓝 x] 0

/-- A map `f : E → F` is `m`-polyharmonic on a neighborhood of `s` if it is `m`-polyharmonic at
every point `x ∈ s`. -/
def PolyharmonicOnNhd (m : ℕ) (f : E → F) (s : Set E) : Prop :=
  ∀ x ∈ s, PolyharmonicAt m f x

/-- Definitional characterization of `PolyharmonicAt`. -/
theorem polyharmonicAt_def (m : ℕ) (f : E → F) (x : E) :
    PolyharmonicAt m f x ↔ ContDiffAt ℝ (2 * m : ℕ) f x ∧ iteratedLaplacian m f =ᶠ[𝓝 x] 0 :=
  Iff.rfl

/-- Definitional characterization of `PolyharmonicOnNhd`. -/
theorem polyharmonicOnNhd_def (m : ℕ) (f : E → F) (s : Set E) :
    PolyharmonicOnNhd m f s ↔ ∀ x ∈ s, PolyharmonicAt m f x :=
  Iff.rfl

/-- A function is `0`-polyharmonic at `x` if and only if it vanishes on a neighborhood of `x`. -/
@[simp, grind =]
theorem polyharmonicAt_zero_iff : PolyharmonicAt 0 f x ↔ f =ᶠ[𝓝 x] 0 := by
  constructor
  · intro h
    simpa [polyharmonicAt_def] using h.2
  · intro h
    refine ⟨?_, by simpa using h⟩
    exact (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq h

/-- `1`-polyharmonicity at a point coincides with `InnerProductSpace.HarmonicAt`. -/
@[simp, grind =]
theorem polyharmonicAt_one_iff_harmonicAt : PolyharmonicAt 1 f x ↔ HarmonicAt f x := by
  simp [polyharmonicAt_def, HarmonicAt]

/-- `1`-polyharmonicity on a neighborhood of a set coincides with
`InnerProductSpace.HarmonicOnNhd`. -/
@[simp, grind =]
theorem polyharmonicOnNhd_one_iff_harmonicOnNhd :
    PolyharmonicOnNhd 1 f s ↔ HarmonicOnNhd f s := by
  simp [polyharmonicOnNhd_def, HarmonicOnNhd]

/-- An `m`-polyharmonic function at `x` is `C^{2m}` at `x`. -/
theorem PolyharmonicAt.contDiffAt {m : ℕ} (h : PolyharmonicAt m f x) :
    ContDiffAt ℝ (2 * m : ℕ) f x :=
  h.1

/-- The `m`-fold iterated Laplacian of an `m`-polyharmonic function at `x` vanishes near `x`. -/
theorem PolyharmonicAt.eventuallyEq_zero {m : ℕ} (h : PolyharmonicAt m f x) :
    iteratedLaplacian m f =ᶠ[𝓝 x] 0 :=
  h.2

/-- The `m`-fold iterated Laplacian of an `m`-polyharmonic function at `x` vanishes at `x`. -/
theorem PolyharmonicAt.iteratedLaplacian_eq_zero {m : ℕ} (h : PolyharmonicAt m f x) :
    iteratedLaplacian m f x = 0 :=
  h.2.eq_of_nhds

/-- If `f` is `m`-polyharmonic at `x`, then `f` is `m`-polyharmonic at all points near `x`. -/
theorem PolyharmonicAt.eventually {m : ℕ} (h : PolyharmonicAt m f x) :
    ∀ᶠ y in 𝓝 x, PolyharmonicAt m f y := by
  have hne : ((2 * m : ℕ) : WithTop ℕ∞) ≠ (⊤ : ℕ∞) := by
    rw [← WithTop.coe_natCast]
    intro heq
    exact ENat.natCast_ne_top (2 * m) (WithTop.coe_inj.mp heq)
  filter_upwards [h.1.eventually hne, h.2.eventually_nhds] with y h₁y h₂y
  exact ⟨h₁y, h₂y⟩

variable (m : ℕ) (f) in
/-- Polyharmonicity of order `m` is an open condition. -/
theorem isOpen_setOfPred_polyharmonicAt : IsOpen {x : E | PolyharmonicAt m f x} :=
  isOpen_iff_mem_nhds.2 fun _ hx ↦ hx.eventually

/-- If two functions agree on a neighborhood of `x`, then one is `m`-polyharmonic at `x` if and
only if the other is. -/
theorem polyharmonicAt_congr_nhds {m : ℕ} (h : f₁ =ᶠ[𝓝 x] f₂) :
    PolyharmonicAt m f₁ x ↔ PolyharmonicAt m f₂ x := by
  constructor <;> intro hf
  · exact ⟨hf.1.congr_of_eventuallyEq h.symm, (iteratedLaplacian_congr_nhds m h.symm).trans hf.2⟩
  · exact ⟨hf.1.congr_of_eventuallyEq h, (iteratedLaplacian_congr_nhds m h).trans hf.2⟩

/-- An `m`-polyharmonic function on a neighborhood of `s` is `C^{2m}` on `s`. -/
theorem PolyharmonicOnNhd.contDiffOn {m : ℕ} (h : PolyharmonicOnNhd m f s) :
    ContDiffOn ℝ (2 * m : ℕ) f s :=
  fun x hx ↦ (h x hx).1.contDiffWithinAt

/-- Every `m`-polyharmonic function on a neighborhood of `s` is continuous on `s`. -/
@[fun_prop]
theorem PolyharmonicOnNhd.continuousOn {m : ℕ} (h : PolyharmonicOnNhd m f s) :
    ContinuousOn f s :=
  fun x hx ↦ (h x hx).1.continuousAt.continuousWithinAt (s := s)

/-- Polyharmonicity on a neighborhood of a set is antitonic in the set. -/
@[gcongr]
theorem PolyharmonicOnNhd.mono {m : ℕ} (h : PolyharmonicOnNhd m f s) (hst : t ⊆ s) :
    PolyharmonicOnNhd m f t :=
  fun x hx ↦ h x (hst hx)

/-- The `m`-fold iterated Laplacian vanishes at every point of a set on whose neighborhood `f` is
`m`-polyharmonic. -/
theorem PolyharmonicOnNhd.iteratedLaplacian_eq_zero {m : ℕ} (h : PolyharmonicOnNhd m f s)
    (hx : x ∈ s) : iteratedLaplacian m f x = 0 :=
  (h x hx).iteratedLaplacian_eq_zero

/-!
## Order Reduction and Stepping
-/

/-- The Laplacian of an `(m + 1)`-polyharmonic function at `x` is `m`-polyharmonic at `x`. -/
theorem PolyharmonicAt.laplacian {m : ℕ} (h : PolyharmonicAt (m + 1) f x) :
    PolyharmonicAt m (Δ f) x := by
  have hle : ((2 * m : ℕ) : WithTop ℕ∞) + 2 ≤ ((2 * (m + 1) : ℕ) : WithTop ℕ∞) := by
    have hcast : 2 * m + 2 = 2 * (m + 1) := by omega
    have hcast' : ((2 * m : ℕ) : WithTop ℕ∞) + 2 = ((2 * (m + 1) : ℕ) : WithTop ℕ∞) := by
      rw [← hcast, Nat.cast_add]
      rfl
    exact hcast'.le
  refine ⟨h.1.laplacian hle, ?_⟩
  rw [← iteratedLaplacian_succ']
  exact h.2

/-- The Laplacian of an `(m + 1)`-polyharmonic function on a neighborhood of `s` is
`m`-polyharmonic on a neighborhood of `s`. -/
theorem PolyharmonicOnNhd.laplacian {m : ℕ} (h : PolyharmonicOnNhd (m + 1) f s) :
    PolyharmonicOnNhd m (Δ f) s :=
  fun x hx ↦ (h x hx).laplacian

/-- The `k`-fold iterated Laplacian of an `(m + k)`-polyharmonic function at `x` is
`m`-polyharmonic at `x`. -/
theorem PolyharmonicAt.iteratedLaplacian {m k : ℕ} (h : PolyharmonicAt (m + k) f x) :
    PolyharmonicAt m (iteratedLaplacian k f) x := by
  have hle : ((2 * m : ℕ) : WithTop ℕ∞) + ((2 * k : ℕ) : WithTop ℕ∞) ≤
      ((2 * (m + k) : ℕ) : WithTop ℕ∞) := by
    have hcast : 2 * m + 2 * k = 2 * (m + k) := by omega
    have hcast' : ((2 * m : ℕ) : WithTop ℕ∞) + ((2 * k : ℕ) : WithTop ℕ∞) =
        ((2 * (m + k) : ℕ) : WithTop ℕ∞) := by
      rw [← hcast, Nat.cast_add]
    exact hcast'.le
  refine ⟨h.1.iteratedLaplacian hle, ?_⟩
  rw [← iteratedLaplacian_add]
  exact h.2

/-- The `k`-fold iterated Laplacian of an `(m + k)`-polyharmonic function on a neighborhood of `s`
is `m`-polyharmonic on a neighborhood of `s`. -/
theorem PolyharmonicOnNhd.iteratedLaplacian {m k : ℕ} (h : PolyharmonicOnNhd (m + k) f s) :
    PolyharmonicOnNhd m (iteratedLaplacian k f) s :=
  fun x hx ↦ (h x hx).iteratedLaplacian

/-!
## Vector Space Structure and Continuous Linear Map Closure
-/

/-- The zero function is `m`-polyharmonic at every point for every order `m`. -/
@[simp]
theorem polyharmonicAt_zero_fun (m : ℕ) : PolyharmonicAt m (0 : E → F) x :=
  ⟨contDiffAt_const, by simp⟩

/-- The zero function is `m`-polyharmonic on a neighborhood of every set for every order `m`. -/
@[simp]
theorem polyharmonicOnNhd_zero_fun (m : ℕ) : PolyharmonicOnNhd m (0 : E → F) s :=
  fun _ _ ↦ polyharmonicAt_zero_fun m

/-- Every constant function is `m`-polyharmonic at every point when `1 ≤ m`. -/
theorem polyharmonicAt_const {m : ℕ} (hm : 1 ≤ m) (c : F) :
    PolyharmonicAt m (fun _ : E ↦ c) x :=
  ⟨contDiffAt_const, by simp [iteratedLaplacian_const hm]⟩

/-- Every constant function is `m`-polyharmonic on a neighborhood of every set when `1 ≤ m`. -/
theorem polyharmonicOnNhd_const {m : ℕ} (hm : 1 ≤ m) (c : F) :
    PolyharmonicOnNhd m (fun _ : E ↦ c) s :=
  fun _ _ ↦ polyharmonicAt_const hm c

/-- Sums of `m`-polyharmonic functions at `x` are `m`-polyharmonic at `x`. -/
theorem PolyharmonicAt.add {m : ℕ} (h₁ : PolyharmonicAt m f₁ x) (h₂ : PolyharmonicAt m f₂ x) :
    PolyharmonicAt m (f₁ + f₂) x := by
  refine ⟨h₁.1.add h₂.1, ?_⟩
  filter_upwards [iteratedLaplacian_add_nhds h₁.1 h₂.1, h₁.2, h₂.2]
  simp_all

/-- Differences of `m`-polyharmonic functions at `x` are `m`-polyharmonic at `x`. -/
theorem PolyharmonicAt.sub {m : ℕ} (h₁ : PolyharmonicAt m f₁ x) (h₂ : PolyharmonicAt m f₂ x) :
    PolyharmonicAt m (f₁ - f₂) x := by
  refine ⟨h₁.1.sub h₂.1, ?_⟩
  filter_upwards [iteratedLaplacian_sub_nhds h₁.1 h₂.1, h₁.2, h₂.2]
  simp_all

/-- The negation of an `m`-polyharmonic function at `x` is `m`-polyharmonic at `x`. -/
theorem PolyharmonicAt.neg {m : ℕ} (h : PolyharmonicAt m f x) :
    PolyharmonicAt m (-f) x := by
  refine ⟨h.1.neg, ?_⟩
  filter_upwards [h.2] with y hy
  simp [iteratedLaplacian_neg, hy]

/-- Real scalar multiples of `m`-polyharmonic functions at `x` are `m`-polyharmonic at `x`. -/
theorem PolyharmonicAt.const_smul {m : ℕ} (h : PolyharmonicAt m f x) (c : ℝ) :
    PolyharmonicAt m (c • f) x := by
  refine ⟨h.1.const_smul c, ?_⟩
  filter_upwards [iteratedLaplacian_smul_nhds c h.1, h.2]
  simp_all

/-- Finite sums of `m`-polyharmonic functions at `x` are `m`-polyharmonic at `x`. -/
theorem PolyharmonicAt.sum {m : ℕ} {ι : Type*} {g : ι → E → F} {u : Finset ι}
    (h : ∀ i ∈ u, PolyharmonicAt m (g i) x) :
    PolyharmonicAt m (fun y ↦ ∑ i ∈ u, g i y) x := by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction _ (PolyharmonicAt m · x) (fun _ _ ↦ PolyharmonicAt.add)
    (polyharmonicAt_zero_fun m) h

/-- Left composition of an `m`-polyharmonic function at `x` with a continuous `ℝ`-linear map is
`m`-polyharmonic at `x`. -/
theorem PolyharmonicAt.comp_CLM {m : ℕ} (h : PolyharmonicAt m f x) (l : F →L[ℝ] G) :
    PolyharmonicAt m (l ∘ f) x := by
  refine ⟨h.1.continuousLinearMap_comp l, ?_⟩
  filter_upwards [iteratedLaplacian_comp_CLM_nhds l h.1, h.2]
  simp_all

/-- A function is `m`-polyharmonic at `x` if and only if its left composition with a continuous
`ℝ`-linear equivalence is `m`-polyharmonic at `x`. -/
theorem polyharmonicAt_comp_CLE_iff {m : ℕ} (l : F ≃L[ℝ] G) :
    PolyharmonicAt m (l ∘ f) x ↔ PolyharmonicAt m f x := by
  constructor <;> intro h
  · simpa [Function.comp_def] using h.comp_CLM l.symm.toContinuousLinearMap
  · exact h.comp_CLM l.toContinuousLinearMap

/-- Sums of `m`-polyharmonic functions on a neighborhood of `s` are `m`-polyharmonic there. -/
theorem PolyharmonicOnNhd.add {m : ℕ} (h₁ : PolyharmonicOnNhd m f₁ s)
    (h₂ : PolyharmonicOnNhd m f₂ s) : PolyharmonicOnNhd m (f₁ + f₂) s :=
  fun x hx ↦ (h₁ x hx).add (h₂ x hx)

/-- Differences of `m`-polyharmonic functions on a neighborhood of `s` are `m`-polyharmonic
there. -/
theorem PolyharmonicOnNhd.sub {m : ℕ} (h₁ : PolyharmonicOnNhd m f₁ s)
    (h₂ : PolyharmonicOnNhd m f₂ s) : PolyharmonicOnNhd m (f₁ - f₂) s :=
  fun x hx ↦ (h₁ x hx).sub (h₂ x hx)

/-- Negations of `m`-polyharmonic functions on a neighborhood of `s` are `m`-polyharmonic there. -/
theorem PolyharmonicOnNhd.neg {m : ℕ} (h : PolyharmonicOnNhd m f s) :
    PolyharmonicOnNhd m (-f) s :=
  fun x hx ↦ (h x hx).neg

/-- Real scalar multiples of `m`-polyharmonic functions on a neighborhood of `s` are
`m`-polyharmonic there. -/
theorem PolyharmonicOnNhd.const_smul {m : ℕ} (h : PolyharmonicOnNhd m f s) (c : ℝ) :
    PolyharmonicOnNhd m (c • f) s :=
  fun x hx ↦ (h x hx).const_smul c

/-- Finite sums of `m`-polyharmonic functions on a neighborhood of `s` are `m`-polyharmonic
there. -/
theorem PolyharmonicOnNhd.sum {m : ℕ} {ι : Type*} {g : ι → E → F} {u : Finset ι}
    (h : ∀ i ∈ u, PolyharmonicOnNhd m (g i) s) :
    PolyharmonicOnNhd m (fun y ↦ ∑ i ∈ u, g i y) s :=
  fun x hx ↦ PolyharmonicAt.sum fun i hi ↦ h i hi x hx

/-- Left composition of an `m`-polyharmonic function on a neighborhood of `s` with a continuous
`ℝ`-linear map is `m`-polyharmonic there. -/
theorem PolyharmonicOnNhd.comp_CLM {m : ℕ} (h : PolyharmonicOnNhd m f s) (l : F →L[ℝ] G) :
    PolyharmonicOnNhd m (l ∘ f) s :=
  fun x hx ↦ (h x hx).comp_CLM l

/-- A function is `m`-polyharmonic on a neighborhood of `s` if and only if its left composition
with a continuous `ℝ`-linear equivalence is `m`-polyharmonic there. -/
theorem polyharmonicOnNhd_comp_CLE_iff {m : ℕ} (l : F ≃L[ℝ] G) :
    PolyharmonicOnNhd m (l ∘ f) s ↔ PolyharmonicOnNhd m f s :=
  forall₂_congr fun _ _ ↦ polyharmonicAt_comp_CLE_iff l

/-!
## Geometric Invariance
-/

/-- Polyharmonicity is invariant under linear isometric changes of variable. -/
theorem polyharmonicAt_comp_linearIsometryEquiv_right_iff {m : ℕ} (l : E ≃ₗᵢ[ℝ] E') {g : E' → F}
    {x : E} : PolyharmonicAt m (g ∘ l) x ↔ PolyharmonicAt m g (l x) := by
  have hcd : ContDiffAt ℝ (2 * m : ℕ) (g ∘ l) x ↔ ContDiffAt ℝ (2 * m : ℕ) g (l x) := by
    have := l.toContinuousLinearEquiv.contDiffAt_comp_iff (f := g) (n := (2 * m : ℕ)) (x := l x)
    simpa using this
  have hlap : (iteratedLaplacian m (g ∘ l) =ᶠ[𝓝 x] 0) ↔
      (iteratedLaplacian m g =ᶠ[𝓝 (l x)] 0) := by
    rw [iteratedLaplacian_comp_linearIsometryEquiv_right m l g]
    change (iteratedLaplacian m g ∘ l.toHomeomorph =ᶠ[𝓝 x] (0 : E' → F) ∘ l.toHomeomorph) ↔
      (iteratedLaplacian m g =ᶠ[𝓝 (l.toHomeomorph x)] (0 : E' → F))
    rw [← l.toHomeomorph.map_nhds_eq x]
    exact (Filter.eventuallyEq_map (f := 𝓝 x) (m := l.toHomeomorph)
      (f₁ := iteratedLaplacian m g) (f₂ := (0 : E' → F))).symm
  exact ⟨fun hf ↦ ⟨hcd.1 hf.1, hlap.1 hf.2⟩, fun hf ↦ ⟨hcd.2 hf.1, hlap.2 hf.2⟩⟩

/-- Polyharmonicity is invariant under translations of the domain. -/
theorem polyharmonicAt_comp_add_right_iff {m : ℕ} {a : E} :
    PolyharmonicAt m (fun y ↦ f (y + a)) x ↔ PolyharmonicAt m f (x + a) := by
  have hcd : ContDiffAt ℝ (2 * m : ℕ) (fun y ↦ f (y + a)) x ↔
      ContDiffAt ℝ (2 * m : ℕ) f (x + a) := by
    constructor
    · intro h
      have hφ : ContDiffAt ℝ (2 * m : ℕ) (fun z : E ↦ z - a) (x + a) := by fun_prop
      have h' : ContDiffAt ℝ (2 * m : ℕ) (fun y ↦ f (y + a)) ((fun z : E ↦ z - a) (x + a)) := by
        simpa using h
      have hc := h'.comp (x + a) hφ
      have hgf : (fun y ↦ f (y + a)) ∘ (fun z : E ↦ z - a) = f := by funext w; simp
      rwa [hgf] at hc
    · intro h
      have hψ : ContDiffAt ℝ (2 * m : ℕ) (fun y : E ↦ y + a) x := by fun_prop
      exact h.comp x hψ
  have hlap : (iteratedLaplacian m (fun y ↦ f (y + a)) =ᶠ[𝓝 x] 0) ↔
      (iteratedLaplacian m f =ᶠ[𝓝 (x + a)] 0) := by
    rw [iteratedLaplacian_comp_add_right m f a]
    change (iteratedLaplacian m f ∘ Homeomorph.addRight a =ᶠ[𝓝 x]
        (0 : E → F) ∘ Homeomorph.addRight a) ↔
      (iteratedLaplacian m f =ᶠ[𝓝 ((Homeomorph.addRight a) x)] (0 : E → F))
    rw [← (Homeomorph.addRight a).map_nhds_eq x]
    exact (Filter.eventuallyEq_map (f := 𝓝 x) (m := Homeomorph.addRight a)
      (f₁ := iteratedLaplacian m f) (f₂ := (0 : E → F))).symm
  exact ⟨fun hf ↦ ⟨hcd.1 hf.1, hlap.1 hf.2⟩, fun hf ↦ ⟨hcd.2 hf.1, hlap.2 hf.2⟩⟩

/-- Polyharmonicity is invariant under nonzero origin-centered dilations. -/
theorem polyharmonicAt_comp_smul_right_iff {m : ℕ} {c : ℝ} (hc : c ≠ 0) :
    PolyharmonicAt m (fun y ↦ f (c • y)) x ↔ PolyharmonicAt m f (c • x) := by
  let l : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)
  have hfun : (fun y : E ↦ f (c • y)) = f ∘ l := by
    funext y
    simp [l]
  have hcd : ContDiffAt ℝ (2 * m : ℕ) (fun y ↦ f (c • y)) x ↔
      ContDiffAt ℝ (2 * m : ℕ) f (c • x) := by
    rw [hfun]
    have hcomp := l.contDiffAt_comp_iff (f := f) (n := (2 * m : ℕ)) (x := l x)
    rw [l.symm_apply_apply] at hcomp
    simpa [l] using hcomp
  have hlap : (iteratedLaplacian m (fun y ↦ f (c • y)) =ᶠ[𝓝 x] 0) ↔
      (iteratedLaplacian m f =ᶠ[𝓝 (c • x)] 0) := by
    rw [iteratedLaplacian_comp_smul_right m c f]
    have hpow : c ^ (2 * m) ≠ 0 := pow_ne_zero (2 * m) hc
    have hscale : ((fun y ↦ c ^ (2 * m) • iteratedLaplacian m f (c • y)) =ᶠ[𝓝 x] 0) ↔
        ((fun y ↦ iteratedLaplacian m f (c • y)) =ᶠ[𝓝 x] 0) := by
      constructor <;> intro h
      · exact h.mono fun y hy ↦ (smul_eq_zero.mp hy).resolve_left hpow
      · exact h.mono fun y hy ↦ by simp [hy]
    rw [hscale]
    change (iteratedLaplacian m f ∘ l.toHomeomorph =ᶠ[𝓝 x] (0 : E → F) ∘ l.toHomeomorph) ↔
      (iteratedLaplacian m f =ᶠ[𝓝 (l.toHomeomorph x)] (0 : E → F))
    rw [← l.toHomeomorph.map_nhds_eq x]
    exact (Filter.eventuallyEq_map (f := 𝓝 x) (m := l.toHomeomorph)
      (f₁ := iteratedLaplacian m f) (f₂ := (0 : E → F))).symm
  exact ⟨fun hf ↦ ⟨hcd.1 hf.1, hlap.1 hf.2⟩, fun hf ↦ ⟨hcd.2 hf.1, hlap.2 hf.2⟩⟩

/-!
## Non-Vacuity and Strict Hierarchy Witnesses on `ℝ²`
-/

open Gradient in
/-- Helper: the Laplacian of the squared `i`-th coordinate on `EuclideanSpace ℝ (Fin 2)` equals
`2`. -/
private theorem laplacian_coord_sq_fin2 (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i ^ 2) x = 2 := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i ^ 2) = fun y ↦ L y * L y := by
    funext y
    simp [L, sq]
  have hL : ContDiffAt ℝ 2 (⇑L) x := L.contDiff.contDiffAt
  have hΔL : Δ (⇑L) x = 0 := by
    rw [TauCeti.laplacian_eq_traceL]
    have hf : fderiv ℝ (⇑L) = fun _ ↦ L := funext fun _ ↦ L.fderiv
    rw [hf, fderiv_const_apply, map_zero]
  have hgradL : ∇ (⇑L) x = EuclideanSpace.basisFun (Fin 2) ℝ i := by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradient_left, L.fderiv]
    simp [L, EuclideanSpace.inner_single_left]
  rw [hfun, hL.laplacian_fun_mul hL, hΔL, hgradL]
  have hnorm :
      ⟪EuclideanSpace.basisFun (Fin 2) ℝ i, EuclideanSpace.basisFun (Fin 2) ℝ i⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one,
      one_pow]
  rw [hnorm]
  ring

/-- Non-vacuity witness for `PolyharmonicOnNhd 1` (harmonicity): `x ↦ x 0 ^ 2 - x 1 ^ 2` is
globally `1`-polyharmonic on `ℝ²`. -/
theorem polyharmonicOnNhd_one_sq_sub_sq :
    PolyharmonicOnNhd 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 - x 1 ^ 2) Set.univ := by
  intro x _
  have h0 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2) :=
    ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).pow 2
  have h1 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 ^ 2) :=
    ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).pow 2
  refine ⟨(h0.sub h1).contDiffAt, ?_⟩
  rw [iteratedLaplacian_one]
  refine Eventually.of_forall fun y ↦ ?_
  have hsub : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 2 - z 1 ^ 2) =
      (fun z ↦ z 0 ^ 2) - (fun z ↦ z 1 ^ 2) := rfl
  rw [hsub, h0.contDiffAt.laplacian_sub h1.contDiffAt, laplacian_coord_sq_fin2 0,
    laplacian_coord_sq_fin2 1, sub_self, Pi.zero_apply]

/-- The squared norm `x ↦ ‖x‖ ^ 2` on `ℝ²` is globally biharmonic (`2`-polyharmonic). -/
theorem polyharmonicOnNhd_two_norm_sq :
    PolyharmonicOnNhd 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) Set.univ := by
  intro x _
  have hcd : ContDiff ℝ (2 * 2 : ℕ) (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) :=
    contDiff_norm_sq ℝ
  refine ⟨hcd.contDiffAt, ?_⟩
  have hΔ : Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) = fun _ ↦ (4 : ℝ) := by
    funext y
    rw [TauCeti.laplacian_norm_sq]
    norm_num
  have h2 : iteratedLaplacian 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) = 0 := by
    rw [iteratedLaplacian_succ' 1, hΔ, iteratedLaplacian_one, laplacian_const]
  rw [h2]

/-- Strict separation of biharmonic from harmonic functions: `x ↦ ‖x‖ ^ 2` on `ℝ²` is not harmonic
at the origin. -/
theorem not_harmonicAt_norm_sq_zero :
    ¬ HarmonicAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) 0 := by
  intro h
  have h0 : Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) 0 = 0 := h.2.eq_of_nhds
  rw [TauCeti.laplacian_norm_sq] at h0
  norm_num at h0

/-- Helper: explicit formula for the Laplacian of `‖x‖ ^ 4` on `ℝ²`. -/
private theorem laplacian_norm_pow_four_fin2 :
    Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 4) =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ 16 * ‖y‖ ^ 2 := by
  funext y
  have hfun : (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 4) =
      fun z ↦ (fun t : ℝ ↦ t ^ 2) (‖z‖ ^ 2) := by
    funext z
    ring
  have hρ : ContDiff ℝ 2 (fun t : ℝ ↦ t ^ 2) := contDiff_id.pow 2
  have hd1 : deriv (fun t : ℝ ↦ t ^ 2) = fun t ↦ 2 * t := by
    funext t
    simp
  have hd2 : deriv (deriv (fun t : ℝ ↦ t ^ 2)) = fun _ ↦ (2 : ℝ) := by
    rw [hd1]
    funext t
    simp
  rw [hfun, hρ.contDiffAt.laplacian_comp_norm_sq, hd2, hd1]
  norm_num
  ring

/-- Helper: explicit formula for the bi-Laplacian of `‖x‖ ^ 4` on `ℝ²`. -/
private theorem iteratedLaplacian_two_norm_pow_four_fin2 :
    iteratedLaplacian 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 4) = fun _ ↦ (64 : ℝ) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedLaplacian_succ', laplacian_norm_pow_four_fin2,
    iteratedLaplacian_one]
  funext y
  have hsmul : (fun z : EuclideanSpace ℝ (Fin 2) ↦ 16 * ‖z‖ ^ 2) =
      (16 : ℝ) • (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) := rfl
  rw [hsmul, laplacian_smul (16 : ℝ) (contDiff_norm_sq ℝ).contDiffAt, TauCeti.laplacian_norm_sq]
  norm_num

/-- The fourth power of the norm `x ↦ ‖x‖ ^ 4` on `ℝ²` is globally `3`-polyharmonic. -/
theorem polyharmonicOnNhd_three_norm_sq_sq :
    PolyharmonicOnNhd 3 (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 4) Set.univ := by
  intro x _
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 4) = fun y ↦ (‖y‖ ^ 2) ^ 2 := by
    funext y
    ring
  have hcd : ContDiff ℝ (2 * 3 : ℕ) (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 4) := by
    rw [hfun]
    exact (contDiff_norm_sq ℝ).pow 2
  refine ⟨hcd.contDiffAt, ?_⟩
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedLaplacian_succ,
    iteratedLaplacian_two_norm_pow_four_fin2, laplacian_const]

/-- Strict separation of `3`-polyharmonic from biharmonic functions: `x ↦ ‖x‖ ^ 4` on `ℝ²` is not
biharmonic at the origin. -/
theorem not_polyharmonicAt_two_norm_sq_sq_zero :
    ¬ PolyharmonicAt 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 4) 0 := by
  intro h
  have h0 : iteratedLaplacian 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 4) 0 = 0 :=
    h.iteratedLaplacian_eq_zero
  rw [iteratedLaplacian_two_norm_pow_four_fin2] at h0
  norm_num at h0

end InnerProductSpace
