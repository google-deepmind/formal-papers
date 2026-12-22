module

public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Pointwise Higher-Order Fréchet Differentiability and Peano's Taylor Theorem

Pointwise $k$-times Fréchet differentiability `IteratedFDerivDifferentiableAt` over an arbitrary
nontrivially normed field $\mathbb{k}$ and its real specialization `IteratedDifferentiableAt`,
symmetry of iterated Fréchet derivatives without $C^k$ continuity, and Peano's vector-valued
Taylor theorem (`peanoTaylorPoly` and `IteratedDifferentiableAt.taylor_isLittleO`).

## Main declarations

* `PaperLib.PeanoTaylor.IteratedFDerivDifferentiableAt`,
  `PaperLib.PeanoTaylor.iteratedFDerivDifferentiableAt_def`,
  `PaperLib.PeanoTaylor.iteratedFDerivDifferentiableAt_zero`,
  `PaperLib.PeanoTaylor.iteratedFDerivDifferentiableAt_one`,
  `PaperLib.PeanoTaylor.iteratedFDerivDifferentiableAt_two_iff`,
  `PaperLib.PeanoTaylor.iteratedFDerivDifferentiableAt_three_iff`,
  `PaperLib.PeanoTaylor.iteratedFDerivDifferentiableAt_succ_iff`,
  `PaperLib.PeanoTaylor.IteratedFDerivDifferentiableAt.of_le`,
  `PaperLib.PeanoTaylor.IteratedFDerivDifferentiableAt.eventually_iteratedFDerivDifferentiableAt`,
  `PaperLib.PeanoTaylor.IteratedFDerivDifferentiableAt.differentiableAt_iteratedFDeriv`,
  `PaperLib.PeanoTaylor.IteratedFDerivDifferentiableAt.differentiableAt`,
  `PaperLib.PeanoTaylor.IteratedFDerivDifferentiableAt.continuousAt`,
  `PaperLib.PeanoTaylor.IteratedFDerivDifferentiableAt.differentiableAt_fderiv`,
  `PaperLib.PeanoTaylor.IteratedFDerivDifferentiableAt.differentiableAt_fderiv_two`,
  `PaperLib.PeanoTaylor.IteratedFDerivDifferentiableAt.eventually_differentiableAt`,
  `PaperLib.PeanoTaylor.IteratedFDerivDifferentiableAt.fderiv`,
  `PaperLib.PeanoTaylor.iteratedFDerivDifferentiableAt_succ_iff_fderiv`,
  `PaperLib.PeanoTaylor.ContDiffAt.iteratedFDerivDifferentiableAt`,
  `PaperLib.PeanoTaylor.IteratedFDerivDifferentiableAt.congr_of_eventuallyEq`,
  `PaperLib.PeanoTaylor.eventuallyEq_iteratedFDerivDifferentiableAt_iff`,
  `PaperLib.PeanoTaylor.iteratedFDerivDifferentiableAt_const`,
  `PaperLib.PeanoTaylor.IteratedFDerivDifferentiableAt.add`,
  `PaperLib.PeanoTaylor.IteratedFDerivDifferentiableAt.iteratedFDeriv_add`,
  `PaperLib.PeanoTaylor.IteratedFDerivDifferentiableAt.neg`,
  `PaperLib.PeanoTaylor.IteratedFDerivDifferentiableAt.sub`,
  `PaperLib.PeanoTaylor.IteratedFDerivDifferentiableAt.iteratedFDeriv_sub`,
  `PaperLib.PeanoTaylor.IteratedFDerivDifferentiableAt.const_smul`,
  `PaperLib.PeanoTaylor.IteratedFDerivDifferentiableAt.continuousLinearMap_comp`.
* `PaperLib.PeanoTaylor.IteratedDifferentiableAt`,
  `PaperLib.PeanoTaylor.iteratedDifferentiableAt_iff_iteratedFDerivDifferentiableAt`,
  `PaperLib.PeanoTaylor.iteratedDifferentiableAt_def`,
  `PaperLib.PeanoTaylor.iteratedDifferentiableAt_zero`,
  `PaperLib.PeanoTaylor.iteratedDifferentiableAt_one`,
  `PaperLib.PeanoTaylor.iteratedDifferentiableAt_two_iff`,
  `PaperLib.PeanoTaylor.iteratedDifferentiableAt_three_iff`,
  `PaperLib.PeanoTaylor.iteratedDifferentiableAt_succ_iff`,
  `PaperLib.PeanoTaylor.IteratedDifferentiableAt.of_le`,
  `PaperLib.PeanoTaylor.IteratedDifferentiableAt.differentiableAt`,
  `PaperLib.PeanoTaylor.IteratedDifferentiableAt.continuousAt`,
  `PaperLib.PeanoTaylor.IteratedDifferentiableAt.differentiableAt_iteratedFDeriv`,
  `PaperLib.PeanoTaylor.IteratedDifferentiableAt.eventually_iteratedDifferentiableAt`,
  `PaperLib.PeanoTaylor.IteratedDifferentiableAt.differentiableAt_fderiv`,
  `PaperLib.PeanoTaylor.IteratedDifferentiableAt.differentiableAt_fderiv_two`,
  `PaperLib.PeanoTaylor.IteratedDifferentiableAt.eventually_differentiableAt`,
  `PaperLib.PeanoTaylor.IteratedDifferentiableAt.fderiv`,
  `PaperLib.PeanoTaylor.iteratedDifferentiableAt_succ_iff_fderiv`,
  `PaperLib.PeanoTaylor.ContDiffAt.iteratedDifferentiableAt`,
  `PaperLib.PeanoTaylor.IteratedDifferentiableAt.congr_of_eventuallyEq`,
  `PaperLib.PeanoTaylor.iteratedDifferentiableAt_const`,
  `PaperLib.PeanoTaylor.IteratedDifferentiableAt.add`,
  `PaperLib.PeanoTaylor.IteratedDifferentiableAt.iteratedFDeriv_add`,
  `PaperLib.PeanoTaylor.IteratedDifferentiableAt.neg`,
  `PaperLib.PeanoTaylor.IteratedDifferentiableAt.sub`,
  `PaperLib.PeanoTaylor.IteratedDifferentiableAt.iteratedFDeriv_sub`,
  `PaperLib.PeanoTaylor.IteratedDifferentiableAt.const_smul`,
  `PaperLib.PeanoTaylor.IteratedDifferentiableAt.continuousLinearMap_comp`.
* `PaperLib.PeanoTaylor.IteratedDifferentiableAt.iteratedFDeriv_perm_eq`: symmetry of $j$-th
  Fréchet derivatives at a point under `IteratedDifferentiableAt k f x` (`j ≤ k`) without
  assuming $C^j$ continuity.
* `PaperLib.PeanoTaylor.peanoTaylorPoly`, `PaperLib.PeanoTaylor.peanoTaylorPoly_def`,
  `PaperLib.PeanoTaylor.peanoTaylorPoly_zero`, `PaperLib.PeanoTaylor.peanoTaylorPoly_succ`,
  `PaperLib.PeanoTaylor.peanoTaylorPoly_self`,
  `PaperLib.PeanoTaylor.peanoTaylorPoly_eq_add_sum_Icc`,
  `PaperLib.PeanoTaylor.peanoTaylorPoly_one`, `PaperLib.PeanoTaylor.peanoTaylorPoly_two`,
  `PaperLib.PeanoTaylor.hasFDerivAt_peanoTaylorPoly`,
  `PaperLib.PeanoTaylor.fderiv_peanoTaylorPoly_eq`,
  `PaperLib.PeanoTaylor.IteratedDifferentiableAt.taylor_isLittleO`.

## References

* J. Dieudonné, *Foundations of Modern Analysis*, Elsevier, 1969,
  `doi:10.1016/s0079-8169(08)x6009-x`.
* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*,
  Revised Edition, CRC Press, 2015, `doi:10.1201/b18333`.
* L. M. Graves, *Riemann integration and Taylor's theorem in general analysis*,
  Trans. Amer. Math. Soc. **29** (1927), no. 1, 163–177,
  `doi:10.1090/s0002-9947-1927-1501382-x`.
* H. W. Oliver, *The exact Peano derivative*,
  Trans. Amer. Math. Soc. **76** (1954), no. 3, 444–456,
  `doi:10.1090/s0002-9947-1954-0062207-1`.
* Valentin V. Gorokhovik, *High order tangent vectors to sets with applications to constrained
  optimization problems*, arXiv:2208.05235 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.PeanoTaylor

noncomputable section

open Asymptotics Filter Set Topology
open scoped ContDiff Nat

/-! ### 1. Pointwise $k$-times Fréchet differentiability -/

section IteratedFDerivDifferentiableAt

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Pointwise `k`-times `𝕜`-Fréchet differentiability of `f : E → F` at `x : E`:
for `k = 0` it holds unconditionally; for `k + 1` it requires
`IteratedFDerivDifferentiableAt 𝕜 k f` on a neighborhood of `x` together with `𝕜`-Fréchet
differentiability of `iteratedFDeriv 𝕜 k f` at `x`. -/
def IteratedFDerivDifferentiableAt : ℕ → (E → F) → E → Prop
  | 0, _, _ => True
  | k + 1, f, x =>
    (∀ᶠ y in 𝓝 x, IteratedFDerivDifferentiableAt k f y) ∧
      DifferentiableAt 𝕜 (iteratedFDeriv 𝕜 k f) x

/-- Definitional characterization of `IteratedFDerivDifferentiableAt`. -/
theorem iteratedFDerivDifferentiableAt_def (k : ℕ) (f : E → F) (x : E) :
    IteratedFDerivDifferentiableAt 𝕜 k f x ↔
      match k with
      | 0 => True
      | k + 1 =>
        (∀ᶠ y in 𝓝 x, IteratedFDerivDifferentiableAt 𝕜 k f y) ∧
          DifferentiableAt 𝕜 (iteratedFDeriv 𝕜 k f) x := by
  cases k <;> rfl

/-- Zero-order pointwise differentiability holds unconditionally. -/
@[simp]
theorem iteratedFDerivDifferentiableAt_zero (f : E → F) (x : E) :
    IteratedFDerivDifferentiableAt 𝕜 0 f x := trivial

/-- Recursive characterization of `IteratedFDerivDifferentiableAt 𝕜 (k + 1)`. -/
theorem iteratedFDerivDifferentiableAt_succ_iff (k : ℕ) (f : E → F) (x : E) :
    IteratedFDerivDifferentiableAt 𝕜 (k + 1) f x ↔
      (∀ᶠ y in 𝓝 x, IteratedFDerivDifferentiableAt 𝕜 k f y) ∧
        DifferentiableAt 𝕜 (iteratedFDeriv 𝕜 k f) x := Iff.rfl

variable {𝕜}

private theorem iteratedFDeriv_one_eq_comp_field (f : E → F) :
    iteratedFDeriv 𝕜 1 f =
      (continuousMultilinearCurryFin1 𝕜 E F).symm ∘ fderiv 𝕜 f := by
  ext y m
  simp [iteratedFDeriv_one_apply]

private theorem iteratedFDeriv_two_eq_comp_field (f : E → F) :
    iteratedFDeriv 𝕜 2 f =
      ((continuousMultilinearCurryRightEquiv' 𝕜 1 E F).trans
        (continuousMultilinearCurryFin1 𝕜 E (E →L[𝕜] F))).symm ∘
        fderiv 𝕜 (fderiv 𝕜 f) := by
  ext y m
  simp [iteratedFDeriv_two_apply, Fin.init]

/-- First-order pointwise differentiability coincides with `DifferentiableAt 𝕜 f x`. -/
@[simp]
theorem iteratedFDerivDifferentiableAt_one (f : E → F) (x : E) :
    IteratedFDerivDifferentiableAt 𝕜 1 f x ↔ DifferentiableAt 𝕜 f x := by
  rw [iteratedFDerivDifferentiableAt_succ_iff, iteratedFDeriv_zero_eq_comp,
    (continuousMultilinearCurryFin0 𝕜 E F).symm.comp_differentiableAt_iff]
  simp

/-- Second-order pointwise differentiability in terms of `fderiv 𝕜 f`. -/
theorem iteratedFDerivDifferentiableAt_two_iff (f : E → F) (x : E) :
    IteratedFDerivDifferentiableAt 𝕜 2 f x ↔
      (∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 f y) ∧ DifferentiableAt 𝕜 (fderiv 𝕜 f) x := by
  rw [iteratedFDerivDifferentiableAt_succ_iff]
  simp_rw [iteratedFDerivDifferentiableAt_one, iteratedFDeriv_one_eq_comp_field,
    (continuousMultilinearCurryFin1 𝕜 E F).symm.comp_differentiableAt_iff]

/-- Third-order pointwise differentiability in terms of nested `fderiv 𝕜`. -/
theorem iteratedFDerivDifferentiableAt_three_iff (f : E → F) (x : E) :
    IteratedFDerivDifferentiableAt 𝕜 3 f x ↔
      (∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 f y) ∧
        (∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 (fderiv 𝕜 f) y) ∧
          DifferentiableAt 𝕜 (fderiv 𝕜 (fderiv 𝕜 f)) x := by
  rw [iteratedFDerivDifferentiableAt_succ_iff]
  simp_rw [iteratedFDerivDifferentiableAt_two_iff, eventually_and,
    iteratedFDeriv_two_eq_comp_field, LinearIsometryEquiv.comp_differentiableAt_iff]
  refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1.self_of_nhds, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨?_, h2⟩, h3⟩⟩
  exact eventually_eventually_nhds.mpr h1

/-- Monotonicity of `IteratedFDerivDifferentiableAt` in the differentiability order `m ≤ k`. -/
theorem IteratedFDerivDifferentiableAt.of_le {m k : ℕ} {f : E → F} {x : E}
    (hf : IteratedFDerivDifferentiableAt 𝕜 k f x) (hmk : m ≤ k) :
    IteratedFDerivDifferentiableAt 𝕜 m f x := by
  induction k with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmk
    exact hf
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hmk with rfl | hlt
    · exact hf
    · exact ih ((iteratedFDerivDifferentiableAt_succ_iff 𝕜 k f x).mp hf).1.self_of_nhds
        (Nat.le_of_lt_succ hlt)

/-- Strict lower-order pointwise differentiability holds on a neighborhood of `x`. -/
theorem IteratedFDerivDifferentiableAt.eventually_iteratedFDerivDifferentiableAt
    {j k : ℕ} {f : E → F} {x : E}
    (hf : IteratedFDerivDifferentiableAt 𝕜 k f x) (hjk : j < k) :
    ∀ᶠ y in 𝓝 x, IteratedFDerivDifferentiableAt 𝕜 j f y :=
  ((iteratedFDerivDifferentiableAt_succ_iff 𝕜 j f x).mp (hf.of_le hjk)).1

/-- Every `j`-th iterated Fréchet derivative with `j < k` is differentiable at `x`. -/
theorem IteratedFDerivDifferentiableAt.differentiableAt_iteratedFDeriv
    {j k : ℕ} {f : E → F} {x : E}
    (hf : IteratedFDerivDifferentiableAt 𝕜 k f x) (hjk : j < k) :
    DifferentiableAt 𝕜 (iteratedFDeriv 𝕜 j f) x :=
  ((iteratedFDerivDifferentiableAt_succ_iff 𝕜 j f x).mp (hf.of_le hjk)).2

/-- If `1 ≤ k`, `IteratedFDerivDifferentiableAt 𝕜 k f x` implies `DifferentiableAt 𝕜 f x`. -/
theorem IteratedFDerivDifferentiableAt.differentiableAt {k : ℕ} {f : E → F} {x : E}
    (hf : IteratedFDerivDifferentiableAt 𝕜 k f x) (hk : 1 ≤ k) : DifferentiableAt 𝕜 f x :=
  (iteratedFDerivDifferentiableAt_one f x).mp (hf.of_le hk)

/-- If `1 ≤ k`, `IteratedFDerivDifferentiableAt 𝕜 k f x` implies `ContinuousAt f x`. -/
theorem IteratedFDerivDifferentiableAt.continuousAt {k : ℕ} {f : E → F} {x : E}
    (hf : IteratedFDerivDifferentiableAt 𝕜 k f x) (hk : 1 ≤ k) : ContinuousAt f x :=
  (hf.differentiableAt hk).continuousAt

/-- If `2 ≤ k`, `fderiv 𝕜 f` is differentiable at `x`. -/
theorem IteratedFDerivDifferentiableAt.differentiableAt_fderiv {k : ℕ} {f : E → F} {x : E}
    (hf : IteratedFDerivDifferentiableAt 𝕜 k f x) (hk : 2 ≤ k) :
    DifferentiableAt 𝕜 (fderiv 𝕜 f) x :=
  ((iteratedFDerivDifferentiableAt_two_iff f x).mp (hf.of_le hk)).2

/-- If `3 ≤ k`, `fderiv 𝕜 (fderiv 𝕜 f)` is differentiable at `x`. -/
theorem IteratedFDerivDifferentiableAt.differentiableAt_fderiv_two {k : ℕ} {f : E → F} {x : E}
    (hf : IteratedFDerivDifferentiableAt 𝕜 k f x) (hk : 3 ≤ k) :
    DifferentiableAt 𝕜 (fderiv 𝕜 (fderiv 𝕜 f)) x :=
  ((iteratedFDerivDifferentiableAt_three_iff f x).mp (hf.of_le hk)).2.2

/-- If `2 ≤ k`, `f` is differentiable on a neighborhood of `x`. -/
theorem IteratedFDerivDifferentiableAt.eventually_differentiableAt {k : ℕ} {f : E → F} {x : E}
    (hf : IteratedFDerivDifferentiableAt 𝕜 k f x) (hk : 2 ≤ k) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 f y :=
  ((iteratedFDerivDifferentiableAt_two_iff f x).mp (hf.of_le hk)).1

private theorem differentiableAt_iteratedFDeriv_succ_iff_field (k : ℕ) (f : E → F) (x : E) :
    DifferentiableAt 𝕜 (iteratedFDeriv 𝕜 (k + 1) f) x ↔
      DifferentiableAt 𝕜 (iteratedFDeriv 𝕜 k (fderiv 𝕜 f)) x := by
  have heq : iteratedFDeriv 𝕜 (k + 1) f =
      (continuousMultilinearCurryRightEquiv' 𝕜 k E F).symm ∘ iteratedFDeriv 𝕜 k (fderiv 𝕜 f) :=
    funext fun _ ↦ iteratedFDeriv_succ_eq_comp_right
  rw [heq, LinearIsometryEquiv.comp_differentiableAt_iff]

/-- Inductive equivalence reducing `IteratedFDerivDifferentiableAt 𝕜 (k + 1) f x` to neighborhood
differentiability of `f` and `IteratedFDerivDifferentiableAt 𝕜 k (fderiv 𝕜 f) x`, for `1 ≤ k`. -/
theorem iteratedFDerivDifferentiableAt_succ_iff_fderiv {k : ℕ} (hk : 1 ≤ k) (f : E → F) (x : E) :
    IteratedFDerivDifferentiableAt 𝕜 (k + 1) f x ↔
      (∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 f y) ∧
        IteratedFDerivDifferentiableAt 𝕜 k (fderiv 𝕜 f) x := by
  induction k, hk using Nat.le_induction generalizing x with
  | base =>
    rw [iteratedFDerivDifferentiableAt_two_iff, iteratedFDerivDifferentiableAt_one]
  | succ m hm ih =>
    rw [iteratedFDerivDifferentiableAt_succ_iff, iteratedFDerivDifferentiableAt_succ_iff]
    simp_rw [ih, eventually_and, differentiableAt_iteratedFDeriv_succ_iff_field]
    refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1.self_of_nhds, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨?_, h2⟩, h3⟩⟩
    exact eventually_eventually_nhds.mpr h1

/-- Transferring `IteratedFDerivDifferentiableAt 𝕜 k f x` (`1 ≤ k`) to `fderiv 𝕜 f` of order
`k - 1`. -/
theorem IteratedFDerivDifferentiableAt.fderiv {k : ℕ} {f : E → F} {x : E}
    (hf : IteratedFDerivDifferentiableAt 𝕜 k f x) (hk : 1 ≤ k) :
    IteratedFDerivDifferentiableAt 𝕜 (k - 1) (fderiv 𝕜 f) x := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · exact iteratedFDerivDifferentiableAt_zero 𝕜 _ _
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - 1 ≠ 0)
    have hkm : k = m + 1 + 1 := by omega
    rw [hm]
    rw [hkm] at hf
    exact ((iteratedFDerivDifferentiableAt_succ_iff_fderiv (Nat.succ_pos m) f x).mp hf).2

private theorem contDiffAt_nat_iteratedFDerivDifferentiableAt :
    ∀ (k : ℕ) {f : E → F} {x : E},
      ContDiffAt 𝕜 k f x → IteratedFDerivDifferentiableAt 𝕜 k f x
  | 0, _, _, _ => iteratedFDerivDifferentiableAt_zero 𝕜 _ _
  | k + 1, f, x, hf => by
    rw [iteratedFDerivDifferentiableAt_succ_iff]
    refine ⟨?_, hf.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)⟩
    exact (hf.eventually (by simp)).mono fun y hy ↦
      contDiffAt_nat_iteratedFDerivDifferentiableAt k
        (hy.of_le (by exact_mod_cast Nat.le_succ k))

/-- Every `ContDiffAt 𝕜 n f x` function with `(k : ℕ∞ω) ≤ n` satisfies
`IteratedFDerivDifferentiableAt 𝕜 k f x`. -/
theorem ContDiffAt.iteratedFDerivDifferentiableAt {n : ℕ∞ω} {k : ℕ} {f : E → F} {x : E}
    (hf : ContDiffAt 𝕜 n f x) (hk : (k : ℕ∞ω) ≤ n) :
    IteratedFDerivDifferentiableAt 𝕜 k f x :=
  contDiffAt_nat_iteratedFDerivDifferentiableAt k (hf.of_le hk)

private theorem eventuallyEq_iteratedFDeriv {f g : E → F} {x : E}
    (hfg : g =ᶠ[𝓝 x] f) : ∀ k : ℕ, iteratedFDeriv 𝕜 k g =ᶠ[𝓝 x] iteratedFDeriv 𝕜 k f
  | 0 => hfg.mono fun y hy ↦ by ext m; simp [hy]
  | k + 1 =>
    (eventuallyEq_iteratedFDeriv hfg k).fderiv.mono fun y hy ↦ by
      ext v
      rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left, hy]

/-- Germ invariance of `IteratedFDerivDifferentiableAt` under equality on a neighborhood of `x`.
-/
theorem IteratedFDerivDifferentiableAt.congr_of_eventuallyEq {k : ℕ} {f g : E → F} {x : E}
    (hf : IteratedFDerivDifferentiableAt 𝕜 k f x) (hfg : g =ᶠ[𝓝 x] f) :
    IteratedFDerivDifferentiableAt 𝕜 k g x := by
  induction k generalizing x with
  | zero => exact iteratedFDerivDifferentiableAt_zero 𝕜 _ _
  | succ k ih =>
    rw [iteratedFDerivDifferentiableAt_succ_iff] at hf ⊢
    refine ⟨?_, hf.2.congr_of_eventuallyEq (eventuallyEq_iteratedFDeriv (𝕜 := 𝕜) hfg k)⟩
    filter_upwards [hf.1, hfg.eventually_nhds] with y hy hgy
    exact ih hy hgy

/-- Two maps agreeing on a neighborhood of `x` have equivalent `k`-th order pointwise Fréchet
differentiability at `x`. -/
theorem eventuallyEq_iteratedFDerivDifferentiableAt_iff {k : ℕ} {f g : E → F} {x : E}
    (hfg : f =ᶠ[𝓝 x] g) :
    IteratedFDerivDifferentiableAt 𝕜 k f x ↔ IteratedFDerivDifferentiableAt 𝕜 k g x :=
  ⟨fun h ↦ h.congr_of_eventuallyEq hfg.symm, fun h ↦ h.congr_of_eventuallyEq hfg⟩

/-- Constant functions are `IteratedFDerivDifferentiableAt 𝕜 k` for all `k`. -/
theorem iteratedFDerivDifferentiableAt_const (k : ℕ) (c : F) (x : E) :
    IteratedFDerivDifferentiableAt 𝕜 k (fun _ : E ↦ c) x := by
  induction k generalizing x with
  | zero => exact iteratedFDerivDifferentiableAt_zero 𝕜 _ _
  | succ k ih =>
    rw [iteratedFDerivDifferentiableAt_succ_iff]
    refine ⟨Eventually.of_forall fun y ↦ ih y, ?_⟩
    cases k with
    | zero =>
      rw [iteratedFDeriv_zero_eq_comp]
      exact (differentiableAt_const _ :
        DifferentiableAt 𝕜 (fun _ : E ↦ (continuousMultilinearCurryFin0 𝕜 E F).symm c) x)
    | succ m =>
      have hconst : iteratedFDeriv 𝕜 (m + 1) (fun _ : E ↦ c) = 0 :=
        iteratedFDeriv_succ_const m c
      rw [hconst]
      exact differentiableAt_const _

private theorem iteratedFDerivDifferentiableAt_add_and_eq :
    ∀ (k : ℕ) {f g : E → F} {x : E},
      IteratedFDerivDifferentiableAt 𝕜 k f x → IteratedFDerivDifferentiableAt 𝕜 k g x →
        IteratedFDerivDifferentiableAt 𝕜 k (fun y ↦ f y + g y) x ∧
          iteratedFDeriv 𝕜 k (fun y ↦ f y + g y) x =
            iteratedFDeriv 𝕜 k f x + iteratedFDeriv 𝕜 k g x := by
  intro k
  induction k with
  | zero =>
    intro f g x _ _
    refine ⟨iteratedFDerivDifferentiableAt_zero 𝕜 _ _, ?_⟩
    ext m
    simp
  | succ k ih =>
    intro f g x hf hg
    have hf_ev := ((iteratedFDerivDifferentiableAt_succ_iff 𝕜 k f x).mp hf).1
    have hg_ev := ((iteratedFDerivDifferentiableAt_succ_iff 𝕜 k g x).mp hg).1
    have hf_d := ((iteratedFDerivDifferentiableAt_succ_iff 𝕜 k f x).mp hf).2
    have hg_d := ((iteratedFDerivDifferentiableAt_succ_iff 𝕜 k g x).mp hg).2
    have hev : iteratedFDeriv 𝕜 k (fun y ↦ f y + g y) =ᶠ[𝓝 x]
        fun y ↦ iteratedFDeriv 𝕜 k f y + iteratedFDeriv 𝕜 k g y := by
      filter_upwards [hf_ev, hg_ev] with y hfy hgy
      exact (ih hfy hgy).2
    have hdiff_k : DifferentiableAt 𝕜 (iteratedFDeriv 𝕜 k (fun y ↦ f y + g y)) x :=
      (hf_d.add hg_d).congr_of_eventuallyEq hev
    refine ⟨⟨?_, hdiff_k⟩, ?_⟩
    · filter_upwards [hf_ev, hg_ev] with y hfy hgy
      exact (ih hfy hgy).1
    · ext m
      rw [iteratedFDeriv_succ_apply_left, hev.fderiv_eq, fderiv_fun_add hf_d hg_d,
        add_apply, add_apply]
      rfl

/-- Closure of `IteratedFDerivDifferentiableAt 𝕜 k` under pointwise addition. -/
theorem IteratedFDerivDifferentiableAt.add {k : ℕ} {f g : E → F} {x : E}
    (hf : IteratedFDerivDifferentiableAt 𝕜 k f x)
    (hg : IteratedFDerivDifferentiableAt 𝕜 k g x) :
    IteratedFDerivDifferentiableAt 𝕜 k (fun y ↦ f y + g y) x :=
  (iteratedFDerivDifferentiableAt_add_and_eq k hf hg).1

/-- Additivity of `iteratedFDeriv 𝕜 k` under `IteratedFDerivDifferentiableAt 𝕜 k`. -/
theorem IteratedFDerivDifferentiableAt.iteratedFDeriv_add {k : ℕ} {f g : E → F} {x : E}
    (hf : IteratedFDerivDifferentiableAt 𝕜 k f x)
    (hg : IteratedFDerivDifferentiableAt 𝕜 k g x) :
    iteratedFDeriv 𝕜 k (fun y ↦ f y + g y) x =
      iteratedFDeriv 𝕜 k f x + iteratedFDeriv 𝕜 k g x :=
  (iteratedFDerivDifferentiableAt_add_and_eq k hf hg).2

/-- Closure of `IteratedFDerivDifferentiableAt 𝕜 k` under pointwise negation. -/
theorem IteratedFDerivDifferentiableAt.neg {k : ℕ} {f : E → F} {x : E}
    (hf : IteratedFDerivDifferentiableAt 𝕜 k f x) :
    IteratedFDerivDifferentiableAt 𝕜 k (fun y ↦ -f y) x := by
  induction k generalizing x with
  | zero => exact iteratedFDerivDifferentiableAt_zero 𝕜 _ _
  | succ k ih =>
    rw [iteratedFDerivDifferentiableAt_succ_iff] at hf ⊢
    refine ⟨hf.1.mono fun y hy ↦ ih hy, ?_⟩
    rw [show iteratedFDeriv 𝕜 k (fun y ↦ -f y) = -iteratedFDeriv 𝕜 k f from iteratedFDeriv_neg]
    exact hf.2.neg

/-- Closure of `IteratedFDerivDifferentiableAt 𝕜 k` under pointwise subtraction. -/
theorem IteratedFDerivDifferentiableAt.sub {k : ℕ} {f g : E → F} {x : E}
    (hf : IteratedFDerivDifferentiableAt 𝕜 k f x)
    (hg : IteratedFDerivDifferentiableAt 𝕜 k g x) :
    IteratedFDerivDifferentiableAt 𝕜 k (fun y ↦ f y - g y) x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Subtractivity of `iteratedFDeriv 𝕜 k` under `IteratedFDerivDifferentiableAt 𝕜 k`. -/
theorem IteratedFDerivDifferentiableAt.iteratedFDeriv_sub {k : ℕ} {f g : E → F} {x : E}
    (hf : IteratedFDerivDifferentiableAt 𝕜 k f x)
    (hg : IteratedFDerivDifferentiableAt 𝕜 k g x) :
    iteratedFDeriv 𝕜 k (fun y ↦ f y - g y) x =
      iteratedFDeriv 𝕜 k f x - iteratedFDeriv 𝕜 k g x := by
  rw [show (fun y ↦ f y - g y) = fun y ↦ f y + (-g y) from funext fun _ ↦ sub_eq_add_neg _ _,
    hf.iteratedFDeriv_add hg.neg, show iteratedFDeriv 𝕜 k (fun y ↦ -g y) x =
      -iteratedFDeriv 𝕜 k g x from iteratedFDeriv_neg_apply, sub_eq_add_neg]

private theorem iteratedFDerivDifferentiableAt_const_smul_and_eq
    {R : Type*} [Monoid R] [DistribMulAction R F] [SMulCommClass 𝕜 R F]
    [ContinuousConstSMul R F] (c : R) :
    ∀ (k : ℕ) {f : E → F} {x : E},
      IteratedFDerivDifferentiableAt 𝕜 k f x →
        IteratedFDerivDifferentiableAt 𝕜 k (fun y ↦ c • f y) x ∧
          iteratedFDeriv 𝕜 k (fun y ↦ c • f y) x = c • iteratedFDeriv 𝕜 k f x := by
  intro k
  induction k with
  | zero =>
    intro f x _
    refine ⟨iteratedFDerivDifferentiableAt_zero 𝕜 _ _, ?_⟩
    ext m
    simp
  | succ k ih =>
    intro f x hf
    have hf_ev := ((iteratedFDerivDifferentiableAt_succ_iff 𝕜 k f x).mp hf).1
    have hf_d := ((iteratedFDerivDifferentiableAt_succ_iff 𝕜 k f x).mp hf).2
    have hev : iteratedFDeriv 𝕜 k (fun y ↦ c • f y) =ᶠ[𝓝 x]
        fun y ↦ c • iteratedFDeriv 𝕜 k f y :=
      hf_ev.mono fun y hy ↦ (ih hy).2
    have hdiff_k : DifferentiableAt 𝕜 (iteratedFDeriv 𝕜 k (fun y ↦ c • f y)) x :=
      (hf_d.const_smul c).congr_of_eventuallyEq hev
    refine ⟨⟨hf_ev.mono fun y hy ↦ (ih hy).1, hdiff_k⟩, ?_⟩
    ext m
    have hfd : fderiv 𝕜 (fun y ↦ c • iteratedFDeriv 𝕜 k f y) x =
        c • fderiv 𝕜 (iteratedFDeriv 𝕜 k f) x :=
      fderiv_const_smul hf_d c
    rw [iteratedFDeriv_succ_apply_left, hev.fderiv_eq, hfd,
      smul_apply, smul_apply, smul_apply, iteratedFDeriv_succ_apply_left]

/-- Closure of `IteratedFDerivDifferentiableAt 𝕜 k` under continuous `𝕜`-commuting scalar
multiplication. -/
theorem IteratedFDerivDifferentiableAt.const_smul
    {R : Type*} [Monoid R] [DistribMulAction R F] [SMulCommClass 𝕜 R F] [ContinuousConstSMul R F]
    {k : ℕ} {f : E → F} {x : E} (hf : IteratedFDerivDifferentiableAt 𝕜 k f x) (c : R) :
    IteratedFDerivDifferentiableAt 𝕜 k (fun y ↦ c • f y) x :=
  (iteratedFDerivDifferentiableAt_const_smul_and_eq c k hf).1

/-- Closure of `IteratedFDerivDifferentiableAt 𝕜 k` under post-composition by a continuous linear
map. -/
theorem IteratedFDerivDifferentiableAt.continuousLinearMap_comp {k : ℕ} {f : E → F} {x : E}
    (g : F →L[𝕜] G) (hf : IteratedFDerivDifferentiableAt 𝕜 k f x) :
    IteratedFDerivDifferentiableAt 𝕜 k (fun y ↦ g (f y)) x := by
  suffices h : ∀ (m : ℕ) {y : E}, IteratedFDerivDifferentiableAt 𝕜 m f y →
      IteratedFDerivDifferentiableAt 𝕜 m (fun z ↦ g (f z)) y ∧
        iteratedFDeriv 𝕜 m (fun z ↦ g (f z)) y =
          g.compContinuousMultilinearMap (iteratedFDeriv 𝕜 m f y) from
    (h k hf).1
  intro m
  induction m with
  | zero =>
    intro y _
    refine ⟨iteratedFDerivDifferentiableAt_zero 𝕜 _ _, ?_⟩
    ext v
    simp
  | succ m ih =>
    intro y hy
    rw [iteratedFDerivDifferentiableAt_succ_iff] at hy
    let L := ContinuousLinearMap.compContinuousMultilinearMapL 𝕜 (fun _ : Fin m ↦ E) F G g
    have hev : iteratedFDeriv 𝕜 m (fun z ↦ g (f z)) =ᶠ[𝓝 y]
        fun z ↦ L (iteratedFDeriv 𝕜 m f z) :=
      hy.1.mono fun z hz ↦ (ih hz).2
    have hcomp : DifferentiableAt 𝕜 (fun z ↦ L (iteratedFDeriv 𝕜 m f z)) y :=
      L.differentiableAt.comp y hy.2
    refine ⟨⟨hy.1.mono fun z hz ↦ (ih hz).1, hcomp.congr_of_eventuallyEq hev⟩, ?_⟩
    ext v
    have hfderiv : _root_.fderiv 𝕜 (iteratedFDeriv 𝕜 m fun z ↦ g (f z)) y =
        L ∘L _root_.fderiv 𝕜 (iteratedFDeriv 𝕜 m f) y := by
      rw [hev.fderiv_eq]
      exact (L.hasFDerivAt.comp y hy.2.hasFDerivAt).fderiv
    rw [iteratedFDeriv_succ_apply_left, hfderiv]
    rfl

end IteratedFDerivDifferentiableAt

section IteratedDifferentiableAt

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Pointwise `k`-times Fréchet differentiability of `f : E → F` at `x : E` over `ℝ`,
defined as the real specialization `IteratedFDerivDifferentiableAt ℝ k f x`. -/
def IteratedDifferentiableAt (k : ℕ) (f : E → F) (x : E) : Prop :=
  IteratedFDerivDifferentiableAt ℝ k f x

/-- Equivalence between `IteratedDifferentiableAt` and `IteratedFDerivDifferentiableAt ℝ`. -/
theorem iteratedDifferentiableAt_iff_iteratedFDerivDifferentiableAt
    (k : ℕ) (f : E → F) (x : E) :
    IteratedDifferentiableAt k f x ↔ IteratedFDerivDifferentiableAt ℝ k f x :=
  Iff.rfl

/-- Definitional characterization of `IteratedDifferentiableAt`. -/
theorem iteratedDifferentiableAt_def (k : ℕ) (f : E → F) (x : E) :
    IteratedDifferentiableAt k f x ↔
      match k with
      | 0 => True
      | k + 1 =>
        (∀ᶠ y in 𝓝 x, IteratedDifferentiableAt k f y) ∧
          DifferentiableAt ℝ (iteratedFDeriv ℝ k f) x := by
  cases k with
  | zero => exact iff_of_true (iteratedFDerivDifferentiableAt_zero ℝ f x) trivial
  | succ k => exact iteratedFDerivDifferentiableAt_succ_iff ℝ k f x

/-- Zero-order pointwise differentiability holds unconditionally. -/
@[simp]
theorem iteratedDifferentiableAt_zero (f : E → F) (x : E) :
    IteratedDifferentiableAt 0 f x :=
  iteratedFDerivDifferentiableAt_zero ℝ f x

/-- Recursive characterization of `IteratedDifferentiableAt (k + 1)`. -/
theorem iteratedDifferentiableAt_succ_iff (k : ℕ) (f : E → F) (x : E) :
    IteratedDifferentiableAt (k + 1) f x ↔
      (∀ᶠ y in 𝓝 x, IteratedDifferentiableAt k f y) ∧
        DifferentiableAt ℝ (iteratedFDeriv ℝ k f) x :=
  iteratedFDerivDifferentiableAt_succ_iff ℝ k f x

/-- First-order pointwise differentiability coincides with `DifferentiableAt ℝ f x`. -/
@[simp]
theorem iteratedDifferentiableAt_one (f : E → F) (x : E) :
    IteratedDifferentiableAt 1 f x ↔ DifferentiableAt ℝ f x :=
  iteratedFDerivDifferentiableAt_one f x

/-- Second-order pointwise differentiability in terms of `fderiv ℝ f`. -/
theorem iteratedDifferentiableAt_two_iff (f : E → F) (x : E) :
    IteratedDifferentiableAt 2 f x ↔
      (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) ∧ DifferentiableAt ℝ (fderiv ℝ f) x :=
  iteratedFDerivDifferentiableAt_two_iff f x

/-- Third-order pointwise differentiability in terms of nested `fderiv`. -/
theorem iteratedDifferentiableAt_three_iff (f : E → F) (x : E) :
    IteratedDifferentiableAt 3 f x ↔
      (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) ∧
        (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fderiv ℝ f) y) ∧
          DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
  iteratedFDerivDifferentiableAt_three_iff f x

/-- Monotonicity of `IteratedDifferentiableAt` in the differentiability order `m ≤ k`. -/
theorem IteratedDifferentiableAt.of_le {m k : ℕ} {f : E → F} {x : E}
    (hf : IteratedDifferentiableAt k f x) (hmk : m ≤ k) :
    IteratedDifferentiableAt m f x :=
  IteratedFDerivDifferentiableAt.of_le hf hmk

/-- Strict lower-order pointwise differentiability holds on a neighborhood of `x`. -/
theorem IteratedDifferentiableAt.eventually_iteratedDifferentiableAt {j k : ℕ} {f : E → F} {x : E}
    (hf : IteratedDifferentiableAt k f x) (hjk : j < k) :
    ∀ᶠ y in 𝓝 x, IteratedDifferentiableAt j f y :=
  IteratedFDerivDifferentiableAt.eventually_iteratedFDerivDifferentiableAt hf hjk

/-- Every `j`-th iterated Fréchet derivative with `j < k` is differentiable at `x`. -/
theorem IteratedDifferentiableAt.differentiableAt_iteratedFDeriv {j k : ℕ} {f : E → F} {x : E}
    (hf : IteratedDifferentiableAt k f x) (hjk : j < k) :
    DifferentiableAt ℝ (iteratedFDeriv ℝ j f) x :=
  IteratedFDerivDifferentiableAt.differentiableAt_iteratedFDeriv hf hjk

/-- If `1 ≤ k`, `IteratedDifferentiableAt k f x` implies `DifferentiableAt ℝ f x`. -/
theorem IteratedDifferentiableAt.differentiableAt {k : ℕ} {f : E → F} {x : E}
    (hf : IteratedDifferentiableAt k f x) (hk : 1 ≤ k) : DifferentiableAt ℝ f x :=
  IteratedFDerivDifferentiableAt.differentiableAt hf hk

/-- If `1 ≤ k`, `IteratedDifferentiableAt k f x` implies `ContinuousAt f x`. -/
theorem IteratedDifferentiableAt.continuousAt {k : ℕ} {f : E → F} {x : E}
    (hf : IteratedDifferentiableAt k f x) (hk : 1 ≤ k) : ContinuousAt f x :=
  IteratedFDerivDifferentiableAt.continuousAt hf hk

/-- If `2 ≤ k`, `fderiv ℝ f` is differentiable at `x`. -/
theorem IteratedDifferentiableAt.differentiableAt_fderiv {k : ℕ} {f : E → F} {x : E}
    (hf : IteratedDifferentiableAt k f x) (hk : 2 ≤ k) :
    DifferentiableAt ℝ (fderiv ℝ f) x :=
  IteratedFDerivDifferentiableAt.differentiableAt_fderiv hf hk

/-- If `3 ≤ k`, `fderiv ℝ (fderiv ℝ f)` is differentiable at `x`. -/
theorem IteratedDifferentiableAt.differentiableAt_fderiv_two {k : ℕ} {f : E → F} {x : E}
    (hf : IteratedDifferentiableAt k f x) (hk : 3 ≤ k) :
    DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
  IteratedFDerivDifferentiableAt.differentiableAt_fderiv_two hf hk

/-- If `2 ≤ k`, `f` is differentiable on a neighborhood of `x`. -/
theorem IteratedDifferentiableAt.eventually_differentiableAt {k : ℕ} {f : E → F} {x : E}
    (hf : IteratedDifferentiableAt k f x) (hk : 2 ≤ k) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  IteratedFDerivDifferentiableAt.eventually_differentiableAt hf hk

/-- Inductive equivalence reducing `IteratedDifferentiableAt (k + 1) f x` to neighborhood
differentiability of `f` and `IteratedDifferentiableAt k (fderiv ℝ f) x`, for `1 ≤ k`. -/
theorem iteratedDifferentiableAt_succ_iff_fderiv {k : ℕ} (hk : 1 ≤ k) (f : E → F) (x : E) :
    IteratedDifferentiableAt (k + 1) f x ↔
      (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) ∧
        IteratedDifferentiableAt k (fderiv ℝ f) x :=
  iteratedFDerivDifferentiableAt_succ_iff_fderiv hk f x

/-- Transferring `IteratedDifferentiableAt k f x` (`1 ≤ k`) to `fderiv ℝ f` of order `k - 1`. -/
theorem IteratedDifferentiableAt.fderiv {k : ℕ} {f : E → F} {x : E}
    (hf : IteratedDifferentiableAt k f x) (hk : 1 ≤ k) :
    IteratedDifferentiableAt (k - 1) (fderiv ℝ f) x :=
  IteratedFDerivDifferentiableAt.fderiv hf hk

/-- Every `ContDiffAt ℝ n f x` function with `(k : ℕ∞ω) ≤ n` satisfies
`IteratedDifferentiableAt k f x`. -/
theorem ContDiffAt.iteratedDifferentiableAt {n : ℕ∞ω} {k : ℕ} {f : E → F} {x : E}
    (hf : ContDiffAt ℝ n f x) (hk : (k : ℕ∞ω) ≤ n) :
    IteratedDifferentiableAt k f x :=
  ContDiffAt.iteratedFDerivDifferentiableAt hf hk

/-- Germ invariance of `IteratedDifferentiableAt` under equality on a neighborhood of `x`. -/
theorem IteratedDifferentiableAt.congr_of_eventuallyEq {k : ℕ} {f g : E → F} {x : E}
    (hf : IteratedDifferentiableAt k f x) (hfg : g =ᶠ[𝓝 x] f) :
    IteratedDifferentiableAt k g x :=
  IteratedFDerivDifferentiableAt.congr_of_eventuallyEq hf hfg

/-- Constant functions are `IteratedDifferentiableAt k` for all `k`. -/
theorem iteratedDifferentiableAt_const (k : ℕ) (c : F) (x : E) :
    IteratedDifferentiableAt k (fun _ : E ↦ c) x :=
  iteratedFDerivDifferentiableAt_const k c x

/-- Closure of `IteratedDifferentiableAt k` under pointwise addition. -/
theorem IteratedDifferentiableAt.add {k : ℕ} {f g : E → F} {x : E}
    (hf : IteratedDifferentiableAt k f x) (hg : IteratedDifferentiableAt k g x) :
    IteratedDifferentiableAt k (fun y ↦ f y + g y) x :=
  IteratedFDerivDifferentiableAt.add hf hg

/-- Additivity of `iteratedFDeriv ℝ k` under `IteratedDifferentiableAt k`. -/
theorem IteratedDifferentiableAt.iteratedFDeriv_add {k : ℕ} {f g : E → F} {x : E}
    (hf : IteratedDifferentiableAt k f x) (hg : IteratedDifferentiableAt k g x) :
    iteratedFDeriv ℝ k (fun y ↦ f y + g y) x = iteratedFDeriv ℝ k f x + iteratedFDeriv ℝ k g x :=
  IteratedFDerivDifferentiableAt.iteratedFDeriv_add hf hg

/-- Closure of `IteratedDifferentiableAt k` under pointwise negation. -/
theorem IteratedDifferentiableAt.neg {k : ℕ} {f : E → F} {x : E}
    (hf : IteratedDifferentiableAt k f x) :
    IteratedDifferentiableAt k (fun y ↦ -f y) x :=
  IteratedFDerivDifferentiableAt.neg hf

/-- Closure of `IteratedDifferentiableAt k` under pointwise subtraction. -/
theorem IteratedDifferentiableAt.sub {k : ℕ} {f g : E → F} {x : E}
    (hf : IteratedDifferentiableAt k f x) (hg : IteratedDifferentiableAt k g x) :
    IteratedDifferentiableAt k (fun y ↦ f y - g y) x :=
  IteratedFDerivDifferentiableAt.sub hf hg

/-- Subtractivity of `iteratedFDeriv ℝ k` under `IteratedDifferentiableAt k`. -/
theorem IteratedDifferentiableAt.iteratedFDeriv_sub {k : ℕ} {f g : E → F} {x : E}
    (hf : IteratedDifferentiableAt k f x) (hg : IteratedDifferentiableAt k g x) :
    iteratedFDeriv ℝ k (fun y ↦ f y - g y) x = iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k g x :=
  IteratedFDerivDifferentiableAt.iteratedFDeriv_sub hf hg

/-- Closure of `IteratedDifferentiableAt k` under scalar multiplication. -/
theorem IteratedDifferentiableAt.const_smul {k : ℕ} {f : E → F} {x : E}
    (hf : IteratedDifferentiableAt k f x) (c : ℝ) :
    IteratedDifferentiableAt k (fun y ↦ c • f y) x :=
  IteratedFDerivDifferentiableAt.const_smul hf c

/-- Closure of `IteratedDifferentiableAt k` under post-composition by a continuous linear map. -/
theorem IteratedDifferentiableAt.continuousLinearMap_comp {k : ℕ} {f : E → F} {x : E}
    (g : F →L[ℝ] G) (hf : IteratedDifferentiableAt k f x) :
    IteratedDifferentiableAt k (fun y ↦ g (f y)) x :=
  IteratedFDerivDifferentiableAt.continuousLinearMap_comp g hf

end IteratedDifferentiableAt

/-! ### 2. Symmetry of $j$-th Fréchet derivatives without $C^j$ continuity -/

section Symmetry

private def permTail {j : ℕ} (σ : Equiv.Perm (Fin (j + 2))) (hσ0 : σ 0 = 0) :
    Equiv.Perm (Fin (j + 1)) where
  toFun i := (σ i.succ).pred (fun h0 ↦ Fin.succ_ne_zero i (σ.injective (h0.trans hσ0.symm)))
  invFun i := (σ.symm i.succ).pred
    (fun h0 ↦ Fin.succ_ne_zero i (σ.symm.injective (h0.trans (σ.symm_apply_eq.mpr hσ0.symm).symm)))
  left_inv i := Fin.succ_injective _ (by simp)
  right_inv i := Fin.succ_injective _ (by simp)

private theorem permTail_tail {E : Type*} {j : ℕ} {σ : Equiv.Perm (Fin (j + 2))} (hσ0 : σ 0 = 0)
    (v : Fin (j + 2) → E) :
    Fin.tail (v ∘ σ) = Fin.tail v ∘ permTail σ hσ0 := by
  ext i
  simp [Fin.tail, permTail]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem iteratedFDeriv_swap_zero_one {j : ℕ} {f : E → F} {x : E}
    (hf : IteratedDifferentiableAt (j + 2) f x) (v : Fin (j + 2) → E) :
    iteratedFDeriv ℝ (j + 2) f x (v ∘ Equiv.swap 0 1) = iteratedFDeriv ℝ (j + 2) f x v := by
  have h1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (iteratedFDeriv ℝ j f) y :=
    ((iteratedDifferentiableAt_succ_iff (j + 1) f x).mp hf).1.mono fun y hy ↦
      ((iteratedDifferentiableAt_succ_iff j f y).mp hy).2
  have h2 : DifferentiableAt ℝ (fderiv ℝ (iteratedFDeriv ℝ j f)) x := by
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ (j + 1) f) x :=
      ((iteratedDifferentiableAt_succ_iff (j + 1) f x).mp hf).2
    rw [iteratedFDeriv_succ_eq_comp_left, LinearIsometryEquiv.comp_differentiableAt_iff] at hd
    exact hd
  have hsym := second_derivative_symmetric_of_eventually
    (h1.mono fun y hy ↦ hy.hasFDerivAt) h2.hasFDerivAt (v 1) (v 0)
  have htail : Fin.tail (Fin.tail (v ∘ Equiv.swap 0 1)) = Fin.tail (Fin.tail v) := by
    ext r
    have hr0 : r.succ.succ ≠ (0 : Fin (j + 2)) := Fin.succ_ne_zero r.succ
    have hr1 : r.succ.succ ≠ (1 : Fin (j + 2)) :=
      Fin.succ_injective _ |>.ne (Fin.succ_ne_zero r)
    simp [Fin.tail, Equiv.swap_apply_of_ne_of_ne hr0 hr1]
  rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left]
  change fderiv ℝ (iteratedFDeriv ℝ (j + 1) f) x (v 1) (Fin.tail (v ∘ Equiv.swap 0 1)) =
    fderiv ℝ (iteratedFDeriv ℝ (j + 1) f) x (v 0) (Fin.tail v)
  rw [iteratedFDeriv_succ_eq_comp_left,
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F).symm.comp_fderiv]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, continuousMultilinearCurryLeftEquiv_symm_apply]
  have h01 : (Fin.tail (v ∘ Equiv.swap 0 1)) 0 = v 0 := rfl
  have h10 : (Fin.tail v) 0 = v 1 := rfl
  rw [h01, h10, htail, hsym]

private theorem iteratedFDeriv_perm_eq_self :
    ∀ (j : ℕ) {f : E → F} {x : E}, IteratedDifferentiableAt j f x →
      ∀ (σ : Equiv.Perm (Fin j)) (v : Fin j → E),
        iteratedFDeriv ℝ j f x (v ∘ σ) = iteratedFDeriv ℝ j f x v
  | 0, _, _, _, _, v => congrArg _ (Subsingleton.elim _ _)
  | 1, f, x, _, σ, v => by
    have hσ : σ = 1 := Subsingleton.elim σ 1
    subst hσ
    rfl
  | j + 2, f, x, hf, σ, v => by
    have ih := fun {y : E} (hy : IteratedDifferentiableAt (j + 1) f y)
        (τ : Equiv.Perm (Fin (j + 1))) (w : Fin (j + 1) → E) ↦
      iteratedFDeriv_perm_eq_self (j + 1) hy τ w
    have hfix : ∀ (τ0 : Equiv.Perm (Fin (j + 2))), τ0 0 = 0 →
        ∀ w : Fin (j + 2) → E,
          iteratedFDeriv ℝ (j + 2) f x (w ∘ τ0) = iteratedFDeriv ℝ (j + 2) f x w := by
      intro τ0 h0 w
      let τ : Equiv.Perm (Fin (j + 1)) := permTail τ0 h0
      let iso := ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E F τ.symm
      have hev : (iso ∘ iteratedFDeriv ℝ (j + 1) f) =ᶠ[𝓝 x] iteratedFDeriv ℝ (j + 1) f := by
        filter_upwards [((iteratedDifferentiableAt_succ_iff (j + 1) f x).mp hf).1] with y hy
        ext u
        simpa [iso, ContinuousMultilinearMap.domDomCongrₗᵢ, Function.comp_def] using ih hy τ.symm u
      rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left,
        show (w ∘ τ0) 0 = w 0 from by simp [h0]]
      conv_lhs => rw [← hev.fderiv_eq, iso.comp_fderiv]
      simp [iso, ContinuousMultilinearMap.domDomCongrₗᵢ, permTail_tail h0 w, τ]
    let H : Submonoid (Equiv.Perm (Fin (j + 2))) :=
      { carrier := {τ | ∀ w : Fin (j + 2) → E,
          iteratedFDeriv ℝ (j + 2) f x (w ∘ τ) = iteratedFDeriv ℝ (j + 2) f x w}
        one_mem' := fun _ ↦ rfl
        mul_mem' := fun {a b} ha hb w ↦ by
          change iteratedFDeriv ℝ (j + 2) f x ((w ∘ a) ∘ b) = iteratedFDeriv ℝ (j + 2) f x w
          rw [hb (w ∘ a), ha w] }
    have hle : Submonoid.closure (Set.range fun i : Fin (j + 1) ↦
        Equiv.swap i.castSucc i.succ) ≤ H := by
      rw [Submonoid.closure_le]
      rintro _ ⟨i, rfl⟩ w
      by_cases hi0 : i = 0
      · subst hi0
        exact iteratedFDeriv_swap_zero_one hf w
      · have h0 : (Equiv.swap i.castSucc i.succ) 0 = 0 :=
          Equiv.swap_apply_of_ne_of_ne (Ne.symm (Fin.castSucc_eq_zero_iff.not.mpr hi0))
            (Fin.succ_ne_zero i).symm
        exact hfix _ h0 w
    have hmem : σ ∈ H := by
      have htop := Equiv.Perm.mclosure_swap_castSucc_succ (j + 1)
      exact hle (htop ▸ Submonoid.mem_top σ)
    exact hmem v

/-- **Symmetry of $j$-th Fréchet derivatives without $C^j$ continuity**:
if `IteratedDifferentiableAt k f x` and `j ≤ k`, then `iteratedFDeriv ℝ j f x` is invariant under
every permutation `σ : Equiv.Perm (Fin j)` of its arguments. -/
theorem IteratedDifferentiableAt.iteratedFDeriv_perm_eq {k j : ℕ} {f : E → F} {x : E}
    (hf : IteratedDifferentiableAt k f x) (hjk : j ≤ k)
    (σ : Equiv.Perm (Fin j)) (v : Fin j → E) :
    iteratedFDeriv ℝ j f x (v ∘ σ) = iteratedFDeriv ℝ j f x v :=
  iteratedFDeriv_perm_eq_self j (hf.of_le hjk) σ v

end Symmetry

/-! ### 3. Peano's Taylor polynomial and Peano's Taylor theorem -/

section PeanoTaylor

universe u v

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The `k`-th order Peano Taylor polynomial of `f : E → F` anchored at `x`, evaluated at `y`:
`∑ j ∈ Finset.range (k + 1), (j ! : ℝ)⁻¹ • iteratedFDeriv ℝ j f x (fun _ : Fin j ↦ y - x)`. -/
noncomputable def peanoTaylorPoly (f : E → F) (k : ℕ) (x y : E) : F :=
  ∑ j ∈ Finset.range (k + 1), (j ! : ℝ)⁻¹ • iteratedFDeriv ℝ j f x (fun _ : Fin j ↦ y - x)

/-- Definitional unfolding of `peanoTaylorPoly`. -/
theorem peanoTaylorPoly_def (f : E → F) (k : ℕ) (x y : E) :
    peanoTaylorPoly f k x y =
      ∑ j ∈ Finset.range (k + 1),
        (j ! : ℝ)⁻¹ • iteratedFDeriv ℝ j f x (fun _ : Fin j ↦ y - x) := by rfl

/-- Zero-order evaluation of `peanoTaylorPoly`. -/
@[simp, grind =]
theorem peanoTaylorPoly_zero (f : E → F) (x y : E) :
    peanoTaylorPoly f 0 x y = f x := by
  simp [peanoTaylorPoly_def]

/-- Inductive step formula for `peanoTaylorPoly`. -/
theorem peanoTaylorPoly_succ (f : E → F) (k : ℕ) (x y : E) :
    peanoTaylorPoly f (k + 1) x y =
      peanoTaylorPoly f k x y +
        (((k + 1)! : ℝ)⁻¹ • iteratedFDeriv ℝ (k + 1) f x (fun _ : Fin (k + 1) ↦ y - x)) := by
  rw [peanoTaylorPoly_def, peanoTaylorPoly_def, Finset.sum_range_succ]

/-- Evaluating `peanoTaylorPoly` at the anchor point returns `f x`. -/
@[simp, grind =]
theorem peanoTaylorPoly_self (f : E → F) (k : ℕ) (x : E) :
    peanoTaylorPoly f k x x = f x := by
  induction k with
  | zero => exact peanoTaylorPoly_zero f x x
  | succ k ih =>
    rw [peanoTaylorPoly_succ, ih, sub_self,
      (iteratedFDeriv ℝ (k + 1) f x).map_coord_zero (0 : Fin (k + 1)) rfl, smul_zero, add_zero]

/-- Splitting out the `j = 0` constant term from `peanoTaylorPoly`. -/
theorem peanoTaylorPoly_eq_add_sum_Icc (f : E → F) (k : ℕ) (x y : E) :
    peanoTaylorPoly f k x y =
      f x + ∑ j ∈ Finset.Icc 1 k,
        (j ! : ℝ)⁻¹ • iteratedFDeriv ℝ j f x (fun _ : Fin j ↦ y - x) := by
  rw [peanoTaylorPoly_def, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos k),
    show Finset.Ico 1 (k + 1) = Finset.Icc 1 k from by
      ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]
  simp

/-- First-order expansion of `peanoTaylorPoly`. -/
theorem peanoTaylorPoly_one (f : E → F) (x y : E) :
    peanoTaylorPoly f 1 x y = f x + fderiv ℝ f x (y - x) := by
  simp [peanoTaylorPoly_succ, iteratedFDeriv_one_apply]

/-- Second-order expansion of `peanoTaylorPoly`. -/
theorem peanoTaylorPoly_two (f : E → F) (x y : E) :
    peanoTaylorPoly f 2 x y =
      f x + fderiv ℝ f x (y - x) + (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ f) x (y - x) (y - x) := by
  rw [peanoTaylorPoly_succ, peanoTaylorPoly_one, Nat.factorial_two, Nat.cast_ofNat]
  simp [iteratedFDeriv_two_apply]

/-- Fréchet derivative of `y ↦ peanoTaylorPoly f (k + 1) x y` equals
`peanoTaylorPoly (fderiv ℝ f) k x y` whenever `IteratedDifferentiableAt (k + 1) f x`. -/
theorem hasFDerivAt_peanoTaylorPoly {k : ℕ} {f : E → F} {x : E}
    (hf : IteratedDifferentiableAt (k + 1) f x) (y : E) :
    HasFDerivAt (peanoTaylorPoly f (k + 1) x) (peanoTaylorPoly (fderiv ℝ f) k x y) y := by
  rw [show peanoTaylorPoly f (k + 1) x = fun z ↦
      f x + ∑ j ∈ Finset.range (k + 1),
        ((j + 1)! : ℝ)⁻¹ • iteratedFDeriv ℝ (j + 1) f x (fun _ : Fin (j + 1) ↦ z - x) from by
    funext z
    rw [peanoTaylorPoly_def, Finset.sum_range_succ']
    simp [add_comm]]
  have hsum : HasFDerivAt
      (fun z ↦ ∑ j ∈ Finset.range (k + 1),
        ((j + 1)! : ℝ)⁻¹ • iteratedFDeriv ℝ (j + 1) f x (fun _ : Fin (j + 1) ↦ z - x))
      (peanoTaylorPoly (fderiv ℝ f) k x y) y := by
    rw [peanoTaylorPoly_def]
    refine HasFDerivAt.fun_sum fun j hj ↦ ?_
    have hj_le : j + 1 ≤ k + 1 := Finset.mem_range.mp hj
    have hraw := HasFDerivAt.multilinear_comp (f := iteratedFDeriv ℝ (j + 1) f x)
      (g := fun (_ : Fin (j + 1)) (z : E) ↦ z - x)
      (g' := fun _ : Fin (j + 1) ↦ ContinuousLinearMap.id ℝ E)
      (x := y) (fun _ ↦ (hasFDerivAt_id y).sub_const x)
    have hderiv : ((j + 1)! : ℝ)⁻¹ •
        (∑ i : Fin (j + 1), ((iteratedFDeriv ℝ (j + 1) f x).toContinuousLinearMap
          (fun _ : Fin (j + 1) ↦ y - x) i) ∘L ContinuousLinearMap.id ℝ E) =
        (j ! : ℝ)⁻¹ • iteratedFDeriv ℝ j (fderiv ℝ f) x (fun _ : Fin j ↦ y - x) := by
      ext u
      simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum,
        Finset.sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        ContinuousMultilinearMap.toContinuousLinearMap_apply]
      have hterm : ∀ i : Fin (j + 1),
          iteratedFDeriv ℝ (j + 1) f x (Function.update (fun _ ↦ y - x) i u) =
            iteratedFDeriv ℝ j (fderiv ℝ f) x (fun _ : Fin j ↦ y - x) u := by
        intro i
        let σ : Equiv.Perm (Fin (j + 1)) := Equiv.swap i (Fin.last j)
        have hupd : Function.update (fun _ : Fin (j + 1) ↦ y - x) i u =
            Function.update (fun _ : Fin (j + 1) ↦ y - x) (Fin.last j) u ∘ σ := by
          ext r
          by_cases hri : r = i
          · subst hri; simp [σ]
          · by_cases hrj : r = Fin.last j
            · subst hrj; simp [σ, Equiv.swap_apply_right, hri, Ne.symm hri]
            · simp [σ, Equiv.swap_apply_of_ne_of_ne hri hrj, hri, hrj]
        rw [hupd, hf.iteratedFDeriv_perm_eq hj_le σ _, iteratedFDeriv_succ_apply_right]
        have hinit : Fin.init (Function.update (fun _ : Fin (j + 1) ↦ y - x) (Fin.last j) u) =
            fun _ : Fin j ↦ y - x := funext fun r ↦ by simp [Fin.init]
        rw [hinit, Function.update_self]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp
    exact hderiv ▸ hraw.const_smul ((j + 1)! : ℝ)⁻¹
  exact hsum.const_add (f x)

/-- Exact `fderiv` identity for `peanoTaylorPoly f (k + 1) x`. -/
theorem fderiv_peanoTaylorPoly_eq {k : ℕ} {f : E → F} {x : E}
    (hf : IteratedDifferentiableAt (k + 1) f x) (y : E) :
    fderiv ℝ (peanoTaylorPoly f (k + 1) x) y = peanoTaylorPoly (fderiv ℝ f) k x y :=
  (hasFDerivAt_peanoTaylorPoly hf y).fderiv

end PeanoTaylor

section PeanoTaylorProof

universe u v

private lemma taylor_isLittleO_one {E : Type*} {F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hf : IteratedDifferentiableAt 1 f x) :
    (fun y ↦ f y - peanoTaylorPoly f 1 x y) =o[𝓝 x] (fun y ↦ ‖y - x‖ ^ 1) := by
  have hd : HasFDerivAt f (fderiv ℝ f x) x := (hf.differentiableAt le_rfl).hasFDerivAt
  have ho : (fun y ↦ f y - peanoTaylorPoly f 1 x y) =o[𝓝 x] (fun y ↦ y - x) := by
    simpa only [peanoTaylorPoly_one, sub_sub] using hd.isLittleO
  refine ho.trans_isBigO (isBigO_iff.mpr ⟨1, Eventually.of_forall fun y ↦ ?_⟩)
  simp [pow_one, one_mul]

private lemma taylor_isLittleO_step {E : Type*} {F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} (hk : 1 ≤ k) {f : E → F} {x : E} (hf : IteratedDifferentiableAt (k + 1) f x)
    (ih : (fun y ↦ fderiv ℝ f y - peanoTaylorPoly (fderiv ℝ f) k x y) =o[𝓝 x]
      (fun y ↦ ‖y - x‖ ^ k)) :
    (fun y ↦ f y - peanoTaylorPoly f (k + 1) x y) =o[𝓝 x] (fun y ↦ ‖y - x‖ ^ (k + 1)) := by
  let g : E → F := fun y ↦ f y - peanoTaylorPoly f (k + 1) x y
  have hg_x : g x = 0 := by simp [g]
  have hf_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    ((iteratedDifferentiableAt_succ_iff_fderiv hk f x).mp hf).1
  rw [isLittleO_iff] at ih ⊢
  intro ε hε
  obtain ⟨r, hr, hr_ball⟩ := Metric.mem_nhds_iff.mp (hf_ev.and (ih hε))
  refine Metric.eventually_nhds_iff.mpr ⟨r, hr, fun y hy ↦ ?_⟩
  have hseg : segment ℝ x y ⊆ Metric.ball x r :=
    (convex_ball x r).segment_subset (Metric.mem_ball_self hr) hy
  have hg_diff : ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ g z := fun z hz ↦
    (hr_ball (hseg hz)).1.sub (hasFDerivAt_peanoTaylorPoly hf z).differentiableAt
  have hg_bound : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ g z‖ ≤ ε * ‖y - x‖ ^ k := fun z hz ↦ by
    have hz_ball := hr_ball (hseg hz)
    have hfd : fderiv ℝ g z = fderiv ℝ f z - peanoTaylorPoly (fderiv ℝ f) k x z :=
      (hz_ball.1.hasFDerivAt.sub (hasFDerivAt_peanoTaylorPoly hf z)).fderiv
    have hnorm_z : ‖z - x‖ ≤ ‖y - x‖ := norm_sub_le_of_mem_segment hz
    have h_ih := hz_ball.2
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] at h_ih
    rw [hfd]
    exact h_ih.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_z k) hε.le)
  have hmv := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le hg_diff hg_bound
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  simp only [g] at hg_x hmv
  rw [hg_x, sub_zero] at hmv
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), pow_succ, ← mul_assoc]
  exact hmv

private lemma taylor_isLittleO_max {E : Type u} {G : Type (max u v)}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] :
    ∀ (m : ℕ) {g : E → G} {x : E}, IteratedDifferentiableAt (m + 1) g x →
      (fun y ↦ g y - peanoTaylorPoly g (m + 1) x y) =o[𝓝 x] (fun y ↦ ‖y - x‖ ^ (m + 1))
  | 0, _, _, hg => taylor_isLittleO_one hg
  | m + 1, _, _, hg =>
    taylor_isLittleO_step (Nat.succ_pos m) hg (taylor_isLittleO_max m (hg.fderiv (by omega)))

/-- **Peano's Taylor theorem**: if `1 ≤ k` and `IteratedDifferentiableAt k f x`, then
`f y - peanoTaylorPoly f k x y = o(‖y - x‖ ^ k)` as `y → x`. -/
theorem IteratedDifferentiableAt.taylor_isLittleO {E : Type*} {F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} (hk : 1 ≤ k) {f : E → F} {x : E} (hf : IteratedDifferentiableAt k f x) :
    (fun y ↦ f y - peanoTaylorPoly f k x y) =o[𝓝 x] (fun y ↦ ‖y - x‖ ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  match m with
  | 0 => exact taylor_isLittleO_one hf
  | m + 1 =>
    exact taylor_isLittleO_step (Nat.succ_pos m) hf (taylor_isLittleO_max m (hf.fderiv (by omega)))

end PeanoTaylorProof

end

end PaperLib.PeanoTaylor
