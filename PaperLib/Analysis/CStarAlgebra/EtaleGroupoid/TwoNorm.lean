/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.EtaleGroupoid.ReducedCStar

/-!
# The $2$-Norm and $\ell^2(\Sigma; G)$ Sections over Étale Groupoids

Given a twist `E : Twist G` over a locally compact Hausdorff étale groupoid `G`, this module
develops the groupoid $2$-norm $\|\cdot\|_2$, the normed subspace
$\ell^2(\Sigma; G) \subseteq C_0(\Sigma; G)$, norm comparisons
$\|f\|_\infty \le \|f\|_2 \le \|f\|_r \le \|f\|_I$, and Haar-system continuity of fiberwise
$\ell^2$-sums on $C_c(\Sigma; G)$ (Renault 1980, Lemma I.2.7).

## Main declarations

* `CStarAlgebra.EtaleGroupoid.sourceTwoSum`, `CStarAlgebra.EtaleGroupoid.rangeTwoSum`,
  `CStarAlgebra.EtaleGroupoid.fiberTwoNorm`
* `CStarAlgebra.EtaleGroupoid.HasFiniteTwoNorm`, `CStarAlgebra.EtaleGroupoid.twoNorm`,
  `CStarAlgebra.EtaleGroupoid.CompactlySupportedSection.twoNorm`
* `CStarAlgebra.EtaleGroupoid.supNorm_le_twoNorm`, `CStarAlgebra.EtaleGroupoid.twoNorm_add_le`,
  `CStarAlgebra.EtaleGroupoid.twoNorm_smul`, `CStarAlgebra.EtaleGroupoid.abs_fiberTwoNorm_sub_le`,
  `CStarAlgebra.EtaleGroupoid.CompactlySupportedSection.twoNorm_le_reducedNorm`
* `CStarAlgebra.EtaleGroupoid.L2Section`, `CStarAlgebra.EtaleGroupoid.L2SectionSpace`,
  `CStarAlgebra.EtaleGroupoid.CompactlySupportedSection.toL2SectionSpace`,
  `CStarAlgebra.EtaleGroupoid.CompactlySupportedSection.denseRange_toL2SectionSpace`
* `CStarAlgebra.EtaleGroupoid.continuous_sourceTwoSum_compact`,
  `CStarAlgebra.EtaleGroupoid.continuous_rangeTwoSum_compact`,
  `CStarAlgebra.EtaleGroupoid.continuous_fiberTwoNorm_compact`

## References

* Jean Renault, *A Groupoid Approach to $C^*$-Algebras*, Lecture Notes in Mathematics,
  vol. 793, Springer, 1980.
* Aidan Sims, Gábor Szabó, Dana P. Williams, *Operator Algebras and Dynamics: Groupoids,
  Crossed Products, and Rokhlin Dimension*, Birkhäuser, 2020.
* Adam H. Fuller, Pradyut Karmakar, *Fourier coefficients and rapid decay in reduced groupoid
  C*-algebras*, arXiv:2412.05410 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Topology InnerProductSpace
open Filter CategoryTheory

namespace CStarAlgebra.EtaleGroupoid

section TwoNormDefinitions

variable {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)]

/-- Source-fiber square sum $T_f^{(s)}(x) = \sum_{\gamma \in G_x} \|f(\gamma)\|^2$. -/
noncomputable def sourceTwoSum (E : Twist G) (f : VanishingAtInfinitySection E) (x : G) : ℝ :=
  ∑' η : SourceFiber G x, ‖f η.val‖ ^ 2

/-- Definitional formula for `sourceTwoSum`. -/
theorem sourceTwoSum_def (E : Twist G) (f : VanishingAtInfinitySection E) (x : G) :
    sourceTwoSum E f x = ∑' η : SourceFiber G x, ‖f η.val‖ ^ 2 := by rfl

/-- Range-fiber square sum $T_f^{(r)}(x) = \sum_{\gamma \in G^x} \|f(\gamma)\|^2$. -/
noncomputable def rangeTwoSum (E : Twist G) (f : VanishingAtInfinitySection E) (x : G) : ℝ :=
  ∑' α : RangeFiber G x, ‖f α.val‖ ^ 2

/-- Definitional formula for `rangeTwoSum`. -/
theorem rangeTwoSum_def (E : Twist G) (f : VanishingAtInfinitySection E) (x : G) :
    rangeTwoSum E f x = ∑' α : RangeFiber G x, ‖f α.val‖ ^ 2 := by rfl

/-- Fiberwise $\ell^2$-norm at $x \in G^{(0)}$:
$\max\{\sum_{\gamma \in G_x} \|f(\gamma)\|^2, \sum_{\gamma \in G^x} \|f(\gamma)\|^2\}^{1/2}$. -/
noncomputable def fiberTwoNorm (E : Twist G) (f : VanishingAtInfinitySection E) (x : G) : ℝ :=
  Real.sqrt (max (sourceTwoSum E f x) (rangeTwoSum E f x))

/-- Definitional formula for `fiberTwoNorm`. -/
theorem fiberTwoNorm_def (E : Twist G) (f : VanishingAtInfinitySection E) (x : G) :
    fiberTwoNorm E f x = Real.sqrt (max (sourceTwoSum E f x) (rangeTwoSum E f x)) := by rfl

/-- Predicate asserting that `f ∈ C_0(Σ; G)` has summable source- and range-fiber square sums
uniformly bounded across `G^{(0)}`. -/
@[expose] def HasFiniteTwoNorm (E : Twist G) (f : VanishingAtInfinitySection E) : Prop :=
  (∀ x : G, Summable fun η : SourceFiber G x ↦ ‖f η.val‖ ^ 2) ∧
  (∀ x : G, Summable fun α : RangeFiber G x ↦ ‖f α.val‖ ^ 2) ∧
  BddAbove (Set.range fun x : G ↦ max (sourceTwoSum E f x) (rangeTwoSum E f x))

/-- Definitional characterization of `HasFiniteTwoNorm`. -/
theorem hasFiniteTwoNorm_def (E : Twist G) (f : VanishingAtInfinitySection E) :
    HasFiniteTwoNorm E f ↔
      (∀ x : G, Summable fun η : SourceFiber G x ↦ ‖f η.val‖ ^ 2) ∧
      (∀ x : G, Summable fun α : RangeFiber G x ↦ ‖f α.val‖ ^ 2) ∧
      BddAbove (Set.range fun x : G ↦ max (sourceTwoSum E f x) (rangeTwoSum E f x)) :=
  Iff.rfl

/-- The groupoid $2$-norm $\|f\|_2 = \sup_{x \in G^{(0)}} \max\{T_f^{(s)}(x), T_f^{(r)}(x)\}^{1/2}$
on `VanishingAtInfinitySection E`. -/
noncomputable def twoNorm (E : Twist G) (f : VanishingAtInfinitySection E) : ℝ :=
  Real.sqrt (sSup (Set.range fun x : G ↦ max (sourceTwoSum E f x) (rangeTwoSum E f x)))

/-- Definitional formula for `twoNorm`. -/
theorem twoNorm_def (E : Twist G) (f : VanishingAtInfinitySection E) :
    twoNorm E f =
      Real.sqrt (sSup (Set.range fun x : G ↦ max (sourceTwoSum E f x) (rangeTwoSum E f x))) := by
  rfl

/-- The $2$-norm $\|f\|_2$ on `CompactlySupportedSection E`. -/
noncomputable def CompactlySupportedSection.twoNorm {E : Twist G}
    (f : CompactlySupportedSection E) : ℝ :=
  EtaleGroupoid.twoNorm E f.toVanishingAtInfinitySection

/-- Definitional formula for `CompactlySupportedSection.twoNorm`. -/
theorem CompactlySupportedSection.twoNorm_def {E : Twist G}
    (f : CompactlySupportedSection E) :
    f.twoNorm = EtaleGroupoid.twoNorm E f.toVanishingAtInfinitySection := by rfl

/-- Non-negativity of `sourceTwoSum`. -/
theorem sourceTwoSum_nonneg (E : Twist G) (f : VanishingAtInfinitySection E) (x : G) :
    0 ≤ sourceTwoSum E f x := by exact tsum_nonneg fun _ ↦ sq_nonneg _

/-- Non-negativity of `rangeTwoSum`. -/
theorem rangeTwoSum_nonneg (E : Twist G) (f : VanishingAtInfinitySection E) (x : G) :
    0 ≤ rangeTwoSum E f x := by exact tsum_nonneg fun _ ↦ sq_nonneg _

/-- Non-negativity of `fiberTwoNorm`. -/
theorem fiberTwoNorm_nonneg (E : Twist G) (f : VanishingAtInfinitySection E) (x : G) :
    0 ≤ fiberTwoNorm E f x := by exact Real.sqrt_nonneg _

/-- Non-negativity of `twoNorm`. -/
theorem twoNorm_nonneg (E : Twist G) (f : VanishingAtInfinitySection E) :
    0 ≤ twoNorm E f := by exact Real.sqrt_nonneg _

/-- Non-negativity of `CompactlySupportedSection.twoNorm`. -/
theorem CompactlySupportedSection.twoNorm_nonneg {E : Twist G}
    (f : CompactlySupportedSection E) :
    0 ≤ f.twoNorm := by exact EtaleGroupoid.twoNorm_nonneg E f.toVanishingAtInfinitySection

/-- Vanishing of `sourceTwoSum` at the zero section. -/
@[simp] theorem sourceTwoSum_zero (E : Twist G) (x : G) :
    sourceTwoSum E 0 x = 0 := by simp [sourceTwoSum]

/-- Vanishing of `rangeTwoSum` at the zero section. -/
@[simp] theorem rangeTwoSum_zero (E : Twist G) (x : G) :
    rangeTwoSum E 0 x = 0 := by simp [rangeTwoSum]

/-- Vanishing of `fiberTwoNorm` at the zero section. -/
@[simp] theorem fiberTwoNorm_zero (E : Twist G) (x : G) :
    fiberTwoNorm E 0 x = 0 := by simp [fiberTwoNorm]

/-- Each fiberwise $\ell^2$-norm is bounded by `twoNorm E f` when `HasFiniteTwoNorm E f`. -/
theorem fiberTwoNorm_le_twoNorm {E : Twist G} {f : VanishingAtInfinitySection E}
    (hf : HasFiniteTwoNorm E f) (x : G) :
    fiberTwoNorm E f x ≤ twoNorm E f := by
  exact Real.sqrt_le_sqrt (le_csSup hf.2.2 ⟨x, rfl⟩)

/-- Upper bound criterion for `twoNorm E f` from pointwise bounds on `fiberTwoNorm E f x`. -/
theorem twoNorm_le_of_forall_fiberTwoNorm_le {E : Twist G} {f : VanishingAtInfinitySection E}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ x : G, fiberTwoNorm E f x ≤ C) :
    twoNorm E f ≤ C := by
  by_cases hne : Nonempty G
  · refine Real.sqrt_le_iff.mpr ⟨hC, csSup_le (Set.range_nonempty _) ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (Real.sqrt_le_iff.mp (h x)).2
  · have hemp : (Set.range fun x : G ↦ max (sourceTwoSum E f x) (rangeTwoSum E f x)) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨x, _⟩ ↦ hne ⟨x⟩
    simp [twoNorm, hemp, hC]

/-- Vanishing of `twoNorm` at the zero section. -/
@[simp] theorem twoNorm_zero (E : Twist G) :
    twoNorm E 0 = 0 :=
  le_antisymm (twoNorm_le_of_forall_fiberTwoNorm_le le_rfl fun _ ↦ by simp) (twoNorm_nonneg E 0)

/-- Vanishing of `CompactlySupportedSection.twoNorm` at `0`. -/
@[simp] theorem CompactlySupportedSection.twoNorm_zero (E : Twist G) :
    (0 : CompactlySupportedSection E).twoNorm = 0 := by
  have h0 : (0 : CompactlySupportedSection E).toVanishingAtInfinitySection = 0 := by ext γ; rfl
  simp [CompactlySupportedSection.twoNorm_def, h0]

/-- The zero section has finite $2$-norm. -/
theorem hasFiniteTwoNorm_zero (E : Twist G) :
    HasFiniteTwoNorm E 0 :=
  ⟨fun _ ↦ by simp, fun _ ↦ by simp, ⟨0, by rintro _ ⟨x, rfl⟩; simp⟩⟩

/-- Supremum-norm domination $\|f\|_\infty \le \|f\|_2$ for sections of finite $2$-norm. -/
theorem supNorm_le_twoNorm {E : Twist G} {f : VanishingAtInfinitySection E}
    (hf : HasFiniteTwoNorm E f) :
    ‖f‖ ≤ twoNorm E f := by
  refine VanishingAtInfinitySection.norm_le_of_forall_apply_le (twoNorm_nonneg E f) fun γ ↦ ?_
  let η : SourceFiber G γ.left := ⟨γ, rfl⟩
  have hterm : ‖f γ‖ ^ 2 ≤ sourceTwoSum E f γ.left :=
    (hf.1 γ.left).le_tsum η fun _ _ ↦ sq_nonneg _
  have hmax : ‖f γ‖ ^ 2 ≤ max (sourceTwoSum E f γ.left) (rangeTwoSum E f γ.left) :=
    hterm.trans (le_max_left _ _)
  have hsqrt : ‖f γ‖ ≤ fiberTwoNorm E f γ.left := by
    rw [fiberTwoNorm, Real.le_sqrt (norm_nonneg _) (le_max_of_le_left (sourceTwoSum_nonneg E f _))]
    exact hmax
  exact hsqrt.trans (fiberTwoNorm_le_twoNorm hf γ.left)

/-- Definiteness of `twoNorm` on sections of finite $2$-norm: `twoNorm E f = 0 → f = 0`. -/
theorem eq_zero_of_twoNorm_eq_zero {E : Twist G} {f : VanishingAtInfinitySection E}
    (hf : HasFiniteTwoNorm E f) (h0 : twoNorm E f = 0) :
    f = 0 := by
  rw [← norm_le_zero_iff]
  exact (supNorm_le_twoNorm hf).trans h0.le

end TwoNormDefinitions

/-! ### Triangle Inequalities, Scalar Multiplication, and the Submodule $\ell^2(\Sigma; G)$ -/

section TriangleAndSubmodule

variable {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)] {E : Twist G}

private lemma sqrt_tsum_sq_add_le {ι : Type*} (u v : ι → ℝ)
    (hu : Summable fun i ↦ u i ^ 2) (hv : Summable fun i ↦ v i ^ 2) :
    Summable (fun i ↦ (u i + v i) ^ 2) ∧
      Real.sqrt (∑' i, (u i + v i) ^ 2) ≤
        Real.sqrt (∑' i, u i ^ 2) + Real.sqrt (∑' i, v i ^ 2) := by
  have huv_prod : Summable fun i ↦ 2 * (u i * v i) := by
    have hbound : ∀ i, ‖u i * v i‖ ≤ u i ^ 2 + v i ^ 2 := fun i ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [sq_nonneg (|u i| - |v i|), sq_abs (u i), sq_abs (v i)]
    exact ((hu.add hv).of_norm_bounded hbound).mul_left 2
  have hsum : Summable fun i ↦ (u i + v i) ^ 2 := by
    have heq : (fun i ↦ (u i + v i) ^ 2) = fun i ↦ (u i ^ 2 + v i ^ 2) + 2 * (u i * v i) := by
      ext i; ring
    rw [heq]
    exact (hu.add hv).add huv_prod
  refine ⟨hsum, ?_⟩
  have hfin : ∀ s : Finset ι,
      Real.sqrt (∑ i ∈ s, (u i + v i) ^ 2) ≤
        Real.sqrt (∑' i, u i ^ 2) + Real.sqrt (∑' i, v i ^ 2) := by
    intro s
    have h1 : Real.sqrt (∑ i ∈ s, (u i + v i) ^ 2) ≤
        Real.sqrt (∑ i ∈ s, u i ^ 2) + Real.sqrt (∑ i ∈ s, v i ^ 2) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hcs : (∑ i ∈ s, u i * v i) ^ 2 ≤ (∑ i ∈ s, u i ^ 2) * (∑ i ∈ s, v i ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq s u v
      have hsq : ∑ i ∈ s, u i * v i ≤
          Real.sqrt (∑ i ∈ s, u i ^ 2) * Real.sqrt (∑ i ∈ s, v i ^ 2) := by
        rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        exact Real.le_sqrt_of_sq_le hcs
      calc ∑ i ∈ s, (u i + v i) ^ 2
          = ∑ i ∈ s, u i ^ 2 + ∑ i ∈ s, v i ^ 2 + 2 * ∑ i ∈ s, u i * v i := by
            simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum]; ring_nf
        _ ≤ ∑ i ∈ s, u i ^ 2 + ∑ i ∈ s, v i ^ 2 +
              2 * (Real.sqrt (∑ i ∈ s, u i ^ 2) * Real.sqrt (∑ i ∈ s, v i ^ 2)) := by
            linarith
        _ = (Real.sqrt (∑ i ∈ s, u i ^ 2) + Real.sqrt (∑ i ∈ s, v i ^ 2)) ^ 2 := by
            rw [add_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
            ring
    exact h1.trans (add_le_add
      (Real.sqrt_le_sqrt (hu.sum_le_tsum s fun _ _ ↦ sq_nonneg _))
      (Real.sqrt_le_sqrt (hv.sum_le_tsum s fun _ _ ↦ sq_nonneg _)))
  have htsum_le : ∑' i, (u i + v i) ^ 2 ≤
      (Real.sqrt (∑' i, u i ^ 2) + Real.sqrt (∑' i, v i ^ 2)) ^ 2 := by
    refine hsum.tsum_le_of_sum_le fun s ↦ ?_
    have hs := hfin s
    rw [Real.sqrt_le_iff] at hs
    exact hs.2
  exact Real.sqrt_le_iff.mpr ⟨by positivity, htsum_le⟩

private lemma sourceTwoSum_add_le {f g : VanishingAtInfinitySection E}
    (hf : HasFiniteTwoNorm E f) (hg : HasFiniteTwoNorm E g) (x : G) :
    Summable (fun η : SourceFiber G x ↦ ‖(f + g) η.val‖ ^ 2) ∧
      Real.sqrt (sourceTwoSum E (f + g) x) ≤
        Real.sqrt (sourceTwoSum E f x) + Real.sqrt (sourceTwoSum E g x) := by
  obtain ⟨hsum, hle⟩ := sqrt_tsum_sq_add_le (fun η : SourceFiber G x ↦ ‖f η.val‖)
    (fun η : SourceFiber G x ↦ ‖g η.val‖) (hf.1 x) (hg.1 x)
  have hpt : ∀ η : SourceFiber G x, ‖(f + g) η.val‖ ^ 2 ≤ (‖f η.val‖ + ‖g η.val‖) ^ 2 := fun η ↦ by
    rw [VanishingAtInfinitySection.add_apply]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_add_le _ _)
  have hsum' := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt hsum
  exact ⟨hsum', (Real.sqrt_le_sqrt (hsum'.tsum_le_tsum hpt hsum)).trans hle⟩

private lemma rangeTwoSum_add_le {f g : VanishingAtInfinitySection E}
    (hf : HasFiniteTwoNorm E f) (hg : HasFiniteTwoNorm E g) (x : G) :
    Summable (fun α : RangeFiber G x ↦ ‖(f + g) α.val‖ ^ 2) ∧
      Real.sqrt (rangeTwoSum E (f + g) x) ≤
        Real.sqrt (rangeTwoSum E f x) + Real.sqrt (rangeTwoSum E g x) := by
  obtain ⟨hsum, hle⟩ := sqrt_tsum_sq_add_le (fun α : RangeFiber G x ↦ ‖f α.val‖)
    (fun α : RangeFiber G x ↦ ‖g α.val‖) (hf.2.1 x) (hg.2.1 x)
  have hpt : ∀ α : RangeFiber G x, ‖(f + g) α.val‖ ^ 2 ≤ (‖f α.val‖ + ‖g α.val‖) ^ 2 := fun α ↦ by
    rw [VanishingAtInfinitySection.add_apply]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_add_le _ _)
  have hsum' := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt hsum
  exact ⟨hsum', (Real.sqrt_le_sqrt (hsum'.tsum_le_tsum hpt hsum)).trans hle⟩

/-- Pointwise triangle inequality for `fiberTwoNorm`. -/
theorem fiberTwoNorm_add_le {f g : VanishingAtInfinitySection E}
    (hf : HasFiniteTwoNorm E f) (hg : HasFiniteTwoNorm E g) (x : G) :
    fiberTwoNorm E (f + g) x ≤ fiberTwoNorm E f x + fiberTwoNorm E g x := by
  rcases max_choice (sourceTwoSum E (f + g) x) (rangeTwoSum E (f + g) x) with hm | hm <;>
    rw [fiberTwoNorm, hm]
  · exact (sourceTwoSum_add_le hf hg x).2.trans (add_le_add
      (Real.sqrt_le_sqrt (le_max_left _ _)) (Real.sqrt_le_sqrt (le_max_left _ _)))
  · exact (rangeTwoSum_add_le hf hg x).2.trans (add_le_add
      (Real.sqrt_le_sqrt (le_max_right _ _)) (Real.sqrt_le_sqrt (le_max_right _ _)))

/-- Closure of `HasFiniteTwoNorm` under addition. -/
theorem hasFiniteTwoNorm_add {f g : VanishingAtInfinitySection E}
    (hf : HasFiniteTwoNorm E f) (hg : HasFiniteTwoNorm E g) :
    HasFiniteTwoNorm E (f + g) := by
  refine ⟨fun x ↦ (sourceTwoSum_add_le hf hg x).1, fun x ↦ (rangeTwoSum_add_le hf hg x).1,
    ⟨(twoNorm E f + twoNorm E g) ^ 2, ?_⟩⟩
  rintro _ ⟨x, rfl⟩
  have h1 := (fiberTwoNorm_add_le hf hg x).trans
    (add_le_add (fiberTwoNorm_le_twoNorm hf x) (fiberTwoNorm_le_twoNorm hg x))
  rw [fiberTwoNorm, Real.sqrt_le_iff] at h1
  exact h1.2

/-- Triangle inequality for the groupoid $2$-norm `twoNorm`. -/
theorem twoNorm_add_le {f g : VanishingAtInfinitySection E}
    (hf : HasFiniteTwoNorm E f) (hg : HasFiniteTwoNorm E g) :
    twoNorm E (f + g) ≤ twoNorm E f + twoNorm E g :=
  twoNorm_le_of_forall_fiberTwoNorm_le
    (add_nonneg (twoNorm_nonneg E f) (twoNorm_nonneg E g)) fun x ↦
    (fiberTwoNorm_add_le hf hg x).trans
      (add_le_add (fiberTwoNorm_le_twoNorm hf x) (fiberTwoNorm_le_twoNorm hg x))

/-- Closure of `HasFiniteTwoNorm` under negation. -/
theorem hasFiniteTwoNorm_neg {f : VanishingAtInfinitySection E} (hf : HasFiniteTwoNorm E f) :
    HasFiniteTwoNorm E (-f) := by
  simpa [HasFiniteTwoNorm, sourceTwoSum, rangeTwoSum] using hf

/-- Symmetry of `twoNorm` under negation. -/
@[simp] theorem twoNorm_neg (f : VanishingAtInfinitySection E) :
    twoNorm E (-f) = twoNorm E f := by
  simp [twoNorm, sourceTwoSum, rangeTwoSum]

/-- Closure of `HasFiniteTwoNorm` under subtraction. -/
theorem hasFiniteTwoNorm_sub {f g : VanishingAtInfinitySection E}
    (hf : HasFiniteTwoNorm E f) (hg : HasFiniteTwoNorm E g) :
    HasFiniteTwoNorm E (f - g) := by
  rw [sub_eq_add_neg]; exact hasFiniteTwoNorm_add hf (hasFiniteTwoNorm_neg hg)

/-- Subadditivity of `twoNorm` on differences. -/
theorem twoNorm_sub_le {f g : VanishingAtInfinitySection E}
    (hf : HasFiniteTwoNorm E f) (hg : HasFiniteTwoNorm E g) :
    twoNorm E (f - g) ≤ twoNorm E f + twoNorm E g := by
  rw [sub_eq_add_neg, ← twoNorm_neg g]
  exact twoNorm_add_le hf (hasFiniteTwoNorm_neg hg)

/-- Reverse triangle inequality on source fibers:
`|(T_f^{(s)}(x))^{1/2} - (T_g^{(s)}(x))^{1/2}| ≤ ‖f - g‖_2`. -/
theorem abs_sqrt_sourceTwoSum_sub_le {f g : VanishingAtInfinitySection E}
    (hf : HasFiniteTwoNorm E f) (hg : HasFiniteTwoNorm E g) (x : G) :
    |Real.sqrt (sourceTwoSum E f x) - Real.sqrt (sourceTwoSum E g x)| ≤ twoNorm E (f - g) := by
  have hstep : ∀ {u v : VanishingAtInfinitySection E}, HasFiniteTwoNorm E u →
      HasFiniteTwoNorm E v → Real.sqrt (sourceTwoSum E u x) ≤
        Real.sqrt (sourceTwoSum E v x) + twoNorm E (u - v) := fun {u v} hu hv ↦ by
    have huv := hasFiniteTwoNorm_sub hu hv
    calc Real.sqrt (sourceTwoSum E u x)
        = Real.sqrt (sourceTwoSum E (v + (u - v)) x) := by rw [add_sub_cancel]
      _ ≤ Real.sqrt (sourceTwoSum E v x) + Real.sqrt (sourceTwoSum E (u - v) x) :=
          (sourceTwoSum_add_le hv huv x).2
      _ ≤ Real.sqrt (sourceTwoSum E v x) + twoNorm E (u - v) :=
          add_le_add_right ((Real.sqrt_le_sqrt (le_max_left _ _)).trans
            (fiberTwoNorm_le_twoNorm huv x)) _
  have h1 := hstep hf hg
  have h2 := hstep hg hf
  rw [← twoNorm_neg (g - f), neg_sub] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Reverse triangle inequality on range fibers:
`|(T_f^{(r)}(x))^{1/2} - (T_g^{(r)}(x))^{1/2}| ≤ ‖f - g‖_2`. -/
theorem abs_sqrt_rangeTwoSum_sub_le {f g : VanishingAtInfinitySection E}
    (hf : HasFiniteTwoNorm E f) (hg : HasFiniteTwoNorm E g) (x : G) :
    |Real.sqrt (rangeTwoSum E f x) - Real.sqrt (rangeTwoSum E g x)| ≤ twoNorm E (f - g) := by
  have hstep : ∀ {u v : VanishingAtInfinitySection E}, HasFiniteTwoNorm E u →
      HasFiniteTwoNorm E v → Real.sqrt (rangeTwoSum E u x) ≤
        Real.sqrt (rangeTwoSum E v x) + twoNorm E (u - v) := fun {u v} hu hv ↦ by
    have huv := hasFiniteTwoNorm_sub hu hv
    calc Real.sqrt (rangeTwoSum E u x)
        = Real.sqrt (rangeTwoSum E (v + (u - v)) x) := by rw [add_sub_cancel]
      _ ≤ Real.sqrt (rangeTwoSum E v x) + Real.sqrt (rangeTwoSum E (u - v) x) :=
          (rangeTwoSum_add_le hv huv x).2
      _ ≤ Real.sqrt (rangeTwoSum E v x) + twoNorm E (u - v) :=
          add_le_add_right ((Real.sqrt_le_sqrt (le_max_right _ _)).trans
            (fiberTwoNorm_le_twoNorm huv x)) _
  have h1 := hstep hf hg
  have h2 := hstep hg hf
  rw [← twoNorm_neg (g - f), neg_sub] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Uniform reverse triangle inequality for `fiberTwoNorm` bounded by `twoNorm E (f - g)`. -/
theorem abs_fiberTwoNorm_sub_le {f g : VanishingAtInfinitySection E}
    (hf : HasFiniteTwoNorm E f) (hg : HasFiniteTwoNorm E g) (x : G) :
    |fiberTwoNorm E f x - fiberTwoNorm E g x| ≤ twoNorm E (f - g) := by
  have hstep : ∀ {u v : VanishingAtInfinitySection E}, HasFiniteTwoNorm E u →
      HasFiniteTwoNorm E v → fiberTwoNorm E u x ≤ fiberTwoNorm E v x + twoNorm E (u - v) :=
    fun {u v} hu hv ↦ by
      have huv := hasFiniteTwoNorm_sub hu hv
      calc fiberTwoNorm E u x
          = fiberTwoNorm E (v + (u - v)) x := by rw [add_sub_cancel]
        _ ≤ fiberTwoNorm E v x + fiberTwoNorm E (u - v) x := fiberTwoNorm_add_le hv huv x
        _ ≤ fiberTwoNorm E v x + twoNorm E (u - v) :=
            add_le_add_right (fiberTwoNorm_le_twoNorm huv x) _
  have h1 := hstep hf hg
  have h2 := hstep hg hf
  rw [← twoNorm_neg (g - f), neg_sub] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma sourceTwoSum_smul_eq (c : ℂ) {f : VanishingAtInfinitySection E}
    (hf : HasFiniteTwoNorm E f) (x : G) :
    Summable (fun η : SourceFiber G x ↦ ‖(c • f) η.val‖ ^ 2) ∧
      sourceTwoSum E (c • f) x = ‖c‖ ^ 2 * sourceTwoSum E f x := by
  have heq : (fun η : SourceFiber G x ↦ ‖(c • f) η.val‖ ^ 2) =
      fun η : SourceFiber G x ↦ ‖c‖ ^ 2 * ‖f η.val‖ ^ 2 := by
    ext η; rw [VanishingAtInfinitySection.smul_apply, norm_smul, mul_pow]
  exact ⟨heq ▸ (hf.1 x).mul_left (‖c‖ ^ 2), by
    rw [sourceTwoSum_def, sourceTwoSum_def, heq, (hf.1 x).tsum_mul_left (‖c‖ ^ 2)]⟩

private lemma rangeTwoSum_smul_eq (c : ℂ) {f : VanishingAtInfinitySection E}
    (hf : HasFiniteTwoNorm E f) (x : G) :
    Summable (fun α : RangeFiber G x ↦ ‖(c • f) α.val‖ ^ 2) ∧
      rangeTwoSum E (c • f) x = ‖c‖ ^ 2 * rangeTwoSum E f x := by
  have heq : (fun α : RangeFiber G x ↦ ‖(c • f) α.val‖ ^ 2) =
      fun α : RangeFiber G x ↦ ‖c‖ ^ 2 * ‖f α.val‖ ^ 2 := by
    ext α; rw [VanishingAtInfinitySection.smul_apply, norm_smul, mul_pow]
  exact ⟨heq ▸ (hf.2.1 x).mul_left (‖c‖ ^ 2), by
    rw [rangeTwoSum_def, rangeTwoSum_def, heq, (hf.2.1 x).tsum_mul_left (‖c‖ ^ 2)]⟩

/-- Closure of `HasFiniteTwoNorm` under scalar multiplication. -/
theorem hasFiniteTwoNorm_smul (c : ℂ) {f : VanishingAtInfinitySection E}
    (hf : HasFiniteTwoNorm E f) :
    HasFiniteTwoNorm E (c • f) := by
  refine ⟨fun x ↦ (sourceTwoSum_smul_eq c hf x).1, fun x ↦ (rangeTwoSum_smul_eq c hf x).1,
    ⟨(‖c‖ * twoNorm E f) ^ 2, ?_⟩⟩
  rintro _ ⟨x, rfl⟩
  dsimp only
  rw [(sourceTwoSum_smul_eq c hf x).2, (rangeTwoSum_smul_eq c hf x).2,
    ← mul_max_of_nonneg _ _ (sq_nonneg ‖c‖)]
  have hx := (Real.sqrt_le_iff.mp (fiberTwoNorm_le_twoNorm hf x)).2
  exact (mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans_eq (by ring)

/-- Homogeneity of `twoNorm` under complex scalar multiplication. -/
theorem twoNorm_smul (c : ℂ) {f : VanishingAtInfinitySection E}
    (hf : HasFiniteTwoNorm E f) :
    twoNorm E (c • f) = ‖c‖ * twoNorm E f := by
  have hle : ∀ (z : ℂ) {u : VanishingAtInfinitySection E}, HasFiniteTwoNorm E u →
      twoNorm E (z • u) ≤ ‖z‖ * twoNorm E u := fun z {u} hu ↦
    twoNorm_le_of_forall_fiberTwoNorm_le (mul_nonneg (norm_nonneg z) (twoNorm_nonneg E u))
      fun x ↦ by
        rw [fiberTwoNorm, (sourceTwoSum_smul_eq z hu x).2, (rangeTwoSum_smul_eq z hu x).2,
          ← mul_max_of_nonneg _ _ (sq_nonneg ‖z‖),
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg z)]
        exact mul_le_mul_of_nonneg_left (fiberTwoNorm_le_twoNorm hu x) (norm_nonneg z)
  refine le_antisymm (hle c hf) ?_
  by_cases hc : c = 0
  · simp [hc]
  · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hinv : f = c⁻¹ • (c • f) := by ext γ; simp [inv_smul_smul₀ hc]
    have h1 : twoNorm E f ≤ ‖c‖⁻¹ * twoNorm E (c • f) := by
      conv_lhs => rw [hinv]
      simpa [norm_inv] using hle c⁻¹ (hasFiniteTwoNorm_smul c hf)
    exact (mul_le_mul_of_nonneg_left h1 hpos.le).trans_eq (mul_inv_cancel_left₀ hpos.ne' _)

/-- The $\mathbb{C}$-submodule $\ell^2(\Sigma; G) \subseteq C_0(\Sigma; G)$ of sections with
finite $2$-norm approximable in $\|\cdot\|_2$ by compactly supported sections $C_c(\Sigma; G)$. -/
def L2Section (E : Twist G) : Submodule ℂ (VanishingAtInfinitySection E) where
  carrier := {f : VanishingAtInfinitySection E | HasFiniteTwoNorm E f ∧
    ∀ ε > 0, ∃ g : CompactlySupportedSection E,
      HasFiniteTwoNorm E g.toVanishingAtInfinitySection ∧
      twoNorm E (f - g.toVanishingAtInfinitySection) < ε}
  zero_mem' := ⟨hasFiniteTwoNorm_zero E, fun ε hε ↦ ⟨0, by
    have h0 : (0 : CompactlySupportedSection E).toVanishingAtInfinitySection = 0 := by ext; rfl
    exact h0 ▸ ⟨hasFiniteTwoNorm_zero E, by simpa using hε⟩⟩⟩
  add_mem' := fun {f₁ f₂} hf₁ hf₂ ↦ ⟨hasFiniteTwoNorm_add hf₁.1 hf₂.1, fun ε hε ↦ by
    obtain ⟨g₁, hg₁_fin, hg₁⟩ := hf₁.2 (ε / 2) (half_pos hε)
    obtain ⟨g₂, hg₂_fin, hg₂⟩ := hf₂.2 (ε / 2) (half_pos hε)
    have hadd : (g₁ + g₂).toVanishingAtInfinitySection =
        g₁.toVanishingAtInfinitySection + g₂.toVanishingAtInfinitySection := by ext; rfl
    refine ⟨g₁ + g₂, hadd ▸ hasFiniteTwoNorm_add hg₁_fin hg₂_fin, ?_⟩
    have hsub : f₁ + f₂ - (g₁ + g₂).toVanishingAtInfinitySection =
        (f₁ - g₁.toVanishingAtInfinitySection) + (f₂ - g₂.toVanishingAtInfinitySection) := by
      rw [hadd]; abel
    rw [hsub]
    exact (twoNorm_add_le (hasFiniteTwoNorm_sub hf₁.1 hg₁_fin)
      (hasFiniteTwoNorm_sub hf₂.1 hg₂_fin)).trans_lt (by linarith)⟩
  smul_mem' := fun c {f} hf ↦ ⟨hasFiniteTwoNorm_smul c hf.1, fun ε hε ↦ by
    by_cases hc : c = 0
    · subst hc
      have h0 : (0 : CompactlySupportedSection E).toVanishingAtInfinitySection = 0 := by ext; rfl
      exact ⟨0, h0 ▸ hasFiniteTwoNorm_zero E, by simpa [h0] using hε⟩
    · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      obtain ⟨g, hg_fin, hg⟩ := hf.2 (ε / ‖c‖) (div_pos hε hc_pos)
      have hsmul : (c • g).toVanishingAtInfinitySection =
          c • g.toVanishingAtInfinitySection := by ext; rfl
      refine ⟨c • g, hsmul ▸ hasFiniteTwoNorm_smul c hg_fin, ?_⟩
      rw [hsmul, ← smul_sub, twoNorm_smul c (hasFiniteTwoNorm_sub hf.1 hg_fin)]
      exact (mul_lt_mul_of_pos_left hg hc_pos).trans_eq (mul_div_cancel₀ ε hc_pos.ne')⟩

/-- Definitional carrier characterization of `L2Section E`. -/
theorem l2Section_def (E : Twist G) :
    (L2Section E : Set (VanishingAtInfinitySection E)) =
      {f : VanishingAtInfinitySection E | HasFiniteTwoNorm E f ∧
        ∀ ε > 0, ∃ g : CompactlySupportedSection E,
          HasFiniteTwoNorm E g.toVanishingAtInfinitySection ∧
          twoNorm E (f - g.toVanishingAtInfinitySection) < ε} := by rfl

/-- Every section in `L2Section E` has finite $2$-norm. -/
theorem L2Section.hasFiniteTwoNorm {f : VanishingAtInfinitySection E} (hf : f ∈ L2Section E) :
    HasFiniteTwoNorm E f := by exact hf.1

/-- Approximation of any `f ∈ L2Section E` in `twoNorm` by `CompactlySupportedSection E`. -/
theorem L2Section.exists_compactlySupported_twoNorm_lt {f : VanishingAtInfinitySection E}
    (hf : f ∈ L2Section E) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : CompactlySupportedSection E, HasFiniteTwoNorm E g.toVanishingAtInfinitySection ∧
      twoNorm E (f - g.toVanishingAtInfinitySection) < ε := by exact hf.2 ε hε

/-- Bundled normed vector space $\ell^2(\Sigma; G)$ equipped with the groupoid $2$-norm
`twoNorm` (avoiding any norm diamond with the supremum norm on `VanishingAtInfinitySection E`). -/
@[ext] structure L2SectionSpace (E : Twist G) where
  /-- Underlying $C_0(\Sigma; G)$ section. -/
  toSection : VanishingAtInfinitySection E
  /-- Proof that `toSection` belongs to `L2Section E`. -/
  mem_l2Section : toSection ∈ L2Section E

namespace L2SectionSpace

/-- Zero element of `L2SectionSpace E`. -/
noncomputable instance instZero : Zero (L2SectionSpace E) := ⟨⟨0, (L2Section E).zero_mem⟩⟩

/-- Addition on `L2SectionSpace E`. -/
noncomputable instance instAdd : Add (L2SectionSpace E) :=
  ⟨fun u v ↦ ⟨u.toSection + v.toSection, (L2Section E).add_mem u.mem_l2Section v.mem_l2Section⟩⟩

/-- Negation on `L2SectionSpace E`. -/
noncomputable instance instNeg : Neg (L2SectionSpace E) :=
  ⟨fun u ↦ ⟨-u.toSection, (L2Section E).neg_mem u.mem_l2Section⟩⟩

/-- Subtraction on `L2SectionSpace E`. -/
noncomputable instance instSub : Sub (L2SectionSpace E) :=
  ⟨fun u v ↦ ⟨u.toSection - v.toSection, (L2Section E).sub_mem u.mem_l2Section v.mem_l2Section⟩⟩

/-- Complex scalar multiplication on `L2SectionSpace E`. -/
noncomputable instance instSMulComplex : SMul ℂ (L2SectionSpace E) :=
  ⟨fun c u ↦ ⟨c • u.toSection, (L2Section E).smul_mem c u.mem_l2Section⟩⟩

/-- Natural-number scalar multiplication on `L2SectionSpace E`. -/
noncomputable instance instSMulNat : SMul ℕ (L2SectionSpace E) :=
  ⟨fun n u ↦ ⟨n • u.toSection, by
    simpa [Nat.cast_smul_eq_nsmul ℂ] using (L2Section E).smul_mem (n : ℂ) u.mem_l2Section⟩⟩

/-- Integer scalar multiplication on `L2SectionSpace E`. -/
noncomputable instance instSMulInt : SMul ℤ (L2SectionSpace E) :=
  ⟨fun z u ↦ ⟨z • u.toSection, by
    simpa [Int.cast_smul_eq_zsmul ℂ] using (L2Section E).smul_mem (z : ℂ) u.mem_l2Section⟩⟩

/-- Underlying section of `0 : L2SectionSpace E`. -/
@[simp] theorem toSection_zero : (0 : L2SectionSpace E).toSection = 0 := by rfl

/-- Underlying section of `u + v` in `L2SectionSpace E`. -/
@[simp] theorem toSection_add (u v : L2SectionSpace E) :
    (u + v).toSection = u.toSection + v.toSection := by rfl

/-- Underlying section of `-u` in `L2SectionSpace E`. -/
@[simp] theorem toSection_neg (u : L2SectionSpace E) : (-u).toSection = -u.toSection := by rfl

/-- Underlying section of `u - v` in `L2SectionSpace E`. -/
@[simp] theorem toSection_sub (u v : L2SectionSpace E) :
    (u - v).toSection = u.toSection - v.toSection := by rfl

/-- Underlying section of `c • u` in `L2SectionSpace E`. -/
@[simp] theorem toSection_smul (c : ℂ) (u : L2SectionSpace E) :
    (c • u).toSection = c • u.toSection := by rfl

/-- Additive group structure on `L2SectionSpace E`. -/
noncomputable instance instAddCommGroup : AddCommGroup (L2SectionSpace E) :=
  Function.Injective.addCommGroup toSection (fun _ _ ↦ L2SectionSpace.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Complex vector space structure on `L2SectionSpace E`. -/
noncomputable instance instModule : Module ℂ (L2SectionSpace E) :=
  Function.Injective.module ℂ ⟨⟨toSection, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ L2SectionSpace.ext) (fun _ _ ↦ rfl)

/-- Groupoid $2$-norm on `L2SectionSpace E`. -/
noncomputable instance instNorm : Norm (L2SectionSpace E) := ⟨fun u ↦ twoNorm E u.toSection⟩

/-- Induced `NormedAddCommGroup` structure on `L2SectionSpace E` with norm `twoNorm`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (L2SectionSpace E) :=
  NormedAddCommGroup.ofCore (𝕜 := ℂ) (by
    exact
      { norm_nonneg := fun u ↦ twoNorm_nonneg E u.toSection
        norm_smul := fun c u ↦ twoNorm_smul c (L2Section.hasFiniteTwoNorm u.mem_l2Section)
        norm_triangle := fun u v ↦ twoNorm_add_le (L2Section.hasFiniteTwoNorm u.mem_l2Section)
          (L2Section.hasFiniteTwoNorm v.mem_l2Section)
        norm_eq_zero_iff := fun u ↦ ⟨fun h0 ↦ L2SectionSpace.ext
          (eq_zero_of_twoNorm_eq_zero (L2Section.hasFiniteTwoNorm u.mem_l2Section) h0),
          fun h0 ↦ by subst h0; exact twoNorm_zero E⟩ })

/-- Induced `NormedSpace ℂ` structure on `L2SectionSpace E`. -/
noncomputable instance instNormedSpace : NormedSpace ℂ (L2SectionSpace E) where
  norm_smul_le c u := by exact (twoNorm_smul c (L2Section.hasFiniteTwoNorm u.mem_l2Section)).le

/-- Formula for the norm on `L2SectionSpace E`. -/
@[simp] theorem norm_def (u : L2SectionSpace E) : ‖u‖ = twoNorm E u.toSection := by rfl

end L2SectionSpace

end TriangleAndSubmodule

/-! ### Compactly Supported Sections and Reduced $C^*$-Norm Comparison -/

section CompactSupportTwoNorm

variable {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G] {E : Twist G}

private lemma compact_source_range_le_iNorm_sq
    (f : CompactlySupportedSection E) (x : G) :
    (Summable fun η : SourceFiber G x ↦ ‖f η.val‖ ^ 2) ∧
    (Summable fun α : RangeFiber G x ↦ ‖f α.val‖ ^ 2) ∧
    max (sourceTwoSum E f.toVanishingAtInfinitySection x)
      (rangeTwoSum E f.toVanishingAtInfinitySection x) ≤ f.iNorm ^ 2 := by
  have hs0 : ∀ η : SourceFiber G x,
      η ∉ CompactlySupportedSection.sourceSupportFinset f x → ‖f η.val‖ ^ 2 = 0 := fun η hη ↦ by
    have hf0 : f η.val = 0 := by
      by_contra hne
      exact hη (CompactlySupportedSection.mem_sourceSupportFinset_of_apply_ne_zero hne)
    simp [hf0]
  have hr0 : ∀ α : RangeFiber G x,
      α ∉ CompactlySupportedSection.rangeSupportFinset f x → ‖f α.val‖ ^ 2 = 0 := fun α hα ↦ by
    have hf0 : f α.val = 0 := by
      by_contra hne
      exact hα (CompactlySupportedSection.mem_rangeSupportFinset_of_apply_ne_zero hne)
    simp [hf0]
  refine ⟨summable_of_ne_finset_zero hs0, summable_of_ne_finset_zero hr0, max_le ?_ ?_⟩
  · change (∑' η : SourceFiber G x, ‖f η.val‖ ^ 2) ≤ f.iNorm ^ 2
    rw [tsum_eq_sum hs0]
    exact (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _).trans
      ((sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) f.iNorm_nonneg).mpr
        (CompactlySupportedSection.sourceL1Norm_le_iNorm f x))
  · change (∑' α : RangeFiber G x, ‖f α.val‖ ^ 2) ≤ f.iNorm ^ 2
    rw [tsum_eq_sum hr0]
    exact (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _).trans
      ((sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) f.iNorm_nonneg).mpr
        (CompactlySupportedSection.rangeL1Norm_le_iNorm f x))

/-- Every compactly supported section has finite $2$-norm. -/
theorem CompactlySupportedSection.hasFiniteTwoNorm (f : CompactlySupportedSection E) :
    HasFiniteTwoNorm E f.toVanishingAtInfinitySection := by
  refine ⟨fun x ↦ (compact_source_range_le_iNorm_sq f x).1,
    fun x ↦ (compact_source_range_le_iNorm_sq f x).2.1, ⟨f.iNorm ^ 2, ?_⟩⟩
  rintro _ ⟨x, rfl⟩
  exact (compact_source_range_le_iNorm_sq f x).2.2

/-- Membership criterion for `L2Section E` over an étale groupoid. -/
@[simp] theorem mem_l2Section_iff {f : VanishingAtInfinitySection E} :
    f ∈ L2Section E ↔ HasFiniteTwoNorm E f ∧
      ∀ ε > 0, ∃ g : CompactlySupportedSection E,
        twoNorm E (f - g.toVanishingAtInfinitySection) < ε := by
  exact ⟨fun hf ↦ ⟨hf.1, fun ε hε ↦ let ⟨g, _, hg⟩ := hf.2 ε hε; ⟨g, hg⟩⟩,
   fun ⟨hf, happrox⟩ ↦ ⟨hf, fun ε hε ↦ let ⟨g, hg⟩ := happrox ε hε; ⟨g, g.hasFiniteTwoNorm, hg⟩⟩⟩

/-- Domination $\|f\|_2 \le \|f\|_I$ of the $2$-norm by Renault's $I$-norm on $C_c(\Sigma; G)$. -/
theorem CompactlySupportedSection.twoNorm_le_iNorm (f : CompactlySupportedSection E) :
    f.twoNorm ≤ f.iNorm :=
  twoNorm_le_of_forall_fiberTwoNorm_le (E := E) (f := f.toVanishingAtInfinitySection)
    f.iNorm_nonneg fun x ↦ by
      rw [fiberTwoNorm, Real.sqrt_le_iff]
      exact ⟨f.iNorm_nonneg, (compact_source_range_le_iNorm_sq f x).2.2⟩

/-- Every compactly supported section belongs to `L2Section E`. -/
theorem CompactlySupportedSection.mem_l2Section (f : CompactlySupportedSection E) :
    f.toVanishingAtInfinitySection ∈ L2Section E :=
  mem_l2Section_iff.mpr ⟨f.hasFiniteTwoNorm, fun _ hε ↦ ⟨f, by simpa using hε⟩⟩

/-- Canonical linear embedding $C_c(\Sigma; G) \hookrightarrow \ell^2(\Sigma; G)$ into the
bundled `twoNorm` space `L2SectionSpace E`. -/
noncomputable def CompactlySupportedSection.toL2SectionSpace [T2Space (Quiver.Total G)]
    [LocallyCompactSpace (Quiver.Total G)] :
    CompactlySupportedSection E →ₗ[ℂ] L2SectionSpace E where
  toFun f := ⟨f.toVanishingAtInfinitySection, f.mem_l2Section⟩
  map_add' _ _ := by ext1; ext; rfl
  map_smul' _ _ := by ext1; ext; rfl

/-- Underlying $C_0(\Sigma; G)$ section of `CompactlySupportedSection.toL2SectionSpace f`. -/
@[simp] theorem CompactlySupportedSection.toSection_toL2SectionSpace [T2Space (Quiver.Total G)]
    [LocallyCompactSpace (Quiver.Total G)] (f : CompactlySupportedSection E) :
    (CompactlySupportedSection.toL2SectionSpace f).toSection =
      f.toVanishingAtInfinitySection := by rfl

/-- Compactly supported sections $C_c(\Sigma; G)$ are dense in `L2SectionSpace E` with respect
to $\|\cdot\|_2$. -/
theorem CompactlySupportedSection.denseRange_toL2SectionSpace [T2Space (Quiver.Total G)]
    [LocallyCompactSpace (Quiver.Total G)] :
    DenseRange (CompactlySupportedSection.toL2SectionSpace (E := E)) := by
  rw [Metric.denseRange_iff]
  intro u ε hε
  obtain ⟨g, _, hg⟩ := L2Section.exists_compactlySupported_twoNorm_lt u.mem_l2Section hε
  exact ⟨g, by rw [dist_eq_norm, L2SectionSpace.norm_def, L2SectionSpace.toSection_sub,
    CompactlySupportedSection.toSection_toL2SectionSpace]; exact hg⟩

/-- Every $f \in C_c(\Sigma; G)$ satisfies $\|f\|_2 \le \|f\|_r$. -/
theorem CompactlySupportedSection.twoNorm_le_reducedNorm [T2Space (Quiver.Total G)]
    [LocallyCompactSpace (Quiver.Total G)] (f : CompactlySupportedSection E) :
    f.twoNorm ≤ f.reducedNorm := by
  have hsrc : ∀ (g : CompactlySupportedSection E) (x : G),
      sourceTwoSum E g.toVanishingAtInfinitySection x ≤ g.reducedNorm ^ 2 := by
    intro g x
    let u₀ : SourceFiber G x := ⟨gunit x, gunit_left x⟩
    let e₀ : LineFiber E (gunit x) := LineFiber.mk 1 ⟨E.unitEmbed 1 x, E.proj_unitEmbed 1 x⟩
    let ξ₀ : FiberL2 E x := fiberSingle E u₀ e₀
    have hξ₀ : ‖ξ₀‖ = 1 := by simp [ξ₀, e₀, LineFiber.norm_mk]
    have hvec : ∀ η : SourceFiber G x, fiberRepCLM g x ξ₀ η = g η.val := by
      intro η
      rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ)]
      let w := fiberRepCLM g x ξ₀ η - g η.val
      have hw : ⟪fiberSingle E η w, fiberRepCLM g x ξ₀⟫_ℂ = ⟪w, g η.val⟫_ℂ := by
        rw [inner_fiberRepCLM_single]
        congr 1
        have harg : gmul η.val (ginv u₀.val) (by rw [ginv_right, η.property, u₀.property]) =
            η.val := by
          calc gmul η.val (ginv u₀.val) (by rw [ginv_right, η.property, u₀.property])
              = gmul η.val (gunit x) (by rw [gunit_right]; exact η.property) := by
                change gmul η.val (ginv (gunit x)) _ = _; congr 1; exact ginv_gunit x
            _ = η.val := gmul_gunit η.val η.property
        have hcast := LineFiber.fiberCast_apply g.toFun harg
        induction hv : g (gmul η.val (ginv u₀.val) (by rw [ginv_right, η.property, u₀.property]))
          using LineFiber.ind with
        | h z τ =>
          rw [hv, LineFiber.fiberCast_mk] at hcast
          rw [LineFiber.fiberMul_mk, LineFiber.fiberCast_mk, mul_one]
          have hcomp_unit : (E.proj τ.val).left = (E.proj (E.unitEmbed 1 x)).right := by
            rw [τ.property, E.proj_unitEmbed, gunit_right, gmul_left, ginv_left]; exact
                gunit_right x
          have hl : x = (E.proj τ.val).left := by
            rw [τ.property, gmul_left, ginv_left]; exact (gunit_right x).symm
          have hmul : E.mul τ.val (E.unitEmbed 1 x) hcomp_unit = τ.val := by
            calc E.mul τ.val (E.unitEmbed 1 x) hcomp_unit
                = E.mul τ.val (E.unitEmbed 1 (E.proj τ.val).left)
                    (by rw [E.proj_unitEmbed, gunit_right]) := by
                  congr 1; exact congrArg (E.unitEmbed 1) hl
              _ = τ.val := E.mul_unitEmbed_one τ.val
          have hsub : (⟨E.mul τ.val (E.unitEmbed 1 x) hcomp_unit, by
              rw [E.proj_mul]
              calc gmul (E.proj τ.val) (E.proj (E.unitEmbed 1 x)) hcomp_unit
                  = gmul η.val (gunit x) (by rw [gunit_right]; exact η.property) := by
                    congr 1
                    · exact τ.property.trans harg
                    · exact E.proj_unitEmbed 1 x
                _ = η.val := gmul_gunit η.val η.property⟩ : E.Fiber η.val) =
              ⟨τ.val, τ.property.trans harg⟩ := Subtype.ext hmul
          rw [hsub]; exact hcast
      rw [inner_sub_right, ← inner_fiberSingle_left E η, hw, sub_self]
    have hnorm_sq : sourceTwoSum E g.toVanishingAtInfinitySection x = ‖fiberRepCLM g x ξ₀‖ ^ 2 := by
      have hlp := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) (fiberRepCLM g x ξ₀)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hlp
      rw [hlp, sourceTwoSum]
      exact tsum_congr fun η ↦ by rw [hvec η]; rfl
    have hop : ‖fiberRepCLM g x ξ₀‖ ≤ g.reducedNorm := by
      calc ‖fiberRepCLM g x ξ₀‖
          ≤ ‖fiberRepCLM g x‖ * ‖ξ₀‖ := (fiberRepCLM g x).le_opNorm ξ₀
        _ = ‖fiberRepOfCStar E x (toReducedGroupoidCStar E g)‖ := by
            rw [hξ₀, mul_one, fiberRepOfCStar_toReducedGroupoidCStar]
        _ ≤ g.reducedNorm := norm_fiberRepOfCStar_le x _
    rw [hnorm_sq]
    exact (sq_le_sq₀ (norm_nonneg _) g.reducedNorm_nonneg).mpr hop
  refine twoNorm_le_of_forall_fiberTwoNorm_le (E := E) (f := f.toVanishingAtInfinitySection)
    f.reducedNorm_nonneg fun x ↦ ?_
  rw [fiberTwoNorm, Real.sqrt_le_iff]
  refine ⟨f.reducedNorm_nonneg, max_le (hsrc f x) ?_⟩
  have hrng : rangeTwoSum E f.toVanishingAtInfinitySection x =
      sourceTwoSum E (star f).toVanishingAtInfinitySection x := by
    rw [rangeTwoSum, sourceTwoSum]
    refine (sourceFiberEquivRangeFiber x).tsum_eq
      (fun α : RangeFiber G x ↦ ‖f α.val‖ ^ 2) |>.symm.trans (tsum_congr fun η ↦ ?_)
    have hcast : ∀ {γ₁ γ₂ : Quiver.Total G} (h : γ₁ = γ₂) (v : LineFiber E γ₁),
        ‖LineFiber.fiberCast h v‖ = ‖v‖ := fun h _ ↦ by subst h; rfl
    simp [CompactlySupportedSection.toVanishingAtInfinitySection_apply,
      CompactlySupportedSection.star_apply, hcast, LineFiber.norm_fiberStar]
    rfl
  have hstar_norm : (star f).reducedNorm = f.reducedNorm := by
    rw [CompactlySupportedSection.reducedNorm_def, CompactlySupportedSection.reducedNorm_def,
      map_star, norm_star]
  rw [hrng, ← hstar_norm]
  exact hsrc (star f) x

end CompactSupportTwoNorm

/-! ### Continuity of Fiberwise $\ell^2$-Sums on $C_c(\Sigma; G)$ -/

section FiberTwoNormCompactContinuity

private lemma isOpen_biInter_finset_dep {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {U : ∀ i ∈ s, Set X} (hU : ∀ i (hi : i ∈ s), IsOpen (U i hi)) :
    IsOpen (⋂ i, ⋂ (hi : i ∈ s), U i hi) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' _ ih =>
    have heq : (⋂ i, ⋂ (hi : i ∈ insert a s'), U i hi) =
        U a (Finset.mem_insert_self a s') ∩
          ⋂ i, ⋂ (hi : i ∈ s'), U i (Finset.mem_insert_of_mem hi) := by
      ext x; simp only [Set.mem_iInter, Finset.mem_insert, Set.mem_inter_iff]
      exact ⟨fun h ↦ ⟨h a (Or.inl rfl), fun i hi ↦ h i (Or.inr hi)⟩,
        fun ⟨ha, hs⟩ i hi ↦ hi.elim (fun hia ↦ hia ▸ ha) (fun his ↦ hs i his)⟩
    rw [heq]
    exact (hU a (Finset.mem_insert_self a s')).inter
      (ih fun i hi ↦ hU i (Finset.mem_insert_of_mem hi))

variable {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G] [T2Space (Quiver.Total G)]

private lemma exists_pairwiseDisjoint_openBisections (S : Finset (Quiver.Total G)) :
    ∃ V : Quiver.Total G → Set (Quiver.Total G),
      ∀ γ ∈ S, IsOpenBisection (V γ) ∧ γ ∈ V γ ∧
        ∀ η ∈ S, η ≠ γ → Disjoint (V γ) (V η) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ ∅, fun _ h ↦ by simp at h⟩
  | @insert γ₀ S' hγ₀ ih =>
    obtain ⟨V', hV'⟩ := ih
    obtain ⟨B₀, hB₀, hγ₀B₀, _⟩ := exists_isOpenBisection_mem_subset isOpen_univ (Set.mem_univ γ₀)
    have hsep : ∀ η ∈ S', ∃ U W : Set (Quiver.Total G),
        IsOpen U ∧ IsOpen W ∧ γ₀ ∈ U ∧ η ∈ W ∧ Disjoint U W := fun η hη ↦
      t2_separation fun h ↦ hγ₀ (h ▸ hη)
    choose U W hUo hWo hγ₀U hηW hUW using hsep
    refine ⟨fun γ ↦ if γ = γ₀ then B₀ ∩ ⋂ (η : Quiver.Total G) (hη : η ∈ S'), U η hη
      else if h : γ ∈ S' then V' γ ∩ W γ h else ∅, fun γ hγ ↦ ?_⟩
    rcases Finset.mem_insert.mp hγ with rfl | hγS'
    · simp only [↓reduceIte]
      have hopen : IsOpen (B₀ ∩ ⋂ (η : Quiver.Total G) (hη : η ∈ S'), U η hη) :=
        hB₀.isOpen.inter (isOpen_biInter_finset_dep S' fun η hη ↦ hUo η hη)
      refine ⟨⟨hopen, hB₀.injOn_left.mono Set.inter_subset_left,
        hB₀.injOn_right.mono Set.inter_subset_left⟩,
        ⟨hγ₀B₀, Set.mem_iInter₂.mpr fun η hη ↦ hγ₀U η hη⟩, fun η hη hne ↦ ?_⟩
      have hηS' : η ∈ S' := (Finset.mem_insert.mp hη).resolve_left hne
      simp only [hne, ↓reduceIte, dite_eq_left hηS']
      exact (hUW η hηS').mono (Set.inter_subset_right.trans (Set.iInter₂_subset η hηS'))
        Set.inter_subset_right
    · have hne₀ : γ ≠ γ₀ := fun h ↦ hγ₀ (h ▸ hγS')
      simp only [hne₀, ↓reduceIte, dite_eq_left hγS']
      obtain ⟨hBγ, hγV', hdisj'⟩ := hV' γ hγS'
      refine ⟨⟨hBγ.isOpen.inter (hWo γ hγS'), hBγ.injOn_left.mono Set.inter_subset_left,
        hBγ.injOn_right.mono Set.inter_subset_left⟩, ⟨hγV', hηW γ hγS'⟩, fun η hη hne ↦ ?_⟩
      rcases Finset.mem_insert.mp hη with rfl | hηS'
      · simp only [↓reduceIte]
        exact (hUW γ hγS').symm.mono Set.inter_subset_right
          (Set.inter_subset_right.trans (Set.iInter₂_subset γ hγS'))
      · have hηne₀ : η ≠ γ₀ := fun h ↦ hγ₀ (h ▸ hηS')
        simp only [hηne₀, ↓reduceIte, dite_eq_left hηS']
        exact (hdisj' η hηS' hne).mono Set.inter_subset_left Set.inter_subset_left

variable {E : Twist G}

omit [IsEtaleGroupoid G] [T2Space (Quiver.Total G)] in
/-- Pointwise norm squared `γ ↦ ‖f γ‖ ^ 2` is continuous on `Quiver.Total G` for every
`f ∈ C_0(Σ; G)`. -/
theorem continuous_norm_sq_apply (f : VanishingAtInfinitySection E) :
    Continuous fun γ : Quiver.Total G ↦ ‖f γ‖ ^ 2 :=
  (IsContinuousSection.continuous_norm f.continuous_toFun).pow 2

omit [T2Space (Quiver.Total G)] in
private lemma continuousAt_section_norm_sq_bisection (f : VanishingAtInfinitySection E)
    {B : Set (Quiver.Total G)} (hB : IsOpenBisection B) (x₀ : G)
    (hx₀ : x₀ ∈ Quiver.Total.left '' B) :
    ∃ (W : Set G) (σ : G → Quiver.Total G),
      IsOpen W ∧ x₀ ∈ W ∧ (∀ x ∈ W, σ x ∈ B ∧ (σ x).left = x) ∧
      ContinuousOn (fun x ↦ ‖f (σ x)‖ ^ 2) W := by
  classical
  let emb := hB.isOpenEmbedding_left
  let W : Set G := Quiver.Total.left '' B
  have hex : ∀ x : G, x ∈ W → ∃ γ : B, γ.val.left = x := fun _ ⟨γ, hγB, hγx⟩ ↦ ⟨⟨γ, hγB⟩, hγx⟩
  let σ : G → Quiver.Total G := fun x ↦ if hx : x ∈ W then (Classical.choose (hex x hx)).val
    else gunit x
  have hσ_mem : ∀ x ∈ W, σ x ∈ B ∧ (σ x).left = x := fun x hx ↦ by
    simp only [σ, dite_eq_left hx]
    exact ⟨(Classical.choose (hex x hx)).property, Classical.choose_spec (hex x hx)⟩
  refine ⟨W, σ, hB.image_left_isOpen, hx₀, hσ_mem, ?_⟩
  rw [continuousOn_iff_continuous_domRestrict]
  let φ : W → B := fun y ↦ ⟨σ y.val, (hσ_mem y.val y.property).1⟩
  have hφ_cont : Continuous φ := by
    rw [emb.isInducing.continuous_iff]
    have hcomp : (B.domRestrict Quiver.Total.left ∘ φ) = Subtype.val :=
      funext fun y ↦ (hσ_mem y.val y.property).2
    rw [hcomp]; exact continuous_subtypeVal
  exact (continuous_norm_sq_apply f).comp (continuous_subtypeVal.comp hφ_cont)

/-- Continuity of `x ↦ ∑_{γ ∈ G_x} ‖g(γ)‖²` for compactly supported `g ∈ C_c(Σ; G)`
(Renault 1980, Lemma I.2.7). -/
theorem continuous_sourceTwoSum_compact (g : CompactlySupportedSection E) :
    Continuous (sourceTwoSum E g.toVanishingAtInfinitySection) := by
  classical
  rw [continuous_iff_continuousAt]
  intro x₀
  have ht2G : T2Space G := t2Space_obj (G := G)
  let K := sectionSupport E g.toFun
  have hK : IsCompact K := g.hasCompactSupport_toFun
  have hfin : (K ∩ sourceFiber G x₀).Finite :=
    (hK.inter_right (isClosed_singleton.preimage continuous_source)).finite
      ((isDiscrete_sourceFiber x₀).mono Set.inter_subset_right)
  let S₀ : Finset (Quiver.Total G) := hfin.toFinset
  obtain ⟨V, hV⟩ := exists_pairwiseDisjoint_openBisections S₀
  have hbis : ∀ (γ : Quiver.Total G) (hγ : γ ∈ S₀),
      ∃ (W : Set G) (σ : G → Quiver.Total G),
        IsOpen W ∧ x₀ ∈ W ∧ (∀ x ∈ W, σ x ∈ V γ ∧ (σ x).left = x) ∧
        ContinuousOn (fun x ↦ ‖g (σ x)‖ ^ 2) W := fun γ hγ ↦
    continuousAt_section_norm_sq_bisection g.toVanishingAtInfinitySection
      (hV γ hγ).1 x₀ ⟨γ, (hV γ hγ).2.1, (hfin.mem_toFinset.mp hγ).2⟩
  choose W_γ σ_γ hWo hx₀W hσ_mem hcont_γ using hbis
  let U_S := ⋃ (γ : Quiver.Total G) (hγ : γ ∈ S₀), V γ
  have hK_rem : IsCompact (K \ U_S) := hK.diff (isOpen_biUnion fun γ hγ ↦ (hV γ hγ).1.isOpen)
  have hsK_closed : IsClosed (Quiver.Total.left '' (K \ U_S)) :=
    (hK_rem.image continuous_source).isClosed
  have hx₀_not_sK : x₀ ∉ Quiver.Total.left '' (K \ U_S) := fun ⟨γ, ⟨hγK, hγnot⟩, hγx⟩ ↦
    let hγS₀ : γ ∈ S₀ := hfin.mem_toFinset.mpr ⟨hγK, hγx⟩
    hγnot (Set.mem_biUnion hγS₀ (hV γ hγS₀).2.1)
  let W := (Quiver.Total.left '' (K \ U_S))ᶜ ∩ ⋂ (γ : Quiver.Total G) (hγ : γ ∈ S₀), W_γ γ hγ
  have hW_open : IsOpen W :=
    hsK_closed.isOpen_compl.inter (isOpen_biInter_finset_dep S₀ fun γ hγ ↦ hWo γ hγ)
  have hx₀W_all : x₀ ∈ W := ⟨hx₀_not_sK, Set.mem_iInter₂.mpr fun γ hγ ↦ hx₀W γ hγ⟩
  have heq_W : ∀ x ∈ W, sourceTwoSum E g.toVanishingAtInfinitySection x =
      ∑ γ ∈ S₀.attach, ‖g (σ_γ γ.val γ.property x)‖ ^ 2 := by
    intro x hx
    have hx_Wγ : ∀ (γ : Quiver.Total G) (hγ : γ ∈ S₀), x ∈ W_γ γ hγ :=
      fun γ hγ ↦ Set.mem_iInter₂.mp hx.2 γ hγ
    let emb : S₀ ↪ SourceFiber G x :=
      ⟨fun γ ↦ ⟨σ_γ γ.val γ.property x, (hσ_mem γ.val γ.property x
          (hx_Wγ γ.val γ.property)).2⟩, fun γ₁ γ₂ h ↦ by
        apply Subtype.ext; by_contra hne
        have hval : σ_γ γ₁.val γ₁.property x = σ_γ γ₂.val γ₂.property x := congrArg Subtype.val h
        have hmem1 : σ_γ γ₁.val γ₁.property x ∈ V γ₁.val :=
            (hσ_mem γ₁.val γ₁.property x (hx_Wγ γ₁.val γ₁.property)).1
        rw [hval] at hmem1
        exact Set.disjoint_left.mp ((hV γ₁.val γ₁.property).2.2 γ₂.val γ₂.property
            (Ne.symm hne)) hmem1
          (hσ_mem γ₂.val γ₂.property x (hx_Wγ γ₂.val γ₂.property)).1⟩
    have hs0 : ∀ η : SourceFiber G x, η ∉ S₀.attach.map emb → ‖g η.val‖ ^ 2 = 0 := fun η hη ↦ by
      have hg0 : g η.val = 0 := by
        by_contra hne
        have hηU : η.val ∈ U_S := by
          by_contra hnot; exact hx.1 ⟨η.val, ⟨subset_closure hne, hnot⟩, η.property⟩
        rcases Set.mem_iUnion₂.mp hηU with ⟨γ, hγS₀, hηV⟩
        refine hη (Finset.mem_map.mpr ⟨⟨γ, hγS₀⟩, Finset.mem_attach _ _, Subtype.ext ?_⟩)
        exact (hV γ hγS₀).1.injOn_left (hσ_mem γ hγS₀ x (hx_Wγ γ hγS₀)).1 hηV
          ((hσ_mem γ hγS₀ x (hx_Wγ γ hγS₀)).2.trans η.property.symm)
      simp [hg0]
    change (∑' η : SourceFiber G x, ‖g η.val‖ ^ 2) = _
    rw [tsum_eq_sum hs0, Finset.sum_map]; rfl
  have hcont_sum : ContinuousOn (fun x ↦ ∑ γ ∈ S₀.attach, ‖g (σ_γ γ.val γ.property x)‖ ^ 2) W := by
    have hterm : ∀ a : S₀, ContinuousOn (fun x ↦ ‖g (σ_γ a.val a.property x)‖ ^ 2) W := fun a ↦
      (hcont_γ a.val a.property).mono (Set.inter_subset_right.trans
          (Set.iInter₂_subset a.val a.property))
    induction S₀.attach using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert a s' ha ih => exact ((hterm a).add ih).congr fun _ _ ↦ Finset.sum_insert ha
  have heq_nhds : ∀ᶠ x in 𝓝 x₀,
      sourceTwoSum E g.toVanishingAtInfinitySection x =
        ∑ γ ∈ S₀.attach, ‖g (σ_γ γ.val γ.property x)‖ ^ 2 := by
    filter_upwards [hW_open.mem_nhds hx₀W_all] with x hx; rw [heq_W x hx]
  rw [ContinuousAt, Filter.tendsto_congr' heq_nhds, heq_W x₀ hx₀W_all]
  exact hcont_sum.continuousAt (hW_open.mem_nhds hx₀W_all)

/-- Continuity of `x ↦ ∑_{γ ∈ G^x} ‖g(γ)‖²` for compactly supported `g ∈ C_c(Σ; G)`. -/
theorem continuous_rangeTwoSum_compact (g : CompactlySupportedSection E) :
    Continuous (rangeTwoSum E g.toVanishingAtInfinitySection) := by
  have heq : rangeTwoSum E g.toVanishingAtInfinitySection =
      sourceTwoSum E (star g).toVanishingAtInfinitySection := by
    ext x
    rw [rangeTwoSum, sourceTwoSum]
    refine ((sourceFiberEquivRangeFiber x).tsum_eq
      (fun α : RangeFiber G x ↦ ‖g α.val‖ ^ 2)).symm.trans (tsum_congr fun η ↦ ?_)
    have hcast : ∀ {γ₁ γ₂ : Quiver.Total G} (h : γ₁ = γ₂) (v : LineFiber E γ₁),
        ‖LineFiber.fiberCast h v‖ = ‖v‖ := fun h _ ↦ by subst h; rfl
    change ‖g (ginv η.val)‖ ^ 2 = ‖(star g) η.val‖ ^ 2
    simp [CompactlySupportedSection.star_apply, hcast, LineFiber.norm_fiberStar]
  rw [heq]
  exact continuous_sourceTwoSum_compact (star g)

/-- Continuity of `fiberTwoNorm E g` on `G^{(0)}` for compactly supported `g ∈ C_c(Σ; G)`. -/
theorem continuous_fiberTwoNorm_compact (g : CompactlySupportedSection E) :
    Continuous (fiberTwoNorm E g.toVanishingAtInfinitySection) :=
  ((continuous_sourceTwoSum_compact g).max (continuous_rangeTwoSum_compact g)).sqrt

end FiberTwoNormCompactContinuity

end CStarAlgebra.EtaleGroupoid
