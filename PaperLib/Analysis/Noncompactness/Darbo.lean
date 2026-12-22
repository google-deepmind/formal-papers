module

public import PaperLib.Analysis.Noncompactness.Basic

import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

/-!
# Darbo's Fixed-Point Theorem and Iterated Closed Convex Hulls

This module develops the Hausdorff nested intersection theorem, Darbo's iterated closed-convex-hull
and operator-image sequences, Darbo's fixed-point theorem, and its multi-step iterate generalization
under standard Lean axioms:

* **Hausdorff nested intersection theorem**: in a complete pseudometric space, any decreasing
  sequence of nonempty closed sets with `F 0` bounded and `χ(F n) → 0` has nonempty compact
  intersection (`Metric.isCompact_and_nonempty_iInter_of_tendsto_hausdorffNoncompactness_zero`).
* **Darbo iterated hull and image sequences**: the closed-convex-hull sequence
  `Metric.darboIteratedSet` (`C₀ = C`, `C_{n+1} = closure (convexHull ℝ (f '' C_n))`) and the
  operator-first sequence `Metric.darboImageIteratedSet` (`A₀ = C`, `A₁ = f '' C`,
  `A_{n+2} = f '' closure (convexHull ℝ A_{n+1})`), together with monotonicity, invariance,
  semigroup addition `C_{m+k} = (C_m)_k`, and Hausdorff measure-of-noncompactness preservation.
* **Generalized, classical, and multi-step Darbo fixed-point theorems**: fixed-point existence on
  bounded closed convex subsets of real Banach spaces from `χ(C_n) → 0`
  (`Metric.exists_fixedPoint_of_tendsto_hausdorffNoncompactness_darboIteratedSet`), Darbo's
  `k`-set-contraction theorem for `0 ≤ k < 1` (`Metric.exists_fixedPoint_darbo`), and the
  multi-step contraction criterion on `C_{n₀}` or `A_{n₀}` for `n₀ ≥ 1` and `0 ≤ p < 1`
  (`Metric.exists_fixedPoint_of_iterate_hausdorffNoncompactness_le`,
  `Metric.exists_fixedPoint_of_darboImageIteratedSet_hausdorffNoncompactness_le`).
* **Infinite-dimensional separation and sharpness witnesses on `C₀(ℕ, ℝ)`**: `(1 / 2) • id` on the
  closed unit ball satisfies Darbo's theorem while failing relative compactness, whereas Kakutani's
  `1`-Lipschitz shift `Metric.kakutaniShift` shows `k < 1` cannot be relaxed to `k ≤ 1`.

## Main declarations

* `Metric.isCompact_iInter_of_tendsto_hausdorffNoncompactness_zero`,
  `Metric.nonempty_iInter_of_tendsto_hausdorffNoncompactness_zero`,
  `Metric.isCompact_and_nonempty_iInter_of_tendsto_hausdorffNoncompactness_zero`.
* `Metric.darboIteratedSet`, `Metric.darboIteratedSet_add`, `Metric.darboIteratedSet_antitone`,
  `Metric.hausdorffNoncompactness_darboIteratedSet_succ`,
  `Metric.darboImageIteratedSet`, `Metric.darboImageIteratedSet_succ_eq_image`,
  `Metric.hausdorffNoncompactness_darboImageIteratedSet_succ`.
* `Metric.exists_fixedPoint_of_tendsto_hausdorffNoncompactness_darboIteratedSet`,
  `Metric.hausdorffNoncompactness_darboIteratedSet_le_pow`,
  `Metric.exists_fixedPoint_darbo`,
  `Metric.exists_fixedPoint_of_iterate_hausdorffNoncompactness_le`,
  `Metric.exists_fixedPoint_of_darboImageIteratedSet_hausdorffNoncompactness_le`.
* `Metric.hausdorffNoncompactness_half_smul_closedBall_c0`,
  `Metric.not_isCompact_closure_half_smul_closedBall_c0`,
  `Metric.kakutaniShift`, `Metric.lipschitzWith_one_kakutaniShift`,
  `Metric.mapsTo_kakutaniShift_closedBall`, `Metric.not_isFixedPt_kakutaniShift`,
  `Metric.not_exists_fixedPoint_kakutaniShift_closedBall`.

## References

* G. Darbo, *Punti uniti in trasformazioni a codominio non compatto*, Rend. Sem. Mat. Univ. Padova
  24 (1955), 84–92.
* J. Banaś and K. Goebel, *Measures of Noncompactness in Banach Spaces*, Lecture Notes in Pure and
  Applied Mathematics 60, Marcel Dekker, 1980.
* S. Kakutani, *Topological properties of extreme points of convex sets*, Duke Math. J. 9 (1943),
  21–27.
* Anjali Jaiswal, D. Bahuguna, *Study of fractional evolution equations involving Hilfer
  fractional derivative of order $1<\gamma<2$ and type $0 \leq \delta \leq 1$*, arXiv:1907.11470
  (2019) (source licensed under CC BY 4.0).
-/

public section

namespace Metric

open Bornology Filter Function Set Topology
open scoped NNReal Pointwise ZeroAtInfty

section HausdorffNestedIntersection

variable {X : Type*} [PseudoMetricSpace X] [CompleteSpace X]

/-- In a complete pseudometric space, the intersection of a sequence of bounded closed sets whose
Hausdorff measures of noncompactness tend to `0` is compact. -/
theorem isCompact_iInter_of_tendsto_hausdorffNoncompactness_zero {F : ℕ → Set X}
    (hF_closed : ∀ n, IsClosed (F n)) (hF_bdd : ∀ n, IsBounded (F n))
    (htendsto : Tendsto (fun n ↦ hausdorffNoncompactness (F n)) atTop (𝓝 0)) :
    IsCompact (⋂ n, F n) := by
  rw [isCompact_iff_totallyBounded_isComplete]
  refine ⟨totallyBounded_iff_hasFiniteEpsNet.mpr fun ε hε ↦ ?_,
    (isClosed_iInter hF_closed).isComplete⟩
  obtain ⟨N, hN⟩ := ((tendsto_order.mp htendsto).2 ε hε).exists
  exact (hasFiniteEpsNet_of_hausdorffNoncompactness_lt (hF_bdd N) hN).mono_set (iInter_subset F N)

/-- In a complete pseudometric space, the intersection of an antitone sequence of nonempty closed
sets with `F 0` bounded and `hausdorffNoncompactness (F n) → 0` is nonempty. -/
theorem nonempty_iInter_of_tendsto_hausdorffNoncompactness_zero {F : ℕ → Set X}
    (hF_anti : Antitone F) (hF_closed : ∀ n, IsClosed (F n)) (hF_ne : ∀ n, (F n).Nonempty)
    (hF0_bdd : IsBounded (F 0))
    (htendsto : Tendsto (fun n ↦ hausdorffNoncompactness (F n)) atTop (𝓝 0)) :
    (⋂ n, F n).Nonempty := by
  have hF_bdd : ∀ n, IsBounded (F n) := fun n ↦ hF0_bdd.subset (hF_anti (Nat.zero_le n))
  choose x hx using hF_ne
  have hrange_bdd : IsBounded (range x) := by
    refine hF0_bdd.subset ?_
    rintro _ ⟨n, rfl⟩
    exact hF_anti (Nat.zero_le n) (hx n)
  have hrange_le : ∀ m, hausdorffNoncompactness (range x) ≤ hausdorffNoncompactness (F m) := by
    intro m
    let S₁ : Set X := x '' {n : ℕ | n < m}
    let S₂ : Set X := x '' {n : ℕ | m ≤ n}
    have hS₁_fin : S₁.Finite := (Set.finite_lt_nat m).image x
    have hS₂_sub : S₂ ⊆ F m := by
      rintro _ ⟨n, hmn, rfl⟩
      exact hF_anti hmn (hx n)
    have hS₁_bdd : IsBounded S₁ := hS₁_fin.isBounded
    have hS₂_bdd : IsBounded S₂ := (hF_bdd m).subset hS₂_sub
    have hunion : range x = S₁ ∪ S₂ := by
      ext y
      simp only [S₁, S₂, mem_range, mem_union, mem_image, mem_ofPred_eq]
      constructor
      · rintro ⟨n, rfl⟩
        rcases lt_or_ge n m with hlt | hge
        · exact Or.inl ⟨n, hlt, rfl⟩
        · exact Or.inr ⟨n, hge, rfl⟩
      · rintro (⟨n, -, rfl⟩ | ⟨n, -, rfl⟩) <;> exact ⟨n, rfl⟩
    rw [hunion, hausdorffNoncompactness_union hS₁_bdd hS₂_bdd,
      hausdorffNoncompactness_eq_zero_of_totallyBounded hS₁_fin.totallyBounded,
      max_eq_right (hausdorffNoncompactness_nonneg S₂)]
    exact hausdorffNoncompactness_mono hS₂_sub (hF_bdd m)
  have hrange_zero : hausdorffNoncompactness (range x) = 0 :=
    le_antisymm (ge_of_tendsto' htendsto hrange_le) (hausdorffNoncompactness_nonneg (range x))
  have hK : IsCompact (closure (range x)) :=
    (hausdorffNoncompactness_eq_zero_iff_isCompact_closure hrange_bdd).mp hrange_zero
  obtain ⟨y, -, φ, hφ, hlim⟩ := hK.tendsto_subseq fun n ↦ subset_closure (mem_range_self n)
  refine ⟨y, mem_iInter.mpr fun m ↦ (hF_closed m).mem_of_tendsto hlim ?_⟩
  filter_upwards [eventually_ge_atTop m] with k hk
  exact hF_anti (hk.trans (hφ.id_le k)) (hx (φ k))

/-- **Hausdorff nested intersection theorem**: in a complete pseudometric space, any antitone
sequence of nonempty closed sets with `F 0` bounded and `hausdorffNoncompactness (F n) → 0` has
compact nonempty intersection. -/
theorem isCompact_and_nonempty_iInter_of_tendsto_hausdorffNoncompactness_zero {F : ℕ → Set X}
    (hF_anti : Antitone F) (hF_closed : ∀ n, IsClosed (F n)) (hF_ne : ∀ n, (F n).Nonempty)
    (hF0_bdd : IsBounded (F 0))
    (htendsto : Tendsto (fun n ↦ hausdorffNoncompactness (F n)) atTop (𝓝 0)) :
    IsCompact (⋂ n, F n) ∧ (⋂ n, F n).Nonempty :=
  ⟨isCompact_iInter_of_tendsto_hausdorffNoncompactness_zero hF_closed
      (fun n ↦ hF0_bdd.subset (hF_anti (Nat.zero_le n))) htendsto,
    nonempty_iInter_of_tendsto_hausdorffNoncompactness_zero hF_anti hF_closed hF_ne hF0_bdd
      htendsto⟩

end HausdorffNestedIntersection

section DarboIteratedSet

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Darbo's iterated closed-convex-hull sequence starting from `C : Set E` under `f : E → E`,
defined recursively by `C₀ = C` and `C_{n+1} = closure (convexHull ℝ (f '' C_n))`. -/
@[expose]
def darboIteratedSet (C : Set E) (f : E → E) : ℕ → Set E
  | 0 => C
  | n + 1 => closure (convexHull ℝ (f '' darboIteratedSet C f n))

lemma darboIteratedSet_def (C : Set E) (f : E → E) (n : ℕ) :
    darboIteratedSet C f n =
      Nat.rec C (fun _ s ↦ closure (convexHull ℝ (f '' s))) n := by
  induction n with
  | zero => rfl
  | succ _ ih => simp [darboIteratedSet, ← ih]

@[simp, grind =]
lemma darboIteratedSet_zero (C : Set E) (f : E → E) :
    darboIteratedSet C f 0 = C :=
  rfl

@[simp, grind =]
lemma darboIteratedSet_succ (C : Set E) (f : E → E) (n : ℕ) :
    darboIteratedSet C f (n + 1) = closure (convexHull ℝ (f '' darboIteratedSet C f n)) :=
  rfl

/-- Semigroup law for `Metric.darboIteratedSet`: iterating `m + k` steps from `C` agrees with
iterating `k` steps from the `m`-th iterate. -/
theorem darboIteratedSet_add (C : Set E) (f : E → E) (m k : ℕ) :
    darboIteratedSet C f (m + k) = darboIteratedSet (darboIteratedSet C f m) f k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Nat.add_succ, darboIteratedSet_succ, ih]

/-- Setwise monotonicity of `Metric.darboIteratedSet` in the initial set. -/
theorem darboIteratedSet_mono_set {A B : Set E} (hAB : A ⊆ B) (f : E → E) (n : ℕ) :
    darboIteratedSet A f n ⊆ darboIteratedSet B f n := by
  induction n with
  | zero => exact hAB
  | succ n ih => exact closure_mono (convexHull_mono (image_mono ih))

/-- Every member of `Metric.darboIteratedSet C f` is closed whenever `C` is closed. -/
theorem isClosed_darboIteratedSet {C : Set E} (hC : IsClosed C) (f : E → E) (n : ℕ) :
    IsClosed (darboIteratedSet C f n) := by
  cases n with
  | zero => exact hC
  | succ _ => exact isClosed_closure

/-- Every member of `Metric.darboIteratedSet C f` is convex whenever `C` is convex. -/
theorem convex_darboIteratedSet {C : Set E} (hC : Convex ℝ C) (f : E → E) (n : ℕ) :
    Convex ℝ (darboIteratedSet C f n) := by
  cases n with
  | zero => exact hC
  | succ n => exact (convex_convexHull ℝ (f '' darboIteratedSet C f n)).closure

/-- Every member of `Metric.darboIteratedSet C f` is nonempty whenever `C` is nonempty. -/
theorem nonempty_darboIteratedSet {C : Set E} (hC : C.Nonempty) (f : E → E) (n : ℕ) :
    (darboIteratedSet C f n).Nonempty := by
  induction n with
  | zero => exact hC
  | succ _ ih => exact ((ih.image f).convexHull).closure

/-- When `C` is closed, convex, and `f`-invariant, `Metric.darboIteratedSet C f` is antitone. -/
theorem darboIteratedSet_antitone {C : Set E} {f : E → E} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hf_maps : MapsTo f C C) :
    Antitone (darboIteratedSet C f) := by
  have h1 : darboIteratedSet C f 1 ⊆ C :=
    closure_minimal (convexHull_min (image_subset_iff.mpr hf_maps) hC_conv) hC_closed
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [Nat.add_comm n 1, darboIteratedSet_add]
  exact darboIteratedSet_mono_set h1 f n

/-- Every Darbo iterate of a closed convex `f`-invariant set `C` is contained in `C`. -/
theorem darboIteratedSet_subset {C : Set E} {f : E → E} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hf_maps : MapsTo f C C) (n : ℕ) :
    darboIteratedSet C f n ⊆ C :=
  darboIteratedSet_antitone hC_closed hC_conv hf_maps (Nat.zero_le n)

/-- Every Darbo iterate of a bounded closed convex `f`-invariant set `C` is bounded. -/
theorem isBounded_darboIteratedSet {C : Set E} {f : E → E} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hC_bdd : IsBounded C) (hf_maps : MapsTo f C C) (n : ℕ) :
    IsBounded (darboIteratedSet C f n) :=
  hC_bdd.subset (darboIteratedSet_subset hC_closed hC_conv hf_maps n)

/-- `f` maps each Darbo iterate into the next Darbo iterate. -/
theorem mapsTo_darboIteratedSet_succ (C : Set E) (f : E → E) (n : ℕ) :
    MapsTo f (darboIteratedSet C f n) (darboIteratedSet C f (n + 1)) := fun _ hx ↦
  subset_closure (subset_convexHull ℝ _ (mem_image_of_mem f hx))

/-- When `C` is closed, convex, and `f`-invariant, every Darbo iterate is `f`-invariant. -/
theorem mapsTo_darboIteratedSet {C : Set E} {f : E → E} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hf_maps : MapsTo f C C) (n : ℕ) :
    MapsTo f (darboIteratedSet C f n) (darboIteratedSet C f n) :=
  (mapsTo_darboIteratedSet_succ C f n).mono_right
    (darboIteratedSet_antitone hC_closed hC_conv hf_maps (Nat.le_succ n))

/-- Closure and convex-hull invariance give `χ(C_{n+1}) = χ(f '' C_n)` whenever `f '' C_n` is
bounded. -/
theorem hausdorffNoncompactness_darboIteratedSet_succ_of_isBounded {C : Set E} {f : E → E}
    {n : ℕ} (hbdd : IsBounded (f '' darboIteratedSet C f n)) :
    hausdorffNoncompactness (darboIteratedSet C f (n + 1)) =
      hausdorffNoncompactness (f '' darboIteratedSet C f n) := by
  rw [darboIteratedSet_succ, hausdorffNoncompactness_closure (isBounded_convexHull.mpr hbdd),
    hausdorffNoncompactness_convexHull hbdd]

/-- On a bounded closed convex `f`-invariant set `C`, the `(n + 1)`-st Darbo iterate has the same
Hausdorff measure of noncompactness as `f '' C_n`. -/
theorem hausdorffNoncompactness_darboIteratedSet_succ {C : Set E} {f : E → E}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hC_bdd : IsBounded C)
    (hf_maps : MapsTo f C C) (n : ℕ) :
    hausdorffNoncompactness (darboIteratedSet C f (n + 1)) =
      hausdorffNoncompactness (f '' darboIteratedSet C f n) := by
  refine hausdorffNoncompactness_darboIteratedSet_succ_of_isBounded (hC_bdd.subset ?_)
  exact (image_mono (darboIteratedSet_subset hC_closed hC_conv hf_maps n)).trans
    (image_subset_iff.mpr hf_maps)

/-- Under a set-contraction bound `χ(f '' B) ≤ k * χ(B)` on subsets `B ⊆ C` with `0 ≤ k`, the Darbo
iterates satisfy `χ(C_n) ≤ k ^ n * χ(C)`. -/
theorem hausdorffNoncompactness_darboIteratedSet_le_pow {C : Set E} {f : E → E} {k : ℝ}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hC_bdd : IsBounded C)
    (hf_maps : MapsTo f C C) (hk_nonneg : 0 ≤ k)
    (hf_darbo : ∀ B ⊆ C, hausdorffNoncompactness (f '' B) ≤ k * hausdorffNoncompactness B)
    (n : ℕ) :
    hausdorffNoncompactness (darboIteratedSet C f n) ≤ k ^ n * hausdorffNoncompactness C := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        hausdorffNoncompactness (darboIteratedSet C f (n + 1)) =
            hausdorffNoncompactness (f '' darboIteratedSet C f n) :=
          hausdorffNoncompactness_darboIteratedSet_succ hC_closed hC_conv hC_bdd hf_maps n
        _ ≤ k * hausdorffNoncompactness (darboIteratedSet C f n) :=
          hf_darbo _ (darboIteratedSet_subset hC_closed hC_conv hf_maps n)
        _ ≤ k * (k ^ n * hausdorffNoncompactness C) := mul_le_mul_of_nonneg_left ih hk_nonneg
        _ = k ^ (n + 1) * hausdorffNoncompactness C := by ring

/-- The operator-first Darbo image sequence `f^{(n)}(C)` defined by `f^{(0)}(C) = C`,
`f^{(1)}(C) = f '' C`, and `f^{(n+2)}(C) = f '' closure (convexHull ℝ (f^{(n+1)}(C)))`. -/
@[expose]
def darboImageIteratedSet (C : Set E) (f : E → E) : ℕ → Set E
  | 0 => C
  | 1 => f '' C
  | n + 2 => f '' closure (convexHull ℝ (darboImageIteratedSet C f (n + 1)))

lemma darboImageIteratedSet_def (C : Set E) (f : E → E) :
    ∀ n, darboImageIteratedSet C f n =
      match n with
      | 0 => C
      | k + 1 => f '' darboIteratedSet C f k
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
      simp only [darboImageIteratedSet, darboIteratedSet_succ]
      rw [darboImageIteratedSet_def C f (n + 1)]

@[simp, grind =]
lemma darboImageIteratedSet_zero (C : Set E) (f : E → E) :
    darboImageIteratedSet C f 0 = C :=
  rfl

@[simp, grind =]
lemma darboImageIteratedSet_one (C : Set E) (f : E → E) :
    darboImageIteratedSet C f 1 = f '' C :=
  rfl

@[simp, grind =]
lemma darboImageIteratedSet_add_two (C : Set E) (f : E → E) (n : ℕ) :
    darboImageIteratedSet C f (n + 2) =
      f '' closure (convexHull ℝ (darboImageIteratedSet C f (n + 1))) :=
  rfl

/-- For every `n`, the `(n + 1)`-st operator-first iterate equals `f '' darboIteratedSet C f n`. -/
theorem darboImageIteratedSet_succ_eq_image (C : Set E) (f : E → E) (n : ℕ) :
    darboImageIteratedSet C f (n + 1) = f '' darboIteratedSet C f n :=
  darboImageIteratedSet_def C f (n + 1)

/-- Taking the closed convex hull of the `(n + 1)`-st operator-first iterate recovers the
`(n + 1)`-st Darbo hull iterate. -/
theorem closure_convexHull_darboImageIteratedSet_succ (C : Set E) (f : E → E) (n : ℕ) :
    closure (convexHull ℝ (darboImageIteratedSet C f (n + 1))) = darboIteratedSet C f (n + 1) := by
  rw [darboImageIteratedSet_succ_eq_image, darboIteratedSet_succ]

/-- For every subset `B ⊆ C` of a bounded closed convex `f`-invariant set `C`, the positive
iterates of `darboImageIteratedSet B f` and `darboIteratedSet B f` have identical Hausdorff
measure of noncompactness. -/
theorem hausdorffNoncompactness_darboImageIteratedSet_succ {C B : Set E} {f : E → E}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hC_bdd : IsBounded C)
    (hf_maps : MapsTo f C C) (hBC : B ⊆ C) (n : ℕ) :
    hausdorffNoncompactness (darboImageIteratedSet B f (n + 1)) =
      hausdorffNoncompactness (darboIteratedSet B f (n + 1)) := by
  have hsub : f '' darboIteratedSet B f n ⊆ C :=
    (image_mono ((darboIteratedSet_mono_set hBC f n).trans
      (darboIteratedSet_subset hC_closed hC_conv hf_maps n))).trans (image_subset_iff.mpr hf_maps)
  rw [darboImageIteratedSet_succ_eq_image,
    hausdorffNoncompactness_darboIteratedSet_succ_of_isBounded (hC_bdd.subset hsub)]

end DarboIteratedSet

section FixedPointTheorems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Generalized Darbo fixed-point theorem**: if `C` is a nonempty bounded closed convex subset of
a real Banach space, `f : E → E` is continuous on `C` with `MapsTo f C C`, and the Hausdorff
measures of noncompactness of `darboIteratedSet C f n` tend to `0`, then `f` has a fixed point in
`C`. -/
theorem exists_fixedPoint_of_tendsto_hausdorffNoncompactness_darboIteratedSet {C : Set E}
    {f : E → E} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hC_ne : C.Nonempty)
    (hC_bdd : IsBounded C) (hf_cont : ContinuousOn f C) (hf_maps : MapsTo f C C)
    (htendsto :
      Tendsto (fun n ↦ hausdorffNoncompactness (darboIteratedSet C f n)) atTop (𝓝 0)) :
    ∃ x ∈ C, IsFixedPt f x := by
  let K : Set E := ⋂ n, darboIteratedSet C f n
  obtain ⟨hK_comp, hK_ne⟩ :=
    isCompact_and_nonempty_iInter_of_tendsto_hausdorffNoncompactness_zero
      (darboIteratedSet_antitone hC_closed hC_conv hf_maps)
      (isClosed_darboIteratedSet hC_closed f)
      (nonempty_darboIteratedSet hC_ne f) hC_bdd htendsto
  have hK_sub : K ⊆ C := iInter_subset (darboIteratedSet C f) 0
  have hK_conv : Convex ℝ K := convex_iInter (convex_darboIteratedSet hC_conv f)
  have hfK_maps : MapsTo f K K := fun x hx ↦
    mem_iInter.mpr fun n ↦
      mapsTo_darboIteratedSet hC_closed hC_conv hf_maps n (mem_iInter.mp hx n)
  have hK_img_comp : IsCompact (closure (f '' K)) :=
    hK_comp.of_isClosed_subset isClosed_closure
      (closure_minimal (image_subset_iff.mpr hfK_maps) hK_comp.isClosed)
  obtain ⟨x, hxK, hfx⟩ :=
    TauCeti.schauderFixedPoint_closedConvex_continuousOn hK_comp.isClosed hK_conv hK_ne
      (hf_cont.mono hK_sub) hfK_maps hK_img_comp
  exact ⟨x, hK_sub hxK, hfx⟩

/-- **Darbo's fixed-point theorem**: every continuous `k`-set-contractive self-map (`0 ≤ k < 1`
with respect to `Metric.hausdorffNoncompactness`) of a nonempty bounded closed convex subset of a
real Banach space has a fixed point. -/
theorem exists_fixedPoint_darbo {C : Set E} {f : E → E} {k : ℝ} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hC_ne : C.Nonempty) (hC_bdd : IsBounded C)
    (hf_cont : ContinuousOn f C) (hf_maps : MapsTo f C C) (hk_nonneg : 0 ≤ k) (hk_lt : k < 1)
    (hf_darbo : ∀ B ⊆ C, hausdorffNoncompactness (f '' B) ≤ k * hausdorffNoncompactness B) :
    ∃ x ∈ C, IsFixedPt f x := by
  refine exists_fixedPoint_of_tendsto_hausdorffNoncompactness_darboIteratedSet
    hC_closed hC_conv hC_ne hC_bdd hf_cont hf_maps ?_
  have hpow : Tendsto (fun n : ℕ ↦ k ^ n * hausdorffNoncompactness C) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hk_nonneg hk_lt).mul_const
        (hausdorffNoncompactness C)
  exact squeeze_zero (fun n ↦ hausdorffNoncompactness_nonneg _)
    (hausdorffNoncompactness_darboIteratedSet_le_pow hC_closed hC_conv hC_bdd hf_maps hk_nonneg
      hf_darbo)
    hpow

/-- **Multi-step Darbo fixed-point theorem**: if for some `n₀ ≥ 1` and `0 ≤ p < 1`, every nonempty
closed convex subset `B ⊆ C` satisfies `χ(darboIteratedSet B f n₀) ≤ p * χ(B)`, then `f` has a
fixed point in `C`. -/
theorem exists_fixedPoint_of_iterate_hausdorffNoncompactness_le {C : Set E} {f : E → E}
    {n₀ : ℕ} {p : ℝ} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hC_ne : C.Nonempty)
    (hC_bdd : IsBounded C) (hf_cont : ContinuousOn f C) (hf_maps : MapsTo f C C)
    (hn₀ : 1 ≤ n₀) (hp_nonneg : 0 ≤ p) (hp_lt : p < 1)
    (hf_iter : ∀ B ⊆ C, IsClosed B → Convex ℝ B → B.Nonempty →
      hausdorffNoncompactness (darboIteratedSet B f n₀) ≤ p * hausdorffNoncompactness B) :
    ∃ x ∈ C, IsFixedPt f x := by
  have hn₀_pos : 0 < n₀ := hn₀
  have hstep : ∀ q : ℕ,
      hausdorffNoncompactness (darboIteratedSet C f (q * n₀)) ≤
        p ^ q * hausdorffNoncompactness C := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
        have hadd : (q + 1) * n₀ = q * n₀ + n₀ := Nat.succ_mul q n₀
        rw [hadd, darboIteratedSet_add]
        calc
          hausdorffNoncompactness (darboIteratedSet (darboIteratedSet C f (q * n₀)) f n₀) ≤
              p * hausdorffNoncompactness (darboIteratedSet C f (q * n₀)) :=
            hf_iter _ (darboIteratedSet_subset hC_closed hC_conv hf_maps _)
              (isClosed_darboIteratedSet hC_closed f _)
              (convex_darboIteratedSet hC_conv f _)
              (nonempty_darboIteratedSet hC_ne f _)
          _ ≤ p * (p ^ q * hausdorffNoncompactness C) := mul_le_mul_of_nonneg_left ih hp_nonneg
          _ = p ^ (q + 1) * hausdorffNoncompactness C := by ring
  have hbound : ∀ n : ℕ,
      hausdorffNoncompactness (darboIteratedSet C f n) ≤
        p ^ (n / n₀) * hausdorffNoncompactness C := by
    intro n
    have hsub : darboIteratedSet C f n ⊆ darboIteratedSet C f (n / n₀ * n₀) :=
      darboIteratedSet_antitone hC_closed hC_conv hf_maps (Nat.div_mul_le_self n n₀)
    exact (hausdorffNoncompactness_mono hsub
      (isBounded_darboIteratedSet hC_closed hC_conv hC_bdd hf_maps _)).trans (hstep (n / n₀))
  have hdiv : Tendsto (fun n : ℕ ↦ n / n₀) atTop atTop :=
    tendsto_atTop_atTop.mpr fun q ↦
      ⟨q * n₀, fun n hn ↦ (Nat.le_div_iff_mul_le hn₀_pos).mpr hn⟩
  have hpow : Tendsto (fun n : ℕ ↦ p ^ (n / n₀) * hausdorffNoncompactness C) atTop (𝓝 0) := by
    simpa only [zero_mul, Function.comp_apply] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hp_nonneg hp_lt).comp hdiv).mul_const
        (hausdorffNoncompactness C)
  exact exists_fixedPoint_of_tendsto_hausdorffNoncompactness_darboIteratedSet
    hC_closed hC_conv hC_ne hC_bdd hf_cont hf_maps
    (squeeze_zero (fun _ ↦ hausdorffNoncompactness_nonneg _) hbound hpow)

/-- Operator-first multi-step Darbo fixed-point theorem stated directly in terms of
`Metric.darboImageIteratedSet`. -/
theorem exists_fixedPoint_of_darboImageIteratedSet_hausdorffNoncompactness_le {C : Set E}
    {f : E → E} {n₀ : ℕ} {p : ℝ} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hC_ne : C.Nonempty) (hC_bdd : IsBounded C) (hf_cont : ContinuousOn f C)
    (hf_maps : MapsTo f C C) (hn₀ : 1 ≤ n₀) (hp_nonneg : 0 ≤ p) (hp_lt : p < 1)
    (hf_iter : ∀ B ⊆ C, IsClosed B → Convex ℝ B → B.Nonempty →
      hausdorffNoncompactness (darboImageIteratedSet B f n₀) ≤ p * hausdorffNoncompactness B) :
    ∃ x ∈ C, IsFixedPt f x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn₀)
  refine exists_fixedPoint_of_iterate_hausdorffNoncompactness_le
    hC_closed hC_conv hC_ne hC_bdd hf_cont hf_maps hn₀ hp_nonneg hp_lt
    fun B hBC hB_cl hB_conv hB_ne ↦ ?_
  rw [← hausdorffNoncompactness_darboImageIteratedSet_succ hC_closed hC_conv hC_bdd hf_maps hBC k]
  exact hf_iter B hBC hB_cl hB_conv hB_ne

end FixedPointTheorems

section Witnesses

/-- On the closed unit ball of `C₀(ℕ, ℝ)`, the homothety `x ↦ (1 / 2) • x` scales the Hausdorff
measure of noncompactness of every subset by `1 / 2` and maps the unit ball to a set of Hausdorff
measure of noncompactness `1 / 2`. -/
theorem hausdorffNoncompactness_half_smul_closedBall_c0 :
    (∀ B ⊆ closedBall (0 : C₀(ℕ, ℝ)) 1,
      hausdorffNoncompactness ((fun x : C₀(ℕ, ℝ) ↦ (1 / 2 : ℝ) • x) '' B) =
        (1 / 2) * hausdorffNoncompactness B) ∧
    hausdorffNoncompactness
      ((fun x : C₀(ℕ, ℝ) ↦ (1 / 2 : ℝ) • x) '' closedBall (0 : C₀(ℕ, ℝ)) 1) = 1 / 2 := by
  have hscale : ∀ B ⊆ closedBall (0 : C₀(ℕ, ℝ)) 1,
      hausdorffNoncompactness ((fun x : C₀(ℕ, ℝ) ↦ (1 / 2 : ℝ) • x) '' B) =
        (1 / 2) * hausdorffNoncompactness B := by
    intro B hB
    rw [Set.image_smul, hausdorffNoncompactness_smul (1 / 2 : ℝ) (isBounded_closedBall.subset hB)]
    norm_num
  refine ⟨hscale, ?_⟩
  rw [hscale _ Subset.rfl, hausdorffNoncompactness_closedBall_zeroAtInfty_nat_real, mul_one]

/-- Separation from Schauder's theorem: `x ↦ (1 / 2) • x` satisfies all hypotheses of Darbo's
fixed-point theorem on `closedBall (0 : C₀(ℕ, ℝ)) 1`, yet the closure of its image is not
compact. -/
theorem not_isCompact_closure_half_smul_closedBall_c0 :
    ¬ IsCompact
      (closure ((fun x : C₀(ℕ, ℝ) ↦ (1 / 2 : ℝ) • x) '' closedBall (0 : C₀(ℕ, ℝ)) 1)) := by
  have hbdd : IsBounded ((fun x : C₀(ℕ, ℝ) ↦ (1 / 2 : ℝ) • x) '' closedBall (0 : C₀(ℕ, ℝ)) 1) := by
    rw [Set.image_smul]
    exact isBounded_closedBall.smul₀ (1 / 2 : ℝ)
  rw [← hausdorffNoncompactness_eq_zero_iff_isCompact_closure hbdd,
    hausdorffNoncompactness_half_smul_closedBall_c0.2]
  norm_num

private noncomputable def kakutaniShiftRaw (x : C₀(ℕ, ℝ)) : ℕ → ℝ
  | 0 => 1 - ‖x‖
  | n + 1 => x n

private lemma tendsto_kakutaniShiftRaw_cofinite (x : C₀(ℕ, ℝ)) :
    Tendsto (kakutaniShiftRaw x) cofinite (𝓝 0) := by
  intro s hs
  rw [mem_map, mem_cofinite]
  have hx : {n : ℕ | x n ∉ s}.Finite := mem_cofinite.mp (x.tendsto_cofinite hs)
  refine ((finite_singleton 0).union (hx.image Nat.succ)).subset ?_
  rintro (_ | n) hmem
  · exact Or.inl (mem_singleton 0)
  · exact Or.inr ⟨n, hmem, rfl⟩

/-- Kakutani's `1`-Lipschitz shift `x ↦ (1 - ‖x‖, x 0, x 1, …)` on `C₀(ℕ, ℝ)`. -/
noncomputable def kakutaniShift (x : C₀(ℕ, ℝ)) : C₀(ℕ, ℝ) :=
  ZeroAtInftyContinuousMap.mkOfDiscrete (kakutaniShiftRaw x) (tendsto_kakutaniShiftRaw_cofinite x)

lemma kakutaniShift_def (x : C₀(ℕ, ℝ)) (k : ℕ) :
    kakutaniShift x k = Nat.casesOn k (1 - ‖x‖) x := by
  cases k <;> simp [kakutaniShift, kakutaniShiftRaw]

@[simp, grind =]
lemma kakutaniShift_apply_zero (x : C₀(ℕ, ℝ)) :
    kakutaniShift x 0 = 1 - ‖x‖ := by
  simp [kakutaniShift, kakutaniShiftRaw]

@[simp, grind =]
lemma kakutaniShift_apply_succ (x : C₀(ℕ, ℝ)) (n : ℕ) :
    kakutaniShift x (n + 1) = x n := by
  simp [kakutaniShift, kakutaniShiftRaw]

/-- `Metric.kakutaniShift` is `1`-Lipschitz on `C₀(ℕ, ℝ)`. -/
theorem lipschitzWith_one_kakutaniShift : LipschitzWith 1 kakutaniShift := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg (x - y))).mpr fun k ↦ ?_
  cases k with
  | zero =>
      simp only [FunLike.coe_sub, Pi.sub_apply, kakutaniShift_apply_zero, Real.norm_eq_abs]
      have hsub : 1 - ‖x‖ - (1 - ‖y‖) = -(‖x‖ - ‖y‖) := by ring
      rw [hsub, abs_neg]
      exact abs_norm_sub_norm_le x y
  | succ n =>
      simpa only [FunLike.coe_sub, Pi.sub_apply, kakutaniShift_apply_succ] using
        ZeroAtInftyContinuousMap.norm_coe_le_norm (x - y) n

/-- `Metric.kakutaniShift` maps the closed unit ball of `C₀(ℕ, ℝ)` into itself. -/
theorem mapsTo_kakutaniShift_closedBall :
    MapsTo kakutaniShift (closedBall (0 : C₀(ℕ, ℝ)) 1) (closedBall (0 : C₀(ℕ, ℝ)) 1) := by
  intro x hx
  have hx_norm : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
  rw [mem_closedBall_zero_iff]
  refine (ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun k ↦ ?_
  cases k with
  | zero =>
      rw [kakutaniShift_apply_zero, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith [norm_nonneg x]
  | succ n =>
      rw [kakutaniShift_apply_succ]
      exact (ZeroAtInftyContinuousMap.norm_coe_le_norm x n).trans hx_norm

/-- Boundary `k = 1` noncompactness bound: `Metric.kakutaniShift` is `1`-set-contractive on every
subset of the closed unit ball of `C₀(ℕ, ℝ)`. -/
theorem hausdorffNoncompactness_image_kakutaniShift_le :
    ∀ B ⊆ closedBall (0 : C₀(ℕ, ℝ)) 1,
      hausdorffNoncompactness (kakutaniShift '' B) ≤ 1 * hausdorffNoncompactness B := fun _ hB ↦ by
  simpa only [NNReal.coe_one] using
    hausdorffNoncompactness_image_le_of_lipschitz lipschitzWith_one_kakutaniShift
      (isBounded_closedBall.subset hB)

/-- `Metric.kakutaniShift` has no fixed point anywhere in `C₀(ℕ, ℝ)`. -/
theorem not_isFixedPt_kakutaniShift (x : C₀(ℕ, ℝ)) : ¬ IsFixedPt kakutaniShift x := by
  intro hfix
  have hconst : ∀ n : ℕ, x n = x 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        calc
          x (n + 1) = kakutaniShift x (n + 1) := by rw [hfix.eq]
          _ = x n := kakutaniShift_apply_succ x n
          _ = x 0 := ih
  have hfn : (x : ℕ → ℝ) = fun _ ↦ x 0 := funext hconst
  have htend : Tendsto (fun _ : ℕ ↦ x 0) cofinite (𝓝 0) := hfn ▸ x.tendsto_cofinite
  have hx0 : x 0 = 0 := tendsto_const_nhds_iff.mp htend
  have hx_zero : x = 0 := by
    ext n
    rw [hconst n, hx0]
    rfl
  have hzero_eval : kakutaniShift x 0 = x 0 := congrArg (fun f : C₀(ℕ, ℝ) ↦ f 0) hfix.eq
  rw [kakutaniShift_apply_zero, hx_zero, norm_zero, FunLike.coe_zero,
    Pi.zero_apply] at hzero_eval
  norm_num at hzero_eval

/-- Sharpness of `k < 1` in Darbo's fixed-point theorem: `Metric.kakutaniShift` is a continuous
`1`-set-contractive self-map of `closedBall (0 : C₀(ℕ, ℝ)) 1` with no fixed point. -/
theorem not_exists_fixedPoint_kakutaniShift_closedBall :
    ¬ ∃ x ∈ closedBall (0 : C₀(ℕ, ℝ)) 1, IsFixedPt kakutaniShift x := by
  rintro ⟨x, -, hfix⟩
  exact not_isFixedPt_kakutaniShift x hfix

end Witnesses

end Metric
