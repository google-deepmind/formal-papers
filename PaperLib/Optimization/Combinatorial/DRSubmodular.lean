module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import TauCeti.Order.Lattice.Submodular

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Convex.Midpoint.Basic
import TauCeti.Analysis.Convex.Midpoint.Continuity

/-!
# Continuous Submodular and DR-Submodular Functions on Boxes

Foundational theory of lattice submodularity on subsets (`Optimization.IsSubmodularOn`) and
continuous diminishing-returns submodularity (`Optimization.IsDRSubmodularOn`) on coordinate boxes
$[l, u] \subseteq \mathbb{R}^\iota$:

1. **Subset submodularity (`Optimization.IsSubmodularOn`)**: restriction of
   `TauCeti.IsSubmodular` to subsets $X \subseteq L$ of a lattice, equivalence on `Set.univ`, and
   closure under subset restriction, constants, addition, and nonnegative scalar multiplication.
2. **Continuous DR-submodularity (`Optimization.IsDRSubmodularOn`)**: coordinatewise diminishing
   returns $F(y + k e_i) - F(y) \le F(x + k e_i) - F(x)$ for $x \le y$ and $k \ge 0$, conic
   closure properties, translation invariance, multi-coordinate nonnegative step diminishing
   returns on boxes, and the implication from DR-submodularity to lattice submodularity.
3. **Directional concavity, first-order upper bounds, and join/meet bounds**: concavity of
   $t \mapsto F(x + t d)$ along nonnegative directions $d \ge 0$, two-point Jensen inequality,
   first-order upper bounds $F(z) - F(x) \le \langle \nabla F(x), z - x \rangle$ along comparable
   pairs ($x \le z$ or $z \le x$), and box join/meet lower bounds $(1 - \alpha) F(y) \le
   F(x \sqcup y)$ and $\beta F(y) \le F(x \sqcap y)$ for nonnegative continuous DR-submodular
   objectives.
4. **Differential characterizations and strict separation**: first-order characterization via
   antitone partial derivatives on $[l, u]$, second-order characterization of DR-submodularity via
   nonpositive all-pair second partial derivatives $\partial_j \partial_i F \le 0$, second-order
   characterization of lattice submodularity via nonpositive off-diagonal second partial
   derivatives ($\partial_j \partial_i F \le 0$ for $i \neq j$), and explicit witnesses on
   $[0, 1]^2$ separating submodularity from DR-submodularity.

## Main declarations

- `Optimization.IsSubmodularOn`, `Optimization.isSubmodularOn_def`,
  `Optimization.isSubmodularOn_iff`, `Optimization.isSubmodularOn_univ_iff`,
  `Optimization.IsSubmodularOn.mono`, `Optimization.IsSubmodularOn.of_isSubmodular`,
  `TauCeti.IsSubmodular.isSubmodularOn`, `Optimization.isSubmodularOn_const`,
  `Optimization.IsSubmodularOn.add`, `Optimization.IsSubmodularOn.smul`.
- `Optimization.IsDRSubmodularOn`, `Optimization.isDRSubmodularOn_def`,
  `Optimization.isDRSubmodularOn_iff`, `Optimization.IsDRSubmodularOn.mono`,
  `Optimization.isDRSubmodularOn_const`, `Optimization.IsDRSubmodularOn.add`,
  `Optimization.IsDRSubmodularOn.add_const`, `Optimization.IsDRSubmodularOn.sub_const`,
  `Optimization.IsDRSubmodularOn.smul`, `Optimization.IsDRSubmodularOn.comp_add_left`,
  `Optimization.IsDRSubmodularOn.shift_Icc`, `Optimization.IsDRSubmodularOn.shift_sub_Icc`.
- `Optimization.IsDRSubmodularOn.sub_le_sub_of_nonneg_step`,
  `Optimization.IsDRSubmodularOn.isSubmodularOn_Icc`,
  `Optimization.IsDRSubmodularOn.isSubmodular`.
- `Optimization.IsDRSubmodularOn.concaveOn_line_nonneg`,
  `Optimization.IsDRSubmodularOn.le_add_mul_of_mem_Icc`,
  `Optimization.IsDRSubmodularOn.sub_le_fderiv_of_le`,
  `Optimization.IsDRSubmodularOn.sub_le_fderiv_of_ge`.
- `Optimization.IsDRSubmodularOn.one_sub_mul_le_sup`,
  `Optimization.IsDRSubmodularOn.one_sub_mul_le_sup_of_lt`,
  `Optimization.IsDRSubmodularOn.mul_le_inf`,
  `Optimization.IsDRSubmodularOn.mul_le_inf_of_lt`.
- `Optimization.isDRSubmodularOn_Icc_iff_antitoneOn_fderiv`,
  `Optimization.isDRSubmodularOn_Icc_iff_secondPartial_nonpos`,
  `Optimization.isSubmodularOn_Icc_iff_offDiag_secondPartial_nonpos`.
- `Optimization.exists_isDRSubmodularOn_fin_two`,
  `Optimization.exists_isSubmodularOn_not_isDRSubmodularOn_fin_two`.

## Source correspondence

- Follows D. M. Topkis, *Supermodularity and Complementarity*, Princeton University Press (1998);
  M. Marinacci and L. Montrucchio, *Ultramodular functions*, Math. Oper. Res. 30(2) (2005),
  311--332; A. A. Bian, B. Mirzasoleiman, J. M. Buhmann, and A. Krause, *Guaranteed non-convex
  optimization: submodular maximization over continuous domains*, Proc. AISTATS (2017), 111--120;
  Y. Bian, K. Levy, A. Krause, and J. M. Buhmann, *Continuous DR-submodular maximization:
  structure and algorithms*, Adv. Neural Inf. Process. Syst. 30 (2017), 486--496.

## References

* Shengminjie Chen, Donglei Du, Wenguo Yang, Dachuan Xu, Suixiang Gao, *Continuous Non-monotone
  DR-submodular Maximization with Down-closed Convex Constraint*, arXiv:2307.09616 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace Optimization

open scoped BigOperators

/-! ### Submodularity on subsets of a lattice -/

section SubmodularOn

variable {L K : Type*}

/-- A function `F : L → K` on a lattice is submodular on `X ⊆ L` if
`F (x ⊔ y) + F (x ⊓ y) ≤ F x + F y` for all `x, y ∈ X`. -/
def IsSubmodularOn [Lattice L] [Add K] [LE K] (X : Set L) (F : L → K) : Prop :=
  ∀ ⦃x⦄, x ∈ X → ∀ ⦃y⦄, y ∈ X → F (x ⊔ y) + F (x ⊓ y) ≤ F x + F y

theorem isSubmodularOn_def [Lattice L] [Add K] [LE K] (X : Set L) (F : L → K) :
    IsSubmodularOn X F =
      (∀ ⦃x⦄, x ∈ X → ∀ ⦃y⦄, y ∈ X → F (x ⊔ y) + F (x ⊓ y) ≤ F x + F y) := by
  exact propext Iff.rfl

@[grind =]
theorem isSubmodularOn_iff [Lattice L] [Add K] [LE K] {X : Set L} {F : L → K} :
    IsSubmodularOn X F ↔
      ∀ ⦃x⦄, x ∈ X → ∀ ⦃y⦄, y ∈ X → F (x ⊔ y) + F (x ⊓ y) ≤ F x + F y := Iff.rfl

/-- Extract the submodular inequality at two points of `X`. -/
theorem IsSubmodularOn.apply [Lattice L] [Add K] [LE K] {X : Set L} {F : L → K}
    (hf : IsSubmodularOn X F) {x y : L} (hx : x ∈ X) (hy : y ∈ X) :
    F (x ⊔ y) + F (x ⊓ y) ≤ F x + F y :=
  hf hx hy

/-- Submodularity on `Set.univ` coincides with `TauCeti.IsSubmodular`. -/
@[simp]
theorem isSubmodularOn_univ_iff [Lattice L] [Add K] [LE K] {F : L → K} :
    IsSubmodularOn Set.univ F ↔ TauCeti.IsSubmodular F := by
  rw [isSubmodularOn_iff, TauCeti.isSubmodular_def]
  exact ⟨fun h a b ↦ h trivial trivial, fun h a _ b _ ↦ h a b⟩

/-- Subset monotonicity of `IsSubmodularOn`. -/
theorem IsSubmodularOn.mono [Lattice L] [Add K] [LE K] {X Y : Set L} {F : L → K}
    (hf : IsSubmodularOn Y F) (hXY : X ⊆ Y) : IsSubmodularOn X F :=
  fun _ hx _ hy ↦ hf (hXY hx) (hXY hy)

/-- A globally submodular function is submodular on every subset. -/
theorem IsSubmodularOn.of_isSubmodular [Lattice L] [Add K] [LE K] {F : L → K}
    (hf : TauCeti.IsSubmodular F) (X : Set L) : IsSubmodularOn X F :=
  (isSubmodularOn_univ_iff.mpr hf).mono (Set.subset_univ X)

/-- Every constant function is submodular on any subset. -/
theorem isSubmodularOn_const [Lattice L] [Add K] [Preorder K] (X : Set L) (c : K) :
    IsSubmodularOn X (fun _ ↦ c) :=
  fun _ _ _ _ ↦ le_rfl

/-- Pointwise sums preserve `IsSubmodularOn`. -/
theorem IsSubmodularOn.add [Lattice L] [AddCommMonoid K] [Preorder K] [IsOrderedAddMonoid K]
    {X : Set L} {F G : L → K} (hf : IsSubmodularOn X F) (hg : IsSubmodularOn X G) :
    IsSubmodularOn X (fun x ↦ F x + G x) := by
  intro x hx y hy
  calc
    (F (x ⊔ y) + G (x ⊔ y)) + (F (x ⊓ y) + G (x ⊓ y)) =
        (F (x ⊔ y) + F (x ⊓ y)) + (G (x ⊔ y) + G (x ⊓ y)) := by ac_rfl
    _ ≤ (F x + F y) + (G x + G y) := add_le_add (hf hx hy) (hg hx hy)
    _ = (F x + G x) + (F y + G y) := by ac_rfl

/-- Nonnegative scalar multiplication preserves `IsSubmodularOn`. -/
theorem IsSubmodularOn.smul {R : Type*} [Lattice L] [Zero R] [Preorder R] [AddCommMonoid K]
    [Preorder K] [DistribSMul R K] [PosSMulMono R K] {X : Set L} {F : L → K}
    (hf : IsSubmodularOn X F) {c : R} (hc : 0 ≤ c) :
    IsSubmodularOn X (fun x ↦ c • F x) := by
  intro x hx y hy
  rw [← smul_add, ← smul_add]
  exact smul_le_smul_of_nonneg_left (hf hx hy) hc

end SubmodularOn

end Optimization

namespace TauCeti.IsSubmodular

/-- Restrict a globally submodular function to any subset `X`. -/
theorem isSubmodularOn {L K : Type*} [Lattice L] [Add K] [LE K] {F : L → K}
    (hf : TauCeti.IsSubmodular F) (X : Set L) : Optimization.IsSubmodularOn X F :=
  Optimization.IsSubmodularOn.of_isSubmodular hf X

end TauCeti.IsSubmodular

namespace Optimization

/-! ### Continuous DR-submodularity and conic/shift closure -/

section DRSubmodularOn

variable {ι : Type*} [DecidableEq ι]

/-- A function `F : (ι → ℝ) → ℝ` is continuous DR-submodular (diminishing-returns submodular) on
`X ⊆ (ι → ℝ)` if for all `x, y ∈ X` with `x ≤ y`, every coordinate `i : ι`, and every step
`k ≥ 0` with `x + Pi.single i k ∈ X` and `y + Pi.single i k ∈ X`,
`F (y + Pi.single i k) - F y ≤ F (x + Pi.single i k) - F x`. -/
def IsDRSubmodularOn (X : Set (ι → ℝ)) (F : (ι → ℝ) → ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ X → ∀ ⦃y⦄, y ∈ X → x ≤ y → ∀ (i : ι) (k : ℝ), 0 ≤ k →
    x + Pi.single i k ∈ X → y + Pi.single i k ∈ X →
    F (y + Pi.single i k) - F y ≤ F (x + Pi.single i k) - F x

theorem isDRSubmodularOn_def (X : Set (ι → ℝ)) (F : (ι → ℝ) → ℝ) :
    IsDRSubmodularOn X F =
      (∀ ⦃x⦄, x ∈ X → ∀ ⦃y⦄, y ∈ X → x ≤ y → ∀ (i : ι) (k : ℝ), 0 ≤ k →
        x + Pi.single i k ∈ X → y + Pi.single i k ∈ X →
        F (y + Pi.single i k) - F y ≤ F (x + Pi.single i k) - F x) := by
  exact propext Iff.rfl

@[simp, grind =]
theorem isDRSubmodularOn_iff {X : Set (ι → ℝ)} {F : (ι → ℝ) → ℝ} :
    IsDRSubmodularOn X F ↔
      ∀ ⦃x⦄, x ∈ X → ∀ ⦃y⦄, y ∈ X → x ≤ y → ∀ (i : ι) (k : ℝ), 0 ≤ k →
        x + Pi.single i k ∈ X → y + Pi.single i k ∈ X →
        F (y + Pi.single i k) - F y ≤ F (x + Pi.single i k) - F x := Iff.rfl

/-- Subset monotonicity of `IsDRSubmodularOn`. -/
theorem IsDRSubmodularOn.mono {X Y : Set (ι → ℝ)} {F : (ι → ℝ) → ℝ}
    (hf : IsDRSubmodularOn Y F) (hXY : X ⊆ Y) : IsDRSubmodularOn X F :=
  fun _ hx _ hy hxy i k hk hxk hyk ↦ hf (hXY hx) (hXY hy) hxy i k hk (hXY hxk) (hXY hyk)

/-- Every constant function is DR-submodular on any subset. -/
theorem isDRSubmodularOn_const (X : Set (ι → ℝ)) (c : ℝ) :
    IsDRSubmodularOn X (fun _ ↦ c) := by
  intro _ _ _ _ _ _ _ _ _ _
  simp

/-- Pointwise sums preserve `IsDRSubmodularOn`. -/
theorem IsDRSubmodularOn.add {X : Set (ι → ℝ)} {F G : (ι → ℝ) → ℝ}
    (hf : IsDRSubmodularOn X F) (hg : IsDRSubmodularOn X G) :
    IsDRSubmodularOn X (fun x ↦ F x + G x) := by
  intro x hx y hy hxy i k hk hxk hyk
  linarith [hf hx hy hxy i k hk hxk hyk, hg hx hy hxy i k hk hxk hyk]

/-- Adding a constant preserves `IsDRSubmodularOn`. -/
theorem IsDRSubmodularOn.add_const {X : Set (ι → ℝ)} {F : (ι → ℝ) → ℝ}
    (hf : IsDRSubmodularOn X F) (c : ℝ) :
    IsDRSubmodularOn X (fun x ↦ F x + c) :=
  hf.add (isDRSubmodularOn_const X c)

/-- Subtracting a constant preserves `IsDRSubmodularOn`. -/
theorem IsDRSubmodularOn.sub_const {X : Set (ι → ℝ)} {F : (ι → ℝ) → ℝ}
    (hf : IsDRSubmodularOn X F) (c : ℝ) :
    IsDRSubmodularOn X (fun x ↦ F x - c) := by
  simpa only [sub_eq_add_neg] using hf.add_const (-c)

/-- Nonnegative scalar multiplication preserves `IsDRSubmodularOn`. -/
theorem IsDRSubmodularOn.smul {X : Set (ι → ℝ)} {F : (ι → ℝ) → ℝ}
    (hf : IsDRSubmodularOn X F) {c : ℝ} (hc : 0 ≤ c) :
    IsDRSubmodularOn X (fun x ↦ c • F x) := by
  intro x hx y hy hxy i k hk hxk hyk
  simp only [smul_eq_mul, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (hf hx hy hxy i k hk hxk hyk) hc

/-- Precomposing with translation `y ↦ c + y` preserves `IsDRSubmodularOn` when `c + Y ⊆ X`. -/
theorem IsDRSubmodularOn.comp_add_left {X Y : Set (ι → ℝ)} {F : (ι → ℝ) → ℝ}
    (hf : IsDRSubmodularOn X F) {c : ι → ℝ} (hY : ∀ y ∈ Y, c + y ∈ X) :
    IsDRSubmodularOn Y (fun y ↦ F (c + y)) := by
  intro x hx y hy hxy i k hk hxk hyk
  have hcx : c + x + Pi.single i k = c + (x + Pi.single i k) := add_assoc c x _
  have hcy : c + y + Pi.single i k = c + (y + Pi.single i k) := add_assoc c y _
  have hcxy : c + x ≤ c + y := fun j ↦ by simp only [Pi.add_apply]; linarith [hxy j]
  have h := hf (hY x hx) (hY y hy) hcxy i k hk (hcx ▸ hY _ hxk) (hcy ▸ hY _ hyk)
  simpa only [hcx, hcy] using h

/-- Translating a box-DR-submodular function by `c` yields a DR-submodular function on
`Set.Icc a b` whenever `l ≤ c + a` and `c + b ≤ u`. -/
theorem IsDRSubmodularOn.shift_Icc {l u : ι → ℝ} {F : (ι → ℝ) → ℝ}
    (hf : IsDRSubmodularOn (Set.Icc l u) F) {c a b : ι → ℝ}
    (hca : l ≤ c + a) (hcb : c + b ≤ u) :
    IsDRSubmodularOn (Set.Icc a b) (fun y ↦ F (c + y)) :=
  hf.comp_add_left fun y hy ↦
    ⟨fun j ↦ by have h1 := hca j; simp only [Pi.add_apply] at h1 ⊢; linarith [hy.1 j],
     fun j ↦ by have h2 := hcb j; simp only [Pi.add_apply] at h2 ⊢; linarith [hy.2 j]⟩

/-- Centered translation `y ↦ F (c + y) - F c` on a sub-box `Set.Icc a b`. -/
theorem IsDRSubmodularOn.shift_sub_Icc {l u : ι → ℝ} {F : (ι → ℝ) → ℝ}
    (hf : IsDRSubmodularOn (Set.Icc l u) F) {c a b : ι → ℝ}
    (hca : l ≤ c + a) (hcb : c + b ≤ u) :
    IsDRSubmodularOn (Set.Icc a b) (fun y ↦ F (c + y) - F c) :=
  (hf.shift_Icc hca hcb).sub_const (F c)

private lemma single_apply_nonneg {i : ι} {k : ℝ} (hk : 0 ≤ k) (j : ι) :
    0 ≤ (Pi.single i k : ι → ℝ) j := by
  simp only [Pi.single_apply]; split_ifs <;> [exact hk; exact le_rfl]

private lemma single_eq_smul_one (i : ι) (t : ℝ) :
    (Pi.single i t : ι → ℝ) = t • Pi.single i 1 := by
  ext j; simp [Pi.single_apply]

private lemma add_single_neg_cancel (z : ι → ℝ) (i : ι) (k : ℝ) :
    z + Pi.single i (-k) + Pi.single i k = z := by
  ext j
  by_cases hji : j = i
  · subst hji; simp
  · simp [Pi.single_eq_of_ne hji]

private lemma add_single_mem_Icc {l u x : ι → ℝ} (hx : x ∈ Set.Icc l u) {i : ι} {k : ℝ}
    (hk : 0 ≤ k) (hi : x i + k ≤ u i) : x + Pi.single i k ∈ Set.Icc l u := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · have h0 : 0 ≤ (Pi.single i k : ι → ℝ) j := single_apply_nonneg hk j
    simp only [Pi.add_apply]
    linarith [hx.1 j]
  · by_cases hji : j = i
    · subst hji; simpa only [Pi.add_apply, Pi.single_eq_same] using hi
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hji, add_zero]; exact hx.2 j

private lemma add_single_neg_mem_Icc {l u x : ι → ℝ} (hx : x ∈ Set.Icc l u) {i : ι} {k : ℝ}
    (hk : 0 ≤ k) (hi : l i ≤ x i - k) : x + Pi.single i (-k) ∈ Set.Icc l u := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · by_cases hji : j = i
    · subst hji; simp only [Pi.add_apply, Pi.single_eq_same]; linarith
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hji, add_zero]; exact hx.1 j
  · by_cases hji : j = i
    · subst hji; simp only [Pi.add_apply, Pi.single_eq_same]; linarith [hx.2 j]
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hji, add_zero]; exact hx.2 j

private lemma sup_inf_add_single_of_le {y₁ y₂ : ι → ℝ} (hy : y₁ ≤ y₂) {i : ι}
    (hi : y₁ i = y₂ i) {k : ℝ} (hk : 0 ≤ k) :
    (y₁ + Pi.single i k) ⊔ y₂ = y₂ + Pi.single i k ∧
      (y₁ + Pi.single i k) ⊓ y₂ = y₁ := by
  constructor <;> ext m <;> by_cases hmi : m = i
  · subst hmi; simp only [Pi.sup_apply, Pi.add_apply, Pi.single_eq_same, hi]
    exact max_eq_left (by linarith)
  · simp only [Pi.sup_apply, Pi.add_apply, Pi.single_eq_of_ne hmi, add_zero]
    exact max_eq_right (hy m)
  · subst hmi; simp only [Pi.inf_apply, Pi.add_apply, Pi.single_eq_same, hi]
    exact min_eq_right (by linarith)
  · simp only [Pi.inf_apply, Pi.add_apply, Pi.single_eq_of_ne hmi, add_zero]
    exact min_eq_left (hy m)

end DRSubmodularOn

/-! ### Calculus helpers on product spaces -/

section CalculusHelpers

private lemma tendsto_slope_zero_pos {φ : ℝ → ℝ} {L : ℝ} (hφ : HasDerivAt φ L 0) :
    Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (φ t - φ 0)) (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
  have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hφ
  have h2 := h1.mono_left (nhdsWithin_mono (0 : ℝ) fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦
    Set.mem_compl_singleton_iff.mpr (ne_of_gt ht))
  simpa only [zero_add, smul_eq_mul] using h2

private lemma le_of_tendsto_pos {g : ℝ → ℝ} {L c δ : ℝ} (hδ : 0 < δ)
    (hg : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds L))
    (hle : ∀ t ∈ Set.Ioc (0 : ℝ) δ, c ≤ g t) : c ≤ L :=
  le_of_tendsto_of_tendsto tendsto_const_nhds hg
    (Filter.eventually_of_mem (Ioc_mem_nhdsGT hδ) hle)

private lemma le_of_tendsto_pos_ge {g : ℝ → ℝ} {L c δ : ℝ} (hδ : 0 < δ)
    (hg : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds L))
    (hge : ∀ t ∈ Set.Ioc (0 : ℝ) δ, g t ≤ c) : L ≤ c :=
  le_of_tendsto_of_tendsto hg tendsto_const_nhds
    (Filter.eventually_of_mem (Ioc_mem_nhdsGT hδ) hge)

private lemma antitoneOn_Icc_of_hasDerivAt_nonpos {a b : ℝ} {φ φ' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt φ (φ' t) t)
    (hnonpos : ∀ t ∈ Set.Icc a b, φ' t ≤ 0) : AntitoneOn φ (Set.Icc a b) := by
  have hmono : MonotoneOn (fun t ↦ -φ t) (Set.Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun t ht ↦ (hderiv t ht).neg.continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).neg.hasDerivWithinAt)
      (fun t ht ↦ neg_nonneg.mpr (hnonpos t (interior_subset ht)))
  exact fun s hs t ht hst ↦ neg_le_neg_iff.mp (hmono hs ht hst)

private lemma hasDerivAt_line {ι : Type*} [Finite ι] {F : (ι → ℝ) → ℝ} {x v : ι → ℝ} {t : ℝ}
    (hd : DifferentiableAt ℝ F (x + t • v)) :
    HasDerivAt (fun s : ℝ ↦ F (x + s • v)) (fderiv ℝ F (x + t • v) v) t := by
  cases nonempty_fintype ι
  have hlin : HasFDerivAt (fun s : ℝ ↦ x + s • v)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight v) t :=
    ((hasFDerivAt_id t).smul_const v).const_add x
  have hcomp := (hd.hasFDerivAt.comp t hlin).hasDerivAt
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul] using hcomp

private lemma sub_le_fderiv_of_chord {ι : Type*} [Finite ι] {F : (ι → ℝ) → ℝ} {x z : ι → ℝ}
    (hdiff : DifferentiableAt ℝ F x)
    (hchord : ∀ t ∈ Set.Ioc (0 : ℝ) 1, t * (F z - F x) ≤ F (x + t • (z - x)) - F x) :
    F z - F x ≤ fderiv ℝ F x (z - x) := by
  let φ : ℝ → ℝ := fun s ↦ F (x + s • (z - x))
  have h0 : DifferentiableAt ℝ F (x + (0 : ℝ) • (z - x)) := by simpa using hdiff
  have hderiv : HasDerivAt φ (fderiv ℝ F x (z - x)) 0 := by
    simpa only [zero_smul, add_zero] using hasDerivAt_line h0
  have htend := tendsto_slope_zero_pos hderiv
  have hφ0 : φ 0 = F x := by simp [φ]
  rw [hφ0] at htend
  refine le_of_tendsto_pos zero_lt_one htend fun t ht ↦ ?_
  have h := hchord t ht
  calc
    F z - F x = t⁻¹ * (t * (F z - F x)) := by field_simp [ht.1.ne']
    _ ≤ t⁻¹ * (φ t - F x) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ht.1.le)

private lemma hasDerivAt_comp_single {ι : Type*} [Finite ι] [DecidableEq ι] {F : (ι → ℝ) → ℝ}
    {x : ι → ℝ} {i : ι} {t : ℝ} (hd : DifferentiableAt ℝ F (x + Pi.single i t)) :
    HasDerivAt (fun s : ℝ ↦ F (x + Pi.single i s))
      (fderiv ℝ F (x + Pi.single i t) (Pi.single i 1)) t := by
  have h := hasDerivAt_line (x := x) (v := Pi.single i 1) (t := t)
    (by simpa only [← single_eq_smul_one] using hd)
  simpa only [← single_eq_smul_one] using h

private lemma tendsto_single_pos {ι : Type*} [Finite ι] [DecidableEq ι] {F : (ι → ℝ) → ℝ}
    {x : ι → ℝ} {i : ι} (hd : DifferentiableAt ℝ F x) :
    Filter.Tendsto (fun k : ℝ ↦ k⁻¹ * (F (x + Pi.single i k) - F x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (fderiv ℝ F x (Pi.single i 1))) := by
  let φ : ℝ → ℝ := fun s ↦ F (x + Pi.single i s)
  have h0 : HasDerivAt φ (fderiv ℝ F x (Pi.single i 1)) 0 := by
    simpa using hasDerivAt_comp_single (x := x) (i := i) (t := 0) (by simpa using hd)
  have htend := tendsto_slope_zero_pos h0
  have hφ0 : φ 0 = F x := by simp [φ]
  rwa [hφ0] at htend

private lemma tendsto_single_neg {ι : Type*} [Finite ι] [DecidableEq ι] {F : (ι → ℝ) → ℝ}
    {x : ι → ℝ} {i : ι} (hd : DifferentiableAt ℝ F x) :
    Filter.Tendsto (fun k : ℝ ↦ k⁻¹ * (F x - F (x + Pi.single i (-k))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (fderiv ℝ F x (Pi.single i 1))) := by
  have hsingle_neg : ∀ s : ℝ, (Pi.single i (-s) : ι → ℝ) = s • (-Pi.single i 1) := fun s ↦ by
    ext j; simp only [Pi.single_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    split_ifs <;> ring
  have hline : HasDerivAt (fun s : ℝ ↦ F (x + s • (-Pi.single i 1)))
      (fderiv ℝ F x (-Pi.single i 1)) 0 := by
    simpa using hasDerivAt_line (x := x) (v := -Pi.single i 1) (t := 0) (by simpa using hd)
  have h1 : HasDerivAt (fun s : ℝ ↦ F (x + Pi.single i (-s)))
      (-fderiv ℝ F x (Pi.single i 1)) 0 := by
    simpa only [← hsingle_neg, map_neg] using hline
  have h0 := h1.neg
  rw [neg_neg] at h0
  have htend := tendsto_slope_zero_pos h0
  have hψ : ∀ k : ℝ,
      (-(fun s : ℝ ↦ F (x + Pi.single i (-s)))) k -
        (-(fun s : ℝ ↦ F (x + Pi.single i (-s)))) 0 =
      F x - F (x + Pi.single i (-k)) := fun k ↦ by
    simp only [Pi.neg_apply, neg_zero, Pi.single_zero, add_zero]; ring
  simpa only [hψ] using htend

private lemma fderiv_apply_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : (ι → ℝ) → ℝ} {z d : ι → ℝ} :
    fderiv ℝ g z d = ∑ j : ι, d j * fderiv ℝ g z (Pi.single j 1) := by
  have hd : d = ∑ j : ι, d j • Pi.single j 1 := by ext k; simp [Pi.single_apply]
  conv_lhs => rw [hd]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]

end CalculusHelpers

/-! ### Multi-coordinate diminishing returns, concavity, and box bounds -/

section BoxTheory

variable {ι : Type*} [Finite ι] [DecidableEq ι]

/-- **Multi-coordinate diminishing returns**: on a coordinate box `Set.Icc l u`, a DR-submodular
function satisfies `F (y + d) - F y ≤ F (x + d) - F x` for all `x ≤ y` in `Set.Icc l u` and every
nonnegative step `0 ≤ d` with `y + d ∈ Set.Icc l u`. -/
theorem IsDRSubmodularOn.sub_le_sub_of_nonneg_step {l u : ι → ℝ} {F : (ι → ℝ) → ℝ}
    (hf : IsDRSubmodularOn (Set.Icc l u) F) {x y d : ι → ℝ}
    (hx : x ∈ Set.Icc l u) (hy : y ∈ Set.Icc l u) (hxy : x ≤ y)
    (hd : 0 ≤ d) (hyd : y + d ∈ Set.Icc l u) :
    F (y + d) - F y ≤ F (x + d) - F x := by
  cases nonempty_fintype ι
  let v : Finset ι → (ι → ℝ) := fun s ↦ ∑ i ∈ s, Pi.single i (d i)
  have hv_univ : v Finset.univ = d := by ext j; simp [v, Pi.single_apply]
  have hv_nonneg : ∀ (s : Finset ι) (j : ι), 0 ≤ v s j := fun s j ↦ by
    simp only [v, Finset.sum_apply]
    exact Finset.sum_nonneg fun i _ ↦ single_apply_nonneg (hd i) j
  have hv_le : ∀ (s : Finset ι) (j : ι), v s j ≤ d j := fun s j ↦ by
    rw [← hv_univ]; simp only [v, Finset.sum_apply]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      fun i _ _ ↦ single_apply_nonneg (hd i) j
  have hmem_x : ∀ s : Finset ι, x + v s ∈ Set.Icc l u := fun s ↦
    ⟨fun j ↦ by simp only [Pi.add_apply]; linarith [hx.1 j, hv_nonneg s j],
     fun j ↦ by
       have h1 := hyd.2 j; simp only [Pi.add_apply] at h1 ⊢
       linarith [hxy j, hv_le s j]⟩
  have hmem_y : ∀ s : Finset ι, y + v s ∈ Set.Icc l u := fun s ↦
    ⟨fun j ↦ by simp only [Pi.add_apply]; linarith [hy.1 j, hv_nonneg s j],
     fun j ↦ by
       have h1 := hyd.2 j; simp only [Pi.add_apply] at h1 ⊢
       linarith [hv_le s j]⟩
  suffices ∀ s : Finset ι, F (y + v s) - F y ≤ F (x + v s) - F x by
    simpa only [hv_univ] using this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simp [v]
  | insert a s ha ih =>
    have hv_ins : v (insert a s) = v s + Pi.single a (d a) := by
      simp [v, Finset.sum_insert ha, add_comm]
    have hstep := hf (hmem_x s) (hmem_y s)
      (fun j ↦ by simp only [Pi.add_apply]; linarith [hxy j]) a (d a) (hd a)
      (by simpa only [add_assoc, ← hv_ins] using hmem_x (insert a s))
      (by simpa only [add_assoc, ← hv_ins] using hmem_y (insert a s))
    simp only [add_assoc, ← hv_ins] at hstep
    linarith

/-- Every DR-submodular function on a finite-dimensional coordinate box `Set.Icc l u` is lattice
submodular on `Set.Icc l u`. -/
theorem IsDRSubmodularOn.isSubmodularOn_Icc {l u : ι → ℝ} {F : (ι → ℝ) → ℝ}
    (hf : IsDRSubmodularOn (Set.Icc l u) F) :
    IsSubmodularOn (Set.Icc l u) F := by
  intro x hx y hy
  have hinf : x ⊓ y ∈ Set.Icc l u := ⟨le_inf hx.1 hy.1, inf_le_of_left_le hx.2⟩
  have hsup : x ⊔ y ∈ Set.Icc l u := ⟨hx.1.trans le_sup_left, sup_le hx.2 hy.2⟩
  let d : ι → ℝ := x - x ⊓ y
  have hd : 0 ≤ d := fun i ↦ sub_nonneg.mpr (inf_le_left (a := x i) (b := y i))
  have hxd : x ⊓ y + d = x := add_sub_cancel (x ⊓ y) x
  have hyd : y + d = x ⊔ y := by
    ext i; simp only [d, Pi.add_apply, Pi.sub_apply, Pi.inf_apply, Pi.sup_apply]
    rcases le_total (x i) (y i) with h | h
    · simp [min_eq_left h, max_eq_right h]
    · simp [min_eq_right h, max_eq_left h]
  have hstep := hf.sub_le_sub_of_nonneg_step hinf hy inf_le_right hd (hyd.symm ▸ hsup)
  rw [hyd, hxd] at hstep
  linarith

/-- Every globally DR-submodular function on `ι → ℝ` (`[Finite ι]`) is globally submodular. -/
theorem IsDRSubmodularOn.isSubmodular {F : (ι → ℝ) → ℝ}
    (hf : IsDRSubmodularOn Set.univ F) :
    TauCeti.IsSubmodular F := by
  rw [TauCeti.isSubmodular_def]
  intro a b
  exact (hf.mono (Set.subset_univ (Set.Icc (a ⊓ b) (a ⊔ b)))).isSubmodularOn_Icc
    ⟨inf_le_left, le_sup_left⟩ ⟨inf_le_right, le_sup_right⟩

/-- **Concavity along nonnegative directions**: if `F` is continuous and DR-submodular on
`Set.Icc l u`, then `t ↦ F (x + t • d)` is concave on `[0, 1]` whenever `x ∈ Set.Icc l u`,
`0 ≤ d`, and `x + d ∈ Set.Icc l u`. -/
theorem IsDRSubmodularOn.concaveOn_line_nonneg {l u : ι → ℝ} {F : (ι → ℝ) → ℝ}
    (hf : IsDRSubmodularOn (Set.Icc l u) F) (hcont : ContinuousOn F (Set.Icc l u))
    {x d : ι → ℝ} (hx : x ∈ Set.Icc l u) (hd : 0 ≤ d) (hxd : x + d ∈ Set.Icc l u) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun t ↦ F (x + t • d)) := by
  have hmaps : Set.MapsTo (fun t : ℝ ↦ x + t • d) (Set.Icc (0 : ℝ) 1) (Set.Icc l u) := by
    intro t ht
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have hdi : 0 ≤ d i := hd i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [hx.1 i, mul_nonneg ht.1 hdi]
    · have hdi : 0 ≤ d i := hd i
      have hxd_i : x i + d i ≤ u i := hxd.2 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [ht.2]
  have hg_usc : UpperSemicontinuousOn (fun t : ℝ ↦ -F (x + t • d)) (Set.Icc (0 : ℝ) 1) :=
    (hcont.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      hmaps).neg.upperSemicontinuousOn
  have hmid_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, s ≤ t →
      -F (x + midpoint ℝ s t • d) ≤ (-F (x + s • d) + -F (x + t • d)) / 2 := by
    intro s hs t ht hst
    set m : ℝ := midpoint ℝ s t with hm_def
    have hm_eq : m = (s + t) / 2 := by
      rw [hm_def, midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv, div_eq_inv_mul]
    have hm : m ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
    set δ : ℝ := (t - s) / 2 with hδ_def
    have hδ : 0 ≤ δ := by rw [hδ_def]; linarith
    have hδd : 0 ≤ δ • d := fun i ↦ mul_nonneg hδ (hd i)
    have hsm : (x + s • d) + δ • d = x + m • d := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hm_eq, hδ_def]; ring
    have hmt : (x + m • d) + δ • d = x + t • d := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hm_eq, hδ_def]; ring
    have hs_le_m : x + s • d ≤ x + m • d := fun i ↦ by
      have hdi : 0 ≤ d i := hd i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hm_eq]
    have hstep := hf.sub_le_sub_of_nonneg_step (hmaps hs) (hmaps hm) hs_le_m hδd
      (hmt.symm ▸ hmaps ht)
    rw [hmt, hsm] at hstep
    linarith
  have hg_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t ↦ -F (x + t • d)) := by
    refine TauCeti.convexOn_of_midpoint (convex_Icc 0 1) hg_usc fun s hs t ht ↦ ?_
    rcases le_total s t with hst | hts
    · exact hmid_le s hs t ht hst
    · rw [midpoint_comm, add_comm (-F (x + s • d))]
      exact hmid_le t ht s hs hts
  refine ⟨convex_Icc 0 1, fun s hs t ht a b ha hb hab ↦ ?_⟩
  have h := hg_conv.2 hs ht ha hb hab
  simp only [smul_eq_mul] at h ⊢
  linarith

/-- Two-point chord inequality along a nonnegative step `0 ≤ d` inside `Set.Icc l u`. -/
theorem IsDRSubmodularOn.le_add_mul_of_mem_Icc {l u : ι → ℝ} {F : (ι → ℝ) → ℝ}
    (hf : IsDRSubmodularOn (Set.Icc l u) F) (hcont : ContinuousOn F (Set.Icc l u))
    {x d : ι → ℝ} (hx : x ∈ Set.Icc l u) (hd : 0 ≤ d) (hxd : x + d ∈ Set.Icc l u)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * F x + t * F (x + d) ≤ F (x + t • d) := by
  have hconc := hf.concaveOn_line_nonneg hcont hx hd hxd
  have h := hconc.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simpa only [smul_eq_mul, mul_zero, zero_add, mul_one, zero_smul, add_zero, one_smul] using h

/-- **First-order upper bound for upward steps**: if `F` is continuous and DR-submodular on
`Set.Icc l u` and differentiable at `x ∈ Set.Icc l u`, then `F z - F x ≤ fderiv ℝ F x (z - x)`
for every `z ∈ Set.Icc l u` with `x ≤ z`. -/
theorem IsDRSubmodularOn.sub_le_fderiv_of_le {l u : ι → ℝ} {F : (ι → ℝ) → ℝ}
    (hf : IsDRSubmodularOn (Set.Icc l u) F) (hcont : ContinuousOn F (Set.Icc l u))
    {x z : ι → ℝ} (hx : x ∈ Set.Icc l u) (hz : z ∈ Set.Icc l u) (hxz : x ≤ z)
    (hdiff : DifferentiableAt ℝ F x) :
    F z - F x ≤ fderiv ℝ F x (z - x) := by
  refine sub_le_fderiv_of_chord hdiff fun t ht ↦ ?_
  have hd : 0 ≤ z - x := fun i ↦ sub_nonneg.mpr (hxz i)
  have hxd : x + (z - x) = z := add_sub_cancel x z
  have h := hf.le_add_mul_of_mem_Icc hcont hx hd (hxd.symm ▸ hz) ⟨ht.1.le, ht.2⟩
  rw [hxd] at h; linarith

/-- **First-order upper bound for downward steps**: if `F` is continuous and DR-submodular on
`Set.Icc l u` and differentiable at `x ∈ Set.Icc l u`, then `F z - F x ≤ fderiv ℝ F x (z - x)`
for every `z ∈ Set.Icc l u` with `z ≤ x`. -/
theorem IsDRSubmodularOn.sub_le_fderiv_of_ge {l u : ι → ℝ} {F : (ι → ℝ) → ℝ}
    (hf : IsDRSubmodularOn (Set.Icc l u) F) (hcont : ContinuousOn F (Set.Icc l u))
    {x z : ι → ℝ} (hx : x ∈ Set.Icc l u) (hz : z ∈ Set.Icc l u) (hzx : z ≤ x)
    (hdiff : DifferentiableAt ℝ F x) :
    F z - F x ≤ fderiv ℝ F x (z - x) := by
  refine sub_le_fderiv_of_chord hdiff fun t ht ↦ ?_
  have hd : 0 ≤ x - z := fun i ↦ sub_nonneg.mpr (hzx i)
  have hzd : z + (x - z) = x := add_sub_cancel z x
  have h1t : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
  have h := hf.le_add_mul_of_mem_Icc hcont hz hd (hzd.symm ▸ hx) h1t
  have hseg : z + (1 - t) • (x - z) = x + t • (z - x) := by
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hzd, hseg] at h; linarith

/-- **Box join lower bound**: if `F` is continuous, DR-submodular, and nonnegative on
`Set.Icc l u`, `x, y ∈ Set.Icc l u`, `0 ≤ α`, and `x - l ≤ α • (u - l)`, then
`(1 - α) * F y ≤ F (x ⊔ y)`. -/
theorem IsDRSubmodularOn.one_sub_mul_le_sup {l u : ι → ℝ} {F : (ι → ℝ) → ℝ}
    (hf : IsDRSubmodularOn (Set.Icc l u) F) (hcont : ContinuousOn F (Set.Icc l u))
    (hnonneg : ∀ z ∈ Set.Icc l u, 0 ≤ F z)
    {x y : ι → ℝ} (hx : x ∈ Set.Icc l u) (hy : y ∈ Set.Icc l u)
    {α : ℝ} (hα0 : 0 ≤ α) (hα : ∀ i, x i - l i ≤ α * (u i - l i)) :
    (1 - α) * F y ≤ F (x ⊔ y) := by
  have hsup : x ⊔ y ∈ Set.Icc l u := ⟨hx.1.trans le_sup_left, sup_le hx.2 hy.2⟩
  rcases le_or_gt 1 α with h1α | hα1
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1α) (hnonneg y hy)).trans
      (hnonneg _ hsup)
  rcases eq_or_lt_of_le hα0 with rfl | hα_pos
  · have hxy : x ≤ y := fun i ↦ by linarith [hα i, hy.1 i]
    rw [sup_eq_right.mpr hxy]; linarith
  · let d : ι → ℝ := α⁻¹ • (x ⊔ y - y)
    have hd : 0 ≤ d := fun i ↦
      mul_nonneg (inv_nonneg.mpr hα_pos.le) (sub_nonneg.mpr (le_sup_right (a := x i) (b := y i)))
    have hyd : y + d ∈ Set.Icc l u := by
      refine ⟨fun i ↦ by have hdi : 0 ≤ d i := hd i; simp only [Pi.add_apply]; linarith [hy.1 i],
        fun i ↦ ?_⟩
      simp only [d, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.sup_apply, smul_eq_mul]
      rcases le_total (x i) (y i) with hle | hle
      · simp [max_eq_right hle, hy.2 i]
      · rw [max_eq_left hle]
        have h1 : (1 - α) * l i ≤ (1 - α) * y i :=
          mul_le_mul_of_nonneg_left (hy.1 i) (by linarith)
        have h2 : α⁻¹ * (x i - (1 - α) * y i) ≤ α⁻¹ * (α * u i) :=
          mul_le_mul_of_nonneg_left (by linarith [hα i]) (inv_nonneg.mpr hα_pos.le)
        have h3 : y i + α⁻¹ * (x i - y i) = α⁻¹ * (x i - (1 - α) * y i) := by
          field_simp [hα_pos.ne']; ring
        linarith [inv_mul_cancel_left₀ hα_pos.ne' (u i)]
    have hyαd : y + α • d = x ⊔ y := by
      ext i; simp only [d, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp [hα_pos.ne']; ring
    have hconc := hf.le_add_mul_of_mem_Icc hcont hy hd hyd ⟨hα_pos.le, hα1.le⟩
    rw [hyαd] at hconc
    linarith [mul_nonneg hα_pos.le (hnonneg _ hyd)]

/-- Box join lower bound on a strict nonempty box (`∀ i, l i < u i`), deducing `0 ≤ α`
automatically. -/
theorem IsDRSubmodularOn.one_sub_mul_le_sup_of_lt [Nonempty ι] {l u : ι → ℝ}
    (hlu : ∀ i, l i < u i) {F : (ι → ℝ) → ℝ}
    (hf : IsDRSubmodularOn (Set.Icc l u) F) (hcont : ContinuousOn F (Set.Icc l u))
    (hnonneg : ∀ z ∈ Set.Icc l u, 0 ≤ F z)
    {x y : ι → ℝ} (hx : x ∈ Set.Icc l u) (hy : y ∈ Set.Icc l u)
    {α : ℝ} (hα : ∀ i, x i - l i ≤ α * (u i - l i)) :
    (1 - α) * F y ≤ F (x ⊔ y) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hpos : 0 < u i₀ - l i₀ := sub_pos.mpr (hlu i₀)
  exact hf.one_sub_mul_le_sup hcont hnonneg hx hy (by nlinarith [hx.1 i₀, hα i₀]) hα

/-- **Box meet lower bound**: if `F` is continuous, DR-submodular, and nonnegative on
`Set.Icc l u`, `x, y ∈ Set.Icc l u`, `β ≤ 1`, and `β • (u - l) ≤ x - l`, then
`β * F y ≤ F (x ⊓ y)`. -/
theorem IsDRSubmodularOn.mul_le_inf {l u : ι → ℝ} {F : (ι → ℝ) → ℝ}
    (hf : IsDRSubmodularOn (Set.Icc l u) F) (hcont : ContinuousOn F (Set.Icc l u))
    (hnonneg : ∀ z ∈ Set.Icc l u, 0 ≤ F z)
    {x y : ι → ℝ} (hx : x ∈ Set.Icc l u) (hy : y ∈ Set.Icc l u)
    {β : ℝ} (hβ1 : β ≤ 1) (hβ : ∀ i, β * (u i - l i) ≤ x i - l i) :
    β * F y ≤ F (x ⊓ y) := by
  have hinf : x ⊓ y ∈ Set.Icc l u := ⟨le_inf hx.1 hy.1, inf_le_of_left_le hx.2⟩
  rcases le_or_gt β 0 with hβ0 | hβ_pos
  · exact (mul_nonpos_of_nonpos_of_nonneg hβ0 (hnonneg y hy)).trans (hnonneg _ hinf)
  rcases eq_or_lt_of_le hβ1 with rfl | hβ_lt1
  · have hyx : y ≤ x := fun i ↦ by linarith [hβ i, hy.2 i]
    rw [inf_eq_right.mpr hyx, one_mul]
  · have h1β : 0 < 1 - β := sub_pos.mpr hβ_lt1
    let d : ι → ℝ := (1 - β)⁻¹ • (y - x ⊓ y)
    let w : ι → ℝ := y - d
    have hd : 0 ≤ d := fun i ↦
      mul_nonneg (inv_nonneg.mpr h1β.le) (sub_nonneg.mpr (inf_le_right (a := x i) (b := y i)))
    have hw : w ∈ Set.Icc l u := by
      refine ⟨fun i ↦ ?_,
        fun i ↦ by have hdi : 0 ≤ d i := hd i; simp only [w, Pi.sub_apply]; linarith [hy.2 i]⟩
      simp only [w, d, Pi.sub_apply, Pi.smul_apply, Pi.inf_apply, smul_eq_mul]
      rcases le_total (y i) (x i) with hle | hle
      · simp [min_eq_right hle, hy.1 i]
      · rw [min_eq_left hle]
        have h1 : β * y i ≤ β * u i := mul_le_mul_of_nonneg_left (hy.2 i) hβ_pos.le
        have h2 : (1 - β)⁻¹ * ((1 - β) * l i) ≤ (1 - β)⁻¹ * (x i - β * y i) :=
          mul_le_mul_of_nonneg_left (by linarith [hβ i]) (inv_nonneg.mpr h1β.le)
        have h3 : y i - (1 - β)⁻¹ * (y i - x i) = (1 - β)⁻¹ * (x i - β * y i) := by
          field_simp [h1β.ne']; ring
        linarith [inv_mul_cancel_left₀ h1β.ne' (l i)]
    have hwd : w + d = y := sub_add_cancel y d
    have hwβd : w + β • d = x ⊓ y := by
      ext i; simp only [w, d, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [h1β.ne']; ring
    have hconc := hf.le_add_mul_of_mem_Icc hcont hw hd (hwd.symm ▸ hy) ⟨hβ_pos.le, hβ_lt1.le⟩
    rw [hwd, hwβd] at hconc
    linarith [mul_nonneg h1β.le (hnonneg w hw)]

/-- Box meet lower bound on a strict nonempty box (`∀ i, l i < u i`), deducing `β ≤ 1`
automatically. -/
theorem IsDRSubmodularOn.mul_le_inf_of_lt [Nonempty ι] {l u : ι → ℝ}
    (hlu : ∀ i, l i < u i) {F : (ι → ℝ) → ℝ}
    (hf : IsDRSubmodularOn (Set.Icc l u) F) (hcont : ContinuousOn F (Set.Icc l u))
    (hnonneg : ∀ z ∈ Set.Icc l u, 0 ≤ F z)
    {x y : ι → ℝ} (hx : x ∈ Set.Icc l u) (hy : y ∈ Set.Icc l u)
    {β : ℝ} (hβ : ∀ i, β * (u i - l i) ≤ x i - l i) :
    β * F y ≤ F (x ⊓ y) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hpos : 0 < u i₀ - l i₀ := sub_pos.mpr (hlu i₀)
  exact hf.mul_le_inf hcont hnonneg hx hy (by nlinarith [hx.2 i₀, hβ i₀]) hβ

end BoxTheory

/-! ### First- and second-order differential characterizations on boxes -/

section DiffCharacterizations

variable {ι : Type*} [Finite ι] [DecidableEq ι]

/-- **First-order characterization of continuous DR-submodularity**: on a box `Set.Icc l u` with
`∀ i, l i < u i`, a differentiable function `F` is DR-submodular if and only if all of its
coordinate partial derivatives are antitone on `Set.Icc l u`. -/
theorem isDRSubmodularOn_Icc_iff_antitoneOn_fderiv
    {l u : ι → ℝ} (hlu : ∀ i, l i < u i)
    {F : (ι → ℝ) → ℝ} (hdiff : ∀ x ∈ Set.Icc l u, DifferentiableAt ℝ F x) :
    IsDRSubmodularOn (Set.Icc l u) F ↔
      ∀ ⦃x⦄, x ∈ Set.Icc l u → ∀ ⦃y⦄, y ∈ Set.Icc l u → x ≤ y →
        ∀ i, fderiv ℝ F y (Pi.single i 1) ≤ fderiv ℝ F x (Pi.single i 1) := by
  constructor
  · intro hf x hx y hy hxy i
    rcases lt_or_eq_of_le (hy.2 i) with hyi | hyi
    · exact le_of_tendsto_of_tendsto (b := nhdsWithin 0 (Set.Ioi 0))
        (tendsto_single_pos (hdiff y hy)) (tendsto_single_pos (hdiff x hx))
        (Filter.eventually_of_mem (Ioc_mem_nhdsGT (sub_pos.mpr hyi)) fun k hk ↦ by
          have hxk := add_single_mem_Icc hx hk.1.le (by linarith [hxy i, hk.2])
          have hyk := add_single_mem_Icc hy hk.1.le (by linarith [hk.2])
          exact mul_le_mul_of_nonneg_left (hf hx hy hxy i k hk.1.le hxk hyk)
            (inv_nonneg.mpr hk.1.le))
    · rcases lt_or_eq_of_le (hx.2 i) with hxi | hxi
      · exact le_of_tendsto_of_tendsto (b := nhdsWithin 0 (Set.Ioi 0))
          (tendsto_single_neg (hdiff y hy)) (tendsto_single_pos (hdiff x hx))
          (Filter.eventually_of_mem (Ioc_mem_nhdsGT (sub_pos.mpr hxi)) fun k hk ↦ by
            let y' : ι → ℝ := y + Pi.single i (-k)
            have hxy' : x ≤ y' := fun j ↦ by
              by_cases hji : j = i
              · subst hji; simp only [y', Pi.add_apply, Pi.single_eq_same, hyi]; linarith [hk.2]
              · simp only [y', Pi.add_apply, Pi.single_eq_of_ne hji, add_zero]; exact hxy j
            have hy' := add_single_neg_mem_Icc hy hk.1.le (by linarith [hx.1 i, hk.2, hyi])
            have hxk := add_single_mem_Icc hx hk.1.le (by linarith [hk.2])
            have hy'k : y' + Pi.single i k = y := add_single_neg_cancel y i k
            have hstep := hf hx hy' hxy' i k hk.1.le hxk (hy'k.symm ▸ hy)
            rw [hy'k] at hstep
            exact mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hk.1.le))
      · exact le_of_tendsto_of_tendsto (b := nhdsWithin 0 (Set.Ioi 0))
          (tendsto_single_neg (hdiff y hy)) (tendsto_single_neg (hdiff x hx))
          (Filter.eventually_of_mem (Ioc_mem_nhdsGT (sub_pos.mpr (hlu i))) fun k hk ↦ by
            let x' : ι → ℝ := x + Pi.single i (-k)
            let y' : ι → ℝ := y + Pi.single i (-k)
            have hx'y' : x' ≤ y' := fun j ↦ by
              simp only [x', y', Pi.add_apply]; linarith [hxy j]
            have hx' := add_single_neg_mem_Icc hx hk.1.le (by linarith [hk.2, hxi])
            have hy' := add_single_neg_mem_Icc hy hk.1.le (by linarith [hk.2, hyi])
            have hx'k : x' + Pi.single i k = x := add_single_neg_cancel x i k
            have hy'k : y' + Pi.single i k = y := add_single_neg_cancel y i k
            have hstep := hf hx' hy' hx'y' i k hk.1.le (hx'k.symm ▸ hx) (hy'k.symm ▸ hy)
            rw [hx'k, hy'k] at hstep
            exact mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hk.1.le))
  · intro hanti x hx y hy hxy i k hk hxk hyk
    let φ : ℝ → ℝ := fun t ↦ F (x + Pi.single i t) - F (y + Pi.single i t)
    have hxt : ∀ t ∈ Set.Icc (0 : ℝ) k, x + Pi.single i t ∈ Set.Icc l u := fun t ht ↦ by
      have hi := hxk.2 i; simp only [Pi.add_apply, Pi.single_eq_same] at hi
      exact add_single_mem_Icc hx ht.1 (by linarith [ht.2])
    have hyt : ∀ t ∈ Set.Icc (0 : ℝ) k, y + Pi.single i t ∈ Set.Icc l u := fun t ht ↦ by
      have hi := hyk.2 i; simp only [Pi.add_apply, Pi.single_eq_same] at hi
      exact add_single_mem_Icc hy ht.1 (by linarith [ht.2])
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) k,
        HasDerivAt φ (fderiv ℝ F (x + Pi.single i t) (Pi.single i 1) -
          fderiv ℝ F (y + Pi.single i t) (Pi.single i 1)) t := fun t ht ↦
      (hasDerivAt_comp_single (hdiff _ (hxt t ht))).sub
        (hasDerivAt_comp_single (hdiff _ (hyt t ht)))
    have hmono : MonotoneOn φ (Set.Icc (0 : ℝ) k) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 k)
        (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt)
        (fun t ht ↦ sub_nonneg.mpr <| hanti (hxt t (interior_subset ht))
          (hyt t (interior_subset ht)) (fun j ↦ by simp only [Pi.add_apply]; linarith [hxy j]) i)
    have h0k := hmono (Set.left_mem_Icc.mpr hk) (Set.right_mem_Icc.mpr hk) hk
    simp only [φ, Pi.single_zero, add_zero] at h0k
    linarith

private lemma antitoneOn_Icc_iff_fderiv_nonpos {l u : ι → ℝ} (hlu : ∀ j, l j < u j)
    {g : (ι → ℝ) → ℝ} (hg : ∀ x ∈ Set.Icc l u, DifferentiableAt ℝ g x) :
    AntitoneOn g (Set.Icc l u) ↔
      ∀ x ∈ Set.Icc l u, ∀ j : ι, fderiv ℝ g x (Pi.single j 1) ≤ 0 := by
  constructor
  · intro hanti x hx j
    rcases lt_or_eq_of_le (hx.2 j) with hxj | hxj
    · refine le_of_tendsto_pos_ge (sub_pos.mpr hxj) (tendsto_single_pos (hg x hx)) fun k hk ↦ ?_
      have hxk := add_single_mem_Icc hx hk.1.le (by linarith [hk.2])
      have hle : x ≤ x + Pi.single j k := fun m ↦ by
        simp only [Pi.add_apply]; linarith [single_apply_nonneg (i := j) hk.1.le m]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hk.1.le)
        (sub_nonpos.mpr (hanti hx hxk hle))
    · refine le_of_tendsto_pos_ge (sub_pos.mpr (hlu j)) (tendsto_single_neg (hg x hx))
        fun k hk ↦ ?_
      have hxk := add_single_neg_mem_Icc hx hk.1.le (by linarith [hk.2, hxj])
      have hle : x + Pi.single j (-k) ≤ x := fun m ↦ by
        by_cases hmj : m = j
        · subst hmj; simp only [Pi.add_apply, Pi.single_eq_same]; linarith [hk.1]
        · simp [Pi.single_eq_of_ne hmj]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hk.1.le)
        (sub_nonpos.mpr (hanti hxk hx hle))
  · intro hnonpos x hx y hy hxy
    cases nonempty_fintype ι
    let d : ι → ℝ := y - x
    have hd : 0 ≤ d := fun j ↦ sub_nonneg.mpr (hxy j)
    have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • d ∈ Set.Icc l u := fun t ht ↦ by
      refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
      · have hdj : 0 ≤ d j := hd j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith [hx.1 j, mul_nonneg ht.1 hdj]
      · simp only [d, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        have hdj : 0 ≤ y j - x j := hd j
        nlinarith [ht.2, hy.2 j]
    let ψ : ℝ → ℝ := fun t ↦ g (x + t • d)
    have hanti : AntitoneOn ψ (Set.Icc (0 : ℝ) 1) :=
      antitoneOn_Icc_of_hasDerivAt_nonpos
        (fun t ht ↦ hasDerivAt_line (hg _ (hmem t ht)))
        (fun t ht ↦ by
          rw [fderiv_apply_eq_sum_single]
          exact Finset.sum_nonpos fun j _ ↦
            mul_nonpos_of_nonneg_of_nonpos (hd j) (hnonpos _ (hmem t ht) j))
    have h01 := hanti (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
      zero_le_one
    simpa only [ψ, zero_smul, add_zero, one_smul, d, add_sub_cancel] using h01

/-- **Second-order characterization of continuous DR-submodularity**: on a box `Set.Icc l u` with
`∀ i, l i < u i`, a twice-differentiable function `F` is DR-submodular if and only if all second
partial derivatives are nonpositive throughout `Set.Icc l u`. -/
theorem isDRSubmodularOn_Icc_iff_secondPartial_nonpos {l u : ι → ℝ} (hlu : ∀ i, l i < u i)
    {F : (ι → ℝ) → ℝ} (hdiff : ∀ x ∈ Set.Icc l u, DifferentiableAt ℝ F x)
    (hdiff2 : ∀ i, ∀ x ∈ Set.Icc l u,
      DifferentiableAt ℝ (fun z ↦ fderiv ℝ F z (Pi.single i 1)) x) :
    IsDRSubmodularOn (Set.Icc l u) F ↔
      ∀ x ∈ Set.Icc l u, ∀ i j : ι,
        fderiv ℝ (fun z ↦ fderiv ℝ F z (Pi.single i 1)) x (Pi.single j 1) ≤ 0 := by
  rw [isDRSubmodularOn_Icc_iff_antitoneOn_fderiv hlu hdiff]
  constructor
  · intro h x hx i j
    have hanti : AntitoneOn (fun z ↦ fderiv ℝ F z (Pi.single i 1)) (Set.Icc l u) :=
      fun a ha b hb hab ↦ h ha hb hab i
    exact (antitoneOn_Icc_iff_fderiv_nonpos hlu (hdiff2 i)).mp hanti x hx j
  · intro h x hx y hy hxy i
    have hanti : AntitoneOn (fun z ↦ fderiv ℝ F z (Pi.single i 1)) (Set.Icc l u) :=
      (antitoneOn_Icc_iff_fderiv_nonpos hlu (hdiff2 i)).mpr fun z hz j ↦ h z hz i j
    exact hanti hx hy hxy

private lemma offDiag_secondPartial_nonpos_of_isSubmodularOn_Icc {l u : ι → ℝ}
    (hlu : ∀ i, l i < u i) {F : (ι → ℝ) → ℝ}
    (hdiff : ∀ x ∈ Set.Icc l u, DifferentiableAt ℝ F x)
    (hdiff2 : ∀ i, ∀ x ∈ Set.Icc l u,
      DifferentiableAt ℝ (fun z ↦ fderiv ℝ F z (Pi.single i 1)) x)
    (hf : IsSubmodularOn (Set.Icc l u) F) {x : ι → ℝ} (hx : x ∈ Set.Icc l u)
    {i j : ι} (hij : i ≠ j) :
    fderiv ℝ (fun z ↦ fderiv ℝ F z (Pi.single i 1)) x (Pi.single j 1) ≤ 0 := by
  let g : (ι → ℝ) → ℝ := fun z ↦ fderiv ℝ F z (Pi.single i 1)
  let θ : ℝ → ℝ := fun s ↦ g (x + Pi.single j (s - x j))
  have hmem_s : ∀ s ∈ Set.Icc (l j) (u j), x + Pi.single j (s - x j) ∈ Set.Icc l u := by
    intro s hs
    refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
    · by_cases hmj : m = j
      · subst hmj; simp only [Pi.add_apply, Pi.single_eq_same]; linarith [hs.1]
      · simp only [Pi.add_apply, Pi.single_eq_of_ne hmj, add_zero]; exact hx.1 m
    · by_cases hmj : m = j
      · subst hmj; simp only [Pi.add_apply, Pi.single_eq_same]; linarith [hs.2]
      · simp only [Pi.add_apply, Pi.single_eq_of_ne hmj, add_zero]; exact hx.2 m
  have hanti_θ : AntitoneOn θ (Set.Icc (l j) (u j)) := by
    intro s₁ hs₁ s₂ hs₂ hs₁₂
    set y₁ : ι → ℝ := x + Pi.single j (s₁ - x j)
    set y₂ : ι → ℝ := x + Pi.single j (s₂ - x j)
    have hy₁ : y₁ ∈ Set.Icc l u := hmem_s s₁ hs₁
    have hy₂ : y₂ ∈ Set.Icc l u := hmem_s s₂ hs₂
    have hy₁₂ : y₁ ≤ y₂ := fun m ↦ by
      by_cases hmj : m = j
      · subst hmj; simp only [y₁, y₂, Pi.add_apply, Pi.single_eq_same]; linarith
      · simp [y₁, y₂, Pi.single_eq_of_ne hmj]
    have hy₁_i : y₁ i = x i := by simp [y₁, Pi.single_eq_of_ne hij]
    have hy₂_i : y₂ i = x i := by simp [y₂, Pi.single_eq_of_ne hij]
    rcases lt_or_eq_of_le (hx.2 i) with hxi | hxi
    · exact le_of_tendsto_of_tendsto (b := nhdsWithin 0 (Set.Ioi 0))
        (tendsto_single_pos (hdiff y₂ hy₂)) (tendsto_single_pos (hdiff y₁ hy₁))
        (Filter.eventually_of_mem (Ioc_mem_nhdsGT (sub_pos.mpr hxi)) fun k hk ↦ by
          have hp := add_single_mem_Icc hy₁ hk.1.le (by linarith [hy₁_i, hk.2])
          obtain ⟨hsup, hinf⟩ := sup_inf_add_single_of_le hy₁₂ (hy₁_i.trans hy₂_i.symm) hk.1.le
          have hsub := hf hp hy₂
          rw [hsup, hinf] at hsub
          exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hk.1.le))
    · exact le_of_tendsto_of_tendsto (b := nhdsWithin 0 (Set.Ioi 0))
        (tendsto_single_neg (hdiff y₂ hy₂)) (tendsto_single_neg (hdiff y₁ hy₁))
        (Filter.eventually_of_mem (Ioc_mem_nhdsGT (sub_pos.mpr (hlu i))) fun k hk ↦ by
          let z₁ : ι → ℝ := y₁ + Pi.single i (-k)
          let z₂ : ι → ℝ := y₂ + Pi.single i (-k)
          have hz₂ := add_single_neg_mem_Icc hy₂ hk.1.le (by linarith [hy₂_i, hxi, hk.2])
          have hz₁₂ : z₁ ≤ z₂ := fun m ↦ by simp only [z₁, z₂, Pi.add_apply]; linarith [hy₁₂ m]
          have hz_i : z₁ i = z₂ i := by simp [z₁, z₂, hy₁_i, hy₂_i]
          obtain ⟨hsup, hinf⟩ := sup_inf_add_single_of_le hz₁₂ hz_i hk.1.le
          rw [add_single_neg_cancel y₁ i k, add_single_neg_cancel y₂ i k] at hsup
          rw [add_single_neg_cancel y₁ i k] at hinf
          have hsub := hf hy₁ hz₂
          rw [hsup, hinf] at hsub
          exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hk.1.le))
  rcases lt_or_eq_of_le (hx.2 j) with hxj | hxj
  · refine le_of_tendsto_pos_ge (sub_pos.mpr hxj) (tendsto_single_pos (hdiff2 i x hx))
      fun k hk ↦ ?_
    have hθ : θ (x j + k) ≤ θ (x j) := hanti_θ ⟨hx.1 j, hx.2 j⟩
      ⟨by linarith [hx.1 j, hk.1], by linarith [hk.2]⟩ (by linarith [hk.1])
    have hθ0 : θ (x j) = g x := by simp [θ]
    have hθk : θ (x j + k) = g (x + Pi.single j k) := by simp [θ]
    rw [hθ0, hθk] at hθ
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hk.1.le) (sub_nonpos.mpr hθ)
  · refine le_of_tendsto_pos_ge (sub_pos.mpr (hlu j)) (tendsto_single_neg (hdiff2 i x hx))
      fun k hk ↦ ?_
    have hθ : θ (x j) ≤ θ (x j - k) := hanti_θ
      ⟨by linarith [hxj, hk.2], by linarith [hx.2 j, hk.1]⟩
      ⟨hx.1 j, hx.2 j⟩ (by linarith [hk.1])
    have hθ0 : θ (x j) = g x := by simp [θ]
    have hθk : θ (x j - k) = g (x + Pi.single j (-k)) := by
      have hsub_eq : x j - k - x j = -k := by ring
      simp [θ, hsub_eq]
    rw [hθ0, hθk] at hθ
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hk.1.le) (sub_nonpos.mpr hθ)

/-- **Second-order characterization of lattice submodularity on boxes**: on `Set.Icc l u` with
`∀ i, l i < u i`, a twice-differentiable function `F` is submodular on `Set.Icc l u` if and only
if all off-diagonal second partial derivatives (`i ≠ j`) are nonpositive on `Set.Icc l u`. -/
theorem isSubmodularOn_Icc_iff_offDiag_secondPartial_nonpos {l u : ι → ℝ}
    (hlu : ∀ i, l i < u i) {F : (ι → ℝ) → ℝ}
    (hdiff : ∀ x ∈ Set.Icc l u, DifferentiableAt ℝ F x)
    (hdiff2 : ∀ i, ∀ x ∈ Set.Icc l u,
      DifferentiableAt ℝ (fun z ↦ fderiv ℝ F z (Pi.single i 1)) x) :
    IsSubmodularOn (Set.Icc l u) F ↔
      ∀ x ∈ Set.Icc l u, ∀ i j : ι, i ≠ j →
        fderiv ℝ (fun z ↦ fderiv ℝ F z (Pi.single i 1)) x (Pi.single j 1) ≤ 0 := by
  constructor
  · exact fun hf x hx i j hij ↦
      offDiag_secondPartial_nonpos_of_isSubmodularOn_Icc hlu hdiff hdiff2 hf hx hij
  · intro hoff x hx y hy
    let a : ι → ℝ := x ⊓ y
    let d₁ : ι → ℝ := x - a
    let d₂ : ι → ℝ := y - a
    have hd₁ : 0 ≤ d₁ := fun k ↦ sub_nonneg.mpr (inf_le_left (a := x k) (b := y k))
    have hd₂ : 0 ≤ d₂ := fun k ↦ sub_nonneg.mpr (inf_le_right (a := x k) (b := y k))
    have had₁ : a + d₁ = x := add_sub_cancel a x
    have had₂ : a + d₂ = y := add_sub_cancel a y
    have had₁₂ : a + d₁ + d₂ = x ⊔ y := by
      ext k; simp only [a, d₁, d₂, Pi.add_apply, Pi.sub_apply, Pi.inf_apply, Pi.sup_apply]
      rcases le_total (x k) (y k) with h | h
      · simp [min_eq_left h, max_eq_right h]
      · simp [min_eq_right h, max_eq_left h]
    have hdisj : ∀ i j : ι, d₁ i ≠ 0 → d₂ j ≠ 0 → i ≠ j := by
      intro i j hi hj rfl
      rcases min_choice (x i) (y i) with hmin | hmin
      · exact hi (by simp [d₁, a, hmin])
      · exact hj (by simp [d₂, a, hmin])
    have hbox : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        a + t • d₁ + s • d₂ ∈ Set.Icc l u := by
      intro t ht s hs
      refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
      · have ha_l : l k ≤ a k := le_inf (hx.1 k) (hy.1 k)
        have hd₁k : 0 ≤ d₁ k := hd₁ k
        have hd₂k : 0 ≤ d₂ k := hd₂ k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith [mul_nonneg ht.1 hd₁k, mul_nonneg hs.1 hd₂k]
      · have hsup_u : (x ⊔ y) k ≤ u k := max_le (hx.2 k) (hy.2 k)
        have hsum_k := congr_fun had₁₂ k
        have hd₁k : 0 ≤ d₁ k := hd₁ k
        have hd₂k : 0 ≤ d₂ k := hd₂ k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsum_k ⊢
        nlinarith [ht.2, hs.2]
    have hpart_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : ι, d₁ i ≠ 0 →
        fderiv ℝ F (a + t • d₁ + d₂) (Pi.single i 1) ≤
          fderiv ℝ F (a + t • d₁) (Pi.single i 1) := by
      intro t ht i hi
      cases nonempty_fintype ι
      let η : ℝ → ℝ := fun s ↦ fderiv ℝ F (a + t • d₁ + s • d₂) (Pi.single i 1)
      have hη_anti : AntitoneOn η (Set.Icc (0 : ℝ) 1) :=
        antitoneOn_Icc_of_hasDerivAt_nonpos
          (fun s hs ↦ hasDerivAt_line (x := a + t • d₁) (v := d₂) (hdiff2 i _ (hbox t ht s hs)))
          (fun s hs ↦ by
            rw [fderiv_apply_eq_sum_single]
            refine Finset.sum_nonpos fun j _ ↦ ?_
            by_cases hdj : d₂ j = 0
            · simp [hdj]
            · exact mul_nonpos_of_nonneg_of_nonpos (hd₂ j)
                (hoff _ (hbox t ht s hs) i j (hdisj i j hi hdj)))
      have h01 := hη_anti (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
        zero_le_one
      simpa only [η, zero_smul, add_zero, one_smul] using h01
    let ψ : ℝ → ℝ := fun t ↦ F (a + d₂ + t • d₁) - F (a + t • d₁)
    have hψ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt ψ (fderiv ℝ F (a + d₂ + t • d₁) d₁ - fderiv ℝ F (a + t • d₁) d₁) t := by
      intro t ht
      have hmem1 : a + d₂ + t • d₁ ∈ Set.Icc l u := by
        have h := hbox t ht 1 (Set.right_mem_Icc.mpr zero_le_one)
        simpa only [one_smul, add_right_comm a (t • d₁) d₂] using h
      have hmem0 : a + t • d₁ ∈ Set.Icc l u := by
        simpa only [zero_smul, add_zero] using hbox t ht 0 (Set.left_mem_Icc.mpr zero_le_one)
      exact (hasDerivAt_line (x := a + d₂) (v := d₁) (hdiff _ hmem1)).sub
        (hasDerivAt_line (x := a) (v := d₁) (hdiff _ hmem0))
    have hψ_anti : AntitoneOn ψ (Set.Icc (0 : ℝ) 1) := by
      cases nonempty_fintype ι
      exact antitoneOn_Icc_of_hasDerivAt_nonpos hψ_deriv fun t ht ↦ by
        rw [fderiv_apply_eq_sum_single, fderiv_apply_eq_sum_single, ← Finset.sum_sub_distrib]
        refine Finset.sum_nonpos fun i _ ↦ ?_
        rw [← mul_sub, add_right_comm a d₂ (t • d₁)]
        by_cases hdi : d₁ i = 0
        · simp [hdi]
        · exact mul_nonpos_of_nonneg_of_nonpos (hd₁ i) (sub_nonpos.mpr (hpart_le t ht i hdi))
    have h01 := hψ_anti (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
      zero_le_one
    have hyd₁ : y + d₁ = x ⊔ y := by
      calc
        y + d₁ = a + d₂ + d₁ := by rw [had₂]
        _ = x ⊔ y := by rw [add_right_comm a d₂ d₁, had₁₂]
    simp only [ψ, zero_smul, add_zero, one_smul, had₁, had₂, hyd₁, a] at h01
    linarith

end DiffCharacterizations

/-! ### Non-vacuity and strict separation witnesses on `[0, 1]^2` -/

section Witnesses

/-- Non-vacuity witness on `[0, 1]^2`: `G(x) = -(x 0)^2 - x 0 * x 1` is continuous, continuous
DR-submodular, and lattice submodular on `Set.Icc (0 : Fin 2 → ℝ) 1`, with `G 1 < G 0`. -/
theorem exists_isDRSubmodularOn_fin_two :
    ∃ G : (Fin 2 → ℝ) → ℝ,
      Continuous G ∧
      IsDRSubmodularOn (Set.Icc (0 : Fin 2 → ℝ) 1) G ∧
      IsSubmodularOn (Set.Icc (0 : Fin 2 → ℝ) 1) G ∧
      G 1 < G 0 := by
  let G : (Fin 2 → ℝ) → ℝ := fun x ↦ -(x 0) ^ 2 - x 0 * x 1
  have hcont : Continuous G := by unfold G; fun_prop
  have hdr : IsDRSubmodularOn (Set.Icc (0 : Fin 2 → ℝ) 1) G := by
    intro x _ y _ hxy i k hk _ _
    match i with
    | 0 =>
      simp only [G, Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero]
      nlinarith [hxy 0, hxy 1, hk]
    | 1 =>
      simp only [G, Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero]
      nlinarith [hxy 0, hk]
  refine ⟨G, hcont, hdr, hdr.isSubmodularOn_Icc, ?_⟩
  simp only [G, Pi.one_apply, Pi.zero_apply]; norm_num

/-- **Strict separation**: on `Set.Icc (0 : Fin 2 → ℝ) 1`, `F(x) = (x 0)^2 - x 0 * x 1` is
continuous and lattice submodular (`IsSubmodularOn`), yet fails to be continuous DR-submodular
(`¬ IsDRSubmodularOn`). -/
theorem exists_isSubmodularOn_not_isDRSubmodularOn_fin_two :
    ∃ F : (Fin 2 → ℝ) → ℝ,
      Continuous F ∧
      IsSubmodularOn (Set.Icc (0 : Fin 2 → ℝ) 1) F ∧
      ¬ IsDRSubmodularOn (Set.Icc (0 : Fin 2 → ℝ) 1) F := by
  let F : (Fin 2 → ℝ) → ℝ := fun x ↦ (x 0) ^ 2 - x 0 * x 1
  have hcont : Continuous F := by unfold F; fun_prop
  have hsub : IsSubmodularOn (Set.Icc (0 : Fin 2 → ℝ) 1) F := by
    intro x _ y _
    simp only [F, Pi.sup_apply, Pi.inf_apply]
    rcases le_total (x 0) (y 0) with h0 | h0 <;> rcases le_total (x 1) (y 1) with h1 | h1
    · simp only [max_eq_right h0, min_eq_left h0, max_eq_right h1, min_eq_left h1]; nlinarith
    · simp only [max_eq_right h0, min_eq_left h0, max_eq_left h1, min_eq_right h1]; nlinarith
    · simp only [max_eq_left h0, min_eq_right h0, max_eq_right h1, min_eq_left h1]; nlinarith
    · simp only [max_eq_left h0, min_eq_right h0, max_eq_left h1, min_eq_right h1]; nlinarith
  have hnot_dr : ¬ IsDRSubmodularOn (Set.Icc (0 : Fin 2 → ℝ) 1) F := by
    intro hdr
    let x : Fin 2 → ℝ := 0
    let y : Fin 2 → ℝ := Pi.single 0 (1 / 2 : ℝ)
    have hx : x ∈ Set.Icc (0 : Fin 2 → ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hy : y ∈ Set.Icc (0 : Fin 2 → ℝ) 1 := by
      refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
      · match j with
        | 0 => simp [y]
        | 1 => simp [y]
      · match j with
        | 0 => simp [y]; norm_num
        | 1 => simp [y]
    have hxy : x ≤ y := fun j ↦ by
      match j with
      | 0 => simp [x, y]
      | 1 => simp [x, y]
    have hxk : x + Pi.single 0 (1 / 2 : ℝ) ∈ Set.Icc (0 : Fin 2 → ℝ) 1 := by
      simpa only [x, zero_add] using hy
    have hyk : y + Pi.single 0 (1 / 2 : ℝ) ∈ Set.Icc (0 : Fin 2 → ℝ) 1 :=
      add_single_mem_Icc hy (by norm_num) (by simp [y]; norm_num)
    have hbad := hdr hx hy hxy 0 (1 / 2 : ℝ) (by norm_num) hxk hyk
    simp only [F, x, y, Pi.add_apply, Pi.zero_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] at hbad
    norm_num at hbad
  exact ⟨F, hcont, hsub, hnot_dr⟩

end Witnesses

end Optimization
