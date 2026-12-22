module

public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.InnerProductSpace.Defs

import TauCeti.Analysis.InnerProductSpace.CompleteSquare

/-!
# Krasnoselskii Averaged Operators and the Subset Nonexpansive Mapping Hierarchy

This module develops subset fixed-point loci, Krasnoselskii averaged operators, and the subset
nonexpansive mapping hierarchy on real vector, normed, inner product, and strictly convex normed
spaces:

- Subset fixed-point loci `fixedPointsOn C T` ($C \cap \mathrm{Fix}(T)$) and Krasnoselskii averaged
  operators `krasnoselskiiAvg t T` ($T_t(x) = (1 - t) x + t T(x)$), together with their affine
  composition law $(T_t)_s = T_{s t}$, convex-set invariance for $t \in [0, 1]$, and invariance of
  fixed-point sets for $t \ne 0$.
- The subset nonexpansive hierarchy (`IsNonexpansiveOn`, `IsQuasiNonexpansiveOn`,
  `IsStrictlyPseudocontractiveOn`, `IsDemicontractiveOn`, `IsAsymptoticallyRegularOn`), inclusion
  implications, closedness of $C \cap \mathrm{Fix}(T)$ for nonexpansive maps on closed sets,
  antitonicity of Picard residual and fixed-point distance norms, stability under Krasnoselskii
  averaging, and concrete separating witnesses on $[-1, 1] \subseteq \mathbb{R}$.
- The Hilbert-space affine norm-square identity (`norm_combo_sq`, `norm_krasnoselskiiAvg_sub_sq`)
  and exact averaging equivalences identifying $k$-strictly pseudocontractive maps with maps whose
  $(1 - k)$-average is nonexpansive, and $k$-demicontractive maps with maps whose $(1 - k)$-average
  is quasi-nonexpansive.
- Convexity of the subset fixed-point locus $C \cap \mathrm{Fix}(T)$ on convex subsets of strictly
  convex real normed spaces for quasi-nonexpansive maps, nonexpansive maps, and maps admitting a
  nonzero nonexpansive Krasnoselskii average.

## Main declarations

- `fixedPointsOn`, `fixedPointsOn_def`, `mem_fixedPointsOn_iff`, `fixedPointsOn_subset`,
  `fixedPointsOn_univ`
- `krasnoselskiiAvg`, `krasnoselskiiAvg_def`, `krasnoselskiiAvg_apply`, `krasnoselskiiAvg_zero`,
  `krasnoselskiiAvg_one`, `krasnoselskiiAvg_krasnoselskiiAvg`, `krasnoselskiiAvg_sub_self`,
  `krasnoselskiiAvg_sub_krasnoselskiiAvg`, `mapsTo_krasnoselskiiAvg`,
  `iterate_krasnoselskiiAvg_mem`, `isFixedPt_krasnoselskiiAvg_of_isFixedPt`,
  `isFixedPt_krasnoselskiiAvg_iff`, `fixedPoints_krasnoselskiiAvg`,
  `fixedPointsOn_krasnoselskiiAvg`
- `IsNonexpansiveOn`, `isNonexpansiveOn_def`, `isNonexpansiveOn_iff`,
  `IsQuasiNonexpansiveOn`, `isQuasiNonexpansiveOn_def`, `isQuasiNonexpansiveOn_iff`,
  `IsStrictlyPseudocontractiveOn`, `isStrictlyPseudocontractiveOn_def`,
  `isStrictlyPseudocontractiveOn_iff`, `IsDemicontractiveOn`, `isDemicontractiveOn_def`,
  `isDemicontractiveOn_iff`, `IsAsymptoticallyRegularOn`, `isAsymptoticallyRegularOn_def`,
  `isAsymptoticallyRegularOn_iff`
- `IsStrictlyPseudocontractiveOn.mono_const`, `IsDemicontractiveOn.mono_const`,
  `IsNonexpansiveOn.isStrictlyPseudocontractiveOn_zero`,
  `IsNonexpansiveOn.isStrictlyPseudocontractiveOn_of_nonneg`,
  `IsNonexpansiveOn.isQuasiNonexpansiveOn`, `IsQuasiNonexpansiveOn.isDemicontractiveOn_zero`,
  `IsQuasiNonexpansiveOn.isDemicontractiveOn_of_nonneg`,
  `IsStrictlyPseudocontractiveOn.isDemicontractiveOn`, `IsNonexpansiveOn.continuousOn`,
  `IsNonexpansiveOn.isClosed_fixedPointsOn`,
  `IsNonexpansiveOn.antitone_norm_iterate_sub_fixedPt`,
  `IsNonexpansiveOn.antitone_norm_iterate_succ_sub`, `IsNonexpansiveOn.krasnoselskiiAvg`,
  `IsQuasiNonexpansiveOn.krasnoselskiiAvg`, `continuousOn_of_isNonexpansiveOn_krasnoselskiiAvg`
- `mapsTo_neg_Icc`, `isNonexpansiveOn_neg_Icc`, `not_isAsymptoticallyRegularOn_neg_Icc`,
  `fixedPointsOn_neg_Icc`, `isQuasiNonexpansiveOn_neg_Icc`,
  `isStrictlyPseudocontractiveOn_neg_two_mul_Icc`, `isDemicontractiveOn_neg_two_mul_Icc`,
  `not_isNonexpansiveOn_neg_two_mul_Icc`, `not_isDemicontractiveOn_two_mul_Icc`,
  `not_isStrictlyPseudocontractiveOn_two_mul_Icc`, `not_isQuasiNonexpansiveOn_two_mul_Icc`,
  `isAsymptoticallyRegularOn_half_mul_Icc`
- `norm_combo_sq`, `norm_krasnoselskiiAvg_sub_sq`, `norm_krasnoselskiiAvg_sub_fixedPt_sq`,
  `isStrictlyPseudocontractiveOn_iff_isNonexpansiveOn_krasnoselskiiAvg`,
  `IsStrictlyPseudocontractiveOn.isNonexpansiveOn_krasnoselskiiAvg`,
  `exists_isStrictlyPseudocontractiveOn_Ico_iff`,
  `isDemicontractiveOn_iff_isQuasiNonexpansiveOn_krasnoselskiiAvg`,
  `IsDemicontractiveOn.isQuasiNonexpansiveOn_krasnoselskiiAvg`,
  `exists_isDemicontractiveOn_Ico_iff`
- `convex_fixedPointsOn_of_norm_sub_le`, `IsQuasiNonexpansiveOn.convex_fixedPointsOn`,
  `IsNonexpansiveOn.convex_fixedPointsOn`,
  `convex_fixedPointsOn_of_isNonexpansiveOn_krasnoselskiiAvg`

## References

* Issa Mohamadi, *The first common fixed point theorem for commutative set-valued mappings*,
  arXiv:1707.06098 (2018) (source licensed under CC0 1.0).
-/

@[expose] public section

section FixedPointsOn

variable {E : Type*}

/-- The set of fixed points of a self-map $T : E \to E$ belonging to $C \subseteq E$, defined as
$C \cap \mathrm{Fix}(T) = \{x \in C \mid T(x) = x\}$. -/
def fixedPointsOn (C : Set E) (T : E → E) : Set E := C ∩ Function.fixedPoints T

/-- Definitional equality for `fixedPointsOn`. -/
theorem fixedPointsOn_def (C : Set E) (T : E → E) :
    fixedPointsOn C T = C ∩ Function.fixedPoints T := rfl

/-- Membership characterization of `fixedPointsOn`: $x \in C \cap \mathrm{Fix}(T)$ if and only if
$x \in C$ and $T(x) = x$. -/
@[simp, grind =]
theorem mem_fixedPointsOn_iff {C : Set E} {T : E → E} {x : E} :
    x ∈ fixedPointsOn C T ↔ x ∈ C ∧ Function.IsFixedPt T x := Iff.rfl

/-- The subset fixed-point locus $C \cap \mathrm{Fix}(T)$ is contained in $C$. -/
theorem fixedPointsOn_subset (C : Set E) (T : E → E) : fixedPointsOn C T ⊆ C :=
  Set.inter_subset_left

/-- On the ambient set $E$, the subset fixed-point locus coincides with $\mathrm{Fix}(T)$. -/
@[simp]
theorem fixedPointsOn_univ (T : E → E) : fixedPointsOn Set.univ T = Function.fixedPoints T :=
  Set.univ_inter _

end FixedPointsOn

section KrasnoselskiiAvg

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The Krasnoselskii averaged operator $T_t : E \to E$ of $T : E \to E$ with scalar weight
$t \in \mathbb{R}$, given by $T_t(x) = (1 - t) x + t T(x)$. -/
def krasnoselskiiAvg (t : ℝ) (T : E → E) (x : E) : E := (1 - t) • x + t • T x

/-- Definitional equality for `krasnoselskiiAvg`. -/
theorem krasnoselskiiAvg_def (t : ℝ) (T : E → E) :
    krasnoselskiiAvg t T = fun x ↦ (1 - t) • x + t • T x := rfl

/-- Pointwise evaluation formula for the Krasnoselskii averaged operator
$T_t(x) = (1 - t) x + t T(x)$. -/
@[simp, grind =]
theorem krasnoselskiiAvg_apply (t : ℝ) (T : E → E) (x : E) :
    krasnoselskiiAvg t T x = (1 - t) • x + t • T x := rfl

/-- At weight $t = 0$, the Krasnoselskii averaged operator reduces to the identity map. -/
@[simp]
theorem krasnoselskiiAvg_zero (T : E → E) : krasnoselskiiAvg 0 T = id := by ext x; simp

/-- At weight $t = 1$, the Krasnoselskii averaged operator coincides with $T$. -/
@[simp]
theorem krasnoselskiiAvg_one (T : E → E) : krasnoselskiiAvg 1 T = T := by ext x; simp

/-- Iterated Krasnoselskii averaging composes multiplicatively: $(T_t)_s = T_{s t}$. -/
@[simp]
theorem krasnoselskiiAvg_krasnoselskiiAvg (s t : ℝ) (T : E → E) :
    krasnoselskiiAvg s (krasnoselskiiAvg t T) = krasnoselskiiAvg (s * t) T := by
  ext x; simp only [krasnoselskiiAvg_apply]; module

/-- Displacement identity $T_t(x) - x = t (T(x) - x)$ for the Krasnoselskii averaged operator. -/
theorem krasnoselskiiAvg_sub_self (t : ℝ) (T : E → E) (x : E) :
    krasnoselskiiAvg t T x - x = t • (T x - x) := by
  rw [krasnoselskiiAvg_apply, sub_smul, one_smul, smul_sub]; abel

/-- Difference expansion $T_t(x) - T_t(y) = (1 - t)(x - y) + t(T(x) - T(y))$. -/
theorem krasnoselskiiAvg_sub_krasnoselskiiAvg (t : ℝ) (T : E → E) (x y : E) :
    krasnoselskiiAvg t T x - krasnoselskiiAvg t T y = (1 - t) • (x - y) + t • (T x - T y) := by
  simp only [krasnoselskiiAvg_apply, smul_sub]; abel

/-- If $C$ is convex, $T(C) \subseteq C$, and $t \in [0, 1]$, then $T_t(C) \subseteq C$. -/
theorem mapsTo_krasnoselskiiAvg {C : Set E} (hC : Convex ℝ C) {T : E → E} (hT : Set.MapsTo T C C)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : Set.MapsTo (krasnoselskiiAvg t T) C C :=
  fun _ hx ↦ hC hx (hT hx) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

/-- Every Picard iterate $T_t^n(x_0)$ remains in a convex $T$-invariant set $C$ when $x_0 \in C$
and $t \in [0, 1]$. -/
theorem iterate_krasnoselskiiAvg_mem {C : Set E} (hC : Convex ℝ C) {T : E → E}
    (hT : Set.MapsTo T C C) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {x₀ : E} (hx₀ : x₀ ∈ C)
    (n : ℕ) : (krasnoselskiiAvg t T)^[n] x₀ ∈ C :=
  (mapsTo_krasnoselskiiAvg hC hT ht).iterate n hx₀

/-- Every fixed point of $T$ is fixed by $T_t$ for arbitrary $t \in \mathbb{R}$. -/
theorem isFixedPt_krasnoselskiiAvg_of_isFixedPt {T : E → E} {x : E} (hx : Function.IsFixedPt T x)
    (t : ℝ) : Function.IsFixedPt (krasnoselskiiAvg t T) x := by
  simp only [Function.IsFixedPt, krasnoselskiiAvg_apply, hx.eq, ← add_smul, sub_add_cancel,
    one_smul]

/-- For every $t \ne 0$, $x$ is fixed by $T_t$ if and only if $x$ is fixed by $T$. -/
theorem isFixedPt_krasnoselskiiAvg_iff {t : ℝ} (ht : t ≠ 0) {T : E → E} {x : E} :
    Function.IsFixedPt (krasnoselskiiAvg t T) x ↔ Function.IsFixedPt T x := by
  refine ⟨fun h ↦ ?_, fun h ↦ isFixedPt_krasnoselskiiAvg_of_isFixedPt h t⟩
  have hsub : krasnoselskiiAvg t T x - x = 0 := sub_eq_zero.mpr h.eq
  rw [krasnoselskiiAvg_sub_self, smul_eq_zero] at hsub
  exact sub_eq_zero.mp (hsub.resolve_left ht)

/-- For every $t \ne 0$, the global fixed-point set of $T_t$ coincides with that of $T$. -/
theorem fixedPoints_krasnoselskiiAvg {t : ℝ} (ht : t ≠ 0) (T : E → E) :
    Function.fixedPoints (krasnoselskiiAvg t T) = Function.fixedPoints T := by
  ext x; exact isFixedPt_krasnoselskiiAvg_iff ht

/-- For every $t \ne 0$, the subset fixed-point locus of $T_t$ on $C$ coincides with that of $T$. -/
theorem fixedPointsOn_krasnoselskiiAvg {t : ℝ} (ht : t ≠ 0) (C : Set E) (T : E → E) :
    fixedPointsOn C (krasnoselskiiAvg t T) = fixedPointsOn C T := by
  rw [fixedPointsOn_def, fixedPointsOn_def, fixedPoints_krasnoselskiiAvg ht]

end KrasnoselskiiAvg

section NonexpansiveHierarchy

variable {E : Type*} [NormedAddCommGroup E]

/-- A map $T : E \to E$ is nonexpansive on $C \subseteq E$ if $\|T(x) - T(y)\| \le \|x - y\|$ for
all $x, y \in C$. -/
def IsNonexpansiveOn (C : Set E) (T : E → E) : Prop :=
  ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ‖T x - T y‖ ≤ ‖x - y‖

/-- Definitional equality for `IsNonexpansiveOn`. -/
theorem isNonexpansiveOn_def (C : Set E) (T : E → E) :
    IsNonexpansiveOn C T = (∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ‖T x - T y‖ ≤ ‖x - y‖) := rfl

/-- Unfolding equivalence for nonexpansiveness `IsNonexpansiveOn`. -/
@[simp, grind =]
theorem isNonexpansiveOn_iff {C : Set E} {T : E → E} :
    IsNonexpansiveOn C T ↔ ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ‖T x - T y‖ ≤ ‖x - y‖ := Iff.rfl

/-- A map $T : E \to E$ is quasi-nonexpansive on $C \subseteq E$ if $C \cap \mathrm{Fix}(T)$ is
nonempty and $\|T(x) - p\| \le \|x - p\|$ for all $x \in C$ and $p \in C \cap \mathrm{Fix}(T)$. -/
def IsQuasiNonexpansiveOn (C : Set E) (T : E → E) : Prop :=
  (fixedPointsOn C T).Nonempty ∧
    ∀ ⦃x⦄, x ∈ C → ∀ ⦃p⦄, p ∈ fixedPointsOn C T → ‖T x - p‖ ≤ ‖x - p‖

/-- Definitional equality for `IsQuasiNonexpansiveOn`. -/
theorem isQuasiNonexpansiveOn_def (C : Set E) (T : E → E) :
    IsQuasiNonexpansiveOn C T = ((fixedPointsOn C T).Nonempty ∧
      ∀ ⦃x⦄, x ∈ C → ∀ ⦃p⦄, p ∈ fixedPointsOn C T → ‖T x - p‖ ≤ ‖x - p‖) := rfl

/-- Unfolding equivalence for quasi-nonexpansiveness `IsQuasiNonexpansiveOn`. -/
@[simp, grind =]
theorem isQuasiNonexpansiveOn_iff {C : Set E} {T : E → E} :
    IsQuasiNonexpansiveOn C T ↔ (fixedPointsOn C T).Nonempty ∧
      ∀ ⦃x⦄, x ∈ C → ∀ ⦃p⦄, p ∈ fixedPointsOn C T → ‖T x - p‖ ≤ ‖x - p‖ := Iff.rfl

/-- A map $T : E \to E$ is $k$-strictly pseudocontractive on $C \subseteq E$ if $k < 1$ and
$\|T(x) - T(y)\|^2 \le \|x - y\|^2 + k \|(x - y) - (T(x) - T(y))\|^2$ for all $x, y \in C$. -/
def IsStrictlyPseudocontractiveOn (C : Set E) (k : ℝ) (T : E → E) : Prop :=
  k < 1 ∧ ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C →
    ‖T x - T y‖ ^ 2 ≤ ‖x - y‖ ^ 2 + k * ‖(x - y) - (T x - T y)‖ ^ 2

/-- Definitional equality for `IsStrictlyPseudocontractiveOn`. -/
theorem isStrictlyPseudocontractiveOn_def (C : Set E) (k : ℝ) (T : E → E) :
    IsStrictlyPseudocontractiveOn C k T = (k < 1 ∧ ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C →
      ‖T x - T y‖ ^ 2 ≤ ‖x - y‖ ^ 2 + k * ‖(x - y) - (T x - T y)‖ ^ 2) := rfl

/-- Unfolding equivalence for $k$-strict pseudocontractivity `IsStrictlyPseudocontractiveOn`. -/
@[simp, grind =]
theorem isStrictlyPseudocontractiveOn_iff {C : Set E} {k : ℝ} {T : E → E} :
    IsStrictlyPseudocontractiveOn C k T ↔ k < 1 ∧ ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C →
      ‖T x - T y‖ ^ 2 ≤ ‖x - y‖ ^ 2 + k * ‖(x - y) - (T x - T y)‖ ^ 2 := Iff.rfl

/-- A map $T : E \to E$ is $k$-demicontractive on $C \subseteq E$ if $C \cap \mathrm{Fix}(T)$ is
nonempty, $k < 1$, and $\|T(x) - p\|^2 \le \|x - p\|^2 + k \|x - T(x)\|^2$ for all $x \in C$ and
$p \in C \cap \mathrm{Fix}(T)$. -/
def IsDemicontractiveOn (C : Set E) (k : ℝ) (T : E → E) : Prop :=
  (fixedPointsOn C T).Nonempty ∧ k < 1 ∧
    ∀ ⦃x⦄, x ∈ C → ∀ ⦃p⦄, p ∈ fixedPointsOn C T → ‖T x - p‖ ^ 2 ≤ ‖x - p‖ ^ 2 + k * ‖x - T x‖ ^ 2

/-- Definitional equality for `IsDemicontractiveOn`. -/
theorem isDemicontractiveOn_def (C : Set E) (k : ℝ) (T : E → E) :
    IsDemicontractiveOn C k T = ((fixedPointsOn C T).Nonempty ∧ k < 1 ∧
      ∀ ⦃x⦄, x ∈ C → ∀ ⦃p⦄, p ∈ fixedPointsOn C T →
        ‖T x - p‖ ^ 2 ≤ ‖x - p‖ ^ 2 + k * ‖x - T x‖ ^ 2) := rfl

/-- Unfolding equivalence for $k$-demicontractivity `IsDemicontractiveOn`. -/
@[simp, grind =]
theorem isDemicontractiveOn_iff {C : Set E} {k : ℝ} {T : E → E} :
    IsDemicontractiveOn C k T ↔ (fixedPointsOn C T).Nonempty ∧ k < 1 ∧
      ∀ ⦃x⦄, x ∈ C → ∀ ⦃p⦄, p ∈ fixedPointsOn C T →
        ‖T x - p‖ ^ 2 ≤ ‖x - p‖ ^ 2 + k * ‖x - T x‖ ^ 2 := Iff.rfl

/-- A map $T : E \to E$ is asymptotically regular on $C \subseteq E$ if for every $x \in C$,
$\|T^{n + 1}(x) - T^n(x)\| \to 0$ as $n \to \infty$. -/
def IsAsymptoticallyRegularOn (C : Set E) (T : E → E) : Prop :=
  ∀ x ∈ C, Filter.Tendsto (fun n ↦ ‖T^[n + 1] x - T^[n] x‖) Filter.atTop (nhds 0)

/-- Definitional equality for `IsAsymptoticallyRegularOn`. -/
theorem isAsymptoticallyRegularOn_def (C : Set E) (T : E → E) :
    IsAsymptoticallyRegularOn C T =
      (∀ x ∈ C, Filter.Tendsto (fun n ↦ ‖T^[n + 1] x - T^[n] x‖) Filter.atTop (nhds 0)) := rfl

/-- Unfolding equivalence for asymptotic regularity `IsAsymptoticallyRegularOn`. -/
@[simp, grind =]
theorem isAsymptoticallyRegularOn_iff {C : Set E} {T : E → E} :
    IsAsymptoticallyRegularOn C T ↔
      ∀ x ∈ C, Filter.Tendsto (fun n ↦ ‖T^[n + 1] x - T^[n] x‖) Filter.atTop (nhds 0) := Iff.rfl

/-- Monotonicity of $k$-strict pseudocontractivity in $k_1 \le k_2 < 1$. -/
theorem IsStrictlyPseudocontractiveOn.mono_const {C : Set E} {k₁ k₂ : ℝ} {T : E → E}
    (hT : IsStrictlyPseudocontractiveOn C k₁ T) (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ < 1) :
    IsStrictlyPseudocontractiveOn C k₂ T :=
  ⟨hk₂, fun x hx y hy ↦ (hT.2 hx hy).trans (by nlinarith [sq_nonneg ‖(x - y) - (T x - T y)‖])⟩

/-- Monotonicity of $k$-demicontractivity in $k_1 \le k_2 < 1$. -/
theorem IsDemicontractiveOn.mono_const {C : Set E} {k₁ k₂ : ℝ} {T : E → E}
    (hT : IsDemicontractiveOn C k₁ T) (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ < 1) :
    IsDemicontractiveOn C k₂ T :=
  ⟨hT.1, hk₂, fun x hx p hp ↦ (hT.2.2 hx hp).trans (by nlinarith [sq_nonneg ‖x - T x‖])⟩

/-- Every map that is nonexpansive on $C$ is $0$-strictly pseudocontractive on $C$. -/
theorem IsNonexpansiveOn.isStrictlyPseudocontractiveOn_zero {C : Set E} {T : E → E}
    (hT : IsNonexpansiveOn C T) : IsStrictlyPseudocontractiveOn C 0 T :=
  ⟨zero_lt_one, fun _ hx _ hy ↦ by simpa using pow_le_pow_left₀ (norm_nonneg _) (hT hx hy) 2⟩

/-- Every nonexpansive map on $C$ is $k$-strictly pseudocontractive for any $0 \le k < 1$. -/
theorem IsNonexpansiveOn.isStrictlyPseudocontractiveOn_of_nonneg {C : Set E} {k : ℝ} {T : E → E}
    (hT : IsNonexpansiveOn C T) (hk₀ : 0 ≤ k) (hk₁ : k < 1) :
    IsStrictlyPseudocontractiveOn C k T :=
  hT.isStrictlyPseudocontractiveOn_zero.mono_const hk₀ hk₁

/-- Every nonexpansive map on $C$ with a fixed point in $C$ is quasi-nonexpansive on $C$. -/
theorem IsNonexpansiveOn.isQuasiNonexpansiveOn {C : Set E} {T : E → E}
    (hT : IsNonexpansiveOn C T) (hF : (fixedPointsOn C T).Nonempty) :
    IsQuasiNonexpansiveOn C T :=
  ⟨hF, fun _ hx _ hp ↦ by simpa [hp.2.eq] using hT hx hp.1⟩

/-- Every quasi-nonexpansive map on $C$ is $0$-demicontractive on $C$. -/
theorem IsQuasiNonexpansiveOn.isDemicontractiveOn_zero {C : Set E} {T : E → E}
    (hT : IsQuasiNonexpansiveOn C T) : IsDemicontractiveOn C 0 T :=
  ⟨hT.1, zero_lt_one, fun _ hx _ hp ↦ by
    simpa using pow_le_pow_left₀ (norm_nonneg _) (hT.2 hx hp) 2⟩

/-- Every quasi-nonexpansive map on $C$ is $k$-demicontractive on $C$ for any $0 \le k < 1$. -/
theorem IsQuasiNonexpansiveOn.isDemicontractiveOn_of_nonneg {C : Set E} {k : ℝ} {T : E → E}
    (hT : IsQuasiNonexpansiveOn C T) (hk₀ : 0 ≤ k) (hk₁ : k < 1) :
    IsDemicontractiveOn C k T :=
  hT.isDemicontractiveOn_zero.mono_const hk₀ hk₁

/-- Every $k$-strictly pseudocontractive map on $C$ with a fixed point in $C$ is
$k$-demicontractive on $C$. -/
theorem IsStrictlyPseudocontractiveOn.isDemicontractiveOn {C : Set E} {k : ℝ} {T : E → E}
    (hT : IsStrictlyPseudocontractiveOn C k T) (hF : (fixedPointsOn C T).Nonempty) :
    IsDemicontractiveOn C k T := by
  refine ⟨hF, hT.1, fun x hx p hp ↦ ?_⟩
  have h := hT.2 hx hp.1; rwa [hp.2.eq, sub_sub_sub_cancel_right] at h

/-- Every map that is nonexpansive on $C$ is continuous on $C$. -/
theorem IsNonexpansiveOn.continuousOn {C : Set E} {T : E → E} (hT : IsNonexpansiveOn C T) :
    ContinuousOn T C :=
  (lipschitzOnWith_iff_dist_le_mul.mpr fun _ hx _ hy ↦ by
    simpa [dist_eq_norm] using hT hx hy : LipschitzOnWith 1 T C).continuousOn

/-- If $C \subseteq E$ is closed and $T$ is nonexpansive on $C$, then $C \cap \mathrm{Fix}(T)$ is
closed in $E$. -/
theorem IsNonexpansiveOn.isClosed_fixedPointsOn {C : Set E} {T : E → E}
    (hT : IsNonexpansiveOn C T) (hC : IsClosed C) : IsClosed (fixedPointsOn C T) := by
  have heq : fixedPointsOn C T = C ∩ (fun x ↦ T x - x) ⁻¹' {(0 : E)} := by
    ext x; simp [sub_eq_zero, Function.IsFixedPt]
  rw [heq]
  exact (hT.continuousOn.sub continuousOn_id).preimage_isClosed_of_isClosed hC isClosed_singleton

/-- Along any $C$-invariant Picard orbit of a nonexpansive map on $C$, the distance
$\|T^n(x) - p\|$ to any fixed point $p \in C \cap \mathrm{Fix}(T)$ is antitone in $n$. -/
theorem IsNonexpansiveOn.antitone_norm_iterate_sub_fixedPt {C : Set E} {T : E → E}
    (hT : IsNonexpansiveOn C T) (hMaps : Set.MapsTo T C C) {x : E} (hx : x ∈ C) {p : E}
    (hp : p ∈ fixedPointsOn C T) : Antitone (fun n ↦ ‖T^[n] x - p‖) :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [Function.iterate_succ_apply']
    exact (hT.isQuasiNonexpansiveOn ⟨p, hp⟩).2 (hMaps.iterate n hx) hp

/-- Consecutive displacement norms $\|T^{n + 1}(x) - T^n(x)\|$ of a nonexpansive self-map on $C$
are antitone in $n$. -/
theorem IsNonexpansiveOn.antitone_norm_iterate_succ_sub {C : Set E} {T : E → E}
    (hT : IsNonexpansiveOn C T) (hMaps : Set.MapsTo T C C) {x : E} (hx : x ∈ C) :
    Antitone (fun n ↦ ‖T^[n + 1] x - T^[n] x‖) :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [Function.iterate_succ_apply' T (n + 1)]
    nth_rw 2 [Function.iterate_succ_apply' T n]
    exact hT (hMaps.iterate (n + 1) hx) (hMaps.iterate n hx)

end NonexpansiveHierarchy

section NonexpansiveAveraged

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_combo_le_left {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {u v : E} (h : ‖v‖ ≤ ‖u‖) :
    ‖(1 - t) • u + t • v‖ ≤ ‖u‖ := by
  rw [← mem_closedBall_zero_iff]
  exact convex_closedBall 0 ‖u‖ (mem_closedBall_zero_iff.mpr le_rfl)
    (mem_closedBall_zero_iff.mpr h) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

/-- If $T$ is nonexpansive on $C$ and $t \in [0, 1]$, then $T_t$ is nonexpansive on $C$. -/
theorem IsNonexpansiveOn.krasnoselskiiAvg {C : Set E} {T : E → E} (hT : IsNonexpansiveOn C T)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : IsNonexpansiveOn C (_root_.krasnoselskiiAvg t T) := by
  intro x hx y hy; rw [krasnoselskiiAvg_sub_krasnoselskiiAvg]
  exact norm_combo_le_left ht (hT hx hy)

/-- If $T$ is quasi-nonexpansive on $C$ and $t \in (0, 1]$, then $T_t$ is quasi-nonexpansive on
$C$. -/
theorem IsQuasiNonexpansiveOn.krasnoselskiiAvg {C : Set E} {T : E → E}
    (hT : IsQuasiNonexpansiveOn C T) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    IsQuasiNonexpansiveOn C (_root_.krasnoselskiiAvg t T) := by
  have ht0 : t ≠ 0 := ht.1.ne'
  refine ⟨by rw [fixedPointsOn_krasnoselskiiAvg ht0]; exact hT.1, fun x hx p hp ↦ ?_⟩
  rw [fixedPointsOn_krasnoselskiiAvg ht0] at hp
  have hfp : _root_.krasnoselskiiAvg t T p = p :=
    (isFixedPt_krasnoselskiiAvg_of_isFixedPt hp.2 t).eq
  nth_rw 1 [← hfp]; rw [krasnoselskiiAvg_sub_krasnoselskiiAvg, hp.2.eq]
  exact norm_combo_le_left ⟨ht.1.le, ht.2⟩ (hT.2 hx hp)

/-- If $T_t$ is nonexpansive on $C$ for some $t \ne 0$, then $T$ is continuous on $C$. -/
theorem continuousOn_of_isNonexpansiveOn_krasnoselskiiAvg {C : Set E} {T : E → E} {t : ℝ}
    (ht : t ≠ 0) (hT : IsNonexpansiveOn C (krasnoselskiiAvg t T)) : ContinuousOn T C := by
  have hcont : ContinuousOn (fun x ↦ t⁻¹ • (krasnoselskiiAvg t T x - (1 - t) • x)) C :=
    (hT.continuousOn.sub (continuousOn_const.smul continuousOn_id)).const_smul t⁻¹
  refine hcont.congr fun x _ ↦ by
    dsimp only; rw [krasnoselskiiAvg_apply, add_sub_cancel_left, inv_smul_smul₀ ht]

end NonexpansiveAveraged

section NonexpansiveExamples

/-- The reflection $x \mapsto -x$ maps $[-1, 1] \subseteq \mathbb{R}$ into itself. -/
theorem mapsTo_neg_Icc : Set.MapsTo (fun x : ℝ ↦ -x) (Set.Icc (-1) 1) (Set.Icc (-1) 1) :=
  fun _ hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- The reflection $x \mapsto -x$ is nonexpansive on $[-1, 1] \subseteq \mathbb{R}$. -/
theorem isNonexpansiveOn_neg_Icc : IsNonexpansiveOn (Set.Icc (-1 : ℝ) 1) (fun x ↦ -x) := by
  intro x _ y _; rw [neg_sub_neg, norm_sub_rev]

/-- The reflection $x \mapsto -x$ on $[-1, 1] \subseteq \mathbb{R}$ is not asymptotically regular,
since its consecutive iterates at $x = 1$ remain at constant distance $2$. -/
theorem not_isAsymptoticallyRegularOn_neg_Icc :
    ¬ IsAsymptoticallyRegularOn (Set.Icc (-1 : ℝ) 1) (fun x ↦ -x) := by
  intro hreg
  have hstep : ∀ n : ℕ, ‖(fun x : ℝ ↦ -x)^[n + 1] 1 - (fun x : ℝ ↦ -x)^[n] 1‖ = 2 := fun n ↦ by
    induction n with
    | zero => norm_num
    | succ k ih =>
      rw [Function.iterate_succ_apply' _ (k + 1)]
      nth_rw 2 [Function.iterate_succ_apply' _ k]
      rw [neg_sub_neg, norm_sub_rev]
      exact ih
  have htend := hreg 1 (by norm_num)
  simp only [hstep] at htend
  have h20 : (2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds htend
  norm_num at h20

/-- The fixed-point locus of $x \mapsto -x$ on $[-1, 1] \subseteq \mathbb{R}$ is $\{0\}$. -/
theorem fixedPointsOn_neg_Icc : fixedPointsOn (Set.Icc (-1 : ℝ) 1) (fun x ↦ -x) = {0} := by
  ext x; simp only [mem_fixedPointsOn_iff, Set.mem_Icc, Function.IsFixedPt, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, hx⟩ ↦ by linarith, fun h ↦ by subst h; norm_num⟩

/-- The reflection $x \mapsto -x$ is quasi-nonexpansive on $[-1, 1] \subseteq \mathbb{R}$. -/
theorem isQuasiNonexpansiveOn_neg_Icc :
    IsQuasiNonexpansiveOn (Set.Icc (-1 : ℝ) 1) (fun x ↦ -x) :=
  isNonexpansiveOn_neg_Icc.isQuasiNonexpansiveOn ⟨0, by rw [fixedPointsOn_neg_Icc]; rfl⟩

/-- The scaling $x \mapsto -2 x$ is $\frac{1}{3}$-strictly pseudocontractive on $[-1, 1]$. -/
theorem isStrictlyPseudocontractiveOn_neg_two_mul_Icc :
    IsStrictlyPseudocontractiveOn (Set.Icc (-1 : ℝ) 1) (1 / 3) (fun x ↦ -2 * x) := by
  refine ⟨by norm_num, fun x _ y _ ↦ ?_⟩
  simp only [Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg (x - y)]

/-- The scaling $x \mapsto -2 x$ is $\frac{1}{3}$-demicontractive on $[-1, 1]$. -/
theorem isDemicontractiveOn_neg_two_mul_Icc :
    IsDemicontractiveOn (Set.Icc (-1 : ℝ) 1) (1 / 3) (fun x ↦ -2 * x) :=
  isStrictlyPseudocontractiveOn_neg_two_mul_Icc.isDemicontractiveOn
    ⟨0, ⟨by norm_num, by simp [Function.IsFixedPt]⟩⟩

/-- The scaling $x \mapsto -2 x$ is not nonexpansive on $[-1, 1]$. -/
theorem not_isNonexpansiveOn_neg_two_mul_Icc :
    ¬ IsNonexpansiveOn (Set.Icc (-1 : ℝ) 1) (fun x ↦ -2 * x) := fun h ↦ by
  have h10 := h (by norm_num : (1 : ℝ) ∈ Set.Icc (-1) 1) (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1)
  norm_num at h10

/-- The dilation $x \mapsto 2 x$ is not $k$-demicontractive on $[-1, 1]$ for any
$k \in \mathbb{R}$. -/
theorem not_isDemicontractiveOn_two_mul_Icc (k : ℝ) :
    ¬ IsDemicontractiveOn (Set.Icc (-1 : ℝ) 1) k (fun x ↦ 2 * x) := by
  rintro ⟨⟨p, hpC, hpf⟩, hk, hdemi⟩
  have hp0 : p = 0 := by have hp2 : 2 * p = p := hpf.eq; linarith
  have h1 := hdemi (by norm_num : (1 : ℝ) ∈ Set.Icc (-1) 1) ⟨hpC, hpf⟩
  subst hp0; simp only [Real.norm_eq_abs, sq_abs] at h1; linarith

/-- The dilation $x \mapsto 2 x$ is not $k$-strictly pseudocontractive on $[-1, 1]$ for any
$k \in \mathbb{R}$. -/
theorem not_isStrictlyPseudocontractiveOn_two_mul_Icc (k : ℝ) :
    ¬ IsStrictlyPseudocontractiveOn (Set.Icc (-1 : ℝ) 1) k (fun x ↦ 2 * x) := fun hspc ↦
  not_isDemicontractiveOn_two_mul_Icc k
    (hspc.isDemicontractiveOn ⟨0, ⟨by norm_num, by simp [Function.IsFixedPt]⟩⟩)

/-- The dilation $x \mapsto 2 x$ is not quasi-nonexpansive on $[-1, 1]$. -/
theorem not_isQuasiNonexpansiveOn_two_mul_Icc :
    ¬ IsQuasiNonexpansiveOn (Set.Icc (-1 : ℝ) 1) (fun x ↦ 2 * x) :=
  fun hqne ↦ not_isDemicontractiveOn_two_mul_Icc 0 hqne.isDemicontractiveOn_zero

/-- The contraction $x \mapsto \frac{1}{2} x$ is asymptotically regular on $[-1, 1]$. -/
theorem isAsymptoticallyRegularOn_half_mul_Icc :
    IsAsymptoticallyRegularOn (Set.Icc (-1 : ℝ) 1) (fun x ↦ (1 / 2 : ℝ) * x) := by
  intro x _
  have hiter : ∀ n : ℕ, (fun y : ℝ ↦ (1 / 2 : ℝ) * y)^[n] x = (1 / 2 : ℝ) ^ n * x := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', ih]; ring
  have hnorm : (fun n : ℕ ↦ ‖(fun y : ℝ ↦ (1 / 2 : ℝ) * y)^[n + 1] x -
      (fun y : ℝ ↦ (1 / 2 : ℝ) * y)^[n] x‖) = fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * |x| := by
    ext n; rw [hiter (n + 1), hiter n, Real.norm_eq_abs]
    have hsub : (1 / 2 : ℝ) ^ (n + 1) * x - (1 / 2 : ℝ) ^ n * x =
        -((1 / 2 : ℝ) ^ (n + 1) * x) := by ring
    rw [hsub, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
  rw [hnorm]
  have hpow : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
      (Filter.tendsto_add_atTop_nat 1)
  simpa using hpow.mul_const |x|

end NonexpansiveExamples

section HilbertQuadraticIdentity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In a real inner product space, every affine combination $(1 - t) u + t v$ satisfies
$\|(1 - t) u + t v\|^2 = (1 - t) \|u\|^2 + t \|v\|^2 - t (1 - t) \|u - v\|^2$. -/
theorem norm_combo_sq (t : ℝ) (u v : E) :
    ‖(1 - t) • u + t • v‖ ^ 2 =
      (1 - t) * ‖u‖ ^ 2 + t * ‖v‖ ^ 2 - t * (1 - t) * ‖u - v‖ ^ 2 := by
  have h := TauCeti.mul_norm_sq_add_mul_norm_sub_sq (a := 1 - t) (b := t) (by simp) (u - v) u
  have hcomb : u - t • (u - v) = (1 - t) • u + t • v := by module
  rw [sub_add_cancel, one_mul, div_one, div_one, sub_sub_cancel_left, norm_neg, hcomb] at h
  linear_combination -h

/-- Hilbert-space quadratic identity for the Krasnoselskii averaged operator $T_t$:
$\|T_t(x) - T_t(y)\|^2 = (1 - t) \|x - y\|^2 + t \|T(x) - T(y)\|^2 -
t (1 - t) \|(x - y) - (T(x) - T(y))\|^2$. -/
theorem norm_krasnoselskiiAvg_sub_sq (t : ℝ) (T : E → E) (x y : E) :
    ‖krasnoselskiiAvg t T x - krasnoselskiiAvg t T y‖ ^ 2 =
      (1 - t) * ‖x - y‖ ^ 2 + t * ‖T x - T y‖ ^ 2 -
        t * (1 - t) * ‖(x - y) - (T x - T y)‖ ^ 2 := by
  rw [krasnoselskiiAvg_sub_krasnoselskiiAvg]; exact norm_combo_sq t (x - y) (T x - T y)

/-- In a real inner product space, for any fixed point $p$ of $T$,
$\|T_t(x) - p\|^2 = (1 - t) \|x - p\|^2 + t \|T(x) - p\|^2 - t (1 - t) \|x - T(x)\|^2$. -/
theorem norm_krasnoselskiiAvg_sub_fixedPt_sq (t : ℝ) {T : E → E} (x : E) {p : E}
    (hp : Function.IsFixedPt T p) :
    ‖krasnoselskiiAvg t T x - p‖ ^ 2 =
      (1 - t) * ‖x - p‖ ^ 2 + t * ‖T x - p‖ ^ 2 - t * (1 - t) * ‖x - T x‖ ^ 2 := by
  have hfp : krasnoselskiiAvg t T p = p := (isFixedPt_krasnoselskiiAvg_of_isFixedPt hp t).eq
  nth_rw 1 [← hfp]; rw [norm_krasnoselskiiAvg_sub_sq, hp.eq, sub_sub_sub_cancel_right]

private lemma norm_krasnoselskiiAvg_sub_le_iff {k : ℝ} (hk : k < 1) {T : E → E} (x y : E) :
    ‖krasnoselskiiAvg (1 - k) T x - krasnoselskiiAvg (1 - k) T y‖ ≤ ‖x - y‖ ↔
      ‖T x - T y‖ ^ 2 ≤ ‖x - y‖ ^ 2 + k * ‖(x - y) - (T x - T y)‖ ^ 2 := by
  have ht : 0 < 1 - k := sub_pos.mpr hk
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_krasnoselskiiAvg_sub_sq]
  constructor <;> intro h <;> nlinarith

private lemma exists_Ico_iff_exists_Ioc {P Q : ℝ → Prop}
    (hPQ : ∀ ⦃k : ℝ⦄, k < 1 → (P k ↔ Q (1 - k))) :
    (∃ k ∈ Set.Ico (0 : ℝ) 1, P k) ↔ ∃ t ∈ Set.Ioc (0 : ℝ) 1, Q t :=
  ⟨fun ⟨k, ⟨hk₀, hk₁⟩, hP⟩ ↦
      ⟨1 - k, ⟨sub_pos.mpr hk₁, sub_le_self 1 hk₀⟩, (hPQ hk₁).mp hP⟩,
   fun ⟨t, ⟨ht₀, ht₁⟩, hQ⟩ ↦
      ⟨1 - t, ⟨sub_nonneg.mpr ht₁, sub_lt_self 1 ht₀⟩,
        (hPQ (sub_lt_self 1 ht₀)).mpr ((sub_sub_cancel 1 t).symm ▸ hQ)⟩⟩

/-- In a real inner product space, for $k < 1$, $T$ is $k$-strictly pseudocontractive on $C$ if
and only if $T_{1 - k}$ is nonexpansive on $C$. -/
theorem isStrictlyPseudocontractiveOn_iff_isNonexpansiveOn_krasnoselskiiAvg {C : Set E} {k : ℝ}
    (hk : k < 1) {T : E → E} :
    IsStrictlyPseudocontractiveOn C k T ↔ IsNonexpansiveOn C (krasnoselskiiAvg (1 - k) T) := by
  simp only [isStrictlyPseudocontractiveOn_iff, isNonexpansiveOn_iff, hk, true_and,
    norm_krasnoselskiiAvg_sub_le_iff hk]

/-- In a real inner product space, if $T$ is $k$-strictly pseudocontractive on $C$ and
$t \in (0, 1 - k]$, then $T_t$ is nonexpansive on $C$. -/
theorem IsStrictlyPseudocontractiveOn.isNonexpansiveOn_krasnoselskiiAvg {C : Set E} {k : ℝ}
    {T : E → E} (hT : IsStrictlyPseudocontractiveOn C k T) {t : ℝ}
    (ht : t ∈ Set.Ioc 0 (1 - k)) : IsNonexpansiveOn C (_root_.krasnoselskiiAvg t T) := by
  have hk' : 1 - t < 1 := sub_lt_self 1 ht.1
  simpa [sub_sub_cancel] using
    (isStrictlyPseudocontractiveOn_iff_isNonexpansiveOn_krasnoselskiiAvg hk').mp
      (hT.mono_const (le_sub_comm.mp ht.2) hk')

/-- In a real inner product space, $T$ is $k$-strictly pseudocontractive on $C$ for some
$k \in [0, 1)$ if and only if $T_t$ is nonexpansive on $C$ for some $t \in (0, 1]$. -/
theorem exists_isStrictlyPseudocontractiveOn_Ico_iff {C : Set E} {T : E → E} :
    (∃ k ∈ Set.Ico (0 : ℝ) 1, IsStrictlyPseudocontractiveOn C k T) ↔
      ∃ t ∈ Set.Ioc (0 : ℝ) 1, IsNonexpansiveOn C (krasnoselskiiAvg t T) :=
  exists_Ico_iff_exists_Ioc fun _ hk ↦
    isStrictlyPseudocontractiveOn_iff_isNonexpansiveOn_krasnoselskiiAvg hk

/-- In a real inner product space, for $k < 1$, $T$ is $k$-demicontractive on $C$ if and only if
$T_{1 - k}$ is quasi-nonexpansive on $C$. -/
theorem isDemicontractiveOn_iff_isQuasiNonexpansiveOn_krasnoselskiiAvg {C : Set E} {k : ℝ}
    (hk : k < 1) {T : E → E} :
    IsDemicontractiveOn C k T ↔ IsQuasiNonexpansiveOn C (krasnoselskiiAvg (1 - k) T) := by
  have ht0 : 1 - k ≠ 0 := (sub_pos.mpr hk).ne'
  simp only [isDemicontractiveOn_iff, isQuasiNonexpansiveOn_iff, fixedPointsOn_krasnoselskiiAvg ht0,
    hk, true_and]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ forall₂_congr fun p hp ↦ ?_
  have h := (norm_krasnoselskiiAvg_sub_le_iff (T := T) hk x p).symm
  rwa [(isFixedPt_krasnoselskiiAvg_of_isFixedPt hp.2 (1 - k)).eq, hp.2.eq,
    sub_sub_sub_cancel_right] at h

/-- In a real inner product space, if $T$ is $k$-demicontractive on $C$ and $t \in (0, 1 - k]$,
then $T_t$ is quasi-nonexpansive on $C$. -/
theorem IsDemicontractiveOn.isQuasiNonexpansiveOn_krasnoselskiiAvg {C : Set E} {k : ℝ}
    {T : E → E} (hT : IsDemicontractiveOn C k T) {t : ℝ} (ht : t ∈ Set.Ioc 0 (1 - k)) :
    IsQuasiNonexpansiveOn C (_root_.krasnoselskiiAvg t T) := by
  have hk' : 1 - t < 1 := sub_lt_self 1 ht.1
  simpa [sub_sub_cancel] using
    (isDemicontractiveOn_iff_isQuasiNonexpansiveOn_krasnoselskiiAvg hk').mp
      (hT.mono_const (le_sub_comm.mp ht.2) hk')

/-- In a real inner product space, $T$ is $k$-demicontractive on $C$ for some $k \in [0, 1)$ if
and only if $T_t$ is quasi-nonexpansive on $C$ for some $t \in (0, 1]$. -/
theorem exists_isDemicontractiveOn_Ico_iff {C : Set E} {T : E → E} :
    (∃ k ∈ Set.Ico (0 : ℝ) 1, IsDemicontractiveOn C k T) ↔
      ∃ t ∈ Set.Ioc (0 : ℝ) 1, IsQuasiNonexpansiveOn C (krasnoselskiiAvg t T) :=
  exists_Ico_iff_exists_Ioc fun _ hk ↦
    isDemicontractiveOn_iff_isQuasiNonexpansiveOn_krasnoselskiiAvg hk

end HilbertQuadraticIdentity

section StrictConvexFixedPoints

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]

/-- In a strictly convex real normed space, if $C \subseteq E$ is convex and
$\|T(x) - p\| \le \|x - p\|$ for all $x \in C$ and $p \in C \cap \mathrm{Fix}(T)$, then
$C \cap \mathrm{Fix}(T)$ is convex. -/
theorem convex_fixedPointsOn_of_norm_sub_le {C : Set E} (hC : Convex ℝ C) {T : E → E}
    (hT : ∀ ⦃x⦄, x ∈ C → ∀ ⦃p⦄, p ∈ fixedPointsOn C T → ‖T x - p‖ ≤ ‖x - p‖) :
    Convex ℝ (fixedPointsOn C T) := by
  intro p hp q hq a b ha hb hab
  have hzC : a • p + b • q ∈ C := hC hp.1 hq.1 ha hb hab
  refine ⟨hzC, ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using hq.2
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    simpa [ha1] using hp.2
  set z : E := a • p + b • q
  have hzp : z - p = b • (q - p) := by
    calc z - p = a • p + b • q - (a + b) • p := by rw [hab, one_smul]
      _ = b • (q - p) := by rw [add_smul, smul_sub]; abel
  have hqz : q - z = a • (q - p) := by
    calc q - z = (a + b) • q - (a • p + b • q) := by rw [hab, one_smul]
      _ = a • (q - p) := by rw [add_smul, smul_sub]; abel
  set u : E := a⁻¹ • (q - T z)
  set v : E := b⁻¹ • (T z - p)
  have hu : ‖u‖ ≤ ‖q - p‖ := by
    rw [norm_smul_of_nonneg (inv_nonneg.mpr ha_pos.le), norm_sub_rev q (T z)]
    calc a⁻¹ * ‖T z - q‖ ≤ a⁻¹ * ‖z - q‖ := by gcongr; exact hT hzC hq
      _ = a⁻¹ * (a * ‖q - p‖) := by rw [norm_sub_rev z q, hqz, norm_smul_of_nonneg ha_pos.le]
      _ = ‖q - p‖ := inv_mul_cancel_left₀ ha_pos.ne' _
  have hv : ‖v‖ ≤ ‖q - p‖ := by
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hb_pos.le)]
    calc b⁻¹ * ‖T z - p‖ ≤ b⁻¹ * ‖z - p‖ := by gcongr; exact hT hzC hp
      _ = b⁻¹ * (b * ‖q - p‖) := by rw [hzp, norm_smul_of_nonneg hb_pos.le]
      _ = ‖q - p‖ := inv_mul_cancel_left₀ hb_pos.ne' _
  have hcomb : a • u + b • v = q - p := by
    dsimp [u, v]; rw [smul_inv_smul₀ ha_pos.ne', smul_inv_smul₀ hb_pos.ne', sub_add_sub_cancel]
  have huv : u = v := by
    by_contra hne
    have hlt := norm_combo_lt_of_ne hu hv hne ha_pos hb_pos hab
    rw [hcomb] at hlt; exact lt_irrefl _ hlt
  have hv_eq : v = q - p :=
    calc v = (a + b) • v := by rw [hab, one_smul]
      _ = a • u + b • v := by rw [add_smul, huv]
      _ = q - p := hcomb
  have hTz : T z - p = z - p := by
    rw [hzp, ← hv_eq]; exact (smul_inv_smul₀ hb_pos.ne' _).symm
  exact sub_left_inj.mp hTz

/-- In a strictly convex real normed space, $C \cap \mathrm{Fix}(T)$ is convex for any
quasi-nonexpansive map on a convex subset $C$. -/
theorem IsQuasiNonexpansiveOn.convex_fixedPointsOn {C : Set E} (hC : Convex ℝ C) {T : E → E}
    (hT : IsQuasiNonexpansiveOn C T) : Convex ℝ (fixedPointsOn C T) :=
  convex_fixedPointsOn_of_norm_sub_le hC hT.2

/-- In a strictly convex real normed space, $C \cap \mathrm{Fix}(T)$ is convex for any nonexpansive
map $T$ on a convex subset $C$. -/
theorem IsNonexpansiveOn.convex_fixedPointsOn {C : Set E} (hC : Convex ℝ C) {T : E → E}
    (hT : IsNonexpansiveOn C T) : Convex ℝ (fixedPointsOn C T) :=
  convex_fixedPointsOn_of_norm_sub_le hC fun _ hx _ hp ↦
    by simpa [hp.2.eq] using hT hx hp.1

/-- Convexity of $C \cap \mathrm{Fix}(T)$ whenever a nonzero Krasnoselskii average $T_{t_0}$ is
nonexpansive on a convex subset $C$ of a strictly convex real normed space. -/
theorem convex_fixedPointsOn_of_isNonexpansiveOn_krasnoselskiiAvg {C : Set E} (hCconv : Convex ℝ C)
    {T : E → E} {t₀ : ℝ} (ht₀ : t₀ ≠ 0) (hT : IsNonexpansiveOn C (krasnoselskiiAvg t₀ T)) :
    Convex ℝ (fixedPointsOn C T) := by
  rw [← fixedPointsOn_krasnoselskiiAvg ht₀]; exact hT.convex_fixedPointsOn hCconv

end StrictConvexFixedPoints
