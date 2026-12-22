module

public import PaperLib.AlgebraicGeometry.AnalyticMinimalModel.ScalingSequence
public import PaperLib.AlgebraicGeometry.Divisor.Numerical
public import Mathlib.Geometry.Convex.Cone.Face.Basic

import TauCeti.Geometry.Convex.Cone.Face.Exposed

/-!
# Extremal Rays, Cone Thresholds, Contraction Exact Sequences, and Flip Sign Laws

Extremal contractions in the minimal model program are governed by extremal rays of the cone of
curves exposed by supporting nef functionals and by short exact sequences relating relative
Néron–Severi spaces across contractions and flips.

In `PointedCone`, we define `PointedCone.IsExtremalRayGen`, `PointedCone.IsExtremalRay`, and
`PointedCone.IsSupportingFunctional`, prove positive rescaling invariance, the two-summand
collinearity characterization of extremal ray generators, face exposure by supporting functionals,
uniqueness and positivity of the supporting threshold $-\varphi_D(v) / \varphi_H(v)$, attainment of
$\max_{i \in I} (-\varphi_D(v_i) / \varphi_H(v_i))$ under a finite $D$-negative decomposition, and
the Kleiman–Mori cone duality bridge from `TauCeti.nefCone` to `TauCeti.moriCone`.

In `TauCeti.AlgebraicGeometry`, we formalize contraction exact sequences
`IsExtremalRayContractionSeq` ($0 \to W \xrightarrow{\mathrm{pull}} V \xrightarrow{\gamma} R \to 0$)
and `ExtremalContractionKind` (`moriFiber`, `divisorial`, `small`) extending `MmpStepKind`, proving
surjectivity of $\gamma$, unique base and nef-cone descent, the Picard rank drop
$\dim_R W + 1 = \dim_R V$, the divisorial direct-sum splitting $(W \times R) \simeq_R V$, small-flip
Picard rank preservation $\dim_R V^+ = \dim_R V$ and opposite-sign pairing proportionality
$\gamma^+(\varphi(v)) = \kappa \gamma(v)$ ($\kappa < 0$), Negativity-Lemma log discrepancy
monotonicity, and concrete `[Nontrivial]` witnesses on `Fin 2 → ℝ`.

## Main declarations

- `PointedCone.IsExtremalRayGen`, `PointedCone.IsExtremalRay`,
  `PointedCone.IsSupportingFunctional`: extremal ray generators, extremal rays, and supporting
  functionals on pointed cones, with `PointedCone.hull_singleton_smul_of_pos`,
  `PointedCone.isExtremalRayGen_iff_forall_add_mem`, and
  `PointedCone.IsSupportingFunctional.isFaceOf`.
- `PointedCone.supportingThreshold_unique_and_pos`, `PointedCone.forall_nonneg_add_smul_iff_le`,
  `PointedCone.polyhedral_neg_cone_threshold_attainment`,
  `PointedCone.isSupportingFunctional_moriCone_of_mem_nefCone`: supporting threshold uniqueness,
  polyhedral $D$-negative cone threshold attainment, and Kleiman–Mori cone duality bridge.
- `TauCeti.AlgebraicGeometry.IsExtremalRayContractionSeq`,
  `TauCeti.AlgebraicGeometry.ExtremalContractionKind`,
  `TauCeti.AlgebraicGeometry.MmpStepKind.toExtremalContractionKind`: contraction exact sequences and
  three-way extremal contraction classification.
- `TauCeti.AlgebraicGeometry.IsExtremalRayContractionSeq.existsUnique_mem_nef_pull_eq`,
  `TauCeti.AlgebraicGeometry.IsExtremalRayContractionSeq.finrank_add_one_eq`,
  `TauCeti.AlgebraicGeometry.IsExtremalRayContractionSeq.divisorialSplittingEquiv`,
  `TauCeti.AlgebraicGeometry.IsExtremalRayContractionSeq.finrank_eq_of_common_base`,
  `TauCeti.AlgebraicGeometry.IsExtremalRayContractionSeq.flip_scalar_neg_and_opposite_sign`,
  `TauCeti.AlgebraicGeometry.logDiscrepancy_le_and_lt_iff_mem_support`: nef descent, Picard rank
  drop, divisorial splitting, small-flip sign law, and common-resolution discrepancy monotonicity.
- `PointedCone.finTwoQuadrantCone`, `PointedCone.isExtremalRayGen_finTwoQuadrantCone_e0`,
  `PointedCone.not_isExtremalRayGen_finTwoQuadrantCone_diag`,
  `TauCeti.AlgebraicGeometry.isExtremalRayContractionSeq_finTwo`,
  `TauCeti.AlgebraicGeometry.not_isExtremalRayContractionSeq_finTwo_sameCoord`: nontrivial positive
  and negative witnesses on `Fin 2 → ℝ`.

## References

* Tu Anh-Nguyen, Joey Huchette, *Neural Network Verification as Piecewise Linear Optimization:
  Formulations for the Composition of Staircase Functions*, arXiv:2211.14706 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped TensorProduct

/-! ### Part 1: Extremal Rays, Supporting Functionals, and Cone Threshold Attainment -/

namespace PointedCone

section SemiringDefs
variable {R M : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R] [AddCommGroup M] [Module R M]

/-- A vector $v \in M$ is an extremal ray generator of a pointed cone $C$ when $v \ne 0$ and the
conic ray $R \cdot_+ v$ is a face of $C$. -/
def IsExtremalRayGen (C : PointedCone R M) (v : M) : Prop := v ≠ 0 ∧ (R ∙₊ v).IsFaceOf C

/-- Definitional unfolding of `PointedCone.IsExtremalRayGen`. -/
theorem isExtremalRayGen_def (C : PointedCone R M) (v : M) :
    C.IsExtremalRayGen v = (v ≠ 0 ∧ (R ∙₊ v).IsFaceOf C) := rfl

/-- Characterization of `PointedCone.IsExtremalRayGen`. -/
@[grind =] theorem isExtremalRayGen_iff {C : PointedCone R M} {v : M} :
    C.IsExtremalRayGen v ↔ v ≠ 0 ∧ (R ∙₊ v).IsFaceOf C := Iff.rfl

/-- Every extremal ray generator of $C$ is nonzero. -/
theorem IsExtremalRayGen.ne_zero {C : PointedCone R M} {v : M} (h : C.IsExtremalRayGen v) :
    v ≠ 0 := h.1

/-- The ray $R \cdot_+ v$ generated by an extremal ray generator $v$ is a face of $C$. -/
theorem IsExtremalRayGen.isFaceOf {C : PointedCone R M} {v : M} (h : C.IsExtremalRayGen v) :
    (R ∙₊ v).IsFaceOf C := h.2

/-- Every extremal ray generator of $C$ belongs to $C$. -/
theorem IsExtremalRayGen.mem {C : PointedCone R M} {v : M} (h : C.IsExtremalRayGen v) : v ∈ C :=
  h.2.le (subset_hull (Set.mem_singleton v))

/-- A pointed subcone $F$ is an extremal ray of $C$ when $F = R \cdot_+ v$ for some extremal ray
generator $v$ of $C$. -/
def IsExtremalRay (C F : PointedCone R M) : Prop := ∃ v : M, F = (R ∙₊ v) ∧ C.IsExtremalRayGen v

/-- Definitional unfolding of `PointedCone.IsExtremalRay`. -/
theorem isExtremalRay_def (C F : PointedCone R M) :
    C.IsExtremalRay F = ∃ v : M, F = (R ∙₊ v) ∧ C.IsExtremalRayGen v := rfl

/-- Characterization of `PointedCone.IsExtremalRay` via an extremal ray generator. -/
@[grind =] theorem isExtremalRay_iff {C F : PointedCone R M} :
    C.IsExtremalRay F ↔ ∃ v : M, F = (R ∙₊ v) ∧ C.IsExtremalRayGen v := Iff.rfl

/-- Every extremal ray of $C$ is a face of $C$. -/
theorem IsExtremalRay.isFaceOf {C F : PointedCone R M} (h : C.IsExtremalRay F) : F.IsFaceOf C := by
  obtain ⟨_, rfl, hv⟩ := h; exact hv.isFaceOf

/-- For any extremal ray generator $v$ of $C$, the ray $R \cdot_+ v$ is an extremal ray of $C$. -/
theorem IsExtremalRayGen.isExtremalRay {C : PointedCone R M} {v : M} (h : C.IsExtremalRayGen v) :
    C.IsExtremalRay (R ∙₊ v) := ⟨v, rfl, h⟩

/-- A linear functional $\varphi \in M^*$ is a supporting functional of $C$ cutting out $F$ when
$\varphi$ is nonnegative on $C$ and $C \sqcap \ker \varphi = F$. -/
def IsSupportingFunctional (C : PointedCone R M) (φ : Module.Dual R M) (F : PointedCone R M) :
    Prop := (∀ z ∈ C, 0 ≤ φ z) ∧ C ⊓ PointedCone.ofSubmodule (LinearMap.ker φ) = F

/-- Definitional unfolding of `PointedCone.IsSupportingFunctional`. -/
theorem isSupportingFunctional_def (C : PointedCone R M) (φ : Module.Dual R M)
    (F : PointedCone R M) : C.IsSupportingFunctional φ F =
      ((∀ z ∈ C, 0 ≤ φ z) ∧ C ⊓ PointedCone.ofSubmodule (LinearMap.ker φ) = F) := rfl

/-- Characterization of `PointedCone.IsSupportingFunctional`. -/
@[grind =] theorem isSupportingFunctional_iff {C : PointedCone R M} {φ : Module.Dual R M}
    {F : PointedCone R M} : C.IsSupportingFunctional φ F ↔
      (∀ z ∈ C, 0 ≤ φ z) ∧ C ⊓ PointedCone.ofSubmodule (LinearMap.ker φ) = F := Iff.rfl

/-- Nonnegativity of a supporting functional $\varphi$ on every element of $C$. -/
theorem IsSupportingFunctional.nonneg {C : PointedCone R M} {φ : Module.Dual R M}
    {F : PointedCone R M} (h : C.IsSupportingFunctional φ F) {z : M} (hz : z ∈ C) : 0 ≤ φ z :=
  h.1 z hz

/-- Intersection identity $C \sqcap \ker \varphi = F$ for a supporting functional $\varphi$. -/
theorem IsSupportingFunctional.inf_ker_eq {C : PointedCone R M} {φ : Module.Dual R M}
    {F : PointedCone R M} (h : C.IsSupportingFunctional φ F) :
    C ⊓ PointedCone.ofSubmodule (LinearMap.ker φ) = F := h.2

/-- For $z \in C$, membership in the supported subcone $F$ is equivalent to $\varphi(z) = 0$. -/
theorem IsSupportingFunctional.mem_face_iff {C : PointedCone R M} {φ : Module.Dual R M}
    {F : PointedCone R M} (h : C.IsSupportingFunctional φ F) {z : M} (hz : z ∈ C) :
    z ∈ F ↔ φ z = 0 := by
  rw [← h.2, Submodule.mem_inf, mem_ofSubmodule_iff, LinearMap.mem_ker, and_iff_right hz]
end SemiringDefs

section SupportingFace
variable {R M : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R] [NoZeroDivisors R]
  [AddCommGroup M] [Module R M]

/-- Over an ordered semiring with no zero divisors, every subcone cut out by a supporting
functional is a face of $C$. -/
theorem IsSupportingFunctional.isFaceOf {C : PointedCone R M} {φ : Module.Dual R M}
    {F : PointedCone R M} (h : C.IsSupportingFunctional φ F) : F.IsFaceOf C :=
  h.2 ▸ PointedCone.isFaceOf_inf_ker h.1
end SupportingFace

section DivisionRingCharacterizations
variable {R M : Type*} [DivisionRing R] [LinearOrder R] [IsOrderedRing R]
  [AddCommGroup M] [Module R M]

/-- Over a linearly ordered division ring, rescaling $v$ by $c > 0$ preserves the conic ray
$R \cdot_+ v$. -/
theorem hull_singleton_smul_of_pos {c : R} (hc : 0 < c) (v : M) : (R ∙₊ (c • v)) = (R ∙₊ v) := by
  ext y; rw [mem_hull_singleton, mem_hull_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨r * c, mul_nonneg hr hc.le, mul_smul r c v⟩
  · rintro ⟨r, hr, rfl⟩
    refine ⟨r * c⁻¹, mul_nonneg hr (inv_nonneg.mpr hc.le), ?_⟩
    rw [← mul_smul, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- Over a linearly ordered division ring, `IsExtremalRayGen` is invariant under rescaling by any
positive scalar $c > 0$. -/
theorem isExtremalRayGen_smul_iff {C : PointedCone R M} {c : R} (hc : 0 < c) {v : M} :
    C.IsExtremalRayGen (c • v) ↔ C.IsExtremalRayGen v := by
  rw [isExtremalRayGen_iff, isExtremalRayGen_iff, hull_singleton_smul_of_pos hc,
    smul_ne_zero_iff, and_iff_right hc.ne']

/-- **Two-summand collinearity characterization of extremal ray generators.** Over a linearly
ordered division ring, a nonzero vector $v \in C$ generates an extremal ray of $C$ if and only if
whenever $x, y \in C$ satisfy $x + y \in R \cdot_+ v$, both $x$ and $y$ lie in $R \cdot_+ v$. -/
theorem isExtremalRayGen_iff_forall_add_mem {C : PointedCone R M} {v : M}
    (hv : v ∈ C) (hv0 : v ≠ 0) :
    C.IsExtremalRayGen v ↔
      ∀ ⦃x y : M⦄, x ∈ C → y ∈ C → x + y ∈ (R ∙₊ v) → x ∈ (R ∙₊ v) ∧ y ∈ (R ∙₊ v) := by
  rw [isExtremalRayGen_iff, and_iff_right hv0]
  refine ⟨fun hF x y hx hy hxy ↦ (hF.add_mem_iff_mem hx hy).mp hxy, fun h ↦ ?_⟩
  refine IsFaceOf.of_mem_of_add_mem_left ?_ fun {x y} hx hy hxy ↦ (h hx hy hxy).1
  exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)
end DivisionRingCharacterizations

section PencilZeroField
variable {R M : Type*} [Field R] [AddCommGroup M] [Module R M]

/-- Over a field, when $\varphi_H(v) \ne 0$, the affine pencil $\varphi_D + t \varphi_H$ vanishes
at $v$ if and only if $t = -\varphi_D(v) / \varphi_H(v)$. -/
theorem add_smul_apply_eq_zero_iff_eq_neg_div {φD φH : M →ₗ[R] R} {v : M}
    (hH : φH v ≠ 0) (t : R) : (φD + t • φH) v = 0 ↔ t = -φD v / φH v := by
  rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, add_comm, add_eq_zero_iff_eq_neg,
    eq_div_iff hH]
end PencilZeroField

section SupportingThreshold
variable {R M : Type*} [Field R] [LinearOrder R] [IsOrderedRing R] [AddCommGroup M] [Module R M]

/-- **Supporting threshold uniqueness and positivity.** Over a linearly ordered field, if
$\varphi_D(v) < 0$ and $\varphi_H(v) > 0$, then $(\varphi_D + t \varphi_H)(v) = 0$ holds if and
only if $t = -\varphi_D(v) / \varphi_H(v)$, and this threshold is strictly positive. -/
theorem supportingThreshold_unique_and_pos {φD φH : M →ₗ[R] R} {v : M}
    (hD : φD v < 0) (hH : 0 < φH v) :
    (∀ t : R, (φD + t • φH) v = 0 ↔ t = -φD v / φH v) ∧ 0 < -φD v / φH v :=
  ⟨add_smul_apply_eq_zero_iff_eq_neg_div hH.ne', div_pos (neg_pos.mpr hD) hH⟩
end SupportingThreshold

section PolyhedralThreshold
variable {M ι : Type*} [AddCommGroup M] [Module ℝ M]

/-- **Finite-generator test for nefness of $\varphi_D + \mu \varphi_H$ on a $D$-negative
decomposition.** Suppose every $v_i$ ($i \in I$) lies in $C$ with $\varphi_H(v_i) > 0$,
$\varphi_H$ is nonnegative on $C \cap \{\varphi_D \ge 0\}$, and every $z \in C$ decomposes as
$z_0 + \sum_{i \in I} c_i v_i$ with $z_0 \in C$, $\varphi_D(z_0) \ge 0$, and $c_i \ge 0$. Then for
every $\mu \ge 0$, $\varphi_D + \mu \varphi_H$ is nonnegative on $C$ if and only if
$-\varphi_D(v_i) / \varphi_H(v_i) \le \mu$ for all $i \in I$. -/
theorem forall_nonneg_add_smul_iff_le {C : PointedCone ℝ M} {φD φH : M →ₗ[ℝ] ℝ}
    {I : Finset ι} {v : ι → M} (hv_mem : ∀ i ∈ I, v i ∈ C) (hvH : ∀ i ∈ I, 0 < φH (v i))
    (hH_posPart : ∀ z ∈ C, 0 ≤ φD z → 0 ≤ φH z)
    (hdecomp : ∀ z ∈ C, ∃ z₀ ∈ C, 0 ≤ φD z₀ ∧
      ∃ c : ι → ℝ, (∀ i ∈ I, 0 ≤ c i) ∧ z = z₀ + ∑ i ∈ I, c i • v i)
    {μ : ℝ} (hμ : 0 ≤ μ) :
    (∀ z ∈ C, 0 ≤ (φD + μ • φH) z) ↔ ∀ i ∈ I, -φD (v i) / φH (v i) ≤ μ := by
  constructor
  · intro hnonneg i hi
    have hvi : 0 ≤ (φD + μ • φH) (v i) := hnonneg (v i) (hv_mem i hi)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hvi
    rw [div_le_iff₀ (hvH i hi)]; linarith
  · intro hbound z hz
    obtain ⟨z₀, hz₀C, hz₀D, c, hc, rfl⟩ := hdecomp z hz
    rw [map_add, map_sum]
    refine add_nonneg ?_ (Finset.sum_nonneg fun i hi ↦ ?_)
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      exact add_nonneg hz₀D (mul_nonneg hμ (hH_posPart z₀ hz₀C hz₀D))
    · rw [map_smul, smul_eq_mul]
      refine mul_nonneg (hc i hi) ?_
      have hi_le : -φD (v i) ≤ μ * φH (v i) := (div_le_iff₀ (hvH i hi)).mp (hbound i hi)
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; linarith

/-- **Polyhedral $D$-negative cone threshold attainment.** Suppose $I$ is nonempty, each generator
$v_i \in C$ ($i \in I$) satisfies $\varphi_D(v_i) < 0$ and $\varphi_H(v_i) > 0$, $\varphi_H$ is
nonnegative on $C \cap \{\varphi_D \ge 0\}$, and every $z \in C$ decomposes into a $\varphi_D$-nef
part in $C$ plus a nonnegative combination of $(v_i)_{i \in I}$. Setting
$t_0 = \max_{i \in I} (-\varphi_D(v_i) / \varphi_H(v_i))$, we have $t_0 > 0$, $t_0$ is attained at
some $i_0 \in I$ where $(\varphi_D + t_0 \varphi_H)(v_{i_0}) = 0$, $\varphi_D + \mu \varphi_H$ is
nonnegative on $C$ for all $\mu \ge t_0$, and $\varphi_D + \mu \varphi_H$ fails nonnegativity on
$C$ for every $0 \le \mu < t_0$. -/
theorem polyhedral_neg_cone_threshold_attainment {C : PointedCone ℝ M} {φD φH : M →ₗ[ℝ] ℝ}
    {I : Finset ι} {v : ι → M} (hv_mem : ∀ i ∈ I, v i ∈ C) (hvD : ∀ i ∈ I, φD (v i) < 0)
    (hvH : ∀ i ∈ I, 0 < φH (v i)) (hH_posPart : ∀ z ∈ C, 0 ≤ φD z → 0 ≤ φH z)
    (hdecomp : ∀ z ∈ C, ∃ z₀ ∈ C, 0 ≤ φD z₀ ∧
      ∃ c : ι → ℝ, (∀ i ∈ I, 0 ≤ c i) ∧ z = z₀ + ∑ i ∈ I, c i • v i)
    (hI : I.Nonempty) :
    let t₀ : ℝ := I.sup' hI (fun i ↦ -φD (v i) / φH (v i))
    0 < t₀ ∧
      (∃ i₀ ∈ I, t₀ = -φD (v i₀) / φH (v i₀) ∧ (φD + t₀ • φH) (v i₀) = 0) ∧
      (∀ μ : ℝ, t₀ ≤ μ → ∀ z ∈ C, 0 ≤ (φD + μ • φH) z) ∧
      (∀ μ : ℝ, 0 ≤ μ → μ < t₀ → ¬ (∀ z ∈ C, 0 ≤ (φD + μ • φH) z)) := by
  intro t₀
  let ratio : ι → ℝ := fun i ↦ -φD (v i) / φH (v i)
  obtain ⟨i₀, hi₀, ht₀_eq⟩ : ∃ i₀ ∈ I, t₀ = ratio i₀ := Finset.exists_mem_eq_sup' hI ratio
  have ht₀_pos : 0 < t₀ := ht₀_eq ▸ div_pos (neg_pos.mpr (hvD i₀ hi₀)) (hvH i₀ hi₀)
  have hzero_i₀ : (φD + t₀ • φH) (v i₀) = 0 :=
    (add_smul_apply_eq_zero_iff_eq_neg_div (hvH i₀ hi₀).ne' t₀).mpr ht₀_eq
  refine ⟨ht₀_pos, ⟨i₀, hi₀, ht₀_eq, hzero_i₀⟩, fun μ hμ_ge ↦ ?_, fun μ hμ0 hμ_lt hall ↦ ?_⟩
  · rw [forall_nonneg_add_smul_iff_le hv_mem hvH hH_posPart hdecomp (ht₀_pos.le.trans hμ_ge)]
    exact fun i hi ↦ (Finset.le_sup' ratio hi).trans hμ_ge
  · have hle := (forall_nonneg_add_smul_iff_le hv_mem hvH hH_posPart hdecomp hμ0).mp hall i₀ hi₀
    linarith [ht₀_eq]
end PolyhedralThreshold

section MoriNefBridge

/-- **Kleiman–Mori supporting functional bridge.** For any $\mathbb{Z}$-bilinear intersection
pairing $b : L \to_{\mathbb{Z}} N \to_{\mathbb{Z}} \mathbb{Z}$, curve-generating set $S \subseteq
N$, and nef class $z \in \mathrm{nefCone}(b, S)$, the $\mathbb{R}$-extended pairing functional
$\varphi_z = b_{\mathbb{R}}(z, -)$ is nonnegative on $\mathrm{moriCone}(b, S)$ and supports the
face $\mathrm{moriCone}(b, S) \sqcap \ker \varphi_z$ of $\mathrm{moriCone}(b, S)$. -/
theorem isSupportingFunctional_moriCone_of_mem_nefCone {L N : Type*}
    [AddCommGroup L] [AddCommGroup N] (b : L →ₗ[ℤ] N →ₗ[ℤ] ℤ) (S : Set N)
    {z : ℝ ⊗[ℤ] TauCeti.LeftNumericalQuotient b} (hz : z ∈ TauCeti.nefCone b S) :
    let φ_z : Module.Dual ℝ (ℝ ⊗[ℤ] TauCeti.RightNumericalQuotient b) :=
      (TauCeti.numericalPairing b).baseChangePairing ℝ z
    (∀ w ∈ TauCeti.moriCone b S, 0 ≤ φ_z w) ∧
      (TauCeti.moriCone b S).IsSupportingFunctional φ_z
        (TauCeti.moriCone b S ⊓ PointedCone.ofSubmodule (LinearMap.ker φ_z)) ∧
      (TauCeti.moriCone b S ⊓ PointedCone.ofSubmodule (LinearMap.ker φ_z)).IsFaceOf
        (TauCeti.moriCone b S) := by
  intro φ_z
  have hnonneg : ∀ w ∈ TauCeti.moriCone b S, 0 ≤ φ_z w := fun w hw ↦
    PointedCone.mem_dual.mp (TauCeti.moriCone_le_dual_nefCone b S hw) hz
  have hsup : (TauCeti.moriCone b S).IsSupportingFunctional φ_z
      (TauCeti.moriCone b S ⊓ PointedCone.ofSubmodule (LinearMap.ker φ_z)) := ⟨hnonneg, rfl⟩
  exact ⟨hnonneg, hsup, hsup.isFaceOf⟩
end MoriNefBridge

end PointedCone

/-! ### Part 2: Contraction Exact Sequences, Picard Rank Drop, Splitting, and Flip Sign Law -/

namespace TauCeti.AlgebraicGeometry

section ContractionSeqRing
variable {R W V : Type*} [Ring R] [AddCommGroup W] [Module R W] [AddCommGroup V] [Module R V]

/-- Exactness predicate for an extremal-ray contraction pullback-pairing sequence
$0 \to W \xrightarrow{\mathrm{pull}} V \xrightarrow{\gamma} R \to 0$: `pull` is injective, its
image equals $\ker \gamma$, and the contracted curve functional $\gamma$ is nonzero. -/
def IsExtremalRayContractionSeq (pull : W →ₗ[R] V) (γ : V →ₗ[R] R) : Prop :=
  Function.Injective pull ∧ LinearMap.range pull = LinearMap.ker γ ∧ γ ≠ 0

/-- Definitional unfolding of `IsExtremalRayContractionSeq`. -/
theorem isExtremalRayContractionSeq_def (pull : W →ₗ[R] V) (γ : V →ₗ[R] R) :
    IsExtremalRayContractionSeq pull γ =
      (Function.Injective pull ∧ LinearMap.range pull = LinearMap.ker γ ∧ γ ≠ 0) := rfl

/-- Characterization of `IsExtremalRayContractionSeq`. -/
@[grind =] theorem isExtremalRayContractionSeq_iff {pull : W →ₗ[R] V} {γ : V →ₗ[R] R} :
    IsExtremalRayContractionSeq pull γ ↔
      Function.Injective pull ∧ LinearMap.range pull = LinearMap.ker γ ∧ γ ≠ 0 := Iff.rfl

/-- Pullback injectivity in an extremal-ray contraction sequence. -/
theorem IsExtremalRayContractionSeq.injective {pull : W →ₗ[R] V} {γ : V →ₗ[R] R}
    (hseq : IsExtremalRayContractionSeq pull γ) : Function.Injective pull := hseq.1

/-- Exactness at $V$: $\mathrm{range}(\mathrm{pull}) = \ker \gamma$. -/
theorem IsExtremalRayContractionSeq.range_eq_ker {pull : W →ₗ[R] V} {γ : V →ₗ[R] R}
    (hseq : IsExtremalRayContractionSeq pull γ) : LinearMap.range pull = LinearMap.ker γ := hseq.2.1

/-- Non-vanishing $\gamma \ne 0$ of the contracted curve functional. -/
theorem IsExtremalRayContractionSeq.ne_zero {pull : W →ₗ[R] V} {γ : V →ₗ[R] R}
    (hseq : IsExtremalRayContractionSeq pull γ) : γ ≠ 0 := hseq.2.2

/-- Every pulled-back class pairs to zero with the contracted curve functional $\gamma$. -/
theorem IsExtremalRayContractionSeq.apply_pull {pull : W →ₗ[R] V} {γ : V →ₗ[R] R}
    (hseq : IsExtremalRayContractionSeq pull γ) (w : W) : γ (pull w) = 0 :=
  LinearMap.mem_ker.mp (hseq.range_eq_ker ▸ LinearMap.mem_range_self pull w)

/-- Membership in $\mathrm{range}(\mathrm{pull})$ is equivalent to vanishing under $\gamma$. -/
theorem IsExtremalRayContractionSeq.mem_range_iff {pull : W →ₗ[R] V} {γ : V →ₗ[R] R}
    (hseq : IsExtremalRayContractionSeq pull γ) {v : V} :
    v ∈ LinearMap.range pull ↔ γ v = 0 := by rw [hseq.range_eq_ker, LinearMap.mem_ker]

/-- Exact base descent: every class $v \in V$ with $\gamma(v) = 0$ is the pullback of a unique
class $w \in W$. -/
theorem IsExtremalRayContractionSeq.existsUnique_pull_eq_of_apply_eq_zero
    {pull : W →ₗ[R] V} {γ : V →ₗ[R] R} (hseq : IsExtremalRayContractionSeq pull γ)
    {v : V} (hv : γ v = 0) : ∃! w : W, pull w = v := by
  obtain ⟨w, hw⟩ := hseq.mem_range_iff.mpr hv
  exact ⟨w, hw, fun w' hw' ↦ hseq.injective (hw'.trans hw.symm)⟩
end ContractionSeqRing

section ContractionKind

/-- Three-way Mori classification of extremal-ray contractions into Mori fiber spaces, divisorial
contractions, and small contractions. -/
inductive ExtremalContractionKind : Type
  /-- A Mori fiber space contraction (non-birational fibration onto a lower-dimensional base). -/
  | moriFiber
  /-- A divisorial contraction, contracting a prime divisor and dropping Picard rank by $1$. -/
  | divisorial
  /-- A small contraction, contracting a locus of codimension at least $2$. -/
  | small
  deriving DecidableEq, Repr

/-- `ExtremalContractionKind` has three distinct constructors and is therefore nontrivial. -/
instance instNontrivialExtremalContractionKind : Nontrivial ExtremalContractionKind :=
  ⟨⟨.moriFiber, .divisorial, by decide⟩⟩

/-- Embedding of birational MMP step kinds (`MmpStepKind`) into `ExtremalContractionKind`, sending
`.divisorial` to `.divisorial` and `.smallFlip` to `.small`. -/
def MmpStepKind.toExtremalContractionKind : MmpStepKind → ExtremalContractionKind
  | .divisorial => .divisorial
  | .smallFlip => .small

/-- Definitional unfolding of `MmpStepKind.toExtremalContractionKind`. -/
theorem MmpStepKind.toExtremalContractionKind_def (s : MmpStepKind) :
    s.toExtremalContractionKind = match s with
      | .divisorial => .divisorial | .smallFlip => .small := rfl

/-- `MmpStepKind.divisorial` embeds as `ExtremalContractionKind.divisorial`. -/
@[simp, grind =] theorem MmpStepKind.toExtremalContractionKind_divisorial :
    MmpStepKind.divisorial.toExtremalContractionKind = .divisorial := rfl

/-- `MmpStepKind.smallFlip` embeds as `ExtremalContractionKind.small`. -/
@[simp, grind =] theorem MmpStepKind.toExtremalContractionKind_smallFlip :
    MmpStepKind.smallFlip.toExtremalContractionKind = .small := rfl

/-- The embedding `MmpStepKind.toExtremalContractionKind` is injective. -/
theorem MmpStepKind.toExtremalContractionKind_injective :
    Function.Injective MmpStepKind.toExtremalContractionKind := by
  rintro (_ | _) (_ | _) h <;> first | rfl | cases h

/-- No birational `MmpStepKind` embeds as a Mori fiber contraction. -/
@[simp] theorem MmpStepKind.toExtremalContractionKind_ne_moriFiber (s : MmpStepKind) :
    s.toExtremalContractionKind ≠ .moriFiber := by cases s <;> decide

/-- An `ExtremalContractionKind` is not `.moriFiber` if and only if it comes from a birational
`MmpStepKind`. -/
theorem ne_moriFiber_iff_exists_mmpStepKind {k : ExtremalContractionKind} :
    k ≠ .moriFiber ↔ ∃ s : MmpStepKind, s.toExtremalContractionKind = k := by
  cases k with
  | moriFiber => simp [MmpStepKind.toExtremalContractionKind_ne_moriFiber]
  | divisorial => exact ⟨fun _ ↦ ⟨.divisorial, rfl⟩, fun _ ↦ by decide⟩
  | small => exact ⟨fun _ ↦ ⟨.smallFlip, rfl⟩, fun _ ↦ by decide⟩
end ContractionKind

section NefDescent

/-- **Nef-subset descent along an extremal-ray contraction.** Over any ring $R$, if pullback
reflects membership between `nefY ⊆ W` and `nefX ⊆ V`, then every $v \in \mathrm{nefX}$ with
$\gamma(v) = 0$ descends to a unique $w \in \mathrm{nefY}$ with $\mathrm{pull}(w) = v$. -/
theorem IsExtremalRayContractionSeq.existsUnique_mem_nef_pull_eq {R W V : Type*}
    [Ring R] [AddCommGroup W] [Module R W] [AddCommGroup V] [Module R V]
    {pull : W →ₗ[R] V} {γ : V →ₗ[R] R} (hseq : IsExtremalRayContractionSeq pull γ)
    {nefY : Set W} {nefX : Set V}
    (hpull_nef : ∀ w : W, pull w ∈ nefX ↔ w ∈ nefY) {v : V} (hv_nef : v ∈ nefX) (hγv : γ v = 0) :
    ∃! w : W, w ∈ nefY ∧ pull w = v := by
  obtain ⟨w, hw_eq, hw_uniq⟩ := hseq.existsUnique_pull_eq_of_apply_eq_zero hγv
  exact ⟨w, ⟨(hpull_nef w).mp (hw_eq.symm ▸ hv_nef), hw_eq⟩, fun w' ⟨_, hw'_eq⟩ ↦ hw_uniq w' hw'_eq⟩
end NefDescent

section PicardRankDivisionRing
variable {R W V VPlus : Type*} [DivisionRing R]
  [AddCommGroup W] [Module R W] [AddCommGroup V] [Module R V] [AddCommGroup VPlus] [Module R VPlus]

/-- Over a division ring, the nonzero curve functional $\gamma : V \to_R R$ of an extremal-ray
contraction sequence is surjective. -/
theorem IsExtremalRayContractionSeq.surjective {pull : W →ₗ[R] V} {γ : V →ₗ[R] R}
    (hseq : IsExtremalRayContractionSeq pull γ) : Function.Surjective γ := by
  have hex : ∃ v₀ : V, γ v₀ ≠ 0 := by
    by_contra! hall; exact hseq.ne_zero (LinearMap.ext hall)
  obtain ⟨v₀, hv₀⟩ := hex
  refine fun r ↦ ⟨(r * (γ v₀)⁻¹) • v₀, ?_⟩
  rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv₀, mul_one]

/-- Over a division ring, if the target $V$ of an extremal-ray contraction sequence is
finite-dimensional, then the base $W$ is finite-dimensional over $R$. -/
theorem IsExtremalRayContractionSeq.finite_left [Module.Finite R V]
    {pull : W →ₗ[R] V} {γ : V →ₗ[R] R} (hseq : IsExtremalRayContractionSeq pull γ) :
    Module.Finite R W :=
  FiniteDimensional.of_injective pull hseq.injective

/-- **Exact relative Picard rank drop.** Over a division ring, if $V$ is finite-dimensional, any
extremal-ray contraction sequence $0 \to W \xrightarrow{\mathrm{pull}} V \xrightarrow{\gamma} R
\to 0$ satisfies $\dim_R W + 1 = \dim_R V$. -/
theorem IsExtremalRayContractionSeq.finrank_add_one_eq [Module.Finite R V]
    {pull : W →ₗ[R] V} {γ : V →ₗ[R] R} (hseq : IsExtremalRayContractionSeq pull γ) :
    Module.finrank R W + 1 = Module.finrank R V := by
  have hfin_range_γ : Module.finrank R (LinearMap.range γ) = 1 := by
    rw [LinearMap.range_eq_top.mpr hseq.surjective, finrank_top, Module.finrank_self]
  have hfin_ker_γ : Module.finrank R (LinearMap.ker γ) = Module.finrank R W := by
    rw [← hseq.range_eq_ker]
    exact (LinearEquiv.ofInjective pull hseq.injective).finrank_eq.symm
  have hrn := γ.finrank_range_add_finrank_ker
  omega

/-- Every extremal-ray contraction sequence into a finite-dimensional space $V$ satisfies the
divisorial Picard rank transition law `MmpStepKind.divisorial.picardRankRel`. -/
theorem IsExtremalRayContractionSeq.picardRankRel_divisorial [Module.Finite R V]
    {pull : W →ₗ[R] V} {γ : V →ₗ[R] R} (hseq : IsExtremalRayContractionSeq pull γ) :
    MmpStepKind.divisorial.picardRankRel (Module.finrank R V) (Module.finrank R W) := by
  rw [MmpStepKind.picardRankRel_divisorial]; exact hseq.finrank_add_one_eq

/-- **Small-flip Picard rank preservation.** Given two extremal-ray contraction sequences over the
same base $W$ with $V$ and $V^+$ finite-dimensional over a division ring $R$, the spaces $V^+$ and
$V$ have equal finite rank. -/
theorem IsExtremalRayContractionSeq.finrank_eq_of_common_base
    [Module.Finite R V] [Module.Finite R VPlus]
    {pull : W →ₗ[R] V} {γ : V →ₗ[R] R} {pullPlus : W →ₗ[R] VPlus} {γPlus : VPlus →ₗ[R] R}
    (hseq : IsExtremalRayContractionSeq pull γ)
    (hseqPlus : IsExtremalRayContractionSeq pullPlus γPlus) :
    Module.finrank R VPlus = Module.finrank R V :=
  hseqPlus.finrank_add_one_eq.symm.trans hseq.finrank_add_one_eq

/-- Two extremal-ray contraction sequences over a common base $W$ satisfy the small-flip Picard
rank transition law `MmpStepKind.smallFlip.picardRankRel`. -/
theorem IsExtremalRayContractionSeq.picardRankRel_smallFlip
    [Module.Finite R V] [Module.Finite R VPlus]
    {pull : W →ₗ[R] V} {γ : V →ₗ[R] R} {pullPlus : W →ₗ[R] VPlus} {γPlus : VPlus →ₗ[R] R}
    (hseq : IsExtremalRayContractionSeq pull γ)
    (hseqPlus : IsExtremalRayContractionSeq pullPlus γPlus) :
    MmpStepKind.smallFlip.picardRankRel (Module.finrank R V) (Module.finrank R VPlus) := by
  rw [MmpStepKind.picardRankRel_smallFlip]; exact hseq.finrank_eq_of_common_base hseqPlus
end PicardRankDivisionRing

section DivisorialSplittingAndFlipField
variable {R W V VPlus : Type*} [Field R]
  [AddCommGroup W] [Module R W] [AddCommGroup V] [Module R V] [AddCommGroup VPlus] [Module R VPlus]

/-- Over a field $R$, subtracting $(\gamma(v) / \gamma(e)) \cdot e$ projects any $v \in V$ into
$\mathrm{range}(\mathrm{pull})$ whenever $\gamma(e) \ne 0$. -/
theorem IsExtremalRayContractionSeq.sub_div_smul_mem_range {pull : W →ₗ[R] V} {γ : V →ₗ[R] R}
    (hseq : IsExtremalRayContractionSeq pull γ) {e : V} (he : γ e ≠ 0) (v : V) :
    v - (γ v / γ e) • e ∈ LinearMap.range pull := by
  rw [hseq.mem_range_iff, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ he, sub_self]

/-- **Divisorial contraction direct-sum splitting.** Over a field $R$, given an extremal-ray
contraction sequence $0 \to W \xrightarrow{\mathrm{pull}} V \xrightarrow{\gamma} R \to 0$ and a
class $e \in V$ (such as an exceptional divisor class) with $\gamma(e) \ne 0$, the map
$(w, r) \mapsto \mathrm{pull}(w) + r \cdot e$ is an $R$-linear isomorphism $(W \times R) \simeq_R
V$. -/
noncomputable def IsExtremalRayContractionSeq.divisorialSplittingEquiv
    {pull : W →ₗ[R] V} {γ : V →ₗ[R] R}
    (hseq : IsExtremalRayContractionSeq pull γ) {e : V} (he : γ e ≠ 0) : (W × R) ≃ₗ[R] V where
  toFun p := pull p.1 + p.2 • e
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]; abel
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, mul_smul,
      RingHom.id_apply, smul_add]
  invFun v :=
    ((LinearEquiv.ofInjective pull hseq.injective).symm
      ⟨v - (γ v / γ e) • e, hseq.sub_div_smul_mem_range he v⟩, γ v / γ e)
  left_inv := by
    rintro ⟨w, r⟩
    have hγ : γ (pull w + r • e) / γ e = r := by
      rw [map_add, hseq.apply_pull, zero_add, map_smul, smul_eq_mul, mul_div_cancel_right₀ r he]
    ext
    · apply hseq.injective
      have happ := (LinearEquiv.ofInjective pull hseq.injective).apply_symm_apply
        ⟨(pull w + r • e) - (γ (pull w + r • e) / γ e) • e,
          hseq.sub_div_smul_mem_range he (pull w + r • e)⟩
      have hval : pull ((LinearEquiv.ofInjective pull hseq.injective).symm
          ⟨(pull w + r • e) - (γ (pull w + r • e) / γ e) • e,
            hseq.sub_div_smul_mem_range he (pull w + r • e)⟩) =
          (pull w + r • e) - (γ (pull w + r • e) / γ e) • e := congrArg Subtype.val happ
      rw [hval, hγ, add_sub_cancel_right]
    · exact hγ
  right_inv v := by
    have happ := (LinearEquiv.ofInjective pull hseq.injective).apply_symm_apply
      ⟨v - (γ v / γ e) • e, hseq.sub_div_smul_mem_range he v⟩
    have hval : pull ((LinearEquiv.ofInjective pull hseq.injective).symm
        ⟨v - (γ v / γ e) • e, hseq.sub_div_smul_mem_range he v⟩) = v - (γ v / γ e) • e :=
      congrArg Subtype.val happ
    dsimp only; rw [hval, sub_add_cancel]

/-- Forward evaluation of `IsExtremalRayContractionSeq.divisorialSplittingEquiv`:
$(w, r) \mapsto \mathrm{pull}(w) + r \cdot e$. -/
@[simp, grind =] theorem IsExtremalRayContractionSeq.divisorialSplittingEquiv_apply
    {pull : W →ₗ[R] V} {γ : V →ₗ[R] R}
    (hseq : IsExtremalRayContractionSeq pull γ) {e : V} (he : γ e ≠ 0) (p : W × R) :
    hseq.divisorialSplittingEquiv he p = pull p.1 + p.2 • e := rfl

/-- The second coordinate of the inverse divisorial splitting of $v \in V$ equals
$\gamma(v) / \gamma(e)$. -/
@[simp, grind =] theorem IsExtremalRayContractionSeq.divisorialSplittingEquiv_symm_apply_snd
    {pull : W →ₗ[R] V} {γ : V →ₗ[R] R}
    (hseq : IsExtremalRayContractionSeq pull γ) {e : V} (he : γ e ≠ 0) (v : V) :
    ((hseq.divisorialSplittingEquiv he).symm v).2 = γ v / γ e := rfl

/-- Pulling back the base component of `(hseq.divisorialSplittingEquiv he).symm v` recovers
$v - (\gamma(v) / \gamma(e)) \cdot e$. -/
@[simp, grind =] theorem IsExtremalRayContractionSeq.pull_divisorialSplittingEquiv_symm_fst
    {pull : W →ₗ[R] V} {γ : V →ₗ[R] R}
    (hseq : IsExtremalRayContractionSeq pull γ) {e : V} (he : γ e ≠ 0) (v : V) :
    pull ((hseq.divisorialSplittingEquiv he).symm v).1 = v - (γ v / γ e) • e := by
  have hv := (hseq.divisorialSplittingEquiv he).apply_symm_apply v
  rw [divisorialSplittingEquiv_apply, divisorialSplittingEquiv_symm_apply_snd] at hv
  exact eq_sub_of_add_eq hv

/-- **Algebraic proportionality of curve functionals across a small flip.** Over a field $R$, let
`hseq` and `hseqPlus` be contraction sequences linked by a strict-transform isomorphism
$\varphi : V \simeq_R V^+$ commuting with pullbacks from $W$. For any $d_0 \in V$ with
$\gamma(d_0) \ne 0$, $\kappa = \gamma^+(\varphi(d_0)) / \gamma(d_0)$ is the unique scalar
satisfying $\gamma^+(\varphi(v)) = \kappa \gamma(v)$ for all $v \in V$. -/
theorem IsExtremalRayContractionSeq.existsUnique_flip_scalar_of_ne_zero
    {pull : W →ₗ[R] V} {γ : V →ₗ[R] R} {pullPlus : W →ₗ[R] VPlus} {γPlus : VPlus →ₗ[R] R}
    (hseq : IsExtremalRayContractionSeq pull γ)
    (hseqPlus : IsExtremalRayContractionSeq pullPlus γPlus)
    (φ : V ≃ₗ[R] VPlus) (hcomp : ∀ w : W, φ (pull w) = pullPlus w) {d₀ : V} (hd₀ : γ d₀ ≠ 0) :
    (∀ v : V, γPlus (φ v) = (γPlus (φ d₀) / γ d₀) * γ v) ∧
      ∃! κ : R, ∀ v : V, γPlus (φ v) = κ * γ v := by
  have hlaw : ∀ v : V, γPlus (φ v) = (γPlus (φ d₀) / γ d₀) * γ v := fun v ↦ by
    have hv := (hseq.divisorialSplittingEquiv hd₀).apply_symm_apply v
    rw [divisorialSplittingEquiv_apply, divisorialSplittingEquiv_symm_apply_snd] at hv
    calc
      γPlus (φ v) = γPlus (φ (pull ((hseq.divisorialSplittingEquiv hd₀).symm v).1 +
          (γ v / γ d₀) • d₀)) := congrArg (fun x ↦ γPlus (φ x)) hv.symm
      _ = γPlus (pullPlus ((hseq.divisorialSplittingEquiv hd₀).symm v).1) +
          (γ v / γ d₀) * γPlus (φ d₀) := by
        rw [map_add, map_smul, hcomp, map_add, map_smul, smul_eq_mul]
      _ = (γPlus (φ d₀) / γ d₀) * γ v := by
        rw [hseqPlus.apply_pull, zero_add, div_mul_eq_mul_div, mul_comm (γ v), ← div_mul_eq_mul_div]
  exact ⟨hlaw, γPlus (φ d₀) / γ d₀, hlaw, fun κ hκ ↦ (eq_div_iff hd₀).mpr (hκ d₀).symm⟩
end DivisorialSplittingAndFlipField

section OrderedFieldContractionLaws
variable {R W V VPlus : Type*} [Field R] [LinearOrder R] [IsOrderedRing R]
  [AddCommGroup W] [Module R W] [AddCommGroup V] [Module R V] [AddCommGroup VPlus] [Module R VPlus]

/-- **Positivity of the exceptional splitting coefficient along a $v$-negative divisorial
contraction.** Over a linearly ordered field, if $\gamma(e) < 0$ and $\gamma(v) < 0$, then both
$\gamma(v) / \gamma(e)$ and the second coordinate of `(hseq.divisorialSplittingEquiv he.ne).symm v`
are strictly positive. -/
theorem IsExtremalRayContractionSeq.div_pos_and_symm_snd_pos_of_neg
    {pull : W →ₗ[R] V} {γ : V →ₗ[R] R} (hseq : IsExtremalRayContractionSeq pull γ)
    {e v : V} (he : γ e < 0) (hv : γ v < 0) :
    0 < γ v / γ e ∧ 0 < ((hseq.divisorialSplittingEquiv he.ne).symm v).2 := by
  have hpos : 0 < γ v / γ e := div_pos_of_neg_of_neg hv he
  exact ⟨hpos, by rwa [hseq.divisorialSplittingEquiv_symm_apply_snd]⟩

/-- **Small-flip negative proportionality scalar and opposite-sign pairing law.** Over a linearly
ordered field, let `hseq` and `hseqPlus` be contraction sequences over a common base $W$ linked by
a strict-transform isomorphism $\varphi : V \simeq_R V^+$ with $\varphi \circ \mathrm{pull} =
\mathrm{pull}^+$. If $d_0 \in V$ satisfies $\gamma(d_0) < 0$ and $\gamma^+(\varphi(d_0)) > 0$, then
there exists a unique scalar $\kappa \in R$ with $\gamma^+(\varphi(v)) = \kappa \gamma(v)$ for all
$v \in V$, namely $\kappa = \gamma^+(\varphi(d_0)) / \gamma(d_0) < 0$, and every $\gamma$-negative
class $v \in V$ maps to a $\gamma^+$-positive class $\varphi(v)$. -/
theorem IsExtremalRayContractionSeq.flip_scalar_neg_and_opposite_sign
    {pull : W →ₗ[R] V} {γ : V →ₗ[R] R} {pullPlus : W →ₗ[R] VPlus} {γPlus : VPlus →ₗ[R] R}
    (hseq : IsExtremalRayContractionSeq pull γ)
    (hseqPlus : IsExtremalRayContractionSeq pullPlus γPlus)
    (φ : V ≃ₗ[R] VPlus) (hcomp : ∀ w : W, φ (pull w) = pullPlus w)
    {d₀ : V} (hd_neg : γ d₀ < 0) (hd_pos : 0 < γPlus (φ d₀)) :
    (∃! κ : R, ∀ v : V, γPlus (φ v) = κ * γ v) ∧
      (∀ v : V, γPlus (φ v) = (γPlus (φ d₀) / γ d₀) * γ v) ∧
      γPlus (φ d₀) / γ d₀ < 0 ∧
      (∀ v : V, γ v < 0 → 0 < γPlus (φ v)) := by
  obtain ⟨hlaw, hexu⟩ := hseq.existsUnique_flip_scalar_of_ne_zero hseqPlus φ hcomp hd_neg.ne
  have hκ_neg : γPlus (φ d₀) / γ d₀ < 0 := div_neg_of_pos_of_neg hd_pos hd_neg
  refine ⟨hexu, hlaw, hκ_neg, fun v hv ↦ ?_⟩
  rw [hlaw v]; exact mul_pos_of_neg_of_neg hκ_neg hv

/-- Direct opposite-sign transfer along a small flip: under the hypotheses of
`flip_scalar_neg_and_opposite_sign`, $\gamma(v) < 0$ implies $\gamma^+(\varphi(v)) > 0$. -/
theorem IsExtremalRayContractionSeq.pos_apply_flip_of_neg
    {pull : W →ₗ[R] V} {γ : V →ₗ[R] R} {pullPlus : W →ₗ[R] VPlus} {γPlus : VPlus →ₗ[R] R}
    (hseq : IsExtremalRayContractionSeq pull γ)
    (hseqPlus : IsExtremalRayContractionSeq pullPlus γPlus)
    (φ : V ≃ₗ[R] VPlus) (hcomp : ∀ w : W, φ (pull w) = pullPlus w)
    {d₀ : V} (hd_neg : γ d₀ < 0) (hd_pos : 0 < γPlus (φ d₀)) {v : V} (hv : γ v < 0) :
    0 < γPlus (φ v) :=
  (hseq.flip_scalar_neg_and_opposite_sign hseqPlus φ hcomp hd_neg hd_pos).2.2.2 v hv
end OrderedFieldContractionLaws

section CommonResolutionDiscrepancy
variable {E I IPlus : Type*} {S : Set E} {aX aXPlus : E → ℝ}
  {multX : E → (RealWeilDivisor I →ₗ[ℝ] ℝ)} {multXPlus : E → (RealWeilDivisor IPlus →ₗ[ℝ] ℝ)}
  {Δ : RealWeilDivisor I} {ΔPlus : RealWeilDivisor IPlus} {G : RealWeilDivisor E}

/-- **Common-resolution Negativity-Lemma log discrepancy non-decrease.** If the log discrepancy
difference $a(e; X^+, \Delta^+) - a(e; X, \Delta)$ across $e \in S$ equals the multiplicity $G(e)$
of an effective $\mathbb{R}$-Weil divisor $G \ge 0$, then $a(e; X, \Delta) \le a(e; X^+, \Delta^+)$
for every $e \in S$. -/
theorem logDiscrepancy_le_of_sub_eq_nonneg (hG : 0 ≤ G)
    (hdiff : ∀ e ∈ S, logDiscrepancy aXPlus multXPlus ΔPlus e -
      logDiscrepancy aX multX Δ e = G e) :
    ∀ e ∈ S, logDiscrepancy aX multX Δ e ≤ logDiscrepancy aXPlus multXPlus ΔPlus e :=
  fun e he ↦ sub_nonneg.mp (by rw [hdiff e he]; exact hG e)

/-- **Common-resolution strict log discrepancy increase locus.** Under an effective Negativity-Lemma
difference divisor $G \ge 0$, a valuation $e \in S$ experiences a strict increase
$a(e; X, \Delta) < a(e; X^+, \Delta^+)$ if and only if $e$ lies in the support of $G$. -/
theorem logDiscrepancy_lt_iff_mem_support_of_sub_eq_nonneg (hG : 0 ≤ G)
    (hdiff : ∀ e ∈ S, logDiscrepancy aXPlus multXPlus ΔPlus e -
      logDiscrepancy aX multX Δ e = G e) :
    ∀ e ∈ S, logDiscrepancy aX multX Δ e < logDiscrepancy aXPlus multXPlus ΔPlus e ↔
      e ∈ G.support := fun e he ↦ by
  rw [← sub_pos, hdiff e he, Finsupp.mem_support_iff]
  exact ⟨ne_of_gt, fun hne ↦ lt_of_le_of_ne (hG e) hne.symm⟩

/-- **Combined Negativity-Lemma log discrepancy monotonicity and strict-increase characterization.**
If $G \ge 0$ satisfies $a(e; X^+, \Delta^+) - a(e; X, \Delta) = G(e)$ for all $e \in S$, then log
discrepancies are non-decreasing across $S$ and strictly increase precisely on $S \cap
\mathrm{supp}(G)$. -/
theorem logDiscrepancy_le_and_lt_iff_mem_support (hG : 0 ≤ G)
    (hdiff : ∀ e ∈ S, logDiscrepancy aXPlus multXPlus ΔPlus e -
      logDiscrepancy aX multX Δ e = G e) :
    (∀ e ∈ S, logDiscrepancy aX multX Δ e ≤ logDiscrepancy aXPlus multXPlus ΔPlus e) ∧
      (∀ e ∈ S, logDiscrepancy aX multX Δ e < logDiscrepancy aXPlus multXPlus ΔPlus e ↔
        e ∈ G.support) :=
  ⟨logDiscrepancy_le_of_sub_eq_nonneg hG hdiff,
    logDiscrepancy_lt_iff_mem_support_of_sub_eq_nonneg hG hdiff⟩
end CommonResolutionDiscrepancy

end TauCeti.AlgebraicGeometry

/-! ### Part 3: Concrete `[Nontrivial]` Positive and Negative Witnesses on `Fin 2 → ℝ` -/

namespace PointedCone

/-- The closed first-quadrant cone $\{x \in \mathbb{R}^2 \mid 0 \le x_0 \land 0 \le x_1\}$ in the
nontrivial real plane `Fin 2 → ℝ`. -/
def finTwoQuadrantCone : PointedCone ℝ (Fin 2 → ℝ) where
  carrier := {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢
    exact ⟨add_nonneg ha.1 hb.1, add_nonneg ha.2 hb.2⟩
  smul_mem' c {x} hx := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply] at hx ⊢
    exact ⟨mul_nonneg c.val_nonneg hx.1, mul_nonneg c.val_nonneg hx.2⟩

/-- Definitional carrier identity for `PointedCone.finTwoQuadrantCone`. -/
theorem finTwoQuadrantCone_def :
    (finTwoQuadrantCone : Set (Fin 2 → ℝ)) = {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1} := rfl

/-- Coordinatewise characterization of membership in `PointedCone.finTwoQuadrantCone`. -/
@[simp, grind =] theorem mem_finTwoQuadrantCone_iff {x : Fin 2 → ℝ} :
    x ∈ finTwoQuadrantCone ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 := Iff.rfl

/-- Positive supporting-functional witness on `Fin 2 → ℝ`: the second coordinate projection
`LinearMap.proj 1` supports `finTwoQuadrantCone` along the horizontal axis ray
$\mathbb{R} \cdot_+ (1, 0)$. -/
theorem isSupportingFunctional_finTwoQuadrantCone_snd :
    finTwoQuadrantCone.IsSupportingFunctional (LinearMap.proj (1 : Fin 2))
      (ℝ ∙₊ (![1, 0] : Fin 2 → ℝ)) := by
  refine ⟨fun x hx ↦ hx.2, ?_⟩
  ext x
  simp only [Submodule.mem_inf, mem_finTwoQuadrantCone_iff, mem_ofSubmodule_iff,
    LinearMap.mem_ker, LinearMap.proj_apply, mem_hull_singleton]
  refine ⟨fun ⟨⟨hx0, _⟩, hx1⟩ ↦ ⟨x 0, hx0, ?_⟩, ?_⟩
  · ext i; fin_cases i <;> simp [hx1]
  · rintro ⟨r, hr, rfl⟩; simp [hr]

/-- Negative supporting-functional witness on `Fin 2 → ℝ`: `-LinearMap.proj 0` takes a negative
value on $(1, 0)$ in `finTwoQuadrantCone` and fails `IsSupportingFunctional` for all $F$. -/
theorem not_isSupportingFunctional_finTwoQuadrantCone_neg_fst
    (F : PointedCone ℝ (Fin 2 → ℝ)) :
    ¬ finTwoQuadrantCone.IsSupportingFunctional (-LinearMap.proj (0 : Fin 2)) F := fun h ↦ by
  have h0 : 0 ≤ (-LinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) ![1, 0] := h.nonneg (by simp)
  norm_num at h0

/-- Positive extremal ray generator witness on `Fin 2 → ℝ`: $(1, 0)$ generates an extremal ray of
`finTwoQuadrantCone`. -/
theorem isExtremalRayGen_finTwoQuadrantCone_e0 :
    finTwoQuadrantCone.IsExtremalRayGen (![1, 0] : Fin 2 → ℝ) := by
  refine ⟨fun h ↦ ?_, isSupportingFunctional_finTwoQuadrantCone_snd.isFaceOf⟩
  have h0 : (![1, 0] : Fin 2 → ℝ) 0 = 0 := congrFun h 0
  norm_num at h0

/-- Positive extremal ray subcone witness on `Fin 2 → ℝ`: $\mathbb{R} \cdot_+ (1, 0)$ is an
extremal ray of `finTwoQuadrantCone`. -/
theorem isExtremalRay_finTwoQuadrantCone_e0 :
    finTwoQuadrantCone.IsExtremalRay (ℝ ∙₊ (![1, 0] : Fin 2 → ℝ)) :=
  isExtremalRayGen_finTwoQuadrantCone_e0.isExtremalRay

/-- Negative extremal ray generator witness on `Fin 2 → ℝ`: $(1, 1)$ lies in `finTwoQuadrantCone`
and is nonzero, yet is not an extremal ray generator of `finTwoQuadrantCone`. -/
theorem not_isExtremalRayGen_finTwoQuadrantCone_diag :
    (![1, 1] : Fin 2 → ℝ) ∈ finTwoQuadrantCone ∧
      (![1, 1] : Fin 2 → ℝ) ≠ 0 ∧
      ¬ finTwoQuadrantCone.IsExtremalRayGen (![1, 1] : Fin 2 → ℝ) := by
  have hne : (![1, 1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
    have h0 : (![1, 1] : Fin 2 → ℝ) 0 = 0 := congrFun h 0; norm_num at h0
  refine ⟨by simp, hne, fun hex ↦ ?_⟩
  have hsum : (![1, 0] : Fin 2 → ℝ) + ![0, 1] ∈ (ℝ ∙₊ (![1, 1] : Fin 2 → ℝ)) := by
    rw [mem_hull_singleton]; refine ⟨1, zero_le_one, ?_⟩; ext i; fin_cases i <;> norm_num
  have he0 := hex.isFaceOf.mem_of_add_mem_left (by simp) (by simp) hsum
  obtain ⟨r, _, hr⟩ := mem_hull_singleton.mp he0
  have hr0 : r = 1 := by simpa using congrFun hr 0
  have hr1 : r = 0 := by simpa using congrFun hr 1
  linarith

/-- Negative extremal ray subcone witness on `Fin 2 → ℝ`: $\mathbb{R} \cdot_+ (1, 1)$ is not an
extremal ray of `finTwoQuadrantCone`. -/
theorem not_isExtremalRay_finTwoQuadrantCone_diag :
    ¬ finTwoQuadrantCone.IsExtremalRay (ℝ ∙₊ (![1, 1] : Fin 2 → ℝ)) := fun h ↦
  not_isExtremalRayGen_finTwoQuadrantCone_diag.2.2
    ⟨not_isExtremalRayGen_finTwoQuadrantCone_diag.2.1, h.isFaceOf⟩

end PointedCone

namespace TauCeti.AlgebraicGeometry

/-- First-coordinate embedding `w ↦ ![w, 0]` from `ℝ` into the nontrivial plane `Fin 2 → ℝ`. -/
def finTwoPullFirst : ℝ →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun w := ![w, 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp

/-- Evaluation of `finTwoPullFirst` at `w : ℝ`. -/
@[simp, grind =] theorem finTwoPullFirst_apply (w : ℝ) : finTwoPullFirst w = ![w, 0] := rfl

/-- Positive nontrivial witness for `IsExtremalRayContractionSeq` on `Fin 2 → ℝ`: the inclusion
`w ↦ ![w, 0]` and the second-coordinate curve functional `v ↦ v 1` form an exact extremal-ray
contraction sequence. -/
theorem isExtremalRayContractionSeq_finTwo :
    IsExtremalRayContractionSeq finTwoPullFirst (LinearMap.proj (1 : Fin 2)) := by
  refine ⟨fun w₁ w₂ h ↦ by simpa using congrFun h 0, ?_, fun h ↦ ?_⟩
  · ext v
    simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.proj_apply]
    refine ⟨by rintro ⟨w, rfl⟩; simp, fun hv1 ↦ ⟨v 0, ?_⟩⟩
    ext i; fin_cases i <;> simp [hv1]
  · have h1 : (LinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) ![0, 1] = 0 :=
      LinearMap.congr_fun h ![0, 1]
    norm_num at h1

/-- Negative nontrivial witness for `IsExtremalRayContractionSeq` on `Fin 2 → ℝ`: pairing with the
first coordinate `v ↦ v 0` does not vanish on `finTwoPullFirst`, so `(finTwoPullFirst, proj 0)`
fails `IsExtremalRayContractionSeq`. -/
theorem not_isExtremalRayContractionSeq_finTwo_sameCoord :
    ¬ IsExtremalRayContractionSeq finTwoPullFirst (LinearMap.proj (0 : Fin 2)) := fun h ↦ by
  have h0 := h.apply_pull 1; simp at h0

end TauCeti.AlgebraicGeometry
