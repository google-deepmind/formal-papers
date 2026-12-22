module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported
public import Mathlib.Topology.ContinuousMap.CompactlySupported

import Mathlib.Topology.UrysohnsLemma
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Compact-Support Density and Urysohn Bump Functions on $C_0$

This module establishes the uniform density of compactly supported continuous maps in $C_0(X, E)$,
provides Urysohn bump functions in $C_0$ on locally compact spaces, and exhibits a strict inclusion
witness:

1. **Canonical inclusion and uniform density**: The canonical injection
   `CompactlySupportedContinuousMap.toZeroAtInfty : C_c(X, E) → C₀(X, E)` is linear and a
   non-unital $^*$-algebra homomorphism, and has dense range on any locally compact regular space
   $X$ for any seminormed real vector space $E$. Equivalently, the closure of $C_{cb}(X, E)$ in
   $C_b(X, E)$ equals the image of $C_0(X, E)$.
2. **Urysohn bump functions**: On locally compact $R_1$ and Hausdorff spaces, compact sets inside
   open sets and distinct points are separated by functions in $C_0(X, \mathbb{R})$ and
   $C_0(X, \mathbb{K})$.
3. **Strict inclusion witness**: $x \mapsto (1 + x^2)^{-1}$ (`ZeroAtInftyContinuousMap.invOneAddSq`)
   belongs to $C_0(\mathbb{R}, \mathbb{R}) \setminus C_c(\mathbb{R}, \mathbb{R})$.

## Main declarations

- `CompactlySupportedContinuousMap.toZeroAtInfty`,
  `CompactlySupportedContinuousMap.toZeroAtInfty_injective`,
  `CompactlySupportedContinuousMap.toZeroAtInftyLinearMap`,
  `CompactlySupportedContinuousMap.toZeroAtInftyNonUnitalStarAlgHom`,
  `CompactlySupportedContinuousMap.denseRange_toZeroAtInfty`
- `ZeroAtInftyContinuousMap.exists_eqOn_one_of_isCompact_subset_isOpen`,
  `ZeroAtInftyContinuousMap.exists_apply_eq_one_of_isOpen`,
  `ZeroAtInftyContinuousMap.exists_apply_eq_one`,
  `ZeroAtInftyContinuousMap.exists_apply_eq_one_apply_eq_zero`
- `BoundedContinuousFunction.closure_compactlySupported_eq_range_toBCF`
- `ZeroAtInftyContinuousMap.invOneAddSq`,
  `ZeroAtInftyContinuousMap.not_hasCompactSupport_invOneAddSq`,
  `ZeroAtInftyContinuousMap.invOneAddSq_notMem_range_toZeroAtInfty`
-/

@[expose] public section

open Filter Set
open scoped Topology ZeroAtInfty CompactlySupported BoundedContinuousFunction

/-! ### Uniform density of compactly supported continuous maps in `C₀` -/

namespace CompactlySupportedContinuousMap

section Inclusion

variable {X : Type*} [TopologicalSpace X]

/-- Canonical inclusion `C_c(X, E) → C₀(X, E)` viewing a compactly supported continuous map as a
continuous map vanishing at infinity. -/
def toZeroAtInfty {E : Type*} [TopologicalSpace E] [Zero E] (f : C_c(X, E)) : C₀(X, E) :=
  ZeroAtInftyContinuousMap.ofClass f

/-- Definitional unfolding of `CompactlySupportedContinuousMap.toZeroAtInfty`. -/
lemma toZeroAtInfty_def {E : Type*} [TopologicalSpace E] [Zero E] (f : C_c(X, E)) :
    f.toZeroAtInfty = ZeroAtInftyContinuousMap.ofClass f :=
  rfl

/-- Coercion of `f.toZeroAtInfty` to a function agrees with `f`. -/
@[simp, grind =]
theorem coe_toZeroAtInfty {E : Type*} [TopologicalSpace E] [Zero E] (f : C_c(X, E)) :
    (f.toZeroAtInfty : X → E) = f :=
  rfl

/-- Pointwise evaluation of `f.toZeroAtInfty` equals `f x`. -/
@[grind =]
theorem toZeroAtInfty_apply {E : Type*} [TopologicalSpace E] [Zero E] (f : C_c(X, E)) (x : X) :
    f.toZeroAtInfty x = f x :=
  rfl

/-- The inclusion `toZeroAtInfty : C_c(X, E) → C₀(X, E)` is injective. -/
theorem toZeroAtInfty_injective {E : Type*} [TopologicalSpace E] [Zero E] :
    Function.Injective (toZeroAtInfty : C_c(X, E) → C₀(X, E)) :=
  fun _ _ h ↦ ext fun x ↦ congr($h x)

/-- Inclusion of `C_c(X, E)` into `C₀(X, E)` preserves `0`. -/
@[simp, grind =]
theorem toZeroAtInfty_zero {E : Type*} [TopologicalSpace E] [Zero E] :
    (0 : C_c(X, E)).toZeroAtInfty = 0 :=
  rfl

/-- Inclusion of `C_c(X, E)` into `C₀(X, E)` preserves addition. -/
@[simp, grind =]
theorem toZeroAtInfty_add {E : Type*} [TopologicalSpace E] [AddZeroClass E] [ContinuousAdd E]
    (f g : C_c(X, E)) :
    (f + g).toZeroAtInfty = f.toZeroAtInfty + g.toZeroAtInfty :=
  rfl

/-- Inclusion of `C_c(X, E)` into `C₀(X, E)` preserves scalar multiplication. -/
@[simp, grind =]
theorem toZeroAtInfty_smul {S E : Type*} [TopologicalSpace E] [Zero E] [SMulZeroClass S E]
    [ContinuousConstSMul S E] (c : S) (f : C_c(X, E)) :
    (c • f).toZeroAtInfty = c • f.toZeroAtInfty :=
  rfl

/-- Inclusion of `C_c(X, E)` into `C₀(X, E)` preserves multiplication. -/
@[simp, grind =]
theorem toZeroAtInfty_mul {E : Type*} [TopologicalSpace E] [MulZeroClass E] [ContinuousMul E]
    (f g : C_c(X, E)) :
    (f * g).toZeroAtInfty = f.toZeroAtInfty * g.toZeroAtInfty :=
  rfl

/-- Inclusion of `C_c(X, E)` into `C₀(X, E)` preserves `star`. -/
@[simp, grind =]
theorem toZeroAtInfty_star {E : Type*} [TopologicalSpace E] [AddMonoid E] [StarAddMonoid E]
    [ContinuousStar E] (f : C_c(X, E)) :
    (star f).toZeroAtInfty = star f.toZeroAtInfty :=
  rfl

variable (X) in
/-- Canonical inclusion `C_c(X, E) →ₗ[S] C₀(X, E)` as an `S`-linear map. -/
def toZeroAtInftyLinearMap (S E : Type*) [Semiring S] [TopologicalSpace E] [AddCommMonoid E]
    [ContinuousAdd E] [Module S E] [ContinuousConstSMul S E] :
    C_c(X, E) →ₗ[S] C₀(X, E) where
  toFun := toZeroAtInfty
  map_add' := toZeroAtInfty_add
  map_smul' := toZeroAtInfty_smul

/-- Definitional unfolding of `CompactlySupportedContinuousMap.toZeroAtInftyLinearMap`. -/
lemma toZeroAtInftyLinearMap_def (S E : Type*) [Semiring S] [TopologicalSpace E] [AddCommMonoid E]
    [ContinuousAdd E] [Module S E] [ContinuousConstSMul S E] :
    toZeroAtInftyLinearMap X S E =
      { toFun := toZeroAtInfty
        map_add' := toZeroAtInfty_add
        map_smul' := toZeroAtInfty_smul } :=
  rfl

/-- Application of `toZeroAtInftyLinearMap X S E` agrees with `toZeroAtInfty`. -/
@[simp, grind =]
theorem toZeroAtInftyLinearMap_apply (S E : Type*) [Semiring S] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] [Module S E] [ContinuousConstSMul S E] (f : C_c(X, E)) :
    toZeroAtInftyLinearMap X S E f = f.toZeroAtInfty :=
  rfl

variable (X) in
/-- Canonical inclusion `C_c(X, R) →⋆ₙₐ[S] C₀(X, R)` as a non-unital `⋆`-algebra homomorphism. -/
def toZeroAtInftyNonUnitalStarAlgHom (S R : Type*) [Semiring S] [TopologicalSpace R]
    [NonUnitalNonAssocSemiring R] [IsTopologicalSemiring R] [Module S R] [ContinuousConstSMul S R]
    [StarAddMonoid R] [ContinuousStar R] :
    C_c(X, R) →⋆ₙₐ[S] C₀(X, R) where
  toFun := toZeroAtInfty
  map_smul' := toZeroAtInfty_smul
  map_zero' := toZeroAtInfty_zero
  map_add' := toZeroAtInfty_add
  map_mul' := toZeroAtInfty_mul
  map_star' := toZeroAtInfty_star

/-- Definitional unfolding of `CompactlySupportedContinuousMap.toZeroAtInftyNonUnitalStarAlgHom`. -/
lemma toZeroAtInftyNonUnitalStarAlgHom_def (S R : Type*) [Semiring S] [TopologicalSpace R]
    [NonUnitalNonAssocSemiring R] [IsTopologicalSemiring R] [Module S R] [ContinuousConstSMul S R]
    [StarAddMonoid R] [ContinuousStar R] :
    toZeroAtInftyNonUnitalStarAlgHom X S R =
      { toFun := toZeroAtInfty
        map_smul' := toZeroAtInfty_smul
        map_zero' := toZeroAtInfty_zero
        map_add' := toZeroAtInfty_add
        map_mul' := toZeroAtInfty_mul
        map_star' := toZeroAtInfty_star } :=
  rfl

/-- Application of `toZeroAtInftyNonUnitalStarAlgHom X S R` agrees with `toZeroAtInfty`. -/
@[simp, grind =]
theorem toZeroAtInftyNonUnitalStarAlgHom_apply (S R : Type*) [Semiring S] [TopologicalSpace R]
    [NonUnitalNonAssocSemiring R] [IsTopologicalSemiring R] [Module S R] [ContinuousConstSMul S R]
    [StarAddMonoid R] [ContinuousStar R] (f : C_c(X, R)) :
    toZeroAtInftyNonUnitalStarAlgHom X S R f = f.toZeroAtInfty :=
  rfl

end Inclusion

section Density

/-- On a locally compact regular topological space `X`, `C_c(X, E)` is uniformly dense in
`C₀(X, E)` for any seminormed real vector space `E`. -/
theorem denseRange_toZeroAtInfty {X E : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [RegularSpace X] [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    DenseRange (toZeroAtInfty : C_c(X, E) → C₀(X, E)) := by
  rw [Metric.denseRange_iff]
  intro f ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨L, hL, hLball⟩ :=
    mem_cocompact.mp (zero_at_infty f (Metric.ball_mem_nhds 0 hε2))
  let K : Set X := {x : X | ε / 2 ≤ ‖f x‖}
  have hK_closed : IsClosed K := isClosed_le continuous_const (map_continuous f).norm
  have hKL : K ⊆ L := by
    intro x hx
    by_contra hxL
    have hlt : ‖f x‖ < ε / 2 := by
      simpa only [mem_preimage, Metric.mem_ball, dist_zero_right] using hLball hxL
    exact not_lt_of_ge hx hlt
  have hK_comp : IsCompact K := hL.of_isClosed_subset hK_closed hKL
  obtain ⟨φ, hφK, -, hφ_supp, hφ_Icc⟩ :=
    exists_continuous_one_zero_of_isCompact hK_comp isClosed_empty (disjoint_empty K)
  let h : C_c(X, E) :=
    ⟨⟨fun x ↦ φ x • f x, φ.continuous.smul (map_continuous f)⟩, hφ_supp.smul_right⟩
  refine ⟨h, ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((ZeroAtInftyContinuousMap.norm_le hε2.le).mpr fun x ↦ ?_)
    (half_lt_self hε)
  have hsub : (f - h.toZeroAtInfty) x = (1 - φ x) • f x := by
    change f x - φ x • f x = (1 - φ x) • f x
    rw [sub_smul, one_smul]
  rw [hsub]
  by_cases hxK : x ∈ K
  · rw [hφK hxK, Pi.one_apply, sub_self, zero_smul, norm_zero]
    exact hε2.le
  · have hfx : ‖f x‖ < ε / 2 := not_le.mp hxK
    have h1φ_nonneg : 0 ≤ 1 - φ x := sub_nonneg.mpr (hφ_Icc x).2
    have h1φ_le : 1 - φ x ≤ 1 := sub_le_self 1 (hφ_Icc x).1
    have hnorm_1φ : ‖1 - φ x‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg h1φ_nonneg]
      exact h1φ_le
    calc
      ‖(1 - φ x) • f x‖ ≤ ‖1 - φ x‖ * ‖f x‖ := norm_smul_le (1 - φ x) (f x)
      _ ≤ 1 * (ε / 2) :=
        mul_le_mul hnorm_1φ hfx.le (norm_nonneg (f x)) zero_le_one
      _ = ε / 2 := one_mul (ε / 2)

end Density

end CompactlySupportedContinuousMap

namespace ZeroAtInftyContinuousMap

/-! ### Urysohn bump functions in `C₀` on locally compact spaces -/

section UrysohnBumps

/-- On a locally compact `R₁` space `X`, given a compact subset `K` contained in an open subset
`V`, there exists `u : C₀(X, ℝ)` taking values in `[0, 1]`, equal to `1` on `K`, and supported in
`V`. -/
theorem exists_eqOn_one_of_isCompact_subset_isOpen {X : Type*} [TopologicalSpace X] [R1Space X]
    [LocallyCompactSpace X] {K V : Set X} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ u : C₀(X, ℝ),
      Set.EqOn u 1 K ∧ Function.support u ⊆ V ∧ ∀ x, u x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨f, hfK, hf_comp, hfV, hfIcc⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK hV hKV
  refine ⟨CompactlySupportedContinuousMap.toZeroAtInfty ⟨f, hf_comp⟩, hfK, ?_, hfIcc⟩
  exact (subset_tsupport f).trans hfV

/-- On a locally compact `R₁` space `X`, given an open neighbourhood `U` of `x`, there exists
`u : C₀(X, ℝ)` taking values in `[0, 1]`, equal to `1` at `x`, and vanishing outside `U`. -/
theorem exists_apply_eq_one_of_isOpen {X : Type*} [TopologicalSpace X] [R1Space X]
    [LocallyCompactSpace X] {x : X} {U : Set X} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ u : C₀(X, ℝ), u x = 1 ∧ (∀ z, z ∉ U → u z = 0) ∧ ∀ z, u z ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨u, hux, hu_supp, hu_Icc⟩ :=
    exists_eqOn_one_of_isCompact_subset_isOpen (isCompact_singleton (x := x)) hU
      (Set.singleton_subset_iff.mpr hx)
  exact ⟨u, hux (Set.mem_singleton x),
    fun z hzU ↦ Function.notMem_support.mp fun hz ↦ hzU (hu_supp hz), hu_Icc⟩

/-- On a locally compact Hausdorff space `X` over `RCLike 𝕜`, for every `x : X` there exists
`u : C₀(X, 𝕜)` satisfying `u x = 1` and `‖u‖ ≤ 1`. -/
theorem exists_apply_eq_one {X 𝕜 : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] [RCLike 𝕜] (x : X) :
    ∃ u : C₀(X, 𝕜), u x = 1 ∧ ‖u‖ ≤ 1 := by
  obtain ⟨u, hux, -, hu_Icc⟩ := exists_apply_eq_one_of_isOpen isOpen_univ (mem_univ x)
  let v : C₀(X, 𝕜) :=
    ⟨⟨fun y ↦ RCLike.ofReal (u y), RCLike.continuous_ofReal.comp u.continuous⟩, by
      have h := ((RCLike.continuous_ofReal (K := 𝕜)).tendsto 0).comp u.zero_at_infty'
      rwa [RCLike.ofReal_zero] at h⟩
  refine ⟨v, by change (RCLike.ofReal (u x) : 𝕜) = 1; rw [hux, RCLike.ofReal_one],
    (norm_le zero_le_one).mpr fun y ↦ ?_⟩
  change ‖(RCLike.ofReal (u y) : 𝕜)‖ ≤ 1
  rw [RCLike.norm_ofReal, abs_of_nonneg (hu_Icc y).1]
  exact (hu_Icc y).2

/-- On a locally compact Hausdorff space `X` over `RCLike 𝕜`, any two distinct points `x ≠ y` are
separated by some `v : C₀(X, 𝕜)` with `v x = 1` and `v y = 0`. -/
theorem exists_apply_eq_one_apply_eq_zero {X 𝕜 : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [RCLike 𝕜] {x y : X} (hxy : x ≠ y) :
    ∃ v : C₀(X, 𝕜), v x = 1 ∧ v y = 0 := by
  obtain ⟨u, hux, hu_zero, -⟩ :=
    exists_apply_eq_one_of_isOpen (isOpen_compl_singleton (x := y)) hxy
  let v : C₀(X, 𝕜) :=
    ⟨⟨fun z ↦ RCLike.ofReal (u z), RCLike.continuous_ofReal.comp u.continuous⟩, by
      have h := ((RCLike.continuous_ofReal (K := 𝕜)).tendsto 0).comp u.zero_at_infty'
      rwa [RCLike.ofReal_zero] at h⟩
  exact ⟨v, by change (RCLike.ofReal (u x) : 𝕜) = 1; rw [hux, RCLike.ofReal_one], by
    change (RCLike.ofReal (u y) : 𝕜) = 0
    rw [hu_zero y (not_notMem.mpr rfl), RCLike.ofReal_zero]⟩

end UrysohnBumps

end ZeroAtInftyContinuousMap

namespace BoundedContinuousFunction

/-- On a locally compact regular space `X`, the uniform closure of the two-sided ideal
`C_cb(X, E)` of compactly supported bounded continuous functions inside `X →ᵇ E` equals the image
of `C₀(X, E)`. -/
theorem closure_compactlySupported_eq_range_toBCF {X E : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [RegularSpace X] [NonUnitalNormedRing E] [NormedSpace ℝ E] :
    closure (C_cb(X, E) : Set (X →ᵇ E)) =
      Set.range (ZeroAtInftyContinuousMap.toBCF : C₀(X, E) → X →ᵇ E) := by
  have h_img :
      (C_cb(X, E) : Set (X →ᵇ E)) =
        ZeroAtInftyContinuousMap.toBCF ''
          Set.range (CompactlySupportedContinuousMap.toZeroAtInfty : C_c(X, E) → C₀(X, E)) := by
    ext g
    simp only [SetLike.mem_coe, mem_compactlySupported, mem_image, mem_range,
      exists_exists_eq_and]
    refine ⟨fun hg ↦ ⟨⟨g.toContinuousMap, hg⟩, ?_⟩, ?_⟩
    · ext x
      rfl
    · rintro ⟨h, rfl⟩
      exact h.hasCompactSupport
  refine Subset.antisymm ?_ ?_
  · refine closure_minimal ?_ ZeroAtInftyContinuousMap.isClosed_range_toBCF
    rw [h_img]
    exact image_subset_range (ZeroAtInftyContinuousMap.toBCF : C₀(X, E) → X →ᵇ E)
      (Set.range (CompactlySupportedContinuousMap.toZeroAtInfty : C_c(X, E) → C₀(X, E)))
  · rintro _ ⟨f, rfl⟩
    have hf :
        f ∈ closure
          (Set.range (CompactlySupportedContinuousMap.toZeroAtInfty : C_c(X, E) → C₀(X, E))) :=
      CompactlySupportedContinuousMap.denseRange_toZeroAtInfty f
    rw [h_img]
    exact image_closure_subset_closure_image
      ZeroAtInftyContinuousMap.isometry_toBCF.continuous ⟨f, hf, rfl⟩

end BoundedContinuousFunction

namespace ZeroAtInftyContinuousMap

section StrictInclusionWitness

private lemma tendsto_invOneAddSq_cocompact :
    Tendsto (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) (cocompact ℝ) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := max 1 ε⁻¹
  refine mem_cocompact.mpr ⟨Icc (-M) M, isCompact_Icc, fun x hx ↦ ?_⟩
  have hMx : M < |x| := not_le.mp (fun hle ↦ hx (abs_le.mp hle))
  have h1x : 1 ≤ |x| := (le_max_left 1 ε⁻¹).trans hMx.le
  have hx_le_sq : |x| ≤ x ^ 2 := by
    calc
      |x| = 1 * |x| := (one_mul |x|).symm
      _ ≤ |x| * |x| := mul_le_mul_of_nonneg_right h1x (abs_nonneg x)
      _ = |x| ^ 2 := (sq |x|).symm
      _ = x ^ 2 := sq_abs x
  have hinv_lt : ε⁻¹ < 1 + x ^ 2 := by
    calc
      ε⁻¹ ≤ M := le_max_right 1 ε⁻¹
      _ < |x| := hMx
      _ ≤ x ^ 2 := hx_le_sq
      _ < 1 + x ^ 2 := lt_add_of_pos_left (x ^ 2) zero_lt_one
  have hpos : 0 < (1 + x ^ 2)⁻¹ := by positivity
  change dist ((1 + x ^ 2)⁻¹) 0 < ε
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hpos]
  exact inv_lt_of_inv_lt₀ hε hinv_lt

/-- The strictly positive function `x ↦ (1 + x ^ 2)⁻¹` in `C₀(ℝ, ℝ)`, witnessing that the inclusion
`C_c(ℝ, ℝ) ↪ C₀(ℝ, ℝ)` is strict. -/
noncomputable def invOneAddSq : C₀(ℝ, ℝ) where
  toFun x := (1 + x ^ 2)⁻¹
  continuous_toFun := Continuous.inv₀ (by fun_prop) fun x ↦ by positivity
  zero_at_infty' := by exact tendsto_invOneAddSq_cocompact

/-- Definitional unfolding of `ZeroAtInftyContinuousMap.invOneAddSq`. -/
lemma invOneAddSq_def :
    (invOneAddSq : ℝ → ℝ) = fun x ↦ (1 + x ^ 2)⁻¹ :=
  rfl

/-- Pointwise evaluation of `ZeroAtInftyContinuousMap.invOneAddSq`. -/
@[simp, grind =]
theorem invOneAddSq_apply (x : ℝ) : invOneAddSq x = (1 + x ^ 2)⁻¹ :=
  rfl

/-- The function `invOneAddSq : C₀(ℝ, ℝ)` does not have compact topological support. -/
theorem not_hasCompactSupport_invOneAddSq : ¬ HasCompactSupport (invOneAddSq : ℝ → ℝ) := by
  intro hsupp
  have htsupp : tsupport (invOneAddSq : ℝ → ℝ) = univ := by
    have hsup : Function.support (invOneAddSq : ℝ → ℝ) = univ :=
      eq_univ_iff_forall.mpr fun x ↦ by
        rw [Function.mem_support, invOneAddSq_apply]
        positivity
    rw [tsupport, hsup, closure_univ]
  have huniv : IsCompact (univ : Set ℝ) := by
    simpa only [HasCompactSupport, htsupp] using hsupp
  obtain ⟨B, hB⟩ := huniv.bddAbove
  linarith [hB (mem_univ (B + 1))]

/-- The function `invOneAddSq` belongs to `C₀(ℝ, ℝ)` but not to the image of `C_c(ℝ, ℝ)`. -/
theorem invOneAddSq_notMem_range_toZeroAtInfty :
    invOneAddSq ∉
      Set.range (CompactlySupportedContinuousMap.toZeroAtInfty : C_c(ℝ, ℝ) → C₀(ℝ, ℝ)) := by
  rintro ⟨f, hf⟩
  have hcoe : (invOneAddSq : ℝ → ℝ) = (f : ℝ → ℝ) := by
    rw [← hf, CompactlySupportedContinuousMap.coe_toZeroAtInfty]
  exact not_hasCompactSupport_invOneAddSq (hcoe ▸ f.hasCompactSupport)

end StrictInclusionWitness

end ZeroAtInftyContinuousMap
