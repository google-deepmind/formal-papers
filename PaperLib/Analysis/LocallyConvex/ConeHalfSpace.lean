module

public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Analysis.Convex.Cone.Basic
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Closed Convex Cone Separation and Half-Space Uniqueness

This module develops separation, half-space intersection, and positive-scaling uniqueness results
for closed convex cones in real topological vector spaces, complementing
`PaperLib.Analysis.LocallyConvex.ConeSeparation`.

## Main declarations

- `ConvexCone.exists_continuousLinearMap_sep_notMem`: in a Hausdorff locally convex real
  topological vector space, every point outside a nonempty closed convex cone is strictly
  separated from the cone by a continuous linear functional that is nonnegative on the cone.
- `ConvexCone.iInter_nonneg_halfSpaces_eq`: every nonempty closed convex cone in a Hausdorff
  locally convex real topological vector space equals the intersection of the closed homogeneous
  half-spaces containing it.
- `ConvexCone.exists_continuousLinearMap_of_nonempty_interior`: every proper closed convex cone
  with nonempty interior in a real topological vector space admits a nonzero supporting continuous
  linear functional.
- `LinearMap.exists_pos_smul_eq_of_nonneg_iff` and
  `ContinuousLinearMap.exists_pos_smul_eq_of_nonneg_iff`: two nonzero real linear (respectively,
  continuous linear) functionals defining the same closed homogeneous half-space differ by a
  strictly positive scalar factor.
- `ConvexCone.not_eq_nonneg_halfSpace_positive_prod_real`: sharpness witness showing that the
  nonnegative quadrant `ConvexCone.positive ℝ (ℝ × ℝ)` is a closed pointed convex cone with
  nonempty interior that cannot be represented as `{x | 0 ≤ l x}` for a single continuous linear
  functional `l : (ℝ × ℝ) →L[ℝ] ℝ`.

## References

* Gregory Wheeler, *Function-coherent gambles*, arXiv:2503.01855 (2025) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace ConvexCone

section NonemptyInteriorSupport

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- A proper convex cone with nonempty interior in a real topological vector space admits a
nonzero continuous linear functional that is nonnegative on the cone. -/
theorem exists_continuousLinearMap_of_nonempty_interior (C : ConvexCone ℝ E)
    (hint : (interior (C : Set E)).Nonempty) (hproper : (C : Set E) ≠ Set.univ) :
    ∃ l : E →L[ℝ] ℝ, l ≠ 0 ∧ ∀ y ∈ C, 0 ≤ l y := by
  have hnot_mem : ∃ x₀ : E, x₀ ∉ (C : Set E) := by
    by_contra hall
    push Not at hall
    exact hproper (Set.eq_univ_of_forall hall)
  obtain ⟨x₀, hx₀⟩ := hnot_mem
  have hx₀_int : x₀ ∉ interior (C : Set E) := fun h ↦ hx₀ (interior_subset h)
  obtain ⟨f, hf_ne, hf_max⟩ :=
    geometric_hahn_banach_of_nonempty_interior_point C.convex hx₀_int hint
  refine ⟨-f, neg_ne_zero.mpr hf_ne, fun y hy ↦ ?_⟩
  simp only [neg_apply, Left.nonneg_neg_iff]
  have hle : ∀ n : ℕ, (n + 1 : ℝ) * f y ≤ f x₀ := by
    intro n
    have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hmem : ((n + 1 : ℝ) • y) ∈ (C : Set E) := C.smul_mem hn hy
    simpa [map_smul, smul_eq_mul] using hf_max ((n + 1 : ℝ) • y) hmem
  by_contra hpos
  push Not at hpos
  obtain ⟨n, hn⟩ := exists_nat_gt (f x₀ / f y)
  have hmul : f x₀ < (n + 1 : ℝ) * f y := by
    have hlt : f x₀ / f y < (n + 1 : ℝ) := lt_trans hn (by exact_mod_cast Nat.lt_succ_self n)
    have := (div_lt_iff₀ hpos).mp hlt
    linarith
  linarith [hle n]

end NonemptyInteriorSupport

section LocallyConvexSeparation

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- In a locally convex real topological vector space, every point outside a nonempty closed
convex cone is strictly separated from the cone by a continuous linear functional that is
nonnegative on every element of the cone. -/
theorem exists_continuousLinearMap_sep_notMem (C : ConvexCone ℝ E)
    (hC_closed : IsClosed (C : Set E)) (hC_ne : (C : Set E).Nonempty) {x₀ : E} (hx₀ : x₀ ∉ C) :
    ∃ l : E →L[ℝ] ℝ, (∀ y ∈ C, 0 ≤ l y) ∧ l x₀ < 0 := by
  obtain ⟨y₀, hy₀⟩ := hC_ne
  obtain ⟨f, u, hf_lt, hu_gt⟩ :=
    geometric_hahn_banach_closed_point C.convex hC_closed hx₀
  have hu_pos : 0 < u := by
    have h_tend : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹) • y₀) atTop (𝓝 (0 : E)) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using hinv.smul_const y₀
    have hmem : ∀ n : ℕ, ((n + 1 : ℝ)⁻¹) • y₀ ∈ (C : Set E) := fun n ↦
      C.smul_mem (by positivity) hy₀
    have h0C : (0 : E) ∈ (C : Set E) :=
      hC_closed.mem_of_tendsto h_tend (Eventually.of_forall hmem)
    simpa using hf_lt 0 h0C
  refine ⟨-f, fun y hy ↦ ?_, ?_⟩
  · simp only [neg_apply, Left.nonneg_neg_iff]
    by_contra hpos
    push Not at hpos
    obtain ⟨n, hn⟩ := exists_nat_gt (u / f y)
    have hmul : u < f (((n + 1 : ℝ)) • y) := by
      rw [map_smul, smul_eq_mul]
      have hlt : u / f y < (n + 1 : ℝ) := lt_trans hn (by exact_mod_cast Nat.lt_succ_self n)
      linarith [(div_lt_iff₀ hpos).mp hlt]
    exact not_lt_of_ge (hf_lt _ (C.smul_mem (by positivity) hy)).le hmul
  · simp only [neg_apply, Left.neg_neg_iff]
    exact hu_pos.trans hu_gt

/-- Every nonempty closed convex cone in a locally convex real topological vector space is the
intersection of the closed homogeneous half-spaces containing it. -/
theorem iInter_nonneg_halfSpaces_eq (C : ConvexCone ℝ E) (hC_closed : IsClosed (C : Set E))
    (hC_ne : (C : Set E).Nonempty) :
    ⋂ (l : E →L[ℝ] ℝ) (_ : ∀ y ∈ C, 0 ≤ l y), {x : E | 0 ≤ l x} = (C : Set E) := by
  simp_rw [Set.iInter_ofPred]
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (fun x hx l hl ↦ hl x hx)
  by_contra hxC
  obtain ⟨l, hl_nonneg, hl_neg⟩ := C.exists_continuousLinearMap_sep_notMem hC_closed hC_ne hxC
  exact not_le_of_gt hl_neg (hx l hl_nonneg)

end LocallyConvexSeparation

end ConvexCone

section HalfSpaceUniqueness

/-- Two nonzero real linear functionals on a real vector space whose nonnegativity half-spaces
coincide differ by a strictly positive scalar multiple. -/
theorem LinearMap.exists_pos_smul_eq_of_nonneg_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {l₁ l₂ : E →ₗ[ℝ] ℝ} (hl₁ : l₁ ≠ 0) (hiff : ∀ x : E, 0 ≤ l₁ x ↔ 0 ≤ l₂ x) :
    ∃ c : ℝ, 0 < c ∧ l₂ = c • l₁ := by
  have hker : ∀ x : E, l₁ x = 0 ↔ l₂ x = 0 := by
    intro x
    have hpos := hiff x
    have hneg := hiff (-x)
    simp only [map_neg, Left.nonneg_neg_iff] at hneg
    constructor
    · intro h
      have h1 : 0 ≤ l₂ x := hpos.mp (le_of_eq h.symm)
      have h2 : l₂ x ≤ 0 := hneg.mp (le_of_eq h)
      linarith
    · intro h
      have h1 : 0 ≤ l₁ x := hpos.mpr (le_of_eq h.symm)
      have h2 : l₁ x ≤ 0 := hneg.mpr (le_of_eq h)
      linarith
  have hex : ∃ v₀ : E, 0 < l₁ v₀ := by
    by_contra hno
    push Not at hno
    apply hl₁
    ext v
    simp only [LinearMap.zero_apply]
    have hv1 : l₁ v ≤ 0 := hno v
    have hv2 : -l₁ v ≤ 0 := by simpa using hno (-v)
    linarith [hv1, hv2]
  obtain ⟨v₀, hv₀_pos⟩ := hex
  have hv₀_l₂_nonneg : 0 ≤ l₂ v₀ := (hiff v₀).mp hv₀_pos.le
  have hv₀_l₂_ne : l₂ v₀ ≠ 0 := fun h0 ↦ hv₀_pos.ne' ((hker v₀).mpr h0)
  have hv₀_l₂_pos : 0 < l₂ v₀ := lt_of_le_of_ne hv₀_l₂_nonneg (Ne.symm hv₀_l₂_ne)
  refine ⟨l₂ v₀ / l₁ v₀, div_pos hv₀_l₂_pos hv₀_pos, ?_⟩
  ext v
  simp only [LinearMap.smul_apply, smul_eq_mul]
  let w : E := v - (l₁ v / l₁ v₀) • v₀
  have hw₁ : l₁ w = 0 := by
    simp [w, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv₀_pos.ne']
  have hw₂ : l₂ w = 0 := (hker w).mp hw₁
  simp only [w, map_sub, map_smul, smul_eq_mul] at hw₂
  have hsub : l₂ v = (l₁ v / l₁ v₀) * l₂ v₀ := sub_eq_zero.mp hw₂
  rw [hsub]
  ring

/-- Two nonzero continuous real linear functionals on a real topological vector space whose
nonnegativity half-spaces coincide differ by a strictly positive scalar multiple. -/
theorem ContinuousLinearMap.exists_pos_smul_eq_of_nonneg_iff {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] {l₁ l₂ : E →L[ℝ] ℝ} (hl₁ : l₁ ≠ 0)
    (hiff : ∀ x : E, 0 ≤ l₁ x ↔ 0 ≤ l₂ x) :
    ∃ c : ℝ, 0 < c ∧ l₂ = c • l₁ := by
  obtain ⟨c, hc_pos, heq⟩ :=
    LinearMap.exists_pos_smul_eq_of_nonneg_iff (l₁ := l₁.toLinearMap) (l₂ := l₂.toLinearMap)
      (fun h ↦ hl₁ (ContinuousLinearMap.ext fun x ↦ DFunLike.congr_fun h x)) hiff
  refine ⟨c, hc_pos, ContinuousLinearMap.ext fun x ↦ ?_⟩
  simpa using DFunLike.congr_fun heq x

end HalfSpaceUniqueness

namespace ConvexCone

/-- Sharpness witness in `ℝ × ℝ`: the nonnegative quadrant `ConvexCone.positive ℝ (ℝ × ℝ)` is a
closed, pointed convex cone with nonempty interior, yet cannot be represented as `{x | 0 ≤ l x}`
for any single continuous linear functional `l : (ℝ × ℝ) →L[ℝ] ℝ`. -/
theorem not_eq_nonneg_halfSpace_positive_prod_real :
    ¬ ∃ l : (ℝ × ℝ) →L[ℝ] ℝ, ∀ x : ℝ × ℝ, x ∈ ConvexCone.positive ℝ (ℝ × ℝ) ↔ 0 ≤ l x := by
  rintro ⟨l, hiff⟩
  set a : ℝ := l (1, 0)
  set b : ℝ := l (0, 1)
  have hl_eval : ∀ x y : ℝ, l (x, y) = x * a + y * b := by
    intro x y
    have hxy : (x, y) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hxy, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have ha_nonneg : 0 ≤ a := (hiff (1, 0)).mp ⟨zero_le_one, le_rfl⟩
  have hb_nonneg : 0 ≤ b := (hiff (0, 1)).mp ⟨le_rfl, zero_le_one⟩
  by_cases ha0 : a = 0
  · have hmem : ((-1 : ℝ), (0 : ℝ)) ∈ ConvexCone.positive ℝ (ℝ × ℝ) :=
      (hiff (-1, 0)).mpr (by simp [hl_eval, ha0])
    have hfst : (0 : ℝ) ≤ -1 := (Prod.le_def.mp hmem).1
    linarith
  by_cases hb0 : b = 0
  · have hmem : ((0 : ℝ), (-1 : ℝ)) ∈ ConvexCone.positive ℝ (ℝ × ℝ) :=
      (hiff (0, -1)).mpr (by simp [hl_eval, hb0])
    have hsnd : (0 : ℝ) ≤ -1 := (Prod.le_def.mp hmem).2
    linarith
  have ha_pos : 0 < a := lt_of_le_of_ne ha_nonneg (Ne.symm ha0)
  have hmem : (b, -a) ∈ ConvexCone.positive ℝ (ℝ × ℝ) := by
    refine (hiff (b, -a)).mpr ?_
    rw [hl_eval]
    linarith
  have hsnd : (0 : ℝ) ≤ -a := (Prod.le_def.mp hmem).2
  linarith

end ConvexCone
