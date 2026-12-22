module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Minkowski Subtraction and Volumetric Segment Convexity

Develops the Hadwiger–Pontryagin Minkowski subtraction `Set.minkowskiSub K L = {x | x +ᵥ L ⊆ K}`
on commutative additive groups, real vector spaces, topological additive groups, and normed spaces,
and proves volumetric convexity of segment subtraction on finite-dimensional real inner product
spaces.

## Main declarations

- **Definition & translated-intersection calculus**: `Set.minkowskiSub`, `Set.minkowskiSub_def`,
  `Set.mem_minkowskiSub`, `Set.mem_minkowskiSub_iff_vadd_subset`, `Set.minkowskiSub_eq_biInter`,
  `Set.subset_minkowskiSub_iff_add_subset`, `Set.minkowskiSub_add_subset`.
- **Algebraic, order, and scaling laws**: `Set.minkowskiSub_empty`, `Set.univ_minkowskiSub`,
  `Set.empty_minkowskiSub_of_nonempty`, `Set.minkowskiSub_singleton`,
  `Set.minkowskiSub_singleton_zero`, `Set.minkowskiSub_mono`, `Set.minkowskiSub_mono_left`,
  `Set.minkowskiSub_anti_right`, `Set.vadd_minkowskiSub`, `Set.minkowskiSub_vadd`,
  `Set.inter_minkowskiSub`, `Set.minkowskiSub_union`, `Set.neg_minkowskiSub`,
  `Set.minkowskiSub_minkowskiSub`, `Set.minkowskiSub_add`, `Set.smul_minkowskiSub`,
  `Set.minkowskiSub_Icc_symm`.
- **Topological and convex preservation**: `IsClosed.minkowskiSub`,
  `IsCompact.minkowskiSub_of_isClosed`, `IsCompact.minkowskiSub`, `Convex.minkowskiSub`,
  `Convex.minkowskiSub_nonempty_iff_subset`, `Convex.minkowskiSub_smul_self`.
- **Benchmarks and hypothesis sharpness on `ℝ`**:
  `Set.minkowskiSub_Icc_neg_three_three_neg_one_one`,
  `Convex.minkowskiSub_Icc_nonempty_and_not_subset`, `Convex.minkowskiSub_smul_empty_ne`,
  `Convex.minkowskiSub_one_smul_Ici_ne`.
- **Chord-erosion integral and volumetric segment convexity**:
  `Convex.volume_real_minkowskiSub_Icc_symm`,
  `Convex.integrable_max_volume_real_lineSection_sub`,
  `Convex.volume_real_minkowskiSub_smul_segment_eq_integral`,
  `Convex.volume_real_minkowskiSub_smul_segment_eq_integral_of_ne_zero`,
  `Convex.antitoneOn_volume_real_minkowskiSub_smul_segment`,
  `Convex.convexOn_volume_real_minkowskiSub_smul_segment`,
  `Convex.convexOn_volume_real_minkowskiSub_segment_smul`.

## References

* Victor Reis, Thomas Rothvoss, *Linear-size $\ell_1$ sparsifiers*, arXiv:2606.28147 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Pointwise RealInnerProductSpace

/-! ### 1. Set-level Minkowski subtraction and algebraic calculus -/

namespace Set

section AddCommGroup

variable {E : Type*} [AddCommGroup E]

/-- The Minkowski subtraction (Hadwiger–Pontryagin difference) `K ⊖ L` of two subsets `K, L` of a
commutative additive group `E`, consisting of all `x : E` whose translate `x +ᵥ L` lies in `K`. -/
def minkowskiSub (K L : Set E) : Set E :=
  {x : E | x +ᵥ L ⊆ K}

/-- Definitional unfolding of `Set.minkowskiSub`. -/
theorem minkowskiSub_def (K L : Set E) :
    minkowskiSub K L = {x : E | x +ᵥ L ⊆ K} := (rfl)

@[simp, grind =]
theorem mem_minkowskiSub {K L : Set E} {x : E} :
    x ∈ minkowskiSub K L ↔ ∀ y ∈ L, x + y ∈ K := by
  rw [minkowskiSub_def]
  exact ⟨fun h y hy ↦ h ⟨y, hy, rfl⟩, fun h _ ⟨y, hy, hxy⟩ ↦ hxy ▸ h y hy⟩

/-- Membership in `Set.minkowskiSub K L` is equivalent to the translate inclusion `x +ᵥ L ⊆ K`. -/
theorem mem_minkowskiSub_iff_vadd_subset {K L : Set E} {x : E} :
    x ∈ minkowskiSub K L ↔ x +ᵥ L ⊆ K := (Iff.rfl)

/-- Translated-intersection representation of Minkowski subtraction:
`Set.minkowskiSub K L = ⋂ y ∈ L, (-y) +ᵥ K`. -/
theorem minkowskiSub_eq_biInter (K L : Set E) :
    minkowskiSub K L = ⋂ y ∈ L, (-y) +ᵥ K := by
  ext x
  simp only [mem_minkowskiSub, mem_iInter, mem_vadd_set, vadd_eq_add]
  exact ⟨fun h y hy ↦ ⟨x + y, h y hy, by abel⟩,
    fun h y hy ↦ by
      obtain ⟨k, hk, hky⟩ := h y hy
      rwa [← hky, show -y + k + y = k by abel]⟩

/-- Galois adjunction between Minkowski addition and Minkowski subtraction:
`M ⊆ Set.minkowskiSub K L` holds if and only if `M + L ⊆ K`. -/
theorem subset_minkowskiSub_iff_add_subset {M K L : Set E} :
    M ⊆ minkowskiSub K L ↔ M + L ⊆ K := by
  constructor
  · rintro h _ ⟨x, hx, y, hy, rfl⟩
    exact mem_minkowskiSub.mp (h hx) y hy
  · intro h x hx
    exact mem_minkowskiSub.mpr fun y hy ↦ h ⟨x, hx, y, hy, rfl⟩

/-- Counit inclusion `(K ⊖ L) + L ⊆ K` for Minkowski subtraction. -/
theorem minkowskiSub_add_subset (K L : Set E) :
    minkowskiSub K L + L ⊆ K :=
  subset_minkowskiSub_iff_add_subset.mp Subset.rfl

@[simp]
theorem minkowskiSub_empty (K : Set E) : minkowskiSub K ∅ = univ := by
  ext x; simp

@[simp]
theorem univ_minkowskiSub (L : Set E) : minkowskiSub univ L = univ := by
  ext x; simp

/-- Subtracting any nonempty set from `∅` yields `∅`. -/
theorem empty_minkowskiSub_of_nonempty {L : Set E} (hL : L.Nonempty) :
    minkowskiSub ∅ L = ∅ := by
  obtain ⟨y, hy⟩ := hL
  ext x
  simp only [mem_minkowskiSub, mem_empty_iff_false, iff_false, not_forall]
  exact ⟨y, hy, id⟩

/-- Minkowski subtraction by a singleton `{y}` is translation by `-y`. -/
theorem minkowskiSub_singleton (K : Set E) (y : E) :
    minkowskiSub K {y} = (-y) +ᵥ K := by
  simp [minkowskiSub_eq_biInter]

@[simp]
theorem minkowskiSub_singleton_zero (K : Set E) :
    minkowskiSub K {0} = K := by
  simp [minkowskiSub_singleton]

/-- `Set.minkowskiSub` is covariant in its first argument and contravariant in its second. -/
@[gcongr]
theorem minkowskiSub_mono {K₁ K₂ L₁ L₂ : Set E} (hK : K₁ ⊆ K₂) (hL : L₂ ⊆ L₁) :
    minkowskiSub K₁ L₁ ⊆ minkowskiSub K₂ L₂ := fun _ hx ↦
  mem_minkowskiSub.mpr fun y hy ↦ hK (mem_minkowskiSub.mp hx y (hL hy))

/-- `Set.minkowskiSub` is monotone in its left argument. -/
theorem minkowskiSub_mono_left {K₁ K₂ L : Set E} (hK : K₁ ⊆ K₂) :
    minkowskiSub K₁ L ⊆ minkowskiSub K₂ L :=
  minkowskiSub_mono hK Subset.rfl

/-- `Set.minkowskiSub` is antitone in its right argument. -/
theorem minkowskiSub_anti_right {K L₁ L₂ : Set E} (hL : L₁ ⊆ L₂) :
    minkowskiSub K L₂ ⊆ minkowskiSub K L₁ :=
  minkowskiSub_mono Subset.rfl hL

/-- Translating the minuend shifts `Set.minkowskiSub` by the same vector. -/
theorem vadd_minkowskiSub (a : E) (K L : Set E) :
    a +ᵥ minkowskiSub K L = minkowskiSub (a +ᵥ K) L := by
  ext x
  simp only [mem_vadd_set, mem_minkowskiSub, vadd_eq_add]
  constructor
  · rintro ⟨z, hz, rfl⟩ y hy
    exact ⟨z + y, hz y hy, by abel⟩
  · intro hx
    refine ⟨-a + x, fun y hy ↦ ?_, by abel⟩
    obtain ⟨k, hk, hka⟩ := hx y hy
    rwa [show -a + x + y = -a + (x + y) by abel, ← hka, neg_add_cancel_left]

/-- Translating the subtrahend by `a` shifts `Set.minkowskiSub` by `-a`. -/
theorem minkowskiSub_vadd (K : Set E) (a : E) (L : Set E) :
    minkowskiSub K (a +ᵥ L) = (-a) +ᵥ minkowskiSub K L := by
  ext x
  simp only [mem_minkowskiSub, mem_vadd_set, vadd_eq_add]
  constructor
  · intro hx
    refine ⟨a + x, fun y hy ↦ ?_, by abel⟩
    have hmem := hx (a + y) ⟨y, hy, rfl⟩
    rwa [show x + (a + y) = a + x + y by abel] at hmem
  · rintro ⟨z, hz, rfl⟩ _ ⟨y, hy, rfl⟩
    have hmem := hz y hy
    rwa [show z + y = -a + z + (a + y) by abel] at hmem

/-- `Set.minkowskiSub` distributes over binary intersection in its first argument. -/
theorem inter_minkowskiSub (K₁ K₂ L : Set E) :
    minkowskiSub (K₁ ∩ K₂) L = minkowskiSub K₁ L ∩ minkowskiSub K₂ L := by
  ext x
  simp [forall_and]

/-- `Set.minkowskiSub` converts binary union in its second argument into intersection. -/
theorem minkowskiSub_union (K L₁ L₂ : Set E) :
    minkowskiSub K (L₁ ∪ L₂) = minkowskiSub K L₁ ∩ minkowskiSub K L₂ := by
  ext x
  simp [or_imp, forall_and]

/-- Pointwise negation commutes with `Set.minkowskiSub`. -/
theorem neg_minkowskiSub (K L : Set E) :
    -(minkowskiSub K L) = minkowskiSub (-K) (-L) := by
  ext x
  simp only [mem_neg, mem_minkowskiSub]
  exact ⟨fun h y hy ↦ by simpa [show -(x + y) = -x + (-y) by abel] using h (-y) hy,
    fun h y hy ↦ by simpa [show -(x + (-y)) = -x + y by abel] using h (-y) (by simpa using hy)⟩

/-- Iterated Minkowski subtraction equals subtraction by the Minkowski sum `L + M`. -/
theorem minkowskiSub_minkowskiSub (K L M : Set E) :
    minkowskiSub (minkowskiSub K L) M = minkowskiSub K (L + M) := by
  ext x
  simp only [mem_minkowskiSub, mem_add]
  constructor
  · rintro h _ ⟨y, hy, z, hz, rfl⟩
    simpa [show x + (y + z) = x + z + y by abel] using h z hz y hy
  · intro h z hz y hy
    simpa [show x + z + y = x + (y + z) by abel] using h (y + z) ⟨y, hy, z, hz, rfl⟩

/-- Subtracting a Minkowski sum `L + M` equals iterating `Set.minkowskiSub` by `L` and `M`. -/
theorem minkowskiSub_add (K L M : Set E) :
    minkowskiSub K (L + M) = minkowskiSub (minkowskiSub K L) M :=
  (minkowskiSub_minkowskiSub K L M).symm

end AddCommGroup

section ModuleReal

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Positive scalar dilation distributes over `Set.minkowskiSub`: for `0 < c`,
`c • Set.minkowskiSub K L = Set.minkowskiSub (c • K) (c • L)`. -/
theorem smul_minkowskiSub {c : ℝ} (hc : 0 < c) (K L : Set E) :
    c • minkowskiSub K L = minkowskiSub (c • K) (c • L) := by
  have hc0 : c ≠ 0 := hc.ne'
  ext z
  simp only [mem_smul_set, mem_minkowskiSub]
  constructor
  · rintro ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨x + y, hx y hy, smul_add c x y⟩
  · intro hz
    refine ⟨c⁻¹ • z, fun y hy ↦ ?_, smul_inv_smul₀ hc0 z⟩
    obtain ⟨k, hk, hkz⟩ := hz (c • y) ⟨y, hy, rfl⟩
    have hmul : c⁻¹ • (z + c • y) = k := by
      rw [← hkz, inv_smul_smul₀ hc0]
    rw [smul_add, inv_smul_smul₀ hc0] at hmul
    rwa [hmul]

end ModuleReal

section RealIntervals

/-- On `ℝ`, subtracting a symmetric closed interval `[-c, c]` (`0 ≤ c`) from `[a, b]` shifts both
endpoints inward by `c`, yielding `[a + c, b - c]`. -/
theorem minkowskiSub_Icc_symm {a b c : ℝ} (hc : 0 ≤ c) :
    minkowskiSub (Icc a b) (Icc (-c) c) = Icc (a + c) (b - c) := by
  ext τ
  simp only [mem_minkowskiSub, mem_Icc]
  constructor
  · intro h
    have h1 := h (-c) ⟨le_rfl, by linarith⟩
    have h2 := h c ⟨by linarith, le_rfl⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩ δ ⟨hδ1, hδ2⟩
    exact ⟨by linarith, by linarith⟩

/-- Concrete 1D benchmark: `[-3, 3] ⊖ [-1, 1] = [-2, 2]` in `ℝ`. -/
theorem minkowskiSub_Icc_neg_three_three_neg_one_one :
    minkowskiSub (Icc (-3 : ℝ) 3) (Icc (-1 : ℝ) 1) = Icc (-2 : ℝ) 2 := by
  simpa using (minkowskiSub_Icc_symm (a := -3) (b := 3) (c := 1) zero_le_one).trans
    (by norm_num)

end RealIntervals

end Set

/-! ### 2. Topological closure and compactness -/

section Topology

/-- If `K` is closed in a topological additive group with continuous addition, then
`Set.minkowskiSub K L` is closed for every `L`. -/
theorem IsClosed.minkowskiSub {E : Type*} [AddCommGroup E] [TopologicalSpace E] [ContinuousAdd E]
    {K L : Set E} (hK : IsClosed K) : IsClosed (Set.minkowskiSub K L) := by
  have heq : Set.minkowskiSub K L = ⋂ y ∈ L, (fun x : E ↦ x + y) ⁻¹' K := by
    ext x; simp
  rw [heq]
  exact isClosed_biInter fun y _ ↦ hK.preimage (continuous_id.add continuous_const)

/-- If `K` is both compact and closed and `L` is nonempty, then `Set.minkowskiSub K L` is
compact. -/
theorem IsCompact.minkowskiSub_of_isClosed {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [ContinuousAdd E] {K L : Set E} (hK : IsCompact K) (hKc : IsClosed K) (hL : L.Nonempty) :
    IsCompact (Set.minkowskiSub K L) := by
  obtain ⟨y₀, hy₀⟩ := hL
  have hsub : Set.minkowskiSub K L ⊆ (fun k : E ↦ k + -y₀) '' K := fun x hx ↦
    ⟨x + y₀, Set.mem_minkowskiSub.mp hx y₀ hy₀, add_neg_cancel_right x y₀⟩
  exact (hK.image (continuous_id.add continuous_const)).of_isClosed_subset hKc.minkowskiSub hsub

/-- If `K` is compact in a Hausdorff topological additive group with continuous addition and `L` is
nonempty, then `Set.minkowskiSub K L` is compact. -/
theorem IsCompact.minkowskiSub {E : Type*} [AddCommGroup E] [TopologicalSpace E] [ContinuousAdd E]
    [T2Space E] {K L : Set E} (hK : IsCompact K) (hL : L.Nonempty) :
    IsCompact (Set.minkowskiSub K L) :=
  hK.minkowskiSub_of_isClosed hK.isClosed hL

end Topology

/-! ### 3. Convexity, symmetric nonemptiness, self-homothety, and sharpness witnesses -/

namespace Convex

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- If `K` is convex over `ℝ`, then `Set.minkowskiSub K L` is convex for every subset `L`. -/
theorem minkowskiSub {K : Set E} (hK : Convex ℝ K) (L : Set E) :
    Convex ℝ (Set.minkowskiSub K L) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  refine Set.mem_minkowskiSub.mpr fun y hy ↦ ?_
  have hcomb : a • x₁ + b • x₂ + y = a • (x₁ + y) + b • (x₂ + y) := by
    calc a • x₁ + b • x₂ + y
        = a • x₁ + b • x₂ + (a + b) • y := by rw [hab, one_smul]
      _ = a • (x₁ + y) + b • (x₂ + y) := by module
  rw [hcomb]
  exact hK (Set.mem_minkowskiSub.mp hx₁ y hy) (Set.mem_minkowskiSub.mp hx₂ y hy) ha hb hab

/-- For an origin-symmetric convex set `K` and an origin-symmetric set `L`, the Minkowski
difference `Set.minkowskiSub K L` is nonempty if and only if `L ⊆ K`. -/
theorem minkowskiSub_nonempty_iff_subset {K L : Set E}
    (hK : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K) (hL_sym : ∀ y ∈ L, -y ∈ L) :
    (Set.minkowskiSub K L).Nonempty ↔ L ⊆ K := by
  constructor
  · rintro ⟨x, hx⟩ y hy
    have hxy : x + y ∈ K := Set.mem_minkowskiSub.mp hx y hy
    have hxny : x + (-y) ∈ K := Set.mem_minkowskiSub.mp hx (-y) (hL_sym y hy)
    have hnxy : -x + y ∈ K := by
      simpa [show -(x + (-y)) = -x + y by abel] using hK_sym (x + (-y)) hxny
    have hmid : (1 / 2 : ℝ) • (x + y) + (1 / 2 : ℝ) • (-x + y) ∈ K :=
      hK hxy hnxy (by norm_num) (by norm_num) (by norm_num)
    have hmid_eq : (1 / 2 : ℝ) • (x + y) + (1 / 2 : ℝ) • (-x + y) = y := by module
    rwa [hmid_eq] at hmid
  · intro hLK
    exact ⟨0, Set.mem_minkowskiSub.mpr fun y hy ↦ by simpa using hLK hy⟩

end Module

section SelfHomothety

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Self-homothety Minkowski subtraction**: for a nonempty compact convex set `K` in a real
normed space and any `t ∈ [0, 1]`, `Set.minkowskiSub K (t • K) = (1 - t) • K`. -/
theorem minkowskiSub_smul_self {K : Set E} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    (hK_ne : K.Nonempty) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Set.minkowskiSub K (t • K) = (1 - t) • K := by
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    obtain ⟨x₀, hx₀⟩ := hK_ne
    rcases ht.1.eq_or_lt with rfl | ht0
    · have hmem : x + (0 : ℝ) • x₀ ∈ K :=
        Set.mem_minkowskiSub.mp hx ((0 : ℝ) • x₀) ⟨x₀, hx₀, rfl⟩
      simpa using hmem
    · rcases ht.2.eq_or_lt with rfl | ht1
      · have hiter : ∀ k : ℕ, x₀ + (k : ℝ) • x ∈ K := by
          intro k
          induction k with
          | zero => simpa using hx₀
          | succ k ih =>
            have hstep : x + (1 : ℝ) • (x₀ + (k : ℝ) • x) ∈ K :=
              Set.mem_minkowskiSub.mp hx _ ⟨x₀ + (k : ℝ) • x, ih, rfl⟩
            have hstep_eq : x + (1 : ℝ) • (x₀ + (k : ℝ) • x) = x₀ + ((k + 1 : ℕ) : ℝ) • x := by
              push_cast
              module
            rwa [hstep_eq] at hstep
        obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hK_comp.isBounded
        have hx_zero : x = 0 := by
          by_contra hx_ne
          have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
          obtain ⟨k, hk⟩ := exists_nat_gt ((R + ‖x₀‖) / ‖x‖)
          have hgt : R + ‖x₀‖ < (k : ℝ) * ‖x‖ := (div_lt_iff₀ hnorm_pos).mp hk
          have hmem_ball : x₀ + (k : ℝ) • x ∈ Metric.closedBall (0 : E) R := hR (hiter k)
          rw [Metric.mem_closedBall, dist_zero_right] at hmem_ball
          have hle : (k : ℝ) * ‖x‖ ≤ R + ‖x₀‖ := by
            calc (k : ℝ) * ‖x‖
                = ‖(k : ℝ) • x‖ := by rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg k)]
              _ = ‖(x₀ + (k : ℝ) • x) - x₀‖ := by rw [add_sub_cancel_left]
              _ ≤ ‖x₀ + (k : ℝ) • x‖ + ‖x₀‖ := norm_sub_le _ _
              _ ≤ R + ‖x₀‖ := by linarith
          linarith
        rw [hx_zero, sub_self]
        exact ⟨x₀, hx₀, zero_smul ℝ x₀⟩
      · have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
        let p : E := (1 - t)⁻¹ • x
        have hp_fix : x + t • p = p := by
          calc x + t • p
              = (1 - t) • p + t • p := by rw [smul_inv_smul₀ h1t_pos.ne']
            _ = ((1 - t) + t) • p := (add_smul (1 - t) t p).symm
            _ = p := by simp
        let u : ℕ → E := fun k ↦ p + (t ^ k) • (x₀ - p)
        have hu_mem : ∀ k : ℕ, u k ∈ K := by
          intro k
          induction k with
          | zero => simpa [u] using hx₀
          | succ k ih =>
            have hstep : x + t • u k ∈ K := Set.mem_minkowskiSub.mp hx (t • u k) ⟨u k, ih, rfl⟩
            have heq : x + t • u k = u (k + 1) := by
              dsimp only [u]
              calc x + t • (p + (t ^ k) • (x₀ - p))
                  = (x + t • p) + t • ((t ^ k) • (x₀ - p)) := by rw [smul_add, add_assoc]
                _ = p + (t ^ (k + 1)) • (x₀ - p) := by rw [hp_fix, smul_smul, pow_succ']
            rwa [← heq]
        have htend : Tendsto u atTop (𝓝 p) := by
          have hpow : Tendsto (fun k : ℕ ↦ t ^ k) atTop (𝓝 (0 : ℝ)) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one ht.1 ht1
          have hlim := (tendsto_const_nhds (x := p)).add
            (hpow.smul (tendsto_const_nhds (x := x₀ - p)))
          simpa [u] using hlim
        have hp_mem : p ∈ K :=
          hK_comp.isClosed.mem_of_tendsto htend (Eventually.of_forall hu_mem)
        exact ⟨p, hp_mem, smul_inv_smul₀ h1t_pos.ne' x⟩
  · rintro _ ⟨a, ha, rfl⟩
    refine Set.mem_minkowskiSub.mpr ?_
    rintro _ ⟨b, hb, rfl⟩
    exact hK_conv ha hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

end SelfHomothety

section SharpnessBenchmarks

/-- Sharpness of origin symmetry in `Convex.minkowskiSub_nonempty_iff_subset`: the compact convex
intervals `K = [1, 3]` and `L = [0, 1]` satisfy `(Set.minkowskiSub K L).Nonempty`, yet `¬ L ⊆ K`. -/
theorem minkowskiSub_Icc_nonempty_and_not_subset :
    (Set.minkowskiSub (Icc (1 : ℝ) 3) (Icc (0 : ℝ) 1)).Nonempty ∧
      ¬ (Icc (0 : ℝ) 1 ⊆ Icc (1 : ℝ) 3) := by
  refine ⟨⟨1, Set.mem_minkowskiSub.mpr fun y ⟨hy0, hy1⟩ ↦ ⟨by linarith, by linarith⟩⟩, ?_⟩
  intro hsub
  have h0 : (0 : ℝ) ∈ Icc (1 : ℝ) 3 := hsub ⟨le_rfl, zero_le_one⟩
  linarith [h0.1]

/-- Sharpness of `K.Nonempty` in `Convex.minkowskiSub_smul_self`: for `K = ∅` in `ℝ` and every
`t ∈ [0, 1]`, `Set.minkowskiSub ∅ (t • ∅) = univ ≠ (1 - t) • ∅`. -/
theorem minkowskiSub_smul_empty_ne {t : ℝ} :
    Set.minkowskiSub (∅ : Set ℝ) (t • (∅ : Set ℝ)) ≠ (1 - t) • (∅ : Set ℝ) := by
  simp

/-- Sharpness of compactness in `Convex.minkowskiSub_smul_self`: for the nonempty closed convex ray
`K = [0, ∞)` in `ℝ` at `t = 1`, `Set.minkowskiSub K ((1 : ℝ) • K) = [0, ∞) ≠ (1 - 1) • K`. -/
theorem minkowskiSub_one_smul_Ici_ne :
    Set.minkowskiSub (Ici (0 : ℝ)) ((1 : ℝ) • Ici (0 : ℝ)) ≠
      (1 - (1 : ℝ)) • Ici (0 : ℝ) := by
  intro heq
  have h1 : (1 : ℝ) ∈ Set.minkowskiSub (Ici (0 : ℝ)) ((1 : ℝ) • Ici (0 : ℝ)) := by
    rw [one_smul]
    exact Set.mem_minkowskiSub.mpr fun y hy ↦ by
      have hy0 : 0 ≤ y := hy
      change 0 ≤ 1 + y
      linarith
  rw [heq, sub_self] at h1
  obtain ⟨y, -, hy1⟩ := h1
  simp at hy1

end SharpnessBenchmarks

/-! ### 4. Volumetric convexity of segment subtraction -/

section VolumetricSegmentConvexity

private lemma smul_segment_neg_self {E : Type*} [AddCommGroup E] [Module ℝ E] (s : ℝ) (v : E) :
    s • segment ℝ (-v) v = segment ℝ (-(s • v)) (s • v) := by
  rw [segment_eq_image, segment_eq_image]
  ext z
  simp only [mem_smul_set, mem_image]
  constructor
  · rintro ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
    exact ⟨θ, hθ, by module⟩
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨(1 - θ) • (-v) + θ • v, ⟨θ, hθ, rfl⟩, by module⟩

private lemma zero_mem_segment_neg_self {E : Type*} [AddCommGroup E] [Module ℝ E] (v : E) :
    (0 : E) ∈ segment ℝ (-v) v := by
  rw [segment_eq_image]
  exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by module⟩

private lemma smul_segment_neg_self_mono {E : Type*} [AddCommGroup E] [Module ℝ E] (v : E)
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) :
    s₁ • segment ℝ (-v) v ⊆ s₂ • segment ℝ (-v) v := by
  rcases (hs₁.trans hs).eq_or_lt with hs₂0 | hs₂_pos
  · obtain rfl : s₂ = 0 := hs₂0.symm
    obtain rfl : s₁ = 0 := le_antisymm hs hs₁
    exact Subset.rfl
  · rintro _ ⟨w, hw, rfl⟩
    refine ⟨(s₁ / s₂) • w, ?_, ?_⟩
    · have h0 := zero_mem_segment_neg_self v
      have hconv : Convex ℝ (segment ℝ (-v) v) := convex_segment (-v) v
      have hmem := hconv h0 hw (sub_nonneg.mpr (div_le_one_of_le₀ hs hs₂_pos.le))
        (div_nonneg hs₁ hs₂_pos.le) (sub_add_cancel 1 (s₁ / s₂))
      simpa using hmem
    · dsimp only
      rw [smul_smul, mul_div_cancel₀ _ hs₂_pos.ne']

private lemma segment_neg_smul_eq_image_Icc {E : Type*} [AddCommGroup E] [Module ℝ E]
    (u : E) {c : ℝ} (hc : 0 ≤ c) :
    segment ℝ (-(c • u)) (c • u) = (fun δ : ℝ ↦ δ • u) '' Icc (-c) c := by
  rw [segment_eq_image]
  ext z
  simp only [mem_image]
  constructor
  · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    refine ⟨(2 * θ - 1) * c, ⟨by nlinarith, by nlinarith⟩, by module⟩
  · rintro ⟨δ, ⟨hδ1, hδ2⟩, rfl⟩
    rcases hc.eq_or_lt with rfl | hc_pos
    · obtain rfl : δ = 0 := by linarith
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    · refine ⟨(c + δ) / (2 * c),
        ⟨div_nonneg (by linarith) (by positivity),
         (div_le_iff₀ (by positivity)).mpr (by linarith)⟩, ?_⟩
      have hcoef : ((c + δ) / (2 * c) - (1 - (c + δ) / (2 * c))) * c = δ := by
        field_simp
        ring
      calc (1 - (c + δ) / (2 * c)) • -(c • u) + ((c + δ) / (2 * c)) • (c • u)
          = (((c + δ) / (2 * c) - (1 - (c + δ) / (2 * c))) * c) • u := by module
        _ = δ • u := by rw [hcoef]

/-- One-dimensional chord-erosion formula: for any compact convex subset `F ⊆ ℝ` and `c ≥ 0`,
`volume.real (Set.minkowskiSub F (Icc (-c) c)) = max (volume.real F - 2 * c) 0`. -/
theorem volume_real_minkowskiSub_Icc_symm {F : Set ℝ} (hF_conv : Convex ℝ F)
    (hF_comp : IsCompact F) {c : ℝ} (hc : 0 ≤ c) :
    volume.real (Set.minkowskiSub F (Icc (-c) c)) = max (volume.real F - 2 * c) 0 := by
  rcases F.eq_empty_or_nonempty with rfl | hF_ne
  · have hne : (Icc (-c) c).Nonempty := ⟨0, by linarith, hc⟩
    rw [Set.empty_minkowskiSub_of_nonempty hne, measureReal_empty]
    exact (max_eq_right (by linarith)).symm
  · let a : ℝ := sInf F
    let b : ℝ := sSup F
    have ha_mem : a ∈ F := hF_comp.isClosed.csInf_mem hF_ne hF_comp.bddBelow
    have hb_mem : b ∈ F := hF_comp.isClosed.csSup_mem hF_ne hF_comp.bddAbove
    have hab : a ≤ b := csInf_le hF_comp.bddBelow hb_mem
    have hF_eq : F = Icc a b := Set.Subset.antisymm
      (fun τ hτ ↦ ⟨csInf_le hF_comp.bddBelow hτ, le_csSup hF_comp.bddAbove hτ⟩)
      (hF_conv.ordConnected.out ha_mem hb_mem)
    rw [hF_eq, Set.minkowskiSub_Icc_symm hc, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal', measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    congr 1
    ring

private lemma convex_lineSection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) (u : E) (z : (ℝ ∙ u)ᗮ) :
    Convex ℝ {τ : ℝ | (z : E) + τ • u ∈ K} := by
  intro τ₁ hτ₁ τ₂ hτ₂ a b ha hb hab
  have h1 : (z : E) + τ₁ • u ∈ K := hτ₁
  have h2 : (z : E) + τ₂ • u ∈ K := hτ₂
  have hcomb : (z : E) + (a • τ₁ + b • τ₂) • u =
      a • ((z : E) + τ₁ • u) + b • ((z : E) + τ₂ • u) := by
    calc (z : E) + (a * τ₁ + b * τ₂) • u
        = (a + b) • (z : E) + (a * τ₁ + b * τ₂) • u := by rw [hab, one_smul]
      _ = a • ((z : E) + τ₁ • u) + b • ((z : E) + τ₂ • u) := by module
  change (z : E) + (a • τ₁ + b • τ₂) • u ∈ K
  rw [hcomb]
  exact hK h1 h2 ha hb hab

private lemma isCompact_lineSection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hK : IsCompact K) {u : E} (hu : ‖u‖ = 1) (z : (ℝ ∙ u)ᗮ) :
    IsCompact {τ : ℝ | (z : E) + τ • u ∈ K} := by
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hK.isBounded
  let R : ℝ := max R₀ 0
  have hcl : IsClosed {τ : ℝ | (z : E) + τ • u ∈ K} :=
    hK.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const))
  refine isCompact_Icc (a := -R) (b := R).of_isClosed_subset hcl fun τ hτ ↦ ?_
  have hball : (z : E) + τ • u ∈ Metric.closedBall (0 : E) R₀ := hR₀ hτ
  rw [Metric.mem_closedBall, dist_zero_right] at hball
  have habs : |τ| ≤ R := by
    calc |τ|
        = |⟪u, (z : E) + τ • u⟫| := by rw [TauCeti.inner_add_smul u hu z τ]
      _ ≤ ‖u‖ * ‖(z : E) + τ • u‖ := abs_real_inner_le_norm _ _
      _ = ‖(z : E) + τ • u‖ := by rw [hu, one_mul]
      _ ≤ R₀ := hball
      _ ≤ R := le_max_left _ _
  exact abs_le.mp habs

private lemma lineSection_minkowskiSub_smul_segment {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} (u : E) {c : ℝ} (hc : 0 ≤ c) (z : (ℝ ∙ u)ᗮ) :
    {τ : ℝ | (z : E) + τ • u ∈ Set.minkowskiSub K (c • segment ℝ (-u) u)} =
      Set.minkowskiSub {τ : ℝ | (z : E) + τ • u ∈ K} (Icc (-c) c) := by
  rw [smul_segment_neg_self, segment_neg_smul_eq_image_Icc u hc]
  ext τ
  simp only [Set.mem_ofPred_eq, Set.mem_minkowskiSub, Set.mem_image]
  constructor
  · intro h δ hδ
    simpa [add_assoc, ← add_smul] using h (δ • u) ⟨δ, hδ, rfl⟩
  · rintro h _ ⟨δ, hδ, rfl⟩
    simpa [add_assoc, ← add_smul] using h δ hδ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For a compact convex set `K`, a unit vector `u` (`‖u‖ = 1`), and `c ≥ 0`, the eroded chord
length `z ↦ max (volume.real {τ : ℝ | (z : E) + τ • u ∈ K} - 2 * c) 0` is integrable on the
orthogonal hyperplane `(ℝ ∙ u)ᗮ`. -/
theorem integrable_max_volume_real_lineSection_sub {K : Set E} (hK_conv : Convex ℝ K)
    (hK_comp : IsCompact K) {u : E} (hu : ‖u‖ = 1) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun z : (ℝ ∙ u)ᗮ ↦
      max (volume.real {τ : ℝ | (z : E) + τ • u ∈ K} - 2 * c) 0) volume := by
  let M : Set E := Set.minkowskiSub K (c • segment ℝ (-u) u)
  have hseg_ne : (c • segment ℝ (-u) u).Nonempty := ⟨c • 0, 0, zero_mem_segment_neg_self u, rfl⟩
  have hM_comp : IsCompact M := hK_comp.minkowskiSub hseg_ne
  have hM_null : NullMeasurableSet M volume := hM_comp.isClosed.measurableSet.nullMeasurableSet
  have hae_meas : AEMeasurable (fun z : (ℝ ∙ u)ᗮ ↦ volume {τ : ℝ | (z : E) + τ • u ∈ M}) volume :=
    TauCeti.aemeasurable_volume_lineSection u hu hM_null
  have hlint : (∫⁻ z : (ℝ ∙ u)ᗮ, volume {τ : ℝ | (z : E) + τ • u ∈ M}) ≠ ∞ := by
    rw [← TauCeti.volume_eq_lintegral_volume_lineSection u hu hM_null]
    exact hM_comp.measure_lt_top.ne
  have hint := integrable_toReal_of_lintegral_ne_top hae_meas hlint
  refine hint.congr (Eventually.of_forall fun z ↦ ?_)
  change volume.real {τ : ℝ | (z : E) + τ • u ∈ Set.minkowskiSub K (c • segment ℝ (-u) u)} = _
  rw [lineSection_minkowskiSub_smul_segment u hc z,
    volume_real_minkowskiSub_Icc_symm (convex_lineSection hK_conv u z)
      (isCompact_lineSection hK_comp hu z) hc]

/-- **Cavalieri chord-erosion formula**: for a compact convex set `K`, a unit vector `u`
(`‖u‖ = 1`), and `c ≥ 0`, the volume of `Set.minkowskiSub K (c • segment ℝ (-u) u)` is the
integral over `(ℝ ∙ u)ᗮ` of `max (volume.real {τ : ℝ | (z : E) + τ • u ∈ K} - 2 * c) 0`. -/
theorem volume_real_minkowskiSub_smul_segment_eq_integral {K : Set E} (hK_conv : Convex ℝ K)
    (hK_comp : IsCompact K) {u : E} (hu : ‖u‖ = 1) {c : ℝ} (hc : 0 ≤ c) :
    volume.real (Set.minkowskiSub K (c • segment ℝ (-u) u)) =
      ∫ z : (ℝ ∙ u)ᗮ, max (volume.real {τ : ℝ | (z : E) + τ • u ∈ K} - 2 * c) 0 := by
  let M : Set E := Set.minkowskiSub K (c • segment ℝ (-u) u)
  have hseg_ne : (c • segment ℝ (-u) u).Nonempty := ⟨c • 0, 0, zero_mem_segment_neg_self u, rfl⟩
  have hM_comp : IsCompact M := hK_comp.minkowskiSub hseg_ne
  have hM_null : NullMeasurableSet M volume := hM_comp.isClosed.measurableSet.nullMeasurableSet
  have hae_meas : AEMeasurable (fun z : (ℝ ∙ u)ᗮ ↦ volume {τ : ℝ | (z : E) + τ • u ∈ M}) volume :=
    TauCeti.aemeasurable_volume_lineSection u hu hM_null
  have hae_fin : ∀ᵐ z : (ℝ ∙ u)ᗮ ∂volume, volume {τ : ℝ | (z : E) + τ • u ∈ M} < ∞ :=
    TauCeti.ae_volume_lineSection_lt_top u hu hM_null hM_comp.measure_lt_top.ne
  calc volume.real M
      = (∫⁻ z : (ℝ ∙ u)ᗮ, volume {τ : ℝ | (z : E) + τ • u ∈ M}).toReal := by
          rw [measureReal_def, TauCeti.volume_eq_lintegral_volume_lineSection u hu hM_null]
    _ = ∫ z : (ℝ ∙ u)ᗮ, volume.real {τ : ℝ | (z : E) + τ • u ∈ M} :=
          (integral_toReal hae_meas hae_fin).symm
    _ = ∫ z : (ℝ ∙ u)ᗮ, max (volume.real {τ : ℝ | (z : E) + τ • u ∈ K} - 2 * c) 0 := by
          refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
          change volume.real
            {τ : ℝ | (z : E) + τ • u ∈ Set.minkowskiSub K (c • segment ℝ (-u) u)} = _
          rw [lineSection_minkowskiSub_smul_segment u hc z,
            volume_real_minkowskiSub_Icc_symm (convex_lineSection hK_conv u z)
              (isCompact_lineSection hK_comp hu z) hc]

/-- **Cavalieri chord-erosion formula for a nonzero vector `v`**: for a compact convex set `K`,
`v ≠ 0`, and `s ≥ 0`, with unit direction `u = ‖v‖⁻¹ • v`, the volume of
`Set.minkowskiSub K (s • segment ℝ (-v) v)` equals the integral over `(ℝ ∙ u)ᗮ` of
`max (volume.real {τ : ℝ | (z : E) + τ • u ∈ K} - 2 * ‖v‖ * s) 0`. -/
theorem volume_real_minkowskiSub_smul_segment_eq_integral_of_ne_zero {K : Set E}
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) {v : E} (hv : v ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    volume.real (Set.minkowskiSub K (s • segment ℝ (-v) v)) =
      ∫ z : (ℝ ∙ (‖v‖⁻¹ • v))ᗮ,
        max (volume.real {τ : ℝ | (z : E) + τ • (‖v‖⁻¹ • v) ∈ K} - 2 * ‖v‖ * s) 0 := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : E := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hv
  have hsv : (s * ‖v‖) • u = s • v := by
    dsimp only [u]
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hv_pos.ne', mul_one]
  have hseg : s • segment ℝ (-v) v = (s * ‖v‖) • segment ℝ (-u) u := by
    rw [smul_segment_neg_self, smul_segment_neg_self, hsv]
  rw [hseg, volume_real_minkowskiSub_smul_segment_eq_integral hK_conv hK_comp hu
    (mul_nonneg hs hv_pos.le)]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only [u]
  congr 2
  ring

/-- For any compact set `K` and vector `v`, `s ↦ volume.real (Set.minkowskiSub K (s • [-v, v]))`
is antitone on `[0, ∞)`. -/
theorem antitoneOn_volume_real_minkowskiSub_smul_segment {K : Set E} (hK_comp : IsCompact K)
    (v : E) :
    AntitoneOn (fun s : ℝ ↦ volume.real (Set.minkowskiSub K (s • segment ℝ (-v) v)))
      (Ici (0 : ℝ)) := by
  intro s₁ hs₁ s₂ _ hs
  have hsub := Set.minkowskiSub_anti_right (K := K) (smul_segment_neg_self_mono v hs₁ hs)
  have hseg_ne : (s₁ • segment ℝ (-v) v).Nonempty :=
    ⟨s₁ • 0, 0, zero_mem_segment_neg_self v, rfl⟩
  exact measureReal_mono hsub (hK_comp.minkowskiSub hseg_ne).measure_lt_top.ne

/-- **Volumetric convexity of segment subtraction**: for every compact convex subset `K` of a
finite-dimensional real inner product space `E` and every vector `v : E`, the eroded volume
`s ↦ volume.real (Set.minkowskiSub K (s • segment ℝ (-v) v))` is convex on `[0, ∞)`. -/
theorem convexOn_volume_real_minkowskiSub_smul_segment {K : Set E} (hK_conv : Convex ℝ K)
    (hK_comp : IsCompact K) (v : E) :
    ConvexOn ℝ (Ici (0 : ℝ))
      (fun s : ℝ ↦ volume.real (Set.minkowskiSub K (s • segment ℝ (-v) v))) := by
  rcases eq_or_ne v 0 with rfl | hv
  · have hconst : ∀ s : ℝ, Set.minkowskiSub K (s • segment ℝ (-(0 : E)) 0) = K := fun s ↦ by
      have h0 : s • segment ℝ (-(0 : E)) 0 = {(0 : E)} := by simp
      rw [h0, Set.minkowskiSub_singleton_zero]
    simp_rw [hconst]
    exact convexOn_const (volume.real K) (convex_Ici (0 : ℝ))
  · refine ⟨convex_Ici (0 : ℝ), fun s₁ hs₁ s₂ hs₂ a b ha hb hab ↦ ?_⟩
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : E := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := norm_smul_inv_norm hv
    let φ : ℝ → (ℝ ∙ u)ᗮ → ℝ := fun s z ↦
      max (volume.real {τ : ℝ | (z : E) + τ • u ∈ K} - 2 * (s * ‖v‖)) 0
    have hvol : ∀ s : ℝ, 0 ≤ s →
        volume.real (Set.minkowskiSub K (s • segment ℝ (-v) v)) = ∫ z : (ℝ ∙ u)ᗮ, φ s z := by
      intro s hs
      rw [volume_real_minkowskiSub_smul_segment_eq_integral_of_ne_zero hK_conv hK_comp hv hs]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only [φ, u]
      congr 2
      ring
    have hint : ∀ s : ℝ, 0 ≤ s → Integrable (φ s) volume := fun s hs ↦
      integrable_max_volume_real_lineSection_sub hK_conv hK_comp hu (mul_nonneg hs hv_pos.le)
    have hs_comb : 0 ≤ a • s₁ + b • s₂ :=
      add_nonneg (mul_nonneg ha hs₁) (mul_nonneg hb hs₂)
    have hpt : ∀ z : (ℝ ∙ u)ᗮ, φ (a • s₁ + b • s₂) z ≤ a * φ s₁ z + b * φ s₂ z := fun z ↦ by
      dsimp only [φ, smul_eq_mul]
      refine max_le ?_ (add_nonneg (mul_nonneg ha (le_max_right _ _))
        (mul_nonneg hb (le_max_right _ _)))
      have hlin : volume.real {τ : ℝ | (z : E) + τ • u ∈ K} - 2 * ((a * s₁ + b * s₂) * ‖v‖) =
          a * (volume.real {τ : ℝ | (z : E) + τ • u ∈ K} - 2 * (s₁ * ‖v‖)) +
          b * (volume.real {τ : ℝ | (z : E) + τ • u ∈ K} - 2 * (s₂ * ‖v‖)) := by
        calc volume.real {τ : ℝ | (z : E) + τ • u ∈ K} - 2 * ((a * s₁ + b * s₂) * ‖v‖)
            = (a + b) * volume.real {τ : ℝ | (z : E) + τ • u ∈ K} -
                2 * ((a * s₁ + b * s₂) * ‖v‖) := by rw [hab, one_mul]
          _ = a * (volume.real {τ : ℝ | (z : E) + τ • u ∈ K} - 2 * (s₁ * ‖v‖)) +
              b * (volume.real {τ : ℝ | (z : E) + τ • u ∈ K} - 2 * (s₂ * ‖v‖)) := by ring
      rw [hlin]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
    have hint₁ : Integrable (fun z ↦ a * φ s₁ z) volume := (hint s₁ hs₁).const_mul a
    have hint₂ : Integrable (fun z ↦ b * φ s₂ z) volume := (hint s₂ hs₂).const_mul b
    calc volume.real (Set.minkowskiSub K ((a • s₁ + b • s₂) • segment ℝ (-v) v))
        = ∫ z : (ℝ ∙ u)ᗮ, φ (a • s₁ + b • s₂) z := hvol _ hs_comb
      _ ≤ ∫ z : (ℝ ∙ u)ᗮ, (a * φ s₁ z + b * φ s₂ z) :=
          integral_mono (hint _ hs_comb) (hint₁.add hint₂) hpt
      _ = a * (∫ z : (ℝ ∙ u)ᗮ, φ s₁ z) + b * (∫ z : (ℝ ∙ u)ᗮ, φ s₂ z) := by
          rw [integral_add hint₁ hint₂, integral_const_mul, integral_const_mul]
      _ = a • volume.real (Set.minkowskiSub K (s₁ • segment ℝ (-v) v)) +
            b • volume.real (Set.minkowskiSub K (s₂ • segment ℝ (-v) v)) := by
          rw [hvol s₁ hs₁, hvol s₂ hs₂, smul_eq_mul, smul_eq_mul]

/-- **Volumetric convexity of symmetric segment subtraction** (endpoint-scaled form): for every
compact convex subset `K` of a finite-dimensional real inner product space `E` and every vector
`v : E`, `s ↦ volume.real (Set.minkowskiSub K (segment ℝ (-(s • v)) (s • v)))` is convex on
`[0, ∞)`. -/
theorem convexOn_volume_real_minkowskiSub_segment_smul {K : Set E} (hK_conv : Convex ℝ K)
    (hK_comp : IsCompact K) (v : E) :
    ConvexOn ℝ (Ici (0 : ℝ))
      (fun s : ℝ ↦ volume.real (Set.minkowskiSub K (segment ℝ (-(s • v)) (s • v)))) := by
  simp_rw [← smul_segment_neg_self]
  exact convexOn_volume_real_minkowskiSub_smul_segment hK_conv hK_comp v

end VolumetricSegmentConvexity

end Convex
