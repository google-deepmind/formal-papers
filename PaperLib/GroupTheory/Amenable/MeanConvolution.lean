module

public import PaperLib.GroupTheory.Amenable.BiInvariant
public import Mathlib.Analysis.Convex.Extreme
public import TauCeti.GroupTheory.Amenable.Complex
public import TauCeti.GroupTheory.Amenable.WeakStar
public import TauCeti.Topology.Algebra.Group.UCB.Discrete

import Mathlib.Analysis.Convex.KreinMilman
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.GroupTheory.Amenable.Abelian

/-!
# Extremal Left-Invariant Means, Mean Correlation, and Mean Convolution

For a topological group `G`, `TauCeti.Mean.toWeakDual : Mean G → WeakDual ℝ (UCB G)` identifies
left-invariant means on `TauCeti.UCB G` with a weak-*-compact convex subset
`TauCeti.Mean.leftInvariantWeakDualSet G` of the dual closed unit ball. By Bauer's maximum
principle (via weak-*-compact exposed faces and Krein–Milman), on any amenable topological group
every `f : UCB G` attains both its supremum and its infimum over left-invariant means at an
extremal left-invariant mean (`TauCeti.Mean.IsExtremalLeftInvariant`).

On a discrete group `G`, precomposition with inversion gives `TauCeti.UCB.invComp : UCB G ≃ₐ[ℝ]
UCB G` and `TauCeti.Mean.invConj : Mean G → Mean G`. We define **mean correlation**
`(UCB.meanCorr ν f g) s = ν (t ↦ f t * g (s⁻¹ * t))` and **mean convolution**
`(UCB.meanConv ν f g) s = ν (t ↦ f t * g (t⁻¹ * s))`, prove extremal Fubini factorization
`μ (UCB.meanCorr m f g) = m f * m g` and `μ (UCB.meanConv m f g) = m f * m.invConj g` whenever `m`
is extremal left-invariant and `μ` is right-invariant (hence for left-invariant `μ` on commutative
discrete `G`), extend both to `TauCeti.ComplexUCB G`, and construct sharpness witnesses on
`Multiplicative ℤ`.

## Main declarations

- `TauCeti.Mean.leftInvariantWeakDualSet`, `TauCeti.Mean.leftInvariantWeakDualSet_eq_setOf`,
  `TauCeti.Mean.convex_leftInvariantWeakDualSet`, `TauCeti.Mean.isCompact_leftInvariantWeakDualSet`
- `TauCeti.Mean.IsExtremalLeftInvariant`,
  `TauCeti.Mean.isExtremalLeftInvariant_iff_mem_extremePoints`,
  `TauCeti.Mean.exists_isExtremalLeftInvariant_apply_eq_sSup`,
  `TauCeti.Mean.exists_isExtremalLeftInvariant`,
  `TauCeti.Mean.isExtremalLeftInvariant_iff_eq_uniform`
- `TauCeti.UCB.ofBounded`, `TauCeti.UCB.invComp`, `TauCeti.Mean.invConj`,
  `TauCeti.Mean.IsLeftInvariant.invConj`, `TauCeti.Mean.IsExtremalLeftInvariant.invConj`
- `TauCeti.UCB.meanCorr`, `TauCeti.UCB.meanConv`,
  `TauCeti.Mean.IsExtremalLeftInvariant.apply_meanCorr`,
  `TauCeti.Mean.IsExtremalLeftInvariant.apply_meanCorr_of_commGroup`,
  `TauCeti.Mean.IsExtremalLeftInvariant.apply_meanConv`,
  `TauCeti.Mean.IsExtremalLeftInvariant.apply_meanConv_of_commGroup`
- `TauCeti.ComplexUCB.invComp`, `TauCeti.ComplexUCB.meanCorr`, `TauCeti.ComplexUCB.meanConv`,
  `TauCeti.Mean.IsExtremalLeftInvariant.toComplexMean_apply_meanCorr`,
  `TauCeti.Mean.IsExtremalLeftInvariant.toComplexMean_apply_meanConv`
- `TauCeti.Mean.exists_isExtremalLeftInvariant_multiplicative_int`,
  `TauCeti.Mean.exists_isLeftInvariant_not_isExtremalLeftInvariant_and_apply_meanCorr_ne`,
  `TauCeti.Mean.exists_isExtremalLeftInvariant_apply_meanConv_ne_mul_self`

## Source correspondence

- C. D. Aliprantis and K. C. Border, *Infinite Dimensional Analysis: A Hitchhiker's Guide*
  (3rd ed., Springer, 2006), Bauer maximum principle and Krein–Milman theorem.

## References

* John T. Griesmer, Anh N. Le, Thái Hoàng Lê, *Bohr sets in sumsets II: countable abelian
  groups*, arXiv:2207.04150 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Complex Filter Finset Topology
open scoped BoundedContinuousFunction BigOperators Pointwise symmDiff

/-! ### Weak-*-compact convex set of left-invariant means and extremal left-invariant means -/

namespace TauCeti.Mean

section ExtremalTopologicalGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem toWeakDual_inj {m₁ m₂ : Mean G} : m₁.toWeakDual = m₂.toWeakDual ↔ m₁ = m₂ :=
  toWeakDual_injective.eq_iff

variable (G) in
/-- The set of weak-* functionals in `WeakDual ℝ (UCB G)` arising from left-invariant means. -/
def leftInvariantWeakDualSet : Set (WeakDual ℝ (UCB G)) :=
  toWeakDual '' {m : Mean G | m.IsLeftInvariant}

theorem leftInvariantWeakDualSet_def :
    leftInvariantWeakDualSet G = toWeakDual '' {m : Mean G | m.IsLeftInvariant} := (rfl)

@[simp] theorem mem_leftInvariantWeakDualSet_iff {φ : WeakDual ℝ (UCB G)} :
    φ ∈ leftInvariantWeakDualSet G ↔ ∃ m : Mean G, m.IsLeftInvariant ∧ m.toWeakDual = φ := Iff.rfl

theorem toWeakDual_mem_leftInvariantWeakDualSet_iff {m : Mean G} :
    m.toWeakDual ∈ leftInvariantWeakDualSet G ↔ m.IsLeftInvariant :=
  toWeakDual_injective.mem_set_image

/-- Functional-analytic description of `Mean.leftInvariantWeakDualSet G` inside the dual closed
unit ball: norm at most `1`, normalization at `1`, positivity, and left-invariance. -/
theorem leftInvariantWeakDualSet_eq_setOf :
    leftInvariantWeakDualSet G =
      {φ : WeakDual ℝ (UCB G) |
        ‖WeakDual.toStrongDual φ‖ ≤ 1 ∧ φ 1 = 1 ∧ (∀ f : UCB G, 0 ≤ f → 0 ≤ φ f) ∧
          ∀ (g : G) (f : UCB G), φ (UCB.leftTranslation g f) = φ f} := by
  ext φ; constructor
  · rintro ⟨m, hm, rfl⟩
    refine ⟨by simp, by simp, fun f hf ↦ by simpa using map_nonneg m hf, fun g f ↦ ?_⟩
    simpa using hm.apply_leftTranslation g f
  · rintro ⟨_, h1, hpos, hinv⟩
    obtain ⟨m, rfl⟩ := mem_range_toWeakDual_iff.2 ⟨hpos, h1⟩
    exact ⟨m, isLeftInvariant_iff.2 fun g f ↦ by simpa using hinv g f, rfl⟩

/-- The set `Mean.leftInvariantWeakDualSet G` is convex in `WeakDual ℝ (UCB G)`. -/
theorem convex_leftInvariantWeakDualSet : Convex ℝ (leftInvariantWeakDualSet G) := by
  have himg : leftInvariantWeakDualSet G =
      StrongDual.toWeakDual '' (toContinuousLinearMap '' {m : Mean G | m.IsLeftInvariant}) := by
    ext φ; simp only [leftInvariantWeakDualSet_def, Set.mem_image, exists_exists_and_eq_and]
    exact exists_congr fun m ↦ and_congr_right fun _ ↦ Eq.congr_left
      (DFunLike.ext _ _ fun f ↦ by simp)
  rw [himg]
  exact convex_toContinuousLinearMap_image_setOf_isLeftInvariant.linear_image
    StrongDual.toWeakDual.toLinearMap

/-- The set `Mean.leftInvariantWeakDualSet G` is weak-* compact (by Banach–Alaoglu). -/
theorem isCompact_leftInvariantWeakDualSet : IsCompact (leftInvariantWeakDualSet G) :=
  isCompact_setOf_isLeftInvariant.image continuous_toWeakDual

theorem isClosed_leftInvariantWeakDualSet : IsClosed (leftInvariantWeakDualSet G) :=
  isCompact_leftInvariantWeakDualSet.isClosed

theorem leftInvariantWeakDualSet_nonempty [Amenable G] :
    (leftInvariantWeakDualSet G).Nonempty := by
  obtain ⟨m, hm⟩ := Amenable.exists_isLeftInvariant (G := G); exact ⟨m.toWeakDual, m, hm, rfl⟩

/-- A mean `m : Mean G` is an **extremal left-invariant mean** if it is left-invariant and cannot
be decomposed as an interior convex combination of distinct left-invariant means. -/
def IsExtremalLeftInvariant (m : Mean G) : Prop :=
  m.IsLeftInvariant ∧ ∀ ⦃m₁ m₂ : Mean G⦄, m₁.IsLeftInvariant → m₂.IsLeftInvariant →
    ∀ ⦃t : ℝ⦄, t ∈ Set.Ioo (0 : ℝ) 1 →
      (∀ f : UCB G, m f = t * m₁ f + (1 - t) * m₂ f) → m₁ = m ∧ m₂ = m

theorem isExtremalLeftInvariant_def (m : Mean G) :
    m.IsExtremalLeftInvariant =
      (m.IsLeftInvariant ∧ ∀ ⦃m₁ m₂ : Mean G⦄, m₁.IsLeftInvariant → m₂.IsLeftInvariant →
        ∀ ⦃t : ℝ⦄, t ∈ Set.Ioo (0 : ℝ) 1 →
          (∀ f : UCB G, m f = t * m₁ f + (1 - t) * m₂ f) → m₁ = m ∧ m₂ = m) := (rfl)

theorem isExtremalLeftInvariant_iff {m : Mean G} :
    m.IsExtremalLeftInvariant ↔
      m.IsLeftInvariant ∧ ∀ ⦃m₁ m₂ : Mean G⦄, m₁.IsLeftInvariant → m₂.IsLeftInvariant →
        ∀ ⦃t : ℝ⦄, t ∈ Set.Ioo (0 : ℝ) 1 →
          (∀ f : UCB G, m f = t * m₁ f + (1 - t) * m₂ f) → m₁ = m ∧ m₂ = m := Iff.rfl

theorem IsExtremalLeftInvariant.isLeftInvariant {m : Mean G} (hm : m.IsExtremalLeftInvariant) :
    m.IsLeftInvariant := hm.1

theorem IsExtremalLeftInvariant.eq_of_convex_comb {m m₁ m₂ : Mean G}
    (hm : m.IsExtremalLeftInvariant) (hm₁ : m₁.IsLeftInvariant) (hm₂ : m₂.IsLeftInvariant)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hcomb : ∀ f : UCB G, m f = t * m₁ f + (1 - t) * m₂ f) : m₁ = m ∧ m₂ = m :=
  hm.2 hm₁ hm₂ ht hcomb

theorem IsExtremalLeftInvariant.eq_of_midpoint {m m₁ m₂ : Mean G}
    (hm : m.IsExtremalLeftInvariant) (hm₁ : m₁.IsLeftInvariant) (hm₂ : m₂.IsLeftInvariant)
    (hmid : m = m₁.midpoint m₂) : m₁ = m ∧ m₂ = m :=
  hm.eq_of_convex_comb hm₁ hm₂ (t := 1 / 2) ⟨by norm_num, by norm_num⟩ fun f ↦ by
    rw [hmid, midpoint_apply]; ring

/-- A mean `m : Mean G` is extremal left-invariant iff `m.toWeakDual` is an extreme point of
`Mean.leftInvariantWeakDualSet G` over `ℝ`. -/
theorem isExtremalLeftInvariant_iff_mem_extremePoints {m : Mean G} :
    m.IsExtremalLeftInvariant ↔
      m.toWeakDual ∈ (leftInvariantWeakDualSet G).extremePoints ℝ := by
  rw [isExtremalLeftInvariant_iff, mem_extremePoints, toWeakDual_mem_leftInvariantWeakDualSet_iff]
  refine and_congr_right fun _ ↦
    ⟨fun h φ₁ hφ₁ φ₂ hφ₂ hseg ↦ ?_, fun h m₁ m₂ hm₁ hm₂ t ht hcomb ↦ ?_⟩
  · obtain ⟨m₁, hm₁, rfl⟩ := hφ₁; obtain ⟨m₂, hm₂, rfl⟩ := hφ₂
    obtain ⟨a, b, ha, hb, hab, hab_eq⟩ := hseg
    have hb_eq : b = 1 - a := by linarith
    have hpt : ∀ f : UCB G, m f = a * m₁ f + (1 - a) * m₂ f := fun f ↦ by
      simpa [hb_eq] using congr($(congrArg WeakDual.toStrongDual hab_eq.symm) f)
    obtain ⟨rfl, rfl⟩ := h hm₁ hm₂ ⟨ha, by linarith⟩ hpt; exact ⟨rfl, rfl⟩
  · have hseg : m.toWeakDual ∈ openSegment ℝ m₁.toWeakDual m₂.toWeakDual :=
      ⟨t, 1 - t, ht.1, sub_pos.2 ht.2, add_sub_cancel _ _,
        (WeakDual.toStrongDual_inj _ _).1
          (ContinuousLinearMap.ext fun f ↦ by simpa using (hcomb f).symm)⟩
    have heq := h m₁.toWeakDual ⟨m₁, hm₁, rfl⟩ m₂.toWeakDual ⟨m₂, hm₂, rfl⟩ hseg
    exact ⟨toWeakDual_injective heq.1, toWeakDual_injective heq.2⟩

theorem nonempty_apply_isLeftInvariant [Amenable G] (f : UCB G) :
    {μ f | (μ : Mean G) (_ : μ.IsLeftInvariant)}.Nonempty := by
  obtain ⟨μ, hμ⟩ := Amenable.exists_isLeftInvariant (G := G); exact ⟨μ f, μ, hμ, rfl⟩

theorem bddAbove_apply_isLeftInvariant (f : UCB G) :
    BddAbove {μ f | (μ : Mean G) (_ : μ.IsLeftInvariant)} :=
  ⟨‖f‖, by rintro _ ⟨μ, _, rfl⟩; exact (le_abs_self _).trans (μ.abs_apply_le_norm f)⟩

theorem bddBelow_apply_isLeftInvariant (f : UCB G) :
    BddBelow {μ f | (μ : Mean G) (_ : μ.IsLeftInvariant)} :=
  ⟨-‖f‖, by rintro _ ⟨μ, _, rfl⟩; exact neg_le_of_abs_le (μ.abs_apply_le_norm f)⟩

/-- **Bauer / Krein–Milman Supremum Attainment**: on an amenable topological group `G`, every
`f : UCB G` attains `sSup {μ f | (μ : Mean G) (_ : μ.IsLeftInvariant)}` at an extremal
left-invariant mean `m : Mean G`. -/
theorem exists_isExtremalLeftInvariant_apply_eq_sSup [Amenable G] (f : UCB G) :
    ∃ m : Mean G, m.IsExtremalLeftInvariant ∧
      m f = sSup {μ f | (μ : Mean G) (_ : μ.IsLeftInvariant)} := by
  let K : Set (WeakDual ℝ (UCB G)) := leftInvariantWeakDualSet G
  let l : StrongDual ℝ (WeakDual ℝ (UCB G)) :=
    { toLinearMap := (topDualPairing ℝ (UCB G)).flip f
      cont := WeakDual.continuous_eval continuous_id f }
  have hl_apply : ∀ φ : WeakDual ℝ (UCB G), l φ = φ f := fun _ ↦ rfl
  obtain ⟨φ₀, hφ₀K, hφ₀_max⟩ := isCompact_leftInvariantWeakDualSet.exists_isMaxOn
    leftInvariantWeakDualSet_nonempty l.continuous.continuousOn
  let F : Set (WeakDual ℝ (UCB G)) := {φ ∈ K | ∀ ψ ∈ K, l ψ ≤ l φ}
  have hF_exp : IsExposed ℝ K F := fun _ ↦ ⟨l, rfl⟩
  obtain ⟨φ, hφ_ext⟩ := (hF_exp.isCompact isCompact_leftInvariantWeakDualSet).extremePoints_nonempty
    ⟨φ₀, hφ₀K, fun ψ hψ ↦ hφ₀_max hψ⟩
  have hφ_Kext : φ ∈ K.extremePoints ℝ :=
    hF_exp.isExtreme.extremePoints_subset_extremePoints hφ_ext
  have hφ_F : φ ∈ F := extremePoints_subset hφ_ext
  obtain ⟨m, hm_inv, hm_eq⟩ := hφ_F.1
  refine ⟨m, isExtremalLeftInvariant_iff_mem_extremePoints.2 (hm_eq ▸ hφ_Kext), le_antisymm ?_ ?_⟩
  · exact le_csSup (bddAbove_apply_isLeftInvariant f) ⟨m, hm_inv, rfl⟩
  · refine csSup_le (nonempty_apply_isLeftInvariant f) ?_
    rintro _ ⟨μ, hμ, rfl⟩; simpa [hl_apply, ← hm_eq] using hφ_F.2 μ.toWeakDual ⟨μ, hμ, rfl⟩

/-- **Bauer / Krein–Milman Infimum Attainment**: on an amenable topological group `G`, every
`f : UCB G` attains `sInf {μ f | (μ : Mean G) (_ : μ.IsLeftInvariant)}` at an extremal
left-invariant mean `m : Mean G`. -/
theorem exists_isExtremalLeftInvariant_apply_eq_sInf [Amenable G] (f : UCB G) :
    ∃ m : Mean G, m.IsExtremalLeftInvariant ∧
      m f = sInf {μ f | (μ : Mean G) (_ : μ.IsLeftInvariant)} := by
  obtain ⟨m, hm, hmf⟩ := exists_isExtremalLeftInvariant_apply_eq_sSup (-f)
  have hset : {μ (-f) | (μ : Mean G) (_ : μ.IsLeftInvariant)} =
      -(({μ f | (μ : Mean G) (_ : μ.IsLeftInvariant)}) : Set ℝ) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_neg, map_neg]
    exact ⟨fun ⟨μ, hμ, h⟩ ↦ ⟨μ, hμ, neg_eq_iff_eq_neg.1 h⟩,
      fun ⟨μ, hμ, h⟩ ↦ ⟨μ, hμ, neg_eq_iff_eq_neg.2 h⟩⟩
  rw [map_neg, hset, Real.sSup_neg] at hmf; exact ⟨m, hm, by linarith⟩

/-- Every amenable topological group admits an extremal left-invariant mean on `UCB G`. -/
theorem exists_isExtremalLeftInvariant [Amenable G] : ∃ m : Mean G, m.IsExtremalLeftInvariant :=
  let ⟨m, hm, _⟩ := exists_isExtremalLeftInvariant_apply_eq_sSup (1 : UCB G); ⟨m, hm⟩

/-- On a finite topological group `G`, `Mean.uniform G` is the unique extremal left-invariant
mean. -/
theorem isExtremalLeftInvariant_uniform [Finite G] : (uniform G).IsExtremalLeftInvariant :=
  isExtremalLeftInvariant_iff.2
    ⟨isLeftInvariant_uniform, fun _ _ hm₁ hm₂ _ _ _ ↦ ⟨hm₁.eq_uniform, hm₂.eq_uniform⟩⟩

theorem IsExtremalLeftInvariant.eq_uniform [Finite G] {m : Mean G}
    (hm : m.IsExtremalLeftInvariant) : m = uniform G := hm.isLeftInvariant.eq_uniform

@[simp] theorem isExtremalLeftInvariant_iff_eq_uniform [Finite G] {m : Mean G} :
    m.IsExtremalLeftInvariant ↔ m = uniform G :=
  ⟨IsExtremalLeftInvariant.eq_uniform, fun h ↦ h ▸ isExtremalLeftInvariant_uniform⟩

end ExtremalTopologicalGroup

section CommGroupInvariance

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

private lemma rightTranslation_eq_leftTranslation_inv (g : G) (f : UCB G) :
    UCB.rightTranslation g f = UCB.leftTranslation g⁻¹ f :=
  UCB.ext fun x ↦ by rw [UCB.rightTranslation_apply, UCB.leftTranslation_apply, inv_inv, mul_comm]

/-- On a commutative topological group, right-invariance and left-invariance of means coincide. -/
theorem isRightInvariant_iff_isLeftInvariant {m : Mean G} :
    m.IsRightInvariant ↔ m.IsLeftInvariant := by
  rw [isRightInvariant_iff, isLeftInvariant_iff]
  refine ⟨fun hm g f ↦ ?_, fun hm g f ↦ by rw [rightTranslation_eq_leftTranslation_inv, hm]⟩
  have h := hm g⁻¹ f; rwa [rightTranslation_eq_leftTranslation_inv, inv_inv] at h

theorem IsLeftInvariant.isRightInvariant {m : Mean G} (hm : m.IsLeftInvariant) :
    m.IsRightInvariant := isRightInvariant_iff_isLeftInvariant.2 hm

theorem IsLeftInvariant.isBiInvariant {m : Mean G} (hm : m.IsLeftInvariant) :
    m.IsBiInvariant := isBiInvariant_iff.2 ⟨hm, hm.isRightInvariant⟩

end CommGroupInvariance

end TauCeti.Mean

/-! ### Discrete bounded functions, inversion involutions, mean correlation, and mean convolution -/

namespace TauCeti.UCB

section DiscreteInvAndConv

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- Construct an element of `UCB G` on a discrete group `G` from a bounded function `f : G → ℝ`. -/
def ofBounded (f : G → ℝ) (C : ℝ) (hC : ∀ x : G, ‖f x‖ ≤ C) : UCB G :=
  (discreteAlgEquiv G).symm (BoundedContinuousFunction.ofNormedAddCommGroupDiscrete f C hC)

theorem ofBounded_def (f : G → ℝ) (C : ℝ) (hC : ∀ x : G, ‖f x‖ ≤ C) :
    ofBounded f C hC =
      (discreteAlgEquiv G).symm (BoundedContinuousFunction.ofNormedAddCommGroupDiscrete f C hC) :=
  (rfl)

@[simp] theorem ofBounded_apply (f : G → ℝ) (C : ℝ) (hC : ∀ x : G, ‖f x‖ ≤ C) (x : G) :
    (ofBounded f C hC : G →ᵇ ℝ) x = f x := by simp [ofBounded_def]

theorem norm_ofBounded_le (f : G → ℝ) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x : G, ‖f x‖ ≤ C) :
    ‖ofBounded f C hC‖ ≤ C := by
  rw [ofBounded_def, ← discreteLinearIsometryEquiv_symm_apply, LinearIsometryEquiv.norm_map]
  exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hC0 hC

/-- Precomposition with group inversion `x ↦ x⁻¹` on a discrete group `G` as an involutive unital
algebra equivalence `UCB G ≃ₐ[ℝ] UCB G`. -/
def invComp : UCB G ≃ₐ[ℝ] UCB G := invAlgEquivOfEq ucb_eq_rightUcb_of_discreteTopology

theorem invComp_def :
    invComp (G := G) = invAlgEquivOfEq ucb_eq_rightUcb_of_discreteTopology := (rfl)

theorem invComp_eq_invAlgEquivOfEq (h : ucb G = rightUcb G) :
    invComp (G := G) = invAlgEquivOfEq h :=
  AlgEquiv.ext fun _ ↦ ext fun _ ↦ by simp [invComp_def]

@[simp] theorem invComp_apply (f : UCB G) (x : G) :
    (invComp f : G →ᵇ ℝ) x = (f : G →ᵇ ℝ) x⁻¹ := by simp [invComp_def]

@[simp] theorem invComp_symm : (invComp (G := G)).symm = invComp := by
  rw [invComp_def, invAlgEquivOfEq_symm]

@[simp] theorem invComp_invComp (f : UCB G) : invComp (invComp f) = f :=
  invAlgEquivOfEq_invAlgEquivOfEq ucb_eq_rightUcb_of_discreteTopology f

theorem norm_invComp (f : UCB G) : ‖invComp f‖ = ‖f‖ :=
  norm_invAlgEquivOfEq ucb_eq_rightUcb_of_discreteTopology f

@[simp] theorem invComp_one : invComp (1 : UCB G) = 1 := map_one invComp

@[simp] theorem invComp_le_invComp_iff {f g : UCB G} : invComp f ≤ invComp g ↔ f ≤ g :=
  invAlgEquivOfEq_le_invAlgEquivOfEq_iff ucb_eq_rightUcb_of_discreteTopology

theorem monotone_invComp : Monotone (invComp (G := G)) := fun _ _ h ↦ invComp_le_invComp_iff.2 h

@[simp] theorem invComp_leftTranslation (g : G) (f : UCB G) :
    invComp (leftTranslation g f) = rightTranslation g (invComp f) :=
  invAlgEquivOfEq_leftTranslation ucb_eq_rightUcb_of_discreteTopology g f

@[simp] theorem invComp_rightTranslation (g : G) (f : UCB G) :
    invComp (rightTranslation g f) = leftTranslation g (invComp f) :=
  invAlgEquivOfEq_rightTranslation ucb_eq_rightUcb_of_discreteTopology g f

/-- **Mean correlation** on a discrete group `G`: `(UCB.meanCorr ν f g) s = ν (f * L_s g) =
ν (t ↦ f t * g (s⁻¹ * t))`. -/
def meanCorr (ν : Mean G) (f g : UCB G) : UCB G :=
  ofBounded (fun s ↦ ν (f * leftTranslation s g)) (‖f‖ * ‖g‖) fun s ↦ by
    rw [Real.norm_eq_abs]
    calc |ν (f * leftTranslation s g)|
        ≤ ‖f * leftTranslation s g‖ := ν.abs_apply_le_norm _
      _ ≤ ‖(f : G →ᵇ ℝ)‖ * ‖(leftTranslation s g : G →ᵇ ℝ)‖ :=
          norm_mul_le (f : G →ᵇ ℝ) (leftTranslation s g : G →ᵇ ℝ)
      _ = ‖f‖ * ‖g‖ := by
          change ‖f‖ * ‖leftTranslation s g‖ = ‖f‖ * ‖g‖; rw [LinearIsometryEquiv.norm_map]

@[simp] theorem meanCorr_apply (ν : Mean G) (f g : UCB G) (s : G) :
    (meanCorr ν f g : G →ᵇ ℝ) s = ν (f * leftTranslation s g) := by simp [meanCorr]

/-- Explicit `UCB.ofBounded` formula `(meanCorr ν f g) s = ν (t ↦ f t * g (s⁻¹ * t))`. -/
theorem meanCorr_apply_eq_ofBounded (ν : Mean G) (f g : UCB G) (s : G) :
    (meanCorr ν f g : G →ᵇ ℝ) s =
      ν (ofBounded (fun t ↦ (f : G →ᵇ ℝ) t * (g : G →ᵇ ℝ) (s⁻¹ * t)) (‖f‖ * ‖g‖) fun t ↦ by
        simpa [Real.norm_eq_abs, abs_mul] using
          mul_le_mul (abs_apply_le_norm f t) (abs_apply_le_norm g (s⁻¹ * t))
            (abs_nonneg _) (norm_nonneg f)) := by
  rw [meanCorr_apply]; congr 1; ext t; simp

/-- **Mean convolution** on a discrete group `G`: `(UCB.meanConv ν f g) s =
ν (f * L_s (invComp g)) = ν (t ↦ f t * g (t⁻¹ * s))`. -/
def meanConv (ν : Mean G) (f g : UCB G) : UCB G := meanCorr ν f (invComp g)

theorem meanConv_eq_meanCorr_invComp (ν : Mean G) (f g : UCB G) :
    meanConv ν f g = meanCorr ν f (invComp g) := (rfl)

@[simp] theorem meanConv_apply (ν : Mean G) (f g : UCB G) (s : G) :
    (meanConv ν f g : G →ᵇ ℝ) s = ν (f * leftTranslation s (invComp g)) :=
  meanCorr_apply ν f (invComp g) s

theorem meanCorr_eq_meanConv_invComp (ν : Mean G) (f g : UCB G) :
    meanCorr ν f g = meanConv ν f (invComp g) := by
  rw [meanConv_eq_meanCorr_invComp, invComp_invComp]

/-- Explicit `UCB.ofBounded` formula `(meanConv ν f g) s = ν (t ↦ f t * g (t⁻¹ * s))`. -/
theorem meanConv_apply_eq_ofBounded (ν : Mean G) (f g : UCB G) (s : G) :
    (meanConv ν f g : G →ᵇ ℝ) s =
      ν (ofBounded (fun t ↦ (f : G →ᵇ ℝ) t * (g : G →ᵇ ℝ) (t⁻¹ * s)) (‖f‖ * ‖g‖) fun t ↦ by
        simpa [Real.norm_eq_abs, abs_mul] using
          mul_le_mul (abs_apply_le_norm f t) (abs_apply_le_norm g (t⁻¹ * s))
            (abs_nonneg _) (norm_nonneg f)) := by
  rw [meanConv_apply]; congr 1; ext t; simp

@[simp] theorem meanCorr_add_left (ν : Mean G) (f₁ f₂ g : UCB G) :
    meanCorr ν (f₁ + f₂) g = meanCorr ν f₁ g + meanCorr ν f₂ g := ext fun _ ↦ by simp [add_mul]

@[simp] theorem meanCorr_add_right (ν : Mean G) (f g₁ g₂ : UCB G) :
    meanCorr ν f (g₁ + g₂) = meanCorr ν f g₁ + meanCorr ν f g₂ := ext fun _ ↦ by simp [mul_add]

@[simp] theorem meanCorr_smul_left (ν : Mean G) (c : ℝ) (f g : UCB G) :
    meanCorr ν (c • f) g = c • meanCorr ν f g := ext fun _ ↦ by simp

@[simp] theorem meanCorr_smul_right (ν : Mean G) (c : ℝ) (f g : UCB G) :
    meanCorr ν f (c • g) = c • meanCorr ν f g := ext fun _ ↦ by simp

@[simp] theorem meanCorr_zero_left (ν : Mean G) (g : UCB G) :
    meanCorr ν 0 g = 0 := ext fun _ ↦ by simp

@[simp] theorem meanCorr_zero_right (ν : Mean G) (f : UCB G) :
    meanCorr ν f 0 = 0 := ext fun _ ↦ by simp

@[simp] theorem meanCorr_neg_left (ν : Mean G) (f g : UCB G) :
    meanCorr ν (-f) g = -meanCorr ν f g := by simpa using meanCorr_smul_left ν (-1 : ℝ) f g

@[simp] theorem meanCorr_neg_right (ν : Mean G) (f g : UCB G) :
    meanCorr ν f (-g) = -meanCorr ν f g := by simpa using meanCorr_smul_right ν (-1 : ℝ) f g

@[simp] theorem meanCorr_sub_left (ν : Mean G) (f₁ f₂ g : UCB G) :
    meanCorr ν (f₁ - f₂) g = meanCorr ν f₁ g - meanCorr ν f₂ g := by simp [sub_eq_add_neg]

@[simp] theorem meanCorr_sub_right (ν : Mean G) (f g₁ g₂ : UCB G) :
    meanCorr ν f (g₁ - g₂) = meanCorr ν f g₁ - meanCorr ν f g₂ := by simp [sub_eq_add_neg]

@[simp] theorem meanConv_add_left (ν : Mean G) (f₁ f₂ g : UCB G) :
    meanConv ν (f₁ + f₂) g = meanConv ν f₁ g + meanConv ν f₂ g := by
  simp [meanConv_eq_meanCorr_invComp]

@[simp] theorem meanConv_add_right (ν : Mean G) (f g₁ g₂ : UCB G) :
    meanConv ν f (g₁ + g₂) = meanConv ν f g₁ + meanConv ν f g₂ := by
  simp [meanConv_eq_meanCorr_invComp]

@[simp] theorem meanConv_smul_left (ν : Mean G) (c : ℝ) (f g : UCB G) :
    meanConv ν (c • f) g = c • meanConv ν f g := by simp [meanConv_eq_meanCorr_invComp]

@[simp] theorem meanConv_smul_right (ν : Mean G) (c : ℝ) (f g : UCB G) :
    meanConv ν f (c • g) = c • meanConv ν f g := by simp [meanConv_eq_meanCorr_invComp]

@[simp] theorem meanConv_zero_left (ν : Mean G) (g : UCB G) :
    meanConv ν 0 g = 0 := by simp [meanConv_eq_meanCorr_invComp]

@[simp] theorem meanConv_zero_right (ν : Mean G) (f : UCB G) :
    meanConv ν f 0 = 0 := by simp [meanConv_eq_meanCorr_invComp]

@[simp] theorem meanConv_sub_left (ν : Mean G) (f₁ f₂ g : UCB G) :
    meanConv ν (f₁ - f₂) g = meanConv ν f₁ g - meanConv ν f₂ g := by
  simp [meanConv_eq_meanCorr_invComp]

@[simp] theorem meanConv_sub_right (ν : Mean G) (f g₁ g₂ : UCB G) :
    meanConv ν f (g₁ - g₂) = meanConv ν f g₁ - meanConv ν f g₂ := by
  simp [meanConv_eq_meanCorr_invComp]

/-- Submultiplicative supremum-norm bounds and positivity for `UCB.meanCorr` and `UCB.meanConv`. -/
theorem norm_meanCorr_le (ν : Mean G) (f g : UCB G) : ‖meanCorr ν f g‖ ≤ ‖f‖ * ‖g‖ :=
  norm_ofBounded_le _ (mul_nonneg (norm_nonneg f) (norm_nonneg g)) _

theorem norm_meanConv_le (ν : Mean G) (f g : UCB G) : ‖meanConv ν f g‖ ≤ ‖f‖ * ‖g‖ := by
  rw [meanConv_eq_meanCorr_invComp, ← norm_invComp g]; exact norm_meanCorr_le ν f (invComp g)

theorem meanCorr_nonneg (ν : Mean G) {f g : UCB G} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    0 ≤ meanCorr ν f g := le_def.2 fun s ↦ by
  change 0 ≤ (meanCorr ν f g : G →ᵇ ℝ) s; rw [meanCorr_apply]
  refine map_nonneg ν (le_def.2 fun t ↦ ?_)
  have hft : 0 ≤ (f : G →ᵇ ℝ) t := by simpa using le_def.1 hf t
  have hgt : 0 ≤ (leftTranslation s g : G →ᵇ ℝ) t := by simpa using le_def.1 hg (s⁻¹ * t)
  simpa using mul_nonneg hft hgt

theorem meanConv_nonneg (ν : Mean G) {f g : UCB G} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    0 ≤ meanConv ν f g := meanCorr_nonneg ν hf (by simpa using monotone_invComp hg)

@[simp] theorem meanCorr_one_right (ν : Mean G) (f : UCB G) :
    meanCorr ν f 1 = algebraMap ℝ (UCB G) (ν f) := ext fun _ ↦ by simp

@[simp] theorem meanConv_one_right (ν : Mean G) (f : UCB G) :
    meanConv ν f 1 = algebraMap ℝ (UCB G) (ν f) := by simp [meanConv_eq_meanCorr_invComp]

/-- Left-translating the second argument of `UCB.meanCorr` by `x` right-translates the output. -/
@[simp] theorem meanCorr_leftTranslation_right (ν : Mean G) (x : G) (f g : UCB G) :
    meanCorr ν f (leftTranslation x g) = rightTranslation x (meanCorr ν f g) := by
  refine ext fun s ↦ ?_; rw [meanCorr_apply, rightTranslation_apply, meanCorr_apply]
  congr 2; ext t; simp

end DiscreteInvAndConv

section CommGroupConvEquivariance

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [DiscreteTopology G]

/-- On a commutative discrete group, `UCB.meanConv` is equivariant in its right argument under left
translation: `meanConv ν f (leftTranslation x g) = leftTranslation x (meanConv ν f g)`. -/
@[simp] theorem meanConv_leftTranslation_right (ν : Mean G) (x : G) (f g : UCB G) :
    meanConv ν f (leftTranslation x g) = leftTranslation x (meanConv ν f g) := by
  refine ext fun s ↦ ?_; rw [meanConv_apply, leftTranslation_apply, meanConv_apply]
  congr 2; refine ext fun t ↦ ?_
  rw [leftTranslation_apply, leftTranslation_apply, invComp_apply, leftTranslation_apply,
    invComp_apply]
  congr 1
  calc x⁻¹ * (s⁻¹ * t)⁻¹ = x⁻¹ * (t⁻¹ * s) := by simp
    _ = t⁻¹ * (x⁻¹ * s) := by rw [mul_left_comm]
    _ = ((x⁻¹ * s)⁻¹ * t)⁻¹ := by simp

theorem meanCorr_leftTranslation_right_comm (ν : Mean G) (x : G) (f g : UCB G) :
    meanCorr ν f (leftTranslation x g) = leftTranslation x⁻¹ (meanCorr ν f g) :=
  ext fun _ ↦ by
    rw [meanCorr_leftTranslation_right, rightTranslation_apply, leftTranslation_apply, inv_inv,
      mul_comm]

end CommGroupConvEquivariance

end TauCeti.UCB

namespace TauCeti.Mean

section InvConjAndFubini

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- Dual inversion involution `m ↦ m.invConj` on `Mean G` for a discrete group `G`, defined by
`m.invConj f = m (UCB.invComp f)`. -/
def invConj (m : Mean G) : Mean G := m.invOfEq ucb_eq_rightUcb_of_discreteTopology

theorem invConj_def (m : Mean G) :
    m.invConj = m.invOfEq ucb_eq_rightUcb_of_discreteTopology := (rfl)

theorem invConj_eq_invOfEq (h : ucb G = rightUcb G) (m : Mean G) :
    m.invConj = m.invOfEq h :=
  ext fun f ↦ by simp [invConj_def, ← UCB.invComp_eq_invAlgEquivOfEq h]

@[simp] theorem invConj_apply (m : Mean G) (f : UCB G) :
    m.invConj f = m (UCB.invComp f) := by simp [invConj_def, UCB.invComp_def]

@[simp] theorem invConj_invConj (m : Mean G) : m.invConj.invConj = m :=
  invOfEq_invOfEq ucb_eq_rightUcb_of_discreteTopology m

theorem invConj_injective : Function.Injective (invConj (G := G)) :=
  Function.LeftInverse.injective invConj_invConj

@[simp] theorem isRightInvariant_invConj_iff {m : Mean G} :
    m.invConj.IsRightInvariant ↔ m.IsLeftInvariant :=
  isRightInvariant_invOfEq_iff ucb_eq_rightUcb_of_discreteTopology

theorem isLeftInvariant_invConj_iff {m : Mean G} :
    m.invConj.IsLeftInvariant ↔ m.IsRightInvariant :=
  isLeftInvariant_invOfEq_iff ucb_eq_rightUcb_of_discreteTopology

theorem IsLeftInvariant.isRightInvariant_invConj {m : Mean G} (hm : m.IsLeftInvariant) :
    m.invConj.IsRightInvariant := isRightInvariant_invConj_iff.2 hm

theorem IsRightInvariant.isLeftInvariant_invConj {m : Mean G} (hm : m.IsRightInvariant) :
    m.invConj.IsLeftInvariant := isLeftInvariant_invConj_iff.2 hm

@[simp] theorem invConj_midpoint (m₁ m₂ : Mean G) :
    (m₁.midpoint m₂).invConj = m₁.invConj.midpoint m₂.invConj :=
  invOfEq_midpoint ucb_eq_rightUcb_of_discreteTopology m₁ m₂

@[simp] theorem IsLeftInvariant.meanCorr_one_left {ν : Mean G} (hν : ν.IsLeftInvariant)
    (g : UCB G) : UCB.meanCorr ν 1 g = algebraMap ℝ (UCB G) (ν g) :=
  UCB.ext fun _ ↦ by simp [hν.apply_leftTranslation]

@[simp] theorem IsLeftInvariant.meanConv_one_left {ν : Mean G} (hν : ν.IsLeftInvariant)
    (g : UCB G) : UCB.meanConv ν 1 g = algebraMap ℝ (UCB G) (ν.invConj g) := by
  rw [UCB.meanConv_eq_meanCorr_invComp, hν.meanCorr_one_left, invConj_apply]

/-- Left-equivariance of `UCB.meanCorr ν` and `UCB.meanConv ν` in their first argument when `ν` is
left-invariant. -/
theorem IsLeftInvariant.meanCorr_leftTranslation_left {ν : Mean G} (hν : ν.IsLeftInvariant)
    (x : G) (f g : UCB G) :
    UCB.meanCorr ν (UCB.leftTranslation x f) g =
      UCB.leftTranslation x (UCB.meanCorr ν f g) := UCB.ext fun s ↦ by
  rw [UCB.meanCorr_apply, UCB.leftTranslation_apply, UCB.meanCorr_apply]
  have hshift : UCB.leftTranslation x f * UCB.leftTranslation s g =
      UCB.leftTranslation x (f * UCB.leftTranslation (x⁻¹ * s) g) := UCB.ext fun t ↦ by
    have hlhs : ((UCB.leftTranslation x f * UCB.leftTranslation s g : UCB G) : G →ᵇ ℝ) t =
        (f : G →ᵇ ℝ) (x⁻¹ * t) * (g : G →ᵇ ℝ) (s⁻¹ * t) := by simp
    have hrhs : ((UCB.leftTranslation x (f * UCB.leftTranslation (x⁻¹ * s) g) : UCB G) : G →ᵇ ℝ) t =
        (f : G →ᵇ ℝ) (x⁻¹ * t) * (UCB.leftTranslation (x⁻¹ * s) g : G →ᵇ ℝ) (x⁻¹ * t) := by simp
    rw [hlhs, hrhs, UCB.leftTranslation_apply, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
  rw [hshift, hν.apply_leftTranslation]

theorem IsLeftInvariant.meanConv_leftTranslation_left {ν : Mean G} (hν : ν.IsLeftInvariant)
    (x : G) (f g : UCB G) :
    UCB.meanConv ν (UCB.leftTranslation x f) g =
      UCB.leftTranslation x (UCB.meanConv ν f g) :=
  hν.meanCorr_leftTranslation_left x f (UCB.invComp g)

private lemma meanCorr_eq_zero_of_apply_eq_zero {m : Mean G} {f : UCB G} (hf0 : 0 ≤ f)
    (hmf : m f = 0) (g : UCB G) : UCB.meanCorr m f g = 0 := UCB.ext fun s ↦ by
  change (UCB.meanCorr m f g : G →ᵇ ℝ) s = 0; rw [UCB.meanCorr_apply]
  have hupper : f * UCB.leftTranslation s g ≤ ‖g‖ • f := UCB.le_def.2 fun t ↦ by
    have hgt : (UCB.leftTranslation s g : G →ᵇ ℝ) t ≤ ‖g‖ := by
      simpa using (le_abs_self _).trans (UCB.abs_apply_le_norm g (s⁻¹ * t))
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hgt (UCB.le_def.1 hf0 t)
  have hlower : -(‖g‖ • f) ≤ f * UCB.leftTranslation s g := UCB.le_def.2 fun t ↦ by
    have hgt : -‖g‖ ≤ (UCB.leftTranslation s g : G →ᵇ ℝ) t := by
      simpa using neg_le_of_abs_le (UCB.abs_apply_le_norm g (s⁻¹ * t))
    simpa [mul_comm, neg_mul] using mul_le_mul_of_nonneg_left hgt (UCB.le_def.1 hf0 t)
  exact le_antisymm (by simpa [hmf] using OrderHomClass.mono m hupper)
    (by simpa [hmf] using OrderHomClass.mono m hlower)

private def weightedCorrMean (m μ : Mean G) (f : UCB G) (hf0 : 0 ≤ f) (hmf : 0 < m f) : Mean G :=
  mk₀
    { toFun h := (m f)⁻¹ * μ (UCB.meanCorr m f h)
      map_add' _ _ := by simp only [UCB.meanCorr_add_right, map_add]; ring
      map_smul' _ _ := by
        simp only [UCB.meanCorr_smul_right, map_smul, smul_eq_mul, RingHom.id_apply]; ring }
    (fun _ hh ↦ mul_nonneg (inv_nonneg.2 hmf.le) (map_nonneg μ (UCB.meanCorr_nonneg m hf0 hh)))
    (by simp [hmf.ne'])

private lemma weightedCorrMean_apply (m μ : Mean G) (f : UCB G) (hf0 : 0 ≤ f) (hmf : 0 < m f)
    (h : UCB G) : weightedCorrMean m μ f hf0 hmf h = (m f)⁻¹ * μ (UCB.meanCorr m f h) :=
  mk₀_apply _ _ _ h

private lemma isLeftInvariant_weightedCorrMean (m : Mean G) {μ : Mean G} (hμ : μ.IsRightInvariant)
    (f : UCB G) (hf0 : 0 ≤ f) (hmf : 0 < m f) :
    (weightedCorrMean m μ f hf0 hmf).IsLeftInvariant :=
  isLeftInvariant_iff.2 fun x h ↦ by simp [weightedCorrMean_apply, hμ.apply_rightTranslation]

private lemma apply_meanCorr_of_unitInterval {m μ : Mean G} (hm : m.IsExtremalLeftInvariant)
    (hμ : μ.IsRightInvariant) {f : UCB G} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (g : UCB G) :
    μ (UCB.meanCorr m f g) = m f * m g := by
  by_cases h0 : m f = 0
  · rw [meanCorr_eq_zero_of_apply_eq_zero hf0 h0 g, map_zero, h0, zero_mul]
  by_cases h1 : m f = 1
  · have hzero := meanCorr_eq_zero_of_apply_eq_zero (m := m) (sub_nonneg.2 hf1) (by simp [h1]) g
    have hdecomp : UCB.meanCorr m f g = UCB.meanCorr m 1 g - UCB.meanCorr m (1 - f) g := by
      rw [← UCB.meanCorr_sub_left, sub_sub_cancel]
    rw [hdecomp, hzero, sub_zero, hm.isLeftInvariant.meanCorr_one_left, map_algebraMap, h1, one_mul]
  have hmf_pos : 0 < m f := lt_of_le_of_ne (map_nonneg m hf0) (Ne.symm h0)
  have hmf_lt : m f < 1 := lt_of_le_of_ne (by simpa using OrderHomClass.mono m hf1) h1
  have hf'_nonneg : 0 ≤ 1 - f := sub_nonneg.2 hf1
  have hmf'_eq : m (1 - f) = 1 - m f := by simp
  have hmf'_pos : 0 < m (1 - f) := by linarith
  let η := weightedCorrMean m μ f hf0 hmf_pos
  let η' := weightedCorrMean m μ (1 - f) hf'_nonneg hmf'_pos
  have hcomb : ∀ h : UCB G, m h = m f * η h + (1 - m f) * η' h := fun h ↦ by
    have hsum : UCB.meanCorr m f h + UCB.meanCorr m (1 - f) h = UCB.meanCorr m 1 h := by
      rw [← UCB.meanCorr_add_left, add_sub_cancel]
    calc m h = μ (UCB.meanCorr m 1 h) := by simp [hm.isLeftInvariant.meanCorr_one_left]
      _ = μ (UCB.meanCorr m f h) + μ (UCB.meanCorr m (1 - f) h) := by rw [← hsum, map_add]
      _ = m f * η h + (1 - m f) * η' h := by
        simp [η, η', weightedCorrMean_apply, hmf'_eq, mul_inv_cancel_left₀ hmf_pos.ne',
          mul_inv_cancel_left₀ (sub_ne_zero.2 hmf_lt.ne')]
  have hη_eq : η = m := (hm.eq_of_convex_comb
    (isLeftInvariant_weightedCorrMean m hμ f hf0 hmf_pos)
    (isLeftInvariant_weightedCorrMean m hμ (1 - f) hf'_nonneg hmf'_pos)
    ⟨hmf_pos, hmf_lt⟩ hcomb).1
  have hval : (m f)⁻¹ * μ (UCB.meanCorr m f g) = m g := by
    simpa [η, weightedCorrMean_apply] using congr($hη_eq g)
  rw [← mul_inv_cancel_left₀ hmf_pos.ne' (μ (UCB.meanCorr m f g)), hval]

/-- **Extremal Fubini Factorization for Mean Correlation**: on any discrete group `G`, if
`m : Mean G` is extremal left-invariant and `μ : Mean G` is right-invariant, then
`μ (UCB.meanCorr m f g) = m f * m g` for all `f, g : UCB G`. -/
theorem IsExtremalLeftInvariant.apply_meanCorr {m μ : Mean G} (hm : m.IsExtremalLeftInvariant)
    (hμ : μ.IsRightInvariant) (f g : UCB G) :
    μ (UCB.meanCorr m f g) = m f * m g := by
  let c : ℝ := ‖f‖; let r : ℝ := 2 * c + 1
  have hc : 0 ≤ c := norm_nonneg f
  have hr_pos : 0 < r := by positivity
  let f₀ : UCB G := r⁻¹ • (f + c • 1)
  have hf₀_0 : 0 ≤ f₀ := UCB.le_def.2 fun x ↦ by
    have hfx : -c ≤ (f : G →ᵇ ℝ) x := neg_le_of_abs_le (UCB.abs_apply_le_norm f x)
    have hval : (f₀ : G →ᵇ ℝ) x = r⁻¹ * ((f : G →ᵇ ℝ) x + c) := by simp [f₀, mul_add]
    have hzero : ((0 : UCB G) : G →ᵇ ℝ) x = 0 := by simp
    rw [hzero, hval]; exact mul_nonneg (inv_nonneg.2 hr_pos.le) (by linarith)
  have hf₀_1 : f₀ ≤ 1 := UCB.le_def.2 fun x ↦ by
    have hfx : (f : G →ᵇ ℝ) x ≤ c := (le_abs_self _).trans (UCB.abs_apply_le_norm f x)
    have hval : (f₀ : G →ᵇ ℝ) x = r⁻¹ * ((f : G →ᵇ ℝ) x + c) := by simp [f₀, mul_add]
    have hone : ((1 : UCB G) : G →ᵇ ℝ) x = 1 := by simp
    rw [hval, hone, inv_mul_le_iff₀ hr_pos]; dsimp [r]; linarith
  have hf_eq : f = r • f₀ - c • 1 := by
    rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, add_sub_cancel_right]
  calc μ (UCB.meanCorr m f g)
      = r * μ (UCB.meanCorr m f₀ g) - c * μ (UCB.meanCorr m 1 g) := by
          conv_lhs => rw [hf_eq]
          simp
    _ = r * (m f₀ * m g) - c * m g := by
          rw [apply_meanCorr_of_unitInterval hm hμ hf₀_0 hf₀_1 g,
            hm.isLeftInvariant.meanCorr_one_left, map_algebraMap]
    _ = m (r • f₀ - c • 1) * m g := by simp only [map_sub, map_smul, map_one, smul_eq_mul]; ring
    _ = m f * m g := by rw [← hf_eq]

/-- **Extremal Fubini Factorization for Mean Convolution**: on any discrete group `G`, if
`m : Mean G` is extremal left-invariant and `μ : Mean G` is right-invariant, then
`μ (UCB.meanConv m f g) = m f * m.invConj g` for all `f, g : UCB G`. -/
theorem IsExtremalLeftInvariant.apply_meanConv {m μ : Mean G} (hm : m.IsExtremalLeftInvariant)
    (hμ : μ.IsRightInvariant) (f g : UCB G) :
    μ (UCB.meanConv m f g) = m f * m.invConj g := by
  rw [UCB.meanConv_eq_meanCorr_invComp, hm.apply_meanCorr hμ, invConj_apply]

end InvConjAndFubini

section CommGroupDiscrete

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [DiscreteTopology G]

/-- On a commutative discrete group, `Mean.invConj` preserves left-invariance and extremal
left-invariance. -/
theorem IsLeftInvariant.invConj {m : Mean G} (hm : m.IsLeftInvariant) :
    m.invConj.IsLeftInvariant := hm.isRightInvariant.isLeftInvariant_invConj

@[simp] theorem isLeftInvariant_invConj_iff_of_commGroup {m : Mean G} :
    m.invConj.IsLeftInvariant ↔ m.IsLeftInvariant :=
  ⟨fun h ↦ by simpa using h.invConj, IsLeftInvariant.invConj⟩

theorem IsExtremalLeftInvariant.invConj {m : Mean G} (hm : m.IsExtremalLeftInvariant) :
    m.invConj.IsExtremalLeftInvariant := by
  refine isExtremalLeftInvariant_iff.2
    ⟨hm.isLeftInvariant.invConj, fun m₁ m₂ hm₁ hm₂ t ht hcomb ↦ ?_⟩
  have hcomb' : ∀ f : UCB G, m f = t * m₁.invConj f + (1 - t) * m₂.invConj f := fun f ↦ by
    simpa [invConj_apply] using hcomb (UCB.invComp f)
  obtain ⟨h₁, h₂⟩ := hm.eq_of_convex_comb hm₁.invConj hm₂.invConj ht hcomb'
  exact ⟨by simpa using congrArg Mean.invConj h₁, by simpa using congrArg Mean.invConj h₂⟩

@[simp] theorem isExtremalLeftInvariant_invConj_iff {m : Mean G} :
    m.invConj.IsExtremalLeftInvariant ↔ m.IsExtremalLeftInvariant :=
  ⟨fun h ↦ by simpa using h.invConj, IsExtremalLeftInvariant.invConj⟩

/-- **Commutative Extremal Fubini Factorization**: on a commutative discrete group `G`, if `m` is
extremal left-invariant and `μ` is left-invariant, then `μ (UCB.meanCorr m f g) = m f * m g` and
`μ (UCB.meanConv m f g) = m f * m.invConj g`. -/
theorem IsExtremalLeftInvariant.apply_meanCorr_of_commGroup {m μ : Mean G}
    (hm : m.IsExtremalLeftInvariant) (hμ : μ.IsLeftInvariant) (f g : UCB G) :
    μ (UCB.meanCorr m f g) = m f * m g := hm.apply_meanCorr hμ.isRightInvariant f g

theorem IsExtremalLeftInvariant.apply_meanConv_of_commGroup {m μ : Mean G}
    (hm : m.IsExtremalLeftInvariant) (hμ : μ.IsLeftInvariant) (f g : UCB G) :
    μ (UCB.meanConv m f g) = m f * m.invConj g := hm.apply_meanConv hμ.isRightInvariant f g

end CommGroupDiscrete

end TauCeti.Mean

/-! ### Complex-valued discrete mean correlation, convolution, and extremal Fubini factorization -/

namespace TauCeti.ComplexUCB

section ComplexDiscrete

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]

private def invCompAux (f : ComplexUCB G) : ComplexUCB G :=
  ofReal (UCB.invComp (re f)) + I • ofReal (UCB.invComp (im f))

private lemma invCompAux_apply (f : ComplexUCB G) (x : G) :
    (invCompAux f : G →ᵇ ℂ) x = (f : G →ᵇ ℂ) x⁻¹ :=
  Complex.ext (by simp [invCompAux]) (by simp [invCompAux])

/-- Precomposition with group inversion `x ↦ x⁻¹` on `ComplexUCB G` for a discrete group `G`. -/
def invComp : ComplexUCB G ≃ₐ[ℂ] ComplexUCB G :=
  let e : ComplexUCB G →ₐ[ℂ] ComplexUCB G :=
    { toFun := invCompAux
      map_one' := ext fun _ ↦ by simp [invCompAux_apply]
      map_mul' _ _ := ext fun _ ↦ by simp [invCompAux_apply]
      map_zero' := ext fun _ ↦ by simp [invCompAux_apply]
      map_add' _ _ := ext fun _ ↦ by simp [invCompAux_apply]
      commutes' _ := ext fun _ ↦ by simp [invCompAux_apply, Algebra.algebraMap_eq_smul_one] }
  AlgEquiv.ofAlgHom e e
    (AlgHom.ext fun _ ↦ ext fun _ ↦ by simp [e, invCompAux_apply])
    (AlgHom.ext fun _ ↦ ext fun _ ↦ by simp [e, invCompAux_apply])

@[simp] theorem invComp_apply (f : ComplexUCB G) (x : G) :
    (invComp f : G →ᵇ ℂ) x = (f : G →ᵇ ℂ) x⁻¹ := invCompAux_apply f x

@[simp] theorem re_invComp (f : ComplexUCB G) : re (invComp f) = UCB.invComp (re f) :=
  UCB.ext fun _ ↦ by simp

@[simp] theorem im_invComp (f : ComplexUCB G) : im (invComp f) = UCB.invComp (im f) :=
  UCB.ext fun _ ↦ by simp

@[simp] theorem invComp_invComp (f : ComplexUCB G) : invComp (invComp f) = f := ext fun _ ↦ by simp

/-- Complex-valued discrete **mean correlation** `(meanCorr ν f g) s =
ν.toComplexMean (f * leftTranslation s g)`. -/
def meanCorr (ν : Mean G) (f g : ComplexUCB G) : ComplexUCB G :=
  ofReal (UCB.meanCorr ν (re f) (re g) - UCB.meanCorr ν (im f) (im g)) +
    I • ofReal (UCB.meanCorr ν (re f) (im g) + UCB.meanCorr ν (im f) (re g))

@[simp] theorem re_meanCorr (ν : Mean G) (f g : ComplexUCB G) :
    re (meanCorr ν f g) = UCB.meanCorr ν (re f) (re g) - UCB.meanCorr ν (im f) (im g) :=
  UCB.ext fun _ ↦ by simp [meanCorr]

@[simp] theorem im_meanCorr (ν : Mean G) (f g : ComplexUCB G) :
    im (meanCorr ν f g) = UCB.meanCorr ν (re f) (im g) + UCB.meanCorr ν (im f) (re g) :=
  UCB.ext fun _ ↦ by simp [meanCorr]

@[simp] theorem meanCorr_apply (ν : Mean G) (f g : ComplexUCB G) (s : G) :
    (meanCorr ν f g : G →ᵇ ℂ) s = ν.toComplexMean (f * leftTranslation s g) := by
  have hre : re (f * leftTranslation s g) =
      re f * UCB.leftTranslation s (re g) - im f * UCB.leftTranslation s (im g) :=
    UCB.ext fun _ ↦ by simp
  have him : im (f * leftTranslation s g) =
      re f * UCB.leftTranslation s (im g) + im f * UCB.leftTranslation s (re g) :=
    UCB.ext fun _ ↦ by simp
  exact Complex.ext (by rw [← re_apply, re_meanCorr, Mean.toComplexMean_apply, hre]; simp)
    (by rw [← im_apply, im_meanCorr, Mean.toComplexMean_apply, him]; simp)

/-- Complex-valued discrete **mean convolution** `(meanConv ν f g) s =
ν.toComplexMean (f * leftTranslation s (invComp g))`. -/
def meanConv (ν : Mean G) (f g : ComplexUCB G) : ComplexUCB G := meanCorr ν f (invComp g)

theorem meanConv_eq_meanCorr_invComp (ν : Mean G) (f g : ComplexUCB G) :
    meanConv ν f g = meanCorr ν f (invComp g) := (rfl)

@[simp] theorem meanConv_apply (ν : Mean G) (f g : ComplexUCB G) (s : G) :
    (meanConv ν f g : G →ᵇ ℂ) s = ν.toComplexMean (f * leftTranslation s (invComp g)) :=
  meanCorr_apply ν f (invComp g) s

end ComplexDiscrete

end TauCeti.ComplexUCB

namespace TauCeti.Mean

section ComplexFubini

/-- **Complex Extremal Fubini Factorization** on discrete groups for mean correlation and mean
convolution. -/
theorem IsExtremalLeftInvariant.toComplexMean_apply_meanCorr
    {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    {m μ : Mean G} (hm : m.IsExtremalLeftInvariant) (hμ : μ.IsRightInvariant)
    (f g : ComplexUCB G) :
    μ.toComplexMean (ComplexUCB.meanCorr m f g) = m.toComplexMean f * m.toComplexMean g :=
  Complex.ext (by simp [toComplexMean_apply, hm.apply_meanCorr hμ])
    (by simp [toComplexMean_apply, hm.apply_meanCorr hμ])

theorem IsExtremalLeftInvariant.toComplexMean_apply_meanConv
    {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    {m μ : Mean G} (hm : m.IsExtremalLeftInvariant) (hμ : μ.IsRightInvariant)
    (f g : ComplexUCB G) :
    μ.toComplexMean (ComplexUCB.meanConv m f g) =
      m.toComplexMean f * m.invConj.toComplexMean g := by
  rw [ComplexUCB.meanConv_eq_meanCorr_invComp, hm.toComplexMean_apply_meanCorr hμ]
  congr 1; simp [toComplexMean_apply]

theorem IsExtremalLeftInvariant.toComplexMean_apply_meanCorr_of_commGroup
    {G : Type*} [CommGroup G] [TopologicalSpace G] [DiscreteTopology G]
    {m μ : Mean G} (hm : m.IsExtremalLeftInvariant) (hμ : μ.IsLeftInvariant)
    (f g : ComplexUCB G) :
    μ.toComplexMean (ComplexUCB.meanCorr m f g) = m.toComplexMean f * m.toComplexMean g :=
  hm.toComplexMean_apply_meanCorr hμ.isRightInvariant f g

theorem IsExtremalLeftInvariant.toComplexMean_apply_meanConv_of_commGroup
    {G : Type*} [CommGroup G] [TopologicalSpace G] [DiscreteTopology G]
    {m μ : Mean G} (hm : m.IsExtremalLeftInvariant) (hμ : μ.IsLeftInvariant)
    (f g : ComplexUCB G) :
    μ.toComplexMean (ComplexUCB.meanConv m f g) =
      m.toComplexMean f * m.invConj.toComplexMean g :=
  hm.toComplexMean_apply_meanConv hμ.isRightInvariant f g

end ComplexFubini

/-! ### Concrete `[Nontrivial]` witnesses and sharpness counterexamples on `Multiplicative ℤ` -/

section MultiplicativeIntWitnesses

private def intNonnegIndicator : UCB (Multiplicative ℤ) :=
  UCB.ofBounded (fun x ↦ if 0 ≤ x.toAdd then (1 : ℝ) else 0) 1 (fun _ ↦ by split_ifs <;> norm_num)

private lemma intNonnegIndicator_apply (x : Multiplicative ℤ) :
    (intNonnegIndicator : Multiplicative ℤ →ᵇ ℝ) x = if 0 ≤ x.toAdd then 1 else 0 := by
  simp [intNonnegIndicator]

private lemma invComp_intNonnegIndicator_add_leftTranslation_one :
    UCB.invComp intNonnegIndicator +
        UCB.leftTranslation (Multiplicative.ofAdd 1) intNonnegIndicator = 1 :=
  UCB.ext fun x ↦ by
    have hlhs : ((UCB.invComp intNonnegIndicator +
        UCB.leftTranslation (Multiplicative.ofAdd 1) intNonnegIndicator :
          UCB (Multiplicative ℤ)) : Multiplicative ℤ →ᵇ ℝ) x =
        (if 0 ≤ -x.toAdd then (1 : ℝ) else 0) + (if 0 ≤ -1 + x.toAdd then 1 else 0) := by
      simp [intNonnegIndicator_apply]
    have hrhs : ((1 : UCB (Multiplicative ℤ)) : Multiplicative ℤ →ᵇ ℝ) x = 1 := by simp
    rw [hlhs, hrhs]
    by_cases hx : x.toAdd ≤ 0
    · have h2 : ¬ 0 ≤ -1 + x.toAdd := by omega
      simp [hx, h2]
    · have h2 : 0 ≤ -1 + x.toAdd := by omega
      simp [hx, h2]

private lemma invConj_apply_intNonnegIndicator {ν : Mean (Multiplicative ℤ)}
    (hν : ν.IsLeftInvariant) :
    ν.invConj intNonnegIndicator = 1 - ν intNonnegIndicator := by
  have h := congrArg ν invComp_intNonnegIndicator_add_leftTranslation_one
  rw [map_add, hν.apply_leftTranslation, map_one] at h; rw [invConj_apply]; linarith

private lemma meanCorr_intNonnegIndicator_self {ν : Mean (Multiplicative ℤ)}
    (hν : ν.IsLeftInvariant) :
    UCB.meanCorr ν intNonnegIndicator intNonnegIndicator =
      algebraMap ℝ (UCB (Multiplicative ℤ)) (ν intNonnegIndicator) := UCB.ext fun s ↦ by
  have hprod : intNonnegIndicator * UCB.leftTranslation s intNonnegIndicator =
      UCB.leftTranslation (Multiplicative.ofAdd (max 0 s.toAdd)) intNonnegIndicator :=
    UCB.ext fun x ↦ by
      have hlhs : ((intNonnegIndicator * UCB.leftTranslation s intNonnegIndicator :
          UCB (Multiplicative ℤ)) : Multiplicative ℤ →ᵇ ℝ) x =
          (if 0 ≤ x.toAdd then (1 : ℝ) else 0) * (if 0 ≤ -s.toAdd + x.toAdd then 1 else 0) := by
        simp [intNonnegIndicator_apply]
      have hrhs : ((UCB.leftTranslation (Multiplicative.ofAdd (max 0 s.toAdd)) intNonnegIndicator :
          UCB (Multiplicative ℤ)) : Multiplicative ℤ →ᵇ ℝ) x =
          if 0 ≤ -max 0 s.toAdd + x.toAdd then (1 : ℝ) else 0 := by simp [intNonnegIndicator_apply]
      rw [hlhs, hrhs]
      by_cases hx0 : 0 ≤ x.toAdd <;> by_cases hxs : 0 ≤ -s.toAdd + x.toAdd
      · have hm : 0 ≤ -max 0 s.toAdd + x.toAdd := by omega
        simp [hx0, hxs, hm]
      · have hm : ¬ 0 ≤ -max 0 s.toAdd + x.toAdd := by omega
        simp [hx0, hxs, hm]
      · have hm : ¬ 0 ≤ -max 0 s.toAdd + x.toAdd := by omega
        simp [hx0, hxs, hm]
      · have hm : ¬ 0 ≤ -max 0 s.toAdd + x.toAdd := by omega
        simp [hx0, hxs, hm]
  simp [hprod, hν.apply_leftTranslation]

private lemma exists_isExtremalLeftInvariant_apply_intNonnegIndicator_eq_one :
    ∃ m : Mean (Multiplicative ℤ), m.IsExtremalLeftInvariant ∧ m intNonnegIndicator = 1 := by
  let F (n : ℕ) : Finset (Multiplicative ℤ) := (Icc (0 : ℤ) n).image Multiplicative.ofAdd
  have hne (n : ℕ) : (F n).Nonempty := (nonempty_Icc.mpr (Int.natCast_nonneg n)).image _
  let ms (n : ℕ) : Mean (Multiplicative ℤ) := average (F n) (hne n)
  have htranslate (g : Multiplicative ℤ) (n : ℕ) :
      g • F n = ((Icc (0 : ℤ) n).image (g.toAdd + ·)).image Multiplicative.ofAdd := by
    simp only [F, smul_finset_def, image_image, smul_eq_mul]
    exact congrArg (fun k : ℤ → Multiplicative ℤ ↦ (Icc (0 : ℤ) n).image k)
      (funext fun x ↦ by simp only [Function.comp_apply, ofAdd_add, ofAdd_toAdd])
  have hlimit (g : Multiplicative ℤ) :
      Tendsto (fun n ↦ (#((g • F n) ∆ F n) : ℝ) / #(F n)) atTop (𝓝 0) := by
    simpa only [htranslate, F, ← image_symmDiff _ _ Multiplicative.ofAdd.injective,
      card_image_of_injective _ Multiplicative.ofAdd.injective] using
      Int.tendsto_card_image_add_left_Icc_symmDiff_div_card g.toAdd
  have happrox (g : Multiplicative ℤ) (f : UCB (Multiplicative ℤ)) :
      Tendsto (fun n ↦ ms n (UCB.leftTranslation g f) - ms n f) atTop (𝓝 0) :=
    squeeze_zero_norm
      (fun n ↦ by simpa only [ms, Real.norm_eq_abs, mul_div_assoc] using
        abs_average_leftTranslation_sub_le (hne n) g f)
      (by simpa using (hlimit g⁻¹).const_mul ‖f‖)
  obtain ⟨m₀, hm₀_cl, hm₀_inv⟩ := exists_mapClusterPt_isLeftInvariant happrox
  have hms_val (n : ℕ) : ms n intNonnegIndicator = 1 := by
    rw [average_apply]
    have hexp : ∀ x ∈ F n, (intNonnegIndicator : Multiplicative ℤ →ᵇ ℝ) x = 1 := by
      rintro x hx; obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
      have hk0 : 0 ≤ k := (mem_Icc.1 hk).1; simp [intNonnegIndicator_apply, hk0]
    rw [Finset.expect_congr rfl hexp, Finset.expect_const (hne n)]
  have hm₀_one : m₀ intNonnegIndicator = 1 := by
    have hcl := MapClusterPt.continuousAt_comp
      (continuous_eval_const intNonnegIndicator).continuousAt hm₀_cl
    have hconst : Tendsto (fun n ↦ ms n intNonnegIndicator) atTop (𝓝 1) := by
      simpa only [hms_val] using tendsto_const_nhds
    exact eq_of_nhds_neBot (ClusterPt.mono hcl hconst).neBot
  obtain ⟨m, hm_ext, hm_sup⟩ := exists_isExtremalLeftInvariant_apply_eq_sSup intNonnegIndicator
  refine ⟨m, hm_ext, le_antisymm ?_ ?_⟩
  · exact m.apply_le_of_forall_le fun x ↦ by rw [intNonnegIndicator_apply]; split_ifs <;> norm_num
  · rw [hm_sup]
    exact le_csSup (bddAbove_apply_isLeftInvariant intNonnegIndicator) ⟨m₀, hm₀_inv, hm₀_one⟩

/-- Concrete non-vacuity witness: the nontrivial infinite group `Multiplicative ℤ` carries an
extremal left-invariant mean. -/
theorem exists_isExtremalLeftInvariant_multiplicative_int :
    ∃ m : Mean (Multiplicative ℤ), m.IsExtremalLeftInvariant := exists_isExtremalLeftInvariant

/-- **Sharpness of Extremality in Fubini Factorization**: on `Multiplicative ℤ`, there exist two
distinct extremal left-invariant means `m₁ ≠ m₂` whose midpoint `m = m₁.midpoint m₂` is a
non-extremal left-invariant mean satisfying `m (UCB.meanCorr m f f) ≠ m f * m f`. -/
theorem exists_isLeftInvariant_not_isExtremalLeftInvariant_and_apply_meanCorr_ne :
    ∃ (m₁ m₂ : Mean (Multiplicative ℤ)) (f : UCB (Multiplicative ℤ)),
      m₁.IsExtremalLeftInvariant ∧ m₂.IsExtremalLeftInvariant ∧ m₁ ≠ m₂ ∧
        (m₁.midpoint m₂).IsLeftInvariant ∧ ¬ (m₁.midpoint m₂).IsExtremalLeftInvariant ∧
        (m₁.midpoint m₂) (UCB.meanCorr (m₁.midpoint m₂) f f) ≠
          (m₁.midpoint m₂) f * (m₁.midpoint m₂) f := by
  obtain ⟨m₁, hm₁_ext, hm₁_val⟩ := exists_isExtremalLeftInvariant_apply_intNonnegIndicator_eq_one
  let m₂ : Mean (Multiplicative ℤ) := m₁.invConj
  have hm₂_ext : m₂.IsExtremalLeftInvariant := hm₁_ext.invConj
  have hm₂_val : m₂ intNonnegIndicator = 0 := by
    simpa [m₂, hm₁_val] using invConj_apply_intNonnegIndicator hm₁_ext.isLeftInvariant
  have hne : m₁ ≠ m₂ := fun h ↦ by have := congr($h intNonnegIndicator); linarith
  let m : Mean (Multiplicative ℤ) := m₁.midpoint m₂
  have hm_inv : m.IsLeftInvariant := hm₁_ext.isLeftInvariant.midpoint hm₂_ext.isLeftInvariant
  have hm_not_ext : ¬ m.IsExtremalLeftInvariant := fun hm_ext ↦ by
    obtain ⟨h₁, h₂⟩ := hm_ext.eq_of_midpoint hm₁_ext.isLeftInvariant hm₂_ext.isLeftInvariant rfl
    exact hne (h₁.trans h₂.symm)
  have hm_val : m intNonnegIndicator = 1 / 2 := by rw [midpoint_apply, hm₁_val, hm₂_val]; norm_num
  have hcorr : m (UCB.meanCorr m intNonnegIndicator intNonnegIndicator) = 1 / 2 := by
    rw [meanCorr_intNonnegIndicator_self hm_inv, map_algebraMap, hm_val]
  refine ⟨m₁, m₂, intNonnegIndicator, hm₁_ext, hm₂_ext, hne, hm_inv, hm_not_ext, ?_⟩
  rw [hcorr, hm_val]; norm_num

/-- **Sharpness of `Mean.invConj` in Mean Convolution Factorization**: on `Multiplicative ℤ`, there
exist an extremal left-invariant mean `m` and `f : UCB (Multiplicative ℤ)` with
`m (UCB.meanConv m f f) = 0 ≠ 1 = m f * m f`. -/
theorem exists_isExtremalLeftInvariant_apply_meanConv_ne_mul_self :
    ∃ (m : Mean (Multiplicative ℤ)) (f : UCB (Multiplicative ℤ)),
      m.IsExtremalLeftInvariant ∧
        m (UCB.meanConv m f f) = 0 ∧ m f * m f = 1 ∧
        m (UCB.meanConv m f f) ≠ m f * m f := by
  obtain ⟨m, hm_ext, hm_val⟩ := exists_isExtremalLeftInvariant_apply_intNonnegIndicator_eq_one
  have hinv_val : m.invConj intNonnegIndicator = 0 := by
    simpa [hm_val] using invConj_apply_intNonnegIndicator hm_ext.isLeftInvariant
  have hconv : m (UCB.meanConv m intNonnegIndicator intNonnegIndicator) = 0 := by
    rw [hm_ext.apply_meanConv_of_commGroup hm_ext.isLeftInvariant, hm_val, hinv_val, mul_zero]
  refine ⟨m, intNonnegIndicator, hm_ext, hconv, by simp [hm_val], ?_⟩
  rw [hconv, hm_val]; norm_num

end MultiplicativeIntWitnesses

end TauCeti.Mean
