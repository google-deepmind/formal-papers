module

public import PaperLib.Optimization.ScaledRelativeGraph.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Operator Classes, SRG-Fullness, and Canonical Geometries

Set-valued operator regularity predicates, universe-polymorphic bundled Hilbert-space operators and
operator classes, canonical Scaled Relative Graph (SRG) geometries, SRG-fullness, class-level
transformation laws, two-point interpolation, and non-SRG-fullness witnesses:

- Set-valued Lipschitz continuity (`MonotoneOperator.IsSetLipschitz`), cocoercivity
  (`MonotoneOperator.IsSetCocoercive`), and $\theta$-averagedness
  (`MonotoneOperator.IsSetAveraged`), with bridges to single-valued predicates
  (`LipschitzWith`, `IsCocoercive`, `IsAveraged`).
- Bundled Hilbert-space operators (`MonotoneOperator.HilbertOperator`), class SRGs
  (`MonotoneOperator.classSRG`, `MonotoneOperator.finiteClassSRG`, `MonotoneOperator.srgSet`),
  fiber extraction (`MonotoneOperator.onSpace`), class operations (`MonotoneOperator.classSmul`,
  `MonotoneOperator.classShiftId`, `MonotoneOperator.classInv`, `MonotoneOperator.classResolvent`,
  `MonotoneOperator.classAdd`, `MonotoneOperator.classComp`, `MonotoneOperator.classOpComp`),
  SRG-fullness (`MonotoneOperator.IsSRGFull`), and canonical operator classes (`monotoneClass`,
  `stronglyMonotoneClass`, `cocoerciveClass`, `lipschitzClass`, `averagedClass`).
- Exact SRGs of canonical classes, SRG-fullness of canonical classes and arbitrary intersections,
  transformation laws and preservation of SRG-fullness, two-point interpolation
  (`MonotoneOperator.twoPointOp`), single-point operator membership, and non-SRG-fullness of
  maximal monotonicity.

## Main declarations

- `MonotoneOperator.IsSetCocoercive`, `MonotoneOperator.IsSetLipschitz`,
  `MonotoneOperator.IsSetAveraged`, `MonotoneOperator.isSetAveraged_iff_norm_sub_le`
- `MonotoneOperator.HilbertOperator`, `MonotoneOperator.classSRG`,
  `MonotoneOperator.finiteClassSRG`, `MonotoneOperator.srgSet`, `MonotoneOperator.onSpace`,
  `MonotoneOperator.classOpComp`, `MonotoneOperator.classSmul`, `MonotoneOperator.classShiftId`,
  `MonotoneOperator.classInv`, `MonotoneOperator.classResolvent`, `MonotoneOperator.classAdd`,
  `MonotoneOperator.classComp`, `MonotoneOperator.IsSRGFull`
- `MonotoneOperator.monotoneClass`, `MonotoneOperator.stronglyMonotoneClass`,
  `MonotoneOperator.cocoerciveClass`, `MonotoneOperator.lipschitzClass`,
  `MonotoneOperator.averagedClass`
- `MonotoneOperator.classSRG_lipschitzClass`, `MonotoneOperator.classSRG_averagedClass`,
  `MonotoneOperator.classSRG_monotoneClass`, `MonotoneOperator.classSRG_stronglyMonotoneClass`,
  `MonotoneOperator.classSRG_cocoerciveClass`
- `MonotoneOperator.isSRGFull_monotoneClass`, `MonotoneOperator.isSRGFull_stronglyMonotoneClass`,
  `MonotoneOperator.isSRGFull_cocoerciveClass`, `MonotoneOperator.isSRGFull_lipschitzClass`,
  `MonotoneOperator.isSRGFull_averagedClass`, `MonotoneOperator.classSRG_iInter_of_isSRGFull`,
  `MonotoneOperator.isSRGFull_iInter`
- `MonotoneOperator.classSRG_classSmul`, `MonotoneOperator.classSRG_classShiftId`,
  `MonotoneOperator.classSRG_classInv`, `MonotoneOperator.classSRG_classResolvent`,
  `MonotoneOperator.IsSRGFull.classSmul`, `MonotoneOperator.IsSRGFull.classShiftId`,
  `MonotoneOperator.IsSRGFull.classInv`, `MonotoneOperator.IsSRGFull.classResolvent`,
  `MonotoneOperator.classResolvent_monotoneClass`,
  `MonotoneOperator.classSRG_classResolvent_monotoneClass`
- `MonotoneOperator.twoPointOp`, `MonotoneOperator.srg_twoPointOp`,
  `MonotoneOperator.IsSRGFull.twoPointOp_mem`,
  `MonotoneOperator.IsSRGFull.mem_of_subsingleton_effectiveDomain`,
  `MonotoneOperator.not_isSRGFull_maximalMonotoneClass`

## References

* Ernest K. Ryu, Robert Hannah, Wotao Yin, *Scaled Relative Graphs: Nonexpansive operators via
  2D Euclidean Geometry*, arXiv:1902.09788 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open ComplexConjugate Set
open scoped InnerProductSpace NNReal Real

namespace MonotoneOperator

universe u

/-! ### Set-Valued Operator Predicates -/

section LipschitzPredicates
variable {H : Type*} [NormedAddCommGroup H]

/-- A set-valued operator `A : H → Set H` is *set-valued `L`-Lipschitz* if
`‖u - v‖ ≤ L * ‖x - y‖` for all `(x, u), (y, v) ∈ graph A`. -/
def IsSetLipschitz (L : ℝ) (A : H → Set H) : Prop :=
  ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → ‖u - v‖ ≤ L * ‖x - y‖

theorem isSetLipschitz_def (L : ℝ) (A : H → Set H) :
    IsSetLipschitz L A = ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → ‖u - v‖ ≤ L * ‖x - y‖ := rfl

@[simp, grind =] theorem isSetLipschitz_iff {L : ℝ} {A : H → Set H} :
    IsSetLipschitz L A ↔ ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → ‖u - v‖ ≤ L * ‖x - y‖ := Iff.rfl

/-- Every set-valued `L`-Lipschitz operator is at most single-valued (for any `L : ℝ`). -/
theorem IsSetLipschitz.isAtMostSingleValued {L : ℝ} {A : H → Set H} (hA : IsSetLipschitz L A) :
    IsAtMostSingleValued A :=
  isAtMostSingleValued_iff.mpr fun _ _ hu _ hv ↦ sub_eq_zero.mp <| norm_le_zero_iff.mp <| by
    simpa using hA hu hv

theorem isSetLipschitz_ofFun_iff {L : ℝ≥0} {f : H → H} :
    IsSetLipschitz (L : ℝ) (ofFun f) ↔ LipschitzWith L f := by
  rw [isSetLipschitz_iff, lipschitzWith_iff_dist_le_mul]
  simp only [mem_ofFun_iff, dist_eq_norm]
  exact ⟨fun h x y ↦ h rfl rfl, fun h x y _ _ hu hv ↦ by subst hu; subst hv; exact h x y⟩

end LipschitzPredicates

section InnerProductPredicates
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem isSetStronglyMonotone_zero_iff {A : H → Set H} :
    IsSetStronglyMonotone 0 A ↔ IsSetMonotone A := by simp

/-- A set-valued operator `A : H → Set H` on a real inner product space is *set-valued
`β`-cocoercive* if `β * ‖u - v‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ` for all `(x, u), (y, v) ∈ graph A`. -/
def IsSetCocoercive (β : ℝ) (A : H → Set H) : Prop :=
  ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → β * ‖u - v‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ

theorem isSetCocoercive_def (β : ℝ) (A : H → Set H) :
    IsSetCocoercive β A =
      ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → β * ‖u - v‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ := rfl

@[simp, grind =] theorem isSetCocoercive_iff {β : ℝ} {A : H → Set H} :
    IsSetCocoercive β A ↔
      ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → β * ‖u - v‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ := Iff.rfl

theorem isSetCocoercive_zero_iff {A : H → Set H} : IsSetCocoercive 0 A ↔ IsSetMonotone A := by simp

/-- Every set-valued `β`-cocoercive operator with `0 ≤ β` is monotone. -/
theorem IsSetCocoercive.isSetMonotone {β : ℝ} {A : H → Set H}
    (hA : IsSetCocoercive β A) (hβ : 0 ≤ β) : IsSetMonotone A :=
  fun _ _ _ _ hu hv ↦ (mul_nonneg hβ (sq_nonneg _)).trans (hA hu hv)

/-- Every set-valued `β`-cocoercive operator with `0 < β` is at most single-valued. -/
theorem IsSetCocoercive.isAtMostSingleValued {β : ℝ} {A : H → Set H}
    (hA : IsSetCocoercive β A) (hβ : 0 < β) : IsAtMostSingleValued A :=
  isAtMostSingleValued_iff.mpr fun _ u hu v hv ↦ sub_eq_zero.mp <| norm_le_zero_iff.mp <| by
    have hsq : ‖u - v‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by simpa using hA hu hv) hβ
    nlinarith [norm_nonneg (u - v)]

theorem isSetCocoercive_iff_isSetStronglyMonotone_opInv {β : ℝ} {A : H → Set H} :
    IsSetCocoercive β A ↔ IsSetStronglyMonotone β (opInv A) := by
  simp only [isSetCocoercive_iff, isSetStronglyMonotone_iff, mem_opInv_iff]
  exact ⟨fun h u v x y hx hy ↦ by rw [real_inner_comm]; exact h hx hy,
    fun h x y u v hu hv ↦ by rw [real_inner_comm]; exact h hu hv⟩

theorem isSetCocoercive_ofFun_iff {β : ℝ} {f : H → H} :
    IsSetCocoercive β (ofFun f) ↔ IsCocoercive β f := by
  simp only [isSetCocoercive_iff, mem_ofFun_iff, isCocoercive_iff]
  exact ⟨fun h x y ↦ by rw [real_inner_comm]; exact h rfl rfl,
    fun h x y _ _ hu hv ↦ by subst hu; subst hv; rw [real_inner_comm]; exact h x y⟩

/-- Every set-valued `β`-cocoercive operator with `0 < β` is `β⁻¹`-Lipschitz. -/
theorem IsSetCocoercive.isSetLipschitz {β : ℝ} {A : H → Set H}
    (hA : IsSetCocoercive β A) (hβ : 0 < β) : IsSetLipschitz β⁻¹ A := by
  intro x y u v hu hv
  rcases eq_or_ne u v with rfl | huv
  · rw [sub_self, norm_zero]; positivity
  · have hcs := (hA hu hv).trans (real_inner_le_norm (x - y) (u - v))
    exact (le_inv_mul_iff₀ hβ).mpr (le_of_mul_le_mul_right (by linarith) (norm_sub_pos_iff.mpr huv))

private lemma mem_smul_id_opAdd_iff {c : ℝ} {N : H → Set H} {x u : H} :
    u ∈ opAdd (opSmul c (ofFun id)) N x ↔ ∃ w ∈ N x, c • x + w = u := by
  simp only [mem_opAdd_iff, mem_opSmul_iff, mem_ofFun_iff, id_eq]
  exact ⟨fun ⟨_, ⟨_, h1, h2⟩, w, hw, h3⟩ ↦ ⟨w, hw, by rw [← h3, ← h2, h1]⟩,
    fun ⟨w, hw, h⟩ ↦ ⟨c • x, ⟨x, rfl, rfl⟩, w, hw, h⟩⟩

private lemma mem_smul_id_opAdd_smul_iff {c d : ℝ} {N : H → Set H} {x u : H} :
    u ∈ opAdd (opSmul c (ofFun id)) (opSmul d N) x ↔ ∃ w ∈ N x, c • x + d • w = u := by
  rw [mem_smul_id_opAdd_iff]; simp only [mem_opSmul_iff]
  exact ⟨fun ⟨_, ⟨w, hw, rfl⟩, h⟩ ↦ ⟨w, hw, h⟩, fun ⟨w, hw, h⟩ ↦ ⟨d • w, ⟨w, hw, rfl⟩, h⟩⟩

/-- A set-valued operator `A : H → Set H` on a real inner product space is *set-valued
`θ`-averaged* if `θ ∈ (0, 1)` and `A = (1 - θ) Id + θ N` for some `1`-Lipschitz `N : H → Set H`. -/
def IsSetAveraged (θ : ℝ) (A : H → Set H) : Prop :=
  θ ∈ Set.Ioo 0 1 ∧ ∃ N : H → Set H, IsSetLipschitz 1 N ∧
    A = opAdd (opSmul (1 - θ) (ofFun id)) (opSmul θ N)

theorem isSetAveraged_def (θ : ℝ) (A : H → Set H) :
    IsSetAveraged θ A = (θ ∈ Set.Ioo 0 1 ∧ ∃ N : H → Set H, IsSetLipschitz 1 N ∧
      A = opAdd (opSmul (1 - θ) (ofFun id)) (opSmul θ N)) := rfl

@[simp, grind =] theorem isSetAveraged_iff {θ : ℝ} {A : H → Set H} :
    IsSetAveraged θ A ↔ θ ∈ Set.Ioo 0 1 ∧ ∃ N : H → Set H, IsSetLipschitz 1 N ∧
      A = opAdd (opSmul (1 - θ) (ofFun id)) (opSmul θ N) := Iff.rfl

/-- Every set-valued `θ`-averaged operator is at most single-valued. -/
theorem IsSetAveraged.isAtMostSingleValued {θ : ℝ} {A : H → Set H} (hA : IsSetAveraged θ A) :
    IsAtMostSingleValued A := by
  obtain ⟨hθ, N, hN, rfl⟩ := hA; rw [opSmul_ofFun]
  exact (isAtMostSingleValued_ofFun _).opAdd
    ((isAtMostSingleValued_opSmul_iff hθ.1.ne').mpr hN.isAtMostSingleValued)

/-- Every set-valued `θ`-averaged operator is `1`-Lipschitz. -/
theorem IsSetAveraged.isSetLipschitz_one {θ : ℝ} {A : H → Set H} (hA : IsSetAveraged θ A) :
    IsSetLipschitz 1 A := by
  obtain ⟨⟨hθ0, hθ1⟩, N, hN, rfl⟩ := hA
  intro x y u v hu hv
  obtain ⟨w₁, hw₁, rfl⟩ := mem_smul_id_opAdd_smul_iff.mp hu
  obtain ⟨w₂, hw₂, rfl⟩ := mem_smul_id_opAdd_smul_iff.mp hv
  rw [one_mul]
  calc ‖((1 - θ) • x + θ • w₁) - ((1 - θ) • y + θ • w₂)‖
      = ‖(1 - θ) • (x - y) + θ • (w₁ - w₂)‖ := by rw [smul_sub, smul_sub]; abel_nf
    _ ≤ ‖(1 - θ) • (x - y)‖ + ‖θ • (w₁ - w₂)‖ := norm_add_le _ _
    _ = (1 - θ) * ‖x - y‖ + θ * ‖w₁ - w₂‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hθ1.le), abs_of_pos hθ0]
    _ ≤ (1 - θ) * ‖x - y‖ + θ * (1 * ‖x - y‖) :=
      add_le_add_right (mul_le_mul_of_nonneg_left (hN hw₁ hw₂) hθ0.le) _
    _ = ‖x - y‖ := by ring

theorem isSetAveraged_ofFun_iff {θ : ℝ} {f : H → H} :
    IsSetAveraged θ (ofFun f) ↔ IsAveraged θ f := by
  rw [isSetAveraged_iff, isAveraged_iff]
  refine and_congr_right fun hθ ↦ ⟨?_, ?_⟩
  · rintro ⟨N, hN, hfN⟩
    let g : H → H := fun x ↦ θ⁻¹ • (f x - (1 - θ) • x)
    have hg : ∀ x, g x ∈ N x := fun x ↦ by
      have hx : f x ∈ opAdd (opSmul (1 - θ) (ofFun id)) (opSmul θ N) x := by rw [← hfN]; rfl
      obtain ⟨w, hw, heq⟩ := mem_smul_id_opAdd_smul_iff.mp hx
      rwa [show g x = w by dsimp only [g]; rw [← heq, add_sub_cancel_left, inv_smul_smul₀ hθ.1.ne']]
    refine ⟨g, (isSetLipschitz_ofFun_iff (L := 1)).mp ?_, fun x ↦ ?_⟩
    · intro x y _ _ hu hv; subst hu; subst hv; simpa using hN (hg x) (hg y)
    · dsimp only [g]; rw [smul_inv_smul₀ hθ.1.ne', add_sub_cancel]
  · rintro ⟨g, hg, hfg⟩
    refine ⟨ofFun g, by simpa using (isSetLipschitz_ofFun_iff (L := 1)).mpr hg, ?_⟩
    rw [opSmul_ofFun, opSmul_ofFun, opAdd_ofFun]; congr 1; funext x; exact hfg x

/-- Pointwise quadratic contraction characterization of `IsSetAveraged θ A` on a real inner product
space. -/
theorem isSetAveraged_iff_norm_sub_le {θ : ℝ} {A : H → Set H} :
    IsSetAveraged θ A ↔ θ ∈ Set.Ioo 0 1 ∧ ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y →
      ‖u - v‖ ^ 2 + (1 - θ) / θ * ‖(x - u) - (y - v)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  rw [isSetAveraged_iff]
  refine and_congr_right fun hθ ↦ ?_
  have hθ_ne : θ ≠ 0 := hθ.1.ne'
  let N₀ : H → Set H := fun x ↦ {w | (1 - θ) • x + θ • w ∈ A x}
  have hA_eq : A = opAdd (opSmul (1 - θ) (ofFun id)) (opSmul θ N₀) := by
    funext x; ext u; rw [mem_smul_id_opAdd_smul_iff]
    exact ⟨fun hu ↦ ⟨θ⁻¹ • (u - (1 - θ) • x),
        by dsimp only [N₀]; rw [Set.mem_ofPred_eq, smul_inv_smul₀ hθ_ne, add_sub_cancel]; exact hu,
        by rw [smul_inv_smul₀ hθ_ne, add_sub_cancel]⟩,
      fun ⟨w, hw, hu⟩ ↦ hu ▸ hw⟩
  have hident : ∀ x y w₁ w₂ : H,
      ‖((1 - θ) • x + θ • w₁) - ((1 - θ) • y + θ • w₂)‖ ^ 2 +
        (1 - θ) / θ * ‖(x - ((1 - θ) • x + θ • w₁)) - (y - ((1 - θ) • y + θ • w₂))‖ ^ 2 -
        ‖x - y‖ ^ 2 = θ * (‖w₁ - w₂‖ ^ 2 - ‖x - y‖ ^ 2) := fun x y w₁ w₂ ↦ by
    have h1 : ((1 - θ) • x + θ • w₁) - ((1 - θ) • y + θ • w₂) =
        (1 - θ) • (x - y) + θ • (w₁ - w₂) := by rw [smul_sub, smul_sub]; abel
    have h2 : (x - ((1 - θ) • x + θ • w₁)) - (y - ((1 - θ) • y + θ • w₂)) =
        θ • ((x - y) - (w₁ - w₂)) := by
      rw [sub_smul, sub_smul, one_smul, one_smul, smul_sub, smul_sub, smul_sub]; abel
    rw [h1, h2, norm_one_sub_smul_add_smul_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hθ_ne]; ring
  refine ⟨?_, fun hineq ↦ ⟨N₀, fun x y w₁ w₂ hw₁ hw₂ ↦ ?_, hA_eq⟩⟩
  · rintro ⟨N, hN, rfl⟩ x y u v hu hv
    obtain ⟨w₁, hw₁, rfl⟩ := mem_smul_id_opAdd_smul_iff.mp hu
    obtain ⟨w₂, hw₂, rfl⟩ := mem_smul_id_opAdd_smul_iff.mp hv
    have hw_sq := pow_le_pow_left₀ (norm_nonneg _) (by simpa using hN hw₁ hw₂) 2
    nlinarith [hident x y w₁ w₂, hθ.1]
  · have habs := sq_le_sq.mp (show ‖w₁ - w₂‖ ^ 2 ≤ ‖x - y‖ ^ 2 by
      nlinarith [hineq hw₁ hw₂, hident x y w₁ w₂, hθ.1])
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _), ← one_mul ‖x - y‖] at habs

/-- Shifting `A` on the left by `c • Id` translates its Scaled Relative Graph by `c`. -/
theorem srg_smul_id_opAdd (c : ℝ) (A : H → Set H) :
    srg (opAdd (opSmul c (ofFun id)) A) = OnePoint.addComplexSet c (srg A) := by
  rw [opAdd_comm, srg_opAdd_smul_id]

/-- Union of SRGs over a collection `𝒮` of operators on a fixed real inner product space `H`. -/
noncomputable def srgSet (𝒮 : Set (H → Set H)) : Set (OnePoint ℂ) := ⋃ A ∈ 𝒮, srg A

theorem srgSet_def (𝒮 : Set (H → Set H)) : srgSet 𝒮 = ⋃ A ∈ 𝒮, srg A := rfl

@[simp, grind =] theorem mem_srgSet_iff {𝒮 : Set (H → Set H)} {z : OnePoint ℂ} :
    z ∈ srgSet 𝒮 ↔ ∃ A ∈ 𝒮, z ∈ srg A := by simp [srgSet_def]

/-- Every operator in `𝒮` has its SRG contained in `srgSet 𝒮`. -/
theorem srg_subset_srgSet {𝒮 : Set (H → Set H)} {A : H → Set H} (hA : A ∈ 𝒮) :
    srg A ⊆ srgSet 𝒮 := fun _ hz ↦ mem_srgSet_iff.mpr ⟨A, hA, hz⟩

/-- Monotonicity of `srgSet` with respect to collection inclusion. -/
theorem srgSet_mono {𝒮 𝒯 : Set (H → Set H)} (h : 𝒮 ⊆ 𝒯) : srgSet 𝒮 ⊆ srgSet 𝒯 :=
  fun _ hz ↦ let ⟨A, hA, hzA⟩ := mem_srgSet_iff.mp hz; mem_srgSet_iff.mpr ⟨A, h hA, hzA⟩

end InnerProductPredicates

/-! ### Bundled Hilbert-Space Operators and Operator Classes -/

/-- A set-valued operator bundled with its ambient real Hilbert space in universe `v`. -/
structure HilbertOperator.{v} where
  /-- Ambient real Hilbert space carrier. -/
  Space : Type v
  /-- Normed additive commutative group structure on `Space`. -/
  [normedAddCommGroup : NormedAddCommGroup Space]
  /-- Real inner product space structure on `Space`. -/
  [innerProductSpace : InnerProductSpace ℝ Space]
  /-- Completeness of `Space`. -/
  [completeSpace : CompleteSpace Space]
  /-- Underlying set-valued operator on `Space`. -/
  op : Space → Set Space

attribute [instance] HilbertOperator.normedAddCommGroup
  HilbertOperator.innerProductSpace HilbertOperator.completeSpace

@[simp] theorem HilbertOperator.mk_self (T : HilbertOperator.{u}) :
    (⟨T.Space, T.op⟩ : HilbertOperator.{u}) = T := by cases T; rfl

/-- Scaled Relative Graph `𝒢(𝒜) = ⋃ A ∈ 𝒜, 𝒢(A.op)` of an operator class `𝒜`. -/
noncomputable def classSRG (𝒜 : Set HilbertOperator.{u}) : Set (OnePoint ℂ) := ⋃ A ∈ 𝒜, srg A.op

theorem classSRG_def (𝒜 : Set HilbertOperator.{u}) : classSRG 𝒜 = ⋃ A ∈ 𝒜, srg A.op := rfl

@[simp, grind =] theorem mem_classSRG_iff {𝒜 : Set HilbertOperator.{u}} {z : OnePoint ℂ} :
    z ∈ classSRG 𝒜 ↔ ∃ A ∈ 𝒜, z ∈ srg A.op := by simp [classSRG_def]

/-- Every member of `𝒜` has its SRG contained in `classSRG 𝒜`. -/
theorem srg_subset_classSRG {𝒜 : Set HilbertOperator.{u}} {A : HilbertOperator.{u}} (hA : A ∈ 𝒜) :
    srg A.op ⊆ classSRG 𝒜 := fun _ hz ↦ mem_classSRG_iff.mpr ⟨A, hA, hz⟩

/-- Monotonicity of `classSRG` with respect to class inclusion. -/
theorem classSRG_mono {𝒜 ℬ : Set HilbertOperator.{u}} (h : 𝒜 ⊆ ℬ) : classSRG 𝒜 ⊆ classSRG ℬ :=
  fun _ hz ↦ let ⟨A, hA, hzA⟩ := mem_classSRG_iff.mp hz; mem_classSRG_iff.mpr ⟨A, h hA, hzA⟩

/-- Finite part `𝒢_fin(𝒜) = (𝒢(𝒜))_fin ⊆ ℂ` of the Scaled Relative Graph of `𝒜`. -/
noncomputable def finiteClassSRG (𝒜 : Set HilbertOperator.{u}) : Set ℂ :=
  OnePoint.finitePart (classSRG 𝒜)

theorem finiteClassSRG_def (𝒜 : Set HilbertOperator.{u}) :
    finiteClassSRG 𝒜 = OnePoint.finitePart (classSRG 𝒜) := rfl

@[simp, grind =] theorem mem_finiteClassSRG_iff {𝒜 : Set HilbertOperator.{u}} {z : ℂ} :
    z ∈ finiteClassSRG 𝒜 ↔ ∃ A ∈ 𝒜, z ∈ finiteSRG A.op := by
  simp [finiteClassSRG_def, finiteSRG_def]

theorem conj_mem_finiteClassSRG_iff {𝒜 : Set HilbertOperator.{u}} {z : ℂ} :
    conj z ∈ finiteClassSRG 𝒜 ↔ z ∈ finiteClassSRG 𝒜 := by
  simp only [mem_finiteClassSRG_iff, conj_mem_finiteSRG_iff]

theorem infty_not_mem_classSRG_iff {𝒜 : Set HilbertOperator.{u}} :
    OnePoint.infty ∉ classSRG 𝒜 ↔ ∀ A ∈ 𝒜, IsAtMostSingleValued A.op := by
  simp only [mem_classSRG_iff, infty_mem_srg_iff]; push Not; rfl

/-- When every operator in `𝒜` is at most single-valued, `classSRG 𝒜` is the coercion image of
`finiteClassSRG 𝒜`. -/
theorem classSRG_eq_image_finiteClassSRG_of_infty_notMem {𝒜 : Set HilbertOperator.{u}}
    (h : OnePoint.infty ∉ classSRG 𝒜) :
    classSRG 𝒜 = ((↑) : ℂ → OnePoint ℂ) '' finiteClassSRG 𝒜 := by
  ext z; induction z using OnePoint.rec with
  | infty => simp [h]
  | coe w => simp [finiteClassSRG_def]

/-- Real scalar multiple `α 𝒜 = {α A | A ∈ 𝒜}` of an operator class. -/
def classSmul (α : ℝ) (𝒜 : Set HilbertOperator.{u}) : Set HilbertOperator.{u} :=
  (fun A ↦ ⟨A.Space, opSmul α A.op⟩) '' 𝒜

theorem classSmul_def (α : ℝ) (𝒜 : Set HilbertOperator.{u}) :
    classSmul α 𝒜 = (fun A ↦ ⟨A.Space, opSmul α A.op⟩) '' 𝒜 := rfl

@[simp, grind =] theorem mem_classSmul_iff {α : ℝ} {𝒜 : Set HilbertOperator.{u}}
    {T : HilbertOperator.{u}} :
    T ∈ classSmul α 𝒜 ↔ ∃ A ∈ 𝒜, (⟨A.Space, opSmul α A.op⟩ : HilbertOperator.{u}) = T := Iff.rfl

/-- Identity-shifted operator class `c Id + 𝒜 = {c Id + A | A ∈ 𝒜}`. -/
def classShiftId (c : ℝ) (𝒜 : Set HilbertOperator.{u}) : Set HilbertOperator.{u} :=
  (fun A ↦ ⟨A.Space, opAdd (opSmul c (ofFun id)) A.op⟩) '' 𝒜

theorem classShiftId_def (c : ℝ) (𝒜 : Set HilbertOperator.{u}) :
    classShiftId c 𝒜 = (fun A ↦ ⟨A.Space, opAdd (opSmul c (ofFun id)) A.op⟩) '' 𝒜 := rfl

@[simp, grind =] theorem mem_classShiftId_iff {c : ℝ} {𝒜 : Set HilbertOperator.{u}}
    {T : HilbertOperator.{u}} :
    T ∈ classShiftId c 𝒜 ↔
      ∃ A ∈ 𝒜, (⟨A.Space, opAdd (opSmul c (ofFun id)) A.op⟩ : HilbertOperator.{u}) = T := Iff.rfl

/-- Relational inverse `𝒜⁻¹ = {A⁻¹ | A ∈ 𝒜}` of an operator class. -/
def classInv (𝒜 : Set HilbertOperator.{u}) : Set HilbertOperator.{u} :=
  (fun A ↦ ⟨A.Space, opInv A.op⟩) '' 𝒜

theorem classInv_def (𝒜 : Set HilbertOperator.{u}) :
    classInv 𝒜 = (fun A ↦ ⟨A.Space, opInv A.op⟩) '' 𝒜 := rfl

@[simp, grind =] theorem mem_classInv_iff {𝒜 : Set HilbertOperator.{u}} {T : HilbertOperator.{u}} :
    T ∈ classInv 𝒜 ↔ ∃ A ∈ 𝒜, (⟨A.Space, opInv A.op⟩ : HilbertOperator.{u}) = T := Iff.rfl

/-- Resolvent class `J_{α 𝒜} = {setResolvent A α | A ∈ 𝒜}`. -/
def classResolvent (α : ℝ) (𝒜 : Set HilbertOperator.{u}) : Set HilbertOperator.{u} :=
  (fun A ↦ ⟨A.Space, setResolvent A.op α⟩) '' 𝒜

theorem classResolvent_def (α : ℝ) (𝒜 : Set HilbertOperator.{u}) :
    classResolvent α 𝒜 = (fun A ↦ ⟨A.Space, setResolvent A.op α⟩) '' 𝒜 := rfl

@[simp, grind =] theorem mem_classResolvent_iff {α : ℝ} {𝒜 : Set HilbertOperator.{u}}
    {T : HilbertOperator.{u}} :
    T ∈ classResolvent α 𝒜 ↔
      ∃ A ∈ 𝒜, (⟨A.Space, setResolvent A.op α⟩ : HilbertOperator.{u}) = T := Iff.rfl

/-- An operator class `𝒜` is *SRG-full* if `A ∈ 𝒜 ↔ srg A.op ⊆ classSRG 𝒜` for every bundled
Hilbert-space operator `A`. -/
def IsSRGFull (𝒜 : Set HilbertOperator.{u}) : Prop :=
  ∀ A : HilbertOperator.{u}, A ∈ 𝒜 ↔ srg A.op ⊆ classSRG 𝒜

theorem isSRGFull_def (𝒜 : Set HilbertOperator.{u}) :
    IsSRGFull 𝒜 = ∀ A : HilbertOperator.{u}, A ∈ 𝒜 ↔ srg A.op ⊆ classSRG 𝒜 := rfl

theorem isSRGFull_iff {𝒜 : Set HilbertOperator.{u}} :
    IsSRGFull 𝒜 ↔ ∀ A : HilbertOperator.{u}, A ∈ 𝒜 ↔ srg A.op ⊆ classSRG 𝒜 := Iff.rfl

theorem isSRGFull_iff_forall_subset {𝒜 : Set HilbertOperator.{u}} :
    IsSRGFull 𝒜 ↔ ∀ A : HilbertOperator.{u}, srg A.op ⊆ classSRG 𝒜 → A ∈ 𝒜 :=
  ⟨fun h A hsub ↦ (h A).mpr hsub, fun h A ↦ ⟨srg_subset_classSRG, h A⟩⟩

section HilbertFiberImplicit
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Bundles a set-valued operator `A : H → Set H` on a real Hilbert space `H` into
`HilbertOperator`. -/
def HilbertOperator.of (A : H → Set H) : HilbertOperator.{u} := ⟨H, A⟩

theorem HilbertOperator.of_Space (A : H → Set H) : (HilbertOperator.of A).Space = H := rfl

theorem HilbertOperator.of_op (A : H → Set H) : (HilbertOperator.of A).op = A := rfl

@[simp] theorem srg_hilbertOperator_of (A : H → Set H) :
    srg (HilbertOperator.of A).op = srg A := rfl

@[simp] theorem finiteSRG_hilbertOperator_of (A : H → Set H) :
    finiteSRG (HilbertOperator.of A).op = finiteSRG A := rfl

end HilbertFiberImplicit

@[simp] theorem HilbertOperator.of_self (T : HilbertOperator.{u}) :
    HilbertOperator.of T.op = T := by cases T; rfl

section HilbertFiberExplicit
variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Fiber of an operator class `𝒜` on a concrete real Hilbert space `H`. -/
def onSpace (𝒜 : Set HilbertOperator.{u}) : Set (H → Set H) := {A | HilbertOperator.of A ∈ 𝒜}

theorem onSpace_def (𝒜 : Set HilbertOperator.{u}) :
    onSpace H 𝒜 = {A | HilbertOperator.of A ∈ 𝒜} := rfl

/-- `srgSet (onSpace H 𝒜)` is contained in `classSRG 𝒜`. -/
theorem srgSet_onSpace_subset_classSRG (𝒜 : Set HilbertOperator.{u}) :
    srgSet (onSpace H 𝒜) ⊆ classSRG 𝒜 :=
  fun _ hz ↦ let ⟨A, hA, hzA⟩ := mem_srgSet_iff.mp hz
    mem_classSRG_iff.mpr ⟨HilbertOperator.of A, hA, hzA⟩

end HilbertFiberExplicit

/-- Minkowski sum `𝒜 + ℬ` of two operator classes on shared ambient Hilbert spaces. -/
def classAdd (𝒜 ℬ : Set HilbertOperator.{u}) : Set HilbertOperator.{u} :=
  {T | ∃ (A B : T.Space → Set T.Space),
    HilbertOperator.of A ∈ 𝒜 ∧ HilbertOperator.of B ∈ ℬ ∧ T.op = opAdd A B}

theorem classAdd_def (𝒜 ℬ : Set HilbertOperator.{u}) :
    classAdd 𝒜 ℬ = {T | ∃ (A B : T.Space → Set T.Space),
      HilbertOperator.of A ∈ 𝒜 ∧ HilbertOperator.of B ∈ ℬ ∧ T.op = opAdd A B} := rfl

@[simp, grind =] theorem mem_classAdd_iff {𝒜 ℬ : Set HilbertOperator.{u}}
    {T : HilbertOperator.{u}} :
    T ∈ classAdd 𝒜 ℬ ↔ ∃ (A B : T.Space → Set T.Space),
      HilbertOperator.of A ∈ 𝒜 ∧ HilbertOperator.of B ∈ ℬ ∧ T.op = opAdd A B := Iff.rfl

/-- Relational composition `𝒜 ℬ` of two operator classes on shared ambient Hilbert spaces. -/
def classComp (𝒜 ℬ : Set HilbertOperator.{u}) : Set HilbertOperator.{u} :=
  {T | ∃ (A B : T.Space → Set T.Space),
    HilbertOperator.of A ∈ 𝒜 ∧ HilbertOperator.of B ∈ ℬ ∧ T.op = opComp A B}

theorem classComp_def (𝒜 ℬ : Set HilbertOperator.{u}) :
    classComp 𝒜 ℬ = {T | ∃ (A B : T.Space → Set T.Space),
      HilbertOperator.of A ∈ 𝒜 ∧ HilbertOperator.of B ∈ ℬ ∧ T.op = opComp A B} := rfl

@[simp, grind =] theorem mem_classComp_iff {𝒜 ℬ : Set HilbertOperator.{u}}
    {T : HilbertOperator.{u}} :
    T ∈ classComp 𝒜 ℬ ↔ ∃ (A B : T.Space → Set T.Space),
      HilbertOperator.of A ∈ 𝒜 ∧ HilbertOperator.of B ∈ ℬ ∧ T.op = opComp A B := Iff.rfl

section HilbertFiberOps
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

@[simp, grind =] theorem mem_onSpace_iff {𝒜 : Set HilbertOperator.{u}} {A : H → Set H} :
    A ∈ onSpace H 𝒜 ↔ HilbertOperator.of A ∈ 𝒜 := Iff.rfl

/-- Right-composition `{A ∘ B | A ∈ onSpace H 𝒜}` of an operator class `𝒜` with a fixed operator
`B : H → Set H`. -/
def classOpComp (𝒜 : Set HilbertOperator.{u}) (B : H → Set H) : Set (H → Set H) :=
  {T | ∃ A ∈ onSpace H 𝒜, T = opComp A B}

theorem classOpComp_def (𝒜 : Set HilbertOperator.{u}) (B : H → Set H) :
    classOpComp 𝒜 B = {T | ∃ A ∈ onSpace H 𝒜, T = opComp A B} := rfl

@[simp, grind =] theorem mem_classOpComp_iff {𝒜 : Set HilbertOperator.{u}} {B T : H → Set H} :
    T ∈ classOpComp 𝒜 B ↔ ∃ A ∈ onSpace H 𝒜, T = opComp A B := Iff.rfl

private lemma mem_onSpace_image_iff
    (F : ∀ {S : Type u} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S],
      (S → Set S) → (S → Set S))
    {𝒜 : Set HilbertOperator.{u}} {B : H → Set H} :
    B ∈ onSpace H ((fun A : HilbertOperator.{u} ↦ ⟨A.Space, F A.op⟩) '' 𝒜) ↔
      ∃ A ∈ onSpace H 𝒜, F A = B := by
  simp only [mem_onSpace_iff, Set.mem_image]
  refine ⟨?_, fun ⟨A, hA, hAB⟩ ↦ ⟨HilbertOperator.of A, hA, by rw [← hAB]; rfl⟩⟩
  rintro ⟨T, hA, heq⟩; cases T with | mk S A =>
  dsimp only [HilbertOperator.of] at heq
  injection heq with hS hN hI hB
  subst hS; cases eq_of_heq hN; cases eq_of_heq hI
  exact ⟨A, hA, eq_of_heq hB⟩

theorem mem_onSpace_classSmul_iff {α : ℝ} {𝒜 : Set HilbertOperator.{u}} {B : H → Set H} :
    B ∈ onSpace H (classSmul α 𝒜) ↔ ∃ A ∈ onSpace H 𝒜, opSmul α A = B :=
  mem_onSpace_image_iff (fun D ↦ opSmul α D)

theorem mem_onSpace_classShiftId_iff {c : ℝ} {𝒜 : Set HilbertOperator.{u}} {B : H → Set H} :
    B ∈ onSpace H (classShiftId c 𝒜) ↔
      ∃ A ∈ onSpace H 𝒜, opAdd (opSmul c (ofFun id)) A = B :=
  mem_onSpace_image_iff (fun D ↦ opAdd (opSmul c (ofFun id)) D)

theorem mem_onSpace_classInv_iff {𝒜 : Set HilbertOperator.{u}} {B : H → Set H} :
    B ∈ onSpace H (classInv 𝒜) ↔ opInv B ∈ onSpace H 𝒜 := by
  rw [classInv_def, mem_onSpace_image_iff (fun D ↦ opInv D)]
  exact ⟨fun ⟨A, hA, hAB⟩ ↦ by rwa [← hAB, opInv_opInv], fun h ↦ ⟨opInv B, h, opInv_opInv B⟩⟩

theorem mem_onSpace_classResolvent_iff {α : ℝ} {𝒜 : Set HilbertOperator.{u}} {B : H → Set H} :
    B ∈ onSpace H (classResolvent α 𝒜) ↔ ∃ A ∈ onSpace H 𝒜, setResolvent A α = B :=
  mem_onSpace_image_iff (fun D ↦ setResolvent D α)

theorem mem_onSpace_classAdd_iff {𝒜 ℬ : Set HilbertOperator.{u}} {C : H → Set H} :
    C ∈ onSpace H (classAdd 𝒜 ℬ) ↔
      ∃ A ∈ onSpace H 𝒜, ∃ B ∈ onSpace H ℬ, C = opAdd A B := by
  simp only [mem_onSpace_iff, mem_classAdd_iff, HilbertOperator.of_Space, HilbertOperator.of_op]
  exact ⟨fun ⟨A, B, hA, hB, hC⟩ ↦ ⟨A, hA, B, hB, hC⟩, fun ⟨A, hA, B, hB, hC⟩ ↦ ⟨A, B, hA, hB, hC⟩⟩

theorem mem_onSpace_classComp_iff {𝒜 ℬ : Set HilbertOperator.{u}} {C : H → Set H} :
    C ∈ onSpace H (classComp 𝒜 ℬ) ↔
      ∃ A ∈ onSpace H 𝒜, ∃ B ∈ onSpace H ℬ, C = opComp A B := by
  simp only [mem_onSpace_iff, mem_classComp_iff, HilbertOperator.of_Space, HilbertOperator.of_op]
  exact ⟨fun ⟨A, B, hA, hB, hC⟩ ↦ ⟨A, hA, B, hB, hC⟩, fun ⟨A, hA, B, hB, hC⟩ ↦ ⟨A, B, hA, hB, hC⟩⟩

theorem IsSRGFull.mem_onSpace_iff {𝒜 : Set HilbertOperator.{u}} (h𝒜 : IsSRGFull 𝒜)
    {A : H → Set H} : A ∈ onSpace H 𝒜 ↔ srg A ⊆ classSRG 𝒜 := h𝒜 (HilbertOperator.of A)

end HilbertFiberOps

@[simp] theorem classSmul_one (𝒜 : Set HilbertOperator.{u}) : classSmul 1 𝒜 = 𝒜 := by
  ext T; cases T with | mk H A =>
  change A ∈ onSpace H (classSmul 1 𝒜) ↔ A ∈ onSpace H 𝒜
  rw [mem_onSpace_classSmul_iff]; simp

/-- Associativity of `classSmul`: `classSmul α (classSmul β 𝒜) = classSmul (α * β) 𝒜`. -/
theorem classSmul_smul (α β : ℝ) (𝒜 : Set HilbertOperator.{u}) :
    classSmul α (classSmul β 𝒜) = classSmul (α * β) 𝒜 := by
  ext T; cases T with | mk H A =>
  change A ∈ onSpace H (classSmul α (classSmul β 𝒜)) ↔ A ∈ onSpace H (classSmul (α * β) 𝒜)
  simp only [mem_onSpace_classSmul_iff]
  exact ⟨fun ⟨_, ⟨C, hC, rfl⟩, hA⟩ ↦ ⟨C, hC, (opSmul_smul α β C).symm.trans hA⟩,
    fun ⟨C, hC, hA⟩ ↦ ⟨opSmul β C, ⟨C, hC, rfl⟩, (opSmul_smul α β C).trans hA⟩⟩

@[simp] theorem classShiftId_zero (𝒜 : Set HilbertOperator.{u}) : classShiftId 0 𝒜 = 𝒜 := by
  have h0 : ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (A : H → Set H),
      opAdd (opSmul 0 (ofFun id)) A = A := fun A ↦ by rw [opSmul_ofFun]; funext x; ext u; simp
  ext T; cases T with | mk H A =>
  change A ∈ onSpace H (classShiftId 0 𝒜) ↔ A ∈ onSpace H 𝒜
  rw [mem_onSpace_classShiftId_iff]
  exact ⟨fun ⟨B, hB, heq⟩ ↦ by rwa [← heq, h0], fun hA ↦ ⟨A, hA, h0 A⟩⟩

/-- Additivity of `classShiftId`: `classShiftId c (classShiftId d 𝒜) = classShiftId (c + d) 𝒜`. -/
theorem classShiftId_add (c d : ℝ) (𝒜 : Set HilbertOperator.{u}) :
    classShiftId c (classShiftId d 𝒜) = classShiftId (c + d) 𝒜 := by
  have hadd : ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (A : H → Set H),
      opAdd (opSmul c (ofFun id)) (opAdd (opSmul d (ofFun id)) A) =
        opAdd (opSmul (c + d) (ofFun id)) A := fun A ↦ by
    rw [← opAdd_assoc, opSmul_ofFun, opSmul_ofFun, opSmul_ofFun, opAdd_ofFun]
    congr 2; funext x; simp [add_smul]
  ext T; cases T with | mk H A =>
  change A ∈ onSpace H (classShiftId c (classShiftId d 𝒜)) ↔
    A ∈ onSpace H (classShiftId (c + d) 𝒜)
  simp only [mem_onSpace_classShiftId_iff]
  exact ⟨fun ⟨_, ⟨C, hC, rfl⟩, hA⟩ ↦ ⟨C, hC, (hadd C).symm.trans hA⟩,
    fun ⟨C, hC, hA⟩ ↦ ⟨opAdd (opSmul d (ofFun id)) C, ⟨C, hC, rfl⟩, (hadd C).trans hA⟩⟩

@[simp] theorem classInv_classInv (𝒜 : Set HilbertOperator.{u}) :
    classInv (classInv 𝒜) = 𝒜 := by
  ext T; cases T with | mk H A =>
  change A ∈ onSpace H (classInv (classInv 𝒜)) ↔ A ∈ onSpace H 𝒜
  rw [mem_onSpace_classInv_iff, mem_onSpace_classInv_iff, opInv_opInv]

/-- Decomposition `J_{α 𝒜} = (1 · Id + α 𝒜)⁻¹`. -/
theorem classResolvent_eq (α : ℝ) (𝒜 : Set HilbertOperator.{u}) :
    classResolvent α 𝒜 = classInv (classShiftId 1 (classSmul α 𝒜)) := by
  ext T; cases T with | mk H B =>
  change B ∈ onSpace H (classResolvent α 𝒜) ↔
    B ∈ onSpace H (classInv (classShiftId 1 (classSmul α 𝒜)))
  rw [mem_onSpace_classResolvent_iff, mem_onSpace_classInv_iff, mem_onSpace_classShiftId_iff]
  simp_rw [mem_onSpace_classSmul_iff, setResolvent_def, opSmul_one]
  exact ⟨fun ⟨A, hA, hB⟩ ↦ ⟨opSmul α A, ⟨A, hA, rfl⟩, by rw [← hB, opInv_opInv]⟩,
    fun ⟨_, ⟨A, hA, rfl⟩, heq⟩ ↦ ⟨A, hA, by rw [heq, opInv_opInv]⟩⟩

/-- Class `ℳ` of monotone operators across real Hilbert spaces in universe `u`. -/
def monotoneClass : Set HilbertOperator.{u} := {A | IsSetMonotone A.op}

theorem monotoneClass_def : monotoneClass.{u} = {A | IsSetMonotone A.op} := rfl

@[simp, grind =] theorem mem_monotoneClass_iff {A : HilbertOperator.{u}} :
    A ∈ monotoneClass.{u} ↔ IsSetMonotone A.op := Iff.rfl

/-- Class `ℳ_μ` of `μ`-strongly monotone operators across real Hilbert spaces in universe `u`. -/
def stronglyMonotoneClass (μ : ℝ) : Set HilbertOperator.{u} := {A | IsSetStronglyMonotone μ A.op}

theorem stronglyMonotoneClass_def (μ : ℝ) :
    stronglyMonotoneClass.{u} μ = {A | IsSetStronglyMonotone μ A.op} := rfl

@[simp, grind =] theorem mem_stronglyMonotoneClass_iff {μ : ℝ} {A : HilbertOperator.{u}} :
    A ∈ stronglyMonotoneClass.{u} μ ↔ IsSetStronglyMonotone μ A.op := Iff.rfl

/-- `stronglyMonotoneClass 0` coincides with `monotoneClass`. -/
theorem stronglyMonotoneClass_zero : stronglyMonotoneClass.{u} 0 = monotoneClass.{u} := by
  ext A; simp

/-- Class `𝒞_β` of set-valued `β`-cocoercive operators across real Hilbert spaces in universe `u`.
-/
def cocoerciveClass (β : ℝ) : Set HilbertOperator.{u} := {A | IsSetCocoercive β A.op}

theorem cocoerciveClass_def (β : ℝ) :
    cocoerciveClass.{u} β = {A | IsSetCocoercive β A.op} := rfl

@[simp, grind =] theorem mem_cocoerciveClass_iff {β : ℝ} {A : HilbertOperator.{u}} :
    A ∈ cocoerciveClass.{u} β ↔ IsSetCocoercive β A.op := Iff.rfl

/-- `cocoerciveClass 0` coincides with `monotoneClass`. -/
theorem cocoerciveClass_zero : cocoerciveClass.{u} 0 = monotoneClass.{u} := by ext A; simp

/-- `cocoerciveClass β` equals `classInv (stronglyMonotoneClass β)` for all `β : ℝ`. -/
theorem cocoerciveClass_eq_classInv_stronglyMonotoneClass (β : ℝ) :
    cocoerciveClass.{u} β = classInv (stronglyMonotoneClass.{u} β) := by
  ext T; cases T with | mk H A =>
  change IsSetCocoercive β A ↔ A ∈ onSpace H (classInv (stronglyMonotoneClass.{u} β))
  rw [mem_onSpace_classInv_iff, mem_onSpace_iff, isSetCocoercive_iff_isSetStronglyMonotone_opInv]
  rfl

/-- Class `ℒ_L` of set-valued `L`-Lipschitz operators across real Hilbert spaces in universe `u`.
-/
def lipschitzClass (L : ℝ) : Set HilbertOperator.{u} := {A | IsSetLipschitz L A.op}

theorem lipschitzClass_def (L : ℝ) : lipschitzClass.{u} L = {A | IsSetLipschitz L A.op} := rfl

@[simp, grind =] theorem mem_lipschitzClass_iff {L : ℝ} {A : HilbertOperator.{u}} :
    A ∈ lipschitzClass.{u} L ↔ IsSetLipschitz L A.op := Iff.rfl

/-- Class `𝒩_θ` of set-valued `θ`-averaged operators across real Hilbert spaces in universe `u`. -/
def averagedClass (θ : ℝ) : Set HilbertOperator.{u} := {A | IsSetAveraged θ A.op}

theorem averagedClass_def (θ : ℝ) : averagedClass.{u} θ = {A | IsSetAveraged θ A.op} := rfl

@[simp, grind =] theorem mem_averagedClass_iff {θ : ℝ} {A : HilbertOperator.{u}} :
    A ∈ averagedClass.{u} θ ↔ IsSetAveraged θ A.op := Iff.rfl

/-- For `θ ∈ (0, 1)`, `averagedClass θ = (1 - θ) Id + θ · lipschitzClass 1`. -/
theorem averagedClass_eq {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    averagedClass.{u} θ = classShiftId (1 - θ) (classSmul θ (lipschitzClass.{u} 1)) := by
  ext T; cases T with | mk H A =>
  change IsSetAveraged θ A ↔
    A ∈ onSpace H (classShiftId (1 - θ) (classSmul θ (lipschitzClass.{u} 1)))
  rw [isSetAveraged_iff, mem_onSpace_classShiftId_iff]
  simp_rw [mem_onSpace_classSmul_iff]
  exact ⟨fun ⟨_, N, hN, hA⟩ ↦ ⟨opSmul θ N, ⟨N, hN, rfl⟩, hA.symm⟩,
    fun ⟨_, ⟨N, hN, rfl⟩, hA⟩ ↦ ⟨hθ, N, hN, hA.symm⟩⟩

/-! ### Class-Level SRG Transformations and Preservation of SRG-Fullness -/

/-- Nonzero real scalar multiplication of an operator class scales its SRG:
`𝒢(α 𝒜) = α 𝒢(𝒜)`. -/
theorem classSRG_classSmul {α : ℝ} (hα : α ≠ 0) (𝒜 : Set HilbertOperator.{u}) :
    classSRG (classSmul α 𝒜) = OnePoint.smulRealSet α (classSRG 𝒜) := by
  ext z; simp only [mem_classSRG_iff, mem_classSmul_iff, OnePoint.mem_smulRealSet_iff]
  constructor
  · rintro ⟨_, ⟨A, hA, rfl⟩, hz⟩
    rw [srg_opSmul hα, OnePoint.mem_smulRealSet_iff] at hz
    obtain ⟨w, hw, rfl⟩ := hz; exact ⟨w, ⟨A, hA, hw⟩, rfl⟩
  · rintro ⟨w, ⟨A, hA, hw⟩, rfl⟩
    exact ⟨⟨A.Space, opSmul α A.op⟩, ⟨A, hA, rfl⟩, by rw [srg_opSmul hα]; exact ⟨w, hw, rfl⟩⟩

/-- Finite SRG of `classSmul α 𝒜` for `α ≠ 0`. -/
theorem finiteClassSRG_classSmul {α : ℝ} (hα : α ≠ 0) (𝒜 : Set HilbertOperator.{u}) :
    finiteClassSRG (classSmul α 𝒜) = (α • ·) '' finiteClassSRG 𝒜 := by
  rw [finiteClassSRG_def, classSRG_classSmul hα, OnePoint.finitePart_smulRealSet hα,
    finiteClassSRG_def]

/-- Shifting an operator class by `c • Id` translates its SRG by `c`: `𝒢(c Id + 𝒜) = c + 𝒢(𝒜)`. -/
theorem classSRG_classShiftId (c : ℝ) (𝒜 : Set HilbertOperator.{u}) :
    classSRG (classShiftId c 𝒜) = OnePoint.addComplexSet c (classSRG 𝒜) := by
  ext z; simp only [mem_classSRG_iff, mem_classShiftId_iff, OnePoint.mem_addComplexSet_iff]
  constructor
  · rintro ⟨_, ⟨A, hA, rfl⟩, hz⟩
    rw [srg_smul_id_opAdd, OnePoint.mem_addComplexSet_iff] at hz
    obtain ⟨w, hw, rfl⟩ := hz; exact ⟨w, ⟨A, hA, hw⟩, rfl⟩
  · rintro ⟨w, ⟨A, hA, hw⟩, rfl⟩
    exact ⟨⟨A.Space, opAdd (opSmul c (ofFun id)) A.op⟩, ⟨A, hA, rfl⟩,
      by rw [srg_smul_id_opAdd]; exact ⟨w, hw, rfl⟩⟩

/-- Finite SRG of `classShiftId c 𝒜`. -/
theorem finiteClassSRG_classShiftId (c : ℝ) (𝒜 : Set HilbertOperator.{u}) :
    finiteClassSRG (classShiftId c 𝒜) = ((c : ℂ) + ·) '' finiteClassSRG 𝒜 := by
  rw [finiteClassSRG_def, classSRG_classShiftId, OnePoint.finitePart_addComplexSet,
    finiteClassSRG_def]

/-- Relational inversion of an operator class inverts its SRG: `𝒢(𝒜⁻¹) = 𝒢(𝒜)⁻¹`. -/
theorem classSRG_classInv (𝒜 : Set HilbertOperator.{u}) :
    classSRG (classInv 𝒜) = OnePoint.invSet (classSRG 𝒜) := by
  ext z; simp only [mem_classSRG_iff, mem_classInv_iff, OnePoint.mem_invSet_iff]
  constructor
  · rintro ⟨_, ⟨A, hA, rfl⟩, hz⟩; rw [srg_opInv, OnePoint.mem_invSet_iff] at hz; exact ⟨A, hA, hz⟩
  · rintro ⟨A, hA, hz⟩
    exact ⟨⟨A.Space, opInv A.op⟩, ⟨A, hA, rfl⟩, by rwa [srg_opInv, OnePoint.mem_invSet_iff]⟩

/-- SRG of a resolvent class for nonzero stepsize `α`: `𝒢(J_{α 𝒜}) = (1 + α 𝒢(𝒜))⁻¹`. -/
theorem classSRG_classResolvent {α : ℝ} (hα : α ≠ 0) (𝒜 : Set HilbertOperator.{u}) :
    classSRG (classResolvent α 𝒜) =
      OnePoint.invSet (OnePoint.addComplexSet 1 (OnePoint.smulRealSet α (classSRG 𝒜))) := by
  rw [classResolvent_eq, classSRG_classInv, classSRG_classShiftId, classSRG_classSmul hα,
    Complex.ofReal_one]

/-- Nonzero real scalar multiplication preserves SRG-fullness. -/
theorem IsSRGFull.classSmul {α : ℝ} (hα : α ≠ 0) {𝒜 : Set HilbertOperator.{u}}
    (h𝒜 : IsSRGFull 𝒜) : IsSRGFull (MonotoneOperator.classSmul α 𝒜) := by
  refine isSRGFull_iff_forall_subset.mpr fun T hsub ↦ ?_; cases T with | mk H B =>
  change B ∈ onSpace H (MonotoneOperator.classSmul α 𝒜)
  rw [mem_onSpace_classSmul_iff]
  refine ⟨opSmul α⁻¹ B, h𝒜.mem_onSpace_iff.mpr ?_,
    by rw [opSmul_smul, mul_inv_cancel₀ hα, opSmul_one]⟩
  rw [srg_opSmul (inv_ne_zero hα)]
  rintro _ ⟨z, hz, rfl⟩
  have hz' := hsub hz; rw [classSRG_classSmul hα, OnePoint.mem_smulRealSet_iff] at hz'
  obtain ⟨w, hw, rfl⟩ := hz'
  rwa [← OnePoint.extSmulReal_mul, inv_mul_cancel₀ hα, OnePoint.extSmulReal_one]

/-- Shifting by `c • Id` preserves SRG-fullness. -/
theorem IsSRGFull.classShiftId (c : ℝ) {𝒜 : Set HilbertOperator.{u}} (h𝒜 : IsSRGFull 𝒜) :
    IsSRGFull (MonotoneOperator.classShiftId c 𝒜) := by
  refine isSRGFull_iff_forall_subset.mpr fun T hsub ↦ ?_; cases T with | mk H B =>
  change B ∈ onSpace H (MonotoneOperator.classShiftId c 𝒜)
  rw [mem_onSpace_classShiftId_iff]
  refine ⟨opAdd (opSmul (-c) (ofFun id)) B, h𝒜.mem_onSpace_iff.mpr ?_, ?_⟩
  · rw [srg_smul_id_opAdd]
    rintro _ ⟨z, hz, rfl⟩
    have hz' := hsub hz; rw [classSRG_classShiftId, OnePoint.mem_addComplexSet_iff] at hz'
    obtain ⟨w, hw, rfl⟩ := hz'
    rwa [← OnePoint.extAddComplex_add, Complex.ofReal_neg, neg_add_cancel,
      OnePoint.extAddComplex_zero]
  · rw [← opAdd_assoc, opSmul_ofFun, opSmul_ofFun, opAdd_ofFun]; funext x; ext u; simp [neg_smul]

/-- Relational inversion preserves SRG-fullness. -/
theorem IsSRGFull.classInv {𝒜 : Set HilbertOperator.{u}} (h𝒜 : IsSRGFull 𝒜) :
    IsSRGFull (MonotoneOperator.classInv 𝒜) := by
  refine isSRGFull_iff_forall_subset.mpr fun T hsub ↦ ?_; cases T with | mk H B =>
  change B ∈ onSpace H (MonotoneOperator.classInv 𝒜)
  rw [mem_onSpace_classInv_iff, h𝒜.mem_onSpace_iff, srg_opInv]
  rintro _ ⟨z, hz, rfl⟩
  have hz' := hsub hz; rwa [classSRG_classInv, OnePoint.mem_invSet_iff] at hz'

/-- Taking resolvents with nonzero stepsize `α` preserves SRG-fullness. -/
theorem IsSRGFull.classResolvent {α : ℝ} (hα : α ≠ 0) {𝒜 : Set HilbertOperator.{u}}
    (h𝒜 : IsSRGFull 𝒜) : IsSRGFull (MonotoneOperator.classResolvent α 𝒜) := by
  rw [classResolvent_eq]; exact ((h𝒜.classSmul hα).classShiftId 1).classInv

/-! ### Two-Dimensional Realization Helpers and Two-Point Interpolation -/

section TwoPointGeneric
variable {H : Type*}

/-- Set-valued operator on `H` whose graph is `{(x, u), (y, v)}`. -/
def twoPointOp (x y u v : H) (w : H) : Set H := {q | (w = x ∧ q = u) ∨ (w = y ∧ q = v)}

theorem twoPointOp_def (x y u v w : H) :
    twoPointOp x y u v w = {q | (w = x ∧ q = u) ∨ (w = y ∧ q = v)} := rfl

@[simp, grind =] theorem mem_twoPointOp_iff {x y u v w q : H} :
    q ∈ twoPointOp x y u v w ↔ (w = x ∧ q = u) ∨ (w = y ∧ q = v) := Iff.rfl

/-- Graph of `twoPointOp x y u v` is `{(x, u), (y, v)}`. -/
theorem graph_twoPointOp (x y u v : H) :
    graph (twoPointOp x y u v) = {(x, u), (y, v)} := by ext ⟨w, q⟩; simp [Prod.ext_iff]

/-- For distinct inputs `x ≠ y`, `twoPointOp x y u v` is at most single-valued. -/
theorem isAtMostSingleValued_twoPointOp {x y : H} (hxy : x ≠ y) (u v : H) :
    IsAtMostSingleValued (twoPointOp x y u v) := by
  refine isAtMostSingleValued_iff.mpr fun _ _ hq₁ _ hq₂ ↦ ?_
  rcases hq₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hq₂ with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · rfl
  · exact absurd h1 hxy
  · exact absurd h1 hxy.symm
  · rfl

theorem twoPointOp_apply_left {x y : H} (hxy : x ≠ y) (u v : H) :
    twoPointOp x y u v x = {u} := by ext q; simp [hxy, eq_comm]

theorem twoPointOp_apply_right {x y : H} (hxy : x ≠ y) (u v : H) :
    twoPointOp x y u v y = {v} := by ext q; simp [hxy.symm, eq_comm]

theorem twoPointOp_apply_of_ne {x y u v w : H} (hwx : w ≠ x) (hwy : w ≠ y) :
    twoPointOp x y u v w = ∅ := by ext q; simp [hwx, hwy]

end TwoPointGeneric

/-- Scaled Relative Graph of `twoPointOp x y u v` for distinct inputs `x ≠ y`. -/
theorem srg_twoPointOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x y : H} (hxy : x ≠ y) (u v : H) :
    srg (twoPointOp x y u v) =
      {((srgPoint u v x y true : ℂ) : OnePoint ℂ),
        ((srgPoint u v x y false : ℂ) : OnePoint ℂ)} := by
  ext z; induction z using OnePoint.rec with
  | infty =>
    simp only [infty_mem_srg_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      OnePoint.infty_ne_coe, or_self, iff_false, not_not]
    exact isAtMostSingleValued_twoPointOp hxy u v
  | coe w =>
    simp only [coe_mem_srg_iff, mem_twoPointOp_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      OnePoint.coe_eq_coe]
    constructor
    · rintro ⟨w₁, w₂, q₁, q₂, sgn, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hwne, rfl⟩
      · exact absurd rfl hwne
      · cases sgn <;> simp
      · rw [srgPoint_symm]; cases sgn <;> simp
      · exact absurd rfl hwne
    · rintro (rfl | rfl)
      · exact ⟨x, y, u, v, true, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, hxy, rfl⟩
      · exact ⟨x, y, u, v, false, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, hxy, rfl⟩

section Interpolation
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {𝒜 : Set HilbertOperator.{u}}

/-- **Two-point operator interpolation**: if `𝒜` is SRG-full, `x ≠ y`, and
`(srgPoint u v x y true : OnePoint ℂ) ∈ classSRG 𝒜`, then `twoPointOp x y u v` belongs to `𝒜`. -/
theorem IsSRGFull.twoPointOp_mem (h𝒜 : IsSRGFull 𝒜) {x y u v : H}
    (hxy : x ≠ y) (hz : ((srgPoint u v x y true : ℂ) : OnePoint ℂ) ∈ classSRG 𝒜) :
    HilbertOperator.of (twoPointOp x y u v) ∈ 𝒜 := by
  refine (h𝒜 (HilbertOperator.of (twoPointOp x y u v))).mpr ?_
  rw [srg_hilbertOperator_of, srg_twoPointOp hxy]
  have hz_fin : srgPoint u v x y true ∈ finiteClassSRG 𝒜 := hz
  have hconj : srgPoint u v x y false ∈ finiteClassSRG 𝒜 :=
    conj_srgPoint u v x y true ▸ conj_mem_finiteClassSRG_iff.mpr hz_fin
  rintro _ (rfl | rfl) <;> [exact hz; exact hconj]

/-- Any operator whose SRG is empty belongs to every SRG-full class. -/
theorem IsSRGFull.mem_of_srg_eq_empty (h𝒜 : IsSRGFull 𝒜) {A : H → Set H}
    (hempty : srg A = ∅) : HilbertOperator.of A ∈ 𝒜 :=
  (h𝒜 (HilbertOperator.of A)).mpr (by rw [srg_hilbertOperator_of, hempty]; exact Set.empty_subset _)

/-- Any at-most-single-valued operator with subsingleton effective domain belongs to every SRG-full
class. -/
theorem IsSRGFull.mem_of_subsingleton_effectiveDomain (h𝒜 : IsSRGFull 𝒜) {A : H → Set H}
    (hsingle : IsAtMostSingleValued A) (hdom : (effectiveDomain A).Subsingleton) :
    HilbertOperator.of A ∈ 𝒜 :=
  h𝒜.mem_of_srg_eq_empty (srg_eq_empty_iff.mpr ⟨hsingle, hdom⟩)

end Interpolation

section TwoDimModel

private abbrev E2 := EuclideanSpace ℝ (ULift.{u} (Fin 2))

private noncomputable def vec2 (a b : ℝ) : E2.{u} :=
  WithLp.toLp 2 fun i ↦ if i.down = 0 then a else b

private lemma vec2_eq_of_any (x : E2.{u}) :
    x = vec2 (x.ofLp (ULift.up 0)) (x.ofLp (ULift.up 1)) := by
  apply (WithLp.ofLp_injective 2); funext ⟨j⟩; fin_cases j <;> simp [vec2]

private lemma vec2_zero : vec2.{u} 0 0 = 0 := by
  apply (WithLp.ofLp_injective 2); funext i; simp [vec2]

private lemma vec2_sub (a₁ b₁ a₂ b₂ : ℝ) :
    vec2.{u} a₁ b₁ - vec2.{u} a₂ b₂ = vec2.{u} (a₁ - a₂) (b₁ - b₂) := by
  apply (WithLp.ofLp_injective 2); funext ⟨j⟩; fin_cases j <;> simp [vec2]

private lemma inner_vec2 (a₁ b₁ a₂ b₂ : ℝ) :
    ⟪vec2.{u} a₁ b₁, vec2.{u} a₂ b₂⟫_ℝ = a₁ * a₂ + b₁ * b₂ := by
  have huniv : (Finset.univ : Finset (ULift.{u} (Fin 2))) = {ULift.up 0, ULift.up 1} := by
    ext ⟨j⟩; fin_cases j <;> simp
  have hne : (ULift.up 0 : ULift.{u} (Fin 2)) ≠ ULift.up 1 := fun h ↦
    Fin.zero_ne_one (congrArg ULift.down h)
  rw [PiLp.inner_apply, huniv, Finset.sum_pair hne]; simp [vec2, mul_comm]

private lemma norm_sq_vec2 (a b : ℝ) : ‖vec2.{u} a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec2]; ring

private lemma vec2_one_zero_ne_zero : vec2.{u} 1 0 ≠ 0 := fun h ↦ by
  have hn := congrArg (fun v : E2.{u} ↦ ‖v‖ ^ 2) h; norm_num [norm_sq_vec2] at hn

private lemma norm_vec2_one_zero : ‖vec2.{u} 1 0‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_sq_vec2]; ring)

private noncomputable def rotScaleFun (z : ℂ) (x : E2.{u}) : E2.{u} :=
  vec2 (z.re * x.ofLp (ULift.up 0) - z.im * x.ofLp (ULift.up 1))
    (z.im * x.ofLp (ULift.up 0) + z.re * x.ofLp (ULift.up 1))

private lemma rotScaleFun_sub (z : ℂ) (x y : E2.{u}) :
    rotScaleFun z x - rotScaleFun z y =
      vec2 (z.re * (x - y).ofLp (ULift.up 0) - z.im * (x - y).ofLp (ULift.up 1))
        (z.im * (x - y).ofLp (ULift.up 0) + z.re * (x - y).ofLp (ULift.up 1)) := by
  dsimp only [rotScaleFun]; rw [vec2_sub]; congr 1 <;> simp <;> ring

private lemma norm_rotScaleFun_sub (z : ℂ) (x y : E2.{u}) :
    ‖rotScaleFun z x - rotScaleFun z y‖ = ‖z‖ * ‖x - y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, rotScaleFun_sub, norm_sq_vec2]
  have hxy := norm_sq_vec2 ((x - y).ofLp (ULift.up 0)) ((x - y).ofLp (ULift.up 1))
  rw [← vec2_eq_of_any (x - y)] at hxy
  have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    simpa [Complex.normSq_apply, sq] using (Complex.normSq_eq_norm_sq z).symm
  rw [hxy, hz]; ring

private lemma inner_rotScaleFun_sub (z : ℂ) (x y : E2.{u}) :
    ⟪x - y, rotScaleFun z x - rotScaleFun z y⟫_ℝ = z.re * ‖x - y‖ ^ 2 := by
  have hxy_eq := vec2_eq_of_any (x - y)
  have hxy_sq := norm_sq_vec2 ((x - y).ofLp (ULift.up 0)) ((x - y).ofLp (ULift.up 1))
  rw [← hxy_eq] at hxy_sq
  conv_lhs => rw [hxy_eq, rotScaleFun_sub]
  rw [inner_vec2, hxy_sq]; ring

private lemma srgPoint_vec2_pair (z : ℂ) :
    ({srgPoint (vec2.{u} z.re z.im) 0 (vec2.{u} 1 0) 0 true,
      srgPoint (vec2.{u} z.re z.im) 0 (vec2.{u} 1 0) 0 false} : Set ℂ) = {z, conj z} := by
  let p := srgPoint (vec2.{u} z.re z.im) 0 (vec2.{u} 1 0) 0 true
  have hp_false : srgPoint (vec2.{u} z.re z.im) 0 (vec2.{u} 1 0) 0 false = conj p :=
    (conj_srgPoint (vec2.{u} z.re z.im) 0 (vec2.{u} 1 0) 0 true).symm
  have hre : p.re = z.re := by
    dsimp only [p]; rw [srgPoint_re _ _ vec2_one_zero_ne_zero, sub_zero, sub_zero,
      norm_vec2_one_zero, inner_vec2]; ring
  have hnorm : ‖p‖ ^ 2 = ‖z‖ ^ 2 := by
    dsimp only [p]; rw [norm_srgPoint, sub_zero, sub_zero, norm_vec2_one_zero, div_one,
      norm_sq_vec2]
    simpa [Complex.normSq_apply, sq] using (Complex.normSq_eq_norm_sq z)
  have him_sq : p.im ^ 2 = z.im ^ 2 := by
    have hp : ‖p‖ ^ 2 = p.re ^ 2 + p.im ^ 2 := by
      simpa [Complex.normSq_apply, sq] using (Complex.normSq_eq_norm_sq p).symm
    have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      simpa [Complex.normSq_apply, sq] using (Complex.normSq_eq_norm_sq z).symm
    linarith [hp, hz, show p.re ^ 2 = z.re ^ 2 by rw [hre]]
  change ({p, srgPoint (vec2.{u} z.re z.im) 0 (vec2.{u} 1 0) 0 false} : Set ℂ) = {z, conj z}
  rw [hp_false]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him | him
  · rw [show p = z from Complex.ext hre him]
  · rw [show p = conj z from Complex.ext (by simp [hre]) (by simp [him]),
      Complex.conj_conj, Set.pair_comm]

private lemma coe_mem_srg_rotScaleFun (z : ℂ) :
    (z : OnePoint ℂ) ∈ srg (ofFun (rotScaleFun.{u} z)) := by
  have hu : rotScaleFun.{u} z (vec2 1 0) = vec2 z.re z.im := by
    dsimp only [rotScaleFun]; congr 1 <;> simp [vec2]
  have hv : rotScaleFun.{u} z 0 = 0 := by dsimp only [rotScaleFun]; simp [vec2_zero]
  have hz_mem : z ∈ ({z, conj z} : Set ℂ) := by simp
  rw [← srgPoint_vec2_pair.{u} z, Set.mem_insert_iff, Set.mem_singleton_iff] at hz_mem
  rcases hz_mem with heq | heq
  · exact coe_mem_srg_iff.mpr ⟨vec2 1 0, 0, vec2 z.re z.im, 0, true, hu.symm, hv.symm,
      vec2_one_zero_ne_zero, heq⟩
  · exact coe_mem_srg_iff.mpr ⟨vec2 1 0, 0, vec2 z.re z.im, 0, false, hu.symm, hv.symm,
      vec2_one_zero_ne_zero, heq⟩

/-- Every complex conjugate pair `{z, conj z}` is realized as the SRG of an at-most-single-valued
operator in `HilbertOperator.{u}`. -/
theorem exists_hilbertOperator_srg_eq_pair (z : ℂ) :
    ∃ T : HilbertOperator.{u}, IsAtMostSingleValued T.op ∧
      srg T.op = {((z : ℂ) : OnePoint ℂ), ((conj z : ℂ) : OnePoint ℂ)} := by
  refine ⟨HilbertOperator.of (twoPointOp (vec2.{u} 1 0) 0 (vec2.{u} z.re z.im) 0),
    isAtMostSingleValued_twoPointOp vec2_one_zero_ne_zero _ _, ?_⟩
  rw [srg_hilbertOperator_of, srg_twoPointOp vec2_one_zero_ne_zero]
  simpa using congrArg (((↑) : ℂ → OnePoint ℂ) '' ·) (srgPoint_vec2_pair.{u} z)

private noncomputable def originFullOp : E2.{u} → Set E2.{u} :=
  fun x ↦ by classical exact if x = 0 then Set.univ else ∅

private lemma isSetStronglyMonotone_originFullOp (μ : ℝ) :
    IsSetStronglyMonotone μ originFullOp.{u} := by
  intro x y _ _ hu hv
  by_cases hx : x = 0; swap; · simp [originFullOp, hx] at hu
  by_cases hy : y = 0; swap; · simp [originFullOp, hy] at hv
  subst hx; subst hy; simp

private lemma srg_originFullOp : srg originFullOp.{u} = {OnePoint.infty} := by
  have hnot_sv : ¬ IsAtMostSingleValued originFullOp.{u} := by
    rw [isAtMostSingleValued_iff]; push Not
    exact ⟨0, vec2 1 0, by simp [originFullOp], 0, by simp [originFullOp], vec2_one_zero_ne_zero⟩
  ext z; induction z using OnePoint.rec with
  | infty => simp only [infty_mem_srg_iff, Set.mem_singleton_iff, iff_true]; exact hnot_sv
  | coe w =>
    simp only [coe_mem_srg_iff, Set.mem_singleton_iff, OnePoint.coe_ne_infty, iff_false]
    rintro ⟨x, y, _, _, _, hu, hv, hxy, _⟩
    by_cases hx : x = 0; swap; · simp [originFullOp, hx] at hu
    by_cases hy : y = 0; swap; · simp [originFullOp, hy] at hv
    exact hxy (hx.trans hy.symm)

/-! ### Exact Scaled Relative Graphs of Canonical Operator Classes -/

/-- Exact SRG of `lipschitzClass L` for `0 ≤ L`: `𝒢(ℒ_L) = Disk(0, L)`. -/
theorem classSRG_lipschitzClass {L : ℝ} (hL : 0 ≤ L) :
    classSRG (lipschitzClass.{u} L) = ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (0 : ℂ) L := by
  refine Set.Subset.antisymm ?_ ?_
  · intro z hz; obtain ⟨A, hA, hz⟩ := mem_classSRG_iff.mp hz
    rw [mem_lipschitzClass_iff] at hA
    induction z using OnePoint.rec with
    | infty => exact absurd hA.isAtMostSingleValued (infty_mem_srg_iff.mp hz)
    | coe w =>
      obtain ⟨x, y, u, v, sgn, hu, hv, hxy, rfl⟩ := coe_mem_srg_iff.mp hz
      refine ⟨srgPoint u v x y sgn, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_srgPoint]
      exact (div_le_iff₀ (norm_sub_pos_iff.mpr hxy)).mpr (hA hu hv)
  · rintro _ ⟨z, hz, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    refine mem_classSRG_iff.mpr ⟨HilbertOperator.of (ofFun (rotScaleFun.{u} z)), ?_,
      coe_mem_srg_rotScaleFun z⟩
    change IsSetLipschitz L (ofFun (rotScaleFun.{u} z))
    rintro x y _ _ rfl rfl; rw [norm_rotScaleFun_sub]
    exact mul_le_mul_of_nonneg_right (hz.trans (le_of_eq rfl)) (by positivity [hL])

/-- Finite SRG of `lipschitzClass L` for `0 ≤ L`. -/
theorem finiteClassSRG_lipschitzClass {L : ℝ} (hL : 0 ≤ L) :
    finiteClassSRG (lipschitzClass.{u} L) = Metric.closedBall (0 : ℂ) L := by
  ext z; simp [finiteClassSRG_def, classSRG_lipschitzClass hL]

/-- Exact SRG of `averagedClass θ` for `θ ∈ (0, 1)`: `𝒢(𝒩_θ) = Disk(1 - θ, θ)`. -/
theorem classSRG_averagedClass {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    classSRG (averagedClass.{u} θ) =
      ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall ((1 - θ : ℝ) : ℂ) θ := by
  rw [averagedClass_eq hθ, classSRG_classShiftId, classSRG_classSmul hθ.1.ne',
    classSRG_lipschitzClass zero_le_one]
  ext z; induction z using OnePoint.rec with
  | infty => simp
  | coe w =>
    rw [OnePoint.coe_mem_addComplexSet_iff, OnePoint.coe_mem_smulRealSet_iff hθ.1.ne']
    simp only [Set.mem_image, OnePoint.coe_eq_coe, exists_eq_right, Metric.mem_closedBall,
      dist_eq_norm, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hθ.1),
      Complex.ofReal_sub, Complex.ofReal_one]
    rw [inv_mul_le_iff₀ hθ.1, mul_one]

/-- Finite SRG of `averagedClass θ` for `θ ∈ (0, 1)`. -/
theorem finiteClassSRG_averagedClass {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    finiteClassSRG (averagedClass.{u} θ) = Metric.closedBall ((1 - θ : ℝ) : ℂ) θ := by
  ext z; simp [finiteClassSRG_def, classSRG_averagedClass hθ]

/-- Exact SRG of `stronglyMonotoneClass μ` for all `μ : ℝ`:
`𝒢(ℳ_μ) = {z ∈ ℂ | μ ≤ z.re} ∪ {∞}`. -/
theorem classSRG_stronglyMonotoneClass (μ : ℝ) :
    classSRG (stronglyMonotoneClass.{u} μ) = ((↑) '' {z : ℂ | μ ≤ z.re}) ∪ {OnePoint.infty} := by
  refine Set.Subset.antisymm ?_ ?_
  · intro z hz; obtain ⟨A, hA, hz⟩ := mem_classSRG_iff.mp hz
    rw [mem_stronglyMonotoneClass_iff] at hA
    induction z using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe w =>
      obtain ⟨x, y, u, v, sgn, hu, hv, hxy, rfl⟩ := coe_mem_srg_iff.mp hz
      refine Or.inl ⟨srgPoint u v x y sgn, ?_, rfl⟩
      rw [Set.mem_ofPred_eq, srgPoint_re u v hxy sgn,
        le_div_iff₀ (sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)), real_inner_comm]
      exact hA hu hv
  · rintro z (⟨w, hw, rfl⟩ | rfl)
    · refine mem_classSRG_iff.mpr ⟨HilbertOperator.of (ofFun (rotScaleFun.{u} w)), ?_,
        coe_mem_srg_rotScaleFun w⟩
      change IsSetStronglyMonotone μ (ofFun (rotScaleFun.{u} w))
      rintro x y _ _ rfl rfl; rw [inner_rotScaleFun_sub]
      exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)
    · refine mem_classSRG_iff.mpr ⟨HilbertOperator.of originFullOp.{u},
        isSetStronglyMonotone_originFullOp μ, ?_⟩
      rw [srg_hilbertOperator_of, srg_originFullOp]; exact Set.mem_singleton _

/-- Finite SRG of `stronglyMonotoneClass μ`. -/
theorem finiteClassSRG_stronglyMonotoneClass (μ : ℝ) :
    finiteClassSRG (stronglyMonotoneClass.{u} μ) = {z : ℂ | μ ≤ z.re} := by
  ext z; simp [finiteClassSRG_def, classSRG_stronglyMonotoneClass]

/-- Exact SRG of `monotoneClass`: `𝒢(ℳ) = {z ∈ ℂ | 0 ≤ z.re} ∪ {∞}`. -/
theorem classSRG_monotoneClass :
    classSRG monotoneClass.{u} = ((↑) '' {z : ℂ | 0 ≤ z.re}) ∪ {OnePoint.infty} := by
  rw [← stronglyMonotoneClass_zero, classSRG_stronglyMonotoneClass]

/-- Finite SRG of `monotoneClass`. -/
theorem finiteClassSRG_monotoneClass :
    finiteClassSRG monotoneClass.{u} = {z : ℂ | 0 ≤ z.re} := by
  ext z; simp [finiteClassSRG_def, classSRG_monotoneClass]

private lemma mem_closedBall_two_mul_inv_iff {β : ℝ} (hβ : 0 < β) {w : ℂ} :
    w ∈ Metric.closedBall (((2 * β)⁻¹ : ℝ) : ℂ) (2 * β)⁻¹ ↔ β * ‖w‖ ^ 2 ≤ w.re := by
  have hr : 0 ≤ (2 * β)⁻¹ := by positivity
  rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hr,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
    Complex.ofReal_im, sub_zero]
  have hring : (w.re - (2 * β)⁻¹) * (w.re - (2 * β)⁻¹) + w.im * w.im - ((2 * β)⁻¹) ^ 2 =
      (w.re * w.re + w.im * w.im) - β⁻¹ * w.re := by field_simp [hβ.ne']; ring
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h2 := mul_le_mul_of_nonneg_left (show w.re * w.re + w.im * w.im ≤ β⁻¹ * w.re by
      linarith [hring]) hβ.le
    rwa [← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul] at h2
  · have h2 := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hβ.le)
    rw [← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul] at h2; linarith [hring]

/-- Exact SRG of `cocoerciveClass β` for `0 < β`: `𝒢(𝒞_β) = Disk((2 β)⁻¹, (2 β)⁻¹)`. -/
theorem classSRG_cocoerciveClass {β : ℝ} (hβ : 0 < β) :
    classSRG (cocoerciveClass.{u} β) =
      ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (((2 * β)⁻¹ : ℝ) : ℂ) (2 * β)⁻¹ := by
  rw [cocoerciveClass_eq_classInv_stronglyMonotoneClass, classSRG_classInv,
    classSRG_stronglyMonotoneClass]
  ext z; induction z using OnePoint.rec with
  | infty =>
    have hne : ((0 : ℂ) : OnePoint ℂ) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
    simp [hne, hβ.not_ge]
  | coe w =>
    simp only [Set.mem_image, OnePoint.coe_eq_coe, exists_eq_right,
      mem_closedBall_two_mul_inv_iff hβ]
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · rw [OnePoint.mem_invSet_iff, OnePoint.extInv_coe_of_ne_zero hw]
      simp only [Set.mem_union, Set.mem_image, OnePoint.coe_eq_coe, exists_eq_right,
        Set.mem_ofPred_eq, Set.mem_singleton_iff, OnePoint.coe_ne_infty, or_false,
        Complex.inv_re, Complex.normSq_eq_norm_sq]
      exact le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hw))

/-- Finite SRG of `cocoerciveClass β` for `0 < β`. -/
theorem finiteClassSRG_cocoerciveClass {β : ℝ} (hβ : 0 < β) :
    finiteClassSRG (cocoerciveClass.{u} β) =
      Metric.closedBall (((2 * β)⁻¹ : ℝ) : ℂ) (2 * β)⁻¹ := by
  ext z; simp [finiteClassSRG_def, classSRG_cocoerciveClass hβ]

/-! ### SRG-Fullness of Canonical Classes, Intersections, and Resolvent Specializations -/

/-- `stronglyMonotoneClass μ` is SRG-full for every `μ : ℝ`. -/
theorem isSRGFull_stronglyMonotoneClass (μ : ℝ) : IsSRGFull (stronglyMonotoneClass.{u} μ) := by
  refine isSRGFull_iff_forall_subset.mpr fun A hsub ↦ ?_
  rw [classSRG_stronglyMonotoneClass] at hsub
  rw [mem_stronglyMonotoneClass_iff, isSetStronglyMonotone_iff]
  intro x y u v hu hv
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · have hmem := hsub (coe_mem_srg_iff.mpr ⟨x, y, u, v, true, hu, hv, hxy, rfl⟩)
    simp only [Set.mem_union, Set.mem_image, OnePoint.coe_eq_coe, exists_eq_right,
      Set.mem_ofPred_eq, Set.mem_singleton_iff, OnePoint.coe_ne_infty, or_false] at hmem
    rwa [srgPoint_re u v hxy true, le_div_iff₀ (sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)),
      real_inner_comm] at hmem

/-- `monotoneClass` is SRG-full. -/
theorem isSRGFull_monotoneClass : IsSRGFull monotoneClass.{u} := by
  rw [← stronglyMonotoneClass_zero]; exact isSRGFull_stronglyMonotoneClass 0

/-- `lipschitzClass L` is SRG-full for every `0 ≤ L`. -/
theorem isSRGFull_lipschitzClass {L : ℝ} (hL : 0 ≤ L) : IsSRGFull (lipschitzClass.{u} L) := by
  refine isSRGFull_iff_forall_subset.mpr fun A hsub ↦ ?_
  rw [classSRG_lipschitzClass hL] at hsub
  have hsv : IsAtMostSingleValued A.op := by
    by_contra hnot; have hinf := hsub (infty_mem_srg_iff.mpr hnot); simp at hinf
  rw [mem_lipschitzClass_iff, isSetLipschitz_iff]
  intro x y u v hu hv
  rcases eq_or_ne x y with rfl | hxy
  · rw [isAtMostSingleValued_iff.mp hsv x hu hv]; simp
  · have hmem := hsub (coe_mem_srg_iff.mpr ⟨x, y, u, v, true, hu, hv, hxy, rfl⟩)
    simp only [Set.mem_image, OnePoint.coe_eq_coe, exists_eq_right, Metric.mem_closedBall,
      dist_zero_right, norm_srgPoint] at hmem
    exact (div_le_iff₀ (norm_sub_pos_iff.mpr hxy)).mp hmem

/-- `averagedClass θ` is SRG-full for every `θ ∈ (0, 1)`. -/
theorem isSRGFull_averagedClass {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    IsSRGFull (averagedClass.{u} θ) := by
  rw [averagedClass_eq hθ]
  exact ((isSRGFull_lipschitzClass zero_le_one).classSmul hθ.1.ne').classShiftId (1 - θ)

/-- `cocoerciveClass β` is SRG-full for every `0 < β`. -/
theorem isSRGFull_cocoerciveClass {β : ℝ} (hβ : 0 < β) :
    IsSRGFull (cocoerciveClass.{u} β) := by
  refine isSRGFull_iff_forall_subset.mpr fun A hsub ↦ ?_
  rw [classSRG_cocoerciveClass hβ] at hsub
  have hsv : IsAtMostSingleValued A.op := by
    by_contra hnot; have hinf := hsub (infty_mem_srg_iff.mpr hnot); simp at hinf
  rw [mem_cocoerciveClass_iff, isSetCocoercive_iff]
  intro x y u v hu hv
  rcases eq_or_ne x y with rfl | hxy
  · rw [isAtMostSingleValued_iff.mp hsv x hu hv]; simp
  · have hmem := hsub (coe_mem_srg_iff.mpr ⟨x, y, u, v, true, hu, hv, hxy, rfl⟩)
    simp only [Set.mem_image, OnePoint.coe_eq_coe, exists_eq_right,
      mem_closedBall_two_mul_inv_iff hβ, norm_srgPoint, srgPoint_re u v hxy true] at hmem
    rwa [div_pow, mul_div_assoc',
      div_le_div_iff_of_pos_right (sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)),
      real_inner_comm] at hmem

/-- SRG of an arbitrary intersection of SRG-full classes equals the intersection of their SRGs. -/
theorem classSRG_iInter_of_isSRGFull {ι : Type*} {𝒜 : ι → Set HilbertOperator.{u}}
    (h : ∀ i, IsSRGFull (𝒜 i)) :
    classSRG (⋂ i, 𝒜 i) = ⋂ i, classSRG (𝒜 i) := by
  refine Set.Subset.antisymm (Set.subset_iInter fun i ↦ classSRG_mono (Set.iInter_subset _ i)) ?_
  intro z hz; rw [Set.mem_iInter] at hz
  induction z using OnePoint.rec with
  | infty =>
    refine mem_classSRG_iff.mpr ⟨HilbertOperator.of originFullOp.{u}, Set.mem_iInter.mpr fun i ↦ ?_,
      by rw [srg_hilbertOperator_of, srg_originFullOp]; exact Set.mem_singleton _⟩
    refine (h i _).mpr ?_
    rw [srg_hilbertOperator_of, srg_originFullOp, Set.singleton_subset_iff]; exact hz i
  | coe w =>
    obtain ⟨T, _, hTsrg⟩ := exists_hilbertOperator_srg_eq_pair.{u} w
    refine mem_classSRG_iff.mpr ⟨T, Set.mem_iInter.mpr fun i ↦ ?_, by rw [hTsrg]; simp⟩
    refine (h i T).mpr ?_; rw [hTsrg]
    have hw : w ∈ finiteClassSRG (𝒜 i) := hz i
    rintro _ (rfl | rfl) <;> [exact hw; exact conj_mem_finiteClassSRG_iff.mpr hw]

/-- Finite SRG of an arbitrary intersection of SRG-full classes. -/
theorem finiteClassSRG_iInter_of_isSRGFull {ι : Type*} {𝒜 : ι → Set HilbertOperator.{u}}
    (h : ∀ i, IsSRGFull (𝒜 i)) :
    finiteClassSRG (⋂ i, 𝒜 i) = ⋂ i, finiteClassSRG (𝒜 i) := by
  ext z; simp [finiteClassSRG_def, classSRG_iInter_of_isSRGFull h]

/-- Every intersection of SRG-full classes is SRG-full. -/
theorem isSRGFull_iInter {ι : Type*} {𝒜 : ι → Set HilbertOperator.{u}}
    (h : ∀ i, IsSRGFull (𝒜 i)) : IsSRGFull (⋂ i, 𝒜 i) := by
  refine isSRGFull_iff_forall_subset.mpr fun A hsub ↦ Set.mem_iInter.mpr fun i ↦ ?_
  rw [classSRG_iInter_of_isSRGFull h] at hsub
  exact (h i A).mpr (hsub.trans (Set.iInter_subset _ i))

/-- Binary intersection formula for SRGs of SRG-full classes. -/
theorem classSRG_inter_of_isSRGFull {𝒜 ℬ : Set HilbertOperator.{u}}
    (h𝒜 : IsSRGFull 𝒜) (hℬ : IsSRGFull ℬ) :
    classSRG (𝒜 ∩ ℬ) = classSRG 𝒜 ∩ classSRG ℬ := by
  have h := classSRG_iInter_of_isSRGFull (ι := Bool) (𝒜 := fun b ↦ if b then 𝒜 else ℬ)
    (fun b ↦ by cases b <;> assumption)
  have heq : (⋂ b : Bool, if b then 𝒜 else ℬ) = 𝒜 ∩ ℬ := by ext A; simp [Bool.forall_bool, and_comm]
  rw [← heq, h]; ext z; simp [Bool.forall_bool, and_comm]

/-- Finite SRG of a binary intersection of SRG-full classes. -/
theorem finiteClassSRG_inter_of_isSRGFull {𝒜 ℬ : Set HilbertOperator.{u}}
    (h𝒜 : IsSRGFull 𝒜) (hℬ : IsSRGFull ℬ) :
    finiteClassSRG (𝒜 ∩ ℬ) = finiteClassSRG 𝒜 ∩ finiteClassSRG ℬ := by
  ext z; simp [finiteClassSRG_def, classSRG_inter_of_isSRGFull h𝒜 hℬ]

/-- The intersection of two SRG-full classes is SRG-full. -/
theorem isSRGFull_inter {𝒜 ℬ : Set HilbertOperator.{u}}
    (h𝒜 : IsSRGFull 𝒜) (hℬ : IsSRGFull ℬ) : IsSRGFull (𝒜 ∩ ℬ) := by
  have heq : 𝒜 ∩ ℬ = ⋂ b : Bool, if b then 𝒜 else ℬ := by ext A; simp [Bool.forall_bool, and_comm]
  rw [heq]; exact isSRGFull_iInter fun b ↦ by cases b <;> assumption

/-- Positive scaling of `stronglyMonotoneClass μ` gives `stronglyMonotoneClass (α * μ)`. -/
theorem classSmul_stronglyMonotoneClass_pos {α : ℝ} (hα : 0 < α) (μ : ℝ) :
    classSmul α (stronglyMonotoneClass.{u} μ) = stronglyMonotoneClass.{u} (α * μ) := by
  ext T; cases T with | mk H B =>
  change B ∈ onSpace H (classSmul α _) ↔ IsSetStronglyMonotone (α * μ) B
  rw [mem_onSpace_classSmul_iff]
  constructor
  · rintro ⟨A, hA, rfl⟩; exact IsSetStronglyMonotone.opSmul hA hα.le
  · intro hB
    refine ⟨opSmul α⁻¹ B, ?_, by rw [opSmul_smul, mul_inv_cancel₀ hα.ne', opSmul_one]⟩
    change IsSetStronglyMonotone μ (opSmul α⁻¹ B)
    simpa [inv_mul_cancel_left₀ hα.ne'] using IsSetStronglyMonotone.opSmul hB (inv_pos.mpr hα).le

/-- Shifting `stronglyMonotoneClass μ` by `c • Id` gives `stronglyMonotoneClass (c + μ)`. -/
theorem classShiftId_stronglyMonotoneClass (c μ : ℝ) :
    classShiftId c (stronglyMonotoneClass.{u} μ) = stronglyMonotoneClass.{u} (c + μ) := by
  have hshift : ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (a b : ℝ)
      {A : H → Set H}, IsSetStronglyMonotone b A →
        IsSetStronglyMonotone (a + b) (opAdd (opSmul a (ofFun id)) A) := by
    intro H _ _ a b A hA x y u₁ u₂ hu₁ hu₂
    obtain ⟨w₁, hw₁, rfl⟩ := mem_smul_id_opAdd_iff.mp hu₁
    obtain ⟨w₂, hw₂, rfl⟩ := mem_smul_id_opAdd_iff.mp hu₂
    rw [show (a • x + w₁) - (a • y + w₂) = a • (x - y) + (w₁ - w₂) by rw [smul_sub]; abel,
      inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, add_mul]
    exact add_le_add_right (hA hw₁ hw₂) _
  ext T; cases T with | mk H B =>
  change B ∈ onSpace H (classShiftId c _) ↔ IsSetStronglyMonotone (c + μ) B
  rw [mem_onSpace_classShiftId_iff]
  refine ⟨fun ⟨A, hA, hAB⟩ ↦ hAB ▸ hshift c μ hA,
    fun hB ↦ ⟨opAdd (opSmul (-c) (ofFun id)) B, ?_, ?_⟩⟩
  · change IsSetStronglyMonotone μ (opAdd (opSmul (-c) (ofFun id)) B)
    simpa using hshift (-c) (c + μ) hB
  · rw [← opAdd_assoc, opSmul_ofFun, opSmul_ofFun, opAdd_ofFun]; funext x; ext u; simp [neg_smul]

/-- For `0 < α` and `μ : ℝ`, `J_{α ℳ_μ} = 𝒞_{1 + α μ}`. -/
theorem classResolvent_stronglyMonotoneClass {α : ℝ} (hα : 0 < α) (μ : ℝ) :
    classResolvent α (stronglyMonotoneClass.{u} μ) = cocoerciveClass.{u} (1 + α * μ) := by
  rw [classResolvent_eq, classSmul_stronglyMonotoneClass_pos hα,
    classShiftId_stronglyMonotoneClass, cocoerciveClass_eq_classInv_stronglyMonotoneClass]

/-- For `0 < α`, `J_{α ℳ} = 𝒞_1` (the class of set-valued `1`-cocoercive operators). -/
theorem classResolvent_monotoneClass {α : ℝ} (hα : 0 < α) :
    classResolvent α monotoneClass.{u} = cocoerciveClass.{u} 1 := by
  rw [← stronglyMonotoneClass_zero, classResolvent_stronglyMonotoneClass hα]; simp

/-- Exact SRG of `classResolvent α monotoneClass` for `0 < α`: `Disk(1/2, 1/2)`. -/
theorem classSRG_classResolvent_monotoneClass {α : ℝ} (hα : 0 < α) :
    classSRG (classResolvent α monotoneClass.{u}) =
      ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall ((1 / 2 : ℝ) : ℂ) (1 / 2) := by
  rw [classResolvent_monotoneClass hα, classSRG_cocoerciveClass zero_lt_one]; norm_num

/-- Every operator in `classResolvent α monotoneClass` (`0 < α`) is at most single-valued. -/
theorem isAtMostSingleValued_of_mem_classResolvent_monotoneClass {α : ℝ} (hα : 0 < α)
    {T : HilbertOperator.{u}} (hT : T ∈ classResolvent α monotoneClass.{u}) :
    IsAtMostSingleValued T.op := by
  rw [classResolvent_monotoneClass hα, mem_cocoerciveClass_iff] at hT
  exact hT.isAtMostSingleValued zero_lt_one

end TwoDimModel

/-! ### Non-SRG-Fullness and Predicate Separation Witnesses -/

section SeparationWitnesses

/-- On any nontrivial real inner product space, the single-point operator `{(0, 0)}` is monotone
and has empty SRG, yet is not maximally monotone. -/
theorem not_isMaximalMonotone_singleton_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ A : H → Set H, IsSetMonotone A ∧ srg A = ∅ ∧ ¬ IsMaximalMonotone A := by
  classical
  let A : H → Set H := fun x ↦ if x = 0 then {0} else ∅
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨A, fun x y _ _ hu hw ↦ ?_, ?_, fun hmax ↦ ?_⟩
  · by_cases hx : x = 0; swap; · simp [A, hx] at hu
    by_cases hy : y = 0; swap; · simp [A, hy] at hw
    subst hx; subst hy; simp
  · refine srg_eq_empty_iff.mpr ⟨isAtMostSingleValued_iff.mpr fun x ↦ ?_, fun x hx y hy ↦ ?_⟩
    · dsimp only [A]; split_ifs <;> simp [Set.subsingleton_singleton]
    · obtain ⟨_, hu⟩ := mem_effectiveDomain_iff.mp hx
      obtain ⟨_, hw⟩ := mem_effectiveDomain_iff.mp hy
      by_cases hx0 : x = 0; swap; · simp [A, hx0] at hu
      by_cases hy0 : y = 0; swap; · simp [A, hy0] at hw
      exact hx0.trans hy0.symm
  · have hmem : (0 : H) ∈ A v := hmax.mem_of_monotone fun y w hw ↦ by
      by_cases hy : y = 0; swap; · simp [A, hy] at hw
      simp only [A, hy, ↓reduceIte, Set.mem_singleton_iff] at hw; subst hy; subst hw; simp
    simp [A, hv] at hmem

/-- The class `{A : HilbertOperator.{u} | IsMaximalMonotone A.op}` of maximally monotone operators
is NOT SRG-full. -/
theorem not_isSRGFull_maximalMonotoneClass :
    ¬ IsSRGFull {A : HilbertOperator.{u} | IsMaximalMonotone A.op} := fun hfull ↦ by
  obtain ⟨A, _, hsrg, hnot⟩ :=
    not_isMaximalMonotone_singleton_zero (H := EuclideanSpace ℝ (ULift.{u} (Fin 2)))
  exact hnot (hfull.mem_of_srg_eq_empty hsrg)

/-- Nontrivial positive and negative witnesses for `IsSetCocoercive`, `IsSetLipschitz`, and
`IsSetAveraged` on any nontrivial real inner product space. -/
theorem exists_nontrivial_srg_predicate_witnesses {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    (∃ A : H → Set H, IsSetCocoercive 1 A) ∧
      (∃ A : H → Set H, ¬ IsSetCocoercive 1 A) ∧
      (∃ A : H → Set H, IsSetLipschitz 1 A) ∧
      (∃ A : H → Set H, ¬ IsSetLipschitz (1 / 2) A) ∧
      (∃ A : H → Set H, IsSetAveraged (1 / 2) A) ∧
      (∃ A : H → Set H, ¬ IsSetAveraged (1 / 2) A) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨⟨ofFun id, ?_⟩, ⟨ofFun (fun x ↦ -x), ?_⟩, ⟨ofFun id, ?_⟩, ⟨ofFun id, ?_⟩,
    ⟨ofFun id, ?_⟩, ⟨ofFun (fun x ↦ -x), ?_⟩⟩
  · rw [isSetCocoercive_ofFun_iff, isCocoercive_iff]
    intro x y; dsimp only [id_eq]; rw [real_inner_self_eq_norm_sq, one_mul]
  · rw [isSetCocoercive_ofFun_iff, isCocoercive_iff]; push Not
    refine ⟨v, 0, ?_⟩
    simp only [sub_zero, neg_zero, inner_neg_left, real_inner_self_eq_norm_sq, norm_neg, one_mul]
    linarith [sq_pos_of_pos hnv]
  · exact (isSetLipschitz_ofFun_iff (L := 1) (f := (id : H → H))).mpr LipschitzWith.id
  · rw [isSetLipschitz_iff]; push Not; exact ⟨v, 0, v, 0, rfl, rfl, by simp; linarith⟩
  · rw [isSetAveraged_ofFun_iff, isAveraged_iff]
    exact ⟨by norm_num, id, LipschitzWith.id, fun _ ↦ by simp only [id_eq, ← add_smul]; norm_num⟩
  · rw [isSetAveraged_iff_norm_sub_le]; push Not
    intro _; refine ⟨v, 0, -v, 0, rfl, by simp, ?_⟩
    rw [sub_zero, sub_zero, sub_zero, norm_neg, show v - -v = (2 : ℝ) • v by
      rw [sub_neg_eq_add, two_smul], sub_zero, norm_smul, Real.norm_ofNat]
    nlinarith [sq_pos_of_pos hnv]

end SeparationWitnesses

end MonotoneOperator
