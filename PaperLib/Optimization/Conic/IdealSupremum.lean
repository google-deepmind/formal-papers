module

public import PaperLib.Optimization.Conic.VectorPreorder

/-!
# Ideal-Point Suprema, Choice Invariance, and Solid-Cone Upper Bounds

This module develops ideal-point (vector-valued) suprema and infima under cone-induced vector
preorders over ordered modules and dynamic conditional $L^1$ spaces:

1. **Static and dynamic ideal-point suprema and infima**: `PointedCone.IsVectorSup`,
   `PointedCone.vsupSet`, `PointedCone.vsup`, `PointedCone.IsVectorInf`, `PointedCone.vinfSet`,
   `PointedCone.vinf`, and their dynamic conditional counterparts `MeasureTheory.lpIsVectorSup`,
   `MeasureTheory.lpVsupSet`, `MeasureTheory.lpVsup`, together with the cone-intersection
   equivalence, choice-invariance and translation laws, monotonicity, and conditional-expectation
   tower invariance under bounded-density measure equivalence.
2. **Solid-cone upper bounds without $L^1$ interiority**:
   `PointedCone.iInter_singleton_add_nonempty` and `MeasureTheory.iInter_lpMeasCone_add_nonempty`,
   constructing common upper bounds for arbitrary finite families in `lpMeas E ℝ m 1 P`
   directly from a solid interior point via pointwise radial scaling without assuming interiority
   of `lpMeasCone`.

## Main declarations

- `PointedCone.IsVectorSup`, `PointedCone.vsupSet`, `PointedCone.vsup`, `PointedCone.IsVectorInf`,
  `PointedCone.vinfSet`, `PointedCone.vinf`, `PointedCone.isVectorSup_iff_iInter_add`,
  `PointedCone.vsupSet_add_coe_eq`, `PointedCone.vsupSet_sub_coe_eq`,
  `PointedCone.vsupSet_eq_singleton_of_salient`, `PointedCone.vsupSet_add_const`,
  `PointedCone.isVectorSup_mono`.
- `MeasureTheory.lpIsVectorSup`, `MeasureTheory.lpVsupSet`, `MeasureTheory.lpVsup`,
  `MeasureTheory.lpVsupSet_condExp_add_eq`, `MeasureTheory.lpVsupSet_condExp_sub_eq`,
  `MeasureTheory.lpConeLe_condExp_vsupSet`.
- `PointedCone.iInter_singleton_add_nonempty`, `MeasureTheory.iInter_lpMeasCone_add_nonempty`.

## References

* Igor Cialenco, Gabriela Kováčová, *Vector-valued robust stochastic control*, arXiv:2407.00266
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise ENNReal NNReal

namespace PointedCone

/-! ### Ideal-point vector suprema and infima -/

section VectorSupBasic
variable {R E : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
  [AddCommGroup E] [Module R E]

/-- `V` is an ideal-point supremum (least upper bound) of `X : Θ → E` with respect to
`C.ConeLe`: every `X θ` lies below `V`, and `V` lies below every common upper bound `A`. -/
def IsVectorSup (C : PointedCone R E) {Θ : Type*} (X : Θ → E) (V : E) : Prop :=
  (∀ θ, C.ConeLe (X θ) V) ∧ ∀ A, (∀ θ, C.ConeLe (X θ) A) → C.ConeLe V A

/-- Definitional equality for `PointedCone.IsVectorSup`. -/
lemma isVectorSup_def (C : PointedCone R E) {Θ : Type*} (X : Θ → E) (V : E) :
    C.IsVectorSup X V =
      ((∀ θ, C.ConeLe (X θ) V) ∧ ∀ A, (∀ θ, C.ConeLe (X θ) A) → C.ConeLe V A) := rfl

/-- Characterization of `PointedCone.IsVectorSup`. -/
@[simp, grind =]
lemma isVectorSup_iff {C : PointedCone R E} {Θ : Type*} {X : Θ → E} {V : E} :
    C.IsVectorSup X V ↔ (∀ θ, C.ConeLe (X θ) V) ∧ ∀ A, (∀ θ, C.ConeLe (X θ) A) → C.ConeLe V A :=
  .rfl

/-- The set `VSup_C(X)` of all ideal-point suprema of `X : Θ → E` with respect to `C`. -/
def vsupSet (C : PointedCone R E) {Θ : Type*} (X : Θ → E) : Set E :=
  {V | C.IsVectorSup X V}

/-- Definitional equality for `PointedCone.vsupSet`. -/
lemma vsupSet_def (C : PointedCone R E) {Θ : Type*} (X : Θ → E) :
    C.vsupSet X = {V | C.IsVectorSup X V} := rfl

/-- Membership characterization for `PointedCone.vsupSet`. -/
@[simp, grind =]
lemma mem_vsupSet_iff {C : PointedCone R E} {Θ : Type*} {X : Θ → E} {V : E} :
    V ∈ C.vsupSet X ↔ C.IsVectorSup X V := .rfl

/-- Chosen ideal-point supremum `vsup` extracted from a nonemptiness witness of `C.vsupSet X`. -/
noncomputable def vsup (C : PointedCone R E) {Θ : Type*} (X : Θ → E)
    (hX : (C.vsupSet X).Nonempty) : E := hX.choose

/-- Definitional formula for `PointedCone.vsup`. -/
lemma vsup_def (C : PointedCone R E) {Θ : Type*} (X : Θ → E) (hX : (C.vsupSet X).Nonempty) :
    C.vsup X hX = hX.choose := rfl

/-- The selected representative `C.vsup X hX` satisfies `IsVectorSup`. -/
theorem vsup_mem (C : PointedCone R E) {Θ : Type*} (X : Θ → E) (hX : (C.vsupSet X).Nonempty) :
    C.vsup X hX ∈ C.vsupSet X := hX.choose_spec

/-- Cone-intersection characterization of ideal-point suprema: `C.IsVectorSup X V` iff
`V ∈ ⋂ θ, ({X θ} + C)` and `⋂ θ, ({X θ} + C) ⊆ {V} + C`. -/
theorem isVectorSup_iff_iInter_add {C : PointedCone R E} {Θ : Type*} {X : Θ → E} {V : E} :
    C.IsVectorSup X V ↔
      V ∈ ⋂ θ, ({X θ} + (C : Set E)) ∧ (⋂ θ, ({X θ} + (C : Set E))) ⊆ {V} + (C : Set E) := by
  simp only [isVectorSup_iff, Set.mem_iInter, mem_singleton_add_coe_iff, Set.subset_def]

/-- When `C.IsVectorSup X V` holds, the intersection of upper cone translates equals `{V} + C`. -/
theorem iInter_singleton_add_eq_of_isVectorSup {C : PointedCone R E} {Θ : Type*} {X : Θ → E}
    {V : E} (hV : C.IsVectorSup X V) :
    (⋂ θ, ({X θ} + (C : Set E))) = {V} + (C : Set E) := by
  refine Set.Subset.antisymm (isVectorSup_iff_iInter_add.mp hV).2 fun z hz ↦ ?_
  rw [mem_singleton_add_coe_iff] at hz
  rw [Set.mem_iInter]
  intro θ
  exact mem_singleton_add_coe_iff.mpr (coneLe_trans (hV.1 θ) hz)

/-- Conversely, `{V} + C = ⋂ θ, ({X θ} + C)` implies `C.IsVectorSup X V`. -/
theorem isVectorSup_of_iInter_singleton_add_eq {C : PointedCone R E} {Θ : Type*} {X : Θ → E}
    {V : E} (h : (⋂ θ, ({X θ} + (C : Set E))) = {V} + (C : Set E)) :
    C.IsVectorSup X V :=
  isVectorSup_iff_iInter_add.mpr
    ⟨h ▸ mem_singleton_add_coe_iff.mpr (C.coneLe_refl V), fun _ hz ↦ h ▸ hz⟩

/-- Mutual preorder equivalence of any two ideal-point suprema of the same family. -/
theorem isVectorSup_coneLe_and_coneLe {C : PointedCone R E} {Θ : Type*} {X : Θ → E} {V W : E}
    (hV : C.IsVectorSup X V) (hW : C.IsVectorSup X W) :
    C.ConeLe V W ∧ C.ConeLe W V :=
  ⟨hV.2 W hW.1, hW.2 V hV.1⟩

/-- Equality of upper cone translates `{V} + C = {W} + C` for any two suprema `V, W ∈ vsupSet`. -/
theorem singleton_add_coe_eq_of_isVectorSup {C : PointedCone R E} {Θ : Type*} {X : Θ → E}
    {V W : E} (hV : C.IsVectorSup X V) (hW : C.IsVectorSup X W) :
    {V} + (C : Set E) = {W} + (C : Set E) := by
  ext z
  simp only [mem_singleton_add_coe_iff]
  have ⟨hVW, hWV⟩ := isVectorSup_coneLe_and_coneLe hV hW
  exact ⟨fun hVz ↦ coneLe_trans hWV hVz, fun hWz ↦ coneLe_trans hVW hWz⟩

/-- Equality of lower cone translates `{V} - C = {W} - C` for any two suprema `V, W ∈ vsupSet`. -/
theorem singleton_sub_coe_eq_of_isVectorSup {C : PointedCone R E} {Θ : Type*} {X : Θ → E}
    {V W : E} (hV : C.IsVectorSup X V) (hW : C.IsVectorSup X W) :
    {V} - (C : Set E) = {W} - (C : Set E) := by
  ext z
  simp only [mem_sub_coe_iff, Set.mem_singleton_iff, exists_eq_left]
  have ⟨hVW, hWV⟩ := isVectorSup_coneLe_and_coneLe hV hW
  exact ⟨fun hzV ↦ coneLe_trans hzV hVW, fun hzW ↦ coneLe_trans hzW hWV⟩

/-- Set-sum upper-cone invariance: `{V} + C = C.vsupSet X + C` for every `V ∈ C.vsupSet X`. -/
theorem vsupSet_add_coe_eq {C : PointedCone R E} {Θ : Type*} {X : Θ → E} {V : E}
    (hV : V ∈ C.vsupSet X) :
    {V} + (C : Set E) = C.vsupSet X + (C : Set E) := by
  ext z
  simp only [mem_add_coe_iff, Set.mem_singleton_iff, exists_eq_left, mem_vsupSet_iff]
  refine ⟨fun hVz ↦ ⟨V, hV, hVz⟩, fun ⟨W, hW, hWz⟩ ↦ ?_⟩
  exact coneLe_trans (isVectorSup_coneLe_and_coneLe hV hW).1 hWz

/-- Set-difference lower-cone invariance: `{V} - C = C.vsupSet X - C` for every
`V ∈ C.vsupSet X`. -/
theorem vsupSet_sub_coe_eq {C : PointedCone R E} {Θ : Type*} {X : Θ → E} {V : E}
    (hV : V ∈ C.vsupSet X) :
    {V} - (C : Set E) = C.vsupSet X - (C : Set E) := by
  ext z
  simp only [mem_sub_coe_iff, Set.mem_singleton_iff, exists_eq_left, mem_vsupSet_iff]
  refine ⟨fun hzV ↦ ⟨V, hV, hzV⟩, fun ⟨W, hW, hzW⟩ ↦ ?_⟩
  exact coneLe_trans hzW (isVectorSup_coneLe_and_coneLe hV hW).2

/-- If `C` is salient (`C ∩ (-C) = {0}`), any two ideal-point suprema of `X` coincide. -/
theorem eq_of_isVectorSup {C : PointedCone R E} (hC : (C : ConvexCone R E).Salient)
    {Θ : Type*} {X : Θ → E} {V W : E} (hV : C.IsVectorSup X V) (hW : C.IsVectorSup X W) :
    V = W :=
  coneLe_antisymm hC (hV.2 W hW.1) (hW.2 V hV.1)

/-- If `C` is salient and `V ∈ C.vsupSet X`, then `C.vsupSet X = {V}`. -/
theorem vsupSet_eq_singleton_of_salient {C : PointedCone R E} (hC : (C : ConvexCone R E).Salient)
    {Θ : Type*} {X : Θ → E} {V : E} (hV : V ∈ C.vsupSet X) :
    C.vsupSet X = {V} :=
  Set.ext fun _ ↦ ⟨fun hW ↦ eq_of_isVectorSup hC hW hV, fun h ↦ h ▸ hV⟩

/-- Adding a shift `b : E` to every member `X θ` satisfies `IsVectorSup (fun θ ↦ X θ + b) (V + b)`
iff `IsVectorSup X V`. -/
theorem isVectorSup_add_const_iff {C : PointedCone R E} {Θ : Type*} {X : Θ → E} {V b : E} :
    C.IsVectorSup (fun θ ↦ X θ + b) (V + b) ↔ C.IsVectorSup X V := by
  refine ⟨fun ⟨hup, hmin⟩ ↦ ⟨fun θ ↦ ?_, fun A hA ↦ ?_⟩,
    fun ⟨hup, hmin⟩ ↦ ⟨fun θ ↦ coneLe_add_right (hup θ) b, fun A hA ↦ ?_⟩⟩
  · have h := hup θ
    rw [coneLe_iff, add_sub_add_right_eq_sub] at h
    exact h
  · have h := hmin (A + b) fun θ ↦ coneLe_add_right (hA θ) b
    rw [coneLe_iff, add_sub_add_right_eq_sub] at h
    exact h
  · have hA' : ∀ θ, C.ConeLe (X θ) (A - b) := fun θ ↦ by
      have h := hA θ
      rw [coneLe_iff, show A - b - X θ = A - (X θ + b) by abel]
      exact h
    have h := hmin (A - b) hA'
    rw [coneLe_iff] at h ⊢
    simpa only [sub_sub_eq_add_sub, add_comm A b, add_sub_add_right_eq_sub,
      show A - (V + b) = A - b - V by abel] using h

/-- Exact translation equivariance of the supremum set: `vsupSet (X + b) = (· + b) '' vsupSet X`. -/
theorem vsupSet_add_const (C : PointedCone R E) {Θ : Type*} (X : Θ → E) (b : E) :
    C.vsupSet (fun θ ↦ X θ + b) = (fun V ↦ V + b) '' C.vsupSet X := by
  ext W
  simp only [Set.mem_image, mem_vsupSet_iff]
  refine ⟨fun hW ↦ ⟨W - b, ?_, sub_add_cancel W b⟩, fun ⟨V, hV, hVW⟩ ↦ ?_⟩
  · rw [← isVectorSup_add_const_iff (b := b), sub_add_cancel]
    exact hW
  · rw [← hVW]
    exact isVectorSup_add_const_iff.mpr hV

/-- Set-sum translation equivariance: `C.vsupSet (fun θ ↦ X θ + b) = C.vsupSet X + {b}`. -/
theorem vsupSet_add_const_eq_add_singleton (C : PointedCone R E) {Θ : Type*} (X : Θ → E)
    (b : E) :
    C.vsupSet (fun θ ↦ X θ + b) = C.vsupSet X + {b} := by
  rw [vsupSet_add_const]
  ext W
  simp

/-- Pointwise monotonicity of ideal-point suprema: if `X θ ⪯_C Y θ` for all `θ`, then
`V ⪯_C W` for any suprema `V ∈ vsupSet X` and `W ∈ vsupSet Y`. -/
theorem isVectorSup_mono {C : PointedCone R E} {Θ : Type*} {X Y : Θ → E} {V W : E}
    (hXY : ∀ θ, C.ConeLe (X θ) (Y θ)) (hV : C.IsVectorSup X V) (hW : C.IsVectorSup Y W) :
    C.ConeLe V W :=
  hV.2 W fun θ ↦ coneLe_trans (hXY θ) (hW.1 θ)

/-- Selected-supremum monotonicity: `C.ConeLe (C.vsup X hX) (C.vsup Y hY)` when `X ≤ Y`. -/
theorem vsup_mono {C : PointedCone R E} {Θ : Type*} {X Y : Θ → E}
    (hXY : ∀ θ, C.ConeLe (X θ) (Y θ)) (hX : (C.vsupSet X).Nonempty)
    (hY : (C.vsupSet Y).Nonempty) :
    C.ConeLe (C.vsup X hX) (C.vsup Y hY) :=
  isVectorSup_mono hXY (vsup_mem C X hX) (vsup_mem C Y hY)

/-- `U` is an ideal-point infimum (greatest lower bound) of `X : Θ → E` with respect to
`C.ConeLe`. -/
def IsVectorInf (C : PointedCone R E) {Θ : Type*} (X : Θ → E) (U : E) : Prop :=
  (∀ θ, C.ConeLe U (X θ)) ∧ ∀ A, (∀ θ, C.ConeLe A (X θ)) → C.ConeLe A U

/-- Definitional equality for `PointedCone.IsVectorInf`. -/
lemma isVectorInf_def (C : PointedCone R E) {Θ : Type*} (X : Θ → E) (U : E) :
    C.IsVectorInf X U =
      ((∀ θ, C.ConeLe U (X θ)) ∧ ∀ A, (∀ θ, C.ConeLe A (X θ)) → C.ConeLe A U) := rfl

/-- Characterization of `PointedCone.IsVectorInf`. -/
@[simp, grind =]
lemma isVectorInf_iff {C : PointedCone R E} {Θ : Type*} {X : Θ → E} {U : E} :
    C.IsVectorInf X U ↔
      (∀ θ, C.ConeLe U (X θ)) ∧ ∀ A, (∀ θ, C.ConeLe A (X θ)) → C.ConeLe A U := .rfl

/-- Dual equivalence `C.IsVectorInf X U ↔ C.IsVectorSup (-X) (-U)`. -/
theorem isVectorInf_iff_neg_isVectorSup {C : PointedCone R E} {Θ : Type*} {X : Θ → E} {U : E} :
    C.IsVectorInf X U ↔ C.IsVectorSup (fun θ ↦ -X θ) (-U) := by
  simp only [isVectorInf_iff, isVectorSup_iff]
  refine ⟨fun ⟨hl, hmax⟩ ↦ ⟨fun θ ↦ coneLe_neg_iff.mpr (hl θ), fun A hA ↦ ?_⟩,
    fun ⟨hl, hmax⟩ ↦ ⟨fun θ ↦ coneLe_neg_iff.mp (hl θ), fun A hA ↦ ?_⟩⟩
  · rw [← neg_neg A, coneLe_neg_iff]
    exact hmax (-A) fun θ ↦ coneLe_neg_iff.mp (by simpa only [neg_neg] using hA θ)
  · rw [← coneLe_neg_iff]
    exact hmax (-A) fun θ ↦ coneLe_neg_iff.mpr (hA θ)

/-- Set `VInf_C(X)` of all ideal-point infima of `X : Θ → E`. -/
def vinfSet (C : PointedCone R E) {Θ : Type*} (X : Θ → E) : Set E :=
  {U | C.IsVectorInf X U}

/-- Definitional equality for `PointedCone.vinfSet`. -/
lemma vinfSet_def (C : PointedCone R E) {Θ : Type*} (X : Θ → E) :
    C.vinfSet X = {U | C.IsVectorInf X U} := rfl

/-- Membership characterization for `PointedCone.vinfSet`. -/
@[simp, grind =]
lemma mem_vinfSet_iff {C : PointedCone R E} {Θ : Type*} {X : Θ → E} {U : E} :
    U ∈ C.vinfSet X ↔ C.IsVectorInf X U := .rfl

/-- Exact duality `C.vinfSet X = -C.vsupSet (fun θ ↦ -X θ)`. -/
theorem vinfSet_eq_neg_vsupSet (C : PointedCone R E) {Θ : Type*} (X : Θ → E) :
    C.vinfSet X = -(C.vsupSet (fun θ ↦ -X θ)) := by
  ext U
  rw [Set.mem_neg, mem_vinfSet_iff, mem_vsupSet_iff, isVectorInf_iff_neg_isVectorSup]

/-- Ideal-point infimum selector `vinf X hX := -vsup (-X)`. -/
noncomputable def vinf (C : PointedCone R E) {Θ : Type*} (X : Θ → E)
    (hX : (C.vsupSet (fun θ ↦ -X θ)).Nonempty) : E :=
  -C.vsup (fun θ ↦ -X θ) hX

/-- Definitional equality for `PointedCone.vinf`. -/
lemma vinf_def (C : PointedCone R E) {Θ : Type*} (X : Θ → E)
    (hX : (C.vsupSet (fun θ ↦ -X θ)).Nonempty) :
    C.vinf X hX = -C.vsup (fun θ ↦ -X θ) hX := rfl

/-- The infimum `C.vinf X hX` satisfies `IsVectorInf`. -/
theorem vinf_mem (C : PointedCone R E) {Θ : Type*} (X : Θ → E)
    (hX : (C.vsupSet (fun θ ↦ -X θ)).Nonempty) :
    C.vinf X hX ∈ C.vinfSet X := by
  rw [vinfSet_eq_neg_vsupSet, Set.mem_neg, vinf_def, neg_neg]
  exact vsup_mem C _ hX

end VectorSupBasic

/-! ### Solid-cone common upper bounds in normed spaces -/

section SolidUpperBoundStatic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pairwise common upper bound in any real normed space ordered by a pointed convex cone with
nonempty interior. -/
theorem exists_coneLe_pair_of_mem_interior {C : PointedCone ℝ E}
    (hC : (interior (C : Set E)).Nonempty) (x y : E) :
    ∃ v : E, C.ConeLe x v ∧ C.ConeLe y v := by
  obtain ⟨x₀, hx₀⟩ := hC
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  let α : ℝ := (2 / r) * ‖y - x‖
  refine ⟨x + α • x₀, ?_, ?_⟩
  · rw [coneLe_iff, add_sub_cancel_left]
    exact C.smul_mem (mul_nonneg (by positivity) (norm_nonneg _)) (interior_subset hx₀)
  · rw [coneLe_iff]
    by_cases hxy : y = x
    · subst hxy
      dsimp [α]
      rw [sub_self, norm_zero, mul_zero, zero_smul, add_zero, sub_self]
      exact C.zero_mem
    · have hnorm : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hα : 0 < α := mul_pos (div_pos two_pos hr) hnorm
      have heq : x + α • x₀ - y = α • (x₀ + α⁻¹ • (x - y)) := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ hα.ne', one_smul]; abel
      rw [heq]
      refine C.smul_mem hα.le (hball ?_)
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hα.le), norm_sub_rev]
      calc α⁻¹ * ‖y - x‖
          = (2 / r * ‖y - x‖)⁻¹ * ‖y - x‖ := rfl
        _ = r / 2 := by field_simp
        _ < r := half_lt_self hr

/-- Every finite family `x : Θ → E` admits a common upper bound under a solid pointed convex
cone. -/
theorem iInter_singleton_add_nonempty {C : PointedCone ℝ E}
    (hC : (interior (C : Set E)).Nonempty) {Θ : Type*} [Finite Θ] (x : Θ → E) :
    (⋂ θ, ({x θ} + (C : Set E))).Nonempty := by
  classical
  let _ := Fintype.ofFinite Θ
  suffices h : ∀ s : Finset Θ, ∃ v : E, ∀ θ ∈ s, C.ConeLe (x θ) v by
    obtain ⟨v, hv⟩ := h Finset.univ
    exact ⟨v, Set.mem_iInter.mpr fun θ ↦ mem_singleton_add_coe_iff.mpr (hv θ (Finset.mem_univ θ))⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ hmem ↦ False.elim (Finset.notMem_empty _ hmem)⟩
  | @insert a s _ ih =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨v, hva, hvw⟩ := exists_coneLe_pair_of_mem_interior hC (x a) w
    refine ⟨v, fun θ hθ ↦ ?_⟩
    rcases Finset.mem_insert.mp hθ with rfl | hθs
    · exact hva
    · exact coneLe_trans (hw θ hθs) hvw

end SolidUpperBoundStatic

end PointedCone

/-! ### Dynamic $L^1$ ideal-point suprema, solid upper bounds, and tower invariance -/

namespace MeasureTheory

section DynamicVectorSup
variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `V` is a dynamic ideal-point supremum of `X : Θ → lpMeas E ℝ m 1 P` with respect to
`lpConeLe m P C`. -/
def lpIsVectorSup (m : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω)
    (C : PointedCone ℝ E) {Θ : Type*} (X : Θ → lpMeas E ℝ m 1 P) (V : lpMeas E ℝ m 1 P) : Prop :=
  (lpMeasCone m P C).IsVectorSup X V

/-- Definitional equality for `MeasureTheory.lpIsVectorSup`. -/
lemma lpIsVectorSup_def (m : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω)
    (C : PointedCone ℝ E) {Θ : Type*} (X : Θ → lpMeas E ℝ m 1 P) (V : lpMeas E ℝ m 1 P) :
    lpIsVectorSup m P C X V = (lpMeasCone m P C).IsVectorSup X V := rfl

/-- Characterization of `MeasureTheory.lpIsVectorSup`. -/
@[simp, grind =]
lemma lpIsVectorSup_iff {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} {C : PointedCone ℝ E}
    {Θ : Type*} {X : Θ → lpMeas E ℝ m 1 P} {V : lpMeas E ℝ m 1 P} :
    lpIsVectorSup m P C X V ↔
      (∀ θ, lpConeLe m P C (X θ) V) ∧
        ∀ A, (∀ θ, lpConeLe m P C (X θ) A) → lpConeLe m P C V A := .rfl

/-- Dynamic set `VSup_C^t(X)` of all ideal-point suprema of `X` in `lpMeas E ℝ m 1 P`. -/
noncomputable def lpVsupSet (m : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω)
    (C : PointedCone ℝ E) {Θ : Type*} (X : Θ → lpMeas E ℝ m 1 P) : Set (lpMeas E ℝ m 1 P) :=
  (lpMeasCone m P C).vsupSet X

/-- Definitional equality for `MeasureTheory.lpVsupSet`. -/
lemma lpVsupSet_def (m : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω)
    (C : PointedCone ℝ E) {Θ : Type*} (X : Θ → lpMeas E ℝ m 1 P) :
    lpVsupSet m P C X = (lpMeasCone m P C).vsupSet X := rfl

/-- Membership characterization for `MeasureTheory.lpVsupSet`. -/
@[simp, grind =]
lemma mem_lpVsupSet_iff {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} {C : PointedCone ℝ E}
    {Θ : Type*} {X : Θ → lpMeas E ℝ m 1 P} {V : lpMeas E ℝ m 1 P} :
    V ∈ lpVsupSet m P C X ↔ lpIsVectorSup m P C X V := .rfl

/-- Chosen dynamic ideal-point supremum `lpVsup` from a nonemptiness witness of `lpVsupSet`. -/
noncomputable def lpVsup (m : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω)
    (C : PointedCone ℝ E) {Θ : Type*} (X : Θ → lpMeas E ℝ m 1 P)
    (hX : (lpVsupSet m P C X).Nonempty) : lpMeas E ℝ m 1 P :=
  (lpMeasCone m P C).vsup X hX

/-- Definitional equality for `MeasureTheory.lpVsup`. -/
lemma lpVsup_def (m : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω)
    (C : PointedCone ℝ E) {Θ : Type*} (X : Θ → lpMeas E ℝ m 1 P)
    (hX : (lpVsupSet m P C X).Nonempty) :
    lpVsup m P C X hX = (lpMeasCone m P C).vsup X hX := rfl

/-- The selected representative `lpVsup m P C X hX` satisfies `lpIsVectorSup`. -/
theorem lpVsup_mem (m : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω)
    (C : PointedCone ℝ E) {Θ : Type*} (X : Θ → lpMeas E ℝ m 1 P)
    (hX : (lpVsupSet m P C X).Nonempty) :
    lpVsup m P C X hX ∈ lpVsupSet m P C X :=
  (lpMeasCone m P C).vsup_mem X hX

/-- Cone-intersection characterization of `MeasureTheory.lpIsVectorSup`. -/
theorem lpIsVectorSup_iff_iInter_add {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    {C : PointedCone ℝ E} {Θ : Type*} {X : Θ → lpMeas E ℝ m 1 P} {V : lpMeas E ℝ m 1 P} :
    lpIsVectorSup m P C X V ↔
      V ∈ ⋂ θ, ({X θ} + (lpMeasCone m P C : Set (lpMeas E ℝ m 1 P))) ∧
        (⋂ θ, ({X θ} + (lpMeasCone m P C : Set (lpMeas E ℝ m 1 P)))) ⊆
          {V} + (lpMeasCone m P C : Set (lpMeas E ℝ m 1 P)) :=
  PointedCone.isVectorSup_iff_iInter_add

/-- Set-sum upper-cone invariance in `lpMeas E ℝ m 1 P`. -/
theorem lpVsupSet_add_coe_eq {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    {C : PointedCone ℝ E} {Θ : Type*} {X : Θ → lpMeas E ℝ m 1 P} {V : lpMeas E ℝ m 1 P}
    (hV : V ∈ lpVsupSet m P C X) :
    {V} + (lpMeasCone m P C : Set (lpMeas E ℝ m 1 P)) =
      lpVsupSet m P C X + (lpMeasCone m P C : Set (lpMeas E ℝ m 1 P)) :=
  PointedCone.vsupSet_add_coe_eq hV

/-- Set-difference lower-cone invariance in `lpMeas E ℝ m 1 P`. -/
theorem lpVsupSet_sub_coe_eq {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    {C : PointedCone ℝ E} {Θ : Type*} {X : Θ → lpMeas E ℝ m 1 P} {V : lpMeas E ℝ m 1 P}
    (hV : V ∈ lpVsupSet m P C X) :
    {V} - (lpMeasCone m P C : Set (lpMeas E ℝ m 1 P)) =
      lpVsupSet m P C X - (lpMeasCone m P C : Set (lpMeas E ℝ m 1 P)) :=
  PointedCone.vsupSet_sub_coe_eq hV

/-- When `C` is salient, `lpVsupSet m P C X` is at most a singleton. -/
theorem lpVsupSet_eq_singleton_of_salient {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    {C : PointedCone ℝ E} (hC : (C : ConvexCone ℝ E).Salient) {Θ : Type*}
    {X : Θ → lpMeas E ℝ m 1 P} {V : lpMeas E ℝ m 1 P} (hV : V ∈ lpVsupSet m P C X) :
    lpVsupSet m P C X = {V} :=
  PointedCone.vsupSet_eq_singleton_of_salient (salient_lpMeasCone m P hC) hV

/-- Translation equivariance under random-vector shifts `B : lpMeas E ℝ m 1 P`. -/
theorem lpVsupSet_add_const (m : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω)
    (C : PointedCone ℝ E) {Θ : Type*} (X : Θ → lpMeas E ℝ m 1 P) (B : lpMeas E ℝ m 1 P) :
    lpVsupSet m P C (fun θ ↦ X θ + B) = lpVsupSet m P C X + {B} :=
  (lpMeasCone m P C).vsupSet_add_const_eq_add_singleton X B

/-- Translation equivariance under deterministic constant shifts `b : E`. -/
theorem lpVsupSet_add_lpMeasConst (m : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω}
    (P : Measure[m₀] Ω) [IsFiniteMeasure P] (C : PointedCone ℝ E) {Θ : Type*}
    (X : Θ → lpMeas E ℝ m 1 P) (b : E) :
    lpVsupSet m P C (fun θ ↦ X θ + lpMeasConst m P b) =
      lpVsupSet m P C X + {lpMeasConst m P b} :=
  lpVsupSet_add_const m P C X (lpMeasConst m P b)

/-- Dynamic monotonicity of ideal-point suprema. -/
theorem lpIsVectorSup_mono {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} {C : PointedCone ℝ E}
    {Θ : Type*} {X Y : Θ → lpMeas E ℝ m 1 P} {V W : lpMeas E ℝ m 1 P}
    (hXY : ∀ θ, lpConeLe m P C (X θ) (Y θ))
    (hV : lpIsVectorSup m P C X V) (hW : lpIsVectorSup m P C Y W) :
    lpConeLe m P C V W :=
  PointedCone.isVectorSup_mono hXY hV hW

/-- Dynamic monotonicity for selected `lpVsup` representatives. -/
theorem lpVsup_mono {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} {C : PointedCone ℝ E}
    {Θ : Type*} {X Y : Θ → lpMeas E ℝ m 1 P} (hXY : ∀ θ, lpConeLe m P C (X θ) (Y θ))
    (hX : (lpVsupSet m P C X).Nonempty) (hY : (lpVsupSet m P C Y).Nonempty) :
    lpConeLe m P C (lpVsup m P C X hX) (lpVsup m P C Y hY) :=
  PointedCone.vsup_mono hXY hX hY

end DynamicVectorSup

section TowerInvarianceHelpers
variable {Ω E : Type*} {m m_amb : MeasurableSpace Ω}

private lemma lpVsupSet_add_coe_eq_of_mutual [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure[m_amb] Ω} {C : PointedCone ℝ E} {Θ : Type*}
    {X Y : Θ → lpMeas E ℝ m 1 P}
    (hXY : ∀ UV ∈ lpVsupSet m P C X, ∀ UW ∈ lpVsupSet m P C Y,
      lpConeLe m P C UV UW ∧ lpConeLe m P C UW UV)
    (hneX : (lpVsupSet m P C X).Nonempty) (hneY : (lpVsupSet m P C Y).Nonempty) :
    lpVsupSet m P C X + (lpMeasCone m P C : Set (lpMeas E ℝ m 1 P)) =
      lpVsupSet m P C Y + (lpMeasCone m P C : Set (lpMeas E ℝ m 1 P)) := by
  obtain ⟨UV, hUV⟩ := hneX
  obtain ⟨UW, hUW⟩ := hneY
  have ⟨h1, h2⟩ := hXY UV hUV UW hUW
  rw [← lpVsupSet_add_coe_eq hUV, ← lpVsupSet_add_coe_eq hUW]
  ext Z
  simp only [PointedCone.mem_add_coe_iff, Set.mem_singleton_iff, exists_eq_left]
  exact ⟨fun hZ ↦ PointedCone.coneLe_trans h2 hZ, fun hZ ↦ PointedCone.coneLe_trans h1 hZ⟩

private lemma lpVsupSet_sub_coe_eq_of_mutual [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure[m_amb] Ω} {C : PointedCone ℝ E} {Θ : Type*}
    {X Y : Θ → lpMeas E ℝ m 1 P}
    (hXY : ∀ UV ∈ lpVsupSet m P C X, ∀ UW ∈ lpVsupSet m P C Y,
      lpConeLe m P C UV UW ∧ lpConeLe m P C UW UV)
    (hneX : (lpVsupSet m P C X).Nonempty) (hneY : (lpVsupSet m P C Y).Nonempty) :
    lpVsupSet m P C X - (lpMeasCone m P C : Set (lpMeas E ℝ m 1 P)) =
      lpVsupSet m P C Y - (lpMeasCone m P C : Set (lpMeas E ℝ m 1 P)) := by
  obtain ⟨UV, hUV⟩ := hneX
  obtain ⟨UW, hUW⟩ := hneY
  have ⟨h1, h2⟩ := hXY UV hUV UW hUW
  rw [← lpVsupSet_sub_coe_eq hUV, ← lpVsupSet_sub_coe_eq hUW]
  ext Z
  simp only [PointedCone.mem_sub_coe_iff, Set.mem_singleton_iff, exists_eq_left]
  exact ⟨fun hZ ↦ PointedCone.coneLe_trans hZ h1, fun hZ ↦ PointedCone.coneLe_trans hZ h2⟩

end TowerInvarianceHelpers

section TowerInvariance
variable {Ω E : Type*} {m₀ m₁ m_amb : MeasurableSpace Ω}

/-- Tower choice-invariance (preorder equivalence) in arbitrary Banach spaces for closed cones
`K : ProperCone ℝ E`: replacing `V` by `W` inside `lpVsupSet m₁ P K X` leaves the conditional
expectation suprema `lpConeLe`-equivalent. -/
theorem lpConeLe_condExp_vsupSet_of_properCone [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {P : Measure[m_amb] Ω} {Θ : Type*} {Q : Θ → Measure[m_amb] Ω}
    (hm₀ : m₀ ≤ m_amb) [IsFiniteMeasure P] {c₁ c₂ : Θ → ℝ≥0} (hc₁ : ∀ θ, 0 < c₁ θ)
    (h₁ : ∀ θ, c₁ θ • P ≤ Q θ) (h₂ : ∀ θ, Q θ ≤ c₂ θ • P) (K : ProperCone ℝ E)
    {X : Θ → lpMeas E ℝ m₁ 1 P} {V W : lpMeas E ℝ m₁ 1 P}
    (hV : V ∈ lpVsupSet m₁ P (K : PointedCone ℝ E) X)
    (hW : W ∈ lpVsupSet m₁ P (K : PointedCone ℝ E) X)
    {UV UW : lpMeas E ℝ m₀ 1 P}
    (hUV : UV ∈ lpVsupSet m₀ P (K : PointedCone ℝ E)
      (fun θ ↦ condExpLpEquivCLM hm₀ (hc₁ θ) (h₁ θ) (h₂ θ) (V : Lp E 1 P)))
    (hUW : UW ∈ lpVsupSet m₀ P (K : PointedCone ℝ E)
      (fun θ ↦ condExpLpEquivCLM hm₀ (hc₁ θ) (h₁ θ) (h₂ θ) (W : Lp E 1 P))) :
    lpConeLe m₀ P (K : PointedCone ℝ E) UV UW ∧ lpConeLe m₀ P (K : PointedCone ℝ E) UW UV := by
  have ⟨hVW, hWV⟩ := PointedCone.isVectorSup_coneLe_and_coneLe hV hW
  exact ⟨lpIsVectorSup_mono
      (fun θ ↦ lpConeLe_condExpLpEquivCLM_of_properCone hm₀ (hc₁ θ) (h₁ θ) (h₂ θ) K hVW) hUV hUW,
    lpIsVectorSup_mono
      (fun θ ↦ lpConeLe_condExpLpEquivCLM_of_properCone hm₀ (hc₁ θ) (h₁ θ) (h₂ θ) K hWV) hUW hUV⟩

/-- Upper-cone set-sum tower invariance for closed cones `K : ProperCone ℝ E`. -/
theorem lpVsupSet_condExp_add_eq_of_properCone [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {P : Measure[m_amb] Ω} {Θ : Type*} {Q : Θ → Measure[m_amb] Ω}
    (hm₀ : m₀ ≤ m_amb) [IsFiniteMeasure P] {c₁ c₂ : Θ → ℝ≥0} (hc₁ : ∀ θ, 0 < c₁ θ)
    (h₁ : ∀ θ, c₁ θ • P ≤ Q θ) (h₂ : ∀ θ, Q θ ≤ c₂ θ • P) (K : ProperCone ℝ E)
    {X : Θ → lpMeas E ℝ m₁ 1 P} {V W : lpMeas E ℝ m₁ 1 P}
    (hV : V ∈ lpVsupSet m₁ P (K : PointedCone ℝ E) X)
    (hW : W ∈ lpVsupSet m₁ P (K : PointedCone ℝ E) X)
    (hneV : (lpVsupSet m₀ P (K : PointedCone ℝ E)
      (fun θ ↦ condExpLpEquivCLM hm₀ (hc₁ θ) (h₁ θ) (h₂ θ) (V : Lp E 1 P))).Nonempty)
    (hneW : (lpVsupSet m₀ P (K : PointedCone ℝ E)
      (fun θ ↦ condExpLpEquivCLM hm₀ (hc₁ θ) (h₁ θ) (h₂ θ) (W : Lp E 1 P))).Nonempty) :
    lpVsupSet m₀ P (K : PointedCone ℝ E)
        (fun θ ↦ condExpLpEquivCLM hm₀ (hc₁ θ) (h₁ θ) (h₂ θ) (V : Lp E 1 P)) +
        (lpMeasCone m₀ P (K : PointedCone ℝ E) : Set (lpMeas E ℝ m₀ 1 P)) =
      lpVsupSet m₀ P (K : PointedCone ℝ E)
        (fun θ ↦ condExpLpEquivCLM hm₀ (hc₁ θ) (h₁ θ) (h₂ θ) (W : Lp E 1 P)) +
        (lpMeasCone m₀ P (K : PointedCone ℝ E) : Set (lpMeas E ℝ m₀ 1 P)) :=
  lpVsupSet_add_coe_eq_of_mutual
    (fun _ hUV _ hUW ↦ lpConeLe_condExp_vsupSet_of_properCone hm₀ hc₁ h₁ h₂ K hV hW hUV hUW)
    hneV hneW

/-- Lower-cone set-difference tower invariance for closed cones `K : ProperCone ℝ E`. -/
theorem lpVsupSet_condExp_sub_eq_of_properCone [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {P : Measure[m_amb] Ω} {Θ : Type*} {Q : Θ → Measure[m_amb] Ω}
    (hm₀ : m₀ ≤ m_amb) [IsFiniteMeasure P] {c₁ c₂ : Θ → ℝ≥0} (hc₁ : ∀ θ, 0 < c₁ θ)
    (h₁ : ∀ θ, c₁ θ • P ≤ Q θ) (h₂ : ∀ θ, Q θ ≤ c₂ θ • P) (K : ProperCone ℝ E)
    {X : Θ → lpMeas E ℝ m₁ 1 P} {V W : lpMeas E ℝ m₁ 1 P}
    (hV : V ∈ lpVsupSet m₁ P (K : PointedCone ℝ E) X)
    (hW : W ∈ lpVsupSet m₁ P (K : PointedCone ℝ E) X)
    (hneV : (lpVsupSet m₀ P (K : PointedCone ℝ E)
      (fun θ ↦ condExpLpEquivCLM hm₀ (hc₁ θ) (h₁ θ) (h₂ θ) (V : Lp E 1 P))).Nonempty)
    (hneW : (lpVsupSet m₀ P (K : PointedCone ℝ E)
      (fun θ ↦ condExpLpEquivCLM hm₀ (hc₁ θ) (h₁ θ) (h₂ θ) (W : Lp E 1 P))).Nonempty) :
    lpVsupSet m₀ P (K : PointedCone ℝ E)
        (fun θ ↦ condExpLpEquivCLM hm₀ (hc₁ θ) (h₁ θ) (h₂ θ) (V : Lp E 1 P)) -
        (lpMeasCone m₀ P (K : PointedCone ℝ E) : Set (lpMeas E ℝ m₀ 1 P)) =
      lpVsupSet m₀ P (K : PointedCone ℝ E)
        (fun θ ↦ condExpLpEquivCLM hm₀ (hc₁ θ) (h₁ θ) (h₂ θ) (W : Lp E 1 P)) -
        (lpMeasCone m₀ P (K : PointedCone ℝ E) : Set (lpMeas E ℝ m₀ 1 P)) :=
  lpVsupSet_sub_coe_eq_of_mutual
    (fun _ hUV _ hUW ↦ lpConeLe_condExp_vsupSet_of_properCone hm₀ hc₁ h₁ h₂ K hV hW hUV hUW)
    hneV hneW

/-- Tower choice-invariance (`lpConeLe` equivalence) in finite-dimensional normed spaces for any
Borel-measurable pointed convex cone `C`. -/
theorem lpConeLe_condExp_vsupSet [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure[m_amb] Ω} {Θ : Type*}
    {Q : Θ → Measure[m_amb] Ω} (hm₀ : m₀ ≤ m_amb) [IsFiniteMeasure P] {c₁ c₂ : Θ → ℝ≥0}
    (hc₁ : ∀ θ, 0 < c₁ θ) (h₁ : ∀ θ, c₁ θ • P ≤ Q θ) (h₂ : ∀ θ, Q θ ≤ c₂ θ • P)
    (C : PointedCone ℝ E) (hCm : MeasurableSet (C : Set E))
    {X : Θ → lpMeas E ℝ m₁ 1 P} {V W : lpMeas E ℝ m₁ 1 P}
    (hV : V ∈ lpVsupSet m₁ P C X) (hW : W ∈ lpVsupSet m₁ P C X)
    {UV UW : lpMeas E ℝ m₀ 1 P}
    (hUV : UV ∈ lpVsupSet m₀ P C
      (fun θ ↦ condExpLpEquivCLM hm₀ (hc₁ θ) (h₁ θ) (h₂ θ) (V : Lp E 1 P)))
    (hUW : UW ∈ lpVsupSet m₀ P C
      (fun θ ↦ condExpLpEquivCLM hm₀ (hc₁ θ) (h₁ θ) (h₂ θ) (W : Lp E 1 P))) :
    lpConeLe m₀ P C UV UW ∧ lpConeLe m₀ P C UW UV := by
  have ⟨hVW, hWV⟩ := PointedCone.isVectorSup_coneLe_and_coneLe hV hW
  exact ⟨lpIsVectorSup_mono
      (fun θ ↦ lpConeLe_condExpLpEquivCLM_of_pointedCone hm₀ (hc₁ θ) (h₁ θ) (h₂ θ) C hCm hVW)
      hUV hUW,
    lpIsVectorSup_mono
      (fun θ ↦ lpConeLe_condExpLpEquivCLM_of_pointedCone hm₀ (hc₁ θ) (h₁ θ) (h₂ θ) C hCm hWV)
      hUW hUV⟩

/-- Upper-cone set-sum tower invariance `VSup(E[V|m]) + L(C) = VSup(E[W|m]) + L(C)` for any
Borel-measurable pointed convex cone in finite dimension. -/
theorem lpVsupSet_condExp_add_eq [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure[m_amb] Ω} {Θ : Type*}
    {Q : Θ → Measure[m_amb] Ω} (hm₀ : m₀ ≤ m_amb) [IsFiniteMeasure P] {c₁ c₂ : Θ → ℝ≥0}
    (hc₁ : ∀ θ, 0 < c₁ θ) (h₁ : ∀ θ, c₁ θ • P ≤ Q θ) (h₂ : ∀ θ, Q θ ≤ c₂ θ • P)
    (C : PointedCone ℝ E) (hCm : MeasurableSet (C : Set E))
    {X : Θ → lpMeas E ℝ m₁ 1 P} {V W : lpMeas E ℝ m₁ 1 P}
    (hV : V ∈ lpVsupSet m₁ P C X) (hW : W ∈ lpVsupSet m₁ P C X)
    (hneV : (lpVsupSet m₀ P C
      (fun θ ↦ condExpLpEquivCLM hm₀ (hc₁ θ) (h₁ θ) (h₂ θ) (V : Lp E 1 P))).Nonempty)
    (hneW : (lpVsupSet m₀ P C
      (fun θ ↦ condExpLpEquivCLM hm₀ (hc₁ θ) (h₁ θ) (h₂ θ) (W : Lp E 1 P))).Nonempty) :
    lpVsupSet m₀ P C
        (fun θ ↦ condExpLpEquivCLM hm₀ (hc₁ θ) (h₁ θ) (h₂ θ) (V : Lp E 1 P)) +
        (lpMeasCone m₀ P C : Set (lpMeas E ℝ m₀ 1 P)) =
      lpVsupSet m₀ P C
        (fun θ ↦ condExpLpEquivCLM hm₀ (hc₁ θ) (h₁ θ) (h₂ θ) (W : Lp E 1 P)) +
        (lpMeasCone m₀ P C : Set (lpMeas E ℝ m₀ 1 P)) :=
  lpVsupSet_add_coe_eq_of_mutual
    (fun _ hUV _ hUW ↦ lpConeLe_condExp_vsupSet hm₀ hc₁ h₁ h₂ C hCm hV hW hUV hUW) hneV hneW

/-- Lower-cone set-difference tower invariance `VSup(E[V|m]) - L(C) = VSup(E[W|m]) - L(C)` for
any Borel-measurable pointed convex cone in finite dimension. -/
theorem lpVsupSet_condExp_sub_eq [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure[m_amb] Ω} {Θ : Type*}
    {Q : Θ → Measure[m_amb] Ω} (hm₀ : m₀ ≤ m_amb) [IsFiniteMeasure P] {c₁ c₂ : Θ → ℝ≥0}
    (hc₁ : ∀ θ, 0 < c₁ θ) (h₁ : ∀ θ, c₁ θ • P ≤ Q θ) (h₂ : ∀ θ, Q θ ≤ c₂ θ • P)
    (C : PointedCone ℝ E) (hCm : MeasurableSet (C : Set E))
    {X : Θ → lpMeas E ℝ m₁ 1 P} {V W : lpMeas E ℝ m₁ 1 P}
    (hV : V ∈ lpVsupSet m₁ P C X) (hW : W ∈ lpVsupSet m₁ P C X)
    (hneV : (lpVsupSet m₀ P C
      (fun θ ↦ condExpLpEquivCLM hm₀ (hc₁ θ) (h₁ θ) (h₂ θ) (V : Lp E 1 P))).Nonempty)
    (hneW : (lpVsupSet m₀ P C
      (fun θ ↦ condExpLpEquivCLM hm₀ (hc₁ θ) (h₁ θ) (h₂ θ) (W : Lp E 1 P))).Nonempty) :
    lpVsupSet m₀ P C
        (fun θ ↦ condExpLpEquivCLM hm₀ (hc₁ θ) (h₁ θ) (h₂ θ) (V : Lp E 1 P)) -
        (lpMeasCone m₀ P C : Set (lpMeas E ℝ m₀ 1 P)) =
      lpVsupSet m₀ P C
        (fun θ ↦ condExpLpEquivCLM hm₀ (hc₁ θ) (h₁ θ) (h₂ θ) (W : Lp E 1 P)) -
        (lpMeasCone m₀ P C : Set (lpMeas E ℝ m₀ 1 P)) :=
  lpVsupSet_sub_coe_eq_of_mutual
    (fun _ hUV _ hUW ↦ lpConeLe_condExp_vsupSet hm₀ hc₁ h₁ h₂ C hCm hV hW hUV hUW) hneV hneW

end TowerInvariance

section SolidUpperBoundDynamic
variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pairwise common upper bound in `lpMeas E ℝ m 1 P` for any solid pointed convex cone `C`,
constructed via pointwise radial scaling without assuming interiority of `lpMeasCone`. -/
theorem exists_lpConeLe_pair_of_mem_interior {m m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω)
    {C : PointedCone ℝ E} (hC : (interior (C : Set E)).Nonempty)
    (X Y : lpMeas E ℝ m 1 P) :
    ∃ V : lpMeas E ℝ m 1 P, lpConeLe m P C X V ∧ lpConeLe m P C Y V := by
  obtain ⟨x₀, hx₀⟩ := hC
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  have hx_aem : AEStronglyMeasurable[m] ((X : Lp E 1 P) : Ω → E) P :=
    mem_lpMeas_iff_aestronglyMeasurable.mp X.property
  have hy_aem : AEStronglyMeasurable[m] ((Y : Lp E 1 P) : Ω → E) P :=
    mem_lpMeas_iff_aestronglyMeasurable.mp Y.property
  let xRep : Ω → E := hx_aem.mk ((X : Lp E 1 P) : Ω → E)
  let yRep : Ω → E := hy_aem.mk ((Y : Lp E 1 P) : Ω → E)
  have hx_sm : StronglyMeasurable[m] xRep := hx_aem.stronglyMeasurable_mk
  have hy_sm : StronglyMeasurable[m] yRep := hy_aem.stronglyMeasurable_mk
  have hx_ae : ((X : Lp E 1 P) : Ω → E) =ᵐ[P] xRep := hx_aem.ae_eq_mk
  have hy_ae : ((Y : Lp E 1 P) : Ω → E) =ᵐ[P] yRep := hy_aem.ae_eq_mk
  have hx_mem : MemLp xRep 1 P := (Lp.memLp (X : Lp E 1 P)).ae_eq hx_ae
  have hy_mem : MemLp yRep 1 P := (Lp.memLp (Y : Lp E 1 P)).ae_eq hy_ae
  let vRep : Ω → E := fun ω ↦ xRep ω + ((2 / r) * ‖yRep ω - xRep ω‖) • x₀
  have hv_sm : StronglyMeasurable[m] vRep :=
    hx_sm.add (((hy_sm.sub hx_sm).norm.const_mul (2 / r)).smul stronglyMeasurable_const)
  have hshift_aem : AEStronglyMeasurable (fun ω ↦ ((2 / r) * ‖yRep ω - xRep ω‖) • x₀) P :=
    (((hy_mem.aestronglyMeasurable.sub hx_mem.aestronglyMeasurable).norm.const_mul (2 / r)).smul
      aestronglyMeasurable_const)
  have hshift_mem : MemLp (fun ω ↦ ((2 / r) * ‖yRep ω - xRep ω‖) • x₀) 1 P := by
    refine (hy_mem.sub hx_mem).of_le_mul (c := 2 / r * ‖x₀‖) hshift_aem
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
    exact le_of_eq (by
      change (2 / r * ‖yRep ω - xRep ω‖) * ‖x₀‖ = (2 / r * ‖x₀‖) * ‖yRep ω - xRep ω‖
      ring)
  have hv_mem : MemLp vRep 1 P := hx_mem.add hshift_mem
  let V : lpMeas E ℝ m 1 P :=
    ⟨hv_mem.toLp vRep, mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨vRep, hv_sm, hv_mem.coeFn_toLp⟩⟩
  refine ⟨V, ?_, ?_⟩
  · rw [lpConeLe_iff_ae]
    filter_upwards [hx_ae, hv_mem.coeFn_toLp] with ω hxω hvω
    change ((V : Lp E 1 P) : Ω → E) ω - ((X : Lp E 1 P) : Ω → E) ω ∈ C
    have hV_eq : ((V : Lp E 1 P) : Ω → E) ω = vRep ω := hvω
    rw [hV_eq, hxω]
    dsimp [vRep]
    rw [add_sub_cancel_left]
    exact C.smul_mem (mul_nonneg (by positivity) (norm_nonneg _)) (interior_subset hx₀)
  · rw [lpConeLe_iff_ae]
    filter_upwards [hy_ae, hv_mem.coeFn_toLp] with ω hyω hvω
    change ((V : Lp E 1 P) : Ω → E) ω - ((Y : Lp E 1 P) : Ω → E) ω ∈ C
    have hV_eq : ((V : Lp E 1 P) : Ω → E) ω = vRep ω := hvω
    rw [hV_eq, hyω]
    by_cases hxy : yRep ω = xRep ω
    · simp [vRep, hxy, C.zero_mem]
    · have hnorm : 0 < ‖yRep ω - xRep ω‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      let α : ℝ := (2 / r) * ‖yRep ω - xRep ω‖
      have hα : 0 < α := mul_pos (div_pos two_pos hr) hnorm
      have heq : vRep ω - yRep ω = α • (x₀ + α⁻¹ • (xRep ω - yRep ω)) := by
        dsimp [vRep, α]
        rw [smul_add, smul_smul, mul_inv_cancel₀ hα.ne', one_smul]; abel
      rw [heq]
      refine C.smul_mem hα.le (hball ?_)
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hα.le), norm_sub_rev]
      calc α⁻¹ * ‖yRep ω - xRep ω‖
          = (2 / r * ‖yRep ω - xRep ω‖)⁻¹ * ‖yRep ω - xRep ω‖ := rfl
        _ = r / 2 := by field_simp
        _ < r := half_lt_self hr

/-- Every finite family `X : Θ → lpMeas E ℝ m 1 P` admits a common upper bound in
`lpMeasCone m P C` whenever `C` is solid, without needing $L^1$-interiority. -/
theorem iInter_lpMeasCone_add_nonempty {m m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω)
    {C : PointedCone ℝ E} (hC : (interior (C : Set E)).Nonempty) {Θ : Type*} [Finite Θ]
    (X : Θ → lpMeas E ℝ m 1 P) :
    (⋂ θ, ({X θ} + (lpMeasCone m P C : Set (lpMeas E ℝ m 1 P)))).Nonempty := by
  classical
  let _ := Fintype.ofFinite Θ
  suffices h : ∀ s : Finset Θ, ∃ V : lpMeas E ℝ m 1 P, ∀ θ ∈ s, lpConeLe m P C (X θ) V by
    obtain ⟨V, hV⟩ := h Finset.univ
    exact ⟨V, Set.mem_iInter.mpr fun θ ↦
      PointedCone.mem_singleton_add_coe_iff.mpr (hV θ (Finset.mem_univ θ))⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ hmem ↦ False.elim (Finset.notMem_empty _ hmem)⟩
  | @insert a s _ ih =>
    obtain ⟨W, hW⟩ := ih
    obtain ⟨V, hVa, hVW⟩ := exists_lpConeLe_pair_of_mem_interior P hC (X a) W
    refine ⟨V, fun θ hθ ↦ ?_⟩
    rcases Finset.mem_insert.mp hθ with rfl | hθs
    · exact hVa
    · exact lpConeLe_trans (hW θ hθs) hVW

end SolidUpperBoundDynamic

end MeasureTheory
