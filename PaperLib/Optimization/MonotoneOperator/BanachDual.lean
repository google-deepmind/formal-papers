module

public import PaperLib.Analysis.Convex.BrondstedRockafellar
public import PaperLib.Optimization.MonotoneOperator.BanachFitzpatrick
public import PaperLib.Optimization.VariationalAnalysis.MinimalTime

import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Banach-Space Dual Monotone Operators, Normal Cones, and Type (FPV)

Set-valued monotone operators `A : E → Set (StrongDual ℝ E)` on real normed and Banach spaces,
Fitzpatrick–Phelps–Verona local maximal monotonicity (type `(FPV)`), Rockafellar's sum property
under interior domain qualification, isometric dual transport, Rockafellar's theorem on the maximal
monotonicity of dual normal cones to nonempty closed convex sets in Banach spaces, the
Simons–Verona–Verona normal-cone criterion for type `(FPV)`, and nontrivial separation witnesses.

## Main declarations

- `MonotoneOperator.IsDualMonotonicallyRelated`,
  `MonotoneOperator.isDualMonotonicallyRelated_def`,
  `MonotoneOperator.isDualMonotonicallyRelated_iff`: pairwise monotonic relation to a dual
  operator's graph.
- `MonotoneOperator.isDualMonotone_ofFun_iff`, `MonotoneOperator.isDualMonotone_opAdd`,
  `MonotoneOperator.IsMaximalDualMonotone.effectiveDomain_nonempty`: basic calculus and domain
  nonemptiness for dual monotone operators.
- `MonotoneOperator.IsTypeFPV`, `MonotoneOperator.isTypeFPV_def`, `MonotoneOperator.isTypeFPV_iff`,
  `MonotoneOperator.IsTypeFPV.isMaximalDualMonotone`,
  `MonotoneOperator.IsTypeFPV.mem_of_monotoneOn_open_convex`,
  `MonotoneOperator.HasRockafellarSumProperty`, `MonotoneOperator.hasRockafellarSumProperty_def`,
  `MonotoneOperator.hasRockafellarSumProperty_iff`: type `(FPV)` and Rockafellar's sum property on
  real seminormed spaces.
- `MonotoneOperator.strongDualMap`, `MonotoneOperator.strongDualMap_apply`,
  `MonotoneOperator.strongDualMap_symm_apply`, `MonotoneOperator.strongDualMap_apply_map`,
  `MonotoneOperator.dualCongrOp`, `MonotoneOperator.dualCongrOp_def`,
  `MonotoneOperator.mem_dualCongrOp_iff`, `MonotoneOperator.effectiveDomain_dualCongrOp`,
  `MonotoneOperator.isDualMonotone_dualCongrOp_iff`,
  `MonotoneOperator.isMaximalDualMonotone_dualCongrOp_iff`,
  `MonotoneOperator.isTypeFPV_dualCongrOp_iff`,
  `MonotoneOperator.hasRockafellarSumProperty_iff_of_linearIsometryEquiv`: invariance under linear
  isometric equivalences.
- `MonotoneOperator.effectiveDomain_dualNormalCone`,
  `MonotoneOperator.isDualMonotone_dualNormalCone`,
  `MonotoneOperator.dualNormalCone_eq_singleton_zero_of_mem_interior`,
  `MonotoneOperator.isMaximalDualMonotone_dualNormalCone`: normal-cone calculus and Rockafellar's
  maximal monotonicity theorem for `VariationalAnalysis.dualNormalCone K` on Banach spaces.
- `MonotoneOperator.isTypeFPV_of_forall_opAdd_dualNormalCone`,
  `MonotoneOperator.exists_not_isMaximalDualMonotone_opAdd_dualNormalCone_of_not_isTypeFPV`: the
  Simons–Verona–Verona normal-cone sum criterion for type `(FPV)`.
- `MonotoneOperator.dualNormalCone_univ_eq_ofFun_zero`,
  `MonotoneOperator.isTypeFPV_dualNormalCone_univ`,
  `MonotoneOperator.isTypeFPV_ofFun_zero`,
  `MonotoneOperator.exists_nontrivial_isDualMonotone_not_maximal`,
  `MonotoneOperator.exists_nontrivial_not_isDualMonotone`,
  `MonotoneOperator.not_isMaximalDualMonotone_dualNormalCone_ball`: non-vacuity and sharpness
  witnesses.

## References

* Radu Ioan Bot, *Failure of Rockafellar's Sum Conjecture via an Explicit Non-(FPV) Operator*,
  arXiv:2609.13906 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal

namespace MonotoneOperator

/-! ### Monotonic Relation, Type (FPV), and Rockafellar Sum Property -/

section BasicDefs

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A pair $(z, p) \in E \times E^*$ is *monotonically related* to $\mathrm{gra}(A)$ if
$(p - a)(z - x) \ge 0$ for every $(x, a) \in \mathrm{gra}(A)$. -/
def IsDualMonotonicallyRelated (A : E → Set (StrongDual ℝ E)) (z : E) (p : StrongDual ℝ E) : Prop :=
  ∀ ⦃x : E⦄ ⦃a : StrongDual ℝ E⦄, a ∈ A x → 0 ≤ (p - a) (z - x)

/-- Definitional unfolding of `MonotoneOperator.IsDualMonotonicallyRelated`. -/
theorem isDualMonotonicallyRelated_def (A : E → Set (StrongDual ℝ E)) (z : E)
    (p : StrongDual ℝ E) :
    IsDualMonotonicallyRelated A z p ↔
      ∀ ⦃x : E⦄ ⦃a : StrongDual ℝ E⦄, a ∈ A x → 0 ≤ (p - a) (z - x) :=
  Iff.rfl

/-- Logical characterization of `MonotoneOperator.IsDualMonotonicallyRelated`. -/
@[simp, grind =]
theorem isDualMonotonicallyRelated_iff {A : E → Set (StrongDual ℝ E)} {z : E}
    {p : StrongDual ℝ E} :
    IsDualMonotonicallyRelated A z p ↔
      ∀ ⦃x : E⦄ ⦃a : StrongDual ℝ E⦄, a ∈ A x → 0 ≤ (p - a) (z - x) :=
  Iff.rfl

/-- Pointwise monotonicity characterization for single-valued dual operators `ofFun B`. -/
theorem isDualMonotone_ofFun_iff {B : E → StrongDual ℝ E} :
    IsDualMonotone (ofFun B) ↔ ∀ x y : E, 0 ≤ (B x - B y) (x - y) := by
  simp only [isDualMonotone_iff, mem_ofFun_iff]
  exact ⟨fun h x y ↦ h rfl rfl, fun h _ _ ha _ _ hc ↦ ha ▸ hc ▸ h _ _⟩

/-- Pointwise Minkowski sum of two monotone operators `E → Set (StrongDual ℝ E)` is monotone. -/
theorem isDualMonotone_opAdd {A B : E → Set (StrongDual ℝ E)}
    (hA : IsDualMonotone A) (hB : IsDualMonotone B) : IsDualMonotone (opAdd A B) := by
  rintro x _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ y _ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
  have h1 := hA ha₁ ha₂
  have h2 := hB hb₁ hb₂
  have hid : ((a₁ + b₁) - (a₂ + b₂)) (x - y) = (a₁ - a₂) (x - y) + (b₁ - b₂) (x - y) := by
    simp only [add_apply, sub_apply]
    ring
  rw [hid]
  exact add_nonneg h1 h2

/-- Every maximally monotone dual operator has nonempty effective domain. -/
theorem IsMaximalDualMonotone.effectiveDomain_nonempty {A : E → Set (StrongDual ℝ E)}
    (hA : IsMaximalDualMonotone A) : (effectiveDomain A).Nonempty := by
  obtain ⟨⟨x, a⟩, ha⟩ := hA.graph_nonempty
  exact ⟨x, a, ha⟩

/-- A maximally monotone operator $A : E \rightrightarrows E^*$ is of *type (FPV)* if for every open
convex set $U \subseteq E$ with $U \cap \mathrm{dom}(A) \ne \varnothing$, every pair
$(z, p) \in U \times E^*$ monotonically related to $\mathrm{gra}(A) \cap (U \times E^*)$ belongs to
$\mathrm{gra}(A)$. -/
def IsTypeFPV (A : E → Set (StrongDual ℝ E)) : Prop :=
  IsMaximalDualMonotone A ∧
    ∀ U : Set E, IsOpen U → Convex ℝ U → (U ∩ effectiveDomain A).Nonempty →
      ∀ z ∈ U, ∀ p : StrongDual ℝ E,
        (∀ ⦃x : E⦄ ⦃a : StrongDual ℝ E⦄, x ∈ U → a ∈ A x → 0 ≤ (p - a) (z - x)) → p ∈ A z

/-- Definitional unfolding of `MonotoneOperator.IsTypeFPV`. -/
theorem isTypeFPV_def (A : E → Set (StrongDual ℝ E)) :
    IsTypeFPV A ↔
      IsMaximalDualMonotone A ∧
        ∀ U : Set E, IsOpen U → Convex ℝ U → (U ∩ effectiveDomain A).Nonempty →
          ∀ z ∈ U, ∀ p : StrongDual ℝ E,
            (∀ ⦃x : E⦄ ⦃a : StrongDual ℝ E⦄, x ∈ U → a ∈ A x → 0 ≤ (p - a) (z - x)) → p ∈ A z :=
  Iff.rfl

/-- Logical characterization of `MonotoneOperator.IsTypeFPV`. -/
@[grind =]
theorem isTypeFPV_iff {A : E → Set (StrongDual ℝ E)} :
    IsTypeFPV A ↔
      IsMaximalDualMonotone A ∧
        ∀ U : Set E, IsOpen U → Convex ℝ U → (U ∩ effectiveDomain A).Nonempty →
          ∀ z ∈ U, ∀ p : StrongDual ℝ E,
            (∀ ⦃x : E⦄ ⦃a : StrongDual ℝ E⦄, x ∈ U → a ∈ A x → 0 ≤ (p - a) (z - x)) → p ∈ A z :=
  Iff.rfl

/-- Every type `(FPV)` operator is maximally monotone. -/
theorem IsTypeFPV.isMaximalDualMonotone {A : E → Set (StrongDual ℝ E)} (hA : IsTypeFPV A) :
    IsMaximalDualMonotone A :=
  hA.1

/-- Extract the open-convex local maximality property from `IsTypeFPV`. -/
theorem IsTypeFPV.mem_of_monotoneOn_open_convex {A : E → Set (StrongDual ℝ E)}
    (hA : IsTypeFPV A) {U : Set E} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hU_dom : (U ∩ effectiveDomain A).Nonempty) {z : E} (hz : z ∈ U) {p : StrongDual ℝ E}
    (hp : ∀ ⦃x : E⦄ ⦃a : StrongDual ℝ E⦄, x ∈ U → a ∈ A x → 0 ≤ (p - a) (z - x)) :
    p ∈ A z :=
  hA.2 U hU_open hU_conv hU_dom z hz p hp

end BasicDefs

/-- A real seminormed space $E$ satisfies *Rockafellar's sum property* if the pointwise sum
$A + B$ of any two maximally monotone operators $A, B : E \rightrightarrows E^*$ satisfying
$\mathrm{dom}(A) \cap \mathrm{int}(\mathrm{dom}(B)) \ne \varnothing$ is maximally monotone. -/
def HasRockafellarSumProperty (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ A B : E → Set (StrongDual ℝ E),
    IsMaximalDualMonotone A → IsMaximalDualMonotone B →
      (effectiveDomain A ∩ interior (effectiveDomain B)).Nonempty →
      IsMaximalDualMonotone (opAdd A B)

/-- Definitional unfolding of `MonotoneOperator.HasRockafellarSumProperty`. -/
theorem hasRockafellarSumProperty_def (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    HasRockafellarSumProperty E ↔
      ∀ A B : E → Set (StrongDual ℝ E),
        IsMaximalDualMonotone A → IsMaximalDualMonotone B →
          (effectiveDomain A ∩ interior (effectiveDomain B)).Nonempty →
          IsMaximalDualMonotone (opAdd A B) :=
  Iff.rfl

/-- Logical characterization of `MonotoneOperator.HasRockafellarSumProperty`. -/
@[grind =]
theorem hasRockafellarSumProperty_iff (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    HasRockafellarSumProperty E ↔
      ∀ A B : E → Set (StrongDual ℝ E),
        IsMaximalDualMonotone A → IsMaximalDualMonotone B →
          (effectiveDomain A ∩ interior (effectiveDomain B)).Nonempty →
          IsMaximalDualMonotone (opAdd A B) :=
  Iff.rfl

/-! ### Isometric Dual Transport -/

section IsometricTransport

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- The induced linear isometric equivalence `StrongDual ℝ E ≃ₗᵢ[ℝ] StrongDual ℝ F` associated to
`e : E ≃ₗᵢ[ℝ] F`. -/
noncomputable def strongDualMap (e : E ≃ₗᵢ[ℝ] F) : StrongDual ℝ E ≃ₗᵢ[ℝ] StrongDual ℝ F where
  toFun ℓ := ℓ.comp e.symm.toLinearIsometry.toContinuousLinearMap
  invFun m := m.comp e.toLinearIsometry.toContinuousLinearMap
  left_inv ℓ := by ext x; simp
  right_inv m := by ext y; simp
  map_add' ℓ₁ ℓ₂ := by ext y; simp
  map_smul' c ℓ := by ext y; simp
  norm_map' ℓ := by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ℓ) fun y ↦ ?_
      change ‖ℓ (e.symm y)‖ ≤ ‖ℓ‖ * ‖y‖
      calc ‖ℓ (e.symm y)‖ ≤ ‖ℓ‖ * ‖e.symm y‖ := ℓ.le_opNorm (e.symm y)
        _ = ‖ℓ‖ * ‖y‖ := by rw [e.symm.norm_map]
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
      have hid : (ℓ.comp e.symm.toLinearIsometry.toContinuousLinearMap) (e x) = ℓ x := by
        change ℓ (e.symm (e x)) = ℓ x
        simp
      calc ‖ℓ x‖ = ‖(ℓ.comp e.symm.toLinearIsometry.toContinuousLinearMap) (e x)‖ := by rw [hid]
        _ ≤ ‖ℓ.comp e.symm.toLinearIsometry.toContinuousLinearMap‖ * ‖e x‖ :=
            (ℓ.comp e.symm.toLinearIsometry.toContinuousLinearMap).le_opNorm (e x)
        _ = ‖ℓ.comp e.symm.toLinearIsometry.toContinuousLinearMap‖ * ‖x‖ := by rw [e.norm_map]

/-- Evaluating `strongDualMap e ℓ` at `y` yields `ℓ (e.symm y)`. -/
@[simp]
theorem strongDualMap_apply (e : E ≃ₗᵢ[ℝ] F) (ℓ : StrongDual ℝ E) (y : F) :
    strongDualMap e ℓ y = ℓ (e.symm y) := rfl

/-- Evaluating `(strongDualMap e).symm m` at `x` yields `m (e x)`. -/
@[simp]
theorem strongDualMap_symm_apply (e : E ≃ₗᵢ[ℝ] F) (m : StrongDual ℝ F) (x : E) :
    (strongDualMap e).symm m x = m (e x) := rfl

/-- Naturality of the duality pairing under `strongDualMap`. -/
theorem strongDualMap_apply_map (e : E ≃ₗᵢ[ℝ] F) (ℓ : StrongDual ℝ E) (x : E) :
    strongDualMap e ℓ (e x) = ℓ x := by
  simp

/-- Transport of a dual set-valued operator `A : E → Set (StrongDual ℝ E)` along a linear
isometric equivalence `e : E ≃ₗᵢ[ℝ] F`. -/
noncomputable def dualCongrOp (e : E ≃ₗᵢ[ℝ] F) (A : E → Set (StrongDual ℝ E)) (y : F) :
    Set (StrongDual ℝ F) :=
  strongDualMap e '' A (e.symm y)

/-- Definitional unfolding of `MonotoneOperator.dualCongrOp`. -/
theorem dualCongrOp_def (e : E ≃ₗᵢ[ℝ] F) (A : E → Set (StrongDual ℝ E)) (y : F) :
    dualCongrOp e A y = strongDualMap e '' A (e.symm y) := rfl

/-- Membership characterization for `MonotoneOperator.dualCongrOp`. -/
@[simp, grind =]
theorem mem_dualCongrOp_iff {e : E ≃ₗᵢ[ℝ] F} {A : E → Set (StrongDual ℝ E)} {y : F}
    {m : StrongDual ℝ F} :
    m ∈ dualCongrOp e A y ↔ (strongDualMap e).symm m ∈ A (e.symm y) := by
  simp only [dualCongrOp_def, Set.mem_image]
  exact ⟨fun ⟨a, ha, ham⟩ ↦ by subst ham; simpa using ha,
    fun h ↦ ⟨(strongDualMap e).symm m, h, (strongDualMap e).apply_symm_apply m⟩⟩

/-- Effective domain of `dualCongrOp e A` is the image `e '' effectiveDomain A`. -/
@[simp]
theorem effectiveDomain_dualCongrOp (e : E ≃ₗᵢ[ℝ] F) (A : E → Set (StrongDual ℝ E)) :
    effectiveDomain (dualCongrOp e A) = e '' effectiveDomain A := by
  ext y; simp only [mem_effectiveDomain_iff, Set.mem_image]; constructor
  · rintro ⟨m, hm⟩
    exact ⟨e.symm y, ⟨(strongDualMap e).symm m, mem_dualCongrOp_iff.1 hm⟩, e.apply_symm_apply y⟩
  · rintro ⟨x, ⟨a, ha⟩, rfl⟩
    exact ⟨strongDualMap e a, mem_dualCongrOp_iff.2 (by simpa using ha)⟩

private lemma strongDualMap_pairing_eq (e : E ≃ₗᵢ[ℝ] F) (a₁ a₂ : StrongDual ℝ E) (x₁ x₂ : E) :
    (strongDualMap e a₁ - strongDualMap e a₂) (e x₁ - e x₂) = (a₁ - a₂) (x₁ - x₂) := by
  rw [sub_apply, sub_apply, ← e.map_sub, strongDualMap_apply_map, strongDualMap_apply_map]

private lemma strongDualMap_symm_pairing_eq (e : E ≃ₗᵢ[ℝ] F) (m₁ m₂ : StrongDual ℝ F) (y₁ y₂ : F) :
    ((strongDualMap e).symm m₁ - (strongDualMap e).symm m₂) (e.symm y₁ - e.symm y₂) =
      (m₁ - m₂) (y₁ - y₂) := by
  rw [sub_apply, sub_apply, ← e.symm.map_sub, strongDualMap_symm_apply, strongDualMap_symm_apply,
    e.apply_symm_apply]

/-- Monotonicity is invariant under `dualCongrOp`. -/
theorem isDualMonotone_dualCongrOp_iff (e : E ≃ₗᵢ[ℝ] F) (A : E → Set (StrongDual ℝ E)) :
    IsDualMonotone (dualCongrOp e A) ↔ IsDualMonotone A := by
  constructor
  · intro h x₁ a₁ ha₁ x₂ a₂ ha₂
    have hm := h (x := e x₁) (x' := strongDualMap e a₁) (y := e x₂) (y' := strongDualMap e a₂)
      (mem_dualCongrOp_iff.2 (by simpa using ha₁))
      (mem_dualCongrOp_iff.2 (by simpa using ha₂))
    rwa [strongDualMap_pairing_eq] at hm
  · intro h y₁ m₁ hm₁ y₂ m₂ hm₂
    have ha := h (mem_dualCongrOp_iff.1 hm₁) (mem_dualCongrOp_iff.1 hm₂)
    rwa [strongDualMap_symm_pairing_eq] at ha

/-- Maximal monotonicity is invariant under `dualCongrOp`. -/
theorem isMaximalDualMonotone_dualCongrOp_iff (e : E ≃ₗᵢ[ℝ] F) (A : E → Set (StrongDual ℝ E)) :
    IsMaximalDualMonotone (dualCongrOp e A) ↔ IsMaximalDualMonotone A := by
  rw [isMaximalDualMonotone_iff_forall_mem, isMaximalDualMonotone_iff_forall_mem,
    isDualMonotone_dualCongrOp_iff]
  refine and_congr_right fun _ ↦ ⟨fun h z p hp ↦ ?_, fun h w m hm ↦ ?_⟩
  · have hmem : strongDualMap e p ∈ dualCongrOp e A (e z) := by
      refine h fun y b hb ↦ ?_
      have hsub := hp (mem_dualCongrOp_iff.1 hb)
      have heq : (strongDualMap e p - b) (e z - y) =
          (p - (strongDualMap e).symm b) (z - e.symm y) := by
        rw [← strongDualMap_symm_pairing_eq e (strongDualMap e p) b (e z) y,
          (strongDualMap e).symm_apply_apply, e.symm_apply_apply]
      rwa [heq]
    simpa using mem_dualCongrOp_iff.1 hmem
  · refine mem_dualCongrOp_iff.2 (h fun x a ha ↦ ?_)
    have hsub := hm (y := e x) (y' := strongDualMap e a) (mem_dualCongrOp_iff.2 (by simpa using ha))
    rw [← strongDualMap_symm_pairing_eq e m (strongDualMap e a) w (e x),
      (strongDualMap e).symm_apply_apply, e.symm_apply_apply] at hsub
    exact hsub

/-- Type `(FPV)` is invariant under `dualCongrOp`. -/
theorem isTypeFPV_dualCongrOp_iff (e : E ≃ₗᵢ[ℝ] F) (A : E → Set (StrongDual ℝ E)) :
    IsTypeFPV (dualCongrOp e A) ↔ IsTypeFPV A := by
  rw [isTypeFPV_iff, isTypeFPV_iff, isMaximalDualMonotone_dualCongrOp_iff]
  refine and_congr_right fun _ ↦ ⟨fun h U hUo hUc ⟨x₀, hx₀U, hx₀d⟩ z hz p hp ↦ ?_,
    fun h V hVo hVc ⟨y₀, hy₀V, hy₀d⟩ w hw m hm ↦ ?_⟩
  · have he_open : IsOpen (e '' U) := by
      change IsOpen (e.toHomeomorph '' U)
      exact e.toHomeomorph.isOpenMap U hUo
    have he_conv : Convex ℝ (e '' U) := hUc.linear_image e.toLinearMap
    have he_dom : ((e '' U) ∩ effectiveDomain (dualCongrOp e A)).Nonempty :=
      ⟨e x₀, ⟨x₀, hx₀U, rfl⟩, by rw [effectiveDomain_dualCongrOp]; exact ⟨x₀, hx₀d, rfl⟩⟩
    have hmem := h (e '' U) he_open he_conv he_dom (e z) ⟨z, hz, rfl⟩ (strongDualMap e p)
      fun y b hyb hba ↦ by
        rcases hyb with ⟨x, hxU, rfl⟩
        have ha : (strongDualMap e).symm b ∈ A x := by
          simpa using mem_dualCongrOp_iff.1 hba
        have hsub := hp hxU ha
        have hid : (strongDualMap e p - b) (e z - e x) =
            (p - (strongDualMap e).symm b) (z - x) := by
          rw [sub_apply, sub_apply, ← e.map_sub, strongDualMap_apply_map, strongDualMap_symm_apply]
        rwa [hid]
    simpa using mem_dualCongrOp_iff.1 hmem
  · have he_open : IsOpen (e.symm '' V) := by
      change IsOpen (e.symm.toHomeomorph '' V)
      exact e.symm.toHomeomorph.isOpenMap V hVo
    have he_conv : Convex ℝ (e.symm '' V) := hVc.linear_image e.symm.toLinearMap
    have he_dom : ((e.symm '' V) ∩ effectiveDomain A).Nonempty := by
      rw [effectiveDomain_dualCongrOp] at hy₀d
      rcases hy₀d with ⟨x₀, hx₀d, rfl⟩
      exact ⟨x₀, ⟨e x₀, hy₀V, by simp⟩, hx₀d⟩
    refine mem_dualCongrOp_iff.2 (h (e.symm '' V) he_open he_conv he_dom
      (e.symm w) ⟨w, hw, rfl⟩ ((strongDualMap e).symm m) fun x a hxV ha ↦ ?_)
    rcases hxV with ⟨y, hyV, rfl⟩
    have hsub := hm (a := strongDualMap e a) hyV (mem_dualCongrOp_iff.2 (by simpa using ha))
    rw [← strongDualMap_pairing_eq e ((strongDualMap e).symm m) a (e.symm w) (e.symm y),
      (strongDualMap e).apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
    exact hsub

/-- Rockafellar's sum property is invariant under linear isometric equivalences. -/
theorem hasRockafellarSumProperty_iff_of_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) :
    HasRockafellarSumProperty E ↔ HasRockafellarSumProperty F := by
  have he_add (A B : E → Set (StrongDual ℝ E)) :
      opAdd (dualCongrOp e A) (dualCongrOp e B) = dualCongrOp e (opAdd A B) := by
    funext y; ext m
    simp only [mem_opAdd_iff, mem_dualCongrOp_iff]
    constructor
    · rintro ⟨m₁, hm₁, m₂, hm₂, rfl⟩
      exact ⟨(strongDualMap e).symm m₁, hm₁, (strongDualMap e).symm m₂, hm₂, by simp⟩
    · rintro ⟨a, ha, b, hb, hsum⟩
      refine ⟨strongDualMap e a, by simpa using ha, strongDualMap e b, by simpa using hb, ?_⟩
      ext w
      have hw := congrArg (fun f : StrongDual ℝ E ↦ f (e.symm w)) hsum
      simpa using hw
  have hint (B : E → Set (StrongDual ℝ E)) :
      interior (effectiveDomain (dualCongrOp e B)) = e '' interior (effectiveDomain B) := by
    rw [effectiveDomain_dualCongrOp]
    change interior (e.toHomeomorph '' effectiveDomain B) =
      e.toHomeomorph '' interior (effectiveDomain B)
    exact (e.toHomeomorph.image_interior (effectiveDomain B)).symm
  have he_add' (C D : F → Set (StrongDual ℝ F)) :
      opAdd (dualCongrOp e.symm C) (dualCongrOp e.symm D) = dualCongrOp e.symm (opAdd C D) := by
    funext x; ext ℓ
    simp only [mem_opAdd_iff, mem_dualCongrOp_iff]
    constructor
    · rintro ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, rfl⟩
      exact ⟨(strongDualMap e.symm).symm ℓ₁, hℓ₁, (strongDualMap e.symm).symm ℓ₂, hℓ₂, by simp⟩
    · rintro ⟨m₁, hm₁, m₂, hm₂, hsum⟩
      refine ⟨strongDualMap e.symm m₁, by simpa using hm₁,
        strongDualMap e.symm m₂, by simpa using hm₂, ?_⟩
      ext w
      have hw := congrArg (fun f : StrongDual ℝ F ↦ f (e w)) hsum
      simpa using hw
  have hint' (D : F → Set (StrongDual ℝ F)) :
      interior (effectiveDomain (dualCongrOp e.symm D)) =
        e.symm '' interior (effectiveDomain D) := by
    rw [effectiveDomain_dualCongrOp]
    change interior (e.symm.toHomeomorph '' effectiveDomain D) =
      e.symm.toHomeomorph '' interior (effectiveDomain D)
    exact (e.symm.toHomeomorph.image_interior (effectiveDomain D)).symm
  constructor
  · intro hE C D hC hD ⟨y₀, hy₀C, hy₀D⟩
    have hCE : IsMaximalDualMonotone (dualCongrOp e.symm C) :=
      (isMaximalDualMonotone_dualCongrOp_iff e.symm C).2 hC
    have hDE : IsMaximalDualMonotone (dualCongrOp e.symm D) :=
      (isMaximalDualMonotone_dualCongrOp_iff e.symm D).2 hD
    have hcq : (effectiveDomain (dualCongrOp e.symm C) ∩
        interior (effectiveDomain (dualCongrOp e.symm D))).Nonempty := by
      refine ⟨e.symm y₀, ?_, ?_⟩
      · rw [effectiveDomain_dualCongrOp]; exact ⟨y₀, hy₀C, rfl⟩
      · rw [hint']; exact ⟨y₀, hy₀D, rfl⟩
    have hsumE := hE (dualCongrOp e.symm C) (dualCongrOp e.symm D) hCE hDE hcq
    rw [he_add', isMaximalDualMonotone_dualCongrOp_iff] at hsumE
    exact hsumE
  · intro hF A B hA hB ⟨x₀, hx₀A, hx₀B⟩
    have hAF : IsMaximalDualMonotone (dualCongrOp e A) :=
      (isMaximalDualMonotone_dualCongrOp_iff e A).2 hA
    have hBF : IsMaximalDualMonotone (dualCongrOp e B) :=
      (isMaximalDualMonotone_dualCongrOp_iff e B).2 hB
    have hcq : (effectiveDomain (dualCongrOp e A) ∩
        interior (effectiveDomain (dualCongrOp e B))).Nonempty := by
      refine ⟨e x₀, ?_, ?_⟩
      · rw [effectiveDomain_dualCongrOp]; exact ⟨x₀, hx₀A, rfl⟩
      · rw [hint]; exact ⟨x₀, hx₀B, rfl⟩
    have hsumF := hF (dualCongrOp e A) (dualCongrOp e B) hAF hBF hcq
    rw [he_add, isMaximalDualMonotone_dualCongrOp_iff] at hsumF
    exact hsumF

end IsometricTransport

/-! ### Normal Cones, Rockafellar's Theorem, and the Simons–Verona–Verona Criterion -/

section NormalConesAndFPV

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The effective domain of `VariationalAnalysis.dualNormalCone K` is `K`. -/
@[simp]
theorem effectiveDomain_dualNormalCone (K : Set E) :
    effectiveDomain (VariationalAnalysis.dualNormalCone K) = K := by
  ext x
  exact ⟨fun ⟨_, hx⟩ ↦ hx.1, fun hx ↦ ⟨0, VariationalAnalysis.zero_mem_dualNormalCone_iff.2 hx⟩⟩

/-- For any subset `K : Set E`, `VariationalAnalysis.dualNormalCone K` is monotone. -/
theorem isDualMonotone_dualNormalCone (K : Set E) :
    IsDualMonotone (VariationalAnalysis.dualNormalCone K) := by
  intro x a ha y c hc
  rw [VariationalAnalysis.mem_dualNormalCone_iff] at ha hc
  have h1 : a (y - x) ≤ 0 := ha.2 y hc.1
  have h2 : c (x - y) ≤ 0 := hc.2 x ha.1
  have hneg : a (y - x) = -a (x - y) := by rw [← neg_sub x y, a.map_neg]
  change 0 ≤ a (x - y) - c (x - y)
  linarith

/-- At any interior point `x ∈ interior K`, `VariationalAnalysis.dualNormalCone K x = {0}`. -/
theorem dualNormalCone_eq_singleton_zero_of_mem_interior {K : Set E} {x : E}
    (hx : x ∈ interior K) : VariationalAnalysis.dualNormalCone K x = {0} := by
  refine Subset.antisymm (fun xStar hxStar ↦ ?_) (Set.singleton_subset_iff.2
    (VariationalAnalysis.zero_mem_dualNormalCone_iff.2 (interior_subset hx)))
  rw [Set.mem_singleton_iff]
  ext v
  change xStar v = 0
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  have hle : ∀ w : E, xStar w ≤ 0 := fun w ↦ by
    by_cases hw : w = 0
    · simp [hw]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
      let t : ℝ := r / (2 * ‖w‖)
      have ht_pos : 0 < t := div_pos hr_pos (by positivity)
      have htw_norm : ‖t • w‖ < r := by
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
        calc (r / (2 * ‖w‖)) * ‖w‖ = r / 2 := by field_simp
          _ < r := half_lt_self hr_pos
      have hyK : x + t • w ∈ K :=
        hr_sub (by simpa [Metric.mem_ball, dist_eq_norm] using htw_norm)
      have hineq := (VariationalAnalysis.mem_dualNormalCone_iff.1 hxStar).2 _ hyK
      rw [add_sub_cancel_left, xStar.map_smul, smul_eq_mul] at hineq
      nlinarith
  exact le_antisymm (hle v) (by have hneg := hle (-v); rw [xStar.map_neg] at hneg; linarith)

/-- **Rockafellar's normal-cone maximal monotonicity theorem (1970, Theorem A)**: on any real
Banach space, `VariationalAnalysis.dualNormalCone K` is maximally monotone whenever `K` is nonempty,
closed, and convex. -/
theorem isMaximalDualMonotone_dualNormalCone [CompleteSpace E] {K : Set E}
    (hKne : K.Nonempty) (hKclosed : IsClosed K) (hKconv : Convex ℝ K) :
    IsMaximalDualMonotone (VariationalAnalysis.dualNormalCone K) := by
  rw [isMaximalDualMonotone_iff_forall_mem]
  refine ⟨isDualMonotone_dualNormalCone K, fun z p hp ↦ ?_⟩
  have hz : z ∈ K := by
    by_contra hzK
    obtain ⟨q, u, hqy, hqz⟩ := geometric_hahn_banach_closed_point hKconv hKclosed hzK
    set Δ : ℝ := q z - u
    have hΔ_pos : 0 < Δ := sub_pos.2 hqz
    set s : ℝ := sSup ((fun y : E ↦ q y) '' K)
    have himg_ne : ((fun y : E ↦ q y) '' K).Nonempty := hKne.image q
    have himg_bdd : BddAbove ((fun y : E ↦ q y) '' K) :=
      ⟨u, by rintro _ ⟨y, hy, rfl⟩; exact (hqy y hy).le⟩
    have hs_le_u : s ≤ u := csSup_le himg_ne (by rintro _ ⟨y, hy, rfl⟩; exact (hqy y hy).le)
    obtain ⟨_, ⟨x₀, hx₀K, rfl⟩, hx₀_gt⟩ :=
      exists_lt_of_lt_csSup himg_ne (sub_lt_self s (by positivity : 0 < Δ / 4))
    have hq_le_s : ∀ y ∈ K, q y ≤ s := fun y hy ↦ le_csSup himg_bdd ⟨y, hy, rfl⟩
    let lam : ℝ := max 1 ‖z - x₀‖
    have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖z - x₀‖)
    have hzx₀_le : ‖z - x₀‖ ≤ lam := le_max_right 1 ‖z - x₀‖
    let t : ℝ := 4 * (‖p‖ * (2 * lam) + 1) / Δ
    have ht_pos : 0 < t := div_pos (by positivity) hΔ_pos
    let ε : ℝ := t * (s - q x₀ + Δ / 8)
    have hsq_nonneg : 0 ≤ s - q x₀ := sub_nonneg.2 (hq_le_s x₀ hx₀K)
    have hsq_lt : s - q x₀ < Δ / 4 := by linarith
    have hε_pos : 0 < ε := mul_pos ht_pos (by linarith)
    have hε_lt : ε < t * (3 * Δ / 8) := mul_lt_mul_of_pos_left (by linarith) ht_pos
    let f : E → EReal := VariationalAnalysis.charIndicator K
    have hf_prop : TauCeti.IsProper f := TauCeti.isProper_iff.2
      ⟨fun y ↦ VariationalAnalysis.charIndicator_ne_bot K y, x₀,
        by simp [f, hx₀K]⟩
    have hf_lsc : LowerSemicontinuous f :=
      VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 hKclosed
    have hf_conv : Convex ℝ {w : E × ℝ | f w.1 ≤ (w.2 : EReal)} :=
      VariationalAnalysis.convex_epigraph_charIndicator_iff.2 hKconv
    have htq_eps : t • q ∈ TauCeti.epsSubdifferential (topDualPairing ℝ E).flip f ε x₀ := by
      rw [TauCeti.mem_epsSubdifferential_iff]
      refine ⟨VariationalAnalysis.charIndicator_ne_bot K x₀, by simp [f, hx₀K], fun y ↦ ?_⟩
      by_cases hyK : y ∈ K
      · simp only [f, VariationalAnalysis.charIndicator_of_mem hx₀K,
          VariationalAnalysis.charIndicator_of_mem hyK, zero_add, EReal.coe_nonpos]
        change t * q (y - x₀) - ε ≤ 0
        rw [q.map_sub]
        have hqy_le : q y - q x₀ ≤ s - q x₀ + Δ / 8 := by linarith [hq_le_s y hyK]
        have hmul : t * (q y - q x₀) ≤ t * (s - q x₀ + Δ / 8) :=
          mul_le_mul_of_nonneg_left hqy_le ht_pos.le
        dsimp only [ε]
        linarith
      · simp [f, hyK]
    obtain ⟨x_star, a, hx_star_top, ha_sub, hx_star_norm, ha_norm, -⟩ :=
      TauCeti.brondsted_rockafellar hf_prop hf_lsc hf_conv hε_pos hlam_pos htq_eps
    have hx_starK : x_star ∈ K := by
      by_contra hnot
      exact hx_star_top (VariationalAnalysis.charIndicator_of_notMem hnot)
    have ha_nc : a ∈ VariationalAnalysis.dualNormalCone K x_star := by
      rw [VariationalAnalysis.dualNormalCone_eq_subdifferential_charIndicator]
      exact ha_sub
    have hzx_star_norm : ‖z - x_star‖ ≤ 2 * lam := by
      calc ‖z - x_star‖ = ‖(z - x₀) - (x_star - x₀)‖ := by congr 1; abel
        _ ≤ ‖z - x₀‖ + ‖x_star - x₀‖ := norm_sub_le _ _
        _ ≤ lam + lam := add_le_add hzx₀_le hx_star_norm
        _ = 2 * lam := by ring
    have hmono := hp ha_nc
    change 0 ≤ p (z - x_star) - a (z - x_star) at hmono
    have hp_bound : p (z - x_star) ≤ ‖p‖ * (2 * lam) := by
      calc p (z - x_star) ≤ |p (z - x_star)| := le_abs_self _
        _ ≤ ‖p‖ * ‖z - x_star‖ := p.le_opNorm _
        _ ≤ ‖p‖ * (2 * lam) := mul_le_mul_of_nonneg_left hzx_star_norm (norm_nonneg p)
    have hq_lower : Δ ≤ q (z - x_star) := by
      rw [q.map_sub]
      have hx_star_u : q x_star ≤ u := (hq_le_s x_star hx_starK).trans hs_le_u
      linarith
    have herr_bound : |a (z - x_star) - t * q (z - x_star)| ≤ 2 * ε := by
      have hid : a (z - x_star) - t * q (z - x_star) = (a - t • q) (z - x_star) := by
        simp [smul_eq_mul]
      rw [hid]
      calc |(a - t • q) (z - x_star)|
          ≤ ‖a - t • q‖ * ‖z - x_star‖ := (a - t • q).le_opNorm _
        _ ≤ (ε / lam) * (2 * lam) :=
            mul_le_mul ha_norm hzx_star_norm (norm_nonneg _) (div_pos hε_pos hlam_pos).le
        _ = 2 * ε := by field_simp [hlam_pos.ne']
    have ha_lower : (1 / 4 : ℝ) * t * Δ < a (z - x_star) := by
      have herr_lt : |a (z - x_star) - t * q (z - x_star)| < (3 / 4 : ℝ) * t * Δ :=
        herr_bound.trans_lt (by linarith)
      have hmin : t * q (z - x_star) - (3 / 4 : ℝ) * t * Δ < a (z - x_star) := by
        linarith [(abs_lt.1 herr_lt).1]
      have htq_lower : t * Δ ≤ t * q (z - x_star) :=
        mul_le_mul_of_nonneg_left hq_lower ht_pos.le
      linarith
    have hquarter : (1 / 4 : ℝ) * t * Δ = ‖p‖ * (2 * lam) + 1 := by
      dsimp only [t]
      field_simp [hΔ_pos.ne']
    linarith
  rw [VariationalAnalysis.mem_dualNormalCone_iff]
  refine ⟨hz, fun y hyK ↦ ?_⟩
  have h0y : (0 : StrongDual ℝ E) ∈ VariationalAnalysis.dualNormalCone K y :=
    VariationalAnalysis.zero_mem_dualNormalCone_iff.2 hyK
  have hmono := hp h0y
  change 0 ≤ p (z - y) - (0 : StrongDual ℝ E) (z - y) at hmono
  have hneg : p (y - z) = -p (z - y) := by rw [← neg_sub z y, p.map_neg]
  simp only [zero_apply, sub_zero] at hmono
  linarith

/-- **Simons–Verona–Verona normal-cone criterion for type `(FPV)`**: if
$A : E \rightrightarrows E^*$ is maximally monotone and $A + N_K$ is maximally monotone for every
nonempty closed convex set $K \subseteq E$ satisfying
$\mathrm{dom}(A) \cap \mathrm{int}(K) \ne \varnothing$, then $A$ is of type `(FPV)`. -/
theorem isTypeFPV_of_forall_opAdd_dualNormalCone {A : E → Set (StrongDual ℝ E)}
    (hA : IsMaximalDualMonotone A)
    (hsum : ∀ K : Set E, K.Nonempty → IsClosed K → Convex ℝ K →
      (effectiveDomain A ∩ interior K).Nonempty →
      IsMaximalDualMonotone (opAdd A (VariationalAnalysis.dualNormalCone K))) :
    IsTypeFPV A := by
  refine ⟨hA, fun U hU_open hU_conv ⟨x₀, hx₀U, hx₀d⟩ z hzU p hp ↦ ?_⟩
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.1 (hU_open.mem_nhds hx₀U)
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.mem_nhds_iff.1 (hU_open.mem_nhds hzU)
  let r : ℝ := min r₁ r₂ / 2
  have hr_pos : 0 < r := half_pos (lt_min hr₁_pos hr₂_pos)
  let K : Set E := {w : E | ∃ t ∈ Set.Icc (0 : ℝ) 1, ‖w - ((1 - t) • x₀ + t • z)‖ ≤ r}
  have hx₀K_ball : Metric.ball x₀ r ⊆ K := fun w hw ↦
    ⟨0, Set.left_mem_Icc.2 zero_le_one, by
      simpa only [sub_zero, zero_smul, add_zero, one_smul] using
        (dist_eq_norm w x₀ ▸ Metric.mem_ball.1 hw).le⟩
  have hzK_ball : Metric.ball z r ⊆ K := fun w hw ↦
    ⟨1, Set.right_mem_Icc.2 zero_le_one, by
      simpa only [sub_self, zero_smul, zero_add, one_smul] using
        (dist_eq_norm w z ▸ Metric.mem_ball.1 hw).le⟩
  have hx₀_int : x₀ ∈ interior K :=
    (Metric.isOpen_ball.subset_interior_iff.2 hx₀K_ball) (Metric.mem_ball_self hr_pos)
  have hz_int : z ∈ interior K :=
    (Metric.isOpen_ball.subset_interior_iff.2 hzK_ball) (Metric.mem_ball_self hr_pos)
  have hK_ne : K.Nonempty := ⟨z, interior_subset hz_int⟩
  have hK_conv : Convex ℝ K := by
    rintro w₁ ⟨t₁, ht₁, hw₁⟩ w₂ ⟨t₂, ht₂, hw₂⟩ a b ha hb hab
    refine ⟨a * t₁ + b * t₂, ⟨add_nonneg (mul_nonneg ha ht₁.1) (mul_nonneg hb ht₂.1), by
      nlinarith [ht₁.2, ht₂.2]⟩, ?_⟩
    have hpt : a • w₁ + b • w₂ - ((1 - (a * t₁ + b * t₂)) • x₀ + (a * t₁ + b * t₂) • z) =
        a • (w₁ - ((1 - t₁) • x₀ + t₁ • z)) + b • (w₂ - ((1 - t₂) • x₀ + t₂ • z)) := by
      have h1 : 1 - (a * t₁ + b * t₂) = a * (1 - t₁) + b * (1 - t₂) := by
        calc 1 - (a * t₁ + b * t₂) = (a + b) - (a * t₁ + b * t₂) := by rw [hab]
          _ = a * (1 - t₁) + b * (1 - t₂) := by ring
      rw [h1, add_smul, add_smul, mul_smul, mul_smul, mul_smul, mul_smul,
        smul_sub, smul_sub, smul_add, smul_add]
      abel
    rw [hpt]
    calc ‖a • (w₁ - ((1 - t₁) • x₀ + t₁ • z)) + b • (w₂ - ((1 - t₂) • x₀ + t₂ • z))‖
        ≤ ‖a • (w₁ - ((1 - t₁) • x₀ + t₁ • z))‖ + ‖b • (w₂ - ((1 - t₂) • x₀ + t₂ • z))‖ :=
          norm_add_le _ _
      _ = a * ‖w₁ - ((1 - t₁) • x₀ + t₁ • z)‖ + b * ‖w₂ - ((1 - t₂) • x₀ + t₂ • z)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * r + b * r := add_le_add (mul_le_mul_of_nonneg_left hw₁ ha)
          (mul_le_mul_of_nonneg_left hw₂ hb)
      _ = (a + b) * r := by ring
      _ = r := by rw [hab, one_mul]
  have hK_closed : IsClosed K := by
    rw [← isSeqClosed_iff_isClosed]
    intro w w₀ hw hlim
    choose t ht hnorm using hw
    obtain ⟨t₀, ht₀, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq ht
    refine ⟨t₀, ht₀, ?_⟩
    have hsub_lim : Tendsto (fun k ↦ ‖w (φ k) - ((1 - t (φ k)) • x₀ + t (φ k) • z)‖) atTop
        (𝓝 ‖w₀ - ((1 - t₀) • x₀ + t₀ • z)‖) := by
      have hw_lim : Tendsto (fun k ↦ w (φ k)) atTop (𝓝 w₀) :=
        hlim.comp hφ_mono.tendsto_atTop
      have hseg_lim : Tendsto (fun k ↦ (1 - t (φ k)) • x₀ + t (φ k) • z) atTop
          (𝓝 ((1 - t₀) • x₀ + t₀ • z)) :=
        ((tendsto_const_nhds.sub hφ_lim).smul_const x₀).add (hφ_lim.smul_const z)
      exact (hw_lim.sub hseg_lim).norm
    exact le_of_tendsto hsub_lim (Eventually.of_forall fun k ↦ hnorm (φ k))
  have hK_sub_U : K ⊆ U := by
    rintro w ⟨t, ht, hw⟩
    let v : E := w - ((1 - t) • x₀ + t • z)
    have hv_norm : ‖v‖ ≤ r := hw
    have hv1 : x₀ + v ∈ U := hr₁_sub (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hv_norm.trans_lt (by
        calc min r₁ r₂ / 2 ≤ r₁ / 2 := div_le_div_of_nonneg_right (min_le_left r₁ r₂) zero_le_two
          _ < r₁ := half_lt_self hr₁_pos))
    have hv2 : z + v ∈ U := hr₂_sub (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hv_norm.trans_lt (by
        calc min r₁ r₂ / 2 ≤ r₂ / 2 := div_le_div_of_nonneg_right (min_le_right r₁ r₂) zero_le_two
          _ < r₂ := half_lt_self hr₂_pos))
    have hw_eq : w = (1 - t) • (x₀ + v) + t • (z + v) := by
      dsimp only [v]
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, sub_add_cancel, one_smul]
      abel
    rw [hw_eq]
    exact hU_conv hv1 hv2 (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have hsum_max := hsum K hK_ne hK_closed hK_conv ⟨x₀, hx₀d, hx₀_int⟩
  have hp_sum : p ∈ opAdd A (VariationalAnalysis.dualNormalCone K) z := by
    refine hsum_max.mem_of_monotone fun x w hw ↦ ?_
    rcases mem_opAdd_iff.1 hw with ⟨a, ha, n, hn, rfl⟩
    have hxK : x ∈ K := (VariationalAnalysis.mem_dualNormalCone_iff.1 hn).1
    have hpA : 0 ≤ (p - a) (z - x) := hp (hK_sub_U hxK) ha
    have hn_le : n (z - x) ≤ 0 :=
      (VariationalAnalysis.mem_dualNormalCone_iff.1 hn).2 z (interior_subset hz_int)
    have hid : (p - (a + n)) (z - x) = (p - a) (z - x) - n (z - x) := by
      simp only [sub_apply, add_apply]
      ring
    rw [hid]
    linarith
  rcases mem_opAdd_iff.1 hp_sum with ⟨a, ha, n, hn, han⟩
  rw [dualNormalCone_eq_singleton_zero_of_mem_interior hz_int, Set.mem_singleton_iff] at hn
  subst hn
  rw [add_zero] at han
  subst han
  exact ha

/-- Contrapositive form of the Simons–Verona–Verona `(FPV)` criterion: a maximally monotone
operator that fails type `(FPV)` admits a nonempty closed convex set `K` satisfying Rockafellar's
interior qualification `(effectiveDomain A ∩ interior K).Nonempty` for which `A + N_K` is not
maximally monotone. -/
theorem exists_not_isMaximalDualMonotone_opAdd_dualNormalCone_of_not_isTypeFPV
    {A : E → Set (StrongDual ℝ E)} (hA : IsMaximalDualMonotone A) (hnot : ¬ IsTypeFPV A) :
    ∃ K : Set E, K.Nonempty ∧ IsClosed K ∧ Convex ℝ K ∧
      (effectiveDomain A ∩ interior K).Nonempty ∧
      ¬ IsMaximalDualMonotone (opAdd A (VariationalAnalysis.dualNormalCone K)) := by
  by_contra! hall
  exact hnot (isTypeFPV_of_forall_opAdd_dualNormalCone hA hall)

end NormalConesAndFPV

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma eq_zero_of_forall_mem_open_nonneg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} (hUo : IsOpen U) {z : E} (hzU : z ∈ U) {p : StrongDual ℝ E}
    (hp : ∀ x ∈ U, 0 ≤ p (z - x)) : p = 0 := by
  ext v
  by_cases hv : v = 0
  · simp [hv]
  · obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 (hUo.mem_nhds hzU)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
    let t : ℝ := r / (2 * ‖v‖)
    have ht_pos : 0 < t := div_pos hr_pos (by positivity)
    have hnorm : ‖t • v‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      calc (r / (2 * ‖v‖)) * ‖v‖ = r / 2 := by field_simp
        _ < r := half_lt_self hr_pos
    have h1 := hp (z - t • v) (hr_sub (by
      simpa [Metric.mem_ball, dist_eq_norm, norm_neg] using hnorm))
    have h2 := hp (z + t • v) (hr_sub (by simpa [Metric.mem_ball, dist_eq_norm] using hnorm))
    rw [sub_sub_cancel, p.map_smul, smul_eq_mul] at h1
    rw [sub_add_cancel_left, p.map_neg, p.map_smul, smul_eq_mul] at h2
    have htv : t * p v = 0 := le_antisymm (by linarith) h1
    exact (mul_eq_zero.1 htv).resolve_left ht_pos.ne'

/-- On any real normed space `E`, `dualNormalCone Set.univ` coincides with the zero single-valued
operator `ofFun 0`. -/
@[simp]
theorem dualNormalCone_univ_eq_ofFun_zero (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    VariationalAnalysis.dualNormalCone (Set.univ : Set E) = ofFun (0 : E → StrongDual ℝ E) := by
  funext x
  have hx_int : x ∈ interior (Set.univ : Set E) := by simp
  rw [ofFun_def]
  exact dualNormalCone_eq_singleton_zero_of_mem_interior hx_int

/-- On any real normed space `E`, `dualNormalCone Set.univ` is of type `(FPV)` (hence maximally
monotone). -/
theorem isTypeFPV_dualNormalCone_univ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsTypeFPV (VariationalAnalysis.dualNormalCone (Set.univ : Set E)) := by
  have huniv : ∀ x : E,
      VariationalAnalysis.dualNormalCone (Set.univ : Set E) x = {(0 : StrongDual ℝ E)} :=
    fun x ↦ by
      simp [ofFun_def]
  have hmax : IsMaximalDualMonotone (VariationalAnalysis.dualNormalCone (Set.univ : Set E)) := by
    rw [isMaximalDualMonotone_iff_forall_mem]
    refine ⟨isDualMonotone_dualNormalCone _, fun z p hp ↦ ?_⟩
    have hp0 : p = 0 := eq_zero_of_forall_mem_open_nonneg isOpen_univ (Set.mem_univ z) fun x _ ↦ by
      have h0 : (0 : StrongDual ℝ E) ∈ VariationalAnalysis.dualNormalCone (Set.univ : Set E) x := by
        simp [huniv x]
      simpa [sub_zero] using hp h0
    simp [huniv z, hp0]
  refine ⟨hmax, fun U hUo _ _ z hzU p hp ↦ ?_⟩
  have hp0 : p = 0 := eq_zero_of_forall_mem_open_nonneg hUo hzU fun x hxU ↦ by
    have h0 : (0 : StrongDual ℝ E) ∈ VariationalAnalysis.dualNormalCone (Set.univ : Set E) x := by
      simp [huniv x]
    simpa [sub_zero] using hp hxU h0
  simp [huniv z, hp0]

/-- On any real normed space `E`, the zero single-valued operator `ofFun 0` is of type `(FPV)`. -/
theorem isTypeFPV_ofFun_zero (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsTypeFPV (ofFun (0 : E → StrongDual ℝ E)) := by
  have h := isTypeFPV_dualNormalCone_univ E
  rwa [dualNormalCone_univ_eq_ofFun_zero] at h

/-- Every nontrivial real normed space admits a monotone operator with nonempty domain that is not
maximally monotone. -/
theorem exists_nontrivial_isDualMonotone_not_maximal (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ A : E → Set (StrongDual ℝ E),
      (effectiveDomain A).Nonempty ∧ IsDualMonotone A ∧ ¬ IsMaximalDualMonotone A := by
  classical
  let A : E → Set (StrongDual ℝ E) := fun x ↦ if x = 0 then {0} else ∅
  have hdom : (effectiveDomain A).Nonempty :=
    ⟨0, 0, by simp only [A, ↓reduceIte, Set.mem_singleton_iff]⟩
  have hmono : IsDualMonotone A := fun x a ha y c hc ↦ by
    have hxa : x = 0 ∧ a = 0 := by
      dsimp only [A] at ha
      split_ifs at ha with hx
      · exact ⟨hx, Set.mem_singleton_iff.1 ha⟩
      · exact False.elim ha
    have hyc : y = 0 ∧ c = 0 := by
      dsimp only [A] at hc
      split_ifs at hc with hy
      · exact ⟨hy, Set.mem_singleton_iff.1 hc⟩
      · exact False.elim hc
    rw [hxa.1, hxa.2, hyc.1, hyc.2]
    simp
  refine ⟨A, hdom, hmono, fun hmax ↦ ?_⟩
  obtain ⟨z, hz⟩ := exists_ne (0 : E)
  have hrel : ∀ ⦃x : E⦄ ⦃a : StrongDual ℝ E⦄, a ∈ A x → 0 ≤ (0 - a) (z - x) := fun x a ha ↦ by
    have hxa : x = 0 ∧ a = 0 := by
      dsimp only [A] at ha
      split_ifs at ha with hx
      · exact ⟨hx, Set.mem_singleton_iff.1 ha⟩
      · exact False.elim ha
    rw [hxa.1, hxa.2]
    simp
  have hmem := hmax.mem_of_monotone hrel
  simp only [A, hz, ↓reduceIte] at hmem
  exact hmem

/-- Every nontrivial real normed space admits a single-valued operator that fails to be monotone. -/
theorem exists_nontrivial_not_isDualMonotone (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ B : E → StrongDual ℝ E, ¬ IsDualMonotone (ofFun B) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  have hnorm_ne : ‖x₀‖ ≠ 0 := norm_ne_zero_iff.2 hx₀
  obtain ⟨f, -, hfx₀⟩ := exists_dual_vector ℝ x₀ hnorm_ne
  refine ⟨fun x ↦ -(f x) • f, fun hmono ↦ ?_⟩
  have hineq := isDualMonotone_ofFun_iff.1 hmono x₀ 0
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.2 hx₀
  rw [sub_zero, map_zero, neg_zero, zero_smul, sub_zero] at hineq
  change 0 ≤ (-f x₀) * f x₀ at hineq
  rw [hfx₀, RCLike.ofReal_real_eq_id, id_eq] at hineq
  nlinarith

/-- Closedness of the set `K` in Rockafellar's normal-cone theorem cannot be dropped: on every
nontrivial real normed space `E`, `dualNormalCone (Metric.ball 0 1)` is not maximally monotone. -/
theorem not_isMaximalDualMonotone_dualNormalCone_ball (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ¬ IsMaximalDualMonotone (VariationalAnalysis.dualNormalCone (Metric.ball (0 : E) 1)) := by
  intro hmax
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : E)
  have hy₀_pos : 0 < ‖y₀‖ := norm_pos_iff.2 hy₀
  let z : E := ‖y₀‖⁻¹ • y₀
  have hz_norm : ‖z‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hy₀_pos.le), inv_mul_cancel₀ hy₀_pos.ne']
  have hz_notMem : z ∉ Metric.ball (0 : E) 1 := by
    simp [Metric.mem_ball, dist_eq_norm, hz_norm]
  have hrel :
      ∀ ⦃x : E⦄ ⦃a : StrongDual ℝ E⦄,
        a ∈ VariationalAnalysis.dualNormalCone (Metric.ball (0 : E) 1) x →
          0 ≤ (0 - a) (z - x) :=
    fun x a ha ↦ by
      have hx_ball : x ∈ Metric.ball (0 : E) 1 :=
        (VariationalAnalysis.mem_dualNormalCone_iff.1 ha).1
      have ha0 : a = 0 := by
        have hx_int : x ∈ interior (Metric.ball (0 : E) 1) := by
          rwa [IsOpen.interior_eq Metric.isOpen_ball]
        rw [← Set.mem_singleton_iff, ← dualNormalCone_eq_singleton_zero_of_mem_interior hx_int]
        exact ha
      subst ha0
      simp
  have hz_mem := hmax.mem_of_monotone hrel
  exact hz_notMem (VariationalAnalysis.mem_dualNormalCone_iff.1 hz_mem).1

end Witnesses

end MonotoneOperator
