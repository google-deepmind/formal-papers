module

public import PaperLib.GroupTheory.Coxeter.ChamberedSet
public import PaperLib.GroupTheory.Coxeter.RootDepth
public import PaperLib.GroupTheory.Coxeter.ShortInversion

import PaperLib.GroupTheory.Coxeter.GeneralizedGeometric
import PaperLib.GroupTheory.Coxeter.InfiniteDihedral
import PaperLib.GroupTheory.Coxeter.ReflectionSubgroupRank
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Dominance Order, Dominance-Depth, `m`-Small Roots, and `m`-Low Elements

For an arbitrary Coxeter system `cs : CoxeterSystem M W` (with no finiteness assumptions on `B` or
`W`), this module formalizes the Brink--Howlett--Fu--Dyer--Hohlweg theory of the dominance order on
geometric roots, dominance-depth, `m`-small roots, `m`-low elements, and hyperplane separation in
solid chambered `W`-sets.

## References

* Matthew Dyer, Christophe Hohlweg, Susanna Fishel, Alice Mark, *Shi arrangements and low
  elements in Coxeter groups*, arXiv:2303.16569 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace CoxeterSystem

/-! ### Part 1: Dominance order and elementary properties -/

section DominanceBasic

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The Brink--Howlett--Fu dominance order on geometric roots (`eq:InftyDepth`): `α` dominates `β`
if both are geometric roots and every `w : W` sending `β` to a negative root also sends `α` to a
negative root. -/
def Dominates (α β : B →₀ ℝ) : Prop :=
  α ∈ cs.geometricRoots ∧ β ∈ cs.geometricRoots ∧
    ∀ w : W, cs.geometricRepresentation w β ∈ cs.negGeometricRoots →
      cs.geometricRepresentation w α ∈ cs.negGeometricRoots

theorem dominates_def (α β : B →₀ ℝ) :
    cs.Dominates α β = (α ∈ cs.geometricRoots ∧ β ∈ cs.geometricRoots ∧
      ∀ w : W, cs.geometricRepresentation w β ∈ cs.negGeometricRoots →
        cs.geometricRepresentation w α ∈ cs.negGeometricRoots) := (rfl)

@[simp, grind =]
theorem dominates_iff {α β : B →₀ ℝ} :
    cs.Dominates α β ↔ α ∈ cs.geometricRoots ∧ β ∈ cs.geometricRoots ∧
      ∀ w : W, cs.geometricRepresentation w β ∈ cs.negGeometricRoots →
        cs.geometricRepresentation w α ∈ cs.negGeometricRoots := Iff.rfl

/-- Strict dominance order on geometric roots: `cs.Dominates α β` and `α ≠ β`. -/
def StrictDominates (α β : B →₀ ℝ) : Prop := cs.Dominates α β ∧ α ≠ β

theorem strictDominates_def (α β : B →₀ ℝ) :
    cs.StrictDominates α β = (cs.Dominates α β ∧ α ≠ β) := (rfl)

@[simp, grind =]
theorem strictDominates_iff {α β : B →₀ ℝ} :
    cs.StrictDominates α β ↔ cs.Dominates α β ∧ α ≠ β := Iff.rfl

/-- Reflexivity of dominance on `cs.geometricRoots`. -/
theorem dominates_refl {α : B →₀ ℝ} (hα : α ∈ cs.geometricRoots) : cs.Dominates α α :=
  ⟨hα, hα, fun _ h ↦ h⟩

/-- Transitivity of dominance. -/
theorem dominates_trans {α β γ : B →₀ ℝ} (h₁ : cs.Dominates α β) (h₂ : cs.Dominates β γ) :
    cs.Dominates α γ :=
  ⟨h₁.1, h₂.2.1, fun w h ↦ h₁.2.2 w (h₂.2.2 w h)⟩

/-- `W`-invariance of the dominance order (`prop:DomFu` (iv)). -/
theorem dominates_geometricRepresentation_iff (w : W) (α β : B →₀ ℝ) :
    cs.Dominates (cs.geometricRepresentation w α) (cs.geometricRepresentation w β) ↔
      cs.Dominates α β := by
  simp only [dominates_iff, cs.geometricRepresentation_apply_mem_geometricRoots_iff]
  refine ⟨fun ⟨hα, hβ, h⟩ ↦ ⟨hα, hβ, fun u hu ↦ ?_⟩, fun ⟨hα, hβ, h⟩ ↦ ⟨hα, hβ, fun u hu ↦ ?_⟩⟩
  · simpa [map_mul, mul_apply_eq_comp] using
      h (u * w⁻¹) (by simpa [map_mul, mul_apply_eq_comp] using hu)
  · simpa [map_mul, mul_apply_eq_comp] using
      h (u * w) (by simpa [map_mul, mul_apply_eq_comp] using hu)

/-- Antisymmetry of dominance: if `cs.Dominates α β` and `cs.Dominates β α`, then `α = β`. -/
theorem dominates_antisymm {α β : B →₀ ℝ} (h₁ : cs.Dominates α β) (h₂ : cs.Dominates β α) :
    α = β := by
  obtain ⟨u, i, hui⟩ := cs.mem_geometricRoots.mp h₁.1
  have huα : cs.geometricRepresentation u⁻¹ α = Finsupp.single i 1 := by
    rw [← hui, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  set β' := cs.geometricRepresentation u⁻¹ β
  have h₁' : cs.Dominates (Finsupp.single i 1) β' :=
    huα ▸ (cs.dominates_geometricRepresentation_iff u⁻¹ α β).mpr h₁
  have h₂' : cs.Dominates β' (Finsupp.single i 1) :=
    huα ▸ (cs.dominates_geometricRepresentation_iff u⁻¹ β α).mpr h₂
  have hβ'_pos : 0 < β' :=
    (cs.pos_or_neg_of_mem_geometricRoots h₁'.2.1).resolve_right fun hneg ↦ by
      have h1 := h₁'.2.2 1 (by simpa [cs.mem_negGeometricRoots] using ⟨h₁'.2.1, hneg⟩)
      rw [map_one, one_apply_eq_self, cs.mem_negGeometricRoots] at h1
      exact lt_asymm (cs.mem_posGeometricRoots.mp (cs.single_mem_posGeometricRoots i)).2 h1.2
  have hsβ'_neg : cs.geometricRepresentation (cs.simple i) β' < 0 := by
    refine (cs.mem_negGeometricRoots.mp (h₂'.2.2 (cs.simple i) ?_)).2
    rw [cs.geometricRepresentation_simple, M.geometricReflection_apply_single_self,
      cs.neg_mem_negGeometricRoots_iff]
    exact cs.single_mem_posGeometricRoots i
  have hβ'_eq : β' = Finsupp.single i 1 := by_contra fun hne ↦ by
    have hpos := cs.geometricReflection_pos_of_mem_geometricRoots h₁'.2.1 hβ'_pos hne
    rw [← cs.geometricRepresentation_simple] at hpos; exact lt_asymm hpos hsβ'_neg
  simpa [β', ← mul_apply_eq_comp, ← map_mul] using
    congrArg (cs.geometricRepresentation u) (huα.trans hβ'_eq.symm)

/-- Irreflexivity of strict dominance. -/
theorem strictDominates_irrefl (α : B →₀ ℝ) : ¬ cs.StrictDominates α α := fun h ↦ h.2 rfl

/-- Transitivity of strict dominance. -/
theorem strictDominates_trans {α β γ : B →₀ ℝ}
    (h₁ : cs.StrictDominates α β) (h₂ : cs.StrictDominates β γ) : cs.StrictDominates α γ :=
  ⟨cs.dominates_trans h₁.1 h₂.1, fun h ↦ h₁.2 (cs.dominates_antisymm h₁.1 (h ▸ h₂.1))⟩

/-- On positive geometric roots, `α` dominates `β` iff every `w : W` inverting `β` also inverts
`α` (`eq:InftyDepth`). -/
theorem dominates_iff_forall_mem_rootInversions {α β : B →₀ ℝ}
    (hα : α ∈ cs.posGeometricRoots) (hβ : β ∈ cs.posGeometricRoots) :
    cs.Dominates α β ↔ ∀ w : W, β ∈ cs.rootInversions w → α ∈ cs.rootInversions w := by
  refine ⟨fun h w hw ↦ cs.mem_rootInversions.mpr ⟨hα, h.2.2 w⁻¹ (cs.mem_rootInversions.mp hw).2⟩,
    fun h ↦ ⟨(cs.mem_posGeometricRoots.mp hα).1, (cs.mem_posGeometricRoots.mp hβ).1,
      fun w hw ↦ ?_⟩⟩
  simpa using (cs.mem_rootInversions.mp
    (h w⁻¹ (cs.mem_rootInversions.mpr ⟨hβ, by simpa using hw⟩))).2

/-- Negation reversal for dominance (`prop:DomFu` (i)). -/
theorem dominates_neg_iff (α β : B →₀ ℝ) : cs.Dominates (-β) (-α) ↔ cs.Dominates α β := by
  have hneg : ∀ w : W, ∀ γ ∈ cs.geometricRoots,
      cs.geometricRepresentation w (-γ) ∈ cs.negGeometricRoots ↔
        cs.geometricRepresentation w γ ∉ cs.negGeometricRoots := fun w γ hγ ↦ by
    rw [map_neg, cs.neg_mem_negGeometricRoots_iff,
      cs.mem_posGeometricRoots_iff_not_mem_negGeometricRoots
        ((cs.geometricRepresentation_apply_mem_geometricRoots_iff w).mpr hγ)]
  simp only [dominates_iff, cs.neg_mem_geometricRoots_iff]
  refine ⟨fun ⟨hβ, hα, h⟩ ↦ ⟨hα, hβ, fun w hw ↦ by_contra fun hn ↦
      (hneg w β hβ).mp (h w ((hneg w α hα).mpr hn)) hw⟩,
    fun ⟨hα, hβ, h⟩ ↦ ⟨hβ, hα, fun w hw ↦
      (hneg w β hβ).mpr fun hw' ↦ (hneg w α hα).mp hw (h w hw')⟩⟩

/-- Upward positivity closure of dominance (`cor:DomFu` (vi)). -/
theorem pos_of_dominates {α β : B →₀ ℝ} (h : cs.Dominates α β) (hα : α ∈ cs.posGeometricRoots) :
    β ∈ cs.posGeometricRoots :=
  (cs.mem_posGeometricRoots_iff_not_mem_negGeometricRoots h.2.1).mpr fun hβneg ↦
    (cs.mem_posGeometricRoots_iff_not_mem_negGeometricRoots h.1).mp hα
      (by simpa using h.2.2 1 (by simpa using hβneg))

/-- Downward negativity closure of dominance (`cor:DomFu` (vii)). -/
theorem neg_of_dominates {α β : B →₀ ℝ} (h : cs.Dominates α β) (hβ : β ∈ cs.negGeometricRoots) :
    α ∈ cs.negGeometricRoots := by
  simpa using h.2.2 1 (by simpa using hβ)

end DominanceBasic

/-! ### Part 2: Rank-two reflection subgroups and Fu's characterization -/

section RankTwoAnalysis

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma fin2_eq (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp

private def fin2Sgn (b : Fin 2) : ℤ := if b = 0 then 1 else -1

private lemma fin2Sgn_mul_self (b : Fin 2) : fin2Sgn b * fin2Sgn b = 1 := by
  fin_cases b <;> decide

private lemma fin2Sgn_mul_ne {b₁ b₂ : Fin 2} (h : b₁ ≠ b₂) : fin2Sgn b₁ * fin2Sgn b₂ = -1 := by
  fin_cases b₁ <;> fin_cases b₂ <;> simp_all [fin2Sgn]

private def cheb (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * c * cheb c (n + 1) - cheb c n

private lemma cheb_step_ge_one {c : ℝ} (hc : 1 ≤ c) :
    ∀ n : ℕ, cheb c n + 1 ≤ cheb c (n + 1) ∧ 0 ≤ cheb c n
  | 0 => by simp [cheb]
  | n + 1 => by
    have ⟨ih1, ih2⟩ := cheb_step_ge_one hc n
    refine ⟨?_, by linarith⟩
    change cheb c (n + 1) + 1 ≤ 2 * c * cheb c (n + 1) - cheb c n; nlinarith

private lemma cheb_form_ge_one {c : ℝ} (hc : 1 ≤ c) :
    ∀ n : ℕ, 1 ≤ cheb c (n + 1) - c * cheb c n
  | 0 => by simp [cheb]
  | n + 1 => by
    have ih := cheb_form_ge_one hc n; have hnn := (cheb_step_ge_one hc n).2
    change 1 ≤ (2 * c * cheb c (n + 1) - cheb c n) - c * cheb c (n + 1)
    nlinarith [mul_nonneg (show 0 ≤ c - 1 by linarith)
      (show 0 ≤ cheb c (n + 1) - c * cheb c n by linarith),
      mul_nonneg (show 0 ≤ c ^ 2 - 1 by nlinarith) hnn]

private lemma cheb_eq_sin_div {c θ : ℝ} (hcos : Real.cos θ = c) (hsin : Real.sin θ ≠ 0) :
    ∀ n : ℕ, cheb c n = Real.sin (n * θ) / Real.sin θ
  | 0 => by simp [cheb]
  | 1 => by simp [cheb, div_self hsin]
  | n + 2 => by
    have ih1 := cheb_eq_sin_div hcos hsin (n + 1); have ih0 := cheb_eq_sin_div hcos hsin n
    change 2 * c * cheb c (n + 1) - cheb c n = Real.sin (((n + 2 : ℕ) : ℝ) * θ) / Real.sin θ
    rw [ih1, ih0, ← hcos,
      show ((n + 2 : ℕ) : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ + θ by push_cast; ring,
      show (n : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ - θ by push_cast; ring, Real.sin_add, Real.sin_sub]
    field_simp; ring

private noncomputable def rayVec (c : ℝ) (γ₀ γ₁ : B →₀ ℝ) (b : Fin 2) (n : ℕ) : B →₀ ℝ :=
  if b = 0 then cheb c (n + 1) • γ₀ + cheb c n • γ₁
  else cheb c n • γ₀ + cheb c (n + 1) • γ₁

private lemma geometricRepresentation_rayVec_succ {γ₀ γ₁ : cs.posGeometricRoots} {c : ℝ}
    (hc : M.geometricForm γ₀.val γ₁.val = -c) (n : ℕ) :
    cs.geometricRepresentation (cs.reflectionOfPosRoot γ₀).val (rayVec c γ₀.val γ₁.val 1 n) =
      rayVec c γ₀.val γ₁.val 0 (n + 1) ∧
    cs.geometricRepresentation (cs.reflectionOfPosRoot γ₁).val (rayVec c γ₀.val γ₁.val 0 n) =
      rayVec c γ₀.val γ₁.val 1 (n + 1) := by
  have h00 := cs.geometricForm_self_of_mem_geometricRoots
      (cs.mem_posGeometricRoots.mp γ₀.property).1
  have h11 := cs.geometricForm_self_of_mem_geometricRoots
      (cs.mem_posGeometricRoots.mp γ₁.property).1
  have h10 : M.geometricForm γ₁.val γ₀.val = -c := (M.geometricForm_comm γ₁.val γ₀.val).trans hc
  have hch : cheb c (n + 2) = 2 * c * cheb c (n + 1) - cheb c n := rfl
  constructor
  · simp only [rayVec, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      cs.geometricRepresentation_reflectionOfPosRoot_apply, map_add, map_smul, h00, hc,
      smul_eq_mul]; rw [hch]; module
  · simp only [rayVec, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
      cs.geometricRepresentation_reflectionOfPosRoot_apply, map_add, map_smul, h11, h10,
      smul_eq_mul]; rw [hch]; module

private lemma geometricForm_rayVec_ge_one {γ₀ γ₁ : cs.posGeometricRoots} {c : ℝ}
    (hc : M.geometricForm γ₀.val γ₁.val = -c) (hc1 : 1 ≤ c) :
    ∀ n₁ n₂ : ℕ, ∀ b₁ b₂ : Fin 2,
      (b₁ = b₂ → 1 ≤
          M.geometricForm (rayVec c γ₀.val γ₁.val b₁ n₁) (rayVec c γ₀.val γ₁.val b₂ n₂)) ∧
      (b₁ ≠ b₂ → M.geometricForm (rayVec c γ₀.val γ₁.val b₁ n₁) (rayVec c γ₀.val γ₁.val b₂ n₂) ≤
          -1) := by
  have h00 := cs.geometricForm_self_of_mem_geometricRoots
      (cs.mem_posGeometricRoots.mp γ₀.property).1
  have h11 := cs.geometricForm_self_of_mem_geometricRoots
      (cs.mem_posGeometricRoots.mp γ₁.property).1
  have h10 : M.geometricForm γ₁.val γ₀.val = -c := (M.geometricForm_comm γ₁.val γ₀.val).trans hc
  have hbase : ∀ n b₁ b₂,
      (b₁ = b₂ → 1 ≤ M.geometricForm (rayVec c γ₀.val γ₁.val b₁ 0) (rayVec c γ₀.val γ₁.val b₂ n)) ∧
      (b₁ ≠ b₂ → M.geometricForm (rayVec c γ₀.val γ₁.val b₁ 0) (rayVec c γ₀.val γ₁.val b₂ n) ≤
          -1) := by
    intro n b₁ b₂; have hg0 := cheb_form_ge_one hc1 n; have hg1 := cheb_form_ge_one hc1 (n + 1)
    have hch : cheb c (n + 2) = 2 * c * cheb c (n + 1) - cheb c n := rfl
    rcases fin2_eq b₁ with rfl | rfl <;> rcases fin2_eq b₂ with rfl | rfl <;>
      simp only [rayVec, cheb, one_smul, zero_smul, add_zero, zero_add, ↓reduceIte,
        show (1 : Fin 2) ≠ 0 by decide, map_add, map_smul, h00, h11, hc, h10, smul_eq_mul] <;>
      exact ⟨fun h ↦ by first | linarith | exact absurd h (by decide),
        fun h ↦ by first | linarith | exact absurd rfl h⟩
  have hinv : ∀ γ : cs.posGeometricRoots, ∀ x, cs.geometricRepresentation
      (cs.reflectionOfPosRoot γ).val (cs.geometricRepresentation (cs.reflectionOfPosRoot γ).val x) =
        x := fun γ x ↦ by
    rw [← mul_apply_eq_comp, ← map_mul, (cs.reflectionOfPosRoot γ).property.mul_self,
      map_one, one_apply_eq_self]
  intro n₁; induction n₁ with
  | zero => exact hbase
  | succ n₁ ih =>
    intro n₂ b₁ b₂; cases n₂ with
    | zero =>
      rw [M.geometricForm_comm]
      exact ⟨fun h ↦ (hbase (n₁ + 1) b₂ b₁).1 h.symm, fun h ↦ (hbase (n₁ + 1) b₂ b₁).2 h.symm⟩
    | succ n₂ =>
      rcases fin2_eq b₁ with rfl | rfl <;> rcases fin2_eq b₂ with rfl | rfl
      · refine ⟨fun _ ↦ ?_, fun h ↦ absurd rfl h⟩
        rw [← (geometricRepresentation_rayVec_succ cs hc n₁).1,
          ← (geometricRepresentation_rayVec_succ cs hc n₂).1,
          cs.geometricForm_geometricRepresentation]; exact (ih n₂ 1 1).1 rfl
      · refine ⟨fun h ↦ absurd h (by decide), fun _ ↦ ?_⟩
        rw [← cs.geometricForm_geometricRepresentation (cs.reflectionOfPosRoot γ₀).val,
          ← (geometricRepresentation_rayVec_succ cs hc n₁).1, hinv γ₀,
          (geometricRepresentation_rayVec_succ cs hc (n₂ + 1)).1]
        exact (ih (n₂ + 2) 1 0).2 (by decide)
      · refine ⟨fun h ↦ absurd h (by decide), fun _ ↦ ?_⟩
        rw [← cs.geometricForm_geometricRepresentation (cs.reflectionOfPosRoot γ₁).val,
          ← (geometricRepresentation_rayVec_succ cs hc n₁).2, hinv γ₁,
          (geometricRepresentation_rayVec_succ cs hc (n₂ + 1)).2]
        exact (ih (n₂ + 2) 0 1).2 (by decide)
      · refine ⟨fun _ ↦ ?_, fun h ↦ absurd rfl h⟩
        rw [← (geometricRepresentation_rayVec_succ cs hc n₁).2,
          ← (geometricRepresentation_rayVec_succ cs hc n₂).2,
          cs.geometricForm_geometricRepresentation]; exact (ih n₂ 0 0).1 rfl

private lemma reflectionOfPosRoot_conj_apply {u : W} {γ η : cs.posGeometricRoots}
    (hη : η.val = cs.geometricRepresentation u γ.val ∨
        η.val = -cs.geometricRepresentation u γ.val) :
    (cs.reflectionOfPosRoot η).val = u * (cs.reflectionOfPosRoot γ).val * u⁻¹ := by
  obtain ⟨v, j, hvj⟩ := cs.mem_geometricRoots.mp (cs.mem_posGeometricRoots.mp γ.property).1
  have hγ_ref := cs.reflectionOfPosRoot_coe_of_eq (β := γ) hvj
  rcases hη with hpos | hneg
  · rw [cs.reflectionOfPosRoot_coe_of_eq (u := u * v) (i := j)
      (by rw [map_mul, mul_apply_eq_comp, hvj, hpos]), hγ_ref]; group
  · rw [cs.reflectionOfPosRoot_coe_of_eq (u := u * v * cs.simple j) (i := j) (by
      rw [map_mul, mul_apply_eq_comp, cs.geometricRepresentation_simple,
        M.geometricReflection_apply_single_self, map_neg, map_mul, mul_apply_eq_comp, hvj, hneg]),
      hγ_ref]; group

private lemma sub_rootInversions_iff_reindex_leftInversions {H : Subgroup W}
    (hH : cs.IsReflectionSubgroup H) (e : Fin 2 ≃ cs.canonicalGenerators H) (u : H)
    (γ : cs.posGeometricRoots) (hγH : (cs.reflectionOfPosRoot γ).val ∈ H) :
    γ.val ∈ cs.rootInversions u.val ↔
      (⟨(cs.reflectionOfPosRoot γ).val, hγH⟩ : H) ∈
        ((cs.reflectionSubgroupSystem hH).reindex e.symm).leftInversions u := by
  let csH := cs.reflectionSubgroupSystem hH; let csH2 := csH.reindex e.symm
  rw [← cs.mem_leftInversions_reflectionOfPosRoot_iff]
  have hmem : (cs.reflectionOfPosRoot γ).val ∈ cs.subLeftInversions H u.val ↔
      (cs.reflectionOfPosRoot γ).val ∈ cs.leftInversions u.val := by
    simp [cs.mem_subLeftInversions, hγH]
  rw [← hmem, cs.subLeftInversions_eq_image_reflectionSubgroupSystem hH u]
  refine ⟨fun ⟨x, hx, hxe⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [← (Subtype.ext hxe : x = ⟨(cs.reflectionOfPosRoot γ).val, hγH⟩)]
    obtain ⟨⟨w, i, hi⟩, hlt⟩ := csH.mem_leftInversions.mp hx
    exact csH2.mem_leftInversions.mpr
      ⟨⟨w, e.symm i, by simpa [csH2] using hi⟩, by simpa [csH2] using hlt⟩
  · obtain ⟨⟨w, i, hi⟩, hlt⟩ := csH2.mem_leftInversions.mp h
    exact ⟨_, csH.mem_leftInversions.mpr ⟨⟨w, e i, hi⟩, by simpa [csH2] using hlt⟩, rfl⟩

private lemma exists_isLongest_of_rankTwo_finite {M' : CoxeterMatrix (Fin 2)} {W' : Type*}
    [Group W'] (cs' : CoxeterSystem M' W') (hm : M' 0 1 ≠ 0) : ∃ w₀ : W', cs'.IsLongest w₀ := by
  have hne1 : M' 0 1 ≠ 1 := M'.off_diagonal 0 1 (by decide)
  obtain ⟨k, hM⟩ : ∃ k : ℕ, M' = CoxeterMatrix.I k := by
    refine ⟨M' 0 1 - 2, ?_⟩
    ext i j; rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl
    · simp [CoxeterMatrix.I]
    · change M' 0 1 = M' 0 1 - 2 + 2; omega
    · change M' 1 0 = M' 0 1 - 2 + 2; rw [M'.symmetric 1 0]; omega
    · simp [CoxeterMatrix.I]
  subst hM; exact ⟨cs'.dihedralLongest, cs'.isLongest_dihedralLongest⟩

private lemma not_leftInversions_imp_of_isLongest {B' W' : Type*} [Group W']
    {M' : CoxeterMatrix B'} (cs' : CoxeterSystem M' W') {w₀ : W'} (hw₀ : cs'.IsLongest w₀)
    {t₁ t₂ : W'} (ht₁ : cs'.IsReflection t₁) (ht₂ : cs'.IsReflection t₂) (hne : t₁ ≠ t₂) :
    (¬ ∀ u : W', t₂ ∈ cs'.leftInversions u → t₁ ∈ cs'.leftInversions u) ∧
      (t₁ ∈ cs'.leftInversions w₀ ∧ t₂ ∈ cs'.leftInversions w₀) := by
  have hmem_w₀ : ∀ t : W', cs'.IsReflection t → t ∈ cs'.leftInversions w₀ := fun t ht ↦
    cs'.mem_leftInversions.mpr ⟨ht, by
      have := hw₀.length_mul_add_length t; have := ht.odd_length.pos; omega⟩
  have hcompl : ∀ t : W', cs'.IsReflection t → ∀ u : W',
      t ∈ cs'.leftInversions (u * w₀) ↔ t ∉ cs'.leftInversions u := fun t ht u ↦ by
    have h1 := hw₀.length_mul_add_length (t * u); have h2 := hw₀.length_mul_add_length u
    have hne_l := ht.length_mul_right_ne u
    refine ⟨fun h hm ↦ ?_, fun hnot ↦ cs'.mem_leftInversions.mpr ⟨ht, ?_⟩⟩
    · have ha := (cs'.mem_leftInversions.mp h).2; have hb := (cs'.mem_leftInversions.mp hm).2
      rw [← mul_assoc] at ha; omega
    · have hge : cs'.length u ≤ cs'.length (t * u) :=
        by_contra fun hlt ↦ hnot (cs'.mem_leftInversions.mpr ⟨ht, by omega⟩)
      rw [← mul_assoc]; omega
  refine ⟨fun himp ↦ ?_, hmem_w₀ t₁ ht₁, hmem_w₀ t₂ ht₂⟩
  have hiff : ∀ u : W', t₂ ∈ cs'.leftInversions u ↔ t₁ ∈ cs'.leftInversions u := fun u ↦
    ⟨himp u, fun h1 ↦ by_contra fun h2 ↦
      (hcompl t₁ ht₁ u).mp (himp (u * w₀) ((hcompl t₂ ht₂ u).mpr h2)) h1⟩
  let α₁ := cs'.reflectionOfPosRoot.symm ⟨t₁, ht₁⟩
  let α₂ := cs'.reflectionOfPosRoot.symm ⟨t₂, ht₂⟩
  have hα₁ : (cs'.reflectionOfPosRoot α₁).val = t₁ := by simp [α₁]
  have hα₂ : (cs'.reflectionOfPosRoot α₂).val = t₂ := by simp [α₂]
  have hdom : ∀ a b : cs'.posGeometricRoots,
      (∀ u, (cs'.reflectionOfPosRoot b).val ∈ cs'.leftInversions u →
        (cs'.reflectionOfPosRoot a).val ∈ cs'.leftInversions u) → cs'.Dominates a.val b.val :=
    fun a b h ↦ (cs'.dominates_iff_forall_mem_rootInversions a.property b.property).mpr fun u hu ↦
        by
      rw [← cs'.mem_leftInversions_reflectionOfPosRoot_iff] at hu ⊢; exact h u hu
  exact hne (by
    rw [← hα₁, ← hα₂, Subtype.ext (cs'.dominates_antisymm
      (hdom α₁ α₂ (fun u ↦ by rw [hα₁, hα₂]; exact (hiff u).mp))
      (hdom α₂ α₁ (fun u ↦ by rw [hα₁, hα₂]; exact (hiff u).mpr)))])

private lemma rankTwo_canonicalGenerators_ncard {α β : B →₀ ℝ}
    (hα : α ∈ cs.posGeometricRoots) (hβ : β ∈ cs.posGeometricRoots) (hne : α ≠ β) :
    let H := Subgroup.closure
      ({(cs.reflectionOfPosRoot ⟨α, hα⟩).val, (cs.reflectionOfPosRoot ⟨β, hβ⟩).val} : Set W)
    cs.IsReflectionSubgroup H ∧ (cs.canonicalGenerators H).Finite ∧
      (cs.canonicalGenerators H).ncard = 2 := by
  intro H
  set sα := (cs.reflectionOfPosRoot ⟨α, hα⟩).val; set sβ := (cs.reflectionOfPosRoot ⟨β, hβ⟩).val
  have hsα_ne : sα ≠ sβ := fun h ↦
    hne (congrArg Subtype.val (cs.reflectionOfPosRoot.injective (Subtype.ext h)))
  have hR_refl : ∀ r ∈ ({sα, sβ} : Set W), cs.IsReflection r := by
    rintro r (rfl | rfl)
    · exact (cs.reflectionOfPosRoot ⟨α, hα⟩).property
    · exact (cs.reflectionOfPosRoot ⟨β, hβ⟩).property
  have hH : cs.IsReflectionSubgroup H :=
    cs.isReflectionSubgroup_iff_exists_subset.mpr ⟨{sα, sβ}, hR_refl, rfl⟩
  have hS_fin := cs.finite_canonicalGenerators_of_finite hR_refl (Set.toFinite _)
  have hS_le : (cs.canonicalGenerators H).ncard ≤ 2 :=
    (cs.ncard_canonicalGenerators_le_ncard hR_refl (Set.toFinite _)).trans
      ((Set.ncard_insert_le sα {sβ}).trans (by simp))
  have hsα_ne1 : sα ≠ 1 :=
      fun h ↦ cs.not_isReflection_one (h ▸ (cs.reflectionOfPosRoot ⟨α, hα⟩).property)
  have hsβ_ne1 : sβ ≠ 1 :=
      fun h ↦ cs.not_isReflection_one (h ▸ (cs.reflectionOfPosRoot ⟨β, hβ⟩).property)
  refine ⟨hH, hS_fin, by_contra fun hne2 ↦ ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : (cs.canonicalGenerators H).ncard ≤ 1)
      with h0 | h1
  · have hHbot : H = ⊥ := by
      rw [← cs.closure_canonicalGenerators_eq hH, (Set.ncard_eq_zero hS_fin).mp h0,
        Subgroup.closure_empty]
    exact hsα_ne1 (Subgroup.mem_bot.mp (hHbot ▸ Subgroup.subset_closure (by simp [sα])))
  · obtain ⟨t, ht_eq⟩ := Set.ncard_eq_one.mp h1
    have htR : cs.IsReflection t := (cs.mem_canonicalGenerators.mp (ht_eq ▸ Set.mem_singleton t)).1
    have hH_sub : ∀ x ∈ H, x = 1 ∨ x = t := fun x hx ↦ by
      rw [← cs.closure_canonicalGenerators_eq hH, ht_eq] at hx
      exact Subgroup.closure_induction (p := fun y _ ↦ y = 1 ∨ y = t)
        (fun y hy ↦ Or.inr (Set.mem_singleton_iff.mp hy)) (Or.inl rfl)
        (fun a b _ _ ha hb ↦ by
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [htR.mul_self])
        (fun a _ ha ↦ by rcases ha with rfl | rfl <;> simp [htR.inv]) hx
    exact hsα_ne (((hH_sub sα (Subgroup.subset_closure (by simp [sα]))).resolve_left hsα_ne1).trans
      ((hH_sub sβ (Subgroup.subset_closure (by simp [sβ]))).resolve_left hsβ_ne1).symm)

private lemma rankTwo_finite_case {H : Subgroup W} (hH : cs.IsReflectionSubgroup H)
    (e : Fin 2 ≃ cs.canonicalGenerators H) (γ₀ γ₁ : cs.posGeometricRoots)
    (hγ₀ : (cs.reflectionOfPosRoot γ₀).val = (e 0).val) (hγ₁ : (cs.reflectionOfPosRoot γ₁).val =
        (e 1).val)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : M.geometricForm γ₀.val γ₁.val = -c)
    (hfin : (cs.reflectionSubgroupMatrix H).reindex e.symm 0 1 ≠ 0)
    {α β : B →₀ ℝ} (hα : α ∈ cs.posGeometricRoots) (hβ : β ∈ cs.posGeometricRoots) (hne : α ≠ β)
    (hsαH : (cs.reflectionOfPosRoot ⟨α, hα⟩).val ∈ H)
    (hsβH : (cs.reflectionOfPosRoot ⟨β, hβ⟩).val ∈ H) :
    |M.geometricForm α β| < 1 ∧ ¬ cs.Dominates α β ∧ ¬ cs.Dominates β α ∧
      ¬ cs.Dominates (-α) β := by
  let csH := cs.reflectionSubgroupSystem hH; let csH2 := csH.reindex e.symm
  have hcsH2_s : ∀ b : Fin 2, (csH2.simple b).val = (e b).val := fun b ↦ by
    change (csH.simple (e.symm.symm b)).val = (e b).val
    simp [csH, cs.reflectionSubgroupSystem_simple]
  have hc_lt : c < 1 := by
    by_contra hc_ge; push Not at hc_ge
    have hpow : ∀ k : ℕ, cs.geometricRepresentation (((e 0).val * (e 1).val) ^ k) γ₀.val =
        rayVec c γ₀.val γ₁.val 0 (2 * k) := fun k ↦ by
      induction k with
      | zero => simp [rayVec, cheb]
      | succ k ih =>
        rw [pow_succ', map_mul, mul_apply_eq_comp, ih, map_mul, mul_apply_eq_comp, ← hγ₀, ← hγ₁,
          (geometricRepresentation_rayVec_succ cs hc (2 * k)).2,
          (geometricRepresentation_rayVec_succ cs hc (2 * k + 1)).1,
          show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
    set m := orderOf ((e 0).val * (e 1).val)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero fun h0 ↦ hfin
        (by simpa [CoxeterMatrix.reindex_apply, cs.reflectionSubgroupMatrix_apply, m] using h0)
    have hch_ge : ∀ n : ℕ, (n : ℝ) ≤ cheb c n := fun n ↦ by
      induction n with
      | zero => simp [cheb]
      | succ n ih => have := (cheb_step_ge_one hc_ge n).1; push_cast; linarith
    have hgt : γ₀.val < rayVec c γ₀.val γ₁.val 0 (2 * m) := by
      have h1 := hch_ge (2 * m + 1); have h2 := hch_ge (2 * m); push_cast at h1 h2
      simp only [rayVec, ↓reduceIte]
      rw [← sub_pos, show (cheb c (2 * m + 1) • γ₀.val + cheb c (2 * m) • γ₁.val) - γ₀.val =
          (cheb c (2 * m + 1) - 1) • γ₀.val + cheb c (2 * m) • γ₁.val by module]
      exact add_pos (smul_pos (by linarith) (cs.mem_posGeometricRoots.mp γ₀.property).2)
        (smul_pos (by linarith) (cs.mem_posGeometricRoots.mp γ₁.property).2)
    exact lt_irrefl _ ((by rw [← hpow m, pow_orderOf_eq_one, map_one, one_apply_eq_self] :
      rayVec c γ₀.val γ₁.val 0 (2 * m) = γ₀.val) ▸ hgt)
  set P := Submodule.span ℝ ({γ₀.val, γ₁.val} : Set (B →₀ ℝ))
  have hinv_span : ∀ u : H, ∀ x ∈ P, cs.geometricRepresentation u.val x ∈ P := fun u ↦ by
    induction u using csH2.simple_induction_left with
    | one => intro x hx; simpa using hx
    | mul_simple_left u b ih =>
      intro x hx; rw [Subgroup.coe_mul, map_mul, mul_apply_eq_comp, hcsH2_s b]
      rcases fin2_eq b with rfl | rfl
      · rw [← hγ₀, cs.geometricRepresentation_reflectionOfPosRoot_apply]
        exact P.sub_mem (ih x hx) (P.smul_mem _ (Submodule.subset_span (Set.mem_insert _ _)))
      · rw [← hγ₁, cs.geometricRepresentation_reflectionOfPosRoot_apply]
        exact P.sub_mem (ih x hx)
          (P.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have hmem_span : ∀ δ : cs.posGeometricRoots, (cs.reflectionOfPosRoot δ).val ∈ H → δ.val ∈ P := by
    intro δ hδH
    obtain ⟨u, i, hui⟩ := (cs.reflectionSubgroupSystem_isReflection_iff hH
      ⟨(cs.reflectionOfPosRoot δ).val, hδH⟩).mpr (cs.reflectionOfPosRoot δ).property
    have hact : ∀ γ : cs.posGeometricRoots, (cs.reflectionOfPosRoot γ).val = i.val → γ.val ∈ P →
        δ.val ∈ P := fun γ hγi hγsp ↦ by
      have hroot := (cs.geometricRepresentation_apply_mem_geometricRoots_iff u.val).mpr
        (cs.mem_posGeometricRoots.mp γ.property).1
      have hui_c : (cs.reflectionOfPosRoot δ).val =
          u.val * (cs.reflectionOfPosRoot γ).val * u.val⁻¹ := by
        rw [hγi]; simpa [csH, cs.reflectionSubgroupSystem_simple] using congrArg Subtype.val hui
      obtain ⟨η, hη_eq, hηP⟩ : ∃ η : cs.posGeometricRoots,
          (η.val = cs.geometricRepresentation u.val γ.val ∨
              η.val = -cs.geometricRepresentation u.val γ.val) ∧
          η.val ∈ P := by
        rcases cs.pos_or_neg_of_mem_geometricRoots hroot with hp | hn
        · exact ⟨⟨_, cs.mem_posGeometricRoots.mpr ⟨hroot, hp⟩⟩, Or.inl rfl, hinv_span u γ.val hγsp⟩
        · exact ⟨⟨_, cs.mem_posGeometricRoots.mpr
            ⟨cs.neg_mem_geometricRoots_iff.mpr hroot, neg_pos.mpr hn⟩⟩, Or.inr rfl,
            P.neg_mem (hinv_span u γ.val hγsp)⟩
      rwa [congrArg Subtype.val (cs.reflectionOfPosRoot.injective (Subtype.ext
        ((reflectionOfPosRoot_conj_apply cs hη_eq).trans hui_c.symm)))] at hηP
    rcases fin2_eq (e.symm i) with h0 | h1
    · exact hact γ₀ (hγ₀.trans (congrArg Subtype.val (by rw [← h0, e.apply_symm_apply])))
        (Submodule.subset_span (Set.mem_insert _ _))
    · exact hact γ₁ (hγ₁.trans (congrArg Subtype.val (by rw [← h1, e.apply_symm_apply])))
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have habs_lt : |M.geometricForm α β| < 1 := by
    have h00 := cs.geometricForm_self_of_mem_geometricRoots
        (cs.mem_posGeometricRoots.mp γ₀.property).1
    have h11 := cs.geometricForm_self_of_mem_geometricRoots
        (cs.mem_posGeometricRoots.mp γ₁.property).1
    have h10 : M.geometricForm γ₁.val γ₀.val = -c := (M.geometricForm_comm γ₁.val γ₀.val).trans hc
    have hαα := cs.geometricForm_self_of_mem_geometricRoots (cs.mem_posGeometricRoots.mp hα).1
    have hββ := cs.geometricForm_self_of_mem_geometricRoots (cs.mem_posGeometricRoots.mp hβ).1
    set t := M.geometricForm α β
    have hdiff_ne : α - t • β ≠ 0 := fun h0 ↦ by
      have hαt : α = t • β := sub_eq_zero.mp h0
      have ht2 : t ^ 2 = 1 := by
        have := hαα; rw [hαt, map_smul, map_smul, LinearMap.smul_apply, hββ, smul_eq_mul,
          smul_eq_mul] at this; linarith
      rcases sq_eq_one_iff.mp ht2 with ht1 | ht1
      · exact hne (by simpa [ht1] using hαt)
      · exact lt_asymm (cs.mem_posGeometricRoots.mp hα).2
          (by rw [hαt, ht1, neg_one_smul]; exact neg_lt_zero.mpr (cs.mem_posGeometricRoots.mp hβ).2)
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp
      (P.sub_mem (hmem_span ⟨α, hα⟩ hsαH) (P.smul_mem t (hmem_span ⟨β, hβ⟩ hsβH)))
    have hpos : 0 < M.geometricForm (α - t • β) (α - t • β) := by
      rw [← hab, show M.geometricForm (a • γ₀.val + b • γ₁.val) (a • γ₀.val + b • γ₁.val) =
          (a - c * b) ^ 2 + (1 - c ^ 2) * b ^ 2 by
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h00, h11, hc, h10,
          smul_eq_mul]; ring]
      by_cases hb : b = 0
      · subst hb; exact by
          have ha : a ≠ 0 := fun ha ↦ hdiff_ne (by rw [← hab, ha]; simp)
          nlinarith [sq_pos_of_ne_zero ha]
      · nlinarith [mul_pos (show 0 < 1 - c ^ 2 by nlinarith) (sq_pos_of_ne_zero hb),
          sq_nonneg (a - c * b)]
    rw [show M.geometricForm (α - t • β) (α - t • β) = 1 - t ^ 2 by
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hαα, hββ,
        M.geometricForm_comm β α, smul_eq_mul, t]; ring] at hpos
    exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  obtain ⟨w₀, hw₀⟩ := exists_isLongest_of_rankTwo_finite csH2 hfin
  have hrefl : ∀ x : cs.posGeometricRoots, (hxH : (cs.reflectionOfPosRoot x).val ∈ H) →
      csH2.IsReflection ⟨(cs.reflectionOfPosRoot x).val, hxH⟩ := fun x hxH ↦ by
    obtain ⟨w, i, hi⟩ := (cs.reflectionSubgroupSystem_isReflection_iff hH
      ⟨(cs.reflectionOfPosRoot x).val, hxH⟩).mpr (cs.reflectionOfPosRoot x).property
    exact ⟨w, e.symm i, by simpa [csH2] using hi⟩
  have hne_sub : (⟨(cs.reflectionOfPosRoot ⟨α, hα⟩).val, hsαH⟩ : H) ≠
      ⟨(cs.reflectionOfPosRoot ⟨β, hβ⟩).val, hsβH⟩ := fun h ↦
    hne (congrArg Subtype.val (cs.reflectionOfPosRoot.injective
      (Subtype.ext (congrArg (Subtype.val : H → W) h))))
  obtain ⟨hno12, hw₀α, hw₀β⟩ := not_leftInversions_imp_of_isLongest csH2 hw₀
    (hrefl ⟨α, hα⟩ hsαH) (hrefl ⟨β, hβ⟩ hsβH) hne_sub
  obtain ⟨hno21, -, -⟩ := not_leftInversions_imp_of_isLongest csH2 hw₀
    (hrefl ⟨β, hβ⟩ hsβH) (hrefl ⟨α, hα⟩ hsαH) hne_sub.symm
  have hsub := sub_rootInversions_iff_reindex_leftInversions cs hH e
  refine ⟨habs_lt, fun hdom ↦ hno12 fun u hu ↦ (hsub u ⟨α, hα⟩ hsαH).mp
      ((cs.dominates_iff_forall_mem_rootInversions hα hβ).mp hdom u.val
        ((hsub u ⟨β, hβ⟩ hsβH).mpr hu)),
    fun hdom ↦ hno21 fun u hu ↦ (hsub u ⟨β, hβ⟩ hsβH).mp
      ((cs.dominates_iff_forall_mem_rootInversions hβ hα).mp hdom u.val
        ((hsub u ⟨α, hα⟩ hsαH).mpr hu)),
    fun hdom ↦ ?_⟩
  have h1 := hdom.2.2 w₀.val⁻¹ (cs.mem_rootInversions.mp ((hsub w₀ ⟨β, hβ⟩ hsβH).mpr hw₀β)).2
  rw [map_neg, cs.neg_mem_negGeometricRoots_iff] at h1
  exact (cs.mem_posGeometricRoots_iff_not_mem_negGeometricRoots
    (cs.mem_posGeometricRoots.mp h1).1).mp h1
    (cs.mem_rootInversions.mp ((hsub w₀ ⟨α, hα⟩ hsαH).mpr hw₀α)).2

private lemma rankTwo_one_le_of_infinite {H : Subgroup W}
    (csH2 : CoxeterSystem CoxeterMatrix.infiniteDihedral H)
    (hsub_inv : ∀ u : H, ∀ γ : cs.posGeometricRoots, (hγH : (cs.reflectionOfPosRoot γ).val ∈ H) →
      (γ.val ∈ cs.rootInversions u.val ↔
        (⟨(cs.reflectionOfPosRoot γ).val, hγH⟩ : H) ∈ csH2.leftInversions u))
    (γ₀ γ₁ : cs.posGeometricRoots)
    (hγ₀ : (cs.reflectionOfPosRoot γ₀).val = (csH2.simple 0).val)
    (hγ₁ : (cs.reflectionOfPosRoot γ₁).val = (csH2.simple 1).val)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : M.geometricForm γ₀.val γ₁.val = -c) : 1 ≤ c := by
  by_contra hlt; push Not at hlt
  by_cases hcz : c = 0
  · have hpow_end : (cs.geometricRepresentation (csH2.simple 0).val *
        cs.geometricRepresentation (csH2.simple 1).val) ^ 2 = 1 :=
      CoxeterMatrix.end_mul_pow_eq_one_of_bilinForm M.geometricForm_comm
        (cs.geometricForm_self_of_mem_geometricRoots (cs.mem_posGeometricRoots.mp γ₀.property).1)
        (cs.geometricForm_self_of_mem_geometricRoots (cs.mem_posGeometricRoots.mp γ₁.property).1)
        (le_refl 2) (by rw [hc, hcz, neg_zero]; simp [Real.cos_pi_div_two])
        (fun _ ↦ by rw [← hγ₀, cs.geometricRepresentation_reflectionOfPosRoot_apply])
        (fun _ ↦ by rw [← hγ₁, cs.geometricRepresentation_reflectionOfPosRoot_apply])
    have hpow_H : (csH2.simple 0 * csH2.simple 1) ^ 2 = 1 := Subtype.ext
      (cs.geometricRepresentation_injective (by
        rw [Subgroup.coe_pow, Subgroup.coe_mul, map_pow, map_mul, hpow_end, Subgroup.coe_one,
          map_one]))
    exact (orderOf_ne_zero_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by omega, hpow_H⟩))
      csH2.orderOf_infiniteDihedral_simple_zero_mul_simple_one
  · set θ : ℝ := Real.arccos c
    have hcosθ : Real.cos θ = c := Real.cos_arccos (by linarith) (by linarith)
    have hθ_pos : 0 < θ := Real.arccos_pos.mpr hlt
    have hθ_lt : θ < Real.pi / 2 :=
      Real.arccos_lt_pi_div_two.mpr (lt_of_le_of_ne hc0 (Ne.symm hcz))
    have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith)
    set n : ℕ := Nat.floor (Real.pi / θ) + 1
    have hn_gt : Real.pi < (n : ℝ) * θ :=
      (div_lt_iff₀ hθ_pos).mp (by simpa [n] using Nat.lt_floor_add_one (Real.pi / θ))
    have hn1_lt : ((n + 1 : ℕ) : ℝ) * θ < 2 * Real.pi := by
      have hfl := Nat.floor_le (div_nonneg Real.pi_pos.le hθ_pos.le)
      have := mul_le_mul_of_nonneg_right
        (show ((n + 1 : ℕ) : ℝ) ≤ Real.pi / θ + 2 by simp only [n]; push_cast; linarith) hθ_pos.le
      have : (Real.pi / θ + 2) * θ = Real.pi + 2 * θ := by field_simp
      linarith
    have hsin_neg : ∀ x : ℝ, Real.pi < x → x < 2 * Real.pi → Real.sin x < 0 := fun x hx1 hx2 ↦ by
      rw [show Real.sin x = -Real.sin (x - Real.pi) by rw [← Real.sin_add_pi, sub_add_cancel],
        neg_lt_zero]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hray_neg : rayVec c γ₀.val γ₁.val 0 n < 0 := by
      have hcn : cheb c n < 0 := by
        rw [cheb_eq_sin_div hcosθ hsinθ.ne']
        exact div_neg_of_neg_of_pos (hsin_neg _ hn_gt (by push_cast at hn1_lt; nlinarith)) hsinθ
      have hcn1 : cheb c (n + 1) < 0 := by
        rw [cheb_eq_sin_div hcosθ hsinθ.ne']
        exact div_neg_of_neg_of_pos (hsin_neg _ (by push_cast; nlinarith) hn1_lt) hsinθ
      simp only [rayVec, ↓reduceIte]
      exact add_neg (smul_neg_of_neg_of_pos hcn1 (cs.mem_posGeometricRoots.mp γ₀.property).2)
        (smul_neg_of_neg_of_pos hcn (cs.mem_posGeometricRoots.mp γ₁.property).2)
    have hwalk : ∀ k : ℕ,
        cs.geometricRepresentation (csH2.ofSignedLength (k : ℤ)).val
          (if Even k then γ₀.val else γ₁.val) = rayVec c γ₀.val γ₁.val 0 k ∧
        cs.geometricRepresentation (csH2.ofSignedLength (-(k : ℤ))).val
          (if Even k then γ₁.val else γ₀.val) = rayVec c γ₀.val γ₁.val 1 k := fun k ↦ by
      induction k with
      | zero => simp [rayVec, cheb]
      | succ k ih =>
        have heq0 : csH2.ofSignedLength ((k + 1 : ℕ) : ℤ) =
            csH2.simple 0 * csH2.ofSignedLength (-(k : ℤ)) := by
          rw [csH2.simple_zero_mul_ofSignedLength]; congr 1; omega
        have heq1 : csH2.ofSignedLength (-((k + 1 : ℕ) : ℤ)) =
            csH2.simple 1 * csH2.ofSignedLength (k : ℤ) := by
          rw [csH2.simple_one_mul_ofSignedLength]; congr 1; omega
        by_cases hk : Even k <;>
          simp only [hk, Nat.even_add_one, not_true_eq_false, not_false_eq_true, ↓reduceIte,
            heq0, heq1, Subgroup.coe_mul, map_mul, mul_apply_eq_comp, ← hγ₀, ← hγ₁] at ih ⊢ <;>
          rw [ih.1, ih.2, (geometricRepresentation_rayVec_succ cs hc k).1,
            (geometricRepresentation_rayVec_succ cs hc k).2] <;> exact ⟨rfl, rfl⟩
    have hnot_inv : csH2.simple (if Even n then 0 else 1) ∉
        csH2.leftInversions (csH2.ofSignedLength (n : ℤ))⁻¹ := fun hmem ↦ by
      have hlt_l := (csH2.mem_leftInversions.mp hmem).2
      have hlen_inv : csH2.length (csH2.ofSignedLength (n : ℤ))⁻¹ = n := by
        rw [csH2.length_inv, csH2.length_ofSignedLength]; omega
      have hmul_inv : csH2.length (csH2.simple (if Even n then 0 else 1) *
          (csH2.ofSignedLength (n : ℤ))⁻¹) = n + 1 := by
        rw [← csH2.length_inv, mul_inv_rev, inv_inv, csH2.inv_simple]
        by_cases hn : Even n
        · have hmod : (n : ℤ) % 2 = 0 := by obtain ⟨k, hk⟩ := hn; omega
          simp only [hn, ↓reduceIte, ← csH2.ofSignedLength_one, csH2.ofSignedLength_mul, hmod,
            csH2.length_ofSignedLength]; omega
        · have hmod : (n : ℤ) % 2 ≠ 0 := fun h0 ↦ hn ⟨n / 2, by omega⟩
          simp only [hn, ↓reduceIte, ← csH2.ofSignedLength_neg_one, csH2.ofSignedLength_mul,
            hmod, csH2.length_ofSignedLength]; omega
      omega
    have hstep_pos : ∀ (b : Fin 2) (γ : cs.posGeometricRoots),
        (cs.reflectionOfPosRoot γ).val = (csH2.simple b).val →
        csH2.simple b ∉ csH2.leftInversions (csH2.ofSignedLength (n : ℤ))⁻¹ →
        0 < cs.geometricRepresentation (csH2.ofSignedLength (n : ℤ)).val γ.val := fun b γ hγ hb ↦ by
      have hroot := (cs.geometricRepresentation_apply_mem_geometricRoots_iff
        (csH2.ofSignedLength (n : ℤ)).val).mpr (cs.mem_posGeometricRoots.mp γ.property).1
      refine (cs.pos_or_neg_of_mem_geometricRoots hroot).resolve_right fun hneg ↦ hb ?_
      have hγH : (cs.reflectionOfPosRoot γ).val ∈ H := hγ ▸ (csH2.simple b).property
      have hsub := (hsub_inv (csH2.ofSignedLength (n : ℤ))⁻¹ γ hγH).mp
        (cs.mem_rootInversions.mpr ⟨γ.property, cs.mem_negGeometricRoots.mpr
          (by rw [Subgroup.coe_inv, inv_inv]; exact ⟨hroot, hneg⟩)⟩)
      rwa [show (⟨(cs.reflectionOfPosRoot γ).val, hγH⟩ : H) = csH2.simple b from
        Subtype.ext hγ] at hsub
    refine lt_asymm ?_ hray_neg
    rw [← (hwalk n).1]
    by_cases hn : Even n <;> simp only [hn, ↓reduceIte] at hnot_inv ⊢
    · exact hstep_pos 0 γ₀ hγ₀ hnot_inv
    · exact hstep_pos 1 γ₁ hγ₁ hnot_inv

private lemma infiniteDihedral_ray_parametrization {H : Subgroup W}
    (csH2 : CoxeterSystem CoxeterMatrix.infiniteDihedral H)
    (hrefl_H2 : ∀ t : H, cs.IsReflection t.val → csH2.IsReflection t)
    (γ₀ γ₁ : cs.posGeometricRoots)
    (hγ₀ : (cs.reflectionOfPosRoot γ₀).val = (csH2.simple 0).val)
    (hγ₁ : (cs.reflectionOfPosRoot γ₁).val = (csH2.simple 1).val)
    {c : ℝ} (hc_ge : 1 ≤ c) (hc : M.geometricForm γ₀.val γ₁.val = -c) :
    (∀ (b : Fin 2) (n : ℕ) (m : ℤ),
      csH2.ofSignedLength (fin2Sgn b * (2 * (n : ℤ) + 1)) ∈
          csH2.leftInversions (csH2.ofSignedLength m) ↔ (n : ℤ) + 1 ≤ fin2Sgn b * m) ∧
    (∀ δ : cs.posGeometricRoots, (hδH : (cs.reflectionOfPosRoot δ).val ∈ H) →
      ∃ b : Fin 2, ∃ n : ℕ, δ.val = rayVec c γ₀.val γ₁.val b n ∧
        (⟨(cs.reflectionOfPosRoot δ).val, hδH⟩ : H) =
          csH2.ofSignedLength (fin2Sgn b * (2 * (n : ℤ) + 1))) := by
  let r : Fin 2 → ℕ → H := fun b n ↦ csH2.ofSignedLength (fin2Sgn b * (2 * (n : ℤ) + 1))
  have hconj0 : ∀ n : ℕ, csH2.simple 0 * r 1 n * csH2.simple 0 = r 0 (n + 1) := fun n ↦ by
    have h1 : csH2.simple 0 * r 1 n = csH2.ofSignedLength (2 * (n : ℤ) + 2) := by
      simp only [r, fin2Sgn, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        csH2.simple_zero_mul_ofSignedLength]; congr 1; omega
    rw [h1, ← csH2.ofSignedLength_one, csH2.ofSignedLength_mul]
    simp only [r, fin2Sgn, ↓reduceIte, show (2 * (n : ℤ) + 2) % 2 = 0 by omega]; congr 1; omega
  have hconj1 : ∀ n : ℕ, csH2.simple 1 * r 0 n * csH2.simple 1 = r 1 (n + 1) := fun n ↦ by
    have h1 : csH2.simple 1 * r 0 n = csH2.ofSignedLength (-(2 * (n : ℤ) + 2)) := by
      simp only [r, fin2Sgn, ↓reduceIte, csH2.simple_one_mul_ofSignedLength]; congr 1; omega
    rw [h1, ← csH2.ofSignedLength_neg_one, csH2.ofSignedLength_mul]
    simp only [r, fin2Sgn, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      show (-(2 * (n : ℤ) + 2)) % 2 = 0 by omega]; congr 1; omega
  have hr_refl : ∀ b : Fin 2, ∀ n : ℕ, csH2.IsReflection (r b n) := fun b n ↦ by
    induction n generalizing b with
    | zero => rcases fin2_eq b with rfl | rfl <;> simp [r, fin2Sgn, csH2.isReflection_simple]
    | succ n ih =>
      rcases fin2_eq b with rfl | rfl
      · obtain ⟨w, i, hi⟩ := ih 1
        exact ⟨csH2.simple 0 * w, i, by rw [← hconj0 n, hi, mul_inv_rev, csH2.inv_simple]; group⟩
      · obtain ⟨w, i, hi⟩ := ih 0
        exact ⟨csH2.simple 1 * w, i, by rw [← hconj1 n, hi, mul_inv_rev, csH2.inv_simple]; group⟩
  have hlinv : ∀ (b : Fin 2) (n : ℕ) (m : ℤ),
      r b n ∈ csH2.leftInversions (csH2.ofSignedLength m) ↔ (n : ℤ) + 1 ≤ fin2Sgn b * m := by
    intro b n m
    have hodd : (fin2Sgn b * (2 * (n : ℤ) + 1)) % 2 ≠ 0 := by
      rcases fin2_eq b with rfl | rfl <;> simp [fin2Sgn]
    have hlen : csH2.length (r b n * csH2.ofSignedLength m) =
        (fin2Sgn b * (2 * (n : ℤ) + 1) - m).natAbs := by
      simp only [r, csH2.ofSignedLength_mul, hodd, ↓reduceIte, csH2.length_ofSignedLength]
    refine ⟨fun h ↦ ?_, fun h ↦ csH2.mem_leftInversions.mpr ⟨hr_refl b n, ?_⟩⟩
    · have := (csH2.mem_leftInversions.mp h).2; rw [hlen, csH2.length_ofSignedLength] at this
      rcases fin2_eq b with rfl | rfl <;> simp [fin2Sgn] at this ⊢ <;> omega
    · rw [hlen, csH2.length_ofSignedLength]
      rcases fin2_eq b with rfl | rfl <;> simp [fin2Sgn] at h ⊢ <;> omega
  have hray : ∀ n : ℕ, ∀ b : Fin 2, ∃ hp : rayVec c γ₀.val γ₁.val b n ∈ cs.posGeometricRoots,
      (cs.reflectionOfPosRoot ⟨rayVec c γ₀.val γ₁.val b n, hp⟩).val = (r b n).val := by
    intro n; induction n with
    | zero =>
      intro b; rcases fin2_eq b with rfl | rfl
      · have h0 : rayVec c γ₀.val γ₁.val 0 0 = γ₀.val := by simp [rayVec, cheb]
        have hp0 : rayVec c γ₀.val γ₁.val 0 0 ∈ cs.posGeometricRoots := by
            rw [h0]; exact γ₀.property
        exact ⟨hp0, by
          rw [show (⟨_, hp0⟩ : cs.posGeometricRoots) = γ₀ from Subtype.ext h0, hγ₀]
          simp [r, fin2Sgn]⟩
      · have h1 : rayVec c γ₀.val γ₁.val 1 0 = γ₁.val := by simp [rayVec, cheb]
        have hp1 : rayVec c γ₀.val γ₁.val 1 0 ∈ cs.posGeometricRoots := by
            rw [h1]; exact γ₁.property
        exact ⟨hp1, by
          rw [show (⟨_, hp1⟩ : cs.posGeometricRoots) = γ₁ from Subtype.ext h1, hγ₁]
          simp [r, fin2Sgn]⟩
    | succ n ih =>
      intro b; have h1 := (cheb_step_ge_one hc_ge (n + 1)).1
      have h2 := (cheb_step_ge_one hc_ge (n + 1)).2
      rcases fin2_eq b with rfl | rfl
      · obtain ⟨hp1, hr1⟩ := ih 1; have hstep := (geometricRepresentation_rayVec_succ cs hc n).1
        have hp : rayVec c γ₀.val γ₁.val 0 (n + 1) ∈ cs.posGeometricRoots :=
          cs.mem_posGeometricRoots.mpr
            ⟨hstep ▸ (cs.geometricRepresentation_apply_mem_geometricRoots_iff _).mpr
              (cs.mem_posGeometricRoots.mp hp1).1, by
              simp only [rayVec, ↓reduceIte]
              exact add_pos_of_pos_of_nonneg (smul_pos (by linarith)
                (cs.mem_posGeometricRoots.mp γ₀.property).2)
                (smul_nonneg h2 (cs.mem_posGeometricRoots.mp γ₁.property).2.le)⟩
        exact ⟨hp, by
          rw [reflectionOfPosRoot_conj_apply cs (γ := ⟨_, hp1⟩) (Or.inl hstep.symm), hr1,
            (cs.reflectionOfPosRoot γ₀).property.inv, hγ₀]; exact congrArg Subtype.val (hconj0 n)⟩
      · obtain ⟨hp0, hr0⟩ := ih 0; have hstep := (geometricRepresentation_rayVec_succ cs hc n).2
        have hp : rayVec c γ₀.val γ₁.val 1 (n + 1) ∈ cs.posGeometricRoots :=
          cs.mem_posGeometricRoots.mpr
            ⟨hstep ▸ (cs.geometricRepresentation_apply_mem_geometricRoots_iff _).mpr
              (cs.mem_posGeometricRoots.mp hp0).1, by
              simp only [rayVec, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
              exact add_pos_of_nonneg_of_pos
                (smul_nonneg h2 (cs.mem_posGeometricRoots.mp γ₀.property).2.le)
                (smul_pos (by linarith) (cs.mem_posGeometricRoots.mp γ₁.property).2)⟩
        exact ⟨hp, by
          rw [reflectionOfPosRoot_conj_apply cs (γ := ⟨_, hp0⟩) (Or.inl hstep.symm), hr0,
            (cs.reflectionOfPosRoot γ₁).property.inv, hγ₁]; exact congrArg Subtype.val (hconj1 n)⟩
  refine ⟨hlinv, fun δ hδH ↦ ?_⟩
  obtain ⟨m, hm⟩ := csH2.ofSignedLength_bijective.2 ⟨(cs.reflectionOfPosRoot δ).val, hδH⟩
  obtain ⟨n, hn⟩ := (hrefl_H2 ⟨(cs.reflectionOfPosRoot δ).val, hδH⟩
    (cs.reflectionOfPosRoot δ).property).odd_length
  rw [← hm, csH2.length_ofSignedLength] at hn
  have ⟨b, hbn⟩ : ∃ b : Fin 2, r b n = ⟨(cs.reflectionOfPosRoot δ).val, hδH⟩ := by
    rcases le_or_gt 0 m with _ | _
    · exact ⟨0, by rw [← hm]; simp only [r, fin2Sgn, ↓reduceIte]; congr 1; omega⟩
    · exact ⟨1, by
        rw [← hm]; simp only [r, fin2Sgn, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
        congr 1; omega⟩
  obtain ⟨hp, hr_eq⟩ := hray n b
  exact ⟨b, n, congrArg Subtype.val (cs.reflectionOfPosRoot.injective
    (Subtype.ext ((congrArg Subtype.val hbn.symm).trans hr_eq.symm))), hbn.symm⟩

private lemma rankTwo_infinite_case_aux {H : Subgroup W} (hH : cs.IsReflectionSubgroup H)
    {M2 : CoxeterMatrix (Fin 2)} (csH2 : CoxeterSystem M2 H)
    (hM2 : M2 = CoxeterMatrix.infiniteDihedral)
    (hsub_inv : ∀ u : H, ∀ γ : cs.posGeometricRoots, (hγH : (cs.reflectionOfPosRoot γ).val ∈ H) →
      (γ.val ∈ cs.rootInversions u.val ↔
        (⟨(cs.reflectionOfPosRoot γ).val, hγH⟩ : H) ∈ csH2.leftInversions u))
    (hbruhat : ∀ x y : H, csH2.BruhatLT x y → (cs.reflectionSubgroupSystem hH).BruhatLT x y)
    (hrefl_H2 : ∀ t : H, cs.IsReflection t.val → csH2.IsReflection t)
    (γ₀ γ₁ : cs.posGeometricRoots)
    (hγ₀ : (cs.reflectionOfPosRoot γ₀).val = (csH2.simple 0).val)
    (hγ₁ : (cs.reflectionOfPosRoot γ₁).val = (csH2.simple 1).val)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : M.geometricForm γ₀.val γ₁.val = -c)
    {α β : B →₀ ℝ} (hα : α ∈ cs.posGeometricRoots) (hβ : β ∈ cs.posGeometricRoots) (hne : α ≠ β)
    (hsαH : (cs.reflectionOfPosRoot ⟨α, hα⟩).val ∈ H)
    (hsβH : (cs.reflectionOfPosRoot ⟨β, hβ⟩).val ∈ H) :
    (M.geometricForm α β ≤ -1 ∧ ¬ cs.Dominates α β ∧ ¬ cs.Dominates β α ∧
        cs.Dominates (-α) β) ∨
    (1 ≤ M.geometricForm α β ∧ ¬ cs.Dominates (-α) β ∧
      ((cs.Dominates α β ∧ ¬ cs.Dominates β α ∧ cs.rootDepth α < cs.rootDepth β) ∨
       (cs.Dominates β α ∧ ¬ cs.Dominates α β ∧ cs.rootDepth β < cs.rootDepth α))) := by
  subst hM2
  have hc_ge := rankTwo_one_le_of_infinite cs csH2 hsub_inv γ₀ γ₁ hγ₀ hγ₁ hc0 hc
  obtain ⟨hlinv, hmem_ray⟩ :=
    infiniteDihedral_ray_parametrization cs csH2 hrefl_H2 γ₀ γ₁ hγ₀ hγ₁ hc_ge hc
  obtain ⟨bα, nα, hα_eq, hsα_eq⟩ := hmem_ray ⟨α, hα⟩ hsαH
  obtain ⟨bβ, nβ, hβ_eq, hsβ_eq⟩ := hmem_ray ⟨β, hβ⟩ hsβH
  dsimp only at hα_eq hβ_eq
  have hW_H : ∀ w : W, ∃ m : ℤ, ∀ x : cs.posGeometricRoots,
      (hxH : (cs.reflectionOfPosRoot x).val ∈ H) → (x.val ∈ cs.rootInversions w ↔
        (⟨(cs.reflectionOfPosRoot x).val, hxH⟩ : H) ∈
          csH2.leftInversions (csH2.ofSignedLength m)) := by
    intro w; obtain ⟨⟨u, v⟩, huv, -⟩ := cs.existsUnique_mul_mem_minRightCosetReps hH w
    obtain ⟨m, rfl⟩ := csH2.ofSignedLength_bijective.2 u
    have hu : cs.rootInversions w ∩ cs.posSubRoots H =
        cs.rootInversions (csH2.ofSignedLength m).val ∩ cs.posSubRoots H := by
      rw [← huv, cs.rootInversions_mul_inter_posSubRoots
          (csH2.ofSignedLength m).property v.property]
    refine ⟨m, fun x hxH ↦ ?_⟩
    rw [← hsub_inv _ x hxH]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hm : x.val ∈ cs.rootInversions w ∩ cs.posSubRoots H := ⟨hx, ⟨x.property, hxH⟩⟩
      rw [hu] at hm; exact hm.1
    · have hm : x.val ∈ cs.rootInversions (csH2.ofSignedLength m).val ∩ cs.posSubRoots H :=
        ⟨hx, ⟨x.property, hxH⟩⟩
      rw [← hu] at hm; exact hm.1
  have hdom_imp : ∀ {x y : B →₀ ℝ} (hx : x ∈ cs.posGeometricRoots) (hy : y ∈ cs.posGeometricRoots)
      (hxH : (cs.reflectionOfPosRoot ⟨x, hx⟩).val ∈ H) (hyH :
          (cs.reflectionOfPosRoot ⟨y, hy⟩).val ∈ H),
      (∀ m : ℤ, (⟨(cs.reflectionOfPosRoot ⟨y, hy⟩).val, hyH⟩ : H) ∈
          csH2.leftInversions (csH2.ofSignedLength m) →
        (⟨(cs.reflectionOfPosRoot ⟨x, hx⟩).val, hxH⟩ : H) ∈
          csH2.leftInversions (csH2.ofSignedLength m)) → cs.Dominates x y :=
    fun hx hy hxH hyH himp ↦ (cs.dominates_iff_forall_mem_rootInversions hx hy).mpr fun w hw ↦ by
      obtain ⟨m, hm⟩ := hW_H w
      exact (hm ⟨_, hx⟩ hxH).mpr (himp m ((hm ⟨_, hy⟩ hyH).mp hw))
  have hnot_dom : ∀ {x y : B →₀ ℝ} (hx : x ∈ cs.posGeometricRoots) (hy : y ∈ cs.posGeometricRoots)
      (hxH : (cs.reflectionOfPosRoot ⟨x, hx⟩).val ∈ H) (hyH :
          (cs.reflectionOfPosRoot ⟨y, hy⟩).val ∈ H)
      (m : ℤ), (⟨(cs.reflectionOfPosRoot ⟨y, hy⟩).val, hyH⟩ : H) ∈
        csH2.leftInversions (csH2.ofSignedLength m) →
      (⟨(cs.reflectionOfPosRoot ⟨x, hx⟩).val, hxH⟩ : H) ∉
        csH2.leftInversions (csH2.ofSignedLength m) → ¬ cs.Dominates x y :=
    fun hx hy hxH hyH m huy hux hdom ↦ hux ((hsub_inv _ ⟨_, hx⟩ hxH).mp
      ((cs.dominates_iff_forall_mem_rootInversions hx hy).mp hdom _
        ((hsub_inv _ ⟨_, hy⟩ hyH).mpr huy)))
  by_cases hbe : bα = bβ
  · subst hbe
    have hform_ge : 1 ≤ M.geometricForm α β := by
      rw [hα_eq, hβ_eq]; exact (geometricForm_rayVec_ge_one cs hc hc_ge nα nβ bα bα).1 rfl
    have hne_n : nα ≠ nβ := fun hn ↦ hne (by rw [hα_eq, hβ_eq, hn])
    have hdepth : ∀ (x y : cs.posGeometricRoots) (hxH : (cs.reflectionOfPosRoot x).val ∈ H)
        (hyH : (cs.reflectionOfPosRoot y).val ∈ H) (nx ny : ℕ), nx < ny →
        (⟨(cs.reflectionOfPosRoot x).val, hxH⟩ : H) =
          csH2.ofSignedLength (fin2Sgn bα * (2 * (nx : ℤ) + 1)) →
        (⟨(cs.reflectionOfPosRoot y).val, hyH⟩ : H) =
          csH2.ofSignedLength (fin2Sgn bα * (2 * (ny : ℤ) + 1)) →
        cs.rootDepth x.val < cs.rootDepth y.val := fun x y hxH hyH nx ny hlt hx hy ↦ by
      have hlt2 : csH2.BruhatLT ⟨(cs.reflectionOfPosRoot x).val, hxH⟩
          ⟨(cs.reflectionOfPosRoot y).val, hyH⟩ := by
        rw [hx, hy, csH2.infiniteDihedral_bruhatLT_iff]
        rcases fin2_eq bα with rfl | rfl <;>
          simp [fin2Sgn, csH2.length_ofSignedLength] <;> omega
      have hbr := cs.bruhatLT_mul_of_reflectionSubgroupSystem hH
        (cs.one_mem_minRightCosetReps H) (hbruhat _ _ hlt2)
      simp only [mul_one] at hbr
      have hlenW := hbr.length_lt
      rw [cs.length_reflectionOfPosRoot_eq_two_mul_rootDepth_add_one x,
        cs.length_reflectionOfPosRoot_eq_two_mul_rootDepth_add_one y] at hlenW; omega
    have hnot_neg : ¬ cs.Dominates (-α) β := fun hdom ↦ by
      set m : ℤ := fin2Sgn bα * ((max nα nβ : ℤ) + 1)
      have hm : fin2Sgn bα * m = (max nα nβ : ℤ) + 1 := by
        simp only [m, ← mul_assoc, fin2Sgn_mul_self, one_mul]
      have h1 := hdom.2.2 (csH2.ofSignedLength m).val⁻¹
        (cs.mem_rootInversions.mp ((hsub_inv _ ⟨β, hβ⟩ hsβH).mpr
          (hsβ_eq ▸ (hlinv bα nβ m).mpr (by rw [hm]; omega)))).2
      rw [map_neg, cs.neg_mem_negGeometricRoots_iff] at h1
      exact (cs.mem_posGeometricRoots_iff_not_mem_negGeometricRoots
        (cs.mem_posGeometricRoots.mp h1).1).mp h1
        (cs.mem_rootInversions.mp ((hsub_inv _ ⟨α, hα⟩ hsαH).mpr
          (hsα_eq ▸ (hlinv bα nα m).mpr (by rw [hm]; omega)))).2
    refine Or.inr ⟨hform_ge, hnot_neg, ?_⟩
    rcases lt_or_gt_of_ne hne_n with hlt | hgt
    · exact Or.inl ⟨hdom_imp hα hβ hsαH hsβH
          (fun m hm ↦ by rw [hsβ_eq, hlinv] at hm; rw [hsα_eq, hlinv]; omega),
        hnot_dom hβ hα hsβH hsαH (fin2Sgn bα * ((nα : ℤ) + 1))
          (by rw [hsα_eq, hlinv, ← mul_assoc, fin2Sgn_mul_self, one_mul])
          (by rw [hsβ_eq, hlinv, ← mul_assoc, fin2Sgn_mul_self, one_mul]; omega),
        hdepth ⟨α, hα⟩ ⟨β, hβ⟩ hsαH hsβH nα nβ hlt hsα_eq hsβ_eq⟩
    · exact Or.inr ⟨hdom_imp hβ hα hsβH hsαH
          (fun m hm ↦ by rw [hsα_eq, hlinv] at hm; rw [hsβ_eq, hlinv]; omega),
        hnot_dom hα hβ hsαH hsβH (fin2Sgn bα * ((nβ : ℤ) + 1))
          (by rw [hsβ_eq, hlinv, ← mul_assoc, fin2Sgn_mul_self, one_mul])
          (by rw [hsα_eq, hlinv, ← mul_assoc, fin2Sgn_mul_self, one_mul]; omega),
        hdepth ⟨β, hβ⟩ ⟨α, hα⟩ hsβH hsαH nβ nα hgt hsβ_eq hsα_eq⟩
  · refine Or.inl ⟨by
        rw [hα_eq, hβ_eq]; exact (geometricForm_rayVec_ge_one cs hc hc_ge nα nβ bα bβ).2 hbe,
      hnot_dom hα hβ hsαH hsβH (fin2Sgn bβ * ((nβ : ℤ) + 1))
        (by rw [hsβ_eq, hlinv, ← mul_assoc, fin2Sgn_mul_self, one_mul])
        (by rw [hsα_eq, hlinv, ← mul_assoc, fin2Sgn_mul_ne hbe]; omega),
      hnot_dom hβ hα hsβH hsαH (fin2Sgn bα * ((nα : ℤ) + 1))
        (by rw [hsα_eq, hlinv, ← mul_assoc, fin2Sgn_mul_self, one_mul])
        (by rw [hsβ_eq, hlinv, ← mul_assoc, fin2Sgn_mul_ne (Ne.symm hbe)]; omega),
      ⟨cs.neg_mem_geometricRoots_iff.mpr (cs.mem_posGeometricRoots.mp hα).1,
        (cs.mem_posGeometricRoots.mp hβ).1, fun w hw ↦ ?_⟩⟩
    rw [map_neg, cs.neg_mem_negGeometricRoots_iff,
      cs.mem_posGeometricRoots_iff_not_mem_negGeometricRoots
        ((cs.geometricRepresentation_apply_mem_geometricRoots_iff w).mpr
          (cs.mem_posGeometricRoots.mp hα).1)]
    intro hαw_neg; obtain ⟨m, hm⟩ := hW_H w⁻¹
    have h1 := (hlinv bα nα m).mp (hsα_eq ▸ (hm ⟨α, hα⟩ hsαH).mp
      (cs.mem_rootInversions.mpr ⟨hα, by simpa using hαw_neg⟩))
    have h2 := (hlinv bβ nβ m).mp (hsβ_eq ▸ (hm ⟨β, hβ⟩ hsβH).mp
      (cs.mem_rootInversions.mpr ⟨hβ, by simpa using hw⟩))
    have hsum : fin2Sgn bα + fin2Sgn bβ = 0 := by
      rcases fin2_eq bα with rfl | rfl <;> rcases fin2_eq bβ with rfl | rfl <;>
        first | exact absurd rfl hbe | decide
    have : (fin2Sgn bα + fin2Sgn bβ) * m = 0 := by rw [hsum, zero_mul]
    linarith

private lemma rankTwo_dominates_trichotomy {α β : B →₀ ℝ}
    (hα : α ∈ cs.posGeometricRoots) (hβ : β ∈ cs.posGeometricRoots) (hne : α ≠ β) :
    (|M.geometricForm α β| < 1 ∧ ¬ cs.Dominates α β ∧ ¬ cs.Dominates β α ∧
        ¬ cs.Dominates (-α) β) ∨
    (M.geometricForm α β ≤ -1 ∧ ¬ cs.Dominates α β ∧ ¬ cs.Dominates β α ∧
        cs.Dominates (-α) β) ∨
    (1 ≤ M.geometricForm α β ∧ ¬ cs.Dominates (-α) β ∧
      ((cs.Dominates α β ∧ ¬ cs.Dominates β α ∧ cs.rootDepth α < cs.rootDepth β) ∨
       (cs.Dominates β α ∧ ¬ cs.Dominates α β ∧ cs.rootDepth β < cs.rootDepth α))) := by
  classical
  set H : Subgroup W := Subgroup.closure
    ({(cs.reflectionOfPosRoot ⟨α, hα⟩).val, (cs.reflectionOfPosRoot ⟨β, hβ⟩).val} : Set W)
  obtain ⟨hH, hS_fin, hS_eq⟩ := rankTwo_canonicalGenerators_ncard cs hα hβ hne
  have _ : Fintype (cs.canonicalGenerators H) := hS_fin.fintype
  have hcard : Fintype.card (cs.canonicalGenerators H) = 2 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact hS_eq
  let e : Fin 2 ≃ cs.canonicalGenerators H := (Fintype.equivFinOfCardEq hcard).symm
  let γ₀ : cs.posGeometricRoots :=
    cs.reflectionOfPosRoot.symm ⟨(e 0).val, (cs.mem_canonicalGenerators.mp (e 0).property).1⟩
  let γ₁ : cs.posGeometricRoots :=
    cs.reflectionOfPosRoot.symm ⟨(e 1).val, (cs.mem_canonicalGenerators.mp (e 1).property).1⟩
  have hγ₀ : (cs.reflectionOfPosRoot γ₀).val = (e 0).val := by simp [γ₀]
  have hγ₁ : (cs.reflectionOfPosRoot γ₁).val = (e 1).val := by simp [γ₁]
  have hγ_ne : γ₀.val ≠ γ₁.val := fun h ↦ absurd
    (e.injective (Subtype.ext (by rw [← hγ₀, ← hγ₁, show γ₀ = γ₁ from Subtype.ext h])) :
      (0 : Fin 2) = 1) (by decide)
  set c : ℝ := -M.geometricForm γ₀.val γ₁.val
  have hc0 : 0 ≤ c := by
    have := cs.geometricForm_le_zero_of_mem_canonicalSimpleRoots
      (by rw [cs.mem_canonicalSimpleRoots_iff, hγ₀]; exact (e 0).property)
      (by rw [cs.mem_canonicalSimpleRoots_iff, hγ₁]; exact (e 1).property) hγ_ne
    linarith
  have hc : M.geometricForm γ₀.val γ₁.val = -c := by simp [c]
  have hsαH : (cs.reflectionOfPosRoot ⟨α, hα⟩).val ∈ H := Subgroup.subset_closure (by simp)
  have hsβH : (cs.reflectionOfPosRoot ⟨β, hβ⟩).val ∈ H := Subgroup.subset_closure (by simp)
  by_cases hfin : (cs.reflectionSubgroupMatrix H).reindex e.symm 0 1 = 0
  · let csH := cs.reflectionSubgroupSystem hH; let csH2 := csH.reindex e.symm
    have hM2 : (cs.reflectionSubgroupMatrix H).reindex e.symm = CoxeterMatrix.infiniteDihedral := by
      ext i j; rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl
      · simp
      · simpa [CoxeterMatrix.infiniteDihedral_apply] using hfin
      · rw [CoxeterMatrix.symmetric _ 1 0]
        simpa [CoxeterMatrix.infiniteDihedral_apply] using hfin
      · simp
    have hcsH2_s : ∀ b : Fin 2, (csH2.simple b).val = (e b).val := fun b ↦ by
      change (csH.simple (e.symm.symm b)).val = (e b).val
      simp [csH, cs.reflectionSubgroupSystem_simple]
    have hbruhat : ∀ x y : H, csH2.BruhatLT x y → csH.BruhatLT x y := fun x y hlt ↦ by
      have ⟨hle, hne'⟩ := csH2.bruhatLT_iff.mp hlt
      refine csH.bruhatLT_iff.mpr ⟨?_, hne'⟩
      have hrt := csH2.bruhatLE_iff_reflTransGen.mp hle; clear hle hlt hne'
      induction hrt with
      | refl => exact csH.bruhatLE_refl _
      | @tail _ _ _ hstep ih =>
        obtain ⟨_, ⟨w, i, rfl⟩, rfl, hlen⟩ := csH2.bruhatStep_iff.mp hstep
        exact ih.tail (csH.bruhatStep_iff.mpr ⟨_, ⟨w, e i, rfl⟩, rfl, by simpa [csH2] using hlen⟩)
    have hrefl_H2 : ∀ t : H, cs.IsReflection t.val → csH2.IsReflection t := fun t ht ↦ by
      obtain ⟨w, i, hi⟩ := (cs.reflectionSubgroupSystem_isReflection_iff hH t).mpr ht
      exact ⟨w, e.symm i, by simpa [csH2] using hi⟩
    exact Or.inr (rankTwo_infinite_case_aux cs hH csH2 hM2
      (sub_rootInversions_iff_reindex_leftInversions cs hH e) hbruhat hrefl_H2 γ₀ γ₁
      (hγ₀.trans (hcsH2_s 0).symm) (hγ₁.trans (hcsH2_s 1).symm) hc0 hc hα hβ hne hsαH hsβH)
  · exact Or.inl (rankTwo_finite_case cs hH e γ₀ γ₁ hγ₀ hγ₁ hc0 hc hfin hα hβ hne hsαH hsβH)

/-- Fu's characterization of dominance on positive roots (`prop:DomFu` (ii)). -/
theorem dominates_iff_rootDepth_le_and_one_le_geometricForm {α β : B →₀ ℝ}
    (hα : α ∈ cs.posGeometricRoots) (hβ : β ∈ cs.posGeometricRoots) :
    cs.Dominates α β ↔ cs.rootDepth α ≤ cs.rootDepth β ∧ 1 ≤ M.geometricForm α β := by
  by_cases heq : α = β
  · subst heq; have hαg := (cs.mem_posGeometricRoots.mp hα).1
    exact ⟨fun _ ↦ ⟨le_refl _, by rw [cs.geometricForm_self_of_mem_geometricRoots hαg]⟩,
      fun _ ↦ cs.dominates_refl hαg⟩
  · rcases rankTwo_dominates_trichotomy cs hα hβ heq with
        ⟨habs, hnd, -, -⟩ | ⟨hle, hnd, -, -⟩ | ⟨hge, -, ⟨hd, -, hlt⟩ | ⟨-, hnd, hgt⟩⟩
    · exact ⟨fun h ↦ absurd h hnd, fun ⟨_, h1⟩ ↦ absurd h1 (not_le.mpr (abs_lt.mp habs).2)⟩
    · exact ⟨fun h ↦ absurd h hnd, fun ⟨_, h1⟩ ↦ by linarith⟩
    · exact ⟨fun _ ↦ ⟨hlt.le, hge⟩, fun _ ↦ hd⟩
    · exact ⟨fun h ↦ absurd h hnd, fun ⟨hle, _⟩ ↦ absurd hle (not_le.mpr hgt)⟩

/-- Fu's characterization of dominance from a negative root to a positive root
(`prop:DomFu` (iii)). -/
theorem dominates_iff_one_le_geometricForm_of_neg_pos {α β : B →₀ ℝ}
    (hα : α ∈ cs.negGeometricRoots) (hβ : β ∈ cs.posGeometricRoots) :
    cs.Dominates α β ↔ 1 ≤ M.geometricForm α β := by
  have hα' := cs.neg_mem_posGeometricRoots_iff.mpr hα; have hneg_eq : -(-α) = α := neg_neg α
  by_cases heq : -α = β
  · have hα_eq : α = -β := by rw [← hneg_eq, heq]
    subst hα_eq; have hβg := (cs.mem_posGeometricRoots.mp hβ).1
    have hform : M.geometricForm (-β) β = -1 := by
      rw [map_neg, LinearMap.neg_apply, cs.geometricForm_self_of_mem_geometricRoots hβg]
    refine ⟨fun hdom ↦ ?_, fun h1 ↦ by linarith⟩
    exfalso; set sβ := (cs.reflectionOfPosRoot ⟨β, hβ⟩).val
    have hsβ_β : cs.geometricRepresentation sβ β = -β := by
      rw [cs.geometricRepresentation_reflectionOfPosRoot_apply,
        cs.geometricForm_self_of_mem_geometricRoots hβg]; module
    have h1 := hdom.2.2 sβ (by rw [hsβ_β, cs.neg_mem_negGeometricRoots_iff]; exact hβ)
    rw [map_neg, hsβ_β, neg_neg] at h1
    exact (cs.mem_posGeometricRoots_iff_not_mem_negGeometricRoots hβg).mp hβ h1
  · have hform_neg : M.geometricForm α β = -M.geometricForm (-α) β := by
      rw [← hneg_eq, map_neg, LinearMap.neg_apply, neg_neg]
    rcases rankTwo_dominates_trichotomy cs hα' hβ heq with
        ⟨habs, -, -, hnd⟩ | ⟨hle, -, -, hd⟩ | ⟨hge, hnd, -⟩
    · rw [hneg_eq] at hnd; exact ⟨fun h ↦ absurd h hnd, fun h1 ↦ by linarith [(abs_lt.mp habs).1]⟩
    · rw [hneg_eq] at hd; exact ⟨fun _ ↦ by linarith, fun _ ↦ hd⟩
    · rw [hneg_eq] at hnd; exact ⟨fun h ↦ absurd h hnd, fun h1 ↦ by linarith⟩

/-- Fu's comparability characterization (`prop:DomFu` (v)): two geometric roots `α, β` are
comparable in the dominance order if and only if `1 ≤ M.geometricForm α β`. -/
theorem dominates_or_dominates_iff_one_le_geometricForm {α β : B →₀ ℝ}
    (hα : α ∈ cs.geometricRoots) (hβ : β ∈ cs.geometricRoots) :
    (cs.Dominates α β ∨ cs.Dominates β α) ↔ 1 ≤ M.geometricForm α β := by
  have hdisj : ∀ γ ∈ cs.geometricRoots, γ ∈ cs.posGeometricRoots ∨ γ ∈ cs.negGeometricRoots :=
    fun γ hγ ↦ (cs.pos_or_neg_of_mem_geometricRoots hγ).imp
      (fun h ↦ cs.mem_posGeometricRoots.mpr ⟨hγ, h⟩)
      (fun h ↦ cs.mem_negGeometricRoots.mpr ⟨hγ, h⟩)
  rcases hdisj α hα with hαp | hαn <;> rcases hdisj β hβ with hβp | hβn
  · rw [cs.dominates_iff_rootDepth_le_and_one_le_geometricForm hαp hβp,
      cs.dominates_iff_rootDepth_le_and_one_le_geometricForm hβp hαp, M.geometricForm_comm β α]
    exact ⟨fun h ↦ h.elim And.right And.right, fun h1 ↦
      (le_total (cs.rootDepth α) (cs.rootDepth β)).imp (fun h ↦ ⟨h, h1⟩) (fun h ↦ ⟨h, h1⟩)⟩
  · have hno : ¬ cs.Dominates α β := fun h ↦
      (cs.mem_posGeometricRoots_iff_not_mem_negGeometricRoots hβ).mp (cs.pos_of_dominates h hαp) hβn
    rw [or_iff_right hno, cs.dominates_iff_one_le_geometricForm_of_neg_pos hβn hαp,
      M.geometricForm_comm]
  · have hno : ¬ cs.Dominates β α := fun h ↦
      (cs.mem_posGeometricRoots_iff_not_mem_negGeometricRoots hα).mp (cs.pos_of_dominates h hβp) hαn
    rw [or_iff_left hno, cs.dominates_iff_one_le_geometricForm_of_neg_pos hαn hβp]
  · rw [← cs.dominates_neg_iff α β, ← cs.dominates_neg_iff β α,
      cs.dominates_iff_rootDepth_le_and_one_le_geometricForm
        (cs.neg_mem_posGeometricRoots_iff.mpr hβn) (cs.neg_mem_posGeometricRoots_iff.mpr hαn),
      cs.dominates_iff_rootDepth_le_and_one_le_geometricForm
        (cs.neg_mem_posGeometricRoots_iff.mpr hαn) (cs.neg_mem_posGeometricRoots_iff.mpr hβn)]
    simp only [map_neg, LinearMap.neg_apply, neg_neg, M.geometricForm_comm β α]
    exact ⟨fun h ↦ h.elim And.right And.right, fun h1 ↦
      (le_total (cs.rootDepth (-β)) (cs.rootDepth (-α))).imp (fun h ↦ ⟨h, h1⟩) (fun h ↦ ⟨h, h1⟩)⟩

end RankTwoAnalysis

/-! ### Part 3: Dominance-depth (`eq:DomDepth`) -/

section DominanceDepth

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma self_mem_rootInversions_reflectionOfPosRoot (β : cs.posGeometricRoots) :
    β.val ∈ cs.rootInversions (cs.reflectionOfPosRoot β).val := by
  refine cs.mem_rootInversions.mpr ⟨β.property, ?_⟩
  rw [(cs.reflectionOfPosRoot β).property.inv, cs.geometricRepresentation_reflectionOfPosRoot_apply,
    cs.geometricForm_self_of_mem_geometricRoots (cs.mem_posGeometricRoots.mp β.property).1]
  rw [show β.val - ((2 : ℝ) * 1) • β.val = -β.val by module, cs.neg_mem_negGeometricRoots_iff]
  exact β.property

/-- For every `β ∈ cs.posGeometricRoots`, `{α ∈ cs.posGeometricRoots | cs.StrictDominates α β}`
embeds into `cs.rootInversions (cs.reflectionOfPosRoot ⟨β, hβ⟩).1`, hence is finite. -/
theorem finite_setOf_strictDominates {β : B →₀ ℝ} (hβ : β ∈ cs.posGeometricRoots) :
    {α ∈ cs.posGeometricRoots | cs.StrictDominates α β}.Finite :=
  (cs.finite_rootInversions (cs.reflectionOfPosRoot ⟨β, hβ⟩).val).subset fun _ hα ↦
    (cs.dominates_iff_forall_mem_rootInversions hα.1 hβ).mp hα.2.1 _
      (self_mem_rootInversions_reflectionOfPosRoot cs ⟨β, hβ⟩)

/-- The dominance-depth of `β : B →₀ ℝ`: the number of positive geometric roots strictly dominated
by `β` (`eq:DomDepth`). -/
noncomputable def domDepth (β : B →₀ ℝ) : ℕ :=
  ({α ∈ cs.posGeometricRoots | cs.StrictDominates α β}).ncard

theorem domDepth_def (β : B →₀ ℝ) :
    cs.domDepth β = ({α ∈ cs.posGeometricRoots | cs.StrictDominates α β}).ncard := (rfl)

/-- Every simple root has dominance-depth `0`. -/
@[simp]
theorem domDepth_single (i : B) : cs.domDepth (Finsupp.single i 1) = 0 := by
  rw [cs.domDepth_def]
  have hempty : {α ∈ cs.posGeometricRoots | cs.StrictDominates α (Finsupp.single i 1)} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun α ⟨hα, hdom, hne⟩ ↦ by
      have hsingle : cs.rootInversions (cs.simple i) = {Finsupp.single i 1} := by
        simpa using cs.rootInversions_mul_simple_of_not_isRightDescent
          (g := (1 : W)) (i := i) (by simp [CoxeterSystem.IsRightDescent])
      have hinv := (cs.dominates_iff_forall_mem_rootInversions hα
        (cs.single_mem_posGeometricRoots i)).mp hdom (cs.simple i) (by simp [hsingle])
      exact hne (Set.mem_singleton_iff.mp (hsingle ▸ hinv))
  rw [hempty, Set.ncard_empty]

private lemma geometricForm_single_simple_action (i : B) (β : B →₀ ℝ) :
    M.geometricForm (Finsupp.single i 1) (cs.geometricRepresentation (cs.simple i) β) =
      -M.geometricForm (Finsupp.single i 1) β := by
  have h := cs.geometricForm_geometricRepresentation (cs.simple i) (Finsupp.single i 1) β
  have hact : cs.geometricRepresentation (cs.simple i) (Finsupp.single i 1) =
      -Finsupp.single i 1 := by
    rw [cs.geometricRepresentation_simple, M.geometricReflection_apply_single_self]
  rw [hact, map_neg, LinearMap.neg_apply] at h; linarith

private lemma ncard_strictDominates_sdiff_single (β : B →₀ ℝ) (i : B) :
    ({α ∈ cs.posGeometricRoots | cs.StrictDominates α β} \ {Finsupp.single i 1}).ncard =
      ({α ∈ cs.posGeometricRoots |
        cs.StrictDominates α (cs.geometricRepresentation (cs.simple i) β)} \
          {Finsupp.single i 1}).ncard := by
  set αᵢ : B →₀ ℝ := Finsupp.single i 1; set s := cs.simple i
  set f : (B →₀ ℝ) → (B →₀ ℝ) := fun x ↦ cs.geometricRepresentation s x
  have hinv : ∀ x, f (f x) = x := fun x ↦ by
    change cs.geometricRepresentation s (cs.geometricRepresentation s x) = x
    rw [← mul_apply_eq_comp, ← map_mul, cs.simple_mul_simple_self, map_one, one_apply_eq_self]
  have hbij_pos := cs.bijOn_simple_posGeometricRoots_sdiff i
  refine Set.BijOn.ncard_eq (f := f) ⟨fun α ⟨⟨hαp, hdom, hαβ⟩, hαi⟩ ↦ ?_,
    fun _ _ _ _ heq ↦ by simpa [hinv] using congrArg f heq,
    fun γ ⟨⟨hγp, hdom, hγβ⟩, hγi⟩ ↦ ?_⟩
  · have hfα : f α ∈ cs.posGeometricRoots \ {αᵢ} := by
      simpa [f, s, cs.geometricRepresentation_simple] using hbij_pos.mapsTo ⟨hαp, hαi⟩
    exact ⟨⟨hfα.1, (cs.dominates_geometricRepresentation_iff s α β).mpr hdom, fun h ↦ hαβ
      (by have := congrArg f h; change f (f α) = f (f β) at this; rwa [hinv, hinv] at this)⟩,
      hfα.2⟩
  · have hfγ : f γ ∈ cs.posGeometricRoots \ {αᵢ} := by
      simpa [f, s, cs.geometricRepresentation_simple] using hbij_pos.mapsTo ⟨hγp, hγi⟩
    exact ⟨f γ, ⟨⟨hfγ.1, (cs.dominates_geometricRepresentation_iff s (f γ) β).mp
        (by simpa [f, hinv] using hdom),
      fun h ↦ hγβ (by have := congrArg f h; change f (f γ) = f β at this; rwa [hinv] at this)⟩,
      hfγ.2⟩, hinv γ⟩

private lemma single_notMem_strictDominates_of_form_lt_one {β : B →₀ ℝ}
    (hβ : β ∈ cs.posGeometricRoots) {i : B} (hlt : M.geometricForm (Finsupp.single i 1) β < 1) :
    Finsupp.single i 1 ∉ {α ∈ cs.posGeometricRoots | cs.StrictDominates α β} := by
  rintro ⟨_, hdom, _⟩
  exact not_le.mpr hlt ((cs.dominates_iff_rootDepth_le_and_one_le_geometricForm
    (cs.single_mem_posGeometricRoots i) hβ).mp hdom).2

/-- Simple-reflection drop formula for dominance-depth (`eq:DomDepth`, case `≥ 1`). -/
theorem domDepth_simple_action_of_one_le {β : B →₀ ℝ} (hβ : β ∈ cs.posGeometricRoots) {i : B}
    (hne : β ≠ Finsupp.single i 1) (hge : 1 ≤ M.geometricForm (Finsupp.single i 1) β) :
    cs.domDepth (cs.geometricRepresentation (cs.simple i) β) + 1 = cs.domDepth β := by
  set β' : B →₀ ℝ := cs.geometricRepresentation (cs.simple i) β
  have hβ' : β' ∈ cs.posGeometricRoots := by
    simpa [β', cs.geometricRepresentation_simple] using
      ((cs.bijOn_simple_posGeometricRoots_sdiff i).mapsTo ⟨hβ, hne⟩).1
  have hmem_β : Finsupp.single i 1 ∈ {α ∈ cs.posGeometricRoots | cs.StrictDominates α β} :=
    ⟨cs.single_mem_posGeometricRoots i,
      (cs.dominates_iff_rootDepth_le_and_one_le_geometricForm (cs.single_mem_posGeometricRoots i)
        hβ).mpr ⟨by rw [cs.rootDepth_single]; exact Nat.zero_le _, hge⟩, hne.symm⟩
  have hnot_β' := single_notMem_strictDominates_of_form_lt_one cs hβ' (i := i)
    (by rw [geometricForm_single_simple_action]; linarith)
  rw [cs.domDepth_def, cs.domDepth_def, ← Set.sdiff_singleton_eq_self hnot_β',
    ← Set.ncard_sdiff_singleton_add_one hmem_β (cs.finite_setOf_strictDominates hβ),
    ncard_strictDominates_sdiff_single cs β i]

/-- Simple-reflection invariance for dominance-depth (`eq:DomDepth`, case `(-1, 1)`). -/
theorem domDepth_simple_action_of_abs_lt_one {β : B →₀ ℝ} (hβ : β ∈ cs.posGeometricRoots) {i : B}
    (hne : β ≠ Finsupp.single i 1) (habs : |M.geometricForm (Finsupp.single i 1) β| < 1) :
    cs.domDepth (cs.geometricRepresentation (cs.simple i) β) = cs.domDepth β := by
  set β' : B →₀ ℝ := cs.geometricRepresentation (cs.simple i) β
  have hβ' : β' ∈ cs.posGeometricRoots := by
    simpa [β', cs.geometricRepresentation_simple] using
      ((cs.bijOn_simple_posGeometricRoots_sdiff i).mapsTo ⟨hβ, hne⟩).1
  have hnot_β := single_notMem_strictDominates_of_form_lt_one cs hβ (abs_lt.mp habs).2
  have hnot_β' := single_notMem_strictDominates_of_form_lt_one cs hβ' (i := i)
    (by rw [geometricForm_single_simple_action]; linarith [(abs_lt.mp habs).1])
  rw [cs.domDepth_def, cs.domDepth_def, ← Set.sdiff_singleton_eq_self hnot_β,
    ← Set.sdiff_singleton_eq_self hnot_β', ncard_strictDominates_sdiff_single cs β i]

/-- Simple-reflection increment formula for dominance-depth (`eq:DomDepth`, case `≤ -1`). -/
theorem domDepth_simple_action_of_le_neg_one {β : B →₀ ℝ} (hβ : β ∈ cs.posGeometricRoots) {i : B}
    (hne : β ≠ Finsupp.single i 1) (hle : M.geometricForm (Finsupp.single i 1) β ≤ -1) :
    cs.domDepth (cs.geometricRepresentation (cs.simple i) β) = cs.domDepth β + 1 := by
  set β' : B →₀ ℝ := cs.geometricRepresentation (cs.simple i) β
  have hβ' : β' ∈ cs.posGeometricRoots := by
    simpa [β', cs.geometricRepresentation_simple] using
      ((cs.bijOn_simple_posGeometricRoots_sdiff i).mapsTo ⟨hβ, hne⟩).1
  have hβ'_ne : β' ≠ Finsupp.single i 1 := by
    simpa [β', cs.geometricRepresentation_simple] using
      ((cs.bijOn_simple_posGeometricRoots_sdiff i).mapsTo ⟨hβ, hne⟩).2
  have hdrop := cs.domDepth_simple_action_of_one_le hβ' hβ'_ne
    (by rw [geometricForm_single_simple_action]; linarith)
  have hinv : cs.geometricRepresentation (cs.simple i) β' = β := by
    rw [show β' = cs.geometricRepresentation (cs.simple i) β from rfl,
      ← mul_apply_eq_comp, ← map_mul, cs.simple_mul_simple_self, map_one, one_apply_eq_self]
  rw [hinv] at hdrop; exact hdrop.symm

/-- Dyer--Hohlweg reflection-inversion formula for dominance-depth: for any positive geometric
root `β`, `2 * cs.domDepth β.1 + 1` equals the number of root inversions `α` of `s_β` satisfying
`1 ≤ M.geometricForm α β.1`. -/
theorem two_mul_domDepth_add_one (β : cs.posGeometricRoots) :
    2 * cs.domDepth β.val + 1 =
      ({α ∈ cs.rootInversions (cs.reflectionOfPosRoot β).val |
        1 ≤ M.geometricForm α β.val}).ncard := by
  set sβ : W := (cs.reflectionOfPosRoot β).val
  have hsβR : cs.IsReflection sβ := (cs.reflectionOfPosRoot β).property
  have hβg := (cs.mem_posGeometricRoots.mp β.property).1
  set S : Set (B →₀ ℝ) := {α ∈ cs.rootInversions sβ | 1 ≤ M.geometricForm α β.val}
  set D : Set (B →₀ ℝ) := {α ∈ cs.posGeometricRoots | cs.StrictDominates α β.val}
  set U : Set (B →₀ ℝ) := {α ∈ S \ {β.val} | cs.StrictDominates β.val α}
  have hS_fin : S.Finite := (cs.finite_rootInversions sβ).subset fun _ h ↦ h.1
  have hβ_mem_S : β.val ∈ S :=
    ⟨self_mem_rootInversions_reflectionOfPosRoot cs β,
      by rw [cs.geometricForm_self_of_mem_geometricRoots hβg]⟩
  have hD_sub : D ⊆ S \ {β.val} := fun α ⟨hαp, hdom, hne⟩ ↦
    ⟨⟨(cs.dominates_iff_forall_mem_rootInversions hαp β.property).mp hdom sβ
        (self_mem_rootInversions_reflectionOfPosRoot cs β),
      ((cs.dominates_iff_rootDepth_le_and_one_le_geometricForm hαp β.property).mp hdom).2⟩, hne⟩
  have hS_sdiff : S \ {β.val} = D ∪ U := by
    refine Set.Subset.antisymm (fun α ⟨⟨hα_inv, h1⟩, hne⟩ ↦ ?_)
      (Set.union_subset hD_sub (fun _ h ↦ h.1))
    have hαp := cs.rootInversions_subset_posGeometricRoots sβ hα_inv
    rcases (cs.dominates_or_dominates_iff_one_le_geometricForm
      (cs.mem_posGeometricRoots.mp hαp).1 hβg).mpr h1 with h | h
    · exact Or.inl ⟨hαp, h, hne⟩
    · exact Or.inr ⟨⟨⟨hα_inv, h1⟩, hne⟩, h, Ne.symm hne⟩
  have hdisj : Disjoint D U := Set.disjoint_left.mpr fun _ hαD hαU ↦
    hαD.2.2 (cs.dominates_antisymm hαD.2.1 hαU.2.1)
  set τ : (B →₀ ℝ) → (B →₀ ℝ) := fun α ↦ -cs.geometricRepresentation sβ α
  have hτ_inv : ∀ x, τ (τ x) = x := fun x ↦ by
    simp [τ, map_neg, ← mul_apply_eq_comp, ← map_mul, hsβR.mul_self]
  have hsβ_β : cs.geometricRepresentation sβ β.val = -β.val := by
    rw [cs.geometricRepresentation_reflectionOfPosRoot_apply,
      cs.geometricForm_self_of_mem_geometricRoots hβg]; module
  have hτ_β : τ β.val = β.val := by simp [τ, hsβ_β]
  have hτ_maps : ∀ α ∈ cs.rootInversions sβ, τ α ∈ cs.rootInversions sβ ∧
      M.geometricForm (τ α) β.val = M.geometricForm α β.val := fun α hα ↦ by
    have hαm := cs.mem_rootInversions.mp hα
    have hneg : cs.geometricRepresentation sβ α ∈ cs.negGeometricRoots := by
      simpa [hsβR.inv] using hαm.2
    refine ⟨cs.mem_rootInversions.mpr ⟨cs.neg_mem_posGeometricRoots_iff.mpr hneg, ?_⟩, ?_⟩
    · rw [hsβR.inv, show cs.geometricRepresentation sβ (τ α) = -α by
        simp [τ, map_neg, ← mul_apply_eq_comp, ← map_mul, hsβR.mul_self],
        cs.neg_mem_negGeometricRoots_iff]
      exact hαm.1
    · have h1 := cs.geometricForm_geometricRepresentation sβ α β.val
      rw [hsβ_β, map_neg] at h1; simp only [τ, map_neg, LinearMap.neg_apply]; linarith
  have hτ_dom : ∀ α, cs.Dominates α β.val ↔ cs.Dominates β.val (τ α) := fun α ↦ by
    rw [← cs.dominates_geometricRepresentation_iff sβ α β.val, hsβ_β,
      ← cs.dominates_neg_iff (cs.geometricRepresentation sβ α) (-β.val), neg_neg]
  have hDU : D.ncard = U.ncard := Set.BijOn.ncard_eq (f := τ)
    ⟨fun α hαD ↦ by
      have hαS := hD_sub hαD; obtain ⟨hinv, hform⟩ := hτ_maps α hαS.1.1
      have hne_τ : τ α ≠ β.val := fun heq ↦ hαD.2.2 (by
        have := congrArg τ heq; rwa [hτ_inv, hτ_β] at this)
      exact ⟨⟨⟨hinv, hform.symm ▸ hαS.1.2⟩, hne_τ⟩, (hτ_dom α).mp hαD.2.1, hne_τ.symm⟩,
    fun _ _ _ _ heq ↦ by simpa [hτ_inv] using congrArg τ heq,
    fun γ hγU ↦ by
      obtain ⟨hinv, _⟩ := hτ_maps γ hγU.1.1.1
      have hne_τ : τ γ ≠ β.val := fun heq ↦ hγU.1.2 (by
        have := congrArg τ heq; rwa [hτ_inv, hτ_β] at this)
      exact ⟨τ γ, ⟨cs.rootInversions_subset_posGeometricRoots sβ hinv,
        (hτ_dom (τ γ)).mpr (by rw [hτ_inv]; exact hγU.2.1), hne_τ⟩, hτ_inv γ⟩⟩
  rw [← Set.ncard_sdiff_singleton_add_one hβ_mem_S hS_fin, hS_sdiff,
    Set.ncard_union_eq hdisj (hS_fin.subset (hD_sub.trans Set.sdiff_subset))
      (hS_fin.subset fun _ h ↦ h.1.1), ← hDU, cs.domDepth_def]
  change 2 * D.ncard + 1 = D.ncard + D.ncard + 1; omega

end DominanceDepth

/-! ### Part 4: `m`-Small roots and `m`-low elements (§4.3) -/

section SmallRootsAndLowElements

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The set of `m`-small roots of `cs`: positive geometric roots of dominance-depth at most `m`. -/
noncomputable def smallRoots (m : ℕ) : Set (B →₀ ℝ) :=
  {β ∈ cs.posGeometricRoots | cs.domDepth β ≤ m}

theorem smallRoots_def (m : ℕ) :
    cs.smallRoots m = {β ∈ cs.posGeometricRoots | cs.domDepth β ≤ m} := (rfl)

@[simp, grind =]
theorem mem_smallRoots {m : ℕ} {β : B →₀ ℝ} :
    β ∈ cs.smallRoots m ↔ β ∈ cs.posGeometricRoots ∧ cs.domDepth β ≤ m := Iff.rfl

/-- Monotonicity of `cs.smallRoots` in `m`. -/
theorem smallRoots_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : cs.smallRoots m₁ ⊆ cs.smallRoots m₂ :=
  fun _ ⟨hpos, hdep⟩ ↦ ⟨hpos, hdep.trans h⟩

/-- Every simple root is `m`-small for every `m : ℕ`. -/
theorem single_mem_smallRoots (m : ℕ) (i : B) : Finsupp.single i 1 ∈ cs.smallRoots m :=
  ⟨cs.single_mem_posGeometricRoots i, by rw [cs.domDepth_single]; exact Nat.zero_le m⟩

/-- The `m`-small roots exhaust `cs.posGeometricRoots` as `m` ranges over `ℕ`. -/
theorem iUnion_smallRoots_eq_posGeometricRoots :
    (⋃ m : ℕ, cs.smallRoots m) = cs.posGeometricRoots := by
  ext β; simp only [Set.mem_iUnion, mem_smallRoots]
  exact ⟨fun ⟨_, hpos, _⟩ ↦ hpos, fun hpos ↦ ⟨cs.domDepth β, hpos, le_refl _⟩⟩

/-- The `m`-small inversion set of `w : W`: root inversions of `w` that are `m`-small. -/
noncomputable def smallRootInversions (m : ℕ) (w : W) : Set (B →₀ ℝ) :=
  cs.rootInversions w ∩ cs.smallRoots m

theorem smallRootInversions_def (m : ℕ) (w : W) :
    cs.smallRootInversions m w = cs.rootInversions w ∩ cs.smallRoots m := (rfl)

@[simp, grind =]
theorem mem_smallRootInversions {m : ℕ} {w : W} {β : B →₀ ℝ} :
    β ∈ cs.smallRootInversions m w ↔ β ∈ cs.rootInversions w ∧ β ∈ cs.smallRoots m := Iff.rfl

/-- The set of `m`-low elements of `cs`: elements `w : W` whose root inversion set is spanned
as a root cone by its `m`-small inversions. -/
noncomputable def lowElems (m : ℕ) : Set W :=
  {w : W | cs.rootInversions w = cs.rootCone (cs.smallRootInversions m w)}

theorem lowElems_def (m : ℕ) :
    cs.lowElems m = {w : W | cs.rootInversions w = cs.rootCone (cs.smallRootInversions m w)} :=
  (rfl)

@[simp, grind =]
theorem mem_lowElems {m : ℕ} {w : W} :
    w ∈ cs.lowElems m ↔ cs.rootInversions w = cs.rootCone (cs.smallRootInversions m w) := Iff.rfl

/-- Characterization of `m`-low elements via short inversions: `w` is `m`-low if and only if
every short inversion of `w` is `m`-small. -/
theorem mem_lowElems_iff_shortInversions_subset {m : ℕ} {w : W} :
    w ∈ cs.lowElems m ↔ cs.shortInversions w ⊆ cs.smallRoots m :=
  cs.rootInversions_eq_rootCone_inter_iff (w := w) (A := cs.smallRoots m)

/-- The identity element `1` is `m`-low for every `m : ℕ`. -/
theorem one_mem_lowElems (m : ℕ) : (1 : W) ∈ cs.lowElems m := by
  rw [cs.mem_lowElems_iff_shortInversions_subset, cs.shortInversions_one]; exact Set.empty_subset _

/-- Every simple reflection `cs.simple i` is `m`-low for every `m : ℕ`. -/
theorem simple_mem_lowElems (m : ℕ) (i : B) : cs.simple i ∈ cs.lowElems m := by
  rw [cs.mem_lowElems_iff_shortInversions_subset, cs.shortInversions_simple,
    Set.singleton_subset_iff]
  exact cs.single_mem_smallRoots m i

/-- Monotonicity of `cs.lowElems` in `m`. -/
theorem lowElems_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : cs.lowElems m₁ ⊆ cs.lowElems m₂ := fun _ hw ↦
  cs.mem_lowElems_iff_shortInversions_subset.mpr
    ((cs.mem_lowElems_iff_shortInversions_subset.mp hw).trans (cs.smallRoots_mono h))

/-- The map `w ↦ cs.smallRootInversions m w` is injective on `cs.lowElems m`. -/
theorem injOn_smallRootInversions_lowElems (m : ℕ) :
    Set.InjOn (cs.smallRootInversions m) (cs.lowElems m) := fun _ hw₁ _ hw₂ heq ↦
  cs.rootInversions_injective (by rw [cs.mem_lowElems.mp hw₁, cs.mem_lowElems.mp hw₂, heq])

end SmallRootsAndLowElements

/-! ### Part 5: Chambered-set dominance and hyperplane separation (`prop:DomHyp`, `eq:DepH`) -/

section ChamberedSetDominance

variable {B W U : Type*} [Group W] [MulAction W U] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

namespace ChamberedSet

/-- Half-space inclusion characterization of dominance (`prop:DomHyp` (2)): in a solid chambered
`W`-set `S`, for `α, β ∈ cs.posGeometricRoots`, `S.posHalfSpace α ⊆ S.posHalfSpace β` if and only
if `cs.Dominates α β`. -/
theorem posHalfSpace_subset_iff_dominates (S : cs.ChamberedSet U) (hS : S.IsSolid)
    {α β : B →₀ ℝ} (hα : α ∈ cs.posGeometricRoots) (hβ : β ∈ cs.posGeometricRoots) :
    S.posHalfSpace α ⊆ S.posHalfSpace β ↔ cs.Dominates α β := by
  rw [S.posHalfSpace_def, S.posHalfSpace_def, S.chamberUnion_subset_iff hS,
    cs.dominates_iff_forall_mem_rootInversions hα hβ]
  refine ⟨fun hsub w hwβ ↦ by_contra fun hwα ↦
      (cs.mem_posRootGroupSet_iff_notMem_rootInversions hβ).mp
        (hsub ((cs.mem_posRootGroupSet_iff_notMem_rootInversions hα).mpr hwα)) hwβ,
    fun himp w hwα ↦ (cs.mem_posRootGroupSet_iff_notMem_rootInversions hβ).mpr fun hwβ ↦
      (cs.mem_posRootGroupSet_iff_notMem_rootInversions hα).mp hwα (himp w hwβ)⟩

/-- Parallelism / half-space comparability criterion (`prop:DomHyp` (1)): in a solid chambered
`W`-set `S`, for `α, β ∈ cs.posGeometricRoots`, `1 ≤ M.geometricForm α β` if and only if
`S.posHalfSpace α ⊆ S.posHalfSpace β` or `S.posHalfSpace β ⊆ S.posHalfSpace α`. -/
theorem one_le_geometricForm_iff_posHalfSpace_subset_or (S : cs.ChamberedSet U) (hS : S.IsSolid)
    {α β : B →₀ ℝ} (hα : α ∈ cs.posGeometricRoots) (hβ : β ∈ cs.posGeometricRoots) :
    1 ≤ M.geometricForm α β ↔
      S.posHalfSpace α ⊆ S.posHalfSpace β ∨ S.posHalfSpace β ⊆ S.posHalfSpace α := by
  rw [S.posHalfSpace_subset_iff_dominates hS hα hβ, S.posHalfSpace_subset_iff_dominates hS hβ hα,
    cs.dominates_or_dominates_iff_one_le_geometricForm
      (cs.mem_posGeometricRoots.mp hα).1 (cs.mem_posGeometricRoots.mp hβ).1]

/-- Hyperplane-separation formula for dominance-depth (`eq:DepH`): in a solid chambered `W`-set
`S`, for `β ∈ cs.posGeometricRoots`, `cs.domDepth β` equals the number of positive roots `α`
whose positive half-space is strictly contained in `S.posHalfSpace β`. -/
theorem domDepth_eq_ncard_posHalfSpace_ssubset (S : cs.ChamberedSet U) (hS : S.IsSolid)
    {β : B →₀ ℝ} (hβ : β ∈ cs.posGeometricRoots) :
    cs.domDepth β =
      ({α ∈ cs.posGeometricRoots | S.posHalfSpace α ⊂ S.posHalfSpace β}).ncard := by
  rw [cs.domDepth_def]; congr 1; ext α
  simp only [Set.mem_ofPred_eq, Set.ssubset_iff_subset_ne]
  refine ⟨fun ⟨hα, hdom, hne⟩ ↦ ⟨hα, (S.posHalfSpace_subset_iff_dominates hS hα hβ).mpr hdom,
      fun heq ↦ hne (cs.dominates_antisymm hdom
        ((S.posHalfSpace_subset_iff_dominates hS hβ hα).mp heq.symm.subset))⟩,
    fun ⟨hα, hsub, hne⟩ ↦ ⟨hα, (S.posHalfSpace_subset_iff_dominates hS hα hβ).mp hsub,
      fun heq ↦ hne (heq ▸ rfl)⟩⟩

end ChamberedSet

end ChamberedSetDominance

/-! ### Part 6: Non-vacuity witnesses on `CoxeterMatrix.infiniteDihedral` -/

section Witnesses

/-- Non-vacuity witness on the nontrivial Coxeter system `CoxeterMatrix.infiniteDihedral`:
for `α₀ = Finsupp.single 0 1`, `α₁ = Finsupp.single 1 1`, and `β = s₀(α₁)`,
1. `cs.StrictDominates α₀ β` holds while `¬ cs.Dominates α₀ α₁`;
2. `cs.domDepth α₀ = 0` and `cs.domDepth β = 1`;
3. `α₀ ∈ cs.smallRoots 0`, `β ∉ cs.smallRoots 0`, and `β ∈ cs.smallRoots 1`;
4. `cs.simple 0 ∈ cs.lowElems 0`, `cs.simple 0 * cs.simple 1 ∉ cs.lowElems 0`, and
   `cs.simple 0 * cs.simple 1 ∈ cs.lowElems 1`. -/
theorem dominanceOrder_infiniteDihedral_witness :
    let cs := CoxeterMatrix.infiniteDihedral.toCoxeterSystem
    let α₀ : Fin 2 →₀ ℝ := Finsupp.single 0 1
    let α₁ : Fin 2 →₀ ℝ := Finsupp.single 1 1
    let β : Fin 2 →₀ ℝ := cs.geometricRepresentation (cs.simple 0) α₁
    Nontrivial CoxeterMatrix.infiniteDihedral.Group ∧
      cs.StrictDominates α₀ β ∧ ¬ cs.Dominates α₀ α₁ ∧
      cs.domDepth α₀ = 0 ∧ cs.domDepth β = 1 ∧
      α₀ ∈ cs.smallRoots 0 ∧ β ∉ cs.smallRoots 0 ∧ β ∈ cs.smallRoots 1 ∧
      cs.simple 0 ∈ cs.lowElems 0 ∧ cs.simple 0 * cs.simple 1 ∉ cs.lowElems 0 ∧
      cs.simple 0 * cs.simple 1 ∈ cs.lowElems 1 := by
  intro cs α₀ α₁ β
  have hα₀ := cs.single_mem_posGeometricRoots 0; have hα₁ := cs.single_mem_posGeometricRoots 1
  have hne01 : α₁ ≠ α₀ := fun h ↦ by have := DFunLike.congr_fun h 1; simp [α₀, α₁] at this
  have hform01 : CoxeterMatrix.infiniteDihedral.geometricForm α₀ α₁ = -1 := by
    simp [α₀, α₁, CoxeterMatrix.geometricForm_single_single, CoxeterMatrix.infiniteDihedral_apply]
  have hmap := (cs.bijOn_simple_posGeometricRoots_sdiff 0).mapsTo ⟨hα₁, hne01⟩
  rw [← cs.geometricRepresentation_simple] at hmap
  have hβ_pos : β ∈ cs.posGeometricRoots := hmap.1
  have hβ_ne0 : β ≠ α₀ := hmap.2
  have hform0β : CoxeterMatrix.infiniteDihedral.geometricForm α₀ β = 1 := by
    rw [show β = cs.geometricRepresentation (cs.simple 0) α₁ from rfl,
      geometricForm_single_simple_action cs 0 α₁, hform01]; norm_num
  have hstrict : cs.StrictDominates α₀ β :=
    ⟨(cs.dominates_iff_rootDepth_le_and_one_le_geometricForm hα₀ hβ_pos).mpr
      ⟨by rw [cs.rootDepth_single]; exact Nat.zero_le _, by rw [hform0β]⟩, hβ_ne0.symm⟩
  have hnot_dom : ¬ cs.Dominates α₀ α₁ := by
    rw [cs.dominates_iff_rootDepth_le_and_one_le_geometricForm hα₀ hα₁, hform01]
    intro ⟨_, h1⟩; linarith
  have hdep_β : cs.domDepth β = 1 := by
    have h := cs.domDepth_simple_action_of_le_neg_one hα₁ hne01
      (by rw [show Finsupp.single (0 : Fin 2) 1 = α₀ from rfl, hform01])
    rwa [cs.domDepth_single] at h
  have hβ_not0 : β ∉ cs.smallRoots 0 := by rw [cs.mem_smallRoots, hdep_β]; omega
  have hβ_in1 : β ∈ cs.smallRoots 1 := ⟨hβ_pos, by rw [hdep_β]⟩
  set w := cs.simple 0 * cs.simple 1
  have hw_len : cs.length w = 2 := by
    have hw_eq : w = cs.ofSignedLength 2 := by
      rw [show w = cs.simple 0 * cs.simple 1 from rfl, ← cs.ofSignedLength_one,
        ← cs.ofSignedLength_neg_one, cs.ofSignedLength_mul]; simp
    rw [hw_eq, cs.length_ofSignedLength]; rfl
  have hsβ_eq : (cs.reflectionOfPosRoot ⟨β, hβ_pos⟩).val =
      cs.simple 0 * cs.simple 1 * cs.simple 0 := by
    simpa [cs.inv_simple] using cs.reflectionOfPosRoot_coe_of_eq (β := ⟨β, hβ_pos⟩)
      (u := cs.simple 0) (i := 1) rfl
  have hβ_short : β ∈ cs.shortInversions w :=
    ⟨hβ_pos, by rw [hsβ_eq, show cs.simple 0 * cs.simple 1 * cs.simple 0 * w = cs.simple 0 by
      simp [w, mul_assoc, cs.simple_mul_simple_self], cs.length_simple, hw_len]⟩
  have hw_not0 : w ∉ cs.lowElems 0 := by
    rw [cs.mem_lowElems_iff_shortInversions_subset]; exact fun hsub ↦ hβ_not0 (hsub hβ_short)
  have hw_in1 : w ∈ cs.lowElems 1 := by
    rw [cs.mem_lowElems_iff_shortInversions_subset]
    have hnot_desc : ¬ cs.IsRightDescent (cs.simple 0) 1 := by
      rw [cs.isRightDescent_iff, cs.length_simple, hw_len]; omega
    have h0 : cs.rootInversions (cs.simple 0) = {α₀} := by
      simpa [α₀] using cs.rootInversions_mul_simple_of_not_isRightDescent
        (g := (1 : CoxeterMatrix.infiniteDihedral.Group)) (i := 0)
        (by simp [CoxeterSystem.IsRightDescent])
    have hinv_w : cs.rootInversions w = {α₀, β} := by
      have h := cs.rootInversions_mul_simple_of_not_isRightDescent hnot_desc
      rw [h0] at h; ext γ; rw [h]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm]
      rfl
    refine (cs.shortInversions_subset_rootInversions w).trans ?_
    rw [hinv_w]; rintro γ (rfl | rfl)
    · exact cs.single_mem_smallRoots 1 0
    · exact hβ_in1
  exact ⟨⟨1, cs.simple 0, (cs.simple_ne_one 0).symm⟩, hstrict, hnot_dom, cs.domDepth_single 0,
    hdep_β, cs.single_mem_smallRoots 0 0, hβ_not0, hβ_in1, cs.simple_mem_lowElems 0 0, hw_not0,
    hw_in1⟩

end Witnesses

end CoxeterSystem

