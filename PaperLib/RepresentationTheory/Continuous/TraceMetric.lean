module

public import PaperLib.Topology.LocallyCompactGroupLie.Basic
public import TauCeti.RepresentationTheory.Compact.PeterWeyl

import PaperLib.RepresentationTheory.Continuous.CharacterFaithfulness
import TauCeti.RepresentationTheory.Compact.UnitaryModel

/-!
# Jointly Faithful Unitary Systems and Bi-Invariant Trace Metrics

This module develops finite jointly faithful families of irreducible continuous unitary
representations (`TauCeti.IrrepModel.IsJointlyFaithful`) and their bi-invariant Hilbert–Schmidt
trace distances (`TauCeti.IrrepModel.traceDistSq`, `TauCeti.IrrepModel.traceDist`,
`TauCeti.IrrepModel.traceMetricDist`), culminating in compact Peter–Weyl existence on groups
without small subgroups, second-countability, and exact topological compatibility of the induced
trace metric (`TauCeti.IrrepModel.traceMetricSpace`).

1. **No small subgroups pullback & jointly faithful families**:
   `TopologicalGroup.HasNoSmallSubgroups.of_continuous_injective` and
   `TauCeti.IrrepModel.IsJointlyFaithful`, with positive/negative `Circle` witnesses via
   `TauCeti.circleZPowIrrepModel`.
2. **Hilbert–Schmidt trace distance & compact Peter–Weyl metric topology**:
   `TauCeti.IrrepModel.traceDistSq`, `traceDist`, and `traceMetricDist`, together with
   `TauCeti.exists_irrepModel_apply_ne_one`, finite jointly faithful families on compact Hausdorff
   groups without small subgroups, second-countability, and `TauCeti.IrrepModel.traceMetricSpace`.

## Main declarations

* `TopologicalGroup.HasNoSmallSubgroups.of_continuous_injective`: pullback of no small subgroups
  along a continuous injective group homomorphism.
* `TauCeti.circleZPowIrrepModel`, `TauCeti.IrrepModel.IsJointlyFaithful`,
  `TauCeti.IrrepModel.isJointlyFaithful_iff_iInf_ker_eq_bot`: integer-power `Circle` irreducible
  unitary models and jointly faithful finite families.
* `TauCeti.IrrepModel.traceDistSq`, `TauCeti.IrrepModel.traceDist`,
  `TauCeti.IrrepModel.traceMetricDist`, `TauCeti.IrrepModel.traceDistSq_eq_half_sum_norm_sub_sq`,
  `TauCeti.IrrepModel.traceDist_mul_le`, `TauCeti.IrrepModel.traceDist_eq_zero_iff`:
  Hilbert–Schmidt trace distances, subadditivity, and definiteness.
* `TauCeti.exists_irrepModel_apply_ne_one`,
  `TauCeti.IrrepModel.exists_isJointlyFaithful_of_hasNoSmallSubgroups`,
  `TauCeti.IrrepModel.exists_isJointlyFaithful_of_lieGroup`,
  `TauCeti.IrrepModel.secondCountableTopology_of_isJointlyFaithful`,
  `TauCeti.IrrepModel.secondCountableTopology_of_hasNoSmallSubgroups`,
  `TauCeti.IrrepModel.isOpen_iff_traceMetricDist`,
  `TauCeti.IrrepModel.traceMetricSpace`: compact Peter–Weyl point separation, existence of finite
  jointly faithful families, second-countability, and canonical bi-invariant metric space structure.
-/

@[expose] public section

open Finset Manifold MeasureTheory Metric Topology
open scoped ContDiff InnerProductSpace

section NoSmallSubgroups

namespace TopologicalGroup

/-- Any topological group admitting a continuous injective group homomorphism into a group without
small subgroups also has no small subgroups. -/
theorem HasNoSmallSubgroups.of_continuous_injective {G G' : Type*} [Group G] [TopologicalSpace G]
    [Group G'] [TopologicalSpace G'] (hG' : HasNoSmallSubgroups G') (φ : G →* G')
    (hcont : Continuous φ) (hinj : Function.Injective φ) :
    HasNoSmallSubgroups G := by
  obtain ⟨U, hU_nhds, hU_bot⟩ := hG'
  have h1 : φ 1 = 1 := map_one φ
  refine ⟨φ ⁻¹' U, hcont.continuousAt (h1.symm ▸ hU_nhds), fun H hHU ↦ ?_⟩
  have himg : ((H.map φ : Subgroup G') : Set G') ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact hHU hx
  have hmap_bot := hU_bot (H.map φ) himg
  refine (Subgroup.eq_bot_iff_forall H).mpr fun x hx ↦ hinj ?_
  have hx' : φ x ∈ H.map φ := Subgroup.mem_map_of_mem φ hx
  rw [hmap_bot, Subgroup.mem_bot] at hx'
  exact hx'.trans (map_one φ).symm

end TopologicalGroup

end NoSmallSubgroups

section JointlyFaithfulTraceMetric

namespace TauCeti

/-- The $1$-dimensional irreducible continuous unitary representation model of `Circle` on
`EuclideanSpace ℂ (Fin 1)` acting by `z ↦ (z : ℂ) ^ n`. -/
noncomputable def circleZPowIrrepModel (n : ℤ) : IrrepModel ℂ Circle where
  dim := 1
  rep := .ofMonoidHom
    { toFun z := ((z : ℂ) ^ n) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 1))
      map_one' := by ext v; simp
      map_mul' z₁ z₂ := by
        ext v
        simp only [Circle.coe_mul, mul_zpow, mul_apply_eq_comp, smul_apply,
          ContinuousLinearMap.id_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        ring }
  continuous_rep := by
    change Continuous fun z : Circle ↦
      ((z : ℂ) ^ n) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 1))
    exact (continuous_subtypeVal.zpow₀ n fun z ↦ Or.inl (Circle.coe_ne_zero z)).smul
      continuous_const
  isUnitary := (ContRepresentation.isUnitary_iff_norm_map _).mpr fun z v ↦ by
    change ‖((z : ℂ) ^ n) • v‖ = ‖v‖
    rw [norm_smul, norm_zpow, Circle.norm_coe, one_zpow, one_mul]
  isIrreducible := Representation.isIrreducible_of_finrank_eq_one _ (by simp)

/-- Definitional unfolding of `TauCeti.circleZPowIrrepModel`. -/
theorem circleZPowIrrepModel_def (n : ℤ) :
    (circleZPowIrrepModel n).dim = 1 ∧
      ∀ (z : Circle) (v : EuclideanSpace ℂ (Fin (circleZPowIrrepModel n).dim)),
        (circleZPowIrrepModel n).rep z v = ((z : ℂ) ^ n) • v :=
  ⟨rfl, fun _ _ ↦ by rfl⟩

/-- The dimension of `TauCeti.circleZPowIrrepModel n` is `1`. -/
@[grind =] theorem circleZPowIrrepModel_dim (n : ℤ) : (circleZPowIrrepModel n).dim = 1 := rfl

/-- Pointwise representation action of `TauCeti.circleZPowIrrepModel n`. -/
@[simp, grind =] theorem circleZPowIrrepModel_rep_apply (n : ℤ) (z : Circle)
    (v : EuclideanSpace ℂ (Fin (circleZPowIrrepModel n).dim)) :
    (circleZPowIrrepModel n).rep z v = ((z : ℂ) ^ n) • v := by rfl

namespace IrrepModel

section Basic

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A finite family `Δ : Fin k → TauCeti.IrrepModel ℂ G` of irreducible continuous unitary
representations is *jointly faithful* if `⋂ m, ker (Δ m).rep = {1}`. -/
def IsJointlyFaithful {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) : Prop :=
  ∀ g : G, (∀ m : Fin k, (Δ m).rep g = 1) → g = 1

/-- Pointwise characterization of `TauCeti.IrrepModel.IsJointlyFaithful`. -/
@[simp, grind =]
theorem isJointlyFaithful_iff {k : ℕ} {Δ : Fin k → IrrepModel ℂ G} :
    IsJointlyFaithful Δ ↔ ∀ g : G, (∀ m : Fin k, (Δ m).rep g = 1) → g = 1 := Iff.rfl

/-- Under `IsJointlyFaithful Δ`, triviality across all `(Δ m).rep g` forces `g = 1`. -/
theorem IsJointlyFaithful.eq_one_of_forall_rep_eq_one {k : ℕ} {Δ : Fin k → IrrepModel ℂ G}
    (hΔ : IsJointlyFaithful Δ) {g : G} (hg : ∀ m : Fin k, (Δ m).rep g = 1) : g = 1 :=
  hΔ g hg

/-- `IsJointlyFaithful Δ` is equivalent to triviality of the infimum of the representation kernels
`⨅ m, (Δ m).rep.toMonoidHom.ker = ⊥`. -/
theorem isJointlyFaithful_iff_iInf_ker_eq_bot {k : ℕ} {Δ : Fin k → IrrepModel ℂ G} :
    IsJointlyFaithful Δ ↔ (⨅ m : Fin k, (Δ m).rep.toMonoidHom.ker) = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  simp [IsJointlyFaithful, Subgroup.mem_iInf, MonoidHom.mem_ker,
    ContRepresentation.toMonoidHom_apply]

/-- Positive witness on `Circle`: the single-member family `z ↦ z` is jointly faithful. -/
theorem isJointlyFaithful_circle_id :
    IsJointlyFaithful (fun _ : Fin 1 ↦ circleZPowIrrepModel 1) := by
  intro z hz
  ext
  have h0 : (circleZPowIrrepModel 1).rep z = 1 := hz 0
  let i0 : Fin (circleZPowIrrepModel 1).dim := ⟨0, (circleZPowIrrepModel 1).dim_pos⟩
  let b0 := (circleZPowIrrepModel 1).basis i0
  have hb0 : b0 ≠ 0 := ((circleZPowIrrepModel 1).basis.orthonormal.ne_zero i0)
  have hv : ((z : ℂ) - 1) • b0 = 0 := by
    have h1 := ContinuousLinearMap.ext_iff.mp h0 b0
    rw [circleZPowIrrepModel_rep_apply, one_apply_eq_self, zpow_one] at h1
    rw [sub_smul, one_smul, sub_eq_zero]
    exact h1
  simpa [Circle.coe_one] using sub_eq_zero.mp ((smul_eq_zero.mp hv).resolve_right hb0)

/-- Negative witness on `Circle`: the squaring family `z ↦ z ^ 2` is not jointly faithful. -/
theorem not_isJointlyFaithful_circle_sq :
    ¬ IsJointlyFaithful (fun _ : Fin 1 ↦ circleZPowIrrepModel 2) := by
  intro h
  let g₀ : Circle := -1
  have hg₀ : g₀ = 1 := h g₀ fun _ ↦ by
    change (circleZPowIrrepModel 2).rep g₀ = 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [circleZPowIrrepModel_rep_apply, one_apply_eq_self]
    have hg₀_sq : (g₀ : ℂ) ^ (2 : ℤ) = 1 := by simp [g₀]
    rw [hg₀_sq, one_smul]
  have hre : ((-1 : Circle) : ℂ) = 1 := congrArg Subtype.val hg₀
  norm_num at hre

/-- Negative witness on any nontrivial group `G`: the empty family (`k = 0`) is not jointly
faithful. -/
theorem not_isJointlyFaithful_empty [Nontrivial G] :
    ¬ IsJointlyFaithful (Fin.elim0 : Fin 0 → IrrepModel ℂ G) := fun h ↦
  let ⟨g, hg⟩ := exists_ne (1 : G)
  hg (h g fun m ↦ Fin.elim0 m)

/-- Squared Hilbert–Schmidt trace distance
`traceDistSq Δ g := ∑ m : Fin k, ((Δ m).dim - Re (χ_{Δ m}(g)))`. -/
noncomputable def traceDistSq {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) (g : G) : ℝ :=
  ∑ m : Fin k, (((Δ m).dim : ℝ) - RCLike.re ((Δ m).rep.toRepresentation.character g))

/-- Definitional unfolding of `TauCeti.IrrepModel.traceDistSq`. -/
theorem traceDistSq_def {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) :
    traceDistSq Δ = fun g ↦
      ∑ m : Fin k, (((Δ m).dim : ℝ) - RCLike.re ((Δ m).rep.toRepresentation.character g)) := rfl

/-- Pointwise evaluation formula for `TauCeti.IrrepModel.traceDistSq`. -/
@[grind =]
theorem traceDistSq_apply {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) (g : G) :
    traceDistSq Δ g =
      ∑ m : Fin k, (((Δ m).dim : ℝ) - RCLike.re ((Δ m).rep.toRepresentation.character g)) := rfl

/-- On an empty family `Fin 0 → IrrepModel ℂ G`, `traceDistSq` vanishes identically. -/
@[simp, grind =] theorem traceDistSq_empty (Δ : Fin 0 → IrrepModel ℂ G) (g : G) :
    traceDistSq Δ g = 0 := by simp [traceDistSq]

/-- Bi-invariant Hilbert–Schmidt trace distance `traceDist Δ g := √(traceDistSq Δ g)`. -/
noncomputable def traceDist {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) (g : G) : ℝ :=
  Real.sqrt (traceDistSq Δ g)

/-- Definitional unfolding of `TauCeti.IrrepModel.traceDist`. -/
theorem traceDist_def {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) :
    traceDist Δ = fun g ↦ Real.sqrt (traceDistSq Δ g) := rfl

/-- Pointwise evaluation formula for `TauCeti.IrrepModel.traceDist`. -/
@[grind =]
theorem traceDist_apply {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) (g : G) :
    traceDist Δ g = Real.sqrt (traceDistSq Δ g) := rfl

/-- On an empty family `Fin 0 → IrrepModel ℂ G`, `traceDist` vanishes identically. -/
@[simp, grind =] theorem traceDist_empty (Δ : Fin 0 → IrrepModel ℂ G) (g : G) :
    traceDist Δ g = 0 := by simp [traceDist]

/-- Bi-invariant trace pseudometric `traceMetricDist Δ x y := traceDist Δ (x⁻¹ * y)`. -/
noncomputable def traceMetricDist {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) (x y : G) : ℝ :=
  traceDist Δ (x⁻¹ * y)

/-- Definitional unfolding of `TauCeti.IrrepModel.traceMetricDist`. -/
theorem traceMetricDist_def {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) :
    traceMetricDist Δ = fun x y ↦ traceDist Δ (x⁻¹ * y) := rfl

/-- Pointwise evaluation formula for `TauCeti.IrrepModel.traceMetricDist`. -/
@[grind =]
theorem traceMetricDist_apply {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) (x y : G) :
    traceMetricDist Δ x y = traceDist Δ (x⁻¹ * y) := rfl

/-- Exact Hilbert–Schmidt displacement identity:
`traceDistSq Δ g = (1 / 2) * ∑ m, ∑ i, ‖(Δ m).rep g ((Δ m).basis i) - (Δ m).basis i‖ ^ 2`. -/
theorem traceDistSq_eq_half_sum_norm_sub_sq {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) (g : G) :
    traceDistSq Δ g =
      (1 / 2 : ℝ) * ∑ m : Fin k, ∑ i : Fin (Δ m).dim,
        ‖(Δ m).rep g ((Δ m).basis i) - (Δ m).basis i‖ ^ 2 := by
  rw [traceDistSq_apply, mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  have hdisp := (Δ m).isUnitary.sum_norm_apply_sub_self_sq_eq_two_finrank_sub_re (Δ m).basis g
  rw [finrank_euclideanSpace_fin] at hdisp
  linarith

/-- Hilbert–Schmidt square-root formula for `TauCeti.IrrepModel.traceDist`. -/
theorem traceDist_eq_inv_sqrt_two_mul_sqrt_sum {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) (g : G) :
    traceDist Δ g =
      (Real.sqrt 2)⁻¹ * Real.sqrt (∑ m : Fin k, ∑ i : Fin (Δ m).dim,
        ‖(Δ m).rep g ((Δ m).basis i) - (Δ m).basis i‖ ^ 2) := by
  rw [traceDist_apply, traceDistSq_eq_half_sum_norm_sub_sq, Real.sqrt_mul (by norm_num),
    Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]

/-- Nonnegativity of the squared Hilbert–Schmidt trace distance `traceDistSq Δ g`. -/
theorem traceDistSq_nonneg {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) (g : G) :
    0 ≤ traceDistSq Δ g := by
  rw [traceDistSq_eq_half_sum_norm_sub_sq]
  exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Nonnegativity of the Hilbert–Schmidt trace distance `traceDist Δ g`. -/
theorem traceDist_nonneg {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) (g : G) : 0 ≤ traceDist Δ g :=
  Real.sqrt_nonneg _

/-- The squared Hilbert–Schmidt trace distance vanishes at `1 : G`. -/
@[simp, grind =]
theorem traceDistSq_one {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) : traceDistSq Δ 1 = 0 := by
  rw [traceDistSq_eq_half_sum_norm_sub_sq]; simp

/-- The Hilbert–Schmidt trace distance vanishes at `1 : G`. -/
@[simp, grind =]
theorem traceDist_one {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) : traceDist Δ 1 = 0 := by
  rw [traceDist_apply, traceDistSq_one, Real.sqrt_zero]

/-- Inversion symmetry `traceDistSq Δ g⁻¹ = traceDistSq Δ g`. -/
@[simp, grind =]
theorem traceDistSq_inv {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) (g : G) :
    traceDistSq Δ g⁻¹ = traceDistSq Δ g := by
  refine sum_congr rfl fun m _ ↦ ?_
  have hinv := ContRepresentation.character_apply_inv (Δ m).rep (Δ m).continuous_rep
    (Δ m).isUnitary g
  have hcoe : ∀ x : G, ContRepresentation.character (Δ m).rep (Δ m).continuous_rep x =
      (Δ m).rep.toRepresentation.character x :=
    congrFun (ContRepresentation.coe_character (Δ m).rep (Δ m).continuous_rep)
  rw [hcoe g⁻¹, hcoe g] at hinv
  rw [hinv, RCLike.conj_re]

/-- Inversion symmetry `traceDist Δ g⁻¹ = traceDist Δ g`. -/
@[simp, grind =]
theorem traceDist_inv {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) (g : G) :
    traceDist Δ g⁻¹ = traceDist Δ g := by
  rw [traceDist_apply, traceDist_apply, traceDistSq_inv]

/-- Cyclic trace symmetry `traceDistSq Δ (g * h) = traceDistSq Δ (h * g)`. -/
theorem traceDistSq_mul_comm {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) (g h : G) :
    traceDistSq Δ (g * h) = traceDistSq Δ (h * g) :=
  sum_congr rfl fun m _ ↦ by rw [Representation.char_mul_comm]

/-- Cyclic trace symmetry `traceDist Δ (g * h) = traceDist Δ (h * g)`. -/
theorem traceDist_mul_comm {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) (g h : G) :
    traceDist Δ (g * h) = traceDist Δ (h * g) :=
  congrArg Real.sqrt (traceDistSq_mul_comm Δ g h)

/-- Conjugation invariance `traceDistSq Δ (h * g * h⁻¹) = traceDistSq Δ g`. -/
@[simp, grind =]
theorem traceDistSq_conj {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) (h g : G) :
    traceDistSq Δ (h * g * h⁻¹) = traceDistSq Δ g :=
  sum_congr rfl fun m _ ↦ by rw [Representation.char_conj]

/-- Conjugation invariance `traceDist Δ (h * g * h⁻¹) = traceDist Δ g`. -/
@[simp, grind =]
theorem traceDist_conj {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) (h g : G) :
    traceDist Δ (h * g * h⁻¹) = traceDist Δ g :=
  congrArg Real.sqrt (traceDistSq_conj Δ h g)

/-- Continuity of `traceDistSq Δ` on any group carrying a topology. -/
theorem continuous_traceDistSq {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) :
    Continuous (traceDistSq Δ) := by
  have hterm : ∀ m : Fin k, Continuous fun g : G ↦
      (((Δ m).dim : ℝ) - RCLike.re ((Δ m).rep.toRepresentation.character g)) := fun m ↦ by
    refine continuous_const.sub ?_
    have hcoe : (fun g : G ↦ (Δ m).rep.toRepresentation.character g) =
        ContRepresentation.character (Δ m).rep (Δ m).continuous_rep :=
      (ContRepresentation.coe_character (Δ m).rep (Δ m).continuous_rep).symm
    rw [show (fun g : G ↦ RCLike.re ((Δ m).rep.toRepresentation.character g)) =
        RCLike.re ∘ ContRepresentation.character (Δ m).rep (Δ m).continuous_rep by
      ext g; simp [← hcoe]]
    exact RCLike.continuous_re.comp
      (ContRepresentation.character (Δ m).rep (Δ m).continuous_rep).continuous_toFun
  rw [traceDistSq_def]
  fun_prop

/-- Continuity of `traceDist Δ` on any group carrying a topology. -/
theorem continuous_traceDist {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) : Continuous (traceDist Δ) :=
  Real.continuous_sqrt.comp (continuous_traceDistSq Δ)

/-- Subadditivity `traceDist Δ (g₁ * g₂) ≤ traceDist Δ g₁ + traceDist Δ g₂`. -/
theorem traceDist_mul_le {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) (g₁ g₂ : G) :
    traceDist Δ (g₁ * g₂) ≤ traceDist Δ g₁ + traceDist Δ g₂ := by
  let Ι := Σ m : Fin k, Fin (Δ m).dim
  let u : Ι → ℝ := fun p ↦ ‖(Δ p.1).rep g₁ ((Δ p.1).basis p.2) - (Δ p.1).basis p.2‖
  let v : Ι → ℝ := fun p ↦ ‖(Δ p.1).rep g₂ ((Δ p.1).basis p.2) - (Δ p.1).basis p.2‖
  have hpt (p : Ι) :
      ‖(Δ p.1).rep (g₁ * g₂) ((Δ p.1).basis p.2) - (Δ p.1).basis p.2‖ ≤ u p + v p := by
    let b := (Δ p.1).basis p.2
    have hsplit : (Δ p.1).rep (g₁ * g₂) b - b =
        (Δ p.1).rep g₁ ((Δ p.1).rep g₂ b - b) + ((Δ p.1).rep g₁ b - b) := by
      rw [map_mul, mul_apply_eq_comp, map_sub]
      abel
    calc ‖(Δ p.1).rep (g₁ * g₂) b - b‖
        ≤ ‖(Δ p.1).rep g₁ ((Δ p.1).rep g₂ b - b)‖ + ‖(Δ p.1).rep g₁ b - b‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ = v p + u p := by rw [(Δ p.1).isUnitary.norm_map]
      _ = u p + v p := add_comm _ _
  have hsigma (g : G) : (∑ m : Fin k, ∑ i : Fin (Δ m).dim,
      ‖(Δ m).rep g ((Δ m).basis i) - (Δ m).basis i‖ ^ 2) =
      ∑ p : Ι, ‖(Δ p.1).rep g ((Δ p.1).basis p.2) - (Δ p.1).basis p.2‖ ^ 2 :=
    (Fintype.sum_sigma (f := fun p : Ι ↦
      ‖(Δ p.1).rep g ((Δ p.1).basis p.2) - (Δ p.1).basis p.2‖ ^ 2)).symm
  have hsum_le : (∑ p : Ι, ‖(Δ p.1).rep (g₁ * g₂) ((Δ p.1).basis p.2) - (Δ p.1).basis p.2‖ ^ 2) ≤
      (Real.sqrt (∑ p : Ι, u p ^ 2) + Real.sqrt (∑ p : Ι, v p ^ 2)) ^ 2 := by
    calc (∑ p : Ι, ‖(Δ p.1).rep (g₁ * g₂) ((Δ p.1).basis p.2) - (Δ p.1).basis p.2‖ ^ 2)
        ≤ ∑ p : Ι, (u p + v p) ^ 2 :=
          sum_le_sum fun p _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hpt p) 2
      _ = (∑ p : Ι, u p ^ 2) + 2 * (∑ p : Ι, u p * v p) + ∑ p : Ι, v p ^ 2 := by
          have hexp : ∀ p : Ι, (u p + v p) ^ 2 = u p ^ 2 + 2 * (u p * v p) + v p ^ 2 :=
            fun _ ↦ by ring
          simp_rw [hexp, sum_add_distrib, ← mul_sum]
      _ ≤ (∑ p : Ι, u p ^ 2) + 2 * (Real.sqrt (∑ p : Ι, u p ^ 2) * Real.sqrt (∑ p : Ι, v p ^ 2)) +
            ∑ p : Ι, v p ^ 2 := by
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ u v
          have hnn : 0 ≤ ∑ p : Ι, u p * v p :=
            sum_nonneg fun p _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
          have hcs_sqrt : ∑ p : Ι, u p * v p ≤
              Real.sqrt (∑ p : Ι, u p ^ 2) * Real.sqrt (∑ p : Ι, v p ^ 2) := by
            rw [← Real.sqrt_mul (sum_nonneg fun _ _ ↦ sq_nonneg _), ← Real.sqrt_sq hnn]
            exact Real.sqrt_le_sqrt hcs
          linarith
      _ = (Real.sqrt (∑ p : Ι, u p ^ 2) + Real.sqrt (∑ p : Ι, v p ^ 2)) ^ 2 := by
          rw [add_sq, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _),
            Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
          ring
  rw [traceDist_eq_inv_sqrt_two_mul_sqrt_sum, traceDist_eq_inv_sqrt_two_mul_sqrt_sum,
    traceDist_eq_inv_sqrt_two_mul_sqrt_sum, hsigma, hsigma, hsigma, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg 2))
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  exact Real.sqrt_le_sqrt hsum_le

/-- Global upper bound `traceDist Δ g ≤ √(2 * ∑ m, (Δ m).dim)`. -/
theorem traceDist_le_sqrt_two_mul_sum_dim {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) (g : G) :
    traceDist Δ g ≤ Real.sqrt (2 * ∑ m : Fin k, ((Δ m).dim : ℝ)) := by
  refine Real.sqrt_le_sqrt ?_
  rw [traceDistSq_apply, mul_sum]
  refine sum_le_sum fun m _ ↦ ?_
  have hbd := ContRepresentation.norm_character_apply_le (Δ m).rep (Δ m).continuous_rep
    (Δ m).isUnitary g
  have hcoe : ContRepresentation.character (Δ m).rep (Δ m).continuous_rep g =
      (Δ m).rep.toRepresentation.character g :=
    congrFun (ContRepresentation.coe_character (Δ m).rep (Δ m).continuous_rep) g
  rw [hcoe, finrank_euclideanSpace_fin] at hbd
  have habs : |RCLike.re ((Δ m).rep.toRepresentation.character g)| ≤ (Δ m).dim :=
    (RCLike.abs_re_le_norm _).trans hbd
  linarith [(abs_le.mp habs).1]

/-- For a jointly faithful family `Δ`, `traceDistSq Δ g = 0 ↔ g = 1`. -/
theorem traceDistSq_eq_zero_iff {k : ℕ} {Δ : Fin k → IrrepModel ℂ G} (hΔ : IsJointlyFaithful Δ)
    (g : G) :
    traceDistSq Δ g = 0 ↔ g = 1 := by
  refine ⟨fun h0 ↦ hΔ g fun m ↦ ?_, fun hg ↦ hg ▸ traceDistSq_one Δ⟩
  rw [traceDistSq_eq_half_sum_norm_sub_sq, mul_eq_zero] at h0
  have hsum := h0.resolve_left (by norm_num)
  have hm := (sum_eq_zero_iff_of_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsum m
    (mem_univ m)
  have hi : ∀ i : Fin (Δ m).dim, (Δ m).rep g ((Δ m).basis i) = (Δ m).basis i := fun i ↦ by
    have hi0 := (sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hm i (mem_univ i)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hi0))
  refine ContinuousLinearMap.coe_injective ((Δ m).basis.toBasis.ext fun i ↦ ?_)
  simpa using hi i

/-- For a jointly faithful family `Δ`, `traceDist Δ g = 0 ↔ g = 1`. -/
theorem traceDist_eq_zero_iff {k : ℕ} {Δ : Fin k → IrrepModel ℂ G} (hΔ : IsJointlyFaithful Δ)
    (g : G) :
    traceDist Δ g = 0 ↔ g = 1 := by
  rw [traceDist_apply, Real.sqrt_eq_zero (traceDistSq_nonneg Δ g), traceDistSq_eq_zero_iff hΔ]

/-- Reflexivity `traceMetricDist Δ x x = 0`. -/
@[simp, grind =] theorem traceMetricDist_self {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) (x : G) :
    traceMetricDist Δ x x = 0 := by simp [traceMetricDist]

/-- Nonnegativity of `traceMetricDist Δ x y`. -/
theorem traceMetricDist_nonneg {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) (x y : G) :
    0 ≤ traceMetricDist Δ x y :=
  traceDist_nonneg Δ _

/-- Symmetry `traceMetricDist Δ x y = traceMetricDist Δ y x`. -/
theorem traceMetricDist_comm {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) (x y : G) :
    traceMetricDist Δ x y = traceMetricDist Δ y x := by
  rw [traceMetricDist_apply, ← traceDist_inv, mul_inv_rev, inv_inv, traceMetricDist_apply]

/-- Triangle inequality for `traceMetricDist Δ`. -/
theorem traceMetricDist_triangle {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) (x y z : G) :
    traceMetricDist Δ x z ≤ traceMetricDist Δ x y + traceMetricDist Δ y z := by
  rw [traceMetricDist_apply, traceMetricDist_apply, traceMetricDist_apply,
    show x⁻¹ * z = (x⁻¹ * y) * (y⁻¹ * z) by group]
  exact traceDist_mul_le Δ _ _

/-- Left-translation invariance `traceMetricDist Δ (g * x) (g * y) = traceMetricDist Δ x y`. -/
@[simp, grind =] theorem traceMetricDist_mul_left {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) (g x y : G) :
    traceMetricDist Δ (g * x) (g * y) = traceMetricDist Δ x y := by
  simp [traceMetricDist, mul_assoc]

/-- Right-translation invariance `traceMetricDist Δ (x * g) (y * g) = traceMetricDist Δ x y`. -/
@[simp, grind =]
theorem traceMetricDist_mul_right {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) (g x y : G) :
    traceMetricDist Δ (x * g) (y * g) = traceMetricDist Δ x y := by
  rw [traceMetricDist_apply, mul_inv_rev, show g⁻¹ * x⁻¹ * (y * g) = g⁻¹ * (x⁻¹ * y) * (g⁻¹)⁻¹ by
    group, traceDist_conj, traceMetricDist_apply]

/-- Inversion invariance `traceMetricDist Δ x⁻¹ y⁻¹ = traceMetricDist Δ x y`. -/
@[simp, grind =] theorem traceMetricDist_inv {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) (x y : G) :
    traceMetricDist Δ x⁻¹ y⁻¹ = traceMetricDist Δ x y := by
  rw [traceMetricDist_apply, inv_inv, traceDist_mul_comm, ← traceMetricDist_apply,
    traceMetricDist_comm]

/-- Under `IsJointlyFaithful Δ`, `traceMetricDist Δ x y = 0 ↔ x = y`. -/
theorem traceMetricDist_eq_zero_iff {k : ℕ} {Δ : Fin k → IrrepModel ℂ G} (hΔ : IsJointlyFaithful Δ)
    (x y : G) :
    traceMetricDist Δ x y = 0 ↔ x = y := by
  rw [traceMetricDist_apply, traceDist_eq_zero_iff hΔ, inv_mul_eq_one]

/-- Joint continuity of `traceMetricDist Δ` on a topological group. -/
theorem continuous_traceMetricDist [IsTopologicalGroup G] {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) :
    Continuous fun p : G × G ↦ traceMetricDist Δ p.1 p.2 :=
  (continuous_traceDist Δ).comp (continuous_fst.inv.mul continuous_snd)

/-- Openness of open `traceMetricDist Δ` balls on a topological group. -/
theorem isOpen_ball_traceMetricDist [IsTopologicalGroup G] {k : ℕ} (Δ : Fin k → IrrepModel ℂ G)
    (x : G) (r : ℝ) :
    IsOpen {y : G | traceMetricDist Δ x y < r} :=
  isOpen_Iio.preimage ((continuous_traceDist Δ).comp (continuous_const.inv.mul continuous_id))

/-- Left-invariant measure of a `traceMetricDist Δ` ball equals the measure of the identity ball. -/
theorem measure_ball_traceMetricDist_eq [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant] {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) (x : G) (r : ℝ) :
    μ {y : G | traceMetricDist Δ x y < r} = μ {g : G | traceDist Δ g < r} := by
  have hpre : {y : G | traceMetricDist Δ x y < r} =
      (fun y : G ↦ x⁻¹ * y) ⁻¹' {g : G | traceDist Δ g < r} := rfl
  rw [hpre, measure_preimage_mul μ x⁻¹]

end Basic

end IrrepModel

section CompactExistence

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Point separation by irreducible unitary models: on a compact Hausdorff topological group `G`,
every `g₀ ≠ 1` admits `M : TauCeti.IrrepModel ℂ G` with `M.rep g₀ ≠ 1`. -/
theorem exists_irrepModel_apply_ne_one [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    {g₀ : G} (hg₀ : g₀ ≠ 1) :
    ∃ M : IrrepModel ℂ G, M.rep g₀ ≠ 1 := by
  obtain ⟨n, π₀, hπ₀, hne₀⟩ := exists_contRepresentation_apply_ne (𝕜 := ℂ) g₀ 1 hg₀
  rw [map_one] at hne₀
  obtain ⟨e, hu₁⟩ := ContRepresentation.exists_isUnitary_congr π₀ hπ₀
  set π₁ := ContinuousLinearEquiv.congr e π₀
  have hπ₁ : Continuous π₁ := e.continuous_congr hπ₀
  have hne₁ : π₁ g₀ ≠ 1 := fun h1 ↦ hne₀ <| ContinuousLinearMap.ext fun v ↦ by
    have hv := ContinuousLinearMap.ext_iff.mp h1 (e v)
    simpa [π₁, ContinuousLinearEquiv.congr_apply] using congrArg e.symm hv
  obtain ⟨r, U, hirr, -, hint, -⟩ := hu₁.exists_orthogonal_irreducible_decomposition
  have hex : ∃ i : Fin r, ∃ w ∈ (U i).toSubmodule, π₁ g₀ w ≠ w := by
    by_contra! hall
    apply hne₁
    refine ContinuousLinearMap.ext fun v ↦ ?_
    let S : Submodule ℂ (EuclideanSpace ℂ (Fin n)) :=
      LinearMap.eqLocus (π₁ g₀).toLinearMap LinearMap.id
    have htop : (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin n))) ≤ S :=
      hint.submodule_iSup_eq_top ▸ iSup_le fun i x hx ↦ hall i x hx
    exact htop Submodule.mem_top
  obtain ⟨i, w, hw, hne_w⟩ := hex
  let W := (U i).toSubmodule
  have hW : ∀ g, ∀ y ∈ W, π₁ g y ∈ W := fun g y hy ↦ (U i).apply_mem_toSubmodule g hy
  let πW := ContRepresentation.subrepresentation π₁ W hW
  have hπW : Continuous πW := ContRepresentation.continuous_subrepresentation hπ₁
  have huW : ContRepresentation.IsUnitary πW := hu₁.subrepresentation hW
  have hirrW : πW.toRepresentation.IsIrreducible := by
    rw [Subrepresentation.toRepresentation_subrepresentation_toSubmodule]
    exact hirr i
  let b := (stdOrthonormalBasis ℂ W).repr
  let M : IrrepModel ℂ G :=
    { dim := Module.finrank ℂ W
      rep := ContinuousLinearEquiv.congr b.toContinuousLinearEquiv πW
      continuous_rep := b.toContinuousLinearEquiv.continuous_congr hπW
      isUnitary := huW.congr b
      isIrreducible := b.toContinuousLinearEquiv.isIrreducible_congr hirrW }
  refine ⟨M, fun h1 ↦ hne_w ?_⟩
  have hv := ContinuousLinearMap.ext_iff.mp h1 (b ⟨w, hw⟩)
  have hv' : πW g₀ ⟨w, hw⟩ = ⟨w, hw⟩ := by
    simpa [M, ContinuousLinearEquiv.congr_apply] using congrArg b.symm hv
  simpa only [πW, ContRepresentation.coe_subrepresentation_apply] using congrArg Subtype.val hv'

namespace IrrepModel

/-- Every compact Hausdorff topological group without small subgroups admits a finite jointly
faithful family `Δ : Fin k → TauCeti.IrrepModel ℂ G`. -/
theorem exists_isJointlyFaithful_of_hasNoSmallSubgroups [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] (hnss : TopologicalGroup.HasNoSmallSubgroups G) :
    ∃ (k : ℕ) (Δ : Fin k → IrrepModel ℂ G), IsJointlyFaithful Δ := by
  classical
  obtain ⟨U', hU'_nhds, hU'_sub⟩ := hnss
  obtain ⟨U, hUU', hU_open, h1U⟩ := mem_nhds_iff.mp hU'_nhds
  have hK_comp : IsCompact Uᶜ := hU_open.isClosed_compl.isCompact
  have hex : ∀ x : ↥(Uᶜ), ∃ M : IrrepModel ℂ G, M.rep x.val ≠ 1 := fun ⟨x, hx⟩ ↦
    exists_irrepModel_apply_ne_one (fun hx1 : x = 1 ↦ hx (hx1 ▸ h1U))
  choose MX hMX_ne using hex
  let V : ↥(Uᶜ) → Set G := fun x ↦ {g : G | (MX x).rep g ≠ 1}
  have hV_open : ∀ x : ↥(Uᶜ), IsOpen (V x) := fun x ↦
    isOpen_compl_singleton.preimage (MX x).continuous_rep
  have hcov : Uᶜ ⊆ ⋃ x : ↥(Uᶜ), V x := fun g hg ↦ Set.mem_iUnion.mpr ⟨⟨g, hg⟩, hMX_ne ⟨g, hg⟩⟩
  obtain ⟨S, hScov⟩ := hK_comp.elim_finite_subcover V hV_open hcov
  let e := S.equivFin
  let Δ : Fin S.card → IrrepModel ℂ G := fun m ↦ MX (e.symm m).val
  refine ⟨S.card, Δ, fun g hg ↦ ?_⟩
  let H : Subgroup G := ⨅ m : Fin S.card, (Δ m).rep.toMonoidHom.ker
  have hHU' : (H : Set G) ⊆ U' := fun x hxH ↦ hUU' (by
    by_contra hxU
    obtain ⟨y, hyS, hxy⟩ := Set.mem_iUnion₂.mp (hScov hxU)
    have hm : (Δ (e ⟨y, hyS⟩)).rep x = 1 :=
      MonoidHom.mem_ker.mp (Subgroup.mem_iInf.mp hxH (e ⟨y, hyS⟩))
    have hyeq : (e.symm (e ⟨y, hyS⟩)).val = y :=
      congrArg Subtype.val (e.symm_apply_apply ⟨y, hyS⟩)
    exact (hyeq ▸ hxy) hm)
  have hgH : g ∈ H := Subgroup.mem_iInf.mpr fun m ↦ MonoidHom.mem_ker.mpr (hg m)
  rwa [hU'_sub H hHU', Subgroup.mem_bot] at hgH

/-- Any compact topological group admitting a finite jointly faithful family of irreducible unitary
representations is second-countable. -/
theorem secondCountableTopology_of_isJointlyFaithful [CompactSpace G] {k : ℕ}
    {Δ : Fin k → IrrepModel ℂ G} (hΔ : IsJointlyFaithful Δ) :
    SecondCountableTopology G := by
  let Φ : G → ∀ m : Fin k, Fin (Δ m).dim → Fin (Δ m).dim → ℂ :=
    fun g m i j ↦ ⟪(Δ m).basis i, (Δ m).rep g ((Δ m).basis j)⟫_ℂ
  have hcont : Continuous Φ := continuous_pi fun m ↦ continuous_pi fun i ↦ continuous_pi fun j ↦
    continuous_const.inner ((ContinuousLinearMap.apply ℂ _ ((Δ m).basis j)).continuous.comp
      (Δ m).continuous_rep)
  have hinj : Function.Injective Φ := fun g₁ g₂ heq ↦ inv_mul_eq_one.mp <| hΔ (g₁⁻¹ * g₂) fun m ↦ by
    have hm_eq : (Δ m).rep g₁ = (Δ m).rep g₂ := by
      refine ContinuousLinearMap.coe_injective ((Δ m).basis.toBasis.ext fun j ↦ ?_)
      refine ext_inner_left ℂ fun w ↦ ?_
      rw [← (Δ m).basis.sum_repr w]
      simp only [sum_inner, inner_smul_left, OrthonormalBasis.coe_toBasis,
        ContinuousLinearMap.coe_coe]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hij : Φ g₁ m i j = Φ g₂ m i j := congrFun (congrFun (congrFun heq m) i) j
      dsimp only [Φ] at hij
      rw [hij]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hv := ContinuousLinearMap.ext_iff.mp hm_eq v
    have hinv : (Δ m).rep g₁⁻¹ ((Δ m).rep g₂ v) = (Δ m).rep g₁⁻¹ ((Δ m).rep g₁ v) := by rw [hv]
    simpa only [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      inv_mul_cancel, map_one] using hinv
  exact (hcont.isClosedEmbedding hinj).isEmbedding.secondCountableTopology

/-- Every compact Hausdorff topological group without small subgroups is second-countable. -/
theorem secondCountableTopology_of_hasNoSmallSubgroups [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] (hnss : TopologicalGroup.HasNoSmallSubgroups G) :
    SecondCountableTopology G := by
  obtain ⟨_, _, hΔ⟩ := exists_isJointlyFaithful_of_hasNoSmallSubgroups hnss
  exact secondCountableTopology_of_isJointlyFaithful hΔ

/-- Every compact Hausdorff smooth Lie group admits a finite jointly faithful family
`Δ : Fin k → TauCeti.IrrepModel ℂ G`. -/
theorem exists_isJointlyFaithful_of_lieGroup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E G] [CompactSpace G] [T2Space G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    ∃ (k : ℕ) (Δ : Fin k → IrrepModel ℂ G), IsJointlyFaithful Δ := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  exact exists_isJointlyFaithful_of_hasNoSmallSubgroups
    (LieGroup.hasNoSmallSubgroups_top (I := 𝓘(ℝ, E)) G)

/-- On a compact topological group `G`, a jointly faithful family `Δ` induces the exact ambient
topology via `TauCeti.IrrepModel.traceMetricDist`. -/
theorem isOpen_iff_traceMetricDist [IsTopologicalGroup G] [CompactSpace G] {k : ℕ}
    {Δ : Fin k → IrrepModel ℂ G} (hΔ : IsJointlyFaithful Δ) (U : Set G) :
    IsOpen U ↔ ∀ x ∈ U, ∃ r > 0, {y : G | traceMetricDist Δ x y < r} ⊆ U := by
  refine ⟨fun hU x hx ↦ ?_, fun hopen ↦ ?_⟩
  · have hK : IsCompact Uᶜ := hU.isClosed_compl.isCompact
    by_cases hne : Uᶜ.Nonempty
    · have hcont : Continuous fun y : G ↦ traceMetricDist Δ x y :=
        (continuous_traceDist Δ).comp (continuous_const.mul continuous_id)
      obtain ⟨ym, hym_mem, hym_le⟩ := hK.exists_isMinOn hne hcont.continuousOn
      have hxy : x ≠ ym := fun heq ↦ hym_mem (heq ▸ hx)
      have hr_pos : 0 < traceMetricDist Δ x ym :=
        lt_of_le_of_ne (traceMetricDist_nonneg Δ x ym)
          (Ne.symm ((traceMetricDist_eq_zero_iff hΔ x ym).not.mpr hxy))
      refine ⟨traceMetricDist Δ x ym, hr_pos, fun y hy ↦ by_contra fun hyU ↦ ?_⟩
      have hlt : traceMetricDist Δ x y < traceMetricDist Δ x ym := hy
      have hle : traceMetricDist Δ x ym ≤ traceMetricDist Δ x y := isMinOn_iff.mp hym_le y hyU
      linarith
    · exact ⟨1, zero_lt_one, fun y _ ↦ by by_contra hyU; exact hne ⟨y, hyU⟩⟩
  · rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨r, hr_pos, hsub⟩ := hopen x hx
    exact ⟨{y : G | traceMetricDist Δ x y < r}, hsub, isOpen_ball_traceMetricDist Δ x r,
      by simp [hr_pos]⟩

/-- Canonical `MetricSpace G` structure induced by a jointly faithful family `Δ` on a compact
topological group `G`, sharing the exact ambient topology. -/
@[instance_reducible]
noncomputable def traceMetricSpace [IsTopologicalGroup G] [CompactSpace G] {k : ℕ}
    {Δ : Fin k → IrrepModel ℂ G} (hΔ : IsJointlyFaithful Δ) : MetricSpace G :=
  MetricSpace.ofDistTopology (traceMetricDist Δ) (traceMetricDist_self Δ) (traceMetricDist_comm Δ)
    (traceMetricDist_triangle Δ) (isOpen_iff_traceMetricDist hΔ)
    fun x y ↦ (traceMetricDist_eq_zero_iff hΔ x y).mp

/-- Distance in `traceMetricSpace hΔ` coincides definitionally with `traceMetricDist Δ`. -/
theorem dist_traceMetricSpace [IsTopologicalGroup G] [CompactSpace G] {k : ℕ}
    {Δ : Fin k → IrrepModel ℂ G} (hΔ : IsJointlyFaithful Δ) (x y : G) :
    @Dist.dist G (traceMetricSpace hΔ).toDist x y = traceMetricDist Δ x y := rfl

/-- The topology of `traceMetricSpace hΔ` coincides definitionally with the ambient topology. -/
theorem toTopologicalSpace_traceMetricSpace [IsTopologicalGroup G] [CompactSpace G] {k : ℕ}
    {Δ : Fin k → IrrepModel ℂ G} (hΔ : IsJointlyFaithful Δ) :
    (traceMetricSpace hΔ).toUniformSpace.toTopologicalSpace = ‹TopologicalSpace G› := rfl

end IrrepModel

end CompactExistence

end TauCeti

end JointlyFaithfulTraceMetric
