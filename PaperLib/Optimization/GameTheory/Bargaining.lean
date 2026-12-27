module

public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Nash Bargaining Theory, Axiomatic Characterization, and Transferable-Utility Core

This module develops multi-player Nash bargaining theory, Nash's 1950 axiomatic characterization,
transferable-utility simplex bargaining, and cooperative transferable-utility core theory over `ℝ`
for player index types `ι`:

- **General Nash bargaining problems and the Nash product**: `individuallyRationalSet`,
  coordinatewise affine utility transformations `posAffine`, strong Pareto optimality
  `IsParetoOptimalOn` (with order-dual equivalence to `Multiobjective.IsEfficient`), the
  finite-player Nash product `nashProduct`, `IsNashBargainingSol`, `IsBargainingProblem`, and the
  canonical selector `nashBargainingSol`.
- **Existence, uniqueness, Nash's four axioms, and Nash's characterization theorem**: existence on
  compact feasible sets, strict positivity of equilibrium gains under Slater's condition,
  uniqueness on convex feasible sets via coordinatewise strict two-point AM-GM
  (`existsUnique_isNashBargainingSol`), verification of strong Pareto optimality, permutation and
  swap symmetry, positive affine covariance, and IIA (`IsNashBargainingSol.isParetoOptimalOn`,
  `IsNashBargainingSol.perm`, `IsNashBargainingSol.eq_of_swap_invariant`,
  `isNashBargainingSol_posAffine_iff`, `IsNashBargainingSol.of_subset`), and Nash's
  characterization theorem (`nash_bargaining_characterization`,
  `nash_bargaining_characterization_iff`).
- **Transferable-utility simplex bargaining and equal-surplus division**: `tuBargainingSet` and
  `equalSurplusAlloc`, unconditional convexity and compactness (`convex_tuBargainingSet`,
  `isCompact_tuBargainingSet`), exact Pareto frontier (`isParetoOptimalOn_tuBargainingSet_iff`,
  `isParetoOptimalOn_equalSurplusAlloc`), closed-form Nash bargaining characterization for all
  `∑ j, d j ≤ p` (`isNashBargainingSol_tuBargainingSet_iff`), permutation equivariance,
  common-scale affine covariance, and subset IIA.
- **Cooperative transferable-utility core and standalone-coalition games**: `InCore` (with
  convexity, compactness, individual rationality, and Pareto optimality),
  `standaloneCoalitionGame`, core membership of `equalSurplusAlloc`
  (`inCore_standaloneCoalitionGame_equalSurplusAlloc`), and exact core and nonemptiness
  characterizations on `[Nontrivial ι]` (`inCore_standaloneCoalitionGame_iff`,
  `exists_inCore_standaloneCoalitionGame_iff`).
- **Explicit finite-player benchmarks and sharpness counterexamples**: concrete `Fin 2`, `Fin 1`,
  and `Fin 3` witnesses separating `InCore` and `IsParetoOptimalOn` from `IsNashBargainingSol` and
  demonstrating the sharpness of budget feasibility, convexity, strict individual rationality,
  `[Nontrivial ι]`, and standalone coalitional structure.

## Main declarations

- `GameTheory.individuallyRationalSet`, `GameTheory.posAffine`, `GameTheory.nashProduct`,
  `GameTheory.IsParetoOptimalOn`, `GameTheory.isParetoOptimalOn_iff_isEfficient_dual`,
  `GameTheory.IsNashBargainingSol`, `GameTheory.IsBargainingProblem`,
  `GameTheory.nashBargainingSol`.
- `GameTheory.Convex.individuallyRationalSet`, `GameTheory.IsCompact.individuallyRationalSet`,
  `GameTheory.nashProduct_comp_equiv`, `GameTheory.nashProduct_posAffine`,
  `GameTheory.existsUnique_isNashBargainingSol`, `GameTheory.IsNashBargainingSol.isParetoOptimalOn`,
  `GameTheory.IsNashBargainingSol.perm`, `GameTheory.IsNashBargainingSol.eq_of_swap_invariant`,
  `GameTheory.isNashBargainingSol_posAffine_iff`, `GameTheory.IsNashBargainingSol.of_subset`,
  `GameTheory.nash_bargaining_characterization`, `GameTheory.nash_bargaining_characterization_iff`.
- `GameTheory.tuBargainingSet`, `GameTheory.equalSurplusAlloc`,
  `GameTheory.nonempty_tuBargainingSet_iff`, `GameTheory.convex_tuBargainingSet`,
  `GameTheory.isCompact_tuBargainingSet`, `GameTheory.isParetoOptimalOn_equalSurplusAlloc`,
  `GameTheory.isNashBargainingSol_tuBargainingSet_iff`, `GameTheory.equalSurplusAlloc_comp_perm`,
  `GameTheory.equalSurplusAlloc_affine`.
- `GameTheory.InCore`, `GameTheory.convex_setOf_inCore`, `GameTheory.isCompact_setOf_inCore`,
  `GameTheory.standaloneCoalitionGame`,
  `GameTheory.inCore_standaloneCoalitionGame_equalSurplusAlloc`,
  `GameTheory.inCore_standaloneCoalitionGame_iff`,
  `GameTheory.exists_inCore_standaloneCoalitionGame_iff`.
-/

@[expose] public section

namespace GameTheory

private lemma convex_le {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x ≤ c) (hy : y ≤ c) : a * x + b * y ≤ c := by
  linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
    show a * c + b * c = c by linear_combination c * hab]

private lemma le_convex {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : c ≤ x) (hy : c ≤ y) : c ≤ a * x + b * y := by
  linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
    show a * c + b * c = c by linear_combination c * hab]

/-! ### 1. General bargaining problems, Pareto optimality, and the Nash product -/

section GeneralPlayerType

variable {ι : Type*}

/-- The individually rational feasible set `{x ∈ S | ∀ i, d i ≤ x i}` of payoff profiles in `S`
giving every player at least their disagreement payoff `d i`. -/
def individuallyRationalSet (S : Set (ι → ℝ)) (d : ι → ℝ) : Set (ι → ℝ) :=
  {x ∈ S | ∀ i, d i ≤ x i}

/-- Definitional equality for `GameTheory.individuallyRationalSet`. -/
theorem individuallyRationalSet_def (S : Set (ι → ℝ)) (d : ι → ℝ) :
    individuallyRationalSet S d = {x ∈ S | ∀ i, d i ≤ x i} := rfl

/-- Membership characterization for `individuallyRationalSet`. -/
@[simp, grind =]
theorem mem_individuallyRationalSet_iff {S : Set (ι → ℝ)} {d x : ι → ℝ} :
    x ∈ individuallyRationalSet S d ↔ x ∈ S ∧ ∀ i, d i ≤ x i := Iff.rfl

/-- Every individually rational point belongs to the ambient feasible set `S`. -/
theorem individuallyRationalSet_subset (S : Set (ι → ℝ)) (d : ι → ℝ) :
    individuallyRationalSet S d ⊆ S := fun _ hx ↦ hx.1

/-- Monotonicity of `individuallyRationalSet` in the feasible set `S`. -/
theorem individuallyRationalSet_mono_left {S T : Set (ι → ℝ)} (hST : S ⊆ T) (d : ι → ℝ) :
    individuallyRationalSet S d ⊆ individuallyRationalSet T d :=
  fun _ hx ↦ ⟨hST hx.1, hx.2⟩

/-- Convexity of `S` is preserved upon intersecting with the individual rationality orthant. -/
theorem Convex.individuallyRationalSet {S : Set (ι → ℝ)} (hS : Convex ℝ S) (d : ι → ℝ) :
    Convex ℝ (individuallyRationalSet S d) :=
  fun _ hx _ hy _ _ ha hb hab ↦
    ⟨hS hx.1 hy.1 ha hb hab, fun i ↦ le_convex ha hb hab (hx.2 i) (hy.2 i)⟩

/-- Compactness of `S` in `ι → ℝ` is preserved by `individuallyRationalSet`. -/
theorem IsCompact.individuallyRationalSet {S : Set (ι → ℝ)} (hS : IsCompact S) (d : ι → ℝ) :
    IsCompact (individuallyRationalSet S d) := by
  change IsCompact (S ∩ {x : ι → ℝ | ∀ i, d i ≤ x i})
  refine hS.inter_right ?_
  simpa only [Set.ofPred_forall] using
    isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)

/-- Coordinatewise affine utility transformation `x ↦ (i ↦ α i * x i + β i)`. -/
def posAffine (α β x : ι → ℝ) (i : ι) : ℝ := α i * x i + β i

/-- Definitional equality for `GameTheory.posAffine`. -/
theorem posAffine_def (α β x : ι → ℝ) : posAffine α β x = fun i ↦ α i * x i + β i := rfl

/-- Coordinatewise evaluation of `posAffine`. -/
@[simp, grind =]
theorem posAffine_apply (α β x : ι → ℝ) (i : ι) : posAffine α β x i = α i * x i + β i := rfl

/-- Left inverse identity for `posAffine` when `∀ i, α i ≠ 0`. -/
theorem posAffine_inv_left {α : ι → ℝ} (hα : ∀ i, α i ≠ 0) (β x : ι → ℝ) :
    posAffine (fun i ↦ (α i)⁻¹) (fun i ↦ -(α i)⁻¹ * β i) (posAffine α β x) = x := by
  ext i; simp only [posAffine_apply]; have := hα i; field_simp; ring

/-- Right inverse identity for `posAffine` when `∀ i, α i ≠ 0`. -/
theorem posAffine_inv_right {α : ι → ℝ} (hα : ∀ i, α i ≠ 0) (β y : ι → ℝ) :
    posAffine α β (posAffine (fun i ↦ (α i)⁻¹) (fun i ↦ -(α i)⁻¹ * β i) y) = y := by
  ext i; simp only [posAffine_apply]; have := hα i; field_simp; ring

/-- Injectivity of `posAffine α β` when `∀ i, α i ≠ 0`. -/
theorem posAffine_injective {α : ι → ℝ} (hα : ∀ i, α i ≠ 0) (β : ι → ℝ) :
    Function.Injective (posAffine α β) := fun x y hxy ↦ by
  rw [← posAffine_inv_left hα β x, ← posAffine_inv_left hα β y, hxy]

/-- Continuity of `posAffine α β` in the product topology on `ι → ℝ`. -/
theorem continuous_posAffine (α β : ι → ℝ) : Continuous (posAffine α β) :=
  continuous_pi fun i ↦ (continuous_const.mul (continuous_apply i)).add continuous_const

/-- Images of convex sets under `posAffine α β` are convex. -/
theorem Convex.image_posAffine {S : Set (ι → ℝ)} (hS : Convex ℝ S) (α β : ι → ℝ) :
    Convex ℝ (posAffine α β '' S) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨a • x + b • y, hS hx hy ha hb hab, ?_⟩
  ext i
  simp only [posAffine_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -β i * hab

/-- Images of compact sets under `posAffine α β` are compact. -/
theorem IsCompact.image_posAffine {S : Set (ι → ℝ)} (hS : IsCompact S) (α β : ι → ℝ) :
    IsCompact (posAffine α β '' S) :=
  hS.image (continuous_posAffine α β)

/-- Strong Pareto optimality (utility-maximization order) on `S : Set (ι → ℝ)`: `x ∈ S` and any
`y ∈ S` satisfying `∀ i, x i ≤ y i` must equal `x`. -/
def IsParetoOptimalOn (S : Set (ι → ℝ)) (x : ι → ℝ) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, (∀ i, x i ≤ y i) → y = x

/-- Definitional equality for `GameTheory.IsParetoOptimalOn`. -/
theorem isParetoOptimalOn_def (S : Set (ι → ℝ)) (x : ι → ℝ) :
    IsParetoOptimalOn S x = (x ∈ S ∧ ∀ y ∈ S, (∀ i, x i ≤ y i) → y = x) := rfl

/-- Logical characterization of `IsParetoOptimalOn`. -/
@[simp, grind =]
theorem isParetoOptimalOn_iff {S : Set (ι → ℝ)} {x : ι → ℝ} :
    IsParetoOptimalOn S x ↔ x ∈ S ∧ ∀ y ∈ S, (∀ i, x i ≤ y i) → y = x := Iff.rfl

/-- Feasibility projection for `IsParetoOptimalOn`. -/
theorem IsParetoOptimalOn.mem {S : Set (ι → ℝ)} {x : ι → ℝ} (h : IsParetoOptimalOn S x) : x ∈ S :=
  h.1

/-- Equality consequence of coordinatewise dominance at a strongly Pareto-optimal profile. -/
theorem IsParetoOptimalOn.eq_of_le {S : Set (ι → ℝ)} {x y : ι → ℝ} (h : IsParetoOptimalOn S x)
    (hy : y ∈ S) (hle : ∀ i, x i ≤ y i) : y = x := h.2 y hy hle

/-- Restriction of `IsParetoOptimalOn` to a subset `T ⊆ S` containing `x`. -/
theorem IsParetoOptimalOn.of_subset {S T : Set (ι → ℝ)} {x : ι → ℝ} (hS : IsParetoOptimalOn S x)
    (hTS : T ⊆ S) (hxT : x ∈ T) : IsParetoOptimalOn T x :=
  ⟨hxT, fun _ hy hle ↦ hS.eq_of_le (hTS hy) hle⟩

/-- Bridge equating maximization-based `IsParetoOptimalOn` on `S : Set (ι → ℝ)` with
minimization-based `Multiobjective.IsEfficient` under coordinatewise `OrderDual.toDual`. -/
theorem isParetoOptimalOn_iff_isEfficient_dual {S : Set (ι → ℝ)} {x : ι → ℝ} :
    IsParetoOptimalOn S x ↔
      Multiobjective.IsEfficient S (fun y i ↦ OrderDual.toDual (y i)) x := by
  rw [Multiobjective.isEfficient_iff_eq_of_le, isParetoOptimalOn_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ ⟨fun h hle ↦ ?_, fun h hle ↦ ?_⟩
  · ext i; exact congrFun (h fun j ↦ OrderDual.toDual_le_toDual.mp (hle j)) i
  · ext i; exact OrderDual.toDual.injective
      (congrFun (h fun j ↦ OrderDual.toDual_le_toDual.mpr (hle j)) i)

/-- `(S, d)` is a regular Nash bargaining problem if `S` is compact and convex over `ℝ` and admits
a strictly individually rational point `x₀ ∈ S` satisfying `∀ i, d i < x₀ i`. -/
def IsBargainingProblem (S : Set (ι → ℝ)) (d : ι → ℝ) : Prop :=
  IsCompact S ∧ Convex ℝ S ∧ ∃ x₀ ∈ S, ∀ i, d i < x₀ i

/-- Definitional equality for `GameTheory.IsBargainingProblem`. -/
theorem isBargainingProblem_def (S : Set (ι → ℝ)) (d : ι → ℝ) :
    IsBargainingProblem S d = (IsCompact S ∧ Convex ℝ S ∧ ∃ x₀ ∈ S, ∀ i, d i < x₀ i) := rfl

/-- Logical characterization of `IsBargainingProblem`. -/
@[simp, grind =]
theorem isBargainingProblem_iff {S : Set (ι → ℝ)} {d : ι → ℝ} :
    IsBargainingProblem S d ↔ IsCompact S ∧ Convex ℝ S ∧ ∃ x₀ ∈ S, ∀ i, d i < x₀ i := Iff.rfl

/-- Compactness projection for `IsBargainingProblem`. -/
theorem IsBargainingProblem.isCompact {S : Set (ι → ℝ)} {d : ι → ℝ} (h : IsBargainingProblem S d) :
    IsCompact S := h.1

/-- Convexity projection for `IsBargainingProblem`. -/
theorem IsBargainingProblem.convex {S : Set (ι → ℝ)} {d : ι → ℝ} (h : IsBargainingProblem S d) :
    Convex ℝ S := h.2.1

/-- Strict individual rationality witness projection for `IsBargainingProblem`. -/
theorem IsBargainingProblem.exists_strict {S : Set (ι → ℝ)} {d : ι → ℝ}
    (h : IsBargainingProblem S d) : ∃ x₀ ∈ S, ∀ i, d i < x₀ i := h.2.2

/-- Preservation of `IsBargainingProblem` under positive affine maps (`∀ i, 0 < α i`). -/
theorem IsBargainingProblem.image_posAffine {S : Set (ι → ℝ)} {d α : ι → ℝ}
    (h : IsBargainingProblem S d) (hα : ∀ i, 0 < α i) (β : ι → ℝ) :
    IsBargainingProblem (posAffine α β '' S) (posAffine α β d) := by
  obtain ⟨x₀, hx₀S, hx₀⟩ := h.exists_strict
  refine ⟨IsCompact.image_posAffine h.isCompact α β, Convex.image_posAffine h.convex α β,
    posAffine α β x₀, ⟨x₀, hx₀S, rfl⟩, fun i ↦ ?_⟩
  simp only [posAffine_apply]
  linarith [mul_lt_mul_of_pos_left (hx₀ i) (hα i)]

/-- Equivalence of `IsBargainingProblem` under positive affine maps (`∀ i, 0 < α i`). -/
theorem isBargainingProblem_posAffine_iff {S : Set (ι → ℝ)} {d α β : ι → ℝ}
    (hα : ∀ i, 0 < α i) :
    IsBargainingProblem (posAffine α β '' S) (posAffine α β d) ↔ IsBargainingProblem S d := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_posAffine hα β⟩
  have hα_ne : ∀ i, α i ≠ 0 := fun i ↦ (hα i).ne'
  have himg : posAffine (fun i ↦ (α i)⁻¹) (fun i ↦ -(α i)⁻¹ * β i) '' (posAffine α β '' S) = S := by
    ext x; constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rwa [posAffine_inv_left hα_ne]
    · exact fun hx ↦ ⟨posAffine α β x, ⟨x, hx, rfl⟩, posAffine_inv_left hα_ne β x⟩
  simpa only [himg, posAffine_inv_left hα_ne β d] using
    h.image_posAffine (fun i ↦ inv_pos.mpr (hα i)) (fun i ↦ -(α i)⁻¹ * β i)

/-- Elementary inductive quadratic lower bound for finite products of linear factors: for any
finite subset `s : Finset ι` and `u : ι → ℝ`, there exists `K ≥ 0` such that whenever `t ∈ [0, 1]`
and `∀ i ∈ s, 0 ≤ 1 + t * u i`, one has
`1 + t * (∑ i ∈ s, u i) - K * t ^ 2 ≤ ∏ i ∈ s, (1 + t * u i)`. -/
theorem exists_quad_lower_bound_prod_one_add (s : Finset ι) (u : ι → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (∀ i ∈ s, 0 ≤ 1 + t * u i) →
      1 + t * (∑ i ∈ s, u i) - K * t ^ 2 ≤ ∏ i ∈ s, (1 + t * u i) := by
  induction s using Finset.cons_induction with
  | empty =>
    refine ⟨0, le_rfl, fun _ _ _ _ ↦ ?_⟩
    simp only [Finset.sum_empty, mul_zero, add_zero, zero_mul, sub_zero, Finset.prod_empty, le_rfl]
  | cons a s _ ih =>
    obtain ⟨K, hK, hih⟩ := ih
    let S_u : ℝ := ∑ i ∈ s, u i
    refine ⟨|u a| * |S_u| + (1 + |u a|) * K, by positivity, fun t ht0 ht1 hnonneg ↦ ?_⟩
    have ha0 : 0 ≤ 1 + t * u a := hnonneg a (Finset.mem_cons_self a s)
    have hs_ih := hih t ht0 ht1 fun i hi ↦ hnonneg i (Finset.mem_cons.mpr (Or.inr hi))
    have hmul := mul_le_mul_of_nonneg_left hs_ih ha0
    have hprod_ge : -(|u a| * |S_u|) ≤ u a * S_u := by rw [← abs_mul]; exact neg_abs_le _
    have hua_le : t * u a ≤ |u a| := by nlinarith [le_abs_self (u a), abs_nonneg (u a)]
    have hK_le : (1 + t * u a) * K ≤ (1 + |u a|) * K := mul_le_mul_of_nonneg_right (by linarith) hK
    rw [Finset.sum_cons, Finset.prod_cons]
    nlinarith [sq_nonneg t]

end GeneralPlayerType

section NashProductEquiv

/-- The Nash product `∏ i, (x i - d i)` of individual utility gains over `d` for a finite player
type `ι`. -/
def nashProduct {ι : Type*} [Fintype ι] (d x : ι → ℝ) : ℝ := ∏ i, (x i - d i)

/-- Invariance of `nashProduct` under reindexing along an equivalence `e : κ ≃ ι`. -/
theorem nashProduct_comp_equiv {κ ι : Type*} [Fintype κ] [Fintype ι] (e : κ ≃ ι)
    (d x : ι → ℝ) : nashProduct (d ∘ e) (x ∘ e) = nashProduct d x := by
  simpa only [nashProduct, Function.comp_apply] using Equiv.prod_comp e (fun i ↦ x i - d i)

end NashProductEquiv

/-! ### 2. Existence, uniqueness, Nash's four axioms, and the characterization theorem -/

section FinitePlayers

variable {ι : Type*} [Fintype ι]

/-- Definitional equality for `GameTheory.nashProduct`. -/
theorem nashProduct_def (d x : ι → ℝ) : nashProduct d x = ∏ i, (x i - d i) := rfl

/-- Evaluation formula for `nashProduct`. -/
@[grind =]
theorem nashProduct_apply (d x : ι → ℝ) : nashProduct d x = ∏ i, (x i - d i) := rfl

/-- Continuity of `nashProduct d` on `ι → ℝ`. -/
theorem continuous_nashProduct (d : ι → ℝ) : Continuous (nashProduct d) :=
  continuous_finsetProd Finset.univ fun i _ ↦ (continuous_apply i).sub continuous_const

/-- Nonnegativity of `nashProduct d x` on `individuallyRationalSet S d`. -/
theorem nashProduct_nonneg_of_mem_individuallyRationalSet {S : Set (ι → ℝ)} {d x : ι → ℝ}
    (hx : x ∈ individuallyRationalSet S d) : 0 ≤ nashProduct d x :=
  Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hx.2 i)

/-- Strict positivity of `nashProduct d x` when `∀ i, d i < x i`. -/
theorem nashProduct_pos {d x : ι → ℝ} (h : ∀ i, d i < x i) : 0 < nashProduct d x :=
  Finset.prod_pos fun i _ ↦ sub_pos.mpr (h i)

/-- Permutation invariance of `nashProduct` under `π : Equiv.Perm ι`. -/
theorem nashProduct_comp_perm (π : Equiv.Perm ι) (d x : ι → ℝ) :
    nashProduct (d ∘ π) (x ∘ π) = nashProduct d x := nashProduct_comp_equiv π d x

/-- Scaling identity of `nashProduct` under coordinatewise affine maps `posAffine α β`. -/
theorem nashProduct_posAffine (α β d x : ι → ℝ) :
    nashProduct (posAffine α β d) (posAffine α β x) = (∏ i, α i) * nashProduct d x := by
  simp only [nashProduct_def, posAffine_apply]
  have hsub : ∀ i : ι, α i * x i + β i - (α i * d i + β i) = α i * (x i - d i) := fun _ ↦ by ring
  simp_rw [hsub, Finset.prod_mul_distrib]

/-- `x` is a Nash bargaining solution of `(S, d)` if `x ∈ individuallyRationalSet S d` and `x`
maximizes `nashProduct d` over `individuallyRationalSet S d`. -/
def IsNashBargainingSol (S : Set (ι → ℝ)) (d x : ι → ℝ) : Prop :=
  x ∈ individuallyRationalSet S d ∧ ∀ y ∈ individuallyRationalSet S d,
    nashProduct d y ≤ nashProduct d x

/-- Definitional equality for `GameTheory.IsNashBargainingSol`. -/
theorem isNashBargainingSol_def (S : Set (ι → ℝ)) (d x : ι → ℝ) :
    IsNashBargainingSol S d x = (x ∈ individuallyRationalSet S d ∧
      ∀ y ∈ individuallyRationalSet S d, nashProduct d y ≤ nashProduct d x) := rfl

/-- Logical characterization of `IsNashBargainingSol`. -/
@[simp, grind =]
theorem isNashBargainingSol_iff {S : Set (ι → ℝ)} {d x : ι → ℝ} :
    IsNashBargainingSol S d x ↔ x ∈ individuallyRationalSet S d ∧
      ∀ y ∈ individuallyRationalSet S d, nashProduct d y ≤ nashProduct d x := Iff.rfl

/-- Membership in `individuallyRationalSet S d` for a Nash bargaining solution. -/
theorem IsNashBargainingSol.mem_individuallyRationalSet {S : Set (ι → ℝ)} {d x : ι → ℝ}
    (h : IsNashBargainingSol S d x) : x ∈ individuallyRationalSet S d := h.1

/-- Ambient feasibility `x ∈ S` for a Nash bargaining solution. -/
theorem IsNashBargainingSol.mem {S : Set (ι → ℝ)} {d x : ι → ℝ} (h : IsNashBargainingSol S d x) :
    x ∈ S := h.1.1

/-- Individual rationality `d i ≤ x i` for a Nash bargaining solution. -/
theorem IsNashBargainingSol.disagreement_le {S : Set (ι → ℝ)} {d x : ι → ℝ}
    (h : IsNashBargainingSol S d x) (i : ι) : d i ≤ x i := h.1.2 i

/-- Nash-product optimality inequality against any `y ∈ individuallyRationalSet S d`. -/
theorem IsNashBargainingSol.nashProduct_le {S : Set (ι → ℝ)} {d x y : ι → ℝ}
    (h : IsNashBargainingSol S d x) (hy : y ∈ individuallyRationalSet S d) :
    nashProduct d y ≤ nashProduct d x := h.2 y hy

/-- Existence of a Nash bargaining solution on any compact feasible set `S` admitting at least one
individually rational point. -/
theorem exists_isNashBargainingSol {S : Set (ι → ℝ)} {d : ι → ℝ} (hcomp : IsCompact S)
    (hne : ∃ x₀ ∈ S, ∀ i, d i ≤ x₀ i) : ∃ x, IsNashBargainingSol S d x := by
  obtain ⟨x₀, hx₀S, hx₀⟩ := hne
  obtain ⟨x, hxIR, hmax⟩ := (IsCompact.individuallyRationalSet hcomp d).exists_isMaxOn
    ⟨x₀, hx₀S, hx₀⟩ (continuous_nashProduct d).continuousOn
  exact ⟨x, hxIR, fun y hy ↦ hmax hy⟩

/-- Strict positivity of `nashProduct d x` at any Nash bargaining solution under Slater's
condition. -/
theorem IsNashBargainingSol.nashProduct_pos {S : Set (ι → ℝ)} {d x : ι → ℝ}
    (h : IsNashBargainingSol S d x) (hstrict : ∃ x₀ ∈ S, ∀ i, d i < x₀ i) :
    0 < nashProduct d x := by
  obtain ⟨x₀, hx₀S, hx₀⟩ := hstrict
  exact (GameTheory.nashProduct_pos hx₀).trans_le (h.nashProduct_le ⟨hx₀S, fun i ↦ (hx₀ i).le⟩)

/-- Every Nash bargaining solution gives every player strictly more than their disagreement payoff
when a strictly individually rational point exists in `S`. -/
theorem IsNashBargainingSol.disagreement_lt {S : Set (ι → ℝ)} {d x : ι → ℝ}
    (h : IsNashBargainingSol S d x) (hstrict : ∃ x₀ ∈ S, ∀ i, d i < x₀ i) (i : ι) :
    d i < x i := by
  refine lt_of_le_of_ne (h.disagreement_le i) fun hdi ↦ (h.nashProduct_pos hstrict).ne' ?_
  classical
  rw [nashProduct_def]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hdi.symm)

/-- Uniqueness of the Nash bargaining solution on a convex feasible set `S` admitting a strictly
individually rational point, proved via coordinatewise strict two-point AM-GM on `(x + y) / 2`. -/
theorem IsNashBargainingSol.eq_of_convex {S : Set (ι → ℝ)} {d x y : ι → ℝ} (hconv : Convex ℝ S)
    (hstrict : ∃ x₀ ∈ S, ∀ i, d i < x₀ i) (hx : IsNashBargainingSol S d x)
    (hy : IsNashBargainingSol S d y) : x = y := by
  classical
  by_contra hne
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  let z : ι → ℝ := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hzIR : z ∈ individuallyRationalSet S d :=
    Convex.individuallyRationalSet hconv d hx.1 hy.1 (by norm_num) (by norm_num) (by norm_num)
  have hux : ∀ i, 0 < x i - d i := fun i ↦ sub_pos.mpr (hx.disagreement_lt hstrict i)
  have huy : ∀ i, 0 < y i - d i := fun i ↦ sub_pos.mpr (hy.disagreement_lt hstrict i)
  have huz : ∀ i, z i - d i = ((x i - d i) + (y i - d i)) / 2 := fun i ↦ by
    simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hamgm : ∀ i, (x i - d i) * (y i - d i) ≤ (z i - d i) ^ 2 := fun i ↦ by
    rw [huz i]; nlinarith [sq_nonneg ((x i - y i) / 2)]
  have hamgm_strict : (x i₀ - d i₀) * (y i₀ - d i₀) < (z i₀ - d i₀) ^ 2 := by
    rw [huz i₀]
    have hsq : 0 < ((x i₀ - y i₀) / 2) ^ 2 :=
      sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hi₀) two_ne_zero)
    nlinarith
  have herase_pos : 0 < ∏ j ∈ Finset.univ.erase i₀, (x j - d j) * (y j - d j) :=
    Finset.prod_pos fun j _ ↦ mul_pos (hux j) (huy j)
  have herase_le : ∏ j ∈ Finset.univ.erase i₀, (x j - d j) * (y j - d j) ≤
      ∏ j ∈ Finset.univ.erase i₀, (z j - d j) ^ 2 :=
    Finset.prod_le_prod₀ (fun j _ ↦ (mul_pos (hux j) (huy j)).le) fun j _ ↦ hamgm j
  have hprod_lt : nashProduct d x * nashProduct d y < nashProduct d z ^ 2 := by
    rw [nashProduct_def, nashProduct_def, nashProduct_def, ← Finset.prod_mul_distrib,
      ← Finset.prod_pow, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ (z j - d j) ^ 2) (Finset.mem_univ i₀)]
    exact (mul_lt_mul_of_pos_right hamgm_strict herase_pos).trans_le
      (mul_le_mul_of_nonneg_left herase_le (sq_nonneg _))
  have hz0 : 0 ≤ nashProduct d z := nashProduct_nonneg_of_mem_individuallyRationalSet hzIR
  nlinarith [hx.nashProduct_le hzIR, hy.nashProduct_le hzIR]

/-- Existence and uniqueness of the Nash bargaining solution on any compact convex feasible set `S`
admitting a strictly individually rational point. -/
theorem existsUnique_isNashBargainingSol {S : Set (ι → ℝ)} {d : ι → ℝ} (hcomp : IsCompact S)
    (hconv : Convex ℝ S) (hstrict : ∃ x₀ ∈ S, ∀ i, d i < x₀ i) :
    ∃! x, IsNashBargainingSol S d x := by
  obtain ⟨x₀, hx₀S, hx₀⟩ := hstrict
  obtain ⟨x, hx⟩ := exists_isNashBargainingSol hcomp ⟨x₀, hx₀S, fun i ↦ (hx₀ i).le⟩
  exact ⟨x, hx, fun y hy ↦ hy.eq_of_convex hconv ⟨x₀, hx₀S, hx₀⟩ hx⟩

/-- Canonical Nash bargaining solution operator returning a Nash bargaining solution of `(S, d)`
whenever one exists, and defaulting to `d` otherwise. -/
noncomputable def nashBargainingSol (S : Set (ι → ℝ)) (d : ι → ℝ) : ι → ℝ := by
  classical exact if h : ∃ x, IsNashBargainingSol S d x then h.choose else d

/-- Definitional equality for `GameTheory.nashBargainingSol`. -/
theorem nashBargainingSol_def (S : Set (ι → ℝ)) (d : ι → ℝ) :
    nashBargainingSol S d =
      @dite _ (∃ x, IsNashBargainingSol S d x) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ d) := rfl

/-- On any regular bargaining problem `(S, d)`, `nashBargainingSol S d` is a Nash bargaining
solution. -/
theorem IsBargainingProblem.isNashBargainingSol_nashBargainingSol {S : Set (ι → ℝ)} {d : ι → ℝ}
    (h : IsBargainingProblem S d) : IsNashBargainingSol S d (nashBargainingSol S d) := by
  obtain ⟨x, hx, _⟩ := existsUnique_isNashBargainingSol h.isCompact h.convex h.exists_strict
  have hex : ∃ y, IsNashBargainingSol S d y := ⟨x, hx⟩
  simp only [nashBargainingSol_def, hex, ↓reduceDIte]
  exact hex.choose_spec

/-- On any regular bargaining problem `(S, d)`, `x` is a Nash bargaining solution if and only if
`x = nashBargainingSol S d`. -/
theorem IsBargainingProblem.isNashBargainingSol_iff_eq {S : Set (ι → ℝ)} {d x : ι → ℝ}
    (h : IsBargainingProblem S d) : IsNashBargainingSol S d x ↔ x = nashBargainingSol S d :=
  ⟨fun hx ↦ hx.eq_of_convex h.convex h.exists_strict h.isNashBargainingSol_nashBargainingSol,
   fun heq ↦ heq ▸ h.isNashBargainingSol_nashBargainingSol⟩

/-- **Nash's Pareto Optimality Axiom**: if `S` admits a strictly individually rational point, every
Nash bargaining solution of `(S, d)` is strongly Pareto optimal on `S`. -/
theorem IsNashBargainingSol.isParetoOptimalOn {S : Set (ι → ℝ)} {d x : ι → ℝ}
    (h : IsNashBargainingSol S d x) (hstrict : ∃ x₀ ∈ S, ∀ i, d i < x₀ i) :
    IsParetoOptimalOn S x := by
  classical
  refine ⟨h.mem, fun y hyS hle ↦ ?_⟩
  by_contra hne
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  have hlt_i₀ : x i₀ < y i₀ := lt_of_le_of_ne (hle i₀) hi₀.symm
  have hx_pos : ∀ k, 0 < x k - d k := fun k ↦ sub_pos.mpr (h.disagreement_lt hstrict k)
  have hyIR : y ∈ individuallyRationalSet S d :=
    ⟨hyS, fun k ↦ (h.disagreement_lt hstrict k).le.trans (hle k)⟩
  have herase_pos : 0 < ∏ k ∈ Finset.univ.erase i₀, (x k - d k) :=
    Finset.prod_pos fun k _ ↦ hx_pos k
  have herase_le : ∏ k ∈ Finset.univ.erase i₀, (x k - d k) ≤
      ∏ k ∈ Finset.univ.erase i₀, (y k - d k) :=
    Finset.prod_le_prod₀ (fun k _ ↦ (hx_pos k).le) fun k _ ↦ sub_le_sub_right (hle k) (d k)
  have hprod_lt : nashProduct d x < nashProduct d y := by
    rw [nashProduct_def, nashProduct_def,
      ← Finset.mul_prod_erase Finset.univ (fun k ↦ x k - d k) (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ (fun k ↦ y k - d k) (Finset.mem_univ i₀)]
    exact (mul_lt_mul_of_pos_right (sub_lt_sub_right hlt_i₀ (d i₀)) herase_pos).trans_le
      (mul_le_mul_of_nonneg_left herase_le ((hx_pos i₀).le.trans (sub_le_sub_right (hle i₀) _)))
  exact not_lt_of_ge (h.nashProduct_le hyIR) hprod_lt

/-- **Nash's Symmetry Axiom (Permutation Equivariance)**: if `x` is a Nash bargaining solution of
`(S, d)`, then `x ∘ π` is a Nash bargaining solution of `((· ∘ π) '' S, d ∘ π)`. -/
theorem IsNashBargainingSol.perm {S : Set (ι → ℝ)} {d x : ι → ℝ} (h : IsNashBargainingSol S d x)
    (π : Equiv.Perm ι) : IsNashBargainingSol ((· ∘ π) '' S) (d ∘ π) (x ∘ π) := by
  refine ⟨⟨⟨x, h.mem, rfl⟩, fun i ↦ h.disagreement_le (π i)⟩, ?_⟩
  rintro _ ⟨⟨y, hyS, rfl⟩, hy_le⟩
  rw [nashProduct_comp_perm, nashProduct_comp_perm]
  exact h.nashProduct_le ⟨hyS, fun i ↦ by
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hy_le (π.symm i)⟩

/-- Equivalence form of permutation equivariance for `IsNashBargainingSol`. -/
theorem isNashBargainingSol_perm_iff {S : Set (ι → ℝ)} {d x : ι → ℝ} (π : Equiv.Perm ι) :
    IsNashBargainingSol ((· ∘ π) '' S) (d ∘ π) (x ∘ π) ↔ IsNashBargainingSol S d x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.perm π⟩
  have hcomp_id : ∀ z : ι → ℝ, (z ∘ π) ∘ π.symm = z := fun z ↦ by
    ext i; simp only [Function.comp_apply, Equiv.apply_symm_apply]
  have himg : (· ∘ π.symm) '' ((· ∘ π) '' S) = S := by
    ext y; constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa only [hcomp_id] using hz
    · exact fun hy ↦ ⟨y ∘ π, ⟨y, hy, rfl⟩, hcomp_id y⟩
  simpa only [himg, hcomp_id d, hcomp_id x] using h.perm π.symm

/-- **Nash's Scale Invariance Axiom (Positive Affine Covariance)**: for `∀ i, 0 < α i`,
`posAffine α β x` is a Nash bargaining solution of `(posAffine α β '' S, posAffine α β d)` if and
only if `x` is a Nash bargaining solution of `(S, d)`. -/
theorem isNashBargainingSol_posAffine_iff {S : Set (ι → ℝ)} {d x α β : ι → ℝ}
    (hα : ∀ i, 0 < α i) :
    IsNashBargainingSol (posAffine α β '' S) (posAffine α β d) (posAffine α β x) ↔
      IsNashBargainingSol S d x := by
  have hα_ne : ∀ i, α i ≠ 0 := fun i ↦ (hα i).ne'
  have hprod_pos : 0 < ∏ i, α i := Finset.prod_pos fun i _ ↦ hα i
  have hmem_iff : ∀ z : ι → ℝ,
      posAffine α β z ∈ individuallyRationalSet (posAffine α β '' S) (posAffine α β d) ↔
        z ∈ individuallyRationalSet S d := by
    intro z
    simp only [mem_individuallyRationalSet_iff, Set.mem_image, posAffine_apply]
    refine and_congr ⟨?_, fun hz ↦ ⟨z, hz, rfl⟩⟩ (forall_congr' fun i ↦ ?_)
    · rintro ⟨w, hw, hwz⟩; rwa [← posAffine_injective hα_ne β hwz]
    · exact ⟨fun h ↦ (mul_le_mul_iff_right₀ (hα i)).mp (by linarith),
             fun h ↦ by linarith [(mul_le_mul_iff_right₀ (hα i)).mpr h]⟩
  refine ⟨fun h ↦ ⟨(hmem_iff x).mp h.1, fun y hy ↦ ?_⟩, fun h ↦ ⟨(hmem_iff x).mpr h.1, ?_⟩⟩
  · have hineq := h.2 (posAffine α β y) ((hmem_iff y).mpr hy)
    rw [nashProduct_posAffine, nashProduct_posAffine] at hineq
    exact (mul_le_mul_iff_right₀ hprod_pos).mp hineq
  · rintro _ ⟨⟨y, hyS, rfl⟩, hy_le⟩
    rw [nashProduct_posAffine, nashProduct_posAffine]
    exact (mul_le_mul_iff_right₀ hprod_pos).mpr
      (h.2 y ((hmem_iff y).mp ⟨⟨y, hyS, rfl⟩, hy_le⟩))

/-- **Nash's Independence of Irrelevant Alternatives (IIA)**: if `T ⊆ S`, `x ∈ T`, and `x` is a
Nash bargaining solution of `(S, d)`, then `x` is a Nash bargaining solution of `(T, d)`. -/
theorem IsNashBargainingSol.of_subset {S T : Set (ι → ℝ)} {d x : ι → ℝ} (hTS : T ⊆ S)
    (hxT : x ∈ T) (hx : IsNashBargainingSol S d x) : IsNashBargainingSol T d x :=
  ⟨⟨hxT, hx.1.2⟩, fun y hy ↦ hx.2 y (individuallyRationalSet_mono_left hTS d hy)⟩

/-- Supporting half-space lemma at the normalized Nash maximizer: if `S'` is convex over `ℝ` and
`1 : ι → ℝ` is a Nash bargaining solution of `(S', 0)`, then every `y ∈ S'` satisfies
`∑ i, y i ≤ Fintype.card ι`. -/
theorem sum_le_card_of_isNashBargainingSol_zero_one {S' : Set (ι → ℝ)} (hconv : Convex ℝ S')
    (hone : IsNashBargainingSol S' 0 1) {y : ι → ℝ} (hy : y ∈ S') :
    ∑ i, y i ≤ (Fintype.card ι : ℝ) := by
  let u : ι → ℝ := fun i ↦ y i - 1
  obtain ⟨K, hK, hbound⟩ := exists_quad_lower_bound_prod_one_add Finset.univ u
  let M : ℝ := 1 + ∑ i : ι, |u i|
  have hM_ge : 1 ≤ M := by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (u i)]
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge
  have h_slope : ∀ t : ℝ, 0 < t → t ≤ M⁻¹ → ∑ i : ι, u i ≤ K * t := by
    intro t ht_pos ht_le
    have ht1 : t ≤ 1 := ht_le.trans (inv_le_one_of_one_le₀ hM_ge)
    let z : ι → ℝ := (1 - t) • (1 : ι → ℝ) + t • y
    have hzS' : z ∈ S' := hconv hone.mem hy (by linarith) ht_pos.le (by ring)
    have hz_eq : ∀ i, z i = 1 + t * u i := fun i ↦ by
      simp only [z, u, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]; ring
    have hz_pos : ∀ i, 0 < z i := fun i ↦ by
      rw [hz_eq i]
      have hui_lt : |u i| < M := by
        linarith [Finset.single_le_sum (fun j _ ↦ abs_nonneg (u j)) (Finset.mem_univ i)]
      have htui : t * |u i| < 1 := calc
        t * |u i| ≤ M⁻¹ * |u i| := mul_le_mul_of_nonneg_right ht_le (abs_nonneg (u i))
        _ < M⁻¹ * M := mul_lt_mul_of_pos_left hui_lt (inv_pos.mpr hM_pos)
        _ = 1 := inv_mul_cancel₀ hM_pos.ne'
      nlinarith [neg_abs_le (u i)]
    have hprod_le : ∏ i : ι, (1 + t * u i) ≤ 1 := by
      simpa only [nashProduct_def, Pi.zero_apply, Pi.one_apply, sub_zero, Finset.prod_const_one,
        hz_eq] using hone.nashProduct_le ⟨hzS', fun i ↦ (hz_pos i).le⟩
    have hquad := hbound t ht_pos.le ht1 fun i _ ↦ by rw [← hz_eq i]; exact (hz_pos i).le
    exact (mul_le_mul_iff_right₀ ht_pos).mp (by nlinarith)
  have hsum_u_nonpos : ∑ i : ι, u i ≤ 0 := by
    by_contra hpos_not; push Not at hpos_not
    let Δ : ℝ := ∑ i : ι, u i
    let t₀ : ℝ := min M⁻¹ (Δ / (2 * (K + 1)))
    have ht₀_pos : 0 < t₀ := lt_min (inv_pos.mpr hM_pos) (div_pos hpos_not (by linarith))
    have hle : Δ ≤ K * t₀ := h_slope t₀ ht₀_pos (min_le_left _ _)
    have hKt₀ : K * t₀ ≤ Δ / 2 := calc
      K * t₀ ≤ (K + 1) * t₀ := mul_le_mul_of_nonneg_right (by linarith) ht₀_pos.le
      _ ≤ (K + 1) * (Δ / (2 * (K + 1))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
      _ = Δ / 2 := by field_simp
    linarith
  have hsum_expand : ∑ i : ι, u i = (∑ i : ι, y i) - (Fintype.card ι : ℝ) := by
    simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
  linarith

end FinitePlayers

section SwapSymmetryAndEmptyOrNonempty

/-- On a nonempty finite player set `ι`, the Nash product vanishes at the disagreement point `d`. -/
@[simp]
theorem nashProduct_self {ι : Type*} [Fintype ι] [Nonempty ι] (d : ι → ℝ) :
    nashProduct d d = 0 := by
  classical
  rw [nashProduct_def]
  exact Finset.prod_eq_zero (Finset.mem_univ (Classical.arbitrary ι)) (sub_self _)

/-- On an empty player type `ι`, the Nash product is the empty product `1`. -/
@[simp]
theorem nashProduct_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (d x : ι → ℝ) :
    nashProduct d x = 1 := by
  simp only [nashProduct_def, Finset.univ_eq_empty, Finset.prod_empty]

/-- **Nash's Symmetry Axiom (Equal-Payoff Swap Consequence)**: on a convex feasible set `S`
admitting a strictly individually rational point, if `d i = d j` and `S` is invariant under
swapping coordinates `i` and `j`, then any Nash bargaining solution `x` satisfies `x i = x j`. -/
theorem IsNashBargainingSol.eq_of_swap_invariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Set (ι → ℝ)} {d x : ι → ℝ} {i j : ι} (hconv : Convex ℝ S)
    (hstrict : ∃ x₀ ∈ S, ∀ k, d k < x₀ k) (hd : d i = d j)
    (hswap : ∀ y ∈ S, y ∘ Equiv.swap i j ∈ S) (hx : IsNashBargainingSol S d x) :
    x i = x j := by
  let σ : Equiv.Perm ι := Equiv.swap i j
  have hdσ : d ∘ σ = d := by
    ext k; simp only [σ, Function.comp_apply]
    by_cases hki : k = i
    · subst hki; simp only [Equiv.swap_apply_left]; exact hd.symm
    · by_cases hkj : k = j
      · subst hkj; simp only [Equiv.swap_apply_right]; exact hd
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hxσ : IsNashBargainingSol S d (x ∘ σ) := by
    refine ⟨⟨hswap x hx.mem, fun k ↦ ?_⟩, fun y hy ↦ ?_⟩
    · have hk := hx.disagreement_le (σ k); rwa [← Function.comp_apply (f := d), hdσ] at hk
    · rw [show nashProduct d (x ∘ σ) = nashProduct d x by
        rw [← nashProduct_comp_perm σ d x, hdσ]]
      exact hx.nashProduct_le hy
  simpa only [σ, Function.comp_apply, Equiv.swap_apply_left] using
    (congrFun (hxσ.eq_of_convex hconv hstrict hx) i).symm

/-- **Nash's Axiomatic Characterization Theorem (1950)**: if a bargaining rule
`F : Set (ι → ℝ) → (ι → ℝ) → (ι → ℝ)` satisfies on all regular bargaining problems `(S, d)`
(1) individual rationality and strong Pareto optimality, (2) equal payoffs at disagreement `0` on
permutation-invariant problems, (3) positive affine covariance, and (4) independence of irrelevant
alternatives, then `F S d` is the Nash bargaining solution of `(S, d)` for every regular bargaining
problem `(S, d)`. -/
theorem nash_bargaining_characterization {ι : Type*} [Fintype ι]
    (F : Set (ι → ℝ) → (ι → ℝ) → (ι → ℝ))
    (hPO : ∀ S d, IsBargainingProblem S d →
      F S d ∈ individuallyRationalSet S d ∧ IsParetoOptimalOn S (F S d))
    (hSym : ∀ S, IsBargainingProblem S 0 →
      (∀ y ∈ S, ∀ π : Equiv.Perm ι, y ∘ π ∈ S) → ∀ i j, F S 0 i = F S 0 j)
    (hAff : ∀ S d α β, IsBargainingProblem S d → (∀ i, 0 < α i) →
      F (posAffine α β '' S) (posAffine α β d) = posAffine α β (F S d))
    (hIIA : ∀ S T d, IsBargainingProblem T d → IsBargainingProblem S d →
      T ⊆ S → F S d ∈ T → F T d = F S d) :
    ∀ S d, IsBargainingProblem S d → IsNashBargainingSol S d (F S d) := by
  intro S d hSd
  by_cases hempty : IsEmpty ι
  · have : IsEmpty ι := hempty
    obtain ⟨xStar, hxStar, _⟩ := existsUnique_isNashBargainingSol hSd.isCompact hSd.convex
      hSd.exists_strict
    rwa [Subsingleton.elim (F S d) xStar]
  · have : Nonempty ι := not_isEmpty_iff.mp hempty
    let xStar : ι → ℝ := nashBargainingSol S d
    have hxStar : IsNashBargainingSol S d xStar := hSd.isNashBargainingSol_nashBargainingSol
    have hlt : ∀ i, d i < xStar i := hxStar.disagreement_lt hSd.exists_strict
    let α : ι → ℝ := fun i ↦ (xStar i - d i)⁻¹
    let β : ι → ℝ := fun i ↦ -d i * (xStar i - d i)⁻¹
    have hα : ∀ i, 0 < α i := fun i ↦ inv_pos.mpr (sub_pos.mpr (hlt i))
    have hd_norm : posAffine α β d = 0 := by
      ext i; simp only [posAffine_apply, α, β, Pi.zero_apply]; ring
    have hxStar_norm : posAffine α β xStar = 1 := by
      ext i; have := (sub_pos.mpr (hlt i)).ne'; simp only [posAffine_apply, α, β, Pi.one_apply]
      field_simp; ring
    let S' : Set (ι → ℝ) := posAffine α β '' S
    have hS'_prob : IsBargainingProblem S' 0 := by
      simpa only [S', hd_norm] using hSd.image_posAffine hα β
    have hone_sol : IsNashBargainingSol S' 0 1 := by
      simpa only [S', hd_norm, hxStar_norm] using
        (isNashBargainingSol_posAffine_iff (S := S) (d := d) (x := xStar) (β := β) hα).mpr hxStar
    have hnorm_cont : Continuous (fun y : ι → ℝ ↦ ∑ i : ι, |y i|) :=
      continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).abs
    obtain ⟨yMax, _, hyMax⟩ :=
      hS'_prob.isCompact.exists_isMaxOn ⟨1, hone_sol.mem⟩ hnorm_cont.continuousOn
    let M : ℝ := max 1 (∑ i : ι, |yMax i|)
    let B : Set (ι → ℝ) := {y : ι → ℝ | (∑ i, y i ≤ (Fintype.card ι : ℝ)) ∧ ∀ i, |y i| ≤ M}
    have hS'_sub_B : S' ⊆ B := fun y hy ↦
      ⟨sum_le_card_of_isNashBargainingSol_zero_one hS'_prob.convex hone_sol hy, fun i ↦
        (Finset.single_le_sum (fun j _ ↦ abs_nonneg (y j)) (Finset.mem_univ i)).trans
          ((hyMax hy).trans (le_max_right 1 _))⟩
    have hone_B : (1 : ι → ℝ) ∈ B := hS'_sub_B hone_sol.mem
    have hB_comp : IsCompact B := by
      have hbox : {y : ι → ℝ | ∀ i, |y i| ≤ M} = Set.pi Set.univ (fun _ : ι ↦ Set.Icc (-M) M) := by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc, abs_le]
      have hbox_comp : IsCompact {y : ι → ℝ | ∀ i, |y i| ≤ M} :=
        hbox ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc
      exact hbox_comp.inter_left (isClosed_le
        (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i) continuous_const)
    have hB_conv : Convex ℝ B := by
      intro u hu v hv a b ha hb hab
      refine ⟨?_, fun i ↦ ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        exact convex_le ha hb hab hu.1 hv.1
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc
          |a * u i + b * v i| ≤ |a * u i| + |b * v i| := abs_add_le _ _
          _ = a * |u i| + b * |v i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ ≤ M := convex_le ha hb hab (hu.2 i) (hv.2 i)
    have hB_prob : IsBargainingProblem B 0 := ⟨hB_comp, hB_conv, 1, hone_B, fun _ ↦ zero_lt_one⟩
    have hB_perm : ∀ y ∈ B, ∀ π : Equiv.Perm ι, y ∘ π ∈ B := fun y hy π ↦
      ⟨by simpa only [Function.comp_apply, Equiv.sum_comp π y] using hy.1, fun i ↦ hy.2 (π i)⟩
    let i₀ : ι := Classical.arbitrary ι
    let c : ℝ := F B 0 i₀
    have hFB_const : ∀ i : ι, F B 0 i = c := fun i ↦ hSym B hB_prob hB_perm i i₀
    have hFB_PO := hPO B 0 hB_prob
    have hc_le_one : c ≤ 1 := by
      have hFB_sum : ∑ i : ι, F B 0 i ≤ (Fintype.card ι : ℝ) := hFB_PO.1.1.1
      simp_rw [hFB_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hFB_sum
      nlinarith [show (0 : ℝ) < Fintype.card ι from Nat.cast_pos.mpr Fintype.card_pos]
    have hFB_eq_one : F B 0 = 1 :=
      (hFB_PO.2.eq_of_le hone_B fun i ↦ by rw [hFB_const i, Pi.one_apply]; exact hc_le_one).symm
    have hFS'_eq_one : F S' 0 = 1 := by
      rw [hIIA B S' 0 hS'_prob hB_prob hS'_sub_B (hFB_eq_one.symm ▸ hone_sol.mem), hFB_eq_one]
    have hF_aff : posAffine α β (F S d) = posAffine α β xStar := by
      rw [← hAff S d α β hSd hα, hd_norm, hFS'_eq_one, hxStar_norm]
    rwa [posAffine_injective (fun i ↦ (hα i).ne') β hF_aff]

/-- Bidirectional form of Nash's characterization theorem: a bargaining rule `F` satisfies Nash's
four axioms on all regular bargaining problems if and only if `F S d` is a Nash bargaining solution
on every regular bargaining problem `(S, d)`. -/
theorem nash_bargaining_characterization_iff {ι : Type*} [Fintype ι]
    (F : Set (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) :
    ((∀ S d, IsBargainingProblem S d →
        F S d ∈ individuallyRationalSet S d ∧ IsParetoOptimalOn S (F S d)) ∧
      (∀ S, IsBargainingProblem S 0 →
        (∀ y ∈ S, ∀ π : Equiv.Perm ι, y ∘ π ∈ S) → ∀ i j, F S 0 i = F S 0 j) ∧
      (∀ S d α β, IsBargainingProblem S d → (∀ i, 0 < α i) →
        F (posAffine α β '' S) (posAffine α β d) = posAffine α β (F S d)) ∧
      (∀ S T d, IsBargainingProblem T d → IsBargainingProblem S d →
        T ⊆ S → F S d ∈ T → F T d = F S d)) ↔
      (∀ S d, IsBargainingProblem S d → IsNashBargainingSol S d (F S d)) := by
  refine ⟨fun ⟨hPO, hSym, hAff, hIIA⟩ ↦ nash_bargaining_characterization F hPO hSym hAff hIIA,
    fun hNash ↦ ⟨fun S d hSd ↦ ⟨(hNash S d hSd).mem_individuallyRationalSet,
      (hNash S d hSd).isParetoOptimalOn hSd.exists_strict⟩, ?_, ?_, ?_⟩⟩
  · intro S hS0 hperm i j; classical
    exact (hNash S 0 hS0).eq_of_swap_invariant hS0.convex hS0.exists_strict rfl
      fun y hy ↦ hperm y hy (Equiv.swap i j)
  · intro S d α β hSd hα; have hprob' := hSd.image_posAffine hα β
    exact (hNash _ _ hprob').eq_of_convex hprob'.convex hprob'.exists_strict
      ((isNashBargainingSol_posAffine_iff hα).mpr (hNash S d hSd))
  · intro S T d hTd hSd hTS hmem
    exact (hNash T d hTd).eq_of_convex hTd.convex hTd.exists_strict
      ((hNash S d hSd).of_subset hTS hmem)

end SwapSymmetryAndEmptyOrNonempty

/-! ### 3. Transferable-utility simplex bargaining and equal-surplus division -/

section TransferableUtilitySimplex

variable {ι : Type*} [Fintype ι]

/-- The transferable-utility bargaining set `{a | (∀ i, d i ≤ a i) ∧ ∑ i, a i ≤ p}` of allocations
giving each player at least `d i` with aggregate payoff at most `p`. -/
def tuBargainingSet (d : ι → ℝ) (p : ℝ) : Set (ι → ℝ) :=
  {a | (∀ i, d i ≤ a i) ∧ ∑ i, a i ≤ p}

/-- Definitional equality for `GameTheory.tuBargainingSet`. -/
theorem tuBargainingSet_def (d : ι → ℝ) (p : ℝ) :
    tuBargainingSet d p = {a | (∀ i, d i ≤ a i) ∧ ∑ i, a i ≤ p} := rfl

/-- Membership characterization for `tuBargainingSet`. -/
@[simp, grind =]
theorem mem_tuBargainingSet_iff {d : ι → ℝ} {p : ℝ} {a : ι → ℝ} :
    a ∈ tuBargainingSet d p ↔ (∀ i, d i ≤ a i) ∧ ∑ i, a i ≤ p := Iff.rfl

/-- Self-individual rationality of `tuBargainingSet d p`. -/
@[simp]
theorem individuallyRationalSet_tuBargainingSet (d : ι → ℝ) (p : ℝ) :
    individuallyRationalSet (tuBargainingSet d p) d = tuBargainingSet d p := by
  ext a
  simp only [mem_individuallyRationalSet_iff, mem_tuBargainingSet_iff, and_iff_left_iff_imp]
  exact fun h ↦ h.1

/-- Monotonicity of `tuBargainingSet d p` in the aggregate budget `p`. -/
theorem tuBargainingSet_mono (d : ι → ℝ) {p₁ p₂ : ℝ} (hp : p₁ ≤ p₂) :
    tuBargainingSet d p₁ ⊆ tuBargainingSet d p₂ :=
  fun _ ha ↦ ⟨ha.1, ha.2.trans hp⟩

/-- `tuBargainingSet d p` is nonempty if and only if `∑ i, d i ≤ p`. -/
theorem nonempty_tuBargainingSet_iff {d : ι → ℝ} {p : ℝ} :
    (tuBargainingSet d p).Nonempty ↔ ∑ i, d i ≤ p :=
  ⟨fun ⟨_, ha⟩ ↦ (Finset.sum_le_sum fun i _ ↦ ha.1 i).trans ha.2,
   fun h ↦ ⟨d, fun _ ↦ le_rfl, h⟩⟩

/-- `tuBargainingSet d p` is empty if and only if `p < ∑ i, d i`. -/
theorem tuBargainingSet_eq_empty_iff {d : ι → ℝ} {p : ℝ} :
    tuBargainingSet d p = ∅ ↔ p < ∑ i, d i := by
  rw [← Set.not_nonempty_iff_eq_empty, nonempty_tuBargainingSet_iff, not_le]

/-- At zero net surplus (`∑ i, d i = p`), `tuBargainingSet d p` collapses to `{d}`. -/
theorem tuBargainingSet_eq_singleton_of_sum_eq {d : ι → ℝ} {p : ℝ} (hp : ∑ i, d i = p) :
    tuBargainingSet d p = {d} := by
  ext a
  simp only [mem_tuBargainingSet_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hle, hsum⟩ ↦ ?_, fun ha ↦ by rw [ha]; exact ⟨fun _ ↦ le_rfl, hp.le⟩⟩
  have hsum_eq : ∑ i : ι, d i = ∑ i : ι, a i :=
    le_antisymm (Finset.sum_le_sum fun i _ ↦ hle i) (hp ▸ hsum)
  have hall := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hle i).mp hsum_eq
  ext i; exact (hall i (Finset.mem_univ i)).symm

/-- Convexity of `tuBargainingSet d p` over `ℝ`. -/
theorem convex_tuBargainingSet (d : ι → ℝ) (p : ℝ) : Convex ℝ (tuBargainingSet d p) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ le_convex ha hb hab (hx.1 i) (hy.1 i), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact convex_le ha hb hab hx.2 hy.2

/-- Unconditional compactness of `tuBargainingSet d p` in `ι → ℝ`. -/
theorem isCompact_tuBargainingSet (d : ι → ℝ) (p : ℝ) : IsCompact (tuBargainingSet d p) := by
  classical
  let K : Set (ι → ℝ) := Set.pi Set.univ (fun i ↦ Set.Icc (d i) (d i + (p - ∑ j : ι, d j)))
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hclosed : IsClosed (tuBargainingSet d p) := by
    have h1 : IsClosed {a : ι → ℝ | ∀ i, d i ≤ a i} := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {a : ι → ℝ | ∑ i, a i ≤ p} :=
      isClosed_le (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i)
        continuous_const
    exact h1.inter h2
  refine hK.of_isClosed_subset hclosed fun a ha i _ ↦ ⟨ha.1 i, ?_⟩
  have ha_er := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i)
  have hd_er := Finset.add_sum_erase Finset.univ d (Finset.mem_univ i)
  have hle_er : ∑ j ∈ Finset.univ.erase i, d j ≤ ∑ j ∈ Finset.univ.erase i, a j :=
    Finset.sum_le_sum fun j _ ↦ ha.1 j
  linarith [ha.2]

/-- The equal-surplus allocation `d i + (p - ∑ j, d j) / Fintype.card ι` dividing cooperative net
surplus equally across all players. -/
noncomputable def equalSurplusAlloc (d : ι → ℝ) (p : ℝ) (i : ι) : ℝ :=
  d i + (p - ∑ j, d j) / (Fintype.card ι : ℝ)

/-- Definitional equality for `GameTheory.equalSurplusAlloc`. -/
theorem equalSurplusAlloc_def (d : ι → ℝ) (p : ℝ) :
    equalSurplusAlloc d p = fun i ↦ d i + (p - ∑ j, d j) / (Fintype.card ι : ℝ) := rfl

/-- Coordinatewise evaluation of `equalSurplusAlloc`. -/
@[simp, grind =]
theorem equalSurplusAlloc_apply (d : ι → ℝ) (p : ℝ) (i : ι) :
    equalSurplusAlloc d p i = d i + (p - ∑ j, d j) / (Fintype.card ι : ℝ) := rfl

/-- At `p = ∑ j, d j`, `equalSurplusAlloc` equals `d`. -/
@[simp]
theorem equalSurplusAlloc_sum_self (d : ι → ℝ) : equalSurplusAlloc d (∑ j, d j) = d := by
  ext i; simp only [equalSurplusAlloc_apply, sub_self, zero_div, add_zero]

/-- When `∑ j, d j = p`, `equalSurplusAlloc d p` reduces to `d`. -/
theorem equalSurplusAlloc_of_sum_eq {d : ι → ℝ} {p : ℝ} (hp : ∑ j, d j = p) :
    equalSurplusAlloc d p = d := by
  rw [← hp, equalSurplusAlloc_sum_self]

/-- Whenever `∑ j, d j ≤ p`, `equalSurplusAlloc d p` satisfies `d i ≤ equalSurplusAlloc d p i`. -/
theorem le_equalSurplusAlloc {d : ι → ℝ} {p : ℝ} (hp : ∑ j, d j ≤ p) (i : ι) :
    d i ≤ equalSurplusAlloc d p i :=
  le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hp) (Nat.cast_nonneg _))

/-- Closed-form value of `nashProduct d (equalSurplusAlloc d p)`. -/
theorem nashProduct_equalSurplusAlloc (d : ι → ℝ) (p : ℝ) :
    nashProduct d (equalSurplusAlloc d p) =
      ((p - ∑ j, d j) / (Fintype.card ι : ℝ)) ^ Fintype.card ι := by
  simp only [nashProduct_def, equalSurplusAlloc_apply, add_sub_cancel_left, Finset.prod_const,
    Finset.card_univ]

/-- Permutation equivariance of `equalSurplusAlloc` under `π : Equiv.Perm ι`. -/
theorem equalSurplusAlloc_comp_perm (π : Equiv.Perm ι) (d : ι → ℝ) (p : ℝ) :
    equalSurplusAlloc (d ∘ π) p = equalSurplusAlloc d p ∘ π := by
  ext i; simp only [equalSurplusAlloc_apply, Function.comp_apply, Equiv.sum_comp π d]

/-- Common-scale affine covariance of `equalSurplusAlloc` under
`(d, p) ↦ (α • d + b, α * p + ∑ j, b j)`. -/
theorem equalSurplusAlloc_affine (α : ℝ) (b d : ι → ℝ) (p : ℝ) :
    equalSurplusAlloc (fun i ↦ α * d i + b i) (α * p + ∑ j, b j) =
      fun i ↦ α * equalSurplusAlloc d p i + b i := by
  ext i; simp only [equalSurplusAlloc_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [show α * p + (∑ j, b j) - (α * (∑ j, d j) + ∑ j, b j) = α * (p - ∑ j, d j) by ring,
    mul_div_assoc]; ring

/-- Positive common-scale affine transformation of `tuBargainingSet d p` (`0 < α`). -/
theorem image_posAffine_const_tuBargainingSet {α : ℝ} (hα : 0 < α) (b d : ι → ℝ) (p : ℝ) :
    posAffine (fun _ ↦ α) b '' tuBargainingSet d p =
      tuBargainingSet (posAffine (fun _ ↦ α) b d) (α * p + ∑ j, b j) := by
  ext y; simp only [Set.mem_image, mem_tuBargainingSet_iff, posAffine_apply]; constructor
  · rintro ⟨a, ⟨hda, hap⟩, rfl⟩
    refine ⟨fun i ↦ by
      simp only [posAffine_apply]; linarith [mul_le_mul_of_nonneg_left (hda i) hα.le],
      by simp only [posAffine_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
         linarith [mul_le_mul_of_nonneg_left hap hα.le]⟩
  · rintro ⟨hdy, hyp⟩
    refine ⟨fun i ↦ (y i - b i) / α, ⟨fun i ↦ (le_div_iff₀ hα).mpr (by linarith [hdy i]), ?_⟩, ?_⟩
    · rw [show ∑ i : ι, (y i - b i) / α = ((∑ i : ι, y i) - ∑ i : ι, b i) / α by
        simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib], div_le_iff₀ hα]
      linarith
    · ext i; simp only [posAffine_apply]; have := hα.ne'; field_simp; ring

end TransferableUtilitySimplex

section NonemptyTransferableUtility

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- On a nonempty finite player set `ι`, the coordinates of `equalSurplusAlloc d p` sum to `p`. -/
theorem sum_equalSurplusAlloc (d : ι → ℝ) (p : ℝ) : ∑ i, equalSurplusAlloc d p i = p := by
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [equalSurplusAlloc_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_div_cancel₀ _ hcard_ne, add_sub_cancel]

/-- On `[Nonempty ι]`, strict cooperative surplus `∑ j, d j < p` yields
`d i < equalSurplusAlloc d p i` for every player `i`. -/
theorem lt_equalSurplusAlloc {d : ι → ℝ} {p : ℝ} (hp : ∑ j, d j < p) (i : ι) :
    d i < equalSurplusAlloc d p i :=
  lt_add_of_pos_right _ (div_pos (sub_pos.mpr hp) (Nat.cast_pos.mpr Fintype.card_pos))

/-- On `[Nonempty ι]`, whenever `∑ j, d j ≤ p`, `equalSurplusAlloc d p ∈ tuBargainingSet d p`. -/
theorem equalSurplusAlloc_mem_tuBargainingSet {d : ι → ℝ} {p : ℝ} (hp : ∑ j, d j ≤ p) :
    equalSurplusAlloc d p ∈ tuBargainingSet d p :=
  ⟨le_equalSurplusAlloc hp, (sum_equalSurplusAlloc d p).le⟩

/-- On `[Nonempty ι]`, `(tuBargainingSet d p, d)` is a regular bargaining problem if and only if
`∑ j, d j < p`. -/
theorem isBargainingProblem_tuBargainingSet_iff {d : ι → ℝ} {p : ℝ} :
    IsBargainingProblem (tuBargainingSet d p) d ↔ ∑ j, d j < p :=
  ⟨fun ⟨_, _, _, hx₀S, hx₀⟩ ↦
    (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hx₀ i).trans_le hx₀S.2,
   fun hp ↦ ⟨isCompact_tuBargainingSet d p, convex_tuBargainingSet d p, equalSurplusAlloc d p,
    equalSurplusAlloc_mem_tuBargainingSet hp.le, lt_equalSurplusAlloc hp⟩⟩

/-- Exact characterization of the strong Pareto frontier of `tuBargainingSet d p` on `[Nonempty ι]`:
`a` is strongly Pareto optimal on `tuBargainingSet d p` if and only if `∀ i, d i ≤ a i` and
`∑ i, a i = p`. -/
theorem isParetoOptimalOn_tuBargainingSet_iff {d : ι → ℝ} {p : ℝ} {a : ι → ℝ} :
    IsParetoOptimalOn (tuBargainingSet d p) a ↔ (∀ i, d i ≤ a i) ∧ ∑ i, a i = p := by
  constructor
  · intro hPO
    refine ⟨hPO.mem.1, le_antisymm hPO.mem.2 ?_⟩
    by_contra hlt; push Not at hlt; classical
    let i₀ : ι := Classical.arbitrary ι
    let y : ι → ℝ := Function.update a i₀ (a i₀ + (p - ∑ i, a i))
    have hy_le : ∀ i, a i ≤ y i := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi; simp only [y, Function.update_self]; linarith
      · simp only [y, Function.update_of_ne hi, le_rfl]
    have hy_sum : ∑ i : ι, y i = p := by
      have h1 := Finset.add_sum_erase Finset.univ y (Finset.mem_univ i₀)
      have h2 := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i₀)
      have her : ∑ i ∈ Finset.univ.erase i₀, y i = ∑ i ∈ Finset.univ.erase i₀, a i :=
        Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ a
      have hy0 : y i₀ = a i₀ + (p - ∑ i, a i) := Function.update_self i₀ _ a
      linarith
    have hy_eq : y = a :=
      hPO.eq_of_le ⟨fun i ↦ (hPO.mem.1 i).trans (hy_le i), hy_sum.le⟩ hy_le
    have hi₀ := congrFun hy_eq i₀
    simp only [y, Function.update_self] at hi₀; linarith
  · rintro ⟨hd_le, hsum_eq⟩
    refine ⟨⟨hd_le, hsum_eq.le⟩, fun y hy hle ↦ ?_⟩
    have hsum_ay : ∑ i : ι, a i = ∑ i : ι, y i :=
      le_antisymm (Finset.sum_le_sum fun i _ ↦ hle i) (hsum_eq.symm ▸ hy.2)
    have hall := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hle i).mp hsum_ay
    ext i; exact (hall i (Finset.mem_univ i)).symm

/-- On `[Nonempty ι]`, whenever `∑ j, d j ≤ p`, `equalSurplusAlloc d p` is strongly Pareto optimal
on `tuBargainingSet d p`. -/
theorem isParetoOptimalOn_equalSurplusAlloc {d : ι → ℝ} {p : ℝ} (hp : ∑ j, d j ≤ p) :
    IsParetoOptimalOn (tuBargainingSet d p) (equalSurplusAlloc d p) :=
  isParetoOptimalOn_tuBargainingSet_iff.mpr ⟨le_equalSurplusAlloc hp, sum_equalSurplusAlloc d p⟩

/-- Closed-form Nash bargaining solution on `tuBargainingSet d p`: for `[Nonempty ι]` and any
feasible budget `∑ j, d j ≤ p`, `a` is a Nash bargaining solution of `(tuBargainingSet d p, d)` if
and only if `a = equalSurplusAlloc d p`. -/
theorem isNashBargainingSol_tuBargainingSet_iff {d : ι → ℝ} {p : ℝ} (hp : ∑ j, d j ≤ p)
    {a : ι → ℝ} : IsNashBargainingSol (tuBargainingSet d p) d a ↔ a = equalSurplusAlloc d p := by
  rcases eq_or_lt_of_le hp with hsum_eq | hsum_lt
  · rw [tuBargainingSet_eq_singleton_of_sum_eq hsum_eq, equalSurplusAlloc_of_sum_eq hsum_eq]
    refine ⟨fun h ↦ Set.mem_singleton_iff.mp h.mem, fun ha ↦ ?_⟩
    rw [ha]
    exact ⟨⟨Set.mem_singleton d, fun _ ↦ le_rfl⟩, fun y ⟨hy, _⟩ ↦ by
      rw [Set.mem_singleton_iff.mp hy]⟩
  · classical
    let s : ℝ := p - ∑ j : ι, d j
    have hs_pos : 0 < s := sub_pos.mpr hsum_lt
    let S₀ : Set (ι → ℝ) := tuBargainingSet 0 s
    have hS₀_prob : IsBargainingProblem S₀ 0 :=
      isBargainingProblem_tuBargainingSet_iff.mpr
        (by simpa only [Pi.zero_apply, Finset.sum_const_zero] using hs_pos)
    let uStar : ι → ℝ := nashBargainingSol S₀ 0
    have huStar : IsNashBargainingSol S₀ 0 uStar := hS₀_prob.isNashBargainingSol_nashBargainingSol
    have huStar_const : ∀ i j : ι, uStar i = uStar j := fun i j ↦
      huStar.eq_of_swap_invariant hS₀_prob.convex hS₀_prob.exists_strict rfl fun y hy ↦
        ⟨fun k ↦ hy.1 (Equiv.swap i j k),
         by simpa only [Function.comp_apply, Equiv.sum_comp (Equiv.swap i j) y] using hy.2⟩
    have huStar_sum : ∑ k : ι, uStar k = s :=
      (isParetoOptimalOn_tuBargainingSet_iff.mp (huStar.isParetoOptimalOn hS₀_prob.exists_strict)).2
    have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have huStar_val : ∀ i : ι, uStar i = s / (Fintype.card ι : ℝ) := fun i ↦
      eq_div_of_mul_eq hcard_ne <| calc
        uStar i * (Fintype.card ι : ℝ) = ∑ _k : ι, uStar i := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
        _ = ∑ k : ι, uStar k := Finset.sum_congr rfl fun k _ ↦ (huStar_const k i).symm
        _ = s := huStar_sum
    have himg : posAffine 1 d '' S₀ = tuBargainingSet d p := by
      change posAffine (fun _ ↦ (1 : ℝ)) d '' tuBargainingSet 0 s = tuBargainingSet d p
      rw [image_posAffine_const_tuBargainingSet zero_lt_one d 0 s]; congr 1
      · ext i; simp only [posAffine_apply, Pi.zero_apply, mul_zero, zero_add]
      · simp only [s, one_mul, sub_add_cancel]
    have hd_shift : posAffine 1 d 0 = d := by
      ext i; simp only [posAffine_apply, Pi.one_apply, Pi.zero_apply, mul_zero, zero_add]
    have huStar_shift : posAffine 1 d uStar = equalSurplusAlloc d p := by
      ext i; simp only [posAffine_apply, Pi.one_apply, one_mul, huStar_val i,
        equalSurplusAlloc_apply, s]; ring
    have heq_sol : IsNashBargainingSol (tuBargainingSet d p) d (equalSurplusAlloc d p) := by
      simpa only [himg, hd_shift, huStar_shift] using
        (isNashBargainingSol_posAffine_iff (S := S₀) (d := 0) (x := uStar) (α := 1) (β := d)
          fun _ ↦ zero_lt_one).mpr huStar
    have hprob_dp := isBargainingProblem_tuBargainingSet_iff.mpr hsum_lt
    exact ⟨fun ha ↦ ha.eq_of_convex hprob_dp.convex hprob_dp.exists_strict heq_sol,
      fun ha ↦ ha ▸ heq_sol⟩

/-- Sharp AM-GM upper bound on `tuBargainingSet d p`: for `[Nonempty ι]` and
`a ∈ tuBargainingSet d p`,
`nashProduct d a ≤ ((p - ∑ j, d j) / Fintype.card ι) ^ Fintype.card ι`. -/
theorem nashProduct_le_pow_div_card_of_mem_tuBargainingSet {d : ι → ℝ} {p : ℝ} {a : ι → ℝ}
    (ha : a ∈ tuBargainingSet d p) :
    nashProduct d a ≤ ((p - ∑ j, d j) / (Fintype.card ι : ℝ)) ^ Fintype.card ι := by
  have hp : ∑ j, d j ≤ p := nonempty_tuBargainingSet_iff.mp ⟨a, ha⟩
  rw [← nashProduct_equalSurplusAlloc]
  exact ((isNashBargainingSol_tuBargainingSet_iff hp).mpr rfl).nashProduct_le ⟨ha, ha.1⟩

/-- Subset IIA for `equalSurplusAlloc` on any subset `T ⊆ tuBargainingSet d p` containing
`equalSurplusAlloc d p`. -/
theorem isNashBargainingSol_of_subset_tuBargainingSet {d : ι → ℝ} {p : ℝ} {T : Set (ι → ℝ)}
    (hp : ∑ j, d j ≤ p) (hT : T ⊆ tuBargainingSet d p) (hmem : equalSurplusAlloc d p ∈ T) :
    IsNashBargainingSol T d (equalSurplusAlloc d p) :=
  ((isNashBargainingSol_tuBargainingSet_iff hp).mpr rfl).of_subset hT hmem

end NonemptyTransferableUtility

/-! ### 4. Cooperative transferable-utility core and standalone-coalition games -/

section CooperativeCore

variable {ι : Type*} [Fintype ι]

/-- An allocation `a : ι → ℝ` belongs to the cooperative transferable-utility core of
`v : Finset ι → ℝ` if `∑ i, a i = v Finset.univ` (efficiency) and `v C ≤ ∑ i ∈ C, a i` for every
coalition `C : Finset ι` (coalitional rationality). -/
def InCore (v : Finset ι → ℝ) (a : ι → ℝ) : Prop :=
  ∑ i, a i = v Finset.univ ∧ ∀ C : Finset ι, v C ≤ ∑ i ∈ C, a i

/-- Definitional equality for `GameTheory.InCore`. -/
theorem inCore_def (v : Finset ι → ℝ) (a : ι → ℝ) :
    InCore v a = (∑ i, a i = v Finset.univ ∧ ∀ C : Finset ι, v C ≤ ∑ i ∈ C, a i) := rfl

/-- Logical characterization of `InCore`. -/
@[simp, grind =]
theorem inCore_iff {v : Finset ι → ℝ} {a : ι → ℝ} :
    InCore v a ↔ ∑ i, a i = v Finset.univ ∧ ∀ C : Finset ι, v C ≤ ∑ i ∈ C, a i := Iff.rfl

/-- Grand-coalition efficiency `∑ i, a i = v Finset.univ` for a core allocation. -/
theorem InCore.sum_univ {v : Finset ι → ℝ} {a : ι → ℝ} (h : InCore v a) :
    ∑ i, a i = v Finset.univ := h.1

/-- Coalitional rationality `v C ≤ ∑ i ∈ C, a i` for a core allocation. -/
theorem InCore.coalition_le {v : Finset ι → ℝ} {a : ι → ℝ} (h : InCore v a) (C : Finset ι) :
    v C ≤ ∑ i ∈ C, a i := h.2 C

/-- Nonemptiness of the core requires `v ∅ ≤ 0`. -/
theorem InCore.empty_nonpos {v : Finset ι → ℝ} {a : ι → ℝ} (h : InCore v a) : v ∅ ≤ 0 := by
  simpa only [Finset.sum_empty] using h.coalition_le ∅

/-- Individual rationality `v {i} ≤ a i` for every player `i` at any core allocation `a`. -/
theorem InCore.singleton_le {v : Finset ι → ℝ} {a : ι → ℝ} (h : InCore v a) (i : ι) :
    v {i} ≤ a i := by
  simpa only [Finset.sum_singleton] using h.coalition_le {i}

/-- Every core allocation of `v` belongs to `tuBargainingSet (fun i ↦ v {i}) (v Finset.univ)`. -/
theorem InCore.mem_tuBargainingSet {v : Finset ι → ℝ} {a : ι → ℝ} (h : InCore v a) :
    a ∈ tuBargainingSet (fun i ↦ v {i}) (v Finset.univ) :=
  ⟨h.singleton_le, h.sum_univ.le⟩

/-- Every core allocation of `v` is strongly Pareto optimal on
`tuBargainingSet (fun i ↦ v {i}) (v Finset.univ)`. -/
theorem InCore.isParetoOptimalOn_tuBargainingSet {v : Finset ι → ℝ} {a : ι → ℝ} (h : InCore v a) :
    IsParetoOptimalOn (tuBargainingSet (fun i ↦ v {i}) (v Finset.univ)) a := by
  refine ⟨h.mem_tuBargainingSet, fun y hy hle ↦ ?_⟩
  have hsum : ∑ i : ι, a i = ∑ i : ι, y i :=
    le_antisymm (Finset.sum_le_sum fun i _ ↦ hle i) (h.sum_univ.symm ▸ hy.2)
  have hall := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hle i).mp hsum
  ext i; exact (hall i (Finset.mem_univ i)).symm

/-- The core `{a | InCore v a}` of any characteristic function `v` is convex over `ℝ`. -/
theorem convex_setOf_inCore (v : Finset ι → ℝ) : Convex ℝ {a : ι → ℝ | InCore v a} := by
  intro x hx y hy α β hα hβ hαβ
  refine ⟨?_, fun C ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.1, hy.1]
    linear_combination v Finset.univ * hαβ
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact le_convex hα hβ hαβ (hx.2 C) (hy.2 C)

/-- The core `{a | InCore v a}` of any characteristic function `v` is compact in `ι → ℝ`. -/
theorem isCompact_setOf_inCore (v : Finset ι → ℝ) : IsCompact {a : ι → ℝ | InCore v a} := by
  have hclosed : IsClosed {a : ι → ℝ | InCore v a} := by
    have h1 : IsClosed {a : ι → ℝ | ∑ i, a i = v Finset.univ} :=
      isClosed_eq (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i)
        continuous_const
    have h2 : IsClosed {a : ι → ℝ | ∀ C : Finset ι, v C ≤ ∑ i ∈ C, a i} := by
      simpa only [Set.ofPred_forall] using isClosed_iInter fun C ↦
        isClosed_le continuous_const (continuous_finsetSum C fun i _ ↦ continuous_apply i)
    exact h1.inter h2
  exact (isCompact_tuBargainingSet (fun i ↦ v {i}) (v Finset.univ)).of_isClosed_subset hclosed
    fun _ ha ↦ ha.mem_tuBargainingSet

end CooperativeCore

section StandaloneCoalitionGame

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Standalone-vs-grand-coalition cooperative game: worth `p` on `Finset.univ` and additive
standalone worth `∑ i ∈ C, d i` on every proper coalition `C ≠ Finset.univ`. -/
def standaloneCoalitionGame (d : ι → ℝ) (p : ℝ) (C : Finset ι) : ℝ :=
  if C = Finset.univ then p else ∑ i ∈ C, d i

/-- Definitional equality for `GameTheory.standaloneCoalitionGame`. -/
theorem standaloneCoalitionGame_def (d : ι → ℝ) (p : ℝ) :
    standaloneCoalitionGame d p = fun C ↦ if C = Finset.univ then p else ∑ i ∈ C, d i := rfl

/-- Evaluation of `standaloneCoalitionGame`. -/
@[grind =]
theorem standaloneCoalitionGame_apply (d : ι → ℝ) (p : ℝ) (C : Finset ι) :
    standaloneCoalitionGame d p C = if C = Finset.univ then p else ∑ i ∈ C, d i := rfl

/-- Grand-coalition evaluation of `standaloneCoalitionGame`. -/
@[simp]
theorem standaloneCoalitionGame_univ (d : ι → ℝ) (p : ℝ) :
    standaloneCoalitionGame d p Finset.univ = p := by
  simp only [standaloneCoalitionGame_apply, ↓reduceIte]

/-- Proper-coalition evaluation of `standaloneCoalitionGame` (`C ≠ Finset.univ`). -/
theorem standaloneCoalitionGame_of_ne_univ (d : ι → ℝ) (p : ℝ) {C : Finset ι}
    (hC : C ≠ Finset.univ) : standaloneCoalitionGame d p C = ∑ i ∈ C, d i := by
  simp only [standaloneCoalitionGame_apply, hC, ↓reduceIte]

/-- On `[Nonempty ι]`, whenever `∑ i, d i ≤ p`, `equalSurplusAlloc d p` lies in the core of
`standaloneCoalitionGame d p`. -/
theorem inCore_standaloneCoalitionGame_equalSurplusAlloc [Nonempty ι] {d : ι → ℝ} {p : ℝ}
    (hp : ∑ i, d i ≤ p) : InCore (standaloneCoalitionGame d p) (equalSurplusAlloc d p) := by
  refine ⟨by rw [standaloneCoalitionGame_univ, sum_equalSurplusAlloc], fun C ↦ ?_⟩
  by_cases hC : C = Finset.univ
  · subst hC; rw [standaloneCoalitionGame_univ, sum_equalSurplusAlloc]
  · rw [standaloneCoalitionGame_of_ne_univ d p hC]
    exact Finset.sum_le_sum fun i _ ↦ le_equalSurplusAlloc hp i

/-- On `[Nontrivial ι]`, every singleton `{i}` is a proper coalition with standalone worth `d i`. -/
@[simp]
theorem standaloneCoalitionGame_singleton [Nontrivial ι] (d : ι → ℝ) (p : ℝ) (i : ι) :
    standaloneCoalitionGame d p {i} = d i := by
  obtain ⟨j, hji⟩ := exists_ne i
  have hne : ({i} : Finset ι) ≠ Finset.univ := fun heq ↦
    hji (Finset.mem_singleton.mp (heq ▸ Finset.mem_univ j))
  rw [standaloneCoalitionGame_of_ne_univ d p hne, Finset.sum_singleton]

/-- Exact core characterization for `standaloneCoalitionGame d p` when `[Nontrivial ι]` (`|ι| ≥ 2`):
`InCore (standaloneCoalitionGame d p) a ↔ (∀ i, d i ≤ a i) ∧ ∑ i, a i = p`. -/
theorem inCore_standaloneCoalitionGame_iff [Nontrivial ι] {d : ι → ℝ} {p : ℝ} {a : ι → ℝ} :
    InCore (standaloneCoalitionGame d p) a ↔ (∀ i, d i ≤ a i) ∧ ∑ i, a i = p := by
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, by simpa only [standaloneCoalitionGame_univ] using h.sum_univ⟩,
    fun ⟨hd_le, hsum⟩ ↦ ⟨by rw [standaloneCoalitionGame_univ, hsum], fun C ↦ ?_⟩⟩
  · have hi := h.singleton_le i; rwa [standaloneCoalitionGame_singleton] at hi
  · by_cases hC : C = Finset.univ
    · subst hC; rw [standaloneCoalitionGame_univ, hsum]
    · rw [standaloneCoalitionGame_of_ne_univ d p hC]
      exact Finset.sum_le_sum fun i _ ↦ hd_le i

/-- Core nonemptiness characterization for `standaloneCoalitionGame d p` when `[Nontrivial ι]`:
`(∃ a, InCore (standaloneCoalitionGame d p) a) ↔ ∑ i, d i ≤ p`. -/
theorem exists_inCore_standaloneCoalitionGame_iff [Nontrivial ι] {d : ι → ℝ} {p : ℝ} :
    (∃ a, InCore (standaloneCoalitionGame d p) a) ↔ ∑ i, d i ≤ p :=
  ⟨fun ⟨_, ha⟩ ↦
    let ⟨hd_le, hsum⟩ := inCore_standaloneCoalitionGame_iff.mp ha
    (Finset.sum_le_sum fun i _ ↦ hd_le i).trans hsum.le,
   fun hp ↦ ⟨equalSurplusAlloc d p, inCore_standaloneCoalitionGame_equalSurplusAlloc hp⟩⟩

end StandaloneCoalitionGame

/-! ### 5. Explicit finite-player benchmarks and sharpness counterexamples -/

section WitnessesAndSharpness

/-- Asymmetric two-player TU benchmark (`d = ![1, 3]`, `p = 10`): the equal-surplus allocation is
`![4, 6]`. -/
theorem equalSurplusAlloc_fin_two_benchmark :
    equalSurplusAlloc ![1, 3] 10 = ![(4 : ℝ), 6] := by
  ext i; fin_cases i <;>
    simp only [equalSurplusAlloc_apply, Fin.sum_univ_two, Fintype.card_fin, Fin.zero_eta,
      Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num

/-- On `(tuBargainingSet ![1, 3] 10, ![1, 3])`, `![4, 6]` is the unique Nash bargaining solution. -/
theorem isNashBargainingSol_fin_two_benchmark_iff (a : Fin 2 → ℝ) :
    IsNashBargainingSol (tuBargainingSet ![1, 3] 10) ![1, 3] a ↔ a = ![(4 : ℝ), 6] := by
  rw [isNashBargainingSol_tuBargainingSet_iff, equalSurplusAlloc_fin_two_benchmark]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

/-- `![4, 6]` lies in `InCore (standaloneCoalitionGame ![1, 3] 10)` with Nash product `9`. -/
theorem inCore_fin_two_benchmark_equalSurplus :
    InCore (standaloneCoalitionGame ![1, 3] 10) ![(4 : ℝ), 6] ∧
      nashProduct ![1, 3] ![(4 : ℝ), 6] = 9 := by
  refine ⟨?_, by simp only [nashProduct_def, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]; norm_num⟩
  rw [← equalSurplusAlloc_fin_two_benchmark]
  refine inCore_standaloneCoalitionGame_equalSurplusAlloc ?_
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

/-- Strict separation of `InCore` and `IsParetoOptimalOn` from `IsNashBargainingSol` on `Fin 2`:
`![2, 8]` belongs to `InCore (standaloneCoalitionGame ![1, 3] 10)` and is strongly Pareto optimal on
`tuBargainingSet ![1, 3] 10`, yet has Nash product `5 < 9` and is not a Nash bargaining solution. -/
theorem inCore_and_not_isNashBargainingSol_fin_two_benchmark :
    InCore (standaloneCoalitionGame ![1, 3] 10) ![(2 : ℝ), 8] ∧
      IsParetoOptimalOn (tuBargainingSet ![1, 3] 10) ![(2 : ℝ), 8] ∧
      nashProduct ![1, 3] ![(2 : ℝ), 8] = 5 ∧
      ¬ IsNashBargainingSol (tuBargainingSet ![1, 3] 10) ![1, 3] ![(2 : ℝ), 8] := by
  have hcond : (∀ i : Fin 2, (![1, 3] : Fin 2 → ℝ) i ≤ (![(2 : ℝ), 8] : Fin 2 → ℝ) i) ∧
      ∑ i : Fin 2, (![(2 : ℝ), 8] : Fin 2 → ℝ) i = 10 :=
    ⟨fun i ↦ by fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> norm_num,
     by simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num⟩
  refine ⟨inCore_standaloneCoalitionGame_iff.mpr hcond,
    isParetoOptimalOn_tuBargainingSet_iff.mpr hcond,
    by simp only [nashProduct_def, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num, ?_⟩
  rw [isNashBargainingSol_fin_two_benchmark_iff]
  intro heq; have h0 := congrFun heq 0; simp only [Matrix.cons_val_zero] at h0; norm_num at h0

/-- Two-player strict budget deficit (`p < d 0 + d 1`): `tuBargainingSet d p` is empty. -/
theorem tuBargainingSet_fin_two_eq_empty {d : Fin 2 → ℝ} {p : ℝ} (hp : p < d 0 + d 1) :
    tuBargainingSet d p = ∅ := by
  rw [tuBargainingSet_eq_empty_iff, Fin.sum_univ_two]; exact hp

/-- Two-player strict budget deficit (`p < d 0 + d 1`): the core of `standaloneCoalitionGame d p`
is empty. -/
theorem not_exists_inCore_standaloneCoalitionGame_fin_two {d : Fin 2 → ℝ} {p : ℝ}
    (hp : p < d 0 + d 1) : ¬ ∃ a, InCore (standaloneCoalitionGame d p) a := by
  rw [exists_inCore_standaloneCoalitionGame_iff, Fin.sum_univ_two, not_le]; exact hp

/-- Sharpness of convexity (`Convex ℝ S`) in `existsUnique_isNashBargainingSol` and
`IsNashBargainingSol.eq_of_swap_invariant`: on the compact swap-invariant non-convex two-point set
`{![2, 1], ![1, 2]}` with `d = 0`, both `![2, 1]` and `![1, 2]` are distinct Nash bargaining
solutions with unequal coordinates. -/
theorem exists_distinct_isNashBargainingSol_nonconvex_fin_two :
    let S : Set (Fin 2 → ℝ) := {![2, 1], ![1, 2]}
    IsCompact S ∧ (∃ x₀ ∈ S, ∀ i, (0 : Fin 2 → ℝ) i < x₀ i) ∧
      (∀ y ∈ S, y ∘ Equiv.swap (0 : Fin 2) 1 ∈ S) ∧
      IsNashBargainingSol S 0 ![2, 1] ∧ IsNashBargainingSol S 0 ![1, 2] ∧
      (![2, 1] : Fin 2 → ℝ) ≠ ![1, 2] := by
  intro S
  have hcomp : IsCompact S := (Set.finite_singleton _ |>.insert _).isCompact
  have hstrict : ∃ x₀ ∈ S, ∀ i, (0 : Fin 2 → ℝ) i < x₀ i :=
    ⟨![2, 1], Or.inl rfl, fun i ↦ by fin_cases i <;>
      simp only [Pi.zero_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> norm_num⟩
  have hswap : ∀ y ∈ S, y ∘ Equiv.swap (0 : Fin 2) 1 ∈ S := by
    rintro y (rfl | rfl)
    · exact Or.inr (by ext i; fin_cases i <;> rfl)
    · exact Or.inl (by ext i; fin_cases i <;> rfl)
  have hnp1 : nashProduct 0 (![2, 1] : Fin 2 → ℝ) = 2 := by
    simp only [nashProduct_def, Fin.prod_univ_two, Pi.zero_apply, sub_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num
  have hnp2 : nashProduct 0 (![1, 2] : Fin 2 → ℝ) = 2 := by
    simp only [nashProduct_def, Fin.prod_univ_two, Pi.zero_apply, sub_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num
  have hsol1 : IsNashBargainingSol S 0 ![2, 1] :=
    ⟨⟨Or.inl rfl, fun i ↦ by fin_cases i <;> simp only [Pi.zero_apply, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num⟩,
     fun y ⟨hy, _⟩ ↦ by rcases hy with rfl | rfl <;> rw [hnp1]; rw [hnp2]⟩
  have hsol2 : IsNashBargainingSol S 0 ![1, 2] :=
    ⟨⟨Or.inr rfl, fun i ↦ by fin_cases i <;> simp only [Pi.zero_apply, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num⟩,
     fun y ⟨hy, _⟩ ↦ by rcases hy with rfl | rfl <;> rw [hnp2]; rw [hnp1]⟩
  refine ⟨hcomp, hstrict, hswap, hsol1, hsol2, fun h ↦ ?_⟩
  have h0 := congrFun h 0; simp only [Matrix.cons_val_zero] at h0; norm_num at h0

/-- Sharpness of strict individual rationality (`∃ x₀ ∈ S, ∀ i, d i < x₀ i`) in
`existsUnique_isNashBargainingSol` and `IsNashBargainingSol.isParetoOptimalOn`: on the compact
convex segment `S = {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = 0}` with `d = 0`, both `![0, 0]`
and `![1, 0]` are Nash bargaining solutions, and `![0, 0]` is not strongly Pareto optimal on `S`. -/
theorem exists_isNashBargainingSol_not_isParetoOptimalOn_degenerate_fin_two :
    let S : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = 0}
    IsCompact S ∧ Convex ℝ S ∧ IsNashBargainingSol S 0 ![0, 0] ∧
      IsNashBargainingSol S 0 ![1, 0] ∧ ¬ IsParetoOptimalOn S ![0, 0] := by
  intro S
  have hS_eq : S = Set.pi Set.univ ![Set.Icc (0 : ℝ) 1, Set.Icc (0 : ℝ) 0] := by
    ext x
    simp only [S, Set.mem_ofPred_eq, Set.mem_univ_pi, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_Icc, le_antisymm_iff]
    tauto
  have hcomp : IsCompact S :=
    hS_eq ▸ isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc
  have hconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    simp only [S, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    exact ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      convex_le ha hb hab hx.2.1 hy.2.1, by rw [hx.2.2, hy.2.2]; ring⟩
  have hnp_zero : ∀ y ∈ S, nashProduct 0 y = 0 := fun y hy ↦ by
    simp only [nashProduct_def, Fin.prod_univ_two, Pi.zero_apply, sub_zero, hy.2.2, mul_zero]
  have h0_mem : (![0, 0] : Fin 2 → ℝ) ∈ individuallyRationalSet S 0 := by
    refine ⟨⟨by norm_num, by norm_num, rfl⟩, fun i ↦ ?_⟩
    fin_cases i <;> simp only [Pi.zero_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, le_rfl]
  have h1_mem : (![1, 0] : Fin 2 → ℝ) ∈ individuallyRationalSet S 0 := by
    refine ⟨⟨by norm_num, by norm_num, rfl⟩, fun i ↦ ?_⟩
    fin_cases i <;> simp only [Pi.zero_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> norm_num
  refine ⟨hcomp, hconv,
    ⟨h0_mem, fun y hy ↦ by rw [hnp_zero y hy.1, hnp_zero _ h0_mem.1]⟩,
    ⟨h1_mem, fun y hy ↦ by rw [hnp_zero y hy.1, hnp_zero _ h1_mem.1]⟩, fun hPO ↦ ?_⟩
  have heq : (![1, 0] : Fin 2 → ℝ) = ![0, 0] := hPO.eq_of_le h1_mem.1 fun i ↦ by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> norm_num
  have h0 := congrFun heq 0; simp only [Matrix.cons_val_zero] at h0; norm_num at h0

/-- Sharpness of `[Nontrivial ι]` in `exists_inCore_standaloneCoalitionGame_iff`: on the
single-player type `Fin 1` with `d = ![1]` and `p = 0 < ∑ i, d i`, `![0]` lies in
`InCore (standaloneCoalitionGame ![1] 0)` because `{0} = Finset.univ`. -/
theorem inCore_standaloneCoalitionGame_fin_one_deficit :
    InCore (standaloneCoalitionGame ![(1 : ℝ)] 0) ![(0 : ℝ)] ∧
      (0 : ℝ) < ∑ i : Fin 1, (![(1 : ℝ)] : Fin 1 → ℝ) i := by
  refine ⟨⟨by simp only [Fin.sum_univ_one, Matrix.cons_val_zero, standaloneCoalitionGame_univ],
    fun C ↦ ?_⟩, by simp only [Fin.sum_univ_one, Matrix.cons_val_zero, zero_lt_one]⟩
  by_cases hC : C = Finset.univ
  · subst hC
    simp only [standaloneCoalitionGame_univ, Fin.sum_univ_one, Matrix.cons_val_zero, le_rfl]
  · have hC_empty : C = ∅ := by
      ext i; fin_cases i; simp only [Fin.zero_eta, Finset.notMem_empty, iff_false]
      exact fun h0 ↦ hC (by
        ext j; fin_cases j; simpa only [Fin.zero_eta, Finset.mem_univ, iff_true] using h0)
    subst hC_empty; simp only [standaloneCoalitionGame_of_ne_univ _ _ hC, Finset.sum_empty, le_rfl]

/-- Three-player symmetric majority characteristic function on `Fin 3`: worth `1` on coalitions of
cardinality at least `2` and `0` otherwise. -/
def majorityCoalitionGame (C : Finset (Fin 3)) : ℝ := if 2 ≤ C.card then 1 else 0

/-- Sharpness of standalone coalitional structure for core nonemptiness: `majorityCoalitionGame` on
`Fin 3` satisfies `∑ i, v {i} = 0 < 1 = v Finset.univ`, yet its core is empty. -/
theorem not_exists_inCore_majorityCoalitionGame :
    (∑ i : Fin 3, majorityCoalitionGame {i} < majorityCoalitionGame Finset.univ) ∧
      ¬ ∃ a : Fin 3 → ℝ, InCore majorityCoalitionGame a := by
  have hsing : ∀ i : Fin 3, majorityCoalitionGame {i} = 0 := fun i ↦ by
    simp only [majorityCoalitionGame, Finset.card_singleton, Nat.not_ofNat_le_one, ↓reduceIte]
  have huniv : majorityCoalitionGame Finset.univ = 1 := by norm_num [majorityCoalitionGame]
  refine ⟨by simp only [hsing, Finset.sum_const_zero, huniv, zero_lt_one], ?_⟩
  rintro ⟨a, ha_univ, ha_coal⟩; rw [huniv, Fin.sum_univ_three] at ha_univ
  linarith [show 1 ≤ a 0 + a 1 by simpa [majorityCoalitionGame] using ha_coal {0, 1},
    show 1 ≤ a 1 + a 2 by simpa [majorityCoalitionGame] using ha_coal {1, 2},
    show 1 ≤ a 0 + a 2 by simpa [majorityCoalitionGame] using ha_coal {0, 2}]

/-- `[Nontrivial]` positive witness for `IsNashBargainingSol` on a regular bargaining problem. -/
theorem exists_nontrivial_isNashBargainingSol :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nontrivial ι) (S : Set (ι → ℝ)) (d x : ι → ℝ),
      IsBargainingProblem S d ∧ IsNashBargainingSol S d x :=
  ⟨Fin 2, inferInstance, inferInstance, tuBargainingSet ![1, 3] 10, ![1, 3], ![4, 6],
   by rw [isBargainingProblem_tuBargainingSet_iff, Fin.sum_univ_two]; norm_num,
   (isNashBargainingSol_fin_two_benchmark_iff ![4, 6]).mpr rfl⟩

/-- `[Nontrivial]` negative witness for `IsNashBargainingSol` at a Pareto-optimal feasible point of
a regular bargaining problem. -/
theorem exists_nontrivial_not_isNashBargainingSol :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nontrivial ι) (S : Set (ι → ℝ)) (d x : ι → ℝ),
      IsBargainingProblem S d ∧ IsParetoOptimalOn S x ∧ ¬ IsNashBargainingSol S d x :=
  ⟨Fin 2, inferInstance, inferInstance, tuBargainingSet ![1, 3] 10, ![1, 3], ![2, 8],
   by rw [isBargainingProblem_tuBargainingSet_iff, Fin.sum_univ_two]; norm_num,
   inCore_and_not_isNashBargainingSol_fin_two_benchmark.2.1,
   inCore_and_not_isNashBargainingSol_fin_two_benchmark.2.2.2⟩

/-- `[Nontrivial]` positive witness for `InCore`. -/
theorem exists_nontrivial_inCore :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nontrivial ι) (v : Finset ι → ℝ) (a : ι → ℝ),
      InCore v a :=
  ⟨Fin 2, inferInstance, inferInstance, standaloneCoalitionGame ![1, 3] 10, ![4, 6],
   inCore_fin_two_benchmark_equalSurplus.1⟩

/-- `[Nontrivial]` negative witness for `InCore`. -/
theorem exists_nontrivial_not_inCore :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nontrivial ι) (v : Finset ι → ℝ) (a : ι → ℝ),
      ¬ InCore v a :=
  ⟨Fin 3, inferInstance, inferInstance, majorityCoalitionGame, 0,
   fun h ↦ not_exists_inCore_majorityCoalitionGame.2 ⟨0, h⟩⟩

end WitnessesAndSharpness

end GameTheory
