module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Analysis.Convex.Cone.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Linear Fractional Programming and the Charnes–Cooper Transformation

Reusable theory for conic and inequality-constrained linear fractional programming (LFP) over
`[AddCommGroup E] [Module ℝ E]` and arbitrary constraint index type `ι : Type*`:
Charnes–Cooper LP formulation, cone-scaling instances, forward/inverse perspective bijection,
optimality and `sInf`/`sSup` equivalences, `0 ≤ t` homogenization, ray monotonicity, topological
closure, and concrete `Fin 2 → ℝ` solved and sharpness witnesses.

## Main declarations

- **Formulation & cones**: `PaperLib.Optimization.lfpObj`, `PaperLib.Optimization.lfpFeasible`,
  `PaperLib.Optimization.convex_lfpFeasible`, `PaperLib.Optimization.charnesCooperObj`,
  `PaperLib.Optimization.charnesCooperObjLinear`, `PaperLib.Optimization.charnesCooperFeasible`,
  `PaperLib.Optimization.convex_charnesCooperFeasible`, `PaperLib.Optimization.isCone_univ`,
  `PaperLib.Optimization.isCone_convexCone`, `PaperLib.Optimization.isCone_pointedCone`,
  `PaperLib.Optimization.isCone_nonnegOrthant`.
- **Bijection & optimality**: `PaperLib.Optimization.charnesCooperMap`,
  `PaperLib.Optimization.charnesCooperInv`, `PaperLib.Optimization.bijOn_charnesCooperMap`,
  `PaperLib.Optimization.charnesCooperEquiv`,
  `PaperLib.Optimization.image_lfpObj_eq_image_charnesCooperObj`,
  `PaperLib.Optimization.isMinOn_lfpObj_iff_charnesCooper`,
  `PaperLib.Optimization.isMaxOn_lfpObj_iff_charnesCooper`,
  `PaperLib.Optimization.sInf_lfpObj_eq_sInf_charnesCooperObj`,
  `PaperLib.Optimization.sSup_lfpObj_eq_sSup_charnesCooperObj`.
- **Homogenization & closure**: `PaperLib.Optimization.charnesCooperHomogFeasible`,
  `PaperLib.Optimization.add_smul_mem_lfpFeasible_of_homog_zero`,
  `PaperLib.Optimization.antitoneOn_lfpObj_ray_of_le`,
  `PaperLib.Optimization.monotoneOn_lfpObj_ray_of_le`, `PaperLib.Optimization.tendsto_lfpObj_ray`,
  `PaperLib.Optimization.sInf_lfpObj_eq_sInf_charnesCooperHomog`,
  `PaperLib.Optimization.sSup_lfpObj_eq_sSup_charnesCooperHomog`,
  `PaperLib.Optimization.isClosed_charnesCooperHomogFeasible`,
  `PaperLib.Optimization.closure_charnesCooperFeasible_eq_homog`.

## References

* Hamidreza Bakhshzad Mahmoodi, MohammadJavad Salehi, Antti Tolli, *Low-Complexity Multi-Antenna
  Coded Caching Using Location-Aware Placement Delivery Arrays*, arXiv:2305.06858 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Optimization

/-! ### 1. Linear fractional programs and Charnes–Cooper LP formulation -/

section Formulation

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*}

/-- Objective function `(c x + α) / (d x + β)` of a linear fractional program. -/
noncomputable def lfpObj (c d : E →ₗ[ℝ] ℝ) (α β : ℝ) (x : E) : ℝ :=
  (c x + α) / (d x + β)

/-- Definitional equality for `lfpObj`. -/
theorem lfpObj_def (c d : E →ₗ[ℝ] ℝ) (α β : ℝ) :
    lfpObj c d α β = fun x ↦ (c x + α) / (d x + β) := by rfl

/-- Evaluation of `lfpObj` at `x`. -/
@[simp, grind =]
theorem lfpObj_apply (c d : E →ₗ[ℝ] ℝ) (α β : ℝ) (x : E) :
    lfpObj c d α β x = (c x + α) / (d x + β) := by rfl

/-- Feasible set of a conic and inequality-constrained linear fractional program. -/
def lfpFeasible (K : Set E) (A : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (d : E →ₗ[ℝ] ℝ) (β : ℝ) : Set E :=
  {x ∈ K | (∀ i, A i x ≤ b i) ∧ 0 < d x + β}

/-- Definitional equality for `lfpFeasible`. -/
theorem lfpFeasible_def (K : Set E) (A : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (d : E →ₗ[ℝ] ℝ) (β : ℝ) :
    lfpFeasible K A b d β = {x ∈ K | (∀ i, A i x ≤ b i) ∧ 0 < d x + β} := by rfl

section FormVars
variable {K : Set E} {A : ι → E →ₗ[ℝ] ℝ} {b : ι → ℝ} {d : E →ₗ[ℝ] ℝ} {β : ℝ}

/-- Membership characterization for `lfpFeasible`. -/
@[grind =]
theorem mem_lfpFeasible_iff {x : E} :
    x ∈ lfpFeasible K A b d β ↔ x ∈ K ∧ (∀ i, A i x ≤ b i) ∧ 0 < d x + β := by rfl

/-- Every point in `lfpFeasible` lies in `K`. -/
theorem mem_cone_of_mem_lfpFeasible {x : E} (hx : x ∈ lfpFeasible K A b d β) : x ∈ K := hx.1

/-- Every point in `lfpFeasible` satisfies `A i x ≤ b i`. -/
theorem ineq_le_of_mem_lfpFeasible {x : E} (hx : x ∈ lfpFeasible K A b d β) (i : ι) :
    A i x ≤ b i := hx.2.1 i

/-- Every point in `lfpFeasible` has strictly positive denominator `0 < d x + β`. -/
theorem denom_pos_of_mem_lfpFeasible {x : E} (hx : x ∈ lfpFeasible K A b d β) :
    0 < d x + β := hx.2.2

end FormVars

/-- If `K` is convex, then `lfpFeasible K A b d β` is convex. -/
theorem convex_lfpFeasible {K : Set E} (hK : Convex ℝ K) (A : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (d : E →ₗ[ℝ] ℝ) (β : ℝ) : Convex ℝ (lfpFeasible K A b d β) := by
  rintro x hx y hy s t hs ht hst; rw [mem_lfpFeasible_iff] at hx hy ⊢
  refine ⟨hK hx.1 hy.1 hs ht hst, fun i ↦ ?_, ?_⟩
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc s * A i x + t * A i y ≤ s * b i + t * b i :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.2.1 i) hs)
          (mul_le_mul_of_nonneg_left (hy.2.1 i) ht)
      _ = b i := by rw [← add_mul, hst, one_mul]
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hlin : s * d x + t * d y + β = s * (d x + β) + t * (d y + β) := by
      calc s * d x + t * d y + β = s * d x + t * d y + (s + t) * β := by rw [hst, one_mul]
        _ = s * (d x + β) + t * (d y + β) := by ring
    rw [hlin]
    rcases eq_or_lt_of_le hs with rfl | hs'
    · rw [zero_add] at hst; rw [hst]; simp [hy.2.2]
    · exact add_pos_of_pos_of_nonneg (mul_pos hs' hx.2.2) (mul_nonneg ht hy.2.2.le)

/-- Transformed linear objective `c p.1 + p.2 * α` of the Charnes–Cooper LP on `E × ℝ`. -/
def charnesCooperObj (c : E →ₗ[ℝ] ℝ) (α : ℝ) (p : E × ℝ) : ℝ := c p.1 + p.2 * α

/-- Definitional equality for `charnesCooperObj`. -/
theorem charnesCooperObj_def (c : E →ₗ[ℝ] ℝ) (α : ℝ) :
    charnesCooperObj c α = fun p ↦ c p.1 + p.2 * α := by rfl

/-- Evaluation of `charnesCooperObj` at `p`. -/
@[simp, grind =]
theorem charnesCooperObj_apply (c : E →ₗ[ℝ] ℝ) (α : ℝ) (p : E × ℝ) :
    charnesCooperObj c α p = c p.1 + p.2 * α := by rfl

/-- Bundled linear functional representing `charnesCooperObj c α` on `E × ℝ`. -/
def charnesCooperObjLinear (c : E →ₗ[ℝ] ℝ) (α : ℝ) : (E × ℝ) →ₗ[ℝ] ℝ where
  toFun := charnesCooperObj c α
  map_add' p q := by
    change c (p.1 + q.1) + (p.2 + q.2) * α = (c p.1 + p.2 * α) + (c q.1 + q.2 * α)
    rw [map_add]; ring
  map_smul' r p := by
    change c (r • p.1) + (r * p.2) * α = r * (c p.1 + p.2 * α)
    rw [map_smul, smul_eq_mul]; ring

/-- Evaluation of `charnesCooperObjLinear`. -/
@[simp, grind =]
theorem charnesCooperObjLinear_apply (c : E →ₗ[ℝ] ℝ) (α : ℝ) (p : E × ℝ) :
    charnesCooperObjLinear c α p = c p.1 + p.2 * α := by rfl

/-- Coercion of `charnesCooperObjLinear` coincides with `charnesCooperObj`. -/
theorem charnesCooperObjLinear_coe (c : E →ₗ[ℝ] ℝ) (α : ℝ) :
    (charnesCooperObjLinear c α : E × ℝ → ℝ) = charnesCooperObj c α := by rfl

/-- `charnesCooperObj c α` is convex on every convex subset of `E × ℝ`. -/
theorem convexOn_charnesCooperObj {S : Set (E × ℝ)} (hS : Convex ℝ S) (c : E →ₗ[ℝ] ℝ) (α : ℝ) :
    ConvexOn ℝ S (charnesCooperObj c α) := by
  simpa [charnesCooperObjLinear_coe] using (charnesCooperObjLinear c α).convexOn hS

/-- `charnesCooperObj c α` is concave on every convex subset of `E × ℝ`. -/
theorem concaveOn_charnesCooperObj {S : Set (E × ℝ)} (hS : Convex ℝ S) (c : E →ₗ[ℝ] ℝ) (α : ℝ) :
    ConcaveOn ℝ S (charnesCooperObj c α) := by
  simpa [charnesCooperObjLinear_coe] using (charnesCooperObjLinear c α).concaveOn hS

/-- Feasible set of the transformed Charnes–Cooper linear program in `E × ℝ`. -/
def charnesCooperFeasible (K : Set E) (A : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (d : E →ₗ[ℝ] ℝ) (β : ℝ) : Set (E × ℝ) :=
  {p | p.1 ∈ K ∧ 0 < p.2 ∧ (∀ i, A i p.1 ≤ p.2 * b i) ∧ d p.1 + p.2 * β = 1}

/-- Definitional equality for `charnesCooperFeasible`. -/
theorem charnesCooperFeasible_def (K : Set E) (A : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (d : E →ₗ[ℝ] ℝ) (β : ℝ) : charnesCooperFeasible K A b d β =
      {p | p.1 ∈ K ∧ 0 < p.2 ∧ (∀ i, A i p.1 ≤ p.2 * b i) ∧ d p.1 + p.2 * β = 1} := by rfl

/-- Membership characterization for `charnesCooperFeasible`. -/
@[grind =]
theorem mem_charnesCooperFeasible_iff {K : Set E} {A : ι → E →ₗ[ℝ] ℝ} {b : ι → ℝ}
    {d : E →ₗ[ℝ] ℝ} {β : ℝ} {p : E × ℝ} : p ∈ charnesCooperFeasible K A b d β ↔
      p.1 ∈ K ∧ 0 < p.2 ∧ (∀ i, A i p.1 ≤ p.2 * b i) ∧ d p.1 + p.2 * β = 1 := by rfl

private lemma convex_charnesCooper_aux {K : Set E} (hK : Convex ℝ K) {A : ι → E →ₗ[ℝ] ℝ}
    {b : ι → ℝ} {d : E →ₗ[ℝ] ℝ} {β s t : ℝ} {p q : E × ℝ}
    (hp1 : p.1 ∈ K) (hq1 : q.1 ∈ K) (hpA : ∀ i, A i p.1 ≤ p.2 * b i)
    (hqA : ∀ i, A i q.1 ≤ q.2 * b i) (hpd : d p.1 + p.2 * β = 1)
    (hqd : d q.1 + q.2 * β = 1) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (s • p + t • q).1 ∈ K ∧ (∀ i, A i (s • p + t • q).1 ≤ (s • p + t • q).2 * b i) ∧
      d (s • p + t • q).1 + (s • p + t • q).2 * β = 1 := by
  refine ⟨hK hp1 hq1 hs ht hst, fun i ↦ ?_, ?_⟩
  · change A i (s • p.1 + t • q.1) ≤ (s * p.2 + t * q.2) * b i
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hpA i) hs
    have h2 := mul_le_mul_of_nonneg_left (hqA i) ht; nlinarith
  · change d (s • p.1 + t • q.1) + (s * p.2 + t * q.2) * β = 1
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc s * d p.1 + t * d q.1 + (s * p.2 + t * q.2) * β
        = s * (d p.1 + p.2 * β) + t * (d q.1 + q.2 * β) := by ring
      _ = 1 := by rw [hpd, hqd]; linarith

/-- If `K` is convex, then `charnesCooperFeasible K A b d β` is convex in `E × ℝ`. -/
theorem convex_charnesCooperFeasible {K : Set E} (hK : Convex ℝ K) (A : ι → E →ₗ[ℝ] ℝ)
    (b : ι → ℝ) (d : E →ₗ[ℝ] ℝ) (β : ℝ) : Convex ℝ (charnesCooperFeasible K A b d β) := by
  rintro p hp q hq s t hs ht hst; rw [mem_charnesCooperFeasible_iff] at hp hq ⊢
  obtain ⟨h1, h3, h4⟩ := convex_charnesCooper_aux hK hp.1 hq.1 hp.2.2.1 hq.2.2.1
    hp.2.2.2 hq.2.2.2 hs ht hst
  refine ⟨h1, ?_, h3, h4⟩; change 0 < s * p.2 + t * q.2
  rcases eq_or_lt_of_le hs with rfl | hs'
  · rw [zero_add] at hst; rw [hst]; simp [hq.2.1]
  · exact add_pos_of_pos_of_nonneg (mul_pos hs' hp.2.1) (mul_nonneg ht hq.2.1.le)

end Formulation

section ConeInstances
section ConeVec
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `Set.univ` satisfies the positive cone-scaling condition. -/
theorem isCone_univ :
    ∀ ⦃x : E⦄, x ∈ (Set.univ : Set E) → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ (Set.univ : Set E) :=
  fun _ _ _ _ ↦ trivial

/-- Any `ConvexCone ℝ E` satisfies positive cone scaling on its carrier. -/
theorem isCone_convexCone (C : ConvexCone ℝ E) :
    ∀ ⦃x : E⦄, x ∈ (C : Set E) → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ (C : Set E) :=
  fun _ hx _ ht ↦ C.smul_mem ht hx

/-- Any `PointedCone ℝ E` satisfies positive cone scaling on its carrier. -/
theorem isCone_pointedCone (C : PointedCone ℝ E) :
    ∀ ⦃x : E⦄, x ∈ (C : Set E) → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ (C : Set E) :=
  fun _ hx _ ht ↦ C.smul_mem ht.le hx

end ConeVec

/-- The nonnegative orthant `{x : κ → ℝ | ∀ j, 0 ≤ x j}` satisfies positive cone scaling. -/
theorem isCone_nonnegOrthant (κ : Type*) :
    ∀ ⦃x : κ → ℝ⦄, x ∈ ({x : κ → ℝ | ∀ j, 0 ≤ x j} : Set (κ → ℝ)) →
      ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ ({x : κ → ℝ | ∀ j, 0 ≤ x j} : Set (κ → ℝ)) :=
  fun _ hx _ ht j ↦ mul_nonneg ht.le (hx j)

/-- The nonnegative orthant `{x : κ → ℝ | ∀ j, 0 ≤ x j}` is convex. -/
theorem convex_nonnegOrthant (κ : Type*) :
    Convex ℝ ({x : κ → ℝ | ∀ j, 0 ≤ x j} : Set (κ → ℝ)) :=
  fun _ hx _ hy _ _ ha hb _ j ↦ add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hy j))

end ConeInstances

/-! ### 2. Charnes–Cooper perspective maps and equivalence -/

section Equivalence

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*}

/-- Forward Charnes–Cooper transformation `x ↦ ((d x + β)⁻¹ • x, (d x + β)⁻¹)`. -/
noncomputable def charnesCooperMap (d : E →ₗ[ℝ] ℝ) (β : ℝ) (x : E) : E × ℝ :=
  ((d x + β)⁻¹ • x, (d x + β)⁻¹)

/-- Definitional equality for `charnesCooperMap`. -/
theorem charnesCooperMap_def (d : E →ₗ[ℝ] ℝ) (β : ℝ) :
    charnesCooperMap d β = fun x ↦ ((d x + β)⁻¹ • x, (d x + β)⁻¹) := by rfl

/-- Evaluation of `charnesCooperMap` at `x`. -/
@[simp, grind =]
theorem charnesCooperMap_apply (d : E →ₗ[ℝ] ℝ) (β : ℝ) (x : E) :
    charnesCooperMap d β x = ((d x + β)⁻¹ • x, (d x + β)⁻¹) := by rfl

/-- Inverse Charnes–Cooper transformation `(y, t) ↦ t⁻¹ • y`. -/
noncomputable def charnesCooperInv (p : E × ℝ) : E := p.2⁻¹ • p.1

/-- Definitional equality for `charnesCooperInv`. -/
theorem charnesCooperInv_def : (charnesCooperInv : E × ℝ → E) = fun p ↦ p.2⁻¹ • p.1 := by rfl

/-- Evaluation of `charnesCooperInv` at `p`. -/
@[simp, grind =]
theorem charnesCooperInv_apply (p : E × ℝ) : charnesCooperInv p = p.2⁻¹ • p.1 := by rfl

section EquivVars
variable {K : Set E} {A : ι → E →ₗ[ℝ] ℝ} {b : ι → ℝ} {d : E →ₗ[ℝ] ℝ} {β : ℝ}

/-- `charnesCooperMap d β` maps `lfpFeasible` into `charnesCooperFeasible`. -/
theorem charnesCooperMap_mem_charnesCooperFeasible
    (hK : ∀ ⦃x : E⦄, x ∈ K → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ K)
    {x : E} (hx : x ∈ lfpFeasible K A b d β) :
    charnesCooperMap d β x ∈ charnesCooperFeasible K A b d β := by
  rcases hx with ⟨hxK, hAx, hdx⟩
  have ht : 0 < (d x + β)⁻¹ := inv_pos.mpr hdx
  refine ⟨hK hxK ht, ht, fun i ↦ ?_, ?_⟩
  · rw [charnesCooperMap_apply, map_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hAx i) ht.le
  · rw [charnesCooperMap_apply, map_smul, smul_eq_mul, ← mul_add, inv_mul_cancel₀ hdx.ne']

/-- `charnesCooperInv` maps `charnesCooperFeasible` into `lfpFeasible`. -/
theorem charnesCooperInv_mem_lfpFeasible
    (hK : ∀ ⦃x : E⦄, x ∈ K → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ K)
    {p : E × ℝ} (hp : p ∈ charnesCooperFeasible K A b d β) :
    charnesCooperInv p ∈ lfpFeasible K A b d β := by
  rcases hp with ⟨hpK, hp2, hAp, hdp⟩
  have hs : 0 < p.2⁻¹ := inv_pos.mpr hp2
  refine ⟨hK hpK hs, fun i ↦ ?_, ?_⟩
  · rw [charnesCooperInv_apply, map_smul, smul_eq_mul]
    calc p.2⁻¹ * A i p.1 ≤ p.2⁻¹ * (p.2 * b i) := mul_le_mul_of_nonneg_left (hAp i) hs.le
      _ = b i := by rw [← mul_assoc, inv_mul_cancel₀ hp2.ne', one_mul]
  · rw [charnesCooperInv_apply, map_smul, smul_eq_mul]
    have hsum : p.2⁻¹ * d p.1 + β = p.2⁻¹ * (d p.1 + p.2 * β) := by
      have hp2ne : p.2 ≠ 0 := hp2.ne'; field_simp
    rwa [hsum, hdp, mul_one]

/-- Left-inverse identity `charnesCooperInv (charnesCooperMap d β x) = x` when `d x + β ≠ 0`. -/
theorem charnesCooperInv_charnesCooperMap {x : E} (hdx : d x + β ≠ 0) :
    charnesCooperInv (charnesCooperMap d β x) = x := by
  rw [charnesCooperInv_apply, charnesCooperMap_apply, smul_smul, inv_inv,
    mul_inv_cancel₀ hdx, one_smul]

/-- Right-inverse identity `charnesCooperMap d β (charnesCooperInv p) = p` when `p.2 ≠ 0` and
`d p.1 + p.2 * β = 1`. -/
theorem charnesCooperMap_charnesCooperInv {p : E × ℝ} (hp2 : p.2 ≠ 0)
    (hnorm : d p.1 + p.2 * β = 1) : charnesCooperMap d β (charnesCooperInv p) = p := by
  have hden : d (charnesCooperInv p) + β = p.2⁻¹ := by
    rw [charnesCooperInv_apply, map_smul, smul_eq_mul]
    calc p.2⁻¹ * d p.1 + β = p.2⁻¹ * (d p.1 + p.2 * β) := by field_simp
      _ = p.2⁻¹ := by rw [hnorm, mul_one]
  ext
  · change (d (charnesCooperInv p) + β)⁻¹ • (charnesCooperInv p) = p.1
    rw [hden, inv_inv, charnesCooperInv_apply, smul_smul, mul_inv_cancel₀ hp2, one_smul]
  · change (d (charnesCooperInv p) + β)⁻¹ = p.2; rw [hden, inv_inv]

/-- `charnesCooperMap d β` is a bijection from `lfpFeasible` onto `charnesCooperFeasible`. -/
theorem bijOn_charnesCooperMap (hK : ∀ ⦃x : E⦄, x ∈ K → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ K) :
    Set.BijOn (charnesCooperMap d β) (lfpFeasible K A b d β) (charnesCooperFeasible K A b d β) :=
  ⟨fun _ hx ↦ charnesCooperMap_mem_charnesCooperFeasible hK hx,
    fun _ hx _ hy hxy ↦ by
      rw [← charnesCooperInv_charnesCooperMap (denom_pos_of_mem_lfpFeasible hx).ne',
        ← charnesCooperInv_charnesCooperMap (denom_pos_of_mem_lfpFeasible hy).ne', hxy],
    fun p hp ↦ ⟨charnesCooperInv p, charnesCooperInv_mem_lfpFeasible hK hp,
      charnesCooperMap_charnesCooperInv hp.2.1.ne' hp.2.2.2⟩⟩

end EquivVars

/-- Bundled equivalence `lfpFeasible K A b d β ≃ charnesCooperFeasible K A b d β`. -/
noncomputable def charnesCooperEquiv (K : Set E) (A : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (d : E →ₗ[ℝ] ℝ) (β : ℝ) (hK : ∀ ⦃x : E⦄, x ∈ K → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ K) :
    lfpFeasible K A b d β ≃ charnesCooperFeasible K A b d β where
  toFun x := ⟨charnesCooperMap d β x.val, charnesCooperMap_mem_charnesCooperFeasible hK x.property⟩
  invFun p := ⟨charnesCooperInv p.val, charnesCooperInv_mem_lfpFeasible hK p.property⟩
  left_inv x :=
    Subtype.ext (charnesCooperInv_charnesCooperMap (denom_pos_of_mem_lfpFeasible x.property).ne')
  right_inv p := Subtype.ext (charnesCooperMap_charnesCooperInv p.property.2.1.ne' p.property.2.2.2)

section EquivAPI
variable {K : Set E} {A : ι → E →ₗ[ℝ] ℝ} {b : ι → ℝ} {d : E →ₗ[ℝ] ℝ} {β : ℝ}

/-- Coercion of `charnesCooperEquiv` agrees with `charnesCooperMap`. -/
@[simp, grind =]
theorem charnesCooperEquiv_apply (hK : ∀ ⦃x : E⦄, x ∈ K → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ K)
    (x : lfpFeasible K A b d β) :
    (charnesCooperEquiv K A b d β hK x : E × ℝ) = charnesCooperMap d β x := by rfl

/-- Coercion of `(charnesCooperEquiv ...).symm` agrees with `charnesCooperInv`. -/
@[simp, grind =]
theorem charnesCooperEquiv_symm_apply (hK : ∀ ⦃x : E⦄, x ∈ K → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ K)
    (p : charnesCooperFeasible K A b d β) :
    ((charnesCooperEquiv K A b d β hK).symm p : E) = charnesCooperInv p := by rfl

/-- Nonemptiness of `lfpFeasible` is equivalent to nonemptiness of `charnesCooperFeasible`. -/
theorem lfpFeasible_nonempty_iff_charnesCooperFeasible_nonempty
    (hK : ∀ ⦃x : E⦄, x ∈ K → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ K) :
    (lfpFeasible K A b d β).Nonempty ↔ (charnesCooperFeasible K A b d β).Nonempty :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨charnesCooperMap d β x, charnesCooperMap_mem_charnesCooperFeasible hK hx⟩,
    fun ⟨p, hp⟩ ↦ ⟨charnesCooperInv p, charnesCooperInv_mem_lfpFeasible hK hp⟩⟩

end EquivAPI
end Equivalence

/-! ### 3. Objective preservation, optimality equivalence, and optimal values -/

section Optimality

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*}

/-- Unconditional algebraic identity `charnesCooperObj c α (charnesCooperMap d β x) =
lfpObj c d α β x`. -/
theorem charnesCooperObj_charnesCooperMap (c d : E →ₗ[ℝ] ℝ) (α β : ℝ) (x : E) :
    charnesCooperObj c α (charnesCooperMap d β x) = lfpObj c d α β x := by
  rw [charnesCooperObj_apply, charnesCooperMap_apply, lfpObj_apply, map_smul, smul_eq_mul,
    div_eq_mul_inv]
  ring

/-- When `p.2 ≠ 0` and `d p.1 + p.2 * β = 1`, `lfpObj` at `charnesCooperInv p` equals
`charnesCooperObj c α p`. -/
theorem lfpObj_charnesCooperInv_of_ne_zero (c d : E →ₗ[ℝ] ℝ) (α β : ℝ) {p : E × ℝ}
    (hp2 : p.2 ≠ 0) (hnorm : d p.1 + p.2 * β = 1) :
    lfpObj c d α β (charnesCooperInv p) = charnesCooperObj c α p := by
  rw [lfpObj_apply, charnesCooperInv_apply, charnesCooperObj_apply, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul]
  have hnum : p.2⁻¹ * c p.1 + α = p.2⁻¹ * (c p.1 + p.2 * α) := by field_simp
  have hden : p.2⁻¹ * d p.1 + β = p.2⁻¹ * (d p.1 + p.2 * β) := by field_simp
  rw [hnum, hden, hnorm, mul_one, mul_div_cancel_left₀ _ (inv_ne_zero hp2)]

section OptimalityVars
variable {K : Set E} {A : ι → E →ₗ[ℝ] ℝ} {b : ι → ℝ} {c d : E →ₗ[ℝ] ℝ} {α β : ℝ}

/-- On `charnesCooperFeasible`, `lfpObj c d α β (charnesCooperInv p) = charnesCooperObj c α p`. -/
theorem lfpObj_inv {p : E × ℝ} (hp : p ∈ charnesCooperFeasible K A b d β) :
    lfpObj c d α β (charnesCooperInv p) = charnesCooperObj c α p :=
  lfpObj_charnesCooperInv_of_ne_zero c d α β hp.2.1.ne' hp.2.2.2

/-- Exact equality of objective value images between the LFP and the Charnes–Cooper LP. -/
theorem image_lfpObj_eq_image_charnesCooperObj
    (hK : ∀ ⦃x : E⦄, x ∈ K → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ K) :
    lfpObj c d α β '' lfpFeasible K A b d β =
      charnesCooperObj c α '' charnesCooperFeasible K A b d β := by
  ext v; constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨charnesCooperMap d β x,
      charnesCooperMap_mem_charnesCooperFeasible hK hx,
      charnesCooperObj_charnesCooperMap c d α β x⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨charnesCooperInv p, charnesCooperInv_mem_lfpFeasible hK hp, lfpObj_inv hp⟩

/-- Minimization equivalence between `lfpObj` and `charnesCooperObj`. -/
theorem isMinOn_lfpObj_iff_charnesCooper
    (hK : ∀ ⦃x : E⦄, x ∈ K → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ K) (x : E) :
    IsMinOn (lfpObj c d α β) (lfpFeasible K A b d β) x ↔
      IsMinOn (charnesCooperObj c α) (charnesCooperFeasible K A b d β)
        (charnesCooperMap d β x) := by
  rw [isMinOn_iff, isMinOn_iff, charnesCooperObj_charnesCooperMap]
  refine ⟨fun h p hp ↦ ?_, fun h y hy ↦ ?_⟩
  · rw [← lfpObj_inv hp]; exact h (charnesCooperInv p) (charnesCooperInv_mem_lfpFeasible hK hp)
  · rw [← charnesCooperObj_charnesCooperMap c d α β y]
    exact h (charnesCooperMap d β y) (charnesCooperMap_mem_charnesCooperFeasible hK hy)

/-- Maximization equivalence between `lfpObj` and `charnesCooperObj`. -/
theorem isMaxOn_lfpObj_iff_charnesCooper
    (hK : ∀ ⦃x : E⦄, x ∈ K → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ K) (x : E) :
    IsMaxOn (lfpObj c d α β) (lfpFeasible K A b d β) x ↔
      IsMaxOn (charnesCooperObj c α) (charnesCooperFeasible K A b d β)
        (charnesCooperMap d β x) := by
  rw [isMaxOn_iff, isMaxOn_iff, charnesCooperObj_charnesCooperMap]
  refine ⟨fun h p hp ↦ ?_, fun h y hy ↦ ?_⟩
  · rw [← lfpObj_inv hp]; exact h (charnesCooperInv p) (charnesCooperInv_mem_lfpFeasible hK hp)
  · rw [← charnesCooperObj_charnesCooperMap c d α β y]
    exact h (charnesCooperMap d β y) (charnesCooperMap_mem_charnesCooperFeasible hK hy)

/-- Inverse-side minimization equivalence for `p ∈ charnesCooperFeasible`. -/
theorem isMinOn_charnesCooperObj_iff_lfp
    (hK : ∀ ⦃x : E⦄, x ∈ K → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ K)
    {p : E × ℝ} (hp : p ∈ charnesCooperFeasible K A b d β) :
    IsMinOn (charnesCooperObj c α) (charnesCooperFeasible K A b d β) p ↔
      IsMinOn (lfpObj c d α β) (lfpFeasible K A b d β) (charnesCooperInv p) := by
  have h := isMinOn_lfpObj_iff_charnesCooper (K := K) (A := A) (b := b)
    (c := c) (d := d) (α := α) (β := β) hK (charnesCooperInv p)
  rw [charnesCooperMap_charnesCooperInv hp.2.1.ne' hp.2.2.2] at h; exact h.symm

/-- Inverse-side maximization equivalence for `p ∈ charnesCooperFeasible`. -/
theorem isMaxOn_charnesCooperObj_iff_lfp
    (hK : ∀ ⦃x : E⦄, x ∈ K → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ K)
    {p : E × ℝ} (hp : p ∈ charnesCooperFeasible K A b d β) :
    IsMaxOn (charnesCooperObj c α) (charnesCooperFeasible K A b d β) p ↔
      IsMaxOn (lfpObj c d α β) (lfpFeasible K A b d β) (charnesCooperInv p) := by
  have h := isMaxOn_lfpObj_iff_charnesCooper (K := K) (A := A) (b := b)
    (c := c) (d := d) (α := α) (β := β) hK (charnesCooperInv p)
  rw [charnesCooperMap_charnesCooperInv hp.2.1.ne' hp.2.2.2] at h; exact h.symm

/-- Boundedness below equivalence between the LFP and Charnes–Cooper LP objectives. -/
theorem bddBelow_lfpObj_iff_charnesCooper (hK : ∀ ⦃x : E⦄, x ∈ K → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ K) :
    BddBelow (lfpObj c d α β '' lfpFeasible K A b d β) ↔
      BddBelow (charnesCooperObj c α '' charnesCooperFeasible K A b d β) := by
  rw [image_lfpObj_eq_image_charnesCooperObj hK]

/-- Boundedness above equivalence between the LFP and Charnes–Cooper LP objectives. -/
theorem bddAbove_lfpObj_iff_charnesCooper (hK : ∀ ⦃x : E⦄, x ∈ K → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ K) :
    BddAbove (lfpObj c d α β '' lfpFeasible K A b d β) ↔
      BddAbove (charnesCooperObj c α '' charnesCooperFeasible K A b d β) := by
  rw [image_lfpObj_eq_image_charnesCooperObj hK]

/-- Infimal optimal value equality between the LFP and the Charnes–Cooper LP. -/
theorem sInf_lfpObj_eq_sInf_charnesCooperObj
    (hK : ∀ ⦃x : E⦄, x ∈ K → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ K) :
    sInf (lfpObj c d α β '' lfpFeasible K A b d β) =
      sInf (charnesCooperObj c α '' charnesCooperFeasible K A b d β) :=
  congrArg sInf (image_lfpObj_eq_image_charnesCooperObj hK)

/-- Supremal optimal value equality between the LFP and the Charnes–Cooper LP. -/
theorem sSup_lfpObj_eq_sSup_charnesCooperObj
    (hK : ∀ ⦃x : E⦄, x ∈ K → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ K) :
    sSup (lfpObj c d α β '' lfpFeasible K A b d β) =
      sSup (charnesCooperObj c α '' charnesCooperFeasible K A b d β) :=
  congrArg sSup (image_lfpObj_eq_image_charnesCooperObj hK)

/-- Any feasible minimizer realizes the common infimal value of the LFP and Charnes–Cooper LP. -/
theorem sInf_lfpObj_eq_of_isMinOn (hK : ∀ ⦃x : E⦄, x ∈ K → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ K)
    {x : E} (hx : x ∈ lfpFeasible K A b d β)
    (hMin : IsMinOn (lfpObj c d α β) (lfpFeasible K A b d β) x) :
    sInf (lfpObj c d α β '' lfpFeasible K A b d β) = lfpObj c d α β x ∧
      sInf (charnesCooperObj c α '' charnesCooperFeasible K A b d β) =
        charnesCooperObj c α (charnesCooperMap d β x) := by
  have hl : IsLeast (lfpObj c d α β '' lfpFeasible K A b d β) (lfpObj c d α β x) :=
    ⟨⟨x, hx, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hMin hy⟩
  rw [← sInf_lfpObj_eq_sInf_charnesCooperObj hK, charnesCooperObj_charnesCooperMap c d α β x]
  exact ⟨hl.csInf_eq, hl.csInf_eq⟩

/-- Any feasible maximizer realizes the common supremal value of the LFP and Charnes–Cooper LP. -/
theorem sSup_lfpObj_eq_of_isMaxOn (hK : ∀ ⦃x : E⦄, x ∈ K → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ K)
    {x : E} (hx : x ∈ lfpFeasible K A b d β)
    (hMax : IsMaxOn (lfpObj c d α β) (lfpFeasible K A b d β) x) :
    sSup (lfpObj c d α β '' lfpFeasible K A b d β) = lfpObj c d α β x ∧
      sSup (charnesCooperObj c α '' charnesCooperFeasible K A b d β) =
        charnesCooperObj c α (charnesCooperMap d β x) := by
  have hg : IsGreatest (lfpObj c d α β '' lfpFeasible K A b d β) (lfpObj c d α β x) :=
    ⟨⟨x, hx, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hMax hy⟩
  rw [← sSup_lfpObj_eq_sSup_charnesCooperObj hK, charnesCooperObj_charnesCooperMap c d α β x]
  exact ⟨hg.csSup_eq, hg.csSup_eq⟩

end OptimalityVars
end Optimality

/-! ### 4. Non-strict (`0 ≤ t`) homogenization, ray monotonicity, and closure -/

section Homogenization

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*}

/-- Non-strict (`0 ≤ p.2`) homogenized Charnes–Cooper feasible set in `E × ℝ`. -/
def charnesCooperHomogFeasible (K : Set E) (A : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (d : E →ₗ[ℝ] ℝ) (β : ℝ) : Set (E × ℝ) :=
  {p | p.1 ∈ K ∧ 0 ≤ p.2 ∧ (∀ i, A i p.1 ≤ p.2 * b i) ∧ d p.1 + p.2 * β = 1}

/-- Definitional equality for `charnesCooperHomogFeasible`. -/
theorem charnesCooperHomogFeasible_def (K : Set E) (A : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (d : E →ₗ[ℝ] ℝ) (β : ℝ) : charnesCooperHomogFeasible K A b d β =
      {p | p.1 ∈ K ∧ 0 ≤ p.2 ∧ (∀ i, A i p.1 ≤ p.2 * b i) ∧ d p.1 + p.2 * β = 1} := by rfl

/-- Membership characterization for `charnesCooperHomogFeasible`. -/
@[grind =]
theorem mem_charnesCooperHomogFeasible_iff {K : Set E} {A : ι → E →ₗ[ℝ] ℝ} {b : ι → ℝ}
    {d : E →ₗ[ℝ] ℝ} {β : ℝ} {p : E × ℝ} : p ∈ charnesCooperHomogFeasible K A b d β ↔
      p.1 ∈ K ∧ 0 ≤ p.2 ∧ (∀ i, A i p.1 ≤ p.2 * b i) ∧ d p.1 + p.2 * β = 1 := by rfl

/-- `charnesCooperFeasible` is contained in `charnesCooperHomogFeasible`. -/
theorem charnesCooperFeasible_subset_homog (K : Set E) (A : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (d : E →ₗ[ℝ] ℝ) (β : ℝ) :
    charnesCooperFeasible K A b d β ⊆ charnesCooperHomogFeasible K A b d β :=
  fun _ hp ↦ ⟨hp.1, hp.2.1.le, hp.2.2.1, hp.2.2.2⟩

/-- `charnesCooperFeasible` is the `0 < p.2` locus of `charnesCooperHomogFeasible`. -/
theorem charnesCooperFeasible_eq_homog_inter_pos (K : Set E) (A : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (d : E →ₗ[ℝ] ℝ) (β : ℝ) : charnesCooperFeasible K A b d β =
      {p ∈ charnesCooperHomogFeasible K A b d β | 0 < p.2} := by
  ext p; simp only [mem_charnesCooperFeasible_iff, Set.mem_ofPred_eq,
    mem_charnesCooperHomogFeasible_iff]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2.le, h3, h4⟩, h2⟩,
    fun ⟨⟨h1, _, h3, h4⟩, h2⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- If `K` is convex, then `charnesCooperHomogFeasible K A b d β` is convex. -/
theorem convex_charnesCooperHomogFeasible {K : Set E} (hK : Convex ℝ K) (A : ι → E →ₗ[ℝ] ℝ)
    (b : ι → ℝ) (d : E →ₗ[ℝ] ℝ) (β : ℝ) : Convex ℝ (charnesCooperHomogFeasible K A b d β) := by
  rintro p hp q hq s t hs ht hst; rw [mem_charnesCooperHomogFeasible_iff] at hp hq ⊢
  obtain ⟨h1, h3, h4⟩ := convex_charnesCooper_aux hK hp.1 hq.1 hp.2.2.1 hq.2.2.1
    hp.2.2.2 hq.2.2.2 hs ht hst
  refine ⟨h1, ?_, h3, h4⟩; change 0 ≤ s * p.2 + t * q.2
  exact add_nonneg (mul_nonneg hs hp.2.1) (mul_nonneg ht hq.2.1)

section HomogVars
variable {K : Set E} {A : ι → E →ₗ[ℝ] ℝ} {b : ι → ℝ} {c d : E →ₗ[ℝ] ℝ} {α β : ℝ}

/-- Ray feasibility from `t = 0` homogenization points: when `K` is closed under addition and
positive scaling, `x₀ + s • p.1 ∈ lfpFeasible K A b d β` for all `s ≥ 0`. -/
theorem add_smul_mem_lfpFeasible_of_homog_zero
    (hK_add : ∀ ⦃x y : E⦄, x ∈ K → y ∈ K → x + y ∈ K)
    (hK_smul : ∀ ⦃x : E⦄, x ∈ K → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ K)
    {x₀ : E} (hx₀ : x₀ ∈ lfpFeasible K A b d β) {p : E × ℝ}
    (hp : p ∈ charnesCooperHomogFeasible K A b d β) (hp0 : p.2 = 0) {s : ℝ} (hs : 0 ≤ s) :
    x₀ + s • p.1 ∈ lfpFeasible K A b d β := by
  rw [mem_lfpFeasible_iff] at hx₀ ⊢; rw [mem_charnesCooperHomogFeasible_iff] at hp
  have hd1 : d p.1 = 1 := by simpa [hp0] using hp.2.2.2
  have hAp0 : ∀ i, A i p.1 ≤ 0 := fun i ↦ by simpa [hp0] using hp.2.2.1 i
  refine ⟨?_, fun i ↦ ?_, ?_⟩
  · rcases eq_or_lt_of_le hs with rfl | hs'
    · simpa using hx₀.1
    · exact hK_add hx₀.1 (hK_smul hp.1 hs')
  · rw [map_add, map_smul, smul_eq_mul]; nlinarith [hx₀.2.1 i, hAp0 i]
  · rw [map_add, map_smul, smul_eq_mul, hd1, mul_one]; linarith [hx₀.2.2]

/-- Algebraic gap identity along a `t = 0` recession ray. -/
theorem lfpObj_add_smul_sub_charnesCooperObj {x₀ : E} (hx₀ : x₀ ∈ lfpFeasible K A b d β)
    {p : E × ℝ} (hp : p ∈ charnesCooperHomogFeasible K A b d β) (hp0 : p.2 = 0)
    {s : ℝ} (hs : 0 ≤ s) :
    lfpObj c d α β (x₀ + s • p.1) - charnesCooperObj c α p =
      (c x₀ + α - charnesCooperObj c α p * (d x₀ + β)) / (d x₀ + β + s) := by
  have hd1 : d p.1 = 1 := by simpa [hp0] using hp.2.2.2
  have hcc : charnesCooperObj c α p = c p.1 := by simp [hp0]
  have hden : d x₀ + β + s ≠ 0 := by linarith [hx₀.2.2]
  rw [lfpObj_apply, hcc, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hd1,
    mul_one, show d x₀ + s + β = d x₀ + β + s by ring]
  field_simp [hden]; ring

/-- Antitonicity along a `t = 0` ray when `charnesCooperObj c α p ≤ lfpObj c d α β x₀`. -/
theorem antitoneOn_lfpObj_ray_of_le {x₀ : E} (hx₀ : x₀ ∈ lfpFeasible K A b d β)
    {p : E × ℝ} (hp : p ∈ charnesCooperHomogFeasible K A b d β) (hp0 : p.2 = 0)
    (hle : charnesCooperObj c α p ≤ lfpObj c d α β x₀) :
    AntitoneOn (fun s : ℝ ↦ lfpObj c d α β (x₀ + s • p.1)) (Set.Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hs₁₂
  have hnum : 0 ≤ c x₀ + α - charnesCooperObj c α p * (d x₀ + β) := by
    have hmul := mul_le_mul_of_nonneg_right hle hx₀.2.2.le
    rw [lfpObj_apply, div_mul_cancel₀ _ hx₀.2.2.ne'] at hmul; linarith
  have hd₁ : 0 < d x₀ + β + s₁ := by linarith [hx₀.2.2, show (0 : ℝ) ≤ s₁ from hs₁]
  have hgap₁ := lfpObj_add_smul_sub_charnesCooperObj (c := c) (α := α) hx₀ hp hp0 hs₁
  have hgap₂ := lfpObj_add_smul_sub_charnesCooperObj (c := c) (α := α) hx₀ hp hp0 hs₂
  have hdiv : (c x₀ + α - charnesCooperObj c α p * (d x₀ + β)) / (d x₀ + β + s₂) ≤
      (c x₀ + α - charnesCooperObj c α p * (d x₀ + β)) / (d x₀ + β + s₁) :=
    div_le_div_of_nonneg_left hnum hd₁ (by linarith)
  linarith

/-- Monotonicity along a `t = 0` ray when `lfpObj c d α β x₀ ≤ charnesCooperObj c α p`. -/
theorem monotoneOn_lfpObj_ray_of_le {x₀ : E} (hx₀ : x₀ ∈ lfpFeasible K A b d β)
    {p : E × ℝ} (hp : p ∈ charnesCooperHomogFeasible K A b d β) (hp0 : p.2 = 0)
    (hle : lfpObj c d α β x₀ ≤ charnesCooperObj c α p) :
    MonotoneOn (fun s : ℝ ↦ lfpObj c d α β (x₀ + s • p.1)) (Set.Ici 0) := by
  have hle' : charnesCooperObj (-c) (-α) p ≤ lfpObj (-c) d (-α) β x₀ := by
    rw [show charnesCooperObj (-c) (-α) p = -charnesCooperObj c α p by simp; ring,
      show lfpObj (-c) d (-α) β x₀ = -lfpObj c d α β x₀ by simp; ring]
    exact neg_le_neg hle
  have hant := antitoneOn_lfpObj_ray_of_le hx₀ hp hp0 hle'
  intro s₁ hs₁ s₂ hs₂ hs₁₂
  have h1 := hant hs₁ hs₂ hs₁₂
  dsimp only at h1 ⊢
  rw [show lfpObj (-c) d (-α) β (x₀ + s₂ • p.1) = -lfpObj c d α β (x₀ + s₂ • p.1) by simp; ring,
    show lfpObj (-c) d (-α) β (x₀ + s₁ • p.1) = -lfpObj c d α β (x₀ + s₁ • p.1) by simp; ring]
    at h1
  exact neg_le_neg_iff.mp h1

/-- Asymptotic convergence along a `t = 0` recession ray to `charnesCooperObj c α p`. -/
theorem tendsto_lfpObj_ray {x₀ : E} (hx₀ : x₀ ∈ lfpFeasible K A b d β)
    {p : E × ℝ} (hp : p ∈ charnesCooperHomogFeasible K A b d β) (hp0 : p.2 = 0) :
    Filter.Tendsto (fun s : ℝ ↦ lfpObj c d α β (x₀ + s • p.1))
      Filter.atTop (nhds (charnesCooperObj c α p)) := by
  let m := c x₀ + α - charnesCooperObj c α p * (d x₀ + β)
  have htend_den : Filter.Tendsto (fun s : ℝ ↦ d x₀ + β + s) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left Filter.atTop (d x₀ + β) Filter.tendsto_id
  have htend_diff : Filter.Tendsto (fun s : ℝ ↦ m / (d x₀ + β + s)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop htend_den
  have heq : ∀ᶠ s : ℝ in Filter.atTop,
      lfpObj c d α β (x₀ + s • p.1) = charnesCooperObj c α p + m / (d x₀ + β + s) := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with s hs
    linarith [lfpObj_add_smul_sub_charnesCooperObj (c := c) (α := α) hx₀ hp hp0 hs]
  have hsum := (tendsto_const_nhds (x := charnesCooperObj c α p)).add htend_diff
  rw [add_zero] at hsum; exact hsum.congr' (Filter.EventuallyEq.symm heq)

/-- Perturbing `p ∈ charnesCooperHomogFeasible` toward `p₀ ∈ charnesCooperFeasible` by
`θ ∈ (0, 1]` yields a point in `charnesCooperFeasible`. -/
theorem convexCombo_mem_charnesCooperFeasible (hK : Convex ℝ K)
    {p₀ : E × ℝ} (hp₀ : p₀ ∈ charnesCooperFeasible K A b d β)
    {p : E × ℝ} (hp : p ∈ charnesCooperHomogFeasible K A b d β)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (1 - θ) • p + θ • p₀ ∈ charnesCooperFeasible K A b d β := by
  have hhom := convex_charnesCooperHomogFeasible hK A b d β hp
    (charnesCooperFeasible_subset_homog K A b d β hp₀) (sub_nonneg.mpr hθ1) hθ0.le (by ring)
  rw [charnesCooperFeasible_eq_homog_inter_pos]; refine ⟨hhom, ?_⟩
  change 0 < (1 - θ) * p.2 + θ * p₀.2
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hθ1) hp.2.1) (mul_pos hθ0 hp₀.2.1)

/-- Every point of `charnesCooperHomogFeasible` is approximated within `ε` in objective value by
a point of `charnesCooperFeasible` when `K` is convex and `charnesCooperFeasible` is nonempty. -/
theorem exists_mem_charnesCooperFeasible_abs_sub_lt (hK : Convex ℝ K)
    (hne : (charnesCooperFeasible K A b d β).Nonempty)
    {p : E × ℝ} (hp : p ∈ charnesCooperHomogFeasible K A b d β) {ε : ℝ} (hε : 0 < ε) :
    ∃ q ∈ charnesCooperFeasible K A b d β,
      |charnesCooperObj c α q - charnesCooperObj c α p| < ε := by
  obtain ⟨p₀, hp₀⟩ := hne
  let Δ := |charnesCooperObj c α p₀ - charnesCooperObj c α p|
  let θ := min (1 : ℝ) (ε / (2 * (Δ + 1)))
  have hΔ1 : 0 < Δ + 1 := by positivity
  have hθ0 : 0 < θ := lt_min zero_lt_one (div_pos hε (by positivity))
  have hθ1 : θ ≤ 1 := min_le_left _ _
  have hθ_lt : θ < ε / (Δ + 1) := by
    calc θ ≤ ε / (2 * (Δ + 1)) := min_le_right _ _
      _ < ε / (Δ + 1) := by rw [div_lt_div_iff₀ (by positivity) hΔ1]; nlinarith
  refine ⟨(1 - θ) • p + θ • p₀, convexCombo_mem_charnesCooperFeasible hK hp₀ hp hθ0 hθ1, ?_⟩
  have hobj : charnesCooperObj c α ((1 - θ) • p + θ • p₀) - charnesCooperObj c α p =
      θ * (charnesCooperObj c α p₀ - charnesCooperObj c α p) := by
    change c ((1 - θ) • p.1 + θ • p₀.1) + ((1 - θ) * p.2 + θ * p₀.2) * α -
      (c p.1 + p.2 * α) = θ * (c p₀.1 + p₀.2 * α - (c p.1 + p.2 * α))
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [hobj, abs_mul, abs_of_pos hθ0]
  calc θ * Δ ≤ θ * (Δ + 1) := mul_le_mul_of_nonneg_left (by linarith) hθ0.le
    _ < (ε / (Δ + 1)) * (Δ + 1) := mul_lt_mul_of_pos_right hθ_lt hΔ1
    _ = ε := div_mul_cancel₀ ε hΔ1.ne'

private lemma lb_homog_of_lb_cc (hK : Convex ℝ K)
    (hne : (charnesCooperFeasible K A b d β).Nonempty) {m : ℝ}
    (hm : ∀ q ∈ charnesCooperFeasible K A b d β, m ≤ charnesCooperObj c α q)
    {p : E × ℝ} (hp : p ∈ charnesCooperHomogFeasible K A b d β) : m ≤ charnesCooperObj c α p := by
  by_contra hlt; push Not at hlt
  obtain ⟨q, hq, hq_lt⟩ := exists_mem_charnesCooperFeasible_abs_sub_lt (c := c) (α := α)
    hK hne hp (sub_pos.mpr hlt)
  have hmq := hm q hq; linarith [(abs_lt.mp hq_lt).2]

private lemma ub_homog_of_ub_cc (hK : Convex ℝ K)
    (hne : (charnesCooperFeasible K A b d β).Nonempty) {M : ℝ}
    (hM : ∀ q ∈ charnesCooperFeasible K A b d β, charnesCooperObj c α q ≤ M)
    {p : E × ℝ} (hp : p ∈ charnesCooperHomogFeasible K A b d β) : charnesCooperObj c α p ≤ M := by
  by_contra hlt; push Not at hlt
  obtain ⟨q, hq, hq_lt⟩ := exists_mem_charnesCooperFeasible_abs_sub_lt (c := c) (α := α)
    hK hne hp (sub_pos.mpr hlt)
  have hqM := hM q hq; linarith [(abs_lt.mp hq_lt).1]

/-- Under convexity of `K` and LFP feasibility, `BddBelow` coincides on
`charnesCooperHomogFeasible` and `charnesCooperFeasible`. -/
theorem bddBelow_charnesCooperHomogFeasible_iff (hK_conv : Convex ℝ K)
    (hK : ∀ ⦃x : E⦄, x ∈ K → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ K)
    (hne : (lfpFeasible K A b d β).Nonempty) :
    BddBelow (charnesCooperObj c α '' charnesCooperHomogFeasible K A b d β) ↔
      BddBelow (charnesCooperObj c α '' charnesCooperFeasible K A b d β) := by
  have hne_cc := (lfpFeasible_nonempty_iff_charnesCooperFeasible_nonempty hK).mp hne
  refine ⟨fun h ↦ h.mono (Set.image_mono (charnesCooperFeasible_subset_homog K A b d β)),
    fun ⟨m, hm⟩ ↦ ⟨m, fun _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ lb_homog_of_lb_cc hK_conv hne_cc
      (fun q hq ↦ hm ⟨q, hq, rfl⟩) hp⟩⟩

/-- Under convexity of `K` and LFP feasibility, `BddAbove` coincides on
`charnesCooperHomogFeasible` and `charnesCooperFeasible`. -/
theorem bddAbove_charnesCooperHomogFeasible_iff (hK_conv : Convex ℝ K)
    (hK : ∀ ⦃x : E⦄, x ∈ K → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ K)
    (hne : (lfpFeasible K A b d β).Nonempty) :
    BddAbove (charnesCooperObj c α '' charnesCooperHomogFeasible K A b d β) ↔
      BddAbove (charnesCooperObj c α '' charnesCooperFeasible K A b d β) := by
  have hne_cc := (lfpFeasible_nonempty_iff_charnesCooperFeasible_nonempty hK).mp hne
  refine ⟨fun h ↦ h.mono (Set.image_mono (charnesCooperFeasible_subset_homog K A b d β)),
    fun ⟨M, hM⟩ ↦ ⟨M, fun _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ ub_homog_of_ub_cc hK_conv hne_cc
      (fun q hq ↦ hM ⟨q, hq, rfl⟩) hp⟩⟩

/-- Under convexity of `K` and LFP feasibility, `sInf` on `lfpFeasible` equals `sInf` on
`charnesCooperHomogFeasible`. -/
theorem sInf_lfpObj_eq_sInf_charnesCooperHomog (hK_conv : Convex ℝ K)
    (hK : ∀ ⦃x : E⦄, x ∈ K → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ K)
    (hne : (lfpFeasible K A b d β).Nonempty) :
    sInf (lfpObj c d α β '' lfpFeasible K A b d β) =
      sInf (charnesCooperObj c α '' charnesCooperHomogFeasible K A b d β) := by
  rw [sInf_lfpObj_eq_sInf_charnesCooperObj hK]
  have hne_cc := (lfpFeasible_nonempty_iff_charnesCooperFeasible_nonempty hK).mp hne
  by_cases hbdd : BddBelow (charnesCooperObj c α '' charnesCooperFeasible K A b d β)
  · exact le_antisymm
      (le_csInf ((hne_cc.mono (charnesCooperFeasible_subset_homog K A b d β)).image _)
        fun _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ lb_homog_of_lb_cc hK_conv hne_cc
          (fun q hq ↦ csInf_le hbdd ⟨q, hq, rfl⟩) hp)
      (csInf_le_csInf ((bddBelow_charnesCooperHomogFeasible_iff hK_conv hK hne).mpr hbdd)
        (hne_cc.image _) (Set.image_mono (charnesCooperFeasible_subset_homog K A b d β)))
  · have hnb : ¬ BddBelow (charnesCooperObj c α '' charnesCooperHomogFeasible K A b d β) :=
      (bddBelow_charnesCooperHomogFeasible_iff hK_conv hK hne).not.mpr hbdd
    rw [Real.sInf_of_not_bddBelow hbdd, Real.sInf_of_not_bddBelow hnb]

/-- Under convexity of `K` and LFP feasibility, `sSup` on `lfpFeasible` equals `sSup` on
`charnesCooperHomogFeasible`. -/
theorem sSup_lfpObj_eq_sSup_charnesCooperHomog (hK_conv : Convex ℝ K)
    (hK : ∀ ⦃x : E⦄, x ∈ K → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ K)
    (hne : (lfpFeasible K A b d β).Nonempty) :
    sSup (lfpObj c d α β '' lfpFeasible K A b d β) =
      sSup (charnesCooperObj c α '' charnesCooperHomogFeasible K A b d β) := by
  rw [sSup_lfpObj_eq_sSup_charnesCooperObj hK]
  have hne_cc := (lfpFeasible_nonempty_iff_charnesCooperFeasible_nonempty hK).mp hne
  by_cases hbdd : BddAbove (charnesCooperObj c α '' charnesCooperFeasible K A b d β)
  · exact le_antisymm
      (csSup_le_csSup ((bddAbove_charnesCooperHomogFeasible_iff hK_conv hK hne).mpr hbdd)
        (hne_cc.image _) (Set.image_mono (charnesCooperFeasible_subset_homog K A b d β)))
      (csSup_le ((hne_cc.mono (charnesCooperFeasible_subset_homog K A b d β)).image _)
        fun _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ ub_homog_of_ub_cc hK_conv hne_cc
          (fun q hq ↦ le_csSup hbdd ⟨q, hq, rfl⟩) hp)
  · have hnb : ¬ BddAbove (charnesCooperObj c α '' charnesCooperHomogFeasible K A b d β) :=
      (bddAbove_charnesCooperHomogFeasible_iff hK_conv hK hne).not.mpr hbdd
    rw [Real.sSup_of_not_bddAbove hbdd, Real.sSup_of_not_bddAbove hnb]

end HomogVars
end Homogenization

section Closure

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {ι : Type*}
variable {K : Set E} {A : ι → E →ₗ[ℝ] ℝ} {b : ι → ℝ} {d : E →ₗ[ℝ] ℝ} {β : ℝ}

/-- Closedness of `charnesCooperHomogFeasible K A b d β` under closedness of `K` and continuity
of `A i` and `d`. -/
theorem isClosed_charnesCooperHomogFeasible (hK : IsClosed K)
    (hA : ∀ i, Continuous (A i)) (hd : Continuous d) :
    IsClosed (charnesCooperHomogFeasible K A b d β) := by
  rw [show charnesCooperHomogFeasible K A b d β =
      (Prod.fst ⁻¹' K) ∩ (Prod.snd ⁻¹' Set.Ici 0) ∩
        (⋂ i : ι, {p : E × ℝ | A i p.1 ≤ p.2 * b i}) ∩
        {p : E × ℝ | d p.1 + p.2 * β = 1} by
      ext p; simp [mem_charnesCooperHomogFeasible_iff, Set.mem_iInter, and_assoc]]
  exact (((hK.preimage continuous_fst).inter (isClosed_Ici.preimage continuous_snd)).inter
    (isClosed_iInter fun i ↦ isClosed_le ((hA i).comp continuous_fst)
      (continuous_snd.mul continuous_const))).inter
    (isClosed_eq ((hd.comp continuous_fst).add (continuous_snd.mul continuous_const))
      continuous_const)

/-- Exact topological closure identity `closure (charnesCooperFeasible K A b d β) =
charnesCooperHomogFeasible K A b d β`. -/
theorem closure_charnesCooperFeasible_eq_homog [ContinuousAdd E] [ContinuousSMul ℝ E]
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hA : ∀ i, Continuous (A i))
    (hd : Continuous d) (hne : (charnesCooperFeasible K A b d β).Nonempty) :
    closure (charnesCooperFeasible K A b d β) = charnesCooperHomogFeasible K A b d β := by
  refine le_antisymm
    ((isClosed_charnesCooperHomogFeasible hK_closed hA hd).closure_subset_iff.mpr
      (charnesCooperFeasible_subset_homog K A b d β)) fun p hp ↦ ?_
  obtain ⟨p₀, hp₀⟩ := hne
  let γ : ℝ → E × ℝ := fun θ ↦ (1 - θ) • p + θ • p₀
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have htend : Filter.Tendsto (fun n : ℕ ↦ γ (1 / ((n : ℝ) + 1))) Filter.atTop (nhds p) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    change Filter.Tendsto (γ ∘ fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds p)
    rw [← show γ 0 = p by simp [γ]]; exact hγ_cont.continuousAt.tendsto.comp h0
  exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall fun n ↦
    convexCombo_mem_charnesCooperFeasible hK_conv hp₀ hp (by positivity)
      ((div_le_one (by positivity)).mpr (by linarith)))

end Closure

/-! ### 5. Concrete `Fin 2 → ℝ` positive and sharpness witnesses -/

section Witnesses

/-- Concrete `Fin 2 → ℝ` positive witness: minimizes `(2 x₀ + x₁ + 1) / (x₀ + 2 x₁ + 1)` over
`x ≥ 0`, `x₀ + x₁ ≤ 2`, `-x₀ ≤ -1` via the Charnes–Cooper LP at `x⋆ = ![1, 1]` and
`p⋆ = (![1 / 4, 1 / 4], 1 / 4)` with common optimal value `1`. -/
private theorem lfp_fin2_charnesCooper_witness :
    let K : Set (Fin 2 → ℝ) := {x | ∀ j, 0 ≤ x j}
    let p0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
    let p1 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 1
    let c : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := (2 : ℝ) • p0 + p1
    let d : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := p0 + (2 : ℝ) • p1
    let A : Fin 2 → (Fin 2 → ℝ) →ₗ[ℝ] ℝ := ![p0 + p1, -p0]
    let b : Fin 2 → ℝ := ![2, -1]
    let xStar : Fin 2 → ℝ := ![1, 1]
    let pStar : (Fin 2 → ℝ) × ℝ := (![1 / 4, 1 / 4], 1 / 4)
    xStar ∈ lfpFeasible K A b d 1 ∧ charnesCooperMap d 1 xStar = pStar ∧
      pStar ∈ charnesCooperFeasible K A b d 1 ∧
      IsMinOn (charnesCooperObj c 1) (charnesCooperFeasible K A b d 1) pStar ∧
      IsMinOn (lfpObj c d 1 1) (lfpFeasible K A b d 1) xStar ∧
      sInf (lfpObj c d 1 1 '' lfpFeasible K A b d 1) = 1 ∧
      sInf (charnesCooperObj c 1 '' charnesCooperFeasible K A b d 1) = 1 := by
  intro K p0 p1 c d A b xStar pStar
  have hK := isCone_nonnegOrthant (Fin 2)
  have hxStar : xStar ∈ lfpFeasible K A b d 1 :=
    ⟨fun j ↦ by fin_cases j <;> norm_num [xStar],
      fun i ↦ by fin_cases i <;> norm_num [A, b, p0, p1, xStar], by norm_num [d, p0, p1, xStar]⟩
  have hmap : charnesCooperMap d 1 xStar = pStar := by
    rw [charnesCooperMap_apply, show d xStar + 1 = 4 by norm_num [d, p0, p1, xStar]]
    ext i <;> [fin_cases i <;> norm_num [xStar, pStar]; norm_num [pStar]]
  have hpStar := hmap ▸ charnesCooperMap_mem_charnesCooperFeasible hK hxStar
  have hmin_cc : IsMinOn (charnesCooperObj c 1) (charnesCooperFeasible K A b d 1) pStar := by
    rw [isMinOn_iff]; intro p hp; rw [mem_charnesCooperFeasible_iff] at hp
    have hA0 : p.1 0 + p.1 1 ≤ p.2 * 2 := by simpa [A, b, p0, p1] using hp.2.2.1 0
    have hA1 : -p.1 0 ≤ p.2 * -1 := by simpa [A, b, p0, p1] using hp.2.2.1 1
    have hnorm : p.1 0 + 2 * p.1 1 + p.2 = 1 := by
      have hn := hp.2.2.2; simp only [d, p0, p1, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, smul_eq_mul] at hn; linarith
    have hc_val : charnesCooperObj c 1 p = 2 * p.1 0 + p.1 1 + p.2 := by
      simp only [charnesCooperObj_apply, c, p0, p1, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, smul_eq_mul]; ring
    rw [show charnesCooperObj c 1 pStar = 1 by
      norm_num [charnesCooperObj_apply, c, p0, p1, pStar], hc_val]; linarith
  have hmin_lfp : IsMinOn (lfpObj c d 1 1) (lfpFeasible K A b d 1) xStar :=
    (isMinOn_lfpObj_iff_charnesCooper hK xStar).mpr (hmap ▸ hmin_cc)
  obtain ⟨hs_lfp, hs_cc⟩ := sInf_lfpObj_eq_of_isMinOn hK hxStar hmin_lfp
  rw [show lfpObj c d 1 1 xStar = 1 by norm_num [lfpObj_apply, c, d, p0, p1, xStar]] at hs_lfp
  rw [hmap, show charnesCooperObj c 1 pStar = 1 by
    norm_num [charnesCooperObj_apply, c, p0, p1, pStar]] at hs_cc
  exact ⟨hxStar, hmap, hpStar, hmin_cc, hmin_lfp, hs_lfp, hs_cc⟩

/-- Sharpness witness for strict denominator positivity `0 < d x + β`. -/
private theorem lfp_fin2_denomPos_sharpness_witness :
    let K : Set (Fin 2 → ℝ) := {x | ∀ j, 0 ≤ x j}
    let p0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
    let p1 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 1
    let A : Fin 1 → (Fin 2 → ℝ) →ₗ[ℝ] ℝ := ![p0 + p1]
    let b : Fin 1 → ℝ := ![3]
    let xStar : Fin 2 → ℝ := ![3, 0]
    let xNeg : Fin 2 → ℝ := ![0, 0]
    let xZero : Fin 2 → ℝ := ![1, 0]
    xStar ∈ lfpFeasible K A b p0 (-1) ∧
      IsMinOn (lfpObj p0 p0 1 (-1)) (lfpFeasible K A b p0 (-1)) xStar ∧
      lfpObj p0 p0 1 (-1) xStar = 2 ∧
      (xNeg ∈ K ∧ ∀ i, A i xNeg ≤ b i) ∧ p0 xNeg + (-1) < 0 ∧
      xNeg ∉ lfpFeasible K A b p0 (-1) ∧ lfpObj p0 p0 1 (-1) xNeg = -1 ∧
      charnesCooperMap p0 (-1) xNeg ∉ charnesCooperHomogFeasible K A b p0 (-1) ∧
      (xZero ∈ K ∧ ∀ i, A i xZero ≤ b i) ∧ p0 xZero + (-1) = 0 ∧
      xZero ∉ lfpFeasible K A b p0 (-1) ∧ lfpObj p0 p0 1 (-1) xZero = 0 ∧
      charnesCooperMap p0 (-1) xZero ∉ charnesCooperHomogFeasible K A b p0 (-1) := by
  intro K p0 p1 A b xStar xNeg xZero
  have hxStar : xStar ∈ lfpFeasible K A b p0 (-1) :=
    ⟨fun j ↦ by fin_cases j <;> norm_num [xStar],
      fun i ↦ by fin_cases i; norm_num [A, b, p0, p1, xStar], by norm_num [p0, xStar]⟩
  have hmin : IsMinOn (lfpObj p0 p0 1 (-1)) (lfpFeasible K A b p0 (-1)) xStar := by
    rw [isMinOn_iff]; intro x hx
    have hsum : x 0 + x 1 ≤ 3 := by simpa [A, b, p0, p1] using hx.2.1 0
    rw [show lfpObj p0 p0 1 (-1) xStar = 2 by norm_num [lfpObj_apply, p0, xStar], lfpObj_apply]
    simp only [p0, LinearMap.proj_apply]
    rw [le_div_iff₀ (by simpa [p0, sub_eq_add_neg] using hx.2.2)]
    linarith [hx.1 1]
  refine ⟨hxStar, hmin, by norm_num [lfpObj_apply, p0, xStar],
    ⟨fun j ↦ by fin_cases j <;> norm_num [xNeg],
      fun i ↦ by fin_cases i; norm_num [A, b, p0, p1, xNeg]⟩,
    by norm_num [p0, xNeg], fun h ↦ by have := h.2.2; norm_num [p0, xNeg] at this,
    by norm_num [lfpObj_apply, p0, xNeg],
    fun h ↦ by have := h.2.1; norm_num [charnesCooperMap_apply, p0, xNeg] at this,
    ⟨fun j ↦ by fin_cases j <;> norm_num [xZero],
      fun i ↦ by fin_cases i; norm_num [A, b, p0, p1, xZero]⟩,
    by norm_num [p0, xZero], fun h ↦ by have := h.2.2; norm_num [p0, xZero] at this,
    by norm_num [lfpObj_apply, p0, xZero],
    fun h ↦ by have := h.2.2.2; norm_num [charnesCooperMap_apply, p0, xZero] at this⟩

/-- Sharpness witness for `t = 0` homogenization on an infeasible LFP. -/
private theorem lfp_fin2_homog_infeasible_witness :
    let K : Set (Fin 2 → ℝ) := {x | ∀ j, 0 ≤ x j}
    let p0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
    let p1 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 1
    let A : Fin 1 → (Fin 2 → ℝ) →ₗ[ℝ] ℝ := ![p0]
    let b : Fin 1 → ℝ := ![-1]
    lfpFeasible K A b p1 1 = ∅ ∧ charnesCooperFeasible K A b p1 1 = ∅ ∧
      ((![0, 1] : Fin 2 → ℝ), (0 : ℝ)) ∈ charnesCooperHomogFeasible K A b p1 1 := by
  intro K p0 p1 A b
  have hlfp_empty : lfpFeasible K A b p1 1 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    linarith [hx.1 0, show x 0 ≤ -1 by simpa [A, b, p0] using hx.2.1 0]
  have hcc_empty : charnesCooperFeasible K A b p1 1 = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
      have hx := charnesCooperInv_mem_lfpFeasible (isCone_nonnegOrthant (Fin 2)) hp
      rwa [hlfp_empty] at hx
  exact ⟨hlfp_empty, hcc_empty, ⟨fun j ↦ by fin_cases j <;> norm_num, le_rfl,
    fun i ↦ by fin_cases i; norm_num [A, b, p0], by norm_num [p1]⟩⟩

/-- Sharpness witness for `t = 0` homogenization on a feasible unattained LFP. -/
private theorem lfp_fin2_homog_unattained_witness :
    let K : Set (Fin 2 → ℝ) := {x | ∀ j, 0 ≤ x j}
    let A : Fin 0 → (Fin 2 → ℝ) →ₗ[ℝ] ℝ := ![]
    let b : Fin 0 → ℝ := ![]
    let p0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
    let p1 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 1
    let d : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := p0 + p1
    (lfpFeasible K A b d 1).Nonempty ∧
      (∀ x ∈ lfpFeasible K A b d 1, ¬ IsMinOn (lfpObj 0 d 1 1) (lfpFeasible K A b d 1) x) ∧
      sInf (lfpObj 0 d 1 1 '' lfpFeasible K A b d 1) = 0 ∧
      sInf (charnesCooperObj (0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) 1 ''
        charnesCooperFeasible K A b d 1) = 0 ∧
      ((![1, 0] : Fin 2 → ℝ), (0 : ℝ)) ∈ charnesCooperHomogFeasible K A b d 1 ∧
      IsMinOn (charnesCooperObj (0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) 1)
        (charnesCooperHomogFeasible K A b d 1) (![1, 0], 0) ∧
      ((![1, 0] : Fin 2 → ℝ), (0 : ℝ)) ∉ charnesCooperFeasible K A b d 1 := by
  intro K A b p0 p1 d
  have hK := isCone_nonnegOrthant (Fin 2); have hK_conv := convex_nonnegOrthant (Fin 2)
  have hne : (lfpFeasible K A b d 1).Nonempty := ⟨![0, 0],
    ⟨fun j ↦ by fin_cases j <;> norm_num, fun i ↦ Fin.elim0 i, by norm_num [d, p0, p1]⟩⟩
  have hnotMin : ∀ x ∈ lfpFeasible K A b d 1,
      ¬ IsMinOn (lfpObj 0 d 1 1) (lfpFeasible K A b d 1) x := by
    intro x hx hmin; let x' : Fin 2 → ℝ := fun j ↦ x j + 1
    have hx' : x' ∈ lfpFeasible K A b d 1 :=
      ⟨fun j ↦ by linarith [hx.1 j], fun i ↦ Fin.elim0 i, by
        have hd_pos : 0 < d x + 1 := hx.2.2
        simp only [d, p0, p1, LinearMap.add_apply, LinearMap.proj_apply, x'] at hd_pos ⊢; linarith⟩
    have hle : lfpObj 0 d 1 1 x ≤ lfpObj 0 d 1 1 x' := hmin hx'
    rw [lfpObj_apply, lfpObj_apply] at hle
    have hden_lt : d x + 1 < d x' + 1 := by
      simp only [d, p0, p1, LinearMap.add_apply, LinearMap.proj_apply, x']; linarith
    simp only [LinearMap.zero_apply, zero_add] at hle
    linarith [one_div_lt_one_div_of_lt hx.2.2 hden_lt]
  have hp_spurious : ((![1, 0] : Fin 2 → ℝ), (0 : ℝ)) ∈
      charnesCooperHomogFeasible K A b d 1 :=
    ⟨fun j ↦ by fin_cases j <;> norm_num, le_rfl, fun i ↦ Fin.elim0 i, by norm_num [d, p0, p1]⟩
  have hp_min : IsMinOn (charnesCooperObj (0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) 1)
      (charnesCooperHomogFeasible K A b d 1) (![1, 0], 0) := by
    rw [isMinOn_iff]; intro p hp
    simp only [charnesCooperObj_apply, LinearMap.zero_apply, zero_add, mul_one]; exact hp.2.1
  have hs_homog : sInf (charnesCooperObj (0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) 1 ''
      charnesCooperHomogFeasible K A b d 1) = 0 :=
    IsLeast.csInf_eq ⟨⟨(![1, 0], 0), hp_spurious, by simp⟩,
      fun _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ by simpa using hp_min hp⟩
  have hs_lfp : sInf (lfpObj 0 d 1 1 '' lfpFeasible K A b d 1) = 0 :=
    (sInf_lfpObj_eq_sInf_charnesCooperHomog hK_conv hK hne).trans hs_homog
  exact ⟨hne, hnotMin, hs_lfp, (sInf_lfpObj_eq_sInf_charnesCooperObj hK).symm.trans hs_lfp,
    hp_spurious, hp_min, fun hp ↦ lt_irrefl (0 : ℝ) hp.2.1⟩

end Witnesses

end PaperLib.Optimization
