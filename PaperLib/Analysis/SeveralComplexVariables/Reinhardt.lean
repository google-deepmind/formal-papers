module

public import Mathlib.Analysis.LocallyConvex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Topology

/-!
# Reinhardt and Circular Domains and Logarithmic Convexity

This module develops the geometry of circular, Reinhardt, complete Reinhardt, and logarithmically
convex subsets of $\mathbb{C}^\iota$, constructs the open complete logarithmically convex Reinhardt
hull $\widehat{U}_{\mathrm{log}}$ together with its universal property and logarithmic-profile
convex-hull identity, and contrasts the logarithmic convexity of the open Euclidean unit ball in
$\mathbb{C}^n$ with Hartogs's L-shaped complete Reinhardt domains in $\mathbb{C}^2$.

## Main declarations

* `Complex.IsCircular`, `Complex.polytorus`, `Complex.IsReinhardt`,
  `Complex.IsCompleteReinhardt`, `Complex.logProfile`, `Complex.IsLogConvex`,
  `Complex.logReinhardtHull`: circular sets, the polytorus $(S^1)^\iota$, Reinhardt and complete
  Reinhardt sets, logarithmic profiles, logarithmic convexity, and the open complete
  logarithmically convex Reinhardt hull, together with `@[simp, grind =]` membership and iff APIs
  and `[Nontrivial]` / `[Nonempty]` separation witnesses.
* `Complex.isReinhardt_iff_polytorus_mul`, `Complex.IsCompleteReinhardt.balanced`,
  `Complex.IsCompleteReinhardt.starConvex_zero`, `Complex.IsCompleteReinhardt.isPathConnected`,
  `Complex.isOpen_logProfile`, `Complex.logProfile_logReinhardtHull`,
  `Complex.subset_iff_logReinhardtHull_subset`, `Complex.logReinhardtHull_eq_self_iff`: polytorus
  characterization, lattice permanence, openness of logarithmic profiles, and universal property of
  `Complex.logReinhardtHull`.
* `Complex.isLogConvex_euclideanUnitBall`, `Complex.logReinhardtHull_euclideanUnitBall`,
  `Complex.lShapedReinhardt`, `Complex.diagPoint_mem_logReinhardtHull_diff_lShapedReinhardt`,
  `Complex.not_isLogConvex_lShapedReinhardt`: logarithmic convexity of the open Euclidean unit ball
  versus strict logarithmic-hull enlargement on L-shaped Reinhardt domains in $\mathbb{C}^2$.

## References

* Rasha Almughrabi, *Bergman Kernels of Two Dimensional Monomial Polyhedra*, arXiv:2303.14268
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Metric Set
open scoped Pointwise Topology

namespace Complex

/-! ### Circular, Reinhardt, Complete Reinhardt, and Logarithmically Convex Sets -/

section Circular

variable {V : Type*} [SMul ℂ V]

/-- A subset `S` of a type with a `ℂ`-action is *circular* if `c • v ∈ S` for every `v ∈ S` and
every unit-modulus scalar `c ∈ ℂ` (`‖c‖ = 1`). -/
def IsCircular (S : Set V) : Prop :=
  ∀ ⦃v : V⦄, v ∈ S → ∀ ⦃c : ℂ⦄, ‖c‖ = 1 → c • v ∈ S

/-- Definitional unfolding of `Complex.IsCircular`. -/
theorem isCircular_def (S : Set V) :
    IsCircular S = ∀ ⦃v : V⦄, v ∈ S → ∀ ⦃c : ℂ⦄, ‖c‖ = 1 → c • v ∈ S := by
  rw [IsCircular]

/-- Equivalence characterization of `Complex.IsCircular`. -/
@[simp, grind =]
theorem isCircular_iff {S : Set V} :
    IsCircular S ↔ ∀ ⦃v : V⦄, v ∈ S → ∀ ⦃c : ℂ⦄, ‖c‖ = 1 → c • v ∈ S := by
  rw [IsCircular]

/-- Every balanced (`Balanced ℂ`) set is circular. -/
theorem Balanced.isCircular {S : Set V} (hS : Balanced ℂ S) : IsCircular S :=
  fun _ hv _ hc ↦ hS.smul_mem hc.le hv

/-- The empty set is circular. -/
theorem isCircular_empty : IsCircular (∅ : Set V) :=
  fun _ hv ↦ hv.elim

/-- The ambient set `Set.univ` is circular. -/
theorem isCircular_univ : IsCircular (univ : Set V) :=
  fun _ _ _ _ ↦ trivial

/-- Binary union of circular sets is circular. -/
theorem IsCircular.union {S T : Set V} (hS : IsCircular S) (hT : IsCircular T) :
    IsCircular (S ∪ T) := by
  rintro v (hv | hv) c hc
  · exact Or.inl (hS hv hc)
  · exact Or.inr (hT hv hc)

/-- Binary intersection of circular sets is circular. -/
theorem IsCircular.inter {S T : Set V} (hS : IsCircular S) (hT : IsCircular T) :
    IsCircular (S ∩ T) :=
  fun _ hv _ hc ↦ ⟨hS hv.1 hc, hT hv.2 hc⟩

/-- Arbitrary indexed union of circular sets is circular. -/
theorem isCircular_iUnion {α : Sort*} {S : α → Set V} (hS : ∀ a, IsCircular (S a)) :
    IsCircular (⋃ a, S a) := by
  intro v hv c hc
  rcases mem_iUnion.mp hv with ⟨a, hva⟩
  exact mem_iUnion.mpr ⟨a, hS a hva hc⟩

/-- Arbitrary `Set`-indexed union of circular sets is circular. -/
theorem isCircular_sUnion {𝒮 : Set (Set V)} (hS : ∀ S ∈ 𝒮, IsCircular S) :
    IsCircular (⋃₀ 𝒮) := by
  intro v hv c hc
  rcases mem_sUnion.mp hv with ⟨S, hSmem, hvS⟩
  exact mem_sUnion.mpr ⟨S, hSmem, hS S hSmem hvS hc⟩

/-- Arbitrary indexed intersection of circular sets is circular. -/
theorem isCircular_iInter {α : Sort*} {S : α → Set V} (hS : ∀ a, IsCircular (S a)) :
    IsCircular (⋂ a, S a) :=
  fun _ hv _ hc ↦ mem_iInter.mpr fun a ↦ hS a (mem_iInter.mp hv a) hc

/-- Arbitrary `Set`-indexed intersection of circular sets is circular. -/
theorem isCircular_sInter {𝒮 : Set (Set V)} (hS : ∀ S ∈ 𝒮, IsCircular S) :
    IsCircular (⋂₀ 𝒮) :=
  fun _ hv _ hc S hSmem ↦ hS S hSmem (hv S hSmem) hc

end Circular

section ReinhardtDefs

variable {ι : Type*}

/-- The *polytorus* `(S¹)^ι = {u : ι → ℂ | ∀ i, ‖u i‖ = 1}` in `ι → ℂ`. -/
def polytorus (ι : Type*) : Set (ι → ℂ) :=
  {u | ∀ i, ‖u i‖ = 1}

/-- Definitional unfolding of `Complex.polytorus`. -/
theorem polytorus_def (ι : Type*) : polytorus ι = {u | ∀ i, ‖u i‖ = 1} := by
  rw [polytorus]

/-- Membership characterization of `Complex.polytorus`. -/
@[simp, grind =]
theorem mem_polytorus_iff {u : ι → ℂ} : u ∈ polytorus ι ↔ ∀ i, ‖u i‖ = 1 := by
  rw [polytorus]
  rfl

/-- The constant-one tuple belongs to `polytorus ι`. -/
theorem one_mem_polytorus : (1 : ι → ℂ) ∈ polytorus ι :=
  fun _ ↦ norm_one

/-- The polytorus `(S¹)^ι` is nonempty (`1 ∈ polytorus ι`). -/
theorem polytorus_nonempty : (polytorus ι).Nonempty :=
  ⟨1, one_mem_polytorus⟩

/-- A subset `S ⊆ ι → ℂ` is a *Reinhardt set* if membership in `S` depends only on the coordinate
moduli `(‖z i‖)_{i : ι}`. -/
def IsReinhardt (S : Set (ι → ℂ)) : Prop :=
  ∀ ⦃z w : ι → ℂ⦄, z ∈ S → (∀ i, ‖w i‖ = ‖z i‖) → w ∈ S

/-- Definitional unfolding of `Complex.IsReinhardt`. -/
theorem isReinhardt_def (S : Set (ι → ℂ)) :
    IsReinhardt S = ∀ ⦃z w : ι → ℂ⦄, z ∈ S → (∀ i, ‖w i‖ = ‖z i‖) → w ∈ S := by
  rw [IsReinhardt]

/-- Equivalence characterization of `Complex.IsReinhardt`. -/
@[simp, grind =]
theorem isReinhardt_iff {S : Set (ι → ℂ)} :
    IsReinhardt S ↔ ∀ ⦃z w : ι → ℂ⦄, z ∈ S → (∀ i, ‖w i‖ = ‖z i‖) → w ∈ S := by
  rw [IsReinhardt]

/-- A subset `S ⊆ ι → ℂ` is a *complete Reinhardt set* if `w ∈ S` whenever `z ∈ S` and
`‖w i‖ ≤ ‖z i‖` for every coordinate `i : ι`. -/
def IsCompleteReinhardt (S : Set (ι → ℂ)) : Prop :=
  ∀ ⦃z w : ι → ℂ⦄, z ∈ S → (∀ i, ‖w i‖ ≤ ‖z i‖) → w ∈ S

/-- Definitional unfolding of `Complex.IsCompleteReinhardt`. -/
theorem isCompleteReinhardt_def (S : Set (ι → ℂ)) :
    IsCompleteReinhardt S = ∀ ⦃z w : ι → ℂ⦄, z ∈ S → (∀ i, ‖w i‖ ≤ ‖z i‖) → w ∈ S := by
  rw [IsCompleteReinhardt]

/-- Equivalence characterization of `Complex.IsCompleteReinhardt`. -/
@[simp, grind =]
theorem isCompleteReinhardt_iff {S : Set (ι → ℂ)} :
    IsCompleteReinhardt S ↔ ∀ ⦃z w : ι → ℂ⦄, z ∈ S → (∀ i, ‖w i‖ ≤ ‖z i‖) → w ∈ S := by
  rw [IsCompleteReinhardt]

/-- The *logarithmic profile* (logarithmic image) `log|S| = {x : ι → ℝ | (e^{x_i})_i ∈ S}` of a
subset `S ⊆ ι → ℂ`. -/
noncomputable def logProfile (S : Set (ι → ℂ)) : Set (ι → ℝ) :=
  {x | (fun i ↦ (Real.exp (x i) : ℂ)) ∈ S}

/-- Definitional unfolding of `Complex.logProfile`. -/
theorem logProfile_def (S : Set (ι → ℂ)) :
    logProfile S = {x | (fun i ↦ (Real.exp (x i) : ℂ)) ∈ S} := by
  rw [logProfile]

/-- Membership characterization of `Complex.logProfile`. -/
@[simp, grind =]
theorem mem_logProfile_iff {S : Set (ι → ℂ)} {x : ι → ℝ} :
    x ∈ logProfile S ↔ (fun i ↦ (Real.exp (x i) : ℂ)) ∈ S := by
  rw [logProfile]
  rfl

/-- Monotonicity of `logProfile`. -/
@[gcongr]
theorem logProfile_mono {S T : Set (ι → ℂ)} (h : S ⊆ T) : logProfile S ⊆ logProfile T :=
  fun _ hx ↦ h hx

/-- The logarithmic profile of the empty set is empty. -/
@[simp]
theorem logProfile_empty : logProfile (∅ : Set (ι → ℂ)) = ∅ := by
  ext x
  simp

/-- The logarithmic profile of `Set.univ` is `Set.univ`. -/
@[simp]
theorem logProfile_univ : logProfile (univ : Set (ι → ℂ)) = univ := by
  ext x
  simp

/-- A subset `S ⊆ ι → ℂ` is *logarithmically convex* if its logarithmic profile `logProfile S` is
convex in `ι → ℝ`. -/
def IsLogConvex (S : Set (ι → ℂ)) : Prop :=
  Convex ℝ (logProfile S)

/-- Definitional unfolding of `Complex.IsLogConvex`. -/
theorem isLogConvex_def (S : Set (ι → ℂ)) : IsLogConvex S = Convex ℝ (logProfile S) := by
  rw [IsLogConvex]

/-- Equivalence characterization of `Complex.IsLogConvex`. -/
@[simp, grind =]
theorem isLogConvex_iff {S : Set (ι → ℂ)} : IsLogConvex S ↔ Convex ℝ (logProfile S) := by
  rw [IsLogConvex]

/-- The empty set is logarithmically convex. -/
theorem isLogConvex_empty : IsLogConvex (∅ : Set (ι → ℂ)) := by
  rw [isLogConvex_iff, logProfile_empty]
  exact convex_empty

/-- The ambient set `Set.univ` is logarithmically convex. -/
theorem isLogConvex_univ : IsLogConvex (univ : Set (ι → ℂ)) := by
  rw [isLogConvex_iff, logProfile_univ]
  exact convex_univ

/-- The *open complete logarithmically convex Reinhardt hull* of `U ⊆ ι → ℂ`:
`{z | ∃ x ∈ convexHull ℝ (logProfile U), ∀ i, ‖z i‖ < Real.exp (x i)}`. -/
noncomputable def logReinhardtHull (U : Set (ι → ℂ)) : Set (ι → ℂ) :=
  {z | ∃ x ∈ convexHull ℝ (logProfile U), ∀ i, ‖z i‖ < Real.exp (x i)}

/-- Definitional unfolding of `Complex.logReinhardtHull`. -/
theorem logReinhardtHull_def (U : Set (ι → ℂ)) :
    logReinhardtHull U = {z | ∃ x ∈ convexHull ℝ (logProfile U), ∀ i, ‖z i‖ < Real.exp (x i)} := by
  rw [logReinhardtHull]

/-- Membership characterization of `Complex.logReinhardtHull`. -/
@[simp, grind =]
theorem mem_logReinhardtHull_iff {U : Set (ι → ℂ)} {z : ι → ℂ} :
    z ∈ logReinhardtHull U ↔ ∃ x ∈ convexHull ℝ (logProfile U), ∀ i, ‖z i‖ < Real.exp (x i) := by
  rw [logReinhardtHull]
  rfl

/-- Monotonicity of `logReinhardtHull`. -/
@[gcongr]
theorem logReinhardtHull_mono {U V : Set (ι → ℂ)} (h : U ⊆ V) :
    logReinhardtHull U ⊆ logReinhardtHull V := by
  rintro z ⟨x, hx, hzx⟩
  exact ⟨x, convexHull_mono (logProfile_mono h) hx, hzx⟩

/-- The logarithmic Reinhardt hull of the empty set is empty. -/
@[simp]
theorem logReinhardtHull_empty : logReinhardtHull (∅ : Set (ι → ℂ)) = ∅ := by
  ext z
  simp

end ReinhardtDefs

/-! ### Polytorus Invariance, Lattice Permanence, and the Logarithmic Hull -/

section ReinhardtClosure

variable {ι : Type*}

/-- A subset `S ⊆ ι → ℂ` is Reinhardt if and only if it is invariant under coordinatewise
multiplication by the polytorus `(S¹)^ι`. -/
theorem isReinhardt_iff_polytorus_mul {S : Set (ι → ℂ)} :
    IsReinhardt S ↔ ∀ u ∈ polytorus ι, ∀ z ∈ S, u * z ∈ S := by
  constructor
  · intro hS u hu z hz
    refine hS hz fun i ↦ ?_
    rw [Pi.mul_apply, norm_mul, hu i, one_mul]
  · intro hS z w hz hw
    classical
    let u : ι → ℂ := fun i ↦ if z i = 0 then 1 else w i / z i
    have hu : u ∈ polytorus ι := fun i ↦ by
      dsimp [u]
      split_ifs with hzi
      · exact norm_one
      · rw [norm_div, hw i, div_self (norm_ne_zero_iff.mpr hzi)]
    have huz : u * z = w := by
      ext i
      rw [Pi.mul_apply]
      dsimp [u]
      split_ifs with hzi
      · have hwi : w i = 0 := norm_eq_zero.mp (by rw [hw i, hzi, norm_zero])
        rw [hzi, hwi, mul_zero]
      · exact div_mul_cancel₀ (w i) hzi
    exact huz ▸ hS u hu z hz

/-- Every complete Reinhardt set is a Reinhardt set. -/
theorem IsCompleteReinhardt.isReinhardt {S : Set (ι → ℂ)} (hS : IsCompleteReinhardt S) :
    IsReinhardt S :=
  fun _ _ hz hw ↦ hS hz fun i ↦ (hw i).le

/-- Every complete Reinhardt set is balanced (`Balanced ℂ`). -/
theorem IsCompleteReinhardt.balanced {S : Set (ι → ℂ)} (hS : IsCompleteReinhardt S) :
    Balanced ℂ S := by
  rw [balanced_iff_smul_mem]
  intro c hc z hz
  refine hS hz fun i ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hc

/-- Every nonempty complete Reinhardt set contains `0`. -/
theorem IsCompleteReinhardt.zero_mem {S : Set (ι → ℂ)} (hS : IsCompleteReinhardt S)
    (hne : S.Nonempty) : (0 : ι → ℂ) ∈ S := by
  obtain ⟨z, hz⟩ := hne
  exact hS hz fun _ ↦ by simp

/-- Every complete Reinhardt set is star-convex at `0` over `ℝ` (vacuously when empty, and with
`0 ∈ S` when nonempty). -/
theorem IsCompleteReinhardt.starConvex_zero {S : Set (ι → ℂ)} (hS : IsCompleteReinhardt S) :
    StarConvex ℝ 0 S := by
  intro z hz a b _ hb hab
  have hb1 : b ≤ 1 := by linarith
  refine hS hz fun i ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_zero, zero_add, real_smul, norm_mul,
    norm_real, Real.norm_of_nonneg hb]
  exact mul_le_of_le_one_left (norm_nonneg _) hb1

/-- Every nonempty complete Reinhardt set is path-connected. -/
theorem IsCompleteReinhardt.isPathConnected {S : Set (ι → ℂ)} (hS : IsCompleteReinhardt S)
    (hne : S.Nonempty) : IsPathConnected S :=
  hS.starConvex_zero.isPathConnected (hS.zero_mem hne)

/-- Every nonempty complete Reinhardt set is connected. -/
theorem IsCompleteReinhardt.isConnected {S : Set (ι → ℂ)} (hS : IsCompleteReinhardt S)
    (hne : S.Nonempty) : IsConnected S :=
  (hS.isPathConnected hne).isConnected

/-- Every Reinhardt set is circular. -/
theorem IsReinhardt.isCircular {S : Set (ι → ℂ)} (hS : IsReinhardt S) : IsCircular S := by
  intro z hz c hc
  refine hS hz fun i ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul]

/-- The empty set is Reinhardt. -/
theorem isReinhardt_empty : IsReinhardt (∅ : Set (ι → ℂ)) :=
  fun _ _ hz _ ↦ hz

/-- The ambient set `Set.univ` is Reinhardt. -/
theorem isReinhardt_univ : IsReinhardt (univ : Set (ι → ℂ)) :=
  fun _ _ _ _ ↦ trivial

/-- The empty set is complete Reinhardt. -/
theorem isCompleteReinhardt_empty : IsCompleteReinhardt (∅ : Set (ι → ℂ)) :=
  fun _ _ hz _ ↦ hz

/-- The ambient set `Set.univ` is complete Reinhardt. -/
theorem isCompleteReinhardt_univ : IsCompleteReinhardt (univ : Set (ι → ℂ)) :=
  fun _ _ _ _ ↦ trivial

/-- Binary union of Reinhardt sets is Reinhardt. -/
theorem IsReinhardt.union {S T : Set (ι → ℂ)} (hS : IsReinhardt S) (hT : IsReinhardt T) :
    IsReinhardt (S ∪ T) := by
  rintro z w (hz | hz) hw
  · exact Or.inl (hS hz hw)
  · exact Or.inr (hT hz hw)

/-- Binary intersection of Reinhardt sets is Reinhardt. -/
theorem IsReinhardt.inter {S T : Set (ι → ℂ)} (hS : IsReinhardt S) (hT : IsReinhardt T) :
    IsReinhardt (S ∩ T) :=
  fun _ _ hz hw ↦ ⟨hS hz.1 hw, hT hz.2 hw⟩

/-- Arbitrary indexed union of Reinhardt sets is Reinhardt. -/
theorem isReinhardt_iUnion {α : Sort*} {S : α → Set (ι → ℂ)} (hS : ∀ a, IsReinhardt (S a)) :
    IsReinhardt (⋃ a, S a) := by
  intro z w hz hw
  rcases mem_iUnion.mp hz with ⟨a, hza⟩
  exact mem_iUnion.mpr ⟨a, hS a hza hw⟩

/-- Arbitrary `Set`-indexed union of Reinhardt sets is Reinhardt. -/
theorem isReinhardt_sUnion {𝒮 : Set (Set (ι → ℂ))} (hS : ∀ S ∈ 𝒮, IsReinhardt S) :
    IsReinhardt (⋃₀ 𝒮) := by
  intro z w hz hw
  rcases mem_sUnion.mp hz with ⟨S, hSmem, hzS⟩
  exact mem_sUnion.mpr ⟨S, hSmem, hS S hSmem hzS hw⟩

/-- Arbitrary indexed intersection of Reinhardt sets is Reinhardt. -/
theorem isReinhardt_iInter {α : Sort*} {S : α → Set (ι → ℂ)} (hS : ∀ a, IsReinhardt (S a)) :
    IsReinhardt (⋂ a, S a) :=
  fun _ _ hz hw ↦ mem_iInter.mpr fun a ↦ hS a (mem_iInter.mp hz a) hw

/-- Arbitrary `Set`-indexed intersection of Reinhardt sets is Reinhardt. -/
theorem isReinhardt_sInter {𝒮 : Set (Set (ι → ℂ))} (hS : ∀ S ∈ 𝒮, IsReinhardt S) :
    IsReinhardt (⋂₀ 𝒮) :=
  fun _ _ hz hw S hSmem ↦ hS S hSmem (hz S hSmem) hw

/-- Binary union of complete Reinhardt sets is complete Reinhardt. -/
theorem IsCompleteReinhardt.union {S T : Set (ι → ℂ)} (hS : IsCompleteReinhardt S)
    (hT : IsCompleteReinhardt T) : IsCompleteReinhardt (S ∪ T) := by
  rintro z w (hz | hz) hw
  · exact Or.inl (hS hz hw)
  · exact Or.inr (hT hz hw)

/-- Binary intersection of complete Reinhardt sets is complete Reinhardt. -/
theorem IsCompleteReinhardt.inter {S T : Set (ι → ℂ)} (hS : IsCompleteReinhardt S)
    (hT : IsCompleteReinhardt T) : IsCompleteReinhardt (S ∩ T) :=
  fun _ _ hz hw ↦ ⟨hS hz.1 hw, hT hz.2 hw⟩

/-- Arbitrary indexed union of complete Reinhardt sets is complete Reinhardt. -/
theorem isCompleteReinhardt_iUnion {α : Sort*} {S : α → Set (ι → ℂ)}
    (hS : ∀ a, IsCompleteReinhardt (S a)) : IsCompleteReinhardt (⋃ a, S a) := by
  intro z w hz hw
  rcases mem_iUnion.mp hz with ⟨a, hza⟩
  exact mem_iUnion.mpr ⟨a, hS a hza hw⟩

/-- Arbitrary `Set`-indexed union of complete Reinhardt sets is complete Reinhardt. -/
theorem isCompleteReinhardt_sUnion {𝒮 : Set (Set (ι → ℂ))}
    (hS : ∀ S ∈ 𝒮, IsCompleteReinhardt S) : IsCompleteReinhardt (⋃₀ 𝒮) := by
  intro z w hz hw
  rcases mem_sUnion.mp hz with ⟨S, hSmem, hzS⟩
  exact mem_sUnion.mpr ⟨S, hSmem, hS S hSmem hzS hw⟩

/-- Arbitrary indexed intersection of complete Reinhardt sets is complete Reinhardt. -/
theorem isCompleteReinhardt_iInter {α : Sort*} {S : α → Set (ι → ℂ)}
    (hS : ∀ a, IsCompleteReinhardt (S a)) : IsCompleteReinhardt (⋂ a, S a) :=
  fun _ _ hz hw ↦ mem_iInter.mpr fun a ↦ hS a (mem_iInter.mp hz a) hw

/-- Arbitrary `Set`-indexed intersection of complete Reinhardt sets is complete Reinhardt. -/
theorem isCompleteReinhardt_sInter {𝒮 : Set (Set (ι → ℂ))}
    (hS : ∀ S ∈ 𝒮, IsCompleteReinhardt S) : IsCompleteReinhardt (⋂₀ 𝒮) :=
  fun _ _ hz hw S hSmem ↦ hS S hSmem (hz S hSmem) hw

/-- The polytorus `(S¹)^ι` is a Reinhardt set. -/
theorem isReinhardt_polytorus : IsReinhardt (polytorus ι) :=
  fun _ _ hz hw i ↦ (hw i).trans (hz i)

/-- Non-vacuity witness on a nontrivial ambient space: the unit sphere `{v | ‖v‖ = 1}` is circular
but not balanced (`0 ∉ {v | ‖v‖ = 1}`). -/
theorem exists_isCircular_and_not_balanced {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [Nontrivial V] : ∃ S : Set V, IsCircular S ∧ ¬ Balanced ℂ S := by
  refine ⟨sphere (0 : V) 1, ?_, ?_⟩
  · intro v hv c hc
    simp only [mem_sphere_iff_norm, sub_zero] at hv ⊢
    rw [norm_smul, hc, hv, one_mul]
  · intro hbal
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    let w : V := (‖v‖ : ℂ)⁻¹ • v
    have hw : w ∈ sphere (0 : V) 1 := by
      simp only [w, mem_sphere_iff_norm, sub_zero, norm_smul, norm_inv, norm_real,
        Real.norm_eq_abs, abs_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
    have h0 : (0 : ℂ) • w ∈ sphere (0 : V) 1 := hbal.smul_mem (by simp) hw
    simp at h0

/-- Non-vacuity separation witness on a nonempty coordinate set: `polytorus ι` is Reinhardt but not
complete Reinhardt (`0 ∉ polytorus ι`). -/
theorem not_isCompleteReinhardt_polytorus [Nonempty ι] : ¬ IsCompleteReinhardt (polytorus ι) := by
  intro hcomp
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h0 : (0 : ι → ℂ) ∈ polytorus ι := hcomp.zero_mem polytorus_nonempty
  have h1 := h0 i
  simp at h1

/-- Negative witness for `IsCircular` on any nontrivial complex normed space: `{v}` for `v ≠ 0` is
not circular. -/
theorem exists_not_isCircular {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [Nontrivial V] : ∃ S : Set V, ¬ IsCircular S := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine ⟨{v}, fun hcirc ↦ ?_⟩
  have hmem : (-1 : ℂ) • v ∈ ({v} : Set V) := hcirc rfl (by simp)
  rw [neg_one_smul, mem_singleton_iff] at hmem
  have h2 : (2 : ℂ) • v = 0 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
    exact add_eq_zero_iff_eq_neg.mpr hmem.symm
  exact hv ((smul_eq_zero.mp h2).resolve_left (by norm_num))

/-- Negative witness for `IsReinhardt` when `ι` is nonempty: `{(1 : ι → ℂ)}` is not Reinhardt. -/
theorem exists_not_isReinhardt [Nonempty ι] : ∃ S : Set (ι → ℂ), ¬ IsReinhardt S := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨{1}, fun hR ↦ ?_⟩
  have hmem : (-1 : ι → ℂ) ∈ ({1} : Set (ι → ℂ)) := hR rfl fun _ ↦ by simp
  have hi := congr_fun (mem_singleton_iff.mp hmem) i
  norm_num at hi

/-- Every open polydisc `Set.univ.pi (fun i ↦ Metric.ball (0 : ℂ) (R i))` centered at the origin
is logarithmically convex. -/
theorem isLogConvex_pi_ball (R : ι → ℝ) :
    IsLogConvex (univ.pi fun i ↦ ball (0 : ℂ) (R i)) := by
  intro x hx y hy a b ha hb hab i _
  simp only [mem_logProfile_iff, mem_univ_pi, mem_ball_zero_iff, norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le] at hx hy ⊢
  have hconv : Real.exp (a * x i + b * y i) ≤ a * Real.exp (x i) + b * Real.exp (y i) :=
    convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab
  have hlt : a * Real.exp (x i) + b * Real.exp (y i) < R i := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hab ⊢
      rw [hab, one_mul]
      exact hy i
    · calc
        a * Real.exp (x i) + b * Real.exp (y i)
            < a * R i + b * R i := add_lt_add_of_lt_of_le
              (mul_lt_mul_of_pos_left (hx i) ha_pos)
              (mul_le_mul_of_nonneg_left (hy i).le hb)
        _ = R i := by rw [← add_mul, hab, one_mul]
  exact hconv.trans_lt hlt

/-- Non-vacuity positive witness on a nonempty coordinate set: the open unit polydisc is nonempty,
proper, complete Reinhardt, and logarithmically convex. -/
theorem exists_isLogConvex_nonempty_ne_univ [Nonempty ι] :
    ∃ S : Set (ι → ℂ), S.Nonempty ∧ S ≠ univ ∧ IsCompleteReinhardt S ∧ IsLogConvex S := by
  refine ⟨univ.pi fun _ ↦ ball (0 : ℂ) 1, ⟨0, fun _ _ ↦ by simp⟩, ?_, ?_,
    isLogConvex_pi_ball (fun _ ↦ 1)⟩
  · intro huniv
    obtain ⟨i⟩ := ‹Nonempty ι›
    have h1 : (1 : ι → ℂ) ∈ univ.pi fun _ ↦ ball (0 : ℂ) 1 := by rw [huniv]; trivial
    simpa using h1 i trivial
  · intro z w hz hw i _
    exact mem_ball_zero_iff.mpr ((hw i).trans_lt (mem_ball_zero_iff.mp (hz i trivial)))

end ReinhardtClosure

section LogHull

variable {ι : Type*}

/-- For any `U ⊆ ι → ℂ`, `logReinhardtHull U` is always a complete Reinhardt set. -/
theorem isCompleteReinhardt_logReinhardtHull (U : Set (ι → ℂ)) :
    IsCompleteReinhardt (logReinhardtHull U) := by
  rintro z w ⟨x, hx, hzx⟩ hw
  exact ⟨x, hx, fun i ↦ (hw i).trans_lt (hzx i)⟩

/-- When `ι` is finite, `logReinhardtHull U` is open in the product topology on `ι → ℂ`. -/
theorem isOpen_logReinhardtHull [Finite ι] (U : Set (ι → ℂ)) : IsOpen (logReinhardtHull U) := by
  have heq : logReinhardtHull U =
      ⋃ x ∈ convexHull ℝ (logProfile U), univ.pi fun i ↦ ball (0 : ℂ) (Real.exp (x i)) := by
    ext z
    simp [logReinhardtHull]
  rw [heq]
  exact isOpen_biUnion fun x _ ↦ isOpen_set_pi finite_univ fun _ _ ↦ isOpen_ball

/-- If `U ⊆ ι → ℂ` is open, then its logarithmic profile `logProfile U` is open in `ι → ℝ`. -/
theorem isOpen_logProfile {U : Set (ι → ℂ)} (hU : IsOpen U) :
    IsOpen (logProfile U) := by
  have hcont : Continuous (fun x : ι → ℝ ↦ fun i ↦ (Real.exp (x i) : ℂ)) :=
    continuous_pi fun i ↦ continuous_ofReal.comp (Real.continuous_exp.comp (continuous_apply i))
  exact hU.preimage hcont

private lemma logProfile_downward_closed {U : Set (ι → ℂ)} (hU : IsCompleteReinhardt U)
    {x y : ι → ℝ} (hx : x ∈ logProfile U) (hyx : ∀ i, y i ≤ x i) : y ∈ logProfile U := by
  refine hU hx fun i ↦ ?_
  simp only [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (hyx i)

private lemma convexHull_downward_closed {A : Set (ι → ℝ)}
    (hdown : ∀ ⦃x y : ι → ℝ⦄, x ∈ A → (∀ i, y i ≤ x i) → y ∈ A)
    {x y : ι → ℝ} (hx : x ∈ convexHull ℝ A) (hyx : ∀ i, y i ≤ x i) :
    y ∈ convexHull ℝ A := by
  rw [mem_convexHull_iff_exists_fintype] at hx
  obtain ⟨κ, _, w, z, hw₀, hw₁, hz, rfl⟩ := hx
  refine mem_convexHull_of_exists_fintype w (fun k ↦ z k - ((∑ j, w j • z j) - y)) hw₀ hw₁
    (fun k ↦ hdown (hz k) fun i ↦ ?_) ?_
  · simp only [Pi.sub_apply]
    linarith [hyx i]
  · ext i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hw₁, one_mul, sub_sub_cancel]

/-- Every open Reinhardt set `U ⊆ ι → ℂ` on a finite coordinate set `ι` is contained in its
logarithmic Reinhardt hull `logReinhardtHull U`. -/
theorem subset_logReinhardtHull [Finite ι] {U : Set (ι → ℂ)} (hU_open : IsOpen U)
    (hU_reinh : IsReinhardt U) : U ⊆ logReinhardtHull U := by
  cases nonempty_fintype ι
  intro z hz
  let z_abs : ι → ℂ := fun i ↦ (‖z i‖ : ℂ)
  have hz_abs : z_abs ∈ U := hU_reinh hz fun i ↦ by simp [z_abs]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open z_abs hz_abs
  let w : ι → ℂ := fun i ↦ ((‖z i‖ + ε / 2 : ℝ) : ℂ)
  have hw_mem : w ∈ ball z_abs ε := by
    rw [ball_pi z_abs hε]
    intro i _
    rw [mem_ball, dist_eq_norm]
    have hsub : w i - z_abs i = ((ε / 2 : ℝ) : ℂ) := by
      dsimp [w, z_abs]
      push_cast
      ring
    rw [hsub, norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hwU : w ∈ U := hball hw_mem
  let x : ι → ℝ := fun i ↦ Real.log (‖z i‖ + ε / 2)
  have hx_exp : (fun i ↦ (Real.exp (x i) : ℂ)) = w := by
    ext i
    dsimp [x, w]
    have hpos : 0 < ‖z i‖ + ε / 2 := add_pos_of_nonneg_of_pos (norm_nonneg _) (half_pos hε)
    rw [Real.exp_log hpos]
  have hx_prof : x ∈ logProfile U := by
    rw [mem_logProfile_iff, hx_exp]
    exact hwU
  refine ⟨x, subset_convexHull ℝ (logProfile U) hx_prof, fun i ↦ ?_⟩
  have hpos : 0 < ‖z i‖ + ε / 2 := add_pos_of_nonneg_of_pos (norm_nonneg _) (half_pos hε)
  dsimp [x]
  rw [Real.exp_log hpos]
  linarith

/-- For a nonempty open Reinhardt set `U ⊆ ι → ℂ` with `ι` finite, `logReinhardtHull U` is
connected. -/
theorem isConnected_logReinhardtHull [Finite ι] {U : Set (ι → ℂ)} (hne : U.Nonempty)
    (hU_open : IsOpen U) (hU_reinh : IsReinhardt U) : IsConnected (logReinhardtHull U) :=
  (isCompleteReinhardt_logReinhardtHull U).isConnected
    (hne.mono (subset_logReinhardtHull hU_open hU_reinh))

/-- For any open complete Reinhardt set `U ⊆ ι → ℂ` with `ι` finite, the logarithmic profile of
`logReinhardtHull U` equals the real convex hull of `logProfile U`. -/
theorem logProfile_logReinhardtHull [Finite ι] {U : Set (ι → ℂ)} (hU_open : IsOpen U)
    (hU_comp : IsCompleteReinhardt U) :
    logProfile (logReinhardtHull U) = convexHull ℝ (logProfile U) := by
  cases nonempty_fintype ι
  apply Subset.antisymm
  · intro y hy
    rcases mem_logReinhardtHull_iff.mp hy with ⟨x, hx, hyx⟩
    exact convexHull_downward_closed (fun _ _ ↦ logProfile_downward_closed hU_comp) hx
      fun i ↦ (Real.exp_lt_exp.mp (by
        simpa only [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] using hyx i)).le
  · intro y hy
    have hopen_conv : IsOpen (convexHull ℝ (logProfile U)) :=
      (isOpen_logProfile hU_open).convexHull
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen_conv y hy
    let x : ι → ℝ := fun i ↦ y i + δ / 2
    have hx_ball : x ∈ ball y δ := by
      rw [ball_pi y hδ]
      intro i _
      rw [mem_ball, Real.dist_eq]
      dsimp [x]
      rw [add_sub_cancel_left, abs_of_pos (half_pos hδ)]
      linarith
    refine ⟨x, hball hx_ball, fun i ↦ ?_⟩
    simp only [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, x]
    exact Real.exp_lt_exp.mpr (by linarith)

/-- For an open complete Reinhardt set `U ⊆ ι → ℂ` with `ι` finite, `logReinhardtHull U` is
logarithmically convex. -/
theorem isLogConvex_logReinhardtHull [Finite ι] {U : Set (ι → ℂ)} (hU_open : IsOpen U)
    (hU_comp : IsCompleteReinhardt U) : IsLogConvex (logReinhardtHull U) := by
  rw [isLogConvex_iff, logProfile_logReinhardtHull hU_open hU_comp]
  exact convex_convexHull ℝ (logProfile U)

/-- Universal property of the open complete logarithmically convex Reinhardt hull: if `U` is open
and Reinhardt (`ι` finite) and `W` is complete Reinhardt and logarithmically convex, then
`U ⊆ W ↔ logReinhardtHull U ⊆ W`. -/
theorem subset_iff_logReinhardtHull_subset [Finite ι] {U W : Set (ι → ℂ)}
    (hU_open : IsOpen U) (hU_reinh : IsReinhardt U)
    (hW_comp : IsCompleteReinhardt W) (hW_log : IsLogConvex W) :
    U ⊆ W ↔ logReinhardtHull U ⊆ W := by
  constructor
  · intro hUW z ⟨x, hx, hzx⟩
    have hxW : x ∈ logProfile W := convexHull_min (logProfile_mono hUW) hW_log hx
    refine hW_comp hxW fun i ↦ ?_
    simpa only [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] using (hzx i).le
  · exact (subset_logReinhardtHull hU_open hU_reinh).trans

/-- An open complete Reinhardt set `U ⊆ ι → ℂ` (`ι` finite) equals its `logReinhardtHull` if and
only if it is logarithmically convex. -/
theorem logReinhardtHull_eq_self_iff [Finite ι] {U : Set (ι → ℂ)}
    (hU_open : IsOpen U) (hU_comp : IsCompleteReinhardt U) :
    logReinhardtHull U = U ↔ IsLogConvex U := by
  constructor
  · intro heq
    rw [← heq]
    exact isLogConvex_logReinhardtHull hU_open hU_comp
  · intro hlog
    exact Subset.antisymm
      ((subset_iff_logReinhardtHull_subset hU_open hU_comp.isReinhardt hU_comp hlog).mp Subset.rfl)
      (subset_logReinhardtHull hU_open hU_comp.isReinhardt)

/-- An open complete logarithmically convex Reinhardt set `U ⊆ ι → ℂ` (`ι` finite) equals its
logarithmic Reinhardt hull. -/
theorem IsLogConvex.logReinhardtHull_eq_self [Finite ι] {U : Set (ι → ℂ)}
    (hU_log : IsLogConvex U) (hU_open : IsOpen U) (hU_comp : IsCompleteReinhardt U) :
    logReinhardtHull U = U :=
  (logReinhardtHull_eq_self_iff hU_open hU_comp).mpr hU_log

end LogHull

/-! ### The Euclidean Unit Ball vs. Hartogs L-Shaped Reinhardt Domains -/

section Examples

/-- The open Euclidean unit ball `{z : Fin n → ℂ | ∑ j, ‖z j‖ ^ 2 < 1}` in `ℂ^n` is nonempty. -/
theorem nonempty_euclideanUnitBall (n : ℕ) :
    ({z : Fin n → ℂ | ∑ j, ‖z j‖ ^ 2 < 1}).Nonempty :=
  ⟨0, by simp⟩

/-- The open Euclidean unit ball `{z : Fin n → ℂ | ∑ j, ‖z j‖ ^ 2 < 1}` in `ℂ^n` is open. -/
theorem isOpen_euclideanUnitBall (n : ℕ) :
    IsOpen {z : Fin n → ℂ | ∑ j, ‖z j‖ ^ 2 < 1} :=
  isOpen_lt (by fun_prop) continuous_const

/-- The open Euclidean unit ball `{z : Fin n → ℂ | ∑ j, ‖z j‖ ^ 2 < 1}` is complete Reinhardt. -/
theorem isCompleteReinhardt_euclideanUnitBall (n : ℕ) :
    IsCompleteReinhardt {z : Fin n → ℂ | ∑ j, ‖z j‖ ^ 2 < 1} := by
  intro z w hz hw
  change ∑ j, ‖w j‖ ^ 2 < 1
  refine lt_of_le_of_lt (Finset.sum_le_sum fun j _ ↦ ?_) hz
  exact pow_le_pow_left₀ (norm_nonneg _) (hw j) 2

/-- The open Euclidean unit ball `{z : Fin n → ℂ | ∑ j, ‖z j‖ ^ 2 < 1}` is logarithmically
convex. -/
theorem isLogConvex_euclideanUnitBall (n : ℕ) :
    IsLogConvex {z : Fin n → ℂ | ∑ j, ‖z j‖ ^ 2 < 1} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_logProfile_iff, mem_ofPred_eq, norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le] at hx hy ⊢
  have hconv : ∀ j : Fin n,
      Real.exp (a * x j + b * y j) ^ 2 ≤ a * Real.exp (x j) ^ 2 + b * Real.exp (y j) ^ 2 := by
    intro j
    have hexp2 (t : ℝ) : Real.exp t ^ 2 = Real.exp (2 * t) := by
      rw [← Real.exp_natCast_mul, Nat.cast_ofNat]
    rw [hexp2, hexp2, hexp2, show 2 * (a * x j + b * y j) = a * (2 * x j) + b * (2 * y j) by ring]
    exact convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab
  calc
    ∑ j : Fin n, Real.exp (a * x j + b * y j) ^ 2
        ≤ ∑ j : Fin n, (a * Real.exp (x j) ^ 2 + b * Real.exp (y j) ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ hconv j
    _ = a * (∑ j : Fin n, Real.exp (x j) ^ 2) + b * (∑ j : Fin n, Real.exp (y j) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ < a * 1 + b * 1 := by
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · simp only [zero_mul, zero_add] at hab ⊢
            rw [hab, one_mul]
            simpa using hy
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha_pos)
              (mul_le_mul_of_nonneg_left hy.le hb)
    _ = 1 := by linarith

/-- The open Euclidean unit ball `{z : Fin n → ℂ | ∑ j, ‖z j‖ ^ 2 < 1}` equals its logarithmic
Reinhardt hull. -/
theorem logReinhardtHull_euclideanUnitBall (n : ℕ) :
    logReinhardtHull {z : Fin n → ℂ | ∑ j, ‖z j‖ ^ 2 < 1} =
      {z : Fin n → ℂ | ∑ j, ‖z j‖ ^ 2 < 1} :=
  (isLogConvex_euclideanUnitBall n).logReinhardtHull_eq_self
    (isOpen_euclideanUnitBall n) (isCompleteReinhardt_euclideanUnitBall n)

/-- Hartogs's *L-shaped complete Reinhardt domain* in `ℂ²`:
`U_{r, R} = {z : Fin 2 → ℂ | (‖z 0‖ < R ∧ ‖z 1‖ < r) ∨ (‖z 0‖ < r ∧ ‖z 1‖ < R)}`. -/
def lShapedReinhardt (r R : ℝ) : Set (Fin 2 → ℂ) :=
  {z | (‖z 0‖ < R ∧ ‖z 1‖ < r) ∨ (‖z 0‖ < r ∧ ‖z 1‖ < R)}

/-- Definitional unfolding of `Complex.lShapedReinhardt`. -/
theorem lShapedReinhardt_def (r R : ℝ) :
    lShapedReinhardt r R = {z | (‖z 0‖ < R ∧ ‖z 1‖ < r) ∨ (‖z 0‖ < r ∧ ‖z 1‖ < R)} := by
  rw [lShapedReinhardt]

/-- Membership characterization of `Complex.lShapedReinhardt`. -/
@[simp, grind =]
theorem mem_lShapedReinhardt_iff {r R : ℝ} {z : Fin 2 → ℂ} :
    z ∈ lShapedReinhardt r R ↔ (‖z 0‖ < R ∧ ‖z 1‖ < r) ∨ (‖z 0‖ < r ∧ ‖z 1‖ < R) := by
  rw [lShapedReinhardt]
  rfl

/-- For `0 < r` and `0 < R` (in particular when `0 < r < R`), `lShapedReinhardt r R` is nonempty
(`0 ∈ lShapedReinhardt r R`). -/
theorem nonempty_lShapedReinhardt {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    (lShapedReinhardt r R).Nonempty :=
  ⟨0, Or.inl ⟨by simpa using hR, by simpa using hr⟩⟩

/-- `lShapedReinhardt r R` is open in `Fin 2 → ℂ`. -/
theorem isOpen_lShapedReinhardt (r R : ℝ) : IsOpen (lShapedReinhardt r R) := by
  rw [lShapedReinhardt_def]
  exact ((isOpen_lt (continuous_apply 0).norm continuous_const).inter
    (isOpen_lt (continuous_apply 1).norm continuous_const)).union
    ((isOpen_lt (continuous_apply 0).norm continuous_const).inter
      (isOpen_lt (continuous_apply 1).norm continuous_const))

/-- `lShapedReinhardt r R` is a complete Reinhardt set. -/
theorem isCompleteReinhardt_lShapedReinhardt (r R : ℝ) :
    IsCompleteReinhardt (lShapedReinhardt r R) := by
  rintro z w (⟨hz0, hz1⟩ | ⟨hz0, hz1⟩) hw
  · exact Or.inl ⟨(hw 0).trans_lt hz0, (hw 1).trans_lt hz1⟩
  · exact Or.inr ⟨(hw 0).trans_lt hz0, (hw 1).trans_lt hz1⟩

private lemma lShaped_diag_witness {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    let ρ : ℝ := (r + Real.sqrt (r * R)) / 2
    r < ρ ∧
      ∃ x₁ x₂ : Fin 2 → ℝ,
        x₁ ∈ logProfile (lShapedReinhardt r R) ∧
        x₂ ∈ logProfile (lShapedReinhardt r R) ∧
        ∀ i : Fin 2, ρ < Real.exp ((1 / 2 : ℝ) * x₁ i + (1 / 2 : ℝ) * x₂ i) := by
  intro ρ
  have hR : 0 < R := hr.trans hrR
  have hrR_pos : 0 < r * R := mul_pos hr hR
  have hsqrt_pos : 0 < Real.sqrt (r * R) := Real.sqrt_pos.mpr hrR_pos
  have hr_lt_sqrt : r < Real.sqrt (r * R) := by
    have hsq : r ^ 2 < r * R := by nlinarith
    simpa only [Real.sqrt_sq hr.le] using Real.sqrt_lt_sqrt (sq_nonneg r) hsq
  have hρ_gt_r : r < ρ := by dsimp [ρ]; linarith
  have hρ_lt_sqrt : ρ < Real.sqrt (r * R) := by dsimp [ρ]; linarith
  have hρ_pos : 0 < ρ := hr.trans hρ_gt_r
  let t : ℝ := ρ / Real.sqrt (r * R)
  have ht_pos : 0 < t := div_pos hρ_pos hsqrt_pos
  have ht_lt_one : t < 1 := (div_lt_one hsqrt_pos).mpr hρ_lt_sqrt
  have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hst_lt_one : Real.sqrt t < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt ht_pos.le ht_lt_one
  let r' : ℝ := Real.sqrt t * r
  let R' : ℝ := Real.sqrt t * R
  have hr'_pos : 0 < r' := mul_pos hst_pos hr
  have hR'_pos : 0 < R' := mul_pos hst_pos hR
  have hr'_lt_r : r' < r := mul_lt_of_lt_one_left hr hst_lt_one
  have hR'_lt_R : R' < R := mul_lt_of_lt_one_left hR hst_lt_one
  let x₁ : Fin 2 → ℝ := ![Real.log R', Real.log r']
  let x₂ : Fin 2 → ℝ := ![Real.log r', Real.log R']
  refine ⟨hρ_gt_r, x₁, x₂, ?_, ?_, ?_⟩
  · rw [mem_logProfile_iff, mem_lShapedReinhardt_iff]
    left
    simp only [x₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      norm_real, Real.exp_log hR'_pos, Real.exp_log hr'_pos,
      Real.norm_of_nonneg hR'_pos.le, Real.norm_of_nonneg hr'_pos.le]
    exact ⟨hR'_lt_R, hr'_lt_r⟩
  · rw [mem_logProfile_iff, mem_lShapedReinhardt_iff]
    right
    simp only [x₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      norm_real, Real.exp_log hr'_pos, Real.exp_log hR'_pos,
      Real.norm_of_nonneg hr'_pos.le, Real.norm_of_nonneg hR'_pos.le]
    exact ⟨hr'_lt_r, hR'_lt_R⟩
  · intro i
    have hprod_eq : r' * R' = ρ * Real.sqrt (r * R) := by
      dsimp [r', R', t]
      calc
        Real.sqrt (ρ / Real.sqrt (r * R)) * r * (Real.sqrt (ρ / Real.sqrt (r * R)) * R)
            = Real.sqrt (ρ / Real.sqrt (r * R)) ^ 2 * (r * R) := by ring
        _ = (ρ / Real.sqrt (r * R)) * (Real.sqrt (r * R) ^ 2) := by
            rw [Real.sq_sqrt ht_pos.le, Real.sq_sqrt hrR_pos.le]
        _ = ρ * Real.sqrt (r * R) := by
            field_simp [hsqrt_pos.ne']
    have hmid_gt : ρ < Real.sqrt (r' * R') := by
      have hsq : ρ ^ 2 < r' * R' := by rw [hprod_eq]; nlinarith
      simpa only [Real.sqrt_sq hρ_pos.le] using Real.sqrt_lt_sqrt (sq_nonneg ρ) hsq
    have hexp_eq : Real.exp ((1 / 2 : ℝ) * x₁ i + (1 / 2 : ℝ) * x₂ i) = Real.sqrt (r' * R') := by
      have hsum_i : (1 / 2 : ℝ) * x₁ i + (1 / 2 : ℝ) * x₂ i =
          (Real.log r' + Real.log R') / 2 := by
        fin_cases i <;> simp [x₁, x₂] <;> ring
      rw [hsum_i, ← Real.log_mul hr'_pos.ne' hR'_pos.ne',
        Real.sqrt_eq_rpow, Real.rpow_def_of_pos (mul_pos hr'_pos hR'_pos)]
      ring_nf
    rwa [hexp_eq]

/-- For `0 < r < R` and `ρ = (r + √(r R)) / 2`, the diagonal point `(ρ, ρ)` belongs to
`logReinhardtHull (lShapedReinhardt r R) \ lShapedReinhardt r R`. -/
theorem diagPoint_mem_logReinhardtHull_diff_lShapedReinhardt {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) :
    (fun _ : Fin 2 ↦ (((r + Real.sqrt (r * R)) / 2 : ℝ) : ℂ)) ∈
      logReinhardtHull (lShapedReinhardt r R) \ lShapedReinhardt r R := by
  obtain ⟨hρ_gt_r, x₁, x₂, hx₁, hx₂, hmid⟩ := lShaped_diag_witness hr hrR
  set ρ : ℝ := (r + Real.sqrt (r * R)) / 2
  have hρ_pos : 0 < ρ := hr.trans hρ_gt_r
  refine ⟨?_, ?_⟩
  · refine ⟨(1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂,
      convex_convexHull ℝ _ (subset_convexHull ℝ _ hx₁) (subset_convexHull ℝ _ hx₂)
        (by norm_num) (by norm_num) (by norm_num),
      fun i ↦ ?_⟩
    simp only [norm_real, Real.norm_of_nonneg hρ_pos.le, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact hmid i
  · rw [mem_lShapedReinhardt_iff]
    simp only [norm_real, Real.norm_of_nonneg hρ_pos.le]
    rintro (⟨_, hlt⟩ | ⟨hlt, _⟩) <;> linarith

/-- For `0 < r < R`, the L-shaped complete Reinhardt domain `lShapedReinhardt r R` is **not**
logarithmically convex. -/
theorem not_isLogConvex_lShapedReinhardt {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ¬ IsLogConvex (lShapedReinhardt r R) := by
  intro hlog
  have heq := hlog.logReinhardtHull_eq_self
    (isOpen_lShapedReinhardt r R) (isCompleteReinhardt_lShapedReinhardt r R)
  have hmem := diagPoint_mem_logReinhardtHull_diff_lShapedReinhardt hr hrR
  rw [heq] at hmem
  exact hmem.2 hmem.1

end Examples

end Complex
