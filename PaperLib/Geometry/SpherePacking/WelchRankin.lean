module

public import PaperLib.Geometry.Sphere.Cap
public import PaperLib.Geometry.Sphere.SphericalCode
public import PaperLib.Optimization.Conic.SecondOrderCone
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Geometry.Sphere.CapMeasure
import PaperLib.Optimization.Conic.SymmetricKronecker
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Welch–Gerzon Frame Bounds, Rankin's Obtuse Code Bounds, and Antipodal Cap Packings

This module develops mutual coherence, cone-constrained unit-vector interference, and classical
packing and covering inequalities on real unit spheres under standard Lean axioms:

1. **Mutual coherence, cone interference, and `ε`-capacity**: junk-free off-diagonal maximum
   `InnerProductGeometry.mutualCoherence`, unit configurations
   `InnerProductGeometry.IsUnitConeConfig`, infimal cone coherence
   `InnerProductGeometry.coneMutualCoherence` with compactness attainment, and `ℕ∞`-valued
   `ε`-capacity `InnerProductGeometry.coneEpsCapacity`.
2. **Real Welch bound, equiangular tight frames, and Gerzon's bound**: the first Welch sum bound and
   real Welch bound `InnerProductGeometry.welch_bound_real`, cone coherence and nonnegative-orthant
   corollaries, inverted Welch ceilings, `InnerProductGeometry.welch_eq_iff_isRealETF` via
   `InnerProductGeometry.IsRealETF` (`dim E ≥ 2`), and Gerzon's bound `T ≤ d * (d + 1) / 2`.
3. **Rankin's obtuse spherical-code bounds and Lorentz extreme-ray wall**: Rankin's quantitative
   sum bound `N ≤ 1 + 1 / α`, strict obtuse bound `N ≤ D + 1`, nonpositive bound `N ≤ 2 * D`, and
   Lorentz extreme-ray cardinality wall `min d (1 + 1 / (1 - 2 * ε))` for `ε < 1 / 2`.
4. **One-sided spherical-cap measure bound and maximal antipodal packing**: Beta-tail comparison
   `(uniformSphereMeasure E (closedSphericalCap e a)).toReal ≤ (1/2) * (1 - a^2)^((p - 1)/2)` for
   `p = dim E ≥ 2` and `a ∈ [0, 1]`, plus antipodal codes of size `(1 - ε) ^ (-(p - 1) / 2)`.
5. **Mercedes-Benz frame and sharpness witnesses**: the `3`-vector `120°` frame in `ℝ²` saturating
   the Welch, ETF, Gerzon, Rankin, and Lorentz bounds, and `dim E = 1` sharpness for Welch equality.

## References

* L. R. Welch, *Lower bounds on the maximum cross correlation of signals*, IEEE Trans. Inform.
  Theory 20(3) (1974), 397–399.
* R. A. Rankin, *The closest packing of spherical caps in `n` dimensions*, Proc. Glasgow Math.
  Assoc. 2(3) (1955), 139–144.
* D. L. Donoho and M. Elad, *Optimally sparse representation in general (nonorthogonal)
  dictionaries via `ℓ¹` minimization*, Proc. Natl. Acad. Sci. USA 100(5) (2003), 2197–2202.
* M. Fickus and D. G. Mixon, *Tables of the existence of equiangular tight frames*, Linear Algebra
  Appl. 506 (2016), 557–597.
* Ayoub Ghriss, Sourav Chakraborty, *Kernelized Linear Attention: Breaking the Capacity Wall
  with Symmetric Cones*, arXiv:2607.17419 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal RealInnerProductSpace

namespace InnerProductGeometry

/-! ### 1. Mutual Coherence, Cone Interference, and `ε`-Capacity -/

section MutualCoherence

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Off-diagonal mutual coherence `max_{i ≠ j} |⟪u i, u j⟫|` of a `T`-tuple `u : Fin T → E` in a
real inner product space, equal to `0` when `T ≤ 1`. -/
noncomputable def mutualCoherence {T : ℕ} (u : Fin T → E) : ℝ :=
  if h : 2 ≤ T then
    (((Finset.univ : Finset (Fin T)).offDiag).image
      (fun p : Fin T × Fin T ↦ |⟪u p.1, u p.2⟫|)).max'
      (Finset.Nonempty.image ⟨((⟨0, by omega⟩, ⟨1, by omega⟩) : Fin T × Fin T),
        Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, by simp [Fin.ext_iff]⟩⟩ _)
  else 0

/-- Definitional formula for `InnerProductGeometry.mutualCoherence`. -/
theorem mutualCoherence_def {T : ℕ} (u : Fin T → E) :
    mutualCoherence u =
      if h : 2 ≤ T then
        (((Finset.univ : Finset (Fin T)).offDiag).image
          (fun p : Fin T × Fin T ↦ |⟪u p.1, u p.2⟫|)).max'
          (Finset.Nonempty.image ⟨((⟨0, by omega⟩, ⟨1, by omega⟩) : Fin T × Fin T),
            Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, by simp [Fin.ext_iff]⟩⟩ _)
      else 0 :=
  rfl

/-- When `T ≤ 1`, there are no off-diagonal index pairs and `mutualCoherence u = 0`. -/
@[simp]
theorem mutualCoherence_of_le_one {T : ℕ} (hT : T ≤ 1) (u : Fin T → E) :
    mutualCoherence u = 0 := by
  have hnot : ¬ 2 ≤ T := by omega
  simp [mutualCoherence_def, hnot]

/-- Mutual coherence is always nonnegative. -/
theorem mutualCoherence_nonneg {T : ℕ} (u : Fin T → E) : 0 ≤ mutualCoherence u := by
  rw [mutualCoherence_def]
  split_ifs with hT
  · have hp : ((⟨0, by omega⟩, ⟨1, by omega⟩) : Fin T × Fin T) ∈
        (Finset.univ : Finset (Fin T)).offDiag :=
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, by simp [Fin.ext_iff]⟩
    exact (abs_nonneg _).trans
      (Finset.le_max' _ _ (Finset.mem_image_of_mem (fun p : Fin T × Fin T ↦ |⟪u p.1, u p.2⟫|) hp))
  · exact le_rfl

/-- Every off-diagonal absolute inner product `|⟪u i, u j⟫|` (`i ≠ j`) is bounded above by
`mutualCoherence u`. -/
theorem abs_inner_le_mutualCoherence {T : ℕ} (u : Fin T → E) {i j : Fin T} (hij : i ≠ j) :
    |⟪u i, u j⟫| ≤ mutualCoherence u := by
  have hT : 2 ≤ T := by
    by_contra hlt
    have : Subsingleton (Fin T) := Fin.subsingleton_iff_le_one.mpr (by omega)
    exact hij (Subsingleton.elim i j)
  rw [mutualCoherence_def, dite_eq_left_of_eq_true (eq_true hT)]
  have hp : (i, j) ∈ (Finset.univ : Finset (Fin T)).offDiag :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun p : Fin T × Fin T ↦ |⟪u p.1, u p.2⟫|) hp)

/-- Every off-diagonal inner product `⟪u i, u j⟫` (`i ≠ j`) is at most `mutualCoherence u`. -/
theorem inner_le_mutualCoherence {T : ℕ} (u : Fin T → E) {i j : Fin T} (hij : i ≠ j) :
    ⟪u i, u j⟫ ≤ mutualCoherence u :=
  (le_abs_self _).trans (abs_inner_le_mutualCoherence u hij)

/-- Threshold characterization of `mutualCoherence`: for `0 ≤ ε`, `mutualCoherence u ≤ ε` holds if
and only if `|⟪u i, u j⟫| ≤ ε` for all `i ≠ j`. -/
theorem mutualCoherence_le_iff {T : ℕ} {u : Fin T → E} {ε : ℝ} (hε : 0 ≤ ε) :
    mutualCoherence u ≤ ε ↔ ∀ i j : Fin T, i ≠ j → |⟪u i, u j⟫| ≤ ε := by
  refine ⟨fun hle i j hij ↦ (abs_inner_le_mutualCoherence u hij).trans hle, fun hall ↦ ?_⟩
  rw [mutualCoherence_def]
  split_ifs with hT
  · refine Finset.max'_le _ _ _ fun y hy ↦ ?_
    obtain ⟨⟨i, j⟩, hp, rfl⟩ := Finset.mem_image.mp hy
    exact hall i j (Finset.mem_offDiag.mp hp).2.2
  · exact hε

/-- Attainment of `mutualCoherence`: for `2 ≤ T`, there exist distinct indices `i ≠ j` with
`|⟪u i, u j⟫| = mutualCoherence u`. -/
theorem exists_ne_abs_inner_eq_mutualCoherence {T : ℕ} (hT : 2 ≤ T) (u : Fin T → E) :
    ∃ i j : Fin T, i ≠ j ∧ |⟪u i, u j⟫| = mutualCoherence u := by
  have hne : (((Finset.univ : Finset (Fin T)).offDiag).image
      (fun p : Fin T × Fin T ↦ |⟪u p.1, u p.2⟫|)).Nonempty :=
    Finset.Nonempty.image ⟨((⟨0, by omega⟩, ⟨1, by omega⟩) : Fin T × Fin T),
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, by simp [Fin.ext_iff]⟩⟩ _
  obtain ⟨⟨i, j⟩, hp, heq⟩ := Finset.mem_image.mp (Finset.max'_mem _ hne)
  refine ⟨i, j, (Finset.mem_offDiag.mp hp).2.2, ?_⟩
  rw [mutualCoherence_def, dite_eq_left_of_eq_true (eq_true hT)]
  exact heq

/-- Postcomposition with a real linear isometry preserves `mutualCoherence`. -/
@[simp]
theorem mutualCoherence_comp_linearIsometry {T : ℕ} (f : E →ₗᵢ[ℝ] F) (u : Fin T → E) :
    mutualCoherence (f ∘ u) = mutualCoherence u := by
  refine le_antisymm
    ((mutualCoherence_le_iff (mutualCoherence_nonneg u)).mpr fun i j hij ↦ by
      simpa [Function.comp_apply, f.inner_map_map] using abs_inner_le_mutualCoherence u hij)
    ((mutualCoherence_le_iff (mutualCoherence_nonneg (f ∘ u))).mpr fun i j hij ↦ by
      simpa [Function.comp_apply, f.inner_map_map] using abs_inner_le_mutualCoherence (f ∘ u) hij)

/-- Precomposition with an injective index map does not increase `mutualCoherence`. -/
theorem mutualCoherence_comp_injective {S T : ℕ} {g : Fin S → Fin T} (hg : Function.Injective g)
    (u : Fin T → E) :
    mutualCoherence (u ∘ g) ≤ mutualCoherence u :=
  (mutualCoherence_le_iff (mutualCoherence_nonneg u)).mpr
    fun _ _ hij ↦ abs_inner_le_mutualCoherence u (hg.ne hij)

/-- Every unit-norm configuration with `mutualCoherence u ≤ ε` (`ε ≤ 1`) forms an
`arccos ε`-spherical code. -/
theorem isSphericalCode_arccos_of_mutualCoherence_le {T : ℕ} {u : Fin T → E} {ε : ℝ}
    (hu : ∀ i : Fin T, ‖u i‖ = 1) (hcoh : mutualCoherence u ≤ ε) (hε1 : ε ≤ 1) :
    IsSphericalCode (Real.arccos ε) u := by
  have hε0 : 0 ≤ ε := (mutualCoherence_nonneg u).trans hcoh
  refine ⟨hu, fun i j hij ↦ ?_⟩
  rw [Real.cos_arccos (by linarith) hε1]
  exact (inner_le_mutualCoherence u hij).trans hcoh

private lemma continuous_max'_image {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    (hs : s.Nonempty) {f : ι → X → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x : X ↦ (s.image (fun a ↦ f a x)).max' (hs.image _)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
      have heq : (fun x : X ↦ (({a} : Finset ι).image (fun b ↦ f b x)).max'
          ((Finset.singleton_nonempty a).image _)) = f a := by ext x; simp
      simpa [heq] using hf a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
      have hins : ∀ (y : ℝ) (A : Finset ℝ) (hA : A.Nonempty) (h1 : (insert y A).Nonempty),
          (insert y A).max' h1 = max y (A.max' hA) := fun y A hA h1 ↦
        le_antisymm
          (Finset.max'_le _ _ _ fun z hz ↦ (Finset.mem_insert.mp hz).elim
            (fun hzy ↦ hzy ▸ le_max_left _ _)
            fun hzA ↦ (Finset.le_max' A z hzA).trans (le_max_right _ _))
          (max_le (Finset.le_max' _ y (Finset.mem_insert_self y A))
            (Finset.max'_le _ _ _ fun z hzA ↦ Finset.le_max' _ z (Finset.mem_insert_of_mem hzA)))
      have heq : (fun x : X ↦ ((t.cons a hat).image (fun b ↦ f b x)).max'
          ((Finset.cons_nonempty hat).image _)) =
          fun x : X ↦ max (f a x) ((t.image (fun b ↦ f b x)).max' (hne.image _)) := by
        ext x; simp only [Finset.cons_eq_insert, Finset.image_insert]
        exact hins _ _ (hne.image _) _
      exact heq ▸ (hf a (Finset.mem_cons_self a t)).max
        (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

/-- Continuity of `mutualCoherence` on the product space `Fin T → E`. -/
@[fun_prop]
theorem continuous_mutualCoherence (T : ℕ) :
    Continuous (mutualCoherence (T := T) (E := E)) := by
  by_cases hT : 2 ≤ T
  · have hs : ((Finset.univ : Finset (Fin T)).offDiag).Nonempty :=
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
        Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, by simp [Fin.ext_iff]⟩⟩
    have heq : mutualCoherence (T := T) (E := E) =
        fun u : Fin T → E ↦ (((Finset.univ : Finset (Fin T)).offDiag).image
          (fun p : Fin T × Fin T ↦ |⟪u p.1, u p.2⟫|)).max' (hs.image _) := by
      ext u; rw [mutualCoherence_def, dite_eq_left_of_eq_true (eq_true hT)]
    exact heq ▸ continuous_max'_image _ hs fun p _ ↦
      continuous_abs.comp ((continuous_apply p.1).inner (continuous_apply p.2))
  · have heq : mutualCoherence (T := T) (E := E) = fun _ ↦ 0 :=
      funext fun u ↦ mutualCoherence_of_le_one (by omega) u
    exact heq ▸ continuous_const

end MutualCoherence

section UnitConeConfig

variable {E : Type*} [NormedAddCommGroup E]

/-- Predicate asserting that `u : Fin T → E` is a `T`-tuple of unit vectors belonging to `K`. -/
def IsUnitConeConfig (K : Set E) {T : ℕ} (u : Fin T → E) : Prop :=
  ∀ i : Fin T, u i ∈ K ∧ ‖u i‖ = 1

/-- Definitional formula for `InnerProductGeometry.IsUnitConeConfig`. -/
theorem isUnitConeConfig_def (K : Set E) {T : ℕ} (u : Fin T → E) :
    IsUnitConeConfig K u ↔ ∀ i : Fin T, u i ∈ K ∧ ‖u i‖ = 1 := Iff.rfl

@[simp, grind =]
theorem isUnitConeConfig_iff {K : Set E} {T : ℕ} {u : Fin T → E} :
    IsUnitConeConfig K u ↔ ∀ i : Fin T, u i ∈ K ∧ ‖u i‖ = 1 := Iff.rfl

theorem IsUnitConeConfig.mem {K : Set E} {T : ℕ} {u : Fin T → E}
    (hu : IsUnitConeConfig K u) (i : Fin T) : u i ∈ K := (hu i).1

theorem IsUnitConeConfig.norm_eq_one {K : Set E} {T : ℕ} {u : Fin T → E}
    (hu : IsUnitConeConfig K u) (i : Fin T) : ‖u i‖ = 1 := (hu i).2

end UnitConeConfig

section ConeCoherenceAndCapacity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Infimal mutual coherence `inf { mutualCoherence u | IsUnitConeConfig K u }` of `T` unit vectors
in `K`. -/
noncomputable def coneMutualCoherence (K : Set E) (T : ℕ) : ℝ :=
  sInf (mutualCoherence '' {u : Fin T → E | IsUnitConeConfig K u})

/-- Definitional formula for `InnerProductGeometry.coneMutualCoherence`. -/
theorem coneMutualCoherence_def (K : Set E) (T : ℕ) :
    coneMutualCoherence K T = sInf (mutualCoherence '' {u : Fin T → E | IsUnitConeConfig K u}) :=
  rfl

private lemma bddBelow_image_mutualCoherence {T : ℕ} (S : Set (Fin T → E)) :
    BddBelow (mutualCoherence '' S) :=
  ⟨0, by rintro _ ⟨u, -, rfl⟩; exact mutualCoherence_nonneg u⟩

/-- `coneMutualCoherence K T` is always nonnegative. -/
theorem coneMutualCoherence_nonneg (K : Set E) (T : ℕ) : 0 ≤ coneMutualCoherence K T :=
  Real.sInf_nonneg (by rintro _ ⟨u, -, rfl⟩; exact mutualCoherence_nonneg u)

/-- Every `T`-point unit configuration in `K` has mutual coherence at least
`coneMutualCoherence K T`. -/
theorem coneMutualCoherence_le_of_isUnitConeConfig {K : Set E} {T : ℕ} {u : Fin T → E}
    (hu : IsUnitConeConfig K u) : coneMutualCoherence K T ≤ mutualCoherence u :=
  csInf_le (bddBelow_image_mutualCoherence _) ⟨u, hu, rfl⟩

/-- Compactness of `{u : Fin T → E | IsUnitConeConfig K u}` when `E` is finite-dimensional and `K`
is closed. -/
theorem isCompact_setOf_isUnitConeConfig [FiniteDimensional ℝ E] {K : Set E}
    (hK : IsClosed K) (T : ℕ) :
    IsCompact {u : Fin T → E | IsUnitConeConfig K u} := by
  have heq : {u : Fin T → E | IsUnitConeConfig K u} =
      Set.univ.pi (fun _ : Fin T ↦ K ∩ Metric.sphere (0 : E) 1) := by ext; simp [IsUnitConeConfig]
  exact heq ▸ isCompact_univ_pi fun _ ↦ (isCompact_sphere (0 : E) 1).inter_left hK

/-- **Compactness attainment of `coneMutualCoherence`**: when `E` is finite-dimensional, `K` is
closed, and `K` meets the unit sphere, `coneMutualCoherence K T` is attained by a unit
configuration in `K`. -/
theorem exists_isUnitConeConfig_mutualCoherence_eq [FiniteDimensional ℝ E] {K : Set E}
    (hK : IsClosed K) (hne : (K ∩ Metric.sphere (0 : E) 1).Nonempty) (T : ℕ) :
    ∃ u : Fin T → E, IsUnitConeConfig K u ∧ mutualCoherence u = coneMutualCoherence K T := by
  obtain ⟨v, hvK, hvS⟩ := hne
  have hS_ne : {u : Fin T → E | IsUnitConeConfig K u}.Nonempty :=
    ⟨fun _ ↦ v, fun _ ↦ ⟨hvK, mem_sphere_zero_iff_norm.mp hvS⟩⟩
  obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_setOf_isUnitConeConfig hK T).exists_isMinOn hS_ne
    (continuous_mutualCoherence T).continuousOn
  refine ⟨u₀, hu₀, le_antisymm ?_ (coneMutualCoherence_le_of_isUnitConeConfig hu₀)⟩
  exact le_csInf ⟨mutualCoherence u₀, ⟨u₀, hu₀, rfl⟩⟩ (by rintro _ ⟨u, hu, rfl⟩; exact hmin hu)

/-- Under finite-dimensional compactness and nonemptiness on the unit sphere, `K` admits a `T`-point
unit configuration of mutual coherence `≤ ε` if and only if `coneMutualCoherence K T ≤ ε`. -/
theorem exists_isUnitConeConfig_mutualCoherence_le_iff [FiniteDimensional ℝ E] {K : Set E}
    (hK : IsClosed K) (hne : (K ∩ Metric.sphere (0 : E) 1).Nonempty) (T : ℕ) (ε : ℝ) :
    (∃ u : Fin T → E, IsUnitConeConfig K u ∧ mutualCoherence u ≤ ε) ↔
      coneMutualCoherence K T ≤ ε := by
  refine ⟨fun ⟨u, hu, hle⟩ ↦ (coneMutualCoherence_le_of_isUnitConeConfig hu).trans hle,
    fun hle ↦ ?_⟩
  obtain ⟨u, hu, heq⟩ := exists_isUnitConeConfig_mutualCoherence_eq hK hne T
  exact ⟨u, hu, heq.le.trans hle⟩

/-- The `ℕ∞`-valued `ε`-coherence capacity of `K`, defined as the supremum in `ℕ∞` of cardinalities
`T` admitting a unit configuration `u : Fin T → E` in `K` with `mutualCoherence u ≤ ε`. -/
noncomputable def coneEpsCapacity (K : Set E) (ε : ℝ) : ℕ∞ :=
  sSup ((Nat.cast : ℕ → ℕ∞) ''
    {T : ℕ | ∃ u : Fin T → E, IsUnitConeConfig K u ∧ mutualCoherence u ≤ ε})

/-- Definitional formula for `InnerProductGeometry.coneEpsCapacity`. -/
theorem coneEpsCapacity_def (K : Set E) (ε : ℝ) :
    coneEpsCapacity K ε =
      sSup ((Nat.cast : ℕ → ℕ∞) ''
        {T : ℕ | ∃ u : Fin T → E, IsUnitConeConfig K u ∧ mutualCoherence u ≤ ε}) :=
  rfl

/-- Compactness finiteness of `ε`-coherent unit configurations: in a finite-dimensional real inner
product space `E`, whenever `ε < 1`, the set of admissible sizes `T : ℕ` is bounded above. -/
theorem bddAbove_isUnitConeConfig_mutualCoherence_le [FiniteDimensional ℝ E]
    (K : Set E) {ε : ℝ} (hε : ε < 1) :
    BddAbove {T : ℕ | ∃ u : Fin T → E, IsUnitConeConfig K u ∧ mutualCoherence u ≤ ε} := by
  by_cases hε0 : 0 ≤ ε
  · set d : ℕ := Module.finrank ℝ E
    let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (stdOrthonormalBasis ℝ E).repr
    have hcos : Real.cos (Real.arccos ε) < 1 := by rwa [Real.cos_arccos (by linarith) hε.le]
    obtain ⟨B, hB⟩ := bddAbove_admitsSphericalCode_of_cos_lt_one (d := d) hcos
    exact ⟨B, fun T ⟨u, hu, hcoh⟩ ↦ hB ⟨e ∘ u,
      (isSphericalCode_arccos_of_mutualCoherence_le hu.norm_eq_one hcoh hε.le).comp_linearIsometry
        e.toLinearIsometry⟩⟩
  · exact ⟨0, fun _ ⟨u, _, hcoh⟩ ↦ False.elim (hε0 ((mutualCoherence_nonneg u).trans hcoh))⟩

/-- In finite dimension, `coneEpsCapacity K ε` is finite (`< ⊤`) whenever `ε < 1`. -/
theorem coneEpsCapacity_lt_top [FiniteDimensional ℝ E] (K : Set E) {ε : ℝ} (hε : ε < 1) :
    coneEpsCapacity K ε < ⊤ := by
  obtain ⟨B, hB⟩ := bddAbove_isUnitConeConfig_mutualCoherence_le K hε
  refine (sSup_le ?_).trans_lt (by simp : (B : ℕ∞) < ⊤)
  rintro _ ⟨T, hT, rfl⟩
  exact Nat.cast_le.mpr (hB hT)

/-- Sharpness of `ε < 1` in `coneEpsCapacity_lt_top`: if `1 ≤ ε` and `K` meets the unit sphere,
repeating a single unit vector yields `coneEpsCapacity K ε = ⊤`. -/
theorem coneEpsCapacity_eq_top_of_one_le {K : Set E}
    (hne : (K ∩ Metric.sphere (0 : E) 1).Nonempty) {ε : ℝ} (hε : 1 ≤ ε) :
    coneEpsCapacity K ε = ⊤ := by
  obtain ⟨v, hvK, hvS⟩ := hne
  have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hvS
  rw [coneEpsCapacity_def, ENat.sSup_eq_top_of_infinite]
  refine Set.infinite_of_injective_forall_mem (fun _ _ h ↦ Nat.cast_injective h) fun T ↦ ?_
  refine ⟨T, ⟨fun _ ↦ v, fun _ ↦ ⟨hvK, hv1⟩, ?_⟩, rfl⟩
  rw [mutualCoherence_le_iff (by linarith)]
  intro _ _ _
  rw [real_inner_self_eq_norm_sq, hv1, one_pow, abs_one]
  exact hε

/-- Duality between `coneEpsCapacity` and `coneMutualCoherence` for `0 ≤ ε < 1`: when `K` is closed
and meets the unit sphere in finite dimension, `(T : ℕ∞) ≤ coneEpsCapacity K ε` holds if and only
if `coneMutualCoherence K T ≤ ε`. -/
theorem le_coneEpsCapacity_iff_coneMutualCoherence_le [FiniteDimensional ℝ E] {K : Set E}
    (hK : IsClosed K) (hne : (K ∩ Metric.sphere (0 : E) 1).Nonempty) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (T : ℕ) :
    (T : ℕ∞) ≤ coneEpsCapacity K ε ↔ coneMutualCoherence K T ≤ ε := by
  let S : Set ℕ := {k : ℕ | ∃ u : Fin k → E, IsUnitConeConfig K u ∧ mutualCoherence u ≤ ε}
  have hbdd : BddAbove S := bddAbove_isUnitConeConfig_mutualCoherence_le K hε1
  have hM_mem : sSup S ∈ S := Nat.sSup_mem ⟨0, Fin.elim0, fun i ↦ i.elim0, by simp [hε0]⟩ hbdd
  have hcap : coneEpsCapacity K ε = ((sSup S : ℕ) : ℕ∞) := by
    refine le_antisymm (sSup_le ?_) (le_sSup ⟨sSup S, hM_mem, rfl⟩)
    rintro _ ⟨k, hk, rfl⟩
    exact Nat.cast_le.mpr (le_csSup hbdd hk)
  rw [hcap, Nat.cast_le, ← exists_isUnitConeConfig_mutualCoherence_le_iff hK hne T ε]
  refine ⟨fun hle ↦ ?_, fun hT ↦ le_csSup hbdd hT⟩
  obtain ⟨u, hu, hcoh⟩ := hM_mem
  exact ⟨u ∘ Fin.castLE hle, fun i ↦ hu (Fin.castLE hle i),
    (mutualCoherence_comp_injective (Fin.castLE_injective hle) u).trans hcoh⟩

end ConeCoherenceAndCapacity

/-! ### 2. Real Welch Bound, Equiangular Tight Frames, and Gerzon's Bound -/

section WelchAndGerzonHelpers

private lemma inner_outerSelf_outerSelf {n : Type*} [Fintype n] (x y : EuclideanSpace ℝ n) :
    ⟪Matrix.SymmFrobenius.outerSelf x, Matrix.SymmFrobenius.outerSelf y⟫ = ⟪x, y⟫ ^ 2 := by
  rw [Matrix.SymmFrobenius.inner_outerSelf_left, PiLp.inner_apply]
  simp only [Matrix.SymmFrobenius.toMatrix_outerSelf_apply, dotProduct, Matrix.mulVec,
    RCLike.inner_apply, conj_trivial, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma frame_diff_norm_sq {d T : ℕ} (hd : 1 ≤ d) (v : Fin T → EuclideanSpace ℝ (Fin d))
    (hv : ∀ i : Fin T, ‖v i‖ = 1) :
    ‖(∑ i : Fin T, Matrix.SymmFrobenius.outerSelf (v i)) -
        ((T : ℝ) / (d : ℝ)) •
          Matrix.SymmFrobenius.ofIsSymm (1 : Matrix (Fin d) (Fin d) ℝ) Matrix.isSymm_one‖ ^ 2 =
      (∑ i : Fin T, ∑ j : Fin T, ⟪v i, v j⟫ ^ 2) - (T : ℝ) ^ 2 / (d : ℝ) := by
  set A : Matrix.SymmFrobenius (Fin d) := ∑ i : Fin T, Matrix.SymmFrobenius.outerSelf (v i)
  set I_symm : Matrix.SymmFrobenius (Fin d) :=
    Matrix.SymmFrobenius.ofIsSymm (1 : Matrix (Fin d) (Fin d) ℝ) Matrix.isSymm_one
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnormA : ‖A‖ ^ 2 = ∑ i : Fin T, ∑ j : Fin T, ⟪v i, v j⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]; dsimp only [A]
    rw [sum_inner]; simp_rw [inner_sum, inner_outerSelf_outerSelf]
  have hinnerAI : ⟪A, I_symm⟫ = (T : ℝ) := by
    simp only [A, sum_inner, Matrix.SymmFrobenius.inner_outerSelf_left, I_symm,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.one_mulVec]
    have h1 : ∀ i : Fin T, (v i).ofLp ⬝ᵥ (v i).ofLp = 1 := fun i ↦ by
      have hsq : ‖v i‖ ^ 2 = 1 := by rw [hv i, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq
    simp [h1]
  have hnormI : ‖I_symm‖ ^ 2 = (d : ℝ) := by
    rw [Matrix.SymmFrobenius.norm_sq_eq_trace_sq]
    simp [I_symm]
  rw [norm_sub_sq_real, hnormA, inner_smul_right, hinnerAI, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, hnormI]
  have hdiv : ((T : ℝ) / (d : ℝ)) ^ 2 * (d : ℝ) = (T : ℝ) ^ 2 / (d : ℝ) := by
    rw [div_pow, div_mul_eq_mul_div, sq (d : ℝ), mul_div_mul_right _ _ hd_pos.ne']
  have hmid : 2 * ((T : ℝ) / (d : ℝ) * (T : ℝ)) = 2 * ((T : ℝ) ^ 2 / (d : ℝ)) := by ring
  linarith

private lemma sum_outerSelf_eq_iff_tight {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d T : ℕ} (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (u : Fin T → E) :
    (∑ i : Fin T, Matrix.SymmFrobenius.outerSelf (e (u i)) =
        ((T : ℝ) / (d : ℝ)) •
          Matrix.SymmFrobenius.ofIsSymm (1 : Matrix (Fin d) (Fin d) ℝ) Matrix.isSymm_one) ↔
      ∀ x : E, ∑ i : Fin T, ⟪u i, x⟫ • u i = ((T : ℝ) / (d : ℝ)) • x := by
  set c : ℝ := (T : ℝ) / (d : ℝ)
  set A : Matrix.SymmFrobenius (Fin d) := ∑ i : Fin T, Matrix.SymmFrobenius.outerSelf (e (u i))
  set I_symm : Matrix.SymmFrobenius (Fin d) :=
    Matrix.SymmFrobenius.ofIsSymm (1 : Matrix (Fin d) (Fin d) ℝ) Matrix.isSymm_one
  refine ⟨fun hmat x ↦ e.injective ?_, fun htight ↦ ?_⟩
  · ext k
    have hmv := congrFun (congrArg (fun M : Matrix.SymmFrobenius (Fin d) ↦
      M.toMatrix.mulVec (e x).ofLp) hmat) k
    have hrhs : ((c • I_symm).toMatrix.mulVec (e x).ofLp) k = c * (e x).ofLp k := by
      simp [I_symm, Matrix.smul_mulVec]
    have hlhs : (A.toMatrix.mulVec (e x).ofLp) k =
        ∑ i : Fin T, ⟪u i, x⟫ * (e (u i)).ofLp k := by
      simp only [A, map_sum, Matrix.sum_apply, Matrix.mulVec, dotProduct,
        Matrix.SymmFrobenius.toMatrix_outerSelf_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← e.inner_map_map, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    exact hlhs.symm.trans (hmv.trans hrhs)
  · ext k l
    have hx := congrArg (fun z : E ↦ (e z).ofLp k) (htight (e.symm (EuclideanSpace.single l 1)))
    simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, e.apply_symm_apply] at hx
    have hin : ∀ i : Fin T, ⟪u i, e.symm (EuclideanSpace.single l 1)⟫ = (e (u i)).ofLp l :=
      fun i ↦ by
        rw [← e.inner_map_map, e.apply_symm_apply, EuclideanSpace.inner_single_right]
        simp
    simp only [hin] at hx
    have hA : A.toMatrix k l = ∑ i : Fin T, (e (u i)).ofLp l * (e (u i)).ofLp k := by
      simp only [A, map_sum, Matrix.sum_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hI : (c • I_symm).toMatrix k l =
        c * (EuclideanSpace.single l (1 : ℝ) : EuclideanSpace ℝ (Fin d)).ofLp k := by
      by_cases hkl : k = l <;> simp [I_symm, hkl]
    exact hA.trans (hx.trans hI.symm)

private lemma sum_sq_inner_le_of_norm_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : ℕ} (hT : 1 ≤ T) {u : Fin T → E} (hu : ∀ i : Fin T, ‖u i‖ = 1) :
    (∑ i : Fin T, ∑ j : Fin T, ⟪u i, u j⟫ ^ 2) ≤
      (T : ℝ) + (T : ℝ) * ((T : ℝ) - 1) * mutualCoherence u ^ 2 := by
  have hrow : ∀ i : Fin T, (∑ j : Fin T, ⟪u i, u j⟫ ^ 2) ≤
      1 + ((T : ℝ) - 1) * mutualCoherence u ^ 2 := fun i ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      real_inner_self_eq_norm_sq, hu i, one_pow, one_pow]
    have hoff : (∑ j ∈ Finset.univ.erase i, ⟪u i, u j⟫ ^ 2) ≤
        ((T : ℝ) - 1) * mutualCoherence u ^ 2 := by
      calc ∑ j ∈ Finset.univ.erase i, ⟪u i, u j⟫ ^ 2
        _ ≤ ∑ _j ∈ Finset.univ.erase i, mutualCoherence u ^ 2 := Finset.sum_le_sum fun j hj ↦ by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (abs_inner_le_mutualCoherence u (Finset.ne_of_mem_erase hj).symm) 2
        _ = ((T : ℝ) - 1) * mutualCoherence u ^ 2 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hT, Nat.cast_one]
    linarith
  calc ∑ i : Fin T, ∑ j : Fin T, ⟪u i, u j⟫ ^ 2
    _ ≤ ∑ _i : Fin T, (1 + ((T : ℝ) - 1) * mutualCoherence u ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (T : ℝ) + (T : ℝ) * ((T : ℝ) - 1) * mutualCoherence u ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma norm_single_one {n : ℕ} (i : Fin n) :
    ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_single_left]
  simp

end WelchAndGerzonHelpers

section EquiangularDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A `T`-tuple `u : Fin T → E` is *real equiangular* if every entry has unit norm and there exists
`α < 1` such that `|⟪u i, u j⟫| = α` for all distinct `i ≠ j`. -/
def IsRealEquiangular {T : ℕ} (u : Fin T → E) : Prop :=
  (∀ i : Fin T, ‖u i‖ = 1) ∧ ∃ α : ℝ, α < 1 ∧ ∀ i j : Fin T, i ≠ j → |⟪u i, u j⟫| = α

/-- Definitional formula for `InnerProductGeometry.IsRealEquiangular`. -/
theorem isRealEquiangular_def {T : ℕ} (u : Fin T → E) :
    IsRealEquiangular u ↔
      (∀ i : Fin T, ‖u i‖ = 1) ∧ ∃ α : ℝ, α < 1 ∧ ∀ i j : Fin T, i ≠ j → |⟪u i, u j⟫| = α :=
  Iff.rfl

@[simp, grind =]
theorem isRealEquiangular_iff {T : ℕ} {u : Fin T → E} :
    IsRealEquiangular u ↔
      (∀ i : Fin T, ‖u i‖ = 1) ∧ ∃ α : ℝ, α < 1 ∧ ∀ i j : Fin T, i ≠ j → |⟪u i, u j⟫| = α :=
  Iff.rfl

/-- A `T`-tuple `u : Fin T → E` is a *real equiangular tight frame* (`IsRealETF`) if it is real
equiangular and satisfies `∑ i, ⟪u i, x⟫ • u i = ((T : ℝ) / Module.finrank ℝ E) • x` for all `x`. -/
def IsRealETF {T : ℕ} (u : Fin T → E) : Prop :=
  IsRealEquiangular u ∧
    ∀ x : E, ∑ i : Fin T, ⟪u i, x⟫ • u i = ((T : ℝ) / (Module.finrank ℝ E : ℝ)) • x

/-- Definitional formula for `InnerProductGeometry.IsRealETF`. -/
theorem isRealETF_def {T : ℕ} (u : Fin T → E) :
    IsRealETF u ↔
      IsRealEquiangular u ∧
        ∀ x : E, ∑ i : Fin T, ⟪u i, x⟫ • u i = ((T : ℝ) / (Module.finrank ℝ E : ℝ)) • x :=
  Iff.rfl

@[simp, grind =]
theorem isRealETF_iff {T : ℕ} {u : Fin T → E} :
    IsRealETF u ↔
      IsRealEquiangular u ∧
        ∀ x : E, ∑ i : Fin T, ⟪u i, x⟫ • u i = ((T : ℝ) / (Module.finrank ℝ E : ℝ)) • x :=
  Iff.rfl

theorem IsRealETF.isRealEquiangular {T : ℕ} {u : Fin T → E} (h : IsRealETF u) :
    IsRealEquiangular u :=
  h.1

theorem IsRealETF.sum_inner_smul_eq {T : ℕ} {u : Fin T → E} (h : IsRealETF u) (x : E) :
    ∑ i : Fin T, ⟪u i, x⟫ • u i = ((T : ℝ) / (Module.finrank ℝ E : ℝ)) • x :=
  h.2 x

end EquiangularDefs

section WelchAndGerzonTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **First real Welch sum bound**: for unit vectors `u : Fin T → E` in a finite-dimensional real
inner product space of dimension `d ≥ 1`, `(T : ℝ) ^ 2 / d ≤ ∑ i, ∑ j, ⟪u i, u j⟫ ^ 2`. -/
theorem welch_sum_sq_bound_real (hd : 1 ≤ Module.finrank ℝ E) {T : ℕ} {u : Fin T → E}
    (hu : ∀ i : Fin T, ‖u i‖ = 1) :
    (T : ℝ) ^ 2 / (Module.finrank ℝ E : ℝ) ≤ ∑ i : Fin T, ∑ j : Fin T, ⟪u i, u j⟫ ^ 2 := by
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := (stdOrthonormalBasis ℝ E).repr
  have hid := frame_diff_norm_sq hd (e ∘ u) fun i ↦ (e.norm_map (u i)).trans (hu i)
  have hsum : (∑ i : Fin T, ∑ j : Fin T, ⟪(e ∘ u) i, (e ∘ u) j⟫ ^ 2) =
      ∑ i : Fin T, ∑ j : Fin T, ⟪u i, u j⟫ ^ 2 := by simp [e.inner_map_map]
  have hnn : 0 ≤ (∑ i : Fin T, ∑ j : Fin T, ⟪u i, u j⟫ ^ 2) -
      (T : ℝ) ^ 2 / (Module.finrank ℝ E : ℝ) := by
    rw [← hsum, ← hid]
    exact sq_nonneg _
  linarith

/-- **Real Welch bound**: for `T` unit vectors `u : Fin T → E` in a finite-dimensional real inner
product space of dimension `d = Module.finrank ℝ E ≥ 1` with `d < T`,
`((T : ℝ) - d) / (d * (T - 1)) ≤ mutualCoherence u ^ 2`. -/
theorem welch_bound_real (hd : 1 ≤ Module.finrank ℝ E) {T : ℕ} (hdT : Module.finrank ℝ E < T)
    {u : Fin T → E} (hu : ∀ i : Fin T, ‖u i‖ = 1) :
    ((T : ℝ) - (Module.finrank ℝ E : ℝ)) / ((Module.finrank ℝ E : ℝ) * ((T : ℝ) - 1)) ≤
      mutualCoherence u ^ 2 := by
  set d : ℕ := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 2 ≤ T)
  have hTm1_pos : (0 : ℝ) < (T : ℝ) - 1 := by linarith
  have hmul := (div_le_iff₀ hd_pos).mp
    ((welch_sum_sq_bound_real hd hu).trans (sum_sq_inner_le_of_norm_eq_one (by omega) hu))
  rw [div_le_iff₀ (mul_pos hd_pos hTm1_pos)]
  nlinarith

/-- **Cone Welch bound**: for any subset `K ⊆ E` meeting the unit sphere in a finite-dimensional
real inner product space with `1 ≤ d < T` (`d = Module.finrank ℝ E`),
`((T : ℝ) - d) / (d * (T - 1)) ≤ coneMutualCoherence K T ^ 2`. -/
theorem welch_bound_coneMutualCoherence {K : Set E}
    (hne : (K ∩ Metric.sphere (0 : E) 1).Nonempty) (hd : 1 ≤ Module.finrank ℝ E) {T : ℕ}
    (hdT : Module.finrank ℝ E < T) :
    ((T : ℝ) - (Module.finrank ℝ E : ℝ)) / ((Module.finrank ℝ E : ℝ) * ((T : ℝ) - 1)) ≤
      coneMutualCoherence K T ^ 2 := by
  set W : ℝ := ((T : ℝ) - (Module.finrank ℝ E : ℝ)) / ((Module.finrank ℝ E : ℝ) * ((T : ℝ) - 1))
  have hd_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 2 ≤ T)
  have hTd : (Module.finrank ℝ E : ℝ) < (T : ℝ) := Nat.cast_lt.mpr hdT
  have hW_nn : 0 ≤ W := div_nonneg (by linarith) (mul_pos hd_pos (by linarith)).le
  obtain ⟨v, hvK, hvS⟩ := hne
  have hsqrt_le : √W ≤ coneMutualCoherence K T := by
    refine le_csInf ⟨mutualCoherence (fun _ : Fin T ↦ v),
      ⟨fun _ ↦ v, fun _ ↦ ⟨hvK, mem_sphere_zero_iff_norm.mp hvS⟩, rfl⟩⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    exact Real.sqrt_le_iff.mpr ⟨mutualCoherence_nonneg u, welch_bound_real hd hdT hu.norm_eq_one⟩
  calc W = (√W) ^ 2 := (Real.sq_sqrt hW_nn).symm
    _ ≤ coneMutualCoherence K T ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg W) hsqrt_le 2

/-- **Inverted Welch cardinality ceiling** (`d * ε ^ 2 < 1` form): if `d = Module.finrank ℝ E ≥ 1`,
`(d : ℝ) * ε ^ 2 < 1`, and `u : Fin T → E` consists of unit vectors with `mutualCoherence u ≤ ε`,
then `(T : ℝ) ≤ d * (1 - ε ^ 2) / (1 - d * ε ^ 2)` for all `T : ℕ`. -/
theorem welch_card_le_of_mutualCoherence_le (hd : 1 ≤ Module.finrank ℝ E) {T : ℕ} {u : Fin T → E}
    {ε : ℝ} (hdε : (Module.finrank ℝ E : ℝ) * ε ^ 2 < 1) (hu : ∀ i : Fin T, ‖u i‖ = 1)
    (hcoh : mutualCoherence u ≤ ε) :
    (T : ℝ) ≤ (Module.finrank ℝ E : ℝ) * (1 - ε ^ 2) / (1 - (Module.finrank ℝ E : ℝ) * ε ^ 2) := by
  set d : ℕ := Module.finrank ℝ E
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rw [le_div_iff₀ (sub_pos.mpr hdε)]
  rcases le_or_gt T d with hTd | hdT
  · rcases Nat.eq_zero_or_pos T with rfl | hTpos
    · have hε2 : ε ^ 2 < 1 := by nlinarith [sq_nonneg ε]
      simp only [Nat.cast_zero, zero_mul]
      exact mul_nonneg (by positivity) (by linarith)
    · have hTd_r : (T : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hTd
      have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hTpos
      have hnn : 0 ≤ ((d : ℝ) - (T : ℝ)) + (d : ℝ) * ((T : ℝ) - 1) * ε ^ 2 :=
        add_nonneg (by linarith) (mul_nonneg (mul_nonneg (by positivity) (by linarith))
          (sq_nonneg ε))
      linarith
  · have hw := (welch_bound_real hd hdT hu).trans
      (pow_le_pow_left₀ (mutualCoherence_nonneg u) hcoh 2)
    have hT2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 2 ≤ T)
    have hmul := (div_le_iff₀ (mul_pos (by positivity : (0 : ℝ) < d) (by linarith))).mp hw
    nlinarith

/-- **Inverted Welch cardinality ceiling** (`ε < 1 / √d` form): if `d = Module.finrank ℝ E ≥ 1`,
`ε < 1 / √(d : ℝ)`, and `u : Fin T → E` consists of unit vectors with `mutualCoherence u ≤ ε`,
then `(T : ℝ) ≤ d * (1 - ε ^ 2) / (1 - d * ε ^ 2)`. -/
theorem welch_card_le_of_lt_inv_sqrt (hd : 1 ≤ Module.finrank ℝ E) {T : ℕ} {u : Fin T → E} {ε : ℝ}
    (hε : ε < 1 / √(Module.finrank ℝ E : ℝ)) (hu : ∀ i : Fin T, ‖u i‖ = 1)
    (hcoh : mutualCoherence u ≤ ε) :
    (T : ℝ) ≤ (Module.finrank ℝ E : ℝ) * (1 - ε ^ 2) / (1 - (Module.finrank ℝ E : ℝ) * ε ^ 2) := by
  have hε0 : 0 ≤ ε := (mutualCoherence_nonneg u).trans hcoh
  have hd_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrt_pos : 0 < √(Module.finrank ℝ E : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hprod : ε * √(Module.finrank ℝ E : ℝ) < 1 := (lt_div_iff₀ hrt_pos).mp hε
  have hdε : (Module.finrank ℝ E : ℝ) * ε ^ 2 < 1 := by
    have hsq := pow_lt_pow_left₀ hprod (mul_nonneg hε0 hrt_pos.le) two_ne_zero
    rwa [mul_pow, Real.sq_sqrt hd_pos.le, one_pow, mul_comm] at hsq
  exact welch_card_le_of_mutualCoherence_le hd hdε hu hcoh

/-- Every real equiangular tight frame with `Module.finrank ℝ E < T` saturates the real Welch
bound. -/
theorem IsRealETF.mutualCoherence_sq_eq {T : ℕ} {u : Fin T → E} (hetf : IsRealETF u)
    (hdT : Module.finrank ℝ E < T) :
    mutualCoherence u ^ 2 =
      ((T : ℝ) - (Module.finrank ℝ E : ℝ)) / ((Module.finrank ℝ E : ℝ) * ((T : ℝ) - 1)) := by
  set d : ℕ := Module.finrank ℝ E
  obtain ⟨⟨hu_norm, α, _, hα⟩, htight⟩ := hetf
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos_nat
  · have : Subsingleton E := Module.finrank_zero_iff.mp hd0
    have h1 := hu_norm ⟨0, by omega⟩
    rw [Subsingleton.elim (u ⟨0, by omega⟩) 0, norm_zero] at h1
    exact False.elim (zero_ne_one h1)
  · have hT2 : 2 ≤ T := by omega
    have hcoh_eq : mutualCoherence u = α := by
      obtain ⟨i, j, hij, heq⟩ := exists_ne_abs_inner_eq_mutualCoherence hT2 u
      exact heq.symm.trans (hα i j hij)
    let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (stdOrthonormalBasis ℝ E).repr
    have hmat := (sum_outerSelf_eq_iff_tight e u).mpr htight
    have hid := frame_diff_norm_sq hd_pos_nat (e ∘ u) fun i ↦ (e.norm_map (u i)).trans (hu_norm i)
    rw [show (∑ i : Fin T, Matrix.SymmFrobenius.outerSelf ((e ∘ u) i)) =
      ∑ i : Fin T, Matrix.SymmFrobenius.outerSelf (e (u i)) from rfl, hmat, sub_self, norm_zero,
      zero_pow two_ne_zero] at hid
    have hsum_eq : (∑ i : Fin T, ∑ j : Fin T, ⟪u i, u j⟫ ^ 2) = (T : ℝ) ^ 2 / (d : ℝ) := by
      have hv : (∑ i : Fin T, ∑ j : Fin T, ⟪(e ∘ u) i, (e ∘ u) j⟫ ^ 2) =
          ∑ i : Fin T, ∑ j : Fin T, ⟪u i, u j⟫ ^ 2 := by simp [e.inner_map_map]
      linarith
    have hrow : ∀ i : Fin T, (∑ j : Fin T, ⟪u i, u j⟫ ^ 2) =
        1 + ((T : ℝ) - 1) * mutualCoherence u ^ 2 := fun i ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        real_inner_self_eq_norm_sq, hu_norm i, one_pow, one_pow]
      have hoff : ∀ j ∈ Finset.univ.erase i, ⟪u i, u j⟫ ^ 2 = mutualCoherence u ^ 2 :=
        fun j hj ↦ by rw [← sq_abs, hα i j (Finset.ne_of_mem_erase hj).symm, hcoh_eq]
      rw [Finset.sum_congr rfl hoff, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one]
    have hsum_coh : (∑ i : Fin T, ∑ j : Fin T, ⟪u i, u j⟫ ^ 2) =
        (T : ℝ) + (T : ℝ) * ((T : ℝ) - 1) * mutualCoherence u ^ 2 := by
      simp_rw [hrow]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos_nat
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    have hT2_r : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
    rw [eq_div_iff (mul_pos hd_pos (by linarith : (0 : ℝ) < (T : ℝ) - 1)).ne']
    have hmul : ((T : ℝ) + (T : ℝ) * ((T : ℝ) - 1) * mutualCoherence u ^ 2) * (d : ℝ) =
        (T : ℝ) ^ 2 := by rw [hsum_coh.symm.trans hsum_eq, div_mul_cancel₀ _ hd_pos.ne']
    nlinarith

/-- **Welch equality characterization (`dim E ≥ 2`)**: for `T` unit vectors `u : Fin T → E` in a
finite-dimensional real inner product space with `2 ≤ d < T` (`d = Module.finrank ℝ E`), equality
`mutualCoherence u ^ 2 = (T - d) / (d * (T - 1))` holds if and only if `IsRealETF u`. -/
theorem welch_eq_iff_isRealETF (hd : 2 ≤ Module.finrank ℝ E) {T : ℕ}
    (hdT : Module.finrank ℝ E < T) {u : Fin T → E} (hu : ∀ i : Fin T, ‖u i‖ = 1) :
    mutualCoherence u ^ 2 =
        ((T : ℝ) - (Module.finrank ℝ E : ℝ)) / ((Module.finrank ℝ E : ℝ) * ((T : ℝ) - 1)) ↔
      IsRealETF u := by
  refine ⟨fun heq ↦ ?_, fun hetf ↦ hetf.mutualCoherence_sq_eq hdT⟩
  set d : ℕ := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hT3 : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 3 ≤ T)
  have hTm1_pos : (0 : ℝ) < (T : ℝ) - 1 := by linarith
  have hup_val : (T : ℝ) + (T : ℝ) * ((T : ℝ) - 1) * mutualCoherence u ^ 2 =
      (T : ℝ) ^ 2 / (d : ℝ) := by
    rw [heq, eq_div_iff hd_pos.ne']
    have hcan : (((T : ℝ) - (d : ℝ)) / ((d : ℝ) * ((T : ℝ) - 1))) * ((d : ℝ) * ((T : ℝ) - 1)) =
        (T : ℝ) - (d : ℝ) := div_mul_cancel₀ _ (mul_pos hd_pos hTm1_pos).ne'
    nlinarith
  have hsum_eq : (∑ i : Fin T, ∑ j : Fin T, ⟪u i, u j⟫ ^ 2) = (T : ℝ) ^ 2 / (d : ℝ) :=
    le_antisymm ((sum_sq_inner_le_of_norm_eq_one (by omega) hu).trans_eq hup_val)
      (welch_sum_sq_bound_real (by omega) hu)
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (stdOrthonormalBasis ℝ E).repr
  have htight : ∀ x : E, ∑ i : Fin T, ⟪u i, x⟫ • u i = ((T : ℝ) / (d : ℝ)) • x := by
    rw [← sum_outerSelf_eq_iff_tight e]
    have hid := frame_diff_norm_sq (by omega) (e ∘ u) fun i ↦ (e.norm_map (u i)).trans (hu i)
    have hv : (∑ i : Fin T, ∑ j : Fin T, ⟪(e ∘ u) i, (e ∘ u) j⟫ ^ 2) =
        ∑ i : Fin T, ∑ j : Fin T, ⟪u i, u j⟫ ^ 2 := by simp [e.inner_map_map]
    rw [hv, hsum_eq, sub_self] at hid
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hid))
  have hcoh_lt_one : mutualCoherence u < 1 := by
    have hsq_lt : mutualCoherence u ^ 2 < 1 := by
      rw [heq, div_lt_one (mul_pos hd_pos hTm1_pos)]; nlinarith
    nlinarith [mutualCoherence_nonneg u]
  have hterm : ∀ i : Fin T, ∀ k ∈ Finset.univ.erase i, ⟪u i, u k⟫ ^ 2 ≤ mutualCoherence u ^ 2 :=
    fun i k hk ↦ by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_inner_le_mutualCoherence u (Finset.ne_of_mem_erase hk).symm) 2
  have hrow_le : ∀ i : Fin T, (∑ j : Fin T, ⟪u i, u j⟫ ^ 2) ≤
      1 + ∑ _j ∈ Finset.univ.erase i, mutualCoherence u ^ 2 := fun i ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      real_inner_self_eq_norm_sq, hu i, one_pow, one_pow]
    linarith [Finset.sum_le_sum (hterm i)]
  have htot_eq : (∑ i : Fin T, ∑ j : Fin T, ⟪u i, u j⟫ ^ 2) =
      ∑ i : Fin T, (1 + ∑ _j ∈ Finset.univ.erase i, mutualCoherence u ^ 2) := by
    rw [hsum_eq, ← hup_val]
    have hcard : ∀ i : Fin T, (∑ _j ∈ Finset.univ.erase i, mutualCoherence u ^ 2) =
        ((T : ℝ) - 1) * mutualCoherence u ^ 2 := fun i ↦ by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one]
    simp_rw [hcard]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hrow_eq := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hrow_le i).mp htot_eq
  refine ⟨⟨hu, mutualCoherence u, hcoh_lt_one, fun i j hij ↦ ?_⟩, htight⟩
  have hi := hrow_eq i (Finset.mem_univ i)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    real_inner_self_eq_norm_sq, hu i, one_pow, one_pow, add_right_inj] at hi
  have hj_sq := (Finset.sum_eq_sum_iff_of_le (hterm i)).mp hi j
    (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
  rw [← sq_abs] at hj_sq
  exact (sq_eq_sq₀ (abs_nonneg _) (mutualCoherence_nonneg u)).mp hj_sq

/-- **Real Gerzon bound**: in a finite-dimensional real inner product space of dimension
`d = Module.finrank ℝ E`, every real equiangular configuration `u : Fin T → E` satisfies
`T ≤ d * (d + 1) / 2`. -/
theorem card_le_choose_of_isRealEquiangular {T : ℕ} {u : Fin T → E} (hu : IsRealEquiangular u) :
    T ≤ Module.finrank ℝ E * (Module.finrank ℝ E + 1) / 2 := by
  set d : ℕ := Module.finrank ℝ E
  obtain ⟨hu_norm, α, hα1, hα⟩ := hu
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · rcases Nat.eq_zero_or_pos T with rfl | hT_pos
    · simp
    · have : Subsingleton E := Module.finrank_zero_iff.mp hd0
      have h1 := hu_norm ⟨0, hT_pos⟩
      rw [Subsingleton.elim (u ⟨0, hT_pos⟩) 0, norm_zero] at h1
      exact False.elim (zero_ne_one h1)
  · rcases le_or_gt T 1 with hT1 | hT2
    · have : 2 ≤ d * (d + 1) := by nlinarith
      omega
    · let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (stdOrthonormalBasis ℝ E).repr
      let P : Fin T → Matrix.SymmFrobenius (Fin d) :=
        fun i ↦ Matrix.SymmFrobenius.outerSelf (e (u i))
      have hα0 : 0 ≤ α := by
        have h01 := hα ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
        exact h01 ▸ abs_nonneg _
      have h1mα : 0 < 1 - α ^ 2 := by nlinarith
      have hlin : LinearIndependent ℝ P := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have heq_j : ∀ j : Fin T, (1 - α ^ 2) * c j + α ^ 2 * (∑ i : Fin T, c i) = 0 := fun j ↦ by
          have h0 : ⟪∑ i : Fin T, c i • P i, P j⟫ = 0 := by rw [hc, inner_zero_left]
          simp only [P, sum_inner, real_inner_smul_left, inner_outerSelf_outerSelf,
            e.inner_map_map] at h0
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
            real_inner_self_eq_norm_sq, hu_norm j, one_pow, one_pow, mul_one] at h0
          have hoff : ∀ i ∈ Finset.univ.erase j, c i * ⟪u i, u j⟫ ^ 2 = c i * α ^ 2 :=
            fun i hi ↦ by rw [← sq_abs, hα i j (Finset.ne_of_mem_erase hi)]
          rw [Finset.sum_congr rfl hoff, ← Finset.sum_mul] at h0
          have hsplit : c j + (∑ i ∈ Finset.univ.erase j, c i) * α ^ 2 =
              (1 - α ^ 2) * c j + α ^ 2 * (∑ i : Fin T, c i) := by
            rw [← Finset.add_sum_erase Finset.univ c (Finset.mem_univ j)]; ring
          linarith
        have hsum_zero : ∑ i : Fin T, c i = 0 := by
          have hsum := Finset.sum_eq_zero (s := Finset.univ) fun j _ ↦ heq_j j
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
          have hcoef : 0 < (1 - α ^ 2) + (T : ℝ) * α ^ 2 :=
            add_pos_of_pos_of_nonneg h1mα (mul_nonneg (Nat.cast_nonneg T) (sq_nonneg α))
          nlinarith
        intro j
        have hj := heq_j j
        rw [hsum_zero, mul_zero, add_zero] at hj
        exact (mul_eq_zero.mp hj).resolve_left h1mα.ne'
      have hcard := hlin.fintype_card_le_finrank
      rwa [Fintype.card_fin, (Matrix.SymmFrobenius.svecLinearEquiv d).finrank_eq,
        Module.finrank_fintype_fun_eq_card, Matrix.card_upperTriIdx] at hcard

end WelchAndGerzonTheorems

section NonnegOrthantWelch

/-- Welch lower bound on `coneMutualCoherence` for `ProperCone.nonnegOrthant (Fin d)` when
`1 ≤ d < T`. -/
theorem welch_bound_coneMutualCoherence_nonnegOrthant {d T : ℕ} (hd : 1 ≤ d) (hdT : d < T) :
    ((T : ℝ) - (d : ℝ)) / ((d : ℝ) * ((T : ℝ) - 1)) ≤
      coneMutualCoherence (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d))) T ^
        2 := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hne : ((ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d))) ∩
      Metric.sphere 0 1).Nonempty := by
    refine ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, ?_, ?_⟩
    · rw [SetLike.mem_coe, ProperCone.mem_nonnegOrthant_iff]
      intro i
      by_cases hi : i = ⟨0, by omega⟩ <;> simp [hi]
    · rw [mem_sphere_zero_iff_norm, norm_single_one]
  simpa [hfin] using welch_bound_coneMutualCoherence hne (hfin.symm ▸ hd) (hfin.symm ▸ hdT)

/-- Coordinate-ray orthogonality in the nonnegative orthant: for `T ≤ d`,
`coneMutualCoherence (ProperCone.nonnegOrthant (Fin d)) T = 0`. -/
theorem coneMutualCoherence_nonnegOrthant_eq_zero {d T : ℕ} (hTd : T ≤ d) :
    coneMutualCoherence (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d))) T =
      0 := by
  let u : Fin T → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single (Fin.castLE hTd i) 1
  have hu : IsUnitConeConfig (ProperCone.nonnegOrthant (Fin d) : Set _) u := fun i ↦ by
    refine ⟨?_, norm_single_one _⟩
    rw [SetLike.mem_coe, ProperCone.mem_nonnegOrthant_iff]
    intro j
    by_cases hj : j = Fin.castLE hTd i <;> simp [u, hj]
  have hcoh : mutualCoherence u = 0 := by
    refine le_antisymm ((mutualCoherence_le_iff le_rfl).mpr fun i j hij ↦ ?_)
      (mutualCoherence_nonneg u)
    have hne : Fin.castLE hTd i ≠ Fin.castLE hTd j := (Fin.castLE_injective hTd).ne hij
    simp [u, EuclideanSpace.inner_single_left, hne.symm]
  exact le_antisymm ((coneMutualCoherence_le_of_isUnitConeConfig hu).trans_eq hcoh)
    (coneMutualCoherence_nonneg _ _)

end NonnegOrthantWelch

/-! ### 3. Rankin's Obtuse Spherical-Code Bounds and Lorentz Extreme-Ray Wall -/

section RankinObtuseSum

/-- **Rankin's quantitative obtuse sum bound**: in any real inner product space `E`, if unit
vectors `u : Fin N → E` satisfy `⟪u i, u j⟫ ≤ -α` for all `i ≠ j` with `0 < α`, then
`(N : ℝ) ≤ 1 + 1 / α`. -/
theorem rankin_obtuse_sum_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} {u : Fin N → E} {α : ℝ} (hα : 0 < α) (hu : ∀ i : Fin N, ‖u i‖ = 1)
    (hinner : ∀ i j : Fin N, i ≠ j → ⟪u i, u j⟫ ≤ -α) :
    (N : ℝ) ≤ 1 + 1 / α := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero]; positivity
  · have hsum_nn : 0 ≤ ‖∑ i : Fin N, u i‖ ^ 2 := sq_nonneg _
    rw [← real_inner_self_eq_norm_sq, sum_inner] at hsum_nn
    simp_rw [inner_sum] at hsum_nn
    have hrow : ∀ i : Fin N, (∑ j : Fin N, ⟪u i, u j⟫) ≤ 1 - α * ((N : ℝ) - 1) := fun i ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        real_inner_self_eq_norm_sq, hu i, one_pow]
      have hoff : (∑ j ∈ Finset.univ.erase i, ⟪u i, u j⟫) ≤ -α * ((N : ℝ) - 1) := by
        calc ∑ j ∈ Finset.univ.erase i, ⟪u i, u j⟫
          _ ≤ ∑ _j ∈ Finset.univ.erase i, (-α) :=
              Finset.sum_le_sum fun j hj ↦ hinner i j (Finset.ne_of_mem_erase hj).symm
          _ = -α * ((N : ℝ) - 1) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]
              ring
      linarith
    have htot : (∑ i : Fin N, ∑ j : Fin N, ⟪u i, u j⟫) ≤
        (N : ℝ) * (1 - α * ((N : ℝ) - 1)) := by
      calc ∑ i : Fin N, ∑ j : Fin N, ⟪u i, u j⟫
        _ ≤ ∑ _i : Fin N, (1 - α * ((N : ℝ) - 1)) := Finset.sum_le_sum fun i _ ↦ hrow i
        _ = (N : ℝ) * (1 - α * ((N : ℝ) - 1)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hfac : 0 ≤ 1 - α * ((N : ℝ) - 1) :=
      nonneg_of_mul_nonneg_right (hsum_nn.trans htot) (Nat.cast_pos.mpr hN)
    have hdiv : (N : ℝ) - 1 ≤ 1 / α := (le_div_iff₀' hα).mpr (by linarith)
    linarith

end RankinObtuseSum

section RankinFiniteDim

private lemma rankin_strict_obtuse_aux :
    ∀ D : ℕ, ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = D → ∀ {N : ℕ} {u : Fin N → E},
        (∀ i : Fin N, u i ≠ 0) → (∀ i j : Fin N, i ≠ j → ⟪u i, u j⟫ < 0) → N ≤ D + 1
  | 0, E, _, _, _, hd, N, u, hu, _ => by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · omega
      · have : Subsingleton E := Module.finrank_zero_iff.mp hd
        exact False.elim (hu ⟨0, hN⟩ (Subsingleton.elim _ 0))
  | D + 1, E, _, _, _, hd, N, u, hu, hinner => by
      rcases le_or_gt N 2 with hN2 | hN3
      · omega
      · obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
        have hM2 : 2 ≤ M := by omega
        let w : E := u (Fin.last M)
        have hw0 : w ≠ 0 := hu (Fin.last M)
        have hw_sq : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw0)
        let W : Submodule ℝ E := (ℝ ∙ w)ᗮ
        have hfinW : Module.finrank ℝ W = D := by
          have horth := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ w)
          have hspan : Module.finrank ℝ (ℝ ∙ w) = 1 := finrank_span_singleton hw0
          dsimp only [W]; omega
        let z_raw : Fin M → E := fun i ↦ u i.castSucc - (⟪u i.castSucc, w⟫ / ‖w‖ ^ 2) • w
        have horth_w : ∀ i : Fin M, ⟪w, z_raw i⟫ = 0 := fun i ↦ by
          simp only [z_raw, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
            real_inner_comm w (u i.castSucc)]
          rw [div_mul_cancel₀ _ hw_sq.ne', sub_self]
        have hz_mem : ∀ i : Fin M, z_raw i ∈ W := fun i y hy ↦ by
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
          rw [real_inner_smul_left, horth_w i, mul_zero]
        let z : Fin M → W := fun i ↦ ⟨z_raw i, hz_mem i⟩
        have hz_inner : ∀ i j : Fin M, i ≠ j → ⟪z i, z j⟫ < 0 := fun i j hij ↦ by
          change ⟪z_raw i, z_raw j⟫ < 0
          have horth_i : ⟪z_raw i, w⟫ = 0 := by rw [real_inner_comm, horth_w i]
          have hexp : ⟪z_raw i, z_raw j⟫ =
              ⟪u i.castSucc, u j.castSucc⟫ -
                ⟪u i.castSucc, w⟫ * ⟪u j.castSucc, w⟫ / ‖w‖ ^ 2 := by
            calc ⟪z_raw i, u j.castSucc - (⟪u j.castSucc, w⟫ / ‖w‖ ^ 2) • w⟫
              _ = ⟪z_raw i, u j.castSucc⟫ := by
                  rw [inner_sub_right, inner_smul_right, horth_i, mul_zero, sub_zero]
              _ = _ := by
                  simp only [z_raw, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
                  rw [real_inner_comm w (u j.castSucc), div_mul_eq_mul_div]
          rw [hexp]
          have hiw := hinner i.castSucc (Fin.last M) (Fin.castSucc_lt_last i).ne
          have hjw := hinner j.castSucc (Fin.last M) (Fin.castSucc_lt_last j).ne
          have hij_neg := hinner i.castSucc j.castSucc (Fin.castSucc_injective M |>.ne hij)
          linarith [div_pos (mul_pos_of_neg_of_neg hiw hjw) hw_sq]
        have hz_ne : ∀ i : Fin M, z i ≠ 0 := fun i hzi ↦ by
          have hu_eq : u i.castSucc = (⟪u i.castSucc, w⟫ / ‖w‖ ^ 2) • w :=
            sub_eq_zero.mp (congrArg Subtype.val hzi)
          let j : Fin M := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
          have hij : i ≠ j := by
            dsimp only [j]; split_ifs with hi0
            · exact fun h ↦ by have := congrArg Fin.val h; simp [hi0] at this
            · exact fun h ↦ hi0 (congrArg Fin.val h)
          have hiw := hinner i.castSucc (Fin.last M) (Fin.castSucc_lt_last i).ne
          have hjw := hinner (Fin.last M) j.castSucc (Fin.castSucc_lt_last j).ne'
          have hc_neg : ⟪u i.castSucc, w⟫ / ‖w‖ ^ 2 < 0 := div_neg_of_neg_of_pos hiw hw_sq
          have hij_neg := hinner i.castSucc j.castSucc (Fin.castSucc_injective M |>.ne hij)
          rw [hu_eq, real_inner_smul_left] at hij_neg
          linarith [mul_pos_of_neg_of_neg hc_neg hjw]
        have hrec := rankin_strict_obtuse_aux D hfinW hz_ne hz_inner
        omega

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Rankin's strict obtuse dimension bound**: in a finite-dimensional real inner product space `E`
of dimension `D = Module.finrank ℝ E`, any `N` nonzero vectors `u : Fin N → E` with strictly
negative off-diagonal inner products (`⟪u i, u j⟫ < 0` for `i ≠ j`) satisfy `N ≤ D + 1`. -/
theorem rankin_strict_obtuse_bound {N : ℕ} {u : Fin N → E}
    (hu : ∀ i : Fin N, u i ≠ 0) (hinner : ∀ i j : Fin N, i ≠ j → ⟪u i, u j⟫ < 0) :
    N ≤ Module.finrank ℝ E + 1 :=
  rankin_strict_obtuse_aux (Module.finrank ℝ E) rfl hu hinner

/-- **Rankin's nonpositive spherical-code bound**: in a finite-dimensional real inner product space
`E` of dimension `D = Module.finrank ℝ E`, any `N` unit vectors `u : Fin N → E` with nonpositive
off-diagonal inner products (`⟪u i, u j⟫ ≤ 0` for `i ≠ j`) satisfy `N ≤ 2 * D`. -/
theorem rankin_nonpos_bound {N : ℕ} {u : Fin N → E}
    (hu : ∀ i : Fin N, ‖u i‖ = 1) (hinner : ∀ i j : Fin N, i ≠ j → ⟪u i, u j⟫ ≤ 0) :
    N ≤ 2 * Module.finrank ℝ E := by
  set D : ℕ := Module.finrank ℝ E
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D) := (stdOrthonormalBasis ℝ E).repr
  have hcode : IsSphericalCode (Real.pi / 2) (e ∘ u) := by
    refine ⟨fun i ↦ (e.norm_map (u i)).trans (hu i), fun i j hij ↦ ?_⟩
    rw [Real.cos_pi_div_two]; simpa [Function.comp_apply, e.inner_map_map] using hinner i j hij
  have hcos : Real.cos (Real.pi / 2) < 1 := by rw [Real.cos_pi_div_two]; norm_num
  rcases Nat.eq_zero_or_pos D with hD0 | hDpos
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · omega
    · have : Subsingleton E := Module.finrank_zero_iff.mp hD0
      have h1 := hu ⟨0, hN⟩
      rw [Subsingleton.elim (u ⟨0, hN⟩) 0, norm_zero] at h1
      exact False.elim (zero_ne_one h1)
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hDpos) with hD1 | hD2
    · let i₀ : Fin D := ⟨0, by omega⟩
      have huniv : (Finset.univ : Finset (Fin D)) = {i₀} := by ext a; simp [i₀, Fin.ext_iff]; omega
      have hinj := hcode.injective_of_cos_lt_one hcos
      let sgn : Fin N → Bool := fun i ↦ decide (0 ≤ (e (u i)).ofLp i₀)
      have hsgn : Function.Injective sgn := fun i j hij ↦ by
        have habs : ∀ k : Fin N, |(e (u k)).ofLp i₀| = 1 := fun k ↦ by
          have hsq : ‖e (u k)‖ ^ 2 = 1 := by rw [(e.norm_map (u k)).trans (hu k), one_pow]
          rw [EuclideanSpace.norm_sq_eq, huniv, Finset.sum_singleton, Real.norm_eq_abs,
            sq_abs] at hsq
          exact (sq_eq_one_iff.mp hsq).elim (fun hp ↦ by rw [hp, abs_one])
            fun hn ↦ by rw [hn, abs_neg, abs_one]
        have hval : (e (u i)).ofLp i₀ = (e (u j)).ofLp i₀ := by
          by_cases hi : 0 ≤ (e (u i)).ofLp i₀
          · have hj : 0 ≤ (e (u j)).ofLp i₀ := by simpa [sgn, hi] using hij.symm
            rw [← abs_of_nonneg hi, ← abs_of_nonneg hj, habs i, habs j]
          · have hj : ¬ 0 ≤ (e (u j)).ofLp i₀ := by simpa [sgn, hi] using hij.symm
            linarith [abs_of_neg (lt_of_not_ge hi), abs_of_neg (lt_of_not_ge hj), habs i, habs j]
        refine hinj ?_
        ext a
        have ha : a = i₀ := Fin.ext (by simp [i₀]; omega)
        simpa [Function.comp_apply, ha] using hval
      have hle2 : N ≤ 2 := by simpa using Fintype.card_le_of_injective sgn hsgn
      omega
    · have hle := le_sphericalCodeMax_of_cos_lt_one hcos ⟨e ∘ u, hcode⟩
      rwa [sphericalCodeMax_pi_div_two (by omega : 2 ≤ D)] at hle

/-- **Lorentz extreme-ray Rankin wall**: for a finite-dimensional real inner product space `E`
(so `ProperCone.secondOrderCone E` lives in dimension `d = Module.finrank ℝ E + 1`), if `ε < 1 / 2`
and `ψ : Fin N → WithLp 2 (ℝ × E)` are unit vectors generating extreme rays (faces) of
`ProperCone.secondOrderCone E` with `mutualCoherence ψ ≤ ε`, then
`(N : ℝ) ≤ min (Module.finrank ℝ E + 1 : ℝ) (1 + 1 / (1 - 2 * ε))`. -/
theorem lorentz_extremeRay_card_le {N : ℕ} {ψ : Fin N → WithLp 2 (ℝ × E)} {ε : ℝ}
    (hε : ε < 1 / 2) (hnorm : ∀ i : Fin N, ‖ψ i‖ = 1)
    (hface : ∀ i : Fin N, (PointedCone.hull ℝ ({ψ i} : Set (WithLp 2 (ℝ × E)))).IsFaceOf
      (ProperCone.secondOrderCone E).toPointedCone)
    (hcoh : mutualCoherence ψ ≤ ε) :
    (N : ℝ) ≤ min ((Module.finrank ℝ E : ℝ) + 1) (1 + 1 / (1 - 2 * ε)) := by
  have hmem : ∀ i : Fin N, ψ i ∈ ProperCone.secondOrderCone E := fun i ↦
    (hface i).le (Submodule.subset_span (Set.mem_singleton (ψ i)))
  have hα : 0 < 1 - 2 * ε := by linarith
  rcases subsingleton_or_nontrivial E with hsub | hnon
  · rw [Module.finrank_zero_iff.mpr inferInstance, Nat.cast_zero, zero_add]
    have hN1 : N ≤ 1 := by
      by_contra hgt
      have hfst : ∀ i : Fin N, (ψ i).fst = 1 := fun i ↦ by
        have hnn : 0 ≤ (ψ i).fst := ProperCone.fst_nonneg_of_mem_secondOrderCone (hmem i)
        have hsq : ‖ψ i‖ ^ 2 = 1 := by rw [hnorm i, one_pow]
        rw [WithLp.prod_norm_sq_eq_of_L2, Subsingleton.elim (ψ i).snd 0, norm_zero,
          zero_pow two_ne_zero, add_zero, Real.norm_eq_abs, sq_abs] at hsq
        nlinarith
      have hpsi_eq : ψ ⟨0, by omega⟩ = ψ ⟨1, by omega⟩ :=
        (WithLp.equiv 2 (ℝ × E)).injective
          (Prod.ext ((hfst _).trans (hfst _).symm) (Subsingleton.elim _ _))
      have habs := (abs_inner_le_mutualCoherence ψ (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
        (by simp [Fin.ext_iff])).trans hcoh
      rw [hpsi_eq, real_inner_self_eq_norm_sq, hnorm _, one_pow, abs_one] at habs
      linarith
    have hN_r : (N : ℝ) ≤ 1 := by exact_mod_cast hN1
    exact le_min hN_r (by linarith [one_div_pos.mpr hα])
  · have hcomp : ∀ i : Fin N, (ψ i).fst = 1 / √2 ∧ ‖(ψ i).snd‖ = 1 / √2 := fun i ↦ by
      have hne0 : ψ i ≠ 0 := fun h0 ↦ by simpa [h0] using hnorm i
      have heq := ProperCone.norm_snd_eq_fst_of_isFaceOf_secondOrderCone (hmem i) hne0 (hface i)
      have hnn : 0 ≤ (ψ i).fst := ProperCone.fst_nonneg_of_mem_secondOrderCone (hmem i)
      have hsq : ‖ψ i‖ ^ 2 = 1 := by rw [hnorm i, one_pow]
      rw [WithLp.prod_norm_sq_eq_of_L2, heq, Real.norm_eq_abs, sq_abs] at hsq
      have hfst_sq : (ψ i).fst ^ 2 = (1 / √2) ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]; linarith
      have hfst : (ψ i).fst = 1 / √2 := (sq_eq_sq₀ hnn (by positivity)).mp hfst_sq
      exact ⟨hfst, heq.trans hfst⟩
    let y : Fin N → E := fun i ↦ (√2 : ℝ) • (ψ i).snd
    have hy_norm : ∀ i : Fin N, ‖y i‖ = 1 := fun i ↦ by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2), (hcomp i).2]
      exact mul_one_div_cancel (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hy_ne : ∀ i : Fin N, y i ≠ 0 := fun i h0 ↦ by simpa [h0] using hy_norm i
    have hy_inner : ∀ i j : Fin N, i ≠ j → ⟪y i, y j⟫ ≤ -(1 - 2 * ε) := fun i j hij ↦ by
      have hle : ⟪ψ i, ψ j⟫ ≤ ε := (inner_le_mutualCoherence ψ hij).trans hcoh
      rw [WithLp.prod_inner_apply] at hle
      simp only [RCLike.inner_apply, conj_trivial] at hle
      change (ψ j).fst * (ψ i).fst + ⟪(ψ i).snd, (ψ j).snd⟫ ≤ ε at hle
      rw [(hcomp i).1, (hcomp j).1] at hle
      have hprod : (1 / √2 : ℝ) * (1 / √2) = 1 / 2 := by
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt zero_le_two]
      have hy_ij : ⟪y i, y j⟫ = 2 * ⟪(ψ i).snd, (ψ j).snd⟫ := by
        simp only [y, real_inner_smul_left, real_inner_smul_right]
        rw [← mul_assoc, Real.mul_self_sqrt zero_le_two]
      linarith
    have hdim_le : N ≤ Module.finrank ℝ E + 1 :=
      rankin_strict_obtuse_bound hy_ne fun i j hij ↦ (hy_inner i j hij).trans_lt (by linarith)
    exact le_min (by exact_mod_cast hdim_le) (rankin_obtuse_sum_bound hα hy_norm hy_inner)

end RankinFiniteDim

/-! ### 4. One-Sided Spherical-Cap Upper Bound and Maximal Antipodal Packing -/

section CapMeasureBound

private lemma beta_comm (α β : ℝ) :
    ProbabilityTheory.beta α β = ProbabilityTheory.beta β α := by
  simp only [ProbabilityTheory.beta, mul_comm, add_comm]

private lemma betaMeasure_one_half_Ici_le {b c : ℝ} (hb : 0 < b) (hc : c ∈ Ioo (0 : ℝ) 1) :
    ProbabilityTheory.betaMeasure (1 / 2) b (Ici c) ≤ ENNReal.ofReal ((1 - c) ^ b) := by
  have hsub_pos : 0 < 1 - c := sub_pos.mpr hc.2
  have hsl : -(1 - c) ≠ 0 := neg_ne_zero.mpr hsub_pos.ne'
  have hsing : ProbabilityTheory.betaMeasure (1 / 2) b {c} = 0 := by
    rw [ProbabilityTheory.betaMeasure, withDensity_apply _ (measurableSet_singleton c),
      Measure.restrict_singleton, Real.volume_singleton, zero_smul, lintegral_zero_measure]
  have hge1 : ProbabilityTheory.betaMeasure (1 / 2) b (Ici 1) = 0 := by
    rw [ProbabilityTheory.betaMeasure, withDensity_apply _ measurableSet_Ici]
    exact setLIntegral_eq_zero measurableSet_Ici fun _ hx ↦
      ProbabilityTheory.betaPDF_eq_zero_of_one_le hx
  have hcov : Ici c ⊆ ({c} ∪ Ioo c 1) ∪ Ici 1 := fun x hx ↦
    (eq_or_lt_of_le (mem_Ici.mp hx)).elim (fun h ↦ Or.inl (Or.inl h.symm)) fun hgt ↦
      (lt_or_ge x 1).elim (fun hlt1 ↦ Or.inl (Or.inr ⟨hgt, hlt1⟩)) Or.inr
  have hIci_le : ProbabilityTheory.betaMeasure (1 / 2) b (Ici c) ≤
      ProbabilityTheory.betaMeasure (1 / 2) b (Ioo c 1) := by
    calc ProbabilityTheory.betaMeasure (1 / 2) b (Ici c)
      _ ≤ ProbabilityTheory.betaMeasure (1 / 2) b (({c} ∪ Ioo c 1) ∪ Ici 1) := measure_mono hcov
      _ ≤ ProbabilityTheory.betaMeasure (1 / 2) b ({c} ∪ Ioo c 1) +
            ProbabilityTheory.betaMeasure (1 / 2) b (Ici 1) := measure_union_le _ _
      _ ≤ (ProbabilityTheory.betaMeasure (1 / 2) b {c} +
            ProbabilityTheory.betaMeasure (1 / 2) b (Ioo c 1)) +
            ProbabilityTheory.betaMeasure (1 / 2) b (Ici 1) := by
          gcongr; exact measure_union_le _ _
      _ = ProbabilityTheory.betaMeasure (1 / 2) b (Ioo c 1) := by rw [hsing, hge1]; simp
  let ν : Measure ℝ := (ProbabilityTheory.betaMeasure b (1 / 2)).map (fun t : ℝ ↦ 1 + -(1 - c) * t)
  have : IsProbabilityMeasure (ProbabilityTheory.betaMeasure b (1 / 2)) :=
    ProbabilityTheory.isProbabilityMeasureBeta hb (by norm_num)
  have hν_prob : ν univ = 1 := by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]
  have hmeas_aff : Measurable
      (TauCeti.Probability.affineDensity 1 (-(1 - c)) (ProbabilityTheory.betaPDF b (1 / 2))) :=
    TauCeti.Probability.measurable_affineDensity
      ((ProbabilityTheory.measurable_betaPDFReal b (1 / 2)).ennreal_ofReal) 1 (-(1 - c))
  have hν_eq : ν = volume.withDensity
      (TauCeti.Probability.affineDensity 1 (-(1 - c)) (ProbabilityTheory.betaPDF b (1 / 2))) := by
    simpa [ν, ProbabilityTheory.betaMeasure] using
      TauCeti.Probability.map_affine_withDensity_volume (a := 1) (b := -(1 - c))
        (ProbabilityTheory.betaPDF b (1 / 2)) hsl
  have hdom : ∀ x ∈ Ioo c 1,
      ProbabilityTheory.betaPDF (1 / 2) b x ≤
        ENNReal.ofReal ((1 - c) ^ b) *
          TauCeti.Probability.affineDensity 1 (-(1 - c))
            (ProbabilityTheory.betaPDF b (1 / 2)) x := by
    intro x hx
    have hx_pos : 0 < x := hc.1.trans hx.1
    set t : ℝ := (x - 1) / -(1 - c)
    have ht_eq : t = (1 - x) / (1 - c) := by dsimp only [t]; rw [div_neg, ← neg_div, neg_sub]
    have ht0 : 0 < t := by rw [ht_eq]; exact div_pos (sub_pos.mpr hx.2) hsub_pos
    have ht1 : t < 1 := by rw [ht_eq, div_lt_one hsub_pos]; linarith [hx.1]
    have htc : (1 - c) * t = 1 - x := by rw [ht_eq, mul_div_cancel₀ _ hsub_pos.ne']
    have h1mt_le_x : 1 - t ≤ x := by nlinarith [htc, mul_pos hc.1 (sub_pos.mpr hx.2)]
    rw [ProbabilityTheory.betaPDF_of_pos_lt_one hx_pos hx.2,
      TauCeti.Probability.affineDensity_apply,
      ProbabilityTheory.betaPDF_of_pos_lt_one ht0 ht1,
      abs_neg, abs_of_pos hsub_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hsub_pos.le),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hsub_pos.le b)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hrpow_x : x ^ ((1 / 2 : ℝ) - 1) ≤ (1 - t) ^ ((1 / 2 : ℝ) - 1) :=
      Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ht1) h1mt_le_x (by norm_num)
    have ht_rpow : (1 - c) ^ b * ((1 - c)⁻¹ * t ^ (b - 1)) = (1 - x) ^ (b - 1) := by
      have hpow_add : (1 - c) ^ b = (1 - c) ^ (b - 1) * (1 - c) := by
        simpa [sub_add_cancel] using Real.rpow_add_one hsub_pos.ne' (b - 1)
      calc (1 - c) ^ b * ((1 - c)⁻¹ * t ^ (b - 1))
        _ = (1 - c) ^ (b - 1) * ((1 - c) * (1 - c)⁻¹) * t ^ (b - 1) := by rw [hpow_add]; ring
        _ = (1 - c) ^ (b - 1) * t ^ (b - 1) := by rw [mul_inv_cancel₀ hsub_pos.ne', mul_one]
        _ = ((1 - c) * t) ^ (b - 1) := (Real.mul_rpow hsub_pos.le ht0.le).symm
        _ = (1 - x) ^ (b - 1) := by rw [htc]
    have hb_pos : 0 < ProbabilityTheory.beta (1 / 2) b :=
      ProbabilityTheory.beta_pos (by norm_num) hb
    calc 1 / ProbabilityTheory.beta (1 / 2) b * x ^ ((1 / 2 : ℝ) - 1) * (1 - x) ^ (b - 1)
      _ ≤ 1 / ProbabilityTheory.beta (1 / 2) b *
            (1 - t) ^ ((1 / 2 : ℝ) - 1) * (1 - x) ^ (b - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_x (by positivity))
            (Real.rpow_nonneg (sub_pos.mpr hx.2).le _)
      _ = (1 - c) ^ b * ((1 - c)⁻¹ * (1 / ProbabilityTheory.beta b (1 / 2) *
            t ^ (b - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1))) := by
          rw [beta_comm b (1 / 2), ← ht_rpow]; ring
  have hIoo_le : ProbabilityTheory.betaMeasure (1 / 2) b (Ioo c 1) ≤
      ENNReal.ofReal ((1 - c) ^ b) := by
    rw [ProbabilityTheory.betaMeasure, withDensity_apply _ measurableSet_Ioo]
    calc ∫⁻ x in Ioo c 1, ProbabilityTheory.betaPDF (1 / 2) b x
      _ ≤ ∫⁻ x in Ioo c 1, ENNReal.ofReal ((1 - c) ^ b) *
            TauCeti.Probability.affineDensity 1 (-(1 - c))
              (ProbabilityTheory.betaPDF b (1 / 2)) x :=
          setLIntegral_mono (hmeas_aff.const_mul _) hdom
      _ = ENNReal.ofReal ((1 - c) ^ b) * ν (Ioo c 1) := by
          rw [lintegral_const_mul _ hmeas_aff, hν_eq, withDensity_apply _ measurableSet_Ioo]
      _ ≤ ENNReal.ofReal ((1 - c) ^ b) * ν univ := by gcongr; exact subset_univ _
      _ = ENNReal.ofReal ((1 - c) ^ b) := by rw [hν_prob, mul_one]
  exact hIci_le.trans hIoo_le

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Sharp one-sided closed spherical-cap upper bound (`1 / 2` prefactor)**: in a
finite-dimensional real inner product space `E` of dimension `p = Module.finrank ℝ E ≥ 2`, for any
unit vector `e : E` and any `a ∈ [0, 1]`,
`(uniformSphereMeasure E (closedSphericalCap e a)).toReal ≤ (1 / 2) * (1 - a ^ 2) ^ ((p - 1) / 2)`.
-/
theorem uniformSphereMeasure_closedSphericalCap_le_half (hp : 2 ≤ Module.finrank ℝ E) {e : E}
    (he : ‖e‖ = 1) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    (TauCeti.Probability.uniformSphereMeasure E (Metric.closedSphericalCap e a)).toReal ≤
      (1 / 2) * (1 - a ^ 2) ^ (((Module.finrank ℝ E : ℝ) - 1) / 2) := by
  set p : ℕ := Module.finrank ℝ E
  set b : ℝ := ((p : ℝ) - 1) / 2
  have hb : 0 < b := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    dsimp [b]; linarith
  rcases eq_or_lt_of_le ha.1 with rfl | ha0
  · have he_ne : e ≠ 0 := norm_ne_zero_iff.mp (he ▸ one_ne_zero)
    rw [← Metric.closedHemisphere_def,
      TauCeti.Probability.uniformSphereMeasure_closedHemisphere hp he_ne]; norm_num
  · rcases eq_or_lt_of_le ha.2 with rfl | ha1
    · let eu : sphere (0 : E) 1 := ⟨e, mem_sphere_zero_iff_norm.mpr he⟩
      change (TauCeti.Probability.uniformSphereMeasure E
        (Metric.closedSphericalCap (eu : E) 1)).toReal ≤ _
      rw [Metric.closedSphericalCap_one eu,
        TauCeti.Probability.uniformSphereMeasure_singleton hp eu, ENNReal.toReal_zero,
        one_pow, sub_self, Real.zero_rpow hb.ne', mul_zero]
    · let σ := TauCeti.Probability.uniformSphereMeasure E
      let Cpos : Set (sphere (0 : E) 1) := Metric.closedSphericalCap e a
      let Cneg : Set (sphere (0 : E) 1) := Metric.closedSphericalCap (-e) a
      have hdisj : Disjoint Cpos Cneg := Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
        rw [Metric.mem_closedSphericalCap] at hx₁
        rw [Metric.mem_closedSphericalCap, inner_neg_right] at hx₂; linarith
      have heq_neg : σ Cneg = σ Cpos := by
        let f : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
        let g : sphere (0 : E) 1 → sphere (0 : E) 1 := Subtype.map f fun _ hx ↦ by simpa using hx
        have hg : Measurable g := f.continuous.measurable.subtype_map _
        have hpre : g ⁻¹' Cpos = Cneg := by
          ext x
          simp [Cpos, Cneg, Metric.mem_closedSphericalCap, g, f, Subtype.map, inner_neg_left,
            inner_neg_right]
        rw [← hpre, ← Measure.map_apply hg (Metric.isClosed_closedSphericalCap e a).measurableSet]
        exact congrArg (· Cpos) f.map_uniformSphereMeasure
      have hunion : Cpos ∪ Cneg =
          (fun u : sphere (0 : E) 1 ↦ ⟪e, (u : E)⟫ ^ 2) ⁻¹' Ici (a ^ 2) := by
        ext u
        simp only [Cpos, Cneg, mem_union, Metric.mem_closedSphericalCap, inner_neg_right,
          mem_preimage, mem_Ici, real_inner_comm (u : E) e]
        rw [sq_le_sq, abs_of_pos ha0, le_abs]
      have hmap_sq : σ.map (fun u : sphere (0 : E) 1 ↦ ⟪e, (u : E)⟫ ^ 2) =
          ProbabilityTheory.betaMeasure (1 / 2) b := by
        rw [TauCeti.Probability.map_sq_inner_uniformSphereMeasure hp e, he, one_pow]; simp [b, p]
      have h2_enn : 2 * σ Cpos ≤ ENNReal.ofReal ((1 - a ^ 2) ^ b) := by
        have hsum : 2 * σ Cpos = σ (Cpos ∪ Cneg) := by
          rw [measure_union hdisj (Metric.isClosed_closedSphericalCap (-e) a).measurableSet,
            heq_neg, two_mul]
        rw [hsum, hunion, ← Measure.map_apply (by fun_prop) measurableSet_Ici, hmap_sq]
        exact betaMeasure_one_half_Ici_le hb ⟨sq_pos_of_pos ha0, by nlinarith⟩
      have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2_enn
      have hnn : 0 ≤ (1 - a ^ 2) ^ b := Real.rpow_nonneg (by nlinarith) b
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hnn] at hreal
      linarith

/-- **One-sided closed spherical-cap upper bound**: in a finite-dimensional real inner product space
`E` of dimension `p = Module.finrank ℝ E ≥ 2`, for any unit vector `e : E` and any `a ∈ [0, 1]`,
`(uniformSphereMeasure E (closedSphericalCap e a)).toReal ≤ (1 - a ^ 2) ^ ((p - 1) / 2)`. -/
theorem uniformSphereMeasure_closedSphericalCap_le (hp : 2 ≤ Module.finrank ℝ E) {e : E}
    (he : ‖e‖ = 1) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    (TauCeti.Probability.uniformSphereMeasure E (Metric.closedSphericalCap e a)).toReal ≤
      (1 - a ^ 2) ^ (((Module.finrank ℝ E : ℝ) - 1) / 2) := by
  have hhalf := uniformSphereMeasure_closedSphericalCap_le_half hp he ha
  have hnn : 0 ≤ (1 - a ^ 2) ^ (((Module.finrank ℝ E : ℝ) - 1) / 2) :=
    Real.rpow_nonneg (by nlinarith [ha.1, ha.2]) _
  linarith

end CapMeasureBound

section AntipodalCapPacking

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Maximal antipodal spherical-cap packing lower bound (`(1 - ε) ^ (-(p - 1) / 2)` constant)**:
in any finite-dimensional real inner product space `E` of dimension `p = Module.finrank ℝ E ≥ 2`,
for every `0 ≤ ε < 1` there exist `m : ℕ` and unit vectors `u : Fin m → E` with
`mutualCoherence u ≤ √ε` and `(1 - ε) ^ (-((p - 1) / 2)) ≤ m`. -/
theorem exists_antipodal_spherical_code_card_ge_inv (hp : 2 ≤ Module.finrank ℝ E) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    ∃ (m : ℕ) (u : Fin m → E), (∀ i : Fin m, ‖u i‖ = 1) ∧ mutualCoherence u ≤ √ε ∧
      (1 - ε) ^ (-(((Module.finrank ℝ E : ℝ) - 1) / 2)) ≤ (m : ℝ) := by
  set p : ℕ := Module.finrank ℝ E
  set a : ℝ := √ε
  have ha0 : 0 ≤ a := Real.sqrt_nonneg ε
  have ha1 : a < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hε1)
  have ha_sq : a ^ 2 = ε := Real.sq_sqrt hε0
  let F := EuclideanSpace ℝ (Fin p)
  have hfinF : Module.finrank ℝ F = p := finrank_euclideanSpace_fin
  let S : Set ℕ := {k : ℕ | ∃ v : Fin k → F, IsUnitConeConfig univ v ∧ mutualCoherence v ≤ a}
  have h1S : 1 ∈ S := ⟨fun _ ↦ EuclideanSpace.single ⟨0, by omega⟩ 1,
    fun _ ↦ ⟨trivial, norm_single_one _⟩, (mutualCoherence_of_le_one le_rfl _).le.trans ha0⟩
  have hbdd : BddAbove S := bddAbove_isUnitConeConfig_mutualCoherence_le (E := F) univ ha1
  set m : ℕ := sSup S
  obtain ⟨v, hv_cfg, hv_coh⟩ := Nat.sSup_mem ⟨1, h1S⟩ hbdd
  have hv_norm : ∀ i : Fin m, ‖v i‖ = 1 := hv_cfg.norm_eq_one
  have hcov : (univ : Set (sphere (0 : F) 1)) ⊆
      ⋃ i : Fin m, (Metric.closedSphericalCap (v i) a ∪ Metric.closedSphericalCap (-v i) a) := by
    intro x _
    by_contra hnot
    simp only [mem_iUnion, mem_union, Metric.mem_closedSphericalCap, inner_neg_right,
      not_exists, not_or, not_le] at hnot
    let v' : Fin (m + 1) → F := Fin.snoc v (x : F)
    have hv'_norm : ∀ j : Fin (m + 1), ‖v' j‖ = 1 := fun j ↦ by
      refine Fin.lastCases ?_ ?_ j
      · simp [v', Fin.snoc_last]
      · intro i; simpa [v', Fin.snoc_castSucc] using hv_norm i
    have hv'_coh : mutualCoherence v' ≤ a := by
      rw [mutualCoherence_le_iff ha0]
      intro j k hjk
      induction j using Fin.lastCases with
      | last =>
          induction k using Fin.lastCases with
          | last => exact False.elim (hjk rfl)
          | cast i =>
              simp only [v', Fin.snoc_last, Fin.snoc_castSucc]
              exact (abs_lt.mpr ⟨by linarith [(hnot i).2], (hnot i).1⟩).le
      | cast i =>
          induction k using Fin.lastCases with
          | last =>
              simp only [v', Fin.snoc_last, Fin.snoc_castSucc]; rw [real_inner_comm]
              exact (abs_lt.mpr ⟨by linarith [(hnot i).2], (hnot i).1⟩).le
          | cast l =>
              have hne : i ≠ l := fun h ↦ hjk (congrArg Fin.castSucc h)
              simpa [v', Fin.snoc_castSucc] using (abs_inner_le_mutualCoherence v hne).trans hv_coh
    have hm1_le : m + 1 ≤ m := le_csSup hbdd ⟨v', fun j ↦ ⟨trivial, hv'_norm j⟩, hv'_coh⟩
    omega
  let σ := TauCeti.Probability.uniformSphereMeasure F
  have : Nontrivial F := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hprob : (σ univ).toReal = 1 := by simp [σ]
  set b : ℝ := ((p : ℝ) - 1) / 2
  have hcap_le : ∀ w : F, ‖w‖ = 1 →
      (σ (Metric.closedSphericalCap w a)).toReal ≤ (1 / 2) * (1 - ε) ^ b := fun w hw ↦ by
    have h := uniformSphereMeasure_closedSphericalCap_le_half (E := F) (hfinF.symm ▸ hp) hw
      ⟨ha0, ha1.le⟩
    rwa [hfinF, ha_sq] at h
  have h1_le : 1 ≤ (m : ℝ) * (1 - ε) ^ b := by
    have h_enn : σ univ ≤ ∑ i : Fin m,
        (σ (Metric.closedSphericalCap (v i) a) + σ (Metric.closedSphericalCap (-v i) a)) :=
      (measure_mono hcov).trans ((measure_iUnion_fintype_le σ _).trans
        (Finset.sum_le_sum fun _ _ ↦ measure_union_le _ _))
    have hfin_term : ∀ i : Fin m,
        σ (Metric.closedSphericalCap (v i) a) + σ (Metric.closedSphericalCap (-v i) a) ≠ ⊤ :=
      fun _ ↦ ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩
    have hreal := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ ↦ hfin_term i) h_enn
    rw [hprob, ENNReal.toReal_sum fun i _ ↦ hfin_term i] at hreal
    calc (1 : ℝ)
      _ ≤ ∑ i : Fin m, (σ (Metric.closedSphericalCap (v i) a) +
            σ (Metric.closedSphericalCap (-v i) a)).toReal := hreal
      _ = ∑ i : Fin m, ((σ (Metric.closedSphericalCap (v i) a)).toReal +
            (σ (Metric.closedSphericalCap (-v i) a)).toReal) :=
          Finset.sum_congr rfl fun _ _ ↦
            ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
      _ ≤ ∑ _i : Fin m, ((1 / 2) * (1 - ε) ^ b + (1 / 2) * (1 - ε) ^ b) :=
          Finset.sum_le_sum fun i _ ↦ add_le_add (hcap_le (v i) (hv_norm i))
            (hcap_le (-v i) (by rw [norm_neg, hv_norm i]))
      _ = (m : ℝ) * (1 - ε) ^ b := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsub_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have hm_ge : (1 - ε) ^ (-b) ≤ (m : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left h1_le (Real.rpow_nonneg hsub_pos.le (-b))
    rwa [mul_one, ← mul_assoc, mul_comm ((1 - ε) ^ (-b)) (m : ℝ), mul_assoc,
      ← Real.rpow_add hsub_pos, neg_add_cancel, Real.rpow_zero, mul_one] at hmul
  let e : E ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ E).repr
  refine ⟨m, e.symm ∘ v, fun i ↦ (e.symm.norm_map (v i)).trans (hv_norm i), ?_, hm_ge⟩
  change mutualCoherence (e.symm.toLinearIsometry ∘ v) ≤ a
  rwa [mutualCoherence_comp_linearIsometry]

/-- **Maximal antipodal spherical-cap packing lower bound (`(1 / 2) * (1 - ε) ^ (-(p - 1) / 2)`
form)**: in any finite-dimensional real inner product space `E` of dimension
`p = Module.finrank ℝ E ≥ 2`, for every `0 ≤ ε < 1` there exist `m : ℕ` and unit vectors
`u : Fin m → E` with `mutualCoherence u ≤ √ε` and `(1 / 2) * (1 - ε) ^ (-((p - 1) / 2)) ≤ m`. -/
theorem exists_antipodal_spherical_code_card_ge (hp : 2 ≤ Module.finrank ℝ E) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    ∃ (m : ℕ) (u : Fin m → E), (∀ i : Fin m, ‖u i‖ = 1) ∧ mutualCoherence u ≤ √ε ∧
      (1 / 2 : ℝ) * (1 - ε) ^ (-(((Module.finrank ℝ E : ℝ) - 1) / 2)) ≤ (m : ℝ) := by
  obtain ⟨m, u, hu, hcoh, hm⟩ := exists_antipodal_spherical_code_card_ge_inv hp hε0 hε1
  refine ⟨m, u, hu, hcoh, ?_⟩
  have hnn : 0 ≤ (1 - ε) ^ (-(((Module.finrank ℝ E : ℝ) - 1) / 2)) :=
    Real.rpow_nonneg (sub_pos.mpr hε1).le _
  linarith

end AntipodalCapPacking

/-! ### 5. Mercedes-Benz Equiangular Tight Frame and Dimension-`1` Sharpness -/

section MercedesWitnessAndSharpness

/-- The planar `3`-vector `120°` Mercedes-Benz configuration in `EuclideanSpace ℝ (Fin 2)`:
`(1, 0)`, `(-1 / 2, √3 / 2)`, and `(-1 / 2, -√3 / 2)`. -/
noncomputable def mercedesBenzFrame : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[1, 0]
  | 1 => !₂[-1 / 2, √3 / 2]
  | 2 => !₂[-1 / 2, -√3 / 2]

/-- Definitional coordinate formula for `InnerProductGeometry.mercedesBenzFrame`. -/
theorem mercedesBenzFrame_def (i : Fin 3) :
    mercedesBenzFrame i =
      match i with
      | 0 => !₂[1, 0]
      | 1 => !₂[-1 / 2, √3 / 2]
      | 2 => !₂[-1 / 2, -√3 / 2] :=
  rfl

private lemma inner_mercedesBenzFrame_of_ne {i j : Fin 3} (hij : i ≠ j) :
    ⟪mercedesBenzFrame i, mercedesBenzFrame j⟫ = -1 / 2 := by
  have hsq3 : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · simp [mercedesBenzFrame, PiLp.inner_apply, Fin.sum_univ_two]
  · simp [mercedesBenzFrame, PiLp.inner_apply, Fin.sum_univ_two]
  · simp [mercedesBenzFrame, PiLp.inner_apply, Fin.sum_univ_two]
  · exact False.elim (hij rfl)
  · simp only [mercedesBenzFrame, PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      RCLike.inner_apply, conj_trivial]; nlinarith [hsq3]
  · simp [mercedesBenzFrame, PiLp.inner_apply, Fin.sum_univ_two]
  · simp only [mercedesBenzFrame, PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      RCLike.inner_apply, conj_trivial]; nlinarith [hsq3]
  · exact False.elim (hij rfl)

/-- `mercedesBenzFrame` is a genuine real equiangular tight frame (`IsRealETF`) in `ℝ²` (`d = 2`,
`T = 3`, saturating Welch's bound, Gerzon's `d(d + 1) / 2 = 3` bound, and Rankin's `D + 1 = 3`
bound). -/
theorem isRealETF_mercedesBenzFrame : IsRealETF mercedesBenzFrame := by
  have hsq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnorm : ∀ i : Fin 3, ‖mercedesBenzFrame i‖ = 1 := fun i ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    fin_cases i <;>
      simp only [mercedesBenzFrame, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    · norm_num
    · ring_nf; rw [hsq3]; norm_num
    · ring_nf; rw [hsq3]; norm_num
  refine ⟨⟨hnorm, 1 / 2, by norm_num, fun i j hij ↦ ?_⟩, fun x ↦ ?_⟩
  · rw [inner_mercedesBenzFrame_of_ne hij]; norm_num
  · rw [finrank_euclideanSpace_fin]; ext k; rw [Fin.sum_univ_three]
    fin_cases k <;>
      simp only [mercedesBenzFrame, Fin.isValue, Fin.zero_eta, Fin.mk_one, PiLp.inner_apply,
        Fin.sum_univ_two, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Nat.cast_ofNat]
    · ring
    · ring_nf; rw [hsq3]; ring

/-- Exact mutual coherence `mutualCoherence mercedesBenzFrame = 1 / 2`. -/
theorem mutualCoherence_mercedesBenzFrame : mutualCoherence mercedesBenzFrame = 1 / 2 := by
  have hsq := isRealETF_mercedesBenzFrame.mutualCoherence_sq_eq
    (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) < 3)
  rw [finrank_euclideanSpace_fin] at hsq
  have h1 : mutualCoherence mercedesBenzFrame ^ 2 = (1 / 2 : ℝ) ^ 2 := by
    norm_num at hsq ⊢; exact hsq
  exact (sq_eq_sq₀ (mutualCoherence_nonneg _) (by norm_num)).mp h1

/-- Sharpness of `2 ≤ Module.finrank ℝ E` in `welch_eq_iff_isRealETF`: in dimension `1`, no
configuration of `T ≥ 2` vectors can be real equiangular (`α < 1`). -/
theorem not_isRealEquiangular_of_finrank_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = 1)
    {T : ℕ} (hT : 2 ≤ T) (u : Fin T → E) :
    ¬ IsRealEquiangular u := by
  rintro ⟨hu_norm, α, hα1, hα⟩
  set d : ℕ := Module.finrank ℝ E
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (stdOrthonormalBasis ℝ E).repr
  let i₀ : Fin d := ⟨0, by omega⟩
  have huniv : (Finset.univ : Finset (Fin d)) = {i₀} := by ext a; simp [i₀, Fin.ext_iff]; omega
  have habs : ∀ i : Fin T, |(e (u i)).ofLp i₀| = 1 := fun i ↦ by
    have hsq : ‖e (u i)‖ ^ 2 = 1 := by rw [(e.norm_map (u i)).trans (hu_norm i), one_pow]
    rw [EuclideanSpace.norm_sq_eq, huniv, Finset.sum_singleton, Real.norm_eq_abs, sq_abs] at hsq
    exact (sq_eq_one_iff.mp hsq).elim (fun hp ↦ by rw [hp, abs_one])
      fun hn ↦ by rw [hn, abs_neg, abs_one]
  have hprod : |⟪u ⟨0, by omega⟩, u ⟨1, by omega⟩⟫| = 1 := by
    rw [← e.inner_map_map, PiLp.inner_apply, huniv, Finset.sum_singleton, RCLike.inner_apply,
      conj_trivial, abs_mul, habs ⟨1, by omega⟩, habs ⟨0, by omega⟩, mul_one]
  linarith [(hα ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])).symm.trans hprod]

end MercedesWitnessAndSharpness

end InnerProductGeometry
