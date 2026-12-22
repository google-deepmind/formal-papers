module

public import PaperLib.Dynamics.Hyperbolic.InverseShadowing.Defs
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Inverse Shadowing, Continuous Method Classes, and Bi-Shadowing: Basic Theory

Basic properties, scale discretization, Baire category criteria, and concrete unit-interval
witnesses for inverse shadowing, continuous-step method classes, and bi-shadowing, all proved
under standard Lean axioms.

## Main results

- `PaperLib.Dynamics.isCompleteMethodClass_tSClass`: completeness of the continuous-step method
  class `tSClass`.
- `PaperLib.Dynamics.HasShadowingWith.mono`, `PaperLib.Dynamics.HasInverseShadowingWith.mono`:
  scale monotonicity.
- `PaperLib.Dynamics.hasShadowing_iff_forall_hasShadowingWith`,
  `PaperLib.Dynamics.hasShadowing_iff_forall_pnat`,
  `PaperLib.Dynamics.hasInverseShadowing_iff_forall_pnat`: reciprocal positive integer scale
  characterizations.
- `PaperLib.Dynamics.shadowingSet_eq_iInter`, `PaperLib.Dynamics.inverseShadowingSet_eq_iInter`,
  `PaperLib.Dynamics.biShadowingSet_eq_inter`: countable intersection decompositions in `C(X, X)`.
- `PaperLib.Dynamics.IsGenericSubset.mono`, `PaperLib.Dynamics.IsGenericSubset.inter`,
  `PaperLib.Dynamics.IsGenericSubset.iInter_of_countable`,
  `PaperLib.Dynamics.isGenericSubset_iInter_of_dense_open_ball`: closure properties of generic
  subsets and a Baire category criterion for countable intersections on complete metric spaces.
- `PaperLib.Dynamics.hasBiShadowing_tSClass_const_unitInterval`,
  `PaperLib.Dynamics.not_hasShadowing_id_unitInterval`,
  `PaperLib.Dynamics.not_hasInverseShadowing_tSClass_id_unitInterval`: concrete positive and
  negative witnesses on `unitInterval`.

## References

- R. M. Corless and S. Yu. Pilyugin, *Approximate and Real Trajectories for Generic Dynamical
  Systems*, J. Math. Anal. Appl. **189** (1995), 409–423, `doi:10.1006/jmaa.1995.1027`.
- P. E. Kloeden and J. Ombach, *Hyperbolic homeomorphisms and bishadowing*, Ann. Polon. Math.
  **65** (1997), 171–177, `doi:10.4064/ap-65-2-171-177`.
- S. Yu. Pilyugin, *Shadowing in Dynamical Systems*, Lecture Notes in Math. **1706**,
  Springer-Verlag, Berlin, 1999, `doi:10.1007/bfb0093184`.
- S. Yu. Pilyugin, *Inverse shadowing by continuous methods*, Discrete Contin. Dyn. Syst. **8**
  (2002), 29–38, `doi:10.3934/dcds.2002.8.29`.
- K. Lee, *Continuous inverse shadowing and hyperbolicity*, Bull. Austral. Math. Soc. **67**
  (2003), 15–26, `doi:10.1017/s0004972700033487`.
* Jonathan Meddaugh, Elyssa Stephens, *Shadowing and inverse shadowing in spaces retractable
  onto graphs*, arXiv:2608.28845 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Dynamics

section MethodAndScaleTheory

/-- The continuous-step method class `tSClass` is complete on any pseudometric space. -/
theorem isCompleteMethodClass_tSClass {X : Type*} [PseudoMetricSpace X] :
    IsCompleteMethodClass (tSClass (X := X)) := by
  rw [isCompleteMethodClass_iff]
  intro f δ hδ
  refine ⟨fun χ hχ ↦ (mem_tSClass_iff.mp hχ).1, ⟨fun x n ↦ f^[n] x, ?_⟩⟩
  rw [mem_tSClass_iff, isDeltaMethod_iff]
  refine ⟨fun x ↦ ⟨?_, rfl⟩, ⟨fun _ ↦ f, fun x n ↦ Function.iterate_succ_apply' f n x⟩⟩
  rw [isDeltaPseudoOrbit_iff]
  intro j
  rw [Function.iterate_succ_apply' f j x, dist_self]
  exact hδ

/-- Monotonicity of scale-`ε` shadowing with respect to the scale parameter `ε`. -/
theorem HasShadowingWith.mono {X : Type*} [PseudoMetricSpace X] {f : X → X} {ε₁ ε₂ : ℝ}
    (h : HasShadowingWith f ε₁) (hε : ε₁ ≤ ε₂) : HasShadowingWith f ε₂ := by
  rw [hasShadowingWith_iff] at h ⊢
  obtain ⟨δ, hδ, hx⟩ := h
  exact ⟨δ, hδ, fun x hpo ↦ let ⟨z, hz⟩ := hx x hpo; ⟨z, fun j ↦ (hz j).trans_le hε⟩⟩

/-- Monotonicity of scale-`ε` inverse shadowing with respect to the scale parameter `ε`. -/
theorem HasInverseShadowingWith.mono {X : Type*} [PseudoMetricSpace X]
    {T : (X → X) → ℝ → Set (X → ℕ → X)} {f : X → X} {ε₁ ε₂ : ℝ}
    (h : HasInverseShadowingWith T f ε₁) (hε : ε₁ ≤ ε₂) :
    HasInverseShadowingWith T f ε₂ := by
  rw [hasInverseShadowingWith_iff] at h ⊢
  obtain ⟨δ, hδ, hχ⟩ := h
  exact ⟨δ, hδ, fun χ hmem x ↦
    let ⟨y, hy⟩ := hχ χ hmem x; ⟨y, fun i ↦ (hy i).trans_le hε⟩⟩

/-- A map has shadowing if and only if it has shadowing at every positive scale `ε`. -/
theorem hasShadowing_iff_forall_hasShadowingWith {X : Type*} [PseudoMetricSpace X]
    {f : X → X} :
    HasShadowing f ↔ ∀ ε > 0, HasShadowingWith f ε := by
  rw [hasShadowing_iff]
  simp_rw [hasShadowingWith_iff]

/-- A map has shadowing if and only if it has shadowing at every reciprocal positive integer
scale `1 / n`. -/
theorem hasShadowing_iff_forall_pnat {X : Type*} [PseudoMetricSpace X] {f : X → X} :
    HasShadowing f ↔ ∀ n : ℕ+, HasShadowingWith f (1 / (n : ℝ)) := by
  rw [hasShadowing_iff_forall_hasShadowingWith]
  refine ⟨fun h n ↦ h (1 / (n : ℝ)) (by positivity), fun h ε hε ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  exact (h ⟨m + 1, Nat.succ_pos m⟩).mono (by simpa using hm.le)

/-- A map has `T`-inverse shadowing if and only if it has `T`-inverse shadowing at every reciprocal
positive integer scale `1 / n`. -/
theorem hasInverseShadowing_iff_forall_pnat {X : Type*} [PseudoMetricSpace X]
    {T : (X → X) → ℝ → Set (X → ℕ → X)} {f : X → X} :
    HasInverseShadowing T f ↔ ∀ n : ℕ+, HasInverseShadowingWith T f (1 / (n : ℝ)) := by
  rw [hasInverseShadowing_iff]
  refine ⟨fun h n ↦ h (1 / (n : ℝ)) (by positivity), fun h ε hε ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  exact (h ⟨m + 1, Nat.succ_pos m⟩).mono (by simpa using hm.le)

end MethodAndScaleTheory

section MappingSpaceDecompositions

/-- The shadowing locus in `C(X, X)` is the countable intersection of the scale-`1 / n`
shadowing loci. -/
theorem shadowingSet_eq_iInter (X : Type*) [MetricSpace X] :
    shadowingSet X = ⋂ n : ℕ+, shadowingWithSet X n := by
  ext f
  simp only [mem_shadowingSet_iff, Set.mem_iInter, mem_shadowingWithSet_iff,
    hasShadowing_iff_forall_pnat]

/-- The `T`-inverse shadowing locus in `C(X, X)` is the countable intersection of the scale-`1 / n`
`T`-inverse shadowing loci. -/
theorem inverseShadowingSet_eq_iInter (X : Type*) [MetricSpace X]
    (T : (X → X) → ℝ → Set (X → ℕ → X)) :
    inverseShadowingSet X T = ⋂ n : ℕ+, inverseShadowingWithSet X T n := by
  ext f
  simp only [mem_inverseShadowingSet_iff, Set.mem_iInter, mem_inverseShadowingWithSet_iff,
    hasInverseShadowing_iff_forall_pnat]

/-- The `T`-bi-shadowing locus in `C(X, X)` is the intersection of the shadowing and
`T`-inverse shadowing loci. -/
theorem biShadowingSet_eq_inter (X : Type*) [MetricSpace X]
    (T : (X → X) → ℝ → Set (X → ℕ → X)) :
    biShadowingSet X T = shadowingSet X ∩ inverseShadowingSet X T := by
  ext f
  simp only [mem_biShadowingSet_iff, hasBiShadowing_iff, Set.mem_inter_iff,
    mem_shadowingSet_iff, mem_inverseShadowingSet_iff]

end MappingSpaceDecompositions

section GenericityCriteria

/-- A superset of a generic subset is generic. -/
theorem IsGenericSubset.mono {Y : Type*} [TopologicalSpace Y] {P Q : Set Y}
    (hP : IsGenericSubset P) (hPQ : P ⊆ Q) : IsGenericSubset Q := by
  rw [isGenericSubset_def] at hP ⊢
  obtain ⟨S, hSP, hG, hd⟩ := hP
  exact ⟨S, hSP.trans hPQ, hG, hd⟩

/-- The intersection of two generic subsets of a Baire space is generic. -/
theorem IsGenericSubset.inter {Y : Type*} [TopologicalSpace Y] [BaireSpace Y] {P Q : Set Y}
    (hP : IsGenericSubset P) (hQ : IsGenericSubset Q) : IsGenericSubset (P ∩ Q) := by
  rw [isGenericSubset_iff_mem_residual] at hP hQ ⊢
  exact Filter.inter_mem hP hQ

/-- A countable intersection of generic subsets of a Baire space is generic. -/
theorem IsGenericSubset.iInter_of_countable {Y : Type*} [TopologicalSpace Y] [BaireSpace Y]
    {ι : Sort*} [Countable ι] {P : ι → Set Y} (hP : ∀ i, IsGenericSubset (P i)) :
    IsGenericSubset (⋂ i, P i) := by
  simp only [isGenericSubset_iff_mem_residual] at hP ⊢
  exact countable_iInter_mem.mpr hP

/-- Baire category criterion for countable intersections: on a complete metric space `Y`, if
every `P n` (`n : ℕ+`) contains an open ball within any positive radius of every point of `Y`,
then `⋂ n : ℕ+, P n` is generic in `Y`. -/
theorem isGenericSubset_iInter_of_dense_open_ball {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    (P : ℕ+ → Set Y)
    (h : ∀ (n : ℕ+) (f : Y) (ε : ℝ), 0 < ε →
      ∃ g : Y, ∃ β > 0, dist g f < ε ∧ Metric.ball g β ⊆ P n) :
    IsGenericSubset (⋂ n : ℕ+, P n) := by
  refine IsGenericSubset.iInter_of_countable fun n ↦ ?_
  rw [isGenericSubset_def]
  refine ⟨interior (P n), interior_subset, isOpen_interior.isGδ, Metric.dense_iff.mpr ?_⟩
  intro f ε hε
  obtain ⟨g, β, hβ, hgf, hball⟩ := h n f ε hε
  exact ⟨g, Metric.mem_ball.mpr hgf,
    interior_maximal hball Metric.isOpen_ball (Metric.mem_ball_self hβ)⟩

end GenericityCriteria

section UnitIntervalWitnesses

/-- The constant map `0` on `unitInterval` satisfies `tSClass`-bi-shadowing. -/
theorem hasBiShadowing_tSClass_const_unitInterval :
    HasBiShadowing tSClass (ContinuousMap.const unitInterval (0 : unitInterval)) := by
  let c := ContinuousMap.const unitInterval (0 : unitInterval)
  rw [hasBiShadowing_iff]
  refine ⟨?_, ?_⟩
  · rw [hasShadowing_iff]
    intro ε hε
    refine ⟨ε, hε, fun x hx ↦ ⟨x 0, fun j ↦ ?_⟩⟩
    cases j with
    | zero => simpa using hε
    | succ k =>
      have hk := (isDeltaPseudoOrbit_iff.mp hx) k
      simpa [c, Function.iterate_succ_apply'] using hk
  · rw [hasInverseShadowing_iff]
    intro ε hε
    rw [hasInverseShadowingWith_iff]
    refine ⟨ε, hε, fun χ hχ x ↦ ⟨x, fun i ↦ ?_⟩⟩
    have hmethod := (isDeltaMethod_iff.mp (mem_tSClass_iff.mp hχ).1) x
    cases i with
    | zero => simpa [hmethod.2] using hε
    | succ k =>
      have hk := (isDeltaPseudoOrbit_iff.mp hmethod.1) k
      rw [dist_comm] at hk
      simpa [c, Function.iterate_succ_apply'] using hk

/-- The identity map on `unitInterval` does not have the shadowing property. -/
theorem not_hasShadowing_id_unitInterval :
    ¬ HasShadowing (id : unitInterval → unitInterval) := by
  rw [hasShadowing_iff]
  intro h
  obtain ⟨δ, hδ, hshad⟩ := h (1 / 4) (by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  let x : ℕ → unitInterval := fun j ↦
    ⟨min 1 ((j : ℝ) / ((m : ℝ) + 1)), ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩⟩
  have hx : IsDeltaPseudoOrbit id δ x := by
    rw [isDeltaPseudoOrbit_iff]
    intro j
    rw [id_eq, Subtype.dist_eq, Real.dist_eq, abs_lt]
    have hle : (x j : ℝ) ≤ (x (j + 1) : ℝ) := by
      simp only [x]
      gcongr
      exact Nat.cast_le.mpr (Nat.le_succ j)
    have hdiff : (x (j + 1) : ℝ) - (x j : ℝ) ≤ 1 / ((m : ℝ) + 1) := by
      simp only [x]
      have hab : (j : ℝ) / ((m : ℝ) + 1) ≤ ((j + 1 : ℕ) : ℝ) / ((m : ℝ) + 1) := by
        gcongr
        exact Nat.cast_le.mpr (Nat.le_succ j)
      have hmin : min (1 : ℝ) (((j + 1 : ℕ) : ℝ) / ((m : ℝ) + 1)) -
          min (1 : ℝ) ((j : ℝ) / ((m : ℝ) + 1)) ≤
          ((j + 1 : ℕ) : ℝ) / ((m : ℝ) + 1) - (j : ℝ) / ((m : ℝ) + 1) := by
        rcases le_total (((j + 1 : ℕ) : ℝ) / ((m : ℝ) + 1)) 1 with hb | hb <;>
          rcases le_total ((j : ℝ) / ((m : ℝ) + 1)) 1 with ha | ha <;>
          simp only [min_eq_left, min_eq_right, ha, hb] <;> linarith
      have hcalc : ((j + 1 : ℕ) : ℝ) / ((m : ℝ) + 1) - (j : ℝ) / ((m : ℝ) + 1) =
          1 / ((m : ℝ) + 1) := by
        push_cast
        ring
      linarith
    exact ⟨by linarith, by linarith⟩
  obtain ⟨z, hz⟩ := hshad x hx
  have hz0 := hz 0
  have hzm := hz (m + 1)
  simp only [Function.iterate_id, id_eq, Subtype.dist_eq, Real.dist_eq, abs_lt] at hz0 hzm
  have hx0 : (x 0 : ℝ) = 0 := by simp [x]
  have hxm : (x (m + 1) : ℝ) = 1 := by
    simp only [x]
    have h1 : ((m + 1 : ℕ) : ℝ) / ((m : ℝ) + 1) = 1 := by
      push_cast
      field_simp
    rw [h1, min_self]
  linarith

/-- The identity map on `unitInterval` does not have `tSClass`-inverse shadowing. -/
theorem not_hasInverseShadowing_tSClass_id_unitInterval :
    ¬ HasInverseShadowing tSClass (id : unitInterval → unitInterval) := by
  rw [hasInverseShadowing_iff]
  intro h
  obtain ⟨δ, hδ, hinv⟩ := (hasInverseShadowingWith_iff).mp (h (1 / 4) (by norm_num))
  let η : ℝ := min (δ / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (half_pos hδ) (by norm_num)
  have hη_lt : η < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  let ψ₀ : C(unitInterval, unitInterval) :=
    { toFun := fun u ↦ ⟨min 1 ((u : ℝ) + η), ⟨le_min zero_le_one (by linarith [u.property.1]),
        min_le_left _ _⟩⟩
      continuous_toFun := Continuous.subtype_mk
        (continuous_const.min (continuous_subtypeVal.add continuous_const)) _ }
  let χ : unitInterval → ℕ → unitInterval := fun y n ↦ ψ₀^[n] y
  have hχ_mem : χ ∈ tSClass id δ := by
    rw [mem_tSClass_iff, isDeltaMethod_iff]
    refine ⟨fun y ↦ ⟨?_, rfl⟩, ⟨fun _ ↦ ψ₀, fun y n ↦ Function.iterate_succ_apply' ψ₀ n y⟩⟩
    rw [isDeltaPseudoOrbit_iff]
    intro n
    dsimp only [χ]
    rw [id_eq, Function.iterate_succ_apply', Subtype.dist_eq, Real.dist_eq, abs_lt]
    have hle : (ψ₀^[n] y : ℝ) ≤ (ψ₀ (ψ₀^[n] y) : ℝ) :=
      le_min (ψ₀^[n] y).property.2 (by linarith)
    have hle' : (ψ₀ (ψ₀^[n] y) : ℝ) ≤ (ψ₀^[n] y : ℝ) + η := min_le_right _ _
    exact ⟨by linarith, by linarith⟩
  have hχ_val : ∀ (y : unitInterval) (n : ℕ),
      (χ y n : ℝ) = min 1 ((y : ℝ) + (n : ℝ) * η) := by
    intro y n
    induction n with
    | zero => simp [χ, min_eq_right y.property.2]
    | succ n ih =>
      rw [show χ y (n + 1) = ψ₀ (χ y n) from Function.iterate_succ_apply' ψ₀ n y]
      change min 1 ((χ y n : ℝ) + η) = min 1 ((y : ℝ) + ((n + 1 : ℕ) : ℝ) * η)
      rw [ih]
      have hadd : (y : ℝ) + ((n + 1 : ℕ) : ℝ) * η = ((y : ℝ) + (n : ℝ) * η) + η := by
        push_cast
        ring
      rw [hadd]
      rcases le_total ((y : ℝ) + (n : ℝ) * η) 1 with ha | ha <;>
        rcases le_total (((y : ℝ) + (n : ℝ) * η) + η) 1 with ha' | ha'
      · simp [min_eq_right ha, min_eq_right ha']
      · simp [min_eq_right ha, min_eq_left ha']
      · linarith
      · simp [min_eq_left ha, min_eq_left ha', show (1 : ℝ) ≤ 1 + η by linarith]
  obtain ⟨y, hy⟩ := hinv χ hχ_mem (0 : unitInterval)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hη_pos
  have hkm : 1 ≤ ((m + 1 : ℕ) : ℝ) * η := by
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h1 := (div_lt_iff₀ hpos).mp hm
    rw [mul_comm] at h1
    push_cast
    exact h1.le
  have hyk := hy (m + 1)
  simp only [Function.iterate_id, id_eq, Subtype.dist_eq, Real.dist_eq, abs_lt] at hyk
  rw [hχ_val] at hyk
  have hmin1 : min (1 : ℝ) ((y : ℝ) + ((m + 1 : ℕ) : ℝ) * η) = 1 :=
    min_eq_left (by linarith [y.property.1])
  rw [hmin1] at hyk
  norm_num at hyk

end UnitIntervalWitnesses

end PaperLib.Dynamics

end
