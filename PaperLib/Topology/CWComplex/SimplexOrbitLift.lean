module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import PaperLib.RepresentationTheory.BurnsideRing.OrbitType
public import PaperLib.Topology.CWComplex.SliceCoveringHomotopy

import Mathlib.Topology.UnitInterval
import PaperLib.Geometry.Manifold.CompactLieSlice.OrbitTypeFiniteness
import PaperLib.Geometry.Manifold.CompactLieSlice.SliceTheorem
import PaperLib.Topology.CWComplex.EquivariantCoveringHomotopy

/-!
# Monotone-Orbit-Type Simplex Lifting for Compact Lie Group Actions

This module proves the monotone-orbit-type simplex lifting theorem for smooth actions of compact
finite-dimensional real Lie groups on compact boundaryless smooth manifolds: any continuous map
from the standard `k`-simplex `Convexity.StdSimplex ℝ (Fin (k + 1))` into the orbit space `M / G`
whose orbit type depends only on the maximum positive barycentric coordinate index and is antitone
(with respect to subconjugacy) in that index admits a continuous section `s : Δ^k → M` whose
stabilizers form a descending chain of closed subgroups `H 0 ≥ H 1 ≥ ... ≥ H k` determined
identically by the maximum support index, unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Topology.maxSupportIndex`: the largest index `i : Fin (k + 1)` where a point of the
  standard `k`-simplex `Convexity.StdSimplex ℝ (Fin (k + 1))` has strictly positive coordinate.

## Main results

* `PaperLib.Topology.exists_monotone_simplex_lift`: monotone-orbit-type simplex lifting theorem for
  smooth compact Lie group actions on compact boundaryless smooth manifolds.

## References

* S. Illman, *The equivariant triangulation theorem for actions of compact Lie groups*,
  Mathematische Annalen **262** (1983), 487–501.
* S. Schwede, *Global Homotopy Theory*, New Mathematical Monographs **34**, Cambridge University
  Press, 2018.
* T. tom Dieck, *Transformation Groups*, De Gruyter Studies in Mathematics **8**, Walter de
  Gruyter, 1987.
* Aleksandar Miladinović, *$G\operatorname{-CGWH}$ spaces and their (homotopy) colimits*,
  arXiv:2508.19037 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Convexity Filter Function Module Set Topology
open scoped ContDiff InnerProductSpace Manifold Pointwise

namespace PaperLib.Topology

universe u v w

/-! ### 1. Maximum support index and standard simplex primitives -/

/-- The largest coordinate index `i : Fin (k + 1)` at which a point `t` of the standard `k`-simplex
has strictly positive barycentric coordinate `0 < t.weights i`. -/
def maxSupportIndex {k : ℕ} (t : StdSimplex ℝ (Fin (k + 1))) : Fin (k + 1) :=
  t.weights.support.max' t.support_weights_nonempty

/-- The barycentric coordinate at `maxSupportIndex t` is strictly positive. -/
theorem pos_apply_maxSupportIndex {k : ℕ} (t : StdSimplex ℝ (Fin (k + 1))) :
    0 < t.weights (maxSupportIndex t) :=
  lt_of_le_of_ne (t.weights_nonneg _) (Finsupp.mem_support_iff.mp
    (Finset.max'_mem t.weights.support t.support_weights_nonempty)).symm

/-- Every index with strictly positive barycentric coordinate is bounded above by
`maxSupportIndex t`. -/
theorem le_maxSupportIndex_of_pos {k : ℕ} {t : StdSimplex ℝ (Fin (k + 1))} {i : Fin (k + 1)}
    (hi : 0 < t.weights i) : i ≤ maxSupportIndex t :=
  Finset.le_max' t.weights.support i (Finsupp.mem_support_iff.mpr hi.ne')

/-- Every coordinate strictly beyond `maxSupportIndex t` vanishes. -/
theorem apply_eq_zero_of_maxSupportIndex_lt {k : ℕ} {t : StdSimplex ℝ (Fin (k + 1))}
    {i : Fin (k + 1)} (hi : maxSupportIndex t < i) : t.weights i = 0 :=
  le_antisymm (le_of_not_gt fun hpos ↦ not_le_of_gt hi (le_maxSupportIndex_of_pos hpos))
    (t.weights_nonneg i)

/-- Characterization of `maxSupportIndex t = j`. -/
theorem maxSupportIndex_eq_iff {k : ℕ} {t : StdSimplex ℝ (Fin (k + 1))} {j : Fin (k + 1)} :
    maxSupportIndex t = j ↔ 0 < t.weights j ∧ ∀ i, j < i → t.weights i = 0 := by
  refine ⟨fun h ↦ h ▸ ⟨pos_apply_maxSupportIndex t,
    fun _ hi ↦ apply_eq_zero_of_maxSupportIndex_lt hi⟩, fun ⟨hj_pos, hj_zero⟩ ↦ ?_⟩
  refine le_antisymm ?_ (le_maxSupportIndex_of_pos hj_pos)
  by_contra hnot
  linarith [hj_zero (maxSupportIndex t) (lt_of_not_ge hnot), pos_apply_maxSupportIndex t]

private def mkSimplex {k : ℕ} (f : Fin (k + 1) → ℝ) (h0 : ∀ i, 0 ≤ f i)
    (hs : ∑ i, f i = 1) : StdSimplex ℝ (Fin (k + 1)) :=
  { weights := Finsupp.equivFunOnFinite.symm f
    nonneg := fun i ↦ by rw [Finsupp.equivFunOnFinite_symm_apply_apply]; exact h0 i
    total := by rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; simp [hs] }

private lemma mkSimplex_weights {k : ℕ} (f : Fin (k + 1) → ℝ) (h0 : ∀ i, 0 ≤ f i)
    (hs : ∑ i, f i = 1) (i : Fin (k + 1)) : (mkSimplex f h0 hs).weights i = f i :=
  Finsupp.equivFunOnFinite_symm_apply_apply f i

private lemma stdSimplex_ext_weights {k : ℕ} {t₁ t₂ : StdSimplex ℝ (Fin (k + 1))}
    (h : ∀ i : Fin (k + 1), t₁.weights i = t₂.weights i) : t₁ = t₂ := StdSimplex.ext (Finsupp.ext h)

private lemma stdSimplex_secondCountable (k : ℕ) :
    SecondCountableTopology (StdSimplex ℝ (Fin (k + 1))) :=
  (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (k + 1))).secondCountableTopology

private lemma stdSimplex_metrizable (k : ℕ) :
    TopologicalSpace.MetrizableSpace (StdSimplex ℝ (Fin (k + 1))) := by
  have _ := (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (k + 1))).t2Space
  have _ := stdSimplex_secondCountable k
  exact TopologicalSpace.metrizableSpace_of_t3_secondCountable _

private lemma continuous_to_stdSimplex_iff {α : Type*} [TopologicalSpace α] {k : ℕ}
    {g : α → StdSimplex ℝ (Fin (k + 1))} :
    Continuous g ↔ ∀ i : Fin (k + 1), Continuous fun x ↦ (g x).weights i := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (k + 1))).continuous_iff, continuous_pi_iff]
  rfl

private lemma maxSupportIndex_single {k : ℕ} (i : Fin (k + 1)) :
    maxSupportIndex (StdSimplex.single (R := ℝ) i) = i := maxSupportIndex_eq_iff.mpr
  ⟨by simp [StdSimplex.weights_single], fun _ hj ↦ by simp [StdSimplex.weights_single, hj.ne]⟩

private def simplexInterp {k : ℕ} (t₁ t₂ : StdSimplex ℝ (Fin (k + 1))) (u : unitInterval) :
    StdSimplex ℝ (Fin (k + 1)) :=
  mkSimplex (fun i ↦ (1 - (u : ℝ)) * t₁.weights i + (u : ℝ) * t₂.weights i)
    (fun i ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr u.property.2) (t₁.weights_nonneg i))
      (mul_nonneg u.property.1 (t₂.weights_nonneg i)))
    (by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        t₁.total_of_fintype, t₂.total_of_fintype]; ring)

private lemma simplexInterp_weights {k : ℕ} (t₁ t₂ : StdSimplex ℝ (Fin (k + 1))) (u : unitInterval)
    (i : Fin (k + 1)) :
    (simplexInterp t₁ t₂ u).weights i = (1 - (u : ℝ)) * t₁.weights i + (u : ℝ) * t₂.weights i :=
  mkSimplex_weights _ _ _ i

private lemma continuous_simplexInterp {k : ℕ} :
    Continuous fun p : (StdSimplex ℝ (Fin (k + 1)) × StdSimplex ℝ (Fin (k + 1))) × unitInterval ↦
      simplexInterp p.1.1 p.1.2 p.2 := by
  rw [continuous_to_stdSimplex_iff]; intro i; simp_rw [simplexInterp_weights]
  let cw := StdSimplex.continuous_weights_apply (R := ℝ) (M := Fin (k + 1)) i
  exact ((continuous_const.sub (continuous_subtypeVal.comp continuous_snd)).mul
    (cw.comp (continuous_fst.comp continuous_fst))).add
    ((continuous_subtypeVal.comp continuous_snd).mul
      (cw.comp (continuous_snd.comp continuous_fst)))

private lemma simplexInterp_zero {k : ℕ} (t₁ t₂ : StdSimplex ℝ (Fin (k + 1))) :
    simplexInterp t₁ t₂ 0 = t₁ := stdSimplex_ext_weights fun i ↦ by simp [simplexInterp_weights]

private lemma simplexInterp_one {k : ℕ} (t₁ t₂ : StdSimplex ℝ (Fin (k + 1))) :
    simplexInterp t₁ t₂ 1 = t₂ := stdSimplex_ext_weights fun i ↦ by simp [simplexInterp_weights]

private lemma maxSupportIndex_simplexInterp_single {k : ℕ} {i j : Fin (k + 1)} (hij : i < j)
    {u : unitInterval} (hu : 0 < (u : ℝ)) :
    maxSupportIndex (simplexInterp (StdSimplex.single i) (StdSimplex.single j) u) = j :=
  maxSupportIndex_eq_iff.mpr
    ⟨by rw [simplexInterp_weights]; simp [StdSimplex.weights_single, hij.ne, hu],
      fun _ hl ↦ by
        rw [simplexInterp_weights]; simp [StdSimplex.weights_single, (hij.trans hl).ne, hl.ne]⟩

private lemma isPreconnected_stratum {m : ℕ} (j : Fin (m + 1)) :
    IsPreconnected {b : StdSimplex ℝ (Fin (m + 1)) | maxSupportIndex b = j} := by
  have hpc : IsPathConnected {b : StdSimplex ℝ (Fin (m + 1)) | maxSupportIndex b = j} := by
    refine ⟨StdSimplex.single j, maxSupportIndex_single j, fun b hb ↦ ?_⟩
    refine ⟨⟨⟨fun u ↦ simplexInterp (StdSimplex.single j) b u, continuous_simplexInterp.comp
      (continuous_const.prodMk continuous_id : Continuous fun u : unitInterval ↦
        ((StdSimplex.single (R := ℝ) j, b), u))⟩, simplexInterp_zero _ _, simplexInterp_one _ _⟩,
      fun u ↦ ?_⟩
    change maxSupportIndex (simplexInterp (StdSimplex.single j) b u) = j
    rw [maxSupportIndex_eq_iff]; refine ⟨?_, fun l hl ↦ by
      have hbl : b.weights l = 0 := apply_eq_zero_of_maxSupportIndex_lt (hb.symm ▸ hl)
      rw [simplexInterp_weights]; simp [StdSimplex.weights_single, hl.ne, hbl]⟩
    rw [simplexInterp_weights]; have hbj : 0 < b.weights j := hb ▸ pos_apply_maxSupportIndex b
    have ⟨hu0, hu1⟩ := u.property
    simp only [StdSimplex.weights_single, Finsupp.single_eq_same, mul_one]
    rcases eq_or_lt_of_le hu0 with h0 | _
    · rw [← h0]; linarith
    · nlinarith
  exact hpc.isConnected.isPreconnected

/-! ### 2. Join contraction and cone reduction -/

private def joinContraction {k : ℕ} (p : Fin (k + 1))
    (t : StdSimplex ℝ (Fin (k + 1))) (τ : unitInterval) : StdSimplex ℝ (Fin (k + 1)) :=
  mkSimplex (fun i ↦
    if i = 0 then t.weights 0 +
      (τ : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ 0 < j ∧ j ≤ p), t.weights j
    else if i ≤ p then (1 - (τ : ℝ)) * t.weights i else t.weights i)
    (fun i ↦ by
      split_ifs
      · exact add_nonneg (t.weights_nonneg 0)
          (mul_nonneg τ.property.1 (Finset.sum_nonneg fun j _ ↦ t.weights_nonneg j))
      · exact mul_nonneg (sub_nonneg.mpr τ.property.2) (t.weights_nonneg i)
      · exact t.weights_nonneg i)
    (by
      let S := Finset.univ.filter (fun j : Fin (k + 1) ↦ 0 < j ∧ j ≤ p)
      have h0S : (0 : Fin (k + 1)) ∉ S := by simp [S]
      have h1 : ∀ i : Fin (k + 1),
          (if i = 0 then t.weights 0 + (τ : ℝ) * ∑ j ∈ S, t.weights j
            else if i ≤ p then (1 - (τ : ℝ)) * t.weights i else t.weights i) =
          t.weights i + (if i = 0 then (τ : ℝ) * ∑ j ∈ S, t.weights j else 0) -
            (if i ∈ S then (τ : ℝ) * t.weights i else 0) := fun i ↦ by
        by_cases h0 : i = 0
        · subst h0; simp [h0S]
        · by_cases hp : i ≤ p
          · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, Fin.pos_of_ne_zero h0, hp⟩
            simp only [h0, ↓reduceIte, hp, hiS]; ring
          · have hiS : i ∉ S := fun h ↦ hp (Finset.mem_filter.mp h).2.2
            simp only [h0, ↓reduceIte, hp, hiS, add_zero, sub_zero]
      change ∑ i : Fin (k + 1), (if i = 0 then t.weights 0 + (τ : ℝ) * ∑ j ∈ S, t.weights j
        else if i ≤ p then (1 - (τ : ℝ)) * t.weights i else t.weights i) = 1
      simp_rw [h1]
      have hfilt : Finset.univ.filter (fun x : Fin (k + 1) ↦ x ∈ S) = S := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ 0,
        ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ 0) h), ← Finset.sum_filter, hfilt,
        ← Finset.mul_sum, t.total_of_fintype]; ring)

private lemma joinContraction_weights {k : ℕ} (p : Fin (k + 1))
    (t : StdSimplex ℝ (Fin (k + 1))) (τ : unitInterval) (i : Fin (k + 1)) :
    (joinContraction p t τ).weights i =
      if i = 0 then t.weights 0 +
        (τ : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ 0 < j ∧ j ≤ p), t.weights j
      else if i ≤ p then (1 - (τ : ℝ)) * t.weights i else t.weights i := mkSimplex_weights _ _ _ i

private lemma continuous_joinContraction {k : ℕ} (p : Fin (k + 1)) :
    Continuous fun q : StdSimplex ℝ (Fin (k + 1)) × unitInterval ↦ joinContraction p q.1 q.2 :=
  continuous_to_stdSimplex_iff.mpr fun i ↦ by
    simp_rw [joinContraction_weights]
    have hτ : Continuous fun q : StdSimplex ℝ (Fin (k + 1)) × unitInterval ↦ (q.2 : ℝ) :=
      continuous_subtypeVal.comp continuous_snd
    have hc : ∀ j : Fin (k + 1), Continuous fun q :
        StdSimplex ℝ (Fin (k + 1)) × unitInterval ↦ q.1.weights j := fun j ↦
      (StdSimplex.continuous_weights_apply (R := ℝ) (M := Fin (k + 1)) j).comp continuous_fst
    split_ifs
    · refine (hc 0).add (hτ.mul ?_)
      classical
      induction (Finset.univ.filter fun j : Fin (k + 1) ↦ 0 < j ∧ j ≤ p) using Finset.induction_on
        with
      | empty => simpa using continuous_const
      | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hc a).add ih
    · exact (continuous_const.sub hτ).mul (hc i)
    · exact hc i

private lemma joinContraction_zero {k : ℕ} (p : Fin (k + 1)) (t : StdSimplex ℝ (Fin (k + 1))) :
    joinContraction p t 0 = t :=
  stdSimplex_ext_weights fun i ↦ by rw [joinContraction_weights]; split_ifs with h0 <;> simp [h0]

private lemma joinContraction_one_eq_zero {k : ℕ} (p : Fin (k + 1))
    (t : StdSimplex ℝ (Fin (k + 1))) {i : Fin (k + 1)} (hi0 : 0 < i) (hip : i ≤ p) :
    (joinContraction p t 1).weights i = 0 := by
  rw [joinContraction_weights]; simp only [hi0.ne', ↓reduceIte, hip]
  change (1 - (1 : ℝ)) * t.weights i = 0; ring

private lemma maxSupportIndex_joinContraction_of_gt {k : ℕ} (p : Fin (k + 1))
    (t : StdSimplex ℝ (Fin (k + 1))) (τ : unitInterval) (hgt : p < maxSupportIndex t) :
    maxSupportIndex (joinContraction p t τ) = maxSupportIndex t := by
  have hval : ∀ j : Fin (k + 1), p < j → (joinContraction p t τ).weights j = t.weights j :=
    fun j hj ↦ by
      rw [joinContraction_weights]
      simp only [(lt_of_le_of_lt (Fin.zero_le p) hj).ne', ↓reduceIte, not_le_of_gt hj]
  exact maxSupportIndex_eq_iff.mpr ⟨hval _ hgt ▸ pos_apply_maxSupportIndex t,
    fun i hi ↦ hval i (hgt.trans hi) ▸ apply_eq_zero_of_maxSupportIndex_lt hi⟩

private lemma maxSupportIndex_joinContraction_le {k : ℕ} (p : Fin (k + 1))
    (t : StdSimplex ℝ (Fin (k + 1))) (τ : unitInterval) (hle : maxSupportIndex t ≤ p) :
    maxSupportIndex (joinContraction p t τ) ≤ p := by
  by_contra hnot
  have hgt : p < maxSupportIndex (joinContraction p t τ) := lt_of_not_ge hnot
  have hpos := pos_apply_maxSupportIndex (joinContraction p t τ)
  rw [joinContraction_weights] at hpos
  simp only [(lt_of_le_of_lt (Fin.zero_le p) hgt).ne', ↓reduceIte, not_le_of_gt hgt] at hpos
  linarith [apply_eq_zero_of_maxSupportIndex_lt (lt_of_le_of_lt hle hgt)]

private def ConeSet {k : ℕ} (p : Fin (k + 1)) : Set (StdSimplex ℝ (Fin (k + 1))) :=
  {t | ∀ i : Fin (k + 1), 0 < i → i ≤ p → t.weights i = 0}

private lemma exists_cone_lift_to_full_lift
    {G : Type u} [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G]
    {d n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {M : Type v} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [MulAction G M] [ContMDiffSMul (𝓡 d) (𝓡 n) ∞ G M]
    {k : ℕ} (p : Fin (k + 1))
    (f : StdSimplex ℝ (Fin (k + 1)) → MulAction.orbitRel.Quotient G M) (hf_cont : Continuous f)
    (hf_const : ∀ t₁ t₂ : StdSimplex ℝ (Fin (k + 1)),
      maxSupportIndex t₁ = maxSupportIndex t₂ → HasSameOrbitType G (f t₁) (f t₂))
    (hf_le : ∀ t : StdSimplex ℝ (Fin (k + 1)),
      maxSupportIndex t ≤ p → HasSameOrbitType G (f t) (f (StdSimplex.single 0)))
    (s_cone : ConeSet p → M) (hs_cone_cont : Continuous s_cone)
    (H : Fin (k + 1) → Subgroup G) (hH_le : ∀ i : Fin (k + 1), i ≤ p → H i = H 0)
    (hs_cone_lift : ∀ t : ConeSet p, Quotient.mk (MulAction.orbitRel G M) (s_cone t) = f t.val)
    (hs_cone_stab : ∀ t : ConeSet p,
      MulAction.stabilizer G (s_cone t) = H (maxSupportIndex t.val)) :
    ∃ s : StdSimplex ℝ (Fin (k + 1)) → M, Continuous s ∧
      (∀ t, Quotient.mk (MulAction.orbitRel G M) (s t) = f t) ∧
      (∀ t, MulAction.stabilizer G (s t) = H (maxSupportIndex t)) := by
  have _ := stdSimplex_secondCountable k; have _ := stdSimplex_metrizable k
  let projCone : StdSimplex ℝ (Fin (k + 1)) → ConeSet p :=
    fun t ↦ ⟨joinContraction p t 1, fun _ hi0 hip ↦ joinContraction_one_eq_zero p t hi0 hip⟩
  let F : StdSimplex ℝ (Fin (k + 1)) × unitInterval → MulAction.orbitRel.Quotient G M :=
    fun q ↦ f (joinContraction p q.1 (unitInterval.symm q.2))
  obtain ⟨stilde, hstilde_cont, _, hstilde_lift, hstilde_stab⟩ :=
    exists_section_covering_homotopy (d := d) (n := n) (s_cone ∘ projCone)
      (hs_cone_cont.comp (Continuous.subtype_mk
        ((continuous_joinContraction p).comp (continuous_id.prodMk continuous_const)) _))
      F (hf_cont.comp ((continuous_joinContraction p).comp
        (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))))
      (fun t ↦ by
        change f (joinContraction p t (unitInterval.symm 0)) =
          Quotient.mk (MulAction.orbitRel G M) (s_cone (projCone t))
        rw [unitInterval.symm_zero, hs_cone_lift])
      (fun t u ↦ by
        change HasSameOrbitType G (f (joinContraction p t (unitInterval.symm u)))
          (f (joinContraction p t (unitInterval.symm 0)))
        by_cases hle : maxSupportIndex t ≤ p
        · exact hasSameOrbitType_trans (hf_le _ (maxSupportIndex_joinContraction_le p t _ hle))
            (hasSameOrbitType_symm (hf_le _ (maxSupportIndex_joinContraction_le p t _ hle)))
        · exact hf_const _ _ ((maxSupportIndex_joinContraction_of_gt p t _ (lt_of_not_ge hle)).trans
            (maxSupportIndex_joinContraction_of_gt p t _ (lt_of_not_ge hle)).symm))
  refine ⟨fun t ↦ stilde (t, 1), hstilde_cont.comp (continuous_id.prodMk continuous_const),
    fun t ↦ by
      rw [hstilde_lift t 1]; change f (joinContraction p t (unitInterval.symm 1)) = f t
      rw [unitInterval.symm_one, joinContraction_zero],
    fun t ↦ by
      rw [hstilde_stab t 1]; change MulAction.stabilizer G (s_cone (projCone t)) = _
      rw [hs_cone_stab]; by_cases hle : maxSupportIndex t ≤ p
      · rw [hH_le _ (maxSupportIndex_joinContraction_le p t 1 hle), hH_le _ hle]
      · rw [maxSupportIndex_joinContraction_of_gt p t 1 (lt_of_not_ge hle)]⟩

/-! ### 3. Half-open interval section covering homotopy -/

private lemma exists_halfOpen_interval_section_lift
    {G : Type u} [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G]
    {d n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {M : Type v} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [MulAction G M] [ContMDiffSMul (𝓡 d) (𝓡 n) ∞ G M]
    {Z : Type w} [TopologicalSpace Z] [SecondCountableTopology Z]
    [TopologicalSpace.MetrizableSpace Z] {δ : ℝ} (hδ : 0 < δ)
    (s_top : Z → M) (hs_top_cont : Continuous s_top)
    (F : Z × Set.Ioc (0 : ℝ) δ → MulAction.orbitRel.Quotient G M) (hF_cont : Continuous F)
    (hF_top : ∀ z : Z, F (z, ⟨δ, hδ, le_rfl⟩) = Quotient.mk (MulAction.orbitRel G M) (s_top z))
    (hF_orbit : ∀ (z : Z) (u : Set.Ioc (0 : ℝ) δ),
      HasSameOrbitType G (F (z, u)) (F (z, ⟨δ, hδ, le_rfl⟩))) :
    ∃ stilde : Z × Set.Ioc (0 : ℝ) δ → M, Continuous stilde ∧
      (∀ z : Z, stilde (z, ⟨δ, hδ, le_rfl⟩) = s_top z) ∧
      (∀ (z : Z) (u : Set.Ioc (0 : ℝ) δ),
        Quotient.mk (MulAction.orbitRel G M) (stilde (z, u)) = F (z, u)) ∧
      (∀ (z : Z) (u : Set.Ioc (0 : ℝ) δ),
        MulAction.stabilizer G (stilde (z, u)) = MulAction.stabilizer G (s_top z)) := by
  classical
  let a : ℕ → ℝ := fun m ↦ δ / (m + 1 : ℝ)
  have ha_pos : ∀ m, 0 < a m := fun m ↦ div_pos hδ (by positivity)
  have ha_le : ∀ m, a m ≤ δ := fun m ↦ div_le_self hδ.le (by exact_mod_cast Nat.succ_pos m)
  have ha_anti : ∀ m, a (m + 1) < a m := fun m ↦
    div_lt_div_of_pos_left hδ (by positivity) (by push_cast; linarith)
  have ha_zero : a 0 = δ := by simp [a]
  let aIoc (m : ℕ) : Set.Ioc (0 : ℝ) δ := ⟨a m, ha_pos m, ha_le m⟩
  let param (m : ℕ) (τ : unitInterval) : Set.Ioc (0 : ℝ) δ :=
    ⟨(1 - (τ : ℝ)) * a m + (τ : ℝ) * a (m + 1), by
      have ⟨_, _⟩ := τ.property; have := ha_anti m; have := ha_pos (m + 1); have := ha_le m
      exact ⟨by nlinarith, by nlinarith⟩⟩
  let StepObj (m : ℕ) := { s : Z → M // Continuous s ∧
    (∀ z, Quotient.mk (MulAction.orbitRel G M) (s z) = F (z, aIoc m)) ∧
    (∀ z, MulAction.stabilizer G (s z) = MulAction.stabilizer G (s_top z)) }
  let stepLift (m : ℕ) (s : StepObj m) := by
    have hpc : Continuous (param m) := Continuous.subtype_mk
      (((continuous_const.sub continuous_subtypeVal).mul continuous_const).add
        (continuous_subtypeVal.mul continuous_const)) _
    have hex := exists_section_covering_homotopy (d := d) (n := n) s.val s.property.1
      (fun p : Z × unitInterval ↦ F (p.1, param m p.2))
      (hF_cont.comp (continuous_fst.prodMk (hpc.comp continuous_snd)))
      (fun z ↦ by rw [show param m 0 = aIoc m by ext; simp [param, aIoc], s.property.2.1])
      (fun z τ ↦ hasSameOrbitType_trans (hF_orbit z (param m τ))
        (hasSameOrbitType_symm (hF_orbit z (param m 0))))
    exact (⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2.1, hex.choose_spec.2.2.1,
      fun z τ ↦ (hex.choose_spec.2.2.2 z τ).trans (s.property.2.2 z)⟩ :
      { g : Z × unitInterval → M // Continuous g ∧ (∀ z, g (z, 0) = s.val z) ∧
        (∀ z τ, Quotient.mk (MulAction.orbitRel G M) (g (z, τ)) = F (z, param m τ)) ∧
        (∀ z τ, MulAction.stabilizer G (g (z, τ)) = MulAction.stabilizer G (s_top z)) })
  let sec0 : StepObj 0 := ⟨s_top, hs_top_cont, fun z ↦ by
    rw [show aIoc 0 = ⟨δ, hδ, le_rfl⟩ by ext; exact ha_zero, hF_top], fun _ ↦ rfl⟩
  let sec : ∀ m, StepObj m := Nat.rec sec0 fun m s ↦ let g := stepLift m s
    ⟨fun z ↦ g.val (z, 1), g.property.1.comp (continuous_id.prodMk continuous_const),
      fun z ↦ by
        rw [g.property.2.2.1 z 1, show param m 1 = aIoc (m + 1) by ext; simp [param, aIoc]],
      fun z ↦ g.property.2.2.2 z 1⟩
  let seg (m : ℕ) := stepLift m (sec m)
  have hex_lt : ∀ x : ℝ, 0 < x → ∃ m : ℕ, a (m + 1) < x := fun x hx ↦ by
    obtain ⟨m, hm⟩ := exists_nat_gt (δ / x)
    have hmul : δ < ((m + 1 : ℕ) + 1 : ℝ) * x := (div_lt_iff₀ hx).mp (by push_cast; linarith)
    exact ⟨m, (div_lt_iff₀ (by positivity : (0 : ℝ) < ((m + 1 : ℕ) + 1 : ℝ))).mpr (by linarith)⟩
  have hex_le : ∀ u : Set.Ioc (0 : ℝ) δ, ∃ m, a (m + 1) ≤ u.val := fun u ↦
    let ⟨m, hm⟩ := hex_lt u.val u.property.1; ⟨m, hm.le⟩
  let segTau (m : ℕ) (x : ℝ) : unitInterval :=
    ⟨max 0 (min 1 ((a m - x) / (a m - a (m + 1)))),
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  have hsegTau_cont : ∀ m, Continuous (segTau m) := fun m ↦ Continuous.subtype_mk
    (continuous_const.max (continuous_const.min ((continuous_const.sub continuous_id).div_const _)))
    _
  have hparam_segTau : ∀ m (u : Set.Ioc (0 : ℝ) δ),
      a (m + 1) ≤ u.val → u.val ≤ a m → param m (segTau m u.val) = u := fun m u hlo hhi ↦ by
    ext; have hpos : 0 < a m - a (m + 1) := sub_pos.mpr (ha_anti m)
    have htau : (segTau m u.val : ℝ) = (a m - u.val) / (a m - a (m + 1)) := by
      change max 0 (min 1 ((a m - u.val) / (a m - a (m + 1)))) = _
      rw [min_eq_right ((div_le_one hpos).mpr (sub_le_sub_left hlo _)),
        max_eq_right (div_nonneg (sub_nonneg.mpr hhi) hpos.le)]
    change (1 - (segTau m u.val : ℝ)) * a m + (segTau m u.val : ℝ) * a (m + 1) = u.val
    rw [htau]; have hne : a m - a (m + 1) ≠ 0 := hpos.ne'; field_simp [hne]; ring
  have hsegTau_top : ∀ m, segTau m (a m) = 0 := fun m ↦
    Subtype.ext (by change max 0 (min 1 ((a m - a m) / (a m - a (m + 1)))) = 0; simp)
  have hsegTau_bot : ∀ m, segTau m (a (m + 1)) = 1 := fun m ↦ Subtype.ext (by
    have hne : a m - a (m + 1) ≠ 0 := (sub_pos.mpr (ha_anti m)).ne'
    change max 0 (min 1 ((a m - a (m + 1)) / (a m - a (m + 1)))) = 1; rw [div_self hne]; simp)
  let idx (u : Set.Ioc (0 : ℝ) δ) : ℕ := Nat.find (hex_le u)
  have hidx_lo : ∀ u, a (idx u + 1) ≤ u.val := fun u ↦ Nat.find_spec (hex_le u)
  have hidx_hi : ∀ u, u.val ≤ a (idx u) := fun u ↦ by
    cases h : idx u with
    | zero => simpa [ha_zero] using u.property.2
    | succ m => exact (lt_of_not_ge (Nat.find_min (hex_le u) (by omega : m < idx u))).le
  let stilde : Z × Set.Ioc (0 : ℝ) δ → M := fun p ↦
    (seg (idx p.2)).val (p.1, segTau (idx p.2) p.2.val)
  have hstilde_on_strip : ∀ m (p : Z × Set.Ioc (0 : ℝ) δ),
      a (m + 1) ≤ p.2.val → p.2.val ≤ a m → stilde p = (seg m).val (p.1, segTau m p.2.val) :=
    fun m p hlo hhi ↦ by
      dsimp only [stilde]
      have hle_idx : idx p.2 ≤ m := Nat.find_min' (hex_le p.2) hlo
      rcases eq_or_lt_of_le hle_idx with h_eq | h_lt
      · rw [h_eq]
      · have ha_ge : a m ≤ a (idx p.2 + 1) := (antitone_nat_of_succ_le fun j ↦ (ha_anti j).le) h_lt
        have heq_end : p.2.val = a m := le_antisymm hhi (ha_ge.trans (hidx_lo p.2))
        have hind_eq : idx p.2 + 1 = m := by
          by_contra hne; exact (strictAnti_nat_of_succ_lt ha_anti (lt_of_le_of_ne h_lt hne)).ne'
            (le_antisymm (heq_end ▸ hidx_lo p.2) ha_ge)
        subst hind_eq; rw [heq_end, hsegTau_bot, hsegTau_top]; exact ((seg (idx p.2 +
          1)).property.2.1 p.1).symm
  have hcont_prefix : ∀ N : ℕ, ContinuousOn stilde {p | a (N + 1) ≤ p.2.val} := by
    intro N; induction N with
    | zero =>
      exact (((seg 0).property.1.comp (continuous_fst.prodMk ((hsegTau_cont 0).comp
        (continuous_subtypeVal.comp continuous_snd)))).continuousOn).congr
          fun p hp ↦ hstilde_on_strip 0 p hp (by simpa [ha_zero] using p.2.property.2)
    | succ N ih =>
      let C1 : Set (Z × Set.Ioc (0 : ℝ) δ) := {p | a (N + 1) ≤ p.2.val}
      let C2 : Set (Z × Set.Ioc (0 : ℝ) δ) := {p | a (N + 2) ≤ p.2.val ∧ p.2.val ≤ a (N + 1)}
      rw [show {p : Z × Set.Ioc (0 : ℝ) δ | a (N + 2) ≤ p.2.val} = C1 ∪ C2 by
        ext p; simp only [Set.mem_ofPred_eq, Set.mem_union, C1, C2]
        refine ⟨fun h ↦ ?_, fun h ↦ h.elim ((ha_anti (N + 1)).le.trans) And.left⟩
        by_cases h1 : a (N + 1) ≤ p.2.val; exacts [Or.inl h1, Or.inr ⟨h, (lt_of_not_ge h1).le⟩]]
      exact ih.union_of_isClosed ((((seg (N + 1)).property.1.comp (continuous_fst.prodMk
        ((hsegTau_cont (N + 1)).comp
          (continuous_subtypeVal.comp continuous_snd)))).continuousOn).congr
          fun p hp ↦ hstilde_on_strip (N + 1) p hp.1 hp.2)
        (isClosed_le continuous_const (continuous_subtypeVal.comp continuous_snd))
        ((isClosed_le continuous_const (continuous_subtypeVal.comp continuous_snd)).inter
          (isClosed_le (continuous_subtypeVal.comp continuous_snd) continuous_const))
  refine ⟨stilde, continuous_iff_continuousAt.mpr fun p ↦ ?_, fun z ↦ ?_, fun z u ↦ ?_,
    fun z u ↦ (seg (idx u)).property.2.2.2 z (segTau (idx u) u.val)⟩
  · obtain ⟨N, hlt⟩ := hex_lt p.2.val p.2.property.1
    exact (hcont_prefix N).continuousAt (mem_of_superset
      ((isOpen_lt continuous_const (continuous_subtypeVal.comp continuous_snd)).mem_nhds hlt)
      fun _ hq ↦ le_of_lt hq)
  · rw [hstilde_on_strip 0 (z, ⟨δ, hδ, le_rfl⟩) (ha_le 1) ha_zero.ge,
      show segTau 0 δ = 0 from ha_zero ▸ hsegTau_top 0, (seg 0).property.2.1 z]; rfl
  · rw [(seg (idx u)).property.2.2.1 z (segTau (idx u) u.val),
    hparam_segTau (idx u) u (hidx_lo u) (hidx_hi u)]

/-! ### 4. Subconjugacy monotonicity from slice tubes along simplex edges -/

private lemma subconjugate_of_monotone_limit
    {K : Type u} [Group K] [TopologicalSpace K] [T2Space K] [CompactSpace K]
    {dK r : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin dK)) K] [LieGroup (𝓡 dK) ∞ K]
    {S : Type v} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin r)) S] [IsManifold (𝓡 r) ∞ S]
    [MulAction K S] [ContMDiffSMul (𝓡 dK) (𝓡 r) ∞ K S]
    {m : ℕ} (f : StdSimplex ℝ (Fin (m + 1)) → MulAction.orbitRel.Quotient K S)
    (hf_cont : Continuous f)
    (hf_const : ∀ b₁ b₂ : StdSimplex ℝ (Fin (m + 1)),
      maxSupportIndex b₁ = maxSupportIndex b₂ → HasSameOrbitType K (f b₁) (f b₂))
    {b₁ b₂ : StdSimplex ℝ (Fin (m + 1))} (hle : maxSupportIndex b₁ ≤ maxSupportIndex b₂)
    {v₁ v₂ : S} (hv₁ : Quotient.mk (MulAction.orbitRel K S) v₁ = f b₁)
    (hv₂ : Quotient.mk (MulAction.orbitRel K S) v₂ = f b₂) :
    Subgroup.IsSubconjugate (MulAction.stabilizer K v₂) (MulAction.stabilizer K v₁) := by
  have _ : ContinuousSMul K S := ContMDiffSMul.continuousSMul (I := 𝓡 dK) (I' := 𝓡 r) ∞
  have _ : SecondCountableTopology S :=
    PaperLib.Manifold.secondCountableTopology_of_compact_chartedSpace_euclidean (n := r)
  rcases eq_or_lt_of_le hle with h_eq | h_lt
  · exact ((hasSameOrbitType_mk_iff v₂ v₁).mp
      (hv₂.symm ▸ hv₁.symm ▸ hasSameOrbitType_symm (hf_const b₁ b₂ h_eq))).isSubconjugate
  · let i := maxSupportIndex b₁; let j := maxSupportIndex b₂
    obtain ⟨vᵢ, hvᵢ⟩ := Quotient.exists_rep (f (StdSimplex.single i))
    have hconj_i : Subgroup.IsConjugate (MulAction.stabilizer K vᵢ) (MulAction.stabilizer K v₁) :=
      (hasSameOrbitType_mk_iff vᵢ v₁).mp
        (hvᵢ.symm ▸ hv₁.symm ▸ hf_const (StdSimplex.single i) b₁ (maxSupportIndex_single i))
    obtain ⟨g_met, hinv⟩ :=
      _root_.Manifold.exists_invariant_contMDiffRiemannianMetric (𝓡 dK) (𝓡 r) K S
    let _ : Bundle.RiemannianBundle (fun y : S ↦ TangentSpace (𝓡 r) y) :=
      ⟨g_met.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle (𝓡 r) ∞ (EuclideanSpace ℝ (Fin r))
        (fun y : S ↦ TangentSpace (𝓡 r) y) := Bundle.instIsContMDiffRiemannianBundle g_met
    obtain ⟨ε, hε, _, hopen_swept, _, htube_iff⟩ :=
      _root_.Manifold.exists_riemannian_slice_ball (𝓡 dK) (𝓡 r) K hinv vᵢ
    let V : Set S := Set.range (_root_.Manifold.sweptExpSliceMap (𝓡 dK) (𝓡 r) K vᵢ ε)
    have hV_open : IsOpen V := by
      dsimp only [V]; rw [← Set.image_univ]; exact hopen_swept Set.univ isOpen_univ
    have hvᵢ_V : vᵢ ∈ V := ⟨(1, ⟨0, Metric.mem_ball_self hε⟩), by
      simp [_root_.Manifold.sweptExpSliceMap_apply]⟩
    let U : Set (MulAction.orbitRel.Quotient K S) := Quotient.mk (MulAction.orbitRel K S) '' V
    let γ : unitInterval → StdSimplex ℝ (Fin (m + 1)) :=
      fun u ↦ simplexInterp (StdSimplex.single i) (StdSimplex.single j) u
    have hγ_cont : Continuous γ := continuous_simplexInterp.comp
      (continuous_const.prodMk continuous_id : Continuous fun u : unitInterval ↦
        ((StdSimplex.single (R := ℝ) i, StdSimplex.single (R := ℝ) j), u))
    obtain ⟨ρ, hρ_pos, hball⟩ := Metric.mem_nhds_iff.mp
      (((MulAction.isOpenQuotientMap_quotientMk.isOpenMap V hV_open).preimage
        (hf_cont.comp hγ_cont)).mem_nhds (by
          change f (simplexInterp (StdSimplex.single i) (StdSimplex.single j) 0) ∈ U
          rw [simplexInterp_zero, ← hvᵢ]; exact ⟨vᵢ, hvᵢ_V, rfl⟩))
    let u₀ : unitInterval := ⟨min (ρ / 2) 1, ⟨le_min (by linarith) zero_le_one, min_le_right _ _⟩⟩
    have hu₀_pos : 0 < (u₀ : ℝ) := lt_min (by linarith) zero_lt_one
    rcases hball (by
      rw [Metric.mem_ball]; change dist (u₀ : ℝ) (0 : ℝ) < ρ
      rw [Real.dist_eq, sub_zero, abs_of_pos hu₀_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)) with ⟨y, ⟨⟨k₁, w⟩, rfl⟩, hy_eq⟩
    let z : S := TauCeti.Manifold.riemannianExp (𝓡 r) S vᵢ
      ((w : (_root_.Manifold.orbitTangentSubspace (𝓡 dK) (𝓡 r) K vᵢ)ᗮ) : TangentSpace (𝓡 r) vᵢ)
    have hz_mk : Quotient.mk (MulAction.orbitRel K S) z = f (γ u₀) := by
      change _ = (f ∘ γ) u₀; rw [← hy_eq]
      exact Quotient.sound ⟨k₁⁻¹, by change k₁⁻¹ • (k₁ • z) = z; rw [inv_smul_smul]⟩
    have hstab_le : MulAction.stabilizer K z ≤ MulAction.stabilizer K vᵢ :=
      fun k hk ↦ ((htube_iff k w w).mp hk).1
    have hconj_j : Subgroup.IsConjugate (MulAction.stabilizer K v₂) (MulAction.stabilizer K z) :=
      (hasSameOrbitType_mk_iff v₂ z).mp (hv₂.symm ▸ hz_mk.symm ▸ hf_const b₂ (γ u₀)
        (maxSupportIndex_simplexInterp_single h_lt hu₀_pos).symm)
    exact Subgroup.isSubconjugate_trans hconj_j.isSubconjugate
      (Subgroup.isSubconjugate_trans ⟨1, by simpa using hstab_le⟩ hconj_i.isSubconjugate)

/-! ### 5. Cone coordinates, slice-tube homeomorphism, and outer extension -/

private def shiftIdx {k : ℕ} {p : Fin (k + 1)} (hp : p.val < k)
    (j : Fin (k - p.val - 1 + 1)) : Fin (k + 1) := ⟨p.val + 1 + j.val, by omega⟩

private lemma sum_shiftIdx_eq_filter {k : ℕ} {p : Fin (k + 1)} (hp : p.val < k)
    (g : Fin (k + 1) → ℝ) :
    ∑ j : Fin (k - p.val - 1 + 1), g (shiftIdx hp j) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ p.val + 1 ≤ i.val), g i := by
  refine Finset.sum_nbij (shiftIdx hp)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [shiftIdx]⟩)
    (fun _ _ _ _ h ↦ ?_) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
  · ext; have hv := congrArg Fin.val h; dsimp [shiftIdx] at hv; omega
  · exact ⟨⟨i.val - (p.val + 1), by omega⟩, Finset.mem_univ _,
      Fin.ext (by have := (Finset.mem_filter.mp hi).2; dsimp [shiftIdx]; omega)⟩

private def faceIncl {k : ℕ} {p : Fin (k + 1)} (hp : p.val < k)
    (b : StdSimplex ℝ (Fin (k - p.val - 1 + 1))) : StdSimplex ℝ (Fin (k + 1)) :=
  mkSimplex
    (fun i ↦ if h : p.val + 1 ≤ i.val then b.weights ⟨i.val - (p.val + 1), by omega⟩ else 0)
    (fun _ ↦ by split_ifs; exacts [b.weights_nonneg _, le_rfl])
    (by
      let g : Fin (k + 1) → ℝ :=
        fun i ↦ if h : p.val + 1 ≤ i.val then b.weights ⟨i.val - (p.val + 1), by omega⟩ else 0
      have hsub : ∑ i : Fin (k + 1), g i =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ p.val + 1 ≤ i.val), g i := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
        have hnot : ¬ (p.val + 1 ≤ i.val) :=
          fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        dsimp only [g]; simp only [hnot, ↓reduceDIte]
      have hg_shift : ∀ j : Fin (k - p.val - 1 + 1), g (shiftIdx hp j) = b.weights j :=
        fun j ↦ by
          have hge : p.val + 1 ≤ (shiftIdx hp j).val := by simp [shiftIdx]
          dsimp only [g]; simp only [hge, ↓reduceDIte]; congr 1; ext; dsimp [shiftIdx]; omega
      change ∑ i : Fin (k + 1), g i = 1
      rw [hsub, ← sum_shiftIdx_eq_filter hp g]; simp_rw [hg_shift]; exact b.total_of_fintype)

private lemma faceIncl_weights {k : ℕ} {p : Fin (k + 1)} (hp : p.val < k)
    (b : StdSimplex ℝ (Fin (k - p.val - 1 + 1))) (i : Fin (k + 1)) : (faceIncl hp b).weights i =
      if h : p.val + 1 ≤ i.val then b.weights ⟨i.val - (p.val + 1), by omega⟩ else 0 :=
  mkSimplex_weights _ _ _ i

private lemma faceIncl_weights_shiftIdx {k : ℕ} {p : Fin (k + 1)} (hp : p.val < k)
    (b : StdSimplex ℝ (Fin (k - p.val - 1 + 1))) (j : Fin (k - p.val - 1 + 1)) :
    (faceIncl hp b).weights (shiftIdx hp j) = b.weights j := by
  have hge : p.val + 1 ≤ (shiftIdx hp j).val := by simp [shiftIdx]
  rw [faceIncl_weights]; simp only [hge, ↓reduceDIte]; congr 1; ext; dsimp [shiftIdx]; omega

private lemma faceIncl_weights_le {k : ℕ} {p : Fin (k + 1)} (hp : p.val < k)
    (b : StdSimplex ℝ (Fin (k - p.val - 1 + 1))) {i : Fin (k + 1)} (hi : i ≤ p) :
    (faceIncl hp b).weights i = 0 := by
  have hnot : ¬ (p.val + 1 ≤ i.val) := by change i.val ≤ p.val at hi; omega
  rw [faceIncl_weights]; simp only [hnot, ↓reduceDIte]

private lemma continuous_faceIncl {k : ℕ} {p : Fin (k + 1)} (hp : p.val < k) :
    Continuous (faceIncl hp) := continuous_to_stdSimplex_iff.mpr fun i ↦ by
  simp_rw [faceIncl_weights]; split_ifs
  · exact StdSimplex.continuous_weights_apply (R := ℝ) (M := Fin (k - p.val - 1 + 1)) _
  · exact continuous_const

private lemma simplexInterp_faceIncl_mem_coneSet {k : ℕ} {p : Fin (k + 1)} (hp : p.val < k)
    (b : StdSimplex ℝ (Fin (k - p.val - 1 + 1))) (u : unitInterval) :
    simplexInterp (StdSimplex.single 0) (faceIncl hp b) u ∈ ConeSet p := fun i hi0 hip ↦ by
  rw [simplexInterp_weights, faceIncl_weights_le hp b hip]; simp [StdSimplex.weights_single, hi0.ne]

private lemma maxSupportIndex_simplexInterp_faceIncl {k : ℕ} {p : Fin (k + 1)} (hp : p.val < k)
    (b : StdSimplex ℝ (Fin (k - p.val - 1 + 1))) {u : unitInterval} (hu : 0 < (u : ℝ)) :
    maxSupportIndex (simplexInterp (StdSimplex.single 0) (faceIncl hp b) u) =
      shiftIdx hp (maxSupportIndex b) := maxSupportIndex_eq_iff.mpr ⟨by
  rw [simplexInterp_weights, faceIncl_weights_shiftIdx]
  have hne : shiftIdx hp (maxSupportIndex b) ≠ (0 : Fin (k + 1)) := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [shiftIdx] at hv; omega
  simp only [StdSimplex.weights_single, Finsupp.single_apply, hne, ↓reduceIte, mul_zero, zero_add]
  exact mul_pos hu (pos_apply_maxSupportIndex b), fun i hi ↦ by
  rw [simplexInterp_weights]
  have hv : p.val + 1 + (maxSupportIndex b).val < i.val := hi
  have hge : p.val + 1 ≤ i.val := by omega
  have hne : (0 : Fin (k + 1)) ≠ i := fun h ↦ by
    have h0 := congrArg Fin.val h; rw [Fin.val_zero] at h0; omega
  rw [faceIncl_weights]; simp only [hge, ↓reduceDIte]
  rw [apply_eq_zero_of_maxSupportIndex_lt (show maxSupportIndex b < ⟨i.val - (p.val + 1), by omega⟩
    from by change (maxSupportIndex b).val < i.val - (p.val + 1); omega)]
  simp [StdSimplex.weights_single, hne]⟩

private def uCone {k : ℕ} {p : Fin (k + 1)} (t : ConeSet p) : unitInterval :=
  ⟨1 - t.val.weights 0, ⟨sub_nonneg.mpr (by
      have hle := Finset.single_le_sum (fun i _ ↦ t.val.weights_nonneg i) (Finset.mem_univ 0)
      rwa [t.val.total_of_fintype] at hle), sub_le_self 1 (t.val.weights_nonneg 0)⟩⟩

private lemma continuous_uCone {k : ℕ} {p : Fin (k + 1)} : Continuous (uCone (k := k) (p := p)) :=
  Continuous.subtype_mk (continuous_const.sub ((StdSimplex.continuous_weights_apply (R := ℝ)
    (M := Fin (k + 1)) 0).comp continuous_subtypeVal)) _

private lemma uCone_simplexInterp_faceIncl {k : ℕ} {p : Fin (k + 1)} (hp : p.val < k)
    (b : StdSimplex ℝ (Fin (k - p.val - 1 + 1))) (u : unitInterval) :
    uCone ⟨simplexInterp (StdSimplex.single 0) (faceIncl hp b) u,
      simplexInterp_faceIncl_mem_coneSet hp b u⟩ = u := Subtype.ext <| by
  change 1 - (simplexInterp (StdSimplex.single 0) (faceIncl hp b) u).weights 0 = (u : ℝ)
  rw [simplexInterp_weights, faceIncl_weights_le hp b (Fin.zero_le p)]
  simp [StdSimplex.weights_single]

private lemma sum_shiftIdx_coneSet {k : ℕ} {p : Fin (k + 1)} (hp : p.val < k) (t : ConeSet p) :
    ∑ j : Fin (k - p.val - 1 + 1), t.val.weights (shiftIdx hp j) = (uCone t : ℝ) := by
  rw [sum_shiftIdx_eq_filter hp (fun i ↦ t.val.weights i)]
  have hsplit : ∑ i : Fin (k + 1), t.val.weights i = t.val.weights 0 +
      ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ p.val + 1 ≤ i.val), t.val.weights i := by
    have h0_not :
        (0 : Fin (k + 1)) ∉ Finset.univ.filter (fun i : Fin (k + 1) ↦ p.val + 1 ≤ i.val) := by
      simp
    rw [← Finset.sum_insert h0_not]; symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    have hne0 : i ≠ 0 := fun h ↦ hi (h ▸ Finset.mem_insert_self _ _)
    have hnotge : ¬ (p.val + 1 ≤ i.val) := fun h ↦
      hi (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
    exact t.property i (Fin.pos_of_ne_zero hne0) (by change i.val ≤ p.val; omega)
  change _ = 1 - t.val.weights 0; linarith [t.val.total_of_fintype]

private def bCone {k : ℕ} {p : Fin (k + 1)} (hp : p.val < k) (t : ConeSet p)
    (hu : 0 < (uCone t : ℝ)) : StdSimplex ℝ (Fin (k - p.val - 1 + 1)) :=
  mkSimplex (fun j ↦ t.val.weights (shiftIdx hp j) / (uCone t : ℝ))
    (fun _ ↦ div_nonneg (t.val.weights_nonneg _) hu.le)
    (by rw [← Finset.sum_div, sum_shiftIdx_coneSet hp t, div_self hu.ne'])

private lemma continuous_bCone_comp {α : Type*} [TopologicalSpace α] {k : ℕ} {p : Fin (k + 1)}
    (hp : p.val < k) (g : α → ConeSet p) (hg : Continuous g) (hu : ∀ x, 0 < (uCone (g x) : ℝ)) :
    Continuous fun x ↦ bCone hp (g x) (hu x) := continuous_to_stdSimplex_iff.mpr fun j ↦ by
  simp_rw [show ∀ x, (bCone hp (g x) (hu x)).weights j =
    (g x).val.weights (shiftIdx hp j) / (uCone (g x) : ℝ) from fun _ ↦ mkSimplex_weights _ _ _ j]
  exact ((StdSimplex.continuous_weights_apply (R := ℝ) (M := Fin (k + 1)) (shiftIdx hp j)).comp
    (continuous_subtypeVal.comp hg)).div
    (continuous_subtypeVal.comp (continuous_uCone.comp hg)) fun x ↦ (hu x).ne'

private lemma simplexInterp_bCone_eq {k : ℕ} {p : Fin (k + 1)} (hp : p.val < k)
    (t : ConeSet p) (hu : 0 < (uCone t : ℝ)) :
    simplexInterp (StdSimplex.single 0) (faceIncl hp (bCone hp t hu)) (uCone t) = t.val :=
  stdSimplex_ext_weights fun i ↦ by
    rw [simplexInterp_weights]; by_cases h0 : i = 0
    · subst h0; rw [faceIncl_weights_le hp _ (Fin.zero_le p)]
      simp only [StdSimplex.weights_single, Finsupp.single_eq_same, mul_one, mul_zero, add_zero]
      change 1 - (1 - t.val.weights 0) = t.val.weights 0; ring
    · by_cases hip : i ≤ p
      · rw [faceIncl_weights_le hp _ hip, t.property i (Fin.pos_of_ne_zero h0) hip]
        simp [StdSimplex.weights_single, Ne.symm h0]
      · have hge : p.val + 1 ≤ i.val := by have : p.val < i.val := lt_of_not_ge hip; omega
        rw [faceIncl_weights]; simp only [hge, ↓reduceDIte]; dsimp only [bCone]
        rw [mkSimplex_weights, show shiftIdx hp ⟨i.val - (p.val + 1), by omega⟩ = i from
          Fin.ext (by dsimp [shiftIdx]; omega)]
        simp only [StdSimplex.weights_single, Finsupp.single_apply, h0, ↓reduceIte,
          mul_zero, zero_add]
        exact mul_div_cancel₀ _ hu.ne'

private lemma eq_single_zero_of_uCone_eq_zero {k : ℕ} {p : Fin (k + 1)} {t : ConeSet p}
    (hu : (uCone t : ℝ) = 0) : t.val = StdSimplex.single 0 := stdSimplex_ext_weights fun i ↦ by
  have ht0 : t.val.weights 0 = 1 := by change 1 - t.val.weights 0 = 0 at hu; linarith
  by_cases h0 : i = 0
  · subst h0; simp [ht0, StdSimplex.weights_single]
  · have hsum_erase : ∑ j ∈ Finset.univ.erase (0 : Fin (k + 1)), t.val.weights j = 0 := by
      have hadd := Finset.add_sum_erase Finset.univ (fun j : Fin (k + 1) ↦ t.val.weights j)
        (Finset.mem_univ (0 : Fin (k + 1)))
      rw [t.val.total_of_fintype, ht0] at hadd; linarith
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ t.val.weights_nonneg j).mp hsum_erase i
      (Finset.mem_erase.mpr ⟨h0, Finset.mem_univ i⟩)
    simp [hi0, StdSimplex.weights_single, Ne.symm h0]

private def sliceTubeOrbitHomeomorph
    {G : Type u} [Group G] [TopologicalSpace G] {M : Type v} [TopologicalSpace M]
    [MulAction G M] [ContinuousSMul G M] {K : Subgroup G}
    {W : Type} [NormedAddCommGroup W] [DistribMulAction K W]
    (hnormW : ∀ (k : K) (w : W), ‖k • w‖ = ‖w‖) {ε : ℝ}
    (expW : Metric.ball (0 : W) ε → M) (hexp_cont : Continuous expW)
    (hopen_swept : IsOpenMap (fun p : G × Metric.ball (0 : W) ε ↦ p.1 • expW p.2))
    (htube_iff : ∀ (g : G) (v w : Metric.ball (0 : W) ε),
      g • expW v = expW w ↔ ∃ hg : g ∈ K, (⟨g, hg⟩ : K) • (v : W) = (w : W)) :
    let _ := PaperLib.Manifold.ballMulAction hnormW ε
    { ψ : MulAction.orbitRel.Quotient K (Metric.ball (0 : W) ε) ≃ₜ
        (Quotient.mk (MulAction.orbitRel G M) ''
          Set.range (fun p : G × Metric.ball (0 : W) ε ↦ p.1 • expW p.2)) //
      ∀ w : Metric.ball (0 : W) ε,
        (ψ (Quotient.mk (MulAction.orbitRel K (Metric.ball (0 : W) ε)) w)).val =
          Quotient.mk (MulAction.orbitRel G M) (expW w) } := by
  let B := Metric.ball (0 : W) ε
  let _ : MulAction K B := PaperLib.Manifold.ballMulAction hnormW ε
  let πM := Quotient.mk (MulAction.orbitRel G M)
  let πB := Quotient.mk (MulAction.orbitRel K B)
  let swept : G × B → M := fun p ↦ p.1 • expW p.2
  let toFun : MulAction.orbitRel.Quotient K B → (πM '' Set.range swept) :=
    Quotient.lift (fun v : B ↦ ⟨πM (expW v), expW v, ⟨(1, v), by simp [swept]⟩, rfl⟩)
      fun v₁ v₂ ⟨k, hk⟩ ↦ Subtype.ext (Quotient.sound ⟨(k : G),
        (htube_iff (k : G) v₂ v₁).mpr ⟨k.property, congrArg Subtype.val hk⟩⟩)
  have hbij : Function.Bijective toFun := by
    refine ⟨fun q₁ q₂ hq ↦ ?_, fun ⟨y, _, ⟨⟨g, v⟩, hgx⟩, hxy⟩ ↦ ?_⟩
    · obtain ⟨v₁, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨v₂, rfl⟩ := Quotient.exists_rep q₂
      obtain ⟨g, hg⟩ := Quotient.exact (congrArg Subtype.val hq)
      obtain ⟨hg_mem, hρ⟩ := (htube_iff g v₂ v₁).mp hg
      exact Quotient.sound ⟨⟨g, hg_mem⟩, Subtype.ext hρ⟩
    · refine ⟨πB v, Subtype.ext ?_⟩
      change πM (expW v) = y; rw [← hxy, ← hgx]
      exact Quotient.sound ⟨g⁻¹, by change g⁻¹ • (g • expW v) = expW v; rw [inv_smul_smul]⟩
  have hopen : IsOpenMap toFun := fun O hO ↦ by
    have himgQ : IsOpen (πM '' (swept '' ((Set.univ : Set G) ×ˢ (πB ⁻¹' O)))) :=
      MulAction.isOpenQuotientMap_quotientMk.isOpenMap _
        (hopen_swept _ (isOpen_univ.prod (hO.preimage continuous_quotient_mk')))
    rw [show toFun '' O = Subtype.val ⁻¹' (πM '' (swept '' ((Set.univ : Set G) ×ˢ (πB ⁻¹' O)))) by
      ext ⟨y, _⟩; simp only [Set.mem_image, Set.mem_preimage]; refine ⟨?_, ?_⟩
      · rintro ⟨q, hqO, hqy⟩; obtain ⟨v, rfl⟩ := Quotient.exists_rep q
        exact ⟨expW v, ⟨(1, v), ⟨trivial, hqO⟩, by simp [swept]⟩, congrArg Subtype.val hqy⟩
      · rintro ⟨_, ⟨⟨g, v⟩, ⟨_, hvO⟩, rfl⟩, hxy⟩
        refine ⟨πB v, hvO, Subtype.ext ?_⟩; change πM (expW v) = y; rw [← hxy]
        exact Quotient.sound ⟨g⁻¹, by change g⁻¹ • (g • expW v) = expW v; rw [inv_smul_smul]⟩]
    exact himgQ.preimage continuous_subtypeVal
  let e := Equiv.ofBijective toFun hbij
  refine ⟨{
    toEquiv := e
    continuous_toFun := continuous_quot_lift _
      (Continuous.subtype_mk (continuous_quotient_mk'.comp hexp_cont) _)
    continuous_invFun := continuous_def.mpr fun O hO ↦ by
      rw [show e.invFun ⁻¹' O = toFun '' O by
        ext y; simp only [Set.mem_preimage, Set.mem_image]
        exact ⟨fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩, fun ⟨x, hxO, hxy⟩ ↦ by
          change e.symm y ∈ O; rwa [show e.symm y = x from e.symm_apply_eq.mpr hxy.symm]⟩]
      exact hopen O hO }, fun _ ↦ rfl⟩

private lemma exists_tube_radius_on_cone {Y : Type*} [TopologicalSpace Y] {k m : ℕ}
    (f : StdSimplex ℝ (Fin (k + 1)) → Y) (hf_cont : Continuous f)
    (ι : StdSimplex ℝ (Fin (m + 1)) → StdSimplex ℝ (Fin (k + 1))) (hι_cont : Continuous ι)
    {U : Set Y} (hU_open : IsOpen U) (h0U : f (StdSimplex.single 0) ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (b : StdSimplex ℝ (Fin (m + 1))) (u : unitInterval), (u : ℝ) ≤ δ →
      f (simplexInterp (StdSimplex.single 0) (ι b) u) ∈ U := by
  let g : StdSimplex ℝ (Fin (m + 1)) × unitInterval → Y :=
    fun q ↦ f (simplexInterp (StdSimplex.single 0) (ι q.1) q.2)
  have hg_open : IsOpen (g ⁻¹' U) := hU_open.preimage (hf_cont.comp (continuous_simplexInterp.comp
    ((continuous_const.prodMk (hι_cont.comp continuous_fst)).prodMk continuous_snd)))
  have hbox : ∀ b : StdSimplex ℝ (Fin (m + 1)),
      ∃ (Ub : Set (StdSimplex ℝ (Fin (m + 1)))) (Wb : Set unitInterval),
        IsOpen Ub ∧ IsOpen Wb ∧ b ∈ Ub ∧ (0 : unitInterval) ∈ Wb ∧ Ub ×ˢ Wb ⊆ g ⁻¹' U :=
    fun b ↦ isOpen_prod_iff.mp hg_open b 0 (by
      change f (simplexInterp (StdSimplex.single 0) (ι b) 0) ∈ U; rwa [simplexInterp_zero])
  choose Ub Wb hUb_open hWb_open hbU h0W hsub using hbox
  obtain ⟨F, hF_cov⟩ := isCompact_univ.elim_finite_subcover Ub hUb_open
    fun b _ ↦ Set.mem_iUnion.mpr ⟨b, hbU b⟩
  obtain ⟨ρ, hρ_pos, hball⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_biInter_finset fun b _ ↦ hWb_open b).mem_nhds (Set.mem_iInter₂.mpr fun b _ ↦ h0W b))
  refine ⟨min (ρ / 2) 1, lt_min (by linarith) zero_lt_one, min_le_right _ _, fun b u hu ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp (hF_cov (Set.mem_univ b)) with ⟨b₀, hb₀F, hbUb₀⟩
  exact hsub b₀ (Set.mk_mem_prod hbUb₀ (Set.mem_iInter₂.mp (hball (by
    rw [Metric.mem_ball]; change dist (u : ℝ) (0 : ℝ) < ρ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg u.property.1]
    exact lt_of_le_of_lt (hu.trans (min_le_left _ _)) (by linarith))) b₀ hb₀F))

private lemma extend_coneDelta_to_cone
    {G : Type u} [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G]
    {d n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {M : Type v} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [MulAction G M] [ContMDiffSMul (𝓡 d) (𝓡 n) ∞ G M]
    {k : ℕ} {p : Fin (k + 1)} (hp : p.val < k)
    (f : StdSimplex ℝ (Fin (k + 1)) → MulAction.orbitRel.Quotient G M) (hf_cont : Continuous f)
    (hf_const : ∀ t₁ t₂ : StdSimplex ℝ (Fin (k + 1)),
      maxSupportIndex t₁ = maxSupportIndex t₂ → HasSameOrbitType G (f t₁) (f t₂))
    {δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ 1) (H : Fin (k + 1) → Subgroup G)
    (s_δ : {t : ConeSet p // (uCone t : ℝ) ≤ δ} → M) (hs_δ_cont : Continuous s_δ)
    (hs_δ_lift : ∀ t : {t : ConeSet p // (uCone t : ℝ) ≤ δ},
      Quotient.mk (MulAction.orbitRel G M) (s_δ t) = f t.val.val)
    (hs_δ_stab : ∀ t : {t : ConeSet p // (uCone t : ℝ) ≤ δ},
      MulAction.stabilizer G (s_δ t) = H (maxSupportIndex t.val.val)) :
    ∃ s_cone : ConeSet p → M, Continuous s_cone ∧
      (∀ t : ConeSet p, Quotient.mk (MulAction.orbitRel G M) (s_cone t) = f t.val) ∧
      (∀ t : ConeSet p, MulAction.stabilizer G (s_cone t) = H (maxSupportIndex t.val)) := by
  let m : ℕ := k - p.val - 1
  have _ := stdSimplex_secondCountable m; have _ := stdSimplex_metrizable m
  rcases eq_or_lt_of_le hδ_le with hδ1 | hδ_lt
  · exact ⟨fun t ↦ s_δ ⟨t, hδ1 ▸ (uCone t).property.2⟩,
      hs_δ_cont.comp (Continuous.subtype_mk continuous_id _),
      fun t ↦ hs_δ_lift ⟨t, _⟩, fun t ↦ hs_δ_stab ⟨t, _⟩⟩
  · let δI : unitInterval := ⟨δ, hδ.le, hδ_le⟩
    let s_mid : StdSimplex ℝ (Fin (m + 1)) → M := fun b ↦
      s_δ ⟨⟨simplexInterp (StdSimplex.single 0) (faceIncl hp b) δI,
        simplexInterp_faceIncl_mem_coneSet hp b δI⟩, by rw [uCone_simplexInterp_faceIncl]⟩
    let interpOuter : unitInterval → unitInterval := fun τ ↦
      ⟨(1 - (τ : ℝ)) * δ + (τ : ℝ), by
        have ⟨_, _⟩ := τ.property; exact ⟨by nlinarith, by nlinarith⟩⟩
    have hinterpOuter_cont : Continuous interpOuter := Continuous.subtype_mk
      (((continuous_const.sub continuous_subtypeVal).mul continuous_const).add
        continuous_subtypeVal) _
    have hinterpOuter_pos : ∀ τ : unitInterval, 0 < (interpOuter τ : ℝ) := fun τ ↦ by
      have ⟨_, _⟩ := τ.property; change 0 < (1 - (τ : ℝ)) * δ + (τ : ℝ); nlinarith
    let F_outer : StdSimplex ℝ (Fin (m + 1)) × unitInterval → MulAction.orbitRel.Quotient G M :=
      fun q ↦ f (simplexInterp (StdSimplex.single 0) (faceIncl hp q.1) (interpOuter q.2))
    obtain ⟨s_outer, hs_outer_cont, hs_outer_zero, hs_outer_lift, hs_outer_stab⟩ :=
      exists_section_covering_homotopy (d := d) (n := n) s_mid
        (hs_δ_cont.comp (Continuous.subtype_mk (Continuous.subtype_mk (continuous_simplexInterp.comp
          ((continuous_const.prodMk (continuous_faceIncl hp)).prodMk continuous_const)) _) _))
        F_outer (hf_cont.comp (continuous_simplexInterp.comp
          ((continuous_const.prodMk ((continuous_faceIncl hp).comp continuous_fst)).prodMk
            (hinterpOuter_cont.comp continuous_snd))))
        (fun b ↦ by
          rw [hs_δ_lift]; have h0 : interpOuter 0 = δI := Subtype.ext (by simp [interpOuter, δI])
          change f (simplexInterp (StdSimplex.single 0) (faceIncl hp b) (interpOuter 0)) = _
          rw [h0])
        (fun b τ ↦ hf_const _ _ ((maxSupportIndex_simplexInterp_faceIncl hp b
          (hinterpOuter_pos τ)).trans (maxSupportIndex_simplexInterp_faceIncl hp b
            (hinterpOuter_pos 0)).symm))
    have h1sub : 0 < 1 - δ := sub_pos.mpr hδ_lt
    let outerTau (x : ℝ) : unitInterval :=
      ⟨max 0 (min 1 ((x - δ) / (1 - δ))), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
    have houterTau_cont : Continuous outerTau := Continuous.subtype_mk (continuous_const.max
      (continuous_const.min ((continuous_id.sub continuous_const).div_const _))) _
    have hinterpOuter_tau : ∀ u : unitInterval, δ ≤ (u : ℝ) → interpOuter (outerTau u) = u :=
      fun u hu ↦ by
        ext; have htau : (outerTau u : ℝ) = ((u : ℝ) - δ) / (1 - δ) := by
          change max 0 (min 1 (((u : ℝ) - δ) / (1 - δ))) = _
          rw [min_eq_right ((div_le_one h1sub).mpr (sub_le_sub_right u.property.2 δ)),
            max_eq_right (div_nonneg (sub_nonneg.mpr hu) h1sub.le)]
        change (1 - (outerTau u : ℝ)) * δ + (outerTau u : ℝ) = (u : ℝ)
        rw [htau]; have hne : 1 - δ ≠ 0 := h1sub.ne'; field_simp [hne]; ring
    let s_cone : ConeSet p → M := fun t ↦ if h : (uCone t : ℝ) ≤ δ then s_δ ⟨t, h⟩
      else s_outer (bCone hp t (lt_of_lt_of_le hδ (le_of_not_ge h)), outerTau (uCone t))
    let C1 : Set (ConeSet p) := {t | (uCone t : ℝ) ≤ δ}
    let C2 : Set (ConeSet p) := {t | δ ≤ (uCone t : ℝ)}
    have hcont2 : ContinuousOn s_cone C2 := continuousOn_iff_continuous_domRestrict.mpr <|
      (hs_outer_cont.comp ((continuous_bCone_comp hp Subtype.val continuous_subtypeVal
        fun t ↦ lt_of_lt_of_le hδ t.property).prodMk (houterTau_cont.comp
          (continuous_subtypeVal.comp (continuous_uCone.comp continuous_subtypeVal))))).congr
        fun t ↦ by
          change s_outer (bCone hp t.val (lt_of_lt_of_le hδ t.property), outerTau (uCone t.val)) =
            if h : (uCone t.val : ℝ) ≤ δ then s_δ ⟨t.val, h⟩
            else s_outer
              (bCone hp t.val (lt_of_lt_of_le hδ (le_of_not_ge h)), outerTau (uCone t.val))
          split_ifs with h
          · have heqδ : (uCone t.val : ℝ) = δ := le_antisymm h t.property
            have htau0 : outerTau (uCone t.val) = 0 := Subtype.ext (by
              change max 0 (min 1 (((uCone t.val : ℝ) - δ) / (1 - δ))) = 0; rw [heqδ]; simp)
            rw [htau0, hs_outer_zero]; dsimp only [s_mid]; congr 1; apply Subtype.ext
            apply Subtype.ext
            change simplexInterp (StdSimplex.single 0)
              (faceIncl hp (bCone hp t.val (lt_of_lt_of_le hδ t.property))) δI = t.val.val
            rw [← (Subtype.ext heqδ : uCone t.val = δI),
              simplexInterp_bCone_eq hp t.val (lt_of_lt_of_le hδ t.property)]
          · rfl
    have hs_cone_cont : Continuous s_cone := continuousOn_univ.mp <| by
      rw [show (Set.univ : Set (ConeSet p)) = C1 ∪ C2 by
        ext t; simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_iff, C1, C2]
        exact le_total _ _]
      exact (continuousOn_iff_continuous_domRestrict.mpr (hs_δ_cont.congr fun t ↦ by
        change s_δ t = if h : (uCone t.val : ℝ) ≤ δ then s_δ ⟨t.val, h⟩ else _
        simp only [t.property, ↓reduceDIte])).union_of_isClosed hcont2
        (isClosed_le (continuous_subtypeVal.comp continuous_uCone) continuous_const)
        (isClosed_le continuous_const (continuous_subtypeVal.comp continuous_uCone))
    refine ⟨s_cone, hs_cone_cont, fun t ↦ ?_, fun t ↦ ?_⟩
    · dsimp only [s_cone]; split_ifs with h
      · exact hs_δ_lift ⟨t, h⟩
      · have hge : δ ≤ (uCone t : ℝ) := le_of_not_ge h
        rw [hs_outer_lift]; change f (simplexInterp (StdSimplex.single 0)
          (faceIncl hp (bCone hp t (lt_of_lt_of_le hδ hge))) (interpOuter (outerTau (uCone t)))) = _
        rw [hinterpOuter_tau (uCone t) hge, simplexInterp_bCone_eq]
    · dsimp only [s_cone]; split_ifs with h
      · exact hs_δ_stab ⟨t, h⟩
      · have hu_pos : 0 < (uCone t : ℝ) := lt_of_lt_of_le hδ (le_of_not_ge h)
        rw [hs_outer_stab, hs_δ_stab,
          maxSupportIndex_simplexInterp_faceIncl hp (bCone hp t hu_pos) (u := δI) hδ,
          show maxSupportIndex t.val = shiftIdx hp (maxSupportIndex (bCone hp t hu_pos)) by
            conv_lhs => rw [← simplexInterp_bCone_eq hp t hu_pos]
            exact maxSupportIndex_simplexInterp_faceIncl hp (bCone hp t hu_pos) hu_pos]

/-! ### 6. Orthogonal slice-ball cone lift and subdimension step -/

private abbrev HasMonotoneLift (k : ℕ) : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G]
    (d n : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    (M : Type v) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [MulAction G M] [ContMDiffSMul (𝓡 d) (𝓡 n) ∞ G M]
    (f : StdSimplex ℝ (Fin (k + 1)) → MulAction.orbitRel.Quotient G M),
    Continuous f →
    (∀ t₁ t₂, maxSupportIndex t₁ = maxSupportIndex t₂ → HasSameOrbitType G (f t₁) (f t₂)) →
    (∀ t₁ t₂, maxSupportIndex t₁ ≤ maxSupportIndex t₂ →
      ∀ x₁ x₂ : M, Quotient.mk (MulAction.orbitRel G M) x₁ = f t₁ →
        Quotient.mk (MulAction.orbitRel G M) x₂ = f t₂ →
        Subgroup.IsSubconjugate (MulAction.stabilizer G x₂) (MulAction.stabilizer G x₁)) →
    ∃ (s : StdSimplex ℝ (Fin (k + 1)) → M) (H : Fin (k + 1) → Subgroup G),
      Continuous s ∧ (∀ t, Quotient.mk (MulAction.orbitRel G M) (s t) = f t) ∧
      (∀ i, IsClosed (H i : Set G)) ∧ Antitone H ∧
      (∀ t, MulAction.stabilizer G (s t) = H (maxSupportIndex t))

private lemma exists_slice_ball_cone_lift
    {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG_lie : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {K : Subgroup G} (hK_closed : IsClosed (K : Set G)) [CompactSpace K]
    {dK : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin dK)) K] [LieGroup (𝓡 dK) ∞ K]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [DistribMulAction K W] [SMulCommClass ℝ K W] [ContinuousConstSMul K W]
    (ρ : K →* (W →L[ℝ] W)) (hρ_cont : Continuous ρ)
    (hsmul_eq : ∀ (g : K) (w : W), g • w = ρ g w) (hnormW : ∀ (g : K) (w : W), ‖g • w‖ = ‖w‖)
    {ε : ℝ} (hε : 0 < ε) {k : ℕ} {p : Fin (k + 1)} (hp : p.val < k)
    {δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ 1)
    (qB_cone : let _ := PaperLib.Manifold.ballMulAction hnormW ε
      {t : ConeSet p // (uCone t : ℝ) ≤ δ} → MulAction.orbitRel.Quotient K (Metric.ball (0 : W) ε))
    (hqB_cone_cont : Continuous qB_cone)
    (hqB_props : let _ := PaperLib.Manifold.ballMulAction hnormW ε
      (∀ t : {t : ConeSet p // (uCone t : ℝ) ≤ δ}, (uCone t.val : ℝ) = 0 →
        qB_cone t = Quotient.mk (MulAction.orbitRel K (Metric.ball (0 : W) ε))
          ⟨0, Metric.mem_ball_self hε⟩) ∧
      (∀ (t : {t : ConeSet p // (uCone t : ℝ) ≤ δ}), 0 < (uCone t.val : ℝ) →
        ∀ w : Metric.ball (0 : W) ε,
          Quotient.mk (MulAction.orbitRel K (Metric.ball (0 : W) ε)) w = qB_cone t →
          MulAction.stabilizer K (w : W) ≠ ⊤) ∧
      (∀ (t₁ t₂ : {t : ConeSet p // (uCone t : ℝ) ≤ δ}),
        maxSupportIndex t₁.val.val = maxSupportIndex t₂.val.val →
        ∀ w₁ w₂ : Metric.ball (0 : W) ε,
          Quotient.mk (MulAction.orbitRel K (Metric.ball (0 : W) ε)) w₁ = qB_cone t₁ →
          Quotient.mk (MulAction.orbitRel K (Metric.ball (0 : W) ε)) w₂ = qB_cone t₂ →
          Subgroup.IsConjugate ((MulAction.stabilizer K (w₁ : W)).map K.subtype)
            ((MulAction.stabilizer K (w₂ : W)).map K.subtype)))
    (hIH : HasMonotoneLift.{u, v} (k - p.val - 1)) :
    let _ := PaperLib.Manifold.ballMulAction hnormW ε
    ∃ (v_cone : {t : ConeSet p // (uCone t : ℝ) ≤ δ} → Metric.ball (0 : W) ε)
      (Kfam : Fin (k - p.val - 1 + 1) → Subgroup K),
      Continuous v_cone ∧ (∀ j, IsClosed (Kfam j : Set K)) ∧ Antitone Kfam ∧
      (∀ t, Quotient.mk (MulAction.orbitRel K (Metric.ball (0 : W) ε)) (v_cone t) = qB_cone t) ∧
      (∀ t (hu : 0 < (uCone t.val : ℝ)),
        MulAction.stabilizer K (v_cone t : W) = Kfam (maxSupportIndex (bCone hp t.val hu))) ∧
      (∀ t, (uCone t.val : ℝ) = 0 → (v_cone t : W) = 0) := by
  classical
  obtain ⟨hqB_zero, hqB_nonfixed, hqB_sameG⟩ := hqB_props
  have _ : T2Space G := hG_lie.1
  have _ : SMulCommClass K ℝ W := SMulCommClass.symm ℝ K W
  let m : ℕ := k - p.val - 1
  have _ := stdSimplex_secondCountable m; have _ := stdSimplex_metrizable m
  let B := Metric.ball (0 : W) ε
  let _ : MulAction K B := PaperLib.Manifold.ballMulAction hnormW ε
  let decomp := PaperLib.Manifold.sliceOrbitRadialDecomp hnormW hε
  let W_fix := PaperLib.Manifold.fixedSubspace K W
  let W_perp := W_fixᗮ
  let ConeDelta := {t : ConeSet p // (uCone t : ℝ) ≤ δ}
  let toCD : StdSimplex ℝ (Fin (m + 1)) × Set.Ioc (0 : ℝ) δ → ConeDelta := fun q ↦
    ⟨⟨simplexInterp (StdSimplex.single 0) (faceIncl hp q.1)
        ⟨q.2.val, q.2.property.1.le, q.2.property.2.trans hδ_le⟩,
      simplexInterp_faceIncl_mem_coneSet hp q.1 _⟩,
      by rw [uCone_simplexInterp_faceIncl]; exact q.2.property.2⟩
  let qB : StdSimplex ℝ (Fin (m + 1)) × Set.Ioc (0 : ℝ) δ → MulAction.orbitRel.Quotient K B :=
    qB_cone ∘ toCD
  have hrad_pos : ∀ q, 0 < decomp.radialNorm (qB q) := fun ⟨b, u⟩ ↦
    lt_of_le_of_ne (decomp.radialNorm_nonneg _) fun h0 ↦ by
      obtain ⟨w, hw⟩ := Quotient.exists_rep (qB (b, u))
      exact hqB_nonfixed (toCD (b, u))
        (by rw [uCone_simplexInterp_faceIncl]; exact u.property.1) w hw
        ((decomp.radialNorm_eq_zero_iff w).mp (hw.symm ▸ h0.symm))
  obtain ⟨r, hdim_perp⟩ := Nat.exists_eq_succ_of_ne_zero (show Module.finrank ℝ W_perp ≠ 0 from
    fun h0 ↦ by
      have _ : Subsingleton W_perp := Module.finrank_zero_iff.mp h0
      let q₀ : StdSimplex ℝ (Fin (m + 1)) × Set.Ioc (0 : ℝ) δ :=
        (StdSimplex.single 0, ⟨δ, hδ, le_rfl⟩)
      obtain ⟨w, hw⟩ := Quotient.exists_rep (qB q₀); have hpos := hrad_pos q₀
      have hz : W_perp.orthogonalProjectionOnto (w : W) = 0 := Subsingleton.elim _ 0
      rw [← hw, decomp.radialNorm_mk, hz, norm_zero] at hpos; exact lt_irrefl _ hpos)
  let ρ_perp : K →* (W_perp →L[ℝ] W_perp) :=
    { toFun := fun g ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ ⟨g • (v : W),
            PaperLib.Manifold.smul_mem_fixedSubspace_orthogonal hnormW g v.property⟩
          map_add' := fun u v ↦ Subtype.ext (smul_add g (u : W) (v : W))
          map_smul' := fun c v ↦ Subtype.ext (smul_comm c g (v : W)).symm }
      map_one' := by ext v; exact one_smul K (v : W)
      map_mul' := fun g₁ g₂ ↦ by ext v; exact mul_smul g₁ g₂ (v : W) }
  have hρ_perp_cont : Continuous ρ_perp := by
    rw [show (ρ_perp : K → (W_perp →L[ℝ] W_perp)) =
        fun g ↦ W_perp.orthogonalProjectionOnto.comp ((ρ g).comp W_perp.subtypeL) by
      funext g; ext v
      change ((ρ_perp g v : W_perp) : W) = (W_perp.orthogonalProjectionOnto (ρ g (v : W)) : W)
      rw [← hsmul_eq g (v : W)]
      exact (congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
        ⟨g • (v : W),
          PaperLib.Manifold.smul_mem_fixedSubspace_orthogonal hnormW g v.property⟩)).symm]
    exact (ContinuousLinearMap.compL ℝ W_perp W W_perp
      W_perp.orthogonalProjectionOnto).continuous.comp
      ((ContinuousLinearMap.compL ℝ W_perp W W).flip W_perp.subtypeL |>.continuous.comp hρ_cont)
  obtain ⟨actS, csS, hactS, hmanS, hT2S, hCompS, hSecS, hsmulS⟩ :=
    PaperLib.Manifold.exists_smooth_orthogonal_sphere_action.{u, v, 0}
      (dK := dK) hdim_perp ρ_perp hρ_perp_cont fun g v ↦ hnormW g (v : W)
  let _ := actS; let _ := csS
  have _ := hmanS; have _ := hT2S; have _ := hCompS; have _ := hSecS; have _ := hsmulS
  have hactS_val : ∀ (g : K) (v : ULift.{v} (Metric.sphere (0 : W_perp) 1)),
      ((g • v).down.val : W) = g • (v.down.val : W) := fun g v ↦ congrArg Subtype.val (hactS g v)
  let πSu := Quotient.mk (MulAction.orbitRel K (ULift.{v} (Metric.sphere (0 : W_perp) 1)))
  let toSuQ : @MulAction.orbitRel.Quotient K (Metric.sphere (0 : W_perp) 1) _
      (PaperLib.Manifold.orthogonalSphereMulAction hnormW) →
      MulAction.orbitRel.Quotient K (ULift.{v} (Metric.sphere (0 : W_perp) 1)) :=
    Quotient.lift (fun u ↦ πSu (ULift.up u)) fun _ u₂ ⟨g, hg⟩ ↦
      Quotient.sound ⟨g, ULift.ext (Subtype.ext (Subtype.ext (by
        rw [hactS_val g (ULift.up u₂)]
        exact congrArg (fun a : Metric.sphere (0 : W_perp) 1 ↦ (a.val : W)) hg)))⟩
  let Fhat : StdSimplex ℝ (Fin (m + 1)) × Set.Ioc (0 : ℝ) δ →
      MulAction.orbitRel.Quotient K (ULift.{v} (Metric.sphere (0 : W_perp) 1)) :=
    fun q ↦ toSuQ (decomp.unitDir ⟨qB q, hrad_pos q⟩)
  have hFhat_cont : Continuous Fhat :=
    (continuous_quot_lift _ (continuous_quotient_mk'.comp continuous_uliftUp)).comp
      (decomp.continuous_unitDir.comp (Continuous.subtype_mk (hqB_cone_cont.comp
        (Continuous.subtype_mk (Continuous.subtype_mk (continuous_simplexInterp.comp
          ((continuous_const.prodMk ((continuous_faceIncl hp).comp continuous_fst)).prodMk
            (Continuous.subtype_mk (continuous_subtypeVal.comp continuous_snd) _))) _) _)) _))
  have hFhat_unit : ∀ q (w : B), Quotient.mk (MulAction.orbitRel K B) w = qB q →
      ∃ hne : ‖W_perp.orthogonalProjectionOnto (w : W)‖ ≠ 0, Fhat q = πSu (ULift.up
        ⟨‖W_perp.orthogonalProjectionOnto (w : W)‖⁻¹ • W_perp.orthogonalProjectionOnto (w : W),
          PaperLib.Manifold.inv_norm_smul_mem_sphere hne⟩) := fun q w hw ↦ by
    have hw_rad : 0 < decomp.radialNorm (Quotient.mk (MulAction.orbitRel K B) w) :=
      hw.symm ▸ hrad_pos q
    refine ⟨by have h1 := hw_rad; rw [decomp.radialNorm_mk] at h1; exact h1.ne', ?_⟩
    dsimp only [Fhat]
    rw [show (⟨qB q, hrad_pos q⟩ : {x // 0 < decomp.radialNorm x}) =
      ⟨Quotient.mk (MulAction.orbitRel K B) w, hw_rad⟩ from Subtype.ext hw.symm,
      decomp.unitDir_mk w hw_rad]; rfl
  have hFhat_stab : ∀ b u (v : ULift.{v} (Metric.sphere (0 : W_perp) 1)), πSu v = Fhat (b, u) →
      ∀ b' u', maxSupportIndex b = maxSupportIndex b' → ∀ w' : B,
        Quotient.mk (MulAction.orbitRel K B) w' = qB (b', u') →
        Subgroup.IsConjugate ((MulAction.stabilizer K v).map K.subtype)
          ((MulAction.stabilizer K (w' : W)).map K.subtype) := by
    intro b u v hv b' u' hmsi w' hw'
    obtain ⟨w, hw⟩ := Quotient.exists_rep (qB (b, u))
    obtain ⟨hne, hFhat_eq⟩ := hFhat_unit (b, u) w hw
    let uw : Metric.sphere (0 : W_perp) 1 :=
      ⟨‖W_perp.orthogonalProjectionOnto (w : W)‖⁻¹ • W_perp.orthogonalProjectionOnto (w : W),
        PaperLib.Manifold.inv_norm_smul_mem_sphere hne⟩
    obtain ⟨k₀, hk₀⟩ := Quotient.exact (hv.trans hFhat_eq)
    have hstab_uw :
        MulAction.stabilizer K (ULift.up uw : ULift.{v} (Metric.sphere (0 : W_perp) 1)) =
          MulAction.stabilizer K (w : W) := by
      rw [← decomp.stabilizer_unitDir_eq w hne]; ext g
      change (g • (ULift.up uw : ULift.{v} (Metric.sphere (0 : W_perp) 1)) = ULift.up uw) ↔
        (@SMul.smul K _ (PaperLib.Manifold.orthogonalSphereMulAction hnormW).toSMul g uw = uw)
      refine ⟨fun h ↦ Subtype.ext (Subtype.ext (by
        have h1 := congrArg (fun a : ULift.{v} (Metric.sphere (0 : W_perp) 1) ↦ (a.down.val : W)) h
        rwa [hactS_val] at h1)),
        fun h ↦ ULift.ext (Subtype.ext (Subtype.ext (by
          rw [hactS_val]
          exact congrArg (fun a : Metric.sphere (0 : W_perp) 1 ↦ (a.val : W)) h)))⟩
    have hstab_v : Subgroup.IsConjugate ((MulAction.stabilizer K v).map K.subtype)
        ((MulAction.stabilizer K (w : W)).map K.subtype) := by
      rw [← (hk₀ : k₀ • ULift.up uw = v), MulAction.stabilizer_smul_eq, hstab_uw]
      refine ⟨(k₀⁻¹ : G), ?_⟩; ext g; constructor
      · rintro ⟨_, ⟨_, ⟨b₁, hb₁, rfl⟩, rfl⟩, rfl⟩
        exact ⟨b₁, hb₁, by simp [MulAut.conj_apply]; group⟩
      · rintro ⟨b₁, hb₁, rfl⟩
        exact ⟨(MulAut.conj k₀ b₁ : G), ⟨MulAut.conj k₀ b₁, ⟨b₁, hb₁, rfl⟩, rfl⟩,
          by simp [MulAut.conj_apply]; group⟩
    have hmsi_cd :
        maxSupportIndex (toCD (b, u)).val.val = maxSupportIndex (toCD (b', u')).val.val := by
      change maxSupportIndex (simplexInterp (StdSimplex.single 0) (faceIncl hp b) _) =
        maxSupportIndex (simplexInterp (StdSimplex.single 0) (faceIncl hp b') _)
      rw [maxSupportIndex_simplexInterp_faceIncl hp b u.property.1,
        maxSupportIndex_simplexInterp_faceIncl hp b' u'.property.1, hmsi]
    exact Subgroup.isConjugate_trans hstab_v (hqB_sameG _ _ hmsi_cd w w' hw hw')
  have hFhat_const_u : ∀ b u, HasSameOrbitType K (Fhat (b, u)) (Fhat (b, ⟨δ, hδ, le_rfl⟩)) := by
    intro b u
    have _ : PreconnectedSpace (Set.Ioc (0 : ℝ) δ) := Subtype.preconnectedSpace isPreconnected_Ioc
    obtain ⟨w₀, hw₀⟩ := Quotient.exists_rep (qB (b, ⟨δ, hδ, le_rfl⟩))
    obtain ⟨v₁, hv₁⟩ := Quotient.exists_rep (Fhat (b, u))
    obtain ⟨v₂, hv₂⟩ := Quotient.exists_rep (Fhat (b, ⟨δ, hδ, le_rfl⟩))
    rw [← hv₁, ← hv₂, hasSameOrbitType_mk_iff]
    exact PaperLib.Manifold.isConjugate_stabilizer_of_isPreconnected_slice_orbitType
      (dK := dK) (n := r) (A := (fun s : Set.Ioc (0 : ℝ) δ ↦ Fhat (b, s)) '' Set.univ) hG_lie
      hK_closed (fun v ⟨s, _, hs⟩ ↦ hFhat_stab b s v hs.symm b ⟨δ, hδ, le_rfl⟩ rfl w₀ hw₀)
      (isPreconnected_univ.image _
        (hFhat_cont.comp (continuous_const.prodMk continuous_id)).continuousOn)
      ⟨⟨δ, hδ, le_rfl⟩, trivial, hv₂.symm⟩ ⟨u, trivial, hv₁.symm⟩
  let fhat_δ : StdSimplex ℝ (Fin (m + 1)) →
      MulAction.orbitRel.Quotient K (ULift.{v} (Metric.sphere (0 : W_perp) 1)) :=
    fun b ↦ Fhat (b, ⟨δ, hδ, le_rfl⟩)
  have hfhat_δ_cont : Continuous fhat_δ := hFhat_cont.comp (continuous_id.prodMk continuous_const)
  have hfhat_δ_const : ∀ b₁ b₂, maxSupportIndex b₁ = maxSupportIndex b₂ →
      HasSameOrbitType K (fhat_δ b₁) (fhat_δ b₂) := fun b₁ b₂ hmsi ↦ by
    obtain ⟨w₀, hw₀⟩ := Quotient.exists_rep (qB (b₁, ⟨δ, hδ, le_rfl⟩))
    obtain ⟨v₁, hv₁⟩ := Quotient.exists_rep (fhat_δ b₁)
    obtain ⟨v₂, hv₂⟩ := Quotient.exists_rep (fhat_δ b₂)
    rw [← hv₁, ← hv₂, hasSameOrbitType_mk_iff]
    exact PaperLib.Manifold.isConjugate_stabilizer_of_isPreconnected_slice_orbitType
      (dK := dK) (n := r)
      (A := fhat_δ '' {b : StdSimplex ℝ (Fin (m + 1)) | maxSupportIndex b = maxSupportIndex b₁})
      hG_lie hK_closed
      (fun v ⟨b, hb, hbv⟩ ↦ hFhat_stab b ⟨δ, hδ, le_rfl⟩ v hbv.symm b₁ ⟨δ, hδ, le_rfl⟩ hb w₀ hw₀)
      ((isPreconnected_stratum (maxSupportIndex b₁)).image fhat_δ hfhat_δ_cont.continuousOn)
      ⟨b₂, hmsi.symm, hv₂.symm⟩ ⟨b₁, rfl, hv₁.symm⟩
  obtain ⟨f_δ_tilde, Kfam, hf_δ_cont, hf_δ_lift, hKfam_closed, hKfam_anti, hf_δ_stab⟩ :=
    hIH K dK r (ULift.{v} (Metric.sphere (0 : W_perp) 1)) fhat_δ hfhat_δ_cont hfhat_δ_const
      (fun _ _ hle _ _ hv₁ hv₂ ↦ subconjugate_of_monotone_limit (dK := dK) (r := r)
        fhat_δ hfhat_δ_cont hfhat_δ_const hle hv₁ hv₂)
  obtain ⟨F_sph, hF_sph_cont, _, hF_sph_lift, hF_sph_stab⟩ :=
    exists_halfOpen_interval_section_lift (d := dK) (n := r) hδ f_δ_tilde hf_δ_cont Fhat hFhat_cont
      (fun b ↦ (hf_δ_lift b).symm) hFhat_const_u
  have hqB_eq : ∀ (t : ConeDelta) (hu : 0 < (uCone t.val : ℝ)),
      qB_cone t = qB (bCone hp t.val hu, ⟨(uCone t.val : ℝ), hu, t.property⟩) := fun t hu ↦
    congrArg qB_cone (Subtype.ext (Subtype.ext (simplexInterp_bCone_eq hp t.val hu).symm))
  let a_cone : ConeDelta → W_fix := fun t ↦ decomp.fixedProj (qB_cone t)
  let r_cone : ConeDelta → ℝ := fun t ↦ decomp.radialNorm (qB_cone t)
  let v_cone_val : ConeDelta → W := fun t ↦
    if hu : 0 < (uCone t.val : ℝ) then (a_cone t : W) + r_cone t •
      ((F_sph (bCone hp t.val hu, ⟨(uCone t.val : ℝ), hu, t.property⟩)).down.val : W) else 0
  have hv_mem : ∀ t : ConeDelta, v_cone_val t ∈ Metric.ball (0 : W) ε := fun t ↦ by
    dsimp only [v_cone_val]; split_ifs with hu
    · rw [Metric.mem_ball, dist_zero_right]
      let v : W_perp :=
        (F_sph (bCone hp t.val hu, ⟨(uCone t.val : ℝ), hu, t.property⟩)).down.val
      have hv_norm : ‖(v : W)‖ = 1 :=
        mem_sphere_zero_iff_norm.mp
          (F_sph (bCone hp t.val hu, ⟨(uCone t.val : ℝ), hu, t.property⟩)).down.property
      have horth : inner ℝ (a_cone t : W) (r_cone t • (v : W)) = 0 := by
        rw [inner_smul_right,
          Submodule.inner_right_of_mem_orthogonal (a_cone t).property v.property, mul_zero]
      have hsq : ‖(a_cone t : W) + r_cone t • (v : W)‖ ^ 2 < ε ^ 2 := by
        rw [norm_add_sq_real, horth, norm_smul, Real.norm_eq_abs, hv_norm, mul_one, sq_abs]
        simpa only [mul_zero, add_zero] using decomp.norm_sq_add_radialNorm_sq_lt (qB_cone t)
      nlinarith [norm_nonneg ((a_cone t : W) + r_cone t • (v : W))]
    · exact Metric.mem_ball_self hε
  let v_cone : ConeDelta → B := fun t ↦ ⟨v_cone_val t, hv_mem t⟩
  have hv_cone_zero : ∀ {t : ConeDelta}, ¬ (0 < (uCone t.val : ℝ)) → v_cone_val t = 0 :=
    fun hu ↦ by dsimp only [v_cone_val]; simp only [hu, ↓reduceDIte]
  have hv_cone_cont : Continuous v_cone := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun t₀ ↦ ?_) _
    by_cases hu₀ : 0 < (uCone t₀.val : ℝ)
    · let O : Set ConeDelta := {t | 0 < (uCone t.val : ℝ)}
      have hmapO : Continuous fun t : O ↦ (a_cone t.val : W) + r_cone t.val •
          ((F_sph (bCone hp t.val.val t.property,
            ⟨(uCone t.val.val : ℝ), t.property, t.val.property⟩)).down.val : W) :=
        (continuous_subtypeVal.comp ((decomp.continuous_fixedProj.comp hqB_cone_cont).comp
          continuous_subtypeVal)).add
          (((decomp.continuous_radialNorm.comp hqB_cone_cont).comp continuous_subtypeVal).smul
            (continuous_subtypeVal.comp (continuous_subtypeVal.comp (continuous_uliftDown.comp
              (hF_sph_cont.comp ((continuous_bCone_comp hp (fun t : O ↦ t.val.val)
                (continuous_subtypeVal.comp continuous_subtypeVal) fun t ↦ t.property).prodMk
                (Continuous.subtype_mk (continuous_subtypeVal.comp (continuous_uCone.comp
                  (continuous_subtypeVal.comp continuous_subtypeVal))) _)))))))
      exact (continuousOn_iff_continuous_domRestrict.mpr (hmapO.congr fun t ↦ by
        change _ = v_cone_val t.val; dsimp only [v_cone_val]
        split_ifs with h; exacts [rfl, absurd t.property h])).continuousAt
        ((isOpen_lt continuous_const
          (continuous_subtypeVal.comp (continuous_uCone.comp continuous_subtypeVal))).mem_nhds hu₀)
    · have hqB_t₀ := hqB_zero t₀ (le_antisymm (le_of_not_gt hu₀) (uCone t₀.val).property.1)
      have ha₀ : (a_cone t₀ : W) = 0 := by
        change (decomp.fixedProj (qB_cone t₀) : W) = 0; rw [hqB_t₀, decomp.fixedProj_mk]; simp
      have hr₀ : r_cone t₀ = 0 := by
        change decomp.radialNorm (qB_cone t₀) = 0; rw [hqB_t₀, decomp.radialNorm_mk]; simp
      rw [ContinuousAt, hv_cone_zero hu₀, tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun t ↦ ‖(a_cone t : W)‖ + r_cone t) (fun _ ↦ norm_nonneg _)
        (fun t ↦ by
          dsimp only [v_cone_val]; split_ifs with h
          · let u := F_sph (bCone hp t.val h, ⟨(uCone t.val : ℝ), h, t.property⟩)
            have h1 : ‖(u.down.val : W)‖ = 1 := mem_sphere_zero_iff_norm.mp u.down.property
            refine (norm_add_le _ _).trans_eq ?_
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (decomp.radialNorm_nonneg _),
              h1, mul_one]
          · rw [norm_zero]; exact add_nonneg (norm_nonneg _) (decomp.radialNorm_nonneg _)) ?_
      have hc : Continuous fun t : ConeDelta ↦ ‖(a_cone t : W)‖ + r_cone t :=
        (continuous_norm.comp (continuous_subtypeVal.comp
          (decomp.continuous_fixedProj.comp hqB_cone_cont))).add
          (decomp.continuous_radialNorm.comp hqB_cone_cont)
      simpa [ha₀, hr₀] using (hc.continuousAt (x := t₀)).tendsto
  refine ⟨v_cone, Kfam, hv_cone_cont, hKfam_closed, hKfam_anti, fun t ↦ ?_, fun t hu ↦ ?_,
    fun t hu ↦ hv_cone_zero (by linarith)⟩
  · by_cases hu : 0 < (uCone t.val : ℝ)
    · obtain ⟨w, hw⟩ := Quotient.exists_rep (qB_cone t)
      obtain ⟨hne, hFhat_eq⟩ := hFhat_unit _ w (hw.trans (hqB_eq t hu))
      obtain ⟨k₀, hk₀⟩ := Quotient.exact
        ((hF_sph_lift (bCone hp t.val hu) ⟨(uCone t.val : ℝ), hu, t.property⟩).trans hFhat_eq)
      have hkw_eq : (k₀ • w : B) = v_cone t := by
        apply Subtype.ext
        change k₀ • (w : W) = v_cone_val t; dsimp only [v_cone_val]; simp only [hu, ↓reduceDIte]
        have hdecomp := (Submodule.starProjection_add_starProjection_orthogonal (K := W_fix)
          (w : W)).symm
        simp only [Submodule.starProjection_apply] at hdecomp
        have ha_eq : (a_cone t : W) = (W_fix.orthogonalProjectionOnto (w : W) : W) := by
          change (decomp.fixedProj (qB_cone t) : W) = _; rw [← hw, decomp.fixedProj_mk]
        have hr_eq : r_cone t = ‖W_perp.orthogonalProjectionOnto (w : W)‖ := by
          change decomp.radialNorm (qB_cone t) = _; rw [← hw, decomp.radialNorm_mk]
        have huw_eq : k₀ • (‖W_perp.orthogonalProjectionOnto (w : W)‖⁻¹ •
            (W_perp.orthogonalProjectionOnto (w : W) : W)) =
            ((F_sph (bCone hp t.val hu, ⟨(uCone t.val : ℝ), hu, t.property⟩)).down.val : W) := by
          have h1 :=
            congrArg (fun a : ULift.{v} (Metric.sphere (0 : W_perp) 1) ↦ (a.down.val : W)) hk₀
          rwa [hactS_val] at h1
        rw [ha_eq, hr_eq, ← huw_eq]; conv_lhs => rw [hdecomp]
        rw [smul_add, (W_fix.orthogonalProjectionOnto (w : W)).property k₀]; congr 1
        rw [smul_comm, ← mul_smul, mul_inv_cancel₀ hne, one_smul]
      rw [← hkw_eq, ← hw]; exact Quotient.sound ⟨k₀, rfl⟩
    · rw [hqB_zero t (le_antisymm (le_of_not_gt hu) (uCone t.val).property.1)]
      congr 1; exact Subtype.ext (hv_cone_zero hu)
  · let v := F_sph (bCone hp t.val hu, ⟨(uCone t.val : ℝ), hu, t.property⟩)
    rw [← ((hF_sph_stab _ _).trans (hf_δ_stab _) : MulAction.stabilizer K v = _)]
    have hr_pos : 0 < r_cone t := by
      change 0 < decomp.radialNorm (qB_cone t); rw [hqB_eq t hu]; exact hrad_pos _
    ext g; simp only [MulAction.mem_stabilizer_iff]
    have hv_eq : (v_cone t : W) = (a_cone t : W) + r_cone t • (v.down.val : W) := by
      change v_cone_val t = _; dsimp only [v_cone_val]; simp only [hu, ↓reduceDIte]; rfl
    rw [hv_eq, smul_add, (a_cone t).property g, add_right_inj, smul_comm,
      smul_right_inj hr_pos.ne']
    exact ⟨fun h ↦ ULift.ext (Subtype.ext (Subtype.ext (by rw [hactS_val]; exact h))), fun h ↦ by
      have h1 := congrArg (fun a : ULift.{v} (Metric.sphere (0 : W_perp) 1) ↦ (a.down.val : W)) h
      rwa [hactS_val] at h1⟩

private lemma exists_cone_lift_of_subdim
    {G : Type u} [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G]
    {d n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {M : Type v} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [MulAction G M] [ContMDiffSMul (𝓡 d) (𝓡 n) ∞ G M]
    {k : ℕ} {p : Fin (k + 1)} (hp : p.val < k)
    (f : StdSimplex ℝ (Fin (k + 1)) → MulAction.orbitRel.Quotient G M) (hf_cont : Continuous f)
    (hf_const : ∀ t₁ t₂ : StdSimplex ℝ (Fin (k + 1)),
      maxSupportIndex t₁ = maxSupportIndex t₂ → HasSameOrbitType G (f t₁) (f t₂))
    (hf_strict : ∀ i : Fin (k + 1), p < i →
      ¬ HasSameOrbitType G (f (StdSimplex.single i)) (f (StdSimplex.single 0)))
    (hIH : HasMonotoneLift.{u, v} (k - p.val - 1)) :
    ∃ (s_cone : ConeSet p → M) (H : Fin (k + 1) → Subgroup G),
      Continuous s_cone ∧ (∀ i, IsClosed (H i : Set G)) ∧ Antitone H ∧
      (∀ i : Fin (k + 1), i ≤ p → H i = H 0) ∧
      (∀ t : ConeSet p, Quotient.mk (MulAction.orbitRel G M) (s_cone t) = f t.val) ∧
      (∀ t : ConeSet p, MulAction.stabilizer G (s_cone t) = H (maxSupportIndex t.val)) := by
  classical
  have _ : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := 𝓡 d) (I' := 𝓡 n) ∞
  have _ : SecondCountableTopology M :=
    PaperLib.Manifold.secondCountableTopology_of_compact_chartedSpace_euclidean (n := n)
  let πM := Quotient.mk (MulAction.orbitRel G M)
  obtain ⟨x₀, hx₀⟩ := Quotient.exists_rep (f (StdSimplex.single 0))
  obtain ⟨g_met, hinv⟩ :=
    _root_.Manifold.exists_invariant_contMDiffRiemannianMetric (𝓡 d) (𝓡 n) G M
  let _ : Bundle.RiemannianBundle (fun y : M ↦ TangentSpace (𝓡 n) y) := ⟨g_met.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun y : M ↦ TangentSpace (𝓡 n) y) := Bundle.instIsContMDiffRiemannianBundle g_met
  obtain ⟨ε, hε, _, hopen_swept, hexp_cont, htube_iff⟩ :=
    _root_.Manifold.exists_riemannian_slice_ball (𝓡 d) (𝓡 n) G hinv x₀
  let G₀ : Subgroup G := MulAction.stabilizer G x₀
  have hG₀_closed : IsClosed (G₀ : Set G) := by
    rw [show (G₀ : Set G) = (fun g : G ↦ g • x₀) ⁻¹' {x₀} by
      ext g; exact MulAction.mem_stabilizer_iff]
    exact isClosed_singleton.preimage (continuous_id.smul continuous_const)
  have _ : CompactSpace G₀ := isCompact_iff_compactSpace.mp hG₀_closed.isCompact
  obtain ⟨dK, csK, hLieK, _⟩ :=
    PaperLib.Manifold.exists_smooth_closedSubgroup (d := d) G₀ hG₀_closed
  let _ := csK; have _ : LieGroup (𝓡 dK) ∞ G₀ := hLieK
  let W := (_root_.Manifold.orbitTangentSubspace (𝓡 d) (𝓡 n) G x₀)ᗮ
  let ρ : G₀ →* (W →L[ℝ] W) :=
    (_root_.Manifold.orthogonalSubrepresentation (𝓡 d) (𝓡 n) G x₀ hinv).toMonoidHom
  have hρ_cont : Continuous ρ :=
    _root_.Manifold.continuous_orthogonalSubrepresentation (𝓡 d) (𝓡 n) G x₀ hinv
  let _ : DistribMulAction G₀ W :=
    { smul := fun g w ↦ ρ g w, one_smul := fun w ↦ by change ρ 1 w = w; simp
      mul_smul := fun g₁ g₂ w ↦ by change ρ (g₁ * g₂) w = ρ g₁ (ρ g₂ w); simp
      smul_zero := fun g ↦ map_zero (ρ g), smul_add := fun g u v ↦ map_add (ρ g) u v }
  have _ : SMulCommClass ℝ G₀ W := ⟨fun r g w ↦ (map_smul (ρ g) r w).symm⟩
  have _ : ContinuousConstSMul G₀ W := ⟨fun g ↦ (ρ g).continuous⟩
  have hnormW : ∀ (g : G₀) (w : W), ‖g • w‖ = ‖w‖ :=
    _root_.Manifold.norm_orthogonalSubrepresentation_apply (𝓡 d) (𝓡 n) G x₀ hinv
  let B := Metric.ball (0 : W) ε
  let _ : MulAction G₀ B := PaperLib.Manifold.ballMulAction hnormW ε
  let expW : B → M := fun v ↦
    TauCeti.Manifold.riemannianExp (𝓡 n) M x₀ ((v : W) : TangentSpace (𝓡 n) x₀)
  let V : Set M := Set.range (fun p : G × B ↦ p.1 • expW p.2)
  have hopen_swept' : IsOpenMap (fun p : G × B ↦ p.1 • expW p.2) := by
    convert hopen_swept using 1; ext p; exact (_root_.Manifold.sweptExpSliceMap_apply ..).symm
  have hV_open : IsOpen V := by
    dsimp only [V]; rw [← Set.image_univ]; exact hopen_swept' Set.univ isOpen_univ
  have hx₀_V : x₀ ∈ V := ⟨(1, ⟨0, Metric.mem_ball_self hε⟩), by
    simp [expW, TauCeti.Manifold.riemannianExp_zero]⟩
  obtain ⟨ψ, hψ_mk⟩ := sliceTubeOrbitHomeomorph hnormW expW hexp_cont hopen_swept' htube_iff
  obtain ⟨δ, hδ, hδ_le, htube_cone⟩ := exists_tube_radius_on_cone f hf_cont (faceIncl hp)
    (continuous_faceIncl hp) (MulAction.isOpenQuotientMap_quotientMk.isOpenMap V hV_open)
    (hx₀ ▸ ⟨x₀, hx₀_V, rfl⟩)
  have hstab_expW : ∀ w : B,
      MulAction.stabilizer G (expW w) = (MulAction.stabilizer G₀ (w : W)).map G₀.subtype := by
    intro w; ext g; simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_map]; rw [htube_iff g w w]
    exact ⟨fun ⟨hg, hρw⟩ ↦ ⟨⟨g, hg⟩, hρw, rfl⟩,
      fun ⟨⟨g', hg'⟩, hρw, heq⟩ ↦ by subst heq; exact ⟨hg', hρw⟩⟩
  have hf_coneDelta :
      ∀ t : {t : ConeSet p // (uCone t : ℝ) ≤ δ}, f t.val.val ∈ πM '' V := fun t ↦ by
    by_cases hu : 0 < (uCone t.val : ℝ)
    · rw [← simplexInterp_bCone_eq hp t.val hu]
      exact htube_cone (bCone hp t.val hu) (uCone t.val) t.property
    · rw [eq_single_zero_of_uCone_eq_zero
        (le_antisymm (le_of_not_gt hu) (uCone t.val).property.1), ← hx₀]
      exact ⟨x₀, hx₀_V, rfl⟩
  let qB_cone : {t : ConeSet p // (uCone t : ℝ) ≤ δ} → MulAction.orbitRel.Quotient G₀ B :=
    fun t ↦ ψ.symm ⟨f t.val.val, hf_coneDelta t⟩
  have hπ_of_eq : ∀ t (w : B), Quotient.mk (MulAction.orbitRel G₀ B) w = qB_cone t →
      πM (expW w) = f t.val.val := fun t w hw ↦ by
    change Quotient.mk (MulAction.orbitRel G M) (expW w) = _
    rw [← hψ_mk w, hw]; exact congrArg Subtype.val (ψ.apply_symm_apply _)
  have hmsi_cone : ∀ (t : ConeSet p) (hu : 0 < (uCone t : ℝ)),
      maxSupportIndex t.val = shiftIdx hp (maxSupportIndex (bCone hp t hu)) := fun t hu ↦ by
    conv_lhs => rw [← simplexInterp_bCone_eq hp t hu]
    exact maxSupportIndex_simplexInterp_faceIncl hp (bCone hp t hu) hu
  obtain ⟨v_cone, Kfam, hv_cone_cont, hKfam_closed, hKfam_anti, hv_cone_lift, hv_cone_stab,
      hv_cone_zero⟩ :=
    exists_slice_ball_cone_lift.{u, v} ⟨inferInstance, d, inferInstance,
        show LieGroup (𝓡 d) ∞ G from inferInstance⟩
      hG₀_closed (dK := dK) ρ hρ_cont (fun _ _ ↦ rfl) hnormW hε hp hδ hδ_le qB_cone
      (ψ.symm.continuous.comp (Continuous.subtype_mk
        (hf_cont.comp (continuous_subtypeVal.comp continuous_subtypeVal)) _))
      ⟨fun t hu0 ↦ by
        apply ψ.injective; apply Subtype.ext
        have h1 : (ψ (qB_cone t)).val = f t.val.val := congrArg Subtype.val (ψ.apply_symm_apply _)
        have h2 : f t.val.val = Quotient.mk (MulAction.orbitRel G M)
            (expW ⟨0, Metric.mem_ball_self hε⟩) := by
          rw [eq_single_zero_of_uCone_eq_zero hu0, ← hx₀]
          exact congrArg (Quotient.mk _) (TauCeti.Manifold.riemannianExp_zero (I := 𝓡 n) x₀).symm
        exact h1.trans (h2.trans (hψ_mk ⟨0, Metric.mem_ball_self hε⟩).symm),
      fun t hu w hw htop ↦ by
        have hstab_w : MulAction.stabilizer G (expW w) = G₀ := by
          rw [hstab_expW w, htop]; ext g; simp
        have hsame_t : HasSameOrbitType G (f t.val.val) (f (StdSimplex.single 0)) := by
          rw [← hπ_of_eq t w hw, ← hx₀, hasSameOrbitType_mk_iff, hstab_w]
          exact Subgroup.isConjugate_refl G₀
        exact hf_strict (shiftIdx hp (maxSupportIndex (bCone hp t.val hu)))
          (by change p.val < p.val + 1 + _; omega) (hasSameOrbitType_trans
            (hf_const _ _ ((maxSupportIndex_single _).trans (hmsi_cone t.val hu).symm)) hsame_t),
      fun t₁ t₂ hmsi w₁ w₂ hw₁ hw₂ ↦ by
        rw [← hstab_expW w₁, ← hstab_expW w₂, ← hasSameOrbitType_mk_iff]
        change HasSameOrbitType G (πM (expW w₁)) (πM (expW w₂))
        rw [hπ_of_eq t₁ w₁ hw₁, hπ_of_eq t₂ w₂ hw₂]; exact hf_const t₁.val.val t₂.val.val hmsi⟩ hIH
  let H : Fin (k + 1) → Subgroup G := fun i ↦
    if h : p.val + 1 ≤ i.val then (Kfam ⟨i.val - (p.val + 1), by omega⟩).map G₀.subtype else G₀
  have hH_shift : ∀ j : Fin (k - p.val - 1 + 1), H (shiftIdx hp j) = (Kfam j).map G₀.subtype :=
    fun j ↦ by
      have hge : p.val + 1 ≤ (shiftIdx hp j).val := by simp [shiftIdx]
      dsimp only [H]; simp only [hge, ↓reduceDIte]; congr 2; ext; dsimp [shiftIdx]; omega
  obtain ⟨s_cone, hs_cone_cont, hs_cone_lift, hs_cone_stab⟩ :=
    extend_coneDelta_to_cone (d := d) (n := n) hp f hf_cont hf_const hδ hδ_le H
      (fun t ↦ expW (v_cone t)) (hexp_cont.comp hv_cone_cont)
      (fun t ↦ hπ_of_eq t (v_cone t) (hv_cone_lift t)) (fun t ↦ by
        by_cases hu : 0 < (uCone t.val : ℝ)
        · rw [hmsi_cone t.val hu, hH_shift, hstab_expW (v_cone t), hv_cone_stab t hu]
        · have hu0 : (uCone t.val : ℝ) = 0 :=
            le_antisymm (le_of_not_gt hu) (uCone t.val).property.1
          have hs0 : expW (v_cone t) = x₀ := by
            dsimp only [expW]; rw [hv_cone_zero t hu0, ZeroMemClass.coe_zero]
            exact TauCeti.Manifold.riemannianExp_zero x₀
          rw [hs0, eq_single_zero_of_uCone_eq_zero hu0, maxSupportIndex_single]
          have hnot0 : ¬ (p.val + 1 ≤ (0 : Fin (k + 1)).val) := by simp
          dsimp only [H]; simp only [hnot0, ↓reduceDIte]; rfl)
  refine ⟨s_cone, H, hs_cone_cont, fun i ↦ by
      dsimp only [H]; split_ifs
      · exact (((hKfam_closed _).isCompact).image continuous_subtypeVal).isClosed
      · exact hG₀_closed,
    fun i₁ i₂ hle ↦ by
      dsimp only [H]; split_ifs with h2 h1
      · exact Subgroup.map_mono (hKfam_anti
          (by change i₁.val - (p.val + 1) ≤ i₂.val - (p.val + 1); omega))
      · rintro g ⟨a, -, rfl⟩; exact a.property
      · exfalso; have : i₁.val ≤ i₂.val := hle; omega
      · exact le_rfl,
    fun i hi ↦ by
      have h1 : ¬ (p.val + 1 ≤ i.val) := by change i.val ≤ p.val at hi; omega
      have h0 : ¬ (p.val + 1 ≤ (0 : Fin (k + 1)).val) := by simp
      dsimp only [H]; simp only [h1, h0, ↓reduceDIte], hs_cone_lift, hs_cone_stab⟩

/-! ### 7. Main monotone-orbit-type simplex lifting theorem -/

/-- **Monotone-orbit-type simplex lifting theorem.** Any continuous map `f : Δ^k → M / G` from the
standard `k`-simplex into the orbit space of a smooth action of a compact finite-dimensional real
Lie group `G` on a compact Hausdorff boundaryless smooth manifold `M` whose orbit type depends only
on `maxSupportIndex t` and is antitone (with respect to subconjugacy) in `maxSupportIndex t` admits
a continuous section `s : Δ^k → M` and an antitone chain of closed subgroups `H 0 ≥ ... ≥ H k` of
`G` with `MulAction.stabilizer G (s t) = H (maxSupportIndex t)` for every `t`. -/
theorem exists_monotone_simplex_lift
    {G : Type u} [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G]
    {d n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {M : Type v} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [MulAction G M] [ContMDiffSMul (𝓡 d) (𝓡 n) ∞ G M]
    {k : ℕ} (f : StdSimplex ℝ (Fin (k + 1)) → MulAction.orbitRel.Quotient G M)
    (hf_cont : Continuous f)
    (hf_const : ∀ t₁ t₂ : StdSimplex ℝ (Fin (k + 1)),
      maxSupportIndex t₁ = maxSupportIndex t₂ → HasSameOrbitType G (f t₁) (f t₂))
    (hf_mono : ∀ (t₁ t₂ : StdSimplex ℝ (Fin (k + 1))),
      maxSupportIndex t₁ ≤ maxSupportIndex t₂ →
      ∀ (x₁ x₂ : M),
        Quotient.mk (MulAction.orbitRel G M) x₁ = f t₁ →
        Quotient.mk (MulAction.orbitRel G M) x₂ = f t₂ →
        Subgroup.IsSubconjugate (MulAction.stabilizer G x₂) (MulAction.stabilizer G x₁)) :
    ∃ (s : StdSimplex ℝ (Fin (k + 1)) → M) (H : Fin (k + 1) → Subgroup G),
      Continuous s ∧
      (∀ t, Quotient.mk (MulAction.orbitRel G M) (s t) = f t) ∧
      (∀ i, IsClosed (H i : Set G)) ∧
      Antitone H ∧
      (∀ t, MulAction.stabilizer G (s t) = H (maxSupportIndex t)) := by
  induction k using Nat.strong_induction_on generalizing G d n M with
  | ind k ih =>
    classical
    have _ : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := 𝓡 d) (I' := 𝓡 n) ∞
    have _ := stdSimplex_secondCountable k; have _ := stdSimplex_metrizable k
    have hstab_closed : ∀ x : M, IsClosed ((MulAction.stabilizer G x : Subgroup G) : Set G) :=
      fun x ↦ by
        rw [show ((MulAction.stabilizer G x : Subgroup G) : Set G) =
          (fun g : G ↦ g • x) ⁻¹' {x} by ext g; exact MulAction.mem_stabilizer_iff]
        exact isClosed_singleton.preimage (continuous_id.smul continuous_const)
    let S_eq : Finset (Fin (k + 1)) := Finset.univ.filter fun i : Fin (k + 1) ↦
      HasSameOrbitType G (f (StdSimplex.single i)) (f (StdSimplex.single 0))
    have hS_ne : S_eq.Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hasSameOrbitType_refl _⟩⟩
    let p : Fin (k + 1) := S_eq.max' hS_ne
    have hp_mem : HasSameOrbitType G (f (StdSimplex.single p)) (f (StdSimplex.single 0)) :=
      (Finset.mem_filter.mp (Finset.max'_mem S_eq hS_ne)).2
    have hsame_iff : ∀ i : Fin (k + 1),
        HasSameOrbitType G (f (StdSimplex.single i)) (f (StdSimplex.single 0)) ↔ i ≤ p := fun i ↦
      ⟨fun hi ↦ Finset.le_max' S_eq i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩), fun hip ↦ by
        obtain ⟨x₀, hx₀⟩ := Quotient.exists_rep (f (StdSimplex.single 0))
        obtain ⟨xᵢ, hxᵢ⟩ := Quotient.exists_rep (f (StdSimplex.single i))
        obtain ⟨xₚ, hxₚ⟩ := Quotient.exists_rep (f (StdSimplex.single p))
        have hsub1 := hf_mono (StdSimplex.single 0) (StdSimplex.single i)
          (by simp [maxSupportIndex_single]) x₀ xᵢ hx₀ hxᵢ
        have hsub2 := hf_mono (StdSimplex.single i) (StdSimplex.single p)
          (by simp [maxSupportIndex_single, hip]) xᵢ xₚ hxᵢ hxₚ
        have hconj_p := (hasSameOrbitType_mk_iff x₀ xₚ).mp
          (hx₀.symm ▸ hxₚ.symm ▸ hasSameOrbitType_symm hp_mem)
        rw [← hxᵢ, ← hx₀, hasSameOrbitType_mk_iff]
        exact PaperLib.Manifold.isConjugate_of_isSubconjugate_both
          ⟨inferInstance, d, inferInstance, show LieGroup (𝓡 d) ∞ G from inferInstance⟩
          (hstab_closed xᵢ) (hstab_closed x₀) hsub1
          (Subgroup.isSubconjugate_trans hconj_p.isSubconjugate hsub2)⟩
    have hf_le : ∀ t : StdSimplex ℝ (Fin (k + 1)),
        maxSupportIndex t ≤ p → HasSameOrbitType G (f t) (f (StdSimplex.single 0)) := fun t ht ↦
      hasSameOrbitType_trans
        (hf_const t (StdSimplex.single (maxSupportIndex t)) (maxSupportIndex_single _).symm)
        ((hsame_iff (maxSupportIndex t)).mpr ht)
    by_cases hpk : p.val = k
    · obtain ⟨x₀, hx₀⟩ := Quotient.exists_rep (f (StdSimplex.single 0))
      obtain ⟨stilde, hstilde_cont, _, hstilde_lift, hstilde_stab⟩ :=
        exists_section_covering_homotopy (d := d) (n := n) (fun _ ↦ x₀) continuous_const
          (fun q : StdSimplex ℝ (Fin (k + 1)) × unitInterval ↦
            f (simplexInterp (StdSimplex.single 0) q.1 q.2))
          (hf_cont.comp (continuous_simplexInterp.comp
            ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)))
          (fun t ↦ by change f (simplexInterp (StdSimplex.single 0) t 0) = _
                      rw [simplexInterp_zero, hx₀])
          (fun t u ↦ by
            have hle_p : ∀ y : StdSimplex ℝ (Fin (k + 1)), maxSupportIndex y ≤ p :=
              fun y ↦ by change (maxSupportIndex y).val ≤ p.val; omega
            exact hasSameOrbitType_trans (hf_le _ (hle_p _))
              (hasSameOrbitType_symm (hf_le _ (hle_p _))))
      refine ⟨fun t ↦ stilde (t, 1), fun _ ↦ MulAction.stabilizer G x₀,
        hstilde_cont.comp (continuous_id.prodMk continuous_const), fun t ↦ by
          rw [hstilde_lift t 1]; change f (simplexInterp (StdSimplex.single 0) t 1) = f t
          rw [simplexInterp_one],
        fun _ ↦ hstab_closed x₀, fun _ _ _ ↦ le_rfl, fun t ↦ hstilde_stab t 1⟩
    · obtain ⟨s_cone, H, hs_cone_cont, hH_closed, hH_anti, hH_le, hs_cone_lift, hs_cone_stab⟩ :=
        exists_cone_lift_of_subdim (d := d) (n := n)
          (lt_of_le_of_ne (Nat.lt_succ_iff.mp p.isLt) hpk)
          f hf_cont hf_const (fun i hi h ↦ not_le_of_gt hi ((hsame_iff i).mp h))
          (fun G' _ _ _ _ d' n' _ _ M' _ _ _ _ _ _ _ f' hf'_cont hf'_const hf'_mono ↦
            ih (k - p.val - 1) (by omega) (d := d') (n := n') f' hf'_cont hf'_const hf'_mono)
      obtain ⟨s, hs_cont, hs_lift, hs_stab⟩ :=
        exists_cone_lift_to_full_lift (d := d) (n := n) p f hf_cont hf_const hf_le
          s_cone hs_cone_cont H hH_le hs_cone_lift hs_cone_stab
      exact ⟨s, H, hs_cont, hs_lift, hH_closed, hH_anti, hs_stab⟩

end PaperLib.Topology
