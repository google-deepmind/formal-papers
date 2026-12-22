/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Group.AcylindricalOrbit
public import Mathlib.Topology.Perfect

/-!
# Non-Elementary Acylindrical Actions, Hamann Density, and DGO's Maximal Finite Normal Subgroup

This module develops the topological boundary dynamics and normal-subgroup structure of
non-elementary acylindrical isometric group actions on arbitrary (possibly non-proper) Gromov
hyperbolic geodesic pseudometric spaces $(X, d)$:

- **Non-elementary actions** (`PaperLib.MulAction.IsNonelementary`): an isometric action
  $G \curvearrowright X$ is non-elementary if its limit set $\Lambda G \subseteq \partial_\infty X$
  is infinite. For acylindrical actions on Gromov hyperbolic geodesic spaces, this agrees with
  containing two independent loxodromic elements; by contrast, general non-acylindrical actions
  (e.g., focal/quasi-parabolic actions fixing a boundary point) can have infinite limit sets
  without admitting independent loxodromic pairs.
- **Independent loxodromic pairs**
  (`PaperLib.MulAction.IsAcylindrical.exists_independent_loxodromic`,
  `PaperLib.MulAction.IsAcylindrical.exists_independent_loxodromic_of_three_le`): if
  $|\Lambda G| \ge 3$ (in particular, if $G \curvearrowright X$ is non-elementary), there exist
  independent loxodromic elements $g, h \in G$ with
  $\mathrm{Fix}_\partial(g) \cap \mathrm{Fix}_\partial(h) = \emptyset$.
- **Hamann density** (`PaperLib.MulAction.IsAcylindrical.exists_isLoxodromic_mem_open`): for any
  nonempty relatively open subsets $U \cap \Lambda G$ and $V \cap \Lambda G$, there exists a
  loxodromic element $g \in G$ with $g^\infty \in U$ and $g^{-\infty} \in V$.
- **Perfectness of the limit set** (`PaperLib.MulAction.IsAcylindrical.preperfect_limitSet`,
  `PaperLib.MulAction.IsAcylindrical.perfect_limitSet`,
  `PaperLib.MulAction.IsAcylindrical.perfectSpace_limitSet`,
  `PaperLib.MulAction.IsAcylindrical.noIsolatedPoints_limitSet`): for a non-elementary acylindrical
  action, $\Lambda G$ has no isolated points and is a nonempty perfect set.
- **Pointwise boundary stabilizers and Dahmani–Guirardel–Osin Theorem 6.14**
  (`PaperLib.MulAction.boundaryPointwiseStabilizer`,
  `PaperLib.MulAction.limitSetPointwiseStabilizer`,
  `PaperLib.MulAction.IsAcylindrical.finite_boundaryPointwiseStabilizer`,
  `PaperLib.MulAction.IsAcylindrical.finite_limitSetPointwiseStabilizer`,
  `PaperLib.MulAction.IsAcylindrical.le_limitSetPointwiseStabilizer_of_finite_normal`,
  `PaperLib.MulAction.IsAcylindrical.finite_normal_iff_le_limitSetPointwiseStabilizer`): the
  pointwise fixator of $\Lambda G$ is finite and contains every finite normal subgroup of $G$,
  hence is the unique maximal finite normal subgroup of $G$.

## Main declarations

- `PaperLib.MulAction.IsNonelementary`, `PaperLib.MulAction.isNonelementary_iff`,
  `PaperLib.MulAction.IsNonelementary.exists_three_distinct`,
  `PaperLib.MulAction.IsNonelementary.exists_mem_limitSet_ne_pair`
- `PaperLib.MulAction.IsAcylindrical.exists_isLoxodromic_of_nonempty_limitSet`,
  `PaperLib.MulAction.IsAcylindrical.exists_independent_loxodromic_of_three_le`,
  `PaperLib.MulAction.IsAcylindrical.exists_independent_loxodromic`
- `PaperLib.MulAction.IsAcylindrical.exists_isLoxodromic_mem_open`
- `PaperLib.MulAction.IsAcylindrical.preperfect_limitSet`,
  `PaperLib.MulAction.IsAcylindrical.perfect_limitSet`,
  `PaperLib.MulAction.IsAcylindrical.perfectSpace_limitSet`,
  `PaperLib.MulAction.IsAcylindrical.noIsolatedPoints_limitSet`
- `PaperLib.MulAction.boundaryPointwiseStabilizer`,
  `PaperLib.MulAction.boundaryPointwiseStabilizer_def`,
  `PaperLib.MulAction.mem_boundaryPointwiseStabilizer_iff`,
  `PaperLib.MulAction.normal_boundaryPointwiseStabilizer`
- `PaperLib.MulAction.limitSetPointwiseStabilizer`,
  `PaperLib.MulAction.limitSetPointwiseStabilizer_def`,
  `PaperLib.MulAction.mem_limitSetPointwiseStabilizer_iff`,
  `PaperLib.MulAction.normal_limitSetPointwiseStabilizer`,
  `PaperLib.MulAction.boundaryPointwiseStabilizer_le_limitSetPointwiseStabilizer`
- `PaperLib.MulAction.IsAcylindrical.finite_of_forall_smul_eq_three`,
  `PaperLib.MulAction.IsAcylindrical.finite_boundaryPointwiseStabilizer`,
  `PaperLib.MulAction.IsAcylindrical.finite_boundaryPointwiseStabilizer_of_three_le`,
  `PaperLib.MulAction.IsAcylindrical.finite_limitSetPointwiseStabilizer`,
  `PaperLib.MulAction.IsAcylindrical.le_limitSetPointwiseStabilizer_of_finite_normal`,
  `PaperLib.MulAction.IsAcylindrical.finite_normal_iff_le_limitSetPointwiseStabilizer`

## References

- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer-Verlag,
  Berlin, 1999, DOI `10.1007/978-3-662-12494-9`.
- D. Burago, Y. Burago, and S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in
  Mathematics 33, Amer. Math. Soc., Providence, RI, 2001, DOI `10.1090/gsm/033`.
- F. Dahmani, V. Guirardel, and D. Osin, *Hyperbolically embedded subgroups and rotating families in
  groups acting on hyperbolic spaces*, Mem. Amer. Math. Soc. 245 (2016), no. 1156,
  DOI `10.1090/memo/1156`.
- M. Gromov, *Hyperbolic groups*, in *Essays in Group Theory*, Math. Sci. Res. Inst. Publ. 8,
  Springer, New York, 1987, pp. 75–263, DOI `10.1007/978-1-4613-9586-7_3`.
- D. Osin, *Acylindrically hyperbolic groups*, Trans. Amer. Math. Soc. 368 (2016), 851–888,
  DOI `10.1090/tran/6343`.

## Axioms

All declarations use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

open Filter Set Topology
open scoped ENNReal Pointwise

namespace PaperLib.MulAction

open _root_.MulAction

/-! ### Non-Elementary Actions -/

section Nonelementary

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X]
  [Metric.IsGromovHyperbolic X]

variable (G) in
/-- An isometric group action $G \curvearrowright X$ on a Gromov hyperbolic space is
**non-elementary** (with respect to basepoint $o$) if its limit set
$\Lambda G \subseteq \partial_\infty X$ is infinite.

For acylindrical actions on Gromov hyperbolic geodesic spaces, `(limitSet G o).Infinite` agrees
with the general-type condition (existence of two independent loxodromic elements). By contrast,
general non-acylindrical actions (such as focal/quasi-parabolic actions fixing a boundary point)
can have an infinite limit set without admitting any pair of independent loxodromic elements. -/
@[expose] public def IsNonelementary (o : X) : Prop :=
  (limitSet G o).Infinite

/-- Characterization of `PaperLib.MulAction.IsNonelementary`. -/
@[simp, grind =]
public theorem isNonelementary_iff {o : X} :
    IsNonelementary G o ↔ (limitSet G o).Infinite := Iff.rfl

/-- For a non-elementary action, `MulAction.limitSet G o` is infinite. -/
public theorem IsNonelementary.infinite_limitSet {o : X} (h : IsNonelementary G o) :
    (limitSet G o).Infinite := h

/-- For a non-elementary action, `MulAction.limitSet G o` is nonempty. -/
public theorem IsNonelementary.nonempty_limitSet {o : X} (h : IsNonelementary G o) :
    (limitSet G o).Nonempty := h.nonempty

/-- Every non-elementary action admits three pairwise distinct points in `limitSet G o`. -/
public theorem IsNonelementary.exists_three_distinct {o : X} (h : IsNonelementary G o) :
    ∃ p₁ p₂ p₃ : Metric.GromovBoundary o,
      p₁ ∈ limitSet G o ∧ p₂ ∈ limitSet G o ∧ p₃ ∈ limitSet G o ∧
        p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ := by
  classical
  obtain ⟨p₁, hp₁, _⟩ := h.exists_notMem_finset ∅
  obtain ⟨p₂, hp₂, hp21⟩ := h.exists_notMem_finset {p₁}
  obtain ⟨p₃, hp₃, hp3⟩ := h.exists_notMem_finset {p₁, p₂}
  simp only [Finset.mem_singleton, Finset.mem_insert, not_or] at hp21 hp3
  exact ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, Ne.symm hp21, Ne.symm hp3.1, Ne.symm hp3.2⟩

/-- Every non-elementary action admits a limit point distinct from any two given boundary points. -/
public theorem IsNonelementary.exists_mem_limitSet_ne_pair {o : X} (h : IsNonelementary G o)
    (a b : Metric.GromovBoundary o) :
    ∃ p ∈ limitSet G o, p ≠ a ∧ p ≠ b := by
  classical
  obtain ⟨p, hp, hmem⟩ := h.exists_notMem_finset ({a, b} : Finset (Metric.GromovBoundary o))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
  exact ⟨p, hp, hmem.1, hmem.2⟩

end Nonelementary

/-! ### Boundary Push, Independent Loxodromic Elements, and Hamann Density -/

section HamannDensity

section GromovNbhdHelpers

variable {X : Type*} [PseudoMetricSpace X] [Metric.IsGromovHyperbolic X]

private lemma exists_gromovNbhd_subset_of_isOpen {o : X} {U : Set (Metric.GromovBoundary o)}
    (hU : IsOpen U) {u : Metric.GromovBoundary o} (hu : u ∈ U) :
    ∃ r : ℝ, ∀ ξ : Metric.GromovBoundary o,
      Metric.GromovCompactification.inr o ξ ∈ Metric.gromovNbhd o u r → ξ ∈ U := by
  have hmem : U ∈ 𝓝 u := hU.mem_nhds hu
  rw [(Metric.isClosedEmbedding_inr o).isInducing.nhds_eq_comap, Filter.mem_comap] at hmem
  obtain ⟨V, hV, hVU⟩ := hmem
  obtain ⟨r, hr⟩ := Metric.mem_nhds_inr_iff.mp hV
  exact ⟨r, fun ξ hξ ↦ hVU (hr hξ)⟩

private lemma disjoint_gromovNbhd_of_ne {o : X} {p q : Metric.GromovBoundary o} (hpq : p ≠ q) :
    ∃ r : ℝ, 0 < r ∧ Disjoint (Metric.gromovNbhd o p r) (Metric.gromovNbhd o q r) := by
  obtain ⟨δ, hδ⟩ := Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
  have hfin : Metric.boundaryGromovProduct o p q ≠ ⊤ :=
    fun ht ↦ hpq ((Metric.boundaryGromovProduct_eq_top_iff o p q).mp ht)
  let r : ℝ := (Metric.boundaryGromovProduct o p q).toReal + 2 * δ + 1
  have hr : 0 < r := by
    dsimp only [r]
    linarith [ENNReal.toReal_nonneg (a := Metric.boundaryGromovProduct o p q), hδ.nonneg]
  refine ⟨r, hr, Set.disjoint_left.mpr fun z hzp hzq ↦ ?_⟩
  rw [Metric.mem_gromovNbhd_iff] at hzp hzq
  have htri := Metric.min_extGromovProduct_le hδ o (Metric.GromovCompactification.inr o p) z
    (Metric.GromovCompactification.inr o q)
  rw [Metric.extGromovProduct_inr_inr,
    Metric.extGromovProduct_comm o (Metric.GromovCompactification.inr o p) z] at htri
  have hlt : Metric.boundaryGromovProduct o p q + ENNReal.ofReal (2 * δ) < ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_add ENNReal.toReal_nonneg
      (by linarith [hδ.nonneg])]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr (by dsimp only [r]; linarith)
  exact lt_irrefl _ ((lt_min hzp hzq).trans (htri.trans_lt hlt))

end GromovNbhdHelpers

section GromovProductActionHelpers

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]

private lemma gromovProduct_smul_eq (o y : X) (g : G) :
    Metric.gromovProduct o (g • y) (g • o) =
      dist o (g • o) - Metric.gromovProduct o y (g⁻¹ • o) := by
  rw [Metric.gromovProduct_eq, Metric.gromovProduct_eq]
  have h1 : dist o (g • y) = dist (g⁻¹ • o) y := by
    rw [← dist_smul g (g⁻¹ • o) y, smul_inv_smul]
  have h2 : dist (g • y) (g • o) = dist o y := by rw [dist_smul, dist_comm]
  have h3 : dist o (g⁻¹ • o) = dist o (g • o) := by
    rw [← dist_smul g o (g⁻¹ • o), smul_inv_smul, dist_comm]
  rw [h1, h2, h3, dist_comm (g⁻¹ • o) y]; ring

end GromovProductActionHelpers

section LimitSetPushHelpers

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X]
  [IsIsometricSMul G X] [Metric.IsGromovHyperbolic X]

private lemma mem_limitSet_smul_iff {o : X} (g : G) {ξ : Metric.GromovBoundary o} :
    g • ξ ∈ limitSet G o ↔ ξ ∈ limitSet G o := by
  suffices h : ∀ (g' : G) (ξ' : Metric.GromovBoundary o),
      ξ' ∈ limitSet G o → g' • ξ' ∈ limitSet G o from
    ⟨fun hg ↦ by simpa only [inv_smul_smul] using h g⁻¹ (g • ξ) hg, h g ξ⟩
  intro g' ξ' hξ'
  obtain ⟨u, hu⟩ := mem_limitSet_iff_exists_seq.mp hξ'
  refine mem_limitSet_iff_exists_seq.mpr ⟨fun n ↦ g' * u n, ?_⟩
  have hcont := ((gromovCompactificationHomeomorph o g').continuous.tendsto _).comp hu
  simpa only [Function.comp_def, gromovCompactificationHomeomorph_apply, smul_inl, smul_inr,
    mul_smul] using hcont

private lemma exists_smul_mem_open_of_mem_limitSet {o : X}
    {p₁ p₂ u : Metric.GromovBoundary o} (hp12 : p₁ ≠ p₂)
    {U : Set (Metric.GromovBoundary o)} (hU : IsOpen U) (huU : u ∈ U) (huLim : u ∈ limitSet G o) :
    ∃ g : G, g • p₁ ∈ U ∨ g • p₂ ∈ U := by
  obtain ⟨δ, hδ⟩ := Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
  obtain ⟨rU, hrU⟩ := exists_gromovNbhd_subset_of_isOpen hU huU
  have hfin : Metric.boundaryGromovProduct o p₁ p₂ ≠ ⊤ :=
    fun ht ↦ hp12 ((Metric.boundaryGromovProduct_eq_top_iff o p₁ p₂).mp ht)
  let C : ℝ := (Metric.boundaryGromovProduct o p₁ p₂).toReal + 2 * δ + 1
  have hC : 0 < C := by
    dsimp only [C]
    linarith [ENNReal.toReal_nonneg (a := Metric.boundaryGromovProduct o p₁ p₂), hδ.nonneg]
  obtain ⟨s, hs⟩ := mem_limitSet_iff_exists_seq.mp huLim
  let rTarget : NNReal := ⟨max rU 0 + C + 5 * δ + 2, by linarith [le_max_right rU 0, hC, hδ.nonneg]⟩
  obtain ⟨n, hn⟩ := eventually_atTop.mp
    ((ENNReal.tendsto_nhds_top_iff_nnreal.mp (Metric.tendsto_inr_iff.mp hs)) rTarget)
  have hn_lt := hn n le_rfl
  rw [← ENNReal.ofReal_coe_nnreal] at hn_lt
  set g : G := s n
  set x : X := g⁻¹ • o
  have hpush : ∀ p : Metric.GromovBoundary o,
      Metric.extGromovProduct o (Metric.GromovCompactification.inr o p)
        (Metric.GromovCompactification.inl o x) < ENNReal.ofReal C →
      g • p ∈ U := fun p hlt ↦ by
    obtain ⟨v, hv, rfl⟩ := p.exists_rep
    have hseq_lt : Metric.seqPairLiminf o v (fun _ ↦ x) < ENNReal.ofReal C :=
      lt_of_le_of_lt (Metric.seqPairLiminf_le_extGromovProduct
        ((Metric.GromovCompactification.isRep_inr_iff _ _).mpr ⟨hv, rfl⟩)
        ((Metric.GromovCompactification.isRep_inl_iff x _).mpr rfl)) hlt
    obtain ⟨N₁, hN₁⟩ := hv (C + δ)
    have hN_lt : (⨅ (m : ℕ) (_ : N₁ ≤ m) (k : ℕ) (_ : N₁ ≤ k),
        ENNReal.ofReal (Metric.gromovProduct o (v m) x)) < ENNReal.ofReal C := by
      have hsup : ⨆ (N : ℕ), ⨅ (m : ℕ) (_ : N ≤ m) (k : ℕ) (_ : N ≤ k),
          ENNReal.ofReal (Metric.gromovProduct o (v m) x) < ENNReal.ofReal C := by
        simpa only [Metric.seqPairLiminf_def] using hseq_lt
      exact lt_of_le_of_lt (le_iSup (fun N : ℕ ↦ ⨅ (m : ℕ) (_ : N ≤ m) (k : ℕ)
        (_ : N ≤ k), ENNReal.ofReal (Metric.gromovProduct o (v m) x)) N₁) hsup
    obtain ⟨k₀, hk₀⟩ := iInf_lt_iff.mp hN_lt
    obtain ⟨hk0_ge, hk₀'⟩ := iInf_lt_iff.mp hk₀
    have hk0_val : ENNReal.ofReal (Metric.gromovProduct o (v k₀) x) < ENNReal.ofReal C := by
      obtain ⟨j, hj⟩ := iInf_lt_iff.mp hk₀'
      exact (iInf_lt_iff.mp hj).2
    have hvk0 : Metric.gromovProduct o (v k₀) x < C :=
      (ENNReal.ofReal_lt_ofReal_iff hC).mp hk0_val
    have hvm_lt : ∀ m ≥ N₁, Metric.gromovProduct o (v m) x ≤ C + δ := fun m hm ↦ by
      have h3 := hδ.le_gromovProduct o (v k₀) (v m) x
      have h4 := hN₁ m hm k₀ hk0_ge
      rw [Metric.gromovProduct_comm o (v k₀) (v m)] at h3
      have hmin : min (Metric.gromovProduct o (v m) (v k₀)) (Metric.gromovProduct o (v m) x) ≤
          Metric.gromovProduct o (v k₀) x + δ := by linarith
      rcases min_le_iff.mp hmin with hA | hB
      · exfalso; linarith
      · linarith
    have hdist_g : max rU 0 + C + 5 * δ + 2 < dist o (g • o) := by
      have hle := lt_of_lt_of_le hn_lt
        (Metric.extGromovProduct_inl_le_dist o (g • o) (Metric.GromovCompactification.inr o u))
      exact (ENNReal.ofReal_lt_ofReal_iff'.mp hle).1
    have hg_inl : ENNReal.ofReal (max rU 0 + 4 * δ + 1) ≤
        Metric.extGromovProduct o
          (Metric.GromovCompactification.inr o (g • Metric.GromovBoundary.mk v hv))
          (Metric.GromovCompactification.inl o (g • o)) := by
      refine (Metric.le_seqPairLiminf_of_exists ⟨N₁, fun m hm _ _ ↦ ?_⟩).trans
        (Metric.seqPairLiminf_le_extGromovProduct
          ((Metric.GromovCompactification.isRep_inr_iff _ _).mpr
            ⟨isGromovSeq_smul g hv, by rw [smul_gromovBoundary_mk]⟩)
          ((Metric.GromovCompactification.isRep_inl_iff (g • o) _).mpr rfl))
      rw [gromovProduct_smul_eq]
      exact ENNReal.ofReal_le_ofReal (by linarith [hvm_lt m hm])
    have hmin_ge := Metric.min_extGromovProduct_le hδ o
      (Metric.GromovCompactification.inr o (g • Metric.GromovBoundary.mk v hv))
      (Metric.GromovCompactification.inl o (g • o))
      (Metric.GromovCompactification.inr o u)
    change ENNReal.ofReal (max rU 0 + C + 5 * δ + 2) < _ at hn_lt
    have hlt_left : ENNReal.ofReal (max rU 0 + 2 * δ) + ENNReal.ofReal (2 * δ) <
        Metric.extGromovProduct o
          (Metric.GromovCompactification.inr o (g • Metric.GromovBoundary.mk v hv))
          (Metric.GromovCompactification.inl o (g • o)) := by
      rw [← ENNReal.ofReal_add (by linarith [hδ.nonneg, le_max_right rU 0])
        (by linarith [hδ.nonneg])]
      exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff
        (by linarith [hδ.nonneg, le_max_right rU 0])).mpr (by linarith [hδ.nonneg])) hg_inl
    have hlt_right : ENNReal.ofReal (max rU 0 + 2 * δ) + ENNReal.ofReal (2 * δ) <
        Metric.extGromovProduct o (Metric.GromovCompactification.inl o (g • o))
          (Metric.GromovCompactification.inr o u) := by
      rw [← ENNReal.ofReal_add (by linarith [hδ.nonneg, le_max_right rU 0])
        (by linarith [hδ.nonneg])]
      exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith [hδ.nonneg])) hn_lt
    have hsum_lt := lt_of_lt_of_le (lt_min hlt_left hlt_right) hmin_ge
    have hfinal := (ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).mp hsum_lt
    have hnb : Metric.GromovCompactification.inr o (g • Metric.GromovBoundary.mk v hv) ∈
        Metric.gromovNbhd o u rU :=
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith [le_max_left rU 0, hδ.nonneg])) hfinal
    exact hrU _ hnb
  have htri_x := Metric.min_extGromovProduct_le hδ o
    (Metric.GromovCompactification.inr o p₁)
    (Metric.GromovCompactification.inl o x)
    (Metric.GromovCompactification.inr o p₂)
  rw [Metric.extGromovProduct_inr_inr] at htri_x
  have hlt_C : Metric.boundaryGromovProduct o p₁ p₂ + ENNReal.ofReal (2 * δ) <
      ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_add ENNReal.toReal_nonneg
      (by linarith [hδ.nonneg])]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a :=
      Metric.boundaryGromovProduct o p₁ p₂), hδ.nonneg])).mpr (by dsimp only [C]; linarith)
  rcases min_lt_iff.mp (lt_of_le_of_lt htri_x hlt_C) with h1 | h2
  · exact ⟨g, Or.inl (hpush p₁ h1)⟩
  · rw [Metric.extGromovProduct_comm] at h2; exact ⟨g, Or.inr (hpush p₂ h2)⟩

end LimitSetPushHelpers

section GeodesicHamannDensity

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X]
  [MulAction G X] [IsIsometricSMul G X] [Metric.IsGromovHyperbolic X]

/-- If an acylindrical isometric action on a Gromov hyperbolic geodesic space has a nonempty limit
set, then $G$ contains a loxodromic element. -/
public theorem IsAcylindrical.exists_isLoxodromic_of_nonempty_limitSet [IsAcylindrical G X]
    {o : X} (hne : (limitSet G o).Nonempty) : ∃ g : G, IsLoxodromic X g := by
  by_contra! hnlox
  obtain ⟨ξ, hξ⟩ := hne
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall o).mp
    (IsAcylindrical.isBounded_orbit_of_forall_not_isLoxodromic o hnlox)
  obtain ⟨u, hu⟩ := mem_limitSet_iff_exists_seq.mp hξ
  let rNN : NNReal := ⟨max R 0, le_max_right R 0⟩
  obtain ⟨n, hn⟩ := eventually_atTop.mp
    ((ENNReal.tendsto_nhds_top_iff_nnreal.mp (Metric.tendsto_inr_iff.mp hu)) rNN)
  have hle1 : ENNReal.ofReal R ≤ (rNN : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (le_max_left R 0)
  have hle2 : Metric.extGromovProduct o (Metric.GromovCompactification.inl o (u n • o))
      (Metric.GromovCompactification.inr o ξ) ≤ ENNReal.ofReal R := by
    refine (Metric.extGromovProduct_inl_le_dist o (u n • o) _).trans (ENNReal.ofReal_le_ofReal ?_)
    have hm := hR ⟨u n, rfl⟩
    simpa only [Metric.mem_closedBall, dist_comm] using hm
  exact (lt_of_lt_of_le (lt_of_le_of_lt hle1 (hn n le_rfl)) hle2).false

/-- If an acylindrical isometric action on a Gromov hyperbolic geodesic space admits at least three
pairwise distinct points in `MulAction.limitSet G o`, then $G$ admits two independent loxodromic
elements $g, h$ with `Disjoint (boundaryFixSet o g) (boundaryFixSet o h)`. -/
public theorem IsAcylindrical.exists_independent_loxodromic_of_three_le [IsAcylindrical G X]
    {o : X} {p₁ p₂ p₃ : Metric.GromovBoundary o}
    (hp₁ : p₁ ∈ limitSet G o) (hp₂ : p₂ ∈ limitSet G o) (hp₃ : p₃ ∈ limitSet G o)
    (hp12 : p₁ ≠ p₂) (hp13 : p₁ ≠ p₃) (hp23 : p₂ ≠ p₃) :
    ∃ g h : G, IsLoxodromic X g ∧ IsLoxodromic X h ∧
      Disjoint (boundaryFixSet o g) (boundaryFixSet o h) := by
  obtain ⟨g, hg⟩ := IsAcylindrical.exists_isLoxodromic_of_nonempty_limitSet ⟨p₁, hp₁⟩
  have hu : ∃ u ∈ limitSet G o, u ∉ boundaryFixSet o g := by
    by_contra! hsub
    have h1 := (hg.boundaryFixSet_eq_pair o).subset (hsub p₁ hp₁)
    have h2 := (hg.boundaryFixSet_eq_pair o).subset (hsub p₂ hp₂)
    have h3 := (hg.boundaryFixSet_eq_pair o).subset (hsub p₃ hp₃)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2 h3
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
      first | exact absurd rfl hp12 | exact absurd rfl hp13 | exact absurd rfl hp23
  obtain ⟨u, huLim, huFix⟩ := hu
  obtain ⟨s, hs⟩ := exists_smul_mem_open_of_mem_limitSet (hg.posFix_ne_negFix o)
    (isClosed_boundaryFixSet o g).isOpen_compl huFix huLim
  refine ⟨g, s * g * s⁻¹, hg, hg.conj s, ?_⟩
  rcases IsAcylindrical.boundaryFixSet_disjoint_or_eq o hg (hg.conj s) with hdisj | heq
  · exact hdisj
  · exfalso
    rw [boundaryFixSet_conj] at heq
    rcases hs with hs1 | hs2
    · exact hs1 (heq ▸ Set.smul_mem_smul_set (hg.smul_posFix o))
    · exact hs2 (heq ▸ Set.smul_mem_smul_set (hg.smul_negFix o))

/-- Every non-elementary acylindrical isometric action on a Gromov hyperbolic geodesic space
admits two independent loxodromic elements $g, h \in G$ with disjoint boundary fixed-point
sets. -/
public theorem IsAcylindrical.exists_independent_loxodromic [IsAcylindrical G X] {o : X}
    (hG : IsNonelementary G o) :
    ∃ g h : G, IsLoxodromic X g ∧ IsLoxodromic X h ∧
      Disjoint (boundaryFixSet o g) (boundaryFixSet o h) := by
  obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, hp12, hp13, hp23⟩ := hG.exists_three_distinct
  exact IsAcylindrical.exists_independent_loxodromic_of_three_le hp₁ hp₂ hp₃ hp12 hp13 hp23

private lemma exists_isLoxodromic_of_isLoxodromic_mul_pow {o : X} {a b : G}
    (ha : IsLoxodromic X a) (hb : IsLoxodromic X b)
    (hdisj : Disjoint (boundaryFixSet o a) (boundaryFixSet o b))
    {U V : Set (Metric.GromovBoundary o)} (hU : IsOpen U) (hV : IsOpen V)
    (haU : ha.posFix o ∈ U) (hbV : hb.negFix o ∈ V) :
    ∃ g : G, ∃ hg : IsLoxodromic X g, hg.posFix o ∈ U ∧ hg.negFix o ∈ V := by
  obtain ⟨δ, hδ⟩ := Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
  obtain ⟨rU, hrU⟩ := exists_gromovNbhd_subset_of_isOpen hU haU
  obtain ⟨rV, hrV⟩ := exists_gromovNbhd_subset_of_isOpen hV hbV
  have hapb_pos : ha.posFix o ≠ hb.posFix o :=
    fun h ↦ hdisj.le_bot ⟨ha.smul_posFix o, h ▸ hb.smul_posFix o⟩
  have hapb_neg : ha.posFix o ≠ hb.negFix o :=
    fun h ↦ hdisj.le_bot ⟨ha.smul_posFix o, h ▸ hb.smul_negFix o⟩
  have hanb_pos : ha.negFix o ≠ hb.posFix o :=
    fun h ↦ hdisj.le_bot ⟨ha.smul_negFix o, h ▸ hb.smul_posFix o⟩
  have hanb_neg : ha.negFix o ≠ hb.negFix o :=
    fun h ↦ hdisj.le_bot ⟨ha.smul_negFix o, h ▸ hb.smul_negFix o⟩
  obtain ⟨r1, _, hdr1⟩ := disjoint_gromovNbhd_of_ne hapb_pos
  obtain ⟨r2, _, hdr2⟩ := disjoint_gromovNbhd_of_ne hapb_neg
  obtain ⟨r3, _, hdr3⟩ := disjoint_gromovNbhd_of_ne hanb_pos
  obtain ⟨r4, _, hdr4⟩ := disjoint_gromovNbhd_of_ne hanb_neg
  let r : ℝ := max (max rU rV) (max (max (max r1 r2) (max r3 r4)) 0) + 4 * δ + 2
  have hr_pos : 0 < r := by
    dsimp only [r]
    linarith [hδ.nonneg, (le_max_right (max (max r1 r2) (max r3 r4)) 0).trans
      (le_max_right (max rU rV) _)]
  have hr2_le : r2 ≤ r :=
    (((le_max_right r1 r2).trans (le_max_left _ _)).trans (le_max_left _ _)).trans
      ((le_max_right (max rU rV) _).trans (by dsimp only [r]; linarith [hδ.nonneg]))
  have hr3_le : r3 ≤ r :=
    (((le_max_left r3 r4).trans (le_max_right _ _)).trans (le_max_left _ _)).trans
      ((le_max_right (max rU rV) _).trans (by dsimp only [r]; linarith [hδ.nonneg]))
  let rBig : ℝ := 2 * r + 6 * δ + 2
  have hr_le_rBig : r + 4 * δ + 2 ≤ rBig := by dsimp only [rBig]; linarith [hr_pos, hδ.nonneg]
  let NaPlus := Metric.gromovNbhd o (ha.posFix o) rBig
  let NaMinus := Metric.gromovNbhd o (ha.negFix o) r
  let NbPlus := Metric.gromovNbhd o (hb.posFix o) r
  let NbMinus := Metric.gromovNbhd o (hb.negFix o) rBig
  have hdisj_ab_neg : Disjoint NaPlus NbMinus :=
    hdr2.mono
      (Metric.gromovNbhd_anti _ (by
        dsimp only [NaPlus, rBig]; linarith [hr2_le, hδ.nonneg, hr_pos]))
      (Metric.gromovNbhd_anti _ (by
        dsimp only [NbMinus, rBig]; linarith [hr2_le, hδ.nonneg, hr_pos]))
  have hdisj_bp_am : Disjoint NbPlus NaMinus :=
    hdr3.symm.mono (Metric.gromovNbhd_anti _ hr3_le) (Metric.gromovNbhd_anti _ hr3_le)
  obtain ⟨m₁, hm₁⟩ := ha.exists_forall_smul_mem_gromovNbhd o rBig r
  obtain ⟨m₂, hm₂⟩ := ha.inv.exists_forall_smul_mem_gromovNbhd o r rBig
  obtain ⟨n₁, hn₁⟩ := hb.exists_forall_smul_mem_gromovNbhd o r rBig
  obtain ⟨n₂, hn₂⟩ := hb.inv.exists_forall_smul_mem_gromovNbhd o rBig r
  rw [ha.posFix_inv, ha.negFix_inv] at hm₂
  rw [hb.posFix_inv, hb.negFix_inv] at hn₂
  set m : ℕ := max m₁ m₂
  set n : ℕ := max n₁ n₂
  set c : G := a ^ m * b ^ n
  have hstep_fwd : ∀ z, z ∉ NbMinus → (c • z) ∈ NaPlus := fun z hz ↦ by
    have hbn : (b ^ n) • z ∈ NbPlus := hn₁ n (le_max_left n₁ n₂) z hz
    have hnam : (b ^ n) • z ∉ NaMinus := Set.disjoint_left.mp hdisj_bp_am hbn
    simpa only [c, mul_smul] using hm₁ m (le_max_left m₁ m₂) ((b ^ n) • z) hnam
  have hstep_bwd : ∀ z, z ∉ NaPlus → (c⁻¹ • z) ∈ NbMinus := fun z hz ↦ by
    have ham : (a⁻¹ ^ m) • z ∈ NaMinus := hm₂ m (le_max_right m₁ m₂) z hz
    have hnbp : (a⁻¹ ^ m) • z ∉ NbPlus := Set.disjoint_right.mp hdisj_bp_am ham
    simpa only [c, mul_inv_rev, ← inv_pow, mul_smul] using
      hn₂ n (le_max_right n₁ n₂) ((a⁻¹ ^ m) • z) hnbp
  have ho_naPlus : Metric.GromovCompactification.inl o o ∉ NaPlus := by
    simp only [NaPlus, Metric.mem_gromovNbhd_iff, not_lt]
    exact (Metric.extGromovProduct_inl_le_dist o o _).trans (by simp)
  have ho_nbMinus : Metric.GromovCompactification.inl o o ∉ NbMinus := by
    simp only [NbMinus, Metric.mem_gromovNbhd_iff, not_lt]
    exact (Metric.extGromovProduct_inl_le_dist o o _).trans (by simp)
  have hc1_pos : (c • Metric.GromovCompactification.inl o o) ∈ NaPlus := hstep_fwd _ ho_nbMinus
  have hc1_neg : (c⁻¹ • Metric.GromovCompactification.inl o o) ∈ NbMinus := hstep_bwd _ ho_naPlus
  have hgp_cinv : Metric.extGromovProduct o (Metric.GromovCompactification.inl o (c • o))
      (Metric.GromovCompactification.inl o (c⁻¹ • o)) ≤ ENNReal.ofReal (r + 2 * δ) := by
    by_contra! hgt
    have hc1_pos' : Metric.GromovCompactification.inl o (c • o) ∈ NaPlus := by
      simpa only [smul_inl] using hc1_pos
    have hc1_neg' : Metric.GromovCompactification.inl o (c⁻¹ • o) ∈ NbMinus := by
      simpa only [smul_inl] using hc1_neg
    rw [Metric.mem_gromovNbhd_iff] at hc1_pos' hc1_neg'
    have htri := Metric.min_extGromovProduct_le hδ o
      (Metric.GromovCompactification.inr o (ha.posFix o))
      (Metric.GromovCompactification.inl o (c • o))
      (Metric.GromovCompactification.inl o (c⁻¹ • o))
    rw [Metric.extGromovProduct_comm o (Metric.GromovCompactification.inr o (ha.posFix o)) _]
      at htri
    have hlt_min : ENNReal.ofReal r + ENNReal.ofReal (2 * δ) <
        min (Metric.extGromovProduct o (Metric.GromovCompactification.inl o (c • o))
              (Metric.GromovCompactification.inr o (ha.posFix o)))
            (Metric.extGromovProduct o (Metric.GromovCompactification.inl o (c • o))
              (Metric.GromovCompactification.inl o (c⁻¹ • o))) := by
      rw [← ENNReal.ofReal_add hr_pos.le (by linarith [hδ.nonneg])]
      refine lt_min
        (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith [hr_le_rBig, hδ.nonneg])) hc1_pos')
        hgt
    have hbad := (ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).mp
      (lt_of_lt_of_le hlt_min htri)
    rw [Metric.extGromovProduct_comm, ← Metric.mem_gromovNbhd_iff] at hbad
    have hdisj_r : Disjoint (Metric.gromovNbhd o (ha.posFix o) r)
        (Metric.gromovNbhd o (hb.negFix o) r) :=
      hdr2.mono (Metric.gromovNbhd_anti _ hr2_le) (Metric.gromovNbhd_anti _ hr2_le)
    exact Set.disjoint_left.mp hdisj_r hbad (Metric.gromovNbhd_anti _
      (by dsimp only [rBig]; linarith [hr_pos, hδ.nonneg]) (Metric.mem_gromovNbhd_iff.mpr hc1_neg'))
  have hc_lox : IsLoxodromic X c := by
    apply isLoxodromic_of_dist_sq_gt_two_mul hδ o c
    have hd_lo : rBig < dist o (c • o) := by
      have hc1_pos' : Metric.GromovCompactification.inl o (c • o) ∈ NaPlus := by
        simpa only [smul_inl] using hc1_pos
      rw [Metric.mem_gromovNbhd_iff] at hc1_pos'
      exact (ENNReal.ofReal_lt_ofReal_iff'.mp
        (lt_of_lt_of_le hc1_pos' (Metric.extGromovProduct_inl_le_dist o (c • o) _))).1
    have hgp_le : Metric.gromovProduct o (c • o) (c⁻¹ • o) ≤ r + 2 * δ := by
      rw [Metric.extGromovProduct_inl_inl] at hgp_cinv
      exact (ENNReal.ofReal_le_ofReal_iff (by linarith [hδ.nonneg, hr_pos])).mp hgp_cinv
    have hsq : dist o ((c ^ 2) • o) =
        2 * dist o (c • o) - 2 * Metric.gromovProduct o (c • o) (c⁻¹ • o) := by
      have hd1 : dist o ((c ^ 2) • o) = dist (c • o) (c⁻¹ • o) := by
        rw [sq, mul_smul, ← dist_smul c⁻¹ o _, inv_smul_smul, dist_comm]
      have hd2 : dist o (c⁻¹ • o) = dist o (c • o) := by
        rw [← dist_smul c o _, smul_inv_smul, dist_comm]
      rw [hd1, Metric.gromovProduct_eq, hd2]; ring
    dsimp only [rBig] at *; linarith
  have hpow_pos : ∀ k : ℕ, 0 < k → ((c ^ k) • Metric.GromovCompactification.inl o o) ∈ NaPlus := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · simpa only [zero_add, pow_one] using hc1_pos
      · have ih' := ih (Nat.pos_of_ne_zero hk0)
        rw [add_comm k 1, pow_add, pow_one, mul_smul]
        exact hstep_fwd _ (Set.disjoint_left.mp hdisj_ab_neg ih')
  have hpow_neg : ∀ k : ℕ, 0 < k →
      ((c⁻¹ ^ k) • Metric.GromovCompactification.inl o o) ∈ NbMinus := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · simpa only [zero_add, pow_one] using hc1_neg
      · have ih' := ih (Nat.pos_of_ne_zero hk0)
        rw [add_comm k 1, pow_add, pow_one, mul_smul]
        exact hstep_bwd _ (Set.disjoint_right.mp hdisj_ab_neg ih')
  have hfix_mem : ∀ (g : G) (hg : IsLoxodromic X g) (q : Metric.GromovBoundary o)
      (hq_pow : ∀ k : ℕ, 0 < k →
        Metric.GromovCompactification.inl o ((g ^ k) • o) ∈ Metric.gromovNbhd o q rBig)
      {t : ℝ} (ht_le : t ≤ r), hg.posFix o ∈ {ξ | Metric.GromovCompactification.inr o ξ ∈
        Metric.gromovNbhd o q t} := fun g hg q hq_pow t ht_le ↦ by
    rw [Set.mem_ofPred_eq, Metric.mem_gromovNbhd_iff]
    let rNN : NNReal := ⟨rBig + 2 * δ, by dsimp only [rBig]; linarith [hδ.nonneg, hr_pos]⟩
    obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp
      ((ENNReal.tendsto_nhds_top_iff_nnreal.mp
        (Metric.tendsto_inr_iff.mp (hg.tendsto_pow_smul o))) rNN)
    set k : ℕ := max k₁ 1
    have hmem := hq_pow k (lt_of_lt_of_le Nat.one_pos (le_max_right k₁ 1))
    rw [Metric.mem_gromovNbhd_iff] at hmem
    have htri := Metric.min_extGromovProduct_le hδ o
      (Metric.GromovCompactification.inr o (hg.posFix o))
      (Metric.GromovCompactification.inl o ((g ^ k) • o))
      (Metric.GromovCompactification.inr o q)
    rw [Metric.extGromovProduct_comm o (Metric.GromovCompactification.inr o (hg.posFix o)) _]
      at htri
    have h1 : (rNN : ℝ≥0∞) <
        Metric.extGromovProduct o (Metric.GromovCompactification.inl o ((g ^ k) • o))
          (Metric.GromovCompactification.inr o (hg.posFix o)) :=
      hk₁ k (le_max_left k₁ 1)
    have h1' : ENNReal.ofReal rBig ≤ (rNN : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (by change rBig ≤ rBig + 2 * δ; linarith [hδ.nonneg])
    have hle_min : ENNReal.ofReal rBig ≤
        min (Metric.extGromovProduct o (Metric.GromovCompactification.inl o ((g ^ k) • o))
              (Metric.GromovCompactification.inr o (hg.posFix o)))
            (Metric.extGromovProduct o (Metric.GromovCompactification.inl o ((g ^ k) • o))
              (Metric.GromovCompactification.inr o q)) :=
      le_min (h1'.trans h1.le) hmem.le
    have ht_nonneg : 0 ≤ max t 0 := le_max_right t 0
    have hstrict : ENNReal.ofReal (max t 0) + ENNReal.ofReal (2 * δ) < ENNReal.ofReal rBig := by
      rw [← ENNReal.ofReal_add ht_nonneg (by linarith [hδ.nonneg])]
      have hmax_le : max t 0 ≤ r := max_le ht_le (by dsimp only [r]; linarith [hδ.nonneg, hr_pos])
      exact (ENNReal.ofReal_lt_ofReal_iff (by dsimp only [rBig]; linarith [hδ.nonneg, hr_pos])).mpr
        (by dsimp only [rBig]; linarith [hr_pos, hδ.nonneg])
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (le_max_left t 0))
      ((ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).mp
        (lt_of_lt_of_le hstrict (hle_min.trans htri)))
  have hpos_in_U : hc_lox.posFix o ∈ U := hrU _ (hfix_mem c hc_lox (ha.posFix o)
    (fun k hk ↦ by simpa only [smul_inl] using hpow_pos k hk)
    ((le_max_left rU rV).trans (le_max_left _ _) |>.trans
      (by dsimp only [r]; linarith [hδ.nonneg])))
  have hneg_in_V : hc_lox.negFix o ∈ V := hrV _ (by
    rw [← hc_lox.posFix_inv o]
    exact hfix_mem c⁻¹ hc_lox.inv (hb.negFix o)
      (fun k hk ↦ by simpa only [smul_inl] using hpow_neg k hk)
      ((le_max_right rU rV).trans (le_max_left _ _) |>.trans
        (by dsimp only [r]; linarith [hδ.nonneg])))
  exact ⟨c, hc_lox, hpos_in_U, hneg_in_V⟩

/-- **Hamann Density of Loxodromic Fixed-Point Pairs**: for a non-elementary acylindrical
isometric action on a Gromov hyperbolic geodesic space and any two open sets $U, V \subseteq
\partial_\infty X$ intersecting $\Lambda G$, there exists a loxodromic element $g \in G$ whose
attracting fixed point $g^\infty$ lies in $U$ and repelling fixed point $g^{-\infty}$ lies in
$V$. -/
public theorem IsAcylindrical.exists_isLoxodromic_mem_open [IsAcylindrical G X] {o : X}
    (hG : IsNonelementary G o) {U V : Set (Metric.GromovBoundary o)} (hU : IsOpen U) (hV : IsOpen V)
    (hULim : (U ∩ limitSet G o).Nonempty) (hVLim : (V ∩ limitSet G o).Nonempty) :
    ∃ g : G, ∃ hg : IsLoxodromic X g, hg.posFix o ∈ U ∧ hg.negFix o ∈ V := by
  obtain ⟨u, huU, huLim⟩ := hULim
  obtain ⟨v₀, hv₀V, hv₀Lim⟩ := hVLim
  obtain ⟨g₀, hg₀⟩ := IsAcylindrical.exists_isLoxodromic_of_nonempty_limitSet ⟨u, huLim⟩
  obtain ⟨s₁, hs₁⟩ := exists_smul_mem_open_of_mem_limitSet (hg₀.posFix_ne_negFix o) hU huU huLim
  obtain ⟨a, ha, haU⟩ : ∃ a : G, ∃ ha : IsLoxodromic X a, ha.posFix o ∈ U := by
    rcases hs₁ with hs1 | hs2
    · refine ⟨s₁ * g₀ * s₁⁻¹, hg₀.conj s₁, ?_⟩
      rw [hg₀.posFix_conj o s₁]; exact hs1
    · have hg₀_inv : IsLoxodromic X g₀⁻¹ := hg₀.inv
      refine ⟨s₁ * g₀⁻¹ * s₁⁻¹, hg₀_inv.conj s₁, ?_⟩
      rw [hg₀_inv.posFix_conj o s₁, hg₀.posFix_inv o]; exact hs2
  have hv_avoid : ∃ v ∈ V ∩ limitSet G o, v ∉ boundaryFixSet o a := by
    by_cases hv0_fix : v₀ ∈ boundaryFixSet o a
    · obtain ⟨w, hwLim, hwPos, hwNeg⟩ := hG.exists_mem_limitSet_ne_pair (ha.posFix o) (ha.negFix o)
      rcases Set.mem_insert_iff.mp ((ha.boundaryFixSet_eq_pair o).subset hv0_fix) with
        hv_pos | hv_neg
      · obtain ⟨rV, hrV⟩ := exists_gromovNbhd_subset_of_isOpen hV (hv_pos ▸ hv₀V)
        obtain ⟨rW, _, hrW⟩ := disjoint_gromovNbhd_of_ne hwNeg
        obtain ⟨N, hN⟩ := ha.exists_forall_smul_mem_gromovNbhd o rV rW
        set n : ℕ := max N 1
        have hn0 : n ≠ 0 := by omega
        have hw_not : Metric.GromovCompactification.inr o w ∉
            Metric.gromovNbhd o (ha.negFix o) rW :=
          Set.disjoint_left.mp hrW (mem_of_mem_nhds (Metric.gromovNbhd_mem_nhds o w rW))
        have hmemV : (a ^ n) • w ∈ V :=
          hrV _ (by simpa only [smul_inr] using hN n (le_max_left N 1) _ hw_not)
        have hnotFix : (a ^ n) • w ∉ boundaryFixSet o a := fun hfix ↦ by
          have hfix' : (a ^ n) • w ∈ boundaryFixSet o (a ^ (n : ℤ)) := by
            rw [boundaryFixSet_zpow_of_ne_zero ha o (Int.natCast_ne_zero.mpr hn0)]; exact hfix
          have hwfix : w ∈ boundaryFixSet o (a ^ (n : ℤ)) :=
            smul_left_cancel (a ^ (n : ℤ))
              (by simpa only [zpow_natCast, mem_boundaryFixSet_iff] using hfix')
          rw [boundaryFixSet_zpow_of_ne_zero ha o (Int.natCast_ne_zero.mpr hn0)] at hwfix
          rcases (ha.boundaryFixSet_eq_pair o).subset hwfix with rfl | rfl <;> tauto
        exact ⟨(a ^ n) • w, ⟨hmemV, (mem_limitSet_smul_iff (a ^ n)).mpr hwLim⟩, hnotFix⟩
      · rw [Set.mem_singleton_iff] at hv_neg
        obtain ⟨rV, hrV⟩ := exists_gromovNbhd_subset_of_isOpen hV (hv_neg ▸ hv₀V)
        obtain ⟨rW, _, hrW⟩ := disjoint_gromovNbhd_of_ne hwPos
        obtain ⟨N, hN⟩ := ha.inv.exists_forall_smul_mem_gromovNbhd o rV rW
        rw [ha.posFix_inv o, ha.negFix_inv o] at hN
        set n : ℕ := max N 1
        have hn0 : n ≠ 0 := by omega
        have hw_not : Metric.GromovCompactification.inr o w ∉
            Metric.gromovNbhd o (ha.posFix o) rW :=
          Set.disjoint_left.mp hrW (mem_of_mem_nhds (Metric.gromovNbhd_mem_nhds o w rW))
        have hmemV : (a⁻¹ ^ n) • w ∈ V :=
          hrV _ (by simpa only [smul_inr] using hN n (le_max_left N 1) _ hw_not)
        have hnotFix : (a⁻¹ ^ n) • w ∉ boundaryFixSet o a := fun hfix ↦ by
          rw [← boundaryFixSet_inv o a] at hfix
          have hfix' : (a⁻¹ ^ n) • w ∈ boundaryFixSet o (a⁻¹ ^ (n : ℤ)) := by
            rw [boundaryFixSet_zpow_of_ne_zero ha.inv o (Int.natCast_ne_zero.mpr hn0)]; exact hfix
          have hwfix : w ∈ boundaryFixSet o (a⁻¹ ^ (n : ℤ)) :=
            smul_left_cancel (a⁻¹ ^ (n : ℤ))
              (by simpa only [zpow_natCast, mem_boundaryFixSet_iff] using hfix')
          rw [boundaryFixSet_zpow_of_ne_zero ha.inv o (Int.natCast_ne_zero.mpr hn0),
            boundaryFixSet_inv] at hwfix
          rcases (ha.boundaryFixSet_eq_pair o).subset hwfix with rfl | rfl <;> tauto
        exact ⟨(a⁻¹ ^ n) • w, ⟨hmemV, (mem_limitSet_smul_iff (a⁻¹ ^ n)).mpr hwLim⟩, hnotFix⟩
    · exact ⟨v₀, ⟨hv₀V, hv₀Lim⟩, hv0_fix⟩
  obtain ⟨v, ⟨hvV, hvLim⟩, hvNotFix⟩ := hv_avoid
  let V' : Set (Metric.GromovBoundary o) := V ∩ (boundaryFixSet o a)ᶜ
  have hV' : IsOpen V' := hV.inter (isClosed_boundaryFixSet o a).isOpen_compl
  obtain ⟨s₂, hs₂⟩ := exists_smul_mem_open_of_mem_limitSet (ha.posFix_ne_negFix o) hV'
    ⟨hvV, hvNotFix⟩ hvLim
  obtain ⟨b, hb, hbV, hbNotFix⟩ :
      ∃ b : G, ∃ hb : IsLoxodromic X b, hb.negFix o ∈ V ∧ hb.negFix o ∉ boundaryFixSet o a := by
    rcases hs₂ with hs1 | hs2
    · refine ⟨s₂ * a⁻¹ * s₂⁻¹, ha.inv.conj s₂, ?_, ?_⟩
      · rw [ha.inv.negFix_conj o s₂, ha.negFix_inv o]; exact hs1.1
      · rw [ha.inv.negFix_conj o s₂, ha.negFix_inv o]; exact hs1.2
    · refine ⟨s₂ * a * s₂⁻¹, ha.conj s₂, ?_, ?_⟩
      · rw [ha.negFix_conj o s₂]; exact hs2.1
      · rw [ha.negFix_conj o s₂]; exact hs2.2
  have hdisj_ab : Disjoint (boundaryFixSet o a) (boundaryFixSet o b) := by
    rcases IsAcylindrical.boundaryFixSet_disjoint_or_eq o ha hb with h | h
    · exact h
    · exact absurd (h ▸ hb.smul_negFix o) hbNotFix
  exact exists_isLoxodromic_of_isLoxodromic_mul_pow ha hb hdisj_ab hU hV haU hbV

/-- For a non-elementary acylindrical isometric action on a Gromov hyperbolic geodesic space,
`MulAction.limitSet G o` is preperfect (contains no isolated points). -/
public theorem IsAcylindrical.preperfect_limitSet [IsAcylindrical G X] {o : X}
    (hG : IsNonelementary G o) : Preperfect (limitSet G o) := by
  rw [preperfect_iff_nhds]
  intro x hx U hU
  obtain ⟨W, hWU, hWopen, hxW⟩ := mem_nhds_iff.mp hU
  obtain ⟨g, hg, hpos, hneg⟩ := IsAcylindrical.exists_isLoxodromic_mem_open hG
    hWopen hWopen ⟨x, hxW, hx⟩ ⟨x, hxW, hx⟩
  by_cases hxp : hg.posFix o = x
  · exact ⟨hg.negFix o, ⟨hWU hneg, hg.negFix_mem_limitSet o⟩,
      hxp ▸ (hg.posFix_ne_negFix o).symm⟩
  · exact ⟨hg.posFix o, ⟨hWU hpos, hg.posFix_mem_limitSet o⟩, hxp⟩

/-- For a non-elementary acylindrical isometric action on a Gromov hyperbolic geodesic space,
`MulAction.limitSet G o` is a perfect subset of $\partial_\infty X$. -/
public theorem IsAcylindrical.perfect_limitSet [IsAcylindrical G X] {o : X}
    (hG : IsNonelementary G o) : Perfect (limitSet G o) :=
  ⟨isClosed_limitSet o, IsAcylindrical.preperfect_limitSet hG⟩

/-- For a non-elementary acylindrical isometric action on a Gromov hyperbolic geodesic space,
the subspace subtype `↥(MulAction.limitSet G o)` is a `PerfectSpace`. -/
public theorem IsAcylindrical.perfectSpace_limitSet [IsAcylindrical G X] {o : X}
    (hG : IsNonelementary G o) : PerfectSpace (limitSet G o) :=
  ⟨preperfect_iff_nhds.mpr fun x _ U hU ↦ by
    rw [nhds_subtype, mem_comap] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    obtain ⟨y, ⟨hyV, hyLim⟩, hyne⟩ :=
      preperfect_iff_nhds.mp (IsAcylindrical.preperfect_limitSet hG) x.val x.property V hV
    exact ⟨⟨y, hyLim⟩, ⟨hVU hyV, Set.mem_univ _⟩, fun h ↦ hyne (congrArg Subtype.val h)⟩⟩

/-- For a non-elementary acylindrical isometric action on a Gromov hyperbolic geodesic space,
`MulAction.limitSet G o` has no isolated points: every open neighborhood of any $p \in \Lambda G$
contains a distinct point $q \in \Lambda G \setminus \{p\}$. -/
public theorem IsAcylindrical.noIsolatedPoints_limitSet [IsAcylindrical G X] {o : X}
    (hG : IsNonelementary G o) :
    ∀ p ∈ limitSet G o, ∀ U : Set (Metric.GromovBoundary o), IsOpen U → p ∈ U →
      ∃ q ∈ U ∩ limitSet G o, q ≠ p := fun p hp U hU hpU ↦
  (preperfect_iff_nhds.mp (IsAcylindrical.preperfect_limitSet hG)) p hp U (hU.mem_nhds hpU)

end GeodesicHamannDensity

end HamannDensity

/-! ### Pointwise Boundary Stabilizers and DGO Theorem 6.14 -/

section BoundaryKernelAndDGO

section BoundaryPointwiseStabilizers

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X]
  [IsIsometricSMul G X] [Metric.IsGromovHyperbolic X]

variable (G) in
/-- Pointwise stabilizer subgroup $\mathrm{PStab}_G(\partial_\infty X)$ of elements fixing every
point of $\partial_\infty X$. -/
@[expose] public def boundaryPointwiseStabilizer (o : X) : Subgroup G where
  carrier := {g : G | ∀ p : Metric.GromovBoundary o, g • p = p}
  mul_mem' ha hb p := by rw [mul_smul, hb p, ha p]
  one_mem' p := one_smul G p
  inv_mem' ha p := inv_smul_eq_iff.mpr (ha p).symm

variable (G) in
/-- Definitional unfolding of `PaperLib.MulAction.boundaryPointwiseStabilizer`. -/
public theorem boundaryPointwiseStabilizer_def (o : X) :
    (boundaryPointwiseStabilizer G o : Set G) =
      {g : G | ∀ p : Metric.GromovBoundary o, g • p = p} := rfl

/-- Membership characterization for `PaperLib.MulAction.boundaryPointwiseStabilizer`. -/
@[grind =]
public theorem mem_boundaryPointwiseStabilizer_iff {o : X} {g : G} :
    g ∈ boundaryPointwiseStabilizer G o ↔ ∀ p : Metric.GromovBoundary o, g • p = p := Iff.rfl

/-- `PaperLib.MulAction.boundaryPointwiseStabilizer G o` is a normal subgroup of $G$. -/
public instance normal_boundaryPointwiseStabilizer (o : X) :
    (boundaryPointwiseStabilizer G o).Normal where
  conj_mem k hk g p := by
    rw [mul_smul, mul_smul, hk (g⁻¹ • p), smul_inv_smul]

variable (G) in
/-- Pointwise stabilizer subgroup
$\mathrm{PStab}_G(\Lambda G)$ of elements fixing every point of the limit set $\Lambda G$. -/
@[expose] public def limitSetPointwiseStabilizer (o : X) : Subgroup G where
  carrier := {g : G | ∀ p ∈ limitSet G o, g • p = p}
  mul_mem' ha hb p hp := by rw [mul_smul, hb p hp, ha p hp]
  one_mem' p _ := one_smul G p
  inv_mem' ha p hp := inv_smul_eq_iff.mpr (ha p hp).symm

variable (G) in
/-- Definitional unfolding of `PaperLib.MulAction.limitSetPointwiseStabilizer`. -/
public theorem limitSetPointwiseStabilizer_def (o : X) :
    (limitSetPointwiseStabilizer G o : Set G) =
      {g : G | ∀ p ∈ limitSet G o, g • p = p} := rfl

/-- Membership characterization for `PaperLib.MulAction.limitSetPointwiseStabilizer`. -/
@[grind =]
public theorem mem_limitSetPointwiseStabilizer_iff {o : X} {g : G} :
    g ∈ limitSetPointwiseStabilizer G o ↔ ∀ p ∈ limitSet G o, g • p = p := Iff.rfl

/-- `PaperLib.MulAction.limitSetPointwiseStabilizer G o` is a normal subgroup of $G$. -/
public instance normal_limitSetPointwiseStabilizer (o : X) :
    (limitSetPointwiseStabilizer G o).Normal where
  conj_mem k hk g p hp := by
    rw [mul_smul, mul_smul, hk (g⁻¹ • p) ((mem_limitSet_smul_iff g⁻¹).mpr hp), smul_inv_smul]

/-- Pointwise fixators of $\partial_\infty X$ fix $\Lambda G$ pointwise. -/
public theorem boundaryPointwiseStabilizer_le_limitSetPointwiseStabilizer (o : X) :
    boundaryPointwiseStabilizer G o ≤ limitSetPointwiseStabilizer G o :=
  fun _ hg p _ ↦ hg p

end BoundaryPointwiseStabilizers

section LoxodromicZpowHelper

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]

private lemma isLoxodromic_of_zpow {g : G} {k : ℤ} (hk : k ≠ 0)
    (hgk : IsLoxodromic X (g ^ k)) : IsLoxodromic X g := by
  obtain ⟨x₀, hx₀⟩ := hgk
  refine ⟨x₀, ?_⟩
  rw [stableTranslationLength_zpow] at hx₀
  exact pos_of_mul_pos_right hx₀ (abs_pos.mpr (Int.cast_ne_zero.mpr hk)).le

end LoxodromicZpowHelper

section AcylindricalStabilizersAndDGO

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X]
  [IsIsometricSMul G X] [Metric.IsGromovHyperbolic X] [TauCeti.IsGeodesicSpace X]

/-- For an acylindrical isometric action on a Gromov hyperbolic geodesic space, any subgroup
$H \le G$ fixing three pairwise distinct boundary points $p_1, p_2, p_3 \in \partial_\infty X$
pointwise is finite. -/
public theorem IsAcylindrical.finite_of_forall_smul_eq_three [IsAcylindrical G X] {o : X}
    {p₁ p₂ p₃ : Metric.GromovBoundary o}
    (hp12 : p₁ ≠ p₂) (hp13 : p₁ ≠ p₃) (hp23 : p₂ ≠ p₃)
    (H : Subgroup G) (hH : ∀ h ∈ H, h • p₁ = p₁ ∧ h • p₂ = p₂ ∧ h • p₃ = p₃) :
    Finite H := by
  classical
  let P := pairStabilizer G o p₁ p₂
  let φ : H →* P :=
    { toFun := fun h ↦ ⟨h.val, mem_pairStabilizer_iff_or.mpr
        (Or.inl ⟨(hH h.val h.property).1, (hH h.val h.property).2.1⟩)⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hφ : Function.Injective φ :=
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : P → G) h)
  rcases IsAcylindrical.pairStabilizer_virtuallyCyclic_or_finite (G := G) hp12 with
    ⟨_, ⟨g, hg⟩⟩ | hfin
  · obtain ⟨C, ⟨q, hq⟩, hC⟩ := Group.IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex P
    have hq_gen : ∀ z : P, z ∈ C → ∃ k : ℤ, q.val ^ k = z := fun z hz ↦ by
      obtain ⟨k, hk⟩ := hq ⟨z, hz⟩
      exact ⟨k, by simpa only [Subgroup.coe_zpow] using congrArg Subtype.val hk⟩
    have hpowC : ∃ d : ℕ, 0 < d ∧ g ^ d ∈ C := by
      obtain ⟨i, j, hij, heq⟩ :=
        Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ QuotientGroup.mk (g ^ n) : ℕ → P ⧸ C)
      wlog hij' : i < j generalizing i j
      · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hij') hij.symm)
      have hmem : (g ^ i)⁻¹ * g ^ j ∈ C := QuotientGroup.eq.mp heq
      have hsub : (g ^ i)⁻¹ * g ^ j = g ^ (j - i) := by
        rw [← zpow_natCast, ← zpow_neg, ← zpow_natCast, ← zpow_add,
          neg_add_eq_sub, ← Int.ofNat_sub hij'.le, zpow_natCast]
      exact ⟨j - i, Nat.sub_pos_of_lt hij', hsub ▸ hmem⟩
    obtain ⟨d, hd, hgdC⟩ := hpowC
    obtain ⟨n₀, hn₀⟩ := hq_gen (g ^ d) hgdC
    have hn0_ne : n₀ ≠ 0 := fun h0 ↦ by
      rw [h0, zpow_zero] at hn₀
      exact hg.not_isOfFinOrder
        (isOfFinOrder_iff_pow_eq_one.mpr ⟨d, hd, congrArg Subtype.val hn₀.symm⟩)
    have hfix_g : boundaryFixSet o g.val = {p₁, p₂} := by
      have hg2_lox : IsLoxodromic X (g.val ^ 2) := by
        rw [← zpow_natCast]; exact hg.zpow (by norm_num)
      have hp12_g2 : p₁ ∈ boundaryFixSet o (g.val ^ 2) ∧ p₂ ∈ boundaryFixSet o (g.val ^ 2) := by
        rw [mem_boundaryFixSet_iff, mem_boundaryFixSet_iff, sq, mul_smul, mul_smul]
        rcases mem_pairStabilizer_iff_or.mp g.property with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
      have hfix2 : boundaryFixSet o (g.val ^ 2) = {p₁, p₂} := by
        ext z
        have h1 := (hg2_lox.boundaryFixSet_eq_pair o).subset hp12_g2.1
        have h2 := (hg2_lox.boundaryFixSet_eq_pair o).subset hp12_g2.2
        refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
        · have hz' := (hg2_lox.boundaryFixSet_eq_pair o).subset hz
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
            rcases hz' with hz' | hz' <;> simp_all
        · rcases hz with rfl | rfl <;> tauto
      rw [← boundaryFixSet_zpow_of_ne_zero hg o (by norm_num : (2 : ℤ) ≠ 0), zpow_two, ← sq, hfix2]
    let K : Subgroup H := C.comap φ
    have hK_bot : K = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨m, hm⟩ := hq_gen (φ x) hx
      by_cases hm0 : m = 0
      · subst hm0; rw [zpow_zero] at hm
        exact hφ hm.symm
      · exfalso
        have hpow_eq : (x.val : G) ^ n₀ = g.val ^ ((d : ℤ) * m) := by
          have h1 : (q.val.val : G) ^ m = (x.val : G) := congrArg (fun u : P ↦ u.val) hm
          have h2 : (q.val.val : G) ^ n₀ = g.val ^ d := congrArg (fun u : P ↦ u.val) hn₀
          calc (x.val : G) ^ n₀ = ((q.val.val : G) ^ m) ^ n₀ := by rw [h1]
            _ = (q.val.val : G) ^ (m * n₀) := (zpow_mul _ _ _).symm
            _ = (q.val.val : G) ^ (n₀ * m) := by rw [mul_comm]
            _ = ((q.val.val : G) ^ n₀) ^ m := zpow_mul _ _ _
            _ = (g.val ^ d) ^ m := by rw [h2]
            _ = g.val ^ ((d : ℤ) * m) := by rw [← zpow_natCast, ← zpow_mul]
        have hdm_ne : (d : ℤ) * m ≠ 0 := mul_ne_zero (Int.natCast_ne_zero.mpr (by omega)) hm0
        have hx_lox : IsLoxodromic X (x.val : G) :=
          isLoxodromic_of_zpow hn0_ne (hpow_eq ▸ hg.zpow hdm_ne)
        have hfix_x : boundaryFixSet o (x.val : G) = {p₁, p₂} := by
          rw [← boundaryFixSet_zpow_of_ne_zero hx_lox o hn0_ne, hpow_eq,
            boundaryFixSet_zpow_of_ne_zero hg o hdm_ne, hfix_g]
        have hp3_mem : p₃ ∈ boundaryFixSet o (x.val : G) := (hH x.val x.property).2.2
        rw [hfix_x] at hp3_mem
        rcases hp3_mem with h31 | h32
        · exact hp13 h31.symm
        · exact hp23 h32.symm
    have hK_fin : Finite K := by rw [hK_bot]; infer_instance
    exact K.finite_iff_finite_and_finiteIndex.mpr ⟨hK_fin, inferInstance⟩
  · exact Finite.of_injective φ hφ

/-- If an acylindrical isometric action on a Gromov hyperbolic geodesic space has at least three
pairwise distinct boundary points, then `PaperLib.MulAction.boundaryPointwiseStabilizer G o` is
finite. -/
public theorem IsAcylindrical.finite_boundaryPointwiseStabilizer [IsAcylindrical G X] {o : X}
    (h3 : ∃ p₁ p₂ p₃ : Metric.GromovBoundary o, p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃) :
    Finite (boundaryPointwiseStabilizer G o) := by
  obtain ⟨p₁, p₂, p₃, hp12, hp13, hp23⟩ := h3
  exact IsAcylindrical.finite_of_forall_smul_eq_three hp12 hp13 hp23
    (boundaryPointwiseStabilizer G o) fun h hh ↦ ⟨hh p₁, hh p₂, hh p₃⟩

/-- Cardinality formulation (`3 ≤ Set.ncard Set.univ`) of
`PaperLib.MulAction.IsAcylindrical.finite_boundaryPointwiseStabilizer`. -/
public theorem IsAcylindrical.finite_boundaryPointwiseStabilizer_of_three_le [IsAcylindrical G X]
    {o : X} (h3 : 3 ≤ (Set.univ : Set (Metric.GromovBoundary o)).ncard) :
    Finite (boundaryPointwiseStabilizer G o) := by
  obtain ⟨p₁, _⟩ := Set.nonempty_of_ncard_ne_zero (by omega :
    (Set.univ : Set (Metric.GromovBoundary o)).ncard ≠ 0)
  obtain ⟨p₂, _, hp12⟩ := Set.exists_ne_of_one_lt_ncard (by omega :
    1 < (Set.univ : Set (Metric.GromovBoundary o)).ncard) p₁
  have hfin : ({p₁, p₂} : Set (Metric.GromovBoundary o)).Finite := Set.toFinite _
  have hsub : ¬ ((Set.univ : Set (Metric.GromovBoundary o)) ⊆ {p₁, p₂}) := fun h ↦ by
    have hle := Set.ncard_le_ncard h hfin
    have h2 : ({p₁, p₂} : Set (Metric.GromovBoundary o)).ncard ≤ 2 :=
      (Set.ncard_insert_le p₁ {p₂}).trans (by simp)
    omega
  obtain ⟨p₃, _, hp3⟩ := Set.not_subset.mp hsub
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hp3
  exact IsAcylindrical.finite_boundaryPointwiseStabilizer
    ⟨p₁, p₂, p₃, hp12.symm, Ne.symm hp3.1, Ne.symm hp3.2⟩

/-- For any non-elementary acylindrical isometric action on a Gromov hyperbolic geodesic space,
`PaperLib.MulAction.limitSetPointwiseStabilizer G o` (and hence
`PaperLib.MulAction.boundaryPointwiseStabilizer G o`) is finite. -/
public theorem IsAcylindrical.finite_limitSetPointwiseStabilizer [IsAcylindrical G X] {o : X}
    (hG : IsNonelementary G o) : Finite (limitSetPointwiseStabilizer G o) := by
  obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, hp12, hp13, hp23⟩ := hG.exists_three_distinct
  exact IsAcylindrical.finite_of_forall_smul_eq_three hp12 hp13 hp23
    (limitSetPointwiseStabilizer G o) fun h hh ↦ ⟨hh p₁ hp₁, hh p₂ hp₂, hh p₃ hp₃⟩

/-- **Dahmani–Guirardel–Osin Theorem 6.14 (Maximal Finite Normal Subgroup)**: for a non-elementary
acylindrical isometric action on a Gromov hyperbolic geodesic space, every finite normal subgroup
$K \trianglelefteq G$ acts trivially on $\Lambda G$, i.e., $K \le
\mathrm{PStab}_G(\Lambda G)$. In particular, $\mathrm{PStab}_G(\Lambda G)$ is the unique
maximal finite normal subgroup of $G$. -/
public theorem IsAcylindrical.le_limitSetPointwiseStabilizer_of_finite_normal
    [IsAcylindrical G X] {o : X} (hG : IsNonelementary G o) (K : Subgroup G) [K.Normal]
    (hK : Finite K) :
    K ≤ limitSetPointwiseStabilizer G o := by
  intro k hk p hp
  by_contra hkp
  obtain ⟨δ, hδ⟩ := Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
  have hfin : Metric.boundaryGromovProduct o p (k • p) ≠ ⊤ :=
    (Metric.boundaryGromovProduct_eq_top_iff o p (k • p)).not.mpr (Ne.symm hkp)
  let r₀ : ℝ := (Metric.boundaryGromovProduct o p (k • p)).toReal + 2 * δ + 1
  let r₁ : ℝ := r₀ + dist o (k • o) + 1
  obtain ⟨Utilde, hUtilde_sub, hUtilde_open, hp_Utilde⟩ :=
    mem_nhds_iff.mp (Metric.gromovNbhd_mem_nhds o p r₁)
  let U : Set (Metric.GromovBoundary o) := Metric.GromovCompactification.inr o ⁻¹' Utilde
  have hU_open : IsOpen U := hUtilde_open.preimage (Metric.isClosedEmbedding_inr o).continuous
  have hpU : p ∈ U := hp_Utilde
  have hkU : ∀ x ∈ U, k • x ∉ U := fun x hxU hkxU ↦ by
    have hxNb : Metric.GromovCompactification.inr o x ∈ Metric.gromovNbhd o p r₁ := hUtilde_sub hxU
    have hkxNb : Metric.GromovCompactification.inr o (k • x) ∈ Metric.gromovNbhd o p r₁ :=
      hUtilde_sub hkxU
    have hr0_nn : 0 ≤ r₀ := by
      dsimp only [r₀]
      linarith [ENNReal.toReal_nonneg (a := Metric.boundaryGromovProduct o p (k • p)), hδ.nonneg]
    have hd_nn : 0 ≤ dist o (k • o) := dist_nonneg
    have hkx0 : ENNReal.ofReal r₀ < Metric.extGromovProduct o
        (Metric.GromovCompactification.inr o p) (Metric.GromovCompactification.inr o (k • x)) := by
      rw [Metric.extGromovProduct_comm]
      exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by dsimp only [r₁]; linarith))
        (Metric.mem_gromovNbhd_iff.mp hkxNb)
    have hkx_kp : ENNReal.ofReal r₀ < Metric.extGromovProduct o
        (Metric.GromovCompactification.inr o (k • x))
        (Metric.GromovCompactification.inr o (k • p)) := by
      have hle := extGromovProduct_le_smul o k
        (Metric.GromovCompactification.inr o x) (Metric.GromovCompactification.inr o p)
      rw [smul_inr, smul_inr] at hle
      have hstrict : ENNReal.ofReal r₀ + ENNReal.ofReal (dist o (k • o)) < ENNReal.ofReal r₁ := by
        rw [← ENNReal.ofReal_add hr0_nn hd_nn]
        exact (ENNReal.ofReal_lt_ofReal_iff (by dsimp only [r₁]; linarith)).mpr
          (by dsimp only [r₁]; linarith)
      exact (ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).mp
        (lt_of_lt_of_le (hstrict.trans (Metric.mem_gromovNbhd_iff.mp hxNb)) hle)
    have htri := Metric.min_extGromovProduct_le hδ o (Metric.GromovCompactification.inr o p)
      (Metric.GromovCompactification.inr o (k • x)) (Metric.GromovCompactification.inr o (k • p))
    have hsum := lt_of_lt_of_le (lt_min hkx0 hkx_kp) htri
    rw [Metric.extGromovProduct_inr_inr, ← ENNReal.ofReal_toReal hfin,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by linarith [hδ.nonneg])] at hsum
    have hsum' := (ENNReal.ofReal_lt_ofReal_iff'.mp hsum).1
    dsimp only [r₀] at hsum'; linarith
  obtain ⟨q, ⟨hqU, hqLim⟩, _⟩ := IsAcylindrical.noIsolatedPoints_limitSet hG p hp U hU_open hpU
  obtain ⟨h, hh, hpos_U, hneg_U⟩ := IsAcylindrical.exists_isLoxodromic_mem_open hG
    hU_open hU_open ⟨p, hpU, hp⟩ ⟨q, hqU, hqLim⟩
  obtain ⟨m, n, hmn, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦
    (⟨h ^ n * k * (h ^ n)⁻¹, ‹K.Normal›.conj_mem k hk (h ^ n)⟩ : K))
  wlog hlt : m < n generalizing m n
  · exact this n m hmn.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)
  set d : ℕ := n - m
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hlt
  have hd_ne : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
  have hcomm : h ^ d * k = k * h ^ d := by
    have heq' : h ^ m * k * (h ^ m)⁻¹ = h ^ n * k * (h ^ n)⁻¹ := congrArg Subtype.val heq
    have hsplit : h ^ n = h ^ m * h ^ d := by rw [← pow_add, Nat.add_sub_cancel' hlt.le]
    calc h ^ d * k
        = (h ^ m)⁻¹ * (h ^ n * k * (h ^ n)⁻¹) * h ^ n := by rw [hsplit]; group
      _ = (h ^ m)⁻¹ * (h ^ m * k * (h ^ m)⁻¹) * h ^ n := by rw [← heq']
      _ = k * h ^ d := by rw [hsplit]; group
  have hh_d : (h ^ d) • hh.posFix o = hh.posFix o := by
    rw [← zpow_natCast]
    exact boundaryFixSet_subset_boundaryFixSet_zpow o h d (hh.smul_posFix o)
  have hk_fix : k • hh.posFix o ∈ boundaryFixSet o (h ^ (d : ℤ)) := by
    rw [mem_boundaryFixSet_iff, zpow_natCast, ← mul_smul, hcomm, mul_smul, hh_d]
  rw [boundaryFixSet_zpow_of_ne_zero hh o hd_ne, hh.boundaryFixSet_eq_pair o] at hk_fix
  rcases hk_fix with h1 | h2
  · exact hkU (hh.posFix o) hpos_U (by rwa [h1])
  · exact hkU (hh.posFix o) hpos_U (by rwa [h2])

/-- For a non-elementary acylindrical isometric action on a Gromov hyperbolic geodesic space,
`PaperLib.MulAction.limitSetPointwiseStabilizer G o` is the unique maximal finite normal subgroup
of $G$: a normal subgroup $K \trianglelefteq G$ is finite if and only if
$K \le \mathrm{PStab}_G(\Lambda G)$. -/
public theorem IsAcylindrical.finite_normal_iff_le_limitSetPointwiseStabilizer
    [IsAcylindrical G X] {o : X} (hG : IsNonelementary G o) (K : Subgroup G) [K.Normal] :
    Finite K ↔ K ≤ limitSetPointwiseStabilizer G o :=
  ⟨fun hK ↦ IsAcylindrical.le_limitSetPointwiseStabilizer_of_finite_normal hG K hK,
   fun hle ↦ @Finite.of_injective K (limitSetPointwiseStabilizer G o)
     (IsAcylindrical.finite_limitSetPointwiseStabilizer hG)
     (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)⟩

end AcylindricalStabilizersAndDGO

end BoundaryKernelAndDGO

/-! ### Concrete Positive and Negative Witnesses -/

section Witnesses

open scoped IntTranslationReal

/-- Explicit classification of the limit set of `Multiplicative ℤ` acting on `ℝ` by translations:
$\Lambda(\mathbb{Z}) = \{\mathrm{ofAdd}(1)^\infty, \mathrm{ofAdd}(1)^{-\infty}\}$. -/
public theorem limitSet_int_real_eq :
    limitSet (Multiplicative ℤ) (0 : ℝ) =
      {isLoxodromic_ofAdd_one_real.posFix 0, isLoxodromic_ofAdd_one_real.negFix 0} := by
  ext ξ
  refine ⟨fun hξ ↦ ?_, fun hξ ↦ ?_⟩
  · obtain ⟨u, hu⟩ := mem_limitSet_iff_exists_seq.mp hξ
    obtain ⟨hu_seq, _⟩ := Metric.tendsto_inl_inr_iff.mp hu
    obtain ⟨N₀, hN₀⟩ := hu_seq 1
    have hprod_pos : ∀ {x y : ℝ}, 1 ≤ Metric.gromovProduct (0 : ℝ) x y →
        (0 ≤ x → 0 ≤ y) ∧ (x ≤ 0 → y ≤ 0) := fun {x y} hxy ↦ by
      rw [Metric.gromovProduct_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq] at hxy
      constructor
      · intro hx; by_contra! hy
        rw [zero_sub, abs_neg, abs_of_nonneg hx, zero_sub, abs_neg, abs_of_neg hy,
          abs_of_pos (by linarith)] at hxy
        linarith
      · intro hx; by_contra! hy
        rw [zero_sub, abs_neg, abs_of_nonpos hx, zero_sub, abs_neg, abs_of_pos hy,
          abs_of_neg (by linarith)] at hxy
        linarith
    have hmatch : ∀ (g : Multiplicative ℤ) (p : Metric.GromovBoundary (0 : ℝ))
        (ht : Tendsto (fun n ↦ Metric.GromovCompactification.inl (0 : ℝ) ((g ^ n) • (0 : ℝ)))
          atTop (𝓝 (Metric.GromovCompactification.inr 0 p)))
        (hpw : ∀ k : ℕ, 0 ≤ (g ^ k) • (0 : ℝ))
        (hmono : ∀ m ≥ N₀, 0 ≤ u m • (0 : ℝ)), ξ = p := fun g p ht hpw hmono ↦ by
      refine Metric.GromovCompactification.inr_inj.mp (tendsto_nhds_unique hu ?_)
      refine Metric.tendsto_inr_iff.mpr (ENNReal.tendsto_nhds_top_iff_nnreal.mpr fun B ↦ ?_)
      have hB_pos : (0 : ℝ) < (B : ℝ) + 1 := by positivity
      obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp
        ((ENNReal.tendsto_nhds_top_iff_nnreal.mp (Metric.tendsto_inr_iff.mp ht)) (B + 1))
      obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp
        ((ENNReal.tendsto_nhds_top_iff_nnreal.mp (Metric.tendsto_inr_iff.mp hu)) (B + 1))
      refine eventually_atTop.mpr ⟨max N₀ M₂, fun m hm ↦ ?_⟩
      have hm_nn := hmono m ((le_max_left N₀ M₂).trans hm)
      obtain ⟨k, hk⟩ := exists_nat_ge (max (M₁ : ℝ) ((B : ℝ) + 1))
      have hgp_le : ENNReal.ofReal ((B : ℝ) + 1) ≤ ENNReal.ofReal (Metric.gromovProduct (0 : ℝ)
          (u m • (0 : ℝ)) ((g ^ k) • (0 : ℝ))) := by
        have hdm : (B : ℝ) + 1 < u m • (0 : ℝ) := by
          have hlt := lt_of_lt_of_le (hM₂ m ((le_max_right N₀ M₂).trans hm))
            (Metric.extGromovProduct_inl_le_dist (0 : ℝ) (u m • (0 : ℝ)) _)
          rw [Real.dist_eq, zero_sub, abs_neg, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_add,
            NNReal.coe_one] at hlt
          have hlt' := (ENNReal.ofReal_lt_ofReal_iff'.mp hlt).1
          rwa [abs_of_nonneg hm_nn] at hlt'
        have hdk : (B : ℝ) + 1 < (g ^ k) • (0 : ℝ) := by
          have hk' := lt_of_lt_of_le (hM₁ k (Nat.cast_le.mp ((le_max_left _ _).trans hk)))
            (Metric.extGromovProduct_inl_le_dist (0 : ℝ) ((g ^ k) • (0 : ℝ)) _)
          rw [Real.dist_eq, zero_sub, abs_neg, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_add,
            NNReal.coe_one] at hk'
          have hk'' := (ENNReal.ofReal_lt_ofReal_iff'.mp hk').1
          rwa [abs_of_nonneg (hpw k)] at hk''
        rw [Metric.gromovProduct_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq,
          zero_sub, abs_neg, abs_of_nonneg hm_nn, zero_sub, abs_neg, abs_of_nonneg (hpw k)]
        rcases le_total (u m • (0 : ℝ)) ((g ^ k) • (0 : ℝ)) with hmk | hkm
        · rw [abs_of_nonpos (sub_nonpos.mpr hmk)]; exact ENNReal.ofReal_le_ofReal (by linarith)
        · rw [abs_of_nonneg (sub_nonneg.mpr hkm)]; exact ENNReal.ofReal_le_ofReal (by linarith)
      have hmin := Metric.min_extGromovProduct_le Metric.isGromovHyperbolicWith_zero_real (0 : ℝ)
        (Metric.GromovCompactification.inl 0 (u m • (0 : ℝ)))
        (Metric.GromovCompactification.inl 0 ((g ^ k) • (0 : ℝ)))
        (Metric.GromovCompactification.inr 0 p)
      simp only [mul_zero, ENNReal.ofReal_zero, add_zero] at hmin
      have hright : ENNReal.ofReal ((B : ℝ) + 1) ≤ Metric.extGromovProduct (0 : ℝ)
          (Metric.GromovCompactification.inl 0 ((g ^ k) • (0 : ℝ)))
          (Metric.GromovCompactification.inr 0 p) := by
        have h1 := (hM₁ k (Nat.cast_le.mp ((le_max_left _ _).trans hk))).le
        rwa [← ENNReal.ofReal_coe_nnreal, NNReal.coe_add, NNReal.coe_one] at h1
      have hstrict : (B : ℝ≥0∞) < ENNReal.ofReal ((B : ℝ) + 1) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff hB_pos).mpr (by linarith)
      rw [Metric.extGromovProduct_inl_inl] at hmin
      exact hstrict.trans_le ((le_min hgp_le hright).trans hmin)
    rcases le_or_gt (0 : ℝ) (u N₀ • (0 : ℝ)) with hpos | hneg
    · exact Or.inl (hmatch (Multiplicative.ofAdd 1) (isLoxodromic_ofAdd_one_real.posFix 0)
        (isLoxodromic_ofAdd_one_real.tendsto_pow_smul 0)
        (fun k ↦ by
          rw [← zpow_natCast, ← ofAdd_zsmul, zsmul_one,
            IntTranslationReal.multiplicativeInt_smul_real, toAdd_ofAdd, add_zero]
          positivity)
        (fun m hm ↦ (hprod_pos (hN₀ N₀ le_rfl m hm)).1 hpos))
    · right
      refine Metric.GromovCompactification.inr_inj.mp (tendsto_nhds_unique hu ?_)
      refine Metric.tendsto_inr_iff.mpr (ENNReal.tendsto_nhds_top_iff_nnreal.mpr fun B ↦ ?_)
      have hB_pos : (0 : ℝ) < (B : ℝ) + 1 := by positivity
      obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp
        ((ENNReal.tendsto_nhds_top_iff_nnreal.mp
          (Metric.tendsto_inr_iff.mp (isLoxodromic_ofAdd_one_real.inv.tendsto_pow_smul 0))) (B + 1))
      obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp
        ((ENNReal.tendsto_nhds_top_iff_nnreal.mp (Metric.tendsto_inr_iff.mp hu)) (B + 1))
      refine eventually_atTop.mpr ⟨max N₀ M₂, fun m hm ↦ ?_⟩
      have hm_np := (hprod_pos (hN₀ N₀ le_rfl m ((le_max_left N₀ M₂).trans hm))).2 hneg.le
      obtain ⟨k, hk⟩ := exists_nat_ge (max (M₁ : ℝ) ((B : ℝ) + 1))
      have hpow_eq : ((Multiplicative.ofAdd (1 : ℤ))⁻¹ ^ k) • (0 : ℝ) = -(k : ℝ) := by
        rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← ofAdd_zsmul, zsmul_one,
          IntTranslationReal.multiplicativeInt_smul_real, toAdd_ofAdd, add_zero]
        simp
      have hgp_le : ENNReal.ofReal ((B : ℝ) + 1) ≤
          ENNReal.ofReal (Metric.gromovProduct (0 : ℝ) (u m • (0 : ℝ))
            (((Multiplicative.ofAdd (1 : ℤ))⁻¹ ^ k) • (0 : ℝ))) := by
        have hdm : (B : ℝ) + 1 < -(u m • (0 : ℝ)) := by
          have hlt := lt_of_lt_of_le (hM₂ m ((le_max_right N₀ M₂).trans hm))
            (Metric.extGromovProduct_inl_le_dist (0 : ℝ) (u m • (0 : ℝ)) _)
          rw [Real.dist_eq, zero_sub, abs_neg, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_add,
            NNReal.coe_one] at hlt
          have hlt' := (ENNReal.ofReal_lt_ofReal_iff'.mp hlt).1
          rwa [abs_of_nonpos hm_np] at hlt'
        have hkB : (B : ℝ) + 1 ≤ k := (le_max_right _ _).trans hk
        rw [hpow_eq, Metric.gromovProduct_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq,
          zero_sub, abs_neg, abs_of_nonpos hm_np, zero_sub, abs_neg,
          abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) k]), neg_neg, sub_neg_eq_add]
        rcases le_total (u m • (0 : ℝ)) (-(k : ℝ)) with hmk | hkm
        · rw [abs_of_nonpos (by linarith)]; exact ENNReal.ofReal_le_ofReal (by linarith)
        · rw [abs_of_nonneg (by linarith)]; exact ENNReal.ofReal_le_ofReal (by linarith)
      have hmin := Metric.min_extGromovProduct_le Metric.isGromovHyperbolicWith_zero_real (0 : ℝ)
        (Metric.GromovCompactification.inl 0 (u m • (0 : ℝ)))
        (Metric.GromovCompactification.inl 0 (((Multiplicative.ofAdd (1 : ℤ))⁻¹ ^ k) • (0 : ℝ)))
        (Metric.GromovCompactification.inr 0 (isLoxodromic_ofAdd_one_real.negFix 0))
      simp only [mul_zero, ENNReal.ofReal_zero, add_zero] at hmin
      have hright : ENNReal.ofReal ((B : ℝ) + 1) ≤ Metric.extGromovProduct (0 : ℝ)
          (Metric.GromovCompactification.inl 0 (((Multiplicative.ofAdd (1 : ℤ))⁻¹ ^ k) • (0 : ℝ)))
          (Metric.GromovCompactification.inr 0 (isLoxodromic_ofAdd_one_real.negFix 0)) := by
        have h1 := (hM₁ k (Nat.cast_le.mp ((le_max_left _ _).trans hk))).le
        rwa [← ENNReal.ofReal_coe_nnreal, NNReal.coe_add, NNReal.coe_one] at h1
      have hstrict : (B : ℝ≥0∞) < ENNReal.ofReal ((B : ℝ) + 1) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff hB_pos).mpr (by linarith)
      rw [Metric.extGromovProduct_inl_inl] at hmin
      exact hstrict.trans_le ((le_min hgp_le hright).trans hmin)
  · rcases hξ with rfl | rfl
    · exact isLoxodromic_ofAdd_one_real.posFix_mem_limitSet 0
    · exact isLoxodromic_ofAdd_one_real.negFix_mem_limitSet 0

/-- Negative witness: the translation action of `Multiplicative ℤ` on `ℝ` is elementary
(its limit set is finite, of cardinality `2`). -/
public theorem not_isNonelementary_int_real : ¬ IsNonelementary (Multiplicative ℤ) (0 : ℝ) := by
  rw [isNonelementary_iff, limitSet_int_real_eq, Set.not_infinite]
  exact Set.Finite.insert _ (Set.finite_singleton _)

/-- Cardinality witness: the limit set of `Multiplicative ℤ` on `ℝ` satisfies
`#(Λ(ℤ)) = 2 ≤ 2`. -/
public theorem limitSet_int_real_ncard_le_two :
    (limitSet (Multiplicative ℤ) (0 : ℝ)).ncard ≤ 2 := by
  rw [limitSet_int_real_eq]
  exact (Set.ncard_insert_le _ _).trans (by simp)

/-- Positive witness: every element of `Multiplicative ℤ` fixes both limit points in
`∂_∞ ℝ`, so `PaperLib.MulAction.limitSetPointwiseStabilizer (Multiplicative ℤ) (0 : ℝ) = ⊤`
(showing that elementary acylindrical actions can have infinite limit-set pointwise
stabilizer). -/
public theorem limitSetPointwiseStabilizer_int_real_eq_top :
    limitSetPointwiseStabilizer (Multiplicative ℤ) (0 : ℝ) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rw [mem_limitSetPointwiseStabilizer_iff, limitSet_int_real_eq]
  intro p hp
  have hfix : ∀ (a : Multiplicative ℤ) (ha : IsLoxodromic ℝ a),
      g • ha.posFix 0 = ha.posFix 0 := fun a ha ↦ by
    have heq : g * a * g⁻¹ = a := by rw [mul_comm g a, mul_inv_cancel_right]
    rw [← ha.posFix_conj 0 g]
    simp only [IsLoxodromic.posFix_def, heq]
  rcases hp with rfl | rfl
  · exact hfix (Multiplicative.ofAdd 1) isLoxodromic_ofAdd_one_real
  · rw [← isLoxodromic_ofAdd_one_real.posFix_inv 0]
    exact hfix (Multiplicative.ofAdd 1)⁻¹ isLoxodromic_ofAdd_one_real.inv

/-- Negative witness: any group action on a bounded Gromov hyperbolic space
has empty limit set and hence is not non-elementary. -/
public theorem not_isNonelementary_of_boundedSpace {G : Type*} {X : Type*} [Group G]
    [PseudoMetricSpace X] [MulAction G X] [Metric.IsGromovHyperbolic X] [BoundedSpace X]
    (o : X) :
    ¬ IsNonelementary G o := by
  intro hG
  obtain ⟨ξ, hξ⟩ := hG.nonempty_limitSet
  obtain ⟨u, hu⟩ := mem_limitSet_iff_exists_seq.mp hξ
  obtain ⟨R, hR⟩ :=
    Metric.isBounded_iff.mp ((Bornology.isBounded_univ (α := X)).mpr inferInstance)
  have hR_nn : 0 ≤ R := dist_self o ▸ hR (Set.mem_univ o) (Set.mem_univ o)
  let rNN : NNReal := ⟨R, hR_nn⟩
  obtain ⟨n, hn⟩ := eventually_atTop.mp
    ((ENNReal.tendsto_nhds_top_iff_nnreal.mp (Metric.tendsto_inr_iff.mp hu)) rNN)
  have hle := Metric.extGromovProduct_inl_le_dist o (u n • o)
    (Metric.GromovCompactification.inr o ξ)
  have hlt := hn n le_rfl
  rw [← ENNReal.ofReal_coe_nnreal] at hlt
  dsimp only [rNN] at hlt
  exact (lt_of_lt_of_le (hlt.trans_le hle)
    (ENNReal.ofReal_le_ofReal (hR (Set.mem_univ _) (Set.mem_univ o)))).false

end Witnesses

end PaperLib.MulAction
