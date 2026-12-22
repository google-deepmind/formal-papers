module

public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.Crossing
public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.Incidence
public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.KellyMoser
public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.Melchior
public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.ProjectiveExamples

import PaperLib.Geometry.Projective.TopologicalLineArrangements.CsimaSawyerDischarging
import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.Pseudoline

/-!
# The Csima–Sawyer Theorem for Crossing Pseudoline Arrangements

This module proves the Csima–Sawyer bound
(`PaperLib.LineArrangement.csima_sawyer_crossing_pseudoline_bound`) for finite non-pencil crossing
pseudoline arrangements not combinatorially isomorphic to the $7$-line Kelly–Moser configuration,
derives quantitative ordinary-vertex corollaries, and verifies unconditional base-case and
hypothesis-sharpness witnesses, all under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

- `PaperLib.LineArrangement.csima_sawyer_crossing_pseudoline_bound`: asserts
  $6 |\mathcal{A}| \le 13\, t_2(\mathcal{A})$ for every finite non-pencil crossing pseudoline
  arrangement $\mathcal{A}$ not combinatorially isomorphic to
  `LineArrangement.kellyMoserArrangement`.
- `PaperLib.LineArrangement.six_mul_ncard_le_thirteen_mul_pointCount_of_eight_le`,
  `PaperLib.LineArrangement.four_le_pointCountOfMultiplicity_two_of_seven_le_of_not_isCombIso`,
  `PaperLib.LineArrangement.three_le_pointCountOfMultiplicity_two_of_seven_le`,
  `PaperLib.LineArrangement.ordinaryVertices_nonempty_of_not_isPencil`: quantitative consequences
  for $|\mathcal{A}| \ge 8$, $|\mathcal{A}| \ge 7$, and Sylvester–Gallai ordinary vertex existence.
- `PaperLib.LineArrangement.three_le_ncard_of_isCrossingPseudolineArrangement_of_not_isPencil`,
  `PaperLib.LineArrangement.isCrossingPseudolineArrangement_coordinateTriangleArrangement`,
  `PaperLib.LineArrangement.not_isCombIso_coordinateTriangleArrangement_kellyMoserArrangement`,
  `PaperLib.LineArrangement.csima_sawyer_bound_coordinateTriangleArrangement`,
  `PaperLib.LineArrangement.not_csima_sawyer_bound_kellyMoserArrangement`,
  `PaperLib.LineArrangement.exists_isCrossingPseudolineArrangement_isPencil_not_csima_sawyer`,
  `PaperLib.LineArrangement.not_csima_sawyer_bound_fanoArrangement`: theorems establishing the
  $|\mathcal{A}| = 3$ base case and sharpness of every hypothesis in the Csima–Sawyer bound.

## References

- J. Csima and E. T. Sawyer, *There exist $6n/13$ ordinary points*, Discrete Comput. Geom. **9**
  (1993), 187–202, DOI `10.1007/BF02189318`.
- L. M. Kelly and W. O. J. Moser, *On the number of ordinary lines determined by $n$ points*,
  Canad. J. Math. **10** (1958), 210–219, DOI `10.4153/CJM-1958-024-6`.
- B. Grünbaum, *Arrangements and Spreads*, CBMS Reg. Conf. Ser. Math. **10**, Amer. Math. Soc.,
  Providence, RI, 1972, DOI `10.1090/cbms/010`.
* Lamar Chidiac, Winfried Hochstättler, *Independent Hyperplanes in Oriented Paving Matroids*,
  arXiv:2101.12290 (2021) (source licensed under CC BY 4.0).
-/

public section

open LineArrangement
open scoped LinearAlgebra.Projectivization

namespace PaperLib.LineArrangement

section CsimaSawyerTheoremAndCorollaries

/-- Every finite non-pencil crossing pseudoline arrangement contains at least `3` lines. -/
theorem three_le_ncard_of_isCrossingPseudolineArrangement_of_not_isPencil
    {X : Type*} [TopologicalSpace X] {𝒜 : Set (Set X)}
    (hfin : 𝒜.Finite)
    (hcross : TopologicalSpace.IsCrossingPseudolineArrangement 𝒜)
    (hnotp : ¬ IsPencil 𝒜) :
    3 ≤ 𝒜.ncard := by
  by_contra! hlt
  have h012 : 𝒜.ncard = 0 ∨ 𝒜.ncard = 1 ∨ 𝒜.ncard = 2 := by omega
  rcases h012 with h0 | h1 | h2
  · have hemp : 𝒜 = ∅ := (Set.ncard_eq_zero hfin).mp h0
    obtain ⟨e⟩ := hcross.nonempty_homeomorph_projectivization
    let p : X := e.symm (Projectivization.mk ℝ (![0, 0, 1] : Fin 3 → ℝ) (by simp))
    refine hnotp (isPencil_iff.mpr ⟨p, fun L hL ↦ ?_⟩)
    rw [hemp] at hL
    exact False.elim hL
  · obtain ⟨L, hL_eq⟩ := Set.ncard_eq_one.mp h1
    have hL_mem : L ∈ 𝒜 := by rw [hL_eq]; exact Set.mem_singleton L
    obtain ⟨p, hp⟩ := (hcross.isTopologicalLineArrangement.isPseudoline hL_mem).nonempty
    refine hnotp (isPencil_iff.mpr ⟨p, fun M hM ↦ ?_⟩)
    rw [hL_eq, Set.mem_singleton_iff] at hM
    exact hM ▸ hp
  · have h3 := three_le_ncard_of_not_isPencil hcross.isLineArrangement (by omega) hnotp
    omega

/-- **Csima–Sawyer bound for crossing pseudoline arrangements.** For any finite non-pencil
crossing pseudoline arrangement `𝒜` in a topological space homeomorphic to
$\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ that is not combinatorially isomorphic to the $7$-line
Kelly–Moser configuration `LineArrangement.kellyMoserArrangement`, one has
$6 |\mathcal{A}| \le 13\, t_2(\mathcal{A})$.

Reference: J.~Csima and E.~T.~Sawyer, *There exist $6n/13$ ordinary points*,
*Discrete Comput. Geom.* 9 (1993), 187–202;
L.~M.~Kelly and W.~O.~J.~Moser, *On the number of ordinary lines determined by $n$ points*,
*Canad. J. Math.* 10 (1958), 210–219. -/
theorem csima_sawyer_crossing_pseudoline_bound
    {X : Type*} [TopologicalSpace X] {𝒜 : Set (Set X)}
    (hfin : 𝒜.Finite)
    (hcross : TopologicalSpace.IsCrossingPseudolineArrangement 𝒜)
    (hnotp : ¬ IsPencil 𝒜)
    (hnotkm : ¬ IsCombIso 𝒜 kellyMoserArrangement) :
    6 * 𝒜.ncard ≤ 13 * pointCountOfMultiplicity 𝒜 2 :=
  csima_sawyer_crossing_pseudoline_bound_proof hfin hcross hnotp hnotkm

/-- For every finite non-pencil crossing pseudoline arrangement `𝒜` with at least `8` lines,
$6 |\mathcal{A}| \le 13\, t_2(\mathcal{A})$ holds unconditionally without excluding the
Kelly–Moser configuration. -/
theorem six_mul_ncard_le_thirteen_mul_pointCount_of_eight_le
    {X : Type*} [TopologicalSpace X] {𝒜 : Set (Set X)}
    (hfin : 𝒜.Finite)
    (hcross : TopologicalSpace.IsCrossingPseudolineArrangement 𝒜)
    (hnotp : ¬ IsPencil 𝒜)
    (h8 : 8 ≤ 𝒜.ncard) :
    6 * 𝒜.ncard ≤ 13 * pointCountOfMultiplicity 𝒜 2 := by
  refine csima_sawyer_crossing_pseudoline_bound hfin hcross hnotp fun hiso ↦ ?_
  have h7 := hiso.ncard_eq
  rw [ncard_kellyMoserArrangement] at h7
  omega

/-- Every finite non-pencil crossing pseudoline arrangement `𝒜` with at least `7` lines that is
not combinatorially isomorphic to `kellyMoserArrangement` has at least `4` ordinary vertices. -/
theorem four_le_pointCountOfMultiplicity_two_of_seven_le_of_not_isCombIso
    {X : Type*} [TopologicalSpace X] {𝒜 : Set (Set X)}
    (hfin : 𝒜.Finite)
    (hcross : TopologicalSpace.IsCrossingPseudolineArrangement 𝒜)
    (hnotp : ¬ IsPencil 𝒜)
    (hnotkm : ¬ IsCombIso 𝒜 kellyMoserArrangement)
    (h7 : 7 ≤ 𝒜.ncard) :
    4 ≤ pointCountOfMultiplicity 𝒜 2 := by
  have hbound := csima_sawyer_crossing_pseudoline_bound hfin hcross hnotp hnotkm
  omega

/-- Every finite non-pencil crossing pseudoline arrangement `𝒜` with at least `7` lines has at
least `3` ordinary vertices (`3 ≤ pointCountOfMultiplicity 𝒜 2`). -/
theorem three_le_pointCountOfMultiplicity_two_of_seven_le
    {X : Type*} [TopologicalSpace X] {𝒜 : Set (Set X)}
    (hfin : 𝒜.Finite)
    (hcross : TopologicalSpace.IsCrossingPseudolineArrangement 𝒜)
    (hnotp : ¬ IsPencil 𝒜)
    (h7 : 7 ≤ 𝒜.ncard) :
    3 ≤ pointCountOfMultiplicity 𝒜 2 := by
  by_cases hkm : IsCombIso 𝒜 kellyMoserArrangement
  · rw [hkm.pointCountOfMultiplicity_eq 2, pointCountOfMultiplicity_kellyMoserArrangement_two]
  · have h4 :=
      four_le_pointCountOfMultiplicity_two_of_seven_le_of_not_isCombIso hfin hcross hnotp hkm h7
    omega

/-- Topological Sylvester–Gallai corollary: every finite non-pencil crossing pseudoline
arrangement `𝒜` has at least one ordinary (multiplicity-`2`) intersection vertex. -/
theorem ordinaryVertices_nonempty_of_not_isPencil
    {X : Type*} [TopologicalSpace X] {𝒜 : Set (Set X)}
    (hfin : 𝒜.Finite)
    (hcross : TopologicalSpace.IsCrossingPseudolineArrangement 𝒜)
    (hnotp : ¬ IsPencil 𝒜) :
    (ordinaryVertices 𝒜).Nonempty := by
  have h3 := three_le_ncard_of_isCrossingPseudolineArrangement_of_not_isPencil hfin hcross hnotp
  by_cases hkm : IsCombIso 𝒜 kellyMoserArrangement
  · refine Set.nonempty_of_ncard_ne_zero ?_
    rw [ncard_ordinaryVertices_eq, hkm.pointCountOfMultiplicity_eq 2,
      pointCountOfMultiplicity_kellyMoserArrangement_two]
    decide
  · have hbound := csima_sawyer_crossing_pseudoline_bound hfin hcross hnotp hkm
    refine Set.nonempty_of_ncard_ne_zero ?_
    rw [ncard_ordinaryVertices_eq]
    omega

end CsimaSawyerTheoremAndCorollaries

section BaseAndSharpnessWitnesses

/-- The coordinate-line triangle arrangement `coordinateTriangleArrangement` in
$\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ is a crossing pseudoline arrangement. -/
theorem isCrossingPseudolineArrangement_coordinateTriangleArrangement :
    TopologicalSpace.IsCrossingPseudolineArrangement coordinateTriangleArrangement := by
  rw [coordinateTriangleArrangement_def]
  exact Projectivization.isCrossingPseudolineArrangement_image_orthogonalLine
    (Set.range coordinatePoint)

/-- The coordinate-line triangle arrangement is not combinatorially isomorphic to the $7$-line
Kelly–Moser arrangement. -/
theorem not_isCombIso_coordinateTriangleArrangement_kellyMoserArrangement :
    ¬ IsCombIso coordinateTriangleArrangement kellyMoserArrangement := by
  intro hiso
  have hcard := hiso.ncard_eq
  rw [ncard_coordinateTriangleArrangement, ncard_kellyMoserArrangement] at hcard
  omega

/-- Unconditional $|\mathcal{A}| = 3$ base case of the Csima–Sawyer bound under standard Lean
axioms: `coordinateTriangleArrangement` satisfies all hypotheses of
`csima_sawyer_crossing_pseudoline_bound` and obeys `6 * 3 ≤ 13 * 3`. -/
theorem csima_sawyer_bound_coordinateTriangleArrangement :
    6 * coordinateTriangleArrangement.ncard ≤
      13 * pointCountOfMultiplicity coordinateTriangleArrangement 2 := by
  rw [ncard_coordinateTriangleArrangement,
    pointCountOfMultiplicity_coordinateTriangleArrangement_two]
  decide

/-- Sharpness witness for dropping `¬ IsCombIso _ kellyMoserArrangement`: the Kelly–Moser
$7$-line arrangement violates `6 * 7 ≤ 13 * 3`. -/
theorem not_csima_sawyer_bound_kellyMoserArrangement :
    ¬ (6 * kellyMoserArrangement.ncard ≤
      13 * pointCountOfMultiplicity kellyMoserArrangement 2) := by
  rw [ncard_kellyMoserArrangement, pointCountOfMultiplicity_kellyMoserArrangement_two]
  decide

-- Full sharpness package for `kellyMoserArrangement`: it is finite, a crossing pseudoline
-- arrangement, and not a pencil, yet fails the Csima–Sawyer bound `6 * n ≤ 13 * t_2`.
example :
    kellyMoserArrangement.Finite ∧
      TopologicalSpace.IsCrossingPseudolineArrangement kellyMoserArrangement ∧
      ¬ IsPencil kellyMoserArrangement ∧
      ¬ (6 * kellyMoserArrangement.ncard ≤
        13 * pointCountOfMultiplicity kellyMoserArrangement 2) :=
  ⟨finite_kellyMoserArrangement, isCrossingPseudolineArrangement_kellyMoserArrangement,
    not_isPencil_kellyMoserArrangement, not_csima_sawyer_bound_kellyMoserArrangement⟩

private lemma mk_ne_of_det2_real {u v : Fin 3 → ℝ} {hu : u ≠ 0} {hv : v ≠ 0} (i j : Fin 3)
    (hd : u i * v j ≠ u j * v i) :
    Projectivization.mk ℝ u hu ≠ Projectivization.mk ℝ v hv := by
  rw [Ne, Projectivization.mk_eq_mk_iff']
  rintro ⟨a, rfl⟩
  exact hd (by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- Sharpness witness for dropping `¬ IsPencil`: three distinct concurrent projective lines
through `[1 : 0 : 0]` in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ form a finite crossing
pseudoline arrangement not combinatorially isomorphic to `kellyMoserArrangement`, yet have
`pointCountOfMultiplicity 𝒜 2 = 0` and therefore fail `6 * 𝒜.ncard ≤ 13 * t_2`. -/
theorem exists_isCrossingPseudolineArrangement_isPencil_not_csima_sawyer :
    ∃ 𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ))),
      𝒜.Finite ∧ TopologicalSpace.IsCrossingPseudolineArrangement 𝒜 ∧
        IsPencil 𝒜 ∧ ¬ IsCombIso 𝒜 kellyMoserArrangement ∧
        ¬ (6 * 𝒜.ncard ≤ 13 * pointCountOfMultiplicity 𝒜 2) := by
  let p₀ : ℙ ℝ (Fin 3 → ℝ) := Projectivization.mk ℝ (![1, 0, 0] : Fin 3 → ℝ) (by simp)
  let v₀ : ℙ ℝ (Fin 3 → ℝ) := Projectivization.mk ℝ (![0, 1, 0] : Fin 3 → ℝ) (by simp)
  let v₁ : ℙ ℝ (Fin 3 → ℝ) := Projectivization.mk ℝ (![0, 0, 1] : Fin 3 → ℝ) (by simp)
  let v₂ : ℙ ℝ (Fin 3 → ℝ) := Projectivization.mk ℝ (![0, 1, 1] : Fin 3 → ℝ) (by simp)
  have h01 : v₀ ≠ v₁ := mk_ne_of_det2_real 1 2 (by norm_num)
  have h02 : v₀ ≠ v₂ := mk_ne_of_det2_real 1 2 (by norm_num)
  have h12 : v₁ ≠ v₂ := mk_ne_of_det2_real 1 2 (by norm_num)
  let S : Set (ℙ ℝ (Fin 3 → ℝ)) := {v₀, v₁, v₂}
  have hSfin : S.Finite := ((Set.finite_singleton v₂).insert v₁).insert v₀
  have hScard : S.ncard = 3 := Set.ncard_eq_three.mpr ⟨v₀, v₁, v₂, h01, h02, h12, rfl⟩
  let 𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ))) := Projectivization.orthogonalLine '' S
  have hfin : 𝒜.Finite := hSfin.image _
  have hcross : TopologicalSpace.IsCrossingPseudolineArrangement 𝒜 :=
    Projectivization.isCrossingPseudolineArrangement_image_orthogonalLine S
  have hcard : 𝒜.ncard = 3 := (ncard_image_orthogonalLine S).trans hScard
  have hp₀ : ∀ L ∈ 𝒜, p₀ ∈ L := by
    rintro _ ⟨v, rfl | rfl | rfl, rfl⟩ <;>
      simp [p₀, v₀, v₁, v₂, Projectivization.orthogonal_mk, dotProduct, Fin.sum_univ_three]
  have hpencil : IsPencil 𝒜 := isPencil_iff.mpr ⟨p₀, hp₀⟩
  have hnotkm : ¬ IsCombIso 𝒜 kellyMoserArrangement := by
    intro hiso
    have heq := hiso.ncard_eq
    rw [hcard, ncard_kellyMoserArrangement] at heq
    omega
  have hvcard : (vertices 𝒜).ncard = 1 :=
    (isPencil_iff_ncard_vertices_eq_one hfin hcross.isLineArrangement (by omega)).mp hpencil
  have hp₀V : p₀ ∈ vertices 𝒜 := mem_vertices_iff.mpr
    ⟨Projectivization.orthogonalLine v₀,
      ⟨v₀, Set.mem_insert _ _, rfl⟩,
      Projectivization.orthogonalLine v₁,
      ⟨v₁, Set.mem_insert_of_mem _ (Set.mem_insert _ _), rfl⟩,
      Projectivization.orthogonalLine_injective.ne h01,
      hp₀ _ ⟨v₀, Set.mem_insert _ _, rfl⟩,
      hp₀ _ ⟨v₁, Set.mem_insert_of_mem _ (Set.mem_insert _ _), rfl⟩⟩
  have hVeq : vertices 𝒜 = {p₀} := by
    obtain ⟨q, hq⟩ := Set.ncard_eq_one.mp hvcard
    have hp₀q : p₀ = q := Set.mem_singleton_iff.mp (hq ▸ hp₀V)
    exact hq.trans (congrArg singleton hp₀q.symm)
  have hmul₀ : multiplicity 𝒜 p₀ = 3 := by
    rw [multiplicity_def]
    have heq : {L ∈ 𝒜 | p₀ ∈ L} = 𝒜 := by
      ext L
      exact ⟨fun hL ↦ hL.1, fun hL ↦ ⟨hL, hp₀ L hL⟩⟩
    rw [heq, hcard]
  have ht2 : pointCountOfMultiplicity 𝒜 2 = 0 := by
    have hemp : verticesOfMultiplicity 𝒜 2 = ∅ := by
      ext p
      simp only [mem_verticesOfMultiplicity_iff, hVeq, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro rfl
      omega
    rw [pointCountOfMultiplicity_def, hemp, Set.ncard_empty]
  refine ⟨𝒜, hfin, hcross, hpencil, hnotkm, ?_⟩
  rw [hcard, ht2]
  decide

/-- Sharpness witness for dropping `TopologicalSpace.IsCrossingPseudolineArrangement`: the Fano
plane arrangement over `ZMod 2` fails `6 * 7 ≤ 13 * 0`. -/
theorem not_csima_sawyer_bound_fanoArrangement :
    ¬ (6 * fanoArrangement.ncard ≤ 13 * pointCountOfMultiplicity fanoArrangement 2) := by
  rw [ncard_fanoArrangement, pointCountOfMultiplicity_fanoArrangement_two]
  decide

-- Full sharpness package for `fanoArrangement`: it is a finite non-pencil incidence line
-- arrangement not combinatorially isomorphic to `kellyMoserArrangement` and not a crossing
-- pseudoline arrangement, yet fails the Csima–Sawyer bound `6 * n ≤ 13 * t_2`.
example :
    fanoArrangement.Finite ∧ IsLineArrangement fanoArrangement ∧
      ¬ TopologicalSpace.IsCrossingPseudolineArrangement fanoArrangement ∧
      ¬ IsPencil fanoArrangement ∧ ¬ IsCombIso fanoArrangement kellyMoserArrangement ∧
      ¬ (6 * fanoArrangement.ncard ≤ 13 * pointCountOfMultiplicity fanoArrangement 2) := by
  refine ⟨finite_fanoArrangement, isLineArrangement_fanoArrangement,
    TopologicalSpace.not_isCrossingPseudolineArrangement_fanoArrangement,
    not_isPencil_fanoArrangement, ?_, not_csima_sawyer_bound_fanoArrangement⟩
  intro hiso
  have hv := hiso.ncard_vertices_eq
  rw [ncard_vertices_fanoArrangement, ncard_vertices_kellyMoserArrangement] at hv
  omega

end BaseAndSharpnessWitnesses

end PaperLib.LineArrangement

end
