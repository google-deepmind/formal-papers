module

public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.KellyMoser
public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.Melchior
public import PaperLib.Geometry.HyperplaneArrangement.Pseudoline.WiringProjectiveModel
public import PaperLib.Geometry.Projective.TopologicalLineArrangements.CrosscutSweep

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum

/-!
# Small-Cardinality and Near-Pencil Cases of the Csima–Sawyer Theorem

This module proves the Csima–Sawyer inequality $6 |\mathcal{A}| \le 13\, t_2(\mathcal{A})$ under
standard Lean axioms for finite non-pencil topological line arrangements $\mathcal{A}$ in
$\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ in three regimes:

1. $|\mathcal{A}| \le 6$ (directly from Melchior's inequality $t_2(\mathcal{A}) \ge 3$);
2. near-pencil arrangements ($\exists p \in \mathrm{vertices}(\mathcal{A}),
   \mathrm{mult}_{\mathcal{A}}(p) = |\mathcal{A}| - 1$);
3. $|\mathcal{A}| = 7$ not combinatorially isomorphic to `LineArrangement.kellyMoserArrangement`,
   via Melchior's sharpness rigidity (`t_2 = 3` forces every vertex to have multiplicity `2` or `3`)
   and combinatorial uniqueness of the $7$-line configuration with $t_2 = 3, t_3 = 6$.

## Main declarations

- `PaperLib.LineArrangement.three_le_pointCountOfMultiplicity_two_of_isTopologicalLineArrangement`:
  Melchior's lower bound $3 \le t_2(\mathcal{A})$ for every finite non-pencil topological line
  arrangement in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$.
- `PaperLib.LineArrangement.csima_sawyer_of_ncard_le_six`: Csima–Sawyer bound for
  $|\mathcal{A}| \le 6$.
- `PaperLib.LineArrangement.csima_sawyer_of_nearPencil`: Csima–Sawyer bound for near-pencil line
  arrangements.
- `PaperLib.LineArrangement.isCombIso_kellyMoserArrangement_of_ncard_seven_t2_three`: combinatorial
  uniqueness of the $7$-line Kelly–Moser configuration.
- `PaperLib.LineArrangement.csima_sawyer_of_ncard_eq_seven`: Csima–Sawyer bound for
  $|\mathcal{A}| = 7$ excluding `LineArrangement.kellyMoserArrangement`.

## References

- J. Csima and E. T. Sawyer, *There exist $6n/13$ ordinary points*, Discrete Comput. Geom. **9**
  (1993), 187–202, DOI `10.1007/BF02189318`.
- L. M. Kelly and W. O. J. Moser, *On the number of ordinary lines determined by $n$ points*,
  Canad. J. Math. **10** (1958), 210–219, DOI `10.4153/CJM-1958-024-6`.
- E. Melchior, *Über Vielseite der projektiven Ebene*, Deutsche Math. **5** (1940), 461–475.
* Lamar Chidiac, Winfried Hochstättler, *Independent Hyperplanes in Oriented Paving Matroids*,
  arXiv:2101.12290 (2021) (source licensed under CC BY 4.0).
-/

public section

open LineArrangement
open scoped LinearAlgebra.Projectivization

namespace PaperLib.LineArrangement

section MelchiorAndSmallCases

/-- Every finite non-pencil topological line arrangement in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$
with at least `2` lines has at least `3` ordinary (multiplicity-`2`) vertices. -/
theorem three_le_pointCountOfMultiplicity_two_of_isTopologicalLineArrangement
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} (hfin : 𝒜.Finite)
    (harr : TopologicalSpace.IsTopologicalLineArrangement 𝒜)
    (hcard : 2 ≤ 𝒜.ncard) (hnp : ¬ IsPencil 𝒜) :
    3 ≤ pointCountOfMultiplicity 𝒜 2 := by
  obtain ⟨n, W, hiso⟩ :=
    exists_wiringDiagram_of_isTopologicalLineArrangement hfin harr hcard hnp
  rw [hiso.pointCountOfMultiplicity_eq 2]
  exact three_le_pointCountOfMultiplicity_two (hasProjectiveCellulation_wiringArrangement W)

/-- If a finite non-pencil topological line arrangement in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$
has `pointCountOfMultiplicity 𝒜 2 = 3`, then every intersection vertex has multiplicity at most
`3`. -/
theorem multiplicity_le_three_of_pointCountOfMultiplicity_two_eq_three
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} (hfin : 𝒜.Finite)
    (harr : TopologicalSpace.IsTopologicalLineArrangement 𝒜)
    (hcard : 2 ≤ 𝒜.ncard) (hnp : ¬ IsPencil 𝒜)
    (ht2 : pointCountOfMultiplicity 𝒜 2 = 3) :
    ∀ p ∈ vertices 𝒜, multiplicity 𝒜 p ≤ 3 := by
  obtain ⟨n, W, hiso⟩ :=
    exists_wiringDiagram_of_isTopologicalLineArrangement hfin harr hcard hnp
  have hcell := hasProjectiveCellulation_wiringArrangement W
  have hm3 : (wiringSurfaceModel W).vertexCountOfMultiplicity 2 = 3 := by
    rw [← pointCountOfMultiplicity_eq_vertexCountOfMultiplicity hcell,
      ← hiso.pointCountOfMultiplicity_eq 2, ht2]
  have hle3 : ∀ v : (wiringSurfaceModel W).graph.V,
      (wiringSurfaceModel W).lineMultiplicity v ≤ 3 :=
    ((TauCeti.SurfaceModel.vertexCountOfMultiplicity_two_eq_three_iff
      hcell.isProjectiveArrangementCellulation).mp hm3).1
  obtain ⟨eL, eV, hinc⟩ := isCombIso_iff.mp hiso
  intro p hp
  have hmult_eq : multiplicity 𝒜 p = multiplicity W.arrangement (eV ⟨p, hp⟩).val := by
    rw [multiplicity_def, multiplicity_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    let eqv : ↥{L ∈ 𝒜 | p ∈ L} ≃ ↥{M ∈ W.arrangement | (eV ⟨p, hp⟩).val ∈ M} :=
      { toFun := fun L ↦ ⟨(eL ⟨L.val, L.property.1⟩).val, (eL ⟨L.val, L.property.1⟩).property,
          (hinc ⟨p, hp⟩ ⟨L.val, L.property.1⟩).mp L.property.2⟩
        invFun := fun M ↦ ⟨(eL.symm ⟨M.val, M.property.1⟩).val,
            (eL.symm ⟨M.val, M.property.1⟩).property, by
          have h := (hinc ⟨p, hp⟩ (eL.symm ⟨M.val, M.property.1⟩)).mpr
          rw [eL.apply_symm_apply] at h
          exact h M.property.2⟩
        left_inv := fun L ↦ Subtype.ext (by dsimp; rw [Subtype.coe_eta, eL.symm_apply_apply])
        right_inv := fun M ↦ Subtype.ext (by dsimp; rw [Subtype.coe_eta, eL.apply_symm_apply]) }
    exact Nat.card_congr eqv
  rw [hmult_eq]
  have hlm :=
    lineMultiplicity_wiringSurfaceModel_eq_multiplicity W (W.vertexEquiv.symm (eV ⟨p, hp⟩))
  rw [W.vertexEquiv.apply_symm_apply] at hlm
  rw [← hlm]
  exact hle3 _

/-- Csima–Sawyer bound for finite non-pencil topological line arrangements with at most `6`
lines. -/
theorem csima_sawyer_of_ncard_le_six
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} (hfin : 𝒜.Finite)
    (harr : TopologicalSpace.IsTopologicalLineArrangement 𝒜)
    (hcard : 2 ≤ 𝒜.ncard) (hnp : ¬ IsPencil 𝒜) (hle6 : 𝒜.ncard ≤ 6) :
    6 * 𝒜.ncard ≤ 13 * pointCountOfMultiplicity 𝒜 2 := by
  have h3 := three_le_pointCountOfMultiplicity_two_of_isTopologicalLineArrangement
    hfin harr hcard hnp
  omega

/-- Csima–Sawyer bound for near-pencil line arrangements: if some vertex has multiplicity
`𝒜.ncard - 1`, then the unique line missing it carries `𝒜.ncard - 1` ordinary vertices. -/
theorem csima_sawyer_of_nearPencil
    {X : Type*} {𝒜 : Set (Set X)} (hfin : 𝒜.Finite) (harr : IsLineArrangement 𝒜)
    (h3 : 3 ≤ 𝒜.ncard) {p₀ : X} (_hp₀ : p₀ ∈ vertices 𝒜)
    (hmult : multiplicity 𝒜 p₀ = 𝒜.ncard - 1) :
    6 * 𝒜.ncard ≤ 13 * pointCountOfMultiplicity 𝒜 2 := by
  classical
  have harr' := isLineArrangement_iff.mp harr
  let S_p : Set (Set X) := {L ∈ 𝒜 | p₀ ∈ L}
  have hSp_sub : S_p ⊆ 𝒜 := fun _ h ↦ h.1
  have hSp_card : S_p.ncard = 𝒜.ncard - 1 := by
    rw [← multiplicity_def]; exact hmult
  have hdiff_card : (𝒜 \ S_p).ncard = 1 := by
    have := Set.ncard_sdiff_add_ncard_of_subset hSp_sub hfin
    omega
  obtain ⟨L₀, hL₀_eq⟩ := Set.ncard_eq_one.mp hdiff_card
  have hL₀_mem_diff : L₀ ∈ 𝒜 \ S_p := by rw [hL₀_eq]; exact Set.mem_singleton L₀
  have hL₀_mem : L₀ ∈ 𝒜 := hL₀_mem_diff.1
  have hp₀_notMem : p₀ ∉ L₀ := fun hp ↦ hL₀_mem_diff.2 ⟨hL₀_mem, hp⟩
  -- Every line `L ∈ S_p` meets `L₀` at a unique point `q L`, which is an ordinary vertex.
  have huniq : ∀ L ∈ S_p, ∃! q : X, q ∈ L ∧ q ∈ L₀ := fun L hL ↦
    harr' L hL.1 L₀ hL₀_mem (fun heq ↦ hp₀_notMem (heq ▸ hL.2))
  let qFun : ↥S_p → X := fun L ↦ (huniq L.val L.property).choose
  have hq_mem_L : ∀ L : ↥S_p, qFun L ∈ L.val := fun L ↦ (huniq L.val L.property).choose_spec.1.1
  have hq_mem_L₀ : ∀ L : ↥S_p, qFun L ∈ L₀ := fun L ↦ (huniq L.val L.property).choose_spec.1.2
  have hq_inj : Function.Injective qFun := by
    intro L₁ L₂ heq
    by_contra hne
    have hne_val : L₁.val ≠ L₂.val := fun h ↦ hne (Subtype.ext h)
    obtain ⟨_, -, hu⟩ := harr' L₁.val L₁.property.1 L₂.val L₂.property.1 hne_val
    have hq_eq_p₀ : qFun L₁ = p₀ :=
      (hu (qFun L₁) ⟨hq_mem_L L₁, heq ▸ hq_mem_L L₂⟩).trans
          (hu p₀ ⟨L₁.property.2, L₂.property.2⟩).symm
    exact hp₀_notMem (hq_eq_p₀ ▸ hq_mem_L₀ L₁)
  have hq_ord : ∀ L : ↥S_p, qFun L ∈ verticesOfMultiplicity 𝒜 2 := by
    intro L
    have hne_L : L.val ≠ L₀ := fun h ↦ hp₀_notMem (h ▸ L.property.2)
    refine mem_verticesOfMultiplicity_iff.mpr ⟨mem_vertices_iff.mpr
      ⟨L.val, L.property.1, L₀, hL₀_mem, hne_L, hq_mem_L L, hq_mem_L₀ L⟩, ?_⟩
    have hset : {M ∈ 𝒜 | qFun L ∈ M} = {L.val, L₀} := by
      ext M
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hM, hqM⟩ ↦ ?_, ?_⟩
      · by_cases hML₀ : M = L₀
        · exact Or.inr hML₀
        · have hM_Sp : M ∈ S_p := by
            by_contra hnot
            have hmem_diff : M ∈ 𝒜 \ S_p := ⟨hM, hnot⟩
            rw [hL₀_eq, Set.mem_singleton_iff] at hmem_diff
            exact hML₀ hmem_diff
          left
          have hqeq : qFun ⟨M, hM_Sp⟩ = qFun L :=
            ((huniq M hM_Sp).choose_spec.2 (qFun L) ⟨hqM, hq_mem_L₀ L⟩).symm
          exact congrArg Subtype.val (hq_inj hqeq)
      · rintro (rfl | rfl)
        · exact ⟨L.property.1, hq_mem_L L⟩
        · exact ⟨hL₀_mem, hq_mem_L₀ L⟩
    rw [multiplicity_def, hset, Set.ncard_pair hne_L]
  have hle : S_p.ncard ≤ pointCountOfMultiplicity 𝒜 2 := by
    have hcard_range : (Set.range qFun).ncard = S_p.ncard := by
      rw [Set.ncard_range_of_injective hq_inj, Nat.card_coe_set_eq]
    rw [pointCountOfMultiplicity_def, ← hcard_range]
    exact Set.ncard_le_ncard (fun x ⟨L, hL⟩ ↦ hL ▸ hq_ord L)
      ((finite_vertices hfin harr).subset (verticesOfMultiplicity_subset_vertices 𝒜 2))
  omega

end MelchiorAndSmallCases

section KellyMoserUniqueness

private def kmInc : Fin 9 → Fin 7 → Bool
  | 0, 0 | 0, 1 | 0, 5 => true
  | 1, 0 | 1, 2 | 1, 4 => true
  | 2, 0 | 2, 3 | 2, 6 => true
  | 3, 1 | 3, 2 | 3, 3 => true
  | 4, 1 | 4, 4 | 4, 6 => true
  | 5, 2 | 5, 5 | 5, 6 => true
  | 6, 3 | 6, 4 => true
  | 7, 3 | 7, 5 => true
  | 8, 4 | 8, 5 => true
  | _, _ => false

private noncomputable def kmVertPt : Fin 9 → ℙ ℝ (Fin 3 → ℝ) :=
  ![ Projectivization.mk ℝ (![0, 1, 0] : Fin 3 → ℝ) (by simp),
     Projectivization.mk ℝ (![1, 0, 0] : Fin 3 → ℝ) (by simp),
     Projectivization.mk ℝ (![1, -1, 0] : Fin 3 → ℝ) (by simp),
     Projectivization.mk ℝ (![1, 1, -6] : Fin 3 → ℝ) (by simp),
     Projectivization.mk ℝ (![1, 2, -6] : Fin 3 → ℝ) (by simp),
     Projectivization.mk ℝ (![2, 1, -6] : Fin 3 → ℝ) (by simp),
     Projectivization.mk ℝ (![0, 1, -3] : Fin 3 → ℝ) (by simp),
     Projectivization.mk ℝ (![1, 0, -3] : Fin 3 → ℝ) (by simp),
     Projectivization.mk ℝ (![1, 1, -3] : Fin 3 → ℝ) (by simp) ]

private lemma kmVertPt_mem_vertices (j : Fin 9) :
    kmVertPt j ∈ vertices kellyMoserArrangement := by
  rw [vertices_kellyMoserArrangement]
  fin_cases j <;> simp [kmVertPt]

private lemma kmVertPt_mem_line_iff (j : Fin 9) (i : Fin 7) :
    kmVertPt j ∈ Projectivization.orthogonalLine (kellyMoserPoints i) ↔ kmInc j i = true := by
  rw [Projectivization.mem_orthogonalLine_iff, kellyMoserPoints_def]
  fin_cases j <;> fin_cases i <;>
    simp [kmVertPt, kmInc, Projectivization.orthogonal_mk,
      dotProduct, Fin.sum_univ_three] <;>
    norm_num

private lemma kmInc_sep : ∀ j₁ j₂ : Fin 9, j₁ ≠ j₂ → ∃ i : Fin 7, kmInc j₁ i ≠ kmInc j₂ i := by
  decide

private lemma kmVertPt_injective : Function.Injective kmVertPt := by
  intro j₁ j₂ h
  by_contra hne
  obtain ⟨i, hi⟩ := kmInc_sep j₁ j₂ hne
  have hiff : kmInc j₁ i = true ↔ kmInc j₂ i = true := by
    rw [← kmVertPt_mem_line_iff j₁ i, ← kmVertPt_mem_line_iff j₂ i, h]
  cases h1 : kmInc j₁ i <;> cases h2 : kmInc j₂ i <;> simp_all

private lemma kellyMoser_has_kmInc :
    ∃ (eL : Fin 7 ≃ ↥kellyMoserArrangement) (eV : Fin 9 ≃ ↥(vertices kellyMoserArrangement)),
      ∀ (j : Fin 9) (i : Fin 7), (eV j).val ∈ (eL i).val ↔ kmInc j i = true := by
  let fL : Fin 7 → ↥kellyMoserArrangement :=
    fun i ↦ ⟨Projectivization.orthogonalLine (kellyMoserPoints i),
      mem_kellyMoserArrangement_iff.mpr ⟨i, rfl⟩⟩
  have hfL_bij : Function.Bijective fL :=
    ⟨fun i₁ i₂ h ↦ kellyMoserPoints_injective
        (Projectivization.orthogonalLine_injective (congrArg Subtype.val h)),
     fun ⟨L, hL⟩ ↦ by
      obtain ⟨i, rfl⟩ := mem_kellyMoserArrangement_iff.mp hL
      exact ⟨i, rfl⟩⟩
  let fV : Fin 9 → ↥(vertices kellyMoserArrangement) :=
    fun j ↦ ⟨kmVertPt j, kmVertPt_mem_vertices j⟩
  have hfV_bij : Function.Bijective fV :=
    ⟨fun j₁ j₂ h ↦ kmVertPt_injective (congrArg Subtype.val h),
     fun ⟨p, hp⟩ ↦ by
      rw [vertices_kellyMoserArrangement] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨6, rfl⟩
      · exact ⟨7, rfl⟩
      · exact ⟨8, rfl⟩⟩
  exact ⟨Equiv.ofBijective fL hfL_bij, Equiv.ofBijective fV hfV_bij,
    fun j i ↦ kmVertPt_mem_line_iff j i⟩

private lemma set_eq_triple_of_ncard_three {α : Type*} {S : Set α} {a b : α}
    (hcard : S.ncard = 3) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    ∃ c : α, c ≠ a ∧ c ≠ b ∧ S = {a, b, c} := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Set.ncard_eq_three.mp hcard
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact False.elim (hab rfl)
  · exact ⟨z, hxz.symm, hyz.symm, rfl⟩
  · exact ⟨y, hxy.symm, hyz, by ext w; simp [or_comm]⟩
  · exact ⟨z, hyz.symm, hxz.symm, by ext w; simp [or_left_comm]⟩
  · exact False.elim (hab rfl)
  · exact ⟨x, hxy, hxz, by ext w; simp [or_comm, or_left_comm]⟩
  · exact ⟨y, hyz, hxy.symm, by ext w; simp [or_comm, or_left_comm]⟩
  · exact ⟨x, hxz, hxy, by ext w; simp [or_comm, or_left_comm]⟩
  · exact False.elim (hab rfl)

private lemma isCombIso_kellyMoser_of_explicit
    {X : Type*} {𝒜 : Set (Set X)} (hfin : 𝒜.Finite) (hfinV : (vertices 𝒜).Finite)
    (h7 : 𝒜.ncard = 7) (h9 : (vertices 𝒜).ncard = 9)
    (Larr : Fin 7 → Set X) (Varr : Fin 9 → X)
    (hL_mem : ∀ i : Fin 7, Larr i ∈ 𝒜)
    (hV_mem : ∀ j : Fin 9, Varr j ∈ vertices 𝒜)
    (hL_inj : Function.Injective Larr)
    (hincA : ∀ (j : Fin 9) (i : Fin 7), Varr j ∈ Larr i ↔ kmInc j i = true) :
    IsCombIso 𝒜 kellyMoserArrangement := by
  have hV_inj : Function.Injective Varr := by
    intro j₁ j₂ h
    by_contra hne
    obtain ⟨i, hi⟩ := kmInc_sep j₁ j₂ hne
    have hiff : kmInc j₁ i = true ↔ kmInc j₂ i = true := by
      rw [← hincA j₁ i, ← hincA j₂ i, h]
    cases h1 : kmInc j₁ i <;> cases h2 : kmInc j₂ i <;> simp_all
  let _ : Fintype ↥𝒜 := hfin.fintype
  let _ : Fintype ↥(vertices 𝒜) := hfinV.fintype
  have hcardA_ft : Fintype.card ↥𝒜 = 7 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, h7]
  have hcardV_ft : Fintype.card ↥(vertices 𝒜) = 9 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, h9]
  let fLA : Fin 7 → ↥𝒜 := fun i ↦ ⟨Larr i, hL_mem i⟩
  let fVA : Fin 9 → ↥(vertices 𝒜) := fun j ↦ ⟨Varr j, hV_mem j⟩
  have hfLA_bij : Function.Bijective fLA :=
    (Fintype.bijective_iff_injective_and_card fLA).mpr
      ⟨fun i₁ i₂ h ↦ hL_inj (congrArg Subtype.val h), by simp [hcardA_ft]⟩
  have hfVA_bij : Function.Bijective fVA :=
    (Fintype.bijective_iff_injective_and_card fVA).mpr
      ⟨fun j₁ j₂ h ↦ hV_inj (congrArg Subtype.val h), by simp [hcardV_ft]⟩
  let eLA : Fin 7 ≃ ↥𝒜 := Equiv.ofBijective fLA hfLA_bij
  let eVA : Fin 9 ≃ ↥(vertices 𝒜) := Equiv.ofBijective fVA hfVA_bij
  obtain ⟨eLkm, eVkm, hincKM⟩ := kellyMoser_has_kmInc
  refine isCombIso_iff.mpr ⟨eLA.symm.trans eLkm, eVA.symm.trans eVkm, fun p L ↦ ?_⟩
  simp only [Equiv.trans_apply]
  rw [hincKM (eVA.symm p) (eLA.symm L), ← hincA (eVA.symm p) (eLA.symm L)]
  have hp_eq : Varr (eVA.symm p) = p.val := congrArg Subtype.val (eVA.apply_symm_apply p)
  have hL_eq : Larr (eLA.symm L) = L.val := congrArg Subtype.val (eLA.apply_symm_apply L)
  rw [hp_eq, hL_eq]

private lemma fin7_injective_of_pairwise_ne {α : Type*} {a0 a1 a2 a3 a4 a5 a6 : α}
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3) (h04 : a0 ≠ a4) (h05 : a0 ≠ a5) (h06 : a0 ≠ a6)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h14 : a1 ≠ a4) (h15 : a1 ≠ a5) (h16 : a1 ≠ a6)
    (h23 : a2 ≠ a3) (h24 : a2 ≠ a4) (h25 : a2 ≠ a5) (h26 : a2 ≠ a6)
    (h34 : a3 ≠ a4) (h35 : a3 ≠ a5) (h36 : a3 ≠ a6)
    (h45 : a4 ≠ a5) (h46 : a4 ≠ a6) (h56 : a5 ≠ a6) :
    Function.Injective (![a0, a1, a2, a3, a4, a5, a6] : Fin 7 → α) := by
  intro i j h
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 => rfl
  | 0, 1 => exact absurd h h01 | 1, 0 => exact absurd h.symm h01
  | 0, 2 => exact absurd h h02 | 2, 0 => exact absurd h.symm h02
  | 0, 3 => exact absurd h h03 | 3, 0 => exact absurd h.symm h03
  | 0, 4 => exact absurd h h04 | 4, 0 => exact absurd h.symm h04
  | 0, 5 => exact absurd h h05 | 5, 0 => exact absurd h.symm h05
  | 0, 6 => exact absurd h h06 | 6, 0 => exact absurd h.symm h06
  | 1, 2 => exact absurd h h12 | 2, 1 => exact absurd h.symm h12
  | 1, 3 => exact absurd h h13 | 3, 1 => exact absurd h.symm h13
  | 1, 4 => exact absurd h h14 | 4, 1 => exact absurd h.symm h14
  | 1, 5 => exact absurd h h15 | 5, 1 => exact absurd h.symm h15
  | 1, 6 => exact absurd h h16 | 6, 1 => exact absurd h.symm h16
  | 2, 3 => exact absurd h h23 | 3, 2 => exact absurd h.symm h23
  | 2, 4 => exact absurd h h24 | 4, 2 => exact absurd h.symm h24
  | 2, 5 => exact absurd h h25 | 5, 2 => exact absurd h.symm h25
  | 2, 6 => exact absurd h h26 | 6, 2 => exact absurd h.symm h26
  | 3, 4 => exact absurd h h34 | 4, 3 => exact absurd h.symm h34
  | 3, 5 => exact absurd h h35 | 5, 3 => exact absurd h.symm h35
  | 3, 6 => exact absurd h h36 | 6, 3 => exact absurd h.symm h36
  | 4, 5 => exact absurd h h45 | 5, 4 => exact absurd h.symm h45
  | 4, 6 => exact absurd h h46 | 6, 4 => exact absurd h.symm h46
  | 5, 6 => exact absurd h h56 | 6, 5 => exact absurd h.symm h56

/-- Any `7`-line incidence arrangement `𝒜` with `pointCountOfMultiplicity 𝒜 2 = 3` and every vertex
of multiplicity at most `3` is combinatorially isomorphic to
`LineArrangement.kellyMoserArrangement`. -/
theorem isCombIso_kellyMoserArrangement_of_ncard_seven_t2_three
    {X : Type*} {𝒜 : Set (Set X)} (hfin : 𝒜.Finite) (harr : IsLineArrangement 𝒜)
    (h7 : 𝒜.ncard = 7) (ht2 : pointCountOfMultiplicity 𝒜 2 = 3)
    (hle3 : ∀ p ∈ vertices 𝒜, multiplicity 𝒜 p ≤ 3) :
    IsCombIso 𝒜 kellyMoserArrangement := by
  classical
  have harr' := isLineArrangement_iff.mp harr
  have hfinV : (vertices 𝒜).Finite := finite_vertices hfin harr
  have hmult_23 : ∀ p ∈ vertices 𝒜, multiplicity 𝒜 p = 2 ∨ multiplicity 𝒜 p = 3 := fun p hp ↦ by
    have h2 := (mem_vertices_iff_two_le_multiplicity hfin).mp hp
    have h3 := hle3 p hp
    omega
  -- `t_k = 0` for all `k ≥ 4`, hence `t_3 = 6` and `|V| = 9`.
  have htk0 : ∀ k, 4 ≤ k → pointCountOfMultiplicity 𝒜 k = 0 := fun k hk ↦ by
    rw [pointCountOfMultiplicity_def]
    refine (Set.ncard_eq_zero (hfinV.subset (verticesOfMultiplicity_subset_vertices 𝒜 k))).mpr ?_
    exact Set.eq_empty_of_forall_notMem fun p hp ↦ by
      have hm := mem_verticesOfMultiplicity_iff.mp hp
      have := hle3 p hm.1; omega
  have hIcc : Finset.Icc 2 7 = ({2, 3, 4, 5, 6, 7} : Finset ℕ) := by decide
  have hchoose := choose_two_ncard_eq_sum_choose_two_mul_pointCount hfin harr
  rw [h7, hIcc] at hchoose
  have ht3 : pointCountOfMultiplicity 𝒜 3 = 6 := by
    simp [ht2, htk0 4 (by omega), htk0 5 (by omega), htk0 6 (by omega),
      htk0 7 (by omega)] at hchoose
    norm_num [Nat.choose] at hchoose
    omega
  have hcardV : (vertices 𝒜).ncard = 9 := by
    have hsumV := ncard_vertices_eq_sum_pointCountOfMultiplicity hfin harr
    rw [h7, hIcc] at hsumV
    simpa [ht2, ht3, htk0 4 (by omega), htk0 5 (by omega), htk0 6 (by omega),
      htk0 7 (by omega)] using hsumV
  -- For each line `L ∈ 𝒜`, `α(L) + 2 β(L) = 6`, where `α(L) ≤ 3` is the ordinary count on `L`.
  let ordOn : Set X → Set X := fun L ↦ {p ∈ vertices 𝒜 | p ∈ L ∧ multiplicity 𝒜 p = 2}
  let triOn : Set X → Set X := fun L ↦ {p ∈ vertices 𝒜 | p ∈ L ∧ multiplicity 𝒜 p = 3}
  have hfin_ord : ∀ L : Set X, (ordOn L).Finite := fun L ↦ hfinV.subset fun _ h ↦ h.1
  have hfin_tri : ∀ L : Set X, (triOn L).Finite := fun L ↦ hfinV.subset fun _ h ↦ h.1
  have hfin_through : ∀ p : X, {L ∈ 𝒜 | p ∈ L}.Finite := fun p ↦ hfin.subset fun _ h ↦ h.1
  have hline_eq : ∀ L ∈ 𝒜, (ordOn L).ncard + 2 * (triOn L).ncard = 6 := by
    intro L hL
    have hsub := ncard_sub_one_eq_finsum_multiplicity_sub_one hfin harr hL
    rw [h7] at hsub
    have hfinVL : (vertices 𝒜 ∩ L).Finite := hfinV.subset Set.inter_subset_left
    let S := hfinVL.toFinset
    have hsumS : (∑ᶠ p ∈ vertices 𝒜 ∩ L, (multiplicity 𝒜 p - 1)) =
        ∑ p ∈ S, (multiplicity 𝒜 p - 1) := by
      rw [finsum_mem_eq_finite_toFinset_sum _ hfinVL]
    rw [hsumS] at hsub
    have hsplit : ∑ p ∈ S, (multiplicity 𝒜 p - 1) =
        (S.filter fun p ↦ multiplicity 𝒜 p = 2).card +
          2 * (S.filter fun p ↦ multiplicity 𝒜 p = 3).card := by
      have h1 : ∀ p ∈ S, multiplicity 𝒜 p - 1 =
          (if multiplicity 𝒜 p = 2 then 1 else 0) +
            (if multiplicity 𝒜 p = 3 then 2 else 0) := fun p hp ↦ by
        have hpV : p ∈ vertices 𝒜 := ((hfinVL.mem_toFinset).mp hp).1
        rcases hmult_23 p hpV with h2 | h3
        · simp [h2]
        · simp [h3]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
      congr 1
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
    have hcard_ord : (ordOn L).ncard = (S.filter fun p ↦ multiplicity 𝒜 p = 2).card := by
      rw [Set.ncard_eq_toFinset_card _ (hfin_ord L)]
      congr 1; ext p
      simp only [S, ordOn, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff,
        Set.mem_ofPred_eq]
      tauto
    have hcard_tri : (triOn L).ncard = (S.filter fun p ↦ multiplicity 𝒜 p = 3).card := by
      rw [Set.ncard_eq_toFinset_card _ (hfin_tri L)]
      congr 1; ext p
      simp only [S, triOn, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff,
        Set.mem_ofPred_eq]
      tauto
    omega
  have hordOn_le3 : ∀ L ∈ 𝒜, (ordOn L).ncard ≤ 3 := fun L _ ↦ by
    have hsub : ordOn L ⊆ verticesOfMultiplicity 𝒜 2 := fun p hp ↦
      mem_verticesOfMultiplicity_iff.mpr ⟨hp.1, hp.2.2⟩
    have := Set.ncard_le_ncard hsub (hfinV.subset (verticesOfMultiplicity_subset_vertices 𝒜 2))
    rwa [← pointCountOfMultiplicity_def, ht2] at this
  have hordOn_02 : ∀ L ∈ 𝒜, (ordOn L).ncard = 0 ∨ (ordOn L).ncard = 2 := fun L hL ↦ by
    have := hline_eq L hL; have := hordOn_le3 L hL; omega
  -- Enumerate the 3 ordinary vertices `o0, o1, o2`.
  have hfinO : (verticesOfMultiplicity 𝒜 2).Finite :=
    hfinV.subset (verticesOfMultiplicity_subset_vertices 𝒜 2)
  have hcardO_fin : hfinO.toFinset.card = 3 := by
    rw [← Set.ncard_eq_toFinset_card _ hfinO, ← pointCountOfMultiplicity_def, ht2]
  obtain ⟨o0, o1, o2, ho01, ho02, ho12, hO_eq⟩ := Finset.card_eq_three.mp hcardO_fin
  have ho_mem : ∀ p ∈ ({o0, o1, o2} : Set X), p ∈ vertices 𝒜 ∧ multiplicity 𝒜 p = 2 := by
    intro p hp
    have hpm : p ∈ hfinO.toFinset := by
      rw [hO_eq]; simpa [Finset.mem_insert, Finset.mem_singleton] using hp
    exact mem_verticesOfMultiplicity_iff.mp (hfinO.mem_toFinset.mp hpm)
  have ho0 : o0 ∈ vertices 𝒜 ∧ multiplicity 𝒜 o0 = 2 := ho_mem o0 (by simp)
  have ho1 : o1 ∈ vertices 𝒜 ∧ multiplicity 𝒜 o1 = 2 := ho_mem o1 (by simp)
  have ho2 : o2 ∈ vertices 𝒜 ∧ multiplicity 𝒜 o2 = 2 := ho_mem o2 (by simp)
  -- Each ordinary vertex `p` lies on 2 distinct lines in `𝒜`, and each such line has `ordOn = 2`,
  -- so it carries a second ordinary vertex. Since 2 lines share at most 1 point, each pair of
  -- ordinary vertices determines a unique line `B0, B1, B2`.
  have hord_filter_card : ∀ L : Set X,
      (hfinO.toFinset.filter fun q ↦ q ∈ L).card = (ordOn L).ncard := fun L ↦ by
    rw [Set.ncard_eq_toFinset_card _ (hfin_ord L)]
    congr 1; ext p
    simp only [ordOn, Finset.mem_filter, Set.Finite.mem_toFinset, mem_verticesOfMultiplicity_iff,
      Set.mem_ofPred_eq]
    tauto
  have hsum_ord : ∑ L ∈ hfin.toFinset, (ordOn L).ncard = 6 := by
    have h1 : ∀ L ∈ hfin.toFinset, (ordOn L).ncard =
        (hfinO.toFinset.filter fun p ↦ p ∈ L).card := fun L _ ↦ (hord_filter_card L).symm
    rw [Finset.sum_congr rfl h1]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have h2 : ∀ p ∈ hfinO.toFinset,
        (∑ L ∈ hfin.toFinset, if p ∈ L then 1 else 0) = 2 := fun p hp ↦ by
      rw [← Finset.card_filter]
      have hpm := mem_verticesOfMultiplicity_iff.mp (hfinO.mem_toFinset.mp hp)
      have hcard_eq : (hfin.toFinset.filter fun L ↦ p ∈ L).card = multiplicity 𝒜 p := by
        rw [multiplicity_def, Set.ncard_eq_toFinset_card _ (hfin_through p)]
        congr 1; ext L; simp [hfin.mem_toFinset, (hfin_through p).mem_toFinset]
      rw [hcard_eq, hpm.2]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, hcardO_fin, smul_eq_mul]
  -- Let `Bset` be the set of lines carrying 2 ordinary vertices (`|Bset| = 3`).
  let Bfin : Finset (Set X) := hfin.toFinset.filter fun L ↦ (ordOn L).ncard = 2
  have hBfin_card : Bfin.card = 3 := by
    have hsplit : ∑ L ∈ hfin.toFinset, (ordOn L).ncard = 2 * Bfin.card := by
      have hval : ∀ L ∈ hfin.toFinset,
          (ordOn L).ncard = if (ordOn L).ncard = 2 then 2 else 0 := fun L hL ↦ by
        rcases hordOn_02 L (hfin.mem_toFinset.mp hL) with h0 | h2
        · simp [h0]
        · simp [h2]
      rw [Finset.sum_congr rfl hval, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  -- Every line through an ordinary vertex belongs to `Bfin`.
  have hmem_Bfin_of_ord : ∀ L ∈ 𝒜, ∀ p ∈ verticesOfMultiplicity 𝒜 2, p ∈ L → L ∈ Bfin := by
    intro L hL p hp hpL
    have hpos : 0 < (ordOn L).ncard := by
      refine (Set.ncard_pos (hfin_ord L)).mpr ⟨p, ?_⟩
      have hpm := mem_verticesOfMultiplicity_iff.mp hp
      exact ⟨hpm.1, hpL, hpm.2⟩
    refine Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hL, ?_⟩
    rcases hordOn_02 L hL with h0 | h2
    · omega
    · exact h2
  -- Extract the 3 lines in `Bfin`.
  obtain ⟨L_a, L_b, L_c, hab, hac, hbc, hBfin_eq⟩ := Finset.card_eq_three.mp hBfin_card
  have hL_in_A : ∀ L ∈ Bfin, L ∈ 𝒜 ∧ (ordOn L).ncard = 2 := fun L hL ↦
    ⟨hfin.mem_toFinset.mp (Finset.mem_filter.mp hL).1, (Finset.mem_filter.mp hL).2⟩
  -- Each line `L ∈ Bfin` misses a unique ordinary vertex!
  have hord_subset : ∀ L ∈ Bfin, ∃ p ∈ ({o0, o1, o2} : Finset X),
      (hfinO.toFinset.filter fun q ↦ q ∈ L) = ({o0, o1, o2} : Finset X).erase p := by
    intro L hL
    have hsub : (hfinO.toFinset.filter fun q ↦ q ∈ L) ⊆ ({o0, o1, o2} : Finset X) := by
      rw [← hO_eq]; exact Finset.filter_subset _ _
    have hc : (hfinO.toFinset.filter fun q ↦ q ∈ L).card = 2 := by
      rw [hord_filter_card L]; exact (hL_in_A L hL).2
    have hdiff : (({o0, o1, o2} : Finset X) \ (hfinO.toFinset.filter fun q ↦ q ∈ L)).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, hc, ← hO_eq, hcardO_fin]
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hdiff
    have hp_mem : p ∈ ({o0, o1, o2} : Finset X) := by
      have : p ∈ ({o0, o1, o2} : Finset X) \ (hfinO.toFinset.filter fun q ↦ q ∈ L) := by
        rw [hp_eq]; exact Finset.mem_singleton_self p
      exact (Finset.mem_sdiff.mp this).1
    refine ⟨p, hp_mem, ?_⟩
    ext q
    simp only [Finset.mem_erase]
    constructor
    · intro hq
      have hq3 := hsub hq
      refine ⟨fun hqp ↦ ?_, hq3⟩
      have : q ∈ ({o0, o1, o2} : Finset X) \ (hfinO.toFinset.filter fun q ↦ q ∈ L) := by
        rw [hp_eq, Finset.mem_singleton]; exact hqp
      exact (Finset.mem_sdiff.mp this).2 hq
    · rintro ⟨hqne, hq3⟩
      by_contra hnot
      have : q ∈ ({o0, o1, o2} : Finset X) \ (hfinO.toFinset.filter fun q ↦ q ∈ L) :=
        Finset.mem_sdiff.mpr ⟨hq3, hnot⟩
      rw [hp_eq, Finset.mem_singleton] at this
      exact hqne this
  -- No two distinct lines in `Bfin` can miss the same ordinary vertex (else they share 2 points).
  have hmiss_inj : ∀ L₁ ∈ Bfin, ∀ L₂ ∈ Bfin, ∀ p : X,
      (hfinO.toFinset.filter fun q ↦ q ∈ L₁) = ({o0, o1, o2} : Finset X).erase p →
      (hfinO.toFinset.filter fun q ↦ q ∈ L₂) = ({o0, o1, o2} : Finset X).erase p → L₁ = L₂ := by
    intro L₁ hL₁ L₂ hL₂ p h1 h2
    by_contra hne
    have hcard_er : (({o0, o1, o2} : Finset X).erase p).card = 2 := by
      rw [← h1, hord_filter_card L₁]; exact (hL_in_A L₁ hL₁).2
    obtain ⟨q₁, q₂, hqne, hq_eq⟩ := Finset.card_eq_two.mp hcard_er
    have hq₁_1 : q₁ ∈ L₁ := (Finset.mem_filter.mp (by rw [h1, hq_eq]; simp)).2
    have hq₂_1 : q₂ ∈ L₁ := (Finset.mem_filter.mp (by rw [h1, hq_eq]; simp)).2
    have hq₁_2 : q₁ ∈ L₂ := (Finset.mem_filter.mp (by rw [h2, hq_eq]; simp)).2
    have hq₂_2 : q₂ ∈ L₂ := (Finset.mem_filter.mp (by rw [h2, hq_eq]; simp)).2
    obtain ⟨_, -, hu⟩ := harr' L₁ (hL_in_A L₁ hL₁).1 L₂ (hL_in_A L₂ hL₂).1 hne
    exact hqne ((hu q₁ ⟨hq₁_1, hq₁_2⟩).trans (hu q₂ ⟨hq₂_1, hq₂_2⟩).symm)
  -- Therefore for each `p ∈ {o0, o1, o2}` there is a unique `L ∈ Bfin` missing `p` (containing the
  -- other two ordinary vertices).
  have hex_B : ∀ p ∈ ({o0, o1, o2} : Finset X), ∃ L ∈ Bfin,
      (hfinO.toFinset.filter fun q ↦ q ∈ L) = ({o0, o1, o2} : Finset X).erase p := by
    let f : ↥Bfin → ↥({o0, o1, o2} : Finset X) :=
      fun L ↦ ⟨(hord_subset L.val L.property).choose, (hord_subset L.val L.property).choose_spec.1⟩
    have hf_inj : Function.Injective f := fun L₁ L₂ h ↦ Subtype.ext <|
      hmiss_inj L₁.val L₁.property L₂.val L₂.property (f L₁).val
        (hord_subset L₁.val L₁.property).choose_spec.2
        ((congrArg Subtype.val h) ▸ (hord_subset L₂.val L₂.property).choose_spec.2)
    have hf_surj : Function.Surjective f :=
      Finite.injective_iff_surjective_of_equiv
        (Fintype.equivOfCardEq (by simp [hBfin_card, ← hO_eq, hcardO_fin])) |>.mp hf_inj
    intro p hp
    obtain ⟨⟨L, hL⟩, hLp⟩ := hf_surj ⟨p, hp⟩
    refine ⟨L, hL, ?_⟩
    have hval : (hord_subset L hL).choose = p := congrArg Subtype.val hLp
    rw [← hval]
    exact (hord_subset L hL).choose_spec.2
  obtain ⟨B0, hB0_fin, hB0_ord⟩ := hex_B o0 (by simp)
  obtain ⟨B1, hB1_fin, hB1_ord⟩ := hex_B o1 (by simp)
  obtain ⟨B2, hB2_fin, hB2_ord⟩ := hex_B o2 (by simp)
  have hB0A : B0 ∈ 𝒜 := (hL_in_A B0 hB0_fin).1
  have hB1A : B1 ∈ 𝒜 := (hL_in_A B1 hB1_fin).1
  have hB2A : B2 ∈ 𝒜 := (hL_in_A B2 hB2_fin).1
  have ho_in_B :
      o0 ∉ B0 ∧ o1 ∈ B0 ∧ o2 ∈ B0 ∧
      o0 ∈ B1 ∧ o1 ∉ B1 ∧ o2 ∈ B1 ∧
      o0 ∈ B2 ∧ o1 ∈ B2 ∧ o2 ∉ B2 := by
    have hmem : ∀ (L : Set X) (p q : X),
        (hfinO.toFinset.filter fun r ↦ r ∈ L) = ({o0, o1, o2} : Finset X).erase p →
        q ∈ ({o0, o1, o2} : Finset X) → (q ∈ L ↔ q ≠ p) := fun L p q hEq hq3 ↦ by
      have hqO : q ∈ hfinO.toFinset := by rwa [hO_eq]
      have := Finset.ext_iff.mp hEq q
      simpa [Finset.mem_filter, Finset.mem_erase, hqO, hq3] using this
    refine ⟨(hmem B0 o0 o0 hB0_ord (by simp)).not.mpr (by simp),
      (hmem B0 o0 o1 hB0_ord (by simp)).mpr ho01.symm,
      (hmem B0 o0 o2 hB0_ord (by simp)).mpr ho02.symm,
      (hmem B1 o1 o0 hB1_ord (by simp)).mpr ho01,
      (hmem B1 o1 o1 hB1_ord (by simp)).not.mpr (by simp),
      (hmem B1 o1 o2 hB1_ord (by simp)).mpr ho12.symm,
      (hmem B2 o2 o0 hB2_ord (by simp)).mpr ho02,
      (hmem B2 o2 o1 hB2_ord (by simp)).mpr ho12,
      (hmem B2 o2 o2 hB2_ord (by simp)).not.mpr (by simp)⟩
  have hB01 : B0 ≠ B1 := fun h ↦ ho_in_B.1 (h ▸ ho_in_B.2.2.2.1)
  have hB02 : B0 ≠ B2 := fun h ↦ ho_in_B.1 (h ▸ ho_in_B.2.2.2.2.2.2.1)
  have hB12 : B1 ≠ B2 := fun h ↦ ho_in_B.2.2.2.2.1 (h ▸ ho_in_B.2.2.2.2.2.2.2.1)
  have hBfin_eq3 : Bfin = {B0, B1, B2} := by
    apply Finset.eq_of_subset_of_card_le
    · intro L hL
      have hsub : ({B0, B1, B2} : Finset (Set X)) ⊆ Bfin := by
        intro M hM; simp only [Finset.mem_insert, Finset.mem_singleton] at hM
        rcases hM with rfl | rfl | rfl <;> assumption
      have hc : ({B0, B1, B2} : Finset (Set X)).card = Bfin.card := by
        rw [hBfin_card, Finset.card_insert_of_notMem (by simp [hB01, hB02]),
          Finset.card_insert_of_notMem (by simp [hB12]), Finset.card_singleton]
      exact (Finset.eq_of_subset_of_card_le hsub hc.ge) ▸ hL
    · rw [hBfin_card, Finset.card_insert_of_notMem (by simp [hB01, hB02]),
        Finset.card_insert_of_notMem (by simp [hB12]), Finset.card_singleton]
  -- Let `Cfin = 𝒜 \ Bfin` (`|Cfin| = 4`). Every `C ∈ Cfin` has `ordOn C = 0` and `triOn C = 3`.
  let Cfin : Finset (Set X) := hfin.toFinset \ Bfin
  have hCfin_card : Cfin.card = 4 := by
    have hsub : Bfin ⊆ hfin.toFinset := Finset.filter_subset _ _
    rw [Finset.card_sdiff_of_subset hsub, hBfin_card, ← Set.ncard_eq_toFinset_card _ hfin, h7]
  have hC_props : ∀ C ∈ Cfin, C ∈ 𝒜 ∧ (ordOn C).ncard = 0 ∧ (triOn C).ncard = 3 := by
    intro C hC
    have hCA : C ∈ 𝒜 := hfin.mem_toFinset.mp (Finset.mem_sdiff.mp hC).1
    have hCnotB : C ∉ Bfin := (Finset.mem_sdiff.mp hC).2
    have hord0 : (ordOn C).ncard = 0 := by
      rcases hordOn_02 C hCA with h0 | h2
      · exact h0
      · exact False.elim (hCnotB (Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hCA, h2⟩))
    have := hline_eq C hCA
    exact ⟨hCA, hord0, by omega⟩
  have hC_no_ord : ∀ C ∈ Cfin, ∀ p ∈ vertices 𝒜, p ∈ C → multiplicity 𝒜 p = 3 := by
    intro C hC p hp hpC
    rcases hmult_23 p hp with h2 | h3
    · exfalso
      have hpos : 0 < (ordOn C).ncard :=
        (Set.ncard_pos (hfin_ord C)).mpr ⟨p, hp, hpC, h2⟩
      have := (hC_props C hC).2.1; omega
    · exact h3
  -- Pick one line `C0 ∈ Cfin`.
  obtain ⟨C0, hC0_fin⟩ := Finset.card_pos.mp (by omega : 0 < Cfin.card)
  have hC0A : C0 ∈ 𝒜 := (hC_props C0 hC0_fin).1
  have hC0_ne_B : C0 ≠ B0 ∧ C0 ≠ B1 ∧ C0 ≠ B2 := by
    have hnotB := (Finset.mem_sdiff.mp hC0_fin).2
    rw [hBfin_eq3] at hnotB
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnotB
    exact ⟨hnotB.1, hnotB.2.1, hnotB.2.2⟩
  -- Define `u0 = C0 ∩ B0`, `u1 = C0 ∩ B1`, `u2 = C0 ∩ B2`.
  have hu0_ex := harr' C0 hC0A B0 hB0A hC0_ne_B.1
  have hu1_ex := harr' C0 hC0A B1 hB1A hC0_ne_B.2.1
  have hu2_ex := harr' C0 hC0A B2 hB2A hC0_ne_B.2.2
  let u0 : X := hu0_ex.choose
  let u1 : X := hu1_ex.choose
  let u2 : X := hu2_ex.choose
  have hu0_mem : u0 ∈ C0 ∧ u0 ∈ B0 := hu0_ex.choose_spec.1
  have hu1_mem : u1 ∈ C0 ∧ u1 ∈ B1 := hu1_ex.choose_spec.1
  have hu2_mem : u2 ∈ C0 ∧ u2 ∈ B2 := hu2_ex.choose_spec.1
  have hu0V : u0 ∈ vertices 𝒜 :=
    mem_vertices_iff.mpr ⟨C0, hC0A, B0, hB0A, hC0_ne_B.1, hu0_mem.1, hu0_mem.2⟩
  have hu1V : u1 ∈ vertices 𝒜 :=
    mem_vertices_iff.mpr ⟨C0, hC0A, B1, hB1A, hC0_ne_B.2.1, hu1_mem.1, hu1_mem.2⟩
  have hu2V : u2 ∈ vertices 𝒜 :=
    mem_vertices_iff.mpr ⟨C0, hC0A, B2, hB2A, hC0_ne_B.2.2, hu2_mem.1, hu2_mem.2⟩
  have hu0_m3 : multiplicity 𝒜 u0 = 3 := hC_no_ord C0 hC0_fin u0 hu0V hu0_mem.1
  have hu1_m3 : multiplicity 𝒜 u1 = 3 := hC_no_ord C0 hC0_fin u1 hu1V hu1_mem.1
  have hu2_m3 : multiplicity 𝒜 u2 = 3 := hC_no_ord C0 hC0_fin u2 hu2V hu2_mem.1
  -- Distinct `B_i, B_j` meet ONLY at the ordinary vertex `o_k` (which has mult 2 ≠ 3), so no triple
  -- vertex lies on two distinct `B_i`!
  have hB_inter_ord : ∀ p : X, p ∈ B0 → p ∈ B1 → p = o2 := fun p hp0 hp1 ↦ by
    obtain ⟨_, -, hu⟩ := harr' B0 hB0A B1 hB1A hB01
    exact (hu p ⟨hp0, hp1⟩).trans (hu o2 ⟨ho_in_B.2.2.1, ho_in_B.2.2.2.2.2.1⟩).symm
  have hB02_inter : ∀ p : X, p ∈ B0 → p ∈ B2 → p = o1 := fun p hp0 hp2 ↦ by
    obtain ⟨_, -, hu⟩ := harr' B0 hB0A B2 hB2A hB02
    exact (hu p ⟨hp0, hp2⟩).trans (hu o1 ⟨ho_in_B.2.1, ho_in_B.2.2.2.2.2.2.2.1⟩).symm
  have hB12_inter : ∀ p : X, p ∈ B1 → p ∈ B2 → p = o0 := fun p hp1 hp2 ↦ by
    obtain ⟨_, -, hu⟩ := harr' B1 hB1A B2 hB2A hB12
    exact (hu p ⟨hp1, hp2⟩).trans (hu o0 ⟨ho_in_B.2.2.2.1, ho_in_B.2.2.2.2.2.2.1⟩).symm
  have htri_disj : ∀ p ∈ vertices 𝒜, multiplicity 𝒜 p = 3 →
      (p ∈ B0 → p ∉ B1 ∧ p ∉ B2) ∧ (p ∈ B1 → p ∉ B2) := by
    intro p _ hm3
    refine ⟨fun hp0 ↦ ⟨fun hp1 ↦ ?_, fun hp2 ↦ ?_⟩, fun hp1 hp2 ↦ ?_⟩
    · have := hB_inter_ord p hp0 hp1; rw [this] at hm3; omega
    · have := hB02_inter p hp0 hp2; rw [this] at hm3; omega
    · have := hB12_inter p hp1 hp2; rw [this] at hm3; omega
  have hu01 : u0 ≠ u1 := fun h ↦ ((htri_disj u0 hu0V hu0_m3).1 hu0_mem.2).1 (h ▸ hu1_mem.2)
  have hu02 : u0 ≠ u2 := fun h ↦ ((htri_disj u0 hu0V hu0_m3).1 hu0_mem.2).2 (h ▸ hu2_mem.2)
  have hu12 : u1 ≠ u2 := fun h ↦ (htri_disj u1 hu1V hu1_m3).2 hu1_mem.2 (h ▸ hu2_mem.2)
  -- Each `B_k` has `(triOn B_k).ncard = 2` and contains `u_k`, so it has a unique other triple
  -- vertex `v_k`.
  have hex_v : ∀ (B : Set X) (u : X), B ∈ Bfin → u ∈ triOn B →
      ∃ v ∈ triOn B, v ≠ u ∧ triOn B = {u, v} := by
    intro B u hB hu
    have htri2 : (triOn B).ncard = 2 := by
      have := hline_eq B (hL_in_A B hB).1; have := (hL_in_A B hB).2; omega
    obtain ⟨a, b, hab, hEq⟩ := Set.ncard_eq_two.mp htri2
    have hu_ab : u ∈ ({a, b} : Set X) := hEq ▸ hu
    rcases hu_ab with rfl | rfl
    · exact ⟨b, hEq ▸ Set.mem_insert_of_mem u (Set.mem_singleton b), hab.symm, hEq⟩
    · exact ⟨a, hEq ▸ Set.mem_insert a {u}, hab, hEq.trans (Set.pair_comm a u)⟩
  obtain ⟨v0, hv0_tri, hv0_ne, htriB0⟩ := hex_v B0 u0 hB0_fin ⟨hu0V, hu0_mem.2, hu0_m3⟩
  obtain ⟨v1, hv1_tri, hv1_ne, htriB1⟩ := hex_v B1 u1 hB1_fin ⟨hu1V, hu1_mem.2, hu1_m3⟩
  obtain ⟨v2, hv2_tri, hv2_ne, htriB2⟩ := hex_v B2 u2 hB2_fin ⟨hu2V, hu2_mem.2, hu2_m3⟩
  -- For each `k ∈ {0, 1, 2}`, `u_k` has multiplicity 3 and lies on `C0` and `B_k`, so there is a
  -- unique third line `C ∈ Cfin \ {C0}` passing through `u_k`!
  have hex_third : ∀ (B : Set X) (u : X), B ∈ Bfin → u ∈ C0 → u ∈ B →
      u ∈ vertices 𝒜 → multiplicity 𝒜 u = 3 →
      ∃ C ∈ Cfin, C ≠ C0 ∧ u ∈ C ∧ ∀ L ∈ 𝒜, u ∈ L → L = C0 ∨ L = B ∨ L = C := by
    intro B u hB huC0 huB huV hum3
    have hBA : B ∈ 𝒜 := (hL_in_A B hB).1
    have hneCB : C0 ≠ B := fun h ↦ (Finset.mem_sdiff.mp hC0_fin).2 (h ▸ hB)
    have hcard3 : {L ∈ 𝒜 | u ∈ L}.ncard = 3 := by rw [← multiplicity_def]; exact hum3
    obtain ⟨C, hCC0, hCB, hEqC⟩ :=
      set_eq_triple_of_ncard_three hcard3 ⟨hC0A, huC0⟩ ⟨hBA, huB⟩ hneCB
    have hCA_u : C ∈ 𝒜 ∧ u ∈ C := by
      have : C ∈ {L ∈ 𝒜 | u ∈ L} := hEqC ▸ (by simp)
      exact this
    have hC_notB : C ∉ Bfin := by
      intro hCBfin
      rw [hBfin_eq3] at hB hCBfin
      have hdisj := htri_disj u huV hum3
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB hCBfin
      rcases hB with hB0 | hB1 | hB2 <;> rcases hCBfin with hC0' | hC1' | hC2'
      · exact hCB (hC0'.trans hB0.symm)
      · exact (hdisj.1 (hB0 ▸ huB)).1 (hC1' ▸ hCA_u.2)
      · exact (hdisj.1 (hB0 ▸ huB)).2 (hC2' ▸ hCA_u.2)
      · exact (hdisj.1 (hC0' ▸ hCA_u.2)).1 (hB1 ▸ huB)
      · exact hCB (hC1'.trans hB1.symm)
      · exact hdisj.2 (hB1 ▸ huB) (hC2' ▸ hCA_u.2)
      · exact (hdisj.1 (hC0' ▸ hCA_u.2)).2 (hB2 ▸ huB)
      · exact hdisj.2 (hC1' ▸ hCA_u.2) (hB2 ▸ huB)
      · exact hCB (hC2'.trans hB2.symm)
    refine ⟨C, Finset.mem_sdiff.mpr ⟨hfin.mem_toFinset.mpr hCA_u.1, hC_notB⟩, hCC0, hCA_u.2, ?_⟩
    intro L hLA huL
    have : L ∈ ({C0, B, C} : Set (Set X)) := hEqC ▸ ⟨hLA, huL⟩
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  -- Name the three remaining lines `C1` (through `u2`), `C2` (through `u1`), `C3` (through `u0`).
  obtain ⟨C1, hC1_fin, hC1_ne_C0, hu2_C1, hu2_lines⟩ :=
    hex_third B2 u2 hB2_fin hu2_mem.1 hu2_mem.2 hu2V hu2_m3
  obtain ⟨C2, hC2_fin, hC2_ne_C0, hu1_C2, hu1_lines⟩ :=
    hex_third B1 u1 hB1_fin hu1_mem.1 hu1_mem.2 hu1V hu1_m3
  obtain ⟨C3, hC3_fin, hC3_ne_C0, hu0_C3, hu0_lines⟩ :=
    hex_third B0 u0 hB0_fin hu0_mem.1 hu0_mem.2 hu0V hu0_m3
  have hC1A : C1 ∈ 𝒜 := (hC_props C1 hC1_fin).1
  have hC2A : C2 ∈ 𝒜 := (hC_props C2 hC2_fin).1
  have hC3A : C3 ∈ 𝒜 := (hC_props C3 hC3_fin).1
  -- Any line `C ∈ Cfin \ {C0}` meets `C0` in a unique point, so `C` contains AT MOST ONE of
  -- `{u0, u1, u2}`!
  have hC_not_two_u : ∀ C ∈ 𝒜, C ≠ C0 → ∀ x y : X, x ∈ C0 → y ∈ C0 → x ∈ C → y ∈ C → x = y := by
    intro C hCA hCC0 x y hx0 hy0 hxC hyC
    obtain ⟨_, -, hu⟩ := harr' C0 hC0A C hCA hCC0.symm
    exact (hu x ⟨hx0, hxC⟩).trans (hu y ⟨hy0, hyC⟩).symm
  have hC1_no_u0 : u0 ∉ C1 :=
    fun h ↦ hu02 (hC_not_two_u C1 hC1A hC1_ne_C0 u0 u2 hu0_mem.1 hu2_mem.1 h hu2_C1)
  have hC1_no_u1 : u1 ∉ C1 :=
    fun h ↦ hu12 (hC_not_two_u C1 hC1A hC1_ne_C0 u1 u2 hu1_mem.1 hu2_mem.1 h hu2_C1)
  have hC2_no_u0 : u0 ∉ C2 :=
    fun h ↦ hu01 (hC_not_two_u C2 hC2A hC2_ne_C0 u0 u1 hu0_mem.1 hu1_mem.1 h hu1_C2)
  have hC2_no_u2 : u2 ∉ C2 :=
    fun h ↦ hu12.symm (hC_not_two_u C2 hC2A hC2_ne_C0 u2 u1 hu2_mem.1 hu1_mem.1 h hu1_C2)
  have hC3_no_u1 : u1 ∉ C3 :=
    fun h ↦ hu01.symm (hC_not_two_u C3 hC3A hC3_ne_C0 u1 u0 hu1_mem.1 hu0_mem.1 h hu0_C3)
  have hC3_no_u2 : u2 ∉ C3 :=
    fun h ↦ hu02.symm (hC_not_two_u C3 hC3A hC3_ne_C0 u2 u0 hu2_mem.1 hu0_mem.1 h hu0_C3)
  have hC12 : C1 ≠ C2 := fun h ↦ hC1_no_u1 (h ▸ hu1_C2)
  have hC13 : C1 ≠ C3 := fun h ↦ hC1_no_u0 (h ▸ hu0_C3)
  have hC23 : C2 ≠ C3 := fun h ↦ hC2_no_u0 (h ▸ hu0_C3)
  -- Every `C ∈ Cfin` meets each `B_k` at a triple vertex of `B_k`, i.e., in `{u_k, v_k}`!
  have hC_meets_B : ∀ C ∈ Cfin, ∀ (B : Set X) (u v : X), B ∈ Bfin → triOn B = {u, v} →
      u ∉ C → v ∈ C := by
    intro C hC B u v hB htri huNot
    have hCA := (hC_props C hC).1
    have hBA := (hL_in_A B hB).1
    have hneCB : C ≠ B := fun h ↦ (Finset.mem_sdiff.mp hC).2 (h ▸ hB)
    obtain ⟨q, ⟨hqC, hqB⟩, _⟩ := harr' C hCA B hBA hneCB
    have hqV : q ∈ vertices 𝒜 := mem_vertices_iff.mpr ⟨C, hCA, B, hBA, hneCB, hqC, hqB⟩
    have hq_m3 : multiplicity 𝒜 q = 3 := hC_no_ord C hC q hqV hqC
    have hq_tri : q ∈ ({u, v} : Set X) := htri ▸ ⟨hqV, hqB, hq_m3⟩
    rcases hq_tri with rfl | rfl
    · exact False.elim (huNot hqC)
    · exact hqC
  have hv0_C1 : v0 ∈ C1 := hC_meets_B C1 hC1_fin B0 u0 v0 hB0_fin htriB0 hC1_no_u0
  have hv1_C1 : v1 ∈ C1 := hC_meets_B C1 hC1_fin B1 u1 v1 hB1_fin htriB1 hC1_no_u1
  have hv0_C2 : v0 ∈ C2 := hC_meets_B C2 hC2_fin B0 u0 v0 hB0_fin htriB0 hC2_no_u0
  have hv2_C2 : v2 ∈ C2 := hC_meets_B C2 hC2_fin B2 u2 v2 hB2_fin htriB2 hC2_no_u2
  have hv1_C3 : v1 ∈ C3 := hC_meets_B C3 hC3_fin B1 u1 v1 hB1_fin htriB1 hC3_no_u1
  have hv2_C3 : v2 ∈ C3 := hC_meets_B C3 hC3_fin B2 u2 v2 hB2_fin htriB2 hC3_no_u2
  -- Also `v_k ∉ C0`, `v_2 ∉ C1`, `v_1 ∉ C2`, `v_0 ∉ C3`.
  have hv0_not_C0 : v0 ∉ C0 := fun h ↦ hv0_ne ((hu0_ex.choose_spec.2 v0 ⟨h, hv0_tri.2.1⟩))
  have hv1_not_C0 : v1 ∉ C0 := fun h ↦ hv1_ne ((hu1_ex.choose_spec.2 v1 ⟨h, hv1_tri.2.1⟩))
  have hv2_not_C0 : v2 ∉ C0 := fun h ↦ hv2_ne ((hu2_ex.choose_spec.2 v2 ⟨h, hv2_tri.2.1⟩))
  have hv_not_same : ∀ C ∈ Cfin, ∀ (B : Set X) (u v : X), B ∈ Bfin → u ∈ C → u ∈ B → v ∈ B →
      v ≠ u → v ∉ C := fun C hC B u v hB huC huB hvB hne hvC ↦ by
    have hneCB : C ≠ B := fun h ↦ (Finset.mem_sdiff.mp hC).2 (h ▸ hB)
    obtain ⟨_, -, hu⟩ := harr' C (hC_props C hC).1 B (hL_in_A B hB).1 hneCB
    exact hne ((hu v ⟨hvC, hvB⟩).trans (hu u ⟨huC, huB⟩).symm)
  have hv2_not_C1 : v2 ∉ C1 :=
    hv_not_same C1 hC1_fin B2 u2 v2 hB2_fin hu2_C1 hu2_mem.2 hv2_tri.2.1 hv2_ne
  have hv1_not_C2 : v1 ∉ C2 :=
    hv_not_same C2 hC2_fin B1 u1 v1 hB1_fin hu1_C2 hu1_mem.2 hv1_tri.2.1 hv1_ne
  have hv0_not_C3 : v0 ∉ C3 :=
    hv_not_same C3 hC3_fin B0 u0 v0 hB0_fin hu0_C3 hu0_mem.2 hv0_tri.2.1 hv0_ne
  -- Now define the explicit 7 lines and 9 vertices matching `kmInc`!
  let Larr : Fin 7 → Set X := ![C0, C1, C2, B0, B1, B2, C3]
  let Varr : Fin 9 → X := ![u2, u1, u0, v0, v1, v2, o2, o1, o0]
  have hL_mem : ∀ i : Fin 7, Larr i ∈ 𝒜 := fun i ↦
    match i with
    | 0 => hC0A | 1 => hC1A | 2 => hC2A | 3 => hB0A | 4 => hB1A | 5 => hB2A | 6 => hC3A
  have hV_mem : ∀ j : Fin 9, Varr j ∈ vertices 𝒜 := fun j ↦
    match j with
    | 0 => hu2V | 1 => hu1V | 2 => hu0V | 3 => hv0_tri.1 | 4 => hv1_tri.1
    | 5 => hv2_tri.1 | 6 => ho2.1 | 7 => ho1.1 | 8 => ho0.1
  have hL_not_B : ∀ C ∈ Cfin, C ≠ B0 ∧ C ≠ B1 ∧ C ≠ B2 := fun C hC ↦ by
    have hnot := (Finset.mem_sdiff.mp hC).2
    rw [hBfin_eq3] at hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact ⟨hnot.1, hnot.2.1, hnot.2.2⟩
  have hC1B := hL_not_B C1 hC1_fin
  have hC2B := hL_not_B C2 hC2_fin
  have hC3B := hL_not_B C3 hC3_fin
  have hL_inj : Function.Injective Larr :=
    fin7_injective_of_pairwise_ne
      hC1_ne_C0.symm hC2_ne_C0.symm hC0_ne_B.1 hC0_ne_B.2.1 hC0_ne_B.2.2 hC3_ne_C0.symm
      hC12 hC1B.1 hC1B.2.1 hC1B.2.2 hC13
      hC2B.1 hC2B.2.1 hC2B.2.2 hC23
      hB01 hB02 hC3B.1.symm
      hB12 hC3B.2.1.symm hC3B.2.2.symm
  have hu0_noB1 := ((htri_disj u0 hu0V hu0_m3).1 hu0_mem.2).1
  have hu0_noB2 := ((htri_disj u0 hu0V hu0_m3).1 hu0_mem.2).2
  have hu1_noB0 : u1 ∉ B0 := fun h ↦ ((htri_disj u1 hu1V hu1_m3).1 h).1 hu1_mem.2
  have hu1_noB2 := (htri_disj u1 hu1V hu1_m3).2 hu1_mem.2
  have hu2_noB0 : u2 ∉ B0 := fun h ↦ ((htri_disj u2 hu2V hu2_m3).1 h).2 hu2_mem.2
  have hu2_noB1 : u2 ∉ B1 := fun h ↦ (htri_disj u2 hu2V hu2_m3).2 h hu2_mem.2
  have hv0_noB1 := ((htri_disj v0 hv0_tri.1 hv0_tri.2.2).1 hv0_tri.2.1).1
  have hv0_noB2 := ((htri_disj v0 hv0_tri.1 hv0_tri.2.2).1 hv0_tri.2.1).2
  have hv1_noB0 : v1 ∉ B0 := fun h ↦ ((htri_disj v1 hv1_tri.1 hv1_tri.2.2).1 h).1 hv1_tri.2.1
  have hv1_noB2 := (htri_disj v1 hv1_tri.1 hv1_tri.2.2).2 hv1_tri.2.1
  have hv2_noB0 : v2 ∉ B0 := fun h ↦ ((htri_disj v2 hv2_tri.1 hv2_tri.2.2).1 h).2 hv2_tri.2.1
  have hv2_noB1 : v2 ∉ B1 := fun h ↦ (htri_disj v2 hv2_tri.1 hv2_tri.2.2).2 h hv2_tri.2.1
  have ho_noC : ∀ C ∈ Cfin, o0 ∉ C ∧ o1 ∉ C ∧ o2 ∉ C := fun C hC ↦
    ⟨fun h ↦ by have := hC_no_ord C hC o0 ho0.1 h; omega,
     fun h ↦ by have := hC_no_ord C hC o1 ho1.1 h; omega,
     fun h ↦ by have := hC_no_ord C hC o2 ho2.1 h; omega⟩
  have hC0_no := ho_noC C0 hC0_fin
  have hC1_no := ho_noC C1 hC1_fin
  have hC2_no := ho_noC C2 hC2_fin
  have hC3_no := ho_noC C3 hC3_fin
  have hincA : ∀ (j : Fin 9) (i : Fin 7), Varr j ∈ Larr i ↔ kmInc j i = true := fun j i ↦
    match j, i with
    | 0, 0 => ⟨fun _ ↦ rfl, fun _ ↦ hu2_mem.1⟩
    | 0, 1 => ⟨fun _ ↦ rfl, fun _ ↦ hu2_C1⟩
    | 0, 2 => ⟨fun h ↦ absurd h hC2_no_u2, fun h ↦ nomatch h⟩
    | 0, 3 => ⟨fun h ↦ absurd h hu2_noB0, fun h ↦ nomatch h⟩
    | 0, 4 => ⟨fun h ↦ absurd h hu2_noB1, fun h ↦ nomatch h⟩
    | 0, 5 => ⟨fun _ ↦ rfl, fun _ ↦ hu2_mem.2⟩
    | 0, 6 => ⟨fun h ↦ absurd h hC3_no_u2, fun h ↦ nomatch h⟩
    | 1, 0 => ⟨fun _ ↦ rfl, fun _ ↦ hu1_mem.1⟩
    | 1, 1 => ⟨fun h ↦ absurd h hC1_no_u1, fun h ↦ nomatch h⟩
    | 1, 2 => ⟨fun _ ↦ rfl, fun _ ↦ hu1_C2⟩
    | 1, 3 => ⟨fun h ↦ absurd h hu1_noB0, fun h ↦ nomatch h⟩
    | 1, 4 => ⟨fun _ ↦ rfl, fun _ ↦ hu1_mem.2⟩
    | 1, 5 => ⟨fun h ↦ absurd h hu1_noB2, fun h ↦ nomatch h⟩
    | 1, 6 => ⟨fun h ↦ absurd h hC3_no_u1, fun h ↦ nomatch h⟩
    | 2, 0 => ⟨fun _ ↦ rfl, fun _ ↦ hu0_mem.1⟩
    | 2, 1 => ⟨fun h ↦ absurd h hC1_no_u0, fun h ↦ nomatch h⟩
    | 2, 2 => ⟨fun h ↦ absurd h hC2_no_u0, fun h ↦ nomatch h⟩
    | 2, 3 => ⟨fun _ ↦ rfl, fun _ ↦ hu0_mem.2⟩
    | 2, 4 => ⟨fun h ↦ absurd h hu0_noB1, fun h ↦ nomatch h⟩
    | 2, 5 => ⟨fun h ↦ absurd h hu0_noB2, fun h ↦ nomatch h⟩
    | 2, 6 => ⟨fun _ ↦ rfl, fun _ ↦ hu0_C3⟩
    | 3, 0 => ⟨fun h ↦ absurd h hv0_not_C0, fun h ↦ nomatch h⟩
    | 3, 1 => ⟨fun _ ↦ rfl, fun _ ↦ hv0_C1⟩
    | 3, 2 => ⟨fun _ ↦ rfl, fun _ ↦ hv0_C2⟩
    | 3, 3 => ⟨fun _ ↦ rfl, fun _ ↦ hv0_tri.2.1⟩
    | 3, 4 => ⟨fun h ↦ absurd h hv0_noB1, fun h ↦ nomatch h⟩
    | 3, 5 => ⟨fun h ↦ absurd h hv0_noB2, fun h ↦ nomatch h⟩
    | 3, 6 => ⟨fun h ↦ absurd h hv0_not_C3, fun h ↦ nomatch h⟩
    | 4, 0 => ⟨fun h ↦ absurd h hv1_not_C0, fun h ↦ nomatch h⟩
    | 4, 1 => ⟨fun _ ↦ rfl, fun _ ↦ hv1_C1⟩
    | 4, 2 => ⟨fun h ↦ absurd h hv1_not_C2, fun h ↦ nomatch h⟩
    | 4, 3 => ⟨fun h ↦ absurd h hv1_noB0, fun h ↦ nomatch h⟩
    | 4, 4 => ⟨fun _ ↦ rfl, fun _ ↦ hv1_tri.2.1⟩
    | 4, 5 => ⟨fun h ↦ absurd h hv1_noB2, fun h ↦ nomatch h⟩
    | 4, 6 => ⟨fun _ ↦ rfl, fun _ ↦ hv1_C3⟩
    | 5, 0 => ⟨fun h ↦ absurd h hv2_not_C0, fun h ↦ nomatch h⟩
    | 5, 1 => ⟨fun h ↦ absurd h hv2_not_C1, fun h ↦ nomatch h⟩
    | 5, 2 => ⟨fun _ ↦ rfl, fun _ ↦ hv2_C2⟩
    | 5, 3 => ⟨fun h ↦ absurd h hv2_noB0, fun h ↦ nomatch h⟩
    | 5, 4 => ⟨fun h ↦ absurd h hv2_noB1, fun h ↦ nomatch h⟩
    | 5, 5 => ⟨fun _ ↦ rfl, fun _ ↦ hv2_tri.2.1⟩
    | 5, 6 => ⟨fun _ ↦ rfl, fun _ ↦ hv2_C3⟩
    | 6, 0 => ⟨fun h ↦ absurd h hC0_no.2.2, fun h ↦ nomatch h⟩
    | 6, 1 => ⟨fun h ↦ absurd h hC1_no.2.2, fun h ↦ nomatch h⟩
    | 6, 2 => ⟨fun h ↦ absurd h hC2_no.2.2, fun h ↦ nomatch h⟩
    | 6, 3 => ⟨fun _ ↦ rfl, fun _ ↦ ho_in_B.2.2.1⟩
    | 6, 4 => ⟨fun _ ↦ rfl, fun _ ↦ ho_in_B.2.2.2.2.2.1⟩
    | 6, 5 => ⟨fun h ↦ absurd h ho_in_B.2.2.2.2.2.2.2.2, fun h ↦ nomatch h⟩
    | 6, 6 => ⟨fun h ↦ absurd h hC3_no.2.2, fun h ↦ nomatch h⟩
    | 7, 0 => ⟨fun h ↦ absurd h hC0_no.2.1, fun h ↦ nomatch h⟩
    | 7, 1 => ⟨fun h ↦ absurd h hC1_no.2.1, fun h ↦ nomatch h⟩
    | 7, 2 => ⟨fun h ↦ absurd h hC2_no.2.1, fun h ↦ nomatch h⟩
    | 7, 3 => ⟨fun _ ↦ rfl, fun _ ↦ ho_in_B.2.1⟩
    | 7, 4 => ⟨fun h ↦ absurd h ho_in_B.2.2.2.2.1, fun h ↦ nomatch h⟩
    | 7, 5 => ⟨fun _ ↦ rfl, fun _ ↦ ho_in_B.2.2.2.2.2.2.2.1⟩
    | 7, 6 => ⟨fun h ↦ absurd h hC3_no.2.1, fun h ↦ nomatch h⟩
    | 8, 0 => ⟨fun h ↦ absurd h hC0_no.1, fun h ↦ nomatch h⟩
    | 8, 1 => ⟨fun h ↦ absurd h hC1_no.1, fun h ↦ nomatch h⟩
    | 8, 2 => ⟨fun h ↦ absurd h hC2_no.1, fun h ↦ nomatch h⟩
    | 8, 3 => ⟨fun h ↦ absurd h ho_in_B.1, fun h ↦ nomatch h⟩
    | 8, 4 => ⟨fun _ ↦ rfl, fun _ ↦ ho_in_B.2.2.2.1⟩
    | 8, 5 => ⟨fun _ ↦ rfl, fun _ ↦ ho_in_B.2.2.2.2.2.2.1⟩
    | 8, 6 => ⟨fun h ↦ absurd h hC3_no.1, fun h ↦ nomatch h⟩
  exact isCombIso_kellyMoser_of_explicit hfin hfinV h7 hcardV Larr Varr hL_mem hV_mem hL_inj hincA

/-- Csima–Sawyer bound for finite non-pencil topological line arrangements with `7` lines that are
not combinatorially isomorphic to `LineArrangement.kellyMoserArrangement`. -/
theorem csima_sawyer_of_ncard_eq_seven
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} (hfin : 𝒜.Finite)
    (harr : TopologicalSpace.IsTopologicalLineArrangement 𝒜)
    (hnp : ¬ IsPencil 𝒜) (h7 : 𝒜.ncard = 7)
    (hnotkm : ¬ IsCombIso 𝒜 kellyMoserArrangement) :
    6 * 𝒜.ncard ≤ 13 * pointCountOfMultiplicity 𝒜 2 := by
  have h3 := three_le_pointCountOfMultiplicity_two_of_isTopologicalLineArrangement
    hfin harr (by omega) hnp
  by_cases ht2 : pointCountOfMultiplicity 𝒜 2 = 3
  · exfalso
    have hle3 := multiplicity_le_three_of_pointCountOfMultiplicity_two_eq_three
      hfin harr (by omega) hnp ht2
    exact hnotkm (isCombIso_kellyMoserArrangement_of_ncard_seven_t2_three
      hfin harr.isLineArrangement h7 ht2 hle3)
  · omega

end KellyMoserUniqueness

end PaperLib.LineArrangement
