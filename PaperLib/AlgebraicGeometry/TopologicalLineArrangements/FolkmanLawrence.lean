module

public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.CsimaSawyer
public import PaperLib.Combinatorics.Matroid.Flat
public import PaperLib.Combinatorics.OrientedMatroid.UnderlyingMatroid.Orientable

import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.ChirotopeSweep
import PaperLib.Combinatorics.OrientedMatroid.Chirotope

/-!
# The Folkman–Lawrence Topological Representation Theorem in Rank 3

This module proves the rank-`3` Folkman–Lawrence topological representation theorem
(`LineArrangement.folkman_lawrence_rank_three_representation`) under standard Lean axioms for simple
rank-`3` oriented matroids (Grassmann–Plücker chirotopes `χ : OrientedMatroid.Chirotope E 3` with
`χ.toMatroid.Simple`), bridges `Matroid.IsOrientable` to crossing pseudoline arrangements and to
`PaperLib.LineArrangement.csima_sawyer_crossing_pseudoline_bound` and Kelly–Moser's bound under
standard Lean axioms, and proves base-case and `Simple`-sharpness witnesses under standard Lean
axioms.

## Main declarations

- `LineArrangement.folkman_lawrence_rank_three_representation`: proves under standard Lean axioms
  that every rank-`3` chirotope `χ : OrientedMatroid.Chirotope E 3` whose underlying matroid
  `χ.toMatroid` is simple admits a finite non-pencil crossing pseudoline arrangement `𝒜` in
  $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ with incidence-preserving bijections `E ≃ ↥𝒜` and
  `↥{H : Set E | χ.toMatroid.IsHyperplane H} ≃ ↥(vertices 𝒜)`.
- `LineArrangement.ncard_indepHyperplane_eq_pointCount_of_rep`,
  `LineArrangement.isOrientable_simple_rank_three_exists_crossingArrangement`: incidence-preserving
  bijection counting lemma and transported Folkman–Lawrence theorem for simple rank-`3` orientable
  matroids, proved under standard Lean axioms.
- `LineArrangement.rank_three_orientable_simple_six_mul_ncard_le_thirteen_mul_indep_hyperplane`,
  `LineArrangement.rank_three_orientable_simple_three_mul_ncard_le_seven_mul_indep_hyperplane`,
  `LineArrangement.rank_three_orientable_simple_exists_indep_hyperplane`:
  unconditional bridges from orientability of simple rank-`3` matroids to lower bounds on
  independent hyperplanes via `PaperLib.LineArrangement.csima_sawyer_crossing_pseudoline_bound`.
- `LineArrangement.coordinateTriangleChirotope`,
  `LineArrangement.coordinateTriangleChirotope_simple`,
  `LineArrangement.coordinateTriangleChirotope_folkman_lawrence_witness`:
  unconditional $3$-element base case proved under standard Lean axioms on
  `LineArrangement.coordinateTriangleArrangement`.
- `LineArrangement.parallelPairRankThreeMatrix`,
  `LineArrangement.parallelPairRankThreeChirotope`,
  `LineArrangement.not_simple_parallelPairRankThreeChirotope`,
  `LineArrangement.not_exists_crossingArrangement_rep_parallelPairRankThree`:
  sharpness witness proved under standard Lean axioms demonstrating that
  `χ.toMatroid.Simple` cannot be dropped from `folkman_lawrence_rank_three_representation`.

## References

* Lamar Chidiac, Winfried Hochstättler, *Independent Hyperplanes in Oriented Paving Matroids*,
  arXiv:2101.12290 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization Matroid

namespace LineArrangement

section FolkmanLawrenceTheorem

private lemma iso_simple {α β : Type*} {M : Matroid α} {N : Matroid β}
    (φ : M.Iso N) (hM : M.Simple) : N.Simple := by
  refine ⟨fun I hIB hIcard ↦ ?_⟩
  have hpre : φ.symm.image I ⊆ M.E := φ.symm.image_subset_ground I
  have hcard : (φ.symm.image I).encard ≤ 2 := by
    rwa [φ.symm.encard_image hIB]
  exact (φ.symm.indep_image_iff hIB).mp (hM.indep_of_encard_le_two hpre hcard)

private lemma isIso_simple_iff {α β : Type*} {M : Matroid α} {N : Matroid β}
    (hiso : M.IsIso N) : M.Simple ↔ N.Simple :=
  let ⟨e⟩ := hiso
  ⟨iso_simple e, iso_simple e.symm⟩

/-- **Folkman–Lawrence Topological Representation Theorem (rank 3).**
Every rank-`3` Grassmann–Plücker chirotope `χ : OrientedMatroid.Chirotope E 3` on a finite ground
type `E` whose underlying matroid `χ.toMatroid` is simple admits a representation by a finite
non-pencil crossing pseudoline arrangement `𝒜` in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$, with
bijections `eL : E ≃ ↥𝒜` (elements to pseudolines) and
`eV : ↥{H : Set E | χ.toMatroid.IsHyperplane H} ≃ ↥(vertices 𝒜)` (hyperplanes to intersection
vertices) preserving point–line incidence.

Proved under standard Lean axioms by acyclic reorientation and Grassmann–Plücker sweep into a
projective wiring diagram (`LineArrangement.exists_wiringDiagram_of_simple_chirotope`) followed by
projective piecewise-linear shear compactification
(`LineArrangement.WiringDiagram.isCrossingPseudolineArrangement`). -/
theorem folkman_lawrence_rank_three_representation
    {E : Type*} [Fintype E] [DecidableEq E]
    (χ : OrientedMatroid.Chirotope E 3) (hsimple : χ.toMatroid.Simple) :
    ∃ (𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))),
      𝒜.Finite ∧
        TopologicalSpace.IsCrossingPseudolineArrangement 𝒜 ∧
        ¬ IsPencil 𝒜 ∧
        ∃ (eL : E ≃ ↥𝒜)
          (eV : ↥{H : Set E | χ.toMatroid.IsHyperplane H} ≃ ↥(vertices 𝒜)),
          ∀ (x : E) (H : ↥{H : Set E | χ.toMatroid.IsHyperplane H}),
            x ∈ H.val ↔ (eV H).val ∈ (eL x).val := by
  have hcard : 3 ≤ Fintype.card E := χ.rank_le_card
  let n : ℕ := Fintype.card E - 1
  have hn : 2 ≤ n := by omega
  have hcard_eq : Fintype.card E = n + 1 := by omega
  let e₀ : E ≃ Fin (n + 1) := (Fintype.equivFin E).trans (finCongr hcard_eq)
  let χ₀ : OrientedMatroid.Chirotope (Fin (n + 1)) 3 := χ.mapEquiv e₀
  have hsimple₀ : χ₀.toMatroid.Simple :=
    (isIso_simple_iff (χ.mapEquiv_toMatroid_isIso e₀)).mpr hsimple
  obtain ⟨W, eL₁, eH₁, hinc₁⟩ := exists_wiringDiagram_of_simple_chirotope hn χ₀ hsimple₀
  have hchi_eq : ∀ a b x : E, chi3 χ₀ (e₀ a) (e₀ b) (e₀ x) = chi3 χ a b x := fun a b x ↦ by
    have hcomp : e₀.symm ∘ ![e₀ a, e₀ b, e₀ x] = ![a, b, x] := by
      ext i; fin_cases i <;> simp
    change χ (e₀.symm ∘ ![e₀ a, e₀ b, e₀ x]) = χ ![a, b, x]
    rw [hcomp]
  have hlineSet_img : ∀ a b : E, e₀ '' lineSet χ a b = lineSet χ₀ (e₀ a) (e₀ b) := fun a b ↦ by
    ext y
    refine ⟨fun ⟨x, hx, hy⟩ ↦ ?_, fun hy ↦ ⟨e₀.symm y, ?_, e₀.apply_symm_apply y⟩⟩
    · subst hy; simpa [mem_lineSet_iff, hchi_eq] using hx
    · have h := hchi_eq a b (e₀.symm y)
      rw [e₀.apply_symm_apply] at h
      exact h.symm.trans hy
  have hisHyp_img : ∀ H : Set E,
      χ.toMatroid.IsHyperplane H ↔ χ₀.toMatroid.IsHyperplane (e₀ '' H) := fun H ↦ by
    rw [isHyperplane_iff_exists_lineSet χ hsimple, isHyperplane_iff_exists_lineSet χ₀ hsimple₀]
    refine ⟨fun ⟨a, b, hab, hEq⟩ ↦ ⟨e₀ a, e₀ b, e₀.injective.ne hab, hEq ▸ hlineSet_img a b⟩,
      fun ⟨a', b', hab', hEq⟩ ↦ ⟨e₀.symm a', e₀.symm b', e₀.symm.injective.ne hab', ?_⟩⟩
    apply Set.image_injective.mpr e₀.injective
    rw [hEq, hlineSet_img, e₀.apply_symm_apply, e₀.apply_symm_apply]
  let eH₀ : ↥{H : Set E | χ.toMatroid.IsHyperplane H} ≃
      ↥{H : Set (Fin (n + 1)) | χ₀.toMatroid.IsHyperplane H} :=
    { toFun := fun H ↦ ⟨e₀ '' H.val, (hisHyp_img H.val).mp H.property⟩
      invFun := fun H' ↦ ⟨e₀.symm '' H'.val, (hisHyp_img _).mpr (by
        have hEq : e₀ '' (e₀.symm '' H'.val) = H'.val := by ext y; simp
        rw [hEq]; exact H'.property)⟩
      left_inv := fun H ↦ Subtype.ext (by ext x; simp)
      right_inv := fun H' ↦ Subtype.ext (by ext y; simp) }
  refine ⟨W.arrangement, W.finite_arrangement, W.isCrossingPseudolineArrangement,
    W.not_isPencil_arrangement, e₀.trans (eL₁.trans W.lineEquiv),
    eH₀.trans (eH₁.trans W.vertexEquiv), fun x H ↦ ?_⟩
  have hx_mem : x ∈ H.val ↔ e₀ x ∈ (eH₀ H).val :=
    ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hEq⟩ ↦ e₀.injective hEq ▸ hy⟩
  have h1 := hinc₁ (e₀ x) (eH₀ H)
  have h2 := W.mem_vertexEquiv_iff (eH₁ (eH₀ H)) (eL₁ (e₀ x))
  simp only [Equiv.trans_apply]
  rcases h : eH₁ (eH₀ H) with t | s <;>
    { rw [h] at h1 h2; exact hx_mem.trans (h1.trans h2.symm) }

end FolkmanLawrenceTheorem

section Corollaries

private lemma isHyperplane_indep_iff_ncard_eq_two {α : Type*} {M : Matroid α} [M.Finite]
    (hr : M.rank = 3) {H : Set α} (hH : M.IsHyperplane H) :
    M.Indep H ↔ H.ncard = 2 := by
  have hrk : M.rk H = 2 := by
    have h := (Matroid.isHyperplane_iff_rk_add_one_eq_rank.mp hH).2
    omega
  constructor
  · intro hI
    rw [← hI.rk_eq_ncard, hrk]
  · intro hcard
    rw [← M.nullity_eq_zero_iff_indep hH.subset_ground (M.set_finite H hH.subset_ground),
      M.nullity_def, Set.inter_eq_self_of_subset_left hH.subset_ground, hrk, hcard, Nat.sub_self]

/-- Under an incidence-preserving bijection from a finite rank-`3` matroid `M` and its hyperplanes
onto `(𝒜, vertices 𝒜)`, the number of independent hyperplanes of `M` equals the number of ordinary
(multiplicity-`2`) vertices `pointCountOfMultiplicity 𝒜 2`. -/
theorem ncard_indepHyperplane_eq_pointCount_of_rep
    {α X : Type*} {M : Matroid α} [M.Finite] (hr : M.rank = 3)
    {𝒜 : Set (Set X)} (eL : ↥M.E ≃ ↥𝒜)
    (eV : ↥{H : Set α | M.IsHyperplane H} ≃ ↥(vertices 𝒜))
    (hinc : ∀ (x : M.E) (H : ↥{H : Set α | M.IsHyperplane H}),
      x.val ∈ H.val ↔ (eV H).val ∈ (eL x).val) :
    {H : Set α | M.IsHyperplane H ∧ M.Indep H}.ncard = pointCountOfMultiplicity 𝒜 2 := by
  have hncard_mul : ∀ (H : ↥{H : Set α | M.IsHyperplane H}),
      H.val.ncard = multiplicity 𝒜 (eV H).val := fun H ↦ by
    rw [multiplicity_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    have hHE : H.val ⊆ M.E := H.property.subset_ground
    let eqv : ↥H.val ≃ ↥{L ∈ 𝒜 | (eV H).val ∈ L} :=
      { toFun := fun x ↦
          let xE : M.E := ⟨x.val, hHE x.property⟩
          ⟨(eL xE).val, (eL xE).property, (hinc xE H).mp x.property⟩
        invFun := fun L ↦
          let xE := eL.symm ⟨L.val, L.property.1⟩
          ⟨xE.val, (hinc xE H).mpr (by
            have hmem := L.property.2
            have heq : (eL xE).val = L.val := by simp [xE]
            rwa [heq])⟩
        left_inv := fun x ↦ Subtype.ext (by simp)
        right_inv := fun L ↦ Subtype.ext (by simp) }
    exact Nat.card_congr eqv
  rw [pointCountOfMultiplicity_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  let eqvH : ↥{H : Set α | M.IsHyperplane H ∧ M.Indep H} ≃ ↥(verticesOfMultiplicity 𝒜 2) :=
    { toFun := fun H ↦
        let H0 : ↥{H : Set α | M.IsHyperplane H} := ⟨H.val, H.property.1⟩
        let hc : H.val.ncard = 2 :=
          (isHyperplane_indep_iff_ncard_eq_two hr H.property.1).mp H.property.2
        ⟨(eV H0).val, mem_verticesOfMultiplicity_iff.mpr ⟨(eV H0).property, by
          rw [← hncard_mul H0]
          exact hc⟩⟩
      invFun := fun p ↦
        let hp := mem_verticesOfMultiplicity_iff.mp p.property
        let H0 := eV.symm ⟨p.val, hp.1⟩
        have hmul : H0.val.ncard = 2 := by
          have h := hncard_mul H0
          rw [eV.apply_symm_apply] at h
          exact h.trans hp.2
        ⟨H0.val, H0.property, (isHyperplane_indep_iff_ncard_eq_two hr H0.property).mpr hmul⟩
      left_inv := fun H ↦ Subtype.ext (by simp)
      right_inv := fun p ↦ Subtype.ext (by simp) }
  exact Nat.card_congr eqvH

private lemma isIso_isHyperplane_iff {α β : Type*} {M : Matroid α} {N : Matroid β}
    (φ : M.Iso N) {H : Set α} (hHE : H ⊆ M.E) :
    M.IsHyperplane H ↔ N.IsHyperplane (φ.image H) := by
  rw [Matroid.isHyperplane_iff_compl_isCocircuit, Matroid.isHyperplane_iff_compl_isCocircuit,
    and_iff_left hHE, and_iff_left (φ.image_subset_ground H)]
  have himg : φ.dual.image (M.E \ H) = N.E \ φ.image H := by
    rw [φ.dual_image, φ.image_sdiff, φ.image_ground]
  rw [← himg]
  exact (φ.dual.isCircuit_image_iff Set.sdiff_subset).symm

/-- **Transported Folkman–Lawrence Theorem for simple rank-`3` orientable matroids.**
Every simple orientable matroid `M : Matroid α` of rank `3` admits a finite non-pencil crossing
pseudoline arrangement `𝒜` in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ with incidence-preserving
bijections `↥M.E ≃ ↥𝒜` and `↥{H : Set α | M.IsHyperplane H} ≃ ↥(vertices 𝒜)` matching
independent hyperplanes of `M` to ordinary (multiplicity-`2`) vertices of `𝒜`. -/
theorem isOrientable_simple_rank_three_exists_crossingArrangement
    {α : Type*} {M : Matroid α}
    (hO : M.IsOrientable) (hsimple : M.Simple) (hr : M.rank = 3) :
    ∃ (𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))),
      𝒜.Finite ∧
        TopologicalSpace.IsCrossingPseudolineArrangement 𝒜 ∧
        ¬ IsPencil 𝒜 ∧
        M.E.ncard = 𝒜.ncard ∧
        {H : Set α | M.IsHyperplane H ∧ M.Indep H}.ncard = pointCountOfMultiplicity 𝒜 2 ∧
        ∃ (eL : ↥M.E ≃ ↥𝒜)
          (eV : ↥{H : Set α | M.IsHyperplane H} ≃ ↥(vertices 𝒜)),
          ∀ (x : M.E) (H : ↥{H : Set α | M.IsHyperplane H}),
            x.val ∈ H.val ↔ (eV H).val ∈ (eL x).val := by
  have _ : M.Finite := hO.finite
  obtain ⟨_, n, χ, hiso⟩ := hO
  let χ₃ : OrientedMatroid.Chirotope (Fin n) 3 := χ.castRank hr
  have hiso₃ : M.IsIso χ₃.toMatroid := by
    simpa [χ₃, OrientedMatroid.Chirotope.castRank_toMatroid] using hiso
  have hsimple₃ : χ₃.toMatroid.Simple := (isIso_simple_iff hiso₃).mp hsimple
  obtain ⟨𝒜, hfin, hcross, hnotp, eL₀, eV₀, hinc₀⟩ :=
    folkman_lawrence_rank_three_representation χ₃ hsimple₃
  obtain ⟨φ⟩ := hiso₃
  let eL : ↥M.E ≃ ↥𝒜 :=
    { toFun := fun x ↦ eL₀ (φ.toEquiv x).val
      invFun := fun L ↦ φ.toEquiv.symm ⟨eL₀.symm L, Set.mem_univ _⟩
      left_inv := fun x ↦ by
        simp only [Equiv.symm_apply_apply, Subtype.coe_eta]
      right_inv := fun L ↦ by
        simp only [Equiv.apply_symm_apply] }
  let eH : ↥{H : Set α | M.IsHyperplane H} ≃ ↥{H : Set (Fin n) | χ₃.toMatroid.IsHyperplane H} :=
    { toFun := fun H ↦
        ⟨φ.image H.val, (isIso_isHyperplane_iff φ H.property.subset_ground).mp H.property⟩
      invFun := fun H' ↦
        ⟨φ.symm.image H'.val,
          (isIso_isHyperplane_iff φ.symm H'.property.subset_ground).mp H'.property⟩
      left_inv := fun H ↦ Subtype.ext (φ.symm_image_image H.property.subset_ground)
      right_inv := fun H' ↦ Subtype.ext (φ.image_symm_image H'.property.subset_ground) }
  let eV : ↥{H : Set α | M.IsHyperplane H} ≃ ↥(vertices 𝒜) := eH.trans eV₀
  have hinc : ∀ (x : M.E) (H : ↥{H : Set α | M.IsHyperplane H}),
      x.val ∈ H.val ↔ (eV H).val ∈ (eL x).val := fun x H ↦ by
    have hx_mem : x.val ∈ H.val ↔ (φ.toEquiv x).val ∈ (eH H).val := by
      change x.val ∈ H.val ↔ (φ.toEquiv x).val ∈ φ.image H.val
      rw [φ.image_def]
      constructor
      · intro hx
        exact ⟨φ.toEquiv x, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, hEq⟩
        exact (congr_arg Subtype.val (φ.toEquiv.injective (Subtype.ext hEq))) ▸ hy
    exact hx_mem.trans (hinc₀ (φ.toEquiv x).val (eH H))
  have hcardE : M.E.ncard = 𝒜.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr eL
  have hcardH :
      {H : Set α | M.IsHyperplane H ∧ M.Indep H}.ncard = pointCountOfMultiplicity 𝒜 2 :=
    ncard_indepHyperplane_eq_pointCount_of_rep hr eL eV hinc
  exact ⟨𝒜, hfin, hcross, hnotp, hcardE, hcardH, eL, eV, hinc⟩

/-- **Csima–Sawyer bound for orientable simple rank-3 matroids with at least 8 elements.**
Every simple orientable matroid `M` of rank `3` with `8 ≤ M.E.ncard` satisfies
`6 * M.E.ncard ≤ 13 * {H | M.IsHyperplane H ∧ M.Indep H}.ncard`. -/
theorem rank_three_orientable_simple_six_mul_ncard_le_thirteen_mul_indep_hyperplane
    {α : Type*} {M : Matroid α}
    (hO : M.IsOrientable) (hsimple : M.Simple) (hr : M.rank = 3) (h8 : 8 ≤ M.E.ncard) :
    6 * M.E.ncard ≤ 13 * {H : Set α | M.IsHyperplane H ∧ M.Indep H}.ncard := by
  obtain ⟨𝒜, hfin, hcross, hnotp, hcardE, hcardH, -, -, -⟩ :=
    isOrientable_simple_rank_three_exists_crossingArrangement hO hsimple hr
  rw [hcardE, hcardH]
  exact PaperLib.LineArrangement.six_mul_ncard_le_thirteen_mul_pointCount_of_eight_le
    hfin hcross hnotp (hcardE ▸ h8)

/-- **Kelly–Moser bound for orientable simple rank-3 matroids with at least 7 elements.**
Every simple orientable matroid `M` of rank `3` with `7 ≤ M.E.ncard` satisfies
`3 * M.E.ncard ≤ 7 * {H | M.IsHyperplane H ∧ M.Indep H}.ncard`. -/
theorem rank_three_orientable_simple_three_mul_ncard_le_seven_mul_indep_hyperplane
    {α : Type*} {M : Matroid α}
    (hO : M.IsOrientable) (hsimple : M.Simple) (hr : M.rank = 3) (h7 : 7 ≤ M.E.ncard) :
    3 * M.E.ncard ≤ 7 * {H : Set α | M.IsHyperplane H ∧ M.Indep H}.ncard := by
  by_cases h8 : 8 ≤ M.E.ncard
  · have hcs :=
      rank_three_orientable_simple_six_mul_ncard_le_thirteen_mul_indep_hyperplane hO hsimple hr h8
    omega
  · have h7eq : M.E.ncard = 7 := by omega
    obtain ⟨𝒜, hfin, hcross, hnotp, hcardE, hcardH, -, -, -⟩ :=
      isOrientable_simple_rank_three_exists_crossingArrangement hO hsimple hr
    have h3 := PaperLib.LineArrangement.three_le_pointCountOfMultiplicity_two_of_seven_le
      hfin hcross hnotp (hcardE ▸ h7)
    rw [h7eq, hcardH]
    omega

/-- **Rank-3 oriented Sylvester–Gallai theorem:** every simple orientable matroid of rank `3` has at
least one independent hyperplane. -/
theorem rank_three_orientable_simple_exists_indep_hyperplane
    {α : Type*} {M : Matroid α}
    (hO : M.IsOrientable) (hsimple : M.Simple) (hr : M.rank = 3) :
    ∃ H : Set α, M.IsHyperplane H ∧ M.Indep H := by
  have _ : M.Finite := hO.finite
  obtain ⟨𝒜, hfin, hcross, hnotp, -, hcardH, -, -, -⟩ :=
    isOrientable_simple_rank_three_exists_crossingArrangement hO hsimple hr
  obtain ⟨p, hp⟩ := PaperLib.LineArrangement.ordinaryVertices_nonempty_of_not_isPencil
    hfin hcross hnotp
  have hpos : 0 < {H : Set α | M.IsHyperplane H ∧ M.Indep H}.ncard := by
    rw [hcardH, ← ncard_ordinaryVertices_eq]
    exact (Set.ncard_pos ((finite_vertices hfin hcross.isLineArrangement).subset
      (verticesOfMultiplicity_subset_vertices 𝒜 2))).mpr ⟨p, hp⟩
  exact Set.nonempty_of_ncard_ne_zero hpos.ne'

end Corollaries

section BaseAndSharpnessWitnesses

/-- The canonical rank-`3` chirotope on `Fin 3` induced by the identity matrix $I_3$ over
$\mathbb{R}$. -/
noncomputable def coordinateTriangleChirotope : OrientedMatroid.Chirotope (Fin 3) 3 :=
  OrientedMatroid.vectorChirotope (1 : Matrix (Fin 3) (Fin 3) ℝ) (by simp)

@[simp]
theorem coordinateTriangleChirotope_apply (f : Fin 3 → Fin 3) :
    coordinateTriangleChirotope f =
      SignType.sign ((1 : Matrix (Fin 3) (Fin 3) ℝ).submatrix id f).det :=
  rfl

private lemma coordinateTriangleChirotope_isBase_iff (B : Set (Fin 3)) :
    coordinateTriangleChirotope.toMatroid.IsBase B ↔ B = Set.univ := by
  rw [OrientedMatroid.Chirotope.toMatroid_isBase_iff]
  constructor
  · rintro ⟨f, rfl, hf⟩
    have hinj : Function.Injective f := coordinateTriangleChirotope.injective_of_ne_zero hf
    exact Set.eq_univ_of_forall fun i ↦ by
      have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hinj
      exact hsurj i
  · rintro rfl
    refine ⟨id, Set.range_id, ?_⟩
    rw [coordinateTriangleChirotope, OrientedMatroid.vectorChirotope_apply]
    have hmat : ((1 : Matrix (Fin 3) (Fin 3) ℝ).submatrix id id) = 1 := rfl
    rw [hmat, Matrix.det_one]
    simp

/-- The underlying matroid of `coordinateTriangleChirotope` equals `Matroid.freeOn Set.univ`. -/
theorem coordinateTriangleChirotope_toMatroid_eq :
    coordinateTriangleChirotope.toMatroid = Matroid.freeOn Set.univ := by
  refine Matroid.ext_isBase rfl fun B _ ↦ ?_
  rw [coordinateTriangleChirotope_isBase_iff, Matroid.freeOn_isBase_iff]

/-- `coordinateTriangleChirotope.toMatroid` is simple. -/
theorem coordinateTriangleChirotope_simple : coordinateTriangleChirotope.toMatroid.Simple := by
  rw [coordinateTriangleChirotope_toMatroid_eq]
  exact Matroid.freeOn_simple Set.univ

private lemma isHyperplane_freeOn_univ_iff (H : Set (Fin 3)) :
    (Matroid.freeOn (Set.univ : Set (Fin 3))).IsHyperplane H ↔
      ∃ i : Fin 3, H = ({i} : Set (Fin 3))ᶜ := by
  have _ : (Matroid.freeOn (Set.univ : Set (Fin 3))).RankFinite := by
    refine ⟨Set.univ, Matroid.freeOn_isBase_iff.mpr rfl, Set.finite_univ⟩
  rw [Matroid.isHyperplane_iff_rk_add_one_eq_rank]
  have hrank : (Matroid.freeOn (Set.univ : Set (Fin 3))).rank = 3 := by
    rw [Matroid.rank_def, Matroid.eRank_freeOn, Set.encard_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    rfl
  rw [hrank]
  have hrk : ∀ S : Set (Fin 3), (Matroid.freeOn (Set.univ : Set (Fin 3))).rk S = S.ncard := by
    intro S
    exact (Matroid.freeOn_indep_iff.mpr (Set.subset_univ S)).rk_eq_ncard
  have hflat : ∀ S : Set (Fin 3), (Matroid.freeOn (Set.univ : Set (Fin 3))).IsFlat S := fun S ↦ by
    rw [Matroid.isFlat_iff_closure_eq, Matroid.freeOn_closure_eq, Set.inter_univ]
  simp_rw [hflat, hrk, true_and]
  constructor
  · intro hcard
    have hcomp : Hᶜ.ncard = 1 := by
      have h := Set.ncard_add_ncard_compl H
      simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h
      omega
    obtain ⟨i, hi⟩ := Set.ncard_eq_one.mp hcomp
    refine ⟨i, ?_⟩
    rw [← compl_compl H, hi]
  · rintro ⟨i, rfl⟩
    have h := Set.ncard_add_ncard_compl ({i}ᶜ : Set (Fin 3))
    rw [compl_compl, Set.ncard_singleton] at h
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h
    omega

/-- **Unconditional $3$-element base case under standard Lean axioms:**
`coordinateTriangleChirotope` satisfies the full conclusion of
`folkman_lawrence_rank_three_representation` via `LineArrangement.coordinateTriangleArrangement`.
-/
theorem coordinateTriangleChirotope_folkman_lawrence_witness :
    coordinateTriangleArrangement.Finite ∧
      TopologicalSpace.IsCrossingPseudolineArrangement coordinateTriangleArrangement ∧
      ¬ IsPencil coordinateTriangleArrangement ∧
      ∃ (eL : Fin 3 ≃ ↥coordinateTriangleArrangement)
        (eV : ↥{H : Set (Fin 3) | coordinateTriangleChirotope.toMatroid.IsHyperplane H} ≃
          ↥(vertices coordinateTriangleArrangement)),
        ∀ (x : Fin 3)
          (H : ↥{H : Set (Fin 3) | coordinateTriangleChirotope.toMatroid.IsHyperplane H}),
          x ∈ H.val ↔ (eV H).val ∈ (eL x).val := by
  refine ⟨finite_coordinateTriangleArrangement,
    PaperLib.LineArrangement.isCrossingPseudolineArrangement_coordinateTriangleArrangement,
    not_isPencil_coordinateTriangleArrangement, ?_⟩
  let eL : Fin 3 ≃ ↥coordinateTriangleArrangement :=
    { toFun := fun i ↦
        ⟨Projectivization.orthogonalLine (coordinatePoint i),
          mem_coordinateTriangleArrangement_iff.mpr ⟨i, rfl⟩⟩
      invFun := fun L ↦ Classical.choose (mem_coordinateTriangleArrangement_iff.mp L.property)
      left_inv := fun i ↦ by
        have hspec := Classical.choose_spec
          (mem_coordinateTriangleArrangement_iff.mp
            (mem_coordinateTriangleArrangement_iff.mpr ⟨i, rfl⟩))
        exact coordinatePoint_injective (Projectivization.orthogonalLine_injective hspec)
      right_inv := fun L ↦ Subtype.ext
        (Classical.choose_spec (mem_coordinateTriangleArrangement_iff.mp L.property)) }
  let hH_iff : ∀ H : Set (Fin 3),
      coordinateTriangleChirotope.toMatroid.IsHyperplane H ↔
        ∃ i : Fin 3, H = ({i} : Set (Fin 3))ᶜ :=
    fun H ↦ by rw [coordinateTriangleChirotope_toMatroid_eq]; exact isHyperplane_freeOn_univ_iff H
  let hvert : ∀ p : ↥(vertices coordinateTriangleArrangement),
      p.val ∈ Set.range coordinatePoint := fun p ↦
    vertices_coordinateTriangleArrangement ▸ p.property
  let eV : ↥{H : Set (Fin 3) | coordinateTriangleChirotope.toMatroid.IsHyperplane H} ≃
      ↥(vertices coordinateTriangleArrangement) :=
    { toFun := fun H ↦
        let i := Classical.choose ((hH_iff H.val).mp H.property)
        ⟨coordinatePoint i,
          by rw [vertices_coordinateTriangleArrangement]; exact ⟨i, rfl⟩⟩
      invFun := fun p ↦
        let i := Classical.choose (hvert p)
        ⟨({i} : Set (Fin 3))ᶜ, (hH_iff _).mpr ⟨i, rfl⟩⟩
      left_inv := fun H ↦ Subtype.ext (by
        dsimp only
        set i := Classical.choose ((hH_iff H.val).mp H.property)
        have hi : H.val = ({i} : Set (Fin 3))ᶜ :=
          Classical.choose_spec ((hH_iff H.val).mp H.property)
        let p₀ : ↥(vertices coordinateTriangleArrangement) :=
          ⟨coordinatePoint i, by rw [vertices_coordinateTriangleArrangement]; exact ⟨i, rfl⟩⟩
        have hi_eq : Classical.choose (hvert p₀) = i :=
          coordinatePoint_injective (Classical.choose_spec (hvert p₀))
        change ({Classical.choose (hvert p₀)} : Set (Fin 3))ᶜ = H.val
        rw [hi_eq, ← hi])
      right_inv := fun p ↦ Subtype.ext (by
        dsimp only
        set i := Classical.choose (hvert p)
        have hip : coordinatePoint i = p.val := Classical.choose_spec (hvert p)
        set j := Classical.choose ((hH_iff ({i} : Set (Fin 3))ᶜ).mp ((hH_iff _).mpr ⟨i, rfl⟩))
        have hj : ({i} : Set (Fin 3))ᶜ = ({j} : Set (Fin 3))ᶜ :=
          Classical.choose_spec ((hH_iff ({i} : Set (Fin 3))ᶜ).mp ((hH_iff _).mpr ⟨i, rfl⟩))
        have hij : i = j := by
          have hsi : ({i} : Set (Fin 3)) = {j} := by
            rw [← compl_compl ({i} : Set (Fin 3)), hj, compl_compl]
          exact Set.singleton_eq_singleton_iff.mp hsi
        change coordinatePoint j = p.val
        rw [← hij, hip]) }
  refine ⟨eL, eV, fun x H ↦ ?_⟩
  set i := Classical.choose ((hH_iff H.val).mp H.property)
  have hi : H.val = ({i} : Set (Fin 3))ᶜ := Classical.choose_spec ((hH_iff H.val).mp H.property)
  change x ∈ H.val ↔ coordinatePoint i ∈ Projectivization.orthogonalLine (coordinatePoint x)
  rw [hi, Set.mem_compl_iff, Set.mem_singleton_iff, coordinatePoint_mem_orthogonalLine_iff, ne_comm]

/-- A `3 × 4` real matrix `[e_0 | e_1 | e_2 | e_0]` with repeated column `0` and `3`, representing a
non-simple rank-`3` orientable matroid on `Fin 4`. -/
def parallelPairRankThreeMatrix : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if j.val < 3 then (if i.val = j.val then 1 else 0)
    else (if i.val = 0 then 1 else 0)

@[simp]
theorem parallelPairRankThreeMatrix_apply (i : Fin 3) (j : Fin 4) :
    parallelPairRankThreeMatrix i j =
      if j.val < 3 then (if i.val = j.val then 1 else 0)
      else (if i.val = 0 then 1 else 0) :=
  rfl

/-- The matrix `parallelPairRankThreeMatrix` has rank `3`. -/
theorem parallelPairRankThreeMatrix_rank : parallelPairRankThreeMatrix.rank = 3 := by
  refine le_antisymm (Matrix.rank_le_height parallelPairRankThreeMatrix) ?_
  let f : Fin 3 → Fin 4 := Fin.castSucc
  have hsub : parallelPairRankThreeMatrix.submatrix id f = 1 := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, parallelPairRankThreeMatrix, Matrix.of_apply,
      f, Fin.val_castSucc, j.isLt, ↓reduceIte, Matrix.one_apply, Fin.ext_iff]
  have hdet : (parallelPairRankThreeMatrix.submatrix id f).det ≠ 0 := by
    rw [hsub, Matrix.det_one]
    exact one_ne_zero
  have hcol := Matrix.linearIndependent_cols_of_det_ne_zero hdet
  have hle : Module.finrank ℝ (Submodule.span ℝ (Set.range
      (parallelPairRankThreeMatrix.submatrix id f).col)) ≤ parallelPairRankThreeMatrix.rank := by
    rw [← Matrix.finrank_span_range_col]
    refine Submodule.finrank_mono (Submodule.span_mono ?_)
    rintro _ ⟨j, rfl⟩
    exact ⟨f j, rfl⟩
  rw [hcol.span_eq_top_of_card_eq_finrank' (by simp), finrank_top] at hle
  simpa using hle

/-- Canonical rank-`3` chirotope on `Fin 4` with parallel elements `0` and `3`. -/
noncomputable def parallelPairRankThreeChirotope : OrientedMatroid.Chirotope (Fin 4) 3 :=
  OrientedMatroid.vectorChirotope parallelPairRankThreeMatrix parallelPairRankThreeMatrix_rank

@[simp]
theorem parallelPairRankThreeChirotope_apply (f : Fin 3 → Fin 4) :
    parallelPairRankThreeChirotope f =
      SignType.sign (parallelPairRankThreeMatrix.submatrix id f).det :=
  rfl

private lemma parallelPairRankThreeChirotope_not_indep_03 :
    ¬ parallelPairRankThreeChirotope.toMatroid.Indep ({0, 3} : Set (Fin 4)) := by
  rw [OrientedMatroid.Chirotope.toMatroid_indep_iff]
  rintro ⟨f, h03, hf⟩
  have h0f : 0 ∈ Set.range f := h03 (Set.mem_insert 0 _)
  have h3f : 3 ∈ Set.range f := h03 (Set.mem_insert_of_mem 0 rfl)
  obtain ⟨a, ha⟩ := h0f
  obtain ⟨b, hb⟩ := h3f
  have hab : a ≠ b := fun h ↦ by
    have h03' : (0 : Fin 4) = 3 := ha.symm.trans (h ▸ hb)
    exact (by decide : (0 : Fin 4) ≠ 3) h03'
  rw [parallelPairRankThreeChirotope, OrientedMatroid.vectorChirotope_apply, sign_ne_zero] at hf
  have hcol := Matrix.linearIndependent_cols_of_det_ne_zero hf
  have heqcol :
      (parallelPairRankThreeMatrix.submatrix id f).col a =
        (parallelPairRankThreeMatrix.submatrix id f).col b := by
    ext i
    simp [Matrix.col, parallelPairRankThreeMatrix, ha, hb]
  exact hab (hcol.injective heqcol)

/-- The underlying matroid of `parallelPairRankThreeChirotope` is not simple because elements `0`
and `3` are parallel. -/
theorem not_simple_parallelPairRankThreeChirotope :
    ¬ parallelPairRankThreeChirotope.toMatroid.Simple := by
  intro hs
  exact parallelPairRankThreeChirotope_not_indep_03
    (@Matroid.pair_indep _ _ hs 0 3 (Set.mem_univ 0) (Set.mem_univ 3))

private lemma parallelPairRankThree_indep_hyps_ncard :
    {H : Set (Fin 4) | parallelPairRankThreeChirotope.toMatroid.IsHyperplane H ∧
      parallelPairRankThreeChirotope.toMatroid.Indep H}.ncard = 1 := by
  let M := parallelPairRankThreeChirotope.toMatroid
  let f12 : Fin 3 → Fin 4 := Fin.castSucc
  have hf12 : parallelPairRankThreeChirotope f12 ≠ 0 := by
    rw [parallelPairRankThreeChirotope, OrientedMatroid.vectorChirotope_apply]
    have hsub : parallelPairRankThreeMatrix.submatrix id f12 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [f12, parallelPairRankThreeMatrix]
    rw [hsub, Matrix.det_one]
    simp
  let f312 : Fin 3 → Fin 4 := ![3, 1, 2]
  have hf312 : parallelPairRankThreeChirotope f312 ≠ 0 := by
    rw [parallelPairRankThreeChirotope, OrientedMatroid.vectorChirotope_apply]
    have hsub : parallelPairRankThreeMatrix.submatrix id f312 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [f312, parallelPairRankThreeMatrix]
    rw [hsub, Matrix.det_one]
    simp
  have h12 : M.IsHyperplane ({1, 2} : Set (Fin 4)) ∧ M.Indep ({1, 2} : Set (Fin 4)) := by
    have h12ind : M.Indep ({1, 2} : Set (Fin 4)) := by
      rw [OrientedMatroid.Chirotope.toMatroid_indep_iff]
      refine ⟨f12, ?_, hf12⟩
      rintro x (rfl | rfl)
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    have h12card : ({1, 2} : Set (Fin 4)).ncard = 2 := Set.ncard_pair (by decide)
    have h12rk : M.rk ({1, 2} : Set (Fin 4)) + 1 = M.rank := by
      rw [h12ind.rk_eq_ncard, h12card, OrientedMatroid.Chirotope.toMatroid_rank]
    have hnot0 : (0 : Fin 4) ∉ M.closure ({1, 2} : Set (Fin 4)) := by
      rw [M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set _) (Set.mem_univ _)]
      have hins_ind : M.Indep (insert (0 : Fin 4) {1, 2}) := by
        rw [OrientedMatroid.Chirotope.toMatroid_indep_iff]
        refine ⟨f12, ?_, hf12⟩
        rintro x (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      rw [hins_ind.rk_eq_ncard, Set.ncard_insert_of_notMem (by decide), h12card, h12ind.rk_eq_ncard,
        h12card]
      decide
    have hnot3 : (3 : Fin 4) ∉ M.closure ({1, 2} : Set (Fin 4)) := by
      rw [M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set _) (Set.mem_univ _)]
      have hins_ind : M.Indep (insert (3 : Fin 4) {1, 2}) := by
        rw [OrientedMatroid.Chirotope.toMatroid_indep_iff]
        refine ⟨f312, ?_, hf312⟩
        rintro x (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      rw [hins_ind.rk_eq_ncard, Set.ncard_insert_of_notMem (by decide), h12card, h12ind.rk_eq_ncard,
        h12card]
      decide
    have hflat : M.IsFlat ({1, 2} : Set (Fin 4)) := by
      rw [Matroid.isFlat_iff_closure_eq]
      refine Set.Subset.antisymm (fun x hx ↦ ?_) (M.subset_closure _ (Set.subset_univ _))
      fin_cases x
      · exact absurd hx hnot0
      · exact Set.mem_insert 1 _
      · exact Set.mem_insert_of_mem 1 (Set.mem_singleton 2)
      · exact absurd hx hnot3
    exact ⟨Matroid.isHyperplane_iff_rk_add_one_eq_rank.mpr ⟨hflat, h12rk⟩, h12ind⟩
  have heq : {H : Set (Fin 4) | M.IsHyperplane H ∧ M.Indep H} = {({1, 2} : Set (Fin 4))} := by
    ext H
    rw [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨hH, hI⟩ ↦ ?_, fun hEq ↦ hEq ▸ h12⟩
    have hcard : H.ncard = 2 :=
      (isHyperplane_indep_iff_ncard_eq_two (OrientedMatroid.Chirotope.toMatroid_rank _) hH).mp hI
    have h0ind : M.Indep ({0} : Set (Fin 4)) := by
      rw [OrientedMatroid.Chirotope.toMatroid_indep_iff]
      refine ⟨f12, fun x hx ↦ ?_, hf12⟩
      rw [Set.mem_singleton_iff.mp hx]
      exact ⟨0, rfl⟩
    have h3ind : M.Indep ({3} : Set (Fin 4)) := by
      rw [OrientedMatroid.Chirotope.toMatroid_indep_iff]
      refine ⟨f312, fun x hx ↦ ?_, hf312⟩
      rw [Set.mem_singleton_iff.mp hx]
      exact ⟨0, rfl⟩
    have h0n : (0 : Fin 4) ∉ H := fun h0 ↦ by
      have h3cl : (3 : Fin 4) ∈ M.closure ({0} : Set (Fin 4)) := by
        have hnot : ¬ (3 : Fin 4) ∈ M.closure ({0} : Set (Fin 4)) → False := fun hnc ↦ by
          have hins : M.Indep (insert (3 : Fin 4) {0}) :=
            (h0ind.insert_indep_iff_of_notMem (by decide)).mpr ⟨Set.mem_univ _, hnc⟩
          rw [Set.pair_comm] at hins
          exact parallelPairRankThreeChirotope_not_indep_03 hins
        exact by_contra hnot
      have h3H : (3 : Fin 4) ∈ H :=
        hH.isFlat.closure ▸ M.closure_mono (Set.singleton_subset_iff.mpr h0) h3cl
      have hsub : ({0, 3} : Set (Fin 4)) ⊆ H := by
        rintro x (rfl | rfl) <;> assumption
      exact parallelPairRankThreeChirotope_not_indep_03 (hI.subset hsub)
    have h3n : (3 : Fin 4) ∉ H := fun h3 ↦ by
      have h0cl : (0 : Fin 4) ∈ M.closure ({3} : Set (Fin 4)) := by
        have hnot : ¬ (0 : Fin 4) ∈ M.closure ({3} : Set (Fin 4)) → False := fun hnc ↦ by
          have hins : M.Indep (insert (0 : Fin 4) {3}) :=
            (h3ind.insert_indep_iff_of_notMem (by decide)).mpr ⟨Set.mem_univ _, hnc⟩
          exact parallelPairRankThreeChirotope_not_indep_03 hins
        exact by_contra hnot
      have h0H : (0 : Fin 4) ∈ H :=
        hH.isFlat.closure ▸ M.closure_mono (Set.singleton_subset_iff.mpr h3) h0cl
      exact h0n h0H
    have hsub : H ⊆ ({1, 2} : Set (Fin 4)) := fun x hx ↦ by
      fin_cases x
      · exact absurd hx h0n
      · exact Set.mem_insert 1 _
      · exact Set.mem_insert_of_mem 1 (Set.mem_singleton 2)
      · exact absurd hx h3n
    exact Set.eq_of_subset_of_ncard_le hsub (by rw [hcard, Set.ncard_pair (by decide)])
      (Set.toFinite _)
  rw [heq, Set.ncard_singleton]

private lemma three_le_pointCount_two_of_ncard_eq_four
    {X : Type*} {𝒜 : Set (Set X)} (hfin : 𝒜.Finite) (harr : IsLineArrangement 𝒜)
    (hnotp : ¬ IsPencil 𝒜) (h4 : 𝒜.ncard = 4) :
    3 ≤ pointCountOfMultiplicity 𝒜 2 := by
  have hsum := choose_two_ncard_eq_sum_choose_two_mul_pointCount hfin harr
  rw [h4] at hsum
  have hle3 : ∀ p ∈ vertices 𝒜, multiplicity 𝒜 p ≤ 3 := fun p _ ↦ by
    have h := multiplicity_add_one_le_ncard_of_not_isPencil hfin hnotp p
    omega
  have hzero : ∀ k, 4 ≤ k → pointCountOfMultiplicity 𝒜 k = 0 := fun k hk ↦ by
    have hemp : verticesOfMultiplicity 𝒜 k = ∅ := by
      ext p
      simp only [mem_verticesOfMultiplicity_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hp _
      have := hle3 p hp
      omega
    rw [pointCountOfMultiplicity_def, hemp, Set.ncard_empty]
  have hIcc : Finset.Icc 2 4 = ({2, 3, 4} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] at hsum
  have hc4 : (4 : ℕ).choose 2 = 6 := by decide
  have hc2 : (2 : ℕ).choose 2 = 1 := by decide
  have hc3 : (3 : ℕ).choose 2 = 3 := by decide
  rw [hc4, hc2, hc3, hzero 4 le_rfl, mul_zero, add_zero] at hsum
  by_contra! hlt
  have ht2_zero : pointCountOfMultiplicity 𝒜 2 = 0 := by omega
  have ht3_two : pointCountOfMultiplicity 𝒜 3 = 2 := by omega
  obtain ⟨p, hp, q, hq, hpq⟩ := (Set.one_lt_ncard ((finite_vertices hfin harr).subset
    (verticesOfMultiplicity_subset_vertices 𝒜 3))).mp (by
    rw [← pointCountOfMultiplicity_def, ht3_two]; decide)
  rw [mem_verticesOfMultiplicity_iff] at hp hq
  have hp_card : {L ∈ 𝒜 | p ∈ L}.ncard = 3 := by rw [← multiplicity_def]; exact hp.2
  have hq_card : {L ∈ 𝒜 | q ∈ L}.ncard = 3 := by rw [← multiplicity_def]; exact hq.2
  have hfinp : {L ∈ 𝒜 | p ∈ L}.Finite := hfin.subset (Set.sep_subset _ _)
  have hfinq : {L ∈ 𝒜 | q ∈ L}.Finite := hfin.subset (Set.sep_subset _ _)
  have hinter_ge : 2 ≤ ({L ∈ 𝒜 | p ∈ L} ∩ {L ∈ 𝒜 | q ∈ L}).ncard := by
    have hu := Set.ncard_union_add_ncard_inter {L ∈ 𝒜 | p ∈ L} {L ∈ 𝒜 | q ∈ L} hfinp hfinq
    have hule : ({L ∈ 𝒜 | p ∈ L} ∪ {L ∈ 𝒜 | q ∈ L}).ncard ≤ 4 := by
      rw [← h4]
      exact Set.ncard_le_ncard (Set.union_subset (Set.sep_subset _ _) (Set.sep_subset _ _)) hfin
    omega
  obtain ⟨L₁, hL₁, L₂, hL₂, hne⟩ :=
    (Set.one_lt_ncard (hfinp.inter_of_left {L ∈ 𝒜 | q ∈ L})).mp (by omega)
  obtain ⟨_, -, huniq⟩ :=
    isLineArrangement_iff.mp harr L₁ hL₁.1.1 L₂ hL₂.1.1 hne
  exact hpq ((huniq p ⟨hL₁.1.2, hL₂.1.2⟩).trans (huniq q ⟨hL₁.2.2, hL₂.2.2⟩).symm)

/-- **Sharpness witness for dropping `χ.toMatroid.Simple` (proved under standard Lean axioms):**
No topological space `X` supports a finite non-pencil crossing pseudoline arrangement `𝒜`
representing `parallelPairRankThreeChirotope` via element and hyperplane incidence bijections.
-/
theorem not_exists_crossingArrangement_rep_parallelPairRankThree
    {X : Type*} [TopologicalSpace X] :
    ¬ ∃ (𝒜 : Set (Set X)),
      𝒜.Finite ∧
        TopologicalSpace.IsCrossingPseudolineArrangement 𝒜 ∧
        ¬ IsPencil 𝒜 ∧
        ∃ (eL : Fin 4 ≃ ↥𝒜)
          (eV : ↥{H : Set (Fin 4) | parallelPairRankThreeChirotope.toMatroid.IsHyperplane H} ≃
            ↥(vertices 𝒜)),
          ∀ (x : Fin 4)
            (H : ↥{H : Set (Fin 4) | parallelPairRankThreeChirotope.toMatroid.IsHyperplane H}),
            x ∈ H.val ↔ (eV H).val ∈ (eL x).val := by
  rintro ⟨𝒜, hfin, hcross, hnotp, eL, eV, hinc⟩
  let eL' : ↥parallelPairRankThreeChirotope.toMatroid.E ≃ ↥𝒜 :=
    (Equiv.Set.univ (Fin 4)).trans eL
  have hinc' :
      ∀ (x : parallelPairRankThreeChirotope.toMatroid.E)
        (H : ↥{H : Set (Fin 4) | parallelPairRankThreeChirotope.toMatroid.IsHyperplane H}),
        x.val ∈ H.val ↔ (eV H).val ∈ (eL' x).val := fun x H ↦ hinc x.val H
  have hpc := ncard_indepHyperplane_eq_pointCount_of_rep
    (OrientedMatroid.Chirotope.toMatroid_rank parallelPairRankThreeChirotope) eL' eV hinc'
  rw [parallelPairRankThree_indep_hyps_ncard] at hpc
  have h4 : 𝒜.ncard = 4 := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr eL, Nat.card_eq_fintype_card, Fintype.card_fin]
  have h3 := three_le_pointCount_two_of_ncard_eq_four hfin hcross.isLineArrangement hnotp h4
  omega

end BaseAndSharpnessWitnesses

end LineArrangement

end
