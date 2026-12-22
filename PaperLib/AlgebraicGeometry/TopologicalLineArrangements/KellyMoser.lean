module

public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.Crossing
public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.Incidence
public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.ProjectiveExamples
public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.Pseudoline

/-!
# Combinatorial Isomorphism and the Kelly–Moser 7-Line Configuration

This module defines combinatorial isomorphism of line arrangements (`LineArrangement.IsCombIso`),
establishes its equivalence-relation properties and preservation of line counts, vertex counts,
point multiplicities, multiplicity strata counts, and concurrent pencils, and constructs the
dual $7$-line Kelly–Moser configuration in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ with its
$9$ intersection vertices ($t_2 = 3$, $t_3 = 6$).

## Main declarations

- `LineArrangement.IsCombIso`, `LineArrangement.isCombIso_def`, `LineArrangement.isCombIso_iff`,
  `LineArrangement.IsCombIso.refl`, `LineArrangement.IsCombIso.symm`,
  `LineArrangement.IsCombIso.trans`, `LineArrangement.IsCombIso.ncard_eq`,
  `LineArrangement.IsCombIso.ncard_vertices_eq`,
  `LineArrangement.IsCombIso.pointCountOfMultiplicity_eq`,
  `LineArrangement.IsCombIso.isPencil_iff`: combinatorial isomorphism of arrangements and invariance
  of incidence invariants.
- `LineArrangement.kellyMoserPoints`, `LineArrangement.kellyMoserArrangement`,
  `LineArrangement.kellyMoserPoints_injective`, `LineArrangement.finite_kellyMoserArrangement`,
  `LineArrangement.ncard_kellyMoserArrangement`,
  `LineArrangement.isCrossingPseudolineArrangement_kellyMoserArrangement`,
  `LineArrangement.not_isPencil_kellyMoserArrangement`: construction and core topological and
  incidence properties of the dual Kelly–Moser $7$-line configuration.
- `LineArrangement.vertices_kellyMoserArrangement`,
  `LineArrangement.ncard_vertices_kellyMoserArrangement`,
  `LineArrangement.pointCountOfMultiplicity_kellyMoserArrangement_two`,
  `LineArrangement.pointCountOfMultiplicity_kellyMoserArrangement_three`: complete vertex
  enumeration and multiplicity spectrum ($t_2 = 3$, $t_3 = 6$) of the Kelly–Moser arrangement.

## References

* Lamar Chidiac, Winfried Hochstättler, *Independent Hyperplanes in Oriented Paving Matroids*,
  arXiv:2101.12290 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped LinearAlgebra.Projectivization

namespace LineArrangement

section CombinatorialIsomorphism

/-- Two line arrangements `𝒜 : Set (Set X)` and `ℬ : Set (Set Y)` are *combinatorially
isomorphic* (`IsCombIso 𝒜 ℬ`) if there exist bijections `eL : ↥𝒜 ≃ ↥ℬ` and
`eV : ↥(vertices 𝒜) ≃ ↥(vertices ℬ)` preserving point-line incidence on vertices. -/
def IsCombIso {X Y : Type*} (𝒜 : Set (Set X)) (ℬ : Set (Set Y)) : Prop :=
  ∃ (eL : ↥𝒜 ≃ ↥ℬ) (eV : ↥(vertices 𝒜) ≃ ↥(vertices ℬ)),
    ∀ (p : ↥(vertices 𝒜)) (L : ↥𝒜), p.val ∈ L.val ↔ (eV p).val ∈ (eL L).val

/-- Definitional unfolding of `LineArrangement.IsCombIso`. -/
lemma isCombIso_def {X Y : Type*} (𝒜 : Set (Set X)) (ℬ : Set (Set Y)) :
    IsCombIso 𝒜 ℬ =
      (∃ (eL : ↥𝒜 ≃ ↥ℬ) (eV : ↥(vertices 𝒜) ≃ ↥(vertices ℬ)),
        ∀ (p : ↥(vertices 𝒜)) (L : ↥𝒜), p.val ∈ L.val ↔ (eV p).val ∈ (eL L).val) := by
  rfl

/-- Logical characterization of `LineArrangement.IsCombIso`. -/
@[grind =]
lemma isCombIso_iff {X Y : Type*} {𝒜 : Set (Set X)} {ℬ : Set (Set Y)} :
    IsCombIso 𝒜 ℬ ↔
      ∃ (eL : ↥𝒜 ≃ ↥ℬ) (eV : ↥(vertices 𝒜) ≃ ↥(vertices ℬ)),
        ∀ (p : ↥(vertices 𝒜)) (L : ↥𝒜), p.val ∈ L.val ↔ (eV p).val ∈ (eL L).val :=
  Iff.rfl

/-- Combinatorial isomorphism is reflexive. -/
theorem IsCombIso.refl {X : Type*} (𝒜 : Set (Set X)) : IsCombIso 𝒜 𝒜 :=
  ⟨Equiv.refl _, Equiv.refl _, fun _ _ ↦ Iff.rfl⟩

/-- Combinatorial isomorphism is symmetric. -/
theorem IsCombIso.symm {X Y : Type*} {𝒜 : Set (Set X)} {ℬ : Set (Set Y)}
    (h : IsCombIso 𝒜 ℬ) : IsCombIso ℬ 𝒜 := by
  obtain ⟨eL, eV, hinc⟩ := h
  refine ⟨eL.symm, eV.symm, fun q M ↦ ?_⟩
  have hq := hinc (eV.symm q) (eL.symm M)
  rw [eV.apply_symm_apply, eL.apply_symm_apply] at hq
  exact hq.symm

/-- Combinatorial isomorphism is transitive. -/
theorem IsCombIso.trans {X Y Z : Type*} {𝒜 : Set (Set X)} {ℬ : Set (Set Y)}
    {𝒞 : Set (Set Z)} (h₁ : IsCombIso 𝒜 ℬ) (h₂ : IsCombIso ℬ 𝒞) : IsCombIso 𝒜 𝒞 := by
  obtain ⟨eL₁, eV₁, hinc₁⟩ := h₁
  obtain ⟨eL₂, eV₂, hinc₂⟩ := h₂
  exact ⟨eL₁.trans eL₂, eV₁.trans eV₂, fun p L ↦ (hinc₁ p L).trans (hinc₂ (eV₁ p) (eL₁ L))⟩

/-- Combinatorially isomorphic arrangements have the same line cardinality. -/
theorem IsCombIso.ncard_eq {X Y : Type*} {𝒜 : Set (Set X)} {ℬ : Set (Set Y)}
    (h : IsCombIso 𝒜 ℬ) : 𝒜.ncard = ℬ.ncard := by
  obtain ⟨eL, -, -⟩ := h
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr eL

/-- Combinatorially isomorphic arrangements have the same vertex cardinality. -/
theorem IsCombIso.ncard_vertices_eq {X Y : Type*} {𝒜 : Set (Set X)} {ℬ : Set (Set Y)}
    (h : IsCombIso 𝒜 ℬ) : (vertices 𝒜).ncard = (vertices ℬ).ncard := by
  obtain ⟨-, eV, -⟩ := h
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr eV

private lemma multiplicity_eq_of_combIso {X Y : Type*} {𝒜 : Set (Set X)} {ℬ : Set (Set Y)}
    (eL : ↥𝒜 ≃ ↥ℬ) (eV : ↥(vertices 𝒜) ≃ ↥(vertices ℬ))
    (hinc : ∀ (p : ↥(vertices 𝒜)) (L : ↥𝒜), p.val ∈ L.val ↔ (eV p).val ∈ (eL L).val)
    (p : ↥(vertices 𝒜)) :
    multiplicity 𝒜 p.val = multiplicity ℬ (eV p).val := by
  rw [multiplicity_def, multiplicity_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  let eqv : ↥{L ∈ 𝒜 | p.val ∈ L} ≃ ↥{M ∈ ℬ | (eV p).val ∈ M} :=
    { toFun := fun L ↦ ⟨(eL ⟨L.val, L.property.1⟩).val, (eL ⟨L.val, L.property.1⟩).property,
        (hinc p ⟨L.val, L.property.1⟩).mp L.property.2⟩
      invFun := fun M ↦ ⟨(eL.symm ⟨M.val, M.property.1⟩).val,
          (eL.symm ⟨M.val, M.property.1⟩).property, by
        have h := (hinc p (eL.symm ⟨M.val, M.property.1⟩)).mpr
        rw [eL.apply_symm_apply] at h
        exact h M.property.2⟩
      left_inv := fun L ↦ Subtype.ext (by dsimp; rw [Subtype.coe_eta, eL.symm_apply_apply])
      right_inv := fun M ↦ Subtype.ext (by dsimp; rw [Subtype.coe_eta, eL.apply_symm_apply]) }
  exact Nat.card_congr eqv

/-- Combinatorially isomorphic arrangements have the same vertex count of every multiplicity `k`. -/
theorem IsCombIso.pointCountOfMultiplicity_eq {X Y : Type*} {𝒜 : Set (Set X)} {ℬ : Set (Set Y)}
    (h : IsCombIso 𝒜 ℬ) (k : ℕ) :
    pointCountOfMultiplicity 𝒜 k = pointCountOfMultiplicity ℬ k := by
  obtain ⟨eL, eV, hinc⟩ := h
  rw [pointCountOfMultiplicity_def, pointCountOfMultiplicity_def, ← Nat.card_coe_set_eq,
    ← Nat.card_coe_set_eq]
  let eqv : ↥(verticesOfMultiplicity 𝒜 k) ≃ ↥(verticesOfMultiplicity ℬ k) :=
    { toFun := fun p ↦
        let hp := mem_verticesOfMultiplicity_iff.mp p.property
        ⟨(eV ⟨p.val, hp.1⟩).val, mem_verticesOfMultiplicity_iff.mpr ⟨(eV ⟨p.val, hp.1⟩).property, by
          rw [← multiplicity_eq_of_combIso eL eV hinc ⟨p.val, hp.1⟩]
          exact hp.2⟩⟩
      invFun := fun q ↦
        let hq := mem_verticesOfMultiplicity_iff.mp q.property
        ⟨(eV.symm ⟨q.val, hq.1⟩).val, mem_verticesOfMultiplicity_iff.mpr ⟨(eV.symm ⟨q.val,
            hq.1⟩).property, by
          have hmul := multiplicity_eq_of_combIso eL eV hinc (eV.symm ⟨q.val, hq.1⟩)
          rw [eV.apply_symm_apply] at hmul
          exact hmul.trans hq.2⟩⟩
      left_inv := fun p ↦ Subtype.ext (by
        dsimp
        rw [Subtype.coe_eta, eV.symm_apply_apply])
      right_inv := fun q ↦ Subtype.ext (by
        dsimp
        rw [Subtype.coe_eta, eV.apply_symm_apply]) }
  exact Nat.card_congr eqv

/-- Among incidence line arrangements with at least `2` lines, combinatorial isomorphism preserves
and reflects being a concurrent pencil. -/
theorem IsCombIso.isPencil_iff {X Y : Type*} {𝒜 : Set (Set X)} {ℬ : Set (Set Y)}
    (h : IsCombIso 𝒜 ℬ) (harrA : IsLineArrangement 𝒜) (harrB : IsLineArrangement ℬ)
    (h2 : 2 ≤ 𝒜.ncard) :
    IsPencil 𝒜 ↔ IsPencil ℬ := by
  have h2B : 2 ≤ ℬ.ncard := h.ncard_eq ▸ h2
  have hfinA : 𝒜.Finite := Set.finite_of_ncard_ne_zero (by omega)
  have hfinB : ℬ.Finite := Set.finite_of_ncard_ne_zero (by omega)
  rw [isPencil_iff_ncard_vertices_eq_one hfinA harrA h2,
    isPencil_iff_ncard_vertices_eq_one hfinB harrB h2B, h.ncard_vertices_eq]

end CombinatorialIsomorphism

section KellyMoserConfiguration

private def dot3 (u v : Fin 3 → ℤ) : ℤ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

private def cross3 (u v : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

private def intVecToReal (u : Fin 3 → ℤ) : Fin 3 → ℝ :=
  fun k ↦ (u k : ℝ)

private lemma intVecToReal_ne_zero {u : Fin 3 → ℤ} (hu : ∃ k : Fin 3, u k ≠ 0) :
    intVecToReal u ≠ 0 := by
  obtain ⟨k, hk⟩ := hu
  intro h
  have hk0 := congrFun h k
  simp only [intVecToReal, Pi.zero_apply, Int.cast_eq_zero] at hk0
  exact hk hk0

private lemma orthogonal_intVecToReal_iff {u v : Fin 3 → ℤ}
    (hu : intVecToReal u ≠ 0) (hv : intVecToReal v ≠ 0) :
    (Projectivization.mk ℝ (intVecToReal u) hu).orthogonal
      (Projectivization.mk ℝ (intVecToReal v) hv) ↔ dot3 u v = 0 := by
  rw [Projectivization.orthogonal_mk, dotProduct, Fin.sum_univ_three]
  have hsum : intVecToReal u 0 * intVecToReal v 0 + intVecToReal u 1 * intVecToReal v 1 +
      intVecToReal u 2 * intVecToReal v 2 = ((dot3 u v : ℤ) : ℝ) := by
    simp [intVecToReal, dot3]
  rw [hsum, Int.cast_eq_zero]

private lemma mk_intVecToReal_ne_of_cross3 {u v : Fin 3 → ℤ}
    (hu : intVecToReal u ≠ 0) (hv : intVecToReal v ≠ 0)
    (hcross : ∃ k : Fin 3, cross3 u v k ≠ 0) :
    Projectivization.mk ℝ (intVecToReal u) hu ≠ Projectivization.mk ℝ (intVecToReal v) hv := by
  obtain ⟨k, hk⟩ := hcross
  intro hmk
  have hc0 := (Projectivization.mk_eq_mk_iff_crossProduct_eq_zero hu hv).mp hmk
  have hck := congrFun hc0 k
  have hcast : crossProduct (intVecToReal u) (intVecToReal v) k = ((cross3 u v k : ℤ) : ℝ) := by
    fin_cases k <;> simp [crossProduct, cross3, intVecToReal]
  rw [Pi.zero_apply, hcast, Int.cast_eq_zero] at hck
  exact hk hck

private def kmVec : Fin 7 → Fin 3 → ℤ :=
  ![ ![0, 0, 1], ![6, 0, 1], ![0, 6, 1], ![3, 3, 1], ![0, 3, 1], ![3, 0, 1], ![2, 2, 1] ]

private lemma kmVec_ne_zero : ∀ i : Fin 7, ∃ k : Fin 3, kmVec i k ≠ 0 := by decide

private lemma kmVec_cross_ne_zero :
    ∀ i j : Fin 7, i ≠ j → ∃ k : Fin 3, cross3 (kmVec i) (kmVec j) k ≠ 0 := by
  decide

private def kmVertVec : Fin 9 → Fin 3 → ℤ :=
  ![ ![0, 1, 0], ![1, 0, 0], ![1, -1, 0],
     ![1, 1, -6], ![1, 2, -6], ![2, 1, -6],
     ![0, 1, -3], ![1, 0, -3], ![1, 1, -3] ]

private lemma kmVertVec_ne_zero : ∀ j : Fin 9, ∃ k : Fin 3, kmVertVec j k ≠ 0 := by decide

private lemma kmVertVec_cross_ne_zero :
    ∀ j₁ j₂ : Fin 9, j₁ ≠ j₂ → ∃ k : Fin 3, cross3 (kmVertVec j₁) (kmVertVec j₂) k ≠ 0 := by
  decide

private lemma km_pair_inter :
    ∀ i₁ i₂ : Fin 7, i₁ ≠ i₂ →
      ∃ j : Fin 9, dot3 (kmVertVec j) (kmVec i₁) = 0 ∧ dot3 (kmVertVec j) (kmVec i₂) = 0 := by
  decide

private lemma km_vert_two_lines :
    ∀ j : Fin 9,
      ∃ i₁ i₂ : Fin 7, i₁ ≠ i₂ ∧
        dot3 (kmVertVec j) (kmVec i₁) = 0 ∧ dot3 (kmVertVec j) (kmVec i₂) = 0 := by
  decide

private lemma km_vert_line_count :
    ∀ j : Fin 9,
      (Finset.univ.filter fun i : Fin 7 ↦ dot3 (kmVertVec j) (kmVec i) = 0).card =
        if j.val < 6 then 3 else 2 := by
  decide

/-- The seven dual projective points in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ defining the
Kelly–Moser configuration: `(0,0,1), (6,0,1), (0,6,1), (3,3,1), (0,3,1), (3,0,1), (2,2,1)`. -/
noncomputable def kellyMoserPoints : Fin 7 → ℙ ℝ (Fin 3 → ℝ) :=
  ![ Projectivization.mk ℝ (![0, 0, 1] : Fin 3 → ℝ) (by simp),
     Projectivization.mk ℝ (![6, 0, 1] : Fin 3 → ℝ) (by simp),
     Projectivization.mk ℝ (![0, 6, 1] : Fin 3 → ℝ) (by simp),
     Projectivization.mk ℝ (![3, 3, 1] : Fin 3 → ℝ) (by simp),
     Projectivization.mk ℝ (![0, 3, 1] : Fin 3 → ℝ) (by simp),
     Projectivization.mk ℝ (![3, 0, 1] : Fin 3 → ℝ) (by simp),
     Projectivization.mk ℝ (![2, 2, 1] : Fin 3 → ℝ) (by simp) ]

/-- Definitional unfolding of `LineArrangement.kellyMoserPoints`. -/
lemma kellyMoserPoints_def :
    kellyMoserPoints =
      ![ Projectivization.mk ℝ (![0, 0, 1] : Fin 3 → ℝ) (by simp),
         Projectivization.mk ℝ (![6, 0, 1] : Fin 3 → ℝ) (by simp),
         Projectivization.mk ℝ (![0, 6, 1] : Fin 3 → ℝ) (by simp),
         Projectivization.mk ℝ (![3, 3, 1] : Fin 3 → ℝ) (by simp),
         Projectivization.mk ℝ (![0, 3, 1] : Fin 3 → ℝ) (by simp),
         Projectivization.mk ℝ (![3, 0, 1] : Fin 3 → ℝ) (by simp),
         Projectivization.mk ℝ (![2, 2, 1] : Fin 3 → ℝ) (by simp) ] := by
  rfl

private lemma mk_eq_mk_of_vec_eq {u v : Fin 3 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : ∀ k : Fin 3, u k = v k) :
    Projectivization.mk ℝ u hu = Projectivization.mk ℝ v hv := by
  have huv : u = v := funext h
  subst huv
  rfl

private lemma kellyMoserPoints_eq_int (i : Fin 7) :
    kellyMoserPoints i =
      Projectivization.mk ℝ (intVecToReal (kmVec i)) (intVecToReal_ne_zero (kmVec_ne_zero i)) := by
  fin_cases i <;>
    exact mk_eq_mk_of_vec_eq _ _ (fun k ↦ by fin_cases k <;> norm_num [intVecToReal, kmVec])

/-- The seven dual points `kellyMoserPoints` are pairwise distinct. -/
theorem kellyMoserPoints_injective : Function.Injective kellyMoserPoints := fun i j h ↦ by
  by_contra hne
  rw [kellyMoserPoints_eq_int i, kellyMoserPoints_eq_int j] at h
  exact mk_intVecToReal_ne_of_cross3 _ _ (kmVec_cross_ne_zero i j hne) h

/-- Equality of Kelly–Moser dual points reduces to equality of indices in `Fin 7`. -/
@[simp, grind =]
lemma kellyMoserPoints_eq_iff {i j : Fin 7} :
    kellyMoserPoints i = kellyMoserPoints j ↔ i = j :=
  kellyMoserPoints_injective.eq_iff

/-- The dual Kelly–Moser $7$-line arrangement in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$,
consisting of the orthogonal projective lines `Projectivization.orthogonalLine (kellyMoserPoints i)`
for `i : Fin 7`. -/
noncomputable def kellyMoserArrangement : Set (Set (ℙ ℝ (Fin 3 → ℝ))) :=
  Projectivization.orthogonalLine '' Set.range kellyMoserPoints

/-- Definitional unfolding of `LineArrangement.kellyMoserArrangement`. -/
lemma kellyMoserArrangement_def :
    kellyMoserArrangement = Projectivization.orthogonalLine '' Set.range kellyMoserPoints := by
  rfl

/-- Membership characterization for `LineArrangement.kellyMoserArrangement`. -/
@[grind =]
lemma mem_kellyMoserArrangement_iff {L : Set (ℙ ℝ (Fin 3 → ℝ))} :
    L ∈ kellyMoserArrangement ↔
      ∃ i : Fin 7, Projectivization.orthogonalLine (kellyMoserPoints i) = L := by
  rw [kellyMoserArrangement_def]
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]

/-- The dual Kelly–Moser arrangement is finite. -/
theorem finite_kellyMoserArrangement : kellyMoserArrangement.Finite := by
  rw [kellyMoserArrangement_def]
  exact (Set.finite_range kellyMoserPoints).image Projectivization.orthogonalLine

/-- The dual Kelly–Moser arrangement consists of `7` projective lines. -/
@[simp, grind =]
theorem ncard_kellyMoserArrangement : kellyMoserArrangement.ncard = 7 := by
  rw [kellyMoserArrangement_def,
    Set.ncard_image_of_injective _ Projectivization.orthogonalLine_injective,
    Set.ncard_range_of_injective kellyMoserPoints_injective, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- The dual Kelly–Moser arrangement in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ is a crossing
pseudoline arrangement. -/
theorem isCrossingPseudolineArrangement_kellyMoserArrangement :
    TopologicalSpace.IsCrossingPseudolineArrangement kellyMoserArrangement := by
  rw [kellyMoserArrangement_def]
  exact Projectivization.isCrossingPseudolineArrangement_image_orthogonalLine
    (Set.range kellyMoserPoints)

private noncomputable def kellyMoserVertex (j : Fin 9) : ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ (intVecToReal (kmVertVec j)) (intVecToReal_ne_zero (kmVertVec_ne_zero j))

private lemma kellyMoserVertex_injective : Function.Injective kellyMoserVertex := fun j₁ j₂ h ↦ by
  by_contra hne
  exact mk_intVecToReal_ne_of_cross3 _ _ (kmVertVec_cross_ne_zero j₁ j₂ hne) h

private lemma kellyMoserVertex_mem_orthogonalLine_iff {j : Fin 9} {i : Fin 7} :
    kellyMoserVertex j ∈ Projectivization.orthogonalLine (kellyMoserPoints i) ↔
      dot3 (kmVertVec j) (kmVec i) = 0 := by
  rw [Projectivization.mem_orthogonalLine_iff, kellyMoserPoints_eq_int i]
  exact orthogonal_intVecToReal_iff _ _

private lemma vertices_kellyMoserArrangement_eq_range :
    vertices kellyMoserArrangement = Set.range kellyMoserVertex := by
  ext p
  rw [mem_vertices_iff, Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨L₁, hL₁, L₂, hL₂, hne, hp₁, hp₂⟩
    obtain ⟨i₁, rfl⟩ := mem_kellyMoserArrangement_iff.mp hL₁
    obtain ⟨i₂, rfl⟩ := mem_kellyMoserArrangement_iff.mp hL₂
    have hi : i₁ ≠ i₂ := fun h ↦ hne (by rw [h])
    obtain ⟨j, hj₁, hj₂⟩ := km_pair_inter i₁ i₂ hi
    obtain ⟨_, -, huniq⟩ :=
      Projectivization.existsUnique_mem_orthogonalLine_inter (kellyMoserPoints_injective.ne hi)
    have hpj : p = kellyMoserVertex j :=
      (huniq p ⟨hp₁, hp₂⟩).trans (huniq (kellyMoserVertex j)
        ⟨kellyMoserVertex_mem_orthogonalLine_iff.mpr hj₁,
          kellyMoserVertex_mem_orthogonalLine_iff.mpr hj₂⟩).symm
    exact ⟨j, hpj.symm⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨i₁, i₂, hi, hj₁, hj₂⟩ := km_vert_two_lines j
    exact ⟨Projectivization.orthogonalLine (kellyMoserPoints i₁),
      mem_kellyMoserArrangement_iff.mpr ⟨i₁, rfl⟩,
      Projectivization.orthogonalLine (kellyMoserPoints i₂),
      mem_kellyMoserArrangement_iff.mpr ⟨i₂, rfl⟩,
      Projectivization.orthogonalLine_injective.ne (kellyMoserPoints_injective.ne hi),
      kellyMoserVertex_mem_orthogonalLine_iff.mpr hj₁,
      kellyMoserVertex_mem_orthogonalLine_iff.mpr hj₂⟩

private lemma kellyMoserVertex_eq_mk (j : Fin 9) {v : Fin 3 → ℝ} (hv : v ≠ 0)
    (hvec : ∀ k : Fin 3, v k = (kmVertVec j k : ℝ)) :
    kellyMoserVertex j = Projectivization.mk ℝ v hv :=
  mk_eq_mk_of_vec_eq _ hv fun k ↦ (hvec k).symm

/-- Explicit enumeration of the `9` intersection vertices of
`LineArrangement.kellyMoserArrangement`:
`(0,1,0), (1,0,0), (1,-1,0), (1,1,-6), (1,2,-6), (2,1,-6), (0,1,-3), (1,0,-3), (1,1,-3)`. -/
theorem vertices_kellyMoserArrangement :
    vertices kellyMoserArrangement =
      { Projectivization.mk ℝ (![0, 1, 0] : Fin 3 → ℝ) (by simp),
        Projectivization.mk ℝ (![1, 0, 0] : Fin 3 → ℝ) (by simp),
        Projectivization.mk ℝ (![1, -1, 0] : Fin 3 → ℝ) (by simp),
        Projectivization.mk ℝ (![1, 1, -6] : Fin 3 → ℝ) (by simp),
        Projectivization.mk ℝ (![1, 2, -6] : Fin 3 → ℝ) (by simp),
        Projectivization.mk ℝ (![2, 1, -6] : Fin 3 → ℝ) (by simp),
        Projectivization.mk ℝ (![0, 1, -3] : Fin 3 → ℝ) (by simp),
        Projectivization.mk ℝ (![1, 0, -3] : Fin 3 → ℝ) (by simp),
        Projectivization.mk ℝ (![1, 1, -3] : Fin 3 → ℝ) (by simp) } := by
  rw [vertices_kellyMoserArrangement_eq_range]
  have h0 : kellyMoserVertex 0 = Projectivization.mk ℝ (![0, 1, 0] : Fin 3 → ℝ) (by simp) :=
    kellyMoserVertex_eq_mk 0 _ (fun k ↦ by fin_cases k <;> norm_num [kmVertVec])
  have h1 : kellyMoserVertex 1 = Projectivization.mk ℝ (![1, 0, 0] : Fin 3 → ℝ) (by simp) :=
    kellyMoserVertex_eq_mk 1 _ (fun k ↦ by fin_cases k <;> norm_num [kmVertVec])
  have h2 : kellyMoserVertex 2 = Projectivization.mk ℝ (![1, -1, 0] : Fin 3 → ℝ) (by simp) :=
    kellyMoserVertex_eq_mk 2 _ (fun k ↦ by fin_cases k <;> norm_num [kmVertVec])
  have h3 : kellyMoserVertex 3 = Projectivization.mk ℝ (![1, 1, -6] : Fin 3 → ℝ) (by simp) :=
    kellyMoserVertex_eq_mk 3 _ (fun k ↦ by fin_cases k <;> norm_num [kmVertVec])
  have h4 : kellyMoserVertex 4 = Projectivization.mk ℝ (![1, 2, -6] : Fin 3 → ℝ) (by simp) :=
    kellyMoserVertex_eq_mk 4 _ (fun k ↦ by fin_cases k <;> norm_num [kmVertVec])
  have h5 : kellyMoserVertex 5 = Projectivization.mk ℝ (![2, 1, -6] : Fin 3 → ℝ) (by simp) :=
    kellyMoserVertex_eq_mk 5 _ (fun k ↦ by fin_cases k <;> norm_num [kmVertVec])
  have h6 : kellyMoserVertex 6 = Projectivization.mk ℝ (![0, 1, -3] : Fin 3 → ℝ) (by simp) :=
    kellyMoserVertex_eq_mk 6 _ (fun k ↦ by fin_cases k <;> norm_num [kmVertVec])
  have h7 : kellyMoserVertex 7 = Projectivization.mk ℝ (![1, 0, -3] : Fin 3 → ℝ) (by simp) :=
    kellyMoserVertex_eq_mk 7 _ (fun k ↦ by fin_cases k <;> norm_num [kmVertVec])
  have h8 : kellyMoserVertex 8 = Projectivization.mk ℝ (![1, 1, -3] : Fin 3 → ℝ) (by simp) :=
    kellyMoserVertex_eq_mk 8 _ (fun k ↦ by fin_cases k <;> norm_num [kmVertVec])
  ext p
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j <;> simp [h0, h1, h2, h3, h4, h5, h6, h7, h8]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact ⟨3, h3⟩
    · exact ⟨4, h4⟩
    · exact ⟨5, h5⟩
    · exact ⟨6, h6⟩
    · exact ⟨7, h7⟩
    · exact ⟨8, h8⟩

/-- The dual Kelly–Moser arrangement has `9` intersection vertices. -/
@[simp, grind =]
theorem ncard_vertices_kellyMoserArrangement :
    (vertices kellyMoserArrangement).ncard = 9 := by
  rw [vertices_kellyMoserArrangement_eq_range,
    Set.ncard_range_of_injective kellyMoserVertex_injective,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The dual Kelly–Moser arrangement is not a pencil. -/
theorem not_isPencil_kellyMoserArrangement : ¬ IsPencil kellyMoserArrangement := by
  rw [isPencil_iff_ncard_vertices_eq_one finite_kellyMoserArrangement
    isCrossingPseudolineArrangement_kellyMoserArrangement.isLineArrangement
    (by rw [ncard_kellyMoserArrangement]; decide)]
  rw [ncard_vertices_kellyMoserArrangement]
  decide

private lemma multiplicity_kellyMoserVertex (j : Fin 9) :
    multiplicity kellyMoserArrangement (kellyMoserVertex j) = if j.val < 6 then 3 else 2 := by
  rw [kellyMoserArrangement_def, multiplicity_image_orthogonalLine]
  have heq : {v ∈ Set.range kellyMoserPoints |
        kellyMoserVertex j ∈ Projectivization.orthogonalLine v} =
      kellyMoserPoints '' {i : Fin 7 | dot3 (kmVertVec j) (kmVec i) = 0} := by
    ext v
    simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨i, rfl⟩, hv⟩
      exact ⟨i, kellyMoserVertex_mem_orthogonalLine_iff.mp hv, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, kellyMoserVertex_mem_orthogonalLine_iff.mpr hi⟩
  rw [heq, Set.ncard_image_of_injective _ kellyMoserPoints_injective,
    Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  have hfin : (Set.toFinite {i : Fin 7 | dot3 (kmVertVec j) (kmVec i) = 0}).toFinset =
      Finset.univ.filter fun i : Fin 7 ↦ dot3 (kmVertVec j) (kmVec i) = 0 := by
    ext i
    simp
  rw [hfin, km_vert_line_count j]

private lemma verticesOfMultiplicity_kellyMoser_eq (k : ℕ) :
    verticesOfMultiplicity kellyMoserArrangement k =
      kellyMoserVertex '' {j : Fin 9 | (if j.val < 6 then 3 else 2) = k} := by
  ext p
  simp only [mem_verticesOfMultiplicity_iff, vertices_kellyMoserArrangement_eq_range,
    Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨j, rfl⟩, hmul⟩
    exact ⟨j, (multiplicity_kellyMoserVertex j).symm.trans hmul, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, rfl⟩, (multiplicity_kellyMoserVertex j).trans hj⟩

/-- The dual Kelly–Moser arrangement has `3` ordinary (multiplicity-`2`) vertices (`t_2 = 3`). -/
@[simp, grind =]
theorem pointCountOfMultiplicity_kellyMoserArrangement_two :
    pointCountOfMultiplicity kellyMoserArrangement 2 = 3 := by
  rw [pointCountOfMultiplicity_def, verticesOfMultiplicity_kellyMoser_eq,
    Set.ncard_image_of_injective _ kellyMoserVertex_injective,
    Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  have hfin : (Set.toFinite {j : Fin 9 | (if j.val < 6 then 3 else 2) = 2}).toFinset =
      Finset.univ.filter fun j : Fin 9 ↦ (if j.val < 6 then 3 else 2) = 2 := by
    ext j
    simp
  rw [hfin]
  decide

/-- The dual Kelly–Moser arrangement has `6` triple (multiplicity-`3`) vertices (`t_3 = 6`). -/
@[simp, grind =]
theorem pointCountOfMultiplicity_kellyMoserArrangement_three :
    pointCountOfMultiplicity kellyMoserArrangement 3 = 6 := by
  rw [pointCountOfMultiplicity_def, verticesOfMultiplicity_kellyMoser_eq,
    Set.ncard_image_of_injective _ kellyMoserVertex_injective,
    Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  have hfin : (Set.toFinite {j : Fin 9 | (if j.val < 6 then 3 else 2) = 3}).toFinset =
      Finset.univ.filter fun j : Fin 9 ↦ (if j.val < 6 then 3 else 2) = 3 := by
    ext j
    simp
  rw [hfin]
  decide

end KellyMoserConfiguration

end LineArrangement

end
