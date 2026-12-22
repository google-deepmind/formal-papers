module

public import PaperLib.Combinatorics.PlanarIncidence.SpannedLines

/-!
# Low-Multiplicity Pairs, Affine Subspace Transport, and Beck's Planar Theorem

Develops the combinatorics of low-multiplicity point pairs
(`AffineSubspace.lowMultiplicityLinePairs`) and affine-equivalence pushforward of affine subspaces
(`AffineSubspace.mapEquiv`), and proves Beck's planar theorem (both the pair-counting dichotomy and
the two-extremes theorem) under standard Lean axioms from
`AffineSubspace.pointLineIncidences_le_szemerediTrotter`.

## Main declarations

- **Low-multiplicity point pairs and pair double counting**:
  `AffineSubspace.lowMultiplicityLinePairs`, `AffineSubspace.lowMultiplicityLinePairs_def`,
  `AffineSubspace.lowMultiplicityLinePairs_empty`,
  `AffineSubspace.lowMultiplicityLinePairs_singleton`,
  `AffineSubspace.lowMultiplicityLinePairs_zero`,
  `AffineSubspace.lowMultiplicityLinePairs_mono_left`,
  `AffineSubspace.lowMultiplicityLinePairs_le_card_mul_pred`,
  `AffineSubspace.lowMultiplicityLinePairs_eq_sum_filter`,
  `AffineSubspace.lowMultiplicityLinePairs_le_card_mul_sq`.
- **Affine-equivalence transport**:
  `AffineSubspace.mapEquiv`, `AffineSubspace.mapEquiv_apply`, `AffineSubspace.mapEquiv_symm`,
  `AffineSubspace.mapEquiv_refl`, `AffineSubspace.mapEquiv_trans`,
  `AffineSubspace.finrank_direction_map_toAffineMap`,
  `AffineSubspace.finrank_direction_mapEquiv`,
  `AffineSubspace.pointLineIncidences_map`, `AffineSubspace.pointLineIncidences_map_singleton`,
  `AffineSubspace.lowMultiplicityLinePairs_map`.
- **Beck's planar theorem (under standard Lean axioms)**:
  `AffineSubspace.exists_const_beck_pair_dichotomy`,
  `AffineSubspace.exists_const_beck_two_extremes`,
  `AffineSubspace.exists_const_beck_two_extremes_euclidean`,
  `AffineSubspace.exists_const_beck_two_extremes_prod`,
  `AffineSubspace.bipartiteBeckConst`, `AffineSubspace.bipartiteBeckConst_def`,
  `AffineSubspace.bipartiteBeckConst_pos`, `AffineSubspace.beckConst`,
  `AffineSubspace.beckConst_def`, `AffineSubspace.beckConst_pos`,
  `AffineSubspace.exists_card_incidentSpannedLines_ge_two_mul_bipartiteBeck`,
  `AffineSubspace.exists_card_incidentSpannedLines_ge_bipartiteBeck`,
  `AffineSubspace.exists_line_or_incidentSpannedLines_ge_beck`.

## References

* Giorgis Petridis, Oliver Roche-Newton, Misha Rudnev, Audie Warren, *An Energy Bound in the
  Affine Group*, arXiv:1911.03401 (2019) (source licensed under CC0 1.0).
-/

public section

namespace AffineSubspace

open scoped Affine RealInnerProductSpace

/-! ### 1. Low-Multiplicity Point Pairs and Pair Double-Counting Identity -/

section PrivateSpannedLines

variable {K V E : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddTorsor V E]

private lemma filter_offDiag_affineSpan_eq {P : Finset E} {ℓ : AffineSubspace K E}
    (hℓ : ℓ ∈ spannedLines K P) [DecidablePred fun x : E ↦ x ∈ ℓ]
    [DecidablePred fun pq : E × E ↦ affineSpan K ({pq.1, pq.2} : Set E) = ℓ] :
    (P.offDiag.filter fun pq ↦ affineSpan K ({pq.1, pq.2} : Set E) = ℓ) =
      (P.filter fun x ↦ x ∈ ℓ).offDiag := by
  ext ⟨p, q⟩
  simp only [Finset.mem_filter, Finset.mem_offDiag]
  exact ⟨fun ⟨⟨hp, hq, hpq⟩, h⟩ ↦ ⟨⟨hp, h ▸ subset_affineSpan K _ (by simp)⟩,
      ⟨hq, h ▸ subset_affineSpan K _ (by simp)⟩, hpq⟩,
    fun ⟨⟨hpP, hpℓ⟩, ⟨hqP, hqℓ⟩, hpq⟩ ↦
      ⟨⟨hpP, hqP, hpq⟩, ((isAffineLine_of_mem_spannedLines hℓ).eq_affineSpan_pair
        hpq hpℓ hqℓ).symm⟩⟩

private lemma card_offDiag_eq_mul_pred {α : Type*} (s : Finset α) :
    s.offDiag.card = s.card * (s.card - 1) := by
  rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]

end PrivateSpannedLines

section LowMultiplicityPairs

variable (K : Type*) {V E : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddTorsor V E]

/-- Number of ordered pairs `(p, q)` of distinct points in `P` whose spanned affine line
`affineSpan K {p, q}` contains strictly fewer than `C` points of `P`. -/
noncomputable def lowMultiplicityLinePairs (C : ℕ) (P : Finset E) : ℕ :=
  (P.offDiag.filter fun pq ↦
    pointLineIncidences P {affineSpan K ({pq.1, pq.2} : Set E)} < C).card

/-- Definitional expansion of `AffineSubspace.lowMultiplicityLinePairs`. -/
theorem lowMultiplicityLinePairs_def (C : ℕ) (P : Finset E) :
    lowMultiplicityLinePairs K C P =
      (P.offDiag.filter fun pq ↦
        pointLineIncidences P {affineSpan K ({pq.1, pq.2} : Set E)} < C).card := by rfl

@[simp, grind =]
theorem lowMultiplicityLinePairs_empty (C : ℕ) :
    lowMultiplicityLinePairs K C (∅ : Finset E) = 0 := by
  simp [lowMultiplicityLinePairs_def]

@[simp, grind =]
theorem lowMultiplicityLinePairs_singleton (C : ℕ) (p : E) :
    lowMultiplicityLinePairs K C ({p} : Finset E) = 0 := by
  simp [lowMultiplicityLinePairs_def]

@[simp, grind =]
theorem lowMultiplicityLinePairs_zero (P : Finset E) :
    lowMultiplicityLinePairs K 0 P = 0 := by
  simp [lowMultiplicityLinePairs_def]

/-- Monotonicity of `lowMultiplicityLinePairs` in the multiplicity threshold `C`. -/
theorem lowMultiplicityLinePairs_mono_left {C₁ C₂ : ℕ} (hC : C₁ ≤ C₂) (P : Finset E) :
    lowMultiplicityLinePairs K C₁ P ≤ lowMultiplicityLinePairs K C₂ P := by
  rw [lowMultiplicityLinePairs_def, lowMultiplicityLinePairs_def]
  exact Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h ↦ lt_of_lt_of_le h hC)

/-- `lowMultiplicityLinePairs K C P` never exceeds `|P| (|P| - 1)`. -/
theorem lowMultiplicityLinePairs_le_card_mul_pred (C : ℕ) (P : Finset E) :
    lowMultiplicityLinePairs K C P ≤ P.card * (P.card - 1) := by
  rw [lowMultiplicityLinePairs_def, ← card_offDiag_eq_mul_pred]
  exact Finset.card_filter_le _ _

private lemma lowMultiplicityLinePairs_eq_sum_spannedLines (C : ℕ) (P : Finset E)
    [DecidablePred fun ℓ : AffineSubspace K E ↦ pointLineIncidences P {ℓ} < C] :
    lowMultiplicityLinePairs K C P =
      ∑ ℓ ∈ (spannedLines K P).filter (fun ℓ ↦ pointLineIncidences P {ℓ} < C),
        pointLineIncidences P {ℓ} * (pointLineIncidences P {ℓ} - 1) := by
  let f : E × E → AffineSubspace K E := fun pq ↦ affineSpan K ({pq.1, pq.2} : Set E)
  let S := P.offDiag.filter fun pq ↦ pointLineIncidences P {f pq} < C
  have hlow : lowMultiplicityLinePairs K C P = S.card := by
    rw [lowMultiplicityLinePairs_def]; congr 1; ext pq; simp [S, f]
  classical
  have himg : S.image f =
      (spannedLines K P).filter (fun ℓ ↦ pointLineIncidences P {ℓ} < C) := by
    ext ℓ
    simp only [S, f, Finset.mem_image, Finset.mem_filter, Finset.mem_offDiag,
      mem_spannedLines_iff]
    constructor
    · rintro ⟨⟨p, q⟩, ⟨⟨hp, hq, hpq⟩, hlt⟩, rfl⟩; exact ⟨⟨p, hp, q, hq, hpq, rfl⟩, hlt⟩
    · rintro ⟨⟨p, hp, q, hq, hpq, rfl⟩, hlt⟩; exact ⟨(p, q), ⟨⟨hp, hq, hpq⟩, hlt⟩, rfl⟩
  rw [hlow, Finset.card_eq_sum_card_image f S, himg]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hℓ_mem : ℓ ∈ spannedLines K P := (Finset.mem_filter.mp hℓ).1
  have hℓ_lt : pointLineIncidences P {ℓ} < C := (Finset.mem_filter.mp hℓ).2
  have hfib : (S.filter fun pq ↦ f pq = ℓ) =
      (P.offDiag.filter fun pq ↦ affineSpan K ({pq.1, pq.2} : Set E) = ℓ) := by
    ext pq; simp only [S, f, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.symm ▸ hℓ_lt⟩, h.2⟩⟩
  rw [hfib, filter_offDiag_affineSpan_eq hℓ_mem, card_offDiag_eq_mul_pred,
    pointLineIncidences_singleton_right]

/-- Fiber-sum expansion of `lowMultiplicityLinePairs K C P` over any finite family `L` of
one-dimensional affine lines containing every line spanned by two distinct points of `P`. -/
theorem lowMultiplicityLinePairs_eq_sum_filter (C : ℕ) (P : Finset E)
    (L : Finset (AffineSubspace K E))
    (hL_dim : ∀ ℓ ∈ L, Module.finrank K ℓ.direction = 1)
    (hL_cov : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → affineSpan K ({p, q} : Set E) ∈ L)
    [DecidablePred fun ℓ : AffineSubspace K E ↦ pointLineIncidences P {ℓ} < C] :
    lowMultiplicityLinePairs K C P =
      ∑ ℓ ∈ L.filter (fun ℓ ↦ pointLineIncidences P {ℓ} < C),
        pointLineIncidences P {ℓ} * (pointLineIncidences P {ℓ} - 1) := by
  classical
  rw [lowMultiplicityLinePairs_eq_sum_spannedLines K C P]
  have hsub : (spannedLines K P).filter (fun ℓ ↦ pointLineIncidences P {ℓ} < C) ⊆
      L.filter (fun ℓ ↦ pointLineIncidences P {ℓ} < C) := by
    intro ℓ hℓ
    obtain ⟨hℓ_sp, hℓ_lt⟩ := Finset.mem_filter.mp hℓ
    obtain ⟨p, hp, q, hq, hpq, rfl⟩ := mem_spannedLines_iff.mp hℓ_sp
    exact Finset.mem_filter.mpr ⟨hL_cov p hp q hq hpq, hℓ_lt⟩
  refine Finset.sum_subset hsub fun ℓ hℓL hℓnot ↦ ?_
  have hℓ_in : ℓ ∈ L := (Finset.mem_filter.mp hℓL).1
  have hℓ_lt : pointLineIncidences P {ℓ} < C := (Finset.mem_filter.mp hℓL).2
  have hnot_sp : ℓ ∉ spannedLines K P := fun h ↦
    hℓnot (Finset.mem_filter.mpr ⟨h, hℓ_lt⟩)
  have hle1 : pointLineIncidences P {ℓ} ≤ 1 := by
    by_contra hgt
    push Not at hgt
    rw [pointLineIncidences_singleton_right] at hgt
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hgt
    rw [Finset.mem_filter] at hp hq
    have hEq := ((isAffineLine_iff_finrank_direction_eq_one.mpr (hL_dim ℓ hℓ_in)).eq_affineSpan_pair
      hpq hp.2 hq.2)
    exact hnot_sp (mem_spannedLines_iff.mpr ⟨p, hp.1, q, hq.1, hpq, hEq⟩)
  have hsub0 : pointLineIncidences P {ℓ} - 1 = 0 := by omega
  rw [hsub0, mul_zero]

/-- Upper bound `lowMultiplicityLinePairs K C P ≤ |L| * C^2` for any finite family `L` containing
every line spanned by two distinct points of `P`. -/
theorem lowMultiplicityLinePairs_le_card_mul_sq (C : ℕ) (P : Finset E)
    (L : Finset (AffineSubspace K E))
    (hL_cov : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → affineSpan K ({p, q} : Set E) ∈ L) :
    lowMultiplicityLinePairs K C P ≤ L.card * C ^ 2 := by
  classical
  rw [lowMultiplicityLinePairs_eq_sum_spannedLines K C P]
  have hsub : spannedLines K P ⊆ L := by
    intro ℓ hℓ
    obtain ⟨p, hp, q, hq, hpq, rfl⟩ := mem_spannedLines_iff.mp hℓ
    exact hL_cov p hp q hq hpq
  refine (Finset.sum_le_sum (g := fun _ ↦ C ^ 2) fun ℓ hℓ ↦ ?_).trans ?_
  · have hlt : pointLineIncidences P {ℓ} < C := (Finset.mem_filter.mp hℓ).2
    rw [sq]
    exact Nat.mul_le_mul (Nat.le_of_lt hlt) ((Nat.sub_le _ _).trans (Nat.le_of_lt hlt))
  · rw [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (Finset.card_le_card hsub))

end LowMultiplicityPairs

/-! ### 2. Affine-Equivalence Transport of Incidences and Low-Multiplicity Pairs -/

section AffineEquivTransport

section Ring

variable {k V₁ E₁ V₂ E₂ V₃ E₃ : Type*} [Ring k]
  [AddCommGroup V₁] [Module k V₁] [AddTorsor V₁ E₁]
  [AddCommGroup V₂] [Module k V₂] [AddTorsor V₂ E₂]
  [AddCommGroup V₃] [Module k V₃] [AddTorsor V₃ E₃]

/-- An affine equivalence `e : E₁ ≃ᵃ[k] E₂` induces an equivalence between affine subspaces of `E₁`
and affine subspaces of `E₂` via `AffineSubspace.map`. -/
def mapEquiv (e : E₁ ≃ᵃ[k] E₂) : AffineSubspace k E₁ ≃ AffineSubspace k E₂ where
  toFun := map e.toAffineMap
  invFun := map e.symm.toAffineMap
  left_inv s := by
    ext x; simp only [mem_map, AffineEquiv.coe_toAffineMap]
    exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ ↦ by rw [← hy, e.symm_apply_apply]; exact hz,
      fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
  right_inv s := by
    ext x; simp only [mem_map, AffineEquiv.coe_toAffineMap]
    exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ ↦ by rw [← hy, e.apply_symm_apply]; exact hz,
      fun hx ↦ ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩⟩

@[simp, grind =]
theorem mapEquiv_apply (e : E₁ ≃ᵃ[k] E₂) (s : AffineSubspace k E₁) :
    mapEquiv e s = s.map e.toAffineMap := by rfl

@[simp, grind =]
theorem mapEquiv_symm (e : E₁ ≃ᵃ[k] E₂) : (mapEquiv e).symm = mapEquiv e.symm := by rfl

@[simp, grind =]
theorem mapEquiv_refl : mapEquiv (AffineEquiv.refl k E₁) = Equiv.refl (AffineSubspace k E₁) := by
  ext s x; simp

/-- Functoriality of `AffineSubspace.mapEquiv` under composition of affine equivalences. -/
theorem mapEquiv_trans (e₁ : E₁ ≃ᵃ[k] E₂) (e₂ : E₂ ≃ᵃ[k] E₃) :
    mapEquiv (e₁.trans e₂) = (mapEquiv e₁).trans (mapEquiv e₂) := by
  ext s x; simp only [Equiv.trans_apply, mapEquiv_apply, map_map]; rfl

/-- Affine equivalences preserve the `finrank` of subspace directions under `AffineSubspace.map`. -/
theorem finrank_direction_map_toAffineMap (e : E₁ ≃ᵃ[k] E₂) (s : AffineSubspace k E₁) :
    Module.finrank k (s.map e.toAffineMap).direction = Module.finrank k s.direction := by
  rw [map_direction, AffineEquiv.linear_toAffineMap]
  exact (e.linear.submoduleMap s.direction).finrank_eq.symm

/-- Affine equivalences preserve the `finrank` of subspace directions. -/
theorem finrank_direction_mapEquiv (e : E₁ ≃ᵃ[k] E₂) (s : AffineSubspace k E₁) :
    Module.finrank k (mapEquiv e s).direction = Module.finrank k s.direction :=
  finrank_direction_map_toAffineMap e s

/-- Affine equivalences preserve point–subspace incidence counts. -/
@[simp, grind =]
theorem pointLineIncidences_map (e : E₁ ≃ᵃ[k] E₂) (P : Finset E₁)
    (L : Finset (AffineSubspace k E₁)) :
    pointLineIncidences (P.map e.toEmbedding) (L.map (mapEquiv e).toEmbedding) =
      pointLineIncidences P L := by
  classical
  rw [pointLineIncidences_def, pointLineIncidences_def]
  refine (Finset.card_bij (fun pl _ ↦ (e pl.1, mapEquiv e pl.2)) ?_ ?_ ?_).symm
  · intro ⟨p, ℓ⟩ hpl
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map, Equiv.coe_toEmbedding,
      AffineEquiv.coe_toEquiv] at hpl ⊢
    exact ⟨⟨⟨p, hpl.1.1, rfl⟩, ⟨ℓ, hpl.1.2, rfl⟩⟩, mem_map_of_mem e.toAffineMap hpl.2⟩
  · intro ⟨_, _⟩ _ ⟨_, _⟩ _ hEq
    exact Prod.ext (e.injective (congrArg Prod.fst hEq))
      ((mapEquiv e).injective (congrArg Prod.snd hEq))
  · intro ⟨_, _⟩ hpl'
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map, Equiv.coe_toEmbedding,
      AffineEquiv.coe_toEquiv] at hpl'
    obtain ⟨⟨⟨p, hp, rfl⟩, ⟨ℓ, hℓ, rfl⟩⟩, hmem⟩ := hpl'
    exact ⟨(p, ℓ), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hℓ⟩,
      (mem_map_iff_mem_of_injective e.injective).mp hmem⟩, rfl⟩

/-- Affine equivalences preserve single-subspace point incidence counts. -/
@[simp, grind =]
theorem pointLineIncidences_map_singleton (e : E₁ ≃ᵃ[k] E₂) (P : Finset E₁)
    (ℓ : AffineSubspace k E₁) :
    pointLineIncidences (P.map e.toEmbedding) {ℓ.map e.toAffineMap} =
      pointLineIncidences P {ℓ} := by
  have hsing : ({ℓ.map e.toAffineMap} : Finset (AffineSubspace k E₂)) =
      ({ℓ} : Finset (AffineSubspace k E₁)).map (mapEquiv e).toEmbedding := by simp
  rw [hsing, pointLineIncidences_map]

end Ring

section DivisionRing

variable {K V₁ E₁ V₂ E₂ : Type*} [DivisionRing K]
  [AddCommGroup V₁] [Module K V₁] [AddTorsor V₁ E₁]
  [AddCommGroup V₂] [Module K V₂] [AddTorsor V₂ E₂]

/-- Affine equivalences preserve `lowMultiplicityLinePairs`. -/
@[simp, grind =]
theorem lowMultiplicityLinePairs_map (e : E₁ ≃ᵃ[K] E₂) (C : ℕ) (P : Finset E₁) :
    lowMultiplicityLinePairs K C (P.map e.toEmbedding) = lowMultiplicityLinePairs K C P := by
  classical
  have hmap : spannedLines K (P.map e.toEmbedding) =
      (spannedLines K P).map (mapEquiv e).toEmbedding := by
    rw [spannedLines_map_affineEquiv e P, Finset.map_eq_image]; rfl
  rw [lowMultiplicityLinePairs_eq_sum_spannedLines,
    lowMultiplicityLinePairs_eq_sum_spannedLines, hmap,
    Finset.filter_map, Finset.sum_map]
  simp only [Function.comp_def, Equiv.coe_toEmbedding, mapEquiv_apply,
    pointLineIncidences_map_singleton]

end DivisionRing

end AffineEquivTransport

/-! ### 3. Beck's Planar Pair Dichotomy and Two-Extremes Theorem -/

section Beck

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def dyadicLineShell (P : Finset E2) (j : ℕ) :
    Finset (AffineSubspace ℝ E2) :=
  (spannedLines ℝ P).filter fun ℓ ↦
    2 ^ j ≤ pointLineIncidences P {ℓ} ∧ pointLineIncidences P {ℓ} < 2 ^ (j + 1)

private lemma card_dyadicLineShell_le (P : Finset E2) {j : ℕ} (hj : 1 ≤ j) :
    ((dyadicLineShell P j).card : ℝ) ≤
      4096 * (P.card : ℝ) ^ 2 / (2 : ℝ) ^ (3 * j) + 16 * (P.card : ℝ) / (2 : ℝ) ^ j := by
  have h := card_le_szemerediTrotter_of_forall_le P (dyadicLineShell P j)
    (fun _ hℓ ↦
      (isAffineLine_of_mem_spannedLines (Finset.mem_filter.mp hℓ).1).finrank_direction_eq_one)
    ((pow_one 2).symm.le.trans (Nat.pow_le_pow_right (by decide) hj))
    (fun _ hℓ ↦ (Finset.mem_filter.mp hℓ).2.1)
  push_cast at h
  simpa only [← pow_mul, mul_comm j 3] using h

private lemma sum_pairs_dyadicLineShell_le (P : Finset E2) {j : ℕ} (hj : 1 ≤ j) :
    ∑ ℓ ∈ dyadicLineShell P j,
        ((pointLineIncidences P {ℓ} * (pointLineIncidences P {ℓ} - 1) : ℕ) : ℝ) ≤
      16384 * (P.card : ℝ) ^ 2 / (2 : ℝ) ^ j + 64 * (P.card : ℝ) * (2 : ℝ) ^ j := by
  have hterm : ∀ ℓ ∈ dyadicLineShell P j,
      ((pointLineIncidences P {ℓ} * (pointLineIncidences P {ℓ} - 1) : ℕ) : ℝ) ≤
        4 * (2 : ℝ) ^ (2 * j) := fun ℓ hℓ ↦ by
    have hlt : pointLineIncidences P {ℓ} < 2 ^ (j + 1) := (Finset.mem_filter.mp hℓ).2.2
    have hnat : pointLineIncidences P {ℓ} * (pointLineIncidences P {ℓ} - 1) ≤ 4 * 2 ^ (2 * j) :=
      (Nat.mul_le_mul (Nat.le_of_lt hlt) ((Nat.sub_le _ _).trans (Nat.le_of_lt hlt))).trans_eq
        (by rw [pow_succ, show 2 * j = j + j by omega, pow_add]; ring)
    exact_mod_cast hnat
  have hsum_le : ∑ ℓ ∈ dyadicLineShell P j,
      ((pointLineIncidences P {ℓ} * (pointLineIncidences P {ℓ} - 1) : ℕ) : ℝ) ≤
        ((dyadicLineShell P j).card : ℝ) * (4 * (2 : ℝ) ^ (2 * j)) :=
    (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  have hmul := mul_le_mul_of_nonneg_right (card_dyadicLineShell_le P hj)
    (by positivity : (0 : ℝ) ≤ 4 * (2 : ℝ) ^ (2 * j))
  have halg : (4096 * (P.card : ℝ) ^ 2 / (2 : ℝ) ^ (3 * j) + 16 * (P.card : ℝ) / (2 : ℝ) ^ j) *
      (4 * (2 : ℝ) ^ (2 * j)) =
        16384 * (P.card : ℝ) ^ 2 / (2 : ℝ) ^ j + 64 * (P.card : ℝ) * (2 : ℝ) ^ j := by
    have hpos : (2 : ℝ) ^ j ≠ 0 := by positivity
    rw [show 3 * j = 2 * j + j by omega, pow_add, show 2 * j = j + j by omega, pow_add]
    field_simp; ring
  linarith

private lemma sum_one_div_two_pow_Ico_eq (a k : ℕ) :
    ∑ j ∈ Finset.Ico a (a + k), (1 / (2 : ℝ) ^ j) =
      2 / (2 : ℝ) ^ a - 2 / (2 : ℝ) ^ (a + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right a k), ih, pow_succ]
    have : (2 : ℝ) ^ (a + k) ≠ 0 := by positivity
    field_simp; ring

private lemma sum_one_div_two_pow_Icc_le (a b : ℕ) :
    ∑ j ∈ Finset.Icc a b, (1 / (2 : ℝ) ^ j) ≤ 2 / (2 : ℝ) ^ a := by
  by_cases hab : a ≤ b
  · have hIcc : Finset.Icc a b = Finset.Ico a (a + (b + 1 - a)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc, sum_one_div_two_pow_Ico_eq]
    linarith [show (0 : ℝ) ≤ 2 / (2 : ℝ) ^ (a + (b + 1 - a)) by positivity]
  · have hemp : Finset.Icc a b = ∅ := by
      ext j; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty]; positivity

private lemma sum_two_pow_range_le (m : ℕ) :
    ∑ k ∈ Finset.range m, (2 : ℝ) ^ k ≤ (2 : ℝ) ^ m := by
  have hg := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) m; norm_num at hg; linarith

private lemma sum_two_pow_Icc_le (a b : ℕ) :
    ∑ j ∈ Finset.Icc a b, (2 : ℝ) ^ j ≤ 2 * (2 : ℝ) ^ b := by
  have hsub : Finset.Icc a b ⊆ Finset.range (b + 1) := fun j hj ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
  have hle : ∑ j ∈ Finset.Icc a b, (2 : ℝ) ^ j ≤ ∑ j ∈ Finset.range (b + 1), (2 : ℝ) ^ j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  exact hle.trans ((sum_two_pow_range_le (b + 1)).trans_eq (by rw [pow_succ]; ring))

private lemma sum_pairs_highMultiplicity_le (P : Finset E2) (hP : 2 ^ 28 ≤ P.card)
    (hrich : ∀ ℓ ∈ spannedLines ℝ P,
      (pointLineIncidences P {ℓ} : ℝ) < (1 / 1024 : ℝ) * (P.card : ℝ)) :
    ∑ ℓ ∈ (spannedLines ℝ P).filter (fun ℓ ↦ 2 ^ 18 ≤ pointLineIncidences P {ℓ}),
        ((pointLineIncidences P {ℓ} * (pointLineIncidences P {ℓ} - 1) : ℕ) : ℝ) ≤
      (1 / 4 : ℝ) * (P.card : ℝ) ^ 2 := by
  classical
  set M : ℕ := P.card / 1024
  set J₁ : ℕ := Nat.log 2 M
  have hM_ge : 2 ^ 18 ≤ M := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  have hM_pos : 0 < M := lt_of_lt_of_le (by decide) hM_ge
  have hJ₁_pow : (2 : ℝ) ^ J₁ ≤ (P.card : ℝ) / 1024 := by
    have h1 : (2 : ℝ) ^ J₁ ≤ (M : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hM_pos.ne'
    have h2 : ((M * 1024 : ℕ) : ℝ) ≤ (P.card : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self P.card 1024
    push_cast at h2; linarith
  have hS_high_eq : (spannedLines ℝ P).filter (fun ℓ ↦ 2 ^ 18 ≤ pointLineIncidences P {ℓ}) =
      (Finset.Icc 18 J₁).biUnion (dyadicLineShell P) := by
    ext ℓ
    simp only [dyadicLineShell, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨hℓ_mem, hℓ_ge⟩
      set m := pointLineIncidences P {ℓ}
      set j := Nat.log 2 m
      have hm_pos : 0 < m := lt_of_lt_of_le (by decide) hℓ_ge
      have hj_le : 2 ^ j ≤ m := Nat.pow_log_le_self 2 hm_pos.ne'
      have hj_lt : m < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) m
      have hj_ge18 : 18 ≤ j := by
        have := (Nat.pow_lt_pow_iff_right (by decide)).mp (lt_of_le_of_lt hℓ_ge hj_lt)
        omega
      have hmul_lt_real : ((2 ^ j * 1024 : ℕ) : ℝ) < (P.card : ℝ) := by
        have hj_real : (2 : ℝ) ^ j ≤ (m : ℝ) := by exact_mod_cast hj_le
        have hlt_real := hrich ℓ hℓ_mem
        push_cast; linarith
      have hj_le_M : 2 ^ j ≤ M :=
        (Nat.le_div_iff_mul_le (by decide)).mpr (Nat.le_of_lt (Nat.cast_lt.mp hmul_lt_real))
      exact ⟨j, ⟨hj_ge18, Nat.le_log_of_pow_le (by decide) hj_le_M⟩, hℓ_mem, hj_le, hj_lt⟩
    · rintro ⟨j, ⟨hj18, _⟩, hℓ_mem, hj_le, _⟩
      exact ⟨hℓ_mem, (Nat.pow_le_pow_right (by decide) hj18).trans hj_le⟩
  have hdisj : (Finset.Icc 18 J₁ : Set ℕ).PairwiseDisjoint (dyadicLineShell P) := by
    intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro ℓ hℓi hℓj
    have hi := (Finset.mem_filter.mp hℓi).2; have hj := (Finset.mem_filter.mp hℓj).2
    rcases lt_or_gt_of_ne hij with hlt | hlt <;>
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hlt <;> omega
  rw [hS_high_eq, Finset.sum_biUnion hdisj]
  have hshell_bound : ∑ j ∈ Finset.Icc 18 J₁,
      ∑ ℓ ∈ dyadicLineShell P j,
        ((pointLineIncidences P {ℓ} * (pointLineIncidences P {ℓ} - 1) : ℕ) : ℝ) ≤
      ∑ j ∈ Finset.Icc 18 J₁,
        (16384 * (P.card : ℝ) ^ 2 / (2 : ℝ) ^ j + 64 * (P.card : ℝ) * (2 : ℝ) ^ j) :=
    Finset.sum_le_sum fun j hj ↦
      sum_pairs_dyadicLineShell_le P (by have := (Finset.mem_Icc.mp hj).1; omega)
  have hsplit : ∑ j ∈ Finset.Icc 18 J₁,
      (16384 * (P.card : ℝ) ^ 2 / (2 : ℝ) ^ j + 64 * (P.card : ℝ) * (2 : ℝ) ^ j) =
      16384 * (P.card : ℝ) ^ 2 * (∑ j ∈ Finset.Icc 18 J₁, (1 / (2 : ℝ) ^ j)) +
        64 * (P.card : ℝ) * (∑ j ∈ Finset.Icc 18 J₁, (2 : ℝ) ^ j) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hg1 := mul_le_mul_of_nonneg_left (sum_one_div_two_pow_Icc_le 18 J₁)
    (by positivity : (0 : ℝ) ≤ 16384 * (P.card : ℝ) ^ 2)
  have hg2 := mul_le_mul_of_nonneg_left (sum_two_pow_Icc_le 18 J₁)
    (by positivity : (0 : ℝ) ≤ 64 * (P.card : ℝ))
  have hg1_val : 16384 * (P.card : ℝ) ^ 2 * (2 / (2 : ℝ) ^ 18) =
      (1 / 8 : ℝ) * (P.card : ℝ) ^ 2 := by norm_num; ring
  have hg2_val : 64 * (P.card : ℝ) * (2 * (2 : ℝ) ^ J₁) ≤ (1 / 8 : ℝ) * (P.card : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show 2 * (2 : ℝ) ^ J₁ ≤ 2 * ((P.card : ℝ) / 1024) by
      linarith) (by positivity : (0 : ℝ) ≤ 64 * (P.card : ℝ))
    linarith
  linarith

private lemma beck_pair_dichotomy_euclidean (P : Finset E2) :
    (∃ ℓ ∈ spannedLines ℝ P,
      (1 / 1024 : ℝ) * (P.card : ℝ) ≤ (pointLineIncidences P {ℓ} : ℝ)) ∨
    ((P.card * (P.card - 1) : ℕ) : ℝ) / 2 ≤
      (lowMultiplicityLinePairs ℝ (2 ^ 28) P : ℝ) := by
  classical
  by_cases hrich : ∃ ℓ ∈ spannedLines ℝ P,
      (1 / 1024 : ℝ) * (P.card : ℝ) ≤ (pointLineIncidences P {ℓ} : ℝ)
  · exact Or.inl hrich
  · refine Or.inr ?_
    push Not at hrich
    by_cases hsmall : P.card < 2 ^ 28
    · have hall : lowMultiplicityLinePairs ℝ (2 ^ 28) P = P.card * (P.card - 1) := by
        rw [lowMultiplicityLinePairs_def, ← card_offDiag_eq_mul_pred]; congr 1; ext pq
        simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro _
        exact (pointLineIncidences_le_card_mul_card _ _).trans_lt (by simpa using hsmall)
      rw [hall]
      linarith [Nat.cast_nonneg (α := ℝ) (P.card * (P.card - 1))]
    · push Not at hsmall
      set S_high := (spannedLines ℝ P).filter fun ℓ ↦ 2 ^ 18 ≤ pointLineIncidences P {ℓ}
      set S_low := (spannedLines ℝ P).filter fun ℓ ↦ pointLineIncidences P {ℓ} < 2 ^ 18
      have hhigh_sum : ∑ ℓ ∈ S_high,
          ((pointLineIncidences P {ℓ} * (pointLineIncidences P {ℓ} - 1) : ℕ) : ℝ) ≤
            (1 / 4 : ℝ) * (P.card : ℝ) ^ 2 :=
        sum_pairs_highMultiplicity_le P hsmall hrich
      have htot_nat : ∑ ℓ ∈ spannedLines ℝ P,
          pointLineIncidences P {ℓ} * (pointLineIncidences P {ℓ} - 1) =
            P.card * (P.card - 1) := by
        rw [card_mul_card_sub_one_eq_sum_spannedLines_filter ℝ P]
        exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [pointLineIncidences_singleton_right]
      have htot : ∑ ℓ ∈ spannedLines ℝ P,
          ((pointLineIncidences P {ℓ} * (pointLineIncidences P {ℓ} - 1) : ℕ) : ℝ) =
            ((P.card * (P.card - 1) : ℕ) : ℝ) := by
        exact_mod_cast htot_nat
      have hunion : S_low ∪ S_high = spannedLines ℝ P := by
        ext ℓ; simp only [S_low, S_high, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦
          (lt_or_ge (pointLineIncidences P {ℓ}) (2 ^ 18)).imp (fun hlt ↦ ⟨h, hlt⟩)
            (fun hge ↦ ⟨h, hge⟩)⟩
      have hdisj_lh : Disjoint S_low S_high := by
        rw [Finset.disjoint_left]; intro ℓ h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hpart : ∑ ℓ ∈ S_low,
          ((pointLineIncidences P {ℓ} * (pointLineIncidences P {ℓ} - 1) : ℕ) : ℝ) +
          ∑ ℓ ∈ S_high,
            ((pointLineIncidences P {ℓ} * (pointLineIncidences P {ℓ} - 1) : ℕ) : ℝ) =
          ((P.card * (P.card - 1) : ℕ) : ℝ) := by
        rw [← Finset.sum_union hdisj_lh, hunion, htot]
      have hquad : (1 / 4 : ℝ) * (P.card : ℝ) ^ 2 ≤
          ((P.card * (P.card - 1) : ℕ) : ℝ) / 2 := by
        have hP_real : (2 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast (show 2 ≤ P.card by omega)
        have hcast : ((P.card * (P.card - 1) : ℕ) : ℝ) =
            (P.card : ℝ) * ((P.card : ℝ) - 1) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega)]; norm_num
        rw [hcast]; nlinarith
      have hlow_sub : S_low ⊆ (spannedLines ℝ P).filter
          (fun ℓ ↦ pointLineIncidences P {ℓ} < 2 ^ 28) := fun _ hℓ ↦
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hℓ).1,
          lt_of_lt_of_le (Finset.mem_filter.mp hℓ).2 (by decide)⟩
      have hlow_le : ∑ ℓ ∈ S_low,
          ((pointLineIncidences P {ℓ} * (pointLineIncidences P {ℓ} - 1) : ℕ) : ℝ) ≤
            (lowMultiplicityLinePairs ℝ (2 ^ 28) P : ℝ) := by
        rw [lowMultiplicityLinePairs_eq_sum_spannedLines, Nat.cast_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg hlow_sub fun _ _ _ ↦ Nat.cast_nonneg _
      have hhigh_half := hhigh_sum.trans hquad
      have hlow_half : ((P.card * (P.card - 1) : ℕ) : ℝ) / 2 ≤
          ∑ ℓ ∈ S_low,
            ((pointLineIncidences P {ℓ} * (pointLineIncidences P {ℓ} - 1) : ℕ) : ℝ) := by
        linarith [hpart, hhigh_half]
      exact hlow_half.trans hlow_le

private lemma beck_pair_dichotomy_of_finrank_eq_two {V E : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V E] [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2) (P : Finset E) :
    (∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧
      (1 / 1024 : ℝ) * (P.card : ℝ) ≤
        (pointLineIncidences P {affineSpan ℝ ({p, q} : Set E)} : ℝ)) ∨
    ((P.card * (P.card - 1) : ℕ) : ℝ) / 2 ≤
      (lowMultiplicityLinePairs ℝ (2 ^ 28) P : ℝ) := by
  classical
  rcases P.eq_empty_or_nonempty with rfl | ⟨p₀, _⟩
  · exact Or.inr (by simp)
  · let linEq : V ≃ₗ[ℝ] E2 :=
      LinearEquiv.ofFinrankEq V E2 (hdim.trans (finrank_euclideanSpace_fin (𝕜 := ℝ)
        (n := 2)).symm)
    let e : E ≃ᵃ[ℝ] E2 := (AffineEquiv.vaddConst ℝ p₀).symm.trans linEq.toAffineEquiv
    rcases beck_pair_dichotomy_euclidean (P.map e.toEmbedding) with ⟨ℓ', hℓ', hge⟩ | hlow
    · rw [spannedLines_map_affineEquiv e P, Finset.mem_image] at hℓ'
      obtain ⟨ℓ, hℓ, rfl⟩ := hℓ'
      rw [Finset.card_map, pointLineIncidences_map_singleton] at hge
      obtain ⟨p, hp, q, hq, hpq, rfl⟩ := mem_spannedLines_iff.mp hℓ
      exact Or.inl ⟨p, hp, q, hq, hpq, hge⟩
    · rw [Finset.card_map, lowMultiplicityLinePairs_map] at hlow
      exact Or.inr hlow

/-- **Beck's Planar Pair-Counting Dichotomy** (proved under standard Lean axioms): there exist
absolute constants `C_B ≥ 2` and `c_B > 0` such that in any two-dimensional real affine space `E`
and for any finite point set `P ⊆ E`, either some pair of distinct points `p, q ∈ P` spans a line
containing at least `c_B |P|` points of `P`, or at least half of the ordered pairs of distinct
points of `P` span lines containing strictly fewer than `C_B` points of `P`. -/
theorem exists_const_beck_pair_dichotomy :
    ∃ (C_B : ℕ) (c_B : ℝ), 2 ≤ C_B ∧ 0 < c_B ∧
      ∀ {V E : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V E]
        [FiniteDimensional ℝ V], Module.finrank ℝ V = 2 →
        ∀ (P : Finset E),
          (∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧
            c_B * (P.card : ℝ) ≤
              (pointLineIncidences P {affineSpan ℝ ({p, q} : Set E)} : ℝ)) ∨
          ((P.card * (P.card - 1) : ℕ) : ℝ) / 2 ≤
            (lowMultiplicityLinePairs ℝ C_B P : ℝ) :=
  ⟨2 ^ 28, 1 / 1024, by decide, by norm_num,
    fun {_ _} _ _ _ _ hdim P ↦ beck_pair_dichotomy_of_finrank_eq_two hdim P⟩

/-- **Beck's Two-Extremes Theorem** (proved under standard Lean axioms): there exist absolute
constants `C₁ > 1` and `c₁ > 0` such that in any two-dimensional real affine space `E`, for any
finite point set `P ⊆ E` with `|P| ≥ 2` and any finite family `L` of affine subspaces containing
every line spanned by two distinct points of `P`, either some spanned line `affineSpan ℝ {p, q}`
(`p, q ∈ P`, `p ≠ q`) contains at least `|P| / C₁` points of `P`, or `L` contains at least
`c₁ |P|^2` lines. -/
theorem exists_const_beck_two_extremes :
    ∃ (C₁ c₁ : ℝ), 1 < C₁ ∧ 0 < c₁ ∧
      ∀ {V E : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V E]
        [FiniteDimensional ℝ V], Module.finrank ℝ V = 2 →
        ∀ (P : Finset E) (L : Finset (AffineSubspace ℝ E)), 2 ≤ P.card →
          (∀ p ∈ P, ∀ q ∈ P, p ≠ q → affineSpan ℝ ({p, q} : Set E) ∈ L) →
          (∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧
            (P.card : ℝ) / C₁ ≤
              (pointLineIncidences P {affineSpan ℝ ({p, q} : Set E)} : ℝ)) ∨
          c₁ * (P.card : ℝ) ^ 2 ≤ (L.card : ℝ) := by
  refine ⟨1024, 1 / (4 * ((2 : ℝ) ^ 28) ^ 2), by norm_num, by positivity, ?_⟩
  intro V E _ _ _ _ hdim P L hP hL
  rcases beck_pair_dichotomy_of_finrank_eq_two hdim P with ⟨p, hp, q, hq, hpq, hrich⟩ | hlow
  · exact Or.inl ⟨p, hp, q, hq, hpq, by linarith⟩
  · refine Or.inr ?_
    have hpair_ub_nat : lowMultiplicityLinePairs ℝ (2 ^ 28) P ≤ L.card * (2 ^ 28) ^ 2 :=
      lowMultiplicityLinePairs_le_card_mul_sq ℝ (2 ^ 28) P L hL
    have hpair_ub : (lowMultiplicityLinePairs ℝ (2 ^ 28) P : ℝ) ≤
        (L.card : ℝ) * ((2 : ℝ) ^ 28) ^ 2 := by exact_mod_cast hpair_ub_nat
    have hquad : (P.card : ℝ) ^ 2 / 4 ≤ ((P.card * (P.card - 1) : ℕ) : ℝ) / 2 := by
      have hP_real : (2 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hP
      have hcast : ((P.card * (P.card - 1) : ℕ) : ℝ) =
          (P.card : ℝ) * ((P.card : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega)]; norm_num
      rw [hcast]; nlinarith
    have hcomb := hquad.trans (hlow.trans hpair_ub)
    have hpos : (0 : ℝ) < 4 * ((2 : ℝ) ^ 28) ^ 2 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]; linarith

/-- Specialization of Beck's two-extremes theorem to `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_const_beck_two_extremes_euclidean :
    ∃ (C₁ c₁ : ℝ), 1 < C₁ ∧ 0 < c₁ ∧
      ∀ (P : Finset (EuclideanSpace ℝ (Fin 2)))
        (L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))), 2 ≤ P.card →
        (∀ p ∈ P, ∀ q ∈ P, p ≠ q → affineSpan ℝ ({p, q} : Set _) ∈ L) →
        (∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧
          (P.card : ℝ) / C₁ ≤
            (pointLineIncidences P {affineSpan ℝ ({p, q} : Set _)} : ℝ)) ∨
        c₁ * (P.card : ℝ) ^ 2 ≤ (L.card : ℝ) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, h⟩ := exists_const_beck_two_extremes
  exact ⟨C₁, c₁, hC₁, hc₁, h (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))⟩

/-- Specialization of Beck's two-extremes theorem to the Cartesian plane `ℝ × ℝ`. -/
theorem exists_const_beck_two_extremes_prod :
    ∃ (C₁ c₁ : ℝ), 1 < C₁ ∧ 0 < c₁ ∧
      ∀ (P : Finset (ℝ × ℝ)) (L : Finset (AffineSubspace ℝ (ℝ × ℝ))), 2 ≤ P.card →
        (∀ p ∈ P, ∀ q ∈ P, p ≠ q → affineSpan ℝ ({p, q} : Set _) ∈ L) →
        (∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧
          (P.card : ℝ) / C₁ ≤
            (pointLineIncidences P {affineSpan ℝ ({p, q} : Set _)} : ℝ)) ∨
        c₁ * (P.card : ℝ) ^ 2 ≤ (L.card : ℝ) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, h⟩ := exists_const_beck_two_extremes
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by rw [Module.finrank_prod, Module.finrank_self]
  exact ⟨C₁, c₁, hC₁, hc₁, h hdim⟩

/-! ### 4. Explicit Beck Constants and Bipartite / Two-Extremes Incident-Line Theorems -/

/-- Explicit constant $c_{\mathrm{bip}} = 2^{-19}$ in the bipartite Beck theorem. -/
noncomputable def bipartiteBeckConst : ℝ := 1 / 2 ^ 19

/-- Definitional expansion of `AffineSubspace.bipartiteBeckConst`. -/
theorem bipartiteBeckConst_def : bipartiteBeckConst = 1 / 2 ^ 19 := by
  unfold bipartiteBeckConst; rfl

/-- Positivity of `AffineSubspace.bipartiteBeckConst`. -/
theorem bipartiteBeckConst_pos : 0 < bipartiteBeckConst := by
  rw [bipartiteBeckConst_def]; positivity

/-- Explicit constant $c_{\mathrm{Beck}} = c_{\mathrm{bip}} / 3 = (3 \cdot 2^{19})^{-1}$ in Beck's
two-extremes dichotomy theorem. -/
noncomputable def beckConst : ℝ := bipartiteBeckConst / 3

/-- Definitional expansion of `AffineSubspace.beckConst`. -/
theorem beckConst_def : beckConst = bipartiteBeckConst / 3 := by
  unfold beckConst; rfl

/-- Positivity of `AffineSubspace.beckConst`. -/
theorem beckConst_pos : 0 < beckConst := by
  rw [beckConst_def]; exact div_pos bipartiteBeckConst_pos (by norm_num)

private lemma sum_biUnion_le_nat {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℕ) :
    ∑ y ∈ s.biUnion t, f y ≤ ∑ x ∈ s, ∑ y ∈ t x, f y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s'.biUnion t) (f := f); omega

private lemma sum_union_le_real {α : Type*} [DecidableEq α] (s₁ s₂ : Finset α) {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s₁ ∪ s₂, f x ≤ (∑ x ∈ s₁, f x) + ∑ x ∈ s₂, f x := by
  linarith [Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f),
    Finset.sum_nonneg (s := s₁ ∩ s₂) fun x _ ↦ hf x]

private lemma card_badPairs_bipartiteBeck_le [DecidableEq E2]
    [∀ ℓ : AffineSubspace ℝ E2, DecidablePred (· ∈ ℓ)]
    {P' Q' : Finset E2} {N : ℕ} (hN_large : 2 ^ 18 ≤ N) (hdisj' : Disjoint P' Q')
    (hP'_card : P'.card = N) (hQ'_card : Q'.card = N)
    (hcol_line : ∀ ℓ : AffineSubspace ℝ E2,
      Module.finrank ℝ ℓ.direction = 1 → ((Q'.filter (· ∈ ℓ)).card : ℝ) ≤ (N : ℝ) / 2 ^ 18) :
    (((P' ×ˢ Q').filter fun pq ↦
      2 ^ 17 ≤ ((P' ∪ Q').filter (· ∈ line[ℝ, pq.1, pq.2])).card).card : ℝ) ≤
        (N : ℝ) ^ 2 / 2 := by
  let : DecidableEq (AffineSubspace ℝ E2) := Classical.decEq _
  let S := P' ∪ Q'
  have hS_card : S.card = 2 * N := by
    rw [Finset.card_union_of_disjoint hdisj', hP'_card, hQ'_card]; omega
  set J : ℕ := Nat.log 2 (2 * N)
  have hJ_ge : 19 ≤ J := Nat.le_log_of_pow_le Nat.one_lt_two (by omega : 2 ^ 19 ≤ 2 * N)
  have hpowJ_le : 2 ^ J ≤ 2 * N := Nat.pow_log_le_self 2 (by omega)
  set badPairs :=
    (P' ×ˢ Q').filter fun pq ↦ 2 ^ 17 ≤ (S.filter (· ∈ line[ℝ, pq.1, pq.2])).card
  have hbad_le_sum : badPairs.card ≤
      ∑ k ∈ Finset.Icc 17 J,
        ∑ ℓ ∈ dyadicLineShell S k, (P'.filter (· ∈ ℓ)).card * (Q'.filter (· ∈ ℓ)).card := by
    let U := (Finset.Icc 17 J).biUnion (dyadicLineShell S)
    have hbad_sub :
        badPairs ⊆ U.biUnion fun ℓ ↦ (P'.filter (· ∈ ℓ)) ×ˢ (Q'.filter (· ∈ ℓ)) := by
      intro ⟨p, q⟩ hpq
      obtain ⟨hpq_mem, hK_le⟩ := Finset.mem_filter.mp hpq
      obtain ⟨hpP, hqQ⟩ := Finset.mem_product.mp hpq_mem
      have hpq_ne : p ≠ q := fun h ↦ Finset.disjoint_left.mp hdisj' hpP (h ▸ hqQ)
      set ℓ := line[ℝ, p, q]
      have hℓ_sp : ℓ ∈ spannedLines ℝ S := mem_spannedLines_iff.mpr
        ⟨p, Finset.mem_union_left _ hpP, q, Finset.mem_union_right _ hqQ, hpq_ne, rfl⟩
      set m := pointLineIncidences S {ℓ}
      have hm_eq : m = (S.filter (· ∈ ℓ)).card := pointLineIncidences_singleton_right S ℓ
      have hK_le' : 2 ^ 17 ≤ m := hm_eq ▸ hK_le
      have hℓ_U : ℓ ∈ U := Finset.mem_biUnion.mpr ⟨Nat.log 2 m, Finset.mem_Icc.mpr
        ⟨Nat.le_log_of_pow_le Nat.one_lt_two hK_le',
          Nat.log_mono_right (hm_eq ▸ (Finset.card_filter_le _ _).trans hS_card.le)⟩,
        Finset.mem_filter.mpr ⟨hℓ_sp, Nat.pow_log_le_self 2 (by omega),
          Nat.lt_pow_succ_log_self Nat.one_lt_two m⟩⟩
      exact Finset.mem_biUnion.mpr ⟨ℓ, hℓ_U, Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hpP, left_mem_affineSpan_pair ℝ p q⟩,
         Finset.mem_filter.mpr ⟨hqQ, right_mem_affineSpan_pair ℝ p q⟩⟩⟩
    exact (Finset.card_le_card hbad_sub).trans <| Finset.card_biUnion_le.trans <|
      (Finset.sum_congr rfl fun _ _ ↦ Finset.card_product _ _).le.trans
        (sum_biUnion_le_nat _ _ _)
  set c₀ : ℝ := 1 / 2 ^ 18
  have hc₀_val : c₀ = 1 / 2 ^ 18 := rfl
  have hshell_bound : ∀ k ∈ Finset.Icc 17 J,
      ((∑ ℓ ∈ dyadicLineShell S k, (P'.filter (· ∈ ℓ)).card * (Q'.filter (· ∈ ℓ)).card : ℕ) : ℝ) ≤
        16384 * (N : ℝ) ^ 2 * ((1 : ℝ) / (2 : ℝ) ^ k) +
          min (32 * (N : ℝ) * (2 : ℝ) ^ k) (64 * c₀ * (N : ℝ) ^ 2) := fun k hk ↦ by
    have hk17 : 17 ≤ k := (Finset.mem_Icc.mp hk).1
    have hcard_shell : ((dyadicLineShell S k).card : ℝ) ≤
        16384 * (N : ℝ) ^ 2 / (2 : ℝ) ^ (3 * k) + 32 * (N : ℝ) / (2 : ℝ) ^ k := by
      have hle_rich := card_dyadicLineShell_le S (le_trans (by decide) hk17)
      rw [hS_card, Nat.cast_mul, Nat.cast_ofNat] at hle_rich
      linarith [show 4096 * (2 * (N : ℝ)) ^ 2 / (2 : ℝ) ^ (3 * k) +
        16 * (2 * (N : ℝ)) / (2 : ℝ) ^ k =
        16384 * (N : ℝ) ^ 2 / (2 : ℝ) ^ (3 * k) + 32 * (N : ℝ) / (2 : ℝ) ^ k by ring]
    set M_k : ℝ := min ((2 : ℝ) ^ (2 * k)) (2 * (2 : ℝ) ^ k * c₀ * (N : ℝ))
    have hterm : ∀ ℓ ∈ dyadicLineShell S k,
        (((P'.filter (· ∈ ℓ)).card * (Q'.filter (· ∈ ℓ)).card : ℕ) : ℝ) ≤ M_k :=
      fun ℓ hℓ ↦ by
        obtain ⟨hℓ_sp, _, hlt_2k⟩ := Finset.mem_filter.mp hℓ
        rw [pointLineIncidences_singleton_right] at hlt_2k
        set a := (P'.filter (· ∈ ℓ)).card; set b := (Q'.filter (· ∈ ℓ)).card
        have hab_eq : a + b = (S.filter (· ∈ ℓ)).card := by
          rw [Finset.filter_union (· ∈ ℓ) P' Q', Finset.card_union_of_disjoint
            (hdisj'.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
        have hab_le : (a : ℝ) + (b : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
          exact_mod_cast (show a + b ≤ 2 * 2 ^ k by rw [← hab_eq, pow_succ'] at hlt_2k; omega)
        have ha_le : (a : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
          linarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
        have hb_le : (b : ℝ) ≤ c₀ * (N : ℝ) := by
          simpa [hc₀_val, div_eq_inv_mul, mul_comm] using
            hcol_line ℓ (isAffineLine_of_mem_spannedLines hℓ_sp).finrank_direction_eq_one
        rw [Nat.cast_mul, le_min_iff]; refine ⟨?_, ?_⟩
        · have hpow_sq : (2 * (2 : ℝ) ^ k) ^ 2 = 4 * (2 : ℝ) ^ (2 * k) := by
            rw [mul_pow, ← pow_mul, mul_comm k 2]; ring
          linarith [sq_nonneg ((a : ℝ) - (b : ℝ)), pow_le_pow_left₀ (by positivity) hab_le 2,
            show ((a : ℝ) + (b : ℝ)) ^ 2 - 4 * ((a : ℝ) * (b : ℝ)) =
              ((a : ℝ) - (b : ℝ)) ^ 2 by ring]
        · linarith [mul_le_mul ha_le hb_le (Nat.cast_nonneg b) (by positivity),
            show (2 * (2 : ℝ) ^ k) * (c₀ * (N : ℝ)) = 2 * (2 : ℝ) ^ k * c₀ * (N : ℝ) by ring]
    have hsum_shell :
        ((∑ ℓ ∈ dyadicLineShell S k,
            (P'.filter (· ∈ ℓ)).card * (Q'.filter (· ∈ ℓ)).card : ℕ) : ℝ) ≤
          ((dyadicLineShell S k).card : ℝ) * M_k := by
      rw [Nat.cast_sum, ← nsmul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ hterm
    have hprod_le : ((dyadicLineShell S k).card : ℝ) * M_k ≤
        (16384 * (N : ℝ) ^ 2 / (2 : ℝ) ^ (3 * k) + 32 * (N : ℝ) / (2 : ℝ) ^ k) * M_k :=
      mul_le_mul_of_nonneg_right hcard_shell (le_min (by positivity) (by positivity))
    have h1_part : (16384 * (N : ℝ) ^ 2 / (2 : ℝ) ^ (3 * k)) * M_k ≤
        16384 * (N : ℝ) ^ 2 * ((1 : ℝ) / (2 : ℝ) ^ k) :=
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq (by
        rw [show (2 : ℝ) ^ (3 * k) = (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ k by
          rw [← pow_add]; congr 1; omega]; field_simp)
    have h2_part : (32 * (N : ℝ) / (2 : ℝ) ^ k) * M_k ≤
        min (32 * (N : ℝ) * (2 : ℝ) ^ k) (64 * c₀ * (N : ℝ) ^ 2) :=
      le_min ((mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq (by
          rw [show (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ k * (2 : ℝ) ^ k by
            rw [← pow_add]; congr 1; omega]; field_simp))
        ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
          (by field_simp; ring))
    linarith
  have hsum_first :
      ∑ k ∈ Finset.Icc 17 J, 16384 * (N : ℝ) ^ 2 * ((1 : ℝ) / (2 : ℝ) ^ k) ≤
        (N : ℝ) ^ 2 / 4 := by
    rw [← Finset.mul_sum]
    linarith [mul_le_mul_of_nonneg_left (sum_one_div_two_pow_Icc_le 17 J)
      (by positivity : 0 ≤ 16384 * (N : ℝ) ^ 2),
      show 16384 * (N : ℝ) ^ 2 * (2 / (2 : ℝ) ^ 17) = (N : ℝ) ^ 2 / 4 by ring]
  have hsub_idx : Finset.Icc 17 J ⊆ Finset.range (J - 18) ∪ Finset.Icc (J - 18) J :=
    fun k hk ↦
      if hlt : k < J - 18 then Finset.mem_union_left _ (Finset.mem_range.mpr hlt)
      else Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hk).2⟩)
  have hpow_J18 : (2 : ℝ) ^ (J - 18) ≤ 2 * c₀ * (N : ℝ) := by
    have hnat : 2 ^ (J - 18) * 2 ^ 18 ≤ 2 * N := by
      rw [← pow_add, show J - 18 + 18 = J by omega]; exact hpowJ_le
    rw [hc₀_val]
    linarith [show (2 : ℝ) ^ (J - 18) * (2 : ℝ) ^ 18 ≤ 2 * N by exact_mod_cast hnat]
  have hsum_second :
      ∑ k ∈ Finset.Icc 17 J, min (32 * (N : ℝ) * (2 : ℝ) ^ k) (64 * c₀ * (N : ℝ) ^ 2) ≤
        (N : ℝ) ^ 2 / 4 := by
    let g : ℕ → ℝ := fun k ↦ min (32 * (N : ℝ) * (2 : ℝ) ^ k) (64 * c₀ * (N : ℝ) ^ 2)
    have hg_nn : ∀ k, 0 ≤ g k := fun _ ↦ le_min (by positivity) (by positivity)
    have hlow : ∑ k ∈ Finset.range (J - 18), g k ≤ 64 * c₀ * (N : ℝ) ^ 2 :=
      (Finset.sum_le_sum fun _ _ ↦ min_le_left _ _).trans <| by
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left ((sum_two_pow_range_le _).trans hpow_J18)
          (by positivity)).trans_eq (by ring)
    have hhigh : ∑ k ∈ Finset.Icc (J - 18) J, g k ≤ 1216 * c₀ * (N : ℝ) ^ 2 :=
      (Finset.sum_le_sum fun _ _ ↦ min_le_right _ _).trans_eq <| by
        rw [Finset.sum_const, show (Finset.Icc (J - 18) J).card = 19 by rw [Nat.card_Icc]; omega]
        norm_num; ring
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_idx fun k _ _ ↦ hg_nn k).trans <|
      (sum_union_le_real _ _ hg_nn).trans <| (add_le_add hlow hhigh).trans <| by
        rw [hc₀_val]; nlinarith [sq_nonneg (N : ℝ)]
  have h1 : (badPairs.card : ℝ) ≤ ∑ k ∈ Finset.Icc 17 J,
      ((∑ ℓ ∈ dyadicLineShell S k,
        (P'.filter (· ∈ ℓ)).card * (Q'.filter (· ∈ ℓ)).card : ℕ) : ℝ) := by
    exact_mod_cast hbad_le_sum
  have h2 := Finset.sum_le_sum hshell_bound
  rw [Finset.sum_add_distrib] at h2; linarith

/-- **Strengthened Bipartite Beck Theorem for Incident Spanned Lines**: if `P, Q ⊆ E2` are
disjoint finite sets of size at least `N ≥ 1` and every collinear subset of `Q` has cardinality at
most `2 * bipartiteBeckConst * N`, then some `p ∈ P` satisfies
`2 * bipartiteBeckConst * N ≤ (incidentSpannedLines ℝ (insert p Q) p).card`. -/
theorem exists_card_incidentSpannedLines_ge_two_mul_bipartiteBeck
    [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (P Q : Finset (EuclideanSpace ℝ (Fin 2))) {N : ℕ}
    (hN : 1 ≤ N) (hdisj : Disjoint P Q) (hP : N ≤ P.card) (hQ : N ≤ Q.card)
    (hcol : ∀ T ⊆ Q, Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) →
      (T.card : ℝ) ≤ 2 * bipartiteBeckConst * (N : ℝ)) :
    ∃ p ∈ P, 2 * bipartiteBeckConst * (N : ℝ) ≤
      ((incidentSpannedLines ℝ (insert p Q) p).card : ℝ) := by
  let : ∀ ℓ : AffineSubspace ℝ E2, DecidablePred (· ∈ ℓ) := fun _ ↦ Classical.decPred _
  let : DecidableEq (AffineSubspace ℝ E2) := Classical.decEq _
  have hc₀_eq : 2 * bipartiteBeckConst * (N : ℝ) = (N : ℝ) / 2 ^ 18 := by
    rw [bipartiteBeckConst_def]; ring
  obtain ⟨P', hP'P, hP'_card⟩ := Finset.exists_subset_card_eq hP
  obtain ⟨Q', hQ'Q, hQ'_card⟩ := Finset.exists_subset_card_eq hQ
  have hdisj' : Disjoint P' Q' := hdisj.mono hP'P hQ'Q
  obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp (by omega : 0 < Q'.card)
  have h1_le_cN : 1 ≤ (N : ℝ) / 2 ^ 18 := by
    rw [← hc₀_eq]
    simpa using hcol {q₀} (Finset.singleton_subset_iff.mpr (hQ'Q hq₀))
      (by simpa using collinear_singleton ℝ q₀)
  have hN_large : 2 ^ 18 ≤ N := by exact_mod_cast (show (2 : ℝ) ^ 18 ≤ (N : ℝ) by linarith)
  have hcol_line : ∀ ℓ : AffineSubspace ℝ E2,
      Module.finrank ℝ ℓ.direction = 1 → ((Q'.filter (· ∈ ℓ)).card : ℝ) ≤ (N : ℝ) / 2 ^ 18 :=
    fun ℓ hℓ ↦ by
      have : FiniteDimensional ℝ ℓ.direction := Module.finite_of_finrank_pos (by omega)
      have hvec : vectorSpan ℝ ((Q'.filter (· ∈ ℓ) : Finset E2) : Set E2) ≤ ℓ.direction := by
        rw [← direction_affineSpan]
        exact direction_le (affineSpan_le.mpr fun _ hx ↦ (Finset.mem_filter.mp hx).2)
      exact hc₀_eq ▸ hcol _ ((Finset.filter_subset _ _).trans hQ'Q)
        (collinear_iff_finrank_le_one.mpr ((Submodule.finrank_mono hvec).trans hℓ.le))
  let S := P' ∪ Q'; set K : ℕ := 2 ^ 17
  let goodPairs := (P' ×ˢ Q').filter fun pq ↦ (S.filter (· ∈ line[ℝ, pq.1, pq.2])).card < K
  let badPairs := (P' ×ˢ Q').filter fun pq ↦ K ≤ (S.filter (· ∈ line[ℝ, pq.1, pq.2])).card
  have hpart_card : goodPairs.card + badPairs.card = N ^ 2 := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := P' ×ˢ Q')
      (fun pq ↦ (S.filter (· ∈ line[ℝ, pq.1, pq.2])).card < K)
    have hbad_eq : badPairs =
        (P' ×ˢ Q').filter (fun pq ↦ ¬ (S.filter (· ∈ line[ℝ, pq.1, pq.2])).card < K) := by
      ext pq; simp [badPairs]
    rw [hbad_eq, hsplit, Finset.card_product, hP'_card, hQ'_card, sq]
  have hbad_real : (badPairs.card : ℝ) ≤ (N : ℝ) ^ 2 / 2 :=
    card_badPairs_bipartiteBeck_le hN_large hdisj' hP'_card hQ'_card hcol_line
  have hpart_real : (goodPairs.card : ℝ) + (badPairs.card : ℝ) = (N : ℝ) ^ 2 := by
    exact_mod_cast hpart_card
  let goodFiber : E2 → Finset E2 :=
    fun p ↦ Q'.filter fun q ↦ (S.filter (· ∈ line[ℝ, p, q])).card < K
  have hgood_sum : (goodPairs.card : ℝ) = ∑ p ∈ P', ((goodFiber p).card : ℝ) := by
    exact_mod_cast (show goodPairs.card = ∑ p ∈ P', (goodFiber p).card by
      rw [Finset.card_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm)
  have hex_p : ∃ p ∈ P', (N : ℝ) / 2 ≤ ((goodFiber p).card : ℝ) := by
    by_contra hall; push Not at hall
    have hsum_lt := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) hall
    rw [← hgood_sum, Finset.sum_const, hP'_card, nsmul_eq_mul] at hsum_lt; nlinarith
  obtain ⟨p, hpP', hp_good⟩ := hex_p; set Qp := goodFiber p
  have hQp_le_mul : Qp.card ≤ (incidentSpannedLines ℝ (insert p Q') p).card * K := by
    have hcov :
        Qp ⊆ (incidentSpannedLines ℝ (insert p Q') p).biUnion fun ℓ ↦ Qp.filter (· ∈ ℓ) :=
      fun q hq ↦ by
        have hqQ' := (Finset.mem_filter.mp hq).1
        exact Finset.mem_biUnion.mpr ⟨line[ℝ, p, q], mem_incidentSpannedLines_insert_self_iff.mpr
          ⟨q, hqQ', fun h ↦ Finset.disjoint_left.mp hdisj' hpP' (h ▸ hqQ'), rfl⟩,
          Finset.mem_filter.mpr ⟨hq, right_mem_affineSpan_pair ℝ p q⟩⟩
    refine (Finset.card_le_card hcov).trans <| Finset.card_biUnion_le.trans ?_
    rw [← smul_eq_mul, ← Finset.sum_const]; refine Finset.sum_le_sum fun ℓ hℓ_mem ↦ ?_
    rcases (Qp.filter (· ∈ ℓ)).eq_empty_or_nonempty with hemp | ⟨q₁, hq₁⟩
    · rw [hemp, Finset.card_empty]; exact Nat.zero_le K
    · obtain ⟨hq₁_Qp, hq₁_ℓ⟩ := Finset.mem_filter.mp hq₁
      obtain ⟨hq₁_Q', hq₁_K⟩ := Finset.mem_filter.mp hq₁_Qp
      have hpq₁ : p ≠ q₁ := fun h ↦ Finset.disjoint_left.mp hdisj' hpP' (h ▸ hq₁_Q')
      have hℓ_aff : ℓ.IsAffineLine :=
        isAffineLine_of_mem_spannedLines (mem_incidentSpannedLines_iff.mp hℓ_mem).1
      have hline_eq := (isAffineLine_affineSpan_pair hpq₁).eq_of_mem hℓ_aff hpq₁
        (left_mem_affineSpan_pair ℝ p q₁) (right_mem_affineSpan_pair ℝ p q₁)
        (mem_incidentSpannedLines_iff.mp hℓ_mem).2 hq₁_ℓ
      refine (Finset.card_le_card fun _ hx ↦ ?_).trans hq₁_K.le
      obtain ⟨hx_Qp, hx_ℓ⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_filter.mp hx_Qp).1, hline_eq ▸ hx_ℓ⟩
  have hQp_real :
      (Qp.card : ℝ) ≤ ((incidentSpannedLines ℝ (insert p Q') p).card : ℝ) * (2 : ℝ) ^ 17 := by
    rw [← show (K : ℝ) = (2 : ℝ) ^ 17 by norm_num [K]]; exact_mod_cast hQp_le_mul
  have hmono : ((incidentSpannedLines ℝ (insert p Q') p).card : ℝ) ≤
      ((incidentSpannedLines ℝ (insert p Q) p).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (incidentSpannedLines_insert_self_mono p hQ'Q)
  exact ⟨p, hP'P hpP', by rw [hc₀_eq]; linarith⟩

/-- **Bipartite Beck Theorem for Incident Spanned Lines**: if `P, Q ⊆ EuclideanSpace ℝ (Fin 2)`
are disjoint finite sets of size at least `N ≥ 1` and every collinear subset of `Q` has
cardinality at most `bipartiteBeckConst * N`, then some point `p ∈ P` determines at least
`bipartiteBeckConst * N` lines in `incidentSpannedLines ℝ (insert p Q) p`. -/
theorem exists_card_incidentSpannedLines_ge_bipartiteBeck
    [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (P Q : Finset (EuclideanSpace ℝ (Fin 2))) {N : ℕ} (hN : 1 ≤ N)
    (hdisj : Disjoint P Q) (hP : N ≤ P.card) (hQ : N ≤ Q.card)
    (hcol : ∀ T ⊆ Q, Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) →
      (T.card : ℝ) ≤ bipartiteBeckConst * (N : ℝ)) :
    ∃ p ∈ P, bipartiteBeckConst * (N : ℝ) ≤
      ((incidentSpannedLines ℝ (insert p Q) p).card : ℝ) := by
  have hcN_nn : 0 ≤ bipartiteBeckConst * (N : ℝ) :=
    mul_nonneg bipartiteBeckConst_pos.le (Nat.cast_nonneg N)
  obtain ⟨p, hp, hge⟩ := exists_card_incidentSpannedLines_ge_two_mul_bipartiteBeck
    P Q hN hdisj hP hQ fun T hT hTc ↦ (hcol T hT hTc).trans (by linarith)
  exact ⟨p, hp, le_trans (by linarith) hge⟩

/-- **Beck's Two-Extremes Dichotomy Theorem**: for every finite point set
`S ⊆ EuclideanSpace ℝ (Fin 2)`, either some affine line `ℓ` contains at least `beckConst * S.card`
points of `S`, or some `p ∈ S` spans at least `beckConst * S.card` lines in
`incidentSpannedLines ℝ S p`. -/
theorem exists_line_or_incidentSpannedLines_ge_beck (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    (∃ ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)), Module.finrank ℝ ℓ.direction = 1 ∧
      beckConst * (S.card : ℝ) ≤ (pointLineIncidences S {ℓ} : ℝ)) ∨
    (∃ p ∈ S, beckConst * (S.card : ℝ) ≤ ((incidentSpannedLines ℝ S p).card : ℝ)) := by
  classical
  let e₀ : E2 := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrFun (congrArg WithLp.ofLp h) 0
  rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact Or.inl ⟨innerEqLine e₀ 0, finrank_direction_innerEqLine he₀ 0, by simp⟩
  · by_cases hsmall : beckConst * (S.card : ℝ) ≤ 1
    · refine Or.inl ⟨innerEqLine e₀ ⟪e₀, p₀⟫, finrank_direction_innerEqLine he₀ _,
        hsmall.trans ?_⟩
      exact_mod_cast (show 1 ≤ pointLineIncidences S {innerEqLine e₀ ⟪e₀, p₀⟫} by
        rw [pointLineIncidences_singleton_right]
        exact Finset.card_pos.mpr
          ⟨p₀, Finset.mem_filter.mpr ⟨hp₀, (mem_innerEqLine_iff _ _ _).mpr rfl⟩⟩)
    · push Not at hsmall
      by_cases hline : ∃ ℓ : AffineSubspace ℝ E2, Module.finrank ℝ ℓ.direction = 1 ∧
          beckConst * (S.card : ℝ) ≤ (pointLineIncidences S {ℓ} : ℝ)
      · exact Or.inl hline
      · push Not at hline
        have hScard_ge2 : 2 ≤ S.card := by
          exact_mod_cast (show (2 : ℝ) ≤ S.card by
            rw [beckConst_def, bipartiteBeckConst_def] at hsmall; linarith)
        set N := S.card / 2
        have hbeck_le_bip : beckConst * (S.card : ℝ) ≤ bipartiteBeckConst * (N : ℝ) := by
          rw [beckConst_def]
          nlinarith [bipartiteBeckConst_pos,
            show (S.card : ℝ) ≤ 3 * N by exact_mod_cast (by omega)]
        have hcol_S : ∀ T ⊆ S, Collinear ℝ (T : Set E2) →
            (T.card : ℝ) ≤ bipartiteBeckConst * (N : ℝ) := by
          intro T hTS hcol
          rcases le_or_gt T.card 1 with hle1 | hgt1
          · exact ((Nat.cast_le (α := ℝ)).mpr hle1).trans
              (by simpa using hsmall.le.trans hbeck_le_bip)
          · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt1
            have hT_le : T.card ≤ pointLineIncidences S {line[ℝ, a, b]} := by
              rw [pointLineIncidences_singleton_right]
              exact Finset.card_le_card fun r hr ↦
                Finset.mem_filter.mpr ⟨hTS hr, hcol.mem_affineSpan_of_mem_of_ne ha hb hr hab⟩
            have hline_ab := hline line[ℝ, a, b]
              (isAffineLine_affineSpan_pair hab).finrank_direction_eq_one
            exact (by exact_mod_cast hT_le : (T.card : ℝ) ≤ _).trans
              (hline_ab.le.trans hbeck_le_bip)
        obtain ⟨P, hPS, hP_card⟩ := Finset.exists_subset_card_eq (by omega : N ≤ S.card)
        obtain ⟨Q, hQ_sdiff, hQ_card⟩ := Finset.exists_subset_card_eq
          (show N ≤ (S \ P).card by rw [Finset.card_sdiff_of_subset hPS, hP_card]; omega)
        have hQS : Q ⊆ S := hQ_sdiff.trans Finset.sdiff_subset
        obtain ⟨p, hpP, hp_ge⟩ := exists_card_incidentSpannedLines_ge_bipartiteBeck P Q (by omega)
          (Finset.disjoint_left.mpr fun _ hxP hxQ ↦ (Finset.mem_sdiff.mp (hQ_sdiff hxQ)).2 hxP)
          hP_card.ge hQ_card.ge fun T hTQ hTc ↦ hcol_S T (hTQ.trans hQS) hTc
        have hmono : ((incidentSpannedLines ℝ (insert p Q) p).card : ℝ) ≤
            ((incidentSpannedLines ℝ S p).card : ℝ) := by
          exact_mod_cast Finset.card_le_card
            (incidentSpannedLines_mono (Finset.insert_subset_iff.mpr ⟨hPS hpP, hQS⟩))
        exact Or.inr ⟨p, hPS hpP, hbeck_le_bip.trans (hp_ge.trans hmono)⟩

end Beck

/-! ### 5. Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: the three vertices `{0, e₀, e₁}` of the
standard right triangle have `P.card = 3`, satisfy `lowMultiplicityLinePairs ℝ 3 P = 6`, and
every pair of distinct points spans a line of multiplicity `2`. -/
private theorem exists_lowMultiplicityLinePairs_triangle_witness :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = 3 ∧ lowMultiplicityLinePairs ℝ 3 P = 6 ∧
        ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
          pointLineIncidences P {affineSpan ℝ ({p, q} : Set _)} = 2 := by
  classical
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have h10 : ⟪e₁, e₀⟫ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have h11 : ⟪e₁, e₁⟫ = 1 := by simp [e₁]
  have h0e₀ : (0 : EuclideanSpace ℝ (Fin 2)) ≠ e₀ := fun h ↦ by
    simpa [e₀] using congrFun (congrArg WithLp.ofLp h.symm) 0
  have h0e₁ : (0 : EuclideanSpace ℝ (Fin 2)) ≠ e₁ := fun h ↦ by
    simpa [e₁] using congrFun (congrArg WithLp.ofLp h.symm) 1
  have he₀e₁ : e₀ ≠ e₁ := fun h ↦ by
    simpa [e₀, e₁] using congrFun (congrArg WithLp.ofLp h) 0
  let P : Finset (EuclideanSpace ℝ (Fin 2)) := {0, e₀, e₁}
  have hP_card : P.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h0e₀, h0e₁]), Finset.card_pair he₀e₁]
  have hall_two : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      pointLineIncidences P {affineSpan ℝ ({p, q} : Set _)} = 2 := by
    intro p hp q hq hpq
    set ℓ := affineSpan ℝ ({p, q} : Set _)
    have hℓ_sp : ℓ ∈ spannedLines ℝ P := mem_spannedLines_iff.mpr ⟨p, hp, q, hq, hpq, rfl⟩
    have hge2 : 2 ≤ pointLineIncidences P {ℓ} := by
      rw [pointLineIncidences_singleton_right]
      have hsub : ({p, q} : Finset _) ⊆ P.filter fun x ↦ x ∈ ℓ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_filter.mpr ⟨hp, subset_affineSpan ℝ _ (by simp)⟩
        · rw [Finset.mem_singleton.mp hx']
          exact Finset.mem_filter.mpr ⟨hq, subset_affineSpan ℝ _ (by simp)⟩
      exact (Finset.card_pair hpq).symm.le.trans (Finset.card_le_card hsub)
    have hle3 : pointLineIncidences P {ℓ} ≤ 3 := by
      rw [pointLineIncidences_singleton_right, ← hP_card]; exact Finset.card_filter_le _ _
    by_contra hne2
    have heq3 : (P.filter fun x ↦ x ∈ ℓ).card = P.card := by
      rw [← pointLineIncidences_singleton_right, hP_card]; omega
    have hsub_eq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ P) heq3.ge
    have hmem : ∀ x ∈ P, x ∈ ℓ := fun x hx ↦ (Finset.mem_filter.mp (hsub_eq ▸ hx)).2
    have hℓ_eq := (isAffineLine_of_mem_spannedLines hℓ_sp).eq_affineSpan_pair h0e₀
      (hmem 0 (by simp [P])) (hmem e₀ (by simp [P]))
    have he₁_mem : e₁ ∈ affineSpan ℝ ({(0 : EuclideanSpace ℝ (Fin 2)), e₀} : Set _) :=
      hℓ_eq ▸ hmem e₁ (by simp [P])
    have hvsub : e₁ -ᵥ (0 : EuclideanSpace ℝ (Fin 2)) ∈
        (affineSpan ℝ ({(0 : EuclideanSpace ℝ (Fin 2)), e₀} : Set _)).direction :=
      vsub_mem_direction he₁_mem (subset_affineSpan ℝ _ (by simp))
    change e₁ - 0 ∈
      (affineSpan ℝ ({(0 : EuclideanSpace ℝ (Fin 2)), e₀} : Set _)).direction at hvsub
    rw [sub_zero, direction_affineSpan, vectorSpan_pair_rev, vsub_eq_sub, sub_zero,
      Submodule.mem_span_singleton] at hvsub
    obtain ⟨c, hc⟩ := hvsub
    have hinner := congrArg (⟪e₁, ·⟫) hc
    rw [inner_smul_right, h10, h11, mul_zero] at hinner; norm_num at hinner
  have hlow : lowMultiplicityLinePairs ℝ 3 P = 6 := by
    rw [lowMultiplicityLinePairs_def]
    have hfilt : (P.offDiag.filter fun pq ↦
        pointLineIncidences P {affineSpan ℝ ({pq.1, pq.2} : Set _)} < 3) = P.offDiag := by
      rw [Finset.filter_eq_self]
      intro pq hpq
      obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpq
      rw [hall_two pq.1 hp pq.2 hq hne]; decide
    rw [hfilt, card_offDiag_eq_mul_pred, hP_card]
  exact ⟨P, hP_card, hlow, hall_two⟩

/-- Hypothesis-sharpness witness for Beck's theorem: for every `n ≥ 2`, there exist an `n`-element
collinear point set `P ⊆ EuclideanSpace ℝ (Fin 2)` and a single line `ℓ₀` containing every line
spanned by distinct points of `P`, showing that the rich-line branch in Beck's theorem cannot be
omitted. -/
private theorem exists_collinear_beck_sharpness_witness {n : ℕ} (hn : 2 ≤ n) :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 2)))
      (ℓ₀ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))),
      P.card = n ∧ Module.finrank ℝ ℓ₀.direction = 1 ∧
        (∃ p ∈ P, ∃ q ∈ P, p ≠ q) ∧
        ∀ p ∈ P, ∀ q ∈ P, p ≠ q → affineSpan ℝ ({p, q} : Set _) = ℓ₀ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have h00 : ⟪e₀, e₀⟫ = 1 := by simp [e₀]
  have he₁ : e₁ ≠ 0 := fun h ↦ by simpa [e₁] using congrFun (congrArg WithLp.ofLp h) 1
  have hinj : Function.Injective fun k : ℕ ↦ (k : ℝ) • e₀ := fun a b hab ↦ by
    have hinner := congrArg (⟪e₀, ·⟫) hab
    rw [inner_smul_right, inner_smul_right, h00, mul_one, mul_one] at hinner
    exact Nat.cast_injective hinner
  let P : Finset (EuclideanSpace ℝ (Fin 2)) :=
    (Finset.range n).map ⟨fun k : ℕ ↦ (k : ℝ) • e₀, hinj⟩
  let ℓ₀ := innerEqLine e₁ 0
  have hP_mem_ℓ₀ : ∀ p ∈ P, p ∈ ℓ₀ := by
    intro p hp; rcases Finset.mem_map.mp hp with ⟨k, _, rfl⟩
    change ⟪e₁, (k : ℝ) • e₀⟫ = 0; rw [inner_smul_right]
    simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have h0P : (0 : EuclideanSpace ℝ (Fin 2)) ∈ P :=
    Finset.mem_map.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
  have h1P : e₀ ∈ P :=
    Finset.mem_map.mpr ⟨1, Finset.mem_range.mpr (by omega), by simp⟩
  have h01 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ e₀ := fun h ↦ by
    simpa [e₀] using congrFun (congrArg WithLp.ofLp h.symm) 0
  refine ⟨P, ℓ₀, by rw [Finset.card_map, Finset.card_range],
    finrank_direction_innerEqLine he₁ 0, ⟨0, h0P, e₀, h1P, h01⟩, ?_⟩
  intro p hp q hq hpq
  exact eq_of_mem_of_finrank_direction_eq_one
    (isAffineLine_affineSpan_pair hpq).finrank_direction_eq_one
    (finrank_direction_innerEqLine he₁ 0) hpq
    (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
    (hP_mem_ℓ₀ p hp) (hP_mem_ℓ₀ q hq)

end Witnesses

end AffineSubspace
