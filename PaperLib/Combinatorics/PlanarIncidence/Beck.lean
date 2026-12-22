module

public import PaperLib.Combinatorics.PlanarIncidence.BeckExt
public import PaperLib.Combinatorics.PlanarIncidence.RichLines

/-!
# Beck's Theorem in the Euclidean Plane (`planarPencilLines` & Slope Formulations)

Specializes the incident-spanned-line bipartite Beck and two-extremes dichotomy theorems from
`PaperLib.Combinatorics.PlanarIncidence.BeckExt` (`AffineSubspace.bipartiteBeckConst`,
`AffineSubspace.beckConst`, `AffineSubspace.exists_card_incidentSpannedLines_ge_bipartiteBeck`,
`AffineSubspace.exists_line_or_incidentSpannedLines_ge_beck`) to Euclidean point pencils
`AffineSubspace.planarPencilLines` and division-guarded non-vertical slopes via
`PaperLib.Combinatorics.PlanarIncidence.RichLines` under standard Lean axioms, and provides a
collinear sharpness witness.

## Main declarations

- **Bipartite Beck theorems**: `AffineSubspace.exists_card_planarPencilLines_ge_bipartiteBeck`,
  `AffineSubspace.exists_card_slopes_ge_bipartiteBeck`.
- **Beck's two-extremes dichotomy**: `AffineSubspace.exists_line_or_planarPencilLines_ge_beck`.
- **Sharpness witness**: `AffineSubspace.exists_collinear_counterexample_bipartiteBeck`.

## References

* Oliver Roche-Newton, *A lower bound for the number of pinned angles determined by a Cartesian
  product set*, arXiv:2406.06206 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace AffineSubspace

open scoped RealInnerProductSpace

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-! ### 1. Bipartite Beck and Two-Extremes Dichotomy Theorems -/

section BeckTheorems

/-- **Bipartite Beck Theorem for Point Pencils**: if `P, Q ⊆ EuclideanSpace ℝ (Fin 2)` are
disjoint finite sets of size at least `N ≥ 1` and every collinear subset of `Q` has cardinality at
most `bipartiteBeckConst * N`, then some point `p ∈ P` spans at least `bipartiteBeckConst * N`
distinct affine lines with `Q`. -/
theorem exists_card_planarPencilLines_ge_bipartiteBeck
    (P Q : Finset (EuclideanSpace ℝ (Fin 2))) {N : ℕ} (hN : 1 ≤ N)
    (hdisj : Disjoint P Q) (hP : N ≤ P.card) (hQ : N ≤ Q.card)
    (hcol : ∀ T ⊆ Q, Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) →
      (T.card : ℝ) ≤ bipartiteBeckConst * (N : ℝ)) :
    ∃ p ∈ P, bipartiteBeckConst * (N : ℝ) ≤ ((planarPencilLines p Q).card : ℝ) := by
  classical
  obtain ⟨p, hp, hge⟩ :=
    exists_card_incidentSpannedLines_ge_bipartiteBeck P Q hN hdisj hP hQ hcol
  exact ⟨p, hp, by rwa [planarPencilLines_eq_incidentSpannedLines]⟩

/-- **Bipartite Beck Theorem for Non-Vertical Slopes**: under the same hypotheses as
`exists_card_planarPencilLines_ge_bipartiteBeck`, some point `p ∈ P` determines at least
`bipartiteBeckConst * N` distinct guarded non-vertical slopes `(p 1 - q 1) / (p 0 - q 0)` with
points `q ∈ Q` satisfying `p 0 ≠ q 0`. -/
theorem exists_card_slopes_ge_bipartiteBeck
    (P Q : Finset (EuclideanSpace ℝ (Fin 2))) {N : ℕ} (hN : 1 ≤ N)
    (hdisj : Disjoint P Q) (hP : N ≤ P.card) (hQ : N ≤ Q.card)
    (hcol : ∀ T ⊆ Q, Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) →
      (T.card : ℝ) ≤ bipartiteBeckConst * (N : ℝ)) :
    ∃ p ∈ P, bipartiteBeckConst * (N : ℝ) ≤
      (((Q.filter fun q ↦ p 0 ≠ q 0).image fun q ↦ (p 1 - q 1) / (p 0 - q 0)).card : ℝ) := by
  classical
  obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
  have h1_le : 1 ≤ bipartiteBeckConst * (N : ℝ) := by
    simpa using hcol {q₀} (Finset.singleton_subset_iff.mpr hq₀)
      (by simpa using collinear_singleton ℝ q₀)
  obtain ⟨p, hp, hge⟩ := exists_card_incidentSpannedLines_ge_two_mul_bipartiteBeck
    P Q hN hdisj hP hQ fun T hT hTc ↦ (hcol T hT hTc).trans (by linarith)
  rw [← planarPencilLines_eq_incidentSpannedLines] at hge
  exact ⟨p, hp, by linarith [(show ((planarPencilLines p Q).card : ℝ) ≤
    (((Q.filter fun q ↦ p 0 ≠ q 0).image fun q ↦ (p 1 - q 1) / (p 0 - q 0)).card : ℝ) + 1 by
      exact_mod_cast card_planarPencilLines_le_card_slopes_add_one p Q)]⟩

/-- **Beck's Two-Extremes Dichotomy Theorem**: for every finite point set
`S ⊆ EuclideanSpace ℝ (Fin 2)`, either some affine line `ℓ` contains at least `beckConst * S.card`
points of `S`, or some `p ∈ S` spans at least `beckConst * S.card` lines in
`planarPencilLines p S`. -/
theorem exists_line_or_planarPencilLines_ge_beck (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    (∃ ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)), Module.finrank ℝ ℓ.direction = 1 ∧
      beckConst * (S.card : ℝ) ≤ (pointLineIncidences S {ℓ} : ℝ)) ∨
    (∃ p ∈ S, beckConst * (S.card : ℝ) ≤ ((planarPencilLines p S).card : ℝ)) := by
  classical
  rcases exists_line_or_incidentSpannedLines_ge_beck S with hline | ⟨p, hp, hge⟩
  · exact Or.inl hline
  · exact Or.inr ⟨p, hp, by rwa [planarPencilLines_eq_incidentSpannedLines_of_mem hp]⟩

end BeckTheorems

/-! ### 2. Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

private lemma disjoint_and_card_image_range_Ico {emb : ℕ → E2} (hemb : Function.Injective emb)
    (N : ℕ) : Disjoint ((Finset.range N).image emb) ((Finset.Ico N (2 * N)).image emb) ∧
      ((Finset.range N).image emb).card = N ∧ ((Finset.Ico N (2 * N)).image emb).card = N := by
  refine ⟨Finset.disjoint_left.mpr fun _ hxP hxQ ↦ ?_,
    by rw [Finset.card_image_of_injective _ hemb, Finset.card_range],
    by rw [Finset.card_image_of_injective _ hemb, Nat.card_Ico]; omega⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxP; obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp hxQ
  have := hemb heq; have := Finset.mem_range.mp ha; have := (Finset.mem_Ico.mp hb).1; omega

private noncomputable def parabolaPt (x : ℝ) : E2 :=
  EuclideanSpace.single 0 x + EuclideanSpace.single 1 (x ^ 2)

private lemma parabolaPt_injective : Function.Injective parabolaPt := fun _ _ h ↦ by
  simpa [parabolaPt] using congrArg (· 0) h

private lemma card_collinear_parabola_le_two {T : Finset E2} (hpar : ∀ p ∈ T, p 1 = (p 0) ^ 2)
    (hcol : Collinear ℝ (T : Set E2)) : T.card ≤ 2 := by
  by_contra hgt; push Not at hgt
  obtain ⟨p₁, hp₁, p₂, hp₂, hp₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
  obtain ⟨p₃, hp₃_mem⟩ := Finset.card_pos.mp (show 0 < ((T.erase p₁).erase p₂).card by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hp₁₂.symm, hp₂⟩),
      Finset.card_erase_of_mem hp₁]; omega)
  have hp₃ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp₃_mem)
  have hx_ne : ∀ {a b : E2}, a ∈ T → b ∈ T → a ≠ b → a 0 ≠ b 0 := fun ha hb hab heq ↦ hab <| by
    ext i; fin_cases i
    · simpa [Fin.zero_eta] using heq
    · simp only [Fin.mk_one, Fin.isValue]; rw [hpar _ ha, hpar _ hb, heq]
  have hvsub : p₃ -ᵥ p₁ ∈ vectorSpan ℝ ({p₁, p₂} : Set E2) := by
    rw [← direction_affineSpan]
    exact vsub_mem_direction (hcol.mem_affineSpan_of_mem_of_ne hp₁ hp₂ hp₃ hp₁₂)
      (left_mem_affineSpan_pair ℝ p₁ p₂)
  rw [vectorSpan_pair, Submodule.mem_span_singleton] at hvsub; obtain ⟨r, hr⟩ := hvsub
  have hr0 : r * (p₁ 0 - p₂ 0) = p₃ 0 - p₁ 0 := congrArg (· 0) hr
  have hr1 : r * (p₁ 1 - p₂ 1) = p₃ 1 - p₁ 1 := congrArg (· 1) hr
  rw [hpar _ hp₁, hpar _ hp₂, hpar _ hp₃] at hr1
  exact mul_ne_zero (sub_ne_zero.mpr (hx_ne hp₃ hp₁
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp₃_mem))))
    (sub_ne_zero.mpr (hx_ne hp₃ hp₂ (Finset.ne_of_mem_erase hp₃_mem)))
    (by linear_combination (p₁ 0 + p₂ 0) * hr0 - hr1)

/-- **Parabola non-vacuity witness for Bipartite Beck**: disjoint sets `P, Q` of size `N ≥ 1` on
`{(x, x^2)}` satisfy the anti-collinearity hypothesis of Bipartite Beck and realize at least
`2 ≤ bipartiteBeckConst * N` distinct guarded slopes from some `p ∈ P`. -/
private theorem exists_parabola_bipartiteBeck_witness :
    ∃ (P Q : Finset (EuclideanSpace ℝ (Fin 2))) (N : ℕ),
      1 ≤ N ∧ Disjoint P Q ∧ P.card = N ∧ Q.card = N ∧ (∀ p ∈ P ∪ Q, p 1 = (p 0) ^ 2) ∧
      (∀ T ⊆ Q, Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) →
        (T.card : ℝ) ≤ bipartiteBeckConst * (N : ℝ)) ∧
      (∃ p ∈ P, 2 ≤
        (((Q.filter fun q ↦ p 0 ≠ q 0).image fun q ↦ (p 1 - q 1) / (p 0 - q 0)).card : ℝ)) := by
  let N : ℕ := 2 ^ 20
  have hN : 1 ≤ N := by decide
  have h2_eq : bipartiteBeckConst * (N : ℝ) = 2 := by
    rw [bipartiteBeckConst_def, show (N : ℝ) = 2 ^ 20 by norm_num]; norm_num
  let emb : ℕ → E2 := fun k ↦ parabolaPt (k : ℝ)
  obtain ⟨hdisj, hP_card, hQ_card⟩ :=
    disjoint_and_card_image_range_Ico (parabolaPt_injective.comp Nat.cast_injective) N
  let P := (Finset.range N).image emb; let Q := (Finset.Ico N (2 * N)).image emb
  have hpar : ∀ p ∈ P ∪ Q, p 1 = (p 0) ^ 2 := fun p hp ↦ by
    rcases Finset.mem_union.mp hp with hp' | hp' <;>
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp'; simp [emb, parabolaPt]
  have hcol_Q :
      ∀ T ⊆ Q, Collinear ℝ (T : Set E2) → (T.card : ℝ) ≤ bipartiteBeckConst * (N : ℝ) :=
    fun T hTQ hcol ↦ h2_eq ▸ by
      exact_mod_cast card_collinear_parabola_le_two
        (fun p hp ↦ hpar p (Finset.mem_union_right _ (hTQ hp))) hcol
  obtain ⟨p, hpP, hp_slopes⟩ :=
    exists_card_slopes_ge_bipartiteBeck P Q hN hdisj hP_card.ge hQ_card.ge hcol_Q
  exact ⟨P, Q, N, hN, hdisj, hP_card, hQ_card, hpar, hcol_Q, ⟨p, hpP, h2_eq ▸ hp_slopes⟩⟩

/-- **Necessity of the collinearity bound in Bipartite Beck**: for every `N ≥ 1`, disjoint sets
`P, Q` of size `N` on a horizontal line span only `1` affine line and `1` guarded slope from any
`p ∈ P`. -/
theorem exists_collinear_counterexample_bipartiteBeck {N : ℕ} (hN : 1 ≤ N) :
    ∃ P Q : Finset (EuclideanSpace ℝ (Fin 2)), Disjoint P Q ∧ P.card = N ∧ Q.card = N ∧
      Collinear ℝ ((P ∪ Q : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (∀ p ∈ P, (planarPencilLines p Q).card = 1 ∧
        ((Q.filter fun q ↦ p 0 ≠ q 0).image fun q ↦ (p 1 - q 1) / (p 0 - q 0)).card = 1) := by
  let emb : ℕ → E2 := fun k ↦ EuclideanSpace.single 0 (k : ℝ)
  have hemb_inj : Function.Injective emb := fun a b h ↦
    Nat.cast_injective (by simpa [emb] using congrArg (· 0) h : (a : ℝ) = b)
  obtain ⟨hdisj, hP_card, hQ_card⟩ := disjoint_and_card_image_range_Ico hemb_inj N
  let P := (Finset.range N).image emb; let Q := (Finset.Ico N (2 * N)).image emb
  let e₁ : E2 := EuclideanSpace.single 1 (1 : ℝ)
  have he₁ : e₁ ≠ 0 := fun h ↦ by simpa [e₁] using congrFun (congrArg WithLp.ofLp h) 1
  let ℓ₀ := innerEqLine e₁ 0
  have hℓ₀_dim : Module.finrank ℝ ℓ₀.direction = 1 := finrank_direction_innerEqLine he₁ 0
  have hemb_mem : ∀ k : ℕ, emb k ∈ ℓ₀ := fun k ↦ by
    rw [mem_innerEqLine_iff, EuclideanSpace.inner_single_left]; simp [emb]
  let S₀ : Finset E2 := P ∪ Q
  have hPQ_mem : ∀ x ∈ S₀, x ∈ ℓ₀ := fun x hx ↦ by
    rcases Finset.mem_union.mp hx with hx' | hx' <;>
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx'; exact hemb_mem k
  have hvec : vectorSpan ℝ (S₀ : Set E2) ≤ ℓ₀.direction := by
    rw [← direction_affineSpan]; exact direction_le (affineSpan_le.mpr fun x hx ↦ hPQ_mem x hx)
  have : FiniteDimensional ℝ ℓ₀.direction := Module.finite_of_finrank_pos (by omega)
  have hcol_PQ : Collinear ℝ (S₀ : Set E2) :=
    collinear_iff_finrank_le_one.mpr ((Submodule.finrank_mono hvec).trans hℓ₀_dim.le)
  refine ⟨P, Q, hdisj, hP_card, hQ_card, hcol_PQ, fun p hpP ↦ ?_⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hpP
  have ha_lt : a < N := Finset.mem_range.mp ha
  have hN_mem : emb N ∈ Q := Finset.mem_image_of_mem emb (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
  have hsp_eq : planarPencilLines (emb a) Q = {ℓ₀} := by
    ext ℓ; rw [mem_planarPencilLines_iff, Finset.mem_singleton]
    refine ⟨fun ⟨q, hqQ, hqp, h⟩ ↦ h ▸ eq_of_mem_of_finrank_direction_eq_one
        (isAffineLine_affineSpan_pair hqp.symm).finrank_direction_eq_one hℓ₀_dim hqp.symm
        (left_mem_affineSpan_pair ℝ _ _) (right_mem_affineSpan_pair ℝ _ _)
        (hemb_mem a) (hPQ_mem q (Finset.mem_union_right _ hqQ)), fun h ↦ ?_⟩
    have hne : emb N ≠ emb a := fun heq ↦ by have := hemb_inj heq; omega
    exact ⟨emb N, hN_mem, hne, h ▸ eq_of_mem_of_finrank_direction_eq_one
      (isAffineLine_affineSpan_pair hne.symm).finrank_direction_eq_one hℓ₀_dim hne.symm
      (left_mem_affineSpan_pair ℝ _ _)
      (right_mem_affineSpan_pair ℝ _ _) (hemb_mem a) (hemb_mem N)⟩
  have hsl_eq : ((Q.filter fun q ↦ (emb a) 0 ≠ q 0).image
      fun q ↦ ((emb a) 1 - q 1) / ((emb a) 0 - q 0)) = {0} := by
    ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨q, ⟨hqQ, _⟩, hm⟩ ↦ ?_, fun hm ↦ ⟨emb N, ⟨hN_mem, fun h0 ↦ ha_lt.ne <|
        Nat.cast_injective (R := ℝ) <| by simpa [emb] using h0⟩, by simpa [emb] using hm.symm⟩⟩
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hqQ; simpa [emb] using hm.symm
  rw [hsp_eq, hsl_eq, Finset.card_singleton, Finset.card_singleton]; exact ⟨rfl, rfl⟩

end Witnesses

end AffineSubspace
