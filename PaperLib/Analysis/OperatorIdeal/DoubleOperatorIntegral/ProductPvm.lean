module

public import PaperLib.Analysis.OperatorIdeal.DoubleOperatorIntegral.CompactProductPvm

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Joint product projection-valued measure on standard Borel spaces

Given two commuting projection-valued measures `P : ProjValMeasure X H` and
`Q : ProjValMeasure Y H` on standard Borel spaces `X` and `Y` acting on a complex Hilbert space
`H`, this module constructs their unique joint product projection-valued measure
`TauCeti.ProjValMeasure.prodPVM P Q hcomm` on `X × Y` under standard Lean axioms.

## Construction and uniqueness

1. **Uniqueness on arbitrary product measurable spaces (`ext_of_proj_prod`)**: On any product
   measurable space `X × Y`, the measurable rectangles `A ×ˢ B` form a π-system generating the
   product σ-algebra (`generateFrom_prod`, `isPiSystem_prod`). Since each diagonal scalar measure
   `E.diag ξ` is finite with total mass `‖ξ‖ₑ ^ 2` and
   `(E.diag ξ B).toReal = ‖E.proj B hB ξ‖ ^ 2`,
   π-λ uniqueness of finite measures (`MeasureTheory.ext_of_generate_finite`) implies that two
   projection-valued measures agreeing on all measurable rectangles are equal.
2. **Standard Borel embedding into a compact interval**: Every standard Borel space `Ω` embeds
   measurably into the compact Hausdorff second-countable interval `[-π / 2, π / 2]` via
   `x ↦ arctan (embeddingReal Ω x)`. When `Ω` is nonempty, `MeasurableEmbedding.invFun` supplies a
   measurable left-inverse retract `[-π / 2, π / 2] → Ω`.
3. **Joint product measure (`prodPVM`)**: When both `X` and `Y` are nonempty, pushing `P` and `Q`
   forward to `[-π / 2, π / 2]`, forming `compactProdPVM`, and pushing forward along the product
   retract yields `prodPVM P Q hcomm` on `X × Y`. When `X` or `Y` is empty, `Set.univ = ∅` forces
   `id = P.proj Set.univ _ = P.proj ∅ _ = 0`, so `Subsingleton H` holds and the zero
   projection-valued measure furnishes `prodPVM P Q hcomm` with no `[Nonempty]` hypotheses.

## Main declarations

* `TauCeti.ProjValMeasure.ext_of_proj_prod`, `TauCeti.ProjValMeasure.ext_iff_proj_prod`:
  uniqueness of projection-valued measures on `X × Y` from measurable rectangles.
* `TauCeti.ProjValMeasure.prodPVM`: joint product projection-valued measure on `X × Y` for
  commuting projection-valued measures on standard Borel spaces.
* `TauCeti.ProjValMeasure.prodPVM_map_fst`, `TauCeti.ProjValMeasure.prodPVM_map_snd`,
  `TauCeti.ProjValMeasure.prodPVM_map_swap`, `TauCeti.ProjValMeasure.prodPVM_map_prodMap`:
  marginal, swap, and product-map functoriality of `prodPVM`.
* `TauCeti.ProjValMeasure.prodPVM_proj_prod`, `TauCeti.ProjValMeasure.prodPVM_diag_prod`,
  `TauCeti.ProjValMeasure.prodPVM_inner_proj_prod`: evaluation of projections, diagonal measures,
  and inner products on measurable rectangles `A ×ˢ B`.
* `TauCeti.ProjValMeasure.prodPVM_integral_prod`: integration of `f.prod g` against
  `prodPVM P Q hcomm` factors as `P.integral f * Q.integral g`.
* `TauCeti.ProjValMeasure.prodPVM_unique`, `TauCeti.ProjValMeasure.eq_prodPVM_iff`,
  `TauCeti.ProjValMeasure.prodPVM_eq_compactProdPVM`: rectangle uniqueness characterization and
  compatibility with `compactProdPVM`.
* `TauCeti.ProjValMeasure.exists_nontrivial_prodPVM_real`: non-degenerate witness on `ℝ × ℝ`
  acting on `EuclideanSpace ℂ (Fin 2)`.

## References

* Aleksei Aleksandrov, Vladimir Peller, *Analytic Schur multipliers*, arXiv:2506.15173 (2025)
  (source licensed under CC0 1.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ENNReal

namespace TauCeti.ProjValMeasure

/-! ## Rectangle uniqueness on arbitrary product measurable spaces -/

section RectangleUniqueness

variable {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Two projection-valued measures on an arbitrary product measurable space `X × Y` coincide if
they assign the same orthogonal projection to every measurable rectangle `A ×ˢ B`. Proved under
standard Lean axioms via π-λ uniqueness of finite Borel measures (`ext_of_generate_finite`) on
`generateFrom_prod`. -/
theorem ext_of_proj_prod {E₁ E₂ : ProjValMeasure (X × Y) H}
    (h : ∀ (A : Set X) (hA : MeasurableSet A) (B : Set Y) (hB : MeasurableSet B),
      E₁.proj (A ×ˢ B) (hA.prod hB) = E₂.proj (A ×ˢ B) (hA.prod hB)) :
    E₁ = E₂ := by
  refine ProjValMeasure.ext_of_diag fun ξ ↦ ?_
  refine MeasureTheory.ext_of_generate_finite
    (Set.image2 (· ×ˢ ·) {A : Set X | MeasurableSet A} {B : Set Y | MeasurableSet B})
    generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    have hfin₁ : E₁.diag ξ (A ×ˢ B) ≠ ⊤ := measure_ne_top _ _
    have hfin₂ : E₂.diag ξ (A ×ˢ B) ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hfin₁, ← ENNReal.ofReal_toReal hfin₂,
      ← E₁.norm_sq_proj_apply (A ×ˢ B) (hA.prod hB) ξ,
      ← E₂.norm_sq_proj_apply (A ×ˢ B) (hA.prod hB) ξ, h A hA B hB]
  · rw [E₁.diag_univ ξ, E₂.diag_univ ξ]

/-- Two projection-valued measures on `X × Y` are equal if and only if their projections agree on
all measurable rectangles `A ×ˢ B`. -/
theorem ext_iff_proj_prod {E₁ E₂ : ProjValMeasure (X × Y) H} :
    E₁ = E₂ ↔
      ∀ (A : Set X) (hA : MeasurableSet A) (B : Set Y) (hB : MeasurableSet B),
        E₁.proj (A ×ˢ B) (hA.prod hB) = E₂.proj (A ×ˢ B) (hA.prod hB) :=
  ⟨fun h _ _ _ _ ↦ h ▸ rfl, ext_of_proj_prod⟩

end RectangleUniqueness

/-! ## Private Borel embedding into `[-π / 2, π / 2]` and degenerate helpers -/

section BorelCompactEmbedding

private abbrev stdCompactInterval : Set ℝ :=
  Set.Icc (-(Real.pi / 2)) (Real.pi / 2)

private def stdToCompact (Ω : Type*) [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : Ω) :
    stdCompactInterval :=
  ⟨Real.arctan (MeasureTheory.embeddingReal Ω x),
    Set.Ioo_subset_Icc_self (Real.arctan_mem_Ioo _)⟩

private lemma measurableEmbedding_stdToCompact (Ω : Type*) [MeasurableSpace Ω]
    [StandardBorelSpace Ω] :
    MeasurableEmbedding (stdToCompact Ω) := by
  have harctan : MeasurableEmbedding Real.arctan :=
    Real.continuous_arctan.measurableEmbedding Real.arctan_injective
  have hcomp : MeasurableEmbedding ((Subtype.val : stdCompactInterval → ℝ) ∘ stdToCompact Ω) :=
    harctan.comp (MeasureTheory.measurableEmbedding_embeddingReal Ω)
  have hsub : MeasurableEmbedding (Subtype.val : stdCompactInterval → ℝ) :=
    MeasurableEmbedding.subtypeVal isClosed_Icc.measurableSet
  refine ⟨Function.Injective.of_comp hcomp.injective,
    hsub.measurable_comp_iff.mp hcomp.measurable, fun s hs ↦ ?_⟩
  rw [← hsub.measurableSet_image, ← Set.image_comp]
  exact hcomp.measurableSet_image.mpr hs

private def stdCompactRetract (Ω : Type*) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] : stdCompactInterval → Ω :=
  (measurableEmbedding_stdToCompact Ω).invFun

private lemma measurable_stdCompactRetract (Ω : Type*) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] :
    Measurable (stdCompactRetract Ω) :=
  (measurableEmbedding_stdToCompact Ω).measurable_invFun

private lemma leftInverse_stdCompactRetract (Ω : Type*) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] :
    Function.LeftInverse (stdCompactRetract Ω) (stdToCompact Ω) :=
  (measurableEmbedding_stdToCompact Ω).leftInverse_invFun

private lemma map_congr_fun {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : ProjValMeasure X H) {f₁ f₂ : X → Y} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (h : ∀ x, f₁ x = f₂ x) :
    P.map f₁ hf₁ = P.map f₂ hf₂ := by
  refine ProjValMeasure.ext fun B hB ↦ ?_
  simp only [map_proj]
  exact P.proj_congr (by ext x; simp [h x]) _ _

private lemma subsingleton_of_isEmpty {Ω H : Type*} [MeasurableSpace Ω] [IsEmpty Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : ProjValMeasure Ω H) :
    Subsingleton H := by
  refine ⟨fun u v ↦ ?_⟩
  have huniv : (Set.univ : Set Ω) = ∅ := Set.univ_eq_empty_iff.mpr ‹IsEmpty Ω›
  have hid0 : ContinuousLinearMap.id ℂ H = 0 := by
    rw [← P.proj_univ, P.proj_congr huniv MeasurableSet.univ MeasurableSet.empty, P.proj_empty]
  have hu : u = 0 := by simpa using DFunLike.congr_fun hid0 u
  have hv : v = 0 := by simpa using DFunLike.congr_fun hid0 v
  exact hu.trans hv.symm

private def zeroPVM (Z H : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Subsingleton H] :
    ProjValMeasure Z H where
  proj _ _ := 0
  diag _ := 0
  diag_finite _ := inferInstance
  inner_proj _ _ _ := by simp
  proj_univ := by ext v; exact Subsingleton.elim _ _
  proj_inter _ _ _ _ := by ext v; exact Subsingleton.elim _ _

private def nonemptyProdPVM {X Y H : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace X] [StandardBorelSpace Y]
    [Nonempty X] [Nonempty Y]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : ProjValMeasure X H) (Q : ProjValMeasure Y H)
    (hcomm : ∀ (A : Set X) (hA : MeasurableSet A) (B : Set Y) (hB : MeasurableSet B),
      Commute (P.proj A hA) (Q.proj B hB)) :
    ProjValMeasure (X × Y) H :=
  (compactProdPVM
    (P.map (stdToCompact X) (measurableEmbedding_stdToCompact X).measurable)
    (Q.map (stdToCompact Y) (measurableEmbedding_stdToCompact Y).measurable)
    (fun A hA B hB ↦ by
      simp only [map_proj]
      exact hcomm _ _ _ _)).map
    (Prod.map (stdCompactRetract X) (stdCompactRetract Y))
    ((measurable_stdCompactRetract X).prodMap (measurable_stdCompactRetract Y))

private lemma nonemptyProdPVM_map_fst {X Y H : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace X] [StandardBorelSpace Y]
    [Nonempty X] [Nonempty Y]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : ProjValMeasure X H) (Q : ProjValMeasure Y H)
    (hcomm : ∀ (A : Set X) (hA : MeasurableSet A) (B : Set Y) (hB : MeasurableSet B),
      Commute (P.proj A hA) (Q.proj B hB)) :
    (nonemptyProdPVM P Q hcomm).map Prod.fst measurable_fst = P := by
  let hiX := (measurableEmbedding_stdToCompact X).measurable
  let hiY := (measurableEmbedding_stdToCompact Y).measurable
  let hrX := measurable_stdCompactRetract X
  let hrY := measurable_stdCompactRetract Y
  let E' := compactProdPVM (P.map (stdToCompact X) hiX) (Q.map (stdToCompact Y) hiY)
    (fun A hA B hB ↦ by simp only [map_proj]; exact hcomm _ _ _ _)
  change (E'.map (Prod.map (stdCompactRetract X) (stdCompactRetract Y))
    (hrX.prodMap hrY)).map Prod.fst measurable_fst = P
  rw [map_map, map_congr_fun E' (measurable_fst.comp (hrX.prodMap hrY))
    (hrX.comp measurable_fst) (fun _ ↦ rfl), ← map_map E' Prod.fst (stdCompactRetract X)
    measurable_fst hrX]
  have hfst : E'.map Prod.fst measurable_fst = P.map (stdToCompact X) hiX :=
    compactProdPVM_map_fst _ _ _
  rw [hfst, map_map, map_congr_fun P (hrX.comp hiX) measurable_id
    (leftInverse_stdCompactRetract X), map_id]

private lemma nonemptyProdPVM_map_snd {X Y H : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace X] [StandardBorelSpace Y]
    [Nonempty X] [Nonempty Y]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : ProjValMeasure X H) (Q : ProjValMeasure Y H)
    (hcomm : ∀ (A : Set X) (hA : MeasurableSet A) (B : Set Y) (hB : MeasurableSet B),
      Commute (P.proj A hA) (Q.proj B hB)) :
    (nonemptyProdPVM P Q hcomm).map Prod.snd measurable_snd = Q := by
  let hiX := (measurableEmbedding_stdToCompact X).measurable
  let hiY := (measurableEmbedding_stdToCompact Y).measurable
  let hrX := measurable_stdCompactRetract X
  let hrY := measurable_stdCompactRetract Y
  let E' := compactProdPVM (P.map (stdToCompact X) hiX) (Q.map (stdToCompact Y) hiY)
    (fun A hA B hB ↦ by simp only [map_proj]; exact hcomm _ _ _ _)
  change (E'.map (Prod.map (stdCompactRetract X) (stdCompactRetract Y))
    (hrX.prodMap hrY)).map Prod.snd measurable_snd = Q
  rw [map_map, map_congr_fun E' (measurable_snd.comp (hrX.prodMap hrY))
    (hrY.comp measurable_snd) (fun _ ↦ rfl), ← map_map E' Prod.snd (stdCompactRetract Y)
    measurable_snd hrY]
  have hsnd : E'.map Prod.snd measurable_snd = Q.map (stdToCompact Y) hiY :=
    compactProdPVM_map_snd _ _ _
  rw [hsnd, map_map, map_congr_fun Q (hrY.comp hiY) measurable_id
    (leftInverse_stdCompactRetract Y), map_id]

end BorelCompactEmbedding

/-! ## Joint product projection-valued measure on standard Borel spaces -/

section ProductPVM

variable {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The **joint product projection-valued measure** of two commuting projection-valued measures
`P : ProjValMeasure X H` and `Q : ProjValMeasure Y H` on standard Borel spaces `X` and `Y` acting
on a complex Hilbert space `H`. Constructed under standard Lean axioms by embedding `X` and `Y`
into `[-π / 2, π / 2]`, forming `compactProdPVM`, and transporting back along measurable
left-inverse retracts (with empty factors handled via `Subsingleton H`). -/
def prodPVM [StandardBorelSpace X] [StandardBorelSpace Y]
    (P : ProjValMeasure X H) (Q : ProjValMeasure Y H)
    (hcomm : ∀ (A : Set X) (hA : MeasurableSet A) (B : Set Y) (hB : MeasurableSet B),
      Commute (P.proj A hA) (Q.proj B hB)) :
    ProjValMeasure (X × Y) H :=
  @dite _ (Nonempty X ∧ Nonempty Y) (Classical.propDecidable _)
    (fun h ↦
      have : Nonempty X := h.1
      have : Nonempty Y := h.2
      nonemptyProdPVM P Q hcomm)
    (fun hne ↦
      have : Subsingleton H := by
        rcases isEmpty_or_nonempty X with hX | hX
        · exact subsingleton_of_isEmpty P
        · rcases isEmpty_or_nonempty Y with hY | hY
          · exact subsingleton_of_isEmpty Q
          · exact False.elim (hne ⟨hX, hY⟩)
      zeroPVM (X × Y) H)

/-- Pushing `prodPVM P Q hcomm` forward along `Prod.fst` recovers `P`. -/
@[simp]
theorem prodPVM_map_fst [StandardBorelSpace X] [StandardBorelSpace Y]
    (P : ProjValMeasure X H) (Q : ProjValMeasure Y H)
    (hcomm : ∀ (A : Set X) (hA : MeasurableSet A) (B : Set Y) (hB : MeasurableSet B),
      Commute (P.proj A hA) (Q.proj B hB)) :
    (prodPVM P Q hcomm).map Prod.fst measurable_fst = P := by
  unfold prodPVM
  split_ifs with h
  · have : Nonempty X := h.1
    have : Nonempty Y := h.2
    exact nonemptyProdPVM_map_fst P Q hcomm
  · have : Subsingleton H := by
      rcases isEmpty_or_nonempty X with hX | hX
      · exact subsingleton_of_isEmpty P
      · rcases isEmpty_or_nonempty Y with hY | hY
        · exact subsingleton_of_isEmpty Q
        · exact False.elim (h ⟨hX, hY⟩)
    refine ProjValMeasure.ext fun B hB ↦ ?_
    ext v
    exact Subsingleton.elim _ _

/-- Pushing `prodPVM P Q hcomm` forward along `Prod.snd` recovers `Q`. -/
@[simp]
theorem prodPVM_map_snd [StandardBorelSpace X] [StandardBorelSpace Y]
    (P : ProjValMeasure X H) (Q : ProjValMeasure Y H)
    (hcomm : ∀ (A : Set X) (hA : MeasurableSet A) (B : Set Y) (hB : MeasurableSet B),
      Commute (P.proj A hA) (Q.proj B hB)) :
    (prodPVM P Q hcomm).map Prod.snd measurable_snd = Q := by
  unfold prodPVM
  split_ifs with h
  · have : Nonempty X := h.1
    have : Nonempty Y := h.2
    exact nonemptyProdPVM_map_snd P Q hcomm
  · have : Subsingleton H := by
      rcases isEmpty_or_nonempty X with hX | hX
      · exact subsingleton_of_isEmpty P
      · rcases isEmpty_or_nonempty Y with hY | hY
        · exact subsingleton_of_isEmpty Q
        · exact False.elim (h ⟨hX, hY⟩)
    refine ProjValMeasure.ext fun B hB ↦ ?_
    ext v
    exact Subsingleton.elim _ _

/-- On a measurable rectangle `A ×ˢ B`, the projection of `prodPVM P Q hcomm` equals the operator
product `P.proj A hA * Q.proj B hB`. -/
@[simp]
theorem prodPVM_proj_prod [StandardBorelSpace X] [StandardBorelSpace Y]
    (P : ProjValMeasure X H) (Q : ProjValMeasure Y H)
    (hcomm : ∀ (A : Set X) (hA : MeasurableSet A) (B : Set Y) (hB : MeasurableSet B),
      Commute (P.proj A hA) (Q.proj B hB))
    {A : Set X} (hA : MeasurableSet A) {B : Set Y} (hB : MeasurableSet B) :
    (prodPVM P Q hcomm).proj (A ×ˢ B) (hA.prod hB) = P.proj A hA * Q.proj B hB := by
  calc
    (prodPVM P Q hcomm).proj (A ×ˢ B) (hA.prod hB)
        = (prodPVM P Q hcomm).proj ((Prod.fst ⁻¹' A) ∩ (Prod.snd ⁻¹' B))
            ((hA.preimage measurable_fst).inter (hB.preimage measurable_snd)) :=
          (prodPVM P Q hcomm).proj_congr (Set.prod_eq A B) _ _
    _ = (prodPVM P Q hcomm).proj (Prod.fst ⁻¹' A) (hA.preimage measurable_fst) *
          (prodPVM P Q hcomm).proj (Prod.snd ⁻¹' B) (hB.preimage measurable_snd) :=
        ((prodPVM P Q hcomm).proj_inter _ _ _ _).symm
    _ = ((prodPVM P Q hcomm).map Prod.fst measurable_fst).proj A hA *
          ((prodPVM P Q hcomm).map Prod.snd measurable_snd).proj B hB := by
        simp only [map_proj]
    _ = P.proj A hA * Q.proj B hB := by
        rw [prodPVM_map_fst, prodPVM_map_snd]

/-- The diagonal scalar measure of `prodPVM P Q hcomm` on a measurable rectangle `A ×ˢ B` is
`ENNReal.ofReal (‖P.proj A hA (Q.proj B hB ξ)‖ ^ 2)`. -/
theorem prodPVM_diag_prod [StandardBorelSpace X] [StandardBorelSpace Y]
    (P : ProjValMeasure X H) (Q : ProjValMeasure Y H)
    (hcomm : ∀ (A : Set X) (hA : MeasurableSet A) (B : Set Y) (hB : MeasurableSet B),
      Commute (P.proj A hA) (Q.proj B hB))
    (ξ : H) {A : Set X} (hA : MeasurableSet A) {B : Set Y} (hB : MeasurableSet B) :
    ((prodPVM P Q hcomm).diag ξ) (A ×ˢ B) =
      ENNReal.ofReal (‖P.proj A hA (Q.proj B hB ξ)‖ ^ 2) := by
  have hfin : (prodPVM P Q hcomm).diag ξ (A ×ˢ B) ≠ ⊤ := measure_ne_top _ _
  have hsq : (((prodPVM P Q hcomm).diag ξ) (A ×ˢ B)).toReal =
      ‖P.proj A hA (Q.proj B hB ξ)‖ ^ 2 := by
    rw [← (prodPVM P Q hcomm).norm_sq_proj_apply (A ×ˢ B) (hA.prod hB) ξ,
      prodPVM_proj_prod P Q hcomm hA hB]
    rfl
  rw [← ENNReal.ofReal_toReal hfin, hsq]

/-- Inner product of a rectangle projection of `prodPVM P Q hcomm` against two Hilbert vectors
factors as `⟪P.proj A hA ξ, Q.proj B hB η⟫_ℂ`. -/
theorem prodPVM_inner_proj_prod [StandardBorelSpace X] [StandardBorelSpace Y]
    (P : ProjValMeasure X H) (Q : ProjValMeasure Y H)
    (hcomm : ∀ (A : Set X) (hA : MeasurableSet A) (B : Set Y) (hB : MeasurableSet B),
      Commute (P.proj A hA) (Q.proj B hB))
    (ξ η : H) {A : Set X} (hA : MeasurableSet A) {B : Set Y} (hB : MeasurableSet B) :
    ⟪ξ, (prodPVM P Q hcomm).proj (A ×ˢ B) (hA.prod hB) η⟫_ℂ =
      ⟪P.proj A hA ξ, Q.proj B hB η⟫_ℂ := by
  rw [prodPVM_proj_prod P Q hcomm hA hB]
  change ⟪ξ, P.proj A hA (Q.proj B hB η)⟫_ℂ = ⟪P.proj A hA ξ, Q.proj B hB η⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left,
    (ContinuousLinearMap.isSelfAdjoint_iff'.mp (P.isSelfAdjoint_proj A hA))]

/-- Integrating a coordinate pullback `f ∘ Prod.fst` against `prodPVM P Q hcomm` recovers
`P.integral f`. -/
theorem prodPVM_integral_comp_fst [StandardBorelSpace X] [StandardBorelSpace Y]
    (P : ProjValMeasure X H) (Q : ProjValMeasure Y H)
    (hcomm : ∀ (A : Set X) (hA : MeasurableSet A) (B : Set Y) (hB : MeasurableSet B),
      Commute (P.proj A hA) (Q.proj B hB))
    (f : BoundedBorelFunction X) :
    (prodPVM P Q hcomm).integral
        (BoundedBorelFunction.compStarAlgHom' Prod.fst measurable_fst f) =
      P.integral f := by
  rw [← integral_map (prodPVM P Q hcomm) Prod.fst measurable_fst f, prodPVM_map_fst]

/-- Integrating a coordinate pullback `g ∘ Prod.snd` against `prodPVM P Q hcomm` recovers
`Q.integral g`. -/
theorem prodPVM_integral_comp_snd [StandardBorelSpace X] [StandardBorelSpace Y]
    (P : ProjValMeasure X H) (Q : ProjValMeasure Y H)
    (hcomm : ∀ (A : Set X) (hA : MeasurableSet A) (B : Set Y) (hB : MeasurableSet B),
      Commute (P.proj A hA) (Q.proj B hB))
    (g : BoundedBorelFunction Y) :
    (prodPVM P Q hcomm).integral
        (BoundedBorelFunction.compStarAlgHom' Prod.snd measurable_snd g) =
      Q.integral g := by
  rw [← integral_map (prodPVM P Q hcomm) Prod.snd measurable_snd g, prodPVM_map_snd]

/-- Integration of a product symbol `f.prod g` against `prodPVM P Q hcomm` factors as
`P.integral f * Q.integral g`. -/
theorem prodPVM_integral_prod [StandardBorelSpace X] [StandardBorelSpace Y]
    (P : ProjValMeasure X H) (Q : ProjValMeasure Y H)
    (hcomm : ∀ (A : Set X) (hA : MeasurableSet A) (B : Set Y) (hB : MeasurableSet B),
      Commute (P.proj A hA) (Q.proj B hB))
    (f : BoundedBorelFunction X) (g : BoundedBorelFunction Y) :
    (prodPVM P Q hcomm).integral (f.prod g) = P.integral f * Q.integral g := by
  rw [BoundedBorelFunction.prod_def, map_mul, prodPVM_integral_comp_fst,
    prodPVM_integral_comp_snd]

/-- Uniqueness of the joint product projection-valued measure on `X × Y`: any projection-valued
measure `E` assigning `P.proj A hA * Q.proj B hB` to every measurable rectangle `A ×ˢ B` equals
`prodPVM P Q hcomm`. -/
theorem prodPVM_unique [StandardBorelSpace X] [StandardBorelSpace Y]
    (P : ProjValMeasure X H) (Q : ProjValMeasure Y H)
    (hcomm : ∀ (A : Set X) (hA : MeasurableSet A) (B : Set Y) (hB : MeasurableSet B),
      Commute (P.proj A hA) (Q.proj B hB))
    (E : ProjValMeasure (X × Y) H)
    (hE : ∀ (A : Set X) (hA : MeasurableSet A) (B : Set Y) (hB : MeasurableSet B),
      E.proj (A ×ˢ B) (hA.prod hB) = P.proj A hA * Q.proj B hB) :
    E = prodPVM P Q hcomm :=
  ext_of_proj_prod fun A hA B hB ↦
    (hE A hA B hB).trans (prodPVM_proj_prod P Q hcomm hA hB).symm

/-- Rectangle characterization of `prodPVM P Q hcomm`. -/
theorem eq_prodPVM_iff [StandardBorelSpace X] [StandardBorelSpace Y]
    (P : ProjValMeasure X H) (Q : ProjValMeasure Y H)
    (hcomm : ∀ (A : Set X) (hA : MeasurableSet A) (B : Set Y) (hB : MeasurableSet B),
      Commute (P.proj A hA) (Q.proj B hB))
    (E : ProjValMeasure (X × Y) H) :
    E = prodPVM P Q hcomm ↔
      ∀ (A : Set X) (hA : MeasurableSet A) (B : Set Y) (hB : MeasurableSet B),
        E.proj (A ×ˢ B) (hA.prod hB) = P.proj A hA * Q.proj B hB :=
  ⟨fun h _ hA _ hB ↦ h ▸ prodPVM_proj_prod P Q hcomm hA hB, prodPVM_unique P Q hcomm E⟩

/-- Pushing `prodPVM P Q hcomm` forward along `Prod.swap` yields the swapped product
`prodPVM Q P` with the symmetric commutation proof. -/
@[simp]
theorem prodPVM_map_swap [StandardBorelSpace X] [StandardBorelSpace Y]
    (P : ProjValMeasure X H) (Q : ProjValMeasure Y H)
    (hcomm : ∀ (A : Set X) (hA : MeasurableSet A) (B : Set Y) (hB : MeasurableSet B),
      Commute (P.proj A hA) (Q.proj B hB)) :
    (prodPVM P Q hcomm).map Prod.swap measurable_swap =
      prodPVM Q P (fun B hB A hA ↦ (hcomm A hA B hB).symm) := by
  refine prodPVM_unique Q P (fun B hB A hA ↦ (hcomm A hA B hB).symm) _ fun B hB A hA ↦ ?_
  rw [map_proj]
  have hpre : Prod.swap ⁻¹' (B ×ˢ A) = A ×ˢ B := by
    ext ⟨x, y⟩
    simp
  rw [(prodPVM P Q hcomm).proj_congr hpre _ (hA.prod hB), prodPVM_proj_prod P Q hcomm hA hB,
    (hcomm A hA B hB).eq]

/-- Naturality of `prodPVM` under a product `Prod.map φ ψ` of measurable maps between standard
Borel spaces. -/
theorem prodPVM_map_prodMap {X' Y' : Type*} [MeasurableSpace X'] [MeasurableSpace Y']
    [StandardBorelSpace X] [StandardBorelSpace Y] [StandardBorelSpace X'] [StandardBorelSpace Y']
    (P : ProjValMeasure X H) (Q : ProjValMeasure Y H)
    (hcomm : ∀ (A : Set X) (hA : MeasurableSet A) (B : Set Y) (hB : MeasurableSet B),
      Commute (P.proj A hA) (Q.proj B hB))
    {φ : X → X'} (hφ : Measurable φ) {ψ : Y → Y'} (hψ : Measurable ψ) :
    (prodPVM P Q hcomm).map (Prod.map φ ψ) (hφ.prodMap hψ) =
      prodPVM (P.map φ hφ) (Q.map ψ hψ)
        (fun A hA B hB ↦ by simp only [map_proj]; exact hcomm _ _ _ _) := by
  refine prodPVM_unique (P.map φ hφ) (Q.map ψ hψ) _ _ fun A hA B hB ↦ ?_
  rw [map_proj, map_proj, map_proj]
  have hpre : Prod.map φ ψ ⁻¹' (A ×ˢ B) = (φ ⁻¹' A) ×ˢ (ψ ⁻¹' B) := by
    ext ⟨x, y⟩
    rfl
  rw [(prodPVM P Q hcomm).proj_congr hpre _ ((hA.preimage hφ).prod (hB.preimage hψ)),
    prodPVM_proj_prod P Q hcomm (hA.preimage hφ) (hB.preimage hψ)]

/-- Compatibility with `compactProdPVM`: on compact Hausdorff second-countable standard Borel
spaces, `prodPVM P Q hcomm` coincides with `compactProdPVM P Q hcomm`. -/
theorem prodPVM_eq_compactProdPVM
    {K₁ K₂ : Type*} [TopologicalSpace K₁] [CompactSpace K₁] [T2Space K₁]
    [SecondCountableTopology K₁] [MeasurableSpace K₁] [BorelSpace K₁] [StandardBorelSpace K₁]
    [TopologicalSpace K₂] [CompactSpace K₂] [T2Space K₂]
    [SecondCountableTopology K₂] [MeasurableSpace K₂] [BorelSpace K₂] [StandardBorelSpace K₂]
    (P : ProjValMeasure K₁ H) (Q : ProjValMeasure K₂ H)
    (hcomm : ∀ (A : Set K₁) (hA : MeasurableSet A) (B : Set K₂) (hB : MeasurableSet B),
      Commute (P.proj A hA) (Q.proj B hB)) :
    prodPVM P Q hcomm = compactProdPVM P Q hcomm :=
  (prodPVM_unique P Q hcomm (compactProdPVM P Q hcomm) fun _ hA _ hB ↦
    compactProdPVM_proj_prod P Q hcomm hA hB).symm

end ProductPVM

/-! ## Non-degenerate witness on `ℝ × ℝ` -/

section Witness

private def realTwoPointOp (pts : Fin 2 → ℝ) (B : Set ℝ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦
        WithLp.toLp 2 fun i ↦ @ite _ (pts i ∈ B) (Classical.propDecidable _) (v i) 0
      map_add' := fun u v ↦ by
        ext i
        by_cases h : pts i ∈ B <;> simp [h]
      map_smul' := fun c v ↦ by
        ext i
        by_cases h : pts i ∈ B <;> simp [h] }
    1
    fun v ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases h : pts i ∈ B <;> simp [h]

private lemma realTwoPointOp_apply (pts : Fin 2 → ℝ) (B : Set ℝ)
    (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    realTwoPointOp pts B v i =
      @ite _ (pts i ∈ B) (Classical.propDecidable _) (v i) 0 :=
  rfl

private def realTwoPointPVM (pts : Fin 2 → ℝ) :
    ProjValMeasure ℝ (EuclideanSpace ℂ (Fin 2)) where
  proj B _ := realTwoPointOp pts B
  diag v := ‖v 0‖ₑ ^ 2 • Measure.dirac (pts 0) + ‖v 1‖ₑ ^ 2 • Measure.dirac (pts 1)
  diag_finite v := by
    rw [isFiniteMeasure_iff, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
    simp
  inner_proj B hB v := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ hB, Measure.dirac_apply' _ hB]
    have h0 : ‖v 0‖ₑ ^ 2 * B.indicator 1 (pts 0) ≠ ⊤ := by
      by_cases hi : pts 0 ∈ B <;> simp [hi]
    have h1 : ‖v 1‖ₑ ^ 2 * B.indicator 1 (pts 1) ≠ ⊤ := by
      by_cases hi : pts 1 ∈ B <;> simp [hi]
    rw [ENNReal.toReal_add h0 h1, Complex.ofReal_add]
    congr 1
    · rw [realTwoPointOp_apply]
      by_cases hi : pts 0 ∈ B <;> simp [hi, ← Complex.ofReal_pow, ENNReal.toReal_pow]
    · rw [realTwoPointOp_apply]
      by_cases hi : pts 1 ∈ B <;> simp [hi, ← Complex.ofReal_pow, ENNReal.toReal_pow]
  proj_univ := by
    ext v i
    simp [realTwoPointOp_apply]
  proj_inter B₁ B₂ _ _ := by
    ext v i
    by_cases h₁ : pts i ∈ B₁ <;> by_cases h₂ : pts i ∈ B₂ <;>
      simp [realTwoPointOp_apply, h₁, h₂]

private lemma realTwoPointPVM_comm (pts₁ pts₂ : Fin 2 → ℝ)
    (A : Set ℝ) (hA : MeasurableSet A) (B : Set ℝ) (hB : MeasurableSet B) :
    Commute ((realTwoPointPVM pts₁).proj A hA) ((realTwoPointPVM pts₂).proj B hB) := by
  ext v i
  change realTwoPointOp pts₁ A (realTwoPointOp pts₂ B v) i =
    realTwoPointOp pts₂ B (realTwoPointOp pts₁ A v) i
  by_cases h1 : pts₁ i ∈ A <;> by_cases h2 : pts₂ i ∈ B <;>
    simp [realTwoPointOp_apply, h1, h2]

/-- Non-degenerate witness on the non-compact standard Borel space `ℝ × ℝ` acting on
`EuclideanSpace ℂ (Fin 2)`: two commuting atomic diagonal projection-valued measures `P` and `Q`
yield a joint product measure `prodPVM P Q hcomm` whose singleton-rectangle projection at `(0, 1)`
is nonzero while its projection at `(0, 0)` vanishes. -/
theorem exists_nontrivial_prodPVM_real :
    ∃ (P Q : ProjValMeasure ℝ (EuclideanSpace ℂ (Fin 2)))
      (hcomm : ∀ A hA B hB, Commute (P.proj A hA) (Q.proj B hB)),
      (prodPVM P Q hcomm).proj ({(0 : ℝ)} ×ˢ {(1 : ℝ)})
          ((measurableSet_singleton (0 : ℝ)).prod (measurableSet_singleton (1 : ℝ))) ≠ 0 ∧
        (prodPVM P Q hcomm).proj ({(0 : ℝ)} ×ˢ {(0 : ℝ)})
          ((measurableSet_singleton (0 : ℝ)).prod (measurableSet_singleton (0 : ℝ))) = 0 := by
  let P : ProjValMeasure ℝ (EuclideanSpace ℂ (Fin 2)) := realTwoPointPVM ![0, 1]
  let Q : ProjValMeasure ℝ (EuclideanSpace ℂ (Fin 2)) := realTwoPointPVM ![1, 0]
  have hcomm := realTwoPointPVM_comm ![0, 1] ![1, 0]
  refine ⟨P, Q, hcomm, ?_, ?_⟩
  · intro hzero
    let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have happly := DFunLike.congr_fun hzero e₀
    rw [prodPVM_proj_prod P Q hcomm (measurableSet_singleton (0 : ℝ))
      (measurableSet_singleton (1 : ℝ))] at happly
    have heval := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) happly
    change realTwoPointOp ![0, 1] {0} (realTwoPointOp ![1, 0] {1} e₀) 0 = 0 at heval
    simp [realTwoPointOp_apply, e₀] at heval
  · rw [prodPVM_proj_prod P Q hcomm (measurableSet_singleton (0 : ℝ))
      (measurableSet_singleton (0 : ℝ))]
    ext v i
    change realTwoPointOp ![0, 1] {0} (realTwoPointOp ![1, 0] {0} v) i = 0
    fin_cases i <;> simp [realTwoPointOp_apply]

end Witness

end TauCeti.ProjValMeasure
