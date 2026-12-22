module

public import PaperLib.Analysis.Fourier.SpectralMeasure.WeakTiling

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Product Spectrality and Weak Tiling of Euclidean Products

Foundational product API, product spectrality, the product spectrality conjecture, and the
weak-tiling product equivalence on `EuclideanSpace ℝ (Fin d)`:

1. **Euclidean product carriers (`prodEuclideanEquiv`, `prodEuclideanSet`)**: the canonical
   continuous linear equivalence `(EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ]
   EuclideanSpace ℝ (Fin (m + n))` (noting that `Prod` carries the sup norm rather than the $\ell^2$
   norm), additive inner-product preservation, exponential character factorization, Lebesgue
   measure preservation (`measurePreserving_prodEuclideanEquiv`), product-set measure and Fourier
   transform factorization, and normalized restriction factorization.
2. **Product spectrality and base cases**: spectrality of product spectral pairs
   (`IsSpectralPair.prodEuclideanSet`) and product spectral sets (`IsSpectralSet.prodEuclideanSet`),
   together with zero-dimension equivalences (`m = 0` or `n = 0`).
3. **Product spectrality conjecture (`ProductSpectralityConjecture`)**: Kolountzakis's product
   spectrality conjecture formalized strictly as a standard-axiom `Prop` predicate, with
   unconditional base cases `m = 0` and `n = 0`.
4. **Weak tiling of product sets (`weaklyTilesComplement_prodEuclideanSet_iff`)**: for bounded Borel
   sets $E \subseteq \mathbb{R}^m$ and $F \subseteq \mathbb{R}^n$, $E \times F$ weakly tiles its
   complement in $\mathbb{R}^{m + n}$ if and only if both $E$ and $F$ weakly tile their
   complements (Kolountzakis–Lev–Matolcsi).

## Main declarations

* `MeasureTheory.prodEuclideanEquiv`, `MeasureTheory.prodEuclideanEquiv_apply`,
  `MeasureTheory.prodEuclideanEquiv_apply_castAdd`,
  `MeasureTheory.prodEuclideanEquiv_apply_natAdd`, `MeasureTheory.prodEuclideanEquiv_symm_apply`,
  `MeasureTheory.prodEuclideanEquiv_symm_fst`, `MeasureTheory.prodEuclideanEquiv_symm_snd`,
  `MeasureTheory.inner_prodEuclideanEquiv`, `MeasureTheory.expChar_prodEuclideanEquiv`,
  `MeasureTheory.measurePreserving_prodEuclideanEquiv`
* `MeasureTheory.prodEuclideanSet`, `MeasureTheory.prodEuclideanSet_def`,
  `MeasureTheory.prodEuclideanSet_mem_iff`, `MeasureTheory.measurableSet_prodEuclideanSet_iff`,
  `MeasureTheory.isBounded_prodEuclideanSet_iff`, `MeasureTheory.volume_prodEuclideanSet`,
  `MeasureTheory.prodEuclideanSet_compl`, `MeasureTheory.fourierMeasure_prod_map`,
  `MeasureTheory.fourierMeasure_restrict_prodEuclideanSet`,
  `MeasureTheory.normalized_restrict_prodEuclideanSet`
* `MeasureTheory.IsSpectralPair.prodEuclideanSet`, `MeasureTheory.IsSpectralSet.prodEuclideanSet`,
  `MeasureTheory.isSpectralSet_prodEuclideanSet_iff_zero_left`,
  `MeasureTheory.isSpectralSet_prodEuclideanSet_iff_zero_right`
* `MeasureTheory.ProductSpectralityConjecture`,
  `MeasureTheory.productSpectralityConjecture_def`,
  `MeasureTheory.productSpectralityConjecture_iff`,
  `MeasureTheory.productSpectralityConjecture_zero_left`,
  `MeasureTheory.productSpectralityConjecture_zero_right`
* `MeasureTheory.WeaklyTilesComplement.prodEuclideanSet`,
  `MeasureTheory.weaklyTilesComplement_prodEuclideanSet_iff`

## References

* Aditya Ramabadran, Johannes van Vliet, *Spectrality of Product Sets with a Perturbed Interval
  Factor*, arXiv:2508.15159 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Metric Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. Euclidean Product Carriers and Measure / Fourier API -/

section ProductCarriers

/-- Canonical continuous linear equivalence identifying
`EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)` with `EuclideanSpace ℝ (Fin (m + n))`.
Because `Prod` carries the sup norm rather than the $\ell^2$ norm, this map is a continuous linear
equivalence (`≃L[ℝ]`) rather than a linear isometry equivalence. -/
def prodEuclideanEquiv (m n : ℕ) :
    (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (m + n)) where
  toFun p := WithLp.toLp 2 (Sum.elim p.1 p.2 ∘ finSumFinEquiv.symm)
  invFun z :=
    (WithLp.toLp 2 (fun i ↦ z (Fin.castAdd n i)), WithLp.toLp 2 (fun j ↦ z (Fin.natAdd m j)))
  left_inv p := by
    ext i <;> simp
  right_inv z := by
    ext k
    simp only [Function.comp_apply]
    rcases h : finSumFinEquiv.symm k with i | j
    · have hk : k = Fin.castAdd n i := by simpa [h] using (finSumFinEquiv.apply_symm_apply k).symm
      subst hk; simp
    · have hk : k = Fin.natAdd m j := by simpa [h] using (finSumFinEquiv.apply_symm_apply k).symm
      subst hk; simp
  map_add' p q := by
    ext k
    simp only [Function.comp_apply, PiLp.add_apply]
    rcases finSumFinEquiv.symm k with i | j <;> simp
  map_smul' c p := by
    ext k
    simp only [Function.comp_apply, RingHom.id_apply, PiLp.smul_apply]
    rcases finSumFinEquiv.symm k with i | j <;> simp
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin (m + n) ↦ ℝ)).comp (continuous_pi fun k ↦ ?_)
    dsimp only [Function.comp_def]
    rcases finSumFinEquiv.symm k with i | j
    · exact (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp continuous_fst
    · exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).comp continuous_snd
  continuous_invFun := Continuous.prodMk
    ((PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp
      (continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin (m + n) ↦ ℝ) (Fin.castAdd n i)))
    ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp
      (continuous_pi fun j ↦ PiLp.continuous_apply 2 (fun _ : Fin (m + n) ↦ ℝ) (Fin.natAdd m j)))

lemma prodEuclideanEquiv_apply (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    prodEuclideanEquiv m n p =
      WithLp.toLp 2 (Sum.elim p.1 p.2 ∘ finSumFinEquiv.symm) := by rfl

@[simp] lemma prodEuclideanEquiv_apply_castAdd (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    prodEuclideanEquiv m n p (Fin.castAdd n i) = p.1 i := by
  rw [prodEuclideanEquiv_apply]
  simp

@[simp] lemma prodEuclideanEquiv_apply_natAdd (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    prodEuclideanEquiv m n p (Fin.natAdd m j) = p.2 j := by
  rw [prodEuclideanEquiv_apply]
  simp

lemma prodEuclideanEquiv_symm_apply (m n : ℕ) (z : EuclideanSpace ℝ (Fin (m + n))) :
    (prodEuclideanEquiv m n).symm z =
      (WithLp.toLp 2 (fun i ↦ z (Fin.castAdd n i)),
        WithLp.toLp 2 (fun j ↦ z (Fin.natAdd m j))) := by rfl

@[simp] lemma prodEuclideanEquiv_symm_fst (m n : ℕ) (z : EuclideanSpace ℝ (Fin (m + n)))
    (i : Fin m) : ((prodEuclideanEquiv m n).symm z).1 i = z (Fin.castAdd n i) := by
  rw [prodEuclideanEquiv_symm_apply]

@[simp] lemma prodEuclideanEquiv_symm_snd (m n : ℕ) (z : EuclideanSpace ℝ (Fin (m + n)))
    (j : Fin n) : ((prodEuclideanEquiv m n).symm z).2 j = z (Fin.natAdd m j) := by
  rw [prodEuclideanEquiv_symm_apply]

@[simp] lemma inner_prodEuclideanEquiv (m n : ℕ)
    (p q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    ⟪prodEuclideanEquiv m n p, prodEuclideanEquiv m n q⟫_ℝ = ⟪p.1, q.1⟫_ℝ + ⟪p.2, q.2⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply,
    ← Fintype.sum_equiv finSumFinEquiv
      (fun s : Fin m ⊕ Fin n ↦
        inner ℝ (prodEuclideanEquiv m n p (finSumFinEquiv s))
          (prodEuclideanEquiv m n q (finSumFinEquiv s)))
      (fun k : Fin (m + n) ↦ inner ℝ (prodEuclideanEquiv m n p k) (prodEuclideanEquiv m n q k))
      (fun _ ↦ rfl),
    Fintype.sum_sum_type]
  simp

@[simp] lemma expChar_prodEuclideanEquiv (m n : ℕ)
    (ξ x : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    expChar (prodEuclideanEquiv m n ξ) (prodEuclideanEquiv m n x) =
      expChar ξ.1 x.1 * expChar ξ.2 x.2 := by
  rw [expChar_def, expChar_def, expChar_def, inner_prodEuclideanEquiv]
  push_cast
  rw [mul_add, Complex.exp_add]

private def prodEuclideanMeasEquiv (m n : ℕ) :
    (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ≃ᵐ
      EuclideanSpace ℝ (Fin (m + n)) :=
  (prodEuclideanEquiv m n).toHomeomorph.toMeasurableEquiv

/-- The canonical Euclidean product equivalence preserves Lebesgue measure between
`volume.prod volume` on `ℝ^m × ℝ^n` and `volume` on `ℝ^{m + n}`. -/
theorem measurePreserving_prodEuclideanEquiv (m n : ℕ) :
    MeasurePreserving (prodEuclideanEquiv m n)
      ((volume : Measure (EuclideanSpace ℝ (Fin m))).prod
        (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (volume : Measure (EuclideanSpace ℝ (Fin (m + n)))) := by
  let mp₁ : MeasurePreserving
      (Prod.map (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm)
      ((volume : Measure (EuclideanSpace ℝ (Fin m))).prod
        (volume : Measure (EuclideanSpace ℝ (Fin n))))
      ((volume : Measure (Fin m → ℝ)).prod (volume : Measure (Fin n → ℝ))) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)).prod
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n))
  let mp₂ : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n ↦ ℝ)).symm
      ((volume : Measure (Fin m → ℝ)).prod (volume : Measure (Fin n → ℝ)))
      (volume : Measure (Fin m ⊕ Fin n → ℝ)) :=
    volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin n ↦ ℝ)
  let mp₃ : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + n) ↦ ℝ) finSumFinEquiv)
      (volume : Measure (Fin m ⊕ Fin n → ℝ))
      (volume : Measure (Fin (m + n) → ℝ)) :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin (m + n) ↦ ℝ) finSumFinEquiv
  let mp₄ : MeasurePreserving (@WithLp.toLp 2 (Fin (m + n) → ℝ))
      (volume : Measure (Fin (m + n) → ℝ))
      (volume : Measure (EuclideanSpace ℝ (Fin (m + n)))) :=
    PiLp.volume_preserving_toLp (Fin (m + n))
  have hmp := mp₄.comp (mp₃.comp (mp₂.comp mp₁))
  have hfn : (prodEuclideanEquiv m n :
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (m + n))) =
      (@WithLp.toLp 2 (Fin (m + n) → ℝ)) ∘
        (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + n) ↦ ℝ) finSumFinEquiv) ∘
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n ↦ ℝ)).symm ∘
        (Prod.map (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm
          (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm) := by
    ext p k
    simp only [Function.comp_apply, PiLp.toLp_apply, MeasurableEquiv.coe_piCongrLeft,
      MeasurableEquiv.coe_sumPiEquivProdPi_symm, Equiv.piCongrLeft_apply]
    simp only [eqRec_eq_cast, cast_eq, Equiv.sumPiEquivProdPi_symm_apply]
    rcases h : finSumFinEquiv.symm k with i | j
    · have hk : k = Fin.castAdd n i := by simpa [h] using (finSumFinEquiv.apply_symm_apply k).symm
      subst hk; simp
    · have hk : k = Fin.natAdd m j := by simpa [h] using (finSumFinEquiv.apply_symm_apply k).symm
      subst hk; simp
  refine ⟨(prodEuclideanEquiv m n).continuous.measurable, ?_⟩
  rw [hfn, hmp.map_eq]

/-- The embedded Cartesian product of two Euclidean sets inside `EuclideanSpace ℝ (Fin (m + n))`. -/
def prodEuclideanSet {m n : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin m))) (F : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin (m + n))) :=
  prodEuclideanEquiv m n '' (E ×ˢ F)

lemma prodEuclideanSet_def {m n : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin m))) (F : Set (EuclideanSpace ℝ (Fin n))) :
    prodEuclideanSet E F = prodEuclideanEquiv m n '' (E ×ˢ F) := by rfl

@[simp, grind =] lemma prodEuclideanSet_mem_iff {m n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))} {F : Set (EuclideanSpace ℝ (Fin n))}
    {z : EuclideanSpace ℝ (Fin (m + n))} :
    z ∈ prodEuclideanSet E F ↔
      ((prodEuclideanEquiv m n).symm z).1 ∈ E ∧ ((prodEuclideanEquiv m n).symm z).2 ∈ F := by
  rw [prodEuclideanSet_def]
  refine ⟨fun ⟨p, hp, hpz⟩ ↦ ?_, fun h ↦
    ⟨(prodEuclideanEquiv m n).symm z, h, (prodEuclideanEquiv m n).apply_symm_apply z⟩⟩
  rw [← hpz, ContinuousLinearEquiv.symm_apply_apply]
  exact hp

private lemma prodEuclideanSet_eq_preimage {m n : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin m))) (F : Set (EuclideanSpace ℝ (Fin n))) :
    prodEuclideanSet E F = (prodEuclideanMeasEquiv m n).symm ⁻¹' (E ×ˢ F) := by
  ext z; simp [prodEuclideanMeasEquiv]

/-- Borel measurability characterization for Euclidean product sets. -/
theorem measurableSet_prodEuclideanSet_iff {m n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))} {F : Set (EuclideanSpace ℝ (Fin n))} :
    MeasurableSet (prodEuclideanSet E F) ↔ MeasurableSet E ∧ MeasurableSet F ∨ E = ∅ ∨ F = ∅ := by
  rw [show prodEuclideanSet E F = prodEuclideanMeasEquiv m n '' (E ×ˢ F) from
      prodEuclideanSet_def E F,
    (prodEuclideanMeasEquiv m n).measurableSet_image, measurableSet_prod]

/-- The Euclidean product of two measurable sets is measurable. -/
lemma MeasurableSet.prodEuclideanSet {m n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))} {F : Set (EuclideanSpace ℝ (Fin n))}
    (hE : MeasurableSet E) (hF : MeasurableSet F) :
    MeasurableSet (prodEuclideanSet E F) :=
  measurableSet_prodEuclideanSet_iff.mpr (Or.inl ⟨hE, hF⟩)

/-- Boundedness characterization for Euclidean product sets. -/
theorem isBounded_prodEuclideanSet_iff {m n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))} {F : Set (EuclideanSpace ℝ (Fin n))} :
    Bornology.IsBounded (prodEuclideanSet E F) ↔
      E = ∅ ∨ F = ∅ ∨ Bornology.IsBounded E ∧ Bornology.IsBounded F := by
  have hiff : Bornology.IsBounded (prodEuclideanEquiv m n '' (E ×ˢ F)) ↔
      Bornology.IsBounded (E ×ˢ F) := by
    refine ⟨fun h ↦ ?_, fun h ↦
      (prodEuclideanEquiv m n).toContinuousLinearMap.lipschitzWith.isBounded_image h⟩
    have himg : E ×ˢ F = (prodEuclideanEquiv m n).symm '' (prodEuclideanEquiv m n '' (E ×ˢ F)) := by
      ext p; simp
    rw [himg]
    exact (prodEuclideanEquiv m n).symm.toContinuousLinearMap.lipschitzWith.isBounded_image h
  rw [prodEuclideanSet_def, hiff, Bornology.isBounded_prod]

/-- The Euclidean product of two bounded sets is bounded. -/
lemma Bornology.IsBounded.prodEuclideanSet {m n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))} {F : Set (EuclideanSpace ℝ (Fin n))}
    (hE : Bornology.IsBounded E) (hF : Bornology.IsBounded F) :
    Bornology.IsBounded (prodEuclideanSet E F) :=
  isBounded_prodEuclideanSet_iff.mpr (Or.inr (Or.inr ⟨hE, hF⟩))

/-- Lebesgue measure of a Euclidean product set factors as the product of the factor measures. -/
theorem volume_prodEuclideanSet {m n : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin m))) (F : Set (EuclideanSpace ℝ (Fin n))) :
    volume (prodEuclideanSet E F) = volume E * volume F := by
  have hmp : MeasurePreserving (prodEuclideanMeasEquiv m n)
      ((volume : Measure (EuclideanSpace ℝ (Fin m))).prod
        (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (volume : Measure (EuclideanSpace ℝ (Fin (m + n)))) :=
    measurePreserving_prodEuclideanEquiv m n
  rw [prodEuclideanSet_eq_preimage,
    hmp.symm.measure_preimage_emb (prodEuclideanMeasEquiv m n).symm.measurableEmbedding,
    Measure.prod_prod]

/-- The complement of a Euclidean product set is the union of the two complementary strips. -/
theorem prodEuclideanSet_compl {m n : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin m))) (F : Set (EuclideanSpace ℝ (Fin n))) :
    (prodEuclideanSet E F)ᶜ = prodEuclideanSet Eᶜ Set.univ ∪ prodEuclideanSet Set.univ Fᶜ := by
  ext z; simp [imp_iff_not_or]

/-- Fourier transform of a pushforward product measure along `prodEuclideanEquiv`. -/
theorem fourierMeasure_prod_map {m n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin m))) (ν : Measure (EuclideanSpace ℝ (Fin n)))
    [SFinite μ] [SFinite ν] (ζ : EuclideanSpace ℝ (Fin (m + n))) :
    fourierMeasure ((μ.prod ν).map (prodEuclideanEquiv m n)) ζ =
      fourierMeasure μ ((prodEuclideanEquiv m n).symm ζ).1 *
        fourierMeasure ν ((prodEuclideanEquiv m n).symm ζ).2 := by
  rw [fourierMeasure_def, fourierMeasure_def, fourierMeasure_def,
    integral_map (prodEuclideanEquiv m n).continuous.measurable.aemeasurable
      (measurable_expChar ζ).aestronglyMeasurable]
  have hfn : (fun p ↦ expChar ζ (prodEuclideanEquiv m n p)) =
      fun p ↦ expChar ((prodEuclideanEquiv m n).symm ζ).1 p.1 *
        expChar ((prodEuclideanEquiv m n).symm ζ).2 p.2 := funext fun p ↦ by
    conv_lhs => rw [← (prodEuclideanEquiv m n).apply_symm_apply ζ, expChar_prodEuclideanEquiv]
  rw [hfn, integral_prod_mul]

private lemma restrict_prodEuclideanSet {m n : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin m))) (F : Set (EuclideanSpace ℝ (Fin n))) :
    volume.restrict (prodEuclideanSet E F) =
      (((volume : Measure (EuclideanSpace ℝ (Fin m))).restrict E).prod
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict F)).map
          (prodEuclideanEquiv m n) := by
  rw [Measure.prod_restrict, prodEuclideanSet_def]
  exact ((measurePreserving_prodEuclideanEquiv m n).restrict_image_emb
    (prodEuclideanEquiv m n).toHomeomorph.measurableEmbedding (E ×ˢ F)).map_eq.symm

/-- Fourier transform of Lebesgue measure restricted to a Euclidean product set. -/
theorem fourierMeasure_restrict_prodEuclideanSet {m n : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin m))) (F : Set (EuclideanSpace ℝ (Fin n)))
    (ζ : EuclideanSpace ℝ (Fin (m + n))) :
    fourierMeasure (volume.restrict (prodEuclideanSet E F)) ζ =
      fourierMeasure (volume.restrict E) ((prodEuclideanEquiv m n).symm ζ).1 *
        fourierMeasure (volume.restrict F) ((prodEuclideanEquiv m n).symm ζ).2 := by
  rw [restrict_prodEuclideanSet, fourierMeasure_prod_map]

/-- The normalized Lebesgue measure on `prodEuclideanSet E F` coincides with the pushforward
of the product of the normalized Lebesgue measures on `E` and `F`. -/
theorem normalized_restrict_prodEuclideanSet {m n : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin m))) (F : Set (EuclideanSpace ℝ (Fin n))) :
    (volume (prodEuclideanSet E F))⁻¹ • volume.restrict (prodEuclideanSet E F) =
      ((((volume E)⁻¹ • volume.restrict E).prod ((volume F)⁻¹ • volume.restrict F)).map
        (prodEuclideanEquiv m n)) := by
  by_cases hE0 : volume E = 0
  · have hEF0 : volume (prodEuclideanSet E F) = 0 := by rw [volume_prodEuclideanSet, hE0, zero_mul]
    simp [Measure.restrict_eq_zero.mpr hE0, Measure.restrict_eq_zero.mpr hEF0]
  by_cases hF0 : volume F = 0
  · have hEF0 : volume (prodEuclideanSet E F) = 0 := by rw [volume_prodEuclideanSet, hF0, mul_zero]
    simp [Measure.restrict_eq_zero.mpr hF0, Measure.restrict_eq_zero.mpr hEF0]
  by_cases hEtop : volume E = ⊤
  · have hEFtop : volume (prodEuclideanSet E F) = ⊤ := by
      rw [volume_prodEuclideanSet, hEtop, ENNReal.top_mul hF0]
    simp [hEtop, hEFtop]
  by_cases hFtop : volume F = ⊤
  · have hEFtop : volume (prodEuclideanSet E F) = ⊤ := by
      rw [volume_prodEuclideanSet, hFtop, ENNReal.mul_top hE0]
    simp [hFtop, hEFtop]
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin m))).restrict E) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hEtop⟩
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict F) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hFtop⟩
  have : IsFiniteMeasure ((volume F)⁻¹ •
      (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict F) :=
    ⟨by rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hF0 hFtop]; exact ENNReal.one_lt_top⟩
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    Measure.map_smul _ (prodEuclideanEquiv m n).continuous.measurable.aemeasurable,
    ← restrict_prodEuclideanSet, volume_prodEuclideanSet,
    ENNReal.mul_inv (Or.inl hE0) (Or.inl hEtop)]

end ProductCarriers

/-! ### 2. Product Spectrality and Zero-Dimension Base Cases -/

section ProductSpectrality

/-- **Product of spectral pairs (Kolountzakis)**: if `(μ, U)` is a spectral pair in $\mathbb{R}^m$
and `(ν, V)` is a spectral pair in $\mathbb{R}^n$, then `((μ.prod ν).map (prodEuclideanEquiv m n),
prodEuclideanSet U V)` is a spectral pair in $\mathbb{R}^{m + n}$. -/
theorem IsSpectralPair.prodEuclideanSet {m n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} {ν : Measure (EuclideanSpace ℝ (Fin n))}
    {U : Set (EuclideanSpace ℝ (Fin m))} {V : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsSpectralPair μ U) (hV : IsSpectralPair ν V) :
    IsSpectralPair ((μ.prod ν).map (prodEuclideanEquiv m n))
      (MeasureTheory.prodEuclideanSet U V) := by
  obtain ⟨hμ, hQU⟩ :=
    (isSpectralPair_iff_isProbabilityMeasure_and_spectralSum_eq_one μ U).mp hU
  obtain ⟨hν, hQV⟩ :=
    (isSpectralPair_iff_isProbabilityMeasure_and_spectralSum_eq_one ν V).mp hV
  have hprob : IsProbabilityMeasure ((μ.prod ν).map (prodEuclideanEquiv m n)) :=
    (Measure.isProbabilityMeasure_map_iff
      (prodEuclideanEquiv m n).continuous.measurable.aemeasurable).mpr inferInstance
  refine (isSpectralPair_iff_isProbabilityMeasure_and_spectralSum_eq_one _ _).mpr ⟨hprob, ?_⟩
  intro ζ
  let ξ := ((prodEuclideanEquiv m n).symm ζ).1
  let η := ((prodEuclideanEquiv m n).symm ζ).2
  let f : U → ℝ := fun u ↦ ‖fourierMeasure μ (ξ + u.val)‖ ^ 2
  let g : V → ℝ := fun v ↦ ‖fourierMeasure ν (η + v.val)‖ ^ 2
  have hf_sum : Summable f := summable_of_spectralSum_eq_one (hQU ξ)
  have hg_sum : Summable g := summable_of_spectralSum_eq_one (hQV η)
  have hf_norm : Summable (fun u ↦ ‖f u‖) := by
    simpa [f, Real.norm_of_nonneg (sq_nonneg _)] using hf_sum
  have hg_norm : Summable (fun v ↦ ‖g v‖) := by
    simpa [g, Real.norm_of_nonneg (sq_nonneg _)] using hg_sum
  have hprod_sum : (∑' u : U, f u) * (∑' v : V, g v) = ∑' p : U × V, f p.1 * g p.2 :=
    tsum_mul_tsum_of_summable_norm hf_norm hg_norm
  have h1 : (∑' u : U, f u) = 1 := by simpa [spectralSum_def, f] using hQU ξ
  have h2 : (∑' v : V, g v) = 1 := by simpa [spectralSum_def, g] using hQV η
  let e : U × V ≃ ↥(MeasureTheory.prodEuclideanSet U V) :=
    (Equiv.Set.prod U V).symm.trans
      (Equiv.Set.image (prodEuclideanEquiv m n) (U ×ˢ V) (prodEuclideanEquiv m n).injective)
  rw [spectralSum_def, ← e.tsum_eq]
  have htsum : (∑' p : ↑U × ↑V,
      ‖fourierMeasure ((μ.prod ν).map (prodEuclideanEquiv m n)) (ζ + (e p).val)‖ ^ 2) =
      ∑' p : ↑U × ↑V, f p.1 * g p.2 := by
    refine tsum_congr fun ⟨u, v⟩ ↦ ?_
    have he_val : (e (u, v)).val = prodEuclideanEquiv m n (u.val, v.val) := rfl
    rw [he_val, fourierMeasure_prod_map]
    have hfst : ((prodEuclideanEquiv m n).symm (ζ + prodEuclideanEquiv m n (u.val, v.val))).1 =
        ξ + u.val := by simp [ξ]
    have hsnd : ((prodEuclideanEquiv m n).symm (ζ + prodEuclideanEquiv m n (u.val, v.val))).2 =
        η + v.val := by simp [η]
    rw [hfst, hsnd, norm_mul, mul_pow]
  rw [htsum, ← hprod_sum, h1, h2, one_mul]

/-- **Product of spectral sets (Kolountzakis)**: if $E \subseteq \mathbb{R}^m$ and
$F \subseteq \mathbb{R}^n$ are spectral sets, then `prodEuclideanSet E F` is a spectral set in
$\mathbb{R}^{m + n}$. -/
theorem IsSpectralSet.prodEuclideanSet {m n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))} {F : Set (EuclideanSpace ℝ (Fin n))}
    (hE : IsSpectralSet E) (hF : IsSpectralSet F) :
    IsSpectralSet (MeasureTheory.prodEuclideanSet E F) := by
  obtain ⟨hE_meas, hE_pos, hE_fin, U, hU⟩ := isSpectralSet_iff.mp hE
  obtain ⟨hF_meas, hF_pos, hF_fin, V, hV⟩ := isSpectralSet_iff.mp hF
  refine isSpectralSet_iff.mpr
    ⟨MeasurableSet.prodEuclideanSet hE_meas hF_meas, ?_, ?_, MeasureTheory.prodEuclideanSet U V, ?_⟩
  · rw [volume_prodEuclideanSet]
    exact ENNReal.mul_pos hE_pos.ne' hF_pos.ne'
  · rw [volume_prodEuclideanSet]
    exact ENNReal.mul_lt_top hE_fin hF_fin
  · rw [normalized_restrict_prodEuclideanSet]
    exact IsSpectralPair.prodEuclideanSet hU hV

private lemma isSpectralPair_map_linearIsometryEquiv {d₁ d₂ : ℕ}
    (T : EuclideanSpace ℝ (Fin d₁) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₂))
    {μ : Measure (EuclideanSpace ℝ (Fin d₁))} {Λ : Set (EuclideanSpace ℝ (Fin d₁))}
    (h : IsSpectralPair μ Λ) : IsSpectralPair (μ.map T) (T '' Λ) := by
  have hμ := h.isProbabilityMeasure
  have hmap : IsProbabilityMeasure (μ.map T) :=
    (Measure.isProbabilityMeasure_map_iff T.continuous.measurable.aemeasurable).mpr hμ
  refine (isSpectralPair_iff_isProbabilityMeasure_and_spectralSum_eq_one _ _).mpr ⟨hmap, ?_⟩
  intro ζ
  let e : Λ ≃ ↥(T '' Λ) := Equiv.Set.image T Λ T.injective
  rw [spectralSum_def, ← e.tsum_eq]
  have hterm : ∀ l : Λ,
      ‖fourierMeasure (μ.map T) (ζ + (e l).val)‖ ^ 2 =
        ‖fourierMeasure μ (T.symm ζ + l.val)‖ ^ 2 := fun l ↦ by
    congr 1
    rw [fourierMeasure_def, fourierMeasure_def,
      integral_map T.continuous.measurable.aemeasurable (measurable_expChar _).aestronglyMeasurable]
    congr 1
    refine integral_congr_ae (ae_of_all μ fun x ↦ ?_)
    have he_val : (e l).val = T l.val := rfl
    dsimp only
    rw [he_val, expChar_def, expChar_def]
    congr 2
    rw [← T.inner_map_map (T.symm ζ + l.val) x, map_add, T.apply_symm_apply]
  simp_rw [hterm]
  exact ((isSpectralPair_iff_isProbabilityMeasure_and_spectralSum_eq_one μ Λ).mp h).2 (T.symm ζ)

private lemma isSpectralSet_image_linearIsometryEquiv {d₁ d₂ : ℕ}
    (T : EuclideanSpace ℝ (Fin d₁) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₂))
    {S : Set (EuclideanSpace ℝ (Fin d₁))} :
    IsSpectralSet (T '' S) ↔ IsSpectralSet S := by
  have haux : ∀ {a b : ℕ} (L : EuclideanSpace ℝ (Fin a) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin b))
      {A : Set (EuclideanSpace ℝ (Fin a))}, IsSpectralSet A → IsSpectralSet (L '' A) := by
    intro a b L A hA
    obtain ⟨hA_meas, hA_pos, hA_fin, Λ, hΛ⟩ := isSpectralSet_iff.mp hA
    let eL : EuclideanSpace ℝ (Fin a) ≃ᵐ EuclideanSpace ℝ (Fin b) :=
      L.toHomeomorph.toMeasurableEquiv
    have hmpL : MeasurePreserving eL volume volume := L.measurePreserving
    have hvol : volume (L '' A) = volume A := by
      rw [show L '' A = eL.symm ⁻¹' A from eL.image_eq_preimage_symm A]
      exact hmpL.symm.measure_preimage_emb eL.symm.measurableEmbedding A
    have hrest : (volume (L '' A))⁻¹ • volume.restrict (L '' A) =
        ((volume A)⁻¹ • volume.restrict A).map L := by
      rw [hvol, Measure.map_smul _ L.continuous.measurable.aemeasurable,
        (L.measurePreserving.restrict_image_emb L.toHomeomorph.measurableEmbedding A).map_eq]
    refine isSpectralSet_iff.mpr
      ⟨eL.measurableSet_image.mpr hA_meas, hvol ▸ hA_pos, hvol ▸ hA_fin, L '' Λ, ?_⟩
    rw [hrest]
    exact isSpectralPair_map_linearIsometryEquiv L hΛ
  refine ⟨fun h ↦ ?_, haux T⟩
  have himg : T.symm '' (T '' S) = S := by ext x; simp
  rw [← himg]
  exact haux T.symm h

private def prodZeroLeftIsometry (n : ℕ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (0 + n)) where
  toLinearEquiv :=
    { toFun y := prodEuclideanEquiv 0 n (0, y)
      invFun z := ((prodEuclideanEquiv 0 n).symm z).2
      left_inv y := by simp
      right_inv z := by
        have hpair : (prodEuclideanEquiv 0 n).symm z =
            ((0 : EuclideanSpace ℝ (Fin 0)), ((prodEuclideanEquiv 0 n).symm z).2) :=
          Prod.ext (Subsingleton.elim _ 0) rfl
        conv_rhs => rw [← (prodEuclideanEquiv 0 n).apply_symm_apply z]
        exact congrArg (prodEuclideanEquiv 0 n) hpair.symm
      map_add' y₁ y₂ := by
        simpa using (prodEuclideanEquiv 0 n).map_add (0, y₁) (0, y₂)
      map_smul' c y := by
        simpa using (prodEuclideanEquiv 0 n).map_smul c (0, y) }
  norm_map' y := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← @real_inner_self_eq_norm_sq (EuclideanSpace ℝ (Fin (0 + n))),
      ← @real_inner_self_eq_norm_sq (EuclideanSpace ℝ (Fin n))]
    change ⟪prodEuclideanEquiv 0 n (0, y), prodEuclideanEquiv 0 n (0, y)⟫_ℝ = ⟪y, y⟫_ℝ
    rw [inner_prodEuclideanEquiv]
    simp

private def prodZeroRightIsometry (m : ℕ) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 0)) where
  toLinearEquiv :=
    { toFun x := prodEuclideanEquiv m 0 (x, 0)
      invFun z := ((prodEuclideanEquiv m 0).symm z).1
      left_inv x := by simp
      right_inv z := by
        have hpair : (prodEuclideanEquiv m 0).symm z =
            (((prodEuclideanEquiv m 0).symm z).1, (0 : EuclideanSpace ℝ (Fin 0))) :=
          Prod.ext rfl (Subsingleton.elim _ 0)
        conv_rhs => rw [← (prodEuclideanEquiv m 0).apply_symm_apply z]
        exact congrArg (prodEuclideanEquiv m 0) hpair.symm
      map_add' x₁ x₂ := by
        simpa using (prodEuclideanEquiv m 0).map_add (x₁, 0) (x₂, 0)
      map_smul' c x := by
        simpa using (prodEuclideanEquiv m 0).map_smul c (x, 0) }
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← @real_inner_self_eq_norm_sq (EuclideanSpace ℝ (Fin (m + 0))),
      ← @real_inner_self_eq_norm_sq (EuclideanSpace ℝ (Fin m))]
    change ⟪prodEuclideanEquiv m 0 (x, 0), prodEuclideanEquiv m 0 (x, 0)⟫_ℝ = ⟪x, x⟫_ℝ
    rw [inner_prodEuclideanEquiv]
    simp

/-- In dimension zero, a set is spectral if and only if it is nonempty (hence equals `{0}`). -/
private lemma isSpectralSet_zero_iff_nonempty (E : Set (EuclideanSpace ℝ (Fin 0))) :
    IsSpectralSet E ↔ E.Nonempty := by
  constructor
  · intro h
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty.mp hne] at h
    exact not_isSpectralSet_empty h
  · rintro ⟨x, hx⟩
    have huniv : E = unitCube 0 := by
      ext y; simp only [mem_unitCube_iff, IsEmpty.forall_iff, iff_true]
      exact Subsingleton.elim x y ▸ hx
    rw [huniv]
    exact isSpectralSet_unitCube 0

/-- Base-case equivalence for $m = 0$: `prodEuclideanSet {0} F` is spectral if and only if `F` is
spectral. -/
theorem isSpectralSet_prodEuclideanSet_iff_zero_left {n : ℕ}
    (F : Set (EuclideanSpace ℝ (Fin n))) :
    IsSpectralSet (prodEuclideanSet ({0} : Set (EuclideanSpace ℝ (Fin 0))) F) ↔
      IsSpectralSet F := by
  have himg : prodEuclideanSet ({0} : Set (EuclideanSpace ℝ (Fin 0))) F =
      prodZeroLeftIsometry n '' F := by
    ext z
    simp only [prodEuclideanSet_mem_iff, Set.mem_singleton_iff, Set.mem_image]
    refine ⟨fun ⟨_, h2⟩ ↦ ⟨((prodEuclideanEquiv 0 n).symm z).2, h2, ?_⟩, fun ⟨y, hy, hyz⟩ ↦ ?_⟩
    · change prodEuclideanEquiv 0 n (0, ((prodEuclideanEquiv 0 n).symm z).2) = z
      have hpair : (prodEuclideanEquiv 0 n).symm z =
          ((0 : EuclideanSpace ℝ (Fin 0)), ((prodEuclideanEquiv 0 n).symm z).2) :=
        Prod.ext (Subsingleton.elim _ 0) rfl
      conv_rhs => rw [← (prodEuclideanEquiv 0 n).apply_symm_apply z]
      exact congrArg (prodEuclideanEquiv 0 n) hpair.symm
    · rw [← hyz]
      change ((prodEuclideanEquiv 0 n).symm (prodEuclideanEquiv 0 n (0, y))).1 = 0 ∧
        ((prodEuclideanEquiv 0 n).symm (prodEuclideanEquiv 0 n (0, y))).2 ∈ F
      simpa using hy
  rw [himg, isSpectralSet_image_linearIsometryEquiv]

/-- Base-case equivalence for $n = 0$: `prodEuclideanSet E {0}` is spectral if and only if `E` is
spectral. -/
theorem isSpectralSet_prodEuclideanSet_iff_zero_right {m : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin m))) :
    IsSpectralSet (prodEuclideanSet E ({0} : Set (EuclideanSpace ℝ (Fin 0)))) ↔
      IsSpectralSet E := by
  have himg : prodEuclideanSet E ({0} : Set (EuclideanSpace ℝ (Fin 0))) =
      prodZeroRightIsometry m '' E := by
    ext z
    simp only [prodEuclideanSet_mem_iff, Set.mem_singleton_iff, Set.mem_image]
    refine ⟨fun ⟨h1, _⟩ ↦ ⟨((prodEuclideanEquiv m 0).symm z).1, h1, ?_⟩, fun ⟨x, hx, hxz⟩ ↦ ?_⟩
    · change prodEuclideanEquiv m 0 (((prodEuclideanEquiv m 0).symm z).1, 0) = z
      have hpair : (prodEuclideanEquiv m 0).symm z =
          (((prodEuclideanEquiv m 0).symm z).1, (0 : EuclideanSpace ℝ (Fin 0))) :=
        Prod.ext rfl (Subsingleton.elim _ 0)
      conv_rhs => rw [← (prodEuclideanEquiv m 0).apply_symm_apply z]
      exact congrArg (prodEuclideanEquiv m 0) hpair.symm
    · rw [← hxz]
      change ((prodEuclideanEquiv m 0).symm (prodEuclideanEquiv m 0 (x, 0))).1 ∈ E ∧
        ((prodEuclideanEquiv m 0).symm (prodEuclideanEquiv m 0 (x, 0))).2 = 0
      simpa using hx
  rw [himg, isSpectralSet_image_linearIsometryEquiv]

/-- **Kolountzakis's product spectrality conjecture**: a bounded Borel set
$E \times F \subseteq \mathbb{R}^{m + n}$ is spectral if and only if both $E \subseteq \mathbb{R}^m$
and $F \subseteq \mathbb{R}^n$ are spectral. Formalized strictly as a standard-axiom `Prop`
predicate. -/
def ProductSpectralityConjecture (m n : ℕ) : Prop :=
  ∀ (E : Set (EuclideanSpace ℝ (Fin m))) (F : Set (EuclideanSpace ℝ (Fin n))),
    Bornology.IsBounded E → MeasurableSet E →
    Bornology.IsBounded F → MeasurableSet F →
    (IsSpectralSet (prodEuclideanSet E F) ↔ IsSpectralSet E ∧ IsSpectralSet F)

lemma productSpectralityConjecture_def (m n : ℕ) :
    ProductSpectralityConjecture m n =
      (∀ (E : Set (EuclideanSpace ℝ (Fin m))) (F : Set (EuclideanSpace ℝ (Fin n))),
        Bornology.IsBounded E → MeasurableSet E →
        Bornology.IsBounded F → MeasurableSet F →
        (IsSpectralSet (prodEuclideanSet E F) ↔ IsSpectralSet E ∧ IsSpectralSet F)) := by rfl

@[simp, grind =] lemma productSpectralityConjecture_iff {m n : ℕ} :
    ProductSpectralityConjecture m n ↔
      ∀ (E : Set (EuclideanSpace ℝ (Fin m))) (F : Set (EuclideanSpace ℝ (Fin n))),
        Bornology.IsBounded E → MeasurableSet E →
        Bornology.IsBounded F → MeasurableSet F →
        (IsSpectralSet (prodEuclideanSet E F) ↔ IsSpectralSet E ∧ IsSpectralSet F) := by
  rw [productSpectralityConjecture_def]

/-- Unconditional base case of the product spectrality conjecture when $m = 0$. -/
theorem productSpectralityConjecture_zero_left (n : ℕ) :
    ProductSpectralityConjecture 0 n := by
  rw [productSpectralityConjecture_iff]
  intro E F _ _ _ _
  rcases E.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · have hE : prodEuclideanSet (∅ : Set (EuclideanSpace ℝ (Fin 0))) F = ∅ := by
      rw [prodEuclideanSet_def]; simp
    rw [hE]
    simp [not_isSpectralSet_empty]
  · have hE : E = {0} := by
      ext y; simp only [Set.mem_singleton_iff]
      exact ⟨fun _ ↦ Subsingleton.elim y 0, fun hy ↦ hy ▸ Subsingleton.elim x 0 ▸ hx⟩
    rw [hE, isSpectralSet_prodEuclideanSet_iff_zero_left,
      isSpectralSet_zero_iff_nonempty ({0} : Set (EuclideanSpace ℝ (Fin 0)))]
    simp

/-- Unconditional base case of the product spectrality conjecture when $n = 0$. -/
theorem productSpectralityConjecture_zero_right (m : ℕ) :
    ProductSpectralityConjecture m 0 := by
  rw [productSpectralityConjecture_iff]
  intro E F _ _ _ _
  rcases F.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · have hF : prodEuclideanSet E (∅ : Set (EuclideanSpace ℝ (Fin 0))) = ∅ := by
      rw [prodEuclideanSet_def]; simp
    rw [hF]
    simp [not_isSpectralSet_empty]
  · have hF : F = {0} := by
      ext z; simp only [Set.mem_singleton_iff]
      exact ⟨fun _ ↦ Subsingleton.elim z 0, fun hz ↦ hz ▸ Subsingleton.elim y 0 ▸ hy⟩
    rw [hF, isSpectralSet_prodEuclideanSet_iff_zero_right,
      isSpectralSet_zero_iff_nonempty ({0} : Set (EuclideanSpace ℝ (Fin 0)))]
    simp

end ProductSpectrality

/-! ### 3. Weak Tiling of Product Sets -/

section ProductWeakTiling

private lemma isFiniteMeasureOnCompacts_prod {m n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} {ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsFiniteMeasureOnCompacts μ) (hν : IsFiniteMeasureOnCompacts ν) :
    IsFiniteMeasureOnCompacts (μ.prod ν) := ⟨fun K hK ↦ by
  have hK₁ : IsCompact (Prod.fst '' K) := hK.image continuous_fst
  have hK₂ : IsCompact (Prod.snd '' K) := hK.image continuous_snd
  have hsub : K ⊆ (Prod.fst '' K) ×ˢ (Prod.snd '' K) :=
    fun p hp ↦ ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩
  have : IsFiniteMeasureOnCompacts μ := hμ
  have : IsFiniteMeasureOnCompacts ν := hν
  calc (μ.prod ν) K ≤ (μ.prod ν) ((Prod.fst '' K) ×ˢ (Prod.snd '' K)) := measure_mono hsub
    _ = μ (Prod.fst '' K) * ν (Prod.snd '' K) := Measure.prod_prod _ _
    _ < ⊤ := ENNReal.mul_lt_top hK₁.measure_lt_top hK₂.measure_lt_top⟩

private lemma isFiniteMeasureOnCompacts_dirac_zero (d : ℕ) :
    IsFiniteMeasureOnCompacts (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) := ⟨fun K _ ↦
  (measure_mono (Set.subset_univ K)).trans_lt (by simp)⟩

private lemma isFiniteMeasureOnCompacts_add_local {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] {μ ν : Measure α}
    (hμ : IsFiniteMeasureOnCompacts μ) (hν : IsFiniteMeasureOnCompacts ν) :
    IsFiniteMeasureOnCompacts (μ + ν) := ⟨fun K hK ↦ by
  have : IsFiniteMeasureOnCompacts μ := hμ
  have : IsFiniteMeasureOnCompacts ν := hν
  rw [add_apply]
  exact ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top, hK.measure_lt_top⟩⟩

/-- **Product weak tiling (sufficient direction)**: if $E \subseteq \mathbb{R}^m$ and
$F \subseteq \mathbb{R}^n$ both weakly tile their complements, then `prodEuclideanSet E F`
weakly tiles its complement in $\mathbb{R}^{m + n}$. -/
theorem WeaklyTilesComplement.prodEuclideanSet {m n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))} {F : Set (EuclideanSpace ℝ (Fin n))}
    (hE : WeaklyTilesComplement E) (hF : WeaklyTilesComplement F) :
    WeaklyTilesComplement (prodEuclideanSet E F) := by
  obtain ⟨μ, hμ⟩ := weaklyTilesComplement_iff.mp hE
  obtain ⟨hE_meas, hμ_fin, hμ_ae⟩ := weaklyTilesComplementWith_iff.mp hμ
  obtain ⟨ν, hν⟩ := weaklyTilesComplement_iff.mp hF
  obtain ⟨hF_meas, hν_fin, hν_ae⟩ := weaklyTilesComplementWith_iff.mp hν
  have : IsFiniteMeasureOnCompacts μ := hμ_fin
  have : IsFiniteMeasureOnCompacts ν := hν_fin
  let δm : Measure (EuclideanSpace ℝ (Fin m)) := Measure.dirac 0
  let δn : Measure (EuclideanSpace ℝ (Fin n)) := Measure.dirac 0
  let σ₀ : Measure (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :=
    μ.prod ν + μ.prod δn + δm.prod ν
  have hσ₀_fin : IsFiniteMeasureOnCompacts σ₀ :=
    isFiniteMeasureOnCompacts_add_local
      (isFiniteMeasureOnCompacts_add_local
        (isFiniteMeasureOnCompacts_prod hμ_fin hν_fin)
        (isFiniteMeasureOnCompacts_prod hμ_fin (isFiniteMeasureOnCompacts_dirac_zero n)))
      (isFiniteMeasureOnCompacts_prod (isFiniteMeasureOnCompacts_dirac_zero m) hν_fin)
  let σ : Measure (EuclideanSpace ℝ (Fin (m + n))) := σ₀.map (prodEuclideanEquiv m n)
  have hσ_fin : IsFiniteMeasureOnCompacts σ := ⟨fun K hK ↦ by
    have : IsFiniteMeasureOnCompacts σ₀ := hσ₀_fin
    have hK' : IsCompact ((prodEuclideanEquiv m n) ⁻¹' K) := by
      have heq : (prodEuclideanEquiv m n) ⁻¹' K = (prodEuclideanEquiv m n).symm '' K := by
        ext p
        exact ⟨fun hp ↦ ⟨_, hp, by simp⟩, fun ⟨x, hx, h⟩ ↦ h ▸ by simpa using hx⟩
      rw [heq]
      exact hK.image (prodEuclideanEquiv m n).symm.continuous
    rw [Measure.map_apply (prodEuclideanEquiv m n).continuous.measurable hK.measurableSet]
    exact hK'.measure_lt_top⟩
  refine weaklyTilesComplement_iff.mpr ⟨σ, weaklyTilesComplementWith_iff.mpr
    ⟨MeasurableSet.prodEuclideanSet hE_meas hF_meas, hσ_fin, ?_⟩⟩
  have hmp : MeasurePreserving (prodEuclideanMeasEquiv m n)
      ((volume : Measure (EuclideanSpace ℝ (Fin m))).prod
        (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (volume : Measure (EuclideanSpace ℝ (Fin (m + n)))) :=
    measurePreserving_prodEuclideanEquiv m n
  have hae_fst : ∀ᵐ p ∂((volume : Measure (EuclideanSpace ℝ (Fin m))).prod
      (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      μ {u | p.1 - u ∈ E} = Eᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 :=
    Measure.quasiMeasurePreserving_fst.ae hμ_ae
  have hae_snd : ∀ᵐ p ∂((volume : Measure (EuclideanSpace ℝ (Fin m))).prod
      (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      ν {v | p.2 - v ∈ F} = Fᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 :=
    Measure.quasiMeasurePreserving_snd.ae hν_ae
  have hae_prod : ∀ᵐ p ∂((volume : Measure (EuclideanSpace ℝ (Fin m))).prod
      (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      σ {w | prodEuclideanEquiv m n p - w ∈ MeasureTheory.prodEuclideanSet E F} =
        (MeasureTheory.prodEuclideanSet E F)ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞))
          (prodEuclideanEquiv m n p) := by
    filter_upwards [hae_fst, hae_snd] with p hx hy
    have hset : prodEuclideanEquiv m n ⁻¹'
        {w | prodEuclideanEquiv m n p - w ∈ MeasureTheory.prodEuclideanSet E F} =
        {u | p.1 - u ∈ E} ×ˢ {v | p.2 - v ∈ F} := by
      ext q
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, prodEuclideanSet_mem_iff, Set.mem_prod,
        ← map_sub, ContinuousLinearEquiv.symm_apply_apply, Prod.fst_sub, Prod.snd_sub]
    have hm_set : MeasurableSet
        {w | prodEuclideanEquiv m n p - w ∈ MeasureTheory.prodEuclideanSet E F} :=
      (MeasurableSet.prodEuclideanSet hE_meas hF_meas).preimage
        (measurable_const.sub measurable_id)
    have hm_u : MeasurableSet {u | p.1 - u ∈ E} :=
      hE_meas.preimage (measurable_const.sub measurable_id)
    have hm_v : MeasurableSet {v | p.2 - v ∈ F} :=
      hF_meas.preimage (measurable_const.sub measurable_id)
    have hσ_eq : σ {w | prodEuclideanEquiv m n p - w ∈ MeasureTheory.prodEuclideanSet E F} =
        μ {u | p.1 - u ∈ E} * ν {v | p.2 - v ∈ F} +
          μ {u | p.1 - u ∈ E} * δn {v | p.2 - v ∈ F} +
          δm {u | p.1 - u ∈ E} * ν {v | p.2 - v ∈ F} := by
      dsimp only [σ]
      rw [Measure.map_apply (prodEuclideanEquiv m n).continuous.measurable hm_set, hset]
      simp only [σ₀, add_apply, Measure.prod_prod]
    rw [hσ_eq, hx, hy, Measure.dirac_apply' _ hm_u, Measure.dirac_apply' _ hm_v]
    classical
    by_cases hp1 : p.1 ∈ E <;> by_cases hp2 : p.2 ∈ F <;>
      simp [hp1, hp2, prodEuclideanSet_mem_iff]
  filter_upwards [hmp.symm.quasiMeasurePreserving.ae hae_prod] with z hz
  simpa [prodEuclideanMeasEquiv] using hz

private lemma weaklyTilesComplement_prod_pullback {m n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))} {F : Set (EuclideanSpace ℝ (Fin n))}
    (hmeasE : MeasurableSet E) (hmeasF : MeasurableSet F)
    (h : WeaklyTilesComplement (prodEuclideanSet E F)) :
    ∃ σ₀ : Measure (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)),
      IsFiniteMeasureOnCompacts σ₀ ∧
      ∀ᵐ p ∂((volume : Measure (EuclideanSpace ℝ (Fin m))).prod
        (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        σ₀ {q | p.1 - q.1 ∈ E ∧ p.2 - q.2 ∈ F} =
          (E ×ˢ F)ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) p := by
  obtain ⟨σ, hσ⟩ := weaklyTilesComplement_iff.mp h
  obtain ⟨_, hσ_fin, hσ_ae⟩ := weaklyTilesComplementWith_iff.mp hσ
  let σ₀ : Measure (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :=
    σ.map (prodEuclideanEquiv m n).symm
  have hσ₀_fin : IsFiniteMeasureOnCompacts σ₀ := ⟨fun K hK ↦ by
    have : IsFiniteMeasureOnCompacts σ := hσ_fin
    have hK' : IsCompact (prodEuclideanEquiv m n '' K) :=
      hK.image (prodEuclideanEquiv m n).continuous
    have hpre : (prodEuclideanEquiv m n).symm ⁻¹' K = prodEuclideanEquiv m n '' K := by
      ext z
      refine ⟨fun hz ↦ ⟨(prodEuclideanEquiv m n).symm z, hz,
        (prodEuclideanEquiv m n).apply_symm_apply z⟩, ?_⟩
      rintro ⟨p, hp, rfl⟩
      simpa using hp
    rw [Measure.map_apply (prodEuclideanEquiv m n).symm.continuous.measurable hK.measurableSet,
      hpre]
    exact hK'.measure_lt_top⟩
  refine ⟨σ₀, hσ₀_fin, ?_⟩
  filter_upwards [(measurePreserving_prodEuclideanEquiv m n).quasiMeasurePreserving.ae hσ_ae]
    with p hp
  have hm_prod : MeasurableSet {q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) |
      p.1 - q.1 ∈ E ∧ p.2 - q.2 ∈ F} :=
    (hmeasE.preimage (measurable_const.sub measurable_fst)).inter
      (hmeasF.preimage (measurable_const.sub measurable_snd))
  have hpre : (prodEuclideanEquiv m n).symm ⁻¹'
      {q | p.1 - q.1 ∈ E ∧ p.2 - q.2 ∈ F} =
      {w | prodEuclideanEquiv m n p - w ∈ prodEuclideanSet E F} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, prodEuclideanSet_mem_iff, map_sub,
      ContinuousLinearEquiv.symm_apply_apply, Prod.fst_sub, Prod.snd_sub]
  have hind : (E ×ˢ F)ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) p =
      (prodEuclideanSet E F)ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (prodEuclideanEquiv m n p) := by
    by_cases hp1 : p.1 ∈ E <;> by_cases hp2 : p.2 ∈ F <;>
      simp [hp1, hp2, prodEuclideanSet_mem_iff]
  rw [hind, ← hp]
  dsimp only [σ₀]
  rw [Measure.map_apply (prodEuclideanEquiv m n).symm.continuous.measurable hm_prod, hpre]

private lemma weaklyTilesComplement_left_of_prodEuclideanSet {m n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))} {F : Set (EuclideanSpace ℝ (Fin n))}
    (hmeasE : MeasurableSet E) (hbddF : Bornology.IsBounded F) (hmeasF : MeasurableSet F)
    (h : WeaklyTilesComplement (prodEuclideanSet E F)) : WeaklyTilesComplement E := by
  have hvol_pos : 0 < volume (prodEuclideanSet E F) := h.volume_pos
  rw [volume_prodEuclideanSet] at hvol_pos
  have hF_pos : 0 < volume F := pos_iff_ne_zero.mpr (right_ne_zero_of_mul hvol_pos.ne')
  obtain ⟨σ₀, hσ₀_fin, hae_p⟩ := weaklyTilesComplement_prod_pullback hmeasE hmeasF h
  have hae_swap : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin m))),
        σ₀ {q | x - q.1 ∈ E ∧ y - q.2 ∈ F} =
          (E ×ˢ F)ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hae_p)
  have hy_ex : ∃ y₀ ∈ F, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin m))),
      σ₀ {q | x - q.1 ∈ E ∧ y₀ - q.2 ∈ F} =
        (E ×ˢ F)ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y₀) := by
    by_contra hnone
    have hsub : F ⊆ {y : EuclideanSpace ℝ (Fin n) |
        ¬∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin m))),
          σ₀ {q | x - q.1 ∈ E ∧ y - q.2 ∈ F} =
            (E ×ˢ F)ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)} :=
      fun y hy h ↦ hnone ⟨y, hy, h⟩
    exact hF_pos.ne' (measure_mono_null hsub (ae_iff.mp hae_swap))
  obtain ⟨y₀, hy₀F, hy₀_ae⟩ := hy_ex
  let S : Set (EuclideanSpace ℝ (Fin n)) := {v | y₀ - v ∈ F}
  have hS_meas : MeasurableSet S := hmeasF.preimage (measurable_const.sub measurable_id)
  let μ : Measure (EuclideanSpace ℝ (Fin m)) := (σ₀.restrict (Set.univ ×ˢ S)).map Prod.fst
  obtain ⟨R, hR⟩ := hbddF.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hS_sub : S ⊆ closedBall y₀ R := fun v hv ↦ by
    have hv' := hR hv
    rw [mem_closedBall, dist_zero_right] at hv'
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact hv'
  have hμ_fin : IsFiniteMeasureOnCompacts μ := ⟨fun K hK ↦ by
    have : IsFiniteMeasureOnCompacts σ₀ := hσ₀_fin
    have hK_prod : IsCompact (K ×ˢ closedBall y₀ R) := hK.prod (isCompact_closedBall y₀ R)
    rw [Measure.map_apply measurable_fst hK.measurableSet,
      Measure.restrict_apply (measurable_fst hK.measurableSet)]
    have hsub : (Prod.fst ⁻¹' K) ∩ (Set.univ ×ˢ S) ⊆ K ×ˢ closedBall y₀ R := by
      rintro ⟨u, v⟩ ⟨huK, _, hvS⟩
      exact ⟨huK, hS_sub hvS⟩
    exact (measure_mono hsub).trans_lt hK_prod.measure_lt_top⟩
  refine weaklyTilesComplement_iff.mpr
    ⟨μ, weaklyTilesComplementWith_iff.mpr ⟨hmeasE, hμ_fin, ?_⟩⟩
  filter_upwards [hy₀_ae] with x hx
  have hm_x : MeasurableSet {u | x - u ∈ E} :=
    hmeasE.preimage (measurable_const.sub measurable_id)
  have hset_x : (Prod.fst ⁻¹' {u | x - u ∈ E}) ∩ (Set.univ ×ˢ S) =
      {q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) |
        x - q.1 ∈ E ∧ y₀ - q.2 ∈ F} := by
    ext ⟨u, v⟩; simp [S]
  have hind_x : (E ×ˢ F)ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y₀) =
      Eᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
    by_cases hxE : x ∈ E <;> simp [hxE, hy₀F]
  dsimp only [μ]
  rw [Measure.map_apply measurable_fst hm_x, Measure.restrict_apply (measurable_fst hm_x),
    hset_x, hx, hind_x]

private lemma weaklyTilesComplement_right_of_prodEuclideanSet {m n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))} {F : Set (EuclideanSpace ℝ (Fin n))}
    (hbddE : Bornology.IsBounded E) (hmeasE : MeasurableSet E) (hmeasF : MeasurableSet F)
    (h : WeaklyTilesComplement (prodEuclideanSet E F)) : WeaklyTilesComplement F := by
  have hvol_pos : 0 < volume (prodEuclideanSet E F) := h.volume_pos
  rw [volume_prodEuclideanSet] at hvol_pos
  have hE_pos : 0 < volume E := pos_iff_ne_zero.mpr (left_ne_zero_of_mul hvol_pos.ne')
  obtain ⟨σ₀, hσ₀_fin, hae_p⟩ := weaklyTilesComplement_prod_pullback hmeasE hmeasF h
  have hae_xy : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin m))),
      ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
        σ₀ {q | x - q.1 ∈ E ∧ y - q.2 ∈ F} =
          (E ×ˢ F)ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) :=
    Measure.ae_ae_of_ae_prod hae_p
  have hx_ex : ∃ x₀ ∈ E, ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      σ₀ {q | x₀ - q.1 ∈ E ∧ y - q.2 ∈ F} =
        (E ×ˢ F)ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₀, y) := by
    by_contra hnone
    have hsub : E ⊆ {x : EuclideanSpace ℝ (Fin m) |
        ¬∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
          σ₀ {q | x - q.1 ∈ E ∧ y - q.2 ∈ F} =
            (E ×ˢ F)ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)} :=
      fun x hx h ↦ hnone ⟨x, hx, h⟩
    exact hE_pos.ne' (measure_mono_null hsub (ae_iff.mp hae_xy))
  obtain ⟨x₀, hx₀E, hx₀_ae⟩ := hx_ex
  let S : Set (EuclideanSpace ℝ (Fin m)) := {u | x₀ - u ∈ E}
  have hS_meas : MeasurableSet S := hmeasE.preimage (measurable_const.sub measurable_id)
  let ν : Measure (EuclideanSpace ℝ (Fin n)) := (σ₀.restrict (S ×ˢ Set.univ)).map Prod.snd
  obtain ⟨R, hR⟩ := hbddE.subset_closedBall (0 : EuclideanSpace ℝ (Fin m))
  have hS_sub : S ⊆ closedBall x₀ R := fun u hu ↦ by
    have hu' := hR hu
    rw [mem_closedBall, dist_zero_right] at hu'
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact hu'
  have hν_fin : IsFiniteMeasureOnCompacts ν := ⟨fun K hK ↦ by
    have : IsFiniteMeasureOnCompacts σ₀ := hσ₀_fin
    have hK_prod : IsCompact (closedBall x₀ R ×ˢ K) := (isCompact_closedBall x₀ R).prod hK
    rw [Measure.map_apply measurable_snd hK.measurableSet,
      Measure.restrict_apply (measurable_snd hK.measurableSet)]
    have hsub : (Prod.snd ⁻¹' K) ∩ (S ×ˢ Set.univ) ⊆ closedBall x₀ R ×ˢ K := by
      rintro ⟨u, v⟩ ⟨hvK, huS, _⟩
      exact ⟨hS_sub huS, hvK⟩
    exact (measure_mono hsub).trans_lt hK_prod.measure_lt_top⟩
  refine weaklyTilesComplement_iff.mpr
    ⟨ν, weaklyTilesComplementWith_iff.mpr ⟨hmeasF, hν_fin, ?_⟩⟩
  filter_upwards [hx₀_ae] with y hy
  have hm_y : MeasurableSet {v | y - v ∈ F} :=
    hmeasF.preimage (measurable_const.sub measurable_id)
  have hset_y : (Prod.snd ⁻¹' {v | y - v ∈ F}) ∩ (S ×ˢ Set.univ) =
      {q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) |
        x₀ - q.1 ∈ E ∧ y - q.2 ∈ F} := by
    ext ⟨u, v⟩; simp [S, and_comm]
  have hind_y : (E ×ˢ F)ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₀, y) =
      Fᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) y := by
    by_cases hyF : y ∈ F <;> simp [hyF, hx₀E]
  dsimp only [ν]
  rw [Measure.map_apply measurable_snd hm_y, Measure.restrict_apply (measurable_snd hm_y),
    hset_y, hy, hind_y]

/-- **Weak tiling of product sets (Kolountzakis–Lev–Matolcsi)**: for bounded Borel sets
$E \subseteq \mathbb{R}^m$ and $F \subseteq \mathbb{R}^n$, `prodEuclideanSet E F` weakly tiles its
complement in $\mathbb{R}^{m + n}$ if and only if both $E$ and $F$ weakly tile their complements. -/
theorem weaklyTilesComplement_prodEuclideanSet_iff {m n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))} {F : Set (EuclideanSpace ℝ (Fin n))}
    (hbddE : Bornology.IsBounded E) (hmeasE : MeasurableSet E)
    (hbddF : Bornology.IsBounded F) (hmeasF : MeasurableSet F) :
    WeaklyTilesComplement (prodEuclideanSet E F) ↔
      WeaklyTilesComplement E ∧ WeaklyTilesComplement F :=
  ⟨fun h ↦
    ⟨weaklyTilesComplement_left_of_prodEuclideanSet hmeasE hbddF hmeasF h,
     weaklyTilesComplement_right_of_prodEuclideanSet hbddE hmeasE hmeasF h⟩,
   fun ⟨hE, hF⟩ ↦ hE.prodEuclideanSet hF⟩

end ProductWeakTiling

end MeasureTheory
