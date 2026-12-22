module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.DolbeaultForm
public import PaperLib.Analysis.SeveralComplexVariablesDbar.WeightedKohnMorrey.Adjoint
public import PaperLib.Analysis.SeveralComplexVariablesDbar.WeightedKohnMorrey.Estimate

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Coordinate Bridge and Distributional Operators for `(0, q)`-Forms

Coordinate and multi-index bridge between `DolbeaultForm n q` on `EuclideanSpace ℂ (Fin n)` and
`Finset (Fin n) → (Fin n → ℂ) → ℂ`, general-degree distributional `∂̄` and `ϑ_φ` operators on open
subsets `U ⊆ ι → ℂ`, and the flat-weight `L²` Wirtinger derivative identity.

## Main declarations

* `Complex.piEquiv`, `Complex.piMeasEquiv`, `Complex.piMeasure`: Haar-preserving coordinate bridge
  between `EuclideanSpace ℂ (Fin n)` and `Fin n → ℂ`.
* `Complex.orderEmbEquivPowersetCard`, `Complex.liftDolbeaultForm`, `Complex.unliftDolbeaultForm`,
  `Complex.delBarCoeff_liftDolbeaultForm`,
  `Complex.sum_leviForm_signedFormSlice_eq_compoundCurvature`: exact multi-index and compound
  curvature identification.
* `Complex.HasWeakDelBarFormOn`, `Complex.HasWeakDelBarAdjOn`,
  `Complex.weightedDelBarAdj_single_exp_mul_conj_of_mem`,
  `Complex.weightedDelBarAdj_single_exp_mul_conj_of_notMem`: general-degree distributional
  operators on open sets `U ⊆ ι → ℂ`.
* `Complex.integral_norm_wirtingerDeriv_sq_eq_conjWirtingerDeriv_sq`: flat-weight (`φ = 0`)
  `L²` identity `∫ ‖∂_k F‖² = ∫ ‖∂̄_k F‖²` for compactly supported `C²` functions.
-/

@[expose] public section

open ComplexConjugate ContinuousLinearMap Filter Finset MeasureTheory Metric Set TauCeti
  TopologicalSpace
open scoped ContDiff ENNReal Matrix NNReal Topology

namespace Complex

/-! ### Coordinate and Multi-Index Bridge -/

section CoordinateBridge

/-- Continuous complex linear equivalence `EuclideanSpace ℂ (Fin n) ≃L[ℂ] (Fin n → ℂ)`. -/
noncomputable def piEquiv (n : ℕ) : EuclideanSpace ℂ (Fin n) ≃L[ℂ] (Fin n → ℂ) :=
  PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ ℂ)

/-- Measurable equivalence induced by `Complex.piEquiv`. -/
noncomputable def piMeasEquiv (n : ℕ) : EuclideanSpace ℂ (Fin n) ≃ᵐ (Fin n → ℂ) :=
  (piEquiv n).toHomeomorph.toMeasurableEquiv

/-- Pushforward additive Haar measure on `Fin n → ℂ` making `Complex.piMeasEquiv`
measure-preserving from `volume` on `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def piMeasure (n : ℕ) : Measure (Fin n → ℂ) :=
  Measure.map (piEquiv n) volume

instance isAddHaarMeasure_piMeasure (n : ℕ) : (piMeasure n).IsAddHaarMeasure :=
  (piEquiv n).isAddHaarMeasure_map volume

theorem measurePreserving_piMeasEquiv (n : ℕ) :
    MeasurePreserving (piMeasEquiv n) volume (piMeasure n) :=
  ⟨(piMeasEquiv n).measurable, rfl⟩

theorem measurePreserving_piMeasEquiv_symm (n : ℕ) :
    MeasurePreserving (piMeasEquiv n).symm (piMeasure n) volume :=
  (measurePreserving_piMeasEquiv n).symm (piMeasEquiv n)

@[simp]
theorem piEquiv_apply {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) : piEquiv n z = z.ofLp := rfl

@[simp]
theorem piEquiv_symm_apply {n : ℕ} (w : Fin n → ℂ) : (piEquiv n).symm w = WithLp.toLp 2 w := rfl

@[simp]
theorem piEquiv_single {n : ℕ} (j : Fin n) (c : ℂ) :
    piEquiv n (EuclideanSpace.single j c) = Pi.single j c := by
  ext k; simp [piEquiv_apply, PiLp.single_apply, Pi.single_apply]

theorem piEquiv_symm_single {n : ℕ} (j : Fin n) (c : ℂ) :
    (piEquiv n).symm (Pi.single j c) = EuclideanSpace.single j c := by
  apply (piEquiv n).injective; simp

/-- Image finset of an ordered multi-index `I : Fin k ↪o Fin n`. -/
def orderEmbToFinset {n k : ℕ} (I : Fin k ↪o Fin n) : Finset (Fin n) :=
  Finset.univ.image I

theorem orderEmbToFinset_def {n k : ℕ} (I : Fin k ↪o Fin n) :
    orderEmbToFinset I = Finset.univ.image I := rfl

theorem card_orderEmbToFinset {n k : ℕ} (I : Fin k ↪o Fin n) :
    (orderEmbToFinset I).card = k := by
  rw [orderEmbToFinset, Finset.card_image_of_injective _ I.injective, Finset.card_fin]

theorem orderEmbToFinset_mem_powersetCard {n k : ℕ} (I : Fin k ↪o Fin n) :
    orderEmbToFinset I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)) :=
  Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, card_orderEmbToFinset I⟩

/-- Canonical equivalence between ordered multi-indices `Fin k ↪o Fin n` and `k`-element subsets of
`Fin n`. -/
def orderEmbEquivPowersetCard (n k : ℕ) :
    (Fin k ↪o Fin n) ≃ {S : Finset (Fin n) // S ∈ Finset.powersetCard k Finset.univ} where
  toFun I := ⟨orderEmbToFinset I, orderEmbToFinset_mem_powersetCard I⟩
  invFun S := S.val.orderEmbOfFin (Finset.mem_powersetCard.1 S.property).2
  left_inv I :=
    (Finset.orderEmbOfFin_unique' (card_orderEmbToFinset I) fun r ↦
      Finset.mem_image.2 ⟨r, Finset.mem_univ _, rfl⟩).symm
  right_inv S := by
    ext x; simp [orderEmbToFinset, Finset.image_orderEmbOfFin_univ]

theorem orderEmbToFinset_removeOrderEmb {n q : ℕ} (I : Fin (q + 1) ↪o Fin n) (r : Fin (q + 1)) :
    orderEmbToFinset (removeOrderEmb I r) = (orderEmbToFinset I).erase (I r) := by
  ext j
  simp only [orderEmbToFinset, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase,
    removeOrderEmb_apply]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨fun h ↦ Fin.succAbove_ne r a (I.injective h), r.succAbove a, rfl⟩
  · rintro ⟨hne, s, rfl⟩
    have hsr : s ≠ r := fun h ↦ hne (congrArg I h)
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hsr
    exact ⟨a, rfl⟩

theorem card_filter_lt_orderEmbToFinset {n k : ℕ} (I : Fin k ↪o Fin n) (r : Fin k) :
    #{i ∈ orderEmbToFinset I | i < I r} = (r : ℕ) := by
  have hbij : #{s : Fin k | s < r} = #{i ∈ orderEmbToFinset I | i < I r} := by
    refine Finset.card_bij (fun s _ ↦ I s) ?_ ?_ ?_
    · intro s hs
      exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨s, Finset.mem_univ _, rfl⟩,
        I.strictMono (Finset.mem_filter.1 hs).2⟩
    · intro s₁ _ s₂ _ h; exact I.injective h
    · intro i hi
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hi).1
      exact ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        I.strictMono.lt_iff_lt.1 (Finset.mem_filter.1 hi).2⟩, rfl⟩
  rw [← hbij]
  have hfin : #{s : Fin k | s < r} = (Finset.range (r : ℕ)).card := by
    refine Finset.card_bij (fun s _ ↦ (s : ℕ)) ?_ ?_ ?_
    · intro s hs; exact Finset.mem_range.2 (Finset.mem_filter.1 hs).2
    · intro s₁ _ s₂ _ h; exact Fin.ext h
    · intro m hm
      have hmr : m < (r : ℕ) := Finset.mem_range.1 hm
      exact ⟨⟨m, hmr.trans r.isLt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hmr⟩, rfl⟩
  rw [hfin, Finset.card_range]

/-- Lift a `DolbeaultForm n q` on `EuclideanSpace ℂ (Fin n)` to a `Finset (Fin n)`-indexed form on
`Fin n → ℂ`. -/
noncomputable def liftDolbeaultForm {n q : ℕ} (f : DolbeaultForm n q) :
    Finset (Fin n) → (Fin n → ℂ) → ℂ :=
  fun S w ↦ if h : S.card = q then f (S.orderEmbOfFin h) ((piEquiv n).symm w) else 0

theorem liftDolbeaultForm_apply_of_card {n q : ℕ} (f : DolbeaultForm n q)
    {S : Finset (Fin n)} (hS : S.card = q) (w : Fin n → ℂ) :
    liftDolbeaultForm f S w = f (S.orderEmbOfFin hS) ((piEquiv n).symm w) := by
  simp only [liftDolbeaultForm, hS, ↓reduceDIte]

/-- Pull back a `Finset (Fin n)`-indexed form on `Fin n → ℂ` to a `DolbeaultForm n q` on
`EuclideanSpace ℂ (Fin n)`. -/
noncomputable def unliftDolbeaultForm {n q : ℕ} (g : Finset (Fin n) → (Fin n → ℂ) → ℂ) :
    DolbeaultForm n q :=
  fun I z ↦ g (orderEmbToFinset I) (piEquiv n z)

theorem unliftDolbeaultForm_apply {n q : ℕ} (g : Finset (Fin n) → (Fin n → ℂ) → ℂ)
    (I : Fin q ↪o Fin n) (z : EuclideanSpace ℂ (Fin n)) :
    unliftDolbeaultForm g I z = g (orderEmbToFinset I) (piEquiv n z) := rfl

theorem liftDolbeaultForm_orderEmbToFinset {n q : ℕ} (f : DolbeaultForm n q)
    (I : Fin q ↪o Fin n) (w : Fin n → ℂ) :
    liftDolbeaultForm f (orderEmbToFinset I) w = f I ((piEquiv n).symm w) := by
  have hcard : (orderEmbToFinset I).card = q := card_orderEmbToFinset I
  simp only [liftDolbeaultForm, hcard, ↓reduceDIte]
  have heq : (orderEmbToFinset I).orderEmbOfFin hcard = I :=
    (Finset.orderEmbOfFin_unique' hcard fun r ↦
      Finset.mem_image.2 ⟨r, Finset.mem_univ _, rfl⟩).symm
  rw [heq]

theorem unlift_liftDolbeaultForm {n q : ℕ} (f : DolbeaultForm n q) :
    unliftDolbeaultForm (liftDolbeaultForm f) = f := by
  ext I z
  simp [unliftDolbeaultForm, liftDolbeaultForm_orderEmbToFinset]

theorem sum_norm_sq_liftDolbeaultForm {n q : ℕ} (f : DolbeaultForm n q)
    (z : EuclideanSpace ℂ (Fin n)) :
    ∑ I ∈ powersetCard q (Finset.univ : Finset (Fin n)),
        ‖liftDolbeaultForm f I (piEquiv n z)‖ ^ 2 =
      ∑ I : Fin q ↪o Fin n, ‖f I z‖ ^ 2 := by
  rw [← Finset.sum_attach (powersetCard q (Finset.univ : Finset (Fin n)))]
  symm
  refine Fintype.sum_equiv (orderEmbEquivPowersetCard n q) _ _ fun I ↦ ?_
  change ‖f I z‖ ^ 2 = ‖liftDolbeaultForm f (orderEmbToFinset I) (piEquiv n z)‖ ^ 2
  rw [liftDolbeaultForm_orderEmbToFinset, (piEquiv n).symm_apply_apply]

theorem conjWirtingerDeriv_comp_piEquiv_symm {n : ℕ} {g : EuclideanSpace ℂ (Fin n) → ℂ}
    {z : EuclideanSpace ℂ (Fin n)} (j : Fin n) :
    conjWirtingerDeriv (fun w ↦ g ((piEquiv n).symm w)) (piEquiv n z) (Pi.single j 1) =
      dbarCoord g j z := by
  have he : HasFDerivAt (fun w : Fin n → ℂ ↦ (piEquiv n).symm w)
      ((piEquiv n).symm.toContinuousLinearMap.restrictScalars ℝ) (piEquiv n z) :=
    ((piEquiv n).symm.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt
  have hfd (v : Fin n → ℂ) :
      fderiv ℝ (fun w ↦ g ((piEquiv n).symm w)) (piEquiv n z) v =
        fderiv ℝ g z ((piEquiv n).symm v) := by
    by_cases hd : DifferentiableAt ℝ g z
    · have hcomp := hd.hasFDerivAt.comp (piEquiv n z)
        ((piEquiv n).symm_apply_apply z ▸ he)
      simpa [Function.comp_def] using congrArg (fun L ↦ L v) hcomp.fderiv
    · have hnd : ¬ DifferentiableAt ℝ (fun w ↦ g ((piEquiv n).symm w)) (piEquiv n z) := by
        intro h1
        apply hd
        have h2 := h1.comp z
          (((piEquiv n).toContinuousLinearMap.restrictScalars ℝ).differentiableAt)
        simpa [Function.comp_def] using h2
      rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd]
      simp
  rw [dbarCoord_def, conjWirtingerDeriv_apply, conjWirtingerDeriv_apply, hfd, hfd,
    map_smul, piEquiv_symm_single]

theorem delBarCoeff_liftDolbeaultForm {n q : ℕ} (f : DolbeaultForm n q)
    (I : Fin (q + 1) ↪o Fin n) (z : EuclideanSpace ℂ (Fin n)) :
    delBarCoeff (liftDolbeaultForm f) (orderEmbToFinset I) (piEquiv n z) = dbar f I z := by
  rw [delBarCoeff_def, dbar_apply]
  have hsum :
      ∑ j ∈ orderEmbToFinset I, (-1 : ℂ) ^ #{i ∈ orderEmbToFinset I | i < j} •
        conjWirtingerDeriv (liftDolbeaultForm f ((orderEmbToFinset I).erase j))
          (piEquiv n z) (Pi.single j 1) =
      ∑ r : Fin (q + 1), (-1 : ℂ) ^ #{i ∈ orderEmbToFinset I | i < I r} •
        conjWirtingerDeriv (liftDolbeaultForm f ((orderEmbToFinset I).erase (I r)))
          (piEquiv n z) (Pi.single (I r) 1) := by
    rw [orderEmbToFinset, Finset.sum_image fun a _ b _ h ↦ I.injective h]
  rw [hsum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [card_filter_lt_orderEmbToFinset I r, ← orderEmbToFinset_removeOrderEmb I r, smul_eq_mul]
  congr 1
  have hfn : liftDolbeaultForm f (orderEmbToFinset (removeOrderEmb I r)) =
      fun w ↦ f (removeOrderEmb I r) ((piEquiv n).symm w) :=
    funext fun w ↦ liftDolbeaultForm_orderEmbToFinset f (removeOrderEmb I r) w
  rw [hfn, conjWirtingerDeriv_comp_piEquiv_symm]

theorem leviForm_comp_piEquiv_symm {n : ℕ} {φ : EuclideanSpace ℂ (Fin n) → ℝ}
    {z : EuclideanSpace ℂ (Fin n)} (hφ : ContDiffAt ℝ 2 φ z) (v w : Fin n → ℂ) :
    leviForm (φ ∘ (piEquiv n).symm) (piEquiv n z) v w =
      star v ⬝ᵥ (leviMatrix φ z *ᵥ w) := by
  have hcomp := TauCeti.leviForm_comp_apply (f := φ) (g := (piEquiv n).symm)
    (b := piEquiv n z) (by simpa using hφ)
    ((piEquiv n).symm.toContinuousLinearMap.contDiff.contDiffAt) v w
  rw [hcomp, (piEquiv n).symm_apply_apply,
    show fderiv ℂ (⇑(piEquiv n).symm) (piEquiv n z) =
        (piEquiv n).symm.toContinuousLinearMap from
      (piEquiv n).symm.toContinuousLinearMap.fderiv,
    dotProduct_leviMatrix_mulVec]
  rfl

/-- Exact algebraic identification between the Morrey–Kohn–Hörmander Levi curvature sum over
`signedFormSlice` and the additive compound curvature matrix `compoundCurvatureMatrix (q + 1)`. -/
theorem sum_leviForm_signedFormSlice_eq_compoundCurvature {n q : ℕ}
    {φ : EuclideanSpace ℂ (Fin n) → ℝ} {z : EuclideanSpace ℂ (Fin n)}
    (hφ : ContDiffAt ℝ 2 φ z) (f : DolbeaultForm n (q + 1)) :
    ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
        leviForm (φ ∘ (piEquiv n).symm) (piEquiv n z)
          (signedFormSlice (liftDolbeaultForm f) K (piEquiv n z))
          (signedFormSlice (liftDolbeaultForm f) K (piEquiv n z)) =
      star (fun I ↦ f I z) ⬝ᵥ
        (compoundCurvatureMatrix (q := q + 1) φ z *ᵥ fun I ↦ f I z) := by
  let L := leviMatrix φ z
  have hK_eq (K : Finset (Fin n)) (hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n))) :
      leviForm (φ ∘ (piEquiv n).symm) (piEquiv n z)
          (signedFormSlice (liftDolbeaultForm f) K (piEquiv n z))
          (signedFormSlice (liftDolbeaultForm f) K (piEquiv n z)) =
        ∑ I : Fin (q + 1) ↪o Fin n, ∑ J : Fin (q + 1) ↪o Fin n,
          ∑ r : Fin (q + 1), ∑ s : Fin (q + 1),
            if orderEmbToFinset (removeOrderEmb I r) = K ∧
                orderEmbToFinset (removeOrderEmb J s) = K then
              conj (f I z) * ((-1 : ℂ) ^ ((r : ℕ) + (s : ℕ)) * L (I r) (J s) * f J z)
            else 0 := by
    rw [leviForm_comp_piEquiv_symm hφ]
    have hslice (j : Fin n) :
        signedFormSlice (liftDolbeaultForm f) K (piEquiv n z) j =
          ∑ I : Fin (q + 1) ↪o Fin n, ∑ r : Fin (q + 1),
            if orderEmbToFinset (removeOrderEmb I r) = K ∧ I r = j then
              (-1 : ℂ) ^ (r : ℕ) * f I z
            else 0 := by
      by_cases hj : j ∈ K
      · rw [signedFormSlice_of_mem _ _ hj]
        symm
        refine Finset.sum_eq_zero fun I _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
        split_ifs with hc
        · exfalso
          have hmem : I r ∈ (orderEmbToFinset I).erase (I r) := by
            rw [← orderEmbToFinset_removeOrderEmb I r, hc.1, hc.2]; exact hj
          exact (Finset.notMem_erase (I r) _) hmem
        · rfl
      · rw [signedFormSlice_of_notMem _ _ hj]
        have hcardK : K.card = q := (Finset.mem_powersetCard.1 hK).2
        have hcardI : (insert j K).card = q + 1 := by
          rw [Finset.card_insert_of_notMem hj, hcardK]
        let I₀ : Fin (q + 1) ↪o Fin n := (insert j K).orderEmbOfFin hcardI
        have hI₀_img : orderEmbToFinset I₀ = insert j K := by
          simp [orderEmbToFinset, I₀, Finset.image_orderEmbOfFin_univ]
        have hj_in : j ∈ orderEmbToFinset I₀ := by rw [hI₀_img]; exact Finset.mem_insert_self j K
        obtain ⟨r₀, _, hr₀⟩ := Finset.mem_image.1 hj_in
        have hrem₀ : orderEmbToFinset (removeOrderEmb I₀ r₀) = K := by
          rw [orderEmbToFinset_removeOrderEmb, hI₀_img, hr₀, Finset.erase_insert hj]
        have hsign : #{i ∈ K | i < j} = (r₀ : ℕ) := by
          rw [← card_filter_lt_orderEmbToFinset I₀ r₀, hI₀_img, hr₀]
          simp [Finset.filter_insert]
        have hlift : liftDolbeaultForm f (insert j K) (piEquiv n z) = f I₀ z := by
          rw [← hI₀_img, liftDolbeaultForm_orderEmbToFinset, (piEquiv n).symm_apply_apply]
        have huniq : ∀ I : Fin (q + 1) ↪o Fin n, ∀ r : Fin (q + 1),
            orderEmbToFinset (removeOrderEmb I r) = K ∧ I r = j → I = I₀ ∧ r = r₀ := by
          intro I r ⟨hrem, hir⟩
          have hI_img : orderEmbToFinset I = insert j K := by
            rw [← hrem, orderEmbToFinset_removeOrderEmb, ← hir,
              Finset.insert_erase (show I r ∈ orderEmbToFinset I from
                Finset.mem_image.2 ⟨r, Finset.mem_univ _, rfl⟩)]
          have hIeq : I = I₀ := by
            have := (orderEmbEquivPowersetCard n (q + 1)).injective
              (Subtype.ext (hI_img.trans hI₀_img.symm))
            exact this
          subst hIeq
          exact ⟨rfl, I₀.injective (hir.trans hr₀.symm)⟩
        rw [hlift, hsign]
        symm
        rw [Finset.sum_eq_single I₀ (fun I _ hIne ↦ Finset.sum_eq_zero fun r _ ↦ by
            split_ifs with hc
            · exact absurd (huniq I r hc).1 hIne
            · rfl) (by simp),
          Finset.sum_eq_single r₀ (fun r _ hrne ↦ by
            split_ifs with hc
            · exact absurd (huniq I₀ r hc).2 hrne
            · rfl) (by simp)]
        simp [hrem₀, hr₀]
    have hmul_sum (a : Fin n → ℂ) :
        ∑ j : Fin n, a j * signedFormSlice (liftDolbeaultForm f) K (piEquiv n z) j =
          ∑ J : Fin (q + 1) ↪o Fin n, ∑ s : Fin (q + 1),
            if orderEmbToFinset (removeOrderEmb J s) = K then
              (-1 : ℂ) ^ (s : ℕ) * a (J s) * f J z
            else 0 := by
      simp_rw [hslice, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hrem : orderEmbToFinset (removeOrderEmb J s) = K
      · simp only [hrem, true_and, ↓reduceIte]
        rw [Finset.sum_eq_single (J s) (fun j _ hj ↦ by simp [Ne.symm hj]) (by simp)]
        simp only [↓reduceIte]; ring
      · simp [hrem]
    have hconj_sum (b : Fin n → ℂ) :
        ∑ i : Fin n, conj (signedFormSlice (liftDolbeaultForm f) K (piEquiv n z) i) * b i =
          ∑ I : Fin (q + 1) ↪o Fin n, ∑ r : Fin (q + 1),
            if orderEmbToFinset (removeOrderEmb I r) = K then
              (-1 : ℂ) ^ (r : ℕ) * conj (f I z) * b (I r)
            else 0 := by
      simp_rw [hslice, map_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hrem : orderEmbToFinset (removeOrderEmb I r) = K
      · rw [Finset.sum_eq_single (I r) (fun i _ hi ↦ by simp [Ne.symm hi]) (by simp)]
        simp only [hrem, and_self, ↓reduceIte, map_mul, map_pow, map_neg, map_one]
      · simp [hrem]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, hmul_sum, hconj_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    have hpull (r : Fin (q + 1)) :
        (if orderEmbToFinset (removeOrderEmb I r) = K then
          (-1 : ℂ) ^ (r : ℕ) * conj (f I z) *
            ∑ J : Fin (q + 1) ↪o Fin n, ∑ s : Fin (q + 1),
              if orderEmbToFinset (removeOrderEmb J s) = K then
                (-1 : ℂ) ^ (s : ℕ) * L (I r) (J s) * f J z
              else 0
        else 0) =
        ∑ J : Fin (q + 1) ↪o Fin n, ∑ s : Fin (q + 1),
          if orderEmbToFinset (removeOrderEmb I r) = K ∧
              orderEmbToFinset (removeOrderEmb J s) = K then
            conj (f I z) * ((-1 : ℂ) ^ ((r : ℕ) + (s : ℕ)) * L (I r) (J s) * f J z)
          else 0 := by
      by_cases hIr : orderEmbToFinset (removeOrderEmb I r) = K
      · simp only [hIr, true_and, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
        split_ifs
        · simp only [pow_add]; ring
        · simp
      · simp [hIr]
    rw [Finset.sum_congr rfl fun r _ ↦ hpull r, Finset.sum_comm]
  rw [Finset.sum_congr rfl hK_eq, Finset.sum_comm]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def,
    compoundCurvatureMatrix_apply, additiveCompound_succ_apply, Finset.mul_sum, Finset.sum_mul, L]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hrem : removeOrderEmb I r = removeOrderEmb J s
  · have hmem : orderEmbToFinset (removeOrderEmb I r) ∈
        powersetCard q (Finset.univ : Finset (Fin n)) :=
      orderEmbToFinset_mem_powersetCard _
    rw [Finset.sum_eq_single (orderEmbToFinset (removeOrderEmb I r))
      (fun K _ hK ↦ by simp [Ne.symm hK]) (fun h ↦ absurd hmem h)]
    simp [hrem, mul_assoc]
  · simp only [hrem, ↓reduceIte, zero_mul, mul_zero]
    refine Finset.sum_eq_zero fun K _ ↦ ?_
    split_ifs with hc
    · exfalso
      have heq : orderEmbToFinset (removeOrderEmb I r) = orderEmbToFinset (removeOrderEmb J s) :=
        hc.1.trans hc.2.symm
      exact hrem ((orderEmbEquivPowersetCard n q).injective (Subtype.ext heq))
    · rfl

end CoordinateBridge

/-! ### Locally Integrable Helpers on Open Sets -/

section LocIntHelpers

theorem locallyIntegrableOn_congr_ae {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {μ : Measure E} {U : Set E} {f g : E → ℂ}
    (hf : LocallyIntegrableOn f U μ) (hfg : f =ᵐ[μ.restrict U] g) :
    LocallyIntegrableOn g U μ := by
  intro x hx
  obtain ⟨s, hs, hfs⟩ := hf x hx
  refine ⟨s ∩ U, Filter.inter_mem hs self_mem_nhdsWithin,
    (hfs.mono_set Set.inter_subset_left).congr ?_⟩
  exact ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right hfg

theorem locallyIntegrableOn_integrable_mul_left {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {U : Set E}
    {f a : E → ℂ} (hf : LocallyIntegrableOn f U μ) (ha : Continuous a)
    (hac : HasCompactSupport a) (has : tsupport a ⊆ U) :
    Integrable (fun z ↦ a z * f z) μ := by
  let K : Set E := tsupport a
  have hK_cpt : IsCompact K := hac
  have hK_meas : MeasurableSet K := hK_cpt.isClosed.measurableSet
  have hfK : IntegrableOn f K μ := hf.integrableOn_compact_subset has hK_cpt
  obtain ⟨M, hM⟩ := hK_cpt.exists_bound_of_continuousOn ha.continuousOn
  have hmeas_K : AEStronglyMeasurable (fun z ↦ a z * f z) (μ.restrict K) :=
    (ha.aestronglyMeasurable.mono_measure Measure.restrict_le_self).mul hfK.aestronglyMeasurable
  have hint_K : IntegrableOn (fun z ↦ a z * f z) K μ :=
    (hfK.norm.const_mul (max M 0)).mono' hmeas_K <|
      (ae_restrict_iff' hK_meas).2 (.of_forall fun z hz ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((hM z hz).trans (le_max_left _ _)) (norm_nonneg _))
  refine ((integrable_indicator_iff hK_meas).2 hint_K).congr (.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ K
  · simp [Set.indicator_of_mem hz]
  · simp [Set.indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport hz]

theorem locallyIntegrableOn_integrable_mul_right {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {U : Set E}
    {f a : E → ℂ} (hf : LocallyIntegrableOn f U μ) (ha : Continuous a)
    (hac : HasCompactSupport a) (has : tsupport a ⊆ U) :
    Integrable (fun z ↦ f z * a z) μ :=
  (locallyIntegrableOn_integrable_mul_left hf ha hac has).congr
    (.of_forall fun _ ↦ mul_comm _ _)

end LocIntHelpers

/-! ### General-Degree Distributional `∂̄` and `ϑ_φ` on Open Sets -/

section WeakFormOperators

variable {ι : Type*} [LinearOrder ι] [Fintype ι] [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)]

/-- Distributional `∂̄ u = f` on an open set `U ⊆ ι → ℂ` for a `(0, q)`-form `u` and a
`(0, q + 1)`-form `f`. -/
def HasWeakDelBarFormOn (μ : Measure (ι → ℂ)) (U : Set (ι → ℂ)) (q : ℕ)
    (u f : Finset ι → (ι → ℂ) → ℂ) : Prop :=
  (∀ K ∈ powersetCard q (Finset.univ : Finset ι), LocallyIntegrableOn (u K) U μ) ∧
  (∀ I ∈ powersetCard (q + 1) (Finset.univ : Finset ι), LocallyIntegrableOn (f I) U μ) ∧
  ∀ η : (ι → ℂ) → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ U →
    ∀ I ∈ powersetCard (q + 1) (Finset.univ : Finset ι),
      ∫ z, f I z * η z ∂μ =
        -∑ j ∈ I, (-1 : ℂ) ^ #{i ∈ I | i < j} *
          ∫ z, u (I.erase j) z * conjWirtingerDeriv η z (Pi.single j 1) ∂μ

/-- Distributional `ϑ_φ g = θ` on an open set `U ⊆ ι → ℂ` with weight `φ` for a `(0, q + 1)`-form
`g` and a `(0, q)`-form `θ`, formulated per `q`-multi-index `K`. -/
def HasWeakDelBarAdjOn (μ : Measure (ι → ℂ)) (U : Set (ι → ℂ)) (φ : (ι → ℂ) → ℝ) (q : ℕ)
    (g θ : Finset ι → (ι → ℂ) → ℂ) : Prop :=
  (∀ I ∈ powersetCard (q + 1) (Finset.univ : Finset ι), LocallyIntegrableOn (g I) U μ) ∧
  (∀ K ∈ powersetCard q (Finset.univ : Finset ι), LocallyIntegrableOn (θ K) U μ) ∧
  ∀ K ∈ powersetCard q (Finset.univ : Finset ι),
    ∀ w : (ι → ℂ) → ℂ, ContDiff ℝ 2 w → HasCompactSupport w → tsupport w ⊆ U →
      ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
          ∫ z, conj (conjWirtingerDeriv w z (Pi.single j 1)) *
            g (insert j K) z * Real.exp (-φ z) ∂μ =
        ∫ z, conj (w z) * θ K z * Real.exp (-φ z) ∂μ

theorem HasWeakDelBarFormOn.congr_ae {μ : Measure (ι → ℂ)} {U : Set (ι → ℂ)} (hU : IsOpen U)
    {q : ℕ} {u₁ u₂ f₁ f₂ : Finset ι → (ι → ℂ) → ℂ}
    (h : HasWeakDelBarFormOn μ U q u₁ f₁)
    (hu : ∀ K ∈ powersetCard q (Finset.univ : Finset ι), u₁ K =ᵐ[μ.restrict U] u₂ K)
    (hf : ∀ I ∈ powersetCard (q + 1) (Finset.univ : Finset ι), f₁ I =ᵐ[μ.restrict U] f₂ I) :
    HasWeakDelBarFormOn μ U q u₂ f₂ := by
  refine ⟨fun K hK ↦ locallyIntegrableOn_congr_ae (h.1 K hK) (hu K hK),
    fun I hI ↦ locallyIntegrableOn_congr_ae (h.2.1 I hI) (hf I hI),
    fun η hη hηc hηs I hI ↦ ?_⟩
  have hL : ∫ z, f₂ I z * η z ∂μ = ∫ z, f₁ I z * η z ∂μ := by
    conv_lhs =>
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun z hz ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hηs hm)]]
    conv_rhs =>
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun z hz ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hηs hm)]]
    exact setIntegral_congr_ae hU.measurableSet
      ((ae_restrict_iff' hU.measurableSet).1 (hf I hI).symm |>.mono fun z hz hzU ↦ by
        rw [hz hzU])
  rw [hL, h.2.2 η hη hηc hηs I hI]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  congr 1
  have hKm : I.erase j ∈ powersetCard q (Finset.univ : Finset ι) :=
    Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
      rw [Finset.card_erase_of_mem hj, (Finset.mem_powersetCard.1 hI).2]; rfl⟩
  conv_lhs =>
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun z hz ↦ by
      have hev := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hz (hηs hm)
      simp [hev.conjWirtingerDeriv_eq]]
  conv_rhs =>
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun z hz ↦ by
      have hev := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hz (hηs hm)
      simp [hev.conjWirtingerDeriv_eq]]
  exact setIntegral_congr_ae hU.measurableSet
    ((ae_restrict_iff' hU.measurableSet).1 (hu _ hKm) |>.mono fun z hz hzU ↦ by rw [hz hzU])

omit [BorelSpace (ι → ℂ)] in
theorem HasWeakDelBarFormOn.mono {μ : Measure (ι → ℂ)} {U V : Set (ι → ℂ)} {q : ℕ}
    {u f : Finset ι → (ι → ℂ) → ℂ} (h : HasWeakDelBarFormOn μ U q u f) (hVU : V ⊆ U) :
    HasWeakDelBarFormOn μ V q u f :=
  ⟨fun K hK ↦ (h.1 K hK).mono_set hVU, fun I hI ↦ (h.2.1 I hI).mono_set hVU,
    fun η hη hηc hηs I hI ↦ h.2.2 η hη hηc (hηs.trans hVU) I hI⟩

theorem HasWeakDelBarFormOn.of_contDiffOn {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]
    {U : Set (ι → ℂ)} (hU : IsOpen U) {q : ℕ} {u : Finset ι → (ι → ℂ) → ℂ}
    (hu : ∀ K ∈ powersetCard q (Finset.univ : Finset ι), ContDiffOn ℝ 1 (u K) U) :
    HasWeakDelBarFormOn μ U q u (delBarCoeff u) := by
  have hloc_u : ∀ K ∈ powersetCard q (Finset.univ : Finset ι), LocallyIntegrableOn (u K) U μ :=
    fun K hK ↦ (hu K hK).continuousOn.locallyIntegrableOn hU.measurableSet
  have hcont_dbar : ∀ J ∈ powersetCard (q + 1) (Finset.univ : Finset ι),
      ContinuousOn (delBarCoeff u J) U := fun J hJ ↦ by
    rw [funext (delBarCoeff_def u J)]
    refine continuousOn_finsetSum J fun j hj ↦ ?_
    have hKm : J.erase j ∈ powersetCard q (Finset.univ : Finset ι) :=
      Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
        rw [Finset.card_erase_of_mem hj, (Finset.mem_powersetCard.1 hJ).2]; rfl⟩
    have hdf := (hu _ hKm).fderiv_of_isOpen hU (m := 0) (by norm_num)
    have hc : ContinuousOn (fun z ↦ conjWirtingerDeriv (u (J.erase j)) z (Pi.single j 1)) U := by
      simp only [conjWirtingerDeriv_apply]
      exact (((hdf.continuousOn.clm_apply continuousOn_const).add
        ((hdf.continuousOn.clm_apply continuousOn_const).const_smul Complex.I)).const_smul
          (2 : ℂ)⁻¹)
    exact hc.const_smul ((-1 : ℂ) ^ #{i ∈ J | i < j})
  refine ⟨hloc_u, fun J hJ ↦ (hcont_dbar J hJ).locallyIntegrableOn hU.measurableSet,
    fun η hη hηc hηs J hJ ↦ ?_⟩
  have hconj_ibp (j : ι) (hj : j ∈ J) :
      ∫ z, conjWirtingerDeriv (u (J.erase j)) z (Pi.single j 1) * η z ∂μ =
        -∫ z, u (J.erase j) z * conjWirtingerDeriv η z (Pi.single j 1) ∂μ := by
    have hKm : J.erase j ∈ powersetCard q (Finset.univ : Finset ι) :=
      Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
        rw [Finset.card_erase_of_mem hj, (Finset.mem_powersetCard.1 hJ).2]; rfl⟩
    have h1 := congrArg conj (integral_conj_conjWirtingerDeriv_mul_exp_neg (μ := μ)
      hU (φ := 0) contDiffOn_const (hu _ hKm)
      ((conjCLE.toContinuousLinearMap.contDiff.comp hη).of_le (by simp)).contDiffOn
      (Or.inr ⟨hηc.comp_left (map_zero _),
        (tsupport_comp_subset (map_zero _) η).trans hηs⟩) j)
    rw [← integral_conj, map_neg, ← integral_conj] at h1
    change ∫ z, conj (conj (conjWirtingerDeriv (u (J.erase j)) z (Pi.single j 1)) *
          conj (η z) * Real.exp (-(0 : (ι → ℂ) → ℝ) z)) ∂μ =
        -∫ z, conj (conj (u (J.erase j) z) *
          twistedWirtingerDeriv 0 j (fun y ↦ conj (η y)) z *
          Real.exp (-(0 : (ι → ℂ) → ℝ) z)) ∂μ at h1
    have hL : ∫ z, conj (conj (conjWirtingerDeriv (u (J.erase j)) z (Pi.single j 1)) *
          conj (η z) * Real.exp (-(0 : (ι → ℂ) → ℝ) z)) ∂μ =
        ∫ z, conjWirtingerDeriv (u (J.erase j)) z (Pi.single j 1) * η z ∂μ :=
      integral_congr_ae (.of_forall fun _ ↦ by simp)
    have hR : ∫ z, conj (conj (u (J.erase j) z) *
          twistedWirtingerDeriv 0 j (fun y ↦ conj (η y)) z *
          Real.exp (-(0 : (ι → ℂ) → ℝ) z)) ∂μ =
        ∫ z, u (J.erase j) z * conjWirtingerDeriv η z (Pi.single j 1) ∂μ := by
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      have hw_conj : wirtingerDeriv (fun y ↦ conj (η y)) z (Pi.single j 1) =
          conj (conjWirtingerDeriv η z (Pi.single j 1)) := by
        have hc : HasFDerivAt (fun y ↦ conj (η y)) _ z :=
          conjCLE.toContinuousLinearMap.hasFDerivAt.comp z
            (hη.differentiable (by simp) z).hasFDerivAt
        apply Complex.ext <;>
          simp [wirtingerDeriv_apply, conjWirtingerDeriv_apply, hc.fderiv] <;> ring
      simp [twistedWirtingerDeriv_zero_weight, hw_conj]
    rw [hL, hR] at h1
    exact h1
  have hpt (z : ι → ℂ) : delBarCoeff u J z * η z =
      ∑ j ∈ J, (-1 : ℂ) ^ #{i ∈ J | i < j} *
        (conjWirtingerDeriv (u (J.erase j)) z (Pi.single j 1) * η z) := by
    rw [delBarCoeff_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [smul_eq_mul]; ring
  simp_rw [hpt]
  rw [integral_finsetSum J fun j hj ↦ ?_]
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ by
      rw [integral_const_mul, hconj_ibp j hj, mul_neg]
  · have hKm : J.erase j ∈ powersetCard q (Finset.univ : Finset ι) :=
      Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
        rw [Finset.card_erase_of_mem hj, (Finset.mem_powersetCard.1 hJ).2]; rfl⟩
    have hdf := (hu _ hKm).fderiv_of_isOpen hU (m := 0) (by norm_num)
    have hc : ContinuousOn (fun z ↦ conjWirtingerDeriv (u (J.erase j)) z (Pi.single j 1)) U := by
      simp only [conjWirtingerDeriv_apply]
      exact (((hdf.continuousOn.clm_apply continuousOn_const).add
        ((hdf.continuousOn.clm_apply continuousOn_const).const_smul Complex.I)).const_smul
          (2 : ℂ)⁻¹)
    exact (locallyIntegrableOn_integrable_mul_right
      (hc.locallyIntegrableOn hU.measurableSet) hη.continuous hηc hηs).const_mul _

theorem HasWeakDelBarAdjOn.congr_ae {μ : Measure (ι → ℂ)} {U : Set (ι → ℂ)} (hU : IsOpen U)
    {φ : (ι → ℂ) → ℝ} {q : ℕ} {g₁ g₂ θ₁ θ₂ : Finset ι → (ι → ℂ) → ℂ}
    (h : HasWeakDelBarAdjOn μ U φ q g₁ θ₁)
    (hg : ∀ I ∈ powersetCard (q + 1) (Finset.univ : Finset ι), g₁ I =ᵐ[μ.restrict U] g₂ I)
    (hθ : ∀ K ∈ powersetCard q (Finset.univ : Finset ι), θ₁ K =ᵐ[μ.restrict U] θ₂ K) :
    HasWeakDelBarAdjOn μ U φ q g₂ θ₂ := by
  refine ⟨fun I hI ↦ locallyIntegrableOn_congr_ae (h.1 I hI) (hg I hI),
    fun K hK ↦ locallyIntegrableOn_congr_ae (h.2.1 K hK) (hθ K hK),
    fun K hK w hw hwc hws ↦ ?_⟩
  have hLHS : ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
        ∫ z, conj (conjWirtingerDeriv w z (Pi.single j 1)) *
          g₂ (insert j K) z * Real.exp (-φ z) ∂μ =
      ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
        ∫ z, conj (conjWirtingerDeriv w z (Pi.single j 1)) *
          g₁ (insert j K) z * Real.exp (-φ z) ∂μ := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    congr 1
    have hIm : insert j K ∈ powersetCard (q + 1) (Finset.univ : Finset ι) :=
      Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
        rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hj).2,
          (Finset.mem_powersetCard.1 hK).2]⟩
    conv_lhs =>
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun z hz ↦ by
        have hev := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hz (hws hm)
        simp [hev.conjWirtingerDeriv_eq]]
    conv_rhs =>
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun z hz ↦ by
        have hev := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hz (hws hm)
        simp [hev.conjWirtingerDeriv_eq]]
    exact setIntegral_congr_ae hU.measurableSet
      ((ae_restrict_iff' hU.measurableSet).1 (hg _ hIm).symm |>.mono fun z hz hzU ↦ by
        rw [hz hzU])
  rw [hLHS, h.2.2 K hK w hw hwc hws]
  conv_lhs =>
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun z hz ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hws hm)]]
  conv_rhs =>
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun z hz ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hws hm)]]
  exact setIntegral_congr_ae hU.measurableSet
    ((ae_restrict_iff' hU.measurableSet).1 (hθ K hK) |>.mono fun z hz hzU ↦ by rw [hz hzU])

omit [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)] in
/-- Pointwise adjoint test identity on `U`: for `φ ∈ C²(U)`, `η ∈ C^∞_c(U)`, and a single
`(q + 1)`-multi-index `I₀`, testing `weightedDelBarAdj φ` on `I ↦ if I = I₀ then e^φ * conj η`
recovers `-(-1)^#{i ∈ I₀ | i < j} * ∂̄_j η` on `K = I₀.erase j` and `0` otherwise. -/
theorem weightedDelBarAdj_single_exp_mul_conj_of_mem {U : Set (ι → ℂ)} (hU : IsOpen U)
    {φ : (ι → ℂ) → ℝ} (hφ : ContDiffOn ℝ 2 φ U) {η : (ι → ℂ) → ℂ} (hη : ContDiff ℝ ∞ η)
    {q : ℕ} {I₀ : Finset ι}
    (hI₀ : I₀ ∈ powersetCard (q + 1) (Finset.univ : Finset ι))
    {K : Finset ι} (hK : K ∈ powersetCard q (Finset.univ : Finset ι)) {z : ι → ℂ} (hz : z ∈ U) :
    let ψ : Finset ι → (ι → ℂ) → ℂ :=
      fun I y ↦ if I = I₀ then (Real.exp (φ y) : ℂ) * conj (η y) else 0
    conj (weightedDelBarAdj φ ψ K z) * Real.exp (-φ z) =
      -∑ j ∈ I₀, if I₀.erase j = K then
        (-1 : ℂ) ^ #{i ∈ I₀ | i < j} * conjWirtingerDeriv η z (Pi.single j 1)
      else 0 := by
  intro ψ
  rw [weightedDelBarAdj_def, map_neg, neg_mul, neg_inj, map_sum, Finset.sum_mul]
  have hterm (j : ι) (hj : j ∈ Finset.univ \ K) :
      conj ((-1 : ℂ) ^ #{i ∈ K | i < j} * twistedWirtingerDeriv φ j (ψ (insert j K)) z) *
          Real.exp (-φ z) =
        if insert j K = I₀ then
          (-1 : ℂ) ^ #{i ∈ I₀ | i < j} * conjWirtingerDeriv η z (Pi.single j 1)
        else 0 := by
    by_cases hI : insert j K = I₀
    · simp only [hI, ↓reduceIte, ψ]
      have hsign : #{i ∈ K | i < j} = #{i ∈ I₀ | i < j} := by
        rw [← hI]; simp [Finset.filter_insert]
      have hφ_at : DifferentiableAt ℝ φ z :=
        (hφ.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)
      have htw := exp_mul_wirtingerDeriv_exp_neg_mul (φ := -φ) (w := fun y ↦ conj (η y))
        hφ_at.neg ((conjCLE.contDiff.comp hη).differentiable (by simp) z) j
      simp only [Pi.neg_apply, neg_neg] at htw
      have hd_negφ : wirtingerDeriv (fun t ↦ ((-φ t : ℝ) : ℂ)) z (Pi.single j 1) =
          -wirtingerDeriv (fun t ↦ (φ t : ℂ)) z (Pi.single j 1) := by
        rw [show (fun t ↦ ((-φ t : ℝ) : ℂ)) = -(fun t ↦ (φ t : ℂ)) by ext; simp,
          wirtingerDeriv_apply, fderiv_neg, wirtingerDeriv_apply]
        simp only [neg_apply, smul_eq_mul]; ring
      have hexp : (Real.exp (φ z) : ℂ) * (Real.exp (-φ z) : ℂ) = 1 := by
        rw [← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]
      have hmul : (Real.exp (φ z) : ℂ) * ((Real.exp (-φ z) : ℂ) *
            wirtingerDeriv (fun y ↦ (Real.exp (φ y) : ℂ) * conj (η y)) z (Pi.single j 1)) =
          (Real.exp (φ z) : ℂ) * twistedWirtingerDeriv (-φ) j (fun y ↦ conj (η y)) z :=
        congrArg ((Real.exp (φ z) : ℂ) * ·) htw
      rw [← mul_assoc, hexp, one_mul, twistedWirtingerDeriv_def] at hmul
      dsimp only [Pi.neg_apply] at hmul
      rw [hd_negφ] at hmul
      have hdiff : twistedWirtingerDeriv φ j (fun y ↦ (Real.exp (φ y) : ℂ) * conj (η y)) z =
          (Real.exp (φ z) : ℂ) * wirtingerDeriv (fun y ↦ conj (η y)) z (Pi.single j 1) := by
        rw [twistedWirtingerDeriv_def, hmul]; ring
      have hw_conj : wirtingerDeriv (fun y ↦ conj (η y)) z (Pi.single j 1) =
          conj (conjWirtingerDeriv η z (Pi.single j 1)) := by
        have hc : HasFDerivAt (fun y ↦ conj (η y)) _ z :=
          conjCLE.toContinuousLinearMap.hasFDerivAt.comp z
            (hη.differentiable (by simp) z).hasFDerivAt
        apply Complex.ext <;>
          simp [wirtingerDeriv_apply, conjWirtingerDeriv_apply, hc.fderiv] <;> ring
      rw [hdiff, hw_conj, map_mul, map_mul, map_pow, map_neg, map_one, conj_ofReal, conj_conj,
        hsign]
      linear_combination ((-1 : ℂ) ^ #{i ∈ I₀ | i < j} *
        conjWirtingerDeriv η z (Pi.single j 1)) * hexp
    · simp only [hI, ↓reduceIte, ψ]
      change conj ((-1 : ℂ) ^ #{i ∈ K | i < j} * twistedWirtingerDeriv φ j 0 z) * _ = 0
      rw [twistedWirtingerDeriv_zero_right]
      simp
  rw [Finset.sum_congr rfl hterm]
  by_cases hsub : K ⊆ I₀
  · have hcard : (I₀ \ K).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, (Finset.mem_powersetCard.1 hI₀).2,
        (Finset.mem_powersetCard.1 hK).2]; omega
    obtain ⟨j₀, hj₀eq⟩ := Finset.card_eq_one.1 hcard
    have hj₀_mem : j₀ ∈ I₀ \ K := hj₀eq ▸ Finset.mem_singleton_self j₀
    have hj₀I : j₀ ∈ I₀ := (Finset.mem_sdiff.1 hj₀_mem).1
    have hj₀K : j₀ ∉ K := (Finset.mem_sdiff.1 hj₀_mem).2
    have hins : insert j₀ K = I₀ := by
      ext x
      by_cases hx : x = j₀
      · subst hx; simp [hj₀I]
      · constructor
        · intro h; exact hsub (Finset.mem_of_mem_insert_of_ne h hx)
        · intro hxI
          by_cases hxK : x ∈ K
          · exact Finset.mem_insert_of_mem hxK
          · exfalso
            have : x ∈ ({j₀} : Finset ι) := hj₀eq ▸ Finset.mem_sdiff.2 ⟨hxI, hxK⟩
            exact hx (Finset.mem_singleton.1 this)
    have herase : I₀.erase j₀ = K := by rw [← hins, Finset.erase_insert hj₀K]
    rw [Finset.sum_eq_single j₀ (fun j hj hne ↦ by
          have hneI : insert j K ≠ I₀ := fun h ↦ hne <| by
            have : j ∈ I₀ \ K := Finset.mem_sdiff.2
              ⟨h ▸ Finset.mem_insert_self j K, (Finset.mem_sdiff.1 hj).2⟩
            rw [hj₀eq, Finset.mem_singleton] at this; exact this
          simp [hneI]) (fun h ↦ absurd (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hj₀K⟩) h),
      Finset.sum_eq_single j₀ (fun j hj hne ↦ by
          have hneK : I₀.erase j ≠ K := fun h ↦ by
            have : j₀ ∈ I₀.erase j := Finset.mem_erase.2 ⟨Ne.symm hne, hj₀I⟩
            rw [h] at this; exact hj₀K this
          simp [hneK]) (fun h ↦ absurd hj₀I h)]
    simp [hins, herase]
  · rw [Finset.sum_eq_zero fun j _ ↦ by
          split_ifs with h
          · exact absurd (h ▸ Finset.subset_insert j K) hsub
          · rfl,
      Finset.sum_eq_zero fun j _ ↦ by
          split_ifs with h
          · exact absurd (h ▸ Finset.erase_subset j I₀) hsub
          · rfl]

omit [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)] in
/-- Outside `tsupport η`, the single-index adjoint test form vanishes. -/
theorem weightedDelBarAdj_single_exp_mul_conj_of_notMem {φ : (ι → ℂ) → ℝ} {η : (ι → ℂ) → ℂ}
    {I₀ K : Finset ι} {z : ι → ℂ} (hz : z ∉ tsupport η) :
    let ψ : Finset ι → (ι → ℂ) → ℂ :=
      fun I y ↦ if I = I₀ then (Real.exp (φ y) : ℂ) * conj (η y) else 0
    weightedDelBarAdj φ ψ K z = 0 := by
  intro ψ
  have hη0 : η =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 hz
  have hψ0 (I : Finset ι) : ψ I =ᶠ[𝓝 z] 0 := hη0.mono fun y hy ↦ by simp [ψ, hy]
  rw [weightedDelBarAdj_def, neg_eq_zero]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [twistedWirtingerDeriv_def, (hψ0 _).wirtingerDeriv_eq, (hψ0 _).self_of_nhds,
      wirtingerDeriv_apply]; simp

end WeakFormOperators

/-! ### Flat-Weight Wirtinger `L²` Identity -/

section FlatWirtinger

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)]

/-- Flat-weight (`φ = 0`) identity `∫ ‖∂_k F‖² = ∫ ‖∂̄_k F‖²` for compactly supported `C²`
functions `F : (ι → ℂ) → ℂ`. -/
theorem integral_norm_wirtingerDeriv_sq_eq_conjWirtingerDeriv_sq {μ : Measure (ι → ℂ)}
    [μ.IsAddHaarMeasure] {F : (ι → ℂ) → ℂ} (hF : ContDiff ℝ 2 F) (hFc : HasCompactSupport F)
    (k : ι) :
    ∫ z, ‖wirtingerDeriv F z (Pi.single k 1)‖ ^ 2 ∂μ =
      ∫ z, ‖conjWirtingerDeriv F z (Pi.single k 1)‖ ^ 2 ∂μ := by
  let f : ι → (ι → ℂ) → ℂ := fun j z ↦ if j = k then F z else 0
  have hf_c2 (j : ι) : ContDiff ℝ 2 (f j) := by
    dsimp only [f]
    split_ifs
    · exact hF
    · exact contDiff_const
  have hf_cpt (j : ι) : HasCompactSupport (f j) := by
    dsimp only [f]
    split_ifs
    · exact hFc
    · exact HasCompactSupport.zero
  have hcont_dbar {g : (ι → ℂ) → ℂ} (hg : ContDiff ℝ 1 g) (v : ι → ℂ) :
      Continuous fun z ↦ conjWirtingerDeriv g z v := by
    have d := hg.continuous_fderiv one_ne_zero
    simp only [conjWirtingerDeriv_apply]
    exact (((d.clm_apply continuous_const).add
      ((d.clm_apply continuous_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹)
  have hcpt_dbar {g : (ι → ℂ) → ℂ} (hgc : HasCompactSupport g) (v : ι → ℂ) :
      HasCompactSupport fun z ↦ conjWirtingerDeriv g z v :=
    .of_support_subset_isCompact hgc fun z hz ↦ by_contra fun hz0 ↦ hz <| by
      change conjWirtingerDeriv g z v = 0
      rw [(notMem_tsupport_iff_eventuallyEq.1 hz0).conjWirtingerDeriv_eq, conjWirtingerDeriv_apply]
      simp
  have hmkh := morrey_kohn_hormander_identity_one (μ := μ) isOpen_univ (φ := 0)
    contDiffOn_const hf_c2 hf_cpt (fun _ ↦ subset_univ _)
  have hlevi0 (z : ι → ℂ) :
      (leviForm (0 : (ι → ℂ) → ℝ) z (fun j ↦ f j z) (fun j ↦ f j z)).re = 0 := by
    simp [TauCeti.re_leviForm_apply]
  have hadj (z : ι → ℂ) : weightedDelBarAdjOne 0 f z = -wirtingerDeriv F z (Pi.single k 1) := by
    rw [weightedDelBarAdjOne_def]
    congr 1
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [f, hj]) (by simp)]
    simp [f]
  have hcurl (z : ι → ℂ) :
      (2 : ℝ)⁻¹ * ∑ i : ι, ∑ j : ι,
          ‖conjWirtingerDeriv (f j) z (Pi.single i 1) -
            conjWirtingerDeriv (f i) z (Pi.single j 1)‖ ^ 2 =
        ∑ i ∈ Finset.univ.erase k, ‖conjWirtingerDeriv F z (Pi.single i 1)‖ ^ 2 := by
    have hsplit (i j : ι) :
        ‖conjWirtingerDeriv (f j) z (Pi.single i 1) -
            conjWirtingerDeriv (f i) z (Pi.single j 1)‖ ^ 2 =
          if i = k ∧ j = k then 0
          else if j = k then ‖conjWirtingerDeriv F z (Pi.single i 1)‖ ^ 2
          else if i = k then ‖conjWirtingerDeriv F z (Pi.single j 1)‖ ^ 2
          else 0 := by
      by_cases hi : i = k <;> by_cases hj : j = k
      · subst hi; subst hj; simp [f]
      · subst hi; simp [f, hj]
      · subst hj; simp [f, hi]
      · simp [f, hi, hj]
    simp_rw [hsplit]
    have hsum1 :
        ∑ i : ι, ∑ j : ι,
            (if i = k ∧ j = k then (0 : ℝ)
              else if j = k then ‖conjWirtingerDeriv F z (Pi.single i 1)‖ ^ 2
              else if i = k then ‖conjWirtingerDeriv F z (Pi.single j 1)‖ ^ 2
              else 0) =
          (∑ i ∈ Finset.univ.erase k, ‖conjWirtingerDeriv F z (Pi.single i 1)‖ ^ 2) +
            (∑ j ∈ Finset.univ.erase k, ‖conjWirtingerDeriv F z (Pi.single j 1)‖ ^ 2) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      congr 1
      · simp only [true_and]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.1 hj).1]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i ≠ k := (Finset.mem_erase.1 hi).1
        rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hik, hjk]) (by simp)]
        simp [hik]
    rw [hsum1]; ring
  have hRHS_eq :
      ∑ j : ι, ∑ i : ι, ∫ z, ‖conjWirtingerDeriv (f j) z (Pi.single i 1)‖ ^ 2 *
          Real.exp (-(0 : (ι → ℂ) → ℝ) z) ∂μ =
        ∫ z, ‖conjWirtingerDeriv F z (Pi.single k 1)‖ ^ 2 ∂μ +
          ∑ i ∈ Finset.univ.erase k, ∫ z, ‖conjWirtingerDeriv F z (Pi.single i 1)‖ ^ 2 ∂μ := by
    rw [Finset.sum_eq_single k (fun j _ hj ↦ Finset.sum_eq_zero fun i _ ↦ by
          simp [f, hj]) (by simp),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    simp [f]
  have hcurl_int :
      (2 : ℝ)⁻¹ * ∑ i : ι, ∑ j : ι,
          ∫ z, ‖conjWirtingerDeriv (f j) z (Pi.single i 1) -
            conjWirtingerDeriv (f i) z (Pi.single j 1)‖ ^ 2 *
            Real.exp (-(0 : (ι → ℂ) → ℝ) z) ∂μ =
        ∑ i ∈ Finset.univ.erase k, ∫ z, ‖conjWirtingerDeriv F z (Pi.single i 1)‖ ^ 2 ∂μ := by
    have hint_f (i j : ι) :
        Integrable (fun z ↦ ‖conjWirtingerDeriv (f j) z (Pi.single i 1) -
            conjWirtingerDeriv (f i) z (Pi.single j 1)‖ ^ 2) μ :=
      (((hcont_dbar ((hf_c2 j).of_le (by norm_num)) _).sub
        (hcont_dbar ((hf_c2 i).of_le (by norm_num)) _)).norm.pow 2)
        |>.integrable_of_hasCompactSupport
          (((hcpt_dbar (hf_cpt j) _).sub
            (hcpt_dbar (hf_cpt i) _)).norm.comp_left (zero_pow two_ne_zero))
    have hint_F (i : ι) : Integrable (fun z ↦ ‖conjWirtingerDeriv F z (Pi.single i 1)‖ ^ 2) μ :=
      ((hcont_dbar (hF.of_le (by norm_num)) _).norm.pow 2)
        |>.integrable_of_hasCompactSupport
          ((hcpt_dbar hFc _).norm.comp_left (zero_pow two_ne_zero))
    have hinner (i : ι) :
        ∫ z, ∑ j : ι, ‖conjWirtingerDeriv (f j) z (Pi.single i 1) -
            conjWirtingerDeriv (f i) z (Pi.single j 1)‖ ^ 2 ∂μ =
          ∑ j : ι, ∫ z, ‖conjWirtingerDeriv (f j) z (Pi.single i 1) -
            conjWirtingerDeriv (f i) z (Pi.single j 1)‖ ^ 2 ∂μ :=
      integral_finsetSum Finset.univ fun j _ ↦ hint_f i j
    simp only [Pi.zero_apply, neg_zero, Real.exp_zero, mul_one]
    simp_rw [← hinner]
    rw [← integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
        hint_f i j,
      ← integral_const_mul]
    simp_rw [hcurl]
    exact integral_finsetSum _ fun i _ ↦ hint_F i
  simp only [hlevi0, zero_mul, integral_zero, add_zero] at hmkh
  rw [hcurl_int, hRHS_eq] at hmkh
  have hL : ∫ z, ‖weightedDelBarAdjOne 0 f z‖ ^ 2 * Real.exp (-(0 : (ι → ℂ) → ℝ) z) ∂μ =
      ∫ z, ‖wirtingerDeriv F z (Pi.single k 1)‖ ^ 2 ∂μ :=
    integral_congr_ae (.of_forall fun z ↦ by simp [hadj])
  rw [hL] at hmkh
  linarith

end FlatWirtinger

end Complex
