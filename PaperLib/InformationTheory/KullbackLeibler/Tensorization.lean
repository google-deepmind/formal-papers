module

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation

import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Mutual Information Tensorization over Product Spaces

This module establishes the tensorization identity for mutual information of independent coordinate
couplings and the subadditivity / superadditivity inequalities for mutual information across product
marginals.

## Main declarations

- `InformationTheory.mutualInfo_pi_couplings`: for independent coordinate couplings
  `ρ : ∀ i, Measure (α i × β i)`, the mutual information of their joint law equals
  `∑ i, mutualInfo (ρ i)`.
- `InformationTheory.sum_mutualInfo_eval_fst_le_mutualInfo`: when the first marginal `ρ.fst` of a
  probability measure `ρ` on `(∀ i, α i) × β` factors as the product of its coordinate marginals,
  `∑ i, mutualInfo (ρ.map fun p ↦ (p.1 i, p.2)) ≤ mutualInfo ρ`.
- `InformationTheory.sum_mutualInfo_eval_le_mutualInfo`: paired-coordinate corollary on
  `(∀ i, α i) × (∀ i, β i)` when `ρ.fst` factors as a product measure.

## References

* Mahdi Barzegar Khalilsarai, Yi Song, Tianyu Yang, Giuseppe Caire, *FDD Massive MIMO Channel
  Training Optimal Rate Distortion Bounds and the Efficiency of one-shot Schemes*,
  arXiv:2207.10591 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set

noncomputable section

namespace InformationTheory

private lemma eq_of_subsingleton_prob {X : Type*} [MeasurableSpace X] [Subsingleton X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : μ = ν := by
  ext s _
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · rw [Subsingleton.eq_univ_of_nonempty hne, measure_univ, measure_univ]

private lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

private lemma mutualInfo_map_measurableEquiv {X₁ X₂ Y₁ Y₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    (ρ : Measure (X₁ × X₂)) [IsProbabilityMeasure ρ] (e₁ : X₁ ≃ᵐ Y₁) (e₂ : X₂ ≃ᵐ Y₂) :
    mutualInfo (ρ.map (e₁.prodCongr e₂)) = mutualInfo ρ := by
  have hfst : (ρ.map (e₁.prodCongr e₂)).fst = ρ.fst.map e₁ := by
    rw [Measure.fst, Measure.map_map measurable_fst (e₁.prodCongr e₂).measurable]
    change ρ.map (e₁ ∘ Prod.fst) = _
    rw [← Measure.map_map e₁.measurable measurable_fst, Measure.fst]
  have hsnd : (ρ.map (e₁.prodCongr e₂)).snd = ρ.snd.map e₂ := by
    rw [Measure.snd, Measure.map_map measurable_snd (e₁.prodCongr e₂).measurable]
    change ρ.map (e₂ ∘ Prod.snd) = _
    rw [← Measure.map_map e₂.measurable measurable_snd, Measure.snd]
  rw [mutualInfo_def, mutualInfo_def, hfst, hsnd,
    Measure.map_prod_map _ _ e₁.measurable e₂.measurable]
  exact klDiv_map_measurableEquiv ρ (ρ.fst.prod ρ.snd) (e₁.prodCongr e₂)

private lemma klDiv_pi_pi.{u, v} {ι : Type u} [Fintype ι] {X : ι → Type v}
    [∀ i, MeasurableSpace (X i)] (μ ν : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    klDiv (Measure.pi μ) (Measure.pi ν) = ∑ i : ι, klDiv (μ i) (ν i) := by
  classical
  refine Fintype.induction_empty_option
    (P := fun (α : Type u) [Fintype α] ↦ ∀ {Y : α → Type v} [∀ i, MeasurableSpace (Y i)]
      (μ' ν' : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (μ' i)]
      [∀ i, IsProbabilityMeasure (ν' i)],
      klDiv (Measure.pi μ') (Measure.pi ν') = ∑ i : α, klDiv (μ' i) (ν' i))
    ?_ ?_ ?_ ι μ ν
  · intro α β _ e ih Y _ μ' ν' _ _
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    let φ : (∀ j : α, Y (e j)) ≃ᵐ ∀ i : β, Y i := MeasurableEquiv.piCongrLeft Y e
    have hμ : (Measure.pi fun j ↦ μ' (e j)).map φ = Measure.pi μ' :=
      Measure.pi_map_piCongrLeft e μ'
    have hν : (Measure.pi fun j ↦ ν' (e j)).map φ = Measure.pi ν' :=
      Measure.pi_map_piCongrLeft e ν'
    rw [← hμ, ← hν, klDiv_map_measurableEquiv _ _ φ, ih,
      e.sum_comp fun i ↦ klDiv (μ' i) (ν' i)]
  · intro Y _ μ' ν' _ _
    rw [eq_of_subsingleton_prob (Measure.pi μ') (Measure.pi ν'), klDiv_self,
      Finset.univ_eq_empty, Finset.sum_empty]
  · intro α _ ih Y _ μ' ν' _ _
    let φ := (MeasurableEquiv.piOptionEquivProd Y).symm
    have hμ := Measure.pi_map_piOptionEquivProd μ'
    have hν := Measure.pi_map_piOptionEquivProd ν'
    rw [← hμ, ← hν, klDiv_map_measurableEquiv _ _ φ, TauCeti.klDiv_prod_prod, ih,
      Fintype.sum_option, add_comm]

private def piProdEquiv {ι : Type*} (α β : ι → Type*) :
    (∀ i, α i × β i) ≃ ((∀ i, α i) × (∀ i, β i)) where
  toFun f := (fun i ↦ (f i).1, fun i ↦ (f i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

private def piProdMeasurableEquiv {ι : Type*} (α β : ι → Type*)
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)] :
    (∀ i, α i × β i) ≃ᵐ ((∀ i, α i) × (∀ i, β i)) where
  toEquiv := piProdEquiv α β
  measurable_toFun :=
    (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  measurable_invFun :=
    measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)

private def prodProdProdCommMeasurableEquiv (X₁ X₂ Y₁ Y₂ : Type*)
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y₁] [MeasurableSpace Y₂] :
    ((X₁ × Y₁) × (X₂ × Y₂)) ≃ᵐ ((X₁ × X₂) × (Y₁ × Y₂)) where
  toEquiv := Equiv.prodProdProdComm X₁ Y₁ X₂ Y₂
  measurable_toFun :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  measurable_invFun :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))

private lemma prod_prod_eq_map_prodProdProdComm (X₁ X₂ Y₁ Y₂ : Type*)
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    (P₁ : Measure X₁) (P₂ : Measure X₂) (Q₁ : Measure Y₁) (Q₂ : Measure Y₂)
    [IsProbabilityMeasure P₂] [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂] :
    (P₁.prod P₂).prod (Q₁.prod Q₂) =
      ((P₁.prod Q₁).prod (P₂.prod Q₂)).map (prodProdProdCommMeasurableEquiv X₁ X₂ Y₁ Y₂) := by
  let σ := prodProdProdCommMeasurableEquiv X₁ X₂ Y₁ Y₂
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  have hlhs :
      ∫⁻ p, f p ∂((P₁.prod P₂).prod (Q₁.prod Q₂)) =
        ∫⁻ x₁, ∫⁻ x₂, ∫⁻ y₁, ∫⁻ y₂, f ((x₁, x₂), (y₁, y₂)) ∂Q₂ ∂Q₁ ∂P₂ ∂P₁ := by
    rw [lintegral_prod _ hf.aemeasurable]
    have hF₁ : Measurable fun x : X₁ × X₂ ↦ ∫⁻ y, f (x, y) ∂(Q₁.prod Q₂) :=
      hf.lintegral_prod_right'
    rw [lintegral_prod _ hF₁.aemeasurable]
    refine lintegral_congr fun x₁ ↦ lintegral_congr fun x₂ ↦ ?_
    exact lintegral_prod _ (hf.comp (measurable_const.prodMk measurable_id)).aemeasurable
  have hrhs :
      ∫⁻ p, f p ∂(((P₁.prod Q₁).prod (P₂.prod Q₂)).map σ) =
        ∫⁻ x₁, ∫⁻ y₁, ∫⁻ x₂, ∫⁻ y₂, f ((x₁, x₂), (y₁, y₂)) ∂Q₂ ∂P₂ ∂Q₁ ∂P₁ := by
    rw [lintegral_map hf σ.measurable]
    have hfσ : Measurable (f ∘ σ) := hf.comp σ.measurable
    change ∫⁻ a, (f ∘ σ) a ∂((P₁.prod Q₁).prod (P₂.prod Q₂)) = _
    rw [lintegral_prod _ hfσ.aemeasurable]
    have hG₁ : Measurable fun a : X₁ × Y₁ ↦ ∫⁻ b : X₂ × Y₂, (f ∘ σ) (a, b) ∂(P₂.prod Q₂) :=
      hfσ.lintegral_prod_right'
    rw [lintegral_prod _ hG₁.aemeasurable]
    refine lintegral_congr fun x₁ ↦ lintegral_congr fun y₁ ↦ ?_
    exact lintegral_prod _
      (hfσ.comp (measurable_const.prodMk measurable_id)).aemeasurable
  rw [hlhs, hrhs]
  refine lintegral_congr fun x₁ ↦ ?_
  have hswap : Measurable fun p : X₂ × Y₁ ↦ ∫⁻ y₂, f ((x₁, p.1), (p.2, y₂)) ∂Q₂ := by
    have hg : Measurable fun p : (X₂ × Y₁) × Y₂ ↦ f ((x₁, p.1.1), (p.1.2, p.2)) :=
      hf.comp ((measurable_const.prodMk (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact hg.lintegral_prod_right'
  exact lintegral_lintegral_swap hswap.aemeasurable

private lemma prod_pi_eq_map_piProd.{u, v} {ι : Type u} [Fintype ι] {α β : ι → Type v}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (μ : ∀ i, Measure (α i)) (ν : ∀ i, Measure (β i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    (Measure.pi μ).prod (Measure.pi ν) =
      (Measure.pi fun i ↦ (μ i).prod (ν i)).map (piProdMeasurableEquiv α β) := by
  classical
  refine Fintype.induction_empty_option
    (P := fun (κ : Type u) [Fintype κ] ↦ ∀ (A B : κ → Type v)
      [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSpace (B i)]
      (μ' : ∀ i, Measure (A i)) (ν' : ∀ i, Measure (B i))
      [∀ i, IsProbabilityMeasure (μ' i)] [∀ i, IsProbabilityMeasure (ν' i)],
      (Measure.pi μ').prod (Measure.pi ν') =
        (Measure.pi fun i ↦ (μ' i).prod (ν' i)).map (piProdMeasurableEquiv A B))
    ?_ ?_ ?_ ι α β μ ν
  · intro κ₁ κ₂ _ e ih A B _ _ μ' ν' _ _
    let _ : Fintype κ₁ := Fintype.ofEquiv κ₂ e.symm
    let φA : (∀ j : κ₁, A (e j)) ≃ᵐ ∀ i : κ₂, A i := MeasurableEquiv.piCongrLeft A e
    let φB : (∀ j : κ₁, B (e j)) ≃ᵐ ∀ i : κ₂, B i := MeasurableEquiv.piCongrLeft B e
    let φAB : (∀ j : κ₁, A (e j) × B (e j)) ≃ᵐ ∀ i : κ₂, A i × B i :=
      MeasurableEquiv.piCongrLeft (fun i ↦ A i × B i) e
    have hμ : (Measure.pi fun j ↦ μ' (e j)).map φA = Measure.pi μ' :=
      Measure.pi_map_piCongrLeft e μ'
    have hν : (Measure.pi fun j ↦ ν' (e j)).map φB = Measure.pi ν' :=
      Measure.pi_map_piCongrLeft e ν'
    have hμν : (Measure.pi fun j ↦ (μ' (e j)).prod (ν' (e j))).map φAB =
        Measure.pi fun i ↦ (μ' i).prod (ν' i) :=
      Measure.pi_map_piCongrLeft e (fun i ↦ (μ' i).prod (ν' i))
    have hcomm : (φA.prodCongr φB) ∘ piProdMeasurableEquiv _ _ =
        piProdMeasurableEquiv A B ∘ φAB := by
      have hfst : ∀ {κ : Type u} (P Q : κ → Type v) {x y : κ} (h : x = y) (p : P x × Q x),
          (h.rec p.1 : P y) = (h.rec p : P y × Q y).1 := by
        rintro _ _ _ _ _ rfl _; rfl
      have hsnd : ∀ {κ : Type u} (P Q : κ → Type v) {x y : κ} (h : x = y) (p : P x × Q x),
          (h.rec p.2 : Q y) = (h.rec p : P y × Q y).2 := by
        rintro _ _ _ _ _ rfl _; rfl
      funext f; ext i
      · exact hfst A B (e.apply_symm_apply i) (f (e.symm i))
      · exact hsnd A B (e.apply_symm_apply i) (f (e.symm i))
    have hmp1 := Measure.map_prod_map (Measure.pi fun i ↦ μ' (e i)) (Measure.pi fun i ↦ ν' (e i))
      φA.measurable φB.measurable
    rw [← hμ, ← hν, ← hμν, hmp1, ih,
      show Prod.map ⇑φA ⇑φB = ⇑(φA.prodCongr φB) from rfl,
      Measure.map_map (φA.prodCongr φB).measurable (piProdMeasurableEquiv _ _).measurable,
      Measure.map_map (piProdMeasurableEquiv A B).measurable φAB.measurable, hcomm]
  · intro A B _ _ μ' ν' _ _
    exact eq_of_subsingleton_prob _ _
  · intro κ _ ih A B _ _ μ' ν' _ _
    let φA : (∀ j : κ, A (some j)) × A none ≃ᵐ ∀ i : Option κ, A i :=
      (MeasurableEquiv.piOptionEquivProd A).symm
    let φB : (∀ j : κ, B (some j)) × B none ≃ᵐ ∀ i : Option κ, B i :=
      (MeasurableEquiv.piOptionEquivProd B).symm
    let φAB : (∀ j : κ, A (some j) × B (some j)) × (A none × B none) ≃ᵐ
        ∀ i : Option κ, A i × B i :=
      (MeasurableEquiv.piOptionEquivProd fun i ↦ A i × B i).symm
    have hμ : ((Measure.pi fun i ↦ μ' (some i)).prod (μ' none)).map φA = Measure.pi μ' :=
      Measure.pi_map_piOptionEquivProd μ'
    have hν : ((Measure.pi fun i ↦ ν' (some i)).prod (ν' none)).map φB = Measure.pi ν' :=
      Measure.pi_map_piOptionEquivProd ν'
    have hμν : ((Measure.pi fun i ↦ (μ' (some i)).prod (ν' (some i))).prod
        ((μ' none).prod (ν' none))).map φAB = Measure.pi fun i ↦ (μ' i).prod (ν' i) :=
      Measure.pi_map_piOptionEquivProd fun i ↦ (μ' i).prod (ν' i)
    let σ := prodProdProdCommMeasurableEquiv
      (∀ j : κ, A (some j)) (A none) (∀ j : κ, B (some j)) (B none)
    have hprod4 :
        ((Measure.pi fun j ↦ μ' (some j)).prod (μ' none)).prod
            ((Measure.pi fun j ↦ ν' (some j)).prod (ν' none)) =
          (((Measure.pi fun j ↦ μ' (some j)).prod (Measure.pi fun j ↦ ν' (some j))).prod
              ((μ' none).prod (ν' none))).map σ :=
      prod_prod_eq_map_prodProdProdComm _ _ _ _ _ _ _ _
    let ψ := (piProdMeasurableEquiv (fun j ↦ A (some j))
      (fun j ↦ B (some j))).prodCongr (MeasurableEquiv.refl (A none × B none))
    have hcomm : ((φA.prodCongr φB) ∘ σ) ∘ ψ = piProdMeasurableEquiv A B ∘ φAB := by
      funext ⟨f, x⟩
      ext i
      · cases i <;> rfl
      · cases i <;> rfl
    have hmap_inner :
        (((Measure.pi fun j ↦ (μ' (some j)).prod (ν' (some j))).prod
            ((μ' none).prod (ν' none))).map ψ) =
          ((Measure.pi fun j ↦ μ' (some j)).prod (Measure.pi fun j ↦ ν' (some j))).prod
            ((μ' none).prod (ν' none)) := by
      rw [show ⇑ψ = Prod.map ⇑(piProdMeasurableEquiv _ _) ⇑(MeasurableEquiv.refl _) from rfl,
        ← Measure.map_prod_map (Measure.pi fun j ↦ (μ' (some j)).prod (ν' (some j)))
          ((μ' none).prod (ν' none)) (piProdMeasurableEquiv _ _).measurable
          (MeasurableEquiv.refl _).measurable,
        ← ih, show ⇑(MeasurableEquiv.refl (A none × B none)) = id from rfl, Measure.map_id]
    have hmp2 := Measure.map_prod_map
      ((Measure.pi fun i ↦ μ' (some i)).prod (μ' none))
      ((Measure.pi fun i ↦ ν' (some i)).prod (ν' none)) φA.measurable φB.measurable
    rw [← hμ, ← hν, ← hμν, hmp2,
      show Prod.map ⇑φA ⇑φB = ⇑(φA.prodCongr φB) from rfl, hprod4,
      ← hmap_inner,
      Measure.map_map (φA.prodCongr φB).measurable σ.measurable,
      Measure.map_map ((φA.prodCongr φB).measurable.comp σ.measurable) ψ.measurable,
      Measure.map_map (piProdMeasurableEquiv A B).measurable φAB.measurable, hcomm]

private lemma pi_map_eval_fun.{u, v} {ι : Type u} [Fintype ι] {X Y : ι → Type v}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {g : ∀ i, X i → Y i} (hg : ∀ i, Measurable (g i)) :
    (Measure.pi μ).map (fun f i ↦ g i (f i)) = Measure.pi fun i ↦ (μ i).map (g i) := by
  have hmeas : Measurable (fun (f : ∀ i, X i) (i : ι) ↦ g i (f i)) :=
    measurable_pi_iff.mpr fun i ↦ (hg i).comp (measurable_pi_apply i)
  have _ : IsProbabilityMeasure ((Measure.pi μ).map (fun f i ↦ g i (f i))) := inferInstance
  have _ : ∀ i, IsProbabilityMeasure ((μ i).map (g i)) := fun _ ↦ inferInstance
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun (f : ∀ i, X i) (i : ι) ↦ g i (f i)) ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ fun i ↦ g i ⁻¹' s i := rfl
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Measure.map_apply (hg i) (hs i)]

/-- **Tensorization of mutual information over independent couplings**: the mutual information of a
product of couplings `(Measure.pi ρ).map (fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2))` equals the
sum of the coordinate mutual informations `∑ i, mutualInfo (ρ i)`. -/
theorem mutualInfo_pi_couplings.{u, v} {ι : Type u} [Fintype ι] {α β : ι → Type v}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (ρ : ∀ i, Measure (α i × β i)) [∀ i, IsProbabilityMeasure (ρ i)] :
    mutualInfo ((Measure.pi ρ).map fun f : ∀ i, α i × β i ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)) =
      ∑ i : ι, mutualInfo (ρ i) := by
  let φ := piProdMeasurableEquiv α β
  have hφ : (φ : (∀ i, α i × β i) → (∀ i, α i) × (∀ i, β i)) =
      fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2) := rfl
  have hfst : ((Measure.pi ρ).map φ).fst = Measure.pi fun i ↦ (ρ i).fst := by
    rw [Measure.fst, Measure.map_map measurable_fst φ.measurable]
    exact pi_map_eval_fun ρ fun _ ↦ measurable_fst
  have hsnd : ((Measure.pi ρ).map φ).snd = Measure.pi fun i ↦ (ρ i).snd := by
    rw [Measure.snd, Measure.map_map measurable_snd φ.measurable]
    exact pi_map_eval_fun ρ fun _ ↦ measurable_snd
  rw [← hφ, mutualInfo_def, hfst, hsnd, prod_pi_eq_map_piProd,
    klDiv_map_measurableEquiv _ _ φ, klDiv_pi_pi]
  simp_rw [← mutualInfo_def]

/-- **Product-marginal mutual information tensorization (left coordinates)**: when the first
marginal `ρ.fst` of a probability measure `ρ` on `(∀ i, α i) × β` factors as the product of its
coordinate marginals, `∑ i, mutualInfo (ρ.map fun p ↦ (p.1 i, p.2)) ≤ mutualInfo ρ`. -/
theorem sum_mutualInfo_eval_fst_le_mutualInfo.{u, v, w} {ι : Type u} [Fintype ι]
    {α : ι → Type v} [∀ i, MeasurableSpace (α i)] [∀ i, StandardBorelSpace (α i)]
    {β : Type w} [MeasurableSpace β] (ρ : Measure ((∀ i, α i) × β)) [IsProbabilityMeasure ρ]
    (hfst : ρ.fst = Measure.pi fun i ↦ ρ.fst.map (Function.eval i)) :
    ∑ i : ι, mutualInfo (ρ.map fun p ↦ (p.1 i, p.2)) ≤ mutualInfo ρ := by
  have hne : Nonempty (∀ i, α i) := by
    by_contra hempty
    have h_univ : (Set.univ : Set ((∀ i, α i) × β)) = ∅ := by
      ext ⟨x, _⟩
      exact absurd ⟨x⟩ hempty
    have h1 := measure_univ (μ := ρ)
    rw [h_univ, measure_empty] at h1
    exact zero_ne_one h1
  let ν : ∀ i, Measure (α i) := fun i ↦ ρ.fst.map (Function.eval i)
  have hν : ∀ i, IsProbabilityMeasure (ν i) := fun _ ↦ inferInstance
  let σ : Measure (β × (∀ i, α i)) := ρ.map Prod.swap
  have hσ_snd : σ.snd = Measure.pi ν := by
    rw [Measure.snd_map_swap, hfst]
  have hσ_dis : σ = σ.fst ⊗ₘ σ.condKernel := (σ.disintegrate σ.condKernel).symm
  have hmi_int :
      mutualInfo ρ = ∫⁻ b, klDiv (σ.condKernel b) (Measure.pi ν) ∂σ.fst := by
    rw [← mutualInfo_swap ρ]
    change mutualInfo σ = _
    rw [mutualInfo_def, hσ_snd]
    conv_lhs => rw [hσ_dis]
    rw [← Measure.compProd_const, Measure.fst_compProd, TauCeti.klDiv_compProd_right]
    rfl
  have hterm : ∀ i : ι,
      mutualInfo (ρ.map fun p ↦ (p.1 i, p.2)) =
        ∫⁻ b, klDiv ((σ.condKernel b).map (Function.eval i)) (ν i) ∂σ.fst := by
    intro i
    let σ_i : Measure (β × α i) := (ρ.map fun p ↦ (p.1 i, p.2)).map Prod.swap
    have hσi_eq : σ_i = σ.map (Prod.map id (Function.eval i)) := by
      dsimp only [σ_i, σ]
      rw [Measure.map_map measurable_swap (by fun_prop),
        Measure.map_map (measurable_id.prodMap (measurable_pi_apply i)) measurable_swap]
      rfl
    have _ : ProbabilityTheory.IsMarkovKernel (σ.condKernel.map (Function.eval i)) :=
      ProbabilityTheory.Kernel.IsMarkovKernel.map σ.condKernel (measurable_pi_apply i)
    have hσi_comp : σ_i = σ.fst ⊗ₘ (σ.condKernel.map (Function.eval i)) := by
      rw [hσi_eq, Measure.compProd_map (measurable_pi_apply i), σ.disintegrate σ.condKernel]
    have hσi_fst : σ_i.fst = σ.fst := by
      rw [hσi_comp, Measure.fst_compProd]
    have hσi_snd : σ_i.snd = ν i := by
      rw [hσi_eq, Measure.snd, Measure.map_map measurable_snd
        (measurable_id.prodMap (measurable_pi_apply i))]
      change σ.map (Function.eval i ∘ Prod.snd) = _
      rw [← Measure.map_map (measurable_pi_apply i) measurable_snd, ← Measure.snd,
        Measure.snd_map_swap]
    rw [← mutualInfo_swap (ρ.map fun p ↦ (p.1 i, p.2))]
    change mutualInfo σ_i = _
    rw [mutualInfo_def, hσi_fst, hσi_snd]
    conv_lhs => rw [hσi_comp]
    rw [← Measure.compProd_const, TauCeti.klDiv_compProd_right]
    refine lintegral_congr fun b ↦ ?_
    rw [ProbabilityTheory.Kernel.map_apply _ (measurable_pi_apply i),
      ProbabilityTheory.Kernel.const_apply]
  have hmeas_term : ∀ i : ι,
      Measurable fun b : β ↦ klDiv ((σ.condKernel b).map (Function.eval i)) (ν i) := fun i ↦ by
    have _ : ProbabilityTheory.IsMarkovKernel (σ.condKernel.map (Function.eval i)) :=
      ProbabilityTheory.Kernel.IsMarkovKernel.map σ.condKernel (measurable_pi_apply i)
    have hcongr :
        (fun b : β ↦ klDiv ((σ.condKernel b).map (Function.eval i)) (ν i)) =
          fun b : β ↦ klDiv ((σ.condKernel.map (Function.eval i)) b)
            (ProbabilityTheory.Kernel.const β (ν i) b) := funext fun b ↦ by
      rw [ProbabilityTheory.Kernel.map_apply _ (measurable_pi_apply i),
        ProbabilityTheory.Kernel.const_apply]
    rw [hcongr]
    exact ProbabilityTheory.Kernel.measurable_klDiv
      (σ.condKernel.map (Function.eval i)) (ProbabilityTheory.Kernel.const β (ν i))
  calc
    ∑ i : ι, mutualInfo (ρ.map fun p ↦ (p.1 i, p.2))
        = ∑ i : ι, ∫⁻ b, klDiv ((σ.condKernel b).map (Function.eval i)) (ν i) ∂σ.fst :=
            Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = ∫⁻ b, ∑ i : ι, klDiv ((σ.condKernel b).map (Function.eval i)) (ν i) ∂σ.fst := by
          rw [← MeasureTheory.lintegral_finsetSum _ fun i _ ↦ hmeas_term i]
    _ ≤ ∫⁻ b, klDiv (σ.condKernel b) (Measure.pi ν) ∂σ.fst :=
          lintegral_mono fun b ↦ sum_klDiv_eval_le_klDiv_pi (σ.condKernel b) ν
    _ = mutualInfo ρ := hmi_int.symm

/-- **Product-marginal mutual information tensorization (paired coordinates)**: when the first
marginal `ρ.fst` of a probability measure `ρ` on `(∀ i, α i) × (∀ i, β i)` factors as the
product of its coordinate marginals,
`∑ i, mutualInfo (ρ.map fun p ↦ (p.1 i, p.2 i)) ≤ mutualInfo ρ`. -/
theorem sum_mutualInfo_eval_le_mutualInfo.{u, v, w} {ι : Type u} [Fintype ι]
    {α : ι → Type v} [∀ i, MeasurableSpace (α i)] [∀ i, StandardBorelSpace (α i)]
    {β : ι → Type w} [∀ i, MeasurableSpace (β i)]
    (ρ : Measure ((∀ i, α i) × (∀ i, β i))) [IsProbabilityMeasure ρ]
    (hfst : ρ.fst = Measure.pi fun i ↦ ρ.fst.map (Function.eval i)) :
    ∑ i : ι, mutualInfo (ρ.map fun p ↦ (p.1 i, p.2 i)) ≤ mutualInfo ρ := by
  refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_)
    (sum_mutualInfo_eval_fst_le_mutualInfo ρ hfst)
  have hmap : (ρ.map fun p ↦ (p.1 i, p.2 i)) =
      (ρ.map fun p ↦ (p.1 i, p.2)).map (Prod.map id (Function.eval i)) := by
    rw [Measure.map_map (measurable_id.prodMap (measurable_pi_apply i)) (by fun_prop)]
    rfl
  rw [hmap]
  exact mutualInfo_map_prodMap_le _ measurable_id (measurable_pi_apply i)

end InformationTheory

end
