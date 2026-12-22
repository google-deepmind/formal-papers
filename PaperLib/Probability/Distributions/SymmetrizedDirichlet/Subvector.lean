/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Distributions.SymmetrizedDirichlet.Density
public import TauCeti.Probability.Distributions.Beta.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.ChangeOfVariables
import TauCeti.Probability.Distributions.Beta.PDF
import TauCeti.Probability.Distributions.Dirichlet.Factorization
import TauCeti.Probability.Distributions.Dirichlet.Marginal
import TauCeti.Probability.Distributions.Gamma.Beta
import TauCeti.Probability.Distributions.Gamma.Sum

/-!
# Subvector Representations and Marginal Densities of Generalized Symmetrized Dirichlet Laws

This file develops the subvector marginal theory for the symmetrized Dirichlet ($\mathcal{SD}$)
and generalized symmetrized Dirichlet ($\mathcal{GSD}$) distributions of Fang, Kotz, and Ng
(1990) and Hashorva (2009), building directly on `TauCeti.Probability.dirichletMeasure`,
`TauCeti.Probability.betaMeasure`, and `PaperLib.Probability.Distributions.SymmetrizedDirichlet`.

## Main declarations

- `ProbabilityTheory.map_restrict_dirichletMeasure_factorization`: block neutrality of the
  Dirichlet distribution, decomposing a proper nonempty subvector into an independent Beta
  block-total weight and a lower-dimensional Dirichlet vector.
- `ProbabilityTheory.subvectorRadialMeasure`, `ProbabilityTheory.subvectorRadialMeasure_def`,
  `ProbabilityTheory.isProbabilityMeasure_subvectorRadialMeasure`,
  `ProbabilityTheory.ae_pos_subvectorRadialMeasure`,
  `ProbabilityTheory.ae_nonneg_subvectorRadialMeasure`: the induced radial law `R * √B` for a
  subvector of a $\mathcal{GSD}$ distribution.
- `ProbabilityTheory.map_restrict_symmDirichletMeasure`,
  `ProbabilityTheory.map_restrict_genSymmDirichletMeasure`: stochastic subvector representations
  for $\mathcal{SD}(\alpha)$ and $\mathcal{GSD}(\alpha, \mu_R)$.
- `ProbabilityTheory.subvectorRadialPDFReal`, `ProbabilityTheory.subvectorRadialPDFReal_def`,
  `ProbabilityTheory.subvectorRadialPDFReal_of_pos`,
  `ProbabilityTheory.subvectorRadialPDFReal_of_nonpos`,
  `ProbabilityTheory.subvectorRadialPDFReal_nonneg`,
  `ProbabilityTheory.measurable_subvectorRadialPDFReal`,
  `ProbabilityTheory.map_mul_sqrt_betaMeasure`,
  `ProbabilityTheory.subvectorRadialMeasure_eq_withDensity`: exact integral density formula for
  `subvectorRadialMeasure`.
- `ProbabilityTheory.subvectorLinearPDFReal`, `ProbabilityTheory.subvectorLinearPDFReal_def`,
  `ProbabilityTheory.map_mulVec_transpose_subvector_eq_withDensity`: exact Lebesgue density of
  a linearly transformed proper nonempty subvector `Aᵀ *ᵥ X_I` of a $\mathcal{GSD}$ vector.
- `ProbabilityTheory.map_mulVec_transpose_castSucc_genSymmDirichletMeasure_one`: simplified
  subvector density when the dropped coordinate has shape `1` (`Fin.snoc α 1`).
- `ProbabilityTheory.map_eval_sq_genSymmDirichletMeasure`,
  `ProbabilityTheory.map_eval_mulVec_transpose_sq_genSymmDirichletMeasure`: univariate squared
  coordinate marginals.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal Matrix

namespace ProbabilityTheory

open TauCeti.Probability

/-! ### Dirichlet block neutrality and subvector $\mathcal{GSD}$ representations -/

section SubvectorRepresentation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Auxiliary Gamma--Beta ratio pushforward for `(δ ⊗ Γ(a, 1)) ⊗ Γ(b, 1)`: pushing forward by
`((w, s), t) ↦ (s / (s + t), w)` produces `Beta(a, b) ⊗ δ`. -/
private theorem map_prod_prod_gammaMeasure_div_add_left {α : Type*} [MeasurableSpace α]
    (δ : Measure α) [SFinite δ] {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((δ.prod (gammaMeasure a 1)).prod (gammaMeasure b 1)).map
        (fun z ↦ (z.1.2 / (z.1.2 + z.2), z.1.1)) =
      (betaMeasure a b).prod δ := by
  have _ := isProbabilityMeasure_gammaMeasure ha one_pos
  have _ := isProbabilityMeasure_gammaMeasure hb one_pos
  have _ := isProbabilityMeasureBeta ha hb
  calc
    _ = (δ.prod ((gammaMeasure a 1).prod (gammaMeasure b 1))).map
          (fun z ↦ (z.2.1 / (z.2.1 + z.2.2), z.1)) := by
      rw [← Measure.prodAssoc_prod, Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = ((δ.prod ((gammaMeasure a 1).prod (gammaMeasure b 1))).map
          (Prod.map id (fun q : ℝ × ℝ ↦ q.1 / (q.1 + q.2)))).map Prod.swap := by
      rw [Measure.map_map measurable_swap (by fun_prop)]
      rfl
    _ = (betaMeasure a b).prod δ := by
      rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id,
        map_div_add_gammaMeasure ha hb one_pos, Measure.prod_swap]

/-- **Dirichlet block neutrality.** For a proper nonempty block `I : Finset ι` and positive shape
vector `α`, restricting `dirichletMeasure α` to `I` produces the product of an independent
`betaMeasure (∑ i ∈ I, α i) (∑ i ∈ Iᶜ, α i)` block-total weight and the lower-dimensional
`dirichletMeasure (fun i : I ↦ α i.1)`. -/
public theorem map_restrict_dirichletMeasure_factorization {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    {I : Finset ι} (hI : I.Nonempty) (hIc : Iᶜ.Nonempty) :
    (dirichletMeasure α).map (fun d (i : I) ↦ d i.val) =
      ((betaMeasure (∑ i ∈ I, α i) (∑ i ∈ Iᶜ, α i)).prod
        (dirichletMeasure fun i : I ↦ α i.val)).map (fun p (i : I) ↦ p.1 * p.2 i) := by
  have _ : Nonempty ι := ⟨hI.choose⟩
  have _ : Nonempty I := hI.to_subtype
  have hnotI_ne : Nonempty {j : ι // j ∉ I} := by
    obtain ⟨j, hj⟩ := hIc
    exact ⟨⟨j, Finset.mem_compl.mp hj⟩⟩
  have hαI : ∀ i : I, 0 < α i.val := fun i ↦ hα i.val
  have hαIc : ∀ j : {j : ι // j ∉ I}, 0 < α j.val := fun j ↦ hα j.val
  have hαI_sum : ∑ i : I, α i.val = ∑ i ∈ I, α i := Finset.sum_coe_sort I α
  have hαIc_sum : ∑ j : {j : ι // j ∉ I}, α j.val = ∑ i ∈ Iᶜ, α i := by
    symm
    exact Finset.sum_subtype Iᶜ (fun _ ↦ Finset.mem_compl) α
  have hsumI_pos : 0 < ∑ i ∈ I, α i := Finset.sum_pos (fun i _ ↦ hα i) hI
  have hsumIc_pos : 0 < ∑ i ∈ Iᶜ, α i := Finset.sum_pos (fun i _ ↦ hα i) hIc
  have _ : ∀ i : ι, IsProbabilityMeasure (gammaMeasure (α i) 1) :=
    fun i ↦ isProbabilityMeasure_gammaMeasure (hα i) one_pos
  have _ : IsProbabilityMeasure (dirichletMeasure fun i : I ↦ α i.val) :=
    isProbabilityMeasure_dirichletMeasure hαI
  have : IsProbabilityMeasure (gammaMeasure (∑ i ∈ I, α i) 1) :=
    isProbabilityMeasure_gammaMeasure hsumI_pos one_pos
  have : IsProbabilityMeasure (gammaMeasure (∑ i ∈ Iᶜ, α i) 1) :=
    isProbabilityMeasure_gammaMeasure hsumIc_pos one_pos
  set μI : Measure (I → ℝ) := Measure.pi fun i : I ↦ gammaMeasure (α i.val) 1
  set μIc : Measure ({j : ι // j ∉ I} → ℝ) :=
    Measure.pi fun j : {j : ι // j ∉ I} ↦ gammaMeasure (α j.val) 1
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) (· ∈ I)
  have hsplit : (μI.prod μIc).map e.symm = Measure.pi fun i : ι ↦ gammaMeasure (α i) 1 := by
    have hmp := (measurePreserving_piEquivPiSubtypeProd
      (fun i : ι ↦ gammaMeasure (α i) 1) (· ∈ I)).symm.map_eq
    have hI_eq : μI = @Measure.pi I (fun _ ↦ ℝ) (Subtype.fintype (· ∈ I)) _
        (fun i ↦ gammaMeasure (α i.val) 1) := by
      suffices ∀ (f₁ f₂ : Fintype I),
          @Measure.pi I (fun _ ↦ ℝ) f₁ _ (fun i ↦ gammaMeasure (α i.val) 1) =
            @Measure.pi I (fun _ ↦ ℝ) f₂ _ (fun i ↦ gammaMeasure (α i.val) 1) from this _ _
      intro f₁ f₂; cases Subsingleton.elim f₁ f₂; rfl
    have hIc_eq : μIc = @Measure.pi {j : ι // j ∉ I} (fun _ ↦ ℝ)
        (Subtype.fintype (fun x ↦ ¬ x ∈ I)) _ (fun j ↦ gammaMeasure (α j.val) 1) := by
      suffices ∀ (f₁ f₂ : Fintype {j : ι // j ∉ I}),
          @Measure.pi {j : ι // j ∉ I} (fun _ ↦ ℝ) f₁ _ (fun j ↦ gammaMeasure (α j.val) 1) =
            @Measure.pi {j : ι // j ∉ I} (fun _ ↦ ℝ) f₂ _ (fun j ↦ gammaMeasure (α j.val) 1) from
        this _ _
      intro f₁ f₂; cases Subsingleton.elim f₁ f₂; rfl
    rw [hI_eq, hIc_eq]
    exact hmp
  have hfacI : μI.map (fun g ↦ (dirichletNormalize g, ∑ i : I, g i)) =
      (dirichletMeasure fun i : I ↦ α i.val).prod (gammaMeasure (∑ i ∈ I, α i) 1) := by
    rw [← hαI_sum]
    exact map_dirichletNormalize_sum_pi_gammaMeasure hαI one_pos
  have hsumIc : μIc.map (fun g ↦ ∑ j : {j : ι // j ∉ I}, g j) =
      gammaMeasure (∑ i ∈ Iᶜ, α i) 1 := by
    have hindep : iIndepFun (fun (j : {j : ι // j ∉ I}) (g : {j : ι // j ∉ I} → ℝ) ↦ g j) μIc :=
      iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
    have hlaw : ∀ j : {j : ι // j ∉ I},
        HasLaw (fun g : {j : ι // j ∉ I} → ℝ ↦ g j) (gammaMeasure (α j.val) 1) μIc :=
      fun j ↦ (measurePreserving_eval
        (fun k : {j : ι // j ∉ I} ↦ gammaMeasure (α k.val) 1) j).hasLaw
    rw [← hαIc_sum]
    exact (hindep.hasLaw_sum_gammaMeasure one_pos Finset.univ_nonempty
      (fun j _ ↦ hαIc j) (fun j _ ↦ hlaw j)).map_eq
  have h_ae : ∀ᵐ p ∂(μI.prod μIc),
      (fun d : EuclideanSpace ℝ ι ↦ fun i : I ↦ d i.val) (dirichletNormalize (e.symm p)) =
        (fun z : (EuclideanSpace ℝ I × ℝ) × ℝ ↦
          fun i : I ↦ (z.1.2 / (z.1.2 + z.2)) * z.1.1 i)
          ((dirichletNormalize p.1, ∑ i : I, p.1 i), ∑ j : {j : ι // j ∉ I}, p.2 j) := by
    have hpos1 : ∀ᵐ p ∂(μI.prod μIc), 0 < ∑ i : I, p.1 i :=
      (Measure.quasiMeasurePreserving_fst (ν := μIc)).ae
        (ae_pos_sum_pi_gammaMeasure (fun i : I ↦ α i.val) (fun _ ↦ 1))
    filter_upwards [hpos1] with p hS1
    ext i
    change dirichletNormalize (e.symm p) i.val =
      (∑ k : I, p.1 k) / ((∑ k : I, p.1 k) + ∑ j : {j : ι // j ∉ I}, p.2 j) *
        dirichletNormalize p.1 i
    rw [dirichletNormalize_apply, dirichletNormalize_apply]
    have he_in : ∀ k : I, e.symm p k.val = p.1 k := fun k ↦ by
      change (Equiv.piEquivPiSubtypeProd (· ∈ I) (fun _ : ι ↦ ℝ)).symm p k.val = p.1 k
      rw [Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_left k.property]
    have he_out : ∀ j : {j : ι // j ∉ I}, e.symm p j.val = p.2 j := fun j ↦ by
      change (Equiv.piEquivPiSubtypeProd (· ∈ I) (fun _ : ι ↦ ℝ)).symm p j.val = p.2 j
      rw [Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_right j.property]
    have hsum_eq : ∑ k : ι, e.symm p k = (∑ k : I, p.1 k) + ∑ j : {j : ι // j ∉ I}, p.2 j := by
      rw [← Finset.sum_add_sum_compl I (fun k ↦ e.symm p k)]
      congr 1
      · rw [← Finset.sum_coe_sort I (fun k ↦ e.symm p k)]
        exact Finset.sum_congr rfl fun k _ ↦ he_in k
      · rw [Finset.sum_subtype Iᶜ (fun _ ↦ Finset.mem_compl) (fun k ↦ e.symm p k)]
        exact Finset.sum_congr rfl fun j _ ↦ he_out j
    rw [he_in i, hsum_eq]
    field_simp [hS1.ne']
  rw [dirichletMeasure_of_pos hα, ← hsplit,
    Measure.map_map (by fun_prop) measurable_dirichletNormalize,
    Measure.map_map (by fun_prop) e.symm.measurable]
  calc
    (μI.prod μIc).map
        (((fun d : EuclideanSpace ℝ ι ↦ fun i : I ↦ d i.val) ∘ dirichletNormalize) ∘ e.symm)
        = (μI.prod μIc).map
            ((fun z : (EuclideanSpace ℝ I × ℝ) × ℝ ↦
                fun i : I ↦ (z.1.2 / (z.1.2 + z.2)) * z.1.1 i) ∘
              Prod.map (fun g ↦ (dirichletNormalize g, ∑ i : I, g i))
                (fun g ↦ ∑ j : {j : ι // j ∉ I}, g j)) := Measure.map_congr h_ae
    _ = (((dirichletMeasure fun i : I ↦ α i.val).prod (gammaMeasure (∑ i ∈ I, α i) 1)).prod
          (gammaMeasure (∑ i ∈ Iᶜ, α i) 1)).map
            (fun z ↦ fun i : I ↦ (z.1.2 / (z.1.2 + z.2)) * z.1.1 i) := by
          rw [← Measure.map_map (by fun_prop) (by fun_prop),
            ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), hfacI, hsumIc]
    _ = (((dirichletMeasure fun i : I ↦ α i.val).prod (gammaMeasure (∑ i ∈ I, α i) 1)).prod
          (gammaMeasure (∑ i ∈ Iᶜ, α i) 1)).map
            ((fun p : ℝ × EuclideanSpace ℝ I ↦ fun i : I ↦ p.1 * p.2 i) ∘
              (fun z : (EuclideanSpace ℝ I × ℝ) × ℝ ↦ (z.1.2 / (z.1.2 + z.2), z.1.1))) := rfl
    _ = ((betaMeasure (∑ i ∈ I, α i) (∑ i ∈ Iᶜ, α i)).prod
          (dirichletMeasure fun i : I ↦ α i.val)).map (fun p (i : I) ↦ p.1 * p.2 i) := by
          rw [← Measure.map_map (by fun_prop) (by fun_prop),
            map_prod_prod_gammaMeasure_div_add_left _ hsumI_pos hsumIc_pos]

/-- Induced radial law `R * √B` of a subvector of a $\mathcal{GSD}(\alpha, \mu_R)$ vector, where
`R ~ μR` is independent of `B ~ Beta(a, b)`. For a block `I`, `a = ∑ i ∈ I, α i` is the block
shape sum and `b = ∑ i ∈ Iᶜ, α i` is the complementary shape sum. -/
@[expose] public def subvectorRadialMeasure (a b : ℝ) (μR : Measure ℝ) : Measure ℝ :=
  (μR.prod (betaMeasure a b)).map fun p ↦ p.1 * Real.sqrt p.2

/-- Unfolding identity for `subvectorRadialMeasure`. -/
public theorem subvectorRadialMeasure_def (a b : ℝ) (μR : Measure ℝ) :
    subvectorRadialMeasure a b μR = (μR.prod (betaMeasure a b)).map fun p ↦ p.1 * Real.sqrt p.2 :=
  rfl

/-- `subvectorRadialMeasure a b μR` is a probability measure when `a > 0`, `b > 0`, and `μR` is a
probability measure. -/
public theorem isProbabilityMeasure_subvectorRadialMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (μR : Measure ℝ) [IsProbabilityMeasure μR] :
    IsProbabilityMeasure (subvectorRadialMeasure a b μR) := by
  have _ := isProbabilityMeasureBeta ha hb
  rw [subvectorRadialMeasure_def]
  exact ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- If `μR` is supported on `(0, ∞)` and `a, b > 0`, then `subvectorRadialMeasure a b μR` is
supported on `(0, ∞)`. -/
public theorem ae_pos_subvectorRadialMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (μR : Measure ℝ) (hR : ∀ᵐ r ∂μR, 0 < r) :
    ∀ᵐ z ∂subvectorRadialMeasure a b μR, 0 < z := by
  have _ := isProbabilityMeasureBeta ha hb
  rw [subvectorRadialMeasure_def, ae_map_iff (by fun_prop) measurableSet_Ioi]
  have h1 : ∀ᵐ p ∂(μR.prod (betaMeasure a b)), 0 < p.1 :=
    (Measure.quasiMeasurePreserving_fst (ν := betaMeasure a b)).ae hR
  have h2 : ∀ᵐ p ∂(μR.prod (betaMeasure a b)), p.2 ∈ Ioo (0 : ℝ) 1 :=
    (Measure.quasiMeasurePreserving_snd (μ := μR)).ae (ae_mem_Ioo_betaMeasure a b)
  filter_upwards [h1, h2] with p hp1 hp2
  exact mul_pos hp1 (Real.sqrt_pos.mpr hp2.1)

/-- If `μR` is supported on `[0, ∞)` and `a, b > 0`, then `subvectorRadialMeasure a b μR` is
supported on `[0, ∞)`. -/
public theorem ae_nonneg_subvectorRadialMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (μR : Measure ℝ) (hR : ∀ᵐ r ∂μR, 0 ≤ r) :
    ∀ᵐ z ∂subvectorRadialMeasure a b μR, 0 ≤ z := by
  have _ := isProbabilityMeasureBeta ha hb
  rw [subvectorRadialMeasure_def, ae_map_iff (by fun_prop) measurableSet_Ici]
  have h1 : ∀ᵐ p ∂(μR.prod (betaMeasure a b)), 0 ≤ p.1 :=
    (Measure.quasiMeasurePreserving_fst (ν := betaMeasure a b)).ae hR
  filter_upwards [h1] with p hp1
  exact mul_nonneg hp1 (Real.sqrt_nonneg _)

/-- **Subvector representation of $\mathcal{SD}(\alpha)$.** Restricting a symmetrized Dirichlet
vector to a proper nonempty index subset `I` yields a generalized symmetrized Dirichlet vector
with shape `α|_I` and radial law `√B`, where `B ~ Beta(∑_{i ∈ I} α_i, ∑_{i ∉ I} α_i)`. -/
public theorem map_restrict_symmDirichletMeasure {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    {I : Finset ι} (hI : I.Nonempty) (hIc : Iᶜ.Nonempty) :
    (symmDirichletMeasure α).map (fun u (i : I) ↦ u i.val) =
      genSymmDirichletMeasure (fun i : I ↦ α i.val)
        ((betaMeasure (∑ i ∈ I, α i) (∑ i ∈ Iᶜ, α i)).map Real.sqrt) := by
  have _ : Nonempty ι := ⟨hI.choose⟩
  have _ : Nonempty I := hI.to_subtype
  have hαI : ∀ i : I, 0 < α i.val := fun i ↦ hα i.val
  have hsumI_pos : 0 < ∑ i ∈ I, α i := Finset.sum_pos (fun i _ ↦ hα i) hI
  have hsumIc_pos : 0 < ∑ i ∈ Iᶜ, α i := Finset.sum_pos (fun i _ ↦ hα i) hIc
  have _ : IsProbabilityMeasure (dirichletMeasure α) := isProbabilityMeasure_dirichletMeasure hα
  have _ : IsProbabilityMeasure (dirichletMeasure fun i : I ↦ α i.val) :=
    isProbabilityMeasure_dirichletMeasure hαI
  have : IsProbabilityMeasure (betaMeasure (∑ i ∈ I, α i) (∑ i ∈ Iᶜ, α i)) :=
    isProbabilityMeasureBeta hsumI_pos hsumIc_pos
  have hrad_proj : (Measure.pi fun _ : ι ↦ rademacherMeasure).map (fun s (i : I) ↦ s i.val) =
      Measure.pi fun _ : I ↦ rademacherMeasure :=
    (TauCeti.measurePreserving_pi_comp_embedding (fun _ : ι ↦ rademacherMeasure)
      (Function.Embedding.subtype (· ∈ I))).map_eq
  set μS : Measure (I → ℝ) := Measure.pi fun _ : I ↦ rademacherMeasure
  set μB : Measure ℝ := betaMeasure (∑ i ∈ I, α i) (∑ i ∈ Iᶜ, α i)
  set μD : Measure (EuclideanSpace ℝ I) := dirichletMeasure fun i : I ↦ α i.val
  have hstep1 : (symmDirichletMeasure α).map (fun u (i : I) ↦ u i.val) =
      (μS.prod (μB.prod μD)).map
        (fun p (i : I) ↦ p.1 i * Real.sqrt (p.2.1 * p.2.2 i)) := by
    rw [symmDirichletMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
    change ((Measure.pi fun _ : ι ↦ rademacherMeasure).prod (dirichletMeasure α)).map
        ((fun p : (I → ℝ) × (I → ℝ) ↦ fun i : I ↦ p.1 i * Real.sqrt (p.2 i)) ∘
          Prod.map (fun s (i : I) ↦ s i.val) (fun d (i : I) ↦ d i.val)) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), hrad_proj,
      map_restrict_dirichletMeasure_factorization hα hI hIc]
    have hprod_eq : μS.prod ((μB.prod μD).map fun p (i : I) ↦ p.1 * p.2 i) =
        (μS.prod (μB.prod μD)).map (Prod.map id fun p (i : I) ↦ p.1 * p.2 i) := by
      rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id]
    rw [hprod_eq, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have h_ae : ∀ᵐ p ∂(μS.prod (μB.prod μD)),
      (fun i : I ↦ p.1 i * Real.sqrt (p.2.1 * p.2.2 i)) =
        Real.sqrt p.2.1 • (fun i : I ↦ p.1 i * Real.sqrt (p.2.2 i)) := by
    have hB : ∀ᵐ p ∂(μS.prod (μB.prod μD)), p.2.1 ∈ Ioo (0 : ℝ) 1 :=
      (Measure.quasiMeasurePreserving_fst (ν := μD)).comp
        (Measure.quasiMeasurePreserving_snd (μ := μS)) |>.ae (ae_mem_Ioo_betaMeasure _ _)
    filter_upwards [hB] with p hpB
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, Real.sqrt_mul hpB.1.le]
    ring
  rw [hstep1, Measure.map_congr h_ae]
  have hreassoc : (μS.prod (μB.prod μD)).map (fun p ↦ (p.2.1, (p.1, p.2.2))) =
      μB.prod (μS.prod μD) := by
    have hswapD : (μS.prod μB).prod μD =
        ((μB.prod μS).prod μD).map (Prod.map Prod.swap id) := by
      rw [← Measure.map_prod_map _ _ measurable_swap measurable_id, Measure.map_id,
        Measure.prod_swap]
    calc
      (μS.prod (μB.prod μD)).map (fun p ↦ (p.2.1, (p.1, p.2.2)))
          = ((μS.prod μB).prod μD).map (fun q ↦ (q.1.2, (q.1.1, q.2))) := by
        rw [← Measure.prodAssoc_prod, Measure.map_map (by fun_prop) (by fun_prop)]
        rfl
      _ = ((μB.prod μS).prod μD).map (fun q ↦ (q.1.1, (q.1.2, q.2))) := by
        rw [hswapD, Measure.map_map (by fun_prop) (by fun_prop)]
        rfl
      _ = μB.prod (μS.prod μD) := (measurePreserving_prodAssoc μB μS μD).map_eq
  rw [genSymmDirichletMeasure_def, symmDirichletMeasure_def,
    Measure.map_prod_map _ _ Real.continuous_sqrt.measurable (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop), ← hreassoc,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- **Subvector representation of `GSD(α, μR)`.** Restricting a generalized symmetrized
Dirichlet vector `X ~ GSD(α, μR)` to a proper nonempty subset `I` gives
`GSD(α|_I, subvectorRadialMeasure (∑_{i ∈ I} α_i) (∑_{i ∉ I} α_i) μR)`. -/
public theorem map_restrict_genSymmDirichletMeasure {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    (μR : Measure ℝ) {I : Finset ι} (hI : I.Nonempty) (hIc : Iᶜ.Nonempty) :
    (genSymmDirichletMeasure α μR).map (fun x (i : I) ↦ x i.val) =
      genSymmDirichletMeasure (fun i : I ↦ α i.val)
        (subvectorRadialMeasure (∑ i ∈ I, α i) (∑ i ∈ Iᶜ, α i) μR) := by
  have _ : Nonempty ι := ⟨hI.choose⟩
  have _ : Nonempty I := hI.to_subtype
  have hαI : ∀ i : I, 0 < α i.val := fun i ↦ hα i.val
  have hsumI_pos : 0 < ∑ i ∈ I, α i := Finset.sum_pos (fun i _ ↦ hα i) hI
  have hsumIc_pos : 0 < ∑ i ∈ Iᶜ, α i := Finset.sum_pos (fun i _ ↦ hα i) hIc
  have _ : IsProbabilityMeasure (symmDirichletMeasure α) :=
    isProbabilityMeasure_symmDirichletMeasure hα
  have _ : IsProbabilityMeasure (symmDirichletMeasure fun i : I ↦ α i.val) :=
    isProbabilityMeasure_symmDirichletMeasure hαI
  have : IsProbabilityMeasure (betaMeasure (∑ i ∈ I, α i) (∑ i ∈ Iᶜ, α i)) :=
    isProbabilityMeasureBeta hsumI_pos hsumIc_pos
  have : IsProbabilityMeasure ((betaMeasure (∑ i ∈ I, α i) (∑ i ∈ Iᶜ, α i)).map Real.sqrt) :=
    ⟨by rw [Measure.map_apply Real.continuous_sqrt.measurable MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  set μB : Measure ℝ := betaMeasure (∑ i ∈ I, α i) (∑ i ∈ Iᶜ, α i)
  set μU : Measure (I → ℝ) := symmDirichletMeasure fun i : I ↦ α i.val
  have h1 : μR.prod (genSymmDirichletMeasure (fun i : I ↦ α i.val) (μB.map Real.sqrt)) =
      (μR.prod (μB.prod μU)).map (Prod.map id fun q ↦ Real.sqrt q.1 • q.2) := by
    have hinner : genSymmDirichletMeasure (fun i : I ↦ α i.val) (μB.map Real.sqrt) =
        (μB.prod μU).map fun q ↦ Real.sqrt q.1 • q.2 := by
      rw [genSymmDirichletMeasure_def]
      have hprod : (μB.map Real.sqrt).prod μU = (μB.prod μU).map (Prod.map Real.sqrt id) := by
        rw [← Measure.map_prod_map _ _ Real.continuous_sqrt.measurable measurable_id,
          Measure.map_id]
      rw [hprod, Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    rw [hinner, ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id]
  have h2 : (subvectorRadialMeasure (∑ i ∈ I, α i) (∑ i ∈ Iᶜ, α i) μR).prod μU =
      ((μR.prod μB).prod μU).map (Prod.map (fun p ↦ p.1 * Real.sqrt p.2) id) := by
    rw [subvectorRadialMeasure_def, ← Measure.map_prod_map _ _ (by fun_prop) measurable_id,
      Measure.map_id]
  rw [genSymmDirichletMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
  change (μR.prod (symmDirichletMeasure α)).map
      ((fun p : ℝ × (I → ℝ) ↦ p.1 • p.2) ∘ Prod.map id (fun u (i : I) ↦ u i.val)) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id,
    map_restrict_symmDirichletMeasure hα hI hIc, h1, Measure.map_map (by fun_prop) (by fun_prop)]
  rw [genSymmDirichletMeasure_def, h2, Measure.map_map (by fun_prop) (by fun_prop),
    ← (measurePreserving_prodAssoc μR μB μU).symm.map_eq,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext p
  simp [MeasurableEquiv.prodAssoc, mul_smul]

end SubvectorRepresentation

/-! ### Marginal radial density of a subvector -/

section SubvectorRadialDensity

/-- Real-valued Lebesgue density of the induced subvector radial variable `R * √B` with total
shape `αbar` and block shape `αIbar`, matching `subvectorRadialMeasure a b μR` under
`a = αIbar` and `b = αbar - αIbar` (equivalently `αbar = a + b` and `αIbar = a`). -/
@[expose] public def subvectorRadialPDFReal (αbar αIbar : ℝ) (μR : Measure ℝ) (z : ℝ) : ℝ :=
  if 0 < z then
    2 * z ^ (2 * αIbar - 1) *
      (Real.Gamma αbar / (Real.Gamma αIbar * Real.Gamma (αbar - αIbar))) *
      ∫ r in Ioi z, (r ^ 2 - z ^ 2) ^ (αbar - αIbar - 1) * r ^ (-2 * (αbar - 1)) ∂μR
  else 0

/-- Unfolding identity for `subvectorRadialPDFReal`. -/
public theorem subvectorRadialPDFReal_def (αbar αIbar : ℝ) (μR : Measure ℝ) (z : ℝ) :
    subvectorRadialPDFReal αbar αIbar μR z =
      if 0 < z then
        2 * z ^ (2 * αIbar - 1) *
          (Real.Gamma αbar / (Real.Gamma αIbar * Real.Gamma (αbar - αIbar))) *
          ∫ r in Ioi z, (r ^ 2 - z ^ 2) ^ (αbar - αIbar - 1) * r ^ (-2 * (αbar - 1)) ∂μR
      else 0 :=
  rfl

/-- Evaluation of `subvectorRadialPDFReal` on `(0, ∞)`. -/
@[simp]
public theorem subvectorRadialPDFReal_of_pos (αbar αIbar : ℝ) (μR : Measure ℝ) {z : ℝ}
    (hz : 0 < z) :
    subvectorRadialPDFReal αbar αIbar μR z =
      2 * z ^ (2 * αIbar - 1) *
        (Real.Gamma αbar / (Real.Gamma αIbar * Real.Gamma (αbar - αIbar))) *
        ∫ r in Ioi z, (r ^ 2 - z ^ 2) ^ (αbar - αIbar - 1) * r ^ (-2 * (αbar - 1)) ∂μR :=
  ite_eq_left hz

/-- `subvectorRadialPDFReal` vanishes on `(-∞, 0]`. -/
@[simp]
public theorem subvectorRadialPDFReal_of_nonpos (αbar αIbar : ℝ) (μR : Measure ℝ) {z : ℝ}
    (hz : z ≤ 0) :
    subvectorRadialPDFReal αbar αIbar μR z = 0 :=
  ite_eq_right (not_lt.mpr hz)

/-- `subvectorRadialPDFReal` is nonnegative everywhere when `0 < αIbar < αbar`. -/
public theorem subvectorRadialPDFReal_nonneg {αbar αIbar : ℝ} (hI : 0 < αIbar)
    (hdiff : 0 < αbar - αIbar) (μR : Measure ℝ) (z : ℝ) :
    0 ≤ subvectorRadialPDFReal αbar αIbar μR z := by
  by_cases hz : 0 < z
  · rw [subvectorRadialPDFReal_of_pos αbar αIbar μR hz]
    have hαbar : 0 < αbar := by linarith
    have hΓ1 : 0 < Real.Gamma αbar := Real.Gamma_pos_of_pos hαbar
    have hΓ2 : 0 < Real.Gamma αIbar := Real.Gamma_pos_of_pos hI
    have hΓ3 : 0 < Real.Gamma (αbar - αIbar) := Real.Gamma_pos_of_pos hdiff
    have hint : 0 ≤ ∫ r in Ioi z,
        (r ^ 2 - z ^ 2) ^ (αbar - αIbar - 1) * r ^ (-2 * (αbar - 1)) ∂μR := by
      refine setIntegral_nonneg measurableSet_Ioi fun r hr ↦ ?_
      have hr_pos : 0 < r := lt_trans hz hr
      have hsq : 0 ≤ r ^ 2 - z ^ 2 := sub_nonneg.mpr (sq_le_sq' (by linarith) (le_of_lt hr))
      exact mul_nonneg (Real.rpow_nonneg hsq _) (Real.rpow_nonneg hr_pos.le _)
    positivity
  · rw [subvectorRadialPDFReal_of_nonpos αbar αIbar μR (not_lt.mp hz)]

/-- `subvectorRadialPDFReal` is measurable for any s-finite radial measure `μR`. -/
@[fun_prop]
public theorem measurable_subvectorRadialPDFReal (αbar αIbar : ℝ) (μR : Measure ℝ) [SFinite μR] :
    Measurable (subvectorRadialPDFReal αbar αIbar μR) := by
  have hint_meas : Measurable (fun z : ℝ ↦
      ∫ r in Ioi z, (r ^ 2 - z ^ 2) ^ (αbar - αIbar - 1) * r ^ (-2 * (αbar - 1)) ∂μR) := by
    let F : ℝ × ℝ → ℝ := fun p ↦
      if p.1 < p.2 then (p.2 ^ 2 - p.1 ^ 2) ^ (αbar - αIbar - 1) * p.2 ^ (-2 * (αbar - 1)) else 0
    have hF_meas : Measurable F :=
      Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (by fun_prop) measurable_const
    have hEq : (fun z : ℝ ↦ ∫ r in Ioi z,
        (r ^ 2 - z ^ 2) ^ (αbar - αIbar - 1) * r ^ (-2 * (αbar - 1)) ∂μR) =
        fun z ↦ ∫ r, F (z, r) ∂μR := by
      funext z
      rw [← integral_indicator measurableSet_Ioi]
      rfl
    rw [hEq]
    exact hF_meas.stronglyMeasurable.integral_prod_right'.measurable
  unfold subvectorRadialPDFReal
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-- For fixed `r > 0`, the pushforward of `betaMeasure a b` under `t ↦ r * √t` has an explicit
Lebesgue density on `(0, r)`. -/
public theorem map_mul_sqrt_betaMeasure (a b : ℝ) {r : ℝ} (hr : 0 < r) :
    (betaMeasure a b).map (fun t ↦ r * Real.sqrt t) =
      (volume.restrict (Ioo 0 r)).withDensity fun z ↦
        ENNReal.ofReal (2 * z ^ (2 * a - 1) *
          (Real.Gamma (a + b) / (Real.Gamma a * Real.Gamma b)) *
          (r ^ 2 - z ^ 2) ^ (b - 1) * r ^ (-2 * (a + b - 1))) := by
  let φ : ℝ → ℝ := fun z ↦ z ^ 2 / r ^ 2
  let φ' : ℝ → ℝ := fun z ↦ 2 * z / r ^ 2
  have hderiv : ∀ z ∈ Ioo (0 : ℝ) r, HasDerivWithinAt φ (φ' z) (Ioo 0 r) z := fun z _ ↦ by
    simpa [φ, φ', two_mul] using ((hasDerivAt_pow 2 z).div_const (r ^ 2)).hasDerivWithinAt
  have hinj : InjOn φ (Ioo (0 : ℝ) r) := by
    intro x hx y hy hxy
    have hsq : x ^ 2 = y ^ 2 := by
      have := congrArg (· * r ^ 2) hxy
      simpa [φ, div_mul_cancel₀ _ (sq_pos_of_pos hr).ne'] using this
    nlinarith [hx.1, hy.1]
  have himage : φ '' Ioo (0 : ℝ) r = Ioo (0 : ℝ) 1 := by
    ext t
    refine ⟨?_, ?_⟩
    · rintro ⟨z, ⟨hz0, hzr⟩, rfl⟩
      exact ⟨div_pos (sq_pos_of_pos hz0) (sq_pos_of_pos hr),
        (div_lt_one (sq_pos_of_pos hr)).2 (by nlinarith)⟩
    · rintro ⟨ht0, ht1⟩
      refine ⟨r * Real.sqrt t, ⟨mul_pos hr (Real.sqrt_pos.mpr ht0), ?_⟩, ?_⟩
      · calc
          r * Real.sqrt t < r * Real.sqrt 1 :=
            mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt ht0.le ht1) hr
          _ = r := by simp
      · dsimp only [φ]
        rw [mul_pow, Real.sq_sqrt ht0.le, mul_div_cancel_left₀ _ (sq_pos_of_pos hr).ne']
  have hcov := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul (f := betaPDF a b)
    measurableSet_Ioo hderiv hinj
  rw [himage, ← betaMeasure_eq_withDensity_restrict_Ioo a b] at hcov
  have hmap := congrArg (Measure.map fun t : ℝ ↦ r * Real.sqrt t) hcov.symm
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at hmap
  have hid : (volume.restrict (Ioo (0 : ℝ) r)).withDensity
        (fun z ↦ ENNReal.ofReal |φ' z| * betaPDF a b (φ z)) =
      ((volume.restrict (Ioo (0 : ℝ) r)).withDensity
        (fun z ↦ ENNReal.ofReal |φ' z| * betaPDF a b (φ z))).map
        ((fun t : ℝ ↦ r * Real.sqrt t) ∘ φ) := by
    symm
    calc
      _ = ((volume.restrict (Ioo (0 : ℝ) r)).withDensity
            (fun z ↦ ENNReal.ofReal |φ' z| * betaPDF a b (φ z))).map id := by
        refine Measure.map_congr ?_
        change ∀ᵐ z ∂(volume.restrict (Ioo (0 : ℝ) r)).withDensity
          (fun z ↦ ENNReal.ofReal |φ' z| * betaPDF a b (φ z)),
          ((fun t : ℝ ↦ r * Real.sqrt t) ∘ φ) z = id z
        have hw_meas : Measurable fun z : ℝ ↦ ENNReal.ofReal |φ' z| * betaPDF a b (φ z) :=
          ((continuous_abs.measurable.comp (by fun_prop : Measurable φ')).ennreal_ofReal).mul
            ((measurable_betaPDF a b).comp (by fun_prop))
        rw [ae_withDensity_iff hw_meas]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz _
        dsimp only [Function.comp_def, id, φ]
        rw [Real.sqrt_div (sq_nonneg z), Real.sqrt_sq hz.1.le, Real.sqrt_sq hr.le,
          mul_div_cancel₀ _ hr.ne']
      _ = _ := Measure.map_id
  rw [hmap, ← hid]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  have hz0 : 0 < z := hz.1
  have hzr : z < r := hz.2
  have hφ_mem : φ z ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sq_pos_of_pos hz0) (sq_pos_of_pos hr),
      (div_lt_one (sq_pos_of_pos hr)).2 (by nlinarith)⟩
  have hφ'_pos : 0 < φ' z := div_pos (mul_pos two_pos hz0) (sq_pos_of_pos hr)
  rw [abs_of_pos hφ'_pos, betaPDF_eq, ite_eq_left (Set.mem_Ioo.mp hφ_mem),
    ← ENNReal.ofReal_mul hφ'_pos.le]
  congr 1
  dsimp only [φ, φ']
  rw [ProbabilityTheory.beta, Real.div_rpow (sq_nonneg z) (sq_nonneg r),
    show 1 - z ^ 2 / r ^ 2 = (r ^ 2 - z ^ 2) / r ^ 2 by field_simp [hr.ne'],
    Real.div_rpow (by nlinarith) (sq_nonneg r)]
  have hz_pow : z * (z ^ 2) ^ (a - 1) = z ^ (2 * a - 1) := by
    rw [← Real.rpow_natCast z 2, ← Real.rpow_mul hz0.le, mul_comm,
      show 2 * a - 1 = (2 : ℕ) * (a - 1) + 1 by push_cast; ring, Real.rpow_add_one hz0.ne']
  have hr_pow : (r ^ 2)⁻¹ * ((r ^ 2) ^ (a - 1))⁻¹ * ((r ^ 2) ^ (b - 1))⁻¹ =
      r ^ (-2 * (a + b - 1)) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le,
      ← Real.rpow_neg hr.le, ← Real.rpow_neg hr.le, ← Real.rpow_neg hr.le,
      ← Real.rpow_add hr, ← Real.rpow_add hr]
    congr 1; push_cast; ring
  have hΓ_inv : (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b))⁻¹ =
      Real.Gamma (a + b) / (Real.Gamma a * Real.Gamma b) := inv_div _ _
  calc
    2 * z / r ^ 2 *
        (1 / (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) *
          ((z ^ 2) ^ (a - 1) / (r ^ 2) ^ (a - 1)) *
          ((r ^ 2 - z ^ 2) ^ (b - 1) / (r ^ 2) ^ (b - 1)))
        = 2 * (z * (z ^ 2) ^ (a - 1)) *
            (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b))⁻¹ *
            (r ^ 2 - z ^ 2) ^ (b - 1) *
            ((r ^ 2)⁻¹ * ((r ^ 2) ^ (a - 1))⁻¹ * ((r ^ 2) ^ (b - 1))⁻¹) := by
            rw [one_div, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
    _ = _ := by rw [hz_pow, hΓ_inv, hr_pow]

/-- **Exact radial density of a subvector.** For any probability measure `μR` supported on
`(0, ∞)` and `a, b > 0`, `subvectorRadialMeasure a b μR` has Lebesgue density
`subvectorRadialPDFReal (a + b) a μR`. -/
public theorem subvectorRadialMeasure_eq_withDensity {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (μR : Measure ℝ) [IsProbabilityMeasure μR] (hR : ∀ᵐ r ∂μR, 0 < r) :
    subvectorRadialMeasure a b μR =
      volume.withDensity fun z ↦ ENNReal.ofReal (subvectorRadialPDFReal (a + b) a μR z) := by
  have _ := isProbabilityMeasureBeta ha hb
  have _ := isProbabilityMeasure_subvectorRadialMeasure ha hb μR
  let c : ℝ → ℝ := fun z ↦
    2 * z ^ (2 * a - 1) * (Real.Gamma (a + b) / (Real.Gamma a * Real.Gamma b))
  let K : ℝ → ℝ → ℝ := fun z r ↦ (r ^ 2 - z ^ 2) ^ (b - 1) * r ^ (-2 * (a + b - 1))
  let F : ℝ → ℝ≥0∞ := fun z ↦
    if 0 < z then ENNReal.ofReal (c z) * ∫⁻ r in Ioi z, ENNReal.ofReal (K z r) ∂μR else 0
  have hK_meas : Measurable (fun p : ℝ × ℝ ↦
      if 0 < p.1 ∧ p.1 < p.2 then ENNReal.ofReal (c p.1 * K p.1 p.2) else 0) :=
    Measurable.ite
      ((measurableSet_Ioi.preimage measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_snd))
      (by fun_prop) measurable_const
  have hF_meas : Measurable F := by
    have hint_meas : Measurable (fun z : ℝ ↦ ∫⁻ r in Ioi z, ENNReal.ofReal (K z r) ∂μR) := by
      have hEq : (fun z : ℝ ↦ ∫⁻ r in Ioi z, ENNReal.ofReal (K z r) ∂μR) =
          fun z ↦ ∫⁻ r, (if z < r then ENNReal.ofReal (K z r) else 0) ∂μR := by
        funext z
        rw [← lintegral_indicator measurableSet_Ioi]
        rfl
      rw [hEq]
      have hG : Measurable (fun p : ℝ × ℝ ↦ if p.1 < p.2 then ENNReal.ofReal (K p.1 p.2) else 0) :=
        Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
          (by fun_prop) measurable_const
      exact hG.lintegral_prod_right'
    exact Measurable.ite measurableSet_Ioi
      ((by fun_prop : Measurable fun z : ℝ ↦ ENNReal.ofReal (c z)).mul hint_meas) measurable_const
  have hstep : subvectorRadialMeasure a b μR = volume.withDensity F := by
    ext s hs
    rw [subvectorRadialMeasure_def, Measure.map_apply (by fun_prop) hs,
      Measure.prod_apply ((by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 * Real.sqrt p.2) hs),
      withDensity_apply _ hs]
    have hinner : (fun r : ℝ ↦ betaMeasure a b (Prod.mk r ⁻¹'
          ((fun p : ℝ × ℝ ↦ p.1 * Real.sqrt p.2) ⁻¹' s))) =ᵐ[μR]
        fun r ↦ ∫⁻ z in s, (if 0 < z ∧ z < r then ENNReal.ofReal (c z * K z r) else 0) := by
      filter_upwards [hR] with r hr
      have hpre : Prod.mk r ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * Real.sqrt p.2) ⁻¹' s) =
          (fun t : ℝ ↦ r * Real.sqrt t) ⁻¹' s := rfl
      rw [hpre, ← Measure.map_apply (by fun_prop) hs, map_mul_sqrt_betaMeasure a b hr,
        withDensity_apply _ hs, Measure.restrict_restrict hs, Set.inter_comm,
        ← Measure.restrict_restrict measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      refine setLIntegral_congr_fun hs fun z _ ↦ ?_
      by_cases hz : 0 < z ∧ z < r
      · rw [Set.indicator_of_mem hz, ite_eq_left hz]
        dsimp only [c, K]
        congr 1; ring
      · rw [Set.indicator_of_notMem hz, ite_eq_right hz]
    have hswap_meas : AEMeasurable
        (Function.uncurry fun r z : ℝ ↦
          if 0 < z ∧ z < r then ENNReal.ofReal (c z * K z r) else 0)
        (μR.prod (volume.restrict s)) :=
      (hK_meas.comp measurable_swap).aemeasurable
    rw [lintegral_congr_ae hinner, lintegral_lintegral_swap hswap_meas]
    refine setLIntegral_congr_fun hs fun z _ ↦ ?_
    dsimp only [F]
    by_cases hz : 0 < z
    · rw [ite_eq_left hz]
      have hc_pos : 0 < c z := by
        dsimp only [c]
        have hΓ1 : 0 < Real.Gamma (a + b) := Real.Gamma_pos_of_pos (add_pos ha hb)
        have hΓ2 : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
        have hΓ3 : 0 < Real.Gamma b := Real.Gamma_pos_of_pos hb
        positivity
      rw [← lintegral_const_mul' (ENNReal.ofReal (c z)) _ ENNReal.ofReal_ne_top,
        ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun r ↦ ?_
      by_cases hzr : z < r
      · rw [ite_eq_left ⟨hz, hzr⟩, Set.indicator_of_mem hzr, ENNReal.ofReal_mul hc_pos.le]
      · rw [ite_eq_right (fun h ↦ hzr h.2), Set.indicator_of_notMem hzr]
    · rw [ite_eq_right hz]
      simp [hz]
  have hF_lt_top : ∀ᵐ z ∂volume, F z < ⊤ := by
    refine ae_lt_top hF_meas ?_
    have h1 := congrArg (fun m : Measure ℝ ↦ m Set.univ) hstep
    rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    rw [← h1]
    exact ENNReal.one_ne_top
  rw [hstep]
  refine withDensity_congr_ae ?_
  filter_upwards [hF_lt_top] with z hz_top
  by_cases hz : 0 < z
  · rw [subvectorRadialPDFReal_of_pos (a + b) a μR hz]
    have hdiff : a + b - a = b := by ring
    dsimp only [F] at hz_top ⊢
    rw [ite_eq_left hz] at hz_top ⊢
    have hc_pos : 0 < c z := by
      dsimp only [c]
      have hΓ1 : 0 < Real.Gamma (a + b) := Real.Gamma_pos_of_pos (add_pos ha hb)
      have hΓ2 : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
      have hΓ3 : 0 < Real.Gamma b := Real.Gamma_pos_of_pos hb
      positivity
    have hint_lt_top : ∫⁻ r in Ioi z, ENNReal.ofReal (K z r) ∂μR < ⊤ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne'] at hz_top
      exact lt_irrefl ⊤ hz_top
    have hK_nonneg : 0 ≤ᵐ[μR.restrict (Ioi z)] fun r ↦ K z r := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr_pos : 0 < r := lt_trans hz hr
      have hsq : 0 ≤ r ^ 2 - z ^ 2 := sub_nonneg.mpr (sq_le_sq' (by linarith) (le_of_lt hr))
      exact mul_nonneg (Real.rpow_nonneg hsq _) (Real.rpow_nonneg hr_pos.le _)
    have hK_int : IntegrableOn (fun r ↦ K z r) (Ioi z) μR :=
      ⟨(by fun_prop : Measurable fun r ↦ K z r).aestronglyMeasurable,
        by rw [hasFiniteIntegral_iff_ofReal hK_nonneg]; exact hint_lt_top⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hK_int hK_nonneg, ← ENNReal.ofReal_mul hc_pos.le]
    simp only [c, K, hdiff]
  · dsimp only [F]
    rw [ite_eq_right hz, subvectorRadialPDFReal_of_nonpos (a + b) a μR (not_lt.mp hz),
      ENNReal.ofReal_zero]

end SubvectorRadialDensity

/-! ### Linearly transformed subvector densities and specializations -/

section SubvectorLinearDensity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real-valued Lebesgue density of the linearly transformed proper nonempty subvector `Aᵀ *ᵥ X_I`
of `X ~ GSD(α, μR)`. -/
@[expose] public def subvectorLinearPDFReal (α : ι → ℝ) (I : Finset ι) (μR : Measure ℝ)
    (A : Matrix I I ℝ) (x : I → ℝ) : ℝ :=
  let αbar := ∑ i, α i
  let αIbar := ∑ i ∈ I, α i
  let q := x ⬝ᵥ ((Aᵀ * A)⁻¹ *ᵥ x)
  (Real.Gamma αbar / ((∏ i : I, Real.Gamma (α i.val)) * Real.Gamma (αbar - αIbar) *
      Real.sqrt (Aᵀ * A).det)) *
    (∏ i : I, |((Aᵀ)⁻¹ *ᵥ x) i| ^ (2 * α i.val - 1)) *
    ∫ r in Ioi (Real.sqrt q), (r ^ 2 - q) ^ (αbar - αIbar - 1) * r ^ (-2 * (αbar - 1)) ∂μR

/-- Unfolding identity for `subvectorLinearPDFReal`. -/
public theorem subvectorLinearPDFReal_def (α : ι → ℝ) (I : Finset ι) (μR : Measure ℝ)
    (A : Matrix I I ℝ) (x : I → ℝ) :
    subvectorLinearPDFReal α I μR A x =
      (Real.Gamma (∑ i, α i) / ((∏ i : I, Real.Gamma (α i.val)) *
        Real.Gamma ((∑ i, α i) - ∑ i ∈ I, α i) * Real.sqrt (Aᵀ * A).det)) *
        (∏ i : I, |((Aᵀ)⁻¹ *ᵥ x) i| ^ (2 * α i.val - 1)) *
        ∫ r in Ioi (Real.sqrt (x ⬝ᵥ ((Aᵀ * A)⁻¹ *ᵥ x))),
          (r ^ 2 - x ⬝ᵥ ((Aᵀ * A)⁻¹ *ᵥ x)) ^ ((∑ i, α i) - (∑ i ∈ I, α i) - 1) *
            r ^ (-2 * ((∑ i, α i) - 1)) ∂μR :=
  rfl

/-- **Exact density of a linearly transformed proper nonempty subvector of a `GSD` vector.** For
`X ~ GSD(α, μR)` with `μR` supported on `(0, ∞)` and an invertible square matrix
`A : Matrix I I ℝ`, the law of `Aᵀ *ᵥ X_I` has Lebesgue density
`subvectorLinearPDFReal α I μR A`. -/
public theorem map_mulVec_transpose_subvector_eq_withDensity {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    (μR : Measure ℝ) [IsProbabilityMeasure μR] (hR : ∀ᵐ r ∂μR, 0 < r)
    {I : Finset ι} (hI : I.Nonempty) (hIc : Iᶜ.Nonempty)
    {A : Matrix I I ℝ} (hA : IsUnit A.det) :
    ((genSymmDirichletMeasure α μR).map (fun x (i : I) ↦ x i.val)).map (fun y ↦ Aᵀ *ᵥ y) =
      volume.withDensity fun x ↦ ENNReal.ofReal (subvectorLinearPDFReal α I μR A x) := by
  have _ : Nonempty I := hI.to_subtype
  set αI : I → ℝ := fun i ↦ α i.val
  set αbar : ℝ := ∑ i, α i
  set αIbar : ℝ := ∑ i ∈ I, α i
  set αIcbar : ℝ := ∑ i ∈ Iᶜ, α i
  have hαI : ∀ i : I, 0 < αI i := fun i ↦ hα i.val
  have hαI_sum : ∑ i : I, αI i = αIbar := Finset.sum_coe_sort I α
  have hsum_split : αIbar + αIcbar = αbar := Finset.sum_add_sum_compl I α
  have hdiff : αbar - αIbar = αIcbar := by linarith
  have hsumI_pos : 0 < αIbar := Finset.sum_pos (fun i _ ↦ hα i) hI
  have hsumIc_pos : 0 < αIcbar := Finset.sum_pos (fun i _ ↦ hα i) hIc
  have hΓprod_pos : 0 < ∏ i : I, Real.Gamma (αI i) :=
    Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (hαI i)
  let gI : ℝ → ℝ := fun t ↦
    if 0 < t then
      (Real.Gamma αbar / ((∏ i : I, Real.Gamma (αI i)) * Real.Gamma αIcbar)) *
        ∫ r in Ioi (Real.sqrt t), (r ^ 2 - t) ^ (αIcbar - 1) * r ^ (-2 * (αbar - 1)) ∂μR
    else 0
  have hgI_meas : Measurable gI := by
    have hint_meas : Measurable (fun t : ℝ ↦
        ∫ r in Ioi (Real.sqrt t), (r ^ 2 - t) ^ (αIcbar - 1) * r ^ (-2 * (αbar - 1)) ∂μR) := by
      let F : ℝ × ℝ → ℝ := fun p ↦
        if Real.sqrt p.1 < p.2 then (p.2 ^ 2 - p.1) ^ (αIcbar - 1) * p.2 ^ (-2 * (αbar - 1)) else 0
      have hF_meas : Measurable F :=
        Measurable.ite (measurableSet_lt (Real.continuous_sqrt.measurable.comp measurable_fst)
          measurable_snd) (by fun_prop) measurable_const
      have hEq : (fun t : ℝ ↦ ∫ r in Ioi (Real.sqrt t),
          (r ^ 2 - t) ^ (αIcbar - 1) * r ^ (-2 * (αbar - 1)) ∂μR) =
          fun t ↦ ∫ r, F (t, r) ∂μR := by
        funext t
        rw [← integral_indicator measurableSet_Ioi]
        rfl
      rw [hEq]
      exact hF_meas.stronglyMeasurable.integral_prod_right'.measurable
    exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  have hrad_eq : ∀ z, subvectorRadialPDFReal (αIbar + αIcbar) αIbar μR z =
      radialDensityOfGenerator αI gI z := by
    intro z
    by_cases hz : 0 < z
    · rw [subvectorRadialPDFReal_of_pos _ _ μR hz, radialDensityOfGenerator_of_pos αI gI hz]
      dsimp only [gI]
      rw [ite_eq_left (sq_pos_of_pos hz), Real.sqrt_sq hz.le, hαI_sum, hsum_split, hdiff]
      field_simp [hΓprod_pos.ne']
    · rw [subvectorRadialPDFReal_of_nonpos _ _ μR (not_lt.mp hz),
        radialDensityOfGenerator_of_nonpos αI gI (not_lt.mp hz)]
  rw [map_restrict_genSymmDirichletMeasure hα μR hI hIc,
    subvectorRadialMeasure_eq_withDensity hsumI_pos hsumIc_pos μR hR]
  simp_rw [hrad_eq]
  rw [genSymmDirichletMeasure_withDensity_radialDensityOfGenerator hαI hgI_meas,
    map_mulVec_transpose_withDensity hA]
  refine withDensity_congr_ae ?_
  have hne0 : ∀ᵐ x : I → ℝ ∂volume, x ≠ 0 := by
    have h0 : (volume : Measure (I → ℝ)) ({0} : Set (I → ℝ)) = 0 := measure_singleton 0
    exact (ae_iff.mpr (by simp [h0]))
  filter_upwards [hne0] with x hx
  have hAt : IsUnit Aᵀ.det := by simpa [Matrix.det_transpose] using hA
  have hy_ne0 : (Aᵀ)⁻¹ *ᵥ x ≠ 0 := by
    intro h0
    have := congrArg (Aᵀ *ᵥ ·) h0
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAt, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
    exact hx this
  have hq_pos : 0 < x ⬝ᵥ ((Aᵀ * A)⁻¹ *ᵥ x) := by
    rw [← sum_sq_inv_transpose_mulVec]
    obtain ⟨i₀, hi₀⟩ : ∃ i : I, ((Aᵀ)⁻¹ *ᵥ x) i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hy_ne0 (funext hall)
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ _, sq_pos_of_ne_zero hi₀⟩
  have hsqrt_pos : 0 < Real.sqrt (Aᵀ * A).det := Real.sqrt_pos.mpr (det_transpose_mul_self_pos hA)
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hsqrt_pos.le)]
  congr 1
  rw [gsdDensityOfGenerator_def, sum_sq_inv_transpose_mulVec, subvectorLinearPDFReal_def]
  dsimp only [gI]
  rw [ite_eq_left hq_pos, hdiff]
  simp only [αI, αbar, αIcbar]
  ring

/-- **Simplified subvector density when the dropped coordinate has shape `1`.** For
`X ~ GSD(Fin.snoc α 1, μG)` on `Fin (k + 1) → ℝ` with `k ≥ 1`, positive `α`, `μG` supported on
`(0, ∞)`, and invertible `A : Matrix (Fin k) (Fin k) ℝ`, the linearly transformed `k`-dimensional
subvector `Aᵀ *ᵥ (fun i : Fin k ↦ X i.castSucc)` has density
`(Γ(ᾱ + 1) / ((∏ i, Γ(α i)) * √(det (Aᵀ * A)))) * (∏ i, |((Aᵀ)⁻¹ *ᵥ x) i| ^ (2 * α i - 1)) *
∫ r in Ioi (√(x ⬝ᵥ ((Aᵀ * A)⁻¹ *ᵥ x))), r ^ (-2 * ᾱ) ∂μG`. -/
public theorem map_mulVec_transpose_castSucc_genSymmDirichletMeasure_one {k : ℕ} [NeZero k]
    {α : Fin k → ℝ} (hα : ∀ i, 0 < α i) (μG : Measure ℝ) [IsProbabilityMeasure μG]
    (hG : ∀ᵐ r ∂μG, 0 < r) {A : Matrix (Fin k) (Fin k) ℝ} (hA : IsUnit A.det) :
    (genSymmDirichletMeasure (Fin.snoc (α := fun _ ↦ ℝ) α (1 : ℝ)) μG).map
        (fun x ↦ Aᵀ *ᵥ (fun i : Fin k ↦ x i.castSucc)) =
      volume.withDensity fun x : Fin k → ℝ ↦ ENNReal.ofReal
        ((Real.Gamma ((∑ i, α i) + 1) / ((∏ i, Real.Gamma (α i)) * Real.sqrt (Aᵀ * A).det)) *
          (∏ i, |((Aᵀ)⁻¹ *ᵥ x) i| ^ (2 * α i - 1)) *
          ∫ r in Ioi (Real.sqrt (x ⬝ᵥ ((Aᵀ * A)⁻¹ *ᵥ x))), r ^ (-2 * ∑ i, α i) ∂μG) := by
  let I : Finset (Fin (k + 1)) := Finset.univ.image Fin.castSucc
  have hI : I.Nonempty := ⟨(0 : Fin k).castSucc, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hlast_notMem : Fin.last k ∉ I := by
    simp only [I, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun i ↦ Fin.castSucc_ne_last i
  have hIc : Iᶜ.Nonempty := ⟨Fin.last k, Finset.mem_compl.mpr hlast_notMem⟩
  have hα' : ∀ j : Fin (k + 1), 0 < Fin.snoc (α := fun _ ↦ ℝ) α (1 : ℝ) j := fun j ↦ by
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp
    · simpa using hα i
  let e : Fin k ≃ I :=
    { toFun := fun i ↦ ⟨i.castSucc, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      invFun := fun j ↦
        (Finset.mem_image.mp j.property).choose
      left_inv := fun i ↦ by
        have h := (Finset.mem_image.mp (Finset.mem_image_of_mem Fin.castSucc
          (Finset.mem_univ i))).choose_spec.2
        exact Fin.castSucc_injective k h
      right_inv := fun j ↦ Subtype.ext (Finset.mem_image.mp j.property).choose_spec.2 }
  have he_val : ∀ i : Fin k, (e i).val = i.castSucc := fun _ ↦ rfl
  have hreindex_inv : ∀ (M : Matrix (Fin k) (Fin k) ℝ), IsUnit M.det →
      (M.reindex e e)⁻¹ = M⁻¹.reindex e e := fun M hM ↦ by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      Matrix.mul_nonsing_inv M hM]
    ext i j
    simp [Matrix.one_apply]
  let AI : Matrix I I ℝ := A.reindex e e
  have hAI_det : AI.det = A.det := Matrix.det_reindex_self e A
  have hAI : IsUnit AI.det := hAI_det ▸ hA
  have hAt : IsUnit Aᵀ.det := by simpa [Matrix.det_transpose] using hA
  have hGram : IsUnit (Aᵀ * A).det := by rw [Matrix.det_mul]; exact hAt.mul hA
  have hAI_trans : AIᵀ = Aᵀ.reindex e e := by ext i j; rfl
  have hAI_inv : (AIᵀ)⁻¹ = (Aᵀ)⁻¹.reindex e e := by
    rw [hAI_trans, hreindex_inv Aᵀ hAt]
  have hAI_gram : AIᵀ * AI = (Aᵀ * A).reindex e e := by
    rw [hAI_trans]
    simp only [AI, Matrix.reindex_apply]
    rw [Matrix.submatrix_mul_equiv]
  have hAI_gram_inv : (AIᵀ * AI)⁻¹ = (Aᵀ * A)⁻¹.reindex e e := by
    rw [hAI_gram, hreindex_inv (Aᵀ * A) hGram]
  have hAI_gram_det : (AIᵀ * AI).det = (Aᵀ * A).det := by
    rw [hAI_gram, Matrix.det_reindex_self]
  let reidx : (I → ℝ) ≃ᵐ (Fin k → ℝ) := MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e.symm
  have hreidx_apply : ∀ y : I → ℝ, ∀ i : Fin k, reidx y i = y (e i) := fun y i ↦ by
    simp [reidx, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hreidx_symm : ∀ x : Fin k → ℝ, ∀ j : I, reidx.symm x j = x (e.symm j) := fun x j ↦ by
    simp [reidx, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hcomm : (fun x : Fin (k + 1) → ℝ ↦ Aᵀ *ᵥ (fun i : Fin k ↦ x i.castSucc)) =
      reidx ∘ (fun y : I → ℝ ↦ AIᵀ *ᵥ y) ∘ (fun x (j : I) ↦ x j.val) := by
    funext x; ext i
    simp only [Function.comp_def, hreidx_apply, Matrix.mulVec, dotProduct, hAI_trans,
      Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← Equiv.sum_comp e]
    simp [he_val]
  rw [hcomm, ← Measure.map_map reidx.measurable (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop),
    map_mulVec_transpose_subvector_eq_withDensity hα' μG hG hI hIc hAI]
  have hmp : MeasurePreserving reidx (volume : Measure (I → ℝ)) (volume : Measure (Fin k → ℝ)) :=
    measurePreserving_piCongrLeft (fun _ ↦ (volume : Measure ℝ)) e.symm
  ext s hs
  rw [Measure.map_apply reidx.measurable hs, withDensity_apply _ (reidx.measurable hs),
    withDensity_apply _ hs, ← hmp.setLIntegral_comp_preimage_emb reidx.measurableEmbedding _ s]
  refine setLIntegral_congr_fun (reidx.measurable hs) fun y _ ↦ ?_
  set x : Fin k → ℝ := reidx y
  have hy_eq : y = reidx.symm x := (reidx.symm_apply_apply y).symm
  have hsum_all : ∑ j : Fin (k + 1), Fin.snoc (α := fun _ ↦ ℝ) α (1 : ℝ) j = (∑ i, α i) + 1 := by
    rw [Fin.sum_univ_castSucc]; simp
  have hsum_I : ∑ j ∈ I, Fin.snoc (α := fun _ ↦ ℝ) α (1 : ℝ) j = ∑ i, α i := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.castSucc_injective k hab)]
    simp
  have hprod_I :
      ∏ j : I, Real.Gamma (Fin.snoc (α := fun _ ↦ ℝ) α (1 : ℝ) j.val) =
        ∏ i : Fin k, Real.Gamma (α i) := by
    rw [← Equiv.prod_comp e]
    simp [he_val]
  have hmulVec_inv : ∀ j : I, ((AIᵀ)⁻¹ *ᵥ y) j = ((Aᵀ)⁻¹ *ᵥ x) (e.symm j) := fun j ↦ by
    rw [hy_eq]
    simp only [Matrix.mulVec, dotProduct, hAI_inv, Matrix.reindex_apply, Matrix.submatrix_apply,
      hreidx_symm]
    rw [← Equiv.sum_comp e]
    simp
  have hprod_abs :
      ∏ j : I, |((AIᵀ)⁻¹ *ᵥ y) j| ^
          (2 * Fin.snoc (α := fun _ ↦ ℝ) α (1 : ℝ) j.val - 1) =
        ∏ i : Fin k, |((Aᵀ)⁻¹ *ᵥ x) i| ^ (2 * α i - 1) := by
    rw [← Equiv.prod_comp e]
    simp [hmulVec_inv, he_val]
  have hq : y ⬝ᵥ ((AIᵀ * AI)⁻¹ *ᵥ y) = x ⬝ᵥ ((Aᵀ * A)⁻¹ *ᵥ x) := by
    rw [hy_eq]
    simp only [dotProduct, Matrix.mulVec, hAI_gram_inv, Matrix.reindex_apply,
      Matrix.submatrix_apply, hreidx_symm]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    · simp
    · rw [← Equiv.sum_comp e]
      simp
  rw [subvectorLinearPDFReal_def, hsum_all, hsum_I, hprod_I, hAI_gram_det, hprod_abs, hq]
  have hdiff1 : (∑ i, α i) + 1 - ∑ i, α i = 1 := by ring
  have hexp2 : -2 * ((∑ i, α i) + 1 - 1) = -2 * ∑ i, α i := by ring
  rw [hdiff1, sub_self, hexp2, Real.Gamma_one, mul_one]
  simp only [Real.rpow_zero, one_mul]

/-- **Univariate squared coordinate marginal of $\mathcal{GSD}(\alpha, \mu_R)$.** For `Nontrivial ι`
and positive `α`, the squared `i₀`-th coordinate of `X ~ GSD(α, μR)` has the law of `R ^ 2 * B`,
where `R ~ μR` is independent of `B ~ Beta(α i₀, ∑_{j ≠ i₀} α j)`. -/
public theorem map_eval_sq_genSymmDirichletMeasure [Nontrivial ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    (μR : Measure ℝ) (i₀ : ι) :
    (genSymmDirichletMeasure α μR).map (fun x ↦ (x i₀) ^ 2) =
      (μR.prod (betaMeasure (α i₀) (∑ j with j ≠ i₀, α j))).map fun p ↦ p.1 ^ 2 * p.2 := by
  have _ := isProbabilityMeasure_symmDirichletMeasure hα
  have _ := isProbabilityMeasure_dirichletMeasure hα
  have hsq_coord : (symmDirichletMeasure α).map (fun u ↦ (u i₀) ^ 2) =
      betaMeasure (α i₀) (∑ j with j ≠ i₀, α j) := by
    calc
      (symmDirichletMeasure α).map (fun u ↦ (u i₀) ^ 2)
          = (symmDirichletMeasure α).map
              ((fun d : EuclideanSpace ℝ ι ↦ d i₀) ∘
                (fun u ↦ WithLp.toLp 2 fun i ↦ (u i) ^ 2)) := rfl
      _ = (dirichletMeasure α).map (fun d ↦ d i₀) := by
            rw [← Measure.map_map (by fun_prop) (by fun_prop), map_sq_symmDirichletMeasure α]
      _ = betaMeasure (α i₀) (∑ j with j ≠ i₀, α j) := map_eval_dirichletMeasure hα i₀
  rw [genSymmDirichletMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
  have hfun : ((fun x : ι → ℝ ↦ (x i₀) ^ 2) ∘ fun p : ℝ × (ι → ℝ) ↦ p.1 • p.2) =
      (fun p : ℝ × ℝ ↦ p.1 ^ 2 * p.2) ∘ Prod.map id (fun u ↦ (u i₀) ^ 2) := by
    funext p
    simp [mul_pow]
  rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id, hsq_coord]

/-- **Univariate squared coordinate marginal under a linear transformation fixing coordinate
`i₀`.** If `Aᵀ *ᵥ x` leaves the `i₀`-th coordinate unchanged (i.e., `∀ j, A j i₀ = if j = i₀ then
1 else 0`), then `(Aᵀ *ᵥ X) i₀ ^ 2` has the same `R ^ 2 * Beta(α i₀, ∑_{j ≠ i₀} α j)` law. -/
public theorem map_eval_mulVec_transpose_sq_genSymmDirichletMeasure [Nontrivial ι]
    {α : ι → ℝ} (hα : ∀ i, 0 < α i) (μR : Measure ℝ)
    (A : Matrix ι ι ℝ) (i₀ : ι) (hcol : ∀ j, A j i₀ = if j = i₀ then 1 else 0) :
    ((genSymmDirichletMeasure α μR).map (fun x ↦ Aᵀ *ᵥ x)).map (fun y ↦ (y i₀) ^ 2) =
      (μR.prod (betaMeasure (α i₀) (∑ j with j ≠ i₀, α j))).map fun p ↦ p.1 ^ 2 * p.2 := by
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  have heval : (fun y : ι → ℝ ↦ (y i₀) ^ 2) ∘ (fun x ↦ Aᵀ *ᵥ x) = fun x ↦ (x i₀) ^ 2 := by
    funext x
    simp [Matrix.mulVec, dotProduct, hcol]
  rw [heval, map_eval_sq_genSymmDirichletMeasure hα μR i₀]

end SubvectorLinearDensity

end ProbabilityTheory
