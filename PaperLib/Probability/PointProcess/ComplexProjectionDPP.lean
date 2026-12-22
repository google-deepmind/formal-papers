module

public import PaperLib.Probability.PointProcess.PointConfiguration.MeasureBridge
public import PaperLib.Probability.RandomMatrixUniversality.FredholmDet
public import PaperLib.Probability.RandomMeasure.VagueConvergence
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Complex Projection Determinantal Point Processes and Finite-Rank Fredholm Identities

This module develops the finite-rank determinantal toolkit over `ℂ` on general `SigmaFinite`
and proper metric Borel spaces:

1. The **complex Andréief integral identity**
   (`PaperLib.ProbabilityTheory.andreief_integral_complex` and
   `PaperLib.ProbabilityTheory.integrable_det_mul_det_complex`) on arbitrary `SigmaFinite` measure
   spaces.
2. The **principal-minor expansion** of `det (1 - M)`
   (`PaperLib.ProbabilityTheory.det_one_sub_eq_sum_minors`) and the **finite-rank complex Fredholm
   determinant identity** (`PaperLib.ProbabilityTheory.measureFredholmDetC_finset_sum_rankOne`),
   identifying the Fredholm series `measureFredholmDetC μ (∑ i ∈ F, a_i ⊗ b_i)` with `det (1 - G)`.
3. The **finite Bernoulli mixture multilinearity identity**
   (`PaperLib.ProbabilityTheory.sum_bernoulli_det_one_sub_submatrix`), expressing the Bernoulli
   mixture of principal minors `det (1 - G_{S, S})` as `det (1 - diag(λ) G)`.
4. **Measurability of the probability generating functional (PGF)** on both `PointConfig X`
   (`PaperLib.ProbabilityTheory.measurable_pgf_pointConfig`) and `LocallyFiniteMeasure X`
   (`PaperLib.ProbabilityTheory.measurable_pgf_locallyFiniteMeasure`) for bounded measurable test
   functions with bounded support.
5. **Complex projection determinantal point process laws**
   (`PaperLib.ProbabilityTheory.complexProjDppDensity`,
   `PaperLib.ProbabilityTheory.complexProjDppLaw`, and the `Finset`-indexed wrapper
   `PaperLib.ProbabilityTheory.complexProjDppLawFinset`), together with normalization
   (`PaperLib.ProbabilityTheory.isProbabilityMeasure_complexProjDppLaw`), simplicity and support
   localization (`PaperLib.ProbabilityTheory.complexProjDppLaw_simple_and_supported`), a.e. PGF
   bounds and integrability (`PaperLib.ProbabilityTheory.ae_abs_pgf_le_complexProjDppLaw`,
   `PaperLib.ProbabilityTheory.integrable_pgf_complexProjDppLaw`), and the exact determinantal PGF
   formula (`PaperLib.ProbabilityTheory.integral_pgf_complexProjDppLaw`,
   `PaperLib.ProbabilityTheory.integral_pgf_complexProjDppLawFinset`).

All theorems in this file are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators Bornology CompactlySupported ENNReal Matrix

namespace PaperLib.ProbabilityTheory

universe u

/-! ### Part 1: Complex Andréief integral identity -/

private lemma det_mul_det_eq_perm_sum_cproj {X : Type u} {k : ℕ} (f g : Fin k → X → ℂ)
    (x : Fin k → X) :
    (Matrix.of fun a b : Fin k ↦ f b (x a)).det *
        (Matrix.of fun a b : Fin k ↦ g b (x a)).det =
      ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
          ∏ a : Fin k, (f (σ a) (x a) * g (τ a) (x a)) := by
  rw [← Matrix.det_transpose (Matrix.of fun a b : Fin k ↦ f b (x a)),
    ← Matrix.det_transpose (Matrix.of fun a b : Fin k ↦ g b (x a)),
    Matrix.det_apply, Matrix.det_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [Matrix.transpose_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul,
        Finset.prod_mul_distrib]
      ring

private lemma sign_mul_eq_sign_mul_inv_cproj {k : ℕ} (σ τ : Equiv.Perm (Fin k)) :
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) =
      ((Equiv.Perm.sign (τ * σ⁻¹) : ℤ) : ℂ) := by
  rw [map_mul, map_inv, Units.val_mul, Int.cast_mul, mul_comm,
    show (((Equiv.Perm.sign σ)⁻¹ : ℤˣ) : ℤ) = (Equiv.Perm.sign σ : ℤ) by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]]

/-- Integrability of the product of two complex Slater determinants under the `k`-fold product
measure `Measure.pi (fun _ ↦ μ)`. -/
theorem integrable_det_mul_det_complex {X : Type u} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {k : ℕ} {f g : Fin k → X → ℂ}
    (hfg : ∀ i j, Integrable (fun u ↦ f i u * g j u) μ) :
    Integrable (fun x : Fin k → X ↦
      (Matrix.of fun a b : Fin k ↦ f b (x a)).det *
        (Matrix.of fun a b : Fin k ↦ g b (x a)).det) (Measure.pi fun _ : Fin k ↦ μ) := by
  rw [show (fun x : Fin k → X ↦ (Matrix.of fun a b : Fin k ↦ f b (x a)).det *
      (Matrix.of fun a b : Fin k ↦ g b (x a)).det) = _ from
      funext (det_mul_det_eq_perm_sum_cproj f g)]
  exact integrable_finsetSum Finset.univ fun σ _ ↦ integrable_finsetSum Finset.univ fun τ _ ↦
    (Integrable.fintype_prod fun a ↦ hfg (σ a) (τ a)).const_mul _

/-- The **complex Andréief integral identity** on any `SigmaFinite` measure space `(X, μ)`:
`∫ det[f_b(x_a)] det[g_b(x_a)] dμ^{⊗ k} = k! · det[∫ f_i(u) g_j(u) dμ(u)]`. -/
theorem andreief_integral_complex {X : Type u} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {k : ℕ} {f g : Fin k → X → ℂ}
    (hfg : ∀ i j, Integrable (fun u ↦ f i u * g j u) μ) :
    ∫ x : Fin k → X,
      (Matrix.of fun a b : Fin k ↦ f b (x a)).det *
        (Matrix.of fun a b : Fin k ↦ g b (x a)).det ∂(Measure.pi fun _ : Fin k ↦ μ) =
      (k.factorial : ℂ) * (Matrix.of fun i j : Fin k ↦ ∫ u, f i u * g j u ∂μ).det := by
  have hint (σ τ : Equiv.Perm (Fin k)) := (Integrable.fintype_prod (μ := fun _ : Fin k ↦ μ)
    fun a ↦ hfg (σ a) (τ a)).const_mul
    (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ))
  rw [show (fun x : Fin k → X ↦ (Matrix.of fun a b : Fin k ↦ f b (x a)).det *
      (Matrix.of fun a b : Fin k ↦ g b (x a)).det) = _ from
      funext (det_mul_det_eq_perm_sum_cproj f g),
    integral_finsetSum Finset.univ fun σ _ ↦ integrable_finsetSum Finset.univ fun τ _ ↦ hint σ τ]
  have hterm (σ : Equiv.Perm (Fin k)) :
      ∫ x : Fin k → X, (∑ τ : Equiv.Perm (Fin k),
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
          ∏ a : Fin k, (f (σ a) (x a) * g (τ a) (x a))) ∂(Measure.pi fun _ : Fin k ↦ μ) =
      (Matrix.of fun i j : Fin k ↦ ∫ u, f i u * g j u ∂μ).det := by
    rw [integral_finsetSum Finset.univ fun τ _ ↦ hint σ τ,
      Finset.sum_congr rfl fun τ _ ↦ by
        rw [integral_const_mul, MeasureTheory.integral_fintype_prod_eq_prod
          (μ := fun _ : Fin k ↦ μ) (f := fun a u ↦ f (σ a) u * g (τ a) u)],
      ← Matrix.det_transpose, Matrix.det_apply]
    refine Fintype.sum_equiv (Equiv.mulRight σ).symm _ _ fun τ ↦ ?_
    simp only [Equiv.mulRight_symm_apply, Matrix.transpose_apply, Matrix.of_apply,
      Units.smul_def, zsmul_eq_mul]
    rw [sign_mul_eq_sign_mul_inv_cproj σ τ]
    congr 1
    exact Fintype.prod_equiv σ _ _ fun _ ↦ by simp
  simp [hterm, Fintype.card_perm, Fintype.card_fin]

/-! ### Part 2: Principal-minor expansion and complex finite-rank Fredholm determinant -/

/-- Principal-minor expansion of `det (1 - M)` over any commutative ring `R`:
`det (1 - M) = ∑_{S ⊆ α} (-1)^|S| det(M_{S, S})`. -/
theorem det_one_sub_eq_sum_minors {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (M : Matrix α α R) :
    (1 - M).det =
      ∑ S : Finset α, (-1 : R) ^ S.card *
        (M.submatrix (Subtype.val : S → α) (Subtype.val : S → α)).det := by
  rw [Matrix.det_apply]
  have hterm (σ : Equiv.Perm α) :
      ∏ i : α, (1 - M) (σ i) i =
        ∑ S : Finset α,
          (∏ i ∈ S, (-M (σ i) i)) * (∏ i ∈ Sᶜ, (1 : Matrix α α R) (σ i) i) := by
    have h1 : (fun i : α ↦ (1 - M) (σ i) i) =
        fun i : α ↦ (-M (σ i) i) + (1 : Matrix α α R) (σ i) i := by
      ext i; simp [sub_eq_add_neg, add_comm]
    rw [h1, Fintype.prod_add]
  simp_rw [hterm, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hprod_compl (σ : Equiv.Perm α) :
      (∏ i ∈ Sᶜ, (1 : Matrix α α R) (σ i) i) =
        if ∀ i : α, i ∉ S → σ i = i then 1 else 0 := by
    split_ifs with hfix
    · refine Finset.prod_eq_one fun i hi ↦ ?_
      have hi' : i ∉ S := by simpa using hi
      simp [Matrix.one_apply, hfix i hi']
    · push Not at hfix
      obtain ⟨i, hiS, hne⟩ := hfix
      refine Finset.prod_eq_zero (i := i) (by simpa using hiS) ?_
      simp [hne]
  simp_rw [hprod_compl, mul_ite, mul_one, mul_zero, smul_ite, smul_zero]
  rw [← Finset.sum_filter, Matrix.det_apply, Finset.mul_sum]
  have hmem_of_fix {σ : Equiv.Perm α} (hfix : ∀ i : α, i ∉ S → σ i = i) :
      ∀ a : α, σ a ∈ S ↔ a ∈ S := fun a ↦
    ⟨fun hσa ↦ by
      by_contra hna
      exact hna (by simpa [hfix a hna] using hσa),
     fun ha ↦ by
      by_contra hna
      have h1 : σ (σ a) = σ a := hfix (σ a) hna
      exact hna (by simpa [σ.injective h1] using ha)⟩
  refine Finset.sum_bij'
    (fun (σ : Equiv.Perm α) (hσ : σ ∈ Finset.univ.filter fun σ : Equiv.Perm α ↦
        ∀ i : α, i ∉ S → σ i = i) ↦
      Equiv.Perm.subtypePerm σ (hmem_of_fix (Finset.mem_filter.mp hσ).2))
    (fun τ _ ↦ Equiv.Perm.ofSubtype τ)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun τ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦
      Equiv.Perm.ofSubtype_apply_of_not_mem τ hi⟩)
    (fun σ hσ ↦ by
      have hfix : ∀ i : α, i ∉ S → σ i = i := (Finset.mem_filter.mp hσ).2
      ext a
      by_cases ha : a ∈ S
      · simp [Equiv.Perm.ofSubtype_apply_of_mem _ ha]
      · simp [Equiv.Perm.ofSubtype_apply_of_not_mem _ ha, hfix a ha])
    (fun τ _ ↦ by
      ext ⟨a, ha⟩
      simp)
    (fun σ hσ ↦ by
      have hfix : ∀ i : α, i ∉ S → σ i = i := (Finset.mem_filter.mp hσ).2
      set τ : Equiv.Perm {x // x ∈ S} := Equiv.Perm.subtypePerm σ (hmem_of_fix hfix)
      have hof : Equiv.Perm.ofSubtype τ = σ := by
        ext a
        by_cases ha : a ∈ S
        · simp [τ, Equiv.Perm.ofSubtype_apply_of_mem _ ha]
        · simp [τ, Equiv.Perm.ofSubtype_apply_of_not_mem _ ha, hfix a ha]
      have hsign : Equiv.Perm.sign σ = Equiv.Perm.sign τ := by
        rw [← hof, Equiv.Perm.sign_ofSubtype]
      rw [hsign, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
      have hprod : ∏ i ∈ S, (-M (σ i) i) =
          (-1 : R) ^ S.card * ∏ i : {x // x ∈ S}, M (τ i).val i.val := by
        rw [Finset.prod_neg, ← Finset.prod_coe_sort S (fun i ↦ M (σ i) i)]
        rfl
      rw [hprod]
      simp only [Matrix.submatrix_apply]
      ring)

private lemma det_one_sub_finset {ι R : Type*} [DecidableEq ι] [CommRing R]
    (S : Finset ι) (G : ι → ι → R) :
    (1 - Matrix.of fun i j : S ↦ G i.val j.val).det =
      ∑ U ∈ S.powerset, (-1 : R) ^ U.card * (Matrix.of fun i j : U ↦ G i.val j.val).det := by
  rw [det_one_sub_eq_sum_minors]
  refine Finset.sum_bij'
    (fun (T : Finset S) _ ↦ T.map ⟨Subtype.val, Subtype.val_injective⟩)
    (fun (U : Finset ι) (hU : U ∈ S.powerset) ↦
      U.attach.map ⟨fun u : U ↦ (⟨u.val, Finset.mem_powerset.mp hU u.property⟩ : S),
        fun a b h ↦ Subtype.ext (congrArg (Subtype.val : S → ι) h)⟩)
    (fun T _ ↦ Finset.mem_powerset.mpr fun x hx ↦ by
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx; exact y.property)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun T _ ↦ by
      ext ⟨x, hx⟩
      simp only [Finset.mem_map, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨⟨y, hy⟩, hxy⟩
        obtain ⟨⟨z, hzS⟩, hzT, hzy⟩ := Finset.mem_map.mp hy
        have hxz : (⟨z, hzS⟩ : S) = ⟨x, hx⟩ := by
          apply Subtype.ext
          exact hzy.trans (congrArg Subtype.val hxy)
        exact hxz ▸ hzT
      · intro hT
        exact ⟨⟨x, Finset.mem_map.mpr ⟨⟨x, hx⟩, hT, rfl⟩⟩, rfl⟩)
    (fun U hU ↦ by
      ext x
      simp only [Finset.mem_map, Finset.mem_attach, Function.Embedding.coeFn_mk, true_and]
      constructor
      · rintro ⟨_, ⟨y, rfl⟩, rfl⟩; exact y.property
      · intro hx; exact ⟨⟨x, Finset.mem_powerset.mp hU hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩)
    (fun T _ ↦ by
      rw [Finset.card_map]
      congr 1
      let e : {x // x ∈ T} ≃ {x // x ∈ T.map ⟨Subtype.val, Subtype.val_injective⟩} :=
        { toFun := fun x ↦ ⟨x.val.val, Finset.mem_map.mpr ⟨x.val, x.property, rfl⟩⟩
          invFun := fun y ↦
            have hyS : y.val ∈ S := by
              obtain ⟨z, _, hz⟩ := Finset.mem_map.mp y.property; exact hz ▸ z.property
            have hyT : (⟨y.val, hyS⟩ : S) ∈ T := by
              obtain ⟨z, hzT, hz⟩ := Finset.mem_map.mp y.property
              exact (Subtype.ext hz : z = ⟨y.val, hyS⟩) ▸ hzT
            ⟨⟨y.val, hyS⟩, hyT⟩
          left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ ↦ Subtype.ext rfl }
      rw [← Matrix.det_reindex_self e]
      rfl)

private lemma measureFredholmTermC_finset_sum_rankOne {X : Type u} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {ι : Type*} [DecidableEq ι] (F : Finset ι)
    {a b : ι → X → ℂ} (hab : ∀ i ∈ F, ∀ j ∈ F, Integrable (fun u ↦ a i u * b j u) μ) (k : ℕ) :
    measureFredholmTermC μ (fun u v ↦ ∑ i ∈ F, a i u * b i v) k =
      (k.factorial : ℂ) *
        ∑ S ∈ F.powersetCard k,
          (Matrix.of fun i j : S ↦ ∫ u, a i.val u * b j.val u ∂μ).det := by
  rw [measureFredholmTermC_def]
  have hdet_eq (x : Fin k → X) :
      (Matrix.of fun r s : Fin k ↦ ∑ i ∈ F, a i (x r) * b i (x s)).det =
        ∑ f : Fin k → F, ∑ σ : Equiv.Perm (Fin k),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ r : Fin k, (a (f (σ r)).val (x r) * b (f r).val (x r)) := by
    rw [Matrix.det_apply]
    have hexp (σ : Equiv.Perm (Fin k)) :
        ∏ r : Fin k, (Matrix.of fun r s : Fin k ↦ ∑ i ∈ F, a i (x r) * b i (x s)) (σ r) r =
          ∑ f : Fin k → F,
            ∏ r : Fin k, (a (f (σ⁻¹ r)).val (x r) * b (f r).val (x r)) := by
      simp only [Matrix.of_apply]
      have hsum (r : Fin k) : ∑ i ∈ F, a i (x (σ r)) * b i (x r) =
          ∑ i : F, a i.val (x (σ r)) * b i.val (x r) := (Finset.sum_coe_sort F _).symm
      simp_rw [hsum, Fintype.prod_sum, Finset.prod_mul_distrib]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      congr 1
      exact Fintype.prod_equiv σ _ _ fun r ↦ by simp
    simp_rw [hexp, Units.smul_def, zsmul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin k))) _ _ fun σ ↦ ?_
    have hsign : ((Equiv.Perm.sign σ : ℤ) : ℂ) = ((Equiv.Perm.sign σ⁻¹ : ℤ) : ℂ) := by
      rw [map_inv]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    simp [hsign]
  simp_rw [hdet_eq]
  have hint (f : Fin k → F) (σ : Equiv.Perm (Fin k)) :
      Integrable (fun x : Fin k → X ↦
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ r : Fin k, (a (f (σ r)).val (x r) * b (f r).val (x r)))
        (Measure.pi fun _ : Fin k ↦ μ) :=
    (Integrable.fintype_prod fun r ↦ hab _ (f (σ r)).property _ (f r).property).const_mul _
  rw [integral_finsetSum _ fun f _ ↦ integrable_finsetSum _ fun σ _ ↦ hint f σ]
  have hf_int (f : Fin k → F) :
      ∫ x : Fin k → X, (∑ σ : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ r : Fin k, (a (f (σ r)).val (x r) * b (f r).val (x r)))
        ∂(Measure.pi fun _ : Fin k ↦ μ) =
      (Matrix.of fun r s : Fin k ↦ ∫ u, a (f r).val u * b (f s).val u ∂μ).det := by
    rw [integral_finsetSum _ fun σ _ ↦ hint f σ, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [integral_const_mul, MeasureTheory.integral_fintype_prod_eq_prod
      (μ := fun _ : Fin k ↦ μ) (f := fun r u ↦ a (f (σ r)).val u * b (f r).val u)]
    simp [Units.smul_def, zsmul_eq_mul]
  simp_rw [hf_int]
  rw [← Finset.sum_filter_of_ne (p := fun f : Fin k → F ↦ Function.Injective f) (by
    intro f _ hne
    by_contra hnot
    rw [Function.Injective] at hnot
    push Not at hnot
    obtain ⟨r₁, r₂, heq, hne_r⟩ := hnot
    exact hne (Matrix.det_zero_of_row_eq hne_r (funext fun s ↦ by simp [heq])))]
  let img (f : Fin k → F) : Finset ι := Finset.univ.image fun r ↦ (f r).val
  have hmaps : ∀ f ∈ Finset.univ.filter (fun f : Fin k → F ↦ Function.Injective f),
      img f ∈ F.powersetCard k := fun f hf ↦ by
    have hinj : Function.Injective f := (Finset.mem_filter.mp hf).2
    refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx; exact (f r).property
    · rw [Finset.card_image_of_injective _ (fun r₁ r₂ h ↦ hinj (Subtype.ext h)), Finset.card_fin]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hSF : S ⊆ F := (Finset.mem_powersetCard.mp hS).1
  have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
  have hconst : ∀ f ∈ (Finset.univ.filter fun f : Fin k → F ↦ Function.Injective f).filter
      (fun f ↦ img f = S),
      (Matrix.of fun r s : Fin k ↦ ∫ u, a (f r).val u * b (f s).val u ∂μ).det =
        (Matrix.of fun i j : S ↦ ∫ u, a i.val u * b j.val u ∂μ).det := by
    intro f hf
    have hinj : Function.Injective f := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
    have himg : img f = S := (Finset.mem_filter.mp hf).2
    let ψ : Fin k ≃ S := Equiv.ofBijective
      (fun r ↦ ⟨(f r).val, himg ▸ Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩⟩)
      ⟨fun r₁ r₂ h ↦ hinj (Subtype.ext (congrArg (Subtype.val : S → ι) h)),
       fun ⟨x, hx⟩ ↦ by
         rw [← himg] at hx
         obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
         exact ⟨r, rfl⟩⟩
    have hψ_symm (s : S) : (f (ψ.symm s)).val = s.val :=
      congrArg Subtype.val (ψ.apply_symm_apply s)
    rw [← Matrix.det_reindex_self ψ]
    congr 1
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
    rw [hψ_symm i, hψ_symm j]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : ((Finset.univ.filter fun f : Fin k → F ↦ Function.Injective f).filter
      (fun f ↦ img f = S)).card = k.factorial := by
    let equivSet : (Fin k ≃ S) ≃
        {f : Fin k → F // f ∈ (Finset.univ.filter fun f : Fin k → F ↦ Function.Injective f).filter
          (fun f ↦ img f = S)} :=
      { toFun := fun ψ ↦ ⟨fun r ↦ ⟨(ψ r).val, hSF (ψ r).property⟩, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun r₁ r₂ h ↦ ψ.injective (Subtype.ext (congrArg (Subtype.val : F → ι) h)), ?_⟩
          ext x
          simp only [img, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ (ψ r).property, fun hx ↦ ⟨ψ.symm ⟨x, hx⟩, by simp⟩⟩⟩
        invFun := fun ⟨f, hf⟩ ↦
          have hinj : Function.Injective f := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
          have himg : img f = S := (Finset.mem_filter.mp hf).2
          Equiv.ofBijective
            (fun r ↦ ⟨(f r).val, himg ▸ Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩⟩)
            ⟨fun r₁ r₂ h ↦ hinj (Subtype.ext (congrArg (Subtype.val : S → ι) h)),
             fun ⟨x, hx⟩ ↦ by
               rw [← himg] at hx
               obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
               exact ⟨r, rfl⟩⟩
        left_inv := fun ψ ↦ by ext r; rfl
        right_inv := fun ⟨f, hf⟩ ↦ by ext r; rfl }
    rw [← Fintype.card_coe, ← Fintype.card_congr equivSet]
    have hcardS : Fintype.card S = k := by rw [Fintype.card_coe, hScard]
    rw [Fintype.card_equiv (Fintype.equivFinOfCardEq hcardS).symm, Fintype.card_fin]
  exact_mod_cast hcard

/-- **Complex finite-rank Fredholm determinant identity**: for any finite sum of rank-one kernels
`K(u, v) = ∑ i ∈ F, a i u * b i v` with pairwise integrable products `a i * b j`, the complex
Fredholm determinant equals `det (1 - G)` where `G i j = ∫ a i u * b j u dμ(u)`. -/
theorem measureFredholmDetC_finset_sum_rankOne {X : Type u} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {ι : Type*} [DecidableEq ι] (F : Finset ι)
    {a b : ι → X → ℂ} (hab : ∀ i ∈ F, ∀ j ∈ F, Integrable (fun u ↦ a i u * b j u) μ) :
    measureFredholmDetC μ (fun u v ↦ ∑ i ∈ F, a i u * b i v) =
      (1 - Matrix.of fun i j : F ↦ ∫ u, a i.val u * b j.val u ∂μ).det := by
  rw [measureFredholmDetC_def]
  have hvanish (k : ℕ) (hk : k ∉ Finset.range (F.card + 1)) :
      (-1 : ℂ) ^ k / (k.factorial : ℂ) *
        measureFredholmTermC μ (fun u v ↦ ∑ i ∈ F, a i u * b i v) k = 0 := by
    rw [measureFredholmTermC_finset_sum_rankOne F hab k]
    have hgt : F.card < k := by
      simp only [Finset.mem_range, not_lt] at hk; omega
    have hempty : F.powersetCard k = ∅ := Finset.powersetCard_eq_empty.mpr hgt
    simp [hempty]
  rw [tsum_eq_sum hvanish]
  have hterm (k : ℕ) :
      (-1 : ℂ) ^ k / (k.factorial : ℂ) *
        measureFredholmTermC μ (fun u v ↦ ∑ i ∈ F, a i u * b i v) k =
      ∑ S ∈ F.powersetCard k,
        (-1 : ℂ) ^ S.card * (Matrix.of fun i j : S ↦ ∫ u, a i.val u * b j.val u ∂μ).det := by
    rw [measureFredholmTermC_finset_sum_rankOne F hab k]
    have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [← mul_assoc, div_mul_cancel₀ _ hfac, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [(Finset.mem_powersetCard.mp hS).2]
  simp_rw [hterm]
  rw [det_one_sub_finset F (fun i j ↦ ∫ u, a i u * b j u ∂μ)]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext S
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, Finset.mem_powerset]
    constructor
    · rintro ⟨_, _, hSF, _⟩; exact hSF
    · intro hSF
      exact ⟨S.card, Nat.lt_succ_of_le (Finset.card_le_card hSF), hSF, rfl⟩
  · intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S hS₁ hS₂
    exact hne ((Finset.mem_powersetCard.mp hS₁).2.symm.trans (Finset.mem_powersetCard.mp hS₂).2)

/-! ### Part 3: Finite Bernoulli mixture multilinearity identity -/

/-- **Finite Bernoulli mixture multilinearity identity**: the Bernoulli-weighted sum of principal
minors `det (1 - G_{S, S})` over `S ⊆ F` equals `det (1 - diag(λ) G)`. -/
theorem sum_bernoulli_det_one_sub_submatrix {ι : Type*} [DecidableEq ι] (F : Finset ι)
    (lam : ι → ℝ) (G : ι → ι → ℂ) :
    ∑ S ∈ F.powerset,
      ((∏ i ∈ S, (lam i : ℂ)) * (∏ i ∈ F \ S, (1 - (lam i : ℂ)))) *
        (1 - Matrix.of fun i j : S ↦ G i.val j.val).det =
      (1 - Matrix.of fun i j : F ↦ (lam i.val : ℂ) * G i.val j.val).det := by
  simp_rw [det_one_sub_finset _ G, Finset.mul_sum]
  rw [det_one_sub_finset F (fun i j ↦ (lam i : ℂ) * G i j)]
  have hlhs :
      ∑ S ∈ F.powerset, ∑ U ∈ S.powerset,
        ((∏ i ∈ S, (lam i : ℂ)) * (∏ i ∈ F \ S, (1 - (lam i : ℂ)))) *
          ((-1 : ℂ) ^ U.card * (Matrix.of fun i j : U ↦ G i.val j.val).det) =
      ∑ U ∈ F.powerset,
        (∑ S ∈ F.powerset.filter (U ⊆ ·),
          (∏ i ∈ S, (lam i : ℂ)) * (∏ i ∈ F \ S, (1 - (lam i : ℂ)))) *
          ((-1 : ℂ) ^ U.card * (Matrix.of fun i j : U ↦ G i.val j.val).det) := by
    have hinner (S : Finset ι) (hS : S ∈ F.powerset) :
        ∑ U ∈ S.powerset,
          ((∏ i ∈ S, (lam i : ℂ)) * (∏ i ∈ F \ S, (1 - (lam i : ℂ)))) *
            ((-1 : ℂ) ^ U.card * (Matrix.of fun i j : U ↦ G i.val j.val).det) =
        ∑ U ∈ F.powerset,
          if U ⊆ S then
            ((∏ i ∈ S, (lam i : ℂ)) * (∏ i ∈ F \ S, (1 - (lam i : ℂ)))) *
              ((-1 : ℂ) ^ U.card * (Matrix.of fun i j : U ↦ G i.val j.val).det)
          else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext U
      simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun hUS ↦ ⟨hUS.trans (Finset.mem_powerset.mp hS), hUS⟩, fun h ↦ h.2⟩
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_mul]
  rw [hlhs]
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  have hUF : U ⊆ F := Finset.mem_powerset.mp hU
  have hbern :
      ∑ S ∈ F.powerset.filter (U ⊆ ·),
        (∏ i ∈ S, (lam i : ℂ)) * (∏ i ∈ F \ S, (1 - (lam i : ℂ))) =
      ∏ i ∈ U, (lam i : ℂ) := by
    have hbij :
        ∑ S ∈ F.powerset.filter (U ⊆ ·),
          (∏ i ∈ S, (lam i : ℂ)) * (∏ i ∈ F \ S, (1 - (lam i : ℂ))) =
        ∑ R ∈ (F \ U).powerset,
          (∏ i ∈ U, (lam i : ℂ)) *
            ((∏ i ∈ R, (lam i : ℂ)) * (∏ i ∈ (F \ U) \ R, (1 - (lam i : ℂ)))) := by
      refine Finset.sum_bij'
        (fun S _ ↦ S \ U) (fun R _ ↦ U ∪ R)
        (fun S hS ↦ Finset.mem_powerset.mpr
          (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
            Subset.rfl))
        (fun R hR ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.union_subset hUF
            ((Finset.mem_powerset.mp hR).trans Finset.sdiff_subset)),
           Finset.subset_union_left⟩)
        (fun S hS ↦ Finset.union_sdiff_of_subset (Finset.mem_filter.mp hS).2)
        (fun R hR ↦ by
          have hdisj : Disjoint U R :=
            Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hR)
          exact Finset.union_sdiff_cancel_left hdisj)
        (fun S hS ↦ by
          have hUS : U ⊆ S := (Finset.mem_filter.mp hS).2
          have hdisj : Disjoint U (S \ U) := Finset.disjoint_sdiff
          have hUeq : U ∪ (S \ U) = S := Finset.union_sdiff_of_subset hUS
          have hdiff : F \ S = (F \ U) \ (S \ U) := by
            ext x
            simp only [Finset.mem_sdiff]
            constructor
            · rintro ⟨hxF, hxS⟩; exact ⟨⟨hxF, fun hxU ↦ hxS (hUS hxU)⟩, fun h ↦ hxS h.1⟩
            · rintro ⟨⟨hxF, hxU⟩, h⟩; exact ⟨hxF, fun hxS ↦ h ⟨hxS, hxU⟩⟩
          rw [← hUeq, Finset.prod_union hdisj, hUeq, hdiff, mul_assoc])
    rw [hbij, ← Finset.mul_sum]
    have hsum1 :
        ∑ R ∈ (F \ U).powerset,
          (∏ i ∈ R, (lam i : ℂ)) * (∏ i ∈ (F \ U) \ R, (1 - (lam i : ℂ))) = 1 := by
      have hpa := Finset.prod_add (s := F \ U) (f := fun i ↦ (lam i : ℂ))
        (g := fun i ↦ 1 - (lam i : ℂ))
      have h1 : ∏ i ∈ F \ U, ((lam i : ℂ) + (1 - (lam i : ℂ))) = 1 :=
        Finset.prod_eq_one fun i _ ↦ by ring
      rw [h1] at hpa
      exact hpa.symm
    rw [hsum1, mul_one]
  rw [hbern]
  have hcol :
      (∏ i ∈ U, (lam i : ℂ)) * (Matrix.of fun i j : U ↦ G i.val j.val).det =
        (Matrix.of fun i j : U ↦ (lam i.val : ℂ) * G i.val j.val).det := by
    rw [← Finset.prod_coe_sort U (fun i ↦ (lam i : ℂ))]
    exact (Matrix.det_mul_column (fun i : U ↦ (lam i.val : ℂ))
      (Matrix.of fun i j : U ↦ G i.val j.val)).symm
  rw [← hcol]
  ring

/-! ### Part 4: Measurability of the PGF functional -/

/-- The probability generating functional `ω ↦ ∏_{x ∈ ω ∩ supp g} (1 - g x)` is measurable on
`PointConfig X` for any bounded measurable `g : X → ℝ` with bounded support. -/
theorem measurable_pgf_pointConfig
    {X : Type u} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {g : X → ℝ} (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    (hbdd : Bornology.IsBounded (Function.support g)) :
    Measurable (fun ω : PointConfig X ↦
      ∏ x ∈ (ω.finite_inter hbdd).toFinset, (1 - g x)) := by
  obtain ⟨C, hC⟩ := hg_bdd
  let M : ℕ := Nat.ceil (max C 0) + 1
  have hM : ∀ x : X, |g x| ≤ (M : ℝ) := fun x ↦ by
    have h1 : |g x| ≤ max C 0 := (hC x).trans (le_max_left _ _)
    have h2 : max C 0 ≤ (Nat.ceil (max C 0) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (max C 0) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_succ _
    linarith
  let gApprox (n : ℕ) (x : X) : ℝ := (⌊(2 : ℝ) ^ n * g x⌋ : ℝ) / (2 : ℝ) ^ n
  let F (n : ℕ) (ω : PointConfig X) : ℝ :=
    ∏ x ∈ (ω.finite_inter hbdd).toFinset, (1 - gApprox n x)
  have hF_meas (n : ℕ) : Measurable (F n) := by
    let B : ℤ := ((M * 2 ^ n : ℕ) : ℤ)
    let I : Finset ℤ := Finset.Icc (-B - 1) B
    let E (m : ℤ) : Set X := Function.support g ∩ {x : X | ⌊(2 : ℝ) ^ n * g x⌋ = m}
    have hsupp_meas : MeasurableSet (Function.support g) := by
      have : Function.support g = g ⁻¹' ({0}ᶜ) := by ext x; simp [Function.mem_support]
      rw [this]
      exact hg_meas (measurableSet_singleton 0).compl
    have hfloor_meas : Measurable (fun x : X ↦ ⌊(2 : ℝ) ^ n * g x⌋) :=
      (hg_meas.const_mul ((2 : ℝ) ^ n)).floor
    have hE_meas (m : ℤ) : MeasurableSet (E m) :=
      hsupp_meas.inter (hfloor_meas (measurableSet_singleton m))
    have hF_eq (ω : PointConfig X) :
        F n ω = ∏ m ∈ I, (1 - (m : ℝ) / (2 : ℝ) ^ n) ^ (ω.pts ∩ E m).ncard := by
      let A : Finset X := (ω.finite_inter hbdd).toFinset
      have hmaps : ∀ x ∈ A, ⌊(2 : ℝ) ^ n * g x⌋ ∈ I := fun x _ ↦ by
        simp only [I, Finset.mem_Icc]
        have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
        have hgx := abs_le.mp (hM x)
        have hlo : (-(B : ℝ) - 1) ≤ (2 : ℝ) ^ n * g x := by
          have hB : (B : ℝ) = (M : ℝ) * (2 : ℝ) ^ n := by push_cast [B]; rfl
          nlinarith
        have hhi : (2 : ℝ) ^ n * g x < (B : ℝ) + 1 := by
          have hB : (B : ℝ) = (M : ℝ) * (2 : ℝ) ^ n := by push_cast [B]; rfl
          nlinarith
        constructor
        · exact Int.le_floor.mpr (by exact_mod_cast hlo)
        · exact Int.lt_add_one_iff.mp (Int.floor_lt.mpr (by exact_mod_cast hhi))
      have hfib := Finset.prod_fiberwise_of_maps_to hmaps (fun x ↦ 1 - gApprox n x)
      dsimp only [F]
      rw [← hfib]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      have hconst : ∀ x ∈ A.filter (fun x ↦ ⌊(2 : ℝ) ^ n * g x⌋ = m),
          1 - gApprox n x = 1 - (m : ℝ) / (2 : ℝ) ^ n := fun x hx ↦ by
        simp only [Finset.mem_filter] at hx
        simp [gApprox, hx.2]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const]
      congr 1
      have hset : (↑(A.filter fun x ↦ ⌊(2 : ℝ) ^ n * g x⌋ = m) : Set X) = ω.pts ∩ E m := by
        ext x
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, A,
          Set.Finite.mem_toFinset, Set.mem_inter_iff, E]
        tauto
      rw [← hset, Set.ncard_coe_finset]
    have hfun : F n = fun ω ↦ ∏ m ∈ I, (1 - (m : ℝ) / (2 : ℝ) ^ n) ^ (ω.pts ∩ E m).ncard :=
      funext hF_eq
    rw [hfun]
    refine Finset.measurable_prod I fun m _ ↦ ?_
    exact (Measurable.of_discrete (f := fun k : ℕ ↦ (1 - (m : ℝ) / (2 : ℝ) ^ n) ^ k)).comp
      (measurable_ncard_inter_pointConfig (hE_meas m))
  refine measurable_of_tendsto_metrizable hF_meas (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  refine tendsto_finsetProd _ fun x _ ↦ ?_
  have hgx : Tendsto (fun n : ℕ ↦ gApprox n x) atTop (𝓝 (g x)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlim : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ)) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim ε hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hfl₁ : (⌊(2 : ℝ) ^ n * g x⌋ : ℝ) ≤ (2 : ℝ) ^ n * g x := Int.floor_le _
    have hfl₂ : (2 : ℝ) ^ n * g x - 1 < (⌊(2 : ℝ) ^ n * g x⌋ : ℝ) := Int.sub_one_lt_floor _
    have hdist : dist (gApprox n x) (g x) < (1 / 2 : ℝ) ^ n := by
      rw [Real.dist_eq, abs_lt]
      have h1 : gApprox n x - g x =
        ((⌊(2 : ℝ) ^ n * g x⌋ : ℝ) - (2 : ℝ) ^ n * g x) / (2 : ℝ) ^ n := by
        dsimp [gApprox]; field_simp
      rw [h1]
      have hinv : (1 / 2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n := by rw [one_div, inv_pow, one_div]
      rw [hinv]
      constructor
      · rw [lt_div_iff₀ hpos, neg_mul, one_div_mul_cancel hpos.ne']; linarith
      · rw [div_lt_iff₀ hpos, one_div_mul_cancel hpos.ne']; linarith
    have hN' := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN'
    exact hdist.trans hN'
  exact tendsto_const_nhds.sub hgx

/-- The probability generating functional
`η ↦ ∏_{x ∈ (PointConfig.ofMeasure η) ∩ supp g} (1 - g x)` is measurable on
`LocallyFiniteMeasure X` for any bounded measurable `g : X → ℝ` with bounded support. -/
theorem measurable_pgf_locallyFiniteMeasure
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {g : X → ℝ} (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    (hbdd : Bornology.IsBounded (Function.support g)) :
    Measurable (fun η : LocallyFiniteMeasure X ↦
      ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hbdd).toFinset, (1 - g x)) :=
  (measurable_pgf_pointConfig hg_meas hg_bdd hbdd).comp
    (PointConfig.measurable_ofMeasure.comp LocallyFiniteMeasure.measurable_toMeasure)

/-! ### Part 5: Complex projection DPP measure on `LocallyFiniteMeasure X` -/

/-- The normalized `k`-particle complex projection determinantal density
`ρ_e(x) = (k!)⁻¹ · |det [e_b(x_a)]_{a, b : Fin k}|^2`. -/
def complexProjDppDensity {X : Type u} {k : ℕ} (e : Fin k → X → ℂ) (x : Fin k → X) : ℝ :=
  ((k.factorial : ℕ) : ℝ)⁻¹ * ‖(Matrix.of fun a b : Fin k ↦ e b (x a)).det‖ ^ 2

/-- Definitional unfolding of `complexProjDppDensity`. -/
theorem complexProjDppDensity_def {X : Type u} {k : ℕ} (e : Fin k → X → ℂ) (x : Fin k → X) :
    complexProjDppDensity e x =
      ((k.factorial : ℕ) : ℝ)⁻¹ * ‖(Matrix.of fun a b : Fin k ↦ e b (x a)).det‖ ^ 2 := (rfl)

/-- For `k = 0`, the projection DPP density is identically `1`. -/
@[simp] theorem complexProjDppDensity_zero {X : Type u} (e : Fin 0 → X → ℂ) (x : Fin 0 → X) :
    complexProjDppDensity e x = 1 := by
  rw [complexProjDppDensity_def]
  simp

/-- `complexProjDppDensity` is everywhere nonnegative. -/
theorem complexProjDppDensity_nonneg {X : Type u} {k : ℕ} (e : Fin k → X → ℂ) (x : Fin k → X) :
    0 ≤ complexProjDppDensity e x := by
  rw [complexProjDppDensity_def]
  positivity

private lemma complexProjDppDensity_ofReal {X : Type u} {k : ℕ} (e : Fin k → X → ℂ)
    (x : Fin k → X) :
    ((complexProjDppDensity e x : ℝ) : ℂ) =
      (k.factorial : ℂ)⁻¹ *
        ((Matrix.of fun a b : Fin k ↦ starRingEnd ℂ (e b (x a))).det *
          (Matrix.of fun a b : Fin k ↦ e b (x a)).det) := by
  rw [complexProjDppDensity_def, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_pow, ← Complex.conj_mul', RingHom.map_det]
  rfl

private lemma complexProjDppDensity_eq_zero_of_not_injective {X : Type u} {k : ℕ}
    (e : Fin k → X → ℂ) {x : Fin k → X} (hx : ¬ Function.Injective x) :
    complexProjDppDensity e x = 0 := by
  rw [Function.Injective] at hx
  push Not at hx
  obtain ⟨a, b, hab, hne⟩ := hx
  rw [complexProjDppDensity_def]
  have hdet : (Matrix.of fun r c : Fin k ↦ e c (x r)).det = 0 :=
    Matrix.det_zero_of_row_eq hne (funext fun c ↦ by simp [hab])
  simp [hdet]

private lemma complexProjDppDensity_eq_zero_of_notMem_support {X : Type u} {k : ℕ}
    {e : Fin k → X → ℂ} {B : Set X} (he_supp : ∀ i u, u ∉ B → e i u = 0)
    {x : Fin k → X} {a : Fin k} (ha : x a ∉ B) :
    complexProjDppDensity e x = 0 := by
  rw [complexProjDppDensity_def]
  have hdet : (Matrix.of fun r c : Fin k ↦ e c (x r)).det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero a fun c ↦ by simp [he_supp c (x a) ha]
  simp [hdet]

private lemma measurable_complexProjDppDensity {X : Type u} [MeasurableSpace X]
    {k : ℕ} {e : Fin k → X → ℂ} (he_meas : ∀ i, Measurable (e i)) :
    Measurable (complexProjDppDensity e) := by
  have hfun : complexProjDppDensity e = fun x ↦
      ((k.factorial : ℕ) : ℝ)⁻¹ * ‖(Matrix.of fun a b : Fin k ↦ e b (x a)).det‖ ^ 2 :=
    funext (complexProjDppDensity_def e)
  rw [hfun]
  have hdet : Measurable (fun x : Fin k → X ↦ (Matrix.of fun a b : Fin k ↦ e b (x a)).det) := by
    simp_rw [Matrix.det_apply]
    refine Finset.measurable_sum _ fun σ _ ↦ ?_
    refine Measurable.const_smul ?_ _
    refine Finset.measurable_prod _ fun b _ ↦ ?_
    exact (he_meas b).comp (measurable_pi_apply (σ b))
  exact measurable_const.mul ((hdet.norm).pow_const 2)

private lemma complexProjDppDensity_comp_equiv {X : Type u} {k : ℕ}
    (e : Fin k → X → ℂ) (σ : Equiv.Perm (Fin k)) (x : Fin k → X) :
    complexProjDppDensity (e ∘ σ) x = complexProjDppDensity e x := by
  rw [complexProjDppDensity_def, complexProjDppDensity_def]
  congr 1
  have hdet :
      (Matrix.of fun a b : Fin k ↦ (e ∘ σ) b (x a)).det =
        (Equiv.Perm.sign σ : ℤ) • (Matrix.of fun a b : Fin k ↦ e b (x a)).det := by
    rw [← Matrix.det_transpose (Matrix.of fun a b : Fin k ↦ (e ∘ σ) b (x a)),
      ← Matrix.det_transpose (Matrix.of fun a b : Fin k ↦ e b (x a))]
    have hsub : (Matrix.of fun a b : Fin k ↦ (e ∘ σ) b (x a))ᵀ =
        (Matrix.of fun a b : Fin k ↦ e b (x a))ᵀ.submatrix σ id := by
      ext b a; rfl
    rw [hsub, Matrix.det_permute, zsmul_eq_mul]
  rw [hdet, zsmul_eq_mul, norm_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private lemma integrable_conj_mul_of_memLp {X : Type u} [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun u ↦ starRingEnd ℂ (f u) * g u) μ := by
  have hf' : MemLp (fun u ↦ starRingEnd ℂ (f u)) 2 μ :=
    Complex.conjCLE.toContinuousLinearMap.comp_memLp' hf
  exact hf'.integrable_mul hg

private lemma measure_finset_sum_apply {X : Type u} [MeasurableSpace X] {ι : Type*}
    (s : Finset ι) (ν : ι → Measure X) (A : Set X) :
    (∑ i ∈ s, ν i) A = ∑ i ∈ s, ν i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => simp [Finset.sum_insert ha, ih]

private lemma continuous_finset_sum_real {Y ι : Type*} [TopologicalSpace Y]
    (s : Finset ι) {f : ι → Y → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun y ↦ ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have hfun : (fun y ↦ ∑ i ∈ insert a t, f i y) = fun y ↦ f a y + ∑ i ∈ t, f i y := by
      ext y; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_sum_dirac {X : Type u} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] (k : ℕ) :
    Continuous (fun x : Fin k → X ↦ ∑ a : Fin k, LocallyFiniteMeasure.dirac (x a)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, LocallyFiniteMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have heval (x : Fin k → X) :
      ∫ y, f y ∂((∑ a : Fin k, LocallyFiniteMeasure.dirac (x a) : LocallyFiniteMeasure X) :
        Measure X) = ∑ a : Fin k, f (x a) := by
    rw [LocallyFiniteMeasure.toMeasure_sum, integral_finsetSum_measure
      (fun a _ ↦ by rw [LocallyFiniteMeasure.toMeasure_dirac]; exact integrable_dirac (by simp))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [LocallyFiniteMeasure.toMeasure_dirac, integral_dirac]
  simp_rw [heval]
  exact (continuous_finset_sum_real _ fun a _ ↦
    f.continuous.comp (continuous_apply a)).continuousAt

private lemma measurable_sum_dirac {X : Type u} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] (k : ℕ) :
    Measurable (fun x : Fin k → X ↦ ∑ a : Fin k, LocallyFiniteMeasure.dirac (x a)) :=
  (continuous_sum_dirac (X := X) k).measurable

private lemma ofMeasure_sum_dirac_of_injective {X : Type u} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {k : ℕ} {x : Fin k → X} (hx : Function.Injective x) :
    (PointConfig.ofMeasure
      ((∑ a : Fin k, LocallyFiniteMeasure.dirac (x a) : LocallyFiniteMeasure X) : Measure X)).pts =
      Set.range x := by
  let ω : PointConfig X := ⟨Set.range x, IsLocallyFiniteSet.of_finite (Set.finite_range x)⟩
  have hto : ω.toMeasure =
      ((∑ a : Fin k, LocallyFiniteMeasure.dirac (x a) : LocallyFiniteMeasure X) : Measure X) := by
    ext A hA
    rw [PointConfig.toMeasure_def, Measure.sum_apply _ hA, LocallyFiniteMeasure.toMeasure_sum,
      measure_finset_sum_apply]
    simp_rw [LocallyFiniteMeasure.toMeasure_dirac]
    have heq := (Equiv.ofInjective x hx).tsum_eq (fun y : Set.range x ↦ Measure.dirac y.val A)
    rw [← heq, tsum_fintype]
    rfl
  rw [← hto, PointConfig.ofMeasure_toMeasure]

private lemma pgf_sum_dirac_of_injective {X : Type u} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {k : ℕ} {x : Fin k → X} (hx : Function.Injective x)
    {g : X → ℝ} (hbdd : Bornology.IsBounded (Function.support g)) :
    (∏ y ∈ ((PointConfig.ofMeasure
        ((∑ a : Fin k, LocallyFiniteMeasure.dirac (x a) : LocallyFiniteMeasure X) :
          Measure X)).finite_inter hbdd).toFinset, (1 - g y)) =
      ∏ a : Fin k, (1 - g (x a)) := by
  classical
  have hpts := ofMeasure_sum_dirac_of_injective hx
  have hsub : ((PointConfig.ofMeasure
      ((∑ a : Fin k, LocallyFiniteMeasure.dirac (x a) : LocallyFiniteMeasure X) :
        Measure X)).finite_inter hbdd).toFinset ⊆ Finset.univ.image x := by
    intro y hy
    rw [Set.Finite.mem_toFinset, Set.mem_inter_iff, hpts] at hy
    obtain ⟨a, rfl⟩ := hy.1
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
  rw [Finset.prod_subset hsub]
  · rw [Finset.prod_image (fun a _ b _ h ↦ hx h)]
  · intro y hy hnot
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
    have hns : x a ∉ Function.support g := by
      intro hs
      exact hnot ((Set.Finite.mem_toFinset _).mpr ⟨by rw [hpts]; exact ⟨a, rfl⟩, hs⟩)
    rw [Function.notMem_support.mp hns, sub_zero]

/-- The **complex projection determinantal point process law** on `LocallyFiniteMeasure X`
associated with reference measure `μ` and `k` functions `e : Fin k → X → ℂ`, defined as the
pushforward of `complexProjDppDensity e dμ^{⊗ k}` along `x ↦ ∑ a, δ_{x_a}`. -/
def complexProjDppLaw {X : Type u} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) {k : ℕ} (e : Fin k → X → ℂ) : Measure (LocallyFiniteMeasure X) :=
  ((Measure.pi fun _ : Fin k ↦ μ).withDensity
    (fun x ↦ ENNReal.ofReal (complexProjDppDensity e x))).map
    (fun x : Fin k → X ↦ ∑ a : Fin k, LocallyFiniteMeasure.dirac (x a))

/-- Definitional unfolding of `complexProjDppLaw`. -/
theorem complexProjDppLaw_def {X : Type u} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) {k : ℕ} (e : Fin k → X → ℂ) :
    complexProjDppLaw μ e =
      ((Measure.pi fun _ : Fin k ↦ μ).withDensity
        (fun x ↦ ENNReal.ofReal (complexProjDppDensity e x))).map
        (fun x : Fin k → X ↦ ∑ a : Fin k, LocallyFiniteMeasure.dirac (x a)) := (rfl)

/-- Permutation invariance of `complexProjDppLaw` with respect to re-indexing
`e : Fin k → X → ℂ`. -/
theorem complexProjDppLaw_comp_equiv {X : Type u} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) {k : ℕ} (e : Fin k → X → ℂ) (σ : Equiv.Perm (Fin k)) :
    complexProjDppLaw μ (e ∘ σ) = complexProjDppLaw μ e := by
  rw [complexProjDppLaw_def, complexProjDppLaw_def]
  simp_rw [complexProjDppDensity_comp_equiv]

/-- For an `L²(μ)`-orthonormal family `e : Fin k → X → ℂ` on a `SigmaFinite` measure space,
`complexProjDppLaw μ e` is a probability measure on `LocallyFiniteMeasure X`. -/
theorem isProbabilityMeasure_complexProjDppLaw
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [SigmaFinite μ] {k : ℕ} {e : Fin k → X → ℂ}
    (he_L2 : ∀ i, MemLp (e i) 2 μ)
    (hortho : ∀ i j, ∫ u, starRingEnd ℂ (e i u) * e j u ∂μ = if i = j then 1 else 0) :
    IsProbabilityMeasure (complexProjDppLaw μ e) := by
  have hint_pair : ∀ i j, Integrable (fun u ↦ starRingEnd ℂ (e i u) * e j u) μ :=
    fun i j ↦ integrable_conj_mul_of_memLp (he_L2 i) (he_L2 j)
  have hint_complex : Integrable (fun x : Fin k → X ↦ ((complexProjDppDensity e x : ℝ) : ℂ))
      (Measure.pi fun _ : Fin k ↦ μ) := by
    have hfun : (fun x : Fin k → X ↦ ((complexProjDppDensity e x : ℝ) : ℂ)) =
        fun x ↦ (k.factorial : ℂ)⁻¹ *
          ((Matrix.of fun a b : Fin k ↦ starRingEnd ℂ (e b (x a))).det *
            (Matrix.of fun a b : Fin k ↦ e b (x a)).det) :=
      funext (complexProjDppDensity_ofReal e)
    rw [hfun]
    exact (integrable_det_mul_det_complex hint_pair).const_mul _
  have hint_real : Integrable (complexProjDppDensity e) (Measure.pi fun _ : Fin k ↦ μ) := by
    have hre : complexProjDppDensity e = fun x ↦
        Complex.reCLM ((complexProjDppDensity e x : ℝ) : ℂ) := by
      ext x; simp
    rw [hre]
    exact Complex.reCLM.integrable_comp hint_complex
  have hint_one : ∫ x : Fin k →
    X, complexProjDppDensity e x ∂(Measure.pi fun _ : Fin k ↦ μ) = 1 := by
    apply Complex.ofReal_injective
    rw [show ((∫ x : Fin k →
      X, complexProjDppDensity e x ∂(Measure.pi fun _ : Fin k ↦ μ) : ℝ) : ℂ) =
        ∫ x : Fin k → X, ((complexProjDppDensity e x : ℝ) : ℂ) ∂(Measure.pi fun _ : Fin k ↦ μ) from
        (integral_ofReal (𝕜 := ℂ)).symm, Complex.ofReal_one]
    simp_rw [complexProjDppDensity_ofReal]
    rw [integral_const_mul, andreief_integral_complex hint_pair]
    have hmat : (Matrix.of fun i j : Fin k ↦ ∫ u, starRingEnd ℂ (e i u) * e j u ∂μ) = 1 := by
      ext i j; simp [hortho i j, Matrix.one_apply]
    rw [hmat, Matrix.det_one, mul_one,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
  have hν_prob : IsProbabilityMeasure
      ((Measure.pi fun _ : Fin k ↦ μ).withDensity
        (fun x ↦ ENNReal.ofReal (complexProjDppDensity e x))) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint_real
        (Filter.Eventually.of_forall (complexProjDppDensity_nonneg e)),
      hint_one, ENNReal.ofReal_one]⟩
  rw [complexProjDppLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_sum_dirac (X := X) k).aemeasurable).mpr hν_prob

/-- `complexProjDppLaw μ e` is concentrated on simple integer-valued configurations supported in any
measurable set `B` outside which every `e i` vanishes. -/
theorem complexProjDppLaw_simple_and_supported
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {k : ℕ} {e : Fin k → X → ℂ} {B : Set X}
    (hB_meas : MeasurableSet B) (he_supp : ∀ i x, x ∉ B → e i x = 0) :
    complexProjDppLaw μ e
      {η : LocallyFiniteMeasure X |
        (η : Measure X).IsIntegerValued ∧ (∀ x : X, (η : Measure X) {x} ≤ 1) ∧
          (η : Measure X) Bᶜ = 0}ᶜ = 0 := by
  let S : Set (LocallyFiniteMeasure X) :=
    {η | (η : Measure X).IsIntegerValued ∧ (∀ x : X, (η : Measure X) {x} ≤ 1) ∧
      (η : Measure X) Bᶜ = 0}
  have hS_meas : MeasurableSet S := by
    have h1 : MeasurableSet {η : LocallyFiniteMeasure X |
        (η : Measure X).IsIntegerValued ∧ ∀ x : X, (η : Measure X) {x} ≤ 1} := by
      have heq : {η : LocallyFiniteMeasure X |
          (η : Measure X).IsIntegerValued ∧ ∀ x : X, (η : Measure X) {x} ≤ 1} =
          LocallyFiniteMeasure.toMeasure ⁻¹'
            {ν : Measure X | IsLocallyFiniteMeasure ν ∧ ν.IsIntegerValued ∧ ∀ x, ν {x} ≤ 1} := by
        ext η; simp [LocallyFiniteMeasure.instIsLocallyFiniteMeasure]
      rw [heq]
      exact LocallyFiniteMeasure.measurable_toMeasure
        (measurableSet_isSimpleLocallyFiniteIntegerValued (S := X))
    have h2 : MeasurableSet {η : LocallyFiniteMeasure X | (η : Measure X) Bᶜ = 0} :=
      ((Measure.measurable_coe hB_meas.compl).comp LocallyFiniteMeasure.measurable_toMeasure)
        (measurableSet_singleton 0)
    have hSeq : S =
        {η : LocallyFiniteMeasure X |
          (η : Measure X).IsIntegerValued ∧ ∀ x : X, (η : Measure X) {x} ≤ 1} ∩
        {η : LocallyFiniteMeasure X | (η : Measure X) Bᶜ = 0} := by
      ext η; simp [S, and_assoc]
    rw [hSeq]
    exact h1.inter h2
  rw [complexProjDppLaw_def, Measure.map_apply (measurable_sum_dirac (X := X) k) hS_meas.compl,
    withDensity_apply _ ((measurable_sum_dirac (X := X) k) hS_meas.compl)]
  refine setLIntegral_eq_zero ((measurable_sum_dirac (X := X) k) hS_meas.compl) fun x hx ↦ ?_
  have hzero : complexProjDppDensity e x = 0 := by
    by_cases hinj : Function.Injective x
    · by_cases hB : ∀ a : Fin k, x a ∈ B
      · exfalso
        apply hx
        refine ⟨?_, ?_, ?_⟩
        · rw [LocallyFiniteMeasure.toMeasure_sum]
          exact Finset.isIntegerValued_sum _ fun a _ ↦ by
            rw [LocallyFiniteMeasure.toMeasure_dirac]; exact Measure.isIntegerValued_dirac _
        · intro y
          rw [LocallyFiniteMeasure.toMeasure_sum, measure_finset_sum_apply]
          by_cases hy : ∃ a : Fin k, x a = y
          · obtain ⟨a₀, rfl⟩ := hy
            have hsingle :
                ∑ a : Fin k, ((LocallyFiniteMeasure.dirac (x a) : LocallyFiniteMeasure X) :
                  Measure X) {x a₀} =
                ((LocallyFiniteMeasure.dirac (x a₀) : LocallyFiniteMeasure X) :
                  Measure X) {x a₀} := by
              refine Finset.sum_eq_single a₀ (fun a _ hne ↦ ?_)
                (fun h ↦ absurd (Finset.mem_univ _) h)
              rw [LocallyFiniteMeasure.toMeasure_dirac,
                Measure.dirac_apply' _ (measurableSet_singleton _)]
              have : x a ∉ ({x a₀} : Set X) := fun h ↦ hne (hinj h)
              simp [this]
            rw [hsingle, LocallyFiniteMeasure.toMeasure_dirac,
              Measure.dirac_apply' _ (measurableSet_singleton _)]
            simp
          · push Not at hy
            have h0 : ∑ a : Fin k, ((LocallyFiniteMeasure.dirac (x a) : LocallyFiniteMeasure X) :
                Measure X) {y} = 0 :=
              Finset.sum_eq_zero fun a _ ↦ by
                rw [LocallyFiniteMeasure.toMeasure_dirac,
                  Measure.dirac_apply' _ (measurableSet_singleton _)]
                have : x a ∉ ({y} : Set X) := hy a
                simp [this]
            rw [h0]; exact bot_le
        · rw [LocallyFiniteMeasure.toMeasure_sum, measure_finset_sum_apply]
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          rw [LocallyFiniteMeasure.toMeasure_dirac, Measure.dirac_apply' _ hB_meas.compl]
          have : x a ∉ Bᶜ := fun h ↦ h (hB a)
          simp [this]
      · push Not at hB
        obtain ⟨a, ha⟩ := hB
        exact complexProjDppDensity_eq_zero_of_notMem_support he_supp ha
    · exact complexProjDppDensity_eq_zero_of_not_injective e hinj
  simp [hzero]

/-- Almost everywhere under `complexProjDppLaw μ e`, the PGF of any measurable `g : X → ℝ` with
`|g x| ≤ C` and bounded support is bounded in absolute value by `(1 + max C 0) ^ k`. -/
theorem ae_abs_pgf_le_complexProjDppLaw
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {k : ℕ} {e : Fin k → X → ℂ} {g : X → ℝ} {C : ℝ}
    (hg_meas : Measurable g) (hg_bdd : ∀ x, |g x| ≤ C)
    (hbdd : Bornology.IsBounded (Function.support g)) :
    ∀ᵐ (η : LocallyFiniteMeasure X) ∂(complexProjDppLaw μ e),
      |∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hbdd).toFinset, (1 - g x)| ≤
        (1 + max C 0) ^ k := by
  let pgf (η : LocallyFiniteMeasure X) : ℝ :=
    ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hbdd).toFinset, (1 - g x)
  have hpgf_meas : Measurable pgf := measurable_pgf_locallyFiniteMeasure hg_meas ⟨C, hg_bdd⟩ hbdd
  have hset_meas : MeasurableSet {η : LocallyFiniteMeasure X | |pgf η| ≤ (1 + max C 0) ^ k} :=
    measurableSet_le (continuous_abs.measurable.comp hpgf_meas) measurable_const
  rw [ae_iff]
  change complexProjDppLaw μ e {η | |pgf η| ≤ (1 + max C 0) ^ k}ᶜ = 0
  rw [complexProjDppLaw_def, Measure.map_apply (measurable_sum_dirac (X := X) k) hset_meas.compl,
    withDensity_apply _ ((measurable_sum_dirac (X := X) k) hset_meas.compl)]
  refine setLIntegral_eq_zero ((measurable_sum_dirac (X := X) k) hset_meas.compl) fun x hx ↦ ?_
  have hzero : complexProjDppDensity e x = 0 := by
    by_cases hinj : Function.Injective x
    · exfalso
      apply hx
      change |pgf (∑ a : Fin k, LocallyFiniteMeasure.dirac (x a))| ≤ (1 + max C 0) ^ k
      dsimp only [pgf]
      rw [pgf_sum_dirac_of_injective hinj hbdd, Finset.abs_prod]
      calc ∏ a : Fin k, |1 - g (x a)|
          ≤ ∏ _a : Fin k, (1 + max C 0) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun a _ ↦
              (abs_sub _ _).trans (by
                rw [abs_one]
                linarith [hg_bdd (x a), le_max_left C 0])
        _ = (1 + max C 0) ^ k := by simp
    · exact complexProjDppDensity_eq_zero_of_not_injective e hinj
  simp [hzero]

/-- Integrability of the PGF functional under `complexProjDppLaw μ e`. -/
theorem integrable_pgf_complexProjDppLaw
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [SigmaFinite μ] {k : ℕ} {e : Fin k → X → ℂ}
    (he_L2 : ∀ i, MemLp (e i) 2 μ)
    (hortho : ∀ i j, ∫ u, starRingEnd ℂ (e i u) * e j u ∂μ = if i = j then 1 else 0)
    {g : X → ℝ} (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    (hbdd : Bornology.IsBounded (Function.support g)) :
    Integrable
      (fun η : LocallyFiniteMeasure X ↦
        ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hbdd).toFinset, (1 - g x))
      (complexProjDppLaw μ e) := by
  have _ : IsProbabilityMeasure (complexProjDppLaw μ e) :=
    isProbabilityMeasure_complexProjDppLaw he_L2 hortho
  obtain ⟨C, hC⟩ := hg_bdd
  refine (integrable_const ((1 + max C 0) ^ k)).mono'
    (measurable_pgf_locallyFiniteMeasure hg_meas ⟨C, hC⟩ hbdd).aestronglyMeasurable ?_
  filter_upwards [ae_abs_pgf_le_complexProjDppLaw (μ := μ) (e := e) hg_meas hC hbdd] with η hη
  rw [Real.norm_eq_abs]
  exact hη

/-- **Determinantal PGF identity for complex projection DPPs**: for any `L²(μ)`-orthonormal family
`e : Fin k → X → ℂ` and any bounded measurable `g : X → ℝ` with bounded support,
`E[∏_{x ∈ η} (1 - g(x))] = det (I - [∫ g(u) conj(e_i(u)) e_j(u) dμ(u)])`. -/
theorem integral_pgf_complexProjDppLaw
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [SigmaFinite μ] {k : ℕ} {e : Fin k → X → ℂ}
    (he_meas : ∀ i, Measurable (e i)) (he_L2 : ∀ i, MemLp (e i) 2 μ)
    (hortho : ∀ i j, ∫ u, starRingEnd ℂ (e i u) * e j u ∂μ = if i = j then 1 else 0)
    {g : X → ℝ} (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    (hbdd : Bornology.IsBounded (Function.support g)) :
    ((∫ η : LocallyFiniteMeasure X,
        ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hbdd).toFinset, (1 - g x)
      ∂(complexProjDppLaw μ e) : ℝ) : ℂ) =
      (1 - Matrix.of fun i j : Fin k ↦
        ∫ u, (g u : ℂ) * starRingEnd ℂ (e i u) * e j u ∂μ).det := by
  let pgf (η : LocallyFiniteMeasure X) : ℝ :=
    ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hbdd).toFinset, (1 - g x)
  have hpgf_meas : Measurable pgf := measurable_pgf_locallyFiniteMeasure hg_meas hg_bdd hbdd
  have hdens_meas : Measurable (fun x : Fin k → X ↦ ENNReal.ofReal (complexProjDppDensity e x)) :=
    (measurable_complexProjDppDensity he_meas).ennreal_ofReal
  have hreal :
      ∫ η : LocallyFiniteMeasure X, pgf η ∂(complexProjDppLaw μ e) =
        ∫ x : Fin k → X,
          complexProjDppDensity e x * ∏ a : Fin k, (1 - g (x a))
          ∂(Measure.pi fun _ : Fin k ↦ μ) := by
    rw [complexProjDppLaw_def,
      integral_map (measurable_sum_dirac (X := X) k).aemeasurable hpgf_meas.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hdens_meas
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (complexProjDppDensity_nonneg e x), smul_eq_mul]
    by_cases hinj : Function.Injective x
    · dsimp only [pgf]; rw [pgf_sum_dirac_of_injective hinj hbdd]
    · simp [complexProjDppDensity_eq_zero_of_not_injective e hinj]
  rw [hreal,
    show ((∫ x : Fin k → X, complexProjDppDensity e x * ∏ a : Fin k, (1 - g (x a))
        ∂(Measure.pi fun _ : Fin k ↦ μ) : ℝ) : ℂ) =
      ∫ x : Fin k → X,
        ((complexProjDppDensity e x * ∏ a : Fin k, (1 - g (x a)) : ℝ) : ℂ)
        ∂(Measure.pi fun _ : Fin k ↦ μ) from (integral_ofReal (𝕜 := ℂ)).symm]
  have hint_prod (x : Fin k → X) :
      ((complexProjDppDensity e x * ∏ a : Fin k, (1 - g (x a)) : ℝ) : ℂ) =
        (k.factorial : ℂ)⁻¹ *
          ((Matrix.of fun a b : Fin k ↦ (1 - (g (x a) : ℂ)) * starRingEnd ℂ (e b (x a))).det *
            (Matrix.of fun a b : Fin k ↦ e b (x a)).det) := by
    rw [Complex.ofReal_mul, complexProjDppDensity_ofReal, Complex.ofReal_prod]
    simp_rw [Complex.ofReal_sub, Complex.ofReal_one]
    have hcol :
        (∏ a : Fin k, (1 - (g (x a) : ℂ))) *
            (Matrix.of fun a b : Fin k ↦ starRingEnd ℂ (e b (x a))).det =
          (Matrix.of fun a b : Fin k ↦ (1 - (g (x a) : ℂ)) * starRingEnd ℂ (e b (x a))).det :=
      (Matrix.det_mul_column (fun a : Fin k ↦ 1 - (g (x a) : ℂ))
        (Matrix.of fun a b : Fin k ↦ starRingEnd ℂ (e b (x a)))).symm
    rw [← hcol]
    ring
  simp_rw [hint_prod]
  obtain ⟨C, hC⟩ := hg_bdd
  have hint_pair : ∀ i j, Integrable (fun u ↦ starRingEnd ℂ (e i u) * e j u) μ :=
    fun i j ↦ integrable_conj_mul_of_memLp (he_L2 i) (he_L2 j)
  have hint_g : ∀ i j, Integrable (fun u ↦ (g u : ℂ) * starRingEnd ℂ (e i u) * e j u) μ := by
    intro i j
    have hfun : (fun u ↦ (g u : ℂ) * starRingEnd ℂ (e i u) * e j u) =
        fun u ↦ (g u : ℂ) * (starRingEnd ℂ (e i u) * e j u) := by ext u; ring
    rw [hfun]
    exact (hint_pair i j).bdd_mul
      (Complex.continuous_ofReal.measurable.comp hg_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ by simpa [Complex.norm_real] using hC u)
  have hint_1g : ∀ i j,
      Integrable (fun u ↦ ((1 - (g u : ℂ)) * starRingEnd ℂ (e i u)) * e j u) μ := by
    intro i j
    have hfun : (fun u ↦ ((1 - (g u : ℂ)) * starRingEnd ℂ (e i u)) * e j u) =
        fun u ↦ starRingEnd ℂ (e i u) * e j u - (g u : ℂ) * starRingEnd ℂ (e i u) * e j u := by
      ext u; ring
    rw [hfun]
    exact (hint_pair i j).sub (hint_g i j)
  rw [integral_const_mul,
    andreief_integral_complex (f := fun i u ↦ (1 - (g u : ℂ)) * starRingEnd ℂ (e i u))
      (g := e) hint_1g,
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply]
  have hfun : (fun u ↦ ((1 - (g u : ℂ)) * starRingEnd ℂ (e i u)) * e j u) =
      fun u ↦ starRingEnd ℂ (e i u) * e j u - (g u : ℂ) * starRingEnd ℂ (e i u) * e j u := by
    ext u; ring
  rw [hfun, integral_sub (hint_pair i j) (hint_g i j), hortho i j]

/-! ### Part 6: `Finset`-indexed complex projection DPP wrapper -/

/-- `Finset`-indexed complex projection DPP law associated with `S : Finset ι` and `e : ι → X → ℂ`,
independent of the chosen enumeration of `S`. -/
def complexProjDppLawFinset {X : Type u} [TopologicalSpace X] [MeasurableSpace X]
    {ι : Type*} (μ : Measure X) (S : Finset ι) (e : ι → X → ℂ) :
    Measure (LocallyFiniteMeasure X) :=
  complexProjDppLaw μ
    (fun i : Fin S.card ↦ e ((Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm i).val)

/-- Definitional unfolding of `complexProjDppLawFinset`. -/
theorem complexProjDppLawFinset_def {X : Type u} [TopologicalSpace X] [MeasurableSpace X]
    {ι : Type*} (μ : Measure X) (S : Finset ι) (e : ι → X → ℂ) :
    complexProjDppLawFinset μ S e =
      complexProjDppLaw μ
        (fun i : Fin S.card ↦ e ((Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm i).val) :=
  (rfl)

/-- `complexProjDppLawFinset μ S e` agrees with `complexProjDppLaw μ (fun i ↦ e (ψ i).1)` for any
enumeration `ψ : Fin S.card ≃ S`. -/
theorem complexProjDppLawFinset_eq_of_equiv {X : Type u} [TopologicalSpace X] [MeasurableSpace X]
    {ι : Type*} (μ : Measure X) (S : Finset ι) (e : ι → X → ℂ) (ψ : Fin S.card ≃ S) :
    complexProjDppLawFinset μ S e = complexProjDppLaw μ (fun i : Fin S.card ↦ e (ψ i).val) := by
  let ψ₀ : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let σ : Equiv.Perm (Fin S.card) := ψ₀.trans ψ.symm
  have hcomp : (fun i : Fin S.card ↦ e (ψ₀ i).val) = (fun i : Fin S.card ↦ e (ψ i).val) ∘ σ := by
    ext i; simp [σ]
  rw [complexProjDppLawFinset_def]
  change complexProjDppLaw μ (fun i : Fin S.card ↦ e (ψ₀ i).val) = _
  rw [hcomp, complexProjDppLaw_comp_equiv]

/-- Normalization of `complexProjDppLawFinset` for an `L²(μ)`-orthonormal family on `S`. -/
theorem isProbabilityMeasure_complexProjDppLawFinset
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {ι : Type*} [DecidableEq ι] {μ : Measure X} [SigmaFinite μ] (S : Finset ι) {e : ι → X → ℂ}
    (he_L2 : ∀ i ∈ S, MemLp (e i) 2 μ)
    (hortho : ∀ i ∈ S, ∀ j ∈ S,
      ∫ u, starRingEnd ℂ (e i u) * e j u ∂μ = if i = j then 1 else 0) :
    IsProbabilityMeasure (complexProjDppLawFinset μ S e) := by
  let ψ : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  rw [complexProjDppLawFinset_def]
  exact isProbabilityMeasure_complexProjDppLaw (fun i ↦ he_L2 _ (ψ i).property) fun i j ↦ by
    rw [hortho _ (ψ i).property _ (ψ j).property]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (ψ i).val ≠ (ψ j).val := fun h ↦ hij (ψ.injective (Subtype.ext h))
      simp [hij, hne]

/-- Simplicity and support localization for `complexProjDppLawFinset`. -/
theorem complexProjDppLawFinset_simple_and_supported
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {ι : Type*} {μ : Measure X} (S : Finset ι) {e : ι → X → ℂ} {B : Set X}
    (hB_meas : MeasurableSet B) (he_supp : ∀ i ∈ S, ∀ x, x ∉ B → e i x = 0) :
    complexProjDppLawFinset μ S e
      {η : LocallyFiniteMeasure X |
        (η : Measure X).IsIntegerValued ∧ (∀ x : X, (η : Measure X) {x} ≤ 1) ∧
          (η : Measure X) Bᶜ = 0}ᶜ = 0 := by
  let ψ : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  rw [complexProjDppLawFinset_def]
  exact complexProjDppLaw_simple_and_supported hB_meas fun i x hx ↦ he_supp _ (ψ i).property x hx

/-- Almost everywhere PGF bound for `complexProjDppLawFinset`. -/
theorem ae_abs_pgf_le_complexProjDppLawFinset
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {ι : Type*} {μ : Measure X} (S : Finset ι) {e : ι → X → ℂ} {g : X → ℝ} {C : ℝ}
    (hg_meas : Measurable g) (hg_bdd : ∀ x, |g x| ≤ C)
    (hbdd : Bornology.IsBounded (Function.support g)) :
    ∀ᵐ (η : LocallyFiniteMeasure X) ∂(complexProjDppLawFinset μ S e),
      |∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hbdd).toFinset, (1 - g x)| ≤
        (1 + max C 0) ^ S.card := by
  rw [complexProjDppLawFinset_def]
  exact ae_abs_pgf_le_complexProjDppLaw hg_meas hg_bdd hbdd

/-- Integrability of the PGF functional under `complexProjDppLawFinset`. -/
theorem integrable_pgf_complexProjDppLawFinset
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {ι : Type*} [DecidableEq ι] {μ : Measure X} [SigmaFinite μ] (S : Finset ι) {e : ι → X → ℂ}
    (he_L2 : ∀ i ∈ S, MemLp (e i) 2 μ)
    (hortho : ∀ i ∈ S, ∀ j ∈ S,
      ∫ u, starRingEnd ℂ (e i u) * e j u ∂μ = if i = j then 1 else 0)
    {g : X → ℝ} (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    (hbdd : Bornology.IsBounded (Function.support g)) :
    Integrable
      (fun η : LocallyFiniteMeasure X ↦
        ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hbdd).toFinset, (1 - g x))
      (complexProjDppLawFinset μ S e) := by
  let ψ : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  rw [complexProjDppLawFinset_def]
  exact integrable_pgf_complexProjDppLaw (fun i ↦ he_L2 _ (ψ i).property) (fun i j ↦ by
      rw [hortho _ (ψ i).property _ (ψ j).property]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (ψ i).val ≠ (ψ j).val := fun h ↦ hij (ψ.injective (Subtype.ext h))
        simp [hij, hne])
    hg_meas hg_bdd hbdd

/-- Determinantal PGF formula for `complexProjDppLawFinset`, indexed directly by `S : Finset ι`. -/
theorem integral_pgf_complexProjDppLawFinset
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {ι : Type*} [DecidableEq ι] {μ : Measure X} [SigmaFinite μ] (S : Finset ι) {e : ι → X → ℂ}
    (he_meas : ∀ i ∈ S, Measurable (e i)) (he_L2 : ∀ i ∈ S, MemLp (e i) 2 μ)
    (hortho : ∀ i ∈ S, ∀ j ∈ S,
      ∫ u, starRingEnd ℂ (e i u) * e j u ∂μ = if i = j then 1 else 0)
    {g : X → ℝ} (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    (hbdd : Bornology.IsBounded (Function.support g)) :
    ((∫ η : LocallyFiniteMeasure X,
        ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hbdd).toFinset, (1 - g x)
      ∂(complexProjDppLawFinset μ S e) : ℝ) : ℂ) =
      (1 - Matrix.of fun i j : S ↦
        ∫ u, (g u : ℂ) * starRingEnd ℂ (e i.val u) * e j.val u ∂μ).det := by
  let ψ : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  rw [complexProjDppLawFinset_def,
    integral_pgf_complexProjDppLaw (fun i ↦ he_meas _ (ψ i).property) (fun i ↦ he_L2 _
        (ψ i).property)
      (fun i j ↦ by
        rw [hortho _ (ψ i).property _ (ψ j).property]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : (ψ i).val ≠ (ψ j).val := fun h ↦ hij (ψ.injective (Subtype.ext h))
          simp [hij, hne])
      hg_meas hg_bdd hbdd]
  rw [← Matrix.det_reindex_self ψ]
  congr 1
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : ψ.symm i ≠ ψ.symm j := fun h ↦ hij (ψ.symm.injective h)
    simp [hij, hne]

end PaperLib.ProbabilityTheory
