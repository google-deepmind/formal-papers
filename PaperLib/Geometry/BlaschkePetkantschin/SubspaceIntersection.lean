module

public import PaperLib.Geometry.BlaschkePetkantschin.AffineGrassmannian
public import PaperLib.Geometry.BlaschkePetkantschin.SubspaceDeterminant

import PaperLib.Geometry.BlaschkePetkantschin.TupleBlaschkePetkantschin
import TauCeti.Topology.ContinuousOn.ClosedGraph

/-!
# Transverse Subspace Intersections on Linear and Affine Grassmannians

This module develops transverse subspace intersections on Euclidean linear and affine
Grassmannians (`Grassmannian n p` and `AffineGrassmannian n p`):

1. **Linear-linear intersection (`Grassmannian.interGrassmannian`)**: for `p₁ + p₂ = n + γ` with
   `p₁ ≤ n`, `p₂ ≤ n`, and `γ ≤ n`, openness of the transverse locus `{ (L₁, L₂) | L₁ ⊔ L₂ = ⊤ }`,
   continuity on the open transverse locus via the closed-graph theorem on the compact
   Grassmannian, global Borel measurability, $\mathrm{O}(n)$/$\mathrm{SO}(n)$-equivariance on the
   transverse locus, a.e. transversality under `probMeasure n p₁ hp₁` and `probMeasure n p₂ hp₂`,
   and pushforward to `probMeasure n γ hγ`.
2. **Affine-affine and affine-linear intersections (`AffineGrassmannian.interAffine`,
   `AffineGrassmannian.interLinear`)**: openness of the transverse direction loci, continuity on
   the open transverse locus via the invertible self-adjoint operator
   `B(M₁, M₂) = Π_{M₁ᗮ} + Π_{M₂ᗮ} + Π_{M₁ ⊓ M₂}` (which satisfies `B(M₁, M₂) z = x₁ + x₂` for
   the orthogonal basepoint `z` of `E₁ ∩ E₂`), global Borel measurability, rigid-motion and
   translation equivariance on the transverse locus, and almost-everywhere transversality under any
   Borel measure paired with `Grassmannian.probMeasure` or `AffineGrassmannian.measure`.

## Main declarations

- `EuclideanSpace.Grassmannian.isOpen_transverse`,
  `EuclideanSpace.Grassmannian.interGrassmannian`,
  `EuclideanSpace.Grassmannian.interGrassmannian_def`,
  `EuclideanSpace.Grassmannian.toSubmodule_interGrassmannian_of_sup_eq_top`,
  `EuclideanSpace.Grassmannian.continuousOn_interGrassmannian`,
  `EuclideanSpace.Grassmannian.measurable_interGrassmannian`,
  `EuclideanSpace.Grassmannian.orthAct_interGrassmannian_of_sup_eq_top`,
  `EuclideanSpace.Grassmannian.rotAct_interGrassmannian_of_sup_eq_top`,
  `EuclideanSpace.Grassmannian.ae_transverse_probMeasure`,
  `EuclideanSpace.Grassmannian.ae_transverse_prod_probMeasure`,
  `EuclideanSpace.Grassmannian.map_prod_interGrassmannian`
- `EuclideanSpace.AffineGrassmannian.isOpen_transverseAffine`,
  `EuclideanSpace.AffineGrassmannian.isOpen_transverseLinear`,
  `EuclideanSpace.AffineGrassmannian.interAffine`,
  `EuclideanSpace.AffineGrassmannian.interAffine_def`,
  `EuclideanSpace.AffineGrassmannian.coe_interAffine_of_sup_eq_top`,
  `EuclideanSpace.AffineGrassmannian.directionGrassmannian_interAffine_of_sup_eq_top`,
  `EuclideanSpace.AffineGrassmannian.interLinear`,
  `EuclideanSpace.AffineGrassmannian.interLinear_def`,
  `EuclideanSpace.AffineGrassmannian.coe_interLinear_of_sup_eq_top`,
  `EuclideanSpace.AffineGrassmannian.directionGrassmannian_interLinear_of_sup_eq_top`,
  `EuclideanSpace.AffineGrassmannian.continuousOn_interAffine`,
  `EuclideanSpace.AffineGrassmannian.measurable_interAffine`,
  `EuclideanSpace.AffineGrassmannian.continuousOn_interLinear`,
  `EuclideanSpace.AffineGrassmannian.measurable_interLinear`,
  `EuclideanSpace.AffineGrassmannian.orthAct_interAffine_of_sup_eq_top`,
  `EuclideanSpace.AffineGrassmannian.rotAct_interAffine_of_sup_eq_top`,
  `EuclideanSpace.AffineGrassmannian.vadd_interAffine_of_sup_eq_top`,
  `EuclideanSpace.AffineGrassmannian.orthAct_interLinear_of_sup_eq_top`,
  `EuclideanSpace.AffineGrassmannian.rotAct_interLinear_of_sup_eq_top`,
  `EuclideanSpace.AffineGrassmannian.ae_transverse_prod_probMeasure`,
  `EuclideanSpace.AffineGrassmannian.ae_transverse_measure_prod`

## References

* Emil Dare, Markus Kiderlen, Christoph Thäle, *A Blaschke–Petkantschin formula for linear and
  affine subspaces with application to intersection probabilities*, arXiv:2404.14253 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Module Topology MeasureTheory Set Metric
open scoped InnerProductSpace ENNReal Matrix Pointwise ProbabilityTheory

namespace EuclideanSpace

section Helpers

private lemma finrank_inf_eq_of_sup_eq_top {n p₁ p₂ γ : ℕ} (hsum : p₁ + p₂ = n + γ)
    {M₁ M₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hM₁ : Module.finrank ℝ M₁ = p₁)
    (hM₂ : Module.finrank ℝ M₂ = p₂) (hsup : M₁ ⊔ M₂ = ⊤) :
    Module.finrank ℝ (M₁ ⊓ M₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) = γ := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq M₁ M₂
  rw [hsup, finrank_top, finrank_euclideanSpace_fin, hM₁, hM₂] at h
  omega

private lemma starProjection_comp_eq_self_iff_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (A B : Submodule ℝ V) :
    B.starProjection.comp A.starProjection = A.starProjection ↔ A ≤ B := by
  constructor
  · intro h x hx
    have hx' : B.starProjection (A.starProjection x) = A.starProjection x :=
      DFunLike.congr_fun h x
    rw [Submodule.starProjection_eq_self_iff.mpr hx] at hx'
    exact Submodule.starProjection_eq_self_iff.mp hx'
  · intro h
    ext x
    simp only [ContinuousLinearMap.comp_apply]
    exact Submodule.starProjection_eq_self_iff.mpr (h (Submodule.starProjection_apply_mem A x))

private lemma exists_inter_nonempty_of_sup_eq_top {V : Type*} [AddCommGroup V] [Module ℝ V]
    {E₁ E₂ : AffineSubspace ℝ V} (hE₁ : (E₁ : Set V).Nonempty) (hE₂ : (E₂ : Set V).Nonempty)
    (hsup : E₁.direction ⊔ E₂.direction = ⊤) :
    ((E₁ : Set V) ∩ (E₂ : Set V)).Nonempty := by
  obtain ⟨x₁, hx₁⟩ := hE₁
  obtain ⟨x₂, hx₂⟩ := hE₂
  have hmem : x₂ - x₁ ∈ E₁.direction ⊔ E₂.direction := hsup ▸ Submodule.mem_top
  rw [Submodule.mem_sup] at hmem
  obtain ⟨u₁, hu₁, u₂, hu₂, hu_eq⟩ := hmem
  refine ⟨u₁ +ᵥ x₁, AffineSubspace.vadd_mem_of_mem_direction hu₁ hx₁, ?_⟩
  have heq : u₁ +ᵥ x₁ = (-u₂) +ᵥ x₂ := by
    change u₁ + x₁ = -u₂ + x₂
    calc u₁ + x₁ = (u₁ + u₂ + x₁) - u₂ := by abel
      _ = ((x₂ - x₁) + x₁) - u₂ := by rw [hu_eq]
      _ = -u₂ + x₂ := by abel
  rw [heq]
  exact AffineSubspace.vadd_mem_of_mem_direction (E₂.direction.neg_mem hu₂) hx₂

private lemma measurable_of_continuousOn_of_eq_on_open {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSpace Y] [BorelSpace Y] {f : X → Y} {U : Set X} (hU : IsOpen U)
    (hf : ContinuousOn f U) {c : Y} (hc : ∀ x ∉ U, f x = c) : Measurable f := by
  classical
  refine fun s hs ↦ ?_
  have hU_meas : MeasurableSet U := hU.measurableSet
  have hpre_U : f ⁻¹' s ∩ U = Subtype.val '' ((U.domRestrict f) ⁻¹' s) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Subtype.exists,
      Set.domRestrict_apply, exists_and_right, exists_eq_right]
    tauto
  have hcont_res : Continuous (U.domRestrict f) := continuousOn_iff_continuous_domRestrict.mp hf
  have h1 : MeasurableSet (f ⁻¹' s ∩ U) := by
    rw [hpre_U]
    exact hU_meas.subtype_image (hcont_res.measurable hs)
  have h2 : MeasurableSet (f ⁻¹' s ∩ Uᶜ) := by
    by_cases hcs : c ∈ s
    · have heq : f ⁻¹' s ∩ Uᶜ = Uᶜ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, and_iff_right_iff_imp]
        intro hx
        rw [hc x hx]
        exact hcs
      rw [heq]
      exact hU_meas.compl
    · have heq : f ⁻¹' s ∩ Uᶜ = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hx hxn
        rw [hc x hxn] at hx
        exact hcs hx
      rw [heq]
      exact MeasurableSet.empty
  rw [← Set.inter_union_compl (f ⁻¹' s) U]
  exact h1.union h2

private lemma transvOperator_injective {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (M₁ M₂ : Submodule ℝ V) :
    Function.Injective (M₁ᗮ.starProjection + M₂ᗮ.starProjection + (M₁ ⊓ M₂).starProjection) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  change M₁ᗮ.starProjection v + M₂ᗮ.starProjection v + (M₁ ⊓ M₂).starProjection v = 0 at hv
  have hnorm_sq : ‖M₁ᗮ.starProjection v‖ ^ 2 + ‖M₂ᗮ.starProjection v‖ ^ 2 +
      ‖(M₁ ⊓ M₂).starProjection v‖ ^ 2 = 0 := by
    have h1' : ⟪M₁ᗮ.starProjection v, v⟫_ℝ = ‖M₁ᗮ.starProjection v‖ ^ 2 := by
      have h0 : ⟪v - M₁ᗮ.starProjection v, M₁ᗮ.starProjection v⟫_ℝ = 0 :=
        Submodule.starProjection_inner_eq_zero v (M₁ᗮ.starProjection v)
          (Submodule.starProjection_apply_mem M₁ᗮ v)
      rw [inner_sub_left, sub_eq_zero, real_inner_comm] at h0
      rw [h0, real_inner_self_eq_norm_sq]
    have h2' : ⟪M₂ᗮ.starProjection v, v⟫_ℝ = ‖M₂ᗮ.starProjection v‖ ^ 2 := by
      have h0 : ⟪v - M₂ᗮ.starProjection v, M₂ᗮ.starProjection v⟫_ℝ = 0 :=
        Submodule.starProjection_inner_eq_zero v (M₂ᗮ.starProjection v)
          (Submodule.starProjection_apply_mem M₂ᗮ v)
      rw [inner_sub_left, sub_eq_zero, real_inner_comm] at h0
      rw [h0, real_inner_self_eq_norm_sq]
    have h3' : ⟪(M₁ ⊓ M₂).starProjection v, v⟫_ℝ = ‖(M₁ ⊓ M₂).starProjection v‖ ^ 2 := by
      have h0 : ⟪v - (M₁ ⊓ M₂).starProjection v, (M₁ ⊓ M₂).starProjection v⟫_ℝ = 0 :=
        Submodule.starProjection_inner_eq_zero v ((M₁ ⊓ M₂).starProjection v)
          (Submodule.starProjection_apply_mem (M₁ ⊓ M₂) v)
      rw [inner_sub_left, sub_eq_zero, real_inner_comm] at h0
      rw [h0, real_inner_self_eq_norm_sq]
    have hsum_inner :
        ⟪M₁ᗮ.starProjection v + M₂ᗮ.starProjection v + (M₁ ⊓ M₂).starProjection v, v⟫_ℝ = 0 := by
      rw [hv, inner_zero_left]
    rw [inner_add_left, inner_add_left, h1', h2', h3'] at hsum_inner
    exact hsum_inner
  have h1z : M₁ᗮ.starProjection v = 0 := by
    rw [← norm_eq_zero]
    nlinarith [sq_nonneg ‖M₁ᗮ.starProjection v‖, sq_nonneg ‖M₂ᗮ.starProjection v‖,
      sq_nonneg ‖(M₁ ⊓ M₂).starProjection v‖]
  have h2z : M₂ᗮ.starProjection v = 0 := by
    rw [← norm_eq_zero]
    nlinarith [sq_nonneg ‖M₁ᗮ.starProjection v‖, sq_nonneg ‖M₂ᗮ.starProjection v‖,
      sq_nonneg ‖(M₁ ⊓ M₂).starProjection v‖]
  have h3z : (M₁ ⊓ M₂).starProjection v = 0 := by
    rw [← norm_eq_zero]
    nlinarith [sq_nonneg ‖M₁ᗮ.starProjection v‖, sq_nonneg ‖M₂ᗮ.starProjection v‖,
      sq_nonneg ‖(M₁ ⊓ M₂).starProjection v‖]
  have hv1 : v ∈ M₁ := by
    rw [← Submodule.orthogonal_orthogonal M₁]
    exact (Submodule.starProjection_apply_eq_zero_iff (K := M₁ᗮ)).mp h1z
  have hv2 : v ∈ M₂ := by
    rw [← Submodule.orthogonal_orthogonal M₂]
    exact (Submodule.starProjection_apply_eq_zero_iff (K := M₂ᗮ)).mp h2z
  have hv3 : v ∈ (M₁ ⊓ M₂)ᗮ :=
    (Submodule.starProjection_apply_eq_zero_iff (K := M₁ ⊓ M₂)).mp h3z
  have hv12 : v ∈ M₁ ⊓ M₂ := ⟨hv1, hv2⟩
  have hself : ⟪v, v⟫_ℝ = 0 := (Submodule.mem_orthogonal _ v).mp hv3 v hv12
  exact inner_self_eq_zero.mp hself

end Helpers

/-! ### 1. Linear-Linear Subspace Intersection -/

namespace Grassmannian

section LinearIntersection

/-- For `L : Grassmannian n p`, `M : Grassmannian n q`, transversality `L ⊔ M = ⊤` is open in
`Grassmannian n p × Grassmannian n q` whenever `n ≤ p + q`. -/
theorem isOpen_transverse (n p q : ℕ) (hpq : n ≤ p + q) :
    IsOpen {x : Grassmannian n p × Grassmannian n q | x.1.toSubmodule ⊔ x.2.toSubmodule = ⊤} := by
  have heq : {x : Grassmannian n p × Grassmannian n q | x.1.toSubmodule ⊔ x.2.toSubmodule = ⊤} =
      {x : Grassmannian n p × Grassmannian n q |
        0 < subspaceDet x.1.toSubmodule x.2.toSubmodule} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) ≤
        Module.finrank ℝ x.1.toSubmodule + Module.finrank ℝ x.2.toSubmodule := by
      rw [finrank_euclideanSpace_fin, x.1.finrank_eq, x.2.finrank_eq]
      exact hpq
    rw [subspaceDet_pos_iff_of_ge hdim, codisjoint_iff]
  rw [heq]
  exact isOpen_lt continuous_const (continuous_subspaceDet_grassmannian n p q)

/-- Totalized transverse intersection map `(L₁, L₂) ↦ L₁ ⊓ L₂` on
`Grassmannian n p₁ × Grassmannian n p₂`, returning `stdCoord n γ hγ` outside the locus
`finrank (L₁ ⊓ L₂) = γ`. -/
def interGrassmannian {n p₁ p₂ γ : ℕ} (hγ : γ ≤ n) (L₁ : Grassmannian n p₁)
    (L₂ : Grassmannian n p₂) : Grassmannian n γ :=
  let _ := Classical.propDecidable
  if h : Module.finrank ℝ (L₁.toSubmodule ⊓ L₂.toSubmodule :
      Submodule ℝ (EuclideanSpace ℝ (Fin n))) = γ then
    ⟨L₁.toSubmodule ⊓ L₂.toSubmodule, h⟩
  else stdCoord n γ hγ

/-- Definitional unfolding of `Grassmannian.interGrassmannian`. -/
theorem interGrassmannian_def {n p₁ p₂ γ : ℕ} (hγ : γ ≤ n) (L₁ : Grassmannian n p₁)
    (L₂ : Grassmannian n p₂) :
    interGrassmannian hγ L₁ L₂ =
      let _ := Classical.propDecidable
      if h : Module.finrank ℝ (L₁.toSubmodule ⊓ L₂.toSubmodule :
          Submodule ℝ (EuclideanSpace ℝ (Fin n))) = γ then
        ⟨L₁.toSubmodule ⊓ L₂.toSubmodule, h⟩
      else stdCoord n γ hγ := by
  rfl

/-- Underlying submodule of `interGrassmannian hγ L₁ L₂` when `finrank (L₁ ⊓ L₂) = γ`. -/
@[simp] theorem toSubmodule_interGrassmannian_of_finrank_eq {n p₁ p₂ γ : ℕ} (hγ : γ ≤ n)
    {L₁ : Grassmannian n p₁} {L₂ : Grassmannian n p₂}
    (h : Module.finrank ℝ (L₁.toSubmodule ⊓ L₂.toSubmodule :
      Submodule ℝ (EuclideanSpace ℝ (Fin n))) = γ) :
    (interGrassmannian hγ L₁ L₂).toSubmodule = L₁.toSubmodule ⊓ L₂.toSubmodule := by
  rw [interGrassmannian_def]
  change (let _ := Classical.propDecidable
    if h' : Module.finrank ℝ (L₁.toSubmodule ⊓ L₂.toSubmodule :
        Submodule ℝ (EuclideanSpace ℝ (Fin n))) = γ then
      (⟨L₁.toSubmodule ⊓ L₂.toSubmodule, h'⟩ : Grassmannian n γ)
    else stdCoord n γ hγ).toSubmodule = L₁.toSubmodule ⊓ L₂.toSubmodule
  rw [dite_eq_left h]

/-- Underlying submodule of `interGrassmannian hγ L₁ L₂` on the transverse locus
`L₁.toSubmodule ⊔ L₂.toSubmodule = ⊤`. -/
@[simp, grind =] theorem toSubmodule_interGrassmannian_of_sup_eq_top {n p₁ p₂ γ : ℕ}
    (hγ : γ ≤ n) (hsum : p₁ + p₂ = n + γ) {L₁ : Grassmannian n p₁} {L₂ : Grassmannian n p₂}
    (hsup : L₁.toSubmodule ⊔ L₂.toSubmodule = ⊤) :
    (interGrassmannian hγ L₁ L₂).toSubmodule = L₁.toSubmodule ⊓ L₂.toSubmodule :=
  toSubmodule_interGrassmannian_of_finrank_eq hγ
    (finrank_inf_eq_of_sup_eq_top hsum L₁.finrank_eq L₂.finrank_eq hsup)

/-- Outside `finrank (L₁ ⊓ L₂) = γ`, `interGrassmannian` returns `stdCoord n γ hγ`. -/
theorem interGrassmannian_of_finrank_ne {n p₁ p₂ γ : ℕ} (hγ : γ ≤ n) {L₁ : Grassmannian n p₁}
    {L₂ : Grassmannian n p₂}
    (h : Module.finrank ℝ (L₁.toSubmodule ⊓ L₂.toSubmodule :
      Submodule ℝ (EuclideanSpace ℝ (Fin n))) ≠ γ) :
    interGrassmannian hγ L₁ L₂ = stdCoord n γ hγ := by
  rw [interGrassmannian_def]
  exact dite_eq_right h

/-- Continuity of `Function.uncurry (interGrassmannian hγ)` on the open transverse locus
`{ (L₁, L₂) | L₁.toSubmodule ⊔ L₂.toSubmodule = ⊤ }`. -/
theorem continuousOn_interGrassmannian {n p₁ p₂ γ : ℕ} (hγ : γ ≤ n) (hsum : p₁ + p₂ = n + γ) :
    ContinuousOn (Function.uncurry (interGrassmannian (p₁ := p₁) (p₂ := p₂) hγ))
      {x : Grassmannian n p₁ × Grassmannian n p₂ | x.1.toSubmodule ⊔ x.2.toSubmodule = ⊤} := by
  let U : Set (Grassmannian n p₁ × Grassmannian n p₂) :=
    {x | x.1.toSubmodule ⊔ x.2.toSubmodule = ⊤}
  let f : Grassmannian n p₁ × Grassmannian n p₂ → Grassmannian n γ :=
    Function.uncurry (interGrassmannian hγ)
  let S : Set ((Grassmannian n p₁ × Grassmannian n p₂) × Grassmannian n γ) :=
    {p | p.1.1.starProjection.comp p.2.starProjection = p.2.starProjection} ∩
      {p | p.1.2.starProjection.comp p.2.starProjection = p.2.starProjection}
  have hS_closed : IsClosed S := by
    refine IsClosed.inter (isClosed_eq ?_ ?_) (isClosed_eq ?_ ?_)
    · exact ((continuous_starProjection n p₁).comp (continuous_fst.comp continuous_fst)).clm_comp
        ((continuous_starProjection n γ).comp continuous_snd)
    · exact (continuous_starProjection n γ).comp continuous_snd
    · exact ((continuous_starProjection n p₂).comp (continuous_snd.comp continuous_fst)).clm_comp
        ((continuous_starProjection n γ).comp continuous_snd)
    · exact (continuous_starProjection n γ).comp continuous_snd
  have heq : U.graphOn f = S ∩ (U ×ˢ Set.univ) := by
    ext ⟨⟨L₁, L₂⟩, K⟩
    simp only [Set.mem_graphOn, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, S]
    constructor
    · rintro ⟨hU, rfl⟩
      have hsub : (f (L₁, L₂)).toSubmodule = L₁.toSubmodule ⊓ L₂.toSubmodule :=
        toSubmodule_interGrassmannian_of_sup_eq_top hγ hsum hU
      refine ⟨⟨?_, ?_⟩, hU⟩
      · change L₁.starProjection.comp (f (L₁, L₂)).starProjection = (f (L₁, L₂)).starProjection
        rw [starProjection_def, starProjection_def, starProjection_comp_eq_self_iff_le, hsub]
        exact inf_le_left
      · change L₂.starProjection.comp (f (L₁, L₂)).starProjection = (f (L₁, L₂)).starProjection
        rw [starProjection_def, starProjection_def, starProjection_comp_eq_self_iff_le, hsub]
        exact inf_le_right
    · rintro ⟨⟨h1, h2⟩, hU⟩
      refine ⟨hU, ?_⟩
      change L₁.starProjection.comp K.starProjection = K.starProjection at h1
      change L₂.starProjection.comp K.starProjection = K.starProjection at h2
      rw [starProjection_def, starProjection_def, starProjection_comp_eq_self_iff_le] at h1 h2
      have hK_le : K.toSubmodule ≤ L₁.toSubmodule ⊓ L₂.toSubmodule := le_inf h1 h2
      have hdim_inf : Module.finrank ℝ (L₁.toSubmodule ⊓ L₂.toSubmodule :
          Submodule ℝ (EuclideanSpace ℝ (Fin n))) = γ :=
        finrank_inf_eq_of_sup_eq_top hsum L₁.finrank_eq L₂.finrank_eq hU
      have hK_eq : K.toSubmodule = L₁.toSubmodule ⊓ L₂.toSubmodule :=
        Submodule.eq_of_le_of_finrank_eq hK_le (K.finrank_eq.trans hdim_inf.symm)
      apply Grassmannian.ext
      change (interGrassmannian hγ L₁ L₂).toSubmodule = K.toSubmodule
      rw [toSubmodule_interGrassmannian_of_sup_eq_top hγ hsum hU, hK_eq]
  have hsub_cont : Continuous (U.domRestrict f) := by
    have : IsClosed ((U.domRestrict f).graph) := by
      have hpre : (U.domRestrict f).graph =
          Prod.map (Subtype.val : U → Grassmannian n p₁ × Grassmannian n p₂) id ⁻¹' S := by
        ext ⟨⟨x, hxU⟩, K⟩
        simp only [Function.graph, Set.mem_preimage, Prod.map, id, Set.mem_ofPred_eq,
          Set.domRestrict_apply]
        constructor
        · intro hK
          have hmem : (x, K) ∈ U.graphOn f := Set.mem_graphOn.mpr ⟨hxU, hK⟩
          rw [heq] at hmem
          exact hmem.1
        · intro hS
          have hmem : (x, K) ∈ S ∩ (U ×ˢ Set.univ) := ⟨hS, hxU, trivial⟩
          rw [← heq] at hmem
          exact (Set.mem_graphOn.mp hmem).2
      rw [hpre]
      exact hS_closed.preimage (continuous_subtypeVal.prodMap continuous_id)
    exact continuous_of_isClosed_graph this
  exact continuousOn_iff_continuous_domRestrict.mpr hsub_cont

/-- Global Borel measurability of `Function.uncurry (interGrassmannian hγ)` on
`Grassmannian n p₁ × Grassmannian n p₂`. -/
theorem measurable_interGrassmannian {n p₁ p₂ γ : ℕ} (hγ : γ ≤ n) (hsum : p₁ + p₂ = n + γ) :
    Measurable (Function.uncurry (interGrassmannian (p₁ := p₁) (p₂ := p₂) hγ)) := by
  let U : Set (Grassmannian n p₁ × Grassmannian n p₂) :=
    {x | Module.finrank ℝ (x.1.toSubmodule ⊓ x.2.toSubmodule :
      Submodule ℝ (EuclideanSpace ℝ (Fin n))) = γ}
  have hU_eq : U = {x : Grassmannian n p₁ × Grassmannian n p₂ |
      x.1.toSubmodule ⊔ x.2.toSubmodule = ⊤} := by
    ext ⟨L₁, L₂⟩
    simp only [Set.mem_ofPred_eq, U]
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq L₁.toSubmodule L₂.toSubmodule
    rw [L₁.finrank_eq, L₂.finrank_eq] at hdim
    constructor
    · intro h
      have htop : Module.finrank ℝ (L₁.toSubmodule ⊔ L₂.toSubmodule :
          Submodule ℝ (EuclideanSpace ℝ (Fin n))) =
          Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
        rw [finrank_euclideanSpace_fin]; omega
      exact Submodule.eq_top_of_finrank_eq htop
    · intro hsup
      exact finrank_inf_eq_of_sup_eq_top hsum L₁.finrank_eq L₂.finrank_eq hsup
  refine measurable_of_continuousOn_of_eq_on_open (isOpen_transverse n p₁ p₂ (by omega))
    (continuousOn_interGrassmannian hγ hsum) (c := stdCoord n γ hγ) fun x hx ↦ ?_
  have hnx : x ∉ U := by rwa [hU_eq]
  exact interGrassmannian_of_finrank_ne hγ hnx

/-- $\mathrm{O}(n)$-equivariance of `interGrassmannian` on the locus `finrank (L₁ ⊓ L₂) = γ`. -/
theorem orthAct_interGrassmannian_of_finrank_eq {n p₁ p₂ γ : ℕ} (hγ : γ ≤ n)
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) {L₁ : Grassmannian n p₁} {L₂ : Grassmannian n p₂}
    (h : Module.finrank ℝ (L₁.toSubmodule ⊓ L₂.toSubmodule :
      Submodule ℝ (EuclideanSpace ℝ (Fin n))) = γ) :
    orthAct Q (interGrassmannian hγ L₁ L₂) =
      interGrassmannian hγ (orthAct Q L₁) (orthAct Q L₂) := by
  let U := (MeasureTheory.orthToLinearIsometryEquiv Q).toLinearEquiv
  have hmap : (orthAct Q L₁).toSubmodule ⊓ (orthAct Q L₂).toSubmodule =
      (L₁.toSubmodule ⊓ L₂.toSubmodule).map U.toLinearMap := by
    rw [toSubmodule_orthAct, toSubmodule_orthAct]
    exact (Submodule.map_inf U.toLinearMap U.injective).symm
  have hdimQ : Module.finrank ℝ ((orthAct Q L₁).toSubmodule ⊓ (orthAct Q L₂).toSubmodule :
      Submodule ℝ (EuclideanSpace ℝ (Fin n))) = γ := by
    rw [hmap, LinearEquiv.finrank_map_eq U, h]
  apply Grassmannian.ext
  rw [toSubmodule_orthAct, toSubmodule_interGrassmannian_of_finrank_eq hγ h,
    toSubmodule_interGrassmannian_of_finrank_eq hγ hdimQ, hmap]

/-- $\mathrm{O}(n)$-equivariance of `interGrassmannian` on the transverse locus
`L₁ ⊔ L₂ = ⊤`. -/
theorem orthAct_interGrassmannian_of_sup_eq_top {n p₁ p₂ γ : ℕ} (hγ : γ ≤ n)
    (hsum : p₁ + p₂ = n + γ) (Q : Matrix.orthogonalGroup (Fin n) ℝ) {L₁ : Grassmannian n p₁}
    {L₂ : Grassmannian n p₂} (hsup : L₁.toSubmodule ⊔ L₂.toSubmodule = ⊤) :
    orthAct Q (interGrassmannian hγ L₁ L₂) =
      interGrassmannian hγ (orthAct Q L₁) (orthAct Q L₂) :=
  orthAct_interGrassmannian_of_finrank_eq hγ Q
    (finrank_inf_eq_of_sup_eq_top hsum L₁.finrank_eq L₂.finrank_eq hsup)

/-- $\mathrm{SO}(n)$-equivariance of `interGrassmannian` on the transverse locus
`L₁ ⊔ L₂ = ⊤`. -/
theorem rotAct_interGrassmannian_of_sup_eq_top {n p₁ p₂ γ : ℕ} (hγ : γ ≤ n)
    (hsum : p₁ + p₂ = n + γ) (g : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {L₁ : Grassmannian n p₁} {L₂ : Grassmannian n p₂}
    (hsup : L₁.toSubmodule ⊔ L₂.toSubmodule = ⊤) :
    rotAct g (interGrassmannian hγ L₁ L₂) = interGrassmannian hγ (rotAct g L₁) (rotAct g L₂) := by
  rw [rotAct_def, rotAct_def, rotAct_def]
  exact orthAct_interGrassmannian_of_sup_eq_top hγ hsum _ hsup

private lemma ae_disjoint_probMeasure_of_le_one {n r : ℕ} (hr : r < n)
    (F : Grassmannian n r) :
    ∀ᵐ L : Grassmannian n 1 ∂probMeasure n 1 (by omega),
      Disjoint F.toSubmodule L.toSubmodule := by
  have hn1 : 1 ≤ n := by omega
  let S : Set (Grassmannian n 1) := {L | ¬ Disjoint F.toSubmodule L.toSubmodule}
  have hS_closed : IsClosed S := by
    have heq : S = {L : Grassmannian n 1 | subspaceDet F.toSubmodule L.toSubmodule = 0} := by
      ext L
      simp only [S, Set.mem_ofPred_eq]
      have hdim : Module.finrank ℝ F.toSubmodule + Module.finrank ℝ L.toSubmodule ≤
          Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
        rw [finrank_euclideanSpace_fin, F.finrank_eq, L.finrank_eq]; omega
      exact ⟨fun h ↦ by
        contrapose! h
        exact (subspaceDet_pos_iff_of_le hdim).mp
          (lt_of_le_of_ne (subspaceDet_nonneg _ _) h.symm),
        fun h ↦ by
          rw [← subspaceDet_pos_iff_of_le hdim, h]
          exact lt_irrefl 0⟩
    rw [heq]
    exact isClosed_eq
      ((continuous_subspaceDet_grassmannian n r 1).comp (continuous_const.prodMk continuous_id))
      continuous_const
  have hS_meas : MeasurableSet S := hS_closed.measurableSet
  let A : Set (EuclideanSpace ℝ (Fin n)) := (F.toSubmodule : Set (EuclideanSpace ℝ (Fin n)))
  have hA_zero : (volume : Measure (EuclideanSpace ℝ (Fin n))) A = 0 :=
    MeasureTheory.Measure.addHaar_submodule volume F.toSubmodule (fun htop ↦ by
      have hfr := congrArg (fun M : Submodule ℝ (EuclideanSpace ℝ (Fin n)) ↦
        Module.finrank ℝ M) htop
      rw [F.finrank_eq, finrank_top, finrank_euclideanSpace_fin] at hfr
      omega)
  let h : (Fin 1 → EuclideanSpace ℝ (Fin n)) → ℝ≥0∞ :=
    ({x : Fin 1 → EuclideanSpace ℝ (Fin n) | x 0 ∈ A}).indicator 1
  have hA_meas : MeasurableSet A := F.toSubmodule.isClosed_of_finiteDimensional.measurableSet
  have hm_h : Measurable h :=
    measurable_const.indicator ((measurable_pi_apply (0 : Fin 1)) hA_meas)
  have hbp := lintegral_tuple_blaschke_petkantschin hn1 (le_refl 1) hn1 hm_h
  have hL_zero : ∫⁻ x : Fin 1 → EuclideanSpace ℝ (Fin n), h x ∂volume = 0 := by
    have hmp1 := MeasureTheory.volume_preserving_funUnique (Fin 1) (EuclideanSpace ℝ (Fin n))
    let f1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := A.indicator (fun _ ↦ (1 : ℝ≥0∞))
    have hf1 : Measurable f1 := measurable_const.indicator hA_meas
    have h1 : ∫⁻ x : Fin 1 → EuclideanSpace ℝ (Fin n), h x ∂volume =
        ∫⁻ x : Fin 1 → EuclideanSpace ℝ (Fin n),
          f1 (MeasurableEquiv.funUnique (Fin 1) (EuclideanSpace ℝ (Fin n)) x) ∂volume := by
      refine lintegral_congr fun x ↦ ?_
      change ({y : Fin 1 → EuclideanSpace ℝ (Fin n) | y 0 ∈ A}).indicator 1 x =
        A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x 0)
      by_cases hx : x 0 ∈ A
      · have hx' : x ∈ {y : Fin 1 → EuclideanSpace ℝ (Fin n) | y 0 ∈ A} := hx
        rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx, Pi.one_apply]
      · have hx' : x ∉ {y : Fin 1 → EuclideanSpace ℝ (Fin n) | y 0 ∈ A} := hx
        rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]
    have h2 : ∫⁻ x : Fin 1 → EuclideanSpace ℝ (Fin n),
          f1 (MeasurableEquiv.funUnique (Fin 1) (EuclideanSpace ℝ (Fin n)) x) ∂volume =
        ∫⁻ v : EuclideanSpace ℝ (Fin n), f1 v ∂volume :=
      hmp1.lintegral_comp_emb
        (MeasurableEquiv.funUnique (Fin 1) (EuclideanSpace ℝ (Fin n))).measurableEmbedding f1
    rw [h1, h2]
    change ∫⁻ v : EuclideanSpace ℝ (Fin n), A.indicator 1 v ∂volume = 0
    rw [lintegral_indicator_one hA_meas]
    exact hA_zero
  rw [hL_zero, eq_comm, mul_eq_zero] at hbp
  have hbp_pos : ENNReal.ofReal (bpSphereConst n 1) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (bpSphereConst_pos n 1)).ne'
  have hinner_zero : ∫⁻ K : Grassmannian n 1,
      (∫⁻ y : Fin 1 → K.toSubmodule,
        h (fun i ↦ (y i).val) * ENNReal.ofReal (tupleGramVol y ^ (n - 1)) ∂volume)
      ∂probMeasure n 1 hn1 = 0 := hbp.resolve_left hbp_pos
  have hmeas_int : Measurable fun K : Grassmannian n 1 ↦
      ∫⁻ y : Fin 1 → K.toSubmodule,
        h (fun i ↦ (y i).val) * ENNReal.ofReal (tupleGramVol y ^ (n - 1)) ∂volume := by
    have hm1 : Measurable fun x : Fin 1 → EuclideanSpace ℝ (Fin n) ↦
        h x * ENNReal.ofReal (tupleGramVol x ^ (n - 1)) :=
      hm_h.mul ((measurable_tupleGramVol.pow_const _).ennreal_ofReal)
    simpa only [tupleGramVol_coe_submodule] using
      measurable_lintegral_grassmannian_slice (n := n) (q := 1) (m := 1) hn1 hm1
  have hae_K : ∀ᵐ K : Grassmannian n 1 ∂probMeasure n 1 hn1,
      ∫⁻ y : Fin 1 → K.toSubmodule,
        h (fun i ↦ (y i).val) * ENNReal.ofReal (tupleGramVol y ^ (n - 1)) ∂volume = 0 :=
    (lintegral_eq_zero_iff hmeas_int).mp hinner_zero
  filter_upwards [hae_K] with K hK
  by_contra hnot
  have hK_le : K.toSubmodule ≤ F.toSubmodule := by
    have hinf : (F.toSubmodule ⊓ K.toSubmodule : Submodule ℝ (EuclideanSpace ℝ (Fin n))) ≠ ⊥ := by
      rwa [disjoint_iff] at hnot
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
    have hK_eq : K.toSubmodule = ℝ ∙ v := by
      refine (Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem v K.toSubmodule).mpr hv.2) ?_).symm
      rw [finrank_span_singleton hv0, K.finrank_eq]
    rw [hK_eq, Submodule.span_singleton_le_iff_mem]
    exact hv.1
  have hpos_int : 0 < ∫⁻ y : Fin 1 → K.toSubmodule,
      h (fun i ↦ (y i).val) * ENNReal.ofReal (tupleGramVol y ^ (n - 1)) ∂volume := by
    have hcongr : (fun y : Fin 1 → K.toSubmodule ↦
        h (fun i ↦ (y i).val) * ENNReal.ofReal (tupleGramVol y ^ (n - 1))) =
        fun y : Fin 1 → K.toSubmodule ↦ ENNReal.ofReal (‖y 0‖ ^ (n - 1)) := by
      funext y
      have hy0 : (y 0).val ∈ A := hK_le (y 0).property
      have h1 : h (fun i ↦ (y i).val) = 1 := by
        change ({x : Fin 1 → EuclideanSpace ℝ (Fin n) | x 0 ∈ A}).indicator 1
          (fun i ↦ (y i).val) = 1
        have hmem : (fun i : Fin 1 ↦ (y i).val) ∈ {x : Fin 1 →
            EuclideanSpace ℝ (Fin n) | x 0 ∈ A} :=
          hy0
        rw [Set.indicator_of_mem hmem, Pi.one_apply]
      rw [h1, one_mul, tupleGramVol_one]
    rw [hcongr]
    have hmpK := MeasureTheory.volume_preserving_funUnique (Fin 1) K.toSubmodule
    have hnormK : ∫⁻ y : Fin 1 → K.toSubmodule, ENNReal.ofReal (‖y 0‖ ^ (n - 1)) ∂volume =
        ∫⁻ x : K.toSubmodule, ENNReal.ofReal (‖x‖ ^ (n - 1)) ∂volume := by
      have hmK : Measurable fun x : K.toSubmodule ↦ ENNReal.ofReal (‖x‖ ^ (n - 1)) :=
        (continuous_norm.measurable.pow_const _).ennreal_ofReal
      rw [← hmpK.map_eq,
        lintegral_map hmK (MeasurableEquiv.funUnique (Fin 1) K.toSubmodule).measurable]
      rfl
    rw [hnormK]
    let eK : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] K.toSubmodule :=
      ((stdOrthonormalBasis ℝ K.toSubmodule).reindex (finCongr K.finrank_eq)).repr.symm
    have heK : ∫⁻ x : K.toSubmodule, ENNReal.ofReal (‖x‖ ^ (n - 1)) ∂volume =
        ∫⁻ x : EuclideanSpace ℝ (Fin 1), ENNReal.ofReal (‖x‖ ^ (n - 1)) ∂volume := by
      rw [← eK.measurePreserving.map_eq, lintegral_map
        ((continuous_norm.measurable.pow_const _).ennreal_ofReal) eK.continuous.measurable]
      refine lintegral_congr fun x ↦ ?_
      rw [eK.norm_map]
    rw [heK]
    have hlt := setLIntegral_le_lintegral (μ := (volume : Measure (EuclideanSpace ℝ (Fin 1))))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2 \ Metric.closedBall 0 1)
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ ENNReal.ofReal (‖x‖ ^ (n - 1)))
    refine lt_of_lt_of_le ?_ hlt
    have hset_pos : (0 : ℝ≥0∞) < volume
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2 \ Metric.closedBall 0 1) := by
      have hopen : IsOpen
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2 \ Metric.closedBall 0 1) :=
        Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
      refine hopen.measure_pos volume ⟨WithLp.toLp 2 (fun _ ↦ (3 / 2 : ℝ)), ?_⟩
      simp only [Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, not_le]
      have hnorm32 : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (3 / 2 : ℝ))‖ = 3 / 2 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_of_nonneg (by norm_num),
          Real.sqrt_sq (by norm_num)]
      rw [hnorm32]; constructor <;> norm_num
    have h1le : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2 \ Metric.closedBall 0 1,
        (1 : ℝ≥0∞) ≤ ENNReal.ofReal (‖x‖ ^ (n - 1)) := fun x hx ↦ by
      have hx1 : 1 < ‖x‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hx1.le)
    have hset_lt : ∫⁻ _ : EuclideanSpace ℝ (Fin 1) in
          Metric.ball 0 2 \ Metric.closedBall 0 1, (1 : ℝ≥0∞) ∂volume ≤
        ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2 \ Metric.closedBall 0 1,
          ENNReal.ofReal (‖x‖ ^ (n - 1)) ∂volume :=
      setLIntegral_mono' (μ := (volume : Measure (EuclideanSpace ℝ (Fin 1))))
        (Metric.isOpen_ball.sdiff Metric.isClosed_closedBall).measurableSet h1le
    rw [MeasureTheory.setLIntegral_one] at hset_lt
    exact lt_of_lt_of_le hset_pos hset_lt
  exact hpos_int.ne' hK

private lemma cast_grassmannian_ae_disjoint {m r a b : ℕ} (ha : a ≤ m) (hb : b ≤ m) (hab : a = b)
    (F : Grassmannian m r)
    (h : ∀ᵐ L : Grassmannian m b ∂probMeasure m b hb, Disjoint F.toSubmodule L.toSubmodule) :
    ∀ᵐ L : Grassmannian m a ∂probMeasure m a ha, Disjoint F.toSubmodule L.toSubmodule := by
  subst hab
  exact h

private lemma ae_disjoint_probMeasure_of_le_aux :
    ∀ k n r : ℕ, r ≤ n → ∀ hk : k ≤ n, r + k ≤ n → ∀ F : Grassmannian n r,
      ∀ᵐ L : Grassmannian n k ∂probMeasure n k hk, Disjoint F.toSubmodule L.toSubmodule := by
  intro k
  induction k with
  | zero =>
    intro n r hr hk hrk F
    exact Filter.Eventually.of_forall fun L ↦ by
      have hL : L.toSubmodule = ⊥ := Submodule.finrank_eq_zero.mp L.finrank_eq
      rw [hL]; exact disjoint_bot_right
  | succ k ih =>
    intro n r hr hk hrk F
    have hkn : k ≤ n := Nat.le_of_succ_le hk
    have hrk' : r + k ≤ n := by omega
    have hk_succ_le : k + 1 ≤ n := hk
    let S : Set (Grassmannian n (k + 1)) := {L | ¬ Disjoint F.toSubmodule L.toSubmodule}
    have hS_closed : IsClosed S := by
      have heq : S = {L : Grassmannian n (k + 1) |
          subspaceDet F.toSubmodule L.toSubmodule = 0} := by
        ext L
        simp only [S, Set.mem_ofPred_eq]
        have hdim : Module.finrank ℝ F.toSubmodule + Module.finrank ℝ L.toSubmodule ≤
            Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
          rw [finrank_euclideanSpace_fin, F.finrank_eq, L.finrank_eq]; exact hrk
        exact ⟨fun h ↦ by
          contrapose! h
          exact (subspaceDet_pos_iff_of_le hdim).mp
            (lt_of_le_of_ne (subspaceDet_nonneg _ _) h.symm),
          fun h ↦ by
            rw [← subspaceDet_pos_iff_of_le hdim, h]
            exact lt_irrefl 0⟩
      rw [heq]
      exact isClosed_eq
        ((continuous_subspaceDet_grassmannian n r (k + 1)).comp
          (continuous_const.prodMk continuous_id))
        continuous_const
    have hS_meas : MeasurableSet S := hS_closed.measurableSet
    have hint_eq := lintegral_probMeasure_containingProbMeasure (n := n) (r := k) (q := k + 1)
      (Nat.le_succ k) hk_succ_le (f := S.indicator 1) (measurable_const.indicator hS_meas)
    rw [lintegral_indicator_one hS_meas] at hint_eq
    have hae_H : ∀ᵐ H : Grassmannian n k ∂probMeasure n k hkn,
        Disjoint F.toSubmodule H.toSubmodule := ih n r hr hkn hrk' F
    have hzero_H : ∀ᵐ H : Grassmannian n k ∂probMeasure n k hkn,
        ∫⁻ L : Containing H.toSubmodule (k + 1), S.indicator 1 L.val
          ∂containingProbMeasure H.toSubmodule (k + 1)
            (H.finrank_eq.trans_le (Nat.le_succ k)) hk_succ_le = 0 := by
      filter_upwards [hae_H] with H hdisj
      let G := (F.toSubmodule ⊔ H.toSubmodule : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
      have hG_dim : Module.finrank ℝ G = r + k := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq F.toSubmodule H.toSubmodule
        rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, F.finrank_eq, H.finrank_eq] at h
        exact h
      have hG_comap_dim : Module.finrank ℝ (G.comap H.toSubmoduleᗮ.subtype) = r := by
        have hsup_eq : G = H.toSubmodule ⊔ (G ⊓ H.toSubmoduleᗮ) := by
          refine le_antisymm ?_ (sup_le le_sup_right inf_le_left)
          intro x hx
          have hx_proj : H.toSubmodule.starProjection x ∈ G :=
            Submodule.mem_sup_right (Submodule.starProjection_apply_mem H.toSubmodule x)
          have hx_orth : x - H.toSubmodule.starProjection x ∈ G ⊓ H.toSubmoduleᗮ :=
            ⟨G.sub_mem hx hx_proj, Submodule.sub_starProjection_mem_orthogonal x⟩
          simpa using Submodule.add_mem_sup
            (Submodule.starProjection_apply_mem H.toSubmodule x) hx_orth
        have hdisj_G : Disjoint H.toSubmodule (G ⊓ H.toSubmoduleᗮ) :=
          H.toSubmodule.orthogonal_disjoint.mono_right inf_le_right
        have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq H.toSubmodule (G ⊓ H.toSubmoduleᗮ)
        rw [← hsup_eq, disjoint_iff.mp hdisj_G, finrank_bot, add_zero, hG_dim, H.finrank_eq]
          at hdim_sum
        have hrange : (G.comap H.toSubmoduleᗮ.subtype).map H.toSubmoduleᗮ.subtype =
            G ⊓ H.toSubmoduleᗮ := by
          rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_comm]
        rw [← hrange, Submodule.finrank_map_subtype_eq] at hdim_sum
        omega
      let e : EuclideanSpace ℝ (Fin (n - k)) ≃ₗᵢ[ℝ] H.toSubmoduleᗮ :=
        ((stdOrthonormalBasis ℝ H.toSubmoduleᗮ).reindex
          (finCongr (by
            have h := Submodule.finrank_add_finrank_orthogonal H.toSubmodule
            rw [H.finrank_eq, finrank_euclideanSpace_fin] at h
            omega))).repr.symm
      let F' : Grassmannian (n - k) r :=
        ⟨(G.comap H.toSubmoduleᗮ.subtype).comap e.toLinearMap, by
          have hfin : Module.finrank ℝ ((G.comap H.toSubmoduleᗮ.subtype).comap e.toLinearMap) =
              Module.finrank ℝ (G.comap H.toSubmoduleᗮ.subtype) := by
            have hmap : ((G.comap H.toSubmoduleᗮ.subtype).comap e.toLinearMap).map e.toLinearMap =
                G.comap H.toSubmoduleᗮ.subtype :=
              Submodule.map_comap_eq_self (by rw [LinearEquiv.range]; exact le_top)
            have hfe := (LinearEquiv.finrank_map_eq e.toLinearEquiv
              ((G.comap H.toSubmoduleᗮ.subtype).comap e.toLinearMap)).symm
            change Module.finrank ℝ ((G.comap H.toSubmoduleᗮ.subtype).comap e.toLinearMap) =
                Module.finrank ℝ (((G.comap H.toSubmoduleᗮ.subtype).comap e.toLinearMap).map
                  e.toLinearMap) at hfe
            rwa [hmap] at hfe
          exact hfin.trans hG_comap_dim⟩
      have hlt_nk : r < n - k := by omega
      have hae_W := ae_disjoint_probMeasure_of_le_one hlt_nk F'
      have hsub_le : k + 1 - Module.finrank ℝ H.toSubmodule ≤ n - k := by
        rw [H.finrank_eq]; omega
      have hk1 : k + 1 - Module.finrank ℝ H.toSubmodule = 1 := by
        rw [H.finrank_eq]; omega
      have hmp := containingProbMeasure_eq_map_embedContaining (M := H.toSubmodule) (q := k + 1)
        e (H.finrank_eq.trans_le (Nat.le_succ k)) hk_succ_le hsub_le
      rw [hmp, lintegral_map]
      · refine lintegral_eq_zero_iff' ?_ |>.mpr ?_
        · exact ((measurable_const.indicator hS_meas).comp
            (measurable_subtypeVal.comp (embedContaining e _).continuous.measurable)).aemeasurable
        · have hae_W' := cast_grassmannian_ae_disjoint hsub_le (by omega) hk1 F' hae_W
          filter_upwards [hae_W'] with W hW_disj
          have hnotS : (embedContaining e (H.finrank_eq.trans_le (Nat.le_succ k)) W).val ∉ S := by
            simp only [S, Set.mem_ofPred_eq, not_not]
            rw [disjoint_iff, Submodule.eq_bot_iff]
            intro v ⟨hvF, hvL⟩
            have hvL' : v ∈ H.toSubmodule ⊔
                W.toSubmodule.map (H.toSubmoduleᗮ.subtype.comp e.toLinearIsometry.toLinearMap) := by
              have hsub := toSubmodule_embedContaining e (H.finrank_eq.trans_le (Nat.le_succ k)) W
              rwa [hsub] at hvL
            rw [Submodule.mem_sup] at hvL'
            obtain ⟨a, ha, b, hb, hab⟩ := hvL'
            obtain ⟨w, hwW, rfl⟩ := hb
            have h_in_G : H.toSubmoduleᗮ.subtype (e w) ∈ G := by
              have heq : (H.toSubmoduleᗮ.subtype (e w) : EuclideanSpace ℝ (Fin n)) =
                  (a + H.toSubmoduleᗮ.subtype (e w)) - a := by abel
              rw [heq]
              exact G.sub_mem (hab ▸ Submodule.mem_sup_left hvF) (Submodule.mem_sup_right ha)
            have hw_zero : w = 0 := by
              have hinf : w ∈ F'.toSubmodule ⊓ W.toSubmodule := ⟨h_in_G, hwW⟩
              rw [disjoint_iff.mp hW_disj] at hinf
              exact hinf
            subst hw_zero
            simp only [map_zero, add_zero] at hab
            have ha_inf : a ∈ F.toSubmodule ⊓ H.toSubmodule := ⟨hab ▸ hvF, ha⟩
            rw [disjoint_iff.mp hdisj] at ha_inf
            rw [← hab, ha_inf]
          exact Set.indicator_of_notMem hnotS _
      · exact (measurable_const.indicator hS_meas).comp measurable_subtypeVal
      · exact (embedContaining e _).continuous.measurable
    rw [lintegral_eq_zero_of_ae_eq_zero hzero_H] at hint_eq
    exact ae_iff.mpr hint_eq.symm

/-- Almost-everywhere transversality `F.toSubmodule ⊔ L.toSubmodule = ⊤` for a fixed subspace
`F : Grassmannian n r` and `L ~ probMeasure n k hk` whenever `n ≤ r + k`. -/
theorem ae_transverse_probMeasure {n r k : ℕ} (hr : r ≤ n) (hk : k ≤ n) (hrk : n ≤ r + k)
    (F : Grassmannian n r) :
    ∀ᵐ L : Grassmannian n k ∂probMeasure n k hk, F.toSubmodule ⊔ L.toSubmodule = ⊤ := by
  have hle : (n - r) + (n - k) ≤ n := by omega
  have hdisj := ae_disjoint_probMeasure_of_le_aux (n - k) n (n - r) (Nat.sub_le n r)
    (Nat.sub_le n k) hle (orthComplEquiv hr F)
  have hm_compl : MeasurableSet
      {M : Grassmannian n (n - k) | Disjoint (orthComplEquiv hr F).toSubmodule M.toSubmodule} := by
    by_cases hnk : n - k = 0
    · have : {M : Grassmannian n (n - k) |
          Disjoint (orthComplEquiv hr F).toSubmodule M.toSubmodule} = Set.univ := by
        ext M; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        have hM : M.toSubmodule = ⊥ :=
          Submodule.finrank_eq_zero.mp (M.finrank_eq.trans hnk)
        rw [hM]; exact disjoint_bot_right
      rw [this]; exact MeasurableSet.univ
    · have heq : {M : Grassmannian n (n - k) |
          Disjoint (orthComplEquiv hr F).toSubmodule M.toSubmodule} =
          {M : Grassmannian n (n - k) |
            0 < subspaceDet (orthComplEquiv hr F).toSubmodule M.toSubmodule} := by
        ext M
        simp only [Set.mem_ofPred_eq]
        have hdim : Module.finrank ℝ (orthComplEquiv hr F).toSubmodule +
            Module.finrank ℝ M.toSubmodule ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
          rw [finrank_euclideanSpace_fin, (orthComplEquiv hr F).finrank_eq, M.finrank_eq]; omega
        rw [subspaceDet_pos_iff_of_le hdim]
      rw [heq]
      exact (isOpen_lt continuous_const
        ((continuous_subspaceDet_grassmannian n (n - r) (n - k)).comp
          (continuous_const.prodMk continuous_id))).measurableSet
  have hmap_eq : (probMeasure n k hk).map (orthComplEquiv hk) =
      probMeasure n (n - k) (Nat.sub_le n k) :=
    (measurePreserving_orthComplEquiv hk).map_eq
  rw [← hmap_eq, MeasureTheory.ae_map_iff (orthComplEquiv hk).continuous.measurable.aemeasurable
    hm_compl] at hdisj
  filter_upwards [hdisj] with L hL
  rw [toSubmodule_orthComplEquiv, toSubmodule_orthComplEquiv, disjoint_iff] at hL
  rw [← Submodule.orthogonal_orthogonal (F.toSubmodule ⊔ L.toSubmodule),
    ← Submodule.inf_orthogonal, hL, Submodule.bot_orthogonal_eq_top]

/-- Almost-everywhere transversality on the product
`(probMeasure n p₁ hp₁).prod (probMeasure n p₂ hp₂)` whenever `n ≤ p₁ + p₂`. -/
theorem ae_transverse_prod_probMeasure {n p₁ p₂ : ℕ} (hp₁ : p₁ ≤ n) (hp₂ : p₂ ≤ n)
    (hp : n ≤ p₁ + p₂) :
    ∀ᵐ x : Grassmannian n p₁ × Grassmannian n p₂
        ∂((probMeasure n p₁ hp₁).prod (probMeasure n p₂ hp₂)),
      x.1.toSubmodule ⊔ x.2.toSubmodule = ⊤ := by
  have hm : MeasurableSet
      {x : Grassmannian n p₁ × Grassmannian n p₂ | x.1.toSubmodule ⊔ x.2.toSubmodule = ⊤} :=
    (isOpen_transverse n p₁ p₂ hp).measurableSet
  rw [ae_iff]
  change ((probMeasure n p₁ hp₁).prod (probMeasure n p₂ hp₂))
    {x : Grassmannian n p₁ × Grassmannian n p₂ | x.1.toSubmodule ⊔ x.2.toSubmodule = ⊤}ᶜ = 0
  rw [Measure.prod_apply hm.compl]
  have hzero : ∀ L₁ : Grassmannian n p₁,
      probMeasure n p₂ hp₂ (Prod.mk L₁ ⁻¹'
        {x : Grassmannian n p₁ × Grassmannian n p₂ |
          x.1.toSubmodule ⊔ x.2.toSubmodule = ⊤}ᶜ) = 0 := fun L₁ ↦ by
    have hae := ae_transverse_probMeasure hp₁ hp₂ hp L₁
    rw [ae_iff] at hae
    convert hae using 2
    ext L₂
    simp [Set.mem_compl_iff, Set.mem_ofPred_eq]
  rw [lintegral_congr hzero, lintegral_zero]

/-- Pushing `(probMeasure n p₁ hp₁).prod (probMeasure n p₂ hp₂)` forward along
`Function.uncurry (interGrassmannian hγ)` yields `probMeasure n γ hγ`. -/
theorem map_prod_interGrassmannian {n p₁ p₂ γ : ℕ} (hn : 2 ≤ n) (hp₁ : p₁ ≤ n) (hp₂ : p₂ ≤ n)
    (hγ : γ ≤ n) (hsum : p₁ + p₂ = n + γ) :
    ((probMeasure n p₁ hp₁).prod (probMeasure n p₂ hp₂)).map
        (Function.uncurry (interGrassmannian (p₁ := p₁) (p₂ := p₂) hγ)) =
      probMeasure n γ hγ := by
  let μ := ((probMeasure n p₁ hp₁).prod (probMeasure n p₂ hp₂)).map
    (Function.uncurry (interGrassmannian (p₁ := p₁) (p₂ := p₂) hγ))
  have hm_int : Measurable (Function.uncurry (interGrassmannian (p₁ := p₁) (p₂ := p₂) hγ)) :=
    measurable_interGrassmannian hγ hsum
  have hprob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hm_int.aemeasurable).mpr inferInstance
  change μ = probMeasure n γ hγ
  refine eq_probMeasure_of_rotInvariant hn hγ μ fun g ↦ ?_
  have hm_rot : Measurable (rotAct g : Grassmannian n γ → Grassmannian n γ) :=
    ((continuous_rotAct n γ).comp (continuous_const.prodMk continuous_id)).measurable
  have hm_prod : Measurable (Prod.map (rotAct g : Grassmannian n p₁ → Grassmannian n p₁)
      (rotAct g : Grassmannian n p₂ → Grassmannian n p₂)) :=
    ((continuous_rotAct n p₁).comp (continuous_const.prodMk continuous_id)).measurable.prodMap
      ((continuous_rotAct n p₂).comp (continuous_const.prodMk continuous_id)).measurable
  have hmp_prod : MeasurePreserving
      (Prod.map (rotAct g : Grassmannian n p₁ → Grassmannian n p₁)
        (rotAct g : Grassmannian n p₂ → Grassmannian n p₂))
      ((probMeasure n p₁ hp₁).prod (probMeasure n p₂ hp₂))
      ((probMeasure n p₁ hp₁).prod (probMeasure n p₂ hp₂)) :=
    (measurePreserving_rotAct hp₁ g).prod (measurePreserving_rotAct hp₂ g)
  have hae_eq : (fun x : Grassmannian n p₁ × Grassmannian n p₂ ↦
        rotAct g (interGrassmannian hγ x.1 x.2)) =ᵐ[(probMeasure n p₁ hp₁).prod
          (probMeasure n p₂ hp₂)]
      fun x ↦ interGrassmannian hγ (rotAct g x.1) (rotAct g x.2) := by
    filter_upwards [ae_transverse_prod_probMeasure hp₁ hp₂ (by omega)] with x hx
    exact rotAct_interGrassmannian_of_sup_eq_top hγ hsum g hx
  dsimp only [μ]
  rw [Measure.map_map hm_rot hm_int]
  change Measure.map (fun x : Grassmannian n p₁ × Grassmannian n p₂ ↦
      rotAct g (interGrassmannian hγ x.1 x.2))
      ((probMeasure n p₁ hp₁).prod (probMeasure n p₂ hp₂)) =
    Measure.map (Function.uncurry (interGrassmannian hγ))
      ((probMeasure n p₁ hp₁).prod (probMeasure n p₂ hp₂))
  rw [Measure.map_congr hae_eq,
    show (fun x : Grassmannian n p₁ × Grassmannian n p₂ ↦
        interGrassmannian hγ (rotAct g x.1) (rotAct g x.2)) =
      Function.uncurry (interGrassmannian hγ) ∘
        Prod.map (rotAct g) (rotAct g) from rfl,
    ← Measure.map_map hm_int hm_prod, hmp_prod.map_eq]

end LinearIntersection

end Grassmannian

/-! ### 2. Affine-Affine and Affine-Linear Subspace Intersections -/

namespace AffineGrassmannian

section AffineIntersection

/-- Openness of the transverse locus
`{ (E₁, E₂) : AffineGrassmannian n p₁ × AffineGrassmannian n p₂ | dir E₁ ⊔ dir E₂ = ⊤ }`
whenever `n ≤ p₁ + p₂`. -/
theorem isOpen_transverseAffine (n p₁ p₂ : ℕ) (hp : n ≤ p₁ + p₂) :
    IsOpen {x : AffineGrassmannian n p₁ × AffineGrassmannian n p₂ |
      x.1.toAffineSubspace.direction ⊔ x.2.toAffineSubspace.direction = ⊤} := by
  let dirProd : AffineGrassmannian n p₁ × AffineGrassmannian n p₂ →
      Grassmannian n p₁ × Grassmannian n p₂ :=
    fun x ↦ (x.1.directionGrassmannian, x.2.directionGrassmannian)
  have hcont : Continuous dirProd :=
    (continuous_directionGrassmannian n p₁).prodMap (continuous_directionGrassmannian n p₂)
  have hpre : {x : AffineGrassmannian n p₁ × AffineGrassmannian n p₂ |
      x.1.toAffineSubspace.direction ⊔ x.2.toAffineSubspace.direction = ⊤} =
      dirProd ⁻¹' {y : Grassmannian n p₁ × Grassmannian n p₂ |
        y.1.toSubmodule ⊔ y.2.toSubmodule = ⊤} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, dirProd, toSubmodule_directionGrassmannian]
  rw [hpre]
  exact (Grassmannian.isOpen_transverse n p₁ p₂ hp).preimage hcont

/-- Openness of the transverse locus
`{ (E, L) : AffineGrassmannian n p × Grassmannian n q | dir E ⊔ L.toSubmodule = ⊤ }`
whenever `n ≤ p + q`. -/
theorem isOpen_transverseLinear (n p q : ℕ) (hpq : n ≤ p + q) :
    IsOpen {x : AffineGrassmannian n p × Grassmannian n q |
      x.1.toAffineSubspace.direction ⊔ x.2.toSubmodule = ⊤} := by
  let dirProd : AffineGrassmannian n p × Grassmannian n q → Grassmannian n p × Grassmannian n q :=
    fun x ↦ (x.1.directionGrassmannian, x.2)
  have hcont : Continuous dirProd :=
    (continuous_directionGrassmannian n p).prodMap continuous_id
  have hpre : {x : AffineGrassmannian n p × Grassmannian n q |
      x.1.toAffineSubspace.direction ⊔ x.2.toSubmodule = ⊤} =
      dirProd ⁻¹' {y : Grassmannian n p × Grassmannian n q |
        y.1.toSubmodule ⊔ y.2.toSubmodule = ⊤} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, dirProd, toSubmodule_directionGrassmannian]
  rw [hpre]
  exact (Grassmannian.isOpen_transverse n p q hpq).preimage hcont

/-- Totalized affine-affine intersection `E₁ ∩ E₂ ∈ AffineGrassmannian n γ` when `(E₁ : Set _) ∩
(E₂ : Set _)` is nonempty and has direction finrank `γ`, returning `mkOfPoint (stdCoord n γ hγ) 0`
otherwise. -/
def interAffine {n p₁ p₂ γ : ℕ} (hγ : γ ≤ n) (E₁ : AffineGrassmannian n p₁)
    (E₂ : AffineGrassmannian n p₂) : AffineGrassmannian n γ :=
  let _ := Classical.propDecidable
  if h : ((E₁.toAffineSubspace ⊓ E₂.toAffineSubspace :
      AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))).Nonempty ∧
      Module.finrank ℝ (E₁.toAffineSubspace ⊓ E₂.toAffineSubspace).direction = γ then
    ⟨E₁.toAffineSubspace ⊓ E₂.toAffineSubspace, h.1, h.2⟩
  else mkOfPoint (Grassmannian.stdCoord n γ hγ) 0

/-- Definitional unfolding of `AffineGrassmannian.interAffine`. -/
theorem interAffine_def {n p₁ p₂ γ : ℕ} (hγ : γ ≤ n) (E₁ : AffineGrassmannian n p₁)
    (E₂ : AffineGrassmannian n p₂) :
    interAffine hγ E₁ E₂ =
      let _ := Classical.propDecidable
      if h : ((E₁.toAffineSubspace ⊓ E₂.toAffineSubspace :
          AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n))).Nonempty ∧
          Module.finrank ℝ (E₁.toAffineSubspace ⊓ E₂.toAffineSubspace).direction = γ then
        ⟨E₁.toAffineSubspace ⊓ E₂.toAffineSubspace, h.1, h.2⟩
      else mkOfPoint (Grassmannian.stdCoord n γ hγ) 0 := by
  rfl

/-- Totalized affine-linear intersection `E ∩ L ∈ AffineGrassmannian n γ`. -/
def interLinear {n p q γ : ℕ} (hγ : γ ≤ n) (E : AffineGrassmannian n p)
    (L : Grassmannian n q) : AffineGrassmannian n γ :=
  interAffine hγ E (mkOfPoint L 0)

/-- Definitional unfolding of `AffineGrassmannian.interLinear`. -/
theorem interLinear_def {n p q γ : ℕ} (hγ : γ ≤ n) (E : AffineGrassmannian n p)
    (L : Grassmannian n q) :
    interLinear hγ E L = interAffine hγ E (mkOfPoint L 0) := by
  rfl

/-- Underlying affine subspace of `interAffine hγ E₁ E₂` on the transverse locus
`E₁.toAffineSubspace.direction ⊔ E₂.toAffineSubspace.direction = ⊤`. -/
@[simp, grind =] theorem toAffineSubspace_interAffine_of_sup_eq_top {n p₁ p₂ γ : ℕ} (hγ : γ ≤ n)
    (hsum : p₁ + p₂ = n + γ) {E₁ : AffineGrassmannian n p₁} {E₂ : AffineGrassmannian n p₂}
    (hsup : E₁.toAffineSubspace.direction ⊔ E₂.toAffineSubspace.direction = ⊤) :
    (interAffine hγ E₁ E₂).toAffineSubspace = E₁.toAffineSubspace ⊓ E₂.toAffineSubspace := by
  have hne : ((E₁.toAffineSubspace ⊓ E₂.toAffineSubspace :
      AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))).Nonempty := by
    rw [AffineSubspace.coe_inf]
    exact exists_inter_nonempty_of_sup_eq_top E₁.nonempty E₂.nonempty hsup
  obtain ⟨z, hz⟩ := hne
  have hdir : (E₁.toAffineSubspace ⊓ E₂.toAffineSubspace).direction =
      E₁.toAffineSubspace.direction ⊓ E₂.toAffineSubspace.direction :=
    AffineSubspace.direction_inf_of_mem_inf hz
  have hdim : Module.finrank ℝ (E₁.toAffineSubspace ⊓ E₂.toAffineSubspace).direction = γ := by
    rw [hdir]
    exact finrank_inf_eq_of_sup_eq_top hsum E₁.finrank_direction E₂.finrank_direction hsup
  rw [interAffine_def]
  change (let _ := Classical.propDecidable
    if h' : ((E₁.toAffineSubspace ⊓ E₂.toAffineSubspace :
        AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))).Nonempty ∧
        Module.finrank ℝ (E₁.toAffineSubspace ⊓ E₂.toAffineSubspace).direction = γ then
      (⟨E₁.toAffineSubspace ⊓ E₂.toAffineSubspace, h'.1, h'.2⟩ : AffineGrassmannian n γ)
    else mkOfPoint (Grassmannian.stdCoord n γ hγ) 0).toAffineSubspace =
      E₁.toAffineSubspace ⊓ E₂.toAffineSubspace
  rw [dite_eq_left ⟨⟨z, hz⟩, hdim⟩]

/-- Underlying set equality `(interAffine hγ E₁ E₂ : Set _) = E₁ ∩ E₂` on the transverse locus. -/
@[simp, grind =] theorem coe_interAffine_of_sup_eq_top {n p₁ p₂ γ : ℕ} (hγ : γ ≤ n)
    (hsum : p₁ + p₂ = n + γ) {E₁ : AffineGrassmannian n p₁} {E₂ : AffineGrassmannian n p₂}
    (hsup : E₁.toAffineSubspace.direction ⊔ E₂.toAffineSubspace.direction = ⊤) :
    (interAffine hγ E₁ E₂ : Set (EuclideanSpace ℝ (Fin n))) =
      (E₁ : Set (EuclideanSpace ℝ (Fin n))) ∩ (E₂ : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [← EuclideanGeometry.AffineGrassmannian.coe_toAffineSubspace,
    toAffineSubspace_interAffine_of_sup_eq_top hγ hsum hsup,
    AffineSubspace.coe_inf, EuclideanGeometry.AffineGrassmannian.coe_toAffineSubspace,
    EuclideanGeometry.AffineGrassmannian.coe_toAffineSubspace]

/-- Direction Grassmannian of `interAffine hγ E₁ E₂` equals `interGrassmannian` of the
directions on the transverse locus. -/
@[simp, grind =] theorem directionGrassmannian_interAffine_of_sup_eq_top {n p₁ p₂ γ : ℕ}
    (hγ : γ ≤ n) (hsum : p₁ + p₂ = n + γ) {E₁ : AffineGrassmannian n p₁}
    {E₂ : AffineGrassmannian n p₂}
    (hsup : E₁.toAffineSubspace.direction ⊔ E₂.toAffineSubspace.direction = ⊤) :
    (interAffine hγ E₁ E₂).directionGrassmannian =
      Grassmannian.interGrassmannian hγ E₁.directionGrassmannian E₂.directionGrassmannian := by
  apply Grassmannian.ext
  have hne : ((E₁.toAffineSubspace ⊓ E₂.toAffineSubspace :
      AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))).Nonempty := by
    rw [AffineSubspace.coe_inf]
    exact exists_inter_nonempty_of_sup_eq_top E₁.nonempty E₂.nonempty hsup
  obtain ⟨z, hz⟩ := hne
  rw [toSubmodule_directionGrassmannian,
    show (interAffine hγ E₁ E₂).toAffineSubspace = E₁.toAffineSubspace ⊓ E₂.toAffineSubspace from
      toAffineSubspace_interAffine_of_sup_eq_top hγ hsum hsup,
    AffineSubspace.direction_inf_of_mem_inf hz,
    Grassmannian.toSubmodule_interGrassmannian_of_sup_eq_top hγ hsum
      (by simpa [toSubmodule_directionGrassmannian] using hsup),
    toSubmodule_directionGrassmannian, toSubmodule_directionGrassmannian]

/-- Outside the transverse locus (when `E₁ ⊔ E₂ ≠ ⊤` in directions and intersection fails
dimension `γ` or nonemptiness), fallback value of `interAffine`. -/
private lemma interAffine_of_not_sup_eq_top {n p₁ p₂ γ : ℕ} (hγ : γ ≤ n) (hsum : p₁ + p₂ = n + γ)
    {E₁ : AffineGrassmannian n p₁} {E₂ : AffineGrassmannian n p₂}
    (hnsup : E₁.toAffineSubspace.direction ⊔ E₂.toAffineSubspace.direction ≠ ⊤) :
    interAffine hγ E₁ E₂ = mkOfPoint (Grassmannian.stdCoord n γ hγ) 0 := by
  rw [interAffine_def]
  refine dite_eq_right ?_
  rintro ⟨⟨z, hz⟩, hdim⟩
  have hdir : (E₁.toAffineSubspace ⊓ E₂.toAffineSubspace).direction =
      E₁.toAffineSubspace.direction ⊓ E₂.toAffineSubspace.direction :=
    AffineSubspace.direction_inf_of_mem_inf hz
  rw [hdir] at hdim
  have hsup_dim := Submodule.finrank_sup_add_finrank_inf_eq
    E₁.toAffineSubspace.direction E₂.toAffineSubspace.direction
  rw [E₁.finrank_direction, E₂.finrank_direction, hdim] at hsup_dim
  have htop : Module.finrank ℝ
      (E₁.toAffineSubspace.direction ⊔ E₂.toAffineSubspace.direction :
        Submodule ℝ (EuclideanSpace ℝ (Fin n))) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; omega
  exact hnsup (Submodule.eq_top_of_finrank_eq htop)

/-- Underlying set equality `(interLinear hγ E L : Set _) = E ∩ L` on the transverse locus. -/
@[simp, grind =] theorem coe_interLinear_of_sup_eq_top {n p q γ : ℕ} (hγ : γ ≤ n)
    (hsum : p + q = n + γ) {E : AffineGrassmannian n p} {L : Grassmannian n q}
    (hsup : E.toAffineSubspace.direction ⊔ L.toSubmodule = ⊤) :
    (interLinear hγ E L : Set (EuclideanSpace ℝ (Fin n))) =
      (E : Set (EuclideanSpace ℝ (Fin n))) ∩ (L : Set (EuclideanSpace ℝ (Fin n))) := by
  have hsup' : E.toAffineSubspace.direction ⊔ (mkOfPoint L 0).toAffineSubspace.direction = ⊤ := by
    rw [← toSubmodule_directionGrassmannian (mkOfPoint L 0), directionGrassmannian_mkOfPoint]
    exact hsup
  have hcoeL : (mkOfPoint L 0 : Set (EuclideanSpace ℝ (Fin n))) =
      (L : Set (EuclideanSpace ℝ (Fin n))) := by
    ext y
    change y ∈ mkOfPoint L 0 ↔ y ∈ L
    rw [mem_mkOfPoint_iff, sub_zero]
  rw [interLinear_def, coe_interAffine_of_sup_eq_top hγ hsum hsup', hcoeL]

/-- Direction Grassmannian of `interLinear hγ E L` on the transverse locus. -/
@[simp, grind =] theorem directionGrassmannian_interLinear_of_sup_eq_top {n p q γ : ℕ}
    (hγ : γ ≤ n) (hsum : p + q = n + γ) {E : AffineGrassmannian n p} {L : Grassmannian n q}
    (hsup : E.toAffineSubspace.direction ⊔ L.toSubmodule = ⊤) :
    (interLinear hγ E L).directionGrassmannian =
      Grassmannian.interGrassmannian hγ E.directionGrassmannian L := by
  have hsup' : E.toAffineSubspace.direction ⊔ (mkOfPoint L 0).toAffineSubspace.direction = ⊤ := by
    rw [← toSubmodule_directionGrassmannian (mkOfPoint L 0), directionGrassmannian_mkOfPoint]
    exact hsup
  rw [interLinear_def, directionGrassmannian_interAffine_of_sup_eq_top hγ hsum hsup',
    directionGrassmannian_mkOfPoint]

private def transvOp {n p₁ p₂ γ : ℕ} (hγ : γ ≤ n) (hp1 : p₁ ≤ n) (hp2 : p₂ ≤ n)
    (x : AffineGrassmannian n p₁ × AffineGrassmannian n p₂) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Grassmannian.orthComplEquiv hp1 x.1.directionGrassmannian).starProjection +
    (Grassmannian.orthComplEquiv hp2 x.2.directionGrassmannian).starProjection +
    (Grassmannian.interGrassmannian hγ x.1.directionGrassmannian
      x.2.directionGrassmannian).starProjection

private lemma continuousOn_dirInter {n p₁ p₂ γ : ℕ} (hγ : γ ≤ n) (hsum : p₁ + p₂ = n + γ) :
    ContinuousOn (fun x : AffineGrassmannian n p₁ × AffineGrassmannian n p₂ ↦
        Grassmannian.interGrassmannian hγ x.1.directionGrassmannian x.2.directionGrassmannian)
      {x : AffineGrassmannian n p₁ × AffineGrassmannian n p₂ |
        x.1.toAffineSubspace.direction ⊔ x.2.toAffineSubspace.direction = ⊤} := by
  let dirProd : AffineGrassmannian n p₁ × AffineGrassmannian n p₂ →
      Grassmannian n p₁ × Grassmannian n p₂ :=
    fun x ↦ (x.1.directionGrassmannian, x.2.directionGrassmannian)
  have hdir_prod : Continuous dirProd :=
    (continuous_directionGrassmannian n p₁).prodMap (continuous_directionGrassmannian n p₂)
  have hcont := Grassmannian.continuousOn_interGrassmannian (n := n) (p₁ := p₁) (p₂ := p₂) hγ hsum
  intro x hx
  have hx' : dirProd x ∈
      {y : Grassmannian n p₁ × Grassmannian n p₂ | y.1.toSubmodule ⊔ y.2.toSubmodule = ⊤} := by
    change x.1.directionGrassmannian.toSubmodule ⊔ x.2.directionGrassmannian.toSubmodule = ⊤
    rw [toSubmodule_directionGrassmannian, toSubmodule_directionGrassmannian]
    exact hx
  have hmaps : Set.MapsTo dirProd
      {x : AffineGrassmannian n p₁ × AffineGrassmannian n p₂ |
        x.1.toAffineSubspace.direction ⊔ x.2.toAffineSubspace.direction = ⊤}
      {y : Grassmannian n p₁ × Grassmannian n p₂ | y.1.toSubmodule ⊔ y.2.toSubmodule = ⊤} := by
    intro y hy
    change y.1.directionGrassmannian.toSubmodule ⊔ y.2.directionGrassmannian.toSubmodule = ⊤
    rw [toSubmodule_directionGrassmannian, toSubmodule_directionGrassmannian]
    exact hy
  exact ContinuousWithinAt.comp (hcont (dirProd x) hx') hdir_prod.continuousWithinAt hmaps

private lemma continuousOn_transvOp {n p₁ p₂ γ : ℕ} (hγ : γ ≤ n) (hsum : p₁ + p₂ = n + γ)
    (hp1 : p₁ ≤ n) (hp2 : p₂ ≤ n) :
    ContinuousOn (transvOp hγ hp1 hp2)
      {x : AffineGrassmannian n p₁ × AffineGrassmannian n p₂ |
        x.1.toAffineSubspace.direction ⊔ x.2.toAffineSubspace.direction = ⊤} := by
  have h1 : Continuous fun x : AffineGrassmannian n p₁ × AffineGrassmannian n p₂ ↦
      (Grassmannian.orthComplEquiv hp1 x.1.directionGrassmannian).starProjection :=
    (Grassmannian.continuous_starProjection n (n - p₁)).comp
      ((Grassmannian.orthComplEquiv hp1).continuous.comp
        ((continuous_directionGrassmannian n p₁).comp continuous_fst))
  have h2 : Continuous fun x : AffineGrassmannian n p₁ × AffineGrassmannian n p₂ ↦
      (Grassmannian.orthComplEquiv hp2 x.2.directionGrassmannian).starProjection :=
    (Grassmannian.continuous_starProjection n (n - p₂)).comp
      ((Grassmannian.orthComplEquiv hp2).continuous.comp
        ((continuous_directionGrassmannian n p₂).comp continuous_snd))
  have h3 : ContinuousOn (fun x : AffineGrassmannian n p₁ × AffineGrassmannian n p₂ ↦
      (Grassmannian.interGrassmannian hγ x.1.directionGrassmannian
        x.2.directionGrassmannian).starProjection)
      {x | x.1.toAffineSubspace.direction ⊔ x.2.toAffineSubspace.direction = ⊤} :=
    (Grassmannian.continuous_starProjection n γ).comp_continuousOn
      (continuousOn_dirInter hγ hsum)
  exact (h1.continuousOn.add h2.continuousOn).add h3

private lemma transvOp_apply_orthBasepoint {n p₁ p₂ γ : ℕ} (hγ : γ ≤ n) (hsum : p₁ + p₂ = n + γ)
    (hp1 : p₁ ≤ n) (hp2 : p₂ ≤ n) {E₁ : AffineGrassmannian n p₁} {E₂ : AffineGrassmannian n p₂}
    (hsup : E₁.toAffineSubspace.direction ⊔ E₂.toAffineSubspace.direction = ⊤) :
    transvOp hγ hp1 hp2 (E₁, E₂) (interAffine hγ E₁ E₂).orthBasepoint =
      E₁.orthBasepoint + E₂.orthBasepoint := by
  have hz_mem : (interAffine hγ E₁ E₂).orthBasepoint ∈
      (interAffine hγ E₁ E₂ : Set (EuclideanSpace ℝ (Fin n))) := orthBasepoint_mem _
  rw [coe_interAffine_of_sup_eq_top hγ hsum hsup] at hz_mem
  have hz1 : E₁.toAffineSubspace.directionᗮ.starProjection
      (interAffine hγ E₁ E₂).orthBasepoint = E₁.orthBasepoint :=
    (orthBasepoint_eq_starProjection_of_mem hz_mem.1).symm
  have hz2 : E₂.toAffineSubspace.directionᗮ.starProjection
      (interAffine hγ E₁ E₂).orthBasepoint = E₂.orthBasepoint :=
    (orthBasepoint_eq_starProjection_of_mem hz_mem.2).symm
  have hz3 : (Grassmannian.interGrassmannian hγ E₁.directionGrassmannian
      E₂.directionGrassmannian).starProjection (interAffine hγ E₁ E₂).orthBasepoint = 0 := by
    rw [Grassmannian.starProjection_def,
      ← directionGrassmannian_interAffine_of_sup_eq_top hγ hsum hsup,
      toSubmodule_directionGrassmannian, Submodule.starProjection_apply_eq_zero_iff]
    exact (interAffine hγ E₁ E₂).orthBasepoint_mem_orthogonal
  dsimp only [transvOp]
  rw [add_apply, add_apply,
    Grassmannian.starProjection_def, Grassmannian.toSubmodule_orthComplEquiv,
    toSubmodule_directionGrassmannian, Grassmannian.starProjection_def,
    Grassmannian.toSubmodule_orthComplEquiv, toSubmodule_directionGrassmannian,
    hz1, hz2, hz3, add_zero]

private lemma isUnit_transvOp {n p₁ p₂ γ : ℕ} (hγ : γ ≤ n) (hsum : p₁ + p₂ = n + γ)
    (hp1 : p₁ ≤ n) (hp2 : p₂ ≤ n) {E₁ : AffineGrassmannian n p₁} {E₂ : AffineGrassmannian n p₂}
    (hsup : E₁.toAffineSubspace.direction ⊔ E₂.toAffineSubspace.direction = ⊤) :
    IsUnit (transvOp hγ hp1 hp2 (E₁, E₂)) := by
  have hinj : Function.Injective (transvOp hγ hp1 hp2 (E₁, E₂)).toLinearMap := by
    change Function.Injective (transvOp hγ hp1 hp2 (E₁, E₂))
    dsimp only [transvOp]
    rw [Grassmannian.starProjection_def, Grassmannian.toSubmodule_orthComplEquiv,
      toSubmodule_directionGrassmannian, Grassmannian.starProjection_def,
      Grassmannian.toSubmodule_orthComplEquiv, toSubmodule_directionGrassmannian,
      Grassmannian.starProjection_def,
      Grassmannian.toSubmodule_interGrassmannian_of_sup_eq_top hγ hsum
        (by simpa [toSubmodule_directionGrassmannian] using hsup),
      toSubmodule_directionGrassmannian, toSubmodule_directionGrassmannian]
    exact transvOperator_injective E₁.toAffineSubspace.direction E₂.toAffineSubspace.direction
  have hbij : Function.Bijective (transvOp hγ hp1 hp2 (E₁, E₂)) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr hbij

private lemma continuousOn_orthBasepoint_interAffine {n p₁ p₂ γ : ℕ} (hγ : γ ≤ n)
    (hsum : p₁ + p₂ = n + γ) (hp1 : p₁ ≤ n) (hp2 : p₂ ≤ n) :
    ContinuousOn (fun x : AffineGrassmannian n p₁ × AffineGrassmannian n p₂ ↦
        (interAffine hγ x.1 x.2).orthBasepoint)
      {x : AffineGrassmannian n p₁ × AffineGrassmannian n p₂ |
        x.1.toAffineSubspace.direction ⊔ x.2.toAffineSubspace.direction = ⊤} := by
  let U : Set (AffineGrassmannian n p₁ × AffineGrassmannian n p₂) :=
    {x | x.1.toAffineSubspace.direction ⊔ x.2.toAffineSubspace.direction = ⊤}
  let B : AffineGrassmannian n p₁ × AffineGrassmannian n p₂ →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := transvOp hγ hp1 hp2
  have hB_res : Continuous (U.domRestrict B) :=
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_transvOp hγ hsum hp1 hp2)
  have hinv_cont : Continuous (fun x : U ↦ Ring.inverse (U.domRestrict B x)) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨x₀, hx₀⟩
    obtain ⟨u₀, hu₀⟩ := isUnit_transvOp hγ hsum hp1 hp2 hx₀
    have hc : ContinuousAt
        (Ring.inverse : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) → _)
        (U.domRestrict B ⟨x₀, hx₀⟩) := by
      have hc0 := NormedRing.inverse_continuousAt u₀
      have hBx0 : (u₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = B x₀ := hu₀
      rw [hBx0] at hc0
      exact hc0
    exact hc.comp' hB_res.continuousAt
  have hrhs_cont : Continuous fun x : U ↦ x.val.1.orthBasepoint + x.val.2.orthBasepoint :=
    ((continuous_orthBasepoint n p₁).comp (continuous_fst.comp continuous_subtypeVal)).add
      ((continuous_orthBasepoint n p₂).comp (continuous_snd.comp continuous_subtypeVal))
  have hprod_cont : Continuous fun x : U ↦
      (Ring.inverse (U.domRestrict B x)) (x.val.1.orthBasepoint + x.val.2.orthBasepoint) :=
    hinv_cont.clm_apply hrhs_cont
  rw [continuousOn_iff_continuous_domRestrict]
  refine hprod_cont.congr fun x ↦ ?_
  obtain ⟨u, hu⟩ := isUnit_transvOp hγ hsum hp1 hp2 x.property
  have hBx : B x.val = ↑u := hu.symm
  have hBe : B x.val (interAffine hγ x.val.1 x.val.2).orthBasepoint =
      x.val.1.orthBasepoint + x.val.2.orthBasepoint :=
    transvOp_apply_orthBasepoint hγ hsum hp1 hp2 x.property
  rw [Set.domRestrict_apply, ← hBe, hBx, Ring.inverse_unit]
  have hmul : (↑u⁻¹ * ↑u : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = 1 :=
    Units.inv_mul u
  exact congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦
    T (interAffine hγ x.val.1 x.val.2).orthBasepoint) hmul

/-- Continuity of `Function.uncurry (interAffine hγ)` on the open transverse locus
`{ (E₁, E₂) | E₁.toAffineSubspace.direction ⊔ E₂.toAffineSubspace.direction = ⊤ }`. -/
theorem continuousOn_interAffine {n p₁ p₂ γ : ℕ} (hγ : γ ≤ n) (hsum : p₁ + p₂ = n + γ) :
    ContinuousOn (Function.uncurry (interAffine (p₁ := p₁) (p₂ := p₂) hγ))
      {x : AffineGrassmannian n p₁ × AffineGrassmannian n p₂ |
        x.1.toAffineSubspace.direction ⊔ x.2.toAffineSubspace.direction = ⊤} := by
  let U : Set (AffineGrassmannian n p₁ × AffineGrassmannian n p₂) :=
    {x | x.1.toAffineSubspace.direction ⊔ x.2.toAffineSubspace.direction = ⊤}
  by_cases hp1 : p₁ ≤ n
  · by_cases hp2 : p₂ ≤ n
    · have hdirMap_cont := continuousOn_dirInter (n := n) (p₁ := p₁) (p₂ := p₂) hγ hsum
      have hbase_cont := continuousOn_orthBasepoint_interAffine hγ hsum hp1 hp2
      have hcomp_cont : ContinuousOn (fun x : AffineGrassmannian n p₁ × AffineGrassmannian n p₂ ↦
          mkOfPoint (Grassmannian.interGrassmannian hγ x.1.directionGrassmannian
            x.2.directionGrassmannian) (interAffine hγ x.1 x.2).orthBasepoint) U :=
        (continuous_mkOfPoint n γ).comp_continuousOn (hdirMap_cont.prodMk hbase_cont)
      refine hcomp_cont.congr fun x hx ↦ ?_
      have hdir_eq := directionGrassmannian_interAffine_of_sup_eq_top hγ hsum hx
      dsimp only [Function.uncurry]
      rw [← hdir_eq, mkOfPoint_directionGrassmannian_orthBasepoint]
    · have hU_empty : U = ∅ := by
        ext x; simp only [U, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun _ ↦ hp2 x.2.le_dim
      change ContinuousOn (Function.uncurry (interAffine (p₁ := p₁) (p₂ := p₂) hγ)) U
      rw [hU_empty]; exact continuousOn_empty _
  · have hU_empty : U = ∅ := by
      ext x; simp only [U, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun _ ↦ hp1 x.1.le_dim
    change ContinuousOn (Function.uncurry (interAffine (p₁ := p₁) (p₂ := p₂) hγ)) U
    rw [hU_empty]; exact continuousOn_empty _

/-- Global Borel measurability of `Function.uncurry (interAffine hγ)` on
`AffineGrassmannian n p₁ × AffineGrassmannian n p₂`. -/
theorem measurable_interAffine {n p₁ p₂ γ : ℕ} (hγ : γ ≤ n) (hsum : p₁ + p₂ = n + γ) :
    Measurable (Function.uncurry (interAffine (p₁ := p₁) (p₂ := p₂) hγ)) := by
  refine measurable_of_continuousOn_of_eq_on_open (isOpen_transverseAffine n p₁ p₂ (by omega))
    (continuousOn_interAffine hγ hsum) (c := mkOfPoint (Grassmannian.stdCoord n γ hγ) 0)
    fun x hx ↦ interAffine_of_not_sup_eq_top hγ hsum hx

/-- Continuity of `Function.uncurry (interLinear hγ)` on the open transverse locus
`{ (E, L) | E.toAffineSubspace.direction ⊔ L.toSubmodule = ⊤ }`. -/
theorem continuousOn_interLinear {n p q γ : ℕ} (hγ : γ ≤ n) (hsum : p + q = n + γ) :
    ContinuousOn (Function.uncurry (interLinear (p := p) (q := q) hγ))
      {x : AffineGrassmannian n p × Grassmannian n q |
        x.1.toAffineSubspace.direction ⊔ x.2.toSubmodule = ⊤} := by
  let g : AffineGrassmannian n p × Grassmannian n q →
      AffineGrassmannian n p × AffineGrassmannian n q := fun x ↦ (x.1, mkOfPoint x.2 0)
  have hg : Continuous g :=
    continuous_fst.prodMk
      ((continuous_mkOfPoint n q).comp (continuous_snd.prodMk continuous_const))
  refine (continuousOn_interAffine (p₁ := p) (p₂ := q) hγ hsum).comp hg.continuousOn
    fun x hx ↦ ?_
  simp only [Set.mem_ofPred_eq, g]
  rwa [← toSubmodule_directionGrassmannian (mkOfPoint x.2 0), directionGrassmannian_mkOfPoint]

/-- Global Borel measurability of `Function.uncurry (interLinear hγ)` on
`AffineGrassmannian n p × Grassmannian n q`. -/
theorem measurable_interLinear {n p q γ : ℕ} (hγ : γ ≤ n) (hsum : p + q = n + γ) :
    Measurable (Function.uncurry (interLinear (p := p) (q := q) hγ)) := by
  let g : AffineGrassmannian n p × Grassmannian n q →
      AffineGrassmannian n p × AffineGrassmannian n q := fun x ↦ (x.1, mkOfPoint x.2 0)
  have hg : Measurable g :=
    measurable_fst.prodMk
      ((measurable_mkOfPoint n q).comp (measurable_snd.prodMk measurable_const))
  exact (measurable_interAffine hγ hsum).comp hg

/-- $\mathrm{O}(n)$-equivariance of `interAffine` on the transverse locus. -/
theorem orthAct_interAffine_of_sup_eq_top {n p₁ p₂ γ : ℕ} (hγ : γ ≤ n) (hsum : p₁ + p₂ = n + γ)
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) {E₁ : AffineGrassmannian n p₁}
    {E₂ : AffineGrassmannian n p₂}
    (hsup : E₁.toAffineSubspace.direction ⊔ E₂.toAffineSubspace.direction = ⊤) :
    orthAct Q (interAffine hγ E₁ E₂) = interAffine hγ (orthAct Q E₁) (orthAct Q E₂) := by
  let U := MeasureTheory.orthToLinearIsometryEquiv Q
  have hsupQ : (orthAct Q E₁).toAffineSubspace.direction ⊔
      (orthAct Q E₂).toAffineSubspace.direction = ⊤ := by
    rw [← toSubmodule_directionGrassmannian (orthAct Q E₁),
      directionGrassmannian_orthAct, Grassmannian.toSubmodule_orthAct,
      toSubmodule_directionGrassmannian,
      ← toSubmodule_directionGrassmannian (orthAct Q E₂),
      directionGrassmannian_orthAct, Grassmannian.toSubmodule_orthAct,
      toSubmodule_directionGrassmannian,
      ← Submodule.map_sup, hsup, Submodule.map_top, LinearEquiv.range]
  apply SetLike.coe_injective
  rw [coe_orthAct, coe_interAffine_of_sup_eq_top hγ hsum hsup,
    coe_interAffine_of_sup_eq_top hγ hsum hsupQ, coe_orthAct, coe_orthAct]
  exact Set.image_inter U.injective

/-- $\mathrm{SO}(n)$-equivariance of `interAffine` on the transverse locus. -/
theorem rotAct_interAffine_of_sup_eq_top {n p₁ p₂ γ : ℕ} (hγ : γ ≤ n) (hsum : p₁ + p₂ = n + γ)
    (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) {E₁ : AffineGrassmannian n p₁}
    {E₂ : AffineGrassmannian n p₂}
    (hsup : E₁.toAffineSubspace.direction ⊔ E₂.toAffineSubspace.direction = ⊤) :
    rotAct g (interAffine hγ E₁ E₂) = interAffine hγ (rotAct g E₁) (rotAct g E₂) := by
  rw [rotAct_def, rotAct_def, rotAct_def]
  exact orthAct_interAffine_of_sup_eq_top hγ hsum _ hsup

/-- Translation equivariance of `interAffine` on the transverse locus. -/
theorem vadd_interAffine_of_sup_eq_top {n p₁ p₂ γ : ℕ} (hγ : γ ≤ n) (hsum : p₁ + p₂ = n + γ)
    (v : EuclideanSpace ℝ (Fin n)) {E₁ : AffineGrassmannian n p₁} {E₂ : AffineGrassmannian n p₂}
    (hsup : E₁.toAffineSubspace.direction ⊔ E₂.toAffineSubspace.direction = ⊤) :
    vadd v (interAffine hγ E₁ E₂) = interAffine hγ (vadd v E₁) (vadd v E₂) := by
  have hsupv : (vadd v E₁).toAffineSubspace.direction ⊔
      (vadd v E₂).toAffineSubspace.direction = ⊤ := by
    rwa [← toSubmodule_directionGrassmannian (vadd v E₁), directionGrassmannian_vadd,
      toSubmodule_directionGrassmannian,
      ← toSubmodule_directionGrassmannian (vadd v E₂), directionGrassmannian_vadd,
      toSubmodule_directionGrassmannian]
  apply SetLike.coe_injective
  rw [coe_vadd, coe_interAffine_of_sup_eq_top hγ hsum hsup,
    coe_interAffine_of_sup_eq_top hγ hsum hsupv, coe_vadd, coe_vadd]
  exact Set.vadd_set_inter

/-- $\mathrm{O}(n)$-equivariance of `interLinear` on the transverse locus. -/
theorem orthAct_interLinear_of_sup_eq_top {n p q γ : ℕ} (hγ : γ ≤ n) (hsum : p + q = n + γ)
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) {E : AffineGrassmannian n p} {L : Grassmannian n q}
    (hsup : E.toAffineSubspace.direction ⊔ L.toSubmodule = ⊤) :
    orthAct Q (interLinear hγ E L) = interLinear hγ (orthAct Q E) (Grassmannian.orthAct Q L) := by
  have hsup' : E.toAffineSubspace.direction ⊔ (mkOfPoint L 0).toAffineSubspace.direction = ⊤ := by
    rw [← toSubmodule_directionGrassmannian (mkOfPoint L 0), directionGrassmannian_mkOfPoint]
    exact hsup
  rw [interLinear_def, interLinear_def, orthAct_interAffine_of_sup_eq_top hγ hsum Q hsup',
    orthAct_mkOfPoint, map_zero]

/-- $\mathrm{SO}(n)$-equivariance of `interLinear` on the transverse locus. -/
theorem rotAct_interLinear_of_sup_eq_top {n p q γ : ℕ} (hγ : γ ≤ n) (hsum : p + q = n + γ)
    (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) {E : AffineGrassmannian n p}
    {L : Grassmannian n q} (hsup : E.toAffineSubspace.direction ⊔ L.toSubmodule = ⊤) :
    rotAct g (interLinear hγ E L) = interLinear hγ (rotAct g E) (Grassmannian.rotAct g L) := by
  rw [rotAct_def, rotAct_def, Grassmannian.rotAct_def]
  exact orthAct_interLinear_of_sup_eq_top hγ hsum _ hsup

/-- Almost-everywhere transversality `E.toAffineSubspace.direction ⊔ L.toSubmodule = ⊤` for ANY
Borel measure `μ` on `AffineGrassmannian n p` paired with
`Grassmannian.probMeasure n q hq` whenever `p ≤ n`, `q ≤ n`, and `n ≤ p + q`. -/
theorem ae_transverse_prod_probMeasure {n p q : ℕ} (hp : p ≤ n) (hq : q ≤ n) (hpq : n ≤ p + q)
    (μ : Measure (AffineGrassmannian n p)) :
    ∀ᵐ x : AffineGrassmannian n p × Grassmannian n q ∂(μ.prod (Grassmannian.probMeasure n q hq)),
      x.1.toAffineSubspace.direction ⊔ x.2.toSubmodule = ⊤ := by
  have hm : MeasurableSet
      {x : AffineGrassmannian n p × Grassmannian n q |
        x.1.toAffineSubspace.direction ⊔ x.2.toSubmodule = ⊤} :=
    (isOpen_transverseLinear n p q hpq).measurableSet
  rw [ae_iff]
  change (μ.prod (Grassmannian.probMeasure n q hq))
    {x : AffineGrassmannian n p × Grassmannian n q |
      x.1.toAffineSubspace.direction ⊔ x.2.toSubmodule = ⊤}ᶜ = 0
  rw [Measure.prod_apply hm.compl]
  have hzero : ∀ E : AffineGrassmannian n p,
      Grassmannian.probMeasure n q hq (Prod.mk E ⁻¹'
        {x : AffineGrassmannian n p × Grassmannian n q |
          x.1.toAffineSubspace.direction ⊔ x.2.toSubmodule = ⊤}ᶜ) = 0 := fun E ↦ by
    have hae := Grassmannian.ae_transverse_probMeasure hp hq hpq E.directionGrassmannian
    rw [ae_iff] at hae
    convert hae using 2
    ext L
    simp [Set.mem_compl_iff, Set.mem_ofPred_eq, toSubmodule_directionGrassmannian]
  rw [lintegral_congr hzero, lintegral_zero]

/-- Almost-everywhere transversality `E₁.direction ⊔ E₂.direction = ⊤` on
`(measure n p₁ hp₁).prod (measure n p₂ hp₂)` whenever `n ≤ p₁ + p₂`. -/
theorem ae_transverse_measure_prod {n p₁ p₂ : ℕ} (hp₁ : p₁ ≤ n) (hp₂ : p₂ ≤ n)
    (hp : n ≤ p₁ + p₂) :
    ∀ᵐ x : AffineGrassmannian n p₁ × AffineGrassmannian n p₂
        ∂((measure n p₁ hp₁).prod (measure n p₂ hp₂)),
      x.1.toAffineSubspace.direction ⊔ x.2.toAffineSubspace.direction = ⊤ := by
  have hm : MeasurableSet
      {x : AffineGrassmannian n p₁ × AffineGrassmannian n p₂ |
        x.1.toAffineSubspace.direction ⊔ x.2.toAffineSubspace.direction = ⊤} :=
    (isOpen_transverseAffine n p₁ p₂ hp).measurableSet
  rw [ae_iff]
  change ((measure n p₁ hp₁).prod (measure n p₂ hp₂))
    {x : AffineGrassmannian n p₁ × AffineGrassmannian n p₂ |
      x.1.toAffineSubspace.direction ⊔ x.2.toAffineSubspace.direction = ⊤}ᶜ = 0
  rw [Measure.prod_apply hm.compl]
  have hzero : ∀ E₁ : AffineGrassmannian n p₁,
      measure n p₂ hp₂ (Prod.mk E₁ ⁻¹'
        {x : AffineGrassmannian n p₁ × AffineGrassmannian n p₂ |
          x.1.toAffineSubspace.direction ⊔ x.2.toAffineSubspace.direction = ⊤}ᶜ) = 0 := fun E₁ ↦ by
    let s : Set (AffineGrassmannian n p₂) :=
      {E₂ | ¬ E₁.toAffineSubspace.direction ⊔ E₂.toAffineSubspace.direction = ⊤}
    have hs_meas : MeasurableSet s := by
      have heq : s =
          {E₂ : AffineGrassmannian n p₂ |
            0 < subspaceDet E₁.directionGrassmannian.toSubmodule
              E₂.directionGrassmannian.toSubmodule}ᶜ := by
        ext E₂
        simp only [s, Set.mem_compl_iff, Set.mem_ofPred_eq, toSubmodule_directionGrassmannian]
        have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) ≤
            Module.finrank ℝ E₁.toAffineSubspace.direction +
            Module.finrank ℝ E₂.toAffineSubspace.direction := by
          rw [finrank_euclideanSpace_fin, E₁.finrank_direction, E₂.finrank_direction]
          exact hp
        rw [subspaceDet_pos_iff_of_ge hdim, codisjoint_iff]
      rw [heq]
      exact (isOpen_lt continuous_const ((continuous_subspaceDet_grassmannian n p₁ p₂).comp
        (continuous_const.prodMk (continuous_directionGrassmannian n p₂)))).measurableSet.compl
    change measure n p₂ hp₂ s = 0
    rw [← lintegral_indicator_one hs_meas]
    have hm_ind : Measurable (s.indicator (fun _ ↦ (1 : ℝ≥0∞))) :=
      measurable_const.indicator hs_meas
    rw [show (∫⁻ E₂ : AffineGrassmannian n p₂, s.indicator 1 E₂ ∂measure n p₂ hp₂) =
        ∫⁻ E₂ : AffineGrassmannian n p₂, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) E₂ ∂measure n p₂ hp₂
      from rfl]
    rw [lintegral_measure hp₂ hm_ind]
    have hdir_ae : ∀ᵐ L₂ : Grassmannian n p₂ ∂Grassmannian.probMeasure n p₂ hp₂,
        ∫⁻ x : L₂.toSubmoduleᗮ, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (mkOfPoint L₂ x.val) ∂volume =
          0 := by
      filter_upwards [Grassmannian.ae_transverse_probMeasure hp₁ hp₂ hp E₁.directionGrassmannian]
        with L₂ hL₂
      have hcongr : ∀ x : L₂.toSubmoduleᗮ, s.indicator (fun _ ↦ (1 : ℝ≥0∞))
          (mkOfPoint L₂ x.val) = 0 := fun x ↦ by
        refine Set.indicator_of_notMem (fun hmem ↦ ?_) _
        have hnot : E₁.toAffineSubspace.direction ⊔
            (mkOfPoint L₂ x.val).toAffineSubspace.direction = ⊤ := by
          rw [← toSubmodule_directionGrassmannian E₁,
            ← toSubmodule_directionGrassmannian (mkOfPoint L₂ x.val),
            directionGrassmannian_mkOfPoint]
          exact hL₂
        exact hmem hnot
      rw [lintegral_congr hcongr, lintegral_zero]
    exact lintegral_eq_zero_of_ae_eq_zero hdir_ae
  rw [lintegral_congr hzero, lintegral_zero]

end AffineIntersection

end AffineGrassmannian

end EuclideanSpace

end
