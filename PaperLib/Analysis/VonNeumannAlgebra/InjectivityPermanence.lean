module

public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import PaperLib.Analysis.OperatorAlgebraClassification.GroupVonNeumann

import PaperLib.Analysis.CStarAlgebra.Stinespring
import PaperLib.Analysis.OperatorAlgebras.OperatorSpace.ArvesonExtension
import PaperLib.Analysis.OperatorSpace.KadisonSchwarz
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Matrix.Order
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology.Compact
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant

/-!
# Permanence Properties of Von Neumann Algebra Injectivity

This module establishes the fundamental permanence properties of injective concrete von Neumann
algebras acting on complex Hilbert spaces:

* constructing a conditional expectation from a unital completely positive projection via the
  Kadison–Schwarz multiplicative domain;
* invariance of injectivity under `⋆`-isomorphism (representation independence), proved via
  Arveson's extension theorem;
* permanence under point-weak-operator limits of contractive completely positive maps;
* permanence under antiunitary conjugation onto the commutant.

## Main results

* `PaperLib.VonNeumannAlgebra.isInjective_of_ucp_projection`: any unital completely positive map
  on `H →L[ℂ] H` mapping into `M` and fixing `M` pointwise yields injectivity of `M`.
* `PaperLib.VonNeumannAlgebra.IsInjective.of_starAlgEquiv`,
  `PaperLib.VonNeumannAlgebra.isInjective_iff_of_starAlgEquiv`: injectivity of concrete von Neumann
  algebras is invariant under `⋆`-isomorphism.
* `PaperLib.VonNeumannAlgebra.isInjective_of_cp_wot_approx`: weak-operator limit permanence of
  injectivity from directed families of contractive completely positive maps into `M`.
* `PaperLib.VonNeumannAlgebra.IsInjective.commutant_of_antiunitary`: antiunitary conjugation
  permanence of injectivity onto the commutant `M.commutant`.

## References

* J. Tomiyama, *On the projection of norm one in `W*`-algebras*, Proc. Japan Acad. 33 (1957),
  608–612. DOI: `10.3792/pja/1195524885`.
* A. Connes, *Classification of injective factors. Cases `II_1`, `II_∞`, `III_λ`, `λ ≠ 1`*,
  Ann. of Math. (2) 104 (1976), 73–115. DOI: `10.2307/1971057`.
* N. P. Brown and N. Ozawa, *C*-Algebras and Finite-Dimensional Approximations*, Graduate Studies
  in Mathematics 88, American Mathematical Society, 2008. ISBN: `978-0-8218-4381-9`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace Topology
open Filter Metric TauCeti

namespace PaperLib.VonNeumannAlgebra

section Helpers

private def cpComp {A B C : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (g : B →CP C) (f : A →CP B) : A →CP C where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    have h1 : 0 ≤ M.map f := f.map_cstarMatrix_nonneg M hM
    have h2 : 0 ≤ (M.map f).map g := g.map_cstarMatrix_nonneg (M.map f) h1
    convert h2 using 1
    ext i j
    rfl

private lemma cstarMatrix_nonneg_of_tendsto_wot {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {k : ℕ} {α : Type*} {l : Filter α} [l.NeBot]
    {F : α → CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H)}
    {M : CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H)}
    (hF : ∀ a, 0 ≤ F a)
    (hlim : ∀ i j, Tendsto (fun a ↦ ContinuousLinearMapWOT.ofCLM (F a i j)) l
      (𝓝 (ContinuousLinearMapWOT.ofCLM (M i j)))) :
    0 ≤ M := by
  rw [CStarMatrix.nonneg_iff_forall_sum_inner_nonneg]
  intro v
  have htend : Tendsto (fun a ↦ ∑ i : Fin k, ∑ j : Fin k, ⟪v i, F a i j (v j)⟫_ℂ) l
      (𝓝 (∑ i : Fin k, ∑ j : Fin k, ⟪v i, M i j (v j)⟫_ℂ)) :=
    tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_finsetSum Finset.univ fun j _ ↦
        (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp (hlim i j)) (v j) (v i)
  have hmem : ∀ a, (∑ i : Fin k, ∑ j : Fin k, ⟪v i, F a i j (v j)⟫_ℂ) ∈ Set.Ici (0 : ℂ) :=
    fun a ↦ (CStarMatrix.nonneg_iff_forall_sum_inner_nonneg.mp (hF a)) v
  have hisClosed : IsClosed (Set.Ici (0 : ℂ)) := by
    have heq : Set.Ici (0 : ℂ) = {z : ℂ | 0 ≤ z.re ∧ z.im = 0} := by
      ext z; simp [Complex.nonneg_iff, eq_comm]
    rw [heq]
    exact (isClosed_Ici.preimage Complex.continuous_re).inter
      (isClosed_singleton.preimage Complex.continuous_im)
  exact hisClosed.mem_of_tendsto htend (Eventually.of_forall hmem)

end Helpers

section Permanence

variable {H H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- Any unital completely positive map `Φ : (H →L[ℂ] H) →CP (H →L[ℂ] H)` that maps into `M` and
fixes every element of `M` yields a `CStarConditionalExpectation` onto `M`. -/
theorem isInjective_of_ucp_projection {M : VonNeumannAlgebra H}
    (Φ : (H →L[ℂ] H) →CP (H →L[ℂ] H))
    (hmem : ∀ T : H →L[ℂ] H, Φ T ∈ M) (hfix : ∀ b ∈ M, Φ b = b) : M.IsInjective := by
  rw [VonNeumannAlgebra.isInjective_iff_nonempty_subtype]
  have h1 : Φ 1 = 1 := hfix 1 M.one_mem
  have hmd (b : M.toStarSubalgebra) :
      Φ (star (b : H →L[ℂ] H) * b) = star (Φ b) * Φ b ∧
      Φ ((b : H →L[ℂ] H) * star (b : H →L[ℂ] H)) = Φ b * star (Φ b) := by
    refine ⟨?_, ?_⟩
    · rw [hfix _ (mul_mem (star_mem b.property) b.property), hfix _ b.property]
    · rw [hfix _ (mul_mem b.property (star_mem b.property)), hfix _ b.property]
  let φ : (H →L[ℂ] H) →ₗ[ℂ] M.toStarSubalgebra :=
    { toFun := fun T ↦ ⟨Φ T, hmem T⟩
      map_add' := fun T S ↦ Subtype.ext (map_add Φ T S)
      map_smul' := fun c T ↦ Subtype.ext (map_smul Φ c T) }
  exact ⟨{
    toPositiveLinearMap := PositiveLinearMap.mk₀ φ fun T hT ↦
      Subtype.coe_le_coe.mp (by
        change (0 : H →L[ℂ] H) ≤ Φ T
        exact map_nonneg Φ hT)
    map_one' := Subtype.ext h1
    map_mul_left' := fun b T ↦ Subtype.ext <| by
      change Φ ((b : H →L[ℂ] H) * T) = (b : H →L[ℂ] H) * Φ T
      rw [Φ.map_mul_right_of_map_mul_star_self_eq h1 (hmd b).2 T, hfix _ b.property]
    map_mul_right' := fun T b ↦ Subtype.ext <| by
      change Φ (T * (b : H →L[ℂ] H)) = Φ T * (b : H →L[ℂ] H)
      rw [Φ.map_mul_of_map_star_mul_self_eq h1 (hmd b).1 T, hfix _ b.property] }⟩

/-- **Representation independence of injectivity:** if `M₁` and `M₂` are `⋆`-isomorphic concrete
von Neumann algebras and `M₁` is injective, then `M₂` is injective. -/
theorem IsInjective.of_starAlgEquiv {M₁ : VonNeumannAlgebra H₁} {M₂ : VonNeumannAlgebra H₂}
    (h₁ : M₁.IsInjective) (e : M₁ ≃⋆ₐ[ℂ] M₂) : M₂.IsInjective := by
  obtain ⟨E₁⟩ := VonNeumannAlgebra.isInjective_iff_nonempty_subtype.mp h₁
  let θ : M₂.toStarSubalgebra →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁) :=
    M₁.toStarSubalgebra.subtype.comp e.symm.toStarAlgHom
  let θCP : M₂.toStarSubalgebra →CP (H₁ →L[ℂ] H₁) :=
    CompletelyPositiveMap.ofClass θ
  obtain ⟨Ψ, hΨ⟩ :=
    PaperLib.CStarAlgebra.arveson_extension (ι := M₂.toStarSubalgebra.subtype)
      Subtype.val_injective θCP
  let eOutHom : M₁.toStarSubalgebra →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂) :=
    M₂.toStarSubalgebra.subtype.comp e.toStarAlgHom
  let eOut : M₁.toStarSubalgebra →CP (H₂ →L[ℂ] H₂) :=
    CompletelyPositiveMap.ofClass eOutHom
  let Φ : (H₂ →L[ℂ] H₂) →CP (H₂ →L[ℂ] H₂) :=
    cpComp eOut (cpComp E₁.toCompletelyPositiveMap Ψ)
  refine isInjective_of_ucp_projection Φ (fun T ↦ (e (E₁ (Ψ T))).property) (fun b hb ↦ ?_)
  change (e (E₁ (Ψ (M₂.toStarSubalgebra.subtype ⟨b, hb⟩))) : H₂ →L[ℂ] H₂) = b
  rw [hΨ ⟨b, hb⟩]
  change (e (E₁ (M₁.toStarSubalgebra.subtype (e.symm ⟨b, hb⟩))) : H₂ →L[ℂ] H₂) = b
  rw [E₁.map_inclusion, e.apply_symm_apply]

/-- Injectivity is invariant under `⋆`-isomorphism of concrete von Neumann algebras. -/
theorem isInjective_iff_of_starAlgEquiv {M₁ : VonNeumannAlgebra H₁} {M₂ : VonNeumannAlgebra H₂}
    (e : M₁ ≃⋆ₐ[ℂ] M₂) : M₁.IsInjective ↔ M₂.IsInjective :=
  ⟨fun h ↦ IsInjective.of_starAlgEquiv h e, fun h ↦ IsInjective.of_starAlgEquiv h e.symm⟩

/-- **WOT-limit permanence of injectivity:** if a directed family of contractive completely positive
maps into `M` converges point-weakly to the identity on `M`, then `M` is injective. -/
theorem isInjective_of_cp_wot_approx {α : Type*} [Preorder α] [IsDirectedOrder α] [Nonempty α]
    {M : VonNeumannAlgebra H}
    (Φ : α → (H →L[ℂ] H) →CP (H →L[ℂ] H))
    (hmem : ∀ a T, Φ a T ∈ M)
    (hnorm : ∀ a T, ‖Φ a T‖ ≤ ‖T‖)
    (hlim : ∀ b ∈ M, ∀ ξ η : H,
      Tendsto (fun a ↦ ⟪ξ, Φ a b η⟫_ℂ) atTop (𝓝 ⟪ξ, b η⟫_ℂ)) : M.IsInjective := by
  let 𝒰 : Ultrafilter α := Ultrafilter.of atTop
  have h𝒰_le : (𝒰 : Filter α) ≤ atTop := Ultrafilter.of_le atTop
  have hex_lim (T : H →L[ℂ] H) : ∃ S : H →L[ℂ] H, S ∈ M ∧ ‖S‖ ≤ ‖T‖ ∧
      Tendsto (fun a ↦ ContinuousLinearMapWOT.ofCLM (Φ a T)) (𝒰 : Filter α)
        (𝓝 (ContinuousLinearMapWOT.ofCLM S)) := by
    let K : Set (H →WOT[ℂ] H) :=
      ContinuousLinearMapWOT.ofCLM '' ((M : Set (H →L[ℂ] H)) ∩ closedBall (0 : H →L[ℂ] H) ‖T‖)
    have hK_comp : IsCompact K := M.isCompact_image_ofCLM_inter_closedBall 0 ‖T‖
    have hmemK : K ∈ 𝒰.map (fun a ↦ ContinuousLinearMapWOT.ofCLM (Φ a T)) := by
      refine Ultrafilter.mem_map.mpr (Filter.Eventually.of_forall fun a ↦ ?_)
      exact ⟨Φ a T, ⟨hmem a T, mem_closedBall_zero_iff.mpr (hnorm a T)⟩, rfl⟩
    obtain ⟨w, ⟨S, ⟨hSM, hSball⟩, rfl⟩, hw⟩ :=
      hK_comp.ultrafilter_le_nhds _ (le_principal_iff.mpr hmemK)
    exact ⟨S, hSM, mem_closedBall_zero_iff.mp hSball, by rwa [Ultrafilter.coe_map] at hw⟩
  choose Ψfun hΨ_mem hΨ_norm hΨ_lim using hex_lim
  let Ψlin : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H) :=
    { toFun := Ψfun
      map_add' := fun T S ↦ ContinuousLinearMapWOT.ofCLM_injective <|
        tendsto_nhds_unique (hΨ_lim (T + S)) <| by
          simpa only [map_add, ContinuousLinearMapWOT.ofCLM_add] using (hΨ_lim T).add (hΨ_lim S)
      map_smul' := fun c T ↦ ContinuousLinearMapWOT.ofCLM_injective <|
        tendsto_nhds_unique (hΨ_lim (c • T)) <| by
          simpa only [map_smul, ContinuousLinearMapWOT.ofCLM_smul, RingHom.id_apply] using
            (hΨ_lim T).const_smul c }
  let Ψ : (H →L[ℂ] H) →CP (H →L[ℂ] H) :=
    { toLinearMap := Ψlin
      map_cstarMatrix_nonneg' := fun k Y hY ↦
        cstarMatrix_nonneg_of_tendsto_wot (l := (𝒰 : Filter α))
          (F := fun a ↦ Y.map (Φ a)) (fun a ↦ (Φ a).map_cstarMatrix_nonneg Y hY)
          (fun i j ↦ hΨ_lim (Y i j)) }
  refine isInjective_of_ucp_projection Ψ hΨ_mem fun b hb ↦
    ContinuousLinearMap.ext fun η ↦ ext_inner_left ℂ fun ξ ↦ ?_
  have h1 := (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp (hΨ_lim b)) η ξ
  have h2 := (hlim b hb ξ η).mono_left h𝒰_le
  exact tendsto_nhds_unique h1 h2

/-- **Antiunitary conjugation permanence of injectivity:** if `J : H →L⋆[ℂ] H` is an antiunitary
involution (`J ∘ J = 1`, `⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ`) mapping `M` onto `M.commutant`, then
injectivity of `M` implies injectivity of `M.commutant`. -/
theorem IsInjective.commutant_of_antiunitary {M : VonNeumannAlgebra H} (hM : M.IsInjective)
    (J : H →L⋆[ℂ] H) (hJ_inv : ∀ x : H, J (J x) = x)
    (hJ_inner : ∀ x y : H, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ)
    (hJM : ∀ T : H →L[ℂ] H, T ∈ M ↔ (J.comp (T.comp J) : H →L[ℂ] H) ∈ M.commutant) :
    M.commutant.IsInjective := by
  rw [VonNeumannAlgebra.isInjective_iff_nonempty_subtype] at hM ⊢
  obtain ⟨E⟩ := hM
  let conjJ (T : H →L[ℂ] H) : H →L[ℂ] H := J.comp (T.comp J)
  have hconjJ_inv (T : H →L[ℂ] H) : conjJ (conjJ T) = T :=
    ContinuousLinearMap.ext fun x ↦ by simp [conjJ, hJ_inv]
  have hconjJ_add (T S : H →L[ℂ] H) : conjJ (T + S) = conjJ T + conjJ S :=
    ContinuousLinearMap.ext fun x ↦ by simp [conjJ]
  have hconjJ_smul (c : ℂ) (T : H →L[ℂ] H) : conjJ (c • T) = (starRingEnd ℂ c) • conjJ T :=
    ContinuousLinearMap.ext fun x ↦ by simp [conjJ]
  have hconjJ_mul (T S : H →L[ℂ] H) : conjJ (T * S) = conjJ T * conjJ S :=
    ContinuousLinearMap.ext fun x ↦ by
      change J (T (S (J x))) = J (T (J (J (S (J x)))))
      rw [hJ_inv]
  have hconjJ_one : conjJ 1 = 1 :=
    ContinuousLinearMap.ext fun x ↦ by simp [conjJ, hJ_inv]
  have hconjJ_nonneg {T : H →L[ℂ] H} (hT : 0 ≤ T) : 0 ≤ conjJ T := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive,
      ContinuousLinearMap.isPositive_iff_complex] at hT ⊢
    intro x
    have heq : ⟪conjJ T x, x⟫_ℂ = ⟪J x, T (J x)⟫_ℂ := by
      simpa [conjJ, hJ_inv] using hJ_inner (T (J x)) (J x)
    rw [heq, ← inner_conj_symm]
    have ⟨hre, hnn⟩ := hT (J x)
    have hconj : starRingEnd ℂ ⟪T (J x), J x⟫_ℂ = ⟪T (J x), J x⟫_ℂ := by
      rw [← hre]; simp
    rw [hconj]
    exact ⟨hre, hnn⟩
  have hmem_M {S : H →L[ℂ] H} (hS : S ∈ M.commutant) : conjJ S ∈ M :=
    (hJM (conjJ S)).mpr (by change conjJ (conjJ S) ∈ M.commutant; rwa [hconjJ_inv])
  let φ : (H →L[ℂ] H) →ₗ[ℂ] M.commutant.toStarSubalgebra :=
    { toFun := fun T ↦ ⟨conjJ (E (conjJ T)).val, (hJM _).mp (E (conjJ T)).property⟩
      map_add' := fun T S ↦ Subtype.ext <| by
        change conjJ (E (conjJ (T + S))).val = conjJ (E (conjJ T)).val + conjJ (E (conjJ S)).val
        rw [hconjJ_add, map_add]
        exact hconjJ_add (E (conjJ T)).val (E (conjJ S)).val
      map_smul' := fun c T ↦ Subtype.ext <| by
        change conjJ (E (conjJ (c • T))).val = c • conjJ (E (conjJ T)).val
        rw [hconjJ_smul, map_smul, SetLike.val_smul, hconjJ_smul, Complex.conj_conj] }
  exact ⟨{
    toPositiveLinearMap := PositiveLinearMap.mk₀ φ fun T hT ↦
      Subtype.coe_le_coe.mp (by
        have hE_nn : (0 : H →L[ℂ] H) ≤ (E (conjJ T)).val := by
          simpa only [ZeroMemClass.coe_zero] using
            Subtype.coe_le_coe.mpr (map_nonneg E (hconjJ_nonneg hT))
        exact hconjJ_nonneg hE_nn)
    map_one' := Subtype.ext <| by
      change conjJ (E (conjJ 1)).val = 1
      rw [hconjJ_one, map_one E, OneMemClass.coe_one, hconjJ_one]
    map_mul_left' := fun b T ↦ Subtype.ext <| by
      change conjJ (E (conjJ (b.val * T))).val = b.val * conjJ (E (conjJ T)).val
      rw [hconjJ_mul]
      have h1 : (E (conjJ b.val * conjJ T)).val = conjJ b.val * (E (conjJ T)).val :=
        congrArg Subtype.val (E.map_mul_left ⟨conjJ b.val, hmem_M b.property⟩ (conjJ T))
      rw [h1, hconjJ_mul, hconjJ_inv]
    map_mul_right' := fun T b ↦ Subtype.ext <| by
      change conjJ (E (conjJ (T * b.val))).val = conjJ (E (conjJ T)).val * b.val
      rw [hconjJ_mul]
      have h1 : (E (conjJ T * conjJ b.val)).val = (E (conjJ T)).val * conjJ b.val :=
        congrArg Subtype.val (E.map_mul_right (conjJ T) ⟨conjJ b.val, hmem_M b.property⟩)
      rw [h1, hconjJ_mul, hconjJ_inv] }⟩

end Permanence

end PaperLib.VonNeumannAlgebra

end
