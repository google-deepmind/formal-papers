module

public import PaperLib.LinearAlgebra.Projectivization.PseudoArcCoords
public import Mathlib.FieldTheory.Finite.GaloisField

import PaperLib.FieldTheory.Finite.DicksonAlgebra
import PaperLib.LinearAlgebra.Projectivization.EvenOvalRigid
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Even-Characteristic Prime-Degree Pseudo-Oval Extension

This module proves that every finite pseudo-oval of `(h - 1)`-spaces over a finite field `F` of
even order `q := |F| > 2` and prime extension degree `h := [E : F] ≥ 3` whose projections from all
members lie in Desarguesian spreads modeled on `E^2` is itself contained in a Desarguesian spread
modeled on `E^3`, together with a concrete `65`-element pseudo-oval witness over `GaloisField 2 2`
in cubic degree `E = GaloisField 2 6`, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Subfield embeddings from coordinate projections
   (`PaperLib.Projectivization.exists_even_pseudoOval_proj_embeddings`)**: transporting the
   projections from `π i₂`, `π i₁`, and `π k` (`k ∉ {i₀, i₁, i₂}`) to `E × E` yields an
   `F`-linear automorphism `β : E ≃ₗ[F] E` and `F`-algebra embeddings
   `ψ₁, ψ_k : E →ₐ[F] Module.End F E` containing the trace-adjoint maps `g_i`, `L_{c(i)⁻¹} ∘ g_i`,
   and `L_{c(k)} ∘ L_{(c(k) - c(i))⁻¹} ∘ (g_k - g_i) ∘ g_k⁻¹`.
2. **Missing-slope completion in characteristic `2`
   (`PaperLib.Projectivization.exists_even_pseudoOval_subspaces_completed`)**: using Wilson's
   missing-unit product in characteristic `2`, the coordinate bijection `ψ : E ≃ E` and
   `h`-dimensional `F`-subspaces `W₀`, `W_{c(k)}` complete across the unique missing slope
   `c_∞ ∈ Eˣ \ c(ι')`.
3. **Rottey–Van de Voorde–Thas prime-degree even-characteristic spread extension
   (`PaperLib.Projectivization.exists_isDesarguesianSpread_of_even_pseudoOval_proj`)**: if the
   `q`-linearized expansion of `β` had at least two nonzero terms, extracting two coefficients over
   `W_k` produces linearized difference-quotient relations contradicting
   `PaperLib.FiniteField.not_exists_semilinear_qLinearized_pow_rel`; hence
   `β(x) = b_{r₀} x^{q^{r₀}}`, `g_i = f_i` are `E`-multiplications, and `π` lies in a Desarguesian
   spread over `E^3`.
4. **Concrete `GF(4)` / `GF(64)` witness
   (`PaperLib.Projectivization.exists_isPseudoOval_proj_conic_galoisField_two_two_cube`)**:
   lifting the `65` points of `x₀ x₂ + x₁^2 = 0` over `GF(64)` produces a `65`-element pseudo-oval
   of planes satisfying all spread-projection hypotheses.

## Main results

* `PaperLib.Projectivization.exists_even_pseudoOval_proj_embeddings`
* `PaperLib.Projectivization.exists_even_pseudoOval_subspaces_completed`
* `PaperLib.Projectivization.exists_isDesarguesianSpread_of_even_pseudoOval_proj`
* `PaperLib.Projectivization.exists_isPseudoOval_proj_conic_galoisField_two_two_cube`

## References

* S. Rottey and G. Van de Voorde, *Pseudo-ovals in even characteristic and ovoidal Laguerre planes*,
  J. Combin. Theory Ser. A **129** (2015), 105–121.
* J. A. Thas, *Regular pseudo-hyperovals and regular pseudo-ovals in even characteristic*,
  Innov. Incidence Geom. **17** (2019), no. 2, 77–84.
* Sam Adriaensen, Simeon Ball, *On additive MDS codes with linear projections*, arXiv:2209.09767
  (2022) (CC BY 4.0).
-/

public section

open Projectivization FiniteField LinearMap
open scoped LinearAlgebra.Projectivization

namespace PaperLib

open PaperLib.LinearMap PaperLib.FiniteField

namespace Projectivization

/-! ### 1. Subfield embeddings from the coordinate projections -/

section ProjEmbeddings

private lemma conjLmulAlgHom_eq_of_proj_map
    {F E V ι R : Type*} [Field F] [Field E] [Finite E] [Algebra F E]
    [AddCommGroup V] [Module F V]
    {π : ι → Submodule F V} {m : ι}
    (hSm : ∃ S' : Set (Submodule F (V ⧸ π m)),
      IsDesarguesianSpread E 2 S' ∧ Set.range (projSystemProj π m) ⊆ S')
    (Φ : (Fin 3 → E) ≃ₗ[F] V)
    (M : (Fin 3 → E) →ₗ[F] (E × E))
    (hM_surj : Function.Surjective M)
    (hM_ker : ∀ v : Fin 3 → E, M v = 0 ↔ Φ v ∈ π m)
    {j₀ j₁ j₃ : ι} (hj₀ : j₀ ≠ m) (hj₁ : j₁ ≠ m) (hj₃ : j₃ ≠ m)
    (h₀ : ((π j₀).comap Φ.toLinearMap).map M = range (inl F E E))
    (h₁ : ((π j₁).comap Φ.toLinearMap).map M = range (inr F E E))
    (h₃ : ((π j₃).comap Φ.toLinearMap).map M = range (prod (1 : Module.End F E) 1))
    (idx : R → ι) (hidx : ∀ r : R, idx r ≠ m) (U : R → Module.End F E)
    (hU : ∀ r : R, ((π (idx r)).comap Φ.toLinearMap).map M =
      range (prod (U r) 1 : E →ₗ[F] E × E)) :
    ∃ β : E ≃ₗ[F] E, ∀ r : R, (U r).traceAdjoint ∈ Set.range (conjLmulAlgHom β) := by
  have : FiniteDimensional F E := Module.Finite.of_finite
  let M_V : V →ₗ[F] (E × E) := M.comp Φ.symm.toLinearMap
  have hM_V_ker : ∀ x : V, M_V x = 0 ↔ x ∈ π m := fun x ↦ by
    change M (Φ.symm x) = 0 ↔ x ∈ π m
    rw [hM_ker, Φ.apply_symm_apply]
  let qM : (V ⧸ π m) →ₗ[F] (E × E) :=
    (π m).liftQ M_V fun x hx ↦ mem_ker.mpr ((hM_V_ker x).mpr hx)
  have hqM_inj : Function.Injective qM := (injective_iff_map_eq_zero qM).mpr fun q hq ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (π m) q
    exact (Submodule.Quotient.mk_eq_zero (π m)).mpr ((hM_V_ker x).mp hq)
  have hqM_surj : Function.Surjective qM := fun p ↦ by
    obtain ⟨v, rfl⟩ := hM_surj p
    exact ⟨(π m).mkQ (Φ v), by
      change M_V (Φ v) = M v
      simp [M_V]⟩
  let θ : (V ⧸ π m) ≃ₗ[F] (E × E) := LinearEquiv.ofBijective qM ⟨hqM_inj, hqM_surj⟩
  have hθ_map : ∀ j : ι, (hj : j ≠ m) →
      (projSystemProj π m ⟨j, hj⟩).map θ.toLinearMap = ((π j).comap Φ.toLinearMap).map M :=
    fun j hj ↦ by
      ext p
      simp only [projSystemProj_apply, Submodule.mem_map, Submodule.mem_comap,
          LinearEquiv.coe_toLinearMap]
      constructor
      · rintro ⟨q, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨Φ.symm x, by simpa using hx, ?_⟩
        change M_V x = qM ((π m).mkQ x)
        rw [Submodule.mkQ_apply]
        exact (Submodule.liftQ_apply _ _ _).symm
      · rintro ⟨v, hv, rfl⟩
        refine ⟨(π m).mkQ (Φ v), ⟨Φ v, hv, rfl⟩, ?_⟩
        change qM ((π m).mkQ (Φ v)) = M v
        rw [Submodule.mkQ_apply, Submodule.liftQ_apply]
        simp [M_V]
  obtain ⟨S', hS', hsub⟩ := hSm
  obtain ⟨e, he⟩ := (isDesarguesianSpread_iff E).mp hS'
  let S_prod : Set (Submodule F (E × E)) := (Submodule.map θ.toLinearMap) '' S'
  have hS_prod : IsDesarguesianSpread E 2 S_prod := by
    rw [isDesarguesianSpread_iff E]
    refine ⟨e.trans θ, ?_⟩
    ext T
    simp only [S_prod, Set.mem_image, he]
    constructor
    · rintro ⟨_, ⟨W, hW, rfl⟩, rfl⟩
      exact ⟨W, hW, by rw [← Submodule.map_comp]; rfl⟩
    · rintro ⟨W, hW, rfl⟩
      exact ⟨W.map e.toLinearMap, ⟨W, hW, rfl⟩, by rw [← Submodule.map_comp]; rfl⟩
  have hmem_prod : ∀ j : ι, (hj : j ≠ m) →
      ((π j).comap Φ.toLinearMap).map M ∈ S_prod := fun j hj ↦ by
    rw [← hθ_map j hj]
    exact ⟨projSystemProj π m ⟨j, hj⟩, hsub ⟨⟨j, hj⟩, rfl⟩, rfl⟩
  have hlinl : range (inl F E E) ∈ S_prod := h₀ ▸ hmem_prod j₀ hj₀
  have hlinr : range (inr F E E) ∈ S_prod := h₁ ▸ hmem_prod j₁ hj₁
  have hdiag : range (prod (1 : Module.End F E) 1 : E →ₗ[F] E × E) ∈ S_prod :=
    h₃ ▸ hmem_prod j₃ hj₃
  have hgraph : ∀ r : R, range (prod (U r) 1 : E →ₗ[F] E × E) ∈ S_prod := fun r ↦
    hU r ▸ hmem_prod (idx r) (hidx r)
  obtain ⟨φ, hφ⟩ := exists_linearEquiv_algHom_of_subsetDesarguesianSpread_prod (F := F) (E := E)
    (W := E) rfl U ⟨S_prod, hS_prod, hlinl, hlinr, hdiag, hgraph⟩
  refine ⟨traceAdjointEquiv φ.symm, fun r ↦ ?_⟩
  obtain ⟨α, hα⟩ := hφ r
  refine ⟨α, ?_⟩
  rw [← traceAdjoint_conjLmulAlgHom, hα]

/-- **Subfield embeddings from coordinate projections**: in the coordinate normalization of a
parameter-`3` finite pseudo-arc whose projections from every member lie in Desarguesian spreads
modeled on `E^2`, the trace adjoints `g_i := (f_i).traceAdjoint` satisfy:
1. `g_i ∈ Set.range (conjLmulAlgHom β)` for some `β : E ≃ₗ[F] E`;
2. `L_{c(i)⁻¹} ∘ g_i ∈ Set.range ψ₁` for some `ψ₁ : E →ₐ[F] Module.End F E`;
3. for every `k ∉ {i₀, i₁, i₂}`, `g_k` is an automorphism `gk : E ≃ₗ[F] E` and
   `L_{c(k)} ∘ L_{(c(k) - c(i))⁻¹} ∘ (g_k - g_i) ∘ g_k⁻¹ ∈ Set.range ψ_k` for some
   `ψ_k : E →ₐ[F] Module.End F E`. -/
theorem exists_even_pseudoOval_proj_embeddings
    {F E V ι : Type*} [Field F] [Field E] [Finite E] [Algebra F E]
    [AddCommGroup V] [Module F V]
    {π : ι → Submodule F V}
    (hπ : IsPseudoArc (Module.finrank F E) 3 π)
    (hproj : ∀ k : ι, ∃ S' : Set (Submodule F (V ⧸ π k)),
      IsDesarguesianSpread E 2 S' ∧ Set.range (projSystemProj π k) ⊆ S')
    {i₀ i₁ i₂ i₃ : ι} (hi₀₁ : i₀ ≠ i₁) (hi₀₂ : i₀ ≠ i₂) (hi₀₃ : i₀ ≠ i₃)
    (hi₁₂ : i₁ ≠ i₂) (hi₁₃ : i₁ ≠ i₃) (hi₂₃ : i₂ ≠ i₃)
    (Φ : (Fin 3 → E) ≃ₗ[F] V) (c : ι → E) (f : ι → (E →ₗ[F] E))
    (hπ₀ : π i₀ = ((Submodule.span E {![0, 0, 1]}).restrictScalars F).map Φ.toLinearMap)
    (hπ₁ : π i₁ = ((Submodule.span E {![1, 0, 0]}).restrictScalars F).map Φ.toLinearMap)
    (hπ₂ : π i₂ = ((Submodule.span E {![0, 1, 0]}).restrictScalars F).map Φ.toLinearMap)
    (hc_i₃ : c i₃ = 1) (hf_i₃ : f i₃ = 1)
    (hc_ne : ∀ i, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → c i ≠ 0)
    (hc_inj : ∀ i j, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → j ≠ i₀ → j ≠ i₁ → j ≠ i₂ → i ≠ j → c i ≠ c j)
    (hmem : ∀ i, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → ∀ v : Fin 3 → E,
      Φ v ∈ π i ↔ v 1 = c i * v 0 ∧ v 2 = f i (v 0)) :
    let g : ι → (E →ₗ[F] E) := fun i ↦ (f i).traceAdjoint
    (∃ β : E ≃ₗ[F] E,
      ∀ i, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → g i ∈ Set.range (conjLmulAlgHom β)) ∧
    (∃ ψ₁ : E →ₐ[F] Module.End F E,
      ∀ i, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ →
        (Algebra.lmul F E (c i)⁻¹).comp (g i) ∈ Set.range ψ₁) ∧
    (∀ k, k ≠ i₀ → k ≠ i₁ → k ≠ i₂ →
      ∃ (gk : E ≃ₗ[F] E) (ψk : E →ₐ[F] Module.End F E),
        gk.toLinearMap = g k ∧
        ∀ i, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → i ≠ k →
          (Algebra.lmul F E (c k)).comp
            ((Algebra.lmul F E (c k - c i)⁻¹).comp ((g k - g i).comp gk.symm.toLinearMap)) ∈
              Set.range ψk) := by
  classical
  intro g
  obtain ⟨_, hf_inj, _, _, _, _, _⟩ :=
    traceAdjoint_injectivity_props hπ hi₁₂ Φ c f hπ₁ hπ₂ hf_i₃ hc_ne hc_inj hmem
  have hmem₀ : ∀ v : Fin 3 → E, Φ v ∈ π i₀ ↔ v 0 = 0 ∧ v 1 = 0 := fun v ↦ by
    rw [hπ₀, Submodule.mem_map]
    constructor
    · rintro ⟨w, hw, hweq⟩
      obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp hw
      have hv : w = v := Φ.injective hweq
      rw [hv] at hz
      rw [← hz]
      exact ⟨by simp, by simp⟩
    · rintro ⟨hv0, hv1⟩
      refine ⟨![0, 0, v 2], Submodule.mem_span_singleton.mpr ⟨v 2, by
        ext t; fin_cases t <;> simp⟩, congrArg Φ ?_⟩
      ext t; fin_cases t <;> simp [hv0, hv1]
  have hmem₁ : ∀ v : Fin 3 → E, Φ v ∈ π i₁ ↔ v 1 = 0 ∧ v 2 = 0 := fun v ↦ by
    rw [hπ₁, Submodule.mem_map]
    constructor
    · rintro ⟨w, hw, hweq⟩
      obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.mp hw
      have hv : w = v := Φ.injective hweq
      rw [hv] at hx
      rw [← hx]
      exact ⟨by simp, by simp⟩
    · rintro ⟨hv1, hv2⟩
      refine ⟨![v 0, 0, 0], Submodule.mem_span_singleton.mpr ⟨v 0, by
        ext t; fin_cases t <;> simp⟩, congrArg Φ ?_⟩
      ext t; fin_cases t <;> simp [hv1, hv2]
  have hmem₂ : ∀ v : Fin 3 → E, Φ v ∈ π i₂ ↔ v 0 = 0 ∧ v 2 = 0 := fun v ↦ by
    rw [hπ₂, Submodule.mem_map]
    constructor
    · rintro ⟨w, hw, hweq⟩
      obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.mp hw
      have hv : w = v := Φ.injective hweq
      rw [hv] at hy
      rw [← hy]
      exact ⟨by simp, by simp⟩
    · rintro ⟨hv0, hv2⟩
      refine ⟨![0, v 1, 0], Submodule.mem_span_singleton.mpr ⟨v 1, by
        ext t; fin_cases t <;> simp⟩, congrArg Φ ?_⟩
      ext t; fin_cases t <;> simp [hv0, hv2]
  have hmem₃ : ∀ v : Fin 3 → E, Φ v ∈ π i₃ ↔ v 1 = v 0 ∧ v 2 = v 0 := fun v ↦ by
    rw [hmem i₃ hi₀₃.symm hi₁₃.symm hi₂₃.symm v, hc_i₃, hf_i₃, one_mul, one_apply_eq_self]
  let RAll := {i : ι // i ≠ i₀ ∧ i ≠ i₁ ∧ i ≠ i₂}
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: projection from π i₂
    let M₂ : (Fin 3 → E) →ₗ[F] (E × E) := (proj (2 : Fin 3)).prod (proj (0 : Fin 3))
    have hM₂_surj : Function.Surjective M₂ := fun ⟨a, b⟩ ↦
      ⟨![b, 0, a], by ext <;> simp [M₂]⟩
    have hM₂_ker : ∀ v : Fin 3 → E, M₂ v = 0 ↔ Φ v ∈ π i₂ := fun v ↦ by
      rw [hmem₂ v, Prod.ext_iff]
      exact and_comm
    have hM₂_₀ : ((π i₀).comap Φ.toLinearMap).map M₂ = range (inl F E E) := by
      ext ⟨a, b⟩
      simp only [Submodule.mem_map, Submodule.mem_comap, mem_range, inl_apply, Prod.ext_iff]
      constructor
      · rintro ⟨v, hv, rfl, rfl⟩
        exact ⟨v 2, rfl, ((hmem₀ v).mp hv).1.symm⟩
      · rintro ⟨z, rfl, rfl⟩
        exact ⟨![0, 0, z], (hmem₀ _).mpr ⟨by simp, by simp⟩, by simp [M₂]⟩
    have hM₂_₁ : ((π i₁).comap Φ.toLinearMap).map M₂ = range (inr F E E) := by
      ext ⟨a, b⟩
      simp only [Submodule.mem_map, Submodule.mem_comap, mem_range, inr_apply, Prod.ext_iff]
      constructor
      · rintro ⟨v, hv, rfl, rfl⟩
        exact ⟨v 0, ((hmem₁ v).mp hv).2.symm, rfl⟩
      · rintro ⟨x, rfl, rfl⟩
        exact ⟨![x, 0, 0], (hmem₁ _).mpr ⟨by simp, by simp⟩, by simp [M₂]⟩
    have hM₂_₃ : ((π i₃).comap Φ.toLinearMap).map M₂ = range (prod (1 : Module.End F E) 1) := by
      ext ⟨a, b⟩
      simp only [Submodule.mem_map, Submodule.mem_comap, mem_range, LinearMap.prod_apply,
        Function.prod_apply, one_apply_eq_self, Prod.ext_iff]
      constructor
      · rintro ⟨v, hv, rfl, rfl⟩
        exact ⟨v 0, ((hmem₃ v).mp hv).2.symm, rfl⟩
      · rintro ⟨x, rfl, rfl⟩
        exact ⟨![x, x, x], (hmem₃ _).mpr ⟨rfl, rfl⟩, by simp [M₂]⟩
    have hM₂_U : ∀ r : RAll, ((π r.val).comap Φ.toLinearMap).map M₂ =
        range (prod (f r.val) 1 : E →ₗ[F] E × E) := fun r ↦ by
      ext ⟨a, b⟩
      simp only [Submodule.mem_map, Submodule.mem_comap, mem_range, LinearMap.prod_apply,
        Function.prod_apply, one_apply_eq_self, Prod.ext_iff]
      constructor
      · rintro ⟨v, hv, rfl, rfl⟩
        exact ⟨v 0, ((hmem r.val r.property.1 r.property.2.1 r.property.2.2 v).mp hv).2.symm, rfl⟩
      · rintro ⟨x, rfl, rfl⟩
        exact ⟨![x, c r.val * x, f r.val x],
          (hmem r.val r.property.1 r.property.2.1 r.property.2.2 _).mpr ⟨rfl, rfl⟩, by simp [M₂]⟩
    obtain ⟨β, hβ⟩ := conjLmulAlgHom_eq_of_proj_map (hproj i₂) Φ M₂ hM₂_surj hM₂_ker
      hi₀₂ hi₁₂ hi₂₃.symm hM₂_₀ hM₂_₁ hM₂_₃ Subtype.val (fun r ↦ r.property.2.2)
          (fun r ↦ f r.val) hM₂_U
    exact ⟨β, fun i hi₀ hi₁ hi₂ ↦ hβ ⟨i, hi₀, hi₁, hi₂⟩⟩
  · -- Part 2: projection from π i₁
    let M₁ : (Fin 3 → E) →ₗ[F] (E × E) := (proj (2 : Fin 3)).prod (proj (1 : Fin 3))
    have hM₁_surj : Function.Surjective M₁ := fun ⟨a, b⟩ ↦
      ⟨![0, b, a], by ext <;> simp [M₁]⟩
    have hM₁_ker : ∀ v : Fin 3 → E, M₁ v = 0 ↔ Φ v ∈ π i₁ := fun v ↦ by
      rw [hmem₁ v, Prod.ext_iff]
      exact and_comm
    have hM₁_₀ : ((π i₀).comap Φ.toLinearMap).map M₁ = range (inl F E E) := by
      ext ⟨a, b⟩
      simp only [Submodule.mem_map, Submodule.mem_comap, mem_range, inl_apply, Prod.ext_iff]
      constructor
      · rintro ⟨v, hv, rfl, rfl⟩
        exact ⟨v 2, rfl, ((hmem₀ v).mp hv).2.symm⟩
      · rintro ⟨z, rfl, rfl⟩
        exact ⟨![0, 0, z], (hmem₀ _).mpr ⟨by simp, by simp⟩, by simp [M₁]⟩
    have hM₁_₂ : ((π i₂).comap Φ.toLinearMap).map M₁ = range (inr F E E) := by
      ext ⟨a, b⟩
      simp only [Submodule.mem_map, Submodule.mem_comap, mem_range, inr_apply, Prod.ext_iff]
      constructor
      · rintro ⟨v, hv, rfl, rfl⟩
        exact ⟨v 1, ((hmem₂ v).mp hv).2.symm, rfl⟩
      · rintro ⟨y, rfl, rfl⟩
        exact ⟨![0, y, 0], (hmem₂ _).mpr ⟨by simp, by simp⟩, by simp [M₁]⟩
    have hM₁_₃ : ((π i₃).comap Φ.toLinearMap).map M₁ = range (prod (1 : Module.End F E) 1) := by
      ext ⟨a, b⟩
      simp only [Submodule.mem_map, Submodule.mem_comap, mem_range, LinearMap.prod_apply,
        Function.prod_apply, one_apply_eq_self, Prod.ext_iff]
      constructor
      · rintro ⟨v, hv, rfl, rfl⟩
        have h3 := (hmem₃ v).mp hv
        exact ⟨v 1, (h3.2.trans h3.1.symm).symm, rfl⟩
      · rintro ⟨x, rfl, rfl⟩
        exact ⟨![x, x, x], (hmem₃ _).mpr ⟨rfl, rfl⟩, by simp [M₁]⟩
    let U₁ : RAll → Module.End F E := fun r ↦ (f r.val).comp (Algebra.lmul F E (c r.val)⁻¹)
    have hM₁_U : ∀ r : RAll, ((π r.val).comap Φ.toLinearMap).map M₁ =
        range (prod (U₁ r) 1 : E →ₗ[F] E × E) := fun r ↦ by
      have hcr : c r.val ≠ 0 := hc_ne r.val r.property.1 r.property.2.1 r.property.2.2
      ext ⟨a, b⟩
      simp only [Submodule.mem_map, Submodule.mem_comap, mem_range, LinearMap.prod_apply,
        Function.prod_apply, one_apply_eq_self, Prod.ext_iff]
      constructor
      · rintro ⟨v, hv, rfl, rfl⟩
        obtain ⟨hv1, hv2⟩ := (hmem r.val r.property.1 r.property.2.1 r.property.2.2 v).mp hv
        refine ⟨v 1, ?_, rfl⟩
        simp only [U₁, comp_apply, Algebra.coe_lmul_eq_mul, mul_apply']
        rw [hv1, ← mul_assoc, inv_mul_cancel₀ hcr, one_mul]
        exact hv2.symm
      · rintro ⟨y, rfl, rfl⟩
        refine ⟨![(c r.val)⁻¹ * y, y, U₁ r y],
            (hmem r.val r.property.1 r.property.2.1 r.property.2.2 _).mpr ?_,
          by simp [M₁]⟩
        exact ⟨by simp [← mul_assoc, mul_inv_cancel₀ hcr], by simp [U₁, Algebra.coe_lmul_eq_mul]⟩
    obtain ⟨β₁, hβ₁⟩ := conjLmulAlgHom_eq_of_proj_map (hproj i₁) Φ M₁ hM₁_surj hM₁_ker
      hi₀₁ hi₁₂.symm hi₁₃.symm hM₁_₀ hM₁_₂ hM₁_₃ Subtype.val (fun r ↦ r.property.2.1) U₁ hM₁_U
    refine ⟨conjLmulAlgHom β₁, fun i hi₀ hi₁ hi₂ ↦ ?_⟩
    have hta : (U₁ ⟨i, hi₀, hi₁, hi₂⟩).traceAdjoint = (Algebra.lmul F E (c i)⁻¹).comp (g i) := by
      simp only [U₁, g, traceAdjoint_comp, traceAdjoint_lmul]
    rw [← hta]
    exact hβ₁ ⟨i, hi₀, hi₁, hi₂⟩
  · -- Part 3: projection from π k for k ∉ {i₀, i₁, i₂}
    intro k hk₀ hk₁ hk₂
    have hfk_bij : Function.Bijective (f k) :=
      ⟨hf_inj k hk₀ hk₁ hk₂, Finite.injective_iff_surjective.mp (hf_inj k hk₀ hk₁ hk₂)⟩
    let fkEquiv : E ≃ₗ[F] E := LinearEquiv.ofBijective (f k) hfk_bij
    let gk : E ≃ₗ[F] E := traceAdjointEquiv fkEquiv
    have hgk_coe : gk.toLinearMap = g k := rfl
    let M_k : (Fin 3 → E) →ₗ[F] (E × E) :=
      LinearMap.prod
        ((proj (0 : Fin 3) : (Fin 3 → E) →ₗ[F] E) -
          fkEquiv.symm.toLinearMap.comp (proj (2 : Fin 3)))
        ((proj (0 : Fin 3) : (Fin 3 → E) →ₗ[F] E) -
          (Algebra.lmul F E (c k)⁻¹).comp (proj (1 : Fin 3)))
    have hck : c k ≠ 0 := hc_ne k hk₀ hk₁ hk₂
    have hM_k_surj : Function.Surjective M_k := fun ⟨a, b⟩ ↦ by
      refine ⟨![a, c k * (a - b), 0], Prod.ext ?_ ?_⟩
      · simp [M_k]
      · simp only [M_k, LinearMap.prod_apply, Function.prod_apply, LinearMap.sub_apply, proj_apply,
          comp_apply, Algebra.coe_lmul_eq_mul, mul_apply', Matrix.cons_val_zero,
          Matrix.cons_val_one]
        rw [← mul_assoc, inv_mul_cancel₀ hck, one_mul]
        ring
    have hM_k_ker : ∀ v : Fin 3 → E, M_k v = 0 ↔ Φ v ∈ π k := fun v ↦ by
      rw [hmem k hk₀ hk₁ hk₂ v, Prod.ext_iff]
      simp only [M_k, LinearMap.prod_apply, Function.prod_apply, LinearMap.sub_apply, proj_apply,
        comp_apply, LinearEquiv.coe_toLinearMap, Algebra.coe_lmul_eq_mul, mul_apply', Prod.fst_zero,
        Prod.snd_zero, sub_eq_zero]
      constructor
      · rintro ⟨h02, h01⟩
        refine ⟨?_, ?_⟩
        · have h1 : c k * v 0 = c k * ((c k)⁻¹ * v 1) := congrArg (c k * ·) h01
          rw [← mul_assoc, mul_inv_cancel₀ hck, one_mul] at h1
          exact h1.symm
        · exact ((congrArg fkEquiv h02).trans (fkEquiv.apply_symm_apply (v 2))).symm
      · rintro ⟨hv1, hv2⟩
        refine ⟨?_, ?_⟩
        · rw [show v 2 = fkEquiv (v 0) from hv2, fkEquiv.symm_apply_apply]
        · rw [hv1, ← mul_assoc, inv_mul_cancel₀ hck, one_mul]
    have hM_k_₀ : ((π i₀).comap Φ.toLinearMap).map M_k = range (inl F E E) := by
      ext ⟨a, b⟩
      simp only [Submodule.mem_map, Submodule.mem_comap, mem_range, inl_apply, Prod.ext_iff]
      constructor
      · rintro ⟨v, hv, rfl, rfl⟩
        obtain ⟨hv0, hv1⟩ := (hmem₀ v).mp hv
        refine ⟨-fkEquiv.symm (v 2), by simp [M_k, hv0], by simp [M_k, hv0, hv1]⟩
      · rintro ⟨a, rfl, rfl⟩
        refine ⟨![0, 0, fkEquiv (-a)], (hmem₀ _).mpr ⟨by simp, by simp⟩,
          by simp [M_k], by simp [M_k]⟩
    have hM_k_₂ : ((π i₂).comap Φ.toLinearMap).map M_k = range (inr F E E) := by
      ext ⟨a, b⟩
      simp only [Submodule.mem_map, Submodule.mem_comap, mem_range, inr_apply, Prod.ext_iff]
      constructor
      · rintro ⟨v, hv, rfl, rfl⟩
        obtain ⟨hv0, hv2⟩ := (hmem₂ v).mp hv
        refine ⟨-(c k)⁻¹ * v 1, by simp [M_k, hv0, hv2],
          by simp [M_k, hv0, Algebra.coe_lmul_eq_mul, neg_mul]⟩
      · rintro ⟨b, rfl, rfl⟩
        refine ⟨![0, -(c k * b), 0], (hmem₂ _).mpr ⟨by simp, by simp⟩, by simp [M_k],
          by simp [M_k, Algebra.coe_lmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hck]⟩
    have hM_k_₁ : ((π i₁).comap Φ.toLinearMap).map M_k = range (prod (1 : Module.End F E) 1) := by
      ext ⟨a, b⟩
      simp only [Submodule.mem_map, Submodule.mem_comap, mem_range, LinearMap.prod_apply,
        Function.prod_apply, one_apply_eq_self, Prod.ext_iff]
      constructor
      · rintro ⟨v, hv, rfl, rfl⟩
        obtain ⟨hv1, hv2⟩ := (hmem₁ v).mp hv
        exact ⟨v 0, by simp [M_k, hv2], by simp [M_k, hv1]⟩
      · rintro ⟨x, rfl, rfl⟩
        exact ⟨![x, 0, 0], (hmem₁ _).mpr ⟨by simp, by simp⟩, by simp [M_k], by simp [M_k]⟩
    let Rk := {i : ι // i ≠ i₀ ∧ i ≠ i₁ ∧ i ≠ i₂ ∧ i ≠ k}
    let Uk : Rk → Module.End F E := fun r ↦
      fkEquiv.symm.toLinearMap.comp
        ((f k - f r.val).comp
          ((Algebra.lmul F E (c k - c r.val)⁻¹).comp (Algebra.lmul F E (c k))))
    have hM_k_U : ∀ r : Rk, ((π r.val).comap Φ.toLinearMap).map M_k =
        range (prod (Uk r) 1 : E →ₗ[F] E × E) := fun r ↦ by
      have hdiff : c k - c r.val ≠ 0 :=
        sub_ne_zero.mpr (hc_inj k r.val hk₀ hk₁ hk₂ r.property.1 r.property.2.1 r.property.2.2.1
            r.property.2.2.2.symm)
      ext ⟨a, b⟩
      simp only [Submodule.mem_map, Submodule.mem_comap, mem_range, LinearMap.prod_apply,
        Function.prod_apply, one_apply_eq_self, Prod.ext_iff]
      constructor
      · rintro ⟨v, hv, rfl, rfl⟩
        obtain ⟨hv1, hv2⟩ := (hmem r.val r.property.1 r.property.2.1 r.property.2.2.1 v).mp hv
        have hsnd : (M_k v).2 = (c k)⁻¹ * (c k - c r.val) * v 0 := by
          change v 0 - (c k)⁻¹ * v 1 = (c k)⁻¹ * (c k - c r.val) * v 0
          rw [hv1]
          field_simp [hck]
        refine ⟨(c k)⁻¹ * (c k - c r.val) * v 0, ?_, hsnd.symm⟩
        have harg : (c k - c r.val)⁻¹ * (c k * ((c k)⁻¹ * (c k - c r.val) * v 0)) = v 0 := by
          field_simp [hck, hdiff]
        change fkEquiv.symm ((f k - f r.val) ((c k - c r.val)⁻¹ *
          (c k * ((c k)⁻¹ * (c k - c r.val) * v 0)))) = v 0 - fkEquiv.symm (v 2)
        rw [harg, LinearMap.sub_apply, map_sub,
          show f k (v 0) = fkEquiv (v 0) from rfl, fkEquiv.symm_apply_apply, hv2]
      · rintro ⟨w, rfl, rfl⟩
        let v₀ : E := c k * ((c k - c r.val)⁻¹ * w)
        refine ⟨![v₀, c r.val * v₀, f r.val v₀],
          (hmem r.val r.property.1 r.property.2.1 r.property.2.2.1 _).mpr ⟨rfl, rfl⟩, ?_, ?_⟩
        · have harg : (c k - c r.val)⁻¹ * (c k * w) = v₀ := by simp only [v₀]; ring
          change v₀ - fkEquiv.symm (f r.val v₀) =
            fkEquiv.symm ((f k - f r.val) ((c k - c r.val)⁻¹ * (c k * w)))
          rw [harg, LinearMap.sub_apply, map_sub,
            show f k v₀ = fkEquiv v₀ from rfl, fkEquiv.symm_apply_apply]
        · change v₀ - (c k)⁻¹ * (c r.val * v₀) = w
          dsimp only [v₀]
          field_simp [hck, hdiff]
    obtain ⟨βk, hβk⟩ := conjLmulAlgHom_eq_of_proj_map (hproj k) Φ M_k hM_k_surj hM_k_ker
      hk₀.symm hk₂.symm hk₁.symm hM_k_₀ hM_k_₂ hM_k_₁ Subtype.val
          (fun r ↦ r.property.2.2.2) Uk hM_k_U
    refine ⟨gk, conjLmulAlgHom βk, hgk_coe, fun i hi₀ hi₁ hi₂ hik ↦ ?_⟩
    have hta : (Uk ⟨i, hi₀, hi₁, hi₂, hik⟩).traceAdjoint =
        (Algebra.lmul F E (c k)).comp
          ((Algebra.lmul F E (c k - c i)⁻¹).comp ((g k - g i).comp gk.symm.toLinearMap)) := by
      have hgk_symm : fkEquiv.symm.toLinearMap.traceAdjoint = gk.symm.toLinearMap := rfl
      simp only [Uk, g, traceAdjoint_comp, traceAdjoint_sub, traceAdjoint_lmul, hgk_symm,
        LinearMap.comp_assoc]
    rw [← hta]
    exact hβk ⟨i, hi₀, hi₁, hi₂, hik⟩

end ProjEmbeddings

/-! ### 2. Missing-slope completion in characteristic `2` -/

section MissingSlope

private lemma charP_two_field_ext (F E : Type*) [Field F] [Finite F]
    [Field E] [Algebra F E] (heven : Even (Nat.card F)) : CharP E 2 := by
  have : CharP F 2 := charP_two_of_even_natCard heven
  exact (RingHom.charP_iff (algebraMap F E) (algebraMap F E).injective 2).mp this

private lemma inv_prod_of_missing_unit_char_two {E κ : Type*} [Field E] [Finite E]
    [Fintype κ] [CharP E 2] {u : κ → Eˣ} (hu : Function.Injective u)
    {c : Eˣ} (hc : c ∉ Set.range u) (hcard : Fintype.card κ + 1 = Nat.card Eˣ) :
    (∏ x : κ, (u x : E))⁻¹ = (c : E) := by
  classical
  let _ := Fintype.ofFinite E
  have himg_eq : Finset.univ.image u = Finset.univ.erase c := Finset.eq_of_subset_of_card_le
    (fun y hy ↦ Finset.mem_erase.mpr
      ⟨fun hcy ↦ by obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (hcy ▸ hy); exact hc ⟨x, hx⟩,
        Finset.mem_univ y⟩)
    (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_image_of_injective _ hu,
        Finset.card_univ, Finset.card_univ, ← Nat.card_eq_fintype_card (α := Eˣ)]; omega)
  rw [← Finset.prod_image (f := fun y : Eˣ ↦ (y : E)) (fun x _ y _ hxy ↦ hu hxy), himg_eq]
  exact inv_prod_erase_units_char_two c

private lemma exists_unique_missing_unit {E κ : Type*} [Field E] [Finite E] [Fintype κ]
    (u : κ → Eˣ) (hu : Function.Injective u) (hcard : Fintype.card κ + 1 = Nat.card Eˣ) :
    ∃ cInf : Eˣ, cInf ∉ Set.range u ∧ ∀ v : Eˣ, v ∉ Set.range u → v = cInf := by
  classical
  let _ := Fintype.ofFinite E
  have hsdiff : (Finset.univ \ Finset.univ.image u).card = 1 := by
    have hle := Finset.card_sdiff_add_card_inter (Finset.univ : Finset Eˣ) (Finset.univ.image u)
    rw [Finset.univ_inter, Finset.card_image_of_injective _ hu, Finset.card_univ,
      Finset.card_univ, ← Nat.card_eq_fintype_card (α := Eˣ)] at hle
    omega
  obtain ⟨cInf, hcInf⟩ := Finset.card_eq_one.mp hsdiff
  refine ⟨cInf, fun ⟨i, hi⟩ ↦ ?_, fun v hv ↦ ?_⟩
  · have hmem : cInf ∈ Finset.univ \ Finset.univ.image u := by
      rw [hcInf]; exact Finset.mem_singleton_self _
    rw [Finset.mem_sdiff] at hmem
    exact hmem.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
  · have hmem : v ∈ Finset.univ \ Finset.univ.image u := Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ v, fun hmem ↦ by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
        exact hv ⟨i, hi⟩⟩
    rw [hcInf, Finset.mem_singleton] at hmem
    exact hmem

private lemma bijOn_subspace_of_wilson_char_two
    {F E κ : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E] [Fintype κ]
    [CharP E 2] (β : E ≃ₗ[F] E) (ψ : E ≃ E) (k cInf : E) (hcInf_ne : cInf ≠ k)
    (uMap : κ → E) (hu_inj : Function.Injective uMap)
    (hu_nek : ∀ x : κ, uMap x ≠ k) (hu_nec : ∀ x : κ, uMap x ≠ cInf)
    (hcard : Fintype.card κ + 1 = Nat.card Eˣ)
    (e_lin : E →ₗ[F] Module.End F E)
    (he_ne : ∀ z : E, z ≠ 0 → ∀ y : E, y ≠ 0 → e_lin z y ≠ 0)
    (tMap : κ → Eˣ) (ht_inj : Function.Injective tMap)
    (ht_eq : ∀ x : κ, e_lin (tMap x : E) =
      (Algebra.lmul F E (uMap x - k)⁻¹).comp
        ((conjLmulAlgHom β (ψ (uMap x) - ψ k)).comp β.toLinearMap)) :
    let Tfun : E → Module.End F E := fun u ↦
      (Algebra.lmul F E (u - k)⁻¹).comp ((conjLmulAlgHom β (ψ u - ψ k)).comp β.toLinearMap)
    Module.finrank F (LinearMap.range e_lin) = Module.finrank F E ∧
      Set.BijOn Tfun {k}ᶜ ((LinearMap.range e_lin : Set (Module.End F E)) \ {0}) := by
  classical
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite E
  intro Tfun
  have he_inj : Function.Injective e_lin := (injective_iff_map_eq_zero e_lin).mpr fun z hz ↦ by
    by_contra hz0
    exact he_ne z hz0 1 one_ne_zero (by rw [hz, LinearMap.zero_apply])
  have hdim_W : Module.finrank F (LinearMap.range e_lin) = Module.finrank F E :=
    finrank_range_of_inj he_inj
  obtain ⟨tInf, htInf_not, htInf_uniq⟩ := exists_unique_missing_unit tMap ht_inj hcard
  let uDiffU : κ → Eˣ := fun x ↦ Units.mk0 (uMap x - k) (sub_ne_zero.mpr (hu_nek x))
  have huDiffU_inj : Function.Injective uDiffU := fun x₁ x₂ h ↦
    hu_inj (sub_left_inj.mp (congrArg Units.val h))
  have hcDiff_not : Units.mk0 (cInf - k) (sub_ne_zero.mpr hcInf_ne) ∉ Set.range uDiffU := by
    rintro ⟨x, hx⟩
    exact hu_nec x (sub_left_inj.mp (congrArg Units.val hx))
  obtain ⟨uDiffInf, _, huDiff_uniq⟩ := exists_unique_missing_unit uDiffU huDiffU_inj hcard
  have huDiff_eq : uDiffInf = Units.mk0 (cInf - k) (sub_ne_zero.mpr hcInf_ne) :=
    (huDiff_uniq _ hcDiff_not).symm
  have hT_cInf : Tfun cInf = e_lin (tInf : E) := by
    ext y
    by_cases hy0 : y = 0
    · subst hy0; simp [Tfun]
    · have hprod_u : (∏ x : κ, (uMap x - k))⁻¹ = cInf - k := by
        simpa [uDiffU] using inv_prod_of_missing_unit_char_two huDiffU_inj hcDiff_not hcard
      let gDiffU : κ → Eˣ := fun x ↦
        Units.mk0 (conjLmulAlgHom β (ψ (uMap x) - ψ k) (β y)) <| by
          simp only [conjLmulAlgHom_apply, β.symm_apply_apply]
          intro h0
          have h1 := (map_eq_zero_iff β β.injective).mp h0
          have h2 := (mul_eq_zero.mp h1).resolve_right hy0
          exact hu_nek x (ψ.injective (sub_eq_zero.mp h2))
      have hgDiffU_inj : Function.Injective gDiffU := fun x₁ x₂ h ↦ by
        have hval : β ((ψ (uMap x₁) - ψ k) * y) = β ((ψ (uMap x₂) - ψ k) * y) := by
          simpa [gDiffU, conjLmulAlgHom_apply] using congrArg Units.val h
        exact hu_inj (ψ.injective (sub_left_inj.mp (mul_right_cancel₀ hy0 (β.injective hval))))
      have hgInf_ne : conjLmulAlgHom β (ψ cInf - ψ k) (β y) ≠ 0 := by
        simp only [conjLmulAlgHom_apply, β.symm_apply_apply]
        intro h0
        have h1 := (mul_eq_zero.mp ((map_eq_zero_iff β β.injective).mp h0)).resolve_right hy0
        exact hcInf_ne (ψ.injective (sub_eq_zero.mp h1))
      let gInfU : Eˣ := Units.mk0 (conjLmulAlgHom β (ψ cInf - ψ k) (β y)) hgInf_ne
      have hgInf_not : gInfU ∉ Set.range gDiffU := by
        rintro ⟨x, hx⟩
        have hval : β ((ψ (uMap x) - ψ k) * y) = β ((ψ cInf - ψ k) * y) := by
          simpa [gDiffU, gInfU, conjLmulAlgHom_apply] using congrArg Units.val hx
        exact hu_nec x (ψ.injective (sub_left_inj.mp (mul_right_cancel₀ hy0 (β.injective hval))))
      have hprod_g : (∏ x : κ, conjLmulAlgHom β (ψ (uMap x) - ψ k) (β y))⁻¹ =
          conjLmulAlgHom β (ψ cInf - ψ k) (β y) := by
        simpa [gDiffU, gInfU] using
          inv_prod_of_missing_unit_char_two hgDiffU_inj hgInf_not hcard
      let eTU : κ → Eˣ := fun x ↦ Units.mk0 (e_lin (tMap x : E) y) (he_ne _ (tMap x).ne_zero y hy0)
      have heTU_inj : Function.Injective eTU := fun x₁ x₂ h ↦ by
        have hval : e_lin ((tMap x₁ : E) - (tMap x₂ : E)) y = 0 := by
          rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
          simpa [eTU] using congrArg Units.val h
        by_contra hne
        exact he_ne _ (sub_ne_zero.mpr (fun heq ↦ hne (ht_inj (Units.ext heq)))) y hy0 hval
      let eInfU : Eˣ := Units.mk0 (e_lin (tInf : E) y) (he_ne _ tInf.ne_zero y hy0)
      have heInf_not : eInfU ∉ Set.range eTU := by
        rintro ⟨x, hx⟩
        have hval : e_lin ((tMap x : E) - (tInf : E)) y = 0 := by
          rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
          simpa [eTU, eInfU] using congrArg Units.val hx
        exact he_ne _ (sub_ne_zero.mpr fun heq ↦ htInf_not ⟨x, Units.ext heq⟩) y hy0 hval
      have hprod_e : (∏ x : κ, e_lin (tMap x : E) y)⁻¹ = e_lin (tInf : E) y := by
        simpa [eTU, eInfU] using inv_prod_of_missing_unit_char_two heTU_inj heInf_not hcard
      have hprod_rel : (∏ x : κ, e_lin (tMap x : E) y) =
          (∏ x : κ, (uMap x - k)⁻¹) * ∏ x : κ, conjLmulAlgHom β (ψ (uMap x) - ψ k) (β y) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun x _ ↦ ?_
        rw [ht_eq x]
        simp [Algebra.coe_lmul_eq_mul]
      rw [← hprod_e, hprod_rel, Finset.prod_inv_distrib, mul_inv, inv_inv, hprod_g]
      have huc : (∏ x : κ, (uMap x - k)) = (cInf - k)⁻¹ := by
        calc ∏ x : κ, (uMap x - k) = ((∏ x : κ, (uMap x - k))⁻¹)⁻¹ := (inv_inv _).symm
          _ = (cInf - k)⁻¹ := by rw [hprod_u]
      rw [huc]
      simp [Tfun, Algebra.coe_lmul_eq_mul]
  have hmaps : Set.MapsTo Tfun {k}ᶜ ((LinearMap.range e_lin : Set (Module.End F E)) \ {0}) := by
    intro u hu
    have huk : u ≠ k := hu
    by_cases huc : u = cInf
    · subst huc
      refine ⟨⟨tInf, hT_cInf.symm⟩, fun h0 ↦ ?_⟩
      exact he_ne (tInf : E) tInf.ne_zero 1 one_ne_zero
        (by rw [← hT_cInf, Set.mem_singleton_iff.mp h0, LinearMap.zero_apply])
    · let uU : Eˣ := Units.mk0 (u - k) (sub_ne_zero.mpr huk)
      have huU_ne : uU ≠ uDiffInf := fun heq ↦ huc <| by
        rw [huDiff_eq] at heq
        exact sub_left_inj.mp (congrArg Units.val heq)
      have huU_mem : uU ∈ Set.range uDiffU := by
        by_contra hnot
        exact huU_ne (huDiff_uniq uU hnot)
      obtain ⟨x, hx⟩ := huU_mem
      have hux : u = uMap x := (sub_left_inj.mp (congrArg Units.val hx)).symm
      dsimp only [Tfun]
      rw [hux, ← ht_eq x]
      refine ⟨⟨tMap x, rfl⟩, fun h0 ↦ ?_⟩
      exact he_ne (tMap x : E) (tMap x).ne_zero 1 one_ne_zero
        (by rw [Set.mem_singleton_iff.mp h0, LinearMap.zero_apply])
  have hinj : Set.InjOn Tfun {k}ᶜ := by
    intro u₁ hu₁ u₂ hu₂ h12
    have hmem₁ := hmaps hu₁
    have hmem₂ := hmaps hu₂
    obtain ⟨z₁, hz₁⟩ := hmem₁.1
    obtain ⟨z₂, hz₂⟩ := hmem₂.1
    have hz12 : z₁ = z₂ := he_inj (hz₁.trans (h12.trans hz₂.symm))
    have hz₁_ne : z₁ ≠ 0 := fun h ↦
      hmem₁.2 (Set.mem_singleton_iff.mpr (by rw [← hz₁, h, map_zero]))
    let zU : Eˣ := Units.mk0 z₁ hz₁_ne
    have hclassify : ∀ u : E, u ≠ k → (Tfun u = e_lin (zU : E)) →
        (u = cInf ∧ zU = tInf) ∨ (∃ x : κ, u = uMap x ∧ zU = tMap x) := fun u huk hTu ↦ by
      by_cases huc : u = cInf
      · refine Or.inl ⟨huc, Units.ext (he_inj ?_)⟩
        rw [← hTu, huc, hT_cInf]
      · have hnot : Units.mk0 (u - k) (sub_ne_zero.mpr huk) ≠ uDiffInf := fun heq ↦
          huc (by rw [huDiff_eq] at heq; exact sub_left_inj.mp (congrArg Units.val heq))
        have hmem_u : Units.mk0 (u - k) (sub_ne_zero.mpr huk) ∈ Set.range uDiffU := by
          by_contra hno
          exact hnot (huDiff_uniq _ hno)
        obtain ⟨x, hx⟩ := hmem_u
        have hux : u = uMap x := (sub_left_inj.mp (congrArg Units.val hx)).symm
        refine Or.inr ⟨x, hux, Units.ext (he_inj ?_)⟩
        rw [← hTu, hux]
        dsimp only [Tfun]
        rw [ht_eq x]
    rcases hclassify u₁ hu₁ hz₁.symm with ⟨h1c, h1t⟩ | ⟨x₁, h1x, h1t⟩ <;>
      rcases hclassify u₂ hu₂ (hz₂.symm.trans (congrArg e_lin hz12.symm)) with
        ⟨h2c, h2t⟩ | ⟨x₂, h2x, h2t⟩
    · exact h1c.trans h2c.symm
    · exact False.elim (htInf_not ⟨x₂, (h1t.symm.trans h2t).symm⟩)
    · exact False.elim (htInf_not ⟨x₁, (h2t.symm.trans h1t).symm⟩)
    · rw [h1x, h2x, ht_inj (h1t.symm.trans h2t)]
  have hsurj : Set.SurjOn Tfun {k}ᶜ ((LinearMap.range e_lin : Set (Module.End F E)) \ {0}) := by
    rintro w ⟨⟨z, rfl⟩, hw0⟩
    have hz0 : z ≠ 0 := fun h ↦ hw0 (Set.mem_singleton_iff.mpr (by rw [h, map_zero]))
    let zU : Eˣ := Units.mk0 z hz0
    by_cases hzt : zU = tInf
    · exact ⟨cInf, hcInf_ne, by rw [hT_cInf, ← hzt]; rfl⟩
    · have hz_mem : zU ∈ Set.range tMap := by
        by_contra hno
        exact hzt (htInf_uniq zU hno)
      obtain ⟨x, hx⟩ := hz_mem
      refine ⟨uMap x, hu_nek x, ?_⟩
      dsimp only [Tfun]
      rw [← ht_eq x, hx]; rfl
  exact ⟨hdim_W, hmaps, hinj, hsurj⟩

/-- **Missing-slope completion in characteristic `2`**: for a finite pseudo-oval
`π : ι → Submodule F V` over a finite field `F` of even order `q := |F|` and extension degree
`h := [E : F] ≥ 3` whose projections from every member lie in Desarguesian spreads modeled on `E^2`,
there exist normalized coordinates `(i₀, i₁, i₂, i₃, Φ, c, f)`, `β : E ≃ₗ[F] E`, a unique missing
nonzero scalar `cInf ∈ Eˣ \ c(ι')`, a bijection `ψ : E ≃ E` with `ψ 0 = 0`, and `h`-dimensional
`F`-subspaces `W₀` and `Wc k` (`k ∈ ι'`) of `Module.End F E` completing the quotient-slope
bijections across `cInf`. -/
theorem exists_even_pseudoOval_subspaces_completed
    {F E V ι : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    [AddCommGroup V] [Module F V] [Fintype ι]
    (heven : Even (Nat.card F)) (hh : 3 ≤ Module.finrank F E)
    {π : ι → Submodule F V}
    (hπ : IsPseudoOval (Module.finrank F E) π)
    (hproj : ∀ k : ι, ∃ S' : Set (Submodule F (V ⧸ π k)),
      IsDesarguesianSpread E 2 S' ∧ Set.range (projSystemProj π k) ⊆ S') :
    ∃ (i₀ i₁ i₂ i₃ : ι) (Φ : (Fin 3 → E) ≃ₗ[F] V) (c : ι → E) (f : ι → (E →ₗ[F] E))
      (β : E ≃ₗ[F] E) (cInf : E) (ψ : E ≃ E) (W₀ : Submodule F (Module.End F E))
      (Wc : ι → Submodule F (Module.End F E)),
      i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₀ ≠ i₃ ∧ i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧
      π i₀ = ((Submodule.span E {![0, 0, 1]}).restrictScalars F).map Φ.toLinearMap ∧
      π i₁ = ((Submodule.span E {![1, 0, 0]}).restrictScalars F).map Φ.toLinearMap ∧
      π i₂ = ((Submodule.span E {![0, 1, 0]}).restrictScalars F).map Φ.toLinearMap ∧
      c i₃ = 1 ∧ f i₃ = 1 ∧
      (∀ i, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → c i ≠ 0) ∧
      (∀ i j, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → j ≠ i₀ → j ≠ i₁ → j ≠ i₂ → i ≠ j → c i ≠ c j) ∧
      (∀ i, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → ∀ v : Fin 3 → E,
        Φ v ∈ π i ↔ v 1 = c i * v 0 ∧ v 2 = f i (v 0)) ∧
      cInf ≠ 0 ∧ (∀ i, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → c i ≠ cInf) ∧
      (∀ y : E, y ≠ 0 → (∀ i, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → c i ≠ y) → y = cInf) ∧
      ψ 0 = 0 ∧
      (∀ k, k ≠ i₀ → k ≠ i₁ → k ≠ i₂ → conjLmulAlgHom β (ψ (c k)) = (f k).traceAdjoint) ∧
      conjLmulAlgHom β (ψ 0) = 0 ∧
      (Module.finrank F W₀ = Module.finrank F E ∧
        Set.BijOn (fun u : E ↦
          (Algebra.lmul F E u⁻¹).comp ((conjLmulAlgHom β (ψ u)).comp β.toLinearMap))
          {0}ᶜ ((W₀ : Set (Module.End F E)) \ {0})) ∧
      (∀ k, k ≠ i₀ → k ≠ i₁ → k ≠ i₂ →
        Module.finrank F (Wc k) = Module.finrank F E ∧
        Set.BijOn (fun u : E ↦
          (Algebra.lmul F E (u - c k)⁻¹).comp
            ((conjLmulAlgHom β (ψ u - ψ (c k))).comp β.toLinearMap))
          {c k}ᶜ ((Wc k : Set (Module.End F E)) \ {0})) := by
  classical
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite E
  have : CharP E 2 := charP_two_field_ext F E heven
  have hq2 : 2 ≤ Nat.card F := Finite.one_lt_card (α := F)
  have hcardE : Nat.card E = Nat.card F ^ Module.finrank F E :=
    Module.natCard_eq_pow_finrank (K := F) (V := E)
  have hE8 : 8 ≤ Nat.card E := by
    rw [hcardE]
    exact (by decide : 8 = 2 ^ 3).symm.trans_le
      ((Nat.pow_le_pow_left hq2 3).trans (Nat.pow_le_pow_right (by omega) hh))
  obtain ⟨hπ_arc, hcard_ι⟩ := isPseudoOval_iff.mp hπ
  have hcard4 : 4 ≤ Fintype.card ι := by omega
  obtain ⟨i_ref⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  have : FiniteDimensional F E := Module.Finite.of_finite
  obtain ⟨i₀, i₁, i₂, i₃, Φ, c, f, hi₀₁, hi₀₂, hi₀₃, hi₁₂, hi₁₃, hi₂₃,
    hπ₀, hπ₁, hπ₂, hc_i₃, hf_i₃, hc_ne, hc_inj, hmem⟩ :=
    exists_normalized_pseudoArc_coords hcard4 hπ_arc ⟨i_ref, hproj i_ref⟩
  obtain ⟨_, _, hg_inj, _, hg_sub_inj, hg_mul_inj, hg_three_inj⟩ :=
    traceAdjoint_injectivity_props hπ_arc hi₁₂ Φ c f hπ₁ hπ₂ hf_i₃ hc_ne hc_inj hmem
  let g : ι → (E →ₗ[F] E) := fun i ↦ (f i).traceAdjoint
  obtain ⟨⟨β, hβ_ran⟩, ⟨ψ₁, hψ₁_ran⟩, hψk_ran⟩ :=
    exists_even_pseudoOval_proj_embeddings hπ_arc hproj hi₀₁ hi₀₂ hi₀₃ hi₁₂ hi₁₃ hi₂₃
      Φ c f hπ₀ hπ₁ hπ₂ hc_i₃ hf_i₃ hc_ne hc_inj hmem
  let ι' := {i : ι // i ≠ i₀ ∧ i ≠ i₁ ∧ i ≠ i₂}
  have hcard_ι' : Fintype.card ι' + 1 = Nat.card Eˣ := by
    have hsplit := Fintype.card_subtype_compl (fun i : ι ↦ i ∈ ({i₀, i₁, i₂} : Finset ι))
    have h3 : Fintype.card {i : ι // i ∈ ({i₀, i₁, i₂} : Finset ι)} = 3 := by
      rw [Fintype.card_coe, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton]
      · simp [hi₁₂]
      · simp [hi₀₁, hi₀₂]
    have hι'_eq : Fintype.card ι' = Fintype.card {i : ι // i ∉ ({i₀, i₁, i₂} : Finset ι)} :=
      Fintype.card_congr <| Equiv.subtypeEquivRight fun i ↦ by simp [not_or]
    have hcardE_units : Nat.card Eˣ = Nat.card E - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card]
    omega
  let cU : ι' → Eˣ :=
      fun i ↦ Units.mk0 (c i.val) (hc_ne i.val i.property.1 i.property.2.1 i.property.2.2)
  have hcU_inj : Function.Injective cU := fun i j h ↦ by
    by_contra hij
    exact hc_inj i.val j.val i.property.1 i.property.2.1 i.property.2.2 j.property.1
        j.property.2.1 j.property.2.2
      (fun heq ↦ hij (Subtype.ext heq)) (congrArg Units.val h)
  obtain ⟨cInfU, hcInf_not, hcInf_uniq⟩ := exists_unique_missing_unit cU hcU_inj hcard_ι'
  let α₀ : ι' → E := fun i ↦ (hβ_ran i.val i.property.1 i.property.2.1 i.property.2.2).choose
  have hα₀_spec : ∀ i : ι', conjLmulAlgHom β (α₀ i) = g i.val :=
    fun i ↦ (hβ_ran i.val i.property.1 i.property.2.1 i.property.2.2).choose_spec
  have hα₀_ne : ∀ i : ι', α₀ i ≠ 0 := fun i h0 ↦ by
    have hg0 : g i.val = 0 := by rw [← hα₀_spec i, h0, map_zero]
    exact one_ne_zero (hg_inj i.val i.property.1 i.property.2.1 i.property.2.2 (by simp [g, hg0]))
  let αU : ι' → Eˣ := fun i ↦ Units.mk0 (α₀ i) (hα₀_ne i)
  have hαU_inj : Function.Injective αU := fun i j h ↦ by
    by_contra hij
    have hgi_j : g i.val = g j.val := by
      rw [← hα₀_spec i, ← hα₀_spec j]
      exact congrArg (conjLmulAlgHom β) (congrArg Units.val h)
    exact one_ne_zero (hg_sub_inj i.val j.val i.property.1 i.property.2.1 i.property.2.2
        j.property.1 j.property.2.1 j.property.2.2
      (fun heq ↦ hij (Subtype.ext heq)) (by simp [g, hgi_j]))
  obtain ⟨αInfU, hαInf_not, hαInf_uniq⟩ := exists_unique_missing_unit αU hαU_inj hcard_ι'
  let ψfun : E → E := fun u ↦
    if u = 0 then 0
    else if hu : ∃ i : ι', c i.val = u then α₀ hu.choose
    else (αInfU : E)
  have hψfun_inj : Function.Injective ψfun := fun u₁ u₂ h ↦ by
    dsimp only [ψfun] at h
    by_cases h10 : u₁ = 0 <;> by_cases h20 : u₂ = 0
    · rw [h10, h20]
    · simp only [h10, ↓reduceIte, h20] at h
      by_cases h2 : ∃ i : ι', c i.val = u₂
      · simp only [h2, ↓reduceDIte] at h; exact False.elim (hα₀_ne _ h.symm)
      · simp only [h2, ↓reduceDIte] at h; exact False.elim (αInfU.ne_zero h.symm)
    · simp only [h10, ↓reduceIte, h20] at h
      by_cases h1 : ∃ i : ι', c i.val = u₁
      · simp only [h1, ↓reduceDIte] at h; exact False.elim (hα₀_ne _ h)
      · simp only [h1, ↓reduceDIte] at h; exact False.elim (αInfU.ne_zero h)
    · simp only [h10, ↓reduceIte, h20] at h
      by_cases h1 : ∃ i : ι', c i.val = u₁ <;> by_cases h2 : ∃ i : ι', c i.val = u₂
      · simp only [h1, h2, ↓reduceDIte] at h
        have hα_eq : αU h1.choose = αU h2.choose := Units.ext h
        rw [← h1.choose_spec, ← h2.choose_spec, hαU_inj hα_eq]
      · simp only [h1, h2, ↓reduceDIte] at h
        exact False.elim (hαInf_not ⟨h1.choose, Units.ext h⟩)
      · simp only [h1, h2, ↓reduceDIte] at h
        exact False.elim (hαInf_not ⟨h2.choose, Units.ext h.symm⟩)
      · simp only [h1, h2, ↓reduceDIte] at h
        have hnot₁ : Units.mk0 u₁ h10 ∉ Set.range cU := fun ⟨i, hi⟩ ↦
          h1 ⟨i, congrArg Units.val hi⟩
        have hnot₂ : Units.mk0 u₂ h20 ∉ Set.range cU := fun ⟨i, hi⟩ ↦
          h2 ⟨i, congrArg Units.val hi⟩
        exact congrArg Units.val ((hcInf_uniq _ hnot₁).trans (hcInf_uniq _ hnot₂).symm)
  let ψ : E ≃ E := Equiv.ofBijective ψfun ⟨hψfun_inj, Finite.injective_iff_surjective.mp hψfun_inj⟩
  have hψ_0 : ψ 0 = 0 := by simp [ψ, ψfun]
  have hψ_c : ∀ i : ι', ψ (c i.val) = α₀ i := fun i ↦ by
    have hne : c i.val ≠ 0 := hc_ne i.val i.property.1 i.property.2.1 i.property.2.2
    have hex : ∃ j : ι', c j.val = c i.val := ⟨i, rfl⟩
    change ψfun (c i.val) = α₀ i
    simp only [ψfun, hne, ↓reduceIte, hex, ↓reduceDIte]
    have hidx : hex.choose = i := by
      by_contra hne_i
      exact hc_inj _ _ hex.choose.property.1 hex.choose.property.2.1 hex.choose.property.2.2
          i.property.1 i.property.2.1 i.property.2.2
        (fun heq ↦ hne_i (Subtype.ext heq)) hex.choose_spec
    rw [hidx]
  have hψ_cInf : ψ (cInfU : E) = (αInfU : E) := by
    have hex : ¬ ∃ i : ι', c i.val = (cInfU : E) := fun ⟨i, hi⟩ ↦ hcInf_not ⟨i, Units.ext hi⟩
    change ψfun (cInfU : E) = (αInfU : E)
    simp [ψfun, cInfU.ne_zero, hex]
  -- Part (2): W₀ via Wilson completion
  let e₀_lin : E →ₗ[F] Module.End F E :=
    { toFun := fun z ↦ (ψ₁ z).comp β.toLinearMap
      map_add' := fun a b ↦ by ext x; simp
      map_smul' := fun r a ↦ by ext x; simp }
  have he₀_ne : ∀ z : E, z ≠ 0 → ∀ y : E, y ≠ 0 → e₀_lin z y ≠ 0 := fun z hz y hy h0 ↦ by
    have hβy : β y = 0 := by
      have h' := congrArg (ψ₁ z⁻¹) h0
      rw [map_zero] at h'
      have happ : ψ₁ z⁻¹ (ψ₁ z (β y)) = β y := by
        have hmul : ψ₁ z⁻¹ (ψ₁ z (β y)) = (ψ₁ z⁻¹ * ψ₁ z) (β y) := rfl
        rw [hmul, ← map_mul, inv_mul_cancel₀ hz, map_one, one_apply_eq_self]
      exact happ ▸ h'
    exact hy (β.injective (hβy.trans (map_zero β).symm))
  let t₀ : ι' → E := fun i ↦ (hψ₁_ran i.val i.property.1 i.property.2.1 i.property.2.2).choose
  have ht₀_spec : ∀ i : ι', ψ₁ (t₀ i) = (Algebra.lmul F E (c i.val)⁻¹).comp (g i.val) :=
    fun i ↦ (hψ₁_ran i.val i.property.1 i.property.2.1 i.property.2.2).choose_spec
  have ht₀_ne : ∀ i : ι', t₀ i ≠ 0 := fun i h0 ↦ by
    have hcomp0 : (Algebra.lmul F E (c i.val)⁻¹).comp (g i.val) = 0 := by
      rw [← ht₀_spec i, h0, map_zero]
    have h1 := congrArg (fun T : Module.End F E ↦ c i.val * T 1) hcomp0
    simp only [comp_apply, Algebra.coe_lmul_eq_mul, mul_apply', LinearMap.zero_apply, mul_zero,
      ← mul_assoc, mul_inv_cancel₀
          (hc_ne i.val i.property.1 i.property.2.1 i.property.2.2), one_mul] at h1
    exact one_ne_zero (hg_inj i.val i.property.1 i.property.2.1 i.property.2.2 (by simp [g, h1]))
  let t₀U : ι' → Eˣ := fun i ↦ Units.mk0 (t₀ i) (ht₀_ne i)
  have ht₀U_inj : Function.Injective t₀U := fun i j h ↦ by
    by_contra hij
    have heq : (Algebra.lmul F E (c i.val)⁻¹).comp (g i.val) =
        (Algebra.lmul F E (c j.val)⁻¹).comp (g j.val) := by
      rw [← ht₀_spec i, ← ht₀_spec j,
        show t₀ i = (t₀U i : E) from rfl, show t₀ j = (t₀U j : E) from rfl, h]
    have h1 := congrArg (fun T : Module.End F E ↦ (c i.val * c j.val) * T 1) heq
    simp only [comp_apply, Algebra.coe_lmul_eq_mul, mul_apply'] at h1
    have hci := hc_ne i.val i.property.1 i.property.2.1 i.property.2.2
    have hcj := hc_ne j.val j.property.1 j.property.2.1 j.property.2.2
    have hdiff0 : c j.val * g i.val 1 - c i.val * g j.val 1 = 0 := by
      calc c j.val * g i.val 1 - c i.val * g j.val 1
          = (c i.val * c j.val) * ((c i.val)⁻¹ * g i.val 1) -
              (c i.val * c j.val) * ((c j.val)⁻¹ * g j.val 1) := by
              rw [show (c i.val * c j.val) * ((c i.val)⁻¹ * g i.val 1) =
                (c i.val * (c i.val)⁻¹) *
                    (c j.val * g i.val 1) by ring, mul_inv_cancel₀ hci, one_mul,
                show (c i.val * c j.val) * ((c j.val)⁻¹ * g j.val 1) =
                (c j.val * (c j.val)⁻¹) *
                    (c i.val * g j.val 1) by ring, mul_inv_cancel₀ hcj, one_mul]
        _ = 0 := sub_eq_zero.mpr h1
    exact one_ne_zero (hg_mul_inj i.val j.val i.property.1 i.property.2.1 i.property.2.2
        j.property.1 j.property.2.1 j.property.2.2
      (fun heq' ↦ hij (Subtype.ext heq')) (by simpa [g] using hdiff0))
  have hW₀_res := bijOn_subspace_of_wilson_char_two β ψ 0 (cInfU : E) cInfU.ne_zero
    (fun i : ι' ↦ c i.val) (fun i j hij ↦ by
      by_contra hne
      exact hc_inj i.val j.val i.property.1 i.property.2.1 i.property.2.2 j.property.1
          j.property.2.1 j.property.2.2
        (fun heq ↦ hne (Subtype.ext heq)) hij)
    (fun i ↦ hc_ne i.val i.property.1 i.property.2.1 i.property.2.2)
    (fun i hi ↦ hcInf_not ⟨i, Units.ext hi⟩) hcard_ι' e₀_lin he₀_ne t₀U ht₀U_inj fun i ↦ by
      change (ψ₁ (t₀ i)).comp β.toLinearMap = _
      rw [ht₀_spec i, hψ_c i, hψ_0, sub_zero, sub_zero, hα₀_spec i, LinearMap.comp_assoc]
  -- Part (3): Wc k via Wilson completion
  have hWc_res : ∀ k : ι',
      ∃ Wk : Submodule F (Module.End F E),
        Module.finrank F Wk = Module.finrank F E ∧
        Set.BijOn (fun u : E ↦
          (Algebra.lmul F E (u - c k.val)⁻¹).comp
            ((conjLmulAlgHom β (ψ u - ψ (c k.val))).comp β.toLinearMap))
          {c k.val}ᶜ ((Wk : Set (Module.End F E)) \ {0}) := by
    intro k
    obtain ⟨gk, ψk, hgk_coe, hψk_i⟩ := hψk_ran k.val k.property.1 k.property.2.1 k.property.2.2
    have hck := hc_ne k.val k.property.1 k.property.2.1 k.property.2.2
    let ek_lin : E →ₗ[F] Module.End F E :=
      { toFun := fun z ↦
          (Algebra.lmul F E (c k.val)⁻¹).comp ((ψk z).comp (gk.toLinearMap.comp β.toLinearMap))
        map_add' := fun a b ↦ by ext x; simp [mul_add]
        map_smul' := fun r a ↦ by
          ext x
          change (c k.val)⁻¹ * (ψk (r • a)) (gk (β x)) = r • ((c k.val)⁻¹ * (ψk a) (gk (β x)))
          rw [map_smul, LinearMap.smul_apply, Algebra.smul_def, Algebra.smul_def]
          ring }
    have hek_ne : ∀ z : E, z ≠ 0 → ∀ y : E, y ≠ 0 → ek_lin z y ≠ 0 := fun z hz y hy h0 ↦ by
      have h1 : ψk z (gk (β y)) = 0 := by
        have h' := congrArg (c k.val * ·) h0
        simp only [ek_lin, coe_mk, AddHom.coe_mk, comp_apply, Algebra.coe_lmul_eq_mul,
          mul_apply', LinearEquiv.coe_toLinearMap, mul_zero, ← mul_assoc, mul_inv_cancel₀ hck,
            one_mul] at h'
        exact h'
      have h2 : gk (β y) = 0 := by
        have h' := congrArg (ψk z⁻¹) h1
        rw [map_zero] at h'
        have hmul : ψk z⁻¹ (ψk z (gk (β y))) = (ψk z⁻¹ * ψk z) (gk (β y)) := rfl
        rw [hmul, ← map_mul, inv_mul_cancel₀ hz, map_one, one_apply_eq_self] at h'
        exact h'
      exact hy (β.injective (gk.injective (h2.trans (map_zero gk).symm) |>.trans (map_zero β).symm))
    let ι'' := Option {i : ι' // i ≠ k}
    have hcard_ι'' : Fintype.card ι'' + 1 = Nat.card Eˣ := by
      have h1 : Fintype.card {i : ι' // i ≠ k} + 1 = Fintype.card ι' := by
        have hsp := Fintype.card_subtype_compl (fun i : ι' ↦ i = k)
        have hkeq : Fintype.card {i : ι' // i = k} = 1 :=
          Fintype.card_eq_one_iff.mpr ⟨⟨k, rfl⟩, fun ⟨y, hy⟩ ↦ Subtype.ext hy⟩
        rw [hkeq] at hsp
        change Fintype.card {i : ι' // i ≠ k} = Fintype.card ι' - 1 at hsp
        have hpos : 0 < Fintype.card ι' := Fintype.card_pos_iff.mpr ⟨k⟩
        omega
      rw [Fintype.card_option]
      omega
    let uMap : ι'' → E
      | none => 0
      | some i => c i.val.val
    have huMap_inj : Function.Injective uMap := by
      rintro (_ | i₁) (_ | i₂) h
      · rfl
      · exact False.elim (hc_ne i₂.val.val i₂.val.property.1 i₂.val.property.2.1
          i₂.val.property.2.2 h.symm)
      · exact False.elim (hc_ne i₁.val.val i₁.val.property.1 i₁.val.property.2.1
          i₁.val.property.2.2 h)
      · congr 1; apply Subtype.ext; apply Subtype.ext
        by_contra hne
        exact hc_inj i₁.val.val i₂.val.val i₁.val.property.1 i₁.val.property.2.1 i₁.val.property.2.2
          i₂.val.property.1 i₂.val.property.2.1 i₂.val.property.2.2 hne h
    have huMap_nek : ∀ x : ι'', uMap x ≠ c k.val := by
      rintro (_ | i) h
      · exact hck h.symm
      · exact hc_inj i.val.val k.val i.val.property.1 i.val.property.2.1 i.val.property.2.2
          k.property.1 k.property.2.1 k.property.2.2
          (fun heq ↦ i.property (Subtype.ext heq)) h
    have huMap_nec : ∀ x : ι'', uMap x ≠ (cInfU : E) := by
      rintro (_ | i) h
      · exact cInfU.ne_zero h.symm
      · exact hcInf_not ⟨i.val, Units.ext h⟩
    let tk_val : ι'' → E
      | none => 1
      | some i => (hψk_i i.val.val i.val.property.1 i.val.property.2.1 i.val.property.2.2
          (fun heq ↦ i.property (Subtype.ext heq))).choose
    have htk_spec : ∀ i : {i : ι' // i ≠ k},
        ψk (tk_val (some i)) = (Algebra.lmul F E (c k.val)).comp
          ((Algebra.lmul F E (c k.val - c i.val.val)⁻¹).comp ((g k.val -
            g i.val.val).comp gk.symm.toLinearMap)) :=
      fun i ↦ (hψk_i i.val.val i.val.property.1 i.val.property.2.1 i.val.property.2.2
        (fun heq ↦ i.property (Subtype.ext heq))).choose_spec
    have htk_eq : ∀ x : ι'', ek_lin (tk_val x) =
        (Algebra.lmul F E (uMap x - c k.val)⁻¹).comp
          ((conjLmulAlgHom β (ψ (uMap x) - ψ (c k.val))).comp β.toLinearMap) := by
      rintro (_ | i)
      · ext y
        simp only [ek_lin, tk_val, uMap, map_one, coe_mk, AddHom.coe_mk, comp_apply,
          one_apply_eq_self, Algebra.coe_lmul_eq_mul, mul_apply', LinearEquiv.coe_toLinearMap,
          hgk_coe, hψ_0, hψ_c k, hα₀_spec k, zero_sub, CharTwo.neg_eq]
        rfl
      · ext y
        have heq_sub : c i.val.val - c k.val = c k.val - c i.val.val := by
          rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add, add_comm]
        have hg_sub : g i.val.val - g k.val = g k.val - g i.val.val := by
          ext z; simp only [LinearMap.sub_apply]
          rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add, add_comm]
        simp only [ek_lin, coe_mk, AddHom.coe_mk, comp_apply, Algebra.coe_lmul_eq_mul, mul_apply',
          LinearEquiv.coe_toLinearMap, htk_spec i, hψ_c i.val, hψ_c k, map_sub, hα₀_spec i.val,
              hα₀_spec k,
          uMap, gk.symm_apply_apply, heq_sub, hg_sub]
        rw [← mul_assoc, inv_mul_cancel₀ hck, one_mul]
    have htk_ne : ∀ x : ι'', tk_val x ≠ 0 := fun x h0 ↦ by
      have hT0 : (Algebra.lmul F E (uMap x - c k.val)⁻¹).comp
          ((conjLmulAlgHom β (ψ (uMap x) - ψ (c k.val))).comp β.toLinearMap) = 0 := by
        rw [← htk_eq x, h0, map_zero]
      have h1 := congrArg (fun T : Module.End F E ↦ (uMap x - c k.val) * T (β.symm 1)) hT0
      simp only [comp_apply, Algebra.coe_lmul_eq_mul, mul_apply', LinearEquiv.coe_toLinearMap,
        β.apply_symm_apply, LinearMap.zero_apply, mul_zero, ← mul_assoc,
        mul_inv_cancel₀ (sub_ne_zero.mpr (huMap_nek x)), one_mul, conjLmulAlgHom_apply] at h1
      have h2 := (map_eq_zero_iff β β.injective).mp h1
      have h3 : ψ (uMap x) - ψ (c k.val) = 0 :=
        (mul_eq_zero.mp h2).resolve_right
          (fun h ↦ one_ne_zero (β.symm.injective (h.trans (map_zero _).symm)))
      exact huMap_nek x (ψ.injective (sub_eq_zero.mp h3))
    let tkU : ι'' → Eˣ := fun x ↦ Units.mk0 (tk_val x) (htk_ne x)
    have htkU_inj : Function.Injective tkU := by
      have hT_eval_eq : ∀ x₁ x₂ : ι'', tk_val x₁ = tk_val x₂ →
          (uMap x₁ - c k.val)⁻¹ * (conjLmulAlgHom β (ψ (uMap x₁)) 1 -
            conjLmulAlgHom β (ψ (c k.val)) 1) =
            (uMap x₂ - c k.val)⁻¹ * (conjLmulAlgHom β (ψ (uMap x₂)) 1 -
              conjLmulAlgHom β (ψ (c k.val)) 1) :=
        fun x₁ x₂ h ↦ by
          have h1 := congrArg (fun T : Module.End F E ↦ T (β.symm 1))
            ((htk_eq x₁).symm.trans ((congrArg ek_lin h).trans (htk_eq x₂)))
          simpa [Algebra.coe_lmul_eq_mul, map_sub, LinearMap.sub_apply, mul_sub] using h1
      have hcase_none : ∀ i : {i : ι' // i ≠ k}, tk_val none = tk_val (some i) → False :=
        fun i hi ↦ by
          have h1 := hT_eval_eq none (some i) hi
          simp only [uMap, hψ_0, map_zero, hψ_c, hα₀_spec, LinearMap.zero_apply, zero_sub,
            CharTwo.neg_eq] at h1
          have hdiff : c i.val.val - c k.val ≠ 0 := sub_ne_zero.mpr (huMap_nek (some i))
          have hrel := congrArg (c k.val * (c i.val.val - c k.val) * ·) h1
          have hmul_lhs : c k.val * (c i.val.val - c k.val) * ((c k.val)⁻¹ * g k.val 1) =
              (c i.val.val - c k.val) * g k.val 1 := by field_simp [hck]
          have hmul_rhs : c k.val * (c i.val.val - c k.val) *
              ((c i.val.val - c k.val)⁻¹ * (g i.val.val 1 - g k.val 1)) =
              c k.val * (g i.val.val 1 - g k.val 1) := by field_simp [hdiff]
          rw [hmul_lhs, hmul_rhs] at hrel
          have hzero : c k.val * g i.val.val 1 - c i.val.val * g k.val 1 = 0 := by
              linear_combination -hrel
          exact one_ne_zero (hg_mul_inj i.val.val k.val i.val.property.1 i.val.property.2.1
              i.val.property.2.2 k.property.1 k.property.2.1
            k.property.2.2 (fun heq ↦ i.property (Subtype.ext heq)) (by simpa [g] using hzero))
      rintro (_ | i₁) (_ | i₂) h
      · rfl
      · exact False.elim (hcase_none i₂ (congrArg Units.val h))
      · exact False.elim (hcase_none i₁ (congrArg Units.val h).symm)
      · by_cases hi12 : i₁ = i₂
        · rw [hi12]
        · exfalso
          have h1 := hT_eval_eq (some i₁) (some i₂) (congrArg Units.val h)
          simp only [uMap, hψ_c, hα₀_spec] at h1
          have hdiff₁ : c i₁.val.val - c k.val ≠ 0 := sub_ne_zero.mpr (huMap_nek (some i₁))
          have hdiff₂ : c i₂.val.val - c k.val ≠ 0 := sub_ne_zero.mpr (huMap_nek (some i₂))
          have hrel := congrArg ((c i₁.val.val - c k.val) * (c i₂.val.val - c k.val) * ·) h1
          have hmul₁ : (c i₁.val.val - c k.val) * (c i₂.val.val - c k.val) *
              ((c i₁.val.val - c k.val)⁻¹ * (g i₁.val.val 1 - g k.val 1)) =
              (c i₂.val.val - c k.val) * (g i₁.val.val 1 - g k.val 1) := by field_simp [hdiff₁]
          have hmul₂ : (c i₁.val.val - c k.val) * (c i₂.val.val - c k.val) *
              ((c i₂.val.val - c k.val)⁻¹ * (g i₂.val.val 1 - g k.val 1)) =
              (c i₁.val.val - c k.val) * (g i₂.val.val 1 - g k.val 1) := by field_simp [hdiff₂]
          rw [hmul₁, hmul₂] at hrel
          have hzero : (c i₂.val.val - c k.val) * g i₁.val.val 1 +
              (c k.val - c i₁.val.val) * g i₂.val.val 1 +
              (c i₁.val.val - c i₂.val.val) * g k.val 1 = 0 := by linear_combination hrel
          exact one_ne_zero (hg_three_inj i₁.val.val i₂.val.val k.val i₁.val.property.1
              i₁.val.property.2.1 i₁.val.property.2.2
            i₂.val.property.1 i₂.val.property.2.1 i₂.val.property.2.2 k.property.1 k.property.2.1
                k.property.2.2
            (fun heq ↦ hi12 (Subtype.ext (Subtype.ext heq)))
            (fun heq ↦ i₁.property (Subtype.ext heq))
            (fun heq ↦ i₂.property (Subtype.ext heq))
            (by simpa [g] using hzero))
    obtain ⟨hdim, hbij⟩ := bijOn_subspace_of_wilson_char_two β ψ (c k.val) (cInfU : E)
      (fun heq ↦ hcInf_not ⟨k, Units.ext heq.symm⟩) uMap huMap_inj huMap_nek huMap_nec hcard_ι''
      ek_lin hek_ne tkU htkU_inj htk_eq
    exact ⟨LinearMap.range ek_lin, hdim, hbij⟩
  let Wc : ι → Submodule F (Module.End F E) := fun k ↦
    if hk : k ≠ i₀ ∧ k ≠ i₁ ∧ k ≠ i₂ then (hWc_res ⟨k, hk⟩).choose else ⊥
  refine ⟨i₀, i₁, i₂, i₃, Φ, c, f, β, (cInfU : E), ψ, LinearMap.range e₀_lin, Wc,
    hi₀₁, hi₀₂, hi₀₃, hi₁₂, hi₁₃, hi₂₃, hπ₀, hπ₁, hπ₂, hc_i₃, hf_i₃, hc_ne, hc_inj, hmem,
    cInfU.ne_zero, fun i hi₀ hi₁ hi₂ hce ↦ hcInf_not ⟨⟨i, hi₀, hi₁, hi₂⟩, Units.ext hce⟩,
    fun y hy hno ↦ congrArg Units.val (hcInf_uniq (Units.mk0 y hy) fun ⟨i, hi⟩ ↦
      hno i.val i.property.1 i.property.2.1 i.property.2.2 (congrArg Units.val hi)),
    hψ_0, fun k hk₀ hk₁ hk₂ ↦ by rw [hψ_c ⟨k, hk₀, hk₁, hk₂⟩, hα₀_spec ⟨k, hk₀, hk₁, hk₂⟩],
    by rw [hψ_0, map_zero], ?_, fun k hk₀ hk₁ hk₂ ↦ ?_⟩
  · simpa only [sub_zero, hψ_0] using hW₀_res
  · have hEq : Wc k = (hWc_res ⟨k, hk₀, hk₁, hk₂⟩).choose := by
      dsimp only [Wc]
      split_ifs with h <;> [rfl; exact absurd ⟨hk₀, hk₁, hk₂⟩ h]
    rw [hEq]
    exact (hWc_res ⟨k, hk₀, hk₁, hk₂⟩).choose_spec

end MissingSlope

/-! ### 3. Rottey–Van de Voorde–Thas prime-degree even-characteristic spread extension -/

section EvenOvalSpreadMain

/-- **Rottey–Van de Voorde–Thas prime-degree even-characteristic spread extension**: let `F` be
a finite field of even order `q := |F| > 2`, let `E / F` be a finite field extension of prime
degree `h := [E : F] ≥ 3`, and let `π : ι → Submodule F V` be a finite pseudo-oval whose
projections `projSystemProj π i` from every member `π i` lie in Desarguesian spreads modeled on
`E^2`. Then `π` is contained in a Desarguesian spread of `V` modeled on `E^3`. -/
theorem exists_isDesarguesianSpread_of_even_pseudoOval_proj
    {F E V ι : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    [AddCommGroup V] [Module F V] [Fintype ι]
    (heven : Even (Nat.card F)) (hq2 : 2 < Nat.card F)
    (hh : Nat.Prime (Module.finrank F E)) (hh3 : 3 ≤ Module.finrank F E)
    {π : ι → Submodule F V}
    (hπ : IsPseudoOval (Module.finrank F E) π)
    (hproj : ∀ i : ι, ∃ S' : Set (Submodule F (V ⧸ π i)),
      IsDesarguesianSpread E 2 S' ∧ Set.range (projSystemProj π i) ⊆ S') :
    ∃ S : Set (Submodule F V), IsDesarguesianSpread E 3 S ∧ Set.range π ⊆ S := by
  classical
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank F E)
  have : CharP E 2 := charP_two_field_ext F E heven
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set q : ℕ := Nat.card F
  set h : ℕ := Module.finrank F E
  have : CharP F 2 := charP_two_of_even_natCard heven
  obtain ⟨e, _, hq_pow⟩ := exists_pow_eq_natCard_of_charP (F := F) Nat.prime_two
  have hq4 : 4 ≤ q := by
    have he2 : 2 ≤ e := by
      by_contra hlt
      have hle2 : 2 ^ e ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      omega
    rw [show q = 2 ^ e from hq_pow]
    exact (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide : 0 < 2) he2)
  have hpow_sub : ∀ (r : ℕ) (x y : E), (x - y) ^ (q ^ r) = x ^ (q ^ r) - y ^ (q ^ r) :=
    fun r x y ↦ by
      change (x - y) ^ (Nat.card F ^ r) = x ^ (Nat.card F ^ r) - y ^ (Nat.card F ^ r)
      rw [hq_pow, ← pow_mul]; exact sub_pow_char_pow x y (e * r)
  obtain ⟨i₀, i₁, i₂, _, Φ, c, f, β, cInf, ψ, W₀, Wc,
    _, _, _, _, _, _, hπ₀, hπ₁, hπ₂, _, _, _, _, hmem,
    hcInf_ne0, _, hc_uniq, hψ_0, hψ_c, _, hW₀, hWc⟩ :=
    exists_even_pseudoOval_subspaces_completed heven hh3 hπ hproj
  let g : ι → (E →ₗ[F] E) := fun i ↦ (f i).traceAdjoint
  let Tfun : E → E → Module.End F E := fun k u ↦
    (Algebra.lmul F E (u - k)⁻¹).comp ((conjLmulAlgHom β (ψ u - ψ k)).comp β.toLinearMap)
  have hW_all : ∀ k : E, k ≠ cInf → ∃ Wk : Submodule F (Module.End F E),
      Module.finrank F Wk = h ∧ Set.BijOn (Tfun k) {k}ᶜ ((Wk : Set (Module.End F E)) \ {0}) := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨W₀, hW₀.1, ?_⟩
      simpa [Tfun, sub_zero, hψ_0] using hW₀.2
    · have hex : ∃ i : ι, i ≠ i₀ ∧ i ≠ i₁ ∧ i ≠ i₂ ∧ c i = k := by
        by_contra! hno
        exact hk (hc_uniq k hk0 fun i hi₀ hi₁ hi₂ hci ↦ hno i hi₀ hi₁ hi₂ hci)
      obtain ⟨i, hi₀, hi₁, hi₂, hci⟩ := hex
      subst hci
      exact ⟨Wc i, hWc i hi₀ hi₁ hi₂⟩
  let b : Fin h → E := (qLinearizedFinEquiv F E rfl).symm β.toLinearMap
  have hβ_eval : ∀ x : E, β x = ∑ r : Fin h, b r * x ^ (q ^ (r : ℕ)) :=
    fun x ↦ (qLinearizedFinEquiv_symm_eval rfl β.toLinearMap x).symm
  let coeff : Fin h → (Module.End F E →ₗ[F] E) := fun r ↦
    (LinearMap.proj r).comp ((qLinearizedFinEquiv F E rfl).symm.toLinearMap.restrictScalars F)
  have hcoeff_eq : ∀ (T : Module.End F E) (a : Fin h → E),
      (∀ x : E, T x = ∑ r : Fin h, a r * x ^ (q ^ (r : ℕ))) → ∀ r : Fin h, coeff r T = a r := by
    intro T a ha r
    have hEq : qLinearizedFinEquiv F E rfl a = T := LinearMap.ext fun x ↦ by
      rw [qLinearizedFinEquiv_apply]; exact (ha x).symm
    exact congrFun ((qLinearizedFinEquiv F E rfl).symm_apply_eq.mpr hEq.symm) r
  have hT_coeff : ∀ (k u : E) (r : Fin h),
      coeff r (Tfun k u) = b r * (ψ u - ψ k) ^ (q ^ (r : ℕ)) / (u - k) := by
    intro k u r
    refine hcoeff_eq (Tfun k u) (fun t ↦ b t * (ψ u - ψ k) ^ (q ^ (t : ℕ)) / (u - k)) ?_ r
    intro x
    simp only [Tfun, comp_apply, Algebra.coe_lmul_eq_mul, mul_apply', LinearEquiv.coe_toLinearMap,
      conjLmulAlgHom_apply, β.symm_apply_apply]
    rw [hβ_eval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [mul_pow]; ring
  have h_no_two : ∀ r₁ r₂ : Fin h, r₁ < r₂ → b r₁ = 0 ∨ b r₂ = 0 := by
    intro r₁ r₂ hr12
    by_contra! hne
    obtain ⟨hb₁, hb₂⟩ := hne
    set s : ℕ := (r₂ : ℕ) - (r₁ : ℕ)
    have hs0 : 0 < s := Nat.sub_pos_of_lt hr12
    have hsh : s < h := by omega
    have hcop : Nat.Coprime s h :=
      Nat.coprime_comm.mp (hh.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hs0 hsh))
    have hq_ne0 : q ≠ 0 := by omega
    let φr₁ : E →+* E :=
      { toFun := fun x ↦ x ^ (q ^ (r₁ : ℕ))
        map_one' := one_pow _
        map_mul' := fun x y ↦ mul_pow x y _
        map_zero' := zero_pow (pow_ne_zero _ hq_ne0)
        map_add' := fun x y ↦ by
          change (x + y) ^ (Nat.card F ^ (r₁ : ℕ)) =
            x ^ (Nat.card F ^ (r₁ : ℕ)) + y ^ (Nat.card F ^ (r₁ : ℕ))
          rw [hq_pow, ← pow_mul]; exact add_pow_char_pow x y 2 _ }
    let eφr₁ : E ≃ E :=
      Equiv.ofBijective φr₁ ⟨φr₁.injective, Finite.injective_iff_surjective.mp φr₁.injective⟩
    let f₀ : E ≃ E := ψ.trans eφr₁
    have hf₀0 : f₀ 0 = 0 := by simp [f₀, eφr₁, φr₁, hψ_0, zero_pow (pow_ne_zero _ hq_ne0)]
    have hf₀_app : ∀ u : E, f₀ u = ψ u ^ (q ^ (r₁ : ℕ)) := fun _ ↦ rfl
    have hpow_r₂ : ∀ u k : E, (ψ u - ψ k) ^ (q ^ (r₂ : ℕ)) = (f₀ u - f₀ k) ^ (q ^ s) := by
      intro u k
      rw [show (r₂ : ℕ) = (r₁ : ℕ) + s by omega, pow_add, pow_mul, hpow_sub, hf₀_app, hf₀_app]
    have h_quot_rel : ∀ k : E, k ≠ cInf →
        ∃ Θk : E →ₗ[F] E, Set.InjOn (fun u : E ↦ (f₀ u - f₀ k) / (u - k)) {k}ᶜ ∧
          ∀ u : E, u ≠ k → (f₀ u - f₀ k) ^ (q ^ s) / (u - k) = Θk ((f₀ u - f₀ k) / (u - k)) := by
      intro k hk
      obtain ⟨Wk, hWk_dim, hWk_bij⟩ := hW_all k hk
      let e₁_lin : Wk →ₗ[F] E := (coeff r₁).comp Wk.subtype
      have he₁_inj : Function.Injective e₁_lin := by
        rw [injective_iff_map_eq_zero]
        intro w hw
        by_contra hw0
        have hw_mem : (w : Module.End F E) ∈ (Wk : Set (Module.End F E)) \ {0} :=
          ⟨w.property, fun h0 ↦ hw0 (Subtype.ext (Set.mem_singleton_iff.mp h0))⟩
        obtain ⟨u, hu, huw⟩ := hWk_bij.surjOn hw_mem
        have hku : u ≠ k := hu
        have h0 : b r₁ * ((f₀ u - f₀ k) / (u - k)) = 0 := by
          have hc := hT_coeff k u r₁
          rw [hpow_sub, ← hf₀_app, ← hf₀_app, huw] at hc
          simpa [e₁_lin, mul_div_assoc] using hc.symm.trans hw
        have hdiv0 := (mul_eq_zero.mp h0).resolve_left hb₁
        exact div_ne_zero (sub_ne_zero.mpr (f₀.injective.ne hku)) (sub_ne_zero.mpr hku) hdiv0
      let e₁ : Wk ≃ₗ[F] E := LinearEquiv.ofBijective e₁_lin
        ⟨he₁_inj, (injective_iff_surjective_of_finrank_eq_finrank hWk_dim).mp he₁_inj⟩
      let Θk : E →ₗ[F] E := (Algebra.lmul F E (b r₂)⁻¹).comp
        ((coeff r₂).comp (Wk.subtype.comp (e₁.symm.toLinearMap.comp (Algebra.lmul F E (b r₁)))))
      refine ⟨Θk, ?_, ?_⟩
      · intro u₁ hu₁ u₂ hu₂ heq
        have hw₁ : Tfun k u₁ ∈ Wk := (hWk_bij.mapsTo hu₁).1
        have hw₂ : Tfun k u₂ ∈ Wk := (hWk_bij.mapsTo hu₂).1
        have heq' : (f₀ u₁ - f₀ k) / (u₁ - k) = (f₀ u₂ - f₀ k) / (u₂ - k) := heq
        have hcoeff₁ : coeff r₁ (Tfun k u₁) = coeff r₁ (Tfun k u₂) := by
          rw [hT_coeff, hT_coeff, hpow_sub, hpow_sub, ← hf₀_app u₁, ← hf₀_app u₂, ← hf₀_app k,
            mul_div_assoc, mul_div_assoc, heq']
        have he₁_eq : e₁ ⟨Tfun k u₁, hw₁⟩ = e₁ ⟨Tfun k u₂, hw₂⟩ := hcoeff₁
        exact hWk_bij.injOn hu₁ hu₂ (congrArg Subtype.val (e₁.injective he₁_eq))
      · intro u hu
        have hku : u ≠ k := hu
        have hwu : Tfun k u ∈ Wk := (hWk_bij.mapsTo hku).1
        have he₁_w : e₁ ⟨Tfun k u, hwu⟩ = b r₁ * ((f₀ u - f₀ k) / (u - k)) := by
          change coeff r₁ (Tfun k u) = _
          rw [hT_coeff, hpow_sub, ← hf₀_app, ← hf₀_app, mul_div_assoc]
        have he₁_symm : e₁.symm (b r₁ * ((f₀ u - f₀ k) / (u - k))) = ⟨Tfun k u, hwu⟩ :=
          e₁.symm_apply_eq.mpr he₁_w.symm
        simp only [Θk, comp_apply, Algebra.coe_lmul_eq_mul, mul_apply', LinearEquiv.coe_toLinearMap,
          he₁_symm, Submodule.coe_subtype, hT_coeff, hpow_r₂]
        rw [mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hb₂, one_mul]
    have hcoset : ∀ k : E, k ≠ cInf → ∀ u : E, u ≠ k → ∀ μ : Fˣ, ∃ ν : Fˣ,
        f₀ ((1 - (μ : F)) • k + (μ : F) • u) - f₀ k = (ν : F) • (f₀ u - f₀ k) := by
      intro k hk
      obtain ⟨Θk, hinj_k, hrel_k⟩ := h_quot_rel k hk
      exact FiniteField.affine_coset_preserving_of_qFrob_quot_linear hcop hinj_k hrel_k
    obtain ⟨Θ₀, hinj₀, hrel₀⟩ := h_quot_rel 0 hcInf_ne0.symm
    have hrank : (3 : Cardinal) ≤ Module.rank F E := by
      rw [← Module.finrank_eq_rank]; exact_mod_cast hh3
    obtain ⟨σ, L, hf₀L⟩ :=
      semilinearEquiv_of_affine_coset_preserving (by omega) hrank hf₀0
        (affine_coset_preserving_of_ne hcoset)
    have hinjL : Set.InjOn (fun u : E ↦ L u / u) {0}ᶜ := fun u₁ hu₁ u₂ hu₂ heq ↦
      hinj₀ hu₁ hu₂ (by simpa only [hf₀L, L.map_zero, sub_zero] using heq)
    have hrelL : ∀ u : E, u ≠ 0 → L u ^ (q ^ s) / u = Θ₀ (L u / u) := fun u hu ↦ by
      simpa only [hf₀L, L.map_zero, sub_zero] using hrel₀ u hu
    exact FiniteField.not_exists_semilinear_qLinearized_pow_rel heven hq2 hs0 (by omega) hsh hcop
      ⟨σ, L, Θ₀, hinjL, hrelL⟩
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin h, b r₀ ≠ 0 := by
    by_contra! hb0
    have hβ1 : β 1 = 0 := by rw [hβ_eval 1]; simp [hb0]
    exact one_ne_zero (β.injective (hβ1.trans (map_zero β).symm))
  have hb_zero : ∀ r : Fin h, r ≠ r₀ → b r = 0 := fun r hr ↦ by
    rcases lt_or_gt_of_ne hr with hlt | hgt
    · exact (h_no_two r r₀ hlt).resolve_right hr₀
    · exact (h_no_two r₀ r hgt).resolve_left hr₀
  have hβ_single : ∀ x : E, β x = b r₀ * x ^ (q ^ (r₀ : ℕ)) := fun x ↦ by
    rw [hβ_eval x, Finset.sum_eq_single r₀]
    · intro r _ hr; rw [hb_zero r hr, zero_mul]
    · intro hr; exact False.elim (hr (Finset.mem_univ _))
  have hconj_lmul : ∀ α : E, conjLmulAlgHom β α = Algebra.lmul F E (α ^ (q ^ (r₀ : ℕ))) := by
    intro α; ext x
    have hxx : x = b r₀ * (β.symm x) ^ (q ^ (r₀ : ℕ)) :=
      (β.apply_symm_apply x).symm.trans (hβ_single (β.symm x))
    rw [conjLmulAlgHom_apply, hβ_single, mul_pow, mul_left_comm (b r₀), ← hxx,
      Algebra.coe_lmul_eq_mul, mul_apply']
  have hf_smul : ∀ i, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → ∃ d : E, ∀ x : E, f i x = d * x := by
    intro i hi₀ hi₁ hi₂
    let d : E := (ψ (c i)) ^ (q ^ (r₀ : ℕ))
    have hgi : g i = Algebra.lmul F E d := by
      rw [show g i = conjLmulAlgHom β (ψ (c i)) from (hψ_c i hi₀ hi₁ hi₂).symm, hconj_lmul]
    have hfi : f i = Algebra.lmul F E d := by
      calc f i = (f i).traceAdjoint.traceAdjoint := (traceAdjoint_traceAdjoint _).symm
        _ = (g i).traceAdjoint := rfl
        _ = (Algebra.lmul F E d).traceAdjoint := by rw [hgi]
        _ = Algebra.lmul F E d := traceAdjoint_lmul d
    exact ⟨d, fun x ↦ by rw [hfi, Algebra.coe_lmul_eq_mul, mul_apply']⟩
  refine ⟨(Submodule.map Φ.toLinearMap) '' stdDesarguesianSpread F E 3,
    (isDesarguesianSpread_iff E).mpr ⟨Φ, rfl⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  by_cases hi₀ : i = i₀
  · subst hi₀
    exact ⟨(Submodule.span E {![0, 0, 1]}).restrictScalars F,
      mem_stdDesarguesianSpread.mpr ⟨![0, 0, 1], fun h ↦ one_ne_zero (congrFun h 2), rfl⟩,
      hπ₀.symm⟩
  · by_cases hi₁ : i = i₁
    · subst hi₁
      exact ⟨(Submodule.span E {![1, 0, 0]}).restrictScalars F,
        mem_stdDesarguesianSpread.mpr ⟨![1, 0, 0], fun h ↦ one_ne_zero (congrFun h 0), rfl⟩,
        hπ₁.symm⟩
    · by_cases hi₂ : i = i₂
      · subst hi₂
        exact ⟨(Submodule.span E {![0, 1, 0]}).restrictScalars F,
          mem_stdDesarguesianSpread.mpr ⟨![0, 1, 0], fun h ↦ one_ne_zero (congrFun h 1), rfl⟩,
          hπ₂.symm⟩
      · obtain ⟨d, hd⟩ := hf_smul i hi₀ hi₁ hi₂
        let vi : Fin 3 → E := ![1, c i, d]
        refine ⟨(Submodule.span E {vi}).restrictScalars F,
          mem_stdDesarguesianSpread.mpr ⟨vi, fun h ↦ one_ne_zero (congrFun h 0), rfl⟩, ?_⟩
        ext w
        simp only [Submodule.mem_map]
        constructor
        · rintro ⟨_, hw, rfl⟩
          obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
          change Φ (a • vi) ∈ π i
          rw [hmem i hi₀ hi₁ hi₂, hd]
          exact ⟨by simp [vi, mul_comm], by simp [vi, mul_comm]⟩
        · intro hw
          let v := Φ.symm w
          have hΦv : Φ v = w := Φ.apply_symm_apply w
          have hv_mem := (hmem i hi₀ hi₁ hi₂ v).mp (hΦv ▸ hw)
          refine ⟨v 0 • vi, Submodule.mem_span_singleton.mpr ⟨v 0, rfl⟩, ?_⟩
          have hv_eq : v 0 • vi = v := by
            ext k; fin_cases k
            · simp [vi]
            · simp [vi, hv_mem.1, mul_comm]
            · simp [vi, hv_mem.2, hd, mul_comm]
          rw [hv_eq]; exact hΦv

end EvenOvalSpreadMain

/-! ### 4. Concrete prime-degree pseudo-oval witness over `GF(4)` / `GF(64)` -/

section ConcreteWitness

/-- Concrete positive witness over `GaloisField 2 2` / `GaloisField 2 6`: lifting the `65` points
of the canonical conic `stdTernaryConicForm (GaloisField 2 6)` produces a `65`-element pseudo-oval
of planes in `(GaloisField 2 6)^3` whose projections from all members lie in Desarguesian spreads
modeled on `E^2` and which is contained in `stdDesarguesianSpread (GaloisField 2 2)
(GaloisField 2 6) 3`. -/
theorem exists_isPseudoOval_proj_conic_galoisField_two_two_cube :
    ∃ (_ : Algebra (GaloisField 2 2) (GaloisField 2 6)),
      Even (Nat.card (GaloisField 2 2)) ∧
      2 < Nat.card (GaloisField 2 2) ∧
      Nat.Prime (Module.finrank (GaloisField 2 2) (GaloisField 2 6)) ∧
      3 ≤ Module.finrank (GaloisField 2 2) (GaloisField 2 6) ∧
      ∃ π : Fin 65 → Submodule (GaloisField 2 2) (Fin 3 → GaloisField 2 6),
        Nat.card (Fin 65) = 65 ∧
        IsPseudoOval (Module.finrank (GaloisField 2 2) (GaloisField 2 6)) π ∧
        (∀ i : Fin 65,
          ∃ S' : Set (Submodule (GaloisField 2 2) ((Fin 3 → GaloisField 2 6) ⧸ π i)),
            IsDesarguesianSpread (GaloisField 2 6) 2 S' ∧
            Set.range (projSystemProj π i) ⊆ S') ∧
        (∃ S : Set (Submodule (GaloisField 2 2) (Fin 3 → GaloisField 2 6)),
          IsDesarguesianSpread (GaloisField 2 6) 3 S ∧ Set.range π ⊆ S) := by
  classical
  have hdvd : Module.finrank (ZMod 2) (GaloisField 2 2) ∣
      Module.finrank (ZMod 2) (GaloisField 2 6) := by
    rw [GaloisField.finrank 2 (by decide), GaloisField.finrank 2 (by decide)]; decide
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (F := ZMod 2) (K := GaloisField 2 2) (L := GaloisField 2 6) hdvd
  let _ : Algebra (GaloisField 2 2) (GaloisField 2 6) := φ.toRingHom.toAlgebra
  let F := GaloisField 2 2
  let E := GaloisField 2 6
  have := Fintype.ofFinite E
  have hcardF : Nat.card F = 4 := by rw [GaloisField.card 2 2 (by decide)]; decide
  have hcardE : Nat.card E = 64 := by rw [GaloisField.card 2 6 (by decide)]; decide
  have : Module.Finite F E := Module.Finite.of_finite
  have hfin3 : Module.finrank F E = 3 := by
    have hpow := Module.natCard_eq_pow_finrank (K := F) (V := E)
    rw [hcardE, hcardF] at hpow
    exact Nat.pow_right_injective (by decide : 1 < 4) (hpow.symm.trans (by decide : 64 = 4 ^ 3))
  have hcardOpt : Fintype.card (Option E) = 65 := by
    rw [Fintype.card_option, ← Nat.card_eq_fintype_card, hcardE]
  let eOpt : Option E ≃ Fin 65 := Fintype.equivFinOfCardEq hcardOpt
  have h2E : (2 : E) = 0 := CharTwo.two_eq_zero
  let w₀ : Option E → Fin 3 → E
    | none => ![0, 0, 1]
    | some t => ![1, t, t ^ 2]
  let w : Fin 65 → Fin 3 → E := fun k ↦ w₀ (eOpt.symm k)
  have hw0 : ∀ k, w k ≠ 0 := fun k h ↦ by
    rcases hopt : eOpt.symm k with _ | t
    · have hz := congrFun h 2; simp [w, w₀, hopt] at hz
    · have hz := congrFun h 0; simp [w, w₀, hopt] at hz
  let π : Fin 65 → Submodule F (Fin 3 → E) := fun k ↦
    (Submodule.span E {w k}).restrictScalars F
  have hQ_arc : IsPlanarArc (projectiveQuadric (stdTernaryConicForm E)) :=
    isPlanarArc_projectiveQuadric_of_nondegenerate (by simp) (nondegenerate_stdTernaryConicForm E)
  have hw_Q : ∀ k, mk E (w k) (hw0 k) ∈ projectiveQuadric (stdTernaryConicForm E) := fun k ↦ by
    rw [mk_mem_projectiveQuadric_iff, stdTernaryConicForm_apply]
    rcases hopt : eOpt.symm k with _ | t
    · simp [w, w₀, hopt]
    · simp only [w, w₀, hopt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        one_mul]
      calc t ^ 2 + t ^ 2 = 2 * t ^ 2 := (two_mul _).symm
        _ = 0 := by rw [h2E, zero_mul]
  have hwinj : Function.Injective (fun k ↦ mk E (w k) (hw0 k)) := by
    intro k₁ k₂ h
    apply eOpt.symm.injective
    rcases h1 : eOpt.symm k₁ with _ | t₁ <;> rcases h2 : eOpt.symm k₂ with _ | t₂
    · rfl
    · obtain ⟨c, hc⟩ := (mk_eq_mk_iff' E _ _ _ _).mp h
      have h0 : c = 0 := by simpa [w, w₀, h1, h2] using congrFun hc 0
      have hz := congrFun hc 2; simp [w, w₀, h1, h2, h0] at hz
    · obtain ⟨c, hc⟩ := (mk_eq_mk_iff' E _ _ _ _).mp h
      have h0 := congrFun hc 0; simp [w, w₀, h1, h2] at h0
    · obtain ⟨c, hc⟩ := (mk_eq_mk_iff' E _ _ _ _).mp h
      have h0 : c = 1 := by simpa [w, w₀, h1, h2] using congrFun hc 0
      exact congrArg some (by simpa [w, w₀, h1, h2, h0] using congrFun hc 1 : t₂ = t₁).symm
  have hS : IsDesarguesianSpread E 3 (stdDesarguesianSpread F E 3) :=
    (isDesarguesianSpread_iff E).mpr ⟨LinearEquiv.refl F _, by simp⟩
  have hπ_sub : Set.range π ⊆ stdDesarguesianSpread F E 3 := fun _ ⟨k, hk⟩ ↦
    hk ▸ (mem_stdDesarguesianSpread (E := E)).mpr ⟨w k, hw0 k, rfl⟩
  have hπ_arc : IsPseudoArc (Module.finrank F E) 3 π := by
    rw [isPseudoArc_iff]
    refine ⟨?_, fun o ↦ hS.isSpread.1.1 (π o) (hπ_sub ⟨o, rfl⟩), ?_, ?_⟩
    · rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    · intro o₁ o₂ heq
      apply hwinj; rw [mk_eq_mk_iff']
      exact Submodule.mem_span_singleton.mp
        (show w o₁ ∈ π o₂ from heq ▸ Submodule.subset_span rfl)
    · intro s hs
      obtain ⟨a, b, d, hab, had, hbd, hseq⟩ := Finset.card_eq_three.mp hs
      rw [hseq]
      have hli : LinearIndependent E ![w a, w b, w d] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        by_contra hne
        have hc2 : c 2 ≠ 0 ∨ c 1 ≠ 0 ∨ c 0 ≠ 0 := by
          by_contra! hall; exact hne fun k ↦ by fin_cases k <;> tauto
        have hcol : ∀ {x₀ x₁ x₂ : Fin 65} {α β γ : E},
            x₀ ≠ x₁ → x₀ ≠ x₂ → x₁ ≠ x₂ →
            α • w x₀ + β • w x₁ + γ • w x₂ = 0 → γ ≠ 0 → False := by
          intro x₀ x₁ x₂ α β γ h01 h02 h12 hsum hγ
          have hmem : mk E (w x₂) (hw0 x₂) ∈
              joinLine (mk E (w x₀) (hw0 x₀)) (mk E (w x₁) (hw0 x₁)) := by
            rw [← Subspace.mem_submodule_iff _ (hw0 x₂), submodule_joinLine, submodule_mk,
              submodule_mk]
            have hw2 : w x₂ = (-(γ⁻¹ * α)) • w x₀ + (-(γ⁻¹ * β)) • w x₁ := by
              have h1 : γ • w x₂ = (-α) • w x₀ + (-β) • w x₁ := by
                rw [eq_neg_of_add_eq_zero_right hsum]; module
              rw [← inv_smul_smul₀ hγ (w x₂), h1, smul_add, smul_smul, smul_smul,
                mul_neg, mul_neg]
            rw [hw2]
            exact Submodule.add_mem_sup
              (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
              (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
          exact hQ_arc (hw_Q x₀) (hw_Q x₁) (hw_Q x₂)
            (hwinj.ne h01) (hwinj.ne h02) (hwinj.ne h12) hmem
        have hsum : c 0 • w a + c 1 • w b + c 2 • w d = 0 := by
          simpa [Fin.sum_univ_three, add_assoc] using hc
        rcases hc2 with h2 | h1 | h0
        · exact hcol hab had hbd hsum h2
        · exact hcol had hab hbd.symm (by rw [add_right_comm]; exact hsum) h1
        · exact hcol hbd hab.symm had.symm
            (by rw [add_assoc, add_comm] at hsum; exact hsum) h0
      let b₃ := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
      rw [eq_top_iff]
      intro v _
      have hv_repr := (b₃.sum_repr v).symm
      rw [Fin.sum_univ_three,
        congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) 0,
        congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) 1,
        congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) 2] at hv_repr
      have hmem_span : ∀ (i : Fin 65), i ∈ ({a, b, d} : Finset (Fin 65)) → ∀ α : E,
          α • w i ∈ ⨆ j ∈ ({a, b, d} : Finset (Fin 65)), π j := fun i hi α ↦
        Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hi
          (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
      rw [hv_repr]
      exact Submodule.add_mem _
        (Submodule.add_mem _ (hmem_span a (by simp) _) (hmem_span b (by simp) _))
        (hmem_span d (by simp) _)
  have hπ_oval : IsPseudoOval (Module.finrank F E) π := by
    rw [isPseudoOval_iff]
    refine ⟨hπ_arc, ?_⟩
    rw [Fintype.card_fin, hfin3, hcardF]; decide
  refine ⟨inferInstance, ⟨2, by rw [hcardF]⟩, by rw [hcardF]; decide,
    by rw [hfin3]; decide, by rw [hfin3], π, by simp, hπ_oval, fun i ↦ ?_,
    ⟨stdDesarguesianSpread F E 3, hS, hπ_sub⟩⟩
  refine ⟨_, hS.proj (hπ_sub ⟨i, rfl⟩), ?_⟩
  rintro _ ⟨j, rfl⟩
  refine ⟨π j.val, ⟨hπ_sub ⟨j.val, rfl⟩, fun heq ↦ j.property
      ((isPseudoArc_iff.mp hπ_arc).2.2.1 heq)⟩, rfl⟩

end ConcreteWitness

end Projectivization

end PaperLib
