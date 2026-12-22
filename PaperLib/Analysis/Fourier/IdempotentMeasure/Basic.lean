module

public import PaperLib.Analysis.Fourier.IdempotentMeasure.ComplexRadon
public import Mathlib.Topology.Algebra.PontryaginDual
public import TauCeti.MeasureTheory.Group.TypeTags
public import TauCeti.RepresentationTheory.Compact.Haar

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.RepresentationTheory.Compact.PeterWeyl
import TauCeti.RepresentationTheory.Compact.UnitaryModel

/-!
# Stone–Weierstrass Character Duality, Fourier–Stieltjes Transforms, and Coset Rings

This module develops the compact-abelian harmonic analysis and coset-ring foundations on top of
`PaperLib.Analysis.Fourier.IdempotentMeasure.ComplexRadon`:

1. **Stone–Weierstrass + Haar orthogonality**: on a compact Hausdorff abelian group `G`, any
   subgroup `E ≤ PontryaginDual G` separating points of `G` equals `⊤`
   (`PontryaginDual.subgroup_eq_top_of_separatesPoints`), whence `(Λ^⊥)^⊥ = Λ`
   (`PontryaginDual.dualAnnihilator_annihilator`), every continuous character of a closed subgroup
   extends to `G` (`PontryaginDual.exists_extend_of_isClosed`), and the Riemann–Lebesgue lemma
   holds for `L¹(haarProb G)` (`PontryaginDual.finite_le_norm_l1FourierTransform`).
2. **Fourier–Stieltjes transforms & subgroup Haar measures**: `MeasureTheory.fourierStieltjes`,
   `MeasureTheory.IsIdempotentMeasure`, character multiplication `MeasureTheory.charMul`, and
   closed-subgroup Haar measures `MeasureTheory.subgroupHaarMeasure` /
   `MeasureTheory.subgroupHaarFunctional`.
3. **Coset rings**: `Subgroup.cosetRing` and `AddSubgroup.cosetRing`, with Boolean-algebra closure,
   finite-sum indicator membership, and homomorphism pullback.
4. **Additive bridge**: `MeasureTheory.strongDualToMultiplicative` and
   `MeasureTheory.addFourierStieltjes`.

## Main declarations

* `PontryaginDual.subgroup_eq_top_of_separatesPoints`,
  `PontryaginDual.dualAnnihilator_annihilator`,
  `PontryaginDual.exists_extend_of_isClosed`,
  `PontryaginDual.finite_le_norm_l1FourierTransform`
* `MeasureTheory.fourierStieltjes`, `MeasureTheory.IsIdempotentMeasure`,
  `MeasureTheory.charMul`, `MeasureTheory.subgroupHaarMeasure`,
  `MeasureTheory.subgroupHaarFunctional`
* `Subgroup.cosetRing`, `AddSubgroup.cosetRing`
* `MeasureTheory.strongDualToMultiplicative`, `MeasureTheory.addFourierStieltjes`
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

/-! ### 1. Stone–Weierstrass Character Duality and Riemann–Lebesgue -/

namespace PontryaginDual

section BasicCharacter

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- View a continuous character `γ : PontryaginDual G` as a continuous map `G → ℂ`. -/
@[expose] def toContinuousMapℂ (γ : PontryaginDual G) : C(G, ℂ) where
  toFun x := (γ x : ℂ)
  continuous_toFun := continuous_subtypeVal.comp (ContinuousMapClass.map_continuous γ)

@[simp, grind =]
theorem toContinuousMapℂ_apply (γ : PontryaginDual G) (x : G) :
    toContinuousMapℂ γ x = (γ x : ℂ) :=
  rfl

@[simp]
theorem toContinuousMapℂ_one : toContinuousMapℂ (1 : PontryaginDual G) = 1 := by
  ext x; simp

@[simp]
theorem toContinuousMapℂ_mul (γ₁ γ₂ : PontryaginDual G) :
    toContinuousMapℂ (γ₁ * γ₂) = toContinuousMapℂ γ₁ * toContinuousMapℂ γ₂ := by
  ext x; exact Circle.coe_mul (γ₁ x) (γ₂ x)

@[simp]
theorem toContinuousMapℂ_inv (γ : PontryaginDual G) :
    toContinuousMapℂ γ⁻¹ = star (toContinuousMapℂ γ) := by
  ext x; exact Circle.coe_inv_eq_conj (γ x)

/-- The `⋆`-subalgebra of `C(G, ℂ)` spanned by a subgroup `E ≤ PontryaginDual G`. -/
@[expose] def charSpan (E : Subgroup (PontryaginDual G)) : StarSubalgebra ℂ C(G, ℂ) where
  toSubalgebra :=
    { carrier := Submodule.span ℂ (Set.range fun γ : E ↦ toContinuousMapℂ γ.val)
      mul_mem' := by
        intro f g hf hg
        induction hf using Submodule.span_induction with
        | mem _ hfx =>
          obtain ⟨γ₁, rfl⟩ := hfx
          induction hg using Submodule.span_induction with
          | mem _ hgx =>
            obtain ⟨γ₂, rfl⟩ := hgx
            rw [← toContinuousMapℂ_mul]; exact Submodule.subset_span ⟨γ₁ * γ₂, rfl⟩
          | zero => simp
          | add _ _ _ _ ha hb => rw [mul_add]; exact add_mem ha hb
          | smul c _ _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
        | zero => simp
        | add _ _ _ _ ha hb => rw [add_mul]; exact add_mem ha hb
        | smul c _ _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha
      one_mem' := by rw [← toContinuousMapℂ_one]; exact Submodule.subset_span ⟨1, rfl⟩
      add_mem' := Submodule.add_mem _
      zero_mem' := Submodule.zero_mem _
      algebraMap_mem' c := by
        rw [Algebra.algebraMap_eq_smul_one, ← toContinuousMapℂ_one]
        exact Submodule.smul_mem _ c (Submodule.subset_span ⟨1, rfl⟩) }
  star_mem' := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem _ hfx =>
      obtain ⟨γ, rfl⟩ := hfx
      rw [← toContinuousMapℂ_inv]; exact Submodule.subset_span ⟨γ⁻¹, rfl⟩
    | zero => simp
    | add _ _ _ _ ha hb => rw [star_add]; exact add_mem ha hb
    | smul c _ _ ha => rw [star_smul]; exact Submodule.smul_mem _ (star c) ha

theorem mem_charSpan_of_mem {E : Subgroup (PontryaginDual G)} {γ : PontryaginDual G} (hγ : γ ∈ E) :
    toContinuousMapℂ γ ∈ charSpan E :=
  Submodule.subset_span ⟨⟨γ, hγ⟩, rfl⟩

/-- The annihilator `Λ^⊥` of a subgroup `Λ ≤ PontryaginDual G` inside `G`. -/
@[expose] def annihilator (Λ : Subgroup (PontryaginDual G)) : Subgroup G where
  carrier := {x : G | ∀ γ ∈ Λ, γ x = 1}
  mul_mem' hx hy γ hγ := by rw [_root_.map_mul, hx γ hγ, hy γ hγ, mul_one]
  one_mem' γ _ := _root_.map_one γ
  inv_mem' hx γ hγ := by rw [_root_.map_inv, hx γ hγ, inv_one]

@[simp, grind =]
theorem mem_annihilator_iff {Λ : Subgroup (PontryaginDual G)} {x : G} :
    x ∈ annihilator Λ ↔ ∀ γ ∈ Λ, γ x = 1 :=
  Iff.rfl

theorem isClosed_annihilator (Λ : Subgroup (PontryaginDual G)) :
    IsClosed (annihilator Λ : Set G) := by
  have heq : (annihilator Λ : Set G) = ⋂ γ ∈ Λ, (γ ⁻¹' {1}) := by ext x; simp
  rw [heq]
  exact isClosed_biInter fun γ _ ↦ isClosed_singleton.preimage (ContinuousMapClass.map_continuous γ)

/-- The dual annihilator `H^⊥` of a subgroup `H ≤ G` inside `PontryaginDual G`. -/
@[expose] def dualAnnihilator (H : Subgroup G) : Subgroup (PontryaginDual G) where
  carrier := {γ : PontryaginDual G | ∀ x ∈ H, γ x = 1}
  mul_mem' {γ₁ γ₂} h1 h2 x hx := by
    change γ₁ x * γ₂ x = 1
    rw [h1 x hx, h2 x hx, mul_one]
  one_mem' _ _ := rfl
  inv_mem' {γ} h1 x hx := by
    change (γ x)⁻¹ = 1
    rw [h1 x hx, inv_one]

@[simp, grind =]
theorem mem_dualAnnihilator_iff {H : Subgroup G} {γ : PontryaginDual G} :
    γ ∈ dualAnnihilator H ↔ ∀ x ∈ H, γ x = 1 :=
  Iff.rfl

private def liftQuotientChar {H : Subgroup G} (χ : PontryaginDual G)
    (hχ : χ ∈ dualAnnihilator H) : PontryaginDual (G ⧸ H) where
  toMonoidHom := QuotientGroup.lift H (χ : G →* Circle) fun x hx ↦
    (mem_dualAnnihilator_iff.mp hχ) x hx
  continuous_toFun := (QuotientGroup.isQuotientMap_mk H).continuous_iff.mpr
    (ContinuousMapClass.map_continuous χ)

end BasicCharacter

section CompactAbelian

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G]

section Measurable

variable [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] in
/-- Haar orthogonality on a compact group: the Haar integral of a nontrivial continuous character
vanishes. -/
theorem integral_haarProb_eq_ite (γ : PontryaginDual G) :
    ∫ x, (γ x : ℂ) ∂(TauCeti.haarProb G) = by classical exact if γ = 1 then 1 else 0 := by
  classical
  split_ifs with hγ
  · subst hγ; simp
  · obtain ⟨g₀, hg₀⟩ : ∃ g₀ : G, γ g₀ ≠ 1 := by
      by_contra hall; push Not at hall; exact hγ (PontryaginDual.ext hall)
    have hinv := MeasureTheory.integral_mul_left_eq_self
      (fun x ↦ (γ x : ℂ)) (μ := TauCeti.haarProb G) g₀
    have hmul : ∫ x, (γ (g₀ * x) : ℂ) ∂(TauCeti.haarProb G) =
        (γ g₀ : ℂ) * ∫ x, (γ x : ℂ) ∂(TauCeti.haarProb G) := by
      simp_rw [_root_.map_mul, Circle.coe_mul, integral_const_mul]
    have heq : (1 - (γ g₀ : ℂ)) * ∫ x, (γ x : ℂ) ∂(TauCeti.haarProb G) = 0 := by
      calc (1 - (γ g₀ : ℂ)) * ∫ x, (γ x : ℂ) ∂(TauCeti.haarProb G)
          = ∫ x, (γ x : ℂ) ∂(TauCeti.haarProb G) -
              (γ g₀ : ℂ) * ∫ x, (γ x : ℂ) ∂(TauCeti.haarProb G) := by ring
        _ = 0 := by rw [← hmul, hinv, sub_self]
    exact (mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr fun h ↦ hg₀ (Circle.ext h.symm))

omit [T2Space G] in
/-- **Stone–Weierstrass + Haar orthogonality**: any subgroup `E ≤ PontryaginDual G` separating
points of a compact Hausdorff abelian group `G` equals `⊤`. -/
theorem subgroup_eq_top_of_separatesPoints (E : Subgroup (PontryaginDual G))
    (hsep : ∀ x y : G, x ≠ y → ∃ γ ∈ E, γ x ≠ γ y) : E = ⊤ := by
  classical
  have hsepA : (charSpan E).SeparatesPoints := by
    intro x y hxy
    obtain ⟨γ, hγE, hγxy⟩ := hsep x y hxy
    exact ⟨_, ⟨toContinuousMapℂ γ, mem_charSpan_of_mem hγE, rfl⟩, Circle.coe_injective.ne hγxy⟩
  have hdense : (charSpan E).topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints (charSpan E) hsepA
  rw [eq_top_iff]
  intro χ _
  by_contra hχ
  let Φ : C(G, ℂ) → ℂ := fun f ↦ ∫ x, f x * star (χ x : ℂ) ∂(TauCeti.haarProb G)
  have hΦ_cont : Continuous Φ := by
    let gχ : C(G, ℂ) := ⟨fun x ↦ star (χ x : ℂ),
      continuous_star.comp (continuous_subtypeVal.comp (ContinuousMapClass.map_continuous χ))⟩
    have hcont := (TauCeti.continuous_integral_continuousMap (μ := TauCeti.haarProb G)).comp
      (continuous_id.mul (continuous_const (y := gχ)))
    exact hcont
  have hΦ_span : ∀ f ∈ ((charSpan E : StarSubalgebra ℂ C(G, ℂ)) : Set C(G, ℂ)), Φ f = 0 :=
    fun f hf ↦ by
      have hf' : f ∈ Submodule.span ℂ (Set.range fun γ : E ↦ toContinuousMapℂ γ.val) := hf
      clear hf
      induction hf' using Submodule.span_induction with
      | mem _ hfx =>
        obtain ⟨γ, rfl⟩ := hfx
        have hne : γ.val * χ⁻¹ ≠ 1 := fun h ↦ hχ (mul_inv_eq_one.mp h ▸ γ.property)
        have hint := integral_haarProb_eq_ite (γ.val * χ⁻¹)
        rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim] at hint
        have heq : (fun x : G ↦ toContinuousMapℂ γ.val x * star (χ x : ℂ)) =
            fun x : G ↦ ((γ.val * χ⁻¹) x : ℂ) := by
          ext x
          change ((γ.val x : Circle) : ℂ) * star ((χ x : Circle) : ℂ) =
            ((γ.val x * (χ x)⁻¹ : Circle) : ℂ)
          rw [Circle.coe_mul, Circle.coe_inv_eq_conj]; rfl
        change ∫ x, toContinuousMapℂ γ.val x * star (χ x : ℂ) ∂(TauCeti.haarProb G) = 0
        rw [heq]; exact hint
      | zero => simp [Φ]
      | add f g _ _ hf hg =>
        simp only [Φ, add_apply, add_mul] at hf hg ⊢
        let gχ : C(G, ℂ) := ⟨fun x ↦ star (χ x : ℂ),
          continuous_star.comp (continuous_subtypeVal.comp (ContinuousMapClass.map_continuous χ))⟩
        have hfi : Integrable (fun x ↦ f x * star (χ x : ℂ)) (TauCeti.haarProb G) :=
          ContinuousMap.integrable (f * gχ) (TauCeti.haarProb G)
        have hgi : Integrable (fun x ↦ g x * star (χ x : ℂ)) (TauCeti.haarProb G) :=
          ContinuousMap.integrable (g * gχ) (TauCeti.haarProb G)
        rw [integral_add hfi hgi, hf, hg, add_zero]
      | smul c f _ hf =>
        simp only [Φ, smul_apply, smul_eq_mul, mul_assoc, integral_const_mul] at hf ⊢
        rw [hf, mul_zero]
  have hmem_clos : toContinuousMapℂ χ ∈
      closure ((charSpan E : StarSubalgebra ℂ C(G, ℂ)) : Set C(G, ℂ)) := by
    change toContinuousMapℂ χ ∈ ((charSpan E).topologicalClosure : Set C(G, ℂ))
    rw [hdense]
    exact StarSubalgebra.mem_top
  have h1 : Φ (toContinuousMapℂ χ) = 0 :=
    closure_minimal (fun _ hf ↦ hΦ_span _ hf) (isClosed_eq hΦ_cont continuous_const) hmem_clos
  have h2 : Φ (toContinuousMapℂ χ) = 1 := by
    have hint := integral_haarProb_eq_ite (χ * χ⁻¹)
    rw [ite_eq_left_iff.mpr fun h ↦ (h (mul_inv_cancel χ)).elim] at hint
    have heq : (fun x : G ↦ toContinuousMapℂ χ x * star (χ x : ℂ)) =
        fun x : G ↦ ((χ * χ⁻¹) x : ℂ) := by
      ext x
      change ((χ x : Circle) : ℂ) * star ((χ x : Circle) : ℂ) =
        ((χ x * (χ x)⁻¹ : Circle) : ℂ)
      rw [Circle.coe_mul, Circle.coe_inv_eq_conj]; rfl
    change ∫ x, toContinuousMapℂ χ x * star (χ x : ℂ) ∂(TauCeti.haarProb G) = 1
    rw [heq]; exact hint
  exact zero_ne_one (h1.symm.trans h2)

end Measurable

omit [T2Space G] in
/-- **Double annihilator theorem**: for any subgroup `Λ ≤ PontryaginDual G`, `(Λ^⊥)^⊥ = Λ`. -/
theorem dualAnnihilator_annihilator (Λ : Subgroup (PontryaginDual G)) :
    dualAnnihilator (annihilator Λ) = Λ := by
  refine le_antisymm ?_ (fun γ hγ x hx ↦ hx γ hγ)
  let H := annihilator Λ
  have : IsClosed (H : Set G) := isClosed_annihilator Λ
  have : T2Space (G ⧸ H) := inferInstance
  let _ : MeasurableSpace (G ⧸ H) := borel (G ⧸ H)
  have _ : BorelSpace (G ⧸ H) := ⟨rfl⟩
  let q : G →ₜ* (G ⧸ H) :=
    { toMonoidHom := QuotientGroup.mk' H, continuous_toFun := QuotientGroup.continuous_mk }
  let E : Subgroup (PontryaginDual (G ⧸ H)) :=
    { carrier := {φ : PontryaginDual (G ⧸ H) | φ.comp q ∈ Λ}
      mul_mem' {a b} ha hb := by
        change (a * b).comp q ∈ Λ
        have hcomp : (a * b).comp q = a.comp q * b.comp q :=
          ContinuousMonoidHom.ext fun _ ↦ rfl
        rw [hcomp]; exact Λ.mul_mem ha hb
      one_mem' := by
        change (1 : PontryaginDual (G ⧸ H)).comp q ∈ Λ
        have hcomp : (1 : PontryaginDual (G ⧸ H)).comp q = 1 :=
          ContinuousMonoidHom.ext fun _ ↦ rfl
        rw [hcomp]; exact Λ.one_mem
      inv_mem' {a} ha := by
        change a⁻¹.comp q ∈ Λ
        have hcomp : a⁻¹.comp q = (a.comp q)⁻¹ := ContinuousMonoidHom.ext fun _ ↦ rfl
        rw [hcomp]; exact Λ.inv_mem ha }
  have hE : E = ⊤ := subgroup_eq_top_of_separatesPoints E fun a b hab ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    have hxy : x * y⁻¹ ∉ H := fun hmem ↦ hab <| by
      rw [QuotientGroup.eq]
      simpa [mul_comm] using H.inv_mem hmem
    rw [mem_annihilator_iff] at hxy; push Not at hxy
    obtain ⟨γ, hγΛ, hγne⟩ := hxy
    let φ := liftQuotientChar γ (fun z hz ↦ (mem_annihilator_iff.mp hz) γ hγΛ)
    refine ⟨φ, ?_, ?_⟩
    · change φ.comp q ∈ Λ
      have hcomp : φ.comp q = γ := ContinuousMonoidHom.ext fun _ ↦ rfl
      rw [hcomp]; exact hγΛ
    · intro heq
      apply hγne
      rw [_root_.map_mul, _root_.map_inv, mul_inv_eq_one]
      exact heq
  intro χ hχ
  have hφ : liftQuotientChar χ hχ ∈ E := hE ▸ trivial
  have hcomp : (liftQuotientChar χ hχ).comp q = χ := ContinuousMonoidHom.ext fun _ ↦ rfl
  exact hcomp ▸ hφ

/-- **Character separation for compact Hausdorff abelian groups** (Peter–Weyl + Schur). -/
theorem exists_character_apply_ne {x y : G} (hxy : x ≠ y) :
    ∃ γ : PontryaginDual G, γ x ≠ γ y := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  obtain ⟨n, π, hπ_cont, hπ_ne⟩ := TauCeti.exists_contRepresentation_apply_ne (𝕜 := ℂ) x y hxy
  obtain ⟨e, he⟩ := π.exists_isUnitary_congr hπ_cont
  let ρ := ContinuousLinearEquiv.congr e.toContinuousLinearEquiv π
  have hρ_cont : Continuous ρ :=
    ContinuousLinearEquiv.continuous_congr e.toContinuousLinearEquiv hπ_cont
  have hρ_ne : ρ x ≠ ρ y := fun hcon ↦ hπ_ne <| ContinuousLinearMap.ext fun v ↦
    e.toContinuousLinearEquiv.injective (by
      simpa [ρ] using DFunLike.congr_fun hcon (e.toContinuousLinearEquiv v))
  obtain ⟨m, U, hirr, _, hint, _⟩ := he.exists_orthogonal_irreducible_decomposition
  obtain ⟨i, v, hv_mem, hv_ne⟩ : ∃ (i : Fin m) (v : EuclideanSpace ℂ (Fin n)),
      v ∈ (U i).toSubmodule ∧ ρ x v ≠ ρ y v := by
    by_contra hall; push Not at hall
    apply hρ_ne; refine ContinuousLinearMap.ext fun z ↦ ?_
    have hz : z ∈ ⨆ i, (U i).toSubmodule := hint.submodule_iSup_eq_top ▸ trivial
    rw [Submodule.iSup_eq_span] at hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      simp only [Set.mem_iUnion, SetLike.mem_coe] at hw
      obtain ⟨i, hi⟩ := hw
      exact hall i w hi
    | zero => simp
    | add u₁ u₂ _ _ ha hb => simp [ha, hb]
    | smul c u _ ha => simp [ha]
  have hU : ∀ g, ∀ w ∈ (U i).toSubmodule, ρ g w ∈ (U i).toSubmodule :=
    fun g w hw ↦ (U i).apply_mem_toSubmodule g hw
  let ρV : ContRepresentation ℂ G (U i).toSubmodule :=
    ContRepresentation.subrepresentation ρ (U i).toSubmodule hU
  have hρV_cont : Continuous ρV := ContRepresentation.continuous_subrepresentation hρ_cont
  have hirrV : ρV.toRepresentation.IsIrreducible := by
    rw [ContRepresentation.toRepresentation_subrepresentation]
    exact hirr i
  have hscalar : ∀ k : G, ∃ c : ℂ, ∀ w : (U i).toSubmodule, ρV k w = c • w := fun k ↦ by
    let T : ContIntertwiningMap ρV ρV :=
      { toContinuousLinearMap := ρV k
        isIntertwining' := fun h ↦ ContinuousLinearMap.ext fun w ↦ by
          change ρV k (ρV h w) = ρV h (ρV k w)
          rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← _root_.map_mul,
            mul_comm k h, _root_.map_mul, ContinuousLinearMap.mul_def,
            ContinuousLinearMap.comp_apply] }
    obtain ⟨c₀, hc₀⟩ := ρV.exists_eq_smul_one_of_isIrreducible hirrV T
    refine ⟨c₀, fun w ↦ ?_⟩
    have hw := congrArg (fun S : ContIntertwiningMap ρV ρV ↦ S.toContinuousLinearMap w) hc₀
    simpa [T] using hw
  let v₀ : (U i).toSubmodule := ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, Submodule.smul_mem _ _ hv_mem⟩
  have hv₀_ne : v ≠ 0 := fun h ↦ hv_ne (by simp [h])
  have hv₀_norm : ‖v₀‖ = 1 := by
    change ‖((‖v‖⁻¹ : ℝ) : ℂ) • v‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀_ne)]
  have hv₀_val_norm : ‖(v₀ : EuclideanSpace ℂ (Fin n))‖ = 1 := hv₀_norm
  let c : G → ℂ := fun k ↦ inner ℂ v₀ (ρV k v₀)
  have hck : ∀ k : G, ∀ w : (U i).toSubmodule, ρV k w = c k • w := fun k ↦ by
    obtain ⟨c₀, hc₀⟩ := hscalar k
    have hval : c k = c₀ := by simp [c, hc₀ v₀, inner_smul_right, hv₀_val_norm]
    rwa [hval]
  have hnorm : ∀ k : G, ‖c k‖ = 1 := fun k ↦ by
    have h1 : ‖ρV k v₀‖ = 1 := by
      change ‖(ρV k v₀ : EuclideanSpace ℂ (Fin n))‖ = 1
      rw [ContRepresentation.coe_subrepresentation_apply]
      exact ((ContRepresentation.isUnitary_iff_norm_map ρ).mp he k (v₀ : _)).trans hv₀_val_norm
    rwa [hck k v₀, norm_smul, hv₀_norm, mul_one] at h1
  let χ : PontryaginDual G :=
    { toFun := fun k ↦ ⟨c k, mem_sphere_zero_iff_norm.mpr (hnorm k)⟩
      map_one' := Circle.ext <| by simp [c, hv₀_val_norm]
      map_mul' := fun k₁ k₂ ↦ Circle.ext <| by
        change inner ℂ v₀ (ρV (k₁ * k₂) v₀) = c k₁ * c k₂
        rw [_root_.map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          hck k₂ v₀, hck k₁ (c k₂ • v₀)]
        simp [inner_smul_right, hv₀_val_norm, mul_comm]
      continuous_toFun := Continuous.subtype_mk
        (continuous_const.inner ((ContinuousLinearMap.apply ℂ _ v₀).continuous.comp hρV_cont)) _ }
  refine ⟨χ, fun hχ ↦ hv_ne ?_⟩
  have hceq : c x = c y := congrArg Subtype.val hχ
  have hx' := hck x ⟨v, hv_mem⟩
  have hy' := hck y ⟨v, hv_mem⟩
  have hsub : ρV x ⟨v, hv_mem⟩ = ρV y ⟨v, hv_mem⟩ := by rw [hx', hy', hceq]
  have hsub' := congrArg Subtype.val hsub
  rwa [ContRepresentation.coe_subrepresentation_apply,
    ContRepresentation.coe_subrepresentation_apply] at hsub'

/-- Every continuous character on a closed subgroup `H ≤ G` extends to `G`. -/
theorem exists_extend_of_isClosed {H : Subgroup G} (hH : IsClosed (H : Set G))
    (ψ : PontryaginDual H) :
    ∃ γ : PontryaginDual G, γ.comp ⟨H.subtype, continuous_subtypeVal⟩ = ψ := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  let _ : MeasurableSpace H := borel H
  have _ : BorelSpace H := ⟨rfl⟩
  let ι : H →ₜ* G := ⟨H.subtype, continuous_subtypeVal⟩
  let E : Subgroup (PontryaginDual H) := Subgroup.map (PontryaginDual.map ι).toMonoidHom ⊤
  have hE : E = ⊤ := subgroup_eq_top_of_separatesPoints E fun x y hxy ↦ by
    obtain ⟨γ, hγ⟩ := exists_character_apply_ne (G := G) (Subtype.coe_injective.ne hxy)
    exact ⟨PontryaginDual.map ι γ, ⟨γ, trivial, rfl⟩, hγ⟩
  obtain ⟨γ, _, hγ⟩ := show ψ ∈ E from hE ▸ trivial
  exact ⟨γ, hγ⟩

/-- Density of the character trigonometric polynomial algebra in `C(G, ℂ)` by Stone–Weierstrass. -/
theorem charSpan_top_closure_eq_univ :
    closure ((charSpan (⊤ : Subgroup (PontryaginDual G)) : StarSubalgebra ℂ C(G, ℂ)) :
      Set C(G, ℂ)) = Set.univ := by
  have hsepA : (charSpan (⊤ : Subgroup (PontryaginDual G))).SeparatesPoints := by
    intro x y hxy
    obtain ⟨γ, hγ⟩ := exists_character_apply_ne hxy
    exact ⟨_, ⟨toContinuousMapℂ γ, mem_charSpan_of_mem (E := ⊤) trivial, rfl⟩,
      Circle.coe_injective.ne hγ⟩
  have h := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ hsepA
  ext f
  simp only [Set.mem_univ, iff_true]
  change f ∈ ((charSpan (⊤ : Subgroup (PontryaginDual G))).topologicalClosure : Set C(G, ℂ))
  rw [h]
  trivial

/-- **Riemann–Lebesgue lemma on compact Hausdorff abelian groups**: for `f ∈ L¹(haarProb G)` and
`ε > 0`, only finitely many characters `χ : PontryaginDual G` satisfy
`ε ≤ ‖∫ f χ* d(haarProb G)‖`. -/
theorem finite_le_norm_l1FourierTransform [MeasurableSpace G] [BorelSpace G]
    {f : G → ℂ} (hf : Integrable f (TauCeti.haarProb G)) {ε : ℝ} (hε : 0 < ε) :
    Set.Finite {χ : PontryaginDual G |
      ε ≤ ‖∫ x, f x * star (χ x : ℂ) ∂(TauCeti.haarProb G)‖} := by
  have hdense1 := ContinuousMap.toLp_denseRange (E := ℂ) (α := G) (p := 1)
    (μ := TauCeti.haarProb G) (𝕜 := ℂ) ENNReal.one_ne_top
  obtain ⟨_, ⟨g, rfl⟩, hy_dist⟩ := Metric.mem_closure_iff.mp
    (hdense1.closure_range ▸ Set.mem_univ (hf.toL1 f)) (ε / 2) (half_pos hε)
  have hg_int : ∫ x, ‖f x - g x‖ ∂(TauCeti.haarProb G) < ε / 2 := by
    have hnorm : ‖ContinuousMap.toLp 1 (TauCeti.haarProb G) ℂ g - hf.toL1 f‖ =
        ∫ x, ‖f x - g x‖ ∂(TauCeti.haarProb G) := by
      rw [L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (ContinuousMap.toLp 1 (TauCeti.haarProb G) ℂ g) (hf.toL1 f),
        ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) (TauCeti.haarProb G) g, hf.coeFn_toL1]
        with x hx1 hx2 hx3
      rw [hx1, Pi.sub_apply, hx2, hx3, norm_sub_rev]
    rw [dist_comm, dist_eq_norm] at hy_dist
    exact hnorm ▸ hy_dist
  have hg_mem_clos : g ∈
      closure ((charSpan (⊤ : Subgroup (PontryaginDual G)) : StarSubalgebra ℂ C(G, ℂ)) :
        Set C(G, ℂ)) :=
    (charSpan_top_closure_eq_univ (G := G)) ▸ Set.mem_univ g
  obtain ⟨p, hp_mem, hp_dist⟩ := Metric.mem_closure_iff.mp hg_mem_clos (ε / 2) (half_pos hε)
  have hspan_top : ∀ q ∈ (charSpan (⊤ : Subgroup (PontryaginDual G)) : Set C(G, ℂ)),
      q ∈ Submodule.span ℂ (Set.range fun γ : PontryaginDual G ↦ toContinuousMapℂ γ) := by
    intro q hq
    have hq' : q ∈ Submodule.span ℂ (Set.range fun γ : (⊤ : Subgroup (PontryaginDual G)) ↦
        toContinuousMapℂ γ.val) := hq
    clear hq
    induction hq' using Submodule.span_induction with
    | mem _ hx => obtain ⟨γ, rfl⟩ := hx; exact Submodule.subset_span ⟨γ.val, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
    | smul c _ _ ha => exact Submodule.smul_mem _ c ha
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hspan_top p hp_mem)
  have hp_zero : ∀ χ ∉ c.support, ∫ x, p x * star (χ x : ℂ) ∂(TauCeti.haarProb G) = 0 := by
    intro χ hχ
    have hp_eq : ∀ x, p x = ∑ γ ∈ c.support, c γ * (γ x : ℂ) := fun x ↦ by
      rw [← hc]
      simp [Finsupp.sum, smul_eq_mul]
    simp_rw [hp_eq, Finset.sum_mul]
    rw [integral_finsetSum]
    · refine Finset.sum_eq_zero fun γ hγ ↦ ?_
      have hne : γ * χ⁻¹ ≠ 1 := fun h ↦ hχ (mul_inv_eq_one.mp h ▸ hγ)
      have hint := integral_haarProb_eq_ite (γ * χ⁻¹)
      simp only [hne, ↓reduceIte] at hint
      have heq : (fun x : G ↦ c γ * (γ x : ℂ) * star (χ x : ℂ)) =
          fun x : G ↦ c γ * ((γ * χ⁻¹) x : ℂ) := by
        ext x
        change c γ * ((γ x : Circle) : ℂ) * star ((χ x : Circle) : ℂ) =
          c γ * ((γ x * (χ x)⁻¹ : Circle) : ℂ)
        rw [Circle.coe_mul, Circle.coe_inv_eq_conj, mul_assoc]; rfl
      rw [heq, integral_const_mul, hint, mul_zero]
    · intro γ _
      exact ((ContinuousMap.integrable ((toContinuousMapℂ γ) * toContinuousMapℂ χ⁻¹)
        (TauCeti.haarProb G)).const_mul (c γ)).congr (ae_of_all _ fun x ↦ by
          simp [mul_assoc])
  refine (c.support.finite_toSet).subset fun χ hχ ↦ ?_
  by_contra hχ_not
  have hp_int : Integrable (fun x ↦ p x * star (χ x : ℂ)) (TauCeti.haarProb G) :=
    (ContinuousMap.integrable (p * toContinuousMapℂ χ⁻¹) (TauCeti.haarProb G)).congr
      (ae_of_all _ fun x ↦ by simp)
  have hχ_meas : AEStronglyMeasurable (fun x : G ↦ star (χ x : ℂ)) (TauCeti.haarProb G) :=
    (continuous_star.comp (continuous_subtypeVal.comp
      (ContinuousMapClass.map_continuous χ))).aestronglyMeasurable
  have hf_int : Integrable (fun x ↦ f x * star (χ x : ℂ)) (TauCeti.haarProb G) :=
    (hf.bdd_mul hχ_meas (ae_of_all _ fun x ↦ (by simp : ‖star (χ x : ℂ)‖ ≤ 1))).congr
      (ae_of_all _ fun x ↦ mul_comm _ _)
  have hsub : ∫ x, f x * star (χ x : ℂ) ∂(TauCeti.haarProb G) =
      ∫ x, (f x - p x) * star (χ x : ℂ) ∂(TauCeti.haarProb G) := by
    simp_rw [sub_mul]; rw [integral_sub hf_int hp_int, hp_zero χ hχ_not, sub_zero]
  have hle1 : ‖∫ x, f x * star (χ x : ℂ) ∂(TauCeti.haarProb G)‖ ≤
      ∫ x, ‖f x - p x‖ ∂(TauCeti.haarProb G) := by
    rw [hsub]
    exact (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae <| ae_of_all _ fun x ↦ by simp)
  have hle2 : ∫ x, ‖f x - p x‖ ∂(TauCeti.haarProb G) ≤
      ∫ x, ‖f x - g x‖ ∂(TauCeti.haarProb G) + ∫ x, ‖g x - p x‖ ∂(TauCeti.haarProb G) := by
    have hint1 : Integrable (fun x ↦ ‖f x - g x‖) (TauCeti.haarProb G) :=
      (hf.sub (g.integrable _)).norm
    have hint2 : Integrable (fun x ↦ ‖g x - p x‖) (TauCeti.haarProb G) :=
      ((g.integrable _).sub (p.integrable _)).norm
    rw [← integral_add hint1 hint2]
    exact integral_mono (hf.sub (p.integrable _)).norm (hint1.add hint2)
      fun x ↦ norm_sub_le_norm_sub_add_norm_sub (f x) (g x) (p x)
  have hle3 : ∫ x, ‖g x - p x‖ ∂(TauCeti.haarProb G) < ε / 2 :=
    (calc ∫ x, ‖g x - p x‖ ∂(TauCeti.haarProb G)
        ≤ ∫ _ : G, ‖g - p‖ ∂(TauCeti.haarProb G) :=
          integral_mono ((g.integrable _).sub (p.integrable _)).norm (integrable_const _)
            fun x ↦ (g - p).norm_coe_le_norm x
      _ = ‖g - p‖ := by simp).trans_lt (dist_eq_norm g p ▸ dist_comm g p ▸ hp_dist)
  exact (not_le_of_gt (by linarith :
    ‖∫ x, f x * star (χ x : ℂ) ∂(TauCeti.haarProb G)‖ < ε)) hχ

end CompactAbelian

end PontryaginDual

/-! ### 2. Fourier–Stieltjes Transforms, Character Multiplication, and Subgroup Haar Measures -/

namespace MeasureTheory

section FourierStieltjesBasic

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- The Fourier–Stieltjes transform of `μ : StrongDual ℂ C(G, ℂ)` at `γ : PontryaginDual G`:
$\hat{\mu}(\gamma) = \mu(\overline{\gamma})$. -/
@[expose] def fourierStieltjes (μ : StrongDual ℂ C(G, ℂ)) (γ : PontryaginDual G) : ℂ :=
  μ (PontryaginDual.toContinuousMapℂ γ⁻¹)

@[simp, grind =]
theorem fourierStieltjes_apply (μ : StrongDual ℂ C(G, ℂ)) (γ : PontryaginDual G) :
    fourierStieltjes μ γ = μ (PontryaginDual.toContinuousMapℂ γ⁻¹) :=
  rfl

theorem fourierStieltjes_zero (γ : PontryaginDual G) :
    fourierStieltjes (0 : StrongDual ℂ C(G, ℂ)) γ = 0 :=
  rfl

theorem fourierStieltjes_add (μ ν : StrongDual ℂ C(G, ℂ)) (γ : PontryaginDual G) :
    fourierStieltjes (μ + ν) γ = fourierStieltjes μ γ + fourierStieltjes ν γ :=
  rfl

theorem fourierStieltjes_sub (μ ν : StrongDual ℂ C(G, ℂ)) (γ : PontryaginDual G) :
    fourierStieltjes (μ - ν) γ = fourierStieltjes μ γ - fourierStieltjes ν γ :=
  rfl

theorem fourierStieltjes_smul (c : ℂ) (μ : StrongDual ℂ C(G, ℂ)) (γ : PontryaginDual G) :
    fourierStieltjes (c • μ) γ = c * fourierStieltjes μ γ :=
  rfl

theorem norm_fourierStieltjes_le [CompactSpace G] (μ : StrongDual ℂ C(G, ℂ))
    (γ : PontryaginDual G) : ‖fourierStieltjes μ γ‖ ≤ ‖μ‖ := by
  have hnorm : ‖PontryaginDual.toContinuousMapℂ γ⁻¹‖ ≤ 1 :=
    (ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ by simp
  exact (μ.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hnorm)

/-- A finite complex Radon measure `μ` is **idempotent** if its Fourier–Stieltjes transform
takes values in `{0, 1}`. -/
@[expose] def IsIdempotentMeasure (μ : StrongDual ℂ C(G, ℂ)) : Prop :=
  ∀ γ : PontryaginDual G, fourierStieltjes μ γ = 0 ∨ fourierStieltjes μ γ = 1

@[simp, grind =]
theorem isIdempotentMeasure_iff (μ : StrongDual ℂ C(G, ℂ)) :
    IsIdempotentMeasure μ ↔
      ∀ γ : PontryaginDual G, fourierStieltjes μ γ = 0 ∨ fourierStieltjes μ γ = 1 :=
  Iff.rfl

theorem isIdempotentMeasure_iff_mul_self (μ : StrongDual ℂ C(G, ℂ)) :
    IsIdempotentMeasure μ ↔
      ∀ γ : PontryaginDual G,
        fourierStieltjes μ γ * fourierStieltjes μ γ = fourierStieltjes μ γ := by
  refine forall_congr' fun γ ↦ ⟨fun h ↦ by rcases h with h | h <;> rw [h] <;> norm_num, fun h ↦ ?_⟩
  have hfac : fourierStieltjes μ γ * (fourierStieltjes μ γ - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- Modulation of a Radon functional `μ` by a character `γ : PontryaginDual G`:
`(charMul γ μ) f = μ (γ · f)`. -/
@[expose] def charMul [CompactSpace G] (γ : PontryaginDual G) (μ : StrongDual ℂ C(G, ℂ)) :
    StrongDual ℂ C(G, ℂ) :=
  LinearMap.mkContinuous
    { toFun f := μ (PontryaginDual.toContinuousMapℂ γ * f)
      map_add' f g := by rw [mul_add, map_add]
      map_smul' c f := by rw [mul_smul_comm, map_smul, RingHom.id_apply] }
    ‖μ‖ fun f ↦ by
      have hnorm : ‖PontryaginDual.toContinuousMapℂ γ * f‖ ≤ ‖f‖ :=
        (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ by
          change ‖(γ x : ℂ) * f x‖ ≤ ‖f‖
          rw [norm_mul, Circle.norm_coe, one_mul]
          exact f.norm_coe_le_norm x
      exact (μ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))

section CharMulAPI

variable [CompactSpace G]

@[simp, grind =]
theorem charMul_apply (γ : PontryaginDual G) (μ : StrongDual ℂ C(G, ℂ)) (f : C(G, ℂ)) :
    charMul γ μ f = μ (PontryaginDual.toContinuousMapℂ γ * f) :=
  rfl

@[simp]
theorem charMul_one (μ : StrongDual ℂ C(G, ℂ)) : charMul 1 μ = μ := by ext f; simp

@[simp]
theorem charMul_mul (γ₁ γ₂ : PontryaginDual G) (μ : StrongDual ℂ C(G, ℂ)) :
    charMul (γ₁ * γ₂) μ = charMul γ₁ (charMul γ₂ μ) := by
  ext f; simp [mul_assoc, mul_left_comm]

@[simp]
theorem charMul_add (γ : PontryaginDual G) (μ ν : StrongDual ℂ C(G, ℂ)) :
    charMul γ (μ + ν) = charMul γ μ + charMul γ ν := by ext f; simp

@[simp]
theorem charMul_smul (γ : PontryaginDual G) (c : ℂ) (μ : StrongDual ℂ C(G, ℂ)) :
    charMul γ (c • μ) = c • charMul γ μ := by ext f; simp

@[simp]
theorem norm_charMul (γ : PontryaginDual G) (μ : StrongDual ℂ C(G, ℂ)) :
    ‖charMul γ μ‖ = ‖μ‖ := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _) ?_
  have h1 : μ = charMul γ⁻¹ (charMul γ μ) := by rw [← charMul_mul, inv_mul_cancel, charMul_one]
  conv_lhs => rw [h1]
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

theorem fourierStieltjes_charMul (γ : PontryaginDual G) (μ : StrongDual ℂ C(G, ℂ))
    (χ : PontryaginDual G) :
    fourierStieltjes (charMul γ μ) χ = fourierStieltjes μ (γ⁻¹ * χ) := by
  simp [fourierStieltjes, mul_inv_rev, mul_comm]

theorem continuous_charMul (γ : PontryaginDual G) :
    Continuous (fun ν : WeakDual ℂ C(G, ℂ) ↦
      StrongDual.toWeakDual (charMul γ (WeakDual.toStrongDual ν))) :=
  WeakDual.continuous_of_continuous_eval fun f ↦
    WeakDual.continuous_eval continuous_id (PontryaginDual.toContinuousMapℂ γ * f)

end CharMulAPI

end FourierStieltjesBasic

section FourierStieltjesCompact

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G]

/-- Uniqueness of the Fourier–Stieltjes transform on compact Hausdorff abelian groups. -/
theorem eq_of_fourierStieltjes_eq {μ ν : StrongDual ℂ C(G, ℂ)}
    (h : ∀ γ : PontryaginDual G, fourierStieltjes μ γ = fourierStieltjes ν γ) : μ = ν := by
  ext f
  have hmem : f ∈
      closure ((PontryaginDual.charSpan (⊤ : Subgroup (PontryaginDual G)) :
        StarSubalgebra ℂ C(G, ℂ)) : Set C(G, ℂ)) :=
    (PontryaginDual.charSpan_top_closure_eq_univ (G := G)) ▸ Set.mem_univ f
  refine closure_minimal (fun g hg ↦ ?_) (isClosed_eq μ.continuous ν.continuous) hmem
  have hg' : g ∈ Submodule.span ℂ (Set.range fun γ : (⊤ : Subgroup (PontryaginDual G)) ↦
      PontryaginDual.toContinuousMapℂ γ.val) := hg
  clear hg
  induction hg' using Submodule.span_induction with
  | mem _ hx => obtain ⟨γ, rfl⟩ := hx; simpa [fourierStieltjes] using h γ.val⁻¹
  | zero => simp
  | add _ _ _ _ ha hb => change μ _ = ν _; rw [map_add, map_add, ha, hb]
  | smul c _ _ ha => change μ _ = ν _; rw [map_smul, map_smul, ha]

variable [MeasurableSpace G] [BorelSpace G]

omit [IsTopologicalGroup G] in
/-- Character modulation preserves the total-variation Borel measure: `|γ · μ| = |μ|`. -/
theorem totalVariationMeasure_charMul (γ : PontryaginDual G) (μ : StrongDual ℂ C(G, ℂ)) :
    ComplexRadon.totalVariationMeasure (charMul γ μ) = ComplexRadon.totalVariationMeasure μ := by
  refine le_antisymm ?_ ?_
  · refine ComplexRadon.totalVariationMeasure_le_of_forall_norm_le _ _ fun f ↦ ?_
    rw [charMul_apply]
    exact (ComplexRadon.norm_apply_le_integral_norm μ _).trans_eq
      (integral_congr_ae <| ae_of_all _ fun x ↦ by simp)
  · conv_lhs =>
      rw [show μ = charMul γ⁻¹ (charMul γ μ) by rw [← charMul_mul, inv_mul_cancel, charMul_one]]
    refine ComplexRadon.totalVariationMeasure_le_of_forall_norm_le _ _ fun f ↦ ?_
    rw [charMul_apply]
    exact (ComplexRadon.norm_apply_le_integral_norm (charMul γ μ) _).trans_eq
      (integral_congr_ae <| ae_of_all _ fun x ↦ by simp)

/-- The normalized Haar probability measure of a closed subgroup `H ≤ G`, pushed forward to `G`. -/
@[expose] def subgroupHaarMeasure {H : Subgroup G} (hH : IsClosed (H : Set G)) : Measure G :=
  let _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  (TauCeti.haarProb H).map Subtype.val

/-- Pushing forward normalized Haar probability measure along `Subtype.val` yields a
probability measure on `G`. -/
instance isProbabilityMeasure_subgroupHaarMeasure {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    IsProbabilityMeasure (subgroupHaarMeasure hH) := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  rw [subgroupHaarMeasure]
  exact (Measure.isProbabilityMeasure_map_iff continuous_subtypeVal.aemeasurable).mpr inferInstance

/-- The pushforward Haar measure of a closed subgroup `H ≤ G` is regular. -/
instance regular_subgroupHaarMeasure {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    (subgroupHaarMeasure hH).Regular := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  have hH_reg : (TauCeti.haarProb H).Regular := by
    rw [TauCeti.haarProb_def]
    exact Measure.Regular.smul (ENNReal.inv_ne_top.mpr (NeZero.ne _))
  have houter : (subgroupHaarMeasure hH).OuterRegular := by
    refine ⟨fun A hA r hr ↦ ?_⟩
    rw [subgroupHaarMeasure, Measure.map_apply continuous_subtypeVal.measurable hA] at hr
    obtain ⟨V, hAV, hVopen, hVr⟩ := hH_reg.toOuterRegular.outerRegular
      (hA.preimage continuous_subtypeVal.measurable) r hr
    obtain ⟨W, hWopen, hWV⟩ := isOpen_induced_iff.mp hVopen
    refine ⟨W ∪ (H : Set G)ᶜ, fun x hx ↦ ?_, hWopen.union hH.isOpen_compl, ?_⟩
    · by_cases hxH : x ∈ (H : Set G)
      · left; exact (Set.ext_iff.mp hWV ⟨x, hxH⟩).mpr (hAV hx)
      · right; exact hxH
    · rw [subgroupHaarMeasure, Measure.map_apply continuous_subtypeVal.measurable
        (hWopen.union hH.isOpen_compl).measurableSet]
      have hpre : Subtype.val ⁻¹' (W ∪ (H : Set G)ᶜ) = V := by
        ext ⟨x, hxH⟩; simp [← hWV, hxH]
      rwa [hpre]
  refine ⟨fun U hU r hr ↦ ?_⟩
  rw [subgroupHaarMeasure,
    Measure.map_apply continuous_subtypeVal.measurable hU.measurableSet] at hr
  obtain ⟨K, hKU, hKcomp, hKr⟩ := hH_reg.innerRegular (hU.preimage continuous_subtypeVal) r hr
  refine ⟨Subtype.val '' K, Set.image_subset_iff.mpr hKU, hKcomp.image continuous_subtypeVal, ?_⟩
  rw [subgroupHaarMeasure, Measure.map_apply continuous_subtypeVal.measurable
    (hKcomp.image continuous_subtypeVal).measurableSet]
  exact hKr.trans_le (measure_mono (Set.subset_preimage_image Subtype.val K))

/-- The normalized Haar functional `m_H : StrongDual ℂ C(G, ℂ)` of a closed subgroup `H ≤ G`. -/
@[expose] def subgroupHaarFunctional {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    StrongDual ℂ C(G, ℂ) :=
  ComplexRadon.ofDensity (subgroupHaarMeasure hH) (fun _ ↦ 1) (integrable_const 1)

omit [T2Space G] in
@[simp, grind =]
theorem subgroupHaarFunctional_apply {H : Subgroup G} (hH : IsClosed (H : Set G)) (f : C(G, ℂ)) :
    subgroupHaarFunctional hH f = ∫ x, f x ∂(subgroupHaarMeasure hH) := by
  simp [subgroupHaarFunctional]

omit [T2Space G] in
theorem subgroupHaarFunctional_apply_eq_haarProb {H : Subgroup G} (hH : IsClosed (H : Set G))
    [CompactSpace H] (f : C(G, ℂ)) :
    subgroupHaarFunctional hH f = ∫ x : H, f x.val ∂(TauCeti.haarProb H) := by
  rw [subgroupHaarFunctional_apply, subgroupHaarMeasure,
    integral_map continuous_subtypeVal.aemeasurable f.continuous.aestronglyMeasurable]

@[simp]
theorem totalVariationMeasure_subgroupHaarFunctional {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    ComplexRadon.totalVariationMeasure (subgroupHaarFunctional hH) = subgroupHaarMeasure hH := by
  rw [subgroupHaarFunctional, ComplexRadon.totalVariationMeasure_ofDensity_eq]
  simp

omit [T2Space G] in
/-- The Fourier–Stieltjes transform of `γ · m_H` is the indicator of the coset `γ • H^⊥`. -/
theorem fourierStieltjes_charMul_subgroupHaarFunctional {H : Subgroup G} (hH : IsClosed (H : Set G))
    (γ χ : PontryaginDual G) :
    fourierStieltjes (charMul γ (subgroupHaarFunctional hH)) χ =
      by classical exact
        if χ ∈ γ • (PontryaginDual.dualAnnihilator H : Set (PontryaginDual G)) then 1 else 0 := by
  classical
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  rw [fourierStieltjes_charMul, fourierStieltjes_apply, subgroupHaarFunctional_apply_eq_haarProb]
  let ι : H →ₜ* G := ⟨H.subtype, continuous_subtypeVal⟩
  let ψ : PontryaginDual H := (γ * χ⁻¹).comp ι
  have heq : (fun x : H ↦ (PontryaginDual.toContinuousMapℂ (γ⁻¹ * χ)⁻¹ x.val : ℂ)) =
      fun x : H ↦ (ψ x : ℂ) := by
    ext x
    change (((γ⁻¹ * χ)⁻¹ x.val : Circle) : ℂ) = ((γ * χ⁻¹) x.val : ℂ)
    rw [mul_inv_rev, inv_inv, mul_comm]
  simp_rw [heq, PontryaginDual.integral_haarProb_eq_ite ψ]
  congr 1
  rw [eq_iff_iff]
  constructor
  · intro hψ
    refine ⟨γ⁻¹ * χ, fun x hx ↦ ?_, by simp⟩
    have h1 : γ x * (χ x)⁻¹ = 1 := DFunLike.congr_fun hψ ⟨x, hx⟩
    change (γ x)⁻¹ * χ x = 1
    rw [inv_mul_eq_one, ← mul_inv_eq_one, h1]
  · rintro ⟨η, hη, rfl⟩
    refine PontryaginDual.ext fun ⟨x, hx⟩ ↦ ?_
    change γ x * (γ x * η x)⁻¹ = 1
    rw [hη x hx, mul_one, mul_inv_cancel]

end FourierStieltjesCompact

end MeasureTheory

/-! ### 3. Coset Rings -/

namespace Subgroup

/-- The **coset ring** of a group `A`: the smallest family of subsets of `A` containing all left
cosets `a • (H : Set A)` and closed under `∅`, `ᶜ`, and `∩`. -/
@[expose, to_additive
/-- The **coset ring** of an additive group `A`: the smallest family of subsets of `A` containing
all left cosets `a +ᵥ (H : Set A)` and closed under `∅`, `ᶜ`, and `∩`. -/]
def cosetRing (A : Type*) [Group A] : Set (Set A) :=
  {s : Set A | ∀ S : Set (Set A),
    (∀ (a : A) (H : Subgroup A), a • (H : Set A) ∈ S) →
    ∅ ∈ S → (∀ t ∈ S, tᶜ ∈ S) → (∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ∩ t₂ ∈ S) → s ∈ S}

section CosetRingAPI

variable {A B : Type*} [Group A] [Group B]

@[to_additive]
theorem coset_mem_cosetRing (a : A) (H : Subgroup A) : a • (H : Set A) ∈ cosetRing A :=
  fun _ hcos _ _ _ ↦ hcos a H

@[to_additive]
theorem empty_mem_cosetRing : (∅ : Set A) ∈ cosetRing A :=
  fun _ _ hempty _ _ ↦ hempty

@[to_additive]
theorem compl_mem_cosetRing {s : Set A} (hs : s ∈ cosetRing A) : sᶜ ∈ cosetRing A :=
  fun S hcos hempty hcompl hinter ↦ hcompl s (hs S hcos hempty hcompl hinter)

@[to_additive]
theorem inter_mem_cosetRing {s t : Set A} (hs : s ∈ cosetRing A) (ht : t ∈ cosetRing A) :
    s ∩ t ∈ cosetRing A :=
  fun S hcos hempty hcompl hinter ↦
    hinter s (hs S hcos hempty hcompl hinter) t (ht S hcos hempty hcompl hinter)

@[to_additive]
theorem univ_mem_cosetRing : (Set.univ : Set A) ∈ cosetRing A := by
  simpa using compl_mem_cosetRing (empty_mem_cosetRing (A := A))

@[to_additive]
theorem union_mem_cosetRing {s t : Set A} (hs : s ∈ cosetRing A) (ht : t ∈ cosetRing A) :
    s ∪ t ∈ cosetRing A := by
  rw [← compl_compl (s ∪ t), compl_union]
  exact compl_mem_cosetRing (inter_mem_cosetRing (compl_mem_cosetRing hs) (compl_mem_cosetRing ht))

@[to_additive]
theorem sdiff_mem_cosetRing {s t : Set A} (hs : s ∈ cosetRing A) (ht : t ∈ cosetRing A) :
    s \ t ∈ cosetRing A :=
  inter_mem_cosetRing hs (compl_mem_cosetRing ht)

@[to_additive]
theorem symmDiff_mem_cosetRing {s t : Set A} (hs : s ∈ cosetRing A) (ht : t ∈ cosetRing A) :
    symmDiff s t ∈ cosetRing A :=
  union_mem_cosetRing (sdiff_mem_cosetRing hs ht) (sdiff_mem_cosetRing ht hs)

@[to_additive]
theorem cosetRing_induction {P : Set A → Prop}
    (hcos : ∀ (a : A) (H : Subgroup A), P (a • (H : Set A))) (hempty : P ∅)
    (hcompl : ∀ s, P s → P sᶜ) (hinter : ∀ s t, P s → P t → P (s ∩ t))
    {s : Set A} (hs : s ∈ cosetRing A) : P s :=
  hs {t | P t} hcos hempty hcompl (fun s hs t ht ↦ hinter s t hs ht)

@[to_additive]
theorem biUnion_mem_cosetRing {ι : Type*} (s : Finset ι) {f : ι → Set A}
    (hf : ∀ i ∈ s, f i ∈ cosetRing A) : (⋃ i ∈ s, f i) ∈ cosetRing A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [empty_mem_cosetRing]
  | insert i s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact union_mem_cosetRing (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

@[to_additive]
theorem biInter_mem_cosetRing {ι : Type*} (s : Finset ι) {f : ι → Set A}
    (hf : ∀ i ∈ s, f i ∈ cosetRing A) : (⋂ i ∈ s, f i) ∈ cosetRing A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [univ_mem_cosetRing]
  | insert i s _ ih =>
    rw [Finset.set_biInter_insert]
    exact inter_mem_cosetRing (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- The nonzero support of a finite `ℤ`-linear combination of indicators of coset-ring sets lies
in `cosetRing A`. -/
@[to_additive
/-- The nonzero support of a finite `ℤ`-linear combination of indicators of additive coset-ring sets
lies in `AddSubgroup.cosetRing A`. -/]
theorem support_finsetSum_indicator_mem_cosetRing {ι : Type*} (s : Finset ι) (c : ι → ℤ)
    {C : ι → Set A} (hC : ∀ i ∈ s, C i ∈ cosetRing A) :
    {x : A | by classical exact ∑ i ∈ s, (if x ∈ C i then c i else 0) ≠ 0} ∈ cosetRing A := by
  classical
  let P : Set A := ⋃ t ∈ s.powerset.filter (fun t ↦ ∑ i ∈ t, c i ≠ 0),
    ((⋂ i ∈ t, C i) ∩ (⋂ i ∈ s \ t, (C i)ᶜ))
  have hP_eq : {x : A | ∑ i ∈ s, (if x ∈ C i then c i else 0) ≠ 0} = P := by
    ext x
    simp only [Set.mem_ofPred_eq, P, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Finset.mem_sdiff, exists_prop]
    let t := s.filter (fun i ↦ x ∈ C i)
    rw [show ∑ i ∈ s, (if x ∈ C i then c i else 0) = ∑ i ∈ t, c i from (Finset.sum_filter _ _).symm]
    refine ⟨fun hne ↦ ⟨t, ⟨Finset.filter_subset _ _, hne⟩,
      fun i hi ↦ (Finset.mem_filter.mp hi).2,
      fun i hi hxi ↦ hi.2 (Finset.mem_filter.mpr ⟨hi.1, hxi⟩)⟩, ?_⟩
    rintro ⟨u, ⟨hus, hne⟩, h1, h2⟩
    have hut : u = t := Finset.ext fun i ↦
      ⟨fun hi ↦ Finset.mem_filter.mpr ⟨hus hi, h1 i hi⟩, fun hi ↦ by
        obtain ⟨his, hxi⟩ := Finset.mem_filter.mp hi
        by_contra hiu; exact h2 i ⟨his, hiu⟩ hxi⟩
    rwa [← hut]
  rw [hP_eq]
  refine biUnion_mem_cosetRing _ fun t ht ↦ inter_mem_cosetRing ?_ ?_
  · exact biInter_mem_cosetRing t fun i hi ↦
      hC i ((Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1) hi)
  · exact biInter_mem_cosetRing (s \ t) fun i hi ↦
      compl_mem_cosetRing (hC i (Finset.mem_sdiff.mp hi).1)

/-- The preimage of a coset-ring set under a group homomorphism belongs to `cosetRing A`. -/
@[to_additive
/-- The preimage of an additive coset-ring set under an additive group homomorphism belongs to
`AddSubgroup.cosetRing A`. -/]
theorem preimage_mem_cosetRing (φ : A →* B) {s : Set B} (hs : s ∈ cosetRing B) :
    φ ⁻¹' s ∈ cosetRing A := by
  refine cosetRing_induction (A := B) (P := fun t ↦ φ ⁻¹' t ∈ cosetRing A)
    (fun b H ↦ ?_) empty_mem_cosetRing (fun _ ih ↦ compl_mem_cosetRing ih)
    (fun _ _ ih1 ih2 ↦ inter_mem_cosetRing ih1 ih2) hs
  by_cases hne : (φ ⁻¹' (b • (H : Set B))).Nonempty
  · obtain ⟨a, ha⟩ := hne
    have heq : φ ⁻¹' (b • (H : Set B)) = a • ((H.comap φ : Subgroup A) : Set A) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem, SetLike.mem_coe,
        Subgroup.mem_comap, map_mul, map_inv, smul_eq_mul] at ha ⊢
      exact ⟨fun hx ↦ by simpa [mul_assoc] using H.mul_mem (H.inv_mem ha) hx,
        fun hx ↦ by simpa [mul_assoc] using H.mul_mem ha hx⟩
    rw [heq]; exact coset_mem_cosetRing a (H.comap φ)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact empty_mem_cosetRing

end CosetRingAPI

end Subgroup

/-! ### 4. Additive Compact Abelian Group Bridge -/

namespace MeasureTheory

section AdditiveBridge

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]

/-- Pull back a `StrongDual ℂ C(G, ℂ)` to `StrongDual ℂ C(Multiplicative G, ℂ)`. -/
@[expose] def strongDualToMultiplicative (μ : StrongDual ℂ C(G, ℂ)) :
    StrongDual ℂ C(Multiplicative G, ℂ) where
  toLinearMap :=
    { toFun f := μ ⟨fun x ↦ f (Multiplicative.ofAdd x), f.continuous⟩
      map_add' f g := by
        change μ (⟨fun x ↦ f (Multiplicative.ofAdd x), f.continuous⟩ +
          ⟨fun x ↦ g (Multiplicative.ofAdd x), g.continuous⟩) = _
        rw [map_add]
      map_smul' c f := by
        change μ (c • ⟨fun x ↦ f (Multiplicative.ofAdd x), f.continuous⟩) = _
        rw [map_smul]; rfl }
  cont := μ.continuous.comp (ContinuousMap.continuous_precomp ⟨Multiplicative.ofAdd, continuous_id⟩)

omit [AddCommGroup G] in
@[simp]
theorem strongDualToMultiplicative_apply (μ : StrongDual ℂ C(G, ℂ))
    (f : C(Multiplicative G, ℂ)) :
    strongDualToMultiplicative μ f = μ ⟨fun x ↦ f (Multiplicative.ofAdd x), f.continuous⟩ :=
  rfl

/-- Additive Fourier–Stieltjes transform for `μ : StrongDual ℂ C(G, ℂ)` at
`γ : Additive (PontryaginDual (Multiplicative G))`. -/
@[expose] def addFourierStieltjes (μ : StrongDual ℂ C(G, ℂ))
    (γ : Additive (PontryaginDual (Multiplicative G))) : ℂ :=
  fourierStieltjes (strongDualToMultiplicative μ) (Additive.toMul γ)

theorem addFourierStieltjes_def (μ : StrongDual ℂ C(G, ℂ))
    (γ : Additive (PontryaginDual (Multiplicative G))) :
    addFourierStieltjes μ γ = fourierStieltjes (strongDualToMultiplicative μ) (Additive.toMul γ) :=
  rfl

@[simp, grind =]
theorem addFourierStieltjes_apply (μ : StrongDual ℂ C(G, ℂ))
    (γ : Additive (PontryaginDual (Multiplicative G))) :
    addFourierStieltjes μ γ =
      μ ⟨fun x ↦ star ((Additive.toMul γ (Multiplicative.ofAdd x) : Circle) : ℂ),
        continuous_star.comp (continuous_subtypeVal.comp
          (ContinuousMapClass.map_continuous (Additive.toMul γ)))⟩ := by
  rw [addFourierStieltjes, fourierStieltjes_apply, strongDualToMultiplicative_apply]
  congr 1; ext x
  exact Circle.coe_inv_eq_conj (Additive.toMul γ (Multiplicative.ofAdd x))

end AdditiveBridge

end MeasureTheory
