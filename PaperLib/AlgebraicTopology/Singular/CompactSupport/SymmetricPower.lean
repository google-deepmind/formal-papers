/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicTopology.Singular.CompactSupport.Semialgebraic
public import PaperLib.RingTheory.PowerSeries.BinomialEuler
public import TauCeti.Topology.Sym.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.AlgebraicTopology.Singular.CompactSupport.SimplicialComplement
import PaperLib.Geometry.RealAlgebraic.CyclicOrbitQuotient
import TauCeti.Topology.Sym.Family

/-!
# Symmetric powers of locally closed semialgebraic spaces and scissor series

For every locally closed semialgebraic space `X` and `m : ℕ`, the `m`-th symmetric power
`Sym X m` is locally closed semialgebraic (`PaperLib.TopCat.IsLocallyClosedSemialgebraic.sym`),
hence cohomologically tame
(`PaperLib.TopCat.IsLocallyClosedSemialgebraic.isCohomologicallyTame_sym`).

Using closed–open scissor additivity on `Sym X m`, we establish the multiplicative scissor
decomposition `symEulerSeries X = symEulerSeries Z * symEulerSeries (Zᶜ : Set X)` for the formal
generating series `symEulerSeries X = ∑ m, χ_c(Sym X m) X^m` in `ℤ⟦X⟧`, and reduce Macdonald's
generating-series identity for arbitrary locally closed semialgebraic spaces to Euclidean spaces
`Fin d → ℝ` (`PaperLib.TopCat.powerSeries_sym_of_pi_real`) via compact semialgebraic triangulation.

## Main definitions

* `PaperLib.Homeomorph.symCongr`: functorial action of homeomorphisms on symmetric powers.
* `PaperLib.TopCat.symEulerSeries`: formal generating series `∑ m, χ_c(Sym X m) X^m` in `ℤ⟦X⟧`.

## Main results

* `PaperLib.Homeomorph.symCongr_apply`, `PaperLib.Homeomorph.symCongr_symm_apply`: evaluation
  identities for the functorial action of homeomorphisms on symmetric powers.
* `PaperLib.TopCat.symModel`: orbit-quotient semialgebraic model for `Sym ↥(S \ T) m`.
* `PaperLib.TopCat.IsLocallyClosedSemialgebraic.sym`: closure of locally closed semialgebraic
  spaces under symmetric powers `Sym X m`.
* `PaperLib.TopCat.IsLocallyClosedSemialgebraic.isCohomologicallyTame_sym`: cohomological tameness
  of `Sym X m`.
* `PaperLib.TopCat.coeff_symEulerSeries`, `PaperLib.TopCat.compactSupportEulerChar_sym_zero`,
  `PaperLib.TopCat.powerSeries_sym_of_isEmpty`: coefficients and base cases of
  `PaperLib.TopCat.symEulerSeries`.
* `PaperLib.TopCat.compactSupportEulerChar_sdiff_of_isClosed_semialgebraic`: scissor additivity
  for nested closed semialgebraic subsets.
* `PaperLib.TopCat.powerSeries_sym_eq_mul_of_isClosed_semialgebraic`,
  `PaperLib.TopCat.powerSeries_sym_of_isClosed_and_compl`,
  `PaperLib.TopCat.powerSeries_sym_compl_of_isClosed`,
  `PaperLib.TopCat.powerSeries_sym_isClosed_of_compl`: closed–open scissor convolution for
  symmetric powers.
* `PaperLib.TopCat.powerSeries_sym_of_pi_real`: triangulation reduction to Euclidean spaces
  `Fin d → ℝ`.

## References

* I. G. Macdonald, *The Poincaré polynomial of a symmetric product*, Math. Proc. Cambridge Philos.
  Soc. **58** (1962), 563–568, DOI `10.1017/s0305004100040573`.
* A. Dold and R. Thom, *Quasifaserungen und unendliche symmetrische Produkte*, Ann. of Math. (2)
  **67** (1958), 239–281, DOI `10.2307/1970005`.
* J. Bochnak, M. Coste, and M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998,
  DOI `10.1007/978-3-662-03718-8`.
* L. van den Dries, *Tame Topology and o-Minimal Structures*, Cambridge University Press, 1998,
  DOI `10.1017/cbo9780511525919`.
* Trevor Hyde, *Euler characteristic of the space of real multivariate irreducible polynomials*,
  arXiv:2011.05572 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib

open Set TopologicalSpace Topology TauCeti _root_.AbstractSimplicialComplex

namespace Homeomorph

/-- A homeomorphism `e : X ≃ₜ Y` induces a homeomorphism `Sym X m ≃ₜ Sym Y m`. -/
@[expose]
def symCongr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (m : ℕ) : Sym X m ≃ₜ Sym Y m where
  toFun := Sym.map e
  invFun := Sym.map e.symm
  left_inv s := by rw [Sym.map_map, Homeomorph.symm_comp_self, Sym.map_id]
  right_inv s := by rw [Sym.map_map, Homeomorph.self_comp_symm, Sym.map_id]
  continuous_toFun := Sym.continuous_map e.continuous
  continuous_invFun := Sym.continuous_map e.symm.continuous

@[simp]
theorem symCongr_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (m : ℕ) (s : Sym X m) :
    symCongr e m s = Sym.map e s := rfl

@[simp]
theorem symCongr_symm_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (m : ℕ) (s : Sym Y m) :
    (symCongr e m).symm s = Sym.map e.symm s := rfl

end Homeomorph

namespace TopCat

/-! ### 1. Semialgebraic orbit-quotient model of symmetric powers -/

private noncomputable def permMatrixRep (m n : ℕ) :
    Equiv.Perm (Fin m) →* ((Fin m × Fin n → ℝ) →ₗ[ℝ] (Fin m × Fin n → ℝ)) where
  toFun σ :=
    { toFun x p := x (σ⁻¹ p.1, p.2)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := by ext x ⟨i, j⟩; simp
  map_mul' σ τ := by ext x ⟨i, j⟩; simp [mul_inv_rev]

private def piProdHomeomorph (m n : ℕ) : (Fin m × Fin n → ℝ) ≃ₜ (Fin m → (Fin n → ℝ)) where
  toFun x i j := x (i, j)
  invFun f p := f p.1 p.2
  left_inv _ := by ext ⟨_, _⟩; rfl
  right_inv _ := by ext _ _; rfl
  continuous_toFun := continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (i, j)
  continuous_invFun := continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1)

private def symPowSubHomeomorph {n : ℕ} (S T : Set (Fin n → ℝ)) (m : ℕ) :
    (Fin m → ↥(S \ T)) ≃ₜ
      ↥({x : Fin m × Fin n → ℝ | ∀ i : Fin m, (fun j ↦ x (i, j)) ∈ S} \
        {x ∈ {x : Fin m × Fin n → ℝ | ∀ i : Fin m, (fun j ↦ x (i, j)) ∈ S} |
          ∃ i : Fin m, (fun j ↦ x (i, j)) ∈ T}) where
  toFun f := ⟨fun p ↦ (f p.1).val p.2,
    ⟨fun i ↦ (f i).property.1, fun ⟨_, i, hiT⟩ ↦ (f i).property.2 hiT⟩⟩
  invFun x := fun i ↦ ⟨fun j ↦ x.val
      (i, j), x.property.1 i, fun hiT ↦ x.property.2 ⟨x.property.1, i, hiT⟩⟩
  left_inv _ := funext fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)
  right_inv _ := Subtype.ext (funext fun ⟨_, _⟩ ↦ rfl)
  continuous_toFun := (continuous_pi fun p : Fin m × Fin n ↦
    (continuous_apply p.2).comp (continuous_subtypeVal.comp
      (continuous_apply (A := fun _ : Fin m ↦ ↥(S \ T)) p.1))).subtype_mk _
  continuous_invFun := continuous_pi fun i : Fin m ↦
    (continuous_pi fun j : Fin n ↦
      (continuous_apply (i, j)).comp
        (continuous_subtypeVal (p := (· ∈
          {x : Fin m × Fin n → ℝ | ∀ i : Fin m, (fun j ↦ x (i, j)) ∈ S} \
          {x ∈ {x : Fin m × Fin n → ℝ | ∀ i : Fin m, (fun j ↦ x (i, j)) ∈ S} |
            ∃ i : Fin m, (fun j ↦ x (i, j)) ∈ T})))).subtype_mk _

/-- Orbit-quotient semialgebraic model for `Sym ↥(S \ T) m` preserving
`Equiv.Perm (Fin m)`-invariant
semialgebraic subsets. -/
theorem symModel {n : ℕ} {S T : Set (Fin n → ℝ)}
    (hScomp : IsCompact S) (hSsa : IsSemialgebraic S)
    (_hTsub : T ⊆ S) (hTclosed : IsClosed T) (hTsa : IsSemialgebraic T) (m : ℕ) :
    ∃ (N : ℕ) (S' T' : Set (Fin N → ℝ)),
      IsCompact S' ∧ IsSemialgebraic S' ∧ T' ⊆ S' ∧ IsClosed T' ∧ IsSemialgebraic T' ∧
        ∃ (Ψ : Sym ↥(S \ T) m ≃ₜ ↥(S' \ T')),
          ∀ (R : Set (Fin m × Fin n → ℝ)), IsSemialgebraic R →
            (∀ (σ : Equiv.Perm (Fin m)) (x : Fin m × Fin n → ℝ),
              x ∈ R → (fun p ↦ x (σ⁻¹ p.1, p.2)) ∈ R) →
            IsSemialgebraic (Subtype.val '' (Ψ ''
              {w : Sym ↥(S \ T) m |
                ∃ f : Fin m → ↥(S \ T),
                  Sym.ofFn f = w ∧ (fun p : Fin m × Fin n ↦ (f p.1).val p.2) ∈ R})) := by
  let ι := Fin m × Fin n
  let G := Equiv.Perm (Fin m)
  let ρ := permMatrixRep m n
  let π := TauCeti.polyOrbitMap ρ
  let S_pow : Set (ι → ℝ) := {x | ∀ i : Fin m, (fun j ↦ x (i, j)) ∈ S}
  let T_pow : Set (ι → ℝ) := {x ∈ S_pow | ∃ i : Fin m, (fun j ↦ x (i, j)) ∈ T}
  have hS_pow_comp : IsCompact S_pow := by
    have hpre : S_pow = piProdHomeomorph m n ⁻¹' Set.univ.pi (fun _ ↦ S) := by
      ext x; simp [S_pow, piProdHomeomorph]
    rw [hpre]
    exact (piProdHomeomorph m n).isCompact_preimage.mpr (isCompact_univ_pi fun _ ↦ hScomp)
  have hS_pow_sa : IsSemialgebraic S_pow := by
    have heq : S_pow = ⋂ i : Fin m, (fun x : ι → ℝ ↦ fun j ↦ x (i, j)) ⁻¹' S := by
      ext x; simp [S_pow]
    rw [heq]
    exact IsSemialgebraic.iInter fun i ↦ hSsa.preimage_comp (fun j ↦ (i, j))
  have hT_pow_sub : T_pow ⊆ S_pow := fun _ hx ↦ hx.1
  have hT_pow_closed : IsClosed T_pow := by
    have heq : T_pow = S_pow ∩ ⋃ i : Fin m, (fun x : ι → ℝ ↦ fun j ↦ x (i, j)) ⁻¹' T := by
      ext x; simp [T_pow]
    rw [heq]
    exact hS_pow_comp.isClosed.inter (isClosed_iUnion_of_finite fun i ↦
      hTclosed.preimage (continuous_pi fun j ↦ continuous_apply (i, j)))
  have hT_pow_sa : IsSemialgebraic T_pow := by
    have heq : T_pow = S_pow ∩ ⋃ i : Fin m, (fun x : ι → ℝ ↦ fun j ↦ x (i, j)) ⁻¹' T := by
      ext x; simp [T_pow]
    rw [heq]
    exact hS_pow_sa.inter (IsSemialgebraic.iUnion fun i ↦ hTsa.preimage_comp (fun j ↦ (i, j)))
  let B := BoundedMonomial (Option ι) (Fintype.card G)
  let S' : Set (B → ℝ) := π '' S_pow
  let T' : Set (B → ℝ) := π '' T_pow
  have hS'comp : IsCompact S' := hS_pow_comp.image (TauCeti.continuous_orbitMap ρ)
  have hS'sa : IsSemialgebraic S' :=
    (TauCeti.isSemialgebraicMap_orbitMap ρ).isSemialgebraic_image hS_pow_sa
  have hT'sub : T' ⊆ S' := image_mono hT_pow_sub
  have hT'closed : IsClosed T' :=
    ((hS_pow_comp.of_isClosed_subset hT_pow_closed hT_pow_sub).image
      (TauCeti.continuous_orbitMap ρ)).isClosed
  have hT'sa : IsSemialgebraic T' :=
    (TauCeti.isSemialgebraicMap_orbitMap ρ).isSemialgebraic_image hT_pow_sa
  let v := symPowSubHomeomorph S T m
  let u : (Fin m → ↥(S \ T)) → (ι → ℝ) := fun f ↦ (v f).val
  have hu_cont : Continuous u := continuous_subtypeVal.comp v.continuous
  have hπu_mem : ∀ f : Fin m → ↥(S \ T), π (u f) ∈ S' \ T' := fun f ↦
    ⟨⟨u f, (v f).property.1, rfl⟩, by
      rintro ⟨y, hyT, hEq⟩
      obtain ⟨σ, hσ⟩ := (TauCeti.orbitMap_eq_iff ρ y (u f)).mp hEq
      obtain ⟨_, i, hiT⟩ := hyT
      have hrow : (f (σ i)).val = (fun j ↦ y (i, j)) := by
        ext j
        have := congrFun hσ (σ i, j)
        simpa [ρ, permMatrixRep, u, v, symPowSubHomeomorph] using this.symm
      exact (f (σ i)).property.2 (hrow ▸ hiT)⟩
  have hπu_eq_iff : ∀ f g : Fin m → ↥(S \ T), π (u f) = π (u g) ↔ Sym.ofFn f = Sym.ofFn g := by
    intro f g
    rw [TauCeti.orbitMap_eq_iff, Sym.ofFn_eq_ofFn_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨σ, hσ⟩
      refine ⟨σ⁻¹, funext fun i ↦ Subtype.ext (funext fun j ↦ ?_)⟩
      have := congrFun hσ (i, j)
      simpa [ρ, permMatrixRep, u, v, symPowSubHomeomorph] using this
    · rintro ⟨σ, rfl⟩
      refine ⟨σ⁻¹, funext fun ⟨i, j⟩ ↦ ?_⟩
      dsimp only [ρ, permMatrixRep, u, v, symPowSubHomeomorph, MonoidHom.coe_mk, OneHom.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply]
      rw [inv_inv]
      rfl
  have hdesc : ∀ s : Sym ↥(S \ T) m, ∃ z : ↥(S' \ T'), ∀ f : Fin m → ↥(S \ T),
      Sym.ofFn f = s → z = ⟨π (u f), hπu_mem f⟩ := by
    intro s
    obtain ⟨f₀, rfl⟩ := Sym.ofFn_surjective s
    refine ⟨⟨π (u f₀), hπu_mem f₀⟩, fun f hf ↦ Subtype.ext ((hπu_eq_iff f₀ f).mpr hf.symm)⟩
  choose toFun htoFun using hdesc
  have htoFun_ofFn : ∀ f : Fin m → ↥(S \ T), toFun (Sym.ofFn f) = ⟨π (u f), hπu_mem f⟩ :=
    fun f ↦ htoFun (Sym.ofFn f) f rfl
  have htoFun_cont : Continuous toFun := by
    rw [Sym.continuous_iff_comp_ofFn]
    have hcomp : toFun ∘ Sym.ofFn = fun f : Fin m → ↥(S \ T) ↦ ⟨π (u f), hπu_mem f⟩ :=
      funext htoFun_ofFn
    rw [hcomp]
    exact ((TauCeti.continuous_orbitMap ρ).comp hu_cont).subtype_mk _
  have htoFun_inj : Function.Injective toFun := by
    intro s₁ s₂ hEq
    obtain ⟨f₁, rfl⟩ := Sym.ofFn_surjective s₁
    obtain ⟨f₂, rfl⟩ := Sym.ofFn_surjective s₂
    rw [htoFun_ofFn, htoFun_ofFn] at hEq
    exact (hπu_eq_iff f₁ f₂).mp (congrArg Subtype.val hEq)
  have htoFun_surj : Function.Surjective toFun := by
    rintro ⟨y, ⟨x, hxS, rfl⟩, hyT⟩
    have hxT : x ∉ T_pow := fun hxT ↦ hyT ⟨x, hxT, rfl⟩
    refine ⟨Sym.ofFn (v.symm ⟨x, hxS, hxT⟩), ?_⟩
    rw [htoFun_ofFn]
    exact Subtype.ext (congrArg π (congrArg Subtype.val (v.apply_symm_apply ⟨x, hxS, hxT⟩)))
  have htoFun_closed : IsClosedMap toFun := by
    intro C hC
    let C₀ : Set (Fin m → ↥(S \ T)) := Sym.ofFn ⁻¹' C
    have hC₀ : IsClosed C₀ := hC.preimage Sym.continuous_ofFn
    obtain ⟨F, hFclosed, hFeq⟩ := isClosed_induced_iff.mp (v.isClosedMap _ hC₀)
    have hFS_comp : IsCompact (F ∩ S_pow) :=
      hS_pow_comp.of_isClosed_subset (hFclosed.inter hS_pow_comp.isClosed) inter_subset_right
    have hπFS_closed : IsClosed (π '' (F ∩ S_pow)) :=
      (hFS_comp.image (TauCeti.continuous_orbitMap ρ)).isClosed
    have himg : toFun '' C = Subtype.val ⁻¹' (π '' (F ∩ S_pow)) := by
      ext z
      simp only [mem_image, mem_preimage, mem_inter_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨s, hsC, rfl⟩
        obtain ⟨f, rfl⟩ := Sym.ofFn_surjective s
        have hvf : v f ∈ Subtype.val ⁻¹' F := hFeq ▸ Set.mem_image_of_mem v hsC
        rw [htoFun_ofFn]
        exact ⟨u f, ⟨hvf, (v f).property.1⟩, rfl⟩
      · rintro ⟨x, ⟨hxF, hxS⟩, hxz⟩
        have hxT : x ∉ T_pow := fun hxT ↦ z.property.2 ⟨x, hxT, hxz⟩
        have hvf : v (v.symm ⟨x, hxS, hxT⟩) ∈ v '' C₀ := by
          rw [← hFeq, Set.mem_preimage, v.apply_symm_apply]
          exact hxF
        obtain ⟨g, hgC, hgf⟩ := hvf
        have hgeq : g = v.symm ⟨x, hxS, hxT⟩ := v.injective hgf
        refine ⟨Sym.ofFn g, hgC, ?_⟩
        rw [htoFun_ofFn, hgeq]
        exact Subtype.ext ((congrArg π (congrArg Subtype.val (v.apply_symm_apply _))).trans hxz)
    rw [himg]
    exact hπFS_closed.preimage continuous_subtypeVal
  let eQuot : Sym ↥(S \ T) m ≃ₜ ↥(S' \ T') :=
    (IsClosedEmbedding.of_continuous_injective_isClosedMap htoFun_cont htoFun_inj
      htoFun_closed).toHomeomorph.trans
        ((Homeomorph.setCongr (Set.range_eq_univ.mpr htoFun_surj)).trans
          (Homeomorph.Set.univ ↥(S' \ T')))
  let eB : (B → ℝ) ≃ₜ (Fin (Fintype.card B) → ℝ) :=
    Homeomorph.piCongrLeft (Y := fun _ ↦ ℝ) (Fintype.equivFin B)
  let Ψ : Sym ↥(S \ T) m ≃ₜ ↥((eB '' S') \ (eB '' T')) :=
    eQuot.trans ((eB.image _).trans (Homeomorph.setCongr (Set.image_sdiff eB.injective _ _)))
  have heB_sa : ∀ {Q : Set (B → ℝ)}, IsSemialgebraic Q → IsSemialgebraic (eB '' Q) := by
    intro Q hQ
    have hpre : eB '' Q = (fun y : Fin (Fintype.card B) → ℝ ↦ y ∘ Fintype.equivFin B) ⁻¹' Q := by
      ext y; simp only [eB, mem_image, mem_preimage]; constructor
      · rintro ⟨x, hx, rfl⟩; convert hx using 1; ext b; simp [Homeomorph.piCongrLeft_apply]
      · intro hy; refine ⟨y ∘ Fintype.equivFin B, hy, ?_⟩
        ext k; simp [Homeomorph.piCongrLeft_apply]
    rw [hpre]; exact hQ.preimage_comp (Fintype.equivFin B)
  refine ⟨Fintype.card B, eB '' S', eB '' T',
    hS'comp.image eB.continuous, heB_sa hS'sa, image_mono hT'sub,
    eB.isClosedMap _ hT'closed, heB_sa hT'sa, Ψ, ?_⟩
  intro R hR hR_inv
  have hR_img : IsSemialgebraic (eB '' (π '' (R ∩ S_pow))) :=
    heB_sa ((TauCeti.isSemialgebraicMap_orbitMap ρ).isSemialgebraic_image (hR.inter hS_pow_sa))
  have heq : Subtype.val '' (Ψ ''
      {w : Sym ↥(S \ T) m |
        ∃ f : Fin m → ↥(S \ T), Sym.ofFn f = w ∧ (fun p : Fin m × Fin n ↦ (f p.1).val p.2) ∈ R}) =
      (eB '' (π '' (R ∩ S_pow))) ∩ ((eB '' S') \ (eB '' T')) := by
    ext y
    simp only [mem_image, mem_inter_iff, mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨w0, ⟨f0, ⟨f, hf_eq, hfR⟩, rfl⟩, rfl⟩
      rw [← hf_eq]
      have hval : (Ψ (Sym.ofFn f) : Fin (Fintype.card B) → ℝ) = eB (π (u f)) := by
        simp [Ψ, eQuot, htoFun_ofFn]
      rw [hval]
      refine ⟨⟨π (u f), ⟨u f, ⟨hfR, (v f).property.1⟩, rfl⟩, rfl⟩, hval ▸ (Ψ (Sym.ofFn f)).property⟩
    · rintro ⟨⟨z, ⟨x, ⟨hxR, _hxS⟩, rfl⟩, rfl⟩, hyST⟩
      let w : Sym ↥(S \ T) m := Ψ.symm ⟨eB (π x), hyST⟩
      obtain ⟨f, hf⟩ := Sym.ofFn_surjective w
      have hval : (Ψ (Sym.ofFn f) : Fin (Fintype.card B) → ℝ) = eB (π (u f)) := by
        simp [Ψ, eQuot, htoFun_ofFn]
      have hΨw : (Ψ w : Fin (Fintype.card B) → ℝ) = eB (π x) :=
        congrArg Subtype.val (Ψ.apply_symm_apply ⟨eB (π x), hyST⟩)
      rw [← hf] at hΨw
      have hπeq : π (u f) = π x := eB.injective (hval.symm.trans hΨw)
      obtain ⟨σ, hσ⟩ := (TauCeti.orbitMap_eq_iff ρ x (u f)).mp hπeq.symm
      have hufR : u f ∈ R := by
        have hperm := hR_inv σ x hxR
        convert hperm using 1
        ext ⟨i, j⟩
        have := congrFun hσ (i, j)
        simpa [ρ, permMatrixRep, u, v, symPowSubHomeomorph] using this.symm
      exact ⟨⟨eB (π x), hyST⟩, ⟨w, ⟨f, hf, hufR⟩, Ψ.apply_symm_apply _⟩, rfl⟩
  rw [heq]
  exact hR_img.inter ((heB_sa hS'sa).sdiff (heB_sa hT'sa))

/-- Every symmetric power `Sym X m` of a locally closed semialgebraic space `X` is locally closed
semialgebraic. -/
theorem IsLocallyClosedSemialgebraic.sym {X : Type} [TopologicalSpace X]
    (hX : IsLocallyClosedSemialgebraic X) (m : ℕ) :
    IsLocallyClosedSemialgebraic (Sym X m) := by
  obtain ⟨n, S, T, hScomp, hSsa, hTsub, hTclosed, hTsa, ⟨Φ⟩⟩ := hX
  obtain ⟨N, S', T', hS'c, hS'sa, hT'sub, hT'cl, hT'sa, Ψ, _⟩ :=
    symModel hScomp hSsa hTsub hTclosed hTsa m
  exact ⟨N, S', T', hS'c, hS'sa, hT'sub, hT'cl, hT'sa, ⟨(Homeomorph.symCongr Φ m).trans Ψ⟩⟩

/-- Every symmetric power `Sym X m` of a locally closed semialgebraic space `X` is cohomologically
tame. -/
theorem IsLocallyClosedSemialgebraic.isCohomologicallyTame_sym {X : Type} [TopologicalSpace X]
    (hX : IsLocallyClosedSemialgebraic X) (m : ℕ) :
    IsCohomologicallyTame (Sym X m) :=
  (hX.sym m).isCohomologicallyTame

/-! ### 2. Closed–open scissor convolution on symmetric powers -/

/-- The formal generating series `∑ m, χ_c(Sym X m) X^m` in `ℤ⟦X⟧` of compactly supported Euler
characteristics of the symmetric powers of `X`. -/
@[expose]
def symEulerSeries (X : Type) [TopologicalSpace X] : PowerSeries ℤ :=
  PowerSeries.mk fun m ↦ compactSupportEulerChar (Sym X m)

@[simp]
theorem coeff_symEulerSeries (X : Type) [TopologicalSpace X] (m : ℕ) :
    PowerSeries.coeff m (symEulerSeries X) = compactSupportEulerChar (Sym X m) :=
  PowerSeries.coeff_mk m _

@[instance_reducible]
private def symUnique (X : Type*) [Unique X] (m : ℕ) : Unique (Sym X m) where
  default := Sym.ofFn fun _ ↦ default
  uniq s := by
    obtain ⟨f, rfl⟩ := Sym.ofFn_surjective s
    exact congrArg Sym.ofFn (Subsingleton.elim _ _)

private theorem compactSupportEulerChar_sym_of_unique (X : Type) [TopologicalSpace X] [Unique X]
    (m : ℕ) : compactSupportEulerChar (Sym X m) = 1 := by
  let _ := symUnique X m
  exact compactSupportEulerChar_of_unique (Sym X m)

/-- The zeroth symmetric power `Sym X 0` is a singleton, so `χ_c(Sym X 0) = 1`. -/
theorem compactSupportEulerChar_sym_zero (X : Type) [TopologicalSpace X] :
    compactSupportEulerChar (Sym X 0) = 1 := by
  let _ : Unique (Sym X 0) :=
    { default := ∅
      uniq := fun s ↦ Sym.eq_nil_of_card_zero s }
  exact compactSupportEulerChar_of_unique (Sym X 0)

/-- Macdonald's generating-series identity holds for any empty topological space. -/
theorem powerSeries_sym_of_isEmpty (X : Type) [TopologicalSpace X] [IsEmpty X] :
    symEulerSeries X = PowerSeries.invOneSubPowBinomial (compactSupportEulerChar X) := by
  ext m
  rw [symEulerSeries, PowerSeries.coeff_mk, PowerSeries.coeff_invOneSubPowBinomial,
    compactSupportEulerChar_of_isEmpty X]
  rcases m with _ | k
  · rw [compactSupportEulerChar_sym_zero, Ring.multichoose_zero_right]
  · have : IsEmpty (Sym X (k + 1)) :=
      ⟨fun s ↦ by obtain ⟨f, rfl⟩ := Sym.ofFn_surjective s; exact IsEmpty.false (f 0)⟩
    rw [compactSupportEulerChar_of_isEmpty (Sym X (k + 1)), Ring.multichoose_zero_succ]

private lemma countP_coe_ofFn {X : Type*} (p : X → Prop) [DecidablePred p]
    {m : ℕ} (f : Fin m → X) :
    Multiset.countP p (Sym.ofFn f : Multiset X) =
      (Finset.univ.filter fun i : Fin m ↦ p (f i)).card := by
  have hcoe : (Sym.ofFn f : Multiset X) = (Finset.univ : Finset (Fin m)).val.map f := by
    rw [Sym.coe_ofFn, Fin.univ_val_map]
  rw [hcoe, Multiset.countP_map, ← Finset.filter_val, Finset.card_def]

private def symClosedFilter {X : Type*} (Z : Set X) [DecidablePred (· ∈ Z)]
    (m r : ℕ) : Set (Sym X m) :=
  {w | r ≤ Multiset.countP (· ∈ Z) (w : Multiset X)}

private lemma mem_symClosedFilter_ofFn {X : Type*} (Z : Set X) [DecidablePred (· ∈ Z)]
    {m r : ℕ} (f : Fin m → X) :
    Sym.ofFn f ∈ symClosedFilter Z m r ↔
      ∃ I : Finset (Fin m), I.card = r ∧ ∀ i ∈ I, f i ∈ Z := by
  change r ≤ Multiset.countP (· ∈ Z) (Sym.ofFn f : Multiset X) ↔ _
  rw [countP_coe_ofFn]
  refine ⟨fun h ↦ ?_, fun ⟨I, hcard, hI⟩ ↦ ?_⟩
  · obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq h
    exact ⟨I, hIcard, fun i hi ↦ (Finset.mem_filter.mp (hIsub hi)).2⟩
  · rw [← hcard]
    exact Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hI i hi⟩

private lemma isClosed_symClosedFilter {X : Type*} [TopologicalSpace X]
    {Z : Set X} [DecidablePred (· ∈ Z)] (hZclosed : IsClosed Z) (m r : ℕ) :
    IsClosed (symClosedFilter Z m r) := by
  rw [← Sym.isQuotientMap_ofFn.isClosed_preimage]
  have hpre : Sym.ofFn ⁻¹' symClosedFilter Z m r =
      ⋃ I ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun I ↦ I.card = r),
        ⋂ i ∈ I, (fun f : Fin m → X ↦ f i) ⁻¹' Z := by
    ext f
    simp only [mem_preimage, mem_symClosedFilter_ofFn, mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, mem_iInter, exists_prop]
  rw [hpre]
  exact isClosed_biUnion_finset fun I _ ↦
    isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ hZclosed.preimage (continuous_apply i)

private lemma symClosedFilter_zero {X : Type*} (Z : Set X) [DecidablePred (· ∈ Z)] (m : ℕ) :
    symClosedFilter Z m 0 = Set.univ := by
  ext w; simp [symClosedFilter]

private lemma symClosedFilter_succ_top {X : Type*} (Z : Set X) [DecidablePred (· ∈ Z)] (m : ℕ) :
    symClosedFilter Z m (m + 1) = ∅ := by
  ext w
  simp only [symClosedFilter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
  calc Multiset.countP (· ∈ Z) (w : Multiset X)
      ≤ Multiset.card (w : Multiset X) := Multiset.countP_le_card _ _
    _ = m := w.property
    _ < m + 1 := Nat.lt_succ_self m

private lemma symClosedFilter_anti {X : Type*} (Z : Set X) [DecidablePred (· ∈ Z)]
    (m : ℕ) {r s : ℕ} (hrs : r ≤ s) :
    symClosedFilter Z m s ⊆ symClosedFilter Z m r :=
  fun _ hw ↦ hrs.trans hw

private lemma isInducing_symMap_of_isClosedEmbedding {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : IsClosedEmbedding f) (m : ℕ) :
    Topology.IsInducing (Sym.map f : Sym X m → Sym Y m) := by
  refine (IsClosedEmbedding.of_continuous_injective_isClosedMap
    (Sym.continuous_map hf.continuous) (Sym.map_injective hf.injective m) ?_).isInducing
  intro C hC
  have hpre : IsClosed (Sym.ofFn ⁻¹' C) := hC.preimage Sym.continuous_ofFn
  have hpi : IsClosedEmbedding (Pi.map fun _ : Fin m ↦ f) :=
    IsClosedEmbedding.piMap fun _ ↦ hf
  have himg : (Sym.map f : Sym X m → Sym Y m) '' C =
      Sym.ofFn '' ((Pi.map fun _ : Fin m ↦ f) '' (Sym.ofFn ⁻¹' C)) := by
    rw [← Set.image_comp, ← Sym.map_comp_ofFn, Set.image_comp,
      Set.image_preimage_eq _ Sym.ofFn_surjective]
  rw [himg]
  exact Sym.isClosedMap_ofFn _ (hpi.isClosedMap _ hpre)

private def symAppendSubtype {X : Type*} (Z : Set X) (r k : ℕ) :
    Sym ↥Z r × Sym ↥(Zᶜ : Set X) k → Sym X (r + k) :=
  fun p ↦ (Sym.map Subtype.val p.1).append (Sym.map Subtype.val p.2)

private lemma symAppendSubtype_injective {X : Type*} (Z : Set X) (r k : ℕ) :
    Function.Injective (symAppendSubtype Z r k) := by
  classical
  intro p₁ p₂ hEq
  have hZ : Multiset.filter (· ∈ Z) ((symAppendSubtype Z r k p₁ : Sym X (r + k)) : Multiset X) =
      Multiset.filter (· ∈ Z) ((symAppendSubtype Z r k p₂ : Sym X (r + k)) : Multiset X) :=
    congrArg (fun w : Sym X (r + k) ↦ Multiset.filter (· ∈ Z) (w : Multiset X)) hEq
  have hU : Multiset.filter (· ∉ Z) ((symAppendSubtype Z r k p₁ : Sym X (r + k)) : Multiset X) =
      Multiset.filter (· ∉ Z) ((symAppendSubtype Z r k p₂ : Sym X (r + k)) : Multiset X) :=
    congrArg (fun w : Sym X (r + k) ↦ Multiset.filter (· ∉ Z) (w : Multiset X)) hEq
  have hfZ : ∀ q : Sym ↥Z r × Sym ↥(Zᶜ : Set X) k,
      Multiset.filter (· ∈ Z) ((symAppendSubtype Z r k q : Sym X (r + k)) : Multiset X) =
        (q.1 : Multiset ↥Z).map Subtype.val := fun q ↦ by
    simp only [symAppendSubtype, Sym.coe_append, Sym.coe_map, Multiset.filter_add]
    have h1 : Multiset.filter (· ∈ Z) ((q.1 : Multiset ↥Z).map Subtype.val) =
        (q.1 : Multiset ↥Z).map Subtype.val :=
      Multiset.filter_eq_self.mpr fun x hx ↦ by
        obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hx; exact z.property
    have h2 : Multiset.filter (· ∈ Z) ((q.2 : Multiset ↥(Zᶜ : Set X)).map Subtype.val) = 0 :=
      Multiset.filter_eq_nil.mpr fun x hx ↦ by
        obtain ⟨u, _, rfl⟩ := Multiset.mem_map.mp hx; exact u.property
    rw [h1, h2, add_zero]
  have hfU : ∀ q : Sym ↥Z r × Sym ↥(Zᶜ : Set X) k,
      Multiset.filter (· ∉ Z) ((symAppendSubtype Z r k q : Sym X (r + k)) : Multiset X) =
        (q.2 : Multiset ↥(Zᶜ : Set X)).map Subtype.val := fun q ↦ by
    simp only [symAppendSubtype, Sym.coe_append, Sym.coe_map, Multiset.filter_add]
    have h1 : Multiset.filter (· ∉ Z) ((q.1 : Multiset ↥Z).map Subtype.val) = 0 :=
      Multiset.filter_eq_nil.mpr fun x hx ↦ by
        obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hx; exact not_not.mpr z.property
    have h2 : Multiset.filter (· ∉ Z) ((q.2 : Multiset ↥(Zᶜ : Set X)).map Subtype.val) =
        (q.2 : Multiset ↥(Zᶜ : Set X)).map Subtype.val :=
      Multiset.filter_eq_self.mpr fun x hx ↦ by
        obtain ⟨u, _, rfl⟩ := Multiset.mem_map.mp hx; exact u.property
    rw [h1, h2, zero_add]
  rw [hfZ, hfZ] at hZ
  rw [hfU, hfU] at hU
  exact Prod.ext
    (Sym.coe_injective (Multiset.map_injective Subtype.val_injective hZ))
    (Sym.coe_injective (Multiset.map_injective Subtype.val_injective hU))

private lemma range_symAppendSubtype {X : Type*} (Z : Set X) [DecidablePred (· ∈ Z)] (r k : ℕ) :
    Set.range (symAppendSubtype Z r k) =
      symClosedFilter Z (r + k) r \ symClosedFilter Z (r + k) (r + 1) := by
  ext w
  simp only [mem_range, symClosedFilter, Set.mem_sdiff, mem_ofPred_eq, not_le]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    have hcnt : Multiset.countP (· ∈ Z)
        ((symAppendSubtype Z r k (a, b) : Sym X (r + k)) : Multiset X) = r := by
      simp only [symAppendSubtype, Sym.coe_append, Sym.coe_map, Multiset.countP_add,
        Multiset.countP_map]
      have ha : (Multiset.filter (fun z : ↥Z ↦ (z : X) ∈ Z) (a : Multiset ↥Z)).card = r := by
        rw [Multiset.filter_eq_self.mpr fun z _ ↦ z.property]; exact a.property
      have hb : (Multiset.filter (fun u : ↥(Zᶜ : Set X) ↦ (u : X) ∈ Z)
          (b : Multiset ↥(Zᶜ : Set X))).card = 0 := by
        rw [Multiset.filter_eq_nil.mpr fun u _ ↦ u.property, Multiset.card_zero]
      rw [ha, hb, add_zero]
    rw [hcnt]
    exact ⟨le_rfl, Nat.lt_succ_self r⟩
  · rintro ⟨hge, hlt⟩
    have hcnt : Multiset.countP (· ∈ Z) (w : Multiset X) = r := by omega
    let mZ : Multiset X := Multiset.filter (· ∈ Z) (w : Multiset X)
    let mU : Multiset X := Multiset.filter (· ∉ Z) (w : Multiset X)
    have hmZ_card : mZ.card = r := by
      rw [← Multiset.countP_eq_card_filter, hcnt]
    have hsum : mZ + mU = (w : Multiset X) := Multiset.filter_add_not (· ∈ Z) (w : Multiset X)
    have hmU_card : mU.card = k := by
      have hc := congrArg Multiset.card hsum
      have hw2 : (w : Multiset X).card = r + k := w.property
      rw [Multiset.card_add, hmZ_card, hw2] at hc
      omega
    obtain ⟨a, ha⟩ := (Sym.mem_range_map (Subtype.val : ↥Z → X) (w := ⟨mZ, hmZ_card⟩)).mpr
      fun x hx ↦ ⟨⟨x, (Multiset.mem_filter.mp (Sym.mem_coe.mp hx)).2⟩, rfl⟩
    obtain ⟨b, hb⟩ :=
      (Sym.mem_range_map (Subtype.val : ↥(Zᶜ : Set X) → X) (w := ⟨mU, hmU_card⟩)).mpr
      fun x hx ↦ ⟨⟨x, (Multiset.mem_filter.mp (Sym.mem_coe.mp hx)).2⟩, rfl⟩
    refine ⟨(a, b), Sym.coe_injective ?_⟩
    have ha' : (a : Multiset ↥Z).map Subtype.val = mZ :=
      congrArg (fun z : Sym X r ↦ (z : Multiset X)) ha
    have hb' : (b : Multiset ↥(Zᶜ : Set X)).map Subtype.val = mU :=
      congrArg (fun z : Sym X k ↦ (z : Multiset X)) hb
    simp only [symAppendSubtype, Sym.coe_append, Sym.coe_map, ha', hb', hsum]

private def symClosedOpenSliceHomeomorph {X : Type*} [TopologicalSpace X]
    {Z : Set X} [DecidablePred (· ∈ Z)] (hZclosed : IsClosed Z) (r k : ℕ) :
    Sym ↥Z r × Sym ↥(Zᶜ : Set X) k ≃ₜ
      ↥(symClosedFilter Z (r + k) r \ symClosedFilter Z (r + k) (r + 1)) := by
  have hcont : Continuous (symAppendSubtype Z r k) :=
    Sym.continuous_append.comp
      ((Sym.continuous_map continuous_subtypeVal).prodMap
        (Sym.continuous_map continuous_subtypeVal))
  have hind : Topology.IsInducing (symAppendSubtype Z r k) := by
    refine ⟨TopologicalSpace.ext_iff.mpr fun W ↦ ?_⟩
    rw [isOpen_induced_iff]
    refine ⟨fun hW ↦ ?_, ?_⟩
    · have hrect : ∀ p ∈ W, ∃ (W₁ : Set (Sym ↥Z r)) (W₂ : Set (Sym ↥(Zᶜ : Set X) k)),
          IsOpen W₁ ∧ IsOpen W₂ ∧ p ∈ W₁ ×ˢ W₂ ∧ W₁ ×ˢ W₂ ⊆ W := by
        intro p hp
        obtain ⟨U, V, hUo, hVo, hpU, hpV, hsub⟩ := isOpen_prod_iff.mp hW p.1 p.2 hp
        exact ⟨U, V, hUo, hVo, ⟨hpU, hpV⟩, hsub⟩
      choose W₁ W₂ hW₁o hW₂o hpW hsubW using hrect
      have hV₁ : ∀ p : W, ∃ V₁ : Set (Sym X r), IsOpen V₁ ∧
          (Sym.map (Subtype.val : ↥Z → X)) ⁻¹' V₁ = W₁ p.val p.property := fun p ↦ by
        have hind₁ := (isInducing_symMap_of_isClosedEmbedding
          hZclosed.isClosedEmbedding_subtypeVal r).eq_induced
        have hopen₁ : ((TopologicalSpace.induced (Sym.map (Subtype.val : ↥Z → X))
            inferInstance)).IsOpen (W₁ p.val p.property) := hind₁ ▸ hW₁o p.val p.property
        exact isOpen_induced_iff.mp hopen₁
      choose V₁ hV₁o hV₁eq using hV₁
      let V₂ : W → Set (Sym X k) := fun p ↦
        (Sym.map (Subtype.val : ↥(Zᶜ : Set X) → X)) '' W₂ p.val p.property
      have hV₂o : ∀ p : W, IsOpen (V₂ p) := fun p ↦
        (Sym.isOpenEmbedding_map hZclosed.isOpen_compl.isOpenEmbedding_subtypeVal).isOpenMap
          _ (hW₂o p.val p.property)
      let V : W → Set (Sym X (r + k)) := fun p ↦
        (fun q : Sym X r × Sym X k ↦ q.1.append q.2) '' (V₁ p ×ˢ V₂ p)
      have hVo : ∀ p : W, IsOpen (V p) := fun p ↦
        Sym.isOpenMap_append _ ((hV₁o p).prod (hV₂o p))
      refine ⟨⋃ p : W, V p, isOpen_iUnion hVo, ?_⟩
      ext ⟨a, b⟩
      simp only [mem_preimage, mem_iUnion]
      refine ⟨?_, fun hab ↦ ?_⟩
      · rintro ⟨p, ⟨s₁, s₂⟩, ⟨hs₁, hs₂⟩, hEq⟩
        obtain ⟨b', hb'W₂, rfl⟩ := hs₂
        have hb'_mem :
            ∀ x ∈ (Sym.map (Subtype.val : ↥(Zᶜ : Set X) → X) b' : Multiset X), x ∉ Z := by
          intro x hx
          obtain ⟨u, _, rfl⟩ := Multiset.mem_map.mp (Sym.mem_coe.mp hx)
          exact u.property
        have hcnt_tot : Multiset.countP (· ∈ Z)
            ((symAppendSubtype Z r k (a, b) : Sym X (r + k)) : Multiset X) = r := by
          simp only [symAppendSubtype, Sym.coe_append, Sym.coe_map, Multiset.countP_add,
            Multiset.countP_map]
          have ha : (Multiset.filter (fun z : ↥Z ↦ (z : X) ∈ Z) (a : Multiset ↥Z)).card = r := by
            rw [Multiset.filter_eq_self.mpr fun z _ ↦ z.property]; exact a.property
          have hb : (Multiset.filter (fun u : ↥(Zᶜ : Set X) ↦ (u : X) ∈ Z)
              (b : Multiset ↥(Zᶜ : Set X))).card = 0 := by
            rw [Multiset.filter_eq_nil.mpr fun u _ ↦ u.property, Multiset.card_zero]
          rw [ha, hb, add_zero]
        have hcnt_s : Multiset.countP (· ∈ Z)
            ((s₁.append (Sym.map (Subtype.val : ↥(Zᶜ : Set X) → X) b') : Sym X (r + k)) :
              Multiset X) = r := by
          dsimp only at hEq
          rw [hEq]; exact hcnt_tot
        simp only [Sym.coe_append, Multiset.countP_add] at hcnt_s
        have hcnt_b' : Multiset.countP (· ∈ Z)
            ((Sym.map (Subtype.val : ↥(Zᶜ : Set X) → X) b' : Sym X k) : Multiset X) = 0 :=
          Multiset.countP_eq_zero.mpr hb'_mem
        rw [hcnt_b', add_zero] at hcnt_s
        have hs₁_all : ∀ x ∈ (s₁ : Multiset X), x ∈ Z := by
          have hcard_eq :
              (Multiset.filter (· ∈ Z) (s₁ : Multiset X)).card = (s₁ : Multiset X).card :=
            (Multiset.countP_eq_card_filter _ _).symm.trans (hcnt_s.trans s₁.property.symm)
          exact fun x hx ↦ (Multiset.mem_filter.mp
            ((Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _) hcard_eq.ge).symm ▸ hx)).2
        obtain ⟨a', ha'⟩ := (Sym.mem_range_map (Subtype.val : ↥Z → X) (w := s₁)).mpr
          fun x hx ↦ ⟨⟨x, hs₁_all x (Sym.mem_coe.mp hx)⟩, rfl⟩
        subst ha'
        have ha'W₁ : a' ∈ W₁ p.val p.property := by
          rw [← hV₁eq p]
          exact hs₁
        have hp_eq : (a', b') = (a, b) :=
          symAppendSubtype_injective Z r k hEq
        rw [← hp_eq]
        exact hsubW p.val p.property ⟨ha'W₁, hb'W₂⟩
      · refine ⟨⟨(a, b), hab⟩, ⟨Sym.map Subtype.val a, Sym.map Subtype.val b⟩, ⟨?_, ?_⟩, rfl⟩
        · have hmem : a ∈ (Sym.map (Subtype.val : ↥Z → X)) ⁻¹' V₁ ⟨(a, b), hab⟩ := by
            rw [hV₁eq]
            exact (hpW (a, b) hab).1
          exact hmem
        · exact ⟨b, (hpW (a, b) hab).2, rfl⟩
    · rintro ⟨V, hVo, rfl⟩
      exact hVo.preimage hcont
  let emb : Topology.IsEmbedding (symAppendSubtype Z r k) :=
    ⟨hind, symAppendSubtype_injective Z r k⟩
  exact emb.toHomeomorph.trans (Homeomorph.setCongr (range_symAppendSubtype Z r k))

/-- Scissor additivity `χ_c(Z₀) = χ_c(Z₁) + χ_c(Z₀ \ Z₁)` for nested closed subsets `Z₁ ⊆ Z₀` with
semialgebraic images in a locally closed semialgebraic model `Φ : X ≃ₜ ↥(S \ T)`. -/
theorem compactSupportEulerChar_sdiff_of_isClosed_semialgebraic
    {X : Type} [TopologicalSpace X] {n : ℕ} {S T : Set (Fin n → ℝ)}
    (hScomp : IsCompact S) (_hSsa : IsSemialgebraic S)
    (hTsub : T ⊆ S) (hTclosed : IsClosed T) (hTsa : IsSemialgebraic T)
    (Φ : X ≃ₜ ↥(S \ T)) {Z₀ Z₁ : Set X} (hZ₁Z₀ : Z₁ ⊆ Z₀)
    (hZ₀closed : IsClosed Z₀) (hZ₁closed : IsClosed Z₁)
    (hZ₀sa : IsSemialgebraic (Subtype.val '' (Φ '' Z₀)))
    (hZ₁sa : IsSemialgebraic (Subtype.val '' (Φ '' Z₁))) :
    compactSupportEulerChar ↥Z₀ =
      compactSupportEulerChar ↥Z₁ + compactSupportEulerChar ↥(Z₀ \ Z₁) := by
  let A₀ : Set (Fin n → ℝ) := Subtype.val '' (Φ '' Z₀)
  let A₁ : Set (Fin n → ℝ) := Subtype.val '' (Φ '' Z₁)
  let T₀ : Set (Fin n → ℝ) := closure A₀ ∪ T
  let T₁ : Set (Fin n → ℝ) := closure A₁ ∪ T
  have hA₀_sub : A₀ ⊆ S \ T := by rintro _ ⟨y, _, rfl⟩; exact y.property
  have hA₁_sub : A₁ ⊆ S \ T := by rintro _ ⟨y, _, rfl⟩; exact y.property
  have hA₁_A₀ : A₁ ⊆ A₀ := image_mono (image_mono hZ₁Z₀)
  have hT₀_sub : T₀ ⊆ S :=
    union_subset (hScomp.isClosed.closure_subset_iff.mpr (hA₀_sub.trans sdiff_subset)) hTsub
  have hT₁_T₀ : T₁ ⊆ T₀ := union_subset_union (closure_mono hA₁_A₀) Subset.rfl
  have hT₀_cl : IsClosed T₀ := isClosed_closure.union hTclosed
  have hT₁_cl : IsClosed T₁ := isClosed_closure.union hTclosed
  have hT₀_sa : IsSemialgebraic T₀ := (TauCeti.IsSemialgebraic.closure hZ₀sa).union hTsa
  have hT₁_sa : IsSemialgebraic T₁ := (TauCeti.IsSemialgebraic.closure hZ₁sa).union hTsa
  obtain ⟨C₀, hC₀cl, hC₀eq⟩ := isClosed_induced_iff.mp (Φ.isClosedMap _ hZ₀closed)
  obtain ⟨C₁, hC₁cl, hC₁eq⟩ := isClosed_induced_iff.mp (Φ.isClosedMap _ hZ₁closed)
  have hA₀_C₀ : A₀ = C₀ ∩ (S \ T) := by
    ext x; simp only [A₀, mem_image, mem_inter_iff]
    refine ⟨?_, fun ⟨hxC, hxST⟩ ↦
      ⟨⟨x, hxST⟩, (hC₀eq ▸ hxC : (⟨x, hxST⟩ : ↥(S \ T)) ∈ Φ '' Z₀), rfl⟩⟩
    rintro ⟨y, hyZ, rfl⟩; exact ⟨(hC₀eq.symm ▸ hyZ : y ∈ Subtype.val ⁻¹' C₀), y.property⟩
  have hA₁_C₁ : A₁ = C₁ ∩ (S \ T) := by
    ext x; simp only [A₁, mem_image, mem_inter_iff]
    refine ⟨?_, fun ⟨hxC, hxST⟩ ↦
      ⟨⟨x, hxST⟩, (hC₁eq ▸ hxC : (⟨x, hxST⟩ : ↥(S \ T)) ∈ Φ '' Z₁), rfl⟩⟩
    rintro ⟨y, hyZ, rfl⟩; exact ⟨(hC₁eq.symm ▸ hyZ : y ∈ Subtype.val ⁻¹' C₁), y.property⟩
  have hT₀_diff : T₀ \ T = A₀ := by
    ext x; simp only [T₀, union_sdiff_right, mem_sdiff]
    refine ⟨fun ⟨hcl, hxT⟩ ↦ ?_, fun hxA ↦ ⟨subset_closure hxA, (hA₀_sub hxA).2⟩⟩
    rw [hA₀_C₀]
    exact ⟨hC₀cl.closure_subset_iff.mpr (hA₀_C₀ ▸ inter_subset_left) hcl,
      hScomp.isClosed.closure_subset_iff.mpr (hA₀_sub.trans sdiff_subset) hcl, hxT⟩
  have hT₁_diff : T₁ \ T = A₁ := by
    ext x; simp only [T₁, union_sdiff_right, mem_sdiff]
    refine ⟨fun ⟨hcl, hxT⟩ ↦ ?_, fun hxA ↦ ⟨subset_closure hxA, (hA₁_sub hxA).2⟩⟩
    rw [hA₁_C₁]
    exact ⟨hC₁cl.closure_subset_iff.mpr (hA₁_C₁ ▸ inter_subset_left) hcl,
      hScomp.isClosed.closure_subset_iff.mpr (hA₁_sub.trans sdiff_subset) hcl, hxT⟩
  have hT₀_T₁_diff : T₀ \ T₁ = Subtype.val '' (Φ '' (Z₀ \ Z₁)) := by
    have hset : (T₀ \ T) \ (T₁ \ T) = T₀ \ T₁ := by
      ext x
      simp only [Set.mem_sdiff]
      exact ⟨fun ⟨⟨h0, hnT⟩, hn1⟩ ↦ ⟨h0, fun h1 ↦ hn1 ⟨h1, hnT⟩⟩,
        fun ⟨h0, hn1⟩ ↦ ⟨⟨h0, fun hT ↦ hn1 (Or.inr hT)⟩, fun ⟨h1, _⟩ ↦ hn1 h1⟩⟩
    rw [← hset, hT₀_diff, hT₁_diff]
    ext x; simp only [A₀, A₁, Set.mem_sdiff, mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨_, ⟨z, hz₀, rfl⟩, rfl⟩, hnot⟩
      exact ⟨Φ z, ⟨z, ⟨hz₀, fun hz₁ ↦ hnot ⟨Φ z, ⟨z, hz₁, rfl⟩, rfl⟩⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, ⟨hz₀, hz₁⟩, rfl⟩, rfl⟩
      refine ⟨⟨Φ z, ⟨z, hz₀, rfl⟩, rfl⟩, ?_⟩
      rintro ⟨_, ⟨z', hz'₁, hzw⟩, hval⟩
      obtain rfl := Φ.injective (hzw.trans (Subtype.ext hval))
      exact hz₁ hz'₁
  let e₀_inv : ↥(T₀ \ T) → X := fun y ↦ Φ.symm ⟨y.val, hA₀_sub (hT₀_diff ▸ y.property : y.val ∈ A₀)⟩
  let e₀ : ↥Z₀ ≃ₜ ↥(T₀ \ T) :=
    { toFun z := ⟨(Φ z.val).val, by rw [hT₀_diff]; exact ⟨Φ z.val, ⟨z.val, z.property, rfl⟩, rfl⟩⟩
      invFun y := ⟨e₀_inv y, by
        obtain ⟨_, ⟨z, hz, rfl⟩, hwy⟩ := (hT₀_diff ▸ y.property : y.val ∈ A₀)
        have hw : Φ z = ⟨y.val, hA₀_sub (hT₀_diff ▸ y.property : y.val ∈ A₀)⟩ := Subtype.ext hwy
        dsimp only [e₀_inv]; rwa [← hw, Φ.symm_apply_apply]⟩
      left_inv z := Subtype.ext (Φ.symm_apply_apply z.val)
      right_inv y := Subtype.ext (by
        dsimp only [e₀_inv]; exact congrArg Subtype.val (Φ.apply_symm_apply _))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let e₁_inv : ↥(T₁ \ T) → X := fun y ↦ Φ.symm ⟨y.val, hA₁_sub (hT₁_diff ▸ y.property : y.val ∈ A₁)⟩
  let e₁ : ↥Z₁ ≃ₜ ↥(T₁ \ T) :=
    { toFun z := ⟨(Φ z.val).val, by rw [hT₁_diff]; exact ⟨Φ z.val, ⟨z.val, z.property, rfl⟩, rfl⟩⟩
      invFun y := ⟨e₁_inv y, by
        obtain ⟨_, ⟨z, hz, rfl⟩, hwy⟩ := (hT₁_diff ▸ y.property : y.val ∈ A₁)
        have hw : Φ z = ⟨y.val, hA₁_sub (hT₁_diff ▸ y.property : y.val ∈ A₁)⟩ := Subtype.ext hwy
        dsimp only [e₁_inv]; rwa [← hw, Φ.symm_apply_apply]⟩
      left_inv z := Subtype.ext (Φ.symm_apply_apply z.val)
      right_inv y := Subtype.ext (by
        dsimp only [e₁_inv]; exact congrArg Subtype.val (Φ.apply_symm_apply _))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hsub01 : Subtype.val '' (Φ '' (Z₀ \ Z₁)) ⊆ S \ T := by
    rintro _ ⟨y, _, rfl⟩; exact y.property
  let e01_inv : ↥(T₀ \ T₁) → X :=
    fun y ↦ Φ.symm ⟨y.val, hsub01 (hT₀_T₁_diff ▸ y.property : y.val ∈ Subtype.val '' (Φ ''
        (Z₀ \ Z₁)))⟩
  let e01 : ↥(Z₀ \ Z₁) ≃ₜ ↥(T₀ \ T₁) :=
    { toFun z := ⟨(Φ z.val).val, by
        rw [hT₀_T₁_diff]; exact ⟨Φ z.val, ⟨z.val, z.property, rfl⟩, rfl⟩⟩
      invFun y := ⟨e01_inv y, by
        obtain ⟨_, ⟨z, hz, rfl⟩, hwy⟩ :=
          (hT₀_T₁_diff ▸ y.property : y.val ∈ Subtype.val '' (Φ '' (Z₀ \ Z₁)))
        have hw : Φ z =
            ⟨y.val, hsub01 (hT₀_T₁_diff ▸ y.property : y.val ∈ Subtype.val '' (Φ '' (Z₀ \ Z₁)))⟩ :=
          Subtype.ext hwy
        dsimp only [e01_inv]; rwa [← hw, Φ.symm_apply_apply]⟩
      left_inv z := Subtype.ext (Φ.symm_apply_apply z.val)
      right_inv y := Subtype.ext (by
        dsimp only [e01_inv]; exact congrArg Subtype.val (Φ.apply_symm_apply _))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  rw [Homeomorph.compactSupportEulerChar_eq e₀, Homeomorph.compactSupportEulerChar_eq e₁,
    Homeomorph.compactSupportEulerChar_eq e01]
  exact compactSupportEulerChar_diff_eq_add
    (hScomp.of_isClosed_subset hT₀_cl hT₀_sub) hT₀_sa subset_union_right hT₁_T₀
    hT₁_cl hTclosed hT₁_sa hTsa

private theorem closedOpenEulerChar_sym {X : Type} [TopologicalSpace X]
    {n : ℕ} {S T : Set (Fin n → ℝ)} (hScomp : IsCompact S) (hSsa : IsSemialgebraic S)
    (hTsub : T ⊆ S) (hTclosed : IsClosed T) (hTsa : IsSemialgebraic T)
    (Φ : X ≃ₜ ↥(S \ T)) {Z : Set X} (hZclosed : IsClosed Z)
    (hZsa : IsSemialgebraic (Subtype.val '' (Φ '' Z))) (m : ℕ) :
    compactSupportEulerChar (Sym X m) =
      ∑ r ∈ Finset.range (m + 1),
        compactSupportEulerChar (Sym ↥Z r) *
          compactSupportEulerChar (Sym ↥(Zᶜ : Set X) (m - r)) := by
  classical
  have hscX := compactSupportEulerChar_eq_add_of_isClosed_semialgebraic
    hScomp hSsa hTsub hTclosed hTsa Φ hZclosed hZsa
  have hZ_loc : IsLocallyClosedSemialgebraic ↥Z := hscX.1
  have hU_loc : IsLocallyClosedSemialgebraic ↥(Zᶜ : Set X) := hscX.2.1
  obtain ⟨N, S', T', hS'c, hS'sa, hT'sub, hT'cl, hT'sa, Ψ₀, hΨ₀⟩ :=
    symModel hScomp hSsa hTsub hTclosed hTsa m
  let Ψ : Sym X m ≃ₜ ↥(S' \ T') := (Homeomorph.symCongr Φ m).trans Ψ₀
  let A_Z : Set (Fin n → ℝ) := Subtype.val '' (Φ '' Z)
  have hF_sa : ∀ r : ℕ, IsSemialgebraic (Subtype.val '' (Ψ '' symClosedFilter Z m r)) := by
    intro r
    let R : Set (Fin m × Fin n → ℝ) :=
      ⋃ I ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun I ↦ I.card = r),
        ⋂ i ∈ I, (fun x : Fin m × Fin n → ℝ ↦ fun j ↦ x (i, j)) ⁻¹' A_Z
    have hR_sa : IsSemialgebraic R :=
      IsSemialgebraic.biUnion (Finset.finite_toSet _) fun I _ ↦
        IsSemialgebraic.biInter (Finset.finite_toSet I) fun i _ ↦
          hZsa.preimage_comp (fun j ↦ (i, j))
    have hR_inv : ∀ (σ : Equiv.Perm (Fin m)) (x : Fin m × Fin n → ℝ),
        x ∈ R → (fun p ↦ x (σ⁻¹ p.1, p.2)) ∈ R := by
      intro σ x hx
      simp only [R, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, mem_iInter,
        mem_preimage] at hx ⊢
      obtain ⟨I, hIcard, hI⟩ := hx
      refine ⟨I.map σ.toEmbedding, by simp [hIcard], fun i' hi' ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hi'
      simpa using hI i hi
    have himg_eq : (Homeomorph.symCongr Φ m) '' symClosedFilter Z m r =
        {w : Sym ↥(S \ T) m |
          ∃ f : Fin m → ↥(S \ T),
            Sym.ofFn f = w ∧ (fun p : Fin m × Fin n ↦ (f p.1).val p.2) ∈ R} := by
      ext w
      obtain ⟨f, rfl⟩ := Sym.ofFn_surjective w
      simp only [mem_image, mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · rintro ⟨s, hs, hsw⟩
        have hs' : s = Sym.ofFn fun i ↦ Φ.symm (f i) := by
          apply (Homeomorph.symCongr Φ m).injective
          rw [hsw, Homeomorph.symCongr_apply, Sym.map_ofFn]
          congr 1; funext i; exact (Φ.apply_symm_apply (f i)).symm
        rw [hs', mem_symClosedFilter_ofFn] at hs
        obtain ⟨I, hIcard, hI⟩ := hs
        refine ⟨f, rfl, ?_⟩
        simp only [R, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, mem_iInter,
          mem_preimage]
        exact ⟨I, hIcard, fun i hi ↦ ⟨Φ (Φ.symm (f i)), ⟨Φ.symm (f i), hI i hi, rfl⟩,
          congrArg Subtype.val (Φ.apply_symm_apply (f i))⟩⟩
      · rintro ⟨g, hg, hgR⟩
        refine ⟨Sym.ofFn fun i ↦ Φ.symm (f i), ?_, ?_⟩
        · rw [mem_symClosedFilter_ofFn]
          simp only [R, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, mem_iInter,
            mem_preimage] at hgR
          obtain ⟨I, hIcard, hI⟩ := hgR
          obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.mp hg
          refine ⟨I.map σ.symm.toEmbedding, by simp [hIcard], fun i' hi' ↦ ?_⟩
          obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hi'
          obtain ⟨_, ⟨z, hz, rfl⟩, hval⟩ := hI i hi
          have hfi : f (σ.symm i) = g i := by
            have := congrFun hσ (σ.symm i)
            simpa using this.symm
          have hfz : f (σ.symm.toEmbedding i) = Φ z :=
            Subtype.ext (by dsimp; rw [hfi]; exact hval.symm)
          rw [hfz, Φ.symm_apply_apply]
          exact hz
        · rw [Homeomorph.symCongr_apply, Sym.map_ofFn]
          congr 1; funext i; exact Φ.apply_symm_apply (f i)
    have hcomp_img : Subtype.val '' (Ψ '' symClosedFilter Z m r) =
        Subtype.val '' (Ψ₀ '' ((Homeomorph.symCongr Φ m) '' symClosedFilter Z m r)) := by
      simp [Ψ, Set.image_image]
    rw [hcomp_img, himg_eq]
    exact hΨ₀ R hR_sa hR_inv
  have hstep : ∀ r ∈ Finset.range (m + 1),
      compactSupportEulerChar ↥(symClosedFilter Z m r) -
        compactSupportEulerChar ↥(symClosedFilter Z m (r + 1)) =
      compactSupportEulerChar (Sym ↥Z r) *
        compactSupportEulerChar (Sym ↥(Zᶜ : Set X) (m - r)) := by
    intro r hr
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hrm
    have hmk : m - r = k := by omega
    have hdiff := compactSupportEulerChar_sdiff_of_isClosed_semialgebraic
      hS'c hS'sa hT'sub hT'cl hT'sa Ψ
      (symClosedFilter_anti Z m (Nat.le_succ r))
      (isClosed_symClosedFilter hZclosed m r)
      (isClosed_symClosedFilter hZclosed m (r + 1))
      (hF_sa r) (hF_sa (r + 1))
    have hcast : ↥(symClosedFilter Z m r \ symClosedFilter Z m (r + 1)) ≃ₜ
        ↥(symClosedFilter Z (r + k) r \ symClosedFilter Z (r + k) (r + 1)) := by
      subst hk; exact Homeomorph.refl _
    have hslice := (symClosedOpenSliceHomeomorph hZclosed r k).trans hcast.symm
    rw [hdiff, add_sub_cancel_left, ← Homeomorph.compactSupportEulerChar_eq hslice, hmk]
    exact (hZ_loc.sym r).compactSupportEulerChar_prod (hU_loc.sym k)
  have htele := Finset.sum_range_sub'
    (fun r ↦ compactSupportEulerChar ↥(symClosedFilter Z m r)) (m + 1)
  have h0_eq : ↥(symClosedFilter Z m 0) ≃ₜ Sym X m :=
    (Homeomorph.setCongr (symClosedFilter_zero Z m)).trans (Homeomorph.Set.univ (Sym X m))
  have hemp : IsEmpty ↥(symClosedFilter Z m (m + 1)) :=
    ⟨fun x ↦ (symClosedFilter_succ_top Z m ▸ x.property : x.val ∈ (∅ : Set (Sym X m)))⟩
  calc compactSupportEulerChar (Sym X m)
      = compactSupportEulerChar ↥(symClosedFilter Z m 0) -
          compactSupportEulerChar ↥(symClosedFilter Z m (m + 1)) := by
        rw [Homeomorph.compactSupportEulerChar_eq h0_eq,
          compactSupportEulerChar_of_isEmpty ↥(symClosedFilter Z m (m + 1)), sub_zero]
    _ = ∑ r ∈ Finset.range (m + 1),
          (compactSupportEulerChar ↥(symClosedFilter Z m r) -
            compactSupportEulerChar ↥(symClosedFilter Z m (r + 1))) := htele.symm
    _ = ∑ r ∈ Finset.range (m + 1),
          compactSupportEulerChar (Sym ↥Z r) *
            compactSupportEulerChar (Sym ↥(Zᶜ : Set X) (m - r)) :=
        Finset.sum_congr rfl hstep

/-- Closed–open scissor multiplicativity `symEulerSeries X = symEulerSeries Z * symEulerSeries (Zᶜ)`
for a closed subset `Z ⊆ X` with semialgebraic image in a locally closed semialgebraic model. -/
theorem powerSeries_sym_eq_mul_of_isClosed_semialgebraic
    {X : Type} [TopologicalSpace X] {n : ℕ} {S T : Set (Fin n → ℝ)}
    (hScomp : IsCompact S) (hSsa : IsSemialgebraic S)
    (hTsub : T ⊆ S) (hTclosed : IsClosed T) (hTsa : IsSemialgebraic T)
    (Φ : X ≃ₜ ↥(S \ T)) {Z : Set X} (hZclosed : IsClosed Z)
    (hZsa : IsSemialgebraic (Subtype.val '' (Φ '' Z))) :
    symEulerSeries X = symEulerSeries ↥Z * symEulerSeries ↥(Zᶜ : Set X) := by
  ext m
  rw [symEulerSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simpa [symEulerSeries] using
    closedOpenEulerChar_sym hScomp hSsa hTsub hTclosed hTsa Φ hZclosed hZsa m

/-- Two-out-of-three propagation of Macdonald's generating-series identity from a closed subset `Z`
and its open complement `Zᶜ` to `X`. -/
theorem powerSeries_sym_of_isClosed_and_compl
    {X : Type} [TopologicalSpace X] {n : ℕ} {S T : Set (Fin n → ℝ)}
    (hScomp : IsCompact S) (hSsa : IsSemialgebraic S)
    (hTsub : T ⊆ S) (hTclosed : IsClosed T) (hTsa : IsSemialgebraic T)
    (Φ : X ≃ₜ ↥(S \ T)) {Z : Set X} (hZclosed : IsClosed Z)
    (hZsa : IsSemialgebraic (Subtype.val '' (Φ '' Z)))
    (hZ_ps : symEulerSeries ↥Z = PowerSeries.invOneSubPowBinomial (compactSupportEulerChar ↥Z))
    (hU_ps : symEulerSeries ↥(Zᶜ : Set X) =
      PowerSeries.invOneSubPowBinomial (compactSupportEulerChar ↥(Zᶜ : Set X))) :
    symEulerSeries X = PowerSeries.invOneSubPowBinomial (compactSupportEulerChar X) := by
  have hmul := powerSeries_sym_eq_mul_of_isClosed_semialgebraic
    hScomp hSsa hTsub hTclosed hTsa Φ hZclosed hZsa
  have hχ := (compactSupportEulerChar_eq_add_of_isClosed_semialgebraic
    hScomp hSsa hTsub hTclosed hTsa Φ hZclosed hZsa).2.2
  rw [hmul, hZ_ps, hU_ps, ← PowerSeries.invOneSubPowBinomial_add, ← hχ]

/-- Two-out-of-three propagation of Macdonald's generating-series identity from `X` and a closed
subset `Z` to the open complement `Zᶜ`. -/
theorem powerSeries_sym_compl_of_isClosed
    {X : Type} [TopologicalSpace X] {n : ℕ} {S T : Set (Fin n → ℝ)}
    (hScomp : IsCompact S) (hSsa : IsSemialgebraic S)
    (hTsub : T ⊆ S) (hTclosed : IsClosed T) (hTsa : IsSemialgebraic T)
    (Φ : X ≃ₜ ↥(S \ T)) {Z : Set X} (hZclosed : IsClosed Z)
    (hZsa : IsSemialgebraic (Subtype.val '' (Φ '' Z)))
    (hX_ps : symEulerSeries X = PowerSeries.invOneSubPowBinomial (compactSupportEulerChar X))
    (hZ_ps : symEulerSeries ↥Z = PowerSeries.invOneSubPowBinomial (compactSupportEulerChar ↥Z)) :
    symEulerSeries ↥(Zᶜ : Set X) =
      PowerSeries.invOneSubPowBinomial (compactSupportEulerChar ↥(Zᶜ : Set X)) := by
  have hmul := powerSeries_sym_eq_mul_of_isClosed_semialgebraic
    hScomp hSsa hTsub hTclosed hTsa Φ hZclosed hZsa
  have hχ := (compactSupportEulerChar_eq_add_of_isClosed_semialgebraic
    hScomp hSsa hTsub hTclosed hTsa Φ hZclosed hZsa).2.2
  have hUχ : compactSupportEulerChar ↥(Zᶜ : Set X) =
      -(compactSupportEulerChar ↥Z) + compactSupportEulerChar X := by linarith
  calc symEulerSeries ↥(Zᶜ : Set X)
      = (PowerSeries.invOneSubPowBinomial (-compactSupportEulerChar ↥Z) *
          PowerSeries.invOneSubPowBinomial (compactSupportEulerChar ↥Z)) *
            symEulerSeries ↥(Zᶜ : Set X) := by
          rw [PowerSeries.invOneSubPowBinomial_neg_mul, one_mul]
    _ = PowerSeries.invOneSubPowBinomial (-compactSupportEulerChar ↥Z) *
          (symEulerSeries ↥Z * symEulerSeries ↥(Zᶜ : Set X)) := by
          rw [hZ_ps, mul_assoc]
    _ = PowerSeries.invOneSubPowBinomial (-compactSupportEulerChar ↥Z) *
          PowerSeries.invOneSubPowBinomial (compactSupportEulerChar X) := by
          rw [← hmul, hX_ps]
    _ = PowerSeries.invOneSubPowBinomial (compactSupportEulerChar ↥(Zᶜ : Set X)) := by
          rw [← PowerSeries.invOneSubPowBinomial_add, ← hUχ]

/-- Two-out-of-three propagation of Macdonald's generating-series identity from `X` and the open
complement `Zᶜ` to a closed subset `Z`. -/
theorem powerSeries_sym_isClosed_of_compl
    {X : Type} [TopologicalSpace X] {n : ℕ} {S T : Set (Fin n → ℝ)}
    (hScomp : IsCompact S) (hSsa : IsSemialgebraic S)
    (hTsub : T ⊆ S) (hTclosed : IsClosed T) (hTsa : IsSemialgebraic T)
    (Φ : X ≃ₜ ↥(S \ T)) {Z : Set X} (hZclosed : IsClosed Z)
    (hZsa : IsSemialgebraic (Subtype.val '' (Φ '' Z)))
    (hX_ps : symEulerSeries X = PowerSeries.invOneSubPowBinomial (compactSupportEulerChar X))
    (hU_ps : symEulerSeries ↥(Zᶜ : Set X) =
      PowerSeries.invOneSubPowBinomial (compactSupportEulerChar ↥(Zᶜ : Set X))) :
    symEulerSeries ↥Z = PowerSeries.invOneSubPowBinomial (compactSupportEulerChar ↥Z) := by
  have hmul := powerSeries_sym_eq_mul_of_isClosed_semialgebraic
    hScomp hSsa hTsub hTclosed hTsa Φ hZclosed hZsa
  have hχ := (compactSupportEulerChar_eq_add_of_isClosed_semialgebraic
    hScomp hSsa hTsub hTclosed hTsa Φ hZclosed hZsa).2.2
  have hZχ : compactSupportEulerChar ↥Z =
      compactSupportEulerChar X + -(compactSupportEulerChar ↥(Zᶜ : Set X)) := by linarith
  calc symEulerSeries ↥Z
      = symEulerSeries ↥Z *
          (PowerSeries.invOneSubPowBinomial (-compactSupportEulerChar ↥(Zᶜ : Set X)) *
            PowerSeries.invOneSubPowBinomial (compactSupportEulerChar ↥(Zᶜ : Set X))) := by
          rw [PowerSeries.invOneSubPowBinomial_neg_mul, mul_one]
    _ = (symEulerSeries ↥Z * symEulerSeries ↥(Zᶜ : Set X)) *
          PowerSeries.invOneSubPowBinomial (-compactSupportEulerChar ↥(Zᶜ : Set X)) := by
          rw [hU_ps]; ring
    _ = PowerSeries.invOneSubPowBinomial (compactSupportEulerChar X) *
          PowerSeries.invOneSubPowBinomial (-compactSupportEulerChar ↥(Zᶜ : Set X)) := by
          rw [← hmul, hX_ps]
    _ = PowerSeries.invOneSubPowBinomial (compactSupportEulerChar ↥Z) := by
          rw [← PowerSeries.invOneSubPowBinomial_add, ← hZχ]

/-! ### 3. Simplicial complement reduction -/

private def openSimplex (d : ℕ) : Set (Fin (d + 1) → ℝ) :=
  {t | (∀ j : Fin (d + 1), 0 < t j) ∧ ∑ j : Fin (d + 1), t j = 1}

private def openSimplexHomeomorph (d : ℕ) : ↥(openSimplex d) ≃ₜ (Fin d → ℝ) where
  toFun t i := Real.log (t.val i.succ) - Real.log (t.val 0)
  invFun z :=
    let D : ℝ := 1 + ∑ i : Fin d, Real.exp (z i)
    have hD : 0 < D := by
      have hsum : 0 ≤ ∑ i : Fin d, Real.exp (z i) :=
        Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le
      linarith
    ⟨fun j ↦ Fin.cases (1 / D) (fun i ↦ Real.exp (z i) / D) j,
      ⟨fun j ↦ Fin.cases (div_pos one_pos hD) (fun i ↦ div_pos (Real.exp_pos _) hD) j, by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cases_zero, Fin.cases_succ, ← Finset.sum_div]
        rw [← add_div]
        exact div_self hD.ne'⟩⟩
  left_inv t := by
    apply Subtype.ext
    ext j
    have hD : 1 + ∑ i : Fin d, Real.exp (Real.log (t.val i.succ) - Real.log (t.val 0)) =
        1 / t.val 0 := by
      have hterm : ∀ i : Fin d,
          Real.exp (Real.log (t.val i.succ) - Real.log (t.val 0)) = t.val i.succ / t.val 0 :=
              fun i ↦ by
        rw [Real.exp_sub, Real.exp_log (t.property.1 _), Real.exp_log (t.property.1 _)]
      calc 1 + ∑ i : Fin d, Real.exp (Real.log (t.val i.succ) - Real.log (t.val 0))
          = t.val 0 / t.val 0 + (∑ i : Fin d, t.val i.succ) / t.val 0 := by
            simp_rw [hterm, ← Finset.sum_div, div_self (t.property.1 0).ne']
        _ = (∑ k : Fin (d + 1), t.val k) / t.val 0 := by
            rw [← add_div, ← Fin.sum_univ_succ (f := fun k ↦ t.val k)]
        _ = 1 / t.val 0 := by rw [t.property.2]
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp only [Fin.cases_zero]
      rw [hD, one_div_one_div]
    · simp only [Fin.cases_succ]
      rw [hD, Real.exp_sub, Real.exp_log (t.property.1 _), Real.exp_log (t.property.1 _),
        div_div_div_cancel_right₀ (t.property.1 0).ne', div_one]
  right_inv z := by
    ext i
    simp only [Fin.cases_zero, Fin.cases_succ]
    let D : ℝ := 1 + ∑ k : Fin d, Real.exp (z k)
    have hD : 0 < D := by
      have hsum : 0 ≤ ∑ k : Fin d, Real.exp (z k) :=
        Finset.sum_nonneg fun k _ ↦ (Real.exp_pos _).le
      linarith
    rw [Real.log_div (Real.exp_pos _).ne' hD.ne', Real.log_exp,
      Real.log_div one_ne_zero hD.ne', Real.log_one]
    ring
  continuous_toFun := continuous_pi fun i ↦
    (Continuous.log ((continuous_apply i.succ).comp continuous_subtypeVal)
      fun t ↦ (t.property.1 i.succ).ne').sub
    (Continuous.log ((continuous_apply 0).comp continuous_subtypeVal)
      fun t ↦ (t.property.1 0).ne')
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun j ↦ ?_) _
    have hD_cont : Continuous (fun z : Fin d → ℝ ↦ 1 + ∑ i : Fin d, Real.exp (z i)) := by
      fun_prop
    have hD_ne : ∀ z : Fin d → ℝ, 1 + ∑ i : Fin d, Real.exp (z i) ≠ 0 := fun z ↦ by
      have hsum : 0 ≤ ∑ i : Fin d, Real.exp (z i) :=
        Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le
      linarith
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · exact continuous_const.div hD_cont hD_ne
    · exact (by fun_prop : Continuous fun z : Fin d → ℝ ↦ Real.exp (z i)).div hD_cont hD_ne

private def realizationOpenSimplexHomeomorph {v : ℕ} (K : AbstractSimplicialComplex (Fin v))
    (σ : {s : Finset (Fin v) // s ∈ K}) :
    ↥{y : Realization K | y.val.support = σ.val} ≃ₜ (Fin (σ.val.card - 1) → ℝ) := by
  let _ : DecidableEq (Fin v) := Classical.decEq (Fin v)
  let d := σ.val.card - 1
  have hne : σ.val.Nonempty := K.isRelLowerSet_faces.prop_of_mem σ.property
  have hcard : Fintype.card σ.val = d + 1 := by
    rw [Fintype.card_coe]; have := Finset.card_pos.mpr hne; omega
  let e : Fin (d + 1) ≃ σ.val := (Fintype.equivFinOfCardEq hcard).symm
  let ptFun : ↥(openSimplex d) → Fin v →₀ ℝ := fun t ↦
    Finsupp.equivFunOnFinite.symm fun w : Fin v ↦ if hw : w ∈ σ.val then t.val
        (e.symm ⟨w, hw⟩) else 0
  have hpt_apply : ∀ (t : ↥(openSimplex d)) (w : Fin v),
      ptFun t w = if hw : w ∈ σ.val then t.val (e.symm ⟨w, hw⟩) else 0 := fun t w ↦ rfl
  have hpt_mem : ∀ t : ↥(openSimplex d),
      ptFun t ∈ convexHull ℝ ↑(σ.val.image fun v_1 ↦ Finsupp.single v_1 (1 : ℝ)) := by
    intro t
    have hsum_eq : ptFun t = ∑ j : Fin (d + 1), t.val j • Finsupp.single (e j).val (1 : ℝ) := by
      ext w
      rw [hpt_apply, sum_apply]
      simp only [smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      split_ifs with hw
      · rw [Finset.sum_eq_single (e.symm ⟨w, hw⟩)]
        · simp
        · intro j _ hjne
          have hne' : (e j).val ≠ w := fun h ↦ hjne (by
            have hsub : e j = ⟨w, hw⟩ := Subtype.ext h
            exact e.injective (hsub.trans (e.apply_symm_apply ⟨w, hw⟩).symm))
          simp [hne'.symm]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · symm
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne' : (e j).val ≠ w := fun h ↦ hw (h ▸ (e j).property)
        simp [hne'.symm]
    rw [hsum_eq]
    exact (convex_convexHull ℝ _).sum_mem (fun j _ ↦ (t.property.1 j).le) t.property.2 fun j _ ↦
      subset_convexHull ℝ _
        (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(e j).val, (e j).property, rfl⟩))
  let pt : ↥(openSimplex d) → StandardSimplex σ.val := fun t ↦ ⟨ptFun t, hpt_mem t⟩
  have hpt_supp : ∀ t : ↥(openSimplex d), (pt t).val.support = σ.val := by
    intro t
    ext w
    rw [Finsupp.mem_support_iff, hpt_apply]
    split_ifs with hw
    · exact iff_of_true (t.property.1 _).ne' hw
    · exact iff_of_false (not_not.mpr rfl) hw
  have hpt_cont : Continuous pt := by
    rw [continuous_induced_rng]
    refine continuous_pi fun w ↦ ?_
    have hfun : (fun a : ↥(openSimplex d) ↦
        ((fun x : StandardSimplex σ.val ↦ (x.val : Fin v → ℝ)) ∘ pt) a w) =
        fun t ↦ if hw : w ∈ σ.val then t.val (e.symm ⟨w, hw⟩) else 0 := funext fun t ↦ hpt_apply t w
    rw [hfun]
    split_ifs with hw
    · exact (continuous_apply _).comp continuous_subtypeVal
    · exact continuous_const
  let eOpen : ↥{y : Realization K | y.val.support = σ.val} ≃ₜ ↥(openSimplex d) :=
    { toFun y := ⟨fun j ↦ y.val.val (e j).val,
        ⟨fun j ↦ Realization.pos_of_mem_support K y.val (by rw [y.property]; exact
            (e j).property), by
          rw [Equiv.sum_comp e fun x : σ.val ↦ y.val.val x.val, Finset.sum_coe_sort σ.val
              (fun x ↦ y.val.val x)]
          have hsum := Realization.sum_eq_one K y.val
          rw [Finsupp.sum, y.property] at hsum
          exact hsum⟩⟩
      invFun t := ⟨faceInclusion K σ (pt t), by
        change (faceInclusion K σ (pt t)).val.support = σ.val
        rw [faceInclusion_val]; exact hpt_supp t⟩
      left_inv y := by
        apply Subtype.ext; apply Subtype.ext; ext w
        change (faceInclusion K σ (pt _)).val w = y.val.val w
        rw [faceInclusion_val, hpt_apply]
        split_ifs with hw
        · simp
        · have hw' : w ∉ y.val.val.support := by rwa [y.property]
          exact (Finsupp.notMem_support_iff.mp hw').symm
      right_inv t := by
        apply Subtype.ext; ext j
        dsimp only
        rw [faceInclusion_val, hpt_apply]
        simp [(e j).property]
      continuous_toFun := Continuous.subtype_mk
        (continuous_pi fun j ↦
          (continuous_apply (e j).val).comp
            ((continuous_realization_coe K).comp continuous_subtypeVal)) _
      continuous_invFun := Continuous.subtype_mk
        ((K.continuous_faceInclusion σ).comp hpt_cont)
        (fun t ↦ by
          change (faceInclusion K σ (pt t)).val.support = σ.val
          rw [faceInclusion_val]; exact hpt_supp t) }
  exact eOpen.trans (openSimplexHomeomorph d)

private theorem simplicialComplementModel {v : ℕ} (K : AbstractSimplicialComplex (Fin v))
    (P : PreAbstractSimplicialComplex (Fin v)) :
    ∃ (S T : Set (Fin v → ℝ)),
      IsCompact S ∧ IsSemialgebraic S ∧ T ⊆ S ∧ IsClosed T ∧ IsSemialgebraic T ∧
        ∃ Φ : ↥{y : Realization K | y.val.support ∉ P} ≃ₜ ↥(S \ T),
          ∀ Q : PreAbstractSimplicialComplex (Fin v),
            IsSemialgebraic (Subtype.val '' (Φ ''
              {y : ↥{y : Realization K | y.val.support ∉ P} | y.val.val.support ∈ Q})) := by
  classical
  let _ : DecidableEq (Fin v) := Classical.decEq (Fin v)
  have : Finite {s : Finset (Fin v) // s ∈ K} := Subtype.finite
  have := Fintype.ofFinite {s : Finset (Fin v) // s ∈ K}
  have : CompactSpace (Realization K) :=
    K.compactSpace_realization_of_finite_faces (Set.finite_coe_iff.mp inferInstance)
  let emb : Realization K → (Fin v → ℝ) := fun y i ↦ y.val i
  have hemb_closed : IsClosedEmbedding emb :=
    (continuous_realization_coe K).isClosedEmbedding (injective_realization_coe K)
  let cellSet : {s : Finset (Fin v) // s ∈ K} → Set (Fin v → ℝ) := fun σ ↦
    {x | (∀ i : Fin v, 0 ≤ x i) ∧ (∑ i : Fin v, x i = 1) ∧
      (∀ i ∈ σ.val, 0 < x i) ∧ (∀ i ∉ σ.val, x i = 0)}
  have hcell_sa : ∀ σ : {s : Finset (Fin v) // s ∈ K}, IsSemialgebraic (cellSet σ) := fun σ ↦ by
    have heq : cellSet σ =
        (⋂ i : Fin v, {x | 0 ≤ MvPolynomial.eval x (MvPolynomial.X i)}) ∩
          ({x | MvPolynomial.eval x (∑ i : Fin v, MvPolynomial.X i) =
            MvPolynomial.eval x (MvPolynomial.C 1)} ∩
          ((⋂ i ∈ σ.val, {x | 0 < MvPolynomial.eval x (MvPolynomial.X i)}) ∩
            (⋂ i ∈ σ.valᶜ,
              {x | MvPolynomial.eval x (MvPolynomial.X i) = MvPolynomial.eval x 0}))) := by
      ext x
      simp only [cellSet, mem_ofPred_eq, mem_inter_iff, mem_iInter, MvPolynomial.eval_X,
        MvPolynomial.eval_sum, MvPolynomial.eval_C, Finset.mem_compl]
      tauto
    rw [heq]
    refine (IsSemialgebraic.iInter fun i ↦ isSemialgebraic_eval_nonneg (MvPolynomial.X i)).inter ?_
    refine (isSemialgebraic_eval_eq (∑ i : Fin v, MvPolynomial.X i) (MvPolynomial.C 1)).inter ?_
    refine (IsSemialgebraic.biInter (Finset.finite_toSet σ.val) fun i _ ↦
      isSemialgebraic_eval_pos (MvPolynomial.X i)).inter ?_
    exact IsSemialgebraic.biInter (Finset.finite_toSet σ.valᶜ) fun i _ ↦
      isSemialgebraic_eval_eq (MvPolynomial.X i) 0
  have himg_pre : ∀ Q : PreAbstractSimplicialComplex (Fin v),
      emb '' {y : Realization K | y.val.support ∈ Q} =
        ⋃ σ ∈ (Finset.univ : Finset {s : Finset (Fin v) // s ∈ K}).filter
          (fun σ ↦ σ.val ∈ Q), cellSet σ := by
    intro Q
    ext x
    simp only [mem_image, mem_ofPred_eq, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hyQ, rfl⟩
      refine ⟨⟨y.val.support, support_mem K y⟩, hyQ,
        fun i ↦ Realization.nonneg K y i, ?_,
        fun i hi ↦ Realization.pos_of_mem_support K y hi,
        fun i hi ↦ Finsupp.notMem_support_iff.mp hi⟩
      rw [← Realization.sum_eq_one K y, Finsupp.sum]
      exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
        Finsupp.notMem_support_iff.mp hi).symm
    · rintro ⟨σ, hσQ, hnonneg, hsum, hpos, hzero⟩
      let g : Fin v →₀ ℝ := Finsupp.equivFunOnFinite.symm x
      have hgsupp : g.support = σ.val := by
        ext i
        rw [Finsupp.mem_support_iff]
        change x i ≠ 0 ↔ i ∈ σ.val
        exact ⟨fun hne ↦ by by_contra hnot; exact hne (hzero i hnot), fun hi ↦ (hpos i hi).ne'⟩
      have hgmem : g ∈ (standardGeometricComplex K).space := by
        rw [mem_realization_iff]
        refine ⟨σ.val, σ.property, ?_⟩
        rw [Finset.coe_image, mem_standardSimplex_iff]
        refine ⟨fun i ↦ hnonneg i, ?_, hgsupp.subset⟩
        rw [Finsupp.sum]
        calc ∑ i ∈ g.support, g i = ∑ i : Fin v, x i :=
              Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
                Finsupp.notMem_support_iff.mp hi
          _ = 1 := hsum
      refine ⟨⟨g, hgmem⟩, ?_, rfl⟩
      change g.support ∈ Q
      rw [hgsupp]
      exact hσQ
  let S : Set (Fin v → ℝ) := emb '' Set.univ
  let T : Set (Fin v → ℝ) := emb '' {y : Realization K | y.val.support ∈ P}
  have hS_eq : S =
      emb '' {y : Realization K | y.val.support ∈ K.toPreAbstractSimplicialComplex} := by
    dsimp only [S]
    congr 1; ext y; simp [support_mem K y]
  have hSsa : IsSemialgebraic S := by
    rw [hS_eq, himg_pre]
    exact IsSemialgebraic.biUnion (Finset.finite_toSet _) fun σ _ ↦ hcell_sa σ
  have hTsa : IsSemialgebraic T := by
    dsimp only [T]
    rw [himg_pre]
    exact IsSemialgebraic.biUnion (Finset.finite_toSet _) fun σ _ ↦ hcell_sa σ
  have hdiff : emb '' {y : Realization K | y.val.support ∉ P} = S \ T := by
    dsimp only [S, T]
    rw [← Set.image_sdiff hemb_closed.injective]
    congr 1; ext y; simp
  let f : ↥{y : Realization K | y.val.support ∉ P} → ↥(S \ T) :=
    fun y ↦ ⟨emb y.val, hdiff ▸ ⟨y.val, y.property, rfl⟩⟩
  have hf_emb : Topology.IsEmbedding f :=
    (hemb_closed.isEmbedding.comp Topology.IsEmbedding.subtypeVal).codRestrict (S \ T)
      (fun y ↦ hdiff ▸ ⟨y.val, y.property, rfl⟩)
  have hf_surj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    rw [← hdiff] at hx
    obtain ⟨y, hyP, rfl⟩ := hx
    exact ⟨⟨y, hyP⟩, rfl⟩
  let eqv : ↥{y : Realization K | y.val.support ∉ P} ≃ ↥(S \ T) :=
    Equiv.ofBijective f ⟨hf_emb.injective, hf_surj⟩
  let Φ : ↥{y : Realization K | y.val.support ∉ P} ≃ₜ ↥(S \ T) :=
    { toEquiv := eqv
      continuous_toFun := hf_emb.continuous
      continuous_invFun := hf_emb.isInducing.continuous_iff.mpr (by
        have hcomp : f ∘ eqv.invFun = id := funext fun z ↦ eqv.apply_symm_apply z
        rw [hcomp]
        exact continuous_id) }
  have hΦ_val : ∀ y : ↥{y : Realization K | y.val.support ∉ P}, (Φ y : Fin v → ℝ) = emb y.val :=
    fun _ ↦ rfl
  refine ⟨S, T, isCompact_univ.image hemb_closed.continuous, hSsa,
    image_mono (subset_univ _),
    hemb_closed.isClosedMap _
      (AbstractSimplicialComplex.isClosed_setOf_support_mem_realization K P),
    hTsa, Φ, fun Q ↦ ?_⟩
  have hQimg : Subtype.val '' (Φ ''
      {y : ↥{y : Realization K | y.val.support ∉ P} | y.val.val.support ∈ Q}) =
      (emb '' {y : Realization K | y.val.support ∈ Q}) \ T := by
    ext x
    simp only [T, mem_image, mem_ofPred_eq, Set.mem_sdiff]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, ⟨y, hyQ, rfl⟩, rfl⟩
      rw [hΦ_val]
      exact ⟨⟨y.val, hyQ, rfl⟩, fun ⟨w, hwP, hwx⟩ ↦ y.property (hemb_closed.injective hwx ▸ hwP)⟩
    · rintro ⟨⟨y, hyQ, rfl⟩, hnotT⟩
      have hyP : y.val.support ∉ P := fun hyP ↦ hnotT ⟨y, hyP, rfl⟩
      exact ⟨Φ ⟨y, hyP⟩, ⟨⟨y, hyP⟩, hyQ, rfl⟩, hΦ_val _⟩
  rw [hQimg, himg_pre]
  exact (IsSemialgebraic.biUnion (Finset.finite_toSet _) fun σ _ ↦ hcell_sa σ).sdiff hTsa

private theorem powerSeries_sym_simplicialComplement
    (hbase : ∀ d : ℕ, symEulerSeries (Fin d → ℝ) =
      PowerSeries.invOneSubPowBinomial (compactSupportEulerChar (Fin d → ℝ)))
    {v : ℕ} (K : AbstractSimplicialComplex (Fin v))
    (P : PreAbstractSimplicialComplex (Fin v)) :
    symEulerSeries ↥{y : Realization K | y.val.support ∉ P} =
      PowerSeries.invOneSubPowBinomial
        (compactSupportEulerChar ↥{y : Realization K | y.val.support ∉ P}) := by
  classical
  have : Finite {s : Finset (Fin v) // s ∈ K} := Subtype.finite
  have := Fintype.ofFinite {s : Finset (Fin v) // s ∈ K}
  let rem : PreAbstractSimplicialComplex (Fin v) →
      Finset {s : Finset (Fin v) // s ∈ K} := fun Q ↦
    Finset.univ.filter fun σ : {s : Finset (Fin v) // s ∈ K} ↦ σ.val ∉ Q
  suffices hgen : ∀ (N : ℕ) (Q : PreAbstractSimplicialComplex (Fin v)),
      (rem Q).card = N →
      symEulerSeries ↥{y : Realization K | y.val.support ∉ Q} =
        PowerSeries.invOneSubPowBinomial
          (compactSupportEulerChar ↥{y : Realization K | y.val.support ∉ Q}) from
    hgen (rem P).card P rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro Q hN
    by_cases hne : (rem Q).Nonempty
    · obtain ⟨σ, hσ_mem, hσ_min⟩ :=
        Finset.exists_min_image (rem Q) (fun τ : {s : Finset (Fin v) // s ∈ K} ↦ τ.val.card) hne
      have hσ_notQ : σ.val ∉ Q := by
        simp only [rem, Finset.mem_filter, Finset.mem_univ, true_and] at hσ_mem
        exact hσ_mem
      let Q' : PreAbstractSimplicialComplex (Fin v) :=
        { faces := Q.faces ∪ {σ.val}
          isRelLowerSet_faces := by
            rintro τ (hτQ | rfl)
            · refine ⟨(Q.isRelLowerSet_faces hτQ).1, fun ρ hρτ hρne ↦
                Or.inl ((Q.isRelLowerSet_faces hτQ).2 hρτ hρne)⟩
            · refine ⟨K.isRelLowerSet_faces.prop_of_mem σ.property, fun ρ hρσ hρne ↦ ?_⟩
              by_cases hρeq : ρ = σ.val
              · exact Or.inr hρeq
              · left
                have hρK : ρ ∈ K := K.isRelLowerSet_faces.mem_of_le σ.property hρσ hρne
                by_contra hρ_notQ
                have hle := hσ_min ⟨ρ, hρK⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρ_notQ⟩)
                dsimp only at hle
                have hlt := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hρσ, hρeq⟩)
                omega }
      obtain ⟨S, T, hScomp, hSsa, hTsub, hTcl, hTsa, Φ, hΦ_Q⟩ := simplicialComplementModel K Q
      let Y := ↥{y : Realization K | y.val.support ∉ Q}
      let Z : Set Y := {y : Y | y.val.val.support ∈ Q'}
      have hZclosed : IsClosed Z :=
        (AbstractSimplicialComplex.isClosed_setOf_support_mem_realization K Q').preimage
          continuous_subtypeVal
      have hZ_eq : ∀ y : Y, y ∈ Z ↔ y.val.val.support = σ.val := fun y ↦ by
        change y.val.val.support ∈ Q.faces ∪ {σ.val} ↔ y.val.val.support = σ.val
        rw [mem_union, mem_singleton_iff]
        exact ⟨fun h ↦ h.resolve_left y.property, fun h ↦ Or.inr h⟩
      let eZ : ↥Z ≃ₜ ↥{y : Realization K | y.val.support = σ.val} :=
        { toFun z := ⟨z.val.val, (hZ_eq z.val).mp z.property⟩
          invFun y := ⟨⟨y.val, fun hQ ↦ hσ_notQ (y.property ▸ hQ)⟩,
            (hZ_eq _).mpr y.property⟩
          left_inv _ := Subtype.ext (Subtype.ext rfl)
          right_inv _ := Subtype.ext rfl
          continuous_toFun :=
            (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
          continuous_invFun :=
            (continuous_subtypeVal.subtype_mk _).subtype_mk _ }
      let eZ_real : ↥Z ≃ₜ (Fin (σ.val.card - 1) → ℝ) :=
        eZ.trans (realizationOpenSimplexHomeomorph K σ)
      have hZ_ps : symEulerSeries ↥Z =
          PowerSeries.invOneSubPowBinomial (compactSupportEulerChar ↥Z) := by
        have hsym_eq : symEulerSeries ↥Z = symEulerSeries (Fin (σ.val.card - 1) → ℝ) := by
          ext m
          simp only [symEulerSeries, PowerSeries.coeff_mk]
          exact Homeomorph.compactSupportEulerChar_eq (Homeomorph.symCongr eZ_real m)
        rw [hsym_eq, hbase, Homeomorph.compactSupportEulerChar_eq eZ_real]
      let eU : ↥(Zᶜ : Set Y) ≃ₜ ↥{y : Realization K | y.val.support ∉ Q'} :=
        { toFun u := ⟨u.val.val, u.property⟩
          invFun y := ⟨⟨y.val, fun hyQ ↦ y.property (Or.inl hyQ)⟩, y.property⟩
          left_inv _ := Subtype.ext (Subtype.ext rfl)
          right_inv _ := Subtype.ext rfl
          continuous_toFun :=
            (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
          continuous_invFun :=
            (continuous_subtypeVal.subtype_mk _).subtype_mk _ }
      have hrem_sub : rem Q' ⊂ rem Q := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun τ hτ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hτQ ↦
          (Finset.mem_filter.mp hτ).2 (Or.inl hτQ)⟩, fun hEq ↦ ?_⟩
        have hmem : σ ∈ rem Q' := hEq ▸ hσ_mem
        exact (Finset.mem_filter.mp hmem).2 (Or.inr rfl)
      have hlt : (rem Q').card < N := hN ▸ Finset.card_lt_card hrem_sub
      have hU_ih := ih (rem Q').card hlt Q' rfl
      have hU_ps : symEulerSeries ↥(Zᶜ : Set Y) =
          PowerSeries.invOneSubPowBinomial (compactSupportEulerChar ↥(Zᶜ : Set Y)) := by
        have hsym_eq : symEulerSeries ↥(Zᶜ : Set Y) =
            symEulerSeries ↥{y : Realization K | y.val.support ∉ Q'} := by
          ext m
          simp only [symEulerSeries, PowerSeries.coeff_mk]
          exact Homeomorph.compactSupportEulerChar_eq (Homeomorph.symCongr eU m)
        rw [hsym_eq, hU_ih, Homeomorph.compactSupportEulerChar_eq eU]
      exact powerSeries_sym_of_isClosed_and_compl hScomp hSsa hTsub hTcl hTsa Φ hZclosed
        (hΦ_Q Q') hZ_ps hU_ps
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hemp : IsEmpty ↥{y : Realization K | y.val.support ∉ Q} := by
        refine ⟨fun y ↦ ?_⟩
        have hmem : ⟨y.val.val.support, support_mem K y.val⟩ ∈ rem Q :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property⟩
        rw [hne] at hmem
        exact Finset.notMem_empty _ hmem
      exact powerSeries_sym_of_isEmpty _

/-- Reduction of Macdonald's generating-series identity from arbitrary locally closed
semialgebraic spaces to Euclidean spaces `Fin d → ℝ` via compact semialgebraic triangulation. -/
theorem powerSeries_sym_of_pi_real
    (hbase : ∀ d : ℕ, symEulerSeries (Fin d → ℝ) =
      PowerSeries.invOneSubPowBinomial (compactSupportEulerChar (Fin d → ℝ)))
    {X : Type} [TopologicalSpace X] (hX : IsLocallyClosedSemialgebraic X) :
    symEulerSeries X = PowerSeries.invOneSubPowBinomial (compactSupportEulerChar X) := by
  obtain ⟨n, S, T, hScomp, hSsa, hTsub, hTclosed, hTsa, ⟨Φ⟩⟩ := hX
  obtain ⟨v, K, Ψ, P, _, hP_iff⟩ := AlgebraicGeometry.exists_triangulation_compact_semialgebraic
    hScomp hSsa (k := 1) (T := fun _ ↦ T) (fun _ ↦ hTsub) (fun _ ↦ hTclosed) (fun _ ↦ hTsa)
  let e : X ≃ₜ ↥{y : Realization K | y.val.support ∉ P 0} :=
    Φ.trans
      { toFun z := ⟨Ψ.symm ⟨z.val, z.property.1⟩, fun hP ↦ z.property.2 (by
          have hmem := (hP_iff 0 (Ψ.symm ⟨z.val, z.property.1⟩)).mpr hP
          rwa [Ψ.apply_symm_apply] at hmem)⟩
        invFun y := ⟨(Ψ y.val).val, (Ψ y.val).property, fun hT ↦ y.property
            ((hP_iff 0 y.val).mp hT)⟩
        left_inv z := Subtype.ext (by
          dsimp only; exact congrArg Subtype.val (Ψ.apply_symm_apply ⟨z.val, z.property.1⟩))
        right_inv y := Subtype.ext (Ψ.symm_apply_apply y.val)
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
  have hsym_eq : symEulerSeries X = symEulerSeries ↥{y : Realization K | y.val.support ∉ P 0} := by
    ext m
    simp only [symEulerSeries, PowerSeries.coeff_mk]
    exact Homeomorph.compactSupportEulerChar_eq (Homeomorph.symCongr e m)
  rw [hsym_eq, powerSeries_sym_simplicialComplement hbase K (P 0),
    Homeomorph.compactSupportEulerChar_eq e]

end TopCat

end PaperLib
