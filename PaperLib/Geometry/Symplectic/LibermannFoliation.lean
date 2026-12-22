module

public import PaperLib.Geometry.Symplectic.DistributionOrthogonal
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.PoissonBracket
public import TauCeti.Geometry.Symplectic.Prod.Basic
public import TauCeti.Geometry.Symplectic.Standard.Compatible

import Mathlib.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.Distribution.FlatChart
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
import TauCeti.Geometry.Symplectic.Hamiltonian.Bracket
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality

/-!
# Libermann (Symplectically Complete) Foliations

Under standard Lean axioms, this module develops Libermann (symplectically complete) foliations on
symplectic and fiberwise-nondegenerate manifolds:

1. **Libermann foliations**: `SymplecticGeometry.IsLibermannFoliation hσ F` requires the
   symplectic orthogonal distribution `hσ.distributionOrthogonal F.distribution` to be involutive.
2. **Poisson-bracket characterization**: On a boundaryless finite-dimensional symplectic manifold
   `(M, σ)`, a `C^m` foliation `F` (`2 ≤ m ≤ ∞`) is Libermann if and only if on every open set
   `U`, the Poisson bracket `{f, g}` of any two `C^m` functions leafwise constant on `U` is again
   leafwise constant on `U` (`SymplecticGeometry.isLibermannFoliation_iff_of_two_le` and
   `SymplecticGeometry.isLibermannFoliation_iff`).
3. **Rank-zero foliations and negative witness**: Every rank-zero foliation is Libermann
   (`SymplecticGeometry.IsLibermannFoliation.of_rank_zero`, witnessed on `ℝ × ℝ` by
   `SymplecticGeometry.isLibermannFoliation_bot_prod_real`), while
   `SymplecticGeometry.nonLibermannRankOneFoliation` on `(ℝ × ℝ) × (ℝ × ℝ)` provides a concrete
   rank-one foliation that fails to be Libermann.

## Main declarations

* `SymplecticGeometry.IsLibermannFoliation`
* `SymplecticGeometry.IsLibermannFoliation.isLeafwiseConstantOn_poissonBracket`
* `SymplecticGeometry.IsLibermannFoliation.isLeafwiseConstant_poissonBracket`
* `SymplecticGeometry.isLibermannFoliation_iff_of_two_le`
* `SymplecticGeometry.isLibermannFoliation_iff`
* `SymplecticGeometry.IsLibermannFoliation.of_rank_zero`
* `SymplecticGeometry.nonLibermannRankOneFoliation`
* `SymplecticGeometry.not_isLibermannFoliation_nonLibermannRankOneFoliation`

## References

* P. Libermann, *Problèmes d'équivalence et géométrie symplectique*, Astérisque 107–108 (1983),
  43–68.
* P. Libermann, C.-M. Marle, *Symplectic Geometry and Analytical Mechanics*, Reidel, 1987,
  Chapter III.
* Prosper Rosaire Mama Assandje, Frédéric Barbaresco, Romain Nimpa Pefoukeu, Michel Bertrand
  Djiadeu Ngaha, Nozah Mba Frankel, *Geometric Dissipation Structures and the Koszul Form*,
  arXiv:2609.30976 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Bundle Filter Function Module Set TauCeti TauCeti.SmoothTwoForm
open scoped ContDiff Manifold Topology

namespace SymplecticGeometry

/-! ### 1. Libermann foliations and local Hamiltonian commutators -/

section Libermann

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A foliation `F` on a fiberwise-nondegenerate manifold `(M, σ)` is a **Libermann foliation**
(or **symplectically complete**) when its symplectic orthogonal distribution
`hσ.distributionOrthogonal F.distribution` is involutive. -/
def IsLibermannFoliation {n : ℕ∞ω} [IsManifold I (n + 1) M] {k : ℕ}
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) (F : Foliation I n M k) : Prop :=
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  IsInvolutiveDistribution I (hσ.distributionOrthogonal F.distribution)

/-- Definitional unfolding of `SymplecticGeometry.IsLibermannFoliation`. -/
theorem isLibermannFoliation_def {n : ℕ∞ω} [IsManifold I (n + 1) M] {k : ℕ}
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) (F : Foliation I n M k) :
    IsLibermannFoliation hσ F =
      (let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
      IsInvolutiveDistribution I (hσ.distributionOrthogonal F.distribution)) := by
  rfl

/-- A foliation is Libermann if and only if its symplectic orthogonal distribution is involutive. -/
theorem isLibermannFoliation_iff_isInvolutiveDistribution {n : ℕ∞ω} [IsManifold I (n + 1) M]
    {k : ℕ} {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) (F : Foliation I n M k) :
    IsLibermannFoliation hσ F ↔
      (let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
      IsInvolutiveDistribution I (hσ.distributionOrthogonal F.distribution)) := by
  exact Iff.rfl

/-- Extract involutivity of `hσ.distributionOrthogonal F.distribution` from a Libermann
foliation. -/
theorem IsLibermannFoliation.isInvolutiveDistribution {n : ℕ∞ω} [IsManifold I (n + 1) M]
    {k : ℕ} {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {F : Foliation I n M k}
    (hF : IsLibermannFoliation hσ F) :
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    IsInvolutiveDistribution I (hσ.distributionOrthogonal F.distribution) := by
  exact hF

section LocalHamiltonian

variable [FiniteDimensional ℝ E]

/-- On an open set `U`, the Hamiltonian vector field of a `C^(m+1)` function (`m ≤ ∞`) is `C^m`
on `U`. -/
private theorem contMDiffOn_hamiltonianVectorField {σ : SmoothTwoForm I M}
    (hσ : σ.IsNondegenerate) {m : WithTop ℕ∞} (hm : m ≤ ∞) {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ) (m + 1) f U) :
    ContMDiffOn I I.tangent m (T% (σ.hamiltonianVectorField f)) U := by
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hflat : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (σ.flat x)) := σ.contMDiff_flat
  have hinv_flat : ContMDiffOn I (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] E)) m
      (fun x ↦ TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] E) x (σ.flat x).inverse) U :=
    ((ContMDiff.clm_bundle_inverse hflat hσ.isInvertible_flat).of_le hm).contMDiffOn
  have hmvf : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) m
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (mvfderiv I f x)) U := by
    intro x₀ hx₀
    have hfx₀ : ContMDiffAt I 𝓘(ℝ) (m + 1) f x₀ := (hf x₀ hx₀).contMDiffAt (hU.mem_nhds hx₀)
    have hd := ContMDiffAt.mfderiv (fun (_ : M) (y : M) ↦ f y) id
      (hfx₀.comp (x₀, x₀) contMDiffAt_snd) contMDiffAt_id le_rfl
    have hat : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) m
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (mvfderiv I f x)) x₀ := by
      rw [contMDiffAt_hom_bundle]
      refine ⟨contMDiffAt_id, hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)⟩
      simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
        Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
        inTangentCoordinates, TangentBundle.continuousLinearMapAt_model_space]
      rfl
    exact hat.contMDiffWithinAt
  simpa only [σ.hamiltonianVectorField_def] using hinv_flat.clm_bundle_apply hmvf

/-- On an open set `U`, if `σ` is closed and `f, g` are `C²` on `U`, then
`X_{{f, g}} = -[X_f, X_g]` at every point of `U`. -/
private theorem hamiltonianVectorField_poissonBracket_on
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) (hclosed : σ.IsClosed) {f g : M → ℝ}
    {U : Set M} (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ) 2 f U)
    (hg : ContMDiffOn I 𝓘(ℝ) 2 g U) {x : M} (hx : x ∈ U) :
    σ.hamiltonianVectorField (σ.poissonBracket f g) x =
      -VectorField.mlieBracket I (σ.hamiltonianVectorField f) (σ.hamiltonianVectorField g) x := by
  have hX := contMDiffOn_hamiltonianVectorField hσ (m := 1) (by simp) hU
    (by simpa only [one_add_one_eq_two] using hf)
  have hY := contMDiffOn_hamiltonianVectorField hσ (m := 1) (by simp) hU
    (by simpa only [one_add_one_eq_two] using hg)
  refine (hσ.isInvertible_flat x).injective (ContinuousLinearMap.ext fun v ↦ ?_)
  rw [hσ.flat_hamiltonianVectorField, map_neg, neg_apply, flat_apply,
    funext (σ.poissonBracket_def f g)]
  exact (hσ.isHamiltonianVectorField_hamiltonianVectorField f).mvfderiv_eval₂ hclosed
    (hσ.isHamiltonianVectorField_hamiltonianVectorField g)
    ((hf x hx).contMDiffAt (hU.mem_nhds hx))
    ((hg x hx).contMDiffAt (hU.mem_nhds hx))
    ((hX.mdifferentiableOn one_ne_zero x hx).mdifferentiableAt (hU.mem_nhds hx))
    ((hY.mdifferentiableOn one_ne_zero x hx).mdifferentiableAt (hU.mem_nhds hx)) v

end LocalHamiltonian

/-- For a Libermann foliation `F` on a finite-dimensional symplectic manifold `(M, σ)`, if `f` and
`g` are `C²` and leafwise constant on an open set `U`, then their Poisson bracket `{f, g}` is also
leafwise constant on `U`. -/
theorem IsLibermannFoliation.isLeafwiseConstantOn_poissonBracket [FiniteDimensional ℝ E]
    {n : ℕ∞ω} [IsManifold I (n + 1) M] {k : ℕ} {σ : SmoothTwoForm I M}
    {hσ : σ.IsNondegenerate} {F : Foliation I n M k} (hF : IsLibermannFoliation hσ F)
    (hclosed : σ.IsClosed) {f g : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ) 2 f U) (hg : ContMDiffOn I 𝓘(ℝ) 2 g U)
    (hfF : F.IsLeafwiseConstantOn f U) (hgF : F.IsLeafwiseConstantOn g U) :
    F.IsLeafwiseConstantOn (σ.poissonBracket f g) U := by
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  rw [hσ.isLeafwiseConstantOn_iff_hamiltonianVectorField_mem]
  intro x hx
  have hX : MDiff[U] (T% (σ.hamiltonianVectorField f)) :=
    (contMDiffOn_hamiltonianVectorField hσ (m := 1) (by simp) hU
      (by simpa only [one_add_one_eq_two] using hf)).mdifferentiableOn one_ne_zero
  have hY : MDiff[U] (T% (σ.hamiltonianVectorField g)) :=
    (contMDiffOn_hamiltonianVectorField hσ (m := 1) (by simp) hU
      (by simpa only [one_add_one_eq_two] using hg)).mdifferentiableOn one_ne_zero
  have hmem := hF.isInvolutiveDistribution.mlieBracket_mem hU hX hY
    ((hσ.isLeafwiseConstantOn_iff_hamiltonianVectorField_mem F f U).1 hfF)
    ((hσ.isLeafwiseConstantOn_iff_hamiltonianVectorField_mem F g U).1 hgF) hx
  rw [hamiltonianVectorField_poissonBracket_on hσ hclosed hU hf hg hx]
  exact (hσ.distributionOrthogonal F.distribution x).neg_mem hmem

/-- For a Libermann foliation `F` on a finite-dimensional symplectic manifold `(M, σ)`, the Poisson
bracket of two global `C²` leafwise-constant functions is leafwise constant. -/
theorem IsLibermannFoliation.isLeafwiseConstant_poissonBracket [FiniteDimensional ℝ E]
    {n : ℕ∞ω} [IsManifold I (n + 1) M] {k : ℕ} {σ : SmoothTwoForm I M}
    {hσ : σ.IsNondegenerate} {F : Foliation I n M k} (hF : IsLibermannFoliation hσ F)
    (hclosed : σ.IsClosed) {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hg : ContMDiff I 𝓘(ℝ) 2 g) (hfF : F.IsLeafwiseConstant f)
    (hgF : F.IsLeafwiseConstant g) :
    F.IsLeafwiseConstant (σ.poissonBracket f g) := by
  rw [← Foliation.isLeafwiseConstantOn_univ]
  exact hF.isLeafwiseConstantOn_poissonBracket hclosed isOpen_univ hf.contMDiffOn hg.contMDiffOn
    (hfF.isLeafwiseConstantOn univ) (hgF.isLeafwiseConstantOn univ)

/-- **Poisson-bracket characterization of Libermann foliations** for `C^m` foliations (`2 ≤ m`):
on a boundaryless finite-dimensional symplectic manifold `(M, σ)`, `F` is Libermann if and only if
on every open set `U`, the Poisson bracket of any two `C^m` functions leafwise constant on `U` is
again leafwise constant on `U`. -/
theorem isLibermannFoliation_iff_of_two_le [FiniteDimensional ℝ E] [BoundarylessManifold I M]
    {m : ℕ∞} (hm : 2 ≤ m) [IsManifold I ((m : ℕ∞ω) + 1) M] {k : ℕ} {σ : SmoothTwoForm I M}
    (hσ : σ.IsNondegenerate) (hclosed : σ.IsClosed) (F : Foliation I m M k) :
    IsLibermannFoliation hσ F ↔
      ∀ (U : Set M), IsOpen U → ∀ (f g : M → ℝ),
        ContMDiffOn I 𝓘(ℝ) m f U → ContMDiffOn I 𝓘(ℝ) m g U →
        F.IsLeafwiseConstantOn f U → F.IsLeafwiseConstantOn g U →
        F.IsLeafwiseConstantOn (σ.poissonBracket f g) U := by
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hm2 : (2 : ℕ∞ω) ≤ m := WithTop.coe_le_coe.2 hm
  have hm1 : (1 : ℕ∞) ≤ m := le_trans (by decide) hm
  have hm1' : (1 : ℕ∞ω) ≤ m := WithTop.coe_le_coe.2 hm1
  have hm_inf : (m : ℕ∞ω) + 1 ≤ ∞ := by
    have : m + 1 ≤ (⊤ : ℕ∞) := le_top
    exact_mod_cast this
  refine ⟨fun hF U hU f g hf hg hfF hgF ↦ ?_, fun hPB ↦ ?_⟩
  · exact hF.isLeafwiseConstantOn_poissonBracket hclosed hU (hf.of_le hm2) (hg.of_le hm2) hfF hgF
  · rw [isLibermannFoliation_iff_isInvolutiveDistribution, isInvolutiveDistribution_iff]
    intro O hO V W hV hW hVO hWO x₀ hx₀
    obtain ⟨Φ, W₀, hU, hx₀U, hdimW, hΦ, hflat, hinj⟩ :=
      F.isInvolutiveDistribution.exists_flatChart_extend hm1 hm_inf F.isContMDiffDistribution
        (BoundarylessManifold.isInteriorPoint (I := I) (x := x₀))
    let r := finrank ℝ E - k
    have hrankQ : finrank ℝ (E ⧸ W₀) = r := by
      rw [Submodule.finrank_quotient, hdimW]
    let qEquiv : (E ⧸ W₀) ≃ₗ[ℝ] (Fin r → ℝ) :=
      LinearEquiv.ofFinrankEq (E ⧸ W₀) (Fin r → ℝ) (by rw [hrankQ, Module.finrank_fin_fun])
    let α : Fin r → E →L[ℝ] ℝ := fun i ↦
      ((LinearMap.proj i).comp (qEquiv.toLinearMap.comp W₀.mkQ)).toContinuousLinearMap
    let f : Fin r → M → ℝ := fun i z ↦ α i (Φ z)
    have hf_cont : ∀ i : Fin r, ContMDiffOn I 𝓘(ℝ) m (f i) Φ.source := fun i ↦
      (α i).contDiff.contMDiff.comp_contMDiffOn hΦ
    have hf_leaf : ∀ i : Fin r, F.IsLeafwiseConstantOn (f i) Φ.source := by
      intro i
      rw [TauCeti.Foliation.isLeafwiseConstantOn_def]
      intro z hz v hv
      have hΦd : MDiffAt Φ z := ((hΦ z hz).contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt
        (ne_of_gt (lt_of_lt_of_le zero_lt_one hm1'))
      have hvW : mfderiv I 𝓘(ℝ, E) Φ z v ∈ W₀ := by
        rw [← hflat z hz]
        exact Submodule.mem_map_of_mem hv
      have hmkQ : W₀.mkQ (mfderiv I 𝓘(ℝ, E) Φ z v) = 0 := (Submodule.mkQ_apply W₀ _).trans
        ((Submodule.Quotient.mk_eq_zero W₀).2 hvW)
      change mvfderiv I (α i ∘ Φ) z v = 0
      rw [(α i).mvfderiv_comp_apply hΦd v]
      change qEquiv (W₀.mkQ (mfderiv I 𝓘(ℝ, E) Φ z v)) i = 0
      rw [hmkQ, map_zero, Pi.zero_apply]
    let X : Fin r → Π z : M, TangentSpace I z := fun i ↦ σ.hamiltonianVectorField (f i)
    have hli : ∀ z ∈ Φ.source, LinearIndependent ℝ (X · z) := by
      intro z hz
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hflat0 : σ.flat z (∑ j, c j • X j z) = 0 := by
        rw [hc, map_zero]
      have hΦd : MDiffAt Φ z := ((hΦ z hz).contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt
        (ne_of_gt (lt_of_lt_of_le zero_lt_one hm1'))
      have hΦsurj : Function.Surjective (mfderiv I 𝓘(ℝ, E) Φ z) := by
        have hfin : finrank ℝ (TangentSpace I z) = finrank ℝ E := finrank_tangentSpace z
        exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 (hinj z hz)
      have hα0 : ∑ j, c j • (α j : E →ₗ[ℝ] ℝ) = 0 := by
        ext w
        obtain ⟨v, rfl⟩ := hΦsurj w
        let u : E := mfderiv I 𝓘(ℝ, E) Φ z v
        have hmvf : ∀ j, mvfderiv I (f j) z v = α j u := fun j ↦
          (α j).mvfderiv_comp_apply hΦd v
        have hv := DFunLike.congr_fun hflat0 v
        simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hσ.flat_hamiltonianVectorField,
          zero_apply, X, hmvf] at hv
        change (∑ j, c j • (α j : E →ₗ[ℝ] ℝ)) u = 0
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
          smul_eq_mul]
        exact hv
      obtain ⟨w, hw⟩ := (qEquiv.surjective.comp W₀.mkQ_surjective)
        (Pi.single (M := fun _ : Fin r ↦ ℝ) i (1 : ℝ))
      have hw0 := LinearMap.congr_fun hα0 w
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
        smul_eq_mul, LinearMap.zero_apply] at hw0
      have hαw : ∀ j : Fin r, α j w = Pi.single (M := fun _ : Fin r ↦ ℝ) i (1 : ℝ) j :=
        fun j ↦ congr_fun hw j
      simp [hαw] at hw0
      simpa [Pi.single_apply] using hw0
    have hX_frame : IsDistributionFrameOn I 1 (hσ.distributionOrthogonal F.distribution) X
        Φ.source := by
      refine ⟨fun i ↦ ?_, fun {z} hz ↦ hli z hz, fun {z} hz ↦ ?_⟩
      · exact (contMDiffOn_hamiltonianVectorField hσ (m := 1) (by simp) hU
          ((hf_cont i).of_le hm2)).mono Subset.rfl
      · have hle : Submodule.span ℝ (range (X · z)) ≤
            hσ.distributionOrthogonal F.distribution z := by
          rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          exact (hσ.isLeafwiseConstantOn_iff_hamiltonianVectorField_mem F (f i) Φ.source).1
            (hf_leaf i) z hz
        refine Submodule.eq_of_le_of_finrank_eq hle ?_
        rw [finrank_span_eq_card (hli z hz), Fintype.card_fin,
          hσ.finrank_distributionOrthogonal, F.finrank_distribution z]
    let OU := O ∩ Φ.source
    have hOU : IsOpen OU := hO.inter hU
    have hx₀OU : x₀ ∈ OU := ⟨hx₀, hx₀U⟩
    have hOU_nhds : OU ∈ 𝓝 x₀ := hOU.mem_nhds hx₀OU
    have hX_OU : IsDistributionFrameOn I 1 (hσ.distributionOrthogonal F.distribution) X OU :=
      hX_frame.mono inter_subset_right
    obtain ⟨a, ha, hVa⟩ := hX_OU.exists_mdifferentiableAt_coeff le_rfl hOU_nhds
      ((hV x₀ hx₀).mdifferentiableAt (hO.mem_nhds hx₀))
      (eventually_of_mem hOU_nhds fun z hz ↦ hVO z hz.1)
    obtain ⟨b, hb, hWb⟩ := hX_OU.exists_mdifferentiableAt_coeff le_rfl hOU_nhds
      ((hW x₀ hx₀).mdifferentiableAt (hO.mem_nhds hx₀))
      (eventually_of_mem hOU_nhds fun z hz ↦ hWO z hz.1)
    have hV_eq : V =ᶠ[𝓝 x₀] (∑ i, a i • X i) := by
      filter_upwards [hVa] with z hz
      rw [hz]
      symm
      exact Finset.sum_apply z Finset.univ (fun i ↦ a i • X i)
    have hW_eq : W =ᶠ[𝓝 x₀] (∑ j, b j • X j) := by
      filter_upwards [hWb] with z hz
      rw [hz]
      symm
      exact Finset.sum_apply z Finset.univ (fun j ↦ b j • X j)
    have hbr : VectorField.mlieBracket I V W x₀ =
        VectorField.mlieBracket I (∑ i, a i • X i) (∑ j, b j • X j) x₀ := by
      rw [← VectorField.mlieBracketWithin_univ, ← VectorField.mlieBracketWithin_univ]
      exact hV_eq.mlieBracketWithin_vectorField_eq_nhds hW_eq
    rw [hbr]
    refine mlieBracket_sum_smul_mem
      (fun i _ ↦ ((hX_frame.contMDiffOn i).mdifferentiableOn one_ne_zero x₀ hx₀U).mdifferentiableAt
        (hU.mem_nhds hx₀U))
      (fun i _ ↦ hX_frame.isSubbundleFrameOn.apply_mem i hx₀U)
      (fun i _ j _ ↦ ?_) (fun i _ ↦ ha i) (fun j _ ↦ hb j)
    have hPBij := hPB Φ.source hU (f i) (f j) (hf_cont i) (hf_cont j) (hf_leaf i) (hf_leaf j)
    have hmemij := (hσ.isLeafwiseConstantOn_iff_hamiltonianVectorField_mem F
      (σ.poissonBracket (f i) (f j)) Φ.source).1 hPBij x₀ hx₀U
    rw [hamiltonianVectorField_poissonBracket_on hσ hclosed hU
      ((hf_cont i).of_le hm2) ((hf_cont j).of_le hm2) hx₀U] at hmemij
    exact neg_mem_iff.1 hmemij

/-- **Poisson-bracket characterization of Libermann foliations** for smooth (`C^∞`) foliations:
on a boundaryless finite-dimensional symplectic manifold `(M, σ)`, a smooth foliation `F` is
Libermann if and only if on every open set `U`, the Poisson bracket of any two smooth functions
leafwise constant on `U` is again leafwise constant on `U`. -/
theorem isLibermannFoliation_iff [FiniteDimensional ℝ E] [BoundarylessManifold I M]
    [IsManifold I (∞ + 1) M] {k : ℕ} {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    (hclosed : σ.IsClosed) (F : Foliation I ∞ M k) :
    IsLibermannFoliation hσ F ↔
      ∀ (U : Set M), IsOpen U → ∀ (f g : M → ℝ),
        ContMDiffOn I 𝓘(ℝ) ∞ f U → ContMDiffOn I 𝓘(ℝ) ∞ g U →
        F.IsLeafwiseConstantOn f U → F.IsLeafwiseConstantOn g U →
        F.IsLeafwiseConstantOn (σ.poissonBracket f g) U :=
  isLibermannFoliation_iff_of_two_le (m := ⊤) (by decide) hσ hclosed F

/-- Every rank-zero foliation on a manifold modelled on a finite-dimensional space is Libermann:
its symplectic orthogonal distribution is the entire tangent bundle, which is involutive. -/
theorem IsLibermannFoliation.of_rank_zero [FiniteDimensional ℝ E] {n : ℕ∞ω}
    [IsManifold I (n + 1) M] {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    (F : Foliation I n M 0) :
    IsLibermannFoliation hσ F := by
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  rw [isLibermannFoliation_iff_isInvolutiveDistribution]
  have hbot : F.distribution = fun _ : M ↦ ⊥ := by
    funext x
    exact Submodule.finrank_eq_zero.1 (F.finrank_distribution x)
  rw [hbot, hσ.distributionOrthogonal_bot]
  exact isInvolutiveDistribution_top

end Libermann

/-! ### 2. Rank-zero witness and non-Libermann rank-one counterexample -/

section Witnesses

/-- The rank-zero foliation on `ℝ × ℝ` is Libermann for `stdSymplecticForm.constSmooth`. -/
theorem isLibermannFoliation_bot_prod_real :
    IsLibermannFoliation
      (SymplecticForm.isSymplectic_constSmooth (stdSymplecticForm (V := ℝ))).isNondegenerate
      (Foliation.ofSubmodule (⊥ : Submodule ℝ (ℝ × ℝ)) (n := ∞) (by simp)) := by
  let F₀ := Foliation.ofSubmodule (⊥ : Submodule ℝ (ℝ × ℝ)) (n := ∞) (by simp)
  change IsLibermannFoliation _ F₀
  rw [isLibermannFoliation_iff_isInvolutiveDistribution]
  have hdist : F₀.distribution = fun _ : ℝ × ℝ ↦ ⊥ :=
    funext fun x ↦ Foliation.ofSubmodule_distribution _ _ x
  rw [hdist, SmoothTwoForm.IsNondegenerate.distributionOrthogonal_bot]
  exact isInvolutiveDistribution_top

/-- **Negative witness (non-Libermann rank-one foliation).** On `(ℝ × ℝ) × (ℝ × ℝ)` equipped with
`(stdSymplecticForm.prod stdSymplecticForm).constSmooth`, the rank-one foliation spanned by
`X(p) = ((1, 0), (0, p.1.1))` admits smooth leafwise-constant functions
`f(p) = p.1.2` and `g(p) = p.2.2 - 2⁻¹ * p.1.1 ^ 2` whose Poisson bracket `{f, g}(p) = p.1.1`
is not leafwise constant; hence this foliation is not Libermann. -/
def nonLibermannRankOneFoliation :
    Foliation 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) ∞ ((ℝ × ℝ) × (ℝ × ℝ)) 1 where
  one_le := by simp
  distribution p := ℝ ∙ (((1, 0), (0, p.1.1)) : (ℝ × ℝ) × (ℝ × ℝ))
  isContMDiffDistribution := by
    let X : Fin 1 → Π p : (ℝ × ℝ) × (ℝ × ℝ), TangentSpace 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) p :=
      fun _ p ↦ (((1, 0), (0, p.1.1)) : (ℝ × ℝ) × (ℝ × ℝ))
    refine IsDistributionFrameOn.isContMDiffDistribution (X := X) ⟨fun i ↦ ?_, fun {p} _ ↦ ?_,
      fun {p} _ ↦ ?_⟩
    · rw [contMDiffOn_vectorSpace_iff_contDiffOn]
      exact ((contDiff_const.prodMk contDiff_const).prodMk
        (contDiff_const.prodMk (contDiff_fst.comp contDiff_fst))).contDiffOn
    · refine LinearIndependent.of_subsingleton (0 : Fin 1) fun h ↦ ?_
      have h1 := congrArg (fun v : (ℝ × ℝ) × (ℝ × ℝ) ↦ v.1.1) h
      change (1 : ℝ) = 0 at h1
      exact one_ne_zero h1
    · have hrange : range (X · p) =
          {(((1, 0), (0, p.1.1)) : TangentSpace 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) p)} :=
        Set.range_const
      rw [hrange]
  isInvolutiveDistribution := by
    intro _
    rw [isInvolutiveDistribution_iff]
    intro U hU V W hV hW hVD hWD p hp
    let V' : ((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ)) := V
    let W' : ((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ)) := W
    let a : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q ↦ (V' q).1.1
    let b : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q ↦ (W' q).1.1
    have ha_eq : ∀ q ∈ U, V' q = a q • (((1, 0), (0, q.1.1)) : (ℝ × ℝ) × (ℝ × ℝ)) := by
      intro q hq
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hVD q hq)
      have hVq : V' q = c • (((1, 0), (0, q.1.1)) : (ℝ × ℝ) × (ℝ × ℝ)) := hc.symm
      have hca : a q = c := by
        dsimp only [a]
        rw [hVq]
        exact mul_one c
      rw [hca, hVq]
    have hb_eq : ∀ q ∈ U, W' q = b q • (((1, 0), (0, q.1.1)) : (ℝ × ℝ) × (ℝ × ℝ)) := by
      intro q hq
      obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 (hWD q hq)
      have hWq : W' q = d • (((1, 0), (0, q.1.1)) : (ℝ × ℝ) × (ℝ × ℝ)) := hd.symm
      have hdb : b q = d := by
        dsimp only [b]
        rw [hWq]
        exact mul_one d
      rw [hdb, hWq]
    have hVd : DifferentiableAt ℝ V' p :=
      (mdifferentiableOn_vectorSpace_iff_differentiableOn.1 hV).differentiableAt (hU.mem_nhds hp)
    have hWd : DifferentiableAt ℝ W' p :=
      (mdifferentiableOn_vectorSpace_iff_differentiableOn.1 hW).differentiableAt (hU.mem_nhds hp)
    have had : DifferentiableAt ℝ a p :=
      differentiableAt_fst.comp p (differentiableAt_fst.comp p hVd)
    have hbd : DifferentiableAt ℝ b p :=
      differentiableAt_fst.comp p (differentiableAt_fst.comp p hWd)
    let X₀ : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := fun q ↦ ((1, 0), (0, q.1.1))
    have hXd : DifferentiableAt ℝ X₀ p :=
      ((differentiableAt_const _).prodMk (differentiableAt_const _)).prodMk
        ((differentiableAt_const _).prodMk (differentiableAt_fst.comp p differentiableAt_fst))
    have hV_ev : V' =ᶠ[𝓝 p] fun q ↦ a q • X₀ q := eventually_of_mem (hU.mem_nhds hp) ha_eq
    have hW_ev : W' =ᶠ[𝓝 p] fun q ↦ b q • X₀ q := eventually_of_mem (hU.mem_nhds hp) hb_eq
    have hfV : HasFDerivAt (fun q ↦ a q • X₀ q)
        (a p • fderiv ℝ X₀ p + (fderiv ℝ a p).smulRight (X₀ p)) p :=
      had.hasFDerivAt.smul hXd.hasFDerivAt
    have hfW : HasFDerivAt (fun q ↦ b q • X₀ q)
        (b p • fderiv ℝ X₀ p + (fderiv ℝ b p).smulRight (X₀ p)) p :=
      hbd.hasFDerivAt.smul hXd.hasFDerivAt
    have hbr' : VectorField.mlieBracket 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) V W p =
        VectorField.lieBracket ℝ V W p :=
      congrFun VectorField.mlieBracket_eq_lieBracket p
    have hbr : VectorField.mlieBracket 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) V W p =
        (b p • fderiv ℝ X₀ p + (fderiv ℝ b p).smulRight (X₀ p)) (a p • X₀ p) -
        (a p • fderiv ℝ X₀ p + (fderiv ℝ a p).smulRight (X₀ p)) (b p • X₀ p) := by
      rw [hbr']
      change fderiv ℝ W' p (V' p) - fderiv ℝ V' p (W' p) = _
      rw [hV_ev.fderiv_eq, hW_ev.fderiv_eq, hV_ev.eq_of_nhds, hW_ev.eq_of_nhds,
        hfV.fderiv, hfW.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at hbr
    have hcalc : (b p • fderiv ℝ X₀ p (a p • X₀ p) + fderiv ℝ b p (a p • X₀ p) • X₀ p) -
        (a p • fderiv ℝ X₀ p (b p • X₀ p) + fderiv ℝ a p (b p • X₀ p) • X₀ p) =
        (a p * fderiv ℝ b p (X₀ p) - b p * fderiv ℝ a p (X₀ p)) • X₀ p := by
      simp only [map_smul, smul_smul, mul_comm (a p) (b p)]
      module
    have hmem : (a p * fderiv ℝ b p (X₀ p) - b p * fderiv ℝ a p (X₀ p)) • X₀ p ∈
        (ℝ ∙ (((1, 0), (0, p.1.1)) : (ℝ × ℝ) × (ℝ × ℝ))) :=
      Submodule.mem_span_singleton.2 ⟨_, rfl⟩
    exact (hbr.trans hcalc) ▸ hmem

/-- `nonLibermannRankOneFoliation` is not a Libermann foliation for
`(stdSymplecticForm.prod stdSymplecticForm).constSmooth`. -/
theorem not_isLibermannFoliation_nonLibermannRankOneFoliation :
    let omegaProd := (stdSymplecticForm (V := ℝ)).prod (stdSymplecticForm (V := ℝ))
    ¬ IsLibermannFoliation
        (SymplecticForm.isSymplectic_constSmooth omegaProd).isNondegenerate
        nonLibermannRankOneFoliation := by
  intro omegaProd hLib
  let hsymp := SymplecticForm.isSymplectic_constSmooth omegaProd
  let f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦ p.1.2
  let g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦ p.2.2 - (2⁻¹ : ℝ) * p.1.1 ^ 2
  let fst1 : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ) := ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)
  let fst2 : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let snd1 : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ) := ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)
  let snd2 : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfd : ∀ p, HasFDerivAt f (snd2.comp fst1) p := fun p ↦
    snd2.hasFDerivAt.comp p fst1.hasFDerivAt
  have hgd (p : (ℝ × ℝ) × (ℝ × ℝ)) : HasFDerivAt g _ p :=
    (snd2.hasFDerivAt.comp p snd1.hasFDerivAt).sub
      (((fst2.hasFDerivAt.comp p fst1.hasFDerivAt).pow 2).const_smul (2⁻¹ : ℝ))
  have hf_cont : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) 𝓘(ℝ) 2 f :=
    (contDiff_snd.comp contDiff_fst).contMDiff
  have hg_cont : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) 𝓘(ℝ) 2 g :=
    ((contDiff_snd.comp contDiff_snd).sub
      (contDiff_const.mul ((contDiff_fst.comp contDiff_fst).pow 2))).contMDiff
  have hf_leaf : nonLibermannRankOneFoliation.IsLeafwiseConstant f := by
    rw [TauCeti.Foliation.isLeafwiseConstant_def]
    intro p v hv
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hv
    rw [← hc, mvfderiv_eq_fderiv_apply, (hfd p).fderiv]
    change snd2 (fst1 (c • (((1, 0), (0, p.1.1)) : (ℝ × ℝ) × (ℝ × ℝ)))) = 0
    simp [fst1, snd2]
  have hg_leaf : nonLibermannRankOneFoliation.IsLeafwiseConstant g := by
    rw [TauCeti.Foliation.isLeafwiseConstant_def]
    intro p v hv
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hv
    rw [← hc, mvfderiv_eq_fderiv_apply, (hgd p).fderiv]
    change (snd2 (snd1 (c • (((1, 0), (0, p.1.1)) : (ℝ × ℝ) × (ℝ × ℝ)))) -
      2⁻¹ * ((2 • (fst2 (fst1 p)) ^ (2 - 1)) *
        fst2 (fst1 (c • (((1, 0), (0, p.1.1)) : (ℝ × ℝ) × (ℝ × ℝ)))))) = 0
    simp only [fst1, fst2, snd1, snd2, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Prod.smul_mk, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      Nat.add_one_sub_one, pow_one]
    ring
  have hPB := hLib.isLeafwiseConstant_poissonBracket hsymp.isClosed hf_cont hg_cont hf_leaf hg_leaf
  have hXf : ∀ p, omegaProd.hamiltonianVectorField f p =
      (((1, 0), (0, 0)) : (ℝ × ℝ) × (ℝ × ℝ)) := by
    intro p
    rw [eq_comm, SymplecticForm.eq_hamiltonianVectorField_iff]
    intro v
    rcases v with ⟨⟨v11, v12⟩, ⟨v21, v22⟩⟩
    rw [(hfd p).fderiv]
    simp [omegaProd, stdSymplecticForm_apply, fst1, snd2]
  have hXg : ∀ p, omegaProd.hamiltonianVectorField g p =
      (((0, p.1.1), (1, 0)) : (ℝ × ℝ) × (ℝ × ℝ)) := by
    intro p
    rw [eq_comm, SymplecticForm.eq_hamiltonianVectorField_iff]
    intro v
    rcases v with ⟨⟨v11, v12⟩, ⟨v21, v22⟩⟩
    rw [(hgd p).fderiv]
    change omegaProd (((0, p.1.1), (1, 0)) : (ℝ × ℝ) × (ℝ × ℝ)) ((v11, v12), (v21, v22)) =
      snd2 (snd1 (((v11, v12), (v21, v22)) : (ℝ × ℝ) × (ℝ × ℝ))) -
        2⁻¹ * ((2 • (fst2 (fst1 p)) ^ (2 - 1)) *
          fst2 (fst1 (((v11, v12), (v21, v22)) : (ℝ × ℝ) × (ℝ × ℝ))))
    simp only [omegaProd, SymplecticForm.prod_apply, stdSymplecticForm_apply, RCLike.inner_apply,
      conj_trivial, mul_zero, zero_sub, fst1, fst2, snd1, snd2, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hPB_eq : omegaProd.constSmooth.poissonBracket f g =
      fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.1.1 := by
    rw [SymplecticForm.poissonBracket_constSmooth]
    funext p
    dsimp only [omegaProd]
    rw [SymplecticForm.poissonBracket_def, hXf p, hXg p, SymplecticForm.prod_apply,
      stdSymplecticForm_apply, stdSymplecticForm_apply]
    simp
  let p₀ : (ℝ × ℝ) × (ℝ × ℝ) := 0
  let v₀ : TangentSpace 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) p₀ := (((1, 0), (0, 0)) : (ℝ × ℝ) × (ℝ × ℝ))
  have hv0 : v₀ ∈ nonLibermannRankOneFoliation.distribution p₀ :=
    Submodule.mem_span_singleton.2 ⟨1, one_smul ℝ _⟩
  have h0 := hPB.apply hv0
  have h1d : HasFDerivAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ q.1.1) (fst2.comp fst1) p₀ :=
    fst2.hasFDerivAt.comp p₀ fst1.hasFDerivAt
  rw [hPB_eq, mvfderiv_eq_fderiv_apply, h1d.fderiv] at h0
  change fst2 (fst1 (((1, 0), (0, 0)) : (ℝ × ℝ) × (ℝ × ℝ))) = 0 at h0
  exact one_ne_zero h0

end Witnesses

end SymplecticGeometry
