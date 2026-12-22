module

public import PaperLib.Analysis.CoronaCauchyBeltrami.RiemannUniformization
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Geometry.Polygon.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Order
public import TauCeti.Analysis.Contour.Residue.Basic

import PaperLib.Analysis.CoronaCauchyBeltrami.TransitiveAut
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Topology.Compactification.OnePoint.Sphere
import TauCeti.Algebra.Module.ZLattice.Quotient
import TauCeti.AlgebraicTopology.FundamentalGroup.Product
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.Analysis.Complex.Conformal.EntireInjection
import TauCeti.Analysis.Contour.Cycle.Polygon
import TauCeti.Analysis.Contour.Cycle.Residue
import TauCeti.Analysis.Contour.Winding.Number.Segment.Bounds
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Instances.OnePoint.Automorphism
import TauCeti.Geometry.Manifold.Instances.UniversalCover
import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Geometry.Manifold.Topology

/-!
# Complex Torus Uniformization, Principal Divisors, and Doubly-Periodic Residues

This module establishes three reusable complex-analytic and Riemann-surface pillars used in the
conformal geometry of tori and Euclidean cone surfaces:

1. **Uniformization of compact Riemann surfaces with abelian fundamental group**
   (`Complex.exists_biholomorph_markedComplexTorus_of_comm_fundamentalGroup`,
   `Complex.exists_biholomorph_markedComplexTorus_of_homeomorph_torus`): every non-simply-connected
   compact connected Hausdorff second-countable Riemann surface with commutative fundamental group
   — in particular every Riemann surface homeomorphic to `Circle × Circle` — is biholomorphic to a
   marked complex torus `Complex.MarkedComplexTorus τ` for some `τ : ℍ`.
2. **Non-principality of `[p₁] - [p₂]` on non-spherical compact Riemann surfaces**
   (`TauCeti.RiemannSurface.nonempty_homeomorph_sphere_of_degree_one`,
   `TauCeti.RiemannSurface.not_exists_meromorphicOn_single_zero_pole`,
   `TauCeti.RiemannSurface.not_exists_meromorphic_principalDivisor_ofPoint_sub_ofPoint`,
   `Complex.not_isPrincipal_ofPoint_sub_ofPoint_markedComplexTorus`): a degree-one finite
   holomorphic map to `OnePoint ℂ` yields a homeomorphism, so on any compact connected Hausdorff
   Riemann surface not homeomorphic to `OnePoint ℂ` (in particular any
   `Complex.MarkedComplexTorus`), no divisor `[p₁] - [p₂]` with `p₁ ≠ p₂` is principal.
3. **Doubly-periodic Cauchy residue theorem on a fundamental parallelogram**
   (`Complex.periodParallelogram`, `Complex.openPeriodParallelogram`,
   `Complex.sum_residue_eq_zero_of_periodic_periodLattice`,
   `Complex.not_exists_periodic_single_simple_pole`): for any meromorphic function `f : ℂ → ℂ`
   doubly periodic with respect to `Complex.periodLattice τ`, the sum of its residues over all poles
   in any shifted fundamental parallelogram whose boundary avoids the poles is zero; in particular,
   no doubly-periodic meromorphic function has a unique simple pole modulo
   `Complex.periodLattice τ`.

## Main declarations

- `Complex.exists_biholomorph_markedComplexTorus_of_comm_fundamentalGroup`,
  `Complex.exists_biholomorph_markedComplexTorus_of_homeomorph_torus`
- `TauCeti.RiemannSurface.nonempty_homeomorph_sphere_of_degree_one`,
  `TauCeti.RiemannSurface.not_exists_meromorphicOn_single_zero_pole`,
  `TauCeti.RiemannSurface.not_exists_units_principalDivisor_ofPoint_sub_ofPoint`,
  `TauCeti.RiemannSurface.not_exists_meromorphic_principalDivisor_ofPoint_sub_ofPoint`,
  `Complex.not_isPrincipal_ofPoint_sub_ofPoint_markedComplexTorus`
- `Complex.periodParallelogram`, `Complex.openPeriodParallelogram`,
  `Complex.center_mem_openPeriodParallelogram`, `Complex.self_notMem_openPeriodParallelogram`,
  `Complex.sum_residue_eq_zero_of_periodic_periodLattice`,
  `Complex.not_exists_periodic_single_simple_pole`
-/

public section

open Filter Function OnePoint Set Topology
open scoped ContDiff Manifold MatrixGroups UpperHalfPlane

/-! ### Pillar A: Uniformization of Compact Riemann Surfaces with Abelian Fundamental Group -/

namespace Complex

section TorusUniformization

private lemma small_of_chartedSpace_complex {U : Type*} [TopologicalSpace U]
    [ChartedSpace ℂ U] [SecondCountableTopology U] : Small.{0} U := by
  classical
  obtain ⟨t, ht_count, ht_cover⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun x : U ↦ (chartAt ℂ x).source)
      (fun x ↦ (chartAt ℂ x).open_source)
  have huniv : ⋃ x ∈ t, (chartAt ℂ x).source = Set.univ :=
    ht_cover.trans (Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨x, mem_chart_source ℂ x⟩)
  choose c hc_t hc_src using fun u : U ↦
    (by simpa [Set.mem_iUnion] using (huniv ▸ Set.mem_univ u : u ∈ ⋃ x ∈ t, (chartAt ℂ x).source) :
      ∃ x ∈ t, u ∈ (chartAt ℂ x).source)
  have : Countable t := ht_count.to_subtype
  have : Small.{0} t := small_of_injective (exists_injective_nat t).choose_spec
  refine small_of_injective (f := fun u : U ↦ ((⟨c u, hc_t u⟩ : t), chartAt ℂ (c u) u)) fun u v h ↦
    ?_
  have hcu : c u = c v := congrArg (fun p : t × ℂ ↦ p.1.val) h
  exact (chartAt ℂ (c u)).injOn (hc_src u) (hcu ▸ hc_src v)
    (by simpa [hcu] using congrArg Prod.snd h)

private theorem uniformization_simplyConnected_univPoly {U : Type*} [TopologicalSpace U]
    [ChartedSpace ℂ U] [IsManifold 𝓘(ℂ) ω U] [T2Space U] [SecondCountableTopology U]
    [SimplyConnectedSpace U] :
    Nonempty (U ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) ∨
    Nonempty (U ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ) ∨
    Nonempty (U ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ) := by
  have : Small.{0} U := small_of_chartedSpace_complex
  let U' : Type := Shrink.{0} U
  let e_eqv : U' ≃ U := (equivShrink U).symm
  let _ : TopologicalSpace U' := TopologicalSpace.induced e_eqv inferInstance
  let e_homeo : U' ≃ₜ U :=
    { toEquiv := e_eqv, continuous_toFun := continuous_induced_dom
      continuous_invFun := continuous_induced_rng.mpr <| by
        rw [show (⇑e_eqv) ∘ e_eqv.invFun = id from funext e_eqv.apply_symm_apply]
        exact continuous_id }
  let _ : ChartedSpace ℂ U' := e_homeo.pullbackChartedSpace (H := ℂ)
  have _ : IsManifold 𝓘(ℂ) ω U' := e_homeo.pullback_isManifold 𝓘(ℂ) ω
  have _ : T2Space U' := e_homeo.isEmbedding.t2Space
  have _ : SecondCountableTopology U' := e_homeo.isInducing.secondCountableTopology
  have _ : SimplyConnectedSpace U' :=
    e_homeo.toHomotopyEquiv.simplyConnectedSpace_iff.mpr inferInstance
  let e_diff : U' ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ U := e_homeo.pullbackDiffeomorph 𝓘(ℂ) ω
  rcases poincareKoebe_uniformization U'
    (TopologicalSpace.isSimplyConnectedSpace_of_simplyConnectedSpace U') with h | h | h
  · obtain ⟨e⟩ := h; exact Or.inl ⟨e_diff.symm.trans e⟩
  · obtain ⟨e⟩ := h; exact Or.inr (Or.inl ⟨e_diff.symm.trans e⟩)
  · obtain ⟨e⟩ := h; exact Or.inr (Or.inr ⟨e_diff.symm.trans e⟩)

private noncomputable def deckBiholomorph {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [LocallyPathConnectedSpace S] [TauCeti.SemilocallySimplyConnectedSpace S]
    (x₀ : S) (γ : FundamentalGroup S x₀) :
    TauCeti.UniversalCover x₀ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ TauCeti.UniversalCover x₀ where
  toEquiv := MulAction.toPerm γ
  contMDiff_toFun := (TauCeti.UniversalCover.contMDiff_iff (x₀ := x₀)).mpr
    ⟨continuous_const_smul γ, by
      rw [show TauCeti.UniversalCover.proj ∘ ⇑(MulAction.toPerm γ) = TauCeti.UniversalCover.proj
        from funext (TauCeti.UniversalCover.proj_smul γ)]
      exact TauCeti.UniversalCover.contMDiff_proj x₀⟩
  contMDiff_invFun := (TauCeti.UniversalCover.contMDiff_iff (x₀ := x₀)).mpr
    ⟨continuous_const_smul γ⁻¹, by
      rw [show TauCeti.UniversalCover.proj ∘ ⇑(MulAction.toPerm γ).symm =
        TauCeti.UniversalCover.proj from funext (TauCeti.UniversalCover.proj_smul γ⁻¹)]
      exact TauCeti.UniversalCover.contMDiff_proj x₀⟩

private lemma isBounded_range_of_isQuotientMap_compact {X S : Type*} [TopologicalSpace X]
    [TopologicalSpace S] [CompactSpace S] {p : X → S} (hp : IsQuotientMap p)
    {φ : X → ℝ} (hφ : Continuous φ) (hinv : ∀ x y, p x = p y → φ x = φ y) :
    Bornology.IsBounded (Set.range φ) := by
  let g : S → ℝ := fun s ↦ φ (Function.surjInv hp.surjective s)
  have hgp : g ∘ p = φ := funext fun x ↦ hinv _ _ (Function.surjInv_eq hp.surjective (p x))
  rw [← hgp, Set.range_comp, Set.range_eq_univ.mpr hp.surjective, Set.image_univ]
  exact (isCompact_range (hp.continuous_iff.mpr (hgp.symm ▸ hφ))).isBounded

private theorem nonempty_biholomorph_riemannSphere_of_universalCover {S : Type*}
    [TopologicalSpace S] [ChartedSpace ℂ S] [LocallyPathConnectedSpace S] [PathConnectedSpace S]
    [TauCeti.SemilocallySimplyConnectedSpace S] (x₀ : S)
    (e : TauCeti.UniversalCover x₀ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) :
    Nonempty (S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) := by
  have hinj : Function.Injective (TauCeti.UniversalCover.proj (x₀ := x₀)) := fun u₁ u₂ hproj ↦ by
    obtain ⟨γ, hγ⟩ := TauCeti.UniversalCover.proj_eq_iff_mem_orbit.mp hproj.symm
    let ψ : OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ :=
      (e.symm.trans (deckBiholomorph x₀ γ)).trans e
    obtain ⟨g, hg⟩ := ψ.exists_coe_eq_smul (by simp : (ω : WithTop ℕ∞) ≠ 0)
    obtain ⟨p, hp⟩ := exists_fixedPoint_gl2C_onePoint g
    have harg := congrArg e.symm (by rw [congrFun hg p, hp] : ψ p = p)
    change e.symm (e (γ • e.symm p)) = e.symm p at harg
    have hγ1 : γ = 1 := IsCancelSMul.right_cancel γ 1 (e.symm p)
      ((by simpa using harg : _ = _).trans (one_smul _ _).symm)
    dsimp only at hγ; rw [← hγ, hγ1, one_smul]
  exact ⟨((TauCeti.UniversalCover.isLocalDiffeomorph_proj x₀).diffeomorphOfBijective
    ⟨hinj, TauCeti.UniversalCover.proj_surjective⟩).symm.trans e⟩

private theorem exists_biholomorph_markedComplexTorus_of_lattice_quotient {S : Type*}
    [TopologicalSpace S] [ChartedSpace ℂ S] (L : Submodule ℤ ℂ)
    [DiscreteTopology L] [IsZLattice ℝ L] {p : ℂ → S}
    (hp_surj : Function.Surjective p) (hp_loc : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω p)
    (hp_eq_iff : ∀ z w : ℂ, p z = p w ↔ z - w ∈ L) :
    ∃ τ : ℍ, Nonempty (S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ MarkedComplexTorus τ) := by
  obtain ⟨ι, hfin, hdec, b, hb_span⟩ := ZLattice.exists_basis_span_eq ℝ L
  let eι : ι ≃ Fin 2 := Fintype.equivFinOfCardEq <| by
    rw [← Module.finrank_eq_card_basis b, Complex.finrank_real_complex]
  let b2 : Module.Basis (Fin 2) ℝ ℂ := b.reindex eι
  let P : PeriodPair :=
    ⟨b2 0, b2 1, by convert b2.linearIndependent using 1; ext i; fin_cases i <;> rfl⟩
  have hPL : P.lattice = L := by
    have hpair : ({P.ω₁, P.ω₂} : Set ℂ) = Set.range b2 := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
        Fin.exists_fin_two, P]
      exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩
    have hrange : Set.range b2 = Set.range b := by
      ext z; simp only [b2, Module.Basis.coe_reindex, Set.mem_range]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨eι.symm i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨eι j, by simpa using hj⟩⟩
    rw [PeriodPair.lattice, hpair, hrange, hb_span]
  obtain ⟨c, τ, hct⟩ := P.exists_lattice_eq_smul_periodPair
  have hL_eq : L = (c • τ.periodPair).lattice := hPL.symm.trans hct
  let q_equiv : AddAction.orbitRel.Quotient L ℂ ≃ S :=
    Equiv.ofBijective (Quotient.lift p fun z w ⟨⟨l, hl⟩, hlw⟩ ↦ (hp_eq_iff z w).mpr
      (by have hlw' : l + w = z := hlw; rw [show z - w = l by linear_combination -hlw']; exact hl))
      ⟨fun x y ↦ Quotient.inductionOn₂ x y
        (fun z w hzw ↦ L.orbitRelQuotient_mk_eq_mk_iff.mpr ((hp_eq_iff z w).mp hzw)),
       fun s ↦ let ⟨z, hz⟩ := hp_surj s; ⟨Quotient.mk _ z, hz⟩⟩
  let e_quot : AddAction.orbitRel.Quotient L ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S :=
    { toEquiv := q_equiv
      contMDiff_toFun := ((TauCeti.isLocalDiffeomorph_addQuotientMk (G := L) (M := ℂ) (I := 𝓘(ℂ))
        (n := ω)).contMDiff_comp_iff Quotient.mk_surjective le_rfl).mp hp_loc.contMDiff
      contMDiff_invFun := (hp_loc.contMDiff_comp_iff hp_surj le_rfl).mp <| by
        rw [show (⇑q_equiv.symm) ∘ p = Quotient.mk (AddAction.orbitRel L ℂ) from
          funext fun z ↦ q_equiv.symm_apply_apply (Quotient.mk _ z)]
        exact (TauCeti.isLocalDiffeomorph_addQuotientMk (G := L) (M := ℂ) (I := 𝓘(ℂ))
          (n := ω)).contMDiff }
  let mulCinv : ℂ ≃ₗ[ℤ] ℂ :=
    { toFun := fun z ↦ ((c⁻¹ : ℂˣ) : ℂ) * z, invFun := fun z ↦ (c : ℂ) * z
      left_inv := fun z ↦ by simp, right_inv := fun z ↦ by simp
      map_add' := fun z w ↦ mul_add _ _ _
      map_smul' := fun n z ↦ by simp only [zsmul_eq_mul, RingHom.id_apply]; ring }
  have hmap : L.map (mulCinv : ℂ →ₗ[ℤ] ℂ) = periodLattice τ := by
    ext z; rw [Submodule.mem_map, periodLattice_def]; constructor
    · rintro ⟨w, hw, rfl⟩; rw [hL_eq] at hw
      rw [← PeriodPair.mul_mem_lattice_smul_iff (c := c) (L := τ.periodPair)]
      simpa [mulCinv] using hw
    · intro hz; refine ⟨(c : ℂ) * z, ?_, by simp [mulCinv]⟩
      rw [hL_eq]; exact (PeriodPair.mul_mem_lattice_smul_iff (c := c) (L := τ.periodPair)).mpr hz
  exact ⟨τ, ⟨e_quot.symm.trans (L.orbitRelQuotientDiffeomorph (periodLattice τ) mulCinv hmap
    (contDiff_const.mul contDiff_id) (contDiff_const.mul contDiff_id))⟩⟩

private theorem exists_biholomorph_markedComplexTorus_of_universalCover {S : Type*}
    [TopologicalSpace S] [ChartedSpace ℂ S]
    [CompactSpace S] [LocallyPathConnectedSpace S] [PathConnectedSpace S]
    [TauCeti.SemilocallySimplyConnectedSpace S]
    (x₀ : S) (e : TauCeti.UniversalCover x₀ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ) :
    ∃ τ : ℍ, Nonempty (S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ MarkedComplexTorus τ) := by
  let p : ℂ → S := TauCeti.UniversalCover.proj ∘ e.symm
  have hp_cov : IsCoveringMap p :=
    (TauCeti.UniversalCover.isCoveringMap x₀).comp_homeomorph e.symm.toHomeomorph
  have hp_surj : Function.Surjective p :=
    TauCeti.UniversalCover.proj_surjective.comp e.symm.surjective
  have hp_loc : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω p := fun z ↦
    (e.symm.isLocalDiffeomorph z).comp (K := 𝓘(ℂ)) (P := S)
      (TauCeti.UniversalCover.isLocalDiffeomorph_proj x₀ (e.symm z))
  have hp_quot : IsQuotientMap p := hp_cov.isQuotientMap hp_surj
  have htrans : ∀ γ : FundamentalGroup S x₀,
      ∃ b : ℂ, ∀ z : ℂ, e (γ • e.symm z) = z + b := fun γ ↦ by
    let ψ : ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ := (e.symm.trans (deckBiholomorph x₀ γ)).trans e
    obtain ⟨a, b, -, hab⟩ :=
      ((contMDiff_iff_contDiff.mp ψ.contMDiff).differentiable
        (by simp)).exists_eq_mul_add_of_injective ψ.injective
    have ha1 : a = 1 := by
      by_contra hne
      let z₀ : ℂ := b / (1 - a)
      have hfix : ψ z₀ = z₀ := by
        rw [hab z₀]; dsimp only [z₀]; field_simp [sub_ne_zero.mpr (Ne.symm hne)]; ring
      have harg := congrArg e.symm hfix
      change e.symm (e (γ • e.symm z₀)) = e.symm z₀ at harg
      have hγ1 : γ = 1 := IsCancelSMul.right_cancel γ 1 (e.symm z₀)
        ((by simpa using harg : _ = _).trans (one_smul _ _).symm)
      have hψ_id : ∀ z : ℂ, ψ z = z := fun z ↦ by
        change e (γ • e.symm z) = z; rw [hγ1, one_smul, e.apply_symm_apply]
      have hb0 : b = 0 := by simpa using ((hψ_id 0).symm.trans (hab 0)).symm
      exact hne (by simpa [hb0] using ((hψ_id 1).symm.trans (hab 1)).symm)
    exact ⟨b, fun z ↦ by have hz := hab z; change e (γ • e.symm z) = _ at hz; simpa [ha1] using hz⟩
  let L_add : AddSubgroup ℂ :=
    { carrier := {b : ℂ | ∃ γ : FundamentalGroup S x₀, ∀ z : ℂ, e (γ • e.symm z) = z + b}
      zero_mem' := ⟨1, fun z ↦ by simp⟩
      add_mem' := fun ⟨γ₁, hγ₁⟩ ⟨γ₂, hγ₂⟩ ↦ ⟨γ₂ * γ₁, fun z ↦ by
        rw [mul_smul, ← e.symm_apply_apply (γ₁ • e.symm z), hγ₁, hγ₂, add_assoc]⟩
      neg_mem' := fun {b} ⟨γ, hγ⟩ ↦ ⟨γ⁻¹, fun z ↦ by
        have h1 := hγ (z + -b); rw [neg_add_cancel_right] at h1
        simpa [inv_smul_smul] using (congrArg (fun u ↦ e (γ⁻¹ • e.symm u)) h1).symm⟩ }
  let L : Submodule ℤ ℂ := L_add.toIntSubmodule
  have hp_eq_iff : ∀ z w : ℂ, p z = p w ↔ z - w ∈ L := fun z w ↦ by
    change TauCeti.UniversalCover.proj (e.symm z) = TauCeti.UniversalCover.proj (e.symm w) ↔
      z - w ∈ L_add
    rw [TauCeti.UniversalCover.proj_eq_iff_mem_orbit]
    refine ⟨fun ⟨γ, hγ⟩ ↦ ?_, fun ⟨γ, hγ⟩ ↦ ⟨γ, e.injective ?_⟩⟩
    · obtain ⟨b, hb⟩ := htrans γ
      have harg := congrArg e hγ
      change e (γ • e.symm w) = e (e.symm z) at harg
      rw [hb w, e.apply_symm_apply] at harg
      rw [show z - w = b by linear_combination -harg]; exact ⟨γ, hb⟩
    · change e (γ • e.symm w) = e (e.symm z); rw [hγ w, e.apply_symm_apply]; ring
  have : DiscreteTopology L := by
    have hfib_eq : (L : Set ℂ) = p ⁻¹' {p 0} := by ext z; simpa using (hp_eq_iff z 0).symm
    have : DiscreteTopology (p ⁻¹' {p 0}) := (hp_cov (p 0)).discreteTopology_fiber
    rw [discreteTopology_iff_forall_isOpen]; intro s
    rw [← (Homeomorph.setCongr hfib_eq).isOpen_image]; exact isOpen_discrete _
  have : IsZLattice ℝ L := by
    refine ⟨?_⟩; by_contra hne
    let W : Submodule ℝ ℂ := Submodule.span ℝ (L : Set ℂ)
    have hW_orth : Wᗮ ≠ ⊥ := fun hbot ↦ hne <| by
      change W = ⊤; rw [← Submodule.orthogonal_orthogonal W, hbot, Submodule.bot_orthogonal_eq_top]
    obtain ⟨u, huW, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_orth
    let φ : ℂ → ℝ := fun z ↦ @inner ℝ ℂ _ u z
    have hbdd : Bornology.IsBounded (Set.range φ) :=
      isBounded_range_of_isQuotientMap_compact hp_quot (continuous_const.inner continuous_id)
        fun z w hzw ↦ by
          have h0 : @inner ℝ ℂ _ u (z - w) = 0 := by
            rw [real_inner_comm]
            exact (Submodule.mem_orthogonal W u).mp huW (z - w)
              (Submodule.subset_span ((hp_eq_iff z w).mp hzw))
          linarith [show φ z - φ w = 0 by simpa [φ, inner_sub_right] using h0]
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℝ)
    have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
    have hmem : φ (((max R 0 + 1) / ‖u‖ ^ 2) • u) ∈ Metric.closedBall (0 : ℝ) R := hR ⟨_, rfl⟩
    rw [show φ (((max R 0 + 1) / ‖u‖ ^ 2) • u) = max R 0 + 1 by
      simp only [φ, inner_smul_right, real_inner_self_eq_norm_sq]
      exact div_mul_cancel₀ _ hu_pos.ne',
      Metric.mem_closedBall, Real.dist_eq, sub_zero,
      abs_of_pos (by positivity : 0 < max R 0 + 1)] at hmem
    linarith [le_max_left R 0]
  exact exists_biholomorph_markedComplexTorus_of_lattice_quotient L hp_surj hp_loc hp_eq_iff

private theorem not_comm_fundamentalGroup_of_universalCover_upperHalfPlane {S : Type*}
    [TopologicalSpace S] [ChartedSpace ℂ S]
    [CompactSpace S] [LocallyPathConnectedSpace S] [PathConnectedSpace S]
    [TauCeti.SemilocallySimplyConnectedSpace S]
    (x₀ : S) (e : TauCeti.UniversalCover x₀ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ)
    (hcomm : ∀ g₁ g₂ : FundamentalGroup S x₀, g₁ * g₂ = g₂ * g₁) : False := by
  let p : ℍ → S := TauCeti.UniversalCover.proj ∘ e.symm
  have hp_cov : IsCoveringMap p :=
    (TauCeti.UniversalCover.isCoveringMap x₀).comp_homeomorph e.symm.toHomeomorph
  have hp_quot : IsQuotientMap p :=
    hp_cov.isQuotientMap (TauCeti.UniversalCover.proj_surjective.comp e.symm.surjective)
  have hcont_smul : ∀ γ : PSL(2, ℝ), Continuous (fun u : ℍ ↦ γ • u) := fun γ ↦
    QuotientGroup.induction_on γ fun M ↦ continuous_const_smul (Matrix.SpecialLinearGroup.toGL M)
  let Γ : Subgroup PSL(2, ℝ) :=
    { carrier := {g : PSL(2, ℝ) | ∀ z : ℍ, p (g • z) = p z}
      one_mem' := fun z ↦ by simp
      mul_mem' := fun h₁ h₂ z ↦ by rw [mul_smul, h₁, h₂]
      inv_mem' := fun {g} hg z ↦ by simpa [smul_inv_smul] using (hg (g⁻¹ • z)).symm }
  have hfib : ∀ z w : ℍ, p z = p w ↔ ∃ γ ∈ Γ, γ • z = w := fun z w ↦
    ⟨fun hzw ↦ by
      obtain ⟨δ, hδ⟩ := TauCeti.UniversalCover.proj_eq_iff_mem_orbit.mp hzw.symm
      dsimp only at hδ
      obtain ⟨γ, hγ, -⟩ := exists_psl2R_smul_eq_of_biholomorph_upperHalfPlane
        ((e.symm.trans (deckBiholomorph x₀ δ)).trans e)
      refine ⟨γ, fun u ↦ ?_, ?_⟩
      · rw [← hγ u]; change TauCeti.UniversalCover.proj (e.symm (e (δ • e.symm u))) = _
        rw [e.symm_apply_apply, TauCeti.UniversalCover.proj_smul]; rfl
      · rw [← hγ z]; change e (δ • e.symm z) = w; rw [hδ, e.apply_symm_apply],
    fun ⟨γ, hγ, h⟩ ↦ h ▸ (hγ z).symm⟩
  have hfree : ∀ γ ∈ Γ, γ ≠ 1 → ∀ z : ℍ, γ • z ≠ z := fun γ hγ hne z hfix ↦
    hne <| eq_of_smul_eq_smul (α := ℍ) fun u ↦
      (congrFun (hp_cov.eq_of_comp_eq (hcont_smul γ) continuous_id (funext hγ) z hfix) u).trans
        (one_smul _ u).symm
  have hdeck : ∀ γ ∈ Γ, ∃ g : FundamentalGroup S x₀, ∀ z : ℍ, γ • z = e (g • e.symm z) :=
    fun γ hγ ↦ by
      obtain ⟨g, hg⟩ := TauCeti.UniversalCover.proj_eq_iff_mem_orbit.mp
        (hγ UpperHalfPlane.I : TauCeti.UniversalCover.proj (e.symm (γ • UpperHalfPlane.I)) =
          TauCeti.UniversalCover.proj (e.symm UpperHalfPlane.I))
      dsimp only at hg
      have hcont2 : Continuous (fun u : ℍ ↦ e (g • e.symm u)) :=
        e.continuous.comp ((continuous_const_smul g).comp e.symm.continuous)
      refine ⟨g, fun z ↦ congrFun (hp_cov.eq_of_comp_eq (hcont_smul γ) hcont2 ?_
        UpperHalfPlane.I (by rw [hg, e.apply_symm_apply])) z⟩
      ext u; change p (γ • u) = TauCeti.UniversalCover.proj (e.symm (e (g • e.symm u)))
      rw [hγ u, e.symm_apply_apply, TauCeti.UniversalCover.proj_smul]; rfl
  have hΓ_comm : ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, γ₁ * γ₂ = γ₂ * γ₁ := fun γ₁ hγ₁ γ₂ hγ₂ ↦ by
    obtain ⟨g₁, hg₁⟩ := hdeck γ₁ hγ₁; obtain ⟨g₂, hg₂⟩ := hdeck γ₂ hγ₂
    refine eq_of_smul_eq_smul (α := ℍ) fun z ↦ ?_
    rw [mul_smul, mul_smul, hg₂ z, hg₁, hg₁ z, hg₂, e.symm_apply_apply, e.symm_apply_apply,
      ← mul_smul, ← mul_smul, hcomm g₁ g₂]
  exact not_compactSpace_of_abelian_free_psl2R_quotient hp_quot Γ hfib hfree hΓ_comm

/-- **Uniformization of compact Riemann surfaces with abelian fundamental group**: every
non-simply-connected compact connected Hausdorff second-countable Riemann surface whose
fundamental group is commutative is biholomorphic to a marked complex torus
`Complex.MarkedComplexTorus τ` for some `τ : ℍ`. -/
theorem exists_biholomorph_markedComplexTorus_of_comm_fundamentalGroup {S : Type*}
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
    [CompactSpace S] [ConnectedSpace S] [T2Space S] [SecondCountableTopology S]
    (x₀ : S) (hnot_sc : ¬ TopologicalSpace.IsSimplyConnectedSpace S)
    (hcomm : ∀ g₁ g₂ : FundamentalGroup S x₀, g₁ * g₂ = g₂ * g₁) :
    ∃ τ : ℍ, Nonempty (S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ MarkedComplexTorus τ) := by
  have : IsManifold 𝓘(ℂ) ω S := IsManifold.of_ne_zero ω one_ne_zero inferInstance
  have : LocallyPathConnectedSpace S :=
    ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace 𝓘(ℂ) S
  have : PathConnectedSpace S := ModelWithCorners.pathConnectedSpace 𝓘(ℂ) S
  have : TauCeti.SemilocallySimplyConnectedSpace S :=
    ModelWithCorners.semilocallySimplyConnectedSpace 𝓘(ℂ) S
  have : T2Space (TauCeti.UniversalCover x₀) :=
    (TauCeti.UniversalCover.isCoveringMap x₀).t2Space
  have : SecondCountableTopology (TauCeti.UniversalCover x₀) :=
    (TauCeti.UniversalCover.isCoveringMap x₀).secondCountableTopology
  rcases uniformization_simplyConnected_univPoly (U := TauCeti.UniversalCover x₀) with h | h | h
  · obtain ⟨e⟩ := h
    obtain ⟨eS⟩ := nonempty_biholomorph_riemannSphere_of_universalCover x₀ e
    have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 2) le_rfl
    have : SimplyConnectedSpace (OnePoint ℂ) :=
      (onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := ℂ)
        (by simp)).toHomotopyEquiv.simplyConnectedSpace_iff.mpr inferInstance
    have : SimplyConnectedSpace S :=
      eS.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace_iff.mpr inferInstance
    exact (hnot_sc (TopologicalSpace.isSimplyConnectedSpace_of_simplyConnectedSpace S)).elim
  · obtain ⟨e⟩ := h; exact exists_biholomorph_markedComplexTorus_of_universalCover x₀ e
  · obtain ⟨e⟩ := h
    exact (not_comm_fundamentalGroup_of_universalCover_upperHalfPlane x₀ e hcomm).elim

/-- **Uniformization of topological-torus Riemann surfaces**: every compact connected Hausdorff
second-countable Riemann surface homeomorphic to `Circle × Circle` is biholomorphic to a marked
complex torus `Complex.MarkedComplexTorus τ` for some `τ : ℍ`. -/
theorem exists_biholomorph_markedComplexTorus_of_homeomorph_torus {S : Type*}
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
    [CompactSpace S] [ConnectedSpace S] [T2Space S] [SecondCountableTopology S]
    (h : Nonempty (S ≃ₜ Circle × Circle)) :
    ∃ τ : ℍ, Nonempty (S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ MarkedComplexTorus τ) := by
  obtain ⟨e⟩ := h
  obtain ⟨x₀⟩ := ConnectedSpace.toNonempty (α := S)
  let eqv : FundamentalGroup S x₀ ≃* Multiplicative ℤ × Multiplicative ℤ :=
    (FundamentalGroup.homeomorphMulEquiv e x₀).trans
      ((FundamentalGroup.prodMulEquiv (e x₀).1 (e x₀).2).trans
        ((Circle.fundamentalGroupMulEquiv (e x₀).1).prodCongr
          (Circle.fundamentalGroupMulEquiv (e x₀).2)))
  have hcomm : ∀ g₁ g₂ : FundamentalGroup S x₀, g₁ * g₂ = g₂ * g₁ := fun g₁ g₂ ↦
    eqv.injective (by simp [mul_comm])
  have hnot_sc : ¬ TopologicalSpace.IsSimplyConnectedSpace S := fun hsc ↦ by
    have : LocallyPathConnectedSpace S :=
      ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace 𝓘(ℂ) S
    have : PathConnectedSpace S := ModelWithCorners.pathConnectedSpace 𝓘(ℂ) S
    have : TauCeti.SemilocallySimplyConnectedSpace S :=
      ModelWithCorners.semilocallySimplyConnectedSpace 𝓘(ℂ) S
    have hcov_hom := hsc.2.2 (TauCeti.UniversalCover x₀) inferInstance
      (pathConnectedSpace_iff_univ.mp inferInstance)
      TauCeti.UniversalCover.proj (TauCeti.UniversalCover.isCoveringMap x₀)
    have : SimplyConnectedSpace S :=
      (hcov_hom.homeomorph _).toHomotopyEquiv.simplyConnectedSpace_iff.mp inferInstance
    have : Subsingleton (FundamentalGroup S x₀) := inferInstance
    have h1 := congrArg (fun p : Multiplicative ℤ × Multiplicative ℤ ↦ p.1.toAdd)
      (eqv.apply_symm_apply ((Multiplicative.ofAdd (1 : ℤ), (1 : Multiplicative ℤ))) ▸
        eqv.apply_symm_apply (1, 1) ▸
        congrArg eqv (Subsingleton.elim (eqv.symm (Multiplicative.ofAdd (1 : ℤ), 1))
          (eqv.symm (1, 1))))
    norm_num at h1
  exact exists_biholomorph_markedComplexTorus_of_comm_fundamentalGroup x₀ hnot_sc hcomm

end TorusUniformization

end Complex

/-! ### Pillar B: No Divisor `[p₁] - [p₂]` Is Principal on a Non-Spherical Compact Surface -/

namespace TauCeti.RiemannSurface

section NonPrincipalSingleZeroPole

/-- A degree-one finite holomorphic map from a compact Hausdorff Riemann surface to `OnePoint ℂ`
witnesses a homeomorphism to `OnePoint ℂ`. -/
theorem nonempty_homeomorph_sphere_of_degree_one {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X] [T2Space X]
    (β : FiniteHolomorphicMap X (OnePoint ℂ)) (hdeg : degree β = 1) :
    Nonempty (X ≃ₜ OnePoint ℂ) :=
  ⟨(biholomorphOfDegreeEqOne β hdeg).toHomeomorph⟩

/-- No meromorphic function on a compact connected Hausdorff Riemann surface not homeomorphic to
`OnePoint ℂ` has a single simple zero `p₁`, a single simple pole `p₂`, and zero order elsewhere. -/
theorem not_exists_meromorphicOn_single_zero_pole {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    [CompactSpace X] [ConnectedSpace X] [T2Space X]
    (hns : IsEmpty (X ≃ₜ OnePoint ℂ)) {p₁ p₂ : X} {f : X → ℂ}
    (hf : ∀ x, MeromorphicAt f x)
    (hplus : meromorphicOrderAt f p₁ = 1)
    (hminus : meromorphicOrderAt f p₂ = -1)
    (hother : ∀ x, x ≠ p₁ → x ≠ p₂ → meromorphicOrderAt f x = 0) : False := by
  have hinf_minus : sphereMap f p₂ = (∞ : OnePoint ℂ) := by
    rw [sphereMap_eq_infty_iff (hf p₂), hminus]; decide
  have hne_inf_plus : sphereMap f p₁ ≠ (∞ : OnePoint ℂ) := by
    rw [ne_eq, sphereMap_eq_infty_iff (hf p₁), hplus]; decide
  let β : FiniteHolomorphicMap X (OnePoint ℂ) :=
    FiniteHolomorphicMap.ofMDifferentiable (mdifferentiable_sphereMap hf)
      ⟨p₁, p₂, fun heq ↦ hne_inf_plus (heq.trans hinf_minus)⟩
  have hβ_coe : ⇑β = sphereMap f := FiniteHolomorphicMap.coe_ofMDifferentiable _ _
  have hfib : (β ⁻¹' {(∞ : OnePoint ℂ)}) = {p₂} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hβ_coe, sphereMap_eq_infty_iff (hf x)]
    refine ⟨fun hlt ↦ by_contra fun hxm ↦ ?_, fun h ↦ by rw [h, hminus]; decide⟩
    by_cases hxp : x = p₁
    · rw [hxp, hplus] at hlt; exact absurd hlt (by decide)
    · rw [hother x hxp hxm] at hlt; exact absurd hlt (by decide)
  have hmult : localMultiplicity β p₂ = 1 := by
    have haff_mero : MeromorphicAt (OnePoint.affineChart : OnePoint ℂ → ℂ) (∞ : OnePoint ℂ) :=
      by_contra fun hnot ↦
        (by rw [OnePoint.meromorphicOrderAt_affineChart_infty]; decide :
          meromorphicOrderAt (OnePoint.affineChart : OnePoint ℂ → ℂ) (∞ : OnePoint ℂ) ≠ 0)
          (meromorphicOrderAt_of_not_meromorphicAt hnot)
    have hβm : β p₂ = (∞ : OnePoint ℂ) := hβ_coe ▸ hinf_minus
    have hcomp := meromorphicOrderAt_comp (x := p₂)
      (F := (OnePoint.affineChart : OnePoint ℂ → ℂ)) (φ := ⇑β)
      (by simpa [hβm] using haff_mero)
      (.of_forall fun y ↦ β.holomorphic y) (β.not_eventuallyConst p₂)
    rw [show meromorphicOrderAt (OnePoint.affineChart ∘ ⇑β) p₂ = meromorphicOrderAt f p₂ from
      hβ_coe ▸ meromorphicOrderAt_congr (affineChart_sphereMap_eventuallyEq (hf p₂)),
      hminus, hβm, OnePoint.meromorphicOrderAt_affineChart_infty] at hcomp
    have hint : (-1 : ℤ) = (-1 : ℤ) * (localMultiplicity β p₂ : ℤ) :=
      WithTop.coe_injective (by rw [WithTop.coe_mul, WithTop.coe_natCast]; exact hcomp)
    omega
  have hdeg : degree β = 1 := by
    rw [degree_eq_fiber_sum β (∞ : OnePoint ℂ),
      show (β.finite_fiber (∞ : OnePoint ℂ)).toFinset = {p₂} by ext x; simp [hfib],
      Finset.sum_singleton, hmult]
  exact hns.false (nonempty_homeomorph_sphere_of_degree_one β hdeg).some

/-- On any compact connected Hausdorff Riemann surface not homeomorphic to `OnePoint ℂ`, no unit
in the meromorphic function field has principal divisor `[p₁] - [p₂]` with `p₁ ≠ p₂`. -/
theorem not_exists_units_principalDivisor_ofPoint_sub_ofPoint {X : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    [CompactSpace X] [ConnectedSpace X] [T2Space X]
    (hns : IsEmpty (X ≃ₜ OnePoint ℂ)) {p₁ p₂ : X} (hne : p₁ ≠ p₂) :
    ¬ ∃ u : Additive (MeromorphicFunction X)ˣ,
      (MeromorphicFunction.orderSystem X).principalDivisor u =
        AlgebraicGeometry.WeilDivisor.ofPoint p₁ - AlgebraicGeometry.WeilDivisor.ofPoint p₂ := by
  classical
  rintro ⟨u, hu⟩
  let g : MeromorphicFunction X := (u.toMul : MeromorphicFunction X)
  have hord : ∀ x : X, meromorphicOrderAt g.finitePart x =
      (AlgebraicGeometry.WeilDivisor.coeff
        (AlgebraicGeometry.WeilDivisor.ofPoint p₁ -
          AlgebraicGeometry.WeilDivisor.ofPoint p₂) x : WithTop ℤ) := fun x ↦ by
    rw [← hu, MeromorphicFunction.coe_coeff_principalDivisor_orderSystem,
      MeromorphicFunction.order_apply]
  refine not_exists_meromorphicOn_single_zero_pole hns (p₁ := p₁) (p₂ := p₂) (f := g.finitePart)
    (fun x ↦ g.meromorphicAt_finitePart x) ?_ ?_ ?_
  · rw [hord p₁]; simp [hne]
  · rw [hord p₂]; simp [hne.symm]
  · intro x hxp hxm; rw [hord x]; simp [hxp, hxm]

/-- On any compact connected Hausdorff Riemann surface not homeomorphic to `OnePoint ℂ`, no nonzero
`f : MeromorphicFunction X` has principal divisor `[p₁] - [p₂]` with `p₁ ≠ p₂`. -/
theorem not_exists_meromorphic_principalDivisor_ofPoint_sub_ofPoint {X : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    [CompactSpace X] [ConnectedSpace X] [T2Space X]
    (hns : IsEmpty (X ≃ₜ OnePoint ℂ)) {p₁ p₂ : X} (hne : p₁ ≠ p₂) :
    ¬ ∃ (f : MeromorphicFunction X) (hf : f ≠ 0),
      (MeromorphicFunction.orderSystem X).principalDivisor (Additive.ofMul (Units.mk0 f hf)) =
        AlgebraicGeometry.WeilDivisor.ofPoint p₁ - AlgebraicGeometry.WeilDivisor.ofPoint p₂ := by
  rintro ⟨f, hf, hdiv⟩
  exact not_exists_units_principalDivisor_ofPoint_sub_ofPoint hns hne ⟨_, hdiv⟩

end NonPrincipalSingleZeroPole

end TauCeti.RiemannSurface

namespace Complex

/-- On any marked complex torus `Complex.MarkedComplexTorus τ`, no divisor `[p₁] - [p₂]` with
`p₁ ≠ p₂` is principal. -/
theorem not_isPrincipal_ofPoint_sub_ofPoint_markedComplexTorus (τ : ℍ)
    {p₁ p₂ : MarkedComplexTorus τ} (hne : p₁ ≠ p₂) :
    TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint p₁ -
        TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint p₂ ∉
      (TauCeti.RiemannSurface.MeromorphicFunction.orderSystem
        (MarkedComplexTorus τ)).principalSubgroup := by
  rw [TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.mem_principalSubgroup]
  have hns : IsEmpty (MarkedComplexTorus τ ≃ₜ OnePoint ℂ) :=
    ⟨fun e ↦ (isEmpty_homeomorph_riemannSphere_markedComplexTorus τ).false e.symm⟩
  exact TauCeti.RiemannSurface.not_exists_units_principalDivisor_ofPoint_sub_ofPoint hns hne

/-! ### Pillar C: Doubly-Periodic Cauchy Residue Theorem on a Fundamental Parallelogram -/

section DoublyPeriodicResidue

/-- The counterclockwise shifted fundamental parallelogram polygon for `periodLattice τ` based at
`z₀`, with vertices `z₀`, `z₀ + 1`, `z₀ + 1 + τ`, `z₀ + τ`. -/
@[expose] noncomputable def periodParallelogram (τ : ℍ) (z₀ : ℂ) : Polygon ℂ 4 :=
  ⟨fun | 0 => z₀ | 1 => z₀ + 1 | 2 => z₀ + 1 + (τ : ℂ) | 3 => z₀ + (τ : ℂ)⟩

lemma periodParallelogram_def (τ : ℍ) (z₀ : ℂ) : periodParallelogram τ z₀ =
    ⟨fun | 0 => z₀ | 1 => z₀ + 1 | 2 => z₀ + 1 + (τ : ℂ) | 3 => z₀ + (τ : ℂ)⟩ := rfl

@[simp, grind =]
lemma periodParallelogram_zero (τ : ℍ) (z₀ : ℂ) : periodParallelogram τ z₀ 0 = z₀ := rfl

@[simp, grind =]
lemma periodParallelogram_one (τ : ℍ) (z₀ : ℂ) : periodParallelogram τ z₀ 1 = z₀ + 1 := rfl

@[simp, grind =]
lemma periodParallelogram_two (τ : ℍ) (z₀ : ℂ) :
    periodParallelogram τ z₀ 2 = z₀ + 1 + (τ : ℂ) := rfl

@[simp, grind =]
lemma periodParallelogram_three (τ : ℍ) (z₀ : ℂ) :
    periodParallelogram τ z₀ 3 = z₀ + (τ : ℂ) := rfl

/-- The open shifted fundamental parallelogram
`{z₀ + s + t * τ | s ∈ (0, 1), t ∈ (0, 1)}` for `periodLattice τ`. -/
@[expose] def openPeriodParallelogram (τ : ℍ) (z₀ : ℂ) : Set ℂ :=
  {z : ℂ | ∃ s ∈ Set.Ioo (0 : ℝ) 1, ∃ t ∈ Set.Ioo (0 : ℝ) 1, z = z₀ + (s : ℂ) + (t : ℂ) * (τ : ℂ)}

lemma openPeriodParallelogram_def (τ : ℍ) (z₀ : ℂ) : openPeriodParallelogram τ z₀ =
    {z : ℂ | ∃ s ∈ Set.Ioo (0 : ℝ) 1, ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      z = z₀ + (s : ℂ) + (t : ℂ) * (τ : ℂ)} := rfl

@[simp, grind =]
lemma mem_openPeriodParallelogram_iff {τ : ℍ} {z₀ z : ℂ} :
    z ∈ openPeriodParallelogram τ z₀ ↔ ∃ s ∈ Set.Ioo (0 : ℝ) 1, ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      z = z₀ + (s : ℂ) + (t : ℂ) * (τ : ℂ) := Iff.rfl

private def closedPeriodParallelogram (τ : ℍ) (z₀ : ℂ) : Set ℂ :=
  {z : ℂ | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, z = z₀ + (s : ℂ) + (t : ℂ) * (τ : ℂ)}

private lemma exists_unique_periodCoords (τ : ℍ) (z₀ z : ℂ) :
    ∃ s t : ℝ, z = z₀ + (s : ℂ) + (t : ℂ) * (τ : ℂ) := by
  refine ⟨(z - z₀).re - ((z - z₀).im / τ.im) * τ.re, (z - z₀).im / τ.im, Complex.ext ?_ ?_⟩
  · simp; ring
  · simp [div_mul_cancel₀ _ τ.im_pos.ne']

private lemma periodCoords_inj (τ : ℍ) (z₀ : ℂ) {s₁ t₁ s₂ t₂ : ℝ}
    (h : z₀ + (s₁ : ℂ) + (t₁ : ℂ) * (τ : ℂ) = z₀ + (s₂ : ℂ) + (t₂ : ℂ) * (τ : ℂ)) :
    s₁ = s₂ ∧ t₁ = t₂ := by
  have him : t₁ * τ.im = t₂ * τ.im := by
    have harg := congrArg Complex.im h
    simp only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.mul_im,
      Complex.ofReal_re, zero_mul] at harg
    rw [UpperHalfPlane.im]; linarith
  have ht : t₁ = t₂ := mul_right_cancel₀ τ.im_pos.ne' him
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero, ht] at hre
  exact ⟨by linarith, ht⟩

/-- The center `z₀ + 1 / 2 + (1 / 2) * τ` lies in `openPeriodParallelogram τ z₀`. -/
theorem center_mem_openPeriodParallelogram (τ : ℍ) (z₀ : ℂ) :
    z₀ + (1 / 2 : ℂ) + (1 / 2 : ℂ) * (τ : ℂ) ∈ openPeriodParallelogram τ z₀ :=
  ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1 / 2, ⟨by norm_num, by norm_num⟩, by push_cast; ring⟩

/-- The base corner `z₀` does not lie in `openPeriodParallelogram τ z₀`. -/
theorem self_notMem_openPeriodParallelogram (τ : ℍ) (z₀ : ℂ) :
    z₀ ∉ openPeriodParallelogram τ z₀ := by
  rintro ⟨s, hs, t, -, hEq⟩
  linarith [(periodCoords_inj τ z₀ (show z₀ + ((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * (τ : ℂ) =
    z₀ + (s : ℂ) + (t : ℂ) * (τ : ℂ) by rw [← hEq]; simp)).1, hs.1]

private lemma mem_edgeSet_periodParallelogram {τ : ℍ} {z₀ z : ℂ} (i : Fin 4) (u : ℝ)
    (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hz : z = AffineMap.lineMap (k := ℝ) (periodParallelogram τ z₀ i)
      (periodParallelogram τ z₀ (finRotate 4 i)) u) :
    z ∈ (periodParallelogram τ z₀).boundary ℝ :=
  Set.mem_iUnion.mpr ⟨i, by rw [Polygon.edgeSet_eq_image_edgePath]; exact ⟨u, hu, hz.symm⟩⟩

private lemma mem_boundary_periodParallelogram_iff (τ : ℍ) (z₀ z : ℂ) :
    z ∈ (periodParallelogram τ z₀).boundary ℝ ↔
      ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
        (s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1) ∧ z = z₀ + (s : ℂ) + (t : ℂ) * (τ : ℂ) := by
  refine ⟨fun hz ↦ ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    rw [Polygon.edgeSet_eq_image_edgePath] at hi
    obtain ⟨u, hu, rfl⟩ := hi
    fin_cases i
    · exact ⟨u, hu, 0, ⟨le_rfl, zero_le_one⟩, Or.inr (Or.inr (Or.inl rfl)), by
        simp [Polygon.edgePath, AffineMap.lineMap_apply_module', Complex.real_smul]; ring⟩
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, u, hu, Or.inr (Or.inl rfl), by
        simp [Polygon.edgePath, AffineMap.lineMap_apply_module', Complex.real_smul]; ring⟩
    · exact ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, 1, ⟨zero_le_one, le_rfl⟩,
        Or.inr (Or.inr (Or.inr rfl)), by
          simp [Polygon.edgePath, AffineMap.lineMap_apply_module', Complex.real_smul]; ring⟩
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, 1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩,
        Or.inl rfl, by
          simp [Polygon.edgePath, AffineMap.lineMap_apply_module', Complex.real_smul]; ring⟩
  · rintro ⟨s, hs, t, ht, rfl | rfl | rfl | rfl, rfl⟩
    · exact mem_edgeSet_periodParallelogram 3 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        (by simp [AffineMap.lineMap_apply_module', Complex.real_smul]; ring)
    · exact mem_edgeSet_periodParallelogram 1 t ht
        (by simp [AffineMap.lineMap_apply_module', Complex.real_smul]; ring)
    · exact mem_edgeSet_periodParallelogram 0 s hs
        (by simp [AffineMap.lineMap_apply_module', Complex.real_smul]; ring)
    · exact mem_edgeSet_periodParallelogram 2 (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
        (by simp [AffineMap.lineMap_apply_module', Complex.real_smul]; ring)

private lemma open_subset_closedPeriodParallelogram (τ : ℍ) (z₀ : ℂ) :
    openPeriodParallelogram τ z₀ ⊆ closedPeriodParallelogram τ z₀ := by
  rintro _ ⟨s, hs, t, ht, rfl⟩
  exact ⟨s, Set.Ioo_subset_Icc_self hs, t, Set.Ioo_subset_Icc_self ht, rfl⟩

private lemma boundary_periodParallelogram_subset_closed (τ : ℍ) (z₀ : ℂ) :
    (periodParallelogram τ z₀).boundary ℝ ⊆ closedPeriodParallelogram τ z₀ := fun z hz ↦ by
  obtain ⟨s, hs, t, ht, -, rfl⟩ := (mem_boundary_periodParallelogram_iff τ z₀ z).mp hz
  exact ⟨s, hs, t, ht, rfl⟩

private lemma open_disjoint_boundary_periodParallelogram (τ : ℍ) (z₀ : ℂ) :
    Disjoint (openPeriodParallelogram τ z₀) ((periodParallelogram τ z₀).boundary ℝ) := by
  rw [Set.disjoint_left]
  rintro z ⟨s, hs, t, ht, rfl⟩ hbd
  obtain ⟨s', -, t', -, hor, hEq⟩ := (mem_boundary_periodParallelogram_iff τ z₀ _).mp hbd
  obtain ⟨rfl, rfl⟩ := periodCoords_inj τ z₀ hEq
  rcases hor with rfl | rfl | rfl | rfl <;> linarith [hs.1, hs.2, ht.1, ht.2]

private lemma mem_boundary_of_closed_not_open (τ : ℍ) (z₀ : ℂ) {z : ℂ}
    (hcl : z ∈ closedPeriodParallelogram τ z₀) (hnop : z ∉ openPeriodParallelogram τ z₀) :
    z ∈ (periodParallelogram τ z₀).boundary ℝ := by
  obtain ⟨s, hs, t, ht, rfl⟩ := hcl
  refine (mem_boundary_periodParallelogram_iff τ z₀ _).mpr ⟨s, hs, t, ht, by_contra fun h ↦ ?_, rfl⟩
  push Not at h
  exact hnop ⟨s, ⟨lt_of_le_of_ne hs.1 (Ne.symm h.1), lt_of_le_of_ne hs.2 h.2.1⟩,
    t, ⟨lt_of_le_of_ne ht.1 (Ne.symm h.2.2.1), lt_of_le_of_ne ht.2 h.2.2.2⟩, rfl⟩

private lemma isCompact_closedPeriodParallelogram (τ : ℍ) (z₀ : ℂ) :
    IsCompact (closedPeriodParallelogram τ z₀) := by
  rw [show closedPeriodParallelogram τ z₀ =
      (fun p : ℝ × ℝ ↦ z₀ + (p.1 : ℂ) + (p.2 : ℂ) * (τ : ℂ)) ''
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) by
    ext z; simp only [closedPeriodParallelogram, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod,
      Prod.exists]
    exact ⟨fun ⟨s, hs, t, ht, hz⟩ ↦ ⟨s, t, ⟨hs, ht⟩, hz.symm⟩,
      fun ⟨s, t, ⟨hs, ht⟩, hz⟩ ↦ ⟨s, hs, t, ht, hz.symm⟩⟩]
  exact (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)

private lemma windingNumber_periodParallelogram_of_mem_open (τ : ℍ) (z₀ : ℂ) {z : ℂ}
    (hz : z ∈ openPeriodParallelogram τ z₀) :
    TauCeti.Contour.Cycle.windingNumber z (periodParallelogram τ z₀).contourCycle = 1 := by
  have hnot_bd : z ∉ (periodParallelogram τ z₀).boundary ℝ :=
    Set.disjoint_left.mp (open_disjoint_boundary_periodParallelogram τ z₀) hz
  obtain ⟨n, hn⟩ := TauCeti.Contour.Cycle.exists_int_windingNumber_of_not_mem_trace
    (periodParallelogram τ z₀).contourCycle
    (by rw [Polygon.trace_contourCycle]; exact hnot_bd)
  obtain ⟨s, hs, t, ht, rfl⟩ := hz
  have hsum := congrArg Complex.re (Polygon.windingNumber_contourCycle
    (periodParallelogram τ z₀) hnot_bd)
  rw [hn, Complex.intCast_re, Fin.sum_univ_four, Complex.add_re, Complex.add_re,
    Complex.add_re] at hsum
  have hτ_pos : 0 < τ.im := τ.im_pos
  have hτ_ne : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hinv_im : ((τ : ℂ)⁻¹).im = -τ.im / Complex.normSq (τ : ℂ) := by
    rw [Complex.inv_im, UpperHalfPlane.im]
  have hnormSq_pos : 0 < Complex.normSq (τ : ℂ) := Complex.normSq_pos.mpr hτ_ne
  have hedge_eq : ∀ i : Fin 4, (periodParallelogram τ z₀).edgePath ℝ i =
      fun u : ℝ ↦ periodParallelogram τ z₀ i +
        u • (periodParallelogram τ z₀ (finRotate 4 i) - periodParallelogram τ z₀ i) := fun i ↦ by
    ext u; simp [Polygon.edgePath, AffineMap.lineMap_apply_module', add_comm]
  have he0 := TauCeti.Contour.windingNumber_segment_re_mem_Ioo (p := z₀) (q := z₀ + 1)
    (z := z₀ + (s : ℂ) + (t : ℂ) * (τ : ℂ)) (by
      rw [show ((z₀ + (s : ℂ) + (t : ℂ) * (τ : ℂ)) - z₀) / ((z₀ + 1) - z₀) =
        (s : ℂ) + (t : ℂ) * (τ : ℂ) by ring]
      simpa [Complex.add_im, Complex.mul_im] using mul_pos ht.1 hτ_pos)
  have he1 := TauCeti.Contour.windingNumber_segment_re_mem_Ioo (p := z₀ + 1)
    (q := z₀ + 1 + (τ : ℂ)) (z := z₀ + (s : ℂ) + (t : ℂ) * (τ : ℂ)) (by
      rw [show ((z₀ + (s : ℂ) + (t : ℂ) * (τ : ℂ)) - (z₀ + 1)) /
          ((z₀ + 1 + (τ : ℂ)) - (z₀ + 1)) = ((s - 1 : ℝ) : ℂ) * (τ : ℂ)⁻¹ + (t : ℂ) by
            field_simp [hτ_ne]; push_cast; ring,
        Complex.add_im, Complex.ofReal_im, add_zero, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, hinv_im,
        show (s - 1) * (-τ.im / Complex.normSq (τ : ℂ)) =
          (1 - s) * τ.im / Complex.normSq (τ : ℂ) by ring]
      exact div_pos (mul_pos (sub_pos.mpr hs.2) hτ_pos) hnormSq_pos)
  have he2 := TauCeti.Contour.windingNumber_segment_re_mem_Ioo (p := z₀ + 1 + (τ : ℂ))
    (q := z₀ + (τ : ℂ)) (z := z₀ + (s : ℂ) + (t : ℂ) * (τ : ℂ)) (by
      rw [show ((z₀ + (s : ℂ) + (t : ℂ) * (τ : ℂ)) - (z₀ + 1 + (τ : ℂ))) /
          ((z₀ + (τ : ℂ)) - (z₀ + 1 + (τ : ℂ))) =
          ((1 - s : ℝ) : ℂ) + ((1 - t : ℝ) : ℂ) * (τ : ℂ) by push_cast; ring]
      simpa [Complex.add_im, Complex.mul_im] using mul_pos (sub_pos.mpr ht.2) hτ_pos)
  have he3 := TauCeti.Contour.windingNumber_segment_re_mem_Ioo (p := z₀ + (τ : ℂ)) (q := z₀)
    (z := z₀ + (s : ℂ) + (t : ℂ) * (τ : ℂ)) (by
      rw [show ((z₀ + (s : ℂ) + (t : ℂ) * (τ : ℂ)) - (z₀ + (τ : ℂ))) /
          (z₀ - (z₀ + (τ : ℂ))) = (-(s : ℂ)) * (τ : ℂ)⁻¹ + ((1 - t : ℝ) : ℂ) by
            field_simp [hτ_ne]; push_cast; ring,
        Complex.add_im, Complex.ofReal_im, add_zero, Complex.mul_im, Complex.neg_re,
        Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul, add_zero, hinv_im,
        show -s * (-τ.im / Complex.normSq (τ : ℂ)) = s * τ.im / Complex.normSq (τ : ℂ) by ring]
      exact div_pos (mul_pos hs.1 hτ_pos) hnormSq_pos)
  rw [hedge_eq 0, hedge_eq 1, hedge_eq 2, hedge_eq 3] at hsum
  change (n : ℝ) =
    (TauCeti.Contour.windingNumber (fun u : ℝ ↦ z₀ + u • ((z₀ + 1) - z₀)) 0 1 _).re +
    (TauCeti.Contour.windingNumber
      (fun u : ℝ ↦ (z₀ + 1) + u • ((z₀ + 1 + (τ : ℂ)) - (z₀ + 1))) 0 1 _).re +
    (TauCeti.Contour.windingNumber
      (fun u : ℝ ↦ (z₀ + 1 + (τ : ℂ)) + u • ((z₀ + (τ : ℂ)) - (z₀ + 1 + (τ : ℂ)))) 0 1 _).re +
    (TauCeti.Contour.windingNumber
      (fun u : ℝ ↦ (z₀ + (τ : ℂ)) + u • (z₀ - (z₀ + (τ : ℂ)))) 0 1 _).re at hsum
  have hnp : (0 : ℤ) < n := by
    exact_mod_cast (by linarith [he0.1, he1.1, he2.1, he3.1] : (0 : ℝ) < n)
  have hnl : n < (2 : ℤ) := by
    exact_mod_cast (by linarith [he0.2, he1.2, he2.2, he3.2] : (n : ℝ) < 2)
  rw [hn, show n = 1 by omega, Int.cast_one]

private lemma windingNumber_periodParallelogram_of_not_mem_closed (τ : ℍ) (z₀ : ℂ) {z : ℂ}
    (hz : z ∉ closedPeriodParallelogram τ z₀) :
    TauCeti.Contour.Cycle.windingNumber z (periodParallelogram τ z₀).contourCycle = 0 := by
  obtain ⟨s, t, rfl⟩ := exists_unique_periodCoords τ z₀ z
  have hnot : ¬ (s ∈ Set.Icc (0 : ℝ) 1 ∧ t ∈ Set.Icc (0 : ℝ) 1) := fun hst ↦
    hz ⟨s, hst.1, t, hst.2, rfl⟩
  have hray : ∃ d : ℂ, d ≠ 0 ∧ ∀ r : ℝ, 0 ≤ r →
      z₀ + (s : ℂ) + (t : ℂ) * (τ : ℂ) + (r : ℂ) * d ∉ closedPeriodParallelogram τ z₀ := by
    simp only [Set.mem_Icc, not_and_or, not_le] at hnot
    rcases hnot with (hs | hs) | (ht | ht)
    · refine ⟨-1, by norm_num, ?_⟩
      rintro r hr ⟨s', hs', t', -, hEq⟩
      linarith [(periodCoords_inj τ z₀ (show z₀ + ((s - r : ℝ) : ℂ) + (t : ℂ) * (τ : ℂ) =
        z₀ + (s' : ℂ) + (t' : ℂ) * (τ : ℂ) by rw [← hEq]; push_cast; ring)).1, hs'.1]
    · refine ⟨1, one_ne_zero, ?_⟩
      rintro r hr ⟨s', hs', t', -, hEq⟩
      linarith [(periodCoords_inj τ z₀ (show z₀ + ((s + r : ℝ) : ℂ) + (t : ℂ) * (τ : ℂ) =
        z₀ + (s' : ℂ) + (t' : ℂ) * (τ : ℂ) by rw [← hEq]; push_cast; ring)).1, hs'.2]
    · refine ⟨-(τ : ℂ), neg_ne_zero.mpr τ.ne_zero, ?_⟩
      rintro r hr ⟨s', -, t', ht', hEq⟩
      linarith [(periodCoords_inj τ z₀ (show z₀ + (s : ℂ) + ((t - r : ℝ) : ℂ) * (τ : ℂ) =
        z₀ + (s' : ℂ) + (t' : ℂ) * (τ : ℂ) by rw [← hEq]; push_cast; ring)).2, ht'.1]
    · refine ⟨(τ : ℂ), τ.ne_zero, ?_⟩
      rintro r hr ⟨s', -, t', ht', hEq⟩
      linarith [(periodCoords_inj τ z₀ (show z₀ + (s : ℂ) + ((t + r : ℝ) : ℂ) * (τ : ℂ) =
        z₀ + (s' : ℂ) + (t' : ℂ) * (τ : ℂ) by rw [← hEq]; push_cast; ring)).2, ht'.2]
  obtain ⟨d, hd_ne, hd_out⟩ := hray
  apply TauCeti.Contour.Cycle.windingNumber_eq_zero_of_unbounded_component
  intro hbdd
  have hsub_comp : ((fun r : ℝ ↦ z₀ + (s : ℂ) + (t : ℂ) * (τ : ℂ) + (r : ℂ) * d) ''
      Set.Ici (0 : ℝ)) ⊆ connectedComponentIn
        (TauCeti.Contour.Cycle.trace (periodParallelogram τ z₀).contourCycle)ᶜ
        (z₀ + (s : ℂ) + (t : ℂ) * (τ : ℂ)) :=
    (isPreconnected_Ici.image _ (by fun_prop)).subset_connectedComponentIn ⟨0, le_rfl, by simp⟩
      (by rintro _ ⟨r, hr, rfl⟩ hmem
          exact hd_out r hr (boundary_periodParallelogram_subset_closed τ z₀
            (by rwa [Polygon.trace_contourCycle] at hmem)))
  obtain ⟨R, hR⟩ := (hbdd.subset hsub_comp).subset_closedBall (z₀ + (s : ℂ) + (t : ℂ) * (τ : ℂ))
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  let r : ℝ := (max R 0 + 1) / ‖d‖
  have hr : 0 ≤ r := by positivity
  have hmem := hR ⟨r, hr, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hr, div_mul_cancel₀ _ hd_pos.ne'] at hmem
  linarith [le_max_left R 0]

private lemma integral_periodParallelogram_eq_zero (τ : ℍ) (z₀ : ℂ) {f : ℂ → ℂ}
    (hper1 : ∀ z, f (z + 1) = f z) (hperτ : ∀ z, f (z + (τ : ℂ)) = f z)
    (hcont : ContinuousOn f ((periodParallelogram τ z₀).boundary ℝ)) :
    TauCeti.Contour.Cycle.integral f (periodParallelogram τ z₀).contourCycle = 0 := by
  rw [Polygon.integral_contourCycle (periodParallelogram τ z₀) hcont, Fin.sum_univ_four,
    show (periodParallelogram τ z₀ (finRotate 4 0) - periodParallelogram τ z₀ 0) = 1 by simp,
    show (periodParallelogram τ z₀ (finRotate 4 1) - periodParallelogram τ z₀ 1) = (τ : ℂ) by simp,
    show (periodParallelogram τ z₀ (finRotate 4 2) - periodParallelogram τ z₀ 2) = -1 by simp,
    show (periodParallelogram τ z₀ (finRotate 4 3) - periodParallelogram τ z₀ 3) = -(τ : ℂ) by simp]
  have hI2 : (∫ u in (0 : ℝ)..1, f ((periodParallelogram τ z₀).edgePath ℝ 2 u)) =
      ∫ u in (0 : ℝ)..1, f ((periodParallelogram τ z₀).edgePath ℝ 0 u) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun u : ℝ ↦ f (z₀ + (u : ℂ))) (a := (0 : ℝ)) (b := 1) (1 : ℝ)
    simp only [sub_zero, sub_self] at hsub
    refine (intervalIntegral.integral_congr fun u _ ↦ ?_).trans
      (hsub.trans (intervalIntegral.integral_congr fun u _ ↦ ?_))
    · rw [show (periodParallelogram τ z₀).edgePath ℝ 2 u = z₀ + ((1 - u : ℝ) : ℂ) + (τ : ℂ) by
        simp [Polygon.edgePath, AffineMap.lineMap_apply_module', Complex.real_smul]; ring, hperτ]
    · congr 1; simp [Polygon.edgePath, AffineMap.lineMap_apply_module', Complex.real_smul]; ring
  have hI3 : (∫ u in (0 : ℝ)..1, f ((periodParallelogram τ z₀).edgePath ℝ 3 u)) =
      ∫ u in (0 : ℝ)..1, f ((periodParallelogram τ z₀).edgePath ℝ 1 u) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun u : ℝ ↦ f (z₀ + (u : ℂ) * (τ : ℂ))) (a := (0 : ℝ)) (b := 1) (1 : ℝ)
    simp only [sub_zero, sub_self] at hsub
    refine (intervalIntegral.integral_congr fun u _ ↦ ?_).trans
      (hsub.trans (intervalIntegral.integral_congr fun u _ ↦ ?_))
    · congr 1; simp [Polygon.edgePath, AffineMap.lineMap_apply_module', Complex.real_smul]; ring
    · rw [show (periodParallelogram τ z₀).edgePath ℝ 1 u = z₀ + (u : ℂ) * (τ : ℂ) + 1 by
        simp [Polygon.edgePath, AffineMap.lineMap_apply_module', Complex.real_smul]; ring, hper1]
  rw [hI2, hI3]; simp only [smul_eq_mul]; ring

private lemma toMeromorphicNFOn_periodic {f : ℂ → ℂ} (hf : ∀ z, MeromorphicAt f z)
    {c : ℂ} (hper : ∀ z, f (z + c) = f z) (z : ℂ) :
    toMeromorphicNFOn f Set.univ (z + c) = toMeromorphicNFOn f Set.univ z := by
  have hfOn : MeromorphicOn f Set.univ := fun w _ ↦ hf w
  have hnf1 : MeromorphicNFAt (toMeromorphicNFOn f Set.univ ∘ (· + c)) z :=
    meromorphicNFAt_comp_add_const_iff_meromorphicNFAt.mpr
      (meromorphicNFOn_toMeromorphicNFOn f Set.univ (Set.mem_univ (z + c)))
  have hnf2 : MeromorphicNFAt (toMeromorphicNFOn f Set.univ) z :=
    meromorphicNFOn_toMeromorphicNFOn f Set.univ (Set.mem_univ z)
  have hshift : Tendsto (· + c) (𝓝[≠] z) (𝓝[≠] (z + c)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_add_const c).tendsto z |>.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with w hw heq; exact hw (add_right_cancel heq))
  refine (hnf1.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hnf2).mp ?_ |>.eq_of_nhds
  filter_upwards [hshift.eventually (hfOn.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ _)),
    hfOn.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z)] with w hw1 hw2
  simp only [Function.comp_apply] at hw1 ⊢; rw [hw1, hper w, ← hw2]

/-- **Doubly-periodic Cauchy residue theorem**: if `f : ℂ → ℂ` is meromorphic on `ℂ` and doubly
periodic with respect to `periodLattice τ` (`f (z + 1) = f z` and `f (z + τ) = f z`), and the
boundary of the shifted fundamental parallelogram `periodParallelogram τ z₀` avoids all poles of
`f`, then the sum of the residues of `f` over any finite subset `S ⊆ openPeriodParallelogram τ z₀`
containing all poles of `f` in `openPeriodParallelogram τ z₀` equals `0`. -/
theorem sum_residue_eq_zero_of_periodic_periodLattice (τ : ℍ) (z₀ : ℂ) {f : ℂ → ℂ}
    (hf : ∀ z, MeromorphicAt f z)
    (hper1 : ∀ z, f (z + 1) = f z) (hperτ : ∀ z, f (z + (τ : ℂ)) = f z)
    (hbd : ∀ z ∈ (periodParallelogram τ z₀).boundary ℝ, 0 ≤ meromorphicOrderAt f z)
    {S : Finset ℂ} (hS_sub : ∀ s ∈ S, s ∈ openPeriodParallelogram τ z₀)
    (hS_poles : ∀ z ∈ openPeriodParallelogram τ z₀, meromorphicOrderAt f z < 0 → z ∈ S) :
    ∑ s ∈ S, TauCeti.Contour.residue f s = 0 := by
  classical
  have hfOn : MeromorphicOn f Set.univ := fun z _ ↦ hf z
  let g : ℂ → ℂ := toMeromorphicNFOn f Set.univ
  have hg_nf : MeromorphicNFOn g Set.univ := meromorphicNFOn_toMeromorphicNFOn f Set.univ
  have hg_res : ∀ z, TauCeti.Contour.residue g z = TauCeti.Contour.residue f z := fun z ↦
    TauCeti.Contour.residue_congr_nhdsNE (hfOn.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z))
  have hg_analytic : ∀ z, 0 ≤ meromorphicOrderAt f z → AnalyticAt ℂ g z := fun z hz ↦
    (hg_nf (Set.mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
      (by rwa [meromorphicOrderAt_toMeromorphicNFOn hfOn (Set.mem_univ z)])
  obtain ⟨R, hR⟩ := (isCompact_closedPeriodParallelogram τ z₀).isBounded.subset_ball (0 : ℂ)
  let U : Set ℂ := Metric.ball (0 : ℂ) R
  have hpoles_fin : {z ∈ Metric.closedBall (0 : ℂ) R | meromorphicOrderAt f z < 0}.Finite := by
    refine (isCompact_closedBall (0 : ℂ) R).finite_sdiff_of_mem_codiscreteWithin
      (s := {z | 0 ≤ meromorphicOrderAt f z}) ?_ |>.subset fun z hz ↦ ⟨hz.1, not_le.mpr hz.2⟩
    filter_upwards [codiscreteWithin_mono (Set.subset_univ _) hfOn.analyticAt_mem_codiscreteWithin]
      with z hz using hz.meromorphicOrderAt_nonneg
  let T : Finset ℂ := (hpoles_fin.subset (fun z hz ↦ ⟨Metric.ball_subset_closedBall hz.1, hz.2⟩ :
    {z ∈ U | meromorphicOrderAt f z < 0} ⊆
      {z ∈ Metric.closedBall (0 : ℂ) R | meromorphicOrderAt f z < 0})).toFinset
  have hT_mem : ∀ z, z ∈ T ↔ z ∈ U ∧ meromorphicOrderAt f z < 0 := fun z ↦ by
    simp [T, Set.Finite.mem_toFinset]
  have hT_off : ∀ s ∈ T, s ∉ TauCeti.Contour.Cycle.trace (periodParallelogram τ z₀).contourCycle :=
    fun s hs htr ↦ not_lt.mpr (hbd s (Polygon.trace_contourCycle (periodParallelogram τ z₀) ▸ htr))
      ((hT_mem s).mp hs).2
  have hres_thm := TauCeti.Contour.Cycle.classicalResidueTheorem_nullHomologous
    (f := g) (S := T) (U := U) Metric.isOpen_ball
    (fun z ⟨hzU, hzT⟩ ↦ (hg_analytic z (by_contra fun hlt ↦
      hzT ((hT_mem z).mpr ⟨hzU, lt_of_not_ge hlt⟩))).differentiableAt.differentiableWithinAt)
    (by rw [TauCeti.Contour.Cycle.isIn_iff, Polygon.trace_contourCycle]
        exact (boundary_periodParallelogram_subset_closed τ z₀).trans hR) hT_off
    (TauCeti.Contour.Cycle.isNullHomologous_iff.mpr fun z hzU ↦
      windingNumber_periodParallelogram_of_not_mem_closed τ z₀ fun hcl ↦ hzU (hR hcl))
  simp only [smul_eq_mul] at hres_thm
  rw [integral_periodParallelogram_eq_zero τ z₀ (toMeromorphicNFOn_periodic hf hper1)
    (toMeromorphicNFOn_periodic hf hperτ)
    (fun z hz ↦ (hg_analytic z (hbd z hz)).continuousAt.continuousWithinAt)] at hres_thm
  let T₀ : Finset ℂ := T.filter (· ∈ openPeriodParallelogram τ z₀)
  have hsumT_eq : ∑ s ∈ T, TauCeti.Contour.Cycle.windingNumber s
      (periodParallelogram τ z₀).contourCycle * TauCeti.Contour.residue g s =
      ∑ s ∈ T₀, TauCeti.Contour.residue f s :=
    (Finset.sum_filter_of_ne fun s hs hne ↦ by_contra fun hnot_op ↦ hne <| by
      rw [windingNumber_periodParallelogram_of_not_mem_closed τ z₀ (fun hcl ↦ hT_off s hs
        ((Polygon.trace_contourCycle (periodParallelogram τ z₀)).symm ▸
          mem_boundary_of_closed_not_open τ z₀ hcl hnot_op)), zero_mul]).symm.trans
      (Finset.sum_congr rfl fun s hs ↦ by
        rw [windingNumber_periodParallelogram_of_mem_open τ z₀ (Finset.mem_filter.mp hs).2,
          one_mul, hg_res s])
  rw [(Finset.sum_subset (fun s hs ↦ hS_poles s (Finset.mem_filter.mp hs).2
        ((hT_mem s).mp (Finset.mem_filter.mp hs).1).2) fun s hsS hsT₀ ↦
      TauCeti.Contour.residue_eq_zero_of_meromorphicOrderAt_nonneg (hf s) (by_contra fun hlt ↦
        hsT₀ (Finset.mem_filter.mpr ⟨(hT_mem s).mpr
          ⟨hR (open_subset_closedPeriodParallelogram τ z₀ (hS_sub s hsS)), lt_of_not_ge hlt⟩,
          hS_sub s hsS⟩))).symm, ← hsumT_eq]
  exact (mul_eq_zero.mp hres_thm.symm).resolve_left (by simp [Real.pi_ne_zero, Complex.I_ne_zero])

/-- **No elliptic function has a unique simple pole modulo its period lattice**: there is no
meromorphic function `f : ℂ → ℂ`, doubly periodic with respect to `periodLattice τ`, having a
simple pole at `p` and no poles outside `p + periodLattice τ`. -/
theorem not_exists_periodic_single_simple_pole (τ : ℍ) {f : ℂ → ℂ} (hf : ∀ z, MeromorphicAt f z)
    (hper1 : ∀ z, f (z + 1) = f z) (hperτ : ∀ z, f (z + (τ : ℂ)) = f z) {p : ℂ}
    (hp : meromorphicOrderAt f p = -1)
    (huniq : ∀ z, meromorphicOrderAt f z < 0 → z - p ∈ periodLattice τ) : False := by
  let z₀ : ℂ := p - (1 / 2 : ℂ) - (1 / 2 : ℂ) * (τ : ℂ)
  have hp_eq : z₀ + (1 / 2 : ℂ) + (1 / 2 : ℂ) * (τ : ℂ) = p := by dsimp only [z₀]; ring
  have hp_open : p ∈ openPeriodParallelogram τ z₀ := hp_eq ▸ center_mem_openPeriodParallelogram τ z₀
  have hp_repr : p = z₀ + ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * (τ : ℂ) := by
    rw [← hp_eq]; push_cast; ring
  have huniq_closed : ∀ z ∈ closedPeriodParallelogram τ z₀, z - p ∈ periodLattice τ → z = p := by
    rintro z ⟨s, hs, t, ht, rfl⟩ hmem
    obtain ⟨m, n, hmn⟩ := mem_periodLattice_iff.mp hmem
    rw [hp_repr] at hmn
    obtain ⟨hsm, htn⟩ := periodCoords_inj τ z₀ (show z₀ + (s : ℂ) + (t : ℂ) * (τ : ℂ) =
      z₀ + ((m + 1 / 2 : ℝ) : ℂ) + ((n + 1 / 2 : ℝ) : ℂ) * (τ : ℂ) by
        rw [show z₀ + (s : ℂ) + (t : ℂ) * (τ : ℂ) =
          (z₀ + ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * (τ : ℂ)) + ((m : ℂ) + (n : ℂ) * (τ : ℂ))
          by linear_combination -hmn]; push_cast; ring)
    have hz0 : ∀ (k : ℤ) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 → x = k + 1 / 2 → k = 0 := fun k x hx h ↦ by
      have : k < (1 : ℤ) := by exact_mod_cast (by linarith [hx.2, h] : (k : ℝ) < 1)
      have : (-1 : ℤ) < k := by exact_mod_cast (by linarith [hx.1, h] : (-1 : ℝ) < k)
      omega
    rw [hsm, htn, hz0 m s hs hsm, hz0 n t ht htn, hp_repr]; push_cast; ring
  have hres0 : TauCeti.Contour.residue f p = 0 := by
    simpa using sum_residue_eq_zero_of_periodic_periodLattice τ z₀ hf hper1 hperτ
      (fun z hz ↦ by_contra fun hlt ↦
        Set.disjoint_left.mp (open_disjoint_boundary_periodParallelogram τ z₀) hp_open
          (huniq_closed z (boundary_periodParallelogram_subset_closed τ z₀ hz)
            (huniq z (lt_of_not_ge hlt)) ▸ hz))
      (S := {p}) (fun s hs ↦ (Finset.mem_singleton.mp hs) ▸ hp_open)
      (fun z hz hlt ↦ Finset.mem_singleton.mpr (huniq_closed z
        (open_subset_closedPeriodParallelogram τ z₀ hz) (huniq z hlt)))
  rw [TauCeti.Contour.residue_eq_meromorphicTrailingCoeffAt_of_order_eq_neg_one hp] at hres0
  exact (hf p).meromorphicTrailingCoeffAt_ne_zero (by rw [hp]; decide) hres0

end DoublyPeriodicResidue

end Complex
