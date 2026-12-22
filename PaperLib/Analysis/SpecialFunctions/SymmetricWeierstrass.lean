module

public import PaperLib.Analysis.SpecialFunctions.WeierstrassHalfPeriod
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Automorphism
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem
import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization
import TauCeti.Geometry.Manifold.Complex.Analytic

/-!
# Topological Involution Descent, Riemann Sphere Involutions, and Symmetric Weierstrass Functions

Reusable foundations in topology, one-dimensional complex geometry, and elliptic function theory:
1. **Topological involution descent (`Topology`)**: continuous involutions `IsContInvolution`,
   `toHomeomorph`, descent `existsUnique_contInvolution_semiconj` along continuous open surjections,
   and `involution_image_eq_iff_preimage_eq`.
2. **Holomorphic and anti-holomorphic involutions of the Riemann sphere (`OnePoint`)**:
   `OnePoint.conjMap`, `OnePoint.mdifferentiable_conjMap_comp_conjMap`,
   `OnePoint.holomorphic_involution_eq_mobius`,
   `OnePoint.antiholomorphic_involution_eq_conj_mobius`,
   and sharpness counterexample `OnePoint.not_involutive_smul_diag_two`.
3. **Karcher's symmetric Weierstrass function (`PeriodPair`)**: `weierstrassP_eq_iff`,
   `weierstrassP_sub_halfPeriod₃_mul`, `symmQuarterPos`, `symmQuarterNeg`, `symmScale`,
   `symmWeierstrassP`, `symmConst`, `symmBranchVal`, functional equations, factored ODE
   `(P')² = c P (P - a) (P + a⁻¹)`, rescaling equivariance under `ℂˣ`, two-to-one fiber
   characterization, analyticity off `h₃ + Λ`, and `lemniscatic.symmBranchVal = 1`.
-/

@[expose] public section

/-! ## Part 1: Topological Involution Descent -/

namespace Topology

section ContInvolution

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A self-map `I : X → X` of a topological space is a *continuous involution* if it is continuous
and satisfies `I (I x) = x` for all `x`. -/
def IsContInvolution (I : X → X) : Prop :=
  Continuous I ∧ Function.Involutive I

/-- Definitional unfolding of `Topology.IsContInvolution`. -/
lemma isContInvolution_def {I : X → X} :
    IsContInvolution I ↔ Continuous I ∧ Function.Involutive I := Iff.rfl

@[simp, grind =]
lemma isContInvolution_iff {I : X → X} :
    IsContInvolution I ↔ Continuous I ∧ Function.Involutive I := Iff.rfl

/-- A continuous involution is continuous. -/
lemma IsContInvolution.continuous {I : X → X} (hI : IsContInvolution I) : Continuous I := hI.1

/-- A continuous involution is involutive. -/
lemma IsContInvolution.involutive {I : X → X} (hI : IsContInvolution I) : Function.Involutive I :=
  hI.2

/-- Every continuous involution is bijective. -/
lemma IsContInvolution.bijective {I : X → X} (hI : IsContInvolution I) : Function.Bijective I :=
  hI.2.bijective

/-- The self-homeomorphism of `X` determined by a continuous involution `I`. -/
def IsContInvolution.toHomeomorph {I : X → X} (hI : IsContInvolution I) : X ≃ₜ X where
  toFun := I; invFun := I; left_inv := hI.2; right_inv := hI.2
  continuous_toFun := hI.1; continuous_invFun := hI.1

@[simp, grind =]
lemma IsContInvolution.toHomeomorph_apply {I : X → X} (hI : IsContInvolution I) (x : X) :
    hI.toHomeomorph x = I x := rfl

@[simp, grind =]
lemma IsContInvolution.toHomeomorph_symm_apply {I : X → X} (hI : IsContInvolution I) (x : X) :
    hI.toHomeomorph.symm x = I x := rfl

@[simp, grind =]
lemma IsContInvolution.toHomeomorph_symm {I : X → X} (hI : IsContInvolution I) :
    hI.toHomeomorph.symm = hI.toHomeomorph := rfl

/-- **Topological involution descent.** A continuous involution `I` on `X` descends uniquely to a
continuous involution `J` on `Y` semiconjugate to `I` along a continuous open surjection
`f : X → Y` if and only if `I` respects the fibers of `f`. -/
theorem existsUnique_contInvolution_semiconj {I : X → X} {f : X → Y}
    (hI : IsContInvolution I) (hf_cont : Continuous f) (hf_open : IsOpenMap f)
    (hf_surj : Function.Surjective f) :
    (∃! J : Y → Y, IsContInvolution J ∧ ∀ x, J (f x) = f (I x)) ↔
      (∀ x y, f x = f y → f (I x) = f (I y)) := by
  constructor
  · rintro ⟨J, ⟨-, hsemi⟩, -⟩ x y hxy
    rw [← hsemi x, ← hsemi y, hxy]
  · intro hcompat
    let J : Y → Y := fun y ↦ f (I (hf_surj y).choose)
    have hsemi : ∀ x, J (f x) = f (I x) := fun x ↦
      hcompat (hf_surj (f x)).choose x (hf_surj (f x)).choose_spec
    have hJ_inv : Function.Involutive J := fun y ↦ by
      obtain ⟨x, rfl⟩ := hf_surj y
      rw [hsemi x, hsemi (I x), hI.involutive x]
    have hJ_cont : Continuous J := by
      rw [continuous_def]; intro U hU
      have hpre : f ⁻¹' (J ⁻¹' U) = I ⁻¹' (f ⁻¹' U) := by
        ext x; simp only [Set.mem_preimage, hsemi]
      have hEq : f '' (I ⁻¹' (f ⁻¹' U)) = J ⁻¹' U := by
        rw [← hpre, Set.image_preimage_eq _ hf_surj]
      rw [← hEq]; exact hf_open _ ((hU.preimage hf_cont).preimage hI.1)
    refine ⟨J, ⟨⟨hJ_cont, hJ_inv⟩, hsemi⟩, ?_⟩
    rintro J' ⟨-, hsemi'⟩; ext y; obtain ⟨x, rfl⟩ := hf_surj y; rw [hsemi', hsemi]

end ContInvolution

private lemma involutive_image_eq_iff {Z : Type*} {K : Z → Z} (hK : Function.Involutive K)
    (S : Set Z) : K '' S = S ↔ ∀ z, z ∈ S ↔ K z ∈ S := by
  refine ⟨fun hS z ↦ ⟨fun hz ↦ hS ▸ ⟨z, hz, rfl⟩, fun hKz ↦ hS ▸ ⟨K z, hKz, hK z⟩⟩, fun hiff ↦ ?_⟩
  ext z
  exact ⟨by rintro ⟨w, hw, rfl⟩; exact (hiff w).mp hw, fun hz ↦ ⟨K z, (hiff z).mp hz, hK z⟩⟩

/-- For involutions `I` on `X` and `J` on `Y` semiconjugate along a surjection `f : X → Y`, a
subset `F ⊆ Y` is `J`-invariant if and only if its preimage `f ⁻¹' F` is `I`-invariant. -/
theorem involution_image_eq_iff_preimage_eq {X Y : Type*} {I : X → X} {J : Y → Y} {f : X → Y}
    (hI : Function.Involutive I) (hJ : Function.Involutive J) (hf : Function.Surjective f)
    (hsemi : ∀ x, J (f x) = f (I x)) (F : Set Y) :
    J '' F = F ↔ I '' (f ⁻¹' F) = f ⁻¹' F := by
  rw [involutive_image_eq_iff hJ F, involutive_image_eq_iff hI (f ⁻¹' F)]
  refine ⟨fun h x ↦ by simpa only [Set.mem_preimage, ← hsemi x] using h (f x), fun h y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hf y; simpa only [Set.mem_preimage, ← hsemi x] using h x

end Topology

/-! ## Part 2: Holomorphic and Anti-Holomorphic Involutions of the Riemann Sphere -/

namespace OnePoint

open Filter Topology
open scoped Manifold

/-- Complex conjugation on the Riemann sphere `OnePoint ℂ`, extending `starRingEnd ℂ` by fixing
`∞`. -/
def conjMap : OnePoint ℂ → OnePoint ℂ := OnePoint.map (starRingEnd ℂ)

/-- Definitional unfolding of `OnePoint.conjMap`. -/
lemma conjMap_def : conjMap = OnePoint.map (starRingEnd ℂ) := rfl

@[simp, grind =]
lemma conjMap_coe (z : ℂ) : conjMap (z : OnePoint ℂ) = ((starRingEnd ℂ z : ℂ) : OnePoint ℂ) := rfl

@[simp, grind =]
lemma conjMap_infty : conjMap (∞ : OnePoint ℂ) = ∞ := rfl

@[simp, grind =]
lemma conjMap_conjMap (p : OnePoint ℂ) : conjMap (conjMap p) = p := by
  induction p using OnePoint.rec <;> simp

/-- Complex conjugation on `OnePoint ℂ` is an involution. -/
lemma conjMap_involutive : Function.Involutive conjMap := conjMap_conjMap

@[simp, grind =]
lemma conjMap_eq_infty_iff {p : OnePoint ℂ} : conjMap p = ∞ ↔ p = ∞ := by
  induction p using OnePoint.rec <;> simp

/-- Conjugating a Möbius transformation conjugates the entries of the acting matrix. -/
lemma conjMap_smul (g : GL (Fin 2) ℂ) (p : OnePoint ℂ) :
    conjMap (g • p) = g.map (starRingEnd ℂ) • conjMap p :=
  OnePoint.map_smul (starRingEnd ℂ) g p

/-- Complex conjugation on `OnePoint ℂ` is continuous. -/
lemma continuous_conjMap : Continuous conjMap := by
  have h : conjMap = (Homeomorph.onePointCongr Complex.conjCLE.toHomeomorph : OnePoint ℂ → _) := by
    ext p; induction p using OnePoint.rec <;> rfl
  rw [h]; exact (Homeomorph.onePointCongr Complex.conjCLE.toHomeomorph).continuous

/-- Complex conjugation on `OnePoint ℂ` is a continuous involution. -/
lemma isContInvolution_conjMap : Topology.IsContInvolution conjMap :=
  ⟨continuous_conjMap, conjMap_involutive⟩

/-- Complex conjugation on `OnePoint ℂ` as a self-homeomorphism of the Riemann sphere. -/
noncomputable def conjHomeomorph : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  isContInvolution_conjMap.toHomeomorph

@[simp, grind =]
lemma conjHomeomorph_apply (p : OnePoint ℂ) : conjHomeomorph p = conjMap p := rfl

@[simp, grind =]
lemma conjHomeomorph_symm_apply (p : OnePoint ℂ) : conjHomeomorph.symm p = conjMap p := rfl

@[simp, grind =]
lemma conjHomeomorph_symm : conjHomeomorph.symm = conjHomeomorph := rfl

private lemma hasDerivAt_conj_comp_conj {h : ℂ → ℂ} {z₀ c : ℂ} (hh : HasDerivAt h c z₀) :
    HasDerivAt (fun z ↦ starRingEnd ℂ (h (starRingEnd ℂ z))) (starRingEnd ℂ c) (starRingEnd ℂ z₀) :=
  by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hh ⊢
  have hconj_nhds : Tendsto (starRingEnd ℂ) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by
        simpa only [map_zero] using
          (Complex.continuous_conj.tendsto 0).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) ↦ by simpa using ht)
  exact ((Complex.continuous_conj.tendsto c).comp (hh.comp hconj_nhds)).congr'
    (eventually_nhdsWithin_of_forall fun t _ ↦ by
      simp [smul_eq_mul, map_mul, map_inv₀, map_sub, map_add])

private lemma chartAt_conjMap (p : OnePoint ℂ) : chartAt ℂ (conjMap p) = chartAt ℂ p := by
  induction p using OnePoint.rec <;> rfl

private lemma chartAt_apply_conjMap (p q : OnePoint ℂ) :
    chartAt ℂ p (conjMap q) = starRingEnd ℂ (chartAt ℂ p q) := by
  induction p using OnePoint.rec <;> induction q using OnePoint.rec <;> simp

private lemma conjMap_chartAt_symm (p : OnePoint ℂ) (w : ℂ) :
    conjMap ((chartAt ℂ p).symm w) = (chartAt ℂ p).symm (starRingEnd ℂ w) := by
  induction p using OnePoint.rec with
  | infty =>
    by_cases hw : w = 0
    · simp [hw]
    · have hcw : starRingEnd ℂ w ≠ 0 := by simpa using hw
      simp [invChart_symm_of_ne_zero hw, invChart_symm_of_ne_zero hcw]
  | coe _ => simp only [chartAt_coe, affineChart_symm_apply, conjMap_coe]

/-- Conjugating a holomorphic self-map of `OnePoint ℂ` by complex conjugation produces a holomorphic
self-map of `OnePoint ℂ`. -/
theorem mdifferentiable_conjMap_comp_conjMap {f : OnePoint ℂ → OnePoint ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (conjMap ∘ f ∘ conjMap) := by
  intro x
  have hcont : ContinuousAt (conjMap ∘ f ∘ conjMap) x :=
    (continuous_conjMap.comp (hf.continuous.comp continuous_conjMap)).continuousAt
  have hfx_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (conjMap x) := hf (conjMap x)
  rw [mdifferentiableAt_iff] at hfx_md ⊢
  refine ⟨hcont, ?_⟩
  have hfx := hfx_md.2
  rw [modelWithCornersSelf_coe, Set.range_id, differentiableWithinAt_univ] at hfx ⊢
  have hchart_eq :
      writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) x (conjMap ∘ f ∘ conjMap) =
        fun w : ℂ ↦ starRingEnd ℂ
          (writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) (conjMap x) f (starRingEnd ℂ w)) := by
    ext w
    simp only [writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.comp_apply, id_eq, chartAt_conjMap,
      conjMap_chartAt_symm, chartAt_apply_conjMap]
  have hpt :
      extChartAt 𝓘(ℂ) x x = starRingEnd ℂ (extChartAt 𝓘(ℂ) (conjMap x) (conjMap x)) := by
    simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.comp_apply, id_eq,
      chartAt_conjMap, chartAt_apply_conjMap, starRingEnd_self_apply]
  rw [hchart_eq, hpt]
  exact (hasDerivAt_conj_comp_conj hfx.hasDerivAt).differentiableAt

/-- **Holomorphic involutions of the Riemann sphere are Möbius transformations.** Every
holomorphic involution `I : OnePoint ℂ → OnePoint ℂ` is given by the Möbius action of some
`g ∈ GL(2, ℂ)`. -/
theorem holomorphic_involution_eq_mobius {I : OnePoint ℂ → OnePoint ℂ}
    (hI_diff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) I) (hI_inv : Function.Involutive I) :
    ∃ g : GL (Fin 2) ℂ, ∀ p, I p = g • p := by
  let φ : OnePoint ℂ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ :=
    { toFun := I, invFun := I, left_inv := hI_inv, right_inv := hI_inv,
      contMDiff_toFun := hI_diff.contMDiff, contMDiff_invFun := hI_diff.contMDiff }
  obtain ⟨g, hg⟩ := φ.exists_coe_eq_smul one_ne_zero
  exact ⟨g, fun p ↦ congrFun hg p⟩

/-- **Anti-holomorphic involutions of the Riemann sphere are conjugated Möbius transformations.**
Every involution `I : OnePoint ℂ → OnePoint ℂ` such that `conjMap ∘ I` is holomorphic has the form
`p ↦ conjMap (g • p)` for some `g ∈ GL(2, ℂ)`. -/
theorem antiholomorphic_involution_eq_conj_mobius {I : OnePoint ℂ → OnePoint ℂ}
    (hI_anti : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (conjMap ∘ I)) (hI_inv : Function.Involutive I) :
    ∃ g : GL (Fin 2) ℂ, ∀ p, I p = conjMap (g • p) := by
  have hinv_diff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (I ∘ conjMap) := by
    have heq : I ∘ conjMap = conjMap ∘ (conjMap ∘ I) ∘ conjMap := by
      ext p; simp [Function.comp_apply]
    rw [heq]; exact mdifferentiable_conjMap_comp_conjMap hI_anti
  let φ : OnePoint ℂ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ :=
    { toFun := conjMap ∘ I, invFun := I ∘ conjMap,
      left_inv := fun p ↦ by simp [Function.comp_apply, hI_inv p],
      right_inv := fun p ↦ by simp [Function.comp_apply, hI_inv (conjMap p)],
      contMDiff_toFun := hI_anti.contMDiff, contMDiff_invFun := hinv_diff.contMDiff }
  obtain ⟨g, hg⟩ := φ.exists_coe_eq_smul one_ne_zero
  refine ⟨g, fun p ↦ ?_⟩
  have hp : conjMap (I p) = g • p := congrFun hg p
  rw [← hp, conjMap_conjMap]

/-- **Sharpness counterexample.** The dilation `z ↦ 2 z` represented by `diag(2, 1) ∈ GL(2, ℂ)` is
neither a holomorphic involution nor an anti-holomorphic involution on `OnePoint ℂ`. -/
theorem not_involutive_smul_diag_two :
    ∃ g : GL (Fin 2) ℂ,
      (g : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![(2 : ℂ), 1] ∧
        ¬ Function.Involutive (fun p : OnePoint ℂ ↦ g • p) ∧
        ¬ Function.Involutive (fun p : OnePoint ℂ ↦ conjMap (g • p)) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(2 : ℂ), 1]
  let g : GL (Fin 2) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero A (by simp [A])
  have hsmul : ∀ z : ℂ, g • (z : OnePoint ℂ) = ((2 * z : ℂ) : OnePoint ℂ) := fun z ↦ by
    rw [smul_some_eq_ite]; simp [g, A]
  refine ⟨g, rfl, fun hinv ↦ ?_, fun hinv ↦ ?_⟩
  · have h1 := hinv (1 : ℂ); dsimp only at h1; rw [hsmul, hsmul, coe_eq_coe] at h1; norm_num at h1
  · have h1 := hinv (1 : ℂ); dsimp only at h1
    rw [hsmul, conjMap_coe, hsmul, conjMap_coe, coe_eq_coe] at h1
    have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := by simpa using Complex.conj_ofReal 2
    have h4 : (starRingEnd ℂ) (4 : ℂ) = 4 := by simpa using Complex.conj_ofReal 4
    rw [mul_one, h2] at h1; norm_num [h4] at h1

end OnePoint

/-! ## Part 3: Karcher's Symmetric Weierstrass Function -/

noncomputable section

namespace PeriodPair

open Complex Filter Topology

section HalfPeriodShift

variable (L : PeriodPair)

/-- **Two-to-one characterization of `℘[L]`.** Off the lattice, `℘[L](z) = ℘[L](w)` if and only if
`z ≡ ±w (mod Λ)`. -/
theorem weierstrassP_eq_iff {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) :
    ℘[L] z = ℘[L] w ↔ z - w ∈ L.lattice ∨ z + w ∈ L.lattice := by
  constructor
  · intro heq
    have hsq : ℘'[L] z ^ 2 = ℘'[L] w ^ 2 := by
      rw [L.derivWeierstrassP_sq z hz, L.derivWeierstrassP_sq w hw, heq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hd | hd
    · left
      have hpt : L.weierstrassPoint z = L.weierstrassPoint w := by
        rw [L.weierstrassPoint_of_notMem hz, L.weierstrassPoint_of_notMem hw]; simp [heq, hd]
      have hq : (QuotientAddGroup.mk z : ℂ ⧸ L.lattice.toAddSubgroup) = QuotientAddGroup.mk w :=
        L.weierstrassPointEquiv.injective (by simpa [weierstrassPointEquiv_mk] using hpt)
      rw [QuotientAddGroup.eq] at hq
      simpa [sub_eq_add_neg, add_comm] using neg_mem hq
    · right
      have hnw : -w ∉ L.lattice := by simpa using hw
      have hpt : L.weierstrassPoint z = L.weierstrassPoint (-w) := by
        rw [L.weierstrassPoint_of_notMem hz, L.weierstrassPoint_of_notMem hnw]; simp [heq, hd]
      have hq :
          (QuotientAddGroup.mk z : ℂ ⧸ L.lattice.toAddSubgroup) = QuotientAddGroup.mk (-w) :=
        L.weierstrassPointEquiv.injective (by simpa [weierstrassPointEquiv_mk] using hpt)
      rw [QuotientAddGroup.eq] at hq
      simpa [add_comm] using neg_mem hq
  · rintro (hsub | hadd)
    · have hz' : z = w + (⟨z - w, hsub⟩ : L.lattice) := by simp
      rw [hz', L.weierstrassP_add_coe]
    · have hz' : z = -w + (⟨z + w, hadd⟩ : L.lattice) := by simp
      rw [hz', L.weierstrassP_add_coe, L.weierstrassP_neg]

private lemma add_halfPeriod₃_mem_iff (z : ℂ) :
    z + L.halfPeriod₃ ∈ L.lattice ↔ z - L.halfPeriod₃ ∈ L.lattice := by
  rw [show z + L.halfPeriod₃ = (z - L.halfPeriod₃) + 2 * L.halfPeriod₃ by ring]
  exact L.lattice.add_mem_iff_left L.two_mul_halfPeriod₃_mem

/-- Off the lattice and off the shifted lattice `L.halfPeriod₃ + Λ`, `℘[L](z)` differs from `e₃`. -/
lemma weierstrassP_ne_e₃ {z : ℂ} (hz : z ∉ L.lattice) (hz3 : z - L.halfPeriod₃ ∉ L.lattice) :
    ℘[L] z ≠ L.e₃ := fun h ↦ hz3 <| by
  rwa [L.e₃_def, L.weierstrassP_eq_iff hz L.halfPeriod₃_notMem_lattice,
    L.add_halfPeriod₃_mem_iff, or_self] at h

/-- **Half-period shift identity for `℘[L]`.** Whenever `z ∉ Λ` and `z - h₃ ∉ Λ`,
`(℘(z - h₃) - e₃) (℘(z) - e₃) = (e₃ - e₁) (e₃ - e₂)`. -/
theorem weierstrassP_sub_halfPeriod₃_mul {z : ℂ} (hz : z ∉ L.lattice)
    (hz3 : z - L.halfPeriod₃ ∉ L.lattice) :
    (℘[L] (z - L.halfPeriod₃) - L.e₃) * (℘[L] z - L.e₃) = (L.e₃ - L.e₁) * (L.e₃ - L.e₂) := by
  have hshift : ℘[L] (z - L.halfPeriod₃) = ℘[L] (z + L.halfPeriod₃) := by
    have heq : z + L.halfPeriod₃ = (z - L.halfPeriod₃) +
        (⟨2 * L.halfPeriod₃, L.two_mul_halfPeriod₃_mem⟩ : L.lattice) := by
      change z + L.halfPeriod₃ = (z - L.halfPeriod₃) + 2 * L.halfPeriod₃; ring
    rw [heq, L.weierstrassP_add_coe]
  have hne : ℘[L] z ≠ ℘[L] L.halfPeriod₃ := by
    simpa only [← L.e₃_def] using L.weierstrassP_ne_e₃ hz hz3
  have hsub_ne : ℘[L] z - L.e₃ ≠ 0 := sub_ne_zero.mpr (L.weierstrassP_ne_e₃ hz hz3)
  rw [hshift, L.weierstrassP_add hz L.halfPeriod₃_notMem_lattice hne,
    L.derivWeierstrassP_halfPeriod₃, ← L.e₃_def, sub_zero]
  have hode := L.derivWeierstrassP_sq_eq_four_mul hz
  have hsum := L.e₁_add_e₂_add_e₃
  field_simp [hsub_ne]
  linear_combination hode + 4 * (L.e₃ - ℘[L] z) * (℘[L] z - L.e₃) * hsum

end HalfPeriodShift

/-! ### Karcher's symmetric Weierstrass function `symmWeierstrassP` -/

section SymmetricWeierstrass

variable (L : PeriodPair)

/-- The positive quarter-period `(ω₁ + ω₂) / 4 = h₃ / 2` where `symmWeierstrassP` takes value `i`.
-/
def symmQuarterPos : ℂ := L.halfPeriod₃ / 2

/-- The negative quarter-period `(ω₁ - ω₂) / 4 = (h₁ - h₂) / 2` where `symmWeierstrassP` takes
value `-i`. -/
def symmQuarterNeg : ℂ := (L.halfPeriod₁ - L.halfPeriod₂) / 2

/-- Definitional unfolding of `PeriodPair.symmQuarterPos`. -/
lemma symmQuarterPos_def : L.symmQuarterPos = L.halfPeriod₃ / 2 := rfl

/-- Definitional unfolding of `PeriodPair.symmQuarterNeg`. -/
lemma symmQuarterNeg_def : L.symmQuarterNeg = (L.halfPeriod₁ - L.halfPeriod₂) / 2 := rfl

private lemma quarter_notMem_lattice_aux {α β : ℚ} (hα : α.den ≠ 1) :
    (α : ℂ) * L.ω₁ + (β : ℂ) * L.ω₂ ∉ L.lattice :=
  (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := α) (β := β)).not.mpr (fun h ↦ hα h.1)

/-- The positive quarter-period does not lie in the period lattice. -/
lemma symmQuarterPos_notMem_lattice : L.symmQuarterPos ∉ L.lattice := by
  have h : (((1 / 4 : ℚ) : ℂ) * L.ω₁ + ((1 / 4 : ℚ) : ℂ) * L.ω₂) = L.symmQuarterPos := by
    rw [symmQuarterPos_def, halfPeriod₃_def]; push_cast; ring
  exact h ▸ L.quarter_notMem_lattice_aux (by norm_num)

/-- The positive quarter-period shifted by `-h₃` does not lie in the period lattice. -/
lemma symmQuarterPos_sub_halfPeriod₃_notMem_lattice :
    L.symmQuarterPos - L.halfPeriod₃ ∉ L.lattice := by
  rw [show L.symmQuarterPos - L.halfPeriod₃ = -L.symmQuarterPos by rw [symmQuarterPos_def]; ring,
    neg_mem_iff]
  exact L.symmQuarterPos_notMem_lattice

/-- The negative quarter-period does not lie in the period lattice. -/
lemma symmQuarterNeg_notMem_lattice : L.symmQuarterNeg ∉ L.lattice := by
  have h : (((1 / 4 : ℚ) : ℂ) * L.ω₁ + ((-1 / 4 : ℚ) : ℂ) * L.ω₂) = L.symmQuarterNeg := by
    rw [symmQuarterNeg_def, halfPeriod₁_def, halfPeriod₂_def]; push_cast; ring
  exact h ▸ L.quarter_notMem_lattice_aux (by norm_num)

/-- The negative quarter-period shifted by `-h₃` does not lie in the period lattice. -/
lemma symmQuarterNeg_sub_halfPeriod₃_notMem_lattice :
    L.symmQuarterNeg - L.halfPeriod₃ ∉ L.lattice := by
  have h : (((-1 / 4 : ℚ) : ℂ) * L.ω₁ + ((-3 / 4 : ℚ) : ℂ) * L.ω₂) =
      L.symmQuarterNeg - L.halfPeriod₃ := by
    rw [symmQuarterNeg_def, halfPeriod₁_def, halfPeriod₂_def, halfPeriod₃_def]; push_cast; ring
  exact h ▸ L.quarter_notMem_lattice_aux (by norm_num)

/-- At the positive quarter-period `h₃ / 2`,
`(℘(h₃ / 2) - e₃)² = (e₃ - e₁) (e₃ - e₂)`. -/
theorem weierstrassP_symmQuarterPos_sub_e₃_sq :
    (℘[L] L.symmQuarterPos - L.e₃) ^ 2 = (L.e₃ - L.e₁) * (L.e₃ - L.e₂) := by
  have hmul := L.weierstrassP_sub_halfPeriod₃_mul L.symmQuarterPos_notMem_lattice
    L.symmQuarterPos_sub_halfPeriod₃_notMem_lattice
  rwa [show L.symmQuarterPos - L.halfPeriod₃ = -L.symmQuarterPos by rw [symmQuarterPos_def]; ring,
    L.weierstrassP_neg, ← sq] at hmul

/-- `℘[L](h₃ / 2) - e₃ ≠ 0`. -/
lemma weierstrassP_symmQuarterPos_sub_e₃_ne_zero : ℘[L] L.symmQuarterPos - L.e₃ ≠ 0 := by
  intro h0
  have hsq := L.weierstrassP_symmQuarterPos_sub_e₃_sq
  rw [h0, zero_pow two_ne_zero] at hsq
  exact mul_ne_zero (sub_ne_zero.mpr L.e₃_ne_e₁) (sub_ne_zero.mpr L.e₂_ne_e₃.symm) hsq.symm

/-- The normalization constant `i / (℘[L](h₃ / 2) - e₃)` for Karcher's symmetric Weierstrass
function. -/
def symmScale : ℂ := Complex.I / (℘[L] L.symmQuarterPos - L.e₃)

/-- Definitional unfolding of `PeriodPair.symmScale`. -/
lemma symmScale_def : L.symmScale = Complex.I / (℘[L] L.symmQuarterPos - L.e₃) := rfl

/-- The normalization constant `L.symmScale` is nonzero. -/
lemma symmScale_ne_zero : L.symmScale ≠ 0 :=
  div_ne_zero Complex.I_ne_zero L.weierstrassP_symmQuarterPos_sub_e₃_ne_zero

/-- Square normalization identity `L.symmScale² * ((e₃ - e₁) * (e₃ - e₂)) = -1`. -/
theorem symmScale_sq_mul : L.symmScale ^ 2 * ((L.e₃ - L.e₁) * (L.e₃ - L.e₂)) = -1 := by
  rw [symmScale_def, ← L.weierstrassP_symmQuarterPos_sub_e₃_sq, div_pow,
    div_mul_cancel₀ _ (pow_ne_zero 2 L.weierstrassP_symmQuarterPos_sub_e₃_ne_zero), Complex.I_sq]

/-- **Karcher's symmetric Weierstrass function**
`P(z) = symmScale * (℘[L](z - h₃) - e₃)`, normalized to vanish to order `2` at `0`, have double
poles at `h₃ + Λ`, and take values `i` at `±h₃ / 2` and `-i` at `±(h₁ - h₂) / 2`. -/
def symmWeierstrassP (z : ℂ) : ℂ :=
  L.symmScale * (℘[L] (z - L.halfPeriod₃) - L.e₃)

/-- Definitional unfolding of `PeriodPair.symmWeierstrassP`. -/
lemma symmWeierstrassP_def (z : ℂ) :
    L.symmWeierstrassP z = L.symmScale * (℘[L] (z - L.halfPeriod₃) - L.e₃) := rfl

/-- The leading constant `c = 4 / L.symmScale` in the differential equation of `symmWeierstrassP`.
-/
def symmConst : ℂ := 4 / L.symmScale

/-- Definitional unfolding of `PeriodPair.symmConst`. -/
lemma symmConst_def : L.symmConst = 4 / L.symmScale := rfl

/-- The ODE constant `L.symmConst` is nonzero. -/
lemma symmConst_ne_zero : L.symmConst ≠ 0 := div_ne_zero (by norm_num) L.symmScale_ne_zero

/-- The branch value `a = P(h₁)` of Karcher's symmetric Weierstrass function at `h₁ = ω₁ / 2`. -/
def symmBranchVal : ℂ := L.symmWeierstrassP L.halfPeriod₁

/-- Definitional unfolding of `PeriodPair.symmBranchVal`. -/
lemma symmBranchVal_def : L.symmBranchVal = L.symmWeierstrassP L.halfPeriod₁ := rfl

/-- `symmWeierstrassP` is `Λ`-periodic. -/
@[simp, grind =]
lemma symmWeierstrassP_add_coe (z : ℂ) (l : L.lattice) :
    L.symmWeierstrassP (z + l) = L.symmWeierstrassP z := by
  rw [symmWeierstrassP_def, symmWeierstrassP_def, add_sub_right_comm, L.weierstrassP_add_coe]

/-- `symmWeierstrassP` is even: `P(-z) = P(z)`. -/
@[simp, grind =]
lemma symmWeierstrassP_neg (z : ℂ) : L.symmWeierstrassP (-z) = L.symmWeierstrassP z := by
  rw [symmWeierstrassP_def, symmWeierstrassP_def]
  have h2 : z + L.halfPeriod₃ = (z - L.halfPeriod₃) +
      (⟨2 * L.halfPeriod₃, L.two_mul_halfPeriod₃_mem⟩ : L.lattice) := by
    change z + L.halfPeriod₃ = (z - L.halfPeriod₃) + 2 * L.halfPeriod₃; ring
  rw [show -z - L.halfPeriod₃ = -(z + L.halfPeriod₃) by ring, L.weierstrassP_neg, h2,
    L.weierstrassP_add_coe]

/-- `symmWeierstrassP` vanishes at `0`. -/
@[simp, grind =]
lemma symmWeierstrassP_zero : L.symmWeierstrassP 0 = 0 := by
  rw [symmWeierstrassP_def, zero_sub, L.weierstrassP_neg, ← L.e₃_def, sub_self, mul_zero]

/-- `symmWeierstrassP` is analytic away from the shifted lattice `L.halfPeriod₃ + Λ`. -/
theorem analyticOnNhd_symmWeierstrassP :
    AnalyticOnNhd ℂ L.symmWeierstrassP {z : ℂ | z - L.halfPeriod₃ ∉ L.lattice} := fun z hz ↦
  analyticAt_const.mul ((AnalyticAt.comp (g := fun u ↦ ℘[L] u) (f := fun w ↦ w - L.halfPeriod₃)
    (L.analyticOnNhd_weierstrassP (z - L.halfPeriod₃) hz)
    (analyticAt_id.sub analyticAt_const)).sub analyticAt_const)

/-- Away from `L.halfPeriod₃ + Λ`, `symmWeierstrassP` has derivative
`L.symmScale * ℘'[L](z - L.halfPeriod₃)`. -/
theorem hasDerivAt_symmWeierstrassP {z : ℂ} (hz3 : z - L.halfPeriod₃ ∉ L.lattice) :
    HasDerivAt L.symmWeierstrassP (L.symmScale * ℘'[L] (z - L.halfPeriod₃)) z :=
  (((L.hasDerivAt_weierstrassP hz3).comp_sub_const z L.halfPeriod₃).sub_const L.e₃).const_mul
    L.symmScale

/-- Formula for `deriv L.symmWeierstrassP z` away from `L.halfPeriod₃ + Λ`. -/
lemma deriv_symmWeierstrassP {z : ℂ} (hz3 : z - L.halfPeriod₃ ∉ L.lattice) :
    deriv L.symmWeierstrassP z = L.symmScale * ℘'[L] (z - L.halfPeriod₃) :=
  (L.hasDerivAt_symmWeierstrassP hz3).deriv

/-- `symmWeierstrassP` has a critical point (double zero) at `0`. -/
@[simp]
lemma deriv_symmWeierstrassP_zero : deriv L.symmWeierstrassP 0 = 0 := by
  have h0 : (0 : ℂ) - L.halfPeriod₃ ∉ L.lattice := by
    simpa only [zero_sub, neg_mem_iff] using L.halfPeriod₃_notMem_lattice
  rw [L.deriv_symmWeierstrassP h0, zero_sub, L.derivWeierstrassP_neg,
    L.derivWeierstrassP_halfPeriod₃, neg_zero, mul_zero]

/-- `symmWeierstrassP` takes the value `i` at the positive quarter-period `h₃ / 2`. -/
@[simp, grind =]
lemma symmWeierstrassP_symmQuarterPos : L.symmWeierstrassP L.symmQuarterPos = Complex.I := by
  rw [symmWeierstrassP_def,
    show L.symmQuarterPos - L.halfPeriod₃ = -L.symmQuarterPos by rw [symmQuarterPos_def]; ring,
    L.weierstrassP_neg, symmScale_def,
    div_mul_cancel₀ _ L.weierstrassP_symmQuarterPos_sub_e₃_ne_zero]

/-- `symmWeierstrassP` takes the value `i` at `-h₃ / 2`. -/
lemma symmWeierstrassP_neg_symmQuarterPos : L.symmWeierstrassP (-L.symmQuarterPos) = Complex.I := by
  rw [symmWeierstrassP_neg, symmWeierstrassP_symmQuarterPos]

/-- **Reciprocal-negation symmetry.** For `z ∉ Λ` and `z - h₃ ∉ Λ`,
`P(z) * P(-z + h₃) = -1`. -/
theorem symmWeierstrassP_mul_rot {z : ℂ} (hz : z ∉ L.lattice)
    (hz3 : z - L.halfPeriod₃ ∉ L.lattice) :
    L.symmWeierstrassP z * L.symmWeierstrassP (-z + L.halfPeriod₃) = -1 := by
  calc
    L.symmWeierstrassP z * L.symmWeierstrassP (-z + L.halfPeriod₃)
        = L.symmScale ^ 2 * ((℘[L] (z - L.halfPeriod₃) - L.e₃) * (℘[L] z - L.e₃)) := by
          rw [symmWeierstrassP_def, symmWeierstrassP_def,
            show -z + L.halfPeriod₃ - L.halfPeriod₃ = -z by ring, L.weierstrassP_neg]; ring
    _ = L.symmScale ^ 2 * ((L.e₃ - L.e₁) * (L.e₃ - L.e₂)) := by
          rw [L.weierstrassP_sub_halfPeriod₃_mul hz hz3]
    _ = -1 := L.symmScale_sq_mul

/-- Reciprocal-negation form of `symmWeierstrassP_mul_rot`:
`P(-z + h₃) = -(P(z))⁻¹` for `z ∉ Λ` and `z - h₃ ∉ Λ`. -/
theorem symmWeierstrassP_neg_add_halfPeriod₃ {z : ℂ} (hz : z ∉ L.lattice)
    (hz3 : z - L.halfPeriod₃ ∉ L.lattice) :
    L.symmWeierstrassP (-z + L.halfPeriod₃) = -(L.symmWeierstrassP z)⁻¹ := by
  have hmul := L.symmWeierstrassP_mul_rot hz hz3
  have hp : L.symmWeierstrassP z ≠ 0 := fun h0 ↦ by simp [h0] at hmul
  field_simp [hp] at hmul ⊢; linear_combination hmul

/-- **Midpoint reciprocal-negation law.** Whenever `2 v - h₃ ∈ Λ` and `p + q = 2 v` with `p ∉ Λ`
and `p - h₃ ∉ Λ`, one has `P(q) = -(P(p))⁻¹`. -/
theorem symmWeierstrassP_midpoint {v p q : ℂ} (hv : 2 * v - L.halfPeriod₃ ∈ L.lattice)
    (hpq : p + q = 2 * v) (hp : p ∉ L.lattice) (hp3 : p - L.halfPeriod₃ ∉ L.lattice) :
    L.symmWeierstrassP q = -(L.symmWeierstrassP p)⁻¹ := by
  have hq : q = (-p + L.halfPeriod₃) + (⟨2 * v - L.halfPeriod₃, hv⟩ : L.lattice) := by
    change q = (-p + L.halfPeriod₃) + (2 * v - L.halfPeriod₃); linear_combination hpq
  rw [hq, L.symmWeierstrassP_add_coe, L.symmWeierstrassP_neg_add_halfPeriod₃ hp hp3]

/-- **Relation between classical `℘[L]` and `symmWeierstrassP`.** For `z ∉ Λ` and `z - h₃ ∉ Λ`,
`℘[L](z) = (-symmScale⁻¹) / P(z) + e₃`. -/
theorem weierstrassP_eq_affine_inv_symmWeierstrassP {z : ℂ} (hz : z ∉ L.lattice)
    (hz3 : z - L.halfPeriod₃ ∉ L.lattice) :
    ℘[L] z = (-L.symmScale⁻¹) / L.symmWeierstrassP z + L.e₃ := by
  have hmul := L.symmWeierstrassP_mul_rot hz hz3
  have hp : L.symmWeierstrassP z ≠ 0 := fun h0 ↦ by simp [h0] at hmul
  rw [L.symmWeierstrassP_def (-z + L.halfPeriod₃),
    show -z + L.halfPeriod₃ - L.halfPeriod₃ = -z by ring, L.weierstrassP_neg] at hmul
  have hs := L.symmScale_ne_zero
  field_simp [hp, hs]; linear_combination hmul

/-- `symmWeierstrassP` takes the value `-i` at the negative quarter-period `(h₁ - h₂) / 2`. -/
@[simp, grind =]
lemma symmWeierstrassP_symmQuarterNeg : L.symmWeierstrassP L.symmQuarterNeg = -Complex.I := by
  have hshift : L.symmQuarterNeg - L.halfPeriod₃ = -L.symmQuarterNeg +
      (⟨-L.ω₂, neg_mem L.ω₂_mem_lattice⟩ : L.lattice) := by
    change L.symmQuarterNeg - L.halfPeriod₃ = -L.symmQuarterNeg + -L.ω₂
    rw [symmQuarterNeg_def, halfPeriod₁_def, halfPeriod₂_def, halfPeriod₃_def]; ring
  have h℘_eq : ℘[L] (L.symmQuarterNeg - L.halfPeriod₃) = ℘[L] L.symmQuarterNeg := by
    rw [hshift, L.weierstrassP_add_coe, L.weierstrassP_neg]
  have hsq : (℘[L] L.symmQuarterNeg - L.e₃) ^ 2 = (℘[L] L.symmQuarterPos - L.e₃) ^ 2 := by
    have hmul := L.weierstrassP_sub_halfPeriod₃_mul L.symmQuarterNeg_notMem_lattice
      L.symmQuarterNeg_sub_halfPeriod₃_notMem_lattice
    rwa [h℘_eq, ← sq, ← L.weierstrassP_symmQuarterPos_sub_e₃_sq] at hmul
  have hne : ℘[L] L.symmQuarterNeg ≠ ℘[L] L.symmQuarterPos := by
    intro heq
    rcases (L.weierstrassP_eq_iff L.symmQuarterNeg_notMem_lattice
      L.symmQuarterPos_notMem_lattice).mp heq with hsub | hadd
    · rw [show L.symmQuarterNeg - L.symmQuarterPos = -L.halfPeriod₂ by
        rw [symmQuarterNeg_def, symmQuarterPos_def, halfPeriod₁_def, halfPeriod₂_def,
          halfPeriod₃_def]; ring, neg_mem_iff] at hsub
      exact L.halfPeriod₂_notMem_lattice hsub
    · rw [show L.symmQuarterNeg + L.symmQuarterPos = L.halfPeriod₁ by
        rw [symmQuarterNeg_def, symmQuarterPos_def, halfPeriod₁_def, halfPeriod₂_def,
          halfPeriod₃_def]; ring] at hadd
      exact L.halfPeriod₁_notMem_lattice hadd
  have hneg : ℘[L] L.symmQuarterNeg - L.e₃ = -(℘[L] L.symmQuarterPos - L.e₃) :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_left (fun hpos ↦ hne (sub_left_inj.mp hpos))
  rw [symmWeierstrassP_def, h℘_eq, hneg, mul_neg, symmScale_def,
    div_mul_cancel₀ _ L.weierstrassP_symmQuarterPos_sub_e₃_ne_zero]

/-- `symmWeierstrassP` takes the value `-i` at `-(h₁ - h₂) / 2`. -/
lemma symmWeierstrassP_neg_symmQuarterNeg :
    L.symmWeierstrassP (-L.symmQuarterNeg) = -Complex.I := by
  rw [symmWeierstrassP_neg, symmWeierstrassP_symmQuarterNeg]

/-- Explicit expression `L.symmBranchVal = L.symmScale * (L.e₂ - L.e₃)`. -/
lemma symmBranchVal_eq : L.symmBranchVal = L.symmScale * (L.e₂ - L.e₃) := by
  rw [symmBranchVal_def, symmWeierstrassP_def,
    show L.halfPeriod₁ - L.halfPeriod₃ = -L.halfPeriod₂ by
      rw [halfPeriod₁_def, halfPeriod₂_def, halfPeriod₃_def]; ring,
    L.weierstrassP_neg, ← L.e₂_def]

/-- The branch value `L.symmBranchVal` is nonzero. -/
lemma symmBranchVal_ne_zero : L.symmBranchVal ≠ 0 := by
  rw [symmBranchVal_eq]; exact mul_ne_zero L.symmScale_ne_zero (sub_ne_zero.mpr L.e₂_ne_e₃)

/-- Explicit expression `L.symmWeierstrassP L.halfPeriod₂ = L.symmScale * (L.e₁ - L.e₃)`. -/
lemma symmWeierstrassP_halfPeriod₂_eq :
    L.symmWeierstrassP L.halfPeriod₂ = L.symmScale * (L.e₁ - L.e₃) := by
  rw [symmWeierstrassP_def,
    show L.halfPeriod₂ - L.halfPeriod₃ = -L.halfPeriod₁ by
      rw [halfPeriod₁_def, halfPeriod₂_def, halfPeriod₃_def]; ring,
    L.weierstrassP_neg, ← L.e₁_def]

/-- At the second half-period `h₂ = ω₂ / 2`, `P(h₂) = -a⁻¹`. -/
@[simp, grind =]
lemma symmWeierstrassP_halfPeriod₂ : L.symmWeierstrassP L.halfPeriod₂ = -L.symmBranchVal⁻¹ := by
  have h13 : L.halfPeriod₁ - L.halfPeriod₃ ∉ L.lattice := by
    rw [show L.halfPeriod₁ - L.halfPeriod₃ = -L.halfPeriod₂ by
      rw [halfPeriod₁_def, halfPeriod₂_def, halfPeriod₃_def]; ring, neg_mem_iff]
    exact L.halfPeriod₂_notMem_lattice
  rw [show L.halfPeriod₂ = -L.halfPeriod₁ + L.halfPeriod₃ by
      rw [halfPeriod₁_def, halfPeriod₂_def, halfPeriod₃_def]; ring,
    L.symmWeierstrassP_neg_add_halfPeriod₃ L.halfPeriod₁_notMem_lattice h13, symmBranchVal_def]

/-- **Two-to-one characterization of `symmWeierstrassP`.** Away from `h₃ + Λ`, `P(z) = P(w)` if
and only if `z ≡ ±w (mod Λ)`. -/
theorem symmWeierstrassP_eq_iff {z w : ℂ} (hz : z - L.halfPeriod₃ ∉ L.lattice)
    (hw : w - L.halfPeriod₃ ∉ L.lattice) :
    L.symmWeierstrassP z = L.symmWeierstrassP w ↔ z - w ∈ L.lattice ∨ z + w ∈ L.lattice := by
  rw [symmWeierstrassP_def, symmWeierstrassP_def, mul_right_inj' L.symmScale_ne_zero, sub_left_inj,
    L.weierstrassP_eq_iff hz hw,
    show z - L.halfPeriod₃ - (w - L.halfPeriod₃) = z - w by ring,
    show z - L.halfPeriod₃ + (w - L.halfPeriod₃) = (z + w) - 2 * L.halfPeriod₃ by ring,
    L.lattice.sub_mem_iff_left L.two_mul_halfPeriod₃_mem]

/-- Away from `h₃ + Λ`, `symmWeierstrassP` vanishes exactly on the period lattice `Λ`. -/
theorem symmWeierstrassP_eq_zero_iff {z : ℂ} (hz : z - L.halfPeriod₃ ∉ L.lattice) :
    L.symmWeierstrassP z = 0 ↔ z ∈ L.lattice := by
  have h0 : (0 : ℂ) - L.halfPeriod₃ ∉ L.lattice := by
    simpa only [zero_sub, neg_mem_iff] using L.halfPeriod₃_notMem_lattice
  rw [← L.symmWeierstrassP_zero, L.symmWeierstrassP_eq_iff hz h0, sub_zero, add_zero, or_self]

/-- **Factored differential equation for Karcher's symmetric Weierstrass function.** For
`z - h₃ ∉ Λ`,
`(P'(z))² = c P(z) (P(z) - a) (P(z) + a⁻¹)`. -/
theorem deriv_symmWeierstrassP_sq {z : ℂ} (hz3 : z - L.halfPeriod₃ ∉ L.lattice) :
    (deriv L.symmWeierstrassP z) ^ 2 =
      L.symmConst * L.symmWeierstrassP z * (L.symmWeierstrassP z - L.symmBranchVal) *
        (L.symmWeierstrassP z + L.symmBranchVal⁻¹) := by
  have hinv : L.symmBranchVal⁻¹ = -(L.symmScale * (L.e₁ - L.e₃)) := by
    have h2 := L.symmWeierstrassP_halfPeriod₂
    rw [L.symmWeierstrassP_halfPeriod₂_eq] at h2; linear_combination h2
  rw [L.deriv_symmWeierstrassP hz3, mul_pow, L.derivWeierstrassP_sq_eq_four_mul hz3,
    symmConst_def, symmWeierstrassP_def, hinv, symmBranchVal_eq]
  have hs := L.symmScale_ne_zero; field_simp [hs]; ring

/-! ### Rescaling equivariance under `ℂˣ` -/

@[simp] lemma halfPeriod₁_smul (a : ℂˣ) : (a • L).halfPeriod₁ = a * L.halfPeriod₁ := by
  rw [halfPeriod₁_def, halfPeriod₁_def, smul_ω₁, mul_div_assoc]

@[simp] lemma halfPeriod₂_smul (a : ℂˣ) : (a • L).halfPeriod₂ = a * L.halfPeriod₂ := by
  rw [halfPeriod₂_def, halfPeriod₂_def, smul_ω₂, mul_div_assoc]

@[simp] lemma halfPeriod₃_smul (a : ℂˣ) : (a • L).halfPeriod₃ = a * L.halfPeriod₃ := by
  rw [halfPeriod₃_def, halfPeriod₃_def, smul_ω₁, smul_ω₂]; ring

@[simp] lemma symmQuarterPos_smul (a : ℂˣ) : (a • L).symmQuarterPos = a * L.symmQuarterPos := by
  rw [symmQuarterPos_def, symmQuarterPos_def, halfPeriod₃_smul, mul_div_assoc]

@[simp] lemma e₃_smul (a : ℂˣ) : (a • L).e₃ = L.e₃ / (a : ℂ) ^ 2 := by
  rw [e₃_def, e₃_def, halfPeriod₃_smul, weierstrassP_smul]

@[simp] lemma symmScale_smul (a : ℂˣ) : (a • L).symmScale = (a : ℂ) ^ 2 * L.symmScale := by
  rw [symmScale_def, symmScale_def, symmQuarterPos_smul, weierstrassP_smul, e₃_smul, ← sub_div,
    div_div_eq_mul_div, mul_comm, mul_div_assoc]

/-- **Rescaling invariance of `symmWeierstrassP`.** For `a : ℂˣ`,
`(a • L).symmWeierstrassP (a * z) = L.symmWeierstrassP z`. -/
@[simp, grind =]
theorem symmWeierstrassP_smul (a : ℂˣ) (z : ℂ) :
    (a • L).symmWeierstrassP (a * z) = L.symmWeierstrassP z := by
  rw [symmWeierstrassP_def, symmWeierstrassP_def, symmScale_smul, halfPeriod₃_smul, ← mul_sub,
    weierstrassP_smul, e₃_smul, ← sub_div]
  have ha : (a : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 a.ne_zero
  field_simp [ha]

/-- **Rescaling law of the ODE constant.** For `a : ℂˣ`,
`(a • L).symmConst = (a : ℂ)⁻¹ ^ 2 * L.symmConst`. -/
@[simp, grind =]
theorem symmConst_smul (a : ℂˣ) : (a • L).symmConst = (a : ℂ)⁻¹ ^ 2 * L.symmConst := by
  rw [symmConst_def, symmConst_def, symmScale_smul]
  have ha : (a : ℂ) ≠ 0 := a.ne_zero; have hs := L.symmScale_ne_zero; field_simp [ha, hs]

/-- The branch value `symmBranchVal` is scale-invariant under `ℂˣ`. -/
@[simp, grind =]
lemma symmBranchVal_smul (a : ℂˣ) : (a • L).symmBranchVal = L.symmBranchVal := by
  rw [symmBranchVal_def, symmBranchVal_def, halfPeriod₁_smul, symmWeierstrassP_smul]

/-- Rescaling `L` by `a : ℂˣ` preserves `symmConst` if and only if `a = 1` or `a = -1`. -/
theorem symmConst_smul_eq_iff (a : ℂˣ) : (a • L).symmConst = L.symmConst ↔ a = 1 ∨ a = -1 := by
  rw [symmConst_smul, mul_eq_right₀ L.symmConst_ne_zero, inv_pow, inv_eq_one, sq_eq_one_iff]
  exact ⟨fun h ↦ h.imp Units.ext Units.ext, fun h ↦ h.imp (congrArg Units.val) (congrArg Units.val)⟩

end SymmetricWeierstrass

/-! ### Lemniscatic (square-torus) witness -/

section LemniscaticWitness

/-- Quarter-turn antisymmetry of `symmWeierstrassP` on the lemniscatic lattice:
`P(i z) = -P(z)`. -/
theorem symmWeierstrassP_lemniscatic_I_mul (z : ℂ) :
    lemniscatic.symmWeierstrassP (Complex.I * z) = -lemniscatic.symmWeierstrassP z := by
  let l : lemniscatic.lattice := ⟨-1, neg_mem lemniscatic.ω₁_mem_lattice⟩
  have hI2 : Complex.I ^ 2 + 1 = 0 := by rw [Complex.I_sq]; ring
  have hshift : Complex.I * z - lemniscatic.halfPeriod₃ =
      Complex.I * (z - lemniscatic.halfPeriod₃) + (l : ℂ) := by
    simp only [halfPeriod₃_def, lemniscatic_ω₁, lemniscatic_ω₂, l]
    linear_combination (1 / 2 : ℂ) * hI2
  rw [symmWeierstrassP_def, symmWeierstrassP_def, lemniscatic_e₃, sub_zero, sub_zero, hshift,
    lemniscatic.weierstrassP_add_coe, weierstrassP_lemniscatic_I_mul, mul_neg]

/-- On the lemniscatic lattice, `symmBranchVal² = 1`. -/
theorem lemniscatic_symmBranchVal_sq : lemniscatic.symmBranchVal ^ 2 = 1 := by
  have h2 : lemniscatic.halfPeriod₂ = Complex.I * lemniscatic.halfPeriod₁ := by
    rw [halfPeriod₁_def, halfPeriod₂_def, lemniscatic_ω₁, lemniscatic_ω₂]; ring
  have hneg : -lemniscatic.symmBranchVal = -lemniscatic.symmBranchVal⁻¹ := by
    calc -lemniscatic.symmBranchVal
        = lemniscatic.symmWeierstrassP (Complex.I * lemniscatic.halfPeriod₁) :=
          (symmWeierstrassP_lemniscatic_I_mul _).symm
      _ = lemniscatic.symmWeierstrassP lemniscatic.halfPeriod₂ := by rw [← h2]
      _ = -lemniscatic.symmBranchVal⁻¹ := lemniscatic.symmWeierstrassP_halfPeriod₂
  rw [sq, mul_eq_one_iff_eq_inv₀ lemniscatic.symmBranchVal_ne_zero]
  exact neg_inj.mp hneg

private lemma mem_lemniscatic_lattice_iff {z : ℂ} :
    z ∈ lemniscatic.lattice ↔ (∃ m : ℤ, z.re = m) ∧ (∃ n : ℤ, z.im = n) := by
  rw [mem_lattice]
  exact ⟨by rintro ⟨m, n, rfl⟩; exact ⟨⟨m, by simp [lemniscatic_ω₁, lemniscatic_ω₂]⟩,
      ⟨n, by simp [lemniscatic_ω₁, lemniscatic_ω₂]⟩⟩,
    by rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
       exact ⟨m, n, Complex.ext (by simp [lemniscatic_ω₁, lemniscatic_ω₂, hm])
         (by simp [lemniscatic_ω₁, lemniscatic_ω₂, hn])⟩⟩

private lemma weierstrassP_lemniscatic_conj (z : ℂ) :
    ℘[lemniscatic] (starRingEnd ℂ z) = starRingEnd ℂ (℘[lemniscatic] z) := by
  have hconj : ∀ w ∈ lemniscatic.lattice, starRingEnd ℂ w ∈ lemniscatic.lattice := fun w hw ↦ by
    obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := mem_lemniscatic_lattice_iff.mp hw
    exact mem_lemniscatic_lattice_iff.mpr
      ⟨⟨m, by simpa using hm⟩, ⟨-n, by simpa using congrArg Neg.neg hn⟩⟩
  let e : lemniscatic.lattice ≃ lemniscatic.lattice :=
    { toFun := fun l ↦ ⟨starRingEnd ℂ l.val, hconj l.val l.property⟩
      invFun := fun l ↦ ⟨starRingEnd ℂ l.val, hconj l.val l.property⟩
      left_inv := fun l ↦ Subtype.ext (starRingEnd_self_apply l.val)
      right_inv := fun l ↦ Subtype.ext (starRingEnd_self_apply l.val) }
  have h1 : HasSum (fun l : lemniscatic.lattice ↦
      starRingEnd ℂ (1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2)) (starRingEnd ℂ (℘[lemniscatic] z)) :=
    (lemniscatic.hasSum_weierstrassP z).map (starRingEnd ℂ).toAddMonoidHom
      Complex.conjCLE.continuous
  rw [← e.hasSum_iff] at h1
  exact (lemniscatic.hasSum_weierstrassP (starRingEnd ℂ z)).unique
    (h1.congr_fun fun l ↦ by simp [Function.comp_apply, e])

private lemma lemniscatic_real_notMem_lattice {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (t : ℂ) ∉ lemniscatic.lattice := fun h ↦ by
  obtain ⟨⟨m, hm⟩, -⟩ := mem_lemniscatic_lattice_iff.mp h
  simp only [Complex.ofReal_re] at hm
  have : (0 : ℤ) < m := by exact_mod_cast hm ▸ ht0
  have : m < (1 : ℤ) := by exact_mod_cast hm ▸ ht1
  omega

private lemma lemniscatic_diag_notMem_lattice {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (t : ℂ) * (1 + Complex.I) ∉ lemniscatic.lattice := fun h ↦ by
  obtain ⟨⟨m, hm⟩, -⟩ := mem_lemniscatic_lattice_iff.mp h
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.one_re,
    Complex.I_re, add_zero, mul_one, zero_mul, sub_zero] at hm
  have : (0 : ℤ) < m := by exact_mod_cast hm ▸ ht0
  have : m < (1 : ℤ) := by exact_mod_cast hm ▸ ht1
  omega

private lemma lemniscatic_weierstrassP_real_im (t : ℝ) : (℘[lemniscatic] (t : ℂ)).im = 0 := by
  have h := weierstrassP_lemniscatic_conj (t : ℂ)
  rw [Complex.conj_ofReal] at h; exact Complex.conj_eq_iff_im.mp h.symm

private lemma lemniscatic_weierstrassP_real_ne_zero {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ℘[lemniscatic] (t : ℂ) ≠ 0 := by
  rw [← lemniscatic_e₃]
  refine lemniscatic.weierstrassP_ne_e₃ (lemniscatic_real_notMem_lattice ht0 ht1) fun h ↦ ?_
  obtain ⟨-, ⟨n, hn⟩⟩ := mem_lemniscatic_lattice_iff.mp h
  simp only [halfPeriod₃_def, lemniscatic_ω₁, lemniscatic_ω₂, Complex.sub_im, Complex.ofReal_im,
    Complex.div_ofNat_im, Complex.add_im, Complex.one_im, Complex.I_im, zero_add, zero_sub] at hn
  have : 2 * n = (-1 : ℤ) := by exact_mod_cast (show (2 * n : ℝ) = -1 by linarith)
  omega

private lemma lemniscatic_weierstrassP_diag_re (t : ℝ) :
    (℘[lemniscatic] ((t : ℂ) * (1 + Complex.I))).re = 0 := by
  have hconj : starRingEnd ℂ ((t : ℂ) * (1 + Complex.I)) =
      -(Complex.I * ((t : ℂ) * (1 + Complex.I))) := by
    simp [map_mul, map_add]; ring_nf; rw [Complex.I_sq]; ring
  have h := weierstrassP_lemniscatic_conj ((t : ℂ) * (1 + Complex.I))
  rw [hconj, lemniscatic.weierstrassP_neg, weierstrassP_lemniscatic_I_mul] at h
  have hre := congrArg Complex.re h
  simp only [Complex.neg_re, Complex.conj_re] at hre; linarith

private lemma lemniscatic_weierstrassP_diag_ne_zero {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    ℘[lemniscatic] ((t : ℂ) * (1 + Complex.I)) ≠ 0 := by
  rw [← lemniscatic_e₃]
  refine lemniscatic.weierstrassP_ne_e₃ (lemniscatic_diag_notMem_lattice ht0 (by linarith))
    fun h ↦ ?_
  obtain ⟨⟨m, hm⟩, -⟩ := mem_lemniscatic_lattice_iff.mp h
  simp only [halfPeriod₃_def, lemniscatic_ω₁, lemniscatic_ω₂, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.one_re, Complex.I_re, add_zero,
    mul_one, zero_mul, sub_zero, Complex.div_ofNat_re] at hm
  have : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith)
  have : m < (0 : ℤ) := by exact_mod_cast (show (m : ℝ) < 0 by linarith)
  omega

private lemma lemniscatic_weierstrassP_sub_except_zero (z : ℂ) :
    ℘[lemniscatic] z = ℘[lemniscatic - (0 : lemniscatic.lattice)] z + 1 / z ^ 2 := by
  have h := lemniscatic.weierstrassPExcept_add (0 : lemniscatic.lattice) z
  have h0 : ((0 : lemniscatic.lattice) : ℂ) = 0 := rfl
  rw [h0, sub_zero, zero_pow two_ne_zero, div_zero, sub_zero] at h; exact h.symm

private lemma lemniscatic_pole_ivt_pos {g : ℝ → ℂ} {φ : ℂ → ℝ} {b α : ℝ}
    (hg_cont : Continuous g) (hg0 : g 0 = 0) (hφ_cont : Continuous φ)
    (hb : 0 < b) (hα : 0 < α)
    (hpole : ∀ t : ℝ, 0 < t → φ (℘[lemniscatic] (g t)) =
      φ (℘[lemniscatic - (0 : lemniscatic.lattice)] (g t)) + α / t ^ 2)
    (hnotMem : ∀ t : ℝ, 0 < t → t ≤ b → g t ∉ lemniscatic.lattice)
    (hzero_imp : ∀ t : ℝ, 0 < t → t ≤ b → φ (℘[lemniscatic] (g t)) = 0 → False) :
    0 < φ (℘[lemniscatic] (g b)) := by
  have h0c : (0 : ℂ) = ((0 : lemniscatic.lattice) : ℂ) := rfl
  have hcontAt0 :
      ContinuousAt (fun z : ℂ ↦ ℘[lemniscatic - (0 : lemniscatic.lattice)] z) (g 0) :=
    (hg0.trans h0c) ▸
      (lemniscatic.analyticAt_weierstrassPExcept (0 : lemniscatic.lattice)).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    (hφ_cont.continuousAt.comp (hcontAt0.comp (x := (0 : ℝ)) hg_cont.continuousAt)) 1 zero_lt_one
  let c : ℝ := |φ (℘[lemniscatic - (0 : lemniscatic.lattice)] 0)| + 2
  have hc_pos : 0 < c := by positivity
  let t₀ : ℝ := min (min (δ / 2) (b / 2)) (Real.sqrt (α / c))
  have ht₀_pos : 0 < t₀ := by positivity
  have ht₀_lt_b : t₀ < b := (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
  have ht₀_lt_δ : ‖t₀ - 0‖ < δ := by
    rw [sub_zero, Real.norm_eq_abs, abs_of_pos ht₀_pos]
    exact (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hbound :
      |φ (℘[lemniscatic - (0 : lemniscatic.lattice)] (g t₀)) -
        φ (℘[lemniscatic - (0 : lemniscatic.lattice)] 0)| < 1 := by
    simpa [Real.dist_eq, hg0] using hδ ht₀_lt_δ
  have hinv_gt : c ≤ α / t₀ ^ 2 := by
    have hsq : t₀ ^ 2 ≤ α / c := by
      calc t₀ ^ 2 ≤ (Real.sqrt (α / c)) ^ 2 := pow_le_pow_left₀ ht₀_pos.le (min_le_right _ _) 2
        _ = α / c := Real.sq_sqrt (by positivity)
    rw [le_div_iff₀ (pow_pos ht₀_pos 2), mul_comm]
    exact (le_div_iff₀ hc_pos).mp hsq
  have hpos₀ : 0 < φ (℘[lemniscatic] (g t₀)) := by
    have h1 := (abs_sub_lt_iff.mp hbound).2
    have h2 := neg_le_abs (φ (℘[lemniscatic - (0 : lemniscatic.lattice)] 0))
    linarith [hpole t₀ ht₀_pos, hinv_gt]
  by_contra hle; push Not at hle
  have hcont_on : ContinuousOn (fun t : ℝ ↦ φ (℘[lemniscatic] (g t))) (Set.Icc t₀ b) := fun t ht ↦
    (hφ_cont.continuousAt.comp ((lemniscatic.analyticOnNhd_weierstrassP (g t)
      (hnotMem t (ht₀_pos.trans_le ht.1) ht.2)).continuousAt.comp
        hg_cont.continuousAt)).continuousWithinAt
  obtain ⟨t, ht, htz⟩ := intermediate_value_Icc' ht₀_lt_b.le hcont_on ⟨hle, hpos₀.le⟩
  exact hzero_imp t (ht₀_pos.trans_le ht.1) ht.2 htz

private lemma lemniscatic_e₁_re_pos : 0 < lemniscatic.e₁.re := by
  have h := lemniscatic_pole_ivt_pos (g := fun t : ℝ ↦ (t : ℂ)) (φ := Complex.re) (b := 1 / 2)
    (α := 1) Complex.continuous_ofReal rfl Complex.continuous_re (by norm_num) zero_lt_one
    (fun t _ ↦ by
      have hre := congrArg Complex.re (lemniscatic_weierstrassP_sub_except_zero (t : ℂ))
      have hcast : ((1 / ((t : ℂ) ^ 2) : ℂ)).re = 1 / t ^ 2 := by
        have hsq : (t : ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [hsq, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
      rw [Complex.add_re, hcast] at hre; exact hre)
    (fun t ht0 ht1 ↦ lemniscatic_real_notMem_lattice ht0 (by linarith))
    (fun t ht0 ht1 htz ↦ lemniscatic_weierstrassP_real_ne_zero ht0 (by linarith)
      (Complex.ext htz (lemniscatic_weierstrassP_real_im t)))
  have h12 : (((1 / 2 : ℝ) : ℂ)) = lemniscatic.halfPeriod₁ := by
    rw [halfPeriod₁_def, lemniscatic_ω₁]; push_cast; ring
  rwa [h12, ← e₁_def] at h

private lemma lemniscatic_weierstrassP_symmQuarterPos_im_neg :
    (℘[lemniscatic] lemniscatic.symmQuarterPos).im < 0 := by
  let g : ℝ → ℂ := fun t ↦ (t : ℂ) * (1 + Complex.I)
  have h := lemniscatic_pole_ivt_pos (g := g) (φ := fun z ↦ -z.im) (b := 1 / 4) (α := 1 / 2)
    (by fun_prop) (by simp [g]) (Complex.continuous_im.neg) (by norm_num) (by norm_num)
    (fun t _ ↦ by
      have him := congrArg Complex.im (lemniscatic_weierstrassP_sub_except_zero (g t))
      have hsq : (g t) ^ 2 = (2 * t ^ 2 : ℝ) * Complex.I := by
        simp only [g]; push_cast; ring_nf; rw [Complex.I_sq]; ring
      have hdiv : (1 / (g t) ^ 2 : ℂ) = ((-1 / (2 * t ^ 2) : ℝ) : ℂ) * Complex.I := by
        rw [hsq]
        have ht2 : ((2 * t ^ 2 : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (by positivity : 0 < 2 * t ^ 2).ne'
        push_cast; field_simp [ht2, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
      have him2 : (1 / (g t) ^ 2 : ℂ).im = -1 / (2 * t ^ 2) := by
        rw [hdiv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      simp only [Complex.add_im, him2] at him
      change -(℘[lemniscatic] (g t)).im =
        -(℘[lemniscatic - (0 : lemniscatic.lattice)] (g t)).im + 1 / 2 / t ^ 2
      rw [him]; ring)
    (fun t ht0 ht1 ↦ lemniscatic_diag_notMem_lattice ht0 (by linarith))
    (fun t ht0 ht1 htz ↦ lemniscatic_weierstrassP_diag_ne_zero ht0 (by linarith)
      (Complex.ext (lemniscatic_weierstrassP_diag_re t) (by
        dsimp only [g] at htz; simp only [Complex.zero_im]; linarith)))
  have hq : g (1 / 4) = lemniscatic.symmQuarterPos := by
    simp only [g, symmQuarterPos_def, halfPeriod₃_def, lemniscatic_ω₁, lemniscatic_ω₂]
    push_cast; ring
  rw [hq] at h; linarith

/-- **Lemniscatic branch value.** For the square-lattice period pair `PeriodPair.lemniscatic`
(`ω₁ = 1, ω₂ = i`), Karcher's symmetric branch value is `1`. -/
@[simp, grind =]
theorem lemniscatic_symmBranchVal : lemniscatic.symmBranchVal = 1 := by
  have hsq :
      (℘[lemniscatic] lemniscatic.symmQuarterPos) ^ 2 = (Complex.I * lemniscatic.e₁) ^ 2 := by
    have h := lemniscatic.weierstrassP_symmQuarterPos_sub_e₃_sq
    rw [lemniscatic_e₃, lemniscatic_e₂, sub_zero, zero_sub, zero_sub, neg_neg] at h
    linear_combination h - lemniscatic.e₁ ^ 2 * Complex.I_sq
  have hq_eq : ℘[lemniscatic] lemniscatic.symmQuarterPos = -(Complex.I * lemniscatic.e₁) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · exfalso
      have him := congrArg Complex.im hpos
      have he₁_im : lemniscatic.e₁.im = 0 := by
        have h := lemniscatic_weierstrassP_real_im (1 / 2)
        have h12 : ((1 / 2 : ℝ) : ℂ) = lemniscatic.halfPeriod₁ := by
          rw [halfPeriod₁_def, lemniscatic_ω₁]; push_cast; ring
        rwa [h12, ← e₁_def] at h
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add] at him
      linarith [lemniscatic_e₁_re_pos, lemniscatic_weierstrassP_symmQuarterPos_im_neg]
    · exact hneg
  rw [symmBranchVal_eq, symmScale_def, lemniscatic_e₃, lemniscatic_e₂, sub_zero, sub_zero, hq_eq]
  have he₁ := lemniscatic_e₁_ne_zero
  field_simp [he₁, Complex.I_ne_zero]

/-- On the lemniscatic lattice, `P(1 / 2) = 1`. -/
lemma lemniscatic_symmWeierstrassP_halfPeriod₁ :
    lemniscatic.symmWeierstrassP lemniscatic.halfPeriod₁ = 1 :=
  lemniscatic_symmBranchVal

/-- On the lemniscatic lattice, `P(i / 2) = -1`. -/
lemma lemniscatic_symmWeierstrassP_halfPeriod₂ :
    lemniscatic.symmWeierstrassP lemniscatic.halfPeriod₂ = -1 := by
  rw [lemniscatic.symmWeierstrassP_halfPeriod₂, lemniscatic_symmBranchVal, inv_one]

end LemniscaticWitness

end PeriodPair

end
