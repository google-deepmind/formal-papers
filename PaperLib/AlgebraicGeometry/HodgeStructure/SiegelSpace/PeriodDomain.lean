module

public import PaperLib.AlgebraicGeometry.HodgeStructure.SiegelSpace.Basic
public import TauCeti.Geometry.Hodge.WeightOne.Standard

/-!
# The Siegel Upper Half-Space and the Weight-One Period Domain

For a finite index type `I`, this module constructs the canonical equivalence between the Siegel
upper half-space `Matrix.SiegelUpperHalfSpace I` and the period domain classifying effective
weight-one integral pure Hodge structures on `ℤ^{I ⊕ I}` polarized by the standard symplectic
Riemann form `StandardWeightOne.riemannForm I`.

## Main declarations

- `TauCeti.Hodge.StandardWeightOne.complexSpaceFst`,
  `TauCeti.Hodge.StandardWeightOne.complexSpaceSnd`: first- and second-block projections on
  `StandardWeightOne.ComplexSpace I = (I ⊕ I → ℂ)`.
- `TauCeti.Hodge.StandardWeightOne.siegelGraphMap`,
  `TauCeti.Hodge.StandardWeightOne.siegelFiltration`,
  `TauCeti.Hodge.StandardWeightOne.siegelHodgeStructure`,
  `TauCeti.Hodge.StandardWeightOne.isEffective_siegelHodgeStructure`,
  `TauCeti.Hodge.StandardWeightOne.siegelHodgeStructure_hodgeNumber`,
  `TauCeti.Hodge.StandardWeightOne.isPolarization_siegelHodgeStructure`,
  `TauCeti.Hodge.StandardWeightOne.siegelToPeriodPoint`,
  `TauCeti.Hodge.StandardWeightOne.siegelToPeriodPoint_imagOne`: graph embedding, decreasing Hodge
  filtration, effective weight-one polarized Hodge structure, and period-domain point attached to
  `τ : Matrix.SiegelUpperHalfSpace I`, sending `i I_I` to `StandardWeightOne.point I`.
- `TauCeti.Hodge.StandardWeightOne.periodPointSndEquiv`,
  `TauCeti.Hodge.StandardWeightOne.periodPointMatrix`,
  `TauCeti.Hodge.StandardWeightOne.isSiegelUpperHalf_periodPointMatrix`,
  `TauCeti.Hodge.StandardWeightOne.periodPointToSiegel`,
  `TauCeti.Hodge.StandardWeightOne.siegelPeriodEquiv`: second-coordinate `ℂ`-linear isomorphism
  `D^{1,0} ≃ₗ[ℂ] (I → ℂ)`, normalized Riemann period matrix in `Matrix.SiegelUpperHalfSpace I`,
  and canonical bijection `Matrix.SiegelUpperHalfSpace I ≃ PeriodDomain.Point ...`.
-/

public section

namespace TauCeti.Hodge.StandardWeightOne

open IsBaseChange Matrix
open scoped ComplexOrder

section Projections

variable (I : Type*)

/-- First-block projection `(z₁, z₂) ↦ z₁` on `StandardWeightOne.ComplexSpace I = (I ⊕ I → ℂ)`. -/
def complexSpaceFst : ComplexSpace I →ₗ[ℂ] (I → ℂ) :=
  LinearMap.funLeft ℂ ℂ Sum.inl

/-- Unfolding identity for `complexSpaceFst I`. -/
theorem complexSpaceFst_def : complexSpaceFst I = LinearMap.funLeft ℂ ℂ Sum.inl := (rfl)

/-- Coordinatewise evaluation of `complexSpaceFst I`. -/
@[simp, grind =]
theorem complexSpaceFst_apply (z : ComplexSpace I) (i : I) :
    complexSpaceFst I z i = z (.inl i) := (rfl)

/-- Second-block projection `(z₁, z₂) ↦ z₂` on `StandardWeightOne.ComplexSpace I = (I ⊕ I → ℂ)`. -/
def complexSpaceSnd : ComplexSpace I →ₗ[ℂ] (I → ℂ) :=
  LinearMap.funLeft ℂ ℂ Sum.inr

/-- Unfolding identity for `complexSpaceSnd I`. -/
theorem complexSpaceSnd_def : complexSpaceSnd I = LinearMap.funLeft ℂ ℂ Sum.inr := (rfl)

/-- Coordinatewise evaluation of `complexSpaceSnd I`. -/
@[simp, grind =]
theorem complexSpaceSnd_apply (z : ComplexSpace I) (i : I) :
    complexSpaceSnd I z i = z (.inr i) := (rfl)

end Projections

section PeriodEquivalence

variable {I : Type*} [Fintype I]

/-- Graph embedding `v ↦ Sum.elim (τ *ᵥ v) v` from `I → ℂ` into
`StandardWeightOne.ComplexSpace I`, parametrizing the `(1, 0)`-subspace `{(τ v, v) | v ∈ ℂ^I}`. -/
def siegelGraphMap (τ : Matrix I I ℂ) : (I → ℂ) →ₗ[ℂ] ComplexSpace I where
  toFun v := Sum.elim (τ *ᵥ v) v
  map_add' v w := by ext k; cases k <;> simp [mulVec_add]
  map_smul' c v := by ext k; cases k <;> simp [mulVec_smul]

/-- Unfolding identity for `siegelGraphMap τ v`. -/
theorem siegelGraphMap_def (τ : Matrix I I ℂ) (v : I → ℂ) :
    siegelGraphMap τ v = Sum.elim (τ *ᵥ v) v := (rfl)

/-- First-block coordinate evaluation of `siegelGraphMap τ v`. -/
@[simp, grind =]
theorem siegelGraphMap_apply_inl (τ : Matrix I I ℂ) (v : I → ℂ) (i : I) :
    siegelGraphMap τ v (.inl i) = (τ *ᵥ v) i := (rfl)

/-- Second-block coordinate evaluation of `siegelGraphMap τ v`. -/
@[simp, grind =]
theorem siegelGraphMap_apply_inr (τ : Matrix I I ℂ) (v : I → ℂ) (i : I) :
    siegelGraphMap τ v (.inr i) = v i := (rfl)

/-- Applying `complexSpaceFst I` to `siegelGraphMap τ v` yields `τ *ᵥ v`. -/
@[simp]
theorem complexSpaceFst_siegelGraphMap (τ : Matrix I I ℂ) (v : I → ℂ) :
    complexSpaceFst I (siegelGraphMap τ v) = τ *ᵥ v := (rfl)

/-- Applying `complexSpaceSnd I` to `siegelGraphMap τ v` recovers `v`. -/
@[simp]
theorem complexSpaceSnd_siegelGraphMap (τ : Matrix I I ℂ) (v : I → ℂ) :
    complexSpaceSnd I (siegelGraphMap τ v) = v := (rfl)

/-- The graph map `siegelGraphMap τ` is injective for every matrix `τ : Matrix I I ℂ`. -/
theorem siegelGraphMap_injective (τ : Matrix I I ℂ) :
    Function.Injective (siegelGraphMap τ) :=
  fun _ _ h ↦ congrArg (complexSpaceSnd I) h

/-- Decreasing filtration `F_τ^•` on `StandardWeightOne.ComplexSpace I` attached to a complex
matrix `τ : Matrix I I ℂ`: `⊤` for `p ≤ 0`, `{Sum.elim (τ *ᵥ v) v | v : I → ℂ}` for `p = 1`, and
`⊥` for `2 ≤ p`. -/
def siegelFiltration (τ : Matrix I I ℂ) (p : ℤ) : Submodule ℂ (ComplexSpace I) :=
  if p ≤ 0 then ⊤ else if p = 1 then LinearMap.range (siegelGraphMap τ) else ⊥

/-- Unfolding identity for `siegelFiltration τ p`. -/
theorem siegelFiltration_def (τ : Matrix I I ℂ) (p : ℤ) :
    siegelFiltration τ p =
      if p ≤ 0 then ⊤ else if p = 1 then LinearMap.range (siegelGraphMap τ) else ⊥ := (rfl)

/-- For `p ≤ 0`, `siegelFiltration τ p` is `⊤`. -/
@[simp]
theorem siegelFiltration_of_nonpos (τ : Matrix I I ℂ) {p : ℤ} (hp : p ≤ 0) :
    siegelFiltration τ p = ⊤ := by simp [siegelFiltration, hp]

/-- At `p = 1`, `siegelFiltration τ 1` is the range of `siegelGraphMap τ`. -/
@[simp, grind =]
theorem siegelFiltration_one (τ : Matrix I I ℂ) :
    siegelFiltration τ 1 = LinearMap.range (siegelGraphMap τ) := by simp [siegelFiltration]

/-- For `2 ≤ p`, `siegelFiltration τ p` is `⊥`. -/
@[simp]
theorem siegelFiltration_of_two_le (τ : Matrix I I ℂ) {p : ℤ} (hp : 2 ≤ p) :
    siegelFiltration τ p = ⊥ := by
  simp [siegelFiltration, (show ¬ p ≤ 0 by omega), (show p ≠ 1 by omega)]

/-- Membership criterion for `siegelFiltration τ 1`. -/
@[grind =]
theorem mem_siegelFiltration_one_iff {τ : Matrix I I ℂ} {z : ComplexSpace I} :
    z ∈ siegelFiltration τ 1 ↔ ∃ v : I → ℂ, Sum.elim (τ *ᵥ v) v = z := by
  rw [siegelFiltration_one, LinearMap.mem_range]
  exact exists_congr fun v ↦ by rw [siegelGraphMap_def]

/-- The filtration `siegelFiltration τ` is antitone in `p : ℤ`. -/
theorem antitone_siegelFiltration (τ : Matrix I I ℂ) :
    Antitone (siegelFiltration τ) := by
  intro p q hpq
  by_cases hq0 : q ≤ 0
  · rw [siegelFiltration_of_nonpos τ (hpq.trans hq0), siegelFiltration_of_nonpos τ hq0]
  · by_cases hp0 : p ≤ 0
    · rw [siegelFiltration_of_nonpos τ hp0]; exact le_top
    · by_cases hq1 : q = 1
      · rw [show p = 1 by omega, hq1]
      · rw [siegelFiltration_of_two_le τ (by omega)]; exact bot_le

private lemma complex_sub_conj (z : ℂ) :
    z - starRingEnd ℂ z = 2 * Complex.I * (z.im : ℂ) := by
  apply Complex.ext; · simp
  · simp; ring

private lemma I_mul_star_sub_self (w : ℂ) :
    Complex.I * (star w - w) = 2 * (w.im : ℂ) := by
  apply Complex.ext; · simp; ring
  · simp

private lemma star_sumElim {J_idx : Type*} (u₁ u₂ : J_idx → ℂ) :
    star (Sum.elim u₁ u₂) = Sum.elim (star u₁) (star u₂) := by
  ext k; cases k <;> rfl

private lemma isCompl_siegelFiltration_one {τ : Matrix I I ℂ} (hpos : (τ.map Complex.im).PosDef) :
    IsCompl (LinearMap.range (siegelGraphMap τ))
      ((LinearMap.range (siegelGraphMap τ)).map
        (latticeConjugation (isBaseChange_latticeToComplex I)).toEquiv.toLinearMap) := by
  classical
  let Y : Matrix I I ℝ := τ.map Complex.im
  have hYc_det : IsUnit (Y.map Complex.ofReal).det := by
    have hdet : (Y.map Complex.ofReal).det = (Y.det : ℂ) := by
      simpa [Complex.coe_algebraMap] using (RingHom.map_det (algebraMap ℝ ℂ) Y).symm
    rw [hdet]
    exact IsUnit.map (algebraMap ℝ ℂ) ((isUnit_iff_isUnit_det Y).mp hpos.isUnit)
  have htau_sub : τ - τ.map (starRingEnd ℂ) = (2 * Complex.I) • Y.map Complex.ofReal := by
    ext i j; simp [Y, complex_sub_conj]
  have hconj_eq : ∀ u : I → ℂ,
      ((latticeConjugation (isBaseChange_latticeToComplex I)).toEquiv.toLinearMap
        (siegelGraphMap τ u)) =
        Sum.elim ((τ.map (starRingEnd ℂ)) *ᵥ star u) (star u) := by
    intro u
    change (latticeConjugation (isBaseChange_latticeToComplex I)).toEquiv (siegelGraphMap τ u) = _
    rw [latticeConjugation_toEquiv_apply, latticeConj_apply]
    ext k; cases k <;> simp [siegelGraphMap, mulVec, dotProduct]
  have hconj_mem : ∀ z : ComplexSpace I,
      z ∈ (LinearMap.range (siegelGraphMap τ)).map
        (latticeConjugation (isBaseChange_latticeToComplex I)).toEquiv.toLinearMap ↔
      ∃ w : I → ℂ, Sum.elim ((τ.map (starRingEnd ℂ)) *ᵥ w) w = z := by
    intro z
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨x, ⟨u, rfl⟩, hx⟩
      exact ⟨star u, (hconj_eq u).symm.trans hx⟩
    · rintro ⟨w, rfl⟩
      refine ⟨siegelGraphMap τ (star w), ⟨star w, rfl⟩, ?_⟩
      rw [hconj_eq, star_star]
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · ext z
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨hz1, hz2⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨zero_mem _, zero_mem _⟩⟩
    obtain ⟨v, rfl⟩ := hz1
    obtain ⟨w, hw⟩ := (hconj_mem _).mp hz2
    have hvw : w = v := funext fun i ↦ congrFun hw (.inr i)
    rw [hvw] at hw
    have hinl : (τ.map (starRingEnd ℂ)) *ᵥ v = τ *ᵥ v := funext fun i ↦ congrFun hw (.inl i)
    have hdiff : ((τ - τ.map (starRingEnd ℂ)) *ᵥ v) = 0 := by rw [sub_mulVec, hinl, sub_self]
    rw [htau_sub, smul_mulVec] at hdiff
    have hYv : (Y.map Complex.ofReal) *ᵥ v = 0 :=
      (smul_eq_zero.mp hdiff).resolve_left (by simp)
    have hv0 : v = 0 := by
      have hinv := congrArg ((Y.map Complex.ofReal)⁻¹ *ᵥ ·) hYv
      rwa [mulVec_mulVec, nonsing_inv_mul _ hYc_det, one_mulVec, mulVec_zero] at hinv
    rw [hv0, map_zero]
  · rw [eq_top_iff]
    intro z _
    rw [Submodule.mem_sup]
    let z₁ : I → ℂ := z ∘ Sum.inl
    let z₂ : I → ℂ := z ∘ Sum.inr
    let v : I → ℂ := (2 * Complex.I)⁻¹ • ((Y.map Complex.ofReal)⁻¹ *ᵥ
      (z₁ - (τ.map (starRingEnd ℂ)) *ᵥ z₂))
    let w : I → ℂ := z₂ - v
    refine ⟨siegelGraphMap τ v, ⟨v, rfl⟩, Sum.elim ((τ.map (starRingEnd ℂ)) *ᵥ w) w,
      (hconj_mem _).mpr ⟨w, rfl⟩, ?_⟩
    have hdiff_v : (τ - τ.map (starRingEnd ℂ)) *ᵥ v = z₁ - (τ.map (starRingEnd ℂ)) *ᵥ z₂ := by
      rw [htau_sub, smul_mulVec, mulVec_smul, smul_smul,
        mul_inv_cancel₀ (by simp : (2 : ℂ) * Complex.I ≠ 0), one_smul,
        mulVec_mulVec, mul_nonsing_inv _ hYc_det, one_mulVec]
    ext k
    cases k with
    | inl i =>
      have hi := congrFun hdiff_v i
      simp only [siegelGraphMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Sum.elim_inl,
        w, mulVec_sub, sub_mulVec, Pi.sub_apply, z₁, Function.comp_apply] at hi ⊢
      linear_combination hi
    | inr i => simp [siegelGraphMap, w, z₂]

/-- The pure weight-one integral Hodge structure on `StandardWeightOne.Lattice I` defined by
`τ : Matrix.SiegelUpperHalfSpace I` via `siegelFiltration τ.val`. -/
noncomputable def siegelHodgeStructure (τ : SiegelUpperHalfSpace I) :
    HodgeStructure (isBaseChange_latticeToComplex I) 1 where
  F := siegelFiltration τ.val
  F_antitone := antitone_siegelFiltration τ.val
  F_top := ⟨0, siegelFiltration_of_nonpos τ.val le_rfl⟩
  opposed p := by
    rcases le_or_gt p 0 with hp | hp
    · rw [siegelFiltration_of_nonpos τ.val hp,
        siegelFiltration_of_two_le τ.val (by omega), Submodule.map_bot]
      exact isCompl_top_bot
    · rcases (show 1 ≤ p by omega).eq_or_lt with rfl | hp2
      · have h1 : (1 : ℤ) + 1 - 1 = 1 := by omega
        rw [h1, siegelFiltration_one]
        exact isCompl_siegelFiltration_one τ.posDef_im
      · rw [siegelFiltration_of_two_le τ.val (by omega),
          siegelFiltration_of_nonpos τ.val (by omega)]
        have hmap : (⊤ : Submodule ℂ (ComplexSpace I)).map
            (latticeConjugation (isBaseChange_latticeToComplex I)).toEquiv.toLinearMap = ⊤ := by
          rw [Submodule.map_top, LinearMap.range_eq_top]
          exact (latticeConjugation (isBaseChange_latticeToComplex I)).toEquiv.surjective
        rw [hmap]
        exact isCompl_bot_top

/-- The Hodge filtration of `siegelHodgeStructure τ` is `siegelFiltration τ.val`. -/
@[simp, grind =]
theorem siegelHodgeStructure_F (τ : SiegelUpperHalfSpace I) (p : ℤ) :
    (siegelHodgeStructure τ).F p = siegelFiltration τ.val p := (rfl)

/-- For every `τ : Matrix.SiegelUpperHalfSpace I`, `siegelHodgeStructure τ` is effective. -/
theorem isEffective_siegelHodgeStructure (τ : SiegelUpperHalfSpace I) :
    (siegelHodgeStructure τ).IsEffective := by
  simp [HodgeStructureOn.isEffective_iff]

/-- The `(1, 0)`-piece of `siegelHodgeStructure τ` is the range of `siegelGraphMap τ.val`. -/
@[simp]
theorem siegelHodgeStructure_piece_one (τ : SiegelUpperHalfSpace I) :
    (siegelHodgeStructure τ).piece 1 = LinearMap.range (siegelGraphMap τ.val) := by
  rw [(isEffective_siegelHodgeStructure τ).piece_weight_eq_F, siegelHodgeStructure_F,
    siegelFiltration_one]

/-- The Hodge numbers of `siegelHodgeStructure τ` agree with the standard weight-one Hodge numbers
(`|I|` in bidegrees `(1, 0)` and `(0, 1)`, and `0` elsewhere). -/
@[simp]
theorem siegelHodgeStructure_hodgeNumber (τ : SiegelUpperHalfSpace I) (p : ℤ) :
    (siegelHodgeStructure τ).hodgeNumber p =
      if p = 0 ∨ p = 1 then Fintype.card I else 0 := by
  have heff := isEffective_siegelHodgeStructure τ
  have hp1 : (siegelHodgeStructure τ).hodgeNumber 1 = Fintype.card I := by
    rw [HodgeStructureOn.hodgeNumber_def, siegelHodgeStructure_piece_one,
      ← (LinearEquiv.ofInjective (siegelGraphMap τ.val)
        (siegelGraphMap_injective τ.val)).finrank_eq,
      Module.finrank_fintype_fun_eq_card]
  have hp0 : (siegelHodgeStructure τ).hodgeNumber 0 = Fintype.card I := by
    simpa using ((siegelHodgeStructure τ).hodgeNumber_symm 1).symm.trans hp1
  rcases eq_or_ne p 0 with rfl | hne0
  · simp [hp0]
  · rcases eq_or_ne p 1 with rfl | hne1
    · simp [hp1]
    · simp only [hne0, hne1, or_self, ↓reduceIte, HodgeStructureOn.hodgeNumber_def]
      rcases lt_or_ge p 0 with hneg | hpos
      · rw [heff.piece_eq_bot_of_neg hneg, finrank_bot]
      · rw [heff.piece_eq_bot_of_weight_lt (by omega), finrank_bot]

section WithDecidableEq

variable [DecidableEq I]

private theorem bilinForm_riemannForm_eq :
    bilinForm (isBaseChange_latticeToComplex I) (riemannForm I) = toBilin' (J I ℂ) := by
  rw [← polarization_Qint, ← Polarization.Q_def, polarization_Q]

private theorem bilinForm_riemannForm_apply (x y : ComplexSpace I) :
    bilinForm (isBaseChange_latticeToComplex I) (riemannForm I) x y =
      ∑ i, (x (.inr i) * y (.inl i) - x (.inl i) * y (.inr i)) := by
  rw [bilinForm_riemannForm_eq]
  simp only [toBilin'_apply', J, fromBlocks_mulVec, zero_mulVec, neg_mulVec,
    one_mulVec, zero_add, add_zero, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.neg_apply, Function.comp_apply, mul_neg, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
  ring

private lemma bilinForm_riemannForm_sumElim (u₁ u₂ w₁ w₂ : I → ℂ) :
    bilinForm (isBaseChange_latticeToComplex I) (riemannForm I)
      (Sum.elim u₁ u₂) (Sum.elim w₁ w₂) = u₂ ⬝ᵥ w₁ - u₁ ⬝ᵥ w₂ := by
  rw [bilinForm_riemannForm_apply]; simp [dotProduct, Finset.sum_sub_distrib]

private lemma riemannForm_pairing_graph_star {τ : Matrix I I ℂ} (v : I → ℂ) :
    Complex.I * bilinForm (isBaseChange_latticeToComplex I) (riemannForm I)
      (Sum.elim (τ *ᵥ v) v) (star (Sum.elim (τ *ᵥ v) v)) =
      2 * ((star v ⬝ᵥ (τ *ᵥ v)).im : ℂ) := by
  rw [star_sumElim, bilinForm_riemannForm_sumElim]
  have h1 : v ⬝ᵥ star (τ *ᵥ v) = star (star v ⬝ᵥ (τ *ᵥ v)) := by simp [dotProduct, mul_comm]
  rw [h1, dotProduct_comm (τ *ᵥ v) (star v), I_mul_star_sub_self]

/-- The standard symplectic form `StandardWeightOne.riemannForm I` polarizes
`siegelHodgeStructure τ` for every `τ : Matrix.SiegelUpperHalfSpace I`. -/
theorem isPolarization_siegelHodgeStructure (τ : SiegelUpperHalfSpace I) :
    IsPolarization (isBaseChange_latticeToComplex I) (siegelHodgeStructure τ)
      (riemannForm I) := by
  have heff := isEffective_siegelHodgeStructure τ
  refine ⟨fun x y ↦ ?_, (isRiemannForm_riemannForm I).nondegenerate,
    fun p x hx y hy ↦ ?_, fun p x hx hx0 ↦ ?_⟩
  · simpa [Int.negOnePow_one] using ((isRiemannForm_riemannForm I).isAlt.neg_eq x y).symm
  · rcases lt_trichotomy p 1 with hp | rfl | hp
    · rw [siegelHodgeStructure_F, siegelFiltration_of_two_le τ.val (by omega),
        Submodule.mem_bot] at hy
      simp [hy]
    · have hy' : y ∈ siegelFiltration τ.val 1 := by
        simpa [siegelHodgeStructure_F] using hy
      rw [siegelHodgeStructure_F, mem_siegelFiltration_one_iff] at hx
      rw [mem_siegelFiltration_one_iff] at hy'
      obtain ⟨v, rfl⟩ := hx
      obtain ⟨w, rfl⟩ := hy'
      rw [bilinForm_riemannForm_sumElim, dotProduct_comm (τ.val *ᵥ v) w,
        τ.isSymm.dotProduct_mulVec_comm, sub_self]
    · rw [siegelHodgeStructure_F, siegelFiltration_of_two_le τ.val (by omega),
        Submodule.mem_bot] at hx
      simp [hx]
  · have pos_one : ∀ z ∈ (siegelHodgeStructure τ).piece 1, z ≠ 0 →
        0 < Complex.I * bilinForm (isBaseChange_latticeToComplex I) (riemannForm I) z
          (latticeConj (isBaseChange_latticeToComplex I) z) := by
      intro z hz hzne
      rw [siegelHodgeStructure_piece_one, LinearMap.mem_range] at hz
      obtain ⟨v, rfl⟩ := hz
      have hv : v ≠ 0 := by rintro rfl; exact hzne (map_zero _)
      rw [siegelGraphMap_def, latticeConj_apply, riemannForm_pairing_graph_star]
      exact_mod_cast mul_pos zero_lt_two (τ.isSiegelUpperHalf.im_star_dotProduct_mulVec_pos hv)
    rcases eq_or_ne p 1 with rfl | hp1
    · simpa using pos_one x hx hx0
    · rcases eq_or_ne p 0 with rfl | hp0
      · have hconj : latticeConj (isBaseChange_latticeToComplex I) x ∈
            (siegelHodgeStructure τ).piece 1 := by
          simpa using (siegelHodgeStructure τ).conj_mem_piece hx
        have hconj_ne : latticeConj (isBaseChange_latticeToComplex I) x ≠ 0 := fun h0 ↦
          hx0 (by simpa using congrArg (latticeConj (isBaseChange_latticeToComplex I)) h0)
        have hpos_conj := pos_one _ hconj hconj_ne
        have hskew : bilinForm (isBaseChange_latticeToComplex I) (riemannForm I)
            (latticeConj (isBaseChange_latticeToComplex I) x) x =
            -bilinForm (isBaseChange_latticeToComplex I) (riemannForm I) x
              (latticeConj (isBaseChange_latticeToComplex I) x) := by
          rw [bilinForm_riemannForm_apply, bilinForm_riemannForm_apply, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [latticeConj_apply_apply, hskew] at hpos_conj
        have hI : (Complex.I : ℂ) ^ (2 * (0 : ℤ) - 1) = -Complex.I := by norm_num [Complex.inv_I]
        rw [hI]
        convert hpos_conj using 1
        ring
      · have hbot : (siegelHodgeStructure τ).piece p = ⊥ := by
          rcases lt_or_ge p 0 with hneg | hnonneg
          · exact heff.piece_eq_bot_of_neg hneg
          · exact heff.piece_eq_bot_of_weight_lt (by omega)
        rw [hbot, Submodule.mem_bot] at hx
        exact absurd hx hx0

variable (I) in
/-- Period-domain map `Φ_I : Matrix.SiegelUpperHalfSpace I → PeriodDomain.Point ...` sending a
Siegel period matrix `τ` to its polarized effective weight-one Hodge structure on
`StandardWeightOne.Lattice I`. -/
noncomputable def siegelToPeriodPoint (τ : SiegelUpperHalfSpace I) :
    PeriodDomain.Point (isBaseChange_latticeToComplex I) 1 (riemannForm I)
      (hodgeStructure I).hodgeType where
  hs := siegelHodgeStructure τ
  htype_weight := HodgeStructureOn.hodgeType_weight _
  pol := isPolarization_siegelHodgeStructure τ
  hodge_numbers p := by
    rw [siegelHodgeStructure_hodgeNumber, HodgeStructureOn.hodgeType_h,
      hodgeStructure_hodgeNumber]

/-- The underlying Hodge structure of `siegelToPeriodPoint I τ` is `siegelHodgeStructure τ`. -/
@[simp, grind =]
theorem siegelToPeriodPoint_hs (τ : SiegelUpperHalfSpace I) :
    (siegelToPeriodPoint I τ).hs = siegelHodgeStructure τ := (rfl)

/-- At the basepoint `Complex.I • 1`, `siegelToPeriodPoint I` recovers the standard symplectic
basepoint `StandardWeightOne.point I`. -/
@[simp]
theorem siegelToPeriodPoint_imagOne :
    siegelToPeriodPoint I .imagOne = point I := by
  ext1; ext1; funext p
  rw [siegelToPeriodPoint_hs, point_hs, siegelHodgeStructure_F, hodgeStructure_F,
    siegelFiltration_def]
  split_ifs with hp0 hp1
  · rfl
  · ext z
    rw [LinearMap.mem_range, Module.End.mem_eigenspace_iff, mulVecLin_apply]
    rw [SiegelUpperHalfSpace.val_imagOne]
    constructor
    · rintro ⟨v, rfl⟩
      ext k; cases k with
      | inl i =>
        simp [siegelGraphMap_apply_inl, J, fromBlocks_mulVec, smul_mulVec, Matrix.neg_mulVec,
          Matrix.one_mulVec, ← mul_assoc]
      | inr i =>
        simp [siegelGraphMap_apply_inr, J, fromBlocks_mulVec, smul_mulVec, Matrix.one_mulVec]
    · intro hz
      refine ⟨z ∘ Sum.inr, ?_⟩
      rw [siegelGraphMap_def, smul_mulVec, Matrix.one_mulVec]
      ext k; cases k with
      | inl i => simpa [J, fromBlocks_mulVec, eq_comm] using congrFun hz (.inr i)
      | inr i => rfl
  · rfl

/-- For any point `D` of the standard weight-one period domain on `ℤ^{I ⊕ I}`, the underlying
Hodge structure `D.hs` is effective. -/
theorem isEffective_periodPoint_hs
    (D : PeriodDomain.Point (isBaseChange_latticeToComplex I) 1 (riemannForm I)
      (hodgeStructure I).hodgeType) :
    D.hs.IsEffective := by
  have := (isBaseChange_latticeToComplex I).finite
  rw [D.hs_isEffective_iff, HodgeStructureOn.hodgeType_isEffective_iff]
  exact isEffective_hodgeStructure I

/-- For every point `D` of the standard weight-one period domain on `ℤ^{I ⊕ I}`, restricting the
second-coordinate projection `(z₁, z₂) ↦ z₂` to `D.hs.piece 1` defines a `ℂ`-linear isomorphism
`D.hs.piece 1 ≃ₗ[ℂ] (I → ℂ)`. -/
noncomputable def periodPointSndEquiv
    (D : PeriodDomain.Point (isBaseChange_latticeToComplex I) 1 (riemannForm I)
      (hodgeStructure I).hodgeType) :
    D.hs.piece 1 ≃ₗ[ℂ] (I → ℂ) :=
  LinearEquiv.ofBijective ((complexSpaceSnd I).comp (D.hs.piece 1).subtype) <| by
    have hinj : Function.Injective ((complexSpaceSnd I).comp (D.hs.piece 1).subtype) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨z, hz⟩ hker
      apply Subtype.ext
      change z = 0
      by_contra hz0
      have hz_inr : ∀ i, z (.inr i) = 0 := fun i ↦ congrFun hker i
      have hpair : bilinForm (isBaseChange_latticeToComplex I) (riemannForm I) z
          (latticeConj (isBaseChange_latticeToComplex I) z) = 0 := by
        rw [latticeConj_apply, bilinForm_riemannForm_apply]
        exact Finset.sum_eq_zero fun i _ ↦ by simp [hz_inr i]
      exact D.pol.pairing_conj_ne_zero hz hz0 hpair
    have hfin : Module.finrank ℂ (D.hs.piece 1) = Module.finrank ℂ (I → ℂ) := by
      rw [← D.hs.hodgeNumber_def 1, D.hodge_numbers 1, HodgeStructureOn.hodgeType_h,
        hodgeStructure_hodgeNumber]
      simp
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

/-- Evaluation of `periodPointSndEquiv D` at `z : D.hs.piece 1`. -/
@[simp, grind =]
theorem periodPointSndEquiv_apply
    (D : PeriodDomain.Point (isBaseChange_latticeToComplex I) 1 (riemannForm I)
      (hodgeStructure I).hodgeType)
    (z : D.hs.piece 1) :
    periodPointSndEquiv D z = complexSpaceSnd I z.val :=
  (rfl)

/-- The normalized Riemann period matrix `τ(D) : Matrix I I ℂ` of a point `D` in the standard
weight-one period domain, defined as the matrix of `π₁ ∘ π₂⁻¹ : (I → ℂ) →ₗ[ℂ] (I → ℂ)`. -/
noncomputable def periodPointMatrix
    (D : PeriodDomain.Point (isBaseChange_latticeToComplex I) 1 (riemannForm I)
      (hodgeStructure I).hodgeType) :
    Matrix I I ℂ :=
  LinearMap.toMatrix' (((complexSpaceFst I).comp (D.hs.piece 1).subtype).comp
    (periodPointSndEquiv D).symm.toLinearMap)

/-- Unfolding identity for `periodPointMatrix D`. -/
theorem periodPointMatrix_def
    (D : PeriodDomain.Point (isBaseChange_latticeToComplex I) 1 (riemannForm I)
      (hodgeStructure I).hodgeType) :
    periodPointMatrix D =
      LinearMap.toMatrix' (((complexSpaceFst I).comp (D.hs.piece 1).subtype).comp
        (periodPointSndEquiv D).symm.toLinearMap) := (rfl)

/-- Matrix-vector action of `periodPointMatrix D` recovers the first block of
`(periodPointSndEquiv D).symm v`. -/
theorem periodPointMatrix_mulVec
    (D : PeriodDomain.Point (isBaseChange_latticeToComplex I) 1 (riemannForm I)
      (hodgeStructure I).hodgeType) (v : I → ℂ) :
    periodPointMatrix D *ᵥ v = complexSpaceFst I ((periodPointSndEquiv D).symm v).val :=
  congrArg (fun g ↦ g v) (LinearMap.mulVecLin_toMatrix'
    (((complexSpaceFst I).comp (D.hs.piece 1).subtype).comp
      (periodPointSndEquiv D).symm.toLinearMap))

/-- Underlying vector in `ComplexSpace I` of `(periodPointSndEquiv D).symm v`. -/
@[simp]
theorem periodPointSndEquiv_symm_coe
    (D : PeriodDomain.Point (isBaseChange_latticeToComplex I) 1 (riemannForm I)
      (hodgeStructure I).hodgeType) (v : I → ℂ) :
    ((periodPointSndEquiv D).symm v : ComplexSpace I) =
      Sum.elim (periodPointMatrix D *ᵥ v) v := by
  have hsnd : complexSpaceSnd I ((periodPointSndEquiv D).symm v : ComplexSpace I) = v := by
    rw [← periodPointSndEquiv_apply, (periodPointSndEquiv D).apply_symm_apply]
  have hfst : complexSpaceFst I ((periodPointSndEquiv D).symm v : ComplexSpace I) =
      periodPointMatrix D *ᵥ v :=
    (periodPointMatrix_mulVec D v).symm
  ext k; cases k with
  | inl i => exact congrFun hfst i
  | inr i => exact congrFun hsnd i

/-- The `(1, 0)`-piece `D.hs.piece 1` equals the graph range of
`siegelGraphMap (periodPointMatrix D)`. -/
theorem periodPoint_piece_one_eq_range
    (D : PeriodDomain.Point (isBaseChange_latticeToComplex I) 1 (riemannForm I)
      (hodgeStructure I).hodgeType) :
    D.hs.piece 1 = LinearMap.range (siegelGraphMap (periodPointMatrix D)) := by
  ext z
  rw [LinearMap.mem_range]
  refine ⟨fun hz ↦ ⟨periodPointSndEquiv D ⟨z, hz⟩, ?_⟩, ?_⟩
  · rw [siegelGraphMap_def]
    have h := periodPointSndEquiv_symm_coe D (periodPointSndEquiv D ⟨z, hz⟩)
    rw [(periodPointSndEquiv D).symm_apply_apply] at h
    exact h.symm
  · rintro ⟨v, rfl⟩
    rw [siegelGraphMap_def, ← periodPointSndEquiv_symm_coe D v]
    exact ((periodPointSndEquiv D).symm v).property

/-- For every point `D` of the standard weight-one period domain on `ℤ^{I ⊕ I}`, the normalized
Riemann period matrix `periodPointMatrix D` belongs to the Siegel upper half-space. -/
theorem isSiegelUpperHalf_periodPointMatrix
    (D : PeriodDomain.Point (isBaseChange_latticeToComplex I) 1 (riemannForm I)
      (hodgeStructure I).hodgeType) :
    (periodPointMatrix D).IsSiegelUpperHalf := by
  set τ := periodPointMatrix D
  have hmem_p1 : ∀ v : I → ℂ, Sum.elim (τ *ᵥ v) v ∈ D.hs.piece 1 := fun v ↦ by
    rw [← periodPointSndEquiv_symm_coe D v]; exact ((periodPointSndEquiv D).symm v).property
  have hmem_F1 : ∀ v : I → ℂ, Sum.elim (τ *ᵥ v) v ∈ D.hs.F 1 :=
    fun v ↦ D.hs.piece_le_F 1 (hmem_p1 v)
  have hsymm : τ.IsSymm := IsSymm.ext fun i j ↦ by
    have horth := D.pol.orthogonal 1 _ (hmem_F1 (Pi.single i 1)) _
      (by simpa using hmem_F1 (Pi.single j 1))
    rw [bilinForm_riemannForm_sumElim] at horth
    simp only [mulVec_single_one, single_dotProduct, dotProduct_single, one_mul, mul_one,
      col_apply] at horth
    exact (sub_eq_zero.mp horth).symm
  refine isSiegelUpperHalf_iff.mpr ⟨hsymm, PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (hsymm.map Complex.im)) fun x hx ↦ ?_⟩
  change 0 < x ⬝ᵥ ((τ.map Complex.im) *ᵥ x)
  let xc : I → ℂ := fun i ↦ (x i : ℂ)
  have hne : Sum.elim (τ *ᵥ xc) xc ≠ 0 := fun h0 ↦
    hx (funext fun i ↦ Complex.ofReal_injective (congrFun h0 (.inr i)))
  have hpos := D.pol.positive 1 _ (hmem_p1 xc) hne
  norm_num at hpos
  rw [riemannForm_pairing_graph_star] at hpos
  have him_xc : (star xc ⬝ᵥ (τ *ᵥ xc)).im = x ⬝ᵥ ((τ.map Complex.im) *ᵥ x) := by
    simp [xc, dotProduct, mulVec]
  rw [him_xc] at hpos
  have hpos_real : (0 : ℝ) < 2 * (x ⬝ᵥ ((τ.map Complex.im) *ᵥ x)) := by exact_mod_cast hpos
  linarith

variable (I) in
/-- Period-matrix map `τ(·)` sending a point `D` of the standard weight-one period domain to its
bundled Siegel period matrix in `Matrix.SiegelUpperHalfSpace I`. -/
noncomputable def periodPointToSiegel
    (D : PeriodDomain.Point (isBaseChange_latticeToComplex I) 1 (riemannForm I)
      (hodgeStructure I).hodgeType) :
    SiegelUpperHalfSpace I :=
  SiegelUpperHalfSpace.ofIsSiegelUpperHalf (isSiegelUpperHalf_periodPointMatrix D)

/-- Underlying matrix of `periodPointToSiegel I D`. -/
@[simp, grind =]
theorem val_periodPointToSiegel
    (D : PeriodDomain.Point (isBaseChange_latticeToComplex I) 1 (riemannForm I)
      (hodgeStructure I).hodgeType) :
    (periodPointToSiegel I D).val = periodPointMatrix D :=
  SiegelUpperHalfSpace.val_ofIsSiegelUpperHalf _

/-- Extracting the normalized Riemann period matrix of `siegelToPeriodPoint I τ` recovers `τ`. -/
@[simp]
theorem periodPointToSiegel_siegelToPeriodPoint (τ : SiegelUpperHalfSpace I) :
    periodPointToSiegel I (siegelToPeriodPoint I τ) = τ := by
  ext1
  rw [val_periodPointToSiegel]
  apply Matrix.mulVecLin_injective
  apply LinearMap.ext
  intro v
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, periodPointMatrix_mulVec]
  set D := siegelToPeriodPoint I τ
  have hmem : siegelGraphMap τ.val v ∈ D.hs.piece 1 := by
    rw [siegelToPeriodPoint_hs, siegelHodgeStructure_piece_one]; exact ⟨v, rfl⟩
  have hsymm : (periodPointSndEquiv D).symm v = ⟨siegelGraphMap τ.val v, hmem⟩ := by
    apply (periodPointSndEquiv D).injective
    rw [(periodPointSndEquiv D).apply_symm_apply, periodPointSndEquiv_apply,
      complexSpaceSnd_siegelGraphMap]
  rw [hsymm, complexSpaceFst_siegelGraphMap]

/-- Reconstructing the weight-one Hodge filtration from `periodPointToSiegel I D` recovers `D`. -/
@[simp]
theorem siegelToPeriodPoint_periodPointToSiegel
    (D : PeriodDomain.Point (isBaseChange_latticeToComplex I) 1 (riemannForm I)
      (hodgeStructure I).hodgeType) :
    siegelToPeriodPoint I (periodPointToSiegel I D) = D := by
  ext1
  have heff₁ := isEffective_siegelHodgeStructure (periodPointToSiegel I D)
  have heff₂ := isEffective_periodPoint_hs D
  ext1; funext p
  rcases le_or_gt p 0 with hp | hp
  · rw [siegelToPeriodPoint_hs, heff₁.F_eq_top_of_nonpos hp, heff₂.F_eq_top_of_nonpos hp]
  · rcases (show 1 ≤ p by omega).eq_or_lt with rfl | hp2
    · rw [siegelToPeriodPoint_hs, ← heff₁.piece_weight_eq_F, ← heff₂.piece_weight_eq_F,
        siegelHodgeStructure_piece_one, val_periodPointToSiegel, periodPoint_piece_one_eq_range]
    · rw [siegelToPeriodPoint_hs, heff₁.F_eq_bot_of_weight_lt hp2, heff₂.F_eq_bot_of_weight_lt hp2]

variable (I) in
/-- Canonical equivalence between the Siegel upper half-space `Matrix.SiegelUpperHalfSpace I` and
the period domain classifying effective weight-one integral Hodge structures on `ℤ^{I ⊕ I}`
polarized by `StandardWeightOne.riemannForm I` of standard Hodge type. -/
noncomputable def siegelPeriodEquiv :
    SiegelUpperHalfSpace I ≃
      PeriodDomain.Point (isBaseChange_latticeToComplex I) 1 (riemannForm I)
        (hodgeStructure I).hodgeType where
  toFun := siegelToPeriodPoint I
  invFun := periodPointToSiegel I
  left_inv := periodPointToSiegel_siegelToPeriodPoint
  right_inv := siegelToPeriodPoint_periodPointToSiegel

/-- Evaluation of `siegelPeriodEquiv I` at `τ : SiegelUpperHalfSpace I`. -/
@[simp]
theorem siegelPeriodEquiv_apply (τ : SiegelUpperHalfSpace I) :
    siegelPeriodEquiv I τ = siegelToPeriodPoint I τ := (rfl)

/-- Evaluation of `(siegelPeriodEquiv I).symm` at a period-domain point `D`. -/
@[simp]
theorem siegelPeriodEquiv_symm_apply
    (D : PeriodDomain.Point (isBaseChange_latticeToComplex I) 1 (riemannForm I)
      (hodgeStructure I).hodgeType) :
    (siegelPeriodEquiv I).symm D = periodPointToSiegel I D := (rfl)

end WithDecidableEq

end PeriodEquivalence

end TauCeti.Hodge.StandardWeightOne
