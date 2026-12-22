module

public import PaperLib.Geometry.StrebelDessinModuli.StrebelPredicate.Defs
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius

import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity

/-!
# Möbius Action, Divisor Vanishing, Two-Pole Witness, and Sharpness on `OnePoint ℂ`

Sphere-specific (under standard Lean axioms) theory of Jenkins--Strebel differentials on `OnePoint
ℂ`: atlas membership
and `GL (Fin 2) ℂ` constructor (`mkGL2`), divisor-degree vanishing
(`order_eq_top_of_divisor_lower_bound`), local Laurent criteria for ring poles, the biholomorphic
Möbius action (`mobiusDiffeomorph`, `QuadraticDifferential.IsMobiusEquiv`), the two-pole unit
witness (`isStrebelOn_sphereUnitStrebelOneForm_sq`), and one- and two-pole sharpness obstructions.

## Main declarations

* `TauCeti.RiemannSurface.affineChart_mem_maxAtlas`,
  `TauCeti.RiemannSurface.invChart_mem_maxAtlas`, `TauCeti.RiemannSurface.mkGL2`.
* `TauCeti.RiemannSurface.apply_eq_zero_of_holomorphicAt_of_order_eq_top'`,
  `TauCeti.RiemannSurface.order_eq_top_of_divisor_lower_bound`,
  `TauCeti.RiemannSurface.neg_one_le_order_sub_of_quadResidue_eq`,
  `TauCeti.RiemannSurface.isStrebelRingPole_of_coeff_eventuallyEq`,
  `TauCeti.RiemannSurface.coeff_invChart_of_affineChart`.
* `TauCeti.RiemannSurface.mobiusDiffeomorph`,
  `TauCeti.RiemannSurface.pullback_mobiusDiffeomorph_eq_of_coeff`,
  `TauCeti.RiemannSurface.QuadraticDifferential.IsMobiusEquiv`.
* `TauCeti.RiemannSurface.isStrebelOn_sphereUnitStrebelOneForm_sq`,
  `TauCeti.RiemannSurface.exists_isMobiusEquiv_ne`,
  `TauCeti.RiemannSurface.exists_not_isMobiusEquiv`,
  `TauCeti.RiemannSurface.not_exists_isStrebelOn_sphere_singleton`,
  `TauCeti.RiemannSurface.not_exists_isStrebelOn_sphere_pair_ne`.
-/

@[expose] public noncomputable section

open Filter Function IsManifold OnePoint Set Topology
open scoped Manifold MatrixGroups

namespace TauCeti.RiemannSurface

open AlgebraicGeometry WeilDivisor

/-- `affineChart` belongs to the `C¹` maximal atlas of `OnePoint ℂ`. -/
theorem affineChart_mem_maxAtlas :
    (affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ) ∈ maximalAtlas 𝓘(ℂ) 1 (OnePoint ℂ) := by
  simpa only [OnePoint.chartAt_coe] using
    (chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) ((0 : ℂ) : OnePoint ℂ))

/-- `invChart` belongs to the `C¹` maximal atlas of `OnePoint ℂ`. -/
theorem invChart_mem_maxAtlas :
    (invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ) ∈ maximalAtlas 𝓘(ℂ) 1 (OnePoint ℂ) := by
  simpa only [OnePoint.chartAt_infty] using
    (chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) (∞ : OnePoint ℂ))

private theorem pi_ne_zero_C : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

/-- Construct an element of `GL (Fin 2) ℂ` from its four matrix entries `a, b, c, d` and
nonzero determinant `a * d - b * c ≠ 0`. -/
def mkGL2 (a b c d : ℂ) (h : a * d - b * c ≠ 0) : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of fun | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d)
    (by rw [Matrix.det_fin_two]; simpa using h)

/-- Matrix entries of `mkGL2 a b c d h`. -/
@[simp] theorem mkGL2_val (a b c d : ℂ) (h : a * d - b * c ≠ 0) :
    ((mkGL2 a b c d h : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of fun | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d := rfl

/-! ### Divisor-Degree Vanishing, Möbius Action, Witness, and Sharpness -/

private theorem isClopen_setOfPred_order_eq_top {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] {q : QuadraticDifferential X}
    (hq : ∀ x, q.MeromorphicAt x) : IsClopen {x : X | q.order x = ⊤} := by
  have isOpen_locus : ∀ (p : WithTop ℤ → Prop), (∀ x : X, IsOpen {z : (chartAt ℂ x).target |
        p (_root_.meromorphicOrderAt (q.coeff (chartAt ℂ x)) z)}) →
      IsOpen {x : X | p (q.order x)} := fun p hp ↦ by
    rw [ChartedSpace.isOpen_iff (H := ℂ)]; intro x
    convert (chartAt ℂ x).open_target.isOpenEmbedding_subtypeVal.isOpenMap _ (hp x) using 1
    ext z; simp only [mem_image, mem_inter_iff, mem_ofPred_eq, Subtype.exists, exists_prop]
    exact ⟨fun ⟨y, ⟨hy, hys⟩, hzy⟩ ↦ ⟨chartAt ℂ x y, (chartAt ℂ x).map_source hy, by
        rwa [← QuadraticDifferential.order_eq_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hy],
        hzy⟩,
      fun ⟨w, hw, hqw, hwz⟩ ↦ ⟨(chartAt ℂ x).symm w, ⟨(chartAt ℂ x).map_target hw, by
        rwa [QuadraticDifferential.order_eq_of_mem_maximalAtlas (chart_mem_maximalAtlas x)
          ((chartAt ℂ x).map_target hw), (chartAt ℂ x).right_inv hw]⟩,
        by rw [(chartAt ℂ x).right_inv hw, hwz]⟩⟩
  have hchart (x : X) : IsClopen {z : (chartAt ℂ x).target |
        _root_.meromorphicOrderAt (q.coeff (chartAt ℂ x)) z = ⊤} :=
    MeromorphicOn.isClopen_setOfPred_meromorphicOrderAt_eq_top fun z hz ↦ by
      simpa only [(chartAt ℂ x).right_inv hz] using
        (QuadraticDifferential.meromorphicAt_iff_of_mem_maximalAtlas
          (chart_mem_maximalAtlas x) ((chartAt ℂ x).map_target hz)).1 (hq ((chartAt ℂ x).symm z))
  exact ⟨isOpen_compl_iff.1 (isOpen_locus (· ≠ ⊤) fun x ↦ (hchart x).isClosed.isOpen_compl),
    isOpen_locus (· = ⊤) fun x ↦ (hchart x).isOpen⟩

/-- A quadratic differential holomorphic at `x` with infinite meromorphic order at `x` vanishes
at `x`. -/
theorem apply_eq_zero_of_holomorphicAt_of_order_eq_top' {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] {q : QuadraticDifferential X} {x : X}
    (hqx : q.HolomorphicAt x) (hx : q.order x = ⊤) : q x = 0 := by
  have ha := (QuadraticDifferential.holomorphicAt_def q x).1 hqx
  have ho := (QuadraticDifferential.order_def q x).symm.trans hx
  rw [ha.meromorphicOrderAt_eq, ENat.map_eq_top_iff] at ho
  simpa using ((QuadraticDifferential.coeff_eq_iff q (chart_mem_maximalAtlas x)
    (mem_chart_source ℂ x)).1 (analyticOrderAt_eq_top.1 ho).self_of_nhds).symm

/-- A meromorphic quadratic differential on `OnePoint ℂ` whose divisor degree exceeds `-4`
vanishes identically. -/
theorem order_eq_top_of_divisor_lower_bound {q : QuadraticDifferential (OnePoint ℂ)}
    {S : Finset (OnePoint ℂ)} {c : OnePoint ℂ → ℤ} (hq : ∀ x, q.MeromorphicAt x)
    (hnonneg : ∀ x, x ∉ S → 0 ≤ q.order x) (hord : ∀ x ∈ S, (c x : WithTop ℤ) ≤ q.order x)
    (hsum_gt : (-4 : ℤ) < ∑ y ∈ S, c y) (x : OnePoint ℂ) : q.order x = ⊤ := by
  classical
  have hclopen := isClopen_setOfPred_order_eq_top hq
  by_contra hnt_x
  have hnt : ∀ y : OnePoint ℂ, q.order y ≠ ⊤ := fun y hy ↦
    hnt_x (eq_univ_iff_forall.mp (hclopen.eq_univ ⟨y, hy⟩) x)
  have hdeg := QuadraticDifferential.degree_divisor_sphere hq hnt
  let T := q.divisor.support ∪ S
  have hsum : WeilDivisor.degree q.divisor = ∑ y ∈ T, WeilDivisor.coeff q.divisor y :=
    Finset.sum_subset Finset.subset_union_left fun y _ hy ↦ Finsupp.notMem_support_iff.mp hy
  have hlb : ∑ y ∈ S, c y ≤ ∑ y ∈ T, WeilDivisor.coeff q.divisor y :=
    (Finset.sum_le_sum fun y hy ↦ by
      rw [QuadraticDifferential.coeff_divisor hq]
      exact WithTop.coe_le_coe.mp (WithTop.coe_untop₀_of_ne_top (hnt y) ▸ hord y hy)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun y _ hy ↦ by
      rw [QuadraticDifferential.coeff_divisor hq]
      exact WithTop.coe_nonneg.mp ((WithTop.coe_untop₀_of_ne_top (hnt y)).symm ▸ hnonneg y hy))
  omega

private theorem sub_mul_zpow_neg_two {z z₀ : ℂ} (h : z ≠ z₀) :
    (z - z₀) * (z - z₀) ^ (-2 : ℤ) = (z - z₀) ^ (-1 : ℤ) := by
  rw [zpow_neg, zpow_two, zpow_neg_one]; field_simp [sub_ne_zero.mpr h]

/-- An analytic function vanishing at `z₀` has meromorphic order at least `1`. -/
theorem one_le_meromorphicOrderAt_of_analyticAt_zero {g : ℂ → ℂ} {z₀ : ℂ}
    (hg : AnalyticAt ℂ g z₀) (h0 : g z₀ = 0) :
    (1 : WithTop ℤ) ≤ _root_.meromorphicOrderAt g z₀ := by
  rw [hg.meromorphicOrderAt_eq]
  have hne0 : analyticOrderAt g z₀ ≠ 0 :=
    mt analyticOrderAt_eq_zero.mp (by push Not; exact ⟨hg, h0⟩)
  cases ho : analyticOrderAt g z₀ with
  | top => simp
  | coe n =>
    exact WithTop.coe_le_coe.mpr (Int.ofNat_le.mpr
      (Nat.one_le_iff_ne_zero.mpr fun h ↦ hne0 (by simp [ho, h])))

/-- Subtracting two quadratic differentials with equal quadratic residue at a pole of order at
most `2` lowers the pole order to at most `1`. -/
theorem neg_one_le_order_sub_of_quadResidue_eq {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {q₁ q₂ : QuadraticDifferential X} {x : X}
    (hq₁ : q₁.MeromorphicAt x) (hq₂ : q₂.MeromorphicAt x)
    (ho₁ : (-2 : WithTop ℤ) ≤ q₁.order x) (ho₂ : (-2 : WithTop ℤ) ≤ q₂.order x)
    (hres : q₁.quadResidue x = q₂.quadResidue x) : (-1 : WithTop ℤ) ≤ (q₁ - q₂).order x := by
  set z₀ := chartAt ℂ x x
  obtain ⟨g₁, hg₁_an, hg₁_ev⟩ := Contour.exists_analyticAt_eventuallyEq_zpow_smul
    ((QuadraticDifferential.meromorphicAt_def q₁ x).1 hq₁)
    (show ((-2 : ℤ) : WithTop ℤ) ≤ _root_.meromorphicOrderAt (q₁.coeff (chartAt ℂ x)) z₀ from ho₁)
  obtain ⟨g₂, hg₂_an, hg₂_ev⟩ := Contour.exists_analyticAt_eventuallyEq_zpow_smul
    ((QuadraticDifferential.meromorphicAt_def q₂ x).1 hq₂)
    (show ((-2 : ℤ) : WithTop ℤ) ≤ _root_.meromorphicOrderAt (q₂.coeff (chartAt ℂ x)) z₀ from ho₂)
  have hval : ∀ {q : QuadraticDifferential X} {g : ℂ → ℂ}, AnalyticAt ℂ g z₀ →
      q.coeff (chartAt ℂ x) =ᶠ[𝓝[≠] z₀] (fun z ↦ (z - z₀) ^ (-2 : ℤ) • g z) →
      q.quadResidue x = g z₀ := fun {q g} hg_an hg_ev ↦ by
    rw [QuadraticDifferential.quadResidue_def]
    simpa using Contour.residue_eq_of_eventuallyEq_zpow_smul (n := -1) (by norm_num) hg_an <| by
      filter_upwards [hg_ev, self_mem_nhdsWithin] with z hz hzne
      rw [hz, smul_eq_mul, smul_eq_mul, ← mul_assoc, sub_mul_zpow_neg_two hzne]
  have hg12_zero : (g₁ - g₂) z₀ = 0 := by
    simp only [Pi.sub_apply, sub_eq_zero, ← hval hg₁_an hg₁_ev, ← hval hg₂_an hg₂_ev, hres]
  have hg12_ge1 := one_le_meromorphicOrderAt_of_analyticAt_zero (hg₁_an.sub hg₂_an) hg12_zero
  have hsub_ev : (q₁ - q₂).coeff (chartAt ℂ x) =ᶠ[𝓝[≠] z₀]
      fun z ↦ (z - z₀) ^ (-2 : ℤ) • (g₁ - g₂) z := by
    filter_upwards [hg₁_ev, hg₂_ev] with z hz1 hz2
    simp only [QuadraticDifferential.coeff_sub, Pi.sub_apply, hz1, hz2, smul_eq_mul]; ring
  have hsub_m : _root_.MeromorphicAt (fun z : ℂ ↦ z - z₀) z₀ :=
    (analyticAt_id.sub analyticAt_const).meromorphicAt
  rw [QuadraticDifferential.order_def, _root_.meromorphicOrderAt_congr hsub_ev]
  change (-1 : WithTop ℤ) ≤
    _root_.meromorphicOrderAt (((fun z : ℂ ↦ z - z₀) ^ (-2 : ℤ)) • (g₁ - g₂)) z₀
  rw [_root_.meromorphicOrderAt_smul (hsub_m.zpow (-2)) (hg₁_an.sub hg₂_an).meromorphicAt,
    _root_.meromorphicOrderAt_zpow hsub_m, meromorphicOrderAt_id_sub_const]
  calc (-1 : WithTop ℤ) = (-2 : ℤ) + (1 : WithTop ℤ) := rfl
    _ ≤ (-2 : ℤ) * (1 : WithTop ℤ) + _root_.meromorphicOrderAt (g₁ - g₂) z₀ := by
      simpa using add_le_add_left hg12_ge1 ((-2 : ℤ) : WithTop ℤ)

/-- Local Laurent criterion for a Jenkins--Strebel ring pole on `OnePoint ℂ`. -/
theorem isStrebelRingPole_of_coeff_eventuallyEq {q : QuadraticDifferential (OnePoint ℂ)}
    {x : OnePoint ℂ} {L : ℝ} {g : ℂ → ℂ} (hL : 0 < L) (hq : q.MeromorphicAt x)
    (hg_an : AnalyticAt ℂ g (chartAt ℂ x x))
    (hg_val : g (chartAt ℂ x x) = -(((L : ℂ) / (2 * Real.pi)) ^ 2))
    (hev : q.coeff (chartAt ℂ x) =ᶠ[𝓝[≠] (chartAt ℂ x x)]
      fun z ↦ (z - chartAt ℂ x x) ^ (-2 : ℤ) • g z) : q.IsStrebelRingPole x L := by
  set z₀ := chartAt ℂ x x
  have hg_ne : g z₀ ≠ 0 := by
    rw [hg_val]; exact neg_ne_zero.mpr (pow_ne_zero 2 (div_ne_zero
      (Complex.ofReal_ne_zero.mpr hL.ne') (mul_ne_zero two_ne_zero pi_ne_zero_C)))
  refine ⟨hL, hq, ?_, ?_⟩
  · rw [QuadraticDifferential.order_def, _root_.meromorphicOrderAt_congr hev]
    have hsub : _root_.MeromorphicAt (fun z : ℂ ↦ z - z₀) z₀ :=
      (analyticAt_id.sub analyticAt_const).meromorphicAt
    change _root_.meromorphicOrderAt (((fun z : ℂ ↦ z - z₀) ^ (-2 : ℤ)) • g) z₀ = (-2 : ℤ)
    rw [_root_.meromorphicOrderAt_smul (hsub.zpow (-2)) hg_an.meromorphicAt,
      _root_.meromorphicOrderAt_zpow hsub, meromorphicOrderAt_id_sub_const,
      hg_an.meromorphicOrderAt_eq, analyticOrderAt_eq_zero.mpr (Or.inr hg_ne)]; simp
  · rw [QuadraticDifferential.quadResidue_def]
    simpa [hg_val] using Contour.residue_eq_of_eventuallyEq_zpow_smul (n := -1) (by norm_num)
      hg_an <| by
        filter_upwards [hev, self_mem_nhdsWithin] with z hz hzne
        rw [hz, smul_eq_mul, smul_eq_mul, ← mul_assoc, sub_mul_zpow_neg_two hzne]

/-- Inversion-chart coefficient formula on `OnePoint ℂ`. -/
theorem coeff_invChart_of_affineChart (q : QuadraticDifferential (OnePoint ℂ))
    {w : ℂ} (hw : w ≠ 0) : q.coeff invChart w = q.coeff affineChart w⁻¹ / w ^ 4 := by
  have hsymm : invChart.symm w = ((w⁻¹ : ℂ) : OnePoint ℂ) := OnePoint.invChart_symm_of_ne_zero hw
  have htr := q.coeff_eq_coeff_mul_deriv_sq affineChart_mem_maxAtlas invChart_mem_maxAtlas
    (y := invChart.symm w) (by simp [hsymm]) (by simp [hsymm, hw])
  rw [invChart.right_inv (by simp), hsymm, OnePoint.affineChart_coe,
    OnePoint.affineChart_comp_invChart_symm, deriv_inv] at htr
  rw [htr]; field_simp [hw]

/-- The biholomorphic Möbius transformation `x ↦ g • x` on `OnePoint ℂ` attached to
`g : GL (Fin 2) ℂ`. -/
def mobiusDiffeomorph (g : GL (Fin 2) ℂ) : OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ where
  toEquiv := MulAction.toPerm g
  contMDiff_toFun := (contMDiff_const_smul (I := 𝓘(ℂ)) (n := (⊤ : WithTop ℕ∞)) g).of_le le_top
  contMDiff_invFun := (contMDiff_const_smul (I := 𝓘(ℂ)) (n := (⊤ : WithTop ℕ∞)) g⁻¹).of_le le_top

/-- Pointwise action of `mobiusDiffeomorph g` on `OnePoint ℂ`. -/
@[simp, grind =] theorem mobiusDiffeomorph_apply (g : GL (Fin 2) ℂ) (x : OnePoint ℂ) :
    mobiusDiffeomorph g x = g • x := rfl

/-- The identity matrix induces the identity diffeomorphism of `OnePoint ℂ`. -/
@[simp, grind =] theorem mobiusDiffeomorph_one :
    mobiusDiffeomorph (1 : GL (Fin 2) ℂ) = Diffeomorph.refl 𝓘(ℂ) (OnePoint ℂ) (⊤ : ℕ∞) :=
  Diffeomorph.ext fun x ↦ by simp

/-- Matrix multiplication corresponds to composition of Möbius diffeomorphisms. -/
@[simp, grind =] theorem mobiusDiffeomorph_mul (g h : GL (Fin 2) ℂ) :
    mobiusDiffeomorph (g * h) = (mobiusDiffeomorph h).trans (mobiusDiffeomorph g) :=
  Diffeomorph.ext fun x ↦ mul_smul g h x

/-- The inverse diffeomorphism of `mobiusDiffeomorph g` is `mobiusDiffeomorph g⁻¹`. -/
@[simp, grind =] theorem mobiusDiffeomorph_symm (g : GL (Fin 2) ℂ) :
    (mobiusDiffeomorph g).symm = mobiusDiffeomorph g⁻¹ := Diffeomorph.ext fun _ ↦ rfl

private theorem coeff_pullback_mobiusDiffeomorph (q : QuadraticDifferential (OnePoint ℂ))
    (g : GL (Fin 2) ℂ) {z : ℂ} (hz : g 1 0 * z + g 1 1 ≠ 0) :
    (q.pullback (mobiusDiffeomorph g)).coeff affineChart z =
      q.coeff affineChart ((g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1)) *
        ((g : Matrix (Fin 2) (Fin 2) ℂ).det / (g 1 0 * z + g 1 1) ^ 2) ^ 2 := by
  have hgz : mobiusDiffeomorph g (z : OnePoint ℂ) =
      (((g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1) : ℂ) : OnePoint ℂ) := by
    rw [mobiusDiffeomorph_apply, OnePoint.smul_some_eq_ite]; exact ite_eq_right hz
  have hpb := q.coeff_pullback (φ := mobiusDiffeomorph g) (x := (z : OnePoint ℂ))
    affineChart_mem_maxAtlas affineChart_mem_maxAtlas (by simp) (by simp [hgz])
    ((mobiusDiffeomorph g).contMDiff.mdifferentiable (by simp) _)
  rw [OnePoint.affineChart_coe, hgz, OnePoint.affineChart_coe] at hpb
  have hcont : ContinuousAt (fun w : ℂ ↦ g 1 0 * w + g 1 1) z := by fun_prop
  have hev : ((affineChart ∘ mobiusDiffeomorph g) ∘ affineChart.symm) =ᶠ[𝓝 z]
      fun w : ℂ ↦ (g 0 0 * w + g 0 1) / (g 1 0 * w + g 1 1) := by
    filter_upwards [hcont.eventually_ne hz] with w hw
    simp only [Function.comp_apply, OnePoint.affineChart_symm_apply, mobiusDiffeomorph_apply,
      OnePoint.smul_some_eq_ite, ite_eq_right hw, OnePoint.affineChart_coe]
  have hd : HasDerivAt (fun w : ℂ ↦ (g 0 0 * w + g 0 1) / (g 1 0 * w + g 1 1))
      ((g : Matrix (Fin 2) (Fin 2) ℂ).det / (g 1 0 * z + g 1 1) ^ 2) z := by
    refine ((((hasDerivAt_id' z).const_mul (g 0 0)).add_const (g 0 1)).div
      (((hasDerivAt_id' z).const_mul (g 1 0)).add_const (g 1 1)) hz).congr_deriv ?_
    rw [Matrix.det_fin_two]; ring
  rw [hpb, hev.deriv_eq, hd.deriv]

/-- Criterion for equality of a Möbius pullback on `OnePoint ℂ` from affine-chart coefficients. -/
theorem pullback_mobiusDiffeomorph_eq_of_coeff
    {q₁ q₂ : QuadraticDifferential (OnePoint ℂ)} {g : GL (Fin 2) ℂ} {P₁ P₂ : Set (OnePoint ℂ)}
    (hinf₁ : ∞ ∈ P₁) (hinf₂ : ∞ ∈ P₂) (hP₁ : ∀ p ∈ P₁, q₁ p = 0) (hP₂ : ∀ p ∈ P₂, q₂ p = 0)
    (hmap : ∀ p ∈ P₂, g • p ∈ P₁) (hmap_inv : ∀ p, p ∉ P₂ → g • p ∉ P₁)
    (hcoeff : ∀ z : ℂ, (z : OnePoint ℂ) ∉ P₂ → g 1 0 * z + g 1 1 ≠ 0 →
      q₁.coeff affineChart ((g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1)) *
        ((g : Matrix (Fin 2) (Fin 2) ℂ).det / (g 1 0 * z + g 1 1) ^ 2) ^ 2 =
        q₂.coeff affineChart z) : q₁.pullback (mobiusDiffeomorph g) = q₂ := by
  funext x; by_cases hx : x ∈ P₂
  · rw [hP₂ x hx]
    exact ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by
      simp only [QuadraticDifferential.pullback_apply, mobiusDiffeomorph_apply, hP₁ _ (hmap x hx)]
      rfl
  · induction x using OnePoint.rec with
    | infty => exact (hx hinf₂).elim
    | coe z =>
      have hden : g 1 0 * z + g 1 1 ≠ 0 := fun h0 ↦ hmap_inv (z : OnePoint ℂ) hx (by
        rw [OnePoint.smul_some_eq_ite, ite_eq_left h0]; exact hinf₁)
      have hc := (coeff_pullback_mobiusDiffeomorph q₁ g hden).trans (hcoeff z hx hden)
      have h1 := (q₁.pullback (mobiusDiffeomorph g)).coeff_smul_mvfderiv_sq
        affineChart_mem_maxAtlas (z := z) (by simp)
      have h2 := q₂.coeff_smul_mvfderiv_sq affineChart_mem_maxAtlas (z := z) (by simp)
      rw [OnePoint.affineChart_symm_apply] at h1 h2; rw [← h1, ← h2, hc]

/-- Two quadratic differentials on `OnePoint ℂ` are **Möbius-equivalent** if one is the pullback
of the other along `mobiusDiffeomorph g` for some `g ∈ GL (Fin 2) ℂ`. -/
def QuadraticDifferential.IsMobiusEquiv (q₁ q₂ : QuadraticDifferential (OnePoint ℂ)) : Prop :=
  ∃ g : GL (Fin 2) ℂ, q₂ = q₁.pullback (mobiusDiffeomorph g)

/-- Definitional characterization of `QuadraticDifferential.IsMobiusEquiv`. -/
@[simp, grind =]
theorem QuadraticDifferential.isMobiusEquiv_iff {q₁ q₂ : QuadraticDifferential (OnePoint ℂ)} :
    q₁.IsMobiusEquiv q₂ ↔ ∃ g : GL (Fin 2) ℂ, q₂ = q₁.pullback (mobiusDiffeomorph g) := Iff.rfl

/-- Reflexivity of Möbius equivalence on quadratic differentials over `OnePoint ℂ`. -/
theorem QuadraticDifferential.IsMobiusEquiv.refl (q : QuadraticDifferential (OnePoint ℂ)) :
    q.IsMobiusEquiv q :=
  ⟨1, by rw [show (mobiusDiffeomorph (1 : GL (Fin 2) ℂ) : OnePoint ℂ → OnePoint ℂ) = id from
    funext fun x ↦ by simp, pullback_id]⟩

/-- Symmetry of Möbius equivalence on quadratic differentials over `OnePoint ℂ`. -/
theorem QuadraticDifferential.IsMobiusEquiv.symm {q₁ q₂ : QuadraticDifferential (OnePoint ℂ)}
    (h : q₁.IsMobiusEquiv q₂) : q₂.IsMobiusEquiv q₁ := by
  obtain ⟨g, rfl⟩ := h; refine ⟨g⁻¹, ?_⟩
  rw [← pullback_comp _ ((mobiusDiffeomorph g⁻¹).contMDiff.mdifferentiable (by simp))
    ((mobiusDiffeomorph g).contMDiff.mdifferentiable (by simp)),
    show (mobiusDiffeomorph g : OnePoint ℂ → OnePoint ℂ) ∘ mobiusDiffeomorph g⁻¹ = id from
      funext fun x ↦ by simp, pullback_id]

/-- Transitivity of Möbius equivalence on quadratic differentials over `OnePoint ℂ`. -/
theorem QuadraticDifferential.IsMobiusEquiv.trans {q₁ q₂ q₃ : QuadraticDifferential (OnePoint ℂ)}
    (h₁₂ : q₁.IsMobiusEquiv q₂) (h₂₃ : q₂.IsMobiusEquiv q₃) : q₁.IsMobiusEquiv q₃ := by
  obtain ⟨g, rfl⟩ := h₁₂; obtain ⟨h, rfl⟩ := h₂₃; refine ⟨g * h, ?_⟩
  rw [← pullback_comp _ ((mobiusDiffeomorph h).contMDiff.mdifferentiable (by simp))
    ((mobiusDiffeomorph g).contMDiff.mdifferentiable (by simp))]
  congr 1; funext x; simp

private theorem coeff_sphereUnitStrebelOneForm_sq_affineChart (z : ℂ) :
    sphereUnitStrebelOneForm.sq.coeff affineChart z =
      -(((1 : ℂ) / (2 * Real.pi)) ^ 2) / z ^ 2 := by
  rw [QuadraticDifferential.coeff_sq, coeff_sphereUnitStrebelOneForm_affineChart]
  simp only [Pi.pow_apply, mul_pow, div_pow, Complex.I_sq, inv_pow]; ring

private theorem isStrebelRingPole_sphereUnitStrebelOneForm_sq_infty :
    sphereUnitStrebelOneForm.sq.IsStrebelRingPole (∞ : OnePoint ℂ) 1 := by
  refine isStrebelRingPole_of_coeff_eventuallyEq zero_lt_one
    (QuadraticDifferential.meromorphicAt_sq (meromorphicAt_sphereUnitStrebelOneForm ∞))
    (g := fun _ ↦ -(((1 : ℂ) / (2 * Real.pi)) ^ 2)) analyticAt_const (by simp) ?_
  rw [OnePoint.chartAt_infty, OnePoint.invChart_infty]
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [coeff_invChart_of_affineChart _ hw, coeff_sphereUnitStrebelOneForm_sq_affineChart]
  simp only [sub_zero, zpow_neg, zpow_ofNat, smul_eq_mul]; field_simp [hw, pi_ne_zero_C]

private theorem chart_disk_props (e : OpenPartialHomeomorph (OnePoint ℂ) ℂ)
    (he_at : e ∈ atlas ℂ (OnePoint ℂ)) (he_max : e ∈ maximalAtlas 𝓘(ℂ) 1 (OnePoint ℂ))
    (htgt : e.target = univ) (hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (e.symm : ℂ → OnePoint ℂ))
    (q : QuadraticDifferential (OnePoint ℂ)) :
    Set.MapsTo e.symm (Metric.ball 0 1) (e.symm '' Metric.ball 0 1) ∧
    Set.MapsTo e (e.symm '' Metric.ball 0 1) (Metric.ball 0 1) ∧
    Set.LeftInvOn e e.symm (Metric.ball 0 1) ∧
    Set.RightInvOn e e.symm (e.symm '' Metric.ball 0 1) ∧
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (e.symm : ℂ → OnePoint ℂ) (Metric.ball 0 1) ∧
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (e : OnePoint ℂ → ℂ) (e.symm '' Metric.ball 0 1) ∧
    ∀ w : ℂ, (q.pullback e.symm).coeff (OpenPartialHomeomorph.refl ℂ) w = q.coeff e w := by
  have hri : ∀ z : ℂ, e (e.symm z) = z := fun z ↦ e.right_inv (htgt ▸ mem_univ z)
  refine ⟨mapsTo_image _ _, fun _ ⟨z, hz, hzx⟩ ↦ by rwa [← hzx, hri], fun z _ ↦ hri z,
    fun _ ⟨z, _, hzx⟩ ↦ by rw [← hzx, hri], hmd.mdifferentiableOn, fun y hy ↦ by
      rcases hy with ⟨z, _, rfl⟩
      exact (mdifferentiableAt_atlas he_at
        (e.map_target (htgt ▸ mem_univ z))).mdifferentiableWithinAt,
    fun w ↦ ?_⟩
  have hpb := q.coeff_pullback (φ := e.symm) (e := OpenPartialHomeomorph.refl ℂ)
    (chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) w) he_max (mem_univ w)
    (e.map_target (htgt ▸ mem_univ w)) (hmd w)
  have hid : (e ∘ e.symm) ∘ (OpenPartialHomeomorph.refl ℂ).symm = id := funext hri
  rw [hid, deriv_id, one_pow, mul_one, OpenPartialHomeomorph.refl_apply, id_eq, hri] at hpb
  exact hpb

/-- Under standard Lean axioms, witness: `sphereUnitStrebelOneForm.sq` is a Strebel differential
on `{0, ∞}` with unit
circumferences, decomposed into the open unit disks `|z| < 1` and `|z⁻¹| < 1`. -/
theorem isStrebelOn_sphereUnitStrebelOneForm_sq [DecidableEq (OnePoint ℂ)] :
    sphereUnitStrebelOneForm.sq.IsStrebelOn
      ({((0 : ℂ) : OnePoint ℂ), ∞} : Finset (OnePoint ℂ)) (fun _ ↦ 1) := by
  let P : Finset (OnePoint ℂ) := {((0 : ℂ) : OnePoint ℂ), ∞}
  refine ⟨fun x ↦ QuadraticDifferential.meromorphicAt_sq (meromorphicAt_sphereUnitStrebelOneForm x),
    fun x hx ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_, ?_⟩
  · induction x using OnePoint.rec with
    | infty => exact (hx (by simp)).elim
    | coe z =>
      have hz0 : z ≠ 0 := fun h ↦ hx (by simp [h])
      rw [QuadraticDifferential.holomorphicAt_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe,
        show sphereUnitStrebelOneForm.sq.coeff affineChart =
          fun w : ℂ ↦ -(((1 : ℂ) / (2 * Real.pi)) ^ 2) / w ^ 2 from
          funext coeff_sphereUnitStrebelOneForm_sq_affineChart]
      fun_prop (disch := exact pow_ne_zero 2 hz0)
  · rcases Finset.mem_insert.mp hp with rfl | h
    · exact isStrebelRingPole_sphereUnitStrebelOneForm_sq
    · rw [Finset.mem_singleton.mp h]; exact isStrebelRingPole_sphereUnitStrebelOneForm_sq_infty
  · rcases Finset.mem_insert.mp hp with rfl | h <;> [skip; rw [Finset.mem_singleton.mp h]] <;>
      exact ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by
        simp [sphereUnitStrebelOneForm_def]
  · let eOf : P → OpenPartialHomeomorph (OnePoint ℂ) ℂ := fun p ↦
      if p.val = ((0 : ℂ) : OnePoint ℂ) then affineChart else invChart
    have hp_cases : ∀ p : P, p.val = ((0 : ℂ) : OnePoint ℂ) ∨ p.val = ∞ := fun p ↦ by
      simpa only [P, Finset.mem_insert, Finset.mem_singleton] using p.property
    have hdisj01 : Disjoint (affineChart.symm '' Metric.ball (0 : ℂ) 1)
        (invChart.symm '' Metric.ball (0 : ℂ) 1) := by
      rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hzw⟩
      rw [OnePoint.affineChart_symm_apply] at hzw
      by_cases hw0 : w = 0
      · rw [hw0, OnePoint.invChart_symm_zero] at hzw; exact OnePoint.infty_ne_coe z hzw
      · rw [OnePoint.invChart_symm_of_ne_zero hw0] at hzw; rw [mem_ball_zero_iff] at hz hw
        have : 1 < ‖w‖ := (inv_lt_one_iff₀.mp (by
          simpa [← OnePoint.coe_injective hzw, norm_inv] using hz)).resolve_left
            (not_le_of_gt (norm_pos_iff.mpr hw0))
        linarith
    refine ⟨fun p ↦ (eOf p).symm '' Metric.ball 0 1, fun p ↦ (eOf p).symm, fun p ↦ eOf p,
      fun p ↦ ?_, fun p₁ p₂ hne ↦ ?_, ?_, fun p ↦ ?_⟩
    · dsimp only [eOf]; rcases hp_cases p with hp0 | hpinf
      · rw [ite_eq_left hp0]
        exact ⟨affineChart.symm.isOpen_image_of_subset_source Metric.isOpen_ball (by simp),
          ⟨0, Metric.mem_ball_self zero_lt_one, by simpa using hp0.symm⟩⟩
      · rw [ite_eq_right (hpinf ▸ OnePoint.infty_ne_coe 0)]
        exact ⟨invChart.symm.isOpen_image_of_subset_source Metric.isOpen_ball (by simp),
          ⟨0, Metric.mem_ball_self zero_lt_one, by simp [hpinf]⟩⟩
    · dsimp only [eOf]; rcases hp_cases p₁ with h1 | h1 <;> rcases hp_cases p₂ with h2 | h2
      · exact (hne (Subtype.ext (h1.trans h2.symm))).elim
      · rw [ite_eq_left h1, ite_eq_right (h2 ▸ OnePoint.infty_ne_coe 0)]; exact hdisj01
      · rw [ite_eq_right (h1 ▸ OnePoint.infty_ne_coe 0), ite_eq_left h2]; exact hdisj01.symm
      · exact (hne (Subtype.ext (h1.trans h2.symm))).elim
    · rw [dense_iff_closure_eq, eq_univ_iff_forall]; intro x
      have hsub0 : affineChart.symm '' Metric.ball (0 : ℂ) 1 ⊆
          ⋃ p : P, (eOf p).symm '' Metric.ball 0 1 := fun y hy ↦
        mem_iUnion.mpr ⟨⟨((0 : ℂ) : OnePoint ℂ), by simp [P]⟩, by simpa [eOf] using hy⟩
      have hsubinf : invChart.symm '' Metric.ball (0 : ℂ) 1 ⊆
          ⋃ p : P, (eOf p).symm '' Metric.ball 0 1 := fun y hy ↦
        mem_iUnion.mpr ⟨⟨∞, by simp [P]⟩, by simpa [eOf, OnePoint.infty_ne_coe] using hy⟩
      induction x using OnePoint.rec with
      | infty => exact subset_closure (hsubinf ⟨0, Metric.mem_ball_self zero_lt_one, by simp⟩)
      | coe z =>
        by_cases hz : ‖z‖ < 1
        · exact subset_closure
            (hsub0 ⟨z, mem_ball_zero_iff.mpr hz, OnePoint.affineChart_symm_apply z⟩)
        · by_cases hz1 : 1 < ‖z‖
          · exact subset_closure (hsubinf ⟨z⁻¹,
              mem_ball_zero_iff.mpr (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz1),
              by simp [norm_ne_zero_iff.mp (by linarith : ‖z‖ ≠ 0)]⟩)
          · have hnorm1 : ‖z‖ = 1 := le_antisymm (not_lt.mp hz1) (not_lt.mp hz)
            have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
              simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
                ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
                  (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
            refine mem_closure_of_tendsto (OnePoint.continuous_coe.continuousAt.tendsto.comp
              (by simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp h1).mul_const z :
                Tendsto (fun n : ℕ ↦ ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * z) atTop (𝓝 z))) <|
              Eventually.of_forall fun n ↦ hsub0 ⟨_, ?_, OnePoint.affineChart_symm_apply _⟩
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, hnorm1, mul_one,
              Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith)))]
            have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
            linarith
    · dsimp only [eOf]; rcases hp_cases p with hp0 | hpinf
      · simp only [ite_eq_left hp0]
        have hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (affineChart.symm : ℂ → OnePoint ℂ) := by
          rw [show (affineChart.symm : ℂ → OnePoint ℂ) = OnePoint.some from
            funext OnePoint.affineChart_symm_apply]
          exact OnePoint.contMDiff_coe.mdifferentiable (by simp)
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := chart_disk_props affineChart (Or.inl rfl)
          affineChart_mem_maxAtlas (by simp) hmd sphereUnitStrebelOneForm.sq
        exact ⟨h1, h2, h3, h4, by simpa using hp0.symm, h5, h6, fun z _ ↦ by
          rw [h7, coeff_sphereUnitStrebelOneForm_sq_affineChart]; push_cast; rfl⟩
      · simp only [ite_eq_right (hpinf ▸ OnePoint.infty_ne_coe 0)]
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := chart_disk_props invChart (Or.inr rfl)
          invChart_mem_maxAtlas (by simp) (OnePoint.contMDiff_invChart_symm.mdifferentiable
          (by simp)) sphereUnitStrebelOneForm.sq
        exact ⟨h1, h2, h3, h4, by simp [hpinf], h5, h6, fun w hw ↦ by
          rw [h7, coeff_invChart_of_affineChart _ hw.2,
            coeff_sphereUnitStrebelOneForm_sq_affineChart]
          push_cast; field_simp [hw.2, pi_ne_zero_C]⟩

/-- Positive witness for `QuadraticDifferential.IsMobiusEquiv` on distinct differentials. -/
theorem exists_isMobiusEquiv_ne :
    ∃ q₁ q₂ : QuadraticDifferential (OnePoint ℂ), q₁ ≠ q₂ ∧ q₁.IsMobiusEquiv q₂ := by
  classical
  let g := mkGL2 1 1 0 1 (by norm_num)
  refine ⟨sphereUnitStrebelOneForm.sq,
    sphereUnitStrebelOneForm.sq.pullback (mobiusDiffeomorph g), fun h ↦ ?_, ⟨g, rfl⟩⟩
  have hord := congrArg (fun q : QuadraticDifferential (OnePoint ℂ) ↦
    q.order ((0 : ℂ) : OnePoint ℂ)) h
  have hg0 : mobiusDiffeomorph g ((0 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
    rw [mobiusDiffeomorph_apply, OnePoint.smul_some_eq_ite]; simp [g, mkGL2]
  have hq1 : sphereUnitStrebelOneForm.sq.order ((1 : ℂ) : OnePoint ℂ) = 0 := by
    have han := isStrebelOn_sphereUnitStrebelOneForm_sq.holomorphicAt_of_notMem
      (x := ((1 : ℂ) : OnePoint ℂ)) (by simp)
    have hne : sphereUnitStrebelOneForm.sq.coeff affineChart 1 ≠ 0 := by
      rw [coeff_sphereUnitStrebelOneForm_sq_affineChart]; simp
    rw [QuadraticDifferential.order_def, han.meromorphicOrderAt_eq]
    simpa [OnePoint.chartAt_coe, OnePoint.affineChart_coe] using
      congrArg (ENat.map (Nat.cast : ℕ → ℤ)) (analyticOrderAt_eq_zero.mpr (Or.inr hne))
  have h1 : (sphereUnitStrebelOneForm.sq.pullback (mobiusDiffeomorph g)).order
      ((0 : ℂ) : OnePoint ℂ) = 0 := by
    rw [QuadraticDifferential.order_pullback_of_eq_int
      (isStrebelOn_sphereUnitStrebelOneForm_sq.meromorphicAt _) (by rw [hg0, hq1]; rfl)
      (Eventually.of_forall fun u ↦ (mobiusDiffeomorph g).contMDiff.mdifferentiable (by simp) u)
      (QuadraticDifferential.not_eventuallyConst_diffeomorph _ _),
      QuadraticDifferential.localMultiplicity_diffeomorph]; rfl
  rw [isStrebelRingPole_sphereUnitStrebelOneForm_sq.2.2.1, h1] at hord
  exact (by decide : ((-2 : ℤ) : WithTop ℤ) ≠ 0) hord

/-- Negative witness for `QuadraticDifferential.IsMobiusEquiv`. -/
theorem exists_not_isMobiusEquiv :
    ∃ q₁ q₂ : QuadraticDifferential (OnePoint ℂ), ¬ q₁.IsMobiusEquiv q₂ := by
  refine ⟨0, sphereUnitStrebelOneForm.sq, fun ⟨g, hg⟩ ↦ ?_⟩
  rw [QuadraticDifferential.pullback_zero] at hg
  have hord := congrArg (fun q : QuadraticDifferential (OnePoint ℂ) ↦
    q.order ((0 : ℂ) : OnePoint ℂ)) hg
  rw [isStrebelRingPole_sphereUnitStrebelOneForm_sq.2.2.1, QuadraticDifferential.order_zero] at hord
  exact WithTop.coe_ne_top hord

/-- Sharpness obstruction: no quadratic differential on `OnePoint ℂ` is Strebel with one pole. -/
theorem not_exists_isStrebelOn_sphere_singleton (p : OnePoint ℂ) (L : OnePoint ℂ → ℝ) :
    ¬ ∃ q : QuadraticDifferential (OnePoint ℂ), q.IsStrebelOn {p} L := by
  rintro ⟨q, hq⟩
  exact hq.order_ne_top p <| order_eq_top_of_divisor_lower_bound (S := {p}) (c := fun _ ↦ -2)
    hq.meromorphicAt (fun x hx ↦ (hq.holomorphicAt_of_notMem hx).order_nonneg)
    (fun y hy ↦ by
      rw [Finset.mem_singleton.mp hy, (hq.isStrebelRingPole (Finset.mem_singleton_self p)).2.2.1])
    (by simp) p

/-- Sharpness obstruction: no quadratic differential on `OnePoint ℂ` is Strebel on two distinct
poles `{p₁, p₂}` with unequal circumferences `L p₁ ≠ L p₂`. -/
theorem not_exists_isStrebelOn_sphere_pair_ne [DecidableEq (OnePoint ℂ)]
    {p₁ p₂ : OnePoint ℂ} (hp : p₁ ≠ p₂) {L : OnePoint ℂ → ℝ} (hL : L p₁ ≠ L p₂) :
    ¬ ∃ q : QuadraticDifferential (OnePoint ℂ), q.IsStrebelOn {p₁, p₂} L := by
  rintro ⟨q, hq⟩
  obtain ⟨g, -, hg0, hginf⟩ := OnePoint.exists_smul_zero_infty_eq hp
  let q' := q.pullback (mobiusDiffeomorph g)
  have hmap : ({p₁, p₂} : Finset (OnePoint ℂ)).map
      (mobiusDiffeomorph g).symm.toEquiv.toEmbedding = {((0 : ℂ) : OnePoint ℂ), ∞} := by
    ext x
    simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Diffeomorph.coe_toEquiv,
      Function.Embedding.coeFn_mk, mobiusDiffeomorph_symm, mobiusDiffeomorph_apply]
    exact ⟨fun ⟨y, hy, hxy⟩ ↦ hy.elim (fun h ↦ Or.inl (by rw [← hxy, h, ← hg0, inv_smul_smul]))
        (fun h ↦ Or.inr (by rw [← hxy, h, ← hginf, inv_smul_smul])),
      fun hx ↦ hx.elim (fun h ↦ ⟨p₁, Or.inl rfl, by rw [h, ← hg0, inv_smul_smul]⟩)
        (fun h ↦ ⟨p₂, Or.inr rfl, by rw [h, ← hginf, inv_smul_smul]⟩)⟩
  have hq' : q'.IsStrebelOn {((0 : ℂ) : OnePoint ℂ), ∞} (L ∘ mobiusDiffeomorph g) := by
    rw [← hmap]; exact hq.pullback_diffeomorph (mobiusDiffeomorph g)
  have hp0 := hq'.isStrebelRingPole (p := ((0 : ℂ) : OnePoint ℂ)) (by simp)
  have hpinf := hq'.isStrebelRingPole (p := ∞) (by simp)
  have hl1 : 0 < L p₁ := by simpa [hg0] using hp0.1
  have hl2 : 0 < L p₂ := by simpa [hginf] using hpinf.1
  let c : ℂ := ((L p₁ : ℂ) ^ 2)
  have hc_ne : c ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hl1.ne')
  let r := q' - c • sphereUnitStrebelOneForm.sq
  have hr_ord0 : (-1 : WithTop ℤ) ≤ r.order ((0 : ℂ) : OnePoint ℂ) := by
    refine neg_one_le_order_sub_of_quadResidue_eq (hq'.meromorphicAt _)
      ((isStrebelOn_sphereUnitStrebelOneForm_sq.meromorphicAt _).const_smul c)
      (by rw [hp0.2.2.1]; exact le_rfl)
      (by rw [QuadraticDifferential.order_const_smul hc_ne,
        isStrebelRingPole_sphereUnitStrebelOneForm_sq.2.2.1]; exact le_rfl) ?_
    rw [QuadraticDifferential.quadResidue_const_smul,
      isStrebelRingPole_sphereUnitStrebelOneForm_sq.2.2.2, hp0.2.2.2]
    simp only [c, comp_apply, mobiusDiffeomorph_apply, hg0]; push_cast; ring
  have hr_ordinf : (-2 : WithTop ℤ) ≤ r.order ∞ := by
    have hmin := QuadraticDifferential.order_add (hq'.meromorphicAt ∞)
      ((isStrebelOn_sphereUnitStrebelOneForm_sq.meromorphicAt ∞).const_smul c).neg
    rwa [← sub_eq_add_neg, QuadraticDifferential.order_neg,
      QuadraticDifferential.order_const_smul hc_ne, hpinf.2.2.1,
      isStrebelRingPole_sphereUnitStrebelOneForm_sq_infty.2.2.1, min_self] at hmin
  have hr_top : r.order ∞ = ⊤ :=
    order_eq_top_of_divisor_lower_bound (S := {((0 : ℂ) : OnePoint ℂ), ∞})
      (c := fun x ↦ if x = ((0 : ℂ) : OnePoint ℂ) then -1 else -2)
      (fun x ↦ (hq'.meromorphicAt x).sub
        ((isStrebelOn_sphereUnitStrebelOneForm_sq.meromorphicAt x).const_smul c))
      (fun x hx ↦ ((hq'.holomorphicAt_of_notMem hx).sub
        ((isStrebelOn_sphereUnitStrebelOneForm_sq.holomorphicAt_of_notMem hx).const_smul
          c)).order_nonneg)
      (fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | h
        · simpa using hr_ord0
        · rw [Finset.mem_singleton.mp h]; simpa [OnePoint.infty_ne_coe] using hr_ordinf)
      (by rw [Finset.sum_pair (OnePoint.coe_ne_infty 0)]; simp [OnePoint.infty_ne_coe]) ∞
  have hres_eq : q'.quadResidue ∞ = (c • sphereUnitStrebelOneForm.sq).quadResidue ∞ :=
    QuadraticDifferential.quadResidue_congr <|
      (QuadraticDifferential.eventually_apply_eq_zero_of_order_eq_top hr_top).mono
        fun _ hy ↦ sub_eq_zero.mp hy
  rw [QuadraticDifferential.quadResidue_const_smul,
    isStrebelRingPole_sphereUnitStrebelOneForm_sq_infty.2.2.2, hpinf.2.2.2] at hres_eq
  simp only [c, comp_apply, mobiusDiffeomorph_apply, hginf] at hres_eq
  have hsq_r : L p₂ ^ 2 = L p₁ ^ 2 := by
    exact_mod_cast show ((L p₂ : ℂ) ^ 2) = ((L p₁ : ℂ) ^ 2) by
      have hmul := congrArg (· * (4 * (Real.pi : ℂ) ^ 2)) hres_eq
      push_cast at hmul; field_simp [pi_ne_zero_C] at hmul; linear_combination -hmul
  rcases mul_eq_zero.mp (show (L p₁ - L p₂) * (L p₁ + L p₂) = 0 by linarith) with h1 | h2
  · exact hL (sub_eq_zero.mp h1)
  · linarith

end TauCeti.RiemannSurface
