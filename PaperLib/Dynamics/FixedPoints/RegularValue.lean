module

public import PaperLib.Dynamics.FixedPoints.EuclideanDegree
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Determinant

import PaperLib.Dynamics.FixedPoints.Linearization
import PaperLib.Dynamics.FixedPoints.ProductDegree
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Regular-Value Jacobian-Sign Sum and Poincaré–Hopf Formulas on Balls and Boxes

This module proves the local Fréchet linearization degree formula at regular points and the
regular-value Jacobian-sign sum formula for the Euclidean Brouwer degree on
`EuclideanSpace ℝ (Fin d)`, together with Poincaré–Hopf regular-zero sign-sum, odd-parity, and
interior zero-existence theorems for inward-pointing vector fields on closed Euclidean balls
`Metric.closedBall c R` and compact coordinate boxes `Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)`
(transported via `EuclideanSpace.equiv (Fin d) ℝ`), as well as multi-dimensional linear and
nonlinear 3-zero witnesses and boundary-sharpness counterexamples.

## Main declarations

- `Dynamics.brouwerDegree_linearMap_ball_center`, `Dynamics.brouwerDegree_linearMap_sub_ball`,
  `Dynamics.brouwerDegree_neg_sub_ball`: shifted linear and antipodal-sink ball degree formulas.
- `Dynamics.exists_pos_forall_mem_Ioo_brouwerDegree_ball_eq_sign_det`: local isolation and
  determinant-sign Brouwer degree formula at a regular point.
- `Dynamics.finite_preimage_singleton_inter_of_regular`,
  `Dynamics.brouwerDegree_eq_sum_sign_det_of_regular`,
  `Dynamics.brouwerDegree_eq_finsum_sign_det_of_regular`: finiteness of regular fibers and the
  regular-value Jacobian-sign sum formula.
- `Dynamics.brouwerDegree_ball_of_inward`, `Dynamics.exists_zero_ball_of_inward`,
  `Dynamics.poincareHopf_closedBall_of_inward`, `Dynamics.odd_ncard_zeros_closedBall_of_inward`:
  inward-ball Brouwer degree `(-1) ^ d`, zero existence, Poincaré–Hopf sign sum, and odd parity.
- `Dynamics.exists_zero_box_of_inward`, `Dynamics.poincareHopf_box_of_inward`,
  `Dynamics.odd_ncard_zeros_box_of_inward`, `Dynamics.exists_zero_det_lt_zero_box_of_inward`:
  inward-box zero existence, Poincaré–Hopf sign sum, and odd-dimension parity and negative-Jacobian
  existence.
- `Dynamics.poincareHopf_neg_id_closedBall`, `Dynamics.poincareHopf_neg_id_box`,
  `Dynamics.poincareHopf_cubic_three_zeros_box_fin_three`,
  `Dynamics.not_inward_and_sign_det_ne_id_closedBall_odd`,
  `Dynamics.not_inward_and_sign_det_ne_id_box_odd`, `Dynamics.ncard_zeros_eq_zero_add_three_box`:
  positive and negative witnesses.

## References

* Indika Rajapakse, Steve Smale, *Mathematics of the Genome*, arXiv:1510.00080 (2015) (source
  licensed under CC0 1.0).
-/

@[expose] public section

namespace Dynamics

open Filter Function Metric Set Topology

section RegularValueSignSum

private lemma injective_of_det_ne_zero {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] {L : W →ₗ[ℝ] W} (hL : LinearMap.det L ≠ 0) :
    Function.Injective L := by
  have hu : IsUnit L := (LinearMap.isUnit_iff_isUnit_det L).mpr (isUnit_iff_ne_zero.mpr hL)
  exact LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot L).mp hu)

/-- For an invertible linear map `L` on `EuclideanSpace ℝ (Fin d)` (`LinearMap.det L ≠ 0`), any
center `a`, and any radius `r > 0`, `brouwerDegree L (Metric.ball a r) (L a)` equals
`SignType.sign (LinearMap.det L)`. -/
theorem brouwerDegree_linearMap_ball_center {d : ℕ}
    {L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hL : LinearMap.det L ≠ 0) (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    brouwerDegree L (Metric.ball a r) (L a) = (SignType.sign (LinearMap.det L) : ℤ) := by
  have hinj : Function.Injective L := injective_of_det_ne_zero hL
  have hL_cont : Continuous L := L.continuous_of_finiteDimensional
  let R : ℝ := ‖a‖ + r + 1
  have hR_pos : 0 < R := by have := norm_nonneg a; linarith
  have hsub : Metric.ball a r ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    have hz' : ‖z - a‖ < r := by simpa [dist_eq_norm] using hz
    calc ‖z‖ = ‖(z - a) + a‖ := by abel_nf
      _ ≤ ‖z - a‖ + ‖a‖ := norm_add_le _ _
      _ < R := by linarith
  have hexc : brouwerDegree L (Metric.ball 0 R) (L a) =
      brouwerDegree L (Metric.ball a r) (L a) := by
    refine brouwerDegree_excision isOpen_ball isBounded_ball hL_cont.continuousOn
      isOpen_ball hsub ?_
    rintro ⟨z, ⟨_, hz_not⟩, hLz⟩
    exact hz_not ((hinj hLz) ▸ mem_ball_self hr)
  let H : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ ↦ L
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ L (t • a)
  have hH_cont : ContinuousOn (Function.uncurry H)
      (Icc (0 : ℝ) 1 ×ˢ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) :=
    (hL_cont.comp continuous_snd).continuousOn
  have hγ_cont : ContinuousOn γ (Icc (0 : ℝ) 1) :=
    (hL_cont.comp (continuous_id.smul continuous_const)).continuousOn
  have h_fr : ∀ t ∈ Icc (0 : ℝ) 1,
      γ t ∉ H t '' frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) := by
    rintro t ⟨ht0, ht1⟩ ⟨z, hz_fr, hEq⟩
    have hz_eq : z = t • a := hinj hEq
    have hta_mem : t • a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht0]
      have hle : t * ‖a‖ ≤ 1 * ‖a‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg a)
      linarith
    have hz_not : z ∉ interior (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) := hz_fr.2
    rw [isOpen_ball.interior_eq] at hz_not
    exact hz_not (hz_eq ▸ hta_mem)
  have hhom := brouwerDegree_homotopy_invariant_one isOpen_ball isBounded_ball hH_cont hγ_cont h_fr
  have hγ1 : γ 1 = L a := by simp [γ]
  have hγ0 : γ 0 = 0 := by simp [γ]
  rw [← hexc]
  have hhom' : brouwerDegree L (Metric.ball 0 R) (L a) = brouwerDegree L (Metric.ball 0 R) 0 := by
    simpa [H, hγ1, hγ0] using hhom
  rw [hhom', PaperLib.Dynamics.brouwerDegree_linearMap_ball hL hR_pos]

/-- For an invertible linear map `L` on `EuclideanSpace ℝ (Fin d)` (`LinearMap.det L ≠ 0`), any
center `a`, and any radius `r > 0`, the shifted map `z ↦ L (z - a)` has Brouwer degree
`SignType.sign (LinearMap.det L)` at `0` on `Metric.ball a r`. -/
theorem brouwerDegree_linearMap_sub_ball {d : ℕ}
    {L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hL : LinearMap.det L ≠ 0) (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    brouwerDegree (fun z ↦ L (z - a)) (Metric.ball a r) 0 =
      (SignType.sign (LinearMap.det L) : ℤ) := by
  have hinj : Function.Injective L := injective_of_det_ne_zero hL
  have hL_cont : Continuous L := L.continuous_of_finiteDimensional
  have h_fr : L a ∉ L '' frontier (Metric.ball a r) := by
    rintro ⟨z, hz_fr, hLz⟩
    have hz_not : z ∉ interior (Metric.ball a r) := hz_fr.2
    rw [isOpen_ball.interior_eq] at hz_not
    exact hz_not ((hinj hLz) ▸ mem_ball_self hr)
  have hfun : (fun z ↦ L (z - a)) = fun z ↦ L z - L a := by ext z; simp [map_sub]
  rw [hfun, brouwerDegree_sub_const isOpen_ball isBounded_ball hL_cont.continuousOn h_fr,
    brouwerDegree_linearMap_ball_center hL a hr]

private lemma sign_neg_one_pow_int (d : ℕ) :
    (SignType.sign ((-1 : ℝ) ^ d) : ℤ) = (-1 : ℤ) ^ d := by
  rcases Nat.even_or_odd d with heven | hodd
  · rw [heven.neg_one_pow, heven.neg_one_pow, sign_one]; rfl
  · rw [hodd.neg_one_pow, hodd.neg_one_pow, sign_neg (by norm_num : (-1 : ℝ) < 0)]; rfl

/-- The inward linear sink `z ↦ -(z - c)` on `EuclideanSpace ℝ (Fin d)` has Brouwer degree
`(-1 : ℤ) ^ d` at `0` on `Metric.ball c r` for every center `c` and radius `r > 0`. -/
theorem brouwerDegree_neg_sub_ball {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    brouwerDegree (fun z : EuclideanSpace ℝ (Fin d) ↦ -(z - c)) (Metric.ball c r) 0 =
      (-1 : ℤ) ^ d := by
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := -LinearMap.id
  have hdet : LinearMap.det L = (-1 : ℝ) ^ d := by
    have hsmul : L = (-1 : ℝ) • (LinearMap.id :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by ext x; simp [L]
    rw [hsmul, LinearMap.det_smul, finrank_euclideanSpace, Fintype.card_fin, LinearMap.det_id,
      mul_one]
  have hdet_ne : LinearMap.det L ≠ 0 := hdet ▸ pow_ne_zero d (by norm_num)
  have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ -(z - c)) = fun z ↦ L (z - c) := rfl
  rw [hfun, brouwerDegree_linearMap_sub_ball hdet_ne c hr, hdet, sign_neg_one_pow_int]

/-- **Local Fréchet linearization at a regular point**: if `f` on `EuclideanSpace ℝ (Fin d)` is
continuous on a neighborhood `D ∈ 𝓝 a`, `f a = y`, and `HasFDerivAt f L a` holds with
`LinearMap.det L ≠ 0`, then there exists `r₀ > 0` such that for every `r ∈ Set.Ioo 0 r₀`,
`Metric.closedBall a r ⊆ D`, `f z ≠ y` on `Metric.closedBall a r \ {a}`, and
`brouwerDegree f (Metric.ball a r) y = SignType.sign (LinearMap.det L)`. -/
theorem exists_pos_forall_mem_Ioo_brouwerDegree_ball_eq_sign_det {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {D : Set (EuclideanSpace ℝ (Fin d))} {a y : EuclideanSpace ℝ (Fin d)}
    (hD : D ∈ 𝓝 a) (hf : ContinuousOn f D) (hfa : f a = y) (hd : HasFDerivAt f L a)
    (hdet : LinearMap.det
      (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ≠ 0) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀, Metric.closedBall a r ⊆ D ∧
      (∀ z ∈ Metric.closedBall a r \ {a}, f z ≠ y) ∧
      brouwerDegree f (Metric.ball a r) y =
        (SignType.sign (LinearMap.det
          (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) : ℤ) := by
  have hL_det : L.det ≠ 0 := hdet
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    L.toContinuousLinearEquivOfDetNeZero hL_det
  have he_coe : (e : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) = L :=
    L.coe_toContinuousLinearEquivOfDetNeZero hL_det
  have hg_cont : ContinuousOn (fun z ↦ f z - y) D := hf.sub continuousOn_const
  have hga : f a - y = 0 := sub_eq_zero.mpr hfa
  have hg_deriv : HasFDerivAt (fun z ↦ f z - y)
      (e : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) a := by
    rw [he_coe]; simpa using hd.sub_const y
  obtain ⟨r₀, hr₀_pos, hr₀⟩ :=
  PaperLib.Dynamics.exists_pos_forall_mem_Ioo_brouwerDegree_ball_eq_linear_of_continuousLinearEquiv
      hD hg_cont hga hg_deriv
  refine ⟨r₀, hr₀_pos, fun r hr ↦ ?_⟩
  obtain ⟨hsub_D, hne_sub, hdeg_eq⟩ := hr₀ r hr
  have hne : ∀ z ∈ Metric.closedBall a r \ {a}, f z ≠ y :=
    fun z hz hfz ↦ hne_sub z hz (sub_eq_zero.mpr hfz)
  have hf_cl : ContinuousOn f (closure (Metric.ball a r)) :=
    hf.mono (closure_ball_subset_closedBall.trans hsub_D)
  have hy_fr : y ∉ f '' frontier (Metric.ball a r) := by
    rintro ⟨z, hz_fr, hfz⟩
    have hz_not : z ∉ interior (Metric.ball a r) := hz_fr.2
    rw [isOpen_ball.interior_eq] at hz_not
    exact hne z ⟨closure_ball_subset_closedBall hz_fr.1,
      fun hza ↦ hz_not (Set.mem_singleton_iff.mp hza ▸ mem_ball_self hr.1)⟩ hfz
  refine ⟨hsub_D, hne, ?_⟩
  rw [← brouwerDegree_sub_const isOpen_ball isBounded_ball hf_cl hy_fr, hdeg_eq]
  have hlin : (fun z ↦ e (z - a)) = fun z ↦
      (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (z - a) :=
    funext fun z ↦ L.toContinuousLinearEquivOfDetNeZero_apply hL_det (z - a)
  rw [hlin, brouwerDegree_linearMap_sub_ball hdet a hr.1]

private lemma preimage_singleton_inter_eq_inter_closure {E : Type*} [TopologicalSpace E]
    {f : E → E} {U : Set E} {y : E} (hU_open : IsOpen U) (hy : y ∉ f '' frontier U) :
    f ⁻¹' {y} ∩ U = f ⁻¹' {y} ∩ closure U := by
  ext x
  refine ⟨fun ⟨hfx, hxU⟩ ↦ ⟨hfx, subset_closure hxU⟩, fun ⟨hfx, hx_cl⟩ ↦ ⟨hfx, ?_⟩⟩
  by_contra hxU
  exact hy ⟨x, ⟨hx_cl, hU_open.interior_eq.symm ▸ hxU⟩, hfx⟩

/-- Finiteness of a regular fiber: on a bounded open set `U ⊆ EuclideanSpace ℝ (Fin d)` with
`ContinuousOn f (closure U)` and `y ∉ f '' frontier U`, if every `x ∈ f ⁻¹' {y} ∩ U` admits a
Fréchet derivative `L x` with `LinearMap.det (L x) ≠ 0`, then `(f ⁻¹' {y} ∩ U).Finite`. -/
theorem finite_preimage_singleton_inter_of_regular {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U : Set (EuclideanSpace ℝ (Fin d))} {y : EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hf : ContinuousOn f (closure U)) (hy : y ∉ f '' frontier U)
    (hderiv : ∀ x ∈ f ⁻¹' {y} ∩ U, HasFDerivAt f (L x) x)
    (hdet : ∀ x ∈ f ⁻¹' {y} ∩ U, LinearMap.det
      (L x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ≠ 0) :
    (f ⁻¹' {y} ∩ U).Finite := by
  classical
  let S : Set (EuclideanSpace ℝ (Fin d)) := f ⁻¹' {y} ∩ U
  have hS_eq : S = f ⁻¹' {y} ∩ closure U := preimage_singleton_inter_eq_inter_closure hU_open hy
  have hcl_comp : IsCompact (closure U) := hU_bdd.isCompact_closure
  have hCompactSpace : CompactSpace (closure U) := isCompact_iff_compactSpace.mp hcl_comp
  let f_res : closure U → EuclideanSpace ℝ (Fin d) := fun z ↦ f z.val
  have hf_res_cont : Continuous f_res := hf.comp_continuous continuous_subtypeVal fun z ↦ z.property
  have hpre_comp : IsCompact (f_res ⁻¹' {y}) := (isClosed_singleton.preimage hf_res_cont).isCompact
  have hS_comp : IsCompact S := by
    have himg : Subtype.val '' (f_res ⁻¹' {y}) = f ⁻¹' {y} ∩ closure U := by
      ext x; simp [f_res, and_comm]
    rw [hS_eq, ← himg]
    exact hpre_comp.image continuous_subtypeVal
  have hiso : ∀ x : S, ∃ r > 0, ∀ z ∈ Metric.ball x.val r, z ∈ S → z = x.val := by
    rintro ⟨x, hx⟩
    obtain ⟨r₀, hr₀_pos, hr₀⟩ := exists_pos_forall_mem_Ioo_brouwerDegree_ball_eq_sign_det
      (hU_open.mem_nhds hx.2) (hf.mono subset_closure) hx.1 (hderiv x hx) (hdet x hx)
    refine ⟨r₀ / 2, half_pos hr₀_pos, fun z hz hzS ↦ ?_⟩
    by_contra hzx
    exact (hr₀ (r₀ / 2) ⟨half_pos hr₀_pos, half_lt_self hr₀_pos⟩).2.1 z
      ⟨ball_subset_closedBall hz, hzx⟩ hzS.1
  choose η hη_pos hη_iso using hiso
  obtain ⟨t, ht⟩ := hS_comp.elim_finite_subcover (fun x : S ↦ Metric.ball x.val (η x))
    (fun _ ↦ isOpen_ball) (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hη_pos ⟨z, hz⟩)⟩)
  refine (t.image Subtype.val).finite_toSet.subset fun z hz ↦ ?_
  rcases mem_iUnion₂.mp (ht hz) with ⟨x, hxt, hzx⟩
  rw [Finset.coe_image, mem_image]
  exact ⟨x, hxt, (hη_iso x z hzx hz).symm⟩

private lemma exists_uniform_disjoint_radius {E : Type*} [MetricSpace E] (F : Finset E)
    (r₀ : E → ℝ) (hr₀ : ∀ x ∈ F, 0 < r₀ x) :
    ∃ η > 0, (∀ x ∈ F, η ∈ Set.Ioo 0 (r₀ x)) ∧
      (F : Set E).PairwiseDisjoint (fun x ↦ Metric.ball x η) := by
  classical
  let P : Finset (E × E) := (F ×ˢ F).filter fun p ↦ p.1 ≠ p.2
  let radii : Finset ℝ :=
    insert 1 (F.image (fun x ↦ r₀ x / 2) ∪ P.image (fun p ↦ dist p.1 p.2 / 3))
  let η : ℝ := radii.min' (Finset.insert_nonempty 1 _)
  have hη_pos : 0 < η := by
    have hmem : η ∈ radii := Finset.min'_mem radii (Finset.insert_nonempty 1 _)
    simp only [radii, Finset.mem_insert, Finset.mem_union, Finset.mem_image, P,
      Finset.mem_filter, Finset.mem_product] at hmem
    rcases hmem with hη1 | (⟨x, hxF, hηx⟩ | ⟨⟨x₁, x₂⟩, ⟨_, hne⟩, hηd⟩)
    · rw [hη1]; exact zero_lt_one
    · rw [← hηx]; exact half_pos (hr₀ x hxF)
    · rw [← hηd]; exact div_pos (dist_pos.mpr hne) (by norm_num)
  refine ⟨η, hη_pos, fun x hxF ↦ ⟨hη_pos, lt_of_le_of_lt (Finset.min'_le radii (r₀ x / 2) ?_)
    (half_lt_self (hr₀ x hxF))⟩, fun x₁ hx₁ x₂ hx₂ hne ↦ ?_⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hxF))
  · have hmemP : (x₁, x₂) ∈ P :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx₁, hx₂⟩, hne⟩
    have hle : η ≤ dist x₁ x₂ / 3 := Finset.min'_le radii (dist x₁ x₂ / 3)
      (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hmemP)))
    have hd_pos : 0 < dist x₁ x₂ := dist_pos.mpr hne
    exact ball_disjoint_ball (by linarith)

/-- **Regular-value Jacobian-sign sum formula**: for a bounded open set
`U ⊆ EuclideanSpace ℝ (Fin d)`, `ContinuousOn f (closure U)`, and `y ∉ f '' frontier U`, if every
`x ∈ f ⁻¹' {y} ∩ U` has Fréchet derivative `L x` with `LinearMap.det (L x) ≠ 0`, then
`f ⁻¹' {y} ∩ U` is finite and `brouwerDegree f U y` equals the sum of
`SignType.sign (LinearMap.det (L x))` over `f ⁻¹' {y} ∩ U`. -/
theorem brouwerDegree_eq_sum_sign_det_of_regular {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U : Set (EuclideanSpace ℝ (Fin d))} {y : EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hf : ContinuousOn f (closure U)) (hy : y ∉ f '' frontier U)
    (hderiv : ∀ x ∈ f ⁻¹' {y} ∩ U, HasFDerivAt f (L x) x)
    (hdet : ∀ x ∈ f ⁻¹' {y} ∩ U, LinearMap.det
      (L x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ≠ 0) :
    ∃ hS : (f ⁻¹' {y} ∩ U).Finite, brouwerDegree f U y =
      ∑ x ∈ hS.toFinset, (SignType.sign (LinearMap.det
        (L x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) : ℤ) := by
  have hS : (f ⁻¹' {y} ∩ U).Finite :=
    finite_preimage_singleton_inter_of_regular hU_open hU_bdd hf hy hderiv hdet
  refine ⟨hS, ?_⟩
  have hloc : ∀ x : EuclideanSpace ℝ (Fin d), ∃ r₀ > 0, x ∈ hS.toFinset →
      ∀ r ∈ Set.Ioo 0 r₀, Metric.closedBall x r ⊆ U ∧
        brouwerDegree f (Metric.ball x r) y =
          (SignType.sign (LinearMap.det
            (L x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) : ℤ) := by
    intro x
    by_cases hx : x ∈ hS.toFinset
    · have hxS : x ∈ f ⁻¹' {y} ∩ U := hS.mem_toFinset.mp hx
      obtain ⟨r₀, hr₀_pos, hr₀⟩ := exists_pos_forall_mem_Ioo_brouwerDegree_ball_eq_sign_det
        (hU_open.mem_nhds hxS.2) (hf.mono subset_closure) hxS.1 (hderiv x hxS) (hdet x hxS)
      exact ⟨r₀, hr₀_pos, fun _ r hr ↦ ⟨(hr₀ r hr).1, (hr₀ r hr).2.2⟩⟩
    · exact ⟨1, zero_lt_one, fun hx' ↦ False.elim (hx hx')⟩
  choose r₀ hr₀_pos hr₀_spec using hloc
  obtain ⟨η, hη_pos, hη_lt_r₀, hdisj⟩ :=
    exists_uniform_disjoint_radius hS.toFinset r₀ (fun x _ ↦ hr₀_pos x)
  have h_notMem : y ∉ f '' (closure U \ ⋃ x ∈ hS.toFinset, Metric.ball x η) := by
    rintro ⟨z, ⟨hz_cl, hz_not⟩, hfz⟩
    have hzS : z ∈ f ⁻¹' {y} ∩ U := by
      rw [preimage_singleton_inter_eq_inter_closure hU_open hy]
      exact ⟨hfz, hz_cl⟩
    exact hz_not (mem_biUnion (hS.mem_toFinset.mpr hzS) (mem_ball_self hη_pos))
  rw [brouwerDegree_eq_sum_of_pairwiseDisjoint hS.toFinset (fun x ↦ Metric.ball x η) hU_open
    hU_bdd hf (fun _ _ ↦ isOpen_ball)
    (fun x hx ↦ ball_subset_closedBall.trans (hr₀_spec x hx η (hη_lt_r₀ x hx)).1) hdisj h_notMem]
  exact Finset.sum_congr rfl fun x hx ↦ (hr₀_spec x hx η (hη_lt_r₀ x hx)).2

/-- `finsum` formulation of `brouwerDegree_eq_sum_sign_det_of_regular`. -/
theorem brouwerDegree_eq_finsum_sign_det_of_regular {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U : Set (EuclideanSpace ℝ (Fin d))} {y : EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hf : ContinuousOn f (closure U)) (hy : y ∉ f '' frontier U)
    (hderiv : ∀ x ∈ f ⁻¹' {y} ∩ U, HasFDerivAt f (L x) x)
    (hdet : ∀ x ∈ f ⁻¹' {y} ∩ U, LinearMap.det
      (L x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ≠ 0) :
    brouwerDegree f U y = ∑ᶠ x ∈ f ⁻¹' {y} ∩ U,
      (SignType.sign (LinearMap.det
        (L x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) : ℤ) := by
  obtain ⟨hS, hsum⟩ := brouwerDegree_eq_sum_sign_det_of_regular hU_open hU_bdd hf hy hderiv hdet
  rwa [finsum_mem_eq_finite_toFinset_sum _ hS]

end RegularValueSignSum

section PoincareHopfClosedBall

private lemma even_sum_sub_card_of_eq_one_or_neg_one {α : Type*} (s : Finset α) (g : α → ℤ)
    (hg : ∀ x ∈ s, g x = 1 ∨ g x = -1) : Even ((∑ x ∈ s, g x) - (s.card : ℤ)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    have hga : Even (g a - 1) := by
      rcases hg a (Finset.mem_insert_self a s) with h1 | h2
      · rw [h1]; simp
      · rw [h2]; exact ⟨-1, by ring⟩
    have hs : Even ((∑ x ∈ s, g x) - (s.card : ℤ)) :=
      ih fun x hx ↦ hg x (Finset.mem_insert_of_mem hx)
    convert hga.add hs using 1
    ring

private lemma odd_card_of_odd_sum_of_eq_one_or_neg_one {α : Type*} {s : Finset α} {g : α → ℤ}
    (hg : ∀ x ∈ s, g x = 1 ∨ g x = -1) (hodd : Odd (∑ x ∈ s, g x)) : Odd s.card := by
  have hev := even_sum_sub_card_of_eq_one_or_neg_one s g hg
  have hcard_int : Odd (s.card : ℤ) := by
    have heq : (s.card : ℤ) = (∑ x ∈ s, g x) - ((∑ x ∈ s, g x) - (s.card : ℤ)) := by ring
    rw [heq]
    exact hodd.sub_even hev
  rcases hcard_int with ⟨k, hk⟩
  exact ⟨k.toNat, by omega⟩

private lemma sign_coe_eq_one_or_neg_one_of_ne_zero {r : ℝ} (hr : r ≠ 0) :
    (SignType.sign r : ℤ) = 1 ∨ (SignType.sign r : ℤ) = -1 := by
  rcases lt_or_gt_of_ne hr with hneg | hpos
  · right; rw [sign_neg hneg]; rfl
  · left; rw [sign_pos hpos]; rfl

private lemma odd_neg_one_pow_int (d : ℕ) : Odd ((-1 : ℤ) ^ d) := by
  rcases Nat.even_or_odd d with heven | hodd
  · rw [heven.neg_one_pow]; exact odd_one
  · rw [hodd.neg_one_pow]; exact ⟨-1, by ring⟩

/-- Any vector field `f` continuous on `Metric.closedBall c R ⊆ EuclideanSpace ℝ (Fin d)` (`0 < R`)
that points strictly inward on `Metric.sphere c R` (`inner ℝ (f x) (x - c) < 0`) has Brouwer degree
`(-1 : ℤ) ^ d` at `0` on `Metric.ball c R`. -/
theorem brouwerDegree_ball_of_inward {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (Metric.closedBall c R))
    (hinw : ∀ x ∈ Metric.sphere c R, inner ℝ (f x) (x - c) < 0) :
    brouwerDegree f (Metric.ball c R) 0 = (-1 : ℤ) ^ d := by
  have hadm : AdmissibleLinearHomotopy (fun z ↦ -(z - c)) f (Metric.ball c R) 0 := by
    rw [admissibleLinearHomotopy_iff]
    refine ⟨isOpen_ball, isBounded_ball, by fun_prop,
      hf.mono closure_ball_subset_closedBall, fun t ⟨ht0, ht1⟩ x hx_fr hEq ↦ ?_⟩
    have hx_sph : x ∈ Metric.sphere c R := frontier_ball_subset_sphere hx_fr
    have hnorm : ‖x - c‖ = R := by simpa [dist_eq_norm] using hx_sph
    have hinner := congrArg (fun v ↦ inner ℝ v (x - c)) hEq
    simp only [inner_add_left, real_inner_smul_left, inner_neg_left, real_inner_self_eq_norm_sq,
      hnorm, inner_zero_left] at hinner
    have hfx : inner ℝ (f x) (x - c) < 0 := hinw x hx_sph
    have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · linarith
    · have h1 : (1 - t) * -(R ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1) (neg_nonpos.mpr hR2.le)
      have h2 : t * inner ℝ (f x) (x - c) < 0 := mul_neg_of_pos_of_neg ht_pos hfx
      linarith
  rw [hadm.brouwerDegree_eq, brouwerDegree_neg_sub_ball c hR]

private lemma zero_notMem_image_frontier_ball_of_inward {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {c : EuclideanSpace ℝ (Fin d)}
    {R : ℝ} (hinw : ∀ x ∈ Metric.sphere c R, inner ℝ (f x) (x - c) < 0) :
    (0 : EuclideanSpace ℝ (Fin d)) ∉ f '' frontier (Metric.ball c R) := by
  rintro ⟨x, hx_fr, hfx⟩
  have hlt := hinw x (frontier_ball_subset_sphere hx_fr)
  rw [hfx, inner_zero_left] at hlt
  exact lt_irrefl 0 hlt

/-- Topological zero existence on an inward-pointing Euclidean ball: if `0 < R`,
`ContinuousOn f (Metric.closedBall c R)`, and `inner ℝ (f x) (x - c) < 0` on `Metric.sphere c R`,
then `f` vanishes at some interior point `x ∈ Metric.ball c R`. -/
theorem exists_zero_ball_of_inward {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (Metric.closedBall c R))
    (hinw : ∀ x ∈ Metric.sphere c R, inner ℝ (f x) (x - c) < 0) :
    ∃ x ∈ Metric.ball c R, f x = 0 := by
  refine exists_mem_and_eq_of_brouwerDegree_ne_zero isOpen_ball isBounded_ball
    (hf.mono closure_ball_subset_closedBall) (zero_notMem_image_frontier_ball_of_inward hinw) ?_
  rw [brouwerDegree_ball_of_inward hR hf hinw]; exact pow_ne_zero d (by decide)

/-- **Poincaré–Hopf Jacobian-sign sum on inward-pointing closed Euclidean balls**: if `0 < R`,
`ContinuousOn f (Metric.closedBall c R)`, `inner ℝ (f x) (x - c) < 0` for every
`x ∈ Metric.sphere c R`, and every zero `x ∈ Metric.closedBall c R` of `f` has Fréchet derivative
`L x` with `LinearMap.det (L x) ≠ 0`, then `{x ∈ Metric.closedBall c R | f x = 0}` is finite and
the sum of `SignType.sign (LinearMap.det (L x))` over it equals `(-1 : ℤ) ^ d`. -/
theorem poincareHopf_closedBall_of_inward {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {c : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (Metric.closedBall c R))
    (hinw : ∀ x ∈ Metric.sphere c R, inner ℝ (f x) (x - c) < 0)
    (hderiv : ∀ x ∈ Metric.closedBall c R, f x = 0 → HasFDerivAt f (L x) x)
    (hdet : ∀ x ∈ Metric.closedBall c R, f x = 0 → LinearMap.det
      (L x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ≠ 0) :
    ∃ hS : {x ∈ Metric.closedBall c R | f x = 0}.Finite,
      ∑ x ∈ hS.toFinset, (SignType.sign (LinearMap.det
        (L x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) : ℤ) =
        (-1 : ℤ) ^ d := by
  have hset_eq : {x ∈ Metric.closedBall c R | f x = 0} = f ⁻¹' {0} ∩ Metric.ball c R := by
    ext x
    refine ⟨fun ⟨hx_cl, hfx⟩ ↦ ⟨hfx, ?_⟩, fun ⟨hfx, hx_b⟩ ↦ ⟨ball_subset_closedBall hx_b, hfx⟩⟩
    rcases lt_or_eq_of_le (mem_closedBall.mp hx_cl) with hlt | heq
    · exact mem_ball.mpr hlt
    · exfalso; have hlt := hinw x (mem_sphere.mpr heq)
      rw [hfx, inner_zero_left] at hlt; exact lt_irrefl 0 hlt
  obtain ⟨hS₀, hsum₀⟩ := brouwerDegree_eq_sum_sign_det_of_regular isOpen_ball isBounded_ball
    (hf.mono closure_ball_subset_closedBall) (zero_notMem_image_frontier_ball_of_inward hinw)
    (fun x hx ↦ hderiv x (ball_subset_closedBall hx.2) hx.1)
    (fun x hx ↦ hdet x (ball_subset_closedBall hx.2) hx.1)
  have hS : {x ∈ Metric.closedBall c R | f x = 0}.Finite := hset_eq ▸ hS₀
  refine ⟨hS, ?_⟩
  have hfin_eq : hS.toFinset = hS₀.toFinset := by
    ext x; rw [hS.mem_toFinset, hS₀.mem_toFinset, hset_eq]
  rw [hfin_eq, ← hsum₀, brouwerDegree_ball_of_inward hR hf hinw]

/-- Parity and nonemptiness of regular zeros on an inward-pointing closed Euclidean ball: the zero
set `{x ∈ Metric.closedBall c R | f x = 0}` has odd `Set.ncard` and is nonempty. -/
theorem odd_ncard_zeros_closedBall_of_inward {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {c : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (Metric.closedBall c R))
    (hinw : ∀ x ∈ Metric.sphere c R, inner ℝ (f x) (x - c) < 0)
    (hderiv : ∀ x ∈ Metric.closedBall c R, f x = 0 → HasFDerivAt f (L x) x)
    (hdet : ∀ x ∈ Metric.closedBall c R, f x = 0 → LinearMap.det
      (L x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ≠ 0) :
    Odd {x ∈ Metric.closedBall c R | f x = 0}.ncard ∧
      ∃ x ∈ Metric.closedBall c R, f x = 0 := by
  obtain ⟨hS, hsum⟩ := poincareHopf_closedBall_of_inward hR hf hinw hderiv hdet
  have hodd_card : Odd hS.toFinset.card := by
    refine odd_card_of_odd_sum_of_eq_one_or_neg_one (fun x hx ↦ ?_)
      (hsum.symm ▸ odd_neg_one_pow_int d)
    have hxS := hS.mem_toFinset.mp hx
    exact sign_coe_eq_one_or_neg_one_of_ne_zero (hdet x hxS.1 hxS.2)
  rw [Set.ncard_eq_toFinset_card _ hS]
  obtain ⟨x, hx⟩ := exists_zero_ball_of_inward hR hf hinw
  exact ⟨hodd_card, x, ball_subset_closedBall hx.1, hx.2⟩

end PoincareHopfClosedBall

section PoincareHopfBox

private lemma isOpen_isBounded_closure_univ_pi_Ioo {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) :
    IsOpen (Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) ∧
    Bornology.IsBounded (Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) ∧
    closure (Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) =
      Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i) := by
  refine ⟨isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo,
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).isBounded.subset
      (Set.pi_mono fun _ _ ↦ Ioo_subset_Icc_self), ?_⟩
  rw [closure_pi_set]
  exact Set.pi_congr rfl fun i _ ↦ closure_Ioo (hab i).ne

private lemma exists_eq_endpoint_of_mem_box_diff_open {d : ℕ} {a b : Fin d → ℝ} {x : Fin d → ℝ}
    (hxX : x ∈ Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i))
    (hxU : x ∉ Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) :
    ∃ i : Fin d, x i = a i ∨ x i = b i := by
  classical
  simp only [mem_univ_pi, mem_Ioo, not_forall] at hxU
  rcases hxU with ⟨i, hi⟩
  have hx_i := hxX i trivial
  rcases lt_or_eq_of_le hx_i.1 with hlt_a | heq_a
  · refine ⟨i, Or.inr ?_⟩
    rcases lt_or_eq_of_le hx_i.2 with hlt_b | heq_b
    · exact False.elim (hi ⟨hlt_a, hlt_b⟩)
    · exact heq_b
  · exact ⟨i, Or.inl heq_a.symm⟩

private lemma brouwerDegree_conj_openBox_of_inward {d : ℕ} {a b : Fin d → ℝ}
    {f : (Fin d → ℝ) → (Fin d → ℝ)} (hab : ∀ i, a i < b i)
    (hf : ContinuousOn f (Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)))
    (hinw : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Icc (a i) (b i)), ∀ i,
      (x i = a i → 0 < f x i) ∧ (x i = b i → f x i < 0)) :
    let e := EuclideanSpace.equiv (Fin d) ℝ
    let U := Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)
    brouwerDegree (e.symm ∘ f ∘ e) (e ⁻¹' U) 0 = (-1 : ℤ) ^ d := by
  intro e U
  obtain ⟨hU_open, hU_bdd, hcl_U⟩ := isOpen_isBounded_closure_univ_pi_Ioo hab
  let m : Fin d → ℝ := fun i ↦ (a i + b i) / 2
  have hmU : m ∈ U := fun i _ ↦ by
    dsimp only [m]
    exact ⟨by linarith [hab i], by linarith [hab i]⟩
  let mE : EuclideanSpace ℝ (Fin d) := e.symm m
  have hUE_open : IsOpen (e ⁻¹' U) := hU_open.preimage e.continuous
  have hUE_bdd : Bornology.IsBounded (e ⁻¹' U) :=
    e.antilipschitzWith.isBounded_preimage hU_bdd
  have hfE_cont : ContinuousOn (e.symm ∘ f ∘ e) (closure (e ⁻¹' U)) :=
    PaperLib.Dynamics.continuousOn_conj_of_continuousLinearEquiv e (hcl_U.symm ▸ hf)
  have hadm : AdmissibleLinearHomotopy (fun z ↦ -(z - mE)) (e.symm ∘ f ∘ e) (e ⁻¹' U) 0 := by
    rw [admissibleLinearHomotopy_iff]
    refine ⟨hUE_open, hUE_bdd, by fun_prop, hfE_cont, fun t ⟨ht0, ht1⟩ z hz_fr hEq ↦ ?_⟩
    have hfr : frontier (e ⁻¹' U) = e ⁻¹' frontier U := (e.toHomeomorph.preimage_frontier U).symm
    rw [hfr] at hz_fr
    have hez_X : e z ∈ Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i) := hcl_U ▸ hz_fr.1
    have hez_not_U : e z ∉ U := by
      have hnot := hz_fr.2
      rwa [hU_open.interior_eq] at hnot
    obtain ⟨i, hi_eq | hi_eq⟩ := exists_eq_endpoint_of_mem_box_diff_open hez_X hez_not_U
    · have hcoord := congrFun (congrArg e hEq) i
      simp only [map_add, map_smul, map_neg, map_sub, map_zero,
        ContinuousLinearEquiv.apply_symm_apply, Function.comp_apply, Pi.add_apply, Pi.smul_apply,
        Pi.neg_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply, mE, m] at hcoord
      have hfi : 0 < f (e z) i := (hinw (e z) hez_X i).1 hi_eq
      have hmi : 0 < -(a i - (a i + b i) / 2) := by linarith [hab i]
      rw [hi_eq] at hcoord
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · linarith
      · have h1 : 0 ≤ (1 - t) * -(a i - (a i + b i) / 2) :=
          mul_nonneg (sub_nonneg.mpr ht1) hmi.le
        have h2 : 0 < t * f (e z) i := mul_pos ht_pos hfi
        linarith
    · have hcoord := congrFun (congrArg e hEq) i
      simp only [map_add, map_smul, map_neg, map_sub, map_zero,
        ContinuousLinearEquiv.apply_symm_apply, Function.comp_apply, Pi.add_apply, Pi.smul_apply,
        Pi.neg_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply, mE, m] at hcoord
      have hfi : f (e z) i < 0 := (hinw (e z) hez_X i).2 hi_eq
      have hmi : -(b i - (a i + b i) / 2) < 0 := by linarith [hab i]
      rw [hi_eq] at hcoord
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · linarith
      · have h1 : (1 - t) * -(b i - (a i + b i) / 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1) hmi.le
        have h2 : t * f (e z) i < 0 := mul_neg_of_pos_of_neg ht_pos hfi
        linarith
  rw [hadm.brouwerDegree_eq]
  have hmE_mem : mE ∈ e ⁻¹' U := by simpa [mE] using hmU
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hUE_open mE hmE_mem
  have hexc : brouwerDegree (fun z ↦ -(z - mE)) (e ⁻¹' U) 0 =
      brouwerDegree (fun z ↦ -(z - mE)) (Metric.ball mE r) 0 := by
    refine brouwerDegree_excision hUE_open hUE_bdd (by fun_prop) isOpen_ball hr_sub ?_
    rintro ⟨z, ⟨_, hz_not⟩, hEq⟩
    have hzm : z = mE := sub_eq_zero.mp (neg_eq_zero.mp hEq)
    exact hz_not (hzm ▸ mem_ball_self hr_pos)
  rw [hexc, brouwerDegree_neg_sub_ball mE hr_pos]

private lemma mem_openBox_of_inward_zero {d : ℕ} {a b : Fin d → ℝ} {f : (Fin d → ℝ) → (Fin d → ℝ)}
    (hinw : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Icc (a i) (b i)), ∀ i,
      (x i = a i → 0 < f x i) ∧ (x i = b i → f x i < 0))
    {x : Fin d → ℝ} (hxX : x ∈ Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)) (hfx : f x = 0) :
    x ∈ Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i) := by
  by_contra hx_not_U
  obtain ⟨i, hi_eq | hi_eq⟩ := exists_eq_endpoint_of_mem_box_diff_open hxX hx_not_U
  · have hpos := (hinw x hxX i).1 hi_eq; rw [hfx, Pi.zero_apply] at hpos; exact lt_irrefl 0 hpos
  · have hneg := (hinw x hxX i).2 hi_eq; rw [hfx, Pi.zero_apply] at hneg; exact lt_irrefl 0 hneg

private lemma zero_notMem_image_frontier_conj_openBox {d : ℕ} {a b : Fin d → ℝ}
    {f : (Fin d → ℝ) → (Fin d → ℝ)} (hab : ∀ i, a i < b i)
    (hinw : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Icc (a i) (b i)), ∀ i,
      (x i = a i → 0 < f x i) ∧ (x i = b i → f x i < 0)) :
    let e := EuclideanSpace.equiv (Fin d) ℝ
    (0 : EuclideanSpace ℝ (Fin d)) ∉
      (e.symm ∘ f ∘ e) '' frontier (e ⁻¹' (Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i))) := by
  intro e; obtain ⟨hU_open, _, hcl_U⟩ := isOpen_isBounded_closure_univ_pi_Ioo hab
  have hfr : frontier (e ⁻¹' (Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i))) =
      e ⁻¹' frontier (Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) :=
    (e.toHomeomorph.preimage_frontier _).symm
  rw [hfr]; rintro ⟨z, hz_fr, hEq⟩
  have hfez : f (e z) = 0 := by simpa [Function.comp_apply] using congrArg e hEq
  have hnot : e z ∉ Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i) := hU_open.interior_eq ▸ hz_fr.2
  exact hnot (mem_openBox_of_inward_zero hinw (hcl_U ▸ hz_fr.1) hfez)

/-- Topological zero existence on a compact coordinate box: if `∀ i : Fin d, a i < b i`, `f` is
continuous on `X := Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)`, and `f` points strictly inward on
all faces of `X`, then `f` has a zero in the open box
`Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)` (and hence in `X`). -/
theorem exists_zero_box_of_inward {d : ℕ} {a b : Fin d → ℝ} {f : (Fin d → ℝ) → (Fin d → ℝ)}
    (hab : ∀ i, a i < b i)
    (hf : ContinuousOn f (Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)))
    (hinw : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Icc (a i) (b i)), ∀ i,
      (x i = a i → 0 < f x i) ∧ (x i = b i → f x i < 0)) :
    ∃ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), f x = 0 := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  obtain ⟨hU_open, hU_bdd, hcl_U⟩ := isOpen_isBounded_closure_univ_pi_Ioo hab
  obtain ⟨z, hzU, hfz⟩ := exists_mem_and_eq_of_brouwerDegree_ne_zero
    (hU_open.preimage e.continuous) (e.antilipschitzWith.isBounded_preimage hU_bdd)
    (PaperLib.Dynamics.continuousOn_conj_of_continuousLinearEquiv e (hcl_U.symm ▸ hf))
    (zero_notMem_image_frontier_conj_openBox hab hinw)
    (by rw [brouwerDegree_conj_openBox_of_inward hab hf hinw]; exact pow_ne_zero d (by decide))
  exact ⟨e z, hzU, by simpa [Function.comp_apply] using congrArg e hfz⟩

/-- **Poincaré–Hopf Jacobian-sign sum on inward-pointing compact coordinate boxes**: let
`X := Set.pi Set.univ fun i : Fin d ↦ Set.Icc (a i) (b i)` with `∀ i, a i < b i`. If `f` is
continuous on `X`, satisfies `(x i = a i → 0 < f x i) ∧ (x i = b i → f x i < 0)` for all `x ∈ X`
and `i : Fin d`, and every zero `x ∈ X` of `f` has Fréchet derivative `L x` with
`LinearMap.det (L x) ≠ 0`, then `{x ∈ X | f x = 0}` is finite and the sum of
`SignType.sign (LinearMap.det (L x))` over it equals `(-1 : ℤ) ^ d`. -/
theorem poincareHopf_box_of_inward {d : ℕ} {a b : Fin d → ℝ}
    {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {L : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    (hab : ∀ i, a i < b i)
    (hf : ContinuousOn f (Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)))
    (hinw : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Icc (a i) (b i)), ∀ i,
      (x i = a i → 0 < f x i) ∧ (x i = b i → f x i < 0))
    (hderiv : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Icc (a i) (b i)), f x = 0 →
      HasFDerivAt f (L x) x)
    (hdet : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Icc (a i) (b i)), f x = 0 →
      LinearMap.det (L x : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) ≠ 0) :
    ∃ hS : {x ∈ Set.pi Set.univ (fun i ↦ Set.Icc (a i) (b i)) | f x = 0}.Finite,
      ∑ x ∈ hS.toFinset, (SignType.sign (LinearMap.det
        (L x : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))) : ℤ) = (-1 : ℤ) ^ d := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  let U : Set (Fin d → ℝ) := Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)
  let X : Set (Fin d → ℝ) := Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)
  obtain ⟨hU_open, hU_bdd, hcl_U⟩ := isOpen_isBounded_closure_univ_pi_Ioo hab
  let fE : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := e.symm ∘ f ∘ e
  let LE : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    fun z ↦ (e.symm : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d)).comp
      ((L (e z)).comp (e : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ)))
  have hLE_det : ∀ z : EuclideanSpace ℝ (Fin d),
      LinearMap.det (LE z : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
        LinearMap.det (L (e z) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) := fun z ↦ by
    have hconj : (LE z : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
        e.symm.toLinearEquiv.toLinearMap ∘ₗ
          (L (e z) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) ∘ₗ
          e.symm.toLinearEquiv.symm.toLinearMap := by ext v; rfl
    rw [hconj, LinearMap.det_conj]
  have hderivE : ∀ z ∈ fE ⁻¹' {0} ∩ (e ⁻¹' U), HasFDerivAt fE (LE z) z := fun z ⟨hfz, hzU⟩ ↦ by
    have hfez : f (e z) = 0 := by simpa [fE, Function.comp_apply] using congrArg e hfz
    exact e.symm.hasFDerivAt.comp z
      ((hderiv (e z) (Set.pi_mono (fun _ _ ↦ Ioo_subset_Icc_self) hzU) hfez).comp z e.hasFDerivAt)
  have hdetE : ∀ z ∈ fE ⁻¹' {0} ∩ (e ⁻¹' U), LinearMap.det
      (LE z : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ≠ 0 := fun z ⟨hfz, hzU⟩ ↦ by
    rw [hLE_det z]
    exact hdet (e z) (Set.pi_mono (fun _ _ ↦ Ioo_subset_Icc_self) hzU)
      (by simpa [fE, Function.comp_apply] using congrArg e hfz)
  obtain ⟨hSE, hsumE⟩ := brouwerDegree_eq_sum_sign_det_of_regular
    (hU_open.preimage e.continuous) (e.antilipschitzWith.isBounded_preimage hU_bdd)
    (PaperLib.Dynamics.continuousOn_conj_of_continuousLinearEquiv e (hcl_U.symm ▸ hf))
    (zero_notMem_image_frontier_conj_openBox hab hinw) hderivE hdetE
  have hS_img : {x ∈ X | f x = 0} = e '' (fE ⁻¹' {0} ∩ (e ⁻¹' U)) := by
    ext x; constructor
    · rintro ⟨hxX, hfx⟩
      refine ⟨e.symm x, ⟨by simp [fE, hfx], ?_⟩, e.apply_symm_apply x⟩
      simp only [mem_preimage, ContinuousLinearEquiv.apply_symm_apply]
      exact mem_openBox_of_inward_zero hinw hxX hfx
    · rintro ⟨z, ⟨hfz, hzU⟩, rfl⟩
      exact ⟨Set.pi_mono (fun _ _ ↦ Ioo_subset_Icc_self) hzU,
        by simpa [fE, Function.comp_apply] using congrArg e hfz⟩
  have hS : {x ∈ X | f x = 0}.Finite := hS_img ▸ hSE.image e
  refine ⟨hS, ?_⟩
  have hbij : ∑ x ∈ hS.toFinset, (SignType.sign (LinearMap.det
        (L x : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))) : ℤ) =
      ∑ z ∈ hSE.toFinset, (SignType.sign (LinearMap.det
        (LE z : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) : ℤ) := by
    refine (Finset.sum_nbij (fun z ↦ e z)
      (fun z hz ↦ hS.mem_toFinset.mpr (hS_img ▸ ⟨z, hSE.mem_toFinset.mp hz, rfl⟩))
      (fun _ _ _ _ heq ↦ e.injective heq) (fun x hx ↦ ?_) (fun z _ ↦ by rw [hLE_det z])).symm
    rcases (hS_img ▸ hS.mem_toFinset.mp (Finset.mem_coe.mp hx)) with ⟨z, hz, rfl⟩
    exact ⟨z, Finset.mem_coe.mpr (hSE.mem_toFinset.mpr hz), rfl⟩
  rw [hbij, ← hsumE, brouwerDegree_conj_openBox_of_inward hab hf hinw]

/-- **Odd-dimension parity and existence on an inward-pointing compact coordinate box**: when
`Odd d`, the regular zero set `{x ∈ X | f x = 0}` on
`X := Set.pi Set.univ fun i : Fin d ↦ Set.Icc (a i) (b i)` has odd cardinality `Set.ncard` and is
nonempty. -/
theorem odd_ncard_zeros_box_of_inward {d : ℕ} {a b : Fin d → ℝ}
    {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {L : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    (hd : Odd d) (hab : ∀ i, a i < b i)
    (hf : ContinuousOn f (Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)))
    (hinw : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Icc (a i) (b i)), ∀ i,
      (x i = a i → 0 < f x i) ∧ (x i = b i → f x i < 0))
    (hderiv : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Icc (a i) (b i)), f x = 0 →
      HasFDerivAt f (L x) x)
    (hdet : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Icc (a i) (b i)), f x = 0 →
      LinearMap.det (L x : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) ≠ 0) :
    Odd {x ∈ Set.pi Set.univ (fun i ↦ Set.Icc (a i) (b i)) | f x = 0}.ncard ∧
      ∃ x ∈ Set.pi Set.univ (fun i ↦ Set.Icc (a i) (b i)), f x = 0 := by
  obtain ⟨hS, hsum⟩ := poincareHopf_box_of_inward hab hf hinw hderiv hdet
  rw [hd.neg_one_pow] at hsum
  have hodd_neg_one : Odd (-1 : ℤ) := ⟨-1, by ring⟩
  have hodd_card : Odd hS.toFinset.card := by
    refine odd_card_of_odd_sum_of_eq_one_or_neg_one (fun x hx ↦ ?_) (hsum.symm ▸ hodd_neg_one)
    have hxS := hS.mem_toFinset.mp hx
    exact sign_coe_eq_one_or_neg_one_of_ne_zero (hdet x hxS.1 hxS.2)
  rw [Set.ncard_eq_toFinset_card _ hS]
  have hne : hS.toFinset.Nonempty := Finset.card_pos.mp hodd_card.pos
  rcases hne with ⟨x, hx⟩
  have hxS := hS.mem_toFinset.mp hx
  exact ⟨hodd_card, x, hxS.1, hxS.2⟩

/-- In odd dimension `Odd d`, every inward-pointing vector field on a compact coordinate box `X`
whose zeros are all regular admits at least one zero `x ∈ X` with strictly negative Jacobian
determinant `LinearMap.det (L x) < 0`. -/
theorem exists_zero_det_lt_zero_box_of_inward {d : ℕ} {a b : Fin d → ℝ}
    {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {L : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    (hd : Odd d) (hab : ∀ i, a i < b i)
    (hf : ContinuousOn f (Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)))
    (hinw : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Icc (a i) (b i)), ∀ i,
      (x i = a i → 0 < f x i) ∧ (x i = b i → f x i < 0))
    (hderiv : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Icc (a i) (b i)), f x = 0 →
      HasFDerivAt f (L x) x)
    (hdet : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Icc (a i) (b i)), f x = 0 →
      LinearMap.det (L x : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) ≠ 0) :
    ∃ x ∈ Set.pi Set.univ (fun i ↦ Set.Icc (a i) (b i)), f x = 0 ∧
      LinearMap.det (L x : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) < 0 := by
  obtain ⟨hS, hsum⟩ := poincareHopf_box_of_inward hab hf hinw hderiv hdet
  rw [hd.neg_one_pow] at hsum
  by_contra hno
  push Not at hno
  have hnonneg : 0 ≤ ∑ x ∈ hS.toFinset, (SignType.sign (LinearMap.det
      (L x : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))) : ℤ) := by
    refine Finset.sum_nonneg fun x hx ↦ ?_
    have hxS := hS.mem_toFinset.mp hx
    have hpos : 0 < LinearMap.det (L x : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) :=
      lt_of_le_of_ne (hno x hxS.1 hxS.2) (hdet x hxS.1 hxS.2).symm
    rw [sign_pos hpos]; decide
  linarith

end PoincareHopfBox

section Witnesses

/-- Positive witness on closed Euclidean balls: the inward linear sink `x ↦ -x` on
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1` satisfies all hypotheses of
`poincareHopf_closedBall_of_inward` with unique zero `0` and Jacobian sign `(-1 : ℤ) ^ d`. -/
theorem poincareHopf_neg_id_closedBall (d : ℕ) :
    let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ -x
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
    (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, inner ℝ (f x) (x - 0) < 0) ∧
    (∀ x : EuclideanSpace ℝ (Fin d), HasFDerivAt f L x) ∧
    {x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 | f x = 0} = {0} ∧
    (SignType.sign (LinearMap.det
      (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) : ℤ) = (-1 : ℤ) ^ d := by
  intro f L
  refine ⟨fun x hx ↦ ?_, fun x ↦ (hasFDerivAt_id x).neg, ?_, ?_⟩
  · have hnorm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    simp [f, hnorm]
  · ext x; refine ⟨fun ⟨_, hfx⟩ ↦ neg_eq_zero.mp hfx, fun hx ↦ ?_⟩
    rw [mem_singleton_iff.mp hx]; exact ⟨mem_closedBall_self zero_le_one, by simp [f]⟩
  · have hsmul : (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
        (-1 : ℝ) • LinearMap.id := by ext x; simp [L]
    rw [hsmul, LinearMap.det_smul, finrank_euclideanSpace, Fintype.card_fin, LinearMap.det_id,
      mul_one, sign_neg_one_pow_int]

/-- Positive witness on compact coordinate boxes: the inward linear sink `x ↦ -x` on `[-1, 1] ^ d`
in `Fin d → ℝ` satisfies all hypotheses of `poincareHopf_box_of_inward` with unique zero `0` and
Jacobian sign `(-1 : ℤ) ^ d`. -/
theorem poincareHopf_neg_id_box (d : ℕ) :
    let X : Set (Fin d → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1
    let f : (Fin d → ℝ) → (Fin d → ℝ) := fun x ↦ -x
    let L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := -ContinuousLinearMap.id ℝ (Fin d → ℝ)
    (∀ x ∈ X, ∀ i : Fin d, (x i = -1 → 0 < f x i) ∧ (x i = 1 → f x i < 0)) ∧
    (∀ x : Fin d → ℝ, HasFDerivAt f L x) ∧
    {x ∈ X | f x = 0} = {0} ∧
    (SignType.sign (LinearMap.det (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))) : ℤ) = (-1 : ℤ) ^ d := by
  intro X f L
  refine ⟨fun _ _ _ ↦ ⟨fun h ↦ by simp [f, h], fun h ↦ by simp [f, h]⟩,
    fun x ↦ (hasFDerivAt_id x).neg, ?_, ?_⟩
  · ext x; refine ⟨fun ⟨_, hfx⟩ ↦ neg_eq_zero.mp hfx, fun hx ↦ ?_⟩
    rw [mem_singleton_iff.mp hx]; exact ⟨fun _ _ ↦ ⟨by norm_num, by norm_num⟩, by simp [f]⟩
  · have hsmul : (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) = (-1 : ℝ) • LinearMap.id := by
      ext x; simp [L]
    rw [hsmul, LinearMap.det_smul, Module.finrank_fin_fun, LinearMap.det_id, mul_one,
      sign_neg_one_pow_int]

/-- Multi-dimensional nonlinear 3-zero witness on `[-2, 2]³ ⊆ Fin 3 → ℝ`: the cubic-sink vector
field `x ↦ (x 0 - (x 0) ^ 3, -x 1, -x 2)` points strictly inward on `[-2, 2]³`, has invertible
Fréchet derivative at every zero, and has exactly `3` zeros in `[-2, 2]³` (`ncard = 3`, odd) whose
Jacobian signs `(-1) + 1 + (-1)` sum to `-1 = (-1) ^ 3`. -/
theorem poincareHopf_cubic_three_zeros_box_fin_three :
    let X : Set (Fin 3 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-2 : ℝ) 2
    let f : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x i ↦ if i = 0 then x 0 - x 0 ^ 3 else -x i
    (∀ x ∈ X, ∀ i : Fin 3, (x i = -2 → 0 < f x i) ∧ (x i = 2 → f x i < 0)) ∧
    {x ∈ X | f x = 0}.ncard = 3 ∧
    ∃ L : (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ),
      (∀ x ∈ X, f x = 0 → HasFDerivAt f (L x) x) ∧
      (∀ x ∈ X, f x = 0 → LinearMap.det (L x : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) ≠ 0) ∧
      ∃ hS : {x ∈ X | f x = 0}.Finite,
        ∑ x ∈ hS.toFinset, (SignType.sign (LinearMap.det
          (L x : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))) : ℤ) = -1 := by
  intro X f
  have hinw : ∀ x ∈ X, ∀ i : Fin 3, (x i = -2 → 0 < f x i) ∧ (x i = 2 → f x i < 0) := by
    intro x _ i; by_cases hi : i = 0
    · subst hi; exact ⟨fun h ↦ by simp only [f, ↓reduceIte, h]; norm_num,
        fun h ↦ by simp only [f, ↓reduceIte, h]; norm_num⟩
    · exact ⟨fun h ↦ by simp only [f, hi, ↓reduceIte, h]; norm_num,
        fun h ↦ by simp only [f, hi, ↓reduceIte, h]; norm_num⟩
  let zNeg : Fin 3 → ℝ := ![(-1 : ℝ), 0, 0]
  let zZero : Fin 3 → ℝ := ![0, 0, 0]
  let zPos : Fin 3 → ℝ := ![1, 0, 0]
  have hzeros_eq : {x ∈ X | f x = 0} = {zNeg, zZero, zPos} := by
    ext x; constructor
    · rintro ⟨_, hfx⟩
      have h0 : x 0 - x 0 ^ 3 = 0 := by simpa [f] using congrFun hfx 0
      have h1 : x 1 = 0 := neg_eq_zero.mp (by simpa [f] using congrFun hfx 1)
      have h2 : x 2 = 0 := neg_eq_zero.mp (by simpa [f] using congrFun hfx 2)
      have hfac : x 0 * (x 0 + 1) * (1 - x 0) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h01 | h_pos
      · rcases mul_eq_zero.mp h01 with hx0 | h_neg
        · right; left; ext i; fin_cases i <;> simp [zZero, hx0, h1, h2]
        · left; have hx0 : x 0 = -1 := by linarith
          ext i; fin_cases i <;> simp [zNeg, hx0, h1, h2]
      · right; right; have hx0 : x 0 = 1 := by linarith
        ext i; fin_cases i <;> simp [zPos, hx0, h1, h2]
    · rintro (rfl | rfl | rfl)
      · refine ⟨fun i _ ↦ by fin_cases i <;> simp [zNeg]; norm_num, ?_⟩
        ext i; fin_cases i <;> simp [f, zNeg]; norm_num
      · refine ⟨fun i _ ↦ by fin_cases i <;> simp [zZero], ?_⟩
        ext i; fin_cases i <;> simp [f, zZero]
      · refine ⟨fun i _ ↦ by fin_cases i <;> simp [zPos]; norm_num, ?_⟩
        ext i; fin_cases i <;> simp [f, zPos]
  have hne_01 : zNeg ≠ zZero := fun h ↦ by have := congrFun h 0; norm_num [zNeg, zZero] at this
  have hne_02 : zNeg ≠ zPos := fun h ↦ by have := congrFun h 0; norm_num [zNeg, zPos] at this
  have hne_12 : zZero ≠ zPos := fun h ↦ by have := congrFun h 0; norm_num [zZero, zPos] at this
  have hncard : {x ∈ X | f x = 0}.ncard = 3 := by
    rw [hzeros_eq, Set.ncard_insert_of_notMem (by simp [hne_01, hne_02]), Set.ncard_pair hne_12]
  let Pcoord : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ :=
    fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
  let L : (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := fun x ↦
    ContinuousLinearMap.pi fun i ↦ if i = 0 then (1 - 3 * x 0 ^ 2) • Pcoord 0 else -Pcoord i
  have hderiv_all : ∀ x : Fin 3 → ℝ, HasFDerivAt f (L x) x := by
    intro x; rw [hasFDerivAt_pi]; intro i
    by_cases hi : i = 0
    · subst hi; simp only [↓reduceIte]
      have hp0 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 0) (Pcoord 0) x := (Pcoord 0).hasFDerivAt
      convert hp0.sub (hp0.pow 3) using 1
      ext v; dsimp only [Pcoord]
      simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.proj_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
      ring
    · simp only [hi, ↓reduceIte]; exact (Pcoord i).hasFDerivAt.neg
  have hdet_zero : ∀ x ∈ X, f x = 0 →
      LinearMap.det (L x : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) ≠ 0 := by
    intro x hxX hfx
    have hdiag : (L x : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) =
        (Matrix.diagonal ![(1 - 3 * x 0 ^ 2), (-1 : ℝ), (-1 : ℝ)]).mulVecLin := by
      ext j k; fin_cases j <;> fin_cases k <;>
        simp [L, Pcoord, Matrix.mulVec_diagonal]
    rw [hdiag, Matrix.det_mulVecLin, Matrix.det_diagonal, Fin.prod_univ_three]
    have hx_mem : x ∈ ({zNeg, zZero, zPos} : Set (Fin 3 → ℝ)) := hzeros_eq ▸ ⟨hxX, hfx⟩
    rcases hx_mem with rfl | rfl | rfl <;> norm_num [zNeg, zZero, zPos]
  have hf_cont : Continuous f := by
    refine continuous_pi fun i ↦ ?_
    by_cases hi : i = 0
    · subst hi; simp only [f, ↓reduceIte]
      exact (continuous_apply 0).sub ((continuous_apply 0).pow 3)
    · simp only [f, hi, ↓reduceIte]; exact (continuous_apply i).neg
  obtain ⟨hS, hsum⟩ := poincareHopf_box_of_inward (fun _ ↦ by norm_num) hf_cont.continuousOn hinw
    (fun x _ _ ↦ hderiv_all x) hdet_zero
  rw [show (-1 : ℤ) ^ 3 = -1 by decide] at hsum
  exact ⟨hinw, hncard, L, fun x _ _ ↦ hderiv_all x, hdet_zero, hS, hsum⟩

/-- Negative witness on odd-dimensional closed balls: the outward identity field `id` on
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1` has regular zero `{0}` with
`det = 1`, violates the inward sphere condition, and has Jacobian sign `+1 ≠ (-1) ^ (2 * m + 1)`. -/
theorem not_inward_and_sign_det_ne_id_closedBall_odd (m : ℕ) :
    let L : EuclideanSpace ℝ (Fin (2 * m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * m + 1)) :=
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (2 * m + 1)))
    ¬ (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1,
      inner ℝ ((id : _ → _) x) (x - 0) < 0) ∧
    (SignType.sign (LinearMap.det
      (L : EuclideanSpace ℝ (Fin (2 * m + 1)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (2 * m + 1)))) : ℤ) ≠ (-1 : ℤ) ^ (2 * m + 1) := by
  intro L; refine ⟨fun hinw ↦ ?_, ?_⟩
  · let e₀ : EuclideanSpace ℝ (Fin (2 * m + 1)) := EuclideanSpace.single 0 1
    have he₀ : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1 := by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp [e₀]
    have hlt := hinw e₀ he₀
    rw [id_eq, sub_zero, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp he₀] at hlt
    norm_num at hlt
  · have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    have hdet : LinearMap.det (L : EuclideanSpace ℝ (Fin (2 * m + 1)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (2 * m + 1))) = 1 := LinearMap.det_id
    rw [hodd.neg_one_pow, hdet, sign_one]; decide

/-- Negative witness on odd-dimensional compact coordinate boxes: the outward field `id` on
`[-1, 1] ^ (2 * m + 1)` violates the inward face condition and has Jacobian sign
`+1 ≠ (-1) ^ (2 * m + 1)`. -/
theorem not_inward_and_sign_det_ne_id_box_odd (m : ℕ) :
    let X : Set (Fin (2 * m + 1) → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1
    let L : (Fin (2 * m + 1) → ℝ) →L[ℝ] (Fin (2 * m + 1) → ℝ) :=
      ContinuousLinearMap.id ℝ (Fin (2 * m + 1) → ℝ)
    ¬ (∀ x ∈ X, ∀ i : Fin (2 * m + 1),
      (x i = -1 → 0 < (id : _ → _) x i) ∧ (x i = 1 → (id : _ → _) x i < 0)) ∧
    (SignType.sign (LinearMap.det
      (L : (Fin (2 * m + 1) → ℝ) →ₗ[ℝ] (Fin (2 * m + 1) → ℝ))) : ℤ) ≠
      (-1 : ℤ) ^ (2 * m + 1) := by
  intro X L; refine ⟨fun hinw ↦ ?_, ?_⟩
  · have hmem : (fun _ : Fin (2 * m + 1) ↦ (1 : ℝ)) ∈ X := fun _ _ ↦ ⟨by norm_num, by norm_num⟩
    have hlt := (hinw _ hmem 0).2 rfl; norm_num at hlt
  · have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    have hdet : LinearMap.det (L : (Fin (2 * m + 1) → ℝ) →ₗ[ℝ] (Fin (2 * m + 1) → ℝ)) = 1 :=
      LinearMap.det_id
    rw [hodd.neg_one_pow, hdet, sign_one]; decide

/-- Sharpness of the inward face condition for `odd_ncard_zeros_box_of_inward`: on `[-1, 1] ^ d`
with `[NeZero d]`, the smooth field `x ↦ fun i ↦ x i + 3` has invertible derivative `id`
everywhere, fails the inward condition at `x i = 1`, and has empty zero set (`ncard = 0`, even). -/
theorem ncard_zeros_eq_zero_add_three_box (d : ℕ) [NeZero d] :
    let X : Set (Fin d → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1
    let f : (Fin d → ℝ) → (Fin d → ℝ) := fun x i ↦ x i + 3
    (∀ x : Fin d → ℝ, HasFDerivAt f (ContinuousLinearMap.id ℝ (Fin d → ℝ)) x) ∧
    ¬ (∀ x ∈ X, ∀ i : Fin d, (x i = -1 → 0 < f x i) ∧ (x i = 1 → f x i < 0)) ∧
    {x ∈ X | f x = 0} = ∅ ∧ ¬ Odd {x ∈ X | f x = 0}.ncard := by
  intro X f
  have hi₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  have hfun : f = fun x ↦ x + fun _ : Fin d ↦ (3 : ℝ) := rfl
  have hderiv : ∀ x : Fin d → ℝ, HasFDerivAt f (ContinuousLinearMap.id ℝ (Fin d → ℝ)) x := by
    intro x; rw [hfun]; simpa using (hasFDerivAt_id (𝕜 := ℝ) x).add_const (fun _ : Fin d ↦ (3 : ℝ))
  have hempty : {x ∈ X | f x = 0} = ∅ := by
    ext x; simp only [mem_empty_iff_false, iff_false]
    rintro ⟨hxX, hfx⟩
    have hfi := congrFun hfx hi₀; simp only [f, Pi.zero_apply] at hfi
    linarith [(hxX hi₀ trivial).1]
  refine ⟨hderiv, fun hinw ↦ ?_, hempty, by rw [hempty, Set.ncard_empty]; exact Nat.not_odd_zero⟩
  have hmem : (fun _ : Fin d ↦ (1 : ℝ)) ∈ X := fun _ _ ↦ ⟨by norm_num, by norm_num⟩
  have hlt := (hinw _ hmem hi₀).2 rfl; simp only [f] at hlt; linarith

end Witnesses

end Dynamics
