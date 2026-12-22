module

public import PaperLib.Analysis.SeveralComplexVariables.Biholomorphism
public import TauCeti.Analysis.Complex.LeviForm.Basic
public import TauCeti.Analysis.Complex.LeviForm.Laplacian
public import TauCeti.Analysis.Complex.LeviForm.MaximumPrinciple
public import TauCeti.Analysis.Complex.LeviForm.MeanValue
public import TauCeti.Analysis.Complex.LeviForm.RealTrace
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Complex.NegLogOneSubNormSq

/-!
# Complex Hilbert Unit Ball Bounded Symmetric Domain Model

Concrete complex-analytic, Bergman–Kähler, curvature, and involutive Möbius automorphism geometry
of the complex Hilbert unit ball `Metric.ball (0 : E) 1`.

## Main declarations

* `Complex.unitBallPotential`, `Complex.unitBallGenericNorm`, `Complex.unitBallMobius`.
* `Complex.unitBall_open_bounded_convex_balanced`, `Complex.isCompact_unitBall_sublevel`,
  `Complex.contDiffOn_unitBallPotential`.
* `Complex.leviForm_unitBallPotential`, `Complex.leviForm_unitBallPotential_zero`,
  `Complex.re_leviForm_unitBallPotential_pos`,
  `Complex.re_leviForm_leviForm_unitBallPotential_zero`.
* `Complex.one_sub_norm_unitBallMobius_sq`, `Complex.unitBallMobius_unitBallMobius`,
  `Complex.isBiholomorphicOn_unitBallMobius`, `Complex.leviForm_unitBallPotential_unitBallMobius`.
-/

public section

open Filter Function Metric Set
open scoped ComplexConjugate ContDiff Topology

namespace Complex
local notation "LF" => TauCeti.leviForm
private lemma re_lf_ray_sq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {g : X → ℝ} (hg :
    ContDiffAt ℝ 2 g 0) {Φ : X → ℝ → ℝ} {c : X → ℝ} (hΦ : ∀ W, ContDiffAt ℝ 2 (Φ W) 0) (hd : ∀ W,
    HasDerivAt (Φ W) (c W) 0) (hray : ∀ W (t : ℝ), g (t • W) = Φ W (t ^ 2)) (U : X) : (LF g 0 U
    U).re = (c U + c (I • U)) / 2 := by
  have hdir (W : X) : fderiv ℝ (fderiv ℝ g) 0 W W = 2 * c W := by
    let γ : ℝ → X := fun t ↦ (0 : X) + t • W
    have hγ0 : γ 0 = 0 := by simp [γ]
    have h1 := TauCeti.iteratedDeriv_two_comp (f := g) (γ := γ) (t := 0) (hγ0 ▸ hg)
      (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
    rw [hγ0, TauCeti.deriv_const_add_smul, TauCeti.iteratedDeriv_two_const_add_smul] at h1
    simp only [Pi.zero_apply, map_zero, add_zero] at h1
    have hcomp : g ∘ γ = (Φ W) ∘ fun t : ℝ ↦ t ^ 2 := by ext t; simpa [γ] using hray W t
    have hsq_d : deriv (fun t : ℝ ↦ t ^ 2) 0 = 0 := by simp
    have hsq_d2 : iteratedDeriv 2 (fun t : ℝ ↦ t ^ 2) 0 = 2 := by simp
    have h2 := TauCeti.iteratedDeriv_two_comp (f := Φ W) (γ := fun t : ℝ ↦ t ^ 2) (t := 0)
      (by simpa using hΦ W) (contDiffAt_id.pow 2)
    rw [zero_pow two_ne_zero, hsq_d, hsq_d2, (hd W).hasFDerivAt.fderiv] at h2
    simp only [map_zero, zero_add, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h2
    linarith [h1.symm.trans (congrArg (fun k ↦ iteratedDeriv 2 k 0) hcomp |>.trans h2)]
  rw [TauCeti.re_leviForm_apply, hdir U, hdir (I • U)]; ring

private lemma ray_quotient_props (a b c e : ℝ) (z₀ z₁ : ℂ) :
    let p : ℝ → ℝ := fun s ↦ 1 - s * a + s ^ 2 * b
    let q : ℝ → ℂ := fun s ↦ z₀ - (s : ℂ) * z₁
    let Φ : ℝ → ℝ := fun s ↦ (p s)⁻¹ * (c - s * e) + s * (((p s) ^ 2)⁻¹ * ‖q s‖ ^ 2)
    ContDiffAt ℝ 2 Φ 0 ∧ HasDerivAt Φ (a * c - e + ‖z₀‖ ^ 2) 0 := by
  intro p q Φ
  have hp_cd : ContDiffAt ℝ 2 p 0 := (contDiffAt_const.sub (contDiffAt_id.mul contDiffAt_const)).add
    ((contDiffAt_id.pow 2).mul contDiffAt_const)
  have hq_cd : ContDiffAt ℝ 2 q 0 := contDiffAt_const.sub (ofRealCLM.contDiff.contDiffAt.mul
    contDiffAt_const)
  have hp_d : HasDerivAt p (-a) 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).mul_const a).const_sub 1).add (((hasDerivAt_id (0 : ℝ)).pow
      2).mul_const b) using 1
    · ext s; simp only [p, Pi.add_apply, Pi.pow_apply, id_eq]
    · simp
  refine ⟨((hp_cd.inv (by simp [p])).mul (contDiffAt_const.sub (contDiffAt_id.mul
    contDiffAt_const))).add (contDiffAt_id.mul (((hp_cd.pow 2).inv (by simp [p])).mul (hq_cd.norm_sq
    ℂ))), ?_⟩
  convert ((hp_d.inv (by simp [p])).mul (((hasDerivAt_id (0 : ℝ)).mul_const e).const_sub c)).add
    ((hasDerivAt_id (0 : ℝ)).mul (((hp_d.pow 2).inv (by simp [p])).mul ((hq_cd.norm_sq
    ℂ).differentiableAt (by norm_num)).hasDerivAt)) using 1
  · ext s; simp only [Φ, Pi.add_apply, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, id_eq]
  · simp [p, q]; ring

/-! ### Part A: Complex Hilbert and Euclidean Unit Ball -/

section UnitBallPotentialDef
variable {E : Type*} [NormedAddCommGroup E]
/-- Kähler potential `-log (1 - ‖z‖ ^ 2)` of the hyperbolic Bergman metric on `Metric.ball 0 1`. -/
noncomputable def unitBallPotential (z : E) : ℝ := -Real.log (1 - ‖z‖ ^ 2)

/-- Unfolding equation for `unitBallPotential`. -/
theorem unitBallPotential_def (z : E) : unitBallPotential z = -Real.log (1 - ‖z‖ ^ 2) := by rfl
end UnitBallPotentialDef

section UnitBall
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local notation "B1" => Metric.ball (0 : E) 1
local notation "φ1" => unitBallPotential
/-- Generic norm `N(z, ξ) = 1 - ⟪ξ, z⟫_ℂ` of the complex Hilbert unit ball. -/
def unitBallGenericNorm (z ξ : E) : ℂ := 1 - inner ℂ ξ z

/-- Unfolding equation for `unitBallGenericNorm`. -/
theorem unitBallGenericNorm_def (z ξ : E) : unitBallGenericNorm z ξ = 1 - inner ℂ ξ z := by rfl

private lemma mem_slit_inner {a z : E} (ha : a ∈ B1) (hz : z ∈ B1) : 1 - inner ℂ a z ∈ slitPlane :=
    by
  rw [mem_ball_zero_iff] at ha hz
  have hmul : ‖a‖ * ‖z‖ < 1 := by nlinarith [norm_nonneg a, norm_nonneg z]
  have hre : (inner ℂ a z).re ≤ ‖a‖ * ‖z‖ := (re_le_norm _).trans (norm_inner_le_norm a z)
  exact mem_slitPlane_iff.mpr (Or.inl (by simp only [sub_re, one_re]; linarith))

private lemma ne_zero_inner {a z : E} (ha : a ∈ B1) (hz : z ∈ B1) : 1 - inner ℂ a z ≠ 0 :=
    slitPlane_ne_zero (mem_slit_inner ha hz)

/-- The open unit ball `Metric.ball (0 : E) 1` is open, bounded, convex, and balanced over `ℂ`. -/
theorem unitBall_open_bounded_convex_balanced : IsOpen (Metric.ball (0 : E) 1) ∧ Bornology.IsBounded
    (Metric.ball (0 : E) 1) ∧ Convex ℝ (Metric.ball (0 : E) 1) ∧ Balanced ℂ (Metric.ball (0 : E) 1)
    := by
  refine ⟨isOpen_ball, isBounded_ball, convex_ball (0 : E) 1, ?_⟩; rintro c hc _ ⟨z, hz, rfl⟩
  rw [mem_ball_zero_iff] at hz ⊢
  exact (norm_smul c z).trans_le (mul_le_mul_of_nonneg_right hc (norm_nonneg z)) |>.trans_lt
    (by linarith)

/-- Compactness of `{z ∈ Metric.ball (0 : E) 1 | ε ≤ 1 - ‖z‖ ^ 2}` for `0 < ε`. -/
theorem isCompact_unitBall_sublevel [FiniteDimensional ℂ E] {ε : ℝ} (hε : 0 < ε) : IsCompact {z ∈
    Metric.ball (0 : E) 1 | ε ≤ 1 - ‖z‖ ^ 2} := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have heq : {z ∈ B1 | ε ≤ 1 - ‖z‖ ^ 2} = {z : E | ε ≤ 1 - ‖z‖ ^ 2} := by
    ext z; simp only [Set.mem_ofPred_eq, mem_ball_zero_iff, and_iff_right_iff_imp]
    intro hz; by_contra hge; push Not at hge; nlinarith
  rw [heq]; refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E) 1) (isClosed_le
    continuous_const (continuous_const.sub (continuous_norm.pow 2))) fun z hz ↦ ?_
  rw [mem_closedBall_zero_iff]; have hz' : ε ≤ 1 - ‖z‖ ^ 2 := hz
  by_contra hgt; push Not at hgt; nlinarith

/-- `unitBallPotential` is `C^∞` on `Metric.ball (0 : E) 1`. -/
theorem contDiffOn_unitBallPotential : ContDiffOn ℝ ⊤ unitBallPotential (Metric.ball (0 : E) 1) :=
  fun _ hz ↦ (TauCeti.contDiffAt_neg_log_one_sub_norm_sq ℂ (g := id) contDiffAt_id
    (mem_ball_zero_iff.mp hz)).contDiffWithinAt

/-- Explicit Bergman–Levi form of `unitBallPotential` on `Metric.ball (0 : E) 1`. -/
theorem leviForm_unitBallPotential {z : E} (hz : z ∈ Metric.ball (0 : E) 1) (u v : E) :
    TauCeti.leviForm unitBallPotential z u v = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)⁻¹ * inner ℂ u v + (((1 - ‖z‖
    ^ 2) ^ 2 : ℝ) : ℂ)⁻¹ * (inner ℂ u z * inner ℂ z v) := by
  rw [show unitBallPotential = fun y : E ↦ -Real.log (1 - ‖y‖ ^ 2) from rfl,
    TauCeti.leviForm_neg_log_one_sub_norm_sq_apply (mem_ball_zero_iff.mp hz)]
  push_cast; ring

/-- At `0 : E`, the Levi form of `unitBallPotential` is `⟪u, v⟫_ℂ`. -/
@[simp] theorem leviForm_unitBallPotential_zero (u v : E) : TauCeti.leviForm unitBallPotential (0 :
    E) u v = inner ℂ u v := by
  simpa using leviForm_unitBallPotential (mem_ball_self zero_lt_one) u v

/-- Strict plurisubharmonicity of `unitBallPotential` on `Metric.ball (0 : E) 1`. -/
theorem re_leviForm_unitBallPotential_pos {z v : E} (hz : z ∈ Metric.ball (0 : E) 1) (hv : v ≠ 0) :
    0 < (TauCeti.leviForm unitBallPotential z v v).re := by
  have hz1 : 0 < 1 - ‖z‖ ^ 2 := by rw [mem_ball_zero_iff] at hz; nlinarith [norm_nonneg z]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hprod : inner ℂ v z * inner ℂ z v = ((‖inner ℂ z v‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm v z, mul_comm, mul_conj, normSq_eq_norm_sq]
  rw [leviForm_unitBallPotential hz v v, inner_self_eq_norm_sq_to_K, hprod]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← ofReal_inv, ← ofReal_mul, ← ofReal_add, ofReal_re, ←
    ofReal_pow]; positivity

/-- Fourth-order origin Levi curvature of `unitBallPotential`. -/
theorem re_leviForm_leviForm_unitBallPotential_zero (u v : E) : (TauCeti.leviForm (fun z ↦
    (TauCeti.leviForm unitBallPotential z v v).re) 0 u u).re = ‖u‖ ^ 2 * ‖v‖ ^ 2 + ‖inner ℂ u v‖ ^ 2
    := by
  set g₀ : E → ℝ := fun z ↦ (1 - ‖z‖ ^ 2)⁻¹ * ‖v‖ ^ 2 + ((1 - ‖z‖ ^ 2) ^ 2)⁻¹ * ‖innerSL ℂ v z‖ ^ 2
  have hev : (fun z ↦ (LF φ1 z v v).re) =ᶠ[𝓝 (0 : E)] g₀ := by
    filter_upwards [ball_mem_nhds (0 : E) zero_lt_one] with z hz
    have hprod : inner ℂ v z * inner ℂ z v = ((‖inner ℂ v z‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_conj_symm z v, mul_conj, normSq_eq_norm_sq]
    rw [leviForm_unitBallPotential hz v v, inner_self_eq_norm_sq_to_K, hprod]
    simp only [RCLike.ofReal_eq_complex_ofReal, ← ofReal_inv, ← ofReal_mul, ← ofReal_add, ofReal_re,
      ← ofReal_pow, g₀, innerSL_apply_apply]
  have hf_n : ContDiffAt ℝ 2 (fun z : E ↦ ‖z‖ ^ 2) 0 := (contDiff_norm_sq ℂ).contDiffAt
  have hg₀_cd : ContDiffAt ℝ 2 g₀ 0 := (((contDiffAt_const.sub hf_n).inv (by simp)).mul
    contDiffAt_const).add ((((contDiffAt_const.sub hf_n).pow 2).inv (by simp)).mul ((((innerSL ℂ
    v).contDiff.restrict_scalars ℝ).norm_sq ℂ).contDiffAt))
  set Φ : E → ℝ → ℝ := fun w s ↦ (1 - s * ‖w‖ ^ 2)⁻¹ * ‖v‖ ^ 2 + s * (((1 - s * ‖w‖ ^ 2) ^ 2)⁻¹ *
    ‖inner ℂ v w‖ ^ 2)
  have hΦ_p (w : E) : ContDiffAt ℝ 2 (Φ w) 0 ∧ HasDerivAt (Φ w) (‖w‖ ^ 2 * ‖v‖ ^ 2 + ‖inner ℂ v w‖ ^
    2) 0 := by simpa [Φ] using ray_quotient_props (‖w‖ ^ 2) 0 (‖v‖ ^ 2) 0 (inner ℂ v w) 0
  have hray (w : E) (t : ℝ) : g₀ (t • w) = Φ w (t ^ 2) := by
    rw [← coe_smul t w]
    simp only [g₀, Φ, innerSL_apply_apply, inner_smul_right, norm_smul, norm_mul, norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]; ring
  rw [TauCeti.leviForm_congr_of_eventuallyEq hev, re_lf_ray_sq hg₀_cd (fun w ↦ (hΦ_p w).1) (fun w ↦
    (hΦ_p w).2)
    hray]
  simp only [norm_smul, norm_I, one_mul, inner_smul_right, norm_mul, norm_inner_symm]; ring

/-- Rudin's involutive Möbius transformation `Φ_a : E → E` on a complex inner product space. -/
noncomputable def unitBallMobius (a z : E) : E :=
  @ite E (a = 0) (Classical.propDecidable (a = 0)) (-z)
    ((1 - inner ℂ a z)⁻¹ • (a - (inner ℂ a z / (‖a‖ ^ 2 : ℂ)) • a -
      (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) • (z - (inner ℂ a z / (‖a‖ ^ 2 : ℂ)) • a)))

/-- Unfolding equation for `unitBallMobius`. -/
theorem unitBallMobius_def (a z : E) :
    unitBallMobius a z =
      @ite E (a = 0) (Classical.propDecidable (a = 0)) (-z)
        ((1 - inner ℂ a z)⁻¹ • (a - (inner ℂ a z / (‖a‖ ^ 2 : ℂ)) • a -
          (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) • (z - (inner ℂ a z / (‖a‖ ^ 2 : ℂ)) • a))) := by rfl

/-- Explicit formula for `unitBallMobius a z` when `a ≠ 0`. -/
theorem unitBallMobius_of_ne_zero {a : E} (ha : a ≠ 0) (z : E) : unitBallMobius a z = (1 - inner ℂ a
    z)⁻¹ • (a - (inner ℂ a z / (‖a‖ ^ 2 : ℂ)) • a - (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) • (z - (inner ℂ a
    z / (‖a‖ ^ 2 : ℂ)) • a)) := by
  simp [unitBallMobius_def, ha]

@[simp] theorem unitBallMobius_zero_left (z : E) : unitBallMobius (0 : E) z = -z := by
  simp [unitBallMobius_def]

@[simp] theorem unitBallMobius_zero_right (a : E) : unitBallMobius a 0 = a := by
  by_cases ha : a = 0; · subst ha; simp
  · simp [unitBallMobius_of_ne_zero ha]

@[simp] theorem unitBallMobius_self (a : E) : unitBallMobius a a = 0 := by
  by_cases ha : a = 0; · subst ha; simp
  · have hna : (‖a‖ ^ 2 : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
    rw [unitBallMobius_of_ne_zero ha, inner_self_eq_norm_sq_to_K]; simp [div_self hna]

private lemma orth_proj_decomp {a : E} (ha0 : a ≠ 0) (z : E) :
    let Pz := (inner ℂ a z / (‖a‖ ^ 2 : ℂ)) • a
    inner ℂ a (z - Pz) = 0 ∧ ‖z - Pz‖ ^ 2 = ‖z‖ ^ 2 - ‖inner ℂ a z‖ ^ 2 / ‖a‖ ^ 2 := by
  intro Pz
  have haC_ne : (‖a‖ ^ 2 : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr ha0)
  have horth : inner ℂ a (z - Pz) = 0 := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp [div_mul_cancel₀ _ haC_ne]
  have hPQ : inner ℂ Pz (z - Pz) = 0 := by rw [inner_smul_left, horth, mul_zero]
  have hpyth : ‖z‖ ^ 2 = ‖Pz‖ ^ 2 + ‖z - Pz‖ ^ 2 := by
    conv_lhs => rw [show z = Pz + (z - Pz) by abel, @norm_add_sq ℂ, hPQ]; simp
  have hPz : ‖Pz‖ ^ 2 = ‖inner ℂ a z‖ ^ 2 / ‖a‖ ^ 2 := by
    dsimp only [Pz]; rw [norm_smul, norm_div, norm_pow, norm_real, Real.norm_of_nonneg (norm_nonneg
      a), mul_pow, div_pow]; field_simp
  exact ⟨horth, by linarith⟩

/-- Fundamental Bergman–Möbius norm identity on `Metric.ball (0 : E) 1`. -/
theorem one_sub_norm_unitBallMobius_sq {a z : E} (ha : a ∈ Metric.ball (0 : E) 1) (hz : z ∈
    Metric.ball (0 : E) 1) : 1 - ‖unitBallMobius a z‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 -
    inner ℂ a z‖ ^ 2 := by
  by_cases ha0 : a = 0; · subst ha0; simp
  have hdp : 0 < ‖1 - inner ℂ a z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (ne_zero_inner ha hz))
  rw [mem_ball_zero_iff] at ha; have ha_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha0)
  have hs_nn : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  obtain ⟨horth_aQ, hQz_norm⟩ := orth_proj_decomp ha0 z
  set c := inner ℂ a z; set Pz := (c / (‖a‖ ^ 2 : ℂ)) • a; set Qz := z - Pz
  set s := Real.sqrt (1 - ‖a‖ ^ 2)
  have horth_num : inner ℂ (a - Pz) ((s : ℂ) • Qz) = 0 := by
    rw [inner_sub_left, inner_smul_right, inner_smul_right, inner_smul_left, horth_aQ]; simp
  have haPz_norm : ‖a - Pz‖ ^ 2 = ‖a‖ ^ 2 - 2 * c.re + ‖c‖ ^ 2 / ‖a‖ ^ 2 := by
    have haC_ne : (‖a‖ ^ 2 : ℂ) ≠ 0 := by exact_mod_cast ha_pos.ne'
    rw [show a - Pz = ((((‖a‖ ^ 2 : ℝ) : ℂ) - c) / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a by
      dsimp only [Pz]; push_cast; rw [sub_div, div_self haC_ne, sub_smul, one_smul],
      norm_smul, norm_div, norm_real, Real.norm_of_nonneg ha_pos.le, mul_pow, div_pow,
      show ‖((‖a‖ ^ 2 : ℝ) : ℂ) - c‖ ^ 2 = (‖a‖ ^ 2) ^ 2 - 2 * ‖a‖ ^ 2 * c.re + ‖c‖ ^ 2 by
        rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq c]
        simp only [normSq_apply, sub_re, ofReal_re, sub_im, ofReal_im, zero_sub]; ring]
    field_simp
  have hnum : ‖a - Pz - (s : ℂ) • Qz‖ ^ 2 = ‖a‖ ^ 2 - 2 * c.re + (1 - ‖a‖ ^ 2) * ‖z‖ ^ 2 + ‖c‖ ^ 2
    := by
    rw [@norm_sub_sq ℂ, horth_num, norm_smul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt hs_nn, haPz_norm, hQz_norm]; simp; field_simp; ring
  have hden_sq : ‖1 - c‖ ^ 2 = 1 - 2 * c.re + ‖c‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq c]
    simp only [normSq_apply, sub_re, one_re, sub_im, one_im, zero_sub]; ring
  rw [unitBallMobius_of_ne_zero ha0]
  change 1 - ‖(1 - c)⁻¹ • (a - Pz - (s : ℂ) • Qz)‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - c‖ ^ 2
  rw [norm_smul, norm_inv, mul_pow, inv_pow, hnum, eq_div_iff hdp.ne', sub_mul, one_mul, mul_assoc,
    mul_comm _ (‖1 - c‖ ^ 2), ← mul_assoc, inv_mul_cancel₀ hdp.ne', one_mul, hden_sq]
  ring

/-- `unitBallMobius a` maps `Metric.ball (0 : E) 1` into itself for `a ∈ Metric.ball (0 : E) 1`. -/
theorem mapsTo_unitBallMobius {a : E} (ha : a ∈ Metric.ball (0 : E) 1) : MapsTo (unitBallMobius a)
    (Metric.ball (0 : E) 1) (Metric.ball (0 : E) 1) := by
  intro z hz
  have ha1 : 0 < 1 - ‖a‖ ^ 2 := by rw [mem_ball_zero_iff] at ha; nlinarith [norm_nonneg a]
  have hz1 : 0 < 1 - ‖z‖ ^ 2 := by rw [mem_ball_zero_iff] at hz; nlinarith [norm_nonneg z]
  have hden : 0 < ‖1 - inner ℂ a z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (ne_zero_inner ha hz))
  have hpos : 0 < 1 - ‖unitBallMobius a z‖ ^ 2 := by
    rw [one_sub_norm_unitBallMobius_sq ha hz]; positivity
  rw [mem_ball_zero_iff]; by_contra hge; push Not at hge; nlinarith

/-- For `a, z ∈ Metric.ball (0 : E) 1`, `unitBallMobius a` is `C^n` over `ℂ` at `z`. -/
theorem contDiffAt_unitBallMobius {a z : E} (ha : a ∈ Metric.ball (0 : E) 1) (hz : z ∈ Metric.ball
    (0 : E) 1) {n : WithTop ℕ∞} : ContDiffAt ℂ n (unitBallMobius a) z := by
  by_cases ha0 : a = 0
  · subst ha0
    rw [show unitBallMobius (0 : E) = fun w : E ↦ -w from funext unitBallMobius_zero_left]
    exact contDiff_neg.contDiffAt
  rw [show unitBallMobius a = fun w ↦ (1 - innerSL ℂ a w)⁻¹ • (a - (innerSL ℂ a w / (‖a‖ ^ 2 : ℂ)) •
    a -
        (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) • (w - (innerSL ℂ a w / (‖a‖ ^ 2 : ℂ)) • a)) by
    ext w; simp [unitBallMobius_of_ne_zero ha0]]
  have hL : ContDiffAt ℂ n (innerSL ℂ a) z := (innerSL ℂ a).contDiff.contDiffAt
  have hP := (hL.div_const (‖a‖ ^ 2 : ℂ)).smul (contDiffAt_const (c := a))
  exact ((contDiffAt_const.sub hL).inv (ne_zero_inner ha hz)).smul ((contDiffAt_const.sub hP).sub
    (contDiffAt_const.smul (contDiffAt_id.sub hP)))

/-- For `a ∈ Metric.ball (0 : E) 1`, `unitBallMobius a` is holomorphic on `Metric.ball 0 1`. -/
theorem differentiableOn_unitBallMobius {a : E} (ha : a ∈ Metric.ball (0 : E) 1) : DifferentiableOn
    ℂ (unitBallMobius a) (Metric.ball (0 : E) 1) := fun _ hz ↦ ((contDiffAt_unitBallMobius ha hz (n
    := 1)).differentiableAt one_ne_zero).differentiableWithinAt

/-- Involution law `unitBallMobius a (unitBallMobius a z) = z` for `a, z ∈ Metric.ball 0 1`. -/
@[simp] theorem unitBallMobius_unitBallMobius {a z : E} (ha : a ∈ Metric.ball (0 : E) 1) (hz : z ∈
    Metric.ball (0 : E) 1) : unitBallMobius a (unitBallMobius a z) = z := by
  by_cases ha0 : a = 0
  · subst ha0; simp
  have hden_ne : 1 - inner ℂ a z ≠ 0 := ne_zero_inner ha hz
  rw [mem_ball_zero_iff] at ha; have ha_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha0)
  have hs_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  let s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
  have hs_ne : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs_pos).ne'
  let a2 : ℂ := ((‖a‖ ^ 2 : ℝ) : ℂ); have ha2_ne : a2 ≠ 0 := ofReal_ne_zero.mpr ha_pos.ne'
  have ha2_cast : (‖a‖ : ℂ) ^ 2 = a2 := (ofReal_pow ‖a‖ 2).symm
  have hs_sq : (s : ℂ) ^ 2 = 1 - a2 := by
    dsimp only [s, a2]; rw [← ofReal_pow, Real.sq_sqrt hs_pos.le, ofReal_sub, ofReal_one]
  have haa : inner ℂ a a = a2 := (inner_self_eq_norm_sq_to_K a).trans ha2_cast
  let c : ℂ := inner ℂ a z; let Pz : E := (c / a2) • a; let Qz : E := z - Pz
  have hc1 : 1 - c ≠ 0 := hden_ne
  have horth_aQ : inner ℂ a Qz = 0 := by have h := (orth_proj_decomp ha0 z).1; rwa [ha2_cast] at h
  set w : E := unitBallMobius a z
  have hw_eq : w = (1 - c)⁻¹ • (a - Pz - (s : ℂ) • Qz) := by
    dsimp only [w, s, Pz, Qz, c]; rw [unitBallMobius_of_ne_zero ha0, ha2_cast]
  have haw : inner ℂ a w = (a2 - c) / (1 - c) := by
    simp only [hw_eq, Pz, inner_smul_right, inner_sub_right, horth_aQ, haa, mul_zero, sub_zero,
      div_mul_cancel₀ c ha2_ne, inv_mul_eq_div]
  have h1_sub_aw : 1 - inner ℂ a w = (s : ℂ) ^ 2 / (1 - c) := by
    rw [haw, one_sub_div hden_ne, hs_sq]; ring
  have hPw : (inner ℂ a w / a2) • a = a - ((s : ℂ) ^ 2 / (1 - c)) • Pz := by
    rw [show inner ℂ a w / a2 = 1 - ((s : ℂ) ^ 2 / (1 - c)) * (c / a2) by
      rw [haw, hs_sq]; field_simp [hc1, ha2_ne]; ring, sub_smul, one_smul, ← smul_smul]
  have hQw : w - (inner ℂ a w / a2) • a = (-(s : ℂ) / (1 - c)) • Qz := by
    have hcol : (1 - c)⁻¹ • (a - Pz) - (inner ℂ a w / a2) • a = 0 := by
      rw [show a - Pz = (1 - c / a2) • a by dsimp only [Pz]; rw [sub_smul, one_smul],
        smul_smul, ← sub_smul, show (1 - c)⁻¹ * (1 - c / a2) - inner ℂ a w / a2 = 0 by
          rw [haw]; field_simp [hc1, ha2_ne]; ring, zero_smul]
    calc w - (inner ℂ a w / a2) • a
        = ((1 - c)⁻¹ • (a - Pz) - (inner ℂ a w / a2) • a) - ((s : ℂ) / (1 - c)) • Qz := by
            rw [hw_eq, smul_sub, smul_smul, inv_mul_eq_div]; abel
      _ = (-(s : ℂ) / (1 - c)) • Qz := by rw [hcol, zero_sub, neg_div, neg_smul]
  change unitBallMobius a w = z
  rw [unitBallMobius_of_ne_zero ha0, ha2_cast, h1_sub_aw, hQw, hPw, sub_sub_cancel,
    smul_smul (s : ℂ), show (s : ℂ) * (-(s : ℂ) / (1 - c)) = -((s : ℂ) ^ 2 / (1 - c)) by ring,
    neg_smul, sub_neg_eq_add, ← smul_add, smul_smul, show Pz + Qz = z by simp [Qz],
    inv_mul_cancel₀ (div_ne_zero (pow_ne_zero 2 hs_ne) hden_ne), one_smul]

/-- For every `a ∈ Metric.ball (0 : E) 1`, `unitBallMobius a` is a biholomorphic automorphism. -/
theorem isBiholomorphicOn_unitBallMobius {a : E} (ha : a ∈ Metric.ball (0 : E) 1) :
    IsBiholomorphicOn (unitBallMobius a) (Metric.ball (0 : E) 1) (Metric.ball (0 : E) 1) :=
    IsBiholomorphicOn.of_inv (differentiableOn_unitBallMobius ha) (differentiableOn_unitBallMobius
    ha) (mapsTo_unitBallMobius ha) (mapsTo_unitBallMobius ha) (fun _ hz ↦
    unitBallMobius_unitBallMobius ha hz) (fun _ hz ↦ unitBallMobius_unitBallMobius ha hz)

/-- Kähler–Bergman metric invariance under Rudin's Möbius automorphisms on `Metric.ball 0 1`. -/
theorem leviForm_unitBallPotential_unitBallMobius {a z : E} (ha : a ∈ Metric.ball (0 : E) 1) (hz : z
    ∈ Metric.ball (0 : E) 1) (u v : E) : TauCeti.leviForm unitBallPotential (unitBallMobius a z)
    (fderiv ℂ (unitBallMobius a) z u) (fderiv ℂ (unitBallMobius a) z v) = TauCeti.leviForm
    unitBallPotential z u v := by
  have hpot_cd : ContDiffAt ℝ 2 φ1 (unitBallMobius a z) := (contDiffOn_unitBallPotential.contDiffAt
    (isOpen_ball.mem_nhds (mapsTo_unitBallMobius ha hz))).of_le (by simp)
  rw [← TauCeti.leviForm_comp_apply hpot_cd (contDiffAt_unitBallMobius ha hz) u v]
  set g : E → ℂ := fun y ↦ -(Real.log (1 - ‖a‖ ^ 2) : ℂ) + 2 * Complex.log (1 - innerSL ℂ a y)
  have hg_cd : ContDiffAt ℂ 2 g z := contDiffAt_const.add (contDiffAt_const.mul ((contDiffAt_log
    (mem_slit_inner ha hz)).comp z (contDiffAt_const.sub (innerSL ℂ a).contDiff.contDiffAt)))
  have hev : φ1 ∘ unitBallMobius a =ᶠ[𝓝 z] φ1 + fun y ↦ (g y).re := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    have ha_pos : 0 < 1 - ‖a‖ ^ 2 := by rw [mem_ball_zero_iff] at ha; nlinarith [norm_nonneg a]
    have hy_pos : 0 < 1 - ‖y‖ ^ 2 := by rw [mem_ball_zero_iff] at hy; nlinarith [norm_nonneg y]
    have hden_pos : 0 < ‖1 - inner ℂ a y‖ := norm_pos_iff.mpr (ne_zero_inner ha hy)
    simp only [Function.comp_apply, Pi.add_def, unitBallPotential_def,
      one_sub_norm_unitBallMobius_sq ha hy, g]
    rw [Real.log_div (mul_pos ha_pos hy_pos).ne' (pow_ne_zero 2 hden_pos.ne'), Real.log_mul
      ha_pos.ne' hy_pos.ne', Real.log_pow]; simp [log_re]; ring
  have hgre : ContDiffAt ℝ 2 (fun y ↦ (g y).re) z := reCLM.contDiff.contDiffAt.comp z
    (hg_cd.restrict_scalars ℝ)
  rw [TauCeti.leviForm_congr_of_eventuallyEq hev, TauCeti.leviForm_add
    ((contDiffOn_unitBallPotential.contDiffAt
    (isOpen_ball.mem_nhds hz)).of_le (by simp)) hgre, TauCeti.leviForm_re_eq_zero hg_cd]; simp

end UnitBall
end Complex
end
