module

public import PaperLib.Geometry.SymplecticFloer.CotangentRabinowitz

import PaperLib.Geometry.Symplectic.RabinowitzChord.ChordGalerkin
import PaperLib.Geometry.Symplectic.RabinowitzChord.FiberwiseGauge
import PaperLib.Geometry.Symplectic.RabinowitzChord.ModCoriolisHam
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lagrangian Rabinowitz Floer Existence for Planar Magnetic Perturbations

This module proves unconditionally under standard Lean axioms the non-emptiness of positive-action
critical points $\mathrm{Crit}^+(\mathcal{A}^{H_0 - h}_{q_0, q_1})$ of the Lagrangian Rabinowitz
action functional for compactly supported magnetic perturbations $h \in \mathcal{H}$ on
$T^*\mathbb{R}^2$ when $q_0 \neq q_1$, extracts the positive-time Reeb chord corollary, and
provides witnesses (constant perturbations, non-constant compactly supported perturbations in
$\mathcal{H}$, explicit rotating-frame chord existence for constant $h \equiv c > 0$ with
$q_0 \neq q_1$, and sharpness counterexamples at $q_0 = q_1 = 0$ and $h \equiv 0$).

## Main declarations

* `RabinowitzFloer.exists_posCrit_planarCoriolis_sub_of_ne`: unconditional proof of
  $(\mathrm{Crit}^+(\mathcal{A}^{H_0 - h}_{q_0, q_1})).\mathrm{Nonempty}$ for $h \in \mathcal{H}$
  and $q_0 \neq q_1$ (Cieliebak–Frauenfelder–Miranda–Wiśniewska, *Ergodic Theory Dynam. Systems* 46
  (2026), no. 8, 1877–1935, Theorem 1.2) via radial Coriolis cutoff, fiberwise Minkowski gauge
  smoothing, Fourier–Galerkin minimax chords, and the maximum principle.
* `RabinowitzFloer.exists_posTime_reebChord_planarCoriolis_sub_of_ne`: corollary extracting a
  positive-time Reeb chord $(v, \eta)$ with $\eta > 0$ for $H_0 - h = 0$.
* `RabinowitzFloer.const_mem_planarMagneticPerturbations`,
  `RabinowitzFloer.exists_nonconst_mem_planarMagneticPerturbations`: inhabitants of $\mathcal{H}$.
* `RabinowitzFloer.exists_posCrit_planarCoriolis_sub_const_of_ne`: direct rotating-frame proof that
  $\mathrm{Crit}^+(\mathcal{A}^{H_0 - c}_{q_0, q_1}) \neq \emptyset$ for every constant $c > 0$
  and $q_0 \neq q_1$.
* `RabinowitzFloer.cotangentRabinowitzPosCrit_planarCoriolis_sub_const_self_zero`,
  `RabinowitzFloer.cotangentRabinowitzPosCrit_planarCoriolis_zero_eq_empty`: sharpness
  counterexamples showing $\mathrm{Crit}^+$ can be empty when $q_0 = q_1$ (even for
  $h \equiv c > 0$) or when $h \equiv 0$ (violating $h > 0$).

## References

* Jagna Wiśniewska, *Two-boost problem for the Newtonian potential at the infinity*,
  arXiv:2512.13373 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval

namespace RabinowitzFloer

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "T*E₂" => E₂ × StrongDual ℝ E₂

/-! ### 1. Lagrangian Rabinowitz Positive-Action Chords -/

section ExistenceTheorem

private lemma integral_planarCoriolis_sub_action_pos
    {h : T*E₂ → ℝ} (hh : h ∈ planarMagneticPerturbations) (v : CotangentW12Path E₂) :
    0 < ∫ t in (0 : ℝ)..1,
      (1 / 2 * ‖(v t).2‖ ^ 2 + h (v t) -
        fderiv ℝ h (v t) (TauCeti.cotangentLiouvilleField (v t))) := by
  obtain ⟨hh_cd, _, _, hh_liouv⟩ := (mem_planarMagneticPerturbations_iff h).mp hh
  have hle1 : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤)
  let g : ℝ → ℝ := fun t ↦
    1 / 2 * ‖(v t).2‖ ^ 2 + h (v t) -
      fderiv ℝ h (v t) (TauCeti.cotangentLiouvilleField (v t))
  have hg_cont : Continuous g := by
    have hnorm : Continuous (fun t ↦ ‖(v t).2‖ ^ 2) := by
      have heq : (fun t ↦ ‖(v t).2‖ ^ 2) =
          fun t ↦ ⟪planarMomVec (v t).2, planarMomVec (v t).2⟫_ℝ := by
        ext t
        rw [← norm_planarMomVec, real_inner_self_eq_norm_sq]
      rw [heq]
      have hm : Continuous (fun t ↦ planarMomVec (v t).2) :=
        (contDiff_planarMomVec (n := 0)).continuous.comp v.continuous.snd
      exact hm.inner hm
    have hh_cont : Continuous (fun t ↦ h (v t)) :=
      (hh_cd.of_le hle1).continuous.comp v.continuous
    have hfd_cont : Continuous (fun t ↦ fderiv ℝ h (v t)) :=
      ((hh_cd.of_le hle1).continuous_fderiv one_ne_zero).comp v.continuous
    have hliouv_cont : Continuous (fun t ↦ TauCeti.cotangentLiouvilleField (v t)) := by
      have heq : (fun t ↦ TauCeti.cotangentLiouvilleField (v t)) =
          fun t ↦ ((0 : E₂), (v t).2) := by
        ext t <;> simp [TauCeti.cotangentLiouvilleField_apply]
      rw [heq]
      exact continuous_const.prodMk v.continuous.snd
    exact ((continuous_const.mul hnorm).add hh_cont).sub (hfd_cont.clm_apply hliouv_cont)
  have hg_pos : ∀ t : ℝ, 0 < g t := fun t ↦ by
    have h1 : 0 ≤ 1 / 2 * ‖(v t).2‖ ^ 2 := by positivity
    have h2 : 0 < h (v t) - fderiv ℝ h (v t) (TauCeti.cotangentLiouvilleField (v t)) :=
      hh_liouv (v t)
    dsimp only [g]
    linarith
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun t ↦ (hg_pos t).le) (hg_cont.intervalIntegrable 0 1)]
  refine ⟨zero_lt_one, ?_⟩
  have hsupp : Function.support g = univ := Set.eq_univ_iff_forall.mpr fun t ↦ (hg_pos t).ne'
  rw [hsupp, univ_inter, Real.volume_Ioc]
  norm_num

/-- **Cieliebak–Frauenfelder–Miranda–Wiśniewska existence theorem for positive-action critical
points.** For every smooth perturbation $h \in \mathcal{H}$ (`planarMagneticPerturbations`) and
every pair of distinct basepoints $q_0 \neq q_1$ in $\mathbb{R}^2$, the Rabinowitz action
functional $\mathcal{A}^{H_0 - h}_{q_0, q_1}$ admits at least one positive-action critical point
$(v, \eta) \in \mathrm{Crit}^+(\mathcal{A}^{H_0 - h}_{q_0, q_1})$.

Reference: K. Cieliebak, U. Frauenfelder, E. Miranda, and J. Wiśniewska, *The two-boost problem and
Lagrangian Rabinowitz Floer homology*, Ergodic Theory Dynam. Systems 46 (2026), no. 8, 1877–1935,
Theorem 1.2 (`DOI: 10.1017/etds.2026.10281`). -/
theorem exists_posCrit_planarCoriolis_sub_of_ne
    {h : EuclideanSpace ℝ (Fin 2) × StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) → ℝ}
    (hh : h ∈ planarMagneticPerturbations)
    {q₀ q₁ : EuclideanSpace ℝ (Fin 2)} (hq : q₀ ≠ q₁) :
    (cotangentRabinowitzPosCrit (fun x ↦ planarCoriolisHam x - h x) 0 q₀ q₁).Nonempty := by
  obtain ⟨R₁, cInf, _, _, _, _, hR₁, hcInf, _, _, _, _, hconst₁, _, _, _⟩ :=
    exists_const_outside_ball_of_mem_planarMagneticPerturbations hh
  set R₀ : ℝ := max R₁ (max ‖q₀‖ ‖q₁‖ + 1)
  have hR₀ : 0 < R₀ := lt_of_lt_of_le hR₁ (le_max_left _ _)
  have hq₀ : ‖q₀‖ < R₀ := lt_of_lt_of_le (by linarith [le_max_left ‖q₀‖ ‖q₁‖]) (le_max_right _ _)
  have hq₁ : ‖q₁‖ < R₀ := lt_of_lt_of_le (by linarith [le_max_right ‖q₀‖ ‖q₁‖]) (le_max_right _ _)
  have hconst : ∀ x : T*E₂, R₀ < ‖x.1‖ → h x = cInf ∧ fderiv ℝ h x = 0 := fun x hx ↦
    hconst₁ x (lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hx (norm_fst_le x)))
  obtain ⟨hG_cd, cLo, cHi, C₀, C₁, C₂, hcLo, hcHi, hC₀, _, hC₂,
    _, hG_up, hG_lo, hG_eu, hG_dp, hG_dq⟩ :=
    PaperLib.RabinowitzFloer.exists_quadraticFiberBounds_smoothedGaugeHamEuclid hh hR₀
  obtain ⟨q, p, hq_cont, hp_cont, hq0, hq1, hq_deriv, hp_deriv⟩ :=
    exists_hamiltonianChord_of_quadraticFiberBounds hG_cd hcLo hcHi hC₀ hC₂
      hG_up hG_lo hG_eu hG_dp hG_dq hq
  obtain ⟨v, η, hη_pos, hv_mod⟩ :=
    PaperLib.RabinowitzFloer.exists_posTime_reebChord_modCoriolis_of_smoothedGaugeChord hh hR₀ hq
      hq_cont hp_cont hq0 hq1 hq_deriv hp_deriv
  have hv : IsCotangentReebChord (fun x ↦ planarCoriolisHam x - h x) 0 q₀ q₁ v η :=
    (isCotangentReebChord_of_modPlanarCoriolisHam hh hR₀ hcInf hconst hq₀ hq₁ hη_pos.ne' hv_mod).2
  obtain ⟨hh_cd, _, _, _⟩ := (mem_planarMagneticPerturbations_iff h).mp hh
  have hle1 : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤)
  have hh_cd1 : ContDiff ℝ 1 h := hh_cd.of_le hle1
  have hcrit := isCotangentRabinowitzCrit_of_isCotangentReebChord
    (contDiff_planarCoriolisHam.sub hh_cd1) hv
  have hact := cotangentRabinowitzAction_planarCoriolis_sub_eq hh_cd1
    (x := (⟨v, hv.mem_cotangentPathSpace⟩, η)) hv
  have hact_pos : 0 < cotangentRabinowitzAction (fun x ↦ planarCoriolisHam x - h x) 0 q₀ q₁
      (⟨v, hv.mem_cotangentPathSpace⟩, η) := by
    rw [hact]
    exact mul_pos hη_pos (integral_planarCoriolis_sub_action_pos hh v)
  exact ⟨(⟨v, hv.mem_cotangentPathSpace⟩, η),
    (mem_cotangentRabinowitzPosCrit_iff _ _ _ _ _).mpr ⟨hcrit, hact_pos⟩⟩

end ExistenceTheorem

/-! ### 2. Positive-Time Reeb Chord Consequence -/

section Corollaries

/-- For every perturbation $h \in \mathcal{H}$ and distinct basepoints $q_0 \neq q_1$, there exists
a forward-time ($\eta > 0$) Hamiltonian Reeb chord $(v, \eta)$ of $(H_0 - h, 0)$ connecting
$T^*_{q_0}\mathbb{R}^2$ to $T^*_{q_1}\mathbb{R}^2$. -/
theorem exists_posTime_reebChord_planarCoriolis_sub_of_ne
    {h : EuclideanSpace ℝ (Fin 2) × StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) → ℝ}
    (hh : h ∈ planarMagneticPerturbations)
    {q₀ q₁ : EuclideanSpace ℝ (Fin 2)} (hq : q₀ ≠ q₁) :
    ∃ (v : CotangentW12Path E₂) (η : ℝ),
      0 < η ∧ IsCotangentReebChord (fun x ↦ planarCoriolisHam x - h x) 0 q₀ q₁ v η := by
  obtain ⟨⟨v, η⟩, hx⟩ := exists_posCrit_planarCoriolis_sub_of_ne hh hq
  rw [mem_cotangentRabinowitzPosCrit_iff] at hx
  obtain ⟨hh_cd, _, _, _⟩ := (mem_planarMagneticPerturbations_iff h).mp hh
  have hle1 : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤)
  have hH_cd1 : ContDiff ℝ 1 (fun x ↦ planarCoriolisHam x - h x) :=
    contDiff_planarCoriolisHam.sub (hh_cd.of_le hle1)
  have hchord := isCotangentReebChord_of_isCotangentRabinowitzCrit hH_cd1 hx.1
  have hact := cotangentRabinowitzAction_planarCoriolis_sub_eq (hh_cd.of_le hle1) hchord
  have hpos_prod : 0 < η * ∫ t in (0 : ℝ)..1,
      (1 / 2 * ‖(v.val t).2‖ ^ 2 + h (v.val t) -
        fderiv ℝ h (v.val t) (TauCeti.cotangentLiouvilleField (v.val t))) :=
    hact ▸ hx.2
  have hη : 0 < η :=
    pos_of_mul_pos_left hpos_prod (integral_planarCoriolis_sub_action_pos hh v.val).le
  exact ⟨v.val, η, hη, hchord⟩

end Corollaries

/-! ### 3. Perturbation Witnesses, Base Case, and Sharpness (under standard Lean axioms) -/

section BaseCasesAndSharpness

/-- Every positive constant function $h(x) = c$ ($c > 0$) belongs to $\mathcal{H}$. -/
theorem const_mem_planarMagneticPerturbations {c : ℝ} (hc : 0 < c) :
    (fun _ : T*E₂ ↦ c) ∈ planarMagneticPerturbations := by
  rw [mem_planarMagneticPerturbations_iff]
  have hfd : fderiv ℝ (fun _ : T*E₂ ↦ c) = 0 := by
    funext x
    exact fderiv_const_apply c
  refine ⟨contDiff_const, hfd ▸ HasCompactSupport.zero, fun _ ↦ hc, fun x ↦ ?_⟩
  simp [hfd, hc]

/-- There exists a genuinely non-constant smooth perturbation $h \in \mathcal{H}$, constructed from
$1 + \psi(1 - \|q\|^2 - \|p\|^2)$ using `Real.smoothTransition`. -/
theorem exists_nonconst_mem_planarMagneticPerturbations :
    ∃ h ∈ planarMagneticPerturbations,
      h 0 ≠ h (EuclideanSpace.single (0 : Fin 2) 1, 0) := by
  let φ : T*E₂ → ℝ := fun x ↦ 1 - ⟪x.1, x.1⟫_ℝ - ⟪planarMomVec x.2, planarMomVec x.2⟫_ℝ
  let h : T*E₂ → ℝ := fun x ↦ 1 + Real.smoothTransition (φ x)
  have hφ_eq : ∀ x : T*E₂, φ x = 1 - ‖x.1‖ ^ 2 - ‖x.2‖ ^ 2 := fun x ↦ by
    simp only [φ, real_inner_self_eq_norm_sq, norm_planarMomVec]
  have hφ_cd : ContDiff ℝ ∞ φ := by
    have hq : ContDiff ℝ ∞ (fun x : T*E₂ ↦ ⟪x.1, x.1⟫_ℝ) :=
      ContDiff.inner (𝕜 := ℝ) (contDiff_fst (E := E₂) (F := StrongDual ℝ E₂))
        (contDiff_fst (E := E₂) (F := StrongDual ℝ E₂))
    have hp : ContDiff ℝ ∞ (fun x : T*E₂ ↦ ⟪planarMomVec x.2, planarMomVec x.2⟫_ℝ) :=
      ContDiff.inner (𝕜 := ℝ)
        (contDiff_planarMomVec.comp (contDiff_snd (E := E₂) (F := StrongDual ℝ E₂)))
        (contDiff_planarMomVec.comp (contDiff_snd (E := E₂) (F := StrongDual ℝ E₂)))
    exact (contDiff_const.sub hq).sub hp
  have hh_cd : ContDiff ℝ ∞ h :=
    contDiff_const.add ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp hφ_cd)
  have hmem : h ∈ planarMagneticPerturbations := by
    rw [mem_planarMagneticPerturbations_iff]
    refine ⟨hh_cd, ?_, fun x ↦ ?_, fun x ↦ ?_⟩
    · let K : Set T*E₂ :=
        Metric.closedBall (0 : E₂) 1 ×ˢ Metric.closedBall (0 : StrongDual ℝ E₂) 1
      have hK_compact : IsCompact K :=
        (isCompact_closedBall (0 : E₂) 1).prod (isCompact_closedBall (0 : StrongDual ℝ E₂) 1)
      refine IsCompact.of_isClosed_subset hK_compact (isClosed_tsupport _)
        (closure_minimal ?_ hK_compact.isClosed)
      intro x hx_supp
      by_contra hxK
      simp only [K, Metric.mem_closedBall, dist_zero_right, mem_prod, not_and_or, not_le] at hxK
      have hev : h =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
        have hopen : IsOpen {y : T*E₂ | 1 < ‖y.1‖ ∨ 1 < ‖y.2‖} :=
          (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).union
            (isOpen_lt continuous_const (continuous_norm.comp continuous_snd))
        filter_upwards [hopen.mem_nhds hxK] with y hy
        have hle0 : φ y ≤ 0 := by
          rw [hφ_eq]
          rcases hy with hq1 | hp1
          · have : 1 ≤ ‖y.1‖ ^ 2 := by nlinarith
            linarith [sq_nonneg ‖y.2‖]
          · have : 1 ≤ ‖y.2‖ ^ 2 := by nlinarith
            linarith [sq_nonneg ‖y.1‖]
        simp [h, Real.smoothTransition.zero_of_nonpos hle0]
      exact hx_supp (hev.fderiv_eq.trans (fderiv_const_apply (1 : ℝ)))
    · have hnn : 0 ≤ Real.smoothTransition (φ x) := Real.smoothTransition.nonneg _
      dsimp only [h]
      linarith
    · have hline : HasDerivAt (fun s : ℝ ↦ φ (x + s • TauCeti.cotangentLiouvilleField x))
          (-2 * ‖x.2‖ ^ 2) 0 := by
        have heq_line : (fun s : ℝ ↦ φ (x + s • TauCeti.cotangentLiouvilleField x)) =
            fun s : ℝ ↦ 1 - ‖x.1‖ ^ 2 - (1 + s) * (1 + s) * ‖x.2‖ ^ 2 := by
          ext s
          rw [hφ_eq, TauCeti.cotangentLiouvilleField_apply]
          simp only [Prod.smul_fst, Prod.smul_snd, smul_zero, Prod.fst_add, add_zero,
            Prod.snd_add]
          rw [show x.2 + s • x.2 = (1 + s) • x.2 by module, norm_smul, mul_pow,
            Real.norm_eq_abs, sq_abs]
          ring
        rw [heq_line]
        have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
        have hfull := (hasDerivAt_const (0 : ℝ) (1 - ‖x.1‖ ^ 2)).sub
          ((h1.mul h1).mul_const (‖x.2‖ ^ 2))
        exact hfull.congr_deriv (by ring)
      have hst_diff : DifferentiableAt ℝ Real.smoothTransition
          (φ (x + (0 : ℝ) • TauCeti.cotangentLiouvilleField x)) := by
        simpa using ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable
          one_ne_zero (φ x))
      have hcomp_st : HasDerivAt
          (fun s : ℝ ↦ 1 + Real.smoothTransition (φ (x + s • TauCeti.cotangentLiouvilleField x)))
          (deriv Real.smoothTransition (φ x) * (-2 * ‖x.2‖ ^ 2)) 0 := by
        have h1 := ((hst_diff.hasDerivAt).comp 0 hline).const_add (1 : ℝ)
        refine h1.congr_deriv ?_
        simp
      have hh_diff : DifferentiableAt ℝ h (x + (0 : ℝ) • TauCeti.cotangentLiouvilleField x) := by
        have hle1' : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) :=
          WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤)
        simpa using (hh_cd.of_le hle1').differentiable one_ne_zero x
      have hline_x : HasDerivAt (fun s : ℝ ↦ x + s • TauCeti.cotangentLiouvilleField x)
          (TauCeti.cotangentLiouvilleField x) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (TauCeti.cotangentLiouvilleField x)).const_add x
      have hcomp_h := hh_diff.hasFDerivAt.comp_hasDerivAt 0 hline_x
      have hfd_val : fderiv ℝ h x (TauCeti.cotangentLiouvilleField x) =
          deriv Real.smoothTransition (φ x) * (-2 * ‖x.2‖ ^ 2) := by
        simpa using hcomp_h.unique hcomp_st
      have hd_nonneg : 0 ≤ deriv Real.smoothTransition (φ x) :=
        Real.smoothTransition.monotone.deriv_nonneg
      have hprod_nonpos : deriv Real.smoothTransition (φ x) * (-2 * ‖x.2‖ ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hd_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
      have hnn : 0 ≤ Real.smoothTransition (φ x) := Real.smoothTransition.nonneg _
      dsimp only [h]
      linarith
  refine ⟨h, hmem, ?_⟩
  have hpm0 : planarMomVec (0 : StrongDual ℝ E₂) = 0 := by
    rw [planarMomVec_def]
    simp
  have h0 : φ 0 = 1 := by simp [φ, hpm0]
  have h1 : φ (EuclideanSpace.single (0 : Fin 2) 1, 0) = 0 := by
    rw [hφ_eq]
    simp
  simp only [h, h0, h1, Real.smoothTransition.one, Real.smoothTransition.zero]
  norm_num

private noncomputable def rotPlanarCLM (θ : ℝ) : E₂ →L[ℝ] E₂ :=
  let e₀ : E₂ := EuclideanSpace.single (0 : Fin 2) 1
  let e₁ : E₂ := EuclideanSpace.single (1 : Fin 2) 1
  ((Real.cos θ • EuclideanSpace.proj (ι := Fin 2) 0 -
    Real.sin θ • EuclideanSpace.proj (ι := Fin 2) 1 : E₂ →L[ℝ] ℝ).smulRight e₀) +
  ((Real.sin θ • EuclideanSpace.proj (ι := Fin 2) 0 +
    Real.cos θ • EuclideanSpace.proj (ι := Fin 2) 1 : E₂ →L[ℝ] ℝ).smulRight e₁)

private noncomputable def jPlanarCLM : E₂ →L[ℝ] E₂ :=
  let e₀ : E₂ := EuclideanSpace.single (0 : Fin 2) 1
  let e₁ : E₂ := EuclideanSpace.single (1 : Fin 2) 1
  ((-EuclideanSpace.proj (ι := Fin 2) 1 : E₂ →L[ℝ] ℝ).smulRight e₀) +
    ((EuclideanSpace.proj (ι := Fin 2) 0 : E₂ →L[ℝ] ℝ).smulRight e₁)

private lemma jPlanarCLM_apply (q : E₂) : jPlanarCLM q = planarRotVec q := by
  ext i
  fin_cases i <;> simp [jPlanarCLM, planarRotVec_apply_zero, planarRotVec_apply_one]

private lemma rotPlanarCLM_apply_zero (θ : ℝ) (q : E₂) :
    rotPlanarCLM θ q 0 = Real.cos θ * q 0 - Real.sin θ * q 1 := by
  simp [rotPlanarCLM]

private lemma rotPlanarCLM_apply_one (θ : ℝ) (q : E₂) :
    rotPlanarCLM θ q 1 = Real.sin θ * q 0 + Real.cos θ * q 1 := by
  simp [rotPlanarCLM]

private lemma rotPlanarCLM_eq_cos_sin (θ : ℝ) (q : E₂) :
    rotPlanarCLM θ q = Real.cos θ • q + Real.sin θ • planarRotVec q := by
  ext i
  fin_cases i <;>
    simp [rotPlanarCLM_apply_zero, rotPlanarCLM_apply_one, planarRotVec_apply_zero,
      planarRotVec_apply_one] <;> ring

private lemma rotPlanarCLM_zero (q : E₂) : rotPlanarCLM 0 q = q := by
  rw [rotPlanarCLM_eq_cos_sin, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]

private lemma rotPlanarCLM_neg_self (θ : ℝ) (q : E₂) :
    rotPlanarCLM (-θ) (rotPlanarCLM θ q) = q := by
  ext i
  fin_cases i
  · change rotPlanarCLM (-θ) (rotPlanarCLM θ q) 0 = q 0
    simp only [rotPlanarCLM_apply_zero, rotPlanarCLM_apply_one, Real.cos_neg, Real.sin_neg]
    linear_combination q 0 * Real.cos_sq_add_sin_sq θ
  · change rotPlanarCLM (-θ) (rotPlanarCLM θ q) 1 = q 1
    simp only [rotPlanarCLM_apply_zero, rotPlanarCLM_apply_one, Real.cos_neg, Real.sin_neg]
    linear_combination q 1 * Real.cos_sq_add_sin_sq θ

private lemma norm_rotPlanarCLM (θ : ℝ) (q : E₂) : ‖rotPlanarCLM θ q‖ = ‖q‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, rotPlanarCLM_apply_zero, rotPlanarCLM_apply_one]
  linear_combination (q 0 ^ 2 + q 1 ^ 2) * Real.cos_sq_add_sin_sq θ

private lemma rotPlanarCLM_planarRotVec (θ : ℝ) (q : E₂) :
    rotPlanarCLM θ (planarRotVec q) = planarRotVec (rotPlanarCLM θ q) := by
  ext i
  fin_cases i <;>
    simp [rotPlanarCLM_apply_zero, rotPlanarCLM_apply_one, planarRotVec_apply_zero,
      planarRotVec_apply_one] <;> ring

private lemma planarRotVec_planarRotVec (q : E₂) : planarRotVec (planarRotVec q) = -q := by
  ext i
  fin_cases i <;> simp [planarRotVec_apply_zero, planarRotVec_apply_one]

private lemma hasDerivWithinAt_rotPlanarCLM {θ : ℝ → ℝ} {θ' : ℝ} {u : ℝ → E₂} {u' : E₂}
    {s : Set ℝ} {t : ℝ} (hθ : HasDerivWithinAt θ θ' s t) (hu : HasDerivWithinAt u u' s t) :
    HasDerivWithinAt (fun τ ↦ rotPlanarCLM (θ τ) (u τ))
      (θ' • rotPlanarCLM (θ t) (planarRotVec (u t)) + rotPlanarCLM (θ t) u') s t := by
  have heq : (fun τ ↦ rotPlanarCLM (θ τ) (u τ)) =
      fun τ ↦ Real.cos (θ τ) • u τ + Real.sin (θ τ) • jPlanarCLM (u τ) := by
    ext τ
    rw [rotPlanarCLM_eq_cos_sin, jPlanarCLM_apply]
  rw [heq]
  have hcos : HasDerivWithinAt (fun τ ↦ Real.cos (θ τ)) (-Real.sin (θ t) * θ') s t :=
    hθ.cos
  have hsin : HasDerivWithinAt (fun τ ↦ Real.sin (θ τ)) (Real.cos (θ t) * θ') s t :=
    hθ.sin
  have hJu : HasDerivWithinAt (fun τ ↦ jPlanarCLM (u τ)) (jPlanarCLM u') s t :=
    jPlanarCLM.hasFDerivAt.comp_hasDerivWithinAt t hu
  have hfull := (hcos.smul hu).add (hsin.smul hJu)
  refine hfull.congr_deriv ?_
  rw [jPlanarCLM_apply, jPlanarCLM_apply, rotPlanarCLM_eq_cos_sin, rotPlanarCLM_eq_cos_sin,
    planarRotVec_planarRotVec]
  module

private lemma cotangentHamVecField_planarCoriolisHam_sub (d : ℝ) (x : T*E₂) :
    cotangentHamVecField (fun y ↦ planarCoriolisHam y - d) x =
      (planarMomVec x.2 - planarRotVec x.1,
        -InnerProductSpace.toDual ℝ E₂ (planarRotVec (planarMomVec x.2))) := by
  apply cotangentHamVecField_eq_of_hasFDerivAt
  simpa only [neg_neg] using (hasFDerivAt_planarCoriolisHam x).sub_const d

private lemma planarCoriolis_chord_solution (d : ℝ) {c : ℝ} {q₀ q₁ : E₂}
    {v : CotangentW12Path E₂} {η : ℝ}
    (hv : IsCotangentReebChord (fun y ↦ planarCoriolisHam y - d) c q₀ q₁ v η) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      planarMomVec (v t).2 = rotPlanarCLM (-(η * t)) (planarMomVec (v 0).2) ∧
        rotPlanarCLM (η * t) (v t).1 = (v 0).1 + (η * t) • planarMomVec (v 0).2 := by
  have hH1 : ContDiff ℝ 1 (fun y : T*E₂ ↦ planarCoriolisHam y - d) :=
    contDiff_planarCoriolisHam.sub contDiff_const
  have hv_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt v (η • cotangentHamVecField (fun y ↦ planarCoriolisHam y - d) (v t))
        (Set.Icc 0 1) t :=
    fun t ht ↦ hasDerivWithinAt_of_isCotangentReebChord hH1 hv ht
  let hm : T*E₂ →L[ℝ] E₂ :=
    (InnerProductSpace.toDual ℝ E₂).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.snd ℝ E₂ (StrongDual ℝ E₂))
  let Ψ : ℝ → E₂ := fun t ↦ rotPlanarCLM (η * t) (planarMomVec (v t).2)
  have hΨ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt Ψ 0 (Set.Icc 0 1) s := by
    intro s hs
    have hθ : HasDerivWithinAt (fun τ ↦ η * τ) η (Set.Icc 0 1) s :=
      (((hasDerivAt_id s).const_mul η).congr_deriv (mul_one η)).hasDerivWithinAt
    have hp : HasDerivWithinAt (fun τ ↦ planarMomVec (v τ).2)
        (-(η • planarRotVec (planarMomVec (v s).2))) (Set.Icc 0 1) s := by
      have hp_eq : (fun τ ↦ planarMomVec (v τ).2) = fun τ ↦ hm (v τ) :=
        funext fun τ ↦ by rw [planarMomVec_def]; rfl
      rw [hp_eq]
      have hcomp := hm.hasFDerivAt.comp_hasDerivWithinAt s (hv_deriv s hs)
      refine hcomp.congr_deriv ?_
      change hm (η • cotangentHamVecField (fun y ↦ planarCoriolisHam y - d) (v s)) = _
      rw [cotangentHamVecField_planarCoriolisHam_sub, map_smul]
      simp only [hm, ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.coe_snd', map_neg,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        LinearIsometryEquiv.symm_apply_apply, smul_neg]
    have hfull := hasDerivWithinAt_rotPlanarCLM hθ hp
    refine hfull.congr_deriv ?_
    rw [map_neg, map_smul, add_neg_cancel]
  have hΨ_const : ∀ t ∈ Set.Icc (0 : ℝ) 1, Ψ t = planarMomVec (v 0).2 := fun t ht ↦ by
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Ψ) (f' := fun _ ↦ 0) (C := 0) hΨ_deriv (fun _ _ ↦ by simp)
      (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) ht
    have h0 : Ψ t = Ψ 0 := by simpa [sub_eq_zero] using hmv
    simpa [Ψ, rotPlanarCLM_zero] using h0
  let Φ : ℝ → E₂ := fun t ↦ rotPlanarCLM (η * t) (v t).1 - (η * t) • planarMomVec (v 0).2
  have hΦ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt Φ 0 (Set.Icc 0 1) s := by
    intro s hs
    have hθ : HasDerivWithinAt (fun τ ↦ η * τ) η (Set.Icc 0 1) s :=
      (((hasDerivAt_id s).const_mul η).congr_deriv (mul_one η)).hasDerivWithinAt
    have hq : HasDerivWithinAt (fun τ ↦ (v τ).1)
        (η • (planarMomVec (v s).2 - planarRotVec (v s).1)) (Set.Icc 0 1) s := by
      have hcomp :=
        (ContinuousLinearMap.fst ℝ E₂ (StrongDual ℝ E₂)).hasFDerivAt.comp_hasDerivWithinAt
          s (hv_deriv s hs)
      refine hcomp.congr_deriv ?_
      simp [cotangentHamVecField_planarCoriolisHam_sub]
    have hrot := hasDerivWithinAt_rotPlanarCLM hθ hq
    have hlin : HasDerivWithinAt (fun τ ↦ (η * τ) • planarMomVec (v 0).2)
        (η • planarMomVec (v 0).2) (Set.Icc 0 1) s := by
      simpa using hθ.smul_const (planarMomVec (v 0).2)
    have hsub := hrot.sub hlin
    refine hsub.congr_deriv ?_
    rw [map_smul, map_sub, smul_sub, add_sub_cancel, ← hΨ_const s hs]
    dsimp only [Ψ]
    exact sub_self _
  intro t ht
  refine ⟨?_, ?_⟩
  · have := congrArg (rotPlanarCLM (-(η * t))) (hΨ_const t ht)
    dsimp only [Ψ] at this
    rwa [rotPlanarCLM_neg_self] at this
  · have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Φ) (f' := fun _ ↦ 0) (C := 0) hΦ_deriv (fun _ _ ↦ by simp)
      (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) ht
    have h0 : Φ t = Φ 0 := by simpa [sub_eq_zero] using hmv
    simp only [Φ, mul_zero, rotPlanarCLM_zero, zero_smul, sub_zero] at h0
    exact sub_eq_iff_eq_add.mp h0

private lemma abs_planarAngMom_le (x : T*E₂) : |planarAngMom x| ≤ ‖x.2‖ * ‖x.1‖ := by
  have hrot : planarAngMom x = -⟪planarMomVec x.2, planarRotVec x.1⟫_ℝ := by
    simp only [planarAngMom_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, planarRotVec_apply_zero, planarRotVec_apply_one, star_trivial]
    ring
  rw [hrot, abs_neg, ← norm_planarMomVec, ← norm_planarRotVec x.1]
  exact abs_real_inner_le_norm _ _

/-- **Unmarked base case (under standard Lean axioms):** for every constant $c > 0$ and distinct
basepoints $q_0 \neq q_1$ in $\mathbb{R}^2$, $\mathrm{Crit}^+(\mathcal{A}^{H_0 - c}_{q_0, q_1})$
is nonempty, witnessed by an explicit rotating-frame Hamiltonian chord solving the energy equation
via the intermediate value theorem. -/
theorem exists_posCrit_planarCoriolis_sub_const_of_ne {c : ℝ} (hc : 0 < c)
    {q₀ q₁ : E₂} (hq : q₀ ≠ q₁) :
    (cotangentRabinowitzPosCrit (fun x ↦ planarCoriolisHam x - c) 0 q₀ q₁).Nonempty := by
  let u₀ : ℝ → E₂ := fun η ↦ η⁻¹ • (rotPlanarCLM η q₁ - q₀)
  let f : ℝ → ℝ := fun η ↦ planarCoriolisHam (q₀, InnerProductSpace.toDual ℝ E₂ (u₀ η))
  have hf_cont : ContinuousOn f (Ioi 0) := by
    have hrot_cont : Continuous (fun η : ℝ ↦ rotPlanarCLM η q₁) := by
      have heq : (fun η : ℝ ↦ rotPlanarCLM η q₁) =
          fun η ↦ Real.cos η • q₁ + Real.sin η • planarRotVec q₁ :=
        funext fun η ↦ rotPlanarCLM_eq_cos_sin η q₁
      rw [heq]
      exact (Real.continuous_cos.smul continuous_const).add
        (Real.continuous_sin.smul continuous_const)
    have hu_cont : ContinuousOn u₀ (Ioi 0) :=
      (continuousOn_inv₀.mono fun _ h ↦ ne_of_gt h).smul
        ((hrot_cont.sub continuous_const).continuousOn)
    have hpair : ContinuousOn
        (fun η : ℝ ↦ (q₀, InnerProductSpace.toDual ℝ E₂ (u₀ η))) (Ioi 0) :=
      continuousOn_const.prodMk
        ((InnerProductSpace.toDual ℝ E₂).continuous.comp_continuousOn hu_cont)
    exact (contDiff_planarCoriolisHam (n := 0)).continuous.comp_continuousOn hpair
  have hf_lb : ∀ {η : ℝ}, 0 < η → 1 / 2 * ‖u₀ η‖ ^ 2 - ‖u₀ η‖ * ‖q₀‖ ≤ f η := fun {η} _ ↦ by
    dsimp only [f]
    rw [planarCoriolisHam_def, LinearIsometryEquiv.norm_map]
    have hle := abs_planarAngMom_le (q₀, InnerProductSpace.toDual ℝ E₂ (u₀ η))
    simp only [LinearIsometryEquiv.norm_map] at hle
    linarith [(abs_le.mp hle).1]
  have hf_ub : ∀ {η : ℝ}, 0 < η → f η ≤ 1 / 2 * ‖u₀ η‖ ^ 2 + ‖u₀ η‖ * ‖q₀‖ := fun {η} _ ↦ by
    dsimp only [f]
    rw [planarCoriolisHam_def, LinearIsometryEquiv.norm_map]
    have hle := abs_planarAngMom_le (q₀, InnerProductSpace.toDual ℝ E₂ (u₀ η))
    simp only [LinearIsometryEquiv.norm_map] at hle
    linarith [(abs_le.mp hle).2]
  let d : ℝ := ‖q₁ - q₀‖
  have hd_pos : 0 < d := norm_sub_pos_iff.mpr hq.symm
  have hrot_cont0 : ContinuousAt (fun η : ℝ ↦ rotPlanarCLM η q₁) 0 := by
    have heq : (fun η : ℝ ↦ rotPlanarCLM η q₁) =
        fun η ↦ Real.cos η • q₁ + Real.sin η • planarRotVec q₁ :=
      funext fun η ↦ rotPlanarCLM_eq_cos_sin η q₁
    rw [heq]
    exact ((Real.continuous_cos.smul continuous_const).add
      (Real.continuous_sin.smul continuous_const)).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hrot_cont0 (d / 2) (half_pos hd_pos)
  let M : ℝ := max (2 * ‖q₀‖ + 2) (c + 1)
  have hM_pos : 0 < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  let η_lo : ℝ := min (δ / 2) (d / (2 * M))
  have hη_lo_pos : 0 < η_lo := lt_min (half_pos hδ_pos) (div_pos hd_pos (by positivity))
  have hf_lo : c < f η_lo := by
    have hdist0 : dist η_lo 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη_lo_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    have hrot_near : ‖rotPlanarCLM η_lo q₁ - q₁‖ < d / 2 := by
      simpa [rotPlanarCLM_zero, dist_eq_norm] using hδ hdist0
    have htri : d / 2 ≤ ‖rotPlanarCLM η_lo q₁ - q₀‖ := by
      have h1 : d ≤ ‖rotPlanarCLM η_lo q₁ - q₁‖ + ‖rotPlanarCLM η_lo q₁ - q₀‖ := by
        calc
          ‖q₁ - q₀‖ = ‖(q₁ - rotPlanarCLM η_lo q₁) + (rotPlanarCLM η_lo q₁ - q₀)‖ := by
            congr 1; abel
          _ ≤ ‖q₁ - rotPlanarCLM η_lo q₁‖ + ‖rotPlanarCLM η_lo q₁ - q₀‖ := norm_add_le _ _
          _ = ‖rotPlanarCLM η_lo q₁ - q₁‖ + ‖rotPlanarCLM η_lo q₁ - q₀‖ := by
            rw [norm_sub_rev]
      linarith
    have hu_ge : M ≤ ‖u₀ η_lo‖ := by
      have hη_le : η_lo ≤ d / (2 * M) := min_le_right _ _
      have hmul : η_lo * (2 * M) ≤ d := (le_div_iff₀ (by positivity)).mp hη_le
      have hnorm_u : ‖u₀ η_lo‖ = η_lo⁻¹ * ‖rotPlanarCLM η_lo q₁ - q₀‖ := by
        dsimp only [u₀]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hη_lo_pos.le)]
      rw [hnorm_u, ← div_eq_inv_mul, le_div_iff₀ hη_lo_pos]
      linarith
    have h1 : 1 ≤ 1 / 2 * ‖u₀ η_lo‖ - ‖q₀‖ := by
      have : 2 * ‖q₀‖ + 2 ≤ M := le_max_left _ _
      linarith
    have h2 : M * 1 ≤ ‖u₀ η_lo‖ * (1 / 2 * ‖u₀ η_lo‖ - ‖q₀‖) := by
      have : 0 ≤ ‖u₀ η_lo‖ := norm_nonneg _
      nlinarith
    have h3 : 1 / 2 * ‖u₀ η_lo‖ ^ 2 - ‖u₀ η_lo‖ * ‖q₀‖ =
        ‖u₀ η_lo‖ * (1 / 2 * ‖u₀ η_lo‖ - ‖q₀‖) := by ring
    have hMc : c < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    linarith [hf_lb hη_lo_pos]
  let K : ℝ := ‖q₁‖ + ‖q₀‖
  have hK_nonneg : 0 ≤ K := add_nonneg (norm_nonneg _) (norm_nonneg _)
  let η_hi : ℝ := max (η_lo + 1) (max K (2 * K * (1 + ‖q₀‖) / c + 1))
  have hη_lo_lt_hi : η_lo < η_hi := by
    have : η_lo < η_lo + 1 := by linarith
    exact this.trans_le (le_max_left _ _)
  have hη_hi_pos : 0 < η_hi := hη_lo_pos.trans hη_lo_lt_hi
  have hf_hi : f η_hi < c := by
    have hu_le : ‖u₀ η_hi‖ ≤ K / η_hi := by
      have hnorm_u : ‖u₀ η_hi‖ = η_hi⁻¹ * ‖rotPlanarCLM η_hi q₁ - q₀‖ := by
        dsimp only [u₀]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hη_hi_pos.le)]
      have htri : ‖rotPlanarCLM η_hi q₁ - q₀‖ ≤ K := by
        calc
          ‖rotPlanarCLM η_hi q₁ - q₀‖ ≤ ‖rotPlanarCLM η_hi q₁‖ + ‖q₀‖ := norm_sub_le _ _
          _ = K := by rw [norm_rotPlanarCLM]
      rw [hnorm_u, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right htri hη_hi_pos.le
    have hK_le_η : K ≤ η_hi := (le_max_left _ _).trans (le_max_right _ _)
    have hu_le1 : ‖u₀ η_hi‖ ≤ 1 := hu_le.trans ((div_le_one hη_hi_pos).mpr hK_le_η)
    have hden_pos : 0 < 2 * (1 + ‖q₀‖) := by positivity
    have hη_gt_bd : 2 * K * (1 + ‖q₀‖) / c < η_hi := by
      have : 2 * K * (1 + ‖q₀‖) / c < 2 * K * (1 + ‖q₀‖) / c + 1 := by linarith
      exact this.trans_le ((le_max_right _ _).trans (le_max_right _ _))
    have hu_le_c : ‖u₀ η_hi‖ ≤ c / (2 * (1 + ‖q₀‖)) := by
      refine hu_le.trans ?_
      rw [div_le_div_iff₀ hη_hi_pos hden_pos]
      have : 2 * K * (1 + ‖q₀‖) < η_hi * c := (div_lt_iff₀ hc).mp hη_gt_bd
      linarith
    have hquad : 1 / 2 * ‖u₀ η_hi‖ ^ 2 + ‖u₀ η_hi‖ * ‖q₀‖ ≤ ‖u₀ η_hi‖ * (1 + ‖q₀‖) := by
      have : 1 / 2 * ‖u₀ η_hi‖ ^ 2 ≤ ‖u₀ η_hi‖ := by nlinarith [norm_nonneg (u₀ η_hi)]
      linarith
    have hmul_c : ‖u₀ η_hi‖ * (1 + ‖q₀‖) ≤ c / 2 := by
      have := mul_le_mul_of_nonneg_right hu_le_c (by positivity : 0 ≤ 1 + ‖q₀‖)
      have hsimp : c / (2 * (1 + ‖q₀‖)) * (1 + ‖q₀‖) = c / 2 := by
        field_simp [(by positivity : 1 + ‖q₀‖ ≠ 0)]
      linarith
    linarith [hf_ub hη_hi_pos]
  obtain ⟨η, hη_mem, hf_eq⟩ := intermediate_value_Icc' hη_lo_lt_hi.le
    (hf_cont.mono fun y hy ↦ hη_lo_pos.trans_le hy.1) ⟨hf_hi.le, hf_lo.le⟩
  have hη_pos : 0 < η := hη_lo_pos.trans_le hη_mem.1
  let γ : ℝ → T*E₂ := fun t ↦
    (rotPlanarCLM (-(η * t)) ((1 - t) • q₀ + t • rotPlanarCLM η q₁),
      InnerProductSpace.toDual ℝ E₂ (rotPlanarCLM (-(η * t)) (u₀ η)))
  have hγ_cd : ContDiff ℝ 1 γ := by
    have hθ : ContDiff ℝ 1 (fun t : ℝ ↦ -(η * t)) := (contDiff_const.mul contDiff_id).neg
    have hq_lin : ContDiff ℝ 1 (fun t : ℝ ↦ (1 - t) • q₀ + t • rotPlanarCLM η q₁) :=
      ((contDiff_const.sub contDiff_id).smul contDiff_const).add (contDiff_id.smul contDiff_const)
    have hq_cd : ContDiff ℝ 1 (fun t ↦ (γ t).1) := by
      have heq : (fun t ↦ (γ t).1) = fun t ↦
          Real.cos (-(η * t)) • ((1 - t) • q₀ + t • rotPlanarCLM η q₁) +
          Real.sin (-(η * t)) • jPlanarCLM ((1 - t) • q₀ + t • rotPlanarCLM η q₁) := by
        ext t i
        change (rotPlanarCLM (-(η * t)) ((1 - t) • q₀ + t • rotPlanarCLM η q₁)) i = _
        rw [rotPlanarCLM_eq_cos_sin, jPlanarCLM_apply]
      rw [heq]
      exact ((Real.contDiff_cos.comp hθ).smul hq_lin).add
        ((Real.contDiff_sin.comp hθ).smul (jPlanarCLM.contDiff.comp hq_lin))
    have hp_cd : ContDiff ℝ 1 (fun t ↦ (γ t).2) := by
      have heq : (fun t ↦ (γ t).2) = fun t ↦
          InnerProductSpace.toDual ℝ E₂
            (Real.cos (-(η * t)) • u₀ η + Real.sin (-(η * t)) • jPlanarCLM (u₀ η)) := by
        ext t q
        change InnerProductSpace.toDual ℝ E₂ (rotPlanarCLM (-(η * t)) (u₀ η)) q = _
        rw [rotPlanarCLM_eq_cos_sin, jPlanarCLM_apply]
      rw [heq]
      exact (InnerProductSpace.toDual ℝ E₂).toContinuousLinearEquiv.contDiff.comp
        (((Real.contDiff_cos.comp hθ).smul contDiff_const).add
          ((Real.contDiff_sin.comp hθ).smul contDiff_const))
    exact hq_cd.prodMk hp_cd
  let v : CotangentW12Path E₂ := CotangentW12Path.ofSmooth γ hγ_cd
  have hγ_deriv : ∀ t : ℝ,
      HasDerivAt γ (η • cotangentHamVecField (fun x ↦ planarCoriolisHam x - c) (γ t)) t := by
    intro t
    have hθ : HasDerivWithinAt (fun τ : ℝ ↦ -(η * τ)) (-η) univ t :=
      (((hasDerivAt_id t).const_mul η).neg.congr_deriv (by ring)).hasDerivWithinAt
    have hq_lin : HasDerivWithinAt (fun τ : ℝ ↦ (1 - τ) • q₀ + τ • rotPlanarCLM η q₁)
        (rotPlanarCLM η q₁ - q₀) univ t := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ (1 - τ) • q₀) ((-1 : ℝ) • q₀) t :=
        ((hasDerivAt_id t).const_sub 1).smul_const q₀
      have h2 : HasDerivAt (fun τ : ℝ ↦ τ • rotPlanarCLM η q₁) ((1 : ℝ) • rotPlanarCLM η q₁) t :=
        (hasDerivAt_id t).smul_const (rotPlanarCLM η q₁)
      exact ((h1.add h2).congr_deriv (by simp [sub_eq_add_neg, add_comm])).hasDerivWithinAt
    have hq_d := (hasDerivWithinAt_rotPlanarCLM hθ hq_lin).hasDerivAt univ_mem
    have hp_base :=
      (hasDerivWithinAt_rotPlanarCLM hθ (hasDerivWithinAt_const t univ (u₀ η))).hasDerivAt
        univ_mem
    have hp_d := (InnerProductSpace.toDual ℝ E₂).toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt
      t hp_base
    have hprod := hq_d.prodMk hp_d
    refine hprod.congr_deriv ?_
    rw [cotangentHamVecField_planarCoriolisHam_sub, Prod.smul_mk]
    refine Prod.ext ?_ ?_
    · change (-η) • rotPlanarCLM (-(η * t)) (planarRotVec ((1 - t) • q₀ + t • rotPlanarCLM η q₁)) +
          rotPlanarCLM (-(η * t)) (rotPlanarCLM η q₁ - q₀) =
        η • (planarMomVec (γ t).2 - planarRotVec (γ t).1)
      have hu_eq : rotPlanarCLM η q₁ - q₀ = η • u₀ η := by
        dsimp only [u₀]
        rw [smul_inv_smul₀ hη_pos.ne']
      have hp_eq : planarMomVec (γ t).2 = rotPlanarCLM (-(η * t)) (u₀ η) := by
        dsimp only [γ]
        exact planarMomVec_toDual _
      have hq_eq : planarRotVec (γ t).1 =
          rotPlanarCLM (-(η * t)) (planarRotVec ((1 - t) • q₀ + t • rotPlanarCLM η q₁)) := by
        dsimp only [γ]
        exact (rotPlanarCLM_planarRotVec _ _).symm
      rw [hu_eq, map_smul, hp_eq, hq_eq, neg_smul, smul_sub]
      abel
    · change InnerProductSpace.toDual ℝ E₂
          ((-η) • rotPlanarCLM (-(η * t)) (planarRotVec (u₀ η)) + rotPlanarCLM (-(η * t)) 0) =
        η • -InnerProductSpace.toDual ℝ E₂ (planarRotVec (planarMomVec (γ t).2))
      have hp_eq : planarMomVec (γ t).2 = rotPlanarCLM (-(η * t)) (u₀ η) := by
        dsimp only [γ]
        exact planarMomVec_toDual _
      rw [map_zero, add_zero, rotPlanarCLM_planarRotVec, ← hp_eq, neg_smul, map_neg, map_smul,
        smul_neg]
  have hXcont : Continuous
      (fun t ↦ η • cotangentHamVecField (fun x ↦ planarCoriolisHam x - c) (γ t)) := by
    have hX : Continuous (cotangentHamVecField (fun x ↦ planarCoriolisHam x - c)) := by
      have heq : cotangentHamVecField (fun x ↦ planarCoriolisHam x - c) =
          fun x ↦ (planarMomVec x.2 - planarRotVec x.1,
            -InnerProductSpace.toDual ℝ E₂ (planarRotVec (planarMomVec x.2))) :=
        funext (cotangentHamVecField_planarCoriolisHam_sub c)
      rw [heq]
      have hj : Continuous planarRotVec := by
        have : planarRotVec = jPlanarCLM := (funext jPlanarCLM_apply).symm
        rw [this]
        exact jPlanarCLM.continuous
      exact ((contDiff_planarMomVec (n := 0)).continuous.comp continuous_snd |>.sub
        (hj.comp continuous_fst)).prodMk
        (((InnerProductSpace.toDual ℝ E₂).continuous.comp
          (hj.comp ((contDiff_planarMomVec (n := 0)).continuous.comp continuous_snd))).neg)
    exact (hX.comp (hγ_cd.continuous)).const_smul η
  have hweak_v : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 1, isOpen_Ioo⟩ v
      (fun t ↦ η • cotangentHamVecField (fun x ↦ planarCoriolisHam x - c) (v t)) 1 := by
    let X' : ℝ → T*E₂ := fun t ↦
      η • cotangentHamVecField (fun x ↦ planarCoriolisHam x - c) (γ t)
    have hftc : (fun t : ℝ ↦ γ t) = fun t : ℝ ↦ γ 0 + ∫ s in (0 : ℝ)..t, X' s := by
      funext t
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hγ_deriv s) (hXcont.intervalIntegrable 0 t)
      simp only [X', hi, add_sub_cancel]
    have hweak_int : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 1, isOpen_Ioo⟩
        (fun t ↦ ∫ s in (0 : ℝ)..t, X' s) X' 1 :=
      TauCeti.hasWeakLineDerivOn_intervalIntegral_left
        (hXcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self) (a := (0 : ℝ)) (b := (1 : ℝ))
    have hweak_γ : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 1, isOpen_Ioo⟩ γ X' 1 := by
      have hsum := (TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Set.Ioo 0 1, isOpen_Ioo⟩)
        (v := (1 : ℝ)) (γ 0)).add hweak_int
      refine hsum.congr_ae ?_ |>.congr_ae_deriv ?_
      · filter_upwards with t
        exact (congrFun hftc t).symm
      · filter_upwards with t
        simp
    refine hweak_γ.congr_ae ?_ |>.congr_ae_deriv ?_
    · change γ =ᵐ[volume.restrict (Set.Ioo 0 1)] v
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun t ht ↦
        (CotangentW12Path.ofSmooth_apply γ hγ_cd (Ioo_subset_Icc_self ht)).symm
    · change X' =ᵐ[volume.restrict (Set.Ioo 0 1)] fun t ↦
        η • cotangentHamVecField (fun x ↦ planarCoriolisHam x - c) (v t)
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun t ht ↦ by
        dsimp only [X']
        change η • cotangentHamVecField (fun x ↦ planarCoriolisHam x - c) (γ t) =
          η • cotangentHamVecField (fun x ↦ planarCoriolisHam x - c) (v t)
        rw [CotangentW12Path.ofSmooth_apply γ hγ_cd (Ioo_subset_Icc_self ht)]
  have hH_const : ∀ t ∈ Set.Icc (0 : ℝ) 1, planarCoriolisHam (v t) - c = 0 := by
    intro t ht
    have hd : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun τ ↦ planarCoriolisHam (γ τ) - c) 0 (Set.Icc 0 1) s := fun s _ ↦ by
      have hcomp := (((hasFDerivAt_planarCoriolisHam (γ s)).sub_const c).comp_hasDerivAt s
        (hγ_deriv s)).hasDerivWithinAt (s := Set.Icc 0 1)
      refine hcomp.congr_deriv ?_
      rw [cotangentHamVecField_planarCoriolisHam_sub]
      simp only [add_apply, sub_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.apply_apply, map_smul, smul_eq_mul, neg_apply,
        InnerProductSpace.toDual_apply_apply, map_sub]
      ring
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun τ ↦ planarCoriolisHam (γ τ) - c) (f' := fun _ ↦ 0) (C := 0)
      hd (fun _ _ ↦ by simp) (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) ht
    have h0 : planarCoriolisHam (γ t) - c = planarCoriolisHam (γ 0) - c := by
      simpa [sub_eq_zero] using hmv
    have hγ0 : planarCoriolisHam (γ 0) - c = 0 := by
      have : γ 0 = (q₀, InnerProductSpace.toDual ℝ E₂ (u₀ η)) := by
        simp [γ, rotPlanarCLM_zero]
      rw [this]
      exact sub_eq_zero.mpr hf_eq
    rw [CotangentW12Path.ofSmooth_apply γ hγ_cd ht, h0, hγ0]
  have hv0 : (v 0).1 = q₀ := by
    rw [CotangentW12Path.ofSmooth_apply γ hγ_cd (left_mem_Icc.mpr zero_le_one)]
    simp [γ, rotPlanarCLM_zero]
  have hv1 : (v 1).1 = q₁ := by
    rw [CotangentW12Path.ofSmooth_apply γ hγ_cd (right_mem_Icc.mpr zero_le_one)]
    dsimp only [γ]
    simp [rotPlanarCLM_neg_self]
  have hchord : IsCotangentReebChord (fun x ↦ planarCoriolisHam x - c) 0 q₀ q₁ v η :=
    (isCotangentReebChord_iff _ _ _ _ _ _).mpr ⟨hv0, hv1, hH_const, hweak_v⟩
  have hcrit := isCotangentRabinowitzCrit_of_isCotangentReebChord
    (contDiff_planarCoriolisHam.sub contDiff_const) hchord
  have hact := cotangentRabinowitzAction_planarCoriolis_sub_eq
    (h := fun _ ↦ c) contDiff_const (x := (⟨v, hchord.mem_cotangentPathSpace⟩, η)) hchord
  have hact_pos : 0 < cotangentRabinowitzAction (fun x ↦ planarCoriolisHam x - c) 0 q₀ q₁
      (⟨v, hchord.mem_cotangentPathSpace⟩, η) := by
    rw [hact]
    have hf_const : ∀ t : ℝ, fderiv ℝ (fun _ : T*E₂ ↦ c) (v t)
        (TauCeti.cotangentLiouvilleField (v t)) = 0 := fun t ↦ by
      rw [fderiv_const_apply]
      rfl
    have hge_c : (∫ _ in (0 : ℝ)..1, c) ≤ ∫ t in (0 : ℝ)..1,
        (1 / 2 * ‖(v t).2‖ ^ 2 + c -
          fderiv ℝ (fun _ : T*E₂ ↦ c) (v t) (TauCeti.cotangentLiouvilleField (v t))) := by
      apply intervalIntegral.integral_mono_on zero_le_one (continuous_const.intervalIntegrable 0 1)
      · have hnorm : Continuous (fun t ↦ ‖(v t).2‖ ^ 2) := by
          have heq : (fun t ↦ ‖(v t).2‖ ^ 2) =
              fun t ↦ ⟪planarMomVec (v t).2, planarMomVec (v t).2⟫_ℝ := by
            ext t
            rw [← norm_planarMomVec, real_inner_self_eq_norm_sq]
          rw [heq]
          have hm := (contDiff_planarMomVec (n := 0)).continuous.comp v.continuous.snd
          exact hm.inner hm
        simp only [hf_const, sub_zero]
        exact ((continuous_const.mul hnorm).add continuous_const).intervalIntegrable 0 1
      · intro t _
        simp only [hf_const, sub_zero]
        linarith [sq_nonneg ‖(v t).2‖]
    have hc_int : (∫ _ in (0 : ℝ)..1, c) = c := by simp
    rw [hc_int] at hge_c
    exact mul_pos hη_pos (hc.trans_le hge_c)
  exact ⟨(⟨v, hchord.mem_cotangentPathSpace⟩, η),
    (mem_cotangentRabinowitzPosCrit_iff _ _ _ _ _).mpr ⟨hcrit, hact_pos⟩⟩

/-- **Sharpness counterexample for $q_0 \neq q_1$ (under standard Lean axioms):** at $q_0 = q_1 = 0$
and $h \equiv c > 0$ (which lies in $\mathcal{H}$), $\mathrm{Crit}^+(\mathcal{A}^{H_0 - c}_{0, 0})$
is empty because every Hamiltonian chord starting and ending at $0$ must satisfy
$\eta\,p(0) = 0$. -/
theorem cotangentRabinowitzPosCrit_planarCoriolis_sub_const_self_zero {c : ℝ} (hc : 0 < c) :
    cotangentRabinowitzPosCrit (fun x ↦ planarCoriolisHam x - c) 0 (0 : E₂) (0 : E₂) = ∅ := by
  ext x
  simp only [mem_empty_iff_false, iff_false]
  intro hx
  rw [mem_cotangentRabinowitzPosCrit_iff] at hx
  have hchord := isCotangentReebChord_of_isCotangentRabinowitzCrit
    (contDiff_planarCoriolisHam.sub contDiff_const) hx.1
  have hact := cotangentRabinowitzAction_planarCoriolis_sub_eq
    (h := fun _ ↦ c) contDiff_const hchord
  have hη_ne : x.2 ≠ 0 := by
    intro hx0
    rw [hx0, zero_mul] at hact
    rw [hact] at hx
    exact hx.2.false
  have hsol := (planarCoriolis_chord_solution c hchord 1 (right_mem_Icc.mpr zero_le_one)).2
  rw [hchord.left_eq, hchord.right_eq, map_zero, zero_add, mul_one] at hsol
  have hp0_vec : planarMomVec (x.1.val 0).2 = 0 :=
    (smul_eq_zero.mp hsol.symm).resolve_left hη_ne
  have hp0 : (x.1.val 0).2 = 0 := by
    have := congrArg (InnerProductSpace.toDual ℝ E₂) hp0_vec
    simpa [toDual_planarMomVec] using this
  have hlev := hchord.level_eq (left_mem_Icc.mpr zero_le_one)
  have hH0_0 : planarCoriolisHam (x.1.val 0) = 0 := by
    rw [planarCoriolisHam_def, planarAngMom_def, hchord.left_eq, hp0]
    simp
  linarith

/-- **Sharpness counterexample for $h > 0$ (under standard Lean axioms):** when $h \equiv 0$
(violating $0 < h$), $\mathrm{Crit}^+(\mathcal{A}^{H_0}_{0, q_1}) = \emptyset$ for every
$q_1 \in \mathbb{R}^2$. -/
theorem cotangentRabinowitzPosCrit_planarCoriolis_zero_eq_empty (q₁ : E₂) :
    cotangentRabinowitzPosCrit (fun x ↦ planarCoriolisHam x - 0) 0 (0 : E₂) q₁ = ∅ := by
  ext x
  simp only [mem_empty_iff_false, iff_false]
  intro hx
  rw [mem_cotangentRabinowitzPosCrit_iff] at hx
  have hchord := isCotangentReebChord_of_isCotangentRabinowitzCrit
    (contDiff_planarCoriolisHam.sub contDiff_const) hx.1
  have hlev0 := hchord.level_eq (left_mem_Icc.mpr zero_le_one)
  have hang0 : planarAngMom (x.1.val 0) = 0 := by
    rw [planarAngMom_def, hchord.left_eq]
    simp
  have hnorm0 : ‖(x.1.val 0).2‖ = 0 := by
    rw [planarCoriolisHam_def, hang0, add_zero, sub_zero] at hlev0
    have hsq : ‖(x.1.val 0).2‖ ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hsq
  have hp0 : (x.1.val 0).2 = 0 := norm_eq_zero.mp hnorm0
  have hpm0 : planarMomVec (0 : StrongDual ℝ E₂) = 0 := by
    rw [planarMomVec_def]
    simp
  have hp_all : ∀ t ∈ Set.Icc (0 : ℝ) 1, (x.1.val t).2 = 0 := fun t ht ↦ by
    have hm := (planarCoriolis_chord_solution 0 hchord t ht).1
    rw [hp0, hpm0, map_zero] at hm
    have := congrArg (InnerProductSpace.toDual ℝ E₂) hm
    simpa [toDual_planarMomVec] using this
  have hact := cotangentRabinowitzAction_planarCoriolis_sub_eq
    (h := fun _ ↦ (0 : ℝ)) contDiff_const hchord
  have hint_zero : (∫ t in (0 : ℝ)..1,
      (1 / 2 * ‖(x.1.val t).2‖ ^ 2 + 0 -
        fderiv ℝ (fun _ : T*E₂ ↦ (0 : ℝ)) (x.1.val t)
          (TauCeti.cotangentLiouvilleField (x.1.val t)))) = 0 := by
    have hcongr : Set.EqOn
        (fun t ↦ 1 / 2 * ‖(x.1.val t).2‖ ^ 2 + 0 -
          fderiv ℝ (fun _ : T*E₂ ↦ (0 : ℝ)) (x.1.val t)
            (TauCeti.cotangentLiouvilleField (x.1.val t)))
        (fun _ ↦ 0) (uIcc 0 1) := by
      intro t ht
      rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
      dsimp only
      rw [hp_all t ht, fderiv_const_apply]
      simp
    rw [intervalIntegral.integral_congr hcongr]
    simp
  rw [hact, hint_zero, mul_zero] at hx
  exact hx.2.false

end BaseCasesAndSharpness

end RabinowitzFloer

end
