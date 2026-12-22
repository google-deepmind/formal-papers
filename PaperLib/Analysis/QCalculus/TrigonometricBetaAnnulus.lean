module

public import PaperLib.Analysis.QCalculus.TrigonometricBetaKernel

import Mathlib.Analysis.Calculus.DSlope

/-!
# Annulus Residue Expansion of the $S^2 \times S^1$ Trigonometric Beta Kernel

This module establishes the annulus simple-pole residue theorem and applies it to expand each
unit-circle contour summand `QCalculus.trigBetaKernelTerm` of the desingularized $S^2 \times S^1$
trigonometric beta integral into a convergent series of simple-pole residues inside the open unit
disk, proved entirely under standard Lean axioms.

## Main declarations

* Annulus residue theorem: `QCalculus.circleIntegral_sub_eq_sum_simplePole_of_annulus`.
* Pole positions and residues: `QCalculus.trigBetaPole`, `QCalculus.trigBetaPole_def`,
  `QCalculus.trigBetaResidue`, `QCalculus.trigBetaResidue_def`.
* $q$-shift identities and shrinking inner-circle decay:
  `QCalculus.trigBetaFactor_mul_q`, `QCalculus.trigBetaFactor_div_q`,
  `QCalculus.exists_inner_radius_tendsto_zero`.
* Residue summability and expansion:
  `QCalculus.summable_norm_trigBetaResidue`, `QCalculus.trigBetaKernelTerm_eq_tsum_residues`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Real

namespace QCalculus

/-! ### Annulus Simple-Pole Residue Theorem -/

section AnnulusResidue

private lemma continuousAt_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) z) : ContinuousAt (fun w ↦ ∑ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousAt_const
  | insert a t ha ih =>
    have hsum : (fun w ↦ ∑ i ∈ insert a t, f i w) = fun w ↦ f a w + ∑ i ∈ t, f i w := by
      funext w; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_prod_finset {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) z) : ContinuousAt (fun w ↦ ∏ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact continuousAt_const
  | insert a t ha ih =>
    have hprod : (fun w ↦ ∏ i ∈ insert a t, f i w) = fun w ↦ f a w * ∏ i ∈ t, f i w := by
      funext w; exact Finset.prod_insert ha
    rw [hprod]
    exact (hf a (Finset.mem_insert_self a t)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma differentiableAt_prod_finset {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) z) :
    DifferentiableAt ℂ (fun w ↦ ∏ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact differentiableAt_const 1
  | insert a t ha ih =>
    have hprod : (fun w ↦ ∏ i ∈ insert a t, f i w) = fun w ↦ f a w * ∏ i ∈ t, f i w := by
      funext w; exact Finset.prod_insert ha
    rw [hprod]
    exact (hf a (Finset.mem_insert_self a t)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_finset_atTop {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℂ} {L : ι → ℂ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (L i))) :
    Tendsto (fun N ↦ ∑ i ∈ s, f i N) atTop (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert a t ha ih =>
    have hsum : (fun N ↦ ∑ i ∈ insert a t, f i N) = fun N ↦ f a N + ∑ i ∈ t, f i N := by
      funext N; exact Finset.sum_insert ha
    rw [hsum, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma circleIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    {c : ℂ} {R : ℝ} (h : ∀ i ∈ s, CircleIntegrable (f i) c R) :
    CircleIntegrable (fun z ↦ ∑ i ∈ s, f i z) c R := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (continuousOn_const :
      ContinuousOn (fun _ : ℂ ↦ (0 : ℂ)) (sphere c |R|)).circleIntegrable'
  | insert a t ha ih =>
    have hsum : (fun z ↦ ∑ i ∈ insert a t, f i z) = fun z ↦ f a z + ∑ i ∈ t, f i z := by
      funext z; exact Finset.sum_insert ha
    rw [hsum]
    exact (h a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma circleIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    {c : ℂ} {R : ℝ} (h : ∀ i ∈ s, CircleIntegrable (f i) c R) :
    (∮ z in C(c, R), ∑ i ∈ s, f i z) = ∑ i ∈ s, ∮ z in C(c, R), f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [circleIntegral]
  | insert a t ha ih =>
    have hsum : (fun z ↦ ∑ i ∈ insert a t, f i z) = fun z ↦ f a z + ∑ i ∈ t, f i z := by
      funext z; exact Finset.sum_insert ha
    rw [hsum, circleIntegral.integral_add (h a (Finset.mem_insert_self a t))
        (circleIntegrable_finset_sum t fun i hi ↦ h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma circleIntegral_div_sub_of_norm_lt {R : ℝ} {p a : ℂ} (hp : ‖p‖ < R) :
    (∮ z in C(0, R), a / (z - p)) = 2 * Real.pi * Complex.I * a := by
  have hmem : p ∈ Metric.ball (0 : ℂ) R := by simpa [Metric.mem_ball, dist_zero_right] using hp
  have h := (diffContOnCl_const (c := a) (s := Metric.ball (0 : ℂ) R)).circleIntegral_sub_inv_smul
    hmem
  simpa [div_eq_inv_mul, smul_eq_mul, mul_assoc] using h

private lemma circleIntegral_div_sub_of_lt_norm {r : ℝ} (hr : 0 ≤ r) {p a : ℂ} (hp : r < ‖p‖) :
    (∮ z in C(0, r), a / (z - p)) = 0 := by
  refine DiffContOnCl.circleIntegral_eq_zero hr ?_
  have hne : ∀ z ∈ Metric.closedBall (0 : ℂ) r, z - p ≠ 0 := fun z hz hsub ↦ by
    have hz_le : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hzp : z = p := sub_eq_zero.mp hsub
    linarith [hzp ▸ hz_le]
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · exact ((differentiableAt_const a).div (differentiableAt_id.sub (differentiableAt_const p))
      (hne z (Metric.ball_subset_closedBall hz))).differentiableWithinAt
  · exact continuousOn_const.div (continuousOn_id.sub continuousOn_const)
      fun z hz ↦ hne z (Metric.closure_ball_subset_closedBall hz)

/-- Annulus simple-pole residue theorem: if $f$ is continuous on
$(\overline{B}(0, R) \setminus B(0, r)) \setminus S$ and holomorphic on
$(B(0, R) \setminus \overline{B}(0, r)) \setminus S$, and has a simple pole with residue
`res p` at each $p \in S \subset \{z : r < |z| < R\}$, then
$\oint_{|z|=R} f(z)\,dz - \oint_{|z|=r} f(z)\,dz = 2\pi i \sum_{p \in S} \mathrm{res}(p)$. -/
theorem circleIntegral_sub_eq_sum_simplePole_of_annulus
    {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (S : Finset ℂ) (hS : ∀ p ∈ S, r < ‖p‖ ∧ ‖p‖ < R)
    {f : ℂ → ℂ} (res : ℂ → ℂ)
    (hf_cont : ContinuousOn f ((Metric.closedBall 0 R \ Metric.ball 0 r) \ (S : Set ℂ)))
    (hf_diff : ∀ z ∈ (Metric.ball 0 R \ Metric.closedBall 0 r) \ (S : Set ℂ),
      DifferentiableAt ℂ f z)
    (hf_pole : ∀ p ∈ S, ∃ g : ℂ → ℂ, ContinuousAt g p ∧
      (∀ᶠ z in 𝓝[≠] p, f z - res p / (z - p) = g z)) :
    (∮ z in C(0, R), f z) - (∮ z in C(0, r), f z) =
      2 * Real.pi * Complex.I * ∑ p ∈ S, res p := by
  classical
  let Acl : Set ℂ := Metric.closedBall 0 R \ Metric.ball 0 r
  let Aop : Set ℂ := Metric.ball 0 R \ Metric.closedBall 0 r
  let G : ℂ → ℂ := fun z ↦
    if h : z ∈ S then (hf_pole z h).choose z - ∑ p ∈ S.erase z, res p / (z - p)
    else f z - ∑ p ∈ S, res p / (z - p)
  have hG_off : ∀ z ∉ S, G z = f z - ∑ p ∈ S, res p / (z - p) := fun z hz ↦ by simp [G, hz]
  have hS_closed : IsClosed (S : Set ℂ) := S.finite_toSet.isClosed
  have hG_cont : ContinuousOn G Acl := by
    intro z hz
    by_cases hzS : z ∈ S
    · set g := (hf_pole z hzS).choose
      have hg_cont : ContinuousAt g z := (hf_pole z hzS).choose_spec.1
      have hg_eq : ∀ᶠ w in 𝓝[≠] z, f w - res z / (w - z) = g w := (hf_pole z hzS).choose_spec.2
      have hopen : IsOpen ((S.erase z : Finset ℂ) : Set ℂ)ᶜ :=
        (S.erase z).finite_toSet.isClosed.isOpen_compl
      have hnotS : ∀ᶠ w in 𝓝[≠] z, w ∉ S := by
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by simp)), self_mem_nhdsWithin] with
          w hw hne hwS
        exact hw (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, hwS⟩))
      have hev_punct : ∀ᶠ w in 𝓝[≠] z, G w = g w - ∑ p ∈ S.erase z, res p / (w - p) := by
        filter_upwards [hnotS, hg_eq] with w hw hgw
        rw [hG_off w hw, ← Finset.add_sum_erase S (fun p ↦ res p / (w - p)) hzS, ← sub_sub, hgw]
      have hev : G =ᶠ[𝓝 z] fun w ↦ g w - ∑ p ∈ S.erase z, res p / (w - p) := by
        filter_upwards [eventually_nhdsWithin_iff.mp hev_punct] with w hw
        by_cases hwz : w = z
        · subst hwz; simp [G, g, hzS]
        · exact hw hwz
      have hsum_cont : ContinuousAt (fun w ↦ ∑ p ∈ S.erase z, res p / (w - p)) z :=
        continuousAt_sum_finset _ fun p hp ↦
          continuousAt_const.div (continuousAt_id.sub continuousAt_const)
            (sub_ne_zero.mpr (Finset.ne_of_mem_erase hp).symm)
      exact ((hg_cont.sub hsum_cont).congr hev.symm).continuousWithinAt
    · have hmem : (S : Set ℂ)ᶜ ∈ 𝓝 z := hS_closed.isOpen_compl.mem_nhds hzS
      have hf_cwa : ContinuousWithinAt f Acl z := by
        have h1 : ContinuousWithinAt f (Acl \ (S : Set ℂ)) z := hf_cont z ⟨hz, hzS⟩
        rw [Set.sdiff_eq, Set.inter_comm] at h1
        rwa [ContinuousWithinAt, nhdsWithin_inter_of_mem (nhdsWithin_le_nhds hmem)] at h1
      have hsum_cwa : ContinuousWithinAt (fun w ↦ ∑ p ∈ S, res p / (w - p)) Acl z :=
        (continuousAt_sum_finset _ fun p hp ↦
          continuousAt_const.div (continuousAt_id.sub continuousAt_const)
            (sub_ne_zero.mpr (show z ≠ p from fun hzp ↦ hzS (hzp ▸ hp)))).continuousWithinAt
      refine (hf_cwa.sub hsum_cwa).congr_of_eventuallyEq ?_ (hG_off z hzS)
      filter_upwards [nhdsWithin_le_nhds hmem] with w hw using hG_off w hw
  have hG_diff : ∀ z ∈ Aop \ (S : Set ℂ), DifferentiableAt ℂ G z := fun z ⟨hzA, hzS⟩ ↦ by
    have hmem : (S : Set ℂ)ᶜ ∈ 𝓝 z := hS_closed.isOpen_compl.mem_nhds hzS
    have hev : G =ᶠ[𝓝 z] fun w ↦ f w - ∑ p ∈ S, res p / (w - p) := by
      filter_upwards [hmem] with w hw using hG_off w hw
    have hsum_diff : DifferentiableAt ℂ (fun w ↦ ∑ p ∈ S, res p / (w - p)) z :=
      DifferentiableAt.fun_sum fun p hp ↦
        (differentiableAt_const _).div (differentiableAt_id.sub (differentiableAt_const _))
          (sub_ne_zero.mpr (show z ≠ p from fun hzp ↦ hzS (hzp ▸ hp)))
    exact ((hf_diff z ⟨hzA, hzS⟩).sub hsum_diff).congr_of_eventuallyEq hev
  have hG_eq := Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
    hr hrR.le S.countable_toSet hG_cont hG_diff
  have hsphereR_notS : ∀ z ∈ Metric.sphere (0 : ℂ) R, z ∉ S := fun z hz hzS ↦ by
    have hzR : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    linarith [(hS z hzS).2]
  have hspherer_notS : ∀ z ∈ Metric.sphere (0 : ℂ) r, z ∉ S := fun z hz hzS ↦ by
    have hzr : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    linarith [(hS z hzS).1]
  have hf_intR : CircleIntegrable f 0 R :=
    (hf_cont.mono fun z hz ↦ by
      have hzR : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      exact ⟨⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hzR.le,
        by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hrR.le.trans_eq hzR.symm⟩,
        hsphereR_notS z hz⟩).circleIntegrable (hr.trans hrR).le
  have hf_intr : CircleIntegrable f 0 r :=
    (hf_cont.mono fun z hz ↦ by
      have hzr : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      exact ⟨⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hzr.le.trans hrR.le,
        by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hzr.ge⟩,
        hspherer_notS z hz⟩).circleIntegrable hr.le
  have hterm_intR : ∀ p ∈ S, CircleIntegrable (fun z ↦ res p / (z - p)) 0 R := fun p hp ↦
    (continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun z hz hsub ↦
      hsphereR_notS z hz (by have hzp : z = p := sub_eq_zero.mp hsub; rwa [hzp])).circleIntegrable
      (hr.trans hrR).le
  have hterm_intr : ∀ p ∈ S, CircleIntegrable (fun z ↦ res p / (z - p)) 0 r := fun p hp ↦
    (continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun z hz hsub ↦
      hspherer_notS z hz (by have hzp : z = p := sub_eq_zero.mp hsub; rwa [hzp])).circleIntegrable
      hr.le
  have hGR : (∮ z in C(0, R), G z) =
      (∮ z in C(0, R), f z) - 2 * Real.pi * Complex.I * ∑ p ∈ S, res p := by
    rw [circleIntegral.integral_congr (hr.trans hrR).le fun z hz ↦ hG_off z (hsphereR_notS z hz),
      circleIntegral.integral_sub hf_intR (circleIntegrable_finset_sum S hterm_intR),
      circleIntegral_finset_sum S hterm_intR, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun p hp ↦ circleIntegral_div_sub_of_norm_lt (hS p hp).2
  have hGr : (∮ z in C(0, r), G z) = ∮ z in C(0, r), f z := by
    rw [circleIntegral.integral_congr hr.le fun z hz ↦ hG_off z (hspherer_notS z hz),
      circleIntegral.integral_sub hf_intr (circleIntegrable_finset_sum S hterm_intr),
      circleIntegral_finset_sum S hterm_intr,
      Finset.sum_eq_zero fun p hp ↦ circleIntegral_div_sub_of_lt_norm hr.le (hS p hp).1, sub_zero]
  linear_combination hG_eq - hGR + hGr

end AnnulusResidue

/-! ### Pole Positions and Simple-Pole Residues -/

section PoleAndResidueDefs

/-- Simple pole position $z_{j,n} = a_j (q^{1/2})^{|u_j - y|} q^n$ of the desingularized
trigonometric beta kernel inside the open unit disk. -/
noncomputable def trigBetaPole (q : ℂ) (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (y : ℤ)
    (j : Fin 4) (n : ℕ) : ℂ :=
  a j * (q ^ (1 / 2 : ℂ)) ^ (u j - y).natAbs * q ^ n

/-- Defining equality for `QCalculus.trigBetaPole`. -/
theorem trigBetaPole_def (q : ℂ) (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (y : ℤ)
    (j : Fin 4) (n : ℕ) :
    trigBetaPole q a u y j n = a j * (q ^ (1 / 2 : ℂ)) ^ (u j - y).natAbs * q ^ n := by
  rw [trigBetaPole]

/-- Simple-pole residue of $z \mapsto z^{-1} K_y(z; q, a, u)$ at
$z_0 = \mathrm{trigBetaPole}(q, a, u, y, j, n)$. -/
noncomputable def trigBetaResidue (q : ℂ) (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (y : ℤ)
    (j : Fin 4) (n : ℕ) : ℂ :=
  let z0 := trigBetaPole q a u y j n
  ((1 - q ^ y * z0 ^ 2) * (1 - q ^ y * z0 ^ (-2 : ℤ)) / (q ^ y * z0 ^ (4 * y))) *
    ((-(q ^ (1 / 2 : ℂ)) / (a j / z0)) ^ (-(u j - y)).toNat *
      (TauCeti.qPochhammerInf (q * (q ^ (1 / 2 : ℂ)) ^ (u j - y).natAbs / (a j / z0)) q /
        (TauCeti.qPochhammer (q ^ (-(n : ℤ))) q n * TauCeti.qPochhammerInf q q))) *
    trigBetaFactor q (u j + y) (a j * z0) *
    ∏ i ∈ Finset.univ.erase j,
      (trigBetaFactor q (u i + y) (a i * z0) * trigBetaFactor q (u i - y) (a i / z0))

/-- Defining equality for `QCalculus.trigBetaResidue`. -/
theorem trigBetaResidue_def (q : ℂ) (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (y : ℤ)
    (j : Fin 4) (n : ℕ) :
    trigBetaResidue q a u y j n =
      let z0 := trigBetaPole q a u y j n
      ((1 - q ^ y * z0 ^ 2) * (1 - q ^ y * z0 ^ (-2 : ℤ)) / (q ^ y * z0 ^ (4 * y))) *
        ((-(q ^ (1 / 2 : ℂ)) / (a j / z0)) ^ (-(u j - y)).toNat *
          (TauCeti.qPochhammerInf (q * (q ^ (1 / 2 : ℂ)) ^ (u j - y).natAbs / (a j / z0)) q /
            (TauCeti.qPochhammer (q ^ (-(n : ℤ))) q n * TauCeti.qPochhammerInf q q))) *
        trigBetaFactor q (u j + y) (a j * z0) *
        ∏ i ∈ Finset.univ.erase j,
          (trigBetaFactor q (u i + y) (a i * z0) * trigBetaFactor q (u i - y) (a i / z0)) := by
  rw [trigBetaResidue]

private lemma trigBetaPole_ne_zero {q : ℂ} {a : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (hq0 : q ≠ 0) (ha0 : ∀ j : Fin 4, a j ≠ 0) (y : ℤ) (j : Fin 4) (n : ℕ) :
    trigBetaPole q a u y j n ≠ 0 := by
  rw [trigBetaPole_def]
  exact mul_ne_zero (mul_ne_zero (ha0 j) (pow_ne_zero _ (cpow_half_ne_zero hq0)))
    (pow_ne_zero _ hq0)

private lemma norm_trigBetaPole_lt_one {q : ℂ} {a : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (hq1 : ‖q‖ < 1) (ha : ∀ j : Fin 4, ‖a j‖ < 1) (y : ℤ) (j : Fin 4) (n : ℕ) :
    ‖trigBetaPole q a u y j n‖ < 1 := by
  have hs1 : ‖q ^ (1 / 2 : ℂ)‖ < 1 := norm_cpow_half_lt_one hq1
  rw [trigBetaPole_def, norm_mul, norm_mul, norm_pow, norm_pow]
  calc ‖a j‖ * ‖q ^ (1 / 2 : ℂ)‖ ^ (u j - y).natAbs * ‖q‖ ^ n
      ≤ ‖a j‖ * 1 * 1 := mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hs1.le) (norm_nonneg _))
        (pow_le_one₀ (norm_nonneg _) hq1.le) (by positivity) (by positivity)
    _ < 1 := by simpa using ha j

end PoleAndResidueDefs

/-! ### $q$-Shift Identities and Shrinking Inner-Circle Decay -/

section QShiftAndDecay

private lemma int_natAbs_sub_two_toNat (m : ℤ) :
    (m.natAbs : ℤ) - 2 * ((-m).toNat : ℤ) = m := by
  rcases le_or_gt 0 m with hm | hm
  · rw [Int.natAbs_of_nonneg hm, Int.toNat_eq_zero.mpr (by omega)]; ring
  · have h1 : (m.natAbs : ℤ) = -m := by omega
    have h2 : ((-m).toNat : ℤ) = -m := Int.toNat_of_nonneg (by omega)
    omega

/-- Forward $q$-shift identity for `QCalculus.trigBetaFactor`: multiplying the argument $w$ by $q$
extracts an explicit rational prefactor whenever $1 - (q^{1/2})^{|m|} w \ne 0$. -/
theorem trigBetaFactor_mul_q {q w : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (m : ℤ)
    (hden : 1 - (q ^ (1 / 2 : ℂ)) ^ m.natAbs * w ≠ 0) :
    trigBetaFactor q m (q * w) =
      q ^ (-((-m).toNat : ℤ)) *
        (1 - (q ^ (1 / 2 : ℂ)) ^ m.natAbs / w) *
        (1 - (q ^ (1 / 2 : ℂ)) ^ m.natAbs * w) *
        trigBetaFactor q m w := by
  set s : ℂ := q ^ (1 / 2 : ℂ)
  rw [trigBetaFactor_apply, trigBetaFactor_apply]
  have hpow : (-s / (q * w)) ^ (-m).toNat =
      q ^ (-((-m).toNat : ℤ)) * (-s / w) ^ (-m).toNat := by
    rw [show -s / (q * w) = q⁻¹ * (-s / w) by ring, mul_pow, inv_pow, ← zpow_natCast, ← zpow_neg]
  have hnum_arg : q * s ^ m.natAbs / (q * w) = s ^ m.natAbs / w := mul_div_mul_left _ _ hq0
  have hnum : TauCeti.qPochhammerInf (s ^ m.natAbs / w) q =
      (1 - s ^ m.natAbs / w) * TauCeti.qPochhammerInf (q * s ^ m.natAbs / w) q := by
    rw [TauCeti.qPochhammerInf_eq_mul_shift hq1 (s ^ m.natAbs / w),
      show s ^ m.natAbs / w * q = q * s ^ m.natAbs / w by ring]
  have hden_eq : TauCeti.qPochhammerInf (s ^ m.natAbs * w) q =
      (1 - s ^ m.natAbs * w) * TauCeti.qPochhammerInf (s ^ m.natAbs * (q * w)) q := by
    rw [TauCeti.qPochhammerInf_eq_mul_shift hq1 (s ^ m.natAbs * w),
      show s ^ m.natAbs * w * q = s ^ m.natAbs * (q * w) by ring]
  have hcancel : (1 - s ^ m.natAbs * w) *
      (TauCeti.qPochhammerInf (q * s ^ m.natAbs / w) q /
        ((1 - s ^ m.natAbs * w) * TauCeti.qPochhammerInf (s ^ m.natAbs * (q * w)) q)) =
      TauCeti.qPochhammerInf (q * s ^ m.natAbs / w) q /
        TauCeti.qPochhammerInf (s ^ m.natAbs * (q * w)) q := by
    rw [← mul_div_assoc, mul_div_mul_left _ _ hden]
  rw [hpow, hnum_arg, hnum, hden_eq]
  linear_combination
    -(q ^ (-((-m).toNat : ℤ)) * (1 - s ^ m.natAbs / w) * (-s / w) ^ (-m).toNat) * hcancel

/-- Backward $q$-shift identity for `QCalculus.trigBetaFactor`: dividing the argument $w$ by $q$
extracts the reciprocal rational prefactor. -/
theorem trigBetaFactor_div_q {q w : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (m : ℤ)
    (h1 : 1 - q * (q ^ (1 / 2 : ℂ)) ^ m.natAbs / w ≠ 0)
    (h2 : 1 - (q ^ (1 / 2 : ℂ)) ^ m.natAbs * w / q ≠ 0) :
    trigBetaFactor q m (w / q) =
      q ^ ((-m).toNat : ℤ) /
        ((1 - q * (q ^ (1 / 2 : ℂ)) ^ m.natAbs / w) *
          (1 - (q ^ (1 / 2 : ℂ)) ^ m.natAbs * w / q)) *
        trigBetaFactor q m w := by
  have hmul := trigBetaFactor_mul_q hq0 hq1 m (w := w / q) (by simpa [mul_div_assoc] using h2)
  rw [mul_div_cancel₀ w hq0,
    show (q ^ (1 / 2 : ℂ)) ^ m.natAbs / (w / q) =
      q * (q ^ (1 / 2 : ℂ)) ^ m.natAbs / w by field_simp [hq0],
    show (q ^ (1 / 2 : ℂ)) ^ m.natAbs * (w / q) =
      (q ^ (1 / 2 : ℂ)) ^ m.natAbs * w / q by ring] at hmul
  have hqinv : q ^ ((-m).toNat : ℤ) * q ^ (-((-m).toNat : ℤ)) = 1 := by
    rw [← zpow_add₀ hq0, add_neg_cancel, zpow_zero]
  set c1 : ℂ := 1 - q * (q ^ (1 / 2 : ℂ)) ^ m.natAbs / w
  set c2 : ℂ := 1 - (q ^ (1 / 2 : ℂ)) ^ m.natAbs * w / q
  rw [hmul, show q ^ (-((-m).toNat : ℤ)) * c1 * c2 * trigBetaFactor q m (w / q) =
      (q ^ (-((-m).toNat : ℤ)) * (c1 * c2)) * trigBetaFactor q m (w / q) by ring,
    ← mul_assoc, div_mul_eq_mul_div, ← mul_assoc, hqinv, one_mul,
    div_self (mul_ne_zero h1 h2), one_mul]

private noncomputable def trigBetaPairRatio (q ai : ℂ) (ui y : ℤ) (z : ℂ) : ℂ :=
  (q ^ (y + 1) / ai ^ 2) *
    (((1 - ai * z / (q ^ (1 / 2 : ℂ)) ^ (ui + y).natAbs) *
        (1 - (q ^ (1 / 2 : ℂ)) ^ (ui + y).natAbs * ai * z)) /
      ((1 - q * (q ^ (1 / 2 : ℂ)) ^ (ui - y).natAbs * z / ai) *
        (1 - q * z / ((q ^ (1 / 2 : ℂ)) ^ (ui - y).natAbs * ai))))

private noncomputable def trigBetaShiftRatio (q : ℂ) (a : Fin 4 → ℂ) (u : Fin 4 → ℤ)
    (y : ℤ) (z : ℂ) : ℂ :=
  (q / ∏ j : Fin 4, a j) ^ 2 *
    ((1 - q ^ (y + 2) * z ^ 2) / (1 - q ^ y * z ^ 2)) *
    ((1 - q ^ (2 - y) * z ^ 2) / (1 - q ^ (-y) * z ^ 2)) *
    ∏ j : Fin 4,
      (((1 - a j * z / (q ^ (1 / 2 : ℂ)) ^ (u j + y).natAbs) *
          (1 - (q ^ (1 / 2 : ℂ)) ^ (u j + y).natAbs * a j * z)) /
        ((1 - q * (q ^ (1 / 2 : ℂ)) ^ (u j - y).natAbs * z / a j) *
          (1 - q * z / ((q ^ (1 / 2 : ℂ)) ^ (u j - y).natAbs * a j))))

private lemma trigBetaShiftRatio_eq_prod_pairRatio {q : ℂ} {a : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (hq0 : q ≠ 0) (y : ℤ) (z : ℂ) :
    trigBetaShiftRatio q a u y z =
      (q ^ (-2 : ℤ) * q ^ (-(4 * y)) *
        ((1 - q ^ (y + 2) * z ^ 2) / (1 - q ^ y * z ^ 2)) *
        ((1 - q ^ (2 - y) * z ^ 2) / (1 - q ^ (-y) * z ^ 2))) *
      ∏ j : Fin 4, trigBetaPairRatio q (a j) (u j) y z := by
  unfold trigBetaShiftRatio trigBetaPairRatio
  have hprod_p : (∏ j : Fin 4, q ^ (y + 1) / a j ^ 2) =
      (q ^ (y + 1)) ^ 4 / (∏ j : Fin 4, a j) ^ 2 := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow]
  have hqpow : q ^ (-2 : ℤ) * q ^ (-(4 * y)) * (q ^ (y + 1)) ^ 4 = q ^ 2 := by
    rw [← zpow_natCast (q ^ (y + 1)) 4, ← zpow_mul, ← zpow_add₀ hq0, ← zpow_add₀ hq0,
      show (-2 : ℤ) + -(4 * y) + (y + 1) * (4 : ℕ) = (2 : ℕ) by push_cast; ring, zpow_natCast]
  rw [Finset.prod_mul_distrib, hprod_p, div_pow, ← hqpow]
  ring

private lemma trigBetaPair_shift_coeff {q ai z : ℂ} (hq0 : q ≠ 0) (hai : ai ≠ 0) (hz : z ≠ 0)
    (ui y : ℤ) :
    (q ^ (-((-(ui + y)).toNat : ℤ)) *
        (1 - (q ^ (1 / 2 : ℂ)) ^ (ui + y).natAbs / (ai * z)) *
        (1 - (q ^ (1 / 2 : ℂ)) ^ (ui + y).natAbs * (ai * z))) *
      (q ^ ((-(ui - y)).toNat : ℤ) /
        ((1 - q * (q ^ (1 / 2 : ℂ)) ^ (ui - y).natAbs / (ai / z)) *
          (1 - (q ^ (1 / 2 : ℂ)) ^ (ui - y).natAbs * (ai / z) / q))) =
      trigBetaPairRatio q ai ui y z := by
  set s : ℂ := q ^ (1 / 2 : ℂ)
  have hs0 : s ≠ 0 := cpow_half_ne_zero hq0
  have hsp0 : s ^ (ui + y).natAbs ≠ 0 := pow_ne_zero _ hs0
  have hsm0 : s ^ (ui - y).natAbs ≠ 0 := pow_ne_zero _ hs0
  have hfac1 : 1 - s ^ (ui + y).natAbs / (ai * z) =
      (-(s ^ (ui + y).natAbs / (ai * z))) * (1 - ai * z / s ^ (ui + y).natAbs) := by
    field_simp [hai, hz, hsp0]; ring
  have hfac2 : 1 - s ^ (ui - y).natAbs * (ai / z) / q =
      (-(s ^ (ui - y).natAbs * ai / (q * z))) * (1 - q * z / (s ^ (ui - y).natAbs * ai)) := by
    field_simp [hq0, hai, hz, hsm0]; ring
  have hfac3 : q * s ^ (ui - y).natAbs / (ai / z) = q * s ^ (ui - y).natAbs * z / ai := by
    field_simp [hai, hz]
  have hqs : q ^ (-((-(ui + y)).toNat : ℤ)) * s ^ (ui + y).natAbs *
      q ^ ((-(ui - y)).toNat : ℤ) * q / s ^ (ui - y).natAbs = q ^ (y + 1) := by
    have hq_s : ∀ k : ℤ, q ^ k = s ^ (2 * k) := fun k ↦ (cpow_half_two_mul q k).symm
    rw [hq_s (y + 1), hq_s (-((-(ui + y)).toNat : ℤ)), hq_s ((-(ui - y)).toNat : ℤ),
      show q = s ^ (2 : ℤ) from (cpow_half_sq q).symm,
      ← zpow_natCast s (ui + y).natAbs, ← zpow_natCast s (ui - y).natAbs,
      ← zpow_add₀ hs0, ← zpow_add₀ hs0, ← zpow_add₀ hs0, ← zpow_sub₀ hs0]
    congr 1
    have hp := int_natAbs_sub_two_toNat (ui + y)
    have hm := int_natAbs_sub_two_toNat (ui - y)
    omega
  unfold trigBetaPairRatio
  rw [hfac1, hfac2, hfac3]
  have hden2 : -(s ^ (ui - y).natAbs * ai / (q * z)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hsm0 hai) (mul_ne_zero hq0 hz))
  rw [← hqs]
  field_simp [hq0, hai, hz, hsp0, hsm0, hden2]
  ring

private lemma trigBetaPair_mul_q {q ai z : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hai : ai ≠ 0) (hz : z ≠ 0) (ui y : ℤ)
    (h3 : 1 - (q ^ (1 / 2 : ℂ)) ^ (ui + y).natAbs * (ai * z) ≠ 0)
    (h4 : 1 - q * (q ^ (1 / 2 : ℂ)) ^ (ui - y).natAbs * z / ai ≠ 0)
    (h5 : 1 - q * z / ((q ^ (1 / 2 : ℂ)) ^ (ui - y).natAbs * ai) ≠ 0) :
    trigBetaFactor q (ui + y) (ai * (q * z)) * trigBetaFactor q (ui - y) (ai / (q * z)) =
      trigBetaPairRatio q ai ui y z *
        (trigBetaFactor q (ui + y) (ai * z) * trigBetaFactor q (ui - y) (ai / z)) := by
  set s : ℂ := q ^ (1 / 2 : ℂ)
  have hsm0 : s ^ (ui - y).natAbs ≠ 0 := pow_ne_zero _ (cpow_half_ne_zero hq0)
  have h4' : 1 - q * s ^ (ui - y).natAbs / (ai / z) ≠ 0 := by
    simpa [div_div_eq_mul_div, mul_div_assoc] using h4
  have h5' : 1 - s ^ (ui - y).natAbs * (ai / z) / q ≠ 0 := by
    intro hzero
    have hfac : 1 - s ^ (ui - y).natAbs * (ai / z) / q =
        (-(s ^ (ui - y).natAbs * ai / (q * z))) * (1 - q * z / (s ^ (ui - y).natAbs * ai)) := by
      field_simp [hq0, hai, hz, hsm0]; ring
    rw [hfac] at hzero
    exact h5 ((mul_eq_zero.mp hzero).resolve_left
      (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hsm0 hai) (mul_ne_zero hq0 hz))))
  rw [show ai * (q * z) = q * (ai * z) by ring,
    show ai / (q * z) = (ai / z) / q by rw [div_div, mul_comm],
    trigBetaFactor_mul_q hq0 hq1 (ui + y) h3,
    trigBetaFactor_div_q hq0 hq1 (ui - y) h4' h5',
    ← trigBetaPair_shift_coeff hq0 hai hz ui y]
  ring

private lemma trigBetaPrefactor_shift {q z : ℂ} (hq0 : q ≠ 0) (hz : z ≠ 0) (y : ℤ)
    (h1 : 1 - q ^ y * z ^ 2 ≠ 0) (h2 : 1 - q ^ (-y) * z ^ 2 ≠ 0) :
    ((1 - q ^ y * (q * z) ^ 2) * (1 - q ^ y * (q * z) ^ (-2 : ℤ)) / (q ^ y * (q * z) ^ (4 * y))) =
      (q ^ (-2 : ℤ) * q ^ (-(4 * y)) *
        ((1 - q ^ (y + 2) * z ^ 2) / (1 - q ^ y * z ^ 2)) *
        ((1 - q ^ (2 - y) * z ^ 2) / (1 - q ^ (-y) * z ^ 2))) *
      ((1 - q ^ y * z ^ 2) * (1 - q ^ y * z ^ (-2 : ℤ)) / (q ^ y * z ^ (4 * y))) := by
  have hqy0 : q ^ y ≠ 0 := zpow_ne_zero _ hq0
  have hz40 : z ^ (4 * y) ≠ 0 := zpow_ne_zero _ hz
  have hq40 : q ^ (4 * y) ≠ 0 := zpow_ne_zero _ hq0
  have hnum1 : q ^ y * (q * z) ^ 2 = q ^ (y + 2) * z ^ 2 := by
    rw [mul_pow, ← mul_assoc, ← zpow_natCast q 2, ← zpow_add₀ hq0]; rfl
  have hz1' : z ^ (-2 : ℤ) * z ^ 2 = 1 := by
    rw [← zpow_natCast z 2, ← zpow_add₀ hz, show (-2 : ℤ) + (2 : ℕ) = 0 by norm_num, zpow_zero]
  have hnum2_lhs : 1 - q ^ y * (q * z) ^ (-2 : ℤ) =
      -(q ^ y * q ^ (-2 : ℤ) * z ^ (-2 : ℤ)) * (1 - q ^ (2 - y) * z ^ 2) := by
    rw [mul_zpow]
    have hq1' : q ^ y * q ^ (-2 : ℤ) * q ^ (2 - y) = 1 := by
      rw [← zpow_add₀ hq0, ← zpow_add₀ hq0, show y + -2 + (2 - y) = 0 by ring, zpow_zero]
    have hprod : (q ^ y * q ^ (-2 : ℤ) * z ^ (-2 : ℤ)) * (q ^ (2 - y) * z ^ 2) = 1 := by
      linear_combination (z ^ (-2 : ℤ) * z ^ 2) * hq1' + hz1'
    linear_combination -hprod
  have hnum2_rhs : 1 - q ^ y * z ^ (-2 : ℤ) =
      -(q ^ y * z ^ (-2 : ℤ)) * (1 - q ^ (-y) * z ^ 2) := by
    have hq1' : q ^ y * q ^ (-y) = 1 := by rw [← zpow_add₀ hq0, add_neg_cancel, zpow_zero]
    have hprod : (q ^ y * z ^ (-2 : ℤ)) * (q ^ (-y) * z ^ 2) = 1 := by
      linear_combination (z ^ (-2 : ℤ) * z ^ 2) * hq1' + hz1'
    linear_combination -hprod
  rw [hnum1, hnum2_lhs, hnum2_rhs, mul_zpow q z (4 * y), zpow_neg q (4 * y)]
  set A1 : ℂ := 1 - q ^ y * z ^ 2
  set A2 : ℂ := 1 - q ^ (-y) * z ^ 2
  field_simp [hqy0, hz40, hq40, h1, h2]

private lemma tendsto_trigBetaShiftRatio_zero {q : ℂ} {a : Fin 4 → ℂ} {u : Fin 4 → ℤ} (y : ℤ) :
    Tendsto (trigBetaShiftRatio q a u y) (𝓝 0) (𝓝 ((q / ∏ j : Fin 4, a j) ^ 2)) := by
  have hval : trigBetaShiftRatio q a u y 0 = (q / ∏ j : Fin 4, a j) ^ 2 := by
    simp [trigBetaShiftRatio]
  rw [← hval]
  refine ContinuousAt.tendsto ?_
  unfold trigBetaShiftRatio
  refine ((continuousAt_const.mul ?_).mul ?_).mul ?_
  · exact (continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2))).div
      (continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2))) (by norm_num)
  · exact (continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2))).div
      (continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2))) (by norm_num)
  · refine continuousAt_prod_finset _ fun j _ ↦ ContinuousAt.div ?_ ?_ (by norm_num)
    · exact (continuousAt_const.sub
          ((continuousAt_const.mul continuousAt_id).div_const _)).mul
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
    · exact (continuousAt_const.sub
          ((continuousAt_const.mul continuousAt_id).div_const _)).mul
        (continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).div_const _))

private lemma trigBetaKernel_mul_q {q z : ℂ} {a : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (ha0 : ∀ j : Fin 4, a j ≠ 0) (hz : z ≠ 0) (y : ℤ)
    (h1 : 1 - q ^ y * z ^ 2 ≠ 0) (h2 : 1 - q ^ (-y) * z ^ 2 ≠ 0)
    (h3 : ∀ j : Fin 4, 1 - (q ^ (1 / 2 : ℂ)) ^ (u j + y).natAbs * (a j * z) ≠ 0)
    (h4 : ∀ j : Fin 4, 1 - q * (q ^ (1 / 2 : ℂ)) ^ (u j - y).natAbs * z / a j ≠ 0)
    (h5 : ∀ j : Fin 4, 1 - q * z / ((q ^ (1 / 2 : ℂ)) ^ (u j - y).natAbs * a j) ≠ 0) :
    trigBetaKernel q a u y (q * z) =
      trigBetaShiftRatio q a u y z * trigBetaKernel q a u y z := by
  rw [trigBetaKernel_apply, trigBetaKernel_apply,
    trigBetaShiftRatio_eq_prod_pairRatio hq0 y z, trigBetaPrefactor_shift hq0 hz y h1 h2]
  have hprod : ∏ j : Fin 4,
        (trigBetaFactor q (u j + y) (a j * (q * z)) *
          trigBetaFactor q (u j - y) (a j / (q * z))) =
      (∏ j : Fin 4, trigBetaPairRatio q (a j) (u j) y z) *
        ∏ j : Fin 4,
          (trigBetaFactor q (u j + y) (a j * z) * trigBetaFactor q (u j - y) (a j / z)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦
      trigBetaPair_mul_q hq0 hq1 (ha0 j) hz (u j) y (h3 j) (h4 j) (h5 j)
  rw [hprod]; ring

private lemma differentiableAt_trigBetaFactor {q z : ℂ} (hq1 : ‖q‖ < 1) (m : ℤ) {φ : ℂ → ℂ}
    (hφ : DifferentiableAt ℂ φ z) (hφz : φ z ≠ 0)
    (hden : TauCeti.qPochhammerInf ((q ^ (1 / 2 : ℂ)) ^ m.natAbs * φ z) q ≠ 0) :
    DifferentiableAt ℂ (fun w ↦ trigBetaFactor q m (φ w)) z := by
  rw [trigBetaFactor_def]
  refine (((differentiableAt_const _).div hφ hφz).pow _).mul ?_
  exact ((TauCeti.differentiable_qPochhammerInf_left hq1 _).comp z
      ((differentiableAt_const _).div hφ hφz)).div
    ((TauCeti.differentiable_qPochhammerInf_left hq1 _).comp z
      ((differentiableAt_const _).mul hφ)) hden

private lemma differentiableAt_trigBetaPrefactor {q z : ℂ} (hq0 : q ≠ 0) (hz0 : z ≠ 0) (y : ℤ) :
    DifferentiableAt ℂ
      (fun w : ℂ ↦ (1 - q ^ y * w ^ 2) * (1 - q ^ y * w ^ (-2 : ℤ)) / (q ^ y * w ^ (4 * y))) z :=
  (((differentiableAt_const _).sub
        ((differentiableAt_const _).mul (differentiableAt_id.pow 2))).mul
      ((differentiableAt_const _).sub
        ((differentiableAt_const _).mul (differentiableAt_id.zpow (Or.inl hz0))))).div
    ((differentiableAt_const _).mul (differentiableAt_id.zpow (Or.inl hz0)))
    (mul_ne_zero (zpow_ne_zero _ hq0) (zpow_ne_zero _ hz0))

private lemma trigBetaKernel_differentiableAt {q z : ℂ} {a : Fin 4 → ℂ} (u : Fin 4 → ℤ)
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (ha : ∀ j : Fin 4, ‖a j‖ < 1) (ha0 : ∀ j : Fin 4, a j ≠ 0)
    (y : ℤ) (hz0 : z ≠ 0) (hz1 : ‖z‖ ≤ 1)
    (hpole : ∀ (j : Fin 4) (n : ℕ), z ≠ trigBetaPole q a u y j n) :
    DifferentiableAt ℂ (fun w ↦ w⁻¹ * trigBetaKernel q a u y w) z := by
  have hs1 : ‖q ^ (1 / 2 : ℂ)‖ < 1 := norm_cpow_half_lt_one hq1
  have hker_eq : (fun w ↦ w⁻¹ * trigBetaKernel q a u y w) = fun w ↦
      w⁻¹ * (((1 - q ^ y * w ^ 2) * (1 - q ^ y * w ^ (-2 : ℤ)) / (q ^ y * w ^ (4 * y))) *
        ∏ j : Fin 4, (trigBetaFactor q (u j + y) (a j * w) *
          trigBetaFactor q (u j - y) (a j / w))) :=
    funext fun w ↦ by rw [trigBetaKernel_apply]
  rw [hker_eq]
  refine (differentiableAt_id.inv hz0).mul ((differentiableAt_trigBetaPrefactor hq0 hz0 y).mul ?_)
  refine differentiableAt_prod_finset _ fun j _ ↦ DifferentiableAt.mul ?_ ?_
  · refine differentiableAt_trigBetaFactor hq1 (u j + y)
      ((differentiableAt_const _).mul differentiableAt_id) (mul_ne_zero (ha0 j) hz0) ?_
    refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 ?_
    rw [norm_mul, norm_pow, norm_mul]
    calc ‖q ^ (1 / 2 : ℂ)‖ ^ (u j + y).natAbs * (‖a j‖ * ‖z‖)
        ≤ 1 * (‖a j‖ * 1) := mul_le_mul (pow_le_one₀ (norm_nonneg _) hs1.le)
          (mul_le_mul_of_nonneg_left hz1 (norm_nonneg _)) (by positivity) zero_le_one
      _ < 1 := by simpa using ha j
  · refine differentiableAt_trigBetaFactor hq1 (u j - y)
      ((differentiableAt_const _).div differentiableAt_id hz0) (div_ne_zero (ha0 j) hz0) ?_
    refine TauCeti.qPochhammerInf_ne_zero hq1 fun n hn ↦ hpole j n ?_
    rw [trigBetaPole_def]
    have hdiv : a j * (q ^ (1 / 2 : ℂ)) ^ (u j - y).natAbs * q ^ n / z = 1 := by
      rw [show a j * (q ^ (1 / 2 : ℂ)) ^ (u j - y).natAbs * q ^ n / z =
          (q ^ (1 / 2 : ℂ)) ^ (u j - y).natAbs * (a j / z) * q ^ n by ring]
      exact hn
    exact ((div_eq_one_iff_eq hz0).mp hdiv).symm

private lemma exists_good_inner_radius {q : ℂ} {a : Fin 4 → ℂ} (u : Fin 4 → ℤ)
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (ha0 : ∀ j : Fin 4, a j ≠ 0) (y : ℤ) :
    ∃ r₀ : ℝ, ‖q‖ < r₀ ∧ r₀ < 1 ∧
      ∀ (j : Fin 4) (n N : ℕ), ‖trigBetaPole q a u y j n‖ ≠ r₀ * ‖q‖ ^ N := by
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  let c : Fin 4 → ℝ := fun j ↦ ‖a j * (q ^ (1 / 2 : ℂ)) ^ (u j - y).natAbs‖
  have hcpos : ∀ j : Fin 4, 0 < c j := fun j ↦
    norm_pos_iff.mpr (mul_ne_zero (ha0 j) (pow_ne_zero _ (cpow_half_ne_zero hq0)))
  let bad : Set ℝ :=
    ⋃ j : Fin 4, {r : ℝ | r ∈ Set.Ioo ‖q‖ 1 ∧ ∃ k : ℤ, r = c j * ‖q‖ ^ k}
  have hbad_fin : bad.Finite := by
    refine Set.finite_iUnion fun j ↦ Set.Subsingleton.finite ?_
    rintro r₁ ⟨hr₁, k₁, rfl⟩ r₂ ⟨hr₂, k₂, rfl⟩
    by_contra hne
    have hstep : ∀ {m₁ m₂ : ℤ}, m₁ < m₂ → c j * ‖q‖ ^ m₁ < 1 → ‖q‖ < c j * ‖q‖ ^ m₂ → False := by
      intro m₁ m₂ hlt h1 h2
      have hpow : ‖q‖ ^ m₂ ≤ ‖q‖ * ‖q‖ ^ m₁ := by
        calc ‖q‖ ^ m₂ ≤ ‖q‖ ^ (m₁ + 1) := zpow_le_zpow_right_of_le_one₀ hqpos hq1.le (by omega)
          _ = ‖q‖ * ‖q‖ ^ m₁ := by rw [zpow_add₀ hqpos.ne', zpow_one, mul_comm]
      nlinarith [hcpos j, hpow]
    have hk_ne : k₁ ≠ k₂ := fun h ↦ hne (by rw [h])
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · exact hstep hlt hr₁.2 hr₂.1
    · exact hstep hgt hr₂.2 hr₁.1
  obtain ⟨r₀, hr₀_ioo, hr₀_not⟩ := ((Set.Ioo_infinite hq1).sdiff hbad_fin).nonempty
  refine ⟨r₀, hr₀_ioo.1, hr₀_ioo.2, fun j n N heq ↦ hr₀_not ?_⟩
  refine Set.mem_iUnion.mpr ⟨j, hr₀_ioo, (n : ℤ) - (N : ℤ), ?_⟩
  rw [trigBetaPole_def, norm_mul, norm_pow] at heq
  have h1 : r₀ = c j * ‖q‖ ^ n / ‖q‖ ^ N := (eq_div_iff (pow_ne_zero N hqpos.ne')).mpr heq.symm
  rw [h1, mul_div_assoc, ← zpow_natCast ‖q‖ n, ← zpow_natCast ‖q‖ N, ← zpow_sub₀ hqpos.ne']

private lemma eventually_one_sub_ne_zero {f : ℂ → ℂ} (hf : ContinuousAt f 0) (hf0 : f 0 = 1) :
    ∀ᶠ z in 𝓝 (0 : ℂ), f z ≠ 0 :=
  (hf0 ▸ hf.tendsto).eventually (isOpen_ne.mem_nhds one_ne_zero)

private lemma eventually_shift_cond {q : ℂ} {a : Fin 4 → ℂ} (u : Fin 4 → ℤ)
    (ha0 : ∀ j : Fin 4, a j ≠ 0) (hbal : ‖q‖ < ‖∏ j : Fin 4, a j‖) (y : ℤ) :
    ∃ δ θ : ℝ, 0 < δ ∧ 0 ≤ θ ∧ θ < 1 ∧
      ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ δ →
        (1 - q ^ y * z ^ 2 ≠ 0) ∧
        (1 - q ^ (-y) * z ^ 2 ≠ 0) ∧
        (∀ j : Fin 4, 1 - (q ^ (1 / 2 : ℂ)) ^ (u j + y).natAbs * (a j * z) ≠ 0) ∧
        (∀ j : Fin 4, 1 - q * (q ^ (1 / 2 : ℂ)) ^ (u j - y).natAbs * z / a j ≠ 0) ∧
        (∀ j : Fin 4, 1 - q * z / ((q ^ (1 / 2 : ℂ)) ^ (u j - y).natAbs * a j) ≠ 0) ∧
        ‖trigBetaShiftRatio q a u y z‖ ≤ θ := by
  have hprod_pos : 0 < ‖∏ j : Fin 4, a j‖ :=
    norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ha0 j)
  set L : ℂ := (q / ∏ j : Fin 4, a j) ^ 2
  have hL_lt : ‖L‖ < 1 := by
    have hdiv : ‖q / ∏ j : Fin 4, a j‖ < 1 := by
      rw [norm_div]; exact (div_lt_one hprod_pos).mpr hbal
    rw [norm_pow]; nlinarith [norm_nonneg (q / ∏ j : Fin 4, a j)]
  set θ : ℝ := (1 + ‖L‖) / 2 with hθ_def
  have hθ_nn : 0 ≤ θ := by positivity
  have hθ_lt : θ < 1 := by rw [hθ_def]; linarith
  have hL_lt_θ : ‖L‖ < θ := by rw [hθ_def]; linarith
  have hev_norm : ∀ᶠ z in 𝓝 (0 : ℂ), ‖trigBetaShiftRatio q a u y z‖ < θ :=
    (tendsto_trigBetaShiftRatio_zero (q := q) (a := a) (u := u) y).norm.eventually
      (gt_mem_nhds hL_lt_θ)
  have hev1 : ∀ᶠ z in 𝓝 (0 : ℂ), 1 - q ^ y * z ^ 2 ≠ 0 :=
    eventually_one_sub_ne_zero (by fun_prop) (by simp)
  have hev2 : ∀ᶠ z in 𝓝 (0 : ℂ), 1 - q ^ (-y) * z ^ 2 ≠ 0 :=
    eventually_one_sub_ne_zero (by fun_prop) (by simp)
  have hev3 : ∀ᶠ z in 𝓝 (0 : ℂ),
      ∀ j : Fin 4, 1 - (q ^ (1 / 2 : ℂ)) ^ (u j + y).natAbs * (a j * z) ≠ 0 :=
    eventually_all.mpr fun _ ↦ eventually_one_sub_ne_zero (by fun_prop) (by simp)
  have hev4 : ∀ᶠ z in 𝓝 (0 : ℂ),
      ∀ j : Fin 4, 1 - q * (q ^ (1 / 2 : ℂ)) ^ (u j - y).natAbs * z / a j ≠ 0 :=
    eventually_all.mpr fun _ ↦ eventually_one_sub_ne_zero (by fun_prop) (by simp)
  have hev5 : ∀ᶠ z in 𝓝 (0 : ℂ),
      ∀ j : Fin 4, 1 - q * z / ((q ^ (1 / 2 : ℂ)) ^ (u j - y).natAbs * a j) ≠ 0 :=
    eventually_all.mpr fun _ ↦ eventually_one_sub_ne_zero (by fun_prop) (by simp)
  obtain ⟨ε, hε, hball⟩ :=
    Metric.eventually_nhds_iff.mp (hev1.and (hev2.and (hev3.and (hev4.and (hev5.and hev_norm)))))
  refine ⟨ε / 2, θ, by linarith, hθ_nn, hθ_lt, fun z _ hzδ ↦ ?_⟩
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hball (by rw [dist_zero_right]; linarith)
  exact ⟨c1, c2, c3, c4, c5, c6.le⟩

/-- Existence of a base radius $r_0 \in (|q|, 1)$ such that the shrinking circles
$|z| = r_0 |q|^N$ avoid all simple poles of the desingularized kernel and the inner-circle
contour integrals tend to $0$ as $N \to \infty$. -/
theorem exists_inner_radius_tendsto_zero
    {q : ℂ} {a : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (ha : ∀ j : Fin 4, ‖a j‖ < 1) (ha0 : ∀ j : Fin 4, a j ≠ 0)
    (hbal : ‖q‖ < ‖∏ j : Fin 4, a j‖) (y : ℤ) :
    ∃ r₀ : ℝ, ‖q‖ < r₀ ∧ r₀ < 1 ∧
      (∀ (j : Fin 4) (n N : ℕ), ‖trigBetaPole q a u y j n‖ ≠ r₀ * ‖q‖ ^ N) ∧
      Tendsto (fun N : ℕ ↦
          circleIntegral (fun z ↦ z⁻¹ * trigBetaKernel q a u y z) 0 (r₀ * ‖q‖ ^ N))
        atTop (𝓝 0) := by
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  obtain ⟨r₀, hr₀_gt, hr₀_lt, havoid⟩ := exists_good_inner_radius u hq0 hq1 ha0 y
  obtain ⟨δ, θ, hδ, hθ_nn, hθ_lt, hshift⟩ := eventually_shift_cond u ha0 hbal y
  have hr₀_pos : 0 < r₀ := hqpos.trans hr₀_gt
  have hrN_tendsto : Tendsto (fun N : ℕ ↦ r₀ * ‖q‖ ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).const_mul r₀
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hrN_tendsto.eventually (gt_mem_nhds hδ))
  have hN₀_le : r₀ * ‖q‖ ^ N₀ ≤ δ := (hN₀ N₀ le_rfl).le
  have hcont_base : ContinuousOn (fun z ↦ trigBetaKernel q a u y z)
      (Metric.sphere (0 : ℂ) (r₀ * ‖q‖ ^ N₀)) := by
    intro z hz
    have hzn : ‖z‖ = r₀ * ‖q‖ ^ N₀ := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hzn]; positivity)
    have hz1 : ‖z‖ ≤ 1 := by
      rw [hzn]; exact (mul_le_of_le_one_right hr₀_pos.le (pow_le_one₀ (norm_nonneg _) hq1.le)).trans
        hr₀_lt.le
    have hdiff := trigBetaKernel_differentiableAt u hq0 hq1 ha ha0 y hz0 hz1 fun j n hEq ↦
      havoid j n N₀ (by rw [← hEq, hzn])
    have hev : (fun w ↦ trigBetaKernel q a u y w) =ᶠ[𝓝 z]
        fun w ↦ w * (w⁻¹ * trigBetaKernel q a u y w) := by
      filter_upwards [isOpen_ne.mem_nhds hz0] with w hw using (mul_inv_cancel_left₀ hw _).symm
    exact ((differentiableAt_id.mul hdiff).continuousAt.congr hev.symm).continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) (r₀ * ‖q‖ ^ N₀)).exists_bound_of_continuousOn
    hcont_base
  set B : ℝ := max M 0
  have hbound_k : ∀ k : ℕ, ∀ z : ℂ, ‖z‖ = r₀ * ‖q‖ ^ (N₀ + k) →
      ‖trigBetaKernel q a u y z‖ ≤ B * θ ^ k := by
    intro k
    induction k with
    | zero =>
      intro z hz
      simp only [add_zero, pow_zero, mul_one] at hz ⊢
      exact (hM z (by simpa [Metric.mem_sphere, dist_zero_right] using hz)).trans (le_max_left M 0)
    | succ k ih =>
      intro z hz
      set w : ℂ := z / q
      have hw_norm : ‖w‖ = r₀ * ‖q‖ ^ (N₀ + k) := by
        rw [norm_div, hz, ← add_assoc, pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hqpos.ne']
      have hw_pos : 0 < ‖w‖ := by rw [hw_norm]; positivity
      have hw0 : w ≠ 0 := norm_ne_zero_iff.mp hw_pos.ne'
      have hw_le : ‖w‖ ≤ δ := by
        rw [hw_norm, pow_add, ← mul_assoc]
        exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hq1.le)).trans
          hN₀_le
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hshift w hw_pos hw_le
      rw [(mul_div_cancel₀ z hq0).symm, trigBetaKernel_mul_q hq0 hq1 ha0 hw0 y c1 c2 c3 c4 c5,
        norm_mul, pow_succ]
      calc ‖trigBetaShiftRatio q a u y w‖ * ‖trigBetaKernel q a u y w‖
          ≤ θ * (B * θ ^ k) := mul_le_mul c6 (ih w hw_norm) (norm_nonneg _) hθ_nn
        _ = B * (θ ^ k * θ) := by ring
  refine ⟨r₀, hr₀_gt, hr₀_lt, havoid, ?_⟩
  refine squeeze_zero_norm' (a := fun N ↦ 2 * Real.pi * B * θ ^ (N - N₀)) ?_ ?_
  · refine eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
    set rN : ℝ := r₀ * ‖q‖ ^ N
    have hrN_pos : 0 < rN := by positivity
    have hcirc : ‖circleIntegral (fun z ↦ z⁻¹ * trigBetaKernel q a u y z) 0 rN‖ ≤
        2 * Real.pi * rN * (rN⁻¹ * (B * θ ^ (N - N₀))) := by
      refine circleIntegral.norm_integral_le_of_norm_le_const hrN_pos.le fun z hz ↦ ?_
      have hzn : ‖z‖ = rN := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      rw [norm_mul, norm_inv, hzn]
      exact mul_le_mul_of_nonneg_left
        (hbound_k (N - N₀) z (by rw [hzn, Nat.add_sub_cancel' hN])) (by positivity)
    exact hcirc.trans_eq (by field_simp [hrN_pos.ne'])
  · have hpow : Tendsto (fun N : ℕ ↦ θ ^ (N - N₀)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_nn hθ_lt).comp (tendsto_sub_atTop_nat N₀)
    simpa using hpow.const_mul (2 * Real.pi * B)

end QShiftAndDecay

/-! ### Residue Summability and Contour Expansion -/

section ResidueExpansion

private lemma trigBetaPole_injective {q : ℂ} {a : Fin 4 → ℂ} (u : Fin 4 → ℤ)
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (ha0 : ∀ j : Fin 4, a j ≠ 0)
    (hgen : ∀ j k : Fin 4, j ≠ k → ∀ m : ℤ, a j / a k ≠ (q ^ (1 / 2 : ℂ)) ^ m) (y : ℤ) :
    Function.Injective (fun p : Fin 4 × ℕ ↦ trigBetaPole q a u y p.1 p.2) := by
  set s : ℂ := q ^ (1 / 2 : ℂ)
  have hs0 : s ≠ 0 := cpow_half_ne_zero hq0
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  rintro ⟨j, n⟩ ⟨k, m⟩ hEq
  simp only [trigBetaPole_def] at hEq
  by_cases hjk : j = k
  · subst hjk
    have hqn : q ^ n = q ^ m := mul_left_cancel₀ (mul_ne_zero (ha0 j) (pow_ne_zero _ hs0)) hEq
    have hnorm : ‖q‖ ^ n = ‖q‖ ^ m := by
      have := congrArg norm hqn; simpa [norm_pow] using this
    have hnm : n = m := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (pow_lt_pow_right_of_lt_one₀ hqpos hq1 hlt).ne' hnorm
      · exact (pow_lt_pow_right_of_lt_one₀ hqpos hq1 hgt).ne hnorm
    exact Prod.ext rfl hnm
  · exfalso
    have hdiv : a j / a k =
        s ^ ((u k - y).natAbs + 2 * (m : ℤ) - (u j - y).natAbs - 2 * (n : ℤ)) := by
      have hqm : q ^ m = s ^ (2 * (m : ℤ)) := by rw [cpow_half_two_mul, zpow_natCast]
      have hqn : q ^ n = s ^ (2 * (n : ℤ)) := by rw [cpow_half_two_mul, zpow_natCast]
      have h1 : a j * s ^ ((u j - y).natAbs + 2 * (n : ℤ)) =
          a k * s ^ ((u k - y).natAbs + 2 * (m : ℤ)) := by
        rw [zpow_add₀ hs0, zpow_add₀ hs0, zpow_natCast, zpow_natCast, ← hqn, ← hqm,
          ← mul_assoc, ← mul_assoc]
        exact hEq
      have hsp0 : s ^ ((u j - y).natAbs + 2 * (n : ℤ)) ≠ 0 := zpow_ne_zero _ hs0
      rw [div_eq_iff (ha0 k),
        show ((u k - y).natAbs : ℤ) + 2 * (m : ℤ) - (u j - y).natAbs - 2 * (n : ℤ) =
          ((u k - y).natAbs + 2 * (m : ℤ)) - ((u j - y).natAbs + 2 * (n : ℤ)) by ring,
        zpow_sub₀ hs0, div_mul_eq_mul_div]
      exact (eq_div_iff hsp0).mpr (by simpa [mul_comm, mul_left_comm, mul_assoc] using h1)
    exact hgen j k hjk _ hdiv

private lemma qPochhammer_qpow_neg_ne_zero {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (n : ℕ) :
    TauCeti.qPochhammer (q ^ (-(n : ℤ))) q n ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro k hk hEq
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have h1 : ‖q ^ (-(n : ℤ)) * q ^ k‖ = 1 := by rw [hEq, norm_one]
  rw [← zpow_natCast q k, ← zpow_add₀ hq0, norm_zpow] at h1
  have hlt : 1 < ‖q‖ ^ (-(n : ℤ) + (k : ℤ)) := by
    have hneg : (-(n : ℤ) + (k : ℤ)) = -((n - k : ℕ) : ℤ) := by omega
    rw [hneg, zpow_neg, zpow_natCast]
    exact (one_lt_inv₀ (pow_pos hqpos _)).mpr (pow_lt_one₀ (norm_nonneg _) hq1 (by omega))
  linarith

private lemma trigBetaResidue_succ_eq_shiftRatio_mul {q : ℂ} {a : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (ha0 : ∀ j : Fin 4, a j ≠ 0) (y : ℤ) (j : Fin 4) (n : ℕ)
    (h1 : 1 - q ^ y * (trigBetaPole q a u y j n) ^ 2 ≠ 0)
    (h2 : 1 - q ^ (-y) * (trigBetaPole q a u y j n) ^ 2 ≠ 0)
    (h3 : ∀ i : Fin 4,
      1 - (q ^ (1 / 2 : ℂ)) ^ (u i + y).natAbs * (a i * trigBetaPole q a u y j n) ≠ 0)
    (h4 : ∀ i : Fin 4,
      1 - q * (q ^ (1 / 2 : ℂ)) ^ (u i - y).natAbs * trigBetaPole q a u y j n / a i ≠ 0)
    (h5 : ∀ i : Fin 4,
      1 - q * trigBetaPole q a u y j n / ((q ^ (1 / 2 : ℂ)) ^ (u i - y).natAbs * a i) ≠ 0) :
    trigBetaResidue q a u y j (n + 1) =
      trigBetaShiftRatio q a u y (trigBetaPole q a u y j n) * trigBetaResidue q a u y j n := by
  set s : ℂ := q ^ (1 / 2 : ℂ)
  have hs0 : s ≠ 0 := cpow_half_ne_zero hq0
  set z0 : ℂ := trigBetaPole q a u y j n
  have hz0 : z0 ≠ 0 := trigBetaPole_ne_zero hq0 ha0 y j n
  have hz1 : trigBetaPole q a u y j (n + 1) = q * z0 := by
    simp only [z0, trigBetaPole_def, pow_succ]; ring
  rw [trigBetaResidue_def, trigBetaResidue_def, trigBetaShiftRatio_eq_prod_pairRatio hq0 y z0]
  dsimp only
  rw [hz1, trigBetaPrefactor_shift hq0 hz0 y h1 h2]
  have hres_shift :
      ((-(s) / (a j / (q * z0))) ^ (-(u j - y)).toNat *
        (TauCeti.qPochhammerInf (q * s ^ (u j - y).natAbs / (a j / (q * z0))) q /
          (TauCeti.qPochhammer (q ^ (-((n + 1 : ℕ) : ℤ))) q (n + 1) *
            TauCeti.qPochhammerInf q q))) =
      (q ^ ((-(u j - y)).toNat : ℤ) /
        ((1 - q * s ^ (u j - y).natAbs / (a j / z0)) *
          (1 - s ^ (u j - y).natAbs * (a j / z0) / q))) *
      ((-(s) / (a j / z0)) ^ (-(u j - y)).toNat *
        (TauCeti.qPochhammerInf (q * s ^ (u j - y).natAbs / (a j / z0)) q /
          (TauCeti.qPochhammer (q ^ (-(n : ℤ))) q n * TauCeti.qPochhammerInf q q))) := by
    have hpow : (-s / (a j / (q * z0))) ^ (-(u j - y)).toNat =
        q ^ ((-(u j - y)).toNat : ℤ) * (-s / (a j / z0)) ^ (-(u j - y)).toNat := by
      rw [show -s / (a j / (q * z0)) = q * (-s / (a j / z0)) by field_simp [ha0 j, hq0, hz0],
        mul_pow, zpow_natCast]
    have hnum_arg : q * s ^ (u j - y).natAbs / (a j / (q * z0)) =
        (q * s ^ (u j - y).natAbs / (a j / z0)) * q := by field_simp [ha0 j, hq0, hz0]
    have hnum_shift := TauCeti.qPochhammerInf_eq_mul_shift hq1
      (q * s ^ (u j - y).natAbs / (a j / z0))
    have h4j : 1 - q * s ^ (u j - y).natAbs / (a j / z0) ≠ 0 := by
      simpa [div_div_eq_mul_div, mul_div_assoc] using h4 j
    have hnum : TauCeti.qPochhammerInf (q * s ^ (u j - y).natAbs / (a j / (q * z0))) q =
        TauCeti.qPochhammerInf (q * s ^ (u j - y).natAbs / (a j / z0)) q /
          (1 - q * s ^ (u j - y).natAbs / (a j / z0)) := by
      rw [hnum_arg]; exact (eq_div_iff_mul_eq h4j).mpr (by rw [mul_comm]; exact hnum_shift.symm)
    have hqstep : q ^ (-((n + 1 : ℕ) : ℤ)) * q = q ^ (-(n : ℤ)) := by
      rw [← zpow_add_one₀ hq0]; congr 1; push_cast; ring
    have hden_arg : s ^ (u j - y).natAbs * (a j / z0) / q = q ^ (-((n + 1 : ℕ) : ℤ)) := by
      rw [show z0 = a j * s ^ (u j - y).natAbs * q ^ n from trigBetaPole_def q a u y j n,
        zpow_neg, zpow_natCast, pow_succ]
      have hsm0 : s ^ (u j - y).natAbs ≠ 0 := pow_ne_zero _ hs0
      have hqn0 : q ^ n ≠ 0 := pow_ne_zero _ hq0
      field_simp [ha0 j, hsm0, hq0, hqn0]
    have hden_shift : TauCeti.qPochhammer (q ^ (-((n + 1 : ℕ) : ℤ))) q (n + 1) =
        (1 - s ^ (u j - y).natAbs * (a j / z0) / q) * TauCeti.qPochhammer (q ^ (-(n : ℤ))) q n := by
      rw [TauCeti.qPochhammer_succ', hqstep, hden_arg]
    rw [hpow, hnum, hden_shift]
    set c1 : ℂ := 1 - q * s ^ (u j - y).natAbs / (a j / z0)
    set c2 : ℂ := 1 - s ^ (u j - y).natAbs * (a j / z0) / q
    set N : ℂ := TauCeti.qPochhammerInf (q * s ^ (u j - y).natAbs / (a j / z0)) q
    set D : ℂ := TauCeti.qPochhammer (q ^ (-(n : ℤ))) q n * TauCeti.qPochhammerInf q q
    rw [show c2 * TauCeti.qPochhammer (q ^ (-(n : ℤ))) q n * TauCeti.qPochhammerInf q q =
        c2 * D by ring, div_div, show c1 * (c2 * D) = (c1 * c2) * D by ring,
      show N / ((c1 * c2) * D) = (1 / (c1 * c2)) * (N / D) by
        rw [one_div_mul_eq_div, div_div, mul_comm D (c1 * c2)]]
    ring
  have hj_plus : trigBetaFactor q (u j + y) (a j * (q * z0)) =
      q ^ (-((-(u j + y)).toNat : ℤ)) *
        (1 - s ^ (u j + y).natAbs / (a j * z0)) *
        (1 - s ^ (u j + y).natAbs * (a j * z0)) *
        trigBetaFactor q (u j + y) (a j * z0) := by
    rw [show a j * (q * z0) = q * (a j * z0) by ring]
    exact trigBetaFactor_mul_q hq0 hq1 (u j + y) (h3 j)
  have hprod_erase : ∏ i ∈ Finset.univ.erase j,
        (trigBetaFactor q (u i + y) (a i * (q * z0)) *
          trigBetaFactor q (u i - y) (a i / (q * z0))) =
      (∏ i ∈ Finset.univ.erase j, trigBetaPairRatio q (a i) (u i) y z0) *
        ∏ i ∈ Finset.univ.erase j,
          (trigBetaFactor q (u i + y) (a i * z0) * trigBetaFactor q (u i - y) (a i / z0)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦
      trigBetaPair_mul_q hq0 hq1 (ha0 i) hz0 (u i) y (h3 i) (h4 i) (h5 i)
  rw [hres_shift, hj_plus, hprod_erase,
    ← Finset.mul_prod_erase Finset.univ (fun i ↦ trigBetaPairRatio q (a i) (u i) y z0)
      (Finset.mem_univ j),
    ← trigBetaPair_shift_coeff hq0 (ha0 j) hz0 (u j) y]
  dsimp only [s, z0]
  ring

/-- Absolute summability of the simple-pole residue series `QCalculus.trigBetaResidue` for each
pole tower $j \in \{0, 1, 2, 3\}$. -/
theorem summable_norm_trigBetaResidue
    {q : ℂ} {a : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (ha0 : ∀ j : Fin 4, a j ≠ 0)
    (hbal : ‖q‖ < ‖∏ j : Fin 4, a j‖) (y : ℤ) (j : Fin 4) :
    Summable (fun n : ℕ ↦ ‖trigBetaResidue q a u y j n‖) := by
  obtain ⟨δ, θ, hδ, hθ_nn, hθ_lt, hshift⟩ := eventually_shift_cond u ha0 hbal y
  have hpole_tendsto : Tendsto (fun n : ℕ ↦ ‖trigBetaPole q a u y j n‖) atTop (𝓝 0) := by
    have hrew : (fun n : ℕ ↦ ‖trigBetaPole q a u y j n‖) =
        fun n : ℕ ↦ ‖a j * (q ^ (1 / 2 : ℂ)) ^ (u j - y).natAbs‖ * ‖q‖ ^ n := by
      funext n; rw [trigBetaPole_def, norm_mul, norm_pow]
    rw [hrew]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).const_mul _
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hpole_tendsto.eventually (gt_mem_nhds hδ))
  have hbound : ∀ k : ℕ, ‖trigBetaResidue q a u y j (N₀ + k)‖ ≤
      ‖trigBetaResidue q a u y j N₀‖ * θ ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hpos : 0 < ‖trigBetaPole q a u y j (N₀ + k)‖ :=
        norm_pos_iff.mpr (trigBetaPole_ne_zero hq0 ha0 y j (N₀ + k))
      have hle : ‖trigBetaPole q a u y j (N₀ + k)‖ ≤ δ := (hN₀ (N₀ + k) (Nat.le_add_right _ _)).le
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hshift _ hpos hle
      rw [← add_assoc, trigBetaResidue_succ_eq_shiftRatio_mul hq0 hq1 ha0 y j (N₀ + k)
          c1 c2 c3 c4 c5, norm_mul, pow_succ]
      calc ‖trigBetaShiftRatio q a u y (trigBetaPole q a u y j (N₀ + k))‖ *
            ‖trigBetaResidue q a u y j (N₀ + k)‖
          ≤ θ * (‖trigBetaResidue q a u y j N₀‖ * θ ^ k) :=
            mul_le_mul c6 ih (norm_nonneg _) hθ_nn
        _ = ‖trigBetaResidue q a u y j N₀‖ * (θ ^ k * θ) := by ring
  rw [← summable_nat_add_iff N₀]
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ by rw [add_comm]; exact hbound k)
    ((summable_geometric_of_lt_one hθ_nn hθ_lt).mul_left _)

private lemma trigBetaKernel_simplePole_at_pole {q : ℂ} {a : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (ha : ∀ i : Fin 4, ‖a i‖ < 1) (ha0 : ∀ i : Fin 4, a i ≠ 0)
    (hgen : ∀ i k : Fin 4, i ≠ k → ∀ m : ℤ, a i / a k ≠ (q ^ (1 / 2 : ℂ)) ^ m)
    (y : ℤ) (j : Fin 4) (n : ℕ) :
    ∃ g : ℂ → ℂ, ContinuousAt g (trigBetaPole q a u y j n) ∧
      ∀ᶠ z in 𝓝[≠] (trigBetaPole q a u y j n),
        z⁻¹ * trigBetaKernel q a u y z -
          trigBetaResidue q a u y j n / (z - trigBetaPole q a u y j n) = g z := by
  set s : ℂ := q ^ (1 / 2 : ℂ)
  have hs0 : s ≠ 0 := cpow_half_ne_zero hq0
  have hs1 : ‖s‖ < 1 := norm_cpow_half_lt_one hq1
  set z0 : ℂ := trigBetaPole q a u y j n
  have hz0 : z0 ≠ 0 := trigBetaPole_ne_zero hq0 ha0 y j n
  have hz0_lt : ‖z0‖ < 1 := norm_trigBetaPole_lt_one hq1 ha y j n
  let h : ℂ → ℂ := fun z ↦
    ((1 - q ^ y * z ^ 2) * (1 - q ^ y * z ^ (-2 : ℤ)) / (q ^ y * z ^ (4 * y))) *
      ((-(s) / (a j / z)) ^ (-(u j - y)).toNat *
        (TauCeti.qPochhammerInf (q * s ^ (u j - y).natAbs / (a j / z)) q /
          (TauCeti.qPochhammer (s ^ (u j - y).natAbs * (a j / z)) q n *
            TauCeti.qPochhammerInf (q * (z0 / z)) q))) *
      trigBetaFactor q (u j + y) (a j * z) *
      ∏ i ∈ Finset.univ.erase j,
        (trigBetaFactor q (u i + y) (a i * z) * trigBetaFactor q (u i - y) (a i / z))
  have hw0 : s ^ (u j - y).natAbs * (a j / z0) = q ^ (-(n : ℤ)) := by
    rw [show z0 = a j * s ^ (u j - y).natAbs * q ^ n from trigBetaPole_def q a u y j n,
      zpow_neg, zpow_natCast]
    field_simp [ha0 j, pow_ne_zero (u j - y).natAbs hs0, pow_ne_zero n hq0]
  have hval : h z0 = trigBetaResidue q a u y j n := by
    rw [trigBetaResidue_def]; dsimp only [h]; rw [hw0, div_self hz0, mul_one]
  have hdiff_h : DifferentiableAt ℂ h z0 := by
    have haj_div : DifferentiableAt ℂ (fun z : ℂ ↦ a j / z) z0 :=
      (differentiableAt_const (a j)).div differentiableAt_id hz0
    have hqp_diff : DifferentiableAt ℂ
        (fun z ↦ TauCeti.qPochhammer (s ^ (u j - y).natAbs * (a j / z)) q n) z0 := by
      have heq : (fun z ↦ TauCeti.qPochhammer (s ^ (u j - y).natAbs * (a j / z)) q n) =
          fun z ↦ ∏ k ∈ Finset.range n, (1 - (s ^ (u j - y).natAbs * (a j / z)) * q ^ k) :=
        funext fun z ↦ TauCeti.qPochhammer_def _ _ _
      rw [heq]
      exact differentiableAt_prod_finset _ fun k _ ↦
        (differentiableAt_const (1 : ℂ)).sub
          (((differentiableAt_const _).mul haj_div).mul (differentiableAt_const _))
    have hden_j : TauCeti.qPochhammer (s ^ (u j - y).natAbs * (a j / z0)) q n *
        TauCeti.qPochhammerInf (q * (z0 / z0)) q ≠ 0 := by
      rw [hw0, div_self hz0, mul_one]
      exact mul_ne_zero (qPochhammer_qpow_neg_ne_zero hq0 hq1 n)
        (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 hq1)
    have hplus_diff : ∀ i : Fin 4, DifferentiableAt ℂ
        (fun z ↦ trigBetaFactor q (u i + y) (a i * z)) z0 := fun i ↦ by
      refine differentiableAt_trigBetaFactor hq1 (u i + y)
        ((differentiableAt_const _).mul differentiableAt_id) (mul_ne_zero (ha0 i) hz0) ?_
      refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 ?_
      rw [norm_mul, norm_pow, norm_mul]
      calc ‖s‖ ^ (u i + y).natAbs * (‖a i‖ * ‖z0‖)
          ≤ 1 * (‖a i‖ * 1) := mul_le_mul (pow_le_one₀ (norm_nonneg _) hs1.le)
            (mul_le_mul_of_nonneg_left hz0_lt.le (norm_nonneg _)) (by positivity) zero_le_one
        _ < 1 := by simpa using ha i
    have hmid_diff : DifferentiableAt ℂ
        (fun z ↦ (-(s) / (a j / z)) ^ (-(u j - y)).toNat *
          (TauCeti.qPochhammerInf (q * s ^ (u j - y).natAbs / (a j / z)) q /
            (TauCeti.qPochhammer (s ^ (u j - y).natAbs * (a j / z)) q n *
              TauCeti.qPochhammerInf (q * (z0 / z)) q))) z0 := by
      refine (((differentiableAt_const _).div haj_div (div_ne_zero (ha0 j) hz0)).pow _).mul ?_
      exact ((TauCeti.differentiable_qPochhammerInf_left hq1 _).comp z0
          ((differentiableAt_const _).div haj_div (div_ne_zero (ha0 j) hz0))).div
        (hqp_diff.mul ((TauCeti.differentiable_qPochhammerInf_left hq1 _).comp z0
          ((differentiableAt_const _).mul
            ((differentiableAt_const z0).div differentiableAt_id hz0)))) hden_j
    have herase_diff : DifferentiableAt ℂ
        (fun z ↦ ∏ i ∈ Finset.univ.erase j,
          (trigBetaFactor q (u i + y) (a i * z) * trigBetaFactor q (u i - y) (a i / z))) z0 := by
      refine differentiableAt_prod_finset _ fun i hi ↦ (hplus_diff i).mul ?_
      refine differentiableAt_trigBetaFactor hq1 (u i - y)
        ((differentiableAt_const (a i)).div differentiableAt_id hz0) (div_ne_zero (ha0 i) hz0) ?_
      refine TauCeti.qPochhammerInf_ne_zero hq1 fun m hm ↦ ?_
      have hdiv : a i * s ^ (u i - y).natAbs * q ^ m / z0 = 1 := by
        calc a i * s ^ (u i - y).natAbs * q ^ m / z0
            = (q ^ (1 / 2 : ℂ)) ^ (u i - y).natAbs * (a i / z0) * q ^ m := by
                dsimp only [s]; ring
          _ = 1 := hm
      have hpeq : trigBetaPole q a u y i m = trigBetaPole q a u y j n := by
        rw [trigBetaPole_def]; exact (div_eq_one_iff_eq hz0).mp hdiv
      exact Finset.ne_of_mem_erase hi
        (congrArg Prod.fst (trigBetaPole_injective u hq0 hq1 ha0 hgen y
          (a₁ := (i, m)) (a₂ := (j, n)) hpeq))
    exact (((differentiableAt_trigBetaPrefactor hq0 hz0 y).mul hmid_diff).mul
      (hplus_diff j)).mul herase_diff
  refine ⟨dslope h z0, continuousAt_dslope_same.mpr hdiff_h, ?_⟩
  have hne0 : ∀ᶠ z in 𝓝[≠] z0, z ≠ 0 := nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz0)
  filter_upwards [hne0, self_mem_nhdsWithin] with z hz_ne0 hz_nez0
  have hker_eq : z⁻¹ * trigBetaKernel q a u y z = h z / (z - z0) := by
    rw [trigBetaKernel_apply,
      ← Finset.mul_prod_erase Finset.univ
        (fun i ↦ trigBetaFactor q (u i + y) (a i * z) * trigBetaFactor q (u i - y) (a i / z))
        (Finset.mem_univ j),
      trigBetaFactor_apply q (u j - y) (a j / z)]
    have hsplit : TauCeti.qPochhammerInf (s ^ (u j - y).natAbs * (a j / z)) q =
        TauCeti.qPochhammer (s ^ (u j - y).natAbs * (a j / z)) q n *
          ((1 - z0 / z) * TauCeti.qPochhammerInf (q * (z0 / z)) q) := by
      rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 _ n,
        TauCeti.qPochhammerInf_eq_mul_shift hq1]
      have harg : s ^ (u j - y).natAbs * (a j / z) * q ^ n = z0 / z := by
        rw [show z0 = a j * s ^ (u j - y).natAbs * q ^ n from trigBetaPole_def q a u y j n]; ring
      rw [harg, mul_comm (z0 / z) q]
    rw [hsplit, show 1 - z0 / z = (z - z0) / z by field_simp [hz_ne0]]
    dsimp only [h]
    set N := TauCeti.qPochhammerInf (q * s ^ (u j - y).natAbs / (a j / z)) q
    set D := TauCeti.qPochhammer (s ^ (u j - y).natAbs * (a j / z)) q n *
      TauCeti.qPochhammerInf (q * (z0 / z)) q
    have hD_rew : TauCeti.qPochhammer (s ^ (u j - y).natAbs * (a j / z)) q n *
        ((z - z0) / z * TauCeti.qPochhammerInf (q * (z0 / z)) q) = ((z - z0) / z) * D := by ring
    have hND : N / ((z - z0) / z * D) = (z / (z - z0)) * (N / D) := by
      rw [div_mul_eq_div_div_swap, div_div_eq_mul_div]; ring
    rw [hD_rew, hND]
    dsimp only [s]
    field_simp [hz_ne0, sub_ne_zero.mpr hz_nez0]
  rw [dslope_of_ne _ hz_nez0, slope_def_field, ← hval, hker_eq, ← sub_div]

/-- Residue expansion of the $y$-th unit-circle contour summand `QCalculus.trigBetaKernelTerm`
under generic parameter separation. -/
theorem trigBetaKernelTerm_eq_tsum_residues
    {q : ℂ} {a : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (ha : ∀ j : Fin 4, ‖a j‖ < 1) (ha0 : ∀ j : Fin 4, a j ≠ 0)
    (hbal : ‖q‖ < ‖∏ j : Fin 4, a j‖)
    (hgen : ∀ j k : Fin 4, j ≠ k → ∀ m : ℤ, a j / a k ≠ (q ^ (1 / 2 : ℂ)) ^ m)
    (y : ℤ) :
    trigBetaKernelTerm q a u y =
      (1 / 2 : ℂ) * ∑ j : Fin 4, ∑' n : ℕ, trigBetaResidue q a u y j n := by
  classical
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hs1 : ‖q ^ (1 / 2 : ℂ)‖ < 1 := norm_cpow_half_lt_one hq1
  obtain ⟨r₀, hr₀_gt, hr₀_lt, havoid, hinner⟩ :=
    exists_inner_radius_tendsto_zero (u := u) hq0 hq1 ha ha0 hbal y
  have hr₀_pos : 0 < r₀ := hqpos.trans hr₀_gt
  have hinj := trigBetaPole_injective u hq0 hq1 ha0 hgen y
  let res : ℂ → ℂ := fun z ↦
    if h : ∃ p : Fin 4 × ℕ, trigBetaPole q a u y p.1 p.2 = z
    then trigBetaResidue q a u y h.choose.1 h.choose.2
    else 0
  have hres_at : ∀ (j : Fin 4) (n : ℕ),
      res (trigBetaPole q a u y j n) = trigBetaResidue q a u y j n := fun j n ↦ by
    have hex : ∃ p : Fin 4 × ℕ, trigBetaPole q a u y p.1 p.2 = trigBetaPole q a u y j n :=
      ⟨(j, n), rfl⟩
    have hite : res (trigBetaPole q a u y j n) =
        trigBetaResidue q a u y hex.choose.1 hex.choose.2 := by
      dsimp only [res]; split_ifs; rfl
    have hpair : hex.choose = (j, n) := hinj (a₁ := hex.choose) (a₂ := (j, n)) hex.choose_spec
    rw [hite, hpair]
  let idx : ℕ → Fin 4 → Finset ℕ := fun N j ↦
    (Finset.range (N + 1)).filter fun n ↦ r₀ * ‖q‖ ^ N < ‖trigBetaPole q a u y j n‖
  let S : ℕ → Finset ℂ := fun N ↦
    Finset.univ.biUnion fun j : Fin 4 ↦ (idx N j).image (trigBetaPole q a u y j)
  have hannulus_eq : ∀ N : ℕ,
      (∮ z in C(0, 1), z⁻¹ * trigBetaKernel q a u y z) -
        (∮ z in C(0, r₀ * ‖q‖ ^ N), z⁻¹ * trigBetaKernel q a u y z) =
        2 * Real.pi * Complex.I * ∑ j : Fin 4, ∑ n ∈ idx N j, trigBetaResidue q a u y j n := by
    intro N
    set rN : ℝ := r₀ * ‖q‖ ^ N
    have hrN_pos : 0 < rN := by positivity
    have hrN_lt : rN < 1 :=
      (mul_le_of_le_one_right hr₀_pos.le (pow_le_one₀ (norm_nonneg _) hq1.le)).trans_lt hr₀_lt
    have hSN : ∀ p ∈ S N, rN < ‖p‖ ∧ ‖p‖ < 1 := by
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨j, _, hmem⟩
      rcases Finset.mem_image.mp hmem with ⟨n, hn, rfl⟩
      exact ⟨(Finset.mem_filter.mp hn).2, norm_trigBetaPole_lt_one hq1 ha y j n⟩
    have hdiff_off : ∀ z ∈ (Metric.closedBall (0 : ℂ) 1 \ Metric.ball (0 : ℂ) rN) \ (S N : Set ℂ),
        DifferentiableAt ℂ (fun w ↦ w⁻¹ * trigBetaKernel q a u y w) z := by
      rintro z ⟨⟨hz1, hzr⟩, hzS⟩
      have hz_le1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz1
      have hz_ger : rN ≤ ‖z‖ := by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hzr
      have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hrN_pos.trans_le hz_ger).ne'
      refine trigBetaKernel_differentiableAt u hq0 hq1 ha ha0 y hz0 hz_le1 fun j n hEq ↦ hzS ?_
      have hgt : rN < ‖trigBetaPole q a u y j n‖ :=
        lt_of_le_of_ne (hEq ▸ hz_ger) (havoid j n N).symm
      have hn_lt : n < N + 1 := by
        by_contra hge
        have h1 : ‖trigBetaPole q a u y j n‖ < ‖q‖ ^ (N + 1) := by
          rw [trigBetaPole_def, norm_mul, norm_mul, norm_pow, norm_pow]
          have h2 : ‖a j‖ * ‖q ^ (1 / 2 : ℂ)‖ ^ (u j - y).natAbs < 1 :=
            (mul_le_of_le_one_right (norm_nonneg _)
              (pow_le_one₀ (norm_nonneg _) hs1.le)).trans_lt (ha j)
          calc ‖a j‖ * ‖q ^ (1 / 2 : ℂ)‖ ^ (u j - y).natAbs * ‖q‖ ^ n
              < 1 * ‖q‖ ^ n := mul_lt_mul_of_pos_right h2 (pow_pos hqpos n)
            _ = ‖q‖ ^ n := one_mul _
            _ ≤ ‖q‖ ^ (N + 1) := pow_le_pow_of_le_one (norm_nonneg _) hq1.le (by omega)
        have h3 : ‖q‖ ^ (N + 1) < rN := by
          rw [pow_succ']; exact mul_lt_mul_of_pos_right hr₀_gt (pow_pos hqpos N)
        linarith
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
        Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn_lt, hgt⟩,
          hEq.symm⟩⟩)
    have hpole : ∀ p ∈ S N, ∃ g : ℂ → ℂ, ContinuousAt g p ∧
        ∀ᶠ z in 𝓝[≠] p, z⁻¹ * trigBetaKernel q a u y z - res p / (z - p) = g z := by
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨j, _, hmem⟩
      rcases Finset.mem_image.mp hmem with ⟨n, _, rfl⟩
      rw [hres_at j n]
      exact trigBetaKernel_simplePole_at_pole hq0 hq1 ha ha0 hgen y j n
    rw [circleIntegral_sub_eq_sum_simplePole_of_annulus hrN_pos hrN_lt (S N) hSN res
      (fun z hz ↦ (hdiff_off z hz).continuousAt.continuousWithinAt)
      (fun z ⟨⟨hz1, hzr⟩, hzS⟩ ↦ hdiff_off z
        ⟨⟨Metric.ball_subset_closedBall hz1, fun h ↦ hzr (Metric.ball_subset_closedBall h)⟩, hzS⟩)
      hpole]
    congr 1
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hinj_j : Set.InjOn (trigBetaPole q a u y j) (idx N j : Set ℕ) :=
        fun m _ k _ hmk ↦ congrArg Prod.snd (hinj (a₁ := (j, m)) (a₂ := (j, k)) hmk)
      rw [Finset.sum_image hinj_j]
      exact Finset.sum_congr rfl fun n _ ↦ hres_at j n
    · intro j _ k _ hjk
      refine Finset.disjoint_left.mpr fun z hzj hzk ↦ ?_
      rcases Finset.mem_image.mp hzj with ⟨n, _, rfl⟩
      rcases Finset.mem_image.mp hzk with ⟨m, _, hEq⟩
      exact hjk (congrArg Prod.fst (hinj (a₁ := (j, n)) (a₂ := (k, m)) hEq.symm))
  have hlhs_tendsto : Tendsto
      (fun N : ℕ ↦ (∮ z in C(0, 1), z⁻¹ * trigBetaKernel q a u y z) -
        (∮ z in C(0, r₀ * ‖q‖ ^ N), z⁻¹ * trigBetaKernel q a u y z))
      atTop (𝓝 (∮ z in C(0, 1), z⁻¹ * trigBetaKernel q a u y z)) := by
    simpa using tendsto_const_nhds.sub hinner
  have hrhs_tendsto : Tendsto
      (fun N : ℕ ↦ 2 * Real.pi * Complex.I *
        ∑ j : Fin 4, ∑ n ∈ idx N j, trigBetaResidue q a u y j n)
      atTop (𝓝 (2 * Real.pi * Complex.I *
        ∑ j : Fin 4, ∑' n : ℕ, trigBetaResidue q a u y j n)) := by
    refine Tendsto.const_mul _ (tendsto_sum_finset_atTop Finset.univ fun j _ ↦ ?_)
    have hsum : Summable (fun n : ℕ ↦ trigBetaResidue q a u y j n) :=
      (summable_norm_trigBetaResidue hq0 hq1 ha0 hbal y j).of_norm
    refine hsum.hasSum.comp ?_
    change Tendsto (fun N ↦ idx N j) atTop atTop
    rw [Filter.tendsto_atTop]
    intro s
    have hrN_tendsto : Tendsto (fun N : ℕ ↦ r₀ * ‖q‖ ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).const_mul r₀
    have hev_each : ∀ n ∈ s, ∀ᶠ N in atTop, n ∈ idx N j := fun n _ ↦ by
      have hpos : 0 < ‖trigBetaPole q a u y j n‖ :=
        norm_pos_iff.mpr (trigBetaPole_ne_zero hq0 ha0 y j n)
      filter_upwards [hrN_tendsto.eventually (gt_mem_nhds hpos),
        eventually_atTop.mpr ⟨n, fun N hN ↦ Nat.lt_succ_of_le hN⟩] with N h1 h2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2, h1⟩
    exact ((Filter.eventually_all_finset s).mpr hev_each).mono fun N hN ↦ Finset.subset_iff.mpr hN
  have hcirc_eq : (∮ z in C(0, 1), z⁻¹ * trigBetaKernel q a u y z) =
      2 * Real.pi * Complex.I * ∑ j : Fin 4, ∑' n : ℕ, trigBetaResidue q a u y j n :=
    tendsto_nhds_unique hlhs_tendsto (by simpa only [← hannulus_eq] using hrhs_tendsto)
  rw [trigBetaKernelTerm_def, hcirc_eq]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp [hpi, Complex.I_ne_zero]
  norm_num

end ResidueExpansion

end QCalculus
