/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.HirotaBilinear.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Logarithmic and Bell Derivative Identities for Hirota Bilinear Operators

Establishes the second-order logarithmic identity, fourth-order Hirota–Bell identity, and
fifth-order differentiated potential–bilinear reduction on open planar `C^k` positivity domains
and open ambient `C^k` positivity domains, together with their `hirotaCoord` specializations.

## Main declarations

* `HirotaBilinear.iterSliceDeriv_const_mul`:
  unconditional constant-factor pulling out of `iterSliceDeriv`.
* `HirotaBilinear.hirota_pair_div_eq_lineDeriv_div`, `HirotaBilinear.hirota_pair_div_eq_log`:
  second-order logarithmic identities
  `D_{u, v}(ξ · ξ)(p) / (2 ξ(p)^2) = D_v(D_u ξ / ξ)(p) = D_{u, v}(ln ξ)(p)`.
* `HirotaBilinear.hirota_four_uuuv_div_eq_log`:
  fourth-order Hirota–Bell identity
  `D_{u, u, u, v}(ξ · ξ)(p) / (2 ξ(p)^2) =`
  `D_{u, u, u, v}(ln ξ)(p) + 6 D_{u, u}(ln ξ)(p) D_{u, v}(ln ξ)(p)`.
* `HirotaBilinear.lineDeriv_hirota_four_uuuv_div_eq`, `HirotaBilinear.hirota_potential_fourth`:
  fifth-order differentiated potential–bilinear identities for `w = D_u(ln ξ)` and
  `W = (6 / ρ) w`.
* `HirotaBilinear.hirota_pair_div_eq_log_of_contDiffOn`,
  `HirotaBilinear.hirota_four_uuuv_div_eq_log_of_contDiffOn`,
  `HirotaBilinear.hirota_potential_fourth_of_contDiffOn`,
  `HirotaBilinear.hirotaCoord_pair_div_eq_log_of_contDiffOn`,
  `HirotaBilinear.hirotaCoord_four_uuuv_div_eq_log_of_contDiffOn`,
  `HirotaBilinear.hirotaCoord_potential_fourth_of_contDiffOn`:
  open-set `ContDiffOn` and coordinate specializations for nonlinear dispersive PDEs.

## References

* Wen-Hui Zhu, Jian-Guo Liu, *Stripe solitons and lump solutions to a generalized (3 +
  1)-dimensional B-type Kadomtsev-Petviashvili equation with variable coefficients in fluid
  dynamics*, arXiv:1911.07230 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace HirotaBilinear

open Filter Set Topology
open scoped ContDiff

/-! ### 1. Constant-Scaling and Planar Transfer Helpers -/

section PlanarHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pulling a scalar constant out of `iterSliceDeriv`. -/
theorem iterSliceDeriv_const_mul (L : List E) (c : ℝ) (f : E → ℝ) (p : E) :
    iterSliceDeriv L (fun q ↦ c * f q) p = c * iterSliceDeriv L f p := by
  induction L generalizing f with
  | nil => simp
  | cons v L ih =>
    have hfn : (fun q ↦ lineDeriv ℝ (fun r ↦ c * f r) q v) =
        fun q ↦ c * lineDeriv ℝ f q v := by
      ext q
      simp only [lineDeriv, deriv_const_mul_field]
    rw [iterSliceDeriv_cons, hfn, ih, iterSliceDeriv_cons]

private def planeAffineCLM (u v : E) : (ℝ × ℝ) →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v

@[simp]
private lemma planeAffineCLM_apply (u v : E) (q : ℝ × ℝ) :
    planeAffineCLM u v q = q.1 • u + q.2 • v := rfl

private def twoDirChoice (u v : E) : Bool → E
  | true => u
  | false => v

private def twoCoordUnit : Bool → ℝ × ℝ
  | true => (1, 0)
  | false => (0, 1)

private lemma planeAffineCLM_twoCoordUnit (u v : E) (b : Bool) :
    planeAffineCLM u v (twoCoordUnit b) = twoDirChoice u v b := by
  cases b <;> simp [planeAffineCLM, twoCoordUnit, twoDirChoice]

private lemma iterSliceDeriv_planar_word (f : E → ℝ) (p u v : E) (W : List Bool) (q : ℝ × ℝ) :
    iterSliceDeriv (W.map (twoDirChoice u v)) f (p + q.1 • u + q.2 • v) =
      iterSliceDeriv (W.map twoCoordUnit) (planarSlice f p u v) q := by
  have hcomp := iterSliceDeriv_comp_affine (planeAffineCLM u v) p (W.map twoCoordUnit) f q
  have hmap : (W.map twoCoordUnit).map (planeAffineCLM u v) = W.map (twoDirChoice u v) := by
    rw [List.map_map]
    exact List.map_congr_left fun b _ ↦ planeAffineCLM_twoCoordUnit u v b
  have harg : p + planeAffineCLM u v q = p + q.1 • u + q.2 • v := by
    simp [planeAffineCLM_apply, add_assoc]
  have hfn : (fun y : ℝ × ℝ ↦ f (p + planeAffineCLM u v y)) = planarSlice f p u v := by
    ext y
    simp [planarSlice_apply, add_assoc]
  rw [hfn, hmap, harg] at hcomp
  exact hcomp.symm

private lemma contDiffOn_lineDeriv_of_contDiffOn {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {F : G → ℝ} {s : Set G} (hs : IsOpen s) {k m : ℕ}
    (hk : (m : ℕ∞ω) + 1 ≤ k) (hF : ContDiffOn ℝ k F s) (d : G) :
    ContDiffOn ℝ m (fun q ↦ lineDeriv ℝ F q d) s := by
  have h1 : (1 : ℕ∞ω) ≤ k := le_trans (by simp) hk
  have hdiff : DifferentiableOn ℝ F s :=
    hF.differentiableOn (ne_of_gt (lt_of_lt_of_le (by norm_num) h1))
  have hfd : ContDiffOn ℝ m (fun q ↦ fderiv ℝ F q d) s :=
    (hF.fderiv_of_isOpen hs (m := m) hk).clm_apply contDiffOn_const
  exact hfd.congr fun q hq ↦
    ((hdiff q hq).differentiableAt (hs.mem_nhds hq)).lineDeriv_eq_fderiv

private lemma contDiffOn_iterSliceDeriv_of_contDiffOn {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {F : G → ℝ} {s : Set G} (hs : IsOpen s) (D : List G) {k m : ℕ}
    (hk : (m : ℕ∞ω) + D.length ≤ k) (hF : ContDiffOn ℝ k F s) :
    ContDiffOn ℝ m (iterSliceDeriv D F) s := by
  induction D generalizing F k with
  | nil => exact hF.of_le (by simpa using hk)
  | cons d D ih =>
    simp only [List.length_cons] at hk
    norm_cast at hk
    have hk1 : ((m + D.length : ℕ) : ℕ∞ω) + 1 ≤ k := by norm_cast
    have hD : ContDiffOn ℝ (m + D.length : ℕ) (fun q ↦ lineDeriv ℝ F q d) s :=
      contDiffOn_lineDeriv_of_contDiffOn hs hk1 hF d
    have hres := ih (k := m + D.length) (by norm_cast) hD
    rw [show iterSliceDeriv (d :: D) F = iterSliceDeriv D (fun q ↦ lineDeriv ℝ F q d) from
      funext fun _ ↦ rfl]
    exact hres

private lemma lineDifferentiableAt_iterSliceDeriv {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {F : G → ℝ} {s : Set G} (hs : IsOpen s) (D : List G) {k : ℕ}
    (hk : (D.length : ℕ∞ω) + 1 ≤ k) (hF : ContDiffOn ℝ k F s) {q : G} (hq : q ∈ s)
    (d : G) : LineDifferentiableAt ℝ (iterSliceDeriv D F) q d := by
  have h1 : ContDiffOn ℝ 1 (iterSliceDeriv D F) s :=
    contDiffOn_iterSliceDeriv_of_contDiffOn hs D (m := 1) (by simpa [add_comm] using hk) hF
  have hd : DifferentiableOn ℝ (iterSliceDeriv D F) s := h1.differentiableOn one_ne_zero
  exact (hd q hq).differentiableAt (hs.mem_nhds hq) |>.lineDifferentiableAt

private lemma lineDeriv_planar_zero_dir (f : E → ℝ) (p u v d_e : E) (d_2 : ℝ × ℝ)
    (hd : planeAffineCLM u v d_2 = d_e) :
    lineDeriv ℝ f p d_e = lineDeriv ℝ (planarSlice f p u v) (0, 0) d_2 := by
  have hfn : (fun t : ℝ ↦ planarSlice f p u v ((0, 0) + t • d_2)) =
      fun t : ℝ ↦ f (p + t • d_e) := by
    ext t
    have hpt : p + (t * d_2.1) • u + (t * d_2.2) • v = p + t • d_e := by
      rw [← hd, planeAffineCLM_apply]
      simp [smul_smul, add_assoc]
    simp only [planarSlice_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, zero_add, hpt]
  simp only [lineDeriv, hfn]

private lemma lineDifferentiableAt_planar_add {f g : (ℝ × ℝ) → ℝ} {q d : ℝ × ℝ}
    (hf : LineDifferentiableAt ℝ f q d) (hg : LineDifferentiableAt ℝ g q d) :
    LineDifferentiableAt ℝ (fun r ↦ f r + g r) q d :=
  (hf.hasLineDerivAt.add hg.hasLineDerivAt).differentiableAt

private lemma lineDifferentiableAt_planar_mul {f g : (ℝ × ℝ) → ℝ} {q d : ℝ × ℝ}
    (hf : LineDifferentiableAt ℝ f q d) (hg : LineDifferentiableAt ℝ g q d) :
    LineDifferentiableAt ℝ (fun r ↦ f r * g r) q d :=
  (hf.hasLineDerivAt.mul hg.hasLineDerivAt).differentiableAt

private lemma lineDifferentiableAt_planar_const_mul {f : (ℝ × ℝ) → ℝ} {q d : ℝ × ℝ}
    (c : ℝ) (hf : LineDifferentiableAt ℝ f q d) :
    LineDifferentiableAt ℝ (fun r ↦ c * f r) q d :=
  ((hf.hasLineDerivAt).const_mul c).differentiableAt

private lemma lineDeriv_mul_log_factor {Φ Ψ A F : (ℝ × ℝ) → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {k : ℕ} (hk : 1 ≤ k) (hΦ : ContDiffOn ℝ k Φ U) (hpos : ∀ q ∈ U, 0 < Φ q)
    (hFA : ∀ q ∈ U, F q = Φ q * A q)
    (hlog : ∀ q ∈ U, ∀ d, lineDeriv ℝ Ψ q d = lineDeriv ℝ Φ q d / Φ q)
    {q : ℝ × ℝ} (hq : q ∈ U) (d : ℝ × ℝ) (hAdiff : LineDifferentiableAt ℝ A q d) :
    lineDeriv ℝ F q d = Φ q * (lineDeriv ℝ Ψ q d * A q + lineDeriv ℝ A q d) := by
  have hev : F =ᶠ[𝓝 q] fun r ↦ Φ r * A r := by
    filter_upwards [hU.mem_nhds hq] with r hr
    exact hFA r hr
  have hk' : (1 : ℕ∞ω) ≤ k := by exact_mod_cast hk
  have hΦdiff : LineDifferentiableAt ℝ Φ q d :=
    lineDifferentiableAt_iterSliceDeriv hU [] (by simpa using hk') hΦ hq d
  have hmul : lineDeriv ℝ F q d =
      lineDeriv ℝ Φ q d * A q + Φ q * lineDeriv ℝ A q d := by
    rw [hev.lineDeriv_eq, lineDeriv_mul_of_lineDifferentiableAt hΦdiff hAdiff]
  have hΦ0 : Φ q ≠ 0 := (hpos q hq).ne'
  have hΦd : lineDeriv ℝ Φ q d = Φ q * lineDeriv ℝ Ψ q d := by
    rw [hlog q hq d]
    field_simp [hΦ0]
  rw [hmul, hΦd]
  ring

private lemma lineDeriv_planar_log_eq {Φ Ψ : (ℝ × ℝ) → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {k : ℕ} (hk : 1 ≤ k) (hΦ : ContDiffOn ℝ k Φ U) (hpos : ∀ q ∈ U, 0 < Φ q)
    (hΨ : Ψ = fun q ↦ Real.log (Φ q)) :
    ∀ q ∈ U, ∀ d, lineDeriv ℝ Ψ q d = lineDeriv ℝ Φ q d / Φ q := by
  intro q hq d
  have hk' : (1 : ℕ∞ω) ≤ k := by exact_mod_cast hk
  have hΦdiff : LineDifferentiableAt ℝ Φ q d :=
    lineDifferentiableAt_iterSliceDeriv hU [] (by simpa using hk') hΦ hq d
  subst hΨ
  exact (lineDeriv_log_comp_of_lineDifferentiableAt hΦdiff (hpos q hq)).2

private lemma lineDeriv_planar_mul_log_eq {Φ Ψ : (ℝ × ℝ) → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {k : ℕ} (hk : 1 ≤ k) (hΦ : ContDiffOn ℝ k Φ U) (hpos : ∀ q ∈ U, 0 < Φ q)
    (hΨ : Ψ = fun q ↦ Real.log (Φ q)) :
    ∀ q ∈ U, ∀ d, lineDeriv ℝ Φ q d = Φ q * lineDeriv ℝ Ψ q d := by
  intro q hq d
  have hlog := lineDeriv_planar_log_eq hU hk hΦ hpos hΨ q hq d
  have hΦ0 : Φ q ≠ 0 := (hpos q hq).ne'
  rw [hlog]
  field_simp [hΦ0]

end PlanarHelpers

/-! ### 2. Bell Identities on Open Planar Domains -/

section PlanarBell

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma lineDeriv_planar_sq {f : (ℝ × ℝ) → ℝ} {q d : ℝ × ℝ}
    (hf : LineDifferentiableAt ℝ f q d) :
    lineDeriv ℝ (fun r ↦ (f r) ^ 2) q d = 2 * f q * lineDeriv ℝ f q d := by
  have hfn : (fun r ↦ (f r) ^ 2) = fun r ↦ f r * f r := by ext r; ring
  rw [hfn, lineDeriv_mul_of_lineDifferentiableAt hf hf]
  ring

private lemma lineDeriv_planar_cube {f : (ℝ × ℝ) → ℝ} {q d : ℝ × ℝ}
    (hf : LineDifferentiableAt ℝ f q d) :
    lineDeriv ℝ (fun r ↦ (f r) ^ 3) q d = 3 * (f q) ^ 2 * lineDeriv ℝ f q d := by
  have hfn : (fun r ↦ (f r) ^ 3) = fun r ↦ f r * (f r) ^ 2 := by ext r; ring
  have hf2 : LineDifferentiableAt ℝ (fun r ↦ (f r) ^ 2) q d := by
    have hfn2 : (fun r ↦ (f r) ^ 2) = fun r ↦ f r * f r := by ext r; ring
    simpa [hfn2] using lineDifferentiableAt_planar_mul hf hf
  rw [hfn, lineDeriv_mul_of_lineDifferentiableAt hf hf2, lineDeriv_planar_sq hf]
  ring

private lemma bell_uu_on {ξ : E → ℝ} {p u v : E} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {k : ℕ} (hk : 2 ≤ k)
    (hΦ : ContDiffOn ℝ k (planarSlice ξ p u v) U)
    (hpos : ∀ q ∈ U, 0 < planarSlice ξ p u v q) :
    ∀ q ∈ U,
      iterSliceDeriv [(1, 0), (1, 0)] (planarSlice ξ p u v) q =
        planarSlice ξ p u v q *
          (iterSliceDeriv [(1, 0), (1, 0)] (fun r ↦ Real.log (planarSlice ξ p u v r)) q +
            (lineDeriv ℝ (fun r ↦ Real.log (planarSlice ξ p u v r)) q (1, 0)) ^ 2) := by
  intro q hq
  let Φ := planarSlice ξ p u v
  let Ψ := fun r ↦ Real.log (Φ r)
  have hΨ : ContDiffOn ℝ k Ψ U := hΦ.log fun r hr ↦ (hpos r hr).ne'
  have hk1 : 1 ≤ k := by omega
  have hk2 : (2 : ℕ∞ω) ≤ k := by exact_mod_cast hk
  have hlog := lineDeriv_planar_log_eq hU hk1 hΦ hpos (Ψ := Ψ) rfl
  have hmul := lineDeriv_planar_mul_log_eq hU hk1 hΦ hpos (Ψ := Ψ) rfl
  have hFA : ∀ r ∈ U, lineDeriv ℝ Φ r (1, 0) = Φ r * lineDeriv ℝ Ψ r (1, 0) :=
    fun r hr ↦ hmul r hr (1, 0)
  have hΨ1diff : LineDifferentiableAt ℝ (fun r ↦ lineDeriv ℝ Ψ r (1, 0)) q (1, 0) :=
    lineDifferentiableAt_iterSliceDeriv hU [(1, 0)] (le_trans (by norm_num) hk2) hΨ hq (1, 0)
  have hres := lineDeriv_mul_log_factor hU hk1 hΦ hpos hFA hlog hq (1, 0) hΨ1diff
  rw [iterSliceDeriv_cons, iterSliceDeriv_singleton, hres]
  dsimp only [Φ, Ψ]
  rw [iterSliceDeriv_cons, iterSliceDeriv_singleton]
  ring

private lemma bell_uv_on {ξ : E → ℝ} {p u v : E} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {k : ℕ} (hk : 2 ≤ k)
    (hΦ : ContDiffOn ℝ k (planarSlice ξ p u v) U)
    (hpos : ∀ q ∈ U, 0 < planarSlice ξ p u v q) :
    ∀ q ∈ U,
      iterSliceDeriv [(1, 0), (0, 1)] (planarSlice ξ p u v) q =
        planarSlice ξ p u v q *
          (iterSliceDeriv [(1, 0), (0, 1)] (fun r ↦ Real.log (planarSlice ξ p u v r)) q +
            lineDeriv ℝ (fun r ↦ Real.log (planarSlice ξ p u v r)) q (1, 0) *
              lineDeriv ℝ (fun r ↦ Real.log (planarSlice ξ p u v r)) q (0, 1)) := by
  intro q hq
  let Φ := planarSlice ξ p u v
  let Ψ := fun r ↦ Real.log (Φ r)
  have hΨ : ContDiffOn ℝ k Ψ U := hΦ.log fun r hr ↦ (hpos r hr).ne'
  have hk1 : 1 ≤ k := by omega
  have hk2 : (2 : ℕ∞ω) ≤ k := by exact_mod_cast hk
  have hlog := lineDeriv_planar_log_eq hU hk1 hΦ hpos (Ψ := Ψ) rfl
  have hmul := lineDeriv_planar_mul_log_eq hU hk1 hΦ hpos (Ψ := Ψ) rfl
  have hFA : ∀ r ∈ U, lineDeriv ℝ Φ r (1, 0) = Φ r * lineDeriv ℝ Ψ r (1, 0) :=
    fun r hr ↦ hmul r hr (1, 0)
  have hΨ1diff : LineDifferentiableAt ℝ (fun r ↦ lineDeriv ℝ Ψ r (1, 0)) q (0, 1) :=
    lineDifferentiableAt_iterSliceDeriv hU [(1, 0)] (le_trans (by norm_num) hk2) hΨ hq (0, 1)
  have hres := lineDeriv_mul_log_factor hU hk1 hΦ hpos hFA hlog hq (0, 1) hΨ1diff
  rw [iterSliceDeriv_cons, iterSliceDeriv_singleton, hres]
  dsimp only [Φ, Ψ]
  rw [iterSliceDeriv_cons, iterSliceDeriv_singleton]
  ring

private lemma bell_uuu_on {ξ : E → ℝ} {p u v : E} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {k : ℕ} (hk : 3 ≤ k)
    (hΦ : ContDiffOn ℝ k (planarSlice ξ p u v) U)
    (hpos : ∀ q ∈ U, 0 < planarSlice ξ p u v q) :
    ∀ q ∈ U,
      iterSliceDeriv [(1, 0), (1, 0), (1, 0)] (planarSlice ξ p u v) q =
        planarSlice ξ p u v q *
          (iterSliceDeriv [(1, 0), (1, 0), (1, 0)] (fun r ↦ Real.log (planarSlice ξ p u v r)) q +
            3 * lineDeriv ℝ (fun r ↦ Real.log (planarSlice ξ p u v r)) q (1, 0) *
              iterSliceDeriv [(1, 0), (1, 0)] (fun r ↦ Real.log (planarSlice ξ p u v r)) q +
            (lineDeriv ℝ (fun r ↦ Real.log (planarSlice ξ p u v r)) q (1, 0)) ^ 3) := by
  intro q hq
  let Φ := planarSlice ξ p u v
  let Ψ := fun r ↦ Real.log (Φ r)
  have hΨ : ContDiffOn ℝ k Ψ U := hΦ.log fun r hr ↦ (hpos r hr).ne'
  have hk1 : 1 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  have hk3 : (3 : ℕ∞ω) ≤ k := by exact_mod_cast hk
  have hlog := lineDeriv_planar_log_eq hU hk1 hΦ hpos (Ψ := Ψ) rfl
  have hFA := bell_uu_on hU hk2 hΦ hpos
  let A : (ℝ × ℝ) → ℝ := fun r ↦
    iterSliceDeriv [(1, 0), (1, 0)] Ψ r + (lineDeriv ℝ Ψ r (1, 0)) ^ 2
  have hΨ1diff : LineDifferentiableAt ℝ (fun r ↦ lineDeriv ℝ Ψ r (1, 0)) q (1, 0) :=
    lineDifferentiableAt_iterSliceDeriv hU [(1, 0)] (le_trans (by norm_num) hk3) hΨ hq (1, 0)
  have hΨ2diff : LineDifferentiableAt ℝ (iterSliceDeriv [(1, 0), (1, 0)] Ψ) q (1, 0) :=
    lineDifferentiableAt_iterSliceDeriv hU [(1, 0), (1, 0)] hk3 hΨ hq (1, 0)
  have hsq : LineDifferentiableAt ℝ (fun r ↦ (lineDeriv ℝ Ψ r (1, 0)) ^ 2) q (1, 0) := by
    have hfn : (fun r ↦ (lineDeriv ℝ Ψ r (1, 0)) ^ 2) =
        fun r ↦ lineDeriv ℝ Ψ r (1, 0) * lineDeriv ℝ Ψ r (1, 0) := by ext r; ring
    simpa [hfn] using lineDifferentiableAt_planar_mul hΨ1diff hΨ1diff
  have hAdiff : LineDifferentiableAt ℝ A q (1, 0) :=
    lineDifferentiableAt_planar_add hΨ2diff hsq
  have hAderiv : lineDeriv ℝ A q (1, 0) =
      iterSliceDeriv [(1, 0), (1, 0), (1, 0)] Ψ q +
        2 * lineDeriv ℝ Ψ q (1, 0) * iterSliceDeriv [(1, 0), (1, 0)] Ψ q := by
    rw [lineDeriv_add_of_lineDifferentiableAt hΨ2diff hsq, lineDeriv_planar_sq hΨ1diff,
      ← iterSliceDeriv_concat]
    simp only [List.cons_append, List.nil_append, iterSliceDeriv_cons, iterSliceDeriv_nil]
  have hres := lineDeriv_mul_log_factor hU hk1 hΦ hpos hFA hlog hq (1, 0) hAdiff
  have hLHS : iterSliceDeriv [(1, 0), (1, 0), (1, 0)] Φ q =
      lineDeriv ℝ (iterSliceDeriv [(1, 0), (1, 0)] Φ) q (1, 0) := by
    rw [← iterSliceDeriv_concat]
    rfl
  rw [hLHS, hres, hAderiv]
  dsimp only [A, Φ, Ψ]
  simp only [iterSliceDeriv_cons, iterSliceDeriv_nil]
  ring

private lemma bell_uuv_on {ξ : E → ℝ} {p u v : E} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {k : ℕ} (hk : 3 ≤ k)
    (hΦ : ContDiffOn ℝ k (planarSlice ξ p u v) U)
    (hpos : ∀ q ∈ U, 0 < planarSlice ξ p u v q) :
    ∀ q ∈ U,
      iterSliceDeriv [(1, 0), (1, 0), (0, 1)] (planarSlice ξ p u v) q =
        planarSlice ξ p u v q *
          (iterSliceDeriv [(1, 0), (1, 0), (0, 1)] (fun r ↦ Real.log (planarSlice ξ p u v r)) q +
            lineDeriv ℝ (fun r ↦ Real.log (planarSlice ξ p u v r)) q (0, 1) *
              iterSliceDeriv [(1, 0), (1, 0)] (fun r ↦ Real.log (planarSlice ξ p u v r)) q +
            2 * lineDeriv ℝ (fun r ↦ Real.log (planarSlice ξ p u v r)) q (1, 0) *
              iterSliceDeriv [(1, 0), (0, 1)] (fun r ↦ Real.log (planarSlice ξ p u v r)) q +
            (lineDeriv ℝ (fun r ↦ Real.log (planarSlice ξ p u v r)) q (1, 0)) ^ 2 *
              lineDeriv ℝ (fun r ↦ Real.log (planarSlice ξ p u v r)) q (0, 1)) := by
  intro q hq
  let Φ := planarSlice ξ p u v
  let Ψ := fun r ↦ Real.log (Φ r)
  have hΨ : ContDiffOn ℝ k Ψ U := hΦ.log fun r hr ↦ (hpos r hr).ne'
  have hk1 : 1 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  have hk3 : (3 : ℕ∞ω) ≤ k := by exact_mod_cast hk
  have hlog := lineDeriv_planar_log_eq hU hk1 hΦ hpos (Ψ := Ψ) rfl
  have hFA := bell_uu_on hU hk2 hΦ hpos
  let A : (ℝ × ℝ) → ℝ := fun r ↦
    iterSliceDeriv [(1, 0), (1, 0)] Ψ r + (lineDeriv ℝ Ψ r (1, 0)) ^ 2
  have hΨ1diff : LineDifferentiableAt ℝ (fun r ↦ lineDeriv ℝ Ψ r (1, 0)) q (0, 1) :=
    lineDifferentiableAt_iterSliceDeriv hU [(1, 0)] (le_trans (by norm_num) hk3) hΨ hq (0, 1)
  have hΨ2diff : LineDifferentiableAt ℝ (iterSliceDeriv [(1, 0), (1, 0)] Ψ) q (0, 1) :=
    lineDifferentiableAt_iterSliceDeriv hU [(1, 0), (1, 0)] hk3 hΨ hq (0, 1)
  have hsq : LineDifferentiableAt ℝ (fun r ↦ (lineDeriv ℝ Ψ r (1, 0)) ^ 2) q (0, 1) := by
    have hfn : (fun r ↦ (lineDeriv ℝ Ψ r (1, 0)) ^ 2) =
        fun r ↦ lineDeriv ℝ Ψ r (1, 0) * lineDeriv ℝ Ψ r (1, 0) := by ext r; ring
    simpa [hfn] using lineDifferentiableAt_planar_mul hΨ1diff hΨ1diff
  have hAdiff : LineDifferentiableAt ℝ A q (0, 1) :=
    lineDifferentiableAt_planar_add hΨ2diff hsq
  have hAderiv : lineDeriv ℝ A q (0, 1) =
      iterSliceDeriv [(1, 0), (1, 0), (0, 1)] Ψ q +
        2 * lineDeriv ℝ Ψ q (1, 0) * iterSliceDeriv [(1, 0), (0, 1)] Ψ q := by
    rw [lineDeriv_add_of_lineDifferentiableAt hΨ2diff hsq, lineDeriv_planar_sq hΨ1diff,
      ← iterSliceDeriv_concat]
    simp only [List.cons_append, List.nil_append, iterSliceDeriv_cons, iterSliceDeriv_nil]
  have hres := lineDeriv_mul_log_factor hU hk1 hΦ hpos hFA hlog hq (0, 1) hAdiff
  have hLHS : iterSliceDeriv [(1, 0), (1, 0), (0, 1)] Φ q =
      lineDeriv ℝ (iterSliceDeriv [(1, 0), (1, 0)] Φ) q (0, 1) := by
    rw [← iterSliceDeriv_concat]
    rfl
  rw [hLHS, hres, hAderiv]
  dsimp only [A, Φ, Ψ]
  simp only [iterSliceDeriv_cons, iterSliceDeriv_nil]
  ring

private lemma bell_uuuv_on {ξ : E → ℝ} {p u v : E} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {k : ℕ} (hk : 4 ≤ k)
    (hΦ : ContDiffOn ℝ k (planarSlice ξ p u v) U)
    (hpos : ∀ q ∈ U, 0 < planarSlice ξ p u v q) :
    ∀ q ∈ U,
      iterSliceDeriv [(1, 0), (1, 0), (1, 0), (0, 1)] (planarSlice ξ p u v) q =
        planarSlice ξ p u v q *
          (iterSliceDeriv [(1, 0), (1, 0), (1, 0), (0, 1)]
              (fun r ↦ Real.log (planarSlice ξ p u v r)) q +
            lineDeriv ℝ (fun r ↦ Real.log (planarSlice ξ p u v r)) q (0, 1) *
              iterSliceDeriv [(1, 0), (1, 0), (1, 0)]
                (fun r ↦ Real.log (planarSlice ξ p u v r)) q +
            3 * iterSliceDeriv [(1, 0), (1, 0)] (fun r ↦ Real.log (planarSlice ξ p u v r)) q *
              iterSliceDeriv [(1, 0), (0, 1)] (fun r ↦ Real.log (planarSlice ξ p u v r)) q +
            3 * lineDeriv ℝ (fun r ↦ Real.log (planarSlice ξ p u v r)) q (1, 0) *
              iterSliceDeriv [(1, 0), (1, 0), (0, 1)]
                (fun r ↦ Real.log (planarSlice ξ p u v r)) q +
            3 * lineDeriv ℝ (fun r ↦ Real.log (planarSlice ξ p u v r)) q (1, 0) *
              lineDeriv ℝ (fun r ↦ Real.log (planarSlice ξ p u v r)) q (0, 1) *
              iterSliceDeriv [(1, 0), (1, 0)] (fun r ↦ Real.log (planarSlice ξ p u v r)) q +
            3 * (lineDeriv ℝ (fun r ↦ Real.log (planarSlice ξ p u v r)) q (1, 0)) ^ 2 *
              iterSliceDeriv [(1, 0), (0, 1)] (fun r ↦ Real.log (planarSlice ξ p u v r)) q +
            (lineDeriv ℝ (fun r ↦ Real.log (planarSlice ξ p u v r)) q (1, 0)) ^ 3 *
              lineDeriv ℝ (fun r ↦ Real.log (planarSlice ξ p u v r)) q (0, 1)) := by
  intro q hq
  let Φ := planarSlice ξ p u v
  let Ψ := fun r ↦ Real.log (Φ r)
  have hΨ : ContDiffOn ℝ k Ψ U := hΦ.log fun r hr ↦ (hpos r hr).ne'
  have hk1 : 1 ≤ k := by omega
  have hk3 : 3 ≤ k := by omega
  have hk4 : (4 : ℕ∞ω) ≤ k := by exact_mod_cast hk
  have hlog := lineDeriv_planar_log_eq hU hk1 hΦ hpos (Ψ := Ψ) rfl
  have hFA := bell_uuu_on hU hk3 hΦ hpos
  let A₁ := iterSliceDeriv [(1, 0), (1, 0), (1, 0)] Ψ
  let A₂ := fun r ↦ 3 * lineDeriv ℝ Ψ r (1, 0) * iterSliceDeriv [(1, 0), (1, 0)] Ψ r
  let A₃ := fun r ↦ (lineDeriv ℝ Ψ r (1, 0)) ^ 3
  let A : (ℝ × ℝ) → ℝ := fun r ↦ A₁ r + A₂ r + A₃ r
  have hΨ1diff : LineDifferentiableAt ℝ (fun r ↦ lineDeriv ℝ Ψ r (1, 0)) q (0, 1) :=
    lineDifferentiableAt_iterSliceDeriv hU [(1, 0)] (le_trans (by norm_num) hk4) hΨ hq (0, 1)
  have hΨ2diff : LineDifferentiableAt ℝ (iterSliceDeriv [(1, 0), (1, 0)] Ψ) q (0, 1) :=
    lineDifferentiableAt_iterSliceDeriv hU [(1, 0), (1, 0)] (le_trans (by norm_num) hk4) hΨ hq
      (0, 1)
  have hA1diff : LineDifferentiableAt ℝ A₁ q (0, 1) :=
    lineDifferentiableAt_iterSliceDeriv hU [(1, 0), (1, 0), (1, 0)] hk4 hΨ hq (0, 1)
  have h3Ψ1 : LineDifferentiableAt ℝ (fun r ↦ 3 * lineDeriv ℝ Ψ r (1, 0)) q (0, 1) :=
    lineDifferentiableAt_planar_const_mul 3 hΨ1diff
  have hA2diff : LineDifferentiableAt ℝ A₂ q (0, 1) :=
    lineDifferentiableAt_planar_mul h3Ψ1 hΨ2diff
  have hA3diff : LineDifferentiableAt ℝ A₃ q (0, 1) := by
    have hfn : A₃ = fun r ↦ lineDeriv ℝ Ψ r (1, 0) *
        (lineDeriv ℝ Ψ r (1, 0) * lineDeriv ℝ Ψ r (1, 0)) := by ext r; dsimp [A₃]; ring
    simpa [hfn] using lineDifferentiableAt_planar_mul hΨ1diff
      (lineDifferentiableAt_planar_mul hΨ1diff hΨ1diff)
  have h12diff : LineDifferentiableAt ℝ (fun r ↦ A₁ r + A₂ r) q (0, 1) :=
    lineDifferentiableAt_planar_add hA1diff hA2diff
  have hAdiff : LineDifferentiableAt ℝ A q (0, 1) :=
    lineDifferentiableAt_planar_add h12diff hA3diff
  have hA2deriv : lineDeriv ℝ A₂ q (0, 1) =
      3 * iterSliceDeriv [(1, 0), (0, 1)] Ψ q * iterSliceDeriv [(1, 0), (1, 0)] Ψ q +
        3 * lineDeriv ℝ Ψ q (1, 0) * iterSliceDeriv [(1, 0), (1, 0), (0, 1)] Ψ q := by
    rw [show A₂ = fun r ↦ (3 * lineDeriv ℝ Ψ r (1, 0)) * iterSliceDeriv [(1, 0), (1, 0)] Ψ r
        from rfl,
      lineDeriv_mul_of_lineDifferentiableAt h3Ψ1 hΨ2diff,
      show lineDeriv ℝ (fun r ↦ 3 * lineDeriv ℝ Ψ r (1, 0)) q (0, 1) =
        3 * lineDeriv ℝ (fun r ↦ lineDeriv ℝ Ψ r (1, 0)) q (0, 1) from
          iterSliceDeriv_const_mul [(0, 1)] 3 (fun r ↦ lineDeriv ℝ Ψ r (1, 0)) q,
      ← iterSliceDeriv_concat]
    simp only [List.cons_append, List.nil_append, iterSliceDeriv_cons, iterSliceDeriv_nil]
  have hAderiv : lineDeriv ℝ A q (0, 1) =
      lineDeriv ℝ A₁ q (0, 1) + lineDeriv ℝ A₂ q (0, 1) + lineDeriv ℝ A₃ q (0, 1) := by
    rw [show A = fun r ↦ (A₁ r + A₂ r) + A₃ r from rfl,
      lineDeriv_add_of_lineDifferentiableAt h12diff hA3diff,
      lineDeriv_add_of_lineDifferentiableAt hA1diff hA2diff]
  have hres := lineDeriv_mul_log_factor hU hk1 hΦ hpos hFA hlog hq (0, 1) hAdiff
  have hLHS : iterSliceDeriv [(1, 0), (1, 0), (1, 0), (0, 1)] Φ q =
      lineDeriv ℝ (iterSliceDeriv [(1, 0), (1, 0), (1, 0)] Φ) q (0, 1) := by
    rw [← iterSliceDeriv_concat]
    rfl
  have hA1deriv : lineDeriv ℝ A₁ q (0, 1) =
      iterSliceDeriv [(1, 0), (1, 0), (1, 0), (0, 1)] Ψ q := by
    rw [← iterSliceDeriv_concat]
    rfl
  rw [hLHS, hres, hAderiv, hA1deriv, hA2deriv, show A₃ = fun r ↦ (lineDeriv ℝ Ψ r (1, 0)) ^ 3
    from rfl, lineDeriv_planar_cube hΨ1diff]
  dsimp only [A, A₁, A₂, A₃, Φ, Ψ]
  simp only [iterSliceDeriv_cons, iterSliceDeriv_nil]
  ring

end PlanarBell

/-! ### 3. Main Logarithmic–Bell Identities and Coordinate Specializations -/

section MainLogIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Second-order cross-directional quotient identity on an open planar `C^2` positivity domain:
`D_{u, v}(ξ · ξ)(p) / (2 ξ(p)^2) = D_v(D_u ξ / ξ)(p)`. -/
theorem hirota_pair_div_eq_lineDeriv_div {ξ : E → ℝ} {p u v : E} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (h0 : (0, 0) ∈ U)
    (hΦ : ContDiffOn ℝ 2 (planarSlice ξ p u v) U)
    (hpos : ∀ q ∈ U, 0 < planarSlice ξ p u v q) :
    hirota [u, v] ξ ξ p / (2 * (ξ p) ^ 2) =
      lineDeriv ℝ (fun x ↦ lineDeriv ℝ ξ x u / ξ x) p v := by
  let Φ := planarSlice ξ p u v
  let Ψ := fun r ↦ Real.log (Φ r)
  have hlog := lineDeriv_planar_log_eq hU (by norm_num) hΦ hpos (Ψ := Ψ) rfl
  have hmul := lineDeriv_planar_mul_log_eq hU (by norm_num) hΦ hpos (Ψ := Ψ) rfl
  have hev : (fun r : ℝ × ℝ ↦ lineDeriv ℝ Φ r (1, 0) / Φ r) =ᶠ[𝓝 (0, 0)]
      fun r : ℝ × ℝ ↦ lineDeriv ℝ Ψ r (1, 0) := by
    filter_upwards [hU.mem_nhds h0] with r hr
    exact (hlog r hr (1, 0)).symm
  have hR : lineDeriv ℝ (fun x ↦ lineDeriv ℝ ξ x u / ξ x) p v =
      lineDeriv ℝ (fun r : ℝ × ℝ ↦ lineDeriv ℝ Φ r (1, 0) / Φ r) (0, 0) (0, 1) := by
    have h1 := lineDeriv_planar_zero_dir (fun x ↦ lineDeriv ℝ ξ x u / ξ x) p u v v (0, 1)
      (by simp [planeAffineCLM])
    rw [h1]
    congr 1 with r
    have h2 : lineDeriv ℝ ξ (p + r.1 • u + r.2 • v) u = lineDeriv ℝ Φ r (1, 0) := by
      have hp := iterSliceDeriv_planar_word ξ p u v [true] r
      simpa [twoDirChoice, twoCoordUnit] using hp
    simp only [planarSlice_apply, h2, Φ]
  have hbell := bell_uv_on hU (le_rfl) hΦ hpos (0, 0) h0
  have hξp : ξ p = Φ (0, 0) := by simp [Φ]
  have hξu : lineDeriv ℝ ξ p u = lineDeriv ℝ Φ (0, 0) (1, 0) := by
    simpa [twoDirChoice, twoCoordUnit] using iterSliceDeriv_planar_word ξ p u v [true] (0, 0)
  have hξv : lineDeriv ℝ ξ p v = lineDeriv ℝ Φ (0, 0) (0, 1) := by
    simpa [twoDirChoice, twoCoordUnit] using iterSliceDeriv_planar_word ξ p u v [false] (0, 0)
  have hξuv : iterSliceDeriv [u, v] ξ p = iterSliceDeriv [(1, 0), (0, 1)] Φ (0, 0) := by
    simpa [twoDirChoice, twoCoordUnit] using iterSliceDeriv_planar_word ξ p u v [true, false] (0, 0)
  have hΦu : lineDeriv ℝ Φ (0, 0) (1, 0) = Φ (0, 0) * lineDeriv ℝ Ψ (0, 0) (1, 0) :=
    hmul (0, 0) h0 (1, 0)
  have hΦv : lineDeriv ℝ Φ (0, 0) (0, 1) = Φ (0, 0) * lineDeriv ℝ Ψ (0, 0) (0, 1) :=
    hmul (0, 0) h0 (0, 1)
  rw [hirota_pair_self, hR, hev.lineDeriv_eq, hξp, hξu, hξv, hξuv, hbell, hΦu, hΦv]
  have hΦ0 : planarSlice ξ p u v (0, 0) ≠ 0 := (hpos (0, 0) h0).ne'
  simp only [iterSliceDeriv_cons, iterSliceDeriv_nil]
  dsimp only [Φ, Ψ]
  field_simp [hΦ0]
  ring

/-- Second-order logarithmic identity on an open planar `C^2` positivity domain:
`D_{u, v}(ξ · ξ)(p) / (2 ξ(p)^2) = D_{u, v}(ln ξ)(p)`. -/
theorem hirota_pair_div_eq_log {ξ : E → ℝ} {p u v : E} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (h0 : (0, 0) ∈ U)
    (hΦ : ContDiffOn ℝ 2 (planarSlice ξ p u v) U)
    (hpos : ∀ q ∈ U, 0 < planarSlice ξ p u v q) :
    hirota [u, v] ξ ξ p / (2 * (ξ p) ^ 2) =
      iterSliceDeriv [u, v] (fun x ↦ Real.log (ξ x)) p := by
  have h1 := hirota_pair_div_eq_lineDeriv_div hU h0 hΦ hpos
  let Φ := planarSlice ξ p u v
  let Ψ := fun r ↦ Real.log (Φ r)
  have hlog := lineDeriv_planar_log_eq hU (by norm_num) hΦ hpos (Ψ := Ψ) rfl
  have hev : (fun r : ℝ × ℝ ↦ lineDeriv ℝ Φ r (1, 0) / Φ r) =ᶠ[𝓝 (0, 0)]
      fun r : ℝ × ℝ ↦ lineDeriv ℝ Ψ r (1, 0) := by
    filter_upwards [hU.mem_nhds h0] with r hr
    exact (hlog r hr (1, 0)).symm
  have hR1 : lineDeriv ℝ (fun x ↦ lineDeriv ℝ ξ x u / ξ x) p v =
      lineDeriv ℝ (fun r : ℝ × ℝ ↦ lineDeriv ℝ Φ r (1, 0) / Φ r) (0, 0) (0, 1) := by
    rw [lineDeriv_planar_zero_dir (fun x ↦ lineDeriv ℝ ξ x u / ξ x) p u v v (0, 1)
      (by simp [planeAffineCLM])]
    congr 1 with r
    have h2 := iterSliceDeriv_planar_word ξ p u v [true] r
    simpa [twoDirChoice, twoCoordUnit, planarSlice_apply, Φ] using congrArg (· / Φ r) h2
  have hR2 : iterSliceDeriv [u, v] (fun x ↦ Real.log (ξ x)) p =
      iterSliceDeriv [(1, 0), (0, 1)] Ψ (0, 0) := by
    simpa [twoDirChoice, twoCoordUnit, Ψ, Φ, planarSlice_def] using
      iterSliceDeriv_planar_word (fun x ↦ Real.log (ξ x)) p u v [true, false] (0, 0)
  rw [h1, hR1, hev.lineDeriv_eq, hR2, iterSliceDeriv_cons, iterSliceDeriv_singleton]

private lemma hirota_four_uuuv_div_eq_log_planar_on {ξ : E → ℝ} {p u v : E} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {k : ℕ} (hk : 4 ≤ k)
    (hΦ : ContDiffOn ℝ k (planarSlice ξ p u v) U)
    (hpos : ∀ q ∈ U, 0 < planarSlice ξ p u v q) :
    ∀ q ∈ U,
      hirota [u, u, u, v] ξ ξ (p + q.1 • u + q.2 • v) /
          (2 * (ξ (p + q.1 • u + q.2 • v)) ^ 2) =
        iterSliceDeriv [(1, 0), (1, 0), (1, 0), (0, 1)]
            (fun r ↦ Real.log (planarSlice ξ p u v r)) q +
          6 * iterSliceDeriv [(1, 0), (1, 0)] (fun r ↦ Real.log (planarSlice ξ p u v r)) q *
            iterSliceDeriv [(1, 0), (0, 1)] (fun r ↦ Real.log (planarSlice ξ p u v r)) q := by
  intro q hq
  let Φ := planarSlice ξ p u v
  let Ψ := fun r ↦ Real.log (Φ r)
  have hmul := lineDeriv_planar_mul_log_eq hU (by omega : 1 ≤ k) hΦ hpos (Ψ := Ψ) rfl
  have hΦ0 : planarSlice ξ p u v q ≠ 0 := (hpos q hq).ne'
  have hΦu : lineDeriv ℝ Φ q (1, 0) = Φ q * lineDeriv ℝ Ψ q (1, 0) := hmul q hq (1, 0)
  have hΦv : lineDeriv ℝ Φ q (0, 1) = Φ q * lineDeriv ℝ Ψ q (0, 1) := hmul q hq (0, 1)
  have hΦuu := bell_uu_on hU (by omega) hΦ hpos q hq
  have hΦuv := bell_uv_on hU (by omega) hΦ hpos q hq
  have hΦuuu := bell_uuu_on hU (by omega) hΦ hpos q hq
  have hΦuuv := bell_uuv_on hU (by omega) hΦ hpos q hq
  have hΦuuuv := bell_uuuv_on hU hk hΦ hpos q hq
  have hw_u : lineDeriv ℝ ξ (p + q.1 • u + q.2 • v) u = lineDeriv ℝ Φ q (1, 0) := by
    simpa [twoDirChoice, twoCoordUnit] using iterSliceDeriv_planar_word ξ p u v [true] q
  have hw_v : lineDeriv ℝ ξ (p + q.1 • u + q.2 • v) v = lineDeriv ℝ Φ q (0, 1) := by
    simpa [twoDirChoice, twoCoordUnit] using iterSliceDeriv_planar_word ξ p u v [false] q
  have hw_uu : iterSliceDeriv [u, u] ξ (p + q.1 • u + q.2 • v) =
      iterSliceDeriv [(1, 0), (1, 0)] Φ q := by
    simpa [twoDirChoice, twoCoordUnit] using iterSliceDeriv_planar_word ξ p u v [true, true] q
  have hw_uv : iterSliceDeriv [u, v] ξ (p + q.1 • u + q.2 • v) =
      iterSliceDeriv [(1, 0), (0, 1)] Φ q := by
    simpa [twoDirChoice, twoCoordUnit] using iterSliceDeriv_planar_word ξ p u v [true, false] q
  have hw_uuu : iterSliceDeriv [u, u, u] ξ (p + q.1 • u + q.2 • v) =
      iterSliceDeriv [(1, 0), (1, 0), (1, 0)] Φ q := by
    simpa [twoDirChoice, twoCoordUnit] using
      iterSliceDeriv_planar_word ξ p u v [true, true, true] q
  have hw_uuv : iterSliceDeriv [u, u, v] ξ (p + q.1 • u + q.2 • v) =
      iterSliceDeriv [(1, 0), (1, 0), (0, 1)] Φ q := by
    simpa [twoDirChoice, twoCoordUnit] using
      iterSliceDeriv_planar_word ξ p u v [true, true, false] q
  have hw_uuuv : iterSliceDeriv [u, u, u, v] ξ (p + q.1 • u + q.2 • v) =
      iterSliceDeriv [(1, 0), (1, 0), (1, 0), (0, 1)] Φ q := by
    simpa [twoDirChoice, twoCoordUnit] using
      iterSliceDeriv_planar_word ξ p u v [true, true, true, false] q
  rw [hirota_four_uuuv_self, show ξ (p + q.1 • u + q.2 • v) = Φ q from rfl,
    hw_u, hw_v, hw_uu, hw_uv, hw_uuu, hw_uuv, hw_uuuv,
    hΦu, hΦv, hΦuu, hΦuv, hΦuuu, hΦuuv, hΦuuuv]
  dsimp only [Φ, Ψ]
  field_simp [hΦ0]
  ring

/-- Fourth-order Hirota–Bell identity on an open planar `C^4` positivity domain:
`D_{u, u, u, v}(ξ · ξ)(p) / (2 ξ(p)^2)` equals
`D_{u, u, u, v}(ln ξ)(p) + 6 D_{u, u}(ln ξ)(p) D_{u, v}(ln ξ)(p)`. -/
theorem hirota_four_uuuv_div_eq_log {ξ : E → ℝ} {p u v : E} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (h0 : (0, 0) ∈ U)
    (hΦ : ContDiffOn ℝ 4 (planarSlice ξ p u v) U)
    (hpos : ∀ q ∈ U, 0 < planarSlice ξ p u v q) :
    hirota [u, u, u, v] ξ ξ p / (2 * (ξ p) ^ 2) =
      iterSliceDeriv [u, u, u, v] (fun x ↦ Real.log (ξ x)) p +
        6 * iterSliceDeriv [u, u] (fun x ↦ Real.log (ξ x)) p *
          iterSliceDeriv [u, v] (fun x ↦ Real.log (ξ x)) p := by
  have hq0 := hirota_four_uuuv_div_eq_log_planar_on hU le_rfl hΦ hpos (0, 0) h0
  have hp0 : p + (0 : ℝ) • u + (0 : ℝ) • v = p := by simp
  rw [hp0] at hq0
  have h4 := iterSliceDeriv_planar_word (fun x ↦ Real.log (ξ x)) p u v
    [true, true, true, false] (0, 0)
  have h2u := iterSliceDeriv_planar_word (fun x ↦ Real.log (ξ x)) p u v [true, true] (0, 0)
  have h2v := iterSliceDeriv_planar_word (fun x ↦ Real.log (ξ x)) p u v [true, false] (0, 0)
  simp only [List.map_cons, List.map_nil, twoDirChoice, twoCoordUnit, zero_smul,
    add_zero, planarSlice_def] at h4 h2u h2v
  simp only [planarSlice_def] at hq0
  rw [← h4, ← h2u, ← h2v] at hq0
  exact hq0

/-- Fifth-order differentiated potential–bilinear identity for `w = D_u(ln ξ)` on an open planar
`C^5` positivity domain. -/
theorem lineDeriv_hirota_four_uuuv_div_eq {ξ : E → ℝ} {p u v : E} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (h0 : (0, 0) ∈ U)
    (hΦ : ContDiffOn ℝ 5 (planarSlice ξ p u v) U)
    (hpos : ∀ q ∈ U, 0 < planarSlice ξ p u v q) :
    let w : E → ℝ := fun x ↦ lineDeriv ℝ (fun y ↦ Real.log (ξ y)) x u
    lineDeriv ℝ (fun x ↦ hirota [u, u, u, v] ξ ξ x / (2 * (ξ x) ^ 2)) p u =
      iterSliceDeriv [u, u, u, v] w p +
        6 * (lineDeriv ℝ w p u * iterSliceDeriv [u, v] w p +
          lineDeriv ℝ w p v * iterSliceDeriv [u, u] w p) := by
  intro w
  let Φ := planarSlice ξ p u v
  let Ψ := fun r ↦ Real.log (Φ r)
  have hΨ : ContDiffOn ℝ 5 Ψ U := hΦ.log fun r hr ↦ (hpos r hr).ne'
  have hplan := hirota_four_uuuv_div_eq_log_planar_on hU (by norm_num) hΦ hpos
  have hev : planarSlice (fun x ↦ hirota [u, u, u, v] ξ ξ x / (2 * (ξ x) ^ 2)) p u v =ᶠ[𝓝 (0, 0)]
      fun q : ℝ × ℝ ↦ iterSliceDeriv [(1, 0), (1, 0), (1, 0), (0, 1)] Ψ q +
        6 * iterSliceDeriv [(1, 0), (1, 0)] Ψ q * iterSliceDeriv [(1, 0), (0, 1)] Ψ q := by
    filter_upwards [hU.mem_nhds h0] with q hq
    exact hplan q hq
  have hL : lineDeriv ℝ (fun x ↦ hirota [u, u, u, v] ξ ξ x / (2 * (ξ x) ^ 2)) p u =
      lineDeriv ℝ (planarSlice (fun x ↦ hirota [u, u, u, v] ξ ξ x / (2 * (ξ x) ^ 2)) p u v)
        (0, 0) (1, 0) :=
    lineDeriv_planar_zero_dir _ p u v u (1, 0) (by simp [planeAffineCLM])
  have hd4 : LineDifferentiableAt ℝ
      (iterSliceDeriv [(1, 0), (1, 0), (1, 0), (0, 1)] Ψ) (0, 0) (1, 0) :=
    lineDifferentiableAt_iterSliceDeriv hU [(1, 0), (1, 0), (1, 0), (0, 1)] (by norm_num) hΨ h0
      (1, 0)
  have hd2u : LineDifferentiableAt ℝ (iterSliceDeriv [(1, 0), (1, 0)] Ψ) (0, 0) (1, 0) :=
    lineDifferentiableAt_iterSliceDeriv hU [(1, 0), (1, 0)] (by norm_num) hΨ h0 (1, 0)
  have hd2v : LineDifferentiableAt ℝ (iterSliceDeriv [(1, 0), (0, 1)] Ψ) (0, 0) (1, 0) :=
    lineDifferentiableAt_iterSliceDeriv hU [(1, 0), (0, 1)] (by norm_num) hΨ h0 (1, 0)
  have h3 : LineDifferentiableAt ℝ (fun q ↦ 6 * iterSliceDeriv [(1, 0), (1, 0)] Ψ q)
      (0, 0) (1, 0) :=
    lineDifferentiableAt_planar_const_mul 6 hd2u
  have hd6 : LineDifferentiableAt ℝ
      (fun q ↦ 6 * iterSliceDeriv [(1, 0), (1, 0)] Ψ q * iterSliceDeriv [(1, 0), (0, 1)] Ψ q)
      (0, 0) (1, 0) :=
    lineDifferentiableAt_planar_mul h3 hd2v
  have hd_mul6 : lineDeriv ℝ
      (fun q ↦ (6 * iterSliceDeriv [(1, 0), (1, 0)] Ψ q) * iterSliceDeriv [(1, 0), (0, 1)] Ψ q)
      (0, 0) (1, 0) =
      6 * (iterSliceDeriv [(1, 0), (1, 0), (1, 0)] Ψ (0, 0) *
          iterSliceDeriv [(1, 0), (0, 1)] Ψ (0, 0) +
        iterSliceDeriv [(1, 0), (1, 0)] Ψ (0, 0) *
          iterSliceDeriv [(1, 0), (0, 1), (1, 0)] Ψ (0, 0)) := by
    rw [lineDeriv_mul_of_lineDifferentiableAt h3 hd2v,
      show lineDeriv ℝ (fun q ↦ 6 * iterSliceDeriv [(1, 0), (1, 0)] Ψ q) (0, 0) (1, 0) =
        6 * lineDeriv ℝ (iterSliceDeriv [(1, 0), (1, 0)] Ψ) (0, 0) (1, 0) from
          iterSliceDeriv_const_mul [(1, 0)] 6 (iterSliceDeriv [(1, 0), (1, 0)] Ψ) (0, 0),
      ← iterSliceDeriv_concat, ← iterSliceDeriv_concat]
    dsimp
    ring
  have hperm4 : iterSliceDeriv [(1, 0), (1, 0), (1, 0), (0, 1), (1, 0)] Ψ (0, 0) =
      iterSliceDeriv [(1, 0), (1, 0), (1, 0), (1, 0), (0, 1)] Ψ (0, 0) := by
    have hp : ([(1, 0), (1, 0), (1, 0), (0, 1), (1, 0)] : List (ℝ × ℝ)).Perm
        [(1, 0), (1, 0), (1, 0), (1, 0), (0, 1)] := by
      refine .cons _ (.cons _ (.cons _ (.swap _ _ [])))
    exact hp.iterSliceDeriv_eq_of_contDiffOn hU hΨ (by norm_num) h0
  have hperm2 : iterSliceDeriv [(1, 0), (0, 1), (1, 0)] Ψ (0, 0) =
      iterSliceDeriv [(1, 0), (1, 0), (0, 1)] Ψ (0, 0) := by
    have hp : ([(1, 0), (0, 1), (1, 0)] : List (ℝ × ℝ)).Perm [(1, 0), (1, 0), (0, 1)] :=
      .cons _ (.swap _ _ [])
    exact hp.iterSliceDeriv_eq_of_contDiffOn hU hΨ (by norm_num) h0
  have hw4 : iterSliceDeriv [u, u, u, v] w p =
      iterSliceDeriv [(1, 0), (1, 0), (1, 0), (1, 0), (0, 1)] Ψ (0, 0) := by
    have hw := iterSliceDeriv_planar_word (fun x ↦ Real.log (ξ x)) p u v
      [true, true, true, true, false] (0, 0)
    simpa [twoDirChoice, twoCoordUnit, iterSliceDeriv_cons, w, Φ, Ψ, planarSlice_def]
      using hw
  have hwu : lineDeriv ℝ w p u = iterSliceDeriv [(1, 0), (1, 0)] Ψ (0, 0) := by
    have hw := iterSliceDeriv_planar_word (fun x ↦ Real.log (ξ x)) p u v [true, true] (0, 0)
    simpa [twoDirChoice, twoCoordUnit, iterSliceDeriv_cons, w, Φ, Ψ, planarSlice_def]
      using hw
  have hwv : lineDeriv ℝ w p v = iterSliceDeriv [(1, 0), (0, 1)] Ψ (0, 0) := by
    have hw := iterSliceDeriv_planar_word (fun x ↦ Real.log (ξ x)) p u v [true, false] (0, 0)
    simpa [twoDirChoice, twoCoordUnit, iterSliceDeriv_cons, w, Φ, Ψ, planarSlice_def]
      using hw
  have hwuu : iterSliceDeriv [u, u] w p = iterSliceDeriv [(1, 0), (1, 0), (1, 0)] Ψ (0, 0) := by
    have hw := iterSliceDeriv_planar_word (fun x ↦ Real.log (ξ x)) p u v
      [true, true, true] (0, 0)
    simpa [twoDirChoice, twoCoordUnit, iterSliceDeriv_cons, w, Φ, Ψ, planarSlice_def]
      using hw
  have hwuv : iterSliceDeriv [u, v] w p = iterSliceDeriv [(1, 0), (1, 0), (0, 1)] Ψ (0, 0) := by
    have hw := iterSliceDeriv_planar_word (fun x ↦ Real.log (ξ x)) p u v
      [true, true, false] (0, 0)
    simpa [twoDirChoice, twoCoordUnit, iterSliceDeriv_cons, w, Φ, Ψ, planarSlice_def]
      using hw
  rw [hL, hev.lineDeriv_eq, lineDeriv_add_of_lineDifferentiableAt hd4 hd6,
    show lineDeriv ℝ (iterSliceDeriv [(1, 0), (1, 0), (1, 0), (0, 1)] Ψ) (0, 0) (1, 0) =
      iterSliceDeriv [(1, 0), (1, 0), (1, 0), (0, 1), (1, 0)] Ψ (0, 0) from by
      rw [← iterSliceDeriv_concat]; rfl]
  rw [hd_mul6, hperm4, hperm2, hw4, hwu, hwv, hwuu, hwuv]
  ring

/-- Potential–bilinear identity for `W = (6 / ρ) D_u(ln ξ)` with `ρ ≠ 0` on an open planar `C^5`
positivity domain. -/
theorem hirota_potential_fourth {ξ : E → ℝ} {p u v : E} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (h0 : (0, 0) ∈ U)
    (hΦ : ContDiffOn ℝ 5 (planarSlice ξ p u v) U)
    (hpos : ∀ q ∈ U, 0 < planarSlice ξ p u v q) {ρ : ℝ} (hρ : ρ ≠ 0) :
    let W : E → ℝ := fun x ↦ (6 / ρ) * lineDeriv ℝ (fun y ↦ Real.log (ξ y)) x u
    ρ * (lineDeriv ℝ W p u * iterSliceDeriv [u, v] W p +
        lineDeriv ℝ W p v * iterSliceDeriv [u, u] W p) +
      iterSliceDeriv [u, u, u, v] W p =
      (6 / ρ) * lineDeriv ℝ (fun x ↦ hirota [u, u, u, v] ξ ξ x / (2 * (ξ x) ^ 2)) p u := by
  intro W
  let w : E → ℝ := fun x ↦ lineDeriv ℝ (fun y ↦ Real.log (ξ y)) x u
  have h5 := lineDeriv_hirota_four_uuuv_div_eq hU h0 hΦ hpos
  have hW : W = fun x ↦ (6 / ρ) * w x := rfl
  have hWu : lineDeriv ℝ W p u = (6 / ρ) * lineDeriv ℝ w p u := by
    simpa [hW] using iterSliceDeriv_const_mul [u] (6 / ρ) w p
  have hWv : lineDeriv ℝ W p v = (6 / ρ) * lineDeriv ℝ w p v := by
    simpa [hW] using iterSliceDeriv_const_mul [v] (6 / ρ) w p
  have hWuu : iterSliceDeriv [u, u] W p = (6 / ρ) * iterSliceDeriv [u, u] w p := by
    simpa [hW] using iterSliceDeriv_const_mul [u, u] (6 / ρ) w p
  have hWuv : iterSliceDeriv [u, v] W p = (6 / ρ) * iterSliceDeriv [u, v] w p := by
    simpa [hW] using iterSliceDeriv_const_mul [u, v] (6 / ρ) w p
  have hW4 : iterSliceDeriv [u, u, u, v] W p = (6 / ρ) * iterSliceDeriv [u, u, u, v] w p := by
    simpa [hW] using iterSliceDeriv_const_mul [u, u, u, v] (6 / ρ) w p
  rw [h5, hWu, hWv, hWuu, hWuv, hW4]
  field_simp [hρ]
  ring

private lemma planar_slice_open_mem_pos {ξ : E → ℝ} {s : Set E} (hs : IsOpen s)
    {k : ℕ} (hξ : ContDiffOn ℝ k ξ s) (hpos : ∀ x ∈ s, 0 < ξ x)
    {p : E} (hp : p ∈ s) (u v : E) :
    let U : Set (ℝ × ℝ) := (fun q : ℝ × ℝ ↦ p + planeAffineCLM u v q) ⁻¹' s
    IsOpen U ∧ (0, 0) ∈ U ∧ ContDiffOn ℝ k (planarSlice ξ p u v) U ∧
      ∀ q ∈ U, 0 < planarSlice ξ p u v q := by
  let S : ℝ × ℝ → E := fun q ↦ p + planeAffineCLM u v q
  have hS : ContDiff ℝ k S := contDiff_const.add (planeAffineCLM u v).contDiff
  refine ⟨hs.preimage hS.continuous, by simp [hp], ?_, fun q hq ↦ ?_⟩
  · simpa only [Function.comp_def, planarSlice_def, S, planeAffineCLM_apply, add_assoc] using
      (hξ.comp hS.contDiffOn (Set.mapsTo_preimage S s))
  · simpa only [planarSlice_apply, S, planeAffineCLM_apply, add_assoc] using hpos (S q) hq

/-- Open-set `ContDiffOn` specialization of `hirota_pair_div_eq_lineDeriv_div`. -/
theorem hirota_pair_div_eq_lineDeriv_div_of_contDiffOn {ξ : E → ℝ} {s : Set E} (hs : IsOpen s)
    (hξ : ContDiffOn ℝ 2 ξ s) (hpos : ∀ x ∈ s, 0 < ξ x) {p : E} (hp : p ∈ s) (u v : E) :
    hirota [u, v] ξ ξ p / (2 * (ξ p) ^ 2) =
      lineDeriv ℝ (fun x ↦ lineDeriv ℝ ξ x u / ξ x) p v := by
  rcases planar_slice_open_mem_pos hs hξ hpos hp u v with ⟨hU, h0, hΦ, hpU⟩
  exact hirota_pair_div_eq_lineDeriv_div hU h0 hΦ hpU

/-- Open-set `ContDiffOn` specialization of `hirota_pair_div_eq_log`. -/
theorem hirota_pair_div_eq_log_of_contDiffOn {ξ : E → ℝ} {s : Set E} (hs : IsOpen s)
    (hξ : ContDiffOn ℝ 2 ξ s) (hpos : ∀ x ∈ s, 0 < ξ x) {p : E} (hp : p ∈ s) (u v : E) :
    hirota [u, v] ξ ξ p / (2 * (ξ p) ^ 2) =
      iterSliceDeriv [u, v] (fun x ↦ Real.log (ξ x)) p := by
  rcases planar_slice_open_mem_pos hs hξ hpos hp u v with ⟨hU, h0, hΦ, hpU⟩
  exact hirota_pair_div_eq_log hU h0 hΦ hpU

/-- Open-set `ContDiffOn` specialization of `hirota_four_uuuv_div_eq_log`. -/
theorem hirota_four_uuuv_div_eq_log_of_contDiffOn {ξ : E → ℝ} {s : Set E} (hs : IsOpen s)
    (hξ : ContDiffOn ℝ 4 ξ s) (hpos : ∀ x ∈ s, 0 < ξ x) {p : E} (hp : p ∈ s) (u v : E) :
    hirota [u, u, u, v] ξ ξ p / (2 * (ξ p) ^ 2) =
      iterSliceDeriv [u, u, u, v] (fun x ↦ Real.log (ξ x)) p +
        6 * iterSliceDeriv [u, u] (fun x ↦ Real.log (ξ x)) p *
          iterSliceDeriv [u, v] (fun x ↦ Real.log (ξ x)) p := by
  rcases planar_slice_open_mem_pos hs hξ hpos hp u v with ⟨hU, h0, hΦ, hpU⟩
  exact hirota_four_uuuv_div_eq_log hU h0 hΦ hpU

/-- Open-set `ContDiffOn` specialization of `hirota_potential_fourth`. -/
theorem hirota_potential_fourth_of_contDiffOn {ξ : E → ℝ} {s : Set E} (hs : IsOpen s)
    (hξ : ContDiffOn ℝ 5 ξ s) (hpos : ∀ x ∈ s, 0 < ξ x) {p : E} (hp : p ∈ s)
    (u v : E) {ρ : ℝ} (hρ : ρ ≠ 0) :
    let W : E → ℝ := fun x ↦ (6 / ρ) * lineDeriv ℝ (fun y ↦ Real.log (ξ y)) x u
    ρ * (lineDeriv ℝ W p u * iterSliceDeriv [u, v] W p +
        lineDeriv ℝ W p v * iterSliceDeriv [u, u] W p) +
      iterSliceDeriv [u, u, u, v] W p =
      (6 / ρ) * lineDeriv ℝ (fun x ↦ hirota [u, u, u, v] ξ ξ x / (2 * (ξ x) ^ 2)) p u := by
  rcases planar_slice_open_mem_pos hs hξ hpos hp u v with ⟨hU, h0, hΦ, hpU⟩
  exact hirota_potential_fourth hU h0 hΦ hpU hρ

/-- Coordinate specialization of `hirota_pair_div_eq_log_of_contDiffOn` on `ℝ^d`. -/
theorem hirotaCoord_pair_div_eq_log_of_contDiffOn {d : ℕ}
    {ξ : EuclideanSpace ℝ (Fin d) → ℝ} {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : IsOpen s) (hξ : ContDiffOn ℝ 2 ξ s) (hpos : ∀ x ∈ s, 0 < ξ x)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ s) (i j : Fin d) :
    hirotaCoord [i, j] ξ ξ p / (2 * (ξ p) ^ 2) =
      coordSliceDeriv [i, j] (fun x ↦ Real.log (ξ x)) p := by
  rw [hirotaCoord_def, coordSliceDeriv_def]
  exact hirota_pair_div_eq_log_of_contDiffOn hs hξ hpos hp
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Coordinate specialization of `hirota_four_uuuv_div_eq_log_of_contDiffOn` on `ℝ^d`. -/
theorem hirotaCoord_four_uuuv_div_eq_log_of_contDiffOn {d : ℕ}
    {ξ : EuclideanSpace ℝ (Fin d) → ℝ} {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : IsOpen s) (hξ : ContDiffOn ℝ 4 ξ s) (hpos : ∀ x ∈ s, 0 < ξ x)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ s) (i j : Fin d) :
    hirotaCoord [i, i, i, j] ξ ξ p / (2 * (ξ p) ^ 2) =
      coordSliceDeriv [i, i, i, j] (fun x ↦ Real.log (ξ x)) p +
        6 * coordSliceDeriv [i, i] (fun x ↦ Real.log (ξ x)) p *
          coordSliceDeriv [i, j] (fun x ↦ Real.log (ξ x)) p := by
  rw [hirotaCoord_def, coordSliceDeriv_def, coordSliceDeriv_def, coordSliceDeriv_def]
  exact hirota_four_uuuv_div_eq_log_of_contDiffOn hs hξ hpos hp
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Coordinate specialization of `hirota_potential_fourth_of_contDiffOn` on `ℝ^d`. -/
theorem hirotaCoord_potential_fourth_of_contDiffOn {d : ℕ}
    {ξ : EuclideanSpace ℝ (Fin d) → ℝ} {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : IsOpen s) (hξ : ContDiffOn ℝ 5 ξ s) (hpos : ∀ x ∈ s, 0 < ξ x)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ s) (i j : Fin d) {ρ : ℝ} (hρ : ρ ≠ 0) :
    let W : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x ↦ (6 / ρ) * coordSliceDeriv [i] (fun y ↦ Real.log (ξ y)) x
    ρ * (coordSliceDeriv [i] W p * coordSliceDeriv [i, j] W p +
        coordSliceDeriv [j] W p * coordSliceDeriv [i, i] W p) +
      coordSliceDeriv [i, i, i, j] W p =
      (6 / ρ) * coordSliceDeriv [i]
        (fun x ↦ hirotaCoord [i, i, i, j] ξ ξ x / (2 * (ξ x) ^ 2)) p := by
  have h := hirota_potential_fourth_of_contDiffOn hs hξ hpos hp
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) hρ
  simpa only [hirotaCoord_def, coordSliceDeriv_def, iterSliceDeriv_singleton,
    List.map_cons, List.map_nil] using h

end MainLogIdentities

end HirotaBilinear
