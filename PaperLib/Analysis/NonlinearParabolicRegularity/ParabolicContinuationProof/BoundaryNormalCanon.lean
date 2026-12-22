module

public import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.SpaceTimeHierarchy

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.PDE.Parabolic.Holder.Restriction

/-!
# Canonical Space-Time Partial Derivatives and Single-Direction Faà di Bruno

Provides the domain-independent canonical partial derivative helpers (`canonPartial`,
`canonDirDeriv`) on open space-time products `U_op ×ˢ Ioo 0 T` and `ParabolicC2HolderSpace`
jet-continuity bridges used by `BoundaryNormalDeriv`.

## Main declarations

* `TauCeti.PDE.canonPartial`
* `TauCeti.PDE.canonDirDeriv`
* `TauCeti.PDE.iterated_singleDir_deriv_comp`
* `TauCeti.PDE.jet4_eq_canon_of_open`
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology TauCeti ParabolicSpaceTime ParabolicC2HolderSpace
open scoped ContDiff Matrix.Norms.Elementwise NNReal ENNReal BoundedContinuousFunction

/-! ### Section 1: Canonical partial derivatives and iterated single-direction Faà di Bruno -/

section CanonicalDerivs

variable {n : ℕ}

/-- Recursive canonical space-time partial derivative `∂_x^L ∂_t^k u` on open space-time sets. -/
@[expose] def canonPartial (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    List (Fin n) → ℕ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ
  | [], 0, x, t => u x t
  | [], k + 1, x, t => deriv (fun s ↦ canonPartial u [] k x s) t
  | i :: L, k, x, t =>
      deriv (fun s : ℝ ↦ canonPartial u L k (x + s • EuclideanSpace.single i 1) t) 0

/-- Base case `canonPartial u [] 0 x t = u x t`. -/
@[simp] lemma canonPartial_nil_zero (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : canonPartial u [] 0 x t = u x t := by
  simp [canonPartial]

private lemma deriv_time_eq_fderiv {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hf : ContDiffAt ℝ ∞ (uncurry f) (x, t)) :
    HasDerivAt (fun s : ℝ ↦ f x s) (fderiv ℝ (uncurry f) (x, t) (0, 1)) t ∧
      deriv (fun s : ℝ ↦ f x s) t = fderiv ℝ (uncurry f) (x, t) (0, 1) := by
  have hline : HasDerivAt (fun s : ℝ ↦ (x, s)) ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have hd : HasDerivAt (fun s : ℝ ↦ f x s) (fderiv ℝ (uncurry f) (x, t) (0, 1)) t :=
    (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hline
  exact ⟨hd, hd.deriv⟩

private lemma deriv_space_eq_fderiv {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (e : EuclideanSpace ℝ (Fin n)) {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hf : ContDiffAt ℝ ∞ (uncurry f) (x, t)) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • e) t) (fderiv ℝ (uncurry f) (x, t) (e, 0)) 0 ∧
      deriv (fun s : ℝ ↦ f (x + s • e) t) 0 = fderiv ℝ (uncurry f) (x, t) (e, 0) := by
  have hline : HasDerivAt (fun s : ℝ ↦ (x + s • e, t)) (e, (0 : ℝ)) 0 := by
    have hx : HasDerivAt (fun s : ℝ ↦ x + s • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
    exact hx.prodMk (hasDerivAt_const (0 : ℝ) t)
  have hf0 : ContDiffAt ℝ ∞ (uncurry f) (x + (0 : ℝ) • e, t) := by simpa using hf
  have hd : HasDerivAt (fun s : ℝ ↦ f (x + s • e) t) (fderiv ℝ (uncurry f) (x, t) (e, 0)) 0 := by
    have hfd := (hf0.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hline
    simpa [Function.comp_def] using hfd
  exact ⟨hd, hd.deriv⟩

/-- Smoothness `ContDiffOn ℝ ∞` of `canonPartial u L k` on an open space-time set `O`. -/
lemma contDiffOn_canonPartial {O : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hO : IsOpen O)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hu : ContDiffOn ℝ ∞ (uncurry u) O) :
    ∀ L k, ContDiffOn ℝ ∞ (uncurry (canonPartial u L k)) O := by
  intro L
  induction L with
  | nil =>
    intro k
    induction k with
    | zero =>
      have heq : uncurry (canonPartial u [] 0) = uncurry u := by
        ext ⟨x, t⟩; simp
      rw [heq]; exact hu
    | succ k ih =>
      have hfd : ContDiffOn ℝ ∞
          (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
            fderiv ℝ (uncurry (canonPartial u [] k)) z (0, 1)) O := by
        intro z hz
        exact (((ih.contDiffAt (hO.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).clm_apply
          contDiffAt_const).contDiffWithinAt
      refine hfd.congr fun z hz ↦ ?_
      rw [show uncurry (canonPartial u [] (k + 1)) z = canonPartial u [] (k + 1) z.1 z.2 from rfl,
        canonPartial]
      exact (deriv_time_eq_fderiv (ih.contDiffAt (hO.mem_nhds hz))).2
  | cons i L' ih =>
    intro k
    have hfd : ContDiffOn ℝ ∞
        (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
          fderiv ℝ (uncurry (canonPartial u L' k)) z (EuclideanSpace.single i 1, 0)) O := by
      intro z hz
      exact ((((ih k).contDiffAt (hO.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).clm_apply
        contDiffAt_const).contDiffWithinAt
    refine hfd.congr fun z hz ↦ ?_
    rw [show uncurry (canonPartial u (i :: L') k) z = canonPartial u (i :: L') k z.1 z.2 from rfl,
      canonPartial]
    exact (deriv_space_eq_fderiv (EuclideanSpace.single i 1)
      ((ih k).contDiffAt (hO.mem_nhds hz))).2

/-- Directional spatial `HasDerivAt` identity for `canonPartial u L k` on an open set `O`. -/
lemma hasDerivAt_canonPartial_space {O : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hO : IsOpen O) {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hu : ContDiffOn ℝ ∞ (uncurry u) O)
    (L : List (Fin n)) (k : ℕ) (i : Fin n) {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hxt : (x, t) ∈ O) :
    HasDerivAt (fun s : ℝ ↦ canonPartial u L k (x + s • EuclideanSpace.single i 1) t)
      (canonPartial u (i :: L) k x t) 0 := by
  have hcd := (contDiffOn_canonPartial hO hu L k).contDiffAt (hO.mem_nhds hxt)
  have hd := deriv_space_eq_fderiv (EuclideanSpace.single i 1) hcd
  rw [canonPartial]
  exact hd.1.congr_deriv hd.2.symm

private lemma fderiv_apply_symm_open {O : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hO : IsOpen O)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hf : ContDiffOn ℝ ∞ (uncurry f) O)
    (v₁ v₂ : EuclideanSpace ℝ (Fin n) × ℝ) {z : EuclideanSpace ℝ (Fin n) × ℝ} (hz : z ∈ O) :
    fderiv ℝ (fun w ↦ fderiv ℝ (uncurry f) w v₁) z v₂ =
      fderiv ℝ (fun w ↦ fderiv ℝ (uncurry f) w v₂) z v₁ := by
  have hf_at : ContDiffAt ℝ ∞ (uncurry f) z := hf.contDiffAt (hO.mem_nhds hz)
  have hfd_at : DifferentiableAt ℝ (fderiv ℝ (uncurry f)) z :=
    (hf_at.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h1 : fderiv ℝ (fun w ↦ fderiv ℝ (uncurry f) w v₁) z v₂ =
      fderiv ℝ (fderiv ℝ (uncurry f)) z v₂ v₁ := by
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ v₁).hasFDerivAt.comp z hfd_at.hasFDerivAt)
    simpa [Function.comp_def] using DFunLike.congr_fun hcomp.fderiv v₂
  have h2 : fderiv ℝ (fun w ↦ fderiv ℝ (uncurry f) w v₂) z v₁ =
      fderiv ℝ (fderiv ℝ (uncurry f)) z v₁ v₂ := by
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ v₂).hasFDerivAt.comp z hfd_at.hasFDerivAt)
    simpa [Function.comp_def] using DFunLike.congr_fun hcomp.fderiv v₁
  have hsymm : fderiv ℝ (fderiv ℝ (uncurry f)) z v₂ v₁ =
      fderiv ℝ (fderiv ℝ (uncurry f)) z v₁ v₂ :=
    (hf_at.of_le (m := 2) (by simp)).isSymmSndFDerivAt (by simp) v₂ v₁
  rw [h1, h2, hsymm]

private lemma canonPartial_swap_cons {O : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hO : IsOpen O)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hu : ContDiffOn ℝ ∞ (uncurry u) O)
    (i j : Fin n) (L : List (Fin n)) (k : ℕ) {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hxt : (x, t) ∈ O) :
    canonPartial u (i :: j :: L) k x t = canonPartial u (j :: i :: L) k x t := by
  let f := canonPartial u L k
  have hf : ContDiffOn ℝ ∞ (uncurry f) O := contDiffOn_canonPartial hO hu L k
  have hL_j : ∀ w ∈ O,
      canonPartial u (j :: L) k w.1 w.2 =
        fderiv ℝ (uncurry f) w (EuclideanSpace.single j 1, 0) := fun w hw ↦ by
    rw [canonPartial]
    exact (deriv_space_eq_fderiv (EuclideanSpace.single j 1) (hf.contDiffAt (hO.mem_nhds hw))).2
  have hL_i : ∀ w ∈ O,
      canonPartial u (i :: L) k w.1 w.2 =
        fderiv ℝ (uncurry f) w (EuclideanSpace.single i 1, 0) := fun w hw ↦ by
    rw [canonPartial]
    exact (deriv_space_eq_fderiv (EuclideanSpace.single i 1) (hf.contDiffAt (hO.mem_nhds hw))).2
  have hev_j : uncurry (canonPartial u (j :: L) k) =ᶠ[𝓝 (x, t)]
      fun w ↦ fderiv ℝ (uncurry f) w (EuclideanSpace.single j 1, 0) :=
    Filter.eventually_of_mem (hO.mem_nhds hxt) fun w hw ↦ hL_j w hw
  have hev_i : uncurry (canonPartial u (i :: L) k) =ᶠ[𝓝 (x, t)]
      fun w ↦ fderiv ℝ (uncurry f) w (EuclideanSpace.single i 1, 0) :=
    Filter.eventually_of_mem (hO.mem_nhds hxt) fun w hw ↦ hL_i w hw
  have h1 : canonPartial u (i :: j :: L) k x t =
      fderiv ℝ (fun w ↦ fderiv ℝ (uncurry f) w (EuclideanSpace.single j 1, 0)) (x, t)
        (EuclideanSpace.single i 1, 0) := by
    rw [canonPartial, (deriv_space_eq_fderiv (EuclideanSpace.single i 1)
      ((contDiffOn_canonPartial hO hu (j :: L) k).contDiffAt (hO.mem_nhds hxt))).2,
      hev_j.fderiv_eq]
  have h2 : canonPartial u (j :: i :: L) k x t =
      fderiv ℝ (fun w ↦ fderiv ℝ (uncurry f) w (EuclideanSpace.single i 1, 0)) (x, t)
        (EuclideanSpace.single j 1, 0) := by
    rw [canonPartial, (deriv_space_eq_fderiv (EuclideanSpace.single j 1)
      ((contDiffOn_canonPartial hO hu (i :: L) k).contDiffAt (hO.mem_nhds hxt))).2,
      hev_i.fderiv_eq]
  rw [h1, h2]
  exact fderiv_apply_symm_open hO hf (EuclideanSpace.single j 1, 0)
    (EuclideanSpace.single i 1, 0) hxt

/-- Permutation symmetry of `canonPartial u L k` on an open space-time set `O`. -/
lemma canonPartial_perm {O : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hO : IsOpen O)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hu : ContDiffOn ℝ ∞ (uncurry u) O)
    {L₁ L₂ : List (Fin n)} (hp : L₁.Perm L₂) :
    ∀ k, ∀ z ∈ O, canonPartial u L₁ k z.1 z.2 = canonPartial u L₂ k z.1 z.2 := by
  induction hp with
  | nil => exact fun _ _ _ ↦ rfl
  | @cons i l₁ l₂ _ ih =>
    intro k z hz
    have hcont : ContinuousAt
        (fun s : ℝ ↦ (z.1 + s • EuclideanSpace.single i (1 : ℝ), z.2)) 0 :=
      (continuousAt_const.add (continuousAt_id.smul continuousAt_const)).prodMk continuousAt_const
    have hev : (fun s : ℝ ↦ canonPartial u l₁ k (z.1 + s • EuclideanSpace.single i 1) z.2) =ᶠ[𝓝 0]
        fun s : ℝ ↦ canonPartial u l₂ k (z.1 + s • EuclideanSpace.single i 1) z.2 := by
      filter_upwards [hcont.preimage_mem_nhds (hO.mem_nhds (by simpa using hz))] with s hs
      exact ih k _ hs
    rw [canonPartial, canonPartial, hev.deriv_eq]
  | swap i j l =>
    intro k z hz
    exact canonPartial_swap_cons hO hu j i l k hz
  | trans _ _ ih₁ ih₂ =>
    intro k z hz
    exact (ih₁ k z hz).trans (ih₂ k z hz)

/-- Time `HasDerivAt` identity for `canonPartial u L k` on an open space-time set `O`. -/
lemma hasDerivAt_canonPartial_time {O : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hO : IsOpen O)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hu : ContDiffOn ℝ ∞ (uncurry u) O)
    (L : List (Fin n)) (k : ℕ) {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hxt : (x, t) ∈ O) :
    HasDerivAt (fun s : ℝ ↦ canonPartial u L k x s) (canonPartial u L (k + 1) x t) t := by
  have heq : ∀ L', ∀ z ∈ O,
      canonPartial u L' (k + 1) z.1 z.2 =
        fderiv ℝ (uncurry (canonPartial u L' k)) z (0, 1) := by
    intro L'
    induction L' with
    | nil =>
      intro z hz
      rw [canonPartial]
      exact (deriv_time_eq_fderiv
        ((contDiffOn_canonPartial hO hu [] k).contDiffAt (hO.mem_nhds hz))).2
    | cons i L'' ih =>
      intro z hz
      let f := canonPartial u L'' k
      have hf : ContDiffOn ℝ ∞ (uncurry f) O := contDiffOn_canonPartial hO hu L'' k
      have hev_t : uncurry (canonPartial u L'' (k + 1)) =ᶠ[𝓝 z]
          fun w ↦ fderiv ℝ (uncurry f) w (0, 1) :=
        Filter.eventually_of_mem (hO.mem_nhds hz) fun w hw ↦ ih w hw
      have h_lhs : canonPartial u (i :: L'') (k + 1) z.1 z.2 =
          fderiv ℝ (fun w ↦ fderiv ℝ (uncurry f) w (0, 1)) z (EuclideanSpace.single i 1, 0) := by
        rw [canonPartial, (deriv_space_eq_fderiv (EuclideanSpace.single i 1)
          ((contDiffOn_canonPartial hO hu L'' (k + 1)).contDiffAt (hO.mem_nhds hz))).2,
          hev_t.fderiv_eq]
      have hev_x : uncurry (canonPartial u (i :: L'') k) =ᶠ[𝓝 z]
          fun w ↦ fderiv ℝ (uncurry f) w (EuclideanSpace.single i 1, 0) :=
        Filter.eventually_of_mem (hO.mem_nhds hz) fun w hw ↦ by
          rw [show uncurry (canonPartial u (i :: L'') k) w =
            canonPartial u (i :: L'') k w.1 w.2 from rfl, canonPartial]
          exact (deriv_space_eq_fderiv (EuclideanSpace.single i 1)
            (hf.contDiffAt (hO.mem_nhds hw))).2
      have h_rhs : fderiv ℝ (uncurry (canonPartial u (i :: L'') k)) z (0, 1) =
          fderiv ℝ (fun w ↦ fderiv ℝ (uncurry f) w (EuclideanSpace.single i 1, 0)) z (0, 1) := by
        rw [hev_x.fderiv_eq]
      rw [h_lhs, h_rhs]
      exact fderiv_apply_symm_open hO hf (0, 1) (EuclideanSpace.single i 1, 0) hz
  have hcd := (contDiffOn_canonPartial hO hu L k).contDiffAt (hO.mem_nhds hxt)
  have hd := (deriv_time_eq_fderiv hcd).1
  rwa [← heq L (x, t) hxt] at hd

/-- Iterated directional spatial derivative `canonDirDeriv` equals `canonPartial` on `O`. -/
@[expose] def canonDirDeriv (e : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : ℕ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ
  | 0, x, t => f x t
  | m + 1, x, t => deriv (fun s : ℝ ↦ canonDirDeriv e f m (x + s • e) t) 0

/-- Iterated single-axis derivative `canonDirDeriv` matches `canonPartial` with repeated indices. -/
lemma canonDirDeriv_canonPartial_eq {O : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hO : IsOpen O) {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hu : ContDiffOn ℝ ∞ (uncurry u) O)
    (i : Fin n) (L : List (Fin n)) (k m : ℕ) {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hxt : (x, t) ∈ O) :
    canonDirDeriv (EuclideanSpace.single i 1) (canonPartial u L k) m x t =
      canonPartial u (List.replicate m i ++ L) k x t := by
  induction m generalizing x with
  | zero => simp [canonDirDeriv]
  | succ m ih =>
    have hcont : ContinuousAt
        (fun s : ℝ ↦ (x + s • EuclideanSpace.single i (1 : ℝ), t)) 0 :=
      (continuousAt_const.add (continuousAt_id.smul continuousAt_const)).prodMk continuousAt_const
    have hev : (fun s : ℝ ↦ canonDirDeriv (EuclideanSpace.single i 1) (canonPartial u L k) m
          (x + s • EuclideanSpace.single i 1) t) =ᶠ[𝓝 0]
        fun s : ℝ ↦ canonPartial u (List.replicate m i ++ L) k
          (x + s • EuclideanSpace.single i 1) t := by
      filter_upwards [hcont.preimage_mem_nhds (hO.mem_nhds (by simpa using hxt))] with s hs
      exact ih hs
    rw [canonDirDeriv, List.replicate_succ, List.cons_append, hev.deriv_eq]
    exact (hasDerivAt_canonPartial_space hO hu (List.replicate m i ++ L) k i hxt).deriv

/-- Single-direction `ΦStep` Faà di Bruno identity for smooth compositions `H_op ∘ (Y 0)` on an
open space-time set `O`. -/
lemma iterated_singleDir_deriv_comp {E_in : Type*} [NormedAddCommGroup E_in]
    [NormedSpace ℝ E_in] {H_op : E_in → ℝ} (hH : ContDiff ℝ ∞ H_op)
    {O : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hO : IsOpen O) {e : EuclideanSpace ℝ (Fin n)}
    (Y : ℕ → EuclideanSpace ℝ (Fin n) → ℝ → E_in)
    (hY_deriv : ∀ j, ∀ x t, (x, t) ∈ O →
      HasDerivAt (fun s : ℝ ↦ Y j (x + s • e) t) (Y (j + 1) x t) 0) :
    ∀ k : ℕ, 1 ≤ k → ∀ x t, (x, t) ∈ O →
      canonDirDeriv e (fun x' t' ↦ H_op (Y 0 x' t')) k x t =
        fderiv ℝ H_op (Y 0 x t) (Y k x t) + ΦStep H_op k (fun j : Fin k ↦ Y j.val x t) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro x t hxt
    cases k with
    | zero =>
      rw [canonDirDeriv]
      have hd : HasDerivAt (fun s : ℝ ↦ H_op (Y 0 (x + s • e) t))
          (fderiv ℝ H_op (Y 0 x t) (Y 1 x t)) 0 := by
        have h0 : Y 0 (x + (0 : ℝ) • e) t = Y 0 x t := by simp
        have hfd := (hH.differentiable (by simp) (Y 0 x t)).hasFDerivAt
        rw [← h0] at hfd
        simpa [Function.comp_def] using hfd.comp_hasDerivAt 0 (hY_deriv 0 x t hxt)
      simp only [canonDirDeriv]
      rw [hd.deriv, ΦStep_one, add_zero]
    | succ k' =>
      have hk1 : 1 ≤ k' + 1 := by omega
      have hcont : ContinuousAt (fun s : ℝ ↦ (x + s • e, t)) 0 :=
        (continuousAt_const.add (continuousAt_id.smul continuousAt_const)).prodMk continuousAt_const
      have hev : (fun s : ℝ ↦ canonDirDeriv e (fun x' t' ↦ H_op (Y 0 x' t')) (k' + 1)
            (x + s • e) t) =ᶠ[𝓝 0]
          fun s : ℝ ↦ fderiv ℝ H_op (Y 0 (x + s • e) t) (Y (k' + 1) (x + s • e) t) +
            ΦStep H_op (k' + 1) (fun j : Fin (k' + 1) ↦ Y j.val (x + s • e) t) := by
        filter_upwards [hcont.preimage_mem_nhds (hO.mem_nhds (by simpa using hxt))] with s hs
        exact ih hk1 _ _ hs
      have hd_fderiv : HasDerivAt
          (fun s : ℝ ↦ fderiv ℝ H_op (Y 0 (x + s • e) t) (Y (k' + 1) (x + s • e) t))
          (fderiv ℝ (fderiv ℝ H_op) (Y 0 x t) (Y 1 x t) (Y (k' + 1) x t) +
            fderiv ℝ H_op (Y 0 x t) (Y (k' + 2) x t)) 0 := by
        have hfd1 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ H_op (Y 0 (x + s • e) t))
            (fderiv ℝ (fderiv ℝ H_op) (Y 0 x t) (Y 1 x t)) 0 := by
          have h0 : Y 0 (x + (0 : ℝ) • e) t = Y 0 x t := by simp
          have hfd := ((hH.fderiv_right (m := ∞) (by simp)).differentiable
            (by simp) (Y 0 x t)).hasFDerivAt
          rw [← h0] at hfd
          simpa [Function.comp_def] using hfd.comp_hasDerivAt 0 (hY_deriv 0 x t hxt)
        have h1 := hfd1.clm_apply (hY_deriv (k' + 1) x t hxt)
        simpa [zero_smul, add_zero] using h1
      have hd_phi : HasDerivAt
          (fun s : ℝ ↦ ΦStep H_op (k' + 1) (fun j : Fin (k' + 1) ↦ Y j.val (x + s • e) t))
          (fderiv ℝ (ΦStep H_op (k' + 1)) (fun j : Fin (k' + 1) ↦ Y j.val x t)
            (fun j : Fin (k' + 1) ↦ Y (j.val + 1) x t)) 0 := by
        have hpi : HasDerivAt (fun s : ℝ ↦ fun j : Fin (k' + 1) ↦ Y j.val (x + s • e) t)
            (fun j : Fin (k' + 1) ↦ Y (j.val + 1) x t) 0 := by
          have hfd_pi := hasFDerivAt_pi.2 fun j : Fin (k' +
              1) ↦ (hY_deriv j.val x t hxt).hasFDerivAt
          simpa using hfd_pi.hasDerivAt
        have hfd := ((contDiff_ΦStep hH (k' + 1)).differentiable (by simp)
          (fun j : Fin (k' + 1) ↦ Y j.val x t)).hasFDerivAt
        have h0 : (fun j : Fin (k' + 1) ↦ Y j.val (x + (0 : ℝ) • e) t) =
            fun j : Fin (k' + 1) ↦ Y j.val x t := by simp
        rw [← h0] at hfd
        simpa [Function.comp_def] using hfd.comp_hasDerivAt 0 hpi
      have hadd : deriv (fun s : ℝ ↦
          fderiv ℝ H_op (Y 0 (x + s • e) t) (Y (k' + 1) (x + s • e) t) +
            ΦStep H_op (k' + 1) (fun j : Fin (k' + 1) ↦ Y j.val (x + s • e) t)) 0 =
          fderiv ℝ (fderiv ℝ H_op) (Y 0 x t) (Y 1 x t) (Y (k' + 1) x t) +
            fderiv ℝ H_op (Y 0 x t) (Y (k' + 2) x t) +
            fderiv ℝ (ΦStep H_op (k' + 1)) (fun j : Fin (k' + 1) ↦ Y j.val x t)
              (fun j : Fin (k' + 1) ↦ Y (j.val + 1) x t) :=
        (hd_fderiv.add hd_phi).deriv
      rw [canonDirDeriv, hev.deriv_eq, hadd, ΦStep_add_two]
      change fderiv ℝ (fderiv ℝ H_op) (Y 0 x t) (Y 1 x t) (Y (k' + 1) x t) +
          fderiv ℝ H_op (Y 0 x t) (Y (k' + 2) x t) +
          fderiv ℝ (ΦStep H_op (k' + 1)) (fun i : Fin (k' + 1) ↦ Y i.val x t)
            (fun i : Fin (k' + 1) ↦ Y (i.val + 1) x t) =
        fderiv ℝ H_op (Y 0 x t) (Y (k' + 2) x t) +
          (fderiv ℝ (fderiv ℝ H_op) (Y 0 x t) (Y 1 x t) (Y (k' + 1) x t) +
            fderiv ℝ (ΦStep H_op (k' + 1)) (fun i : Fin (k' + 1) ↦ Y i.val x t)
              (fun i : Fin (k' + 1) ↦ Y (i.val + 1) x t))
      ring

end CanonicalDerivs

/-! ### Section 2: Jet continuity and open-set identification helpers -/

section JetCanonHelpers

variable {n : ℕ}

/-- Agrees two `bootJetOf` sections wherever `w₁` and `w₀` agree on `[0, τ₁]`. -/
lemma bootJetOf_eq_of_ball_eq {τ τ₁ : ℝ} {hτ : 0 < τ} {hτ₁ : 0 < τ₁}
    (hle : τ₁ ≤ τ)
    {w₁ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ₁}
    {w₀ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ}
    (heq : ∀ y (t : Icc (0 : ℝ) τ₁),
      w₁ (slabMk y t) = w₀ (slabMk y ⟨t.val, t.property.1, t.property.2.trans hle⟩))
    (y : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ₁) :
    bootJetOf w₁ y t = bootJetOf w₀ y ⟨t.val, t.property.1, t.property.2.trans hle⟩ := by
  have hfn : (fun z ↦ w₁ (slabMk z t)) =
      fun z ↦ w₀ (slabMk z ⟨t.val, t.property.1, t.property.2.trans hle⟩) :=
    funext fun z ↦ heq z t
  simp only [bootJetOf_apply, jet4Of_apply, hfn, heq y t]

/-- Continuity of the time-clamped 2-jet map `z ↦ bootJetOf w z.1 (projIcc 0 τ _ z.2)`. -/
lemma continuous_bootJetOf {τ : ℝ} (hτ : 0 < τ)
    (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ) :
    Continuous (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
      bootJetOf w z.1 (projIcc 0 τ hτ.le z.2)) := by
  have hslab : Continuous (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
      slabMk z.1 (projIcc 0 τ hτ.le z.2)) :=
    (continuous_slabMk (E := EuclideanSpace ℝ (Fin n)) (a := 0) (b := τ)).comp
      (continuous_fst.prodMk ((continuous_projIcc (a := 0) (b := τ) (h := hτ.le)).comp
        continuous_snd))
  have hval : Continuous (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
      w (slabMk z.1 (projIcc 0 τ hτ.le z.2))) := (valueL w).continuous.comp hslab
  have hgrad : Continuous (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
      gradient (fun y ↦ w (slabMk y (projIcc 0 τ hτ.le z.2))) z.1) := by
    have heq : (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
        gradient (fun y ↦ w (slabMk y (projIcc 0 τ hτ.le z.2))) z.1) =
        fun z ↦ gradOfCLM (spatialFDerivL w (slabMk z.1 (projIcc 0 τ hτ.le z.2))) := by
      ext z k
      rw [← gradOfCLM_fderiv, (w.hasSpatialFDerivAt _ z.1).fderiv]
    rw [heq]
    exact gradOfCLM.continuous.comp ((spatialFDerivL w).continuous.comp hslab)
  have hhess : Continuous (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
      hessianMatrix (fun y ↦ w (slabMk y (projIcc 0 τ hτ.le z.2))) z.1) := by
    have heq : (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
        hessianMatrix (fun y ↦ w (slabMk y (projIcc 0 τ hτ.le z.2))) z.1) =
        fun z ↦ hessOfCLM (spatialSecondFDerivL w (slabMk z.1 (projIcc 0 τ hτ.le z.2))) := by
      ext z i j
      have hfd : fderiv ℝ (fun y ↦ w (slabMk y (projIcc 0 τ hτ.le z.2))) =
          fun y ↦ spatialFDerivL w (slabMk y (projIcc 0 τ hτ.le z.2)) :=
        funext fun y ↦ (w.hasSpatialFDerivAt _ y).fderiv
      rw [hessianMatrix_apply, hfd, (w.hasSpatialSecondFDerivAt _ z.1).fderiv, hessOfCLM_apply]
    rw [heq]
    exact hessOfCLM.continuous.comp ((spatialSecondFDerivL w).continuous.comp hslab)
  exact continuous_fst.prodMk (hval.prodMk (hgrad.prodMk hhess))

/-- Diagonal lower bound `lam₁ ≤ A i i` for a uniformly parabolic matrix `A`. -/
lemma parabolic_diag_pos {lam₁ Lam₁ : ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUniformlyParabolicMatrix lam₁ Lam₁ A) (i : Fin n) :
    lam₁ ≤ A i i := by
  have hq := (isUniformlyParabolicMatrix_iff.mp hA).2.2.2 (EuclideanSpace.single i 1)
  have hnorm : ‖EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ)‖ = 1 := by simp
  have hqf : (∑ i_1 : Fin n, ∑ j : Fin n,
      A i_1 j * (EuclideanSpace.single i (1 : ℝ)).ofLp i_1 *
        (EuclideanSpace.single i (1 : ℝ)).ofLp j) = A i i := by
    simp [PiLp.single_apply]
  rw [hqf, hnorm, one_pow, mul_one] at hq
  exact hq.1

/-- `ContinuousOn` assembly of `BootJet4 n` from continuous scalar, vector, and matrix parts. -/
lemma continuousOn_jet4_from_parts {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {f₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f₁ : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f₂ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hf₀ : ContinuousOn (uncurry f₀) S)
    (hf₁ : ∀ i, ContinuousOn (uncurry (f₁ i)) S)
    (hf₂ : ∀ i j, ContinuousOn (uncurry (f₂ i j)) S) :
    ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
      ((f₀ z.1 z.2, ∑ i : Fin n, f₁ i z.1 z.2 • EuclideanSpace.single i (1 : ℝ),
        Matrix.of fun i j ↦ f₂ i j z.1 z.2) : BootJet4 n)) S := by
  have hsum : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
      ∑ i : Fin n, f₁ i z.1 z.2 • EuclideanSpace.single i (1 : ℝ)) S := by
    suffices h : ∀ s : Finset (Fin n), ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
        ∑ i ∈ s, f₁ i z.1 z.2 • EuclideanSpace.single i (1 : ℝ)) S from h Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert a s ha ih =>
      have ha_cont : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
          f₁ a z.1 z.2 • EuclideanSpace.single a (1 : ℝ)) S :=
        (hf₁ a).smul (continuousOn_const (c := EuclideanSpace.single a (1 : ℝ)))
      refine (ha_cont.add ih).congr fun z _ ↦ ?_
      simp [Finset.sum_insert ha]
  have hmat : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
      Matrix.of fun i j ↦ f₂ i j z.1 z.2) S :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ hf₂ i j
  exact hf₀.prodMk (hsum.prodMk hmat)

/-- Identifies `jet4Of w x t'` with canonical `canonPartial` coordinates on `U_op × (0, T)`. -/
lemma jet4_eq_canon_of_open {U_op : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U_op)
    {τ T : ℝ} {hτ : 0 < τ} (hT_le : T ≤ τ)
    {w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hu_cd : ContDiffOn ℝ ∞ (uncurry u) (U_op ×ˢ Ioo 0 T))
    (L : List (Fin n)) (k : ℕ)
    (hw_eq : ∀ y ∈ U_op, ∀ t (ht : t ∈ Ioo (0 : ℝ) T),
      w (slabMk y ⟨t, ht.1.le, ht.2.le.trans hT_le⟩) = canonPartial u L k y t)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U_op) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) :
    let t' : Icc (0 : ℝ) τ := ⟨t, ht.1.le, ht.2.le.trans hT_le⟩
    jet4Of w x t' =
      (canonPartial u L k x t,
        ∑ i : Fin n, canonPartial u (i :: L) k x t • EuclideanSpace.single i (1 : ℝ),
        Matrix.of fun i j ↦ canonPartial u (j :: i :: L) k x t) := by
  intro t'
  have hO : IsOpen (U_op ×ˢ Ioo 0 T) := hU.prod isOpen_Ioo
  have hxt : (x, t) ∈ U_op ×ˢ Ioo 0 T := ⟨hx, ht⟩
  have hev : (fun y ↦ w (slabMk y t')) =ᶠ[𝓝 x] fun y ↦ canonPartial u L k y t :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ hw_eq y hy t ht
  have hf_eq : ∀ y ∈ U_op,
      fderiv ℝ (fun z ↦ w (slabMk z t')) y = fderiv ℝ (fun z ↦ canonPartial u L k z t) y := by
    intro y hy
    have hev_y : (fun z ↦ w (slabMk z t')) =ᶠ[𝓝 y] fun z ↦ canonPartial u L k z t :=
      Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz ↦ hw_eq z hz t ht
    exact hev_y.fderiv_eq
  have hev_fd : fderiv ℝ (fun z ↦ w (slabMk z t')) =ᶠ[𝓝 x]
      fderiv ℝ (fun z ↦ canonPartial u L k z t) :=
    Filter.eventually_of_mem (hU.mem_nhds hx) hf_eq
  have hcd_Lk : ContDiffOn ℝ ∞ (uncurry (canonPartial u L k)) (U_op ×ˢ Ioo 0 T) :=
    contDiffOn_canonPartial hO hu_cd L k
  have hofLp_sum : ∀ (s : Finset (Fin n)) (g : Fin n → EuclideanSpace ℝ (Fin n)) (j : Fin n),
      (∑ i ∈ s, g i) j = ∑ i ∈ s, g i j := fun s g j ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hgrad_x : ∀ y ∈ U_op, ∀ v,
      fderiv ℝ (fun z ↦ canonPartial u L k z t) y v =
        ∑ i : Fin n, canonPartial u (i :: L) k y t * v i := by
    intro y hy v
    have hc_y : ContDiffAt ℝ ∞ (fun z ↦ canonPartial u L k z t) y :=
      (hcd_Lk.contDiffAt (hO.mem_nhds ⟨hy, ht⟩)).comp y (contDiffAt_id.prodMk contDiffAt_const)
    have hsum_v : v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      rw [hofLp_sum]
      simp [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    conv_lhs => rw [hsum_v, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    congr 1
    have hd1 : HasDerivAt (fun s : ℝ ↦ canonPartial u L k (y + s • EuclideanSpace.single i 1) t)
        (fderiv ℝ (fun z ↦ canonPartial u L k z t) y (EuclideanSpace.single i 1)) 0 := by
      have hline : HasDerivAt (fun s : ℝ ↦ y + s • EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single i (1 : ℝ))).const_add y
      have hc_y0 : ContDiffAt ℝ ∞ (fun z ↦ canonPartial u L k z t)
          (y + (0 : ℝ) • EuclideanSpace.single i 1) := by simpa using hc_y
      simpa [Function.comp_def] using
        (hc_y0.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hline
    exact hd1.unique (hasDerivAt_canonPartial_space hO hu_cd L k i ⟨hy, ht⟩)
  have hgrad_eq : gradient (fun z ↦ w (slabMk z t')) x =
      ∑ i : Fin n, canonPartial u (i :: L) k x t • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    rw [← gradOfCLM_fderiv, gradOfCLM_apply, hev.fderiv_eq,
      hgrad_x x hx (EuclideanSpace.single j 1), hofLp_sum]
    simp [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  have hhess_eq : hessianMatrix (fun z ↦ w (slabMk z t')) x =
      Matrix.of fun i j ↦ canonPartial u (j :: i :: L) k x t := by
    ext i j
    rw [hessianMatrix_apply, Matrix.of_apply, hev_fd.fderiv_eq]
    have hev_i : (fun y ↦ fderiv ℝ (fun z ↦ canonPartial u L k z t) y
          (EuclideanSpace.single i 1)) =ᶠ[𝓝 x]
        fun y ↦ canonPartial u (i :: L) k y t := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [hgrad_x y hy (EuclideanSpace.single i 1)]
      simp [PiLp.single_apply]
    have hd_lhs : HasDerivAt
        (fun s : ℝ ↦ fderiv ℝ (fun z ↦ canonPartial u L k z t)
          (x + s • EuclideanSpace.single j 1) (EuclideanSpace.single i 1))
        (fderiv ℝ (fderiv ℝ (fun z ↦ canonPartial u L k z t)) x
          (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)) 0 := by
      have hc2 : ContDiffAt ℝ 2 (fun z ↦ canonPartial u L k z t) x :=
        ((hcd_Lk.contDiffAt (hO.mem_nhds hxt)).of_le (by simp)).comp x
          (contDiffAt_id.prodMk contDiffAt_const)
      have hfd2 : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ canonPartial u L k z t))
          (x + (0 : ℝ) • EuclideanSpace.single j 1) := by
        simpa using (hc2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      have hline : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single j (1 : ℝ))
          (EuclideanSpace.single j (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single j (1 : ℝ))).const_add x
      have hc_l := ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).hasFDerivAt.comp
        (x + (0 : ℝ) • EuclideanSpace.single j 1) hfd2.hasFDerivAt).comp_hasDerivAt 0 hline
      simpa [Function.comp_def] using hc_l
    have hsymm : fderiv ℝ (fderiv ℝ (fun z ↦ canonPartial u L k z t)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        fderiv ℝ (fderiv ℝ (fun z ↦ canonPartial u L k z t)) x
          (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
      have hc2 : ContDiffAt ℝ 2 (fun z ↦ canonPartial u L k z t) x :=
        ((hcd_Lk.contDiffAt (hO.mem_nhds hxt)).of_le (by simp)).comp x
          (contDiffAt_id.prodMk contDiffAt_const)
      exact hc2.isSymmSndFDerivAt (by simp) _ _
    rw [hsymm]
    have hcont_j : Filter.Tendsto (fun s : ℝ ↦ x + s • EuclideanSpace.single j (1 : ℝ))
        (𝓝 0) (𝓝 x) := by
      have hc : ContinuousAt (fun s : ℝ ↦ x + s • EuclideanSpace.single j (1 : ℝ)) 0 :=
        ContinuousAt.add continuousAt_const (continuousAt_id.smul continuousAt_const)
      simpa using hc.tendsto
    have hev_s :
        (fun s : ℝ ↦
          canonPartial u (i :: L) k (x + s • EuclideanSpace.single j (1 : ℝ)) t) =ᶠ[𝓝 0]
        fun s : ℝ ↦ fderiv ℝ (fun z ↦ canonPartial u L k z t)
          (x + s • EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i 1) :=
      (hcont_j.eventually hev_i).mono fun _ h ↦ h.symm
    exact (hd_lhs.congr_of_eventuallyEq hev_s).unique
      (hasDerivAt_canonPartial_space hO hu_cd (i :: L) k j hxt)
  rw [jet4Of_apply, hw_eq x hx t ht, hgrad_eq, hhess_eq]

end JetCanonHelpers

end TauCeti.PDE

end
