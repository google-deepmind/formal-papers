module

public import
  PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain

import PaperLib.Analysis.NonlinearParabolicRegularity.BoundaryCharts
import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.InitialGluing
import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.SeeleyMoments
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension

/-!
# Left-Right PDE Jet Propagation and Smooth Pasting for Maximal Continuation

Provides the terminal compatibility, left-right parabolic PDE jet propagation, and smooth
time-partition pasting infrastructure used by `MaximalContinuation.lean`:
* `compat_and_bounds_at_terminal`: transfers compact 2-jet, uniform parabolicity, and all-order
  compatibility bounds from `[0, T_star)` to `u_bar(·, T_star)`.
* `paste_continuation_solution`: pastes `u ∈ C^∞(closure Q × [0, T_star))` with a short-time
  continuation `v ∈ C^∞(closure Q × [0, τ])` across `t = T_star` via
  `HasFTaylorSeriesUpToOn.union_of_isClosed`, local Seeley half-space extension
  (`seeleyInf_halfSpace_extension`), and smooth gluing (`IsClosed.exists_contMDiffMap_eqOn`).
* `grad_hess_eq_of_eqOn_Q`, `grad_hess_eq_of_eqOn_closure`: spatial gradient and Hessian agreement
  from agreement on `Q` or `closure Q`.

## Main declarations

* `TauCeti.PDE.compat_and_bounds_at_terminal`
* `TauCeti.PDE.grad_hess_eq_of_eqOn_Q`
* `TauCeti.PDE.grad_hess_eq_of_eqOn_closure`
* `TauCeti.PDE.paste_continuation_solution`
-/

public section
noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology TauCeti
open scoped ContDiff Manifold Matrix.Norms.Elementwise RealInnerProductSpace

variable {n : ℕ}

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private lemma natCast_le_infty (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ := by simp

private lemma natCast_ne_infty (k : ℕ) : (k : WithTop ℕ∞) ≠ ∞ := by simp

/-! ### Section 1: Left-right PDE jet propagation, terminal compatibility, and smooth pasting -/

section PastingHelpers

private def timeDeriv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : Euc n × ℝ → G) (z : Euc n × ℝ) : G := fderiv ℝ f z (0, 1)

private def spaceDeriv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (v : Euc n) (f : Euc n × ℝ → G) (z : Euc n × ℝ) : G := fderiv ℝ f z (v, 0)

private lemma contDiffAt_timeDeriv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Euc n × ℝ → G} {z : Euc n × ℝ} (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (timeDeriv f) z :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

private lemma contDiffAt_spaceDeriv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (v : Euc n) {f : Euc n × ℝ → G} {z : Euc n × ℝ} (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (spaceDeriv v f) z :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

private lemma contDiffAt_timeDeriv_iterate_nat {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {z : Euc n × ℝ} : ∀ (r m : ℕ) {φ : Euc n × ℝ → G},
      ContDiffAt ℝ ((r + m : ℕ) : WithTop ℕ∞) φ z → ContDiffAt ℝ m (timeDeriv^[r] φ) z
  | 0, _, _, hφ => by simpa using hφ
  | r + 1, m, φ, hφ => by
    rw [Function.iterate_succ_apply']
    exact ((contDiffAt_timeDeriv_iterate_nat r (m + 1)
      (hφ.of_le (by norm_cast; omega))).fderiv_right (m := m) (by norm_cast)).clm_apply
      contDiffAt_const

private lemma contDiffAt_timeDeriv_iterate {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Euc n × ℝ → G} {z : Euc n × ℝ} (hf : ContDiffAt ℝ ∞ f z) (j : ℕ) :
    ContDiffAt ℝ ∞ (timeDeriv^[j] f) z :=
  contDiffAt_infty.mpr fun m ↦ contDiffAt_timeDeriv_iterate_nat j m (hf.of_le (natCast_le_infty _))

private lemma fderiv_apply_const_eq {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {L : E → E →L[ℝ] G} {z : E}
    (hL : DifferentiableAt ℝ L z) (a b : E) : fderiv ℝ (fun y ↦ L y a) z b = fderiv ℝ L z b a := by
  have hcomp := (ContinuousLinearMap.apply ℝ G a).hasFDerivAt.comp z hL.hasFDerivAt
  change fderiv ℝ ((ContinuousLinearMap.apply ℝ G a) ∘ L) z b = _
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] using
    congrArg (fun T ↦ T b) hcomp.fderiv

private lemma timeDeriv_iterate_spaceDeriv_comm_nat {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (v : Euc n) :
    ∀ (k : ℕ) {h : Euc n × ℝ → G} {w : Euc n × ℝ}, ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) h w →
      timeDeriv^[k] (spaceDeriv v h) w = spaceDeriv v (timeDeriv^[k] h) w
  | 0, _, _, _ => rfl
  | k + 1, h, w, hw => by
    have hev_eq : timeDeriv^[k] (spaceDeriv v h) =ᶠ[𝓝 w] spaceDeriv v (timeDeriv^[k] h) := by
      filter_upwards [hw.eventually (natCast_ne_infty (k + 2))] with y hy
      exact timeDeriv_iterate_spaceDeriv_comm_nat v k (hy.of_le (by norm_cast; omega))
    have hcd_k := contDiffAt_timeDeriv_iterate_nat k 2 (hw.of_le (by norm_cast))
    have hfd_diff := (hcd_k.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      show timeDeriv (timeDeriv^[k] (spaceDeriv v h)) w =
        timeDeriv (spaceDeriv v (timeDeriv^[k] h)) w by simp only [timeDeriv, hev_eq.fderiv_eq]]
    change fderiv ℝ (fun y ↦ fderiv ℝ (timeDeriv^[k] h) y (v, 0)) w (0, 1) =
      fderiv ℝ (fun y ↦ fderiv ℝ (timeDeriv^[k] h) y (0, 1)) w (v, 0)
    rw [fderiv_apply_const_eq hfd_diff (v, 0) (0, 1), fderiv_apply_const_eq hfd_diff (0, 1) (v, 0)]
    exact (hcd_k.isSymmSndFDerivAt (by simp)).eq (0, 1) (v, 0)

private lemma spaceDeriv_eq_fderiv_slice {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (v : Euc n) {f : Euc n × ℝ → G} {x : Euc n} {t : ℝ} (hf : DifferentiableAt ℝ f (x, t)) :
    spaceDeriv v f (x, t) = fderiv ℝ (fun y ↦ f (y, t)) x v := by
  have hcomp : HasFDerivAt (fun y ↦ f (y, t))
      ((fderiv ℝ f (x, t)).comp ((ContinuousLinearMap.id ℝ _).prod 0)) x :=
    hf.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) t x))
  simpa only [spaceDeriv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply] using (congrArg (fun L ↦ L v) hcomp.fderiv).symm

private lemma timeDeriv_eq_deriv_slice {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Euc n × ℝ → G} {x : Euc n} {t : ℝ} (hf : DifferentiableAt ℝ f (x, t)) :
    timeDeriv f (x, t) = deriv (fun s ↦ f (x, s)) t :=
  (hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))).deriv.symm

private lemma iteratedDeriv_slice_eq_timeDeriv_iterate {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : Euc n × ℝ → G} {x : Euc n} {t : ℝ} :
    ∀ k : ℕ, ContDiffAt ℝ k f (x, t) →
      iteratedDeriv k (fun s ↦ f (x, s)) t = timeDeriv^[k] f (x, t)
  | 0, _ => rfl
  | k + 1, hf => by
    have hev_eq : iteratedDeriv k (fun s ↦ f (x, s)) =ᶠ[𝓝 t] (fun s ↦ timeDeriv^[k] f (x, s)) := by
      filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
        (hf.eventually (natCast_ne_infty (k + 1)))] with s hs
      exact iteratedDeriv_slice_eq_timeDeriv_iterate k (hs.of_le (by norm_cast; omega))
    rw [iteratedDeriv_succ, hev_eq.deriv_eq, ← timeDeriv_eq_deriv_slice
      ((contDiffAt_timeDeriv_iterate_nat k 1 hf).differentiableAt one_ne_zero),
      Function.iterate_succ_apply']

private lemma iteratedFDeriv_eq_of_timeDeriv_eq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {V : Set (Euc n)} (hV : IsOpen V) :
    ∀ (m : ℕ) {f₁ f₂ : Euc n × ℝ → G},
      (∀ x ∈ V, ContDiffAt ℝ ∞ f₁ (x, 0)) → (∀ x ∈ V, ContDiffAt ℝ ∞ f₂ (x, 0)) →
      (∀ j : ℕ, ∀ x ∈ V, timeDeriv^[j] f₁ (x, 0) = timeDeriv^[j] f₂ (x, 0)) →
      ∀ x ∈ V, iteratedFDeriv ℝ m f₁ (x, 0) = iteratedFDeriv ℝ m f₂ (x, 0)
  | 0, _, _, _, _, ht, x, hx => by
    ext; simpa only [iteratedFDeriv_zero_apply, Function.iterate_zero, id_eq] using ht 0 x hx
  | m + 1, f₁, f₂, hf₁, hf₂, ht, x, hx => by
    ext v; rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_succ_apply_right]
    let w := v (Fin.last m)
    have hw_split : w = (w.1, (0 : ℝ)) + w.2 • ((0 : Euc n), (1 : ℝ)) := by ext <;> simp [w]
    have heval : ∀ {f : Euc n × ℝ → G}, ContDiffAt ℝ ∞ f (x, 0) →
        iteratedFDeriv ℝ m (fderiv ℝ f) (x, 0) (Fin.init v) w =
          iteratedFDeriv ℝ m (spaceDeriv w.1 f) (x, 0) (Fin.init v) +
            w.2 • iteratedFDeriv ℝ m (timeDeriv f) (x, 0) (Fin.init v) := by
      intro f hf; have hfd := hf.fderiv_right (m := ∞) (by simp)
      let e₁ := ContinuousLinearMap.apply ℝ G (w.1, (0 : ℝ))
      let e₂ := ContinuousLinearMap.apply ℝ G ((0 : Euc n), (1 : ℝ))
      change _ = iteratedFDeriv ℝ m (e₁ ∘ fderiv ℝ f) (x, 0) (Fin.init v) +
        w.2 • iteratedFDeriv ℝ m (e₂ ∘ fderiv ℝ f) (x, 0) (Fin.init v)
      rw [congrArg (fun L ↦ L (Fin.init v))
        (e₁.iteratedFDeriv_comp_left hfd (i := m) (natCast_le_infty m)),
        congrArg (fun L ↦ L (Fin.init v))
          (e₂.iteratedFDeriv_comp_left hfd (i := m) (natCast_le_infty m))]
      simp only [e₁, e₂, ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
        ContinuousLinearMap.apply_apply, ← map_smul, ← map_add, ← hw_split]
    rw [heval (hf₁ x hx), heval (hf₂ x hx)]
    have hspace_eq : iteratedFDeriv ℝ m (spaceDeriv w.1 f₁) (x, 0) =
        iteratedFDeriv ℝ m (spaceDeriv w.1 f₂) (x, 0) := by
      refine iteratedFDeriv_eq_of_timeDeriv_eq hV m
        (fun y hy ↦ contDiffAt_spaceDeriv w.1 (hf₁ y hy))
        (fun y hy ↦ contDiffAt_spaceDeriv w.1 (hf₂ y hy)) (fun j y hy ↦ ?_) x hx
      have hevV : (fun u ↦ timeDeriv^[j] f₁ (u, 0)) =ᶠ[𝓝 y] (fun u ↦ timeDeriv^[j] f₂ (u, 0)) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV.mem_nhds hy, fun u hu ↦ ht j u hu⟩
      rw [timeDeriv_iterate_spaceDeriv_comm_nat w.1 j ((hf₁ y hy).of_le (natCast_le_infty _)),
        timeDeriv_iterate_spaceDeriv_comm_nat w.1 j ((hf₂ y hy).of_le (natCast_le_infty _)),
        spaceDeriv_eq_fderiv_slice w.1
          ((contDiffAt_timeDeriv_iterate (hf₁ y hy) j).differentiableAt (by simp)),
        spaceDeriv_eq_fderiv_slice w.1
          ((contDiffAt_timeDeriv_iterate (hf₂ y hy) j).differentiableAt (by simp)),
        hevV.fderiv_eq]
    rw [hspace_eq, iteratedFDeriv_eq_of_timeDeriv_eq hV m
      (fun y hy ↦ contDiffAt_timeDeriv (hf₁ y hy)) (fun y hy ↦ contDiffAt_timeDeriv (hf₂ y hy))
      (fun j y hy ↦ by simpa only [← Function.iterate_succ_apply] using ht (j + 1) y hy) x hx]

private lemma iteratedDeriv_eq_of_open_mem_nhdsWithin {f g : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (h0 : (0 : ℝ) ∈ closure S)
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    (heq : ∀ s ∈ S, f s = g s) :
    ∀ j : ℕ, iteratedDeriv j f 0 = iteratedDeriv j g 0 := by
  intro j
  induction j generalizing f g with
  | zero =>
    have hne : (𝓝[S] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp h0
    exact tendsto_nhds_unique (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (eventually_mem_nhdsWithin.mono fun s hs ↦ (heq s hs).symm))
  | succ j ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    refine ih ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)
      ((hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const) fun s hs ↦ ?_
    exact (Filter.eventuallyEq_iff_exists_mem.mpr ⟨S, hS.mem_nhds hs, heq⟩).deriv_eq

private lemma iteratedFDeriv_eq_of_parabolic_pde_left_right
    {V : Set (Euc n)} (hV : IsOpen V)
    {Ω_jet : Set (Euc n × ℝ × Euc n × Mat n)} (hΩ : IsOpen Ω_jet)
    {F : Euc n → ℝ → Euc n → Mat n → ℝ}
    (hF_sm : ContDiffOn ℝ ∞ (fun q : _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    {u₁ u₂ : Euc n → ℝ → ℝ} {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hu₁ : ∀ x ∈ V, ContDiffAt ℝ ∞ (uncurry u₁) (x, 0))
    (hu₂ : ∀ x ∈ V, ContDiffAt ℝ ∞ (uncurry u₂) (x, 0))
    (hinit : ∀ x ∈ V, u₁ x 0 = u₂ x 0)
    (hjet₀ : ∀ x ∈ V,
      (x, u₁ x 0, gradient (fun y ↦ u₁ y 0) x, hessianMatrix (fun y ↦ u₁ y 0) x) ∈ Ω_jet)
    (hpde₁ : ∀ x ∈ V, ∀ s ∈ Ioo (-δ₁) 0, deriv (u₁ x) s =
      F x (u₁ x s) (gradient (fun y ↦ u₁ y s) x) (hessianMatrix (fun y ↦ u₁ y s) x))
    (hpde₂ : ∀ x ∈ V, ∀ s ∈ Ioo 0 δ₂, deriv (u₂ x) s =
      F x (u₂ x s) (gradient (fun y ↦ u₂ y s) x) (hessianMatrix (fun y ↦ u₂ y s) x)) :
    ∀ m : ℕ, ∀ x ∈ V,
      iteratedFDeriv ℝ m (uncurry u₁) (x, 0) = iteratedFDeriv ℝ m (uncurry u₂) (x, 0) := by
  let jet4 : (Euc n → ℝ → ℝ) → Euc n × ℝ → Euc n × ℝ × Euc n × Mat n := fun u z ↦
    (z.1, u z.1 z.2, gradient (fun y ↦ u y z.2) z.1, hessianMatrix (fun y ↦ u y z.2) z.1)
  let F_flat : Euc n × ℝ × Euc n × Mat n → ℝ := fun q ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2
  have hjet_cd : ∀ {u : Euc n → ℝ → ℝ} {z : Euc n × ℝ}, ContDiffAt ℝ ∞ (uncurry u) z →
      ContDiffAt ℝ ∞ (jet4 u) z := fun {u z} hu ↦ by
    have h5 := contDiffAt_jetTuple hu; exact h5.fst.prodMk (h5.snd.snd)
  have htime_all : ∀ j : ℕ, ∀ x ∈ V,
      timeDeriv^[j] (uncurry u₁) (x, 0) = timeDeriv^[j] (uncurry u₂) (x, 0) := by
    intro j; induction j using Nat.strong_induction_on with
    | ind j ih =>
      rcases j with _ | j
      · exact hinit
      · intro x hx
        have hu₁_0 := hu₁ x hx
        have hu₂_0 := hu₂ x hx
        have hsc : ContDiffAt ℝ ∞ (fun t : ℝ ↦ (x, t)) 0 := contDiffAt_const.prodMk contDiffAt_id
        let γ₁ : ℝ → Euc n × ℝ × Euc n × Mat n := fun t ↦ jet4 u₁ (x, t)
        let γ₂ : ℝ → Euc n × ℝ × Euc n × Mat n := fun t ↦ jet4 u₂ (x, t)
        have hγ₁_cd : ContDiffAt ℝ ∞ γ₁ 0 := (hjet_cd hu₁_0).comp 0 hsc
        have hγ₂_cd : ContDiffAt ℝ ∞ γ₂ 0 := (hjet_cd hu₂_0).comp 0 hsc
        have hγ_mem0 : γ₁ 0 ∈ Ω_jet := hjet₀ x hx
        have hγ₂_eq0 : γ₂ 0 = γ₁ 0 := by
          have hevV : (fun y ↦ u₁ y 0) =ᶠ[𝓝 x] (fun y ↦ u₂ y 0) :=
            Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV.mem_nhds hx, hinit⟩
          have hgr : gradient (fun y ↦ u₁ y 0) x = gradient (fun y ↦ u₂ y 0) x := by
            ext a
            rw [gradient_apply_eq_fderiv_apply_single, gradient_apply_eq_fderiv_apply_single,
              hevV.fderiv_eq]
          have hhs : hessianMatrix (fun y ↦ u₁ y 0) x = hessianMatrix (fun y ↦ u₂ y 0) x := by
            ext a b; rw [hessianMatrix_apply, hessianMatrix_apply]
            have hev_fd : fderiv ℝ (fun y ↦ u₁ y 0) =ᶠ[𝓝 x] fderiv ℝ (fun y ↦ u₂ y 0) := by
              filter_upwards [hV.mem_nhds hx] with y hy
              exact (Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV.mem_nhds hy, hinit⟩).fderiv_eq
            rw [hev_fd.fderiv_eq]
          simp [γ₁, γ₂, jet4, hinit x hx, hgr, hhs]
        have hF_at : ContDiffAt ℝ ∞ F_flat (γ₁ 0) := hF_sm.contDiffAt (hΩ.mem_nhds hγ_mem0)
        have hF₁_cd : ContDiffAt ℝ ∞ (F_flat ∘ γ₁) 0 := hF_at.comp 0 hγ₁_cd
        have hF₂_cd : ContDiffAt ℝ ∞ (F_flat ∘ γ₂) 0 := (hγ₂_eq0 ▸ hF_at).comp 0 hγ₂_cd
        have htd₁ : timeDeriv^[j + 1] (uncurry u₁) (x, 0) = iteratedDeriv j (F_flat ∘ γ₁) 0 := by
          rw [Function.iterate_succ_apply, ← iteratedDeriv_slice_eq_timeDeriv_iterate j
              ((contDiffAt_timeDeriv hu₁_0).of_le (natCast_le_infty j))]
          obtain ⟨r₁, hr₁, hr₁_cd⟩ := Metric.mem_nhds_iff.mp
            (hsc.continuousAt.eventually ((hu₁_0.of_le (natCast_le_infty 2)).eventually
              (natCast_ne_infty 2)) :
              ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 (uncurry u₁) (x, s))
          let d₁ := min r₁ δ₁
          have hd₁ : 0 < d₁ := lt_min hr₁ hδ₁
          refine iteratedDeriv_eq_of_open_mem_nhdsWithin (S := Ioo (-d₁) 0) isOpen_Ioo
            (by rw [closure_Ioo (by linarith : -d₁ ≠ 0)]; exact right_mem_Icc.mpr (by linarith))
            ((contDiffAt_timeDeriv hu₁_0).comp 0 hsc) hF₁_cd (fun s hs ↦ ?_) j
          have hs_ball : s ∈ ball (0 : ℝ) r₁ := by
            rw [mem_ball, Real.dist_eq, sub_zero, abs_of_neg hs.2]
            linarith [hs.1, min_le_left r₁ δ₁]
          change fderiv ℝ (uncurry u₁) (x, s) (0, 1) = _
          have hcd₁ : ContDiffAt ℝ 2 (uncurry u₁) (x, s) := hr₁_cd hs_ball
          rw [← deriv_slice_eq_fderiv_zero_one (hcd₁.differentiableAt (by decide))]
          exact hpde₁ x hx s ⟨lt_of_le_of_lt (neg_le_neg (min_le_right r₁ δ₁)) hs.1, hs.2⟩
        have htd₂ : timeDeriv^[j + 1] (uncurry u₂) (x, 0) = iteratedDeriv j (F_flat ∘ γ₂) 0 := by
          rw [Function.iterate_succ_apply, ← iteratedDeriv_slice_eq_timeDeriv_iterate j
              ((contDiffAt_timeDeriv hu₂_0).of_le (natCast_le_infty j))]
          obtain ⟨r₂, hr₂, hr₂_cd⟩ := Metric.mem_nhds_iff.mp
            (hsc.continuousAt.eventually ((hu₂_0.of_le (natCast_le_infty 2)).eventually
              (natCast_ne_infty 2)) :
              ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 (uncurry u₂) (x, s))
          let d₂ := min r₂ δ₂
          have hd₂ : 0 < d₂ := lt_min hr₂ hδ₂
          refine iteratedDeriv_eq_of_open_mem_nhdsWithin (S := Ioo 0 d₂) isOpen_Ioo
            (by rw [closure_Ioo (by linarith : (0 : ℝ) ≠ d₂)]; exact left_mem_Icc.mpr (by linarith))
            ((contDiffAt_timeDeriv hu₂_0).comp 0 hsc) hF₂_cd (fun s hs ↦ ?_) j
          have hs_ball : s ∈ ball (0 : ℝ) r₂ := by
            rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]
            exact hs.2.trans_le (min_le_left r₂ δ₂)
          change fderiv ℝ (uncurry u₂) (x, s) (0, 1) = _
          have hcd₂ : ContDiffAt ℝ 2 (uncurry u₂) (x, s) := hr₂_cd hs_ball
          rw [← deriv_slice_eq_fderiv_zero_one (hcd₂.differentiableAt (by decide))]
          exact hpde₂ x hx s ⟨hs.1, hs.2.trans_le (min_le_right r₂ δ₂)⟩
        rw [htd₁, htd₂]
        have hγ_eq : ∀ k ≤ j, iteratedFDeriv ℝ k γ₁ 0 = iteratedFDeriv ℝ k γ₂ 0 := fun k hk ↦ by
          have hkj : k < j + 1 := Nat.lt_succ_of_le hk
          have hsd_eq : ∀ (a : Fin n) (y : Euc n), y ∈ V →
              timeDeriv^[k] (spaceDeriv (EuclideanSpace.single a 1) (uncurry u₁)) (y, 0) =
                timeDeriv^[k] (spaceDeriv (EuclideanSpace.single a 1) (uncurry u₂)) (y, 0) :=
            fun a y hy ↦ by
              rw [timeDeriv_iterate_spaceDeriv_comm_nat _ k ((hu₁ y hy).of_le (natCast_le_infty _)),
                timeDeriv_iterate_spaceDeriv_comm_nat _ k ((hu₂ y hy).of_le (natCast_le_infty _)),
                spaceDeriv_eq_fderiv_slice _
                  ((contDiffAt_timeDeriv_iterate (hu₁ y hy) k).differentiableAt (by simp)),
                spaceDeriv_eq_fderiv_slice _
                  ((contDiffAt_timeDeriv_iterate (hu₂ y hy) k).differentiableAt (by simp)),
                (Filter.eventuallyEq_iff_exists_mem.mpr
                  ⟨V, hV.mem_nhds hy, fun w hw ↦ ih k hkj w hw⟩).fderiv_eq]
          have hgrad_slice : ∀ {u : Euc n → ℝ → ℝ}, ContDiffAt ℝ ∞ (uncurry u) (x, 0) →
              (fun t ↦ gradient (fun y ↦ u y t) x) =ᶠ[𝓝 (0 : ℝ)]
                fun t ↦ ∑ a : Fin n, spaceDeriv (EuclideanSpace.single a 1) (uncurry u) (x, t) •
                    EuclideanSpace.single a (1 : ℝ) := fun {u} hu0 ↦ by
            filter_upwards [hsc.continuousAt.eventually
              ((hu0.of_le (natCast_le_infty 2)).eventually (natCast_ne_infty 2))] with t ht
            ext a
            have hinner : (gradient (fun y ↦ u y t) x) a =
                fderiv ℝ (fun y ↦ uncurry u (y, t)) x (EuclideanSpace.single a 1) := by
              have h1 : inner ℝ (gradient (fun y ↦ u y t) x) (EuclideanSpace.single a (1 : ℝ)) =
                  fderiv ℝ (fun y ↦ uncurry u (y, t)) x (EuclideanSpace.single a 1) := by
                rw [gradient, InnerProductSpace.toDual_symm_apply]; rfl
              simpa only [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply,
                star_trivial] using h1
            rw [hinner, ← spaceDeriv_eq_fderiv_slice (EuclideanSpace.single a 1)
              (ht.differentiableAt (by decide))]
            simp [Pi.single_apply]
          have hhess_slice : ∀ {u : Euc n → ℝ → ℝ} (a b : Fin n),
              ContDiffAt ℝ ∞ (uncurry u) (x, 0) →
              (fun t ↦ hessianMatrix (fun y ↦ u y t) x a b) =ᶠ[𝓝 (0 : ℝ)]
                fun t ↦ spaceDeriv (EuclideanSpace.single a 1)
                  (spaceDeriv (EuclideanSpace.single b 1) (uncurry u)) (x, t) :=
              fun {u} a b hu0 ↦ by
            filter_upwards [hsc.continuousAt.eventually
              ((hu0.of_le (natCast_le_infty 2)).eventually (natCast_ne_infty 2))] with t ht
            have hev_sd : (fun y ↦ fderiv ℝ (fun w ↦ u w t) y (EuclideanSpace.single b 1)) =ᶠ[𝓝 x]
                (fun y ↦ spaceDeriv (EuclideanSpace.single b 1) (uncurry u) (y, t)) := by
              filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
                (ht.eventually (natCast_ne_infty 2))] with y hy
              exact (spaceDeriv_eq_fderiv_slice _ (hy.differentiableAt (by decide))).symm
            have hsd_diff : DifferentiableAt ℝ
                (spaceDeriv (EuclideanSpace.single b 1) (uncurry u)) (x, t) :=
              ((ht.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const).differentiableAt
                one_ne_zero
            have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ u y t)) x :=
              ((ht.comp x (contDiffAt_id.prodMk contDiffAt_const)).fderiv_right
                (m := 1) (by decide)).differentiableAt one_ne_zero
            rw [hessianMatrix_apply, spaceDeriv_eq_fderiv_slice _ hsd_diff, ← hev_sd.fderiv_eq,
              fderiv_apply_const_eq hfd_diff]
          have hc_u₁ : ContDiffAt ℝ k (fun s ↦ u₁ x s) 0 :=
            (hu₁_0.comp 0 hsc).of_le (natCast_le_infty k)
          have hc_u₂ : ContDiffAt ℝ k (fun s ↦ u₂ x s) 0 :=
            (hu₂_0.comp 0 hsc).of_le (natCast_le_infty k)
          have hc_g₁ : ContDiffAt ℝ k (fun s ↦ gradient (fun y ↦ u₁ y s) x) 0 :=
            hγ₁_cd.snd.snd.fst.of_le (natCast_le_infty k)
          have hc_g₂ : ContDiffAt ℝ k (fun s ↦ gradient (fun y ↦ u₂ y s) x) 0 :=
            hγ₂_cd.snd.snd.fst.of_le (natCast_le_infty k)
          have hc_h₁ : ContDiffAt ℝ k (fun s ↦ hessianMatrix (fun y ↦ u₁ y s) x) 0 :=
            hγ₁_cd.snd.snd.snd.of_le (natCast_le_infty k)
          have hc_h₂ : ContDiffAt ℝ k (fun s ↦ hessianMatrix (fun y ↦ u₂ y s) x) 0 :=
            hγ₂_cd.snd.snd.snd.of_le (natCast_le_infty k)
          have hu_eq : iteratedDeriv k (fun t ↦ u₁ x t) 0 = iteratedDeriv k (fun t ↦ u₂ x t) 0 := by
            change iteratedDeriv k (fun t ↦ uncurry u₁ (x, t)) 0 =
              iteratedDeriv k (fun t ↦ uncurry u₂ (x, t)) 0
            rw [iteratedDeriv_slice_eq_timeDeriv_iterate k (hu₁_0.of_le (natCast_le_infty k)),
              iteratedDeriv_slice_eq_timeDeriv_iterate k (hu₂_0.of_le (natCast_le_infty k))]
            exact ih k hkj x hx
          have hgrad_eq : iteratedDeriv k (fun t ↦ gradient (fun y ↦ u₁ y t) x) 0 =
              iteratedDeriv k (fun t ↦ gradient (fun y ↦ u₂ y t) x) 0 := by
            ext a
            have hco : ∀ {u : Euc n → ℝ → ℝ}, ContDiffAt ℝ ∞ (uncurry u) (x, 0) →
                (fun t ↦ EuclideanSpace.proj a (gradient (fun y ↦ u y t) x)) =ᶠ[𝓝 (0 : ℝ)]
                  (fun t ↦ spaceDeriv (EuclideanSpace.single a 1) (uncurry u) (x, t)) :=
              fun {u} hu0 ↦ (hgrad_slice hu0).mono fun t ht ↦ by
                change (gradient (fun y ↦ u y t) x) a = _
                rw [show gradient (fun y ↦ u y t) x =
                  ∑ b : Fin n, spaceDeriv (EuclideanSpace.single b 1) (uncurry u) (x, t) •
                    EuclideanSpace.single b (1 : ℝ) from ht]
                simp [Pi.single_apply]
            have h1' : (EuclideanSpace.proj (𝕜 := ℝ) a)
                (iteratedDeriv k (fun t ↦ gradient (fun y ↦ u₁ y t) x) 0) =
                iteratedDeriv k (fun t ↦ (EuclideanSpace.proj (𝕜 := ℝ) a)
                  (gradient (fun y ↦ u₁ y t) x)) 0 := by
              rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
              exact (congrArg (fun M ↦ M (fun _ ↦ (1 : ℝ)))
                ((EuclideanSpace.proj (𝕜 := ℝ) a).iteratedFDeriv_comp_left hc_g₁
                  (i := k) le_rfl)).symm
            have h2' : (EuclideanSpace.proj (𝕜 := ℝ) a)
                (iteratedDeriv k (fun t ↦ gradient (fun y ↦ u₂ y t) x) 0) =
                iteratedDeriv k (fun t ↦ (EuclideanSpace.proj (𝕜 := ℝ) a)
                  (gradient (fun y ↦ u₂ y t) x)) 0 := by
              rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
              exact (congrArg (fun M ↦ M (fun _ ↦ (1 : ℝ)))
                ((EuclideanSpace.proj (𝕜 := ℝ) a).iteratedFDeriv_comp_left hc_g₂
                  (i := k) le_rfl)).symm
            change EuclideanSpace.proj (𝕜 := ℝ) a
                (iteratedDeriv k (fun t ↦ gradient (fun y ↦ u₁ y t) x) 0) =
              EuclideanSpace.proj (𝕜 := ℝ) a
                (iteratedDeriv k (fun t ↦ gradient (fun y ↦ u₂ y t) x) 0)
            rw [h1', h2', (hco hu₁_0).iteratedDeriv_eq, (hco hu₂_0).iteratedDeriv_eq,
              iteratedDeriv_slice_eq_timeDeriv_iterate k
                ((contDiffAt_spaceDeriv _ hu₁_0).of_le (natCast_le_infty k)),
              iteratedDeriv_slice_eq_timeDeriv_iterate k
                ((contDiffAt_spaceDeriv _ hu₂_0).of_le (natCast_le_infty k))]
            exact hsd_eq a x hx
          have hhess_eq : iteratedDeriv k (fun t ↦ hessianMatrix (fun y ↦ u₁ y t) x) 0 =
              iteratedDeriv k (fun t ↦ hessianMatrix (fun y ↦ u₂ y t) x) 0 := by
            ext a b
            let entryCLM : Mat n →L[ℝ] ℝ := LinearMap.mkContinuous
              { toFun := fun M ↦ M a b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
              1 (fun M ↦ by rw [one_mul]; exact Matrix.norm_apply_le_norm M)
            have h1' : entryCLM (iteratedDeriv k (fun t ↦ hessianMatrix (fun y ↦ u₁ y t) x) 0) =
                iteratedDeriv k (fun t ↦ hessianMatrix (fun y ↦ u₁ y t) x a b) 0 := by
              rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
              exact (congrArg (fun M ↦ M (fun _ ↦ (1 : ℝ)))
                (entryCLM.iteratedFDeriv_comp_left hc_h₁ (i := k) le_rfl)).symm
            have h2' : entryCLM (iteratedDeriv k (fun t ↦ hessianMatrix (fun y ↦ u₂ y t) x) 0) =
                iteratedDeriv k (fun t ↦ hessianMatrix (fun y ↦ u₂ y t) x a b) 0 := by
              rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
              exact (congrArg (fun M ↦ M (fun _ ↦ (1 : ℝ)))
                (entryCLM.iteratedFDeriv_comp_left hc_h₂ (i := k) le_rfl)).symm
            change entryCLM (iteratedDeriv k (fun t ↦ hessianMatrix (fun y ↦ u₁ y t) x) 0) =
              entryCLM (iteratedDeriv k (fun t ↦ hessianMatrix (fun y ↦ u₂ y t) x) 0)
            rw [h1', h2', (hhess_slice a b hu₁_0).iteratedDeriv_eq,
              (hhess_slice a b hu₂_0).iteratedDeriv_eq,
              iteratedDeriv_slice_eq_timeDeriv_iterate k
                ((contDiffAt_spaceDeriv _ (contDiffAt_spaceDeriv _ hu₁_0)).of_le
                  (natCast_le_infty k)),
              iteratedDeriv_slice_eq_timeDeriv_iterate k
                ((contDiffAt_spaceDeriv _ (contDiffAt_spaceDeriv _ hu₂_0)).of_le
                  (natCast_le_infty k)),
              timeDeriv_iterate_spaceDeriv_comm_nat _ k
                ((contDiffAt_spaceDeriv _ hu₁_0).of_le (natCast_le_infty _)),
              timeDeriv_iterate_spaceDeriv_comm_nat _ k
                ((contDiffAt_spaceDeriv _ hu₂_0).of_le (natCast_le_infty _)),
              spaceDeriv_eq_fderiv_slice _ ((contDiffAt_timeDeriv_iterate
                (contDiffAt_spaceDeriv _ hu₁_0) k).differentiableAt (by simp)),
              spaceDeriv_eq_fderiv_slice _ ((contDiffAt_timeDeriv_iterate
                (contDiffAt_spaceDeriv _ hu₂_0) k).differentiableAt (by simp)),
              (Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV.mem_nhds hx, hsd_eq b⟩).fderiv_eq]
          have hprod_eq : ∀ {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
              [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
              {f₁ g₁ : ℝ → E₁} {f₂ g₂ : ℝ → E₂}, ContDiffAt ℝ k f₁ 0 → ContDiffAt ℝ k g₁ 0 →
              ContDiffAt ℝ k f₂ 0 → ContDiffAt ℝ k g₂ 0 →
              iteratedDeriv k f₁ 0 = iteratedDeriv k g₁ 0 →
              iteratedDeriv k f₂ 0 = iteratedDeriv k g₂ 0 →
              iteratedDeriv k (fun s ↦ (f₁ s, f₂ s)) 0 =
                iteratedDeriv k (fun s ↦ (g₁ s, g₂ s)) 0 := by
            intro E₁ E₂ _ _ _ _ f₁ g₁ f₂ g₂ hf₁ hg₁ hf₂ hg₂ h1 h2
            have hfst : ∀ {φ : ℝ → E₁ × E₂}, ContDiffAt ℝ k φ 0 →
                (iteratedDeriv k φ 0).1 = iteratedDeriv k (fun s ↦ (φ s).1) 0 := fun hφ ↦ by
              rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
              exact (congrArg (fun M ↦ M (fun _ ↦ (1 : ℝ)))
                ((ContinuousLinearMap.fst ℝ E₁ E₂).iteratedFDeriv_comp_left hφ
                  (i := k) le_rfl)).symm
            have hsnd : ∀ {φ : ℝ → E₁ × E₂}, ContDiffAt ℝ k φ 0 →
                (iteratedDeriv k φ 0).2 = iteratedDeriv k (fun s ↦ (φ s).2) 0 := fun hφ ↦ by
              rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
              exact (congrArg (fun M ↦ M (fun _ ↦ (1 : ℝ)))
                ((ContinuousLinearMap.snd ℝ E₁ E₂).iteratedFDeriv_comp_left hφ
                  (i := k) le_rfl)).symm
            exact Prod.ext
              ((hfst (hf₁.prodMk hf₂)).trans (h1.trans (hfst (hg₁.prodMk hg₂)).symm))
              ((hsnd (hf₁.prodMk hf₂)).trans (h2.trans (hsnd (hg₁.prodMk hg₂)).symm))
          have hγ_deriv : iteratedDeriv k γ₁ 0 = iteratedDeriv k γ₂ 0 := by
            refine hprod_eq contDiffAt_const contDiffAt_const
              (hc_u₁.prodMk (hc_g₁.prodMk hc_h₁)) (hc_u₂.prodMk (hc_g₂.prodMk hc_h₂)) rfl ?_
            exact hprod_eq hc_u₁ hc_u₂ (hc_g₁.prodMk hc_h₁) (hc_g₂.prodMk hc_h₂)
              hu_eq (hprod_eq hc_g₁ hc_g₂ hc_h₁ hc_h₂ hgrad_eq hhess_eq)
          rw [iteratedFDeriv_eq_equiv_comp, iteratedFDeriv_eq_equiv_comp,
            Function.comp_apply, Function.comp_apply, hγ_deriv]
        rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
          iteratedFDeriv_comp (hF_at.of_le (natCast_le_infty j))
            (hγ₁_cd.of_le (natCast_le_infty j)) le_rfl,
          iteratedFDeriv_comp ((hγ₂_eq0 ▸ hF_at).of_le (natCast_le_infty j))
            (hγ₂_cd.of_le (natCast_le_infty j)) le_rfl]
        congr 1
        dsimp only [FormalMultilinearSeries.taylorComp]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hpart : (fun i : Fin c.length ↦ ftaylorSeries ℝ γ₁ 0 (c.partSize i)) =
            (fun i : Fin c.length ↦ ftaylorSeries ℝ γ₂ 0 (c.partSize i)) :=
          funext fun i ↦ hγ_eq (c.partSize i) (c.partSize_le i)
        simp only [FormalMultilinearSeries.compAlongOrderedFinpartition, hγ₂_eq0, hpart]
  exact fun m x hx ↦ iteratedFDeriv_eq_of_timeDeriv_eq hV m
    (fun y hy ↦ hu₁ y hy) (fun y hy ↦ hu₂ y hy) htime_all x hx

private lemma isClosed_isUniformlyParabolicMatrix {lam₁ Lam₁ : ℝ}
    (hlam₁ : 0 < lam₁) (hLam₁ : lam₁ ≤ Lam₁) :
    IsClosed {A : Mat n | IsUniformlyParabolicMatrix lam₁ Lam₁ A} := by
  have heq : {A : Mat n | IsUniformlyParabolicMatrix lam₁ Lam₁ A} =
      {A : Mat n | Aᵀ = A} ∩
      ⋂ ξ : Euc n, {A : Mat n | lam₁ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A i j * ξ.ofLp i * ξ.ofLp j ∧
        ∑ i, ∑ j, A i j * ξ.ofLp i * ξ.ofLp j ≤ Lam₁ * ‖ξ‖ ^ 2} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      isUniformlyParabolicMatrix_iff, Matrix.IsSymm, hlam₁, hLam₁, true_and]
  rw [heq]
  have htr : Continuous (fun A : Mat n ↦ Aᵀ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply_apply j i
  refine IsClosed.inter (isClosed_eq htr continuous_id) (isClosed_iInter fun ξ ↦ ?_)
  have hsum : ∀ (s : Finset (Fin n)) (f : Fin n → Mat n → ℝ),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun A ↦ ∑ i ∈ s, f i A) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]; exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have hq : Continuous (fun A : Mat n ↦ ∑ i, ∑ j, A i j * ξ.ofLp i * ξ.ofLp j) :=
    hsum Finset.univ _ fun i _ ↦ hsum Finset.univ _ fun j _ ↦
      ((continuous_apply_apply i j).mul continuous_const).mul continuous_const
  exact (isClosed_le continuous_const hq).inter (isClosed_le hq continuous_const)

private lemma continuousAt_matrixPartialDeriv_jet
    {Ω_jet : Set (Euc n × ℝ × Euc n × Mat n)} (hΩ : IsOpen Ω_jet)
    {F : Euc n → ℝ → Euc n → Mat n → ℝ}
    (hF_sm : ContDiffOn ℝ ∞ (fun q : _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    {q₀ : Euc n × ℝ × Euc n × Mat n} (hq₀ : q₀ ∈ Ω_jet) :
    ContinuousAt (fun q : Euc n × ℝ × Euc n × Mat n ↦
      matrixPartialDeriv (F q.1 q.2.1 q.2.2.1) q.2.2.2) q₀ := by
  let Φ : Euc n × ℝ × Euc n × Mat n → ℝ := fun q ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2
  have hΦ_fd : ContinuousAt (fderiv ℝ Φ) q₀ :=
    ((hF_sm.contDiffAt (hΩ.mem_nhds hq₀)).fderiv_right (m := 1) (by decide)).continuousAt
  refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
  have hev : (fun q : Euc n × ℝ × Euc n × Mat n ↦
      matrixPartialDeriv (F q.1 q.2.1 q.2.2.1) q.2.2.2 i j) =ᶠ[𝓝 q₀]
      fun q ↦ fderiv ℝ Φ q (0, 0, 0, Matrix.single i j 1) := by
    filter_upwards [hΩ.mem_nhds hq₀] with q hq
    rw [matrixPartialDeriv_apply]
    let γ : ℝ → Euc n × ℝ × Euc n × Mat n :=
      fun s ↦ (q.1, q.2.1, q.2.2.1, q.2.2.2 + s • Matrix.single i j 1)
    have hγ_d : HasDerivAt γ (0, 0, 0, Matrix.single i j 1) 0 := by
      have h0 : HasDerivAt (fun s : ℝ ↦ q.2.2.2 + s • Matrix.single i j 1)
          (Matrix.single i j 1) 0 := by
        have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (Matrix.single i j (1 : ℝ))).const_add
          q.2.2.2
        rwa [one_smul] at h1
      exact (hasDerivAt_const 0 q.1).prodMk ((hasDerivAt_const 0 q.2.1).prodMk
        ((hasDerivAt_const 0 q.2.2.1).prodMk h0))
    have hγ0 : γ 0 = q := by simp [γ]
    have hΦ_d : HasFDerivAt Φ (fderiv ℝ Φ q) (γ 0) := by
      rw [hγ0]
      exact ((hF_sm.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
    exact (hΦ_d.comp_hasDerivAt 0 hγ_d).deriv
  exact (hΦ_fd.clm_apply continuousAt_const).congr hev.symm

/-- Transfers compact 2-jet, uniform parabolicity, and all-order compatibility bounds from
`closure Q × [0, T_star)` to the backward-extended terminal slice `u_bar(·, T_star)`. -/
lemma compat_and_bounds_at_terminal
    {Q U_star : Set (EuclideanSpace ℝ (Fin n))} (hQ : IsSmoothBoundedDomain Q)
    (hU_star : IsOpen U_star) (hcl_star : closure Q ⊆ U_star)
    {Ω_jet K_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)} (hΩ : IsOpen Ω_jet)
    (hK_comp : IsCompact K_jet) (hK_sub : K_jet ⊆ Ω_jet)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hF_sm : ContDiffOn ℝ ∞ (fun q : _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {T_star δ lam₁ Lam₁ : ℝ} (hδ : 0 < δ) (hδT : δ < T_star)
    {u u_bar : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_bar_cd : ContDiffOn ℝ ∞ (uncurry u_bar) (U_star ×ˢ Ioo (T_star - δ) (T_star + δ)))
    (hu_bar_eq : ∀ x ∈ closure Q, ∀ t ∈ Ico (T_star - δ) T_star, u_bar x t = u x t)
    (hu_bar_bc : ∀ x ∈ frontier Q, ∀ t ∈ Ioo (T_star - δ) (T_star + δ), u_bar x t = g x)
    (hu_jet : ∀ x ∈ closure Q, ∀ t ∈ Ico 0 T_star,
      (x, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ K_jet)
    (hu_pde : ∀ x ∈ Q, ∀ t ∈ Ioc 0 T_star, t < T_star → deriv (u x) t =
      F x (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x))
    (hu_par : ∀ x ∈ closure Q, ∀ t ∈ Ico 0 T_star, IsUniformlyParabolicMatrix lam₁ Lam₁
        (matrixPartialDeriv (F x (u x t) (gradient (fun y ↦ u y t) x))
          (hessianMatrix (fun y ↦ u y t) x))) :
    let u_T : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u_bar x T_star
    (∀ x ∈ U_star, ContDiffAt ℝ ∞ u_T x) ∧
    (∀ x ∈ closure Q, (x, u_T x, gradient u_T x, hessianMatrix u_T x) ∈ Ω_jet) ∧
    (∀ x ∈ closure Q, IsUniformlyParabolicMatrix lam₁ Lam₁
      (matrixPartialDeriv (F x (u_T x) (gradient u_T x)) (hessianMatrix u_T x))) ∧
    SatisfiesNonlinearParabolicCompatibility Q U_star F g u_T := by
  intro u_T
  have hu_T_cd : ∀ x ∈ U_star, ContDiffAt ℝ ∞ u_T x := fun x hx ↦
    (hu_bar_cd.contDiffAt ((hU_star.prod isOpen_Ioo).mem_nhds
      ⟨hx, ⟨by linarith, by linarith⟩⟩)).comp x (contDiffAt_id.prodMk contDiffAt_const)
  let jet_bar : Euc n × ℝ → Euc n × ℝ × Euc n × Mat n := fun z ↦
    (z.1, u_bar z.1 z.2, gradient (fun y ↦ u_bar y z.2) z.1,
      hessianMatrix (fun y ↦ u_bar y z.2) z.1)
  have hjet_bar_cd : ∀ z ∈ U_star ×ˢ Ioo (T_star - δ) (T_star + δ),
      ContDiffAt ℝ ∞ jet_bar z := fun z hz ↦ by
    have h5 := contDiffAt_jetTuple (hu_bar_cd.contDiffAt ((hU_star.prod isOpen_Ioo).mem_nhds hz))
    exact h5.fst.prodMk h5.snd.snd
  have hjet_Q_eq : ∀ x ∈ Q, ∀ t ∈ Ioo (T_star - δ) T_star,
      jet_bar (x, t) = (x, u x t, gradient (fun y ↦ u y t) x,
        hessianMatrix (fun y ↦ u y t) x) := fun x hxQ t ht ↦ by
    have hev_x : (fun y ↦ u_bar y t) =ᶠ[𝓝 x] (fun y ↦ u y t) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Q, hQ.isOpen.mem_nhds hxQ, fun y hy ↦
        hu_bar_eq y (subset_closure hy) t ⟨ht.1.le, ht.2⟩⟩
    have hev_fd : fderiv ℝ (fun y ↦ u_bar y t) =ᶠ[𝓝 x] fderiv ℝ (fun y ↦ u y t) := by
      filter_upwards [hQ.isOpen.mem_nhds hxQ] with y hy
      exact (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Q, hQ.isOpen.mem_nhds hy, fun w hw ↦
        hu_bar_eq w (subset_closure hw) t ⟨ht.1.le, ht.2⟩⟩).fderiv_eq
    have hgr : gradient (fun y ↦ u_bar y t) x = gradient (fun y ↦ u y t) x := by
      ext a
      rw [gradient_apply_eq_fderiv_apply_single, gradient_apply_eq_fderiv_apply_single,
        hev_x.fderiv_eq]
    have hhs : hessianMatrix (fun y ↦ u_bar y t) x = hessianMatrix (fun y ↦ u y t) x := by
      ext a b; rw [hessianMatrix_apply, hessianMatrix_apply, hev_fd.fderiv_eq]
    simp [jet_bar, hu_bar_eq x (subset_closure hxQ) t ⟨ht.1.le, ht.2⟩, hgr, hhs]
  have hjet_Q_T : ∀ x ∈ Q, jet_bar (x, T_star) ∈ K_jet := fun x hxQ ↦ by
    have hcont : ContinuousAt (fun t ↦ jet_bar (x, t)) T_star :=
      (hjet_bar_cd (x, T_star) ⟨hcl_star (subset_closure hxQ),
        ⟨by linarith, by linarith⟩⟩).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
    have hcl_t : T_star ∈ closure (Ioo (T_star - δ) T_star) := by
      rw [closure_Ioo (by linarith : T_star - δ ≠ T_star)]; exact right_mem_Icc.mpr (by linarith)
    have hne : (𝓝[Ioo (T_star - δ) T_star] T_star).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp hcl_t
    exact hK_comp.isClosed.mem_of_tendsto
      (hcont.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[Ioo (T_star - δ) T_star] T_star ≤ 𝓝 T_star))
      (eventually_mem_nhdsWithin.mono fun t (ht : t ∈ Ioo (T_star - δ) T_star) ↦ by
        rw [hjet_Q_eq x hxQ t ht]
        exact hu_jet x (subset_closure hxQ) t ⟨by linarith [ht.1], ht.2⟩)
  have hjet_cl_T : ∀ x ∈ closure Q, jet_bar (x, T_star) ∈ K_jet := fun x hx ↦ by
    have hc_y : ContinuousAt (fun y : Euc n ↦ (y, T_star)) x :=
      continuousAt_id.prodMk continuousAt_const
    have hcont : ContinuousWithinAt (fun y ↦ jet_bar (y, T_star)) (closure Q) x :=
      ((hjet_bar_cd (x, T_star) ⟨hcl_star hx, ⟨by linarith, by linarith⟩⟩).continuousAt.comp_of_eq
        hc_y rfl).continuousWithinAt
    have hne : (𝓝[Q] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
    exact hK_comp.isClosed.mem_of_tendsto
      (hcont.tendsto.mono_left (nhdsWithin_mono _ subset_closure))
      (eventually_mem_nhdsWithin.mono hjet_Q_T)
  let P_mat : Euc n × ℝ × Euc n × Mat n → Mat n :=
    fun q ↦ matrixPartialDeriv (F q.1 q.2.1 q.2.2.1) q.2.2.2
  have hpar_Q_T : ∀ x ∈ Q, IsUniformlyParabolicMatrix lam₁ Lam₁ (P_mat (jet_bar (x, T_star))) :=
    fun x hxQ ↦ by
      have hc_t : ContinuousAt (fun t : ℝ ↦ (x, t)) T_star :=
        continuousAt_const.prodMk continuousAt_id
      have hcont : ContinuousAt (fun t ↦ P_mat (jet_bar (x, t))) T_star :=
        (continuousAt_matrixPartialDeriv_jet hΩ hF_sm (hK_sub (hjet_Q_T x hxQ))).comp_of_eq
          ((hjet_bar_cd (x, T_star) ⟨hcl_star (subset_closure hxQ),
            ⟨by linarith, by linarith⟩⟩).continuousAt.comp_of_eq hc_t rfl) rfl
      have hcl_t : T_star ∈ closure (Ioo (T_star - δ) T_star) := by
        rw [closure_Ioo (by linarith : T_star - δ ≠ T_star)]; exact right_mem_Icc.mpr (by linarith)
      have hne : (𝓝[Ioo (T_star - δ) T_star] T_star).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp hcl_t
      have hpar0 := isUniformlyParabolicMatrix_iff.mp
        (hu_par x (subset_closure hxQ) 0 ⟨le_rfl, by linarith⟩)
      exact (isClosed_isUniformlyParabolicMatrix hpar0.1 hpar0.2.1).mem_of_tendsto
        (hcont.tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[Ioo (T_star - δ) T_star] T_star ≤ 𝓝 T_star))
        (eventually_mem_nhdsWithin.mono fun t (ht : t ∈ Ioo (T_star - δ) T_star) ↦ by
          dsimp only [P_mat]; rw [hjet_Q_eq x hxQ t ht]
          exact hu_par x (subset_closure hxQ) t ⟨by linarith [ht.1], ht.2⟩)
  have hpar_cl_T : ∀ x ∈ closure Q,
      IsUniformlyParabolicMatrix lam₁ Lam₁ (P_mat (jet_bar (x, T_star))) := fun x hx ↦ by
    have hc_y : ContinuousAt (fun y : Euc n ↦ (y, T_star)) x :=
      continuousAt_id.prodMk continuousAt_const
    have hcont : ContinuousWithinAt (fun y ↦ P_mat (jet_bar (y, T_star))) (closure Q) x :=
      (((continuousAt_matrixPartialDeriv_jet hΩ hF_sm (hK_sub (hjet_cl_T x hx))).comp_of_eq
        (hjet_bar_cd (x, T_star)
          ⟨hcl_star hx, ⟨by linarith, by linarith⟩⟩).continuousAt rfl).comp_of_eq
        hc_y rfl).continuousWithinAt
    have hne : (𝓝[Q] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
    have hpar0 := isUniformlyParabolicMatrix_iff.mp (hu_par x hx 0 ⟨le_rfl, by linarith⟩)
    exact (isClosed_isUniformlyParabolicMatrix hpar0.1 hpar0.2.1).mem_of_tendsto
      (hcont.tendsto.mono_left (nhdsWithin_mono _ subset_closure))
      (eventually_mem_nhdsWithin.mono hpar_Q_T)
  refine ⟨hu_T_cd, fun x hx ↦ hK_sub (hjet_cl_T x hx), hpar_cl_T, ?_⟩
  let w : Euc n → ℝ → ℝ := fun x s ↦ u_bar x (T_star + s)
  refine satisfiesNonlinearParabolicCompatibility_iff.mpr ⟨w, δ, hδ, ?_, ?_, ?_, ?_⟩
  · intro x hx s hs
    exact (hu_bar_cd.contDiffAt ((hU_star.prod isOpen_Ioo).mem_nhds
      ⟨hx.1, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩)).comp (x, s)
      (contDiffAt_fst.prodMk (contDiffAt_const.add contDiffAt_snd))
  · intro x _
    exact ⟨by simp [w, u_T], fun _ ↦ by simp [w, u_T]⟩
  · intro x hx s hs
    exact hu_bar_bc x hx.2 (T_star + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · intro x hx m
    let R_w : Euc n × ℝ → ℝ := fun z ↦
      deriv (w z.1) z.2 - F z.1 (w z.1 z.2) (gradient (fun y ↦ w y z.2) z.1)
        (hessianMatrix (fun y ↦ w y z.2) z.1)
    have hw_at0 : ContDiffAt ℝ ∞ (uncurry w) (x, 0) :=
      (hu_bar_cd.contDiffAt ((hU_star.prod isOpen_Ioo).mem_nhds
        ⟨hx.1, ⟨by linarith, by linarith⟩⟩)).comp (x, 0)
        (contDiffAt_fst.prodMk (contDiffAt_const.add contDiffAt_snd))
    have hR_cd : ContDiffAt ℝ ∞ R_w (x, 0) := by
      have h5 := contDiffAt_jetTuple hw_at0
      have hF_at : ContDiffAt ℝ ∞
          (fun q : Euc n × ℝ × Euc n × Mat n ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)
          (x, w x 0, gradient (fun y ↦ w y 0) x, hessianMatrix (fun y ↦ w y 0) x) := by
        simpa [w, jet_bar] using hF_sm.contDiffAt
          (hΩ.mem_nhds (hK_sub (hjet_cl_T x (frontier_subset_closure hx.2))))
      have hR2 : ContDiffAt ℝ ∞ ((fun q : Euc n × ℝ × Euc n × Mat n ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) ∘
          (fun z : Euc n × ℝ ↦ (z.1, w z.1 z.2, gradient (fun y ↦ w y z.2) z.1,
            hessianMatrix (fun y ↦ w y z.2) z.1))) (x, 0) :=
        hF_at.comp (x, 0) (h5.fst.prodMk h5.snd.snd)
      exact (contDiffAt_deriv_slice hw_at0).sub hR2
    have hR_zero : ∀ z ∈ Q ×ˢ Ioo (-δ) 0, R_w z = 0 := fun ⟨y, s⟩ ⟨hyQ, hs⟩ ↦ by
      have hdt : deriv (w y) s = deriv (u y) (T_star + s) := by
        have hev_s : w y =ᶠ[𝓝 s] fun t ↦ u y (T_star + t) := by
          filter_upwards [(isOpen_Ioo.mem_nhds hs : Ioo (-δ) 0 ∈ 𝓝 s)] with t ht
          exact hu_bar_eq y (subset_closure hyQ) (T_star + t)
            ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [hev_s.deriv_eq, deriv_comp_const_add]
      have hje := hjet_Q_eq y hyQ (T_star + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hw_val : w y s = u y (T_star + s) := congrArg (fun q ↦ q.2.1) hje
      have hgr_val : gradient (fun z ↦ w z s) y = gradient (fun z ↦ u z (T_star + s)) y :=
        congrArg (fun q ↦ q.2.2.1) hje
      have hhs_val : hessianMatrix (fun z ↦ w z s) y = hessianMatrix (fun z ↦ u z (T_star + s)) y :=
        congrArg (fun q ↦ q.2.2.2) hje
      dsimp only [R_w]
      rw [hdt, hw_val, hgr_val, hhs_val,
        hu_pde y hyQ (T_star + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ (by linarith [hs.2]),
        sub_self]
    have hR_it_zero : ∀ z ∈ Q ×ˢ Ioo (-δ) 0, iteratedFDeriv ℝ m R_w z = 0 := fun z hz ↦ by
      have hev : R_w =ᶠ[𝓝 z] 0 :=
        Filter.eventually_of_mem ((hQ.isOpen.prod isOpen_Ioo).mem_nhds hz) hR_zero
      rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_zero]; rfl
    have hcl_mem : (x, (0 : ℝ)) ∈ closure (Q ×ˢ Ioo (-δ) 0) := by
      rw [closure_prod_eq, closure_Ioo (by linarith : -δ ≠ 0)]
      exact ⟨frontier_subset_closure hx.2, right_mem_Icc.mpr (by linarith)⟩
    have hne : (𝓝[Q ×ˢ Ioo (-δ) 0] (x, (0 : ℝ))).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp hcl_mem
    exact tendsto_nhds_unique
      ((hR_cd.continuousAt_iteratedFDeriv (by simp)).tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun z hz ↦ (hR_it_zero z hz).symm))

/-- Spatial gradient and Hessian matrix of two functions agreeing on an open set `Q` agree at
every `x ∈ Q`. -/
lemma grad_hess_eq_of_eqOn_Q {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ_open : IsOpen Q)
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hxQ : x ∈ Q)
    (heq : EqOn f₁ f₂ Q) :
    gradient f₁ x = gradient f₂ x ∧ hessianMatrix f₁ x = hessianMatrix f₂ x := by
  have hev : f₁ =ᶠ[𝓝 x] f₂ := Filter.eventuallyEq_iff_exists_mem.mpr ⟨Q, hQ_open.mem_nhds hxQ, heq⟩
  have hev_fd : fderiv ℝ f₁ =ᶠ[𝓝 x] fderiv ℝ f₂ := by
    filter_upwards [hQ_open.mem_nhds hxQ] with y hy
    exact (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Q, hQ_open.mem_nhds hy, heq⟩).fderiv_eq
  exact ⟨by
      ext a
      rw [gradient_apply_eq_fderiv_apply_single, gradient_apply_eq_fderiv_apply_single,
        hev.fderiv_eq],
    by ext a b; rw [hessianMatrix_apply, hessianMatrix_apply, hev_fd.fderiv_eq]⟩

/-- Spatial gradient and Hessian matrix of two `C²` functions agreeing on `closure Q` (for an open
set `Q`) agree at every `x ∈ closure Q`. -/
lemma grad_hess_eq_of_eqOn_closure {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ_open : IsOpen Q)
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Q)
    (hf₁ : ContDiffAt ℝ 2 f₁ x) (hf₂ : ContDiffAt ℝ 2 f₂ x) (heq : EqOn f₁ f₂ (closure Q)) :
    gradient f₁ x = gradient f₂ x ∧ hessianMatrix f₁ x = hessianMatrix f₂ x := by
  have hfd_Q : EqOn (fderiv ℝ f₁) (fderiv ℝ f₂) Q := fun y hy ↦
    (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Q, hQ_open.mem_nhds hy, fun w hw ↦
      heq (subset_closure hw)⟩).fderiv_eq
  have hfd2_Q : EqOn (fderiv ℝ (fderiv ℝ f₁)) (fderiv ℝ (fderiv ℝ f₂)) Q := fun y hy ↦
    (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Q, hQ_open.mem_nhds hy, hfd_Q⟩).fderiv_eq
  have hne : (𝓝[Q] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hfd_x : fderiv ℝ f₁ x = fderiv ℝ f₂ x :=
    tendsto_nhds_unique
      ((hf₁.fderiv_right (m := 1) (by decide)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (((hf₂.fderiv_right (m := 1) (by decide)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).congr' (eventually_mem_nhdsWithin.mono fun y hy ↦ (hfd_Q hy).symm))
  have hfd2_x : fderiv ℝ (fderiv ℝ f₁) x = fderiv ℝ (fderiv ℝ f₂) x :=
    tendsto_nhds_unique
      (((hf₁.fderiv_right (m := 1) (by decide)).fderiv_right (m := 0)
        (by decide)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((((hf₂.fderiv_right (m := 1) (by decide)).fderiv_right (m := 0)
        (by decide)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (eventually_mem_nhdsWithin.mono fun y hy ↦ (hfd2_Q hy).symm))
  exact ⟨by
      ext a
      rw [gradient_apply_eq_fderiv_apply_single, gradient_apply_eq_fderiv_apply_single, hfd_x],
    by ext a b; rw [hessianMatrix_apply, hessianMatrix_apply, hfd2_x]⟩

private lemma hasFTaylorSeriesUpToOn_of_contDiffAt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {s : Set E} (hf : ∀ x ∈ s, ContDiffAt ℝ ∞ f x) :
    HasFTaylorSeriesUpToOn ∞ f (ftaylorSeries ℝ f) s where
  zero_eq x _ := iteratedFDeriv_zero_apply _
  fderivWithin m hm x hx := by
    have hfd := ((hf x hx).differentiableAt_iteratedFDeriv (m := m)
      hm).hasFDerivAt.hasFDerivWithinAt (s := s)
    rwa [fderiv_iteratedFDeriv] at hfd
  cont m _ x hx := ((hf x hx).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt

private lemma exists_contDiff_eqOn_halfSpace {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (ℓ : E →L[ℝ] ℝ) {e : E} (hℓe : ℓ e = 1)
    {s : Set E} (hs : IsOpen s) {a : E} (ha : a ∈ s)
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f (s ∩ {z | 0 ≤ ℓ z})) :
    ∃ (g : E → ℝ) (r : ℝ), 0 < r ∧ ball a r ⊆ s ∧ ContDiff ℝ ∞ g ∧
      EqOn g f (ball a r ∩ {z | 0 ≤ ℓ z}) := by
  let H : Set E := {z | 0 ≤ ℓ z}
  have hH_closed : IsClosed H := isClosed_le continuous_const ℓ.continuous
  have hH_conv : Convex ℝ H := by
    intro x hx y hy c d hc hd _
    simp only [H, mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
    nlinarith
  have hH_int : (interior H).Nonempty :=
    ⟨e, mem_interior.mpr ⟨{z | 0 < ℓ z}, fun _ hz ↦ show 0 ≤ ℓ _ from le_of_lt hz,
      isOpen_lt continuous_const ℓ.continuous, by simp [hℓe]⟩⟩
  have hH_ud : UniqueDiffOn ℝ H := uniqueDiffOn_convex hH_conv hH_int
  obtain ⟨R, hR, hRs⟩ := Metric.isOpen_iff.mp hs a ha
  let χ : ContDiffBump a := ⟨R / 4, R / 2, by positivity, by linarith⟩
  have hχ_supp : tsupport χ ⊆ s :=
    χ.tsupport_eq.subset.trans ((closedBall_subset_ball (by dsimp [χ]; linarith)).trans hRs)
  have hχ_comp : IsCompact (tsupport χ) := by
    rw [χ.tsupport_eq]; exact isCompact_closedBall a _
  let f_cut : E → ℝ := fun z ↦ χ z * f z
  have hf_cut_zero : ∀ z, z ∉ tsupport χ → f_cut =ᶠ[𝓝 z] 0 := fun z hz ↦ by
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz] with w hw
    simp [f_cut, image_eq_zero_of_notMem_tsupport hw]
  have hf_cut : ContDiffOn ℝ ∞ f_cut H := by
    intro z hz
    by_cases hzs : z ∈ s
    · have h1 : ContDiffWithinAt ℝ ∞ f_cut (H ∩ s) z :=
        ((χ.contDiff.contDiffOn (s := s ∩ H)).mul hf) z ⟨hzs, hz⟩ |>.mono (by
          rw [inter_comm])
      exact (contDiffWithinAt_inter (hs.mem_nhds hzs)).mp h1
    · have hz_nsupp : z ∉ tsupport χ := fun h ↦ hzs (hχ_supp h)
      exact (contDiffAt_const.congr_of_eventuallyEq (hf_cut_zero z hz_nsupp)).contDiffWithinAt
  let F : ∀ m : ℕ, E → ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) ℝ :=
    fun m ↦ iteratedFDerivWithin ℝ m f_cut H
  obtain ⟨h_eq, -, h_cd, -, -⟩ := seeleyInf_halfSpace_extension ℓ hℓe isOpen_univ subset_rfl
    (fun _ _ _ _ ↦ mem_univ _) (fun _ _ _ _ ↦ mem_univ _) (f := f_cut) (F := F)
    (fun m ↦ by rw [univ_inter]; exact hf_cut.continuousOn_iteratedFDerivWithin (by simp) hH_ud)
    (fun m ↦ by
      obtain ⟨B, hB⟩ := (hχ_comp.inter_right hH_closed).exists_bound_of_continuousOn
        ((hf_cut.continuousOn_iteratedFDerivWithin (m := m) (by simp) hH_ud).mono
          inter_subset_right)
      refine ⟨max B 0, le_max_right _ _, fun z hz ↦ ?_⟩
      by_cases hzs : z ∈ tsupport χ
      · exact (hB z ⟨hzs, hz.2⟩).trans (le_max_left _ _)
      · have hev := hf_cut_zero z hzs
        have hcd_z : ContDiffAt ℝ m f_cut z :=
          (contDiffAt_const.congr_of_eventuallyEq hev).of_le (natCast_le_infty m)
        have h0 : F m z = 0 := by
          rw [show F m z = iteratedFDeriv ℝ m f_cut z from
            iteratedFDerivWithin_eq_iteratedFDeriv hH_ud hcd_z hz.2,
            (hev.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_zero]
          rfl
        simp [h0])
    (hf_cut.mono fun z hz ↦ show 0 ≤ ℓ z from le_of_lt hz.2)
    (fun m z hz ↦ by
      have hH_nhds : H ∈ 𝓝 z :=
        Filter.mem_of_superset ((isOpen_lt continuous_const ℓ.continuous).mem_nhds hz.2)
          fun w hw ↦ show 0 ≤ ℓ w from le_of_lt hw
      exact iteratedFDerivWithin_eq_iteratedFDeriv hH_ud
        ((hf_cut.contDiffAt hH_nhds).of_le (natCast_le_infty m))
        (show 0 ≤ ℓ z from le_of_lt hz.2))
    (fun z _ ↦ iteratedFDerivWithin_zero_apply _)
  refine ⟨seeleyInfExtend ℓ e f_cut, R / 4, by positivity,
    (ball_subset_ball (by linarith)).trans hRs, contDiffOn_univ.mp h_cd, fun z hz ↦ ?_⟩
  rw [h_eq z (mem_univ z) hz.2]
  have hχ1 : χ z = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hz.1)
  simp [f_cut, hχ1]

private lemma exists_spatial_extension_of_contDiffOn_closure
    {Q : Set (Euc n)} (hn : 0 < n) (hQ : IsSmoothBoundedDomain Q)
    {a₀ a' b' b₀ : ℝ} (ha : a₀ < a') (hb : b' < b₀)
    {u : Euc n → ℝ → ℝ} (hu : ContDiffOn ℝ ∞ (uncurry u) (closure Q ×ˢ Icc a₀ b₀)) :
    ∃ G : Euc n × ℝ → ℝ, ContDiff ℝ ∞ G ∧
      ∀ x ∈ closure Q, ∀ t ∈ Ioo a' b', G (x, t) = u x t := by
  obtain ⟨G, hG_eq, -⟩ :=
    (isClosed_closure.prod isClosed_Icc :
      IsClosed (closure Q ×ˢ Icc a' b')).exists_contMDiffMap_eqOn
      (I := 𝓘(ℝ, Euc n × ℝ)) (n := (⊤ : ℕ∞)) isOpen_univ (subset_univ _)
      (g := uncurry u) fun ⟨x₀, t₀⟩ ⟨hx₀, ht₀⟩ ↦ by
        have ht₀_ioo : t₀ ∈ Ioo a₀ b₀ := ⟨lt_of_lt_of_le ha ht₀.1, lt_of_le_of_lt ht₀.2 hb⟩
        by_cases hx₀Q : x₀ ∈ Q
        · refine ⟨Q ×ˢ Ioo a₀ b₀, (hQ.isOpen.prod isOpen_Ioo).mem_nhds ⟨hx₀Q, ht₀_ioo⟩,
            uncurry u, contMDiffOn_iff_contDiffOn.mpr
              (hu.mono (Set.prod_mono subset_closure Ioo_subset_Icc_self)),
            fun _ _ ↦ rfl⟩
        · have hx₀_fr : x₀ ∈ frontier Q := ⟨hx₀, by rwa [hQ.isOpen.interior_eq]⟩
          obtain ⟨C⟩ := PaperLib.Analysis.NonlinearParabolicRegularity.exists_boundaryChart
            hn hQ isOpen_univ ⟨mem_univ x₀, hx₀_fr⟩
          let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
          let ℓ : Euc n × ℝ →L[ℝ] ℝ :=
            (EuclideanSpace.proj i_last).comp (ContinuousLinearMap.fst ℝ (Euc n) ℝ)
          let e_vec : Euc n × ℝ := (EuclideanSpace.single i_last 1, 0)
          have hℓe : ℓ e_vec = 1 := by simp [ℓ, e_vec]
          let f_ch : Euc n × ℝ → ℝ := fun z ↦ u (C.e.symm z.1) z.2
          have hf_ch_cd : ContDiffOn ℝ ∞ f_ch
              ((ball (0 : Euc n) C.R ×ˢ Ioo a₀ b₀) ∩ {z | 0 ≤ ℓ z}) := by
            have hmap : ContDiffOn ℝ ∞ (fun z : Euc n × ℝ ↦ (C.e.symm z.1, z.2))
                ((ball (0 : Euc n) C.R ×ˢ Ioo a₀ b₀) ∩ {z | 0 ≤ ℓ z}) := by
              rintro ⟨y, t⟩ ⟨⟨hy_ball, _⟩, _⟩
              have hsymm_at : ContDiffAt ℝ ∞ C.e.symm y :=
                C.symm_cd y (ball_subset_ball (by linarith [C.hR]) hy_ball)
              exact ((hsymm_at.comp (y, t) contDiffAt_fst).prodMk contDiffAt_snd).contDiffWithinAt
            refine hu.comp hmap ?_
            rintro ⟨y, t⟩ ⟨⟨hy_ball, ht_ioo⟩, hy_nn⟩
            have hy2 : y ∈ ball (0 : Euc n) (2 * C.R) :=
              ball_subset_ball (by linarith [C.hR]) hy_ball
            exact ⟨(C.symm_mem_closure_iff y hy2).mpr hy_nn, Ioo_subset_Icc_self ht_ioo⟩
          have ha_mem : ((0 : Euc n), t₀) ∈ ball (0 : Euc n) C.R ×ˢ Ioo a₀ b₀ :=
            ⟨mem_ball_self C.hR, ht₀_ioo⟩
          obtain ⟨g, r, hr, -, hg_cd, hg_eq⟩ :=
            exists_contDiff_eqOn_halfSpace ℓ hℓe (isOpen_ball.prod isOpen_Ioo) ha_mem hf_ch_cd
          let φ_loc : Euc n × ℝ → Euc n × ℝ := fun z ↦ (C.e z.1, z.2)
          let V : Set (Euc n × ℝ) :=
            ((C.e.source ∩ C.e ⁻¹' ball 0 C.R) ×ˢ Ioo a₀ b₀) ∩ φ_loc ⁻¹' ball (0, t₀) r
          have hφ_cd : ContDiff ℝ ∞ φ_loc := (C.toFun_cd.comp contDiff_fst).prodMk contDiff_snd
          have hV_open : IsOpen V :=
            ((C.e.continuousOn.isOpen_inter_preimage C.e.open_source isOpen_ball).prod
              isOpen_Ioo).inter (isOpen_ball.preimage hφ_cd.continuous)
          have hz₀_V : (x₀, t₀) ∈ V :=
            ⟨⟨⟨C.x₀_mem, by simp [C.toFun_x₀, C.hR]⟩, ht₀_ioo⟩,
              by simp [φ_loc, C.toFun_x₀, mem_ball_self hr]⟩
          refine ⟨V, hV_open.mem_nhds hz₀_V, g ∘ φ_loc,
            contMDiffOn_iff_contDiffOn.mpr (hg_cd.comp hφ_cd).contDiffOn, ?_⟩
          rintro ⟨x, t⟩ ⟨⟨hxcl, _⟩, ⟨⟨⟨hx_src, hx_ball⟩, _⟩, hφ_ball⟩⟩
          have he_symm : C.e.symm (C.e x) = x := C.e.left_inv hx_src
          have hx2 : C.e x ∈ ball (0 : Euc n) (2 * C.R) :=
            ball_subset_ball (by linarith [C.hR]) hx_ball
          have hnn : 0 ≤ ℓ (φ_loc (x, t)) :=
            (C.symm_mem_closure_iff (C.e x) hx2).mp (by rwa [he_symm])
          simpa [Function.comp_apply, f_ch, φ_loc, he_symm] using hg_eq ⟨hφ_ball, hnn⟩
  exact ⟨G, contMDiff_iff_contDiff.mp G.contMDiff,
    fun x hx t ht ↦ hG_eq ⟨hx, Ioo_subset_Icc_self ht⟩⟩

/-- Smoothly pastes an admissible solution `u` on `closure Q × [0, T_star)` with a short-time
continuation `v` on `closure Q × [0, τ]` across `t = T_star`, preserving smoothness, 2-jet
membership, the PDE, initial/boundary conditions, and exact 2-jets on both `[0, T_star)` and
`[T_star, T_star + τ]`. -/
lemma paste_continuation_solution
    {Q U_star : Set (EuclideanSpace ℝ (Fin n))} (hn : 0 < n) (hQ : IsSmoothBoundedDomain Q)
    (hU_star : IsOpen U_star) (hcl_star : closure Q ⊆ U_star)
    {Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)} (hΩ : IsOpen Ω_jet)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hF_sm : ContDiffOn ℝ ∞ (fun q : _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    {g u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {T_star δ τ : ℝ} (hδ : 0 < δ) (hδT : δ < T_star)
    (hτ : 0 < τ) {u u_bar v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_sm : ∀ x ∈ closure Q, ∀ t ∈ Ico 0 T_star, ContDiffAt ℝ ∞ (uncurry u) (x, t))
    (hu_jet : ∀ x ∈ closure Q, ∀ t ∈ Ico 0 T_star,
      (x, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ Ω_jet)
    (hu_pde : ∀ x ∈ Q, ∀ t ∈ Ioo 0 T_star, deriv (u x) t =
      F x (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x))
    (hu_init : ∀ x ∈ closure Q, u x 0 = u₀ x)
    (hu_bc : ∀ x ∈ frontier Q, ∀ t ∈ Ico 0 T_star, u x t = g x)
    (hu_bar_cd : ContDiffOn ℝ ∞ (uncurry u_bar) (U_star ×ˢ Ioo (T_star - δ) (T_star + δ)))
    (hu_bar_eq : ∀ x ∈ closure Q, ∀ t ∈ Ico (T_star - δ) T_star, u_bar x t = u x t)
    (hu_bar_jet : ∀ x ∈ closure Q, (x, u_bar x T_star, gradient (fun y ↦ u_bar y T_star) x,
        hessianMatrix (fun y ↦ u_bar y T_star) x) ∈ Ω_jet)
    (hv_sm : ∀ z ∈ closure Q ×ˢ Icc 0 τ, ContDiffAt ℝ ∞ (uncurry v) z)
    (hv_jet : ∀ x ∈ closure Q, ∀ t ∈ Icc 0 τ,
      (x, v x t, gradient (fun y ↦ v y t) x, hessianMatrix (fun y ↦ v y t) x) ∈ Ω_jet)
    (hv_pde : ∀ x ∈ Q, ∀ t ∈ Ioc 0 τ, deriv (v x) t =
      F x (v x t) (gradient (fun y ↦ v y t) x) (hessianMatrix (fun y ↦ v y t) x))
    (hv_init : ∀ x ∈ closure Q, v x 0 = u_bar x T_star)
    (hv_bc : ∀ x ∈ frontier Q, ∀ t ∈ Icc 0 τ, v x t = g x) :
    ∃ u_ext : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      (∀ z ∈ closure Q ×ˢ Icc 0 (T_star + τ), ContDiffAt ℝ ∞ (uncurry u_ext) z) ∧
      (∀ x ∈ closure Q, ∀ t ∈ Icc 0 (T_star + τ), (x, u_ext x t, gradient (fun y ↦ u_ext y t) x,
          hessianMatrix (fun y ↦ u_ext y t) x) ∈ Ω_jet) ∧
      (∀ x ∈ Q, ∀ t ∈ Ioc 0 (T_star + τ), deriv (u_ext x) t =
        F x (u_ext x t) (gradient (fun y ↦ u_ext y t) x)
          (hessianMatrix (fun y ↦ u_ext y t) x)) ∧
      (∀ x ∈ closure Q, u_ext x 0 = u₀ x) ∧
      (∀ x ∈ frontier Q, ∀ t ∈ Icc 0 (T_star + τ), u_ext x t = g x) ∧
      (∀ x ∈ closure Q, ∀ t ∈ Ico 0 T_star,
        (x, u_ext x t, gradient (fun y ↦ u_ext y t) x, hessianMatrix (fun y ↦ u_ext y t) x) =
        (x, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x)) ∧
      (∀ x ∈ closure Q, ∀ t ∈ Icc T_star (T_star + τ),
        (x, u_ext x t, gradient (fun y ↦ u_ext y t) x, hessianMatrix (fun y ↦ u_ext y t) x) =
        (x, v x (t - T_star), gradient (fun y ↦ v y (t - T_star)) x,
          hessianMatrix (fun y ↦ v y (t - T_star)) x)) := by
  let v_shift : Euc n → ℝ → ℝ := fun x t ↦ v x (t - T_star)
  have hv_shift_cd : ∀ x ∈ closure Q, ∀ t ∈ Icc T_star (T_star + τ),
      ContDiffAt ℝ ∞ (uncurry v_shift) (x, t) := fun x hx t ht ↦
    (hv_sm (x, t - T_star) ⟨hx, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩).comp (x, t)
      (contDiffAt_fst.prodMk (contDiffAt_snd.sub contDiffAt_const))
  have hjet_agree : ∀ m : ℕ, ∀ x ∈ Q,
      iteratedFDeriv ℝ m (fun z : Euc n × ℝ ↦ u_bar z.1 (T_star + z.2)) (x, 0) =
        iteratedFDeriv ℝ m (uncurry v) (x, 0) := by
    refine iteratedFDeriv_eq_of_parabolic_pde_left_right (u₁ := fun x s ↦ u_bar x (T_star + s))
      hQ.isOpen hΩ hF_sm hδ hτ
      (fun x hxQ ↦ ContDiffWithinAt.comp_of_eq (x, 0)
        (hu_bar_cd.contDiffAt ((hU_star.prod isOpen_Ioo).mem_nhds
          ⟨hcl_star (subset_closure hxQ), ⟨by linarith, by linarith⟩⟩) :
            ContDiffAt ℝ ∞ (uncurry u_bar) (x, T_star))
        (contDiffAt_fst.prodMk (contDiffAt_const.add contDiffAt_snd) :
          ContDiffAt ℝ ∞ (fun z : Euc n × ℝ ↦ (z.1, T_star + z.2)) (x, 0))
        (Set.mapsTo_univ _ _) (by simp))
      (fun x hxQ ↦ hv_sm (x, 0) ⟨subset_closure hxQ, left_mem_Icc.mpr hτ.le⟩)
      (fun x hxQ ↦ by simp [hv_init x (subset_closure hxQ)])
      (fun x hxQ ↦ by simpa using hu_bar_jet x (subset_closure hxQ))
      (fun x hxQ s hs ↦ ?_) (fun x hxQ s hs ↦ hv_pde x hxQ s ⟨hs.1, hs.2.le⟩)
    have hdt : deriv (fun r ↦ u_bar x (T_star + r)) s = deriv (u x) (T_star + s) := by
      have hev : (fun r ↦ u_bar x (T_star + r)) =ᶠ[𝓝 s] fun r ↦ u x (T_star + r) := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
        exact hu_bar_eq x (subset_closure hxQ) (T_star + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩
      rw [hev.deriv_eq, deriv_comp_const_add]
    obtain ⟨hgr, hhs⟩ := grad_hess_eq_of_eqOn_Q hQ.isOpen hxQ fun y hy ↦
      hu_bar_eq y (subset_closure hy) (T_star + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [hdt, hu_bar_eq x (subset_closure hxQ) (T_star + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩,
      hgr, hhs]
    exact hu_pde x hxQ (T_star + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  let shiftT : Euc n × ℝ → Euc n × ℝ := fun z ↦ (z.1, z.2 - T_star)
  let unshiftT : Euc n × ℝ → Euc n × ℝ := fun z ↦ (z.1, T_star + z.2)
  have hjet_shift_Q : ∀ m : ℕ, ∀ x ∈ Q, iteratedFDeriv ℝ m (uncurry u_bar) (x, T_star) =
        iteratedFDeriv ℝ m (uncurry v_shift) (x, T_star) := fun m x hxQ ↦ by
    have h2 : uncurry v_shift = uncurry v ∘ shiftT := rfl
    have hcomp1 : uncurry u_bar = (uncurry u_bar ∘ unshiftT) ∘ shiftT := by
      ext z; simp [unshiftT, shiftT]
    have hs_at : ContDiffAt ℝ ∞ shiftT (x, T_star) :=
      contDiffAt_fst.prodMk (contDiffAt_snd.sub contDiffAt_const)
    have hus_at : ContDiffAt ℝ ∞ (uncurry u_bar ∘ unshiftT) (x, 0) :=
      ContDiffWithinAt.comp_of_eq (x, 0)
        (hu_bar_cd.contDiffAt ((hU_star.prod isOpen_Ioo).mem_nhds
          ⟨hcl_star (subset_closure hxQ), ⟨by linarith, by linarith⟩⟩) :
            ContDiffAt ℝ ∞ (uncurry u_bar) (x, T_star))
        (contDiffAt_fst.prodMk (contDiffAt_const.add contDiffAt_snd) :
          ContDiffAt ℝ ∞ unshiftT (x, 0)) (Set.mapsTo_univ _ _)
        (by dsimp [unshiftT]; rw [add_zero])
    have hv_at0 : ContDiffAt ℝ ∞ (uncurry v) (x, 0) :=
      hv_sm (x, 0) ⟨subset_closure hxQ, left_mem_Icc.mpr hτ.le⟩
    have hst : shiftT (x, T_star) = (x, 0) := by simp [shiftT]
    rw [hcomp1, iteratedFDeriv_comp (hst ▸ hus_at) hs_at (by simp), h2,
      iteratedFDeriv_comp (hst ▸ hv_at0) hs_at (by simp)]
    simp only [FormalMultilinearSeries.taylorComp, hst]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    ext w
    simp only [FormalMultilinearSeries.compAlongOrderedFinpartition_apply]
    change (ftaylorSeries ℝ (uncurry u_bar ∘ unshiftT) (x, 0) c.length) _ =
      (ftaylorSeries ℝ (uncurry v) (x, 0) c.length) _
    rw [show ftaylorSeries ℝ (uncurry u_bar ∘ unshiftT) (x, 0) c.length =
      ftaylorSeries ℝ (uncurry v) (x, 0) c.length from hjet_agree c.length x hxQ]
  have hjet_shift_cl : ∀ m : ℕ, ∀ x ∈ closure Q, iteratedFDeriv ℝ m (uncurry u_bar) (x, T_star) =
        iteratedFDeriv ℝ m (uncurry v_shift) (x, T_star) := fun m x hx ↦ by
    have hc_y : ContinuousAt (fun y : Euc n ↦ (y, T_star)) x :=
      continuousAt_id.prodMk continuousAt_const
    have hc1 : ContinuousWithinAt (fun y ↦ iteratedFDeriv ℝ m (uncurry u_bar) (y, T_star))
        (closure Q) x :=
      (((hu_bar_cd.contDiffAt ((hU_star.prod isOpen_Ioo).mem_nhds
        ⟨hcl_star hx, ⟨by linarith, by linarith⟩⟩)).continuousAt_iteratedFDeriv
        (by simp)).comp_of_eq hc_y rfl).continuousWithinAt
    have hc2 : ContinuousWithinAt (fun y ↦ iteratedFDeriv ℝ m (uncurry v_shift) (y, T_star))
        (closure Q) x :=
      (((hv_shift_cd x hx T_star ⟨le_rfl, by linarith⟩).continuousAt_iteratedFDeriv
        (by simp)).comp_of_eq hc_y rfl).continuousWithinAt
    have hne : (𝓝[Q] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
    exact tendsto_nhds_unique (hc1.tendsto.mono_left (nhdsWithin_mono _ subset_closure))
      ((hc2.tendsto.mono_left (nhdsWithin_mono _ subset_closure)).congr'
        (eventually_mem_nhdsWithin.mono fun y hy ↦ (hjet_shift_Q m y hy).symm))
  let u_mid : Euc n → ℝ → ℝ := fun x t ↦ if t < T_star then u_bar x t else v_shift x t
  let a₀ := T_star - 3 * δ / 4
  let b₀ := T_star + 3 * τ / 4
  let S_le : Set (Euc n × ℝ) := closure Q ×ˢ Icc a₀ T_star
  let S_ge : Set (Euc n × ℝ) := closure Q ×ˢ Icc T_star b₀
  let p_mid : Euc n × ℝ → FormalMultilinearSeries ℝ (Euc n × ℝ) ℝ := fun z m ↦
    if z.2 < T_star then iteratedFDeriv ℝ m (uncurry u_bar) z
    else iteratedFDeriv ℝ m (uncurry v_shift) z
  have hu_mid_le : HasFTaylorSeriesUpToOn ∞ (uncurry u_mid) p_mid S_le := by
    have hbar : HasFTaylorSeriesUpToOn ∞ (uncurry u_bar)
        (ftaylorSeries ℝ (uncurry u_bar)) S_le :=
      hasFTaylorSeriesUpToOn_of_contDiffAt fun ⟨x, t⟩ ⟨hx, ht⟩ ↦
        hu_bar_cd.contDiffAt ((hU_star.prod isOpen_Ioo).mem_nhds
          ⟨hcl_star hx, ⟨by dsimp only [a₀] at ht; linarith [ht.1], by linarith [ht.2]⟩⟩)
    refine (hbar.congr fun ⟨x, t⟩ ⟨hx, ht⟩ ↦ ?_).congr_series fun m _ ⟨x, t⟩ ⟨hx, ht⟩ ↦ ?_
    · change (if t < T_star then u_bar x t else v_shift x t) = u_bar x t
      split_ifs with hlt
      · rfl
      · have htT : t = T_star := le_antisymm ht.2 (not_lt.mp hlt)
        simp [v_shift, htT, hv_init x hx]
    · change iteratedFDeriv ℝ m (uncurry u_bar) (x, t) =
        if t < T_star then iteratedFDeriv ℝ m (uncurry u_bar) (x, t)
        else iteratedFDeriv ℝ m (uncurry v_shift) (x, t)
      split_ifs with hlt
      · rfl
      · have htT : t = T_star := le_antisymm ht.2 (not_lt.mp hlt)
        rw [htT, hjet_shift_cl m x hx]
  have hu_mid_ge : HasFTaylorSeriesUpToOn ∞ (uncurry u_mid) p_mid S_ge := by
    have hvsh : HasFTaylorSeriesUpToOn ∞ (uncurry v_shift)
        (ftaylorSeries ℝ (uncurry v_shift)) S_ge :=
      hasFTaylorSeriesUpToOn_of_contDiffAt fun ⟨x, t⟩ ⟨hx, ht⟩ ↦
        hv_shift_cd x hx t ⟨ht.1, by dsimp only [b₀] at ht; linarith [ht.2]⟩
    refine (hvsh.congr fun ⟨x, t⟩ ⟨_, ht⟩ ↦ ?_).congr_series fun m _ ⟨x, t⟩ ⟨_, ht⟩ ↦ ?_
    · change (if t < T_star then u_bar x t else v_shift x t) = v_shift x t
      simp [not_lt.mpr ht.1]
    · change iteratedFDeriv ℝ m (uncurry v_shift) (x, t) =
        if t < T_star then iteratedFDeriv ℝ m (uncurry u_bar) (x, t)
        else iteratedFDeriv ℝ m (uncurry v_shift) (x, t)
      simp [not_lt.mpr ht.1]
  have hS_union : S_le ∪ S_ge = closure Q ×ˢ Icc a₀ b₀ := by
    ext ⟨x, t⟩
    simp only [S_le, S_ge, mem_union, mem_prod, mem_Icc]
    constructor
    · rintro (⟨hx, h1, h2⟩ | ⟨hx, h1, h2⟩)
      · exact ⟨hx, h1, by dsimp only [b₀]; linarith⟩
      · exact ⟨hx, by dsimp only [a₀]; linarith, h2⟩
    · rintro ⟨hx, h1, h2⟩
      rcases le_total t T_star with hle | hge
      · exact Or.inl ⟨hx, h1, hle⟩
      · exact Or.inr ⟨hx, hge, h2⟩
  have hu_mid_cd_cl : ContDiffOn ℝ ∞ (uncurry u_mid) (closure Q ×ˢ Icc a₀ b₀) :=
    hS_union ▸ (hu_mid_le.union_of_isClosed hu_mid_ge
      (isClosed_closure.prod isClosed_Icc) (isClosed_closure.prod isClosed_Icc)).contDiffOn
  obtain ⟨G_br, hG_br_cd, hG_br_eq⟩ :=
    exists_spatial_extension_of_contDiffOn_closure hn hQ
      (a₀ := a₀) (a' := T_star - δ / 2) (b' := T_star + τ / 2) (b₀ := b₀)
      (by dsimp only [a₀]; linarith) (by dsimp only [b₀]; linarith) hu_mid_cd_cl
  let U_br : Set (Euc n) := univ
  let H_br : Euc n → ℝ → ℝ := fun x t ↦ G_br (x, t)
  have hU_br : IsOpen U_br := isOpen_univ
  have hcl_br : closure Q ⊆ U_br := subset_univ _
  have hH_br_cd : ContDiffOn ℝ ∞ (uncurry H_br) (U_br ×ˢ Ioo (T_star - δ / 2) (T_star + τ / 2)) :=
    hG_br_cd.contDiffOn
  have hH_br_eq : ∀ x ∈ closure Q, ∀ t ∈ Ioo (T_star - δ / 2) (T_star + τ / 2),
      H_br x t = u_mid x t := hG_br_eq
  let a₁ := T_star - δ / 4
  let b₁ := T_star - δ / 8
  let a₂ := T_star + τ / 8
  let b₂ := T_star + τ / 4
  let φ₁ : ℝ → ℝ := fun t ↦ Real.smoothTransition ((b₁ - t) / (b₁ - a₁))
  let φ₂ : ℝ → ℝ := fun t ↦ Real.smoothTransition ((b₂ - t) / (b₂ - a₂))
  let ψ₁ : ℝ → ℝ := φ₁
  let ψ₂ : ℝ → ℝ := fun t ↦ φ₂ t - φ₁ t
  let ψ₃ : ℝ → ℝ := fun t ↦ 1 - φ₂ t
  have hφ₁_cd : ContDiff ℝ ∞ φ₁ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hφ₂_cd : ContDiff ℝ ∞ φ₂ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hφ₁_one : ∀ t ≤ a₁, φ₁ t = 1 := fun t ht ↦
    Real.smoothTransition.one_of_one_le
      ((one_le_div (by dsimp only [a₁, b₁]; linarith [hδ])).mpr
        (by dsimp only [a₁, b₁] at *; linarith))
  have hφ₁_zero : ∀ t, b₁ ≤ t → φ₁ t = 0 := fun t ht ↦
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by dsimp only [b₁] at *; linarith)
        (by dsimp only [a₁, b₁]; linarith [hδ]))
  have hφ₂_one : ∀ t ≤ a₂, φ₂ t = 1 := fun t ht ↦
    Real.smoothTransition.one_of_one_le
      ((one_le_div (by dsimp only [a₂, b₂]; linarith [hτ])).mpr
        (by dsimp only [a₂, b₂] at *; linarith))
  have hφ₂_zero : ∀ t, b₂ ≤ t → φ₂ t = 0 := fun t ht ↦
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by dsimp only [b₂] at *; linarith)
        (by dsimp only [a₂, b₂]; linarith [hτ]))
  let u_ext : Euc n → ℝ → ℝ := fun x t ↦ ψ₁ t * u x t + ψ₂ t * H_br x t + ψ₃ t * v_shift x t
  have h_uext_cd : ∀ z ∈ closure Q ×ˢ Icc 0 (T_star + τ), ContDiffAt ℝ ∞ (uncurry u_ext) z := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    have ht₁ : ContDiffAt ℝ ∞ (fun z : Euc n × ℝ ↦ ψ₁ z.2 * u z.1 z.2) (x, t) := by
      by_cases hlt : t < T_star - δ / 16
      · exact (hφ₁_cd.contDiffAt.comp (x, t) contDiffAt_snd).mul
          (hu_sm x hx t ⟨ht.1, by linarith⟩)
      · have hgt : b₁ < t := by dsimp only [b₁]; linarith
        have hev : (fun z : Euc n × ℝ ↦ ψ₁ z.2 * u z.1 z.2) =ᶠ[𝓝 (x, t)] 0 := by
          filter_upwards [(isOpen_Ioi.preimage continuous_snd).mem_nhds hgt] with z hz
          simp [ψ₁, hφ₁_zero z.2 (le_of_lt hz)]
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have ht₂ : ContDiffAt ℝ ∞ (fun z : Euc n × ℝ ↦ ψ₂ z.2 * H_br z.1 z.2) (x, t) := by
      by_cases hlo : t < a₁
      · have hev : (fun z : Euc n × ℝ ↦ ψ₂ z.2 * H_br z.1 z.2) =ᶠ[𝓝 (x, t)] 0 := by
          filter_upwards [(isOpen_Iio.preimage continuous_snd).mem_nhds hlo] with z hz
          have hz' : z.2 < T_star - δ / 4 := hz
          simp [ψ₂, hφ₁_one z.2 (le_of_lt hz'),
            hφ₂_one z.2 (by dsimp only [a₂]; linarith)]
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · by_cases hhi : b₂ < t
        · have hev : (fun z : Euc n × ℝ ↦ ψ₂ z.2 * H_br z.1 z.2) =ᶠ[𝓝 (x, t)] 0 := by
            filter_upwards [(isOpen_Ioi.preimage continuous_snd).mem_nhds hhi] with z hz
            have hz' : T_star + τ / 4 < z.2 := hz
            simp [ψ₂, hφ₁_zero z.2 (by dsimp only [b₁]; linarith),
              hφ₂_zero z.2 (le_of_lt hz')]
          exact contDiffAt_const.congr_of_eventuallyEq hev
        · have hmem : (x, t) ∈ U_br ×ˢ Ioo (T_star - δ / 2) (T_star + τ / 2) :=
            ⟨hcl_br hx, ⟨by dsimp only [a₁] at hlo; linarith,
              by dsimp only [b₂] at hhi; linarith⟩⟩
          exact (((hφ₂_cd.sub hφ₁_cd).contDiffAt).comp (x, t) contDiffAt_snd).mul
            (hH_br_cd.contDiffAt ((hU_br.prod isOpen_Ioo).mem_nhds hmem))
    have ht₃ : ContDiffAt ℝ ∞ (fun z : Euc n × ℝ ↦ ψ₃ z.2 * v_shift z.1 z.2) (x, t) := by
      by_cases hlt : t < a₂
      · have hev : (fun z : Euc n × ℝ ↦ ψ₃ z.2 * v_shift z.1 z.2) =ᶠ[𝓝 (x, t)] 0 := by
          filter_upwards [(isOpen_Iio.preimage continuous_snd).mem_nhds hlt] with z hz
          simp [ψ₃, hφ₂_one z.2 (le_of_lt hz)]
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · have hT_le : T_star ≤ t := by dsimp only [a₂] at hlt; linarith
        exact ((contDiffAt_const.sub (hφ₂_cd.contDiffAt.comp (x, t) contDiffAt_snd))).mul
          (hv_shift_cd x hx t ⟨hT_le, ht.2⟩)
    exact (ht₁.add ht₂).add ht₃
  have hu_ext_lt : ∀ x ∈ closure Q, ∀ t ∈ Ico 0 T_star, u_ext x t = u x t := by
    intro x hx t ht
    have h3 : ψ₃ t = 0 := by
      dsimp only [ψ₃]; rw [hφ₂_one t (by dsimp only [a₂]; linarith [ht.2]), sub_self]
    by_cases h1 : t ≤ a₁
    · have hφ1 : φ₁ t = 1 := hφ₁_one t h1
      have hφ2 : φ₂ t = 1 := hφ₂_one t (by dsimp only [a₁, a₂] at *; linarith)
      simp [u_ext, ψ₁, ψ₂, hφ1, hφ2, h3]
    · push Not at h1
      have hH : H_br x t = u x t := by
        rw [hH_br_eq x hx t ⟨by dsimp only [a₁] at h1; linarith, by linarith [ht.2]⟩]
        simp [u_mid, ht.2, hu_bar_eq x hx t ⟨by dsimp only [a₁] at h1; linarith, ht.2⟩]
      have hφ2 : φ₂ t = 1 := hφ₂_one t (by dsimp only [a₂]; linarith [ht.2])
      dsimp only [u_ext, ψ₁, ψ₂]
      rw [hH, h3, zero_mul, add_zero, hφ2]; ring
  have hu_ext_ge : ∀ x ∈ closure Q, ∀ t ∈ Icc T_star (T_star + τ), u_ext x t = v_shift x t := by
    intro x hx t ht
    have h1 : ψ₁ t = 0 := hφ₁_zero t (by dsimp only [b₁]; linarith [ht.1])
    by_cases h2 : b₂ ≤ t
    · have hφ2 : φ₂ t = 0 := hφ₂_zero t h2
      dsimp only [u_ext, ψ₂, ψ₃]
      rw [h1, hφ2, hφ₁_zero t (by dsimp only [b₁]; linarith [ht.1])]; ring
    · push Not at h2
      have hH : H_br x t = v_shift x t := by
        rw [hH_br_eq x hx t ⟨by linarith [ht.1], by dsimp only [b₂] at h2; linarith⟩]
        simp [u_mid, not_lt.mpr ht.1]
      dsimp only [u_ext, ψ₂, ψ₃]
      rw [h1, zero_mul, zero_add, hH, hφ₁_zero t (by dsimp only [b₁]; linarith [ht.1])]; ring
  have hjet_eq_lt : ∀ x ∈ closure Q, ∀ t ∈ Ico 0 T_star,
      (x, u_ext x t, gradient (fun y ↦ u_ext y t) x, hessianMatrix (fun y ↦ u_ext y t) x) =
      (x, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) := by
    intro x hx t ht
    obtain ⟨hgr, hhs⟩ := grad_hess_eq_of_eqOn_closure hQ.isOpen hx
      (f₁ := fun y ↦ u_ext y t) (f₂ := fun y ↦ u y t)
      ((h_uext_cd (x, t) ⟨hx, ⟨ht.1, by linarith [ht.2]⟩⟩).of_le (by simp) |>.comp x
        (contDiffAt_id.prodMk contDiffAt_const))
      ((hu_sm x hx t ht).of_le (by simp) |>.comp x (contDiffAt_id.prodMk contDiffAt_const))
      fun y hy ↦ hu_ext_lt y hy t ht
    simp [hu_ext_lt x hx t ht, hgr, hhs]
  have hjet_eq_ge : ∀ x ∈ closure Q, ∀ t ∈ Icc T_star (T_star + τ),
      (x, u_ext x t, gradient (fun y ↦ u_ext y t) x, hessianMatrix (fun y ↦ u_ext y t) x) =
      (x, v_shift x t, gradient (fun y ↦ v_shift y t) x,
        hessianMatrix (fun y ↦ v_shift y t) x) := by
    intro x hx t ht
    obtain ⟨hgr, hhs⟩ := grad_hess_eq_of_eqOn_closure hQ.isOpen hx
      (f₁ := fun y ↦ u_ext y t) (f₂ := fun y ↦ v_shift y t)
      ((h_uext_cd (x, t) ⟨hx, ⟨by linarith [ht.1], ht.2⟩⟩).of_le (by simp) |>.comp x
        (contDiffAt_id.prodMk contDiffAt_const))
      ((hv_shift_cd x hx t ht).of_le (by simp) |>.comp x (contDiffAt_id.prodMk contDiffAt_const))
      fun y hy ↦ hu_ext_ge y hy t ht
    simp [hu_ext_ge x hx t ht, hgr, hhs]
  have hjet_mem : ∀ x ∈ closure Q, ∀ t ∈ Icc 0 (T_star + τ),
      (x, u_ext x t, gradient (fun y ↦ u_ext y t) x,
        hessianMatrix (fun y ↦ u_ext y t) x) ∈ Ω_jet := by
    intro x hx t ht
    rcases lt_or_ge t T_star with hlt | hge
    · rw [hjet_eq_lt x hx t ⟨ht.1, hlt⟩]
      exact hu_jet x hx t ⟨ht.1, hlt⟩
    · rw [hjet_eq_ge x hx t ⟨hge, ht.2⟩]
      exact hv_jet x hx (t - T_star) ⟨by linarith, by linarith [ht.2]⟩
  have hpde_gt : ∀ x ∈ Q, ∀ t ∈ Ioc T_star (T_star + τ), deriv (u_ext x) t =
      F x (u_ext x t) (gradient (fun y ↦ u_ext y t) x) (hessianMatrix (fun y ↦ u_ext y t) x) := by
    intro x hxQ t ht
    have hev_t : u_ext x =ᶠ[𝓝 t] v_shift x := by
      by_cases ht_lt : t < T_star + τ
      · filter_upwards [isOpen_Ioo.mem_nhds ⟨ht.1, ht_lt⟩] with s hs
        exact hu_ext_ge x (subset_closure hxQ) s ⟨hs.1.le, hs.2.le⟩
      · have hb2_lt : b₂ < t := by dsimp only [b₂]; linarith [not_lt.mp ht_lt]
        filter_upwards [isOpen_Ioi.mem_nhds hb2_lt] with s hs
        have hb1_le : b₁ ≤ s := by dsimp only [b₁, b₂] at *; linarith [hs.out]
        simp [u_ext, ψ₁, ψ₂, ψ₃, hφ₁_zero s hb1_le, hφ₂_zero s (le_of_lt hs)]
    obtain ⟨hgr, hhs⟩ := grad_hess_eq_of_eqOn_Q hQ.isOpen hxQ fun y hy ↦
      hu_ext_ge y (subset_closure hy) t ⟨ht.1.le, ht.2⟩
    rw [hev_t.deriv_eq, deriv_comp_sub_const,
      hu_ext_ge x (subset_closure hxQ) t ⟨ht.1.le, ht.2⟩, hgr, hhs]
    exact hv_pde x hxQ (t - T_star) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨u_ext, h_uext_cd, hjet_mem, ?_, ?_, ?_, hjet_eq_lt, hjet_eq_ge⟩
  · intro x hxQ t ht
    rcases lt_trichotomy t T_star with hlt | heq | hgt
    · have hev_t : u_ext x =ᶠ[𝓝 t] u x := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨ht.1, hlt⟩] with s hs
        exact hu_ext_lt x (subset_closure hxQ) s ⟨hs.1.le, hs.2⟩
      obtain ⟨hgr, hhs⟩ := grad_hess_eq_of_eqOn_Q hQ.isOpen hxQ fun y hy ↦
        hu_ext_lt y (subset_closure hy) t ⟨ht.1.le, hlt⟩
      rw [hev_t.deriv_eq, hu_ext_lt x (subset_closure hxQ) t ⟨ht.1.le, hlt⟩, hgr, hhs]
      exact hu_pde x hxQ t ⟨ht.1, hlt⟩
    · rw [heq]
      have hcd_T : ContDiffAt ℝ ∞ (uncurry u_ext) (x, T_star) :=
        h_uext_cd (x, T_star) ⟨subset_closure hxQ, ⟨by linarith, by linarith⟩⟩
      have hc_t : ContinuousAt (fun s : ℝ ↦ (x, s)) T_star :=
        continuousAt_const.prodMk continuousAt_id
      have hcontL : ContinuousAt (deriv (u_ext x)) T_star :=
        (contDiffAt_deriv_slice hcd_T).continuousAt.comp hc_t
      let jet_t : ℝ → Euc n × ℝ × Euc n × Mat n := fun s ↦
        (x, u_ext x s, gradient (fun y ↦ u_ext y s) x, hessianMatrix (fun y ↦ u_ext y s) x)
      have hjet_cont : ContinuousAt jet_t T_star := by
        have h5 := contDiffAt_jetTuple hcd_T
        exact (h5.fst.prodMk h5.snd.snd).continuousAt.comp hc_t
      have hF_at : ContinuousAt (fun q : Euc n × ℝ × Euc n × Mat n ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)
          (jet_t T_star) :=
        (hF_sm.contDiffAt (hΩ.mem_nhds
          (hjet_mem x (subset_closure hxQ) T_star ⟨by linarith, by linarith⟩))).continuousAt
      have hcontR : ContinuousAt (fun s ↦
          F x (u_ext x s) (gradient (fun y ↦ u_ext y s) x) (hessianMatrix (fun y ↦ u_ext y s) x))
          T_star := hF_at.comp hjet_cont
      have hcl : T_star ∈ closure (Ioo T_star (T_star + τ)) := by
        rw [closure_Ioo (by linarith : T_star ≠ T_star + τ)]; exact left_mem_Icc.mpr (by linarith)
      have hne : (𝓝[Ioo T_star (T_star + τ)] T_star).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp hcl
      exact tendsto_nhds_unique
        (hcontL.tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[Ioo T_star (T_star + τ)] T_star ≤ 𝓝 T_star))
        ((hcontR.tendsto.mono_left nhdsWithin_le_nhds).congr'
          (eventually_mem_nhdsWithin.mono fun s (hs : s ∈ Ioo T_star (T_star + τ)) ↦
            (hpde_gt x hxQ s ⟨hs.1, hs.2.le⟩).symm))
    · exact hpde_gt x hxQ t ⟨hgt, ht.2⟩
  · intro x hx
    rw [hu_ext_lt x hx 0 ⟨le_rfl, by linarith⟩, hu_init x hx]
  · intro x hx t ht
    rcases lt_or_ge t T_star with hlt | hge
    · rw [hu_ext_lt x (frontier_subset_closure hx) t ⟨ht.1, hlt⟩]
      exact hu_bc x hx t ⟨ht.1, hlt⟩
    · rw [hu_ext_ge x (frontier_subset_closure hx) t ⟨hge, ht.2⟩]
      exact hv_bc x hx (t - T_star) ⟨by linarith, by linarith [ht.2]⟩

end PastingHelpers


end TauCeti.PDE
end
