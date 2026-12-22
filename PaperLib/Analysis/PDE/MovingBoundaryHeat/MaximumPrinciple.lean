module

public import PaperLib.Analysis.PDE.MovingBoundaryHeat.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Maximum Principles for the One-Dimensional Moving-Boundary Heat Equation

Weak maximum, minimum, comparison, and uniqueness principles on the moving-boundary space-time
slab `movingHeatSlab s T = {(x, t) | t ∈ [0, T] ∧ 0 ≤ x ≤ s(t)}` for subsolutions and
supersolutions of the one-dimensional heat equation `∂ₜ u = ∂ₓ² u`, both with full Dirichlet
boundary data on `movingHeatBoundary s T` and with a Neumann boundary condition at the fixed left
wall `x = 0` paired with right-and-bottom data on `movingHeatRightBottomBoundary s T`.

## Main declarations

* Dirichlet weak extremum, comparison, and uniqueness principles:
  `MovingBoundaryHeat.le_of_movingHeat_subsolution`,
  `MovingBoundaryHeat.ge_of_movingHeat_supersolution`,
  `MovingBoundaryHeat.le_of_movingHeat_comparison`, and
  `MovingBoundaryHeat.eqOn_of_movingHeat_dirichlet`.
* Neumann weak extremum, comparison, and uniqueness principles:
  `MovingBoundaryHeat.ge_of_movingHeat_neumann_supersolution`,
  `MovingBoundaryHeat.le_of_movingHeat_neumann_subsolution`,
  `MovingBoundaryHeat.le_of_movingHeat_neumann_comparison`, and
  `MovingBoundaryHeat.eqOn_of_movingHeat_neumann`.
* Concrete non-vacuity and sharpness witnesses on `s = id`, `T = 1`:
  `MovingBoundaryHeat.movingHeat_exp_nonneg_witness` and
  `MovingBoundaryHeat.not_ge_of_movingHeat_without_neumann_sign_witness`.

## References

* Evangelos F. Magirou, Paraskevas Vassalos, Nikolaos Barakitis, *On a Boundary Updating Method
  for the Scalar Stefan Problem*, arXiv:2202.06418 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MovingBoundaryHeat

open scoped Topology

/-! ### 1. Local calculus and moving-boundary limit helpers -/

section Helpers

private theorem deriv_deriv_neg_eq (f : ℝ → ℝ) (x : ℝ) :
    deriv (deriv fun y ↦ -f y) x = -deriv (deriv f) x := by
  have h1 : (deriv fun y ↦ -f y) = fun y ↦ -deriv f y := by
    ext y
    exact deriv.fun_neg
  rw [h1]
  exact deriv.fun_neg

private theorem deriv_deriv_sub_eq {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    deriv (deriv fun y ↦ f y - g y) x = deriv (deriv f) x - deriv (deriv g) x := by
  have hfd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hgd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
    (hg.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hev : (deriv fun y ↦ f y - g y) =ᶠ[𝓝 x] fun y ↦ deriv f y - deriv g y := by
    filter_upwards [hfd, hgd] with y hyf hyg
    exact deriv_fun_sub hyf hyg
  have hdf : DifferentiableAt ℝ (deriv f) x :=
    (ContDiffAt.derivWithin hf (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdg : DifferentiableAt ℝ (deriv g) x :=
    (ContDiffAt.derivWithin hg (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [hev.deriv_eq, deriv_fun_sub hdf hdg]

private theorem deriv_deriv_add_affine_eq {f : ℝ → ℝ} {x c b : ℝ}
    (hf : ContDiffAt ℝ 2 f x) :
    deriv (deriv fun y ↦ f y + c + b * y) x = deriv (deriv f) x := by
  have hfd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hev : (deriv fun y ↦ f y + c + b * y) =ᶠ[𝓝 x] fun y ↦ deriv f y + b := by
    filter_upwards [hfd] with y hy
    have hl : HasDerivAt (fun z ↦ c + b * z) b y := by
      simpa using ((hasDerivAt_id y).const_mul b).const_add c
    have hsum : (fun z ↦ f z + c + b * z) = fun z ↦ f z + (c + b * z) := by
      ext z
      ring
    rw [hsum]
    exact (hy.hasDerivAt.add hl).deriv
  rw [hev.deriv_eq, deriv_add_const]

private theorem eventually_mem_movingHeatSlab_nhdsLE {s : ℝ → ℝ} {T t x₀ t₀ : ℝ}
    (hs_cont : ContinuousOn s (Set.Icc 0 T)) (hp₀ : (x₀, t₀) ∈ movingHeatOpen s T)
    (ht₀t : t₀ ≤ t) :
    ∀ᶠ r in 𝓝[Set.Iic t₀] t₀, (x₀, r) ∈ movingHeatSlab s t := by
  rw [mem_movingHeatOpen_iff] at hp₀
  rcases hp₀ with ⟨ht₀_pos, ht₀_T, hx₀_pos, hx₀_s⟩
  have hs_at : ContinuousAt s t₀ := hs_cont.continuousAt (Icc_mem_nhds ht₀_pos ht₀_T)
  have hsr : ∀ᶠ r in 𝓝[Set.Iic t₀] t₀, x₀ < s r :=
    nhdsWithin_le_nhds (hs_at.eventually (Ioi_mem_nhds hx₀_s))
  filter_upwards [Icc_mem_nhdsLE ht₀_pos, hsr] with r hr hxs
  exact mem_movingHeatSlab_iff.mpr ⟨hr.1, hr.2.trans ht₀t, hx₀_pos.le, hxs.le⟩

private theorem neg_le_zero_of_isMaxOn_add_affine {s : ℝ → ℝ} {T t x₀ t₀ a b : ℝ}
    {u : ℝ → ℝ → ℝ} (hs_cont : ContinuousOn s (Set.Icc 0 T))
    (hu_diff : DifferentiableAt ℝ (fun τ ↦ u x₀ τ) t₀)
    (hu_cd : ContDiffAt ℝ 2 (fun y ↦ u y t₀) x₀)
    (hp₀ : (x₀, t₀) ∈ movingHeatOpen s T) (ht₀t : t₀ ≤ t)
    (hmax : IsMaxOn (fun p : ℝ × ℝ ↦ u p.1 p.2 + a * p.2 + b * p.1)
      (movingHeatSlab s t) (x₀, t₀)) :
    -a ≤ deriv (fun τ ↦ u x₀ τ) t₀ - deriv (deriv (fun y ↦ u y t₀)) x₀ := by
  have hp₀' := mem_movingHeatOpen_iff.mp hp₀
  rcases hp₀' with ⟨ht₀_pos, _, hx₀_pos, hx₀_s⟩
  have hloc_space : IsLocalMax (fun y ↦ u y t₀ + a * t₀ + b * y) x₀ := by
    filter_upwards [Icc_mem_nhds hx₀_pos hx₀_s] with y hy
    have hymem : (y, t₀) ∈ movingHeatSlab s t :=
      mem_movingHeatSlab_iff.mpr ⟨ht₀_pos.le, ht₀t, hy.1, hy.2⟩
    exact hmax hymem
  have hcont_space : ContinuousAt (fun y ↦ u y t₀ + a * t₀ + b * y) x₀ :=
    (hu_cd.continuousAt.add continuousAt_const).add (continuousAt_const.mul continuousAt_id)
  have hxx : deriv (deriv (fun y ↦ u y t₀)) x₀ ≤ 0 := by
    have h := TauCeti.deriv_deriv_nonpos_of_isLocalMax hcont_space hloc_space
    rwa [deriv_deriv_add_affine_eq hu_cd] at h
  have hloc_time : IsLocalMaxOn (fun r ↦ u x₀ r + a * r + b * x₀) (Set.Iic t₀) t₀ := by
    filter_upwards [eventually_mem_movingHeatSlab_nhdsLE hs_cont hp₀ ht₀t] with r hr
    exact hmax hr
  have hderiv_time : HasDerivAt (fun r ↦ u x₀ r + a * r + b * x₀)
      (deriv (fun τ ↦ u x₀ τ) t₀ + a) t₀ := by
    have hlin : HasDerivAt (fun r ↦ a * r + b * x₀) a t₀ := by
      simpa using ((hasDerivAt_id t₀).const_mul a).add_const (b * x₀)
    have heq : (fun r ↦ u x₀ r + a * r + b * x₀) = fun r ↦ u x₀ r + (a * r + b * x₀) := by
      ext r
      ring
    rw [heq]
    exact hu_diff.hasDerivAt.add hlin
  have ht : 0 ≤ deriv (fun τ ↦ u x₀ τ) t₀ + a :=
    hloc_time.hasDerivWithinAt_Iic_nonneg hderiv_time.hasDerivWithinAt
  linarith

private theorem le_at_top_of_lt_curve {s : ℝ → ℝ} {T x m : ℝ} {u : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hs_cont : ContinuousOn s (Set.Icc 0 T))
    (hu_cont : ContinuousOn (Function.uncurry u) (movingHeatSlab s T))
    (hx0 : 0 ≤ x) (hxT : x < s T)
    (hbelow : ∀ ⦃τ⦄, τ ∈ Set.Ico 0 T → (x, τ) ∈ movingHeatSlab s T → u x τ ≤ m) :
    u x T ≤ m := by
  have hne : (𝓝[Set.Ico 0 T] T).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.mp ?_
    rw [closure_Ico hT.ne]
    exact ⟨hT.le, le_rfl⟩
  have hs_cw : ContinuousWithinAt s (Set.Ico 0 T) T :=
    (hs_cont T ⟨hT.le, le_rfl⟩).mono Set.Ico_subset_Icc_self
  have hmem : ∀ᶠ τ in 𝓝[Set.Ico 0 T] T, (x, τ) ∈ movingHeatSlab s T := by
    filter_upwards [self_mem_nhdsWithin, hs_cw.eventually (Ioi_mem_nhds hxT)] with τ hτ hxs
    exact mem_movingHeatSlab_iff.mpr ⟨hτ.1, hτ.2.le, hx0, hxs.le⟩
  have hle : ∀ᶠ τ in 𝓝[Set.Ico 0 T] T, u x τ ≤ m := by
    filter_upwards [self_mem_nhdsWithin, hmem] with τ hτ hslab
    exact hbelow hτ hslab
  have hxT_mem : (x, T) ∈ movingHeatSlab s T :=
    mem_movingHeatSlab_iff.mpr ⟨hT.le, le_rfl, hx0, hxT.le⟩
  have htend_pair :
      Filter.Tendsto (fun τ ↦ (x, τ)) (𝓝[Set.Ico 0 T] T) (𝓝[movingHeatSlab s T] (x, T)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_const.prodMk continuous_id).continuousAt.mono_left nhdsWithin_le_nhds, hmem⟩
  have htend : Filter.Tendsto (fun τ ↦ u x τ) (𝓝[Set.Ico 0 T] T) (𝓝 (u x T)) :=
    (hu_cont (x, T) hxT_mem).tendsto.comp htend_pair
  exact le_of_tendsto htend hle

end Helpers

/-! ### 2. Dirichlet weak maximum, minimum, comparison, and uniqueness principles -/

section Dirichlet

/-- **Weak maximum principle on a moving-boundary slab.** If `u` is continuous on
`movingHeatSlab s T`, differentiable in time and `C²` in space on `movingHeatOpen s T`, and is a
subsolution of the heat equation (`∂ₜ u ≤ ∂ₓ² u`) there, then any upper bound `m` satisfied on
the parabolic boundary `movingHeatBoundary s T` holds throughout `movingHeatSlab s T`. -/
theorem le_of_movingHeat_subsolution {s : ℝ → ℝ} {T m : ℝ} {u : ℝ → ℝ → ℝ}
    (hs_cont : ContinuousOn s (Set.Icc 0 T))
    (hu_cont : ContinuousOn (Function.uncurry u) (movingHeatSlab s T))
    (hu_diff : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T → DifferentiableAt ℝ (fun τ ↦ u x τ) t)
    (hu_cd : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T → ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hsub : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T →
      deriv (fun τ ↦ u x τ) t ≤ deriv (fun y ↦ deriv (fun z ↦ u z t) y) x)
    (hbdry : ∀ ⦃x t⦄, (x, t) ∈ movingHeatBoundary s T → u x t ≤ m) :
    ∀ ⦃x t⦄, (x, t) ∈ movingHeatSlab s T → u x t ≤ m := by
  have hlt : ∀ ⦃x t⦄, (x, t) ∈ movingHeatSlab s T → t < T → u x t ≤ m := by
    intro x t hp htT
    rcases (mem_movingHeatSlab_iff.mp hp).1.eq_or_lt with h0 | ht_pos
    · exact hbdry (mem_movingHeatBoundary_iff.mpr
        ⟨(mem_movingHeatSlab_iff.mp hp).1, (mem_movingHeatSlab_iff.mp hp).2.1,
          (mem_movingHeatSlab_iff.mp hp).2.2.1, (mem_movingHeatSlab_iff.mp hp).2.2.2,
          Or.inl h0.symm⟩)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := ε / t
    have hδ_pos : 0 < δ := div_pos hε ht_pos
    have hslab_sub : movingHeatSlab s t ⊆ movingHeatSlab s T :=
      movingHeatSlab_mono_time htT.le
    have hs_t : ContinuousOn s (Set.Icc 0 t) :=
      hs_cont.mono (Set.Icc_subset_Icc_right htT.le)
    have hw_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2 + (-δ) * p.2 + 0 * p.1)
        (movingHeatSlab s t) := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ Function.uncurry u p + (-δ) * p.2 + 0 * p.1)
          (movingHeatSlab s t) :=
        ((hu_cont.mono hslab_sub).add (continuousOn_const.mul continuousOn_snd)).add
          (continuousOn_const.mul continuousOn_fst)
      simpa [Function.uncurry] using h1
    have hxt_slab : (x, t) ∈ movingHeatSlab s t :=
      mem_movingHeatSlab_iff.mpr ⟨ht_pos.le, le_rfl,
        (mem_movingHeatSlab_iff.mp hp).2.2.1, (mem_movingHeatSlab_iff.mp hp).2.2.2⟩
    obtain ⟨⟨x₀, t₀⟩, hp₀_slab, hmax⟩ :=
      (isCompact_movingHeatSlab hs_t).exists_isMaxOn ⟨(x, t), hxt_slab⟩ hw_cont
    have hp₀_T : (x₀, t₀) ∈ movingHeatSlab s T := hslab_sub hp₀_slab
    have ht₀_T : t₀ < T := (mem_movingHeatSlab_iff.mp hp₀_slab).2.1.trans_lt htT
    rcases mem_movingHeatOpen_or_boundary_of_mem_movingHeatSlab hp₀_T ht₀_T with
        hp₀_open | hp₀_bdry
    · exfalso
      have hneg := neg_le_zero_of_isMaxOn_add_affine hs_cont (hu_diff hp₀_open)
        (hu_cd hp₀_open) hp₀_open (mem_movingHeatSlab_iff.mp hp₀_slab).2.1 hmax
      have hsub₀ := hsub hp₀_open
      linarith
    · have hw_le : u x t + (-δ) * t + 0 * x ≤ u x₀ t₀ + (-δ) * t₀ + 0 * x₀ :=
        hmax hxt_slab
      have ht₀_nonneg : 0 ≤ t₀ := (mem_movingHeatSlab_iff.mp hp₀_slab).1
      have hδt : δ * t = ε := div_mul_cancel₀ ε ht_pos.ne'
      have hu₀ : u x₀ t₀ ≤ m := hbdry hp₀_bdry
      nlinarith
  intro x t hp
  rcases (mem_movingHeatSlab_iff.mp hp).2.1.lt_or_eq with ht_lt | rfl
  · exact hlt hp ht_lt
  rcases (mem_movingHeatSlab_iff.mp hp).1.eq_or_lt with h0 | hT_pos
  · exact hbdry (mem_movingHeatBoundary_iff.mpr
      ⟨(mem_movingHeatSlab_iff.mp hp).1, (mem_movingHeatSlab_iff.mp hp).2.1,
        (mem_movingHeatSlab_iff.mp hp).2.2.1, (mem_movingHeatSlab_iff.mp hp).2.2.2,
        Or.inl h0.symm⟩)
  rcases (mem_movingHeatSlab_iff.mp hp).2.2.1.eq_or_lt with hx0 | hx_pos
  · exact hbdry (mem_movingHeatBoundary_iff.mpr
      ⟨(mem_movingHeatSlab_iff.mp hp).1, (mem_movingHeatSlab_iff.mp hp).2.1,
        (mem_movingHeatSlab_iff.mp hp).2.2.1, (mem_movingHeatSlab_iff.mp hp).2.2.2,
        Or.inr (Or.inl hx0.symm)⟩)
  rcases (mem_movingHeatSlab_iff.mp hp).2.2.2.eq_or_lt with hxs | hx_lt
  · exact hbdry (mem_movingHeatBoundary_iff.mpr
      ⟨(mem_movingHeatSlab_iff.mp hp).1, (mem_movingHeatSlab_iff.mp hp).2.1,
        (mem_movingHeatSlab_iff.mp hp).2.2.1, (mem_movingHeatSlab_iff.mp hp).2.2.2,
        Or.inr (Or.inr hxs)⟩)
  exact le_at_top_of_lt_curve hT_pos hs_cont hu_cont hx_pos.le hx_lt fun τ hτ hslab ↦
    hlt hslab hτ.2

/-- **Weak minimum principle on a moving-boundary slab.** Dual of
`le_of_movingHeat_subsolution` for supersolutions (`∂ₓ² u ≤ ∂ₜ u`): any lower bound `m`
satisfied on `movingHeatBoundary s T` holds throughout `movingHeatSlab s T`. -/
theorem ge_of_movingHeat_supersolution {s : ℝ → ℝ} {T m : ℝ} {u : ℝ → ℝ → ℝ}
    (hs_cont : ContinuousOn s (Set.Icc 0 T))
    (hu_cont : ContinuousOn (Function.uncurry u) (movingHeatSlab s T))
    (hu_diff : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T → DifferentiableAt ℝ (fun τ ↦ u x τ) t)
    (hu_cd : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T → ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hsuper : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T →
      deriv (fun y ↦ deriv (fun z ↦ u z t) y) x ≤ deriv (fun τ ↦ u x τ) t)
    (hbdry : ∀ ⦃x t⦄, (x, t) ∈ movingHeatBoundary s T → m ≤ u x t) :
    ∀ ⦃x t⦄, (x, t) ∈ movingHeatSlab s T → m ≤ u x t := by
  intro x t hp
  have h := le_of_movingHeat_subsolution (u := fun y τ ↦ -u y τ) (m := -m) hs_cont
    hu_cont.neg (fun y τ hq ↦ (hu_diff hq).neg) (fun y τ hq ↦ (hu_cd hq).neg)
    (fun y τ hq ↦ by
      rw [deriv.fun_neg, show (fun z ↦ deriv (fun w ↦ -u w τ) z) =
        deriv (fun w ↦ -u w τ) from rfl, deriv_deriv_neg_eq]
      exact neg_le_neg (hsuper hq))
    (fun y τ hq ↦ neg_le_neg (hbdry hq)) hp
  exact neg_le_neg_iff.mp h

/-- **Dirichlet comparison principle on a moving-boundary slab.** If
`∂ₜ u₁ - ∂ₓ² u₁ ≤ ∂ₜ u₂ - ∂ₓ² u₂` on `movingHeatOpen s T` and `u₁ ≤ u₂` on
`movingHeatBoundary s T`, then `u₁ ≤ u₂` throughout `movingHeatSlab s T`. -/
theorem le_of_movingHeat_comparison {s : ℝ → ℝ} {T : ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hs_cont : ContinuousOn s (Set.Icc 0 T))
    (hu₁_cont : ContinuousOn (Function.uncurry u₁) (movingHeatSlab s T))
    (hu₂_cont : ContinuousOn (Function.uncurry u₂) (movingHeatSlab s T))
    (hu₁_diff : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T → DifferentiableAt ℝ (fun τ ↦ u₁ x τ) t)
    (hu₂_diff : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T → DifferentiableAt ℝ (fun τ ↦ u₂ x τ) t)
    (hu₁_cd : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T → ContDiffAt ℝ 2 (fun y ↦ u₁ y t) x)
    (hu₂_cd : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T → ContDiffAt ℝ 2 (fun y ↦ u₂ y t) x)
    (hcomp : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T →
      deriv (fun τ ↦ u₁ x τ) t - deriv (fun y ↦ deriv (fun z ↦ u₁ z t) y) x ≤
        deriv (fun τ ↦ u₂ x τ) t - deriv (fun y ↦ deriv (fun z ↦ u₂ z t) y) x)
    (hbdry : ∀ ⦃x t⦄, (x, t) ∈ movingHeatBoundary s T → u₁ x t ≤ u₂ x t) :
    ∀ ⦃x t⦄, (x, t) ∈ movingHeatSlab s T → u₁ x t ≤ u₂ x t := by
  intro x t hp
  have h := le_of_movingHeat_subsolution (u := fun y τ ↦ u₁ y τ - u₂ y τ) (m := 0) hs_cont
    (hu₁_cont.sub hu₂_cont) (fun y τ hq ↦ (hu₁_diff hq).sub (hu₂_diff hq))
    (fun y τ hq ↦ (hu₁_cd hq).sub (hu₂_cd hq))
    (fun y τ hq ↦ by
      rw [deriv_fun_sub (hu₁_diff hq) (hu₂_diff hq),
        show (fun z ↦ deriv (fun w ↦ u₁ w τ - u₂ w τ) z) =
          deriv (fun w ↦ u₁ w τ - u₂ w τ) from rfl,
        deriv_deriv_sub_eq (hu₁_cd hq) (hu₂_cd hq)]
      linarith [hcomp hq])
    (fun y τ hq ↦ sub_nonpos.mpr (hbdry hq)) hp
  exact sub_nonpos.mp h

/-- **Dirichlet uniqueness on a moving-boundary slab.** Two functions with equal heat-operator
values `∂ₜ u - ∂ₓ² u` on `movingHeatOpen s T` and equal values on `movingHeatBoundary s T`
agree on all of `movingHeatSlab s T`. -/
theorem eqOn_of_movingHeat_dirichlet {s : ℝ → ℝ} {T : ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hs_cont : ContinuousOn s (Set.Icc 0 T))
    (hu₁_cont : ContinuousOn (Function.uncurry u₁) (movingHeatSlab s T))
    (hu₂_cont : ContinuousOn (Function.uncurry u₂) (movingHeatSlab s T))
    (hu₁_diff : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T → DifferentiableAt ℝ (fun τ ↦ u₁ x τ) t)
    (hu₂_diff : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T → DifferentiableAt ℝ (fun τ ↦ u₂ x τ) t)
    (hu₁_cd : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T → ContDiffAt ℝ 2 (fun y ↦ u₁ y t) x)
    (hu₂_cd : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T → ContDiffAt ℝ 2 (fun y ↦ u₂ y t) x)
    (heq : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T →
      deriv (fun τ ↦ u₁ x τ) t - deriv (fun y ↦ deriv (fun z ↦ u₁ z t) y) x =
        deriv (fun τ ↦ u₂ x τ) t - deriv (fun y ↦ deriv (fun z ↦ u₂ z t) y) x)
    (hbdry : Set.EqOn (Function.uncurry u₁) (Function.uncurry u₂) (movingHeatBoundary s T)) :
    Set.EqOn (Function.uncurry u₁) (Function.uncurry u₂) (movingHeatSlab s T) := by
  rintro ⟨x, t⟩ hp
  refine le_antisymm ?_ ?_
  · exact le_of_movingHeat_comparison hs_cont hu₁_cont hu₂_cont hu₁_diff hu₂_diff hu₁_cd hu₂_cd
      (fun _ _ hq ↦ (heq hq).le) (fun _ _ hq ↦ (hbdry hq).le) hp
  · exact le_of_movingHeat_comparison hs_cont hu₂_cont hu₁_cont hu₂_diff hu₁_diff hu₂_cd hu₁_cd
      (fun _ _ hq ↦ (heq hq).ge) (fun _ _ hq ↦ (hbdry hq).ge) hp

end Dirichlet

/-! ### 3. Neumann weak minimum, maximum, comparison, and uniqueness principles -/

section Neumann

/-- **Neumann weak minimum principle on a moving-boundary slab.** If `u` is continuous on
`movingHeatSlab s T`, a supersolution (`∂ₓ² u ≤ ∂ₜ u`) on `movingHeatOpen s T`, satisfies the
sign condition `∂ₓ⁺ u(0, t) ≤ 0` for all `t ∈ (0, T)` with `0 < s(t)`, and satisfies `m ≤ u` on
the right-and-bottom boundary `movingHeatRightBottomBoundary s T`, then `m ≤ u` throughout
`movingHeatSlab s T`. -/
theorem ge_of_movingHeat_neumann_supersolution {s : ℝ → ℝ} {T m : ℝ} {u : ℝ → ℝ → ℝ}
    (hs_cont : ContinuousOn s (Set.Icc 0 T))
    (hu_cont : ContinuousOn (Function.uncurry u) (movingHeatSlab s T))
    (hu_diff : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T → DifferentiableAt ℝ (fun τ ↦ u x τ) t)
    (hu_cd : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T → ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hsuper : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T →
      deriv (fun y ↦ deriv (fun z ↦ u z t) y) x ≤ deriv (fun τ ↦ u x τ) t)
    (hneum : ∀ ⦃t⦄, t ∈ Set.Ioo 0 T → 0 < s t →
      ∃ ux₀, HasDerivWithinAt (fun x ↦ u x t) ux₀ (Set.Icc 0 (s t)) 0 ∧ ux₀ ≤ 0)
    (hbdry : ∀ ⦃x t⦄, (x, t) ∈ movingHeatRightBottomBoundary s T → m ≤ u x t) :
    ∀ ⦃x t⦄, (x, t) ∈ movingHeatSlab s T → m ≤ u x t := by
  have hlt : ∀ ⦃x t⦄, (x, t) ∈ movingHeatSlab s T → t < T → m ≤ u x t := by
    intro x t hp htT
    rcases (mem_movingHeatSlab_iff.mp hp).1.eq_or_lt with h0 | ht_pos
    · exact hbdry (mem_movingHeatRightBottomBoundary_iff.mpr
        ⟨(mem_movingHeatSlab_iff.mp hp).1, (mem_movingHeatSlab_iff.mp hp).2.1,
          (mem_movingHeatSlab_iff.mp hp).2.2.1, (mem_movingHeatSlab_iff.mp hp).2.2.2,
          Or.inl h0.symm⟩)
    obtain ⟨t_max, _, ht_max⟩ :=
      isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (ht_pos.le.trans htT.le)) hs_cont
    let C : ℝ := t + max (s t_max) 0 + 1
    have hC_pos : 0 < C := by
      have hmax0 : 0 ≤ max (s t_max) 0 := le_max_right _ _
      linarith
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    suffices h : m - ε ≤ u x t by linarith
    let δ : ℝ := ε / C
    have hδ_pos : 0 < δ := div_pos hε hC_pos
    have hslab_sub : movingHeatSlab s t ⊆ movingHeatSlab s T :=
      movingHeatSlab_mono_time htT.le
    have hs_t : ContinuousOn s (Set.Icc 0 t) :=
      hs_cont.mono (Set.Icc_subset_Icc_right htT.le)
    have hw_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2 + δ * (p.2 - p.1))
        (movingHeatSlab s t) := by
      have h1 : ContinuousOn
          (fun p : ℝ × ℝ ↦ Function.uncurry u p + δ * (p.2 - p.1))
          (movingHeatSlab s t) :=
        (hu_cont.mono hslab_sub).add
          (continuousOn_const.mul (continuousOn_snd.sub continuousOn_fst))
      simpa [Function.uncurry] using h1
    have hxt_slab : (x, t) ∈ movingHeatSlab s t :=
      mem_movingHeatSlab_iff.mpr ⟨ht_pos.le, le_rfl,
        (mem_movingHeatSlab_iff.mp hp).2.2.1, (mem_movingHeatSlab_iff.mp hp).2.2.2⟩
    obtain ⟨⟨x₀, t₀⟩, hp₀_slab, hmin⟩ :=
      (isCompact_movingHeatSlab hs_t).exists_isMinOn ⟨(x, t), hxt_slab⟩ hw_cont
    have hp₀_T : (x₀, t₀) ∈ movingHeatSlab s T := hslab_sub hp₀_slab
    have ht₀_T : t₀ < T := (mem_movingHeatSlab_iff.mp hp₀_slab).2.1.trans_lt htT
    have hm_le : m ≤ u x₀ t₀ := by
      rcases mem_movingHeatOpen_or_boundary_of_mem_movingHeatSlab hp₀_T ht₀_T with
          hp₀_open | hp₀_bdry
      · exfalso
        have hmax : IsMaxOn (fun p : ℝ × ℝ ↦ (-u p.1 p.2) + (-δ) * p.2 + δ * p.1)
            (movingHeatSlab s t) (x₀, t₀) := isMaxOn_iff.mpr fun p hpmem ↦ by
          have hle := isMinOn_iff.mp hmin p hpmem
          linarith
        have hneg := neg_le_zero_of_isMaxOn_add_affine (u := fun y τ ↦ -u y τ) hs_cont
          (hu_diff hp₀_open).neg (hu_cd hp₀_open).neg hp₀_open
          (mem_movingHeatSlab_iff.mp hp₀_slab).2.1 hmax
        rw [deriv.fun_neg, deriv_deriv_neg_eq] at hneg
        linarith [hsuper hp₀_open]
      · have hp₀_s := mem_movingHeatSlab_iff.mp hp₀_T
        have hrbb : t₀ = 0 ∨ x₀ = s t₀ → m ≤ u x₀ t₀ := fun h ↦
          hbdry (mem_movingHeatRightBottomBoundary_iff.mpr
            ⟨hp₀_s.1, hp₀_s.2.1, hp₀_s.2.2.1, hp₀_s.2.2.2, h⟩)
        rcases (mem_movingHeatBoundary_iff.mp hp₀_bdry).2.2.2.2 with h0 | hx0 | hxs
        · exact hrbb (Or.inl h0)
        · by_cases ht₀_0 : t₀ = 0
          · exact hrbb (Or.inl ht₀_0)
          · by_cases hxs₀ : x₀ = s t₀
            · exact hrbb (Or.inr hxs₀)
            · exfalso
              have ht₀_Ioo : t₀ ∈ Set.Ioo 0 T :=
                ⟨lt_of_le_of_ne hp₀_s.1 (Ne.symm ht₀_0), ht₀_T⟩
              have hs_pos : 0 < s t₀ := by
                have h0s : 0 ≤ s t₀ := hx0 ▸ hp₀_s.2.2.2
                exact lt_of_le_of_ne h0s (fun h ↦ hxs₀ (hx0.trans h))
              obtain ⟨ux₀, hux₀, hux₀_le⟩ := hneum ht₀_Ioo hs_pos
              have hderiv_lin : HasDerivAt (fun y : ℝ ↦ δ * (t₀ - y)) (-δ) 0 := by
                have hsub_y : HasDerivAt (fun y : ℝ ↦ t₀ - y) (-1) 0 := by
                  simpa using (hasDerivAt_id (0 : ℝ)).const_sub t₀
                simpa using hsub_y.const_mul δ
              have hderiv_w : HasDerivWithinAt (fun y ↦ u y t₀ + δ * (t₀ - y))
                  (ux₀ + (-δ)) (Set.Icc 0 (s t₀)) 0 := by
                have hux₀' : HasDerivWithinAt (fun y ↦ u y t₀) ux₀ (Set.Icc 0 (s t₀)) 0 := hux₀
                exact hux₀'.add hderiv_lin.hasDerivWithinAt
              have hmin_x : ∀ y ∈ Set.Icc 0 (s t₀),
                  u 0 t₀ + δ * (t₀ - 0) ≤ u y t₀ + δ * (t₀ - y) := by
                intro y hy
                have hy_slab : (y, t₀) ∈ movingHeatSlab s t :=
                  mem_movingHeatSlab_iff.mpr
                    ⟨(mem_movingHeatSlab_iff.mp hp₀_slab).1,
                      (mem_movingHeatSlab_iff.mp hp₀_slab).2.1, hy.1, hy.2⟩
                have hmin_y := isMinOn_iff.mp hmin (y, t₀) hy_slab
                rwa [hx0] at hmin_y
              have hnonneg :=
                hasDerivWithinAt_zero_nonneg_of_le_on_Icc hs_pos hmin_x hderiv_w
              linarith
        · exact hrbb (Or.inr hxs)
    have hmin_xt : u x₀ t₀ + δ * (t₀ - x₀) ≤ u x t + δ * (t - x) :=
      isMinOn_iff.mp hmin (x, t) hxt_slab
    have hp₀_s := mem_movingHeatSlab_iff.mp hp₀_T
    have hxp_s := mem_movingHeatSlab_iff.mp hp
    have hx₀_le_max : x₀ ≤ max (s t_max) 0 :=
      hp₀_s.2.2.2.trans ((ht_max ⟨hp₀_s.1, hp₀_s.2.1⟩).trans (le_max_left _ _))
    have hdiff_le : (t - x) - (t₀ - x₀) ≤ C := by
      have hx_nonneg : 0 ≤ x := hxp_s.2.2.1
      have ht₀_nonneg : 0 ≤ t₀ := hp₀_s.1
      dsimp only [C]
      linarith
    have hδC : δ * C = ε := div_mul_cancel₀ ε hC_pos.ne'
    have hmul_le : δ * ((t - x) - (t₀ - x₀)) ≤ ε := by
      calc δ * ((t - x) - (t₀ - x₀)) ≤ δ * C :=
            mul_le_mul_of_nonneg_left hdiff_le hδ_pos.le
        _ = ε := hδC
    linarith
  intro x t hp
  rcases (mem_movingHeatSlab_iff.mp hp).2.1.lt_or_eq with ht_lt | rfl
  · exact hlt hp ht_lt
  rcases (mem_movingHeatSlab_iff.mp hp).1.eq_or_lt with h0 | hT_pos
  · exact hbdry (mem_movingHeatRightBottomBoundary_iff.mpr
      ⟨(mem_movingHeatSlab_iff.mp hp).1, (mem_movingHeatSlab_iff.mp hp).2.1,
        (mem_movingHeatSlab_iff.mp hp).2.2.1, (mem_movingHeatSlab_iff.mp hp).2.2.2,
        Or.inl h0.symm⟩)
  rcases (mem_movingHeatSlab_iff.mp hp).2.2.2.eq_or_lt with hxs | hx_lt
  · exact hbdry (mem_movingHeatRightBottomBoundary_iff.mpr
      ⟨(mem_movingHeatSlab_iff.mp hp).1, (mem_movingHeatSlab_iff.mp hp).2.1,
        (mem_movingHeatSlab_iff.mp hp).2.2.1, (mem_movingHeatSlab_iff.mp hp).2.2.2,
        Or.inr hxs⟩)
  have hneg := le_at_top_of_lt_curve (u := fun y τ ↦ -u y τ) (m := -m) hT_pos hs_cont
    hu_cont.neg (mem_movingHeatSlab_iff.mp hp).2.2.1 hx_lt
    fun τ hτ hslab ↦ neg_le_neg (hlt hslab hτ.2)
  exact neg_le_neg_iff.mp hneg

/-- **Neumann weak maximum principle on a moving-boundary slab.** Dual of
`ge_of_movingHeat_neumann_supersolution` for subsolutions (`∂ₜ u ≤ ∂ₓ² u`): if `0 ≤ ∂ₓ⁺ u(0, t)`
for all `t ∈ (0, T)` with `0 < s(t)` and `u ≤ m` on `movingHeatRightBottomBoundary s T`, then
`u ≤ m` throughout `movingHeatSlab s T`. -/
theorem le_of_movingHeat_neumann_subsolution {s : ℝ → ℝ} {T m : ℝ} {u : ℝ → ℝ → ℝ}
    (hs_cont : ContinuousOn s (Set.Icc 0 T))
    (hu_cont : ContinuousOn (Function.uncurry u) (movingHeatSlab s T))
    (hu_diff : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T → DifferentiableAt ℝ (fun τ ↦ u x τ) t)
    (hu_cd : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T → ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hsub : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T →
      deriv (fun τ ↦ u x τ) t ≤ deriv (fun y ↦ deriv (fun z ↦ u z t) y) x)
    (hneum : ∀ ⦃t⦄, t ∈ Set.Ioo 0 T → 0 < s t →
      ∃ ux₀, HasDerivWithinAt (fun x ↦ u x t) ux₀ (Set.Icc 0 (s t)) 0 ∧ 0 ≤ ux₀)
    (hbdry : ∀ ⦃x t⦄, (x, t) ∈ movingHeatRightBottomBoundary s T → u x t ≤ m) :
    ∀ ⦃x t⦄, (x, t) ∈ movingHeatSlab s T → u x t ≤ m := by
  intro x t hp
  have h := ge_of_movingHeat_neumann_supersolution (u := fun y τ ↦ -u y τ) (m := -m) hs_cont
    hu_cont.neg (fun y τ hq ↦ (hu_diff hq).neg) (fun y τ hq ↦ (hu_cd hq).neg)
    (fun y τ hq ↦ by
      rw [deriv.fun_neg, show (fun z ↦ deriv (fun w ↦ -u w τ) z) =
        deriv (fun w ↦ -u w τ) from rfl, deriv_deriv_neg_eq]
      exact neg_le_neg (hsub hq))
    (fun τ hτ hsτ ↦ by
      obtain ⟨ux₀, hux₀, hux₀_ge⟩ := hneum hτ hsτ
      exact ⟨-ux₀, hux₀.neg, neg_nonpos.mpr hux₀_ge⟩)
    (fun y τ hq ↦ neg_le_neg (hbdry hq)) hp
  exact neg_le_neg_iff.mp h

/-- **Neumann comparison principle on a moving-boundary slab.** If
`∂ₜ u₁ - ∂ₓ² u₁ ≤ ∂ₜ u₂ - ∂ₓ² u₂` on `movingHeatOpen s T`, `∂ₓ⁺ u₂(0, t) ≤ ∂ₓ⁺ u₁(0, t)`
(equivalently, inward flux `-∂ₓ⁺ u₁(0, t) ≤ -∂ₓ⁺ u₂(0, t)`) for `t ∈ (0, T)` with `0 < s(t)`, and
`u₁ ≤ u₂` on `movingHeatRightBottomBoundary s T`, then `u₁ ≤ u₂` throughout
`movingHeatSlab s T`. -/
theorem le_of_movingHeat_neumann_comparison {s : ℝ → ℝ} {T : ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hs_cont : ContinuousOn s (Set.Icc 0 T))
    (hu₁_cont : ContinuousOn (Function.uncurry u₁) (movingHeatSlab s T))
    (hu₂_cont : ContinuousOn (Function.uncurry u₂) (movingHeatSlab s T))
    (hu₁_diff : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T → DifferentiableAt ℝ (fun τ ↦ u₁ x τ) t)
    (hu₂_diff : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T → DifferentiableAt ℝ (fun τ ↦ u₂ x τ) t)
    (hu₁_cd : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T → ContDiffAt ℝ 2 (fun y ↦ u₁ y t) x)
    (hu₂_cd : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T → ContDiffAt ℝ 2 (fun y ↦ u₂ y t) x)
    (hcomp : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T →
      deriv (fun τ ↦ u₁ x τ) t - deriv (fun y ↦ deriv (fun z ↦ u₁ z t) y) x ≤
        deriv (fun τ ↦ u₂ x τ) t - deriv (fun y ↦ deriv (fun z ↦ u₂ z t) y) x)
    (hneum : ∀ ⦃t⦄, t ∈ Set.Ioo 0 T → 0 < s t →
      ∃ ux₁ ux₂, HasDerivWithinAt (fun x ↦ u₁ x t) ux₁ (Set.Icc 0 (s t)) 0 ∧
        HasDerivWithinAt (fun x ↦ u₂ x t) ux₂ (Set.Icc 0 (s t)) 0 ∧ ux₂ ≤ ux₁)
    (hbdry : ∀ ⦃x t⦄, (x, t) ∈ movingHeatRightBottomBoundary s T → u₁ x t ≤ u₂ x t) :
    ∀ ⦃x t⦄, (x, t) ∈ movingHeatSlab s T → u₁ x t ≤ u₂ x t := by
  intro x t hp
  have h := ge_of_movingHeat_neumann_supersolution (u := fun y τ ↦ u₂ y τ - u₁ y τ) (m := 0)
    hs_cont (hu₂_cont.sub hu₁_cont) (fun y τ hq ↦ (hu₂_diff hq).sub (hu₁_diff hq))
    (fun y τ hq ↦ (hu₂_cd hq).sub (hu₁_cd hq))
    (fun y τ hq ↦ by
      rw [deriv_fun_sub (hu₂_diff hq) (hu₁_diff hq),
        show (fun z ↦ deriv (fun w ↦ u₂ w τ - u₁ w τ) z) =
          deriv (fun w ↦ u₂ w τ - u₁ w τ) from rfl,
        deriv_deriv_sub_eq (hu₂_cd hq) (hu₁_cd hq)]
      linarith [hcomp hq])
    (fun τ hτ hsτ ↦ by
      obtain ⟨ux₁, ux₂, h₁, h₂, hle⟩ := hneum hτ hsτ
      exact ⟨ux₂ - ux₁, h₂.sub h₁, sub_nonpos.mpr hle⟩)
    (fun y τ hq ↦ sub_nonneg.mpr (hbdry hq)) hp
  exact sub_nonneg.mp h

/-- **Neumann uniqueness on a moving-boundary slab.** Two functions with equal heat-operator
values `∂ₜ u - ∂ₓ² u` on `movingHeatOpen s T`, equal right spatial derivatives at `x = 0` for
`t ∈ (0, T)` with `0 < s(t)`, and equal values on `movingHeatRightBottomBoundary s T` agree on
all of `movingHeatSlab s T`. -/
theorem eqOn_of_movingHeat_neumann {s : ℝ → ℝ} {T : ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hs_cont : ContinuousOn s (Set.Icc 0 T))
    (hu₁_cont : ContinuousOn (Function.uncurry u₁) (movingHeatSlab s T))
    (hu₂_cont : ContinuousOn (Function.uncurry u₂) (movingHeatSlab s T))
    (hu₁_diff : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T → DifferentiableAt ℝ (fun τ ↦ u₁ x τ) t)
    (hu₂_diff : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T → DifferentiableAt ℝ (fun τ ↦ u₂ x τ) t)
    (hu₁_cd : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T → ContDiffAt ℝ 2 (fun y ↦ u₁ y t) x)
    (hu₂_cd : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T → ContDiffAt ℝ 2 (fun y ↦ u₂ y t) x)
    (heq : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T →
      deriv (fun τ ↦ u₁ x τ) t - deriv (fun y ↦ deriv (fun z ↦ u₁ z t) y) x =
        deriv (fun τ ↦ u₂ x τ) t - deriv (fun y ↦ deriv (fun z ↦ u₂ z t) y) x)
    (hneum : ∀ ⦃t⦄, t ∈ Set.Ioo 0 T → 0 < s t →
      ∃ ux₀, HasDerivWithinAt (fun x ↦ u₁ x t) ux₀ (Set.Icc 0 (s t)) 0 ∧
        HasDerivWithinAt (fun x ↦ u₂ x t) ux₀ (Set.Icc 0 (s t)) 0)
    (hbdry : Set.EqOn (Function.uncurry u₁) (Function.uncurry u₂)
      (movingHeatRightBottomBoundary s T)) :
    Set.EqOn (Function.uncurry u₁) (Function.uncurry u₂) (movingHeatSlab s T) := by
  rintro ⟨x, t⟩ hp
  refine le_antisymm ?_ ?_
  · exact le_of_movingHeat_neumann_comparison hs_cont hu₁_cont hu₂_cont hu₁_diff hu₂_diff
      hu₁_cd hu₂_cd (fun _ _ hq ↦ (heq hq).le)
      (fun τ hτ hsτ ↦ by
        obtain ⟨ux₀, h₁, h₂⟩ := hneum hτ hsτ
        exact ⟨ux₀, ux₀, h₁, h₂, le_rfl⟩)
      (fun _ _ hq ↦ (hbdry hq).le) hp
  · exact le_of_movingHeat_neumann_comparison hs_cont hu₂_cont hu₁_cont hu₂_diff hu₁_diff
      hu₂_cd hu₁_cd (fun _ _ hq ↦ (heq hq).ge)
      (fun τ hτ hsτ ↦ by
        obtain ⟨ux₀, h₁, h₂⟩ := hneum hτ hsτ
        exact ⟨ux₀, ux₀, h₂, h₁, le_rfl⟩)
      (fun _ _ hq ↦ (hbdry hq).ge) hp

end Neumann

/-! ### 4. Concrete non-vacuity and Neumann-sign sharpness witnesses -/

section Witnesses

private theorem exp_sub_one_heat_props :
    let u : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (t - x) - 1
    ContinuousOn (Function.uncurry u) (movingHeatSlab id 1) ∧
      (∀ x t, DifferentiableAt ℝ (fun τ ↦ u x τ) t ∧
        ContDiffAt ℝ 2 (fun y ↦ u y t) x ∧
        deriv (deriv (fun y ↦ u y t)) x = deriv (fun τ ↦ u x τ) t) ∧
      (∀ t, HasDerivWithinAt (fun x ↦ u x t) (-Real.exp t) (Set.Icc 0 (id t)) 0) ∧
      (∀ ⦃x t⦄, (x, t) ∈ movingHeatRightBottomBoundary id 1 → u x t = 0) := by
  intro u
  have hcont : ContinuousOn (Function.uncurry u) (movingHeatSlab id 1) := by
    have huc : Continuous (Function.uncurry u) := by
      have heq : Function.uncurry u = fun p : ℝ × ℝ ↦ Real.exp (p.2 - p.1) - 1 := rfl
      rw [heq]
      fun_prop
    exact huc.continuousOn
  have hreg : ∀ x t, DifferentiableAt ℝ (fun τ ↦ u x τ) t ∧
      ContDiffAt ℝ 2 (fun y ↦ u y t) x ∧
      deriv (deriv (fun y ↦ u y t)) x = deriv (fun τ ↦ u x τ) t := by
    intro x t
    have hdt : HasDerivAt (fun τ ↦ u x τ) (Real.exp (t - x)) t := by
      have hlin : HasDerivAt (fun τ ↦ τ - x) 1 t := by
        simpa using (hasDerivAt_id t).sub_const x
      simpa [u] using ((Real.hasDerivAt_exp (t - x)).comp t hlin).sub_const 1
    have hcd : ContDiff ℝ 2 (fun y ↦ u y t) := by
      have heq : (fun y ↦ u y t) = fun y ↦ Real.exp (t - y) - 1 := rfl
      rw [heq]
      exact (Real.contDiff_exp.comp (contDiff_const.sub contDiff_id)).sub contDiff_const
    have hdx : ∀ y, HasDerivAt (fun z ↦ u z t) (-Real.exp (t - y)) y := by
      intro y
      have hlin : HasDerivAt (fun z ↦ t - z) (-1) y := by
        simpa using (hasDerivAt_id y).const_sub t
      simpa [u] using ((Real.hasDerivAt_exp (t - y)).comp y hlin).sub_const 1
    have hd1 : (deriv fun y ↦ u y t) = fun y ↦ -Real.exp (t - y) := by
      ext y
      exact (hdx y).deriv
    have hd2 : HasDerivAt (fun y ↦ -Real.exp (t - y)) (Real.exp (t - x)) x := by
      have hlin : HasDerivAt (fun y ↦ t - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub t
      have hcomp := ((Real.hasDerivAt_exp (t - x)).comp x hlin).fun_neg
      simpa [Function.comp_def] using hcomp
    refine ⟨hdt.differentiableAt, hcd.contDiffAt, ?_⟩
    rw [hd1, hd2.deriv, hdt.deriv]
  have hderiv0 : ∀ t, HasDerivWithinAt (fun x ↦ u x t) (-Real.exp t) (Set.Icc 0 (id t)) 0 := by
    intro t
    have hlin : HasDerivAt (fun x ↦ t - x) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub t
    have hd : HasDerivAt (fun x ↦ u x t) (-Real.exp t) 0 := by
      simpa [u] using ((Real.hasDerivAt_exp (t - 0)).comp 0 hlin).sub_const 1
    exact hd.hasDerivWithinAt
  have hbdry : ∀ ⦃x t⦄, (x, t) ∈ movingHeatRightBottomBoundary id 1 → u x t = 0 := by
    intro x t hp
    have hp_s := mem_movingHeatRightBottomBoundary_iff.mp hp
    dsimp only [id] at hp_s
    rcases hp_s.2.2.2.2 with ht0 | hxt
    · have hx0 : x = 0 := le_antisymm (by simpa [ht0] using hp_s.2.2.2.1) hp_s.2.2.1
      dsimp only [u]
      rw [ht0, hx0, sub_self, Real.exp_zero, sub_self]
    · dsimp only [u]
      rw [hxt, sub_self, Real.exp_zero, sub_self]
  exact ⟨hcont, hreg, hderiv0, hbdry⟩

/-- Concrete non-vacuity and application of `ge_of_movingHeat_neumann_supersolution`: on the
triangular moving-boundary domain `s(t) = t`, `T = 1`, the heat solution
`u(x, t) = Real.exp (t - x) - 1` vanishes on `movingHeatRightBottomBoundary id 1`, satisfies
the Neumann sign condition `-Real.exp t ≤ 0` at `x = 0`, and satisfies `0 ≤ u(x, t)` on
`movingHeatSlab id 1`. -/
theorem movingHeat_exp_nonneg_witness :
    let u : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (t - x) - 1
    ContinuousOn (Function.uncurry u) (movingHeatSlab id 1) ∧
      (∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen id 1 →
        DifferentiableAt ℝ (fun τ ↦ u x τ) t ∧
          ContDiffAt ℝ 2 (fun y ↦ u y t) x ∧
          deriv (deriv (fun y ↦ u y t)) x = deriv (fun τ ↦ u x τ) t) ∧
      (∀ ⦃t⦄, t ∈ Set.Ioo 0 1 → 0 < id t →
        HasDerivWithinAt (fun x ↦ u x t) (-Real.exp t) (Set.Icc 0 (id t)) 0 ∧
          -Real.exp t ≤ 0) ∧
      (∀ ⦃x t⦄, (x, t) ∈ movingHeatRightBottomBoundary id 1 → u x t = 0) ∧
      (∀ ⦃x t⦄, (x, t) ∈ movingHeatSlab id 1 → 0 ≤ u x t) := by
  intro u
  obtain ⟨hcont, hreg, hderiv0, hbdry⟩ := exp_sub_one_heat_props
  refine ⟨hcont, fun x t _ ↦ hreg x t,
    fun t _ _ ↦ ⟨hderiv0 t, neg_nonpos.mpr (Real.exp_pos t).le⟩, hbdry, ?_⟩
  exact ge_of_movingHeat_neumann_supersolution continuous_id.continuousOn hcont
    (fun x t _ ↦ (hreg x t).1) (fun x t _ ↦ (hreg x t).2.1)
    (fun x t _ ↦ (hreg x t).2.2.le)
    (fun t _ _ ↦ ⟨-Real.exp t, hderiv0 t, neg_nonpos.mpr (Real.exp_pos t).le⟩)
    (fun x t hq ↦ (hbdry hq).ge)

/-- Sharpness of the Neumann sign condition in `ge_of_movingHeat_neumann_supersolution`: on the
triangular moving-boundary domain `s(t) = t`, `T = 1`, the heat solution
`u(x, t) = -(Real.exp (t - x) - 1)` vanishes on `movingHeatRightBottomBoundary id 1`, has
strictly positive right spatial derivative `Real.exp t > 0` at `x = 0`, and attains a strictly
negative value at `(0, 1) ∈ movingHeatSlab id 1`. -/
theorem not_ge_of_movingHeat_without_neumann_sign_witness :
    let u : ℝ → ℝ → ℝ := fun x t ↦ -(Real.exp (t - x) - 1)
    ContinuousOn (Function.uncurry u) (movingHeatSlab id 1) ∧
      (∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen id 1 →
        DifferentiableAt ℝ (fun τ ↦ u x τ) t ∧
          ContDiffAt ℝ 2 (fun y ↦ u y t) x ∧
          deriv (deriv (fun y ↦ u y t)) x = deriv (fun τ ↦ u x τ) t) ∧
      (∀ ⦃t⦄, t ∈ Set.Ioo 0 1 → 0 < id t →
        HasDerivWithinAt (fun x ↦ u x t) (Real.exp t) (Set.Icc 0 (id t)) 0 ∧
          0 < Real.exp t) ∧
      (∀ ⦃x t⦄, (x, t) ∈ movingHeatRightBottomBoundary id 1 → u x t = 0) ∧
      ((0 : ℝ), (1 : ℝ)) ∈ movingHeatSlab id 1 ∧
      u 0 1 < 0 := by
  intro u
  obtain ⟨hcont, hreg, hderiv0, hbdry⟩ := exp_sub_one_heat_props
  refine ⟨hcont.neg, ?_, ?_, ?_, ?_, ?_⟩
  · intro x t _
    refine ⟨(hreg x t).1.neg, (hreg x t).2.1.neg, ?_⟩
    rw [deriv_deriv_neg_eq, deriv.fun_neg, (hreg x t).2.2]
  · intro t _ _
    have hd := (hderiv0 t).fun_neg
    rw [neg_neg] at hd
    exact ⟨hd, Real.exp_pos t⟩
  · intro x t hq
    have h0 := hbdry hq
    dsimp only at h0
    dsimp only [u]
    rw [h0, neg_zero]
  · simp
  · have h1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    dsimp only [u]
    rw [sub_zero]
    linarith

end Witnesses

end MovingBoundaryHeat
