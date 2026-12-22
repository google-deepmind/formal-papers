module

public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian2D.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian2D
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Two-Dimensional Cell-Centered Staggered Neumann Laplacian: Truncation Consistency

Second-order $\mathcal{O}(h^2)$ truncation consistency and uniform $C^2$ stencil bounds for the 2D
cell-centered staggered Neumann Laplacian `NumericalAnalysis.neumannLaplacian2DApply` on
`[0, LΩ]^2`:

1. **Even reflection across homogeneous Neumann boundaries**: `evenReflectZero` and
   `evenReflectDouble`, preserving $C^4$ regularity across `x = 0` and `x = L` when first and third
   normal derivatives vanish.
2. **Second-order Neumann consistency**: `neumannLaplacian2DApply_consistency` and
   `neumannLaplacian2DApply_consistency_within`, proving uniform truncation error
   `(M₄ / 6) * h^2` up to boundary cells.
3. **Uniform $C^2$ stencil bound**: `neumannLaplacian2DApply_abs_le_of_contDiffOn_two` and
   `gridLinftyNorm_neumannLaplacian2DApply_le`, proving `‖Δ_h U‖_∞ ≤ 2 * (Mx₂ + My₂)` for $C^2$
   functions satisfying homogeneous Neumann boundary conditions.
4. **Cosine Neumann mode consistency witness**: `neumannLaplacian2DApply_consistency_cos_witness`
   on `u(x, y) = cos(π x) * cos(π y)`.

## References

* Dianming Hou, Zhonghua Qiao, Lili Ju, *A linear doubly stabilized Crank-Nicolson scheme for
  the Allen-Cahn equation with a general mobility*, arXiv:2310.19663 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped Topology

namespace NumericalAnalysis

/-! ### 1. Second-Order Neumann Consistency via Even Reflection -/

section Consistency

private noncomputable def evenReflectZero (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then f x else f (-x)

private lemma contDiffOn_four_of_hasDerivWithinAt {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    {g₀ g₁ g₂ g₃ g₄ : ℝ → ℝ}
    (h0 : ∀ x ∈ s, HasDerivWithinAt g₀ (g₁ x) s x)
    (h1 : ∀ x ∈ s, HasDerivWithinAt g₁ (g₂ x) s x)
    (h2 : ∀ x ∈ s, HasDerivWithinAt g₂ (g₃ x) s x)
    (h3 : ∀ x ∈ s, HasDerivWithinAt g₃ (g₄ x) s x)
    (h4 : ContinuousOn g₄ s) : ContDiffOn ℝ 4 g₀ s := by
  have step : ∀ {u v : ℝ → ℝ}, (∀ x ∈ s, HasDerivWithinAt u (v x) s x) →
      DifferentiableOn ℝ u s ∧ Set.EqOn (derivWithin u s) v s :=
    fun h ↦ ⟨fun x hx ↦ (h x hx).differentiableWithinAt, fun x hx ↦ (h x hx).derivWithin (hs x hx)⟩
  obtain ⟨d0, e0⟩ := step h0; obtain ⟨d1, e1⟩ := step h1
  obtain ⟨d2, e2⟩ := step h2; obtain ⟨d3, e3⟩ := step h3
  rw [show (4 : WithTop ℕ∞) = 3 + 1 from rfl, contDiffOn_succ_iff_derivWithin hs]
  refine ⟨d0, by simp, (contDiffOn_congr e0).mpr ?_⟩
  rw [show (3 : WithTop ℕ∞) = 2 + 1 from rfl, contDiffOn_succ_iff_derivWithin hs]
  refine ⟨d1, by simp, (contDiffOn_congr e1).mpr ?_⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_derivWithin hs]
  refine ⟨d2, by simp, (contDiffOn_congr e2).mpr ?_⟩
  rw [contDiffOn_one_iff_derivWithin hs]
  exact ⟨d3, h4.congr e3⟩

private lemma evenReflectZero_contDiffOn {b : ℝ} (hb : 0 < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 4 f (Set.Icc 0 b)) (hf1 : derivWithin f (Set.Icc 0 b) 0 = 0)
    (hf3 : iteratedDerivWithin 3 f (Set.Icc 0 b) 0 = 0) :
    ContDiffOn ℝ 4 (evenReflectZero f) (Set.Icc (-b) b) := by
  have hs_pos : UniqueDiffOn ℝ (Set.Icc 0 b) := uniqueDiffOn_Icc hb
  have hs_full : UniqueDiffOn ℝ (Set.Icc (-b) b) := uniqueDiffOn_Icc (by linarith)
  let d : ℕ → ℝ → ℝ := fun k ↦ iteratedDerivWithin k f (Set.Icc 0 b)
  have hd_deriv : ∀ k < 4, ∀ x ∈ Set.Icc 0 b,
      HasDerivWithinAt (d k) (d (k + 1) x) (Set.Icc 0 b) x := fun k hk x hx ↦ by
    have hdw := (hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hk) hs_pos x
      hx).hasDerivWithinAt
    rwa [← iteratedDerivWithin_succ] at hdw
  have hd4_cont : ContinuousOn (d 4) (Set.Icc 0 b) :=
    hf.continuousOn_iteratedDerivWithin le_rfl hs_pos
  have hd1_zero : d 1 0 = 0 := by dsimp [d]; rw [iteratedDerivWithin_one]; exact hf1
  have hd3_zero : d 3 0 = 0 := hf3
  let g : ℕ → ℝ → ℝ := fun k x ↦ if 0 ≤ x then d k x else (-1 : ℝ) ^ k * d k (-x)
  have hg_step : ∀ k < 4, ∀ x ∈ Set.Icc (-b) b,
      HasDerivWithinAt (g k) (g (k + 1) x) (Set.Icc (-b) b) x := by
    intro k hk x hx
    have h_union : Set.Icc (-b) b = Set.Icc (-b) 0 ∪ Set.Icc 0 b :=
      (Set.Icc_union_Icc_eq_Icc (by linarith) hb.le).symm
    have h_right_eq : Set.EqOn (g k) (d k) (Set.Icc 0 b) := fun y hy ↦ ite_eq_left hy.1
    have h_left_eq : Set.EqOn (g k) (fun y ↦ (-1 : ℝ) ^ k * d k (-y)) (Set.Icc (-b) 0) :=
      fun y hy ↦ by
        dsimp [g]
        rcases eq_or_lt_of_le hy.2 with rfl | hy_lt
        · rw [ite_eq_left le_rfl, neg_zero]
          rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · simp
          · rcases (by omega : 2 * m + 1 = 1 ∨ 2 * m + 1 = 3) with h1 | h3
            · simp [h1, hd1_zero]
            · simp [h3, hd3_zero]
        · rw [ite_eq_right (not_le.mpr hy_lt)]
    have h_left_deriv : ∀ y ∈ Set.Icc (-b) 0,
        HasDerivWithinAt (g k) ((-1 : ℝ) ^ (k + 1) * d (k + 1) (-y)) (Set.Icc (-b) 0) y := by
      intro y hy
      have hmy : -y ∈ Set.Icc 0 b := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      have hneg : HasDerivWithinAt (fun t : ℝ ↦ -t) (-1) (Set.Icc (-b) 0) y :=
        (hasDerivWithinAt_id y (Set.Icc (-b) 0)).neg
      have hmaps : Set.MapsTo (fun t : ℝ ↦ -t) (Set.Icc (-b) 0) (Set.Icc 0 b) :=
        fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hcomp := ((hd_deriv k hk (-y) hmy).comp y hneg hmaps).const_mul ((-1 : ℝ) ^ k)
      rw [show (-1 : ℝ) ^ k * (d (k + 1) (-y) * -1) = (-1 : ℝ) ^ (k + 1) * d (k + 1) (-y) by
        rw [pow_succ]; ring] at hcomp
      exact hcomp.congr h_left_eq (h_left_eq hy)
    rcases lt_trichotomy x 0 with hx_lt | rfl | hx_gt
    · have hnhds : Set.Icc (-b) 0 ∈ nhdsWithin x (Set.Icc (-b) b) :=
        mem_nhdsWithin.mpr ⟨Set.Iio 0, isOpen_Iio, hx_lt, fun y hy ↦ ⟨hy.2.1, hy.1.le⟩⟩
      have hda := (h_left_deriv x ⟨hx.1, hx_lt.le⟩).mono_of_mem_nhdsWithin hnhds
      rwa [show (-1 : ℝ) ^ (k + 1) * d (k + 1) (-x) = g (k + 1) x by
        dsimp [g]; exact (ite_eq_right (not_le.mpr hx_lt)).symm] at hda
    · have hright : HasDerivWithinAt (g k) (g (k + 1) 0) (Set.Icc 0 b) 0 := by
        have hda := (hd_deriv k hk 0 ⟨le_rfl, hb.le⟩).congr h_right_eq
          (h_right_eq ⟨le_rfl, hb.le⟩)
        rwa [show d (k + 1) 0 = g (k + 1) 0 by dsimp [g]; exact (ite_eq_left le_rfl).symm] at hda
      have hleft : HasDerivWithinAt (g k) (g (k + 1) 0) (Set.Icc (-b) 0) 0 := by
        have hda := h_left_deriv 0 ⟨by linarith, le_rfl⟩
        have hg0 : (-1 : ℝ) ^ (k + 1) * d (k + 1) (-0) = g (k + 1) 0 := by
          rw [neg_zero]; dsimp [g]; rw [ite_eq_left le_rfl]
          rcases Nat.even_or_odd (k + 1) with ⟨m, hm⟩ | ⟨_m, _hm⟩
          · rw [hm]; simp
          · rcases (by omega : k + 1 = 1 ∨ k + 1 = 3) with h1 | h3
            · simp [h1, hd1_zero]
            · simp [h3, hd3_zero]
        rwa [hg0] at hda
      rw [h_union]; exact hleft.union hright
    · have hnhds : Set.Icc 0 b ∈ nhdsWithin x (Set.Icc (-b) b) :=
        mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, hx_gt, fun y hy ↦ ⟨hy.1.le, hy.2.2⟩⟩
      have hda := ((hd_deriv k hk x ⟨hx_gt.le, hx.2⟩).congr h_right_eq
        (h_right_eq ⟨hx_gt.le, hx.2⟩)).mono_of_mem_nhdsWithin hnhds
      rwa [show d (k + 1) x = g (k + 1) x by
        dsimp [g]; exact (ite_eq_left hx_gt.le).symm] at hda
  have hg4_cont : ContinuousOn (g 4) (Set.Icc (-b) b) := by
    rw [(Set.Icc_union_Icc_eq_Icc (by linarith) hb.le).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · refine ContinuousOn.congr (hd4_cont.comp continuousOn_neg fun y hy ↦
        ⟨by linarith [hy.2], by linarith [hy.1]⟩) fun y hy ↦ ?_
      dsimp [g]; split_ifs with h0
      · have hy0 : y = 0 := le_antisymm hy.2 h0
        subst hy0; simp
      · ring
    · exact hd4_cont.congr fun y hy ↦ ite_eq_left hy.1
  exact (contDiffOn_four_of_hasDerivWithinAt hs_full (hg_step 0 (by omega)) (hg_step 1 (by omega))
    (hg_step 2 (by omega)) (hg_step 3 (by omega)) hg4_cont).congr fun x _ ↦ by
      dsimp [evenReflectZero, g, d]; simp only [iteratedDerivWithin_zero, pow_zero, one_mul]

private noncomputable def evenReflectDouble (L : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  evenReflectZero (fun t ↦ evenReflectZero f (L - t)) (L - x)

private lemma evenReflectDouble_eq_on_Icc {L : ℝ} {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ Set.Icc 0 L) :
    evenReflectDouble L f x = f x := by
  dsimp [evenReflectDouble, evenReflectZero]
  rw [ite_eq_left (sub_nonneg.mpr hx.2), sub_sub_cancel, ite_eq_left hx.1]

private lemma evenReflectDouble_eq_neg_on_Ioo {L : ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Set.Ioo (-L) 0) : evenReflectDouble L f x = f (-x) := by
  dsimp [evenReflectDouble, evenReflectZero]
  rw [ite_eq_left (by linarith [hx.1, hx.2]), sub_sub_cancel, ite_eq_right (not_le.mpr hx.2)]

private lemma evenReflectDouble_eq_reflect_right {L : ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Set.Ioo L (2 * L)) : evenReflectDouble L f x = f (2 * L - x) := by
  dsimp [evenReflectDouble, evenReflectZero]
  rw [ite_eq_right (by linarith [hx.1]), show L - -(L - x) = 2 * L - x by ring,
    ite_eq_left (by linarith [hx.2])]

private lemma evenReflectDouble_contDiffOn {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 4 f (Set.Icc 0 L))
    (hf0_1 : derivWithin f (Set.Icc 0 L) 0 = 0)
    (hf0_3 : iteratedDerivWithin 3 f (Set.Icc 0 L) 0 = 0)
    (hfL_1 : derivWithin f (Set.Icc 0 L) L = 0)
    (hfL_3 : iteratedDerivWithin 3 f (Set.Icc 0 L) L = 0) :
    ContDiffOn ℝ 4 (evenReflectDouble L f) (Set.Icc (-L) (2 * L)) := by
  let f₁ : ℝ → ℝ := evenReflectZero f
  have hf₁ : ContDiffOn ℝ 4 f₁ (Set.Icc (-L) L) := evenReflectZero_contDiffOn hL hf hf0_1 hf0_3
  let g : ℝ → ℝ := fun t ↦ f₁ (L - t)
  have hsub_cont : ContDiff ℝ 4 (fun t : ℝ ↦ L - t) := contDiff_const.sub contDiff_id
  have hg_cd : ContDiffOn ℝ 4 g (Set.Icc 0 (2 * L)) :=
    hf₁.comp hsub_cont.contDiffOn fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hg_eq : Set.EqOn g (fun t ↦ f (L - t)) (Set.Icc 0 L) := fun t ht ↦
    ite_eq_left (sub_nonneg.mpr ht.2)
  have hg1_zero : derivWithin g (Set.Icc 0 (2 * L)) 0 = 0 := by
    have hsub_icc : Set.Icc 0 L ⊆ Set.Icc 0 (2 * L) := Set.Icc_subset_Icc le_rfl (by linarith)
    have hg_diff0 : DifferentiableWithinAt ℝ g (Set.Icc 0 (2 * L)) 0 :=
      (hg_cd.differentiableOn (by norm_num)) 0 ⟨le_rfl, by linarith⟩
    rw [← derivWithin_subset hsub_icc ((uniqueDiffOn_Icc hL) 0 ⟨le_rfl, hL.le⟩) hg_diff0,
      derivWithin_congr hg_eq (hg_eq ⟨le_rfl, hL.le⟩)]
    have hdiff := (hf.differentiableOn (by norm_num)) (L - 0) ⟨by linarith, by linarith⟩
    have hsub_d : HasDerivWithinAt (fun t : ℝ ↦ L - t) (-1) (Set.Icc 0 L) 0 :=
      (hasDerivWithinAt_id (0 : ℝ) (Set.Icc 0 L)).neg.const_add L
    have hcomp := (hdiff.hasDerivWithinAt.comp (0 : ℝ) hsub_d
      fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩).derivWithin
      ((uniqueDiffOn_Icc hL) 0 ⟨le_rfl, hL.le⟩)
    simp only [sub_zero] at hcomp
    rw [show (fun t : ℝ ↦ f (L - t)) = f ∘ HSub.hSub L from rfl, hcomp, hfL_1, zero_mul]
  have hg3_zero : iteratedDerivWithin 3 g (Set.Icc 0 (2 * L)) 0 = 0 := by
    have hcont3 :
        ContinuousOn (iteratedDerivWithin 3 g (Set.Icc 0 (2 * L))) (Set.Icc 0 (2 * L)) :=
      hg_cd.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc (by linarith))
    have hmem_cl : (0 : ℝ) ∈ closure (Set.Ioo 0 L) := by
      rw [closure_Ioo hL.ne]; exact ⟨le_rfl, hL.le⟩
    have hne : (𝓝[Set.Ioo 0 L] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
    have htend : Filter.Tendsto (iteratedDerivWithin 3 g (Set.Icc 0 (2 * L)))
        (𝓝[Set.Ioo 0 L] (0 : ℝ)) (𝓝 (iteratedDerivWithin 3 g (Set.Icc 0 (2 * L)) 0)) :=
      (hcont3 0 ⟨le_rfl, by linarith⟩).mono_left (nhdsWithin_mono 0
        (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl (by linarith))))
    have hev : iteratedDerivWithin 3 g (Set.Icc 0 (2 * L)) =ᶠ[𝓝[Set.Ioo 0 L] (0 : ℝ)]
        fun t ↦ -iteratedDerivWithin 3 f (Set.Icc 0 L) (L - t) := by
      refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
      have ht_2L : t ∈ Set.Ioo 0 (2 * L) := ⟨ht.1, by linarith [ht.2]⟩
      have hLt : L - t ∈ Set.Ioo 0 L := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
        ((hg_cd.of_le (by norm_num)).contDiffAt (Icc_mem_nhds ht_2L.1 ht_2L.2))
        (Set.Ioo_subset_Icc_self ht_2L)]
      have hev_t : g =ᶠ[𝓝 t] fun s ↦ f (L - s) :=
        Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦
          hg_eq (Set.Ioo_subset_Icc_self hs)
      have hf3_eq : iteratedDeriv 3 f (L - t) = iteratedDerivWithin 3 f (Set.Icc 0 L) (L - t) :=
        (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hL)
          ((hf.of_le (by norm_num)).contDiffAt (Icc_mem_nhds hLt.1 hLt.2))
          (Set.Ioo_subset_Icc_self hLt)).symm
      rw [hev_t.iteratedDeriv_eq 3, iteratedDeriv_comp_const_sub]; dsimp only; rw [hf3_eq]; norm_num
    have hlim_rhs : Filter.Tendsto (fun t ↦ -iteratedDerivWithin 3 f (Set.Icc 0 L) (L - t))
        (𝓝[Set.Ioo 0 L] (0 : ℝ)) (𝓝 (-iteratedDerivWithin 3 f (Set.Icc 0 L) L)) := by
      have hf3_cont : ContinuousWithinAt (iteratedDerivWithin 3 f (Set.Icc 0 L))
          (Set.Icc 0 L) L :=
        (hf.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc hL)) L ⟨hL.le, le_rfl⟩
      have hsub_t : Filter.Tendsto (fun t : ℝ ↦ L - t) (𝓝[Set.Ioo 0 L] (0 : ℝ)) (𝓝 L) :=
        ((continuousAt_const.sub continuousAt_id :
          ContinuousAt (fun t : ℝ ↦ L - t) 0).tendsto.mono_left nhdsWithin_le_nhds).trans_eq
          (by simp)
      have hsub_tend : Filter.Tendsto (fun t : ℝ ↦ L - t) (𝓝[Set.Ioo 0 L] (0 : ℝ))
          (𝓝[Set.Icc 0 L] L) :=
        tendsto_nhdsWithin_iff.mpr ⟨hsub_t,
          eventually_nhdsWithin_of_forall fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
      exact (hf3_cont.tendsto.comp hsub_tend).neg
    have heq0 := tendsto_nhds_unique (htend.congr' hev) hlim_rhs
    rwa [hfL_3, neg_zero] at heq0
  have hg_even : ContDiffOn ℝ 4 (evenReflectZero g) (Set.Icc (-(2 * L)) (2 * L)) :=
    evenReflectZero_contDiffOn (by linarith : 0 < 2 * L) hg_cd hg1_zero hg3_zero
  exact hg_even.comp hsub_cont.contDiffOn fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩

private lemma one_dim_neumann_stencil_error {L M₄ : ℝ} (hL : 0 < L)
    {M : ℕ} (hM_pos : 0 < M) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 4 f (Set.Icc 0 L))
    (hf0_1 : derivWithin f (Set.Icc 0 L) 0 = 0)
    (hf0_3 : iteratedDerivWithin 3 f (Set.Icc 0 L) 0 = 0)
    (hfL_1 : derivWithin f (Set.Icc 0 L) L = 0)
    (hfL_3 : iteratedDerivWithin 3 f (Set.Icc 0 L) L = 0)
    (hM : ∀ t ∈ Set.Ioo 0 L, |iteratedDeriv 4 f t| ≤ M₄)
    (i : Fin M) :
    let h : ℝ := L / (M : ℝ)
    let x : ℝ := neumannCellCoord h i
    let dR : ℝ := if hi : i.val + 1 < M then
      (f (neumannCellCoord h ⟨i.val + 1, hi⟩) - f x) / h else 0
    let dL : ℝ := if _hi : 0 < i.val then
      (f x - f (neumannCellCoord h ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩)) / h
      else 0
    |(dR - dL) / h - iteratedDeriv 2 f x| ≤ (M₄ / 12) * h ^ 2 := by
  intro h x dR dL
  have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hh_pos : 0 < h := div_pos hL hM_real
  have hh_le : h ≤ L := div_le_self hL.le (by exact_mod_cast hM_pos)
  let F : ℝ → ℝ := evenReflectDouble L f
  have hF_cd : ContDiffOn ℝ 4 F (Set.Icc (-L) (2 * L)) :=
    evenReflectDouble_contDiffOn hL hf hf0_1 hf0_3 hfL_1 hfL_3
  have hx_lo : -L < x - h := by
    have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i.val
    dsimp only [x]; rw [neumannCellCoord_apply]; nlinarith
  have hx_hi : x + h < 2 * L := by
    have hi_le : (i : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    dsimp only [x]; rw [neumannCellCoord_apply]
    have h2 : ((i : ℝ) + 3 / 2) * h ≤ ((M : ℝ) + 1 / 2) * h :=
      mul_le_mul_of_nonneg_right (by linarith) hh_pos.le
    have h3 : ((M : ℝ) + 1 / 2) * h = L + h / 2 := by dsimp only [h]; field_simp
    linarith
  have hsub_Ioo : Set.Icc (x - h) (x + h) ⊆ Set.Ioo (-L) (2 * L) :=
    fun t ht ↦ ⟨lt_of_lt_of_le hx_lo ht.1, lt_of_le_of_lt ht.2 hx_hi⟩
  have hF_cont4 : ContinuousOn (iteratedDeriv 4 F) (Set.Ioo (-L) (2 * L)) :=
    ((hF_cd.mono Set.Ioo_subset_Icc_self).continuousOn_iteratedDerivWithin le_rfl
      (uniqueDiffOn_Ioo (-L) (2 * L))).congr fun t ht ↦
        (iteratedDerivWithin_of_isOpen isOpen_Ioo ht).symm
  have hF_bound_open : ∀ t ∈ Set.Ioo (-L) 0 ∪ Set.Ioo 0 L ∪ Set.Ioo L (2 * L),
      |iteratedDeriv 4 F t| ≤ M₄ := by
    intro t ht
    rcases ht with (ht1 | ht2) | ht3
    · have hev : F =ᶠ[𝓝 t] fun s ↦ f (-s) :=
        Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht1) fun s hs ↦
          evenReflectDouble_eq_neg_on_Ioo hs
      rw [hev.iteratedDeriv_eq 4, iteratedDeriv_comp_neg]
      simpa using hM (-t) ⟨by linarith [ht1.2], by linarith [ht1.1]⟩
    · have hev : F =ᶠ[𝓝 t] f :=
        Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht2) fun s hs ↦
          evenReflectDouble_eq_on_Icc (Set.Ioo_subset_Icc_self hs)
      rw [hev.iteratedDeriv_eq 4]; exact hM t ht2
    · have hev : F =ᶠ[𝓝 t] fun s ↦ f (2 * L - s) :=
        Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht3) fun s hs ↦
          evenReflectDouble_eq_reflect_right hs
      rw [hev.iteratedDeriv_eq 4, iteratedDeriv_comp_const_sub]
      simpa using hM (2 * L - t) ⟨by linarith [ht3.2], by linarith [ht3.1]⟩
  have hF_bound : ∀ t ∈ Set.Icc (x - h) (x + h), |iteratedDeriv 4 F t| ≤ M₄ := by
    intro t ht
    have ht_Ioo : t ∈ Set.Ioo (-L) (2 * L) := hsub_Ioo ht
    have hseam : ∀ c ∈ Set.Ioo (-L) (2 * L), c ∈ closure (Set.Ioo 0 L) →
        |iteratedDeriv 4 F c| ≤ M₄ := fun c hc hcl ↦ by
      have hne : (𝓝[Set.Ioo 0 L] c).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
      have htend : Filter.Tendsto (fun s ↦ |iteratedDeriv 4 F s|) (𝓝[Set.Ioo 0 L] c)
          (𝓝 |iteratedDeriv 4 F c|) :=
        ((hF_cont4 c hc).continuousAt (isOpen_Ioo.mem_nhds hc)).abs.tendsto.mono_left
          nhdsWithin_le_nhds
      exact le_of_tendsto htend
        (eventually_nhdsWithin_of_forall fun s hs ↦ hF_bound_open s (Or.inl (Or.inr hs)))
    rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
    · exact hF_bound_open t (Or.inl (Or.inl ⟨ht_Ioo.1, ht_neg⟩))
    · exact hseam 0 ht_Ioo (by rw [closure_Ioo hL.ne]; exact ⟨le_rfl, hL.le⟩)
    · rcases lt_trichotomy t L with ht_ltL | ht_eqL | ht_gtL
      · exact hF_bound_open t (Or.inl (Or.inr ⟨ht_pos, ht_ltL⟩))
      · rw [ht_eqL] at ht_Ioo ⊢
        exact hseam L ht_Ioo (by rw [closure_Ioo hL.ne]; exact ⟨hL.le, le_rfl⟩)
      · exact hF_bound_open t (Or.inr ⟨ht_gtL, ht_Ioo.2⟩)
  have hx_Ioo : x ∈ Set.Ioo 0 L := neumannCellCoord_mem_Ioo hL i
  have hFx : evenReflectDouble L f x = f x :=
    evenReflectDouble_eq_on_Icc (Set.Ioo_subset_Icc_self hx_Ioo)
  have hF_deriv2 : iteratedDeriv 2 F x = iteratedDeriv 2 f x :=
    (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx_Ioo) fun s hs ↦
      evenReflectDouble_eq_on_Icc (Set.Ioo_subset_Icc_self hs)).iteratedDeriv_eq 2
  have hFR : F (x + h) - F x = h * dR := by
    dsimp only [F]
    by_cases hi : i.val + 1 < M
    · have hdR : dR = (f (neumannCellCoord h ⟨i.val + 1, hi⟩) - f x) / h := dite_eq_left hi
      have hsum : x + h = neumannCellCoord h ⟨i.val + 1, hi⟩ := by
        dsimp only [x]; rw [neumannCellCoord_apply, neumannCellCoord_apply]; push_cast; ring
      rw [hdR, hsum, evenReflectDouble_eq_on_Icc
        (Set.Ioo_subset_Icc_self (neumannCellCoord_mem_Ioo hL ⟨i.val + 1, hi⟩)), hFx]
      dsimp only [h]; field_simp
    · have hdR : dR = 0 := dite_eq_right hi
      have him : i.val + 1 = M := by omega
      have hgtL : L < x + h := by
        dsimp only [x]; rw [neumannCellCoord_apply]
        have hiM : (i : ℝ) + 1 = (M : ℝ) := by exact_mod_cast him
        have h3 : ((M : ℝ) + 1 / 2) * h = L + h / 2 := by dsimp only [h]; field_simp
        have h4 : ((i : ℝ) + 1 / 2) * h + h = ((M : ℝ) + 1 / 2) * h := by rw [← hiM]; ring
        linarith
      have href : 2 * L - (x + h) = x := by
        dsimp only [x, h]; rw [neumannCellCoord_apply]
        have : (i : ℝ) + 1 = (M : ℝ) := by exact_mod_cast him
        field_simp; linarith
      rw [hdR, mul_zero, evenReflectDouble_eq_reflect_right ⟨hgtL, hx_hi⟩, href, hFx, sub_self]
  have hFL : F x - F (x - h) = h * dL := by
    dsimp only [F]
    by_cases hi : 0 < i.val
    · have hiM : i.val - 1 < M := Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt
      have hdL : dL = (f x - f (neumannCellCoord h ⟨i.val - 1, hiM⟩)) / h := dite_eq_left hi
      have hsub : x - h = neumannCellCoord h ⟨i.val - 1, hiM⟩ := by
        dsimp only [x]; rw [neumannCellCoord_apply, neumannCellCoord_apply, Nat.cast_pred hi]; ring
      rw [hdL, hsub, evenReflectDouble_eq_on_Icc
        (Set.Ioo_subset_Icc_self (neumannCellCoord_mem_Ioo hL ⟨i.val - 1, hiM⟩)), hFx]
      dsimp only [h]; field_simp
    · have hdL : dL = 0 := dite_eq_right hi
      have hi0 : i.val = 0 := by omega
      have hx_eq : x = (1 / 2 : ℝ) * h := by
        dsimp only [x]; rw [neumannCellCoord_apply, hi0]; simp
      have hneg : x - h < 0 := by linarith
      have href : -(x - h) = x := by linarith
      rw [hdL, mul_zero, evenReflectDouble_eq_neg_on_Ioo ⟨hx_lo, hneg⟩, href, hFx, sub_self]
  have hdiff_eq : (dR - dL) / h = (F (x + h) - 2 * F x + F (x - h)) / h ^ 2 := by
    rw [show F (x + h) - 2 * F x + F (x - h) = (F (x + h) - F x) - (F x - F (x - h)) by ring,
      hFR, hFL]
    field_simp
  rw [hdiff_eq, ← hF_deriv2]
  exact centeredSecondDiff_sub_iteratedDeriv_two_le hh_pos
    (hF_cd.mono (hsub_Ioo.trans Set.Ioo_subset_Icc_self)) hF_bound

private lemma neumannLaplacian2DApply_consistency_aux (M : ℕ) (hM_pos : 0 < M)
    (LΩ : ℝ) (hLΩ : 0 < LΩ) (u : ℝ × ℝ → ℝ) (M₄ : ℝ)
    (hbc_left1 : ∀ y ∈ Set.Icc 0 LΩ, derivWithin (fun x ↦ u (x, y)) (Set.Icc 0 LΩ) 0 = 0)
    (hbc_left3 : ∀ y ∈ Set.Icc 0 LΩ,
      iteratedDerivWithin 3 (fun x ↦ u (x, y)) (Set.Icc 0 LΩ) 0 = 0)
    (hbc_right1 : ∀ y ∈ Set.Icc 0 LΩ, derivWithin (fun x ↦ u (x, y)) (Set.Icc 0 LΩ) LΩ = 0)
    (hbc_right3 : ∀ y ∈ Set.Icc 0 LΩ,
      iteratedDerivWithin 3 (fun x ↦ u (x, y)) (Set.Icc 0 LΩ) LΩ = 0)
    (hbc_bot1 : ∀ x ∈ Set.Icc 0 LΩ, derivWithin (fun y ↦ u (x, y)) (Set.Icc 0 LΩ) 0 = 0)
    (hbc_bot3 : ∀ x ∈ Set.Icc 0 LΩ,
      iteratedDerivWithin 3 (fun y ↦ u (x, y)) (Set.Icc 0 LΩ) 0 = 0)
    (hbc_top1 : ∀ x ∈ Set.Icc 0 LΩ, derivWithin (fun y ↦ u (x, y)) (Set.Icc 0 LΩ) LΩ = 0)
    (hbc_top3 : ∀ x ∈ Set.Icc 0 LΩ,
      iteratedDerivWithin 3 (fun y ↦ u (x, y)) (Set.Icc 0 LΩ) LΩ = 0)
    (hux : ∀ y ∈ Set.Icc 0 LΩ, ContDiffOn ℝ 4 (fun x ↦ u (x, y)) (Set.Icc 0 LΩ))
    (huy : ∀ x ∈ Set.Icc 0 LΩ, ContDiffOn ℝ 4 (fun y ↦ u (x, y)) (Set.Icc 0 LΩ))
    (hM_x : ∀ x ∈ Set.Ioo 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, |iteratedDeriv 4 (fun t ↦ u (t, y)) x| ≤ M₄)
    (hM_y : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Ioo 0 LΩ, |iteratedDeriv 4 (fun t ↦ u (x, t)) y| ≤ M₄)
    (i j : Fin M) :
    |neumannLaplacian2DApply M (LΩ / (M : ℝ))
        (fun p ↦ u (neumannCellCoord (LΩ / (M : ℝ)) p.1,
          neumannCellCoord (LΩ / (M : ℝ)) p.2)) (i, j) -
        (iteratedDeriv 2 (fun x ↦ u (x, neumannCellCoord (LΩ / (M : ℝ)) j))
            (neumannCellCoord (LΩ / (M : ℝ)) i) +
          iteratedDeriv 2 (fun y ↦ u (neumannCellCoord (LΩ / (M : ℝ)) i, y))
            (neumannCellCoord (LΩ / (M : ℝ)) j))| ≤
      (M₄ / 6) * (LΩ / (M : ℝ)) ^ 2 := by
  set h : ℝ := LΩ / (M : ℝ)
  set x_i : ℝ := neumannCellCoord h i
  set y_j : ℝ := neumannCellCoord h j
  let uGrid : Fin M × Fin M → ℝ := fun p ↦ u (neumannCellCoord h p.1, neumannCellCoord h p.2)
  have hx_mem : x_i ∈ Set.Icc 0 LΩ := Set.Ioo_subset_Icc_self (neumannCellCoord_mem_Ioo hLΩ i)
  have hy_mem : y_j ∈ Set.Icc 0 LΩ := Set.Ioo_subset_Icc_self (neumannCellCoord_mem_Ioo hLΩ j)
  have hx_err := one_dim_neumann_stencil_error hLΩ hM_pos (hux y_j hy_mem)
    (hbc_left1 y_j hy_mem) (hbc_left3 y_j hy_mem)
    (hbc_right1 y_j hy_mem) (hbc_right3 y_j hy_mem) (fun t ht ↦ hM_x t ht y_j hy_mem) i
  have hy_err := one_dim_neumann_stencil_error hLΩ hM_pos (huy x_i hx_mem)
    (hbc_bot1 x_i hx_mem) (hbc_bot3 x_i hx_mem)
    (hbc_top1 x_i hx_mem) (hbc_top3 x_i hx_mem) (fun t ht ↦ hM_y x_i hx_mem t ht) j
  have hx_r : staggeredGradX M h uGrid (i.succ, j) =
      if hi : i.val + 1 < M then (u (neumannCellCoord h ⟨i.val + 1, hi⟩, y_j) - u (x_i, y_j)) / h
      else 0 := by
    by_cases hi : i.val + 1 < M
    · rw [staggeredGradX_apply, dite_eq_left ⟨by simp, hi⟩, dite_eq_left hi]; rfl
    · rw [staggeredGradX_apply, dite_eq_right (by simp [hi]), dite_eq_right hi]
  have hx_l : staggeredGradX M h uGrid (i.castSucc, j) =
      if hi : 0 < i.val then
        (u (x_i, y_j) - u (neumannCellCoord h ⟨i.val - 1,
          Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩, y_j)) / h
      else 0 := by
    by_cases hi : 0 < i.val
    · rw [staggeredGradX_apply, dite_eq_left ⟨hi, i.isLt⟩, dite_eq_left hi]; rfl
    · rw [staggeredGradX_apply, dite_eq_right (by simp [hi]), dite_eq_right hi]
  have hy_r : staggeredGradY M h uGrid (i, j.succ) =
      if hj : j.val + 1 < M then (u (x_i, neumannCellCoord h ⟨j.val + 1, hj⟩) - u (x_i, y_j)) / h
      else 0 := by
    by_cases hj : j.val + 1 < M
    · rw [staggeredGradY_apply, dite_eq_left ⟨by simp, hj⟩, dite_eq_left hj]; rfl
    · rw [staggeredGradY_apply, dite_eq_right (by simp [hj]), dite_eq_right hj]
  have hy_l : staggeredGradY M h uGrid (i, j.castSucc) =
      if hj : 0 < j.val then
        (u (x_i, y_j) - u (x_i, neumannCellCoord h ⟨j.val - 1,
          Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩)) / h
      else 0 := by
    by_cases hj : 0 < j.val
    · rw [staggeredGradY_apply, dite_eq_left ⟨hj, j.isLt⟩, dite_eq_left hj]; rfl
    · rw [staggeredGradY_apply, dite_eq_right (by simp [hj]), dite_eq_right hj]
  change |neumannLaplacian2DApply M h uGrid (i, j) -
      (iteratedDeriv 2 (fun x ↦ u (x, y_j)) x_i +
        iteratedDeriv 2 (fun y ↦ u (x_i, y)) y_j)| ≤ (M₄ / 6) * h ^ 2
  rw [neumannLaplacian2DApply_apply, staggeredDiv_apply, hx_r, hx_l, hy_r, hy_l,
    show ∀ a b c d : ℝ, (a + b) - (c + d) = (a - c) + (b - d) by intros; ring]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ (M₄ / 12) * h ^ 2 + (M₄ / 12) * h ^ 2 := add_le_add hx_err hy_err
    _ = (M₄ / 6) * h ^ 2 := by ring

/-- **Second-order $\mathcal{O}(h^2)$ truncation consistency on $[0, L_\Omega]^2$**. -/
theorem neumannLaplacian2DApply_consistency (M : ℕ) (hM_pos : 0 < M)
    (LΩ : ℝ) (hLΩ : 0 < LΩ) (u : ℝ × ℝ → ℝ) (M₄ : ℝ)
    (hbc_left1 : ∀ y ∈ Set.Icc 0 LΩ, derivWithin (fun x ↦ u (x, y)) (Set.Icc 0 LΩ) 0 = 0)
    (hbc_left3 : ∀ y ∈ Set.Icc 0 LΩ,
      iteratedDerivWithin 3 (fun x ↦ u (x, y)) (Set.Icc 0 LΩ) 0 = 0)
    (hbc_right1 : ∀ y ∈ Set.Icc 0 LΩ, derivWithin (fun x ↦ u (x, y)) (Set.Icc 0 LΩ) LΩ = 0)
    (hbc_right3 : ∀ y ∈ Set.Icc 0 LΩ,
      iteratedDerivWithin 3 (fun x ↦ u (x, y)) (Set.Icc 0 LΩ) LΩ = 0)
    (hbc_bot1 : ∀ x ∈ Set.Icc 0 LΩ, derivWithin (fun y ↦ u (x, y)) (Set.Icc 0 LΩ) 0 = 0)
    (hbc_bot3 : ∀ x ∈ Set.Icc 0 LΩ,
      iteratedDerivWithin 3 (fun y ↦ u (x, y)) (Set.Icc 0 LΩ) 0 = 0)
    (hbc_top1 : ∀ x ∈ Set.Icc 0 LΩ, derivWithin (fun y ↦ u (x, y)) (Set.Icc 0 LΩ) LΩ = 0)
    (hbc_top3 : ∀ x ∈ Set.Icc 0 LΩ,
      iteratedDerivWithin 3 (fun y ↦ u (x, y)) (Set.Icc 0 LΩ) LΩ = 0)
    (hux : ∀ y ∈ Set.Icc 0 LΩ, ContDiffOn ℝ 4 (fun x ↦ u (x, y)) (Set.Icc 0 LΩ))
    (huy : ∀ x ∈ Set.Icc 0 LΩ, ContDiffOn ℝ 4 (fun y ↦ u (x, y)) (Set.Icc 0 LΩ))
    (hM_x : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, |iteratedDeriv 4 (fun t ↦ u (t, y)) x| ≤ M₄)
    (hM_y : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, |iteratedDeriv 4 (fun t ↦ u (x, t)) y| ≤ M₄)
    (i j : Fin M) :
    |neumannLaplacian2DApply M (LΩ / (M : ℝ))
        (fun p ↦ u (neumannCellCoord (LΩ / (M : ℝ)) p.1,
          neumannCellCoord (LΩ / (M : ℝ)) p.2)) (i, j) -
        (iteratedDeriv 2 (fun x ↦ u (x, neumannCellCoord (LΩ / (M : ℝ)) j))
            (neumannCellCoord (LΩ / (M : ℝ)) i) +
          iteratedDeriv 2 (fun y ↦ u (neumannCellCoord (LΩ / (M : ℝ)) i, y))
            (neumannCellCoord (LΩ / (M : ℝ)) j))| ≤
      (M₄ / 6) * (LΩ / (M : ℝ)) ^ 2 :=
  neumannLaplacian2DApply_consistency_aux M hM_pos LΩ hLΩ u M₄
    hbc_left1 hbc_left3 hbc_right1 hbc_right3 hbc_bot1 hbc_bot3 hbc_top1 hbc_top3 hux huy
    (fun x hx y hy ↦ hM_x x (Set.Ioo_subset_Icc_self hx) y hy)
    (fun x hx y hy ↦ hM_y x hx y (Set.Ioo_subset_Icc_self hy)) i j

/-- Variant of `neumannLaplacian2DApply_consistency` via `iteratedDerivWithin 4`. -/
theorem neumannLaplacian2DApply_consistency_within (M : ℕ) (hM_pos : 0 < M)
    (LΩ : ℝ) (hLΩ : 0 < LΩ) (u : ℝ × ℝ → ℝ) (M₄ : ℝ)
    (hbc_left1 : ∀ y ∈ Set.Icc 0 LΩ, derivWithin (fun x ↦ u (x, y)) (Set.Icc 0 LΩ) 0 = 0)
    (hbc_left3 : ∀ y ∈ Set.Icc 0 LΩ,
      iteratedDerivWithin 3 (fun x ↦ u (x, y)) (Set.Icc 0 LΩ) 0 = 0)
    (hbc_right1 : ∀ y ∈ Set.Icc 0 LΩ, derivWithin (fun x ↦ u (x, y)) (Set.Icc 0 LΩ) LΩ = 0)
    (hbc_right3 : ∀ y ∈ Set.Icc 0 LΩ,
      iteratedDerivWithin 3 (fun x ↦ u (x, y)) (Set.Icc 0 LΩ) LΩ = 0)
    (hbc_bot1 : ∀ x ∈ Set.Icc 0 LΩ, derivWithin (fun y ↦ u (x, y)) (Set.Icc 0 LΩ) 0 = 0)
    (hbc_bot3 : ∀ x ∈ Set.Icc 0 LΩ,
      iteratedDerivWithin 3 (fun y ↦ u (x, y)) (Set.Icc 0 LΩ) 0 = 0)
    (hbc_top1 : ∀ x ∈ Set.Icc 0 LΩ, derivWithin (fun y ↦ u (x, y)) (Set.Icc 0 LΩ) LΩ = 0)
    (hbc_top3 : ∀ x ∈ Set.Icc 0 LΩ,
      iteratedDerivWithin 3 (fun y ↦ u (x, y)) (Set.Icc 0 LΩ) LΩ = 0)
    (hux : ∀ y ∈ Set.Icc 0 LΩ, ContDiffOn ℝ 4 (fun x ↦ u (x, y)) (Set.Icc 0 LΩ))
    (huy : ∀ x ∈ Set.Icc 0 LΩ, ContDiffOn ℝ 4 (fun y ↦ u (x, y)) (Set.Icc 0 LΩ))
    (hM_x : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ,
      |iteratedDerivWithin 4 (fun t ↦ u (t, y)) (Set.Icc 0 LΩ) x| ≤ M₄)
    (hM_y : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ,
      |iteratedDerivWithin 4 (fun t ↦ u (x, t)) (Set.Icc 0 LΩ) y| ≤ M₄)
    (i j : Fin M) :
    |neumannLaplacian2DApply M (LΩ / (M : ℝ))
        (fun p ↦ u (neumannCellCoord (LΩ / (M : ℝ)) p.1,
          neumannCellCoord (LΩ / (M : ℝ)) p.2)) (i, j) -
        (iteratedDeriv 2 (fun x ↦ u (x, neumannCellCoord (LΩ / (M : ℝ)) j))
            (neumannCellCoord (LΩ / (M : ℝ)) i) +
          iteratedDeriv 2 (fun y ↦ u (neumannCellCoord (LΩ / (M : ℝ)) i, y))
            (neumannCellCoord (LΩ / (M : ℝ)) j))| ≤
      (M₄ / 6) * (LΩ / (M : ℝ)) ^ 2 := by
  refine neumannLaplacian2DApply_consistency_aux M hM_pos LΩ hLΩ u M₄
    hbc_left1 hbc_left3 hbc_right1 hbc_right3 hbc_bot1 hbc_bot3 hbc_top1 hbc_top3 hux huy
    (fun x hx y hy ↦ ?_) (fun x hx y hy ↦ ?_) i j
  · rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hLΩ)
      ((hux y hy).contDiffAt (Icc_mem_nhds hx.1 hx.2)) (Set.Ioo_subset_Icc_self hx)]
    exact hM_x x (Set.Ioo_subset_Icc_self hx) y hy
  · rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hLΩ)
      ((huy x hx).contDiffAt (Icc_mem_nhds hy.1 hy.2)) (Set.Ioo_subset_Icc_self hy)]
    exact hM_y x hx y (Set.Ioo_subset_Icc_self hy)

end Consistency

/-! ### 2. Uniform $C^2$ Stencil Bound -/

section SecondDerivStencilBound

private lemma one_dim_neumann_stencil_abs_le {L M₂ : ℝ} (hL : 0 < L)
    {M : ℕ} (hM_pos : 0 < M) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 L))
    (hf0_1 : derivWithin f (Set.Icc 0 L) 0 = 0)
    (hfL_1 : derivWithin f (Set.Icc 0 L) L = 0)
    (hM : ∀ t ∈ Set.Icc 0 L, |iteratedDerivWithin 2 f (Set.Icc 0 L) t| ≤ M₂)
    (i : Fin M) :
    let h : ℝ := L / (M : ℝ)
    let x : ℝ := neumannCellCoord h i
    let dR : ℝ := if hi : i.val + 1 < M then
      (f (neumannCellCoord h ⟨i.val + 1, hi⟩) - f x) / h else 0
    let dL : ℝ := if _hi : 0 < i.val then
      (f x - f (neumannCellCoord h ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩)) / h
      else 0
    |(dR - dL) / h| ≤ 2 * M₂ := by
  intro h x dR dL
  have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hh_pos : 0 < h := div_pos hL hM_real
  have hM₂_nn : 0 ≤ M₂ := le_trans (abs_nonneg _) (hM 0 ⟨le_rfl, hL.le⟩)
  have hs : UniqueDiffOn ℝ (Set.Icc 0 L) := uniqueDiffOn_Icc hL
  let g : ℝ → ℝ := derivWithin f (Set.Icc 0 L)
  have hf_diff : ∀ t ∈ Set.Icc 0 L, HasDerivWithinAt f (g t) (Set.Icc 0 L) t := fun t ht ↦
    ((hf.differentiableOn (by norm_num)) t ht).hasDerivWithinAt
  have hg_diff : ∀ t ∈ Set.Icc 0 L,
      HasDerivWithinAt g (iteratedDerivWithin 2 f (Set.Icc 0 L) t) (Set.Icc 0 L) t :=
    fun t ht ↦ by
      have hdw :=
        (hf.differentiableOn_iteratedDerivWithin
          (by exact_mod_cast (by decide : 1 < 2)) hs t ht).hasDerivWithinAt
      rwa [← iteratedDerivWithin_succ, iteratedDerivWithin_one] at hdw
  have hg_lip : ∀ a ∈ Set.Icc 0 L, ∀ b ∈ Set.Icc 0 L, |g a - g b| ≤ M₂ * |a - b| := by
    intro a ha b hb
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (0 : ℝ) L).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t ht ↦ hg_diff t ht) (fun t ht ↦ hM t ht) hb ha
  have hmvt : ∀ {a b : ℝ}, a ∈ Set.Icc 0 L → b ∈ Set.Icc 0 L → a < b →
      ∃ ξ ∈ Set.Ioo a b, (f b - f a) / (b - a) = g ξ := by
    intro a b ha hb hab
    have hsub : Set.Icc a b ⊆ Set.Icc 0 L := Set.Icc_subset_Icc ha.1 hb.2
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f g hab
      ((hf.continuousOn).mono hsub) fun t ht ↦
        (hf_diff t (hsub (Set.Ioo_subset_Icc_self ht))).hasDerivAt
          (Icc_mem_nhds (lt_of_le_of_lt ha.1 ht.1) (lt_of_lt_of_le ht.2 hb.2))
    exact ⟨ξ, hξ, hslope.symm⟩
  have hx_mem : x ∈ Set.Icc 0 L := Set.Ioo_subset_Icc_self (neumannCellCoord_mem_Ioo hL i)
  have hR_rep : ∃ ξR ∈ Set.Icc 0 L, dR = g ξR ∧ |ξR - x| ≤ h := by
    by_cases hi : i.val + 1 < M
    · have hi1_mem : neumannCellCoord h ⟨i.val + 1, hi⟩ ∈ Set.Icc 0 L :=
        Set.Ioo_subset_Icc_self (neumannCellCoord_mem_Ioo hL ⟨i.val + 1, hi⟩)
      have hlt : x < neumannCellCoord h ⟨i.val + 1, hi⟩ := by
        dsimp only [x]; rw [neumannCellCoord_apply, neumannCellCoord_apply]
        have : (i : ℝ) + 1 / 2 < ((⟨i.val + 1, hi⟩ : Fin M) : ℝ) + 1 / 2 := by
          simp only [Nat.cast_add, Nat.cast_one]; linarith
        exact mul_lt_mul_of_pos_right this hh_pos
      have hsub_eq : neumannCellCoord h ⟨i.val + 1, hi⟩ - x = h := by
        dsimp only [x]; rw [neumannCellCoord_apply, neumannCellCoord_apply]; push_cast; ring
      obtain ⟨ξ, hξ, hslope⟩ := hmvt hx_mem hi1_mem hlt
      refine ⟨ξ, Set.Icc_subset_Icc hx_mem.1 hi1_mem.2 (Set.Ioo_subset_Icc_self hξ), ?_, ?_⟩
      · dsimp only [dR]; rw [dite_eq_left hi, ← hslope, hsub_eq]
      · rw [abs_of_pos (sub_pos.mpr hξ.1), ← hsub_eq]; linarith [hξ.2]
    · have him : i.val + 1 = M := by omega
      have hx_L : L - x = h / 2 := by
        dsimp only [x, h]; rw [neumannCellCoord_apply]
        have : (i : ℝ) + 1 = (M : ℝ) := by exact_mod_cast him
        field_simp; linarith
      refine ⟨L, ⟨hL.le, le_rfl⟩, ?_, ?_⟩
      · dsimp only [dR]; rw [dite_eq_right hi]; exact hfL_1.symm
      · rw [abs_of_nonneg (by linarith), hx_L]; linarith
  have hL_rep : ∃ ξL ∈ Set.Icc 0 L, dL = g ξL ∧ |x - ξL| ≤ h := by
    by_cases hi : 0 < i.val
    · have hi1_lt : i.val - 1 < M := Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt
      have hi1_mem : neumannCellCoord h ⟨i.val - 1, hi1_lt⟩ ∈ Set.Icc 0 L :=
        Set.Ioo_subset_Icc_self (neumannCellCoord_mem_Ioo hL ⟨i.val - 1, hi1_lt⟩)
      have hsub_eq : x - neumannCellCoord h ⟨i.val - 1, hi1_lt⟩ = h := by
        dsimp only [x]; rw [neumannCellCoord_apply, neumannCellCoord_apply, Nat.cast_pred hi]; ring
      have hlt : neumannCellCoord h ⟨i.val - 1, hi1_lt⟩ < x := by linarith
      obtain ⟨ξ, hξ, hslope⟩ := hmvt hi1_mem hx_mem hlt
      refine ⟨ξ, Set.Icc_subset_Icc hi1_mem.1 hx_mem.2 (Set.Ioo_subset_Icc_self hξ), ?_, ?_⟩
      · dsimp only [dL]; rw [dite_eq_left hi, ← hslope, hsub_eq]
      · rw [abs_of_pos (sub_pos.mpr hξ.2), ← hsub_eq]; linarith [hξ.1]
    · have hi0 : i.val = 0 := by omega
      have hx_0 : x = h / 2 := by
        dsimp only [x]; rw [neumannCellCoord_apply, hi0]; simp; ring
      refine ⟨0, ⟨le_rfl, hL.le⟩, ?_, ?_⟩
      · dsimp only [dL]; rw [dite_eq_right hi]; exact hf0_1.symm
      · rw [sub_zero, abs_of_pos (by linarith), hx_0]; linarith
  obtain ⟨ξR, hξR_mem, hdR_eq, hξR_dist⟩ := hR_rep
  obtain ⟨ξL, hξL_mem, hdL_eq, hξL_dist⟩ := hL_rep
  have hdist : |ξR - ξL| ≤ 2 * h := by
    calc |ξR - ξL| = |(ξR - x) + (x - ξL)| := by ring_nf
      _ ≤ |ξR - x| + |x - ξL| := abs_add_le _ _
      _ ≤ h + h := add_le_add hξR_dist hξL_dist
      _ = 2 * h := by ring
  rw [abs_div, abs_of_pos hh_pos, div_le_iff₀ hh_pos, hdR_eq, hdL_eq]
  calc |g ξR - g ξL| ≤ M₂ * |ξR - ξL| := hg_lip ξR hξR_mem ξL hξL_mem
    _ ≤ M₂ * (2 * h) := mul_le_mul_of_nonneg_left hdist hM₂_nn
    _ = 2 * M₂ * h := by ring

/-- Pointwise bound on `neumannLaplacian2DApply` for $C^2$ functions with homogeneous Neumann
boundary conditions on `[0, LΩ]^2`. -/
theorem neumannLaplacian2DApply_abs_le_of_contDiffOn_two (M : ℕ) (hM_pos : 0 < M)
    (LΩ : ℝ) (hLΩ : 0 < LΩ) (u : ℝ × ℝ → ℝ) (Mx₂ My₂ : ℝ)
    (hbc_left : ∀ y ∈ Set.Icc 0 LΩ, derivWithin (fun x ↦ u (x, y)) (Set.Icc 0 LΩ) 0 = 0)
    (hbc_right : ∀ y ∈ Set.Icc 0 LΩ, derivWithin (fun x ↦ u (x, y)) (Set.Icc 0 LΩ) LΩ = 0)
    (hbc_bot : ∀ x ∈ Set.Icc 0 LΩ, derivWithin (fun y ↦ u (x, y)) (Set.Icc 0 LΩ) 0 = 0)
    (hbc_top : ∀ x ∈ Set.Icc 0 LΩ, derivWithin (fun y ↦ u (x, y)) (Set.Icc 0 LΩ) LΩ = 0)
    (hux : ∀ y ∈ Set.Icc 0 LΩ, ContDiffOn ℝ 2 (fun x ↦ u (x, y)) (Set.Icc 0 LΩ))
    (huy : ∀ x ∈ Set.Icc 0 LΩ, ContDiffOn ℝ 2 (fun y ↦ u (x, y)) (Set.Icc 0 LΩ))
    (hM_x : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ,
      |iteratedDerivWithin 2 (fun t ↦ u (t, y)) (Set.Icc 0 LΩ) x| ≤ Mx₂)
    (hM_y : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ,
      |iteratedDerivWithin 2 (fun t ↦ u (x, t)) (Set.Icc 0 LΩ) y| ≤ My₂)
    (i j : Fin M) :
    let h : ℝ := LΩ / (M : ℝ)
    let uGrid : Fin M × Fin M → ℝ := fun p ↦ u (neumannCellCoord h p.1, neumannCellCoord h p.2)
    |neumannLaplacian2DApply M h uGrid (i, j)| ≤ 2 * (Mx₂ + My₂) := by
  intro h uGrid
  set x_i : ℝ := neumannCellCoord h i
  set y_j : ℝ := neumannCellCoord h j
  have hx_mem : x_i ∈ Set.Icc 0 LΩ := Set.Ioo_subset_Icc_self (neumannCellCoord_mem_Ioo hLΩ i)
  have hy_mem : y_j ∈ Set.Icc 0 LΩ := Set.Ioo_subset_Icc_self (neumannCellCoord_mem_Ioo hLΩ j)
  have hx_bd := one_dim_neumann_stencil_abs_le hLΩ hM_pos (hux y_j hy_mem)
    (hbc_left y_j hy_mem) (hbc_right y_j hy_mem) (fun t ht ↦ hM_x t ht y_j hy_mem) i
  have hy_bd := one_dim_neumann_stencil_abs_le hLΩ hM_pos (huy x_i hx_mem)
    (hbc_bot x_i hx_mem) (hbc_top x_i hx_mem) (fun t ht ↦ hM_y x_i hx_mem t ht) j
  have hx_r : staggeredGradX M h uGrid (i.succ, j) =
      if hi : i.val + 1 < M then (u (neumannCellCoord h ⟨i.val + 1, hi⟩, y_j) - u (x_i, y_j)) / h
      else 0 := by
    by_cases hi : i.val + 1 < M
    · rw [staggeredGradX_apply, dite_eq_left ⟨by simp, hi⟩, dite_eq_left hi]; rfl
    · rw [staggeredGradX_apply, dite_eq_right (by simp [hi]), dite_eq_right hi]
  have hx_l : staggeredGradX M h uGrid (i.castSucc, j) =
      if hi : 0 < i.val then
        (u (x_i, y_j) - u (neumannCellCoord h ⟨i.val - 1,
          Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩, y_j)) / h
      else 0 := by
    by_cases hi : 0 < i.val
    · rw [staggeredGradX_apply, dite_eq_left ⟨hi, i.isLt⟩, dite_eq_left hi]; rfl
    · rw [staggeredGradX_apply, dite_eq_right (by simp [hi]), dite_eq_right hi]
  have hy_r : staggeredGradY M h uGrid (i, j.succ) =
      if hj : j.val + 1 < M then (u (x_i, neumannCellCoord h ⟨j.val + 1, hj⟩) - u (x_i, y_j)) / h
      else 0 := by
    by_cases hj : j.val + 1 < M
    · rw [staggeredGradY_apply, dite_eq_left ⟨by simp, hj⟩, dite_eq_left hj]; rfl
    · rw [staggeredGradY_apply, dite_eq_right (by simp [hj]), dite_eq_right hj]
  have hy_l : staggeredGradY M h uGrid (i, j.castSucc) =
      if hj : 0 < j.val then
        (u (x_i, y_j) - u (x_i, neumannCellCoord h ⟨j.val - 1,
          Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩)) / h
      else 0 := by
    by_cases hj : 0 < j.val
    · rw [staggeredGradY_apply, dite_eq_left ⟨hj, j.isLt⟩, dite_eq_left hj]; rfl
    · rw [staggeredGradY_apply, dite_eq_right (by simp [hj]), dite_eq_right hj]
  rw [neumannLaplacian2DApply_apply, staggeredDiv_apply, hx_r, hx_l, hy_r, hy_l]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ 2 * Mx₂ + 2 * My₂ := add_le_add hx_bd hy_bd
    _ = 2 * (Mx₂ + My₂) := by ring

/-- Uniform $\ell^\infty$ bound on `neumannLaplacian2DApply` for $C^2$ functions with homogeneous
Neumann boundary conditions on `[0, LΩ]^2`. -/
theorem gridLinftyNorm_neumannLaplacian2DApply_le (M : ℕ) (hM_pos : 0 < M)
    (LΩ : ℝ) (hLΩ : 0 < LΩ) (u : ℝ × ℝ → ℝ) (Mx₂ My₂ : ℝ)
    (hbc_left : ∀ y ∈ Set.Icc 0 LΩ, derivWithin (fun x ↦ u (x, y)) (Set.Icc 0 LΩ) 0 = 0)
    (hbc_right : ∀ y ∈ Set.Icc 0 LΩ, derivWithin (fun x ↦ u (x, y)) (Set.Icc 0 LΩ) LΩ = 0)
    (hbc_bot : ∀ x ∈ Set.Icc 0 LΩ, derivWithin (fun y ↦ u (x, y)) (Set.Icc 0 LΩ) 0 = 0)
    (hbc_top : ∀ x ∈ Set.Icc 0 LΩ, derivWithin (fun y ↦ u (x, y)) (Set.Icc 0 LΩ) LΩ = 0)
    (hux : ∀ y ∈ Set.Icc 0 LΩ, ContDiffOn ℝ 2 (fun x ↦ u (x, y)) (Set.Icc 0 LΩ))
    (huy : ∀ x ∈ Set.Icc 0 LΩ, ContDiffOn ℝ 2 (fun y ↦ u (x, y)) (Set.Icc 0 LΩ))
    (hM_x : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ,
      |iteratedDerivWithin 2 (fun t ↦ u (t, y)) (Set.Icc 0 LΩ) x| ≤ Mx₂)
    (hM_y : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ,
      |iteratedDerivWithin 2 (fun t ↦ u (x, t)) (Set.Icc 0 LΩ) y| ≤ My₂) :
    let h : ℝ := LΩ / (M : ℝ)
    let uGrid : Fin M × Fin M → ℝ := fun p ↦ u (neumannCellCoord h p.1, neumannCellCoord h p.2)
    gridLinftyNorm (neumannLaplacian2DApply M h uGrid) ≤ 2 * (Mx₂ + My₂) := by
  intro h uGrid
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 LΩ := ⟨le_rfl, hLΩ.le⟩
  have hMx₂_nn : 0 ≤ Mx₂ := le_trans (abs_nonneg _) (hM_x 0 h0_mem 0 h0_mem)
  have hMy₂_nn : 0 ≤ My₂ := le_trans (abs_nonneg _) (hM_y 0 h0_mem 0 h0_mem)
  rw [gridLinftyNorm_le_iff (by positivity)]
  intro ⟨i, j⟩
  exact neumannLaplacian2DApply_abs_le_of_contDiffOn_two M hM_pos LΩ hLΩ u Mx₂ My₂
    hbc_left hbc_right hbc_bot hbc_top hux huy hM_x hM_y i j

end SecondDerivStencilBound

/-! ### 3. Cosine Neumann Consistency Witness -/

section Witness

private lemma iteratedDeriv_cos_pi_mul (a x : ℝ) :
    iteratedDeriv 1 (fun t ↦ Real.cos (Real.pi * t) * a) x =
      -Real.pi * Real.sin (Real.pi * x) * a ∧
    iteratedDeriv 2 (fun t ↦ Real.cos (Real.pi * t) * a) x =
      -(Real.pi ^ 2) * Real.cos (Real.pi * x) * a ∧
    iteratedDeriv 3 (fun t ↦ Real.cos (Real.pi * t) * a) x =
      Real.pi ^ 3 * Real.sin (Real.pi * x) * a ∧
    iteratedDeriv 4 (fun t ↦ Real.cos (Real.pi * t) * a) x =
      Real.pi ^ 4 * Real.cos (Real.pi * x) * a := by
  have hpi : ∀ t, HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi t := fun t ↦ by
    simpa using (hasDerivAt_id t).const_mul Real.pi
  have hd1 : iteratedDeriv 1 (fun t ↦ Real.cos (Real.pi * t) * a) =
      fun t ↦ -Real.pi * Real.sin (Real.pi * t) * a := by
    ext t; have h := ((Real.hasDerivAt_cos (Real.pi * t)).comp t (hpi t)).mul_const a
    rw [iteratedDeriv_one, show deriv (fun t ↦ Real.cos (Real.pi * t) * a) t =
      deriv (fun y ↦ (Real.cos ∘ fun s ↦ Real.pi * s) y * a) t from rfl, h.deriv]; ring
  have hd2 : iteratedDeriv 2 (fun t ↦ Real.cos (Real.pi * t) * a) =
      fun t ↦ -(Real.pi ^ 2) * Real.cos (Real.pi * t) * a := by
    ext t
    have h :=
      (((Real.hasDerivAt_sin (Real.pi * t)).comp t (hpi t)).const_mul (-Real.pi)).mul_const a
    rw [iteratedDeriv_succ, hd1, show deriv (fun t ↦ -Real.pi * Real.sin (Real.pi * t) * a) t =
      deriv (fun y ↦ -Real.pi * (Real.sin ∘ fun s ↦ Real.pi * s) y * a) t from rfl, h.deriv]; ring
  have hd3 : iteratedDeriv 3 (fun t ↦ Real.cos (Real.pi * t) * a) =
      fun t ↦ Real.pi ^ 3 * Real.sin (Real.pi * t) * a := by
    ext t
    have h :=
      (((Real.hasDerivAt_cos (Real.pi * t)).comp t (hpi t)).const_mul (-(Real.pi ^ 2))).mul_const a
    rw [iteratedDeriv_succ, hd2,
      show deriv (fun t ↦ -(Real.pi ^ 2) * Real.cos (Real.pi * t) * a) t =
        deriv (fun y ↦ -(Real.pi ^ 2) * (Real.cos ∘ fun s ↦ Real.pi * s) y * a) t from rfl,
      h.deriv]; ring
  have hd4 : iteratedDeriv 4 (fun t ↦ Real.cos (Real.pi * t) * a) =
      fun t ↦ Real.pi ^ 4 * Real.cos (Real.pi * t) * a := by
    ext t
    have h :=
      (((Real.hasDerivAt_sin (Real.pi * t)).comp t (hpi t)).const_mul (Real.pi ^ 3)).mul_const a
    rw [iteratedDeriv_succ, hd3,
      show deriv (fun t ↦ Real.pi ^ 3 * Real.sin (Real.pi * t) * a) t =
        deriv (fun y ↦ Real.pi ^ 3 * (Real.sin ∘ fun s ↦ Real.pi * s) y * a) t from rfl,
      h.deriv]; ring
  exact ⟨congrFun hd1 x, congrFun hd2 x, congrFun hd3 x, congrFun hd4 x⟩

/-- Non-vacuity witness for `neumannLaplacian2DApply_consistency` on `[0, 1]^2` via
`u (x, y) = cos (π x) * cos (π y)`. -/
theorem neumannLaplacian2DApply_consistency_cos_witness (M : ℕ) (hM_pos : 0 < M)
    (i j : Fin M) :
    let u : ℝ × ℝ → ℝ := fun z ↦ Real.cos (Real.pi * z.1) * Real.cos (Real.pi * z.2);
    let h : ℝ := 1 / (M : ℝ);
    let x_i : ℝ := neumannCellCoord h i;
    let y_j : ℝ := neumannCellCoord h j;
    let uGrid : Fin M × Fin M → ℝ := fun p ↦ u (neumannCellCoord h p.1, neumannCellCoord h p.2);
    |neumannLaplacian2DApply M h uGrid (i, j) - (-2 * Real.pi ^ 2 * u (x_i, y_j))| ≤
      (Real.pi ^ 4 / 6) * h ^ 2 := by
  intro u h x_i y_j uGrid
  have huniq : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hux : ∀ y ∈ Set.Icc (0 : ℝ) 1, ContDiffOn ℝ 4 (fun x ↦ u (x, y)) (Set.Icc 0 1) :=
    fun y _ ↦ by dsimp [u]; fun_prop
  have huy : ∀ x ∈ Set.Icc (0 : ℝ) 1, ContDiffOn ℝ 4 (fun y ↦ u (x, y)) (Set.Icc 0 1) :=
    fun x _ ↦ by dsimp [u]; fun_prop
  have hy_eq : ∀ x : ℝ,
      (fun y ↦ u (x, y)) = fun y ↦ Real.cos (Real.pi * y) * Real.cos (Real.pi * x) :=
    fun x ↦ by ext y; dsimp [u]; ring
  have hbc1 : ∀ a : ℝ, derivWithin (fun t ↦ Real.cos (Real.pi * t) * a) (Set.Icc 0 1) 0 = 0 ∧
      derivWithin (fun t ↦ Real.cos (Real.pi * t) * a) (Set.Icc 0 1) 1 = 0 := fun a ↦ by
    have hcd : ContDiff ℝ 1 (fun t ↦ Real.cos (Real.pi * t) * a) := by fun_prop
    refine ⟨?_, ?_⟩
    · rw [((hcd.differentiable (by decide) 0).hasDerivAt.hasDerivWithinAt).derivWithin
        (huniq 0 ⟨le_rfl, zero_le_one⟩), ← iteratedDeriv_one, (iteratedDeriv_cos_pi_mul a 0).1]
      simp
    · rw [((hcd.differentiable (by decide) 1).hasDerivAt.hasDerivWithinAt).derivWithin
        (huniq 1 ⟨zero_le_one, le_rfl⟩), ← iteratedDeriv_one, (iteratedDeriv_cos_pi_mul a 1).1]
      simp
  have hbc3 : ∀ a : ℝ,
      iteratedDerivWithin 3 (fun t ↦ Real.cos (Real.pi * t) * a) (Set.Icc 0 1) 0 = 0 ∧
      iteratedDerivWithin 3 (fun t ↦ Real.cos (Real.pi * t) * a) (Set.Icc 0 1) 1 = 0 := fun a ↦ by
    have hcd : ContDiff ℝ 3 (fun t ↦ Real.cos (Real.pi * t) * a) := by fun_prop
    refine ⟨?_, ?_⟩
    · rw [iteratedDerivWithin_eq_iteratedDeriv huniq hcd.contDiffAt ⟨le_rfl, zero_le_one⟩,
        (iteratedDeriv_cos_pi_mul a 0).2.2.1]; simp
    · rw [iteratedDerivWithin_eq_iteratedDeriv huniq hcd.contDiffAt ⟨zero_le_one, le_rfl⟩,
        (iteratedDeriv_cos_pi_mul a 1).2.2.1]; simp
  have hbd4 : ∀ b t : ℝ,
      |iteratedDeriv 4 (fun s ↦ Real.cos (Real.pi * s) * Real.cos (Real.pi * b)) t| ≤
        Real.pi ^ 4 := fun b t ↦ by
    rw [(iteratedDeriv_cos_pi_mul (Real.cos (Real.pi * b)) t).2.2.2, abs_mul, abs_mul,
      abs_of_pos (pow_pos Real.pi_pos 4)]
    calc Real.pi ^ 4 * |Real.cos (Real.pi * t)| * |Real.cos (Real.pi * b)|
        ≤ Real.pi ^ 4 * 1 * 1 := by gcongr <;> exact Real.abs_cos_le_one _
      _ = Real.pi ^ 4 := by ring
  have hcons := neumannLaplacian2DApply_consistency M hM_pos 1 zero_lt_one u (Real.pi ^ 4)
    (fun y _ ↦ (hbc1 (Real.cos (Real.pi * y))).1) (fun y _ ↦ (hbc3 (Real.cos (Real.pi * y))).1)
    (fun y _ ↦ (hbc1 (Real.cos (Real.pi * y))).2) (fun y _ ↦ (hbc3 (Real.cos (Real.pi * y))).2)
    (fun x _ ↦ by rw [hy_eq x]; exact (hbc1 (Real.cos (Real.pi * x))).1)
    (fun x _ ↦ by rw [hy_eq x]; exact (hbc3 (Real.cos (Real.pi * x))).1)
    (fun x _ ↦ by rw [hy_eq x]; exact (hbc1 (Real.cos (Real.pi * x))).2)
    (fun x _ ↦ by rw [hy_eq x]; exact (hbc3 (Real.cos (Real.pi * x))).2)
    hux huy (fun x _ y _ ↦ hbd4 y x) (fun x _ y _ ↦ by rw [hy_eq x]; exact hbd4 x y) i j
  have hlap_exact :
      iteratedDeriv 2 (fun x ↦ u (x, y_j)) x_i + iteratedDeriv 2 (fun y ↦ u (x_i, y)) y_j =
        -2 * Real.pi ^ 2 * u (x_i, y_j) := by
    rw [(iteratedDeriv_cos_pi_mul (Real.cos (Real.pi * y_j)) x_i).2.1, hy_eq x_i,
      (iteratedDeriv_cos_pi_mul (Real.cos (Real.pi * x_i)) y_j).2.1]
    dsimp [u]; ring
  dsimp only [h, x_i, y_j, uGrid]; rw [← hlap_exact]; exact hcons

end Witness

end NumericalAnalysis
