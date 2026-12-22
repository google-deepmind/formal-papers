module

public import TauCeti.Topology.PL.Germ
public import TauCeti.Topology.PL.Lipschitz

/-!
# Sharp Lipschitz Bounds and Conical Directional Derivatives of Piecewise-Linear Maps

Between real normed spaces `E` and `F`, `TauCeti.IsPiecewiseAffineOn.exists_lipschitzOnWith`
bounds the Lipschitz constant of a piecewise-affine map on a convex domain by the sum of operator
norms of its affine pieces. This module sharpens the constant to the finite supremum
`I.sup fun i ↦ ‖(A i).contLinear‖₊` of the active linear parts across closed or polyhedral covers,
derives local Lipschitz regularity on convex domains and interior points together with global
Lipschitz and uniform continuity on compact convex subsets of arbitrary finite-dimensional real
normed spaces, and develops the canonical conical germ `TauCeti.IsPLWithinAt.conicalGerm` of a
piecewise-linear map at an interior point (uniqueness among positively homogeneous germs, exact
ray formula, one-sided directional derivative along `𝓝[>] 0`, and characterization of locally
affine germs).

## Main declarations

* `TauCeti.lipschitzOnWith_sup_of_isClosed_cover`,
  `TauCeti.lipschitzOnWith_sup_of_isConvexPolyhedron_cover`,
  `TauCeti.lipschitzOnWith_univ_sup_of_isConvexPolyhedron_cover`: sharp max-norm `LipschitzOnWith`
  bounds on a convex set covered by finitely many closed sets or convex polyhedra.
* `TauCeti.IsPLOn.exists_mem_nhdsWithin_lipschitzOnWith`,
  `TauCeti.IsPLWithinAt.exists_mem_nhds_lipschitzOnWith`, `TauCeti.IsPLOn.locallyLipschitz`:
  local Lipschitz regularity of piecewise-linear maps on convex domains and around interior points.
* `TauCeti.IsPLOn.uniformContinuousOn_of_isCompact_of_finiteDimensional`:
  uniform continuity on compact convex subsets of finite-dimensional real normed spaces.
* `TauCeti.eq_of_positivelyHomogeneous_of_eventually_eq_add`,
  `TauCeti.IsPLWithinAt.existsUnique_positivelyHomogeneous_eventually_eq_add`: uniqueness of
  positively homogeneous first-order germs.
* `TauCeti.IsPLWithinAt.conicalGerm`, `TauCeti.IsPLWithinAt.conicalGerm_def`,
  `TauCeti.IsPLWithinAt.isPiecewiseAffineOn_conicalGerm`,
  `TauCeti.IsPLWithinAt.isPLOn_conicalGerm`, `TauCeti.IsPLWithinAt.continuous_conicalGerm`,
  `TauCeti.IsPLWithinAt.conicalGerm_smul`, `TauCeti.IsPLWithinAt.conicalGerm_zero`,
  `TauCeti.IsPLWithinAt.eventually_eq_add_conicalGerm`,
  `TauCeti.IsPLWithinAt.conicalGerm_eq_iff`, `TauCeti.IsPLWithinAt.conicalGerm_congr`,
  `TauCeti.IsPLWithinAt.injective_conicalGerm`: canonical conical germ of a PL map at an interior
  point and its uniqueness, congruence, and injectivity properties.
* `TauCeti.IsPLWithinAt.exists_pos_forall_Ico_apply_add_smul`,
  `TauCeti.IsPLWithinAt.eventuallyEq_nhdsGT_inv_smul_sub`,
  `TauCeti.IsPLWithinAt.tendsto_nhdsGT_inv_smul_sub`,
  `TauCeti.IsPLWithinAt.exists_eventuallyEq_continuousAffineMap_iff_conicalGerm_linear`: exact
  positive-ray formula, right-hand directional difference quotient limit, and equivalence between
  locally affine germs and continuous linear conical germs.
* `TauCeti.lipschitzOnWith_one_abs_univ`, `TauCeti.conicalGerm_abs_zero`,
  `TauCeti.not_exists_continuousLinearMap_eq_conicalGerm_abs_zero`: concrete examples on `ℝ`
  for `abs`, illustrating sharp `1`-Lipschitz gluing and a non-linear conical germ at `0`.

## References

* Francesco Cordiano, Matin Jafarian, Bart De Schutter, *Uncertainty Partitioning with
  Probabilistic Feasibility and Performance Guarantees for Chance-Constrained Optimization*,
  arXiv:2505.20927 (2025) (source licensed under CC BY 4.0).
-/

public section

open Set Filter Topology
open scoped NNReal

namespace TauCeti

section LipschitzBounds

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If a convex set `s` is covered by a finite family `(C i)_{i ∈ I}` of closed sets on each of
which `f` agrees with a continuous affine map `A i`, then `f` is `K`-Lipschitz on `s` with the
sharp max-norm constant `K = I.sup fun i ↦ ‖(A i).contLinear‖₊`. -/
theorem lipschitzOnWith_sup_of_isClosed_cover {ι : Type*} {I : Finset ι}
    {C : ι → Set E} {A : ι → (E →ᴬ[ℝ] F)} {f : E → F} {s : Set E}
    (hs : Convex ℝ s) (hC : ∀ i ∈ I, IsClosed (C i)) (hcov : s ⊆ ⋃ i ∈ I, C i)
    (heq : ∀ i ∈ I, EqOn f (A i) (s ∩ C i)) :
    LipschitzOnWith (I.sup fun i ↦ ‖(A i).contLinear‖₊) f s := by
  refine hs.lipschitzOnWith_of_finite_closed_cover (fun i : I ↦ C i.val)
    (fun i ↦ hC i.val i.property)
    (fun x hx ↦ ?_) fun i ↦ ?_
  · obtain ⟨j, hjI, hjC⟩ := mem_iUnion₂.mp (hcov hx)
    exact mem_iUnion.mpr ⟨⟨j, hjI⟩, hjC⟩
  · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [heq i.val i.property hx, heq i.val i.property hy, dist_eq_norm, dist_eq_norm,
      ← vsub_eq_sub (A i.val x) (A i.val y), ← (A i.val).contLinear_apply_vsub, vsub_eq_sub]
    exact ((A i.val).contLinear.le_opNorm (x - y)).trans <|
      mul_le_mul_of_nonneg_right
        (by exact_mod_cast Finset.le_sup (f := fun j ↦ ‖(A j).contLinear‖₊) i.property)
        (norm_nonneg _)

/-- If a convex set `s` is covered by a finite family `(C i)_{i ∈ I}` of convex polyhedra on each
of which `f` agrees with a continuous affine map `A i`, then `f` is `K`-Lipschitz on `s` with
`K = I.sup fun i ↦ ‖(A i).contLinear‖₊`. -/
theorem lipschitzOnWith_sup_of_isConvexPolyhedron_cover {ι : Type*} {I : Finset ι}
    {C : ι → Set E} {A : ι → (E →ᴬ[ℝ] F)} {f : E → F} {s : Set E}
    (hs : Convex ℝ s) (hC : ∀ i ∈ I, IsConvexPolyhedron (C i)) (hcov : s ⊆ ⋃ i ∈ I, C i)
    (heq : ∀ i ∈ I, EqOn f (A i) (s ∩ C i)) :
    LipschitzOnWith (I.sup fun i ↦ ‖(A i).contLinear‖₊) f s :=
  lipschitzOnWith_sup_of_isClosed_cover hs (fun i hi ↦ (hC i hi).isClosed) hcov heq

/-- For a finite index type `ι`, if a convex set `s` is covered by convex polyhedra `C i` on each
of which `f` agrees with a continuous affine map `A i`, then `f` is Lipschitz on `s` with constant
`Finset.univ.sup fun i ↦ ‖(A i).contLinear‖₊`. -/
theorem lipschitzOnWith_univ_sup_of_isConvexPolyhedron_cover {ι : Type*} [Fintype ι]
    {C : ι → Set E} {A : ι → (E →ᴬ[ℝ] F)} {f : E → F} {s : Set E}
    (hs : Convex ℝ s) (hC : ∀ i, IsConvexPolyhedron (C i)) (hcov : s ⊆ ⋃ i, C i)
    (heq : ∀ i, EqOn f (A i) (s ∩ C i)) :
    LipschitzOnWith (Finset.univ.sup fun i ↦ ‖(A i).contLinear‖₊) f s :=
  lipschitzOnWith_sup_of_isConvexPolyhedron_cover hs (fun i _ ↦ hC i)
    (by simpa using hcov) (fun i _ ↦ heq i)

/-- On a convex domain `s`, every piecewise-linear map `f` is Lipschitz on a convex relative
neighbourhood `W ∈ 𝓝[s] x` of each point `x ∈ s`. -/
theorem IsPLOn.exists_mem_nhdsWithin_lipschitzOnWith {f : E → F} {s : Set E} {x : E}
    (hf : IsPLOn f s) (hs : Convex ℝ s) (hx : x ∈ s) :
    ∃ W ∈ 𝓝[s] x, ∃ K : ℝ≥0, Convex ℝ W ∧ LipschitzOnWith K f W := by
  obtain ⟨V, hV, hPA⟩ := isPLOn_iff.mp hf x hx
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhdsWithin_iff.mp hV
  have hconv : Convex ℝ (s ∩ Metric.ball x r) := hs.inter (convex_ball x r)
  have hsub : s ∩ Metric.ball x r ⊆ V := fun y hy ↦ hrV ⟨hy.2, hy.1⟩
  obtain ⟨K, hlip⟩ := (hPA.mono hsub).exists_lipschitzOnWith hconv
  exact ⟨s ∩ Metric.ball x r,
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds x hr)),
    K, hconv, hlip⟩

/-- If `f` is piecewise linear within `s` at `x` and `s ∈ 𝓝 x`, then `f` is Lipschitz on a convex
neighbourhood of `x` in `E`. -/
theorem IsPLWithinAt.exists_mem_nhds_lipschitzOnWith {f : E → F} {s : Set E} {x : E}
    (hf : IsPLWithinAt f s x) (hs : s ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 x, ∃ K : ℝ≥0, Convex ℝ W ∧ LipschitzOnWith K f W := by
  obtain ⟨V, -, hV, hPA⟩ := isPLWithinAt_iff.mp hf
  rw [nhdsWithin_eq_nhds.mpr hs] at hV
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨K, hlip⟩ := (hPA.mono hrV).exists_lipschitzOnWith (convex_ball x r)
  exact ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, K, convex_ball x r, hlip⟩

/-- Every globally piecewise-linear map between real normed spaces is locally Lipschitz. -/
theorem IsPLOn.locallyLipschitz {f : E → F} (hf : IsPLOn f univ) : LocallyLipschitz f :=
  locallyLipschitzOn_univ.mp (hf.locallyLipschitzOn convex_univ)

/-- On a compact convex subset of a finite-dimensional real normed space, every piecewise-linear
map is uniformly continuous. -/
theorem IsPLOn.uniformContinuousOn_of_isCompact_of_finiteDimensional
    [FiniteDimensional ℝ E] {f : E → F} {s : Set E} (hf : IsPLOn f s)
    (hcompact : IsCompact s) (hconv : Convex ℝ s) : UniformContinuousOn f s := by
  obtain ⟨K, hlip⟩ := hf.exists_lipschitzOnWith_of_isCompact hcompact hconv
  exact hlip.uniformContinuousOn

end LipschitzBounds

section HomogeneousUniqueness

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Two positively homogeneous maps `L₁, L₂ : E → F` that both represent the local germ
`f y = f x + L (y - x)` near `x` coincide everywhere on `E`. -/
theorem eq_of_positivelyHomogeneous_of_eventually_eq_add {f : E → F} {x : E} {L₁ L₂ : E → F}
    (hL₁ : ∀ c : ℝ, 0 ≤ c → ∀ v, L₁ (c • v) = c • L₁ v)
    (hL₂ : ∀ c : ℝ, 0 ≤ c → ∀ v, L₂ (c • v) = c • L₂ v)
    (hf₁ : ∀ᶠ y in 𝓝 x, f y = f x + L₁ (y - x))
    (hf₂ : ∀ᶠ y in 𝓝 x, f y = f x + L₂ (y - x)) : L₁ = L₂ := by
  funext v
  have hlim : Tendsto (fun c : ℝ ↦ x + c • v) (𝓝 0) (𝓝 x) :=
    (by fun_prop : Continuous fun c : ℝ ↦ x + c • v).tendsto' 0 x (by simp)
  have hev : ∀ᶠ c in 𝓝[>] (0 : ℝ),
      f (x + c • v) = f x + L₁ (c • v) ∧ f (x + c • v) = f x + L₂ (c • v) := by
    filter_upwards [(hlim.eventually (hf₁.and hf₂)).filter_mono nhdsWithin_le_nhds] with c hc
    simpa [add_sub_cancel_left] using hc
  obtain ⟨c, ⟨hc₁, hc₂⟩, hcpos⟩ :=
    (hev.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hsmul : c • L₁ v = c • L₂ v := by
    apply add_left_cancel (a := f x)
    rw [← hL₁ c hcpos.le v, ← hL₂ c hcpos.le v, ← hc₁, ← hc₂]
  exact smul_right_injective F hcpos.ne' hsmul

end HomogeneousUniqueness

section ConicalGerm

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  {f : E → F} {s : Set E} {x : E}

/-- If `f` is piecewise linear within a neighbourhood `s ∈ 𝓝 x` at `x`, there exists a unique
positively homogeneous map `L : E → F` satisfying `f y = f x + L (y - x)` for all `y` near `x`. -/
theorem IsPLWithinAt.existsUnique_positivelyHomogeneous_eventually_eq_add
    (hf : IsPLWithinAt f s x) (hs : s ∈ 𝓝 x) :
    ∃! L : E → F, (∀ c : ℝ, 0 ≤ c → ∀ v, L (c • v) = c • L v) ∧
      ∀ᶠ y in 𝓝 x, f y = f x + L (y - x) := by
  obtain ⟨L, -, hLhom, hfL⟩ := hf.exists_eventually_eq_add_homogeneous hs
  exact ⟨L, ⟨hLhom, hfL⟩, fun L' ⟨hL'hom, hfL'⟩ ↦
    eq_of_positivelyHomogeneous_of_eventually_eq_add hL'hom hLhom hfL' hfL⟩

/-- The canonical positively homogeneous conical germ `E → F` of a map `f` that is piecewise
linear within a neighbourhood `s ∈ 𝓝 x` at `x`. -/
noncomputable def IsPLWithinAt.conicalGerm (hf : IsPLWithinAt f s x) (hs : s ∈ 𝓝 x) : E → F :=
  (hf.exists_eventually_eq_add_homogeneous hs).choose

/-- Explicit definition of `TauCeti.IsPLWithinAt.conicalGerm`. -/
theorem IsPLWithinAt.conicalGerm_def (hf : IsPLWithinAt f s x) (hs : s ∈ 𝓝 x) :
    hf.conicalGerm hs = (hf.exists_eventually_eq_add_homogeneous hs).choose :=
  (rfl)

/-- The conical germ of `f` at an interior point is globally piecewise affine on `E`. -/
theorem IsPLWithinAt.isPiecewiseAffineOn_conicalGerm (hf : IsPLWithinAt f s x) (hs : s ∈ 𝓝 x) :
    IsPiecewiseAffineOn (hf.conicalGerm hs) univ :=
  (hf.exists_eventually_eq_add_homogeneous hs).choose_spec.1

/-- The conical germ of `f` at an interior point is globally piecewise linear on `E`. -/
theorem IsPLWithinAt.isPLOn_conicalGerm (hf : IsPLWithinAt f s x) (hs : s ∈ 𝓝 x) :
    IsPLOn (hf.conicalGerm hs) univ :=
  (hf.isPiecewiseAffineOn_conicalGerm hs).isPLOn

/-- The conical germ of `f` at an interior point is continuous on `E`. -/
theorem IsPLWithinAt.continuous_conicalGerm (hf : IsPLWithinAt f s x) (hs : s ∈ 𝓝 x) :
    Continuous (hf.conicalGerm hs) :=
  continuousOn_univ.mp (hf.isPiecewiseAffineOn_conicalGerm hs).continuousOn

/-- Positive homogeneity of the conical germ: `conicalGerm (c • v) = c • conicalGerm v` for
`0 ≤ c`. -/
theorem IsPLWithinAt.conicalGerm_smul (hf : IsPLWithinAt f s x) (hs : s ∈ 𝓝 x)
    {c : ℝ} (hc : 0 ≤ c) (v : E) :
    hf.conicalGerm hs (c • v) = c • hf.conicalGerm hs v :=
  (hf.exists_eventually_eq_add_homogeneous hs).choose_spec.2.1 c hc v

/-- The canonical conical germ `hf.conicalGerm hs` vanishes at `0`. -/
@[simp, grind =]
theorem IsPLWithinAt.conicalGerm_zero (hf : IsPLWithinAt f s x) (hs : s ∈ 𝓝 x) :
    hf.conicalGerm hs 0 = 0 := by
  simpa using hf.conicalGerm_smul hs le_rfl (0 : E)

/-- Near `x`, `f y` equals `f x + hf.conicalGerm hs (y - x)`. -/
theorem IsPLWithinAt.eventually_eq_add_conicalGerm (hf : IsPLWithinAt f s x) (hs : s ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, f y = f x + hf.conicalGerm hs (y - x) :=
  (hf.exists_eventually_eq_add_homogeneous hs).choose_spec.2.2

/-- Characterization of `TauCeti.IsPLWithinAt.conicalGerm` as the unique positively homogeneous
first-order germ of `f` at `x`. -/
theorem IsPLWithinAt.conicalGerm_eq_iff (hf : IsPLWithinAt f s x) (hs : s ∈ 𝓝 x) {L : E → F} :
    L = hf.conicalGerm hs ↔
      (∀ c : ℝ, 0 ≤ c → ∀ v, L (c • v) = c • L v) ∧ ∀ᶠ y in 𝓝 x, f y = f x + L (y - x) := by
  refine ⟨?_, fun ⟨hLhom, hfL⟩ ↦
    eq_of_positivelyHomogeneous_of_eventually_eq_add hLhom
      (fun c hc v ↦ hf.conicalGerm_smul (c := c) hs hc v)
      hfL (hf.eventually_eq_add_conicalGerm hs)⟩
  rintro rfl
  exact ⟨fun c hc v ↦ hf.conicalGerm_smul (c := c) hs hc v, hf.eventually_eq_add_conicalGerm hs⟩

/-- Two piecewise-linear germs at `x` whose underlying maps agree near `x` have identical conical
germs. -/
theorem IsPLWithinAt.conicalGerm_congr {g : E → F} {t : Set E}
    (hf : IsPLWithinAt f s x) (hs : s ∈ 𝓝 x)
    (hg : IsPLWithinAt g t x) (ht : t ∈ 𝓝 x) (hfg : f =ᶠ[𝓝 x] g) :
    hf.conicalGerm hs = hg.conicalGerm ht := by
  rw [hg.conicalGerm_eq_iff ht]
  refine ⟨fun c hc v ↦ hf.conicalGerm_smul (c := c) hs hc v, ?_⟩
  have hfx : f x = g x := hfg.self_of_nhds
  filter_upwards [hfg, hf.eventually_eq_add_conicalGerm hs] with y hfy hy
  rw [← hfy, ← hfx, hy]

/-- If `f` is injective on a neighbourhood of `x`, its conical germ at `x` is injective on `E`. -/
theorem IsPLWithinAt.injective_conicalGerm (hf : IsPLWithinAt f s x) (hs : s ∈ 𝓝 x)
    {D : Set E} (hD : D ∈ 𝓝 x) (hinj : InjOn f D) :
    Function.Injective (hf.conicalGerm hs) :=
  injective_of_eventually_eq_add (fun c hc v ↦ hf.conicalGerm_smul (c := c) hs hc v)
    (hf.eventually_eq_add_conicalGerm hs) hD hinj

/-- Along every direction `v : E`, `f (x + t • v)` equals `f x + t • hf.conicalGerm hs v` on a
half-open ray interval `[0, δ)` with `δ > 0`. -/
theorem IsPLWithinAt.exists_pos_forall_Ico_apply_add_smul
    (hf : IsPLWithinAt f s x) (hs : s ∈ 𝓝 x) (v : E) :
    ∃ δ > 0, ∀ t ∈ Ico (0 : ℝ) δ, f (x + t • v) = f x + t • hf.conicalGerm hs v := by
  have hlim : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 0) (𝓝 x) :=
    (by fun_prop : Continuous fun t : ℝ ↦ x + t • v).tendsto' 0 x (by simp)
  obtain ⟨δ, hδ, hmem⟩ :=
    Metric.eventually_nhds_iff.mp (hlim.eventually (hf.eventually_eq_add_conicalGerm hs))
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have hdist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2
  have hval := hmem hdist
  simpa [add_sub_cancel_left, hf.conicalGerm_smul hs ht.1 v] using hval

/-- Along every direction `v : E`, the right-hand directional difference quotient
`t ↦ t⁻¹ • (f (x + t • v) - f x)` is eventually constant and equal to `hf.conicalGerm hs v`
on `𝓝[>] 0`. -/
theorem IsPLWithinAt.eventuallyEq_nhdsGT_inv_smul_sub
    (hf : IsPLWithinAt f s x) (hs : s ∈ 𝓝 x) (v : E) :
    (fun t : ℝ ↦ t⁻¹ • (f (x + t • v) - f x)) =ᶠ[𝓝[>] (0 : ℝ)]
      Function.const ℝ (hf.conicalGerm hs v) := by
  obtain ⟨δ, hδ, hray⟩ := hf.exists_pos_forall_Ico_apply_add_smul hs v
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  have hval := hray t ⟨ht.1.le, ht.2⟩
  rw [Function.const_apply, hval, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht.1.ne',
    one_smul]

/-- Along every direction `v : E`, the one-sided directional derivative of `f` at `x` along
`𝓝[>] 0` exists and equals `hf.conicalGerm hs v`. -/
theorem IsPLWithinAt.tendsto_nhdsGT_inv_smul_sub
    (hf : IsPLWithinAt f s x) (hs : s ∈ 𝓝 x) (v : E) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t • v) - f x)) (𝓝[>] (0 : ℝ))
      (𝓝 (hf.conicalGerm hs v)) :=
  tendsto_const_nhds.congr' (hf.eventuallyEq_nhdsGT_inv_smul_sub hs v).symm

/-- A map `f` that is piecewise linear within `s ∈ 𝓝 x` at `x` agrees near `x` with a continuous
affine map if and only if its conical germ `hf.conicalGerm hs` equals a continuous linear map. -/
theorem IsPLWithinAt.exists_eventuallyEq_continuousAffineMap_iff_conicalGerm_linear
    (hf : IsPLWithinAt f s x) (hs : s ∈ 𝓝 x) :
    (∃ A : E →ᴬ[ℝ] F, f =ᶠ[𝓝 x] A) ↔ ∃ T : E →L[ℝ] F, hf.conicalGerm hs = T := by
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨A.contLinear,
      ((hf.conicalGerm_eq_iff hs).mpr ⟨fun c _ v ↦ map_smul A.contLinear c v, ?_⟩).symm⟩
    have hfx : f x = A x := hA.self_of_nhds
    filter_upwards [hA] with y hy
    have hlin := A.contLinear_apply_vsub y x
    rw [vsub_eq_sub, vsub_eq_sub] at hlin
    rw [hy, hfx, hlin, add_sub_cancel]
  · rintro ⟨T, hT⟩
    refine ⟨T.toContinuousAffineMap + ContinuousAffineMap.const ℝ E (f x - T x), ?_⟩
    filter_upwards [hf.eventually_eq_add_conicalGerm hs] with y hy
    rw [hy, hT]
    simp only [ContinuousAffineMap.add_apply, ContinuousLinearMap.coe_toContinuousAffineMap,
      ContinuousAffineMap.coe_const, Function.const_apply, map_sub]
    abel

end ConicalGerm

section Examples

/-- Example on `ℝ` illustrating `lipschitzOnWith_univ_sup_of_isConvexPolyhedron_cover`: the
two-cell polyhedral cover `(-∞, 0]` and `[0, ∞)` yields `LipschitzOnWith 1 abs univ` with the
sharp max-norm constant `1`. -/
theorem lipschitzOnWith_one_abs_univ : LipschitzOnWith 1 (abs : ℝ → ℝ) univ := by
  let C : Bool → Set ℝ := fun b ↦ cond b (Iic (0 : ℝ)) (Ici (0 : ℝ))
  let A : Bool → (ℝ →ᴬ[ℝ] ℝ) := fun b ↦
    cond b (-(ContinuousLinearMap.id ℝ ℝ)).toContinuousAffineMap
      (ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap
  have hC : ∀ b, IsConvexPolyhedron (C b) := by
    rintro (_ | _)
    · have hset : Ici (0 : ℝ) = {x : ℝ | (-(ContinuousAffineMap.id ℝ ℝ)) x ≤ 0} := by
        ext x
        simp
      rw [show C false = Ici (0 : ℝ) from rfl, hset]
      exact isConvexPolyhedron_setOf_le (-(ContinuousAffineMap.id ℝ ℝ))
    · have hset : Iic (0 : ℝ) = {x : ℝ | (ContinuousAffineMap.id ℝ ℝ) x ≤ 0} := by
        ext x
        simp
      rw [show C true = Iic (0 : ℝ) from rfl, hset]
      exact isConvexPolyhedron_setOf_le (ContinuousAffineMap.id ℝ ℝ)
  have hcov : (univ : Set ℝ) ⊆ ⋃ b, C b := fun x _ ↦ by
    rcases le_total x 0 with hx | hx
    · exact mem_iUnion.mpr ⟨true, hx⟩
    · exact mem_iUnion.mpr ⟨false, hx⟩
  have heq : ∀ b, EqOn (abs : ℝ → ℝ) (A b) (univ ∩ C b) := by
    rintro (_ | _) x ⟨-, hx⟩
    · exact abs_of_nonneg (mem_Ici.mp hx)
    · simpa [A, C] using abs_of_nonpos (mem_Iic.mp hx)
  have hsup : (Finset.univ.sup fun b : Bool ↦ ‖(A b).contLinear‖₊) = 1 := by
    apply le_antisymm
    · refine Finset.sup_le fun b _ ↦ ?_
      cases b <;> simp [A, ContinuousLinearMap.nnNorm_id]
    · simp [A, ContinuousLinearMap.nnNorm_id]
  have hlip := lipschitzOnWith_univ_sup_of_isConvexPolyhedron_cover convex_univ hC hcov heq
  rwa [hsup] at hlip

/-- On `ℝ` at `x = 0`, the conical germ of `abs` equals `abs` itself. -/
theorem conicalGerm_abs_zero :
    ((isPLOn_abs univ).isPLWithinAt (mem_univ (0 : ℝ))).conicalGerm univ_mem = abs := by
  symm
  rw [IsPLWithinAt.conicalGerm_eq_iff]
  refine ⟨fun c hc v ↦ ?_, Eventually.of_forall fun y ↦ by simp⟩
  rw [smul_eq_mul, smul_eq_mul, abs_mul, abs_of_nonneg hc]

/-- On `ℝ`, the conical germ of `abs` at `0` evaluates to `1` at both `1` and `-1`, hence equals
no continuous linear map `ℝ →L[ℝ] ℝ` (and `abs` agrees with no continuous affine map on any
neighbourhood of `0`). -/
theorem not_exists_continuousLinearMap_eq_conicalGerm_abs_zero :
    let hf := (isPLOn_abs univ).isPLWithinAt (mem_univ (0 : ℝ))
    hf.conicalGerm univ_mem 1 = 1 ∧
      hf.conicalGerm univ_mem (-1) = 1 ∧
      (¬∃ T : ℝ →L[ℝ] ℝ, hf.conicalGerm univ_mem = T) ∧
      (¬∃ A : ℝ →ᴬ[ℝ] ℝ, (abs : ℝ → ℝ) =ᶠ[𝓝 (0 : ℝ)] A) := by
  intro hf
  have h1 : hf.conicalGerm univ_mem 1 = 1 := by
    rw [conicalGerm_abs_zero]
    norm_num
  have hneg1 : hf.conicalGerm univ_mem (-1) = 1 := by
    rw [conicalGerm_abs_zero]
    norm_num
  have hnoL : ¬∃ T : ℝ →L[ℝ] ℝ, hf.conicalGerm univ_mem = T := by
    rintro ⟨T, hT⟩
    have hp := congrFun hT 1
    have hn := congrFun hT (-1)
    rw [h1] at hp
    rw [hneg1, map_neg, ← hp] at hn
    norm_num at hn
  refine ⟨h1, hneg1, hnoL, ?_⟩
  rwa [hf.exists_eventuallyEq_continuousAffineMap_iff_conicalGerm_linear univ_mem]

end Examples

end TauCeti
