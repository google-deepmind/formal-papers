module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.DolbeaultForm

import Mathlib.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Complex.HolomorphicFunctions.Bounded
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# Normal-Family Compactness and Exhaustion Limits for $\bar\partial_0$

Reusable multivariable Montel compactness and exhaustion-limit infrastructure for scalar
`∂̄_0`-solutions (`Complex.IsDbar0SolutionOn`) on open subsets of `EuclideanSpace ℂ (Fin n)`,
supporting the Lieb–Range exhaustion-kernel normal-family theorem
(`Complex.range_exhaustionKernel_normalFamily`).

## Main declarations

* `Complex.norm_toLp_singleOrderEmb`: identification of the Euclidean vector norm of the
  `(0, 1)`-coefficient tuple `j ↦ f (singleOrderEmb j) ζ` with `dolbeaultPointwiseNorm f ζ`.
* `Complex.differentiableOn_sub_of_isDbar0SolutionOn`: the difference of two `∂̄_0`-solutions
  with the same right-hand side on an open set is holomorphic.
* `Complex.isDbar0SolutionOn_add_of_differentiableOn`: adding a holomorphic function on an open
  set preserves `IsDbar0SolutionOn`.
* `Complex.exists_subseq_tendstoUniformlyOn_of_bounded_holomorphic`: multivariable Montel
  subsequence extraction on a relatively compact open subset via
  `TauCeti.BoundedHolomorphicFunctions.isCompactOperator_restrict_of_isCompact_closure`.
* `Complex.exists_isDbar0SolutionOn_exhaustion_limit`: diagonal normal-family exhaustion theorem
  producing a global bounded `∂̄_0`-solution on `Ω = ⋃ k, D k` from uniformly bounded solutions on
  an increasing relatively compact open exhaustion `D k`.
-/

@[expose] public section

open Bornology BoundedContinuousFunction Filter Finset Metric Set TauCeti TopologicalSpace
open scoped ComplexConjugate Topology

namespace Complex

section DbarHolomorphicBridge

variable {n : ℕ}

/-- The Euclidean `ℓ²` norm of the `(0, 1)`-form coefficient vector
`j ↦ f (singleOrderEmb j) ζ` equals `dolbeaultPointwiseNorm f ζ`. -/
theorem norm_toLp_singleOrderEmb (f : DolbeaultForm n 1) (ζ : EuclideanSpace ℂ (Fin n)) :
    ‖(WithLp.toLp 2 fun j : Fin n ↦ f (singleOrderEmb j) ζ : EuclideanSpace ℂ (Fin n))‖ =
      dolbeaultPointwiseNorm f ζ := by
  rw [EuclideanSpace.norm_eq, dolbeaultPointwiseNorm_def]
  congr 1
  exact Finset.sum_bij (fun j _ ↦ singleOrderEmb j) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ singleOrderEmb_injective n h)
    (fun I _ ↦ ⟨I 0, Finset.mem_univ _, singleOrderEmb_apply_zero I⟩)
    (fun _ _ ↦ rfl)

/-- Monotonicity of `Complex.IsDbar0SolutionOn` under restriction to a smaller subset. -/
theorem IsDbar0SolutionOn.mono {U₁ U₂ : Set (EuclideanSpace ℂ (Fin n))}
    {f : DolbeaultForm n 1} {u : EuclideanSpace ℂ (Fin n) → ℂ}
    (hu : IsDbar0SolutionOn U₂ f u) (hsub : U₁ ⊆ U₂) :
    IsDbar0SolutionOn U₁ f u :=
  ⟨hu.1.mono hsub, fun I z hz ↦ hu.2 I z (hsub hz)⟩

/-- On an open set `U ⊆ ℂ^n`, the difference of two solutions of `∂̄_0 · = f` is holomorphic. -/
theorem differentiableOn_sub_of_isDbar0SolutionOn {U : Set (EuclideanSpace ℂ (Fin n))}
    (hU : IsOpen U) {f : DolbeaultForm n 1} {u v : EuclideanSpace ℂ (Fin n) → ℂ}
    (hu : IsDbar0SolutionOn U f u) (hv : IsDbar0SolutionOn U f v) :
    DifferentiableOn ℂ (u - v) U := by
  intro z hz
  have hu_at : DifferentiableAt ℝ u z := hu.1.differentiableAt (hU.mem_nhds hz)
  have hv_at : DifferentiableAt ℝ v z := hv.1.differentiableAt (hU.mem_nhds hz)
  have huv_at : DifferentiableAt ℝ (u - v) z := hu_at.sub hv_at
  refine ((TauCeti.differentiableAt_iff_conjWirtingerDeriv_eq_zero huv_at).mpr
    ?_).differentiableWithinAt
  ext w
  have hw : w =
      ∑ j : Fin n, w.ofLp j • (EuclideanSpace.single j (1 : ℂ) : EuclideanSpace ℂ (Fin n)) := by
    ext k
    simp [Pi.single_apply]
  rw [hw, map_sum, zero_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [map_smulₛₗ]
  have hsub_eq : u - v = u + (-1 : ℂ) • v := by ext y; simp [sub_eq_add_neg]
  have hdbar_zero :
      TauCeti.conjWirtingerDeriv (u - v) z (EuclideanSpace.single j (1 : ℂ)) = 0 := by
    rw [← dbarCoord_def, hsub_eq, dbarCoord_add hu_at (hv_at.const_smul (-1 : ℂ)),
      dbarCoord_const_smul]
    have hu_eq : dbarCoord u j z = f (singleOrderEmb j) z := hu.2 (singleOrderEmb j) z hz
    have hv_eq : dbarCoord v j z = f (singleOrderEmb j) z := hv.2 (singleOrderEmb j) z hz
    rw [hu_eq, hv_eq]
    ring
  rw [hdbar_zero, smul_zero]

/-- On an open set `U ⊆ ℂ^n`, adding a holomorphic function preserves `IsDbar0SolutionOn U f`. -/
theorem isDbar0SolutionOn_add_of_differentiableOn {U : Set (EuclideanSpace ℂ (Fin n))}
    (hU : IsOpen U) {f : DolbeaultForm n 1} {u g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hu : IsDbar0SolutionOn U f u) (hg : DifferentiableOn ℂ g U) :
    IsDbar0SolutionOn U f (u + g) := by
  have hg_sol : IsDbar0SolutionOn U 0 g := by
    refine ⟨hg.restrictScalars ℝ, fun I z hz ↦ ?_⟩
    rw [dbar0_apply, dbarCoord_def,
      (hg.differentiableAt (hU.mem_nhds hz)).conjWirtingerDeriv_eq_zero]
    rfl
  simpa using hu.add hU hg_sol

end DbarHolomorphicBridge

section MultivariableMontel

/-- **Multivariable Montel extraction on a relatively compact open subset**: any uniformly bounded
sequence of holomorphic functions on an open subset `U` of a complex normed space `V` has a
subsequence converging uniformly on any open subset `U'` with compact closure `closure U' ⊆ U`
to a holomorphic function on `U'`. -/
theorem exists_subseq_tendstoUniformlyOn_of_bounded_holomorphic
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {U' U : Set V} (hU'_open : IsOpen U') (hU_open : IsOpen U)
    (hU'_cpt : IsCompact (closure U')) (hU'U : closure U' ⊆ U)
    {B : ℝ} {h : ℕ → V → ℂ}
    (hh_holo : ∀ r, DifferentiableOn ℂ (h r) U)
    (hh_bdd : ∀ r, ∀ z ∈ U, ‖h r z‖ ≤ B) :
    ∃ (ψ : ℕ → ℕ) (g : V → ℂ), StrictMono ψ ∧ DifferentiableOn ℂ g U' ∧
      TendstoUniformlyOn (fun r ↦ h (ψ r)) g atTop U' := by
  let Uo : Opens V := ⟨U, hU_open⟩
  let U'o : Opens V := ⟨U', hU'_open⟩
  have hle : U'o ≤ Uo := subset_closure.trans hU'U
  let B' : ℝ := max B 0
  have hB'_nn : 0 ≤ B' := le_max_right B 0
  let T : TauCeti.boundedHolomorphicFunctions ℂ Uo →L[ℂ]
      TauCeti.boundedHolomorphicFunctions ℂ U'o :=
    TauCeti.BoundedHolomorphicFunctions.restrict (E := ℂ) hle
  have hT_cpt : IsCompactOperator T :=
    TauCeti.BoundedHolomorphicFunctions.isCompactOperator_restrict_of_isCompact_closure
      (U' := U'o) (U := Uo) hU'_cpt hU'U
  let H : ℕ → TauCeti.boundedHolomorphicFunctions ℂ Uo := fun r ↦
    TauCeti.BoundedHolomorphicFunctions.of Uo (h r) (hh_holo r) B'
      fun z hz ↦ (hh_bdd r z hz).trans (le_max_left B 0)
  have hH_mem : ∀ r, H r ∈ Metric.closedBall (0 : TauCeti.boundedHolomorphicFunctions ℂ Uo) B' := by
    intro r
    rw [mem_closedBall_zero_iff]
    change ‖(H r : Uo →ᵇ ℂ)‖ ≤ B'
    refine (BoundedContinuousFunction.norm_le hB'_nn).mpr fun z ↦ ?_
    dsimp only [H]
    rw [TauCeti.BoundedHolomorphicFunctions.of_apply]
    exact (hh_bdd r z.val z.property).trans (le_max_left B 0)
  have hK_cpt : IsCompact (closure (T '' Metric.closedBall 0 B')) :=
    hT_cpt.isCompact_closure_image_closedBall B'
  obtain ⟨g_bdd, -, ψ, hψ, hlim⟩ := hK_cpt.tendsto_subseq
    (x := fun r ↦ T (H r)) (fun r ↦ subset_closure ⟨H r, hH_mem r, rfl⟩)
  let g : V → ℂ := TauCeti.BoundedHolomorphicFunctions.extend g_bdd
  refine ⟨ψ, g, hψ, TauCeti.BoundedHolomorphicFunctions.differentiableOn_extend g_bdd, ?_⟩
  have hlim_bcf :
      Tendsto (fun r ↦ ((T (H (ψ r)) : TauCeti.boundedHolomorphicFunctions ℂ U'o) : U'o →ᵇ ℂ))
        atTop (𝓝 (g_bdd : U'o →ᵇ ℂ)) :=
    continuous_subtypeVal.continuousAt.tendsto.comp hlim
  have hunif : TendstoUniformly
      (fun r (z : U'o) ↦ ((T (H (ψ r)) : U'o →ᵇ ℂ) z)) (g_bdd : U'o →ᵇ ℂ) atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim_bcf
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  have hL : (fun r (z : U'o) ↦ h (ψ r) z.val) =
      fun r (z : U'o) ↦ ((T (H (ψ r)) : U'o →ᵇ ℂ) z) := by
    funext r z
    exact ((TauCeti.BoundedHolomorphicFunctions.restrict_apply hle (H (ψ r)) z).trans
      (TauCeti.BoundedHolomorphicFunctions.of_apply _ _ _ _ _)).symm
  have hR : (g ∘ (Subtype.val : U'o → V)) = (g_bdd : U'o →ᵇ ℂ) := by
    funext z
    exact TauCeti.BoundedHolomorphicFunctions.extend_apply g_bdd z
  exact (hL.symm ▸ hR.symm ▸ hunif : TendstoUniformly (fun r (z : U') ↦ h (ψ r) z.val)
    (g ∘ (Subtype.val : U' → V)) atTop)

/-- **Diagonal Normal-Family Exhaustion Limit for `∂̄_0`**: if
`D : ℕ → Set (EuclideanSpace ℂ (Fin n))` is an increasing relatively compact open exhaustion of
`Ω = ⋃ k, D k` and `u k` solves `IsDbar0SolutionOn (D k) f` with uniform sup-norm bound
`‖u k z‖ ≤ M` on `D k`, then there exists a global solution `u_lim` of `IsDbar0SolutionOn Ω f`
satisfying `‖u_lim z‖ ≤ M` for all `z ∈ Ω`. -/
theorem exists_isDbar0SolutionOn_exhaustion_limit {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {D : ℕ → Set (EuclideanSpace ℂ (Fin n))}
    (hD_open : ∀ k, IsOpen (D k))
    (hD_bdd : ∀ k, Bornology.IsBounded (D k))
    (hcl : ∀ k, closure (D k) ⊆ Ω)
    (hmono : Monotone D)
    (hiU : (⋃ k, D k) = Ω)
    {f : DolbeaultForm n 1}
    {u : ℕ → EuclideanSpace ℂ (Fin n) → ℂ}
    (hu_sol : ∀ k, IsDbar0SolutionOn (D k) f (u k))
    {M : ℝ} (hu_bdd : ∀ k, ∀ z ∈ D k, ‖u k z‖ ≤ M) :
    ∃ u_lim : EuclideanSpace ℂ (Fin n) → ℂ,
      IsDbar0SolutionOn Ω f u_lim ∧ ∀ z ∈ Ω, ‖u_lim z‖ ≤ M := by
  have hcover : ∀ j, ∃ l₀ : ℕ, j ≤ l₀ ∧ closure (D j) ⊆ D l₀ := by
    intro j
    have hsub_u : closure (D j) ⊆ ⋃ k, D k := (hcl j).trans hiU.symm.subset
    obtain ⟨s, hs⟩ := (hD_bdd j).isCompact_closure.elim_finite_subcover D hD_open hsub_u
    refine ⟨max j (s.sup id), le_max_left _ _, fun z hz ↦ ?_⟩
    obtain ⟨k, hk_s, hzk⟩ := mem_iUnion₂.mp (hs hz)
    have hk_le : k ≤ max j (s.sup id) :=
      (Finset.le_sup (f := id) hk_s).trans (le_max_right _ _)
    exact hmono hk_le hzk
  choose l hl_ge hl_sub using hcover
  have hstep : ∀ (j : ℕ) (α : ℕ → ℕ), StrictMono α →
      ∃ (θ : ℕ → ℕ) (g : EuclideanSpace ℂ (Fin n) → ℂ),
        StrictMono θ ∧ DifferentiableOn ℂ g (D j) ∧
        TendstoUniformlyOn (fun r ↦ u (α (θ r)) - u (l j)) g atTop (D j) := by
    intro j α hα
    let α' : ℕ → ℕ := fun r ↦ α (r + l j)
    have hα'_ge : ∀ r, l j ≤ α' r := fun r ↦
      (Nat.le_add_left (l j) r).trans (hα.id_le (r + l j))
    have hh_holo : ∀ r, DifferentiableOn ℂ (u (α' r) - u (l j)) (D (l j)) := fun r ↦
      differentiableOn_sub_of_isDbar0SolutionOn (hD_open (l j))
        ((hu_sol (α' r)).mono (hmono (hα'_ge r))) (hu_sol (l j))
    have hh_bdd : ∀ r, ∀ z ∈ D (l j), ‖(u (α' r) - u (l j)) z‖ ≤ 2 * M := fun r z hz ↦ by
      change ‖u (α' r) z - u (l j) z‖ ≤ 2 * M
      calc ‖u (α' r) z - u (l j) z‖ ≤ ‖u (α' r) z‖ + ‖u (l j) z‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add (hu_bdd (α' r) z (hmono (hα'_ge r) hz)) (hu_bdd (l j) z hz)
        _ = 2 * M := by ring
    obtain ⟨ψ, g, hψ, hg_holo, hg_unif⟩ :=
      exists_subseq_tendstoUniformlyOn_of_bounded_holomorphic (hD_open j) (hD_open (l j))
        (hD_bdd j).isCompact_closure (hl_sub j) hh_holo hh_bdd
    refine ⟨fun r ↦ ψ r + l j, g, ?_, hg_holo, hg_unif⟩
    intro a b hab
    exact Nat.add_lt_add_right (hψ hab) (l j)
  let stepθ : (j : ℕ) → (α : ℕ → ℕ) → StrictMono α → ℕ → ℕ :=
    fun j α hα ↦ Classical.choose (hstep j α hα)
  let stepg : (j : ℕ) → (α : ℕ → ℕ) → StrictMono α → EuclideanSpace ℂ (Fin n) → ℂ :=
    fun j α hα ↦ Classical.choose (Classical.choose_spec (hstep j α hα))
  have hstep_spec : ∀ j α (hα : StrictMono α),
      StrictMono (stepθ j α hα) ∧ DifferentiableOn ℂ (stepg j α hα) (D j) ∧
      TendstoUniformlyOn (fun r ↦ u (α (stepθ j α hα r)) - u (l j))
        (stepg j α hα) atTop (D j) :=
    fun j α hα ↦ Classical.choose_spec (Classical.choose_spec (hstep j α hα))
  let seq : ℕ → { α : ℕ → ℕ // StrictMono α } := Nat.rec
    ⟨stepθ 0 id strictMono_id, (hstep_spec 0 id strictMono_id).1⟩
    fun j prev ↦ ⟨prev.val ∘ stepθ (j + 1) prev.val prev.property,
      prev.property.comp (hstep_spec (j + 1) prev.val prev.property).1⟩
  let φ : ℕ → ℕ → ℕ := fun j ↦ (seq j).val
  have hφ_strict : ∀ j, StrictMono (φ j) := fun j ↦ (seq j).property
  have hφ_step : ∀ j, ∃ θ : ℕ → ℕ, StrictMono θ ∧ φ (j + 1) = φ j ∘ θ := fun j ↦
    ⟨stepθ (j + 1) (seq j).val (seq j).property, (hstep_spec (j +
        1) (seq j).val (seq j).property).1, rfl⟩
  let g : ℕ → EuclideanSpace ℂ (Fin n) → ℂ := fun j ↦ match j with
    | 0 => stepg 0 id strictMono_id
    | j + 1 => stepg (j + 1) (seq j).val (seq j).property
  have hg_holo : ∀ j, DifferentiableOn ℂ (g j) (D j) := fun j ↦ by
    cases j with
    | zero => exact (hstep_spec 0 id strictMono_id).2.1
    | succ j => exact (hstep_spec (j + 1) (seq j).val (seq j).property).2.1
  have hg_unif : ∀ j, TendstoUniformlyOn (fun r ↦ u (φ j r) - u (l j)) (g j) atTop (D j) := by
    intro j
    cases j with
    | zero => exact (hstep_spec 0 id strictMono_id).2.2
    | succ j => exact (hstep_spec (j + 1) (seq j).val (seq j).property).2.2
  have hsub_add : ∀ j d, ∃ η : ℕ → ℕ, StrictMono η ∧ φ (j + d) = φ j ∘ η := by
    intro j d
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨η, hη, hEq⟩ := ih
      obtain ⟨θ, hθ, hEq'⟩ := hφ_step (j + d)
      exact ⟨η ∘ θ, hη.comp hθ, by rw [← Nat.add_assoc, hEq', hEq]; rfl⟩
  let k : ℕ → ℕ := fun r ↦ φ r r
  have hdiag_mem : ∀ j r, j ≤ r → ∃ m, r ≤ m ∧ k r = φ j m := by
    intro j r hjr
    obtain ⟨η, hη, hEq⟩ := hsub_add j (r - j)
    rw [Nat.add_sub_cancel' hjr] at hEq
    exact ⟨η r, hη.id_le r, by dsimp only [k]; rw [hEq]; rfl⟩
  have hdiag_tendsto : ∀ j, ∀ z ∈ D j,
      Tendsto (fun r ↦ u (k r) z) atTop (𝓝 (u (l j) z + g j z)) := by
    intro j z hz
    have hdiff_j : Tendsto (fun m ↦ u (φ j m) z - u (l j) z) atTop (𝓝 (g j z)) :=
      (hg_unif j).tendsto_at hz
    have hdiff_k : Tendsto (fun r ↦ u (k r) z - u (l j) z) atTop (𝓝 (g j z)) := by
      rw [Metric.tendsto_atTop] at hdiff_j ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hdiff_j ε hε
      refine ⟨max j N, fun r hr ↦ ?_⟩
      obtain ⟨m, hrm, hkm⟩ := hdiag_mem j r ((le_max_left j N).trans hr)
      rw [hkm]
      exact hN m (((le_max_right j N).trans hr).trans hrm)
    simpa [add_comm, sub_add_cancel] using hdiff_k.add_const (u (l j) z)
  let u_lim : EuclideanSpace ℂ (Fin n) → ℂ := fun z ↦ limUnder atTop (fun r ↦ u (k r) z)
  have hu_lim_eqOn : ∀ j, EqOn u_lim (u (l j) + g j) (D j) := fun j z hz ↦
    (hdiag_tendsto j z hz).limUnder_eq
  have hu_lim_sol : IsDbar0SolutionOn Ω f u_lim := by
    have hpiece_sol : ∀ j, IsDbar0SolutionOn (D j) f (u (l j) + g j) := fun j ↦
      isDbar0SolutionOn_add_of_differentiableOn (hD_open j)
        ((hu_sol (l j)).mono (hmono (hl_ge j))) (hg_holo j)
    refine ⟨fun z hz ↦ ?_, fun I z hz ↦ ?_⟩
    · obtain ⟨j, hzj⟩ := mem_iUnion.mp (hiU.symm.subset hz)
      have hev : u_lim =ᶠ[𝓝 z] u (l j) + g j :=
        (hu_lim_eqOn j).eventuallyEq_of_mem ((hD_open j).mem_nhds hzj)
      have hdiff_at : DifferentiableAt ℝ u_lim z :=
        (hev.differentiableAt_iff).mpr
          ((hpiece_sol j).1.differentiableAt ((hD_open j).mem_nhds hzj))
      exact hdiff_at.differentiableWithinAt
    · obtain ⟨j, hzj⟩ := mem_iUnion.mp (hiU.symm.subset hz)
      have hev : u_lim =ᶠ[𝓝 z] u (l j) + g j :=
        (hu_lim_eqOn j).eventuallyEq_of_mem ((hD_open j).mem_nhds hzj)
      rw [dbar0_apply, dbarCoord_def, hev.conjWirtingerDeriv_eq, ← dbarCoord_def, ← dbar0_apply]
      exact (hpiece_sol j).2 I z hzj
  have hu_lim_bdd : ∀ z ∈ Ω, ‖u_lim z‖ ≤ M := by
    intro z hz
    obtain ⟨j, hzj⟩ := mem_iUnion.mp (hiU.symm.subset hz)
    have htz : Tendsto (fun r ↦ ‖u (k r) z‖) atTop (𝓝 ‖u_lim z‖) := by
      rw [hu_lim_eqOn j hzj]
      exact (hdiag_tendsto j z hzj).norm
    refine le_of_tendsto htz ?_
    filter_upwards [Filter.eventually_ge_atTop j] with r hr
    have hjk : j ≤ k r := hr.trans ((hφ_strict r).id_le r)
    exact hu_bdd (k r) z (hmono hjk hzj)
  exact ⟨u_lim, hu_lim_sol, hu_lim_bdd⟩

end MultivariableMontel

end Complex
