module

public import PaperLib.Dynamics.Flow.Fenichel.TubularSplitting

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Smooth Tubular Retraction along Approximate Center Fibers

Given a compact subset `K₀ ⊆ M₀` of a $d$-dimensional $C^r$ normally hyperbolic equilibrium
submanifold `M₀` ($1 \le r < \infty$) and a $C^\infty$ approximate spectral splitting
`S : SmoothFenichelSplitting F M₀ K₀`, this module constructs a $C^r$ tubular retraction
`π : V → M₀ ∩ V` on an open neighborhood `V ⊇ K₀` projecting along the smooth fiber subspaces
`ker (S.Pc x)`.

## Main declarations

* `PaperLib.Dynamics.TubularRetraction`: bundled $C^r$ tubular retraction `π : V → M₀ ∩ V`
  satisfying `S.Pc (π y) (y - π y) = 0`, `π x = x` on `M₀ ∩ V`, and `π (x + v) = x` on small
  fibers `v ∈ ker (S.Pc x)` over `x ∈ M₀ ∩ U₀`.
* `PaperLib.Dynamics.TubularRetraction.fderiv_ker`,
  `PaperLib.Dynamics.TubularRetraction.fderiv_tangent`,
  `PaperLib.Dynamics.TubularRetraction.fderiv_mul_one_sub_diff`,
  `PaperLib.Dynamics.TubularRetraction.norm_fderiv_sub_Pc_le`: differential identities and
  $O(\|S.Pc - S.exactPc\|)$ proximity estimate for `Dπ` along `K₀`.
* `PaperLib.Dynamics.exists_tubularRetraction`: existence of a $C^r$ tubular retraction by
  local implicit function theorem in submanifold charts and finite-cover gluing.

## References

* N. Fenichel, *Geometric singular perturbation theory for ordinary differential equations*,
  J. Differential Equations **31** (1979), 53–98, §IV–V.
* M. W. Hirsch, C. C. Pugh, and M. Shub, *Invariant Manifolds*, Lecture Notes in Mathematics
  **583**, Springer, 1977, Ch. 3–4.
-/

public section

namespace PaperLib.Dynamics

open Set Filter Topology Metric ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bundled $C^r$ tubular retraction `π : V → M₀ ∩ V` projecting onto `M₀` along the smooth fiber
bundle `x ↦ ker (S.Pc x)` over an open neighborhood `U₀ ⊇ K₀`. -/
structure TubularRetraction
    {F : E → E} {M₀ K₀ : Set E} (S : SmoothFenichelSplitting F M₀ K₀) (r : ℕ) where
  /-- Open tubular neighborhood of `K₀` inside `S.W`. -/
  V : Set E
  isOpen_V : IsOpen V
  V_subset_W : V ⊆ S.W
  /-- Smaller open neighborhood of `K₀` inside `V` with clean fiber retraction of radius `δ`. -/
  U₀ : Set E
  isOpen_U₀ : IsOpen U₀
  K₀_subset_U₀ : K₀ ⊆ U₀
  U₀_subset_V : U₀ ⊆ V
  /-- Uniform fiber radius over `M₀ ∩ U₀`. -/
  δ : ℝ
  δ_pos : 0 < δ
  /-- The $C^r$ tubular retraction map. -/
  π : E → E
  contDiff_π : ContDiffOn ℝ r π V
  mapsTo_M₀ : ∀ y ∈ V, π y ∈ M₀ ∩ V
  proj_eq_zero : ∀ y ∈ V, S.Pc (π y) (y - π y) = 0
  idem_on_M₀ : ∀ x ∈ M₀ ∩ V, π x = x
  retract_fiber : ∀ x ∈ M₀ ∩ U₀, ∀ v : E, S.Pc x v = 0 → ‖v‖ < δ →
    x + v ∈ V ∧ π (x + v) = x

namespace TubularRetraction

variable {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ}

/-- The differential `fderiv ℝ T.π x` annihilates the fiber `ker (S.Pc x)` for `x ∈ M₀ ∩ T.U₀`. -/
theorem fderiv_ker (T : TubularRetraction S r) (hr : 1 ≤ r)
    {x : E} (hx : x ∈ M₀ ∩ T.U₀) {v : E} (hv : S.Pc x v = 0) :
    fderiv ℝ T.π x v = 0 := by
  have hxV : x ∈ T.V := T.U₀_subset_V hx.2
  have hdiff : DifferentiableAt ℝ T.π x :=
    (T.contDiff_π.contDiffAt (T.isOpen_V.mem_nhds hxV)).differentiableAt (by positivity)
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hcomp : HasDerivAt (fun t : ℝ ↦ T.π (x + t • v)) (fderiv ℝ T.π x v) 0 := by
    have h1 : HasFDerivAt T.π (fderiv ℝ T.π x) (x + (0 : ℝ) • v) := by
      simpa using hdiff.hasFDerivAt
    exact h1.comp_hasDerivAt 0 hline
  have hev : (fun t : ℝ ↦ T.π (x + t • v)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ x := by
    have hcont : ContinuousAt (fun t : ℝ ↦ ‖t • v‖) 0 :=
      (continuous_id.smul continuous_const).norm.continuousAt
    have h0 : ‖(0 : ℝ) • v‖ < T.δ := by simpa using T.δ_pos
    filter_upwards [hcont.eventually (gt_mem_nhds h0)] with t ht
    have hPc_tv : S.Pc x (t • v) = 0 := by rw [map_smul, hv, smul_zero]
    exact (T.retract_fiber x hx (t • v) hPc_tv ht).2
  have hzero : HasDerivAt (fun t : ℝ ↦ T.π (x + t • v)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev
  exact hcomp.unique hzero

/-- The differential `fderiv ℝ T.π x` acts as the identity on the $C^1$ geometric tangent space
`T_x^{(1)} M₀` for `x ∈ M₀ ∩ T.U₀`. -/
theorem fderiv_tangent (T : TubularRetraction S r) (hr : 1 ≤ r)
    {x : E} (hx : x ∈ M₀ ∩ T.U₀)
    {v : E} (hv : v ∈ _root_.Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) M₀ x) :
    fderiv ℝ T.π x v = v := by
  have hxV : x ∈ T.V := T.U₀_subset_V hx.2
  have hdiff : DifferentiableAt ℝ T.π x :=
    (T.contDiff_π.contDiffAt (T.isOpen_V.mem_nhds hxV)).differentiableAt (by positivity)
  have hmem : v ∈ LinearMap.eqLocus (fderiv ℝ T.π x).toLinearMap LinearMap.id := by
    refine Submodule.span_le.mpr ?_ hv
    rintro w ⟨γ, hγ_cd, hγ0, hγM, hγ_d⟩
    have hγV : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ T.V :=
      hγ_cd.continuous.continuousAt.eventually (hγ0.symm ▸ T.isOpen_V.mem_nhds hxV)
    have heq : (T.π ∘ γ) =ᶠ[𝓝 (0 : ℝ)] γ := by
      filter_upwards [hγM, hγV] with t htM htV
      exact T.idem_on_M₀ (γ t) ⟨htM, htV⟩
    have h1 : HasFDerivAt T.π (fderiv ℝ T.π x) (γ 0) := by
      rw [hγ0]; exact hdiff.hasFDerivAt
    have hcomp : HasDerivAt (T.π ∘ γ) (fderiv ℝ T.π x w) 0 := h1.comp_hasDerivAt 0 hγ_d
    exact (hcomp.congr_of_eventuallyEq heq.symm).unique hγ_d
  exact hmem

/-- Exact algebraic identity linking `fderiv ℝ T.π x`, `S.Pc x`, and `S.exactPc x` on `K₀`:
`fderiv ℝ T.π x * (1 - (S.Pc x - S.exactPc x)) = S.exactPc x`. -/
theorem fderiv_mul_one_sub_diff (T : TubularRetraction S r) (hr : 1 ≤ r)
    (hK₀M : K₀ ⊆ M₀) {x : E} (hx : x ∈ K₀) :
    fderiv ℝ T.π x * (1 - (S.Pc x - S.exactPc x)) = S.exactPc x := by
  have hxMU : x ∈ M₀ ∩ T.U₀ := ⟨hK₀M hx, T.K₀_subset_U₀ hx⟩
  have hxW : x ∈ S.W := S.K₀_subset_W hx
  ext v
  have hker : fderiv ℝ T.π x ((1 - S.Pc x) v) = 0 := by
    refine T.fderiv_ker hr hxMU ?_
    change S.Pc x (v - S.Pc x v) = 0
    rw [map_sub, ← mul_apply_eq_comp, (S.idem_Pc x hxW).eq, sub_self]
  have htan : fderiv ℝ T.π x (S.exactPc x v) = S.exactPc x v := by
    refine T.fderiv_tangent hr hxMU ?_
    rw [← S.exact_Pc_range x hx]
    exact ⟨v, rfl⟩
  change fderiv ℝ T.π x (v - (S.Pc x v - S.exactPc x v)) = S.exactPc x v
  have hsplit : v - (S.Pc x v - S.exactPc x v) = (1 - S.Pc x) v + S.exactPc x v := by
    change v - (S.Pc x v - S.exactPc x v) = (v - S.Pc x v) + S.exactPc x v
    abel
  rw [hsplit, map_add, hker, zero_add, htan]

/-- Explicit $O(\|S.Pc x - S.exactPc x\|)$ error bound for `fderiv ℝ T.π x - S.Pc x` on `K₀`. -/
theorem norm_fderiv_sub_Pc_le (T : TubularRetraction S r) (hr : 1 ≤ r)
    (hK₀M : K₀ ⊆ M₀) {x : E} (hx : x ∈ K₀) :
    ‖fderiv ℝ T.π x - S.Pc x‖ ≤ (2 * ‖S.exactPc x‖ + 1) * ‖S.Pc x - S.exactPc x‖ := by
  let Q : E →L[ℝ] E := fderiv ℝ T.π x
  let P : E →L[ℝ] E := S.Pc x
  let P₀ : E →L[ℝ] E := S.exactPc x
  have hcl : ‖P - P₀‖ * (2 * ‖P₀‖ + 1) < 1 / 2 := S.exact_Pc_invertible x hx
  have hdiff_lt : ‖P - P₀‖ < 1 / 2 := by
    have h1 : ‖P - P₀‖ * 1 ≤ ‖P - P₀‖ * (2 * ‖P₀‖ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [norm_nonneg P₀]) (norm_nonneg _)
    linarith
  have hid : Q * (1 - (P - P₀)) = P₀ := T.fderiv_mul_one_sub_diff hr hK₀M hx
  have hQ_eq : Q = P₀ + Q * (P - P₀) := by
    rw [mul_sub, mul_one] at hid
    exact eq_add_of_sub_eq hid
  have hQ_norm : ‖Q‖ ≤ 2 * ‖P₀‖ := by
    have h1 : ‖Q‖ ≤ ‖P₀‖ + ‖Q‖ * ‖P - P₀‖ :=
      calc
        ‖Q‖ = ‖P₀ + Q * (P - P₀)‖ := congrArg norm hQ_eq
        _ ≤ ‖P₀‖ + ‖Q * (P - P₀)‖ := norm_add_le _ _
        _ ≤ ‖P₀‖ + ‖Q‖ * ‖P - P₀‖ := add_le_add le_rfl (opNorm_comp_le Q (P - P₀))
    have h2 : ‖Q‖ * ‖P - P₀‖ ≤ ‖Q‖ * (1 / 2) :=
      mul_le_mul_of_nonneg_left hdiff_lt.le (norm_nonneg Q)
    linarith
  have hsub_eq : Q - P = Q * (P - P₀) - (P - P₀) := by
    calc
      Q - P = (P₀ + Q * (P - P₀)) - P := congrArg (· - P) hQ_eq
      _ = Q * (P - P₀) - (P - P₀) := by abel
  calc
    ‖Q - P‖ = ‖Q * (P - P₀) - (P - P₀)‖ := congrArg norm hsub_eq
    _ ≤ ‖Q * (P - P₀)‖ + ‖P - P₀‖ := norm_sub_le _ _
    _ ≤ ‖Q‖ * ‖P - P₀‖ + ‖P - P₀‖ := add_le_add (opNorm_comp_le Q (P - P₀)) le_rfl
    _ = (‖Q‖ + 1) * ‖P - P₀‖ := by ring
    _ ≤ (2 * ‖P₀‖ + 1) * ‖P - P₀‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

end TubularRetraction

/-- Existence of a $C^r$ tubular retraction `π : V → M₀ ∩ V` along `ker (S.Pc ·)` for any
compact subset `K₀ ⊆ M₀` of a $d$-dimensional $C^r$ submanifold `M₀` ($1 \le r < \infty$) and
$C^\infty$ splitting `S : SmoothFenichelSplitting F M₀ K₀`. -/
theorem exists_tubularRetraction [FiniteDimensional ℝ E]
    {F : E → E} {M₀ K₀ : Set E} {d r : ℕ}
    (hr : 1 ≤ r)
    (hM₀ : _root_.Dynamics.IsCkSubmanifold r Set.univ M₀ d)
    (hK₀ : IsCompact K₀) (hK₀M : K₀ ⊆ M₀)
    (S : SmoothFenichelSplitting F M₀ K₀) :
    Nonempty (TubularRetraction S r) := by
  classical
  rcases K₀.eq_empty_or_nonempty with rfl | hK₀ne
  · exact ⟨{
      V := ∅
      isOpen_V := isOpen_empty
      V_subset_W := empty_subset _
      U₀ := ∅
      isOpen_U₀ := isOpen_empty
      K₀_subset_U₀ := Subset.rfl
      U₀_subset_V := Subset.rfl
      δ := 1
      δ_pos := one_pos
      π := id
      contDiff_π := contDiffOn_empty
      mapsTo_M₀ := fun _ h ↦ h.elim
      proj_eq_zero := fun _ h ↦ h.elim
      idem_on_M₀ := fun _ h ↦ h.2.elim
      retract_fiber := fun _ h ↦ h.2.elim }⟩
  -- Step 1: local tubular retraction around each `x₀ ∈ K₀` by the `C^r` implicit function theorem
  have hloc : ∀ x₀ : K₀, ∃ (s : ℝ) (π_loc : E → E), 0 < s ∧
      ball x₀.val s ⊆ S.W ∧
      ContDiffOn ℝ r π_loc (ball x₀.val s) ∧
      (∀ y ∈ ball x₀.val s, π_loc y ∈ M₀ ∩ S.W ∧ S.Pc (π_loc y) (y - π_loc y) = 0) ∧
      (∀ y ∈ ball x₀.val s, ∀ x ∈ M₀ ∩ ball x₀.val s, S.Pc x (y - x) = 0 → π_loc y = x) := by
    intro x₀
    have hx₀M : x₀.val ∈ M₀ := hK₀M x₀.property
    have hx₀W : x₀.val ∈ S.W := S.K₀_subset_W x₀.property
    obtain ⟨c⟩ := hM₀.2.2 x₀.val hx₀M
    let D := Fin d → ℝ
    let Q₀ : E →L[ℝ] E := S.Pc x₀.val
    let P₀ : E →L[ℝ] E := S.exactPc x₀.val
    have hQ₀_idem : IsIdempotentElem Q₀ := S.idem_Pc x₀.val hx₀W
    have hP₀_idem : IsIdempotentElem P₀ := S.exact_Pc_idem x₀.val x₀.property
    have hcl : ‖Q₀ - P₀‖ * (2 * ‖P₀‖ + 1) < 1 / 2 := S.exact_Pc_invertible x₀.val x₀.property
    have hdiff_lt : ‖Q₀ - P₀‖ < 1 / 2 := by
      have : (1 : ℝ) ≤ 2 * ‖P₀‖ + 1 := by linarith [norm_nonneg P₀]
      nlinarith [norm_nonneg (Q₀ - P₀)]
    let R₀ : Submodule ℝ E := LinearMap.range Q₀.toLinearMap
    let proj₀ : E →L[ℝ] R₀ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ ⟨Q₀ v, ⟨v, rfl⟩⟩
          map_add' := fun v w ↦ by apply Subtype.ext; exact map_add Q₀ v w
          map_smul' := fun a v ↦ by apply Subtype.ext; exact map_smul Q₀ a v }
    have hproj₀_val : ∀ v : E, ((proj₀ v : R₀) : E) = Q₀ v := fun _ ↦ rfl
    have hr1 : (1 : ℕ∞) ≤ (r : ℕ∞) := by exact_mod_cast hr
    have hφ_inj : Function.Injective (fderiv ℝ c.φ 0) := c.injective_fderiv_φ hr1
    have hφ_range :
        LinearMap.range (fderiv ℝ c.φ 0).toLinearMap = LinearMap.range P₀.toLinearMap := by
      rw [← c.geomTangentSubspace_eq_range_fderiv_φ hr1, S.exact_Pc_range x₀.val x₀.property]
    let L₀ : D →L[ℝ] R₀ := proj₀.comp (fderiv ℝ c.φ 0)
    have hL₀_inj : Function.Injective L₀ := by
      intro u₁ u₂ hu
      have h1 : Q₀ (fderiv ℝ c.φ 0 (u₁ - u₂)) = 0 := by
        have hsub : L₀ (u₁ - u₂) = 0 := by rw [map_sub, hu, sub_self]
        exact congrArg Subtype.val hsub
      set v : E := fderiv ℝ c.φ 0 (u₁ - u₂)
      have hvP : P₀ v = v := by
        have hmem : v ∈ LinearMap.range P₀.toLinearMap := by
          rw [← hφ_range]; exact ⟨u₁ - u₂, rfl⟩
        obtain ⟨w, hw⟩ := hmem
        change P₀ w = v at hw
        rw [← hw, ← mul_apply_eq_comp, hP₀_idem.eq]
      have hv0 : v = 0 := by
        have h2 : v = (P₀ - Q₀) v := by change v = P₀ v - Q₀ v; rw [hvP, h1, sub_zero]
        have hle : ‖v‖ ≤ ‖Q₀ - P₀‖ * ‖v‖ := by
          rw [← norm_neg (Q₀ - P₀), neg_sub]
          calc
            ‖v‖ = ‖(P₀ - Q₀) v‖ := by rw [← h2]
            _ ≤ ‖P₀ - Q₀‖ * ‖v‖ := (P₀ - Q₀).le_opNorm v
        have : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
        exact norm_eq_zero.mp this
      have h3 : fderiv ℝ c.φ 0 u₁ = fderiv ℝ c.φ 0 u₂ := by
        rw [← sub_eq_zero, ← map_sub]; exact hv0
      exact hφ_inj h3
    have hL₀_surj : Function.Surjective L₀ := by
      -- `Q₀ * (1 - Q₀ * (Q₀ - P₀)) = Q₀ * P₀`, and `‖Q₀ * (Q₀ - P₀)‖ < 1 / 4 < 1`
      have hQ₀_le : ‖Q₀‖ ≤ ‖P₀‖ + ‖Q₀ - P₀‖ := by
        calc
          ‖Q₀‖ = ‖(Q₀ - P₀) + P₀‖ := by abel_nf
          _ ≤ ‖Q₀ - P₀‖ + ‖P₀‖ := norm_add_le _ _
          _ = ‖P₀‖ + ‖Q₀ - P₀‖ := add_comm _ _
      have hnormB : ‖Q₀ * (Q₀ - P₀)‖ < 1 := by
        calc
          ‖Q₀ * (Q₀ - P₀)‖ ≤ ‖Q₀‖ * ‖Q₀ - P₀‖ := opNorm_comp_le _ _
          _ ≤ (‖P₀‖ + ‖Q₀ - P₀‖) * ‖Q₀ - P₀‖ := by gcongr
          _ ≤ (‖P₀‖ + 1 / 2) * ‖Q₀ - P₀‖ := by gcongr
          _ = (1 / 2) * (‖Q₀ - P₀‖ * (2 * ‖P₀‖ + 1)) := by ring
          _ < (1 / 2) * (1 / 2) := by linarith
          _ < 1 := by norm_num
      let u : (E →L[ℝ] E)ˣ := Units.oneSub (Q₀ * (Q₀ - P₀)) hnormB
      have huQ : Q₀ * (u : E →L[ℝ] E) = Q₀ * P₀ := by
        have hval : (u : E →L[ℝ] E) = 1 - Q₀ * (Q₀ - P₀) := Units.val_oneSub _ _
        rw [hval, mul_sub, mul_one, ← mul_assoc, hQ₀_idem.eq, mul_sub, hQ₀_idem.eq]
        abel
      rintro ⟨w, ⟨z, rfl⟩⟩
      let v : E := P₀ (((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) (Q₀ z))
      have hv_range : v ∈ LinearMap.range (fderiv ℝ c.φ 0).toLinearMap := by
        rw [hφ_range]; exact ⟨_, rfl⟩
      obtain ⟨u₀, hu₀⟩ := hv_range
      change fderiv ℝ c.φ 0 u₀ = v at hu₀
      refine ⟨u₀, Subtype.ext ?_⟩
      change Q₀ (fderiv ℝ c.φ 0 u₀) = Q₀ z
      rw [hu₀]
      change (Q₀ * P₀) (((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) (Q₀ z)) = Q₀ z
      rw [← huQ, mul_apply_eq_comp, ← mul_apply_eq_comp (u : E →L[ℝ] E),
        u.mul_inv, one_apply_eq_self, ← mul_apply_eq_comp, hQ₀_idem.eq]
    have hL₀_bij : Function.Bijective L₀.toLinearMap := ⟨hL₀_inj, hL₀_surj⟩
    -- Define the `C^r` implicit-function equation `G(y, u) = proj₀ (S.Pc (c.φ u) (y - c.φ u))`
    let G : E × D → R₀ := fun p ↦ proj₀ (S.Pc (c.φ p.2) (p.1 - c.φ p.2))
    let U_u : Set D := c.U ∩ c.φ ⁻¹' S.W
    have hU_u_open : IsOpen U_u :=
      c.contDiffOn_φ.continuousOn.isOpen_inter_preimage c.isOpen_U S.isOpen_W
    have h0U_u : (0 : D) ∈ U_u := ⟨c.zero_mem_U, by simpa [c.φ_zero] using hx₀W⟩
    let Dom : Set (E × D) := univ ×ˢ U_u
    have hDom_open : IsOpen Dom := isOpen_univ.prod hU_u_open
    have hpt_Dom : (x₀.val, (0 : D)) ∈ Dom := ⟨mem_univ _, h0U_u⟩
    have hr_top : ((r : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
      WithTop.coe_le_coe.mpr le_top
    have hG_cd : ContDiffOn ℝ r G Dom := by
      have hφ_cd : ContDiffOn ℝ r (fun p : E × D ↦ c.φ p.2) Dom :=
        c.contDiffOn_φ.comp contDiffOn_snd fun _ hp ↦ hp.2.1
      have hPc_cd : ContDiffOn ℝ r (fun p : E × D ↦ S.Pc (c.φ p.2)) Dom :=
        (S.contDiff_Pc.of_le hr_top).comp hφ_cd fun _ hp ↦ hp.2.2
      have hdiff_cd : ContDiffOn ℝ r (fun p : E × D ↦ p.1 - c.φ p.2) Dom :=
        contDiffOn_fst.sub hφ_cd
      exact proj₀.contDiff.contDiffOn.comp (hPc_cd.clm_apply hdiff_cd) fun _ _ ↦ mem_univ _
    have hG0 : G (x₀.val, 0) = 0 := by simp [G, c.φ_zero]
    have hD₂G : fderiv ℝ G (x₀.val, (0 : D)) ∘L ContinuousLinearMap.inr ℝ E D = -L₀ := by
      have hr0 : (r : WithTop ℕ∞) ≠ 0 := by positivity
      have hφ_at : HasFDerivAt c.φ (fderiv ℝ c.φ 0) 0 :=
        ((c.contDiffOn_φ.contDiffAt (c.isOpen_U.mem_nhds c.zero_mem_U)).differentiableAt
          hr0).hasFDerivAt
      have hPcφ_cd : ContDiffAt ℝ r (fun u : D ↦ S.Pc (c.φ u)) 0 :=
        ((S.contDiff_Pc.of_le hr_top).contDiffAt
          (S.isOpen_W.mem_nhds (by simpa [c.φ_zero] using hx₀W))).comp
          0 (c.contDiffOn_φ.contDiffAt (c.isOpen_U.mem_nhds c.zero_mem_U))
      have hPcφ_at : HasFDerivAt (fun u : D ↦ S.Pc (c.φ u))
          (fderiv ℝ (fun u : D ↦ S.Pc (c.φ u)) 0) 0 :=
        (hPcφ_cd.differentiableAt hr0).hasFDerivAt
      have hsub_at : HasFDerivAt (fun u : D ↦ x₀.val - c.φ u) (-fderiv ℝ c.φ 0) 0 := by
        simpa [sub_eq_add_neg] using (hφ_at.neg).const_add x₀.val
      have happ_at : HasFDerivAt (fun u : D ↦ S.Pc (c.φ u) (x₀.val - c.φ u))
          (-(Q₀ ∘L fderiv ℝ c.φ 0)) 0 := by
        have h := hPcφ_at.clm_apply hsub_at
        convert h using 1
        apply ContinuousLinearMap.ext; intro u
        simp [Q₀, c.φ_zero]
      have hcomp_at : HasFDerivAt (fun u : D ↦ G (x₀.val, u)) (-L₀) 0 := by
        have h : HasFDerivAt (fun u : D ↦ G (x₀.val, u))
            (proj₀ ∘L (-(Q₀ ∘L fderiv ℝ c.φ 0))) 0 := proj₀.hasFDerivAt.comp 0 happ_at
        convert h using 1
        apply ContinuousLinearMap.ext; intro u
        apply Subtype.ext
        change -(Q₀ (fderiv ℝ c.φ 0 u)) = Q₀ (-(Q₀ (fderiv ℝ c.φ 0 u)))
        rw [map_neg, ← mul_apply_eq_comp, hQ₀_idem.eq]
      have h2 : HasFDerivAt (fun u : D ↦ G (x₀.val, u))
          (fderiv ℝ G (x₀.val, (0 : D)) ∘L ContinuousLinearMap.inr ℝ E D) 0 := by
        have hd :=
          ((hG_cd.contDiffAt (hDom_open.mem_nhds hpt_Dom)).differentiableAt hr0).hasFDerivAt
        have hinr : HasFDerivAt (fun u : D ↦ (x₀.val, u)) (ContinuousLinearMap.inr ℝ E D) 0 :=
          (hasFDerivAt_const x₀.val (0 : D)).prodMk (hasFDerivAt_id (0 : D))
        exact hd.comp 0 hinr
      exact h2.unique hcomp_at
    have hD₂G_inv : (fderiv ℝ G (x₀.val,
        (0 : D)) ∘L ContinuousLinearMap.inr ℝ E D).IsInvertible := by
      rw [hD₂G]
      let eL : D ≃ₗ[ℝ] R₀ := LinearEquiv.ofBijective L₀.toLinearMap hL₀_bij
      let e : D ≃L[ℝ] R₀ := eL.toContinuousLinearEquiv
      exact ContinuousLinearMap.IsInvertible.of_inverse (g := -((e.symm : R₀ →L[ℝ] D)))
        (ContinuousLinearMap.ext fun z ↦ by
          change (-L₀) (-(e.symm z)) = z
          rw [map_neg, neg_apply, neg_neg]
          exact eL.apply_symm_apply z)
        (ContinuousLinearMap.ext fun u ↦ by
          change (-(e.symm : R₀ →L[ℝ] D)) ((-L₀) u) = u
          rw [neg_apply, neg_apply, map_neg, neg_neg]
          exact eL.symm_apply_apply u)
    have hrne0 : (r : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
    have hG_at : ContDiffAt ℝ r G (x₀.val, (0 : D)) := hG_cd.contDiffAt (hDom_open.mem_nhds hpt_Dom)
    let u_loc : E → D := hG_at.implicitFunction hrne0 hD₂G_inv
    have hu_at : ContDiffAt ℝ r u_loc x₀.val := hG_at.contDiffAt_implicitFunction hrne0 hD₂G_inv
    obtain ⟨V₀, hV₀_mem, hu_cd_V₀⟩ := hu_at.contDiffOn (m := (r : WithTop ℕ∞)) le_rfl (by simp)
    obtain ⟨V₀', hV₀'_sub, hV₀'_open, hx₀V₀'⟩ := _root_.mem_nhds_iff.mp hV₀_mem
    have hu_cd : ContDiffOn ℝ r u_loc V₀' := hu_cd_V₀.mono hV₀'_sub
    have hu0 : u_loc x₀.val = 0 := hG_at.implicitFunction_apply_self hrne0 hD₂G_inv
    have hu_cont : ContinuousAt u_loc x₀.val :=
      hu_cd.continuousOn.continuousAt (hV₀'_open.mem_nhds hx₀V₀')
    have hu_eq : ∀ᶠ y in 𝓝 x₀.val, G (y, u_loc y) = 0 := by
      simpa [hG0] using hG_at.eventually_apply_implicitFunction hrne0 hD₂G_inv
    have hu_iff : ∀ᶠ p : E × D in 𝓝 (x₀.val, (0 : D)), G p = 0 ↔ p.2 = u_loc p.1 := by
      filter_upwards [hG_at.eventually_apply_eq_iff_implicitFunction hrne0 hD₂G_inv] with p hp
      simpa [hG0, eq_comm] using hp
    -- Near `x₀`, `‖S.Pc x - Q₀‖ < 1 / 2`, so `proj₀` is injective on `range (S.Pc x)`
    have hPc_half : ∀ᶠ x in 𝓝 x₀.val, x ∈ S.W ∧ ‖S.Pc x - Q₀‖ < 1 / 2 := by
      have hcont : ContinuousAt S.Pc x₀.val :=
        S.contDiff_Pc.continuousOn.continuousAt (S.isOpen_W.mem_nhds hx₀W)
      have h0 : ‖S.Pc x₀.val - Q₀‖ < 1 / 2 := by rw [sub_self, norm_zero]; norm_num
      filter_upwards [S.isOpen_W.mem_nhds hx₀W,
        (hcont.sub continuousAt_const).norm.eventually (gt_mem_nhds h0)] with x hxW hxlt
      exact ⟨hxW, hxlt⟩
    have hφ_cont : ContinuousAt c.φ 0 :=
      c.contDiffOn_φ.continuousOn.continuousAt (c.isOpen_U.mem_nhds c.zero_mem_U)
    have hψ_cont : ContinuousAt c.ψ x₀.val :=
      c.contDiffOn_ψ.continuousOn.continuousAt (c.isOpen_W.mem_nhds c.center_mem_W)
    obtain ⟨δ_iff, hδ_iff, hiff_ball⟩ := Metric.eventually_nhds_iff.mp hu_iff
    have hφ_W : ∀ᶠ u in 𝓝 (0 : D), u ∈ U_u ∧ c.φ u ∈ S.W ∧ ‖S.Pc (c.φ u) - Q₀‖ < 1 / 2 := by
      have h1 : ∀ᶠ u in 𝓝 (0 : D), u ∈ U_u := hU_u_open.mem_nhds h0U_u
      have h2 : ∀ᶠ u in 𝓝 (0 : D), c.φ u ∈ S.W ∧ ‖S.Pc (c.φ u) - Q₀‖ < 1 / 2 :=
        hφ_cont.eventually (by rw [c.φ_zero]; exact hPc_half)
      exact h1.and h2
    have hy_ev : ∀ᶠ y in 𝓝 x₀.val,
        y ∈ V₀' ∧ y ∈ S.W ∧ y ∈ c.W ∧
        dist (c.ψ y) 0 < δ_iff ∧
        u_loc y ∈ U_u ∧ c.φ (u_loc y) ∈ S.W ∧ ‖S.Pc (c.φ (u_loc y)) - Q₀‖ < 1 / 2 ∧
        G (y, u_loc y) = 0 := by
      have h1 : ∀ᶠ y in 𝓝 x₀.val, dist (c.ψ y) 0 < δ_iff :=
        hψ_cont.eventually (by rw [c.ψ_center]; exact Metric.ball_mem_nhds (0 : D) hδ_iff)
      have h2 : ∀ᶠ y in 𝓝 x₀.val, u_loc y ∈ U_u ∧ c.φ (u_loc y) ∈ S.W ∧
          ‖S.Pc (c.φ (u_loc y)) - Q₀‖ < 1 / 2 :=
        hu_cont.eventually (by rw [hu0]; exact hφ_W)
      filter_upwards [hV₀'_open.mem_nhds hx₀V₀', S.isOpen_W.mem_nhds hx₀W,
        c.isOpen_W.mem_nhds c.center_mem_W, h1, h2, hu_eq] with y hyV hyW hycW hψy hu' hGy
      exact ⟨hyV, hyW, hycW, hψy, hu'.1, hu'.2.1, hu'.2.2, hGy⟩
    obtain ⟨s₀, hs₀, hs₀_sub⟩ := Metric.eventually_nhds_iff.mp hy_ev
    let s : ℝ := min s₀ δ_iff
    have hs_pos : 0 < s := lt_min hs₀ hδ_iff
    have hs_prop : ∀ y ∈ ball x₀.val s,
        y ∈ V₀' ∧ y ∈ S.W ∧ y ∈ c.W ∧
        dist (c.ψ y) 0 < δ_iff ∧
        u_loc y ∈ U_u ∧ c.φ (u_loc y) ∈ S.W ∧ ‖S.Pc (c.φ (u_loc y)) - Q₀‖ < 1 / 2 ∧
        G (y, u_loc y) = 0 :=
      fun y hy ↦ hs₀_sub (lt_of_lt_of_le hy (min_le_left _ _))
    let π_loc : E → E := fun y ↦ c.φ (u_loc y)
    refine ⟨s, π_loc, hs_pos, fun y hy ↦ (hs_prop y hy).2.1, ?_, ?_, ?_⟩
    · exact c.contDiffOn_φ.comp (hu_cd.mono fun y hy ↦ (hs_prop y hy).1)
        fun y hy ↦ (hs_prop y hy).2.2.2.2.1.1
    · intro y hy
      obtain ⟨_, _, _, _, huU, hφW, hnorm, hGy⟩ := hs_prop y hy
      refine ⟨⟨?_, hφW⟩, ?_⟩
      · have hmem : c.φ (u_loc y) ∈ c.φ '' c.U := ⟨u_loc y, huU.1, rfl⟩
        rw [c.image_φ] at hmem
        exact hmem.1
      · set w : E := S.Pc (c.φ (u_loc y)) (y - c.φ (u_loc y))
        have hw_idem : S.Pc (c.φ (u_loc y)) w = w := by
          dsimp [w]; rw [← mul_apply_eq_comp, (S.idem_Pc _ hφW).eq]
        have hQ₀w : Q₀ w = 0 := congrArg Subtype.val hGy
        have hw_eq : w = (S.Pc (c.φ (u_loc y)) - Q₀) w := by
          change w = S.Pc (c.φ (u_loc y)) w - Q₀ w
          rw [hw_idem, hQ₀w, sub_zero]
        have hle : ‖w‖ ≤ ‖S.Pc (c.φ (u_loc y)) - Q₀‖ * ‖w‖ := by
          calc
            ‖w‖ = ‖(S.Pc (c.φ (u_loc y)) - Q₀) w‖ := by rw [← hw_eq]
            _ ≤ ‖S.Pc (c.φ (u_loc y)) - Q₀‖ * ‖w‖ := (S.Pc (c.φ (u_loc y)) - Q₀).le_opNorm w
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg w])
    · intro y hy x ⟨hxM, hxs⟩ hPcx
      have hxcW : x ∈ c.W := (hs_prop x hxs).2.2.1
      have hψ_lt : dist (c.ψ x) 0 < δ_iff := (hs_prop x hxs).2.2.2.1
      have hdist_p : dist (y, c.ψ x) (x₀.val, (0 : D)) < δ_iff :=
        max_lt (lt_of_lt_of_le hy (min_le_right _ _)) hψ_lt
      have hG_yx : G (y, c.ψ x) = 0 := by
        apply Subtype.ext
        change Q₀ (S.Pc (c.φ (c.ψ x)) (y - c.φ (c.ψ x))) = 0
        rw [c.right_inv x ⟨hxM, hxcW⟩, hPcx, map_zero]
      have hu_eq' : c.ψ x = u_loc y := (hiff_ball hdist_p).mp hG_yx
      change c.φ (u_loc y) = x
      rw [← hu_eq', c.right_inv x ⟨hxM, hxcW⟩]
  choose sx πx hsx_pos hsx_W hπx_cd hπx_prop hπx_uniq using hloc
  -- Step 2: finite cover of compact `K₀` by `ball x (sx x / 4)` and global gluing
  obtain ⟨I, hI_cov⟩ := hK₀.elim_finite_subcover
    (fun x : K₀ ↦ ball x.val (sx x / 4)) (fun _ ↦ isOpen_ball)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (by linarith [hsx_pos ⟨x, hx⟩])⟩)
  have hI_ne : I.Nonempty := by
    obtain ⟨x, hx⟩ := hK₀ne
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (hI_cov hx)
    exact ⟨i, hi⟩
  let s_min : ℝ := I.inf' hI_ne (fun i ↦ sx i / 4)
  have hs_min : 0 < s_min := (Finset.lt_inf'_iff hI_ne).mpr fun i _ ↦ by linarith [hsx_pos i]
  let Vi : K₀ → Set E := fun i ↦ ball i.val (sx i / 2) ∩ {y : E | dist (πx i y) y < s_min}
  have hVi_open : ∀ i : K₀, IsOpen (Vi i) := fun i ↦ by
    have hcont : ContinuousOn (fun y : E ↦ dist (πx i y) y) (ball i.val (sx i / 2)) :=
      continuous_dist.comp_continuousOn
        (((hπx_cd i).continuousOn.mono
          (ball_subset_ball (by linarith [hsx_pos i]))).prodMk continuousOn_id)
    exact hcont.isOpen_inter_preimage isOpen_ball isOpen_Iio
  have hoverlap : ∀ i ∈ I, ∀ j ∈ I, ∀ y ∈ Vi i ∩ Vi j, πx i y = πx j y := by
    intro i hi j _ y ⟨hyi, hyj⟩
    have hy_bi : y ∈ ball i.val (sx i) := lt_trans hyi.1 (half_lt_self (hsx_pos i))
    have hy_bj : y ∈ ball j.val (sx j) := lt_trans hyj.1 (half_lt_self (hsx_pos j))
    have hπj_prop := hπx_prop j y hy_bj
    have hπj_bi : πx j y ∈ ball i.val (sx i) := by
      have hle : s_min ≤ sx i / 4 := Finset.inf'_le (fun k ↦ sx k / 4) hi
      calc
        dist (πx j y) i.val ≤ dist (πx j y) y + dist y i.val := dist_triangle _ _ _
        _ < s_min + sx i / 2 := add_lt_add hyj.2 hyi.1
        _ ≤ sx i / 4 + sx i / 2 := by linarith
        _ < sx i := by linarith [hsx_pos i]
    exact hπx_uniq i y hy_bi (πx j y) ⟨hπj_prop.1.1, hπj_bi⟩ hπj_prop.2
  let V_raw : Set E := ⋃ i ∈ I, Vi i
  have hV_raw_open : IsOpen V_raw := isOpen_biUnion fun i _ ↦ hVi_open i
  let π : E → E := fun y ↦
    if h : ∃ i ∈ I, y ∈ Vi i then πx h.choose y else y
  have hπ_eq_i : ∀ i ∈ I, ∀ y ∈ Vi i, π y = πx i y := by
    intro i hi y hy
    have hex : ∃ k ∈ I, y ∈ Vi k := ⟨i, hi, hy⟩
    simp only [π, hex, ↓reduceDIte]
    exact hoverlap hex.choose hex.choose_spec.1 i hi y ⟨hex.choose_spec.2, hy⟩
  have hπ_cd_raw : ContDiffOn ℝ r π V_raw := by
    intro y hy
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp hy
    have hcd_i : ContDiffAt ℝ r (πx i) y :=
      (hπx_cd i).contDiffAt (isOpen_ball.mem_nhds (lt_trans hyi.1 (half_lt_self (hsx_pos i))))
    have heq : π =ᶠ[𝓝 y] πx i := by
      filter_upwards [(hVi_open i).mem_nhds hyi] with z hz
      exact hπ_eq_i i hi z hz
    exact (hcd_i.congr_of_eventuallyEq heq).contDiffWithinAt
  have hV_raw_W : V_raw ⊆ S.W := by
    intro y hy
    obtain ⟨i, _, hyi⟩ := mem_iUnion₂.mp hy
    exact hsx_W i (lt_trans hyi.1 (half_lt_self (hsx_pos i)))
  have hπ_prop_raw : ∀ y ∈ V_raw, π y ∈ M₀ ∩ S.W ∧ S.Pc (π y) (y - π y) = 0 := by
    intro y hy
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp hy
    rw [hπ_eq_i i hi y hyi]
    exact hπx_prop i y (lt_trans hyi.1 (half_lt_self (hsx_pos i)))
  have hπ_idem_raw : ∀ x ∈ M₀ ∩ V_raw, π x = x := by
    intro x ⟨hxM, hxV⟩
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxV
    rw [hπ_eq_i i hi x hxi]
    have hx_bi : x ∈ ball i.val (sx i) := lt_trans hxi.1 (half_lt_self (hsx_pos i))
    exact hπx_uniq i x hx_bi x ⟨hxM, hx_bi⟩ (by simp)
  -- Shrink `V_raw` to `V := V_raw ∩ π ⁻¹' V_raw` so `π '' V ⊆ M₀ ∩ V`
  let V : Set E := V_raw ∩ π ⁻¹' V_raw
  have hV_open : IsOpen V := hπ_cd_raw.continuousOn.isOpen_inter_preimage hV_raw_open hV_raw_open
  let U₀ : Set E := V ∩ ⋃ i ∈ I, ball i.val (sx i / 4)
  have hU₀_open : IsOpen U₀ := hV_open.inter (isOpen_biUnion fun _ _ ↦ isOpen_ball)
  let δ : ℝ := s_min / 2
  have hδ_pos : 0 < δ := half_pos hs_min
  have hK₀_Vraw : K₀ ⊆ V_raw := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hI_cov hx)
    have hxi2 : x ∈ ball i.val (sx i / 2) := ball_subset_ball (by linarith [hsx_pos i]) hxi
    have hx_bi : x ∈ ball i.val (sx i) := ball_subset_ball (by linarith [hsx_pos i]) hxi2
    have hπx_id : πx i x = x := hπx_uniq i x hx_bi x ⟨hK₀M hx, hx_bi⟩ (by simp)
    exact mem_iUnion₂.mpr ⟨i, hi, hxi2, by
      change dist (πx i x) x < s_min
      rw [hπx_id, dist_self]
      exact hs_min⟩
  have hK₀_V : K₀ ⊆ V := fun x hx ↦
    ⟨hK₀_Vraw hx, by
      change π x ∈ V_raw
      rw [hπ_idem_raw x ⟨hK₀M hx, hK₀_Vraw hx⟩]
      exact hK₀_Vraw hx⟩
  refine ⟨{
    V := V
    isOpen_V := hV_open
    V_subset_W := fun _ hy ↦ hV_raw_W hy.1
    U₀ := U₀
    isOpen_U₀ := hU₀_open
    K₀_subset_U₀ := fun x hx ↦ ⟨hK₀_V hx, hI_cov hx⟩
    U₀_subset_V := fun _ hx ↦ hx.1
    δ := δ
    δ_pos := hδ_pos
    π := π
    contDiff_π := hπ_cd_raw.mono fun _ hy ↦ hy.1
    mapsTo_M₀ := fun y hy ↦ by
      refine ⟨(hπ_prop_raw y hy.1).1.1, hy.2, ?_⟩
      change π (π y) ∈ V_raw
      rw [hπ_idem_raw (π y) ⟨(hπ_prop_raw y hy.1).1.1, hy.2⟩]
      exact hy.2
    proj_eq_zero := fun y hy ↦ (hπ_prop_raw y hy.1).2
    idem_on_M₀ := fun x ⟨hxM, hxV⟩ ↦ hπ_idem_raw x ⟨hxM, hxV.1⟩
    retract_fiber := fun x ⟨hxM, hxU⟩ v hvPc hvnorm ↦ by
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxU.2
      have hle : s_min ≤ sx i / 4 := Finset.inf'_le (fun k ↦ sx k / 4) hi
      have hxv_b2 : x + v ∈ ball i.val (sx i / 2) := by
        change dist (x + v) i.val < sx i / 2
        calc
          dist (x + v) i.val ≤ dist (x + v) x + dist x i.val := dist_triangle _ _ _
          _ = ‖v‖ + dist x i.val := by rw [dist_eq_norm, add_sub_cancel_left]
          _ < δ + sx i / 4 := add_lt_add hvnorm hxi
          _ ≤ sx i / 2 := by dsimp [δ]; linarith
      have hxv_bi : x + v ∈ ball i.val (sx i) := ball_subset_ball (by linarith [hsx_pos i]) hxv_b2
      have hx_bi : x ∈ ball i.val (sx i) := ball_subset_ball (by linarith [hsx_pos i]) hxi
      have hπi_xv : πx i (x + v) = x :=
        hπx_uniq i (x + v) hxv_bi x ⟨hxM, hx_bi⟩ (by simpa [add_sub_cancel_left] using hvPc)
      have hxv_Vi : x + v ∈ Vi i := by
        refine ⟨hxv_b2, ?_⟩
        change dist (πx i (x + v)) (x + v) < s_min
        rw [hπi_xv, dist_self_add_right]
        exact lt_of_lt_of_le hvnorm (by dsimp [δ]; linarith)
      have hxv_Vraw : x + v ∈ V_raw := mem_iUnion₂.mpr ⟨i, hi, hxv_Vi⟩
      have hπ_xv : π (x + v) = x := by rw [hπ_eq_i i hi (x + v) hxv_Vi, hπi_xv]
      exact ⟨⟨hxv_Vraw, by change π (x + v) ∈ V_raw; rw [hπ_xv]; exact hxU.1.1⟩, hπ_xv⟩ }⟩

end PaperLib.Dynamics
