module

public import PaperLib.Analysis.BrouwerDegree.Basic

import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.TietzeExtension
import TauCeti.Analysis.Fredholm.LevelSet.FiniteDimensional

/-!
# Borsuk's Odd-Mapping Theorem for the Euclidean Brouwer Degree

This module proves Borsuk's odd-mapping theorem for `TauCeti.brouwerDegree` on bounded symmetric
open domains containing the origin in an arbitrary finite-dimensional real normed space `E`,
deduces nonvanishing degree, boundary-odd zero existence, and the classical Borsuk–Ulam theorem on
spheres of finite-dimensional real normed spaces, computes the Brouwer degree `(-1)^d` of the
antipodal map in every dimension `d = Module.finrank ℝ E`, and establishes sharpness witnesses
showing that neither oddness on `frontier Ω` nor membership `0 ∈ Ω` can be omitted.

## Main declarations

- `BrouwerDegree.mapsTo_neg_closure_and_frontier`,
  `BrouwerDegree.exists_continuous_odd_eq_brouwerDegree`,
  `BrouwerDegree.exists_contDiff_odd_norm_sub_lt`:
  symmetry of `closure Ω` and `frontier Ω`, global continuous odd extension preserving Brouwer
  degree at `0`, and uniform `C^∞` odd regularization on compact symmetric sets.
- `BrouwerDegree.odd_brouwerDegree_of_symmetric_of_odd`,
  `BrouwerDegree.odd_brouwerDegree_of_odd_on_closure`,
  `BrouwerDegree.odd_brouwerDegree_of_odd`, `BrouwerDegree.odd_brouwerDegree_ball_of_odd`:
  Borsuk's theorem establishing `Odd (brouwerDegree f Ω 0)` when `Ω` is open, bounded, symmetric
  about `0`, contains `0`, and `f` is continuous on `closure Ω` and odd and nonvanishing on
  `frontier Ω`, together with closure, global, and ball specializations.
- `BrouwerDegree.brouwerDegree_ne_zero_of_symmetric_of_odd`,
  `BrouwerDegree.brouwerDegree_ne_zero_of_odd`,
  `BrouwerDegree.brouwerDegree_ball_ne_zero_of_odd`,
  `BrouwerDegree.exists_mem_open_eq_zero_of_symmetric_of_odd`,
  `BrouwerDegree.exists_zero_or_frontier_zero_of_symmetric_of_odd`,
  `BrouwerDegree.exists_mem_and_eq_zero_of_symmetric_of_odd`,
  `BrouwerDegree.exists_zero_closedBall_of_odd_sphere`,
  `BrouwerDegree.exists_mem_sphere_map_neg_eq`:
  nonvanishing degree, interior/closure zero-existence corollaries, and the Borsuk–Ulam theorem for
  continuous maps `sphere (0 : E) R → F` when `Module.finrank ℝ F < Module.finrank ℝ E`.
- `BrouwerDegree.brouwerDegree_neg_of_zero_mem`, `BrouwerDegree.brouwerDegree_neg_ball`,
  `BrouwerDegree.brouwerDegree_neg_ball_odd_even`:
  exact evaluation `brouwerDegree (fun x : E ↦ -x) Ω 0 = (-1 : ℤ) ^ Module.finrank ℝ E` on any
  bounded open set containing `0` and parity split on balls.
- `BrouwerDegree.brouwerDegree_sq_sub_half_ball`,
  `BrouwerDegree.not_odd_brouwerDegree_sq_sub_half_ball`,
  `BrouwerDegree.brouwerDegree_sq_add_one_ball`,
  `BrouwerDegree.brouwerDegree_id_symm_balls_notMem_zero`:
  sharpness witnesses demonstrating necessity of boundary oddness and of `0 ∈ Ω`.

## References

* Daniel Maroncelli, *On the solvability of the discrete nonlinear Schrodinger equation with
  subcubic potential*, arXiv:2605.29145 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function Metric Module Set TauCeti Topology
open scoped ContDiff

namespace BrouwerDegree

/-! ### Finite-set involution parity and smooth regular odd parity -/

section Helpers

/-- Summing an invariant integer weight over a finite set admitting a fixed-point-free involution
produces an even integer. -/
private lemma even_sum_of_involution {α : Type*} (s : Finset α)
    (σ : α → α) (w : α → ℤ)
    (hinv : ∀ x ∈ s, σ (σ x) = x)
    (hmem : ∀ x ∈ s, σ x ∈ s)
    (hne : ∀ x ∈ s, σ x ≠ x)
    (hw : ∀ x ∈ s, w (σ x) = w x) :
    Even (∑ x ∈ s, w x) := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    · let b := σ a
      have hb : b ∈ s := hmem a ha
      have hba : b ≠ a := hne a ha
      have hb_er : b ∈ s.erase a := Finset.mem_erase.2 ⟨hba, hb⟩
      let s' := (s.erase a).erase b
      have hsum : ∑ x ∈ s, w x = (w a + w b) + ∑ x ∈ s', w x := by
        rw [← Finset.add_sum_erase s w ha, ← Finset.add_sum_erase (s.erase a) w hb_er, add_assoc]
      rw [hsum]
      have hpair : Even (w a + w b) := by
        rw [show w b = w a from hw a ha]
        exact ⟨w a, rfl⟩
      refine hpair.add (ih s'.card ?_ s' ?_ ?_ ?_ ?_ rfl)
      · subst hn
        exact Finset.card_erase_le.trans_lt (Finset.card_erase_lt_of_mem ha)
      · intro x hx
        exact hinv x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
      · intro x hx
        have hx_er : x ∈ s.erase a := Finset.mem_of_mem_erase hx
        have hxs : x ∈ s := Finset.mem_of_mem_erase hx_er
        have hxb : x ≠ b := Finset.ne_of_mem_erase hx
        have hxa : x ≠ a := Finset.ne_of_mem_erase hx_er
        refine Finset.mem_erase.2 ⟨fun hσb ↦ hxa ?_, Finset.mem_erase.2 ⟨fun hσa ↦ hxb ?_,
          hmem x hxs⟩⟩
        · rw [← hinv x hxs, hσb]
          exact hinv a ha
        · rw [← hinv x hxs, hσa]
      · intro x hx
        exact hne x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
      · intro x hx
        exact hw x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An odd map `p : E → E` over `ℝ` vanishes at `0`. -/
private lemma map_zero_of_odd {p : E → E} (hodd : ∀ x, p (-x) = -p x) : p 0 = 0 := by
  have h := hodd 0
  rw [neg_zero] at h
  have h2 : (2 : ℝ) • p 0 = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.1 h
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- A nonzero vector in a real vector space is distinct from its negation. -/
private lemma neg_ne_self_of_ne_zero {x : E} (hx : x ≠ 0) : -x ≠ x := by
  intro h
  apply hx
  have h2 : (2 : ℝ) • x = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.1 h.symm
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- The Fréchet derivative of a globally differentiable odd map `p : E → E` is even:
`fderiv ℝ p (-x) = fderiv ℝ p x`. -/
private lemma fderiv_odd_neg {p : E → E} (hp : Differentiable ℝ p)
    (hodd : ∀ y, p (-y) = -p y) (x : E) :
    fderiv ℝ p (-x) = fderiv ℝ p x := by
  have h1 : HasFDerivAt (fun y ↦ p (-y))
      ((fderiv ℝ p (-x)).comp (-ContinuousLinearMap.id ℝ E)) x :=
    (hp (-x)).hasFDerivAt.comp x (hasFDerivAt_id x).neg
  have h2 : HasFDerivAt (fun y ↦ -p y) (-fderiv ℝ p x) x :=
    (hp x).hasFDerivAt.neg
  have hfun : (fun y ↦ p (-y)) = fun y ↦ -p y := funext hodd
  rw [hfun] at h1
  have heq := h1.unique h2
  ext v
  have hv := ContinuousLinearMap.ext_iff.1 heq (-v)
  simpa using hv

/-- If `d ≠ 0` in `ℝ`, then `(SignType.sign d : ℤ)` is odd (`±1`). -/
private lemma odd_coe_sign_of_ne_zero {d : ℝ} (hd : d ≠ 0) :
    Odd (SignType.sign d : ℤ) := by
  rcases lt_or_gt_of_ne hd with hlt | hgt
  · rw [sign_neg hlt]
    exact ⟨-1, by decide⟩
  · rw [sign_pos hgt]
    exact odd_one

variable [FiniteDimensional ℝ E]

/-- Regular-value parity step: if `p : E → E` is smooth, globally odd, avoids `0` on `frontier Ω`,
and has nonzero Jacobian determinant at every zero in `Ω` (with `0 ∈ Ω` and `-Ω ⊆ Ω`), then
`Odd (brouwerDegree p Ω 0)`. -/
private lemma odd_brouwerDegree_of_contDiff_regular_odd {p : E → E} {Ω : Set E}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (h0 : (0 : E) ∈ Ω)
    (hsym : ∀ x ∈ Ω, -x ∈ Ω) (hp : ContDiff ℝ ∞ p) (hodd : ∀ x, p (-x) = -p x)
    (hfr : (0 : E) ∉ p '' frontier Ω)
    (hreg : ∀ x ∈ Ω, p x = 0 → (fderiv ℝ p x).det ≠ 0) :
    Odd (brouwerDegree p Ω 0) := by
  classical
  have hp_diff : Differentiable ℝ p := hp.differentiable (by simp)
  have hderiv : ∀ x ∈ Ω, p x = 0 → HasFDerivAt p (fderiv ℝ p x) x :=
    fun x _ _ ↦ (hp_diff x).hasFDerivAt
  rw [brouwerDegree_eq_sum_sign_det hΩ hbdd hp.continuous.continuousOn hfr hderiv hreg]
  let Z := (finite_zeros_of_hasFDerivAt hΩ hbdd hp.continuous.continuousOn hfr hderiv hreg).toFinset
  change Odd (∑ x ∈ Z, (SignType.sign (fderiv ℝ p x).det : ℤ))
  have h0Z : (0 : E) ∈ Z := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨h0, map_zero_of_odd hodd⟩
  rw [← Finset.add_sum_erase Z _ h0Z]
  refine (odd_coe_sign_of_ne_zero (hreg 0 h0 (map_zero_of_odd hodd))).add_even ?_
  refine even_sum_of_involution (Z.erase 0) Neg.neg
    (fun x ↦ (SignType.sign (fderiv ℝ p x).det : ℤ))
    (fun x _ ↦ neg_neg x) ?_ ?_ ?_
  · intro x hx
    have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hx
    have hxZ : x ∈ Z := Finset.mem_of_mem_erase hx
    rw [Set.Finite.mem_toFinset] at hxZ
    refine Finset.mem_erase.2 ⟨neg_ne_zero.2 hx0, ?_⟩
    rw [Set.Finite.mem_toFinset]
    exact ⟨hsym x hxZ.1, by rw [hodd, hxZ.2, neg_zero]⟩
  · intro x hx
    exact neg_ne_self_of_ne_zero (Finset.ne_of_mem_erase hx)
  · intro x _
    rw [fderiv_odd_neg hp_diff hodd x]

/-! ### Tietze odd extension, smooth odd approximation, and odd regular perturbation -/

/-- Every finite-dimensional real normed space satisfies the Tietze extension property. -/
private lemma tietzeExtension_of_finiteDimensional (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] : TietzeExtension V :=
  TietzeExtension.of_homeo
    (Module.finBasis ℝ V).equivFun.toContinuousLinearEquiv.toHomeomorph

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- For any open set `Ω` invariant under negation (`∀ x ∈ Ω, -x ∈ Ω`), both `closure Ω` and
`frontier Ω` are invariant under negation. -/
theorem mapsTo_neg_closure_and_frontier {Ω : Set E} (hΩ : IsOpen Ω)
    (hsym : ∀ x ∈ Ω, -x ∈ Ω) :
    (∀ x ∈ closure Ω, -x ∈ closure Ω) ∧ (∀ x ∈ frontier Ω, -x ∈ frontier Ω) := by
  have hcl : MapsTo Neg.neg (closure Ω) (closure Ω) :=
    MapsTo.closure hsym continuous_neg
  refine ⟨hcl, fun x hx ↦ ?_⟩
  rw [hΩ.frontier_eq] at hx ⊢
  refine ⟨hcl hx.1, fun hnx ↦ hx.2 ?_⟩
  simpa using hsym (-x) hnx

/-- Any continuous map `f` on the closure of an open bounded symmetric set `Ω ⊆ E` that is odd and
nonvanishing on `frontier Ω` extends to a globally continuous odd map `g : E → E` agreeing with `f`
on `frontier Ω` and satisfying `brouwerDegree f Ω 0 = brouwerDegree g Ω 0`. -/
theorem exists_continuous_odd_eq_brouwerDegree {f : E → E} {Ω : Set E}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hsym : ∀ x ∈ Ω, -x ∈ Ω)
    (hf : ContinuousOn f (closure Ω)) (hodd : ∀ x ∈ frontier Ω, f (-x) = -f x)
    (hne : ∀ x ∈ frontier Ω, f x ≠ 0) :
    ∃ g : E → E, Continuous g ∧ (∀ x, g (-x) = -g x) ∧
      (∀ x ∈ frontier Ω, g x = f x) ∧ brouwerDegree f Ω 0 = brouwerDegree g Ω 0 := by
  obtain ⟨hsym_cl, _⟩ := mapsTo_neg_closure_and_frontier hΩ hsym
  let f₁ : E → E := fun x ↦ (2 : ℝ)⁻¹ • (f x - f (-x))
  have hf₁_cont : ContinuousOn f₁ (closure Ω) :=
    (hf.sub (hf.comp continuous_neg.continuousOn hsym_cl)).const_smul (2 : ℝ)⁻¹
  have hf₁_odd : ∀ x, f₁ (-x) = -f₁ x := fun x ↦ by
    dsimp only [f₁]
    rw [neg_neg]
    module
  have hf₁_fr : ∀ x ∈ frontier Ω, f₁ x = f x := fun x hx ↦ by
    dsimp only [f₁]
    rw [hodd x hx]
    module
  have hdeg₁ : brouwerDegree f Ω 0 = brouwerDegree f₁ Ω 0 := by
    refine brouwerDegree_eq_of_segment_ne hΩ hbdd hf hf₁_cont fun t _ x hx ↦ ?_
    have hseg : (1 - t) • f x + t • f₁ x = f x := by
      rw [hf₁_fr x hx]
      module
    rw [hseg]
    exact hne x hx
  have : TietzeExtension E := tietzeExtension_of_finiteDimensional E
  obtain ⟨g₀, hg₀⟩ := ContinuousMap.exists_restrict_eq isClosed_closure
    ⟨(closure Ω).domRestrict f₁, hf₁_cont.domRestrict⟩
  have hg₀_eq : ∀ x ∈ closure Ω, g₀ x = f₁ x := fun x hx ↦
    congrArg (fun k : C(closure Ω, E) ↦ k ⟨x, hx⟩) hg₀
  let g : E → E := fun x ↦ (2 : ℝ)⁻¹ • (g₀ x - g₀ (-x))
  have hg_cont : Continuous g := by fun_prop
  have hg_odd : ∀ x, g (-x) = -g x := fun x ↦ by
    dsimp only [g]
    rw [neg_neg]
    module
  have hg_cl : ∀ x ∈ closure Ω, g x = f₁ x := fun x hx ↦ by
    dsimp only [g]
    rw [hg₀_eq x hx, hg₀_eq (-x) (hsym_cl x hx), hf₁_odd x]
    module
  refine ⟨g, hg_cont, hg_odd, fun x hx ↦ (hg_cl x (frontier_subset_closure hx)).trans (hf₁_fr x hx),
    hdeg₁.trans (brouwerDegree_congr_on fun x hx ↦ (hg_cl x (subset_closure hx)).symm)⟩

/-- Every globally continuous odd map `g : E → E` on a finite-dimensional real normed space `E` can
be approximated uniformly within `ε > 0` on any compact symmetric subset `K ⊆ E` by a smooth
(`ContDiff ℝ ∞`) odd map `h : E → E`. -/
theorem exists_contDiff_odd_norm_sub_lt {g : E → E} {K : Set E} {ε : ℝ}
    (hg : Continuous g) (hodd : ∀ x, g (-x) = -g x) (hK : IsCompact K)
    (hsymK : ∀ x ∈ K, -x ∈ K) (hε : 0 < ε) :
    ∃ h : E → E, ContDiff ℝ ∞ h ∧ (∀ x, h (-x) = -h x) ∧ ∀ x ∈ K, ‖h x - g x‖ < ε := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have huc : UniformContinuousOn g (cthickening 1 K) :=
    hK.cthickening.uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨η, hη, hgη⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  obtain ⟨h₀, hh₀_smooth, hh₀_dist⟩ :=
    hg.exists_contDiff_dist_le_of_forall_mem_ball_dist_le (lt_min one_pos hη)
  have hh₀_le : ∀ x ∈ K, ‖h₀ x - g x‖ ≤ ε / 2 := by
    intro x hx
    rw [← dist_eq_norm]
    refine hh₀_dist x (ε / 2) fun y hy ↦ ?_
    rw [mem_ball, lt_min_iff] at hy
    exact (hgη _ (mem_cthickening_of_dist_le _ x _ _ hx hy.1.le) _
      (self_subset_cthickening _ hx) hy.2).le
  let h : E → E := fun x ↦ (2 : ℝ)⁻¹ • (h₀ x - h₀ (-x))
  refine ⟨h, (hh₀_smooth.sub (hh₀_smooth.comp contDiff_neg)).const_smul (2 : ℝ)⁻¹,
    fun x ↦ by dsimp only [h]; rw [neg_neg]; module, fun x hx ↦ ?_⟩
  have hdiff : h x - g x = (2 : ℝ)⁻¹ • ((h₀ x - g x) - (h₀ (-x) - g (-x))) := by
    dsimp only [h]
    have hg_sym : g x = (2 : ℝ)⁻¹ • (g x - g (-x)) := by rw [hodd x]; module
    conv_lhs => rw [hg_sym]
    module
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  calc
    (2 : ℝ)⁻¹ * ‖(h₀ x - g x) - (h₀ (-x) - g (-x))‖
      ≤ (2 : ℝ)⁻¹ * (‖h₀ x - g x‖ + ‖h₀ (-x) - g (-x)‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
    _ ≤ (2 : ℝ)⁻¹ * (ε / 2 + ε / 2) :=
        mul_le_mul_of_nonneg_left (add_le_add (hh₀_le x hx) (hh₀_le (-x) (hsymK x hx)))
          (by positivity)
    _ = ε / 2 := by ring
    _ < ε := half_lt_self hε

/-- Step 3a: For any continuous linear operator `L₀ : E →L[ℝ] E` and `ε₁ > 0`, there exists
`η ∈ (0, ε₁)` such that `(L₀ + η • id).det ≠ 0`. -/
private lemma exists_smul_id_add_det_ne_zero (L₀ : E →L[ℝ] E) {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ η ∈ Ioo (0 : ℝ) ε₁, (L₀ + η • ContinuousLinearMap.id ℝ E).det ≠ 0 := by
  let M : E →ₗ[ℝ] E := -L₀.toLinearMap
  have hfin : {η : ℝ | M.charpoly.IsRoot η}.Finite :=
    Polynomial.finite_setOfPred_isRoot M.charpoly_monic.ne_zero
  obtain ⟨η, hη_mem, hη_not_root⟩ := ((Ioo_infinite hε₁).sdiff hfin).nonempty
  refine ⟨η, hη_mem, ?_⟩
  have heval : M.charpoly.eval η = (L₀ + η • ContinuousLinearMap.id ℝ E).det := by
    rw [LinearMap.eval_charpoly]
    congr 1
    ext v
    simp [M, Algebra.algebraMap_eq_smul_one, add_comm]
  rw [← heval]
  exact hη_not_root

omit [FiniteDimensional ℝ E] in
/-- Total-derivative surjectivity for `Φ(x, A) = h₁ x + θ x • A x` whenever `h₁` and `θ` are
differentiable at `x`, `θ x = 1`, and `x ≠ 0`. -/
private lemma surjective_fderiv_bumpPerturb {h₁ : E → E} {θ : E → ℝ}
    (hh₁ : ContDiff ℝ ∞ h₁) (hθ : ContDiff ℝ ∞ θ) {x : E} (A : E →L[ℝ] E)
    (hθx : θ x = 1) (hx : x ≠ 0) :
    Surjective (fderiv ℝ (fun p : E × (E →L[ℝ] E) ↦ h₁ p.1 + θ p.1 • p.2 p.1) (x, A)) := by
  let Φ : E × (E →L[ℝ] E) → E := fun p ↦ h₁ p.1 + θ p.1 • p.2 p.1
  have hΦ_smooth : ContDiff ℝ ∞ Φ :=
    (hh₁.comp contDiff_fst).add ((hθ.comp contDiff_fst).smul (contDiff_snd.clm_apply contDiff_fst))
  have hΦ_diff : DifferentiableAt ℝ Φ (x, A) :=
    (hΦ_smooth.differentiable (by simp)) (x, A)
  have hinr : HasFDerivAt (fun A' : E →L[ℝ] E ↦ (x, A'))
      (ContinuousLinearMap.inr ℝ E (E →L[ℝ] E)) A :=
    (hasFDerivAt_const x A).prodMk (hasFDerivAt_id A)
  have hcomp : HasFDerivAt (fun A' : E →L[ℝ] E ↦ Φ (x, A'))
      ((fderiv ℝ Φ (x, A)).comp (ContinuousLinearMap.inr ℝ E (E →L[ℝ] E))) A :=
    hΦ_diff.hasFDerivAt.comp A hinr
  have hlin : HasFDerivAt (fun A' : E →L[ℝ] E ↦ Φ (x, A'))
      (ContinuousLinearMap.apply ℝ E x) A := by
    have hfun : (fun A' : E →L[ℝ] E ↦ Φ (x, A')) =
        fun A' : E →L[ℝ] E ↦ h₁ x + A' x := by
      ext A'
      simp [Φ, hθx]
    rw [hfun]
    exact (ContinuousLinearMap.apply ℝ E x).hasFDerivAt.const_add (h₁ x)
  have heq := hcomp.unique hlin
  intro w
  obtain ⟨φ, -, hφx⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.2 hx)
  let B : E →L[ℝ] E := (‖x‖⁻¹ • φ).smulRight w
  refine ⟨(0, B), ?_⟩
  have hB : ((fderiv ℝ Φ (x, A)).comp (ContinuousLinearMap.inr ℝ E (E →L[ℝ] E))) B = w := by
    rw [heq]
    simp [B, hφx, norm_ne_zero_iff.2 hx]
  simpa using hB

omit [FiniteDimensional ℝ E] in
/-- Nonemptiness of `frontier Ω` for a nonempty bounded open subset `Ω` of a nontrivial real normed
space. -/
private lemma frontier_nonempty_of_isBounded [Nontrivial E] {Ω : Set E}
    (hΩ_ne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) : (frontier Ω).Nonempty := by
  by_contra hfr
  rw [not_nonempty_iff_eq_empty, ← isClopen_iff_frontier_eq_empty, isClopen_iff] at hfr
  rcases hfr with rfl | rfl
  · exact hΩ_ne.ne_empty rfl
  · obtain ⟨R, hR⟩ := hbdd.subset_ball (0 : E)
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    let c : ℝ := max R 1 / ‖v‖
    have hmem : c • v ∈ (univ : Set E) := mem_univ _
    have hball := mem_ball_zero_iff.1 (hR hmem)
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_norm,
      abs_of_pos (lt_max_of_lt_right zero_lt_one), div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)]
      at hball
    exact hball.not_ge (le_max_left R 1)

/-- Step 3a (global): Approximate `g` by a `C^∞` odd map `h₁` with `(fderiv ℝ h₁ 0).det ≠ 0`,
uniform boundary lower bound `δ₁ ≤ ‖h₁ x‖` on `frontier Ω`, and equal Brouwer degree. -/
private lemma exists_contDiff_odd_origin_regular [Nontrivial E]
    {g : E → E} {Ω : Set E} (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (h0 : (0 : E) ∈ Ω) (hsym : ∀ x ∈ Ω, -x ∈ Ω)
    (hg : Continuous g) (hg_odd : ∀ x, g (-x) = -g x) (hg_ne : ∀ x ∈ frontier Ω, g x ≠ 0) :
    ∃ (h₁ : E → E) (δ₁ : ℝ), 0 < δ₁ ∧ ContDiff ℝ ∞ h₁ ∧ (∀ x, h₁ (-x) = -h₁ x) ∧
      (fderiv ℝ h₁ 0).det ≠ 0 ∧ (∀ x ∈ frontier Ω, δ₁ ≤ ‖h₁ x‖) ∧
      brouwerDegree g Ω 0 = brouwerDegree h₁ Ω 0 := by
  obtain ⟨hsym_cl, -⟩ := mapsTo_neg_closure_and_frontier hΩ hsym
  have hfr_comp : IsCompact (frontier Ω) :=
    hbdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hfr_ne : (frontier Ω).Nonempty := frontier_nonempty_of_isBounded ⟨0, h0⟩ hbdd
  obtain ⟨x_min, hx_min, hmin⟩ :=
    hfr_comp.exists_isMinOn hfr_ne (continuous_norm.comp hg).continuousOn
  let δ : ℝ := ‖g x_min‖
  have hδ_pos : 0 < δ := norm_pos_iff.2 (hg_ne x_min hx_min)
  have hδ_le : ∀ x ∈ frontier Ω, δ ≤ ‖g x‖ := fun x hx ↦ hmin hx
  obtain ⟨h, hh_smooth, hh_odd, hh_lt⟩ := exists_contDiff_odd_norm_sub_lt hg hg_odd
    hbdd.isCompact_closure hsym_cl (half_pos hδ_pos)
  have hdeg_gh : brouwerDegree g Ω 0 = brouwerDegree h Ω 0 := by
    refine brouwerDegree_eq_of_norm_sub_lt hΩ hbdd hg.continuousOn hh_smooth.continuous.continuousOn
      fun x hx ↦ ?_
    rw [sub_zero]
    exact (hh_lt x (frontier_subset_closure hx)).trans_le
      ((half_lt_self hδ_pos).le.trans (hδ_le x hx))
  have hh_fr : ∀ x ∈ frontier Ω, δ / 2 ≤ ‖h x‖ := fun x hx ↦ by
    have htri := norm_le_insert' (g x) (h x)
    have hlt := hh_lt x (frontier_subset_closure hx)
    rw [norm_sub_rev] at htri
    linarith [hδ_le x hx]
  obtain ⟨R₀, hR₀⟩ := hbdd.isCompact_closure.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_max_of_lt_right zero_lt_one
  have hR_le : ∀ x ∈ closure Ω, ‖x‖ ≤ R := fun x hx ↦
    (mem_closedBall_zero_iff.1 (hR₀ hx)).trans (le_max_left R₀ 1)
  obtain ⟨η, ⟨hη_pos, hη_lt⟩, hη_det⟩ :=
    exists_smul_id_add_det_ne_zero (fderiv ℝ h 0) (div_pos hδ_pos (mul_pos four_pos hR_pos))
  let h₁ : E → E := fun x ↦ h x + η • x
  have hh₁_smooth : ContDiff ℝ ∞ h₁ := hh_smooth.add (contDiff_id.const_smul η)
  have hh₁_odd : ∀ x, h₁ (-x) = -h₁ x := fun x ↦ by
    dsimp only [h₁]; rw [hh_odd x]; module
  have hh₁_deriv0 : (fderiv ℝ h₁ 0).det ≠ 0 := by
    have hd : HasFDerivAt h₁ (fderiv ℝ h 0 + η • ContinuousLinearMap.id ℝ E) 0 :=
      ((hh_smooth.differentiable (by simp)) 0).hasFDerivAt.add
        ((hasFDerivAt_id (0 : E)).const_smul η)
    rwa [hd.fderiv]
  have hh₁_bound : ∀ x ∈ closure Ω, ‖h₁ x - h x‖ < δ / 4 := fun x hx ↦ by
    have hsub : h₁ x - h x = η • x := add_sub_cancel_left (h x) (η • x)
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos]
    calc
      η * ‖x‖ ≤ η * R := mul_le_mul_of_nonneg_left (hR_le x hx) hη_pos.le
      _ < (δ / (4 * R)) * R := mul_lt_mul_of_pos_right hη_lt hR_pos
      _ = δ / 4 := by field_simp
  have hdeg_hh₁ : brouwerDegree h Ω 0 = brouwerDegree h₁ Ω 0 := by
    refine brouwerDegree_eq_of_norm_sub_lt hΩ hbdd hh_smooth.continuous.continuousOn
      hh₁_smooth.continuous.continuousOn fun x hx ↦ ?_
    rw [sub_zero]
    linarith [hh₁_bound x (frontier_subset_closure hx), hh_fr x hx]
  have hh₁_fr : ∀ x ∈ frontier Ω, δ / 4 ≤ ‖h₁ x‖ := fun x hx ↦ by
    have htri := norm_le_insert' (h x) (h₁ x)
    rw [norm_sub_rev] at htri
    linarith [hh₁_bound x (frontier_subset_closure hx), hh_fr x hx]
  exact ⟨h₁, δ / 4, by positivity, hh₁_smooth, hh₁_odd, hh₁_deriv0, hh₁_fr,
    hdeg_gh.trans hdeg_hh₁⟩

/-- Step 3b: Perturb a globally continuous odd map `g : E → E` avoiding `0` on `frontier Ω` (in a
nontrivial space `E`) to a `C^∞` odd map `p : E → E` having the same Brouwer degree on `Ω` at `0`,
avoiding `0` on `frontier Ω`, and having nonzero Jacobian determinant at every zero in `Ω`. -/
private lemma exists_contDiff_odd_regular_eq_brouwerDegree [Nontrivial E]
    {g : E → E} {Ω : Set E} (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (h0 : (0 : E) ∈ Ω) (hsym : ∀ x ∈ Ω, -x ∈ Ω)
    (hg : Continuous g) (hg_odd : ∀ x, g (-x) = -g x) (hg_ne : ∀ x ∈ frontier Ω, g x ≠ 0) :
    ∃ p : E → E, ContDiff ℝ ∞ p ∧ (∀ x, p (-x) = -p x) ∧
      (0 : E) ∉ p '' frontier Ω ∧ brouwerDegree g Ω 0 = brouwerDegree p Ω 0 ∧
      ∀ x ∈ Ω, p x = 0 → (fderiv ℝ p x).det ≠ 0 := by
  obtain ⟨h₁, δ₁, hδ₁_pos, hh₁_smooth, hh₁_odd, hh₁_deriv0, hh₁_fr, hdeg_gh₁⟩ :=
    exists_contDiff_odd_origin_regular hΩ hbdd h0 hsym hg hg_odd hg_ne
  obtain ⟨R₀, hR₀⟩ := hbdd.isCompact_closure.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_max_of_lt_right zero_lt_one
  have hR_le : ∀ x ∈ closure Ω, ‖x‖ ≤ R := fun x hx ↦
    (mem_closedBall_zero_iff.1 (hR₀ hx)).trans (le_max_left R₀ 1)
  have hopen_det : IsOpen (Ω ∩ {x : E | (fderiv ℝ h₁ x).det ≠ 0}) :=
    hΩ.inter (isOpen_ne.preimage
      (ContinuousLinearMap.continuous_det.comp (hh₁_smooth.continuous_fderiv (by simp))))
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ :=
    Metric.mem_nhds_iff.1 (hopen_det.mem_nhds ⟨h0, hh₁_deriv0⟩)
  let r : ℝ := r₀ / 3
  have hr_pos : 0 < r := by positivity
  have hball_sub : closedBall (0 : E) (2 * r) ⊆ Ω ∩ {x : E | (fderiv ℝ h₁ x).det ≠ 0} :=
    (closedBall_subset_ball (by dsimp only [r]; linarith)).trans hr₀_sub
  let b : ContDiffBump (0 : E) := ⟨r, 2 * r, hr_pos, by linarith⟩
  let θ : E → ℝ := fun x ↦ 1 - b x
  have hθ_smooth : ContDiff ℝ ∞ θ := contDiff_const.sub b.contDiff
  have hθ_even : ∀ x, θ (-x) = θ x := fun x ↦ by dsimp only [θ]; rw [b.neg x]
  have hθ_abs : ∀ x, |θ x| ≤ 1 := fun x ↦
    abs_le.2 ⟨by linarith [b.le_one (x := x)], by linarith [b.nonneg (x := x)]⟩
  have hθ_one : ∀ x, 2 * r ≤ ‖x‖ → θ x = 1 := fun x hx ↦ by
    have hbx : b x = 0 := b.zero_of_le_dist (by simpa [b] using hx)
    simp [θ, hbx]
  let Λ := E →L[ℝ] E
  let Φ : E × Λ → E := fun z ↦ h₁ z.1 + θ z.1 • z.2 z.1
  have hΦ_smooth : ContDiff ℝ ∞ Φ :=
    (hh₁_smooth.comp contDiff_fst).add
      ((hθ_smooth.comp contDiff_fst).smul (contDiff_snd.clm_apply contDiff_fst))
  let DxΦ : E × Λ → E →L[ℝ] E :=
    fun z ↦ (fderiv ℝ Φ z).comp (ContinuousLinearMap.inl ℝ E Λ)
  have hDxΦ_eq : ∀ x (A : Λ), fderiv ℝ (fun y ↦ Φ (y, A)) x = DxΦ (x, A) := by
    intro x A
    have hinl : HasFDerivAt (fun y : E ↦ (y, A)) (ContinuousLinearMap.inl ℝ E Λ) x :=
      (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) A x)
    have hd : HasFDerivAt (Φ ∘ fun y : E ↦ (y, A)) (DxΦ (x, A)) x :=
      ((hΦ_smooth.differentiable (by simp)) (x, A)).hasFDerivAt.comp x hinl
    exact hd.fderiv
  have hDxΦ_cont : Continuous fun z : E × Λ ↦ (DxΦ z).det := by
    refine ContinuousLinearMap.continuous_det.comp ?_
    exact ((ContinuousLinearMap.compL ℝ E (E × Λ) E).flip
      (ContinuousLinearMap.inl ℝ E Λ)).continuous.comp
      (hΦ_smooth.continuous_fderiv (by simp))
  have hW_sub : closedBall (0 : E) (2 * r) ×ˢ ({0} : Set Λ) ⊆ {z : E × Λ | (DxΦ z).det ≠ 0} := by
    rintro ⟨x, A⟩ ⟨hx, hA⟩
    have hA0 : A = 0 := mem_singleton_iff.1 hA
    subst hA0
    change (DxΦ (x, 0)).det ≠ 0
    rw [← hDxΦ_eq x 0]
    have hΦ0 : (fun y ↦ Φ (y, 0)) = h₁ := by ext y; simp [Φ]
    rw [hΦ0]
    exact (hball_sub hx).2
  obtain ⟨U_E, U_Λ, -, hU_Λ_open, hcb_UE, h0_U_Λ, hprod_sub⟩ :=
    generalized_tube_lemma (isCompact_closedBall (0 : E) (2 * r)) isCompact_singleton
      (isOpen_ne.preimage hDxΦ_cont) hW_sub
  obtain ⟨ε_det, hε_det_pos, hε_det_sub⟩ :=
    Metric.mem_nhds_iff.1 (hU_Λ_open.mem_nhds (h0_U_Λ (mem_singleton 0)))
  let ε₂ : ℝ := min ε_det (δ₁ / (2 * R))
  have hε₂_pos : 0 < ε₂ := lt_min hε_det_pos (div_pos hδ₁_pos (by positivity))
  let U : Set (E × Λ) := (Ω \ closedBall 0 (2 * r)) ×ˢ univ
  have hdense : Dense {A : Λ | IsRegularParameterOn Φ U 0 A} := by
    refine dense_setOf_isRegularParameterOn (fun z _ _ ↦ hΦ_smooth.contDiffAt)
      (fun z hz _ ↦ ?_) (by simp)
    have hnorm : 2 * r < ‖z.1‖ := by
      simpa [mem_closedBall_zero_iff] using hz.1.2
    exact surjective_fderiv_bumpPerturb hh₁_smooth hθ_smooth z.2 (hθ_one z.1 hnorm.le)
      (norm_pos_iff.1 ((by positivity : (0 : ℝ) < 2 * r).trans hnorm))
  obtain ⟨A₀, hA₀_ball, hA₀_reg⟩ :=
    hdense.inter_open_nonempty (ball (0 : Λ) ε₂) isOpen_ball ⟨0, mem_ball_self hε₂_pos⟩
  rw [mem_ball_zero_iff] at hA₀_ball
  let p : E → E := fun x ↦ Φ (x, A₀)
  have hp_smooth : ContDiff ℝ ∞ p :=
    hΦ_smooth.comp (contDiff_id.prodMk contDiff_const)
  have hp_odd : ∀ x, p (-x) = -p x := fun x ↦ by
    dsimp only [p, Φ]
    rw [hh₁_odd x, hθ_even x, map_neg]
    module
  have hp_bound : ∀ x ∈ closure Ω, ‖p x - h₁ x‖ < δ₁ / 2 := fun x hx ↦ by
    have hsub : p x - h₁ x = θ x • A₀ x := add_sub_cancel_left (h₁ x) (θ x • A₀ x)
    rw [hsub, norm_smul, Real.norm_eq_abs]
    calc
      |θ x| * ‖A₀ x‖ ≤ 1 * (‖A₀‖ * ‖x‖) :=
        mul_le_mul (hθ_abs x) (A₀.le_opNorm x) (norm_nonneg _) zero_le_one
      _ ≤ ‖A₀‖ * R := by simpa using mul_le_mul_of_nonneg_left (hR_le x hx) (norm_nonneg A₀)
      _ < (δ₁ / (2 * R)) * R :=
        mul_lt_mul_of_pos_right (hA₀_ball.trans_le (min_le_right _ _)) hR_pos
      _ = δ₁ / 2 := by field_simp
  have hdeg_h₁p : brouwerDegree h₁ Ω 0 = brouwerDegree p Ω 0 := by
    refine brouwerDegree_eq_of_norm_sub_lt hΩ hbdd hh₁_smooth.continuous.continuousOn
      hp_smooth.continuous.continuousOn fun x hx ↦ ?_
    rw [sub_zero]
    linarith [hp_bound x (frontier_subset_closure hx), hh₁_fr x hx]
  have hp_fr : (0 : E) ∉ p '' frontier Ω := by
    rintro ⟨x, hx, hpx⟩
    have hlt := hp_bound x (frontier_subset_closure hx)
    rw [hpx, zero_sub, norm_neg] at hlt
    linarith [hh₁_fr x hx]
  refine ⟨p, hp_smooth, hp_odd, hp_fr, hdeg_gh₁.trans hdeg_h₁p, fun x hxΩ hpx ↦ ?_⟩
  by_cases hx_cb : x ∈ closedBall (0 : E) (2 * r)
  · rw [hDxΦ_eq x A₀]
    exact hprod_sub ⟨hcb_UE hx_cb,
      hε_det_sub (mem_ball_zero_iff.2 (hA₀_ball.trans_le (min_le_left _ _)))⟩
  · have hsurj : Surjective (fderiv ℝ p x) := by
      rw [hDxΦ_eq x A₀]
      exact isRegularParameterOn_iff.1 hA₀_reg x ⟨⟨hxΩ, hx_cb⟩, mem_univ A₀⟩ hpx
    have hbij : Bijective (fderiv ℝ p x).toLinearMap :=
      ⟨LinearMap.injective_iff_surjective.2 hsurj, hsurj⟩
    exact (LinearEquiv.ofBijective _ hbij).isUnit_det'.ne_zero

end Helpers

/-! ### Borsuk's odd-mapping theorem and specializations -/

section MainTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Borsuk's odd-mapping theorem**: if `Ω ⊆ E` is a bounded open subset of a finite-dimensional
real normed space `E` with `0 ∈ Ω` and `-Ω ⊆ Ω`, and `f : E → E` is continuous on `closure Ω` and
satisfies `f (-x) = -f x` and `f x ≠ 0` for every `x ∈ frontier Ω`, then `brouwerDegree f Ω 0` is
an odd integer. -/
theorem odd_brouwerDegree_of_symmetric_of_odd {f : E → E} {Ω : Set E}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (h0 : (0 : E) ∈ Ω)
    (hsym : ∀ x ∈ Ω, -x ∈ Ω)
    (hf : ContinuousOn f (closure Ω))
    (hodd : ∀ x ∈ frontier Ω, f (-x) = -f x)
    (hne : ∀ x ∈ frontier Ω, f x ≠ 0) :
    Odd (brouwerDegree f Ω 0) := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · rw [brouwerDegree_congr_on (fun x _ ↦ Subsingleton.elim (f x) (id x)),
      brouwerDegree_id_of_mem hΩ h0]
    exact odd_one
  · obtain ⟨g, hg_cont, hg_odd, hg_fr, hdeg_fg⟩ :=
      exists_continuous_odd_eq_brouwerDegree hΩ hbdd hsym hf hodd hne
    obtain ⟨p, hp_smooth, hp_odd, hp_fr, hdeg_gp, hp_reg⟩ :=
      exists_contDiff_odd_regular_eq_brouwerDegree hΩ hbdd h0 hsym hg_cont hg_odd
        fun x hx ↦ hg_fr x hx ▸ hne x hx
    rw [hdeg_fg, hdeg_gp]
    exact odd_brouwerDegree_of_contDiff_regular_odd hΩ hbdd h0 hsym hp_smooth hp_odd hp_fr hp_reg

/-- Specialization of `BrouwerDegree.odd_brouwerDegree_of_symmetric_of_odd` when `f` is odd on
all of `closure Ω`. -/
theorem odd_brouwerDegree_of_odd_on_closure {f : E → E} {Ω : Set E}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (h0 : (0 : E) ∈ Ω)
    (hsym : ∀ x ∈ Ω, -x ∈ Ω) (hf : ContinuousOn f (closure Ω))
    (hodd : ∀ x ∈ closure Ω, f (-x) = -f x)
    (hne : ∀ x ∈ frontier Ω, f x ≠ 0) :
    Odd (brouwerDegree f Ω 0) :=
  odd_brouwerDegree_of_symmetric_of_odd hΩ hbdd h0 hsym hf
    (fun x hx ↦ hodd x (frontier_subset_closure hx)) hne

/-- Specialization of `BrouwerDegree.odd_brouwerDegree_of_symmetric_of_odd` when `f : E → E` is
globally odd. -/
theorem odd_brouwerDegree_of_odd {f : E → E} {Ω : Set E}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (h0 : (0 : E) ∈ Ω)
    (hsym : ∀ x ∈ Ω, -x ∈ Ω) (hf : ContinuousOn f (closure Ω))
    (hodd : ∀ x, f (-x) = -f x)
    (hne : ∀ x ∈ frontier Ω, f x ≠ 0) :
    Odd (brouwerDegree f Ω 0) :=
  odd_brouwerDegree_of_symmetric_of_odd hΩ hbdd h0 hsym hf (fun x _ ↦ hodd x) hne

/-- **Borsuk's theorem on open balls**: if `0 < R`, `f : E → E` is continuous on
`Metric.closedBall 0 R`, and `f` is odd and nonvanishing on `Metric.sphere 0 R`, then
`brouwerDegree f (Metric.ball 0 R) 0` is odd. -/
theorem odd_brouwerDegree_ball_of_odd {f : E → E} {R : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (closedBall 0 R))
    (hodd : ∀ x ∈ sphere (0 : E) R, f (-x) = -f x)
    (hne : ∀ x ∈ sphere (0 : E) R, f x ≠ 0) :
    Odd (brouwerDegree f (ball 0 R) 0) :=
  odd_brouwerDegree_of_symmetric_of_odd isOpen_ball isBounded_ball (mem_ball_self hR)
    (fun x hx ↦ by simpa using hx) (hf.mono closure_ball_subset_closedBall)
    (fun x hx ↦ hodd x (frontier_ball_subset_sphere hx))
    (fun x hx ↦ hne x (frontier_ball_subset_sphere hx))

end MainTheorem

/-! ### Nonvanishing degree, zero existence, and the Borsuk–Ulam theorem -/

section Corollaries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Under the hypotheses of Borsuk's odd-mapping theorem, `brouwerDegree f Ω 0 ≠ 0`. -/
theorem brouwerDegree_ne_zero_of_symmetric_of_odd {f : E → E} {Ω : Set E}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (h0 : (0 : E) ∈ Ω)
    (hsym : ∀ x ∈ Ω, -x ∈ Ω) (hf : ContinuousOn f (closure Ω))
    (hodd : ∀ x ∈ frontier Ω, f (-x) = -f x)
    (hne : ∀ x ∈ frontier Ω, f x ≠ 0) :
    brouwerDegree f Ω 0 ≠ 0 := by
  intro hzero
  have h := odd_brouwerDegree_of_symmetric_of_odd hΩ hbdd h0 hsym hf hodd hne
  rw [hzero] at h
  exact Int.not_odd_zero h

/-- For a globally odd map `f : E → E` continuous on `closure Ω` and nonvanishing on `frontier Ω`,
`brouwerDegree f Ω 0 ≠ 0`. -/
theorem brouwerDegree_ne_zero_of_odd {f : E → E} {Ω : Set E}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (h0 : (0 : E) ∈ Ω)
    (hsym : ∀ x ∈ Ω, -x ∈ Ω) (hf : ContinuousOn f (closure Ω))
    (hodd : ∀ x, f (-x) = -f x)
    (hne : ∀ x ∈ frontier Ω, f x ≠ 0) :
    brouwerDegree f Ω 0 ≠ 0 :=
  brouwerDegree_ne_zero_of_symmetric_of_odd hΩ hbdd h0 hsym hf (fun x _ ↦ hodd x) hne

/-- On `Metric.ball 0 R` (`0 < R`), a map continuous on `Metric.closedBall 0 R` and odd and
nonvanishing on `Metric.sphere 0 R` satisfies `brouwerDegree f (Metric.ball 0 R) 0 ≠ 0`. -/
theorem brouwerDegree_ball_ne_zero_of_odd {f : E → E} {R : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (closedBall 0 R))
    (hodd : ∀ x ∈ sphere (0 : E) R, f (-x) = -f x)
    (hne : ∀ x ∈ sphere (0 : E) R, f x ≠ 0) :
    brouwerDegree f (ball 0 R) 0 ≠ 0 := by
  intro hzero
  have h := odd_brouwerDegree_ball_of_odd hR hf hodd hne
  rw [hzero] at h
  exact Int.not_odd_zero h

/-- If `Ω` is bounded, open, symmetric about `0`, and contains `0`, and `f` is continuous on
`closure Ω` and odd and nonvanishing on `frontier Ω`, then `f` has a zero in `Ω` (even if `f` is
not odd in the interior of `Ω`). -/
theorem exists_mem_open_eq_zero_of_symmetric_of_odd {f : E → E} {Ω : Set E}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (h0 : (0 : E) ∈ Ω)
    (hsym : ∀ x ∈ Ω, -x ∈ Ω) (hf : ContinuousOn f (closure Ω))
    (hodd : ∀ x ∈ frontier Ω, f (-x) = -f x)
    (hne : ∀ x ∈ frontier Ω, f x ≠ 0) :
    ∃ x ∈ Ω, f x = 0 :=
  exists_mem_and_eq_of_brouwerDegree_ne_zero
    (brouwerDegree_ne_zero_of_symmetric_of_odd hΩ hbdd h0 hsym hf hodd hne)

/-- If `Ω` is bounded, open, symmetric about `0`, and contains `0`, and `f` is continuous on
`closure Ω` and odd on `frontier Ω`, then `f` vanishes either in `Ω` or on `frontier Ω`. -/
theorem exists_zero_or_frontier_zero_of_symmetric_of_odd {f : E → E} {Ω : Set E}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (h0 : (0 : E) ∈ Ω)
    (hsym : ∀ x ∈ Ω, -x ∈ Ω) (hf : ContinuousOn f (closure Ω))
    (hodd : ∀ x ∈ frontier Ω, f (-x) = -f x) :
    (∃ x ∈ Ω, f x = 0) ∨ (∃ x ∈ frontier Ω, f x = 0) := by
  by_cases hfr : ∃ x ∈ frontier Ω, f x = 0
  · exact Or.inr hfr
  · push Not at hfr
    exact Or.inl (exists_mem_open_eq_zero_of_symmetric_of_odd hΩ hbdd h0 hsym hf hodd hfr)

/-- **Boundary-odd zero existence**: if `Ω` is bounded, open, symmetric about `0`, and contains
`0`, and `f : E → E` is continuous on `closure Ω` and satisfies `f (-x) = -f x` on `frontier Ω`,
then `f` has at least one zero in `closure Ω`. -/
theorem exists_mem_and_eq_zero_of_symmetric_of_odd {f : E → E} {Ω : Set E}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (h0 : (0 : E) ∈ Ω)
    (hsym : ∀ x ∈ Ω, -x ∈ Ω) (hf : ContinuousOn f (closure Ω))
    (hodd : ∀ x ∈ frontier Ω, f (-x) = -f x) :
    ∃ x ∈ closure Ω, f x = 0 := by
  rcases exists_zero_or_frontier_zero_of_symmetric_of_odd hΩ hbdd h0 hsym hf hodd with
    ⟨x, hx, hfx⟩ | ⟨x, hx, hfx⟩
  · exact ⟨x, subset_closure hx, hfx⟩
  · exact ⟨x, frontier_subset_closure hx, hfx⟩

/-- Every map `f : E → E` continuous on `Metric.closedBall 0 R` (`0 < R`) and odd on
`Metric.sphere 0 R` admits at least one zero in `Metric.closedBall 0 R`. -/
theorem exists_zero_closedBall_of_odd_sphere {f : E → E} {R : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (closedBall 0 R))
    (hodd : ∀ x ∈ sphere (0 : E) R, f (-x) = -f x) :
    ∃ x ∈ closedBall (0 : E) R, f x = 0 := by
  obtain ⟨x, hx, hfx⟩ := exists_mem_and_eq_zero_of_symmetric_of_odd isOpen_ball isBounded_ball
    (mem_ball_self hR) (fun y hy ↦ by simpa using hy) (hf.mono closure_ball_subset_closedBall)
    (fun y hy ↦ hodd y (frontier_ball_subset_sphere hy))
  exact ⟨x, closure_ball_subset_closedBall hx, hfx⟩

/-- **Borsuk–Ulam theorem on finite-dimensional real normed spaces**: if
`Module.finrank ℝ F < Module.finrank ℝ E` and `0 < R`, then every map `g : E → F` continuous on
`Metric.sphere (0 : E) R` identifies at least one antipodal pair `x, -x ∈ Metric.sphere 0 R`. -/
theorem exists_mem_sphere_map_neg_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {g : E → F} {R : ℝ}
    (hdim : finrank ℝ F < finrank ℝ E) (hR : 0 < R)
    (hg : ContinuousOn g (sphere (0 : E) R)) :
    ∃ x ∈ sphere (0 : E) R, g (-x) = g x := by
  by_contra! hne
  have hposE : 0 < finrank ℝ E := Nat.zero_le (finrank ℝ F) |>.trans_lt hdim
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hposE
  have : TietzeExtension F := tietzeExtension_of_finiteDimensional F
  obtain ⟨gExt, hgExt⟩ := ContinuousMap.exists_restrict_eq isClosed_sphere
    ⟨(sphere (0 : E) R).domRestrict g, hg.domRestrict⟩
  have hgExt_eq : ∀ x ∈ sphere (0 : E) R, gExt x = g x := fun x hx ↦
    congrArg (fun k : C(sphere (0 : E) R, F) ↦ k ⟨x, hx⟩) hgExt
  let bF := Module.finBasis ℝ F
  let bE := Module.finBasis ℝ E
  let ι₀ : F →ₗ[ℝ] E := bF.constr ℝ fun i ↦ bE (Fin.castLT i (i.isLt.trans hdim))
  let π₀ : E →ₗ[ℝ] F := bE.constr ℝ fun j ↦ if hj : j.val < finrank ℝ F then bF ⟨j.val, hj⟩ else 0
  have hπι : π₀.comp ι₀ = LinearMap.id := bF.ext fun i ↦ by
    simp only [LinearMap.comp_apply, LinearMap.id_apply, ι₀, π₀, Basis.constr_basis,
      Fin.val_castLT, i.isLt, ↓reduceDIte]
  have hι_inj : Injective ι₀ := fun y₁ y₂ hy ↦ by
    simpa using (LinearMap.congr_fun hπι y₁).symm.trans
      ((congrArg π₀ hy).trans (LinearMap.congr_fun hπι y₂))
  let ι : F →L[ℝ] E := ι₀.toContinuousLinearMap
  let f : E → E := fun x ↦ ι (gExt x - gExt (-x))
  have hf_cont : Continuous f := ι.continuous.comp (gExt.continuous.sub (gExt.continuous.comp
    continuous_neg))
  have hf_odd : ∀ x, f (-x) = -f x := fun x ↦ by
    dsimp only [f]; rw [neg_neg, ← map_neg, neg_sub]
  have hf_ne : ∀ x ∈ sphere (0 : E) R, f x ≠ 0 := by
    intro x hx hfx
    have hnx : -x ∈ sphere (0 : E) R := by simpa using hx
    have hsub : gExt x - gExt (-x) = 0 := hι_inj (hfx.trans (map_zero ι₀).symm)
    exact hne x hx (by rw [← hgExt_eq (-x) hnx, ← hgExt_eq x hx, sub_eq_zero.1 hsub])
  have hdeg_ne : brouwerDegree f (ball 0 R) 0 ≠ 0 :=
    brouwerDegree_ball_ne_zero_of_odd hR hf_cont.continuousOn (fun x _ ↦ hf_odd x) hf_ne
  have hsph_ne : (sphere (0 : E) R).Nonempty := NormedSpace.sphere_nonempty.2 hR.le
  obtain ⟨x_min, hx_min, hmin⟩ :=
    (isCompact_sphere (0 : E) R).exists_isMinOn hsph_ne (continuous_norm.comp hf_cont).continuousOn
  let μ : ℝ := ‖f x_min‖
  have hμ_pos : 0 < μ := norm_pos_iff.2 (hf_ne x_min hx_min)
  let lastIdx : Fin (finrank ℝ E) := ⟨finrank ℝ E - 1, Nat.sub_lt hposE zero_lt_one⟩
  let w : E := bE lastIdx
  have hw_ne : w ≠ 0 := bE.ne_zero lastIdx
  have hπw : π₀ w = 0 := by
    have hge : ¬lastIdx.val < finrank ℝ F := by dsimp [lastIdx]; omega
    simp only [w, π₀, Basis.constr_basis, hge, ↓reduceDIte]
  have hw_notMem : w ∉ LinearMap.range ι₀ := by
    rintro ⟨y, hy⟩
    have hy0 : y = 0 := by
      calc
        y = (π₀.comp ι₀) y := (LinearMap.congr_fun hπι y).symm
        _ = π₀ w := congrArg π₀ hy
        _ = 0 := hπw
    exact hw_ne (by simpa [hy0] using hy.symm)
  let c : ℝ := (μ / 2) / ‖w‖
  have hc_pos : 0 < c := div_pos (half_pos hμ_pos) (norm_pos_iff.2 hw_ne)
  let v : E := c • w
  have hv_norm : ‖v‖ = μ / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos,
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw_ne)]
  have hdeg_v : brouwerDegree f (ball 0 R) v = brouwerDegree f (ball 0 R) 0 := by
    rw [← brouwerDegree_sub_const]
    refine (brouwerDegree_eq_of_norm_sub_lt isOpen_ball isBounded_ball hf_cont.continuousOn
      (hf_cont.continuousOn.sub continuousOn_const) fun x hx ↦ ?_).symm
    have hxs : x ∈ sphere (0 : E) R := frontier_ball_subset_sphere hx
    have hsub : f x - v - f x = -v := sub_sub_cancel_left (f x) v
    change ‖(f x - v) - f x‖ < ‖f x - 0‖
    rw [hsub, norm_neg, sub_zero, hv_norm]
    exact (half_lt_self hμ_pos).trans_le (hmin hxs)
  obtain ⟨x₀, -, hx₀⟩ := exists_mem_and_eq_of_brouwerDegree_ne_zero (hdeg_v.symm ▸ hdeg_ne)
  apply hw_notMem
  refine ⟨c⁻¹ • (gExt x₀ - gExt (-x₀)), ?_⟩
  rw [map_smul]
  change c⁻¹ • f x₀ = w
  rw [hx₀, inv_smul_smul₀ hc_pos.ne']

end Corollaries

/-! ### All-dimension antipodal degree and hypothesis-sharpness benchmarks -/

section Benchmarks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Sign of `(-1 : ℝ) ^ d` coerced to `ℤ` equals `(-1 : ℤ) ^ d` for every `d : ℕ`. -/
private lemma coe_sign_neg_one_pow (d : ℕ) :
    (SignType.sign ((-1 : ℝ) ^ d) : ℤ) = (-1 : ℤ) ^ d := by
  rcases Nat.even_or_odd d with hd | hd
  · rw [hd.neg_one_pow, hd.neg_one_pow]
    simp
  · rw [hd.neg_one_pow, hd.neg_one_pow]
    simp

/-- **All-dimension antipodal degree**: on any bounded open subset `Ω ⊆ E` containing `0`, the
antipodal map `x ↦ -x` has Brouwer degree `(-1 : ℤ) ^ Module.finrank ℝ E` at `0`. -/
theorem brouwerDegree_neg_of_zero_mem {Ω : Set E} (hΩ : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (h0 : (0 : E) ∈ Ω) :
    brouwerDegree (fun x : E ↦ -x) Ω 0 = (-1 : ℤ) ^ finrank ℝ E := by
  have hdet : (-ContinuousLinearMap.id ℝ E).det = (-1 : ℝ) ^ finrank ℝ E := by
    have hsmul : ((-ContinuousLinearMap.id ℝ E).toLinearMap) = (-1 : ℝ) • LinearMap.id := by
      ext x; simp
    rw [ContinuousLinearMap.det, hsmul, LinearMap.det_smul, LinearMap.det_id, mul_one]
  have hdet_ne : (-ContinuousLinearMap.id ℝ E).det ≠ 0 := by
    rw [hdet]
    exact pow_ne_zero _ (by norm_num)
  have hdeg := brouwerDegree_eq_sign_det_of_unique hΩ hbdd continuous_neg.continuousOn h0 neg_zero
    (fun x _ hx ↦ neg_eq_zero.1 hx) (hasFDerivAt_id (0 : E)).neg hdet_ne
  rw [hdeg, hdet, coe_sign_neg_one_pow]

/-- On `Metric.ball (0 : E) R` with `0 < R`, the antipodal map `x ↦ -x` has Brouwer degree
`(-1 : ℤ) ^ Module.finrank ℝ E` at `0`. -/
theorem brouwerDegree_neg_ball {R : ℝ} (hR : 0 < R) :
    brouwerDegree (fun x : E ↦ -x) (ball 0 R) 0 = (-1 : ℤ) ^ finrank ℝ E :=
  brouwerDegree_neg_of_zero_mem isOpen_ball isBounded_ball (mem_ball_self hR)

/-- Parity evaluation of the antipodal degree on `Metric.ball (0 : E) R` (`0 < R`): `+1` in even
dimension and `-1` in odd dimension. -/
theorem brouwerDegree_neg_ball_odd_even {R : ℝ} (hR : 0 < R) :
    (Even (finrank ℝ E) → brouwerDegree (fun x : E ↦ -x) (ball 0 R) 0 = 1) ∧
      (Odd (finrank ℝ E) → brouwerDegree (fun x : E ↦ -x) (ball 0 R) 0 = -1) := by
  rw [brouwerDegree_neg_ball hR]
  exact ⟨fun he ↦ he.neg_one_pow, fun ho ↦ ho.neg_one_pow⟩

/-- **Boundary-oddness sharpness (interior zeros present)**: on `ℝ`, the even polynomial
`x ↦ x ^ 2 - 1 / 2` avoids `0` on `frontier (Metric.ball 0 1)` of the symmetric ball
`Metric.ball (0 : ℝ) 1`, yet has Brouwer degree `0` at `0`. -/
theorem brouwerDegree_sq_sub_half_ball :
    brouwerDegree (fun x : ℝ ↦ x ^ 2 - 1 / 2) (ball 0 1) 0 = 0 := by
  have hf : ContinuousOn (fun x : ℝ ↦ x ^ 2 - 1 / 2) (closure (ball 0 1)) := by fun_prop
  have hg : ContinuousOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) (closure (ball 0 1)) := continuousOn_const
  rw [brouwerDegree_eq_of_segment_ne isOpen_ball isBounded_ball hf hg fun t _ x hx ↦ ?_]
  · exact brouwerDegree_eq_zero_of_forall_ne fun _ _ ↦ by norm_num
  · have hxs : x ∈ sphere (0 : ℝ) 1 := frontier_ball_subset_sphere hx
    have hx2 : x ^ 2 = 1 := by
      have habs : |x| = 1 := by simpa [Real.norm_eq_abs] using mem_sphere_zero_iff_norm.1 hxs
      rw [← sq_abs, habs, one_pow]
    have hval : (1 - t) • (x ^ 2 - (1 / 2 : ℝ)) + t • (1 / 2 : ℝ) = 1 / 2 := by
      rw [hx2, smul_eq_mul, smul_eq_mul]
      ring
    rw [hval]
    norm_num

/-- Consequently, `brouwerDegree (fun x : ℝ ↦ x ^ 2 - 1 / 2) (Metric.ball 0 1) 0` is not odd,
confirming that oddness on `frontier Ω` cannot be omitted in
`BrouwerDegree.odd_brouwerDegree_of_symmetric_of_odd`. -/
theorem not_odd_brouwerDegree_sq_sub_half_ball :
    ¬Odd (brouwerDegree (fun x : ℝ ↦ x ^ 2 - 1 / 2) (ball 0 1) 0) := by
  rw [brouwerDegree_sq_sub_half_ball]
  exact Int.not_odd_zero

/-- **Boundary-oddness sharpness (zero existence)**: on `ℝ`, the even polynomial `x ↦ x ^ 2 + 1`
has Brouwer degree `0` on `Metric.ball 0 1` at `0` and has no zero in `Metric.closedBall 0 1`. -/
theorem brouwerDegree_sq_add_one_ball :
    brouwerDegree (fun x : ℝ ↦ x ^ 2 + 1) (ball 0 1) 0 = 0 ∧
      ∀ x ∈ closedBall (0 : ℝ) 1, x ^ 2 + 1 ≠ 0 :=
  ⟨brouwerDegree_eq_zero_of_forall_ne fun x _ ↦ by positivity,
    fun x _ ↦ by positivity⟩

/-- **Origin-membership sharpness**: on the nonempty, open, bounded, symmetric subset
`Metric.ball (-2 : ℝ) 1 ∪ Metric.ball 2 1` of `ℝ` omitting `0`, the globally odd map `id : ℝ → ℝ`
avoids `0` on the frontier yet has Brouwer degree `0` at `0`. -/
theorem brouwerDegree_id_symm_balls_notMem_zero :
    IsOpen (ball (-2 : ℝ) 1 ∪ ball 2 1) ∧
      Bornology.IsBounded (ball (-2 : ℝ) 1 ∪ ball 2 1) ∧
      (∀ x ∈ ball (-2 : ℝ) 1 ∪ ball (2 : ℝ) 1, -x ∈ ball (-2 : ℝ) 1 ∪ ball 2 1) ∧
      (∀ x ∈ frontier (ball (-2 : ℝ) 1 ∪ ball (2 : ℝ) 1), (id x : ℝ) ≠ 0) ∧
      brouwerDegree (id : ℝ → ℝ) (ball (-2 : ℝ) 1 ∪ ball 2 1) 0 = 0 := by
  refine ⟨isOpen_ball.union isOpen_ball, isBounded_ball.union isBounded_ball, ?_, ?_, ?_⟩
  · rintro x (hx | hx)
    · right
      rw [mem_ball, Real.dist_eq] at hx ⊢
      have h : |-x - 2| = |x - -2| := by rw [← abs_neg]; ring_nf
      rwa [h]
    · left
      rw [mem_ball, Real.dist_eq] at hx ⊢
      have h : |-x - -2| = |x - 2| := by rw [← abs_neg]; ring_nf
      rwa [h]
  · intro x hx hx0
    change x = 0 at hx0
    subst hx0
    have hcl := frontier_subset_closure hx
    rw [closure_union] at hcl
    rcases hcl with hcl | hcl
    · have h := closure_ball_subset_closedBall hcl
      rw [mem_closedBall, Real.dist_eq] at h
      norm_num at h
    · have h := closure_ball_subset_closedBall hcl
      rw [mem_closedBall, Real.dist_eq] at h
      norm_num at h
  · refine brouwerDegree_id_of_notMem ?_
    rintro (hx | hx) <;>
      (rw [mem_ball, Real.dist_eq] at hx; norm_num at hx)

end Benchmarks

end BrouwerDegree
