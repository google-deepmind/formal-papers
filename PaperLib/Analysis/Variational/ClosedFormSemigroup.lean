module

public import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.SemigroupCalculus
public import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.SemigroupResolvent
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Semicontinuity.Defs
public import TauCeti.Analysis.Semigroups.Generation.LumerPhillips

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Closed Quadratic Forms and Symmetric Contraction Semigroups

This module develops closed nonnegative symmetric quadratic forms on real inner product spaces,
their form Hilbert spaces, Lax–Milgram resolvents, Yosida approximating forms with exact
monotonicity identities, and—under density of the form domain on a complete real Hilbert space—the
associated `m`-dissipative generator, strongly continuous symmetric contraction semigroup, exact
identification of the semigroup Dirichlet form with the original closed form, and quantitative
uniform Yosida approximation error bounds on `R₁²(H)`, under standard Lean axioms.

## Main declarations

* `Variational.ClosedQuadraticForm`, `Variational.ClosedQuadraticForm.FormSpace`,
  `Variational.ClosedQuadraticForm.FormSpace.inclusion`: closed nonnegative symmetric quadratic
  forms, their complete graph-norm Hilbert spaces, and continuous inclusion into `H`.
* `Variational.ClosedQuadraticForm.eval`, `Variational.ClosedQuadraticForm.convex_epigraph_eval`,
  `Variational.ClosedQuadraticForm.eval_lowerSemicontinuous`: extended-real quadratic functional,
  convexity, and norm lower semicontinuity without separability assumptions.
* `Variational.ClosedQuadraticForm.resolventMap`, `Variational.ClosedQuadraticForm.resolvent`,
  `Variational.ClosedQuadraticForm.yosidaForm`,
  `Variational.ClosedQuadraticForm.yosidaForm_sub_yosidaForm`,
  `Variational.ClosedQuadraticForm.yosidaForm_mono`: Lax–Milgram resolvent family, symmetry,
  resolvent identity, and exact algebraic monotonicity of Yosida approximating forms.
* `Variational.ClosedQuadraticForm.generator`,
  `Variational.ClosedQuadraticForm.isMDissipative_generator`,
  `Variational.ClosedQuadraticForm.dense_generator_domain`,
  `Variational.ClosedQuadraticForm.semigroup`,
  `Variational.ClosedQuadraticForm.semigroup_resolvent_eq`,
  `Variational.ClosedQuadraticForm.semigroup_formDomain_eq`,
  `Variational.ClosedQuadraticForm.semigroup_form_eq`,
  `Variational.ClosedQuadraticForm.semigroup_bilinearForm_eq`,
  `Variational.ClosedQuadraticForm.denseRange_resolvent_sq`,
  `Variational.ClosedQuadraticForm.norm_exp_yosidaApproximation_sub_semigroup_le`:
  generation of the symmetric contraction semigroup via Lumer–Phillips/Yosida limits,
  identification of its Dirichlet form, and quantitative Yosida convergence on `R₁²(H)`.

## References

* Mario Ayala, Nicolas Dirr, Grigorios A. Pavliotis, Johannes Zimmer, *Reversibility, covariance
  and coarse-graining for Langevin dynamics: On the choice of multiplicative noise*,
  arXiv:2511.03347 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace

universe u

namespace Variational

/-! ### Closed quadratic forms and their form Hilbert spaces -/

/-- A closed nonnegative symmetric quadratic form on a real inner product space `H`. -/
structure ClosedQuadraticForm (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] where
  /-- The linear domain `D(Q) ⊆ H` of the quadratic form. -/
  domain : Submodule ℝ H
  /-- The underlying symmetric bilinear form on `D(Q) × D(Q)`. -/
  bilinear : domain →ₗ[ℝ] domain →ₗ[ℝ] ℝ
  /-- Symmetry of `bilinear`. -/
  symm : ∀ u v : domain, bilinear u v = bilinear v u
  /-- Nonnegativity of `bilinear` on the diagonal. -/
  nonneg : ∀ u : domain, 0 ≤ bilinear u u
  /-- Completeness of `D(Q)` with respect to the graph norm `‖u‖² + Q(u, u)`. -/
  complete : ∀ u : ℕ → domain,
    (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      ‖(u m : H) - (u n : H)‖ ^ 2 + bilinear (u m - u n) (u m - u n) < ε) →
    ∃ u₀ : domain,
      Tendsto (fun n ↦ (u n : H)) atTop (𝓝 (u₀ : H)) ∧
      Tendsto (fun n ↦ bilinear (u n - u₀) (u n - u₀)) atTop (𝓝 0)

namespace ClosedQuadraticForm

section FormSpace

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The form Hilbert space `D(Q)` equipped with the graph inner product
`⟪u, v⟫_Q = ⟪u, v⟫_H + Q.bilinear u v`. -/
structure FormSpace (Q : ClosedQuadraticForm H) where
  /-- Underlying vector in `Q.domain`. -/
  val : Q.domain

variable {Q : ClosedQuadraticForm H}

@[ext]
theorem FormSpace.ext {u v : Q.FormSpace} (h : (u.val : H) = (v.val : H)) : u = v := by
  cases u; cases v; congr 1; exact Subtype.ext h

instance instCoeOutFormSpace : CoeOut Q.FormSpace H where coe u := (u.val : H)

instance : Zero Q.FormSpace where zero := ⟨0⟩

instance : Add Q.FormSpace where add u v := ⟨u.val + v.val⟩

instance : Neg Q.FormSpace where neg u := ⟨-u.val⟩

instance : Sub Q.FormSpace where sub u v := ⟨u.val - v.val⟩

instance : SMul ℕ Q.FormSpace where smul n u := ⟨n • u.val⟩

instance : SMul ℤ Q.FormSpace where smul n u := ⟨n • u.val⟩

instance : SMul ℝ Q.FormSpace where smul c u := ⟨c • u.val⟩

instance instAddCommGroupFormSpace : AddCommGroup Q.FormSpace :=
  Function.Injective.addCommGroup FormSpace.val
    (fun _ _ h ↦ by cases ‹Q.FormSpace›; cases ‹Q.FormSpace›; cases h; rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleFormSpace : Module ℝ Q.FormSpace :=
  Function.Injective.module ℝ
    { toFun := FormSpace.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ by cases ‹Q.FormSpace›; cases ‹Q.FormSpace›; cases h; rfl) (fun _ _ ↦ rfl)

@[simp] theorem FormSpace.val_zero : (0 : Q.FormSpace).val = 0 := rfl

@[simp] theorem FormSpace.val_add (u v : Q.FormSpace) : (u + v).val = u.val + v.val := rfl

@[simp] theorem FormSpace.val_neg (u : Q.FormSpace) : (-u).val = -u.val := rfl

@[simp] theorem FormSpace.val_sub (u v : Q.FormSpace) : (u - v).val = u.val - v.val := rfl

@[simp] theorem FormSpace.val_smul (c : ℝ) (u : Q.FormSpace) : (c • u).val = c • u.val := rfl

@[simp] theorem FormSpace.coe_mk (u : Q.domain) : ((⟨u⟩ : Q.FormSpace) : H) = (u : H) := rfl

@[simp] theorem FormSpace.coe_zero : ((0 : Q.FormSpace) : H) = 0 := rfl

@[simp] theorem FormSpace.coe_add (u v : Q.FormSpace) :
    ((u + v : Q.FormSpace) : H) = (u : H) + (v : H) := rfl

@[simp] theorem FormSpace.coe_neg (u : Q.FormSpace) : ((-u : Q.FormSpace) : H) = -(u : H) := rfl

@[simp] theorem FormSpace.coe_sub (u v : Q.FormSpace) :
    ((u - v : Q.FormSpace) : H) = (u : H) - (v : H) := rfl

@[simp] theorem FormSpace.coe_smul (c : ℝ) (u : Q.FormSpace) :
    ((c • u : Q.FormSpace) : H) = c • (u : H) := rfl

private theorem bilinear_sq_le (Q : ClosedQuadraticForm H) (u v : Q.domain) :
    Q.bilinear u v ^ 2 ≤ Q.bilinear u u * Q.bilinear v v := by
  have hexp : ∀ t : ℝ, 0 ≤ Q.bilinear u u + 2 * t * Q.bilinear u v + t ^ 2 * Q.bilinear v v :=
    fun t ↦ by
      have h := Q.nonneg (u + t • v)
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h
      rw [Q.symm v u] at h; linarith
  by_cases hv : Q.bilinear v v = 0
  · have huv : Q.bilinear u v = 0 := by
      by_contra hne
      have hbad := hexp (-(Q.bilinear u u + 1) / (2 * Q.bilinear u v))
      rw [hv, mul_zero, add_zero] at hbad
      have hcalc : 2 * (-(Q.bilinear u u + 1) / (2 * Q.bilinear u v)) * Q.bilinear u v =
          -(Q.bilinear u u + 1) := by field_simp [hne]
      linarith
    rw [huv, hv, mul_zero, sq, mul_zero]
  · have hv_pos : 0 < Q.bilinear v v := lt_of_le_of_ne (Q.nonneg v) (Ne.symm hv)
    have hmul := mul_le_mul_of_nonneg_right (hexp (-(Q.bilinear u v) / Q.bilinear v v)) hv_pos.le
    have hid : (Q.bilinear u u + 2 * (-(Q.bilinear u v) / Q.bilinear v v) * Q.bilinear u v +
        (-(Q.bilinear u v) / Q.bilinear v v) ^ 2 * Q.bilinear v v) * Q.bilinear v v =
        Q.bilinear u u * Q.bilinear v v - Q.bilinear u v ^ 2 := by field_simp [hv]; ring
    rw [zero_mul, hid] at hmul; linarith

/-- Pre-inner-product core on `Q.FormSpace` induced by `⟪u, v⟫_H + Q.bilinear u v`. -/
@[expose, instance_reducible]
noncomputable def FormSpace.core (Q : ClosedQuadraticForm H) :
    InnerProductSpace.Core ℝ Q.FormSpace where
  inner u v := ⟪(u.val : H), (v.val : H)⟫_ℝ + Q.bilinear u.val v.val
  conj_inner_symm u v := by simp only [starRingEnd_apply, star_trivial, real_inner_comm, Q.symm]
  re_inner_nonneg u := by
    rw [RCLike.re_to_real]; exact add_nonneg real_inner_self_nonneg (Q.nonneg u.val)
  add_left u v w := by
    simp only [FormSpace.val_add, Submodule.coe_add, inner_add_left, map_add, LinearMap.add_apply]
    ring
  smul_left u v c := by
    simp only [FormSpace.val_smul, Submodule.coe_smul, inner_smul_left, map_smul,
      LinearMap.smul_apply, smul_eq_mul, starRingEnd_apply, star_trivial]
    ring
  definite u hu := by
    have h1 : 0 ≤ ⟪(u.val : H), (u.val : H)⟫_ℝ := real_inner_self_nonneg
    have h2 : 0 ≤ Q.bilinear u.val u.val := Q.nonneg u.val
    have hH : ⟪(u.val : H), (u.val : H)⟫_ℝ = 0 := by linarith
    exact FormSpace.ext (inner_self_eq_zero.mp hH)

noncomputable instance instNormedAddCommGroupFormSpace : NormedAddCommGroup Q.FormSpace :=
  (FormSpace.core Q).toNormedAddCommGroup

noncomputable instance instInnerProductSpaceFormSpace : InnerProductSpace ℝ Q.FormSpace :=
  InnerProductSpace.ofCore (FormSpace.core Q).toCore

theorem FormSpace.inner_def (u v : Q.FormSpace) :
    ⟪u, v⟫_ℝ = ⟪(u : H), (v : H)⟫_ℝ + Q.bilinear u.val v.val := rfl

theorem FormSpace.norm_sq_eq (u : Q.FormSpace) :
    ‖u‖ ^ 2 = ‖(u : H)‖ ^ 2 + Q.bilinear u.val u.val := by
  rw [← real_inner_self_eq_norm_sq, FormSpace.inner_def, real_inner_self_eq_norm_sq]

noncomputable instance instCompleteSpaceFormSpace : CompleteSpace Q.FormSpace := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      ‖((u m).val : H) - ((u n).val : H)‖ ^ 2 +
        Q.bilinear ((u m).val - (u n).val) ((u m).val - (u n).val) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdist : ‖u m - u n‖ < Real.sqrt ε := by simpa only [dist_eq_norm] using hN m hm n hn
    have hsq : ‖u m - u n‖ ^ 2 < ε :=
      (sq_lt_sq' (by linarith [norm_nonneg (u m - u n)]) hdist).trans_eq (Real.sq_sqrt hε.le)
    rwa [FormSpace.norm_sq_eq, FormSpace.coe_sub, FormSpace.val_sub] at hsq
  obtain ⟨u₀, hu₀_lim, hu₀_Q⟩ := Q.complete (fun n ↦ (u n).val) hcauchy
  refine ⟨⟨u₀⟩, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  have hH_sq : Tendsto (fun n ↦ ‖((u n).val : H) - (u₀ : H)‖ ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (two_ne_zero (α := ℕ))] using
      (tendsto_iff_norm_sub_tendsto_zero.mp hu₀_lim).pow 2
  have hsum := hH_sq.add hu₀_Q
  rw [add_zero] at hsum
  filter_upwards [hsum.eventually (Iio_mem_nhds (pow_pos hε 2))] with n hn
  rw [dist_eq_norm]
  have hsq : ‖u n - ⟨u₀⟩‖ ^ 2 < ε ^ 2 := by
    rwa [FormSpace.norm_sq_eq, FormSpace.coe_sub, FormSpace.coe_mk, FormSpace.val_sub]
  exact lt_of_pow_lt_pow_left₀ (2 : ℕ) hε.le hsq

/-- Continuous linear inclusion of `Q.FormSpace` into `H`. -/
noncomputable def FormSpace.inclusion (Q : ClosedQuadraticForm H) : Q.FormSpace →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (u : H)
      map_add' := FormSpace.coe_add
      map_smul' := fun c u ↦ FormSpace.coe_smul c u }
    1 fun u ↦ by
      rw [one_mul]
      refine le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (norm_nonneg u) ?_
      change ‖(u : H)‖ ^ 2 ≤ ‖u‖ ^ 2
      rw [FormSpace.norm_sq_eq]
      linarith [Q.nonneg u.val]

@[simp]
theorem FormSpace.inclusion_apply (Q : ClosedQuadraticForm H) (u : Q.FormSpace) :
    FormSpace.inclusion Q u = (u : H) := (rfl)

theorem FormSpace.norm_inclusion_apply_le (Q : ClosedQuadraticForm H) (u : Q.FormSpace) :
    ‖FormSpace.inclusion Q u‖ ≤ ‖u‖ :=
  le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (norm_nonneg u)
    (by rw [FormSpace.inclusion_apply, FormSpace.norm_sq_eq]; linarith [Q.nonneg u.val])

theorem FormSpace.norm_inclusion_le (Q : ClosedQuadraticForm H) :
    ‖FormSpace.inclusion Q‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa only [one_mul] using FormSpace.norm_inclusion_apply_le Q u

theorem FormSpace.denseRange_inclusion (Q : ClosedQuadraticForm H)
    (hdense : Dense (Q.domain : Set H)) : DenseRange (FormSpace.inclusion Q) := by
  have hrange : Set.range (FormSpace.inclusion Q) = (Q.domain : Set H) := by
    ext x; simp only [Set.mem_range, FormSpace.inclusion_apply, SetLike.mem_coe]
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.val.property, fun hx ↦ ⟨⟨⟨x, hx⟩⟩, rfl⟩⟩
  rwa [DenseRange, hrange]

end FormSpace

/-! ### Extended-real evaluation, convexity, and lower semicontinuity -/

section Eval

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Extended-real quadratic functional associated with `Q`, taking `⊤` outside `Q.domain`. -/
noncomputable def eval (Q : ClosedQuadraticForm H) (u : H) : EReal :=
  @dite EReal (u ∈ Q.domain) (Classical.propDecidable _)
    (fun hu ↦ ((Q.bilinear ⟨u, hu⟩ ⟨u, hu⟩ : ℝ) : EReal)) (fun _ ↦ ⊤)

theorem eval_def (Q : ClosedQuadraticForm H) (u : H) :
    Q.eval u = @dite EReal (u ∈ Q.domain) (Classical.propDecidable _)
      (fun hu ↦ ((Q.bilinear ⟨u, hu⟩ ⟨u, hu⟩ : ℝ) : EReal)) (fun _ ↦ ⊤) := (rfl)

theorem eval_of_mem (Q : ClosedQuadraticForm H) {u : H} (hu : u ∈ Q.domain) :
    Q.eval u = ((Q.bilinear ⟨u, hu⟩ ⟨u, hu⟩ : ℝ) : EReal) := by
  rw [eval_def]
  split_ifs
  rfl

@[simp]
theorem eval_coe (Q : ClosedQuadraticForm H) (u : Q.domain) :
    Q.eval (u : H) = ((Q.bilinear u u : ℝ) : EReal) := Q.eval_of_mem u.property

theorem eval_coe_formSpace (Q : ClosedQuadraticForm H) (u : Q.FormSpace) :
    Q.eval (u : H) = ((Q.bilinear u.val u.val : ℝ) : EReal) := Q.eval_of_mem u.val.property

@[simp]
theorem eval_of_not_mem (Q : ClosedQuadraticForm H) {u : H} (hu : u ∉ Q.domain) :
    Q.eval u = ⊤ := by
  rw [eval_def]
  split_ifs
  rfl

@[simp]
theorem eval_zero (Q : ClosedQuadraticForm H) : Q.eval 0 = 0 := by
  rw [Q.eval_of_mem Q.domain.zero_mem]
  change ((Q.bilinear 0 0 : ℝ) : EReal) = 0
  simp

@[simp]
theorem eval_neg (Q : ClosedQuadraticForm H) (u : H) : Q.eval (-u) = Q.eval u := by
  by_cases hu : u ∈ Q.domain
  · have hneg : -u ∈ Q.domain := Q.domain.neg_mem hu
    rw [Q.eval_of_mem hu, Q.eval_of_mem hneg,
      show (⟨-u, hneg⟩ : Q.domain) = -⟨u, hu⟩ from Subtype.ext rfl]
    simp only [map_neg, LinearMap.neg_apply, neg_neg]
  · exact (Q.eval_of_not_mem fun h ↦ hu (by simpa using Q.domain.neg_mem h)).trans
      (Q.eval_of_not_mem hu).symm

@[simp]
theorem eval_nonneg (Q : ClosedQuadraticForm H) (u : H) : 0 ≤ Q.eval u := by
  by_cases hu : u ∈ Q.domain
  · rw [Q.eval_of_mem hu]; exact EReal.coe_nonneg.mpr (Q.nonneg ⟨u, hu⟩)
  · rw [Q.eval_of_not_mem hu]; exact le_top

@[simp]
theorem eval_ne_bot (Q : ClosedQuadraticForm H) (u : H) : Q.eval u ≠ ⊥ :=
  ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (Q.eval_nonneg u))

@[simp]
theorem eval_ne_top_iff (Q : ClosedQuadraticForm H) (u : H) : Q.eval u ≠ ⊤ ↔ u ∈ Q.domain := by
  by_cases hu : u ∈ Q.domain
  · simp [Q.eval_of_mem hu, hu]
  · simp [hu]

@[simp]
theorem eval_smul (Q : ClosedQuadraticForm H) (c : ℝ) (u : H) :
    Q.eval (c • u) = ((c ^ 2 : ℝ) : EReal) * Q.eval u := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · by_cases hu : u ∈ Q.domain
    · have hcu : c • u ∈ Q.domain := Q.domain.smul_mem c hu
      rw [Q.eval_of_mem hu, Q.eval_of_mem hcu,
        show (⟨c • u, hcu⟩ : Q.domain) = c • ⟨u, hu⟩ from Subtype.ext rfl]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← EReal.coe_mul]
      congr 1; ring
    · have hcu : c • u ∉ Q.domain := fun h ↦ hu (by
        have h' := Q.domain.smul_mem c⁻¹ h
        rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h')
      rw [Q.eval_of_not_mem hu, Q.eval_of_not_mem hcu,
        EReal.coe_mul_top_of_pos (sq_pos_of_ne_zero hc)]

theorem eval_convex_le (Q : ClosedQuadraticForm H) {u v : H} {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hst : s + t = 1) :
    Q.eval (s • u + t • v) ≤ (s : EReal) * Q.eval u + (t : EReal) * Q.eval v := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · obtain rfl : t = 1 := by linarith
    simp
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · obtain rfl : s = 1 := by linarith
      simp
    · by_cases hu : u ∈ Q.domain
      · by_cases hv : v ∈ Q.domain
        · have huv : s • u + t • v ∈ Q.domain :=
            Q.domain.add_mem (Q.domain.smul_mem s hu) (Q.domain.smul_mem t hv)
          rw [Q.eval_of_mem hu, Q.eval_of_mem hv, Q.eval_of_mem huv, ← EReal.coe_mul,
            ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
          let u' : Q.domain := ⟨u, hu⟩; let v' : Q.domain := ⟨v, hv⟩
          rw [show (⟨s • u + t • v, huv⟩ : Q.domain) = s • u' + t • v' from Subtype.ext rfl]
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
          have hexp : Q.bilinear (u' - v') (u' - v') =
              Q.bilinear u' u' - 2 * Q.bilinear u' v' + Q.bilinear v' v' := by
            simp only [map_sub, LinearMap.sub_apply]; rw [Q.symm v' u']; ring
          have hprod := mul_nonneg (mul_nonneg hs ht) (hexp ▸ Q.nonneg (u' - v'))
          rw [Q.symm v' u']
          dsimp only [u', v'] at hexp hprod ⊢
          have hdiff : s * Q.bilinear ⟨u, hu⟩ ⟨u, hu⟩ + t * Q.bilinear ⟨v, hv⟩ ⟨v, hv⟩ -
              (s * (s * Q.bilinear ⟨u, hu⟩ ⟨u, hu⟩ + t * Q.bilinear ⟨u, hu⟩ ⟨v, hv⟩) +
                t * (s * Q.bilinear ⟨u, hu⟩ ⟨v, hv⟩ + t * Q.bilinear ⟨v, hv⟩ ⟨v, hv⟩)) =
              s * t * (Q.bilinear ⟨u, hu⟩ ⟨u, hu⟩ - 2 * Q.bilinear ⟨u, hu⟩ ⟨v, hv⟩ +
                Q.bilinear ⟨v, hv⟩ ⟨v, hv⟩) := by
            linear_combination
              -(s * Q.bilinear ⟨u, hu⟩ ⟨u, hu⟩ + t * Q.bilinear ⟨v, hv⟩ ⟨v, hv⟩) * hst
          linarith [hdiff, hprod]
        · rw [Q.eval_of_not_mem hv, EReal.coe_mul_top_of_pos ht_pos]
          have hnn : 0 ≤ (s : EReal) * Q.eval u :=
            mul_nonneg (EReal.coe_nonneg.mpr hs) (Q.eval_nonneg u)
          rw [EReal.add_top_of_ne_bot (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hnn))]
          exact le_top
      · rw [Q.eval_of_not_mem hu, EReal.coe_mul_top_of_pos hs_pos]
        have hnn : 0 ≤ (t : EReal) * Q.eval v :=
          mul_nonneg (EReal.coe_nonneg.mpr ht) (Q.eval_nonneg v)
        rw [EReal.top_add_of_ne_bot (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hnn))]
        exact le_top

theorem convex_epigraph_eval (Q : ClosedQuadraticForm H) :
    Convex ℝ {p : H × ℝ | Q.eval p.1 ≤ (p.2 : EReal)} := by
  intro p hp q hq s t hs ht hst
  simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hp hq ⊢
  refine (Q.eval_convex_le hs ht hst).trans ?_
  have h1 := mul_le_mul_of_nonneg_left hp (EReal.coe_nonneg.mpr hs)
  have h2 := mul_le_mul_of_nonneg_left hq (EReal.coe_nonneg.mpr ht)
  refine (add_le_add h1 h2).trans_eq ?_
  simp only [← EReal.coe_mul, ← EReal.coe_add]

private theorem surjective_inclusionInDoubleDual_formSpace (Q : ClosedQuadraticForm H) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Q.FormSpace) := fun Φ ↦ by
  let D := InnerProductSpace.toDual ℝ Q.FormSpace
  refine ⟨D.symm (Φ.comp D.toContinuousLinearEquiv.toContinuousLinearMap),
    ContinuousLinearMap.ext fun f ↦ ?_⟩
  obtain ⟨y, rfl⟩ := D.surjective f
  exact InnerProductSpace.toDual_apply_apply.trans
    ((real_inner_comm _ y).trans InnerProductSpace.toDual_symm_apply)

theorem eval_lowerSemicontinuous (Q : ClosedQuadraticForm H) : LowerSemicontinuous Q.eval := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  induction a with
  | top =>
    have huniv : Q.eval ⁻¹' Iic ⊤ = Set.univ := by ext x; simp
    exact huniv ▸ isClosed_univ
  | bot =>
    have hempty : Q.eval ⁻¹' Iic ⊥ = ∅ := by
      ext x; simp only [mem_preimage, mem_Iic, le_bot_iff, eval_ne_bot, mem_empty_iff_false]
    exact hempty ▸ isClosed_empty
  | coe r =>
    refine isSeqClosed_iff_isClosed.mp fun u_seq u hu_seq hu_lim ↦ ?_
    simp only [mem_preimage, mem_Iic] at hu_seq ⊢
    have hdom : ∀ n, u_seq n ∈ Q.domain := fun n ↦
      (Q.eval_ne_top_iff (u_seq n)).mp (ne_top_of_le_ne_top (EReal.coe_ne_top r) (hu_seq n))
    have hQ_le : ∀ n, Q.bilinear ⟨u_seq n, hdom n⟩ ⟨u_seq n, hdom n⟩ ≤ r := fun n ↦ by
      have h := hu_seq n; rwa [Q.eval_of_mem (hdom n), EReal.coe_le_coe_iff] at h
    have hr_nn : 0 ≤ r := (Q.nonneg ⟨u_seq 0, hdom 0⟩).trans (hQ_le 0)
    let x_seq : ℕ → Q.FormSpace := fun n ↦ ⟨⟨u_seq n, hdom n⟩⟩
    obtain ⟨B, hB⟩ := hu_lim.norm.bddAbove_range
    let R : ℝ := Real.sqrt (max B 0 ^ 2 + r)
    have hx_ball : ∀ n, x_seq n ∈ Metric.closedBall (0 : Q.FormSpace) R := fun n ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖x_seq n‖ ^ 2 ≤ R ^ 2 := by
        calc ‖x_seq n‖ ^ 2 = ‖u_seq n‖ ^ 2 + Q.bilinear ⟨u_seq n, hdom n⟩ ⟨u_seq n, hdom n⟩ := by
              rw [FormSpace.norm_sq_eq, FormSpace.coe_mk]
          _ ≤ max B 0 ^ 2 + r := add_le_add
              (pow_le_pow_left₀ (norm_nonneg _) ((hB ⟨n, rfl⟩).trans (le_max_left B 0)) 2) (hQ_le n)
          _ = R ^ 2 := (Real.sq_sqrt (by positivity)).symm
      exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (Real.sqrt_nonneg _) hsq
    have hcomp : IsCompact (toWeakSpace ℝ Q.FormSpace '' Metric.closedBall (0 : Q.FormSpace) R) :=
      TauCeti.isCompact_toWeakSpace_closedBall (Q.surjective_inclusionInDoubleDual_formSpace) 0 R
    obtain ⟨w₀, ⟨x₀, _, rfl⟩, φ, hφ, hweak⟩ :=
      (TauCeti.isSeqCompact_toWeakSpace_of_isCompact hcomp) fun n ↦
        Set.mem_image_of_mem _ (hx_ball n)
    have hweak' : Tendsto (fun k ↦ toWeakSpace ℝ Q.FormSpace (x_seq (φ k))) atTop
        (𝓝 (toWeakSpace ℝ Q.FormSpace x₀)) := hweak
    have hx₀_eq : (x₀ : H) = u := by
      have horth : ∀ w : H, ⟪w, (x₀ : H)⟫_ℝ = ⟪w, u⟫_ℝ := fun w ↦ by
        let ℓ : StrongDual ℝ Q.FormSpace := (innerSL ℝ w).comp (FormSpace.inclusion Q)
        have h1 : Tendsto (fun k ↦ ℓ (x_seq (φ k))) atTop (𝓝 (ℓ x₀)) :=
          TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak' ℓ
        have h2 : Tendsto (fun k ↦ ⟪w, u_seq (φ k)⟫_ℝ) atTop (𝓝 ⟪w, u⟫_ℝ) :=
          tendsto_const_nhds.inner (hu_lim.comp hφ.tendsto_atTop)
        exact tendsto_nhds_unique h1 h2
      have hdiff : ⟪u - (x₀ : H), u - (x₀ : H)⟫_ℝ = 0 := by
        rw [inner_sub_right, horth (u - (x₀ : H)), sub_self]
      exact (sub_eq_zero.mp (inner_self_eq_zero.mp hdiff)).symm
    have hu_dom : u ∈ Q.domain := hx₀_eq ▸ x₀.val.property
    rw [Q.eval_of_mem hu_dom, EReal.coe_le_coe_iff]
    have hx₀_norm_sq : ‖x₀‖ ^ 2 ≤ ‖u‖ ^ 2 + r := by
      rcases eq_or_ne x₀ 0 with rfl | hx₀_ne
      · rw [norm_zero, zero_pow (two_ne_zero (α := ℕ))]; positivity
      · have h_inner : Tendsto (fun k ↦ ⟪x_seq (φ k), x₀⟫_ℝ) atTop (𝓝 (‖x₀‖ ^ 2)) := by
          have h := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak' (innerSL ℝ x₀)
          simpa only [innerSL_apply_apply, real_inner_comm x₀, real_inner_self_eq_norm_sq] using h
        have h_le : (‖x₀‖ ^ 2) ^ 2 ≤ (‖u‖ ^ 2 + r) * ‖x₀‖ ^ 2 := by
          refine le_of_tendsto_of_tendsto (h_inner.pow 2)
            ((((hu_lim.comp hφ.tendsto_atTop).norm.pow 2).add_const r).mul_const (‖x₀‖ ^ 2))
            (Eventually.of_forall fun k ↦ ?_)
          have hcs : ⟪x_seq (φ k), x₀⟫_ℝ ^ 2 ≤ ‖x_seq (φ k)‖ ^ 2 * ‖x₀‖ ^ 2 := by
            calc ⟪x_seq (φ k), x₀⟫_ℝ ^ 2 = |⟪x_seq (φ k), x₀⟫_ℝ| ^ 2 := (sq_abs _).symm
              _ ≤ (‖x_seq (φ k)‖ * ‖x₀‖) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
              _ = ‖x_seq (φ k)‖ ^ 2 * ‖x₀‖ ^ 2 := by ring
          have hxk_sq : ‖x_seq (φ k)‖ ^ 2 ≤ ‖u_seq (φ k)‖ ^ 2 + r := by
            dsimp only [x_seq]; rw [FormSpace.norm_sq_eq, FormSpace.coe_mk]
            exact add_le_add_right (hQ_le (φ k)) _
          exact hcs.trans (mul_le_mul_of_nonneg_right hxk_sq (sq_nonneg _))
        exact le_of_mul_le_mul_right (by simpa only [sq] using h_le)
          (sq_pos_of_pos (norm_pos_iff.mpr hx₀_ne))
    have hx₀_eq_norm : ‖x₀‖ ^ 2 = ‖u‖ ^ 2 + Q.bilinear ⟨u, hu_dom⟩ ⟨u, hu_dom⟩ := by
      rw [FormSpace.norm_sq_eq, hx₀_eq, show x₀.val = ⟨u, hu_dom⟩ from Subtype.ext hx₀_eq]
    linarith

theorem eval_le_liminf (Q : ClosedQuadraticForm H) {ι : Type*} {l : Filter ι} {u : ι → H}
    {u₀ : H} (hu : Tendsto u l (𝓝 u₀)) :
    Q.eval u₀ ≤ liminf (fun i ↦ Q.eval (u i)) l :=
  (Q.eval_lowerSemicontinuous.le_liminf u₀).trans (liminf_le_liminf_of_le hu)

end Eval

/-! ### Lax–Milgram resolvents and Yosida approximating forms -/

section Resolvent

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Shifted bounded bilinear form `Q(u, v) + α ⟪u, v⟫` on `Q.FormSpace`. -/
noncomputable def shiftedBilin (Q : ClosedQuadraticForm H) (α : ℝ) :
    Q.FormSpace →L[ℝ] Q.FormSpace →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ Q.bilinear u.val v.val + α * ⟪(u : H), (v : H)⟫_ℝ
          map_add' := fun v₁ v₂ ↦ by
            simp only [FormSpace.val_add, map_add, Submodule.coe_add, inner_add_right]; ring
          map_smul' := fun c v ↦ by
            simp only [FormSpace.val_smul, map_smul, smul_eq_mul, Submodule.coe_smul,
              inner_smul_right, RingHom.id_apply]; ring }
      map_add' := fun u₁ u₂ ↦ by
        ext v; simp only [FormSpace.val_add, map_add, LinearMap.add_apply, Submodule.coe_add,
          inner_add_left, LinearMap.coe_mk, AddHom.coe_mk]; ring
      map_smul' := fun c u ↦ by
        ext v; simp only [FormSpace.val_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
          Submodule.coe_smul, real_inner_smul_left, LinearMap.coe_mk, AddHom.coe_mk,
          RingHom.id_apply]; ring }
    (1 + |α|) fun u v ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      have hQ_u : Q.bilinear u.val u.val ≤ ‖u‖ ^ 2 := by
        rw [FormSpace.norm_sq_eq]; linarith [sq_nonneg ‖(u : H)‖]
      have hQ_v : Q.bilinear v.val v.val ≤ ‖v‖ ^ 2 := by
        rw [FormSpace.norm_sq_eq]; linarith [sq_nonneg ‖(v : H)‖]
      have hQ_sq : Q.bilinear u.val v.val ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 :=
        (bilinear_sq_le Q u.val v.val).trans
          (mul_le_mul hQ_u hQ_v (Q.nonneg v.val) (sq_nonneg ‖u‖))
      have hQ_uv : |Q.bilinear u.val v.val| ≤ ‖u‖ * ‖v‖ := by
        refine le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
        rw [sq_abs, mul_pow]
        exact hQ_sq
      have hH_uv : |⟪(u : H), (v : H)⟫_ℝ| ≤ ‖u‖ * ‖v‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul (FormSpace.norm_inclusion_apply_le Q u)
          (FormSpace.norm_inclusion_apply_le Q v) (norm_nonneg _) (norm_nonneg _))
      calc |Q.bilinear u.val v.val + α * ⟪(u : H), (v : H)⟫_ℝ|
          ≤ |Q.bilinear u.val v.val| + |α| * |⟪(u : H), (v : H)⟫_ℝ| := by
            simpa only [abs_mul] using abs_add_le (Q.bilinear u.val v.val)
              (α * ⟪(u : H), (v : H)⟫_ℝ)
        _ ≤ ‖u‖ * ‖v‖ + |α| * (‖u‖ * ‖v‖) := by gcongr
        _ = (1 + |α|) * ‖u‖ * ‖v‖ := by ring

@[simp]
theorem shiftedBilin_apply (Q : ClosedQuadraticForm H) (α : ℝ) (u v : Q.FormSpace) :
    Q.shiftedBilin α u v = Q.bilinear u.val v.val + α * ⟪(u : H), (v : H)⟫_ℝ := (rfl)

theorem shiftedBilin_symm (Q : ClosedQuadraticForm H) (α : ℝ) (u v : Q.FormSpace) :
    Q.shiftedBilin α u v = Q.shiftedBilin α v u := by
  simp only [shiftedBilin_apply, Q.symm, real_inner_comm]

theorem isCoercive_shiftedBilin (Q : ClosedQuadraticForm H) {α : ℝ} (hα : 0 < α) :
    IsCoercive (Q.shiftedBilin α) := by
  refine ⟨min α 1, lt_min hα zero_lt_one, fun u ↦ ?_⟩
  rw [shiftedBilin_apply, mul_assoc, ← sq, FormSpace.norm_sq_eq, real_inner_self_eq_norm_sq]
  have h1 := mul_le_mul_of_nonneg_right (min_le_left α 1) (sq_nonneg ‖(u : H)‖)
  have h2 := mul_le_mul_of_nonneg_right (min_le_right α 1) (Q.nonneg u.val)
  linarith

/-- Lax–Milgram resolvent map `H →L[ℝ] Q.FormSpace` solving
`Q(R_α h, v) + α ⟪R_α h, v⟫ = ⟪h, v⟫`. -/
noncomputable def resolventMap (Q : ClosedQuadraticForm H) (α : ℝ) (hα : 0 < α) :
    H →L[ℝ] Q.FormSpace :=
  (Q.isCoercive_shiftedBilin hα).formSolutionMap (FormSpace.inclusion Q)

/-- Lax–Milgram resolvent operator `(α + A_Q)⁻¹ : H →L[ℝ] H`. -/
noncomputable def resolvent (Q : ClosedQuadraticForm H) (α : ℝ) (hα : 0 < α) : H →L[ℝ] H :=
  (Q.isCoercive_shiftedBilin hα).formSolutionOperator (FormSpace.inclusion Q)

theorem resolvent_eq_coe_resolventMap (Q : ClosedQuadraticForm H) {α : ℝ} (hα : 0 < α) (h : H) :
    Q.resolvent α hα h = (Q.resolventMap α hα h : H) := by
  rw [resolvent, IsCoercive.formSolutionOperator_apply, FormSpace.inclusion_apply, resolventMap]

theorem resolvent_mem_domain (Q : ClosedQuadraticForm H) {α : ℝ} (hα : 0 < α) (h : H) :
    Q.resolvent α hα h ∈ Q.domain := by
  rw [Q.resolvent_eq_coe_resolventMap hα h]; exact (Q.resolventMap α hα h).val.property

theorem bilinear_resolvent (Q : ClosedQuadraticForm H) {α : ℝ} (hα : 0 < α) (h : H)
    (v : Q.domain) :
    Q.bilinear ⟨Q.resolvent α hα h, Q.resolvent_mem_domain hα h⟩ v +
        α * ⟪Q.resolvent α hα h, (v : H)⟫_ℝ = ⟪h, (v : H)⟫_ℝ := by
  have hsol := (Q.isCoercive_shiftedBilin hα).apply_formSolutionMap (FormSpace.inclusion Q) h ⟨v⟩
  change Q.bilinear (Q.resolventMap α hα h).val v +
      α * ⟪(Q.resolventMap α hα h : H), (v : H)⟫_ℝ = ⟪h, (v : H)⟫_ℝ at hsol
  have hval : (⟨Q.resolvent α hα h, Q.resolvent_mem_domain hα h⟩ : Q.domain) =
      (Q.resolventMap α hα h).val := Subtype.ext (Q.resolvent_eq_coe_resolventMap hα h)
  rw [← Q.resolvent_eq_coe_resolventMap hα h] at hsol
  rw [← hval] at hsol
  exact hsol

theorem eq_resolventMap_of_forall (Q : ClosedQuadraticForm H) {α : ℝ} (hα : 0 < α) {h u : H}
    (hu : u ∈ Q.domain)
    (hvar : ∀ v : Q.domain, Q.bilinear ⟨u, hu⟩ v + α * ⟪u, (v : H)⟫_ℝ = ⟪h, (v : H)⟫_ℝ) :
    Q.resolventMap α hα h = ⟨⟨u, hu⟩⟩ :=
  ((Q.isCoercive_shiftedBilin hα).eq_formSolutionMap (FormSpace.inclusion Q)
    (u := ⟨⟨u, hu⟩⟩) fun v ↦ by simpa only [shiftedBilin_apply, FormSpace.coe_mk,
      FormSpace.inclusion_apply] using hvar v.val).symm

theorem eq_resolvent_of_forall (Q : ClosedQuadraticForm H) {α : ℝ} (hα : 0 < α) {h u : H}
    (hu : u ∈ Q.domain)
    (hvar : ∀ v : Q.domain, Q.bilinear ⟨u, hu⟩ v + α * ⟪u, (v : H)⟫_ℝ = ⟪h, (v : H)⟫_ℝ) :
    Q.resolvent α hα h = u := by
  rw [Q.resolvent_eq_coe_resolventMap hα h, Q.eq_resolventMap_of_forall hα hu hvar,
    FormSpace.coe_mk]

theorem inner_resolvent (Q : ClosedQuadraticForm H) {α : ℝ} (hα : 0 < α) (x y : H) :
    ⟪Q.resolvent α hα x, y⟫_ℝ = ⟪x, Q.resolvent α hα y⟫_ℝ :=
  (Q.isCoercive_shiftedBilin hα).isSymmetric_formSolutionOperator (FormSpace.inclusion Q)
    (Q.shiftedBilin_symm α) x y

theorem inner_self_resolvent_eq (Q : ClosedQuadraticForm H) {α : ℝ} (hα : 0 < α) (h : H) :
    ⟪h, Q.resolvent α hα h⟫_ℝ =
      Q.bilinear ⟨Q.resolvent α hα h, Q.resolvent_mem_domain hα h⟩
          ⟨Q.resolvent α hα h, Q.resolvent_mem_domain hα h⟩ +
        α * ‖Q.resolvent α hα h‖ ^ 2 := by
  have heq := Q.bilinear_resolvent hα h ⟨Q.resolvent α hα h, Q.resolvent_mem_domain hα h⟩
  rw [real_inner_self_eq_norm_sq] at heq; exact heq.symm

theorem inner_self_resolvent_nonneg (Q : ClosedQuadraticForm H) {α : ℝ} (hα : 0 < α) (h : H) :
    0 ≤ ⟪h, Q.resolvent α hα h⟫_ℝ :=
  (Q.isCoercive_shiftedBilin hα).inner_formSolutionOperator_self_nonneg (FormSpace.inclusion Q) h

theorem norm_resolvent_apply_le (Q : ClosedQuadraticForm H) {α : ℝ} (hα : 0 < α) (h : H) :
    ‖Q.resolvent α hα h‖ ≤ α⁻¹ * ‖h‖ := by
  have heq := Q.inner_self_resolvent_eq hα h
  have hQnn := Q.nonneg ⟨Q.resolvent α hα h, Q.resolvent_mem_domain hα h⟩
  have hle : α * ‖Q.resolvent α hα h‖ ^ 2 ≤ ‖h‖ * ‖Q.resolvent α hα h‖ :=
    (by linarith : α * ‖Q.resolvent α hα h‖ ^ 2 ≤ ⟪h, Q.resolvent α hα h⟫_ℝ).trans
      (real_inner_le_norm _ _)
  rcases eq_or_ne ‖Q.resolvent α hα h‖ 0 with h0 | hne
  · rw [h0]; exact mul_nonneg (inv_nonneg.mpr hα.le) (norm_nonneg _)
  · exact (le_inv_mul_iff₀ hα).mpr (le_of_mul_le_mul_right (by simpa only [sq, mul_assoc] using hle)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)))

theorem norm_resolvent_le (Q : ClosedQuadraticForm H) {α : ℝ} (hα : 0 < α) :
    ‖Q.resolvent α hα‖ ≤ α⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hα.le) (Q.norm_resolvent_apply_le hα)

theorem resolvent_sub_resolvent_apply (Q : ClosedQuadraticForm H) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (h : H) :
    Q.resolvent α hα h - Q.resolvent β hβ h =
      (β - α) • Q.resolvent α hα (Q.resolvent β hβ h) := by
  set u := Q.resolvent α hα h; set v := Q.resolvent β hβ h
  have hu := Q.resolvent_mem_domain hα h; have hv := Q.resolvent_mem_domain hβ h
  have heq : Q.resolvent α hα ((β - α) • v) = u - v := by
    refine Q.eq_resolvent_of_forall hα (Q.domain.sub_mem hu hv) fun z ↦ ?_
    have hz_α := Q.bilinear_resolvent hα h z; have hz_β := Q.bilinear_resolvent hβ h z
    rw [show (⟨u - v, Q.domain.sub_mem hu hv⟩ : Q.domain) = ⟨u, hu⟩ - ⟨v, hv⟩ from
      Subtype.ext rfl, map_sub, LinearMap.sub_apply, inner_sub_left, real_inner_smul_left]
    linarith
  rw [map_smul] at heq; exact heq.symm

theorem resolvent_sub_resolvent (Q : ClosedQuadraticForm H) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) :
    Q.resolvent α hα - Q.resolvent β hβ =
      (β - α) • ((Q.resolvent α hα).comp (Q.resolvent β hβ)) := by
  ext h; exact Q.resolvent_sub_resolvent_apply hα hβ h

theorem resolvent_comm (Q : ClosedQuadraticForm H) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (Q.resolvent α hα).comp (Q.resolvent β hβ) =
      (Q.resolvent β hβ).comp (Q.resolvent α hα) := by
  rcases eq_or_ne α β with rfl | hne
  · rfl
  · have h3 : (β - α) • ((Q.resolvent α hα).comp (Q.resolvent β hβ)) =
        (β - α) • ((Q.resolvent β hβ).comp (Q.resolvent α hα)) := by
      calc (β - α) • ((Q.resolvent α hα).comp (Q.resolvent β hβ))
          = Q.resolvent α hα - Q.resolvent β hβ := (Q.resolvent_sub_resolvent hα hβ).symm
        _ = -(Q.resolvent β hβ - Q.resolvent α hα) := (neg_sub _ _).symm
        _ = -((α - β) • ((Q.resolvent β hβ).comp (Q.resolvent α hα))) := by
            rw [Q.resolvent_sub_resolvent hβ hα]
        _ = (β - α) • ((Q.resolvent β hβ).comp (Q.resolvent α hα)) := by rw [← neg_smul, neg_sub]
    exact smul_right_injective _ (sub_ne_zero.mpr hne.symm) h3

/-! ### Yosida approximating forms and exact monotonicity identities -/

/-- The Yosida approximating quadratic form `Q_β(u) = β ⟪u - β R_β u, u⟫`. -/
noncomputable def yosidaForm (Q : ClosedQuadraticForm H) (β : ℝ) (hβ : 0 < β) (u : H) : ℝ :=
  β * ⟪u - β • Q.resolvent β hβ u, u⟫_ℝ

theorem yosidaForm_def (Q : ClosedQuadraticForm H) (β : ℝ) (hβ : 0 < β) (u : H) :
    Q.yosidaForm β hβ u = β * ⟪u - β • Q.resolvent β hβ u, u⟫_ℝ := (rfl)

private theorem bilinear_smul_resolvent (Q : ClosedQuadraticForm H) {β : ℝ} (hβ : 0 < β)
    (u : H) (v : Q.domain) :
    Q.bilinear ⟨β • Q.resolvent β hβ u, Q.domain.smul_mem β (Q.resolvent_mem_domain hβ u)⟩ v =
      β * ⟪u - β • Q.resolvent β hβ u, (v : H)⟫_ℝ := by
  have hbil := Q.bilinear_resolvent hβ u v
  rw [show (⟨β • Q.resolvent β hβ u,
        Q.domain.smul_mem β (Q.resolvent_mem_domain hβ u)⟩ : Q.domain) =
      β • ⟨Q.resolvent β hβ u, Q.resolvent_mem_domain hβ u⟩ from Subtype.ext rfl,
    map_smul, LinearMap.smul_apply, smul_eq_mul, inner_sub_left, real_inner_smul_left,
    show Q.bilinear ⟨Q.resolvent β hβ u, Q.resolvent_mem_domain hβ u⟩ v =
      ⟪u, (v : H)⟫_ℝ - β * ⟪Q.resolvent β hβ u, (v : H)⟫_ℝ by linarith]

theorem yosidaForm_eq_bilinear_add (Q : ClosedQuadraticForm H) {β : ℝ} (hβ : 0 < β)
    (u : H) :
    Q.yosidaForm β hβ u =
      Q.bilinear ⟨β • Q.resolvent β hβ u, Q.domain.smul_mem β (Q.resolvent_mem_domain hβ u)⟩
          ⟨β • Q.resolvent β hβ u, Q.domain.smul_mem β (Q.resolvent_mem_domain hβ u)⟩ +
        β * ‖u - β • Q.resolvent β hβ u‖ ^ 2 := by
  let uβ : Q.domain := ⟨β • Q.resolvent β hβ u,
    Q.domain.smul_mem β (Q.resolvent_mem_domain hβ u)⟩
  rw [Q.bilinear_smul_resolvent hβ u uβ, yosidaForm_def, ← real_inner_self_eq_norm_sq,
    show u - β • Q.resolvent β hβ u = u - (uβ : H) from rfl]
  have hid : ⟪u - (uβ : H), u⟫_ℝ = ⟪u - (uβ : H), (uβ : H)⟫_ℝ + ⟪u - (uβ : H), u - (uβ : H)⟫_ℝ := by
    rw [← inner_add_right, add_sub_cancel]
  rw [hid]; ring

theorem yosidaForm_nonneg (Q : ClosedQuadraticForm H) {β : ℝ} (hβ : 0 < β) (u : H) :
    0 ≤ Q.yosidaForm β hβ u := by
  rw [Q.yosidaForm_eq_bilinear_add hβ u]
  exact add_nonneg (Q.nonneg _) (mul_nonneg hβ.le (sq_nonneg _))

theorem yosidaForm_sub_yosidaForm (Q : ClosedQuadraticForm H) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (u : H) :
    Q.yosidaForm β hβ u - Q.yosidaForm α hα u =
      Q.bilinear
          (⟨β • Q.resolvent β hβ u, Q.domain.smul_mem β (Q.resolvent_mem_domain hβ u)⟩ -
            ⟨α • Q.resolvent α hα u, Q.domain.smul_mem α (Q.resolvent_mem_domain hα u)⟩)
          (⟨β • Q.resolvent β hβ u, Q.domain.smul_mem β (Q.resolvent_mem_domain hβ u)⟩ -
            ⟨α • Q.resolvent α hα u, Q.domain.smul_mem α (Q.resolvent_mem_domain hα u)⟩) +
        (β - α) * ‖u - β • Q.resolvent β hβ u‖ ^ 2 +
        α * ‖β • Q.resolvent β hβ u - α • Q.resolvent α hα u‖ ^ 2 := by
  let uα : Q.domain := ⟨α • Q.resolvent α hα u,
    Q.domain.smul_mem α (Q.resolvent_mem_domain hα u)⟩
  let uβ : Q.domain := ⟨β • Q.resolvent β hβ u,
    Q.domain.smul_mem β (Q.resolvent_mem_domain hβ u)⟩
  have hbil : Q.bilinear (uβ - uα) (uβ - uα) =
      Q.bilinear uβ uβ - 2 * Q.bilinear uα (uβ - uα) - Q.bilinear uα uα := by
    simp only [map_sub, LinearMap.sub_apply]; rw [Q.symm uβ uα]; ring
  have hα_bil : Q.bilinear uα (uβ - uα) = α * ⟪u - (uα : H), (uβ : H) - (uα : H)⟫_ℝ :=
    Q.bilinear_smul_resolvent hα u (uβ - uα)
  have hnorm : ‖u - (uα : H)‖ ^ 2 =
      ‖u - (uβ : H)‖ ^ 2 + 2 * ⟪u - (uβ : H), (uβ : H) - (uα : H)⟫_ℝ +
        ‖(uβ : H) - (uα : H)‖ ^ 2 := by
    rw [show u - (uα : H) = (u - (uβ : H)) + ((uβ : H) - (uα : H)) by abel, norm_add_sq_real]
  have hinner : ⟪u - (uα : H), (uβ : H) - (uα : H)⟫_ℝ =
      ⟪u - (uβ : H), (uβ : H) - (uα : H)⟫_ℝ + ‖(uβ : H) - (uα : H)‖ ^ 2 := by
    rw [show u - (uα : H) = (u - (uβ : H)) + ((uβ : H) - (uα : H)) by abel,
      inner_add_left, real_inner_self_eq_norm_sq]
  rw [Q.yosidaForm_eq_bilinear_add hβ u, Q.yosidaForm_eq_bilinear_add hα u]
  change (Q.bilinear uβ uβ + β * ‖u - (uβ : H)‖ ^ 2) -
      (Q.bilinear uα uα + α * ‖u - (uα : H)‖ ^ 2) =
    Q.bilinear (uβ - uα) (uβ - uα) + (β - α) * ‖u - (uβ : H)‖ ^ 2 +
      α * ‖(uβ : H) - (uα : H)‖ ^ 2
  rw [hbil, hα_bil, hnorm, hinner]; ring

theorem yosidaForm_mono (Q : ClosedQuadraticForm H) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α ≤ β) (u : H) : Q.yosidaForm α hα u ≤ Q.yosidaForm β hβ u := by
  have hid := Q.yosidaForm_sub_yosidaForm hα hβ u
  have h1 := Q.nonneg
    (⟨β • Q.resolvent β hβ u, Q.domain.smul_mem β (Q.resolvent_mem_domain hβ u)⟩ -
      ⟨α • Q.resolvent α hα u, Q.domain.smul_mem α (Q.resolvent_mem_domain hα u)⟩)
  have h2 := mul_nonneg (sub_nonneg.mpr hαβ) (sq_nonneg ‖u - β • Q.resolvent β hβ u‖)
  have h3 := mul_nonneg hα.le (sq_nonneg ‖β • Q.resolvent β hβ u - α • Q.resolvent α hα u‖)
  linarith

theorem bilinear_self_eq_yosidaForm_add (Q : ClosedQuadraticForm H) {β : ℝ} (hβ : 0 < β)
    {u : H} (hu : u ∈ Q.domain) :
    Q.bilinear ⟨u, hu⟩ ⟨u, hu⟩ =
      Q.yosidaForm β hβ u + β * ‖u - β • Q.resolvent β hβ u‖ ^ 2 +
        Q.bilinear
          (⟨u, hu⟩ -
            ⟨β • Q.resolvent β hβ u, Q.domain.smul_mem β (Q.resolvent_mem_domain hβ u)⟩)
          (⟨u, hu⟩ -
            ⟨β • Q.resolvent β hβ u, Q.domain.smul_mem β (Q.resolvent_mem_domain hβ u)⟩) := by
  let u' : Q.domain := ⟨u, hu⟩
  let uβ : Q.domain := ⟨β • Q.resolvent β hβ u,
    Q.domain.smul_mem β (Q.resolvent_mem_domain hβ u)⟩
  have hbil : Q.bilinear (u' - uβ) (u' - uβ) =
      Q.bilinear u' u' - 2 * Q.bilinear uβ u' + Q.bilinear uβ uβ := by
    simp only [map_sub, LinearMap.sub_apply]; rw [Q.symm u' uβ]; ring
  have huβ_u' : Q.bilinear uβ u' = Q.yosidaForm β hβ u := Q.bilinear_smul_resolvent hβ u u'
  have huβ_sq : Q.bilinear uβ uβ + β * ‖u - (uβ : H)‖ ^ 2 = Q.yosidaForm β hβ u :=
    (Q.yosidaForm_eq_bilinear_add hβ u).symm
  change Q.bilinear u' u' = Q.yosidaForm β hβ u + β * ‖u - (uβ : H)‖ ^ 2 +
    Q.bilinear (u' - uβ) (u' - uβ)
  rw [hbil, huβ_u']; linarith

theorem yosidaForm_le_bilinear_of_mem (Q : ClosedQuadraticForm H) {β : ℝ} (hβ : 0 < β)
    {u : H} (hu : u ∈ Q.domain) :
    Q.yosidaForm β hβ u ≤ Q.bilinear ⟨u, hu⟩ ⟨u, hu⟩ := by
  rw [Q.bilinear_self_eq_yosidaForm_add hβ hu]
  have h1 := mul_nonneg hβ.le (sq_nonneg ‖u - β • Q.resolvent β hβ u‖)
  have h2 := Q.nonneg (⟨u, hu⟩ -
    ⟨β • Q.resolvent β hβ u, Q.domain.smul_mem β (Q.resolvent_mem_domain hβ u)⟩)
  linarith

theorem tendsto_smul_resolvent_of_mem (Q : ClosedQuadraticForm H) {u : H} (hu : u ∈ Q.domain) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) • Q.resolvent (n + 1 : ℝ) (by positivity) u)) atTop
      (𝓝 u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hle : ∀ n : ℕ, ‖(n + 1 : ℝ) • Q.resolvent (n + 1 : ℝ) (by positivity) u - u‖ ≤
      Real.sqrt (Q.bilinear ⟨u, hu⟩ ⟨u, hu⟩ * (1 / (n + 1 : ℝ))) := fun n ↦ by
    have hn_pos : (0 : ℝ) < n + 1 := by positivity
    have hid := Q.bilinear_self_eq_yosidaForm_add hn_pos hu
    have h1 := Q.yosidaForm_nonneg hn_pos u
    have h2 := Q.nonneg (⟨u, hu⟩ -
      ⟨(n + 1 : ℝ) • Q.resolvent (n + 1 : ℝ) hn_pos u,
        Q.domain.smul_mem _ (Q.resolvent_mem_domain hn_pos u)⟩)
    have hsq : ‖(n + 1 : ℝ) • Q.resolvent (n + 1 : ℝ) hn_pos u - u‖ ^ 2 ≤
        Q.bilinear ⟨u, hu⟩ ⟨u, hu⟩ * (1 / (n + 1 : ℝ)) := by
      rw [norm_sub_rev, ← div_eq_mul_one_div, le_div_iff₀ hn_pos, mul_comm]
      linarith
    exact Real.le_sqrt_of_sq_le hsq
  have hlim : Tendsto (fun n : ℕ ↦ Real.sqrt (Q.bilinear ⟨u, hu⟩ ⟨u, hu⟩ * (1 / (n + 1 : ℝ))))
      atTop (𝓝 0) := by
    simpa only [mul_zero, Real.sqrt_zero] using
      (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat).sqrt
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hle hlim

theorem injective_resolvent (Q : ClosedQuadraticForm H) (hdense : Dense (Q.domain : Set H))
    {α : ℝ} (hα : 0 < α) : Function.Injective (Q.resolvent α hα) := by
  rw [injective_iff_map_eq_zero]
  intro h hh
  have hdom : ∀ v ∈ (Q.domain : Set H), ⟪h, v⟫_ℝ = 0 := fun v hv ↦ by
    have hbil := Q.bilinear_resolvent hα h ⟨v, hv⟩
    have hzero : (⟨Q.resolvent α hα h, Q.resolvent_mem_domain hα h⟩ : Q.domain) = 0 :=
      Subtype.ext hh
    rw [hzero, hh, map_zero, LinearMap.zero_apply, inner_zero_left, mul_zero, add_zero] at hbil
    exact hbil.symm
  have hall := closure_minimal (fun v hv ↦ hdom v hv)
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
  exact inner_self_eq_zero.mp (hall (hdense h))

end Resolvent

/-! ### Densely defined closed forms, generator, and symmetric contraction semigroup -/

section GeneratorSemigroup

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The generator `A` of a densely defined closed quadratic form `Q`, defined on `range R₁` by
`A (R₁ h) = R₁ h - h`. -/
noncomputable def generator (Q : ClosedQuadraticForm H) (hdense : Dense (Q.domain : Set H)) :
    H →ₗ.[ℝ] H where
  domain := LinearMap.range (Q.resolvent 1 zero_lt_one : H →ₗ[ℝ] H)
  toFun :=
    let e := LinearEquiv.ofInjective (Q.resolvent 1 zero_lt_one : H →ₗ[ℝ] H)
      (Q.injective_resolvent hdense zero_lt_one)
    Submodule.subtype _ - e.symm.toLinearMap

theorem resolvent_one_mem_generator_domain (Q : ClosedQuadraticForm H)
    (hdense : Dense (Q.domain : Set H)) (h : H) :
    Q.resolvent 1 zero_lt_one h ∈ (Q.generator hdense).domain := ⟨h, rfl⟩

theorem generator_resolvent_one_apply (Q : ClosedQuadraticForm H)
    (hdense : Dense (Q.domain : Set H)) (h : H) :
    Q.generator hdense
        ⟨Q.resolvent 1 zero_lt_one h, Q.resolvent_one_mem_generator_domain hdense h⟩ =
      Q.resolvent 1 zero_lt_one h - h := by
  let R₁ : H →ₗ[ℝ] H := (Q.resolvent 1 zero_lt_one : H →ₗ[ℝ] H)
  let e := LinearEquiv.ofInjective R₁ (Q.injective_resolvent hdense zero_lt_one)
  have he : e.symm ⟨R₁ h, ⟨h, rfl⟩⟩ = h := e.injective <| by
    rw [LinearEquiv.apply_symm_apply]; exact Subtype.ext rfl
  change (Q.resolvent 1 zero_lt_one h) - e.symm ⟨R₁ h, ⟨h, rfl⟩⟩ = Q.resolvent 1 zero_lt_one h - h
  rw [he]

theorem resolvent_mem_generator_domain (Q : ClosedQuadraticForm H)
    (hdense : Dense (Q.domain : Set H)) {α : ℝ} (hα : 0 < α) (y : H) :
    Q.resolvent α hα y ∈ (Q.generator hdense).domain := by
  have hid := Q.resolvent_sub_resolvent_apply zero_lt_one hα y
  refine ⟨y + (1 - α) • Q.resolvent α hα y, ?_⟩
  change Q.resolvent 1 zero_lt_one (y + (1 - α) • Q.resolvent α hα y) = Q.resolvent α hα y
  rw [map_add, map_smul, ← neg_sub α 1, neg_smul, ← hid]
  abel

theorem isResolventAt_generator (Q : ClosedQuadraticForm H)
    (hdense : Dense (Q.domain : Set H)) {α : ℝ} (hα : 0 < α) :
    LinearPMap.IsResolventAt (Q.generator hdense) α (Q.resolvent α hα) where
  mem_domain y := Q.resolvent_mem_generator_domain hdense hα y
  smul_sub_apply y := by
    let hy := y + (1 - α) • Q.resolvent α hα y
    have hid := Q.resolvent_sub_resolvent_apply zero_lt_one hα y
    have hR : Q.resolvent 1 zero_lt_one hy = Q.resolvent α hα y := by
      dsimp only [hy]; rw [map_add, map_smul, ← neg_sub α 1, neg_smul, ← hid]; abel
    have hsub : (⟨Q.resolvent α hα y, Q.resolvent_mem_generator_domain hdense hα y⟩ :
        (Q.generator hdense).domain) =
        ⟨Q.resolvent 1 zero_lt_one hy, Q.resolvent_one_mem_generator_domain hdense hy⟩ :=
      Subtype.ext hR.symm
    rw [hsub, Q.generator_resolvent_one_apply hdense hy, hR]
    dsimp only [hy]; module
  apply_smul_sub x := by
    obtain ⟨h, hx⟩ := x.property
    change Q.resolvent 1 zero_lt_one h = (x : H) at hx
    rw [show x = ⟨Q.resolvent 1 zero_lt_one h, Q.resolvent_one_mem_generator_domain hdense h⟩ from
      Subtype.ext hx.symm, Q.generator_resolvent_one_apply hdense h,
      show α • Q.resolvent 1 zero_lt_one h - (Q.resolvent 1 zero_lt_one h - h) =
        h + (α - 1) • Q.resolvent 1 zero_lt_one h by module,
      map_add, map_smul, ← neg_sub 1 α, neg_smul,
      ← Q.resolvent_sub_resolvent_apply hα zero_lt_one h]
    abel

theorem mem_resolventSet_generator (Q : ClosedQuadraticForm H)
    (hdense : Dense (Q.domain : Set H)) {α : ℝ} (hα : 0 < α) :
    α ∈ LinearPMap.continuousResolventSet (Q.generator hdense) :=
  (Q.isResolventAt_generator hdense hα).mem_continuousResolventSet

theorem generator_resolvent_eq (Q : ClosedQuadraticForm H)
    (hdense : Dense (Q.domain : Set H)) {α : ℝ} (hα : 0 < α) :
    LinearPMap.resolvent (Q.generator hdense) α = Q.resolvent α hα :=
  LinearPMap.resolvent_eq_of_isResolventAt (Q.isResolventAt_generator hdense hα)

theorem dense_generator_domain (Q : ClosedQuadraticForm H)
    (hdense : Dense (Q.domain : Set H)) :
    Dense ((Q.generator hdense).domain : Set H) := by
  have hsub : (Q.domain : Set H) ⊆ closure ((Q.generator hdense).domain : Set H) := fun u hu ↦
    mem_closure_of_tendsto (Q.tendsto_smul_resolvent_of_mem hu) <| Eventually.of_forall fun n ↦
      (Q.generator hdense).domain.smul_mem _
        (Q.resolvent_mem_generator_domain hdense (by positivity : (0 : ℝ) < n + 1) u)
  exact fun x ↦ closure_minimal hsub isClosed_closure (hdense x)

theorem isMDissipative_generator (Q : ClosedQuadraticForm H)
    (hdense : Dense (Q.domain : Set H)) :
    TauCeti.Semigroups.IsMDissipative (Q.generator hdense) := by
  refine TauCeti.Semigroups.isMDissipative_of_forall_norm_resolvent_le
    (fun α hα ↦ Q.mem_resolventSet_generator hdense hα) fun α hα ↦ ?_
  rw [Q.generator_resolvent_eq hdense hα]
  exact Q.norm_resolvent_le hα

theorem denseRange_resolvent_sq (Q : ClosedQuadraticForm H)
    (hdense : Dense (Q.domain : Set H)) :
    DenseRange ((Q.resolvent 1 zero_lt_one).comp (Q.resolvent 1 zero_lt_one)) := by
  have hd : DenseRange (Q.resolvent 1 zero_lt_one) := by
    change Dense (Set.range (Q.resolvent 1 zero_lt_one))
    exact Q.dense_generator_domain hdense
  exact hd.comp hd (Q.resolvent 1 zero_lt_one).continuous

variable [CompleteSpace H]

private lemma isSymmetric_exp_yosidaApproximation (Q : ClosedQuadraticForm H)
    (hdense : Dense (Q.domain : Set H)) {μ : ℝ} (hμ : 0 < μ) (t : ℝ) (u v : H) :
    ⟪NormedSpace.exp (t • LinearPMap.yosidaApproximation (Q.generator hdense) μ) u, v⟫_ℝ =
      ⟪u, NormedSpace.exp (t • LinearPMap.yosidaApproximation (Q.generator hdense) μ) v⟫_ℝ := by
  let A := Q.generator hdense
  let B : H →L[ℝ] H := t • LinearPMap.yosidaApproximation A μ
  have hRμ_symm : ∀ x y : H,
      ⟪LinearPMap.resolvent A μ x, y⟫_ℝ = ⟪x, LinearPMap.resolvent A μ y⟫_ℝ := fun x y ↦ by
    rw [Q.generator_resolvent_eq hdense hμ]; exact Q.inner_resolvent hμ x y
  have hB_symm : ∀ x y : H, ⟪B x, y⟫_ℝ = ⟪x, B y⟫_ℝ := fun x y ↦ by
    dsimp only [B]
    simp only [smul_apply, LinearPMap.yosidaApproximation_apply]
    rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hRμ_symm x y, real_inner_comm y x]
  have hpow_symm : ∀ n : ℕ, ∀ x y : H, ⟪(B ^ n) x, y⟫_ℝ = ⟪x, (B ^ n) y⟫_ℝ := fun n ↦ by
    induction n with
    | zero => intro x y; simp
    | succ n ih =>
      intro x y
      calc ⟪(B ^ (n + 1)) x, y⟫_ℝ
          = ⟪B ((B ^ n) x), y⟫_ℝ := by rw [pow_succ', mul_apply_eq_comp]
        _ = ⟪(B ^ n) x, B y⟫_ℝ := hB_symm _ _
        _ = ⟪x, (B ^ n) (B y)⟫_ℝ := ih _ _
        _ = ⟪x, (B ^ (n + 1)) y⟫_ℝ := by rw [pow_succ, mul_apply_eq_comp]
  have hexp := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B
  have hsumL := hexp.map
    ({ toFun := fun T : H →L[ℝ] H ↦ ⟪T u, v⟫_ℝ
       map_zero' := by simp
       map_add' := fun T₁ T₂ ↦ by simp [inner_add_left] } : (H →L[ℝ] H) →+ ℝ)
    (((ContinuousLinearMap.apply ℝ H u).continuous).inner continuous_const)
  have hsumR := hexp.map
    ({ toFun := fun T : H →L[ℝ] H ↦ ⟪u, T v⟫_ℝ
       map_zero' := by simp
       map_add' := fun T₁ T₂ ↦ by simp [inner_add_right] } : (H →L[ℝ] H) →+ ℝ)
    (continuous_const.inner ((ContinuousLinearMap.apply ℝ H v).continuous))
  have hterm : ∀ n : ℕ,
      ⟪((n.factorial : ℝ)⁻¹ • (B ^ n)) u, v⟫_ℝ =
        ⟪u, ((n.factorial : ℝ)⁻¹ • (B ^ n)) v⟫_ℝ := fun n ↦ by
    simp only [smul_apply, real_inner_smul_left, real_inner_smul_right]
    congr 1
    exact hpow_symm n u v
  exact hsumL.unique (hsumR.congr_fun fun n ↦ hterm n)

/-- The strongly continuous symmetric contraction semigroup generated by a densely defined
closed nonnegative symmetric quadratic form `Q`. -/
noncomputable def semigroup (Q : ClosedQuadraticForm H) (hdense : Dense (Q.domain : Set H)) :
    ProbabilityTheory.SymmetricContractionSemigroup H :=
  let hA := Q.isMDissipative_generator hdense
  let hd := Q.dense_generator_domain hdense
  let S := hA.yosidaLimitSemigroup hd
  { op := fun t ↦ S.realOperator t
    op_zero := S.toStronglyContinuousSemigroup.realOperator_zero
    op_add := fun hs ht ↦ S.toStronglyContinuousSemigroup.realOperator_add _ _ hs ht
    opNorm_le_one := fun _ ↦ S.contracting_real _
    symm := fun {t} ht u v ↦ by
      have hu := hA.tendsto_yosidaLimit hd ht u
      have hv := hA.tendsto_yosidaLimit hd ht v
      have hL : Tendsto (fun μ : ℝ ↦
          ⟪NormedSpace.exp (t • LinearPMap.yosidaApproximation (Q.generator hdense) μ) u,
            v⟫_ℝ) atTop (𝓝 ⟪S.realOperator t u, v⟫_ℝ) := by
        dsimp only [S]
        rw [TauCeti.Semigroups.IsMDissipative.yosidaLimitSemigroup_realOperator_apply hA hd ht u]
        exact hu.inner (𝕜 := ℝ) (tendsto_const_nhds (x := v))
      have hR : Tendsto (fun μ : ℝ ↦
          ⟪u, NormedSpace.exp (t • LinearPMap.yosidaApproximation (Q.generator hdense) μ) v⟫_ℝ)
          atTop (𝓝 ⟪u, S.realOperator t v⟫_ℝ) := by
        dsimp only [S]
        rw [TauCeti.Semigroups.IsMDissipative.yosidaLimitSemigroup_realOperator_apply hA hd ht v]
        exact (tendsto_const_nhds (x := u)).inner (𝕜 := ℝ) hv
      refine tendsto_nhds_unique hL (hR.congr' ?_)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with μ hμ
      exact (Q.isSymmetric_exp_yosidaApproximation hdense hμ t u v).symm
    tendsto_zero := fun u ↦ by
      have hc := S.toStronglyContinuousSemigroup.realOperator_continuousAt_zero u
      rw [ContinuousAt, S.toStronglyContinuousSemigroup.realOperator_zero_apply] at hc
      exact hc.mono_left nhdsWithin_le_nhds }

theorem semigroup_op_symm (Q : ClosedQuadraticForm H) (hdense : Dense (Q.domain : Set H))
    {t : ℝ} (ht : 0 ≤ t) (u v : H) :
    ⟪(Q.semigroup hdense).op t u, v⟫_ℝ = ⟪u, (Q.semigroup hdense).op t v⟫_ℝ :=
  (Q.semigroup hdense).symm ht u v

theorem semigroup_resolvent_eq (Q : ClosedQuadraticForm H) (hdense : Dense (Q.domain : Set H))
    {α : ℝ} (hα : 0 < α) (h : H) :
    (Q.semigroup hdense).resolvent α h = Q.resolvent α hα h := by
  let hA := Q.isMDissipative_generator hdense
  let hd := Q.dense_generator_domain hdense
  let S := hA.yosidaLimitSemigroup hd
  have h1 : (Q.semigroup hdense).resolvent α h = S.resolvent α hα h := by
    rw [ProbabilityTheory.SymmetricContractionSemigroup.resolvent_def,
      TauCeti.Semigroups.ContractionSemigroup.resolvent_apply]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    change Real.exp (-α * s) • S.realOperator s h = Real.exp (-(α * s)) • S.realOperator s h
    rw [neg_mul]
  rw [h1, ← TauCeti.Semigroups.ContractionSemigroup.generator_resolvent_eq S hα,
    TauCeti.Semigroups.IsMDissipative.yosidaLimitSemigroup_generator hA hd,
    Q.generator_resolvent_eq hdense hα]

/-! ### Identification of the semigroup Dirichlet form -/

private theorem semigroup_bilinearForm_symm {T : ProbabilityTheory.SymmetricContractionSemigroup H}
    (u v : H) : T.bilinearForm u v = T.bilinearForm v u := by
  rw [T.bilinearForm_def, T.bilinearForm_def, add_comm u v]
  congr 2
  have hneg : T.form (-(v - u)) = T.form (v - u) := by
    simp only [T.form_def]
    congr 1; ext r; simp only [mem_image]
    refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
    rw [← neg_one_smul ℝ (v - u), T.formQuotient_smul, neg_one_sq, one_mul]
  simpa only [neg_sub] using hneg

private theorem semigroup_bilinearForm_add_right
    {T : ProbabilityTheory.SymmetricContractionSemigroup H} {u v₁ v₂ : H}
    (hu : u ∈ T.formDomain) (hv₁ : v₁ ∈ T.formDomain) (hv₂ : v₂ ∈ T.formDomain) :
    T.bilinearForm u (v₁ + v₂) = T.bilinearForm u v₁ + T.bilinearForm u v₂ := by
  have h1 := T.tendsto_bilinearFormQuotient hu (T.add_mem_formDomain hv₁ hv₂)
  have h2 := (T.tendsto_bilinearFormQuotient hu hv₁).add (T.tendsto_bilinearFormQuotient hu hv₂)
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t _
  simp only [map_add, add_sub_add_comm, inner_add_right]; ring

private theorem semigroup_bilinearForm_smul_right
    {T : ProbabilityTheory.SymmetricContractionSemigroup H} {u v : H}
    (hu : u ∈ T.formDomain) (hv : v ∈ T.formDomain) (c : ℝ) :
    T.bilinearForm u (c • v) = c * T.bilinearForm u v := by
  have h1 := T.tendsto_bilinearFormQuotient hu (T.smul_mem_formDomain hv c)
  have h2 := (T.tendsto_bilinearFormQuotient hu hv).const_mul c
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t _
  simp only [map_smul, ← smul_sub, inner_smul_right]; ring

private theorem semigroup_bilinearForm_sub_right
    {T : ProbabilityTheory.SymmetricContractionSemigroup H} {u v₁ v₂ : H}
    (hu : u ∈ T.formDomain) (hv₁ : v₁ ∈ T.formDomain) (hv₂ : v₂ ∈ T.formDomain) :
    T.bilinearForm u (v₁ - v₂) = T.bilinearForm u v₁ - T.bilinearForm u v₂ := by
  rw [sub_eq_add_neg, semigroup_bilinearForm_add_right hu hv₁ (T.neg_mem_formDomain hv₂),
    ← neg_one_smul ℝ v₂, semigroup_bilinearForm_smul_right hu hv₂ (-1)]
  ring

private theorem semigroup_bilinearForm_self
    {T : ProbabilityTheory.SymmetricContractionSemigroup H} {u : H} (hu : u ∈ T.formDomain) :
    T.bilinearForm u u = T.form u :=
  tendsto_nhds_unique (T.tendsto_bilinearFormQuotient hu hu) (T.tendsto_formQuotient hu)

private theorem semigroup_bilinearForm_smul_resolvent (Q : ClosedQuadraticForm H)
    (hdense : Dense (Q.domain : Set H)) {β : ℝ} (hβ : 0 < β) (u : H)
    {v : H} (hv : v ∈ (Q.semigroup hdense).formDomain) :
    (Q.semigroup hdense).bilinearForm v (β • Q.resolvent β hβ u) =
      β * ⟪u - β • Q.resolvent β hβ u, v⟫_ℝ := by
  let T := Q.semigroup hdense
  have hres := T.resolvent_mem_formDomain_and_bilinearForm (lam := β) hβ u
  have hlin : T.bilinearForm v (β • T.resolvent β u) = β * T.bilinearForm v (T.resolvent β u) :=
    semigroup_bilinearForm_smul_right hv hres.1 β
  have heq : T.bilinearForm v (T.resolvent β u) = ⟪v, u⟫_ℝ - β * ⟪v, T.resolvent β u⟫_ℝ := by
    linarith [hres.2 hv]
  rw [← Q.semigroup_resolvent_eq hdense hβ u]
  change T.bilinearForm v (β • T.resolvent β u) = β * ⟪u - β • T.resolvent β u, v⟫_ℝ
  rw [hlin, heq, real_inner_comm v (u - β • T.resolvent β u), inner_sub_right,
    real_inner_smul_right]

private theorem semigroup_form_smul_resolvent (Q : ClosedQuadraticForm H)
    (hdense : Dense (Q.domain : Set H)) {β : ℝ} (hβ : 0 < β) (u : H) :
    (Q.semigroup hdense).form (β • Q.resolvent β hβ u) =
      Q.bilinear ⟨β • Q.resolvent β hβ u, Q.domain.smul_mem β (Q.resolvent_mem_domain hβ u)⟩
        ⟨β • Q.resolvent β hβ u, Q.domain.smul_mem β (Q.resolvent_mem_domain hβ u)⟩ := by
  let T := Q.semigroup hdense
  have hRw := (T.resolvent_mem_formDomain_and_bilinearForm hβ u).1
  have huβ_T : β • Q.resolvent β hβ u ∈ T.formDomain := by
    rw [← Q.semigroup_resolvent_eq hdense hβ u]; exact T.smul_mem_formDomain hRw β
  rw [← semigroup_bilinearForm_self huβ_T,
    Q.semigroup_bilinearForm_smul_resolvent hdense hβ u huβ_T, Q.bilinear_smul_resolvent hβ u]

private theorem yosidaForm_add_le_semigroup_form (Q : ClosedQuadraticForm H)
    (hdense : Dense (Q.domain : Set H)) {u : H}
    (huT : u ∈ (Q.semigroup hdense).formDomain) {β : ℝ} (hβ : 0 < β) :
    Q.yosidaForm β hβ u + β * ‖u - β • Q.resolvent β hβ u‖ ^ 2 ≤
      (Q.semigroup hdense).form u := by
  let T := Q.semigroup hdense
  have hRw := (T.resolvent_mem_formDomain_and_bilinearForm hβ u).1
  have huβ_T : β • Q.resolvent β hβ u ∈ T.formDomain := by
    rw [← Q.semigroup_resolvent_eq hdense hβ u]; exact T.smul_mem_formDomain hRw β
  have hdiff_T := T.sub_mem_formDomain huT huβ_T
  have hbil_exp : T.form (u - β • Q.resolvent β hβ u) =
      T.form u - 2 * Q.yosidaForm β hβ u +
        (Q.yosidaForm β hβ u - β * ‖u - β • Q.resolvent β hβ u‖ ^ 2) := by
    rw [← semigroup_bilinearForm_self hdiff_T,
      semigroup_bilinearForm_sub_right hdiff_T huT huβ_T,
      semigroup_bilinearForm_symm (u - _) u, semigroup_bilinearForm_sub_right huT huT huβ_T,
      semigroup_bilinearForm_symm (u - _) (β • Q.resolvent β hβ u),
      semigroup_bilinearForm_sub_right huβ_T huT huβ_T,
      semigroup_bilinearForm_symm (β • Q.resolvent β hβ u) u,
      semigroup_bilinearForm_self huT, Q.semigroup_bilinearForm_smul_resolvent hdense hβ u huT,
      semigroup_bilinearForm_self huβ_T, Q.semigroup_form_smul_resolvent hdense hβ u]
    have h1 := Q.yosidaForm_eq_bilinear_add hβ u
    change Q.yosidaForm β hβ u = _ at h1
    have h2 : β * ⟪u - β • Q.resolvent β hβ u, u⟫_ℝ = Q.yosidaForm β hβ u := rfl
    linarith
  linarith [T.form_nonneg (u - β • Q.resolvent β hβ u)]

theorem semigroup_formDomain_eq (Q : ClosedQuadraticForm H) (hdense : Dense (Q.domain : Set H)) :
    (Q.semigroup hdense).formDomain = (Q.domain : Set H) := by
  let T := Q.semigroup hdense
  ext u
  constructor
  · intro huT
    have hyos_le : ∀ {β : ℝ} (hβ : 0 < β),
        Q.yosidaForm β hβ u + β * ‖u - β • Q.resolvent β hβ u‖ ^ 2 ≤ T.form u :=
      fun hβ ↦ Q.yosidaForm_add_le_semigroup_form hdense huT hβ
    have hnorm_lim : Tendsto
        (fun n : ℕ ↦ (n + 1 : ℝ) • Q.resolvent (n + 1 : ℝ) (by positivity) u) atTop (𝓝 u) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hle : ∀ n : ℕ, ‖(n + 1 : ℝ) • Q.resolvent (n + 1 : ℝ) (by positivity) u - u‖ ≤
          Real.sqrt (T.form u * (1 / (n + 1 : ℝ))) := fun n ↦ by
        have hn_pos : (0 : ℝ) < n + 1 := by positivity
        have h := hyos_le hn_pos; have hy_nn := Q.yosidaForm_nonneg hn_pos u
        exact Real.le_sqrt_of_sq_le <| by
          rw [norm_sub_rev, ← div_eq_mul_one_div, le_div_iff₀ hn_pos, mul_comm]; linarith
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hle <| by
        simpa only [mul_zero, Real.sqrt_zero] using
          (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat).sqrt
    let un : ℕ → Q.domain := fun n ↦
      ⟨(n + 1 : ℝ) • Q.resolvent (n + 1 : ℝ) (by positivity) u,
        Q.domain.smul_mem _ (Q.resolvent_mem_domain (by positivity) u)⟩
    let yn : ℕ → ℝ := fun n ↦ Q.yosidaForm (n + 1 : ℝ) (by positivity) u
    have hyn_mono : Monotone yn := fun m n hmn ↦
      Q.yosidaForm_mono (by positivity) (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hmn 1) u
    have hyn_bdd : BddAbove (Set.range yn) := ⟨T.form u, by
      rintro _ ⟨n, rfl⟩
      linarith [hyos_le (by positivity : (0 : ℝ) < n + 1),
        mul_nonneg (by positivity : (0 : ℝ) ≤ n + 1)
          (sq_nonneg ‖u - (n + 1 : ℝ) • Q.resolvent (n + 1 : ℝ) (by positivity) u‖)]⟩
    have hcauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
        ‖(un m : H) - (un n : H)‖ ^ 2 + Q.bilinear (un m - un n) (un m - un n) < ε := by
      intro ε hε
      obtain ⟨N, hN⟩ :=
        Metric.cauchySeq_iff.mp (tendsto_atTop_ciSup hyn_mono hyn_bdd).cauchySeq ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hsym_bnd : ∀ {i j : ℕ}, i ≤ j → N ≤ i →
          ‖(un j : H) - (un i : H)‖ ^ 2 + Q.bilinear (un j - un i) (un j - un i) < ε := by
        intro i j hij hiN
        have hi_pos : (0 : ℝ) < i + 1 := by positivity
        have hj_pos : (0 : ℝ) < j + 1 := by positivity
        have hid := Q.yosidaForm_sub_yosidaForm hi_pos hj_pos u
        have hdiff_nn := mul_nonneg
          (sub_nonneg.mpr (by exact_mod_cast Nat.add_le_add_right hij 1 : (i + 1 : ℝ) ≤ j + 1))
          (sq_nonneg ‖u - (j + 1 : ℝ) • Q.resolvent (j + 1 : ℝ) hj_pos u‖)
        have hnorm_le : ‖(un j : H) - (un i : H)‖ ^ 2 ≤
            (i + 1 : ℝ) * ‖(un j : H) - (un i : H)‖ ^ 2 := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right
            (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)] : (1 : ℝ) ≤ i + 1) (sq_nonneg _)
        have hle_diff : ‖(un j : H) - (un i : H)‖ ^ 2 + Q.bilinear (un j - un i) (un j - un i) ≤
            yn j - yn i := by
          change ‖(un j : H) - (un i : H)‖ ^ 2 + Q.bilinear (un j - un i) (un j - un i) ≤
            Q.yosidaForm (j + 1 : ℝ) hj_pos u - Q.yosidaForm (i + 1 : ℝ) hi_pos u
          linarith
        have hdist : yn j - yn i < ε :=
          (le_abs_self _).trans_lt (by simpa only [Real.dist_eq] using hN j (hiN.trans hij) i hiN)
        exact hle_diff.trans_lt hdist
      rcases le_total n m with hnm | hmn
      · exact hsym_bnd hnm hn
      · rw [norm_sub_rev, show un m - un n = -(un n - un m) by abel]
        simp only [map_neg, LinearMap.neg_apply, neg_neg]
        exact hsym_bnd hmn hm
    obtain ⟨u₀, hu₀_lim, _⟩ := Q.complete un hcauchy
    exact (tendsto_nhds_unique hu₀_lim hnorm_lim) ▸ u₀.property
  · intro huQ
    have hdom : ∀ n : ℕ,
        (n + 1 : ℝ) • Q.resolvent (n + 1 : ℝ) (by positivity) u ∈ T.formDomain := fun n ↦ by
      rw [← Q.semigroup_resolvent_eq hdense (by positivity : (0 : ℝ) < n + 1) u]
      exact T.smul_mem_formDomain
        (T.resolvent_mem_formDomain_and_bilinearForm (by positivity : (0 : ℝ) < n + 1) u).1 _
    have hle : ∀ n : ℕ,
        T.form ((n + 1 : ℝ) • Q.resolvent (n + 1 : ℝ) (by positivity) u) ≤
          Q.bilinear ⟨u, huQ⟩ ⟨u, huQ⟩ := fun n ↦ by
      rw [Q.semigroup_form_smul_resolvent hdense (by positivity : (0 : ℝ) < n + 1) u]
      have h1 := Q.yosidaForm_eq_bilinear_add (by positivity : (0 : ℝ) < n + 1) u
      have h2 := Q.yosidaForm_le_bilinear_of_mem (by positivity : (0 : ℝ) < n + 1) huQ
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ n + 1)
        (sq_nonneg ‖u - (n + 1 : ℝ) • Q.resolvent (n + 1 : ℝ) (by positivity) u‖)]
    exact (T.form_le_of_tendsto (Q.tendsto_smul_resolvent_of_mem huQ) hdom hle).1

theorem semigroup_form_eq (Q : ClosedQuadraticForm H) (hdense : Dense (Q.domain : Set H))
    {u : H} (hu : u ∈ Q.domain) :
    (Q.semigroup hdense).form u = Q.bilinear ⟨u, hu⟩ ⟨u, hu⟩ := by
  let T := Q.semigroup hdense
  have huT : u ∈ T.formDomain := by rw [Q.semigroup_formDomain_eq hdense]; exact hu
  have hle_Q : T.form u ≤ Q.bilinear ⟨u, hu⟩ ⟨u, hu⟩ := by
    have hdom : ∀ n : ℕ,
        (n + 1 : ℝ) • Q.resolvent (n + 1 : ℝ) (by positivity) u ∈ T.formDomain := fun n ↦ by
      rw [← Q.semigroup_resolvent_eq hdense (by positivity : (0 : ℝ) < n + 1) u]
      exact T.smul_mem_formDomain
        (T.resolvent_mem_formDomain_and_bilinearForm (by positivity : (0 : ℝ) < n + 1) u).1 _
    have hle : ∀ n : ℕ,
        T.form ((n + 1 : ℝ) • Q.resolvent (n + 1 : ℝ) (by positivity) u) ≤
          Q.bilinear ⟨u, hu⟩ ⟨u, hu⟩ := fun n ↦ by
      rw [Q.semigroup_form_smul_resolvent hdense (by positivity : (0 : ℝ) < n + 1) u]
      have h1 := Q.yosidaForm_eq_bilinear_add (by positivity : (0 : ℝ) < n + 1) u
      have h2 := Q.yosidaForm_le_bilinear_of_mem (by positivity : (0 : ℝ) < n + 1) hu
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ n + 1)
        (sq_nonneg ‖u - (n + 1 : ℝ) • Q.resolvent (n + 1 : ℝ) (by positivity) u‖)]
    exact (T.form_le_of_tendsto (Q.tendsto_smul_resolvent_of_mem hu) hdom hle).2
  have hQ_le : Q.bilinear ⟨u, hu⟩ ⟨u, hu⟩ ≤ T.form u := by
    have hterm_le : ∀ n : ℕ,
        Q.eval ((n + 1 : ℝ) • Q.resolvent (n + 1 : ℝ) (by positivity) u) ≤ (T.form u : EReal) := by
      intro n
      have hmem := Q.domain.smul_mem (n + 1 : ℝ)
        (Q.resolvent_mem_domain (by positivity : (0 : ℝ) < n + 1) u)
      rw [Q.eval_of_mem hmem, EReal.coe_le_coe_iff,
        ← Q.semigroup_form_smul_resolvent hdense (by positivity : (0 : ℝ) < n + 1) u]
      have h1 := Q.yosidaForm_eq_bilinear_add (by positivity : (0 : ℝ) < n + 1) u
      have hy := Q.yosidaForm_add_le_semigroup_form hdense huT (by positivity : (0 : ℝ) < n + 1)
      rw [← Q.semigroup_form_smul_resolvent hdense (by positivity : (0 : ℝ) < n + 1) u] at h1
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ n + 1)
        (sq_nonneg ‖u - (n + 1 : ℝ) • Q.resolvent (n + 1 : ℝ) (by positivity) u‖)]
    have hev := (Q.eval_le_liminf (Q.tendsto_smul_resolvent_of_mem hu)).trans
      ((liminf_le_liminf (Eventually.of_forall hterm_le)).trans_eq (liminf_const _))
    rwa [Q.eval_of_mem hu, EReal.coe_le_coe_iff] at hev
  exact le_antisymm hle_Q hQ_le

theorem semigroup_coe_form_eq_eval (Q : ClosedQuadraticForm H)
    (hdense : Dense (Q.domain : Set H)) {u : H} (hu : u ∈ Q.domain) :
    ((Q.semigroup hdense).form u : EReal) = Q.eval u := by
  rw [Q.semigroup_form_eq hdense hu, Q.eval_of_mem hu]

theorem semigroup_bilinearForm_eq (Q : ClosedQuadraticForm H)
    (hdense : Dense (Q.domain : Set H)) {u v : H} (hu : u ∈ Q.domain) (hv : v ∈ Q.domain) :
    (Q.semigroup hdense).bilinearForm u v = Q.bilinear ⟨u, hu⟩ ⟨v, hv⟩ := by
  rw [(Q.semigroup hdense).bilinearForm_def,
    Q.semigroup_form_eq hdense (Q.domain.add_mem hu hv),
    Q.semigroup_form_eq hdense (Q.domain.sub_mem hu hv),
    show (⟨u + v, Q.domain.add_mem hu hv⟩ : Q.domain) = ⟨u, hu⟩ + ⟨v, hv⟩ from Subtype.ext rfl,
    show (⟨u - v, Q.domain.sub_mem hu hv⟩ : Q.domain) = ⟨u, hu⟩ - ⟨v, hv⟩ from Subtype.ext rfl]
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  rw [Q.symm ⟨v, hv⟩ ⟨u, hu⟩]; ring

/-! ### Quantitative uniform Yosida approximation error on `R₁²(H)` -/

theorem norm_exp_yosidaApproximation_sub_semigroup_le (Q : ClosedQuadraticForm H)
    (hdense : Dense (Q.domain : Set H)) {μ t : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t) (y : H) :
    ‖NormedSpace.exp (t • LinearPMap.yosidaApproximation (Q.generator hdense) μ)
        (Q.resolvent 1 zero_lt_one (Q.resolvent 1 zero_lt_one y)) -
      (Q.semigroup hdense).op t
        (Q.resolvent 1 zero_lt_one (Q.resolvent 1 zero_lt_one y))‖ ≤
      (4 * t / μ) * ‖y‖ := by
  let A := Q.generator hdense
  let hA := Q.isMDissipative_generator hdense
  let hd := Q.dense_generator_domain hdense
  let R₁ := Q.resolvent 1 zero_lt_one
  let w : H := R₁ y; let x : H := R₁ w
  have hw_dom : w ∈ A.domain := Q.resolvent_one_mem_generator_domain hdense y
  have hx_dom : x ∈ A.domain := Q.resolvent_one_mem_generator_domain hdense w
  let Aw : H := A ⟨w, hw_dom⟩
  have hAw_eq : Aw = R₁ y - y := Q.generator_resolvent_one_apply hdense y
  have hAw_norm : ‖Aw‖ ≤ 2 * ‖y‖ := by
    rw [hAw_eq]
    calc ‖R₁ y - y‖ ≤ ‖R₁ y‖ + ‖y‖ := norm_sub_le _ _
      _ ≤ 1⁻¹ * ‖y‖ + ‖y‖ := by gcongr; exact Q.norm_resolvent_apply_le zero_lt_one y
      _ = 2 * ‖y‖ := by rw [inv_one, one_mul, two_mul]
  let Ax : H := A ⟨x, hx_dom⟩
  have hAx_eq : Ax = R₁ Aw := by
    dsimp only [Ax, x, w]
    rw [Q.generator_resolvent_one_apply hdense (R₁ y), ← map_sub, ← hAw_eq]
  have hAx_dom : Ax ∈ A.domain := hAx_eq ▸ Q.resolvent_one_mem_generator_domain hdense Aw
  let AAx : H := A ⟨Ax, hAx_dom⟩
  have hAAx_eq : AAx = R₁ Aw - Aw := by
    have hsub : (⟨Ax, hAx_dom⟩ : A.domain) =
        ⟨R₁ Aw, Q.resolvent_one_mem_generator_domain hdense Aw⟩ := Subtype.ext hAx_eq
    dsimp only [AAx]; rw [hsub, Q.generator_resolvent_one_apply hdense Aw]
  have hAAx_norm : ‖AAx‖ ≤ 4 * ‖y‖ := by
    rw [hAAx_eq]
    calc ‖R₁ Aw - Aw‖ ≤ ‖R₁ Aw‖ + ‖Aw‖ := norm_sub_le _ _
      _ ≤ 1⁻¹ * ‖Aw‖ + ‖Aw‖ := by gcongr; exact Q.norm_resolvent_apply_le zero_lt_one Aw
      _ = 2 * ‖Aw‖ := by rw [inv_one, one_mul, two_mul]
      _ ≤ 2 * (2 * ‖y‖) := mul_le_mul_of_nonneg_left hAw_norm zero_le_two
      _ = 4 * ‖y‖ := by ring
  have hYosida_err : ∀ {κ : ℝ} (hκ : 0 < κ),
      ‖LinearPMap.yosidaApproximation A κ x - Ax‖ ≤ (4 / κ) * ‖y‖ := fun {κ} hκ ↦ by
    have hres := hA.mem_continuousResolventSet hκ
    have h1 := LinearPMap.yosidaApproximation_apply_eq_smul_resolvent_apply hres ⟨x, hx_dom⟩
    have h2 := LinearPMap.smul_sub_apply_resolvent hres Ax
    have h3 : LinearPMap.resolvent A κ AAx = A ⟨LinearPMap.resolvent A κ Ax,
        LinearPMap.resolvent_mem_domain hres Ax⟩ :=
      LinearPMap.resolvent_apply_comm hres ⟨Ax, hAx_dom⟩
    have hdiff : LinearPMap.yosidaApproximation A κ x - Ax = LinearPMap.resolvent A κ AAx := by
      rw [h1]
      change κ • LinearPMap.resolvent A κ Ax - Ax = LinearPMap.resolvent A κ AAx
      rw [h3]
      exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp h2).trans (add_comm _ _))
    rw [hdiff, Q.generator_resolvent_eq hdense hκ]
    calc ‖Q.resolvent κ hκ AAx‖ ≤ κ⁻¹ * ‖AAx‖ := Q.norm_resolvent_apply_le hκ AAx
      _ ≤ κ⁻¹ * (4 * ‖y‖) := mul_le_mul_of_nonneg_left hAAx_norm (inv_nonneg.mpr hκ.le)
      _ = (4 / κ) * ‖y‖ := by rw [div_eq_mul_inv]; ring
  have hstep : ∀ {ν : ℝ}, 0 < ν →
      ‖NormedSpace.exp (t • LinearPMap.yosidaApproximation A μ) x -
        NormedSpace.exp (t • LinearPMap.yosidaApproximation A ν) x‖ ≤
        (4 * t / μ + 4 * t / ν) * ‖y‖ := fun {ν} hν ↦ by
    have hduh := TauCeti.Semigroups.norm_exp_smul_sub_exp_smul_apply_le_of_commute
      (LinearPMap.yosidaApproximation A μ) (LinearPMap.yosidaApproximation A ν)
      (LinearPMap.yosidaApproximation_comm
        (hA.mem_continuousResolventSet hμ) (hA.mem_continuousResolventSet hν))
      (fun _ hs ↦ TauCeti.Semigroups.norm_exp_smul_yosidaApproximation_le_one
        (hA.mul_norm_resolvent_le_one hμ) hμ hs.1)
      (fun _ hs ↦ TauCeti.Semigroups.norm_exp_smul_yosidaApproximation_le_one
        (hA.mul_norm_resolvent_le_one hν) hν hs.1) ht x
    rw [one_mul, one_mul] at hduh
    have hA_diff : ‖(LinearPMap.yosidaApproximation A μ - LinearPMap.yosidaApproximation A ν) x‖ ≤
        (4 / μ + 4 / ν) * ‖y‖ := by
      rw [sub_apply]
      calc ‖LinearPMap.yosidaApproximation A μ x - LinearPMap.yosidaApproximation A ν x‖
          ≤ ‖LinearPMap.yosidaApproximation A μ x - Ax‖ +
              ‖Ax - LinearPMap.yosidaApproximation A ν x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (4 / μ) * ‖y‖ + (4 / ν) * ‖y‖ := by
            rw [norm_sub_rev Ax _]; exact add_le_add (hYosida_err hμ) (hYosida_err hν)
        _ = (4 / μ + 4 / ν) * ‖y‖ := by ring
    exact hduh.trans ((mul_le_mul_of_nonneg_left hA_diff ht).trans_eq (by ring))
  have hlim_L : Tendsto (fun ν : ℝ ↦
      ‖NormedSpace.exp (t • LinearPMap.yosidaApproximation A μ) x -
        NormedSpace.exp (t • LinearPMap.yosidaApproximation A ν) x‖)
      atTop (𝓝 ‖NormedSpace.exp (t • LinearPMap.yosidaApproximation A μ) x -
        (Q.semigroup hdense).op t x‖) := by
    change Tendsto (fun ν : ℝ ↦
        ‖NormedSpace.exp (t • LinearPMap.yosidaApproximation A μ) x -
          NormedSpace.exp (t • LinearPMap.yosidaApproximation A ν) x‖)
      atTop (𝓝 ‖NormedSpace.exp (t • LinearPMap.yosidaApproximation A μ) x -
        (hA.yosidaLimitSemigroup hd).realOperator t x‖)
    rw [TauCeti.Semigroups.IsMDissipative.yosidaLimitSemigroup_realOperator_apply hA hd ht x]
    exact (tendsto_const_nhds.sub (hA.tendsto_yosidaLimit hd ht x)).norm
  have hlim_R : Tendsto (fun ν : ℝ ↦ (4 * t / μ + 4 * t / ν) * ‖y‖)
      atTop (𝓝 ((4 * t / μ) * ‖y‖)) := by
    have hinv : Tendsto (fun ν : ℝ ↦ 4 * t / ν) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_atTop_zero.const_mul (4 * t)
    simpa only [add_zero] using (tendsto_const_nhds.add hinv).mul_const ‖y‖
  exact le_of_tendsto_of_tendsto hlim_L hlim_R
    (eventually_gt_atTop (0 : ℝ) |>.mono fun ν hν ↦ hstep hν)

end GeneratorSemigroup

end ClosedQuadraticForm

end Variational
