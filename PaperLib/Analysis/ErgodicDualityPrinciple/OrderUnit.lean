module

public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.ContinuousMap.Lattice

import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Order Units, Cohomological Ergodic Envelopes, and Invariant State Duality

This file develops the abstract order-unit and Hahn–Banach cohomological duality framework for
positive linear operators `T : E →ₚ[ℝ] E` fixing an order unit `u : E` in an ordered real vector
space `E`.

Given an element `u : E`, we define `IsOrderUnit u` together with its upper and lower order-unit
gauges `orderUnitSup u x` and `orderUnitInf u x`, and specialize them to the constant-one function
`1 : C(X, ℝ)` and the Koopman operator `ContinuousMap.koopman τ` on a compact space `X`. For a
positive linear endomorphism `T : E →ₚ[ℝ] E`, we introduce normalized `T`-invariant positive linear
functionals (`PositiveLinearMap.IsInvariantState`) and the cohomological ergodic envelopes
`PositiveLinearMap.ergodicUpperEnvelope` and `PositiveLinearMap.ergodicLowerEnvelope` formed by
infimizing or supremizing over coboundary perturbations `T g - g`. Using the sublinear Hahn–Banach
extension theorem, we establish exact duality between invariant states and the cohomological ergodic
envelopes.

## Main declarations

* `IsOrderUnit`: predicate that `u : E` dominates every element of `E` up to a nonnegative real
  scalar multiple.
* `orderUnitSup`, `orderUnitInf`: upper and lower order-unit gauges attached to `u`.
* `ContinuousMap.isOrderUnit_one`, `ContinuousMap.orderUnitSup_one_eq_ciSup`,
  `ContinuousMap.orderUnitInf_one_eq_ciInf`, `ContinuousMap.koopman`: specialization to
  `1 : C(X, ℝ)` and composition operators on continuous functions.
* `PositiveLinearMap.IsInvariantState`: positive linear functionals `φ : E →ₚ[ℝ] ℝ` normalized by
  `φ u = 1` and invariant under `T` (`φ.comp T = φ`).
* `PositiveLinearMap.ergodicUpperEnvelope`, `PositiveLinearMap.ergodicLowerEnvelope`: upper and
  lower cohomological ergodic envelopes of an observable `f : E`.
* `PositiveLinearMap.exists_isInvariantState_apply_eq_ergodicUpperEnvelope`,
  `PositiveLinearMap.exists_isInvariantState_apply_eq_ergodicLowerEnvelope`,
  `PositiveLinearMap.sSup_isInvariantState_eq_ergodicUpperEnvelope`,
  `PositiveLinearMap.sInf_isInvariantState_eq_ergodicLowerEnvelope`,
  `PositiveLinearMap.forall_isInvariantState_apply_eq_iff`: Hahn–Banach cohomological ergodic
  duality theorems.
-/

public section

/-! ### Order units and order-unit gauges -/

section IsOrderUnitDefs

variable {E : Type*} [AddCommGroup E] [PartialOrder E] [Module ℝ E]

/-- An element `u` of an ordered real module `E` is an order unit if every element `x : E` is
bounded above by a nonnegative real multiple of `u`. -/
def IsOrderUnit (u : E) : Prop := ∀ x : E, ∃ r : ℝ, 0 ≤ r ∧ x ≤ r • u

/-- Definitional characterization of `IsOrderUnit`. -/
lemma isOrderUnit_def (u : E) : IsOrderUnit u ↔ ∀ x : E, ∃ r : ℝ, 0 ≤ r ∧ x ≤ r • u := by rfl

/-- Characterization of `IsOrderUnit u` by upper scalar domination of every element of `E`. -/
@[simp, grind =]
lemma isOrderUnit_iff {u : E} : IsOrderUnit u ↔ ∀ x : E, ∃ r : ℝ, 0 ≤ r ∧ x ≤ r • u := by rfl

/-- For an order unit `u`, `{c : ℝ | x ≤ c • u}` is nonempty for every `x : E`. -/
theorem nonempty_upperBounds_orderUnit {u : E} (hu : IsOrderUnit u) (x : E) :
    {c : ℝ | x ≤ c • u}.Nonempty :=
  let ⟨r, hr⟩ := hu x; ⟨r, hr.2⟩

end IsOrderUnitDefs

section IsOrderUnitOrdered

variable {E : Type*} [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E]

/-- Every order unit in an ordered real module is nonnegative. -/
theorem IsOrderUnit.nonneg {u : E} (hu : IsOrderUnit u) : 0 ≤ u := by
  obtain ⟨r, hr, hru⟩ := hu (-u)
  have hsum : 0 ≤ (r + 1) • u := calc
    (0 : E) = -u + u := (neg_add_cancel u).symm
    _ ≤ r • u + u := by gcongr
    _ = (r + 1) • u := by rw [add_smul, one_smul]
  have hpos : 0 < r + 1 := by linarith
  simpa [smul_smul, inv_mul_cancel₀ hpos.ne'] using
    smul_le_smul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)

/-- Every element is symmetrically bounded between `-r • u` and `r • u` for some `r ≥ 0` when `u`
is an order unit. -/
theorem IsOrderUnit.exists_abs_le {u : E} (hu : IsOrderUnit u) (x : E) :
    ∃ r : ℝ, 0 ≤ r ∧ -r • u ≤ x ∧ x ≤ r • u := by
  obtain ⟨r₁, hr₁, hx₁⟩ := hu x
  obtain ⟨r₂, -, hx₂⟩ := hu (-x)
  refine ⟨max r₁ r₂, hr₁.trans (le_max_left r₁ r₂), ?_,
    hx₁.trans (smul_le_smul_of_nonneg_right (le_max_left r₁ r₂) hu.nonneg)⟩
  simpa [neg_smul] using neg_le.mp
    (hx₂.trans (smul_le_smul_of_nonneg_right (le_max_right r₁ r₂) hu.nonneg))

/-- Characterization of order units via two-sided scalar bounds. -/
theorem isOrderUnit_iff_exists_abs_le {u : E} :
    IsOrderUnit u ↔ 0 ≤ u ∧ ∀ x : E, ∃ r : ℝ, 0 ≤ r ∧ -r • u ≤ x ∧ x ≤ r • u :=
  ⟨fun hu ↦ ⟨hu.nonneg, hu.exists_abs_le⟩, fun h x ↦ let ⟨r, hr⟩ := h.2 x; ⟨r, hr.1, hr.2.2⟩⟩

/-- In a nontrivial ordered real module, an order unit is nonzero. -/
theorem IsOrderUnit.ne_zero [Nontrivial E] {u : E} (hu : IsOrderUnit u) : u ≠ 0 := fun hu0 ↦ by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  obtain ⟨r, -, hlo, hhi⟩ := hu.exists_abs_le x
  rw [hu0, smul_zero] at hlo hhi
  exact hx (le_antisymm hhi hlo)

/-- In a nontrivial ordered real module, an order unit is strictly positive. -/
theorem IsOrderUnit.pos [Nontrivial E] {u : E} (hu : IsOrderUnit u) : 0 < u :=
  lt_of_le_of_ne hu.nonneg hu.ne_zero.symm

/-- In a nontrivial ordered real module, an order unit is not nonpositive. -/
theorem IsOrderUnit.not_nonpos [Nontrivial E] {u : E} (hu : IsOrderUnit u) : ¬ u ≤ 0 :=
  not_le_of_gt hu.pos

/-- Scalar faithfulness along an order unit: `a • u ≤ b • u` implies `a ≤ b`. -/
theorem IsOrderUnit.le_of_smul_le_smul [Nontrivial E] {u : E} (hu : IsOrderUnit u) {a b : ℝ}
    (h : a • u ≤ b • u) : a ≤ b := by
  by_contra! hlt
  have hpos : 0 < a - b := sub_pos.mpr hlt
  have hsub : (a - b) • u ≤ 0 := by rw [sub_smul]; exact sub_nonpos.mpr h
  refine hu.not_nonpos ?_
  simpa [smul_smul, inv_mul_cancel₀ hpos.ne'] using
    smul_le_smul_of_nonneg_left hsub (inv_nonneg.mpr hpos.le)

/-- Order-embedding property of `c ↦ c • u` for an order unit `u` when `Nontrivial E`. -/
theorem IsOrderUnit.smul_le_smul_iff [Nontrivial E] {u : E} (hu : IsOrderUnit u) {a b : ℝ} :
    a • u ≤ b • u ↔ a ≤ b :=
  ⟨hu.le_of_smul_le_smul, fun hab ↦ smul_le_smul_of_nonneg_right hab hu.nonneg⟩

end IsOrderUnitOrdered

section OrderUnitGaugesDefs

variable {E : Type*} [SMul ℝ E] [LE E]

/-- Upper order-unit gauge `inf {c : ℝ | x ≤ c • u}` of `x` with respect to `u`. -/
noncomputable def orderUnitSup (u x : E) : ℝ := sInf {c : ℝ | x ≤ c • u}

/-- Lower order-unit gauge `sup {c : ℝ | c • u ≤ x}` of `x` with respect to `u`. -/
noncomputable def orderUnitInf (u x : E) : ℝ := sSup {c : ℝ | c • u ≤ x}

/-- Definitional unfolding of `orderUnitSup`. -/
lemma orderUnitSup_def (u x : E) : orderUnitSup u x = sInf {c : ℝ | x ≤ c • u} := by rfl

/-- Definitional unfolding of `orderUnitInf`. -/
lemma orderUnitInf_def (u x : E) : orderUnitInf u x = sSup {c : ℝ | c • u ≤ x} := by rfl

end OrderUnitGaugesDefs

section OrderUnitGaugesNeg

variable {E : Type*} [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E] [Module ℝ E]

/-- Duality between the lower and upper order-unit gauges under negation. -/
theorem orderUnitInf_eq_neg_orderUnitSup_neg (u x : E) :
    orderUnitInf u x = -orderUnitSup u (-x) := by
  rw [orderUnitInf_def, orderUnitSup_def, Real.sInf_def, neg_neg]
  exact congrArg sSup (Set.ext fun c ↦ by simp [neg_smul])

end OrderUnitGaugesNeg

section OrderUnitGaugesProps

variable {E : Type*} [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E]

/-- For an order unit `u` in a nontrivial module, `{c : ℝ | x ≤ c • u}` is bounded below. -/
theorem bddBelow_upperBounds_orderUnit [Nontrivial E] {u : E} (hu : IsOrderUnit u) (x : E) :
    BddBelow {c : ℝ | x ≤ c • u} :=
  let ⟨r, hr⟩ := hu.exists_abs_le x
  ⟨-r, fun _ hc ↦ hu.le_of_smul_le_smul (hr.2.1.trans hc)⟩

/-- For an order unit `u`, `{c : ℝ | c • u ≤ x}` is nonempty for every `x : E`. -/
theorem nonempty_lowerBounds_orderUnit {u : E} (hu : IsOrderUnit u) (x : E) :
    {c : ℝ | c • u ≤ x}.Nonempty :=
  let ⟨r, hr⟩ := hu.exists_abs_le x; ⟨-r, hr.2.1⟩

/-- For an order unit `u` in a nontrivial module, `{c : ℝ | c • u ≤ x}` is bounded above. -/
theorem bddAbove_lowerBounds_orderUnit [Nontrivial E] {u : E} (hu : IsOrderUnit u) (x : E) :
    BddAbove {c : ℝ | c • u ≤ x} :=
  let ⟨r, hr⟩ := hu x; ⟨r, fun _ hcx ↦ hu.le_of_smul_le_smul (hcx.trans hr.2)⟩

/-- If `x ≤ c • u`, then `orderUnitSup u x ≤ c`. -/
theorem orderUnitSup_le_of_le [Nontrivial E] {u : E} (hu : IsOrderUnit u) {x : E} {c : ℝ}
    (h : x ≤ c • u) : orderUnitSup u x ≤ c :=
  csInf_le (bddBelow_upperBounds_orderUnit hu x) h

/-- If `c • u ≤ x`, then `c ≤ orderUnitInf u x`. -/
theorem le_orderUnitInf_of_le [Nontrivial E] {u : E} (hu : IsOrderUnit u) {x : E} {c : ℝ}
    (h : c • u ≤ x) : c ≤ orderUnitInf u x :=
  le_csSup (bddAbove_lowerBounds_orderUnit hu x) h

/-- Monotonicity of the upper order-unit gauge `orderUnitSup u`. -/
theorem orderUnitSup_mono [Nontrivial E] {u : E} (hu : IsOrderUnit u) {x y : E} (hxy : x ≤ y) :
    orderUnitSup u x ≤ orderUnitSup u y :=
  le_csInf (nonempty_upperBounds_orderUnit hu y) fun _ hc ↦
    orderUnitSup_le_of_le hu (hxy.trans hc)

/-- Monotonicity of the lower order-unit gauge `orderUnitInf u`. -/
theorem orderUnitInf_mono [Nontrivial E] {u : E} (hu : IsOrderUnit u) {x y : E} (hxy : x ≤ y) :
    orderUnitInf u x ≤ orderUnitInf u y := by
  rw [orderUnitInf_eq_neg_orderUnitSup_neg, orderUnitInf_eq_neg_orderUnitSup_neg]
  exact neg_le_neg (orderUnitSup_mono hu (neg_le_neg hxy))

/-- Exact value of `orderUnitSup u` on scalar multiples of `u`. -/
theorem orderUnitSup_smul_self [Nontrivial E] {u : E} (hu : IsOrderUnit u) (c : ℝ) :
    orderUnitSup u (c • u) = c := by
  have hset : {d : ℝ | c • u ≤ d • u} = Set.Ici c := Set.ext fun _ ↦ hu.smul_le_smul_iff
  rw [orderUnitSup_def, hset, csInf_Ici]

/-- Exact value of `orderUnitInf u` on scalar multiples of `u`. -/
theorem orderUnitInf_smul_self [Nontrivial E] {u : E} (hu : IsOrderUnit u) (c : ℝ) :
    orderUnitInf u (c • u) = c := by
  rw [orderUnitInf_eq_neg_orderUnitSup_neg, ← neg_smul, orderUnitSup_smul_self hu, neg_neg]

/-- The upper order-unit gauge vanishes at `0`. -/
theorem orderUnitSup_zero [Nontrivial E] {u : E} (hu : IsOrderUnit u) : orderUnitSup u 0 = 0 := by
  simpa using orderUnitSup_smul_self hu 0

/-- The lower order-unit gauge vanishes at `0`. -/
theorem orderUnitInf_zero [Nontrivial E] {u : E} (hu : IsOrderUnit u) : orderUnitInf u 0 = 0 := by
  simpa using orderUnitInf_smul_self hu 0

/-- Subadditivity of the upper order-unit gauge `orderUnitSup u`. -/
theorem orderUnitSup_add_le [Nontrivial E] {u : E} (hu : IsOrderUnit u) (x y : E) :
    orderUnitSup u (x + y) ≤ orderUnitSup u x + orderUnitSup u y := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨c₁, hc₁, hlt₁⟩ := Real.lt_sInf_add_pos (nonempty_upperBounds_orderUnit hu x) hε2
  obtain ⟨c₂, hc₂, hlt₂⟩ := Real.lt_sInf_add_pos (nonempty_upperBounds_orderUnit hu y) hε2
  have hxy : x + y ≤ (c₁ + c₂) • u := by rw [add_smul]; exact add_le_add hc₁ hc₂
  have hle : orderUnitSup u (x + y) ≤ c₁ + c₂ := orderUnitSup_le_of_le hu hxy
  rw [← orderUnitSup_def] at hlt₁ hlt₂
  linarith

/-- Nonnegative homogeneity of the upper order-unit gauge `orderUnitSup u`. -/
theorem orderUnitSup_smul_of_nonneg [Nontrivial E] {u : E} (hu : IsOrderUnit u) {c : ℝ}
    (hc : 0 ≤ c) (x : E) : orderUnitSup u (c • x) = c * orderUnitSup u x := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp [orderUnitSup_zero hu]
  · have hscale {a : ℝ} (ha : 0 < a) (y : E) : orderUnitSup u (a • y) ≤ a * orderUnitSup u y := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨d, hd, hlt⟩ :=
        Real.lt_sInf_add_pos (nonempty_upperBounds_orderUnit hu y) (div_pos hε ha)
      have hay : a • y ≤ (a * d) • u := by
        rw [← smul_smul]; exact smul_le_smul_of_nonneg_left hd ha.le
      have hle : orderUnitSup u (a • y) ≤ a * d := orderUnitSup_le_of_le hu hay
      have hmul : a * d < a * orderUnitSup u y + ε := calc
        a * d < a * (orderUnitSup u y + ε / a) :=
          mul_lt_mul_of_pos_left (by simpa [orderUnitSup_def] using hlt) ha
        _ = a * orderUnitSup u y + ε := by rw [mul_add, mul_div_cancel₀ _ ha.ne']
      linarith
    refine le_antisymm (hscale hcpos x) ((le_inv_mul_iff₀ hcpos).mp ?_)
    simpa [inv_smul_smul₀ hcpos.ne'] using hscale (inv_pos.mpr hcpos) (c • x)

/-- Translation equivariance of `orderUnitSup u` along scalar multiples of `u`. -/
theorem orderUnitSup_add_smul_self [Nontrivial E] {u : E} (hu : IsOrderUnit u) (x : E) (c : ℝ) :
    orderUnitSup u (x + c • u) = orderUnitSup u x + c := by
  refine le_antisymm ((orderUnitSup_add_le hu x (c • u)).trans_eq
    (by rw [orderUnitSup_smul_self hu])) ?_
  have h := orderUnitSup_add_le hu (x + c • u) (-c • u)
  rw [neg_smul, add_neg_cancel_right, ← neg_smul, orderUnitSup_smul_self hu] at h
  linarith

/-- The lower order-unit gauge never exceeds the upper order-unit gauge. -/
theorem orderUnitInf_le_orderUnitSup [Nontrivial E] {u : E} (hu : IsOrderUnit u) (x : E) :
    orderUnitInf u x ≤ orderUnitSup u x :=
  csSup_le (nonempty_lowerBounds_orderUnit hu x) fun _ hc₁ ↦
    le_csInf (nonempty_upperBounds_orderUnit hu x) fun _ hc₂ ↦
      hu.le_of_smul_le_smul (hc₁.trans hc₂)

end OrderUnitGaugesProps

/-! ### Specialization to continuous functions and Koopman operators -/

namespace ContinuousMap

section OrderedSMul

variable {α R M : Type*} [TopologicalSpace α] [TopologicalSpace M] [PartialOrder M]
  [SMul R M] [ContinuousConstSMul R M]

/-- Pointwise scalar multiplication by nonnegative scalars on `C(α, M)` is monotone. -/
instance instPosSMulMono [Zero R] [Preorder R] [PosSMulMono R M] : PosSMulMono R C(α, M) where
  smul_le_smul_of_nonneg_left _ ha _ _ hfg x := smul_le_smul_of_nonneg_left (hfg x) ha

/-- Pointwise scalar multiplication of a nonnegative map in `C(α, M)` is monotone. -/
instance instSMulPosMono [Preorder R] [Zero M] [SMulPosMono R M] : SMulPosMono R C(α, M) where
  smul_le_smul_of_nonneg_right _ hf _ _ ha x := smul_le_smul_of_nonneg_right ha (hf x)

/-- Continuous functions into an ordered module form an ordered module under the pointwise order. -/
instance instIsOrderedModule [Zero R] [Preorder R] [Zero M] [IsOrderedModule R M] :
    IsOrderedModule R C(α, M) where

end OrderedSMul

/-- On a compact topological space `X`, the constant function `1 : C(X, ℝ)` is an order unit. -/
theorem isOrderUnit_one {X : Type*} [TopologicalSpace X] [CompactSpace X] :
    IsOrderUnit (1 : C(X, ℝ)) :=
  fun f ↦ ⟨‖f‖, norm_nonneg f, fun x ↦ by simpa using f.apply_le_norm x⟩

/-- On a nonempty compact space `X`, the upper order-unit gauge with respect to `1 : C(X, ℝ)`
coincides with the pointwise supremum `⨆ x : X, f x`. -/
theorem orderUnitSup_one_eq_ciSup {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (f : C(X, ℝ)) : orderUnitSup (1 : C(X, ℝ)) f = ⨆ x : X, f x := by
  have hbdd : BddAbove (Set.range f) := (isCompact_range f.continuous).bddAbove
  have hset : {c : ℝ | f ≤ c • (1 : C(X, ℝ))} = Set.Ici (⨆ x : X, f x) := by
    ext c; simp [ContinuousMap.le_def, ciSup_le_iff hbdd]
  rw [orderUnitSup_def, hset, csInf_Ici]

/-- On a nonempty compact space `X`, the lower order-unit gauge with respect to `1 : C(X, ℝ)`
coincides with the pointwise infimum `⨅ x : X, f x`. -/
theorem orderUnitInf_one_eq_ciInf {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (f : C(X, ℝ)) : orderUnitInf (1 : C(X, ℝ)) f = ⨅ x : X, f x := by
  have hbdd : BddBelow (Set.range f) := (isCompact_range f.continuous).bddBelow
  have hset : {c : ℝ | c • (1 : C(X, ℝ)) ≤ f} = Set.Iic (⨅ x : X, f x) := by
    ext c; simp [ContinuousMap.le_def, le_ciInf_iff hbdd]
  rw [orderUnitInf_def, hset, csSup_Iic]

/-- The Koopman (composition) operator `g ↦ g.comp τ` induced by a continuous self-map
`τ : C(X, X)` as a positive linear endomorphism of `C(X, ℝ)`. -/
def koopman {X : Type*} [TopologicalSpace X] (τ : C(X, X)) : C(X, ℝ) →ₚ[ℝ] C(X, ℝ) where
  toLinearMap := (compRightAlgHom ℝ ℝ τ).toLinearMap
  monotone' _ _ hfg x := hfg (τ x)

/-- Definitional unfolding of `ContinuousMap.koopman` as precomposition with `τ`. -/
lemma koopman_def {X : Type*} [TopologicalSpace X] (τ : C(X, X)) (g : C(X, ℝ)) :
    koopman τ g = g.comp τ := by rfl

/-- Pointwise evaluation of `ContinuousMap.koopman τ g`: `koopman τ g x = g (τ x)`. -/
@[simp, grind =]
lemma koopman_apply {X : Type*} [TopologicalSpace X] (τ : C(X, X)) (g : C(X, ℝ)) (x : X) :
    koopman τ g x = g (τ x) := by rfl

/-- The Koopman operator fixes the constant-one function `1 : C(X, ℝ)`. -/
@[simp]
theorem koopman_one {X : Type*} [TopologicalSpace X] (τ : C(X, X)) : koopman τ 1 = 1 := by
  ext x; simp

end ContinuousMap

/-! ### Invariant states and cohomological ergodic envelopes -/

namespace PositiveLinearMap

section InvariantStateBasic

variable {E : Type*} [AddCommGroup E] [PartialOrder E] [Module ℝ E]

/-- A positive linear functional `φ : E →ₚ[ℝ] ℝ` is a `T`-invariant state with respect to `u` if
`φ u = 1` and `φ.comp T = φ`. -/
def IsInvariantState (T : E →ₚ[ℝ] E) (u : E) (φ : E →ₚ[ℝ] ℝ) : Prop := φ u = 1 ∧ φ.comp T = φ

/-- Definitional characterization of `PositiveLinearMap.IsInvariantState`. -/
lemma isInvariantState_def (T : E →ₚ[ℝ] E) (u : E) (φ : E →ₚ[ℝ] ℝ) :
    IsInvariantState T u φ ↔ φ u = 1 ∧ φ.comp T = φ := by rfl

/-- Characterization of `PositiveLinearMap.IsInvariantState` by normalization `φ u = 1` and
invariance `φ.comp T = φ`. -/
@[simp, grind =]
lemma isInvariantState_iff {T : E →ₚ[ℝ] E} {u : E} {φ : E →ₚ[ℝ] ℝ} :
    IsInvariantState T u φ ↔ φ u = 1 ∧ φ.comp T = φ := by rfl

/-- A `T`-invariant state `φ` sends the distinguished element `u` to `1`. -/
lemma IsInvariantState.map_unit {T : E →ₚ[ℝ] E} {u : E} {φ : E →ₚ[ℝ] ℝ}
    (hφ : IsInvariantState T u φ) : φ u = 1 := hφ.1

/-- A `T`-invariant state `φ` satisfies `φ.comp T = φ`. -/
lemma IsInvariantState.comp_eq {T : E →ₚ[ℝ] E} {u : E} {φ : E →ₚ[ℝ] ℝ}
    (hφ : IsInvariantState T u φ) : φ.comp T = φ := hφ.2

/-- A `T`-invariant state `φ` satisfies `φ (T x) = φ x` for every `x : E`. -/
lemma IsInvariantState.map_apply {T : E →ₚ[ℝ] E} {u : E} {φ : E →ₚ[ℝ] ℝ}
    (hφ : IsInvariantState T u φ) (x : E) : φ (T x) = φ x := by
  simpa using DFunLike.congr_fun hφ.comp_eq x

/-- Every `T`-invariant state annihilates coboundaries `T g - g`. -/
lemma IsInvariantState.map_sub_self {T : E →ₚ[ℝ] E} {u : E} {φ : E →ₚ[ℝ] ℝ}
    (hφ : IsInvariantState T u φ) (g : E) : φ (T g - g) = 0 := by
  rw [map_sub, hφ.map_apply, sub_self]

/-- If `f + T g - g ≤ c • u`, then `φ f ≤ c` for any `T`-invariant state `φ`. -/
lemma IsInvariantState.le_of_add_map_sub_le {T : E →ₚ[ℝ] E} {u : E} {φ : E →ₚ[ℝ] ℝ}
    (hφ : IsInvariantState T u φ) {f g : E} {c : ℝ} (h : f + T g - g ≤ c • u) : φ f ≤ c := by
  simpa [add_sub_assoc, map_add, hφ.map_sub_self, map_smul, hφ.map_unit] using
    OrderHomClass.mono φ h

/-- If `c • u ≤ f + T g - g`, then `c ≤ φ f` for any `T`-invariant state `φ`. -/
lemma IsInvariantState.ge_of_le_add_map_sub {T : E →ₚ[ℝ] E} {u : E} {φ : E →ₚ[ℝ] ℝ}
    (hφ : IsInvariantState T u φ) {f g : E} {c : ℝ} (h : c • u ≤ f + T g - g) : c ≤ φ f := by
  simpa [add_sub_assoc, map_add, hφ.map_sub_self, map_smul, hφ.map_unit] using
    OrderHomClass.mono φ h

/-- For an order unit `u`, any `T`-invariant state `φ` satisfies `φ f ≤ orderUnitSup u f`. -/
lemma IsInvariantState.le_orderUnitSup {T : E →ₚ[ℝ] E} {u : E} {φ : E →ₚ[ℝ] ℝ}
    (hφ : IsInvariantState T u φ) (hu : IsOrderUnit u) (f : E) : φ f ≤ orderUnitSup u f :=
  le_csInf (nonempty_upperBounds_orderUnit hu f) fun _ hc ↦
    hφ.le_of_add_map_sub_le (g := 0) (by simpa using hc)

/-- In an ordered additive group with order unit `u`, any `T`-invariant state satisfies
`orderUnitInf u f ≤ φ f`. -/
lemma IsInvariantState.orderUnitInf_le [IsOrderedAddMonoid E] {T : E →ₚ[ℝ] E} {u : E}
    {φ : E →ₚ[ℝ] ℝ} (hφ : IsInvariantState T u φ) (hu : IsOrderUnit u) (f : E) :
    orderUnitInf u f ≤ φ f := by
  have hneg := hφ.le_orderUnitSup hu (-f)
  rw [orderUnitInf_eq_neg_orderUnitSup_neg]; rw [map_neg] at hneg; linarith

/-- Cohomological upper ergodic envelope `inf {c : ℝ | ∃ g, f + T g - g ≤ c • u}`. -/
noncomputable def ergodicUpperEnvelope (T : E →ₚ[ℝ] E) (u f : E) : ℝ :=
  sInf {c : ℝ | ∃ g : E, f + T g - g ≤ c • u}

/-- Cohomological lower ergodic envelope `sup {c : ℝ | ∃ g, c • u ≤ f + T g - g}`. -/
noncomputable def ergodicLowerEnvelope (T : E →ₚ[ℝ] E) (u f : E) : ℝ :=
  sSup {c : ℝ | ∃ g : E, c • u ≤ f + T g - g}

/-- Definitional unfolding of `PositiveLinearMap.ergodicUpperEnvelope`. -/
lemma ergodicUpperEnvelope_def (T : E →ₚ[ℝ] E) (u f : E) :
    ergodicUpperEnvelope T u f = sInf {c : ℝ | ∃ g : E, f + T g - g ≤ c • u} := by rfl

/-- Definitional unfolding of `PositiveLinearMap.ergodicLowerEnvelope`. -/
lemma ergodicLowerEnvelope_def (T : E →ₚ[ℝ] E) (u f : E) :
    ergodicLowerEnvelope T u f = sSup {c : ℝ | ∃ g : E, c • u ≤ f + T g - g} := by rfl

private lemma iterate_map_unit {T : E →ₚ[ℝ] E} {u : E} (hTu : T u = u) (n : ℕ) :
    (T^[n]) u = u := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, hTu]

private lemma iterate_mono (T : E →ₚ[ℝ] E) (n : ℕ) : Monotone (T^[n]) :=
  (OrderHomClass.mono T).iterate n

private lemma iterate_map_smul (T : E →ₚ[ℝ] E) (n : ℕ) (c : ℝ) (x : E) :
    (T^[n]) (c • x) = c • (T^[n]) x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_smul]

private lemma iterate_map_sub (T : E →ₚ[ℝ] E) (n : ℕ) (x y : E) :
    (T^[n]) (x - y) = (T^[n]) x - (T^[n]) y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sub]

/-- For an order unit `u`, `{c : ℝ | ∃ g, f + T g - g ≤ c • u}` is nonempty. -/
theorem nonempty_subsolutions {T : E →ₚ[ℝ] E} {u : E} (hu : IsOrderUnit u) (f : E) :
    {c : ℝ | ∃ g : E, f + T g - g ≤ c • u}.Nonempty :=
  let ⟨r, hr⟩ := hu f; ⟨r, 0, by simpa using hr.2⟩

/-- Coboundary invariance of `ergodicUpperEnvelope T u`. -/
theorem ergodicUpperEnvelope_add_coboundary {T : E →ₚ[ℝ] E} {u : E} (f g : E) :
    ergodicUpperEnvelope T u (f + T g - g) = ergodicUpperEnvelope T u f := by
  rw [ergodicUpperEnvelope_def, ergodicUpperEnvelope_def]
  refine congrArg sInf (Set.ext fun c ↦ ⟨?_, ?_⟩)
  · rintro ⟨h, hh⟩
    exact ⟨g + h, (show f + T (g + h) - (g + h) = (f + T g - g) + T h - h by
      rw [map_add]; abel).trans_le hh⟩
  · rintro ⟨h, hh⟩
    exact ⟨h - g, (show (f + T g - g) + T (h - g) - (h - g) = f + T h - h by
      rw [map_sub]; abel).trans_le hh⟩

/-- Every `T`-invariant state is bounded above by `ergodicUpperEnvelope T u`. -/
theorem IsInvariantState.apply_le_ergodicUpperEnvelope {T : E →ₚ[ℝ] E} {u : E} {φ : E →ₚ[ℝ] ℝ}
    (hφ : IsInvariantState T u φ) (hu : IsOrderUnit u) (f : E) :
    φ f ≤ ergodicUpperEnvelope T u f :=
  le_csInf (nonempty_subsolutions hu f) fun _ ⟨_, hg⟩ ↦ hφ.le_of_add_map_sub_le hg

end InvariantStateBasic

section EnvelopeNeg

variable {E : Type*} [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E] [Module ℝ E]

/-- Duality between the lower and upper cohomological ergodic envelopes under negation. -/
theorem ergodicLowerEnvelope_eq_neg_ergodicUpperEnvelope_neg (T : E →ₚ[ℝ] E) (u f : E) :
    ergodicLowerEnvelope T u f = -ergodicUpperEnvelope T u (-f) := by
  rw [ergodicLowerEnvelope_def, ergodicUpperEnvelope_def, Real.sInf_def, neg_neg]
  refine congrArg sSup (Set.ext fun c ↦ ⟨?_, ?_⟩) <;> rintro ⟨g, hg⟩ <;> refine ⟨-g, ?_⟩
  · have hneg : -(f + T g - g) ≤ (-c) • u := by rw [neg_smul]; exact neg_le_neg hg
    simpa [map_neg, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hneg
  · have hneg : c • u ≤ -(-f + T g - g) := by rw [neg_smul] at hg; exact le_neg.mp hg
    simpa [map_neg, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hneg

/-- Every `T`-invariant state is bounded below by `ergodicLowerEnvelope T u`. -/
theorem IsInvariantState.ergodicLowerEnvelope_le_apply {T : E →ₚ[ℝ] E} {u : E} {φ : E →ₚ[ℝ] ℝ}
    (hφ : IsInvariantState T u φ) (hu : IsOrderUnit u) (f : E) :
    ergodicLowerEnvelope T u f ≤ φ f := by
  have hneg := hφ.apply_le_ergodicUpperEnvelope hu (-f)
  rw [ergodicLowerEnvelope_eq_neg_ergodicUpperEnvelope_neg]; rw [map_neg] at hneg; linarith

end EnvelopeNeg

section EnvelopeDuality

variable {E : Type*} [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E]

/-- When `u` is an order unit fixed by `T` in a nontrivial ordered real module, the set of
cohomological subsolution constants `{c : ℝ | ∃ g, f + T g - g ≤ c • u}` is bounded below. -/
theorem bddBelow_subsolutions [Nontrivial E] {T : E →ₚ[ℝ] E} {u : E} (hu : IsOrderUnit u)
    (hTu : T u = u) (f : E) : BddBelow {c : ℝ | ∃ g : E, f + T g - g ≤ c • u} := by
  obtain ⟨r, -, hrf, -⟩ := hu.exists_abs_le f
  refine ⟨-r, fun c ⟨g, hg⟩ ↦ ?_⟩
  have hstep : (-r - c) • u ≤ g - T g := calc
    (-r - c) • u = -r • u - c • u := sub_smul (-r) c u
    _ ≤ f - (f + T g - g) := sub_le_sub hrf hg
    _ = g - T g := by abel
  obtain ⟨K, -, hKg_lo, hKg_hi⟩ := hu.exists_abs_le g
  have htelescope (n : ℕ) : (n : ℝ) • ((-r - c) • u) ≤ g - (T^[n]) g := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hTn := iterate_mono T n hstep
      rw [iterate_map_smul, iterate_map_unit hTu, iterate_map_sub,
        ← Function.iterate_succ_apply T n g] at hTn
      calc
        ((n + 1 : ℕ) : ℝ) • ((-r - c) • u)
            = (n : ℝ) • ((-r - c) • u) + (-r - c) • u := by push_cast; rw [add_smul, one_smul]
        _ ≤ (g - (T^[n]) g) + ((T^[n]) g - (T^[n + 1]) g) := add_le_add ih hTn
        _ = g - (T^[n + 1]) g := by abel
  by_contra! hlt
  have hdelta : 0 < -r - c := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * K) / (-r - c))
  have hTng : -K • u ≤ (T^[n]) g := by
    simpa [iterate_map_smul, iterate_map_unit hTu] using iterate_mono T n hKg_lo
  have hbound : g - (T^[n]) g ≤ (2 * K) • u := (sub_le_sub hKg_hi hTng).trans_eq
    (by rw [neg_smul, sub_neg_eq_add, ← add_smul, two_mul])
  have hcomb : ((n : ℝ) * (-r - c)) • u ≤ (2 * K) • u := by
    simpa [smul_smul] using (htelescope n).trans hbound
  linarith [hu.le_of_smul_le_smul hcomb, (div_lt_iff₀ hdelta).mp hn]

/-- For an order unit `u`, `{c : ℝ | ∃ g, c • u ≤ f + T g - g}` is nonempty. -/
theorem nonempty_supersolutions {T : E →ₚ[ℝ] E} {u : E} (hu : IsOrderUnit u) (f : E) :
    {c : ℝ | ∃ g : E, c • u ≤ f + T g - g}.Nonempty :=
  let ⟨r, hr⟩ := hu.exists_abs_le f; ⟨-r, 0, by simpa using hr.2.1⟩

/-- When `u` is an order unit fixed by `T` in a nontrivial ordered real module, the set of
cohomological supersolution constants `{c : ℝ | ∃ g, c • u ≤ f + T g - g}` is bounded above. -/
theorem bddAbove_supersolutions [Nontrivial E] {T : E →ₚ[ℝ] E} {u : E} (hu : IsOrderUnit u)
    (hTu : T u = u) (f : E) : BddAbove {c : ℝ | ∃ g : E, c • u ≤ f + T g - g} := by
  obtain ⟨B, hB⟩ := bddBelow_subsolutions (T := T) hu hTu (-f)
  refine ⟨-B, fun c ⟨g, hg⟩ ↦ ?_⟩
  have h1 : -(f + T g - g) ≤ (-c) • u := by rw [neg_smul]; exact neg_le_neg hg
  have hneg : -c ∈ {d : ℝ | ∃ h : E, -f + T h - h ≤ d • u} :=
    ⟨-g, by simpa [map_neg, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h1⟩
  linarith [hB hneg]

/-- Any cohomological upper bound `f + T g - g ≤ c • u` bounds `ergodicUpperEnvelope T u f`. -/
theorem ergodicUpperEnvelope_le_of_add_map_sub_le [Nontrivial E] {T : E →ₚ[ℝ] E} {u : E}
    (hu : IsOrderUnit u) (hTu : T u = u) {f g : E} {c : ℝ} (h : f + T g - g ≤ c • u) :
    ergodicUpperEnvelope T u f ≤ c :=
  csInf_le (bddBelow_subsolutions hu hTu f) ⟨g, h⟩

/-- Any cohomological lower bound `c • u ≤ f + T g - g` bounds `ergodicLowerEnvelope T u f` from
below. -/
theorem le_ergodicLowerEnvelope_of_le_add_map_sub [Nontrivial E] {T : E →ₚ[ℝ] E} {u : E}
    (hu : IsOrderUnit u) (hTu : T u = u) {f g : E} {c : ℝ} (h : c • u ≤ f + T g - g) :
    c ≤ ergodicLowerEnvelope T u f :=
  le_csSup (bddAbove_supersolutions hu hTu f) ⟨g, h⟩

/-- The upper cohomological ergodic envelope never exceeds `orderUnitSup u f`. -/
theorem ergodicUpperEnvelope_le_orderUnitSup [Nontrivial E] {T : E →ₚ[ℝ] E} {u : E}
    (hu : IsOrderUnit u) (hTu : T u = u) (f : E) :
    ergodicUpperEnvelope T u f ≤ orderUnitSup u f :=
  le_csInf (nonempty_upperBounds_orderUnit hu f) fun _ hc ↦
    ergodicUpperEnvelope_le_of_add_map_sub_le hu hTu (g := 0) (by simpa using hc)

/-- The lower cohomological ergodic envelope dominates `orderUnitInf u f`. -/
theorem orderUnitInf_le_ergodicLowerEnvelope [Nontrivial E] {T : E →ₚ[ℝ] E} {u : E}
    (hu : IsOrderUnit u) (hTu : T u = u) (f : E) :
    orderUnitInf u f ≤ ergodicLowerEnvelope T u f := by
  rw [orderUnitInf_eq_neg_orderUnitSup_neg, ergodicLowerEnvelope_eq_neg_ergodicUpperEnvelope_neg]
  exact neg_le_neg (ergodicUpperEnvelope_le_orderUnitSup hu hTu (-f))

/-- Variational representation of `ergodicUpperEnvelope T u f` as the infimum of
`orderUnitSup u (f + T g - g)` over all `g : E`. -/
theorem ergodicUpperEnvelope_eq_sInf_orderUnitSup [Nontrivial E] {T : E →ₚ[ℝ] E} {u : E}
    (hu : IsOrderUnit u) (hTu : T u = u) (f : E) :
    ergodicUpperEnvelope T u f =
      sInf ((fun g : E ↦ orderUnitSup u (f + T g - g)) '' Set.univ) := by
  have hne : ((fun g : E ↦ orderUnitSup u (f + T g - g)) '' Set.univ).Nonempty :=
    ⟨orderUnitSup u (f + T 0 - 0), 0, trivial, rfl⟩
  have hle (g : E) : ergodicUpperEnvelope T u f ≤ orderUnitSup u (f + T g - g) :=
    le_csInf (nonempty_upperBounds_orderUnit hu (f + T g - g)) fun _ hc ↦
      ergodicUpperEnvelope_le_of_add_map_sub_le hu hTu hc
  have hbdd : BddBelow ((fun g : E ↦ orderUnitSup u (f + T g - g)) '' Set.univ) :=
    ⟨ergodicUpperEnvelope T u f, by rintro _ ⟨g, -, rfl⟩; exact hle g⟩
  refine le_antisymm (le_csInf hne ?_) (le_csInf (nonempty_subsolutions hu f) ?_)
  · rintro _ ⟨g, -, rfl⟩; exact hle g
  · rintro c ⟨g, hg⟩; exact (csInf_le hbdd ⟨g, trivial, rfl⟩).trans (orderUnitSup_le_of_le hu hg)

/-- Variational representation of `ergodicLowerEnvelope T u f` as the supremum of
`orderUnitInf u (f + T g - g)` over all `g : E`. -/
theorem ergodicLowerEnvelope_eq_sSup_orderUnitInf [Nontrivial E] {T : E →ₚ[ℝ] E} {u : E}
    (hu : IsOrderUnit u) (hTu : T u = u) (f : E) :
    ergodicLowerEnvelope T u f =
      sSup ((fun g : E ↦ orderUnitInf u (f + T g - g)) '' Set.univ) := by
  rw [ergodicLowerEnvelope_eq_neg_ergodicUpperEnvelope_neg,
    ergodicUpperEnvelope_eq_sInf_orderUnitSup hu hTu (-f), Real.sInf_def, neg_neg]
  congr 1; ext c
  simp only [Set.mem_neg, Set.mem_image, Set.mem_univ, true_and]
  refine ⟨?_, ?_⟩
  · rintro ⟨g, hg⟩
    refine ⟨-g, ?_⟩
    rw [orderUnitInf_eq_neg_orderUnitSup_neg, show -(f + T (-g) - (-g)) = -f + T g - g by
      simp [map_neg, sub_eq_add_neg, add_comm, add_left_comm], hg, neg_neg]
  · rintro ⟨g, rfl⟩
    refine ⟨-g, ?_⟩
    rw [orderUnitInf_eq_neg_orderUnitSup_neg, neg_neg, show -f + T (-g) - (-g) = -(f + T g - g) by
      simp [map_neg, sub_eq_add_neg, add_comm, add_left_comm]]

/-- Monotonicity of `ergodicUpperEnvelope T u`. -/
theorem ergodicUpperEnvelope_mono [Nontrivial E] {T : E →ₚ[ℝ] E} {u : E}
    (hu : IsOrderUnit u) (hTu : T u = u) {f₁ f₂ : E} (hf : f₁ ≤ f₂) :
    ergodicUpperEnvelope T u f₁ ≤ ergodicUpperEnvelope T u f₂ :=
  le_csInf (nonempty_subsolutions hu f₂) fun _ ⟨g, hg⟩ ↦
    ergodicUpperEnvelope_le_of_add_map_sub_le hu hTu (g := g)
      ((by gcongr : f₁ + T g - g ≤ f₂ + T g - g).trans hg)

/-- Subadditivity of `ergodicUpperEnvelope T u`. -/
theorem ergodicUpperEnvelope_add_le [Nontrivial E] {T : E →ₚ[ℝ] E} {u : E}
    (hu : IsOrderUnit u) (hTu : T u = u) (f₁ f₂ : E) :
    ergodicUpperEnvelope T u (f₁ + f₂) ≤
      ergodicUpperEnvelope T u f₁ + ergodicUpperEnvelope T u f₂ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨c₁, ⟨g₁, hg₁⟩, hlt₁⟩ := Real.lt_sInf_add_pos (nonempty_subsolutions hu f₁) hε2
  obtain ⟨c₂, ⟨g₂, hg₂⟩, hlt₂⟩ := Real.lt_sInf_add_pos (nonempty_subsolutions hu f₂) hε2
  have hsum : (f₁ + f₂) + T (g₁ + g₂) - (g₁ + g₂) ≤ (c₁ + c₂) • u := by
    calc
      (f₁ + f₂) + T (g₁ + g₂) - (g₁ + g₂)
          = (f₁ + T g₁ - g₁) + (f₂ + T g₂ - g₂) := by rw [map_add]; abel
      _ ≤ c₁ • u + c₂ • u := add_le_add hg₁ hg₂
      _ = (c₁ + c₂) • u := (add_smul c₁ c₂ u).symm
  have hle := ergodicUpperEnvelope_le_of_add_map_sub_le hu hTu hsum
  rw [← ergodicUpperEnvelope_def] at hlt₁ hlt₂
  linarith

/-- Positive homogeneity of `ergodicUpperEnvelope T u`. -/
theorem ergodicUpperEnvelope_smul_of_pos [Nontrivial E] {T : E →ₚ[ℝ] E} {u : E}
    (hu : IsOrderUnit u) (hTu : T u = u) {c : ℝ} (hc : 0 < c) (f : E) :
    ergodicUpperEnvelope T u (c • f) = c * ergodicUpperEnvelope T u f := by
  have hscale {a : ℝ} (ha : 0 < a) (x : E) :
      ergodicUpperEnvelope T u (a • x) ≤ a * ergodicUpperEnvelope T u x := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨d, ⟨g, hg⟩, hlt⟩ :=
      Real.lt_sInf_add_pos (nonempty_subsolutions hu x) (div_pos hε ha)
    have hax : a • x + T (a • g) - a • g ≤ (a * d) • u := calc
      a • x + T (a • g) - a • g = a • (x + T g - g) := by rw [map_smul, smul_sub, smul_add]
      _ ≤ a • (d • u) := smul_le_smul_of_nonneg_left hg ha.le
      _ = (a * d) • u := smul_smul a d u
    have hle := ergodicUpperEnvelope_le_of_add_map_sub_le hu hTu hax
    have hmul : a * d < a * ergodicUpperEnvelope T u x + ε := calc
      a * d < a * (ergodicUpperEnvelope T u x + ε / a) :=
        mul_lt_mul_of_pos_left (by simpa [ergodicUpperEnvelope_def] using hlt) ha
      _ = a * ergodicUpperEnvelope T u x + ε := by rw [mul_add, mul_div_cancel₀ _ ha.ne']
    linarith
  refine le_antisymm (hscale hc f) ((le_inv_mul_iff₀ hc).mp ?_)
  simpa [inv_smul_smul₀ hc.ne'] using hscale (inv_pos.mpr hc) (c • f)

/-- The upper cohomological ergodic envelope vanishes at `0`. -/
theorem ergodicUpperEnvelope_zero [Nontrivial E] {T : E →ₚ[ℝ] E} {u : E}
    (hu : IsOrderUnit u) (hTu : T u = u) : ergodicUpperEnvelope T u 0 = 0 := by
  have h := ergodicUpperEnvelope_smul_of_pos hu hTu (c := 2) (by norm_num) 0
  rw [smul_zero] at h; linarith

/-- Nonnegative homogeneity of `ergodicUpperEnvelope T u`. -/
theorem ergodicUpperEnvelope_smul_of_nonneg [Nontrivial E] {T : E →ₚ[ℝ] E} {u : E}
    (hu : IsOrderUnit u) (hTu : T u = u) {c : ℝ} (hc : 0 ≤ c) (f : E) :
    ergodicUpperEnvelope T u (c • f) = c * ergodicUpperEnvelope T u f := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp [ergodicUpperEnvelope_zero hu hTu]
  · exact ergodicUpperEnvelope_smul_of_pos hu hTu hcpos f

/-- Exact value of `ergodicUpperEnvelope T u` on scalar multiples of the order unit `u`. -/
theorem ergodicUpperEnvelope_smul_unit [Nontrivial E] {T : E →ₚ[ℝ] E} {u : E}
    (hu : IsOrderUnit u) (hTu : T u = u) (c : ℝ) : ergodicUpperEnvelope T u (c • u) = c := by
  refine le_antisymm ((ergodicUpperEnvelope_le_orderUnitSup hu hTu (c • u)).trans_eq
    (orderUnitSup_smul_self hu c)) (le_csInf (nonempty_subsolutions hu (c • u)) ?_)
  rintro d ⟨g, hg⟩
  have h0 : 0 + T g - g ≤ (d - c) • u := by
    rw [sub_smul]
    exact (show 0 + T g - g = (c • u + T g - g) - c • u by abel).trans_le
      (sub_le_sub_right hg (c • u))
  have hle := ergodicUpperEnvelope_le_of_add_map_sub_le hu hTu h0
  rw [ergodicUpperEnvelope_zero hu hTu] at hle; linarith

/-- Translation equivariance of `ergodicUpperEnvelope T u` along scalar multiples of `u`. -/
theorem ergodicUpperEnvelope_add_smul_unit [Nontrivial E] {T : E →ₚ[ℝ] E} {u : E}
    (hu : IsOrderUnit u) (hTu : T u = u) (f : E) (c : ℝ) :
    ergodicUpperEnvelope T u (f + c • u) = ergodicUpperEnvelope T u f + c := by
  refine le_antisymm ((ergodicUpperEnvelope_add_le hu hTu f (c • u)).trans_eq
    (by rw [ergodicUpperEnvelope_smul_unit hu hTu])) ?_
  have h := ergodicUpperEnvelope_add_le hu hTu (f + c • u) (-c • u)
  rw [neg_smul, add_neg_cancel_right, ← neg_smul, ergodicUpperEnvelope_smul_unit hu hTu] at h
  linarith

/-- **Hahn–Banach cohomological ergodic duality (upper envelope attainment)**: for every observable
`f : E`, there exists a `T`-invariant state `φ : E →ₚ[ℝ] ℝ` attaining `ergodicUpperEnvelope T u f`
at `f`. -/
theorem exists_isInvariantState_apply_eq_ergodicUpperEnvelope [Nontrivial E]
    {T : E →ₚ[ℝ] E} {u : E} (hu : IsOrderUnit u) (hTu : T u = u) (f : E) :
    ∃ φ : E →ₚ[ℝ] ℝ, IsInvariantState T u φ ∧ φ f = ergodicUpperEnvelope T u f := by
  have hzero (c : ℝ) (hcf : c • f = 0) : (RingHom.id ℝ c) • ergodicUpperEnvelope T u f = 0 := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · simp [show f = 0 by simpa [hc] using smul_eq_zero.mp hcf, ergodicUpperEnvelope_zero hu hTu]
  let p : E →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton' f (ergodicUpperEnvelope T u f) hzero
  have hneg_le (x : E) : -ergodicUpperEnvelope T u x ≤ ergodicUpperEnvelope T u (-x) := by
    have h0 := ergodicUpperEnvelope_add_le hu hTu x (-x)
    rw [add_neg_cancel, ergodicUpperEnvelope_zero hu hTu] at h0; linarith
  have hp_le : ∀ z : p.domain, p z ≤ ergodicUpperEnvelope T u z := by
    rintro ⟨z, hz⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have hpz : p ⟨r • f, hz⟩ = r * ergodicUpperEnvelope T u f := by
      simpa [p, smul_eq_mul] using
        LinearPMap.mkSpanSingleton'_apply f (ergodicUpperEnvelope T u f) hzero r hz
    rw [hpz]
    rcases le_or_gt 0 r with hr | hr
    · exact (ergodicUpperEnvelope_smul_of_nonneg hu hTu hr f).symm.le
    · have hpos : 0 < -r := neg_pos.mpr hr
      have h1 : (-r) * (-ergodicUpperEnvelope T u f) ≤ (-r) * ergodicUpperEnvelope T u (-f) :=
        mul_le_mul_of_nonneg_left (hneg_le f) hpos.le
      have h2 : (-r) * ergodicUpperEnvelope T u (-f) = ergodicUpperEnvelope T u (r • f) := by
        rw [← ergodicUpperEnvelope_smul_of_pos hu hTu hpos (-f), smul_neg, neg_smul, neg_neg]
      linarith
  obtain ⟨g, hgp, hgN⟩ := exists_extension_of_le_sublinear p (ergodicUpperEnvelope T u)
    (fun c hc x ↦ ergodicUpperEnvelope_smul_of_pos hu hTu hc x)
    (ergodicUpperEnvelope_add_le hu hTu) hp_le
  have hg_pos (x : E) (hx : 0 ≤ x) : 0 ≤ g x := by
    have hnx : -x ≤ (0 : ℝ) • u := by simpa using neg_nonpos.mpr hx
    have hle : g (-x) ≤ 0 := (hgN (-x)).trans <|
      (ergodicUpperEnvelope_le_orderUnitSup hu hTu (-x)).trans (orderUnitSup_le_of_le hu hnx)
    rw [map_neg] at hle; linarith
  let φ : E →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ g hg_pos
  have hφ_le : ∀ x : E, φ x ≤ ergodicUpperEnvelope T u x := hgN
  have hφu : φ u = 1 := by
    have h1 := hφ_le ((1 : ℝ) • u)
    rw [ergodicUpperEnvelope_smul_unit hu hTu 1, one_smul] at h1
    have h2 := hφ_le ((-1 : ℝ) • u)
    rw [ergodicUpperEnvelope_smul_unit hu hTu (-1), neg_one_smul, map_neg] at h2
    linarith
  have hφT : φ.comp T = φ := by
    ext x; change φ (T x) = φ x
    have hcob (y : E) : φ (T y - y) ≤ 0 := by
      have h := hφ_le (0 + T y - y)
      rwa [ergodicUpperEnvelope_add_coboundary, ergodicUpperEnvelope_zero hu hTu, zero_add] at h
    have hle1 : φ (T x) - φ x ≤ 0 := by simpa [map_sub] using hcob x
    have hle2 : φ x - φ (T x) ≤ 0 := by
      simpa [map_sub, map_neg, sub_eq_add_neg, add_comm] using hcob (-x)
    linarith
  have hf_mem : f ∈ p.domain := Submodule.mem_span_singleton_self f
  refine ⟨φ, ⟨hφu, hφT⟩, (hgp ⟨f, hf_mem⟩).trans
    (LinearPMap.mkSpanSingleton'_apply_self f (ergodicUpperEnvelope T u f) hzero hf_mem)⟩

/-- **Hahn–Banach cohomological ergodic duality (lower envelope attainment)**: for every observable
`f : E`, there exists a `T`-invariant state `φ : E →ₚ[ℝ] ℝ` attaining `ergodicLowerEnvelope T u f`
at `f`. -/
theorem exists_isInvariantState_apply_eq_ergodicLowerEnvelope [Nontrivial E]
    {T : E →ₚ[ℝ] E} {u : E} (hu : IsOrderUnit u) (hTu : T u = u) (f : E) :
    ∃ φ : E →ₚ[ℝ] ℝ, IsInvariantState T u φ ∧ φ f = ergodicLowerEnvelope T u f := by
  obtain ⟨φ, hφ, hφf⟩ := exists_isInvariantState_apply_eq_ergodicUpperEnvelope hu hTu (-f)
  refine ⟨φ, hφ, ?_⟩
  rw [ergodicLowerEnvelope_eq_neg_ergodicUpperEnvelope_neg, ← hφf, map_neg, neg_neg]

/-- Existence of a `T`-invariant state whenever `T` fixes an order unit `u` in a nontrivial ordered
real module. -/
theorem exists_isInvariantState [Nontrivial E] {T : E →ₚ[ℝ] E} {u : E}
    (hu : IsOrderUnit u) (hTu : T u = u) : ∃ φ : E →ₚ[ℝ] ℝ, IsInvariantState T u φ := by
  obtain ⟨φ, hφ, -⟩ := exists_isInvariantState_apply_eq_ergodicUpperEnvelope hu hTu 0
  exact ⟨φ, hφ⟩

/-- Dual variational formula identifying `ergodicUpperEnvelope T u f` with the supremum of `φ f`
over all `T`-invariant states `φ`. -/
theorem sSup_isInvariantState_eq_ergodicUpperEnvelope [Nontrivial E] {T : E →ₚ[ℝ] E} {u : E}
    (hu : IsOrderUnit u) (hTu : T u = u) (f : E) :
    sSup {r : ℝ | ∃ φ : E →ₚ[ℝ] ℝ, IsInvariantState T u φ ∧ r = φ f} =
      ergodicUpperEnvelope T u f := by
  obtain ⟨φ₀, hφ₀, hφ₀f⟩ := exists_isInvariantState_apply_eq_ergodicUpperEnvelope hu hTu f
  refine IsLUB.sSup_eq ⟨?_, fun b hb ↦ hφ₀f ▸ hb ⟨φ₀, hφ₀, rfl⟩⟩
  rintro _ ⟨φ, hφ, rfl⟩; exact hφ.apply_le_ergodicUpperEnvelope hu f

/-- Dual variational formula identifying `ergodicLowerEnvelope T u f` with the infimum of `φ f`
over all `T`-invariant states `φ`. -/
theorem sInf_isInvariantState_eq_ergodicLowerEnvelope [Nontrivial E] {T : E →ₚ[ℝ] E} {u : E}
    (hu : IsOrderUnit u) (hTu : T u = u) (f : E) :
    sInf {r : ℝ | ∃ φ : E →ₚ[ℝ] ℝ, IsInvariantState T u φ ∧ r = φ f} =
      ergodicLowerEnvelope T u f := by
  obtain ⟨φ₀, hφ₀, hφ₀f⟩ := exists_isInvariantState_apply_eq_ergodicLowerEnvelope hu hTu f
  refine IsGLB.sInf_eq ⟨?_, fun b hb ↦ hφ₀f ▸ hb ⟨φ₀, hφ₀, rfl⟩⟩
  rintro _ ⟨φ, hφ, rfl⟩; exact hφ.ergodicLowerEnvelope_le_apply hu f

/-- The lower cohomological ergodic envelope never exceeds the upper cohomological ergodic
envelope. -/
theorem ergodicLowerEnvelope_le_ergodicUpperEnvelope [Nontrivial E] {T : E →ₚ[ℝ] E} {u : E}
    (hu : IsOrderUnit u) (hTu : T u = u) (f : E) :
    ergodicLowerEnvelope T u f ≤ ergodicUpperEnvelope T u f := by
  obtain ⟨φ, hφ⟩ := exists_isInvariantState hu hTu
  exact (hφ.ergodicLowerEnvelope_le_apply hu f).trans (hφ.apply_le_ergodicUpperEnvelope hu f)

/-- Unique-ergodic-average criterion: every `T`-invariant state assigns the same value `c` to `f`
if and only if the lower and upper cohomological ergodic envelopes of `f` both equal `c`. -/
theorem forall_isInvariantState_apply_eq_iff [Nontrivial E] {T : E →ₚ[ℝ] E} {u : E}
    (hu : IsOrderUnit u) (hTu : T u = u) (f : E) (c : ℝ) :
    (∀ φ : E →ₚ[ℝ] ℝ, IsInvariantState T u φ → φ f = c) ↔
      ergodicLowerEnvelope T u f = c ∧ ergodicUpperEnvelope T u f = c := by
  constructor
  · intro h
    obtain ⟨φ₁, hφ₁, hφ₁f⟩ := exists_isInvariantState_apply_eq_ergodicLowerEnvelope hu hTu f
    obtain ⟨φ₂, hφ₂, hφ₂f⟩ := exists_isInvariantState_apply_eq_ergodicUpperEnvelope hu hTu f
    exact ⟨hφ₁f.symm.trans (h φ₁ hφ₁), hφ₂f.symm.trans (h φ₂ hφ₂)⟩
  · rintro ⟨hlo, hhi⟩ φ hφ
    have h₁ : c ≤ φ f := hlo ▸ hφ.ergodicLowerEnvelope_le_apply hu f
    have h₂ : φ f ≤ c := hhi ▸ hφ.apply_le_ergodicUpperEnvelope hu f
    exact le_antisymm h₂ h₁

end EnvelopeDuality

end PositiveLinearMap

namespace ContinuousMap

/-- Krylov–Bogoliubov invariant-state existence for `ContinuousMap.koopman τ` on a nonempty
compact space `X`. -/
theorem exists_isInvariantState_koopman {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] (τ : C(X, X)) :
    ∃ φ : C(X, ℝ) →ₚ[ℝ] ℝ, PositiveLinearMap.IsInvariantState (koopman τ) 1 φ :=
  PositiveLinearMap.exists_isInvariantState isOrderUnit_one (koopman_one τ)

end ContinuousMap

/-! ### Non-vacuity and non-tautology witnesses on `ℝ` and `ℝ × ℝ` -/

/-- `1 : ℝ` is an order unit in `ℝ`. -/
theorem isOrderUnit_one_real : IsOrderUnit (1 : ℝ) :=
  fun x ↦ ⟨max x 0, le_max_right x 0, by simp⟩

/-- `0 : ℝ` is not an order unit in `ℝ`. -/
theorem not_isOrderUnit_zero_real : ¬ IsOrderUnit (0 : ℝ) :=
  fun h ↦ h.ne_zero rfl

/-- `(1, 1) : ℝ × ℝ` is an order unit in the product ordered vector space `ℝ × ℝ`. -/
theorem isOrderUnit_one_prod_real : IsOrderUnit ((1, 1) : ℝ × ℝ) := by
  rintro ⟨x, y⟩
  exact ⟨max (max x y) 0, le_max_right _ 0, by simp, by simp⟩

/-- `(1, 0) : ℝ × ℝ` is not an order unit in `ℝ × ℝ` despite being nonzero and nonnegative. -/
theorem not_isOrderUnit_fst_prod_real : ¬ IsOrderUnit ((1, 0) : ℝ × ℝ) := by
  intro h
  obtain ⟨r, -, hr⟩ := h (0, 1)
  have h2 : (1 : ℝ) ≤ 0 := by simpa using hr.2
  linarith

namespace PositiveLinearMap

/-- First-coordinate projection `(x, y) ↦ x` as a positive linear functional on `ℝ × ℝ`. -/
def fstPositiveLinearMap : (ℝ × ℝ) →ₚ[ℝ] ℝ where
  toLinearMap := LinearMap.fst ℝ ℝ ℝ
  monotone' _ _ h := h.1

/-- Second-coordinate projection `(x, y) ↦ y` as a positive linear functional on `ℝ × ℝ`. -/
def sndPositiveLinearMap : (ℝ × ℝ) →ₚ[ℝ] ℝ where
  toLinearMap := LinearMap.snd ℝ ℝ ℝ
  monotone' _ _ h := h.2

/-- Coordinate-swap operator `(x, y) ↦ (y, x)` as a positive linear endomorphism of `ℝ × ℝ`. -/
def swapPositiveLinearMap : (ℝ × ℝ) →ₚ[ℝ] (ℝ × ℝ) where
  toLinearMap := (LinearMap.snd ℝ ℝ ℝ).prod (LinearMap.fst ℝ ℝ ℝ)
  monotone' _ _ h := ⟨h.2, h.1⟩

/-- Symmetric coordinate average `(x, y) ↦ (x + y) / 2` as a positive linear functional on
`ℝ × ℝ`. -/
noncomputable def avgPositiveLinearMap : (ℝ × ℝ) →ₚ[ℝ] ℝ where
  toLinearMap := (2⁻¹ : ℝ) • (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ)
  monotone' a b h := by
    change (2⁻¹ : ℝ) * (a.1 + a.2) ≤ (2⁻¹ : ℝ) * (b.1 + b.2)
    linarith [h.1, h.2]

/-- Underlying linear map of `PositiveLinearMap.fstPositiveLinearMap`. -/
lemma fstPositiveLinearMap_def : fstPositiveLinearMap.toLinearMap = LinearMap.fst ℝ ℝ ℝ := by rfl

/-- Underlying linear map of `PositiveLinearMap.sndPositiveLinearMap`. -/
lemma sndPositiveLinearMap_def : sndPositiveLinearMap.toLinearMap = LinearMap.snd ℝ ℝ ℝ := by rfl

/-- Underlying linear map of `PositiveLinearMap.swapPositiveLinearMap`. -/
lemma swapPositiveLinearMap_def :
    swapPositiveLinearMap.toLinearMap = (LinearMap.snd ℝ ℝ ℝ).prod (LinearMap.fst ℝ ℝ ℝ) := by rfl

/-- Underlying linear map of `PositiveLinearMap.avgPositiveLinearMap`. -/
lemma avgPositiveLinearMap_def :
    avgPositiveLinearMap.toLinearMap =
      (2⁻¹ : ℝ) • (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ) := by rfl

/-- Evaluation of `PositiveLinearMap.fstPositiveLinearMap` on `p : ℝ × ℝ`. -/
@[simp, grind =]
lemma fstPositiveLinearMap_apply (p : ℝ × ℝ) : fstPositiveLinearMap p = p.1 := by rfl

/-- Evaluation of `PositiveLinearMap.sndPositiveLinearMap` on `p : ℝ × ℝ`. -/
@[simp, grind =]
lemma sndPositiveLinearMap_apply (p : ℝ × ℝ) : sndPositiveLinearMap p = p.2 := by rfl

/-- Evaluation of `PositiveLinearMap.swapPositiveLinearMap` on `p : ℝ × ℝ`. -/
@[simp, grind =]
lemma swapPositiveLinearMap_apply (p : ℝ × ℝ) : swapPositiveLinearMap p = (p.2, p.1) := by rfl

/-- Evaluation of `PositiveLinearMap.avgPositiveLinearMap` on `p : ℝ × ℝ`. -/
@[simp, grind =]
lemma avgPositiveLinearMap_apply (p : ℝ × ℝ) :
    avgPositiveLinearMap p = (2⁻¹ : ℝ) * (p.1 + p.2) := by rfl

/-- Under `PositiveLinearMap.id ℝ (ℝ × ℝ)` with order unit `(1, 1)`, the lower ergodic envelope of
`(1, 0)` equals `0`. -/
theorem ergodicLowerEnvelope_id_prod_fst :
    ergodicLowerEnvelope (.id ℝ (ℝ × ℝ)) (1, 1) (1, 0) = 0 := by
  have hsnd : IsInvariantState (.id ℝ (ℝ × ℝ)) (1, 1) sndPositiveLinearMap := ⟨rfl, rfl⟩
  refine le_antisymm ?_ ?_
  · simpa using hsnd.ergodicLowerEnvelope_le_apply isOrderUnit_one_prod_real (1, 0)
  · exact le_ergodicLowerEnvelope_of_le_add_map_sub isOrderUnit_one_prod_real rfl (g := 0)
      ⟨by norm_num, by norm_num⟩

/-- Under `PositiveLinearMap.id ℝ (ℝ × ℝ)` with order unit `(1, 1)`, the upper ergodic envelope of
`(1, 0)` equals `1`, witnessing a strict gap `0 < 1` between the lower and upper envelopes. -/
theorem ergodicUpperEnvelope_id_prod_fst :
    ergodicUpperEnvelope (.id ℝ (ℝ × ℝ)) (1, 1) (1, 0) = 1 := by
  have hfst : IsInvariantState (.id ℝ (ℝ × ℝ)) (1, 1) fstPositiveLinearMap := ⟨rfl, rfl⟩
  refine le_antisymm ?_ ?_
  · exact ergodicUpperEnvelope_le_of_add_map_sub_le isOrderUnit_one_prod_real rfl (g := 0)
      ⟨by norm_num, by norm_num⟩
  · simpa using hfst.apply_le_ergodicUpperEnvelope isOrderUnit_one_prod_real (1, 0)

/-- Strict gap between `ergodicLowerEnvelope` and `ergodicUpperEnvelope` on `ℝ × ℝ` for the
identity operator. -/
theorem ergodicLowerEnvelope_lt_ergodicUpperEnvelope_id_prod_fst :
    ergodicLowerEnvelope (.id ℝ (ℝ × ℝ)) (1, 1) (1, 0) <
      ergodicUpperEnvelope (.id ℝ (ℝ × ℝ)) (1, 1) (1, 0) := by
  rw [ergodicLowerEnvelope_id_prod_fst, ergodicUpperEnvelope_id_prod_fst]
  norm_num

/-- `fstPositiveLinearMap` is normalized at `(1, 1)` yet is not invariant under
`swapPositiveLinearMap`. -/
theorem not_isInvariantState_swap_fst :
    fstPositiveLinearMap (1, 1) = 1 ∧
      ¬ IsInvariantState swapPositiveLinearMap (1, 1) fstPositiveLinearMap := by
  refine ⟨rfl, fun h ↦ ?_⟩
  have h01 := h.map_apply (1, 0)
  norm_num at h01

/-- `avgPositiveLinearMap` is an invariant state for `swapPositiveLinearMap` with respect to
`(1, 1)`. -/
theorem isInvariantState_swap_avg :
    IsInvariantState swapPositiveLinearMap (1, 1) avgPositiveLinearMap := by
  refine ⟨by norm_num [avgPositiveLinearMap_apply], ?_⟩
  ext ⟨x, y⟩
  simp [add_comm]

/-- Under `swapPositiveLinearMap`, both the lower and upper ergodic envelopes of `(1, 0)` collapse
to `1 / 2`. -/
theorem ergodicEnvelopes_swap_prod_fst :
    ergodicLowerEnvelope swapPositiveLinearMap (1, 1) (1, 0) = 1 / 2 ∧
      ergodicUpperEnvelope swapPositiveLinearMap (1, 1) (1, 0) = 1 / 2 := by
  have hswap_unit : swapPositiveLinearMap (1, 1) = (1, 1) := rfl
  have hcob : ((1, 0) : ℝ × ℝ) + swapPositiveLinearMap (0, -1 / 2) - (0, -1 / 2) =
      (1 / 2 : ℝ) • ((1, 1) : ℝ × ℝ) := by
    ext <;> simp <;> norm_num
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · have h := isInvariantState_swap_avg.ergodicLowerEnvelope_le_apply
      isOrderUnit_one_prod_real (1, 0)
    linarith [show avgPositiveLinearMap (1, 0) = 1 / 2 by norm_num [avgPositiveLinearMap_apply]]
  · exact le_ergodicLowerEnvelope_of_le_add_map_sub isOrderUnit_one_prod_real hswap_unit hcob.ge
  · exact ergodicUpperEnvelope_le_of_add_map_sub_le isOrderUnit_one_prod_real hswap_unit hcob.le
  · have h := isInvariantState_swap_avg.apply_le_ergodicUpperEnvelope
      isOrderUnit_one_prod_real (1, 0)
    linarith [show avgPositiveLinearMap (1, 0) = 1 / 2 by norm_num [avgPositiveLinearMap_apply]]

end PositiveLinearMap

end
