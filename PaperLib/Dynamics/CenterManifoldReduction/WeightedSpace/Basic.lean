module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Two-Sided Exponentially Weighted Curve Spaces

Two-sided exponentially weighted Banach spaces `C_η(ℝ, X)` (`Dynamics.ExpWeightedMap`) of
continuous curves with growth rate `η ∈ ℝ`, equipped with the weighted supremum norm
`‖γ‖ = sup_{t ∈ ℝ} e^{-η |t|} ‖γ t‖`, together with their linear isometric equivalences,
structural continuous linear maps, and strict scale separation.

## Main declarations

* `Dynamics.MemExpWeighted`, `Dynamics.exists_memExpWeighted_and_not_memExpWeighted`: predicate for
  continuous curves `γ : ℝ → X` with bounded `e^{-η |t|} ‖γ t‖`, closure properties, monotonicity
  in `η`, and strict scale separation on nontrivial normed spaces.
* `Dynamics.ExpWeightedMap`, `Dynamics.ExpWeightedMap.mkOfBound`: bundled space `C_η(ℝ, X)` with
  weighted supremum norm `‖γ‖ = sup_{t ∈ ℝ} e^{-η |t|} ‖γ t‖` and Banach space instances.
* `Dynamics.ExpWeightedMap.toWeightedBCF`, `Dynamics.ExpWeightedMap.prodLinearIsometryEquiv`,
  `Dynamics.ExpWeightedMap.evalZeroCLM`, `Dynamics.ExpWeightedMap.castLE`,
  `Dynamics.ExpWeightedMap.timeShift`: linear isometric equivalences and structural CLMs.

## References

* Negar Mohammadnejad, Thomas Hillen, *Travelling waves in a mathematical model for oncolytic
  virotherapy*, arXiv:2601.02568 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Filter Set
open scoped BoundedContinuousFunction

section MemExpWeighted

variable {X : Type*} [SeminormedAddCommGroup X]

/-- Predicate that `γ : ℝ → X` is continuous and satisfies `sup_{t ∈ ℝ} e^{-η |t|} ‖γ t‖ < ∞`. -/
def MemExpWeighted (η : ℝ) (γ : ℝ → X) : Prop :=
  Continuous γ ∧ ∃ C : ℝ, ∀ t : ℝ, Real.exp (-η * |t|) * ‖γ t‖ ≤ C

/-- Definitional expansion of `Dynamics.MemExpWeighted`. -/
theorem memExpWeighted_def (η : ℝ) (γ : ℝ → X) :
    MemExpWeighted η γ = (Continuous γ ∧ ∃ C : ℝ, ∀ t : ℝ, Real.exp (-η * |t|) * ‖γ t‖ ≤ C) := rfl

/-- Characterization of `Dynamics.MemExpWeighted` by continuity and a uniform weighted bound. -/
@[simp, grind =]
theorem memExpWeighted_iff {η : ℝ} {γ : ℝ → X} :
    MemExpWeighted η γ ↔ Continuous γ ∧ ∃ C : ℝ, ∀ t : ℝ, Real.exp (-η * |t|) * ‖γ t‖ ≤ C :=
  Iff.rfl

/-- Every curve in `MemExpWeighted η` is continuous on `ℝ`. -/
theorem MemExpWeighted.continuous {η : ℝ} {γ : ℝ → X} (hγ : MemExpWeighted η γ) : Continuous γ :=
  hγ.1

/-- Every curve in `MemExpWeighted η` admits a uniform bound on `e^{-η |t|} ‖γ t‖`. -/
theorem MemExpWeighted.exists_bound {η : ℝ} {γ : ℝ → X} (hγ : MemExpWeighted η γ) :
    ∃ C : ℝ, ∀ t : ℝ, Real.exp (-η * |t|) * ‖γ t‖ ≤ C := hγ.2

/-- The zero curve belongs to `MemExpWeighted η` for every rate `η : ℝ`. -/
theorem memExpWeighted_zero (η : ℝ) : MemExpWeighted η (0 : ℝ → X) :=
  ⟨continuous_const, 0, fun t ↦ by simp⟩

/-- Pointwise sums preserve `MemExpWeighted η`. -/
theorem MemExpWeighted.add {η : ℝ} {γ₁ γ₂ : ℝ → X}
    (h₁ : MemExpWeighted η γ₁) (h₂ : MemExpWeighted η γ₂) : MemExpWeighted η (γ₁ + γ₂) := by
  obtain ⟨C₁, hC₁⟩ := h₁.2; obtain ⟨C₂, hC₂⟩ := h₂.2
  refine ⟨h₁.1.add h₂.1, C₁ + C₂, fun t ↦ ?_⟩
  calc Real.exp (-η * |t|) * ‖(γ₁ + γ₂) t‖
      ≤ Real.exp (-η * |t|) * (‖γ₁ t‖ + ‖γ₂ t‖) := by gcongr; exact norm_add_le _ _
    _ = Real.exp (-η * |t|) * ‖γ₁ t‖ + Real.exp (-η * |t|) * ‖γ₂ t‖ := mul_add _ _ _
    _ ≤ C₁ + C₂ := add_le_add (hC₁ t) (hC₂ t)

/-- Pointwise negation preserves `MemExpWeighted η`. -/
theorem MemExpWeighted.neg {η : ℝ} {γ : ℝ → X} (h : MemExpWeighted η γ) : MemExpWeighted η (-γ) :=
  let ⟨C, hC⟩ := h.2; ⟨h.1.neg, C, fun t ↦ by simpa using hC t⟩

/-- Negating a curve preserves membership in `MemExpWeighted η`. -/
theorem memExpWeighted_neg_iff {η : ℝ} {γ : ℝ → X} : MemExpWeighted η (-γ) ↔ MemExpWeighted η γ :=
  ⟨fun h ↦ neg_neg γ ▸ h.neg, MemExpWeighted.neg⟩

/-- Pointwise differences preserve `MemExpWeighted η`. -/
theorem MemExpWeighted.sub {η : ℝ} {γ₁ γ₂ : ℝ → X}
    (h₁ : MemExpWeighted η γ₁) (h₂ : MemExpWeighted η γ₂) : MemExpWeighted η (γ₁ - γ₂) :=
  sub_eq_add_neg γ₁ γ₂ ▸ h₁.add h₂.neg

/-- Pointwise `ℕ`-scalar multiplication preserves `MemExpWeighted η`. -/
theorem MemExpWeighted.nsmul {η : ℝ} (n : ℕ) {γ : ℝ → X}
    (h : MemExpWeighted η γ) : MemExpWeighted η (n • γ) := by
  obtain ⟨C, hC⟩ := h.2
  refine ⟨continuous_const.smul h.1, n * C, fun t ↦ ?_⟩
  calc Real.exp (-η * |t|) * ‖(n • γ) t‖
      ≤ Real.exp (-η * |t|) * (n * ‖γ t‖) := by gcongr; rw [Pi.smul_apply]; exact norm_nsmul_le
    _ = n * (Real.exp (-η * |t|) * ‖γ t‖) := by ring
    _ ≤ n * C := by gcongr; exact hC t

/-- Pointwise `ℤ`-scalar multiplication preserves `MemExpWeighted η`. -/
theorem MemExpWeighted.zsmul {η : ℝ} (z : ℤ) {γ : ℝ → X}
    (h : MemExpWeighted η γ) : MemExpWeighted η (z • γ) := by
  obtain ⟨C, hC⟩ := h.2
  refine ⟨continuous_const.smul h.1, ‖z‖ * C, fun t ↦ ?_⟩
  calc Real.exp (-η * |t|) * ‖(z • γ) t‖
      ≤ Real.exp (-η * |t|) * (‖z‖ * ‖γ t‖) := by
        gcongr; rw [Pi.smul_apply]; exact norm_zsmul_le z (γ t)
    _ = ‖z‖ * (Real.exp (-η * |t|) * ‖γ t‖) := by ring
    _ ≤ ‖z‖ * C := by gcongr; exact hC t

/-- Real scalar multiplication preserves `MemExpWeighted η`. -/
theorem MemExpWeighted.smul [NormedSpace ℝ X] {η : ℝ} (c : ℝ) {γ : ℝ → X}
    (h : MemExpWeighted η γ) : MemExpWeighted η (c • γ) := by
  obtain ⟨C, hC⟩ := h.2
  refine ⟨continuous_const.smul h.1, ‖c‖ * C, fun t ↦ ?_⟩
  calc Real.exp (-η * |t|) * ‖(c • γ) t‖
      = ‖c‖ * (Real.exp (-η * |t|) * ‖γ t‖) := by rw [Pi.smul_apply, norm_smul]; ring
    _ ≤ ‖c‖ * C := by gcongr; exact hC t

/-- Increasing the exponential weight rate from `η₁` to `η₂ ≥ η₁` preserves `MemExpWeighted`. -/
theorem MemExpWeighted.mono {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) {γ : ℝ → X}
    (hγ : MemExpWeighted η₁ γ) : MemExpWeighted η₂ γ :=
  let ⟨C, hC⟩ := hγ.2
  ⟨hγ.1, C, fun t ↦ (by gcongr : Real.exp (-η₂ * |t|) * ‖γ t‖ ≤ _).trans (hC t)⟩

end MemExpWeighted

/-- Strict separation of exponentially weighted curve classes on any nontrivial normed space:
whenever `0 ≤ η₁` and `η₁ < η₂`, the exponential ray `t ↦ e^{η₂ t} • v₀` for `v₀ ≠ 0` belongs to
`MemExpWeighted η₂` but not to `MemExpWeighted η₁`. -/
theorem exists_memExpWeighted_and_not_memExpWeighted {η₁ η₂ : ℝ} (hη₁ : 0 ≤ η₁) (hη : η₁ < η₂)
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X] :
    ∃ γ : ℝ → X, MemExpWeighted η₂ γ ∧ ¬ MemExpWeighted η₁ γ := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : X)
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.2 hv₀
  have hη₂ : 0 < η₂ := hη₁.trans_lt hη
  refine ⟨fun t ↦ Real.exp (η₂ * t) • v₀, ?_, ?_⟩
  · refine ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul continuous_const,
      ‖v₀‖, fun t ↦ ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), ← mul_assoc, ← Real.exp_add]
    have hexp : Real.exp (-η₂ * |t| + η₂ * t) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [le_abs_self t])
    calc Real.exp (-η₂ * |t| + η₂ * t) * ‖v₀‖ ≤ 1 * ‖v₀‖ := by gcongr
      _ = ‖v₀‖ := one_mul _
  · rintro ⟨-, C, hC⟩
    have hlim : Tendsto (fun t : ℝ ↦ Real.exp ((η₂ - η₁) * t) * ‖v₀‖) atTop atTop :=
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.2 hη))).atTop_mul_const
        hv₀_pos
    obtain ⟨t, ht₀, htC⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      (hlim.eventually_gt_atTop C)).exists
    have hle := hC t
    rw [abs_of_nonneg ht₀, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
      ← mul_assoc, ← Real.exp_add] at hle
    have heq : -η₁ * t + η₂ * t = (η₂ - η₁) * t := by ring
    rw [heq] at hle; exact htC.not_ge hle

/-- Bundled space `C_η(ℝ, X)` of continuous curves `γ : ℝ → X` with finite two-sided exponential
weighted norm `sup_{t ∈ ℝ} e^{-η |t|} ‖γ t‖`. -/
structure ExpWeightedMap (η : ℝ) (X : Type*) [SeminormedAddCommGroup X] where
  /-- The underlying curve `ℝ → X`. -/
  toFun : ℝ → X
  /-- Continuity of the underlying curve. -/
  continuous_toFun : Continuous toFun
  /-- Existence of a uniform bound on `e^{-η |t|} ‖toFun t‖`. -/
  bdd_weighted' : ∃ C : ℝ, ∀ t : ℝ, Real.exp (-η * |t|) * ‖toFun t‖ ≤ C

namespace ExpWeightedMap

section SeminormedAddCommGroup

variable {η : ℝ} {X : Type*} [SeminormedAddCommGroup X]

/-- Function coercion from `ExpWeightedMap η X` to `ℝ → X`. -/
instance instFunLike : FunLike (ExpWeightedMap η X) ℝ X where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Every `ExpWeightedMap η X` is a continuous map `ℝ → X`. -/
instance instContinuousMapClass : ContinuousMapClass (ExpWeightedMap η X) ℝ X where
  map_continuous := continuous_toFun

/-- Extensionality for `ExpWeightedMap η X`: two weighted curves are equal iff they agree
pointwise. -/
@[ext]
theorem ext {γ₁ γ₂ : ExpWeightedMap η X} (h : ∀ t : ℝ, γ₁ t = γ₂ t) : γ₁ = γ₂ :=
  DFunLike.ext γ₁ γ₂ h

/-- Coercion of `ExpWeightedMap.mk f hf hb` to a function equals `f`. -/
@[simp, grind =]
theorem coe_mk (f : ℝ → X) (hf : Continuous f)
    (hb : ∃ C : ℝ, ∀ t : ℝ, Real.exp (-η * |t|) * ‖f t‖ ≤ C) : ⇑(mk f hf hb) = f := rfl

/-- Every element of `ExpWeightedMap η X` satisfies `MemExpWeighted η`. -/
theorem memExpWeighted (γ : ExpWeightedMap η X) : MemExpWeighted η γ :=
  ⟨γ.continuous_toFun, γ.bdd_weighted'⟩

/-- Construct an `ExpWeightedMap η X` from a continuous curve `f` and an explicit bound `C`. -/
def mkOfBound (f : ℝ → X) (hf : Continuous f) (C : ℝ)
    (hC : ∀ t : ℝ, Real.exp (-η * |t|) * ‖f t‖ ≤ C) : ExpWeightedMap η X := ⟨f, hf, C, hC⟩

/-- Coercion of `ExpWeightedMap.mkOfBound` to a function equals the underlying curve `f`. -/
theorem coe_mkOfBound (f : ℝ → X) (hf : Continuous f) (C : ℝ)
    (hC : ∀ t : ℝ, Real.exp (-η * |t|) * ‖f t‖ ≤ C) : ⇑(mkOfBound f hf C hC) = f := rfl

/-- Pointwise evaluation of `ExpWeightedMap.mkOfBound`. -/
@[simp, grind =]
theorem mkOfBound_apply (f : ℝ → X) (hf : Continuous f) (C : ℝ)
    (hC : ∀ t : ℝ, Real.exp (-η * |t|) * ‖f t‖ ≤ C) (t : ℝ) : mkOfBound f hf C hC t = f t := rfl

/-- The zero curve in `ExpWeightedMap η X`. -/
instance instZero : Zero (ExpWeightedMap η X) := ⟨⟨0, continuous_const, (memExpWeighted_zero η).2⟩⟩

/-- Pointwise addition in `ExpWeightedMap η X`. -/
instance instAdd : Add (ExpWeightedMap η X) :=
  ⟨fun γ₁ γ₂ ↦ ⟨⇑γ₁ + ⇑γ₂, (map_continuous γ₁).add (map_continuous γ₂),
    (γ₁.memExpWeighted.add γ₂.memExpWeighted).2⟩⟩

/-- Pointwise negation in `ExpWeightedMap η X`. -/
instance instNeg : Neg (ExpWeightedMap η X) :=
  ⟨fun γ ↦ ⟨-⇑γ, (map_continuous γ).neg, γ.memExpWeighted.neg.2⟩⟩

/-- Pointwise subtraction in `ExpWeightedMap η X`. -/
instance instSub : Sub (ExpWeightedMap η X) :=
  ⟨fun γ₁ γ₂ ↦ ⟨⇑γ₁ - ⇑γ₂, (map_continuous γ₁).sub (map_continuous γ₂),
    (γ₁.memExpWeighted.sub γ₂.memExpWeighted).2⟩⟩

/-- Pointwise `ℕ`-scalar multiplication in `ExpWeightedMap η X`. -/
instance instSMulNat : SMul ℕ (ExpWeightedMap η X) :=
  ⟨fun n γ ↦ ⟨n • ⇑γ, continuous_const.smul (map_continuous γ), (γ.memExpWeighted.nsmul n).2⟩⟩

/-- Pointwise `ℤ`-scalar multiplication in `ExpWeightedMap η X`. -/
instance instSMulInt : SMul ℤ (ExpWeightedMap η X) :=
  ⟨fun z γ ↦ ⟨z • ⇑γ, continuous_const.smul (map_continuous γ), (γ.memExpWeighted.zsmul z).2⟩⟩

/-- Coercion of `0 : ExpWeightedMap η X` is the zero function. -/
theorem coe_zero : ⇑(0 : ExpWeightedMap η X) = 0 := rfl

/-- Coercion of a sum in `ExpWeightedMap η X` is the pointwise sum. -/
theorem coe_add (γ₁ γ₂ : ExpWeightedMap η X) : ⇑(γ₁ + γ₂) = ⇑γ₁ + ⇑γ₂ := rfl

/-- Coercion of a negation in `ExpWeightedMap η X` is the pointwise negation. -/
theorem coe_neg (γ : ExpWeightedMap η X) : ⇑(-γ) = -⇑γ := rfl

/-- Coercion of a difference in `ExpWeightedMap η X` is the pointwise difference. -/
theorem coe_sub (γ₁ γ₂ : ExpWeightedMap η X) : ⇑(γ₁ - γ₂) = ⇑γ₁ - ⇑γ₂ := rfl

/-- Pointwise evaluation of `0 : ExpWeightedMap η X`. -/
@[simp, grind =] theorem zero_apply (t : ℝ) : (0 : ExpWeightedMap η X) t = 0 := rfl

/-- Pointwise evaluation of a sum in `ExpWeightedMap η X`. -/
@[simp, grind =] theorem add_apply (γ₁ γ₂ : ExpWeightedMap η X) (t : ℝ) :
    (γ₁ + γ₂) t = γ₁ t + γ₂ t := rfl

/-- Pointwise evaluation of a negation in `ExpWeightedMap η X`. -/
@[simp, grind =] theorem neg_apply (γ : ExpWeightedMap η X) (t : ℝ) : (-γ) t = -γ t := rfl

/-- Pointwise evaluation of a difference in `ExpWeightedMap η X`. -/
@[simp, grind =] theorem sub_apply (γ₁ γ₂ : ExpWeightedMap η X) (t : ℝ) :
    (γ₁ - γ₂) t = γ₁ t - γ₂ t := rfl

/-- Pointwise additive commutative group structure on `ExpWeightedMap η X`. -/
instance instAddCommGroup : AddCommGroup (ExpWeightedMap η X) :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Pointwise real scalar multiplication on `ExpWeightedMap η X`. -/
instance instSMul [NormedSpace ℝ X] : SMul ℝ (ExpWeightedMap η X) :=
  ⟨fun c γ ↦ ⟨c • ⇑γ, continuous_const.smul (map_continuous γ), (γ.memExpWeighted.smul c).2⟩⟩

/-- Coercion of a real scalar multiple in `ExpWeightedMap η X` is the pointwise scalar multiple. -/
theorem coe_smul [NormedSpace ℝ X] (c : ℝ) (γ : ExpWeightedMap η X) : ⇑(c • γ) = c • ⇑γ := rfl

/-- Pointwise evaluation of a real scalar multiple in `ExpWeightedMap η X`. -/
@[simp, grind =]
theorem smul_apply [NormedSpace ℝ X] (c : ℝ) (γ : ExpWeightedMap η X) (t : ℝ) :
    (c • γ) t = c • γ t := rfl

/-- Real module structure on `ExpWeightedMap η X`. -/
instance instModule [NormedSpace ℝ X] : Module ℝ (ExpWeightedMap η X) :=
  DFunLike.coe_injective.module ℝ ⟨⟨_, coe_zero⟩, coe_add⟩ coe_smul

private theorem bddAbove_range_weighted (γ : ExpWeightedMap η X) :
    BddAbove (range fun t : ℝ ↦ Real.exp (-η * |t|) * ‖γ t‖) :=
  let ⟨C, hC⟩ := γ.bdd_weighted'; ⟨C, forall_mem_range.2 hC⟩

/-- Weighted supremum seminorm `‖γ‖ = sup_{t ∈ ℝ} e^{-η |t|} ‖γ t‖` on `ExpWeightedMap η X`. -/
noncomputable instance instNorm : Norm (ExpWeightedMap η X) :=
  ⟨fun γ ↦ sSup (range fun t : ℝ ↦ Real.exp (-η * |t|) * ‖γ t‖)⟩

/-- Definitional expansion of the weighted norm on `ExpWeightedMap η X`. -/
theorem norm_def (γ : ExpWeightedMap η X) :
    ‖γ‖ = sSup (range fun t : ℝ ↦ Real.exp (-η * |t|) * ‖γ t‖) := rfl

/-- Pointwise weighted bound `e^{-η |t|} ‖γ t‖ ≤ ‖γ‖`. -/
theorem exp_neg_mul_norm_apply_le (γ : ExpWeightedMap η X) (t : ℝ) :
    Real.exp (-η * |t|) * ‖γ t‖ ≤ ‖γ‖ :=
  le_csSup (bddAbove_range_weighted γ) (mem_range_self t)

/-- Pointwise growth bound `‖γ t‖ ≤ e^{η |t|} ‖γ‖`. -/
theorem norm_apply_le_exp_mul_norm (γ : ExpWeightedMap η X) (t : ℝ) :
    ‖γ t‖ ≤ Real.exp (η * |t|) * ‖γ‖ := by
  have h := mul_le_mul_of_nonneg_left (exp_neg_mul_norm_apply_le γ t) (Real.exp_nonneg (η * |t|))
  rwa [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul] at h

/-- Pointwise bound at time `0`: `‖γ 0‖ ≤ ‖γ‖`. -/
theorem norm_apply_zero_le (γ : ExpWeightedMap η X) : ‖γ 0‖ ≤ ‖γ‖ := by
  simpa using norm_apply_le_exp_mul_norm γ 0

/-- Characterization of upper bounds on the weighted norm `‖γ‖`. -/
theorem norm_le {γ : ExpWeightedMap η X} {C : ℝ} :
    ‖γ‖ ≤ C ↔ ∀ t : ℝ, Real.exp (-η * |t|) * ‖γ t‖ ≤ C :=
  ⟨fun h t ↦ (exp_neg_mul_norm_apply_le γ t).trans h,
    fun h ↦ csSup_le (range_nonempty _) (forall_mem_range.2 h)⟩

/-- Norm bound for `ExpWeightedMap.mkOfBound`. -/
theorem norm_mkOfBound_le (f : ℝ → X) (hf : Continuous f) (C : ℝ)
    (hC : ∀ t : ℝ, Real.exp (-η * |t|) * ‖f t‖ ≤ C) : ‖mkOfBound f hf C hC‖ ≤ C := norm_le.2 hC

private theorem norm_zero_eq : ‖(0 : ExpWeightedMap η X)‖ = 0 :=
  le_antisymm (norm_le.2 fun t ↦ by simp)
    ((mul_nonneg (Real.exp_nonneg (-η * |0|))
      (norm_nonneg ((0 : ExpWeightedMap η X) 0))).trans
      (exp_neg_mul_norm_apply_le (0 : ExpWeightedMap η X) 0))

private theorem norm_add_le_add (γ₁ γ₂ : ExpWeightedMap η X) : ‖γ₁ + γ₂‖ ≤ ‖γ₁‖ + ‖γ₂‖ :=
  norm_le.2 fun t ↦ by
    calc Real.exp (-η * |t|) * ‖(γ₁ + γ₂) t‖
        ≤ Real.exp (-η * |t|) * (‖γ₁ t‖ + ‖γ₂ t‖) := by gcongr; exact norm_add_le _ _
      _ = Real.exp (-η * |t|) * ‖γ₁ t‖ + Real.exp (-η * |t|) * ‖γ₂ t‖ := mul_add _ _ _
      _ ≤ ‖γ₁‖ + ‖γ₂‖ := add_le_add (exp_neg_mul_norm_apply_le γ₁ t)
          (exp_neg_mul_norm_apply_le γ₂ t)

private theorem norm_neg_eq (γ : ExpWeightedMap η X) : ‖-γ‖ = ‖γ‖ :=
  le_antisymm (norm_le.2 fun t ↦ by simpa using exp_neg_mul_norm_apply_le γ t)
    (norm_le.2 fun t ↦ by simpa using exp_neg_mul_norm_apply_le (-γ) t)

/-- `SeminormedAddCommGroup` structure on `ExpWeightedMap η X` induced by the weighted norm. -/
noncomputable instance instSeminormedAddCommGroup :
    SeminormedAddCommGroup (ExpWeightedMap η X) where
  dist γ₁ γ₂ := ‖-γ₁ + γ₂‖
  dist_self _ := by simp [norm_zero_eq]
  dist_comm γ₁ γ₂ := by rw [show -γ₁ + γ₂ = -(-γ₂ + γ₁) by abel, norm_neg_eq]
  dist_triangle γ₁ γ₂ γ₃ := by
    rw [show -γ₁ + γ₃ = (-γ₁ + γ₂) + (-γ₂ + γ₃) by abel]; exact norm_add_le_add _ _
  dist_eq _ _ := rfl

/-- Pointwise weighted bound for time-shifted curves in `C_η(ℝ, X)` when `0 ≤ η`. -/
theorem exp_neg_mul_norm_apply_add_le (hη : 0 ≤ η) (σ : ℝ) (γ : ExpWeightedMap η X) (t : ℝ) :
    Real.exp (-η * |t|) * ‖γ (t + σ)‖ ≤ Real.exp (η * |σ|) * ‖γ‖ := by
  calc Real.exp (-η * |t|) * ‖γ (t + σ)‖
      ≤ Real.exp (-η * |t|) * (Real.exp (η * |t + σ|) * ‖γ‖) := by
        gcongr; exact norm_apply_le_exp_mul_norm γ (t + σ)
    _ = Real.exp (η * (|t + σ| - |t|)) * ‖γ‖ := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp (η * |σ|) * ‖γ‖ := by gcongr; linarith [abs_add_le t σ]

/-- Characterization of upper bounds on the weighted distance `dist γ₁ γ₂`. -/
theorem dist_le {γ₁ γ₂ : ExpWeightedMap η X} {C : ℝ} :
    dist γ₁ γ₂ ≤ C ↔ ∀ t : ℝ, Real.exp (-η * |t|) * dist (γ₁ t) (γ₂ t) ≤ C := by
  simp_rw [dist_eq_norm, ← sub_apply]; exact norm_le

/-- Pointwise distance bound `dist (γ₁ t) (γ₂ t) ≤ e^{η |t|} dist γ₁ γ₂`. -/
theorem dist_apply_le_exp_mul_dist (γ₁ γ₂ : ExpWeightedMap η X) (t : ℝ) :
    dist (γ₁ t) (γ₂ t) ≤ Real.exp (η * |t|) * dist γ₁ γ₂ := by
  simpa only [dist_eq_norm, sub_apply] using norm_apply_le_exp_mul_norm (γ₁ - γ₂) t

/-- `NormedSpace ℝ` structure on `ExpWeightedMap η X`. -/
noncomputable instance instNormedSpace [NormedSpace ℝ X] :
    NormedSpace ℝ (ExpWeightedMap η X) where
  norm_smul_le c γ := norm_le.2 fun t ↦ by
    calc Real.exp (-η * |t|) * ‖(c • γ) t‖
        = ‖c‖ * (Real.exp (-η * |t|) * ‖γ t‖) := by rw [smul_apply, norm_smul]; ring
      _ ≤ ‖c‖ * ‖γ‖ := by gcongr; exact exp_neg_mul_norm_apply_le γ t

end SeminormedAddCommGroup

/-- `NormedAddCommGroup` structure on `ExpWeightedMap η X` when `X` is a normed additive group. -/
noncomputable instance instNormedAddCommGroup {η : ℝ} {X : Type*} [NormedAddCommGroup X] :
    NormedAddCommGroup (ExpWeightedMap η X) :=
  { instSeminormedAddCommGroup with
    eq_of_dist_eq_zero := fun {γ₁ γ₂} h ↦ by
      rw [dist_eq_norm] at h; ext t
      have ht : Real.exp (-η * |t|) * ‖(γ₁ - γ₂) t‖ ≤ 0 :=
        h ▸ exp_neg_mul_norm_apply_le (γ₁ - γ₂) t
      exact sub_eq_zero.1 (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right ht (Real.exp_pos _))) }

/-- Linear isometric equivalence `C_η(ℝ, X) ≃ₗᵢ[ℝ] (ℝ →ᵇ X)` multiplying `γ` by `t ↦ e^{-η |t|}`. -/
noncomputable def toWeightedBCF (η : ℝ) (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    ExpWeightedMap η X ≃ₗᵢ[ℝ] (ℝ →ᵇ X) where
  toFun γ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t : ℝ ↦ Real.exp (-η * |t|) • γ t)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).smul (map_continuous γ))
    ‖γ‖ fun t ↦ (norm_smul _ _).trans_le <| by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact exp_neg_mul_norm_apply_le γ t
  map_add' _ _ := by ext t; simp [smul_add]
  map_smul' _ _ := by
    ext t
    simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, smul_apply, RingHom.id_apply,
      FunLike.coe_smul, Pi.smul_apply]
    exact smul_comm _ _ _
  invFun ψ := mkOfBound (fun t : ℝ ↦ Real.exp (η * |t|) • ψ t)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).smul ψ.continuous)
    ‖ψ‖ fun t ↦ by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), ← mul_assoc, ← Real.exp_add,
        neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
      exact ψ.norm_coe_le_norm t
  left_inv _ := by ext t; simp [← smul_assoc, ← Real.exp_add]
  right_inv _ := by ext t; simp [← smul_assoc, ← Real.exp_add]
  norm_map' γ := by
    have hb (s : ℝ) : ‖Real.exp (-η * |s|) • γ s‖ ≤ ‖γ‖ := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact exp_neg_mul_norm_apply_le γ s
    exact le_antisymm
      (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg γ) hb)
      (norm_le.2 fun t ↦ by
        have h := (BoundedContinuousFunction.ofNormedAddCommGroup
          (fun s : ℝ ↦ Real.exp (-η * |s|) • γ s)
          ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).smul
            (map_continuous γ)) ‖γ‖ hb).norm_coe_le_norm t
        simpa [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)] using h)

/-- Linear isometric equivalence between `C_η(ℝ, X × Y)` and `C_η(ℝ, X) × C_η(ℝ, Y)`. -/
noncomputable def prodLinearIsometryEquiv (η : ℝ) (X Y : Type*)
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] :
    ExpWeightedMap η (X × Y) ≃ₗᵢ[ℝ] ExpWeightedMap η X × ExpWeightedMap η Y where
  toFun γ :=
    (mkOfBound (fun t ↦ (γ t).1) (continuous_fst.comp (map_continuous γ)) ‖γ‖ fun t ↦
      (mul_le_mul_of_nonneg_left (norm_fst_le (γ t)) (Real.exp_nonneg _)).trans
        (exp_neg_mul_norm_apply_le γ t),
     mkOfBound (fun t ↦ (γ t).2) (continuous_snd.comp (map_continuous γ)) ‖γ‖ fun t ↦
      (mul_le_mul_of_nonneg_left (norm_snd_le (γ t)) (Real.exp_nonneg _)).trans
        (exp_neg_mul_norm_apply_le γ t))
  map_add' _ _ := by ext t <;> rfl
  map_smul' _ _ := by ext t <;> rfl
  invFun p := mkOfBound (fun t ↦ (p.1 t, p.2 t))
    ((map_continuous p.1).prodMk (map_continuous p.2)) ‖p‖ fun t ↦ by
      rw [Prod.norm_def, mul_max_of_nonneg _ _ (Real.exp_nonneg _)]
      exact max_le ((exp_neg_mul_norm_apply_le p.1 t).trans (le_max_left ‖p.1‖ ‖p.2‖))
        ((exp_neg_mul_norm_apply_le p.2 t).trans (le_max_right ‖p.1‖ ‖p.2‖))
  left_inv _ := by ext t <;> rfl
  right_inv _ := by ext t <;> rfl
  norm_map' γ := eq_of_forall_ge_iff fun C ↦ by
    rw [Prod.norm_def, max_le_iff, norm_le, norm_le, norm_le]
    refine ⟨fun ⟨h₁, h₂⟩ t ↦ ?_, fun h ↦ ⟨fun t ↦ ?_, fun t ↦ ?_⟩⟩
    · rw [Prod.norm_def, mul_max_of_nonneg _ _ (Real.exp_nonneg _)]; exact max_le (h₁ t) (h₂ t)
    · exact (mul_le_mul_of_nonneg_left (norm_fst_le (γ t)) (Real.exp_nonneg _)).trans (h t)
    · exact (mul_le_mul_of_nonneg_left (norm_snd_le (γ t)) (Real.exp_nonneg _)).trans (h t)

/-- Continuous linear map evaluating a curve in `C_η(ℝ, X)` at `t = 0`. -/
noncomputable def evalZeroCLM (η : ℝ) (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    ExpWeightedMap η X →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := fun γ ↦ γ 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun γ ↦ by simpa using norm_apply_zero_le γ

/-- Evaluation at `0` on `C_η(ℝ, X)` has operator norm at most `1`. -/
theorem norm_evalZeroCLM_le (η : ℝ) (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    ‖evalZeroCLM η X‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

section IsometriesAndCLMs

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Pointwise evaluation of the weighted isometry `ExpWeightedMap.toWeightedBCF`. -/
@[simp, grind =]
theorem toWeightedBCF_apply {η : ℝ} (γ : ExpWeightedMap η X) (t : ℝ) :
    toWeightedBCF η X γ t = Real.exp (-η * |t|) • γ t := rfl

/-- Pointwise evaluation of the inverse of `ExpWeightedMap.toWeightedBCF`. -/
@[simp, grind =]
theorem toWeightedBCF_symm_apply {η : ℝ} (ψ : ℝ →ᵇ X) (t : ℝ) :
    (toWeightedBCF η X).symm ψ t = Real.exp (η * |t|) • ψ t := rfl

/-- Completeness of `C_η(ℝ, X)` whenever `X` is a complete real seminormed space. -/
instance instCompleteSpace {η : ℝ} [CompleteSpace X] : CompleteSpace (ExpWeightedMap η X) :=
  (toWeightedBCF η X).toIsometryEquiv.completeSpace

/-- First-coordinate evaluation of `ExpWeightedMap.prodLinearIsometryEquiv`. -/
@[simp, grind =]
theorem prodLinearIsometryEquiv_apply_fst {η : ℝ} {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (γ : ExpWeightedMap η (X × Y)) (t : ℝ) :
    (prodLinearIsometryEquiv η X Y γ).1 t = (γ t).1 := rfl

/-- Second-coordinate evaluation of `ExpWeightedMap.prodLinearIsometryEquiv`. -/
@[simp, grind =]
theorem prodLinearIsometryEquiv_apply_snd {η : ℝ} {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (γ : ExpWeightedMap η (X × Y)) (t : ℝ) :
    (prodLinearIsometryEquiv η X Y γ).2 t = (γ t).2 := rfl

/-- Pointwise evaluation of the inverse of `ExpWeightedMap.prodLinearIsometryEquiv`. -/
@[simp, grind =]
theorem prodLinearIsometryEquiv_symm_apply {η : ℝ} {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (p : ExpWeightedMap η X × ExpWeightedMap η Y) (t : ℝ) :
    (prodLinearIsometryEquiv η X Y).symm p t = (p.1 t, p.2 t) := rfl

/-- Evaluation formula for `ExpWeightedMap.evalZeroCLM`. -/
@[simp, grind =]
theorem evalZeroCLM_apply {η : ℝ} (γ : ExpWeightedMap η X) : evalZeroCLM η X γ = γ 0 := rfl

/-- Continuous linear inclusion `C_{η₁}(ℝ, X) →L[ℝ] C_{η₂}(ℝ, X)` for `η₁ ≤ η₂`. -/
noncomputable def castLE {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) :
    ExpWeightedMap η₁ X →L[ℝ] ExpWeightedMap η₂ X :=
  LinearMap.mkContinuous
    { toFun := fun γ ↦ ⟨γ, map_continuous γ, (γ.memExpWeighted.mono hη).2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun γ ↦ by
      rw [one_mul]
      exact norm_le.2 fun t ↦ (by gcongr : Real.exp (-η₂ * |t|) * ‖γ t‖ ≤ _).trans
        (exp_neg_mul_norm_apply_le γ t)

/-- Pointwise evaluation of the weight inclusion `ExpWeightedMap.castLE`. -/
@[simp, grind =]
theorem castLE_apply {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) (γ : ExpWeightedMap η₁ X) (t : ℝ) :
    castLE hη γ t = γ t := rfl

/-- The weight-inclusion `ExpWeightedMap.castLE` has operator norm at most `1`. -/
theorem norm_castLE_le {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) :
    ‖(castLE hη : ExpWeightedMap η₁ X →L[ℝ] ExpWeightedMap η₂ X)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The reflexive weight inclusion `castLE (le_refl η)` is the identity operator. -/
@[simp]
theorem castLE_refl (η : ℝ) :
    (castLE (le_refl η) : ExpWeightedMap η X →L[ℝ] ExpWeightedMap η X) =
      ContinuousLinearMap.id ℝ (ExpWeightedMap η X) := by ext γ t; rfl

/-- Time-translation operator `(timeShift hη σ γ) t = γ (t + σ)` on `C_η(ℝ, X)` for `0 ≤ η`. -/
noncomputable def timeShift {η : ℝ} (hη : 0 ≤ η) (σ : ℝ) :
    ExpWeightedMap η X →L[ℝ] ExpWeightedMap η X :=
  LinearMap.mkContinuous
    { toFun := fun γ ↦ mkOfBound (fun t ↦ γ (t + σ))
        ((map_continuous γ).comp (continuous_id.add continuous_const))
        (Real.exp (η * |σ|) * ‖γ‖) (exp_neg_mul_norm_apply_add_le hη σ γ)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (Real.exp (η * |σ|)) fun γ ↦
      norm_mkOfBound_le _ _ _ (exp_neg_mul_norm_apply_add_le hη σ γ)

/-- Pointwise evaluation of the time-translation operator `ExpWeightedMap.timeShift`. -/
@[simp, grind =]
theorem timeShift_apply {η : ℝ} (hη : 0 ≤ η) (σ : ℝ) (γ : ExpWeightedMap η X) (t : ℝ) :
    timeShift hη σ γ t = γ (t + σ) := rfl

/-- Operator norm bound `‖timeShift hη σ‖ ≤ e^{η |σ|}` on `C_η(ℝ, X)`. -/
theorem norm_timeShift_le {η : ℝ} (hη : 0 ≤ η) (σ : ℝ) :
    ‖(timeShift hη σ : ExpWeightedMap η X →L[ℝ] ExpWeightedMap η X)‖ ≤ Real.exp (η * |σ|) :=
  LinearMap.mkContinuous_norm_le _ (Real.exp_nonneg _) _

/-- Weighted norm bound `‖timeShift hη σ γ‖ ≤ e^{η |σ|} ‖γ‖` for time translation on `C_η(ℝ, X)`. -/
theorem norm_timeShift_apply_le {η : ℝ} (hη : 0 ≤ η) (σ : ℝ) (γ : ExpWeightedMap η X) :
    ‖timeShift hη σ γ‖ ≤ Real.exp (η * |σ|) * ‖γ‖ :=
  norm_le.2 (exp_neg_mul_norm_apply_add_le hη σ γ)

/-- Zero time translation `timeShift hη 0` is the identity operator. -/
@[simp]
theorem timeShift_zero {η : ℝ} (hη : 0 ≤ η) :
    (timeShift hη 0 : ExpWeightedMap η X →L[ℝ] ExpWeightedMap η X) =
      ContinuousLinearMap.id ℝ (ExpWeightedMap η X) := by ext γ t; simp

end IsometriesAndCLMs

end ExpWeightedMap

end Dynamics
