module

public import PaperLib.GroupTheory.Amenable.BiInvariant
public import PaperLib.GroupTheory.Amenable.DiscreteMean

/-!
# Left Arens Convolution, Idempotent Diffuse Means, and Day–Mazur `ℓ¹` Approximation

This module develops multiplicative and additive left Arens convolution
(`lp.DiscreteMean.mulConv`, `lp.DiscreteMean.addConv`) on discrete means `lp.DiscreteMean`,
establishes the induced semigroup and monoid structures, proves that on discrete groups
`lp.DiscreteMean.tauCetiMeanEquiv` upgrades to a canonical monoid isomorphism
`TauCeti.Mean G ≃* lp.DiscreteMean G` (`lp.DiscreteMean.tauCetiMeanMulEquiv`) identifying
`TauCeti.Mean.conv` with `lp.DiscreteMean.mulConv`, proves that every additively idempotent
discrete mean on `ℕ+` is diffuse and constructs shift-invariant additively idempotent diffuse
means on `ℕ+` and `ℕ`, and proves the Day–Mazur Hahn–Banach `ℓ¹` approximation theorem for
finitely many co-invariant pushforwards. All results are proved unconditionally under standard
Lean axioms.

## Main declarations

* `lp.DiscreteMean.mulIntrovert`, `lp.DiscreteMean.mulConv`, `lp.DiscreteMean.mulConv_assoc`,
  `lp.DiscreteMean.eval_mulConv_eval`, `lp.DiscreteMean.instSemigroup`,
  `lp.DiscreteMean.eval_one_mulConv`, `lp.DiscreteMean.mulConv_eval_one`,
  `lp.DiscreteMean.instMonoid`:
  right-orbit introversion, multiplicative left Arens convolution, and the induced semigroup and
  monoid structures on `lp.DiscreteMean`.
* `lp.DiscreteMean.ofTauCetiMean_conv`, `lp.DiscreteMean.toTauCetiMean_mulConv`,
  `lp.DiscreteMean.ofTauCetiMean_one`, `lp.DiscreteMean.toTauCetiMean_one`,
  `lp.DiscreteMean.ofTauCetiMean_midpoint`, `lp.DiscreteMean.toTauCetiMean_midpoint`,
  `lp.DiscreteMean.tauCetiMeanMulEquiv`:
  canonical monoid and midpoint isomorphism uniting `(TauCeti.Mean G, conv, eval G 1)` and
  `(lp.DiscreteMean G, mulConv, eval 1)` on any discrete group `G`.
* `lp.DiscreteMean.addIntrovert`, `lp.DiscreteMean.addConv`, `lp.DiscreteMean.addConv_assoc`,
  `lp.DiscreteMean.eval_addConv_eval`, `lp.DiscreteMean.eval_zero_addConv`,
  `lp.DiscreteMean.addConv_eval_zero`, `lp.DiscreteMean.IsAddIdempotent`,
  `lp.DiscreteMean.isAddIdempotent_of_forall_map_add_left`:
  additive left Arens convolution, two-sided identity `eval 0`, additively idempotent discrete
  means, and left-translation invariance implying additive idempotence.
* `lp.DiscreteMean.IsAddIdempotent.isDiffuse_pnat`,
  `lp.DiscreteMean.exists_shiftInvariant_pnat`, `lp.DiscreteMean.exists_shiftInvariant_nat`,
  `lp.DiscreteMean.not_isAddIdempotent_eval_pnat`:
  diffuseness of every additively idempotent discrete mean on `ℕ+`, existence of shift-invariant
  additively idempotent diffuse means on `ℕ+` and `ℕ`, and non-idempotence of `eval x` on `ℕ+`.
* `lp.DiscreteMean.exists_finsupp_map_sub_l1_lt`, `lp.DiscreteMean.exists_finsupp_map_l1_lt`:
  Day–Mazur Hahn–Banach `ℓ¹` approximation for co-invariant pushforwards and invariant discrete
  means.

## References

* Tom Hutchcroft, Nicolas Monod, Omer Tamuz, *A fixed-point theorem for face maps, or
  deletion-tolerant random finite sets*, arXiv:2505.21484 (2025) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter Function Set Topology Finset
open scoped lp ENNReal NNReal

universe u v

namespace lp

namespace DiscreteMean

/-! ### 1. Multiplicative and additive left Arens convolution -/

section MulConv

/-- Right-orbit bounded function `x ↦ ν (y ↦ f (x * y))` on a type with multiplication. -/
def mulIntrovert {S : Type u} [Mul S] (ν : DiscreteMean S) (f : ℓ^∞(S, ℝ)) : ℓ^∞(S, ℝ) :=
  lp.ofForallNormLe (fun x ↦ ν (lp.compRightInfty (x * ·) f)) ‖f‖ fun x ↦ by
    simpa only [Real.norm_eq_abs] using
      (ν.abs_apply_le_norm _).trans (lp.norm_compRightInfty_le (x * ·) f)

/-- Definitional unfolding of `lp.DiscreteMean.mulIntrovert`. -/
theorem mulIntrovert_def {S : Type u} [Mul S] (ν : DiscreteMean S) (f : ℓ^∞(S, ℝ)) :
    (mulIntrovert ν f : S → ℝ) = fun x ↦ ν (lp.compRightInfty (x * ·) f) :=
  lp.ofForallNormLe_def _ _ _

/-- Pointwise evaluation of `lp.DiscreteMean.mulIntrovert`. -/
@[simp, grind =]
theorem mulIntrovert_apply {S : Type u} [Mul S] (ν : DiscreteMean S) (f : ℓ^∞(S, ℝ)) (x : S) :
    mulIntrovert ν f x = ν (lp.compRightInfty (x * ·) f) :=
  lp.ofForallNormLe_apply _ _ _ x

/-- Left Arens convolution `(μ.mulConv ν) f = μ (x ↦ ν (y ↦ f (x * y)))` on a semigroup `S`. -/
def mulConv {S : Type u} [Semigroup S] (μ ν : DiscreteMean S) : DiscreteMean S :=
  mk₀
    { toFun := fun f ↦ μ (mulIntrovert ν f)
      map_add' := fun f g ↦ by
        have h : mulIntrovert ν (f + g) = mulIntrovert ν f + mulIntrovert ν g :=
          lp.ext <| funext fun x ↦ by simp [map_add]
        rw [h, map_add]
      map_smul' := fun c f ↦ by
        have h : mulIntrovert ν (c • f) = c • mulIntrovert ν f :=
          lp.ext <| funext fun x ↦ by simp [map_smul]
        rw [h, map_smul]
        rfl }
    (fun f hf ↦ μ.apply_nonneg <| lp.nonneg_def.2 fun x ↦ by
      rw [mulIntrovert_apply]
      have h0 := lp.compRightInfty_mono (x * ·) hf
      rw [lp.compRightInfty_zero] at h0
      exact ν.apply_nonneg h0)
    (by
      change μ (mulIntrovert ν 1) = 1
      have h1 : mulIntrovert ν 1 = 1 := lp.ext <| funext fun x ↦ by simp
      rw [h1, map_one])

/-- Definitional unfolding of `lp.DiscreteMean.mulConv`. -/
theorem mulConv_def {S : Type u} [Semigroup S] (μ ν : DiscreteMean S) :
    ⇑(μ.mulConv ν) = fun f : ℓ^∞(S, ℝ) ↦ μ (mulIntrovert ν f) :=
  mk₀_def _ _ _

/-- Pointwise evaluation of `lp.DiscreteMean.mulConv`. -/
@[simp, grind =]
theorem mulConv_apply {S : Type u} [Semigroup S] (μ ν : DiscreteMean S) (f : ℓ^∞(S, ℝ)) :
    μ.mulConv ν f = μ (mulIntrovert ν f) :=
  mk₀_apply _ _ _ f

/-- Associativity of multiplicative left Arens convolution on a semigroup `S`. -/
theorem mulConv_assoc {S : Type u} [Semigroup S] (π μ ν : DiscreteMean S) :
    (π.mulConv μ).mulConv ν = π.mulConv (μ.mulConv ν) := by
  ext f
  simp only [mulConv_apply]
  congr 1
  ext x
  simp only [mulIntrovert_apply, mulConv_apply]
  congr 1
  ext y
  simp [mul_assoc]

/-- Left Arens convolution of Dirac evaluation means `eval x` and `eval y` is `eval (x * y)`. -/
@[simp, grind =]
theorem eval_mulConv_eval {S : Type u} [Semigroup S] (x y : S) :
    (eval x).mulConv (eval y) = eval (x * y) :=
  ext fun f ↦ by simp

/-- Semigroup structure on `lp.DiscreteMean S` under left Arens convolution. -/
instance instSemigroup {S : Type u} [Semigroup S] : Semigroup (DiscreteMean S) where
  mul := mulConv
  mul_assoc := mulConv_assoc

/-- Multiplication in `lp.DiscreteMean S` is left Arens convolution `mulConv`. -/
theorem mul_def {S : Type u} [Semigroup S] (μ ν : DiscreteMean S) :
    μ * ν = μ.mulConv ν := (rfl)

/-- Pointwise evaluation of the semigroup product `μ * ν` on `ℓ^∞(S, ℝ)`. -/
@[simp, grind =]
theorem mul_apply {S : Type u} [Semigroup S] (μ ν : DiscreteMean S) (f : ℓ^∞(S, ℝ)) :
    (μ * ν) f = μ (mulIntrovert ν f) :=
  mulConv_apply μ ν f

/-- Left identity `eval 1` for multiplicative left Arens convolution on a monoid `M`. -/
@[simp, grind =]
theorem eval_one_mulConv {M : Type u} [Monoid M] (ν : DiscreteMean M) :
    (eval 1).mulConv ν = ν := by
  ext f
  have h : lp.compRightInfty ((1 : M) * ·) f = f := lp.ext <| funext fun y ↦ by simp
  rw [mulConv_apply, eval_apply, mulIntrovert_apply, h]

/-- Right identity `eval 1` for multiplicative left Arens convolution on a monoid `M`. -/
@[simp, grind =]
theorem mulConv_eval_one {M : Type u} [Monoid M] (μ : DiscreteMean M) :
    μ.mulConv (eval 1) = μ := by
  ext f
  have h : mulIntrovert (eval (1 : M)) f = f := lp.ext <| funext fun x ↦ by simp
  rw [mulConv_apply, h]

/-- Monoid structure on `lp.DiscreteMean M` under left Arens convolution with unit `eval 1`. -/
instance instMonoid {M : Type u} [Monoid M] : Monoid (DiscreteMean M) where
  one := eval 1
  one_mul := eval_one_mulConv
  mul_one := mulConv_eval_one

/-- The multiplicative identity in `lp.DiscreteMean M` is `eval 1`. -/
theorem one_def {M : Type u} [Monoid M] : (1 : DiscreteMean M) = eval 1 := (rfl)

/-- Pointwise evaluation of the multiplicative identity `1 : lp.DiscreteMean M` on `ℓ^∞(M, ℝ)`. -/
@[simp, grind =]
theorem one_apply {M : Type u} [Monoid M] (f : ℓ^∞(M, ℝ)) :
    (1 : DiscreteMean M) f = f 1 :=
  eval_apply 1 f

end MulConv

section AddConv

/-- Right-orbit bounded function `x ↦ ν (y ↦ f (x + y))` on an additive semigroup `A`. -/
def addIntrovert {A : Type u} [Add A] (ν : DiscreteMean A) (f : ℓ^∞(A, ℝ)) : ℓ^∞(A, ℝ) :=
  lp.ofForallNormLe (fun x ↦ ν (lp.compRightInfty (x + ·) f)) ‖f‖ fun x ↦ by
    simpa only [Real.norm_eq_abs] using
      (ν.abs_apply_le_norm _).trans (lp.norm_compRightInfty_le (x + ·) f)

/-- Definitional unfolding of `lp.DiscreteMean.addIntrovert`. -/
theorem addIntrovert_def {A : Type u} [Add A] (ν : DiscreteMean A) (f : ℓ^∞(A, ℝ)) :
    (addIntrovert ν f : A → ℝ) = fun x ↦ ν (lp.compRightInfty (x + ·) f) :=
  lp.ofForallNormLe_def _ _ _

/-- Pointwise evaluation of `lp.DiscreteMean.addIntrovert`. -/
@[simp, grind =]
theorem addIntrovert_apply {A : Type u} [Add A] (ν : DiscreteMean A) (f : ℓ^∞(A, ℝ)) (x : A) :
    addIntrovert ν f x = ν (lp.compRightInfty (x + ·) f) :=
  lp.ofForallNormLe_apply _ _ _ x

/-- Additive left Arens convolution `(μ.addConv ν) f = μ (x ↦ ν (y ↦ f (x + y)))`. -/
def addConv {A : Type u} [AddSemigroup A] (μ ν : DiscreteMean A) : DiscreteMean A :=
  mk₀
    { toFun := fun f ↦ μ (addIntrovert ν f)
      map_add' := fun f g ↦ by
        have h : addIntrovert ν (f + g) = addIntrovert ν f + addIntrovert ν g :=
          lp.ext <| funext fun x ↦ by simp [map_add]
        rw [h, map_add]
      map_smul' := fun c f ↦ by
        have h : addIntrovert ν (c • f) = c • addIntrovert ν f :=
          lp.ext <| funext fun x ↦ by simp [map_smul]
        rw [h, map_smul]
        rfl }
    (fun f hf ↦ μ.apply_nonneg <| lp.nonneg_def.2 fun x ↦ by
      rw [addIntrovert_apply]
      have h0 := lp.compRightInfty_mono (x + ·) hf
      rw [lp.compRightInfty_zero] at h0
      exact ν.apply_nonneg h0)
    (by
      change μ (addIntrovert ν 1) = 1
      have h1 : addIntrovert ν 1 = 1 := lp.ext <| funext fun x ↦ by simp
      rw [h1, map_one])

/-- Definitional unfolding of `lp.DiscreteMean.addConv`. -/
theorem addConv_def {A : Type u} [AddSemigroup A] (μ ν : DiscreteMean A) :
    ⇑(μ.addConv ν) = fun f : ℓ^∞(A, ℝ) ↦ μ (addIntrovert ν f) :=
  mk₀_def _ _ _

/-- Pointwise evaluation of `lp.DiscreteMean.addConv`. -/
@[simp, grind =]
theorem addConv_apply {A : Type u} [AddSemigroup A] (μ ν : DiscreteMean A) (f : ℓ^∞(A, ℝ)) :
    μ.addConv ν f = μ (addIntrovert ν f) :=
  mk₀_apply _ _ _ f

/-- Associativity of additive left Arens convolution on an additive semigroup `A`. -/
theorem addConv_assoc {A : Type u} [AddSemigroup A] (π μ ν : DiscreteMean A) :
    (π.addConv μ).addConv ν = π.addConv (μ.addConv ν) := by
  ext f
  simp only [addConv_apply]
  congr 1
  ext x
  simp only [addIntrovert_apply, addConv_apply]
  congr 1
  ext y
  simp [add_assoc]

/-- Additive left Arens convolution of Dirac means `eval a` and `eval b` is `eval (a + b)`. -/
@[simp, grind =]
theorem eval_addConv_eval {A : Type u} [AddSemigroup A] (a b : A) :
    (eval a).addConv (eval b) = eval (a + b) :=
  ext fun f ↦ by simp

/-- Left identity `eval 0` for additive left Arens convolution on an additive monoid `A`. -/
@[simp, grind =]
theorem eval_zero_addConv {A : Type u} [AddMonoid A] (ν : DiscreteMean A) :
    (eval 0).addConv ν = ν := by
  ext f
  have h : lp.compRightInfty ((0 : A) + ·) f = f := lp.ext <| funext fun y ↦ by simp
  rw [addConv_apply, eval_apply, addIntrovert_apply, h]

/-- Right identity `eval 0` for additive left Arens convolution on an additive monoid `A`. -/
@[simp, grind =]
theorem addConv_eval_zero {A : Type u} [AddMonoid A] (μ : DiscreteMean A) :
    μ.addConv (eval 0) = μ := by
  ext f
  have h : addIntrovert (eval (0 : A)) f = f := lp.ext <| funext fun x ↦ by simp
  rw [addConv_apply, h]

/-- A discrete mean `ν` on an additive semigroup `A` is **additively idempotent** if
`ν.addConv ν = ν`. -/
def IsAddIdempotent {A : Type u} [AddSemigroup A] (ν : DiscreteMean A) : Prop :=
  ν.addConv ν = ν

/-- Definitional unfolding of `lp.DiscreteMean.IsAddIdempotent`. -/
theorem isAddIdempotent_def {A : Type u} [AddSemigroup A] (ν : DiscreteMean A) :
    ν.IsAddIdempotent = (ν.addConv ν = ν) := (rfl)

/-- Logical characterization of `lp.DiscreteMean.IsAddIdempotent`. -/
@[simp, grind =]
theorem isAddIdempotent_iff {A : Type u} [AddSemigroup A] (ν : DiscreteMean A) :
    ν.IsAddIdempotent ↔ ν.addConv ν = ν := Iff.rfl

/-- Every left-translation-invariant discrete mean on an additive semigroup is additively
idempotent. -/
theorem isAddIdempotent_of_forall_map_add_left {A : Type u} [AddSemigroup A]
    {ν : DiscreteMean A} (h : ∀ a : A, ν.map (a + ·) = ν) : ν.IsAddIdempotent := by
  rw [isAddIdempotent_iff]
  ext f
  have hconst : addIntrovert ν f = (ν f) • (1 : ℓ^∞(A, ℝ)) :=
    lp.ext <| funext fun x ↦ by
      have hx := DFunLike.congr_fun (h x) f
      simpa using hx
  rw [addConv_apply, hconst, map_const]

end AddConv

/-! ### 2. Shift-invariant and additively idempotent diffuse means on `ℕ+` and `ℕ` -/

section PNatShift

/-- Every additively idempotent discrete mean on `ℕ+` is diffuse, proved by strong induction on
`m : ℕ+`. -/
theorem IsAddIdempotent.isDiffuse_pnat {ν : DiscreteMean ℕ+} (hν : ν.IsAddIdempotent) :
    ν.IsDiffuse := by
  rw [isDiffuse_iff_forall_singleton]
  have key : ∀ n : ℕ, ∀ m : ℕ+, m.val = n → ν.setMeasure {m} = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro m hm
      subst hm
      have hidem : ν.setMeasure {m} = (ν.addConv ν).setMeasure {m} := by
        rw [(isAddIdempotent_iff ν).1 hν]
      rw [hidem, setMeasure_def, addConv_apply]
      have hzero : addIntrovert ν (indicatorInfty ({m} : Set ℕ+)) = 0 := by
        ext x
        rw [addIntrovert_apply, FunLike.coe_zero, Pi.zero_apply, ← map_apply, ← setMeasure_def,
          setMeasure_map]
        by_cases hx : m ≤ x
        · have hemp : ((x + ·) ⁻¹' ({m} : Set ℕ+)) = ∅ := by
            ext y
            simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
              iff_false]
            intro hxy
            have hval : x.val + y.val = m.val := congrArg PNat.val hxy
            have hy : 0 < y.val := y.pos
            have hmx : m.val ≤ x.val := hx
            omega
          rw [hemp, setMeasure_empty]
        · push Not at hx
          let k : ℕ+ := ⟨m.val - x.val, Nat.sub_pos_of_lt hx⟩
          have hk_lt : k.val < m.val := Nat.sub_lt m.pos x.pos
          have hsing : ((x + ·) ⁻¹' ({m} : Set ℕ+)) = {k} := by
            ext y
            simp only [Set.mem_preimage, Set.mem_singleton_iff]
            refine ⟨fun hxy ↦ Subtype.ext ?_, fun hyk ↦ Subtype.ext ?_⟩
            · have hval : x.val + y.val = m.val := congrArg PNat.val hxy
              change y.val = m.val - x.val
              omega
            · subst hyk
              have hlt : x.val < m.val := hx
              change x.val + (m.val - x.val) = m.val
              omega
          rw [hsing, ih k.val hk_lt k rfl]
      rw [hzero, map_zero]
  exact fun m ↦ key m.val m rfl

private def pnatOfNatSuccEmb : ℕ ↪ ℕ+ where
  toFun k := ⟨k + 1, Nat.succ_pos k⟩
  inj' a b h := by
    have hv : a + 1 = b + 1 := congrArg PNat.val h
    omega

private def pnatInitialFinset (n : ℕ) : Finset ℕ+ :=
  (Finset.range (n + 1)).map pnatOfNatSuccEmb

private theorem pnatInitialFinset_nonempty (n : ℕ) : (pnatInitialFinset n).Nonempty :=
  ⟨1, Finset.mem_map.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos n), rfl⟩⟩

private theorem card_pnatInitialFinset (n : ℕ) : #(pnatInitialFinset n) = n + 1 := by
  simp [pnatInitialFinset]

/-- Existence of a shift-invariant discrete mean on `ℕ+`, which is simultaneously additively
idempotent and diffuse. -/
theorem exists_shiftInvariant_pnat :
    ∃ ν : DiscreteMean ℕ+, (∀ d : ℕ+, ν.map (· + d) = ν) ∧ ν.IsAddIdempotent ∧ ν.IsDiffuse := by
  let ms : ℕ → DiscreteMean ℕ+ := fun n ↦ finsetUniform (pnatInitialFinset_nonempty n)
  have htend : ∀ (_ : Unit) (f : ℓ^∞(ℕ+, ℝ)),
      Tendsto (fun n : ℕ ↦ (ms n).map (· + (1 : ℕ+)) f - (ms n).map id f) atTop (𝓝 0) := by
    intro _ f
    have hbound : ∀ n : ℕ,
        ‖(ms n).map (· + (1 : ℕ+)) f - (ms n).map id f‖ ≤ (2 * ‖f‖) * ((n : ℝ) + 1)⁻¹ := by
      intro n
      have htel : (ms n).map (· + (1 : ℕ+)) f - (ms n).map id f =
          ((n : ℝ) + 1)⁻¹ * (f (pnatOfNatSuccEmb (n + 1)) - f (pnatOfNatSuccEmb 0)) := by
        rw [map_id, map_apply]
        dsimp only [ms]
        rw [finsetUniform_apply, finsetUniform_apply, card_pnatInitialFinset,
          Nat.cast_add, Nat.cast_one, ← mul_sub]
        congr 1
        rw [pnatInitialFinset, Finset.sum_map, Finset.sum_map]
        have hstep (k : ℕ) :
            lp.compRightInfty (· + (1 : ℕ+)) f (pnatOfNatSuccEmb k) =
              f (pnatOfNatSuccEmb (k + 1)) :=
          lp.compRightInfty_apply (· + (1 : ℕ+)) f (pnatOfNatSuccEmb k)
        simp_rw [hstep]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_range_sub (fun k ↦ f (pnatOfNatSuccEmb k)) (n + 1)
      rw [htel, Real.norm_eq_abs, abs_mul,
        abs_of_pos (inv_pos.2 (by positivity : (0 : ℝ) < (n : ℝ) + 1)), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 (by positivity))
      have h1 := lp.norm_apply_le_norm ENNReal.top_ne_zero f (pnatOfNatSuccEmb (n + 1))
      have h2 := lp.norm_apply_le_norm ENNReal.top_ne_zero f (pnatOfNatSuccEmb 0)
      rw [Real.norm_eq_abs] at h1 h2
      linarith [abs_sub (f (pnatOfNatSuccEmb (n + 1))) (f (pnatOfNatSuccEmb 0))]
    have h0 : Tendsto (fun n : ℕ ↦ (2 * ‖f‖) * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 2 * ‖f‖)).mul
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    exact squeeze_zero_norm hbound h0
  obtain ⟨ν, -, hν1⟩ := exists_mapClusterPt_map_eq
    (g := fun _ : Unit ↦ (· + (1 : ℕ+))) (h := fun _ : Unit ↦ id) htend
  have h1 : ν.map (· + (1 : ℕ+)) = ν := by simpa using hν1 ()
  have hshift_nat : ∀ k : ℕ, ∀ d : ℕ+, d.val = k + 1 → ν.map (· + d) = ν := by
    intro k
    induction k with
    | zero =>
      intro d hd
      have hd1 : d = 1 := Subtype.ext hd
      rwa [hd1]
    | succ k ih =>
      intro d hd
      let d₀ : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
      have hdd : d = d₀ + 1 := Subtype.ext (by change d.val = k + 1 + 1; omega)
      have hcomp : (fun x : ℕ+ ↦ x + d) = (fun x : ℕ+ ↦ x + 1) ∘ (fun x : ℕ+ ↦ x + d₀) := by
        ext x
        simp [hdd, add_assoc]
      rw [hcomp, ← map_comp, ih d₀ rfl, h1]
  have hshift : ∀ d : ℕ+, ν.map (· + d) = ν := fun d ↦
    hshift_nat (d.val - 1) d (Nat.sub_add_cancel d.pos).symm
  have hidem : ν.IsAddIdempotent :=
    isAddIdempotent_of_forall_map_add_left fun d ↦ by
      simpa [add_comm] using hshift d
  exact ⟨ν, hshift, hidem, hidem.isDiffuse_pnat⟩

/-- Existence of a shift-invariant discrete mean on `ℕ`, which is simultaneously additively
idempotent and diffuse. -/
theorem exists_shiftInvariant_nat :
    ∃ ν : DiscreteMean ℕ, (∀ d : ℕ, ν.map (· + d) = ν) ∧ ν.IsAddIdempotent ∧ ν.IsDiffuse := by
  obtain ⟨μ, hμ_shift, -, hμ_diff⟩ := exists_shiftInvariant_pnat
  let ν : DiscreteMean ℕ := μ.map PNat.val
  have hshift : ∀ d : ℕ, ν.map (· + d) = ν := by
    intro d
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp only [add_zero]
      exact ν.map_id'
    · let dp : ℕ+ := ⟨d, hd⟩
      have hcomp : ((· + d) ∘ (PNat.val : ℕ+ → ℕ)) = PNat.val ∘ (· + dp) := rfl
      rw [show ν.map (· + d) = μ.map ((· + d) ∘ PNat.val) from map_comp _ _ _, hcomp,
        ← map_comp, hμ_shift dp]
  have hidem : ν.IsAddIdempotent :=
    isAddIdempotent_of_forall_map_add_left fun d ↦ by
      simpa [add_comm] using hshift d
  have hdiff : ν.IsDiffuse :=
    hμ_diff.map_of_finite_preimage fun y ↦ by
      refine Set.Subsingleton.finite fun a ha b hb ↦ Subtype.ext ?_
      exact ha.trans hb.symm
  exact ⟨ν, hshift, hidem, hdiff⟩

/-- No Dirac evaluation mean `eval x` on `ℕ+` is additively idempotent. -/
theorem not_isAddIdempotent_eval_pnat (x : ℕ+) : ¬ (eval x).IsAddIdempotent := by
  rw [isAddIdempotent_iff]
  intro h
  have h1 := DFunLike.congr_fun h (indicatorInfty {x})
  rw [eval_addConv_eval, eval_apply, eval_apply, indicatorInfty_apply, indicatorInfty_apply] at h1
  have hne : x + x ≠ x := by
    intro heq
    have hv : x.val + x.val = x.val := congrArg PNat.val heq
    have hx := x.pos
    omega
  simp [hne] at h1

end PNatShift

/-! ### 3. Day–Mazur Hahn–Banach `ℓ¹` approximation -/

section DayMazur

variable {ι : Type*} {Y : Type u} {Z : Type v}

private def pushSubSingle [DecidableEq Z] (I : Finset ι) (g : ι → Y → Z) (h : Y → Z) (y : Y) :
    I → lp (fun _ : Z ↦ ℝ) 1 :=
  fun i ↦ lp.single 1 (g i.val y) (1 : ℝ) - lp.single 1 (h y) (1 : ℝ)

/-- **Day–Mazur Hahn–Banach `ℓ¹` approximation theorem**: if `m : lp.DiscreteMean Y` satisfies
`m.map (g i) = m.map h` for all `i ∈ I` (`I : Finset ι`), then for every `ε > 0` there exists a
finitely supported probability distribution `p : Y →₀ ℝ` (`0 ≤ p`, `p.sum (fun _ w ↦ w) = 1`) such
that `‖(g i)_* p - h_* p‖₁ < ε` for all `i ∈ I`. -/
theorem exists_finsupp_map_sub_l1_lt (m : DiscreteMean Y) (I : Finset ι) (g : ι → Y → Z)
    (h : Y → Z) (hm : ∀ i ∈ I, m.map (g i) = m.map h) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Y →₀ ℝ, 0 ≤ p ∧ p.sum (fun _ w ↦ w) = 1 ∧
      ∀ i ∈ I, ∑ z ∈ (p.mapDomain (g i) - p.mapDomain h).support,
        |(p.mapDomain (g i) - p.mapDomain h) z| < ε := by
  classical
  have hcl : (0 : I → lp (fun _ : Z ↦ ℝ) 1) ∈
      closure (convexHull ℝ (Set.range (pushSubSingle I g h))) := by
    by_contra hnot
    obtain ⟨Λ, u, hΛ0, hΛ⟩ :=
      geometric_hahn_banach_point_closed (convex_convexHull ℝ _).closure isClosed_closure hnot
    rw [map_zero] at hΛ0
    let f : I → Z → ℝ := fun i z ↦ Λ (Pi.single i (lp.single 1 z (1 : ℝ)))
    have hf (i : I) (z : Z) : ‖f i z‖ ≤ ‖Λ‖ := by
      simpa [f, Pi.norm_single] using Λ.le_opNorm (Pi.single i (lp.single 1 z (1 : ℝ)))
    have hv (y : Y) : Λ (pushSubSingle I g h y) = ∑ i : I, (f i (g i.val y) - f i (h y)) := by
      conv_lhs => rw [← Finset.univ_sum_single (pushSubSingle I g h y)]
      simp only [pushSubSingle, map_sum, Pi.single_sub, map_sub, Finset.sum_sub_distrib, f]
    let F (i : I) : ℓ^∞(Z, ℝ) := lp.ofForallNormLe (f i) ‖Λ‖ (hf i)
    have h0 :
        m (∑ i : I, (lp.compRightInfty (g i.val) (F i) - lp.compRightInfty h (F i))) = 0 := by
      have hinv (i : I) :
          m (lp.compRightInfty (g i.val) (F i)) = m (lp.compRightInfty h (F i)) := by
        simpa only [map_apply] using DFunLike.congr_fun (hm i.val i.property) (F i)
      simp only [map_sum, map_sub, hinv, sub_self, Finset.sum_const_zero]
    have hpt : u • (1 : ℓ^∞(Y, ℝ)) ≤
        ∑ i : I, (lp.compRightInfty (g i.val) (F i) - lp.compRightInfty h (F i)) :=
      lp.le_def.2 fun y ↦ by
        have hy : u ≤ Λ (pushSubSingle I g h y) :=
          (hΛ _ (subset_closure (subset_convexHull ℝ _ ⟨y, rfl⟩))).le
        rw [hv] at hy
        simpa only [FunLike.coe_smul, FunLike.coe_one, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
          mul_one, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_sub, Pi.sub_apply,
          lp.compRightInfty_apply, lp.ofForallNormLe_apply, F] using hy
    have hu :
        u ≤ m (∑ i : I, (lp.compRightInfty (g i.val) (F i) - lp.compRightInfty h (F i))) := by
      have hm_le := OrderHomClass.mono m hpt
      rwa [map_const] at hm_le
    linarith
  obtain ⟨c, hc, hcε⟩ := Metric.mem_closure_iff.1 hcl ε hε
  rw [dist_zero_left] at hcε
  rw [convexHull_range_eq_exists_affineCombination] at hc
  obtain ⟨s, w, hw0, hw1, rfl⟩ := hc
  rw [affineCombination_eq_linear_combination _ _ _ hw1] at hcε
  let p : Y →₀ ℝ := ∑ y ∈ s, Finsupp.single y (w y)
  have hp0 : 0 ≤ p := fun y ↦ by
    change 0 ≤ FunLike.evalLinearMap ℝ (Y →₀ ℝ) y p
    rw [map_sum]
    refine Finset.sum_nonneg fun x hx ↦ ?_
    by_cases hxy : x = y
    · subst hxy
      simpa using hw0 x hx
    · simp [hxy]
  have hp1 : p.sum (fun _ a ↦ a) = 1 := by
    have hlin : p.sum (fun _ a ↦ a) =
        (Finsupp.lsum ℝ fun _ : Y ↦ LinearMap.id (R := ℝ) (M := ℝ)) p := rfl
    rw [hlin, map_sum]
    simp [← hw1]
  refine ⟨p, hp0, hp1, fun i hi ↦ ?_⟩
  let q : Z →₀ ℝ := p.mapDomain (g i) - p.mapDomain h
  have hcomp (z : Z) : q z = ((∑ y ∈ s, w y • pushSubSingle I g h y) ⟨i, hi⟩) z := by
    let evz : (Z →₀ ℝ) →+ ℝ := ⟨⟨fun r ↦ r z, rfl⟩, fun _ _ ↦ rfl⟩
    have hqz : q z =
        ∑ y ∈ s, (Finsupp.single (g i y) (w y) z - Finsupp.single (h y) (w y) z) := by
      change evz q = _
      simp only [q, p, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single, map_sub, map_sum,
        Finset.sum_sub_distrib]
      rfl
    rw [hqz, Finset.sum_apply, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [pushSubSingle, Pi.smul_apply, FunLike.coe_smul, FunLike.coe_sub, lp.coeFn_single,
      Pi.sub_apply, Pi.single_apply, Finsupp.single_apply, smul_eq_mul, mul_sub, mul_ite, mul_one,
      mul_zero]
  have hsum_eq : ∑ z ∈ q.support, |q z| =
      ‖(∑ y ∈ s, w y • pushSubSingle I g h y) ⟨i, hi⟩‖ := by
    rw [lp.norm_eq_tsum_rpow (by simp)]
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div_one, Real.norm_eq_abs, ← hcomp]
    exact (tsum_eq_sum (s := q.support) fun z hz ↦ by
      rw [Finsupp.notMem_support_iff.1 hz, abs_zero]).symm
  rw [hsum_eq]
  exact (norm_le_pi_norm (∑ y ∈ s, w y • pushSubSingle I g h y) ⟨i, hi⟩).trans_lt hcε

/-- Specialized Day–Mazur `ℓ¹` approximation (`Y = Z`, `h = id`): if `m : lp.DiscreteMean Y` is
invariant under `g i` for every `i ∈ I`, then for every `ε > 0` there exists a finitely supported
probability distribution `p : Y →₀ ℝ` with `‖(g i)_* p - p‖₁ < ε` for all `i ∈ I`. -/
theorem exists_finsupp_map_l1_lt (m : DiscreteMean Y) (I : Finset ι) (g : ι → Y → Y)
    (hm : ∀ i ∈ I, m.map (g i) = m) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Y →₀ ℝ, 0 ≤ p ∧ p.sum (fun _ w ↦ w) = 1 ∧
      ∀ i ∈ I, ∑ y ∈ (p.mapDomain (g i) - p).support, |(p.mapDomain (g i) - p) y| < ε := by
  have hm' : ∀ i ∈ I, m.map (g i) = m.map id := fun i hi ↦ by rw [hm i hi, m.map_id]
  obtain ⟨p, hp0, hp1, hp⟩ := m.exists_finsupp_map_sub_l1_lt I g id hm' hε
  refine ⟨p, hp0, hp1, fun i hi ↦ ?_⟩
  simpa only [Finsupp.mapDomain_id] using hp i hi

end DayMazur

/-! ### 4. Unification of discrete Arens convolution monoids -/

section DiscreteGroupConv

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- Converting `TauCeti.Mean.conv m n` via `ofTauCetiMean` recovers `lp.DiscreteMean.mulConv`. -/
@[simp, grind =]
theorem ofTauCetiMean_conv (m n : TauCeti.Mean G) :
    ofTauCetiMean (m.conv n) = (ofTauCetiMean m).mulConv (ofTauCetiMean n) := by
  ext f
  rw [ofTauCetiMean_apply, TauCeti.Mean.conv_apply, mulConv_apply, ofTauCetiMean_apply]
  congr 1
  ext x
  rw [TauCeti.UCB.coe_discreteAlgEquiv_symm,
    BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete,
    TauCeti.UCB.orbitMean_apply, mulIntrovert_apply, ofTauCetiMean_apply]
  congr 1
  ext y
  simp only [TauCeti.UCB.leftTranslation_apply, inv_inv, TauCeti.UCB.coe_discreteAlgEquiv_symm,
    BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete, lp.compRightInfty_apply]

/-- Converting `lp.DiscreteMean.mulConv μ ν` via `toTauCetiMean` recovers `TauCeti.Mean.conv`. -/
@[simp, grind =]
theorem toTauCetiMean_mulConv (μ ν : DiscreteMean G) :
    toTauCetiMean (μ.mulConv ν) = (toTauCetiMean μ).conv (toTauCetiMean ν) := by
  apply (tauCetiMeanEquiv G).injective
  simp only [tauCetiMeanEquiv_apply]
  rw [ofTauCetiMean_conv]
  simp only [← tauCetiMeanEquiv_apply, ← tauCetiMeanEquiv_symm_apply, Equiv.apply_symm_apply]

/-- `ofTauCetiMean` preserves the Arens convolution monoid identity `1 = eval G 1`. -/
@[simp, grind =]
theorem ofTauCetiMean_one : ofTauCetiMean (1 : TauCeti.Mean G) = (1 : DiscreteMean G) :=
  ofTauCetiMean_eval 1

/-- `toTauCetiMean` preserves the Arens convolution monoid identity `1 = eval 1`. -/
@[simp, grind =]
theorem toTauCetiMean_one : toTauCetiMean (1 : DiscreteMean G) = (1 : TauCeti.Mean G) :=
  toTauCetiMean_eval 1

/-- `ofTauCetiMean` preserves midpoint means. -/
@[simp, grind =]
theorem ofTauCetiMean_midpoint (m n : TauCeti.Mean G) :
    ofTauCetiMean (m.midpoint n) = (ofTauCetiMean m).midpoint (ofTauCetiMean n) := by
  ext f
  simp only [ofTauCetiMean_apply, TauCeti.Mean.midpoint_apply, midpoint_apply]
  ring

/-- `toTauCetiMean` preserves midpoint means. -/
@[simp, grind =]
theorem toTauCetiMean_midpoint (μ ν : DiscreteMean G) :
    toTauCetiMean (μ.midpoint ν) = (toTauCetiMean μ).midpoint (toTauCetiMean ν) := by
  apply (tauCetiMeanEquiv G).injective
  simp only [tauCetiMeanEquiv_apply]
  rw [ofTauCetiMean_midpoint]
  simp only [← tauCetiMeanEquiv_apply, ← tauCetiMeanEquiv_symm_apply, Equiv.apply_symm_apply]

variable (G) in
/-- Canonical monoid isomorphism `(TauCeti.Mean G, conv, eval G 1) ≃* (lp.DiscreteMean G,
mulConv, eval 1)` on any discrete group `G`, uniting the discrete Arens convolution monoids. -/
def tauCetiMeanMulEquiv : TauCeti.Mean G ≃* DiscreteMean G :=
  { tauCetiMeanEquiv G with
    map_mul' := fun m n ↦ by
      simp only [Equiv.toFun_as_coe, tauCetiMeanEquiv_apply, TauCeti.Mean.mul_def, mul_def]
      exact ofTauCetiMean_conv m n }

/-- Underlying equivalence of `lp.DiscreteMean.tauCetiMeanMulEquiv`. -/
@[simp]
theorem toEquiv_tauCetiMeanMulEquiv :
    (tauCetiMeanMulEquiv G : TauCeti.Mean G ≃ DiscreteMean G) = tauCetiMeanEquiv G := (rfl)

/-- Forward evaluation of `lp.DiscreteMean.tauCetiMeanMulEquiv`. -/
@[simp, grind =]
theorem tauCetiMeanMulEquiv_apply (m : TauCeti.Mean G) :
    tauCetiMeanMulEquiv G m = ofTauCetiMean m :=
  tauCetiMeanEquiv_apply m

/-- Backward evaluation of `lp.DiscreteMean.tauCetiMeanMulEquiv`. -/
@[simp, grind =]
theorem tauCetiMeanMulEquiv_symm_apply (μ : DiscreteMean G) :
    (tauCetiMeanMulEquiv G).symm μ = toTauCetiMean μ :=
  tauCetiMeanEquiv_symm_apply μ

end DiscreteGroupConv

end DiscreteMean

end lp
