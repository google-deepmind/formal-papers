module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleGibbs
public import PaperLib.Dynamics.ThermodynamicFormalism.ZeroTempGap.CalibratedSubaction
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Dynamics.BirkhoffSum.Basic

/-!
# Locally Constant Potentials, Pressure Calculus, Cylinder Approximations & Supporting Envelopes

Foundations (under standard Lean axioms) for convex-pressure approximation on one-sided shifts of
finite type
`OneSidedMarkovSpace T`: locally constant potentials and symbolic Hölder regularity, symbolic
pressure calculus and full-shift Birkhoff-sum expansions (using Mathlib's `birkhoffSum` and
`ZeroTempGap.CalibratedSubaction`), monotone cylinder approximations
`cylinderInfApprox`/`cylinderSupApprox`, and supporting-line intercept envelopes
`HasSupportingInterceptsInOn`/`HasSupportingInterceptsIn` with finite piecewise-affine
approximations.

## Main declarations

- Locally constant potentials: `Dynamics.IsLocallyConstantAtLevel`,
  `Dynamics.IsLocallyConstantPotential`, `Dynamics.IsLocallyConstantAtLevel.isOneSidedHolder`,
  `Dynamics.IsLocallyConstantPotential.isOneSidedHolder`,
  `Dynamics.IsLocallyConstantPotential.continuous`.
- Symbolic pressure calculus: `Dynamics.prependFull`,
  `Dynamics.sftTransferOp_iterate_fullRel_eq_sum`,
  `Dynamics.le_sftTopologicalPressure_of_frequently`,
  `Dynamics.sftTopologicalPressure_le_of_eventually`, `Dynamics.sftTopologicalPressure_mono`,
  `Dynamics.sftTopologicalPressure_add_const`, `Dynamics.abs_sftTopologicalPressure_sub_le`,
  `Dynamics.abs_sftTopologicalPressure_smul_sub_le`.
- Monotone cylinder approximations: `Dynamics.cylinderInfApprox`, `Dynamics.cylinderSupApprox`,
  `Dynamics.isLocallyConstantAtLevel_cylinderInfApprox`,
  `Dynamics.isLocallyConstantAtLevel_cylinderSupApprox`,
  `Dynamics.abs_sub_cylinderInfApprox_le_of_isOneSidedHolder`,
  `Dynamics.abs_sub_cylinderSupApprox_le_of_isOneSidedHolder`,
  `Dynamics.sftTopologicalPressure_cylinderInfApprox_mono`,
  `Dynamics.sftTopologicalPressure_cylinderSupApprox_anti`,
  `Dynamics.abs_sftTopologicalPressure_cylinderInfApprox_sub_le`,
  `Dynamics.tendsto_sftTopologicalPressure_cylinderInfApprox`,
  `Dynamics.tendsto_sftTopologicalPressure_cylinderSupApprox`.
- Supporting-line intercept envelopes: `Dynamics.HasSupportingInterceptsInOn`,
  `Dynamics.HasSupportingInterceptsIn`, `Dynamics.HasSupportingInterceptsInOn.convexOn`,
  `Dynamics.HasSupportingInterceptsInOn.continuousOn_of_isOpen`,
  `Dynamics.exists_finset_affine_approx_of_hasSupportingInterceptsInOn`.

## References

* Liangang Ma, Mark Pollicott, *Rigidity of pressures of H\"older potentials and the fitting of
  analytic functions via them*, arXiv:2210.16794 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Set Topology

namespace Dynamics

/-! ### 1. Locally Constant Potentials on `OneSidedMarkovSpace T` -/

section LocallyConstant
variable {A : Type*} {T : A → A → Prop} {m m' : ℕ} {φ ψ : OneSidedMarkovSpace T → ℝ}

/-- `φ` is locally constant at level `m` if `φ x = φ y` whenever `OneSidedAgreesUpTo m x y`. -/
def IsLocallyConstantAtLevel (T : A → A → Prop) (m : ℕ) (φ : OneSidedMarkovSpace T → ℝ) : Prop :=
  ∀ x y : OneSidedMarkovSpace T, OneSidedAgreesUpTo m x y → φ x = φ y

lemma isLocallyConstantAtLevel_def (T : A → A → Prop) (m : ℕ) (φ : OneSidedMarkovSpace T → ℝ) :
    IsLocallyConstantAtLevel T m φ =
      ∀ x y : OneSidedMarkovSpace T, OneSidedAgreesUpTo m x y → φ x = φ y := rfl

@[simp, grind =] lemma isLocallyConstantAtLevel_iff :
    IsLocallyConstantAtLevel T m φ ↔
      ∀ x y : OneSidedMarkovSpace T, OneSidedAgreesUpTo m x y → φ x = φ y := Iff.rfl

/-- `φ` is locally constant if it is locally constant at some finite cylinder level `m`. -/
def IsLocallyConstantPotential (T : A → A → Prop) (φ : OneSidedMarkovSpace T → ℝ) : Prop :=
  ∃ m : ℕ, IsLocallyConstantAtLevel T m φ

lemma isLocallyConstantPotential_def (T : A → A → Prop) (φ : OneSidedMarkovSpace T → ℝ) :
    IsLocallyConstantPotential T φ = ∃ m : ℕ, IsLocallyConstantAtLevel T m φ := rfl

@[simp, grind =] lemma isLocallyConstantPotential_iff :
    IsLocallyConstantPotential T φ ↔ ∃ m : ℕ, IsLocallyConstantAtLevel T m φ := Iff.rfl

/-- Monotonicity of `IsLocallyConstantAtLevel` in `m`. -/
theorem IsLocallyConstantAtLevel.mono (hφ : IsLocallyConstantAtLevel T m φ) (hle : m ≤ m') :
    IsLocallyConstantAtLevel T m' φ := fun x y hxy ↦ hφ x y fun k hk ↦ hxy k (lt_of_lt_of_le hk hle)

/-- Every level-`m` locally constant potential is locally constant. -/
theorem IsLocallyConstantAtLevel.isLocallyConstantPotential
    (hφ : IsLocallyConstantAtLevel T m φ) : IsLocallyConstantPotential T φ := ⟨m, hφ⟩

/-- Constant potentials are locally constant at every level `m`. -/
theorem isLocallyConstantAtLevel_const (T : A → A → Prop) (m : ℕ) (c : ℝ) :
    IsLocallyConstantAtLevel T m (fun _ ↦ c) := fun _ _ _ ↦ rfl

/-- The zero potential is locally constant at every level `m`. -/
theorem isLocallyConstantAtLevel_zero (T : A → A → Prop) (m : ℕ) :
    IsLocallyConstantAtLevel T m 0 := isLocallyConstantAtLevel_const T m 0

/-- Constant potentials are locally constant. -/
theorem isLocallyConstantPotential_const (T : A → A → Prop) (c : ℝ) :
    IsLocallyConstantPotential T (fun _ ↦ c) := ⟨0, isLocallyConstantAtLevel_const T 0 c⟩

/-- The zero potential is locally constant. -/
theorem isLocallyConstantPotential_zero (T : A → A → Prop) :
    IsLocallyConstantPotential T 0 := isLocallyConstantPotential_const T 0

/-- Addition preserves `IsLocallyConstantAtLevel`. -/
theorem IsLocallyConstantAtLevel.add (hφ : IsLocallyConstantAtLevel T m φ)
    (hψ : IsLocallyConstantAtLevel T m ψ) : IsLocallyConstantAtLevel T m (φ + ψ) :=
  fun x y hxy ↦ by simp only [Pi.add_apply, hφ x y hxy, hψ x y hxy]

/-- Scalar multiplication preserves `IsLocallyConstantAtLevel`. -/
theorem IsLocallyConstantAtLevel.smul (c : ℝ) (hφ : IsLocallyConstantAtLevel T m φ) :
    IsLocallyConstantAtLevel T m (c • φ) := fun x y hxy ↦ by simp only [Pi.smul_apply, hφ x y hxy]

/-- Negation preserves `IsLocallyConstantAtLevel`. -/
theorem IsLocallyConstantAtLevel.neg (hφ : IsLocallyConstantAtLevel T m φ) :
    IsLocallyConstantAtLevel T m (-φ) := fun x y hxy ↦ by simp only [Pi.neg_apply, hφ x y hxy]

/-- Subtraction preserves `IsLocallyConstantAtLevel`. -/
theorem IsLocallyConstantAtLevel.sub (hφ : IsLocallyConstantAtLevel T m φ)
    (hψ : IsLocallyConstantAtLevel T m ψ) : IsLocallyConstantAtLevel T m (φ - ψ) :=
  fun x y hxy ↦ by simp only [Pi.sub_apply, hφ x y hxy, hψ x y hxy]

/-- Addition preserves `IsLocallyConstantPotential`. -/
theorem IsLocallyConstantPotential.add (hφ : IsLocallyConstantPotential T φ)
    (hψ : IsLocallyConstantPotential T ψ) : IsLocallyConstantPotential T (φ + ψ) := by
  obtain ⟨m₁, hm₁⟩ := hφ; obtain ⟨m₂, hm₂⟩ := hψ
  exact ⟨max m₁ m₂, (hm₁.mono (le_max_left _ _)).add (hm₂.mono (le_max_right _ _))⟩

/-- Scalar multiplication preserves `IsLocallyConstantPotential`. -/
theorem IsLocallyConstantPotential.smul (c : ℝ) (hφ : IsLocallyConstantPotential T φ) :
    IsLocallyConstantPotential T (c • φ) := by obtain ⟨m, hm⟩ := hφ; exact ⟨m, hm.smul c⟩

/-- Negation preserves `IsLocallyConstantPotential`. -/
theorem IsLocallyConstantPotential.neg (hφ : IsLocallyConstantPotential T φ) :
    IsLocallyConstantPotential T (-φ) := by obtain ⟨m, hm⟩ := hφ; exact ⟨m, hm.neg⟩

/-- Subtraction preserves `IsLocallyConstantPotential`. -/
theorem IsLocallyConstantPotential.sub (hφ : IsLocallyConstantPotential T φ)
    (hψ : IsLocallyConstantPotential T ψ) : IsLocallyConstantPotential T (φ - ψ) := by
  obtain ⟨m₁, hm₁⟩ := hφ; obtain ⟨m₂, hm₂⟩ := hψ
  exact ⟨max m₁ m₂, (hm₁.mono (le_max_left _ _)).sub (hm₂.mono (le_max_right _ _))⟩

/-- Any function factored through the length-`m` prefix is locally constant at level `m`. -/
theorem isLocallyConstantAtLevel_of_word (T : A → A → Prop) (m : ℕ) (f : (Fin m → A) → ℝ) :
    IsLocallyConstantAtLevel T m (fun x ↦ f fun i : Fin m ↦ x.val i.val) :=
  fun _ _ hxy ↦ congrArg f (funext fun i ↦ hxy i.val i.isLt)

/-- Over a finite alphabet, every level-`m` locally constant potential is uniformly bounded. -/
theorem IsLocallyConstantAtLevel.bddAbove_abs [Finite A] (hφ : IsLocallyConstantAtLevel T m φ) :
    BddAbove (Set.range fun x : OneSidedMarkovSpace T ↦ |φ x|) := by
  classical
  cases nonempty_fintype A
  let g : (Fin m → A) → ℝ := fun w ↦
    if h : ∃ y : OneSidedMarkovSpace T, ∀ i : Fin m, y.val i.val = w i then |φ h.choose| else 0
  refine ⟨∑ w : Fin m → A, g w, fun _ ⟨x, hr⟩ ↦ hr ▸ ?_⟩
  have hex : ∃ y : OneSidedMarkovSpace T, ∀ i : Fin m, y.val i.val = x.val i.val := ⟨x, fun _ ↦ rfl⟩
  have hgx : g (fun i ↦ x.val i.val) = |φ x| := by
    simp only [g, dite_eq_left hex]
    exact congrArg abs (hφ hex.choose x fun k hk ↦ hex.choose_spec ⟨k, hk⟩)
  dsimp only; rw [← hgx]
  exact single_le_sum (fun w _ ↦ by dsimp only [g]; split_ifs <;> positivity) (mem_univ _)

/-- Over a finite alphabet, every level-`m` locally constant potential is `ρ`-Hölder for `ρ > 0`. -/
theorem IsLocallyConstantAtLevel.isOneSidedHolder [Finite A]
    (hφ : IsLocallyConstantAtLevel T m φ) {ρ : ℝ} (hρ : 0 < ρ) : IsOneSidedHolder ρ φ := by
  have hsup := hφ.bddAbove_abs
  refine ⟨hρ, hsup, ⟨2 * oneSidedSupNorm φ / min 1 (ρ ^ m), fun _ ⟨k, hr⟩ ↦ hr ▸ ?_⟩⟩
  dsimp only; by_cases hk : m ≤ k
  · have hvar0 : oneSidedVar k φ = 0 := le_antisymm (Real.sSup_le (fun _ ⟨x, y, hxy, hr'⟩ ↦ by
      rw [hr', hφ x y fun i hi ↦ hxy i (lt_of_lt_of_le hi hk), sub_self, abs_zero]) le_rfl)
      (oneSidedVar_nonneg k φ)
    rw [hvar0, zero_div]
    exact div_nonneg (mul_nonneg zero_le_two (oneSidedSupNorm_nonneg φ))
      (le_min zero_le_one (pow_nonneg hρ.le m))
  · have hvar_le : oneSidedVar k φ ≤ 2 * oneSidedSupNorm φ :=
      Real.sSup_le (fun _ ⟨x, y, _, hr'⟩ ↦ hr' ▸ (abs_sub (φ x) (φ y)).trans (by
        have := le_csSup hsup ⟨x, rfl⟩; have := le_csSup hsup ⟨y, rfl⟩
        dsimp only [oneSidedSupNorm_def]; linarith))
        (mul_nonneg zero_le_two (oneSidedSupNorm_nonneg φ))
    refine div_le_div₀ (mul_nonneg zero_le_two (oneSidedSupNorm_nonneg φ)) hvar_le
      (lt_min zero_lt_one (pow_pos hρ m)) ?_
    rcases le_or_gt 1 ρ with h1 | h1
    · exact (min_le_left _ _).trans (one_le_pow₀ h1)
    · exact (min_le_right _ _).trans (pow_le_pow_of_le_one hρ.le h1.le (Nat.lt_of_not_ge hk).le)

/-- Over a finite alphabet, every locally constant potential is `ρ`-Hölder for every `ρ > 0`. -/
theorem IsLocallyConstantPotential.isOneSidedHolder [Finite A]
    (hφ : IsLocallyConstantPotential T φ) {ρ : ℝ} (hρ : 0 < ρ) : IsOneSidedHolder ρ φ := by
  obtain ⟨m, hm⟩ := hφ; exact hm.isOneSidedHolder hρ

/-- Over a finite discrete alphabet, every locally constant potential is continuous. -/
theorem IsLocallyConstantPotential.continuous [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    (hφ : IsLocallyConstantPotential T φ) : Continuous φ :=
  (hφ.isOneSidedHolder (by norm_num : (0 : ℝ) < 1 / 2)).continuous (by norm_num)
end LocallyConstant

/-! ### 2. standard Lean axioms Calculus for `sftTopologicalPressure` and Full-Shift Birkhoff
Sums -/

section PressureCalculus
variable {A : Type*}

/-- Prepending a finite word `w : Fin L → A` to a full-shift sequence `x`. -/
def prependFull {L : ℕ} (w : Fin L → A) (x : OneSidedMarkovSpace (FullRel A)) :
    OneSidedMarkovSpace (FullRel A) :=
  ⟨fun k ↦ if hk : k < L then w ⟨k, hk⟩ else x.val (k - L), fun _ ↦ trivial⟩

lemma prependFull_def {L : ℕ} (w : Fin L → A) (x : OneSidedMarkovSpace (FullRel A)) :
    prependFull w x =
      ⟨fun k ↦ if hk : k < L then w ⟨k, hk⟩ else x.val (k - L), fun _ ↦ trivial⟩ := rfl

@[simp, grind =] lemma prependFull_val_apply {L : ℕ} (w : Fin L → A)
    (x : OneSidedMarkovSpace (FullRel A)) (k : ℕ) :
    (prependFull w x).val k = if hk : k < L then w ⟨k, hk⟩ else x.val (k - L) := rfl

private lemma shift_iterate_prependFull {L : ℕ} (w : Fin L → A)
    (x : OneSidedMarkovSpace (FullRel A)) :
    (oneSidedMarkovShift (FullRel A))^[L] (prependFull w x) = x :=
  Subtype.ext (funext fun k ↦ by
    rw [oneSidedMarkovShift_iterate_val_apply, prependFull_val_apply, dite_eq_right (by omega)]
    simp)

private lemma prependFull_snoc {L : ℕ} (u : Fin L → A) (a : A)
    (x : OneSidedMarkovSpace (FullRel A)) :
    prependFull (Fin.snoc u a) x =
      prependFull u (oneSidedMarkovCons a x ((fullRel_iff _ _).mpr trivial)) := by
  refine Subtype.ext (funext fun k ↦ ?_); simp only [prependFull_val_apply]
  by_cases hk : k < L
  · rw [dite_eq_left (Nat.lt_succ_of_lt hk), dite_eq_left hk]
    exact Fin.snoc_castSucc (α := fun _ ↦ A) a u ⟨k, hk⟩
  · by_cases hkL : k = L
    · rw [hkL, dite_eq_left (Nat.lt_succ_self L), dite_eq_right (lt_irrefl L), Nat.sub_self,
        oneSidedMarkovCons_val_zero]; exact Fin.snoc_last (α := fun _ ↦ A) a u
    · rw [dite_eq_right (by omega : ¬ k < L + 1), dite_eq_right hk,
        show k - L = (k - (L + 1)) + 1 by omega, oneSidedMarkovCons_val_succ]

/-- Exact finite-word Birkhoff-sum expansion of `(sftTransferOp (FullRel A) ψ)^[L] 1`. -/
theorem sftTransferOp_iterate_fullRel_eq_sum [Fintype A]
    (ψ : OneSidedMarkovSpace (FullRel A) → ℝ) (L : ℕ) (x : OneSidedMarkovSpace (FullRel A)) :
    (sftTransferOp (FullRel A) ψ)^[L] (fun _ ↦ 1) x =
      ∑ w : Fin L → A,
        Real.exp (birkhoffSum (oneSidedMarkovShift (FullRel A)) ψ L (prependFull w x)) := by
  classical
  induction L generalizing x with
  | zero => simp
  | succ L ih =>
    rw [Function.iterate_succ_apply', sftTransferOp_def]
    have hstep :
        (∑ a : A, if h : FullRel A a (x.val 0) then Real.exp (ψ (oneSidedMarkovCons a x h)) *
          (sftTransferOp (FullRel A) ψ)^[L] (fun _ ↦ 1) (oneSidedMarkovCons a x h) else 0) =
        ∑ a : A, ∑ u : Fin L → A, Real.exp
          (birkhoffSum (oneSidedMarkovShift (FullRel A)) ψ (L + 1)
            (prependFull (Fin.snoc u a) x)) := by
      refine sum_congr rfl fun a _ ↦ ?_
      rw [dite_eq_left ((fullRel_iff _ _).mpr trivial), ih, mul_sum]
      refine sum_congr rfl fun u _ ↦ ?_
      rw [← Real.exp_add, birkhoffSum_succ_apply, prependFull_snoc, shift_iterate_prependFull,
        add_comm]
    rw [hstep, ← sum_product']
    let e : (A × (Fin L → A)) ≃ (Fin (L + 1) → A) :=
      { toFun := fun p ↦ Fin.snoc p.2 p.1, invFun := fun w ↦ (w (Fin.last L), Fin.init w)
        left_inv := fun ⟨a, u⟩ ↦ Prod.ext (Fin.snoc_last (α := fun _ ↦ A) a u)
          (funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ A) a u i)
        right_inv := fun w ↦ Fin.snoc_init_self w }
    exact Fintype.sum_equiv e _ _ fun ⟨_, _⟩ ↦ rfl

private lemma abs_le_of_bounds {T : A → A → Prop} {ψ : OneSidedMarkovSpace T → ℝ} {L B : ℝ}
    (hL : ∀ y, L ≤ ψ y) (hB : ∀ y, ψ y ≤ B) (y : OneSidedMarkovSpace T) :
    |ψ y| ≤ max |L| |B| :=
  abs_le.mpr ⟨(neg_le_neg (le_max_left |L| |B|)).trans ((neg_abs_le L).trans (hL y)),
    (hB y).trans ((le_abs_self B).trans (le_max_right |L| |B|))⟩

section GeneralSFTCalculus
variable [Fintype A] {T : A → A → Prop}

/-- Lower bound for `sftTopologicalPressure` from a cofinal sequence of partition-sum ratios. -/
theorem le_sftTopologicalPressure_of_frequently [Nonempty (OneSidedMarkovSpace T)]
    {ψ : OneSidedMarkovSpace T → ℝ} {L₀ B L : ℝ}
    (hL₀ : ∀ y, L₀ ≤ ψ y) (hB : ∀ y, ψ y ≤ B)
    (hfreq : ∀ N : ℕ, ∃ n ≥ max N 1, L ≤ Real.log (sftPartitionSum T ψ n) / (n : ℝ)) :
    L ≤ sftTopologicalPressure T ψ :=
  isClosed_Ici.mem_of_frequently_of_tendsto
    (frequently_atTop.mpr fun N ↦ by
      obtain ⟨n, hn, hLn⟩ := hfreq N
      exact ⟨n, (le_max_left N 1).trans hn, hLn⟩)
    (tendsto_log_sftPartitionSum_div (abs_le_of_bounds hL₀ hB))

/-- Upper bound for `sftTopologicalPressure` from an eventual upper bound on partition-sum
ratios. -/
theorem sftTopologicalPressure_le_of_eventually [Nonempty (OneSidedMarkovSpace T)]
    {ψ : OneSidedMarkovSpace T → ℝ} {L B U : ℝ}
    (hL : ∀ y, L ≤ ψ y) (hB : ∀ y, ψ y ≤ B)
    (hevt : ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀, Real.log (sftPartitionSum T ψ n) / (n : ℝ) ≤ U) :
    sftTopologicalPressure T ψ ≤ U := by
  obtain ⟨N₀, _, hle⟩ := hevt
  exact le_of_tendsto (tendsto_log_sftPartitionSum_div (abs_le_of_bounds hL hB))
    (eventually_atTop.mpr ⟨N₀, hle⟩)

/-- Monotonicity of `sftTopologicalPressure` for bounded potentials on a nonempty SFT. -/
theorem sftTopologicalPressure_mono [Nonempty (OneSidedMarkovSpace T)]
    {ψ₁ ψ₂ : OneSidedMarkovSpace T → ℝ} {L₁ B₂ : ℝ}
    (hL₁ : ∀ y, L₁ ≤ ψ₁ y) (hB₂ : ∀ y, ψ₂ y ≤ B₂) (hle : ∀ y, ψ₁ y ≤ ψ₂ y) :
    sftTopologicalPressure T ψ₁ ≤ sftTopologicalPressure T ψ₂ :=
  sftTopologicalPressure_mono_of_abs_le
    (abs_le_of_bounds hL₁ fun y ↦ (hle y).trans (hB₂ y))
    (abs_le_of_bounds (fun y ↦ (hL₁ y).trans (hle y)) hB₂) hle

/-- Adding a constant `c` shifts `sftTopologicalPressure` by `c`. -/
theorem sftTopologicalPressure_add_const [Nonempty (OneSidedMarkovSpace T)]
    {ψ : OneSidedMarkovSpace T → ℝ} {L B : ℝ}
    (hL : ∀ y, L ≤ ψ y) (hB : ∀ y, ψ y ≤ B) (c : ℝ) :
    sftTopologicalPressure T (fun y ↦ ψ y + c) = sftTopologicalPressure T ψ + c :=
  sftTopologicalPressure_add_const_of_abs_le (abs_le_of_bounds hL hB) c

/-- Uniform `1`-Lipschitz continuity of `sftTopologicalPressure` in the supremum norm. -/
theorem abs_sftTopologicalPressure_sub_le [Nonempty (OneSidedMarkovSpace T)]
    {ψ₁ ψ₂ : OneSidedMarkovSpace T → ℝ} {L₁ B₁ L₂ B₂ δ : ℝ}
    (hL₁ : ∀ y, L₁ ≤ ψ₁ y) (hB₁ : ∀ y, ψ₁ y ≤ B₁)
    (hL₂ : ∀ y, L₂ ≤ ψ₂ y) (hB₂ : ∀ y, ψ₂ y ≤ B₂) (hδ : ∀ y, |ψ₁ y - ψ₂ y| ≤ δ) :
    |sftTopologicalPressure T ψ₁ - sftTopologicalPressure T ψ₂| ≤ δ := by
  have h1 : sftTopologicalPressure T ψ₁ ≤ sftTopologicalPressure T ψ₂ + δ := by
    rw [← sftTopologicalPressure_add_const hL₂ hB₂ δ]
    exact sftTopologicalPressure_mono hL₁ (fun y ↦ add_le_add (hB₂ y) le_rfl)
      fun y ↦ by linarith [(abs_le.mp (hδ y)).2]
  have h2 : sftTopologicalPressure T ψ₂ ≤ sftTopologicalPressure T ψ₁ + δ := by
    rw [← sftTopologicalPressure_add_const hL₁ hB₁ δ]
    exact sftTopologicalPressure_mono hL₂ (fun y ↦ add_le_add (hB₁ y) le_rfl)
      fun y ↦ by linarith [(abs_le.mp (hδ y)).1]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform perturbation bound `|P(t • φ₁) - P(t • φ₂)| ≤ |t| * δ` when `|φ₁ - φ₂| ≤ δ`. -/
theorem abs_sftTopologicalPressure_smul_sub_le [Nonempty (OneSidedMarkovSpace T)]
    {φ₁ φ₂ : OneSidedMarkovSpace T → ℝ} {B₁ B₂ δ : ℝ}
    (hB₁ : ∀ y, |φ₁ y| ≤ B₁) (hB₂ : ∀ y, |φ₂ y| ≤ B₂) (hδ : ∀ y, |φ₁ y - φ₂ y| ≤ δ) (t : ℝ) :
    |sftTopologicalPressure T (t • φ₁) - sftTopologicalPressure T (t • φ₂)| ≤ |t| * δ := by
  have h1 (y) := abs_le.mp (show |(t • φ₁) y| ≤ |t| * B₁ by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hB₁ y) (abs_nonneg t))
  have h2 (y) := abs_le.mp (show |(t • φ₂) y| ≤ |t| * B₂ by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hB₂ y) (abs_nonneg t))
  exact abs_sftTopologicalPressure_sub_le (fun y ↦ (h1 y).1) (fun y ↦ (h1 y).2)
    (fun y ↦ (h2 y).1) (fun y ↦ (h2 y).2) fun y ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (hδ y) (abs_nonneg t)
end GeneralSFTCalculus
end PressureCalculus

/-! ### 3. Monotone Cylinder Approximations (`cylinderInfApprox`, `cylinderSupApprox`) -/

section CylinderApproximations
variable {A : Type*} {T : A → A → Prop}

/-- Lower level-`n` cylinder approximation `φ_{n,-}(x) = inf {φ(y) | OneSidedAgreesUpTo n y x}`. -/
noncomputable def cylinderInfApprox (T : A → A → Prop) (φ : OneSidedMarkovSpace T → ℝ) (n : ℕ)
    (x : OneSidedMarkovSpace T) : ℝ :=
  sInf (φ '' {y : OneSidedMarkovSpace T | OneSidedAgreesUpTo n y x})

lemma cylinderInfApprox_def (T : A → A → Prop) (φ : OneSidedMarkovSpace T → ℝ) (n : ℕ)
    (x : OneSidedMarkovSpace T) :
    cylinderInfApprox T φ n x =
      sInf (φ '' {y : OneSidedMarkovSpace T | OneSidedAgreesUpTo n y x}) := rfl

/-- Upper level-`n` cylinder approximation `φ_{n,+}(x) = sup {φ(y) | OneSidedAgreesUpTo n y x}`. -/
noncomputable def cylinderSupApprox (T : A → A → Prop) (φ : OneSidedMarkovSpace T → ℝ) (n : ℕ)
    (x : OneSidedMarkovSpace T) : ℝ :=
  sSup (φ '' {y : OneSidedMarkovSpace T | OneSidedAgreesUpTo n y x})

lemma cylinderSupApprox_def (T : A → A → Prop) (φ : OneSidedMarkovSpace T → ℝ) (n : ℕ)
    (x : OneSidedMarkovSpace T) :
    cylinderSupApprox T φ n x =
      sSup (φ '' {y : OneSidedMarkovSpace T | OneSidedAgreesUpTo n y x}) := rfl

private lemma cylinderSet_eq {n : ℕ} {x₁ x₂ : OneSidedMarkovSpace T}
    (h : OneSidedAgreesUpTo n x₁ x₂) :
    {y : OneSidedMarkovSpace T | OneSidedAgreesUpTo n y x₁} =
      {y : OneSidedMarkovSpace T | OneSidedAgreesUpTo n y x₂} := by
  ext y; exact ⟨fun hy k hk ↦ (hy k hk).trans (h k hk), fun hy k hk ↦ (hy k hk).trans (h k hk).symm⟩

/-- `cylinderInfApprox T φ n` is locally constant at level `n`. -/
theorem isLocallyConstantAtLevel_cylinderInfApprox (T : A → A → Prop)
    (φ : OneSidedMarkovSpace T → ℝ) (n : ℕ) :
    IsLocallyConstantAtLevel T n (cylinderInfApprox T φ n) :=
  fun _ _ h ↦ by rw [cylinderInfApprox_def, cylinderInfApprox_def, cylinderSet_eq h]

/-- `cylinderSupApprox T φ n` is locally constant at level `n`. -/
theorem isLocallyConstantAtLevel_cylinderSupApprox (T : A → A → Prop)
    (φ : OneSidedMarkovSpace T → ℝ) (n : ℕ) :
    IsLocallyConstantAtLevel T n (cylinderSupApprox T φ n) :=
  fun _ _ h ↦ by rw [cylinderSupApprox_def, cylinderSupApprox_def, cylinderSet_eq h]

/-- `cylinderInfApprox T φ n x ≤ φ x` whenever `φ` is bounded below. -/
theorem cylinderInfApprox_le_self {φ : OneSidedMarkovSpace T → ℝ}
    (hbdd : BddBelow (Set.range φ)) (n : ℕ) (x : OneSidedMarkovSpace T) :
    cylinderInfApprox T φ n x ≤ φ x :=
  csInf_le (hbdd.mono (image_subset_range _ _)) ⟨x, fun _ _ ↦ rfl, rfl⟩

/-- `φ x ≤ cylinderSupApprox T φ n x` whenever `φ` is bounded above. -/
theorem self_le_cylinderSupApprox {φ : OneSidedMarkovSpace T → ℝ}
    (hbdd : BddAbove (Set.range φ)) (n : ℕ) (x : OneSidedMarkovSpace T) :
    φ x ≤ cylinderSupApprox T φ n x :=
  le_csSup (hbdd.mono (image_subset_range _ _)) ⟨x, fun _ _ ↦ rfl, rfl⟩

/-- `cylinderInfApprox T φ n` is monotone increasing in `n`. -/
theorem cylinderInfApprox_mono {φ : OneSidedMarkovSpace T → ℝ}
    (hbdd : BddBelow (Set.range φ)) {m n : ℕ} (hmn : m ≤ n) (x : OneSidedMarkovSpace T) :
    cylinderInfApprox T φ m x ≤ cylinderInfApprox T φ n x :=
  csInf_le_csInf (hbdd.mono (image_subset_range _ _)) ⟨φ x, ⟨x, fun _ _ ↦ rfl, rfl⟩⟩
    (image_mono fun _ hy k hk ↦ hy k (lt_of_lt_of_le hk hmn))

/-- `cylinderSupApprox T φ n` is antitone decreasing in `n`. -/
theorem cylinderSupApprox_anti {φ : OneSidedMarkovSpace T → ℝ}
    (hbdd : BddAbove (Set.range φ)) {m n : ℕ} (hmn : m ≤ n) (x : OneSidedMarkovSpace T) :
    cylinderSupApprox T φ n x ≤ cylinderSupApprox T φ m x :=
  csSup_le_csSup (hbdd.mono (image_subset_range _ _)) ⟨φ x, ⟨x, fun _ _ ↦ rfl, rfl⟩⟩
    (image_mono fun _ hy k hk ↦ hy k (lt_of_lt_of_le hk hmn))

private lemma abs_cylinderApprox_le {φ : OneSidedMarkovSpace T → ℝ} {B : ℝ} (hB : ∀ y, |φ y| ≤ B)
    (n : ℕ) (y : OneSidedMarkovSpace T) :
    |cylinderInfApprox T φ n y| ≤ B ∧ |cylinderSupApprox T φ n y| ≤ B := by
  have hlo : BddBelow (Set.range φ) := ⟨-B, fun _ ⟨z, hr⟩ ↦ hr ▸ (abs_le.mp (hB z)).1⟩
  have hhi : BddAbove (Set.range φ) := ⟨B, fun _ ⟨z, hr⟩ ↦ hr ▸ (abs_le.mp (hB z)).2⟩
  exact ⟨abs_le.mpr ⟨le_csInf ⟨φ y, ⟨y, fun _ _ ↦ rfl, rfl⟩⟩ fun _ ⟨z, _, hr⟩ ↦
      hr ▸ (abs_le.mp (hB z)).1, (cylinderInfApprox_le_self hlo n y).trans (abs_le.mp (hB y)).2⟩,
    abs_le.mpr ⟨((abs_le.mp (hB y)).1).trans (self_le_cylinderSupApprox hhi n y),
      csSup_le ⟨φ y, ⟨y, fun _ _ ↦ rfl, rfl⟩⟩ fun _ ⟨z, _, hr⟩ ↦ hr ▸ (abs_le.mp (hB z)).2⟩⟩

/-- Uniform error bound `|φ x - cylinderInfApprox T φ n x| ≤ |φ|_ρ * ρ ^ n` for `ρ`-Hölder `φ`. -/
theorem abs_sub_cylinderInfApprox_le_of_isOneSidedHolder {ρ : ℝ} {φ : OneSidedMarkovSpace T → ℝ}
    (hφ : IsOneSidedHolder ρ φ) (n : ℕ) (x : OneSidedMarkovSpace T) :
    |φ x - cylinderInfApprox T φ n x| ≤ oneSidedHolderSeminorm ρ φ * ρ ^ n := by
  have hbdd : BddBelow (Set.range φ) :=
    ⟨-oneSidedSupNorm φ, fun _ ⟨y, hr⟩ ↦ hr ▸ (abs_le.mp (abs_apply_le_oneSidedSupNorm hφ y)).1⟩
  rw [abs_of_nonneg (sub_nonneg.mpr (cylinderInfApprox_le_self hbdd n x))]
  have hlow : φ x - oneSidedHolderSeminorm ρ φ * ρ ^ n ≤ cylinderInfApprox T φ n x :=
    le_csInf ⟨φ x, ⟨x, fun _ _ ↦ rfl, rfl⟩⟩ fun _ ⟨y, hy, hr⟩ ↦
      hr ▸ by linarith [(abs_le.mp (abs_sub_le_oneSidedHolderSeminorm_mul_pow hφ hy)).1]
  linarith

/-- Uniform error bound `|cylinderSupApprox T φ n x - φ x| ≤ |φ|_ρ * ρ ^ n` for `ρ`-Hölder `φ`. -/
theorem abs_sub_cylinderSupApprox_le_of_isOneSidedHolder {ρ : ℝ} {φ : OneSidedMarkovSpace T → ℝ}
    (hφ : IsOneSidedHolder ρ φ) (n : ℕ) (x : OneSidedMarkovSpace T) :
    |cylinderSupApprox T φ n x - φ x| ≤ oneSidedHolderSeminorm ρ φ * ρ ^ n := by
  have hbdd : BddAbove (Set.range φ) :=
    ⟨oneSidedSupNorm φ, fun _ ⟨y, hr⟩ ↦ hr ▸ (abs_le.mp (abs_apply_le_oneSidedSupNorm hφ y)).2⟩
  rw [abs_of_nonneg (sub_nonneg.mpr (self_le_cylinderSupApprox hbdd n x))]
  have hhi : cylinderSupApprox T φ n x ≤ φ x + oneSidedHolderSeminorm ρ φ * ρ ^ n :=
    csSup_le ⟨φ x, ⟨x, fun _ _ ↦ rfl, rfl⟩⟩ fun _ ⟨y, hy, hr⟩ ↦
      hr ▸ by linarith [(abs_le.mp (abs_sub_le_oneSidedHolderSeminorm_mul_pow hφ hy)).2]
  linarith

private lemma exists_level_uniform_osc_of_continuous [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] {φ : OneSidedMarkovSpace T → ℝ} (hφ : Continuous φ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ N : ℕ, ∀ x y : OneSidedMarkovSpace T, OneSidedAgreesUpTo N x y → |φ x - φ y| ≤ ε := by
  have hcyl_open (x : OneSidedMarkovSpace T) (N : ℕ) :
      IsOpen {y : OneSidedMarkovSpace T | OneSidedAgreesUpTo N y x} := by
    rw [show {y : OneSidedMarkovSpace T | OneSidedAgreesUpTo N y x} =
        ⋂ k : Fin N, (fun y : OneSidedMarkovSpace T ↦ y.val k.val) ⁻¹' {x.val k.val} by
      ext y; simp only [mem_ofPred_eq, oneSidedAgreesUpTo_iff, mem_iInter, Set.mem_preimage,
        mem_singleton_iff]; exact ⟨fun h i ↦ h i.val i.isLt, fun h k hk ↦ h ⟨k, hk⟩⟩]
    exact isOpen_iInter_of_finite fun k ↦
      (isOpen_discrete _).preimage ((continuous_apply k.val).comp continuous_subtypeVal)
  have hloc (x : OneSidedMarkovSpace T) :
      ∃ N : ℕ, ∀ y : OneSidedMarkovSpace T, OneSidedAgreesUpTo N y x → |φ y - φ x| < ε / 2 := by
    have hmem : {y : OneSidedMarkovSpace T | |φ y - φ x| < ε / 2} ∈ 𝓝 x :=
      (Metric.isOpen_ball.preimage hφ).mem_nhds (Metric.mem_ball_self (half_pos hε))
    rw [nhds_induced, mem_comap] at hmem; obtain ⟨U, hU_nhds, hU_sub⟩ := hmem
    rw [nhds_pi, mem_pi'] at hU_nhds; obtain ⟨I, t, ht_nhds, ht_sub⟩ := hU_nhds
    refine ⟨I.sup (· + 1), fun y hy ↦ hU_sub (ht_sub fun i hi ↦ ?_)⟩
    rw [hy i (lt_of_lt_of_le (Nat.lt_succ_self i) (le_sup (f := (· + 1)) hi))]
    exact mem_of_mem_nhds (ht_nhds i)
  choose N_of hN_of using hloc
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x ↦ {y : OneSidedMarkovSpace T | OneSidedAgreesUpTo (N_of x) y x})
    (fun x ↦ hcyl_open x (N_of x)) fun x _ ↦ mem_iUnion.mpr ⟨x, fun _ _ ↦ rfl⟩
  refine ⟨s.sup N_of, fun x y hxy ↦ ?_⟩
  obtain ⟨z, hz_mem, hxz⟩ : ∃ z ∈ s, x ∈ {w | OneSidedAgreesUpTo (N_of z) w z} := by
    simpa only [mem_iUnion, exists_prop] using hs (mem_univ x)
  have hyz : OneSidedAgreesUpTo (N_of z) y z :=
    fun k hk ↦ (hxy k (lt_of_lt_of_le hk (le_sup hz_mem))).symm.trans (hxz k hk)
  have h1 := hN_of z x hxz; have h2 := hN_of z y hyz
  calc |φ x - φ y| = |(φ x - φ z) - (φ y - φ z)| := by ring_nf
    _ ≤ |φ x - φ z| + |φ y - φ z| := abs_sub _ _
    _ ≤ ε := by linarith

/-- Monotonicity of `sftTopologicalPressure T (t • cylinderInfApprox T φ n)` in `n` for `t ≥ 0`. -/
theorem sftTopologicalPressure_cylinderInfApprox_mono [Fintype A]
    [Nonempty (OneSidedMarkovSpace T)] {φ : OneSidedMarkovSpace T → ℝ} {B : ℝ}
    (hB : ∀ y, |φ y| ≤ B) {t : ℝ} (ht : 0 ≤ t) {m n : ℕ} (hmn : m ≤ n) :
    sftTopologicalPressure T (t • cylinderInfApprox T φ m) ≤
      sftTopologicalPressure T (t • cylinderInfApprox T φ n) := by
  have hbdd : BddBelow (Set.range φ) := ⟨-B, fun _ ⟨y, hr⟩ ↦ hr ▸ (abs_le.mp (hB y)).1⟩
  exact sftTopologicalPressure_mono
    (fun y ↦ mul_le_mul_of_nonneg_left (abs_le.mp (abs_cylinderApprox_le hB m y).1).1 ht)
    (fun y ↦ mul_le_mul_of_nonneg_left (abs_le.mp (abs_cylinderApprox_le hB n y).1).2 ht)
    (fun y ↦ mul_le_mul_of_nonneg_left (cylinderInfApprox_mono hbdd hmn y) ht)

/-- Antitonicity of `sftTopologicalPressure T (t • cylinderSupApprox T φ n)` in `n` for `t ≥ 0`. -/
theorem sftTopologicalPressure_cylinderSupApprox_anti [Fintype A]
    [Nonempty (OneSidedMarkovSpace T)] {φ : OneSidedMarkovSpace T → ℝ} {B : ℝ}
    (hB : ∀ y, |φ y| ≤ B) {t : ℝ} (ht : 0 ≤ t) {m n : ℕ} (hmn : m ≤ n) :
    sftTopologicalPressure T (t • cylinderSupApprox T φ n) ≤
      sftTopologicalPressure T (t • cylinderSupApprox T φ m) := by
  have hbdd : BddAbove (Set.range φ) := ⟨B, fun _ ⟨y, hr⟩ ↦ hr ▸ (abs_le.mp (hB y)).2⟩
  exact sftTopologicalPressure_mono
    (fun y ↦ mul_le_mul_of_nonneg_left (abs_le.mp (abs_cylinderApprox_le hB n y).2).1 ht)
    (fun y ↦ mul_le_mul_of_nonneg_left (abs_le.mp (abs_cylinderApprox_le hB m y).2).2 ht)
    (fun y ↦ mul_le_mul_of_nonneg_left (cylinderSupApprox_anti hbdd hmn y) ht)

/-- Quantitative pressure approximation error `|P(t φ_{n,-}) - P(t φ)| ≤ |t| |φ|_ρ ρ^n`. -/
theorem abs_sftTopologicalPressure_cylinderInfApprox_sub_le [Fintype A]
    [Nonempty (OneSidedMarkovSpace T)] {ρ : ℝ} {φ : OneSidedMarkovSpace T → ℝ}
    (hφ : IsOneSidedHolder ρ φ) (n : ℕ) (t : ℝ) :
    |sftTopologicalPressure T (t • cylinderInfApprox T φ n) -
      sftTopologicalPressure T (t • φ)| ≤ |t| * (oneSidedHolderSeminorm ρ φ * ρ ^ n) :=
  abs_sftTopologicalPressure_smul_sub_le
    (fun y ↦ (abs_cylinderApprox_le (abs_apply_le_oneSidedSupNorm hφ) n y).1)
    (abs_apply_le_oneSidedSupNorm hφ)
    (fun y ↦ by rw [abs_sub_comm]; exact abs_sub_cylinderInfApprox_le_of_isOneSidedHolder hφ n y) t

private lemma tendsto_pressure_of_uniform_approx [Fintype A] [Nonempty (OneSidedMarkovSpace T)]
    {φ : OneSidedMarkovSpace T → ℝ} (φs : ℕ → OneSidedMarkovSpace T → ℝ) {B : ℝ}
    (hB : ∀ y, |φ y| ≤ B) (hBs : ∀ n y, |φs n y| ≤ B)
    (hunif : ∀ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ y, |φs n y - φ y| ≤ δ) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ sftTopologicalPressure T (t • φs n)) atTop
      (𝓝 (sftTopologicalPressure T (t • φ))) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := hunif (ε / (|t| + 1)) (div_pos hε (by positivity))
  refine ⟨N, fun n hn ↦ ?_⟩; rw [Real.dist_eq]
  have h2 : |t| * (ε / (|t| + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < |t| + 1)]; nlinarith [abs_nonneg t]
  exact (abs_sftTopologicalPressure_smul_sub_le (hBs n) hB (hN n hn) t).trans_lt h2

/-- Convergence of `sftTopologicalPressure T (t • cylinderInfApprox T φ n)` for continuous `φ`. -/
theorem tendsto_sftTopologicalPressure_cylinderInfApprox [Fintype A] [TopologicalSpace A]
    [DiscreteTopology A] [Nonempty (OneSidedMarkovSpace T)] {φ : OneSidedMarkovSpace T → ℝ}
    (hφ : Continuous φ) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ sftTopologicalPressure T (t • cylinderInfApprox T φ n))
      atTop (𝓝 (sftTopologicalPressure T (t • φ))) := by
  obtain ⟨x_max, _, hx_max⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hφ.abs.continuousOn
  have hB : ∀ y, |φ y| ≤ |φ x_max| := fun y ↦ hx_max (mem_univ y)
  have hbdd : BddBelow (Set.range φ) := ⟨-|φ x_max|, fun _ ⟨y, hr⟩ ↦ hr ▸ (abs_le.mp (hB y)).1⟩
  refine tendsto_pressure_of_uniform_approx (cylinderInfApprox T φ) hB
    (fun n y ↦ (abs_cylinderApprox_le hB n y).1) (fun δ hδ ↦ ?_) t
  obtain ⟨N, hN⟩ := exists_level_uniform_osc_of_continuous hφ hδ
  refine ⟨N, fun n hn y ↦ ?_⟩
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (cylinderInfApprox_le_self hbdd n y))]
  have hlow : φ y - δ ≤ cylinderInfApprox T φ n y :=
    le_csInf ⟨φ y, ⟨y, fun _ _ ↦ rfl, rfl⟩⟩ fun _ ⟨z, hz, hr⟩ ↦ hr ▸ by
      linarith [(abs_le.mp (hN y z fun k hk ↦ (hz k (lt_of_lt_of_le hk hn)).symm)).2]
  linarith

/-- Convergence of `sftTopologicalPressure T (t • cylinderSupApprox T φ n)` for continuous `φ`. -/
theorem tendsto_sftTopologicalPressure_cylinderSupApprox [Fintype A] [TopologicalSpace A]
    [DiscreteTopology A] [Nonempty (OneSidedMarkovSpace T)] {φ : OneSidedMarkovSpace T → ℝ}
    (hφ : Continuous φ) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ sftTopologicalPressure T (t • cylinderSupApprox T φ n))
      atTop (𝓝 (sftTopologicalPressure T (t • φ))) := by
  obtain ⟨x_max, _, hx_max⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hφ.abs.continuousOn
  have hB : ∀ y, |φ y| ≤ |φ x_max| := fun y ↦ hx_max (mem_univ y)
  have hbdd : BddAbove (Set.range φ) := ⟨|φ x_max|, fun _ ⟨y, hr⟩ ↦ hr ▸ (abs_le.mp (hB y)).2⟩
  refine tendsto_pressure_of_uniform_approx (cylinderSupApprox T φ) hB
    (fun n y ↦ (abs_cylinderApprox_le hB n y).2) (fun δ hδ ↦ ?_) t
  obtain ⟨N, hN⟩ := exists_level_uniform_osc_of_continuous hφ hδ
  refine ⟨N, fun n hn y ↦ ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr (self_le_cylinderSupApprox hbdd n y))]
  have hhi : cylinderSupApprox T φ n y ≤ φ y + δ :=
    csSup_le ⟨φ y, ⟨y, fun _ _ ↦ rfl, rfl⟩⟩ fun _ ⟨z, hz, hr⟩ ↦ hr ▸ by
      linarith [(abs_le.mp (hN z y fun k hk ↦ hz k (lt_of_lt_of_le hk hn))).2]
  linarith
end CylinderApproximations

/-! ### 4. Supporting-Line Intercept Envelopes (`HasSupportingInterceptsInOn`) -/

section SupportingIntercepts

/-- `F : ℝ → ℝ` has supporting lines on `s` with vertical-axis intercepts in `[a, b]`. -/
def HasSupportingInterceptsInOn (F : ℝ → ℝ) (s : Set ℝ) (a b : ℝ) : Prop :=
  ∀ t ∈ s, ∃ m c : ℝ, a ≤ c ∧ c ≤ b ∧ F t = m * t + c ∧ ∀ u ∈ s, m * u + c ≤ F u

lemma hasSupportingInterceptsInOn_def (F : ℝ → ℝ) (s : Set ℝ) (a b : ℝ) :
    HasSupportingInterceptsInOn F s a b =
      ∀ t ∈ s, ∃ m c : ℝ, a ≤ c ∧ c ≤ b ∧ F t = m * t + c ∧ ∀ u ∈ s, m * u + c ≤ F u := rfl

@[simp, grind =] lemma hasSupportingInterceptsInOn_iff {F : ℝ → ℝ} {s : Set ℝ} {a b : ℝ} :
    HasSupportingInterceptsInOn F s a b ↔
      ∀ t ∈ s, ∃ m c : ℝ, a ≤ c ∧ c ≤ b ∧ F t = m * t + c ∧ ∀ u ∈ s, m * u + c ≤ F u := Iff.rfl

/-- Global supporting-line intercept envelope on `Set.univ`. -/
def HasSupportingInterceptsIn (F : ℝ → ℝ) (a b : ℝ) : Prop :=
  HasSupportingInterceptsInOn F Set.univ a b

lemma hasSupportingInterceptsIn_def (F : ℝ → ℝ) (a b : ℝ) :
    HasSupportingInterceptsIn F a b = HasSupportingInterceptsInOn F Set.univ a b := rfl

@[simp, grind =] lemma hasSupportingInterceptsIn_iff {F : ℝ → ℝ} {a b : ℝ} :
    HasSupportingInterceptsIn F a b ↔
      ∀ t : ℝ, ∃ m c : ℝ, a ≤ c ∧ c ≤ b ∧ F t = m * t + c ∧ ∀ u : ℝ, m * u + c ≤ F u := by
  simp [HasSupportingInterceptsIn, HasSupportingInterceptsInOn]

/-- Enlarging the intercept interval preserves `HasSupportingInterceptsInOn`. -/
theorem HasSupportingInterceptsInOn.mono_interval {F : ℝ → ℝ} {s : Set ℝ} {a b a' b' : ℝ}
    (h : HasSupportingInterceptsInOn F s a b) (ha : a' ≤ a) (hb : b ≤ b') :
    HasSupportingInterceptsInOn F s a' b' := fun t ht ↦ by
  obtain ⟨m, c, hca, hcb, hEq, hle⟩ := h t ht; exact ⟨m, c, ha.trans hca, hcb.trans hb, hEq, hle⟩

/-- Restricting the domain preserves `HasSupportingInterceptsInOn`. -/
theorem HasSupportingInterceptsInOn.mono_set {F : ℝ → ℝ} {s s' : Set ℝ} {a b : ℝ}
    (h : HasSupportingInterceptsInOn F s a b) (hss : s' ⊆ s) :
    HasSupportingInterceptsInOn F s' a b := fun t ht ↦ by
  obtain ⟨m, c, hca, hcb, hEq, hle⟩ := h t (hss ht)
  exact ⟨m, c, hca, hcb, hEq, fun u hu ↦ hle u (hss hu)⟩

/-- Any function admitting supporting lines on a convex set `s` is convex on `s`. -/
theorem HasSupportingInterceptsInOn.convexOn {F : ℝ → ℝ} {s : Set ℝ} {a b : ℝ}
    (hs : Convex ℝ s) (h : HasSupportingInterceptsInOn F s a b) : ConvexOn ℝ s F := by
  refine ⟨hs, fun x hx y hy p q hp hq hpq ↦ ?_⟩
  obtain ⟨m, c, _, _, hEq, hle⟩ := h (p • x + q • y) (hs hx hy hp hq hpq)
  simp only [smul_eq_mul] at hEq ⊢
  calc F (p * x + q * y) = m * (p * x + q * y) + c := hEq
    _ = p * (m * x + c) + q * (m * y + c) := by linear_combination -c * hpq
    _ ≤ p * F x + q * F y := by nlinarith [hle x hx, hle y hy]

/-- Any function with global supporting lines is convex on `Set.univ`. -/
theorem HasSupportingInterceptsIn.convexOn {F : ℝ → ℝ} {a b : ℝ}
    (h : HasSupportingInterceptsIn F a b) : ConvexOn ℝ Set.univ F :=
  HasSupportingInterceptsInOn.convexOn convex_univ h

/-- A function with supporting lines on an open set `s` is continuous on `s`. -/
theorem HasSupportingInterceptsInOn.continuousOn_of_isOpen {F : ℝ → ℝ} {s : Set ℝ} {a b : ℝ}
    (hs : IsOpen s) (h : HasSupportingInterceptsInOn F s a b) : ContinuousOn F s := by
  intro t₀ ht₀; obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hs t₀ ht₀
  have hL : t₀ - δ / 2 ∈ s :=
    hball (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hδ)]; linarith)
  have hR : t₀ + δ / 2 ∈ s :=
    hball (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hδ)]; linarith)
  obtain ⟨mL, cL, _, _, hEqL, hleL⟩ := h _ hL; obtain ⟨mR, cR, _, _, hEqR, hleR⟩ := h _ hR
  obtain ⟨m₀, c₀, _, _, hEq₀, hle₀⟩ := h _ ht₀
  let K : ℝ := max (max |mL| |mR|) |m₀| + 1; have hK : 0 < K := by positivity
  refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.mpr fun ε hε ↦
    ⟨min (δ / 2) (ε / K), lt_min (half_pos hδ) (div_pos hε hK), fun u hu ↦ ?_⟩)
  rw [Real.dist_eq] at hu ⊢; have hu_lt : |u - t₀| < δ / 2 := hu.trans_le (min_le_left _ _)
  have hu_mem : u ∈ s := hball (by rw [Metric.mem_ball, Real.dist_eq]; linarith)
  obtain ⟨mu, cu, _, _, hEqu, hleu⟩ := h u hu_mem
  have hL_le : mL ≤ mu := by
    have := hleL u hu_mem; have := hleu _ hL; have : 0 < u - (t₀ - δ / 2) := by
      linarith [(abs_lt.mp hu_lt).1]
    nlinarith
  have hR_ge : mu ≤ mR := by
    have := hleR u hu_mem; have := hleu _ hR; have : 0 < t₀ + δ / 2 - u := by
      linarith [(abs_lt.mp hu_lt).2]
    nlinarith
  have hmu_le : |mu| ≤ K := by
    have : |mu| ≤ max |mL| |mR| := abs_le.mpr
      ⟨by linarith [neg_abs_le mL, le_max_left |mL| |mR|],
       by linarith [le_abs_self mR, le_max_right |mL| |mR|]⟩
    linarith [le_max_left (max |mL| |mR|) |m₀|]
  have hm₀_le : |m₀| ≤ K := by linarith [le_max_right (max |mL| |mR|) |m₀|]
  have hup : F u - F t₀ ≤ K * |u - t₀| := (show F u - F t₀ ≤ mu * (u - t₀) by
    linarith [hleu t₀ ht₀]).trans ((le_abs_self _).trans
      ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right hmu_le (abs_nonneg _))))
  have hdn : F t₀ - F u ≤ K * |u - t₀| := (show F t₀ - F u ≤ m₀ * (t₀ - u) by
    linarith [hle₀ u hu_mem]).trans ((le_abs_self _).trans ((by rw [abs_mul, abs_sub_comm] :
      |m₀ * (t₀ - u)| = |m₀| * |u - t₀|).le.trans
      (mul_le_mul_of_nonneg_right hm₀_le (abs_nonneg _))))
  have hlt : K * |u - t₀| < ε := (mul_lt_mul_of_pos_left
    (hu.trans_le (min_le_right _ _)) hK).trans_eq (mul_div_cancel₀ ε hK.ne')
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Uniform finite piecewise-affine approximation with strict intercepts in `(0, B)`. -/
theorem exists_finset_affine_approx_of_hasSupportingInterceptsInOn {F : ℝ → ℝ} {s : Set ℝ}
    {B t₁ t₂ ε : ℝ} (hB : 0 < B) (ht : t₁ ≤ t₂) (hsub : Set.Icc t₁ t₂ ⊆ s)
    (hcont : ContinuousOn F (Set.Icc t₁ t₂))
    (hsupp : HasSupportingInterceptsInOn F s 0 B) (hε : 0 < ε) :
    ∃ k ≥ 1, ∃ slope intercept : Fin k → ℝ,
      (∀ j, 0 < intercept j ∧ intercept j < B) ∧
      ∀ (hne : (Finset.univ : Finset (Fin k)).Nonempty), ∀ u ∈ Set.Icc t₁ t₂,
        |Finset.univ.sup' hne (fun j ↦ slope j * u + intercept j) - F u| < ε := by
  classical
  let δ : ℝ := min (ε / 4) (B / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_eps : δ ≤ ε / 4 := min_le_left _ _; have hδ_B : δ ≤ B / 4 := min_le_right _ _
  choose slope_of c_of hc0_of hcB_of hEq_of hle_of using fun t (hm : t ∈ Set.Icc t₁ t₂) ↦
    hsupp t (hsub hm)
  have hopen (t : Set.Icc t₁ t₂) : ∃ U : Set ℝ, IsOpen U ∧ t.val ∈ U ∧
      ∀ u ∈ U ∩ Set.Icc t₁ t₂, F u - (slope_of t.val t.property * u +
          c_of t.val t.property) < ε / 4 := by
    have hgt : F t.val - (slope_of t.val t.property * t.val + c_of t.val t.property) < ε / 4 := by
      linarith [hEq_of t.val t.property]
    have hnhds : {u : ℝ | F u - (slope_of t.val t.property * u + c_of t.val t.property) < ε / 4} ∈
        𝓝[Set.Icc t₁ t₂] t.val :=
      ((hcont t.val t.property).sub ((continuousAt_const.mul continuousAt_id).add
        continuousAt_const).continuousWithinAt).preimage_mem_nhdsWithin (Iio_mem_nhds hgt)
    obtain ⟨V, hV, hV_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnhds
    obtain ⟨U, hUV, hUo, htU⟩ := mem_nhds_iff.mp hV
    exact ⟨U, hUo, htU, fun u ⟨huU, huI⟩ ↦ hV_sub ⟨hUV huU, huI⟩⟩
  choose U_of hU_open htU hU_bound using hopen
  obtain ⟨S, hS_cov⟩ := isCompact_Icc.elim_finite_subcover U_of hU_open
    fun u hu ↦ mem_iUnion.mpr ⟨⟨u, hu⟩, htU ⟨u, hu⟩⟩
  have hS_ne : S.Nonempty := by
    obtain ⟨t, htS, _⟩ : ∃ t ∈ S, t₁ ∈ U_of t := by
      simpa only [mem_iUnion, exists_prop] using hS_cov ⟨le_rfl, ht⟩
    exact ⟨t, htS⟩
  let k : ℕ := S.card; have hk : 1 ≤ k := Nonempty.card_pos hS_ne
  let e : Fin k ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let slope : Fin k → ℝ := fun j ↦ slope_of (e j).val.val (e j).val.property
  let c0 : Fin k → ℝ := fun j ↦ c_of (e j).val.val (e j).val.property
  let intercept : Fin k → ℝ := fun j ↦ (1 - 2 * δ / B) * c0 j + δ
  have h_ic (j : Fin k) : 0 < intercept j ∧ intercept j < B := by
    have h0 := hc0_of (e j).val.val (e j).val.property; have hB' :=
        hcB_of (e j).val.val (e j).val.property
    have hrat : 2 * δ / B ≤ 1 / 2 := (div_le_iff₀ hB).mpr (by linarith)
    have hmul := (mul_le_mul_of_nonneg_left hB' (by linarith : 0 ≤ 1 - 2 * δ / B)).trans_eq
      (by field_simp [hB.ne'] : (1 - 2 * δ / B) * B = B - 2 * δ)
    exact ⟨by nlinarith, by linarith⟩
  have h_ic_dist (j : Fin k) : |intercept j - c0 j| ≤ δ := by
    have h0 := hc0_of (e j).val.val (e j).val.property; have hB' :=
        hcB_of (e j).val.val (e j).val.property
    rw [show intercept j - c0 j = δ - (2 * δ / B) * c0 j by dsimp [intercept]; ring]
    have h1 : 0 ≤ (2 * δ / B) * c0 j := mul_nonneg (div_nonneg (by linarith) hB.le) h0
    have h2 : (2 * δ / B) * c0 j ≤ 2 * δ :=
      (mul_le_mul_of_nonneg_left hB' (div_nonneg (by linarith) hB.le)).trans_eq
        (by field_simp [hB.ne'])
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨k, hk, slope, intercept, h_ic, fun hne u hu ↦ ?_⟩
  set G : ℝ := Finset.univ.sup' hne fun j ↦ slope j * u + intercept j
  have hG_hi : G ≤ F u + δ := sup'_le hne _ fun j _ ↦ by
    linarith [hle_of (e j).val.val (e j).val.property u (hsub hu), (abs_le.mp (h_ic_dist j)).2]
  obtain ⟨t, htS, huU⟩ : ∃ t ∈ S, u ∈ U_of t := by
    simpa only [mem_iUnion, exists_prop] using hS_cov hu
  let j₀ : Fin k := e.symm ⟨t, htS⟩
  have h1 : F u - (slope j₀ * u + c0 j₀) < ε / 4 := by
    simpa only [slope, c0, show (e j₀).val = t by simp [j₀]] using hU_bound t u ⟨huU, hu⟩
  have h3 : slope j₀ * u + intercept j₀ ≤ G :=
    le_sup' (f := fun j ↦ slope j * u + intercept j) (mem_univ j₀)
  exact abs_lt.mpr ⟨by linarith [(abs_le.mp (h_ic_dist j₀)).1], by linarith⟩
end SupportingIntercepts

end Dynamics
