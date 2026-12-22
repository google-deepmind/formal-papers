/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.InfiniteVolume
public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.SynchronousToppling

/-!
# Deterministic Freezing Dynamics for Activated Random Walk on `ℤ^d`

Deterministic round-by-round freezing dynamics on `Fin d → ℤ` in which each site retains its first
occupying particle permanently as frozen and routes all remaining unsettled particles along the
next unused directions of its nearest-neighbor instruction stack.

Establishes recurrences, exact mass balance, exponential deterministic upper bounds, spatial shift
equivariance, causal-cone locality, and comparison with legal finite-box ARW firing sequences
(`freezingUsed ≤ infiniteFlatOdometer`), yielding eventual extinction of unsettled particles under
local fixation. All proofs use only standard Lean axioms.

## References

* Lionel Levine, Vittoria Silvestri, *Universality Conjectures for Activated Random Walk*,
  arXiv:2306.01698 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter ProbabilityTheory TauCeti.Probability PaperLib.ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Definitions -/

section Definitions
variable (d : ℕ) (η₀ : (Fin d → ℤ) → ℕ) (dir : (Fin d → ℤ) → ℕ → Fin d × Bool)

/-- Unsettled particles at `y` routed to `x` using stack indices `u y, …, u y + unsettled y - 1`. -/
def freezingEdgeFlow (u unsettled : (Fin d → ℤ) → ℕ) (y x : Fin d → ℤ) : ℕ :=
  ((Finset.range (unsettled y)).filter
    fun j ↦ y + latticeSignedBasis d (dir y (u y + j)) = x).card

/-- Definitional expansion of `freezingEdgeFlow`. -/
theorem freezingEdgeFlow_def (u unsettled : (Fin d → ℤ) → ℕ) (y x : Fin d → ℤ) :
    freezingEdgeFlow d dir u unsettled y x = ((Finset.range (unsettled y)).filter
      fun j ↦ y + latticeSignedBasis d (dir y (u y + j)) = x).card := by rfl

/-- Total number of particles arriving at `x` from its nearest neighbors during a freezing round. -/
def freezingInCount (u unsettled : (Fin d → ℤ) → ℕ) (x : Fin d → ℤ) : ℕ :=
  ∑ y ∈ latticeNeighbors d x, freezingEdgeFlow d dir u unsettled y x

/-- Definitional expansion of `freezingInCount`. -/
theorem freezingInCount_def (u unsettled : (Fin d → ℤ) → ℕ) (x : Fin d → ℤ) :
    freezingInCount d dir u unsettled x =
      ∑ y ∈ latticeNeighbors d x, freezingEdgeFlow d dir u unsettled y x := by rfl

/-- Single round update `(u, f, s) ↦ (u', f', s')` of the deterministic freezing dynamics. -/
def freezingStep (st : ((Fin d → ℤ) → ℕ) × ((Fin d → ℤ) → Bool) × ((Fin d → ℤ) → ℕ)) :
    ((Fin d → ℤ) → ℕ) × ((Fin d → ℤ) → Bool) × ((Fin d → ℤ) → ℕ) :=
  (fun x ↦ st.1 x + st.2.2 x,
   fun x ↦ st.2.1 x || decide (0 < freezingInCount d dir st.1 st.2.2 x),
   fun x ↦ if st.2.1 x then freezingInCount d dir st.1 st.2.2 x
     else freezingInCount d dir st.1 st.2.2 x - 1)

/-- Definitional expansion of `freezingStep`. -/
theorem freezingStep_def (st : ((Fin d → ℤ) → ℕ) × ((Fin d → ℤ) → Bool) × ((Fin d → ℤ) → ℕ)) :
    freezingStep d dir st = (fun x ↦ st.1 x + st.2.2 x,
      fun x ↦ st.2.1 x || decide (0 < freezingInCount d dir st.1 st.2.2 x),
      fun x ↦ if st.2.1 x then freezingInCount d dir st.1 st.2.2 x
        else freezingInCount d dir st.1 st.2.2 x - 1) := by rfl

/-- Recursive triple `(used, frozen, unsettled)` of the freezing dynamics at round `t : ℕ`. -/
def freezingState : ℕ → ((Fin d → ℤ) → ℕ) × ((Fin d → ℤ) → Bool) × ((Fin d → ℤ) → ℕ)
  | 0 => (fun _ ↦ 0, fun x ↦ decide (0 < η₀ x), fun x ↦ η₀ x - 1)
  | t + 1 => freezingStep d dir (freezingState t)

/-- Definitional expansion of `freezingState`. -/
theorem freezingState_def (t : ℕ) : freezingState d η₀ dir t = match t with
    | 0 => (fun _ ↦ 0, fun x ↦ decide (0 < η₀ x), fun x ↦ η₀ x - 1)
    | n + 1 => freezingStep d dir (freezingState d η₀ dir n) := by cases t <;> rfl

/-- Initial state of the freezing dynamics at round `0`. -/
@[simp] theorem freezingState_zero :
    freezingState d η₀ dir 0 = (fun _ ↦ 0, fun x ↦ decide (0 < η₀ x), fun x ↦ η₀ x - 1) := by rfl

/-- One-round recurrence for `freezingState`. -/
theorem freezingState_succ (t : ℕ) :
    freezingState d η₀ dir (t + 1) = freezingStep d dir (freezingState d η₀ dir t) := by rfl

/-- Cumulative number of stack directions consumed at site `x` before round `t`. -/
def freezingUsed (t : ℕ) (x : Fin d → ℤ) : ℕ := (freezingState d η₀ dir t).1 x

/-- Definitional expansion of `freezingUsed`. -/
theorem freezingUsed_def (t : ℕ) (x : Fin d → ℤ) :
    freezingUsed d η₀ dir t x = (freezingState d η₀ dir t).1 x := by rfl

/-- Indicator of whether site `x` holds a frozen particle at round `t`. -/
def freezingFrozen (t : ℕ) (x : Fin d → ℤ) : Bool := (freezingState d η₀ dir t).2.1 x

/-- Definitional expansion of `freezingFrozen`. -/
theorem freezingFrozen_def (t : ℕ) (x : Fin d → ℤ) :
    freezingFrozen d η₀ dir t x = (freezingState d η₀ dir t).2.1 x := by rfl

/-- Number of unsettled particles at site `x` at the start of round `t`. -/
def freezingUnsettled (t : ℕ) (x : Fin d → ℤ) : ℕ := (freezingState d η₀ dir t).2.2 x

/-- Definitional expansion of `freezingUnsettled`. -/
theorem freezingUnsettled_def (t : ℕ) (x : Fin d → ℤ) :
    freezingUnsettled d η₀ dir t x = (freezingState d η₀ dir t).2.2 x := by rfl

/-- Total particle count (frozen plus unsettled) at site `x` at round `t`. -/
def freezingTotalCount (t : ℕ) (x : Fin d → ℤ) : ℕ :=
  (if freezingFrozen d η₀ dir t x then 1 else 0) + freezingUnsettled d η₀ dir t x

/-- Definitional expansion of `freezingTotalCount`. -/
theorem freezingTotalCount_def (t : ℕ) (x : Fin d → ℤ) : freezingTotalCount d η₀ dir t x =
    (if freezingFrozen d η₀ dir t x then 1 else 0) + freezingUnsettled d η₀ dir t x := by rfl

end Definitions

/-! ### 2. Recurrences, Mass Balance, and Deterministic Upper Bounds -/

section CoreProperties
variable (d : ℕ) (η₀ : (Fin d → ℤ) → ℕ) (dir : (Fin d → ℤ) → ℕ → Fin d × Bool)

/-- Initial consumed direction count is identically `0`. -/
@[simp] theorem freezingUsed_zero (x : Fin d → ℤ) : freezingUsed d η₀ dir 0 x = 0 := by rfl

/-- One-round recurrence for `freezingUsed`. -/
theorem freezingUsed_succ (t : ℕ) (x : Fin d → ℤ) : freezingUsed d η₀ dir (t + 1) x =
    freezingUsed d η₀ dir t x + freezingUnsettled d η₀ dir t x := by rfl

/-- `freezingUsed` is monotone in the round index `t`. -/
theorem freezingUsed_mono (x : Fin d → ℤ) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    freezingUsed d η₀ dir t₁ x ≤ freezingUsed d η₀ dir t₂ x :=
  monotone_nat_of_le_succ (f := fun t ↦ freezingUsed d η₀ dir t x)
    (fun t ↦ by rw [freezingUsed_succ]; exact Nat.le_add_right _ _) h

/-- Initial frozen indicator at round `0`. -/
@[simp] theorem freezingFrozen_zero (x : Fin d → ℤ) :
    freezingFrozen d η₀ dir 0 x = decide (0 < η₀ x) := by rfl

/-- One-round recurrence for `freezingFrozen`. -/
theorem freezingFrozen_succ (t : ℕ) (x : Fin d → ℤ) :
    freezingFrozen d η₀ dir (t + 1) x = (freezingFrozen d η₀ dir t x ||
      decide (0 < freezingInCount d dir (freezingUsed d η₀ dir t)
        (freezingUnsettled d η₀ dir t) x)) := by rfl

/-- Initial unsettled particle count at round `0`. -/
@[simp] theorem freezingUnsettled_zero (x : Fin d → ℤ) :
    freezingUnsettled d η₀ dir 0 x = η₀ x - 1 := by rfl

/-- One-round recurrence for `freezingUnsettled`. -/
theorem freezingUnsettled_succ (t : ℕ) (x : Fin d → ℤ) :
    freezingUnsettled d η₀ dir (t + 1) x =
      if freezingFrozen d η₀ dir t x then
        freezingInCount d dir (freezingUsed d η₀ dir t) (freezingUnsettled d η₀ dir t) x
      else freezingInCount d dir (freezingUsed d η₀ dir t)
        (freezingUnsettled d η₀ dir t) x - 1 := by rfl

/-- Any site with at least one unsettled particle at round `t` already holds a frozen particle. -/
theorem freezingFrozen_of_unsettled_pos (t : ℕ) (x : Fin d → ℤ)
    (h : 0 < freezingUnsettled d η₀ dir t x) : freezingFrozen d η₀ dir t x = true := by
  cases t with
  | zero => rw [freezingUnsettled_zero] at h; rw [freezingFrozen_zero, decide_eq_true_eq]; omega
  | succ t =>
    rw [freezingUnsettled_succ] at h; rw [freezingFrozen_succ]
    cases hf : freezingFrozen d η₀ dir t x
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.false_or, decide_eq_true_eq]; omega
    · rfl

/-- At round `0`, total particle count equals the initial configuration `η₀`. -/
@[simp] theorem freezingTotalCount_zero (x : Fin d → ℤ) :
    freezingTotalCount d η₀ dir 0 x = η₀ x := by
  rw [freezingTotalCount_def, freezingFrozen_zero, freezingUnsettled_zero]
  by_cases h : 0 < η₀ x <;> simp [h] <;> omega

/-- At every round `t`, total particle count exceeds unsettled count by at most `1`. -/
theorem freezingTotalCount_le_one_add_unsettled (t : ℕ) (x : Fin d → ℤ) :
    freezingTotalCount d η₀ dir t x ≤ 1 + freezingUnsettled d η₀ dir t x := by
  rw [freezingTotalCount_def]; split_ifs <;> omega

/-- One-round site-wise mass balance for the freezing dynamics. -/
theorem freezingTotalCount_succ_add_unsettled (t : ℕ) (x : Fin d → ℤ) :
    freezingTotalCount d η₀ dir (t + 1) x + freezingUnsettled d η₀ dir t x =
      freezingTotalCount d η₀ dir t x +
        freezingInCount d dir (freezingUsed d η₀ dir t) (freezingUnsettled d η₀ dir t) x := by
  rw [freezingTotalCount_def, freezingTotalCount_def, freezingFrozen_succ, freezingUnsettled_succ]
  set I := freezingInCount d dir (freezingUsed d η₀ dir t) (freezingUnsettled d η₀ dir t) x
  cases freezingFrozen d η₀ dir t x
  · by_cases hI : 0 < I <;> simp [hI] <;> omega
  · simp; omega

/-- Outgoing edge flows from `y` across all nearest neighbors sum to `s y`. -/
theorem sum_freezingEdgeFlow_eq_unsettled (u s : (Fin d → ℤ) → ℕ) (y : Fin d → ℤ) :
    ∑ x ∈ latticeNeighbors d y, freezingEdgeFlow d dir u s y x = s y := by
  simp_rw [freezingEdgeFlow_def]
  rw [← Finset.card_eq_sum_card_fiberwise
      (f := fun j ↦ y + latticeSignedBasis d (dir y (u y + j)))
      (fun j _ ↦ add_latticeSignedBasis_mem_latticeNeighbors y _), Finset.card_range]

private lemma freezingInCount_le_of_forall_le (u s : (Fin d → ℤ) → ℕ) {B : ℕ}
    (hB : ∀ z, s z ≤ B) (x : Fin d → ℤ) : freezingInCount d dir u s x ≤ 2 * d * B := by
  rw [freezingInCount_def]
  calc ∑ y ∈ latticeNeighbors d x, freezingEdgeFlow d dir u s y x
      ≤ ∑ _y ∈ latticeNeighbors d x, B := Finset.sum_le_sum fun y _ ↦ by
        rw [freezingEdgeFlow_def]
        exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range]; exact hB y)
    _ = 2 * d * B := by rw [Finset.sum_const, smul_eq_mul, card_latticeNeighbors]

end CoreProperties

section GrowthBounds
/-- Deterministic exponential upper bound on `freezingTotalCount` under uniformly bounded `η₀`. -/
theorem freezingTotalCount_le_pow_mul (d : ℕ) {η₀ : (Fin d → ℤ) → ℕ}
    (dir : (Fin d → ℤ) → ℕ → Fin d × Bool) {K : ℕ} (hη : ∀ z, η₀ z ≤ K)
    (t : ℕ) (x : Fin d → ℤ) : freezingTotalCount d η₀ dir t x ≤ (2 * d + 1) ^ t * K := by
  induction t generalizing x with
  | zero => simp [hη x]
  | succ t ih =>
    have hbal := freezingTotalCount_succ_add_unsettled d η₀ dir t x
    have hin := freezingInCount_le_of_forall_le d dir (freezingUsed d η₀ dir t)
      (freezingUnsettled d η₀ dir t)
      (fun z ↦ le_trans (by rw [freezingTotalCount_def]; omega) (ih z)) x
    have hxt := ih x
    have hpow : (2 * d + 1) ^ (t + 1) * K =
        (2 * d + 1) ^ t * K + 2 * d * ((2 * d + 1) ^ t * K) := by rw [pow_succ]; ring
    omega

/-- Deterministic exponential upper bound on `freezingUnsettled` under uniformly bounded `η₀`. -/
theorem freezingUnsettled_le_pow_mul (d : ℕ) {η₀ : (Fin d → ℤ) → ℕ}
    (dir : (Fin d → ℤ) → ℕ → Fin d × Bool) {K : ℕ} (hη : ∀ z, η₀ z ≤ K)
    (t : ℕ) (x : Fin d → ℤ) : freezingUnsettled d η₀ dir t x ≤ (2 * d + 1) ^ t * K :=
  le_trans (by rw [freezingTotalCount_def]; omega) (freezingTotalCount_le_pow_mul d dir hη t x)

/-- Deterministic upper bound on `freezingUsed` under uniformly bounded `η₀`. -/
theorem freezingUsed_le_mul_pow (d : ℕ) {η₀ : (Fin d → ℤ) → ℕ}
    (dir : (Fin d → ℤ) → ℕ → Fin d × Bool) {K : ℕ} (hη : ∀ z, η₀ z ≤ K)
    (t : ℕ) (x : Fin d → ℤ) : freezingUsed d η₀ dir t x ≤ t * (2 * d + 1) ^ t * K := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [freezingUsed_succ]
    have huns := freezingUnsettled_le_pow_mul d dir hη t x
    have hpow_le : (2 * d + 1) ^ t ≤ (2 * d + 1) ^ (t + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ t)
    calc freezingUsed d η₀ dir t x + freezingUnsettled d η₀ dir t x
        ≤ t * (2 * d + 1) ^ t * K + (2 * d + 1) ^ t * K := Nat.add_le_add ih huns
      _ = (t + 1) * (2 * d + 1) ^ t * K := by ring
      _ ≤ (t + 1) * (2 * d + 1) ^ (t + 1) * K :=
        Nat.mul_le_mul_right K (Nat.mul_le_mul_left (t + 1) hpow_le)

end GrowthBounds

/-! ### 3. Spatial Shift Equivariance -/

section ShiftEquivariance
variable (d : ℕ) (h : Fin d → ℤ) (η₀ : (Fin d → ℤ) → ℕ)
  (dir : (Fin d → ℤ) → ℕ → Fin d × Bool)

/-- Spatial shift equivariance of `freezingEdgeFlow`. -/
theorem freezingEdgeFlow_shift (u s : (Fin d → ℤ) → ℕ) (y x : Fin d → ℤ) :
    freezingEdgeFlow d (fun z k ↦ dir (z + h) k) (latticeShift h u) (latticeShift h s) y x =
      freezingEdgeFlow d dir u s (y + h) (x + h) := by
  simp only [freezingEdgeFlow_def, latticeShift_apply]
  congr 1; refine Finset.filter_congr fun j _ ↦ ⟨fun heq ↦ by rw [← heq]; abel,
    fun heq ↦ add_right_cancel (by rw [← heq]; abel)⟩

/-- Spatial shift equivariance of `freezingInCount`. -/
theorem freezingInCount_shift (u s : (Fin d → ℤ) → ℕ) (x : Fin d → ℤ) :
    freezingInCount d (fun z k ↦ dir (z + h) k) (latticeShift h u) (latticeShift h s) x =
      freezingInCount d dir u s (x + h) := by
  rw [freezingInCount_def, freezingInCount_def, latticeNeighbors_add,
    Finset.sum_image (fun _ _ _ _ hab ↦ add_right_cancel hab)]
  exact Finset.sum_congr rfl fun y _ ↦ freezingEdgeFlow_shift d h dir u s y x

private lemma freezingState_shift (t : ℕ) :
    (∀ x, freezingUsed d (latticeShift h η₀) (fun z k ↦ dir (z + h) k) t x =
      freezingUsed d η₀ dir t (x + h)) ∧
    (∀ x, freezingFrozen d (latticeShift h η₀) (fun z k ↦ dir (z + h) k) t x =
      freezingFrozen d η₀ dir t (x + h)) ∧
    (∀ x, freezingUnsettled d (latticeShift h η₀) (fun z k ↦ dir (z + h) k) t x =
      freezingUnsettled d η₀ dir t (x + h)) := by
  induction t with
  | zero => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  | succ t ih =>
    rcases ih with ⟨ihu, ihf, ihs⟩
    have hin : ∀ x, freezingInCount d (fun z k ↦ dir (z + h) k)
        (freezingUsed d (latticeShift h η₀) (fun z k ↦ dir (z + h) k) t)
        (freezingUnsettled d (latticeShift h η₀) (fun z k ↦ dir (z + h) k) t) x =
        freezingInCount d dir (freezingUsed d η₀ dir t) (freezingUnsettled d η₀ dir t) (x + h) :=
      fun x ↦ by
        rw [show freezingUsed d (latticeShift h η₀) (fun z k ↦ dir (z + h) k) t =
              latticeShift h (freezingUsed d η₀ dir t) from funext ihu,
          show freezingUnsettled d (latticeShift h η₀) (fun z k ↦ dir (z + h) k) t =
              latticeShift h (freezingUnsettled d η₀ dir t) from funext ihs]
        exact freezingInCount_shift d h dir _ _ x
    exact ⟨fun x ↦ by rw [freezingUsed_succ, freezingUsed_succ, ihu x, ihs x],
      fun x ↦ by rw [freezingFrozen_succ, freezingFrozen_succ, ihf x, hin x],
      fun x ↦ by rw [freezingUnsettled_succ, freezingUnsettled_succ, ihf x, hin x]⟩

/-- Spatial shift equivariance of `freezingUsed`. -/
theorem freezingUsed_shift (t : ℕ) (x : Fin d → ℤ) :
    freezingUsed d (latticeShift h η₀) (fun z k ↦ dir (z + h) k) t x =
      freezingUsed d η₀ dir t (x + h) := (freezingState_shift d h η₀ dir t).1 x

/-- Spatial shift equivariance of `freezingFrozen`. -/
theorem freezingFrozen_shift (t : ℕ) (x : Fin d → ℤ) :
    freezingFrozen d (latticeShift h η₀) (fun z k ↦ dir (z + h) k) t x =
      freezingFrozen d η₀ dir t (x + h) := (freezingState_shift d h η₀ dir t).2.1 x

/-- Spatial shift equivariance of `freezingUnsettled`. -/
theorem freezingUnsettled_shift (t : ℕ) (x : Fin d → ℤ) :
    freezingUnsettled d (latticeShift h η₀) (fun z k ↦ dir (z + h) k) t x =
      freezingUnsettled d η₀ dir t (x + h) := (freezingState_shift d h η₀ dir t).2.2 x

/-- Spatial shift equivariance of `freezingTotalCount`. -/
theorem freezingTotalCount_shift (t : ℕ) (x : Fin d → ℤ) :
    freezingTotalCount d (latticeShift h η₀) (fun z k ↦ dir (z + h) k) t x =
      freezingTotalCount d η₀ dir t (x + h) := by
  rw [freezingTotalCount_def, freezingTotalCount_def, freezingFrozen_shift, freezingUnsettled_shift]

end ShiftEquivariance

/-! ### 4. Causal-Cone Locality -/

section CausalConeLocality
/-- Causal-cone locality: if `(η₁, dir₁)` and `(η₂, dir₂)` agree on `latticeBox d (R + T)` up to
stack depth `M` bounding `freezingUsed` at round `T`, then all state components agree throughout
the backwards light cone `s ≤ T`, `x ∈ latticeBox d (R + T - s)`. -/
theorem freezingState_eq_of_eq_on_box {d R T M : ℕ}
    {η₁ η₂ : (Fin d → ℤ) → ℕ} {dir₁ dir₂ : (Fin d → ℤ) → ℕ → Fin d × Bool}
    (hη : ∀ z ∈ latticeBox d (R + T), η₁ z = η₂ z)
    (hdir : ∀ z ∈ latticeBox d (R + T), ∀ k < M, dir₁ z k = dir₂ z k)
    (hused : ∀ z ∈ latticeBox d (R + T), freezingUsed d η₁ dir₁ T z ≤ M) :
    ∀ s ≤ T, ∀ x ∈ latticeBox d (R + T - s),
      freezingUsed d η₁ dir₁ s x = freezingUsed d η₂ dir₂ s x ∧
      freezingFrozen d η₁ dir₁ s x = freezingFrozen d η₂ dir₂ s x ∧
      freezingUnsettled d η₁ dir₁ s x = freezingUnsettled d η₂ dir₂ s x := by
  intro s hs; induction s with
  | zero => intro x hx; simp [hη x (by simpa using hx)]
  | succ s ih =>
    have hprev := ih (Nat.le_of_succ_le hs); intro x hx
    have hpx := hprev x (latticeBox_mono (by omega) hx)
    have hin : freezingInCount d dir₁ (freezingUsed d η₁ dir₁ s) (freezingUnsettled d η₁ dir₁ s) x =
        freezingInCount d dir₂ (freezingUsed d η₂ dir₂ s) (freezingUnsettled d η₂ dir₂ s) x := by
      rw [freezingInCount_def, freezingInCount_def]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hys : y ∈ latticeBox d (R + T - s) := by
        rw [mem_latticeBox_iff] at hx ⊢
        have := siteInfNorm_le_add_one_of_mem_latticeNeighbors hy; omega
      have hyRT : y ∈ latticeBox d (R + T) := latticeBox_mono (by omega) hys
      have hpy := hprev y hys
      rw [freezingEdgeFlow_def, freezingEdgeFlow_def, hpy.1, hpy.2.2]
      congr 1; refine Finset.filter_congr fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hlt : freezingUsed d η₁ dir₁ s y + j < M := by
        have hstep : freezingUsed d η₁ dir₁ (s + 1) y ≤ M :=
          (freezingUsed_mono d η₁ dir₁ y hs).trans (hused y hyRT)
        rw [freezingUsed_succ] at hstep; omega
      rw [← hpy.1, hdir y hyRT _ hlt]
    exact ⟨by rw [freezingUsed_succ, freezingUsed_succ, hpx.1, hpx.2.2],
      by rw [freezingFrozen_succ, freezingFrozen_succ, hpx.2.1, hin],
      by rw [freezingUnsettled_succ, freezingUnsettled_succ, hpx.2.1, hin]⟩

/-- Causal-cone locality when `dir₁` and `dir₂` agree at all stack depths on
`latticeBox d (R + T)`. -/
theorem freezingState_eq_of_eq_on_box_all {d R T : ℕ}
    {η₁ η₂ : (Fin d → ℤ) → ℕ} {dir₁ dir₂ : (Fin d → ℤ) → ℕ → Fin d × Bool}
    (hη : ∀ z ∈ latticeBox d (R + T), η₁ z = η₂ z)
    (hdir : ∀ z ∈ latticeBox d (R + T), ∀ k, dir₁ z k = dir₂ z k) :
    ∀ s ≤ T, ∀ x ∈ latticeBox d (R + T - s),
      freezingUsed d η₁ dir₁ s x = freezingUsed d η₂ dir₂ s x ∧
      freezingFrozen d η₁ dir₁ s x = freezingFrozen d η₂ dir₂ s x ∧
      freezingUnsettled d η₁ dir₁ s x = freezingUnsettled d η₂ dir₂ s x :=
  freezingState_eq_of_eq_on_box hη (fun z hz k _ ↦ hdir z hz k)
    (fun _ hz ↦ Finset.le_sup (f := fun z ↦ freezingUsed d η₁ dir₁ T z) hz)

/-- Truncating `η₀` to `latticeBox d t` leaves `freezingUnsettled` at the origin unchanged. -/
theorem freezingUnsettled_truncBox_eq (d : ℕ) (η₀ : (Fin d → ℤ) → ℕ)
    (dir : (Fin d → ℤ) → ℕ → Fin d × Bool) (t : ℕ) :
    freezingUnsettled d η₀ dir t 0 =
      freezingUnsettled d (fun z ↦ if z ∈ latticeBox d t then η₀ z else 0) dir t 0 :=
  (freezingState_eq_of_eq_on_box_all (R := 0) (T := t)
    (fun z hz ↦ by simp only [zero_add] at hz; simp [hz])
    (fun _ _ _ ↦ rfl) t le_rfl 0 (zero_mem_latticeBox d _)).2.2

end CausalConeLocality

/-! ### 5. Legal ARW Firing-Sequence Comparison -/

section LegalComparison

private lemma ofNat_addActive (n : ℕ) :
    (ARWState.ofNat n).addActive = ARWState.ofNat (n + 1) := by cases n <;> rfl

private lemma ofNat_subActive (n : ℕ) :
    (ARWState.ofNat (n + 1)).subActive = ARWState.ofNat n := by cases n <;> rfl

private lemma wordOdom_replicate {V : Type*} [DecidableEq V] (n : ℕ) (y z : V) :
    wordOdom (List.replicate n y) z = if y = z then n else 0 := by
  induction n with
  | zero => simp [wordOdom_nil]
  | succ n ih => rw [List.replicate_succ, wordOdom_cons, ih]; split_ifs <;> omega

private lemma add_latticeSignedBasis_ne_self {d : ℕ} (y : Fin d → ℤ) (p : Fin d × Bool) :
    y + latticeSignedBasis d p ≠ y := fun h ↦ by
  have hm := add_latticeSignedBasis_mem_latticeNeighbors y p
  rw [h] at hm; exact self_not_mem_latticeNeighbors y hm

private lemma freezingEdgeFlow_eq_zero_of_notMem {d : ℕ}
    (dir : (Fin d → ℤ) → ℕ → Fin d × Bool) (u s : (Fin d → ℤ) → ℕ) {y z : Fin d → ℤ}
    (h : y ∉ latticeNeighbors d z) : freezingEdgeFlow d dir u s y z = 0 := by
  rw [freezingEdgeFlow_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro _ _ heq
  exact h (latticeNeighbors_symm.mpr (heq ▸ add_latticeSignedBasis_mem_latticeNeighbors y _))

section FireHelpers
variable {d : ℕ} (dir : (Fin d → ℤ) → ℕ → Fin d × Bool) (sleep : (Fin d → ℤ) → ℕ → ℕ)

private lemma fire_one_block {Λ S : Finset (Fin d → ℤ)} (hS : S ⊆ Λ) {y : Fin d → ℤ} (hyS : y ∈ S)
    {m : ℕ} {u₀ : (Fin d → ℤ) → ℕ} (hu₀ : u₀ y = blockStart (sleep y) m)
    {η : (Fin d → ℤ) → ARWState} {c : (Fin d → ℤ) → ℕ}
    (hη : ∀ z ∈ S, η z = ARWState.ofNat (c z)) (hcy : 2 ≤ c y) :
    let γ := List.replicate (sleep y m + 1) y
    IsLegalSeqFrom Λ (stackOfDir dir sleep) u₀ η γ ∧
    ∀ z ∈ S, toppleOnFrom Λ (stackOfDir dir sleep) u₀ η γ z =
      ARWState.ofNat (c z - (if z = y then 1 else 0) +
        if y + latticeSignedBasis d (dir y m) = z then 1 else 0) := by
  have hyΛ : y ∈ Λ := hS hyS
  have hpc : 2 ≤ (η y).particleCount := by rw [hη y hyS, ARWState.particleCount_ofNat]; exact hcy
  have hact : (η y).IsActive := by rw [hη y hyS, ARWState.ofNat_isActive_iff]; omega
  have hpref : ∀ j ≤ sleep y m, IsLegalSeqFrom Λ (stackOfDir dir sleep) u₀ η (List.replicate j y) ∧
      toppleOnFrom Λ (stackOfDir dir sleep) u₀ η (List.replicate j y) = restrictConfig Λ η := by
    intro j hj; induction j with
    | zero => exact ⟨isLegalSeqFrom_nil _ _ _ _, toppleOnFrom_nil _ _ _ _⟩
    | succ j ih =>
      rcases ih (Nat.le_of_succ_le hj) with ⟨hleg, htop⟩
      have hfi : flatInstr ((stackOfDir dir sleep).move y) ((stackOfDir dir sleep).sleep y)
          (u₀ y + wordOdom (List.replicate j y) y) = .sleep := by
        rw [hu₀, wordOdom_replicate, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        exact flatInstr_blockStart_add_eq_sleep _ (sleep y) hj
      refine ⟨by rw [List.replicate_succ, isLegalSeqFrom_cons]
                 exact ⟨hleg, hyΛ, by simpa [htop, restrictConfig_apply, hyΛ] using hact⟩, ?_⟩
      rw [List.replicate_succ, toppleOnFrom_cons, hfi, applyInstr_sleep, htop,
        sleepTrans_of_two_le (by simpa [restrictConfig_apply, hyΛ] using hpc)]
      ext z; by_cases hz : z ∈ Λ <;> simp [restrictConfig_apply, hz]
  rcases hpref (sleep y m) le_rfl with ⟨hleg, htop⟩
  set w := y + latticeSignedBasis d (dir y m)
  have hfi : flatInstr ((stackOfDir dir sleep).move y) ((stackOfDir dir sleep).sleep y)
      (u₀ y + wordOdom (List.replicate (sleep y m) y) y) = .move w := by
    rw [hu₀, wordOdom_replicate, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact flatInstr_blockStart_add_eq_move _ (sleep y) m
  have hwy : y ≠ w := (add_latticeSignedBasis_ne_self y (dir y m)).symm
  refine ⟨by rw [List.replicate_succ, isLegalSeqFrom_cons]
             exact ⟨hleg, hyΛ, by simpa [htop, restrictConfig_apply, hyΛ] using hact⟩,
    fun z hzS ↦ ?_⟩
  have hzΛ : z ∈ Λ := hS hzS
  rw [List.replicate_succ, toppleOnFrom_cons, hfi, applyInstr_move, htop]
  simp only [restrictConfig_apply, hzΛ, ↓reduceIte]
  by_cases hzy : z = y
  · rw [hzy, moveTrans_apply_self hwy]
    simp only [restrictConfig_apply, hyΛ, ↓reduceIte, hη y hyS, hwy.symm, add_zero]
    obtain ⟨r, hr⟩ : ∃ r, c y = r + 1 := ⟨c y - 1, by omega⟩
    rw [hr, ofNat_subActive, Nat.add_sub_cancel]
  · by_cases hzw : z = w
    · subst hzw; rw [moveTrans_apply_target hwy, restrictConfig_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd hzΛ h, hη w hzS, ofNat_addActive]; simp [hzy]
    · rw [moveTrans_apply_of_ne hzy hzw]
      simp [restrictConfig_apply, hzΛ, hη z hzS, hzy, Ne.symm hzw]

private lemma fire_site_blocks {Λ S : Finset (Fin d → ℤ)} (hS : S ⊆ Λ) {y : Fin d → ℤ} (hyS : y ∈ S)
    (m : ℕ) : ∀ (k : ℕ) {u₀ : (Fin d → ℤ) → ℕ} {η : (Fin d → ℤ) → ARWState} {c : (Fin d → ℤ) → ℕ},
      u₀ y = blockStart (sleep y) m → (∀ z ∈ S, η z = ARWState.ofNat (c z)) →
      (0 < k → k + 1 ≤ c y) →
      let γ := List.replicate (blockStart (sleep y) (m + k) - blockStart (sleep y) m) y
      IsLegalSeqFrom Λ (stackOfDir dir sleep) u₀ η γ ∧
      ∀ z ∈ S, toppleOnFrom Λ (stackOfDir dir sleep) u₀ η γ z =
        ARWState.ofNat (c z - (if z = y then k else 0) +
          ((Finset.range k).filter fun j ↦ y + latticeSignedBasis d (dir y (m + j)) = z).card) := by
  intro k; induction k with
  | zero =>
    intro u₀ η c _ hη _
    simp only [Nat.sub_self, List.replicate_zero, Finset.range_zero, Finset.filter_empty,
      Finset.card_empty, ite_self, Nat.sub_zero, add_zero]
    exact ⟨isLegalSeqFrom_nil _ _ _ _, fun z hzS ↦ by simp [toppleOnFrom_nil, hS hzS, hη z hzS]⟩
  | succ k ih =>
    intro u₀ η c hu₀ hη hcy
    rcases ih hu₀ hη (fun _ ↦ le_trans (by omega) (hcy (Nat.succ_pos k))) with ⟨hleg_k, htop_k⟩
    set γ_k := List.replicate (blockStart (sleep y) (m + k) - blockStart (sleep y) m) y
    set γ_1 := List.replicate (sleep y (m + k) + 1) y
    have hle_mk := (blockStart_strictMono (sleep y)).monotone (Nat.le_add_right m k)
    have hrep : List.replicate (blockStart (sleep y) (m + (k + 1)) - blockStart (sleep y) m) y =
        γ_1 ++ γ_k := by
      rw [← List.replicate_add]; congr 1; rw [← Nat.add_assoc, blockStart_succ]; omega
    let c' : (Fin d → ℤ) → ℕ := fun z ↦ c z - (if z = y then k else 0) +
      ((Finset.range k).filter fun j ↦ y + latticeSignedBasis d (dir y (m + j)) = z).card
    have hu₀' : (fun x ↦ u₀ x + wordOdom γ_k x) y = blockStart (sleep y) (m + k) := by
      dsimp only; rw [hu₀, wordOdom_replicate]; simp only [↓reduceIte]; omega
    have h0y : ((Finset.range k).filter
        fun j ↦ y + latticeSignedBasis d (dir y (m + j)) = y).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun j _ ↦ add_latticeSignedBasis_ne_self y (dir y (m + j))
    have hcy' : 2 ≤ c' y := by
      have := hcy (Nat.succ_pos k); dsimp only [c']; simp only [↓reduceIte, h0y, add_zero]; omega
    rcases fire_one_block dir sleep hS hyS (m := m + k) (u₀ := fun x ↦ u₀ x + wordOdom γ_k x)
      hu₀' htop_k hcy' with ⟨hleg_1, htop_1⟩
    rw [hrep]
    refine ⟨(isLegalSeqFrom_append _ _ _ _ γ_1 γ_k).mpr ⟨hleg_k, hleg_1⟩, fun z hzS ↦ ?_⟩
    rw [toppleOnFrom_append, htop_1 z hzS]; congr 1
    have hcard : ((Finset.range (k + 1)).filter
        fun j ↦ y + latticeSignedBasis d (dir y (m + j)) = z).card =
        ((Finset.range k).filter fun j ↦ y + latticeSignedBasis d (dir y (m + j)) = z).card +
        if y + latticeSignedBasis d (dir y (m + k)) = z then 1 else 0 := by
      rw [Finset.range_add_one, Finset.filter_insert]; split_ifs
      · rw [Finset.card_insert_of_notMem (by simp), Nat.add_comm]
      · simp
    by_cases hzy : z = y
    · rw [hcard, hzy, h0y]
      simp only [↓reduceIte, add_latticeSignedBasis_ne_self y (dir y (m + k))]; omega
    · rw [hcard]; simp only [hzy, ↓reduceIte]; omega

private def fireSiteList (u k : (Fin d → ℤ) → ℕ) : List (Fin d → ℤ) → List (Fin d → ℤ)
  | [] => []
  | y :: L => List.replicate (blockStart (sleep y) (u y + k y) - blockStart (sleep y) (u y)) y ++
      fireSiteList u k L

private lemma wordOdom_fireSiteList (u k : (Fin d → ℤ) → ℕ) :
    ∀ (L : List (Fin d → ℤ)), L.Nodup → ∀ z : Fin d → ℤ,
      wordOdom (fireSiteList sleep u k L) z =
        if z ∈ L then blockStart (sleep z) (u z + k z) - blockStart (sleep z) (u z) else 0
  | [], _, z => by simp [fireSiteList, wordOdom_nil]
  | y :: L, hnd, z => by
    rw [List.nodup_cons] at hnd
    rw [fireSiteList, wordOdom_append, wordOdom_replicate, wordOdom_fireSiteList u k L hnd.2 z]
    by_cases hzy : z = y
    · rw [hzy]; simp [hnd.1]
    · simp [Ne.symm hzy, hzy]

private lemma fire_site_list_spec {Λ S : Finset (Fin d → ℤ)} (hS : S ⊆ Λ)
    (u k : (Fin d → ℤ) → ℕ) {u₀ : (Fin d → ℤ) → ℕ} {η : (Fin d → ℤ) → ARWState}
    {c : (Fin d → ℤ) → ℕ} (hη : ∀ z ∈ S, η z = ARWState.ofNat (c z)) :
    ∀ (L : List (Fin d → ℤ)), L.Nodup → (∀ y ∈ L, y ∈ S) →
      (∀ y ∈ L, u₀ y = blockStart (sleep y) (u y)) → (∀ y ∈ L, 0 < k y → k y + 1 ≤ c y) →
      IsLegalSeqFrom Λ (stackOfDir dir sleep) u₀ η (fireSiteList sleep u k L) ∧
      ∀ z ∈ S, toppleOnFrom Λ (stackOfDir dir sleep) u₀ η (fireSiteList sleep u k L) z =
        ARWState.ofNat (c z - (if z ∈ L then k z else 0) +
          (L.map fun w ↦ freezingEdgeFlow d dir u k w z).sum) := by
  intro L; induction L with
  | nil => intro _ _ _ _; exact ⟨isLegalSeqFrom_nil _ _ _ _, fun z hzS ↦ by
      simp [fireSiteList, toppleOnFrom_nil, hS hzS, hη z hzS]⟩
  | cons y L ih =>
    intro hnd hsub hu₀ hcy; rw [List.nodup_cons] at hnd
    rcases ih hnd.2 (fun w hw ↦ hsub w (List.mem_cons_of_mem y hw))
      (fun w hw ↦ hu₀ w (List.mem_cons_of_mem y hw))
      (fun w hw ↦ hcy w (List.mem_cons_of_mem y hw)) with ⟨hleg_L, htop_L⟩
    let c' : (Fin d → ℤ) → ℕ := fun z ↦ c z - (if z ∈ L then k z else 0) +
      (L.map fun w ↦ freezingEdgeFlow d dir u k w z).sum
    have hu₀' : (fun x ↦ u₀ x + wordOdom (fireSiteList sleep u k L) x) y =
        blockStart (sleep y) (u y) := by
      dsimp only; rw [wordOdom_fireSiteList sleep u k L hnd.2 y]
      simp [hnd.1, hu₀ y List.mem_cons_self]
    have hcy' : 0 < k y → k y + 1 ≤ c' y := fun hpos ↦ by
      have := hcy y List.mem_cons_self hpos; dsimp only [c']; simp only [hnd.1, ↓reduceIte]; omega
    rcases fire_site_blocks dir sleep hS (hsub y List.mem_cons_self) (u y) (k y)
      (u₀ := fun x ↦ u₀ x + wordOdom (fireSiteList sleep u k L) x)
      hu₀' htop_L hcy' with ⟨hleg_y, htop_y⟩
    rw [fireSiteList]
    refine ⟨(isLegalSeqFrom_append _ _ _ _ _ _).mpr ⟨hleg_L, hleg_y⟩, fun z hzS ↦ ?_⟩
    rw [toppleOnFrom_append, htop_y z hzS]; congr 1
    rw [List.map_cons, List.sum_cons, ← freezingEdgeFlow_def]
    by_cases hzy : z = y
    · have hky : k y ≤ c y := by
        by_cases hpos : 0 < k y
        · have := hcy y List.mem_cons_self hpos; omega
        · omega
      have h0 := freezingEdgeFlow_eq_zero_of_notMem dir u k (self_not_mem_latticeNeighbors y)
      rw [hzy, h0]; simp only [List.mem_cons_self, hnd.1, ↓reduceIte]; omega
    · simp only [hzy, List.mem_cons, false_or, ↓reduceIte]; omega

private lemma exists_legalSeq_freezing (η₀ : (Fin d → ℤ) → ℕ) (R t : ℕ) (htR : t ≤ R) :
    ∀ s ≤ t, ∃ α : List (Fin d → ℤ),
      IsLegalSeq (latticeBox d R) (stackOfDir dir sleep) (initConfig η₀) α ∧
      ∀ z ∈ latticeBox d (R - s),
        wordOdom α z = blockStart (sleep z) (freezingUsed d η₀ dir s z) ∧
        toppleOn (latticeBox d R) (stackOfDir dir sleep) (initConfig η₀) α z =
          ARWState.ofNat (freezingTotalCount d η₀ dir s z) := by
  set Λ := latticeBox d R; set ω := stackOfDir dir sleep
  intro s hs; induction s with
  | zero =>
    refine ⟨[], isLegalSeq_nil _ _ _, fun z hz ↦ ?_⟩
    have hzΛ : z ∈ Λ := by simpa [Λ] using hz
    simp [wordOdom_nil, toppleOn_nil, restrictConfig_apply, hzΛ, initConfig_apply]
  | succ s ih =>
    rcases ih (Nat.le_of_succ_le hs) with ⟨α, hα, hspec⟩
    set S := latticeBox d (R - s); set L := S.toList
    have hS : S ⊆ Λ := latticeBox_mono (Nat.sub_le R s)
    have hnd : L.Nodup := Finset.nodup_toList S
    have hsub : ∀ y ∈ L, y ∈ S := fun y hy ↦ Finset.mem_toList.mp hy
    have hcy : ∀ y ∈ L, 0 < freezingUnsettled d η₀ dir s y →
        freezingUnsettled d η₀ dir s y + 1 ≤ freezingTotalCount d η₀ dir s y := fun y _ hpos ↦ by
      rw [freezingTotalCount_def, freezingFrozen_of_unsettled_pos d η₀ dir s y hpos]; simp
    rcases fire_site_list_spec dir sleep hS (freezingUsed d η₀ dir s)
      (freezingUnsettled d η₀ dir s) (fun z hz ↦ (hspec z hz).2) L hnd hsub
      (fun y hy ↦ (hspec y (hsub y hy)).1) hcy with ⟨hleg_L, htop_L⟩
    let β := fireSiteList sleep (freezingUsed d η₀ dir s) (freezingUnsettled d η₀ dir s) L
    refine ⟨β ++ α, (isLegalSeq_append _ _ _ β α).mpr ⟨hα, hleg_L⟩, fun z hz ↦ ?_⟩
    have hzS : z ∈ S := latticeBox_mono (by omega) hz
    have hmemL : z ∈ L := Finset.mem_toList.mpr hzS
    constructor
    · rw [wordOdom_append, wordOdom_fireSiteList sleep _ _ L hnd z,
        ite_eq_left_iff.mpr fun h ↦ absurd hmemL h, (hspec z hzS).1, freezingUsed_succ]
      have := (blockStart_strictMono (sleep z)).monotone
        (Nat.le_add_right (freezingUsed d η₀ dir s z) (freezingUnsettled d η₀ dir s z))
      omega
    · rw [toppleOn_append, htop_L z hzS, ite_eq_left_iff.mpr fun h ↦ absurd hmemL h]; congr 1
      have hsum_eq : (L.map fun w ↦ freezingEdgeFlow d dir
          (freezingUsed d η₀ dir s) (freezingUnsettled d η₀ dir s) w z).sum =
          freezingInCount d dir (freezingUsed d η₀ dir s) (freezingUnsettled d η₀ dir s) z := by
        have hlist : (L.map fun w ↦ freezingEdgeFlow d dir
            (freezingUsed d η₀ dir s) (freezingUnsettled d η₀ dir s) w z).sum =
            ∑ w ∈ S, freezingEdgeFlow d dir
              (freezingUsed d η₀ dir s) (freezingUnsettled d η₀ dir s) w z := by
          rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
        rw [hlist, freezingInCount_def]
        have hnbr : latticeNeighbors d z ⊆ S := fun w hw ↦ by
          rw [mem_latticeBox_iff] at hz ⊢
          have := siteInfNorm_le_add_one_of_mem_latticeNeighbors hw; omega
        exact (Finset.sum_subset hnbr fun w _ hw ↦
          freezingEdgeFlow_eq_zero_of_notMem dir _ _ hw).symm
      rw [hsum_eq]
      have hbal := freezingTotalCount_succ_add_unsettled d η₀ dir s z
      have : freezingUnsettled d η₀ dir s z ≤ freezingTotalCount d η₀ dir s z := by
        rw [freezingTotalCount_def]; omega
      omega

end FireHelpers

/-- Freezing odometer is bounded by the infinite-volume ARW flat odometer for every `sleep`. -/
theorem freezingUsed_le_infiniteFlatOdometer (d : ℕ) (η₀ : (Fin d → ℤ) → ℕ)
    (dir : (Fin d → ℤ) → ℕ → Fin d × Bool) (sleep : (Fin d → ℤ) → ℕ → ℕ)
    (t : ℕ) (x : Fin d → ℤ) :
    (freezingUsed d η₀ dir t x : ℕ∞) ≤ infiniteFlatOdometer d η₀ (stackOfDir dir sleep) x := by
  set R := siteInfNorm x + t
  rcases exists_legalSeq_freezing dir sleep η₀ R t (Nat.le_add_left t _) t le_rfl with
    ⟨α, hα, hspec⟩
  have hwod := (hspec x (mem_latticeBox_iff.mpr (by omega))).1
  calc (freezingUsed d η₀ dir t x : ℕ∞)
      ≤ (blockStart (sleep x) (freezingUsed d η₀ dir t x) : ℕ∞) :=
        ENat.natCast_le_natCast.mpr (le_blockStart (sleep x) _)
    _ = (wordOdom α x : ℕ∞) := by rw [hwod]
    _ ≤ leastActionFlatOdometer (latticeBox d R) (initConfig η₀) (stackOfDir dir sleep) x :=
        le_iSup₂ (f := fun β _ ↦ (wordOdom β x : ℕ∞)) α hα
    _ ≤ infiniteFlatOdometer d η₀ (stackOfDir dir sleep) x :=
        leastActionFlatOdometer_le_infiniteFlatOdometer (latticeBox d R) η₀ _ x

private lemma exists_eventually_const_of_mono_le :
    ∀ (B : ℕ) (f : ℕ → ℕ), Monotone f → (∀ t, f t ≤ B) → ∃ T : ℕ, ∀ t ≥ T, f t = f T
  | 0, f, _, hle => ⟨0, fun t _ ↦ by have := hle t; have := hle 0; omega⟩
  | B + 1, f, hmono, hle => by
    by_cases hex : ∃ t₀ : ℕ, B + 1 ≤ f t₀
    · rcases hex with ⟨t₀, ht₀⟩
      exact ⟨t₀, fun t ht ↦ by have := hmono ht; have := hle t; have := hle t₀; omega⟩
    · push Not at hex
      exact exists_eventually_const_of_mono_le B f hmono fun t ↦ Nat.lt_succ_iff.mp (hex t)

/-- Under local fixation of ARW, the unsettled particle count at every site is eventually zero. -/
theorem eventually_freezingUnsettled_eq_zero_of_fixatesLocally
    {d : ℕ} {η₀ : (Fin d → ℤ) → ℕ} {dir : (Fin d → ℤ) → ℕ → Fin d × Bool}
    {sleep : (Fin d → ℤ) → ℕ → ℕ}
    (hfix : FixatesLocally d η₀ (stackOfDir dir sleep)) (x : Fin d → ℤ) :
    ∀ᶠ t : ℕ in Filter.atTop, freezingUnsettled d η₀ dir t x = 0 := by
  have hfin := (fixatesLocally_iff_infiniteFlatOdometer η₀ (stackOfDir dir sleep)).mp hfix x
  let B := (infiniteFlatOdometer d η₀ (stackOfDir dir sleep) x).toNat
  have hB : infiniteFlatOdometer d η₀ (stackOfDir dir sleep) x = (B : ℕ∞) :=
    (ENat.natCast_toNat hfin.ne).symm
  have hle : ∀ t, freezingUsed d η₀ dir t x ≤ B := fun t ↦
    ENat.natCast_le_natCast.mp (hB ▸ freezingUsed_le_infiniteFlatOdometer d η₀ dir sleep t x)
  rcases exists_eventually_const_of_mono_le B (fun t ↦ freezingUsed d η₀ dir t x)
      (fun _ _ h ↦ freezingUsed_mono d η₀ dir x h) hle with ⟨T, hT⟩
  refine Filter.eventually_atTop.mpr ⟨T, fun t ht ↦ ?_⟩
  have h1 := hT t ht; have h2 := hT (t + 1) (Nat.le_succ_of_le ht)
  rw [freezingUsed_succ] at h2; omega

end LegalComparison

end PaperLib.ProbabilityTheory
