module

public import PaperLib.Dynamics.Topological.Recurrence
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import Mathlib.Dynamics.SymbolicDynamics.Basic

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein

/-!
# Switched Matrix Products, Stability, and the Joint and Generalized Spectral Radii

Foundational theory of discrete-time switched linear systems and matrix semigroups over arbitrary
and finite switching alphabets:
1. Symbolic shift iterations (`SymbolicDynamics.FullShift.shift_one_iterate`), cylinder recurrence
   characterizations on discrete alphabets
   (`SymbolicDynamics.FullShift.isRecurrentPt_shift_one_iff`,
   `SymbolicDynamics.FullShift.isRecurrentPt_shift_one_iff_atTop`), and periodic switching signals
   (`SymbolicDynamics.FullShift.periodicSignal`).
2. Finite-word left matrix products $S_{w_\ell} \cdots S_{w_1}$ (`Matrix.finWordProd`) and infinite
   switched trajectory products (`Matrix.switchedProd`), their cocycle identity under the symbolic
   shift (`Matrix.switchedProd_add`), finite-prefix congruence, and product-topology continuity.
3. Pointwise switched stability (`Matrix.IsSwitchedStableAt`), absolute stability across all
   switching signals (`Matrix.IsAbsolutelyStable`), periodic switching stability via the real Perron
   root (`Matrix.IsPeriodicallySwitchedStable`), uniform product boundedness
   (`Matrix.IsProductBounded`), and the extremal Barabanov/Kozyrev–Rota–Strang seminorm
   (`Matrix.IsProductBounded.extremalSeminorm`).
4. Maximal finite-word operator norms (`Matrix.maxWordOpNorm`), the Rota–Strang joint spectral
   radius (`Matrix.switchedJointSpectralRadius`) and its Fekete/Gelfand limit
   (`Matrix.tendsto_maxWordOpNorm_rpow_switchedJointSpectralRadius`), maximal finite-word Perron
   roots (`Matrix.maxWordPerronRoot`), the Daubechies–Lagarias generalized spectral radius
   (`Matrix.generalizedSpectralRadius`), the spectral finiteness property
   (`Matrix.HasSpectralFiniteness`), and the four-way compactness equivalence for absolute stability
   (`Matrix.isAbsolutelyStable_tfae`).
5. Concrete `Fin 2` non-vacuity and separation witnesses (`Matrix.finTwoContractingPair`,
   `Matrix.finTwoNilpotentSwitchPair`).

## Main declarations

* `SymbolicDynamics.FullShift.shift_one_iterate`,
  `SymbolicDynamics.FullShift.isRecurrentPt_shift_one_iff`,
  `SymbolicDynamics.FullShift.isRecurrentPt_shift_one_iff_atTop`,
  `SymbolicDynamics.FullShift.periodicSignal`,
  `SymbolicDynamics.FullShift.isPeriodicPt_shift_one_periodicSignal`,
  `SymbolicDynamics.FullShift.isRecurrentPt_shift_one_periodicSignal`.
* `Matrix.finWordProd`, `Matrix.finWordProd_add`, `Matrix.finWordProd_append`,
  `Matrix.switchedProd`, `Matrix.switchedProd_eq_finWordProd`, `Matrix.switchedProd_add`,
  `Matrix.switchedProd_congr`, `Matrix.continuous_switchedProd`.
* `Matrix.IsSwitchedStableAt`, `Matrix.IsAbsolutelyStable`,
  `Matrix.IsPeriodicallySwitchedStable`, `Matrix.isSwitchedStableAt_periodicSignal_iff`,
  `Matrix.IsProductBounded`, `Matrix.IsProductBounded.extremalSeminorm`.
* `Matrix.maxWordOpNorm`, `Matrix.submultiplicative_maxWordOpNorm`,
  `Matrix.switchedJointSpectralRadius`,
  `Matrix.tendsto_maxWordOpNorm_rpow_switchedJointSpectralRadius`,
  `Matrix.maxWordPerronRoot`, `Matrix.generalizedSpectralRadius`,
  `Matrix.generalizedSpectralRadius_le_switchedJointSpectralRadius`, `Matrix.HasSpectralFiniteness`.
* `Matrix.isAbsolutelyStable_tfae`,
  `Matrix.isAbsolutelyStable_iff_switchedJointSpectralRadius_lt_one`,
  `Matrix.IsAbsolutelyStable.generalizedSpectralRadius_lt_one`,
  `Matrix.finTwoContractingPair`, `Matrix.finTwoNilpotentSwitchPair`.

## References

* Xiongping Dai, Yu Huang, Mingqing Xiao, *Stability Criteria via Common Non-strict Lyapunov
  Matrix for Discrete-time Linear Switched Systems*, arXiv:1108.0239 (2011) (source licensed
  under CC BY 3.0).
-/

public section

open Filter Set
open scoped Topology Matrix NNReal ENNReal

/-! ### 1. Symbolic shift iterations, cylinder recurrence, and periodic switching signals -/

namespace SymbolicDynamics.FullShift

/-- Iterating the unit left shift `shift (1 : ℕ)` `m` times on `ℕ → κ` coincides with `shift m`. -/
@[simp]
theorem shift_one_iterate {κ : Type*} (m : ℕ) (σ : ℕ → κ) :
    (shift (1 : ℕ))^[m] σ = shift m σ := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', ih, ← shift_add]

section Recurrence

variable {κ : Type*} [TopologicalSpace κ]

/-- Cofinal finite-prefix repetition characterization of recurrence under `shift (1 : ℕ)` for a
discrete alphabet `κ`: `σ` is recurrent if and only if every prefix of length `l` reappears at
arbitrarily large positive shifts `m ≥ M + 1`. -/
theorem isRecurrentPt_shift_one_iff_atTop [DiscreteTopology κ] {σ : ℕ → κ} :
    Dynamics.IsRecurrentPt (shift (1 : ℕ)) σ ↔
      ∀ l M : ℕ, ∃ m ≥ M + 1, ∀ i < l, σ (m + i) = σ i := by
  constructor
  · intro h l M
    have hopen : IsOpen (cylinder (Finset.range l) σ) := isOpen_cylinder (Finset.range l) σ
    obtain ⟨m, hm, hcyl⟩ := Dynamics.isRecurrentPt_iff_isOpen.mp h
      (cylinder (Finset.range l) σ) hopen (fun _ _ ↦ rfl) (M + 1)
    rw [shift_one_iterate, mem_cylinder] at hcyl
    exact ⟨m, hm, fun i hi ↦ hcyl i (Finset.mem_range.mpr hi)⟩
  · intro h
    rw [Dynamics.isRecurrentPt_iff_forall_nhds]
    intro U hU M
    rw [nhds_pi, Filter.mem_pi] at hU
    obtain ⟨I, hI, t, ht, htU⟩ := hU
    classical
    let F : Finset ℕ := hI.toFinset
    obtain ⟨m, hm, hpre⟩ := h (F.sup id + 1) M
    refine ⟨m, by omega, htU ?_⟩
    rw [shift_one_iterate]
    intro i hiI
    have hil : i < F.sup id + 1 :=
      Nat.lt_succ_of_le (Finset.le_sup (f := id) (hI.mem_toFinset.mpr hiI))
    change σ (m + i) ∈ t i
    rw [hpre i hil]
    exact mem_of_mem_nhds (ht i)

/-- Finite-prefix repetition characterization of recurrence under `shift (1 : ℕ)` for a discrete
alphabet `κ`: `σ` is recurrent if and only if every prefix of length `l` reappears at some positive
shift `m ≥ 1`. -/
theorem isRecurrentPt_shift_one_iff [DiscreteTopology κ] {σ : ℕ → κ} :
    Dynamics.IsRecurrentPt (shift (1 : ℕ)) σ ↔
      ∀ l : ℕ, ∃ m ≥ 1, ∀ i < l, σ (m + i) = σ i := by
  rw [isRecurrentPt_shift_one_iff_atTop]
  refine ⟨fun h l ↦ h l 0, fun h l M ↦ ?_⟩
  have hiter : ∀ k L : ℕ, ∃ m ≥ k + 1, ∀ i < L, σ (m + i) = σ i := fun k ↦ by
    induction k with
    | zero => exact fun L ↦ h L
    | succ k ih =>
      intro L
      obtain ⟨m₁, hm₁, h₁⟩ := h L
      obtain ⟨m₂, hm₂, h₂⟩ := ih (m₁ + L)
      refine ⟨m₂ + m₁, by omega, fun i hi ↦ ?_⟩
      rw [add_assoc, h₂ (m₁ + i) (by omega), h₁ i hi]
  exact hiter M l

/-- Periodic infinite signal on `ℕ` obtained by repeating a finite word `w : Fin m → κ` of positive
length `m > 0`. -/
def periodicSignal {κ : Type*} {m : ℕ} (hm : 0 < m) (w : Fin m → κ) : ℕ → κ :=
  fun n ↦ w ⟨n % m, Nat.mod_lt n hm⟩

/-- Definitional unfolding of `SymbolicDynamics.FullShift.periodicSignal`. -/
theorem periodicSignal_def {κ : Type*} {m : ℕ} (hm : 0 < m) (w : Fin m → κ) :
    periodicSignal hm w = fun n ↦ w ⟨n % m, Nat.mod_lt n hm⟩ := by rfl

/-- Coordinate evaluation of `SymbolicDynamics.FullShift.periodicSignal`. -/
@[simp, grind =]
theorem periodicSignal_apply {κ : Type*} {m : ℕ} (hm : 0 < m) (w : Fin m → κ) (n : ℕ) :
    periodicSignal hm w n = w ⟨n % m, Nat.mod_lt n hm⟩ := by rfl

/-- Every `periodicSignal hm w` is a periodic point of `shift (1 : ℕ)` of period `m`. -/
theorem isPeriodicPt_shift_one_periodicSignal {κ : Type*} {m : ℕ} (hm : 0 < m) (w : Fin m → κ) :
    Function.IsPeriodicPt (shift (1 : ℕ)) m (periodicSignal hm w) := by
  rw [Function.IsPeriodicPt, Function.IsFixedPt, shift_one_iterate]
  ext n
  simp [Nat.add_mod_left]

/-- Every `periodicSignal hm w` is recurrent under `shift (1 : ℕ)` for any topology on `κ`. -/
theorem isRecurrentPt_shift_one_periodicSignal {m : ℕ} (hm : 0 < m) (w : Fin m → κ) :
    Dynamics.IsRecurrentPt (shift (1 : ℕ)) (periodicSignal hm w) :=
  (Dynamics.isUniformlyRecurrentPt_of_isPeriodicPt hm
    (isPeriodicPt_shift_one_periodicSignal hm w)).isRecurrentPt

end Recurrence

end SymbolicDynamics.FullShift

/-! ### 2. Finite-word and infinite-signal switched matrix products -/

namespace Matrix

section SwitchedProducts

variable {κ ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]

/-- Left-ordered finite-word matrix product $S_{w_{\ell-1}} \cdots S_{w_0}$ associated with a mode
family `S : κ → Matrix ι ι R` and a word `w : Fin l → κ`. -/
def finWordProd (S : κ → Matrix ι ι R) : {l : ℕ} → (Fin l → κ) → Matrix ι ι R
  | 0, _ => 1
  | _ + 1, w => S (w (Fin.last _)) * finWordProd S (Fin.init w)

/-- The empty-word product `finWordProd S w` (`l = 0`) is the identity matrix `1`. -/
@[simp, grind =]
theorem finWordProd_zero (S : κ → Matrix ι ι R) (w : Fin 0 → κ) : finWordProd S w = 1 := by rfl

/-- Recursive step for `finWordProd` on a word of length `l + 1`. -/
@[simp, grind =]
theorem finWordProd_succ (S : κ → Matrix ι ι R) {l : ℕ} (w : Fin (l + 1) → κ) :
    finWordProd S w = S (w (Fin.last l)) * finWordProd S (Fin.init w) := by rfl

/-- For a single-letter word `w : Fin 1 → κ`, `finWordProd S w = S (w 0)`. -/
theorem finWordProd_one (S : κ → Matrix ι ι R) (w : Fin 1 → κ) :
    finWordProd S w = S (w 0) := by
  rw [finWordProd_succ, finWordProd_zero, mul_one]; rfl

/-- For a two-letter word `w : Fin 2 → κ`, `finWordProd S w = S (w 1) * S (w 0)`. -/
theorem finWordProd_two (S : κ → Matrix ι ι R) (w : Fin 2 → κ) :
    finWordProd S w = S (w 1) * S (w 0) := by
  rw [finWordProd_succ, finWordProd_one]; rfl

private lemma finWordProd_cast (S : κ → Matrix ι ι R) {l₁ l₂ : ℕ} (h : l₁ = l₂)
    (w : Fin l₂ → κ) : finWordProd S (w ∘ Fin.cast h) = finWordProd S w := by
  subst h; rfl

/-- Splitting identity for `finWordProd` over a word `w : Fin (n + m) → κ` into its suffix of length
`m` (applied left/last) times its prefix of length `n` (applied right/first). -/
theorem finWordProd_add (S : κ → Matrix ι ι R) {n m : ℕ} (w : Fin (n + m) → κ) :
    finWordProd S w =
      finWordProd S (fun i : Fin m ↦ w (Fin.natAdd n i)) *
        finWordProd S (fun i : Fin n ↦ w (Fin.castAdd m i)) := by
  induction m with
  | zero => rw [finWordProd_zero, one_mul]; rfl
  | succ m ih =>
    rw [finWordProd_succ, finWordProd_succ, ih (Fin.init w), ← mul_assoc]
    have hlast : Fin.natAdd n (Fin.last m) = Fin.last (n + m) := by ext; simp
    have hinit_nat : (fun i : Fin m ↦ Fin.init w (Fin.natAdd n i)) =
        Fin.init (fun i : Fin (m + 1) ↦ w (Fin.natAdd n i)) := by ext i; simp [Fin.init]
    have hinit_cast : (fun i : Fin n ↦ Fin.init w (Fin.castAdd m i)) =
        fun i : Fin n ↦ w (Fin.castAdd (m + 1) i) := by rfl
    rw [hlast, hinit_nat, hinit_cast]
    rfl

/-- Product identity for `finWordProd` on a concatenation `Fin.append u v` of finite words. -/
@[simp, grind =]
theorem finWordProd_append (S : κ → Matrix ι ι R) {n m : ℕ} (u : Fin n → κ) (v : Fin m → κ) :
    finWordProd S (Fin.append u v) = finWordProd S v * finWordProd S u := by
  rw [finWordProd_add]; simp

/-- Infinite-signal switched matrix product $\Phi_\sigma(n) = S_{\sigma(n-1)} \cdots S_{\sigma(0)}$
at horizon `n : ℕ` for a mode family `S : κ → Matrix ι ι R` and signal `σ : ℕ → κ`. -/
def switchedProd (S : κ → Matrix ι ι R) (σ : ℕ → κ) (n : ℕ) : Matrix ι ι R :=
  Nat.rec 1 (fun k acc ↦ S (σ k) * acc) n

/-- Definitional unfolding of `Matrix.switchedProd`. -/
theorem switchedProd_def (S : κ → Matrix ι ι R) (σ : ℕ → κ) (n : ℕ) :
    switchedProd S σ n = Nat.rec 1 (fun k acc ↦ S (σ k) * acc) n := by rfl

/-- At horizon `0`, `switchedProd S σ 0` is the identity matrix `1`. -/
@[simp, grind =]
theorem switchedProd_zero (S : κ → Matrix ι ι R) (σ : ℕ → κ) : switchedProd S σ 0 = 1 := by rfl

/-- One-step transition identity `switchedProd S σ (n + 1) = S (σ n) * switchedProd S σ n`. -/
@[simp, grind =]
theorem switchedProd_succ (S : κ → Matrix ι ι R) (σ : ℕ → κ) (n : ℕ) :
    switchedProd S σ (n + 1) = S (σ n) * switchedProd S σ n := by rfl

/-- At horizon `1`, `switchedProd S σ 1 = S (σ 0)`. -/
theorem switchedProd_one (S : κ → Matrix ι ι R) (σ : ℕ → κ) :
    switchedProd S σ 1 = S (σ 0) := by simp

/-- Agreement between `switchedProd S σ l` and `finWordProd` on the length-`l` prefix of `σ`. -/
theorem switchedProd_eq_finWordProd (S : κ → Matrix ι ι R) (σ : ℕ → κ) (l : ℕ) :
    switchedProd S σ l = finWordProd S (fun i : Fin l ↦ σ i.val) := by
  induction l with
  | zero => simp
  | succ l ih => rw [switchedProd_succ, finWordProd_succ, ih]; rfl

/-- Multiplicative cocycle identity for `switchedProd` over the symbolic shift
`SymbolicDynamics.FullShift.shift`. -/
theorem switchedProd_add (S : κ → Matrix ι ι R) (σ : ℕ → κ) (m n : ℕ) :
    switchedProd S σ (m + n) =
      switchedProd S (SymbolicDynamics.FullShift.shift n σ) m * switchedProd S σ n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, switchedProd_succ, switchedProd_succ, ih, ← mul_assoc,
      SymbolicDynamics.FullShift.shift_apply, add_comm n m]

/-- `switchedProd S σ n` depends only on the values `σ i` for `i < n`. -/
theorem switchedProd_congr (S : κ → Matrix ι ι R) {σ τ : ℕ → κ} {n : ℕ}
    (h : ∀ i < n, σ i = τ i) : switchedProd S σ n = switchedProd S τ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [switchedProd_succ, switchedProd_succ, h n (Nat.lt_succ_self n),
      ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi)]

/-- For a discrete switching alphabet `κ` and any topological semiring `R`, the finite-horizon
product map `σ ↦ switchedProd S σ n` is continuous on `ℕ → κ`. -/
theorem continuous_switchedProd [TopologicalSpace κ] [DiscreteTopology κ] [TopologicalSpace R]
    (S : κ → Matrix ι ι R) (n : ℕ) : Continuous fun σ : ℕ → κ ↦ switchedProd S σ n := by
  have heq : (fun σ : ℕ → κ ↦ switchedProd S σ n) =
      (finWordProd S) ∘ (fun (σ : ℕ → κ) (i : Fin n) ↦ σ i.val) := by
    ext σ : 1; exact switchedProd_eq_finWordProd S σ n
  rw [heq]
  exact continuous_of_discreteTopology.comp (continuous_pi fun i : Fin n ↦ continuous_apply i.val)

private lemma shift_mul_periodicSignal {m : ℕ} (hm : 0 < m) (w : Fin m → κ) (q : ℕ) :
    SymbolicDynamics.FullShift.shift (q * m) (SymbolicDynamics.FullShift.periodicSignal hm w) =
      SymbolicDynamics.FullShift.periodicSignal hm w := by
  ext k; simp

private lemma switchedProd_periodicSignal_period (S : κ → Matrix ι ι R) {m : ℕ} (hm : 0 < m)
    (w : Fin m → κ) :
    switchedProd S (SymbolicDynamics.FullShift.periodicSignal hm w) m = finWordProd S w := by
  rw [switchedProd_eq_finWordProd]
  congr 1; ext ⟨i, hi⟩; simp [Nat.mod_eq_of_lt hi]

private lemma switchedProd_periodicSignal_mul (S : κ → Matrix ι ι R) {m : ℕ} (hm : 0 < m)
    (w : Fin m → κ) (q : ℕ) :
    switchedProd S (SymbolicDynamics.FullShift.periodicSignal hm w) (q * m) =
      (finWordProd S w) ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, add_comm, switchedProd_add, shift_mul_periodicSignal,
      switchedProd_periodicSignal_period, ih, pow_succ']

private lemma switchedProd_periodicSignal_div_mod (S : κ → Matrix ι ι R) {m : ℕ} (hm : 0 < m)
    (w : Fin m → κ) (n : ℕ) :
    switchedProd S (SymbolicDynamics.FullShift.periodicSignal hm w) n =
      switchedProd S (SymbolicDynamics.FullShift.periodicSignal hm w) (n % m) *
        (finWordProd S w) ^ (n / m) := by
  conv_lhs => rw [← Nat.mod_add_div n m, mul_comm m (n / m)]
  rw [switchedProd_add, shift_mul_periodicSignal, switchedProd_periodicSignal_mul]

end SwitchedProducts

/-! ### 3. Switched stability, periodic stability, product boundedness, and extremal seminorm -/

section StabilityAndBoundedness

variable {κ ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Matrix.Norms.L2Operator in
private lemma norm_toLp_two_mulVec_le_l2_opNorm (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    ‖WithLp.toLp 2 (A *ᵥ x)‖ ≤ ‖A‖ * ‖WithLp.toLp 2 x‖ := by
  rw [← toEuclideanCLM_toLp, cstar_norm_def]
  exact (toEuclideanCLM (n := ι) (𝕜 := ℝ) A).le_opNorm (WithLp.toLp 2 x)

/-- Asymptotic stability of the switched linear system `S` along a specific switching signal
`σ : ℕ → κ`, defined by `switchedProd S σ n → 0` as `n → ∞`. -/
def IsSwitchedStableAt (S : κ → Matrix ι ι ℝ) (σ : ℕ → κ) : Prop :=
  Tendsto (switchedProd S σ) atTop (𝓝 0)

/-- Definitional unfolding of `Matrix.IsSwitchedStableAt`. -/
theorem isSwitchedStableAt_def (S : κ → Matrix ι ι ℝ) (σ : ℕ → κ) :
    IsSwitchedStableAt S σ = Tendsto (switchedProd S σ) atTop (𝓝 0) := by rfl

/-- Simp characterization of `Matrix.IsSwitchedStableAt`. -/
@[simp, grind =]
theorem isSwitchedStableAt_iff {S : κ → Matrix ι ι ℝ} {σ : ℕ → κ} :
    IsSwitchedStableAt S σ ↔ Tendsto (switchedProd S σ) atTop (𝓝 0) := Iff.rfl

/-- Trajectory characterization of `IsSwitchedStableAt`: `switchedProd S σ n → 0` if and only if
every state trajectory `switchedProd S σ n *ᵥ x` converges to `0`. -/
theorem isSwitchedStableAt_iff_forall_mulVec {S : κ → Matrix ι ι ℝ} {σ : ℕ → κ} :
    IsSwitchedStableAt S σ ↔
      ∀ x : ι → ℝ, Tendsto (fun n ↦ switchedProd S σ n *ᵥ x) atTop (𝓝 0) := by
  rw [isSwitchedStableAt_iff]
  constructor
  · intro h x
    have hcont : Continuous fun M : Matrix ι ι ℝ ↦ M *ᵥ x := by fun_prop
    have hlim : Tendsto (fun n ↦ switchedProd S σ n *ᵥ x) atTop (𝓝 ((0 : Matrix ι ι ℝ) *ᵥ x)) :=
      (hcont.tendsto 0).comp h
    rwa [zero_mulVec] at hlim
  · intro h
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have hcol := tendsto_pi_nhds.mp (h (Pi.single j 1)) i
    simpa using hcol.congr fun n ↦ by simp

open scoped Matrix.Norms.L2Operator in
/-- Euclidean `L²` operator-norm characterization of `IsSwitchedStableAt`. -/
theorem isSwitchedStableAt_iff_l2_opNorm {S : κ → Matrix ι ι ℝ} {σ : ℕ → κ} :
    IsSwitchedStableAt S σ ↔ Tendsto (fun n ↦ ‖switchedProd S σ n‖) atTop (𝓝 0) := by
  rw [isSwitchedStableAt_iff, tendsto_zero_iff_norm_tendsto_zero]

/-- If the shifted tail signal `shift m σ` is switched-stable for `S`, then so is `σ`. -/
theorem IsSwitchedStableAt.of_shift {S : κ → Matrix ι ι ℝ} {σ : ℕ → κ} {m : ℕ}
    (h : IsSwitchedStableAt S (SymbolicDynamics.FullShift.shift m σ)) :
    IsSwitchedStableAt S σ := by
  open scoped Matrix.Norms.L2Operator in
  rw [isSwitchedStableAt_iff, ← tendsto_add_atTop_iff_nat m]
  have hmul : Tendsto
      (fun k ↦ switchedProd S (SymbolicDynamics.FullShift.shift m σ) k * switchedProd S σ m)
      atTop (𝓝 (0 * switchedProd S σ m)) :=
    Filter.Tendsto.mul_const (switchedProd S σ m) (isSwitchedStableAt_iff.mp h)
  rw [zero_mul] at hmul
  exact hmul.congr fun k ↦ (switchedProd_add S σ k m).symm

/-- Absolute (arbitrary-switching) asymptotic stability of `S`: every switching signal `σ : ℕ → κ`
is switched-stable. -/
def IsAbsolutelyStable (S : κ → Matrix ι ι ℝ) : Prop :=
  ∀ σ : ℕ → κ, IsSwitchedStableAt S σ

/-- Definitional unfolding of `Matrix.IsAbsolutelyStable`. -/
theorem isAbsolutelyStable_def (S : κ → Matrix ι ι ℝ) :
    IsAbsolutelyStable S = ∀ σ : ℕ → κ, IsSwitchedStableAt S σ := by rfl

/-- Simp characterization of `Matrix.IsAbsolutelyStable`. -/
@[simp, grind =]
theorem isAbsolutelyStable_iff {S : κ → Matrix ι ι ℝ} :
    IsAbsolutelyStable S ↔ ∀ σ : ℕ → κ, IsSwitchedStableAt S σ := Iff.rfl

/-- Periodic switching stability of `S`: every nonempty finite word `w : Fin l → κ` (`l ≥ 1`) has
real Perron root `perronRoot (finWordProd S w) < 1`. -/
def IsPeriodicallySwitchedStable (S : κ → Matrix ι ι ℝ) : Prop :=
  ∀ ⦃l : ℕ⦄, 1 ≤ l → ∀ w : Fin l → κ, perronRoot (finWordProd S w) < 1

/-- Definitional unfolding of `Matrix.IsPeriodicallySwitchedStable`. -/
theorem isPeriodicallySwitchedStable_def (S : κ → Matrix ι ι ℝ) :
    IsPeriodicallySwitchedStable S =
      ∀ ⦃l : ℕ⦄, 1 ≤ l → ∀ w : Fin l → κ, perronRoot (finWordProd S w) < 1 := by rfl

/-- Simp characterization of `Matrix.IsPeriodicallySwitchedStable`. -/
@[simp, grind =]
theorem isPeriodicallySwitchedStable_iff {S : κ → Matrix ι ι ℝ} :
    IsPeriodicallySwitchedStable S ↔
      ∀ ⦃l : ℕ⦄, 1 ≤ l → ∀ w : Fin l → κ, perronRoot (finWordProd S w) < 1 := Iff.rfl

private lemma isSchurStable_iff_perronRoot_lt_one [Nonempty ι] {A : Matrix ι ι ℝ} :
    A.IsSchurStable ↔ perronRoot A < 1 := by
  have hmap : A.map Complex.ofRealHom = A.map Complex.ofReal := by rfl
  rw [isSchurStable_iff_spectralRadius_lt_one, hmap,
    ← spectralRadius_map_ofReal_eq_ofReal_perronRoot, ENNReal.ofReal_lt_one]

/-- A periodic switching signal `periodicSignal hm w` (`m > 0`) is switched-stable for `S` (on a
nonempty state index `ι`) if and only if the period matrix `finWordProd S w` satisfies
`perronRoot (finWordProd S w) < 1`. -/
theorem isSwitchedStableAt_periodicSignal_iff [Nonempty ι] {S : κ → Matrix ι ι ℝ} {m : ℕ}
    (hm : 0 < m) (w : Fin m → κ) :
    IsSwitchedStableAt S (SymbolicDynamics.FullShift.periodicSignal hm w) ↔
      perronRoot (finWordProd S w) < 1 := by
  rw [← isSchurStable_iff_perronRoot_lt_one]
  set σ := SymbolicDynamics.FullShift.periodicSignal hm w
  set A := finWordProd S w
  constructor
  · intro h
    rw [isSchurStable_iff]
    have hsub : StrictMono fun q : ℕ ↦ q * m := fun a b hab ↦ Nat.mul_lt_mul_of_pos_right hab hm
    exact ((isSwitchedStableAt_iff.mp h).comp hsub.tendsto_atTop).congr fun q ↦
      switchedProd_periodicSignal_mul S hm w q
  · intro hA
    open scoped Matrix.Norms.L2Operator in
    rw [isSwitchedStableAt_iff_l2_opNorm]
    have hA_norm : Tendsto (fun q : ℕ ↦ ‖A ^ q‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp (isSchurStable_iff.mp hA)
    have hdiv : Tendsto (fun n : ℕ ↦ n / m) atTop atTop :=
      tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr
        ⟨B * m, fun n hn ↦ (Nat.le_div_iff_mul_le hm).mpr hn⟩
    let K : ℝ := ∑ r ∈ Finset.range m, ‖switchedProd S σ r‖
    have hrem : ∀ n : ℕ, ‖switchedProd S σ (n % m)‖ ≤ K := fun n ↦
      Finset.single_le_sum (fun r _ ↦ norm_nonneg _) (Finset.mem_range.mpr (Nat.mod_lt n hm))
    have hbound : ∀ n : ℕ, ‖switchedProd S σ n‖ ≤ K * ‖A ^ (n / m)‖ := fun n ↦ by
      rw [switchedProd_periodicSignal_div_mod S hm w n]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hrem n) (norm_nonneg _))
    have hrhs : Tendsto (fun n : ℕ ↦ K * ‖A ^ (n / m)‖) atTop (𝓝 0) := by
      simpa using (hA_norm.comp hdiv).const_mul K
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hrhs

/-- Absolute stability implies periodic switching stability across all positive word lengths. -/
theorem IsAbsolutelyStable.isPeriodicallySwitchedStable [Nonempty ι] {S : κ → Matrix ι ι ℝ}
    (hS : IsAbsolutelyStable S) : IsPeriodicallySwitchedStable S :=
  fun _ hl w ↦ (isSwitchedStableAt_periodicSignal_iff (Nat.pos_of_ne_zero (by omega)) w).mp (hS _)

section ProductBounded

open scoped Matrix.Norms.L2Operator

/-- Uniform product boundedness of `S` under the Euclidean `L²` operator norm: there exists a
uniform bound `β ≥ 1` such that `‖switchedProd S σ n‖ ≤ β` for all signals `σ` and horizons `n`. -/
def IsProductBounded (S : κ → Matrix ι ι ℝ) : Prop :=
  ∃ β ≥ (1 : ℝ), ∀ (σ : ℕ → κ) (n : ℕ), ‖switchedProd S σ n‖ ≤ β

/-- Definitional unfolding of `Matrix.IsProductBounded`. -/
theorem isProductBounded_def (S : κ → Matrix ι ι ℝ) :
    IsProductBounded S = ∃ β ≥ (1 : ℝ), ∀ (σ : ℕ → κ) (n : ℕ), ‖switchedProd S σ n‖ ≤ β := by rfl

/-- `IsProductBounded S` holds if and only if the `L²` operator norms of all switched products are
uniformly bounded above by some real constant `C`. -/
theorem isProductBounded_iff_exists_bound {S : κ → Matrix ι ι ℝ} :
    IsProductBounded S ↔ ∃ C : ℝ, ∀ (σ : ℕ → κ) (n : ℕ), ‖switchedProd S σ n‖ ≤ C :=
  ⟨fun ⟨β, _, hβ⟩ ↦ ⟨β, hβ⟩,
    fun ⟨C, hC⟩ ↦ ⟨max C 1, le_max_right C 1, fun σ n ↦ (hC σ n).trans (le_max_left C 1)⟩⟩

private lemma bddAbove_extremalRange {S : κ → Matrix ι ι ℝ} (hS : IsProductBounded S)
    (x : ι → ℝ) :
    BddAbove (Set.range fun p : (ℕ → κ) × ℕ ↦ ‖WithLp.toLp 2 (switchedProd S p.1 p.2 *ᵥ x)‖) := by
  obtain ⟨β, _, hβ⟩ := hS
  refine ⟨β * ‖WithLp.toLp 2 x‖, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact (norm_toLp_two_mulVec_le_l2_opNorm (switchedProd S p.1 p.2) x).trans
    (mul_le_mul_of_nonneg_right (hβ p.1 p.2) (norm_nonneg _))

/-- Extremal vector norm (bundled as a `Seminorm ℝ (ι → ℝ)`) associated with a product-bounded
family `S` over a nonempty switching alphabet `κ`, defined as the supremum of
`‖WithLp.toLp 2 (switchedProd S σ n *ᵥ x)‖` over all `(σ, n) : (ℕ → κ) × ℕ`. -/
noncomputable def IsProductBounded.extremalSeminorm [Nonempty κ] {S : κ → Matrix ι ι ℝ}
    (hS : IsProductBounded S) : Seminorm ℝ (ι → ℝ) :=
  Seminorm.ofSMulLE
    (fun x ↦ sSup (Set.range fun p : (ℕ → κ) × ℕ ↦
      ‖WithLp.toLp 2 (switchedProd S p.1 p.2 *ᵥ x)‖))
    (by
      have hrng : (Set.range fun p : (ℕ → κ) × ℕ ↦
          ‖WithLp.toLp 2 (switchedProd S p.1 p.2 *ᵥ (0 : ι → ℝ))‖) = {0} := by
        ext y
        simp only [mulVec_zero, WithLp.toLp_zero, norm_zero, Set.mem_range, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, hy⟩ ↦ hy.symm, fun hy ↦ ⟨Classical.arbitrary _, hy.symm⟩⟩
      rw [hrng, csSup_singleton])
    (fun x y ↦ by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨p, rfl⟩
      dsimp only
      rw [mulVec_add, WithLp.toLp_add]
      exact (norm_add_le _ _).trans (add_le_add
        (le_csSup (bddAbove_extremalRange hS x) (Set.mem_range_self p))
        (le_csSup (bddAbove_extremalRange hS y) (Set.mem_range_self p))))
    (fun r x ↦ by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨p, rfl⟩
      dsimp only
      rw [mulVec_smul, WithLp.toLp_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left
        (le_csSup (bddAbove_extremalRange hS x) (Set.mem_range_self p)) (norm_nonneg r))

/-- Definitional unfolding of `Matrix.IsProductBounded.extremalSeminorm`. -/
theorem IsProductBounded.extremalSeminorm_def [Nonempty κ] {S : κ → Matrix ι ι ℝ}
    (hS : IsProductBounded S) (x : ι → ℝ) :
    hS.extremalSeminorm x =
      sSup (Set.range fun p : (ℕ → κ) × ℕ ↦ ‖WithLp.toLp 2 (switchedProd S p.1 p.2 *ᵥ x)‖) := by rfl

/-- The Euclidean `L²` norm `‖WithLp.toLp 2 x‖` is bounded above by `hS.extremalSeminorm x`. -/
theorem IsProductBounded.norm_toLp_two_le_extremalSeminorm [Nonempty κ] {S : κ → Matrix ι ι ℝ}
    (hS : IsProductBounded S) (x : ι → ℝ) :
    ‖WithLp.toLp 2 x‖ ≤ hS.extremalSeminorm x := by
  rw [extremalSeminorm_def]
  let p₀ : (ℕ → κ) × ℕ := (fun _ ↦ Classical.arbitrary κ, 0)
  have h0 : ‖WithLp.toLp 2 (switchedProd S p₀.1 p₀.2 *ᵥ x)‖ = ‖WithLp.toLp 2 x‖ := by simp [p₀]
  rw [← h0]
  exact le_csSup (bddAbove_extremalRange hS x) (Set.mem_range_self p₀)

/-- Definite-norm property of `hS.extremalSeminorm`: `hS.extremalSeminorm x = 0 ↔ x = 0`. -/
@[simp]
theorem IsProductBounded.extremalSeminorm_eq_zero_iff [Nonempty κ] {S : κ → Matrix ι ι ℝ}
    (hS : IsProductBounded S) {x : ι → ℝ} :
    hS.extremalSeminorm x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by subst hx; exact map_zero _⟩
  exact (WithLp.toLp_eq_zero 2).mp
    (norm_le_zero_iff.mp (hx ▸ hS.norm_toLp_two_le_extremalSeminorm x))

/-- Joint non-expansiveness (extremality) of `hS.extremalSeminorm`: every mode `S k` contracts
`hS.extremalSeminorm`. -/
theorem IsProductBounded.extremalSeminorm_mulVec_le [Nonempty κ] {S : κ → Matrix ι ι ℝ}
    (hS : IsProductBounded S) (k : κ) (x : ι → ℝ) :
    hS.extremalSeminorm (S k *ᵥ x) ≤ hS.extremalSeminorm x := by
  rw [extremalSeminorm_def, extremalSeminorm_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨⟨σ, n⟩, rfl⟩
  dsimp only
  let σ' : ℕ → κ := fun m ↦ Nat.casesOn m k σ
  have hshift : SymbolicDynamics.FullShift.shift 1 σ' = σ := by
    ext m; change σ' (1 + m) = σ m; rw [add_comm]
  have hprod : switchedProd S σ' (n + 1) = switchedProd S σ n * S k := by
    rw [switchedProd_add S σ' n 1, hshift, switchedProd_one]; rfl
  rw [mulVec_mulVec, ← hprod]
  exact le_csSup (bddAbove_extremalRange hS x) (Set.mem_range_self (σ', n + 1))

end ProductBounded

end StabilityAndBoundedness

/-! ### 4. Joint spectral radius, generalized spectral radius, and absolute-stability TFAE -/

section SpectralRadii

open scoped Matrix.Norms.L2Operator

private lemma exists_eq_csSup_range {α : Type*} [Finite α] [Nonempty α] (f : α → ℝ) :
    ∃ a : α, f a = sSup (Set.range f) := by
  cases nonempty_fintype α
  obtain ⟨a, _, ha⟩ := Finset.univ.exists_max_image f Finset.univ_nonempty
  refine ⟨a, le_antisymm ?_ ?_⟩
  · exact le_csSup ⟨f a, by rintro _ ⟨b, rfl⟩; exact ha b (Finset.mem_univ b)⟩
      (Set.mem_range_self a)
  · refine csSup_le (Set.range_nonempty f) ?_
    rintro _ ⟨b, rfl⟩; exact ha b (Finset.mem_univ b)

private lemma csInf_mul_nonneg {s : Set ℝ} (hne : s.Nonempty) (hbdd : BddBelow s) {c : ℝ}
    (hc : 0 ≤ c) : sInf ((fun x ↦ c * x) '' s) = c * sInf s := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · obtain ⟨x₀, hx₀⟩ := hne
    have himg : (fun x ↦ (0 : ℝ) * x) '' s = {0} := by
      ext y; simp only [Set.mem_image, zero_mul, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨x₀, hx₀, hy.symm⟩⟩
    rw [himg, csInf_singleton, zero_mul]
  · have ⟨b, hb⟩ := hbdd
    have hbdd' : BddBelow ((fun x ↦ c * x) '' s) :=
      ⟨c * b, by rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul_of_nonneg_left (hb hx) hc⟩
    refine le_antisymm ((div_le_iff₀' hc_pos).mp (le_csInf hne fun x hx ↦
      (div_le_iff₀' hc_pos).mpr (csInf_le hbdd' ⟨x, hx, rfl⟩))) ?_
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact mul_le_mul_of_nonneg_left (csInf_le hbdd hx) hc

private lemma csSup_mul_nonneg {s : Set ℝ} (hne : s.Nonempty) (hbdd : BddAbove s) {c : ℝ}
    (hc : 0 ≤ c) : sSup ((fun x ↦ c * x) '' s) = c * sSup s := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · obtain ⟨x₀, hx₀⟩ := hne
    have himg : (fun x ↦ (0 : ℝ) * x) '' s = {0} := by
      ext y; simp only [Set.mem_image, zero_mul, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨x₀, hx₀, hy.symm⟩⟩
    rw [himg, csSup_singleton, zero_mul]
  · have ⟨B, hB⟩ := hbdd
    have hbdd' : BddAbove ((fun x ↦ c * x) '' s) :=
      ⟨c * B, by rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul_of_nonneg_left (hB hx) hc⟩
    refine le_antisymm ?_ ((le_div_iff₀' hc_pos).mp (csSup_le hne fun x hx ↦
      (le_div_iff₀' hc_pos).mpr (le_csSup hbdd' ⟨x, hx, rfl⟩)))
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact mul_le_mul_of_nonneg_left (le_csSup hbdd hx) hc

private lemma perronRoot_smul {ι : Type*} [Fintype ι] (c : ℝ) (A : Matrix ι ι ℝ) :
    perronRoot (c • A) = |c| * perronRoot A := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  rw [perronRoot_eq_gelfandRadius, perronRoot_eq_gelfandRadius]
  have hmap : (c • A).map Complex.ofReal = (c : ℂ) • A.map Complex.ofReal := by ext i j; simp
  rw [hmap, gelfandRadius_smul, Complex.norm_real, Real.norm_eq_abs]

section Definitions

variable {κ ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma l2_opNorm_one [Nonempty ι] : ‖(1 : Matrix ι ι ℝ)‖ = 1 := by
  rw [← diagonal_one, l2_opNorm_diagonal]
  exact (pi_norm_const (1 : ℝ)).trans norm_one

/-- Maximal Euclidean `L²` operator norm over all finite words of length `n` from `S`. -/
noncomputable def maxWordOpNorm (S : κ → Matrix ι ι ℝ) (n : ℕ) : ℝ :=
  sSup (Set.range fun w : Fin n → κ ↦ ‖finWordProd S w‖)

/-- Definitional unfolding of `Matrix.maxWordOpNorm`. -/
theorem maxWordOpNorm_def (S : κ → Matrix ι ι ℝ) (n : ℕ) :
    maxWordOpNorm S n = sSup (Set.range fun w : Fin n → κ ↦ ‖finWordProd S w‖) := by rfl

/-- `maxWordOpNorm S n` is nonnegative for every `n : ℕ`. -/
theorem maxWordOpNorm_nonneg (S : κ → Matrix ι ι ℝ) (n : ℕ) :
    0 ≤ maxWordOpNorm S n := by
  rw [maxWordOpNorm_def]; refine Real.sSup_nonneg ?_; rintro _ ⟨w, rfl⟩; exact norm_nonneg _

/-- At word length `0` on a nonempty state index `ι`, `maxWordOpNorm S 0 = 1`. -/
@[simp]
theorem maxWordOpNorm_zero [Nonempty ι] (S : κ → Matrix ι ι ℝ) :
    maxWordOpNorm S 0 = 1 := by
  rw [maxWordOpNorm_def]
  have hrng : (Set.range fun w : Fin 0 → κ ↦ ‖finWordProd S w‖) = {1} := by
    ext y
    simp only [finWordProd_zero, l2_opNorm_one, Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hy⟩ ↦ hy.symm, fun hy ↦ ⟨Fin.elim0, hy.symm⟩⟩
  rw [hrng, csSup_singleton]

/-- Rota–Strang joint spectral radius of `S`, defined as
$\inf_{n \ge 1} \mathrm{maxWordOpNorm}(S, n)^{1/n}$. -/
noncomputable def switchedJointSpectralRadius (S : κ → Matrix ι ι ℝ) : ℝ :=
  sInf ((fun n : ℕ ↦ maxWordOpNorm S n ^ (1 / (n : ℝ))) '' Set.Ici 1)

/-- Definitional unfolding of `Matrix.switchedJointSpectralRadius`. -/
theorem switchedJointSpectralRadius_def (S : κ → Matrix ι ι ℝ) :
    switchedJointSpectralRadius S =
      sInf ((fun n : ℕ ↦ maxWordOpNorm S n ^ (1 / (n : ℝ))) '' Set.Ici 1) := by rfl

/-- The joint spectral radius is nonnegative. -/
theorem switchedJointSpectralRadius_nonneg (S : κ → Matrix ι ι ℝ) :
    0 ≤ switchedJointSpectralRadius S := by
  rw [switchedJointSpectralRadius_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨n, _, rfl⟩; exact Real.rpow_nonneg (maxWordOpNorm_nonneg S n) _

/-- For every `n ≥ 1`, `switchedJointSpectralRadius S ≤ maxWordOpNorm S n ^ (1 / (n : ℝ))`. -/
theorem switchedJointSpectralRadius_le_maxWordOpNorm_rpow (S : κ → Matrix ι ι ℝ) {n : ℕ}
    (hn : 1 ≤ n) :
    switchedJointSpectralRadius S ≤ maxWordOpNorm S n ^ (1 / (n : ℝ)) := by
  rw [switchedJointSpectralRadius_def]
  refine csInf_le ⟨0, ?_⟩ ⟨n, hn, rfl⟩
  rintro _ ⟨m, _, rfl⟩; exact Real.rpow_nonneg (maxWordOpNorm_nonneg S m) _

/-- Maximal real Perron root over all finite words of length `n` from `S`. -/
noncomputable def maxWordPerronRoot (S : κ → Matrix ι ι ℝ) (n : ℕ) : ℝ :=
  sSup (Set.range fun w : Fin n → κ ↦ perronRoot (finWordProd S w))

/-- Definitional unfolding of `Matrix.maxWordPerronRoot`. -/
theorem maxWordPerronRoot_def (S : κ → Matrix ι ι ℝ) (n : ℕ) :
    maxWordPerronRoot S n = sSup (Set.range fun w : Fin n → κ ↦ perronRoot (finWordProd S w)) :=
  by rfl

/-- `maxWordPerronRoot S n` is nonnegative for every `n : ℕ`. -/
theorem maxWordPerronRoot_nonneg (S : κ → Matrix ι ι ℝ) (n : ℕ) :
    0 ≤ maxWordPerronRoot S n := by
  rw [maxWordPerronRoot_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨w, rfl⟩; exact perronRoot_nonneg _

/-- Daubechies–Lagarias generalized spectral radius of `S`, defined as
$\sup_{n \ge 1} \mathrm{maxWordPerronRoot}(S, n)^{1/n}$. -/
noncomputable def generalizedSpectralRadius (S : κ → Matrix ι ι ℝ) : ℝ :=
  sSup ((fun n : ℕ ↦ maxWordPerronRoot S n ^ (1 / (n : ℝ))) '' Set.Ici 1)

/-- Definitional unfolding of `Matrix.generalizedSpectralRadius`. -/
theorem generalizedSpectralRadius_def (S : κ → Matrix ι ι ℝ) :
    generalizedSpectralRadius S =
      sSup ((fun n : ℕ ↦ maxWordPerronRoot S n ^ (1 / (n : ℝ))) '' Set.Ici 1) := by rfl

/-- The generalized spectral radius is nonnegative. -/
theorem generalizedSpectralRadius_nonneg (S : κ → Matrix ι ι ℝ) :
    0 ≤ generalizedSpectralRadius S := by
  rw [generalizedSpectralRadius_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨n, _, rfl⟩; exact Real.rpow_nonneg (maxWordPerronRoot_nonneg S n) _

/-- Lagarias–Wang spectral finiteness property for `S`: there exists a finite word `w` of positive
length `n ≥ 1` whose normalized Perron root attains `generalizedSpectralRadius S`. -/
def HasSpectralFiniteness (S : κ → Matrix ι ι ℝ) : Prop :=
  ∃ n ≥ 1, ∃ w : Fin n → κ,
    perronRoot (finWordProd S w) ^ (1 / (n : ℝ)) = generalizedSpectralRadius S

/-- Definitional unfolding of `Matrix.HasSpectralFiniteness`. -/
theorem hasSpectralFiniteness_def (S : κ → Matrix ι ι ℝ) :
    HasSpectralFiniteness S =
      (∃ n ≥ 1, ∃ w : Fin n → κ,
        perronRoot (finWordProd S w) ^ (1 / (n : ℝ)) = generalizedSpectralRadius S) := by rfl

/-- Simp characterization of `Matrix.HasSpectralFiniteness`. -/
@[simp, grind =]
theorem hasSpectralFiniteness_iff {S : κ → Matrix ι ι ℝ} :
    HasSpectralFiniteness S ↔
      ∃ n ≥ 1, ∃ w : Fin n → κ,
        perronRoot (finWordProd S w) ^ (1 / (n : ℝ)) = generalizedSpectralRadius S := Iff.rfl

private lemma finWordProd_smul (c : ℝ) (S : κ → Matrix ι ι ℝ) {n : ℕ} (w : Fin n → κ) :
    finWordProd (c • S) w = (c ^ n) • finWordProd S w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [finWordProd_succ, finWordProd_succ, Pi.smul_apply, ih, smul_mul_smul_comm, ← pow_succ']

private lemma perronRoot_pow_of_ne_zero (A : Matrix ι ι ℝ) {k : ℕ} (hk : k ≠ 0) :
    perronRoot (A ^ k) = perronRoot A ^ k := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  rw [perronRoot_eq_gelfandRadius, perronRoot_eq_gelfandRadius]
  have hmap : (A ^ k).map Complex.ofReal = (A.map Complex.ofReal) ^ k :=
    map_pow Complex.ofRealHom.mapMatrix A k
  rw [hmap, gelfandRadius_pow_of_ne_zero _ hk]

private lemma perronRoot_le_l2_opNorm [Nonempty ι] (A : Matrix ι ι ℝ) :
    perronRoot A ≤ ‖A‖ := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let r : ℝ := ‖A‖ + ε
  have hr_pos : 0 < r := add_pos_of_nonneg_of_pos (norm_nonneg A) hε
  have hschur : (r⁻¹ • A).IsSchurStable := by
    rw [isSchurStable_iff]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hnorm : ‖r⁻¹ • A‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
      exact (inv_mul_lt_iff₀ hr_pos).mpr (by dsimp [r]; linarith)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ norm_pow_le (r⁻¹ • A) k) ?_
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hnorm
  have hlt := isSchurStable_iff_perronRoot_lt_one.mp hschur
  rw [perronRoot_smul, abs_of_pos (inv_pos.mpr hr_pos)] at hlt
  simpa [r] using (inv_mul_lt_iff₀ hr_pos).mp hlt

private lemma perronRoot_le_l2_opNorm_any (A : Matrix ι ι ℝ) : perronRoot A ≤ ‖A‖ := by
  by_cases hι : Nonempty ι
  · exact perronRoot_le_l2_opNorm A
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
    rw [perronRoot_eq_gelfandRadius, Subsingleton.elim (A.map Complex.ofReal) 0, gelfandRadius_zero]
    exact norm_nonneg A

end Definitions

section FiniteAlphabet

variable {κ ι : Type*} [Finite κ] [Fintype ι] [DecidableEq ι]

/-- Every finite word `w : Fin n → κ` satisfies `‖finWordProd S w‖ ≤ maxWordOpNorm S n`. -/
theorem norm_finWordProd_le_maxWordOpNorm (S : κ → Matrix ι ι ℝ) {n : ℕ} (w : Fin n → κ) :
    ‖finWordProd S w‖ ≤ maxWordOpNorm S n :=
  le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self w)

/-- Every switched product `switchedProd S σ n` has `L²` operator norm bounded by
`maxWordOpNorm S n`. -/
theorem norm_switchedProd_le_maxWordOpNorm (S : κ → Matrix ι ι ℝ) (σ : ℕ → κ) (n : ℕ) :
    ‖switchedProd S σ n‖ ≤ maxWordOpNorm S n := by
  rw [switchedProd_eq_finWordProd]; exact norm_finWordProd_le_maxWordOpNorm S _

/-- Every finite word `w : Fin n → κ` satisfies
`perronRoot (finWordProd S w) ≤ maxWordPerronRoot S n`. -/
theorem perronRoot_finWordProd_le_maxWordPerronRoot (S : κ → Matrix ι ι ℝ) {n : ℕ}
    (w : Fin n → κ) : perronRoot (finWordProd S w) ≤ maxWordPerronRoot S n :=
  le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self w)

section NonemptyAlphabet

variable [Nonempty κ]

/-- Over a finite nonempty switching alphabet `κ`, `maxWordOpNorm S n` is attained by some finite
word `w : Fin n → κ`. -/
theorem exists_finWordProd_norm_eq_maxWordOpNorm (S : κ → Matrix ι ι ℝ) (n : ℕ) :
    ∃ w : Fin n → κ, ‖finWordProd S w‖ = maxWordOpNorm S n :=
  exists_eq_csSup_range fun w : Fin n → κ ↦ ‖finWordProd S w‖

/-- Over a finite nonempty switching alphabet `κ`, `maxWordPerronRoot S n` is attained by some
finite word `w : Fin n → κ`. -/
theorem exists_finWordProd_perronRoot_eq_maxWordPerronRoot (S : κ → Matrix ι ι ℝ) (n : ℕ) :
    ∃ w : Fin n → κ, perronRoot (finWordProd S w) = maxWordPerronRoot S n :=
  exists_eq_csSup_range fun w : Fin n → κ ↦ perronRoot (finWordProd S w)

/-- Submultiplicativity inequality for `maxWordOpNorm`:
`maxWordOpNorm S (m + n) ≤ maxWordOpNorm S m * maxWordOpNorm S n`. -/
theorem maxWordOpNorm_add_le (S : κ → Matrix ι ι ℝ) (m n : ℕ) :
    maxWordOpNorm S (m + n) ≤ maxWordOpNorm S m * maxWordOpNorm S n := by
  rw [maxWordOpNorm_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨w, rfl⟩
  dsimp only
  rw [← finWordProd_cast S (add_comm n m) w, finWordProd_add]
  exact (norm_mul_le _ _).trans (mul_le_mul
    (norm_finWordProd_le_maxWordOpNorm S _)
    (norm_finWordProd_le_maxWordOpNorm S _)
    (norm_nonneg _) (maxWordOpNorm_nonneg S m))

/-- The sequence `maxWordOpNorm S : ℕ → ℝ` is `Submultiplicative`. -/
theorem submultiplicative_maxWordOpNorm (S : κ → Matrix ι ι ℝ) :
    Submultiplicative (maxWordOpNorm S) :=
  maxWordOpNorm_add_le S

/-- Fekete/Gelfand limit theorem for the joint spectral radius:
`maxWordOpNorm S n ^ (1 / (n : ℝ))` converges to `switchedJointSpectralRadius S` as `n → ∞`. -/
theorem tendsto_maxWordOpNorm_rpow_switchedJointSpectralRadius (S : κ → Matrix ι ι ℝ) :
    Tendsto (fun n : ℕ ↦ maxWordOpNorm S n ^ (1 / (n : ℝ))) atTop
      (𝓝 (switchedJointSpectralRadius S)) := by
  have hlim : (submultiplicative_maxWordOpNorm S).lim = switchedJointSpectralRadius S := by
    simp only [Submultiplicative.lim, switchedJointSpectralRadius_def, one_div]
  simpa only [hlim, one_div] using
    (submultiplicative_maxWordOpNorm S).tendsto_lim (maxWordOpNorm_nonneg S)

private lemma maxWordOpNorm_smul (c : ℝ) (S : κ → Matrix ι ι ℝ) (n : ℕ) :
    maxWordOpNorm (c • S) n = |c| ^ n * maxWordOpNorm S n := by
  rw [maxWordOpNorm_def, maxWordOpNorm_def]
  have hrng : (Set.range fun w : Fin n → κ ↦ ‖finWordProd (c • S) w‖) =
      (fun x ↦ |c| ^ n * x) '' (Set.range fun w : Fin n → κ ↦ ‖finWordProd S w‖) := by
    ext y
    simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
    exact exists_congr fun w ↦ by rw [finWordProd_smul, norm_smul, Real.norm_eq_abs, abs_pow]
  rw [hrng, csSup_mul_nonneg (Set.range_nonempty _) (Set.finite_range _).bddAbove (by positivity)]

/-- Homogeneous scaling of the joint spectral radius:
`switchedJointSpectralRadius (c • S) = |c| * switchedJointSpectralRadius S`. -/
theorem switchedJointSpectralRadius_smul (c : ℝ) (S : κ → Matrix ι ι ℝ) :
    switchedJointSpectralRadius (c • S) = |c| * switchedJointSpectralRadius S := by
  rw [switchedJointSpectralRadius_def, switchedJointSpectralRadius_def]
  have himg : ((fun n : ℕ ↦ maxWordOpNorm (c • S) n ^ (1 / (n : ℝ))) '' Set.Ici 1) =
      (fun x ↦ |c| * x) '' ((fun n : ℕ ↦ maxWordOpNorm S n ^ (1 / (n : ℝ))) '' Set.Ici 1) := by
    ext y
    simp only [Set.mem_image, Set.mem_Ici, exists_exists_and_eq_and]
    refine exists_congr fun n ↦ and_congr_right fun hn ↦ ?_
    have hn0 : n ≠ 0 := by omega
    rw [maxWordOpNorm_smul, Real.mul_rpow (by positivity) (maxWordOpNorm_nonneg S n),
      one_div, Real.pow_rpow_inv_natCast (abs_nonneg c) hn0]
  rw [himg]
  exact csInf_mul_nonneg (Set.nonempty_Ici.image _)
    ⟨0, by rintro _ ⟨m, _, rfl⟩; exact Real.rpow_nonneg (maxWordOpNorm_nonneg S m) _⟩
    (abs_nonneg c)

private lemma perronRoot_finWordProd_rpow_le_jsr_any (S : κ → Matrix ι ι ℝ) {n : ℕ} (hn : 1 ≤ n)
    (w : Fin n → κ) :
    perronRoot (finWordProd S w) ^ (1 / (n : ℝ)) ≤ switchedJointSpectralRadius S := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (by omega)
  let σ := SymbolicDynamics.FullShift.periodicSignal hn_pos w
  have hsub : StrictMono fun k : ℕ ↦ k * n :=
    fun a b hab ↦ Nat.mul_lt_mul_of_pos_right hab hn_pos
  have htend : Tendsto (fun k : ℕ ↦ maxWordOpNorm S (k * n) ^ (1 / ((k * n : ℕ) : ℝ))) atTop
      (𝓝 (switchedJointSpectralRadius S)) :=
    (tendsto_maxWordOpNorm_rpow_switchedJointSpectralRadius S).comp hsub.tendsto_atTop
  refine ge_of_tendsto htend ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : k ≠ 0 := by omega
  have hpow : perronRoot (finWordProd S w) ^ k ≤ maxWordOpNorm S (k * n) :=
    calc perronRoot (finWordProd S w) ^ k
        = perronRoot ((finWordProd S w) ^ k) := (perronRoot_pow_of_ne_zero _ hk0).symm
      _ ≤ ‖(finWordProd S w) ^ k‖ := perronRoot_le_l2_opNorm_any _
      _ = ‖switchedProd S σ (k * n)‖ := by rw [switchedProd_periodicSignal_mul S hn_pos w k]
      _ ≤ maxWordOpNorm S (k * n) := norm_switchedProd_le_maxWordOpNorm S σ (k * n)
  have hroot : (perronRoot (finWordProd S w) ^ k) ^ (1 / ((k * n : ℕ) : ℝ)) =
      perronRoot (finWordProd S w) ^ (1 / (n : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (perronRoot_nonneg _), Nat.cast_mul]
    congr 1
    have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
    field_simp [hkr]
  rw [← hroot]
  exact Real.rpow_le_rpow (pow_nonneg (perronRoot_nonneg _) k) hpow (by positivity)

private lemma bddAbove_generalizedSpectralRadius (S : κ → Matrix ι ι ℝ) :
    BddAbove ((fun n : ℕ ↦ maxWordPerronRoot S n ^ (1 / (n : ℝ))) '' Set.Ici 1) := by
  refine ⟨switchedJointSpectralRadius S, ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  dsimp only
  rw [Set.mem_Ici] at hn
  obtain ⟨w, hw⟩ := exists_finWordProd_perronRoot_eq_maxWordPerronRoot S n
  rw [← hw]
  exact perronRoot_finWordProd_rpow_le_jsr_any S hn w

/-- Every nonempty finite word `w : Fin n → κ` (`n ≥ 1`) satisfies
`perronRoot (finWordProd S w) ^ (1 / (n : ℝ)) ≤ generalizedSpectralRadius S`. -/
theorem perronRoot_finWordProd_rpow_le_generalizedSpectralRadius (S : κ → Matrix ι ι ℝ) {n : ℕ}
    (hn : 1 ≤ n) (w : Fin n → κ) :
    perronRoot (finWordProd S w) ^ (1 / (n : ℝ)) ≤ generalizedSpectralRadius S := by
  have hle : perronRoot (finWordProd S w) ^ (1 / (n : ℝ)) ≤
      maxWordPerronRoot S n ^ (1 / (n : ℝ)) :=
    Real.rpow_le_rpow (perronRoot_nonneg _) (perronRoot_finWordProd_le_maxWordPerronRoot S w)
      (by positivity)
  exact hle.trans (le_csSup (bddAbove_generalizedSpectralRadius S) ⟨n, hn, rfl⟩)

/-- Every nonempty finite word `w : Fin n → κ` (`n ≥ 1`) satisfies
`perronRoot (finWordProd S w) ≤ generalizedSpectralRadius S ^ n`. -/
theorem perronRoot_finWordProd_le_generalizedSpectralRadius_pow (S : κ → Matrix ι ι ℝ) {n : ℕ}
    (hn : 1 ≤ n) (w : Fin n → κ) :
    perronRoot (finWordProd S w) ≤ generalizedSpectralRadius S ^ n := by
  have hn0 : n ≠ 0 := by omega
  have hrpow := perronRoot_finWordProd_rpow_le_generalizedSpectralRadius S hn w
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (perronRoot_nonneg _) _) hrpow n
  rwa [one_div, Real.rpow_inv_natCast_pow (perronRoot_nonneg _) hn0] at hpow

/-- For a nonempty state index `ι`, `maxWordPerronRoot S n ≤ maxWordOpNorm S n` for all `n : ℕ`. -/
theorem maxWordPerronRoot_le_maxWordOpNorm [Nonempty ι] (S : κ → Matrix ι ι ℝ) (n : ℕ) :
    maxWordPerronRoot S n ≤ maxWordOpNorm S n := by
  obtain ⟨w, hw⟩ := exists_finWordProd_perronRoot_eq_maxWordPerronRoot S n
  rw [← hw]
  exact (perronRoot_le_l2_opNorm (finWordProd S w)).trans (norm_finWordProd_le_maxWordOpNorm S w)

/-- Fundamental inequality `generalizedSpectralRadius S ≤ switchedJointSpectralRadius S` (on a
nonempty state index `ι`). -/
theorem generalizedSpectralRadius_le_switchedJointSpectralRadius [Nonempty ι]
    (S : κ → Matrix ι ι ℝ) :
    generalizedSpectralRadius S ≤ switchedJointSpectralRadius S := by
  rw [generalizedSpectralRadius_def]
  refine csSup_le (Set.nonempty_Ici.image _) ?_
  rintro _ ⟨n, hn, rfl⟩
  dsimp only
  rw [Set.mem_Ici] at hn
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (by omega)
  have hsub : StrictMono fun k : ℕ ↦ k * n :=
    fun a b hab ↦ Nat.mul_lt_mul_of_pos_right hab hn_pos
  have htend : Tendsto (fun k : ℕ ↦ maxWordOpNorm S (k * n) ^ (1 / ((k * n : ℕ) : ℝ))) atTop
      (𝓝 (switchedJointSpectralRadius S)) :=
    (tendsto_maxWordOpNorm_rpow_switchedJointSpectralRadius S).comp hsub.tendsto_atTop
  obtain ⟨w, hw⟩ := exists_finWordProd_perronRoot_eq_maxWordPerronRoot S n
  rw [← hw]
  refine ge_of_tendsto htend ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : k ≠ 0 := by omega
  let σ := SymbolicDynamics.FullShift.periodicSignal hn_pos w
  have hpow : perronRoot (finWordProd S w) ^ k ≤ maxWordOpNorm S (k * n) :=
    calc perronRoot (finWordProd S w) ^ k
        = perronRoot ((finWordProd S w) ^ k) := (perronRoot_pow_of_ne_zero _ hk0).symm
      _ = perronRoot (finWordProd S (fun i : Fin (k * n) ↦ σ i.val)) := by
          rw [← switchedProd_periodicSignal_mul S hn_pos w k, switchedProd_eq_finWordProd]
      _ ≤ maxWordPerronRoot S (k * n) := perronRoot_finWordProd_le_maxWordPerronRoot S _
      _ ≤ maxWordOpNorm S (k * n) := maxWordPerronRoot_le_maxWordOpNorm S (k * n)
  have hroot : (perronRoot (finWordProd S w) ^ k) ^ (1 / ((k * n : ℕ) : ℝ)) =
      perronRoot (finWordProd S w) ^ (1 / (n : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (perronRoot_nonneg _), Nat.cast_mul]
    congr 1
    have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
    field_simp [hkr]
  rw [← hroot]
  exact Real.rpow_le_rpow (pow_nonneg (perronRoot_nonneg _) k) hpow (by positivity)

private lemma maxWordPerronRoot_smul (c : ℝ) (S : κ → Matrix ι ι ℝ) (n : ℕ) :
    maxWordPerronRoot (c • S) n = |c| ^ n * maxWordPerronRoot S n := by
  rw [maxWordPerronRoot_def, maxWordPerronRoot_def]
  have hrng : (Set.range fun w : Fin n → κ ↦ perronRoot (finWordProd (c • S) w)) =
      (fun x ↦ |c| ^ n * x) '' (Set.range fun w : Fin n → κ ↦ perronRoot (finWordProd S w)) := by
    ext y
    simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
    exact exists_congr fun w ↦ by rw [finWordProd_smul, perronRoot_smul, abs_pow]
  rw [hrng, csSup_mul_nonneg (Set.range_nonempty _) (Set.finite_range _).bddAbove (by positivity)]

/-- Homogeneous scaling of the generalized spectral radius:
`generalizedSpectralRadius (c • S) = |c| * generalizedSpectralRadius S`. -/
theorem generalizedSpectralRadius_smul (c : ℝ) (S : κ → Matrix ι ι ℝ) :
    generalizedSpectralRadius (c • S) = |c| * generalizedSpectralRadius S := by
  rw [generalizedSpectralRadius_def, generalizedSpectralRadius_def]
  have himg : ((fun n : ℕ ↦ maxWordPerronRoot (c • S) n ^ (1 / (n : ℝ))) '' Set.Ici 1) =
      (fun x ↦ |c| * x) ''
        ((fun n : ℕ ↦ maxWordPerronRoot S n ^ (1 / (n : ℝ))) '' Set.Ici 1) := by
    ext y
    simp only [Set.mem_image, Set.mem_Ici, exists_exists_and_eq_and]
    refine exists_congr fun n ↦ and_congr_right fun hn ↦ ?_
    have hn0 : n ≠ 0 := by omega
    rw [maxWordPerronRoot_smul, Real.mul_rpow (by positivity) (maxWordPerronRoot_nonneg S n),
      one_div, Real.pow_rpow_inv_natCast (abs_nonneg c) hn0]
  rw [himg]
  exact csSup_mul_nonneg (Set.nonempty_Ici.image _) (bddAbove_generalizedSpectralRadius S)
    (abs_nonneg c)

end NonemptyAlphabet

end FiniteAlphabet

section CompactnessStability

variable {κ ι : Type*} [Finite κ] [Fintype ι] [DecidableEq ι] [Nonempty ι]

private lemma norm_switchedProd_le_pow_max_one (S : κ → Matrix ι ι ℝ) (σ : ℕ → κ) (n : ℕ) :
    ‖switchedProd S σ n‖ ≤ (max (maxWordOpNorm S 1) 1) ^ n := by
  let M₁ : ℝ := max (maxWordOpNorm S 1) 1
  have hM₁ : 1 ≤ M₁ := le_max_right _ _
  induction n with
  | zero => rw [switchedProd_zero, pow_zero, l2_opNorm_one]
  | succ n ih =>
    rw [switchedProd_succ, pow_succ']
    have hmode : ‖S (σ n)‖ ≤ M₁ := by
      rw [← finWordProd_one S (fun _ : Fin 1 ↦ σ n)]
      exact (norm_finWordProd_le_maxWordOpNorm S _).trans (le_max_left _ _)
    exact (norm_mul_le _ _).trans (mul_le_mul hmode ih (norm_nonneg _) (zero_le_one.trans hM₁))

variable [Nonempty κ]

/-- Four-way compactness equivalence for absolute stability of a finite nonempty matrix family `S`
on a nonempty finite-dimensional Euclidean space:
1. `IsAbsolutelyStable S`;
2. Uniform finite-horizon contraction
   `∃ N ≥ 1, ∀ σ, ∃ n ∈ Finset.Icc 1 N, ‖switchedProd S σ n‖ < 1 / 2`;
3. Uniform exponential decay `∃ C > 0, ∃ γ ∈ (0, 1), ∀ σ n, ‖switchedProd S σ n‖ ≤ C * γ ^ n`;
4. `switchedJointSpectralRadius S < 1`. -/
theorem isAbsolutelyStable_tfae (S : κ → Matrix ι ι ℝ) :
    List.TFAE [
      IsAbsolutelyStable S,
      ∃ N ≥ 1, ∀ σ : ℕ → κ, ∃ n ∈ Finset.Icc 1 N, ‖switchedProd S σ n‖ < 1 / 2,
      ∃ C > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ (σ : ℕ → κ) (n : ℕ), ‖switchedProd S σ n‖ ≤ C * γ ^ n,
      switchedJointSpectralRadius S < 1] := by
  tfae_have 1 → 2 := by
    intro h1
    let _ : TopologicalSpace κ := ⊥
    let _ : DiscreteTopology κ := ⟨rfl⟩
    let U : ℕ → Set (ℕ → κ) := fun k ↦ {σ : ℕ → κ | ‖switchedProd S σ (k + 1)‖ < 1 / 2}
    have hU_open : ∀ k : ℕ, IsOpen (U k) := fun k ↦
      isOpen_Iio.preimage (continuous_norm.comp (continuous_switchedProd S (k + 1)))
    have hU_cov : (Set.univ : Set (ℕ → κ)) ⊆ ⋃ k : ℕ, U k := by
      intro σ _
      have htend := isSwitchedStableAt_iff_l2_opNorm.mp (h1 σ)
      have hev := htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
      obtain ⟨m, hm_lt, hm1⟩ := (hev.and (eventually_ge_atTop 1)).exists
      refine Set.mem_iUnion.mpr ⟨m - 1, ?_⟩
      change ‖switchedProd S σ (m - 1 + 1)‖ < 1 / 2
      rwa [Nat.sub_add_cancel hm1]
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cov
    let N : ℕ := t.sup (fun k ↦ k + 1) + 1
    refine ⟨N, by omega, fun σ ↦ ?_⟩
    have hmem := ht (Set.mem_univ σ)
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨k, hkt, hkσ⟩ := hmem
    have hkN : k + 1 ≤ N := (Finset.le_sup (f := fun j ↦ j + 1) hkt).trans (Nat.le_succ _)
    exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, hkN⟩, hkσ⟩
  tfae_have 2 → 3 := by
    rintro ⟨N, hN1, hN⟩
    have hN0 : N ≠ 0 := by omega
    let M₁ : ℝ := max (maxWordOpNorm S 1) 1
    have hM₁ : 1 ≤ M₁ := le_max_right _ _
    let γ : ℝ := (1 / 2 : ℝ) ^ ((N : ℝ)⁻¹)
    have hγ_pos : 0 < γ := Real.rpow_pos_of_pos (by norm_num) _
    have hγ_lt : γ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
    have hγN : γ ^ N = 1 / 2 := Real.rpow_inv_natCast_pow (by norm_num) hN0
    let C : ℝ := 2 * M₁ ^ N
    have hC_pos : 0 < C := by positivity
    suffices hall : ∀ (n : ℕ) (σ : ℕ → κ), ‖switchedProd S σ n‖ ≤ C * γ ^ n from
      ⟨C, hC_pos, γ, ⟨hγ_pos, hγ_lt⟩, fun σ n ↦ hall n σ⟩
    intro n
    refine Nat.strongRecOn n fun m ih σ ↦ ?_
    by_cases hmN : m ≤ N
    · have hb1 : ‖switchedProd S σ m‖ ≤ M₁ ^ N :=
        (norm_switchedProd_le_pow_max_one S σ m).trans (pow_le_pow_right₀ hM₁ hmN)
      have hb2 : M₁ ^ N = C * γ ^ N := by dsimp [C]; rw [hγN]; ring
      have hb3 : γ ^ N ≤ γ ^ m := pow_le_pow_of_le_one hγ_pos.le hγ_lt.le hmN
      exact hb1.trans (hb2.trans_le (mul_le_mul_of_nonneg_left hb3 hC_pos.le))
    · obtain ⟨k, hk_mem, hk_lt⟩ := hN σ
      rw [Finset.mem_Icc] at hk_mem
      obtain ⟨hk1, hkN⟩ := hk_mem
      have hmk_lt : m - k < m := by omega
      have hmk_add : m - k + k = m := by omega
      rw [← hmk_add, switchedProd_add]
      have htail := ih (m - k) hmk_lt (SymbolicDynamics.FullShift.shift k σ)
      have hhead : ‖switchedProd S σ k‖ ≤ γ ^ k :=
        hk_lt.le.trans (hγN ▸ pow_le_pow_of_le_one hγ_pos.le hγ_lt.le hkN)
      calc ‖switchedProd S (SymbolicDynamics.FullShift.shift k σ) (m - k) * switchedProd S σ k‖
          ≤ ‖switchedProd S (SymbolicDynamics.FullShift.shift k σ) (m - k)‖ *
              ‖switchedProd S σ k‖ := norm_mul_le _ _
        _ ≤ (C * γ ^ (m - k)) * γ ^ k :=
            mul_le_mul htail hhead (norm_nonneg _) (by positivity)
        _ = C * γ ^ (m - k + k) := by rw [mul_assoc, ← pow_add]
  tfae_have 3 → 1 := by
    rintro ⟨C, _, γ, ⟨hγ0, hγ1⟩, hbound⟩ σ
    rw [isSwitchedStableAt_iff_l2_opNorm]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (hbound σ) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0.le hγ1).const_mul C
  tfae_have 3 → 4 := by
    rintro ⟨C, _, γ, ⟨hγ0, hγ1⟩, hbound⟩
    have htend : Tendsto (fun n : ℕ ↦ C * γ ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0.le hγ1).const_mul C
    have hev := (htend.eventually (gt_mem_nhds zero_lt_one)).and (eventually_ge_atTop 1)
    obtain ⟨n, hn_lt, hn1⟩ := hev.exists
    obtain ⟨w, hw⟩ := exists_finWordProd_norm_eq_maxWordOpNorm S n
    let σ := SymbolicDynamics.FullShift.periodicSignal (Nat.pos_of_ne_zero (by omega)) w
    have hmax_lt : maxWordOpNorm S n < 1 := by
      rw [← hw, ← switchedProd_periodicSignal_period S (Nat.pos_of_ne_zero (by omega)) w]
      exact (hbound σ n).trans_lt hn_lt
    exact (switchedJointSpectralRadius_le_maxWordOpNorm_rpow S hn1).trans_lt
      (Real.rpow_lt_one (maxWordOpNorm_nonneg S n) hmax_lt (by positivity))
  tfae_have 4 → 2 := by
    intro h4
    let r : ℝ := (switchedJointSpectralRadius S + 1) / 2
    have hr_gt : switchedJointSpectralRadius S < r := by dsimp [r]; linarith
    have hr0 : 0 < r := by have := switchedJointSpectralRadius_nonneg S; dsimp [r]; linarith
    have hr1 : r < 1 := by dsimp [r]; linarith
    have hev1 :=
      (tendsto_maxWordOpNorm_rpow_switchedJointSpectralRadius S).eventually (gt_mem_nhds hr_gt)
    have hev2 := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    obtain ⟨N, ⟨hN_rpow, hN_pow⟩, hN1⟩ := ((hev1.and hev2).and (eventually_ge_atTop 1)).exists
    have hN0 : N ≠ 0 := by omega
    have hmax_lt : maxWordOpNorm S N < 1 / 2 := by
      have hp := pow_lt_pow_left₀ hN_rpow (Real.rpow_nonneg (maxWordOpNorm_nonneg S N) _) hN0
      rw [one_div, Real.rpow_inv_natCast_pow (maxWordOpNorm_nonneg S N) hN0] at hp
      exact hp.trans hN_pow
    exact ⟨N, hN1, fun σ ↦ ⟨N, Finset.mem_Icc.mpr ⟨hN1, le_rfl⟩,
      (norm_switchedProd_le_maxWordOpNorm S σ N).trans_lt hmax_lt⟩⟩
  tfae_finish

/-- Characterization of absolute stability by the joint spectral radius:
`IsAbsolutelyStable S ↔ switchedJointSpectralRadius S < 1`. -/
theorem isAbsolutelyStable_iff_switchedJointSpectralRadius_lt_one {S : κ → Matrix ι ι ℝ} :
    IsAbsolutelyStable S ↔ switchedJointSpectralRadius S < 1 :=
  (isAbsolutelyStable_tfae S).out 1 4

/-- Every absolutely stable finite matrix family satisfies `generalizedSpectralRadius S < 1`. -/
theorem IsAbsolutelyStable.generalizedSpectralRadius_lt_one {S : κ → Matrix ι ι ℝ}
    (hS : IsAbsolutelyStable S) : generalizedSpectralRadius S < 1 :=
  (generalizedSpectralRadius_le_switchedJointSpectralRadius S).trans_lt
    (isAbsolutelyStable_iff_switchedJointSpectralRadius_lt_one.mp hS)

/-- Every absolutely stable finite matrix family is uniformly product-bounded. -/
theorem IsAbsolutelyStable.isProductBounded {S : κ → Matrix ι ι ℝ}
    (hS : IsAbsolutelyStable S) : IsProductBounded S := by
  obtain ⟨C, _, γ, ⟨hγ0, hγ1⟩, hbound⟩ := ((isAbsolutelyStable_tfae S).out 1 3).mp hS
  rw [isProductBounded_iff_exists_bound]
  refine ⟨C, fun σ n ↦ (hbound σ n).trans ?_⟩
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hγ0.le hγ1.le)

end CompactnessStability

end SpectralRadii

/-! ### 5. Concrete `Fin 2` non-vacuity and separation witnesses -/

section FinTwoWitnesses

open scoped Matrix.Norms.L2Operator

/-- Non-commuting contracting benchmark pair on `ℝ²`:
mode `0` is `[[1/2, 0], [0, 0]]` and mode `1` is `[[0, 1/2], [1/2, 0]]`. -/
noncomputable def finTwoContractingPair : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![Matrix.of ![![(1 / 2 : ℝ), 0], ![0, 0]], Matrix.of ![![(0 : ℝ), 1 / 2], ![1 / 2, 0]]]

private lemma norm_finTwoContractingPair_zero : ‖finTwoContractingPair 0‖ = 1 / 2 := by
  have hdiag : finTwoContractingPair 0 = diagonal ![(1 / 2 : ℝ), 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [finTwoContractingPair]
  rw [hdiag, l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
  · fin_cases i <;> norm_num
  · simpa using norm_le_pi_norm ![(1 / 2 : ℝ), 0] 0

private lemma norm_finTwoContractingPair_one : ‖finTwoContractingPair 1‖ = 1 / 2 := by
  set B := finTwoContractingPair 1
  have hsq_mat : Bᴴ * B = diagonal ![(1 / 4 : ℝ), 1 / 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, finTwoContractingPair, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hnorm_sq : ‖B‖ * ‖B‖ = 1 / 4 := by
    rw [← l2_opNorm_conjTranspose_mul_self, hsq_mat, l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> norm_num
    · simpa using norm_le_pi_norm ![(1 / 4 : ℝ), 1 / 4] 0
  nlinarith [norm_nonneg B]

private lemma perronRoot_finTwoContractingPair_one :
    perronRoot (finTwoContractingPair 1) = 1 / 2 := by
  refine le_antisymm
    (norm_finTwoContractingPair_one ▸ perronRoot_le_l2_opNorm (finTwoContractingPair 1)) ?_
  refine le_perronRoot_of_le_rowSum
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [finTwoContractingPair])
    (by norm_num) fun i ↦ ?_
  fin_cases i <;> simp [finTwoContractingPair, Fin.sum_univ_two]

private lemma maxWordOpNorm_finTwoContractingPair_one :
    maxWordOpNorm finTwoContractingPair 1 = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · rw [maxWordOpNorm_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨w, rfl⟩
    dsimp only
    rw [finWordProd_one]
    generalize w 0 = k
    fin_cases k
    · exact norm_finTwoContractingPair_zero.le
    · exact norm_finTwoContractingPair_one.le
  · have h := norm_finWordProd_le_maxWordOpNorm finTwoContractingPair (fun _ : Fin 1 ↦ 0)
    rwa [finWordProd_one, norm_finTwoContractingPair_zero] at h

/-- The non-commuting contracting pair `finTwoContractingPair` has generalized spectral radius
`1 / 2`. -/
theorem generalizedSpectralRadius_finTwoContractingPair :
    generalizedSpectralRadius finTwoContractingPair = 1 / 2 := by
  have hle_jsr : switchedJointSpectralRadius finTwoContractingPair ≤ 1 / 2 := by
    simpa [maxWordOpNorm_finTwoContractingPair_one] using
      switchedJointSpectralRadius_le_maxWordOpNorm_rpow finTwoContractingPair (le_rfl : 1 ≤ 1)
  have hge_gsr : 1 / 2 ≤ generalizedSpectralRadius finTwoContractingPair := by
    have h := perronRoot_finWordProd_rpow_le_generalizedSpectralRadius finTwoContractingPair
      (le_rfl : 1 ≤ 1) (fun _ ↦ 1)
    rwa [finWordProd_one, perronRoot_finTwoContractingPair_one, Nat.cast_one, div_self one_ne_zero,
      Real.rpow_one] at h
  exact le_antisymm
    ((generalizedSpectralRadius_le_switchedJointSpectralRadius finTwoContractingPair).trans hle_jsr)
    hge_gsr

/-- The non-commuting contracting pair `finTwoContractingPair` has joint spectral radius `1 / 2`. -/
theorem switchedJointSpectralRadius_finTwoContractingPair :
    switchedJointSpectralRadius finTwoContractingPair = 1 / 2 := by
  have hle_jsr : switchedJointSpectralRadius finTwoContractingPair ≤ 1 / 2 := by
    simpa [maxWordOpNorm_finTwoContractingPair_one] using
      switchedJointSpectralRadius_le_maxWordOpNorm_rpow finTwoContractingPair (le_rfl : 1 ≤ 1)
  exact le_antisymm hle_jsr
    (generalizedSpectralRadius_finTwoContractingPair ▸
      generalizedSpectralRadius_le_switchedJointSpectralRadius finTwoContractingPair)

/-- `finTwoContractingPair` satisfies spectral finiteness (attained at length `1`). -/
theorem hasSpectralFiniteness_finTwoContractingPair :
    HasSpectralFiniteness finTwoContractingPair := by
  refine ⟨1, le_rfl, fun _ ↦ 1, ?_⟩
  rw [finWordProd_one, perronRoot_finTwoContractingPair_one,
    generalizedSpectralRadius_finTwoContractingPair]
  norm_num

/-- `finTwoContractingPair` is absolutely stable under arbitrary switching. -/
theorem isAbsolutelyStable_finTwoContractingPair :
    IsAbsolutelyStable finTwoContractingPair := by
  rw [isAbsolutelyStable_iff_switchedJointSpectralRadius_lt_one,
    switchedJointSpectralRadius_finTwoContractingPair]
  norm_num

/-- Classic matrix-unit pair `E₁₂ = [[0, 1], [0, 0]]`, `E₂₁ = [[0, 0], [1, 0]]` on `ℝ²`: each
individual matrix is nilpotent (`perronRoot = 0`), yet alternating switching yields idempotent
products of spectral radius `1`. -/
noncomputable def finTwoNilpotentSwitchPair : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![Matrix.of ![![(0 : ℝ), 1], ![0, 0]], Matrix.of ![![(0 : ℝ), 0], ![1, 0]]]

/-- Both individual modes of `finTwoNilpotentSwitchPair` have Perron root `0`. -/
theorem perronRoot_finTwoNilpotentSwitchPair_modes :
    perronRoot (finTwoNilpotentSwitchPair 0) = 0 ∧
      perronRoot (finTwoNilpotentSwitchPair 1) = 0 := by
  refine ⟨perronRoot_fin_two_nilpotent, ?_⟩
  set N : Matrix (Fin 2) (Fin 2) ℝ := finTwoNilpotentSwitchPair 1
  have hsq : N ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [N, finTwoNilpotentSwitchPair, sq, Matrix.mul_apply, Fin.sum_univ_two]
  have hnn : ∀ i j, 0 ≤ N i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [N, finTwoNilpotentSwitchPair]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (perronRoot_nonneg N)
  rw [zero_add]
  have hrow : ∀ i : Fin 2, ∑ j : Fin 2, (N ^ 2) i j < ε ^ 2 := fun i ↦ by
    rw [hsq]; simp [pow_pos hε 2]
  have hlt := perronRoot_lt_of_pow_rowSum_lt hnn (by omega : 0 < 2) hrow
  exact le_of_lt ((pow_lt_pow_iff_left₀ (perronRoot_nonneg N) hε.le (by omega)).mp hlt)

private lemma norm_finTwoNilpotentSwitchPair_zero : ‖finTwoNilpotentSwitchPair 0‖ = 1 := by
  set E := finTwoNilpotentSwitchPair 0
  have hsq_mat : Eᴴ * E = diagonal ![(0 : ℝ), 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E, finTwoNilpotentSwitchPair, Matrix.mul_apply, Fin.sum_univ_two]
  have hnorm_sq : ‖E‖ * ‖E‖ = 1 := by
    rw [← l2_opNorm_conjTranspose_mul_self, hsq_mat, l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> norm_num
    · simpa using norm_le_pi_norm ![(0 : ℝ), 1] 1
  nlinarith [norm_nonneg E]

private lemma norm_finTwoNilpotentSwitchPair_one : ‖finTwoNilpotentSwitchPair 1‖ = 1 := by
  set E := finTwoNilpotentSwitchPair 1
  have hsq_mat : Eᴴ * E = diagonal ![(1 : ℝ), 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E, finTwoNilpotentSwitchPair, Matrix.mul_apply, Fin.sum_univ_two]
  have hnorm_sq : ‖E‖ * ‖E‖ = 1 := by
    rw [← l2_opNorm_conjTranspose_mul_self, hsq_mat, l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> norm_num
    · simpa using norm_le_pi_norm ![(1 : ℝ), 0] 0
  nlinarith [norm_nonneg E]

private lemma maxWordOpNorm_finTwoNilpotentSwitchPair_one :
    maxWordOpNorm finTwoNilpotentSwitchPair 1 = 1 := by
  refine le_antisymm ?_ ?_
  · rw [maxWordOpNorm_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨w, rfl⟩
    dsimp only
    rw [finWordProd_one]
    generalize w 0 = k
    fin_cases k
    · exact norm_finTwoNilpotentSwitchPair_zero.le
    · exact norm_finTwoNilpotentSwitchPair_one.le
  · have h := norm_finWordProd_le_maxWordOpNorm finTwoNilpotentSwitchPair (fun _ : Fin 1 ↦ 0)
    rwa [finWordProd_one, norm_finTwoNilpotentSwitchPair_zero] at h

/-- The length-`2` alternating word `![1, 0]` for `finTwoNilpotentSwitchPair` has product
`E₁₂ * E₂₁ = [[1, 0], [0, 0]]` with real Perron root `1`. -/
theorem perronRoot_finWordProd_finTwoNilpotentSwitchPair :
    perronRoot (finWordProd finTwoNilpotentSwitchPair ![1, 0]) = 1 := by
  set P := finWordProd finTwoNilpotentSwitchPair ![1, 0]
  have hP : P = diagonal ![(1 : ℝ), 0] := by
    have h2 : P = finTwoNilpotentSwitchPair 0 * finTwoNilpotentSwitchPair 1 :=
      finWordProd_two finTwoNilpotentSwitchPair ![1, 0]
    rw [h2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [finTwoNilpotentSwitchPair, Matrix.mul_apply, Fin.sum_univ_two]
  have hnormP : ‖P‖ = 1 := by
    rw [hP, l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> norm_num
    · simpa using norm_le_pi_norm ![(1 : ℝ), 0] 0
  refine le_antisymm (hnormP ▸ perronRoot_le_l2_opNorm P) ?_
  have hspec : (1 : ℂ) ∈ spectrum ℂ (P.map Complex.ofReal) := by
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    refine ⟨![1, 0], fun h ↦ one_ne_zero (congr_fun h 0), ?_⟩
    ext i; fin_cases i <;> simp [hP, mulVec, dotProduct]
  by_contra! hlt
  have hlt' : spectralRadius ℂ (P.map Complex.ofReal) < ‖(1 : ℂ)‖₊ := by
    rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot, nnNorm_one, ENNReal.coe_one]
    exact ENNReal.ofReal_lt_one.mpr hlt
  exact hspec (spectrum.mem_resolventSet_of_spectralRadius_lt hlt')

/-- `finTwoNilpotentSwitchPair` has generalized spectral radius `1`. -/
theorem generalizedSpectralRadius_finTwoNilpotentSwitchPair :
    generalizedSpectralRadius finTwoNilpotentSwitchPair = 1 := by
  have hle_jsr : switchedJointSpectralRadius finTwoNilpotentSwitchPair ≤ 1 := by
    simpa [maxWordOpNorm_finTwoNilpotentSwitchPair_one] using
      switchedJointSpectralRadius_le_maxWordOpNorm_rpow finTwoNilpotentSwitchPair (le_rfl : 1 ≤ 1)
  have hge_gsr : 1 ≤ generalizedSpectralRadius finTwoNilpotentSwitchPair := by
    have h := perronRoot_finWordProd_rpow_le_generalizedSpectralRadius finTwoNilpotentSwitchPair
      (by omega : 1 ≤ 2) ![1, 0]
    rwa [perronRoot_finWordProd_finTwoNilpotentSwitchPair, Real.one_rpow] at h
  exact le_antisymm
    ((generalizedSpectralRadius_le_switchedJointSpectralRadius finTwoNilpotentSwitchPair).trans
      hle_jsr)
    hge_gsr

/-- `finTwoNilpotentSwitchPair` has joint spectral radius `1`. -/
theorem switchedJointSpectralRadius_finTwoNilpotentSwitchPair :
    switchedJointSpectralRadius finTwoNilpotentSwitchPair = 1 := by
  have hle_jsr : switchedJointSpectralRadius finTwoNilpotentSwitchPair ≤ 1 := by
    simpa [maxWordOpNorm_finTwoNilpotentSwitchPair_one] using
      switchedJointSpectralRadius_le_maxWordOpNorm_rpow finTwoNilpotentSwitchPair (le_rfl : 1 ≤ 1)
  exact le_antisymm hle_jsr
    (generalizedSpectralRadius_finTwoNilpotentSwitchPair ▸
      generalizedSpectralRadius_le_switchedJointSpectralRadius finTwoNilpotentSwitchPair)

/-- `finTwoNilpotentSwitchPair` satisfies spectral finiteness (attained at length `2`, though not
at length `1`). -/
theorem hasSpectralFiniteness_finTwoNilpotentSwitchPair :
    HasSpectralFiniteness finTwoNilpotentSwitchPair := by
  refine ⟨2, by omega, ![1, 0], ?_⟩
  rw [perronRoot_finWordProd_finTwoNilpotentSwitchPair,
    generalizedSpectralRadius_finTwoNilpotentSwitchPair, Real.one_rpow]

/-- `finTwoNilpotentSwitchPair` is not periodically switched-stable despite both individual modes
having Perron root `0`. -/
theorem not_isPeriodicallySwitchedStable_finTwoNilpotentSwitchPair :
    ¬ IsPeriodicallySwitchedStable finTwoNilpotentSwitchPair := by
  intro h
  have hlt := h (by omega : 1 ≤ 2) ![1, 0]
  rw [perronRoot_finWordProd_finTwoNilpotentSwitchPair] at hlt
  exact lt_irrefl 1 hlt

/-- `finTwoNilpotentSwitchPair` is not absolutely stable. -/
theorem not_isAbsolutelyStable_finTwoNilpotentSwitchPair :
    ¬ IsAbsolutelyStable finTwoNilpotentSwitchPair :=
  fun h ↦ not_isPeriodicallySwitchedStable_finTwoNilpotentSwitchPair h.isPeriodicallySwitchedStable

/-- `finTwoNilpotentSwitchPair` is uniformly product-bounded (`β = 1`), separating
`IsProductBounded` from `IsAbsolutelyStable`. -/
theorem isProductBounded_finTwoNilpotentSwitchPair :
    IsProductBounded finTwoNilpotentSwitchPair := by
  refine ⟨1, le_rfl, fun σ n ↦ ?_⟩
  have h1 : max (maxWordOpNorm finTwoNilpotentSwitchPair 1) 1 = 1 := by
    rw [maxWordOpNorm_finTwoNilpotentSwitchPair_one, max_self]
  simpa [h1] using norm_switchedProd_le_pow_max_one finTwoNilpotentSwitchPair σ n

end FinTwoWitnesses

end Matrix
