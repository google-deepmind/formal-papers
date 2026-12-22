module

public import PaperLib.NumericalAnalysis.NeuralNetwork.HopfieldNetwork
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discrete Convergence, Fixed Points, and Spurious Local Minima of Hopfield Networks

Convergence and landscape theory for deterministic asynchronous Hopfield neural networks on a
finite neuron index set `ι` over `ℝ`, built on `HopfieldNetwork`.

## Main declarations

- **Positive-spin tie-breaking potential**: `HopfieldNet.posSpinCount`,
  `HopfieldNet.posSpinCount_le_card`,
  `HopfieldNet.posSpinCount_lt_updateNeuron_of_localField_eq_zero`.
- **Global and one-flip local energy minima**: `HopfieldNet.IsGlobalMin`,
  `HopfieldNet.IsGlobalMin.isIsingSpinVec`, `HopfieldNet.IsGlobalMin.energy_le`,
  `HopfieldNet.card_isIsingSpinVec`, `HopfieldNet.exists_isGlobalMin`,
  `HopfieldNet.IsOneFlipLocalMin`, `HopfieldNet.IsGlobalMin.isOneFlipLocalMin`.
- **Asynchronous fixed points**: `HopfieldNet.IsFixedPoint`,
  `HopfieldNet.isFixedPoint_iff_bipolarSign`, `HopfieldNet.IsFixedPoint.updateAll_eq`,
  `HopfieldNet.IsFixedPoint.isOneFlipLocalMin`.
- **Finite-time convergence of asynchronous and steepest-descent dynamics**:
  `HopfieldNet.traj_injective_of_updateNeuron_ne`, `HopfieldNet.traj_length_lt_two_pow_card`,
  `HopfieldNet.asyncStep`, `HopfieldNet.convergeFrom`, `HopfieldNet.isFixedPoint_convergeFrom`,
  `HopfieldNet.isOneFlipLocalMin_convergeFrom`, `HopfieldNet.energy_convergeFrom_le`,
  `HopfieldNet.neuronEnergyDrop`, `HopfieldNet.exists_steepest_flip`, `HopfieldNet.steepestStep`,
  `HopfieldNet.steepestConvergeFrom`, `HopfieldNet.isFixedPoint_steepestConvergeFrom`,
  `HopfieldNet.isOneFlipLocalMin_steepestConvergeFrom`,
  `HopfieldNet.energy_steepestConvergeFrom_le`.
- **Existence of spurious non-global local minima**:
  `HopfieldNet.exists_nonGlobal_isOneFlipLocalMin`.

## References

* David Biesner, Thore Gerlach, Christian Bauckhage, Bernd Kliem, Rafet Sifa, *Solving Subset
  Sum Problems using Quantum Inspired Optimization Algorithms with Applications in Auditing and
  Financial Data Analysis*, arXiv:2211.02653 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace NeuralNetwork

/-! ### Positive-spin tie-breaking potential -/

section PosSpinCount

/-- Number of neurons currently in the `+1` spin state. -/
@[expose] noncomputable def HopfieldNet.posSpinCount {ι : Type*} [Fintype ι] (s : ι → ℝ) : ℕ :=
  (@Finset.filter ι (fun i ↦ s i = 1) (Classical.decPred _) Finset.univ).card

/-- Definitional unfolding for `HopfieldNet.posSpinCount`. -/
theorem HopfieldNet.posSpinCount_def {ι : Type*} [Fintype ι] (s : ι → ℝ) :
    HopfieldNet.posSpinCount s =
      (@Finset.filter ι (fun i ↦ s i = 1) (Classical.decPred _) Finset.univ).card := rfl

/-- Application lemma for `HopfieldNet.posSpinCount`. -/
@[simp, grind =]
theorem HopfieldNet.posSpinCount_apply {ι : Type*} [Fintype ι] (s : ι → ℝ) :
    HopfieldNet.posSpinCount s =
      (@Finset.filter ι (fun i ↦ s i = 1) (Classical.decPred _) Finset.univ).card := rfl

/-- `HopfieldNet.posSpinCount s` never exceeds `Fintype.card ι`. -/
theorem HopfieldNet.posSpinCount_le_card {ι : Type*} [Fintype ι] (s : ι → ℝ) :
    HopfieldNet.posSpinCount s ≤ Fintype.card ι :=
  Finset.card_filter_le _ _

/-- When an asynchronous update at neuron `i` strictly changes `s` under zero local field
(`net.localField s i = 0`), coordinate `i` becomes `1`, strictly increasing `posSpinCount`. -/
theorem HopfieldNet.posSpinCount_lt_updateNeuron_of_localField_eq_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] (net : HopfieldNet ι) (s : ι → ℝ) {i : ι}
    (hne : net.updateNeuron s i ≠ s) (hfield : net.localField s i = 0) :
    HopfieldNet.posSpinCount s < HopfieldNet.posSpinCount (net.updateNeuron s i) := by
  classical
  have hb1 : bipolarSign (net.localField s i) = 1 := by
    rw [hfield]
    exact bipolarSign_of_nonneg le_rfl
  have hne_val : bipolarSign (net.localField s i) ≠ s i := fun heq ↦
    hne ((net.updateNeuron_eq_self_iff s i).mpr heq)
  have hsi_ne1 : s i ≠ 1 := fun h1 ↦ hne_val (hb1.trans h1.symm)
  let S₁ : Finset ι := @Finset.filter ι (fun j ↦ s j = 1) (Classical.decPred _) Finset.univ
  let S₂ : Finset ι :=
    @Finset.filter ι (fun j ↦ net.updateNeuron s i j = 1) (Classical.decPred _) Finset.univ
  change S₁.card < S₂.card
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ j, ?_⟩
    have hji : j ≠ i := fun heq ↦ hsi_ne1 (heq ▸ hj.2)
    rw [net.updateNeuron_ne s hji]
    exact hj.2
  · intro heq
    have hi2 : i ∈ S₂ := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ i, by rw [net.updateNeuron_same s i, hb1]⟩
    have hi1 : i ∈ S₁ := heq ▸ hi2
    rw [Finset.mem_filter] at hi1
    exact hsi_ne1 hi1.2

end PosSpinCount

/-! ### Global minima, one-flip local minima, and cardinality of the bipolar state space -/

section EnergyMinima

private noncomputable def isingSpinVecEquivBool (ι : Type*) :
    {s : ι → ℝ // Optimization.Qubo.IsIsingSpinVec s} ≃ (ι → Bool) where
  toFun s i := @decide (s.val i = 1) (Classical.propDecidable _)
  invFun b := ⟨fun i ↦ if b i then 1 else -1, fun i ↦ by
    cases hbi : b i
    · exact Or.inr (ite_eq_right_iff.mpr fun h ↦ absurd (hbi.symm.trans h) Bool.false_ne_true)
    · exact Or.inl (ite_eq_left_iff.mpr fun h ↦ absurd hbi h)⟩
  left_inv s := by
    ext i
    rcases s.property i with h1 | hm1
    · simp only [h1, decide_true, ↓reduceIte]
    · have hne : ¬ ((-1 : ℝ) = 1) := by norm_num
      simp only [hm1, hne, decide_false, Bool.false_eq_true, ↓reduceIte]
  right_inv b := by
    ext i
    cases hbi : b i
    · have hne : ¬ ((-1 : ℝ) = 1) := by norm_num
      simp only [hbi, Bool.false_eq_true, ↓reduceIte, hne, decide_false]
    · simp only [hbi, ↓reduceIte, decide_true]

/-- A state `s : ι → ℝ` is a global minimum of a Hopfield network `net` if it is a bipolar spin
vector whose energy is less than or equal to that of every bipolar spin vector. -/
@[expose] def HopfieldNet.IsGlobalMin {ι : Type*} [Fintype ι]
    (net : HopfieldNet ι) (s : ι → ℝ) : Prop :=
  Optimization.Qubo.IsIsingSpinVec s ∧
    ∀ s' : ι → ℝ, Optimization.Qubo.IsIsingSpinVec s' → net.energy s ≤ net.energy s'

/-- Definitional unfolding for `HopfieldNet.IsGlobalMin`. -/
theorem HopfieldNet.isGlobalMin_def {ι : Type*} [Fintype ι]
    (net : HopfieldNet ι) (s : ι → ℝ) :
    net.IsGlobalMin s =
      (Optimization.Qubo.IsIsingSpinVec s ∧
        ∀ s' : ι → ℝ, Optimization.Qubo.IsIsingSpinVec s' → net.energy s ≤ net.energy s') :=
  rfl

/-- Characterization of `HopfieldNet.IsGlobalMin`. -/
@[simp, grind =]
theorem HopfieldNet.isGlobalMin_iff {ι : Type*} [Fintype ι]
    (net : HopfieldNet ι) (s : ι → ℝ) :
    net.IsGlobalMin s ↔
      Optimization.Qubo.IsIsingSpinVec s ∧
        ∀ s' : ι → ℝ, Optimization.Qubo.IsIsingSpinVec s' → net.energy s ≤ net.energy s' :=
  Iff.rfl

/-- Projection from `HopfieldNet.IsGlobalMin` to `Optimization.Qubo.IsIsingSpinVec`. -/
theorem HopfieldNet.IsGlobalMin.isIsingSpinVec {ι : Type*} [Fintype ι]
    {net : HopfieldNet ι} {s : ι → ℝ} (h : net.IsGlobalMin s) :
    Optimization.Qubo.IsIsingSpinVec s :=
  h.1

/-- Energy minimality of a global minimum against any bipolar spin vector `s'`. -/
theorem HopfieldNet.IsGlobalMin.energy_le {ι : Type*} [Fintype ι]
    {net : HopfieldNet ι} {s : ι → ℝ} (h : net.IsGlobalMin s)
    {s' : ι → ℝ} (hs' : Optimization.Qubo.IsIsingSpinVec s') :
    net.energy s ≤ net.energy s' :=
  h.2 s' hs'

/-- The bipolar Ising spin state space `{-1, 1}^ι` has cardinality `2 ^ Fintype.card ι`. -/
theorem HopfieldNet.card_isIsingSpinVec (ι : Type*) [Fintype ι] :
    Nat.card {s : ι → ℝ // Optimization.Qubo.IsIsingSpinVec s} = 2 ^ Fintype.card ι := by
  rw [Nat.card_congr (isingSpinVecEquivBool ι), Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Every Hopfield network on a finite index set `ι` admits at least one global minimum. -/
theorem HopfieldNet.exists_isGlobalMin {ι : Type*} [Fintype ι] (net : HopfieldNet ι) :
    ∃ s : ι → ℝ, net.IsGlobalMin s := by
  have hfin : Finite {s : ι → ℝ // Optimization.Qubo.IsIsingSpinVec s} :=
    Finite.of_equiv (ι → Bool) (isingSpinVecEquivBool ι).symm
  have hne : Nonempty {s : ι → ℝ // Optimization.Qubo.IsIsingSpinVec s} :=
    ⟨⟨fun _ ↦ 1, Optimization.Qubo.isIsingSpinVec_one⟩⟩
  rcases Finite.exists_min (fun x : {s : ι → ℝ // Optimization.Qubo.IsIsingSpinVec s} ↦
      net.energy x.val) with ⟨s₀, hs₀⟩
  exact ⟨s₀.val, s₀.property, fun s' hs' ↦ hs₀ ⟨s', hs'⟩⟩

/-- A state `s : ι → ℝ` is a one-flip local minimum of a Hopfield network `net` if it is a bipolar
spin vector and flipping any single coordinate `i` does not strictly decrease the energy. -/
@[expose] def HopfieldNet.IsOneFlipLocalMin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (net : HopfieldNet ι) (s : ι → ℝ) : Prop :=
  Optimization.Qubo.IsIsingSpinVec s ∧
    ∀ i : ι, net.energy s ≤ net.energy (net.setCoord s i (-s i))

/-- Definitional unfolding for `HopfieldNet.IsOneFlipLocalMin`. -/
theorem HopfieldNet.isOneFlipLocalMin_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (net : HopfieldNet ι) (s : ι → ℝ) :
    net.IsOneFlipLocalMin s =
      (Optimization.Qubo.IsIsingSpinVec s ∧
        ∀ i : ι, net.energy s ≤ net.energy (net.setCoord s i (-s i))) :=
  rfl

/-- Characterization of `HopfieldNet.IsOneFlipLocalMin`. -/
@[simp, grind =]
theorem HopfieldNet.isOneFlipLocalMin_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (net : HopfieldNet ι) (s : ι → ℝ) :
    net.IsOneFlipLocalMin s ↔
      Optimization.Qubo.IsIsingSpinVec s ∧
        ∀ i : ι, net.energy s ≤ net.energy (net.setCoord s i (-s i)) :=
  Iff.rfl

/-- Projection from `HopfieldNet.IsOneFlipLocalMin` to `Optimization.Qubo.IsIsingSpinVec`. -/
theorem HopfieldNet.IsOneFlipLocalMin.isIsingSpinVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {net : HopfieldNet ι} {s : ι → ℝ} (h : net.IsOneFlipLocalMin s) :
    Optimization.Qubo.IsIsingSpinVec s :=
  h.1

/-- Flipping any single coordinate of a one-flip local minimum does not decrease the energy. -/
theorem HopfieldNet.IsOneFlipLocalMin.energy_le_flip {ι : Type*} [Fintype ι] [DecidableEq ι]
    {net : HopfieldNet ι} {s : ι → ℝ} (h : net.IsOneFlipLocalMin s) (i : ι) :
    net.energy s ≤ net.energy (net.setCoord s i (-s i)) :=
  h.2 i

/-- Every global minimum of a Hopfield network is a one-flip local minimum. -/
theorem HopfieldNet.IsGlobalMin.isOneFlipLocalMin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {net : HopfieldNet ι} {s : ι → ℝ} (h : net.IsGlobalMin s) :
    net.IsOneFlipLocalMin s := by
  refine ⟨h.1, fun i ↦ h.2 _ (net.isIsingSpinVec_setCoord h.1 i ?_)⟩
  rcases h.1 i with h1 | hm1
  · right; rw [h1]
  · left; rw [hm1, neg_neg]

end EnergyMinima

/-! ### Asynchronous fixed points and local-minimum equivalence -/

section FixedPoints

/-- A bipolar spin vector `s` is a fixed point of `net` if every asynchronous single-neuron
update `net.updateNeuron s i` leaves `s` unchanged. -/
@[expose] def HopfieldNet.IsFixedPoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (net : HopfieldNet ι) (s : ι → ℝ) : Prop :=
  Optimization.Qubo.IsIsingSpinVec s ∧ ∀ i : ι, net.updateNeuron s i = s

/-- Definitional unfolding for `HopfieldNet.IsFixedPoint`. -/
theorem HopfieldNet.isFixedPoint_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (net : HopfieldNet ι) (s : ι → ℝ) :
    net.IsFixedPoint s =
      (Optimization.Qubo.IsIsingSpinVec s ∧ ∀ i : ι, net.updateNeuron s i = s) :=
  rfl

/-- Characterization of `HopfieldNet.IsFixedPoint`. -/
@[simp, grind =]
theorem HopfieldNet.isFixedPoint_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (net : HopfieldNet ι) (s : ι → ℝ) :
    net.IsFixedPoint s ↔
      Optimization.Qubo.IsIsingSpinVec s ∧ ∀ i : ι, net.updateNeuron s i = s :=
  Iff.rfl

/-- Projection from `HopfieldNet.IsFixedPoint` to `Optimization.Qubo.IsIsingSpinVec`. -/
theorem HopfieldNet.IsFixedPoint.isIsingSpinVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {net : HopfieldNet ι} {s : ι → ℝ} (h : net.IsFixedPoint s) :
    Optimization.Qubo.IsIsingSpinVec s :=
  h.1

/-- Coordinatewise asynchronous invariance at a fixed point. -/
theorem HopfieldNet.IsFixedPoint.updateNeuron_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {net : HopfieldNet ι} {s : ι → ℝ} (h : net.IsFixedPoint s) (i : ι) :
    net.updateNeuron s i = s :=
  h.2 i

/-- `net.IsFixedPoint s` holds if and only if `bipolarSign (net.localField s i) = s i` for every
neuron `i`. -/
theorem HopfieldNet.isFixedPoint_iff_bipolarSign {ι : Type*} [Fintype ι] [DecidableEq ι]
    (net : HopfieldNet ι) (s : ι → ℝ) :
    net.IsFixedPoint s ↔ ∀ i : ι, bipolarSign (net.localField s i) = s i := by
  constructor
  · intro h i
    exact (net.updateNeuron_eq_self_iff s i).mp (h.2 i)
  · intro h
    refine ⟨fun i ↦ ?_, fun i ↦ (net.updateNeuron_eq_self_iff s i).mpr (h i)⟩
    rw [← h i]
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using bipolarSign_mem (net.localField s i)

/-- Every fixed point of `net` is invariant under the synchronous update `net.updateAll`. -/
theorem HopfieldNet.IsFixedPoint.updateAll_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {net : HopfieldNet ι} {s : ι → ℝ} (h : net.IsFixedPoint s) :
    net.updateAll s = s := by
  ext i
  rw [updateAll_apply]
  exact (net.isFixedPoint_iff_bipolarSign s).mp h i

/-- On a well-formed Hopfield network, every fixed point is a one-flip local minimum. -/
theorem HopfieldNet.IsFixedPoint.isOneFlipLocalMin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {net : HopfieldNet ι} (hw : net.IsWellFormed) {s : ι → ℝ} (h : net.IsFixedPoint s) :
    net.IsOneFlipLocalMin s := by
  refine ⟨h.1, fun i ↦ ?_⟩
  have hb : bipolarSign (net.localField s i) = s i :=
    (net.isFixedPoint_iff_bipolarSign s).mp h i
  have hdiff : net.energy (net.setCoord s i (-s i)) - net.energy s =
      2 * |net.localField s i| := by
    rw [net.energy_setCoord_sub hw s i (-s i), ← hb]
    calc
      -(-bipolarSign (net.localField s i) - bipolarSign (net.localField s i)) *
          net.localField s i =
          2 * (net.localField s i * bipolarSign (net.localField s i)) := by ring
      _ = 2 * |net.localField s i| := by rw [mul_bipolarSign_eq_abs]
  have habs : 0 ≤ |net.localField s i| := abs_nonneg _
  linarith

end FixedPoints

/-! ### Finite-time convergence of asynchronous Hopfield dynamics -/

section AsynchronousConvergence

private theorem traj_isIsingSpinVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {net : HopfieldNet ι} {seq : ℕ → (ι → ℝ)} {T : ℕ}
    (h0 : Optimization.Qubo.IsIsingSpinVec (seq 0))
    (hstep : ∀ k < T, ∃ i : ι, seq (k + 1) = net.updateNeuron (seq k) i ∧ seq (k + 1) ≠ seq k) :
    ∀ k ≤ T, Optimization.Qubo.IsIsingSpinVec (seq k) := by
  intro k
  induction k with
  | zero => intro _; exact h0
  | succ k ih =>
    intro hk
    rcases hstep k (Nat.lt_of_succ_le hk) with ⟨i, hi, _⟩
    rw [hi]
    exact net.isIsingSpinVec_updateNeuron (ih (Nat.le_of_succ_le hk)) i

private theorem traj_energy_antitone {ι : Type*} [Fintype ι] [DecidableEq ι]
    {net : HopfieldNet ι} (hw : net.IsWellFormed)
    {seq : ℕ → (ι → ℝ)} {T : ℕ}
    (h0 : Optimization.Qubo.IsIsingSpinVec (seq 0))
    (hstep : ∀ k < T, ∃ i : ι, seq (k + 1) = net.updateNeuron (seq k) i ∧ seq (k + 1) ≠ seq k)
    (a b : ℕ) (hab : a ≤ b) (hbT : b ≤ T) :
    net.energy (seq b) ≤ net.energy (seq a) := by
  have hspin := traj_isIsingSpinVec h0 hstep
  induction hab with
  | refl => exact le_rfl
  | @step m hm ih =>
    rcases hstep m (Nat.lt_of_succ_le hbT) with ⟨i, hi, _⟩
    have hle : net.energy (seq (m + 1)) ≤ net.energy (seq m) := by
      rw [hi]
      exact net.energy_updateNeuron_le hw (hspin m (Nat.le_of_succ_le hbT)) i
    exact hle.trans (ih (Nat.le_of_succ_le hbT))

private theorem traj_posSpinCount_lt_of_energy_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {net : HopfieldNet ι} (hw : net.IsWellFormed)
    {seq : ℕ → (ι → ℝ)} {T : ℕ}
    (h0 : Optimization.Qubo.IsIsingSpinVec (seq 0))
    (hstep : ∀ k < T, ∃ i : ι, seq (k + 1) = net.updateNeuron (seq k) i ∧ seq (k + 1) ≠ seq k)
    (a b : ℕ) (hab : a < b) (hbT : b ≤ T) (heq : net.energy (seq b) = net.energy (seq a)) :
    HopfieldNet.posSpinCount (seq a) < HopfieldNet.posSpinCount (seq b) := by
  have hspin := traj_isIsingSpinVec h0 hstep
  have hant := traj_energy_antitone hw h0 hstep
  induction hab with
  | refl =>
    rcases hstep a (Nat.lt_of_succ_le hbT) with ⟨i, hi, hne⟩
    have hne' : net.updateNeuron (seq a) i ≠ seq a := hi ▸ hne
    have hf0 : net.localField (seq a) i = 0 := by
      by_contra hfnz
      have hlt := net.energy_updateNeuron_lt hw (hspin a (Nat.le_of_succ_le hbT)) hne' hfnz
      rw [← hi] at hlt
      linarith
    rw [hi]
    exact net.posSpinCount_lt_updateNeuron_of_localField_eq_zero (seq a) hne' hf0
  | @step m hm ih =>
    have hmT : m ≤ T := Nat.le_of_succ_le hbT
    have hle1 : net.energy (seq (m + 1)) ≤ net.energy (seq m) :=
      hant m (m + 1) (Nat.le_succ m) hbT
    have hle2 : net.energy (seq m) ≤ net.energy (seq a) :=
      hant a m (Nat.le_of_lt hm) hmT
    have heq_m : net.energy (seq m) = net.energy (seq a) := by linarith
    rcases hstep m (Nat.lt_of_succ_le hbT) with ⟨i, hi, hne⟩
    have hne' : net.updateNeuron (seq m) i ≠ seq m := hi ▸ hne
    have hf0 : net.localField (seq m) i = 0 := by
      by_contra hfnz
      have hlt := net.energy_updateNeuron_lt hw (hspin m hmT) hne' hfnz
      rw [← hi] at hlt
      linarith
    have hstep_lt : HopfieldNet.posSpinCount (seq m) < HopfieldNet.posSpinCount (seq (m + 1)) := by
      rw [hi]
      exact net.posSpinCount_lt_updateNeuron_of_localField_eq_zero (seq m) hne' hf0
    exact (ih hmT heq_m).trans hstep_lt

/-- Any trajectory of strictly state-changing asynchronous single-neuron updates on a well-formed
Hopfield network visits pairwise distinct states. -/
theorem HopfieldNet.traj_injective_of_updateNeuron_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {net : HopfieldNet ι} (hw : net.IsWellFormed)
    {seq : ℕ → (ι → ℝ)} {T : ℕ}
    (h0 : Optimization.Qubo.IsIsingSpinVec (seq 0))
    (hstep : ∀ k < T, ∃ i : ι, seq (k + 1) = net.updateNeuron (seq k) i ∧ seq (k + 1) ≠ seq k) :
    Set.InjOn seq (Set.Iic T) := by
  have hcnt := traj_posSpinCount_lt_of_energy_eq hw h0 hstep
  intro a ha b hb heq
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exfalso
    have he : net.energy (seq b) = net.energy (seq a) := by rw [heq]
    have hlt_cnt := hcnt a b hlt hb he
    rw [heq] at hlt_cnt
    exact lt_irrefl _ hlt_cnt
  · rfl
  · exfalso
    have he : net.energy (seq a) = net.energy (seq b) := by rw [heq]
    have hlt_cnt := hcnt b a hgt ha he
    rw [heq] at hlt_cnt
    exact lt_irrefl _ hlt_cnt

/-- Any trajectory of strictly state-changing asynchronous single-neuron updates on a well-formed
Hopfield network has length strictly less than `2 ^ Fintype.card ι`. -/
theorem HopfieldNet.traj_length_lt_two_pow_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    {net : HopfieldNet ι} (hw : net.IsWellFormed)
    {seq : ℕ → (ι → ℝ)} {T : ℕ}
    (h0 : Optimization.Qubo.IsIsingSpinVec (seq 0))
    (hstep : ∀ k < T, ∃ i : ι, seq (k + 1) = net.updateNeuron (seq k) i ∧ seq (k + 1) ≠ seq k) :
    T < 2 ^ Fintype.card ι := by
  have hspin := traj_isIsingSpinVec h0 hstep
  have hinj := net.traj_injective_of_updateNeuron_ne hw h0 hstep
  have hfin : Finite {s : ι → ℝ // Optimization.Qubo.IsIsingSpinVec s} :=
    Finite.of_equiv (ι → Bool) (isingSpinVecEquivBool ι).symm
  let f : Fin (T + 1) → {s : ι → ℝ // Optimization.Qubo.IsIsingSpinVec s} :=
    fun k ↦ ⟨seq k.val, hspin k.val (Nat.lt_succ_iff.mp k.isLt)⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    have hseq : seq a.val = seq b.val := congrArg Subtype.val hab
    exact Fin.ext (hinj (Nat.lt_succ_iff.mp a.isLt) (Nat.lt_succ_iff.mp b.isLt) hseq)
  have hcard := Nat.card_le_card_of_injective f hfinj
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, HopfieldNet.card_isIsingSpinVec] at hcard
  omega

/-- Deterministic asynchronous single-neuron step picking an unstable neuron when one exists and
leaving fixed points unchanged. -/
@[expose] noncomputable def HopfieldNet.asyncStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (net : HopfieldNet ι) (s : ι → ℝ) : ι → ℝ :=
  @dite (ι → ℝ) (∃ i : ι, net.updateNeuron s i ≠ s) (Classical.propDecidable _)
    (fun h ↦ net.updateNeuron s (Classical.choose h))
    (fun _ ↦ s)

/-- Definitional unfolding for `HopfieldNet.asyncStep`. -/
theorem HopfieldNet.asyncStep_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (net : HopfieldNet ι) (s : ι → ℝ) :
    net.asyncStep s =
      @dite (ι → ℝ) (∃ i : ι, net.updateNeuron s i ≠ s) (Classical.propDecidable _)
        (fun h ↦ net.updateNeuron s (Classical.choose h))
        (fun _ ↦ s) :=
  rfl

/-- At a fixed point, `HopfieldNet.asyncStep` returns `s` unchanged. -/
theorem HopfieldNet.asyncStep_of_forall_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (net : HopfieldNet ι) {s : ι → ℝ} (h : ∀ i : ι, net.updateNeuron s i = s) :
    net.asyncStep s = s := by
  rw [asyncStep_def]
  exact (@dite_eq_right_iff _ _ (Classical.propDecidable _)).mpr
    fun hex ↦ absurd hex (not_exists.mpr fun i hi ↦ hi (h i))

/-- Whenever at least one neuron changes under `updateNeuron`, `HopfieldNet.asyncStep` applies
`updateNeuron` at a strictly changing neuron. -/
theorem HopfieldNet.asyncStep_of_exists_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (net : HopfieldNet ι) {s : ι → ℝ} (h : ∃ i : ι, net.updateNeuron s i ≠ s) :
    ∃ i : ι, net.asyncStep s = net.updateNeuron s i ∧ net.asyncStep s ≠ s := by
  have heq : net.asyncStep s = net.updateNeuron s (Classical.choose h) := by
    rw [asyncStep_def]
    split_ifs
    rfl
  exact ⟨Classical.choose h, heq, heq ▸ Classical.choose_spec h⟩

/-- `HopfieldNet.asyncStep` preserves `Optimization.Qubo.IsIsingSpinVec`. -/
theorem HopfieldNet.isIsingSpinVec_asyncStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (net : HopfieldNet ι) {s : ι → ℝ} (hs : Optimization.Qubo.IsIsingSpinVec s) :
    Optimization.Qubo.IsIsingSpinVec (net.asyncStep s) := by
  by_cases h : ∃ i : ι, net.updateNeuron s i ≠ s
  · rcases net.asyncStep_of_exists_ne h with ⟨i, hi, _⟩
    rw [hi]
    exact net.isIsingSpinVec_updateNeuron hs i
  · push Not at h
    rw [net.asyncStep_of_forall_eq h]
    exact hs

/-- On a well-formed Hopfield network, `HopfieldNet.asyncStep` never increases energy on bipolar
spin vectors. -/
theorem HopfieldNet.energy_asyncStep_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {net : HopfieldNet ι} (hw : net.IsWellFormed)
    {s : ι → ℝ} (hs : Optimization.Qubo.IsIsingSpinVec s) :
    net.energy (net.asyncStep s) ≤ net.energy s := by
  by_cases h : ∃ i : ι, net.updateNeuron s i ≠ s
  · rcases net.asyncStep_of_exists_ne h with ⟨i, hi, _⟩
    rw [hi]
    exact net.energy_updateNeuron_le hw hs i
  · push Not at h
    rw [net.asyncStep_of_forall_eq h]

/-- Convergent state obtained by iterating `net.asyncStep` for `2 ^ Fintype.card ι` steps
from `s₀`. -/
@[expose] noncomputable def HopfieldNet.convergeFrom {ι : Type*} [Fintype ι] [DecidableEq ι]
    (net : HopfieldNet ι) (s₀ : ι → ℝ) : ι → ℝ :=
  (net.asyncStep^[2 ^ Fintype.card ι]) s₀

/-- Definitional unfolding for `HopfieldNet.convergeFrom`. -/
theorem HopfieldNet.convergeFrom_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (net : HopfieldNet ι) (s₀ : ι → ℝ) :
    net.convergeFrom s₀ = (net.asyncStep^[2 ^ Fintype.card ι]) s₀ := rfl

/-- Application lemma for `HopfieldNet.convergeFrom`. -/
@[simp, grind =]
theorem HopfieldNet.convergeFrom_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (net : HopfieldNet ι) (s₀ : ι → ℝ) :
    net.convergeFrom s₀ = (net.asyncStep^[2 ^ Fintype.card ι]) s₀ := rfl

private theorem isIsingSpinVec_iterate_asyncStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (net : HopfieldNet ι) {s₀ : ι → ℝ} (hs₀ : Optimization.Qubo.IsIsingSpinVec s₀) (k : ℕ) :
    Optimization.Qubo.IsIsingSpinVec ((net.asyncStep^[k]) s₀) := by
  induction k with
  | zero => exact hs₀
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact net.isIsingSpinVec_asyncStep ih

/-- Starting from any bipolar spin vector `s₀` on a well-formed Hopfield network,
`net.convergeFrom s₀` is a fixed point. -/
theorem HopfieldNet.isFixedPoint_convergeFrom {ι : Type*} [Fintype ι] [DecidableEq ι]
    {net : HopfieldNet ι} (hw : net.IsWellFormed)
    {s₀ : ι → ℝ} (hs₀ : Optimization.Qubo.IsIsingSpinVec s₀) :
    net.IsFixedPoint (net.convergeFrom s₀) := by
  refine ⟨isIsingSpinVec_iterate_asyncStep net hs₀ (2 ^ Fintype.card ι), ?_⟩
  by_contra hnot
  have hstep : ∀ k < 2 ^ Fintype.card ι,
      ∃ i : ι, (net.asyncStep^[k + 1]) s₀ = net.updateNeuron ((net.asyncStep^[k]) s₀) i ∧
        (net.asyncStep^[k + 1]) s₀ ≠ (net.asyncStep^[k]) s₀ := by
    intro k hk
    have hex : ∃ i : ι, net.updateNeuron ((net.asyncStep^[k]) s₀) i ≠ (net.asyncStep^[k]) s₀ := by
      by_contra hno
      push Not at hno
      have hfix : net.asyncStep ((net.asyncStep^[k]) s₀) = (net.asyncStep^[k]) s₀ :=
        net.asyncStep_of_forall_eq hno
      have hconst : ∀ m : ℕ, (net.asyncStep^[k + m]) s₀ = (net.asyncStep^[k]) s₀ := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Nat.add_succ, Function.iterate_succ_apply', ihm, hfix]
      have hend : net.convergeFrom s₀ = (net.asyncStep^[k]) s₀ := by
        rw [convergeFrom_apply, ← Nat.add_sub_of_le (Nat.le_of_lt hk), hconst]
      rw [hend] at hnot
      exact hnot hno
    rcases net.asyncStep_of_exists_ne hex with ⟨i, hi, hne⟩
    refine ⟨i, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', hi]
    · rw [Function.iterate_succ_apply']
      exact hne
  exact lt_irrefl _
    (net.traj_length_lt_two_pow_card (seq := fun k ↦ (net.asyncStep^[k]) s₀) hw hs₀ hstep)

/-- Starting from any bipolar spin vector `s₀` on a well-formed Hopfield network,
`net.convergeFrom s₀` is a one-flip local minimum. -/
theorem HopfieldNet.isOneFlipLocalMin_convergeFrom {ι : Type*} [Fintype ι] [DecidableEq ι]
    {net : HopfieldNet ι} (hw : net.IsWellFormed)
    {s₀ : ι → ℝ} (hs₀ : Optimization.Qubo.IsIsingSpinVec s₀) :
    net.IsOneFlipLocalMin (net.convergeFrom s₀) :=
  (net.isFixedPoint_convergeFrom hw hs₀).isOneFlipLocalMin hw

/-- On a well-formed Hopfield network, `net.convergeFrom s₀` has energy at most `net.energy s₀`. -/
theorem HopfieldNet.energy_convergeFrom_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {net : HopfieldNet ι} (hw : net.IsWellFormed)
    {s₀ : ι → ℝ} (hs₀ : Optimization.Qubo.IsIsingSpinVec s₀) :
    net.energy (net.convergeFrom s₀) ≤ net.energy s₀ := by
  have hiter : ∀ k : ℕ, net.energy ((net.asyncStep^[k]) s₀) ≤ net.energy s₀ := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (net.energy_asyncStep_le hw (isIsingSpinVec_iterate_asyncStep net hs₀ k)).trans ih
  exact hiter (2 ^ Fintype.card ι)

end AsynchronousConvergence

/-! ### Steepest-descent single-neuron dynamics -/

section SteepestDescent

/-- Energy change `E(u_i(s)) - E(s)` resulting from updating neuron `i` at state `s`. -/
@[expose] noncomputable def HopfieldNet.neuronEnergyDrop {ι : Type*} [Fintype ι] [DecidableEq ι]
    (net : HopfieldNet ι) (s : ι → ℝ) (i : ι) : ℝ :=
  net.energy (net.updateNeuron s i) - net.energy s

/-- Definitional unfolding for `HopfieldNet.neuronEnergyDrop`. -/
theorem HopfieldNet.neuronEnergyDrop_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (net : HopfieldNet ι) (s : ι → ℝ) (i : ι) :
    net.neuronEnergyDrop s i = net.energy (net.updateNeuron s i) - net.energy s := rfl

/-- Application lemma for `HopfieldNet.neuronEnergyDrop`. -/
@[simp, grind =]
theorem HopfieldNet.neuronEnergyDrop_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (net : HopfieldNet ι) (s : ι → ℝ) (i : ι) :
    net.neuronEnergyDrop s i = net.energy (net.updateNeuron s i) - net.energy s := rfl

/-- Exact algebraic formula for `HopfieldNet.neuronEnergyDrop` on a well-formed network. -/
theorem HopfieldNet.neuronEnergyDrop_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {net : HopfieldNet ι} (hw : net.IsWellFormed) (s : ι → ℝ) (i : ι) :
    net.neuronEnergyDrop s i = -(bipolarSign (net.localField s i) - s i) * net.localField s i :=
  net.energy_updateNeuron_sub hw s i

/-- On a well-formed Hopfield network, `HopfieldNet.neuronEnergyDrop` is nonpositive on bipolar
spin vectors. -/
theorem HopfieldNet.neuronEnergyDrop_nonpos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {net : HopfieldNet ι} (hw : net.IsWellFormed)
    {s : ι → ℝ} (hs : Optimization.Qubo.IsIsingSpinVec s) (i : ι) :
    net.neuronEnergyDrop s i ≤ 0 :=
  sub_nonpos.mpr (net.energy_updateNeuron_le hw hs i)

/-- Whenever at least one neuron changes under `updateNeuron`, there exists a neuron `i` whose
update strictly changes `s` and minimizes `net.neuronEnergyDrop s` among all unstable neurons. -/
theorem HopfieldNet.exists_steepest_flip {ι : Type*} [Fintype ι] [DecidableEq ι]
    (net : HopfieldNet ι) (s : ι → ℝ) (h : ∃ i : ι, net.updateNeuron s i ≠ s) :
    ∃ i : ι, net.updateNeuron s i ≠ s ∧
      ∀ j : ι, net.updateNeuron s j ≠ s → net.neuronEnergyDrop s i ≤ net.neuronEnergyDrop s j := by
  let S : Finset ι :=
    @Finset.filter ι (fun i ↦ net.updateNeuron s i ≠ s) (Classical.decPred _) Finset.univ
  have hS : S.Nonempty := by
    rcases h with ⟨i, hi⟩
    exact ⟨i, @Finset.mem_filter ι (fun k ↦ net.updateNeuron s k ≠ s) (Classical.decPred _)
      Finset.univ i |>.mpr ⟨Finset.mem_univ i, hi⟩⟩
  rcases Finset.exists_min_image S (fun i ↦ net.neuronEnergyDrop s i) hS with ⟨i, hiS, hmin⟩
  have hi_ne : net.updateNeuron s i ≠ s :=
    (@Finset.mem_filter ι (fun k ↦ net.updateNeuron s k ≠ s) (Classical.decPred _)
      Finset.univ i |>.mp hiS).2
  refine ⟨i, hi_ne, fun j hj ↦ ?_⟩
  exact hmin j (@Finset.mem_filter ι (fun k ↦ net.updateNeuron s k ≠ s) (Classical.decPred _)
    Finset.univ j |>.mpr ⟨Finset.mem_univ j, hj⟩)

/-- Steepest-descent single-neuron step choosing an unstable neuron with minimal
`neuronEnergyDrop` when one exists and leaving fixed points unchanged. -/
@[expose] noncomputable def HopfieldNet.steepestStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (net : HopfieldNet ι) (s : ι → ℝ) : ι → ℝ :=
  @dite (ι → ℝ) (∃ i : ι, net.updateNeuron s i ≠ s) (Classical.propDecidable _)
    (fun h ↦ net.updateNeuron s (Classical.choose (net.exists_steepest_flip s h)))
    (fun _ ↦ s)

/-- Definitional unfolding for `HopfieldNet.steepestStep`. -/
theorem HopfieldNet.steepestStep_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (net : HopfieldNet ι) (s : ι → ℝ) :
    net.steepestStep s =
      @dite (ι → ℝ) (∃ i : ι, net.updateNeuron s i ≠ s) (Classical.propDecidable _)
        (fun h ↦ net.updateNeuron s (Classical.choose (net.exists_steepest_flip s h)))
        (fun _ ↦ s) :=
  rfl

/-- At a fixed point, `HopfieldNet.steepestStep` returns `s` unchanged. -/
theorem HopfieldNet.steepestStep_of_forall_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (net : HopfieldNet ι) {s : ι → ℝ} (h : ∀ i : ι, net.updateNeuron s i = s) :
    net.steepestStep s = s := by
  rw [steepestStep_def]
  exact (@dite_eq_right_iff _ _ (Classical.propDecidable _)).mpr
    fun hex ↦ absurd hex (not_exists.mpr fun i hi ↦ hi (h i))

/-- Whenever at least one neuron changes under `updateNeuron`, `HopfieldNet.steepestStep` updates
a strictly changing neuron achieving minimal `neuronEnergyDrop`. -/
theorem HopfieldNet.steepestStep_of_exists_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (net : HopfieldNet ι) {s : ι → ℝ} (h : ∃ i : ι, net.updateNeuron s i ≠ s) :
    ∃ i : ι, net.steepestStep s = net.updateNeuron s i ∧ net.steepestStep s ≠ s ∧
      ∀ j : ι, net.updateNeuron s j ≠ s → net.neuronEnergyDrop s i ≤ net.neuronEnergyDrop s j := by
  have hspec := Classical.choose_spec (net.exists_steepest_flip s h)
  have heq : net.steepestStep s =
      net.updateNeuron s (Classical.choose (net.exists_steepest_flip s h)) := by
    rw [steepestStep_def]
    split_ifs
    rfl
  exact ⟨Classical.choose (net.exists_steepest_flip s h), heq, heq ▸ hspec.1, hspec.2⟩

/-- `HopfieldNet.steepestStep` preserves `Optimization.Qubo.IsIsingSpinVec`. -/
theorem HopfieldNet.isIsingSpinVec_steepestStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (net : HopfieldNet ι) {s : ι → ℝ} (hs : Optimization.Qubo.IsIsingSpinVec s) :
    Optimization.Qubo.IsIsingSpinVec (net.steepestStep s) := by
  by_cases h : ∃ i : ι, net.updateNeuron s i ≠ s
  · rcases net.steepestStep_of_exists_ne h with ⟨i, hi, _, _⟩
    rw [hi]
    exact net.isIsingSpinVec_updateNeuron hs i
  · push Not at h
    rw [net.steepestStep_of_forall_eq h]
    exact hs

/-- On a well-formed Hopfield network, `HopfieldNet.steepestStep` never increases energy on
bipolar spin vectors. -/
theorem HopfieldNet.energy_steepestStep_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {net : HopfieldNet ι} (hw : net.IsWellFormed)
    {s : ι → ℝ} (hs : Optimization.Qubo.IsIsingSpinVec s) :
    net.energy (net.steepestStep s) ≤ net.energy s := by
  by_cases h : ∃ i : ι, net.updateNeuron s i ≠ s
  · rcases net.steepestStep_of_exists_ne h with ⟨i, hi, _, _⟩
    rw [hi]
    exact net.energy_updateNeuron_le hw hs i
  · push Not at h
    rw [net.steepestStep_of_forall_eq h]

/-- Convergent state obtained by iterating `net.steepestStep` for `2 ^ Fintype.card ι` steps
from `s₀`. -/
@[expose] noncomputable def HopfieldNet.steepestConvergeFrom {ι : Type*} [Fintype ι] [DecidableEq ι]
    (net : HopfieldNet ι) (s₀ : ι → ℝ) : ι → ℝ :=
  (net.steepestStep^[2 ^ Fintype.card ι]) s₀

/-- Definitional unfolding for `HopfieldNet.steepestConvergeFrom`. -/
theorem HopfieldNet.steepestConvergeFrom_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (net : HopfieldNet ι) (s₀ : ι → ℝ) :
    net.steepestConvergeFrom s₀ = (net.steepestStep^[2 ^ Fintype.card ι]) s₀ := rfl

/-- Application lemma for `HopfieldNet.steepestConvergeFrom`. -/
@[simp, grind =]
theorem HopfieldNet.steepestConvergeFrom_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (net : HopfieldNet ι) (s₀ : ι → ℝ) :
    net.steepestConvergeFrom s₀ = (net.steepestStep^[2 ^ Fintype.card ι]) s₀ := rfl

private theorem isIsingSpinVec_iterate_steepestStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (net : HopfieldNet ι) {s₀ : ι → ℝ} (hs₀ : Optimization.Qubo.IsIsingSpinVec s₀) (k : ℕ) :
    Optimization.Qubo.IsIsingSpinVec ((net.steepestStep^[k]) s₀) := by
  induction k with
  | zero => exact hs₀
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact net.isIsingSpinVec_steepestStep ih

/-- Starting from any bipolar spin vector `s₀` on a well-formed Hopfield network,
`net.steepestConvergeFrom s₀` is a fixed point. -/
theorem HopfieldNet.isFixedPoint_steepestConvergeFrom {ι : Type*} [Fintype ι] [DecidableEq ι]
    {net : HopfieldNet ι} (hw : net.IsWellFormed)
    {s₀ : ι → ℝ} (hs₀ : Optimization.Qubo.IsIsingSpinVec s₀) :
    net.IsFixedPoint (net.steepestConvergeFrom s₀) := by
  refine ⟨isIsingSpinVec_iterate_steepestStep net hs₀ (2 ^ Fintype.card ι), ?_⟩
  by_contra hnot
  have hstep : ∀ k < 2 ^ Fintype.card ι,
      ∃ i : ι, (net.steepestStep^[k + 1]) s₀ = net.updateNeuron ((net.steepestStep^[k]) s₀) i ∧
        (net.steepestStep^[k + 1]) s₀ ≠ (net.steepestStep^[k]) s₀ := by
    intro k hk
    have hex : ∃ i : ι, net.updateNeuron ((net.steepestStep^[k]) s₀) i ≠
      (net.steepestStep^[k]) s₀ := by
      by_contra hno
      push Not at hno
      have hfix : net.steepestStep ((net.steepestStep^[k]) s₀) = (net.steepestStep^[k]) s₀ :=
        net.steepestStep_of_forall_eq hno
      have hconst : ∀ m : ℕ, (net.steepestStep^[k + m]) s₀ = (net.steepestStep^[k]) s₀ := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Nat.add_succ, Function.iterate_succ_apply', ihm, hfix]
      have hend : net.steepestConvergeFrom s₀ = (net.steepestStep^[k]) s₀ := by
        rw [steepestConvergeFrom_apply, ← Nat.add_sub_of_le (Nat.le_of_lt hk), hconst]
      rw [hend] at hnot
      exact hnot hno
    rcases net.steepestStep_of_exists_ne hex with ⟨i, hi, hne, _⟩
    refine ⟨i, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', hi]
    · rw [Function.iterate_succ_apply']
      exact hne
  exact lt_irrefl _
    (net.traj_length_lt_two_pow_card (seq := fun k ↦ (net.steepestStep^[k]) s₀) hw hs₀ hstep)

/-- Starting from any bipolar spin vector `s₀` on a well-formed Hopfield network,
`net.steepestConvergeFrom s₀` is a one-flip local minimum. -/
theorem HopfieldNet.isOneFlipLocalMin_steepestConvergeFrom {ι : Type*} [Fintype ι] [DecidableEq ι]
    {net : HopfieldNet ι} (hw : net.IsWellFormed)
    {s₀ : ι → ℝ} (hs₀ : Optimization.Qubo.IsIsingSpinVec s₀) :
    net.IsOneFlipLocalMin (net.steepestConvergeFrom s₀) :=
  (net.isFixedPoint_steepestConvergeFrom hw hs₀).isOneFlipLocalMin hw

/-- On a well-formed Hopfield network, `net.steepestConvergeFrom s₀` has energy at most
`net.energy s₀`. -/
theorem HopfieldNet.energy_steepestConvergeFrom_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {net : HopfieldNet ι} (hw : net.IsWellFormed)
    {s₀ : ι → ℝ} (hs₀ : Optimization.Qubo.IsIsingSpinVec s₀) :
    net.energy (net.steepestConvergeFrom s₀) ≤ net.energy s₀ := by
  have hiter : ∀ k : ℕ, net.energy ((net.steepestStep^[k]) s₀) ≤ net.energy s₀ := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (net.energy_steepestStep_le hw (isIsingSpinVec_iterate_steepestStep net hs₀ k)).trans ih
  exact hiter (2 ^ Fintype.card ι)

end SteepestDescent

/-! ### Spurious non-global local minima -/

section SpuriousLocalMinima

/-- There exists a well-formed two-neuron Hopfield network and a bipolar spin state `s` that is a
fixed point, a one-flip local minimum, and invariant under `convergeFrom`, yet fails to be a
global minimum. -/
theorem HopfieldNet.exists_nonGlobal_isOneFlipLocalMin :
    ∃ (net : HopfieldNet (Fin 2)) (s : Fin 2 → ℝ),
      net.IsWellFormed ∧ net.IsFixedPoint s ∧ net.IsOneFlipLocalMin s ∧
        net.convergeFrom s = s ∧ ¬ net.IsGlobalMin s := by
  let net : HopfieldNet (Fin 2) :=
    { weights := !![(0 : ℝ), 2; 2, 0]
      threshold := ![-(1 / 2 : ℝ), 0] }
  let s : Fin 2 → ℝ := ![-1, -1]
  let s_glob : Fin 2 → ℝ := ![1, 1]
  have hw : net.IsWellFormed := by
    refine ⟨?_, fun i ↦ by fin_cases i <;> simp [net]⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [net]
  have hs_spin : Optimization.Qubo.IsIsingSpinVec s := by
    intro i
    fin_cases i <;> simp [s]
  have hupd : ∀ i : Fin 2, net.updateNeuron s i = s := by
    intro i
    rw [net.updateNeuron_eq_self_iff]
    fin_cases i
    · change bipolarSign (net.localField s 0) = s 0
      have hf0 : net.localField s 0 < 0 := by
        rw [localField_eq_sum, Fin.sum_univ_two]
        simp [net, s]
        norm_num
      rw [bipolarSign_of_neg hf0]
      simp [s]
    · change bipolarSign (net.localField s 1) = s 1
      have hf1 : net.localField s 1 < 0 := by
        rw [localField_eq_sum, Fin.sum_univ_two]
        simp [net, s]
      rw [bipolarSign_of_neg hf1]
      simp [s]
  have hfp : net.IsFixedPoint s := ⟨hs_spin, hupd⟩
  have hloc : net.IsOneFlipLocalMin s := hfp.isOneFlipLocalMin hw
  have hconv : net.convergeFrom s = s := by
    rw [convergeFrom_apply]
    exact Function.iterate_fixed (net.asyncStep_of_forall_eq hupd) _
  have hglob_spin : Optimization.Qubo.IsIsingSpinVec s_glob := by
    intro i
    fin_cases i <;> simp [s_glob]
  have he_s : net.energy s = -(3 / 2 : ℝ) := by
    rw [energy_eq_sum, Fin.sum_univ_two]
    simp [net, s, Fin.sum_univ_two]
    norm_num
  have he_glob : net.energy s_glob = -(5 / 2 : ℝ) := by
    rw [energy_eq_sum, Fin.sum_univ_two]
    simp [net, s_glob, Fin.sum_univ_two]
    norm_num
  have hnot_glob : ¬ net.IsGlobalMin s := by
    intro hgm
    have hle := hgm.energy_le hglob_spin
    linarith
  exact ⟨net, s, hw, hfp, hloc, hconv, hnot_glob⟩

end SpuriousLocalMinima

end NeuralNetwork
