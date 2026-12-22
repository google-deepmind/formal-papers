module

public import PaperLib.Analysis.Semigroups.EvolutionFamily

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.Compact
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory

/-!
# Discrete Kato Chain Perturbation, Volterra Operator Series, and Uniform L¹ Convergence

Analytic and algebraic engines on a real Banach space `E` for hyperbolic nonautonomous linear
evolution equations, proved under standard Lean axioms: (1) discrete Gronwall inequality,
perturbed operator chains, discrete Volterra recursion, and Kato's chain perturbation bound;
(2) compactness of `evolutionSimplex T`, Bochner integrability of perturbed evolution integrands,
and existence of the Picard–Neumann Volterra series `V` solving
`V t s x = W t s x + ∫ r in Ioc s t, W t r (B₀ r (V r s x))`;
(3) uniform `L¹` strong convergence along shifted time grids.

## Main declarations

* `PaperLib.LinearEvolution.discrete_gronwall_exp`, `PaperLib.LinearEvolution.unperturbedChain`,
  `PaperLib.LinearEvolution.perturbedChain`, `PaperLib.LinearEvolution.perturbedChain_eq_add_sum`,
  `PaperLib.LinearEvolution.norm_perturbedChain_le`,
  `PaperLib.LinearEvolution.isCompact_evolutionSimplex`,
  `PaperLib.LinearEvolution.integrableOn_evolution_perturb_apply`,
  `PaperLib.LinearEvolution.exists_volterraSeries`,
  `PaperLib.LinearEvolution.tendsto_integral_norm_op_sub_uniform`.

## References

* Roberto de A. Capistrano-Filho, Boumediène Chentouf, Victor H. Gonzalez Martinez, Juan Ricardo
  Muñoz, *On the boundary stabilization of the KdV-KdV system with time-dependent delay*,
  arXiv:2305.15532 (2023) (source licensed under CC0 1.0).
-/

public section
noncomputable section

open MeasureTheory Filter Set TopologicalSpace LinearEvolution
open scoped Topology

namespace PaperLib.LinearEvolution

universe u

/-! ### 1. Discrete Gronwall and Perturbed Operator Chains -/

private lemma discrete_gronwall_sum_exp {u w : ℕ → ℝ} {δ : ℝ} {N : ℕ} (hδ : 0 ≤ δ)
    (hw : ∀ i, 0 ≤ w i) (hrec : ∀ k < N, u k ≤ δ + ∑ i ∈ Finset.range k, w i * u i) :
    ∀ k < N, u k ≤ δ * Real.exp (∑ i ∈ Finset.range k, w i) := fun k hkN ↦ by
  let w' : ℕ → ℝ := fun i ↦ if i < N then w i else 0
  let s : ℕ → ℝ := fun j ↦ δ + ∑ i ∈ Finset.range j, w' i * u i
  have hstep : ∀ j ≥ 0, s (j + 1) ≤ (1 + w' j) * s j + 0 := fun j _ ↦ by
    dsimp [s]
    rw [Finset.sum_range_succ, add_zero]
    by_cases hj : j < N
    · have hrec' : u j ≤ δ + ∑ i ∈ Finset.range j, w' i * u i := by
        refine (hrec j hj).trans_eq <| congrArg (δ + ·) <| Finset.sum_congr rfl fun i hi ↦ ?_
        simp [w', (Finset.mem_range.mp hi).trans hj]
      simp only [w', hj, ↓reduceIte]
      nlinarith [hw j, hrec']
    · simp [w', hj]
  have hs := discrete_gronwall (u := s) (b := fun _ ↦ 0) (c := w') (n₀ := 0)
    (by simpa [s] using hδ) hstep
    (fun j _ ↦ by dsimp [w']; split_ifs <;> [exact hw j; exact le_rfl])
    (fun _ _ ↦ le_rfl) (Nat.zero_le k)
  simp only [s, Finset.range_zero, Finset.sum_empty, add_zero, Finset.sum_const_zero,
    Nat.Ico_zero_eq_range] at hs
  have hsum_eq : ∑ i ∈ Finset.range k, w' i = ∑ i ∈ Finset.range k, w i :=
    Finset.sum_congr rfl fun i hi ↦ by simp [w', (Finset.mem_range.mp hi).trans hkN]
  have hrec' : u k ≤ δ + ∑ i ∈ Finset.range k, w' i * u i := by
    refine (hrec k hkN).trans_eq <| congrArg (δ + ·) <| Finset.sum_congr rfl fun i hi ↦ ?_
    simp [w', (Finset.mem_range.mp hi).trans hkN]
  rw [hsum_eq] at hs
  exact hrec'.trans hs

/-- Discrete Gronwall inequality on `ℕ` in exponential form: if `a k ≤ δ + α ∑_{i < k} a i` for
all `k < N` with `δ ≥ 0` and `α ≥ 0`, then `a k ≤ δ exp(k α)` for all `k < N`. -/
theorem discrete_gronwall_exp {a : ℕ → ℝ} {δ α : ℝ} {N : ℕ} (hδ : 0 ≤ δ) (hα : 0 ≤ α)
    (hrec : ∀ k < N, a k ≤ δ + α * ∑ i ∈ Finset.range k, a i) :
    ∀ k < N, a k ≤ δ * Real.exp (k * α) := fun k hkN ↦ by
  have h := discrete_gronwall_sum_exp hδ (fun _ ↦ hα)
    (fun j hj ↦ by simpa only [Finset.mul_sum] using hrec j hj) k hkN
  simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h

section OperatorChains

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def unperturbedChainLen (S : ℕ → E →L[ℝ] E) (a : ℕ) : ℕ → E →L[ℝ] E
  | 0 => S a
  | k + 1 => (S (a + k + 1)).comp (unperturbedChainLen S a k)

/-- Unperturbed operator chain `S b ∘L S (b - 1) ∘L ⋯ ∘L S a` for `a ≤ b`, and `id` for `b < a`. -/
def unperturbedChain (S : ℕ → E →L[ℝ] E) (a b : ℕ) : E →L[ℝ] E :=
  if a ≤ b then unperturbedChainLen S a (b - a) else ContinuousLinearMap.id ℝ E

private def perturbedChainLen (S D : ℕ → E →L[ℝ] E) (a : ℕ) : ℕ → E →L[ℝ] E
  | 0 => S a
  | k + 1 =>
    (S (a + k + 1)).comp
      ((ContinuousLinearMap.id ℝ E + D (a + k)).comp (perturbedChainLen S D a k))

/-- Perturbed operator chain inserting `(I + D j)` between consecutive factors `S (j + 1)` and
`S j` for `a ≤ j < b`, and `id` for `b < a`. -/
def perturbedChain (S D : ℕ → E →L[ℝ] E) (a b : ℕ) : E →L[ℝ] E :=
  if a ≤ b then perturbedChainLen S D a (b - a) else ContinuousLinearMap.id ℝ E

/-- On the diagonal `b = a`, `unperturbedChain S a a` reduces to `S a`. -/
@[simp] theorem unperturbedChain_self (S : ℕ → E →L[ℝ] E) (a : ℕ) :
    unperturbedChain S a a = S a := by simp [unperturbedChain, unperturbedChainLen]

/-- Below the diagonal `b < a`, `unperturbedChain S a b` is the identity operator. -/
theorem unperturbedChain_of_lt (S : ℕ → E →L[ℝ] E) {a b : ℕ} (h : b < a) :
    unperturbedChain S a b = ContinuousLinearMap.id ℝ E := by simp [unperturbedChain, not_le.mpr h]

/-- Right-extension recursion for `unperturbedChain`: for `a ≤ b`,
`unperturbedChain S a (b + 1) = (S (b + 1)).comp (unperturbedChain S a b)`. -/
theorem unperturbedChain_succ (S : ℕ → E →L[ℝ] E) {a b : ℕ} (hab : a ≤ b) :
    unperturbedChain S a (b + 1) = (S (b + 1)).comp (unperturbedChain S a b) := by
  have hab1 : a ≤ b + 1 := Nat.le_succ_of_le hab
  have hsub : b + 1 - a = (b - a) + 1 := by omega
  have hidx : a + (b - a) + 1 = b + 1 := by omega
  simp only [unperturbedChain, hab, hab1, ↓reduceIte, hsub, unperturbedChainLen, hidx]

/-- Multiplicative splitting property of `unperturbedChain` for `a ≤ j < b`. -/
theorem unperturbedChain_comp (S : ℕ → E →L[ℝ] E) {a j b : ℕ} (haj : a ≤ j) (hjb : j < b) :
    (unperturbedChain S (j + 1) b).comp (unperturbedChain S a j) = unperturbedChain S a b := by
  induction b, hjb using Nat.le_induction with
  | base => rw [unperturbedChain_self, unperturbedChain_succ S haj]
  | succ k hjk ih =>
    rw [unperturbedChain_succ S hjk, unperturbedChain_succ S (haj.trans (Nat.le_of_succ_le hjk)),
      ContinuousLinearMap.comp_assoc, ih]

/-- On the diagonal `b = a`, `perturbedChain S D a a` reduces to `S a`. -/
@[simp] theorem perturbedChain_self (S D : ℕ → E →L[ℝ] E) (a : ℕ) :
    perturbedChain S D a a = S a := by simp [perturbedChain, perturbedChainLen]

/-- Below the diagonal `b < a`, `perturbedChain S D a b` is the identity operator. -/
theorem perturbedChain_of_lt (S D : ℕ → E →L[ℝ] E) {a b : ℕ} (h : b < a) :
    perturbedChain S D a b = ContinuousLinearMap.id ℝ E := by simp [perturbedChain, not_le.mpr h]

/-- Right-extension recursion for `perturbedChain`: for `a ≤ b`,
`perturbedChain S D a (b + 1) = (S (b + 1)).comp ((id + D b).comp (perturbedChain S D a b))`. -/
theorem perturbedChain_succ (S D : ℕ → E →L[ℝ] E) {a b : ℕ} (hab : a ≤ b) :
    perturbedChain S D a (b + 1) =
      (S (b + 1)).comp ((ContinuousLinearMap.id ℝ E + D b).comp (perturbedChain S D a b)) := by
  have hab1 : a ≤ b + 1 := Nat.le_succ_of_le hab
  have hsub : b + 1 - a = (b - a) + 1 := by omega
  have hidx : a + (b - a) = b := by omega
  simp only [perturbedChain, hab, hab1, ↓reduceIte, hsub, perturbedChainLen, hidx]

/-- Discrete Volterra variation-of-constants identity relating `perturbedChain` and
`unperturbedChain` for `a ≤ b`. -/
theorem perturbedChain_eq_add_sum (S D : ℕ → E →L[ℝ] E) {a b : ℕ} (hab : a ≤ b) :
    perturbedChain S D a b =
      unperturbedChain S a b +
        ∑ j ∈ Finset.Ico a b,
          (unperturbedChain S (j + 1) b).comp ((D j).comp (perturbedChain S D a j)) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    have hcomp_sum : (S (k + 1)).comp (∑ j ∈ Finset.Ico a k,
        (unperturbedChain S (j + 1) k).comp ((D j).comp (perturbedChain S D a j))) =
        ∑ j ∈ Finset.Ico a k, (S (k + 1)).comp
          ((unperturbedChain S (j + 1) k).comp ((D j).comp (perturbedChain S D a j))) := by
      simpa only [ContinuousLinearMap.compL_apply] using
        map_sum (ContinuousLinearMap.compL ℝ E E E (S (k + 1)))
          (fun j ↦ (unperturbedChain S (j + 1) k).comp ((D j).comp (perturbedChain S D a j)))
          (Finset.Ico a k)
    rw [perturbedChain_succ S D hak, ContinuousLinearMap.add_comp, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_add]
    nth_rw 1 [ih]
    rw [ContinuousLinearMap.comp_add, ← unperturbedChain_succ S hak, hcomp_sum,
      Finset.sum_Ico_succ_top hak, unperturbedChain_self, add_assoc]
    congr 2
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [← ContinuousLinearMap.comp_assoc, ← unperturbedChain_succ S (Finset.mem_Ico.mp hj).2]

private lemma sum_Icc_split (Δ : ℕ → ℝ) {a j b : ℕ} (haj : a ≤ j) (hjb : j < b) :
    ∑ k ∈ Finset.Icc a b, Δ k =
      (∑ k ∈ Finset.Icc a j, Δ k) + ∑ k ∈ Finset.Icc (j + 1) b, Δ k := by
  rw [show Finset.Icc a b = Finset.Icc a j ∪ Finset.Icc (j + 1) b by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        simp only [Finset.mem_Icc] at h1 h2; omega)]

/-- Kato's stability perturbation bound for discrete operator chains: if all unperturbed
sub-chains satisfy `‖Q(i, j)‖ ≤ C exp(m ∑_{k ∈ [i, j]} Δ k)`, then the perturbed chain obeys
`‖P(a, b)‖ ≤ C exp(m ∑_{k ∈ [a, b]} Δ k) exp(C ∑_{j ∈ [a, b)} ‖D j‖)`. -/
theorem norm_perturbedChain_le (S D : ℕ → E →L[ℝ] E) (Δ : ℕ → ℝ) {C m : ℝ}
    (hC : 1 ≤ C) {a b : ℕ} (hab : a ≤ b)
    (hQ : ∀ i j, a ≤ i → i ≤ j → j ≤ b →
      ‖unperturbedChain S i j‖ ≤ C * Real.exp (m * ∑ k ∈ Finset.Icc i j, Δ k)) :
    ‖perturbedChain S D a b‖ ≤
      C * Real.exp (m * ∑ k ∈ Finset.Icc a b, Δ k) *
        Real.exp (C * ∑ j ∈ Finset.Ico a b, ‖D j‖) := by
  let Efac : ℕ → ℕ → ℝ := fun i j ↦ Real.exp (m * ∑ k ∈ Finset.Icc i j, Δ k)
  have hEpos : ∀ i j, 0 < Efac i j := fun _ _ ↦ Real.exp_pos _
  have hEsplit : ∀ i j n, i ≤ j → j < n → Efac i n = Efac i j * Efac (j + 1) n :=
    fun i j n hij hjn ↦ by simp only [Efac, sum_Icc_split Δ hij hjn, mul_add, Real.exp_add]
  let u : ℕ → ℝ := fun k ↦ ‖perturbedChain S D a (a + k)‖ / Efac a (a + k)
  let w : ℕ → ℝ := fun i ↦ C * ‖D (a + i)‖
  have hC0 : 0 ≤ C := by linarith
  have hw0 : ∀ i, 0 ≤ w i := fun _ ↦ mul_nonneg hC0 (norm_nonneg _)
  have hrec : ∀ k < b - a + 1, u k ≤ C + ∑ i ∈ Finset.range k, w i * u i := fun k hk ↦ by
    have hak_le : a + k ≤ b := by omega
    have hnorm : ‖perturbedChain S D a (a + k)‖ ≤ ‖unperturbedChain S a (a + k)‖ +
        ∑ j ∈ Finset.Ico a (a + k),
          ‖unperturbedChain S (j + 1) (a + k)‖ * ‖D j‖ * ‖perturbedChain S D a j‖ := by
      rw [perturbedChain_eq_add_sum S D (Nat.le_add_right a k)]
      refine (norm_add_le _ _).trans <| by
        gcongr
        refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ ↦ ?_
        calc ‖(unperturbedChain S (j + 1) (a + k)).comp ((D j).comp (perturbedChain S D a j))‖
            ≤ ‖unperturbedChain S (j + 1) (a + k)‖ * (‖D j‖ * ‖perturbedChain S D a j‖) :=
              (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
                mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
          _ = ‖unperturbedChain S (j + 1) (a + k)‖ * ‖D j‖ * ‖perturbedChain S D a j‖ := by ring
    have hQ0 := hQ a (a + k) le_rfl (Nat.le_add_right a k) hak_le
    have hsum_le : ∑ j ∈ Finset.Ico a (a + k),
          ‖unperturbedChain S (j + 1) (a + k)‖ * ‖D j‖ * ‖perturbedChain S D a j‖ ≤
        Efac a (a + k) * ∑ i ∈ Finset.range k, w i * u i := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hik : i < k := Finset.mem_range.mp hi
      have hQi := hQ (a + i + 1) (a + k) (by omega) (by omega) hak_le
      have hsp := hEsplit a (a + i) (a + k) (Nat.le_add_right a i) (by omega)
      have hEi : Efac a (a + i) ≠ 0 := (hEpos a (a + i)).ne'
      calc ‖unperturbedChain S (a + i + 1) (a + k)‖ * ‖D (a + i)‖ *
              ‖perturbedChain S D a (a + i)‖
          ≤ (C * Efac (a + i + 1) (a + k)) * ‖D (a + i)‖ *
              ‖perturbedChain S D a (a + i)‖ := by gcongr
        _ = Efac a (a + k) * (w i * u i) := by simp only [w, u, hsp]; field_simp [hEi]
    rw [div_le_iff₀ (hEpos a (a + k))]
    exact (show ‖perturbedChain S D a (a + k)‖ ≤
      C * Efac a (a + k) + Efac a (a + k) * ∑ i ∈ Finset.range k, w i * u i by linarith).trans_eq
      (by ring)
  have hgron := discrete_gronwall_sum_exp hC0 hw0 hrec (b - a) (Nat.lt_succ_self _)
  have hsum_w : ∑ i ∈ Finset.range (b - a), w i = C * ∑ j ∈ Finset.Ico a b, ‖D j‖ := by
    rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
  have hu_le : ‖perturbedChain S D a b‖ / Efac a b ≤
      C * Real.exp (C * ∑ j ∈ Finset.Ico a b, ‖D j‖) := by
    simpa only [u, Nat.add_sub_of_le hab, hsum_w] using hgron
  rw [div_le_iff₀ (hEpos a b)] at hu_le
  exact hu_le.trans_eq (by simp only [Efac]; ring)

end OperatorChains

/-! ### 2. Picard–Neumann Volterra Operator Series on `evolutionSimplex T` -/

private structure VolterraLayer (T MW MB : ℝ) (k : ℕ) (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  op : ℝ → ℝ → E →L[ℝ] E
  norm_le : ∀ t s : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
    ‖op t s‖ ≤ MW * (MW * MB * (t - s)) ^ k / (k.factorial : ℝ)
  strong_cont : ∀ x : E, ContinuousOn (fun p : ℝ × ℝ ↦ op p.1 p.2 x) (evolutionSimplex T)

section VolterraSeries

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The evolution simplex `{(t, s) | 0 ≤ s ≤ t ≤ T}` is compact in `ℝ × ℝ`. -/
theorem isCompact_evolutionSimplex (T : ℝ) : IsCompact (evolutionSimplex T) := by
  have hclosed : IsClosed (evolutionSimplex T) := by
    rw [show evolutionSimplex T = {p : ℝ × ℝ | (0 : ℝ) ≤ p.2} ∩ {p : ℝ × ℝ | p.2 ≤ p.1} ∩
        {p : ℝ × ℝ | p.1 ≤ T} by
      ext p; simp only [mem_evolutionSimplex_iff, mem_inter_iff, mem_ofPred_eq, and_assoc]]
    exact ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd continuous_fst)).inter
      (isClosed_le continuous_fst continuous_const)
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed fun p hp ↦ by
    rw [mem_evolutionSimplex_iff] at hp
    exact ⟨⟨hp.1.trans hp.2.1, hp.2.2⟩, ⟨hp.1, hp.2.1.trans hp.2.2⟩⟩

private lemma aestronglyMeasurable_evolution_right_apply {T : ℝ} {W : ℝ → ℝ → E →L[ℝ] E}
    (hW_cont : ∀ x : E, ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2 x) (evolutionSimplex T))
    {t s : ℝ} (hs : 0 ≤ s) (ht : t ≤ T)
    {f : ℝ → E} (hf : AEStronglyMeasurable f (volume.restrict (Ioc s t))) :
    AEStronglyMeasurable (fun r ↦ W t r (f r)) (volume.restrict (Ioc s t)) :=
  hf.apply_of_forall_of_continuousAt
    (fun y ↦ ((hW_cont y).comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ (hr : _ ∈ Icc s t) ↦ ⟨hs.trans hr.1, hr.2, ht⟩).aestronglyMeasurable_of_subset_isCompact
      isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self)
    (.of_forall fun r ↦ (W t r).continuous.continuousAt)

/-- Bochner integrability of the perturbed evolution integrand `r ↦ W t r (B₀ r (g r))` on
`Ioc s t`, given uniform operator bounds, joint strong continuity of `W`, strong Bochner
integrability of `B₀`, and `IntegrableOn g (Ioc s t) volume`. -/
theorem integrableOn_evolution_perturb_apply {T MW MB : ℝ} (hMW : 0 ≤ MW)
    {W : ℝ → ℝ → E →L[ℝ] E} {B₀ : ℝ → E →L[ℝ] E}
    (hW_bd : ∀ t s : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ‖W t s‖ ≤ MW)
    (hW_cont : ∀ x : E, ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2 x) (evolutionSimplex T))
    (hB_bd : ∀ r ∈ Icc (0 : ℝ) T, ‖B₀ r‖ ≤ MB)
    (hB_int : ∀ x : E, IntegrableOn (fun r ↦ B₀ r x) (Icc (0 : ℝ) T) volume)
    {t s : ℝ} (hs : 0 ≤ s) (ht : t ≤ T) {g : ℝ → E} (hg : IntegrableOn g (Ioc s t) volume) :
    IntegrableOn (fun r ↦ W t r (B₀ r (g r))) (Ioc s t) volume := by
  have hsub : Ioc s t ⊆ Icc (0 : ℝ) T := Ioc_subset_Icc_self.trans (Icc_subset_Icc hs ht)
  refine (hg.norm.const_mul (MW * MB)).mono'
    (aestronglyMeasurable_evolution_right_apply hW_cont hs ht <|
      hg.aestronglyMeasurable.apply_of_forall_of_continuousAt
        (fun y ↦ ((hB_int y).mono_set hsub).aestronglyMeasurable)
        (.of_forall fun r ↦ (B₀ r).continuous.continuousAt)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hr0 : 0 ≤ r := hs.trans hr.1.le
  exact ((((W t r).le_opNorm _).trans <|
    mul_le_mul (hW_bd t r hr0 hr.2 ht) ((B₀ r).le_opNorm (g r)) (norm_nonneg _) hMW).trans <|
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hB_bd r ⟨hr0, hr.2.trans ht⟩)
      (norm_nonneg _)) hMW).trans_eq (by ring)

private lemma setIntegral_Ioc_sub_pow {s t : ℝ} (hst : s ≤ t) (k : ℕ) :
    ∫ r in Ioc s t, (r - s) ^ k = (t - s) ^ (k + 1) / ((k : ℝ) + 1) := by
  rw [← intervalIntegral.integral_of_le hst,
    intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ k) s, integral_pow]; simp

private lemma tendsto_op_apply_of_mem_simplex {T MW : ℝ} {W : ℝ → ℝ → E →L[ℝ] E}
    (hW_bd : ∀ t s : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ‖W t s‖ ≤ MW)
    (hW_cont : ∀ x : E, ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2 x) (evolutionSimplex T))
    {ι : Type*} {l : Filter ι} {f g : ι → ℝ} {v : ι → E} {t s : ℝ} {x : E}
    (hp : (t, s) ∈ evolutionSimplex T) (hmem : ∀ᶠ i in l, (f i, g i) ∈ evolutionSimplex T)
    (hf : Tendsto f l (𝓝 t)) (hg : Tendsto g l (𝓝 s)) (hv : Tendsto v l (𝓝 x)) :
    Tendsto (fun i ↦ W (f i) (g i) (v i)) l (𝓝 (W t s x)) := by
  have h1 : Tendsto (fun i ↦ W (f i) (g i) x) l (𝓝 (W t s x)) :=
    ((hW_cont x).continuousWithinAt hp).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hf.prodMk_nhds hg, hmem⟩)
  have h2 : Tendsto (fun i ↦ W (f i) (g i) (v i - x)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) (hmem.mono fun i hi ↦ ?_)
      (by simpa only [mul_zero] using (tendsto_zero_iff_norm_tendsto_zero.mp
        (sub_self x ▸ hv.sub_const x)).const_mul MW)
    exact ((W (f i) (g i)).le_opNorm (v i - x)).trans
      (mul_le_mul_of_nonneg_right (hW_bd _ _ hi.1 hi.2.1 hi.2.2) (norm_nonneg _))
  simpa only [map_sub, sub_add_cancel, zero_add] using h2.add h1

private lemma ae_ne_two_restrict {A : Set ℝ} (a b : ℝ) :
    ∀ᵐ r ∂(volume.restrict A), r ≠ a ∧ r ≠ b := by
  have hne : ∀ c : ℝ, ∀ᵐ r ∂(volume.restrict A), r ≠ c := fun c ↦ by
    rw [ae_iff]
    exact measure_mono_null (fun r hr ↦ by simpa using hr) <|
      nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le A {c}).trans_eq (measure_singleton c))
  exact (hne a).and (hne b)

section VolterraIter

variable {T MW MB : ℝ} {W : ℝ → ℝ → E →L[ℝ] E} {B₀ : ℝ → E →L[ℝ] E}
variable (hMW : 0 ≤ MW) (hMB : 0 ≤ MB)
variable (hW_bd : ∀ t s : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ‖W t s‖ ≤ MW)
variable (hW_cont : ∀ x : E, ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2 x) (evolutionSimplex T))
variable (hB_bd : ∀ r ∈ Icc (0 : ℝ) T, ‖B₀ r‖ ≤ MB)
variable (hB_int : ∀ x : E, IntegrableOn (fun r ↦ B₀ r x) (Icc (0 : ℝ) T) volume)

include hMW hW_bd hW_cont hB_bd hB_int in
private lemma volterraLayer_integrableOn {k : ℕ} (L : VolterraLayer T MW MB k E)
    {t s : ℝ} (hs : 0 ≤ s) (ht : t ≤ T) (x : E) :
    IntegrableOn (fun r ↦ W t r (B₀ r (L.op r s x))) (Ioc s t) volume :=
  integrableOn_evolution_perturb_apply hMW hW_bd hW_cont hB_bd hB_int hs ht <|
    (((L.strong_cont x).comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ (hr : _ ∈ Icc s t) ↦ ⟨hs, hr.1, hr.2.trans ht⟩).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self

include hMW hMB hW_bd hW_cont hB_bd hB_int

private lemma volterraLayer_integral_norm_le {k : ℕ} (L : VolterraLayer T MW MB k E)
    {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (x : E) :
    ∫ r in Ioc s t, ‖W t r (B₀ r (L.op r s x))‖ ≤
      MW * (MW * MB * (t - s)) ^ (k + 1) / ((k + 1).factorial : ℝ) * ‖x‖ := by
  have hpw : ∀ r ∈ Ioc s t, ‖W t r (B₀ r (L.op r s x))‖ ≤
      (MW * (MW * MB) ^ (k + 1) / (k.factorial : ℝ) * ‖x‖) * (r - s) ^ k := fun r hr ↦ by
    have hr0 : 0 ≤ r := hs.trans hr.1.le
    have hrT : r ≤ T := hr.2.trans ht
    have hL := ((L.op r s).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (L.norm_le r s hs hr.1.le hrT) (norm_nonneg x))
    calc ‖W t r (B₀ r (L.op r s x))‖
        ≤ MW * (‖B₀ r‖ * ‖L.op r s x‖) := ((W t r).le_opNorm _).trans <|
          mul_le_mul (hW_bd t r hr0 hr.2 ht) ((B₀ r).le_opNorm _) (norm_nonneg _) hMW
      _ ≤ MW * (MB * (MW * (MW * MB * (r - s)) ^ k / (k.factorial : ℝ) * ‖x‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hB_bd r ⟨hr0, hrT⟩) hL (norm_nonneg _) hMB) hMW
      _ = (MW * (MW * MB) ^ (k + 1) / (k.factorial : ℝ) * ‖x‖) * (r - s) ^ k := by
          rw [mul_pow, pow_succ]; ring
  have hpow_int : IntegrableOn (fun r ↦ (r - s) ^ k) (Ioc s t) volume :=
    (((continuous_id.sub continuous_const).pow k).continuousOn.integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  have hle := setIntegral_mono_on
    (volterraLayer_integrableOn hMW hW_bd hW_cont hB_bd hB_int L hs ht x).norm
    (hpow_int.const_mul _) measurableSet_Ioc hpw
  rw [integral_const_mul, setIntegral_Ioc_sub_pow hst k] at hle
  refine hle.trans_eq ?_
  have hfac : (((k + 1).factorial : ℕ) : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [hfac, mul_pow, mul_pow]; field_simp [hk1, hkf]; ring

private def volterraNext (hT : 0 ≤ T) {k : ℕ} (L : VolterraLayer T MW MB k E) :
    VolterraLayer T MW MB (k + 1) E := by
  classical
  have hInt : ∀ t s : ℝ, 0 ≤ s → t ≤ T → ∀ x : E,
      IntegrableOn (fun r ↦ W t r (B₀ r (L.op r s x))) (Ioc s t) volume :=
    fun _ _ hs ht x ↦ volterraLayer_integrableOn hMW hW_bd hW_cont hB_bd hB_int L hs ht x
  let opFun : ℝ → ℝ → E →L[ℝ] E := fun t s ↦
    if h : (t, s) ∈ evolutionSimplex T then
      LinearMap.mkContinuous
        { toFun := fun x ↦ ∫ r in Ioc s t, W t r (B₀ r (L.op r s x))
          map_add' := fun x y ↦ by
            simpa only [map_add] using integral_add (hInt t s h.1 h.2.2 x) (hInt t s h.1 h.2.2 y)
          map_smul' := fun c x ↦ by
            simpa only [map_smul, RingHom.id_apply] using
              integral_smul c (fun r ↦ W t r (B₀ r (L.op r s x))) }
        (MW * (MW * MB * (t - s)) ^ (k + 1) / ((k + 1).factorial : ℝ))
        (fun x ↦ (norm_integral_le_integral_norm _).trans
          (volterraLayer_integral_norm_le hMW hMB hW_bd hW_cont hB_bd hB_int L h.1 h.2.1 h.2.2 x))
    else 0
  have hop_apply : ∀ t s : ℝ, (t, s) ∈ evolutionSimplex T → ∀ x : E,
      opFun t s x = ∫ r in Ioc s t, W t r (B₀ r (L.op r s x)) := fun t s h x ↦ by
    simp only [opFun, h, ↓reduceDIte, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk]
  refine ⟨opFun, fun t s hs hst ht ↦ ?_, fun x p₀ hp₀ ↦ ?_⟩
  · have hmem : (t, s) ∈ evolutionSimplex T := ⟨hs, hst, ht⟩
    have hts : 0 ≤ t - s := sub_nonneg.mpr hst
    simp only [opFun, hmem, ↓reduceDIte]
    exact LinearMap.mkContinuous_norm_le _ (by positivity) _
  · let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) T)
    let F : ℝ × ℝ → ℝ → E :=
      fun p r ↦ (Ioc p.2 p.1).indicator (fun r ↦ W p.1 r (B₀ r (L.op r p.2 x))) r
    have hF_int_eq : ∀ p ∈ evolutionSimplex T, opFun p.1 p.2 x = ∫ r, F p r ∂μ := fun p hp ↦ by
      rw [hop_apply p.1 p.2 hp x, integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (Ioc_subset_Icc_self.trans (Icc_subset_Icc hp.1 hp.2.2))]
    have hF_meas : ∀ᶠ p in 𝓝[evolutionSimplex T] p₀, AEStronglyMeasurable (F p) μ := by
      filter_upwards [self_mem_nhdsWithin] with p hp
      rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (Ioc_subset_Icc_self.trans (Icc_subset_Icc hp.1 hp.2.2))]
      exact (hInt p.1 p.2 hp.1 hp.2.2 x).aestronglyMeasurable
    let Bconst : ℝ := MW * MB * (MW * (MW * MB * T) ^ k / (k.factorial : ℝ) * ‖x‖)
    have hF_bound : ∀ᶠ p in 𝓝[evolutionSimplex T] p₀, ∀ᵐ r ∂μ, ‖F p r‖ ≤ Bconst := by
      filter_upwards [self_mem_nhdsWithin] with p hp
      refine ae_of_all _ fun r ↦ ?_
      by_cases hr : r ∈ Ioc p.2 p.1
      · simp only [F, indicator_of_mem hr]
        have hr0 : 0 ≤ r := hp.1.trans hr.1.le
        have hrT : r ≤ T := hr.2.trans hp.2.2
        have hrs0 : 0 ≤ r - p.2 := sub_nonneg.mpr hr.1.le
        have hrs_le : r - p.2 ≤ T := by linarith [hp.1, hrT]
        have hL : ‖L.op r p.2 x‖ ≤ MW * (MW * MB * T) ^ k / (k.factorial : ℝ) * ‖x‖ :=
          ((L.op r p.2).le_opNorm x).trans <| mul_le_mul_of_nonneg_right
            ((L.norm_le r p.2 hp.1 hr.1.le hrT).trans (by gcongr)) (norm_nonneg x)
        exact (((W p.1 r).le_opNorm _).trans <| mul_le_mul (hW_bd p.1 r hr0 hr.2 hp.2.2)
          (((B₀ r).le_opNorm _).trans (mul_le_mul (hB_bd r ⟨hr0, hrT⟩) hL (norm_nonneg _) hMB))
          (norm_nonneg _) hMW).trans_eq (by simp only [Bconst]; ring)
      · simp only [F, indicator_of_notMem hr, norm_zero]; positivity
    have hbound_int : Integrable (fun _ : ℝ ↦ Bconst) μ := by
      have : IsFiniteMeasure μ := ⟨by simp [μ]⟩; exact integrable_const Bconst
    have hF_lim : ∀ᵐ r ∂μ, Tendsto (fun p ↦ F p r) (𝓝[evolutionSimplex T] p₀) (𝓝 (F p₀ r)) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, ae_ne_two_restrict p₀.2 p₀.1] with
        r hr ⟨hne_s, hne_t⟩
      rcases lt_or_gt_of_ne hne_s with hlt_s | hgt_s
      · rw [show F p₀ r = 0 from indicator_of_notMem (fun (h : r ∈ Ioc p₀.2 p₀.1) ↦
            not_lt.mpr hlt_s.le h.1) _]
        exact tendsto_const_nhds.congr' (Filter.Eventually.mono
          (tendsto_nhdsWithin_of_tendsto_nhds continuous_snd.continuousAt (Ioi_mem_nhds hlt_s))
          fun p hp ↦ (indicator_of_notMem
            (fun (h : r ∈ Ioc p.2 p.1) ↦ not_lt.mpr hp.le h.1) _).symm)
      · rcases lt_or_gt_of_ne hne_t with hlt_t | hgt_t
        · have hev_s : ∀ᶠ p : ℝ × ℝ in 𝓝[evolutionSimplex T] p₀, p.2 < r :=
            tendsto_nhdsWithin_of_tendsto_nhds continuous_snd.continuousAt (Iio_mem_nhds hgt_s)
          have hev_t : ∀ᶠ p : ℝ × ℝ in 𝓝[evolutionSimplex T] p₀, r < p.1 :=
            tendsto_nhdsWithin_of_tendsto_nhds continuous_fst.continuousAt (Ioi_mem_nhds hlt_t)
          rw [show F p₀ r = W p₀.1 r (B₀ r (L.op r p₀.2 x)) from
            indicator_of_mem (show r ∈ Ioc p₀.2 p₀.1 from ⟨hgt_s, hlt_t.le⟩) _]
          have hL_tend : Tendsto (fun p : ℝ × ℝ ↦ L.op r p.2 x)
              (𝓝[evolutionSimplex T] p₀) (𝓝 (L.op r p₀.2 x)) :=
            ((L.strong_cont x).continuousWithinAt (x := (r, p₀.2))
              ⟨hp₀.1, hgt_s.le, hr.2⟩).tendsto.comp <|
              tendsto_nhdsWithin_iff.mpr ⟨(tendsto_const_nhds (x := r)).prodMk_nhds
                (tendsto_nhdsWithin_of_tendsto_nhds continuous_snd.continuousAt), by
                filter_upwards [self_mem_nhdsWithin, hev_s] with p hp hps
                exact ⟨hp.1, hps.le, hr.2⟩⟩
          refine (tendsto_op_apply_of_mem_simplex hW_bd hW_cont ⟨hr.1, hlt_t.le, hp₀.2.2⟩
            (by filter_upwards [self_mem_nhdsWithin, hev_t] with p hp hpt
                exact ⟨hr.1, hpt.le, hp.2.2⟩)
            (tendsto_nhdsWithin_of_tendsto_nhds continuous_fst.continuousAt)
            tendsto_const_nhds (((B₀ r).continuous.tendsto _).comp hL_tend)).congr' ?_
          filter_upwards [hev_s, hev_t] with p hps hpt
          simp only [F, indicator_of_mem (show r ∈ Ioc p.2 p.1 from ⟨hps, hpt.le⟩)]; rfl
        · rw [show F p₀ r = 0 from indicator_of_notMem (fun (h : r ∈ Ioc p₀.2 p₀.1) ↦
              not_lt.mpr h.2 hgt_t) _]
          exact tendsto_const_nhds.congr' (Filter.Eventually.mono
            (tendsto_nhdsWithin_of_tendsto_nhds continuous_fst.continuousAt (Iio_mem_nhds hgt_t))
            fun p hp ↦ (indicator_of_notMem
              (fun (h : r ∈ Ioc p.2 p.1) ↦ not_lt.mpr h.2 hp) _).symm)
    rw [ContinuousWithinAt, hF_int_eq p₀ hp₀]
    exact (tendsto_integral_filter_of_dominated_convergence (fun _ ↦ Bconst)
      hF_meas hF_bound hbound_int hF_lim).congr'
      (Filter.Eventually.mono self_mem_nhdsWithin fun p hp ↦ (hF_int_eq p hp).symm)

private lemma volterraNext_apply (hT : 0 ≤ T) {k : ℕ}
    (L : VolterraLayer T MW MB k E) {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (x : E) :
    (volterraNext hMW hMB hW_bd hW_cont hB_bd hB_int hT L).op t s x =
      ∫ r in Ioc s t, W t r (B₀ r (L.op r s x)) := by
  have hmem : (t, s) ∈ evolutionSimplex T := ⟨hs, hst, ht⟩
  simp only [volterraNext, hmem, ↓reduceDIte, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk]

end VolterraIter

/-- Existence of the Picard–Neumann Volterra operator series on `evolutionSimplex T`: given a
uniformly bounded jointly strongly continuous evolution kernel `W` and a uniformly bounded
strongly Bochner-integrable perturbation family `B₀`, there exists an operator family `V` with
exponential norm bound `‖V t s‖ ≤ MW * exp (MW * MB * (t - s))`, joint strong continuity on
`evolutionSimplex T`, and solving the exact Volterra integral equation
`V t s x = W t s x + ∫ r in Ioc s t, W t r (B₀ r (V r s x))`. -/
theorem exists_volterraSeries [CompleteSpace E] {T MW MB : ℝ}
    (hT : 0 ≤ T) (hMW : 0 ≤ MW) (hMB : 0 ≤ MB)
    {W : ℝ → ℝ → E →L[ℝ] E} {B₀ : ℝ → E →L[ℝ] E}
    (hW_bd : ∀ t s : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ‖W t s‖ ≤ MW)
    (hW_cont : ∀ x : E, ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2 x) (evolutionSimplex T))
    (hB_bd : ∀ r ∈ Icc (0 : ℝ) T, ‖B₀ r‖ ≤ MB)
    (hB_int : ∀ x : E, IntegrableOn (fun r ↦ B₀ r x) (Icc (0 : ℝ) T) volume) :
    ∃ V : ℝ → ℝ → E →L[ℝ] E,
      (∀ t s : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ‖V t s‖ ≤ MW * Real.exp (MW * MB * (t - s))) ∧
      (∀ x : E, ContinuousOn (fun p : ℝ × ℝ ↦ V p.1 p.2 x) (evolutionSimplex T)) ∧
      (∀ t s : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ x : E,
        IntegrableOn (fun r ↦ W t r (B₀ r (V r s x))) (Ioc s t) volume ∧
        V t s x = W t s x + ∫ r in Ioc s t, W t r (B₀ r (V r s x))) := by
  let base : VolterraLayer T MW MB 0 E :=
    ⟨W, fun t s hs hst ht ↦ by simpa using hW_bd t s hs hst ht, hW_cont⟩
  let layer : ∀ k : ℕ, VolterraLayer T MW MB k E :=
    Nat.rec base fun _ L ↦ volterraNext hMW hMB hW_bd hW_cont hB_bd hB_int hT L
  let V : ℝ → ℝ → E →L[ℝ] E := fun t s ↦ ∑' k : ℕ, (layer k).op t s
  have hsum_exp : ∀ c : ℝ, HasSum (fun k : ℕ ↦ MW * (MW * MB * c) ^ k / (k.factorial : ℝ))
      (MW * Real.exp (MW * MB * c)) := fun c ↦ by
    have h0 : HasSum (fun k : ℕ ↦ (MW * MB * c) ^ k / (k.factorial : ℝ))
        (Real.exp (MW * MB * c)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (MW * MB * c)
    simpa only [mul_div_assoc] using h0.mul_left MW
  have hsummable_norm : ∀ t s : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      Summable (fun k : ℕ ↦ ‖(layer k).op t s‖) := fun t s hs hst ht ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ (layer k).norm_le t s hs hst ht) (hsum_exp (t - s)).summable
  have hsummable_op : ∀ t s : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      Summable (fun k : ℕ ↦ (layer k).op t s) := fun t s hs hst ht ↦
    Summable.of_norm (hsummable_norm t s hs hst ht)
  have hV_apply : ∀ t s : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ x : E,
      V t s x = ∑' k : ℕ, (layer k).op t s x := fun t s hs hst ht x ↦
    (ContinuousLinearMap.apply ℝ E x).map_tsum (hsummable_op t s hs hst ht)
  have hV_norm : ∀ t s : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      ‖V t s‖ ≤ MW * Real.exp (MW * MB * (t - s)) := fun t s hs hst ht ↦
    (norm_tsum_le_tsum_norm (hsummable_norm t s hs hst ht)).trans <|
      (Summable.tsum_le_tsum (fun k ↦ (layer k).norm_le t s hs hst ht)
        (hsummable_norm t s hs hst ht) (hsum_exp (t - s)).summable).trans_eq
        (hsum_exp (t - s)).tsum_eq
  have hV_cont : ∀ x : E, ContinuousOn (fun p : ℝ × ℝ ↦ V p.1 p.2 x) (evolutionSimplex T) :=
    fun x ↦ (continuousOn_tsum (fun k ↦ (layer k).strong_cont x)
      ((hsum_exp T).summable.mul_right ‖x‖) fun k p hp ↦ by
        have hts : p.1 - p.2 ≤ T := by linarith [hp.1, hp.2.2]
        have hts0 : 0 ≤ p.1 - p.2 := sub_nonneg.mpr hp.2.1
        exact (((layer k).op p.1 p.2).le_opNorm x).trans <| mul_le_mul_of_nonneg_right
          (((layer k).norm_le p.1 p.2 hp.1 hp.2.1 hp.2.2).trans (by gcongr)) (norm_nonneg x)).congr
      fun p hp ↦ hV_apply p.1 p.2 hp.1 hp.2.1 hp.2.2 x
  refine ⟨V, hV_norm, hV_cont, fun t s hs hst ht x ↦ ⟨?_, ?_⟩⟩
  · exact integrableOn_evolution_perturb_apply hMW hW_bd hW_cont hB_bd hB_int hs ht <|
      (((hV_cont x).comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ (hr : _ ∈ Icc s t) ↦ ⟨hs, hr.1, hr.2.trans ht⟩).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
  · have hsummable_x : Summable (fun k : ℕ ↦ (layer k).op t s x) :=
      (ContinuousLinearMap.apply ℝ E x).summable (hsummable_op t s hs hst ht)
    rw [hV_apply t s hs hst ht x, hsummable_x.tsum_eq_zero_add]
    change W t s x + ∑' k : ℕ, (layer (k + 1)).op t s x = _
    congr 1
    have hlayer_succ : ∀ k : ℕ, (layer (k + 1)).op t s x =
        ∫ r in Ioc s t, W t r (B₀ r ((layer k).op r s x)) := fun k ↦
      volterraNext_apply hMW hMB hW_bd hW_cont hB_bd hB_int hT (layer k) hs hst ht x
    simp_rw [hlayer_succ]
    have hIk_all := fun k ↦
      volterraLayer_integrableOn hMW hW_bd hW_cont hB_bd hB_int (layer k) hs ht x
    have hsum_int_norm : Summable (fun k : ℕ ↦
        ∫ r in Ioc s t, ‖W t r (B₀ r ((layer k).op r s x))‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun k ↦ volterraLayer_integral_norm_le hMW hMB hW_bd hW_cont hB_bd hB_int (layer k)
          hs hst ht x)
        (((hsum_exp (t - s)).summable.mul_right ‖x‖).comp_injective Nat.succ_injective)
    rw [integral_tsum_of_summable_integral_norm hIk_all hsum_int_norm]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    have hrT : r ≤ T := hr.2.trans ht
    rw [hV_apply r s hs hr.1.le hrT x]
    exact (((W t r).comp (B₀ r)).map_tsum
      ((ContinuousLinearMap.apply ℝ E x).summable (hsummable_op r s hs hr.1.le hrT))).symm

end VolterraSeries

/-! ### 3. Uniform L¹ Strong-Convergence Lemma -/

section UniformL1Convergence

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma abs_min_sub_le {t r u : ℝ} (hrt : r ≤ t) : |min t u - r| ≤ |u - r| := by
  by_cases h : u ≤ t
  · rw [min_eq_right h]
  · push Not at h
    rw [min_eq_left h.le, abs_of_nonneg (sub_nonneg.mpr hrt),
      abs_of_nonneg (sub_nonneg.mpr (hrt.trans h.le))]
    linarith

/-- Uniform `L¹` strong-convergence lemma for operator families evaluated along shifted time
grids: if `U n` converges strongly to `W` uniformly on `evolutionSimplex T` with uniform norm
bound `M`, `W` is jointly strongly continuous, and `ρ n r` approximates `r` with error
`O(T / (n + 1))`, then `∫ r in Ioc s t, ‖U n t (min t (ρ n r)) (y r) - W t r (y r)‖ → 0`
uniformly in `t ∈ [s, T]` for any `y ∈ L¹([s, T]; E)`. -/
theorem tendsto_integral_norm_op_sub_uniform {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M)
    {U : ℕ → ℝ → ℝ → E →L[ℝ] E} {W : ℝ → ℝ → E →L[ℝ] E}
    (hU_bd : ∀ n t s, 0 ≤ s → s ≤ t → t ≤ T → ‖U n t s‖ ≤ M)
    (hW_bd : ∀ t s, 0 ≤ s → s ≤ t → t ≤ T → ‖W t s‖ ≤ M)
    (hW_cont : ∀ x : E, ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2 x) (evolutionSimplex T))
    (hconv : ∀ x : E, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      ∀ t s, 0 ≤ s → s ≤ t → t ≤ T → ‖U n t s x - W t s x‖ ≤ ε)
    {ρ : ℕ → ℝ → ℝ}
    (hρ_ge : ∀ n r, 0 ≤ r → r ≤ T → 0 ≤ ρ n r)
    (hρ_dist : ∀ n r, 0 ≤ r → r ≤ T → |ρ n r - r| ≤ T / ((n : ℝ) + 1))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) {y : ℝ → E} (hy : IntegrableOn y (Icc s T) volume)
    (hmeas : ∀ n, ∀ t ∈ Icc s T,
      AEStronglyMeasurable (fun r ↦ U n t (min t (ρ n r)) (y r)) (volume.restrict (Ioc s t))) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc s T,
      ∫ r in Ioc s t, ‖U n t (min t (ρ n r)) (y r) - W t r (y r)‖ ≤ ε := by
  classical
  intro ε hε
  let M' : ℝ := M + 1
  have hM'pos : 0 < M' := by linarith
  have hMM' : M ≤ M' := by linarith
  have hδ1 : 0 < ε / (6 * M') := by positivity
  have hεT : 0 < ε / (3 * T) := by positivity
  obtain ⟨φ, hφ_dist, hφ_memLp⟩ :=
    (memLp_one_iff_integrable.mpr hy).exists_simpleFunc_eLpNorm_sub_lt
      ENNReal.one_ne_top (ENNReal.ofReal_pos.mpr hδ1).ne'
  have hdiff_int : IntegrableOn (y - ⇑φ) (Icc s T) volume :=
    hy.sub (memLp_one_iff_integrable.mp hφ_memLp)
  have hφ_L1 : ∫ r in Icc s T, ‖y r - φ r‖ ≤ ε / (6 * M') := by
    rw [eLpNorm_one_eq_lintegral_eNorm hdiff_int.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hdiff_int,
      ENNReal.ofReal_lt_ofReal_iff hδ1] at hφ_dist
    exact hφ_dist.le
  let N1fun : E → ℕ := fun v ↦ Classical.choose (hconv v (ε / (3 * T)) hεT)
  have hN1_spec := fun v ↦ Classical.choose_spec (hconv v (ε / (3 * T)) hεT)
  have hN2_each : ∀ v : E, ∃ N : ℕ, ∀ n ≥ N, ∀ p q, p ∈ evolutionSimplex T →
      q ∈ evolutionSimplex T → dist p q ≤ T / ((n : ℝ) + 1) →
        ‖W p.1 p.2 v - W q.1 q.2 v‖ ≤ ε / (3 * T) := fun v ↦ by
    obtain ⟨δ, hδpos, hδ⟩ := (Metric.uniformContinuousOn_iff.mp <|
      (isCompact_evolutionSimplex T).uniformContinuousOn_of_continuous (hW_cont v))
      (ε / (3 * T)) hεT
    obtain ⟨N, hN⟩ := exists_nat_gt (T / δ)
    refine ⟨N, fun n hn p q hp hq hdist ↦ ?_⟩
    have hTn : T / ((n : ℝ) + 1) < δ := (div_lt_iff₀ (by positivity)).mpr <| by
      linarith [(div_lt_iff₀ hδpos).mp (show T / δ < (n : ℝ) + 1 by
        linarith [show (N : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hn])]
    have hlt := hδ p hp q hq (hdist.trans_lt hTn)
    rw [dist_eq_norm] at hlt; exact hlt.le
  let N2fun : E → ℕ := fun v ↦ Classical.choose (hN2_each v)
  have hN2_spec := fun v ↦ Classical.choose_spec (hN2_each v)
  refine ⟨max (φ.range.sup N1fun) (φ.range.sup N2fun), fun n hn t ht ↦ ?_⟩
  have hsub_st : Ioc s t ⊆ Icc s T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have hpw : ∀ r ∈ Ioc s t, ‖U n t (min t (ρ n r)) (y r) - W t r (y r)‖ ≤
      2 * M' * ‖y r - φ r‖ + 2 * (ε / (3 * T)) := fun r hr ↦ by
    have hr0 : 0 ≤ r := hs.1.trans hr.1.le
    have hrT : r ≤ T := hr.2.trans ht.2
    set u := min t (ρ n r)
    have hu0 : 0 ≤ u := le_min (hs.1.trans ht.1) (hρ_ge n r hr0 hrT)
    have hut : u ≤ t := min_le_left t (ρ n r)
    have hdist_pq : dist (t, u) (t, r) ≤ T / ((n : ℝ) + 1) := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
      exact (abs_min_sub_le hr.2).trans (hρ_dist n r hr0 hrT)
    have hφ_mem : φ r ∈ φ.range := SimpleFunc.mem_range_self φ r
    have h1 := ((U n t u).le_opNorm (y r - φ r)).trans
      (mul_le_mul_of_nonneg_right ((hU_bd n t u hu0 hut ht.2).trans hMM') (norm_nonneg _))
    have h2 := hN1_spec (φ r) n ((Finset.le_sup (f := N1fun) hφ_mem).trans
      ((le_max_left _ _).trans hn)) t u hu0 hut ht.2
    have h3 := hN2_spec (φ r) n ((Finset.le_sup (f := N2fun) hφ_mem).trans
      ((le_max_right _ _).trans hn)) (t, u) (t, r) ⟨hu0, hut, ht.2⟩ ⟨hr0, hr.2, ht.2⟩ hdist_pq
    have h4 : ‖W t r (φ r - y r)‖ ≤ M' * ‖y r - φ r‖ := by
      rw [norm_sub_rev (y r)]
      exact ((W t r).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right ((hW_bd t r hr0 hr.2 ht.2).trans hMM') (norm_nonneg _))
    rw [show U n t u (y r) - W t r (y r) = (U n t u (y r - φ r) + (U n t u (φ r) - W t u (φ r))) +
      ((W t u (φ r) - W t r (φ r)) + W t r (φ r - y r)) by simp only [map_sub]; abel]
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))).trans
      (by linarith)
  have hLHS_int : IntegrableOn (fun r ↦ ‖U n t (min t (ρ n r)) (y r) - W t r (y r)‖)
      (Ioc s t) volume := by
    refine (((hy.mono_set hsub_st).norm).const_mul (2 * M)).mono' ((hmeas n t ht).sub
      (aestronglyMeasurable_evolution_right_apply hW_cont hs.1 ht.2
        (hy.mono_set hsub_st).aestronglyMeasurable)).norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr0 : 0 ≤ r := hs.1.trans hr.1.le
    have hu0 : 0 ≤ min t (ρ n r) := le_min (hs.1.trans ht.1) (hρ_ge n r hr0 (hr.2.trans ht.2))
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact ((norm_sub_le _ _).trans <| add_le_add
      (((U n t _).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hU_bd n t _ hu0 (min_le_left _ _) ht.2) (norm_nonneg _)))
      (((W t r).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hW_bd t r hr0 hr.2 ht.2) (norm_nonneg _)))).trans_eq (by ring)
  have hdiff_st : IntegrableOn (fun r ↦ ‖y r - φ r‖) (Ioc s t) volume :=
    (hdiff_int.mono_set hsub_st).norm
  have hmono := setIntegral_mono_on hLHS_int (show IntegrableOn
    (fun r ↦ 2 * M' * ‖y r - φ r‖ + 2 * (ε / (3 * T))) (Ioc s t) volume from
    (hdiff_st.const_mul (2 * M')).add (integrableOn_const (by simp))) measurableSet_Ioc hpw
  rw [integral_add (hdiff_st.const_mul (2 * M')) (integrableOn_const (by simp)),
    integral_const_mul, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ht.1] at hmono
  have hterm1 : 2 * M' * ∫ r in Ioc s t, ‖y r - φ r‖ ≤ ε / 3 :=
    (mul_le_mul_of_nonneg_left ((setIntegral_mono_set hdiff_int.norm
      (ae_of_all _ fun _ ↦ norm_nonneg _) (Eventually.of_forall hsub_st)).trans hφ_L1)
      (by positivity)).trans_eq (by field_simp [hM'pos.ne']; ring)
  have hterm2 : (t - s) * (2 * (ε / (3 * T))) ≤ 2 * ε / 3 :=
    (mul_le_mul_of_nonneg_right (show t - s ≤ T by linarith [hs.1, ht.2]) (by positivity)).trans_eq
      (by field_simp [hT.ne'])
  linarith

end UniformL1Convergence

end PaperLib.LinearEvolution
