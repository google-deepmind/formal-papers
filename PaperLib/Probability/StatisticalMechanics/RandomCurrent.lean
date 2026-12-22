module

public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.MeasureTheory.Measure.Sum

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Finset.SymmDiff

/-!
# Random Current Representation and Switching Lemma for the Ising Model

Random current configurations on finite weighted multigraphs `(V, E, ends, J)`, degree and
source-set arithmetic modulo $2$, current weights and partition functions, discrete random current
measures, open subgraphs and even component intersection events, the spin-to-current expansion of
Ising correlations, the random-current switching lemma, edge-split factorization, parallel-edge
merging, parity sums, $+2$ insertion tolerance, edge-subdivision decimation, and `Fin 2` witnesses.

## Main declarations
- `ProbabilityTheory.edgeIncidence`, `ProbabilityTheory.currentDegree`,
  `ProbabilityTheory.currentSources`, `ProbabilityTheory.currentWeight`,
  `ProbabilityTheory.currentPartition`, `ProbabilityTheory.currentMeasure`,
  `ProbabilityTheory.currentOpenGraph`, `ProbabilityTheory.doubleCurrentOpenGraph`,
  `ProbabilityTheory.IsEvenComponentIntersect`.
- `ProbabilityTheory.multigraphBoltzmannWeight`, `ProbabilityTheory.multigraphIsingExpect`,
  `ProbabilityTheory.sum_isingSpinProd_mul_multigraphBoltzmannWeight`,
  `ProbabilityTheory.multigraphIsingExpect_isingSpinProd_eq_div`.
- `ProbabilityTheory.switching_lemma`,
  `ProbabilityTheory.currentPartition_mul_eq_mul_doubleCurrent`.
- `ProbabilityTheory.currentPartition_sum_split`,
  `ProbabilityTheory.currentWeight_parallel_merge`,
  `ProbabilityTheory.currentPartition_parallel_merge`,
  `ProbabilityTheory.tsum_even_pow_div_factorial_eq_cosh`,
  `ProbabilityTheory.tsum_odd_pow_div_factorial_eq_sinh`,
  `ProbabilityTheory.currentPartition_zero_edge_le_div_cosh`,
  `ProbabilityTheory.currentPartition_subdivide_edge`.

## References

* Yacine Aoun, *Short proof of the sharpness of the phase transition for the random-cluster
  model with $q=2$*, arXiv:2012.03276 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

open Finset MeasureTheory SimpleGraph
open scoped ENNReal Nat

/-! ### Helper lemmas for infinite products and equivalences -/

section Helpers

private lemma norm_ite_zero_le (p : Prop) [Decidable p] (x : ℝ) : ‖if p then x else 0‖ ≤ ‖x‖ := by
  split_ifs; exacts [le_rfl, by rw [norm_zero]; exact norm_nonneg x]

private lemma ite_eq_zero_of_not {p : Prop} [Decidable p] {a : ℝ} (h : ¬ p) :
    (if p then a else 0) = 0 := by simp [h]

private lemma tsum_eq_zero_of_forall {ι : Type*} {f : ι → ℝ} (h : ∀ i, f i = 0) :
    ∑' i, f i = 0 := by simp [h]

private lemma summable_pow_div_factorial_norm (x : ℝ) :
    Summable fun k : ℕ ↦ ‖x ^ k / (k ! : ℝ)‖ :=
  (NormedSpace.expSeries_div_hasSum_exp |x|).summable.congr fun k ↦ by
    have hnn : (0 : ℝ) ≤ (k ! : ℝ) := Nat.cast_nonneg _
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg hnn]

private lemma hasSum_pow_div_factorial (x : ℝ) :
    HasSum (fun k : ℕ ↦ x ^ k / (k ! : ℝ)) (Real.exp x) := by
  simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x

private def finSuccEquiv (d : ℕ) : (Fin (d + 1) → ℕ) ≃ ℕ × (Fin d → ℕ) :=
  ⟨fun n ↦ (n 0, fun i ↦ n i.succ), fun p ↦ Fin.cons p.1 p.2,
   fun _ ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i, fun ⟨_, _⟩ ↦ Prod.ext rfl rfl⟩

private lemma summable_fin_prod_norm :
    ∀ {d : ℕ} (f : Fin d → ℕ → ℝ), (∀ i, Summable fun k : ℕ ↦ ‖f i k‖) →
      Summable fun n : Fin d → ℕ ↦ ‖∏ i : Fin d, f i (n i)‖
  | 0, _, _ => (hasSum_fintype _).summable
  | d + 1, f, hf =>
    ((finSuccEquiv d).summable_iff.mpr (summable_mul_of_summable_norm
      ((hf 0).congr fun _ ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm)
      ((summable_fin_prod_norm (fun i ↦ f i.succ) (fun i ↦ hf i.succ)).congr fun _ ↦
        (Real.norm_of_nonneg (norm_nonneg _)).symm))).congr fun n ↦ by
      change ‖f 0 (n 0)‖ * ‖∏ i : Fin d, f i.succ (n i.succ)‖ = _
      rw [← norm_mul, Fin.prod_univ_succ]

private lemma tsum_fin_prod :
    ∀ {d : ℕ} (f : Fin d → ℕ → ℝ), (∀ i, Summable fun k : ℕ ↦ ‖f i k‖) →
      ∑' n : Fin d → ℕ, ∏ i : Fin d, f i (n i) = ∏ i : Fin d, ∑' k : ℕ, f i k
  | 0, _, _ => by rw [tsum_fintype]; simp
  | d + 1, f, hf => by
    rw [show (fun n : Fin (d + 1) → ℕ ↦ ∏ i : Fin (d + 1), f i (n i)) =
        fun n ↦ (fun p : ℕ × (Fin d → ℕ) ↦ f 0 p.1 * ∏ i : Fin d, f i.succ (p.2 i))
          (finSuccEquiv d n) from funext fun _ ↦ Fin.prod_univ_succ _,
      (finSuccEquiv d).tsum_eq (fun p ↦ f 0 p.1 * ∏ i : Fin d, f i.succ (p.2 i)),
      ← tsum_mul_tsum_of_summable_norm (hf 0)
        (summable_fin_prod_norm (fun i ↦ f i.succ) (fun i ↦ hf i.succ)),
      tsum_fin_prod (fun i ↦ f i.succ) (fun i ↦ hf i.succ), Fin.prod_univ_succ]

private lemma summable_pi_prod_norm {ι : Type*} [Fintype ι] (f : ι → ℕ → ℝ)
    (hf : ∀ i, Summable fun k : ℕ ↦ ‖f i k‖) :
    Summable fun n : ι → ℕ ↦ ‖∏ i : ι, f i (n i)‖ := by
  classical
  obtain ⟨e⟩ := Fintype.truncEquivFin ι
  exact ((Equiv.arrowCongr e (Equiv.refl ℕ)).summable_iff.mpr
    (summable_fin_prod_norm (fun i ↦ f (e.symm i)) (fun i ↦ hf (e.symm i)))).congr fun n ↦ by
      change ‖∏ i : Fin (Fintype.card ι), f (e.symm i) (n (e.symm i))‖ = _
      rw [e.symm.prod_comp (fun i ↦ f i (n i))]

private lemma tsum_pi_prod {ι : Type*} [Fintype ι] (f : ι → ℕ → ℝ)
    (hf : ∀ i, Summable fun k : ℕ ↦ ‖f i k‖) :
    ∑' n : ι → ℕ, ∏ i : ι, f i (n i) = ∏ i : ι, ∑' k : ℕ, f i k := by
  classical
  obtain ⟨e⟩ := Fintype.truncEquivFin ι
  let eA : (ι → ℕ) ≃ (Fin (Fintype.card ι) → ℕ) := Equiv.arrowCongr e (Equiv.refl ℕ)
  have h1 : (∑' n : ι → ℕ, ∏ i : ι, f i (n i)) =
      ∑' n : ι → ℕ, (fun m : Fin (Fintype.card ι) → ℕ ↦ ∏ i, f (e.symm i) (m i)) (eA n) :=
    tsum_congr fun n ↦ (e.symm.prod_comp (fun i ↦ f i (n i))).symm
  rw [h1, eA.tsum_eq (fun m : Fin (Fintype.card ι) → ℕ ↦ ∏ i, f (e.symm i) (m i)),
    tsum_fin_prod _ (fun i ↦ hf (e.symm i))]
  exact e.symm.prod_comp (fun i ↦ ∑' k : ℕ, f i k)

private def prodCurrentEquivSigma {E : Type*} :
    ((E → ℕ) × (E → ℕ)) ≃ Σ m : E → ℕ, (e : E) → Fin (m e + 1) :=
  ⟨fun p ↦ ⟨p.1 + p.2, fun e ↦ ⟨p.1 e, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩,
   fun q ↦ (fun e ↦ (q.2 e).val, fun e ↦ q.1 e - (q.2 e).val),
   fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ by simp),
   fun ⟨m, n₁⟩ ↦ by
     have hm : (fun e ↦ (n₁ e).val) + (fun e ↦ m e - (n₁ e).val) = m :=
       funext fun e ↦ Nat.add_sub_of_le (Nat.lt_succ_iff.mp (n₁ e).isLt)
     have hpi : ∀ {m₁ m₂ : E → ℕ} {f₁ : (e : E) → Fin (m₁ e + 1)} {f₂ : (e : E) → Fin (m₂ e + 1)},
         m₁ = m₂ → (∀ e, (f₁ e).val = (f₂ e).val) →
         (⟨m₁, f₁⟩ : Σ m : E → ℕ, (e : E) → Fin (m e + 1)) = ⟨m₂, f₂⟩ := by
       rintro m₁ _ f₁ f₂ rfl hf; congr 1; funext e; exact Fin.ext (hf e)
     exact hpi hm fun _ ↦ rfl⟩

end Helpers

/-! ### Edge incidence, current degrees, and source sets -/

section IncidenceAndSources

variable {V E : Type*}

/-- Vertex-edge incidence multiplicity $\mathrm{inc}(x, \{u, v\}) = \mathbf{1}_{u = x} +
\mathbf{1}_{v = x} \in \{0, 1, 2\}$, assigning $2$ to a self-loop at $x$. -/
def edgeIncidence [DecidableEq V] (x : V) (e : Sym2 V) : ℕ :=
  Sym2.lift ⟨fun u v ↦ (if u = x then 1 else 0) + (if v = x then 1 else 0),
    fun _ _ ↦ add_comm _ _⟩ e

/-- Definitional unfolding of `edgeIncidence`. -/
theorem edgeIncidence_def [DecidableEq V] (x : V) (e : Sym2 V) :
    edgeIncidence x e = Sym2.lift ⟨fun u v ↦ (if u = x then 1 else 0) + (if v = x then 1 else 0),
      fun _ _ ↦ add_comm _ _⟩ e := rfl

/-- Incidence multiplicity on an unordered pair `s(u, v)`. -/
@[simp, grind =] theorem edgeIncidence_mk [DecidableEq V] (x u v : V) :
    edgeIncidence x s(u, v) = (if u = x then 1 else 0) + (if v = x then 1 else 0) := rfl

/-- On a self-loop `s(u, u)`, incidence at $x$ is $2$ if $u = x$ and $0$ otherwise. -/
theorem edgeIncidence_diag [DecidableEq V] (x u : V) :
    edgeIncidence x s(u, u) = if u = x then 2 else 0 := by by_cases h : u = x <;> simp [h]

/-- Every edge has total incidence $2$ summed over all vertices of a finite vertex set `V`. -/
theorem sum_edgeIncidence_eq_two [Fintype V] [DecidableEq V] (e : Sym2 V) :
    ∑ x : V, edgeIncidence x e = 2 :=
  Sym2.ind (fun _ _ ↦ by simp [edgeIncidence_mk, Finset.sum_add_distrib]) e

/-- Current degree $\deg_n(x) = \sum_{e \in E} n(e)\,\mathrm{inc}(x, \mathrm{ends}(e))$. -/
def currentDegree [Fintype E] [DecidableEq V] (ends : E → Sym2 V) (n : E → ℕ) (x : V) : ℕ :=
  ∑ e : E, n e * edgeIncidence x (ends e)

/-- Definitional unfolding of `currentDegree`. -/
theorem currentDegree_def [Fintype E] [DecidableEq V] (ends : E → Sym2 V) (n : E → ℕ) (x : V) :
    currentDegree ends n x = ∑ e : E, n e * edgeIncidence x (ends e) := rfl

/-- The zero current has degree $0$ at every vertex. -/
@[simp, grind =] theorem currentDegree_zero [Fintype E] [DecidableEq V] (ends : E → Sym2 V)
    (x : V) : currentDegree ends 0 x = 0 := by simp [currentDegree_def]

/-- Current degree is additive in the current configuration. -/
@[simp, grind =] theorem currentDegree_add [Fintype E] [DecidableEq V] (ends : E → Sym2 V)
    (n m : E → ℕ) (x : V) :
    currentDegree ends (n + m) x = currentDegree ends n x + currentDegree ends m x := by
  simp [currentDegree_def, add_mul, Finset.sum_add_distrib]

/-- Source set $\partial n = \{x \in V \mid \deg_n(x) \text{ is odd}\}$ of a current $n$. -/
def currentSources [Fintype V] [Fintype E] [DecidableEq V] (ends : E → Sym2 V) (n : E → ℕ) :
    Finset V := Finset.univ.filter fun x ↦ Odd (currentDegree ends n x)

/-- Definitional unfolding of `currentSources`. -/
theorem currentSources_def [Fintype V] [Fintype E] [DecidableEq V] (ends : E → Sym2 V)
    (n : E → ℕ) :
    currentSources ends n = Finset.univ.filter fun x ↦ Odd (currentDegree ends n x) := rfl

/-- Membership in `currentSources ends n` is equivalent to oddness of `currentDegree ends n`. -/
@[simp, grind =] theorem mem_currentSources_iff [Fintype V] [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) (n : E → ℕ) (x : V) :
    x ∈ currentSources ends n ↔ Odd (currentDegree ends n x) := by simp [currentSources_def]

/-- The zero current has empty source set. -/
@[simp, grind =] theorem currentSources_zero [Fintype V] [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) : currentSources ends 0 = ∅ := by ext x; simp

/-- Additivity of source sets modulo $2$: $\partial(n + m) = \partial n \mathbin{\Delta}
\partial m$. -/
theorem currentSources_add [Fintype V] [Fintype E] [DecidableEq V] (ends : E → Sym2 V)
    (n m : E → ℕ) :
    currentSources ends (n + m) = symmDiff (currentSources ends n) (currentSources ends m) := by
  ext x; simp only [mem_currentSources_iff, currentDegree_add, Finset.mem_symmDiff, Nat.odd_add,
    ← Nat.not_odd_iff_even]; tauto

private lemma sum_mod_two_eq_card_odd {α : Type*} (S : Finset α) (f : α → ℕ) :
    (∑ x ∈ S, f x) % 2 = (S.filter fun x ↦ Odd (f x)).card % 2 := by
  rw [Finset.sum_nat_mod, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_nat_mod]
  congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : Odd (f x)
  · simp [hx, Nat.odd_iff.mp hx]
  · simp [hx, Nat.even_iff.mp (Nat.not_odd_iff_even.mp hx)]

/-- **Handshaking lemma for currents**: every current has an even number of sources. -/
theorem even_card_currentSources [Fintype V] [Fintype E] [DecidableEq V] (ends : E → Sym2 V)
    (n : E → ℕ) : Even (currentSources ends n).card := by
  have hsum : ∑ x : V, currentDegree ends n x = 2 * ∑ e : E, n e := by
    simp_rw [currentDegree_def]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_edgeIncidence_eq_two, mul_comm _ 2, ← Finset.mul_sum]
  rw [Nat.even_iff, currentSources_def, ← sum_mod_two_eq_card_odd, ← Nat.even_iff]
  exact ⟨∑ e : E, n e, by linarith⟩

end IncidenceAndSources

/-! ### Current weights, partition functions, and discrete current measures -/

section WeightsPartitionsMeasures

variable {V E : Type*}

/-- Random-current weight $w_J(n) = \prod_{e \in E} \frac{J(e)^{n(e)}}{n(e)!}$. -/
noncomputable def currentWeight [Fintype E] (J : E → ℝ) (n : E → ℕ) : ℝ :=
  ∏ e : E, (J e) ^ (n e) / ((n e)! : ℝ)

/-- Definitional unfolding of `currentWeight`. -/
theorem currentWeight_def [Fintype E] (J : E → ℝ) (n : E → ℕ) :
    currentWeight J n = ∏ e : E, (J e) ^ (n e) / ((n e)! : ℝ) := rfl

/-- When all edge couplings are nonnegative, `currentWeight J n ≥ 0`. -/
theorem currentWeight_nonneg [Fintype E] {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (n : E → ℕ) :
    0 ≤ currentWeight J n :=
  Finset.prod_nonneg fun e _ ↦ div_nonneg (pow_nonneg (hJ e) _) (Nat.cast_nonneg _)

/-- The zero current has weight $1$. -/
@[simp, grind =] theorem currentWeight_zero [Fintype E] (J : E → ℝ) : currentWeight J 0 = 1 := by
  simp [currentWeight_def]

/-- `currentWeight J` is absolutely summable over `E → ℕ` for arbitrary real couplings `J`. -/
theorem summable_currentWeight_norm [Fintype E] (J : E → ℝ) :
    Summable fun n : E → ℕ ↦ ‖currentWeight J n‖ :=
  summable_pi_prod_norm (fun e k ↦ (J e) ^ k / (k ! : ℝ))
    (fun e ↦ summable_pow_div_factorial_norm (J e))

/-- `currentWeight J` is summable over `E → ℕ` for arbitrary real couplings `J`. -/
theorem summable_currentWeight [Fintype E] (J : E → ℝ) : Summable (currentWeight J) :=
  (summable_currentWeight_norm J).of_norm

private lemma summable_currentWeight_prod_norm {E₁ E₂ : Type*} [Fintype E₁] [Fintype E₂]
    (J₁ : E₁ → ℝ) (J₂ : E₂ → ℝ) :
    Summable fun p : (E₁ → ℕ) × (E₂ → ℕ) ↦ ‖currentWeight J₁ p.1 * currentWeight J₂ p.2‖ :=
  (summable_mul_of_summable_norm
    ((summable_currentWeight_norm J₁).congr fun _ ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm)
    ((summable_currentWeight_norm J₂).congr fun _ ↦
      (Real.norm_of_nonneg (norm_nonneg _)).symm)).congr fun _ ↦ (norm_mul _ _).symm

private lemma summable_currentWeight_indicator [Fintype E] (J : E → ℝ) (P : (E → ℕ) → Prop)
    [DecidablePred P] : Summable fun n : E → ℕ ↦ if P n then currentWeight J n else 0 :=
  Summable.of_norm_bounded (summable_currentWeight_norm J) fun n ↦ norm_ite_zero_le (P n) _

/-- Total current weight equals $\prod_{e \in E} \exp(J(e))$. -/
theorem tsum_currentWeight_eq_prod_exp [Fintype E] (J : E → ℝ) :
    ∑' n : E → ℕ, currentWeight J n = ∏ e : E, Real.exp (J e) := by
  rw [show currentWeight J = fun n ↦ ∏ e : E, (J e) ^ (n e) / ((n e)! : ℝ) from rfl,
    tsum_pi_prod _ (fun e ↦ summable_pow_div_factorial_norm (J e))]
  exact Finset.prod_congr rfl fun e _ ↦ (hasSum_pow_div_factorial (J e)).tsum_eq

/-- Random-current partition function $Z_J^A = \sum_{\partial n = A} w_J(n)$ with source set
$A \subseteq V$. -/
noncomputable def currentPartition [Fintype V] [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) (J : E → ℝ) (A : Finset V) : ℝ :=
  ∑' n : E → ℕ, if currentSources ends n = A then currentWeight J n else 0

/-- Definitional unfolding of `currentPartition`. -/
theorem currentPartition_def [Fintype V] [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) (J : E → ℝ) (A : Finset V) :
    currentPartition ends J A =
      ∑' n : E → ℕ, if currentSources ends n = A then currentWeight J n else 0 := rfl

/-- Under ferromagnetic couplings $J \ge 0$, every current partition function is nonnegative. -/
theorem currentPartition_nonneg [Fintype V] [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (A : Finset V) :
    0 ≤ currentPartition ends J A :=
  tsum_nonneg fun n ↦ by split_ifs <;> [exact currentWeight_nonneg hJ n; exact le_rfl]

/-- Under ferromagnetic couplings $J \ge 0$, $Z_J^\emptyset \ge 1 > 0$. -/
theorem currentPartition_empty_pos [Fintype V] [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) : 0 < currentPartition ends J ∅ := by
  refine zero_lt_one.trans_le ?_; rw [currentPartition_def]
  simpa using Summable.le_tsum
    (summable_currentWeight_indicator J (fun n ↦ currentSources ends n = ∅)) 0 fun n _ ↦ by
      split_ifs <;> [exact currentWeight_nonneg hJ n; exact le_rfl]

/-- For any source set $A$ of odd cardinality, $Z_J^A = 0$. -/
theorem currentPartition_eq_zero_of_odd [Fintype V] [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) (J : E → ℝ) {A : Finset V} (hA : Odd A.card) :
    currentPartition ends J A = 0 := by
  rw [currentPartition_def]; refine tsum_eq_zero_of_forall fun n ↦ ?_
  have hne : currentSources ends n ≠ A := fun hEq ↦
    (Nat.not_even_iff_odd.mpr hA) (hEq ▸ even_card_currentSources ends n)
  simp [hne]

/-- Discrete random-current measure $\mathbf{P}_J^A$ on `E → ℕ` (with discrete product
σ-algebra `MeasurableSpace.pi`, which equals `⊤` for finite `E`). -/
noncomputable def currentMeasure [Fintype V] [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) (J : E → ℝ) (A : Finset V) : Measure (E → ℕ) :=
  Measure.sum fun n : E → ℕ ↦
    ENNReal.ofReal ((if currentSources ends n = A then currentWeight J n else 0) /
      currentPartition ends J A) • Measure.dirac n

/-- Definitional unfolding of `currentMeasure`. -/
theorem currentMeasure_def [Fintype V] [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) (J : E → ℝ) (A : Finset V) :
    currentMeasure ends J A = Measure.sum fun n : E → ℕ ↦
      ENNReal.ofReal ((if currentSources ends n = A then currentWeight J n else 0) /
        currentPartition ends J A) • Measure.dirac n := rfl

private lemma currentMeasure_apply_eq_tsum [Fintype V] [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) (J : E → ℝ) (A : Finset V) (s : Set (E → ℕ)) :
    currentMeasure ends J A s = ∑' n : E → ℕ, s.indicator (fun m ↦ ENNReal.ofReal
      ((if currentSources ends m = A then currentWeight J m else 0) /
        currentPartition ends J A)) n := by
  rw [currentMeasure_def, Measure.sum_apply_of_countable]; refine tsum_congr fun n ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' n MeasurableSet.of_discrete]
  by_cases hn : n ∈ s <;> simp [hn]

/-- When $J \ge 0$ and $Z_J^A > 0$, `currentMeasure ends J A` is a probability measure. -/
theorem isProbabilityMeasure_currentMeasure [Fintype V] [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) {A : Finset V}
    (hZ : 0 < currentPartition ends J A) : IsProbabilityMeasure (currentMeasure ends J A) := by
  refine ⟨?_⟩; rw [currentMeasure_apply_eq_tsum]; simp only [Set.indicator_univ]
  have hnn : ∀ n, 0 ≤ (if currentSources ends n = A then currentWeight J n else 0) /
      currentPartition ends J A := fun n ↦
    div_nonneg (by split_ifs <;> [exact currentWeight_nonneg hJ n; exact le_rfl]) hZ.le
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn ((summable_currentWeight_indicator J _).div_const _),
    tsum_div_const, ← currentPartition_def, div_self hZ.ne', ENNReal.ofReal_one]

/-- Real-valued probability of an event $s \subseteq (E \to \mathbb{N})$ under
`currentMeasure ends J A`. -/
theorem currentMeasure_real_apply [Fintype V] [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (A : Finset V) (s : Set (E → ℕ)) :
    (currentMeasure ends J A).real s = (∑' n : E → ℕ, s.indicator
      (fun m ↦ if currentSources ends m = A then currentWeight J m else 0) n) /
      currentPartition ends J A := by
  let g : (E → ℕ) → ℝ := fun m ↦ if currentSources ends m = A then currentWeight J m else 0
  rw [measureReal_def, currentMeasure_apply_eq_tsum]
  rcases le_or_gt (currentPartition ends J A) 0 with hZ | hZ
  · simp [le_antisymm hZ (currentPartition_nonneg ends hJ A)]
  · have hterm : ∀ n, s.indicator (fun m ↦ ENNReal.ofReal (g m / currentPartition ends J A)) n =
        ENNReal.ofReal (s.indicator g n / currentPartition ends J A) := fun n ↦ by
      by_cases hn : n ∈ s
      · rw [Set.indicator_of_mem hn, Set.indicator_of_mem hn]
      · rw [Set.indicator_of_notMem hn, Set.indicator_of_notMem hn, zero_div, ENNReal.ofReal_zero]
    have hnn : ∀ n, 0 ≤ s.indicator g n / currentPartition ends J A := fun n ↦
      div_nonneg (Set.indicator_nonneg (fun m _ ↦ by
        dsimp [g]; split_ifs <;> [exact currentWeight_nonneg hJ m; exact le_rfl]) n) hZ.le
    have hsumm : Summable fun n ↦ s.indicator g n :=
      Summable.of_norm_bounded (summable_currentWeight_norm J) fun n ↦
        (norm_indicator_le_norm_self g n).trans (norm_ite_zero_le _ _)
    change (∑' n, s.indicator (fun m ↦ ENNReal.ofReal (g m / currentPartition ends J A)) n).toReal =
      (∑' n, s.indicator g n) / currentPartition ends J A
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn (hsumm.div_const _),
      ENNReal.toReal_ofReal (tsum_nonneg hnn), tsum_div_const]

/-- Real-valued singleton mass under `currentMeasure ends J A`. -/
@[simp, grind =] theorem currentMeasure_real_singleton [Fintype V] [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (A : Finset V) (n : E → ℕ) :
    (currentMeasure ends J A).real {n} =
      (if currentSources ends n = A then currentWeight J n else 0) /
        currentPartition ends J A := by
  rw [currentMeasure_real_apply ends hJ A {n},
    tsum_eq_single n (fun _ hm ↦ Set.indicator_of_notMem hm _), Set.indicator_of_mem rfl]

/-- Expansion of `(currentMeasure ends J A).real s` as a `tsum` of normalized indicator weights. -/
theorem currentMeasure_real_eq_tsum [Fintype V] [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (A : Finset V) (s : Set (E → ℕ)) :
    (currentMeasure ends J A).real s = ∑' n : E → ℕ,
      s.indicator (fun m ↦ if currentSources ends m = A then currentWeight J m else 0) n /
        currentPartition ends J A := by
  rw [currentMeasure_real_apply ends hJ A s, tsum_div_const]

end WeightsPartitionsMeasures

/-! ### Open current graphs and even component intersection events -/

section OpenGraphAndComponents

variable {V E : Type*}

/-- Open simple graph induced by a current $n : E \to \mathbb{N}$: distinct vertices $u \ne v$
are adjacent iff some edge $e$ with endpoints $\{u, v\}$ satisfies $n(e) > 0$. -/
def currentOpenGraph (ends : E → Sym2 V) (n : E → ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e : E, ends e = s(u, v) ∧ 0 < n e
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ he ↦ ⟨he.1.trans Sym2.eq_swap, he.2⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `currentOpenGraph`. -/
theorem currentOpenGraph_def (ends : E → Sym2 V) (n : E → ℕ) :
    currentOpenGraph ends n =
      { Adj := fun u v ↦ u ≠ v ∧ ∃ e : E, ends e = s(u, v) ∧ 0 < n e
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ he ↦ ⟨he.1.trans Sym2.eq_swap, he.2⟩⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization for `currentOpenGraph`. -/
@[simp, grind =] theorem currentOpenGraph_adj (ends : E → Sym2 V) (n : E → ℕ) (u v : V) :
    (currentOpenGraph ends n).Adj u v ↔ u ≠ v ∧ ∃ e : E, ends e = s(u, v) ∧ 0 < n e := Iff.rfl

/-- `currentOpenGraph ends` is monotone with respect to the pointwise order on currents. -/
theorem currentOpenGraph_mono (ends : E → Sym2 V) : Monotone (currentOpenGraph ends) :=
  fun _ _ hle _ _ ⟨hne, e, he, hpos⟩ ↦ ⟨hne, e, he, lt_of_lt_of_le hpos (hle e)⟩

/-- Open simple graph of a double current $n + m$. -/
def doubleCurrentOpenGraph (ends : E → Sym2 V) (n m : E → ℕ) : SimpleGraph V :=
  currentOpenGraph ends (n + m)

/-- Definitional unfolding of `doubleCurrentOpenGraph`. -/
theorem doubleCurrentOpenGraph_def (ends : E → Sym2 V) (n m : E → ℕ) :
    doubleCurrentOpenGraph ends n m = currentOpenGraph ends (n + m) := rfl

/-- Adjacency characterization for `doubleCurrentOpenGraph`. -/
@[simp, grind =] theorem doubleCurrentOpenGraph_adj (ends : E → Sym2 V) (n m : E → ℕ) (u v : V) :
    (doubleCurrentOpenGraph ends n m).Adj u v ↔
      u ≠ v ∧ ∃ e : E, ends e = s(u, v) ∧ 0 < n e + m e := Iff.rfl

/-- Switching event $\mathcal{F}_A(H)$: every connected component of $H$ meets $A$ in an even
number of vertices. -/
def IsEvenComponentIntersect [Fintype V] (H : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ c : H.ConnectedComponent,
    Even (@Finset.filter V (fun x : V ↦ H.connectedComponentMk x = c ∧ x ∈ A)
      (Classical.decPred _) Finset.univ).card

/-- Definitional unfolding of `IsEvenComponentIntersect`. -/
theorem isEvenComponentIntersect_def [Fintype V] (H : SimpleGraph V) (A : Finset V) :
    IsEvenComponentIntersect H A = ∀ c : H.ConnectedComponent,
      Even (@Finset.filter V (fun x : V ↦ H.connectedComponentMk x = c ∧ x ∈ A)
        (Classical.decPred _) Finset.univ).card := rfl

/-- Component-wise evenness characterization of `IsEvenComponentIntersect`. -/
@[simp, grind =] theorem isEvenComponentIntersect_iff [Fintype V] (H : SimpleGraph V)
    (A : Finset V) : IsEvenComponentIntersect H A ↔ ∀ c : H.ConnectedComponent,
      Even (@Finset.filter V (fun x : V ↦ H.connectedComponentMk x = c ∧ x ∈ A)
        (Classical.decPred _) Finset.univ).card := Iff.rfl

/-- Every graph satisfies `IsEvenComponentIntersect H ∅`. -/
theorem isEvenComponentIntersect_empty [Fintype V] (H : SimpleGraph V) :
    IsEvenComponentIntersect H ∅ := fun _ ↦ by simp

/-- For distinct $u \ne v$, `IsEvenComponentIntersect H {u, v}` holds iff $u$ and $v$ lie in the
same connected component of $H$. -/
theorem isEvenComponentIntersect_pair_iff [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    {u v : V} (huv : u ≠ v) : IsEvenComponentIntersect H {u, v} ↔ H.Reachable u v := by
  classical
  rw [isEvenComponentIntersect_iff]; constructor
  · intro h; by_contra hnr
    have hu : Even (Finset.univ.filter fun x : V ↦ H.connectedComponentMk x =
        H.connectedComponentMk u ∧ x ∈ ({u, v} : Finset V)).card := by
      convert h (H.connectedComponentMk u)
    rw [show (Finset.univ.filter fun x : V ↦ H.connectedComponentMk x =
          H.connectedComponentMk u ∧ x ∈ ({u, v} : Finset V)) = {u} by
        ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        exact ⟨fun ⟨hc, hx⟩ ↦ hx.elim id fun hxv ↦
          (hnr (ConnectedComponent.eq.mp (hxv ▸ hc)).symm).elim,
          fun hxu ↦ ⟨hxu ▸ rfl, Or.inl hxu⟩⟩,
      Finset.card_singleton] at hu
    exact Nat.not_even_one hu
  · intro hreach c
    have hceq : H.connectedComponentMk u = H.connectedComponentMk v :=
      ConnectedComponent.eq.mpr hreach
    by_cases hc : H.connectedComponentMk u = c
    · convert (show Even (Finset.univ.filter fun x : V ↦
          H.connectedComponentMk x = c ∧ x ∈ ({u, v} : Finset V)).card by
        rw [show (Finset.univ.filter fun x : V ↦ H.connectedComponentMk x = c ∧
            x ∈ ({u, v} : Finset V)) = {u, v} by
          ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
          exact ⟨And.right, fun h ↦ h.elim (fun h ↦ ⟨h ▸ hc, Or.inl h⟩)
            (fun h ↦ ⟨h ▸ hceq.symm.trans hc, Or.inr h⟩)⟩, Finset.card_pair huv]
        exact even_two)
    · convert (show Even (Finset.univ.filter fun x : V ↦
          H.connectedComponentMk x = c ∧ x ∈ ({u, v} : Finset V)).card by
        rw [show (Finset.univ.filter fun x : V ↦ H.connectedComponentMk x = c ∧
            x ∈ ({u, v} : Finset V)) = ∅ by
          ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, notMem_empty,
            iff_false, not_and]; rintro hxc (rfl | rfl); exacts [hc hxc, hc (hceq.trans hxc)],
          Finset.card_empty]; exact Even.zero)

/-- `IsEvenComponentIntersect` is monotone with respect to adding edges. -/
theorem isEvenComponentIntersect_mono [Fintype V] {H₁ H₂ : SimpleGraph V} (hle : H₁ ≤ H₂)
    {A : Finset V} (h : IsEvenComponentIntersect H₁ A) : IsEvenComponentIntersect H₂ A := by
  classical
  rw [isEvenComponentIntersect_iff] at h ⊢; intro c₂
  let S : Finset H₁.ConnectedComponent :=
    Finset.univ.filter fun c₁ ↦ ConnectedComponent.map (Hom.ofLE hle) c₁ = c₂
  convert (show Even (Finset.univ.filter fun x : V ↦ H₂.connectedComponentMk x = c₂ ∧ x ∈ A).card by
    rw [show (Finset.univ.filter fun x : V ↦ H₂.connectedComponentMk x = c₂ ∧ x ∈ A) =
        S.biUnion fun c₁ ↦ Finset.univ.filter fun x : V ↦ H₁.connectedComponentMk x = c₁ ∧ x ∈ A by
      ext x; simp only [mem_filter, mem_univ, true_and, mem_biUnion, S]
      exact ⟨fun ⟨hx, hxA⟩ ↦ ⟨H₁.connectedComponentMk x, by simpa using hx, rfl, hxA⟩,
        fun ⟨_, hfc, hx1, hxA⟩ ↦ ⟨by rw [← hfc, ← hx1]; rfl, hxA⟩⟩,
      Finset.card_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hx hx' ↦ by
        simp only [mem_filter, mem_univ, true_and] at hx hx'; exact hne (hx.1.symm.trans hx'.1))]
    exact Finset.even_sum _ fun c₁ _ ↦ by convert h c₁)

end OpenGraphAndComponents

/-! ### Spin-to-current expansion of multigraph Ising correlations -/

section SpinCurrentExpansion

variable {V E : Type*}

/-- Multigraph Ising Boltzmann weight
$w_{G, J}(\sigma) = \exp\bigl(\sum_{e = \{x, y\} \in E} J(e)\, s(\sigma_x) s(\sigma_y)\bigr)$. -/
noncomputable def multigraphBoltzmannWeight [Fintype E] (ends : E → Sym2 V) (J : E → ℝ)
    (σ : V → Bool) : ℝ :=
  Real.exp (∑ e : E, J e *
    Sym2.lift ⟨fun x y ↦ isingSpin (σ x) * isingSpin (σ y), fun _ _ ↦ mul_comm _ _⟩ (ends e))

/-- Definitional unfolding of `multigraphBoltzmannWeight`. -/
theorem multigraphBoltzmannWeight_def [Fintype E] (ends : E → Sym2 V) (J : E → ℝ) (σ : V → Bool) :
    multigraphBoltzmannWeight ends J σ = Real.exp (∑ e : E, J e *
      Sym2.lift ⟨fun x y ↦ isingSpin (σ x) * isingSpin (σ y), fun _ _ ↦ mul_comm _ _⟩ (ends e)) :=
  rfl

/-- Every multigraph Boltzmann weight is strictly positive. -/
theorem multigraphBoltzmannWeight_pos [Fintype E] (ends : E → Sym2 V) (J : E → ℝ) (σ : V → Bool) :
    0 < multigraphBoltzmannWeight ends J σ := Real.exp_pos _

/-- Multigraph Ising expectation
$\langle f \rangle_{G, J} = \frac{\sum_\sigma f(\sigma)\, w_{G, J}(\sigma)}
{\sum_\sigma w_{G, J}(\sigma)}$. -/
noncomputable def multigraphIsingExpect [Fintype V] [Fintype E] (ends : E → Sym2 V) (J : E → ℝ)
    (f : (V → Bool) → ℝ) : ℝ :=
  (@Finset.sum (V → Bool) ℝ _ (@Finset.univ (V → Bool) (Fintype.ofFinite (V → Bool)))
    fun σ ↦ f σ * multigraphBoltzmannWeight ends J σ) /
  (@Finset.sum (V → Bool) ℝ _ (@Finset.univ (V → Bool) (Fintype.ofFinite (V → Bool)))
    fun σ ↦ multigraphBoltzmannWeight ends J σ)

/-- Definitional unfolding of `multigraphIsingExpect`. -/
theorem multigraphIsingExpect_def [Fintype V] [Fintype E] (ends : E → Sym2 V) (J : E → ℝ)
    (f : (V → Bool) → ℝ) :
    multigraphIsingExpect ends J f =
      (@Finset.sum (V → Bool) ℝ _ (@Finset.univ (V → Bool) (Fintype.ofFinite (V → Bool)))
        fun σ ↦ f σ * multigraphBoltzmannWeight ends J σ) /
      (@Finset.sum (V → Bool) ℝ _ (@Finset.univ (V → Bool) (Fintype.ofFinite (V → Bool)))
        fun σ ↦ multigraphBoltzmannWeight ends J σ) := rfl

private lemma prod_edgeSpin_pow [Fintype V] [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) (n : E → ℕ) (σ : V → Bool) :
    ∏ e : E, (Sym2.lift ⟨fun x y ↦ isingSpin (σ x) * isingSpin (σ y),
      fun _ _ ↦ mul_comm _ _⟩ (ends e)) ^ (n e) =
    ∏ x : V, isingSpin (σ x) ^ (currentDegree ends n x) := by
  have hedge : ∀ e : E, (Sym2.lift ⟨fun x y ↦ isingSpin (σ x) * isingSpin (σ y),
        fun _ _ ↦ mul_comm _ _⟩ (ends e)) ^ (n e) =
      ∏ x : V, isingSpin (σ x) ^ (n e * edgeIncidence x (ends e)) := fun e ↦
    Sym2.ind (fun u v ↦ by
      simp only [Sym2.lift_mk, edgeIncidence_mk, mul_add, pow_add, Finset.prod_mul_distrib, mul_pow]
      congr 1 <;>
        [rw [Finset.prod_eq_single u (fun _ _ h ↦ by simp [h.symm])
            (fun h ↦ (h (mem_univ u)).elim)];
         rw [Finset.prod_eq_single v (fun _ _ h ↦ by simp [h.symm])
            (fun h ↦ (h (mem_univ v)).elim)]] <;> simp) (ends e)
  simp_rw [hedge]; rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun _ _ ↦ by rw [Finset.prod_pow_eq_pow_sum, currentDegree_def]

private lemma sum_prod_isingSpin_pow [Fintype V] (d : V → ℕ) :
    @Finset.sum (V → Bool) ℝ _ (@Finset.univ (V → Bool) (Fintype.ofFinite (V → Bool)))
      (fun σ ↦ ∏ x : V, isingSpin (σ x) ^ (d x)) =
      if ∀ x : V, Even (d x) then (2 : ℝ) ^ Fintype.card V else 0 := by
  classical
  have h1 : @Finset.sum (V → Bool) ℝ _ (@Finset.univ (V → Bool) (Fintype.ofFinite (V → Bool)))
        (fun σ ↦ ∏ x : V, isingSpin (σ x) ^ (d x)) = ∏ x : V, ∑ b : Bool, isingSpin b ^ (d x) := by
    let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
    convert (Fintype.prod_sum (fun x (b : Bool) ↦ isingSpin b ^ (d x))).symm
  have hbool : ∀ k : ℕ, ∑ b : Bool, isingSpin b ^ k = if Odd k then 0 else 2 := fun k ↦ by
    rw [Fintype.sum_bool]; simp only [isingSpin_true, isingSpin_false, one_pow]
    by_cases hk : Odd k
    · simp [hk, hk.neg_one_pow]
    · simp [hk, (Nat.not_odd_iff_even.mp hk).neg_one_pow]; ring
  rw [h1]; simp_rw [hbool]
  by_cases hall : ∀ x : V, Even (d x)
  · simp [hall, fun x ↦ Nat.not_odd_iff_even.mpr (hall x)]
  · simp only [hall, ↓reduceIte]; push Not at hall; obtain ⟨x₀, hx₀⟩ := hall
    exact Finset.prod_eq_zero (mem_univ x₀) (by simp [hx₀])

/-- **Spin-to-current expansion**: for every finite weighted multigraph `(V, E, ends, J)` and
source set $A \subseteq V$,
$$\sum_{\sigma \in \{\pm 1\}^V} \sigma_A \, w_{G, J}(\sigma) = 2^{|V|} Z_J^A.$$ -/
theorem sum_isingSpinProd_mul_multigraphBoltzmannWeight [Fintype V] [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) (J : E → ℝ) (A : Finset V) :
    @Finset.sum (V → Bool) ℝ _ (@Finset.univ (V → Bool) (Fintype.ofFinite (V → Bool)))
      (fun σ ↦ isingSpinProd A σ * multigraphBoltzmannWeight ends J σ) =
      (2 : ℝ) ^ Fintype.card V * currentPartition ends J A := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  change ∑ σ : V → Bool, isingSpinProd A σ * multigraphBoltzmannWeight ends J σ = _
  have hboltz : ∀ σ : V → Bool, multigraphBoltzmannWeight ends J σ =
      ∑' n : E → ℕ, currentWeight J n * ∏ x : V, isingSpin (σ x) ^ (currentDegree ends n x) :=
    fun σ ↦ by
      rw [multigraphBoltzmannWeight_def, Real.exp_sum]
      simp_rw [fun e ↦ (hasSum_pow_div_factorial (J e *
        Sym2.lift ⟨fun x y ↦ isingSpin (σ x) * isingSpin (σ y),
          fun _ _ ↦ mul_comm _ _⟩ (ends e))).tsum_eq.symm]
      rw [← tsum_pi_prod _ (fun _ ↦ summable_pow_div_factorial_norm _)]
      exact tsum_congr fun _ ↦ by
        simp_rw [mul_pow, mul_div_right_comm, Finset.prod_mul_distrib, ← currentWeight_def,
          prod_edgeSpin_pow]
  have hterm_summ : ∀ σ : V → Bool, Summable fun n : E → ℕ ↦ isingSpinProd A σ *
      (currentWeight J n * ∏ x : V, isingSpin (σ x) ^ (currentDegree ends n x)) := fun σ ↦
    Summable.of_norm_bounded (summable_currentWeight_norm J) fun n ↦ by
      rw [norm_mul, norm_mul, Real.norm_eq_abs, isingSpinProd_def, Finset.abs_prod, norm_prod,
        Finset.prod_eq_one (fun x _ ↦ abs_isingSpin (σ x)),
        Finset.prod_eq_one (fun x _ ↦ by rw [norm_pow, Real.norm_eq_abs, abs_isingSpin, one_pow]),
        one_mul, mul_one]
  rw [Finset.sum_congr rfl fun σ _ ↦ by rw [hboltz σ, ← tsum_mul_left],
    ← Summable.tsum_finsetSum fun σ _ ↦ hterm_summ σ, currentPartition_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hfac : ∀ σ : V → Bool, isingSpinProd A σ * (currentWeight J n *
        ∏ x : V, isingSpin (σ x) ^ (currentDegree ends n x)) = currentWeight J n *
        ∏ x : V, isingSpin (σ x) ^ (currentDegree ends n x + if x ∈ A then 1 else 0) := fun σ ↦ by
    rw [isingSpinProd_def, mul_left_comm]; congr 1
    rw [show ∏ x ∈ A, isingSpin (σ x) = ∏ x : V, isingSpin (σ x) ^ (if x ∈ A then 1 else 0) by
      rw [← Finset.prod_subset (Finset.subset_univ A) (fun _ _ hx ↦ by simp [hx])]
      exact Finset.prod_congr rfl fun _ hx ↦ by simp [hx], mul_comm, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ (pow_add _ _ _).symm
  simp_rw [hfac, ← Finset.mul_sum]
  rw [sum_prod_isingSpin_pow (fun x ↦ currentDegree ends n x + if x ∈ A then 1 else 0)]
  have hiff : (∀ x : V, Even (currentDegree ends n x + if x ∈ A then 1 else 0)) ↔
      currentSources ends n = A := by
    rw [Finset.ext_iff]; refine forall_congr' fun x ↦ ?_; rw [mem_currentSources_iff]
    by_cases hx : x ∈ A <;> simp [hx, Nat.even_add_one, Nat.not_odd_iff_even]
  by_cases hsrc : currentSources ends n = A
  · simp [hiff.mpr hsrc, hsrc, mul_comm]
  · simp [mt hiff.mp hsrc, hsrc]

/-- **Spin correlation as a ratio of current partition functions**:
$\langle \sigma_A \rangle_{G, J} = Z_J^A / Z_J^\emptyset$. -/
theorem multigraphIsingExpect_isingSpinProd_eq_div [Fintype V] [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) (J : E → ℝ) (A : Finset V) :
    multigraphIsingExpect ends J (isingSpinProd A) =
      currentPartition ends J A / currentPartition ends J ∅ := by
  rw [multigraphIsingExpect_def, sum_isingSpinProd_mul_multigraphBoltzmannWeight]
  have hden := sum_isingSpinProd_mul_multigraphBoltzmannWeight ends J ∅
  simp only [isingSpinProd_empty, one_mul] at hden
  rw [hden, mul_div_mul_left _ _ (pow_ne_zero _ two_ne_zero)]

end SpinCurrentExpansion

/-! ### The random-current switching lemma -/

section SwitchingLemma

variable {V E : Type*}

private lemma choose_mul_currentWeight_factor [Fintype E] (J : E → ℝ) (n₁ n₂ : E → ℕ) :
    currentWeight J n₁ * currentWeight J n₂ =
      (∏ e : E, ((n₁ e + n₂ e).choose (n₁ e) : ℝ)) * currentWeight J (n₁ + n₂) := by
  simp only [currentWeight_def, Pi.add_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  have hch : ((n₁ e + n₂ e).choose (n₁ e) : ℝ) * ((n₁ e)! : ℝ) * ((n₂ e)! : ℝ) =
      ((n₁ e + n₂ e)! : ℝ) := by
    exact_mod_cast (by simpa [Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (n₁ e) (n₂ e)))
  rw [pow_add]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
  linear_combination (J e ^ n₁ e * J e ^ n₂ e) * hch.symm

private lemma isEvenComponentIntersect_currentOpenGraph_currentSources
    [Fintype V] [Fintype E] [DecidableEq V] (ends : E → Sym2 V) (n : E → ℕ) :
    IsEvenComponentIntersect (currentOpenGraph ends n) (currentSources ends n) := by
  classical
  let H := currentOpenGraph ends n; rw [isEvenComponentIntersect_iff]; intro c
  let S : Finset V := Finset.univ.filter fun x : V ↦ H.connectedComponentMk x = c
  have hsum_even : Even (∑ x ∈ S, currentDegree ends n x) := by
    simp_rw [currentDegree_def]; rw [Finset.sum_comm]
    refine Finset.even_sum _ fun e _ ↦ ?_; rw [← Finset.mul_sum]
    rcases Nat.eq_zero_or_pos (n e) with h0 | hpos
    · simp [h0]
    · refine Even.mul_left ?_ (n e)
      obtain ⟨u, v, he⟩ : ∃ u v : V, ends e = s(u, v) := Sym2.ind (fun u v ↦ ⟨u, v, rfl⟩) (ends e)
      rw [he]; by_cases huv : u = v
      · subst huv; simp_rw [edgeIncidence_diag]
        exact Finset.even_sum _ fun _ _ ↦ by split_ifs <;> simp
      · have hsame : u ∈ S ↔ v ∈ S := by
          simp [S, ConnectedComponent.eq.mpr (show H.Adj u v from ⟨huv, e, he, hpos⟩).reachable]
        simp only [edgeIncidence_mk, Finset.sum_add_distrib, Finset.sum_ite_eq]
        by_cases hu : u ∈ S <;> simp [hu, hsame.mp, mt hsame.mpr]
  convert (show Even (Finset.univ.filter fun x : V ↦
      H.connectedComponentMk x = c ∧ x ∈ currentSources ends n).card by
    rw [show (Finset.univ.filter fun x : V ↦
        H.connectedComponentMk x = c ∧ x ∈ currentSources ends n) =
        S.filter fun x ↦ Odd (currentDegree ends n x) by ext x; simp [S],
      Nat.even_iff, ← sum_mod_two_eq_card_odd, ← Nat.even_iff]
    exact hsum_even)

private def subCount {E : Type*} {m : E → ℕ} (c : (e : E) → Fin (m e) → Bool) (e : E) : ℕ :=
  (Finset.univ.filter fun i : Fin (m e) ↦ c e i = true).card

private def subXor {E : Type*} {m : E → ℕ} (c₁ c₂ : (e : E) → Fin (m e) → Bool) :
    (e : E) → Fin (m e) → Bool := fun e i ↦ xor (c₁ e i) (c₂ e i)

private lemma subXor_self_right {E : Type*} {m : E → ℕ} (c c₀ : (e : E) → Fin (m e) → Bool) :
    subXor (subXor c c₀) c₀ = c := by
  funext e i; dsimp only [subXor]; cases c e i <;> cases c₀ e i <;> rfl

private lemma currentSources_subCount_xor [Fintype V] [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) {m : E → ℕ} (c₁ c₂ : (e : E) → Fin (m e) → Bool) :
    currentSources ends (subCount (subXor c₁ c₂)) =
      symmDiff (currentSources ends (subCount c₁)) (currentSources ends (subCount c₂)) := by
  have hbit : ∀ a b : Bool, (if xor a b = true then 1 else 0) +
      2 * (if a = true ∧ b = true then 1 else 0) =
      (if a = true then 1 else 0) + (if b = true then 1 else 0) := by decide
  have hcnt : ∀ e : E, subCount (subXor c₁ c₂) e +
      2 * (Finset.univ.filter fun i : Fin (m e) ↦ c₁ e i = true ∧ c₂ e i = true).card =
      subCount c₁ e + subCount c₂ e := fun e ↦ by
    simp only [subCount, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hbit (c₁ e i) (c₂ e i)
  ext x; simp only [mem_currentSources_iff, Finset.mem_symmDiff, currentDegree_def]
  have hsum : ∑ e : E, subCount (subXor c₁ c₂) e * edgeIncidence x (ends e) +
      2 * ∑ e : E, (Finset.univ.filter fun i : Fin (m e) ↦ c₁ e i = true ∧ c₂ e i = true).card *
        edgeIncidence x (ends e) =
      ∑ e : E, subCount c₁ e * edgeIncidence x (ends e) +
      ∑ e : E, subCount c₂ e * edgeIncidence x (ends e) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ by have hc := hcnt e; nlinarith
  have hodd : Odd (∑ e : E, subCount (subXor c₁ c₂) e * edgeIncidence x (ends e)) ↔
      Odd ((∑ e : E, subCount c₁ e * edgeIncidence x (ends e)) +
        ∑ e : E, subCount c₂ e * edgeIncidence x (ends e)) := by
    rw [← hsum, Nat.odd_add]; simp
  rw [hodd, Nat.odd_add, ← Nat.not_odd_iff_even]; tauto

private lemma isEvenComponentIntersect_symmDiff [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    {X Y : Finset V} (hX : IsEvenComponentIntersect H X) (hY : IsEvenComponentIntersect H Y) :
    IsEvenComponentIntersect H (symmDiff X Y) := by
  classical
  rw [isEvenComponentIntersect_iff] at hX hY ⊢; intro c
  let SX := Finset.univ.filter fun x : V ↦ H.connectedComponentMk x = c ∧ x ∈ X
  let SY := Finset.univ.filter fun x : V ↦ H.connectedComponentMk x = c ∧ x ∈ Y
  have hcard : (symmDiff SX SY).card + 2 * (SX ∩ SY).card = SX.card + SY.card := by
    have h1 := Finset.card_union_of_disjoint (s := symmDiff SX SY) (t := SX ∩ SY)
      (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        simp only [Finset.mem_symmDiff, Finset.mem_inter] at h1 h2; tauto)
    rw [show symmDiff SX SY ∪ SX ∩ SY = SX ∪ SY by
      ext; simp only [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_inter]; tauto] at h1
    linarith [Finset.card_union_add_card_inter SX SY]
  have hsum : Even (SX.card + SY.card) := (by convert hX c : Even SX.card).add (by convert hY c)
  rw [← hcard, Nat.even_add] at hsum
  have hsd : Even (symmDiff SX SY).card := hsum.mpr (even_two_mul _)
  rw [show symmDiff SX SY = Finset.univ.filter fun x : V ↦
      H.connectedComponentMk x = c ∧ x ∈ symmDiff X Y by
    ext; simp only [SX, SY, mem_filter, mem_univ, true_and, Finset.mem_symmDiff]; tauto] at hsd
  convert hsd

private lemma exists_subBit_iff_isEvenComponentIntersect [Fintype V] [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) (m : E → ℕ) (A : Finset V) :
    (∃ c : (e : E) → Fin (m e) → Bool, currentSources ends (subCount c) = A) ↔
      IsEvenComponentIntersect (currentOpenGraph ends m) A := by
  classical
  let H := currentOpenGraph ends m
  constructor
  · rintro ⟨c, rfl⟩
    refine isEvenComponentIntersect_mono (currentOpenGraph_mono ends fun e ↦ ?_)
      (isEvenComponentIntersect_currentOpenGraph_currentSources ends (subCount c))
    simpa [subCount] using Finset.card_le_univ (Finset.univ.filter fun i : Fin (m e) ↦ c e i = true)
  · intro hA
    have hzero : currentSources ends (subCount (fun (e : E) (_ : Fin (m e)) ↦ false)) = ∅ := by
      rw [show subCount (fun (e : E) (_ : Fin (m e)) ↦ false) = 0 by funext e; simp [subCount]]
      exact currentSources_zero ends
    have hwalk : ∀ {u v : V}, H.Reachable u v → ∃ c : (e : E) → Fin (m e) → Bool,
        currentSources ends (subCount c) = if u = v then ∅ else {u, v} := by
      intro u v ⟨w⟩; induction w with
      | nil => exact ⟨_, by simpa using hzero⟩
      | @cons a b c hab w ih =>
        obtain ⟨c₂, hc₂⟩ := ih; obtain ⟨hne_ab, e₀, he, hpos⟩ := hab
        let c₁ : (e : E) → Fin (m e) → Bool := fun e i ↦ decide (e = e₀ ∧ i.val = 0)
        have hcnt₁ : subCount c₁ = fun e ↦ if e = e₀ then 1 else 0 := by
          funext e; by_cases heq : e = e₀
          · subst heq; simp only [subCount, c₁, ↓reduceIte, true_and, decide_eq_true_eq]
            rw [show (Finset.univ.filter fun i : Fin (m e) ↦ i.val = 0) = {⟨0, hpos⟩} by
              ext i; simp [Fin.ext_iff], card_singleton]
          · simp [subCount, c₁, heq]
        have hsrc₁ : currentSources ends (subCount c₁) = {a, b} := by
          rw [hcnt₁]; ext x
          simp only [mem_currentSources_iff, currentDegree_def, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq', mem_univ, ↓reduceIte, he, edgeIncidence_mk, mem_insert,
            mem_singleton]
          by_cases hxa : a = x <;> by_cases hxb : b = x
          · exact (hne_ab (hxa.trans hxb.symm)).elim
          all_goals simp [hxa, hxb, eq_comm]
        refine ⟨subXor c₁ c₂, ?_⟩; rw [currentSources_subCount_xor, hsrc₁, hc₂]
        ext x; by_cases hbc : b = c <;> by_cases hac : a = c
        · exact (hne_ab (hac.trans hbc.symm)).elim
        · subst hbc; simp [hac, Finset.mem_symmDiff]
        · subst hac; simp only [hbc, ↓reduceIte, Finset.mem_symmDiff, mem_insert, mem_singleton,
            notMem_empty, iff_false]; tauto
        · simp only [hbc, hac, ↓reduceIte, Finset.mem_symmDiff, mem_insert, mem_singleton]
          by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hxc : x = c <;> simp_all
    suffices ∀ k : ℕ, ∀ B : Finset V, B.card = 2 * k → IsEvenComponentIntersect H B →
        ∃ c : (e : E) → Fin (m e) → Bool, currentSources ends (subCount c) = B by
      obtain ⟨k, hk⟩ : Even A.card := by
        rw [show A = Finset.univ.biUnion fun c : H.ConnectedComponent ↦
            Finset.univ.filter fun x : V ↦ H.connectedComponentMk x = c ∧ x ∈ A by ext; simp,
          Finset.card_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hx hx' ↦ by
            simp only [mem_filter, mem_univ, true_and] at hx hx'
            exact hne (hx.1.symm.trans hx'.1))]
        exact Finset.even_sum _ fun c _ ↦ by convert (isEvenComponentIntersect_iff H A).mp hA c
      exact this k A (by omega) hA
    intro k; induction k with
    | zero => intro B hB _; rw [mul_zero, Finset.card_eq_zero] at hB; subst hB; exact ⟨_, hzero⟩
    | succ k ih =>
      intro B hB hBeven
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
      let Bc := Finset.univ.filter fun x : V ↦
        H.connectedComponentMk x = H.connectedComponentMk u ∧ x ∈ B
      have hBc_gt1 : 1 < Bc.card := lt_of_le_of_ne (Finset.card_pos.mpr ⟨u, by simp [Bc, hu]⟩)
        (fun h1 : 1 = Bc.card ↦ Nat.not_even_one (h1 ▸ (by
          convert (isEvenComponentIntersect_iff H B).mp hBeven (H.connectedComponentMk u))))
      obtain ⟨v, hvBc, huv⟩ := Finset.exists_mem_ne hBc_gt1 u
      have hvB : v ∈ B := (Finset.mem_filter.mp hvBc).2.2
      have hreach : H.Reachable u v :=
        (ConnectedComponent.eq.mp (Finset.mem_filter.mp hvBc).2.1).symm
      obtain ⟨c₁, hc₁⟩ := hwalk hreach; simp only [huv.symm, ↓reduceIte] at hc₁
      obtain ⟨c₂, hc₂⟩ := ih (symmDiff B {u, v}) (by
        rw [show symmDiff B {u, v} = (B.erase u).erase v by
          ext x; simp only [Finset.mem_symmDiff, mem_insert, mem_singleton, mem_erase]
          by_cases hxu : x = u <;> by_cases hxv : x = v <;> simp_all,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv, hvB⟩),
          Finset.card_erase_of_mem hu]; omega)
        (isEvenComponentIntersect_symmDiff H hBeven
          ((isEvenComponentIntersect_pair_iff H huv.symm).mpr hreach))
      refine ⟨subXor c₁ c₂, ?_⟩; rw [currentSources_subCount_xor, hc₁, hc₂]
      ext x; simp only [Finset.mem_symmDiff, mem_insert, mem_singleton]; tauto

private lemma sum_choose_fin_eq_card_subBit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (m : E → ℕ) (A : Finset V) :
    ∑ n₁ : (e : E) → Fin (m e + 1),
        (if currentSources ends (fun e ↦ (n₁ e).val) = A then
          ∏ e : E, ((m e).choose (n₁ e).val : ℝ) else 0) =
      ((Finset.univ.filter fun c : (e : E) → Fin (m e) → Bool ↦
        currentSources ends (subCount c) = A).card : ℝ) := by
  let countFin (c : (e : E) → Fin (m e) → Bool) : (e : E) → Fin (m e + 1) :=
    fun e ↦ ⟨subCount c e, Nat.lt_succ_of_le (by
      simpa [subCount] using Finset.card_le_univ (Finset.univ.filter fun i ↦ c e i = true))⟩
  have hfiber : ∀ n₁ : (e : E) → Fin (m e + 1),
      (Finset.univ.filter fun c : (e : E) → Fin (m e) → Bool ↦ countFin c = n₁).card =
        ∏ e : E, (m e).choose (n₁ e).val := fun n₁ ↦ by
    rw [← Fintype.card_subtype, Fintype.card_congr
      (⟨fun c e ↦ ⟨Finset.univ.filter fun i ↦ c.val e i = true,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, congrArg Fin.val
              (congrFun c.property e)⟩⟩,
        fun f ↦ ⟨fun e i ↦ decide (i ∈ (f e).val), funext fun e ↦ Fin.ext (by
          simp only [countFin, subCount, decide_eq_true_eq]
          rw [show (Finset.univ.filter fun i : Fin (m e) ↦ i ∈ (f e).val) = (f e).val by ext; simp]
          exact (Finset.mem_powersetCard.mp (f e).property).2)⟩,
        fun c ↦ Subtype.ext (funext fun e ↦ funext fun i ↦ by cases h : c.val e i <;> simp [h]),
        fun f ↦ funext fun e ↦ Subtype.ext (by ext; simp)⟩ :
        {c : (e : E) → Fin (m e) → Bool // countFin c = n₁} ≃
          ((e : E) → {T // T ∈ Finset.powersetCard (n₁ e).val (Finset.univ : Finset (Fin (m e)))})),
      Fintype.card_pi]
    exact Finset.prod_congr rfl fun e _ ↦ by
      rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hnat : (Finset.univ.filter fun c : (e : E) → Fin (m e) → Bool ↦
        currentSources ends (subCount c) = A).card =
      ∑ n₁ ∈ Finset.univ.filter (fun n₁ : (e : E) → Fin (m e + 1) ↦
        currentSources ends (fun e ↦ (n₁ e).val) = A), ∏ e : E, (m e).choose (n₁ e).val := by
    refine (Finset.card_eq_sum_card_fiberwise (f := countFin)
      (t := Finset.univ.filter fun n₁ : (e : E) → Fin (m e + 1) ↦
        currentSources ends (fun e ↦ (n₁ e).val) = A) (fun c hc ↦
      Finset.mem_filter.mpr ⟨mem_univ _, (Finset.mem_filter.mp hc).2⟩)).trans ?_
    refine Finset.sum_congr rfl fun n₁ hn₁ ↦ ?_; rw [← hfiber n₁]; congr 1; ext c
    simp only [mem_filter, mem_univ, true_and] at hn₁ ⊢
    exact ⟨And.right, fun h ↦ ⟨by rw [h]; exact hn₁, h⟩⟩
  rw [hnat, Nat.cast_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

private lemma switching_fiber_identity [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (J : E → ℝ) (A : Finset V) (m : E → ℕ) :
    ∑ n₁ : (e : E) → Fin (m e + 1),
        (if currentSources ends (fun e ↦ (n₁ e).val) = A then
          currentWeight J (fun e ↦ (n₁ e).val) * currentWeight J (fun e ↦ m e -
              (n₁ e).val) else 0) =
      @ite _ (IsEvenComponentIntersect (currentOpenGraph ends m) A) (Classical.dec _)
        (∑ n₁ : (e : E) → Fin (m e + 1),
          if currentSources ends (fun e ↦ (n₁ e).val) = ∅ then
            currentWeight J (fun e ↦ (n₁ e).val) * currentWeight J (fun e ↦ m e -
                (n₁ e).val) else 0)
        0 := by
  have hrew : ∀ X : Finset V,
      ∑ n₁ : (e : E) → Fin (m e + 1),
        (if currentSources ends (fun e ↦ (n₁ e).val) = X then
          currentWeight J (fun e ↦ (n₁ e).val) * currentWeight J (fun e ↦ m e -
              (n₁ e).val) else 0) =
      (∑ n₁ : (e : E) → Fin (m e + 1),
        (if currentSources ends (fun e ↦ (n₁ e).val) = X then
          ∏ e : E, ((m e).choose (n₁ e).val : ℝ) else 0)) * currentWeight J m := fun X ↦ by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
    by_cases hsrc : currentSources ends (fun e ↦ (n₁ e).val) = X
    · simp only [hsrc, ↓reduceIte]
      have hpt : ∀ e, (n₁ e).val + (m e - (n₁ e).val) = m e :=
        fun e ↦ Nat.add_sub_of_le (Nat.lt_succ_iff.mp (n₁ e).isLt)
      have hfac := choose_mul_currentWeight_factor J (fun e ↦ (n₁ e).val) (fun e ↦ m e - (n₁ e).val)
      simp_rw [hpt] at hfac; rwa [show (fun e ↦ (n₁ e).val) + (fun e ↦ m e - (n₁ e).val) = m from
        funext hpt] at hfac
    · simp [hsrc]
  rw [hrew A, hrew ∅, sum_choose_fin_eq_card_subBit, sum_choose_fin_eq_card_subBit]
  by_cases hA : IsEvenComponentIntersect (currentOpenGraph ends m) A
  · simp only [hA, ↓reduceIte]; congr 1
    exact_mod_cast (by
      obtain ⟨c₀, hc₀⟩ := (exists_subBit_iff_isEvenComponentIntersect ends m A).mpr hA
      refine Finset.card_bij (fun c _ ↦ subXor c c₀) (fun c hc ↦ ?_)
        (fun _ _ _ _ h ↦ by simpa [subXor_self_right] using congrArg (fun x ↦ subXor x c₀) h)
        (fun c hc ↦ ⟨subXor c c₀, ?_, subXor_self_right c c₀⟩)
      · simp only [mem_filter, mem_univ, true_and] at hc ⊢
        rw [currentSources_subCount_xor, hc, hc₀, symmDiff_self]; rfl
      · simp only [mem_filter, mem_univ, true_and] at hc ⊢
        rw [currentSources_subCount_xor, hc, hc₀, ← Finset.bot_eq_empty, bot_symmDiff] :
      (Finset.univ.filter fun c : (e : E) → Fin (m e) → Bool ↦
        currentSources ends (subCount c) = A).card =
      (Finset.univ.filter fun c : (e : E) → Fin (m e) → Bool ↦
        currentSources ends (subCount c) = ∅).card)
  · rw [@ite_eq_zero_of_not _ (Classical.dec _) _ hA,
      Finset.filter_eq_empty_iff.mpr fun c _ hc ↦
        hA ((exists_subBit_iff_isEvenComponentIntersect ends m A).mp ⟨c, hc⟩),
      Finset.card_empty, Nat.cast_zero, zero_mul]

/-- **Random-current switching lemma**: for every finite weighted multigraph `(V, E, ends, J)`
and any source sets $A, B \subseteq V$,
$$Z_J^A \, Z_J^B = \sum_{\substack{\partial n_1 = A \Delta B,\, \partial n_2 = \emptyset \\
\mathcal{F}_A(n_1 + n_2)}} w_J(n_1)\, w_J(n_2).$$ -/
theorem switching_lemma [Fintype V] [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) (J : E → ℝ) (A B : Finset V) :
    currentPartition ends J A * currentPartition ends J B =
      ∑' p : (E → ℕ) × (E → ℕ),
        @ite _ (currentSources ends p.1 = symmDiff A B ∧ currentSources ends p.2 = ∅ ∧
            IsEvenComponentIntersect (doubleCurrentOpenGraph ends p.1 p.2) A)
          (Classical.dec _) (currentWeight J p.1 * currentWeight J p.2) 0 := by
  classical
  let fL : (E → ℕ) × (E → ℕ) → ℝ := fun p ↦
    if currentSources ends p.1 = A ∧ currentSources ends p.2 = B
    then currentWeight J p.1 * currentWeight J p.2 else 0
  let fR : (E → ℕ) × (E → ℕ) → ℝ := fun p ↦
    @ite _ (currentSources ends p.1 = symmDiff A B ∧ currentSources ends p.2 = ∅ ∧
        IsEvenComponentIntersect (doubleCurrentOpenGraph ends p.1 p.2) A)
      (Classical.dec _) (currentWeight J p.1 * currentWeight J p.2) 0
  have hLHS : currentPartition ends J A * currentPartition ends J B = ∑' p, fL p := by
    rw [currentPartition_def, currentPartition_def,
      tsum_mul_tsum_of_summable_norm (summable_currentWeight_indicator J _).norm
        (summable_currentWeight_indicator J _).norm]
    exact tsum_congr fun p ↦ by
      by_cases hA : currentSources ends p.1 = A <;> by_cases hB : currentSources ends p.2 = B <;>
        simp [fL, hA, hB]
  have hsigma : ∀ (g : (E → ℕ) × (E → ℕ) → ℝ),
      (∀ p, ‖g p‖ ≤ ‖currentWeight J p.1 * currentWeight J p.2‖) →
      ∑' p, g p = ∑' m : E → ℕ,
        ∑ n₁ : (e : E) → Fin (m e + 1), g (fun e ↦ (n₁ e).val, fun e ↦ m e - (n₁ e).val) :=
    fun g hg ↦ by
      have hs : Summable fun c : Σ m : E → ℕ, (e : E) → Fin (m e + 1) ↦
          g (prodCurrentEquivSigma.symm c) :=
        prodCurrentEquivSigma.symm.summable_iff.mpr
          (Summable.of_norm_bounded (summable_currentWeight_prod_norm J J) hg)
      rw [← (prodCurrentEquivSigma (E := E)).symm.tsum_eq g, hs.tsum_sigma]
      exact tsum_congr fun _ ↦ tsum_fintype _
  rw [hLHS]; change ∑' p, fL p = ∑' p, fR p
  rw [hsigma fL (fun _ ↦ norm_ite_zero_le _ _),
    hsigma fR (fun _ ↦ @norm_ite_zero_le _ (Classical.dec _) _)]
  refine tsum_congr fun m ↦ ?_
  have hsub_add : ∀ n₁ : (e : E) → Fin (m e + 1),
      (fun e ↦ (n₁ e).val) + (fun e ↦ m e - (n₁ e).val) = m := fun n₁ ↦
    funext fun e ↦ Nat.add_sub_of_le (Nat.lt_succ_iff.mp (n₁ e).isLt)
  by_cases hm : currentSources ends m = symmDiff A B
  · have hL_eq : ∑ n₁ : (e : E) → Fin (m e + 1), fL (fun e ↦ (n₁ e).val, fun e ↦ m e - (n₁ e).val) =
        ∑ n₁ : (e : E) → Fin (m e + 1), if currentSources ends (fun e ↦ (n₁ e).val) = A then
          currentWeight J (fun e ↦ (n₁ e).val) * currentWeight J (fun e ↦ m e -
              (n₁ e).val) else 0 :=
      Finset.sum_congr rfl fun n₁ _ ↦ by
        have hs := currentSources_add ends (fun e ↦ (n₁ e).val) (fun e ↦ m e - (n₁ e).val)
        rw [hsub_add n₁, hm] at hs; dsimp only [fL]
        by_cases h1 : currentSources ends (fun e ↦ (n₁ e).val) = A
        · simp [h1, show currentSources ends (fun e ↦ m e - (n₁ e).val) = B by
            simpa [h1, ← symmDiff_assoc] using (congrArg (symmDiff A) hs).symm]
        · simp [h1]
    let swap : ((e : E) → Fin (m e + 1)) ≃ ((e : E) → Fin (m e + 1)) :=
      ⟨fun n₁ e ↦ ⟨m e - (n₁ e).val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩,
       fun n₁ e ↦ ⟨m e - (n₁ e).val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩,
       fun n₁ ↦ funext fun e ↦ Fin.ext (Nat.sub_sub_self (Nat.lt_succ_iff.mp (n₁ e).isLt)),
       fun n₁ ↦ funext fun e ↦ Fin.ext (Nat.sub_sub_self (Nat.lt_succ_iff.mp (n₁ e).isLt))⟩
    have hR_swap : ∑ n₁ : (e : E) →
        Fin (m e + 1), fR (fun e ↦ (n₁ e).val, fun e ↦ m e - (n₁ e).val) =
        ∑ n₁ : (e : E) → Fin (m e + 1), fR (fun e ↦ m e - (n₁ e).val, fun e ↦ (n₁ e).val) := by
      rw [← Equiv.sum_comp swap]; refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
      have hsub : (fun e ↦ m e - (m e - (n₁ e).val)) = fun e ↦ (n₁ e).val :=
        funext fun e ↦ Nat.sub_sub_self (Nat.lt_succ_iff.mp (n₁ e).isLt)
      simp only [swap, Equiv.coe_fn_mk, hsub]
    rw [hL_eq, hR_swap, switching_fiber_identity]
    by_cases hF : IsEvenComponentIntersect (currentOpenGraph ends m) A
    · simp only [hF, ↓reduceIte]; refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
      have hadd : (fun e ↦ m e - (n₁ e).val) + (fun e ↦ (n₁ e).val) = m := by
        rw [add_comm]; exact hsub_add n₁
      have hs := currentSources_add ends (fun e ↦ m e - (n₁ e).val) (fun e ↦ (n₁ e).val)
      rw [hadd, hm] at hs; dsimp only [fR]
      by_cases h0 : currentSources ends (fun e ↦ (n₁ e).val) = ∅
      · have hAB : currentSources ends (fun e ↦ m e - (n₁ e).val) = symmDiff A B := by
          rw [h0, ← Finset.bot_eq_empty, symmDiff_bot] at hs; exact hs.symm
        have hF' : IsEvenComponentIntersect
            (doubleCurrentOpenGraph ends (fun e ↦ m e - (n₁ e).val) (fun e ↦ (n₁ e).val)) A := by
          rwa [doubleCurrentOpenGraph_def, hadd]
        simp only [h0, hAB, hF', and_self, ↓reduceIte, mul_comm]
      · simp only [h0, false_and, and_false, ↓reduceIte]
    · rw [@ite_eq_zero_of_not _ (Classical.dec _) _ hF]; symm
      refine Finset.sum_eq_zero fun n₁ _ ↦ @ite_eq_zero_of_not _ (Classical.dec _) _ fun h ↦ hF ?_
      have hadd : (fun e ↦ m e - (n₁ e).val) + (fun e ↦ (n₁ e).val) = m := by
        rw [add_comm]; exact hsub_add n₁
      simpa [doubleCurrentOpenGraph_def, hadd] using h.2.2
  · rw [Finset.sum_eq_zero fun n₁ _ ↦ ite_eq_zero_of_not fun ⟨hA, hB⟩ ↦ hm (by
        have hs := currentSources_add ends (fun e ↦ (n₁ e).val) (fun e ↦ m e - (n₁ e).val)
        rwa [hsub_add n₁, hA, hB] at hs),
      Finset.sum_eq_zero fun n₁ _ ↦ @ite_eq_zero_of_not _ (Classical.dec _) _ fun ⟨hAB, h0, _⟩ ↦
        hm (by
          have hs := currentSources_add ends (fun e ↦ (n₁ e).val) (fun e ↦ m e - (n₁ e).val)
          rw [hsub_add n₁, hAB, h0, ← Finset.bot_eq_empty, symmDiff_bot] at hs; exact hs)]

/-- **Probabilistic switching identity**: for ferromagnetic couplings $J \ge 0$ and any
$A, B \subseteq V$,
$$Z_J^A Z_J^B = Z_J^{A \Delta B} Z_J^\emptyset \,
  (\mathbf{P}_J^{A \Delta B} \otimes \mathbf{P}_J^\emptyset)(\mathcal{F}_A).$$ -/
theorem currentPartition_mul_eq_mul_doubleCurrent [Fintype V] [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (A B : Finset V) :
    currentPartition ends J A * currentPartition ends J B =
      currentPartition ends J (symmDiff A B) * currentPartition ends J ∅ *
        ((currentMeasure ends J (symmDiff A B)).prod (currentMeasure ends J ∅)).real
          {p : (E → ℕ) × (E → ℕ) |
            IsEvenComponentIntersect (doubleCurrentOpenGraph ends p.1 p.2) A} := by
  classical
  have hZ0 : 0 < currentPartition ends J ∅ := currentPartition_empty_pos ends hJ
  have _ : IsProbabilityMeasure (currentMeasure ends J ∅) :=
    isProbabilityMeasure_currentMeasure ends hJ hZ0
  rcases eq_or_lt_of_le (currentPartition_nonneg ends hJ (symmDiff A B)) with hZAB0 | hZABpos
  · rw [← hZAB0, zero_mul, zero_mul, switching_lemma ends J A B]
    have hzero : ∀ n : E → ℕ, currentSources ends n = symmDiff A B → currentWeight J n = 0 := by
      intro n hn
      have hle : currentWeight J n ≤ currentPartition ends J (symmDiff A B) := by
        rw [currentPartition_def]
        simpa [hn] using Summable.le_tsum
          (summable_currentWeight_indicator J (fun m ↦ currentSources ends m = symmDiff A B)) n
          fun m _ ↦ by split_ifs <;> [exact currentWeight_nonneg hJ m; exact le_rfl]
      exact le_antisymm (hle.trans_eq hZAB0.symm) (currentWeight_nonneg hJ n)
    exact tsum_eq_zero_of_forall fun p ↦ by
      split_ifs with h <;> [rw [hzero p.1 h.1, zero_mul]; rfl]
  · have _ : IsProbabilityMeasure (currentMeasure ends J (symmDiff A B)) :=
      isProbabilityMeasure_currentMeasure ends hJ hZABpos
    let S : Set ((E → ℕ) × (E → ℕ)) :=
      {p | IsEvenComponentIntersect (doubleCurrentOpenGraph ends p.1 p.2) A}
    let fR : (E → ℕ) × (E → ℕ) → ℝ := fun p ↦
      @ite _ (currentSources ends p.1 = symmDiff A B ∧ currentSources ends p.2 = ∅ ∧
          IsEvenComponentIntersect (doubleCurrentOpenGraph ends p.1 p.2) A)
        (Classical.dec _) (currentWeight J p.1 * currentWeight J p.2) 0
    let Zprod : ℝ := currentPartition ends J (symmDiff A B) * currentPartition ends J ∅
    have hprod_meas :
        ((currentMeasure ends J (symmDiff A B)).prod (currentMeasure ends J ∅)).real S =
        (∑' p, fR p) / Zprod := by
      rw [measureReal_def, Measure.prod_apply MeasurableSet.of_discrete, currentMeasure_def,
        lintegral_sum_measure]
      simp_rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac, currentMeasure_apply_eq_tsum,
        ← ENNReal.tsum_mul_left]
      rw [← tsum_prod (f := fun n₁ n₂ : E → ℕ ↦ ENNReal.ofReal
        ((if currentSources ends n₁ = symmDiff A B then currentWeight J n₁ else 0) /
          currentPartition ends J (symmDiff A B)) *
        (Prod.mk n₁ ⁻¹' S).indicator (fun m ↦ ENNReal.ofReal
          ((if currentSources ends m = ∅ then currentWeight J m else 0) /
            currentPartition ends J ∅)) n₂)]
      have hterm : ∀ p : (E → ℕ) × (E → ℕ),
          ENNReal.ofReal ((if currentSources ends p.1 = symmDiff A B
            then currentWeight J p.1 else 0) / currentPartition ends J (symmDiff A B)) *
          (Prod.mk p.1 ⁻¹' S).indicator (fun m ↦ ENNReal.ofReal
            ((if currentSources ends m = ∅ then currentWeight J m else 0) /
              currentPartition ends J ∅)) p.2 = ENNReal.ofReal (fR p / Zprod) := fun p ↦ by
        dsimp only [fR, Zprod]
        by_cases h1 : currentSources ends p.1 = symmDiff A B <;>
          by_cases h2 : currentSources ends p.2 = ∅ <;>
          by_cases hF : IsEvenComponentIntersect (doubleCurrentOpenGraph ends p.1 p.2) A
        · rw [Set.indicator_of_mem hF]; simp only [h1, h2, hF, and_self, ↓reduceIte]
          rw [← ENNReal.ofReal_mul (div_nonneg (currentWeight_nonneg hJ p.1) hZABpos.le),
            div_mul_div_comm]
        · rw [Set.indicator_of_notMem hF]
          simp only [h1, h2, hF, and_false, ↓reduceIte, mul_zero, zero_div, ENNReal.ofReal_zero]
        all_goals simp [h1, h2]
      have hnn : ∀ p, 0 ≤ fR p / Zprod := fun p ↦
        div_nonneg (by dsimp [fR]; split_ifs <;>
          [exact mul_nonneg (currentWeight_nonneg hJ p.1) (currentWeight_nonneg hJ p.2);
           exact le_rfl]) (mul_pos hZABpos hZ0).le
      have hsumm : Summable fR := Summable.of_norm_bounded (summable_currentWeight_prod_norm J J)
        fun _ ↦ @norm_ite_zero_le _ (Classical.dec _) _
      simp_rw [hterm]
      rw [← ENNReal.ofReal_tsum_of_nonneg hnn (hsumm.div_const _),
        ENNReal.toReal_ofReal (tsum_nonneg hnn), tsum_div_const]
    rw [hprod_meas, mul_div_cancel₀ _ (mul_pos hZABpos hZ0).ne']
    exact switching_lemma ends J A B

end SwitchingLemma

/-! ### Edge-split factorization, parallel-edge merging, parity sums, and decimation -/

section FactorizationAndDecimation

variable {V E E₁ E₂ : Type*}

/-- **Edge-split (domain Markov) factorization**: partitioning edges into $E_1 \oplus E_2$ splits
the partition function as
$$Z_{J_1 \oplus J_2}^A = \sum_{n_1 : E_1 \to \mathbb{N}} w_{J_1}(n_1)\,
  Z_{J_2}^{A \Delta \partial n_1}.$$ -/
theorem currentPartition_sum_split [Fintype V] [Fintype E₁] [Fintype E₂] [DecidableEq V]
    (ends₁ : E₁ → Sym2 V) (ends₂ : E₂ → Sym2 V) (J₁ : E₁ → ℝ) (J₂ : E₂ → ℝ) (A : Finset V) :
    currentPartition (Sum.elim ends₁ ends₂) (Sum.elim J₁ J₂) A =
      ∑' n₁ : E₁ → ℕ, currentWeight J₁ n₁ *
        currentPartition ends₂ J₂ (symmDiff A (currentSources ends₁ n₁)) := by
  classical
  let e : (E₁ ⊕ E₂ → ℕ) ≃ (E₁ → ℕ) × (E₂ → ℕ) := Equiv.sumArrowEquivProdArrow E₁ E₂ ℕ
  have hsrc : ∀ n, currentSources (Sum.elim ends₁ ends₂) n =
      symmDiff (currentSources ends₁ (e n).1) (currentSources ends₂ (e n).2) := fun n ↦ by
    ext x; simp only [mem_currentSources_iff, currentDegree_def, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Finset.mem_symmDiff, e, Equiv.sumArrowEquivProdArrow_apply_fst,
      Equiv.sumArrowEquivProdArrow_apply_snd, Nat.odd_add, ← Nat.not_odd_iff_even]; tauto
  have hwt : ∀ n, currentWeight (Sum.elim J₁ J₂) n =
      currentWeight J₁ (e n).1 * currentWeight J₂ (e n).2 := fun n ↦ by
    simp only [currentWeight_def, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, e,
      Equiv.sumArrowEquivProdArrow_apply_fst, Equiv.sumArrowEquivProdArrow_apply_snd]
  let g : (E₁ → ℕ) × (E₂ → ℕ) → ℝ := fun p ↦
    if currentSources ends₂ p.2 = symmDiff A (currentSources ends₁ p.1)
    then currentWeight J₁ p.1 * currentWeight J₂ p.2 else 0
  rw [currentPartition_def, tsum_congr fun n ↦ (by
    rw [hwt n, hsrc n]
    have hiff : symmDiff (currentSources ends₁ (e n).1) (currentSources ends₂ (e n).2) = A ↔
        currentSources ends₂ (e n).2 = symmDiff A (currentSources ends₁ (e n).1) :=
      ⟨fun h ↦ by simpa [← symmDiff_assoc, symmDiff_comm A] using
          congrArg (symmDiff (currentSources ends₁ (e n).1)) h,
       fun h ↦ by rw [h, symmDiff_comm A, ← symmDiff_assoc, symmDiff_self, bot_symmDiff]⟩
    simp only [g, hiff] : (if currentSources (Sum.elim ends₁ ends₂) n = A
      then currentWeight (Sum.elim J₁ J₂) n else 0) = g (e n)), e.tsum_eq g,
    (Summable.of_norm_bounded (summable_currentWeight_prod_norm J₁ J₂) fun _ ↦
      norm_ite_zero_le _ _).tsum_prod]
  refine tsum_congr fun n₁ ↦ ?_
  rw [currentPartition_def, ← tsum_mul_left]
  exact tsum_congr fun _ ↦ by dsimp [g]; split_ifs <;> ring

/-- **Binomial convolution for parallel edges**: summing `currentWeight J₁ n₁ * currentWeight J₂ n₂`
over all pairs $(n_1, n_2)$ with $n_1 + n_2 = n$ produces `currentWeight (J₁ + J₂) n`. -/
theorem currentWeight_parallel_merge [Fintype E] [DecidableEq E] (J₁ J₂ : E → ℝ) (n : E → ℕ) :
    ∑ n₁ ∈ Finset.univ.pi (fun e : E ↦ Finset.range (n e + 1)),
        currentWeight J₁ (fun e ↦ n₁ e (mem_univ e)) *
          currentWeight J₂ (fun e ↦ n e - n₁ e (mem_univ e)) =
      currentWeight (J₁ + J₂) n := by
  have hprod_sum : ∀ e : E,
      ∑ k ∈ Finset.range (n e + 1),
          ((J₁ e) ^ k / (k ! : ℝ)) * ((J₂ e) ^ (n e - k) / ((n e - k)! : ℝ)) =
        (J₁ e + J₂ e) ^ (n e) / ((n e)! : ℝ) := fun e ↦ by
    rw [add_pow, Finset.sum_div]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hch : ((n e).choose k : ℝ) * (k ! : ℝ) * ((n e - k)! : ℝ) = ((n e)! : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
    linear_combination (J₁ e ^ k * J₂ e ^ (n e - k)) * hch.symm
  rw [currentWeight_def]; simp_rw [Pi.add_apply, ← hprod_sum, Finset.prod_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [currentWeight_def, Finset.prod_mul_distrib]

/-- **Parallel-edge merging for partition functions**: duplicating every edge $e \in E$ into two
parallel copies with couplings $J_1(e), J_2(e)$ equals a single copy with coupling $J_1 + J_2$. -/
theorem currentPartition_parallel_merge [Fintype V] [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) (J₁ J₂ : E → ℝ) (A : Finset V) :
    currentPartition (Sum.elim ends ends) (Sum.elim J₁ J₂) A =
      currentPartition ends (J₁ + J₂) A := by
  have h1 := sum_isingSpinProd_mul_multigraphBoltzmannWeight (Sum.elim ends ends) (Sum.elim J₁ J₂) A
  have h2 := sum_isingSpinProd_mul_multigraphBoltzmannWeight ends (J₁ + J₂) A
  simp_rw [show ∀ σ : V → Bool, multigraphBoltzmannWeight (Sum.elim ends ends) (Sum.elim J₁ J₂) σ =
      multigraphBoltzmannWeight ends (J₁ + J₂) σ from fun σ ↦ by
    simp only [multigraphBoltzmannWeight_def, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.add_apply, add_mul, Finset.sum_add_distrib]] at h1
  exact mul_left_cancel₀ (pow_ne_zero _ two_ne_zero) (h1.symm.trans h2)

/-- Single-edge even-parity series $\sum_{k \text{ even}} x^k / k! = \cosh(x)$. -/
theorem tsum_even_pow_div_factorial_eq_cosh (x : ℝ) :
    ∑' k : ℕ, (if Even k then x ^ k / (k ! : ℝ) else 0) = Real.cosh x := by
  rw [Real.cosh_eq_tsum]; symm
  simpa using Function.Injective.tsum_eq (g := fun n : ℕ ↦ 2 * n)
    (f := fun k : ℕ ↦ if Even k then x ^ k / (k ! : ℝ) else 0)
    (fun _ _ hab ↦ by dsimp only at hab; omega) fun k hk ↦ by
      by_cases he : Even k
      · obtain ⟨n, hn⟩ := he; exact ⟨n, by dsimp only; omega⟩
      · simp [he] at hk

/-- Single-edge odd-parity series $\sum_{k \text{ odd}} x^k / k! = \sinh(x)$. -/
theorem tsum_odd_pow_div_factorial_eq_sinh (x : ℝ) :
    ∑' k : ℕ, (if Odd k then x ^ k / (k ! : ℝ) else 0) = Real.sinh x := by
  rw [Real.sinh_eq_tsum]; symm
  simpa using Function.Injective.tsum_eq (g := fun n : ℕ ↦ 2 * n + 1)
    (f := fun k : ℕ ↦ if Odd k then x ^ k / (k ! : ℝ) else 0)
    (fun _ _ hab ↦ by dsimp only at hab; omega) fun k hk ↦ by
      by_cases ho : Odd k
      · obtain ⟨n, hn⟩ := ho; exact ⟨n, by dsimp only; omega⟩
      · simp [ho] at hk

private def swapZeroAt (k a : ℕ) : ℕ := if a = 0 then 2 * k else if a = 2 * k then 0 else a

private lemma swapZeroAt_invol (k a : ℕ) : swapZeroAt k (swapZeroAt k a) = a := by
  unfold swapZeroAt; split_ifs <;> omega

/-- **Single-edge $+2$ insertion tolerance**: for ferromagnetic couplings $J \ge 0$ and a
distinguished edge $e_0 \in E$,
$$\sum_{\partial n = A,\, n(e_0) = 0} w_J(n) \le \frac{1}{\cosh(J(e_0))} Z_J^A.$$ -/
theorem currentPartition_zero_edge_le_div_cosh [Fintype V] [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (A : Finset V) (e₀ : E) :
    (∑' n : E → ℕ, if currentSources ends n = A ∧ n e₀ = 0 then currentWeight J n else 0) ≤
      currentPartition ends J A / Real.cosh (J e₀) := by
  classical
  rw [le_div_iff₀ (Real.cosh_pos (J e₀)), Real.cosh_eq_tsum]
  let f₀ : (E → ℕ) → ℝ := fun n ↦
    if currentSources ends n = A ∧ n e₀ = 0 then currentWeight J n else 0
  let c : ℕ → ℝ := fun k ↦ (J e₀) ^ (2 * k) / ((2 * k)! : ℝ)
  let g : (E → ℕ) × ℕ → ℝ := fun p ↦
    if currentSources ends p.1 = A ∧ p.1 e₀ = 2 * p.2 then currentWeight J p.1 else 0
  let Φ : (E → ℕ) × ℕ ≃ (E → ℕ) × ℕ :=
    ⟨fun p ↦ (Function.update p.1 e₀ (swapZeroAt p.2 (p.1 e₀)), p.2),
     fun p ↦ (Function.update p.1 e₀ (swapZeroAt p.2 (p.1 e₀)), p.2),
     fun _ ↦ Prod.ext (funext fun e ↦ by by_cases h : e = e₀ <;> simp [h, swapZeroAt_invol]) rfl,
     fun _ ↦ Prod.ext (funext fun e ↦ by by_cases h : e = e₀ <;> simp [h, swapZeroAt_invol]) rfl⟩
  have hgf : ∀ p : (E → ℕ) × ℕ, g (Φ p) = f₀ p.1 * c p.2 := fun ⟨n, k⟩ ↦ by
    dsimp only [g, Φ, f₀, c, Equiv.coe_fn_mk]
    by_cases h0 : n e₀ = 0
    · have hu0 : Function.update n e₀ (swapZeroAt k (n e₀)) e₀ = 2 * k := by simp [h0, swapZeroAt]
      have hsrc : currentSources ends (Function.update n e₀ (swapZeroAt k (n e₀))) =
          currentSources ends n := by
        ext x; simp only [mem_currentSources_iff, currentDegree_def]
        rw [← Finset.add_sum_erase _ _ (mem_univ e₀), ← Finset.add_sum_erase _ _ (mem_univ e₀)]
        have hrest : ∑ e ∈ Finset.univ.erase e₀,
              Function.update n e₀ (swapZeroAt k (n e₀)) e * edgeIncidence x (ends e) =
            ∑ e ∈ Finset.univ.erase e₀, n e * edgeIncidence x (ends e) :=
          Finset.sum_congr rfl fun e he ↦ by simp [(Finset.mem_erase.mp he).1]
        rw [hrest, hu0, h0, zero_mul, zero_add, Nat.odd_add,
          eq_false (Nat.not_odd_iff_even.mpr ((even_two_mul k).mul_right _)), false_iff]
        exact Nat.not_even_iff_odd
      have hwt : currentWeight J (Function.update n e₀ (swapZeroAt k (n e₀))) =
          currentWeight J n * ((J e₀) ^ (2 * k) / ((2 * k)! : ℝ)) := by
        rw [currentWeight_def, currentWeight_def, ← Finset.mul_prod_erase _ _ (mem_univ e₀),
          ← Finset.mul_prod_erase _ _ (mem_univ e₀)]
        have hrest : ∏ e ∈ Finset.univ.erase e₀,
              J e ^ Function.update n e₀ (swapZeroAt k (n e₀)) e /
                ((Function.update n e₀ (swapZeroAt k (n e₀)) e)! : ℝ) =
            ∏ e ∈ Finset.univ.erase e₀, J e ^ n e / ((n e)! : ℝ) :=
          Finset.prod_congr rfl fun e he ↦ by simp [(Finset.mem_erase.mp he).1]
        rw [hrest, hu0, h0, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, mul_comm]
      by_cases hA : currentSources ends n = A
      · simp only [hsrc, hu0, hA, hwt, and_self, ↓reduceIte]; simp [h0]
      · simp only [hsrc, hA, false_and, ↓reduceIte, zero_mul]
    · have hne : Function.update n e₀ (swapZeroAt k (n e₀)) e₀ ≠ 2 * k := by
        rw [Function.update_self]; intro heq
        have h1 := congrArg (swapZeroAt k) heq; rw [swapZeroAt_invol] at h1
        exact h0 (h1.trans (by unfold swapZeroAt; split_ifs <;> omega))
      simp only [h0, hne, and_false, ↓reduceIte, zero_mul]
  have hf₀_summ : Summable fun n ↦ ‖f₀ n‖ := (summable_currentWeight_indicator J _).norm
  have hc_summ : Summable fun k ↦ ‖c k‖ :=
    (summable_pow_div_factorial_norm (J e₀)).comp_injective (fun _ _ h ↦ by omega)
  have hg_summ : Summable g :=
    Φ.summable_iff.mp ((summable_mul_of_summable_norm hf₀_summ hc_summ).congr fun p ↦ (hgf p).symm)
  have hrow_le : ∀ m : E → ℕ, (∑' k : ℕ, g (m, k)) ≤
      if currentSources ends m = A then currentWeight J m else 0 := fun m ↦ by
    by_cases hev : Even (m e₀)
    · obtain ⟨k₀, hk₀⟩ := hev
      rw [tsum_eq_single k₀ (fun k hk ↦ by simp [g, show m e₀ ≠ 2 * k by omega])]
      simp [g, show m e₀ = 2 * k₀ by omega]
    · rw [tsum_eq_zero_of_forall fun k ↦ by
        simp [g, show m e₀ ≠ 2 * k from fun h ↦ hev ⟨k, by omega⟩]]
      split_ifs <;> [exact currentWeight_nonneg hJ m; exact le_rfl]
  change (∑' n, f₀ n) * (∑' k, c k) ≤ currentPartition ends J A
  rw [tsum_mul_tsum_of_summable_norm hf₀_summ hc_summ, tsum_congr fun p ↦ (hgf p).symm,
    Φ.tsum_eq g, hg_summ.tsum_prod, currentPartition_def]
  exact Summable.tsum_le_tsum hrow_le (Summable.of_nonneg_of_le (fun m ↦ tsum_nonneg fun k ↦ by
    dsimp [g]; split_ifs <;> [exact currentWeight_nonneg hJ m; exact le_rfl])
    hrow_le (summable_currentWeight_indicator J _)) (summable_currentWeight_indicator J _)

/-- **Edge-subdivision decimation**: replacing an edge of coupling $t$ between $x$ and $y$ by a
two-edge path $x - z - y$ (with $z = \mathrm{none} \notin A$) of couplings $\xi, \xi$ satisfying
$\tanh(\xi)^2 = \tanh(t)$ multiplies `currentPartition` by $\cosh(\xi)^2 / \cosh(t)$. -/
theorem currentPartition_subdivide_edge [Fintype V] [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) (J : E → ℝ) (x y : V) (t ξ : ℝ)
    (htanh : Real.tanh ξ ^ 2 = Real.tanh t) (A : Finset V) :
    let endsSub : E ⊕ Fin 2 → Sym2 (Option V) :=
      Sum.elim (fun e ↦ (ends e).map some)
        (fun i ↦ if i = 0 then s(some x, none) else s(none, some y))
    let JSub : E ⊕ Fin 2 → ℝ := Sum.elim J (fun _ ↦ ξ)
    let endsOrig : E ⊕ Unit → Sym2 V := Sum.elim ends (fun _ ↦ s(x, y))
    let JOrig : E ⊕ Unit → ℝ := Sum.elim J (fun _ ↦ t)
    currentPartition endsSub JSub (A.image some) =
      (Real.cosh ξ ^ 2 / Real.cosh t) * currentPartition endsOrig JOrig A := by
  classical
  intro endsSub JSub endsOrig JOrig
  have hc_t : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have hdecim : ∀ a b : Bool,
      Real.exp (ξ * isingSpin a + ξ * isingSpin b) +
        Real.exp (-(ξ * isingSpin a) + -(ξ * isingSpin b)) =
      2 * (Real.cosh ξ ^ 2 / Real.cosh t) * Real.exp (t * (isingSpin a * isingSpin b)) := by
    have hsh : Real.sinh ξ ^ 2 * Real.cosh t = Real.cosh ξ ^ 2 * Real.sinh t := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, div_pow] at htanh
      field_simp [(Real.cosh_pos ξ).ne', hc_t] at htanh; linarith
    have h2cosh : ∀ u : ℝ, Real.exp u + Real.exp (-u) = 2 * Real.cosh u := fun u ↦ by
      rw [Real.cosh_eq]; ring
    have h2xi : Real.cosh (2 * ξ) = Real.cosh ξ ^ 2 + Real.sinh ξ ^ 2 := by
      rw [two_mul, Real.cosh_add, sq, sq]
    intro a b; cases a <;> cases b <;>
      simp only [isingSpin_true, isingSpin_false, mul_one, mul_neg, neg_neg, add_neg_cancel,
        neg_add_cancel, Real.exp_zero]
    · rw [show ξ + ξ = 2 * ξ by ring, show -ξ + -ξ = -(2 * ξ) by ring, add_comm, h2cosh (2 * ξ),
        h2xi, ← Real.cosh_add_sinh t]; field_simp [hc_t]; linarith
    · rw [← Real.cosh_sub_sinh t]; field_simp [hc_t]
      linear_combination 2 * Real.cosh t * (Real.cosh_sq_sub_sinh_sq ξ).symm - 2 * hsh
    · rw [← Real.cosh_sub_sinh t]; field_simp [hc_t]
      linear_combination 2 * Real.cosh t * (Real.cosh_sq_sub_sinh_sq ξ).symm - 2 * hsh
    · rw [show -ξ + -ξ = -(2 * ξ) by ring, show ξ + ξ = 2 * ξ by ring, h2cosh (2 * ξ), h2xi,
        ← Real.cosh_add_sinh t]; field_simp [hc_t]; linarith
  let eSpin : (Option V → Bool) ≃ (V → Bool) × Bool :=
    ⟨fun τ ↦ (fun v ↦ τ (some v), τ none), fun p v ↦ v.elim p.2 p.1,
     fun τ ↦ funext fun v ↦ by cases v <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let _ : Fintype (Option V → Bool) := Fintype.ofFinite _
  let _ : Fintype (V → Bool) := Fintype.ofFinite _
  have hL := sum_isingSpinProd_mul_multigraphBoltzmannWeight endsSub JSub (A.image some)
  have hR := sum_isingSpinProd_mul_multigraphBoltzmannWeight endsOrig JOrig A
  have hsum_eq : ∑ τ : Option V → Bool,
        isingSpinProd (A.image some) τ * multigraphBoltzmannWeight endsSub JSub τ =
      2 * (Real.cosh ξ ^ 2 / Real.cosh t) *
        ∑ σ : V → Bool, isingSpinProd A σ * multigraphBoltzmannWeight endsOrig JOrig σ := by
    rw [← eSpin.symm.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hspin : ∀ b : Bool, isingSpinProd (A.image some) (eSpin.symm (σ, b)) =
        isingSpinProd A σ := fun _ ↦ by
      rw [isingSpinProd_def, isingSpinProd_def,
        Finset.prod_image (fun _ _ _ _ h ↦ Option.some_injective V h)]; rfl
    have hbase : ∀ b : Bool,
        ∑ e : E, J e * Sym2.lift ⟨fun u v ↦ isingSpin (eSpin.symm (σ, b) u) *
            isingSpin (eSpin.symm (σ, b) v), fun _ _ ↦ mul_comm _ _⟩ ((ends e).map some) =
        ∑ e : E, J e * Sym2.lift ⟨fun u v ↦ isingSpin (σ u) * isingSpin (σ v),
            fun _ _ ↦ mul_comm _ _⟩ (ends e) := fun _ ↦
      Finset.sum_congr rfl fun e _ ↦ by congr 1; exact Sym2.ind (fun _ _ ↦ rfl) (ends e)
    have hbw : ∀ b : Bool, multigraphBoltzmannWeight endsSub JSub (eSpin.symm (σ, b)) =
        Real.exp (∑ e : E, J e * Sym2.lift ⟨fun u v ↦ isingSpin (σ u) * isingSpin (σ v),
          fun _ _ ↦ mul_comm _ _⟩ (ends e)) *
        Real.exp (ξ * (isingSpin (σ x) * isingSpin b) + ξ * (isingSpin b * isingSpin (σ y))) :=
      fun b ↦ by
        simp only [multigraphBoltzmannWeight_def, endsSub, JSub, Fintype.sum_sum_type,
          Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff,
          Nat.reduceEqDiff, Real.exp_add, hbase b]; rfl
    have hbwO : multigraphBoltzmannWeight endsOrig JOrig σ =
        Real.exp (∑ e : E, J e * Sym2.lift ⟨fun u v ↦ isingSpin (σ u) * isingSpin (σ v),
          fun _ _ ↦ mul_comm _ _⟩ (ends e)) *
        Real.exp (t * (isingSpin (σ x) * isingSpin (σ y))) := by
      simp only [multigraphBoltzmannWeight_def, endsOrig, JOrig, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, Real.exp_add]; rfl
    rw [Fintype.sum_bool, hspin true, hspin false, hbw true, hbw false, hbwO]
    simp only [isingSpin_true, isingSpin_false, mul_one, one_mul, mul_neg, neg_mul]
    rw [← mul_add, ← mul_add, hdecim (σ x) (σ y)]; ring
  change (∑ τ : Option V → Bool, _) = _ at hL; change (∑ σ : V → Bool, _) = _ at hR
  rw [hL, hR, Fintype.card_option, pow_succ] at hsum_eq
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (Fintype.card V) two_ne_zero) two_ne_zero)
    (by linarith [hsum_eq])

end FactorizationAndDecimation

/-! ### Nontrivial `Fin 2` single-edge witnesses and `IsEvenComponentIntersect` witnesses -/

section ConcreteWitnesses

/-- On the single-edge graph on `Fin 2` with coupling $J$, the sourceless partition function equals
$\cosh(J)$. -/
theorem currentPartition_finTwo_single_empty (J : ℝ) :
    currentPartition (fun _ : Unit ↦ s((0 : Fin 2), (1 : Fin 2))) (fun _ ↦ J) ∅ = Real.cosh J := by
  have h := sum_isingSpinProd_mul_multigraphBoltzmannWeight
    (fun _ : Unit ↦ s((0 : Fin 2), (1 : Fin 2))) (fun _ ↦ J) (∅ : Finset (Fin 2))
  let _ : Fintype (Fin 2 → Bool) := Fintype.ofFinite _
  change (∑ σ : Fin 2 → Bool, _) = _ at h
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type] at h
  simp only [Fintype.sum_bool, isingSpinProd_empty, one_mul, multigraphBoltzmannWeight_def,
    Fintype.sum_unique, Sym2.lift_mk, finTwoArrowEquiv_symm_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, isingSpin_true,
    isingSpin_false, mul_one, mul_neg, neg_neg, Fintype.card_fin] at h
  rw [Real.cosh_eq]; linarith

/-- On the single-edge graph on `Fin 2` with coupling $J$, the two-point partition function with
sources $\{0, 1\}$ equals $\sinh(J)$. -/
theorem currentPartition_finTwo_single_pair (J : ℝ) :
    currentPartition (fun _ : Unit ↦ s((0 : Fin 2), (1 : Fin 2))) (fun _ ↦ J) {0, 1} =
      Real.sinh J := by
  have h := sum_isingSpinProd_mul_multigraphBoltzmannWeight
    (fun _ : Unit ↦ s((0 : Fin 2), (1 : Fin 2))) (fun _ ↦ J) ({0, 1} : Finset (Fin 2))
  let _ : Fintype (Fin 2 → Bool) := Fintype.ofFinite _
  change (∑ σ : Fin 2 → Bool, _) = _ at h
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type] at h
  simp only [Fintype.sum_bool, isingSpinProd_def, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1),
    multigraphBoltzmannWeight_def, Fintype.sum_unique, Sym2.lift_mk, finTwoArrowEquiv_symm_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, isingSpin_true,
    isingSpin_false, mul_one, mul_neg, neg_mul, neg_neg, one_mul, Fintype.card_fin] at h
  rw [Real.sinh_eq]; linarith

/-- Concrete `Fin 2` single-edge switching witness verifying `switching_lemma` for
$A = B = \{0, 1\}$. -/
theorem switching_lemma_finTwo_single_witness (J : ℝ) :
    Real.sinh J ^ 2 =
      ∑' p : (Unit → ℕ) × (Unit → ℕ),
        @ite _ (currentSources (fun _ : Unit ↦ s((0 : Fin 2), (1 : Fin 2))) p.1 = ∅ ∧
            currentSources (fun _ : Unit ↦ s((0 : Fin 2), (1 : Fin 2))) p.2 = ∅ ∧
            IsEvenComponentIntersect
              (doubleCurrentOpenGraph (fun _ : Unit ↦ s((0 : Fin 2), (1 : Fin 2))) p.1 p.2)
              {0, 1})
          (Classical.dec _) (currentWeight (fun _ ↦ J) p.1 * currentWeight (fun _ ↦ J) p.2) 0 := by
  have h := switching_lemma (fun _ : Unit ↦ s((0 : Fin 2), (1 : Fin 2))) (fun _ ↦ J)
    ({0, 1} : Finset (Fin 2)) {0, 1}
  rwa [currentPartition_finTwo_single_pair, ← sq, symmDiff_self, Finset.bot_eq_empty] at h

/-- Nontrivial positive witness for `IsEvenComponentIntersect` on `Fin 2`. -/
theorem exists_nontrivial_isEvenComponentIntersect :
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (H : SimpleGraph V) (A : Finset V),
      A.Nonempty ∧ IsEvenComponentIntersect H A :=
  ⟨Fin 2, inferInstance, inferInstance, ⊤, {0, 1}, ⟨0, by simp⟩,
    (isEvenComponentIntersect_pair_iff (⊤ : SimpleGraph (Fin 2)) (by decide)).mpr
      (show (⊤ : SimpleGraph (Fin 2)).Adj 0 1 by decide).reachable⟩

/-- Nontrivial negative witness for `IsEvenComponentIntersect` on `Fin 2`. -/
theorem exists_nontrivial_not_isEvenComponentIntersect :
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (H : SimpleGraph V) (A : Finset V),
      Even A.card ∧ ¬ IsEvenComponentIntersect H A :=
  ⟨Fin 2, inferInstance, inferInstance, ⊥, {0, 1}, by simp, by
    rw [isEvenComponentIntersect_pair_iff (⊥ : SimpleGraph (Fin 2)) (by decide)]
    simp [reachable_bot]⟩

end ConcreteWitnesses

end ProbabilityTheory
