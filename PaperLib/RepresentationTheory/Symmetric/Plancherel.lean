module

public import PaperLib.Combinatorics.Young.LatticeChain
public import PaperLib.RepresentationTheory.FDRep.Semisimple
public import PaperLib.RepresentationTheory.Symmetric.Branching
public import TauCeti.Combinatorics.Young.RSK
public import TauCeti.Probability.Process.MarkovChain

import PaperLib.Probability.MarkovChain.RostShape
import TauCeti.RepresentationTheory.Symmetric.Specht.SingletonSecondRow
import TauCeti.RepresentationTheory.Symmetric.Specht.SumOfSquares

/-!
# Plancherel Measure, RSK Pushforward, Growth Markov Chain, and Normalized Dimension

Representation-theoretic, combinatorial, and probabilistic foundations of the Plancherel measure
on Young diagrams and the Plancherel growth Markov chain on Young's lattice:

1. **Irreducible complex representation bridge**: canonical equivalence between
   `SizedYoungDiagram n` and `TauCeti.SimpleFDRepClasses ℂ (Equiv.Perm (Fin n))`, preserving
   dimensions and giving the Burnside–Wedderburn sum-of-squares identities.
2. **Plancherel weights and discrete probability measure**: $\mu_{\mathrm{Pl}}(\mu) =
   (f^\mu)^2 / |\mu|!$, hook-length formula, scoped discrete measurable space
   `YoungDiagram.Plancherel`, and discrete probability measure `plancherelMeasure n`.
3. **RSK pushforward theorem**: under the uniform distribution on $S_n$, the RSK shape has exact
   Plancherel law and each fixed insertion tableau has probability $f^\mu / n!$.
4. **Plancherel growth Markov chain and Ionescu–Tulcea path law**: transition weights
   $p(\mu, \nu) = f^\nu / ((|\mu| + 1) f^\mu)$, telescoping chain probabilities $f^\mu / |\mu|!$,
   Markov kernel `plancherelKernel`, path law `plancherelPathLaw`, almost-sure infinite tableau
   concentration, exact time-$n$ marginals, and $L^2$/a.e. limit identification.
5. **Vershik–Kerov normalized dimension**: $c(\mu) = (-2 / \sqrt{|\mu|}) \log(f^\mu /
   \sqrt{|\mu|!})$, hook-length and exponential equivalences, interval equivalences, and concrete
   witnesses on `(2, 1)` and `(2)`.

## Main declarations

- `YoungDiagram.sizedYoungDiagramEquivSimpleFDRepClassesℂ`,
  `YoungDiagram.finrank_sizedYoungDiagramEquivSimpleFDRepClassesℂ`,
  `YoungDiagram.sum_sq_standardCount_sized`, `YoungDiagram.sum_sq_finrank_simpleFDRepClassesℂ`.
- `YoungDiagram.plancherelWeight`, `YoungDiagram.plancherelWeightSimpleFDRepℂ`,
  `YoungDiagram.sum_plancherelWeight_sized`, `YoungDiagram.plancherelMeasure`,
  `YoungDiagram.plancherelMeasure_singleton`, `YoungDiagram.integral_plancherelMeasure`.
- `YoungDiagram.rskShape`, `YoungDiagram.rskLeftPair`, `YoungDiagram.card_filter_rskShape_eq`,
  `YoungDiagram.rskShape_uniform_prob_eq_plancherelWeight`,
  `YoungDiagram.rskLeftTableau_uniform_prob_eq`, `YoungDiagram.rsk_expectation_eq_plancherel`.
- `YoungDiagram.plancherelTransition`, `YoungDiagram.sum_addables_plancherelTransition_eq_one`,
  `YoungDiagram.sum_sized_plancherelTransition_eq_one`,
  `YoungDiagram.sum_plancherelWeight_mul_plancherelTransition`, `YoungDiagram.plancherelChainProb`,
  `YoungDiagram.plancherelChainProb_eq`,
  `YoungDiagram.sum_plancherelChainProb_eq_plancherelWeight`.
- `YoungDiagram.plancherelKernel`, `YoungDiagram.plancherelKernel_apply_singleton`,
  `YoungDiagram.plancherelPathLaw`, `YoungDiagram.plancherelPathLaw_ae_infiniteTableau`,
  `YoungDiagram.plancherelPathLaw_map_prefix_apply_singleton`,
  `YoungDiagram.plancherelPathLaw_eval_singleton`, `YoungDiagram.plancherelPathLaw_map_eval_eq`,
  `YoungDiagram.integral_plancherelPathLaw_eval`,
  `YoungDiagram.eq_of_tendsto_ae_plancherelPathLaw_of_tendsto_secondMoment`.
- `YoungDiagram.normalizedDim`, `YoungDiagram.normalizedDim_eq_of_prod_hookLength`,
  `YoungDiagram.standardCount_eq_exp_normalizedDim`,
  `YoungDiagram.plancherelWeight_eq_exp_normalizedDim`, `YoungDiagram.normalizedDim_mem_Ioo_iff`,
  `YoungDiagram.normalizedDim_mem_Icc_iff`,
  `YoungDiagram.plancherelWeight_singletonSecondRow_one`,
  `YoungDiagram.normalizedDim_indiscrete_two`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Nat Topology ENNReal

namespace YoungDiagram

/-! ### Irreducible Complex Representation Bridge -/

/-- Canonical equivalence between sized Young diagrams of cardinality `n` and isomorphism classes
of simple complex representations of `Equiv.Perm (Fin n)`. -/
noncomputable def sizedYoungDiagramEquivSimpleFDRepClassesℂ (n : ℕ) :
    SizedYoungDiagram n ≃ TauCeti.SimpleFDRepClasses ℂ (Equiv.Perm (Fin n)) :=
  (sizedYoungDiagramEquivPartition n).trans (TauCeti.partitionEquivSimpleFDRepClassesℂ n)

/-- Defining equation for `YoungDiagram.sizedYoungDiagramEquivSimpleFDRepClassesℂ`. -/
theorem sizedYoungDiagramEquivSimpleFDRepClassesℂ_def (n : ℕ) :
    sizedYoungDiagramEquivSimpleFDRepClassesℂ n =
      (sizedYoungDiagramEquivPartition n).trans (TauCeti.partitionEquivSimpleFDRepClassesℂ n) :=
  (rfl)

@[grind =]
theorem sizedYoungDiagramEquivSimpleFDRepClassesℂ_apply {n : ℕ} (μ : SizedYoungDiagram n) :
    sizedYoungDiagramEquivSimpleFDRepClassesℂ n μ =
      TauCeti.SimpleFDRepClasses.mk (TauCeti.spechtModuleℂ (μ.val.toPartition μ.property)) := by
  rw [sizedYoungDiagramEquivSimpleFDRepClassesℂ_def, Equiv.trans_apply,
    sizedYoungDiagramEquivPartition_apply, TauCeti.partitionEquivSimpleFDRepClassesℂ_apply,
    TauCeti.spechtModuleℂFDRepClass_def]

@[simp, grind =]
theorem sizedYoungDiagramEquivSimpleFDRepClassesℂ_symm_mk_spechtModuleℂ {n : ℕ}
    (p : n.Partition) :
    (sizedYoungDiagramEquivSimpleFDRepClassesℂ n).symm
        (TauCeti.SimpleFDRepClasses.mk (TauCeti.spechtModuleℂ p)) =
      ⟨ofPartition p, card_ofPartition p⟩ := by
  rw [sizedYoungDiagramEquivSimpleFDRepClassesℂ_def, Equiv.symm_trans_apply,
    TauCeti.partitionEquivSimpleFDRepClassesℂ_symm_mk_spechtModuleℂ,
    sizedYoungDiagramEquivPartition_symm_apply]

/-- The vector-space dimension of the simple `FDRep ℂ Sₙ` class corresponding to a sized Young
diagram `μ` equals `TauCeti.standardCount μ.1`. -/
@[simp, grind =]
theorem finrank_sizedYoungDiagramEquivSimpleFDRepClassesℂ {n : ℕ} (μ : SizedYoungDiagram n) :
    (sizedYoungDiagramEquivSimpleFDRepClassesℂ n μ).finrank = TauCeti.standardCount μ.val := by
  rw [sizedYoungDiagramEquivSimpleFDRepClassesℂ_apply, TauCeti.SimpleFDRepClasses.finrank_mk,
    TauCeti.finrank_spechtModuleℂ, TauCeti.finrank_spechtModule, ofPartition_toPartition]

/-- Dimension of any simple `FDRep ℂ Sₙ` class expressed via its inverse sized Young diagram. -/
theorem finrank_eq_standardCount_symm {n : ℕ}
    (χ : TauCeti.SimpleFDRepClasses ℂ (Equiv.Perm (Fin n))) :
    χ.finrank =
      TauCeti.standardCount ((sizedYoungDiagramEquivSimpleFDRepClassesℂ n).symm χ).val := by
  simpa only [Equiv.apply_symm_apply] using
    finrank_sizedYoungDiagramEquivSimpleFDRepClassesℂ
      ((sizedYoungDiagramEquivSimpleFDRepClassesℂ n).symm χ)

/-- **Sum-of-squares identity on sized Young diagrams**: $\sum_{|\mu| = n} (f^\mu)^2 = n!$. -/
theorem sum_sq_standardCount_sized (n : ℕ) :
    ∑ μ : SizedYoungDiagram n, TauCeti.standardCount μ.val ^ 2 = n ! := by
  rw [← TauCeti.sum_sq_standardCount n]
  exact Fintype.sum_equiv (sizedYoungDiagramEquivPartition n) _ _ fun μ ↦ by
    rw [sizedYoungDiagramEquivPartition_apply, ofPartition_toPartition]

/-- **Burnside–Wedderburn sum-of-squares identity on `SimpleFDRepClasses ℂ Sₙ`**:
$\sum_{\chi} (\dim_{\mathbb{C}} \chi)^2 = n!$. -/
theorem sum_sq_finrank_simpleFDRepClassesℂ (n : ℕ)
    [Fintype (TauCeti.SimpleFDRepClasses ℂ (Equiv.Perm (Fin n)))] :
    ∑ χ : TauCeti.SimpleFDRepClasses ℂ (Equiv.Perm (Fin n)), χ.finrank ^ 2 = n ! := by
  rw [← sum_sq_standardCount_sized n]
  exact Fintype.sum_equiv (sizedYoungDiagramEquivSimpleFDRepClassesℂ n).symm _ _ fun χ ↦ by
    rw [finrank_eq_standardCount_symm]

/-! ### Plancherel Weights and Discrete Probability Measure -/

/-- The **Plancherel weight** of a Young diagram `μ`:
$\mu_{\mathrm{Pl}}(\mu) = (f^\mu)^2 / |\mu|!$. -/
noncomputable def plancherelWeight (μ : YoungDiagram) : ℝ :=
  (TauCeti.standardCount μ : ℝ) ^ 2 / (μ.card ! : ℝ)

/-- Defining equation for `YoungDiagram.plancherelWeight`. -/
theorem plancherelWeight_def (μ : YoungDiagram) :
    plancherelWeight μ = (TauCeti.standardCount μ : ℝ) ^ 2 / (μ.card ! : ℝ) :=
  (rfl)

/-- Every Young diagram has strictly positive Plancherel weight. -/
theorem plancherelWeight_pos (μ : YoungDiagram) : 0 < plancherelWeight μ := by
  have hf : (0 : ℝ) < TauCeti.standardCount μ := Nat.cast_pos.mpr (TauCeti.standardCount_pos μ)
  have hfac : (0 : ℝ) < μ.card ! := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [plancherelWeight_def]; positivity

/-- Every Young diagram has nonnegative Plancherel weight. -/
theorem plancherelWeight_nonneg (μ : YoungDiagram) : 0 ≤ plancherelWeight μ :=
  (plancherelWeight_pos μ).le

/-- Every Young diagram has Plancherel weight at most `1`. -/
theorem plancherelWeight_le_one (μ : YoungDiagram) : plancherelWeight μ ≤ 1 := by
  rw [plancherelWeight_def, div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos _))]
  exact_mod_cast TauCeti.standardCount_sq_le_factorial μ

/-- Transposing a Young diagram preserves its Plancherel weight. -/
@[simp, grind =]
theorem plancherelWeight_transpose (μ : YoungDiagram) :
    plancherelWeight μ.transpose = plancherelWeight μ := by
  rw [plancherelWeight_def, plancherelWeight_def, TauCeti.standardCount_transpose, card_transpose]

/-- The empty Young diagram has Plancherel weight `1`. -/
@[simp, grind =]
theorem plancherelWeight_bot : plancherelWeight ⊥ = 1 := by
  have hcard : (⊥ : YoungDiagram).card = 0 := by simp [YoungDiagram.card]
  have hcount : TauCeti.standardCount ⊥ = 1 :=
    TauCeti.standardCount_eq_one_of_colLen_le_one (by simp)
  rw [plancherelWeight_def, hcard, hcount]; norm_num

/-- **Hook-length formula for Plancherel weight**:
$\mu_{\mathrm{Pl}}(\mu) = |\mu|! / \bigl(\prod_{c \in \mu} h_\mu(c)\bigr)^2$. -/
theorem plancherelWeight_eq_factorial_div_prod_hookLength_sq (μ : YoungDiagram) :
    plancherelWeight μ =
      (μ.card ! : ℝ) / (∏ c ∈ μ.cells, (μ.hookLength c : ℝ)) ^ 2 := by
  rw [plancherelWeight_def, TauCeti.cast_standardCount_eq_factorial_div_prod_hookLength (K := ℝ)]
  have hfac : (μ.card ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hprod : (∏ c ∈ μ.cells, (μ.hookLength c : ℝ)) ≠ 0 := by
    rw [← Nat.cast_prod]; exact Nat.cast_ne_zero.mpr μ.prod_hookLength_pos.ne'
  field_simp

/-- **Plancherel weights sum to `1`** over all Young diagrams of fixed size `n`. -/
theorem sum_plancherelWeight_sized (n : ℕ) :
    ∑ μ : SizedYoungDiagram n, plancherelWeight μ.val = 1 := by
  have hterm : ∀ μ : SizedYoungDiagram n,
      plancherelWeight μ.val = (TauCeti.standardCount μ.val : ℝ) ^ 2 / (n ! : ℝ) := fun μ ↦ by
    rw [plancherelWeight_def, μ.property]
  simp_rw [hterm, ← Finset.sum_div]
  have hsum :
      (∑ μ : SizedYoungDiagram n, (TauCeti.standardCount μ.val : ℝ) ^ 2) = (n ! : ℝ) := by
    exact_mod_cast sum_sq_standardCount_sized n
  rw [hsum, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- The Plancherel weight on isomorphism classes of simple complex representations of `Sₙ`:
$\chi \mapsto (\dim_{\mathbb{C}} \chi)^2 / n!$. -/
noncomputable def plancherelWeightSimpleFDRepℂ {n : ℕ}
    (χ : TauCeti.SimpleFDRepClasses ℂ (Equiv.Perm (Fin n))) : ℝ :=
  (χ.finrank : ℝ) ^ 2 / (n ! : ℝ)

/-- Defining equation for `YoungDiagram.plancherelWeightSimpleFDRepℂ`. -/
theorem plancherelWeightSimpleFDRepℂ_def {n : ℕ}
    (χ : TauCeti.SimpleFDRepClasses ℂ (Equiv.Perm (Fin n))) :
    plancherelWeightSimpleFDRepℂ χ = (χ.finrank : ℝ) ^ 2 / (n ! : ℝ) := (rfl)

/-- Under `sizedYoungDiagramEquivSimpleFDRepClassesℂ`, the representation-theoretic and
diagram-theoretic Plancherel weights agree. -/
@[simp, grind =]
theorem plancherelWeightSimpleFDRepℂ_sizedYoungDiagramEquiv {n : ℕ} (μ : SizedYoungDiagram n) :
    plancherelWeightSimpleFDRepℂ (sizedYoungDiagramEquivSimpleFDRepClassesℂ n μ) =
      plancherelWeight μ.val := by
  rw [plancherelWeightSimpleFDRepℂ_def, finrank_sizedYoungDiagramEquivSimpleFDRepClassesℂ,
    plancherelWeight_def, μ.property]

/-- The Plancherel weights on `SimpleFDRepClasses ℂ (Equiv.Perm (Fin n))` sum to `1`. -/
theorem sum_plancherelWeightSimpleFDRepℂ (n : ℕ)
    [Fintype (TauCeti.SimpleFDRepClasses ℂ (Equiv.Perm (Fin n)))] :
    ∑ χ : TauCeti.SimpleFDRepClasses ℂ (Equiv.Perm (Fin n)),
      plancherelWeightSimpleFDRepℂ χ = 1 := by
  rw [← sum_plancherelWeight_sized n]
  exact (Fintype.sum_equiv (sizedYoungDiagramEquivSimpleFDRepClassesℂ n) _ _ fun μ ↦
    (plancherelWeightSimpleFDRepℂ_sizedYoungDiagramEquiv μ).symm).symm

namespace Plancherel

/-- Discrete measurable space on `YoungDiagram`, scoped to `YoungDiagram.Plancherel` to avoid
global orphan instances on Mathlib's `YoungDiagram`. -/
scoped instance instMeasurableSpace : MeasurableSpace YoungDiagram := ⊤

/-- Under `YoungDiagram.Plancherel`, every subset of `YoungDiagram` is measurable. -/
scoped instance instDiscreteMeasurableSpace : DiscreteMeasurableSpace YoungDiagram :=
  ⟨fun _ ↦ trivial⟩

/-- Countability of `YoungDiagram` via its row-length list equivalence, scoped to
`YoungDiagram.Plancherel`. -/
scoped instance instCountable : Countable YoungDiagram :=
  Countable.of_equiv _ equivListRowLens.symm

end Plancherel

open scoped YoungDiagram.Plancherel

/-- The **discrete Plancherel probability measure** on `SizedYoungDiagram n`, assigning mass
`ENNReal.ofReal (plancherelWeight μ.1)` to each `μ : SizedYoungDiagram n`. -/
noncomputable def plancherelMeasure (n : ℕ) : Measure (SizedYoungDiagram n) :=
  Measure.sum fun μ : SizedYoungDiagram n ↦
    ENNReal.ofReal (plancherelWeight μ.val) • Measure.dirac μ

/-- Defining equation for `YoungDiagram.plancherelMeasure`. -/
theorem plancherelMeasure_def (n : ℕ) :
    plancherelMeasure n = Measure.sum fun μ : SizedYoungDiagram n ↦
      ENNReal.ofReal (plancherelWeight μ.val) • Measure.dirac μ := (rfl)

/-- `YoungDiagram.plancherelMeasure n` is a probability measure on `SizedYoungDiagram n`. -/
instance instIsProbabilityMeasurePlancherelMeasure (n : ℕ) :
    IsProbabilityMeasure (plancherelMeasure n) :=
  HasSum.isProbabilityMeasure_sum_dirac (fun μ ↦ plancherelWeight_nonneg μ.val)
    (sum_plancherelWeight_sized n ▸ hasSum_fintype fun μ : SizedYoungDiagram n ↦
      plancherelWeight μ.val)

/-- The Plancherel measure of a singleton `{μ}` is `ENNReal.ofReal (plancherelWeight μ.1)`. -/
@[simp, grind =]
theorem plancherelMeasure_singleton {n : ℕ} (μ : SizedYoungDiagram n) :
    plancherelMeasure n {μ} = ENNReal.ofReal (plancherelWeight μ.val) := by
  rw [plancherelMeasure_def, Measure.sum_apply _ (measurableSet_singleton μ), tsum_fintype,
    Finset.sum_eq_single μ]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton μ)]
  · intro ν _ hne; simp [Measure.dirac_apply' _ (measurableSet_singleton μ), hne]
  · exact fun h ↦ absurd (Finset.mem_univ μ) h

/-- The real-valued Plancherel measure of `{μ}` is `plancherelWeight μ.1`. -/
@[simp, grind =]
theorem plancherelMeasure_real_singleton {n : ℕ} (μ : SizedYoungDiagram n) :
    (plancherelMeasure n).real {μ} = plancherelWeight μ.val := by
  rw [measureReal_def, plancherelMeasure_singleton,
    ENNReal.toReal_ofReal (plancherelWeight_nonneg μ.val)]

/-- Every real-valued function on `SizedYoungDiagram n` is integrable against
`plancherelMeasure n`. -/
theorem integrable_plancherelMeasure {n : ℕ} (f : SizedYoungDiagram n → ℝ) :
    Integrable f (plancherelMeasure n) :=
  integrable_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top) (hasSum_fintype _).summable

/-- **Bochner integration against `plancherelMeasure n`**:
$\int f\,\mathrm{d}\mu_{\mathrm{Pl}}^{(n)} = \sum_{|\mu| = n} \mu_{\mathrm{Pl}}(\mu)\,f(\mu)$. -/
theorem integral_plancherelMeasure {n : ℕ} (f : SizedYoungDiagram n → ℝ) :
    ∫ μ, f μ ∂plancherelMeasure n =
      ∑ μ : SizedYoungDiagram n, plancherelWeight μ.val * f μ := by
  rw [plancherelMeasure_def, integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top), tsum_fintype]
  exact Finset.sum_congr rfl fun μ _ ↦ by
    rw [ENNReal.toReal_ofReal (plancherelWeight_nonneg μ.val), smul_eq_mul]

/-! ### Robinson–Schensted Pushforward Theorem -/

/-- The sized Young diagram shape produced by `TauCeti.rsk n` on `σ : Equiv.Perm (Fin n)`. -/
noncomputable def rskShape (n : ℕ) (σ : Equiv.Perm (Fin n)) : SizedYoungDiagram n :=
  ⟨ofPartition (TauCeti.rsk n σ).1, card_ofPartition (TauCeti.rsk n σ).1⟩

/-- Defining equation for `YoungDiagram.rskShape`. -/
theorem rskShape_def (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    rskShape n σ =
      ⟨ofPartition (TauCeti.rsk n σ).1, card_ofPartition (TauCeti.rsk n σ).1⟩ := (rfl)

@[simp, grind =]
theorem rskShape_val (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (rskShape n σ).val = ofPartition (TauCeti.rsk n σ).1 := (rfl)

/-- The shape-and-insertion-tableau pair `(rskShape n σ, P(σ))` produced by `TauCeti.rsk n`. -/
noncomputable def rskLeftPair (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Σ μ : SizedYoungDiagram n, TauCeti.StandardYoungTableau μ.val :=
  ⟨rskShape n σ, (TauCeti.rsk n σ).2.1⟩

/-- Defining equation for `YoungDiagram.rskLeftPair`. -/
theorem rskLeftPair_def (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    rskLeftPair n σ = ⟨rskShape n σ, (TauCeti.rsk n σ).2.1⟩ := (rfl)

private theorem rskShape_eq_iff (n : ℕ) (σ : Equiv.Perm (Fin n)) (μ : SizedYoungDiagram n) :
    rskShape n σ = μ ↔ (TauCeti.rsk n σ).1 = sizedYoungDiagramEquivPartition n μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ Subtype.ext ?_⟩
  · rw [sizedYoungDiagramEquivPartition_apply]
    exact ofPartition_injective ((congrArg Subtype.val h).trans
        (ofPartition_toPartition μ.property).symm)
  · rw [rskShape_val, h, sizedYoungDiagramEquivPartition_apply, ofPartition_toPartition]

/-- The number of permutations in `Sₙ` with RSK shape `μ` equals `(f^μ)^2`. -/
theorem card_filter_rskShape_eq (n : ℕ) (μ : SizedYoungDiagram n) :
    Nat.card { σ : Equiv.Perm (Fin n) // rskShape n σ = μ } =
      TauCeti.standardCount μ.val ^ 2 := by
  let p : n.Partition := sizedYoungDiagramEquivPartition n μ
  have hp : ofPartition p = μ.val := by
    rw [show p = μ.val.toPartition μ.property from sizedYoungDiagramEquivPartition_apply μ,
      ofPartition_toPartition]
  let e1 := Equiv.subtypeEquiv (TauCeti.rsk n) (p := fun σ ↦ rskShape n σ = μ)
    (q := fun x ↦ x.1 = p) fun σ ↦ rskShape_eq_iff n σ μ
  let e2 : { x : Σ q : n.Partition, TauCeti.StandardYoungTableau (ofPartition q) ×
      TauCeti.StandardYoungTableau (ofPartition q) // x.1 = p } ≃
      TauCeti.StandardYoungTableau (ofPartition p) ×
        TauCeti.StandardYoungTableau (ofPartition p) :=
    { toFun := fun x ↦ x.property ▸ x.val.2
      invFun := fun pq ↦ ⟨⟨p, pq⟩, rfl⟩
      left_inv := fun ⟨⟨_, _⟩, hq⟩ ↦ by dsimp only at hq; subst hq; rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr (e1.trans e2), Nat.card_eq_fintype_card, Fintype.card_prod, hp,
    ← TauCeti.standardCount_def, sq]

/-- **RSK pushforward theorem**: under the uniform law on `Sₙ`, the RSK shape `rskShape n` has
exact Plancherel distribution $\mu_{\mathrm{Pl}}(\mu) = (f^\mu)^2 / n!$. -/
theorem rskShape_uniform_prob_eq_plancherelWeight (n : ℕ) (μ : SizedYoungDiagram n) :
    (Nat.card { σ : Equiv.Perm (Fin n) // rskShape n σ = μ } : ℝ) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
      plancherelWeight μ.val := by
  rw [card_filter_rskShape_eq, Fintype.card_perm, Fintype.card_fin, plancherelWeight_def,
      μ.property]
  push_cast; rfl

private theorem card_rskLeftPair_ofPartition (n : ℕ) (p : n.Partition)
    (P : TauCeti.StandardYoungTableau (ofPartition p)) :
    Nat.card { σ : Equiv.Perm (Fin n) //
        rskLeftPair n σ = ⟨⟨ofPartition p, card_ofPartition p⟩, P⟩ } =
      TauCeti.standardCount (ofPartition p) := by
  let μ : SizedYoungDiagram n := ⟨ofPartition p, card_ofPartition p⟩
  let e1 := Equiv.subtypeEquiv (TauCeti.rsk n) (p := fun σ ↦ rskLeftPair n σ = ⟨μ, P⟩)
    (q := fun x ↦ (⟨⟨ofPartition x.1, card_ofPartition x.1⟩, x.2.1⟩ :
      Σ ν : SizedYoungDiagram n, TauCeti.StandardYoungTableau ν.val) = ⟨μ, P⟩)
    fun _ ↦ Iff.rfl
  let e2 : { x : Σ q : n.Partition, TauCeti.StandardYoungTableau (ofPartition q) ×
      TauCeti.StandardYoungTableau (ofPartition q) //
      (⟨⟨ofPartition x.1, card_ofPartition x.1⟩, x.2.1⟩ :
        Σ ν : SizedYoungDiagram n, TauCeti.StandardYoungTableau ν.val) = ⟨μ, P⟩ } ≃
      TauCeti.StandardYoungTableau (ofPartition p) :=
    { toFun := fun ⟨⟨_, _, Q₀⟩, h⟩ ↦
        (ofPartition_injective (congrArg (fun z ↦ z.1.val) h)) ▸ Q₀
      invFun := fun Q ↦ ⟨⟨p, P, Q⟩, rfl⟩
      left_inv := fun ⟨⟨_, _, _⟩, h⟩ ↦ by
        have hq := ofPartition_injective (congrArg (fun z ↦ z.1.val) h)
        subst hq; cases eq_of_heq (Sigma.mk.inj h).2; rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr (e1.trans e2), Nat.card_eq_fintype_card, TauCeti.standardCount_def]

/-- For any fixed shape `μ` and standard Young tableau `P` of shape `μ.1`, the number of
permutations in `Sₙ` with RSK insertion tableau `P` is `TauCeti.standardCount μ.1`. -/
theorem card_rskLeftPair_eq (n : ℕ) (μ : SizedYoungDiagram n)
    (P : TauCeti.StandardYoungTableau μ.val) :
    Nat.card { σ : Equiv.Perm (Fin n) // rskLeftPair n σ = ⟨μ, P⟩ } =
      TauCeti.standardCount μ.val := by
  rcases μ with ⟨d, hd⟩
  obtain ⟨p, hp⟩ : ∃ p : n.Partition,
      (⟨ofPartition p, card_ofPartition p⟩ : SizedYoungDiagram n) = ⟨d, hd⟩ :=
    ⟨d.toPartition hd, Subtype.ext (ofPartition_toPartition hd)⟩
  cases hp; exact card_rskLeftPair_ofPartition n p P

/-- **Uniform RSK insertion-tableau probability**: each fixed standard Young tableau `P` of shape
`μ` arises as the RSK insertion tableau of a uniformly random permutation in `Sₙ` with mass
$f^\mu / n!$. -/
theorem rskLeftTableau_uniform_prob_eq (n : ℕ) (μ : SizedYoungDiagram n)
    (P : TauCeti.StandardYoungTableau μ.val) :
    (Nat.card { σ : Equiv.Perm (Fin n) // rskLeftPair n σ = ⟨μ, P⟩ } : ℝ) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
      (TauCeti.standardCount μ.val : ℝ) / (n ! : ℝ) := by
  rw [card_rskLeftPair_eq, Fintype.card_perm, Fintype.card_fin]

/-- **RSK expectation identity**: averaging any shape observable `f` uniformly over `Sₙ` gives
its Plancherel expectation $\sum_{|\mu| = n} \mu_{\mathrm{Pl}}(\mu)\,f(\mu)$. -/
theorem rsk_expectation_eq_plancherel (n : ℕ) (f : SizedYoungDiagram n → ℝ) :
    (∑ σ : Equiv.Perm (Fin n), f (rskShape n σ)) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
      ∑ μ : SizedYoungDiagram n, plancherelWeight μ.val * f μ := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := rskShape n) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _), Finset.sum_div]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hconst : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ rskShape n σ = μ),
      f (rskShape n σ) =
      (Nat.card { σ : Equiv.Perm (Fin n) // rskShape n σ = μ } : ℝ) * f μ := by
    rw [Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2],
      Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hconst, mul_div_right_comm, rskShape_uniform_prob_eq_plancherelWeight]

/-! ### Plancherel Growth Transition Probabilities and Lattice Chains -/

/-- **Addable-cell degree recurrence on Young diagrams**:
$(|\mu| + 1) f^\mu = \sum_{c \in \mathcal{A}(\mu)} f^{\mu \cup \{c\}}$. -/
theorem mul_standardCount_eq_sum_addables (μ : YoungDiagram) :
    (μ.card + 1) * TauCeti.standardCount μ =
      ∑ c ∈ μ.addables, TauCeti.standardCount (μ.addCell c) := by
  have h := TauCeti.mul_finrank_spechtModule_eq_sum_addables (TauCeti.shapePartition μ)
  rw [TauCeti.finrank_spechtModule] at h
  have h_sum : ∑ c ∈ (ofPartition (TauCeti.shapePartition μ)).addables.attach,
        Module.finrank ℚ (TauCeti.spechtModule (R := ℚ)
          (mem_addables.mp c.property).addCellPartition) =
      ∑ c ∈ (ofPartition (TauCeti.shapePartition μ)).addables,
        TauCeti.standardCount ((ofPartition (TauCeti.shapePartition μ)).addCell c) := by
    rw [← Finset.sum_attach (ofPartition (TauCeti.shapePartition μ)).addables]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [TauCeti.finrank_spechtModule, ofPartition_addCellPartition]
  rw [h_sum] at h
  simpa only [TauCeti.ofPartition_shapePartition] using h

/-- **Corner degree recurrence on sized Young diagrams**: for `ν` of size `n + 1`,
$f^\nu = \sum_{|\mu| = n,\, \mu \subseteq \nu} f^\mu$. -/
theorem standardCount_eq_sum_sized_le {n : ℕ} (ν : SizedYoungDiagram (n + 1)) :
    TauCeti.standardCount ν.val =
      ∑ μ : SizedYoungDiagram n, if μ.val ≤ ν.val then TauCeti.standardCount μ.val else 0 := by
  have h := TauCeti.finrank_spechtModule_eq_sum_le (sizedYoungDiagramEquivPartition (n + 1) ν)
  rw [TauCeti.finrank_spechtModule, sizedYoungDiagramEquivPartition_apply,
    ofPartition_toPartition, Finset.sum_filter] at h
  rw [h]
  exact (Fintype.sum_equiv (sizedYoungDiagramEquivPartition n) _ _ fun μ ↦ by
    rw [sizedYoungDiagramEquivPartition_apply, TauCeti.finrank_spechtModule,
      ofPartition_toPartition]).symm

/-- One-step **Plancherel growth transition probability** from `μ` to `ν`:
$p(\mu, \nu) = f^\nu / ((|\mu| + 1) f^\mu)$ if $\mu \subseteq \nu$ and $|\nu| = |\mu| + 1$, and
$0$ otherwise. -/
noncomputable def plancherelTransition (μ ν : YoungDiagram) : ℝ :=
  if μ ≤ ν ∧ ν.card = μ.card + 1 then
    (TauCeti.standardCount ν : ℝ) /
      (((μ.card + 1 : ℕ) : ℝ) * (TauCeti.standardCount μ : ℝ))
  else 0

/-- Defining equation for `YoungDiagram.plancherelTransition`. -/
theorem plancherelTransition_def (μ ν : YoungDiagram) :
    plancherelTransition μ ν =
      if μ ≤ ν ∧ ν.card = μ.card + 1 then
        (TauCeti.standardCount ν : ℝ) /
          (((μ.card + 1 : ℕ) : ℝ) * (TauCeti.standardCount μ : ℝ))
      else 0 := (rfl)

/-- Every Plancherel transition probability is nonnegative. -/
theorem plancherelTransition_nonneg (μ ν : YoungDiagram) : 0 ≤ plancherelTransition μ ν := by
  rw [plancherelTransition_def]; split_ifs <;> positivity

/-- Outside upper covers in Young's lattice, `plancherelTransition μ ν` vanishes. -/
theorem plancherelTransition_eq_zero_of_not_cover {μ ν : YoungDiagram}
    (h : ¬ (μ ≤ ν ∧ ν.card = μ.card + 1)) : plancherelTransition μ ν = 0 := by
  rw [plancherelTransition_def, ite_eq_right h]

/-- Evaluating `plancherelTransition` at an addable cell step `μ ↦ μ.addCell c`. -/
@[simp, grind =]
theorem plancherelTransition_addCell {μ : YoungDiagram} {c : ℕ × ℕ} (hc : μ.IsAddable c) :
    plancherelTransition μ (μ.addCell c) =
      (TauCeti.standardCount (μ.addCell c) : ℝ) /
        (((μ.card + 1 : ℕ) : ℝ) * (TauCeti.standardCount μ : ℝ)) := by
  rw [plancherelTransition_def, ite_eq_left ⟨le_addCell μ c, hc.card_addCell⟩]

/-- **Stochasticity over addable cells**: the outgoing Plancherel transition probabilities from any
Young diagram `μ` sum to `1`. -/
theorem sum_addables_plancherelTransition_eq_one (μ : YoungDiagram) :
    ∑ c ∈ μ.addables, plancherelTransition μ (μ.addCell c) = 1 := by
  have hcongr : ∑ c ∈ μ.addables, plancherelTransition μ (μ.addCell c) =
      (∑ c ∈ μ.addables, (TauCeti.standardCount (μ.addCell c) : ℝ)) /
        (((μ.card + 1 : ℕ) : ℝ) * (TauCeti.standardCount μ : ℝ)) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun c hc ↦ plancherelTransition_addCell (mem_addables.mp hc)
  have hsum : (∑ c ∈ μ.addables, (TauCeti.standardCount (μ.addCell c) : ℝ)) =
      (((μ.card + 1 : ℕ) : ℝ) * (TauCeti.standardCount μ : ℝ)) := by
    exact_mod_cast (mul_standardCount_eq_sum_addables μ).symm
  have hden : (((μ.card + 1 : ℕ) : ℝ) * (TauCeti.standardCount μ : ℝ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
      (Nat.cast_ne_zero.mpr (TauCeti.standardCount_ne_zero μ))
  rw [hcongr, hsum, div_self hden]

/-- **Stochasticity over sized Young diagrams**: for any `μ : SizedYoungDiagram n`, the transition
weights to `SizedYoungDiagram (n + 1)` sum to `1`. -/
theorem sum_sized_plancherelTransition_eq_one {n : ℕ} (μ : SizedYoungDiagram n) :
    ∑ ν : SizedYoungDiagram (n + 1), plancherelTransition μ.val ν.val = 1 := by
  have hsum : ∑ ν : SizedYoungDiagram (n + 1), plancherelTransition μ.val ν.val =
      ∑ ν : SizedYoungDiagram (n + 1),
        if μ.val ≤ ν.val then plancherelTransition μ.val ν.val else 0 :=
    Finset.sum_congr rfl fun ν _ ↦ by
      by_cases hle : μ.val ≤ ν.val
      · rw [ite_eq_left hle]
      · rw [ite_eq_right hle, plancherelTransition_eq_zero_of_not_cover (fun h ↦ hle h.1)]
  rw [hsum, sum_card_succ_ite_le_eq_sum_addables μ (plancherelTransition μ.val),
    sum_addables_plancherelTransition_eq_one]

/-- **Forward equation for the Plancherel measure**: pushing `plancherelWeight` forward by one step
of `plancherelTransition` produces `plancherelWeight` at level `n + 1`. -/
theorem sum_plancherelWeight_mul_plancherelTransition {n : ℕ} (ν : SizedYoungDiagram (n + 1)) :
    ∑ μ : SizedYoungDiagram n, plancherelWeight μ.val * plancherelTransition μ.val ν.val =
      plancherelWeight ν.val := by
  have hterm : ∀ μ : SizedYoungDiagram n,
      plancherelWeight μ.val * plancherelTransition μ.val ν.val =
        (if μ.val ≤ ν.val then (TauCeti.standardCount μ.val : ℝ) else 0) *
          ((TauCeti.standardCount ν.val : ℝ) / ((n + 1)! : ℝ)) := fun μ ↦ by
    by_cases hle : μ.val ≤ ν.val
    · have hcard : ν.val.card = μ.val.card + 1 := by rw [μ.property, ν.property]
      rw [ite_eq_left hle, plancherelWeight_def, plancherelTransition_def,
        ite_eq_left ⟨hle, hcard⟩, μ.property, Nat.factorial_succ]
      have hfμ : (TauCeti.standardCount μ.val : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (TauCeti.standardCount_ne_zero μ.val)
      have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      push_cast; field_simp
    · rw [ite_eq_right hle, zero_mul,
        plancherelTransition_eq_zero_of_not_cover (fun h ↦ hle h.1), mul_zero]
  simp_rw [hterm, ← Finset.sum_mul]
  have hsum : (∑ μ : SizedYoungDiagram n,
        if μ.val ≤ ν.val then (TauCeti.standardCount μ.val : ℝ) else 0) =
      (TauCeti.standardCount ν.val : ℝ) := by
    have hcast : ((∑ μ : SizedYoungDiagram n,
        if μ.val ≤ ν.val then TauCeti.standardCount μ.val else 0 : ℕ) : ℝ) =
        (TauCeti.standardCount ν.val : ℝ) := by
      exact_mod_cast (standardCount_eq_sum_sized_le ν).symm
    rw [Nat.cast_sum] at hcast
    simpa only [apply_ite (Nat.cast : ℕ → ℝ), Nat.cast_zero] using hcast
  rw [hsum, plancherelWeight_def, ν.property]; ring

/-- The Plancherel transition probability of a saturated chain `γ : LatticeChain μ`, as the
product of one-step Plancherel transition probabilities along `γ`. -/
noncomputable def plancherelChainProb {μ : YoungDiagram} (γ : LatticeChain μ) : ℝ :=
  ∏ i : Fin μ.card, plancherelTransition (γ i.castSucc) (γ i.succ)

/-- Defining equation for `YoungDiagram.plancherelChainProb`. -/
theorem plancherelChainProb_def {μ : YoungDiagram} (γ : LatticeChain μ) :
    plancherelChainProb γ =
      ∏ i : Fin μ.card, plancherelTransition (γ i.castSucc) (γ i.succ) := (rfl)

private theorem prod_div_telescoping {n : ℕ} (g : Fin (n + 1) → ℝ) (hg : ∀ i, g i ≠ 0) :
    ∏ i : Fin n, (g i.succ / g i.castSucc) = g (Fin.last n) / g 0 := by
  induction n with
  | zero => simp [div_self (hg 0)]
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    have hprefix : ∏ i : Fin k, (g i.castSucc.succ / g i.castSucc.castSucc) =
        g (Fin.last k).castSucc / g 0 := by
      simpa only [Fin.succ_castSucc, Fin.castSucc_zero] using
        ih (fun i ↦ g i.castSucc) (fun i ↦ hg i.castSucc)
    have hlast : g (Fin.last k).castSucc ≠ 0 := hg _
    have h0 : g 0 ≠ 0 := hg 0
    rw [hprefix, Fin.succ_last]; field_simp

private theorem prod_fin_succ_eq_factorial (n : ℕ) :
    ∏ i : Fin n, ((i.val + 1 : ℕ) : ℝ) = (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.factorial_succ]; push_cast; ring

/-- **Telescoping chain probability**: every saturated chain `γ : LatticeChain μ` has Plancherel
probability $f^\mu / |\mu|!$, independent of the path chosen. -/
theorem plancherelChainProb_eq {μ : YoungDiagram} (γ : LatticeChain μ) :
    plancherelChainProb γ = (TauCeti.standardCount μ : ℝ) / (μ.card ! : ℝ) := by
  rw [plancherelChainProb_def]
  have hstep : ∀ i : Fin μ.card,
      plancherelTransition (γ i.castSucc) (γ i.succ) =
        ((TauCeti.standardCount (γ i.succ) : ℝ) /
          (TauCeti.standardCount (γ i.castSucc) : ℝ)) / ((i.val + 1 : ℕ) : ℝ) := fun i ↦ by
    rw [plancherelTransition_def, ite_eq_left ⟨γ.step_le i, γ.step_card i⟩,
      γ.card_apply i.castSucc, Fin.val_castSucc, div_div, mul_comm]
  have hbot_count : TauCeti.standardCount (⊥ : YoungDiagram) = 1 :=
    TauCeti.standardCount_eq_one_of_colLen_le_one (by simp)
  rw [Finset.prod_congr rfl fun i _ ↦ hstep i, Finset.prod_div_distrib,
    prod_div_telescoping (fun k ↦ (TauCeti.standardCount (γ k) : ℝ))
      (fun k ↦ Nat.cast_ne_zero.mpr (TauCeti.standardCount_ne_zero _)),
    prod_fin_succ_eq_factorial, γ.apply_last, γ.apply_zero, hbot_count, Nat.cast_one, div_one]

/-- Summing `plancherelChainProb γ` over all saturated chains `γ : LatticeChain μ` recovers
`plancherelWeight μ`. -/
theorem sum_plancherelChainProb_eq_plancherelWeight (μ : YoungDiagram) :
    ∑ γ : LatticeChain μ, plancherelChainProb γ = plancherelWeight μ := by
  simp_rw [plancherelChainProb_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    TauCeti.StandardYoungTableau.card_latticeChain_eq_standardCount, plancherelWeight_def]
  ring

/-! ### Plancherel Growth Markov Kernel and Ionescu–Tulcea Path Law -/

/-- The **Plancherel growth Markov transition kernel** on `YoungDiagram`, transitioning from `μ`
to `μ.addCell c` with mass `plancherelTransition μ (μ.addCell c)` for `c ∈ μ.addables`. -/
noncomputable def plancherelKernel : Kernel YoungDiagram YoungDiagram where
  toFun μ := Measure.sum fun c : μ.addables ↦
    ENNReal.ofReal (plancherelTransition μ (μ.addCell c.val)) • Measure.dirac (μ.addCell c.val)
  measurable' := Measurable.of_discrete

/-- Evaluation formula for `YoungDiagram.plancherelKernel`. -/
theorem plancherelKernel_apply (μ : YoungDiagram) :
    plancherelKernel μ = Measure.sum fun c : μ.addables ↦
      ENNReal.ofReal (plancherelTransition μ (μ.addCell c.val)) •
        Measure.dirac (μ.addCell c.val) := (rfl)

/-- `YoungDiagram.plancherelKernel` is a Markov kernel. -/
instance instIsMarkovKernelPlancherelKernel : IsMarkovKernel plancherelKernel :=
  ⟨fun μ ↦ HasSum.isProbabilityMeasure_sum_dirac
    (fun c ↦ plancherelTransition_nonneg μ (μ.addCell c.val))
    (by
      have hsum := sum_addables_plancherelTransition_eq_one μ
      rw [← Finset.sum_coe_sort μ.addables] at hsum
      exact hsum ▸ hasSum_fintype _)⟩

/-- The one-step transition kernel mass of a singleton `{ν}` from `μ` is
`ENNReal.ofReal (plancherelTransition μ ν)`. -/
@[simp, grind =]
theorem plancherelKernel_apply_singleton (μ ν : YoungDiagram) :
    plancherelKernel μ {ν} = ENNReal.ofReal (plancherelTransition μ ν) := by
  rw [plancherelKernel_apply, Measure.sum_apply _ (measurableSet_singleton ν), tsum_fintype]
  by_cases hcov : μ ≤ ν ∧ ν.card = μ.card + 1
  · obtain ⟨c₀, ⟨hc₀_mem, hν_eq⟩, hc₀_uniq⟩ :=
      (le_iff_existsUnique_addable_addCell hcov.2).mp hcov.1
    rw [Finset.sum_eq_single (⟨c₀, hc₀_mem⟩ : μ.addables)]
    · simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton ν),
        ← hν_eq, Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_one]
    · intro c _ hne
      have hdiff : μ.addCell c.val ≠ ν := fun heq ↦
        hne (Subtype.ext (hc₀_uniq c.val ⟨c.property, heq.symm⟩))
      simp [Measure.dirac_apply' _ (measurableSet_singleton ν), hdiff]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · rw [plancherelTransition_eq_zero_of_not_cover hcov, ENNReal.ofReal_zero]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hdiff : μ.addCell c.val ≠ ν := fun heq ↦
      hcov ⟨heq ▸ le_addCell μ c.val, heq ▸ (mem_addables.mp c.property).card_addCell⟩
    simp [Measure.dirac_apply' _ (measurableSet_singleton ν), hdiff]

/-- The **Plancherel growth path law** on `ℕ → YoungDiagram`: the Ionescu–Tulcea law with
initial distribution `Measure.dirac ⊥` and transition kernel `plancherelKernel`. -/
noncomputable def plancherelPathLaw : Measure (ℕ → YoungDiagram) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac ⊥) plancherelKernel

/-- Defining equation for `YoungDiagram.plancherelPathLaw`. -/
theorem plancherelPathLaw_def :
    plancherelPathLaw =
      TauCeti.Probability.markovChainLaw (Measure.dirac ⊥) plancherelKernel := (rfl)

/-- `YoungDiagram.plancherelPathLaw` is a probability measure on `ℕ → YoungDiagram`. -/
instance instIsProbabilityMeasurePlancherelPathLaw :
    IsProbabilityMeasure plancherelPathLaw :=
  inferInstanceAs
    (IsProbabilityMeasure (TauCeti.Probability.markovChainLaw (Measure.dirac ⊥) plancherelKernel))

/-- Almost surely under `plancherelPathLaw`, the trajectory starts at `⊥`. -/
theorem plancherelPathLaw_ae_apply_zero : ∀ᵐ ω ∂plancherelPathLaw, ω 0 = ⊥ :=
  TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero plancherelKernel ⊥

/-- Almost surely under `plancherelPathLaw`, step `n → n + 1` adds a single cell in Young's
lattice. -/
theorem plancherelPathLaw_ae_step (n : ℕ) :
    ∀ᵐ ω ∂plancherelPathLaw,
      ω n ≤ ω (n + 1) ∧ (ω (n + 1)).card = (ω n).card + 1 := by
  let E : Set (YoungDiagram × YoungDiagram) := { p | p.1 ≤ p.2 ∧ p.2.card = p.1.card + 1 }
  have hE : MeasurableSet E := E.to_countable.measurableSet
  have hpair_meas : Measurable (fun ω : ℕ → YoungDiagram ↦ (ω n, ω (n + 1))) :=
    (measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))
  rw [ae_iff]
  change plancherelPathLaw ((fun ω : ℕ → YoungDiagram ↦ (ω n, ω (n + 1))) ⁻¹' Eᶜ) = 0
  rw [← Measure.map_apply hpair_meas hE.compl, plancherelPathLaw_def,
    TauCeti.Probability.markovChainLaw_map_pair_succ, Measure.compProd_apply hE.compl]
  refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hE.compl)).mpr ?_
  filter_upwards with μ
  rw [plancherelKernel_apply, Measure.sum_apply _ (hE.compl.preimage measurable_prodMk_left),
    tsum_fintype]
  exact Finset.sum_eq_zero fun c _ ↦ by
    have hmem : (μ, μ.addCell c.val) ∈ E :=
      ⟨le_addCell μ c.val, (mem_addables.mp c.property).card_addCell⟩
    simp [hmem]

/-- **Almost-sure infinite Young tableau concentration**: under `plancherelPathLaw`, trajectories
almost surely start at `⊥` and add one cell at every step. -/
theorem plancherelPathLaw_ae_infiniteTableau :
    ∀ᵐ ω ∂plancherelPathLaw,
      ω 0 = ⊥ ∧ ∀ n : ℕ, ω n ≤ ω (n + 1) ∧ (ω (n + 1)).card = (ω n).card + 1 := by
  filter_upwards [plancherelPathLaw_ae_apply_zero, ae_all_iff.mpr plancherelPathLaw_ae_step] with
    ω h0 hstep
  exact ⟨h0, hstep⟩

/-- Almost surely under `plancherelPathLaw`, the diagram at step `n` has cardinality `n`. -/
theorem plancherelPathLaw_ae_card_eq (n : ℕ) :
    ∀ᵐ ω ∂plancherelPathLaw, (ω n).card = n := by
  filter_upwards [plancherelPathLaw_ae_infiniteTableau] with ω ⟨h0, hstep⟩
  induction n with
  | zero => simp [h0, YoungDiagram.card]
  | succ k ih => rw [(hstep k).2, ih]

/-- **Finite cylinder mass of a saturated chain**: the probability that the prefix
`(ω 0, …, ω |μ|)` of a Plancherel trajectory equals `γ : LatticeChain μ` is
`ENNReal.ofReal (plancherelChainProb γ)`. -/
theorem plancherelPathLaw_map_prefix_apply_singleton {μ : YoungDiagram} (γ : LatticeChain μ) :
    (plancherelPathLaw.map fun ω (i : Fin (μ.card + 1)) ↦ ω i.val) {⇑γ} =
      ENNReal.ofReal (plancherelChainProb γ) := by
  rw [plancherelPathLaw_def, TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton,
    γ.apply_zero, Measure.dirac_apply_of_mem (Set.mem_singleton _), one_mul]
  simp_rw [plancherelKernel_apply_singleton]
  rw [plancherelChainProb_def, ENNReal.ofReal_prod_of_nonneg (fun i _ ↦
    plancherelTransition_nonneg _ _)]

/-- **Exact time-$n$ marginal law of the Plancherel Markov chain**: the probability that `ω n = μ`
under `plancherelPathLaw` equals `ENNReal.ofReal (plancherelWeight μ)` if `μ.card = n` and `0`
otherwise. -/
theorem plancherelPathLaw_eval_singleton (n : ℕ) (μ : YoungDiagram) :
    plancherelPathLaw { ω | ω n = μ } =
      if μ.card = n then ENNReal.ofReal (plancherelWeight μ) else 0 := by
  induction n generalizing μ with
  | zero =>
    have hmap : plancherelPathLaw { ω | ω 0 = μ } =
        (plancherelPathLaw.map fun ω ↦ ω 0) {μ} := by
      rw [Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton μ)]; rfl
    rw [hmap, plancherelPathLaw_def, TauCeti.Probability.markovChainLaw_map_eval_zero,
      Measure.dirac_apply' _ (measurableSet_singleton μ)]
    by_cases hcard : μ.card = 0
    · obtain rfl : μ = ⊥ := YoungDiagram.ext (Finset.card_eq_zero.mp hcard)
      simp [YoungDiagram.card]
    · have hne : (⊥ : YoungDiagram) ≠ μ := fun h ↦
        hcard (by rw [← h]; simp [YoungDiagram.card])
      simp [hcard, hne]
  | succ n ih =>
    have hmap : plancherelPathLaw { ω | ω (n + 1) = μ } =
        (plancherelPathLaw.map fun ω ↦ ω (n + 1)) {μ} := by
      rw [Measure.map_apply (measurable_pi_apply (n + 1)) (measurableSet_singleton μ)]; rfl
    rw [hmap, plancherelPathLaw_def, TauCeti.Probability.markovChainLaw_map_eval_succ,
      Measure.bind_apply (measurableSet_singleton μ) (Kernel.aemeasurable _), lintegral_countable']
    have hterm : ∀ ξ : YoungDiagram,
        plancherelKernel ξ {μ} *
            (TauCeti.Probability.markovChainLaw (Measure.dirac ⊥) plancherelKernel |>.map
              fun ω ↦ ω n) {ξ} =
          if ξ.card = n then ENNReal.ofReal (plancherelWeight ξ * plancherelTransition ξ μ)
          else 0 := fun ξ ↦ by
      have hξ : (TauCeti.Probability.markovChainLaw (Measure.dirac ⊥) plancherelKernel |>.map
            fun ω ↦ ω n) {ξ} =
          if ξ.card = n then ENNReal.ofReal (plancherelWeight ξ) else 0 := by
        rw [Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton ξ)]; exact ih ξ
      rw [hξ, plancherelKernel_apply_singleton]
      by_cases hcard : ξ.card = n
      · rw [ite_eq_left hcard, ite_eq_left hcard, mul_comm,
          ENNReal.ofReal_mul (plancherelWeight_nonneg ξ)]
      · rw [ite_eq_right hcard, ite_eq_right hcard, mul_zero]
    simp_rw [hterm]
    have htsum : (∑' ξ : YoungDiagram,
          if ξ.card = n then ENNReal.ofReal (plancherelWeight ξ * plancherelTransition ξ μ)
          else 0) =
        ∑ ξ : SizedYoungDiagram n,
          ENNReal.ofReal (plancherelWeight ξ.val * plancherelTransition ξ.val μ) := by
      let S : Finset YoungDiagram :=
        (Finset.univ : Finset (SizedYoungDiagram n)).map ⟨Subtype.val, Subtype.val_injective⟩
      rw [tsum_eq_sum (s := S) (fun ξ hξ ↦ ite_eq_right fun hcard ↦ hξ
        (Finset.mem_map.mpr ⟨⟨ξ, hcard⟩, Finset.mem_univ _, rfl⟩)), Finset.sum_map]
      exact Finset.sum_congr rfl fun ξ _ ↦ ite_eq_left ξ.property
    rw [htsum, ← ENNReal.ofReal_sum_of_nonneg (fun ξ _ ↦
      mul_nonneg (plancherelWeight_nonneg ξ.val) (plancherelTransition_nonneg ξ.val μ))]
    by_cases hμ : μ.card = n + 1
    · rw [ite_eq_left hμ]
      exact congrArg ENNReal.ofReal (sum_plancherelWeight_mul_plancherelTransition ⟨μ, hμ⟩)
    · rw [ite_eq_right hμ]
      have hzero :
          ∑ ξ : SizedYoungDiagram n, plancherelWeight ξ.val * plancherelTransition ξ.val μ = 0 :=
        Finset.sum_eq_zero fun ξ _ ↦ by
          rw [plancherelTransition_eq_zero_of_not_cover (fun h ↦ hμ (h.2.trans
              (by rw [ξ.property]))),
            mul_zero]
      rw [hzero, ENNReal.ofReal_zero]

/-- **Law of the time-$n$ coordinate**: pushing `plancherelPathLaw` forward along `ω ↦ ω n`
equals the discrete `plancherelMeasure n` pushed into `YoungDiagram`. -/
theorem plancherelPathLaw_map_eval_eq (n : ℕ) :
    plancherelPathLaw.map (fun ω ↦ ω n) = (plancherelMeasure n).map Subtype.val := by
  refine Measure.ext_of_singleton fun μ ↦ ?_
  rw [Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton μ),
    Measure.map_apply measurable_subtypeVal (measurableSet_singleton μ)]
  change plancherelPathLaw { ω | ω n = μ } = plancherelMeasure n (Subtype.val ⁻¹' {μ})
  rw [plancherelPathLaw_eval_singleton]
  by_cases hcard : μ.card = n
  · rw [ite_eq_left hcard,
      show (Subtype.val ⁻¹' ({μ} : Set YoungDiagram) : Set (SizedYoungDiagram n)) =
          {⟨μ, hcard⟩} by ext ξ; simp [Subtype.ext_iff],
      plancherelMeasure_singleton]
  · rw [ite_eq_right hcard,
      show (Subtype.val ⁻¹' ({μ} : Set YoungDiagram) : Set (SizedYoungDiagram n)) = ∅ by
        ext ξ; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]; exact fun h ↦ hcard (h ▸ ξ.property),
      measure_empty]

/-- Every coordinate observable `ω ↦ g (ω n)` is integrable under `plancherelPathLaw`. -/
theorem integrable_plancherelPathLaw_eval (n : ℕ) (g : YoungDiagram → ℝ) :
    Integrable (fun ω ↦ g (ω n)) plancherelPathLaw := by
  have h2 : Integrable g ((plancherelMeasure n).map Subtype.val) :=
    (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      measurable_subtypeVal.aemeasurable).mpr (integrable_plancherelMeasure (fun μ ↦ g μ.val))
  rw [← plancherelPathLaw_map_eval_eq n] at h2
  exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
    (measurable_pi_apply n).aemeasurable).mp h2

/-- **Coordinate expectation under `plancherelPathLaw`**:
$\int g(\omega_n)\,\mathrm{d}\mathbb{P}_{\mathrm{Pl}} =
\sum_{|\mu| = n} \mu_{\mathrm{Pl}}(\mu)\,g(\mu)$. -/
theorem integral_plancherelPathLaw_eval (n : ℕ) (g : YoungDiagram → ℝ) :
    ∫ ω, g (ω n) ∂plancherelPathLaw =
      ∑ μ : SizedYoungDiagram n, plancherelWeight μ.val * g μ.val := by
  rw [← integral_map (measurable_pi_apply n).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable,
    plancherelPathLaw_map_eval_eq n,
    integral_map measurable_subtypeVal.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
    integral_plancherelMeasure]

/-- **$L^2$ vs. almost-everywhere limit identification on `plancherelPathLaw`**: if $g(\omega_n)$
converges almost surely along `plancherelPathLaw` to $c$, and its Plancherel second moments around
$C$ tend to $0$, then $C = c$. -/
theorem eq_of_tendsto_ae_plancherelPathLaw_of_tendsto_secondMoment {g : YoungDiagram → ℝ}
    {c C : ℝ} (hAE : ∀ᵐ ω ∂plancherelPathLaw, Tendsto (fun n ↦ g (ω n)) atTop (𝓝 c))
    (hL2 : Tendsto
      (fun n ↦ ∑ μ : SizedYoungDiagram n, plancherelWeight μ.val * (g μ.val - C) ^ 2)
      atTop (𝓝 0)) :
    C = c := by
  refine ProbabilityTheory.eq_of_tendsto_ae_of_tendsto_integral_sq_sub
    (μ := plancherelPathLaw) (X := fun n ω ↦ g (ω n))
    (fun n ↦ (Measurable.of_discrete.comp (measurable_pi_apply n)).aestronglyMeasurable)
    hAE (fun n ↦ integrable_plancherelPathLaw_eval n (fun μ ↦ (g μ - C) ^ 2)) ?_
  simpa only [funext fun n ↦
    integral_plancherelPathLaw_eval n (fun μ ↦ (g μ - C) ^ 2)] using hL2

/-! ### Vershik–Kerov Normalized Dimension and Exponential Equivalence -/

/-- The **Vershik–Kerov normalized dimension** of a Young diagram `μ`:
$c(\mu) = (-2 / \sqrt{|\mu|}) \log(f^\mu / \sqrt{|\mu|!})$.
For `μ = ⊥` (`μ.card = 0`), the totalized division evaluates to `0`. -/
noncomputable def normalizedDim (μ : YoungDiagram) : ℝ :=
  (-2 / Real.sqrt (μ.card : ℝ)) *
    Real.log ((TauCeti.standardCount μ : ℝ) / Real.sqrt (μ.card ! : ℝ))

/-- Defining equation for `YoungDiagram.normalizedDim`. -/
theorem normalizedDim_def (μ : YoungDiagram) :
    normalizedDim μ = (-2 / Real.sqrt (μ.card : ℝ)) *
      Real.log ((TauCeti.standardCount μ : ℝ) / Real.sqrt (μ.card ! : ℝ)) := (rfl)

/-- The Vershik–Kerov normalized dimension of every Young diagram is nonnegative. -/
theorem normalizedDim_nonneg (μ : YoungDiagram) : 0 ≤ normalizedDim μ := by
  rw [normalizedDim_def]
  have h1 : -2 / Real.sqrt (μ.card : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hf_pos : (0 : ℝ) < TauCeti.standardCount μ :=
    Nat.cast_pos.mpr (TauCeti.standardCount_pos μ)
  have hfac_pos : (0 : ℝ) < μ.card ! := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hsqrt_pos : 0 < Real.sqrt (μ.card ! : ℝ) := Real.sqrt_pos.mpr hfac_pos
  have hle : (TauCeti.standardCount μ : ℝ) ≤ Real.sqrt (μ.card ! : ℝ) := by
    rw [Real.le_sqrt hf_pos.le hfac_pos.le]
    exact_mod_cast TauCeti.standardCount_sq_le_factorial μ
  exact mul_nonneg_of_nonpos_of_nonpos h1
    (Real.log_nonpos (div_nonneg hf_pos.le hsqrt_pos.le) ((div_le_one hsqrt_pos).mpr hle))

/-- Transposing a Young diagram preserves its normalized dimension. -/
@[simp, grind =]
theorem normalizedDim_transpose (μ : YoungDiagram) :
    normalizedDim μ.transpose = normalizedDim μ := by
  rw [normalizedDim_def, normalizedDim_def, TauCeti.standardCount_transpose, card_transpose]

/-- The empty Young diagram has normalized dimension `0`. -/
@[simp, grind =]
theorem normalizedDim_bot : normalizedDim ⊥ = 0 := by
  have hcard : (⊥ : YoungDiagram).card = 0 := by simp [YoungDiagram.card]
  rw [normalizedDim_def, hcard]; simp

/-- **Hook-length formula for normalized dimension**:
$c(\mu) = (2 / \sqrt{|\mu|}) \log\bigl((\prod_{c \in \mu} h_\mu(c)) / \sqrt{|\mu|!}\bigr)$. -/
theorem normalizedDim_eq_of_prod_hookLength (μ : YoungDiagram) :
    normalizedDim μ =
      (2 / Real.sqrt (μ.card : ℝ)) *
        Real.log ((∏ c ∈ μ.cells, (μ.hookLength c : ℝ)) / Real.sqrt (μ.card ! : ℝ)) := by
  rw [normalizedDim_def, TauCeti.cast_standardCount_eq_factorial_div_prod_hookLength (K := ℝ)]
  have hfac_pos : (0 : ℝ) < μ.card ! := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hsqrt_ne : Real.sqrt (μ.card ! : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hfac_pos).ne'
  have hprod_ne : (∏ c ∈ μ.cells, (μ.hookLength c : ℝ)) ≠ 0 := by
    rw [← Nat.cast_prod]; exact Nat.cast_ne_zero.mpr μ.prod_hookLength_pos.ne'
  have hquot :
      ((μ.card ! : ℝ) / ∏ c ∈ μ.cells, (μ.hookLength c : ℝ)) /
          Real.sqrt (μ.card ! : ℝ) =
        ((∏ c ∈ μ.cells, (μ.hookLength c : ℝ)) / Real.sqrt (μ.card ! : ℝ))⁻¹ := by
    rw [inv_div]; have hsq := Real.mul_self_sqrt hfac_pos.le; field_simp; linarith
  rw [hquot, Real.log_inv]; ring

/-- **Exponential formula for `TauCeti.standardCount`**:
$f^\mu = \sqrt{|\mu|!}\,\exp\bigl(-\tfrac{1}{2}\sqrt{|\mu|}\,c(\mu)\bigr)$. -/
theorem standardCount_eq_exp_normalizedDim (μ : YoungDiagram) :
    (TauCeti.standardCount μ : ℝ) =
      Real.sqrt (μ.card ! : ℝ) *
        Real.exp (-(1 / 2 : ℝ) * Real.sqrt (μ.card : ℝ) * normalizedDim μ) := by
  rcases Nat.eq_zero_or_pos μ.card with h0 | hpos
  · obtain rfl : μ = ⊥ := YoungDiagram.ext (Finset.card_eq_zero.mp h0)
    rw [normalizedDim_bot, TauCeti.standardCount_eq_one_of_colLen_le_one (by simp), h0]; simp
  · have hsqrt_ne : Real.sqrt (μ.card : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hpos)).ne'
    have hsqrt_fac_pos : 0 < Real.sqrt (μ.card ! : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))
    have hf_pos : (0 : ℝ) < TauCeti.standardCount μ :=
      Nat.cast_pos.mpr (TauCeti.standardCount_pos μ)
    have hexp_arg : -(1 / 2 : ℝ) * Real.sqrt (μ.card : ℝ) * normalizedDim μ =
        Real.log ((TauCeti.standardCount μ : ℝ) / Real.sqrt (μ.card ! : ℝ)) := by
      rw [normalizedDim_def]; field_simp
    rw [hexp_arg, Real.exp_log (div_pos hf_pos hsqrt_fac_pos),
      mul_div_cancel₀ _ hsqrt_fac_pos.ne']

/-- **Exponential formula for `plancherelWeight`**:
$\mu_{\mathrm{Pl}}(\mu) = \exp\bigl(-\sqrt{|\mu|}\,c(\mu)\bigr)$. -/
theorem plancherelWeight_eq_exp_normalizedDim (μ : YoungDiagram) :
    plancherelWeight μ = Real.exp (-Real.sqrt (μ.card : ℝ) * normalizedDim μ) := by
  rw [plancherelWeight_def, standardCount_eq_exp_normalizedDim μ, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), mul_div_cancel_left₀ _
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), ← Real.exp_natCast_mul]
  congr 1; ring

/-- **Open-interval equivalence for `normalizedDim`**: for a nonempty Young diagram `μ`,
$c(\mu) \in (a, b)$ iff $\mu_{\mathrm{Pl}}(\mu) \in (e^{-b\sqrt{|\mu|}}, e^{-a\sqrt{|\mu|}})$. -/
theorem normalizedDim_mem_Ioo_iff {μ : YoungDiagram} (hμ : 0 < μ.card) (a b : ℝ) :
    normalizedDim μ ∈ Set.Ioo a b ↔
      plancherelWeight μ ∈
        Set.Ioo (Real.exp (-b * Real.sqrt (μ.card : ℝ)))
          (Real.exp (-a * Real.sqrt (μ.card : ℝ))) := by
  have hs : 0 < Real.sqrt (μ.card : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hμ)
  rw [plancherelWeight_eq_exp_normalizedDim]; simp only [Set.mem_Ioo, Real.exp_lt_exp]
  exact ⟨fun ⟨ha, hb⟩ ↦ ⟨by nlinarith, by nlinarith⟩,
    fun ⟨hb, ha⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩

/-- **Closed-interval equivalence for `normalizedDim`**: for a nonempty Young diagram `μ`,
$c(\mu) \in [a, b]$ iff $\mu_{\mathrm{Pl}}(\mu) \in [e^{-b\sqrt{|\mu|}}, e^{-a\sqrt{|\mu|}}]$. -/
theorem normalizedDim_mem_Icc_iff {μ : YoungDiagram} (hμ : 0 < μ.card) (a b : ℝ) :
    normalizedDim μ ∈ Set.Icc a b ↔
      plancherelWeight μ ∈
        Set.Icc (Real.exp (-b * Real.sqrt (μ.card : ℝ)))
          (Real.exp (-a * Real.sqrt (μ.card : ℝ))) := by
  have hs : 0 < Real.sqrt (μ.card : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hμ)
  rw [plancherelWeight_eq_exp_normalizedDim]; simp only [Set.mem_Icc, Real.exp_le_exp]
  exact ⟨fun ⟨ha, hb⟩ ↦ ⟨by nlinarith, by nlinarith⟩,
    fun ⟨hb, ha⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩

/-! ### Concrete Witnesses -/

/-- Concrete witness of size `3`: the hook diagram `(2, 1)` has Plancherel weight `2 / 3`. -/
theorem plancherelWeight_singletonSecondRow_one :
    plancherelWeight (ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)) = 2 / 3 := by
  have hcount : TauCeti.standardCount (ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)) =
      2 := by
    rw [← TauCeti.finrank_spechtModule, TauCeti.finrank_spechtModule_singletonSecondRow 1]
  rw [plancherelWeight_def, hcount, card_ofPartition]; norm_num [Nat.factorial]

/-- Concrete witness of size `3`: the one-row diagram `(3)` has Plancherel weight `1 / 6`,
separating it from the hook diagram `(2, 1)` of weight `2 / 3`. -/
theorem plancherelWeight_indiscrete_three :
    plancherelWeight (ofPartition (Nat.Partition.indiscrete 3)) = 1 / 6 := by
  have hcount : TauCeti.standardCount (ofPartition (Nat.Partition.indiscrete 3)) = 1 :=
    TauCeti.standardCount_eq_one_of_colLen_le_one (colLen_ofPartition_indiscrete_le_one 3)
  rw [plancherelWeight_def, hcount, card_ofPartition]; norm_num [Nat.factorial]

/-- Concrete witness of size `2`: the one-row diagram `(2)` has Vershik–Kerov normalized dimension
$\frac{\sqrt{2}}{2} \log 2$. -/
theorem normalizedDim_indiscrete_two :
    normalizedDim (ofPartition (Nat.Partition.indiscrete 2)) = Real.sqrt 2 / 2 * Real.log 2 := by
  have hcount : TauCeti.standardCount (ofPartition (Nat.Partition.indiscrete 2)) = 1 :=
    TauCeti.standardCount_eq_one_of_colLen_le_one (colLen_ofPartition_indiscrete_le_one 2)
  have hfac : ((2 : ℕ)! : ℝ) = 2 := by norm_num [Nat.factorial]
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [normalizedDim_def, hcount, card_ofPartition, hfac, Nat.cast_one, Nat.cast_ofNat, one_div,
    Real.log_inv, Real.log_sqrt (by norm_num)]
  field_simp; nlinarith [hs2]

end YoungDiagram
