/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Order.Zorn
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.InfiniteEndpoint

/-!
# D-sequences, Vitali coverings, and maximal inequalities on groups

A **D-sequence** on a measurable group `G` equipped with a measure `μ` is an antitone sequence of
measurable subsets `U k` of positive, finite measure satisfying the doubling condition
`μ (U k * (U k)⁻¹) ≤ C * μ (U k)` for a uniform constant `C > 0`. When `G` also carries a topology,
a **D'-sequence** is a D-sequence whose terms are eventually contained in every neighborhood of `1`.

Associated with a D-sequence `U` is the maximal function
`dSequenceMaximalFunction U f x = ⨆ k, ⨍⁻ y in x • U.sets k, ‖f y‖ₑ ∂μ`.
When `μ` is left-invariant and `σ`-finite, a level-by-level Zorn extraction yields a Vitali-type
covering theorem for left translates `y • U.sets (idx y)`, from which the weak-type `(1, 1)`
inequality follows directly and the strong-type `(p, p)` inequality (`1 < p < ∞`) follows by
Marcinkiewicz interpolation.

## Main declarations

* `MeasureTheory.DSequence`: antitone measurable sets with positive finite measure and uniform
  doubling on `U k * (U k)⁻¹`.
* `MeasureTheory.DSequence.prod`, `MeasureTheory.DSequence.prodSelf`: product D-sequences.
* `MeasureTheory.DPrimeSequence`: topological refinement whose sets shrink into every
  neighborhood of the identity.
* `MeasureTheory.dSequenceMaximalFunction`: maximal function averaged along left translates of a
  D-sequence.
* `MeasureTheory.measurable_dSequenceMaximalFunction`: measurability of the maximal function.
* `MeasureTheory.DSequence.exists_countable_pairwiseDisjoint_cover`: Vitali-type countable disjoint
  subcovering theorem for D-sequences.
* `MeasureTheory.mul_measure_lt_dSequenceMaximalFunction_le`: weak-type `(1, 1)` maximal
  inequality.
* `MeasureTheory.lintegral_rpow_dSequenceMaximalFunction_le`: strong-type `(p, p)` maximal
  inequality for `1 < p < ∞`.
* `MeasureTheory.ae_dSequenceMaximalFunction_lt_top_of_memLp`: almost-everywhere finiteness of the
  maximal function on `L^p` for `1 ≤ p ≤ ∞`.

## Source correspondence

This module formalizes the standalone theory of D-sequences, D'-sequences, their Vitali covering
theorem, and maximal inequalities on measurable and topological groups.
-/

public section

namespace MeasureTheory

open Filter Measure Set Topology
open scoped ENNReal Pointwise

section DSequence

/-- A **D-sequence** on a measurable group `G` with respect to a measure `μ`: an antitone sequence
of measurable sets with positive finite measure and uniform doubling control on
`sets k * (sets k)⁻¹`. -/
@[ext]
structure DSequence (G : Type*) [Group G] [MeasurableSpace G] (μ : Measure G) where
  /-- The decreasing sequence of measurable sets indexed by `ℕ`. -/
  sets : ℕ → Set G
  /-- Each set in the sequence is measurable. -/
  measurableSet_sets : ∀ k, MeasurableSet (sets k)
  /-- The sequence of sets is antitone (`sets (k + 1) ⊆ sets k`). -/
  antitone_sets : Antitone sets
  /-- Each set in the sequence has positive measure. -/
  measure_pos : ∀ k, 0 < μ (sets k)
  /-- Each set in the sequence has finite measure. -/
  measure_ne_top : ∀ k, μ (sets k) ≠ ⊤
  /-- The uniform doubling constant bounding `μ (sets k * (sets k)⁻¹) / μ (sets k)`. -/
  doublingConst : ℝ
  /-- The doubling constant is strictly positive. -/
  doublingConst_pos : 0 < doublingConst
  /-- The uniform doubling bound on difference sets `sets k * (sets k)⁻¹`. -/
  measure_mul_inv_le : ∀ k, μ (sets k * (sets k)⁻¹) ≤ ENNReal.ofReal doublingConst * μ (sets k)

namespace DSequence

variable {G : Type*} [Group G] [MeasurableSpace G] {μ : Measure G}

/-- Each set of a D-sequence has nonzero measure. -/
theorem measure_ne_zero (U : DSequence G μ) (k : ℕ) : μ (U.sets k) ≠ 0 :=
  (U.measure_pos k).ne'

/-- Each set of a D-sequence has measure strictly less than `⊤`. -/
theorem measure_lt_top (U : DSequence G μ) (k : ℕ) : μ (U.sets k) < ⊤ :=
  (U.measure_ne_top k).lt_top

/-- Each set of a D-sequence is nonempty. -/
theorem nonempty (U : DSequence G μ) (k : ℕ) : (U.sets k).Nonempty :=
  nonempty_of_measure_ne_zero (U.measure_ne_zero k)

/-- Each set of a D-sequence has strictly positive real measure. -/
theorem measure_real_pos (U : DSequence G μ) (k : ℕ) : 0 < μ.real (U.sets k) :=
  ENNReal.toReal_pos (U.measure_ne_zero k) (U.measure_ne_top k)

/-- Left translates of sets in a D-sequence preserve measure under a left-invariant measure with
measurable left translations. -/
theorem measure_smul [μ.IsMulLeftInvariant] [MeasurableConstSMul G G]
    (U : DSequence G μ) (x : G) (k : ℕ) : μ (x • U.sets k) = μ (U.sets k) :=
  MeasureTheory.measure_smul μ x (U.sets k)

/-- Left translates of sets in a D-sequence are measurable when multiplication is measurable. -/
theorem measurableSet_smul [MeasurableMul G] (U : DSequence G μ) (x : G) (k : ℕ) :
    MeasurableSet (x • U.sets k) :=
  (U.measurableSet_sets k).const_smul x

/-- A D-sequence is open if every set in the sequence is open. -/
def IsOpen [TopologicalSpace G] (U : DSequence G μ) : Prop :=
  ∀ k, _root_.IsOpen (U.sets k)

/-- Characterization of an open D-sequence. -/
@[simp, grind =]
theorem isOpen_iff [TopologicalSpace G] (U : DSequence G μ) :
    U.IsOpen ↔ ∀ k, _root_.IsOpen (U.sets k) :=
  Iff.rfl

/-- A D-sequence is symmetric if every set in the sequence is closed under inversion. -/
def IsSymmetric (U : DSequence G μ) : Prop :=
  ∀ k, (U.sets k)⁻¹ = U.sets k

/-- Characterization of a symmetric D-sequence. -/
@[simp, grind =]
theorem isSymmetric_iff (U : DSequence G μ) :
    U.IsSymmetric ↔ ∀ k, (U.sets k)⁻¹ = U.sets k :=
  Iff.rfl

section Prod

variable {H : Type*} [Group H] [MeasurableSpace H] {ν : Measure H}

/-- The product of two D-sequences on `G × H` with respect to the product measure `μ.prod ν`. -/
def prod [SFinite ν] (U : DSequence G μ) (V : DSequence H ν) :
    DSequence (G × H) (μ.prod ν) where
  sets k := U.sets k ×ˢ V.sets k
  measurableSet_sets k := (U.measurableSet_sets k).prod (V.measurableSet_sets k)
  antitone_sets _ _ h := Set.prod_mono (U.antitone_sets h) (V.antitone_sets h)
  measure_pos k := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos (U.measure_ne_zero k) (V.measure_ne_zero k)
  measure_ne_top k := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (U.measure_ne_top k) (V.measure_ne_top k)
  doublingConst := U.doublingConst * V.doublingConst
  doublingConst_pos := mul_pos U.doublingConst_pos V.doublingConst_pos
  measure_mul_inv_le k := by
    rw [Set.inv_prod, Set.prod_mul_prod_comm, Measure.prod_prod, Measure.prod_prod,
      ENNReal.ofReal_mul U.doublingConst_pos.le]
    calc μ (U.sets k * (U.sets k)⁻¹) * ν (V.sets k * (V.sets k)⁻¹)
        ≤ (ENNReal.ofReal U.doublingConst * μ (U.sets k)) *
            (ENNReal.ofReal V.doublingConst * ν (V.sets k)) :=
          mul_le_mul' (U.measure_mul_inv_le k) (V.measure_mul_inv_le k)
      _ = ENNReal.ofReal U.doublingConst * ENNReal.ofReal V.doublingConst *
            (μ (U.sets k) * ν (V.sets k)) := by ring

/-- The `k`-th set of a product D-sequence is the Cartesian product of the `k`-th sets. -/
@[simp]
theorem prod_sets [SFinite ν] (U : DSequence G μ) (V : DSequence H ν) (k : ℕ) :
    (U.prod V).sets k = U.sets k ×ˢ V.sets k := by
  rfl

/-- The doubling constant of a product D-sequence is the product of the doubling constants. -/
@[simp]
theorem prod_doublingConst [SFinite ν] (U : DSequence G μ) (V : DSequence H ν) :
    (U.prod V).doublingConst = U.doublingConst * V.doublingConst := by
  rfl

/-- The product of two open D-sequences is open. -/
theorem IsOpen.prod [TopologicalSpace G] [TopologicalSpace H] [SFinite ν]
    {U : DSequence G μ} {V : DSequence H ν} (hU : U.IsOpen) (hV : V.IsOpen) :
    (U.prod V).IsOpen :=
  fun k ↦ (hU k).prod (hV k)

/-- The product of two symmetric D-sequences is symmetric. -/
theorem IsSymmetric.prod [SFinite ν] {U : DSequence G μ} {V : DSequence H ν}
    (hU : U.IsSymmetric) (hV : V.IsSymmetric) : (U.prod V).IsSymmetric :=
  fun k ↦ by rw [prod_sets, Set.inv_prod, hU k, hV k]

/-- The self-product `U.prod U` of a D-sequence on `G × G`. -/
def prodSelf [SFinite μ] (U : DSequence G μ) : DSequence (G × G) (μ.prod μ) :=
  U.prod U

/-- The `k`-th set of `U.prodSelf` is `U.sets k ×ˢ U.sets k`. -/
@[simp]
theorem prodSelf_sets [SFinite μ] (U : DSequence G μ) (k : ℕ) :
    U.prodSelf.sets k = U.sets k ×ˢ U.sets k := by
  rfl

/-- The doubling constant of `U.prodSelf` is `U.doublingConst * U.doublingConst`. -/
@[simp]
theorem prodSelf_doublingConst [SFinite μ] (U : DSequence G μ) :
    U.prodSelf.doublingConst = U.doublingConst * U.doublingConst := by
  rfl

end Prod

end DSequence

end DSequence

section DPrimeSequence

/-- A **D'-sequence** on a topological measurable group `G`: a D-sequence whose sets eventually
shrink inside every neighborhood of the identity element `1`. -/
@[ext]
structure DPrimeSequence (G : Type*) [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (μ : Measure G) extends DSequence G μ where
  /-- For every neighborhood of `1`, some set in the sequence is contained in it. -/
  eventually_subset_nhds_one : ∀ V ∈ 𝓝 (1 : G), ∃ k₀, sets k₀ ⊆ V

namespace DPrimeSequence

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] {μ : Measure G}

/-- The sets of a D'-sequence are eventually contained in any neighborhood of `1`. -/
theorem eventually_subset_nhds (U : DPrimeSequence G μ) {V : Set G} (hV : V ∈ 𝓝 (1 : G)) :
    ∀ᶠ k in Filter.atTop, U.sets k ⊆ V := by
  obtain ⟨k₀, hk₀⟩ := U.eventually_subset_nhds_one V hV
  exact eventually_atTop.2 ⟨k₀, fun _ hk ↦ (U.antitone_sets hk).trans hk₀⟩

/-- Under continuous multiplication, left translates `x • U.sets k` are eventually contained in
any neighborhood of `x`. -/
theorem eventually_smul_subset_nhds [ContinuousMul G] (U : DPrimeSequence G μ) {x : G}
    {V : Set G} (hV : V ∈ 𝓝 x) : ∀ᶠ k in Filter.atTop, x • U.sets k ⊆ V := by
  have hV1 : (x * ·) ⁻¹' V ∈ 𝓝 (1 : G) :=
    (continuous_const_mul x).continuousAt.preimage_mem_nhds (by simpa using hV)
  exact (U.eventually_subset_nhds hV1).mono fun _ hk _ ⟨_, hu, hxy⟩ ↦ hxy ▸ hk hu

/-- In a locally compact `R₁` space, the sets of a D'-sequence eventually have compact closure. -/
theorem exists_isCompact_closure [LocallyCompactSpace G] [R1Space G]
    (U : DPrimeSequence G μ) : ∃ k₀, ∀ k ≥ k₀, IsCompact (closure (U.sets k)) := by
  obtain ⟨K, hKc, hKmem⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨k₀, hk₀⟩ := U.eventually_subset_nhds_one K hKmem
  exact ⟨k₀, fun _ hk ↦ hKc.closure_of_subset ((U.antitone_sets hk).trans hk₀)⟩

section Prod

variable {H : Type*} [Group H] [TopologicalSpace H] [MeasurableSpace H] {ν : Measure H}

/-- The product of two D'-sequences on `G × H` with respect to `μ.prod ν`. -/
def prod [SFinite ν] (U : DPrimeSequence G μ) (V : DPrimeSequence H ν) :
    DPrimeSequence (G × H) (μ.prod ν) where
  toDSequence := U.toDSequence.prod V.toDSequence
  eventually_subset_nhds_one W hW := by
    rw [show (1 : G × H) = (1, 1) from rfl, nhds_prod_eq, Filter.mem_prod_iff] at hW
    obtain ⟨A, hA, B, hB, hAB⟩ := hW
    obtain ⟨k₀, hkU, hkV⟩ :=
      ((U.eventually_subset_nhds hA).and (V.eventually_subset_nhds hB)).exists
    exact ⟨k₀, (Set.prod_mono hkU hkV).trans hAB⟩

/-- The underlying D-sequence of `U.prod V` is `U.toDSequence.prod V.toDSequence`. -/
@[simp]
theorem prod_toDSequence [SFinite ν] (U : DPrimeSequence G μ) (V : DPrimeSequence H ν) :
    (U.prod V).toDSequence = U.toDSequence.prod V.toDSequence := by
  rfl

/-- The `k`-th set of a product D'-sequence is `U.sets k ×ˢ V.sets k`. -/
theorem prod_sets [SFinite ν] (U : DPrimeSequence G μ) (V : DPrimeSequence H ν) (k : ℕ) :
    (U.prod V).sets k = U.sets k ×ˢ V.sets k := by
  rfl

/-- The self-product `U.prod U` of a D'-sequence on `G × G`. -/
def prodSelf [SFinite μ] (U : DPrimeSequence G μ) : DPrimeSequence (G × G) (μ.prod μ) :=
  U.prod U

/-- The underlying D-sequence of `U.prodSelf` is `U.toDSequence.prodSelf`. -/
@[simp]
theorem prodSelf_toDSequence [SFinite μ] (U : DPrimeSequence G μ) :
    U.prodSelf.toDSequence = U.toDSequence.prodSelf := by
  rfl

/-- The `k`-th set of `U.prodSelf` is `U.sets k ×ˢ U.sets k`. -/
theorem prodSelf_sets [SFinite μ] (U : DPrimeSequence G μ) (k : ℕ) :
    U.prodSelf.sets k = U.sets k ×ˢ U.sets k := by
  rfl

end Prod

end DPrimeSequence

end DPrimeSequence

section MaximalFunction

variable {G F F' : Type*} [Group G] [MeasurableSpace G] {μ : Measure G} [ENorm F] [ENorm F']

/-- The **D-sequence maximal function** of `f` with respect to `U : DSequence G μ`: the
supremum over `k : ℕ` of the `ℝ≥0∞`-valued averages of `‖f‖ₑ` over the left translates
`x • U.sets k`. -/
noncomputable def dSequenceMaximalFunction (U : DSequence G μ) (f : G → F) (x : G) : ℝ≥0∞ :=
  ⨆ k : ℕ, ⨍⁻ y in x • U.sets k, ‖f y‖ₑ ∂μ

variable {U : DSequence G μ} {f : G → F} {g : G → F'} {x : G} {a t : ℝ≥0∞}

/-- Unfolding identity for `dSequenceMaximalFunction`. -/
theorem dSequenceMaximalFunction_def (U : DSequence G μ) (f : G → F) (x : G) :
    dSequenceMaximalFunction U f x = ⨆ k : ℕ, ⨍⁻ y in x • U.sets k, ‖f y‖ₑ ∂μ := by
  rfl

/-- Every translate average is at most `dSequenceMaximalFunction`. -/
theorem setLAverage_le_dSequenceMaximalFunction (U : DSequence G μ) (f : G → F) (x : G) (k : ℕ) :
    ⨍⁻ y in x • U.sets k, ‖f y‖ₑ ∂μ ≤ dSequenceMaximalFunction U f x :=
  le_iSup (fun k ↦ ⨍⁻ y in x • U.sets k, ‖f y‖ₑ ∂μ) k

/-- A bound holding for all translate averages bounds `dSequenceMaximalFunction`. -/
theorem dSequenceMaximalFunction_le
    (h : ∀ k : ℕ, ⨍⁻ y in x • U.sets k, ‖f y‖ₑ ∂μ ≤ a) :
    dSequenceMaximalFunction U f x ≤ a :=
  iSup_le h

/-- The maximal function exceeds `t` if and only if some translate average exceeds `t`. -/
theorem lt_dSequenceMaximalFunction_iff :
    t < dSequenceMaximalFunction U f x ↔ ∃ k : ℕ, t < ⨍⁻ y in x • U.sets k, ‖f y‖ₑ ∂μ :=
  lt_iSup_iff

/-- Monotonicity of `dSequenceMaximalFunction` under almost-everywhere extended norm bounds. -/
theorem dSequenceMaximalFunction_mono_ae (h : ∀ᵐ y ∂μ, ‖f y‖ₑ ≤ ‖g y‖ₑ) :
    dSequenceMaximalFunction U f x ≤ dSequenceMaximalFunction U g x :=
  dSequenceMaximalFunction_le fun k ↦
    (setLAverage_mono_ae _ h).trans (setLAverage_le_dSequenceMaximalFunction U g x k)

/-- Functions whose extended norms agree almost everywhere have equal maximal functions. -/
theorem dSequenceMaximalFunction_congr_ae (h : ∀ᵐ y ∂μ, ‖f y‖ₑ = ‖g y‖ₑ) :
    dSequenceMaximalFunction U f x = dSequenceMaximalFunction U g x :=
  le_antisymm (dSequenceMaximalFunction_mono_ae (h.mono fun _ hy ↦ hy.le))
    (dSequenceMaximalFunction_mono_ae (h.mono fun _ hy ↦ hy.ge))

/-- The maximal function of the zero function is zero. -/
@[simp]
theorem dSequenceMaximalFunction_zero {E : Type*} [TopologicalSpace E] [ESeminormedAddMonoid E]
    (U : DSequence G μ) (x : G) : dSequenceMaximalFunction U (0 : G → E) x = 0 := by
  simp [dSequenceMaximalFunction_def]

/-- Subadditivity of the D-sequence maximal function. -/
theorem dSequenceMaximalFunction_add_le {E : Type*} [TopologicalSpace E] [ESeminormedAddMonoid E]
    {f₁ f₂ : G → E} (hf₁ : AEMeasurable (fun y ↦ ‖f₁ y‖ₑ) μ) (x : G) :
    dSequenceMaximalFunction U (f₁ + f₂) x ≤
      dSequenceMaximalFunction U f₁ x + dSequenceMaximalFunction U f₂ x := by
  refine dSequenceMaximalFunction_le fun k ↦ ?_
  calc ⨍⁻ y in x • U.sets k, ‖(f₁ + f₂) y‖ₑ ∂μ
      ≤ ⨍⁻ y in x • U.sets k, (‖f₁ y‖ₑ + ‖f₂ y‖ₑ) ∂μ :=
        setLAverage_mono_ae _ (.of_forall fun y ↦ eNorm_add_le (f₁ y) (f₂ y))
    _ = ⨍⁻ y in x • U.sets k, ‖f₁ y‖ₑ ∂μ + ⨍⁻ y in x • U.sets k, ‖f₂ y‖ₑ ∂μ := by
        rw [setLAverage_eq, setLAverage_eq, setLAverage_eq, lintegral_add_left' hf₁.restrict,
          ENNReal.add_div]
    _ ≤ dSequenceMaximalFunction U f₁ x + dSequenceMaximalFunction U f₂ x :=
        add_le_add (setLAverage_le_dSequenceMaximalFunction U f₁ x k)
          (setLAverage_le_dSequenceMaximalFunction U f₂ x k)

/-- Positive homogeneity of the D-sequence maximal function under scalar multiplication. -/
@[simp]
theorem dSequenceMaximalFunction_const_smul {𝕜 : Type*} [NNNorm 𝕜] [SMul 𝕜 F]
    [ENormSMulClass 𝕜 F] (U : DSequence G μ) (c : 𝕜) (f : G → F) (x : G) :
    dSequenceMaximalFunction U (c • f) x = ‖c‖ₑ * dSequenceMaximalFunction U f x := by
  rw [dSequenceMaximalFunction_def, dSequenceMaximalFunction_def]
  simp only [Pi.smul_apply, eNorm_smul, ENNReal.mul_iSup]
  exact iSup_congr fun k ↦ by
    rw [setLAverage_eq', setLAverage_eq', lintegral_const_mul' _ _ eNorm_ne_top]

/-- The `L^∞` bound: `dSequenceMaximalFunction U f x ≤ eLpNormEssSup f μ`. -/
theorem dSequenceMaximalFunction_le_eLpNormEssSup (U : DSequence G μ) (f : G → F) (x : G) :
    dSequenceMaximalFunction U f x ≤ eLpNormEssSup f μ := by
  rw [eLpNormEssSup_eq_essSup_eNorm]
  exact dSequenceMaximalFunction_le fun k ↦ setLAverage_le_essSup _ _

/-- Under a left-invariant measure with measurable left translations, the maximal function of a
constant is its extended norm. -/
@[simp]
theorem dSequenceMaximalFunction_const [μ.IsMulLeftInvariant] [MeasurableConstSMul G G]
    (U : DSequence G μ) (c : F) (x : G) :
    dSequenceMaximalFunction U (fun _ ↦ c) x = ‖c‖ₑ := by
  refine le_antisymm ((dSequenceMaximalFunction_le_eLpNormEssSup U _ x).trans
    (eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun _ ↦ le_rfl))) ?_
  have hpos : μ (x • U.sets 0) ≠ 0 := by rw [U.measure_smul x 0]; exact U.measure_ne_zero 0
  have htop : μ (x • U.sets 0) ≠ ⊤ := by rw [U.measure_smul x 0]; exact U.measure_ne_top 0
  exact (setLAverage_const hpos htop ‖c‖ₑ).ge.trans
    (setLAverage_le_dSequenceMaximalFunction U _ x 0)

/-- The D-sequence maximal function of a function with `AEMeasurable` extended norm is measurable
when multiplication is jointly measurable and `μ` is left-invariant and `s`-finite. -/
@[fun_prop]
theorem measurable_dSequenceMaximalFunction [MeasurableMul₂ G] [SFinite μ]
    [μ.IsMulLeftInvariant] (U : DSequence G μ) {f : G → F}
    (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) :
    Measurable (dSequenceMaximalFunction U f) := by
  let g := hf.mk (fun y ↦ ‖f y‖ₑ)
  have hg : Measurable g := hf.measurable_mk
  have hae : (fun y ↦ ‖f y‖ₑ) =ᵐ[μ] g := hf.ae_eq_mk
  refine Measurable.iSup fun k ↦ ?_
  have hprod : Measurable fun x ↦
      ∫⁻ y, ((univ : Set G) ×ˢ U.sets k).indicator (fun p : G × G ↦ g (p.1 * p.2)) (x, y) ∂μ :=
    ((hg.comp measurable_mul).indicator (MeasurableSet.univ.prod (U.measurableSet_sets k)))
      |>.lintegral_prod_right'
  have hsmul : (fun x ↦ ⨍⁻ y in x • U.sets k, ‖f y‖ₑ ∂μ) = fun x ↦
      (μ (U.sets k))⁻¹ *
        ∫⁻ y, ((univ : Set G) ×ˢ U.sets k).indicator (fun p : G × G ↦ g (p.1 * p.2)) (x, y) ∂μ := by
    ext x
    rw [setLAverage_eq, ENNReal.div_eq_inv_mul, U.measure_smul x k]
    congr 1
    rw [lintegral_congr_ae (ae_restrict_of_ae hae),
      ← lintegral_indicator (U.measurableSet_smul x k), ← lintegral_mul_left_eq_self _ x]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ U.sets k
    · have hxy : x * y ∈ x • U.sets k := ⟨y, hy, rfl⟩
      rw [Set.indicator_of_mem hxy, Set.indicator_of_mem (mk_mem_prod trivial hy)]
    · have hxy : x * y ∉ x • U.sets k := by
        rintro ⟨z, hz, hxz⟩
        exact hy (mul_left_cancel hxz ▸ hz)
      rw [Set.indicator_of_notMem hxy, Set.indicator_of_notMem (by simp [hy])]
  rw [hsmul]
  exact hprod.const_mul _

end MaximalFunction

section Covering

variable {G : Type*} [Group G] [MeasurableSpace G] {μ : Measure G}

omit [Group G] in
/-- In a `σ`-finite measure space, any pairwise disjoint family of measurable sets of positive
measure indexed by `A : Set G` makes `A` countable. -/
private theorem countable_of_pairwiseDisjoint_measure_pos [SigmaFinite μ] {A : Set G}
    {f : G → Set G} (hf_meas : ∀ x ∈ A, MeasurableSet (f x))
    (hf_pos : ∀ x ∈ A, 0 < μ (f x)) (hdisj : A.PairwiseDisjoint f) : A.Countable := by
  have hpos : {x : A | 0 < μ (f x.val)} = univ :=
    eq_univ_of_forall fun x ↦ hf_pos x.val x.property
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ)
    (As := fun x : A ↦ f x.val) (fun x ↦ hf_meas x.val x.property)
    (fun x y hxy ↦ hdisj x.property y.property (Subtype.coe_injective.ne hxy))
  rw [hpos] at hc
  exact Set.countable_coe_iff.1 (Set.countable_univ_iff.1 hc)

/-- Zorn step extracting a maximal pairwise disjoint subset of `T` with respect to
`y ↦ y • U.sets n`. -/
private theorem exists_maximal_disjoint_level (U : DSequence G μ) (T : Set G) (n : ℕ) :
    ∃ M ⊆ T, M.PairwiseDisjoint (fun y ↦ y • U.sets n) ∧
      ∀ x ∈ T, ∃ z ∈ M, ¬ Disjoint (x • U.sets n) (z • U.sets n) := by
  classical
  let C : Set (Set G) := {M | M ⊆ T ∧ M.PairwiseDisjoint (fun y ↦ y • U.sets n)}
  obtain ⟨M, ⟨hMT, hMdisj⟩, hMmax⟩ := zorn_subset C fun c hc hchain ↦ by
    refine ⟨⋃₀ c, ⟨fun x ⟨A, hAc, hxA⟩ ↦ (hc hAc).1 hxA, ?_⟩, fun _ ↦ subset_sUnion_of_mem⟩
    rintro x ⟨A₁, hA₁, hx⟩ y ⟨A₂, hA₂, hy⟩ hxy
    rcases hchain.total hA₁ hA₂ with h12 | h21
    · exact (hc hA₂).2 (h12 hx) hy hxy
    · exact (hc hA₁).2 hx (h21 hy) hxy
  refine ⟨M, hMT, hMdisj, fun x hxT ↦ ?_⟩
  by_contra hnone
  push Not at hnone
  have hMsub : insert x M ∈ C :=
    ⟨insert_subset_iff.2 ⟨hxT, hMT⟩, hMdisj.insert fun z hz _ ↦ hnone z hz⟩
  have hxM : x ∈ M := hMmax hMsub (subset_insert x M) (mem_insert x M)
  exact ((U.nonempty n).smul_set (a := x)).ne_empty
    (disjoint_self.1 (hnone x hxM))

/-- Level-by-level Zorn selection of disjoint translates at scale `idx`. -/
private noncomputable def levelSeq (U : DSequence G μ) (S : Set G) (idx : G → ℕ) :
    ℕ → Set G → Set G :=
  fun n prev ↦
    (exists_maximal_disjoint_level U
      {y ∈ S | idx y = n ∧ ∀ z ∈ prev, Disjoint (y • U.sets n) (z • U.sets (idx z))} n).choose

/-- **Vitali-type covering theorem for D-sequences.** Given any set `S : Set G` and level map
`idx : G → ℕ`, there exists a countable subset `A ⊆ S` whose translates `y • U.sets (idx y)` are
pairwise disjoint and whose doubled translates `y • (U.sets (idx y) * (U.sets (idx y))⁻¹)` cover
`S`. -/
theorem DSequence.exists_countable_pairwiseDisjoint_cover [MeasurableMul G] [SigmaFinite μ]
    [μ.IsMulLeftInvariant] (U : DSequence G μ) (S : Set G) (idx : G → ℕ) :
    ∃ A ⊆ S, A.Countable ∧ A.PairwiseDisjoint (fun y ↦ y • U.sets (idx y)) ∧
      S ⊆ ⋃ y ∈ A, y • (U.sets (idx y) * (U.sets (idx y))⁻¹) := by
  classical
  let cum : ℕ → Set G := Nat.rec ∅ (fun n prev ↦ prev ∪ levelSeq U S idx n prev)
  let level (n : ℕ) : Set G := levelSeq U S idx n (cum n)
  let A : Set G := ⋃ n : ℕ, level n
  have hlevel_spec (n : ℕ) :
      level n ⊆ {y ∈ S | idx y = n ∧ ∀ z ∈ cum n, Disjoint (y • U.sets n) (z • U.sets (idx z))} ∧
        (level n).PairwiseDisjoint (fun y ↦ y • U.sets n) ∧
        ∀ x ∈ {y ∈ S | idx y = n ∧ ∀ z ∈ cum n, Disjoint (y • U.sets n) (z • U.sets (idx z))},
          ∃ z ∈ level n, ¬ Disjoint (x • U.sets n) (z • U.sets n) :=
    (exists_maximal_disjoint_level U _ n).choose_spec
  have hcum_mono : Monotone cum :=
    monotone_nat_of_le_succ fun _ ↦ subset_union_left
  have hlevel_sub_cum {k n : ℕ} (hkn : k < n) : level k ⊆ cum n :=
    (subset_union_right : level k ⊆ cum (k + 1)).trans (hcum_mono hkn)
  have hcum_mem : ∀ n z, z ∈ cum n → ∃ k < n, z ∈ level k := by
    intro n
    induction n with
    | zero => simp [cum]
    | succ n ih =>
      intro z hz
      rcases hz with hprev | hcur
      · obtain ⟨k, hk, hzk⟩ := ih z hprev
        exact ⟨k, hk.trans (Nat.lt_succ_self n), hzk⟩
      · exact ⟨n, Nat.lt_succ_self n, hcur⟩
  have hAS : A ⊆ S := iUnion_subset fun n y hy ↦ ((hlevel_spec n).1 hy).1
  have hAdisj : A.PairwiseDisjoint (fun y ↦ y • U.sets (idx y)) := by
    rintro y₁ hy₁ y₂ hy₂ hne
    obtain ⟨n₁, hn₁⟩ := mem_iUnion.1 hy₁
    obtain ⟨n₂, hn₂⟩ := mem_iUnion.1 hy₂
    have hi₁ : idx y₁ = n₁ := ((hlevel_spec n₁).1 hn₁).2.1
    have hi₂ : idx y₂ = n₂ := ((hlevel_spec n₂).1 hn₂).2.1
    change Disjoint (y₁ • U.sets (idx y₁)) (y₂ • U.sets (idx y₂))
    rw [hi₁, hi₂]
    rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
    · rw [← hi₁]
      exact (((hlevel_spec n₂).1 hn₂).2.2 y₁ (hlevel_sub_cum hlt hn₁)).symm
    · exact (hlevel_spec n₁).2.1 hn₁ hn₂ hne
    · rw [← hi₂]
      exact ((hlevel_spec n₁).1 hn₁).2.2 y₂ (hlevel_sub_cum hgt hn₂)
  have hAcount : A.Countable :=
    countable_of_pairwiseDisjoint_measure_pos (μ := μ)
      (fun y _ ↦ U.measurableSet_smul y (idx y))
      (fun y _ ↦ by rw [U.measure_smul y (idx y)]; exact U.measure_pos (idx y))
      hAdisj
  refine ⟨A, hAS, hAcount, hAdisj, fun x hxS ↦ ?_⟩
  set n := idx x
  have hex_disj : ∃ z ∈ A, idx z ≤ idx x ∧
      ¬ Disjoint (x • U.sets (idx x)) (z • U.sets (idx z)) := by
    rcases em (∀ z ∈ cum n, Disjoint (x • U.sets n) (z • U.sets (idx z))) with hprev | hprev
    · obtain ⟨z, hz, hnd⟩ := (hlevel_spec n).2.2 x ⟨hxS, rfl, hprev⟩
      have hiz : idx z = n := ((hlevel_spec n).1 hz).2.1
      exact ⟨z, mem_iUnion.2 ⟨n, hz⟩, hiz.le, hiz ▸ hnd⟩
    · push Not at hprev
      obtain ⟨z, hzcum, hnd⟩ := hprev
      obtain ⟨k, hkn, hzk⟩ := hcum_mem n z hzcum
      exact ⟨z, mem_iUnion.2 ⟨k, hzk⟩, (((hlevel_spec k).1 hzk).2.1 ▸ hkn.le), hnd⟩
  obtain ⟨z, hzA, hle, hnd⟩ := hex_disj
  obtain ⟨w, ⟨u, hu, hwu⟩, ⟨v, hv, hwv⟩⟩ := Set.not_disjoint_iff.1 hnd
  have hu' : u ∈ U.sets (idx z) := U.antitone_sets hle hu
  change x * u = w at hwu
  change z * v = w at hwv
  have hxmem : x ∈ z • (U.sets (idx z) * (U.sets (idx z))⁻¹) := by
    refine ⟨v * u⁻¹, Set.mul_mem_mul hv (Set.inv_mem_inv.2 hu'), ?_⟩
    calc z • (v * u⁻¹) = (z * v) * u⁻¹ := (mul_assoc _ _ _).symm
      _ = (x * u) * u⁻¹ := by rw [hwv, hwu]
      _ = x := mul_inv_cancel_right x u
  exact mem_biUnion hzA hxmem

end Covering

section MaximalInequalities

section WeakType

variable {G F : Type*} [Group G] [MeasurableSpace G] {μ : Measure G} [ENorm F]

/-- **Weak-type `(1, 1)` maximal inequality** for a D-sequence: the superlevel measure satisfies
`t * μ {x | t < dSequenceMaximalFunction U f x} ≤ U.doublingConst * ∫⁻ y, ‖f y‖ₑ ∂μ`. -/
theorem mul_measure_lt_dSequenceMaximalFunction_le [MeasurableMul G] [SigmaFinite μ]
    [μ.IsMulLeftInvariant] (U : DSequence G μ) (f : G → F) (t : ℝ≥0∞) :
    t * μ {x | t < dSequenceMaximalFunction U f x} ≤
      ENNReal.ofReal U.doublingConst * ∫⁻ y, ‖f y‖ₑ ∂μ := by
  let S : Set G := {x | t < dSequenceMaximalFunction U f x}
  have hex : ∀ x : G, ∃ k : ℕ, x ∈ S → t < ⨍⁻ y in x • U.sets k, ‖f y‖ₑ ∂μ := fun x ↦ by
    by_cases hx : x ∈ S
    · obtain ⟨k, hk⟩ := lt_dSequenceMaximalFunction_iff.1 hx
      exact ⟨k, fun _ ↦ hk⟩
    · exact ⟨0, fun h ↦ absurd h hx⟩
  choose idx hidx using hex
  have hmul : ∀ x ∈ S, t * μ (x • U.sets (idx x)) ≤ ∫⁻ y in x • U.sets (idx x), ‖f y‖ₑ ∂μ := by
    intro x hx
    have hlt := hidx x hx
    rw [setLAverage_eq] at hlt
    exact (ENNReal.mul_lt_of_lt_div hlt).le
  obtain ⟨A, hAS, hAcount, hAdisj, hAcov⟩ := U.exists_countable_pairwiseDisjoint_cover S idx
  have hcount : Countable A := hAcount.to_subtype
  have hdisj : Pairwise (Function.onFun Disjoint fun y : A ↦ y.val • U.sets (idx y.val)) :=
    fun y₁ y₂ hy ↦ hAdisj y₁.property y₂.property (Subtype.coe_injective.ne hy)
  calc t * μ S
      ≤ t * μ (⋃ y ∈ A, y • (U.sets (idx y) * (U.sets (idx y))⁻¹)) := by gcongr
    _ ≤ t * ∑' y : A, μ (y.val • (U.sets (idx y.val) * (U.sets (idx y.val))⁻¹)) := by
        gcongr
        exact measure_biUnion_le μ hAcount _
    _ = ∑' y : A, t * μ (U.sets (idx y.val) * (U.sets (idx y.val))⁻¹) := by
        simp_rw [measure_smul, ENNReal.tsum_mul_left]
    _ ≤ ∑' y : A, t * (ENNReal.ofReal U.doublingConst * μ (U.sets (idx y.val))) := by
        refine _root_.tsum_le_tsum fun y ↦ mul_le_mul_right (U.measure_mul_inv_le _) t
    _ = ENNReal.ofReal U.doublingConst * ∑' y : A, t * μ (y.val • U.sets (idx y.val)) := by
        simp_rw [mul_left_comm t (ENNReal.ofReal U.doublingConst), ENNReal.tsum_mul_left,
          U.measure_smul]
    _ ≤ ENNReal.ofReal U.doublingConst *
          ∑' y : A, ∫⁻ z in y.val • U.sets (idx y.val), ‖f z‖ₑ ∂μ := by
        gcongr with y
        exact hmul y.val (hAS y.property)
    _ = ENNReal.ofReal U.doublingConst *
          ∫⁻ z in ⋃ y : A, y.val • U.sets (idx y.val), ‖f z‖ₑ ∂μ := by
        rw [lintegral_iUnion (fun y : A ↦ U.measurableSet_smul y.val (idx y.val)) hdisj]
    _ ≤ ENNReal.ofReal U.doublingConst * ∫⁻ y, ‖f y‖ₑ ∂μ :=
        mul_le_mul_right (setLIntegral_le_lintegral _ _) _

/-- The maximal function of an integrable function (`∫⁻ ‖f‖ₑ ≠ ⊤`) is finite almost everywhere. -/
theorem ae_dSequenceMaximalFunction_lt_top_of_lintegral_ne_top [MeasurableMul G] [SigmaFinite μ]
    [μ.IsMulLeftInvariant] (U : DSequence G μ) {f : G → F}
    (hf : ∫⁻ y, ‖f y‖ₑ ∂μ ≠ ⊤) : ∀ᵐ x ∂μ, dSequenceMaximalFunction U f x < ⊤ := by
  have hC : ENNReal.ofReal U.doublingConst * ∫⁻ y, ‖f y‖ₑ ∂μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf
  have hsub : ∀ t : ℝ≥0∞, t ≠ ⊤ →
      t * μ {x | dSequenceMaximalFunction U f x = ⊤} ≤
        ENNReal.ofReal U.doublingConst * ∫⁻ y, ‖f y‖ₑ ∂μ := fun t ht ↦
    le_trans
      (mul_le_mul_right (measure_mono fun x hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx ⊢
        exact lt_of_lt_of_le (lt_top_iff_ne_top.2 ht) hx.ge) t)
      (mul_measure_lt_dSequenceMaximalFunction_le U f t)
  have hm : μ {x | dSequenceMaximalFunction U f x = ⊤} = 0 := by
    by_contra hm'
    rcases eq_or_ne (μ {x | dSequenceMaximalFunction U f x = ⊤}) ⊤ with hm_top | hm_top
    · exact hC (top_le_iff.1 (by simpa [hm_top] using hsub 1 ENNReal.one_ne_top))
    · have hle := hsub ((ENNReal.ofReal U.doublingConst * ∫⁻ y, ‖f y‖ₑ ∂μ + 1) /
          μ {x | dSequenceMaximalFunction U f x = ⊤})
        (ENNReal.div_ne_top (by simp [hC]) hm')
      rw [ENNReal.div_mul_cancel hm' hm_top] at hle
      exact absurd hle (not_le.2 (ENNReal.lt_add_right hC one_ne_zero))
  rw [ae_iff]
  simpa only [not_lt, top_le_iff] using hm

/-- The D-sequence maximal function of a function in `L^p` (`1 ≤ p ≤ ∞`) is finite almost
everywhere. -/
theorem ae_dSequenceMaximalFunction_lt_top_of_memLp [MeasurableMul G] [SigmaFinite μ]
    [μ.IsMulLeftInvariant] [TopologicalSpace F] (U : DSequence G μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : G → F} (hf : MemLp f p μ) :
    ∀ᵐ x ∂μ, dSequenceMaximalFunction U f x < ⊤ := by
  have hfm : AEStronglyMeasurable f μ := hf.aestronglyMeasurable
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · exact .of_forall fun x ↦ (dSequenceMaximalFunction_le_eLpNormEssSup U f x).trans_lt
      (by simpa only [eLpNorm_exponent_top hfm] using hf.eLpNorm_lt_top)
  rcases hp.eq_or_lt with rfl | hp1
  · exact ae_dSequenceMaximalFunction_lt_top_of_lintegral_ne_top U
      (by simpa only [eLpNorm_one_eq_lintegral_eNorm hfm] using hf.eLpNorm_ne_top)
  · have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
    have hpr : 1 < p.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp1
    let g : G → ℝ≥0∞ := fun x ↦ if 1 < ‖f x‖ₑ then ‖f x‖ₑ else 0
    have hg_le (x : G) : g x ≤ ‖f x‖ₑ ^ p.toReal := by
      simp only [g]
      split_ifs with hx
      · exact ENNReal.le_rpow_self_of_one_le hx.le hpr.le
      · exact bot_le
    have hfp : ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ < ⊤ :=
      (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hp_top hfm).mp hf.eLpNorm_lt_top
    have hg_int : ∫⁻ x, ‖g x‖ₑ ∂μ ≠ ⊤ := by
      simpa only [eNorm_eq_self] using (lt_of_le_of_lt (lintegral_mono hg_le) hfp).ne
    have hfg (x : G) : ‖f x‖ₑ ≤ 1 + g x := by
      simp only [g]
      split_ifs with hx
      · exact le_add_left le_rfl
      · simpa only [add_zero] using le_of_not_gt hx
    have hM (x : G) : dSequenceMaximalFunction U f x ≤ 1 + dSequenceMaximalFunction U g x :=
      calc dSequenceMaximalFunction U f x
          ≤ dSequenceMaximalFunction U ((fun _ : G ↦ (1 : ℝ≥0∞)) + g) x :=
            dSequenceMaximalFunction_mono_ae (.of_forall fun y ↦ by
              simpa only [Pi.add_apply, eNorm_eq_self] using hfg y)
        _ ≤ dSequenceMaximalFunction U (fun _ : G ↦ (1 : ℝ≥0∞)) x +
              dSequenceMaximalFunction U g x :=
            dSequenceMaximalFunction_add_le aemeasurable_const x
        _ = 1 + dSequenceMaximalFunction U g x := by
            rw [dSequenceMaximalFunction_const]
            simp only [eNorm_eq_self]
    exact (ae_dSequenceMaximalFunction_lt_top_of_lintegral_ne_top U hg_int).mono fun x hx ↦
      (hM x).trans_lt (ENNReal.add_lt_top.2 ⟨by finiteness, hx⟩)

end WeakType

section StrongType

/-- **Strong-type `(p, p)` maximal inequality** (`1 < p < ∞`) for a D-sequence, deduced from the
weak-type `(1, 1)` and `L^∞` endpoint bounds via Marcinkiewicz interpolation. -/
theorem lintegral_rpow_dSequenceMaximalFunction_le {G F : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] {μ : Measure G} [SigmaFinite μ] [μ.IsMulLeftInvariant] [MeasurableSpace F]
    [TopologicalSpace F] [OpensMeasurableSpace F] [ESeminormedAddMonoid F] (U : DSequence G μ)
    {p : ℝ} (hp : 1 < p) {f : G → F} (hf : AEMeasurable f μ) :
    ∫⁻ x, dSequenceMaximalFunction U f x ^ p ∂μ ≤
      ENNReal.ofReal (p * (2⁻¹ : ℝ) ^ (1 - p) / (p - 1)) *
        (ENNReal.ofReal 2 * ENNReal.ofReal U.doublingConst) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  have hmain := TauCeti.lintegral_rpow_le_of_mul_meas_lt_le_of_le_eLpNormEssSup
    (T := fun g ↦ dSequenceMaximalFunction U g) (A := ENNReal.ofReal U.doublingConst)
    (b := 1) (c := 2⁻¹) (d := 2⁻¹) hf
    (measurable_dSequenceMaximalFunction U hf.eNorm).aemeasurable hp
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun g _ hg _ ↦ .of_forall fun y ↦ dSequenceMaximalFunction_add_le hg.eNorm y)
    (fun g _ s ↦ mul_measure_lt_dSequenceMaximalFunction_le U g s)
    (fun g _ ↦ .of_forall fun y ↦ by
      simpa only [ENNReal.ofReal_one, one_mul] using
        dSequenceMaximalFunction_le_eLpNormEssSup U g y)
  simpa only [show (2⁻¹ : ℝ)⁻¹ = 2 by norm_num] using hmain

end StrongType

end MaximalInequalities

end MeasureTheory
