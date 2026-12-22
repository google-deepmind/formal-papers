module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import Mathlib.Topology.Instances.ZMod

/-!
# Vilenkin Groups, Generalized Radix Expansions, and Haar Cylinder Measures

This module develops the foundational measure-theoretic, topological, and arithmetic theory of
zero-dimensional compact abelian Vilenkin groups associated with a radix sequence
$m = (m_k)_{k \in \mathbb{N}}$ satisfying $m_k \ge 2$ for every $k \in \mathbb{N}$.

Given such a sequence $m$, the Vilenkin group $G_m = \prod_{k=0}^\infty \mathbb{Z}/m_k\mathbb{Z}$
carries the product topology of the discrete cyclic groups $\mathbb{Z}/m_k\mathbb{Z}$, making $G_m$
a compact Hausdorff topological abelian group, together with the infinite product probability
measure $\mu_m = \bigotimes_{k=0}^\infty \mu_{m,k}$ of the uniform probability measures on the
factors, which is the unique normalized additive Haar measure on $G_m$. Alongside $G_m$, the
generalized place-value moduli $M_0 = 1$, $M_{k+1} = m_k M_k$ govern both the unique $m$-ary
expansion $n = \sum_{j=0}^\infty n_j M_j$ ($0 \le n_j < m_j$) of natural numbers and the Haar
measures $\mu_m(I_n(x)) = M_n^{-1}$ of the basic clopen cylinder cosets
$I_n(x) = \{y \in G_m : \forall k < n,\, y_k = x_k\}$ and concentric shells
$I_s(0) \setminus I_{s+1}(0)$.

## Main declarations

* `PaperLib.VilenkinSystem.IsVilenkinSeq`, `PaperLib.VilenkinSystem.IsBoundedVilenkinSeq`,
  `PaperLib.VilenkinSystem.vilenkinSupBound`: Vilenkin radix sequences ($m_k \ge 2$), bounded
  Vilenkin sequences ($\sup_k m_k < \infty$), and their supremum bound, instantiated on the dyadic
  Walsh sequence (`PaperLib.VilenkinSystem.walshSeq`), constant-$q$ sequences
  (`PaperLib.VilenkinSystem.constVilenkinSeq`), periodic mixed-radix sequences
  (`PaperLib.VilenkinSystem.mixedVilenkinSeq`), and the unbounded Cantor radix sequence
  (`PaperLib.VilenkinSystem.cantorUnboundedSeq`).
* `PaperLib.VilenkinSystem.VilenkinGroup`, `PaperLib.VilenkinSystem.vilenkinCoordMeasure`,
  `PaperLib.VilenkinSystem.vilenkinMeasure`: the compact abelian group $\prod_{k \in \mathbb{N}}
  \mathbb{Z}/m_k\mathbb{Z}$, its uniform coordinate probability measures, and its infinite-product
  normalized additive Haar probability measure, together with left/right translation invariance,
  negation invariance, measure-preserving group translations
  (`PaperLib.VilenkinSystem.VilenkinGroup.measurePreserving_add_left`,
  `PaperLib.VilenkinSystem.VilenkinGroup.measurePreserving_add_right`,
  `PaperLib.VilenkinSystem.VilenkinGroup.measurePreserving_neg`,
  `PaperLib.VilenkinSystem.VilenkinGroup.measurePreserving_sub_left`,
  `PaperLib.VilenkinSystem.VilenkinGroup.measurePreserving_sub_right`,
  `PaperLib.VilenkinSystem.vilenkinMeasure_measurePreserving_add_left`,
  `PaperLib.VilenkinSystem.vilenkinMeasure_measurePreserving_add_right`,
  `PaperLib.VilenkinSystem.vilenkinMeasure_measurePreserving_neg`,
  `PaperLib.VilenkinSystem.vilenkinMeasure_measurePreserving_sub_left`), and
  `PaperLib.VilenkinSystem.instIsAddHaarMeasureVilenkinMeasure`.
* `PaperLib.VilenkinSystem.vilenkinModulus`, `PaperLib.VilenkinSystem.vilenkinDigit`,
  `PaperLib.VilenkinSystem.vilenkinOrder`: the generalized radix moduli $M_k = \prod_{j < k} m_j$,
  the $k$-th $m$-ary digit $n_k = \lfloor n / M_k \rfloor \bmod m_k$, existence and uniqueness of
  $m$-ary expansions (`PaperLib.VilenkinSystem.sum_vilenkinDigit_mul_vilenkinModulus`,
  `PaperLib.VilenkinSystem.tsum_vilenkinDigit_mul_vilenkinModulus`,
  `PaperLib.VilenkinSystem.eq_vilenkinDigit_of_sum_eq`), and highest nonzero digit index bounds
  (`PaperLib.VilenkinSystem.vilenkinModulus_vilenkinOrder_le`,
  `PaperLib.VilenkinSystem.lt_vilenkinModulus_vilenkinOrder_succ`).
* `PaperLib.VilenkinSystem.vilenkinInterval`, `PaperLib.VilenkinSystem.vilenkinZeroInterval`:
  basic clopen cylinder intervals $I_n(x)$ and subgroup neighborhoods $I_n(0)$, their ultrametric
  nested-or-disjoint dichotomy (`PaperLib.VilenkinSystem.vilenkinInterval_subset_or_disjoint`),
  exact Haar measure $\mu_m(I_n(x)) = M_n^{-1}$
  (`PaperLib.VilenkinSystem.vilenkinMeasure_vilenkinInterval`), and the pairwise disjoint shell
  decomposition of $I_N(0)^c$
  (`PaperLib.VilenkinSystem.compl_vilenkinZeroInterval_eq_biUnion_shells`,
  `PaperLib.VilenkinSystem.pairwiseDisjoint_vilenkinShells`).

## References

* George Tephnadze, *A note on the Vilenkin-Fourier coefficients*, arXiv:1410.7075 (2014)
  (source licensed under CC-PDDC).
-/

open scoped ENNReal Topology

namespace PaperLib.VilenkinSystem

open MeasureTheory

public section

/-! ### Vilenkin Radix Sequences and Canonical Benchmarks -/

/-- A sequence `m : ℕ → ℕ` is a Vilenkin radix sequence if `2 ≤ m k` for every coordinate `k`. -/
class IsVilenkinSeq (m : ℕ → ℕ) : Prop where
  /-- Every coordinate radix in a Vilenkin sequence is at least `2`. -/
  two_le : ∀ k, 2 ≤ m k

/-- Characterization of `IsVilenkinSeq m` by `∀ k, 2 ≤ m k`. -/
@[grind =]
theorem isVilenkinSeq_iff {m : ℕ → ℕ} : IsVilenkinSeq m ↔ ∀ k, 2 ≤ m k :=
  ⟨fun h ↦ h.two_le, fun h ↦ ⟨h⟩⟩

/-- Every radix `m k` in a Vilenkin sequence is strictly positive. -/
theorem IsVilenkinSeq.pos {m : ℕ → ℕ} [IsVilenkinSeq m] (k : ℕ) : 0 < m k := by
  have hk := IsVilenkinSeq.two_le (m := m) k; omega

/-- Every radix `m k` in a Vilenkin sequence is strictly greater than `1`. -/
theorem IsVilenkinSeq.one_lt {m : ℕ → ℕ} [IsVilenkinSeq m] (k : ℕ) : 1 < m k := by
  have hk := IsVilenkinSeq.two_le (m := m) k; omega

/-- Every radix `m k` in a Vilenkin sequence is nonzero. -/
theorem IsVilenkinSeq.ne_zero {m : ℕ → ℕ} [IsVilenkinSeq m] (k : ℕ) : m k ≠ 0 :=
  (IsVilenkinSeq.pos k).ne'

/-- Every coordinate modulus `m k` of a Vilenkin sequence carries a `NeZero` instance. -/
scoped instance instNeZeroVilenkinSeq {m : ℕ → ℕ} [IsVilenkinSeq m] (k : ℕ) : NeZero (m k) :=
  ⟨IsVilenkinSeq.ne_zero k⟩

/-- Every coordinate modulus `m k` of a Vilenkin sequence satisfies `Fact (1 < m k)`. -/
local instance instFactOneLtVilenkinSeq {m : ℕ → ℕ} [IsVilenkinSeq m] (k : ℕ) :
    Fact (1 < m k) :=
  ⟨IsVilenkinSeq.one_lt k⟩

/-- A Vilenkin radix sequence `m : ℕ → ℕ` is bounded if `{m k | k : ℕ}` is bounded above in `ℕ`. -/
class IsBoundedVilenkinSeq (m : ℕ → ℕ) : Prop extends IsVilenkinSeq m where
  /-- The set of coordinate radices is bounded above in `ℕ`. -/
  bddAbove_range : BddAbove (Set.range m)

/-- Characterization of `IsBoundedVilenkinSeq m` as `IsVilenkinSeq m` with bounded range. -/
@[grind =]
theorem isBoundedVilenkinSeq_iff {m : ℕ → ℕ} :
    IsBoundedVilenkinSeq m ↔ IsVilenkinSeq m ∧ BddAbove (Set.range m) :=
  ⟨fun h ↦ ⟨h.toIsVilenkinSeq, h.bddAbove_range⟩, fun h ↦ @IsBoundedVilenkinSeq.mk m h.1 h.2⟩

/-- The supremum radix bound `sup_k m k` of a sequence `m : ℕ → ℕ`. -/
noncomputable def vilenkinSupBound (m : ℕ → ℕ) : ℕ := sSup (Set.range m)

theorem vilenkinSupBound_def (m : ℕ → ℕ) : vilenkinSupBound m = sSup (Set.range m) := by rfl

/-- Every coordinate radix `m k` of a bounded Vilenkin sequence is at most `vilenkinSupBound m`. -/
theorem le_vilenkinSupBound {m : ℕ → ℕ} [IsBoundedVilenkinSeq m] (k : ℕ) :
    m k ≤ vilenkinSupBound m :=
  le_csSup IsBoundedVilenkinSeq.bddAbove_range (Set.mem_range_self k)

/-- Upper-bound characterization for `vilenkinSupBound m` on a bounded Vilenkin sequence. -/
theorem vilenkinSupBound_le_iff {m : ℕ → ℕ} [IsBoundedVilenkinSeq m] {B : ℕ} :
    vilenkinSupBound m ≤ B ↔ ∀ k, m k ≤ B := by
  rw [vilenkinSupBound_def, csSup_le_iff IsBoundedVilenkinSeq.bddAbove_range (Set.range_nonempty m),
    Set.forall_mem_range]

/-- The supremum bound of a bounded Vilenkin sequence is at least `2`. -/
theorem two_le_vilenkinSupBound {m : ℕ → ℕ} [IsBoundedVilenkinSeq m] :
    2 ≤ vilenkinSupBound m :=
  (IsVilenkinSeq.two_le 0).trans (le_vilenkinSupBound 0)

/-- The supremum bound of a bounded Vilenkin sequence is strictly positive. -/
theorem vilenkinSupBound_pos {m : ℕ → ℕ} [IsBoundedVilenkinSeq m] : 0 < vilenkinSupBound m := by
  have h := two_le_vilenkinSupBound (m := m); omega

/-- The dyadic Walsh radix sequence `m k = 2` for all `k : ℕ`. -/
def walshSeq : ℕ → ℕ := fun _ ↦ 2

theorem walshSeq_def : walshSeq = fun _ ↦ 2 := by rfl

@[simp, grind =] theorem walshSeq_apply (k : ℕ) : walshSeq k = 2 := by rfl

/-- The dyadic Walsh sequence is a bounded Vilenkin radix sequence. -/
instance instIsBoundedVilenkinSeqWalshSeq : IsBoundedVilenkinSeq walshSeq where
  two_le _ := le_rfl
  bddAbove_range := ⟨2, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩

@[simp] theorem vilenkinSupBound_walshSeq : vilenkinSupBound walshSeq = 2 :=
  le_antisymm (vilenkinSupBound_le_iff.2 fun _ ↦ le_rfl) (le_vilenkinSupBound (m := walshSeq) 0)

/-- The constant radix sequence `m k = q` for all `k : ℕ`. -/
def constVilenkinSeq (q : ℕ) : ℕ → ℕ := fun _ ↦ q

theorem constVilenkinSeq_def (q : ℕ) : constVilenkinSeq q = fun _ ↦ q := by rfl

@[simp, grind =] theorem constVilenkinSeq_apply (q k : ℕ) : constVilenkinSeq q k = q := by rfl

theorem isVilenkinSeq_constVilenkinSeq {q : ℕ} :
    IsVilenkinSeq (constVilenkinSeq q) ↔ 2 ≤ q :=
  ⟨fun h ↦ h.two_le 0, fun hq ↦ ⟨fun _ ↦ hq⟩⟩

theorem isBoundedVilenkinSeq_constVilenkinSeq {q : ℕ} :
    IsBoundedVilenkinSeq (constVilenkinSeq q) ↔ 2 ≤ q := by
  rw [isBoundedVilenkinSeq_iff, isVilenkinSeq_constVilenkinSeq]
  exact ⟨fun h ↦ h.1, fun hq ↦ ⟨hq, ⟨q, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩⟩

/-- For `2 ≤ q`, the supremum bound of `constVilenkinSeq q` equals `q`. -/
theorem vilenkinSupBound_constVilenkinSeq {q : ℕ} (hq : 2 ≤ q) :
    vilenkinSupBound (constVilenkinSeq q) = q := by
  have : IsBoundedVilenkinSeq (constVilenkinSeq q) := isBoundedVilenkinSeq_constVilenkinSeq.2 hq
  exact le_antisymm (vilenkinSupBound_le_iff.2 fun _ ↦ le_rfl)
    (le_vilenkinSupBound (m := constVilenkinSeq q) 0)

/-- The periodic mixed-radix Vilenkin sequence `m k = 2 + k % 3`, cycling through `2, 3, 4`. -/
def mixedVilenkinSeq : ℕ → ℕ := fun k ↦ 2 + k % 3

theorem mixedVilenkinSeq_def : mixedVilenkinSeq = fun k ↦ 2 + k % 3 := by rfl

@[simp, grind =] theorem mixedVilenkinSeq_apply (k : ℕ) : mixedVilenkinSeq k = 2 + k % 3 := by rfl

/-- The periodic mixed-radix sequence `mixedVilenkinSeq` is a bounded Vilenkin sequence. -/
instance instIsBoundedVilenkinSeqMixedVilenkinSeq : IsBoundedVilenkinSeq mixedVilenkinSeq where
  two_le k := Nat.le_add_right 2 (k % 3)
  bddAbove_range := ⟨4, by rintro _ ⟨k, rfl⟩; simp only [mixedVilenkinSeq_apply]; omega⟩

@[simp] theorem vilenkinSupBound_mixedVilenkinSeq : vilenkinSupBound mixedVilenkinSeq = 4 := by
  refine le_antisymm (vilenkinSupBound_le_iff.2 fun k ↦ ?_) ?_
  · simp only [mixedVilenkinSeq_apply]; omega
  · simpa using le_vilenkinSupBound (m := mixedVilenkinSeq) 2

/-- The Cantor-type unbounded Vilenkin radix sequence `m k = k + 2`. -/
def cantorUnboundedSeq : ℕ → ℕ := fun k ↦ k + 2

theorem cantorUnboundedSeq_def : cantorUnboundedSeq = fun k ↦ k + 2 := by rfl

@[simp, grind =] theorem cantorUnboundedSeq_apply (k : ℕ) : cantorUnboundedSeq k = k + 2 := by rfl

/-- The Cantor sequence `m k = k + 2` is an unbounded Vilenkin radix sequence. -/
instance instIsVilenkinSeqCantorUnboundedSeq : IsVilenkinSeq cantorUnboundedSeq where
  two_le k := Nat.le_add_left 2 k

/-- The Cantor Vilenkin sequence `m k = k + 2` is not a bounded Vilenkin sequence. -/
theorem not_isBoundedVilenkinSeq_cantorUnboundedSeq :
    ¬ IsBoundedVilenkinSeq cantorUnboundedSeq := by
  intro h
  have hle := le_vilenkinSupBound (m := cantorUnboundedSeq) (vilenkinSupBound cantorUnboundedSeq)
  simp only [cantorUnboundedSeq_apply] at hle
  omega

/-! ### Vilenkin Group and Normalized Haar Probability Measure -/

/-- The Vilenkin group associated with a sequence `m : ℕ → ℕ`, realized as the Cartesian product
`∀ k : ℕ, ZMod (m k)` endowed with pointwise addition, product topology, and product Borel
measurable structure. When `[IsVilenkinSeq m]` holds, `VilenkinGroup m` is a compact Hausdorff
topological abelian group. -/
abbrev VilenkinGroup (m : ℕ → ℕ) : Type := ∀ k : ℕ, ZMod (m k)

section CoordAndHaarMeasure

variable {m : ℕ → ℕ}

/-- The normalized uniform probability measure on the `k`-th coordinate group `ZMod (m k)` of a
Vilenkin group, assigning mass `(m k)⁻¹` to each residue class when `0 < m k`. -/
noncomputable def vilenkinCoordMeasure (m : ℕ → ℕ) (k : ℕ) :
    Measure (ZMod (m k)) :=
  ProbabilityTheory.uniformOn Set.univ

theorem vilenkinCoordMeasure_def (m : ℕ → ℕ) (k : ℕ) :
    vilenkinCoordMeasure m k = ProbabilityTheory.uniformOn Set.univ := by rfl

/-- Each coordinate measure `vilenkinCoordMeasure m k` is a probability measure on `ZMod (m k)`. -/
instance instIsProbabilityMeasureVilenkinCoordMeasure [IsVilenkinSeq m] (k : ℕ) :
    IsProbabilityMeasure (vilenkinCoordMeasure m k) := by
  rw [vilenkinCoordMeasure_def]; infer_instance

/-- Evaluation of `vilenkinCoordMeasure m k` on `s ⊆ ZMod (m k)` equals `s.ncard / m k`. -/
theorem vilenkinCoordMeasure_apply [IsVilenkinSeq m] (k : ℕ) (s : Set (ZMod (m k))) :
    vilenkinCoordMeasure m k s = (s.ncard : ℝ≥0∞) / (m k : ℝ≥0∞) := by
  rw [vilenkinCoordMeasure_def, ProbabilityTheory.uniformOn_univ, ZMod.card,
    Measure.count_apply MeasurableSet.of_discrete, ← Set.Finite.cast_ncard_eq s.toFinite,
    ENat.toENNReal_coe]

@[simp]
theorem vilenkinCoordMeasure_singleton [IsVilenkinSeq m] (k : ℕ) (j : ZMod (m k)) :
    vilenkinCoordMeasure m k {j} = (m k : ℝ≥0∞)⁻¹ := by
  rw [vilenkinCoordMeasure_apply, Set.ncard_singleton, Nat.cast_one, one_div]

@[simp]
theorem measureReal_vilenkinCoordMeasure_singleton [IsVilenkinSeq m] (k : ℕ) (j : ZMod (m k)) :
    (vilenkinCoordMeasure m k).real {j} = (m k : ℝ)⁻¹ := by
  rw [Measure.real_def, vilenkinCoordMeasure_singleton, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Left translation on `ZMod (m k)` preserves `vilenkinCoordMeasure m k`. -/
theorem vilenkinCoordMeasure_map_add_left [IsVilenkinSeq m] (k : ℕ) (j : ZMod (m k)) :
    Measure.map (j + ·) (vilenkinCoordMeasure m k) = vilenkinCoordMeasure m k := by
  refine Measure.ext_of_singleton fun x ↦ ?_
  have hpre : (j + ·) ⁻¹' ({x} : Set (ZMod (m k))) = {-j + x} := by
    ext y; simp [eq_neg_add_iff_add_eq]
  rw [Measure.map_apply (measurable_const_add j) (measurableSet_singleton x), hpre,
    vilenkinCoordMeasure_singleton, vilenkinCoordMeasure_singleton]

/-- Right translation on `ZMod (m k)` preserves `vilenkinCoordMeasure m k`. -/
theorem vilenkinCoordMeasure_map_add_right [IsVilenkinSeq m] (k : ℕ) (j : ZMod (m k)) :
    Measure.map (· + j) (vilenkinCoordMeasure m k) = vilenkinCoordMeasure m k := by
  simpa only [add_comm _ j] using vilenkinCoordMeasure_map_add_left (m := m) k j

/-- Negation on `ZMod (m k)` preserves `vilenkinCoordMeasure m k`. -/
theorem vilenkinCoordMeasure_map_neg [IsVilenkinSeq m] (k : ℕ) :
    Measure.map (- ·) (vilenkinCoordMeasure m k) = vilenkinCoordMeasure m k := by
  refine Measure.ext_of_singleton fun x ↦ ?_
  have hpre : (- ·) ⁻¹' ({x} : Set (ZMod (m k))) = {-x} := by ext y; simp
  rw [Measure.map_apply measurable_neg (measurableSet_singleton x), hpre,
    vilenkinCoordMeasure_singleton, vilenkinCoordMeasure_singleton]

/-- Left-addition invariance of `vilenkinCoordMeasure m k`. -/
instance instIsAddLeftInvariantVilenkinCoordMeasure [IsVilenkinSeq m] (k : ℕ) :
    Measure.IsAddLeftInvariant (vilenkinCoordMeasure m k) :=
  ⟨vilenkinCoordMeasure_map_add_left k⟩

/-- Right-addition invariance of `vilenkinCoordMeasure m k`. -/
instance instIsAddRightInvariantVilenkinCoordMeasure [IsVilenkinSeq m] (k : ℕ) :
    Measure.IsAddRightInvariant (vilenkinCoordMeasure m k) :=
  ⟨vilenkinCoordMeasure_map_add_right k⟩

/-- Negation invariance of `vilenkinCoordMeasure m k`. -/
instance instIsNegInvariantVilenkinCoordMeasure [IsVilenkinSeq m] (k : ℕ) :
    Measure.IsNegInvariant (vilenkinCoordMeasure m k) :=
  ⟨vilenkinCoordMeasure_map_neg k⟩

/-- The normalized Haar probability measure on `VilenkinGroup m`, constructed as the infinite
product measure `Measure.infinitePi (vilenkinCoordMeasure m)`. -/
noncomputable def vilenkinMeasure (m : ℕ → ℕ) : Measure (VilenkinGroup m) :=
  Measure.infinitePi (vilenkinCoordMeasure m)

theorem vilenkinMeasure_def (m : ℕ → ℕ) :
    vilenkinMeasure m = Measure.infinitePi (vilenkinCoordMeasure m) := by rfl

/-- The Vilenkin measure `vilenkinMeasure m` is a probability measure on `VilenkinGroup m`. -/
instance instIsProbabilityMeasureVilenkinMeasure [IsVilenkinSeq m] :
    IsProbabilityMeasure (vilenkinMeasure m) := by
  rw [vilenkinMeasure_def]; infer_instance

/-- The Vilenkin measure is invariant under left group translation on `VilenkinGroup m`. -/
instance instIsAddLeftInvariantVilenkinMeasure [IsVilenkinSeq m] :
    Measure.IsAddLeftInvariant (vilenkinMeasure m) where
  map_add_left_eq_self x := by
    have hfun : (x + · : VilenkinGroup m → VilenkinGroup m) = fun y i ↦ x i + y i := rfl
    rw [vilenkinMeasure_def, hfun,
      Measure.infinitePi_map_pi (vilenkinCoordMeasure m) (fun k ↦ measurable_const_add (x k))]
    simp_rw [vilenkinCoordMeasure_map_add_left]

/-- The Vilenkin measure is invariant under right group translation on `VilenkinGroup m`. -/
instance instIsAddRightInvariantVilenkinMeasure [IsVilenkinSeq m] :
    Measure.IsAddRightInvariant (vilenkinMeasure m) where
  map_add_right_eq_self x := by
    have hcomm : (· + x : VilenkinGroup m → VilenkinGroup m) = (x + ·) :=
      funext fun y ↦ add_comm y x
    rw [hcomm, map_add_left_eq_self]

/-- The Vilenkin measure is invariant under group negation on `VilenkinGroup m`. -/
instance instIsNegInvariantVilenkinMeasure [IsVilenkinSeq m] :
    Measure.IsNegInvariant (vilenkinMeasure m) where
  neg_eq_self := by
    have hfun : (Neg.neg : VilenkinGroup m → VilenkinGroup m) = fun y i ↦ -y i := rfl
    rw [Measure.neg_def, vilenkinMeasure_def, hfun,
      Measure.infinitePi_map_pi (vilenkinCoordMeasure m) (fun _ ↦ measurable_neg)]
    simp_rw [vilenkinCoordMeasure_map_neg]

/-- The infinite-product probability measure `vilenkinMeasure m` is a normalized additive Haar
measure on the compact topological group `VilenkinGroup m`. -/
instance instIsAddHaarMeasureVilenkinMeasure [IsVilenkinSeq m] :
    Measure.IsAddHaarMeasure (vilenkinMeasure m) :=
  Measure.isAddHaarMeasure_of_isCompact_nonempty_interior (vilenkinMeasure m) Set.univ
    isCompact_univ (by simp) (by simp) (measure_ne_top _ _)

namespace VilenkinGroup

/-- Left translation `t ↦ x + t` preserves `vilenkinMeasure m`. -/
theorem measurePreserving_add_left [IsVilenkinSeq m] (x : VilenkinGroup m) :
    MeasurePreserving (x + ·) (vilenkinMeasure m) (vilenkinMeasure m) :=
  MeasureTheory.measurePreserving_add_left (vilenkinMeasure m) x

/-- Right translation `t ↦ t + x` preserves `vilenkinMeasure m`. -/
theorem measurePreserving_add_right [IsVilenkinSeq m] (x : VilenkinGroup m) :
    MeasurePreserving (· + x) (vilenkinMeasure m) (vilenkinMeasure m) :=
  MeasureTheory.measurePreserving_add_right (vilenkinMeasure m) x

/-- Group negation `t ↦ -t` preserves `vilenkinMeasure m`. -/
theorem measurePreserving_neg [IsVilenkinSeq m] :
    MeasurePreserving (- ·) (vilenkinMeasure m) (vilenkinMeasure m) :=
  Measure.measurePreserving_neg (vilenkinMeasure m)

/-- Convolution reflection `t ↦ x - t` preserves `vilenkinMeasure m`. -/
theorem measurePreserving_sub_left [IsVilenkinSeq m] (x : VilenkinGroup m) :
    MeasurePreserving (fun t ↦ x - t) (vilenkinMeasure m) (vilenkinMeasure m) :=
  Measure.measurePreserving_sub_left (vilenkinMeasure m) x

/-- Right subtraction `t ↦ t - x` preserves `vilenkinMeasure m`. -/
theorem measurePreserving_sub_right [IsVilenkinSeq m] (x : VilenkinGroup m) :
    MeasurePreserving (· - x) (vilenkinMeasure m) (vilenkinMeasure m) :=
  MeasureTheory.measurePreserving_sub_right (vilenkinMeasure m) x

end VilenkinGroup

/-- Left translation `t ↦ x + t` preserves `vilenkinMeasure m`. -/
theorem vilenkinMeasure_measurePreserving_add_left [IsVilenkinSeq m] (x : VilenkinGroup m) :
    MeasurePreserving (x + ·) (vilenkinMeasure m) (vilenkinMeasure m) :=
  VilenkinGroup.measurePreserving_add_left x

/-- Right translation `t ↦ t + x` preserves `vilenkinMeasure m`. -/
theorem vilenkinMeasure_measurePreserving_add_right [IsVilenkinSeq m] (x : VilenkinGroup m) :
    MeasurePreserving (· + x) (vilenkinMeasure m) (vilenkinMeasure m) :=
  VilenkinGroup.measurePreserving_add_right x

/-- Group negation `t ↦ -t` preserves `vilenkinMeasure m`. -/
theorem vilenkinMeasure_measurePreserving_neg [IsVilenkinSeq m] :
    MeasurePreserving (- ·) (vilenkinMeasure m) (vilenkinMeasure m) :=
  VilenkinGroup.measurePreserving_neg

/-- Convolution reflection `t ↦ x - t` preserves `vilenkinMeasure m`. -/
theorem vilenkinMeasure_measurePreserving_sub_left [IsVilenkinSeq m] (x : VilenkinGroup m) :
    MeasurePreserving (fun t ↦ x - t) (vilenkinMeasure m) (vilenkinMeasure m) :=
  VilenkinGroup.measurePreserving_sub_left x

end CoordAndHaarMeasure

/-! ### Generalized Number System $(M_k)$ and Unique $m$-ary Expansion -/

/-- The generalized Vilenkin place-value modulus sequence $M_0 = 1$, $M_{k+1} = m_k M_k$. -/
def vilenkinModulus (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => m k * vilenkinModulus m k

theorem vilenkinModulus_def (m : ℕ → ℕ) (k : ℕ) :
    vilenkinModulus m k = match k with
      | 0 => 1
      | j + 1 => m j * vilenkinModulus m j := by
  cases k <;> rfl

@[simp, grind =] theorem vilenkinModulus_zero (m : ℕ → ℕ) : vilenkinModulus m 0 = 1 := by rfl

@[simp, grind =]
theorem vilenkinModulus_succ (m : ℕ → ℕ) (k : ℕ) :
    vilenkinModulus m (k + 1) = m k * vilenkinModulus m k := by rfl

section ModulusAndDigits

variable {m : ℕ → ℕ}

/-- Explicit product formula $M_k = \prod_{j=0}^{k-1} m_j$ for the Vilenkin modulus. -/
theorem vilenkinModulus_eq_prod_range (m : ℕ → ℕ) (k : ℕ) :
    vilenkinModulus m k = ∏ j ∈ Finset.range k, m j := by
  induction k with
  | zero => simp
  | succ k ih => rw [vilenkinModulus_succ, ih, Finset.prod_range_succ, mul_comm]

/-- Every Vilenkin modulus $M_k$ of a Vilenkin sequence is strictly positive. -/
theorem vilenkinModulus_pos [IsVilenkinSeq m] (k : ℕ) : 0 < vilenkinModulus m k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => rw [vilenkinModulus_succ]; exact Nat.mul_pos (IsVilenkinSeq.pos k) ih

/-- Every Vilenkin modulus $M_k$ of a Vilenkin sequence is nonzero. -/
theorem vilenkinModulus_ne_zero [IsVilenkinSeq m] (k : ℕ) : vilenkinModulus m k ≠ 0 :=
  (vilenkinModulus_pos k).ne'

/-- `NeZero` instance for `vilenkinModulus m k` when `[IsVilenkinSeq m]`. -/
instance instNeZeroVilenkinModulus [IsVilenkinSeq m] (k : ℕ) : NeZero (vilenkinModulus m k) :=
  ⟨vilenkinModulus_ne_zero k⟩

/-- Exponential growth bound $2^k \le M_k$ for any Vilenkin radix sequence. -/
theorem two_pow_le_vilenkinModulus [IsVilenkinSeq m] (k : ℕ) : 2 ^ k ≤ vilenkinModulus m k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', vilenkinModulus_succ]
    exact Nat.mul_le_mul (IsVilenkinSeq.two_le k) ih

/-- Strict bound $k < M_k$ for all $k \in \mathbb{N}$ when `m` is a Vilenkin sequence. -/
theorem lt_vilenkinModulus_self [IsVilenkinSeq m] (k : ℕ) : k < vilenkinModulus m k :=
  Nat.lt_two_pow_self.trans_le (two_pow_le_vilenkinModulus k)

/-- The Vilenkin modulus sequence $k \mapsto M_k$ is strictly increasing under `[IsVilenkinSeq m]`.
-/
theorem strictMono_vilenkinModulus [IsVilenkinSeq m] : StrictMono (vilenkinModulus m) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rw [vilenkinModulus_succ]
    exact lt_mul_of_one_lt_left (vilenkinModulus_pos k) (IsVilenkinSeq.one_lt k)

/-- The Vilenkin modulus sequence $k \mapsto M_k$ is monotone under `[IsVilenkinSeq m]`. -/
theorem vilenkinModulus_mono [IsVilenkinSeq m] : Monotone (vilenkinModulus m) :=
  strictMono_vilenkinModulus.monotone

/-- Divisibility tower $M_j \mid M_k$ whenever $j \le k$. -/
theorem dvd_vilenkinModulus_of_le {j k : ℕ} (h : j ≤ k) :
    vilenkinModulus m j ∣ vilenkinModulus m k := by
  induction h with
  | refl => exact dvd_rfl
  | step _ ih => rw [vilenkinModulus_succ]; exact ih.trans (dvd_mul_left _ _)

/-- Ratio bound $M_{k+1} \le (\sup_j m_j) \cdot M_k$ for a bounded Vilenkin sequence. -/
theorem vilenkinModulus_succ_le_supBound_mul [IsBoundedVilenkinSeq m] (k : ℕ) :
    vilenkinModulus m (k + 1) ≤ vilenkinSupBound m * vilenkinModulus m k :=
  Nat.mul_le_mul_right _ (le_vilenkinSupBound k)

/-- Telescoping identity $\sum_{j=0}^{N-1} (m_j - 1) M_j = M_N - 1$ for maximal $m$-ary digits. -/
theorem sum_pred_mul_vilenkinModulus [IsVilenkinSeq m] (N : ℕ) :
    ∑ j ∈ Finset.range N, (m j - 1) * vilenkinModulus m j = vilenkinModulus m N - 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, vilenkinModulus_succ, Nat.sub_mul, one_mul]
    have hM : 1 ≤ vilenkinModulus m N := vilenkinModulus_pos N
    have hmul : vilenkinModulus m N ≤ m N * vilenkinModulus m N :=
      Nat.le_mul_of_pos_left _ (IsVilenkinSeq.pos N)
    omega

/-- The $k$-th generalized $m$-ary digit $\lfloor n / M_k \rfloor \bmod m_k$ of $n \in \mathbb{N}$.
-/
def vilenkinDigit (m : ℕ → ℕ) (n k : ℕ) : ℕ := (n / vilenkinModulus m k) % m k

theorem vilenkinDigit_def (m : ℕ → ℕ) (n k : ℕ) :
    vilenkinDigit m n k = (n / vilenkinModulus m k) % m k := by rfl

@[simp, grind =]
theorem vilenkinDigit_zero (m : ℕ → ℕ) (k : ℕ) : vilenkinDigit m 0 k = 0 := by
  simp [vilenkinDigit_def]

/-- Every $m$-ary digit `vilenkinDigit m n k` is strictly less than `m k`. -/
theorem vilenkinDigit_lt [IsVilenkinSeq m] (n k : ℕ) : vilenkinDigit m n k < m k :=
  Nat.mod_lt _ (IsVilenkinSeq.pos k)

/-- Every $m$-ary digit `vilenkinDigit m n k` is at most `m k - 1`. -/
theorem vilenkinDigit_le_pred [IsVilenkinSeq m] (n k : ℕ) : vilenkinDigit m n k ≤ m k - 1 :=
  Nat.le_sub_one_of_lt (vilenkinDigit_lt n k)

/-- High-order $m$-ary digits vanish whenever $n < M_k$. -/
theorem vilenkinDigit_eq_zero_of_lt {n k : ℕ} (h : n < vilenkinModulus m k) :
    vilenkinDigit m n k = 0 := by
  rw [vilenkinDigit_def, Nat.div_eq_of_lt h, Nat.zero_mod]

/-- The $m$-ary digits of a place-value modulus $M_k$ are Kronecker deltas $\delta_{j,k}$. -/
theorem vilenkinDigit_vilenkinModulus [IsVilenkinSeq m] (k j : ℕ) :
    vilenkinDigit m (vilenkinModulus m k) j = if j = k then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [vilenkinDigit_def, Nat.div_self (vilenkinModulus_pos j),
      Nat.mod_eq_of_lt (IsVilenkinSeq.one_lt j)]
  · rcases lt_or_gt_of_ne h with hjk | hkj
    · obtain ⟨q, hq⟩ := dvd_vilenkinModulus_of_le (m := m) (Nat.succ_le_of_lt hjk)
      rw [vilenkinModulus_succ] at hq
      have hdiv : vilenkinModulus m k / vilenkinModulus m j = m j * q := by
        rw [hq, mul_assoc, mul_comm (m j), mul_assoc,
          Nat.mul_div_right _ (vilenkinModulus_pos j), mul_comm]
      rw [vilenkinDigit_def, hdiv, Nat.mul_mod_right]
    · exact vilenkinDigit_eq_zero_of_lt (strictMono_vilenkinModulus hkj)

private lemma nat_mod_mul_eq_mod_add_div_mod_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    n % (b * a) = n % a + ((n / a) % b) * a := by
  let r := n % a + ((n / a) % b) * a
  have hr_lt : r < b * a := by
    have h1 : n % a < a := Nat.mod_lt n ha
    have h3 : ((n / a) % b) * a ≤ (b - 1) * a :=
      Nat.mul_le_mul_right a (Nat.le_sub_one_of_lt (Nat.mod_lt (n / a) hb))
    have h4 : a + (b - 1) * a = b * a := by
      rw [Nat.sub_mul, one_mul, Nat.add_sub_of_le (Nat.le_mul_of_pos_left a hb)]
    omega
  have hn : (b * a) * ((n / a) / b) + r = n := by
    dsimp [r]
    calc
      (b * a) * ((n / a) / b) + (n % a + (n / a) % b * a)
          = a * (b * ((n / a) / b) + (n / a) % b) + n % a := by ring
      _ = a * (n / a) + n % a := by rw [Nat.div_add_mod]
      _ = n := Nat.div_add_mod n a
  conv_lhs => rw [← hn]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]

/-- Truncated $m$-ary expansion: summing the first $N$ digit terms recovers $n \bmod M_N$. -/
theorem sum_vilenkinDigit_mul_vilenkinModulus [IsVilenkinSeq m] (n N : ℕ) :
    ∑ j ∈ Finset.range N, vilenkinDigit m n j * vilenkinModulus m j =
      n % vilenkinModulus m N := by
  induction N with
  | zero => simp [Nat.mod_one]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, vilenkinModulus_succ, vilenkinDigit_def,
      nat_mod_mul_eq_mod_add_div_mod_mul (vilenkinModulus_pos N) (IsVilenkinSeq.pos N) n]

/-- Exact finite $m$-ary expansion of any natural number $n < M_N$. -/
theorem sum_vilenkinDigit_mul_eq_of_lt [IsVilenkinSeq m] {n N : ℕ}
    (h : n < vilenkinModulus m N) :
    ∑ j ∈ Finset.range N, vilenkinDigit m n j * vilenkinModulus m j = n := by
  rw [sum_vilenkinDigit_mul_vilenkinModulus, Nat.mod_eq_of_lt h]

/-- Full infinite-series $m$-ary expansion $\sum_{j=0}^\infty n_j M_j = n$ in $\mathbb{N}$. -/
theorem tsum_vilenkinDigit_mul_vilenkinModulus [IsVilenkinSeq m] (n : ℕ) :
    (∑' j, vilenkinDigit m n j * vilenkinModulus m j) = n := by
  rw [tsum_eq_sum (s := Finset.range n)]
  · exact sum_vilenkinDigit_mul_eq_of_lt (lt_vilenkinModulus_self n)
  · intro j hj
    rw [Finset.mem_range, not_lt] at hj
    rw [vilenkinDigit_eq_zero_of_lt
      ((lt_vilenkinModulus_self n).trans_le (vilenkinModulus_mono hj)), zero_mul]

private lemma sum_digit_mul_lt_vilenkinModulus [IsVilenkinSeq m] {d : ℕ → ℕ} {r : ℕ}
    (hd : ∀ j < r, d j < m j) :
    ∑ k ∈ Finset.range r, d k * vilenkinModulus m k < vilenkinModulus m r := by
  have hle : ∑ k ∈ Finset.range r, d k * vilenkinModulus m k ≤
      ∑ k ∈ Finset.range r, (m k - 1) * vilenkinModulus m k :=
    Finset.sum_le_sum fun k hk ↦
      Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (hd k (Finset.mem_range.1 hk)))
  rw [sum_pred_mul_vilenkinModulus] at hle
  have hpos := vilenkinModulus_pos (m := m) r
  omega

/-- Uniqueness of generalized $m$-ary digits: if $0 \le d_j < m_j$ for $j < N$ and $d_j = 0$ for
$j \ge N$, then the $m$-ary digits of $\sum_{k=0}^{N-1} d_k M_k$ are identically $d$. -/
theorem eq_vilenkinDigit_of_sum_eq [IsVilenkinSeq m] {d : ℕ → ℕ} {N : ℕ}
    (hd : ∀ j < N, d j < m j) (h0 : ∀ j ≥ N, d j = 0) :
    ∀ j, vilenkinDigit m (∑ k ∈ Finset.range N, d k * vilenkinModulus m k) j = d j := by
  intro j
  rcases le_or_gt N j with hj | hj
  · have hlt : ∑ k ∈ Finset.range N, d k * vilenkinModulus m k < vilenkinModulus m j :=
      (sum_digit_mul_lt_vilenkinModulus hd).trans_le (vilenkinModulus_mono hj)
    rw [vilenkinDigit_eq_zero_of_lt hlt, h0 j hj]
  · have hsplit : ∑ k ∈ Finset.range N, d k * vilenkinModulus m k =
        (∑ k ∈ Finset.range j, d k * vilenkinModulus m k) +
          (d j * vilenkinModulus m j +
            ∑ k ∈ Finset.Ico (j + 1) N, d k * vilenkinModulus m k) := by
      rw [← Finset.sum_range_add_sum_Ico _ hj.le, Finset.sum_eq_sum_Ico_succ_bot hj]
    obtain ⟨q, hq⟩ : vilenkinModulus m (j + 1) ∣
        ∑ k ∈ Finset.Ico (j + 1) N, d k * vilenkinModulus m k :=
      Finset.dvd_sum fun k hk ↦
        (dvd_vilenkinModulus_of_le (Finset.mem_Ico.1 hk).1).trans (dvd_mul_left _ _)
    rw [vilenkinModulus_succ] at hq
    have hlow : ∑ k ∈ Finset.range j, d k * vilenkinModulus m k < vilenkinModulus m j :=
      sum_digit_mul_lt_vilenkinModulus fun k hk ↦ hd k (hk.trans hj)
    have hdiv : (∑ k ∈ Finset.range N, d k * vilenkinModulus m k) / vilenkinModulus m j =
        d j + m j * q := by
      rw [hsplit, hq]
      have hrew : (∑ k ∈ Finset.range j, d k * vilenkinModulus m k) +
          (d j * vilenkinModulus m j + m j * vilenkinModulus m j * q) =
          (∑ k ∈ Finset.range j, d k * vilenkinModulus m k) +
            vilenkinModulus m j * (d j + m j * q) := by ring
      rw [hrew, Nat.add_mul_div_left _ _ (vilenkinModulus_pos j), Nat.div_eq_of_lt hlow, zero_add]
    rw [vilenkinDigit_def, hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd j hj)]

/-- The Vilenkin order of $n \in \mathbb{N}$: the largest index $j$ with $n_j \ne 0$, defaulting
to `0` at $n = 0$. -/
def vilenkinOrder (m : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun j ↦ vilenkinDigit m n j ≠ 0)).sup id

theorem vilenkinOrder_def (m : ℕ → ℕ) (n : ℕ) :
    vilenkinOrder m n = ((Finset.range n).filter (fun j ↦ vilenkinDigit m n j ≠ 0)).sup id := by rfl

@[simp, grind =] theorem vilenkinOrder_zero (m : ℕ → ℕ) : vilenkinOrder m 0 = 0 := by rfl

private lemma nonempty_filter_vilenkinDigit [IsVilenkinSeq m] {n : ℕ} (hn : 0 < n) :
    ((Finset.range n).filter (fun j ↦ vilenkinDigit m n j ≠ 0)).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hsum := sum_vilenkinDigit_mul_eq_of_lt (m := m) (lt_vilenkinModulus_self n)
  have hzero : ∑ j ∈ Finset.range n, vilenkinDigit m n j * vilenkinModulus m j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj0 : vilenkinDigit m n j = 0 := by
      by_contra hne
      have hmem : j ∈ (Finset.range n).filter (fun k ↦ vilenkinDigit m n k ≠ 0) :=
        Finset.mem_filter.2 ⟨hj, hne⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty j hmem
    rw [hj0, zero_mul]
  omega

private lemma mem_filter_vilenkinOrder [IsVilenkinSeq m] {n : ℕ} (hn : 0 < n) :
    vilenkinOrder m n ∈ (Finset.range n).filter (fun j ↦ vilenkinDigit m n j ≠ 0) := by
  obtain ⟨k, hk, hsup⟩ := Finset.exists_mem_eq_sup _ (nonempty_filter_vilenkinDigit (m := m) hn) id
  rwa [vilenkinOrder_def, hsup]

/-- For `0 < n`, `vilenkinOrder m n < n`. -/
theorem vilenkinOrder_lt_self [IsVilenkinSeq m] {n : ℕ} (hn : 0 < n) :
    vilenkinOrder m n < n :=
  Finset.mem_range.1 (Finset.mem_filter.1 (mem_filter_vilenkinOrder hn)).1

/-- For `0 < n`, the leading $m$-ary digit at index `vilenkinOrder m n` is nonzero. -/
theorem vilenkinDigit_vilenkinOrder_ne_zero [IsVilenkinSeq m] {n : ℕ} (hn : 0 < n) :
    vilenkinDigit m n (vilenkinOrder m n) ≠ 0 :=
  (Finset.mem_filter.1 (mem_filter_vilenkinOrder hn)).2

/-- Every $m$-ary digit strictly above `vilenkinOrder m n` vanishes. -/
theorem vilenkinDigit_eq_zero_of_vilenkinOrder_lt [IsVilenkinSeq m] {n j : ℕ}
    (hj : vilenkinOrder m n < j) : vilenkinDigit m n j = 0 := by
  rcases le_or_gt n j with hnj | hjn
  · exact vilenkinDigit_eq_zero_of_lt
      ((lt_vilenkinModulus_self n).trans_le (vilenkinModulus_mono hnj))
  · by_contra hne
    have hle : j ≤ vilenkinOrder m n :=
      Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨Finset.mem_range.2 hjn, hne⟩)
    omega

/-- Lower bracket $M_r \le n$ for $r = \mathrm{vilenkinOrder}(m, n)$ when $0 < n$. -/
theorem vilenkinModulus_vilenkinOrder_le [IsVilenkinSeq m] {n : ℕ} (hn : 0 < n) :
    vilenkinModulus m (vilenkinOrder m n) ≤ n := by
  have hd : 1 ≤ vilenkinDigit m n (vilenkinOrder m n) :=
    Nat.pos_of_ne_zero (vilenkinDigit_vilenkinOrder_ne_zero hn)
  have hmem : vilenkinOrder m n ∈ Finset.range n :=
    Finset.mem_range.2 (vilenkinOrder_lt_self hn)
  calc
    vilenkinModulus m (vilenkinOrder m n)
        ≤ vilenkinDigit m n (vilenkinOrder m n) * vilenkinModulus m (vilenkinOrder m n) :=
      Nat.le_mul_of_pos_left _ hd
    _ ≤ ∑ j ∈ Finset.range n, vilenkinDigit m n j * vilenkinModulus m j :=
      Finset.single_le_sum (f := fun j ↦ vilenkinDigit m n j * vilenkinModulus m j)
        (fun _ _ ↦ Nat.zero_le _) hmem
    _ = n := sum_vilenkinDigit_mul_eq_of_lt (lt_vilenkinModulus_self n)

/-- Upper bracket $n < M_{r+1}$ for $r = \mathrm{vilenkinOrder}(m, n)$ when $0 < n$. -/
theorem lt_vilenkinModulus_vilenkinOrder_succ [IsVilenkinSeq m] {n : ℕ} (hn : 0 < n) :
    n < vilenkinModulus m (vilenkinOrder m n + 1) := by
  have hr : vilenkinOrder m n + 1 ≤ n := vilenkinOrder_lt_self hn
  have hn_eq : n = ∑ j ∈ Finset.range (vilenkinOrder m n + 1),
      vilenkinDigit m n j * vilenkinModulus m j := by
    conv_lhs => rw [← sum_vilenkinDigit_mul_eq_of_lt (m := m) (lt_vilenkinModulus_self n),
      ← Finset.sum_range_add_sum_Ico _ hr]
    have htail : ∑ j ∈ Finset.Ico (vilenkinOrder m n + 1) n,
        vilenkinDigit m n j * vilenkinModulus m j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [vilenkinDigit_eq_zero_of_vilenkinOrder_lt (Finset.mem_Ico.1 hj).1, zero_mul]
    rw [htail, add_zero]
  calc
    n = ∑ j ∈ Finset.range (vilenkinOrder m n + 1),
        vilenkinDigit m n j * vilenkinModulus m j := hn_eq
    _ < vilenkinModulus m (vilenkinOrder m n + 1) :=
      sum_digit_mul_lt_vilenkinModulus (d := vilenkinDigit m n) fun j _ ↦ vilenkinDigit_lt n j

end ModulusAndDigits

/-! ### Vilenkin Intervals $I_n(x)$ and Shell Decomposition -/

/-- The $n$-th basic Vilenkin cylinder interval (coset) around $x \in G_m$, consisting of all
elements agreeing with $x$ on coordinates $0, 1, \dots, n - 1$. -/
def vilenkinInterval (m : ℕ → ℕ) (n : ℕ) (x : VilenkinGroup m) : Set (VilenkinGroup m) :=
  {y | ∀ k < n, y k = x k}

/-- The $n$-th basic Vilenkin subgroup neighborhood $I_n(0) = \{y \in G_m : \forall k < n,\,
y_k = 0\}$ around the identity element `0`. -/
def vilenkinZeroInterval (m : ℕ → ℕ) (n : ℕ) : Set (VilenkinGroup m) :=
  vilenkinInterval m n 0

theorem vilenkinInterval_def (m : ℕ → ℕ) (n : ℕ) (x : VilenkinGroup m) :
    vilenkinInterval m n x = {y | ∀ k < n, y k = x k} := by rfl

theorem vilenkinZeroInterval_def (m : ℕ → ℕ) (n : ℕ) :
    vilenkinZeroInterval m n = vilenkinInterval m n 0 := by rfl

section IntervalsAndShells

variable {m : ℕ → ℕ}

@[simp, grind =] theorem mem_vilenkinInterval {n : ℕ} {x y : VilenkinGroup m} :
    y ∈ vilenkinInterval m n x ↔ ∀ k < n, y k = x k := by rfl

@[simp, grind =] theorem mem_vilenkinZeroInterval {n : ℕ} {y : VilenkinGroup m} :
    y ∈ vilenkinZeroInterval m n ↔ ∀ k < n, y k = 0 := by rfl

@[simp] theorem vilenkinInterval_zero (x : VilenkinGroup m) :
    vilenkinInterval m 0 x = Set.univ := by ext y; simp

@[simp] theorem vilenkinZeroInterval_zero : vilenkinZeroInterval m 0 = Set.univ :=
  vilenkinInterval_zero 0

/-- Every point $x$ belongs to its own cylinder interval $I_n(x)$. -/
theorem self_mem_vilenkinInterval (n : ℕ) (x : VilenkinGroup m) :
    x ∈ vilenkinInterval m n x := fun _ _ ↦ rfl

/-- The group identity `0` belongs to every zero interval $I_n(0)$. -/
theorem zero_mem_vilenkinZeroInterval (n : ℕ) :
    (0 : VilenkinGroup m) ∈ vilenkinZeroInterval m n := self_mem_vilenkinInterval n 0

/-- Every Vilenkin cylinder interval $I_n(x)$ is nonempty, witnessed by its center $x$. -/
theorem vilenkinInterval_nonempty (n : ℕ) (x : VilenkinGroup m) :
    (vilenkinInterval m n x).Nonempty := ⟨x, self_mem_vilenkinInterval n x⟩

/-- Every Vilenkin zero interval $I_n(0)$ is nonempty, witnessed by `0`. -/
theorem vilenkinZeroInterval_nonempty (n : ℕ) : (vilenkinZeroInterval m n).Nonempty :=
  ⟨0, zero_mem_vilenkinZeroInterval n⟩

/-- Vilenkin intervals centered at $x$ form a decreasing (antitone) filtration in $n$. -/
theorem vilenkinInterval_anti (x : VilenkinGroup m) : Antitone (fun n ↦ vilenkinInterval m n x) :=
  fun _ _ hmn _ hy k hk ↦ hy k (hk.trans_le hmn)

/-- Vilenkin zero intervals $I_n(0)$ form a decreasing filtration of clopen neighborhoods of `0`. -/
theorem vilenkinZeroInterval_anti : Antitone (vilenkinZeroInterval m) := vilenkinInterval_anti 0

/-- Any point $y \in I_n(x)$ is an equally valid center for the coset: $I_n(y) = I_n(x)$. -/
theorem vilenkinInterval_eq_of_mem {n : ℕ} {x y : VilenkinGroup m}
    (h : y ∈ vilenkinInterval m n x) :
    vilenkinInterval m n y = vilenkinInterval m n x := by
  ext z
  simp only [mem_vilenkinInterval]
  exact forall₂_congr fun k hk ↦ by rw [h k hk]

/-- Two Vilenkin intervals of the same order $n$ are either identical or disjoint. -/
theorem vilenkinInterval_eq_or_disjoint (n : ℕ) (x y : VilenkinGroup m) :
    vilenkinInterval m n x = vilenkinInterval m n y ∨
      Disjoint (vilenkinInterval m n x) (vilenkinInterval m n y) := by
  by_cases h : Disjoint (vilenkinInterval m n x) (vilenkinInterval m n y)
  · exact Or.inr h
  · rw [Set.not_disjoint_iff] at h
    obtain ⟨z, hzx, hzy⟩ := h
    exact Or.inl ((vilenkinInterval_eq_of_mem hzx).symm.trans (vilenkinInterval_eq_of_mem hzy))

/-- Ordered ultrametric dichotomy: for $n_1 \le n_2$, either $I_{n_2}(x_2) \subseteq I_{n_1}(x_1)$
or the two Vilenkin intervals are disjoint. -/
theorem vilenkinInterval_subset_or_disjoint_of_le {n₁ n₂ : ℕ} (h : n₁ ≤ n₂)
    (x₁ x₂ : VilenkinGroup m) :
    vilenkinInterval m n₂ x₂ ⊆ vilenkinInterval m n₁ x₁ ∨
      Disjoint (vilenkinInterval m n₁ x₁) (vilenkinInterval m n₂ x₂) := by
  by_cases hdisj : Disjoint (vilenkinInterval m n₁ x₁) (vilenkinInterval m n₂ x₂)
  · exact Or.inr hdisj
  · rw [Set.not_disjoint_iff] at hdisj
    obtain ⟨z, hz₁, hz₂⟩ := hdisj
    left
    rw [← vilenkinInterval_eq_of_mem hz₁, ← vilenkinInterval_eq_of_mem hz₂]
    exact vilenkinInterval_anti z h

/-- Ultrametric nested-or-disjoint property of Vilenkin intervals: for any two cylinder intervals
$I_{n_1}(x_1)$ and $I_{n_2}(x_2)$, either one is contained in the other or they are disjoint. -/
theorem vilenkinInterval_subset_or_disjoint (n₁ : ℕ) (x₁ : VilenkinGroup m)
    (n₂ : ℕ) (x₂ : VilenkinGroup m) :
    vilenkinInterval m n₁ x₁ ⊆ vilenkinInterval m n₂ x₂ ∨
      vilenkinInterval m n₂ x₂ ⊆ vilenkinInterval m n₁ x₁ ∨
      Disjoint (vilenkinInterval m n₁ x₁) (vilenkinInterval m n₂ x₂) := by
  rcases le_total n₁ n₂ with h | h
  · rcases vilenkinInterval_subset_or_disjoint_of_le h x₁ x₂ with hsub | hdisj
    · exact Or.inr (Or.inl hsub)
    · exact Or.inr (Or.inr hdisj)
  · rcases vilenkinInterval_subset_or_disjoint_of_le h x₂ x₁ with hsub | hdisj
    · exact Or.inl hsub
    · exact Or.inr (Or.inr hdisj.symm)

/-- Representation of `vilenkinInterval m n x` as a finite coordinate cylinder `Set.pi`. -/
theorem vilenkinInterval_eq_pi_range (n : ℕ) (x : VilenkinGroup m) :
    vilenkinInterval m n x = Set.pi (Finset.range n) (fun k ↦ {x k}) := by
  ext y; simp

/-- Every Vilenkin interval $I_n(x)$ is open in the product topology on `VilenkinGroup m`. -/
theorem isOpen_vilenkinInterval (n : ℕ) (x : VilenkinGroup m) :
    IsOpen (vilenkinInterval m n x) := by
  rw [vilenkinInterval_eq_pi_range]
  exact isOpen_set_pi (Finset.finite_toSet _) fun _ _ ↦ isOpen_discrete _

/-- Every Vilenkin interval $I_n(x)$ is closed in the product topology on `VilenkinGroup m`. -/
theorem isClosed_vilenkinInterval (n : ℕ) (x : VilenkinGroup m) :
    IsClosed (vilenkinInterval m n x) := by
  rw [vilenkinInterval_eq_pi_range]
  exact isClosed_set_pi fun _ _ ↦ isClosed_discrete _

/-- Every Vilenkin interval $I_n(x)$ is clopen in `VilenkinGroup m`. -/
theorem isClopen_vilenkinInterval (n : ℕ) (x : VilenkinGroup m) :
    IsClopen (vilenkinInterval m n x) :=
  ⟨isClosed_vilenkinInterval n x, isOpen_vilenkinInterval n x⟩

/-- Every Vilenkin interval $I_n(x)$ is measurable in `VilenkinGroup m`. -/
@[measurability] theorem measurableSet_vilenkinInterval (n : ℕ) (x : VilenkinGroup m) :
    MeasurableSet (vilenkinInterval m n x) := by
  rw [vilenkinInterval_eq_pi_range]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun k _ ↦ measurableSet_singleton (x k)

/-- Every Vilenkin zero interval $I_n(0)$ is measurable in `VilenkinGroup m`. -/
@[measurability] theorem measurableSet_vilenkinZeroInterval (n : ℕ) :
    MeasurableSet (vilenkinZeroInterval m n) :=
  measurableSet_vilenkinInterval n 0

private lemma prod_inv_vilenkinModulus [IsVilenkinSeq m] (n : ℕ) :
    (∏ k ∈ Finset.range n, (m k : ℝ≥0∞)⁻¹) = (vilenkinModulus m n : ℝ≥0∞)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, vilenkinModulus_succ, Nat.cast_mul, mul_comm (m n : ℝ≥0∞),
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.2 (vilenkinModulus_ne_zero n)))
        (Or.inl (ENNReal.natCast_ne_top _))]

/-- Exact Haar measure formula $\mu_m(I_n(x)) = M_n^{-1}$ for every Vilenkin cylinder interval. -/
@[simp] theorem vilenkinMeasure_vilenkinInterval [IsVilenkinSeq m] (n : ℕ) (x : VilenkinGroup m) :
    vilenkinMeasure m (vilenkinInterval m n x) = (vilenkinModulus m n : ℝ≥0∞)⁻¹ := by
  rw [vilenkinMeasure_def, vilenkinInterval_eq_pi_range,
    Measure.infinitePi_pi _ fun k _ ↦ measurableSet_singleton (x k)]
  simp only [vilenkinCoordMeasure_singleton]
  exact prod_inv_vilenkinModulus n

@[simp] theorem vilenkinMeasure_vilenkinZeroInterval [IsVilenkinSeq m] (n : ℕ) :
    vilenkinMeasure m (vilenkinZeroInterval m n) = (vilenkinModulus m n : ℝ≥0∞)⁻¹ :=
  vilenkinMeasure_vilenkinInterval n 0

@[simp] theorem measureReal_vilenkinInterval [IsVilenkinSeq m] (n : ℕ) (x : VilenkinGroup m) :
    (vilenkinMeasure m).real (vilenkinInterval m n x) = (vilenkinModulus m n : ℝ)⁻¹ := by
  rw [Measure.real_def, vilenkinMeasure_vilenkinInterval, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

@[simp] theorem measureReal_vilenkinZeroInterval [IsVilenkinSeq m] (n : ℕ) :
    (vilenkinMeasure m).real (vilenkinZeroInterval m n) = (vilenkinModulus m n : ℝ)⁻¹ :=
  measureReal_vilenkinInterval n 0

/-- Every Vilenkin cylinder interval $I_n(x)$ has strictly positive Haar measure. -/
theorem vilenkinMeasure_vilenkinInterval_pos [IsVilenkinSeq m] (n : ℕ) (x : VilenkinGroup m) :
    0 < vilenkinMeasure m (vilenkinInterval m n x) := by
  rw [vilenkinMeasure_vilenkinInterval]; exact ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)

/-- Every Vilenkin cylinder interval $I_n(x)$ has nonzero Haar measure. -/
theorem vilenkinMeasure_vilenkinInterval_ne_zero [IsVilenkinSeq m] (n : ℕ) (x : VilenkinGroup m) :
    vilenkinMeasure m (vilenkinInterval m n x) ≠ 0 :=
  (vilenkinMeasure_vilenkinInterval_pos n x).ne'

/-- Coset membership characterization: $y \in I_n(x)$ if and only if $y - x \in I_n(0)$. -/
theorem mem_vilenkinInterval_iff_sub_mem_zero {n : ℕ} {x y : VilenkinGroup m} :
    y ∈ vilenkinInterval m n x ↔ y - x ∈ vilenkinZeroInterval m n := by simp [sub_eq_zero]

/-- Subgroup closure of $I_n(0)$ under addition. -/
theorem add_mem_vilenkinZeroInterval {n : ℕ} {x y : VilenkinGroup m}
    (hx : x ∈ vilenkinZeroInterval m n) (hy : y ∈ vilenkinZeroInterval m n) :
    x + y ∈ vilenkinZeroInterval m n := fun k hk ↦ by
  simp [mem_vilenkinZeroInterval.1 hx k hk, mem_vilenkinZeroInterval.1 hy k hk]

/-- Subgroup closure of $I_n(0)$ under negation. -/
theorem neg_mem_vilenkinZeroInterval {n : ℕ} {x : VilenkinGroup m}
    (hx : x ∈ vilenkinZeroInterval m n) :
    -x ∈ vilenkinZeroInterval m n := fun k hk ↦ by simp [mem_vilenkinZeroInterval.1 hx k hk]

/-- Membership in $I_n(0)$ is invariant under negation. -/
theorem neg_mem_vilenkinZeroInterval_iff {n : ℕ} {x : VilenkinGroup m} :
    -x ∈ vilenkinZeroInterval m n ↔ x ∈ vilenkinZeroInterval m n :=
  ⟨fun h ↦ neg_neg x ▸ neg_mem_vilenkinZeroInterval h, neg_mem_vilenkinZeroInterval⟩

/-- Subgroup closure of $I_n(0)$ under subtraction. -/
theorem sub_mem_vilenkinZeroInterval {n : ℕ} {x y : VilenkinGroup m}
    (hx : x ∈ vilenkinZeroInterval m n) (hy : y ∈ vilenkinZeroInterval m n) :
    x - y ∈ vilenkinZeroInterval m n := by
  rw [sub_eq_add_neg]
  exact add_mem_vilenkinZeroInterval hx (neg_mem_vilenkinZeroInterval hy)

/-- Shell stability under small translations: if $s < N$, $t \in I_N(0)$, and
$x \in I_s(0) \setminus I_{s+1}(0)$, then $x - t \in I_s(0) \setminus I_{s+1}(0)$. -/
theorem sub_mem_shell_of_mem_zeroInterval {s N : ℕ} {x t : VilenkinGroup m} (hs : s < N)
    (ht : t ∈ vilenkinZeroInterval m N)
    (hx : x ∈ vilenkinZeroInterval m s \ vilenkinZeroInterval m (s + 1)) :
    x - t ∈ vilenkinZeroInterval m s \ vilenkinZeroInterval m (s + 1) := by
  have ht_succ : t ∈ vilenkinZeroInterval m (s + 1) := vilenkinZeroInterval_anti hs ht
  have ht_s : t ∈ vilenkinZeroInterval m s :=
    vilenkinZeroInterval_anti (Nat.le_succ s) ht_succ
  refine ⟨sub_mem_vilenkinZeroInterval hx.1 ht_s, fun hsub ↦ hx.2 ?_⟩
  have hadd := add_mem_vilenkinZeroInterval hsub ht_succ
  rwa [sub_add_cancel] at hadd

/-- Exact shell decomposition of the complement of $I_N(0)$ into concentric shells
$I_s(0) \setminus I_{s+1}(0)$ for $0 \le s < N$. -/
theorem compl_vilenkinZeroInterval_eq_biUnion_shells (N : ℕ) :
    (vilenkinZeroInterval m N)ᶜ =
      ⋃ s ∈ Finset.range N, (vilenkinZeroInterval m s \ vilenkinZeroInterval m (s + 1)) := by
  ext x
  simp only [Set.mem_compl_iff, mem_vilenkinZeroInterval, Set.mem_iUnion, Finset.mem_range,
    Set.mem_sdiff]
  constructor
  · intro hx
    push Not at hx
    classical
    let s := Nat.find hx
    have hs_spec : s < N ∧ x s ≠ 0 := Nat.find_spec hx
    refine ⟨s, hs_spec.1, ⟨fun k hk ↦ ?_, fun hsucc ↦ hs_spec.2 (hsucc s (Nat.lt_succ_self s))⟩⟩
    by_contra hxk
    exact Nat.find_min hx hk ⟨hk.trans hs_spec.1, hxk⟩
  · rintro ⟨s, hsN, _, hx_succ⟩ hN
    exact hx_succ fun k hk ↦ hN k (hk.trans_le hsN)

/-- Pairwise disjointness of the concentric Vilenkin shells $I_s(0) \setminus I_{s+1}(0)$ across
$s \in \mathrm{Finset.range}(N)$. -/
theorem pairwiseDisjoint_vilenkinShells (N : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ)
      (fun s ↦ vilenkinZeroInterval m s \ vilenkinZeroInterval m (s + 1)) := by
  intro s₁ _ s₂ _ hne
  have aux : ∀ {a b : ℕ}, a < b →
      Disjoint (vilenkinZeroInterval m a \ vilenkinZeroInterval m (a + 1))
        (vilenkinZeroInterval m b \ vilenkinZeroInterval m (b + 1)) := by
    intro a b hab
    refine Set.disjoint_of_subset_right (Set.sdiff_subset.trans ?_) disjoint_sdiff_self_left
    exact vilenkinZeroInterval_anti hab
  rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
  · exact aux hlt
  · exact (hne rfl).elim
  · exact (aux hgt).symm

/-- Exact Haar measure of the $s$-th concentric Vilenkin shell $I_s(0) \setminus I_{s+1}(0)$. -/
theorem vilenkinMeasure_vilenkinShell [IsVilenkinSeq m] (s : ℕ) :
    vilenkinMeasure m (vilenkinZeroInterval m s \ vilenkinZeroInterval m (s + 1)) =
      (vilenkinModulus m s : ℝ≥0∞)⁻¹ - (vilenkinModulus m (s + 1) : ℝ≥0∞)⁻¹ := by
  rw [measure_sdiff (vilenkinZeroInterval_anti (Nat.le_succ s))
    (measurableSet_vilenkinZeroInterval (s + 1)).nullMeasurableSet (measure_ne_top _ _),
    vilenkinMeasure_vilenkinZeroInterval, vilenkinMeasure_vilenkinZeroInterval]

end IntervalsAndShells

end

end PaperLib.VilenkinSystem
