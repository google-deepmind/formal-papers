module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.Instances.ZMod

import Mathlib.Probability.Independence.InfinitePi

/-!
# The Cantor Dyadic Group, Dyadic Cylinders, Rademacher Functions, and Binary Variation

Foundational harmonic-analytic, measure-theoretic, and binary-combinatorial infrastructure on the
Cantor dyadic group $G = (\mathbb{Z}/2\mathbb{Z})^{\mathbb{N}}$ for Walsh-Fourier analysis:

1. **Cantor dyadic group & coordinate vectors**: `MeasureTheory.CantorGroup`, characteristic-$2$
   laws, and coordinate unit vectors `MeasureTheory.cantorBitVec`.
2. **Dyadic cylinders $I_n(x)$ and $I_n$**: clopen measurable cylinders
   `MeasureTheory.dyadicCylinder` and `MeasureTheory.originDyadicCylinder`, nestedness, dichotomy,
   dyadic halving, and translation preimages.
3. **Normalized Haar probability measure $\mu$**: `MeasureTheory.cantorBitMeasure`,
   `MeasureTheory.cantorMeasure`, cylinder masses $2^{-n}$, and translation invariance.
4. **Complement cylinder decomposition**: pairwise-disjoint partition of $(I_M)^c$ into cylinders
   $I_{l+1}(e_k + e_l)$ ($0 \le k < l < M$) and $I_M(e_k)$ ($0 \le k < M$), with `lintegral` and
   `setIntegral` splitting formulas.
5. **Rademacher functions**: `MeasureTheory.walshRademacher`, character law, continuity,
   measurability, integrability, zero mean, and mutual independence.
6. **Binary expansion, Fine's variation $V(n)$, run decomposition, and asymptotics**:
   `MeasureTheory.natBinDigit`, `MeasureTheory.natHighBit`, `MeasureTheory.natBitSupport`,
   `MeasureTheory.natBinVariation`, `MeasureTheory.IsBinRunDecomp` (`binRunCount`, `binRunLower`,
   `binRunUpper`), exact dyadic sum $\sum_{k=1}^{2^m-1} V(k) = (m+1)2^{m-1}$, and Fine's asymptotic
   $\lim_{n \to \infty} (n \log n)^{-1} \sum_{k=1}^n V(k) = (2 \log 2)^{-1}$.

## Main declarations

* `MeasureTheory.CantorGroup`, `MeasureTheory.cantorBitVec`, `MeasureTheory.dyadicCylinder`,
  `MeasureTheory.originDyadicCylinder`, `MeasureTheory.cantorBitMeasure`,
  `MeasureTheory.cantorMeasure`, `MeasureTheory.measurePreserving_add_left_cantorMeasure`,
  `MeasureTheory.compl_originDyadicCylinder_eq_union`,
  `MeasureTheory.lintegral_compl_originDyadicCylinder`,
  `MeasureTheory.setIntegral_compl_originDyadicCylinder`.
* `MeasureTheory.walshRademacher`, `MeasureTheory.walshRademacher_add`,
  `MeasureTheory.integral_walshRademacher`, `MeasureTheory.iIndepFun_walshRademacher`.
* `MeasureTheory.natBinDigit`, `MeasureTheory.natHighBit`, `MeasureTheory.natBitSupport`,
  `MeasureTheory.natBinVariation`, `MeasureTheory.IsBinRunDecomp`, `MeasureTheory.binRunCount`,
  `MeasureTheory.binRunLower`, `MeasureTheory.binRunUpper`,
  `MeasureTheory.isBinRunDecomp_canonical`, `MeasureTheory.IsBinRunDecomp.unique`,
  `MeasureTheory.IsBinRunDecomp.natBinVariation_eq_two_mul`,
  `MeasureTheory.sum_Ico_natBinVariation_two_pow`,
  `MeasureTheory.tendsto_sum_natBinVariation_div_mul_log`.

## References

* George Tephnadze, *Strong convergence theorems of Walsh-Fej\'er means*, arXiv:1410.7636 (2014)
  (source licensed under CC-PDDC).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Cantor Dyadic Group and Coordinate Unit Vectors -/

/-- The Cantor dyadic group $G = (\mathbb{Z}/2\mathbb{Z})^{\mathbb{N}}$. -/
abbrev CantorGroup : Type := ℕ → ZMod 2

private lemma zmod2_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private lemma zmod2_add_self : ∀ a : ZMod 2, a + a = 0
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- Every element of `CantorGroup` satisfies $x + x = 0$. -/
@[simp, grind =] theorem CantorGroup.add_self_eq_zero (x : CantorGroup) : x + x = 0 :=
  funext fun k ↦ zmod2_add_self (x k)

/-- Negation on `CantorGroup` equals the identity: $-x = x$. -/
@[simp, grind =] theorem CantorGroup.neg_eq_self (x : CantorGroup) : -x = x :=
  (eq_neg_iff_add_eq_zero.mpr (CantorGroup.add_self_eq_zero x)).symm

/-- Subtraction on `CantorGroup` equals addition: $x - y = x + y$. -/
theorem CantorGroup.sub_eq_add (x y : CantorGroup) : x - y = x + y := by
  rw [sub_eq_add_neg, CantorGroup.neg_eq_self]

/-- The $n$-th coordinate unit vector $e_n \in G$, equal to $1$ at $n$ and $0$ elsewhere. -/
def cantorBitVec (n : ℕ) : CantorGroup := Pi.single n 1

/-- Definitional formula for `cantorBitVec`. -/
theorem cantorBitVec_def (n : ℕ) : cantorBitVec n = Pi.single n 1 := by rfl

/-- Evaluating `cantorBitVec n` at coordinate `n` yields `1`. -/
@[simp, grind =] theorem cantorBitVec_apply_self (n : ℕ) : cantorBitVec n n = 1 := by
  simp [cantorBitVec_def]

/-- Evaluating `cantorBitVec n` at any coordinate `k ≠ n` yields `0`. -/
theorem cantorBitVec_apply_of_ne {n k : ℕ} (h : k ≠ n) : cantorBitVec n k = 0 := by
  rw [cantorBitVec_def, Pi.single_eq_of_ne h]

/-- Coordinate evaluation formula for `cantorBitVec n` at any `k : ℕ`. -/
theorem cantorBitVec_apply (n k : ℕ) : cantorBitVec n k = if k = n then 1 else 0 := by
  rw [cantorBitVec_def, Pi.single_apply]

/-- The map `n ↦ cantorBitVec n` is injective. -/
theorem cantorBitVec_injective : Function.Injective cantorBitVec := fun m n h ↦ by
  by_contra hmn
  have hm := congrFun h m
  rw [cantorBitVec_apply_self, cantorBitVec_apply_of_ne hmn] at hm
  exact one_ne_zero hm

/-! ### 2. Dyadic Cylinders $I_n(x)$ and $I_n$ -/

/-- The dyadic cylinder $I_n(x) = \{y \in G \mid \forall j < n,\, y_j = x_j\}$ of order $n$. -/
def dyadicCylinder (n : ℕ) (x : CantorGroup) : Set CantorGroup := {y | ∀ j < n, y j = x j}

/-- The origin dyadic cylinder $I_n = I_n(0) = \{y \in G \mid \forall j < n,\, y_j = 0\}$. -/
def originDyadicCylinder (n : ℕ) : Set CantorGroup := dyadicCylinder n 0

/-- Definitional formula for `dyadicCylinder`. -/
theorem dyadicCylinder_def (n : ℕ) (x : CantorGroup) :
    dyadicCylinder n x = {y | ∀ j < n, y j = x j} := by rfl

/-- Definitional formula for `originDyadicCylinder`. -/
theorem originDyadicCylinder_def (n : ℕ) : originDyadicCylinder n = dyadicCylinder n 0 := by rfl

/-- Characterization of membership in `dyadicCylinder n x`. -/
@[simp, grind =] theorem mem_dyadicCylinder {n : ℕ} {x y : CantorGroup} :
    y ∈ dyadicCylinder n x ↔ ∀ j < n, y j = x j := by rfl

/-- Characterization of membership in `originDyadicCylinder n`. -/
@[simp, grind =] theorem mem_originDyadicCylinder {n : ℕ} {y : CantorGroup} :
    y ∈ originDyadicCylinder n ↔ ∀ j < n, y j = 0 := by simp [originDyadicCylinder_def]

/-- The order-$0$ dyadic cylinder around any $x \in G$ is `Set.univ`. -/
@[simp, grind =] theorem dyadicCylinder_zero (x : CantorGroup) :
    dyadicCylinder 0 x = Set.univ := by ext y; simp

/-- The order-$0$ origin dyadic cylinder is `Set.univ`. -/
@[simp, grind =] theorem originDyadicCylinder_zero : originDyadicCylinder 0 = Set.univ := by
  rw [originDyadicCylinder_def, dyadicCylinder_zero]

/-- Alias for `originDyadicCylinder_def`: `originDyadicCylinder n` equals `dyadicCylinder n 0`. -/
theorem originDyadicCylinder_eq_dyadicCylinder_zero (n : ℕ) :
    originDyadicCylinder n = dyadicCylinder n 0 :=
  originDyadicCylinder_def n

/-- Every point $x \in G$ belongs to `dyadicCylinder n x`. -/
theorem self_mem_dyadicCylinder (n : ℕ) (x : CantorGroup) : x ∈ dyadicCylinder n x := by
  rw [mem_dyadicCylinder]; exact fun _ _ ↦ rfl

/-- Any member $y \in I_n(x)$ generates the same order-$n$ dyadic cylinder $I_n(y) = I_n(x)$. -/
theorem dyadicCylinder_eq_of_mem {n : ℕ} {x y : CantorGroup} (hy : y ∈ dyadicCylinder n x) :
    dyadicCylinder n y = dyadicCylinder n x := by
  ext z; simp only [mem_dyadicCylinder] at hy ⊢
  exact forall₂_congr fun j hj ↦ by rw [hy j hj]

/-- Two order-$n$ dyadic cylinders coincide iff their centers agree below $n$. -/
theorem dyadicCylinder_eq_iff {n : ℕ} {x y : CantorGroup} :
    dyadicCylinder n x = dyadicCylinder n y ↔ ∀ j < n, x j = y j :=
  ⟨fun h ↦ mem_dyadicCylinder.mp (h ▸ self_mem_dyadicCylinder n x),
    fun h ↦ dyadicCylinder_eq_of_mem (mem_dyadicCylinder.mpr h)⟩

private lemma disjoint_dyadicCylinder_iff {m n : ℕ} {x y : CantorGroup} :
    Disjoint (dyadicCylinder m x) (dyadicCylinder n y) ↔ ∃ j < min m n, x j ≠ y j := by
  rw [Set.disjoint_left]
  refine ⟨fun h ↦ ?_, fun ⟨j, hj, hne⟩ z hzx hzy ↦ ?_⟩
  · by_contra! hxy
    let z : CantorGroup := fun j ↦ if j < m then x j else y j
    refine @h z (mem_dyadicCylinder.mpr fun j hj ↦ ?_) (mem_dyadicCylinder.mpr fun j hj ↦ ?_)
    · dsimp only [z]; simp [hj]
    · dsimp only [z]
      by_cases hjm : j < m
      · simp [hjm, hxy j (lt_min hjm hj)]
      · simp [hjm]
  · rw [mem_dyadicCylinder] at hzx hzy; rw [lt_min_iff] at hj
    exact hne ((hzx j hj.1).symm.trans (hzy j hj.2))

/-- Any two dyadic cylinders of the same order $n$ are either equal or disjoint. -/
theorem dyadicCylinder_eq_or_disjoint (n : ℕ) (x y : CantorGroup) :
    dyadicCylinder n x = dyadicCylinder n y ∨
      Disjoint (dyadicCylinder n x) (dyadicCylinder n y) := by
  by_cases h : ∀ j < n, x j = y j
  · exact Or.inl (dyadicCylinder_eq_iff.mpr h)
  · push Not at h; exact Or.inr (disjoint_dyadicCylinder_iff.mpr (by simpa using h))

/-- Cross-scale dyadic cylinder dichotomy: for $m \le n$, $I_m(x)$ and $I_n(y)$ are either disjoint
or satisfy $I_n(y) \subseteq I_m(x)$. -/
theorem dyadicCylinder_disjoint_or_subset {m n : ℕ} (hmn : m ≤ n) (x y : CantorGroup) :
    Disjoint (dyadicCylinder m x) (dyadicCylinder n y) ∨
      dyadicCylinder n y ⊆ dyadicCylinder m x := by
  by_cases h : ∀ j < m, x j = y j
  · refine Or.inr fun z hz ↦ mem_dyadicCylinder.mpr fun j hj ↦ ?_
    exact (mem_dyadicCylinder.mp hz j (lt_of_lt_of_le hj hmn)).trans (h j hj).symm
  · push Not at h
    obtain ⟨j, hjm, hne⟩ := h
    exact Or.inl (disjoint_dyadicCylinder_iff.mpr ⟨j, lt_min hjm (lt_of_lt_of_le hjm hmn), hne⟩)

/-- Dyadic cylinders around $x$ are antitone in the scale $n$. -/
theorem dyadicCylinder_anti (x : CantorGroup) : Antitone (fun n ↦ dyadicCylinder n x) :=
  fun _ _ hmn _ hy ↦ mem_dyadicCylinder.mpr fun j hj ↦
    (mem_dyadicCylinder.mp hy) j (lt_of_lt_of_le hj hmn)

/-- Origin dyadic cylinders $I_n$ are antitone in the scale $n$. -/
theorem originDyadicCylinder_anti : Antitone originDyadicCylinder := fun _ _ hmn ↦
  dyadicCylinder_anti 0 hmn

private lemma dyadicCylinder_eq_pi (n : ℕ) (x : CantorGroup) :
    dyadicCylinder n x = Set.pi (Finset.range n : Set ℕ) (fun j ↦ {x j}) := by
  ext y; simp

/-- Every dyadic cylinder $I_n(x)$ is open in the product topology on `CantorGroup`. -/
theorem isOpen_dyadicCylinder (n : ℕ) (x : CantorGroup) : IsOpen (dyadicCylinder n x) := by
  rw [dyadicCylinder_eq_pi]
  exact isOpen_set_pi (Finset.range n).finite_toSet fun j _ ↦ isOpen_discrete {x j}

/-- Every dyadic cylinder $I_n(x)$ is closed in the product topology on `CantorGroup`. -/
theorem isClosed_dyadicCylinder (n : ℕ) (x : CantorGroup) : IsClosed (dyadicCylinder n x) := by
  rw [dyadicCylinder_eq_pi]; exact isClosed_set_pi fun j _ ↦ isClosed_discrete {x j}

/-- Every dyadic cylinder $I_n(x)$ is measurable in `CantorGroup`. -/
@[measurability] theorem measurableSet_dyadicCylinder (n : ℕ) (x : CantorGroup) :
    MeasurableSet (dyadicCylinder n x) := by
  rw [dyadicCylinder_eq_pi]
  exact MeasurableSet.pi (Finset.range n).countable_toSet fun j _ ↦ measurableSet_singleton (x j)

/-- Every origin dyadic cylinder $I_n$ is measurable in `CantorGroup`. -/
@[measurability] theorem measurableSet_originDyadicCylinder (n : ℕ) :
    MeasurableSet (originDyadicCylinder n) := by
  rw [originDyadicCylinder_def]; exact measurableSet_dyadicCylinder n 0

/-- Dyadic halving identity: $I_n(x) = I_{n+1}(x) \cup I_{n+1}(x + e_n)$. -/
theorem dyadicCylinder_succ_eq_union (n : ℕ) (x : CantorGroup) :
    dyadicCylinder n x =
      dyadicCylinder (n + 1) x ∪ dyadicCylinder (n + 1) (x + cantorBitVec n) := by
  ext y; simp only [mem_dyadicCylinder, Set.mem_union, Pi.add_apply]
  constructor
  · intro hy
    rcases zmod2_eq_zero_or_one (y n - x n) with h0 | h1
    · left; intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hy j hlt
      · exact sub_eq_zero.mp h0
    · right; intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · rw [cantorBitVec_apply_of_ne hlt.ne, add_zero]; exact hy j hlt
      · rw [cantorBitVec_apply_self, ← h1, add_sub_cancel]
  · rintro (hy | hy) j hj
    · exact hy j (Nat.lt_succ_of_lt hj)
    · have h := hy j (Nat.lt_succ_of_lt hj)
      rwa [cantorBitVec_apply_of_ne hj.ne, add_zero] at h

/-- Disjointness of the dyadic halving subcylinders $I_{n+1}(x)$ and $I_{n+1}(x + e_n)$. -/
theorem disjoint_dyadicCylinder_succ (n : ℕ) (x : CantorGroup) :
    Disjoint (dyadicCylinder (n + 1) x) (dyadicCylinder (n + 1) (x + cantorBitVec n)) := by
  rw [disjoint_dyadicCylinder_iff]
  refine ⟨n, by simp, fun h ↦ (zero_ne_one (α := ZMod 2)) ?_⟩
  simpa [Pi.add_apply, cantorBitVec_apply_self] using congrArg (fun a ↦ a - x n) h

/-- Preimage of a dyadic cylinder under left translation $(z + \cdot)$ on `CantorGroup`. -/
@[simp, grind =] theorem preimage_add_left_dyadicCylinder (z x : CantorGroup) (n : ℕ) :
    (z + ·) ⁻¹' dyadicCylinder n x = dyadicCylinder n (z + x) := by
  ext y; simp only [Set.mem_preimage, mem_dyadicCylinder, Pi.add_apply]
  exact forall₂_congr fun j _ ↦
    ⟨fun h ↦ by rw [← h, ← add_assoc, zmod2_add_self, zero_add],
      fun h ↦ by rw [h, ← add_assoc, zmod2_add_self, zero_add]⟩

/-- Preimage of a dyadic cylinder under right translation $(\cdot + z)$ on `CantorGroup`. -/
theorem preimage_add_right_dyadicCylinder (z x : CantorGroup) (n : ℕ) :
    (· + z) ⁻¹' dyadicCylinder n x = dyadicCylinder n (x + z) := by
  rw [show (· + z) = (z + ·) from funext fun y ↦ add_comm y z,
    preimage_add_left_dyadicCylinder, add_comm z x]

/-! ### 3. Normalized Haar Probability Measure `cantorMeasure` -/

/-- Uniform probability measure $\frac{1}{2}(\delta_0 + \delta_1)$ on $\mathbb{Z}/2\mathbb{Z}$. -/
noncomputable def cantorBitMeasure : Measure (ZMod 2) :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1)

/-- The normalized Haar probability measure $\mu = \bigotimes_{n \in \mathbb{N}} \nu$ on $G$. -/
noncomputable def cantorMeasure : Measure CantorGroup :=
  Measure.infinitePi (fun _ : ℕ ↦ cantorBitMeasure)

/-- Definitional formula for `cantorBitMeasure`. -/
theorem cantorBitMeasure_def :
    cantorBitMeasure = (2⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1) := by rfl

/-- Definitional formula for `cantorMeasure`. -/
theorem cantorMeasure_def :
    cantorMeasure = Measure.infinitePi (fun _ : ℕ ↦ cantorBitMeasure) := by rfl

private lemma measurable_from_zmod2 {β : Type*} [MeasurableSpace β] (f : ZMod 2 → β) :
    Measurable f := fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

/-- `cantorBitMeasure` assigns mass $2^{-1}$ to each singleton in $\mathbb{Z}/2\mathbb{Z}$. -/
@[simp, grind =] theorem cantorBitMeasure_singleton (a : ZMod 2) :
    cantorBitMeasure {a} = (2⁻¹ : ℝ≥0∞) := by
  rw [cantorBitMeasure_def, smul_apply, add_apply,
    Measure.dirac_apply' _ (measurableSet_singleton a),
    Measure.dirac_apply' _ (measurableSet_singleton a), smul_eq_mul]
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp

/-- `cantorBitMeasure` is a probability measure on $\mathbb{Z}/2\mathbb{Z}$. -/
instance instIsProbabilityMeasureCantorBitMeasure : IsProbabilityMeasure cantorBitMeasure := by
  refine ⟨?_⟩
  rw [cantorBitMeasure_def, smul_apply, add_apply, Measure.dirac_apply' _ .univ,
    Measure.dirac_apply' _ .univ, Set.indicator_univ, smul_eq_mul]
  simp only [Pi.one_apply, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- `cantorMeasure` is a probability measure on `CantorGroup`. -/
instance instIsProbabilityMeasureCantorMeasure : IsProbabilityMeasure cantorMeasure := by
  rw [cantorMeasure_def]; infer_instance

/-- Every order-$n$ dyadic cylinder $I_n(x)$ has Haar measure $2^{-n}$. -/
@[simp, grind =] theorem cantorMeasure_dyadicCylinder (n : ℕ) (x : CantorGroup) :
    cantorMeasure (dyadicCylinder n x) = (2⁻¹ : ℝ≥0∞) ^ n := by
  rw [cantorMeasure_def, dyadicCylinder_eq_pi,
    Measure.infinitePi_pi (fun _ : ℕ ↦ cantorBitMeasure) (fun j _ ↦ measurableSet_singleton (x j))]
  simp [cantorBitMeasure_singleton]

/-- Every order-$n$ origin dyadic cylinder $I_n$ has Haar measure $2^{-n}$. -/
@[simp, grind =] theorem cantorMeasure_originDyadicCylinder (n : ℕ) :
    cantorMeasure (originDyadicCylinder n) = (2⁻¹ : ℝ≥0∞) ^ n := by
  rw [originDyadicCylinder_def, cantorMeasure_dyadicCylinder]

/-- Real-valued Haar measure of an order-$n$ dyadic cylinder: $\mu(I_n(x)) = 2^{-n}$. -/
theorem cantorMeasure_real_dyadicCylinder (n : ℕ) (x : CantorGroup) :
    cantorMeasure.real (dyadicCylinder n x) = (2⁻¹ : ℝ) ^ n := by
  rw [measureReal_def, cantorMeasure_dyadicCylinder, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]

/-- Real-valued Haar measure of the order-$n$ origin cylinder: $\mu(I_n) = 2^{-n}$. -/
theorem cantorMeasure_real_originDyadicCylinder (n : ℕ) :
    cantorMeasure.real (originDyadicCylinder n) = (2⁻¹ : ℝ) ^ n := by
  rw [originDyadicCylinder_def, cantorMeasure_real_dyadicCylinder]

private lemma measurePreserving_add_left_cantorBitMeasure (a : ZMod 2) :
    MeasurePreserving (a + ·) cantorBitMeasure cantorBitMeasure where
  measurable := measurable_from_zmod2 _
  map_eq := by
    have hm : Measurable (a + ·) := measurable_from_zmod2 _
    ext s hs
    rw [Measure.map_apply hm hs]
    rcases zmod2_eq_zero_or_one a with rfl | rfl
    · simp
    · rw [cantorBitMeasure_def, smul_apply, smul_apply, add_apply, add_apply,
        Measure.dirac_apply' _ (hm hs), Measure.dirac_apply' _ (hm hs),
        Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs, smul_eq_mul, smul_eq_mul]
      classical
      congr 1
      rw [Set.indicator_apply, Set.indicator_apply, Set.indicator_apply, Set.indicator_apply]
      simp only [Set.mem_preimage, Pi.one_apply]
      have h10 : (1 : ZMod 2) + 0 = 1 := rfl
      have h11 : (1 : ZMod 2) + 1 = 0 := rfl
      simp [h10, h11, add_comm]

/-- Left translation $(z + \cdot)$ preserves `cantorMeasure` for every $z \in G$. -/
theorem measurePreserving_add_left_cantorMeasure (z : CantorGroup) :
    MeasurePreserving (z + ·) cantorMeasure cantorMeasure where
  measurable := measurable_pi_iff.2 fun k ↦
    (measurable_from_zmod2 (z k + ·)).comp (measurable_pi_apply k)
  map_eq := by
    rw [cantorMeasure_def]
    change (Measure.infinitePi fun _ : ℕ ↦ cantorBitMeasure).map (fun x k ↦ z k + x k) = _
    rw [Measure.infinitePi_map_pi (fun _ : ℕ ↦ cantorBitMeasure)
      (fun k ↦ measurable_from_zmod2 (z k + ·))]
    simp_rw [(measurePreserving_add_left_cantorBitMeasure _).map_eq]

/-- Right translation $(\cdot + z)$ preserves `cantorMeasure` for every $z \in G$. -/
theorem measurePreserving_add_right_cantorMeasure (z : CantorGroup) :
    MeasurePreserving (· + z) cantorMeasure cantorMeasure := by
  rw [show (· + z) = (z + ·) from funext fun x ↦ add_comm x z]
  exact measurePreserving_add_left_cantorMeasure z

private def cantorAddLeftMeasurableEquiv (z : CantorGroup) : CantorGroup ≃ᵐ CantorGroup where
  toFun := (z + ·)
  invFun := (z + ·)
  left_inv x := by dsimp only; rw [← add_assoc, CantorGroup.add_self_eq_zero, zero_add]
  right_inv x := by dsimp only; rw [← add_assoc, CantorGroup.add_self_eq_zero, zero_add]
  measurable_toFun := (measurePreserving_add_left_cantorMeasure z).measurable
  measurable_invFun := (measurePreserving_add_left_cantorMeasure z).measurable

/-- Left-translation invariance of Lebesgue integrals against `cantorMeasure`. -/
theorem lintegral_add_left_cantorMeasure (z : CantorGroup) (f : CantorGroup → ℝ≥0∞) :
    ∫⁻ x, f (z + x) ∂cantorMeasure = ∫⁻ x, f x ∂cantorMeasure :=
  (measurePreserving_add_left_cantorMeasure z).lintegral_comp_emb
    (cantorAddLeftMeasurableEquiv z).measurableEmbedding f

/-- Right-translation invariance of Lebesgue integrals against `cantorMeasure`. -/
theorem lintegral_add_right_cantorMeasure (z : CantorGroup) (f : CantorGroup → ℝ≥0∞) :
    ∫⁻ x, f (x + z) ∂cantorMeasure = ∫⁻ x, f x ∂cantorMeasure := by
  simp_rw [add_comm _ z]; exact lintegral_add_left_cantorMeasure z f

/-- Left-translation invariance of Bochner integrals against `cantorMeasure`. -/
theorem integral_add_left_cantorMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : CantorGroup) (f : CantorGroup → E) :
    ∫ x, f (z + x) ∂cantorMeasure = ∫ x, f x ∂cantorMeasure :=
  (measurePreserving_add_left_cantorMeasure z).integral_comp
    (cantorAddLeftMeasurableEquiv z).measurableEmbedding f

/-- Right-translation invariance of Bochner integrals against `cantorMeasure`. -/
theorem integral_add_right_cantorMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : CantorGroup) (f : CantorGroup → E) :
    ∫ x, f (x + z) ∂cantorMeasure = ∫ x, f x ∂cantorMeasure := by
  simp_rw [add_comm _ z]; exact integral_add_left_cantorMeasure z f

/-! ### 4. Complement Cylinder Decomposition of $(I_M)^c$ -/

/-- Exact decomposition of $(I_M)^c = G \setminus I_M$ into dyadic cylinders indexed by the first
one or two nonzero coordinates below $M$. -/
theorem compl_originDyadicCylinder_eq_union (M : ℕ) :
    (originDyadicCylinder M)ᶜ =
      (⋃ k ∈ Finset.range (M - 1), ⋃ l ∈ Finset.Ico (k + 1) M,
        dyadicCylinder (l + 1) (cantorBitVec k + cantorBitVec l)) ∪
      (⋃ k ∈ Finset.range M, dyadicCylinder M (cantorBitVec k)) := by
  classical
  ext x
  simp only [Set.mem_compl_iff, mem_originDyadicCylinder, Set.mem_union, Set.mem_iUnion,
    Finset.mem_range, Finset.mem_Ico, mem_dyadicCylinder, Pi.add_apply]
  constructor
  · intro hx; push Not at hx
    let k := Nat.find hx
    have hk_spec : k < M ∧ x k ≠ 0 := Nat.find_spec hx
    have hk_min : ∀ j < k, x j = 0 := fun j hj ↦
      by_contra fun hxj ↦ Nat.find_min hx hj ⟨lt_trans hj hk_spec.1, hxj⟩
    have hxk : x k = 1 := (zmod2_eq_zero_or_one (x k)).resolve_left hk_spec.2
    by_cases h2 : ∃ l, k + 1 ≤ l ∧ l < M ∧ x l ≠ 0
    · left
      let l := Nat.find h2
      have hl_spec : k + 1 ≤ l ∧ l < M ∧ x l ≠ 0 := Nat.find_spec h2
      have hl_min : ∀ j, k + 1 ≤ j → j < l → x j = 0 := fun j hkj hjl ↦
        by_contra fun hxj ↦ Nat.find_min h2 hjl ⟨hkj, lt_trans hjl hl_spec.2.1, hxj⟩
      have hxl : x l = 1 := (zmod2_eq_zero_or_one (x l)).resolve_left hl_spec.2.2
      refine ⟨k, by omega, l, ⟨hl_spec.1, hl_spec.2.1⟩, fun j hj ↦ ?_⟩
      rcases lt_trichotomy j k with hjk | rfl | hkj
      · rw [hk_min j hjk, cantorBitVec_apply_of_ne hjk.ne,
          cantorBitVec_apply_of_ne (by omega), add_zero]
      · rw [hxk, cantorBitVec_apply_self, cantorBitVec_apply_of_ne (by omega), add_zero]
      · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjl | rfl
        · rw [hl_min j hkj hjl, cantorBitVec_apply_of_ne (by omega),
            cantorBitVec_apply_of_ne hjl.ne, add_zero]
        · rw [hxl, cantorBitVec_apply_of_ne (by omega), cantorBitVec_apply_self, zero_add]
    · right; push Not at h2
      refine ⟨k, hk_spec.1, fun j hj ↦ ?_⟩
      rcases lt_trichotomy j k with hjk | rfl | hkj
      · rw [hk_min j hjk, cantorBitVec_apply_of_ne hjk.ne]
      · rw [hxk, cantorBitVec_apply_self]
      · rw [h2 j hkj hj, cantorBitVec_apply_of_ne (by omega)]
  · rintro (⟨k, _, l, ⟨hkl, hlM⟩, hx⟩ | ⟨k, hkM, hx⟩) <;> push Not
    · have hxk := hx k (by omega)
      rw [cantorBitVec_apply_self, cantorBitVec_apply_of_ne (by omega), add_zero] at hxk
      exact ⟨k, by omega, hxk ▸ one_ne_zero⟩
    · have hxk := hx k hkM; rw [cantorBitVec_apply_self] at hxk
      exact ⟨k, hkM, hxk ▸ one_ne_zero⟩

/-- Distinct cells $I_{l+1}(e_k + e_l)$ ($k < l$) in the complement decomposition are disjoint. -/
theorem disjoint_dyadicCylinder_bitPair_of_ne {k₁ l₁ k₂ l₂ : ℕ} (h₁ : k₁ < l₁) (h₂ : k₂ < l₂)
    (hne : (k₁, l₁) ≠ (k₂, l₂)) :
    Disjoint (dyadicCylinder (l₁ + 1) (cantorBitVec k₁ + cantorBitVec l₁))
      (dyadicCylinder (l₂ + 1) (cantorBitVec k₂ + cantorBitVec l₂)) := by
  rw [disjoint_dyadicCylinder_iff]
  by_cases hk : k₁ = k₂
  · subst hk
    rcases lt_or_gt_of_ne (fun hl ↦ hne (Prod.ext rfl hl)) with hlt | hgt
    · refine ⟨l₁, by omega, ?_⟩
      rw [Pi.add_apply, Pi.add_apply, cantorBitVec_apply_of_ne h₁.ne', cantorBitVec_apply_self,
        cantorBitVec_apply_of_ne hlt.ne, zero_add, add_zero]; exact one_ne_zero
    · refine ⟨l₂, by omega, ?_⟩
      rw [Pi.add_apply, Pi.add_apply, cantorBitVec_apply_of_ne h₂.ne',
        cantorBitVec_apply_of_ne hgt.ne, cantorBitVec_apply_self, add_zero, zero_add]
      exact zero_ne_one
  · rcases lt_or_gt_of_ne hk with hlt | hgt
    · refine ⟨k₁, by omega, ?_⟩
      rw [Pi.add_apply, Pi.add_apply, cantorBitVec_apply_self, cantorBitVec_apply_of_ne h₁.ne,
        cantorBitVec_apply_of_ne hlt.ne, cantorBitVec_apply_of_ne (lt_trans hlt h₂).ne,
        add_zero, add_zero]; exact one_ne_zero
    · refine ⟨k₂, by omega, ?_⟩
      rw [Pi.add_apply, Pi.add_apply, cantorBitVec_apply_of_ne hgt.ne,
        cantorBitVec_apply_of_ne (lt_trans hgt h₁).ne, cantorBitVec_apply_self,
        cantorBitVec_apply_of_ne h₂.ne, add_zero, add_zero]; exact zero_ne_one

/-- The single-bit cylinders $I_M(e_k)$ for $k \in \{0, \dots, M - 1\}$ are pairwise disjoint. -/
theorem pairwiseDisjoint_dyadicCylinder_cantorBitVec (M : ℕ) :
    Set.PairwiseDisjoint (Finset.range M : Set ℕ)
      (fun k ↦ dyadicCylinder M (cantorBitVec k)) := by
  intro k₁ hk₁ k₂ hk₂ hne
  simp only [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
  change Disjoint _ _; rw [disjoint_dyadicCylinder_iff]
  refine ⟨k₁, by omega, ?_⟩
  rw [cantorBitVec_apply_self, cantorBitVec_apply_of_ne hne]; exact one_ne_zero

/-- Every double-bit cylinder $I_{l+1}(e_k + e_l)$ ($k < l < M$) is disjoint from $I_M(e_m)$. -/
theorem disjoint_dyadicCylinder_bitPair_cantorBitVec {M k l : ℕ} (hkl : k < l) (hlM : l < M)
    (m : ℕ) :
    Disjoint (dyadicCylinder (l + 1) (cantorBitVec k + cantorBitVec l))
      (dyadicCylinder M (cantorBitVec m)) := by
  rw [disjoint_dyadicCylinder_iff]
  by_cases hkm : k = m
  · subst hkm; refine ⟨l, by omega, ?_⟩
    rw [Pi.add_apply, cantorBitVec_apply_of_ne hkl.ne', cantorBitVec_apply_self, zero_add]
    exact one_ne_zero
  · refine ⟨k, by omega, ?_⟩
    rw [Pi.add_apply, cantorBitVec_apply_self, cantorBitVec_apply_of_ne hkl.ne,
      cantorBitVec_apply_of_ne hkm, add_zero]; exact one_ne_zero

/-- Disjointness of the two union parts in `compl_originDyadicCylinder_eq_union`. -/
theorem disjoint_compl_originDyadicCylinder_parts (M : ℕ) :
    Disjoint
      (⋃ k ∈ Finset.range (M - 1), ⋃ l ∈ Finset.Ico (k + 1) M,
        dyadicCylinder (l + 1) (cantorBitVec k + cantorBitVec l))
      (⋃ m ∈ Finset.range M, dyadicCylinder M (cantorBitVec m)) := by
  simp only [Set.disjoint_iUnion_left, Set.disjoint_iUnion_right, Finset.mem_Ico]
  exact fun m _ k _ l hkl ↦ disjoint_dyadicCylinder_bitPair_cantorBitVec (by omega) hkl.2 m

private lemma pairwiseDisjoint_bitPair_outer (M : ℕ) :
    Set.PairwiseDisjoint (Finset.range (M - 1) : Set ℕ)
      (fun k ↦ ⋃ l ∈ Finset.Ico (k + 1) M,
        dyadicCylinder (l + 1) (cantorBitVec k + cantorBitVec l)) := by
  intro k₁ _ k₂ _ hne; change Disjoint _ _
  simp only [Set.disjoint_iUnion_left, Set.disjoint_iUnion_right, Finset.mem_Ico]
  exact fun l₂ hl₂ l₁ hl₁ ↦ disjoint_dyadicCylinder_bitPair_of_ne (by omega) (by omega)
    fun h ↦ hne (congrArg Prod.fst h)

private lemma pairwiseDisjoint_bitPair_inner (M k : ℕ) :
    Set.PairwiseDisjoint (Finset.Ico (k + 1) M : Set ℕ)
      (fun l ↦ dyadicCylinder (l + 1) (cantorBitVec k + cantorBitVec l)) := by
  intro l₁ hl₁ l₂ hl₂ hne; simp only [Finset.mem_coe, Finset.mem_Ico] at hl₁ hl₂
  exact disjoint_dyadicCylinder_bitPair_of_ne (by omega) (by omega)
    fun h ↦ hne (congrArg Prod.snd h)

private lemma setLIntegral_union_of_measurable {A B : Set CantorGroup}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B)
    {f : CantorGroup → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in A ∪ B, f x ∂cantorMeasure =
      ∫⁻ x in A, f x ∂cantorMeasure + ∫⁻ x in B, f x ∂cantorMeasure := by
  rw [← lintegral_indicator (hA.union hB), Set.indicator_union_of_disjoint hAB f,
    lintegral_add_left (hf.indicator hA), lintegral_indicator hA, lintegral_indicator hB]

private lemma setLIntegral_biUnion_finset_of_measurable {ι : Type*} (t : Finset ι)
    {s : ι → Set CantorGroup} (hs : ∀ i ∈ t, MeasurableSet (s i))
    (hd : Set.PairwiseDisjoint (t : Set ι) s) {f : CantorGroup → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in ⋃ i ∈ t, s i, f x ∂cantorMeasure =
      ∑ i ∈ t, ∫⁻ x in s i, f x ∂cantorMeasure := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hat]
    have ha := hs a (Finset.mem_insert_self a t)
    have ht := Finset.measurableSet_biUnion t fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
    have hdisj : Disjoint (s a) (⋃ i ∈ t, s i) := Set.disjoint_iUnion₂_right.mpr fun i hi ↦
      hd (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hi)
        (ne_of_mem_of_not_mem hi hat).symm
    rw [setLIntegral_union_of_measurable ha ht hdisj hf,
      ih (fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
        (hd.subset (Finset.coe_subset.mpr (Finset.subset_insert a t)))]

/-- Lebesgue integral decomposition over $(I_M)^c$ matching the complement cylinder partition. -/
theorem lintegral_compl_originDyadicCylinder (M : ℕ) {f : CantorGroup → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x in (originDyadicCylinder M)ᶜ, f x ∂cantorMeasure =
      (∑ k ∈ Finset.range (M - 1), ∑ l ∈ Finset.Ico (k + 1) M,
        ∫⁻ x in dyadicCylinder (l + 1) (cantorBitVec k + cantorBitVec l), f x ∂cantorMeasure) +
      ∑ k ∈ Finset.range M, ∫⁻ x in dyadicCylinder M (cantorBitVec k), f x ∂cantorMeasure := by
  have hm1 := Finset.measurableSet_biUnion (Finset.range (M - 1)) fun k _ ↦
    Finset.measurableSet_biUnion (Finset.Ico (k + 1) M) fun l _ ↦
      measurableSet_dyadicCylinder (l + 1) (cantorBitVec k + cantorBitVec l)
  have hm2 := Finset.measurableSet_biUnion (Finset.range M) fun k _ ↦
    measurableSet_dyadicCylinder M (cantorBitVec k)
  rw [compl_originDyadicCylinder_eq_union M,
    setLIntegral_union_of_measurable hm1 hm2 (disjoint_compl_originDyadicCylinder_parts M) hf,
    setLIntegral_biUnion_finset_of_measurable (Finset.range (M - 1))
      (fun k _ ↦ Finset.measurableSet_biUnion _ fun l _ ↦ measurableSet_dyadicCylinder _ _)
      (pairwiseDisjoint_bitPair_outer M) hf,
    setLIntegral_biUnion_finset_of_measurable (Finset.range M)
      (fun k _ ↦ measurableSet_dyadicCylinder _ _)
      (pairwiseDisjoint_dyadicCylinder_cantorBitVec M) hf]
  exact congrArg (· + _) (Finset.sum_congr rfl fun k _ ↦
    setLIntegral_biUnion_finset_of_measurable (Finset.Ico (k + 1) M)
      (fun l _ ↦ measurableSet_dyadicCylinder _ _) (pairwiseDisjoint_bitPair_inner M k) hf)

/-- Bochner set-integral decomposition over $(I_M)^c$ matching the complement cylinder partition. -/
theorem setIntegral_compl_originDyadicCylinder {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M : ℕ) {f : CantorGroup → E}
    (hf : IntegrableOn f (originDyadicCylinder M)ᶜ cantorMeasure) :
    ∫ x in (originDyadicCylinder M)ᶜ, f x ∂cantorMeasure =
      (∑ k ∈ Finset.range (M - 1), ∑ l ∈ Finset.Ico (k + 1) M,
        ∫ x in dyadicCylinder (l + 1) (cantorBitVec k + cantorBitVec l), f x ∂cantorMeasure) +
      ∑ k ∈ Finset.range M, ∫ x in dyadicCylinder M (cantorBitVec k), f x ∂cantorMeasure := by
  let A := ⋃ k ∈ Finset.range (M - 1), ⋃ l ∈ Finset.Ico (k + 1) M,
    dyadicCylinder (l + 1) (cantorBitVec k + cantorBitVec l)
  let B := ⋃ k ∈ Finset.range M, dyadicCylinder M (cantorBitVec k)
  have hAB : (originDyadicCylinder M)ᶜ = A ∪ B := compl_originDyadicCylinder_eq_union M
  have hmB : MeasurableSet B :=
    Finset.measurableSet_biUnion _ fun k _ ↦ measurableSet_dyadicCylinder _ _
  have hfA : IntegrableOn f A cantorMeasure := hf.mono_set (hAB ▸ Set.subset_union_left)
  have hfB : IntegrableOn f B cantorMeasure := hf.mono_set (hAB ▸ Set.subset_union_right)
  rw [hAB, setIntegral_union (disjoint_compl_originDyadicCylinder_parts M) hmB hfA hfB,
    integral_biUnion_finset (Finset.range (M - 1))
      (fun k _ ↦ Finset.measurableSet_biUnion _ fun l _ ↦ measurableSet_dyadicCylinder _ _)
      (pairwiseDisjoint_bitPair_outer M)
      (fun k hk ↦ hfA.mono_set fun x hx ↦ Set.mem_biUnion hk hx),
    integral_biUnion_finset (Finset.range M) (fun k _ ↦ measurableSet_dyadicCylinder _ _)
      (pairwiseDisjoint_dyadicCylinder_cantorBitVec M)
      (fun k hk ↦ hfB.mono_set fun x hx ↦ Set.mem_biUnion hk hx)]
  refine congrArg (· + _) (Finset.sum_congr rfl fun k hk ↦ ?_)
  have hfk := hfA.mono_set fun x hx ↦ Set.mem_biUnion hk hx
  exact integral_biUnion_finset (Finset.Ico (k + 1) M)
    (fun l _ ↦ measurableSet_dyadicCylinder _ _) (pairwiseDisjoint_bitPair_inner M k)
    (fun l hl ↦ hfk.mono_set fun x hx ↦ Set.mem_biUnion hl hx)

/-! ### 5. Rademacher Functions on `CantorGroup` -/

/-- The $k$-th Rademacher function $r_k : G \to \mathbb{R}$, $+1$ on $x_k = 0$ and $-1$ on
$x_k = 1$. -/
def walshRademacher (k : ℕ) (x : CantorGroup) : ℝ := if x k = 0 then 1 else -1

/-- Definitional formula for `walshRademacher`. -/
theorem walshRademacher_def (k : ℕ) (x : CantorGroup) :
    walshRademacher k x = if x k = 0 then 1 else -1 := by rfl

/-- Sign-power representation $r_k(x) = (-1)^{x_k}$ via `ZMod.val`. -/
theorem walshRademacher_eq_neg_one_pow (k : ℕ) (x : CantorGroup) :
    walshRademacher k x = (-1 : ℝ) ^ (x k).val := by
  rcases zmod2_eq_zero_or_one (x k) with h0 | h1
  · simp [walshRademacher_def, h0]
  · rw [walshRademacher_def, h1]
    have hv : (1 : ZMod 2).val = 1 := rfl
    rw [hv]; norm_num

/-- Every Rademacher function evaluates to $1$ at $0 \in G$. -/
@[simp, grind =] theorem walshRademacher_zero (k : ℕ) : walshRademacher k 0 = 1 := by
  simp [walshRademacher_def]

/-- Evaluating $r_k$ at $e_k$ yields $-1$. -/
@[simp, grind =] theorem walshRademacher_cantorBitVec_self (k : ℕ) :
    walshRademacher k (cantorBitVec k) = -1 := by simp [walshRademacher_def]

/-- Evaluating $r_k$ at $e_n$ for $k \ne n$ yields $1$. -/
theorem walshRademacher_cantorBitVec_of_ne {k n : ℕ} (h : k ≠ n) :
    walshRademacher k (cantorBitVec n) = 1 := by
  simp [walshRademacher_def, cantorBitVec_apply_of_ne h]

/-- Every Rademacher function has unit absolute value everywhere on $G$. -/
@[simp, grind =] theorem abs_walshRademacher (k : ℕ) (x : CantorGroup) :
    |walshRademacher k x| = 1 := by rw [walshRademacher_def]; split_ifs <;> norm_num

/-- Every Rademacher function squares to $1$ everywhere on $G$. -/
@[simp, grind =] theorem walshRademacher_sq (k : ℕ) (x : CantorGroup) :
    walshRademacher k x ^ 2 = 1 := by rw [walshRademacher_def]; split_ifs <;> norm_num

/-- Pointwise self-product identity $r_k(x) r_k(x) = 1$. -/
@[simp, grind =] theorem walshRademacher_mul_self (k : ℕ) (x : CantorGroup) :
    walshRademacher k x * walshRademacher k x = 1 := by rw [← sq, walshRademacher_sq]

/-- Character homomorphism identity $r_k(x + y) = r_k(x) r_k(y)$ on `CantorGroup`. -/
theorem walshRademacher_add (k : ℕ) (x y : CantorGroup) :
    walshRademacher k (x + y) = walshRademacher k x * walshRademacher k y := by
  simp only [walshRademacher_def, Pi.add_apply]
  rcases zmod2_eq_zero_or_one (x k) with hx | hx <;>
    rcases zmod2_eq_zero_or_one (y k) with hy | hy
  · simp [hx, hy]
  · simp [hx, hy]
  · simp [hx, hy]
  · have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    simp [hx, hy, h11]

/-- Every Rademacher function $r_k : G \to \mathbb{R}$ is continuous on `CantorGroup`. -/
@[fun_prop] theorem continuous_walshRademacher (k : ℕ) : Continuous (walshRademacher k) := by
  change Continuous ((fun a : ZMod 2 ↦ if a = 0 then (1 : ℝ) else -1) ∘ fun x : CantorGroup ↦ x k)
  exact continuous_of_discreteTopology.comp (continuous_apply k)

/-- Every Rademacher function $r_k : G \to \mathbb{R}$ is measurable on `CantorGroup`. -/
@[fun_prop] theorem measurable_walshRademacher (k : ℕ) : Measurable (walshRademacher k) :=
  (measurable_from_zmod2 (fun a : ZMod 2 ↦ if a = 0 then (1 : ℝ) else -1)).comp
    (measurable_pi_apply k)

/-- Every Rademacher function $r_k$ is Bochner integrable under `cantorMeasure`. -/
theorem integrable_walshRademacher (k : ℕ) : Integrable (walshRademacher k) cantorMeasure :=
  Integrable.of_bound (measurable_walshRademacher k).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs])

/-- Every Rademacher function $r_k$ has mean zero under `cantorMeasure`. -/
theorem integral_walshRademacher (k : ℕ) : ∫ x, walshRademacher k x ∂cantorMeasure = 0 := by
  have hshift := integral_add_left_cantorMeasure (cantorBitVec k) (walshRademacher k)
  have hneg : ∫ x, walshRademacher k (cantorBitVec k + x) ∂cantorMeasure =
      -(∫ x, walshRademacher k x ∂cantorMeasure) := by
    simp_rw [walshRademacher_add, walshRademacher_cantorBitVec_self, neg_one_mul]
    exact integral_neg (walshRademacher k)
  linarith

/-- Mutual independence of the Rademacher family $(r_k)_{k \in \mathbb{N}}$ on `CantorGroup`. -/
theorem iIndepFun_walshRademacher : ProbabilityTheory.iIndepFun walshRademacher cantorMeasure := by
  rw [cantorMeasure_def]
  exact ProbabilityTheory.iIndepFun_infinitePi
    (X := fun _ (a : ZMod 2) ↦ if a = 0 then (1 : ℝ) else -1) (fun _ ↦ measurable_from_zmod2 _)

/-! ### 6. Binary Expansion, Variation $V(n)$, Run Decomposition, and Fine's Asymptotic -/

/-- The $k$-th binary digit $\varepsilon_k(n) = \lfloor n / 2^k \rfloor \bmod 2 \in \{0, 1\}$. -/
def natBinDigit (n k : ℕ) : ℕ := (n / 2 ^ k) % 2

/-- Definitional formula for `natBinDigit`. -/
theorem natBinDigit_def (n k : ℕ) : natBinDigit n k = (n / 2 ^ k) % 2 := by rfl

/-- All binary digits of $0$ vanish. -/
@[simp, grind =] theorem natBinDigit_zero_left (k : ℕ) : natBinDigit 0 k = 0 := by
  simp [natBinDigit_def]

/-- The $0$-th binary digit of $n$ is $n \bmod 2$. -/
@[simp, grind =] theorem natBinDigit_zero_right (n : ℕ) : natBinDigit n 0 = n % 2 := by
  simp [natBinDigit_def]

/-- Shifting the bit index by $1$ divides the argument by $2$. -/
theorem natBinDigit_succ (n k : ℕ) : natBinDigit n (k + 1) = natBinDigit (n / 2) k := by
  rw [natBinDigit_def, natBinDigit_def, pow_succ', ← Nat.div_div_eq_div_mul]

/-- Every binary digit is strictly less than $2$. -/
theorem natBinDigit_lt_two (n k : ℕ) : natBinDigit n k < 2 := by
  rw [natBinDigit_def]; exact Nat.mod_lt _ two_pos

/-- Every binary digit equals $0$ or $1$. -/
theorem natBinDigit_eq_zero_or_one (n k : ℕ) : natBinDigit n k = 0 ∨ natBinDigit n k = 1 := by
  have h := natBinDigit_lt_two n k; omega

/-- For $n < 2^k$, the $k$-th binary digit of $n$ is $0$. -/
theorem natBinDigit_eq_zero_of_lt {n k : ℕ} (h : n < 2 ^ k) : natBinDigit n k = 0 := by
  rw [natBinDigit_def, Nat.div_eq_of_lt h, Nat.zero_mod]

/-- The $k$-th binary digit of $2^k$ is $1$. -/
@[simp, grind =] theorem natBinDigit_two_pow_self (k : ℕ) : natBinDigit (2 ^ k) k = 1 := by
  rw [natBinDigit_def, Nat.div_self (pow_pos two_pos k)]

/-- For $j \ne k$, the $j$-th binary digit of $2^k$ is $0$. -/
theorem natBinDigit_two_pow_of_ne {k j : ℕ} (h : j ≠ k) : natBinDigit (2 ^ k) j = 0 := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [natBinDigit_def]
    have hpow : 2 ^ k = 2 * 2 ^ (k - j - 1) * 2 ^ j := by
      calc 2 ^ k = 2 ^ (1 + (k - j - 1) + j) := by congr 1; omega
        _ = 2 * 2 ^ (k - j - 1) * 2 ^ j := by rw [pow_add, pow_add, pow_one]
    rw [hpow, Nat.mul_div_cancel _ (pow_pos two_pos j), Nat.mul_mod_right]
  · exact natBinDigit_eq_zero_of_lt (Nat.pow_lt_pow_right one_lt_two hgt)

/-- Index of the highest nonzero binary bit of $n$ ($\lfloor \log_2 n \rfloor$, $0$ at $n = 0$). -/
def natHighBit (n : ℕ) : ℕ := Nat.log 2 n

/-- Definitional formula for `natHighBit`. -/
theorem natHighBit_def (n : ℕ) : natHighBit n = Nat.log 2 n := by rfl

/-- `natHighBit 0 = 0`. -/
@[simp, grind =] theorem natHighBit_zero : natHighBit 0 = 0 := by
  rw [natHighBit_def]; exact Nat.log_zero_right 2

/-- `natHighBit (2 ^ k) = k` for every $k \in \mathbb{N}$. -/
@[simp, grind =] theorem natHighBit_two_pow (k : ℕ) : natHighBit (2 ^ k) = k := by
  rw [natHighBit_def]; exact Nat.log_pow one_lt_two k

/-- Lower bound $2^{\mathrm{natHighBit}(n)} \le n$ for every positive integer $n > 0$. -/
theorem two_pow_natHighBit_le {n : ℕ} (hn : 0 < n) : 2 ^ natHighBit n ≤ n := by
  rw [natHighBit_def]; exact Nat.pow_log_le_self 2 hn.ne'

/-- Strict upper bound $n < 2^{\mathrm{natHighBit}(n) + 1}$ for every $n \in \mathbb{N}$. -/
theorem lt_two_pow_natHighBit_succ (n : ℕ) : n < 2 ^ (natHighBit n + 1) := by
  rw [natHighBit_def]; exact Nat.lt_pow_succ_log_self one_lt_two n

/-- Finite support of $1$-bits in the binary expansion of $n$. -/
def natBitSupport (n : ℕ) : Finset ℕ :=
  (Finset.range (natHighBit n + 1)).filter fun k ↦ natBinDigit n k = 1

/-- Definitional formula for `natBitSupport`. -/
theorem natBitSupport_def (n : ℕ) :
    natBitSupport n = (Finset.range (natHighBit n + 1)).filter fun k ↦ natBinDigit n k = 1 := by
  rfl

/-- Membership in `natBitSupport n` is equivalent to `natBinDigit n k = 1`. -/
@[simp, grind =] theorem mem_natBitSupport {n k : ℕ} :
    k ∈ natBitSupport n ↔ natBinDigit n k = 1 := by
  rw [natBitSupport_def, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  by_contra! hk
  have hlt := lt_of_lt_of_le (lt_two_pow_natHighBit_succ n) (Nat.pow_le_pow_right two_pos hk)
  exact zero_ne_one (natBinDigit_eq_zero_of_lt hlt ▸ h)

/-- `natBitSupport 0` is empty. -/
@[simp, grind =] theorem natBitSupport_zero : natBitSupport 0 = ∅ := by ext k; simp

private lemma sum_range_two_pow_add_one (m : ℕ) : (∑ k ∈ Finset.range m, 2 ^ k) + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega

private lemma sum_range_natBinDigit_mul_two_pow :
    ∀ (M n : ℕ), n < 2 ^ M → ∑ k ∈ Finset.range M, natBinDigit n k * 2 ^ k = n
  | 0, n, hn => by simp [show n = 0 by simpa using hn]
  | M + 1, n, hn => by
    rw [Finset.sum_range_succ', natBinDigit_zero_right, pow_zero, mul_one]
    have hdiv : n / 2 < 2 ^ M := by rw [pow_succ'] at hn; omega
    have hshift : ∑ k ∈ Finset.range M, natBinDigit n (k + 1) * 2 ^ (k + 1) =
        2 * ∑ k ∈ Finset.range M, natBinDigit (n / 2) k * 2 ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [natBinDigit_succ, pow_succ']; ring
    rw [hshift, sum_range_natBinDigit_mul_two_pow M (n / 2) hdiv]; omega

/-- Binary expansion identity: $n = \sum_{k \in \mathrm{natBitSupport}(n)} 2^k$. -/
theorem sum_two_pow_natBitSupport (n : ℕ) : ∑ k ∈ natBitSupport n, 2 ^ k = n := by
  conv_rhs =>
    rw [← sum_range_natBinDigit_mul_two_pow (natHighBit n + 1) n (lt_two_pow_natHighBit_succ n)]
  rw [natBitSupport_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases natBinDigit_eq_zero_or_one n k with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma natBinDigit_sum_two_pow (s : Finset ℕ) (j : ℕ) :
    natBinDigit (∑ k ∈ s, 2 ^ k) j = if j ∈ s then 1 else 0 := by
  let s_lt := s.filter (· < j)
  let s_ge := s.filter (j ≤ ·)
  have hsplit : ∑ k ∈ s, 2 ^ k = (∑ k ∈ s_lt, 2 ^ k) + ∑ k ∈ s_ge, 2 ^ k := by
    rw [← Finset.sum_filter_add_sum_filter_not s (· < j)]; congr 2; ext k; simp [s_ge]
  have hlt_bound : ∑ k ∈ s_lt, 2 ^ k < 2 ^ j := by
    have hle : ∑ k ∈ s_lt, 2 ^ k ≤ ∑ k ∈ Finset.range j, 2 ^ k :=
      Finset.sum_le_sum_of_subset fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
    have hpow := sum_range_two_pow_add_one j; omega
  have hge_val : ∑ k ∈ s_ge, 2 ^ k = (∑ k ∈ s_ge, 2 ^ (k - j)) * 2 ^ j := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [← pow_add, Nat.sub_add_cancel (Finset.mem_filter.mp hk).2]
  have hmod : (∑ k ∈ s_ge, 2 ^ (k - j)) % 2 = if j ∈ s then 1 else 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not s_ge (· = j)]
    have h2 : (∑ k ∈ s_ge.filter (fun k ↦ ¬k = j), 2 ^ (k - j)) % 2 = 0 := by
      rw [Finset.sum_nat_mod]
      have hz : ∑ k ∈ s_ge.filter (fun k ↦ ¬k = j), (2 ^ (k - j)) % 2 = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          simp only [s_ge, Finset.mem_filter] at hk
          have hpos : 1 ≤ k - j := by omega
          rw [← Nat.sub_add_cancel hpos, pow_succ', Nat.mul_mod_right]
      simp [hz]
    by_cases hjs : j ∈ s
    · have h1 : s_ge.filter (· = j) = {j} := by
        ext k; simp only [s_ge, Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h ▸ hjs, h ▸ le_rfl⟩, h⟩⟩
      rw [h1, Finset.sum_singleton, Nat.sub_self, pow_zero, Nat.add_mod, h2]; simp [hjs]
    · have h1 : s_ge.filter (· = j) = ∅ := by
        ext k; simp only [s_ge, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        rintro ⟨hk, _⟩ rfl; exact hjs hk
      rw [h1, Finset.sum_empty, zero_add, h2]; simp [hjs]
  rw [natBinDigit_def, hsplit, hge_val, Nat.add_mul_div_right _ _ (pow_pos two_pos j),
    Nat.div_eq_of_lt hlt_bound, zero_add, hmod]

/-- Fine's binary variation $V(n) = \varepsilon_0(n) + \sum_{k=1}^{\mathrm{natHighBit}(n) + 1}
|\varepsilon_k(n) - \varepsilon_{k-1}(n)|$. -/
def natBinVariation (n : ℕ) : ℕ :=
  natBinDigit n 0 +
    ∑ k ∈ Finset.Icc 1 (natHighBit n + 1),
      Int.natAbs ((natBinDigit n k : ℤ) - (natBinDigit n (k - 1) : ℤ))

/-- Definitional formula for `natBinVariation`. -/
theorem natBinVariation_def (n : ℕ) :
    natBinVariation n =
      natBinDigit n 0 +
        ∑ k ∈ Finset.Icc 1 (natHighBit n + 1),
          Int.natAbs ((natBinDigit n k : ℤ) - (natBinDigit n (k - 1) : ℤ)) := by rfl

private abbrev binDiffTerm (n k : ℕ) : ℕ :=
  Int.natAbs ((natBinDigit n (k + 1) : ℤ) - (natBinDigit n k : ℤ))

private lemma binDiffTerm_eq_zero_of_lt {n k : ℕ} (h : n < 2 ^ k) : binDiffTerm n k = 0 := by
  have h1 := lt_trans h (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self k))
  simp [binDiffTerm, natBinDigit_eq_zero_of_lt h, natBinDigit_eq_zero_of_lt h1]

private lemma sum_Icc_succ_binDiffTerm (n M : ℕ) :
    (∑ k ∈ Finset.Icc 1 M,
      Int.natAbs ((natBinDigit n k : ℤ) - (natBinDigit n (k - 1) : ℤ))) =
      ∑ k ∈ Finset.range M, binDiffTerm n k := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Finset.sum_range_succ, ← ih, add_comm]; rfl

private lemma natBinVariation_eq_sum_range {n M : ℕ} (hM : n < 2 ^ M) :
    natBinVariation n = natBinDigit n 0 + ∑ k ∈ Finset.range M, binDiffTerm n k := by
  rw [natBinVariation_def, sum_Icc_succ_binDiffTerm]; congr 1
  rcases le_or_gt (natHighBit n + 1) M with hle | hgt
  · refine Finset.sum_subset (Finset.range_mono hle) fun k _ hkH ↦ ?_
    rw [Finset.mem_range, not_lt] at hkH
    exact binDiffTerm_eq_zero_of_lt
      (lt_of_lt_of_le (lt_two_pow_natHighBit_succ n) (Nat.pow_le_pow_right two_pos hkH))
  · symm; refine Finset.sum_subset (Finset.range_mono hgt.le) fun k _ hkM ↦ ?_
    rw [Finset.mem_range, not_lt] at hkM
    exact binDiffTerm_eq_zero_of_lt (lt_of_lt_of_le hM (Nat.pow_le_pow_right two_pos hkM))

/-- Infinite series representation of the difference part of Fine's binary variation. -/
theorem hasSum_natBinVariation_diff (n : ℕ) :
    HasSum (fun k : ℕ ↦ Int.natAbs ((natBinDigit n (k + 1) : ℤ) - (natBinDigit n k : ℤ)))
      (natBinVariation n - natBinDigit n 0) := by
  rw [show natBinVariation n - natBinDigit n 0 =
      ∑ k ∈ Finset.range (natHighBit n + 1), binDiffTerm n k by
    rw [natBinVariation_eq_sum_range (lt_two_pow_natHighBit_succ n), Nat.add_sub_cancel_left]]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  exact binDiffTerm_eq_zero_of_lt
    (lt_of_lt_of_le (lt_two_pow_natHighBit_succ n) (Nat.pow_le_pow_right two_pos hk))

/-- Fine's binary variation vanishes at $0$: $V(0) = 0$. -/
@[simp, grind =] theorem natBinVariation_zero : natBinVariation 0 = 0 := by
  rw [natBinVariation_eq_sum_range (M := 0) one_pos]; simp

private lemma natBinVariation_two_mul (q : ℕ) :
    natBinVariation (2 * q) = natBinVariation q := by
  let M := natHighBit q + 1
  have hq : q < 2 ^ M := lt_two_pow_natHighBit_succ q
  have h2q : 2 * q < 2 ^ (M + 1) := by rw [pow_succ']; omega
  rw [natBinVariation_eq_sum_range h2q, natBinVariation_eq_sum_range hq,
    Finset.sum_range_succ', natBinDigit_zero_right, Nat.mul_mod_right, zero_add]
  have h0 : binDiffTerm (2 * q) 0 = natBinDigit q 0 := by
    simp only [binDiffTerm, natBinDigit_succ, Nat.mul_div_right _ two_pos, natBinDigit_zero_right,
      Nat.mul_mod_right, Nat.cast_zero, sub_zero, Int.natAbs_natCast]
  have hshift : ∑ k ∈ Finset.range M, binDiffTerm (2 * q) (k + 1) =
      ∑ k ∈ Finset.range M, binDiffTerm q k :=
    Finset.sum_congr rfl fun k _ ↦ by
      simp [binDiffTerm, natBinDigit_succ, Nat.mul_div_right _ two_pos]
  rw [h0, hshift, add_comm]

private lemma natBinVariation_two_mul_add_one (q : ℕ) :
    natBinVariation (2 * q + 1) = natBinVariation q + 2 * (1 - q % 2) := by
  let M := natHighBit q + 1
  have hq : q < 2 ^ M := lt_two_pow_natHighBit_succ q
  have h2q1 : 2 * q + 1 < 2 ^ (M + 1) := by rw [pow_succ']; omega
  rw [natBinVariation_eq_sum_range h2q1, natBinVariation_eq_sum_range hq,
    Finset.sum_range_succ', natBinDigit_zero_right]
  have hmod1 : (2 * q + 1) % 2 = 1 := by omega
  have hdiv : (2 * q + 1) / 2 = q := by omega
  have hshift : ∑ k ∈ Finset.range M, binDiffTerm (2 * q + 1) (k + 1) =
      ∑ k ∈ Finset.range M, binDiffTerm q k :=
    Finset.sum_congr rfl fun k _ ↦ by simp [binDiffTerm, natBinDigit_succ, hdiv]
  have h0 : 1 + binDiffTerm (2 * q + 1) 0 = natBinDigit q 0 + 2 * (1 - q % 2) := by
    simp only [binDiffTerm, natBinDigit_succ, hdiv, natBinDigit_zero_right, hmod1]
    rcases (by omega : q % 2 = 0 ∨ q % 2 = 1) with hqm | hqm <;> simp [hqm]
  rw [hmod1, hshift]; omega

/-- Predicate stating that $(s, l, m)$ is a separated binary run decomposition of $n$. -/
def IsBinRunDecomp (n s : ℕ) (l m : Fin s → ℕ) : Prop :=
  (∀ i, l i ≤ m i) ∧ (∀ i j, i < j → m i + 2 ≤ l j) ∧
    n = ∑ i : Fin s, ∑ k ∈ Finset.Icc (l i) (m i), 2 ^ k

/-- Definitional formula for `IsBinRunDecomp`. -/
theorem isBinRunDecomp_def (n s : ℕ) (l m : Fin s → ℕ) :
    IsBinRunDecomp n s l m ↔
      (∀ i, l i ≤ m i) ∧ (∀ i j, i < j → m i + 2 ≤ l j) ∧
        n = ∑ i : Fin s, ∑ k ∈ Finset.Icc (l i) (m i), 2 ^ k := by rfl

private lemma IsBinRunDecomp.strictMono_lower {n s : ℕ} {l m : Fin s → ℕ}
    (h : IsBinRunDecomp n s l m) : StrictMono l := fun i j hij ↦ by
  have := h.1 i; have := h.2.1 i j hij; omega

private lemma IsBinRunDecomp.strictMono_upper {n s : ℕ} {l m : Fin s → ℕ}
    (h : IsBinRunDecomp n s l m) : StrictMono m := fun i j hij ↦ by
  have := h.1 j; have := h.2.1 i j hij; omega

private lemma IsBinRunDecomp.natBinDigit_eq_one_iff {n s : ℕ} {l m : Fin s → ℕ}
    (h : IsBinRunDecomp n s l m) (k : ℕ) :
    natBinDigit n k = 1 ↔ ∃ i : Fin s, l i ≤ k ∧ k ≤ m i := by
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin s)) : Set (Fin s))
      (fun i ↦ Finset.Icc (l i) (m i)) := by
    intro i _ j _ hij; change Disjoint _ _; rw [Finset.disjoint_left]
    intro x hxi hxj; rw [Finset.mem_Icc] at hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have := h.2.1 i j hlt; omega
    · have := h.2.1 j i hgt; omega
  have hn : n = ∑ x ∈ Finset.univ.biUnion (fun i ↦ Finset.Icc (l i) (m i)), 2 ^ x := by
    rw [Finset.sum_biUnion hdisj]; exact h.2.2
  rw [hn, natBinDigit_sum_two_pow]; simp

private lemma IsBinRunDecomp.mem_range_lower_iff {n s : ℕ} {l m : Fin s → ℕ}
    (h : IsBinRunDecomp n s l m) (k : ℕ) :
    k ∈ Set.range l ↔ natBinDigit n k = 1 ∧ (k = 0 ∨ natBinDigit n (k - 1) = 0) := by
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨(h.natBinDigit_eq_one_iff (l i)).mpr ⟨i, le_rfl, h.1 i⟩, ?_⟩
    rcases eq_or_ne (l i) 0 with h0 | hne
    · exact Or.inl h0
    · right
      rcases natBinDigit_eq_zero_or_one n (l i - 1) with hd0 | hd1
      · exact hd0
      · obtain ⟨j, hjl, hjm⟩ := (h.natBinDigit_eq_one_iff (l i - 1)).mp hd1
        rcases lt_trichotomy j i with hlt | rfl | hgt
        · have := h.2.1 j i hlt; omega
        · omega
        · have := h.2.1 i j hgt; have := h.1 i; omega
  · rintro ⟨hk1, hkprev⟩
    obtain ⟨i, hil, him⟩ := (h.natBinDigit_eq_one_iff k).mp hk1
    refine ⟨i, by_contra fun hne ↦ ?_⟩
    have hlt : l i < k := lt_of_le_of_ne hil hne
    have hprev1 := (h.natBinDigit_eq_one_iff (k - 1)).mpr ⟨i, by omega, by omega⟩
    rcases hkprev with rfl | hd0 <;> omega

private lemma IsBinRunDecomp.mem_range_upper_iff {n s : ℕ} {l m : Fin s → ℕ}
    (h : IsBinRunDecomp n s l m) (k : ℕ) :
    k ∈ Set.range m ↔ natBinDigit n k = 1 ∧ natBinDigit n (k + 1) = 0 := by
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨(h.natBinDigit_eq_one_iff (m i)).mpr ⟨i, h.1 i, le_rfl⟩, ?_⟩
    rcases natBinDigit_eq_zero_or_one n (m i + 1) with hd0 | hd1
    · exact hd0
    · obtain ⟨j, hjl, hjm⟩ := (h.natBinDigit_eq_one_iff (m i + 1)).mp hd1
      rcases lt_trichotomy j i with hlt | rfl | hgt
      · have := h.2.1 j i hlt; have := h.1 i; omega
      · omega
      · have := h.2.1 i j hgt; omega
  · rintro ⟨hk1, hknext⟩
    obtain ⟨i, hil, him⟩ := (h.natBinDigit_eq_one_iff k).mp hk1
    refine ⟨i, by_contra fun hne ↦ ?_⟩
    have hlt : k < m i := lt_of_le_of_ne him (Ne.symm hne)
    have hnext1 := (h.natBinDigit_eq_one_iff (k + 1)).mpr ⟨i, by omega, by omega⟩
    omega

/-- Uniqueness of the separated binary run decomposition of $n$. -/
theorem IsBinRunDecomp.unique {n s₁ s₂ : ℕ} {l₁ m₁ : Fin s₁ → ℕ} {l₂ m₂ : Fin s₂ → ℕ}
    (h₁ : IsBinRunDecomp n s₁ l₁ m₁) (h₂ : IsBinRunDecomp n s₂ l₂ m₂) :
    s₁ = s₂ ∧ ∀ (i₁ : Fin s₁) (i₂ : Fin s₂), (i₁ : ℕ) = (i₂ : ℕ) →
      l₁ i₁ = l₂ i₂ ∧ m₁ i₁ = m₂ i₂ := by
  have hrl : Set.range l₁ = Set.range l₂ := by
    ext k; rw [h₁.mem_range_lower_iff, h₂.mem_range_lower_iff]
  have hrm : Set.range m₁ = Set.range m₂ := by
    ext k; rw [h₁.mem_range_upper_iff, h₂.mem_range_upper_iff]
  have hs : s₁ = s₂ := by
    have hc1 : Set.ncard (Set.range l₁) = s₁ := by
      rw [Set.ncard_range_of_injective h₁.strictMono_lower.injective, Nat.card_fin]
    have hc2 : Set.ncard (Set.range l₂) = s₂ := by
      rw [Set.ncard_range_of_injective h₂.strictMono_lower.injective, Nat.card_fin]
    rw [← hc1, hrl, hc2]
  subst hs
  have hl : l₁ = l₂ := (h₁.strictMono_lower.range_inj_of_wellFoundedLT h₂.strictMono_lower).mp hrl
  have hm : m₁ = m₂ := (h₁.strictMono_upper.range_inj_of_wellFoundedLT h₂.strictMono_upper).mp hrm
  refine ⟨rfl, fun i₁ i₂ hij ↦ ?_⟩
  rcases Fin.ext hij with rfl; exact ⟨congrFun hl i₁, congrFun hm i₁⟩

private def shiftRuns (L : List (ℕ × ℕ)) : List (ℕ × ℕ) := L.map fun p ↦ (p.1 + 1, p.2 + 1)

private def binRunList : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n + 1 =>
    let q := (n + 1) / 2
    if (n + 1) % 2 = 0 then shiftRuns (binRunList q)
    else match binRunList q with
      | [] => [(0, 0)]
      | (0, m₀) :: rest => (0, m₀ + 1) :: shiftRuns rest
      | (l₀ + 1, m₀) :: rest => (0, 0) :: (l₀ + 2, m₀ + 1) :: shiftRuns rest

private def IsRunList (n : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  (∀ p ∈ L, p.1 ≤ p.2) ∧ L.Pairwise (fun p q ↦ p.2 + 2 ≤ q.1) ∧
    n = (L.map fun p ↦ ∑ k ∈ Finset.Icc p.1 p.2, 2 ^ k).sum

private lemma sum_Icc_succ_two_pow (a b : ℕ) :
    (∑ k ∈ Finset.Icc (a + 1) (b + 1), 2 ^ k) = 2 * ∑ k ∈ Finset.Icc a b, 2 ^ k := by
  have himg : Finset.Icc (a + 1) (b + 1) =
      (Finset.Icc a b).map ⟨(· + 1), add_left_injective 1⟩ := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk]
    exact ⟨fun hk ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨j, hj, hjk⟩ ↦ by omega⟩
  rw [himg, Finset.sum_map, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Function.Embedding.coeFn_mk, pow_succ']

private lemma sum_shiftRuns (L : List (ℕ × ℕ)) :
    ((shiftRuns L).map fun p ↦ ∑ k ∈ Finset.Icc p.1 p.2, 2 ^ k).sum =
      2 * (L.map fun p ↦ ∑ k ∈ Finset.Icc p.1 p.2, 2 ^ k).sum := by
  induction L with
  | nil => simp [shiftRuns]
  | cons p rest ih =>
    simp only [shiftRuns, List.map_cons, List.sum_cons, sum_Icc_succ_two_pow]
    rw [← shiftRuns]; omega

private lemma isRunList_shiftRuns {q : ℕ} {L : List (ℕ × ℕ)} (h : IsRunList q L) :
    IsRunList (2 * q) (shiftRuns L) := by
  refine ⟨fun p hp ↦ ?_, ?_, by rw [sum_shiftRuns, ← h.2.2]⟩
  · rw [shiftRuns, List.mem_map] at hp; obtain ⟨p', hp', rfl⟩ := hp; have := h.1 p' hp'; omega
  · rw [shiftRuns, List.pairwise_map]; exact h.2.1.imp fun {a b} hab ↦ by omega

private lemma isRunList_binRunList : ∀ n : ℕ, IsRunList n (binRunList n)
  | 0 => by simp [IsRunList, binRunList]
  | n + 1 => by
    have hq_lt : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) one_lt_two
    have ih := isRunList_binRunList ((n + 1) / 2)
    have hshift := isRunList_shiftRuns ih
    rw [binRunList]
    split_ifs with heven
    · rwa [show 2 * ((n + 1) / 2) = n + 1 by omega] at hshift
    · change IsRunList (n + 1) (match binRunList ((n + 1) / 2) with
        | [] => [(0, 0)]
        | (0, m₀) :: rest => (0, m₀ + 1) :: shiftRuns rest
        | (l₀ + 1, m₀) :: rest => (0, 0) :: (l₀ + 2, m₀ + 1) :: shiftRuns rest)
      rcases hL : binRunList ((n + 1) / 2) with _ | ⟨⟨_ | l₀, m₀⟩, rest⟩
      · rw [hL] at ih
        have hq0 : (n + 1) / 2 = 0 := by simpa using ih.2.2
        rw [show n + 1 = 1 by omega]; simp [IsRunList]
      · rw [hL] at hshift
        simp only [shiftRuns, List.map_cons] at hshift
        rw [← shiftRuns] at hshift
        have hpw := List.pairwise_cons.mp hshift.2.1
        refine ⟨fun p hp ↦ ?_, List.pairwise_cons.mpr ⟨hpw.1, hpw.2⟩, ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hp'
          · exact Nat.zero_le _
          · exact hshift.1 p (List.mem_cons_of_mem _ hp')
        · simp only [List.map_cons, List.sum_cons]
          have hsum := hshift.2.2; simp only [List.map_cons, List.sum_cons, zero_add] at hsum
          have hIcc : Finset.Icc 0 (m₀ + 1) = insert 0 (Finset.Icc 1 (m₀ + 1)) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), pow_zero]; omega
      · rw [hL] at hshift
        simp only [shiftRuns, List.map_cons] at hshift
        rw [← shiftRuns] at hshift
        have hpw := List.pairwise_cons.mp hshift.2.1
        refine ⟨fun p hp ↦ ?_, List.pairwise_cons.mpr ⟨fun p hp ↦ ?_, hshift.2.1⟩, ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hp'
          · exact le_rfl
          · exact hshift.1 p hp'
        · rcases List.mem_cons.mp hp with rfl | hp'
          · omega
          · have := hpw.1 p hp'; omega
        · simp only [List.map_cons, List.sum_cons, Finset.Icc_self, Finset.sum_singleton, pow_zero]
          have hsum := hshift.2.2
          simp only [List.map_cons, List.sum_cons] at hsum
          rw [show l₀ + 1 + 1 = l₀ + 2 from rfl] at hsum; omega

/-- Canonical number of separated binary runs of $n \in \mathbb{N}$ ($0$ for $n = 0$). -/
def binRunCount (n : ℕ) : ℕ := (binRunList n).length

/-- Lower bit indices $l_i$ of the canonical binary run decomposition of $n$. -/
def binRunLower (n : ℕ) (i : Fin (binRunCount n)) : ℕ :=
  ((binRunList n)[i.val]'(by simpa [binRunCount] using i.isLt)).1

/-- Upper bit indices $m_i$ of the canonical binary run decomposition of $n$. -/
def binRunUpper (n : ℕ) (i : Fin (binRunCount n)) : ℕ :=
  ((binRunList n)[i.val]'(by simpa [binRunCount] using i.isLt)).2

/-- Every natural number $n \in \mathbb{N}$ admits the canonical separated binary run decomposition
`(binRunCount n, binRunLower n, binRunUpper n)`. -/
theorem isBinRunDecomp_canonical (n : ℕ) :
    IsBinRunDecomp n (binRunCount n) (binRunLower n) (binRunUpper n) := by
  have h := isRunList_binRunList n
  refine ⟨fun i ↦ h.1 _ (List.getElem_mem (by simpa [binRunCount] using i.isLt)), fun i j hij ↦
    List.pairwise_iff_getElem.mp h.2.1 i.val j.val
      (by simpa [binRunCount] using i.isLt) (by simpa [binRunCount] using j.isLt) hij, ?_⟩
  let f : Fin (binRunCount n) → ℕ :=
    fun i ↦ ∑ k ∈ Finset.Icc (binRunLower n i) (binRunUpper n i), 2 ^ k
  have hmap : ((binRunList n).map fun p ↦ ∑ k ∈ Finset.Icc p.1 p.2, 2 ^ k) = List.ofFn f := by
    refine List.ext_getElem ?_ fun i hi1 hi2 ↦ by simp [f, binRunLower, binRunUpper]
    rw [List.length_map, List.length_ofFn]; rfl
  calc n = ((binRunList n).map fun p ↦ ∑ k ∈ Finset.Icc p.1 p.2, 2 ^ k).sum := h.2.2
    _ = (List.ofFn f).sum := by rw [hmap]
    _ = ∑ i : Fin (binRunCount n), f i := List.sum_ofFn

/-- Exact identity $V(n) = 2 \cdot \mathrm{binRunCount}(n)$ for every $n \in \mathbb{N}$. -/
theorem natBinVariation_eq_two_mul_binRunCount (n : ℕ) :
    natBinVariation n = 2 * binRunCount n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · simp [binRunCount, binRunList]
    · let q := (n + 1) / 2
      have ihq := ih q (Nat.div_lt_self (Nat.succ_pos n) one_lt_two)
      by_cases heven : (n + 1) % 2 = 0
      · have hlen : binRunCount (n + 1) = binRunCount q := by
          simp [binRunCount, binRunList, heven, shiftRuns, q]
        rw [hlen, show n + 1 = 2 * q by omega, natBinVariation_two_mul, ihq]
      · have h2q1 : n + 1 = 2 * q + 1 := by omega
        have hlen : binRunCount (n + 1) = binRunCount q + (1 - q % 2) := by
          rw [binRunCount, binRunList]; simp only [heven, ↓reduceIte]
          change (match binRunList q with
            | [] => [(0, 0)]
            | (0, m₀) :: rest => (0, m₀ + 1) :: shiftRuns rest
            | (l₀ + 1, m₀) :: rest =>
              (0, 0) :: (l₀ + 2, m₀ + 1) :: shiftRuns rest).length = _
          rcases hL : binRunList q with _ | ⟨⟨_ | l₀, m₀⟩, rest⟩
          · have hrun := isRunList_binRunList q; rw [hL] at hrun
            have hq0 : q = 0 := by simpa using hrun.2.2
            simp [binRunCount, binRunList, hq0]
          · have hd0 : natBinDigit q 0 = 1 :=
              ((isBinRunDecomp_canonical q).natBinDigit_eq_one_iff 0).mpr
                ⟨⟨0, by simp [binRunCount, hL]⟩, by simp [binRunLower, hL], Nat.zero_le _⟩
            rw [natBinDigit_zero_right] at hd0
            simp [binRunCount, hL, shiftRuns, hd0]
          · have hd0 : natBinDigit q 0 ≠ 1 := by
              intro hd1
              obtain ⟨i, hi0, _⟩ := ((isBinRunDecomp_canonical q).natBinDigit_eq_one_iff 0).mp hd1
              rcases Nat.eq_zero_or_pos (i : ℕ) with hi_z | hpos
              · simp [binRunLower, hi_z, hL] at hi0
              · have := (isBinRunDecomp_canonical q).2.1 ⟨0, lt_trans hpos i.isLt⟩ i hpos
                omega
            rw [natBinDigit_zero_right] at hd0
            simp [binRunCount, hL, shiftRuns, show q % 2 = 0 by omega]
        rw [hlen, h2q1, natBinVariation_two_mul_add_one, ihq]; omega

/-- For any separated binary run decomposition $(s, l, m)$ of $n$, $V(n) = 2 s$. -/
theorem IsBinRunDecomp.natBinVariation_eq_two_mul {n s : ℕ} {l m : Fin s → ℕ}
    (h : IsBinRunDecomp n s l m) : natBinVariation n = 2 * s := by
  rw [natBinVariation_eq_two_mul_binRunCount, (h.unique (isBinRunDecomp_canonical n)).1]

/-- For any separated binary run decomposition $(s, l, m)$ of $n$, $s \le V(n)$. -/
theorem IsBinRunDecomp.le_natBinVariation {n s : ℕ} {l m : Fin s → ℕ}
    (h : IsBinRunDecomp n s l m) : s ≤ natBinVariation n := by
  have := h.natBinVariation_eq_two_mul; omega

/-- For any separated binary run decomposition $(s, l, m)$ of $n$, $V(n) \le 2 s + 1$. -/
theorem IsBinRunDecomp.natBinVariation_le {n s : ℕ} {l m : Fin s → ℕ}
    (h : IsBinRunDecomp n s l m) : natBinVariation n ≤ 2 * s + 1 := by
  have := h.natBinVariation_eq_two_mul; omega

/-- Every power of two has binary variation $2$: $V(2^k) = 2$. -/
theorem natBinVariation_two_pow (k : ℕ) : natBinVariation (2 ^ k) = 2 := by
  have hrun : IsBinRunDecomp (2 ^ k) 1 (fun _ ↦ k) (fun _ ↦ k) :=
    ⟨fun _ ↦ le_rfl, fun i j hij ↦ absurd hij (by omega), by simp⟩
  simpa using hrun.natBinVariation_eq_two_mul

private lemma sum_range_two_mul {f : ℕ → ℕ} (N : ℕ) :
    ∑ n ∈ Finset.range (2 * N), f n = ∑ q ∈ Finset.range N, (f (2 * q) + f (2 * q + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, add_assoc]

/-- Exact dyadic block sum of Fine's binary variation ($m \ge 1$):
$\sum_{k=1}^{2^m - 1} V(k) = (m + 1) 2^{m - 1}$. -/
theorem sum_Ico_natBinVariation_two_pow {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Ico 1 (2 ^ m), natBinVariation k = (m + 1) * 2 ^ (m - 1) := by
  have hIco : ∑ k ∈ Finset.Ico 1 (2 ^ m), natBinVariation k =
      ∑ k ∈ Finset.range (2 ^ m), natBinVariation k := by
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 two_pos
    have hunion : Finset.range (2 ^ m) = insert 0 (Finset.Ico 1 (2 ^ m)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hunion, Finset.sum_insert (by simp), natBinVariation_zero, zero_add]
  rw [hIco]; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm; clear hm hIco
  induction d with
  | zero =>
    have h1 : natBinVariation 1 = 2 := natBinVariation_two_pow 0
    simp [Finset.sum_range_succ, h1]
  | succ d ih =>
    rw [pow_succ' 2 (d + 1), sum_range_two_mul]
    have hstep : (∑ q ∈ Finset.range (2 ^ (d + 1)),
        (natBinVariation (2 * q) + natBinVariation (2 * q + 1))) =
        2 * (∑ q ∈ Finset.range (2 ^ (d + 1)), natBinVariation q) +
          ∑ q ∈ Finset.range (2 ^ (d + 1)), 2 * (1 - q % 2) := by
      have hcongr : (∑ q ∈ Finset.range (2 ^ (d + 1)),
          (natBinVariation (2 * q) + natBinVariation (2 * q + 1))) =
          ∑ q ∈ Finset.range (2 ^ (d + 1)),
            (2 * natBinVariation q + 2 * (1 - q % 2)) :=
        Finset.sum_congr rfl fun q _ ↦ by
          rw [natBinVariation_two_mul, natBinVariation_two_mul_add_one]; omega
      rw [hcongr, Finset.sum_add_distrib, Finset.mul_sum]
    have hev : ∑ q ∈ Finset.range (2 ^ (d + 1)), 2 * (1 - q % 2) = 2 ^ (d + 1) := by
      rw [pow_succ' 2 d, sum_range_two_mul]
      have hp : ∀ k : ℕ, 2 * (1 - (2 * k) % 2) + 2 * (1 - (2 * k + 1) % 2) = 2 := fun _ ↦ by omega
      simp_rw [hp, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
    rw [hstep, ih, hev]; simp only [Nat.add_sub_cancel]; rw [pow_succ' 2 d]; ring

private lemma binDiffTerm_mul_two_pow_add (k m x : ℕ) (hx : x < 2 ^ k) :
    binDiffTerm (m * 2 ^ k + x) k =
      Int.natAbs ((((m / 2) % 2 : ℕ) : ℤ) - ((m % 2 : ℕ) : ℤ)) := by
  have hp : 0 < 2 ^ k := pow_pos two_pos k
  have hd0 : natBinDigit (m * 2 ^ k + x) k = m % 2 := by
    rw [natBinDigit_def, add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hx, zero_add]
  have hd1 : natBinDigit (m * 2 ^ k + x) (k + 1) = (m / 2) % 2 := by
    rw [natBinDigit_def, pow_succ, ← Nat.div_div_eq_div_mul, add_comm,
      Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hx, zero_add]
  rw [binDiffTerm, hd0, hd1]

private lemma sum_range_binDiffTerm_mul_period (k Q : ℕ) :
    ∑ n ∈ Finset.range (Q * 2 ^ (k + 2)), binDiffTerm n k = Q * 2 ^ (k + 1) := by
  have hmul : ∀ m : ℕ, ∑ n ∈ Finset.range (m * 2 ^ k), binDiffTerm n k =
      (∑ j ∈ Finset.range m,
        Int.natAbs ((((j / 2) % 2 : ℕ) : ℤ) - ((j % 2 : ℕ) : ℤ))) * 2 ^ k := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, add_mul]; congr 1
      rw [Finset.sum_congr rfl fun x hx ↦
        binDiffTerm_mul_two_pow_add k m x (Finset.mem_range.mp hx),
        Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  have h4 : ∑ j ∈ Finset.range (4 * Q),
      Int.natAbs ((((j / 2) % 2 : ℕ) : ℤ) - ((j % 2 : ℕ) : ℤ)) = 2 * Q := by
    induction Q with
    | zero => simp
    | succ Q ih =>
      rw [show 4 * (Q + 1) = 4 * Q + 1 + 1 + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      omega
  rw [show Q * 2 ^ (k + 2) = (4 * Q) * 2 ^ k by rw [pow_add]; ring, hmul, h4, pow_succ']; ring

private lemma sum_range_binDiffTerm_bounds (N k : ℕ) :
    (N / 2 ^ (k + 2)) * 2 ^ (k + 1) ≤ ∑ n ∈ Finset.range N, binDiffTerm n k ∧
      ∑ n ∈ Finset.range N, binDiffTerm n k ≤ (N / 2 ^ (k + 2) + 1) * 2 ^ (k + 1) := by
  have hlo_le : (N / 2 ^ (k + 2)) * 2 ^ (k + 2) ≤ N := Nat.div_mul_le_self N (2 ^ (k + 2))
  have hhi_le : N ≤ (N / 2 ^ (k + 2) + 1) * 2 ^ (k + 2) := by
    have hdiv := Nat.div_add_mod N (2 ^ (k + 2))
    have hmod := Nat.mod_lt N (pow_pos two_pos (k + 2))
    have hmul : (N / 2 ^ (k + 2) + 1) * 2 ^ (k + 2) =
        2 ^ (k + 2) * (N / 2 ^ (k + 2)) + 2 ^ (k + 2) := by ring
    omega
  exact ⟨sum_range_binDiffTerm_mul_period k (N / 2 ^ (k + 2)) ▸
      Finset.sum_le_sum_of_subset (Finset.range_mono hlo_le),
    sum_range_binDiffTerm_mul_period k (N / 2 ^ (k + 2) + 1) ▸
      Finset.sum_le_sum_of_subset (Finset.range_mono hhi_le)⟩

private lemma sum_range_natBinVariation_real_bounds {N : ℕ} (hN : 1 ≤ N) :
    ((N : ℝ) * Real.log N) / (2 * Real.log 2) - 4 * (N : ℝ) ≤
        ∑ n ∈ Finset.range N, (natBinVariation n : ℝ) ∧
      ∑ n ∈ Finset.range N, (natBinVariation n : ℝ) ≤
        ((N : ℝ) * Real.log N) / (2 * Real.log 2) + 6 * (N : ℝ) := by
  let M := natHighBit N + 1
  have hNM : N < 2 ^ M := lt_two_pow_natHighBit_succ N
  have h2M : 2 ^ (M - 1) ≤ N := two_pow_natHighBit_le hN
  have hsum_eq : (∑ n ∈ Finset.range N, natBinVariation n) =
      (∑ n ∈ Finset.range N, natBinDigit n 0) +
        ∑ k ∈ Finset.range M, ∑ n ∈ Finset.range N, binDiffTerm n k := by
    rw [Finset.sum_congr rfl fun n hn ↦
      natBinVariation_eq_sum_range (lt_trans (Finset.mem_range.mp hn) hNM),
      Finset.sum_add_distrib, Finset.sum_comm]
  have hd0_le : (∑ n ∈ Finset.range N, (natBinDigit n 0 : ℝ)) ≤ N := by
    exact_mod_cast (Finset.sum_le_sum fun n _ ↦
      Nat.le_of_lt_succ (natBinDigit_lt_two n 0)).trans (by simp)
  have hgeom : (∑ k ∈ Finset.range M, (2 : ℝ) ^ (k + 1)) ≤ 4 * (N : ℝ) := by
    have hg : ∑ k ∈ Finset.range M, 2 ^ (k + 1) = 2 * ∑ k ∈ Finset.range M, 2 ^ k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ pow_succ' 2 k
    have hp := sum_range_two_pow_add_one M
    have hM1 : 2 ^ M = 2 * 2 ^ (M - 1) := by dsimp only [M]; rw [Nat.add_sub_cancel, pow_succ']
    exact_mod_cast (show ∑ k ∈ Finset.range M, 2 ^ (k + 1) ≤ 4 * N by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hM_lo : Real.log N / Real.log 2 ≤ (M : ℝ) := by
    rw [div_le_iff₀ hlog2_pos, ← Real.log_pow 2 M]
    exact Real.log_le_log (Nat.cast_pos.mpr hN) (by exact_mod_cast hNM.le)
  have hM_hi : (M : ℝ) ≤ Real.log N / Real.log 2 + 1 := by
    rw [← sub_le_iff_le_add, le_div_iff₀ hlog2_pos]
    have hlog_pow : ((M - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log N := by
      rw [← Real.log_pow 2 (M - 1)]; exact Real.log_le_log (by positivity) (by exact_mod_cast h2M)
    rwa [show ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 by dsimp only [M]; push_cast; ring] at hlog_pow
  have hterm : ∀ k : ℕ,
      (N : ℝ) / 2 - (2 : ℝ) ^ (k + 1) ≤ ∑ n ∈ Finset.range N, (binDiffTerm n k : ℝ) ∧
        ∑ n ∈ Finset.range N, (binDiffTerm n k : ℝ) ≤ (N : ℝ) / 2 + (2 : ℝ) ^ (k + 1) := fun k ↦ by
    obtain ⟨hlo, hhi⟩ := sum_range_binDiffTerm_bounds N k
    have hdiv := Nat.div_add_mod N (2 ^ (k + 2))
    have hmod := Nat.mod_lt N (pow_pos two_pos (k + 2))
    have hmul : 2 ^ (k + 2) * (N / 2 ^ (k + 2)) = 2 * ((N / 2 ^ (k + 2)) * 2 ^ (k + 1)) := by
      rw [pow_succ' 2 (k + 1)]; ring
    have hr1 : (N : ℝ) ≤ 2 * (((N / 2 ^ (k + 2)) * 2 ^ (k + 1) : ℕ) : ℝ) + (2 : ℝ) ^ (k + 2) := by
      exact_mod_cast (show N ≤ 2 * ((N / 2 ^ (k + 2)) * 2 ^ (k + 1)) + 2 ^ (k + 2) by omega)
    have hr2 : 2 * (((N / 2 ^ (k + 2)) * 2 ^ (k + 1) : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (show 2 * ((N / 2 ^ (k + 2)) * 2 ^ (k + 1)) ≤ N by omega)
    have hr_lo : (((N / 2 ^ (k + 2)) * 2 ^ (k + 1) : ℕ) : ℝ) ≤
        ∑ n ∈ Finset.range N, (binDiffTerm n k : ℝ) := by exact_mod_cast hlo
    have hr_hi : ∑ n ∈ Finset.range N, (binDiffTerm n k : ℝ) ≤
        (((N / 2 ^ (k + 2) + 1) * 2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hhi
    have hexp : (((N / 2 ^ (k + 2) + 1) * 2 ^ (k + 1) : ℕ) : ℝ) =
        (((N / 2 ^ (k + 2)) * 2 ^ (k + 1) : ℕ) : ℝ) + (2 : ℝ) ^ (k + 1) := by push_cast; ring
    have hp2 : (2 : ℝ) ^ (k + 2) = 2 * (2 : ℝ) ^ (k + 1) := by rw [pow_succ']
    exact ⟨by linarith, by linarith⟩
  have hcast_sum : (∑ n ∈ Finset.range N, (natBinVariation n : ℝ)) =
      (∑ n ∈ Finset.range N, (natBinDigit n 0 : ℝ)) +
        ∑ k ∈ Finset.range M, ∑ n ∈ Finset.range N, (binDiffTerm n k : ℝ) := by
    exact_mod_cast hsum_eq
  rw [hcast_sum]; have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  constructor
  · have hd0_nn : 0 ≤ ∑ n ∈ Finset.range N, (natBinDigit n 0 : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hsum_lo : (M : ℝ) * ((N : ℝ) / 2) - ∑ k ∈ Finset.range M, (2 : ℝ) ^ (k + 1) ≤
        ∑ k ∈ Finset.range M, ∑ n ∈ Finset.range N, (binDiffTerm n k : ℝ) := by
      simpa [Finset.sum_sub_distrib, nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.range M) fun k _ ↦ (hterm k).1
    have hMN : ((N : ℝ) * Real.log N) / (2 * Real.log 2) ≤ (M : ℝ) * ((N : ℝ) / 2) := by
      calc ((N : ℝ) * Real.log N) / (2 * Real.log 2)
          = (Real.log N / Real.log 2) * ((N : ℝ) / 2) := by ring
        _ ≤ (M : ℝ) * ((N : ℝ) / 2) := mul_le_mul_of_nonneg_right hM_lo (by linarith)
    linarith
  · have hsum_hi : ∑ k ∈ Finset.range M, ∑ n ∈ Finset.range N, (binDiffTerm n k : ℝ) ≤
        (M : ℝ) * ((N : ℝ) / 2) + ∑ k ∈ Finset.range M, (2 : ℝ) ^ (k + 1) := by
      simpa [Finset.sum_add_distrib, nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.range M) fun k _ ↦ (hterm k).2
    have hMN : (M : ℝ) * ((N : ℝ) / 2) ≤
        ((N : ℝ) * Real.log N) / (2 * Real.log 2) + (N : ℝ) / 2 := by
      calc (M : ℝ) * ((N : ℝ) / 2)
          ≤ (Real.log N / Real.log 2 + 1) * ((N : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hM_hi (by linarith)
        _ = ((N : ℝ) * Real.log N) / (2 * Real.log 2) + (N : ℝ) / 2 := by ring
    linarith

/-- Fine's asymptotic formula for the cumulative binary variation:
$$\lim_{n \to \infty} \frac{1}{n \log n} \sum_{k=1}^n V(k) = \frac{1}{2 \log 2}.$$ -/
theorem tendsto_sum_natBinVariation_div_mul_log :
    Filter.Tendsto
      (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, (natBinVariation k : ℝ)) / ((n : ℝ) * Real.log n))
      Filter.atTop (nhds (1 / (2 * Real.log 2))) := by
  let lo : ℕ → ℝ := fun n ↦ 1 / (2 * Real.log 2) - 8 * (Real.log n)⁻¹
  let hi : ℕ → ℝ := fun n ↦
    1 / (2 * Real.log 2) + (1 / (2 * Real.log 2)) * ((n : ℝ)⁻¹) + 13 * (Real.log n)⁻¹
  have hinv_log : Filter.Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hinv_n : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlo_lim : Filter.Tendsto lo Filter.atTop (nhds (1 / (2 * Real.log 2))) := by
    simpa [lo] using tendsto_const_nhds.sub (hinv_log.const_mul 8)
  have hhi_lim : Filter.Tendsto hi Filter.atTop (nhds (1 / (2 * Real.log 2))) := by
    simpa [hi] using ((tendsto_const_nhds (x := 1 / (2 * Real.log 2))).add
      (hinv_n.const_mul (1 / (2 * Real.log 2)))).add (hinv_log.const_mul 13)
  have hIcc_eq : ∀ n : ℕ, (∑ k ∈ Finset.Icc 1 n, (natBinVariation k : ℝ)) =
      ∑ k ∈ Finset.range (n + 1), (natBinVariation k : ℝ) := fun n ↦ by
    have hunion : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hunion, Finset.sum_insert (by simp), natBinVariation_zero, Nat.cast_zero, zero_add]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    rw [hIcc_eq n, le_div_iff₀ (mul_pos hn_pos hlog_pos)]
    have hb := (sum_range_natBinVariation_real_bounds (N := n + 1) (by omega)).1
    have hmain : ((n : ℝ) * Real.log n) / (2 * Real.log 2) ≤
        (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) / (2 * Real.log 2) :=
      div_le_div_of_nonneg_right
        (mul_le_mul (by exact_mod_cast Nat.le_succ n)
          (Real.log_le_log hn_pos (by exact_mod_cast Nat.le_succ n)) hlog_pos.le (by positivity))
        (by positivity)
    have herr : 4 * ((n + 1 : ℕ) : ℝ) ≤ 8 * (n : ℝ) := by
      push_cast; have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      linarith
    have hlhs : lo n * ((n : ℝ) * Real.log n) =
        ((n : ℝ) * Real.log n) / (2 * Real.log 2) - 8 * (n : ℝ) := by
      dsimp only [lo]; field_simp [hlog_pos.ne']
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [hIcc_eq n, div_le_iff₀ (mul_pos hn_pos hlog_pos)]
    have hb := (sum_range_natBinVariation_real_bounds (N := n + 1) (by omega)).2
    have hlog_le : Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) + Real.log 2 := by
      rw [← Real.log_mul hn_pos.ne' two_ne_zero]
      refine Real.log_le_log (by positivity) ?_
      push_cast; have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      linarith
    have hdiv := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog_le (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)))
      (by positivity : (0 : ℝ) ≤ 2 * Real.log 2)
    have hsplit : (((n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ) + Real.log 2)) / (2 * Real.log 2) =
        ((n : ℝ) * Real.log n) / (2 * Real.log 2) +
          Real.log n / (2 * Real.log 2) + ((n + 1 : ℕ) : ℝ) / 2 := by
      push_cast; field_simp [hlog2_pos.ne']
    have herr : ((n + 1 : ℕ) : ℝ) / 2 + 6 * ((n + 1 : ℕ) : ℝ) ≤ 13 * (n : ℝ) := by
      push_cast; have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      linarith
    have hrhs : hi n * ((n : ℝ) * Real.log n) =
        ((n : ℝ) * Real.log n) / (2 * Real.log 2) +
          Real.log n / (2 * Real.log 2) + 13 * (n : ℝ) := by
      dsimp only [hi]; field_simp [hn_pos.ne', hlog_pos.ne']
    linarith

end MeasureTheory
