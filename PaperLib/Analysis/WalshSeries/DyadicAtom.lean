module

public import PaperLib.Analysis.WalshSeries.Martingale

/-!
# Simple Dyadic Atoms and Dyadic $p$-Atom Benchmark Estimates

Simple dyadic $p$-atoms on the Cantor dyadic group $G = (\mathbb{Z}/2\mathbb{Z})^{\mathbb{N}}$:

1. **Predicates & basic properties (`IsZeroMeanDyadicAtom`, `IsSimpleDyadicAtom`)**: zero-mean
   atoms supported in dyadic cylinders $I_m(x_0)$ with bound
   $\|a\|_\infty \le \mu(I_m(x_0))^{-1/p} = 2^{m/p}$, translation invariance, low-frequency
   vanishing of Walsh–Fourier coefficients, partial sums, and Fejér means, maximal-function
   domination, and unit $H_p(G)$ norm bound.
2. **Dirichlet-difference benchmark atoms (`dyadicDirichletAtom`)**: explicit atoms
   $a_{p, m}(x) = 2^{m(1 / p - 1)} (D_{2^{m + 1}}(x) - D_{2^m}(x))$ achieving exact unit Hardy
   quasinorm $\| \mathrm{regular}(a_{p, m}) \|_{H_p} = 1$.

## Main declarations

* `MeasureTheory.IsZeroMeanDyadicAtom`, `MeasureTheory.IsSimpleDyadicAtom`,
  `MeasureTheory.isZeroMeanDyadicAtom_iff_measureReal`,
  `MeasureTheory.IsZeroMeanDyadicAtom.dyadicMaximalFun_le`,
  `MeasureTheory.IsSimpleDyadicAtom.hardyENNorm_regular_le`,
  `MeasureTheory.dyadicDirichletAtom`,
  `MeasureTheory.isZeroMeanDyadicAtom_dyadicDirichletAtom`,
  `MeasureTheory.hardyENNorm_regular_dyadicDirichletAtom`.

## References

* George Tephnadze, *Strong convergence theorems of Walsh-Fej\'er means*, arXiv:1410.7636 (2014)
  (source licensed under CC-PDDC).
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace MeasureTheory

/-- Predicate stating that $a : G \to \mathbb{R}$ is a zero-mean dyadic $p$-atom supported in the
order-$m$ dyadic cylinder $I_m(x_0)$: $a$ is Borel measurable, $\mathrm{supp}(a) \subseteq
I_m(x_0)$, $\int_{I_m(x_0)} a \, d\mu = 0$, and $|a(x)| \le 2^{m / p}$ for all $x \in G$. -/
def IsZeroMeanDyadicAtom (p : ℝ) (m : ℕ) (x₀ : CantorGroup) (a : CantorGroup → ℝ) : Prop :=
  Measurable a ∧ Function.support a ⊆ dyadicCylinder m x₀ ∧
    (∫ x in dyadicCylinder m x₀, a x ∂cantorMeasure = 0) ∧
    ∀ x, |a x| ≤ (2 : ℝ) ^ ((m : ℝ) / p)

/-- Definitional characterization of `IsZeroMeanDyadicAtom`. -/
theorem isZeroMeanDyadicAtom_def (p : ℝ) (m : ℕ) (x₀ : CantorGroup) (a : CantorGroup → ℝ) :
    IsZeroMeanDyadicAtom p m x₀ a ↔
      Measurable a ∧ Function.support a ⊆ dyadicCylinder m x₀ ∧
        (∫ x in dyadicCylinder m x₀, a x ∂cantorMeasure = 0) ∧
        ∀ x, |a x| ≤ (2 : ℝ) ^ ((m : ℝ) / p) := by rfl

/-- Cylinder-measure scaling identity $\mu(I_m(x_0))^{-1 / p} = 2^{m / p}$ for all $p \in
\mathbb{R}$, $m \in \mathbb{N}$, and $x_0 \in G$. -/
theorem cantorMeasure_real_dyadicCylinder_rpow_neg_one_div (p : ℝ) (m : ℕ) (x₀ : CantorGroup) :
    (cantorMeasure.real (dyadicCylinder m x₀)) ^ (-1 / p) = (2 : ℝ) ^ ((m : ℝ) / p) := by
  have hpow : (2⁻¹ : ℝ) ^ m = (2 : ℝ) ^ (-(m : ℝ)) := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity)]
  rw [cantorMeasure_real_dyadicCylinder, hpow, ← Real.rpow_mul (by positivity)]
  exact congrArg ((2 : ℝ) ^ ·) (by ring)

/-- Characterization of `IsZeroMeanDyadicAtom` with upper bound written as
$\mu(I_m(x_0))^{-1 / p}$. -/
theorem isZeroMeanDyadicAtom_iff_measureReal (p : ℝ) (m : ℕ) (x₀ : CantorGroup)
    (a : CantorGroup → ℝ) :
    IsZeroMeanDyadicAtom p m x₀ a ↔
      Measurable a ∧ Function.support a ⊆ dyadicCylinder m x₀ ∧
        (∫ x in dyadicCylinder m x₀, a x ∂cantorMeasure = 0) ∧
        ∀ x, |a x| ≤ (cantorMeasure.real (dyadicCylinder m x₀)) ^ (-1 / p) := by
  rw [isZeroMeanDyadicAtom_def, cantorMeasure_real_dyadicCylinder_rpow_neg_one_div]

/-- Predicate stating that $a : G \to \mathbb{R}$ is a simple dyadic $p$-atom on `CantorGroup`:
either $a \equiv 1$ (the constant unit atom) or $a$ is a zero-mean dyadic $p$-atom on some dyadic
cylinder $I_m(x_0)$. -/
def IsSimpleDyadicAtom (p : ℝ) (a : CantorGroup → ℝ) : Prop :=
  (∀ x, a x = 1) ∨ ∃ (m : ℕ) (x₀ : CantorGroup), IsZeroMeanDyadicAtom p m x₀ a

/-- Definitional characterization of `IsSimpleDyadicAtom`. -/
theorem isSimpleDyadicAtom_def (p : ℝ) (a : CantorGroup → ℝ) :
    IsSimpleDyadicAtom p a ↔
      (∀ x, a x = 1) ∨ ∃ (m : ℕ) (x₀ : CantorGroup), IsZeroMeanDyadicAtom p m x₀ a := by rfl

/-- The constant unit function `fun _ ↦ 1` is a simple dyadic $p$-atom for every $p \in
\mathbb{R}$. -/
@[simp] theorem isSimpleDyadicAtom_const_one (p : ℝ) :
    IsSimpleDyadicAtom p (fun _ ↦ (1 : ℝ)) :=
  Or.inl fun _ ↦ rfl

namespace IsZeroMeanDyadicAtom

/-- Every zero-mean dyadic $p$-atom is a simple dyadic $p$-atom. -/
theorem isSimpleDyadicAtom {p : ℝ} {m : ℕ} {x₀ : CantorGroup} {a : CantorGroup → ℝ}
    (ha : IsZeroMeanDyadicAtom p m x₀ a) : IsSimpleDyadicAtom p a :=
  Or.inr ⟨m, x₀, ha⟩

/-- Borel measurability of a zero-mean dyadic $p$-atom. -/
theorem measurable {p : ℝ} {m : ℕ} {x₀ : CantorGroup} {a : CantorGroup → ℝ}
    (ha : IsZeroMeanDyadicAtom p m x₀ a) : Measurable a := ha.1

/-- Support inclusion $\mathrm{supp}(a) \subseteq I_m(x_0)$ for a zero-mean dyadic $p$-atom. -/
theorem support_subset {p : ℝ} {m : ℕ} {x₀ : CantorGroup} {a : CantorGroup → ℝ}
    (ha : IsZeroMeanDyadicAtom p m x₀ a) : Function.support a ⊆ dyadicCylinder m x₀ := ha.2.1

/-- A zero-mean dyadic $p$-atom supported in $I_m(x_0)$ vanishes outside $I_m(x_0)$. -/
theorem apply_eq_zero_of_notMem {p : ℝ} {m : ℕ} {x₀ x : CantorGroup} {a : CantorGroup → ℝ}
    (ha : IsZeroMeanDyadicAtom p m x₀ a) (hx : x ∉ dyadicCylinder m x₀) : a x = 0 :=
  Function.notMem_support.mp fun hmem ↦ hx (ha.support_subset hmem)

/-- Restricting a zero-mean dyadic $p$-atom to $I_m(x_0)$ leaves it unchanged. -/
theorem indicator_eq_self {p : ℝ} {m : ℕ} {x₀ : CantorGroup} {a : CantorGroup → ℝ}
    (ha : IsZeroMeanDyadicAtom p m x₀ a) : (dyadicCylinder m x₀).indicator a = a :=
  Set.indicator_eq_self.mpr ha.support_subset

/-- Zero-mean property $\int_{I_m(x_0)} a \, d\mu = 0$ on the supporting cylinder. -/
theorem setIntegral_eq_zero {p : ℝ} {m : ℕ} {x₀ : CantorGroup} {a : CantorGroup → ℝ}
    (ha : IsZeroMeanDyadicAtom p m x₀ a) :
    ∫ x in dyadicCylinder m x₀, a x ∂cantorMeasure = 0 := ha.2.2.1

/-- Pointwise uniform bound $|a(x)| \le 2^{m / p}$ for a zero-mean dyadic $p$-atom. -/
theorem abs_le {p : ℝ} {m : ℕ} {x₀ : CantorGroup} {a : CantorGroup → ℝ}
    (ha : IsZeroMeanDyadicAtom p m x₀ a) (x : CantorGroup) :
    |a x| ≤ (2 : ℝ) ^ ((m : ℝ) / p) := ha.2.2.2 x

/-- Every zero-mean dyadic $p$-atom belongs to $L^q(G, \mu)$ for all $q \in [0, \infty]$. -/
theorem memLp {p : ℝ} {m : ℕ} {x₀ : CantorGroup} {a : CantorGroup → ℝ}
    (ha : IsZeroMeanDyadicAtom p m x₀ a) (q : ℝ≥0∞) : MemLp a q cantorMeasure :=
  MemLp.of_bound ha.measurable.aestronglyMeasurable ((2 : ℝ) ^ ((m : ℝ) / p))
    (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using ha.abs_le x)

/-- Every zero-mean dyadic $p$-atom is Bochner integrable under `cantorMeasure`. -/
theorem integrable {p : ℝ} {m : ℕ} {x₀ : CantorGroup} {a : CantorGroup → ℝ}
    (ha : IsZeroMeanDyadicAtom p m x₀ a) : Integrable a cantorMeasure :=
  memLp_one_iff_integrable.mp (ha.memLp 1)

/-- Every zero-mean dyadic $p$-atom has full-group integral $\int_G a \, d\mu = 0$. -/
theorem integral_eq_zero {p : ℝ} {m : ℕ} {x₀ : CantorGroup} {a : CantorGroup → ℝ}
    (ha : IsZeroMeanDyadicAtom p m x₀ a) : ∫ x, a x ∂cantorMeasure = 0 := by
  rw [← ha.indicator_eq_self, integral_indicator (measurableSet_dyadicCylinder m x₀),
    ha.setIntegral_eq_zero]

/-- Left translation $x \mapsto a(z + x)$ maps a zero-mean dyadic $p$-atom on $I_m(x_0)$ to one on
$I_m(z + x_0)$. -/
theorem comp_add_left {p : ℝ} {m : ℕ} {x₀ : CantorGroup} {a : CantorGroup → ℝ}
    (z : CantorGroup) (ha : IsZeroMeanDyadicAtom p m x₀ a) :
    IsZeroMeanDyadicAtom p m (z + x₀) (fun x ↦ a (z + x)) := by
  refine ⟨ha.measurable.comp (measurePreserving_add_left_cantorMeasure z).measurable,
    fun x hx ↦ ?_, ?_, fun x ↦ ha.abs_le (z + x)⟩
  · have hzx := ha.support_subset (Function.mem_support.mpr (Function.mem_support.mp hx))
    rwa [← Set.mem_preimage, preimage_add_left_dyadicCylinder] at hzx
  · rw [← integral_indicator (measurableSet_dyadicCylinder m (z + x₀))]
    have hind : (dyadicCylinder m (z + x₀)).indicator (fun x ↦ a (z + x)) =
        fun x ↦ (dyadicCylinder m x₀).indicator a (z + x) := by
      ext x
      have hmem : z + x ∈ dyadicCylinder m x₀ ↔ x ∈ dyadicCylinder m (z + x₀) := by
        rw [← Set.mem_preimage, preimage_add_left_dyadicCylinder]
      by_cases hx : x ∈ dyadicCylinder m (z + x₀)
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mpr hx)]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem.mp hx)]
    rw [hind, integral_add_left_cantorMeasure z,
      integral_indicator (measurableSet_dyadicCylinder m x₀), ha.setIntegral_eq_zero]

/-- Right translation $x \mapsto a(x + z)$ maps a zero-mean dyadic $p$-atom on $I_m(x_0)$ to one on
$I_m(x_0 + z)$. -/
theorem comp_add_right {p : ℝ} {m : ℕ} {x₀ : CantorGroup} {a : CantorGroup → ℝ}
    (z : CantorGroup) (ha : IsZeroMeanDyadicAtom p m x₀ a) :
    IsZeroMeanDyadicAtom p m (x₀ + z) (fun x ↦ a (x + z)) := by
  rw [add_comm x₀ z]; simpa only [add_comm z] using ha.comp_add_left z

/-- Translating a zero-mean dyadic $p$-atom on $I_m(x_0)$ by $x_0$ centers it on $I_m = I_m(0)$. -/
theorem comp_add_self {p : ℝ} {m : ℕ} {x₀ : CantorGroup} {a : CantorGroup → ℝ}
    (ha : IsZeroMeanDyadicAtom p m x₀ a) :
    IsZeroMeanDyadicAtom p m 0 (fun x ↦ a (x₀ + x)) := by
  simpa using ha.comp_add_left x₀

end IsZeroMeanDyadicAtom

/-- Equivalence between `IsZeroMeanDyadicAtom p m x₀ a` and origin-centered
`IsZeroMeanDyadicAtom p m 0 (fun x ↦ a (x₀ + x))`. -/
theorem isZeroMeanDyadicAtom_zero_comp_add_iff (p : ℝ) (m : ℕ) (x₀ : CantorGroup)
    (a : CantorGroup → ℝ) :
    IsZeroMeanDyadicAtom p m 0 (fun x ↦ a (x₀ + x)) ↔ IsZeroMeanDyadicAtom p m x₀ a :=
  ⟨fun h ↦ by simpa [← add_assoc, CantorGroup.add_self_eq_zero] using h.comp_add_left x₀,
    fun h ↦ h.comp_add_self⟩

namespace IsSimpleDyadicAtom

/-- Borel measurability of every simple dyadic $p$-atom. -/
theorem measurable {p : ℝ} {a : CantorGroup → ℝ} (ha : IsSimpleDyadicAtom p a) : Measurable a := by
  rcases ha with h1 | ⟨_, _, hz⟩
  · rw [show a = fun _ ↦ (1 : ℝ) from funext h1]; exact measurable_const
  · exact hz.measurable

/-- Every simple dyadic $p$-atom is uniformly bounded on `CantorGroup`. -/
theorem exists_abs_le {p : ℝ} {a : CantorGroup → ℝ} (ha : IsSimpleDyadicAtom p a) :
    ∃ M ≥ 0, ∀ x, |a x| ≤ M := by
  rcases ha with h1 | ⟨m, _, hz⟩
  · exact ⟨1, zero_le_one, fun x ↦ by simp [h1 x]⟩
  · exact ⟨(2 : ℝ) ^ ((m : ℝ) / p), by positivity, hz.abs_le⟩

/-- Every simple dyadic $p$-atom belongs to $L^q(G, \mu)$ for all $q \in [0, \infty]$. -/
theorem memLp {p : ℝ} {a : CantorGroup → ℝ} (ha : IsSimpleDyadicAtom p a) (q : ℝ≥0∞) :
    MemLp a q cantorMeasure := by
  obtain ⟨M, -, hM⟩ := ha.exists_abs_le
  exact MemLp.of_bound ha.measurable.aestronglyMeasurable M
    (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hM x)

/-- Every simple dyadic $p$-atom is Bochner integrable under `cantorMeasure`. -/
theorem integrable {p : ℝ} {a : CantorGroup → ℝ} (ha : IsSimpleDyadicAtom p a) :
    Integrable a cantorMeasure :=
  memLp_one_iff_integrable.mp (ha.memLp 1)

/-- Left translation preserves `IsSimpleDyadicAtom p`. -/
theorem comp_add_left {p : ℝ} {a : CantorGroup → ℝ} (z : CantorGroup)
    (ha : IsSimpleDyadicAtom p a) : IsSimpleDyadicAtom p (fun x ↦ a (z + x)) :=
  ha.imp (fun h1 x ↦ h1 (z + x)) fun ⟨m, x₀, hz⟩ ↦ ⟨m, z + x₀, hz.comp_add_left z⟩

/-- Right translation preserves `IsSimpleDyadicAtom p`. -/
theorem comp_add_right {p : ℝ} {a : CantorGroup → ℝ} (z : CantorGroup)
    (ha : IsSimpleDyadicAtom p a) : IsSimpleDyadicAtom p (fun x ↦ a (x + z)) :=
  ha.imp (fun h1 x ↦ h1 (x + z)) fun ⟨m, x₀, hz⟩ ↦ ⟨m, x₀ + z, hz.comp_add_right z⟩

end IsSimpleDyadicAtom

namespace IsZeroMeanDyadicAtom

/-- Coarse dyadic conditional expectations $E_n a$ ($n \le m$) vanish identically for a zero-mean
atom supported in $I_m(x_0)$. -/
theorem dyadicCondExp_eq_zero_of_le {p : ℝ} {m n : ℕ} {x₀ : CantorGroup} {a : CantorGroup → ℝ}
    (ha : IsZeroMeanDyadicAtom p m x₀ a) (hnm : n ≤ m) : dyadicCondExp n a = 0 := by
  ext x
  rw [Pi.zero_apply, dyadicCondExp_eq_two_pow_mul_setIntegral n ha.integrable x]
  have hint0 : ∫ u in dyadicCylinder n x, a u ∂cantorMeasure = 0 := by
    rcases dyadicCylinder_eq_or_disjoint n x x₀ with heq | hdisj
    · rw [heq, ← ha.indicator_eq_self, integral_indicator (measurableSet_dyadicCylinder m x₀),
        Measure.restrict_restrict (measurableSet_dyadicCylinder m x₀),
        Set.inter_eq_self_of_subset_left (dyadicCylinder_anti x₀ hnm), ha.setIntegral_eq_zero]
    · have hdisj' : Disjoint (dyadicCylinder n x) (dyadicCylinder m x₀) :=
        hdisj.mono_right (dyadicCylinder_anti x₀ hnm)
      rw [setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦
        ha.apply_eq_zero_of_notMem (Set.disjoint_left.mp hdisj' hu)]
  rw [hint0, mul_zero]

/-- Dyadic Walsh partial sums $S_{2^n} a$ ($n \le m$) vanish identically for a zero-mean atom on
$I_m(x_0)$. -/
theorem walshPartialSum_two_pow_eq_zero_of_le {p : ℝ} {m n : ℕ} {x₀ : CantorGroup}
    {a : CantorGroup → ℝ} (ha : IsZeroMeanDyadicAtom p m x₀ a) (hnm : n ≤ m) :
    walshPartialSum (2 ^ n) a = 0 := by
  rw [← dyadicCondExp_def]; exact ha.dyadicCondExp_eq_zero_of_le hnm

/-- Walsh–Fourier coefficients $\widehat{a}(j)$ with $j < 2^m$ vanish for a zero-mean atom on
$I_m(x_0)$. -/
theorem walshFourierCoeff_eq_zero_of_lt {p : ℝ} {m j : ℕ} {x₀ : CantorGroup}
    {a : CantorGroup → ℝ} (ha : IsZeroMeanDyadicAtom p m x₀ a) (hj : j < 2 ^ m) :
    walshFourierCoeff a j = 0 := by
  have h := walshFourierCoeff_walshPartialSum (2 ^ m) a j
  rw [ite_eq_left hj, ha.walshPartialSum_two_pow_eq_zero_of_le le_rfl, walshFourierCoeff_def] at h
  simpa using h.symm

/-- Walsh–Fourier partial sums $S_k a$ ($k \le 2^m$) vanish identically for a zero-mean atom on
$I_m(x_0)$. -/
theorem walshPartialSum_eq_zero_of_le {p : ℝ} {m k : ℕ} {x₀ : CantorGroup}
    {a : CantorGroup → ℝ} (ha : IsZeroMeanDyadicAtom p m x₀ a) (hk : k ≤ 2 ^ m) :
    walshPartialSum k a = 0 := by
  ext x; rw [Pi.zero_apply, walshPartialSum_def]
  exact Finset.sum_eq_zero fun j hj ↦ by
    rw [ha.walshFourierCoeff_eq_zero_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj) hk), zero_mul]

/-- Walsh–Fejér means $\sigma_k a$ ($k \le 2^m$) vanish identically for a zero-mean atom on
$I_m(x_0)$. -/
theorem walshFejerMean_eq_zero_of_le {p : ℝ} {m k : ℕ} {x₀ : CantorGroup}
    {a : CantorGroup → ℝ} (ha : IsZeroMeanDyadicAtom p m x₀ a) (hk : k ≤ 2 ^ m) :
    walshFejerMean k a = 0 := by
  ext x; rw [Pi.zero_apply, walshFejerMean_def]
  rw [Finset.sum_eq_zero fun j hj ↦
    congrFun (ha.walshPartialSum_eq_zero_of_le ((Finset.mem_Icc.mp hj).2.trans hk)) x, mul_zero]

/-- Outside $I_m(x_0)$, every dyadic conditional expectation $E_n a$ vanishes. -/
theorem dyadicCondExp_eq_zero_of_notMem {p : ℝ} {m : ℕ} {x₀ x : CantorGroup}
    {a : CantorGroup → ℝ} (ha : IsZeroMeanDyadicAtom p m x₀ a) (n : ℕ)
    (hx : x ∉ dyadicCylinder m x₀) : dyadicCondExp n a x = 0 := by
  rcases le_or_gt n m with hnm | hmn
  · exact congrFun (ha.dyadicCondExp_eq_zero_of_le hnm) x
  · rw [← ha.indicator_eq_self,
      dyadicCondExp_indicator_of_measurableSet
        (measurableSet_dyadicMeasurableSpace_dyadicCylinder hmn.le x₀) ha.integrable,
      Set.indicator_of_notMem hx]

/-- For every $n \in \mathbb{N}$, $\mathrm{supp}(E_n a) \subseteq I_m(x_0)$. -/
theorem support_dyadicCondExp_subset {p : ℝ} {m : ℕ} {x₀ : CantorGroup} {a : CantorGroup → ℝ}
    (ha : IsZeroMeanDyadicAtom p m x₀ a) (n : ℕ) :
    Function.support (dyadicCondExp n a) ⊆ dyadicCylinder m x₀ :=
  fun _ hx ↦ by_contra fun hnot ↦ hx (ha.dyadicCondExp_eq_zero_of_notMem n hnot)

/-- Uniform $L^\infty$ bound $|(E_n a)(x)| \le 2^{m / p}$ across all levels $n \in \mathbb{N}$. -/
theorem abs_dyadicCondExp_le {p : ℝ} {m : ℕ} {x₀ : CantorGroup} {a : CantorGroup → ℝ}
    (ha : IsZeroMeanDyadicAtom p m x₀ a) (n : ℕ) (x : CantorGroup) :
    |dyadicCondExp n a x| ≤ (2 : ℝ) ^ ((m : ℝ) / p) :=
  abs_dyadicCondExp_le_of_bound n ha.integrable ha.abs_le x

/-- Pointwise domination $a^*(x) \le 2^{m / p} \mathbf{1}_{I_m(x_0)}(x)$ of `dyadicMaximalFun` for
any zero-mean dyadic $p$-atom. -/
theorem dyadicMaximalFun_le {p : ℝ} {m : ℕ} {x₀ : CantorGroup} {a : CantorGroup → ℝ}
    (ha : IsZeroMeanDyadicAtom p m x₀ a) (x : CantorGroup) :
    dyadicMaximalFun a x ≤
      (dyadicCylinder m x₀).indicator (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) / p))) x := by
  rw [dyadicMaximalFun_def, DyadicMartingale.maximalFun_def]
  refine iSup_le fun n ↦ ?_
  rw [DyadicMartingale.regular_apply, Real.eNorm_eq_ofReal_abs]
  by_cases hx : x ∈ dyadicCylinder m x₀
  · rw [Set.indicator_of_mem hx]
    exact ENNReal.ofReal_le_ofReal (ha.abs_dyadicCondExp_le n x)
  · rw [Set.indicator_of_notMem hx, ha.dyadicCondExp_eq_zero_of_notMem n hx, abs_zero,
      ENNReal.ofReal_zero]

/-- Every zero-mean dyadic $p$-atom ($0 < p$) satisfies $\|\mathrm{regular}(a)\|_{H_p} \le 1$. -/
theorem hardyENNorm_regular_le {p : ℝ} (hp : 0 < p) {m : ℕ} {x₀ : CantorGroup}
    {a : CantorGroup → ℝ} (ha : IsZeroMeanDyadicAtom p m x₀ a) :
    (DyadicMartingale.regular a).hardyENNorm p ≤ 1 := by
  have hrpow : (DyadicMartingale.regular a).hardyENNorm p ^ p ≤ 1 := by
    rw [DyadicMartingale.hardyENNorm_rpow_eq_lintegral hp]
    let c : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) / p))
    have hpt : ∀ x, (DyadicMartingale.regular a).maximalFun x ^ p ≤
        (dyadicCylinder m x₀).indicator (fun _ ↦ c ^ p) x := fun x ↦ by
      have hmax := ha.dyadicMaximalFun_le x
      rw [dyadicMaximalFun_def] at hmax
      by_cases hx : x ∈ dyadicCylinder m x₀
      · rw [Set.indicator_of_mem hx] at hmax ⊢; exact ENNReal.rpow_le_rpow hmax hp.le
      · rw [Set.indicator_of_notMem hx] at hmax ⊢
        rw [nonpos_iff_eq_zero.mp hmax, ENNReal.zero_rpow_of_pos hp]
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_indicator (measurableSet_dyadicCylinder m x₀), setLIntegral_const,
      cantorMeasure_dyadicCylinder]
    have hcp : c ^ p = (2 : ℝ≥0∞) ^ m := by
      dsimp only [c]
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,
        ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hp.ne', Real.rpow_natCast,
        ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    rw [hcp, ← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
  have h1 := ENNReal.rpow_le_rpow hrpow (one_div_nonneg.mpr hp.le)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one, ENNReal.one_rpow] at h1

end IsZeroMeanDyadicAtom

namespace IsSimpleDyadicAtom

/-- Uniform levelwise bound $|(S_{2^n} a)(x)| \le 2^{n / p}$ for every simple dyadic $p$-atom when
$0 < p$. -/
theorem abs_walshPartialSum_two_pow_le {p : ℝ} (hp : 0 < p) {a : CantorGroup → ℝ}
    (ha : IsSimpleDyadicAtom p a) (n : ℕ) (x : CantorGroup) :
    |walshPartialSum (2 ^ n) a x| ≤ (2 : ℝ) ^ ((n : ℝ) / p) := by
  rcases ha with h1 | ⟨m, x₀, hz⟩
  · rw [show a = fun _ ↦ (1 : ℝ) from funext h1, ← dyadicCondExp_def, dyadicCondExp_const, abs_one]
    exact Real.one_le_rpow (by norm_num) (div_nonneg (Nat.cast_nonneg n) hp.le)
  · rcases le_or_gt n m with hnm | hmn
    · rw [hz.walshPartialSum_two_pow_eq_zero_of_le hnm, Pi.zero_apply, abs_zero]
      positivity
    · rw [← dyadicCondExp_def]
      refine (hz.abs_dyadicCondExp_le n x).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hmn.le) hp.le

/-- Every simple dyadic $p$-atom ($0 < p$) satisfies $\|\mathrm{regular}(a)\|_{H_p} \le 1$. -/
theorem hardyENNorm_regular_le {p : ℝ} (hp : 0 < p) {a : CantorGroup → ℝ}
    (ha : IsSimpleDyadicAtom p a) : (DyadicMartingale.regular a).hardyENNorm p ≤ 1 := by
  rcases ha with h1 | ⟨_, _, hz⟩
  · have hmax : (DyadicMartingale.regular a).maximalFun = fun _ ↦ 1 := by
      ext x
      rw [DyadicMartingale.maximalFun_def, show a = fun _ ↦ (1 : ℝ) from funext h1]
      simp [DyadicMartingale.regular_apply]
    have hrpow : (DyadicMartingale.regular a).hardyENNorm p ^ p = 1 := by
      rw [DyadicMartingale.hardyENNorm_rpow_eq_lintegral hp, hmax]; simp
    have h1' := congrArg (· ^ (1 / p)) hrpow
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one, ENNReal.one_rpow] at h1'
    exact h1'.le
  · exact hz.hardyENNorm_regular_le hp

/-- Every simple dyadic $p$-atom ($0 < p$) generates a regular martingale in $H_p(G)$. -/
theorem memHardy_regular {p : ℝ} (hp : 0 < p) {a : CantorGroup → ℝ}
    (ha : IsSimpleDyadicAtom p a) : (DyadicMartingale.regular a).MemHardy p :=
  (DyadicMartingale.memHardy_iff p _).mpr <|
    (ha.hardyENNorm_regular_le hp).trans_lt ENNReal.one_lt_top

/-- Real-valued Hardy quasinorm bound $\|\mathrm{regular}(a)\|_{H_p} \le 1$ for any simple dyadic
$p$-atom ($0 < p$). -/
theorem hardyNorm_regular_le {p : ℝ} (hp : 0 < p) {a : CantorGroup → ℝ}
    (ha : IsSimpleDyadicAtom p a) : (DyadicMartingale.regular a).hardyNorm p ≤ 1 := by
  rw [DyadicMartingale.hardyNorm_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using ha.hardyENNorm_regular_le hp)

end IsSimpleDyadicAtom

/-- Canonical benchmark zero-mean dyadic $p$-atom
$a_{p, m}(x) = 2^{m(1 / p - 1)} (D_{2^{m + 1}}(x) - D_{2^m}(x))$ supported in $I_m = I_m(0)$. -/
noncomputable def dyadicDirichletAtom (p : ℝ) (m : ℕ) (x : CantorGroup) : ℝ :=
  (2 : ℝ) ^ ((m : ℝ) * (1 / p - 1)) *
    (walshDirichletKernel (2 ^ (m + 1)) x - walshDirichletKernel (2 ^ m) x)

/-- Definitional formula for `dyadicDirichletAtom`. -/
theorem dyadicDirichletAtom_def (p : ℝ) (m : ℕ) (x : CantorGroup) :
    dyadicDirichletAtom p m x =
      (2 : ℝ) ^ ((m : ℝ) * (1 / p - 1)) *
        (walshDirichletKernel (2 ^ (m + 1)) x - walshDirichletKernel (2 ^ m) x) := by rfl

private lemma walshDirichletKernel_two_pow_succ_sub (m : ℕ) (x : CantorGroup) :
    walshDirichletKernel (2 ^ (m + 1)) x - walshDirichletKernel (2 ^ m) x =
      walshRademacher m x * walshDirichletKernel (2 ^ m) x := by
  have h := walshDirichletKernel_add_two_pow (le_refl (2 ^ m)) x
  rw [← two_mul, ← pow_succ', walshPaley_two_pow] at h
  linarith

/-- For every $p \in \mathbb{R}$ and $m \in \mathbb{N}$, the scaled Dirichlet difference
$x \mapsto 2^{m(1 / p - 1)} (D_{2^{m + 1}}(x) - D_{2^m}(x))$ is a zero-mean dyadic $p$-atom on
$I_m(0)$. -/
theorem isZeroMeanDyadicAtom_walshDirichletKernel_sub (p : ℝ) (m : ℕ) :
    IsZeroMeanDyadicAtom p m 0 (fun x ↦
      (2 : ℝ) ^ ((m : ℝ) * (1 / p - 1)) *
        (walshDirichletKernel (2 ^ (m + 1)) x - walshDirichletKernel (2 ^ m) x)) := by
  refine ⟨measurable_const.mul ((measurable_walshDirichletKernel _).sub
      (measurable_walshDirichletKernel _)), fun x hx ↦ ?_, ?_, fun x ↦ ?_⟩
  · by_contra hnot
    have hnot' : x ∉ originDyadicCylinder m := by rwa [originDyadicCylinder_def]
    apply hx; dsimp only
    rw [walshDirichletKernel_two_pow_succ_sub, walshDirichletKernel_two_pow,
      ite_eq_right hnot', mul_zero, mul_zero]
  · have hfull : ∫ x, ((2 : ℝ) ^ ((m : ℝ) * (1 / p - 1)) *
        (walshDirichletKernel (2 ^ (m + 1)) x - walshDirichletKernel (2 ^ m) x)) ∂cantorMeasure =
          0 := by
      rw [integral_const_mul,
        integral_sub (integrable_walshDirichletKernel _) (integrable_walshDirichletKernel _),
        integral_walshDirichletKernel (Nat.two_pow_pos (m + 1)),
        integral_walshDirichletKernel (Nat.two_pow_pos m), sub_self, mul_zero]
    have hind : (dyadicCylinder m 0).indicator (fun x ↦ (2 : ℝ) ^ ((m : ℝ) * (1 / p - 1)) *
        (walshDirichletKernel (2 ^ (m + 1)) x - walshDirichletKernel (2 ^ m) x)) =
        fun x ↦ (2 : ℝ) ^ ((m : ℝ) * (1 / p - 1)) *
          (walshDirichletKernel (2 ^ (m + 1)) x - walshDirichletKernel (2 ^ m) x) := by
      ext x
      by_cases hx : x ∈ dyadicCylinder m 0
      · exact Set.indicator_of_mem hx _
      · have hx' : x ∉ originDyadicCylinder m := by rwa [originDyadicCylinder_def]
        rw [Set.indicator_of_notMem hx]
        rw [walshDirichletKernel_two_pow_succ_sub, walshDirichletKernel_two_pow,
          ite_eq_right hx', mul_zero, mul_zero]
    rw [← integral_indicator (measurableSet_dyadicCylinder m 0), hind, hfull]
  · dsimp only
    rw [walshDirichletKernel_two_pow_succ_sub, abs_mul, abs_mul, abs_walshRademacher, one_mul,
      abs_of_nonneg (by positivity), walshDirichletKernel_two_pow]
    by_cases hx : x ∈ originDyadicCylinder m
    · rw [ite_eq_left hx, abs_of_nonneg (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_add (by positivity)]
      exact le_of_eq (congrArg ((2 : ℝ) ^ ·) (by ring))
    · rw [ite_eq_right hx, abs_zero, mul_zero]; positivity

/-- `dyadicDirichletAtom p m` is a zero-mean dyadic $p$-atom on $I_m(0)$ for all $p \in
\mathbb{R}$ and $m \in \mathbb{N}$. -/
theorem isZeroMeanDyadicAtom_dyadicDirichletAtom (p : ℝ) (m : ℕ) :
    IsZeroMeanDyadicAtom p m 0 (dyadicDirichletAtom p m) :=
  isZeroMeanDyadicAtom_walshDirichletKernel_sub p m

/-- `dyadicDirichletAtom p m` is a simple dyadic $p$-atom for all $p \in \mathbb{R}$ and $m \in
\mathbb{N}$. -/
theorem isSimpleDyadicAtom_dyadicDirichletAtom (p : ℝ) (m : ℕ) :
    IsSimpleDyadicAtom p (dyadicDirichletAtom p m) :=
  (isZeroMeanDyadicAtom_dyadicDirichletAtom p m).isSimpleDyadicAtom

/-- Exact dyadic conditional expectations of `dyadicDirichletAtom p m`: $E_n(a_{p, m}) = a_{p, m}$
when $m < n$ and $0$ when $n \le m$. -/
theorem dyadicCondExp_dyadicDirichletAtom (p : ℝ) (m n : ℕ) :
    dyadicCondExp n (dyadicDirichletAtom p m) =
      if m < n then dyadicDirichletAtom p m else 0 := by
  by_cases hmn : m < n
  · rw [ite_eq_left hmn]
    refine dyadicCondExp_eq_self_of_measurable ?_
    have hmeas_D : ∀ k ≤ 2 ^ n, Measurable[dyadicMeasurableSpace n] (walshDirichletKernel k) :=
      fun k hk ↦ by
        rw [funext (walshDirichletKernel_def k)]
        exact Finset.measurable_sum _ fun j hj ↦
          measurable_dyadicMeasurableSpace_walshPaley
            (lt_of_lt_of_le (Finset.mem_range.mp hj) hk)
    rw [funext (dyadicDirichletAtom_def p m)]
    exact measurable_const.mul ((hmeas_D _ (Nat.pow_le_pow_right two_pos hmn)).sub
      (hmeas_D _ (Nat.pow_le_pow_right two_pos hmn.le)))
  · rw [ite_eq_right hmn]
    exact (isZeroMeanDyadicAtom_dyadicDirichletAtom p m).dyadicCondExp_eq_zero_of_le
      (not_lt.mp hmn)

/-- Sharpness benchmark: $\|\mathrm{regular}(a_{p, m})\|_{H_p} = 1$ for all $0 < p$ and $m \in
\mathbb{N}$. -/
theorem hardyENNorm_regular_dyadicDirichletAtom {p : ℝ} (hp : 0 < p) (m : ℕ) :
    (DyadicMartingale.regular (dyadicDirichletAtom p m)).hardyENNorm p = 1 := by
  refine le_antisymm
    ((isSimpleDyadicAtom_dyadicDirichletAtom p m).hardyENNorm_regular_le hp) ?_
  have hrpow : 1 ≤ (DyadicMartingale.regular (dyadicDirichletAtom p m)).hardyENNorm p ^ p := by
    rw [DyadicMartingale.hardyENNorm_rpow_eq_lintegral hp]
    let c : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) / p))
    have hpt : ∀ x, (originDyadicCylinder m).indicator (fun _ ↦ c ^ p) x ≤
        (DyadicMartingale.regular (dyadicDirichletAtom p m)).maximalFun x ^ p := fun x ↦ by
      by_cases hx : x ∈ originDyadicCylinder m
      · rw [Set.indicator_of_mem hx]
        refine ENNReal.rpow_le_rpow ?_ hp.le
        refine le_trans ?_
          ((DyadicMartingale.regular (dyadicDirichletAtom p m)).le_maximalFun (m + 1) x)
        rw [DyadicMartingale.regular_apply, dyadicCondExp_dyadicDirichletAtom,
          ite_eq_left (Nat.lt_succ_self m), Real.eNorm_eq_ofReal_abs, dyadicDirichletAtom_def,
          walshDirichletKernel_two_pow_succ_sub, abs_mul, abs_mul, abs_walshRademacher, one_mul,
          abs_of_nonneg (by positivity), walshDirichletKernel_two_pow, ite_eq_left hx,
          abs_of_nonneg (by positivity), ← Real.rpow_natCast, ← Real.rpow_add (by positivity),
          show (m : ℝ) * (1 / p - 1) + (m : ℝ) = (m : ℝ) / p by ring]
      · simp [hx]
    have hcp : c ^ p = (2 : ℝ≥0∞) ^ m := by
      dsimp only [c]
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,
        ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hp.ne', Real.rpow_natCast,
        ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    calc (1 : ℝ≥0∞)
        = c ^ p * cantorMeasure (originDyadicCylinder m) := by
            rw [hcp, cantorMeasure_originDyadicCylinder, ← mul_pow,
              ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
      _ = ∫⁻ x, (originDyadicCylinder m).indicator (fun _ ↦ c ^ p) x ∂cantorMeasure := by
            rw [lintegral_indicator (measurableSet_originDyadicCylinder m), setLIntegral_const]
      _ ≤ ∫⁻ x, (DyadicMartingale.regular (dyadicDirichletAtom p m)).maximalFun x ^ p
            ∂cantorMeasure := lintegral_mono hpt
  have h1 := ENNReal.rpow_le_rpow hrpow (one_div_nonneg.mpr hp.le)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one, ENNReal.one_rpow] at h1

end MeasureTheory
