module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting

import PaperLib.NumberTheory.Zsqrtd.GaussianValuation
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds
import TauCeti.NumberTheory.NumberField.Cyclotomic.Four.Basic

/-!
# Gaussian Integer Counting, Divisor Bounds, and Prime Number Theorem

Analytic and multiplicative counting infrastructure on the Gaussian integers $\mathbb{Z}[i]$:

1. **Box distance (`Complex.distGaussianInt`)**: $\ell_\infty$-distance to $\mathbb{Z}[i]$,
   invariances, triangle inequalities, modulus bounds, and nearest-lattice attainment.
2. **Norm carriers**: `boxFinset`, `normBallFinset`, `normIocFinset`, `normShellFinset`,
   `unitFinset`, with $O(x)$ and $O(b)$ cardinality bounds.
3. **Divisors**: `divisorsOf`, `divisorCount`, sharp shell bound $r_2(k) \le 4\,\tau(k)$,
   quadratic bound $\tau_{\mathbb{Z}[i]}(n) \le 4\,\tau(\mathrm{Nm}(n))^2$, and
   $\mathrm{Nm}^\varepsilon$ bound.
4. **Unconditional Gaussian PNT**: isomorphism `ℤ[i] ≃+* 𝓞 (CyclotomicField 4 ℚ)` and
   asymptotics $\pi_{\mathbb{Z}[i]}(x) \sim 4x/\log x$ and dyadic $\sim 2x/\log x$.

## Main declarations

- `Complex.distGaussianInt`: $\ell_\infty$-distance to $\mathbb{Z}[i] \subseteq \mathbb{C}$.
- `GaussianInt.boxFinset`, `GaussianInt.normBallFinset`, `GaussianInt.normIocFinset`,
  `GaussianInt.normShellFinset`, `GaussianInt.unitFinset`, `GaussianInt.norm_eq_norm_sq`,
  `GaussianInt.two_le_norm_of_prime`, `GaussianInt.card_normBallFinset_le`,
  `GaussianInt.card_normBallFinset_le_nine_mul`, `GaussianInt.card_normIocFinset_le`.
- `GaussianInt.divisorsOf`, `GaussianInt.divisorCount`,
  `GaussianInt.card_normShellFinset_le_four_mul_divisors`,
  `GaussianInt.divisorCount_le_four_mul_sq`, `GaussianInt.exists_divisorCount_le_rpow`.
- `GaussianInt.primeFinset`, `GaussianInt.primeCount`, `GaussianInt.dyadicPrimeFinset`,
  `GaussianInt.dyadicPrimeCount`, `GaussianInt.gaussianIntEquivCyclotomicFour`,
  `GaussianInt.primeCount_eq_four_mul_tauCeti_primeCount`, `GaussianInt.primeCount_isEquivalent`,
  `GaussianInt.dyadicPrimeCount_isEquivalent`.
-/

public section

namespace Complex

/-! ### Box distance to the Gaussian integers -/

/-- The $\ell_\infty$-distance $\max(\|\mathrm{Re}(z)\|, \|\mathrm{Im}(z)\|)$ from
$z \in \mathbb{C}$ to $\mathbb{Z}[i]$. -/
noncomputable def distGaussianInt (z : ℂ) : ℝ :=
  max (Real.distInt z.re) (Real.distInt z.im)

/-- Definitional formula for `Complex.distGaussianInt`. -/
theorem distGaussianInt_def (z : ℂ) :
    distGaussianInt z = max (Real.distInt z.re) (Real.distInt z.im) := by rfl

/-- The box distance to $\mathbb{Z}[i]$ vanishes at $0$. -/
@[simp, grind =] theorem distGaussianInt_zero :
    distGaussianInt 0 = 0 := by simp [distGaussianInt_def]

/-- The box distance to $\mathbb{Z}[i]$ vanishes at $1$. -/
@[simp, grind =] theorem distGaussianInt_one :
    distGaussianInt 1 = 0 := by simp [distGaussianInt_def]

/-- The box distance to $\mathbb{Z}[i]$ vanishes at $i$. -/
@[simp, grind =] theorem distGaussianInt_I :
    distGaussianInt I = 0 := by simp [distGaussianInt_def]

/-- The box distance to $\mathbb{Z}[i]$ vanishes on integer casts. -/
@[simp, grind =] theorem distGaussianInt_intCast (m : ℤ) :
    distGaussianInt m = 0 := by simp [distGaussianInt_def]

/-- The box distance to $\mathbb{Z}[i]$ vanishes on natural-number casts. -/
@[simp, grind =] theorem distGaussianInt_natCast (n : ℕ) :
    distGaussianInt n = 0 := by simp [distGaussianInt_def]

/-- The box distance to $\mathbb{Z}[i]$ vanishes on Gaussian integer casts. -/
@[simp, grind =]
theorem distGaussianInt_gaussianIntCast (n : GaussianInt) : distGaussianInt n = 0 := by
  simp [distGaussianInt_def, ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]

/-- Negation invariance of `Complex.distGaussianInt`. -/
@[simp, grind =] theorem distGaussianInt_neg (z : ℂ) :
    distGaussianInt (-z) = distGaussianInt z := by simp [distGaussianInt_def]

/-- $\mathbb{Z}[i]$-translation invariance of `Complex.distGaussianInt`. -/
@[simp, grind =]
theorem distGaussianInt_add_gaussianInt (z : ℂ) (n : GaussianInt) :
    distGaussianInt (z + n) = distGaussianInt z := by
  simp [distGaussianInt_def, ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]

/-- $\mathbb{Z}[i]$-subtraction invariance of `Complex.distGaussianInt`. -/
@[simp, grind =]
theorem distGaussianInt_sub_gaussianInt (z : ℂ) (n : GaussianInt) :
    distGaussianInt (z - n) = distGaussianInt z := by
  simp [distGaussianInt_def, ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]

/-- Right multiplication by $i$ preserves `Complex.distGaussianInt`. -/
@[simp, grind =] theorem distGaussianInt_mul_I (z : ℂ) :
    distGaussianInt (z * I) = distGaussianInt z := by simp [distGaussianInt_def, max_comm]

/-- Left multiplication by $i$ preserves `Complex.distGaussianInt`. -/
@[simp, grind =] theorem distGaussianInt_I_mul (z : ℂ) :
    distGaussianInt (I * z) = distGaussianInt z := by rw [mul_comm, distGaussianInt_mul_I]

/-- Nonnegativity of `Complex.distGaussianInt`. -/
theorem distGaussianInt_nonneg (z : ℂ) : 0 ≤ distGaussianInt z :=
  le_max_of_le_left (Real.distInt_nonneg z.re)

/-- Every complex number lies within box distance $1 / 2$ of a Gaussian integer. -/
theorem distGaussianInt_le_half (z : ℂ) : distGaussianInt z ≤ 1 / 2 :=
  max_le (Real.distInt_le_half z.re) (Real.distInt_le_half z.im)

/-- Componentwise characterization of upper bounds on `Complex.distGaussianInt`. -/
@[grind =]
theorem distGaussianInt_le_iff {z : ℂ} {δ : ℝ} :
    distGaussianInt z ≤ δ ↔ Real.distInt z.re ≤ δ ∧ Real.distInt z.im ≤ δ := by
  rw [distGaussianInt_def, max_le_iff]

/-- A complex number has vanishing box distance to $\mathbb{Z}[i]$ iff it belongs to
$\mathbb{Z}[i]$. -/
theorem distGaussianInt_eq_zero_iff {z : ℂ} :
    distGaussianInt z = 0 ↔ ∃ n : GaussianInt, z = n := by
  refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ hn ▸ distGaussianInt_gaussianIntCast n⟩
  have hle := distGaussianInt_le_iff.mp h.le
  obtain ⟨a, ha⟩ := Real.distInt_eq_zero_iff.mp (le_antisymm hle.1 (Real.distInt_nonneg z.re))
  obtain ⟨b, hb⟩ := Real.distInt_eq_zero_iff.mp (le_antisymm hle.2 (Real.distInt_nonneg z.im))
  refine ⟨⟨a, b⟩, Complex.ext ?_ ?_⟩ <;> simpa [GaussianInt.toComplex_def] using ‹_›

/-- Subadditivity of `Complex.distGaussianInt`. -/
theorem distGaussianInt_add_le (z w : ℂ) :
    distGaussianInt (z + w) ≤ distGaussianInt z + distGaussianInt w :=
  distGaussianInt_le_iff.mpr
    ⟨(Real.distInt_add_le z.re w.re).trans (add_le_add (le_max_left _ _) (le_max_left _ _)),
      (Real.distInt_add_le z.im w.im).trans (add_le_add (le_max_right _ _) (le_max_right _ _))⟩

/-- Triangle inequality for `Complex.distGaussianInt`. -/
theorem distGaussianInt_sub_le (z w u : ℂ) :
    distGaussianInt (z - u) ≤ distGaussianInt (z - w) + distGaussianInt (w - u) := by
  rw [show z - u = (z - w) + (w - u) by ring]; exact distGaussianInt_add_le (z - w) (w - u)

/-- Difference subadditivity for `Complex.distGaussianInt`. -/
theorem distGaussianInt_sub_le_add (z w : ℂ) :
    distGaussianInt (z - w) ≤ distGaussianInt z + distGaussianInt w := by
  rw [sub_eq_add_neg, ← distGaussianInt_neg w]; exact distGaussianInt_add_le z (-w)

/-- The box distance to $\mathbb{Z}[i]$ is bounded above by the Euclidean modulus `‖z‖`. -/
theorem distGaussianInt_le_norm (z : ℂ) : distGaussianInt z ≤ ‖z‖ := by
  have hre : Real.distInt z.re ≤ |z.re| := by simpa using Real.distInt_le_abs_sub_int z.re 0
  have him : Real.distInt z.im ≤ |z.im| := by simpa using Real.distInt_le_abs_sub_int z.im 0
  exact distGaussianInt_le_iff.mpr
    ⟨hre.trans (Complex.abs_re_le_norm z), him.trans (Complex.abs_im_le_norm z)⟩

/-- For every $z \in \mathbb{C}$ and $n \in \mathbb{Z}[i]$, the box distance from $z$ to
$\mathbb{Z}[i]$ is at most `‖z - n‖`. -/
theorem distGaussianInt_le_norm_sub_gaussianInt (z : ℂ) (n : GaussianInt) :
    distGaussianInt z ≤ ‖z - n‖ := by
  rw [← distGaussianInt_sub_gaussianInt z n]; exact distGaussianInt_le_norm (z - n)

/-- Every complex number $z$ admits a Gaussian integer $n$ attaining
`distGaussianInt z = max |z.re - n.re| |z.im - n.im|`. -/
theorem exists_gaussianInt_distGaussianInt_eq (z : ℂ) :
    ∃ n : GaussianInt, distGaussianInt z = max |z.re - n.re| |z.im - n.im| :=
  ⟨⟨round z.re, round z.im⟩, by simp [distGaussianInt_def, Real.distInt_def]⟩

/-- Every complex number $z$ lies within Euclidean distance
$\sqrt{2}\,\mathrm{dist}_{\mathbb{Z}[i]}(z)$ of some Gaussian integer. -/
theorem exists_gaussianInt_norm_sub_le (z : ℂ) :
    ∃ n : GaussianInt, ‖z - n‖ ≤ Real.sqrt 2 * distGaussianInt z := by
  obtain ⟨n, hn⟩ := exists_gaussianInt_distGaussianInt_eq z
  have hre : |(z - n).re| ≤ distGaussianInt z := by
    rw [hn, Complex.sub_re, ← GaussianInt.intCast_re]; exact le_max_left _ _
  have him : |(z - n).im| ≤ distGaussianInt z := by
    rw [hn, Complex.sub_im, ← GaussianInt.intCast_im]; exact le_max_right _ _
  have hcomp (u : ℝ) (hu : |u| ≤ distGaussianInt z) : u * u ≤ distGaussianInt z ^ 2 := by
    rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hsq : ‖z - n‖ ^ 2 ≤ (Real.sqrt 2 * distGaussianInt z) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, mul_pow, Real.sq_sqrt zero_le_two]
    linarith [hcomp _ hre, hcomp _ him]
  exact ⟨n, le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg 2) (distGaussianInt_nonneg z))⟩

end Complex

namespace GaussianInt

open Zsqrtd
open scoped Asymptotics

/-! ### Norm boxes, norm balls, norm intervals, shells, and units -/

private lemma abs_le_of_natAbs_le {m : ℤ} {M : ℕ} (h : m.natAbs ≤ M) : |m| ≤ (M : ℤ) := by
  rw [← Int.natCast_natAbs m]; exact Int.ofNat_le.mpr h

/-- The coordinate box
$\{n \in \mathbb{Z}[i] \mid |\mathrm{Re}(n)| \le B \land |\mathrm{Im}(n)| \le B\}$. -/
def boxFinset (B : ℤ) : Finset GaussianInt :=
  (Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).map
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun p q h ↦ by
      cases p; cases q; simp only [Zsqrtd.ext_iff] at h; exact Prod.ext h.1 h.2⟩

/-- Membership characterization for `GaussianInt.boxFinset`. -/
@[simp, grind =]
theorem mem_boxFinset {B : ℤ} {n : GaussianInt} :
    n ∈ boxFinset B ↔ |n.re| ≤ B ∧ |n.im| ≤ B := by
  simp only [boxFinset, Finset.mem_map, Finset.mem_product, Finset.mem_Icc, Prod.exists, abs_le]
  exact ⟨fun ⟨_, _, hab, h⟩ ↦ h ▸ hab, fun hn ↦ ⟨n.re, n.im, hn, rfl⟩⟩

/-- `GaussianInt.boxFinset` is empty when $B < 0$. -/
theorem boxFinset_empty_of_neg {B : ℤ} (hB : B < 0) : boxFinset B = ∅ := by
  ext n; simp only [mem_boxFinset, Finset.notMem_empty, iff_false, not_and]
  exact fun hre ↦ absurd (abs_nonneg n.re) (not_le.mpr (hre.trans_lt hB))

/-- Cardinality of `GaussianInt.boxFinset B` for $0 \le B$. -/
theorem card_boxFinset {B : ℤ} (hB : 0 ≤ B) : (boxFinset B).card = (2 * B.toNat + 1) ^ 2 := by
  rw [boxFinset, Finset.card_map, Finset.card_product, Int.card_Icc,
    (by omega : (B + 1 - -B).toNat = 2 * B.toNat + 1), sq]

/-- The finset of the four Gaussian integer units $\{1, -1, i, -i\}$. -/
def unitFinset : Finset GaussianInt := {1, -1, ⟨0, 1⟩, ⟨0, -1⟩}

/-- Membership in `GaussianInt.unitFinset` is equivalent to `IsUnit`. -/
@[simp, grind =]
theorem mem_unitFinset_iff_isUnit {u : GaussianInt} : u ∈ unitFinset ↔ IsUnit u := by
  simp only [unitFinset, Finset.mem_insert, Finset.mem_singleton, isUnit_iff_eq]

/-- There are exactly $4$ units in $\mathbb{Z}[i]$. -/
theorem card_unitFinset : unitFinset.card = 4 := by decide

/-- The real-cast Gaussian norm equals the squared Euclidean norm in $\mathbb{C}$. -/
theorem norm_eq_norm_sq (n : GaussianInt) : (n.norm : ℝ) = ‖(n : ℂ)‖ ^ 2 := by
  rw [intCast_real_norm, Complex.normSq_eq_norm_sq]

/-- Every prime in $\mathbb{Z}[i]$ has norm at least $2$. -/
theorem two_le_norm_of_prime {p : GaussianInt} (hp : Prime p) : 2 ≤ p.norm := by
  have hpos : 0 < p.norm := norm_pos.mpr hp.ne_zero
  have hne : p.norm ≠ 1 :=
    fun h1 ↦ hp.not_isUnit ((Zsqrtd.norm_eq_one_iff' (by decide) p).mp h1)
  omega

/-- The finite ball $\{n \in \mathbb{Z}[i] \mid \mathrm{Nm}(n) \le x\}$. -/
noncomputable def normBallFinset (x : ℝ) : Finset GaussianInt := by
  classical exact (boxFinset (⌊Real.sqrt x⌋₊ : ℤ)).filter fun n ↦ (n.norm : ℝ) ≤ x

/-- Membership characterization for `GaussianInt.normBallFinset`. -/
@[simp, grind =]
theorem mem_normBallFinset {x : ℝ} {n : GaussianInt} :
    n ∈ normBallFinset x ↔ (n.norm : ℝ) ≤ x := by
  classical
  simp only [normBallFinset, Finset.mem_filter, mem_boxFinset, and_iff_right_iff_imp]
  intro hnx
  have hn0 : (0 : ℝ) ≤ n.norm := by exact_mod_cast n.norm_nonneg
  have hle (m : ℤ) (hm : m ^ 2 ≤ n.norm) : |m| ≤ (⌊Real.sqrt x⌋₊ : ℤ) := by
    have hm_sq : (m.natAbs : ℝ) ^ 2 ≤ x := by
      rw [show (m.natAbs : ℝ) = ((m.natAbs : ℤ) : ℝ) by rfl,
        Int.natCast_natAbs, Int.cast_abs, sq_abs]
      exact (by exact_mod_cast hm : (m : ℝ) ^ 2 ≤ n.norm).trans hnx
    exact abs_le_of_natAbs_le
      (Nat.le_floor ((Real.le_sqrt (Nat.cast_nonneg _) (hn0.trans hnx)).mpr hm_sq))
  exact ⟨hle n.re (by rw [norm_eq_sq_add_sq]; linarith [sq_nonneg n.im]),
    hle n.im (by rw [norm_eq_sq_add_sq]; linarith [sq_nonneg n.re])⟩

/-- `GaussianInt.normBallFinset` is empty when $x < 0$. -/
theorem normBallFinset_empty_of_neg {x : ℝ} (hx : x < 0) : normBallFinset x = ∅ := by
  ext n; simp only [mem_normBallFinset, Finset.notMem_empty, iff_false, not_le]
  exact hx.trans_le (by exact_mod_cast n.norm_nonneg)

/-- Monotonicity of `GaussianInt.normBallFinset`. -/
theorem normBallFinset_mono : Monotone normBallFinset := fun _ _ hab _ hn ↦
  mem_normBallFinset.mpr ((mem_normBallFinset.mp hn).trans hab)

/-- Zero belongs to `GaussianInt.normBallFinset x` whenever $0 \le x$. -/
theorem zero_mem_normBallFinset {x : ℝ} (hx : 0 ≤ x) :
    (0 : GaussianInt) ∈ normBallFinset x := by simpa using hx

/-- The norm interval $\{n \in \mathbb{Z}[i] \mid a < \mathrm{Nm}(n) \le b\}$. -/
noncomputable def normIocFinset (a b : ℝ) : Finset GaussianInt := by
  classical exact (normBallFinset b).filter fun n ↦ a < (n.norm : ℝ)

/-- Membership characterization for `GaussianInt.normIocFinset`. -/
@[simp, grind =]
theorem mem_normIocFinset {a b : ℝ} {n : GaussianInt} :
    n ∈ normIocFinset a b ↔ a < (n.norm : ℝ) ∧ (n.norm : ℝ) ≤ b := by
  classical simp only [normIocFinset, Finset.mem_filter, mem_normBallFinset]; tauto

/-- `GaussianInt.normIocFinset a b` is the set difference of the corresponding norm balls. -/
theorem normIocFinset_eq_normBallFinset_sdiff (a b : ℝ) :
    normIocFinset a b = normBallFinset b \ normBallFinset a := by
  ext n; simp only [mem_normIocFinset, Finset.mem_sdiff, mem_normBallFinset, not_le]; tauto

/-- `GaussianInt.normIocFinset a b` is empty when $b \le a$. -/
theorem normIocFinset_empty_of_ge {a b : ℝ} (h : b ≤ a) : normIocFinset a b = ∅ := by
  ext n; simp only [mem_normIocFinset, Finset.notMem_empty, iff_false, not_and, not_le]
  exact fun ha ↦ ha.trans_le' h

/-- Adjacent norm intervals are disjoint. -/
theorem normIocFinset_disjoint (a b c : ℝ) :
    Disjoint (normIocFinset a b) (normIocFinset b c) := by
  refine Finset.disjoint_left.mpr fun n hn1 hn2 ↦ ?_
  rw [mem_normIocFinset] at hn1 hn2; exact absurd hn2.1 (not_lt.mpr hn1.2)

/-- Adjacent norm intervals concatenate into the combined interval. -/
theorem normIocFinset_union {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    normIocFinset a b ∪ normIocFinset b c = normIocFinset a c := by
  ext n; simp only [Finset.mem_union, mem_normIocFinset]
  refine ⟨?_, fun ⟨ha, hc⟩ ↦ (le_or_gt (n.norm : ℝ) b).elim
    (fun hb ↦ Or.inl ⟨ha, hb⟩) fun hb ↦ Or.inr ⟨hb, hc⟩⟩
  rintro (⟨ha, hb⟩ | ⟨hb, hc⟩)
  · exact ⟨ha, hb.trans hbc⟩
  · exact ⟨hab.trans_lt hb, hc⟩

/-- The norm shell $\{n \in \mathbb{Z}[i] \mid \mathrm{Nm}(n) = k\}$. -/
def normShellFinset (k : ℕ) : Finset GaussianInt :=
  (boxFinset (Nat.sqrt k : ℤ)).filter fun n ↦ n.norm = (k : ℤ)

/-- Membership characterization for `GaussianInt.normShellFinset`. -/
@[simp, grind =]
theorem mem_normShellFinset {k : ℕ} {n : GaussianInt} :
    n ∈ normShellFinset k ↔ n.norm = (k : ℤ) := by
  simp only [normShellFinset, Finset.mem_filter, mem_boxFinset, and_iff_right_iff_imp]
  intro hnk
  have hnat : n.norm.natAbs = k := Int.ofNat.inj ((Int.natAbs_of_nonneg n.norm_nonneg).trans hnk)
  exact ⟨abs_le_of_natAbs_le (Nat.le_sqrt.mpr (by rw [← hnat, natAbs_norm_eq]; omega)),
    abs_le_of_natAbs_le (Nat.le_sqrt.mpr (by rw [← hnat, natAbs_norm_eq]; omega))⟩

/-- Cardinality bound for `GaussianInt.normBallFinset` in terms of `⌊√x⌋₊`. -/
theorem card_normBallFinset_le (x : ℝ) :
    (normBallFinset x).card ≤ (2 * ⌊Real.sqrt x⌋₊ + 1) ^ 2 := by
  classical
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
    (by simpa using card_boxFinset (Int.natCast_nonneg ⌊Real.sqrt x⌋₊))

/-- Linear-in-`x` cardinality bound for `GaussianInt.normBallFinset` when $1 \le x$. -/
theorem card_normBallFinset_le_nine_mul {x : ℝ} (hx : 1 ≤ x) :
    ((normBallFinset x).card : ℝ) ≤ 9 * x := by
  have hsq : (2 * (⌊Real.sqrt x⌋₊ : ℝ) + 1) ^ 2 ≤ (3 * Real.sqrt x) ^ 2 :=
    pow_le_pow_left₀ (by positivity)
      (by linarith [Real.one_le_sqrt.mpr hx, Nat.floor_le (Real.sqrt_nonneg x)]) 2
  have hcast : ((normBallFinset x).card : ℝ) ≤ (2 * (⌊Real.sqrt x⌋₊ : ℝ) + 1) ^ 2 := by
    exact_mod_cast card_normBallFinset_le x
  calc ((normBallFinset x).card : ℝ) ≤ (3 * Real.sqrt x) ^ 2 := hcast.trans hsq
    _ = 9 * x := by rw [mul_pow, Real.sq_sqrt (zero_le_one.trans hx)]; ring

/-- Linear-in-`b` cardinality bound for `GaussianInt.normIocFinset` when $1 \le b$. -/
theorem card_normIocFinset_le (a : ℝ) {b : ℝ} (hb : 1 ≤ b) :
    ((normIocFinset a b).card : ℝ) ≤ 9 * b := by
  classical
  exact (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans
    (card_normBallFinset_le_nine_mul hb)

/-! ### Gaussian divisors and divisor bounds -/

/-- The finite set of Gaussian integer divisors of $n \in \mathbb{Z}[i]$ (empty when $n = 0$). -/
def divisorsOf (n : GaussianInt) : Finset GaussianInt :=
  if n = 0 then ∅
  else (boxFinset (Nat.sqrt n.norm.natAbs : ℤ)).filter fun d ↦
    d ≠ 0 ∧ d.norm ∣ (n * star d).re ∧ d.norm ∣ (n * star d).im

/-- Membership characterization for `GaussianInt.divisorsOf`. -/
@[simp, grind =]
theorem mem_divisorsOf {n d : GaussianInt} : d ∈ divisorsOf n ↔ n ≠ 0 ∧ d ∣ n := by
  by_cases hn : n = 0
  · subst hn; simp [divisorsOf]
  · simp only [divisorsOf, hn, ↓reduceIte, Finset.mem_filter, mem_boxFinset]
    refine ⟨fun ⟨_, hd0, hre, him⟩ ↦ ⟨hn, ?_⟩, fun ⟨_, c, hc⟩ ↦ ?_⟩
    · obtain ⟨c, hc⟩ := (Zsqrtd.intCast_dvd d.norm (n * star d)).mpr ⟨hre, him⟩
      have hmul : n * star d = (d * c) * star d := by rw [hc, Zsqrtd.norm_eq_mul_conj]; ring
      exact ⟨c, mul_right_cancel₀ (fun h0 ↦ hd0 (by simpa using congrArg star h0)) hmul⟩
    · subst hc
      have hnorm_le : d.norm.natAbs ≤ (d * c).norm.natAbs := by
        rw [Zsqrtd.norm_mul, Int.natAbs_mul]
        exact Nat.le_mul_of_pos_right _
          (Int.natAbs_pos.mpr (norm_pos.mpr (right_ne_zero_of_mul hn)).ne')
      have hhd (m : ℕ) (hm : m * m ≤ d.norm.natAbs) : m ≤ (d * c).norm.natAbs.sqrt :=
        Nat.le_sqrt.mpr (hm.trans hnorm_le)
      have hdvd := (Zsqrtd.intCast_dvd d.norm ((d * c) * star d)).mp
        ⟨c, by rw [mul_right_comm, Zsqrtd.norm_eq_mul_conj]⟩
      exact ⟨⟨abs_le_of_natAbs_le (hhd _ (by rw [natAbs_norm_eq]; exact Nat.le_add_right _ _)),
        abs_le_of_natAbs_le (hhd _ (by rw [natAbs_norm_eq]; exact Nat.le_add_left _ _))⟩,
        left_ne_zero_of_mul hn, hdvd.1, hdvd.2⟩

/-- Every Gaussian integer of nonzero norm $k$ divides $(k : \mathbb{Z}[i])$. -/
theorem normShellFinset_subset_divisorsOf {k : ℕ} (hk : k ≠ 0) :
    normShellFinset k ⊆ divisorsOf (k : GaussianInt) := fun n hn ↦ by
  rw [mem_divisorsOf]
  exact ⟨by exact_mod_cast hk, star n,
    by rw [← (by exact_mod_cast mem_normShellFinset.mp hn : (n.norm : GaussianInt) = k),
      Zsqrtd.norm_eq_mul_conj]⟩

/-- The Gaussian divisor-counting function $\tau_{\mathbb{Z}[i]}(n) =
\#\{d \in \mathbb{Z}[i] \mid d \mid n\}$. -/
def divisorCount (n : GaussianInt) : ℕ := (divisorsOf n).card

/-- Definitional formula for `GaussianInt.divisorCount`. -/
theorem divisorCount_def (n : GaussianInt) : divisorCount n = (divisorsOf n).card := by rfl

/-- By convention, `GaussianInt.divisorCount 0 = 0`. -/
@[simp, grind =] theorem divisorCount_zero : divisorCount 0 = 0 := by
  rw [divisorCount_def, show divisorsOf 0 = ∅ by ext d; simp, Finset.card_empty]

/-- The Gaussian divisor count of $1$ is $4$. -/
@[simp, grind =] theorem divisorCount_one : divisorCount 1 = 4 := by
  have h : divisorsOf 1 = unitFinset := by
    ext d; simp [mem_divisorsOf, mem_unitFinset_iff_isUnit, isUnit_iff_dvd_one]
  rw [divisorCount_def, h, card_unitFinset]

/-- Every nonzero Gaussian integer has a positive number of divisors. -/
theorem divisorCount_pos {n : GaussianInt} (hn : n ≠ 0) : 0 < divisorCount n := by
  rw [divisorCount_def, Finset.card_pos]; exact ⟨1, mem_divisorsOf.mpr ⟨hn, one_dvd n⟩⟩

section DivisorAndShellHelpers

open UniqueFactorizationMonoid

private lemma card_le_four_mul_card_image_associates [DecidableEq (Associates GaussianInt)]
    (S : Finset GaussianInt) : S.card ≤ 4 * (S.image Associates.mk).card := by
  rw [Finset.card_eq_sum_card_fiberwise (s := S) (t := S.image Associates.mk) (f := Associates.mk)
    (fun _ hx ↦ Finset.mem_image_of_mem _ hx), mul_comm 4, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun a ha ↦ ?_
  obtain ⟨x₀, _, hx₀⟩ := Finset.mem_image.mp ha
  have hsub : S.filter (fun x ↦ Associates.mk x = a) ⊆ unitFinset.image (· * x₀) := by
    intro x hx
    obtain ⟨u, rfl⟩ := Associates.mk_eq_mk_iff_associated.mp
      (hx₀.trans (Finset.mem_filter.mp hx).2.symm)
    exact Finset.mem_image.mpr ⟨(u : GaussianInt), mem_unitFinset_iff_isUnit.mpr u.isUnit,
      mul_comm _ x₀⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans card_unitFinset.le)

private noncomputable def assocNormHom : Associates GaussianInt →* ℕ where
  toFun := Quotient.lift (fun x : GaussianInt ↦ x.norm.natAbs)
    (fun _ _ h ↦ congrArg Int.natAbs (Zsqrtd.norm_eq_of_associated (by decide) h))
  map_one' := by rw [Associates.one_eq_mk_one]; rfl
  map_mul' a b := by
    obtain ⟨x, rfl⟩ := Associates.exists_rep a
    obtain ⟨y, rfl⟩ := Associates.exists_rep b
    change (x * y).norm.natAbs = x.norm.natAbs * y.norm.natAbs
    rw [Zsqrtd.norm_mul, Int.natAbs_mul]

private lemma assocNormHom_mk (x : GaussianInt) :
    assocNormHom (Associates.mk x) = x.norm.natAbs := rfl

private lemma assocNormHom_eq_zero_iff {a : Associates GaussianInt} :
    assocNormHom a = 0 ↔ a = 0 := by
  obtain ⟨x, rfl⟩ := Associates.exists_rep a
  change x.norm.natAbs = 0 ↔ Associates.mk x = 0
  rw [Int.natAbs_eq_zero, norm_eq_zero, Associates.mk_eq_zero]

private lemma two_le_assocNormHom_of_irreducible {p : Associates GaussianInt} (hp : Irreducible p) :
    2 ≤ assocNormHom p := by
  obtain ⟨x, rfl⟩ := Associates.exists_rep p
  have h0 : assocNormHom (Associates.mk x) ≠ 0 := mt assocNormHom_eq_zero_iff.mp hp.ne_zero
  have h1 : assocNormHom (Associates.mk x) ≠ 1 := fun h ↦ by
    have hx1 : x.norm = 1 := by have := x.norm_nonneg; change x.norm.natAbs = 1 at h; omega
    exact hp.not_isUnit (Associates.mk_eq_one.mpr
      ((Zsqrtd.norm_eq_one_iff' (by decide) x).mp hx1) ▸ isUnit_one)
  omega

private lemma exists_nat_prime_dvd_of_irreducible {p : Associates GaussianInt}
    (hp : Irreducible p) : ∀ N : ℕ, N ≠ 0 → p ∣ Associates.mk (N : GaussianInt) →
      ∃ q : ℕ, q.Prime ∧ (assocNormHom p = q ∨ assocNormHom p = q ^ 2) ∧
        p ∣ Associates.mk (q : GaussianInt) := by
  intro N; induction N using Nat.strong_induction_on with | ind N ih =>
    intro hN hdvd
    rcases lt_or_ge N 2 with _ | _
    · obtain rfl : N = 1 := by omega
      exact absurd (isUnit_of_dvd_one (by simpa using hdvd)) hp.not_isUnit
    · let q := N.minFac
      have hq_prime := Nat.minFac_prime (by omega : N ≠ 1)
      have hq_dvd := Nat.minFac_dvd N
      rw [← Nat.mul_div_cancel' hq_dvd, Nat.cast_mul, ← Associates.mk_mul_mk] at hdvd
      rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp).dvd_or_dvd hdvd with
        hq | hrest
      · refine ⟨q, hq_prime, ?_, hq⟩
        have hndvd : assocNormHom p ∣ q ^ 2 := by
          simpa [assocNormHom_mk, Zsqrtd.norm_natCast, Int.natAbs_mul, ← sq] using
            map_dvd assocNormHom hq
        obtain ⟨k, _, hpk⟩ := (Nat.dvd_prime_pow hq_prime).mp hndvd
        have hp2 := two_le_assocNormHom_of_irreducible hp
        have hk0 : k ≠ 0 := by rintro rfl; rw [pow_zero] at hpk; omega
        rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
        · exact Or.inl (by simpa using hpk)
        · exact Or.inr hpk
      · exact ih (N / q) (Nat.div_lt_self (Nat.pos_of_ne_zero hN) hq_prime.one_lt)
          (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hq_dvd) hq_prime.pos).ne' hrest

private lemma irreducible_associate_norm_minFac {p : Associates GaussianInt} (hp : Irreducible p) :
    let q := (assocNormHom p).minFac
    q.Prime ∧ (assocNormHom p = q ∨ assocNormHom p = q ^ 2) ∧
      p ∣ Associates.mk (q : GaussianInt) := by
  obtain ⟨x, rfl⟩ := Associates.exists_rep p
  have hnorm_dvd : Associates.mk x ∣
      Associates.mk ((assocNormHom (Associates.mk x) : ℕ) : GaussianInt) :=
    Associates.mk_dvd_mk.mpr ⟨star x, by
      rw [assocNormHom_mk, ← Zsqrtd.norm_eq_mul_conj, ← Int.cast_natCast (R := GaussianInt),
        Int.natAbs_of_nonneg (GaussianInt.norm_nonneg x)]⟩
  obtain ⟨q, hq_prime, hq_norm, hq_dvd⟩ := exists_nat_prime_dvd_of_irreducible hp
    (assocNormHom (Associates.mk x))
    (by have := two_le_assocNormHom_of_irreducible hp; omega) hnorm_dvd
  rw [show (assocNormHom (Associates.mk x)).minFac = q by
    rcases hq_norm with h | h <;> rw [h]
    · exact hq_prime.minFac_eq
    · exact Nat.Prime.pow_minFac hq_prime (by decide : 2 ≠ 0)]
  exact ⟨hq_prime, hq_norm, hq_dvd⟩

private noncomputable def assocFiber [DecidableEq (Associates GaussianInt)]
    (a : Associates GaussianInt) (q : ℕ) : Finset (Associates GaussianInt) :=
  (factors a).toFinset.filter fun p ↦ (assocNormHom p).minFac = q

private noncomputable def assocWeight (q : ℕ) (p : Associates GaussianInt) : ℕ :=
  if assocNormHom p = q then 1 else 2

private noncomputable def weightedCountSum [DecidableEq (Associates GaussianInt)]
    (F : Finset (Associates GaussianInt)) (q : ℕ) (b : Associates GaussianInt) : ℕ :=
  ∑ p ∈ F, assocWeight q p * (factors b).count p

private lemma assocNormHom_pow_eq {p : Associates GaussianInt} (hp : Irreducible p)
    (q c : ℕ) (hq : (assocNormHom p).minFac = q) :
    assocNormHom p ^ c = q ^ (assocWeight q p * c) := by
  have hmin := irreducible_associate_norm_minFac hp; rw [hq] at hmin
  rcases hmin.2.1 with h1 | h2
  · simp [assocWeight, h1]
  · have hne : q ^ 2 ≠ q := by nlinarith [hmin.1.two_le]
    simp [assocWeight, h2, hne, pow_mul]

private lemma minFac_mem_primeFactors [DecidableEq (Associates GaussianInt)]
    {x p : Associates GaussianInt} (hx : x ≠ 0) (hp : p ∈ (factors x).toFinset) :
    (assocNormHom p).minFac ∈ (assocNormHom x).primeFactors := by
  have hmin := irreducible_associate_norm_minFac
    (irreducible_of_factor p (Multiset.mem_toFinset.mp hp))
  refine Nat.mem_primeFactors.mpr ⟨hmin.1, ?_, mt assocNormHom_eq_zero_iff.mp hx⟩
  exact (Nat.minFac_dvd _).trans (map_dvd assocNormHom ((Multiset.dvd_prod
    (Multiset.mem_toFinset.mp hp)).trans (associated_iff_eq.mp (factors_prod hx)).dvd))

private lemma eq_of_le_of_prod_pow_eq {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime)
    {f g : ℕ → ℕ} (hle : ∀ q ∈ S, f q ≤ g q)
    (hprod : ∏ q ∈ S, q ^ f q = ∏ q ∈ S, q ^ g q) : ∀ q ∈ S, f q = g q := by
  intro q hq; by_contra hne
  have hlt := Nat.pow_lt_pow_right (hS q hq).one_lt (lt_of_le_of_ne (hle q hq) hne)
  have hle_rest : ∏ r ∈ S.erase q, r ^ f r ≤ ∏ r ∈ S.erase q, r ^ g r :=
    Finset.prod_le_prod fun r hr ↦ Nat.pow_le_pow_right
      (hS r (Finset.mem_of_mem_erase hr)).pos (hle r (Finset.mem_of_mem_erase hr))
  rw [← Finset.mul_prod_erase S _ hq, ← Finset.mul_prod_erase S _ hq] at hprod
  exact ((Nat.mul_le_mul_left _ hle_rest).trans_lt (Nat.mul_lt_mul_of_pos_right hlt
    (Finset.prod_pos fun r hr ↦ pow_pos (hS r (Finset.mem_of_mem_erase hr)).pos _))).ne hprod

private lemma pow_sum_dvd_assocNormHom [DecidableEq (Associates GaussianInt)]
    {b : Associates GaussianInt} (hb : b ≠ 0) (F : Finset (Associates GaussianInt))
    (hF : ∀ p ∈ F, Irreducible p) (q : ℕ) (hFq : ∀ p ∈ F, (assocNormHom p).minFac = q) :
    q ^ weightedCountSum F q b ∣ assocNormHom b := by
  have hnorm_prod :
      assocNormHom (∏ p ∈ F, p ^ (factors b).count p) = q ^ weightedCountSum F q b := by
    rw [map_prod, weightedCountSum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun p hp ↦
      (map_pow _ _ _).trans (assocNormHom_pow_eq (hF p hp) q _ (hFq p hp))
  have hsub : ∏ p ∈ F, p ^ (factors b).count p =
      ∏ p ∈ F ∩ (factors b).toFinset, p ^ (factors b).count p :=
    (Finset.prod_subset Finset.inter_subset_left fun p hp hpI ↦ by
      rw [Multiset.count_eq_zero.mpr fun h ↦
        hpI (Finset.mem_inter.mpr ⟨hp, Multiset.mem_toFinset.mpr h⟩), pow_zero]).symm
  rw [← hnorm_prod, hsub]
  exact map_dvd assocNormHom ((Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_right).trans
    (associated_iff_eq.mp (factors_pow_count_prod hb)).dvd)

private lemma count_le_weightedCountSum [DecidableEq (Associates GaussianInt)]
    (b : Associates GaussianInt) (F : Finset (Associates GaussianInt))
    (q : ℕ) {p : Associates GaussianInt} (hp : p ∈ F) :
    (factors b).count p ≤ weightedCountSum F q b :=
  (by simp only [assocWeight]; split_ifs <;> omega :
    (factors b).count p ≤ assocWeight q p * (factors b).count p).trans (Finset.single_le_sum
      (f := fun r ↦ assocWeight q r * (factors b).count r) (fun _ _ ↦ Nat.zero_le _) hp)

private lemma card_filter_minFac_le_two (F : Finset (Associates GaussianInt))
    (hF : ∀ p ∈ F, Irreducible p) (q : ℕ) (hq : q.Prime)
    (hFq : ∀ p ∈ F, (assocNormHom p).minFac = q) : F.card ≤ 2 := by
  have hprod_dvd : (∏ p ∈ F, p) ∣ Associates.mk (q : GaussianInt) := Finset.prod_primes_dvd _
    (fun p hp ↦ UniqueFactorizationMonoid.irreducible_iff_prime.mp (hF p hp))
    fun p hp ↦ (hFq p hp ▸ irreducible_associate_norm_minFac (hF p hp)).2.2
  have hprod_norm : q ^ F.card ≤ assocNormHom (∏ p ∈ F, p) := by
    rw [map_prod, ← Finset.prod_const]
    refine Finset.prod_le_prod fun p hp ↦ ?_
    rcases (hFq p hp ▸ irreducible_associate_norm_minFac (hF p hp)).2.1 with h1 | h2
    · rw [h1]
    · rw [h2]; exact Nat.le_self_pow (by decide) q
  exact (Nat.pow_le_pow_iff_right hq.one_lt).mp (hprod_norm.trans (Nat.le_of_dvd (pow_pos hq.pos 2)
    (by simpa [assocNormHom_mk, Zsqrtd.norm_natCast, Int.natAbs_mul, ← sq] using
      map_dvd assocNormHom hprod_dvd)))

private lemma factors_le_of_dvd {a b : Associates GaussianInt} (ha : a ≠ 0) (hb : b ∣ a) :
    factors b ≤ factors a := by
  rwa [← Associates.prod_le_prod_iff_le (fun _ ↦ irreducible_of_factor _)
      (fun _ ↦ irreducible_of_factor _),
    associated_iff_eq.mp (factors_prod (ne_zero_of_dvd_ne_zero ha hb)),
    associated_iff_eq.mp (factors_prod ha)]

private lemma eq_of_factors_count_eq_on_fibers [DecidableEq (Associates GaussianInt)]
    {a b₁ b₂ : Associates GaussianInt} (ha : a ≠ 0) (hb₁ : b₁ ∣ a) (hb₂ : b₂ ∣ a)
    (hcount : ∀ q ∈ (assocNormHom a).primeFactors,
      ∀ p ∈ assocFiber a q, (factors b₁).count p = (factors b₂).count p) : b₁ = b₂ := by
  have hb₁0 := ne_zero_of_dvd_ne_zero ha hb₁; have hb₂0 := ne_zero_of_dvd_ne_zero ha hb₂
  have hfac_eq : factors b₁ = factors b₂ := by
    ext p; by_cases hp : p ∈ (factors a).toFinset
    · exact hcount _ (minFac_mem_primeFactors ha hp) p (Finset.mem_filter.mpr ⟨hp, rfl⟩)
    · have hc_eq {b} (hb : b ∣ a) : (factors b).count p = 0 := Nat.eq_zero_of_le_zero
        ((Multiset.count_le_of_le p (factors_le_of_dvd ha hb)).trans_eq
          (Multiset.count_eq_zero.mpr fun h ↦ hp (Multiset.mem_toFinset.mpr h)))
      exact (hc_eq hb₁).trans (hc_eq hb₂).symm
  rw [← associated_iff_eq.mp (factors_prod hb₁0), hfac_eq,
    associated_iff_eq.mp (factors_prod hb₂0)]

private lemma assocNormHom_eq_prod_primeFactors [DecidableEq (Associates GaussianInt)]
    {b : Associates GaussianInt} (hb : b ≠ 0) : assocNormHom b =
      ∏ q ∈ (assocNormHom b).primeFactors, q ^ weightedCountSum (assocFiber b q) q b := by
  conv_lhs => rw [← associated_iff_eq.mp (factors_pow_count_prod hb)]
  rw [map_prod, Finset.prod_congr rfl (fun p _ ↦ map_pow _ _ _),
    ← Finset.prod_fiberwise_of_maps_to (fun _ hp ↦ minFac_mem_primeFactors hb hp)]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [weightedCountSum, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun p hp ↦ assocNormHom_pow_eq (irreducible_of_factor p
    (Multiset.mem_toFinset.mp (Finset.filter_subset _ _ hp))) q _ (Finset.mem_filter.mp hp).2

end DivisorAndShellHelpers

/-- For every nonzero $k \in \mathbb{N}$, the number of Gaussian integers of norm $k$ satisfies
$r_2(k) \le 4\,\tau(k)$. -/
theorem card_normShellFinset_le_four_mul_divisors {k : ℕ} (hk : k ≠ 0) :
    (normShellFinset k).card ≤ 4 * (Nat.divisors k).card := by
  classical
  let a := Associates.mk (k : GaussianInt)
  have ha : a ≠ 0 := by simpa [a, Associates.mk_eq_zero, Nat.cast_eq_zero] using hk
  let img := (normShellFinset k).image Associates.mk
  let P := assocFiber a
  have hP_irr q p (hp : p ∈ P q) : Irreducible p :=
    UniqueFactorizationMonoid.irreducible_of_factor p
      (Multiset.mem_toFinset.mp (Finset.filter_subset _ _ hp))
  have hb_props {b} (hb : b ∈ img) : b ∣ a ∧ assocNormHom b = k := by
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨Associates.mk_dvd_mk.mpr (mem_divisorsOf.mp
        (normShellFinset_subset_divisorsOf hk hn)).2,
      Int.ofNat.inj ((Int.natAbs_of_nonneg n.norm_nonneg).trans (mem_normShellFinset.mp hn))⟩
  have he_le {b} (hb : b ∈ img) : ∀ q' ∈ k.primeFactors,
      weightedCountSum (P q') q' b ≤ k.factorization q' := fun q' hq' ↦ by
    obtain ⟨hb_dvd_a, hbn⟩ := hb_props hb
    exact ((Nat.prime_of_mem_primeFactors hq').pow_dvd_iff_le_factorization hk).mp (hbn ▸
      pow_sum_dvd_assocNormHom (ne_zero_of_dvd_ne_zero ha hb_dvd_a) (P q') (hP_irr q') q'
        fun p hp ↦ (Finset.mem_filter.mp hp).2)
  let φ : img → ∀ q : k.primeFactors, Fin (k.factorization q.val + 1) := fun ⟨b, hb⟩ q ↦
    ⟨if h1 : (P q.val).Nonempty then
        (UniqueFactorizationMonoid.factors b).count h1.choose else 0, by
      split_ifs with h1
      · exact Nat.lt_succ_of_le
          ((count_le_weightedCountSum b (P q.val) q.val h1.choose_spec).trans
              (he_le hb q.val q.property))
      · exact Nat.succ_pos _⟩
  have hsum_eq : ∀ b ∈ img, ∀ q ∈ k.primeFactors,
      weightedCountSum (P q) q b = k.factorization q := fun b hb ↦ by
    obtain ⟨hb_dvd_a, hbn⟩ := hb_props hb
    refine eq_of_le_of_prod_pow_eq (fun q' hq' ↦ Nat.prime_of_mem_primeFactors hq') (he_le hb) ?_
    refine Eq.trans ?_ (hbn.trans (Nat.prod_primeFactors_pow_factorization hk))
    rw [assocNormHom_eq_prod_primeFactors (ne_zero_of_dvd_ne_zero ha hb_dvd_a), hbn]
    refine Finset.prod_congr rfl fun q' _ ↦ congrArg (q' ^ ·) (Finset.sum_subset
      (Finset.filter_subset_filter _ fun p hp ↦ Multiset.mem_toFinset.mpr
        (Multiset.mem_of_le (factors_le_of_dvd ha hb_dvd_a) (Multiset.mem_toFinset.mp hp)))
      fun p hpP hp_not ↦ mul_eq_zero_of_right _ (Multiset.count_eq_zero.mpr fun hmem ↦
        hp_not (Finset.mem_filter.mpr
          ⟨Multiset.mem_toFinset.mpr hmem, (Finset.mem_filter.mp hpP).2⟩))).symm
  have hφ_inj : Function.Injective φ := by
    rintro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ heq
    have hprime_eq : (assocNormHom a).primeFactors = k.primeFactors := by
      simpa [a, assocNormHom_mk, Zsqrtd.norm_natCast, Int.natAbs_mul, ← sq] using
        Nat.primeFactors_pow k two_ne_zero
    refine Subtype.ext (eq_of_factors_count_eq_on_fibers ha
      (hb_props hb₁).1 (hb_props hb₂).1 fun q hq p hp ↦ ?_)
    rw [hprime_eq] at hq
    have h1 : (P q).Nonempty := ⟨p, hp⟩
    have h0_eq : (UniqueFactorizationMonoid.factors b₁).count h1.choose =
        (UniqueFactorizationMonoid.factors b₂).count h1.choose := by
      simpa [φ, h1] using congrArg Fin.val (congrFun heq ⟨q, hq⟩)
    by_cases hp1 : p = h1.choose
    · exact hp1 ▸ h0_eq
    · have hp_er : p ∈ (P q).erase h1.choose := Finset.mem_erase.mpr ⟨hp1, hp⟩
      have hcard_er : ((P q).erase h1.choose).card ≤ 1 := by
        have := card_filter_minFac_le_two (P q) (hP_irr q) q
          (Nat.prime_of_mem_primeFactors hq) fun r hr ↦ (Finset.mem_filter.mp hr).2
        have := Finset.card_erase_add_one h1.choose_spec; omega
      have h_er : (P q).erase h1.choose = {p} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hp_er, fun r hr ↦ Finset.card_le_one.mp hcard_er r hr p hp_er⟩
      have hs1 := hsum_eq b₁ hb₁ q hq; have hs2 := hsum_eq b₂ hb₂ q hq
      simp only [weightedCountSum] at hs1 hs2
      rw [← Finset.add_sum_erase _ _ h1.choose_spec, h_er, Finset.sum_singleton, h0_eq] at hs1
      rw [← Finset.add_sum_erase _ _ h1.choose_spec, h_er, Finset.sum_singleton] at hs2
      have hpos : 0 < assocWeight q p := by simp only [assocWeight]; split_ifs <;> omega
      exact Nat.eq_of_mul_eq_mul_left hpos (Nat.add_left_cancel (hs1.trans hs2.symm))
  have himg_le : img.card ≤ (Nat.divisors k).card := by
    rw [← Fintype.card_coe img, Nat.card_divisors hk,
      ← Finset.prod_coe_sort k.primeFactors (fun q ↦ k.factorization q + 1)]
    simpa only [Fintype.card_pi, Fintype.card_fin] using Fintype.card_le_of_injective φ hφ_inj
  exact (card_le_four_mul_card_image_associates (normShellFinset k)).trans
    (Nat.mul_le_mul_left 4 himg_le)

/-- The Gaussian divisor count of a nonzero $n \in \mathbb{Z}[i]$ satisfies
$\tau_{\mathbb{Z}[i]}(n) \le 4\,\tau(\mathrm{Nm}(n))^2$. -/
theorem divisorCount_le_four_mul_sq {n : GaussianInt} (hn : n ≠ 0) :
    divisorCount n ≤ 4 * (Nat.divisors n.norm.natAbs).card ^ 2 := by
  have hn_norm : n.norm.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (mt norm_eq_zero.mp hn)
  have hsub : divisorsOf n ⊆ (Nat.divisors n.norm.natAbs).biUnion normShellFinset := by
    intro d hd; obtain ⟨_, c, hc⟩ := mem_divisorsOf.mp hd
    exact Finset.mem_biUnion.mpr ⟨d.norm.natAbs, Nat.mem_divisors.mpr
      ⟨by rw [hc, Zsqrtd.norm_mul, Int.natAbs_mul]; exact dvd_mul_right _ _, hn_norm⟩,
      mem_normShellFinset.mpr (Int.natAbs_of_nonneg (GaussianInt.norm_nonneg d)).symm⟩
  calc divisorCount n
      ≤ ((Nat.divisors n.norm.natAbs).biUnion normShellFinset).card := Finset.card_le_card hsub
    _ ≤ ∑ k ∈ Nat.divisors n.norm.natAbs, (normShellFinset k).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ Nat.divisors n.norm.natAbs, 4 * (Nat.divisors n.norm.natAbs).card :=
        Finset.sum_le_sum fun k hk ↦ (card_normShellFinset_le_four_mul_divisors
          (ne_zero_of_dvd_ne_zero hn_norm (Nat.mem_divisors.mp hk).1)).trans
          (Nat.mul_le_mul_left 4 (Finset.card_le_card
            (Nat.divisors_subset_of_dvd hn_norm (Nat.mem_divisors.mp hk).1)))
    _ = 4 * (Nat.divisors n.norm.natAbs).card ^ 2 := by rw [Finset.sum_const, smul_eq_mul, sq]; ring

/-- For every $\varepsilon > 0$, there exists $C > 0$ such that every nonzero Gaussian integer $n$
satisfies $\tau_{\mathbb{Z}[i]}(n) \le C\,\mathrm{Nm}(n)^\varepsilon$. -/
theorem exists_divisorCount_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ n : GaussianInt, n ≠ 0 →
      (divisorCount n : ℝ) ≤ C * (n.norm : ℝ) ^ ε := by
  obtain ⟨C₁, hC₁, hbound⟩ := TauCeti.exists_pos_card_divisors_le_rpow (half_pos hε)
  refine ⟨4 * C₁ ^ 2, by positivity, fun n hn ↦ ?_⟩
  have hsq : ((Nat.divisors n.norm.natAbs).card : ℝ) ^ 2 ≤
      (C₁ * (n.norm : ℝ) ^ (ε / 2)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _)
    (by simpa [GaussianInt.natCast_natAbs_norm n] using hbound n.norm.natAbs) 2
  have hrpow : ((n.norm : ℝ) ^ (ε / 2)) ^ 2 = (n.norm : ℝ) ^ ε := by
    rw [← Real.rpow_natCast ((n.norm : ℝ) ^ (ε / 2)) 2,
      ← Real.rpow_mul (by exact_mod_cast n.norm_nonneg), Nat.cast_ofNat,
      div_mul_cancel₀ ε two_ne_zero]
  calc (divisorCount n : ℝ)
      ≤ 4 * ((Nat.divisors n.norm.natAbs).card : ℝ) ^ 2 := by
          exact_mod_cast divisorCount_le_four_mul_sq hn
    _ ≤ 4 * (C₁ * (n.norm : ℝ) ^ (ε / 2)) ^ 2 := by gcongr
    _ = 4 * C₁ ^ 2 * (n.norm : ℝ) ^ ε := by rw [mul_pow, mul_assoc, hrpow]

/-! ### Unconditional Prime Number Theorem for Gaussian integers -/

/-- The finite set of Gaussian primes $p \in \mathbb{Z}[i]$ with $\mathrm{Nm}(p) \le x$. -/
noncomputable def primeFinset (x : ℝ) : Finset GaussianInt := by
  classical exact (normBallFinset x).filter Prime

/-- The Gaussian prime-counting function $\pi_{\mathbb{Z}[i]}(x)$. -/
noncomputable def primeCount (x : ℝ) : ℕ := (primeFinset x).card

/-- The finite set of Gaussian primes in the dyadic shell $x / 2 < \mathrm{Nm}(p) \le x$. -/
noncomputable def dyadicPrimeFinset (x : ℝ) : Finset GaussianInt := by
  classical exact (normIocFinset (x / 2) x).filter Prime

/-- The dyadic Gaussian prime count $\pi_{\mathbb{Z}[i]}(x) - \pi_{\mathbb{Z}[i]}(x / 2)$. -/
noncomputable def dyadicPrimeCount (x : ℝ) : ℕ := (dyadicPrimeFinset x).card

/-- Membership characterization for `GaussianInt.primeFinset`. -/
@[simp, grind =] theorem mem_primeFinset {x : ℝ} {p : GaussianInt} :
    p ∈ primeFinset x ↔ (p.norm : ℝ) ≤ x ∧ Prime p := by classical simp [primeFinset]

/-- Definitional formula for `GaussianInt.primeCount`. -/
theorem primeCount_def (x : ℝ) : primeCount x = (primeFinset x).card := by rfl

/-- Membership characterization for `GaussianInt.dyadicPrimeFinset`. -/
@[simp, grind =] theorem mem_dyadicPrimeFinset {x : ℝ} {p : GaussianInt} :
    p ∈ dyadicPrimeFinset x ↔ x / 2 < (p.norm : ℝ) ∧ (p.norm : ℝ) ≤ x ∧ Prime p := by
  classical simp [dyadicPrimeFinset, and_assoc]

/-- Definitional formula for `GaussianInt.dyadicPrimeCount`. -/
theorem dyadicPrimeCount_def (x : ℝ) : dyadicPrimeCount x = (dyadicPrimeFinset x).card := by rfl

/-- `GaussianInt.primeFinset x` is empty when $x < 2$. -/
theorem primeFinset_eq_empty_of_lt_two {x : ℝ} (hx : x < 2) : primeFinset x = ∅ := by
  ext p; simp only [mem_primeFinset, Finset.notMem_empty, iff_false, not_and]
  intro hpx hp; have h2 : (2 : ℝ) ≤ p.norm := by exact_mod_cast two_le_norm_of_prime hp
  linarith

/-- `GaussianInt.primeCount x = 0` when $x < 2$. -/
theorem primeCount_eq_zero_of_lt_two {x : ℝ} (hx : x < 2) : primeCount x = 0 := by
  rw [primeCount_def, primeFinset_eq_empty_of_lt_two hx, Finset.card_empty]

/-- Monotonicity of `GaussianInt.primeFinset`. -/
theorem primeFinset_mono : Monotone primeFinset := fun _ _ hab _ hp ↦
  mem_primeFinset.mpr ⟨(mem_primeFinset.mp hp).1.trans hab, (mem_primeFinset.mp hp).2⟩

/-- Monotonicity of `GaussianInt.primeCount`. -/
theorem primeCount_mono : Monotone primeCount :=
  fun _ _ h ↦ Finset.card_le_card (primeFinset_mono h)

/-- `GaussianInt.dyadicPrimeFinset x` equals `primeFinset x \ primeFinset (x / 2)`. -/
theorem dyadicPrimeFinset_eq_sdiff (x : ℝ) :
    dyadicPrimeFinset x = primeFinset x \ primeFinset (x / 2) := by
  ext p; simp only [mem_dyadicPrimeFinset, Finset.mem_sdiff, mem_primeFinset, not_and]
  exact ⟨fun ⟨h1, h2, hp⟩ ↦ ⟨⟨h2, hp⟩, fun hle _ ↦ h1.not_ge hle⟩,
    fun ⟨⟨h2, hp⟩, hnot⟩ ↦ ⟨lt_of_not_ge fun hle ↦ hnot hle hp, h2, hp⟩⟩

/-- `GaussianInt.dyadicPrimeCount x = primeCount x - primeCount (x / 2)` for all
$x \in \mathbb{R}$. -/
theorem dyadicPrimeCount_eq_sub (x : ℝ) :
    dyadicPrimeCount x = primeCount x - primeCount (x / 2) := by
  rw [dyadicPrimeCount_def, primeCount_def, primeCount_def, dyadicPrimeFinset_eq_sdiff]
  refine Finset.card_sdiff_of_subset ?_
  by_cases hx : 0 ≤ x
  · exact primeFinset_mono (by linarith)
  · rw [primeFinset_eq_empty_of_lt_two (by linarith)]; exact Finset.empty_subset _

/-- Non-vacuity witness: $1 + i$ is a Gaussian prime in `primeFinset 2`. -/
theorem one_add_i_mem_primeFinset_two : (⟨1, 1⟩ : GaussianInt) ∈ primeFinset 2 := by
  have hirr : Irreducible (⟨1, 1⟩ : GaussianInt) := by
    refine ⟨fun hu ↦ absurd ((Zsqrtd.norm_eq_one_iff' (by decide) _).mpr hu) (by decide),
      fun a b hab ↦ ?_⟩
    have hnorm : a.norm * b.norm = 2 := by rw [← Zsqrtd.norm_mul, ← hab]; decide
    have ha0 := GaussianInt.norm_nonneg a; have hb0 := GaussianInt.norm_nonneg b
    have hor : a.norm = 1 ∨ b.norm = 1 := by
      by_contra! h
      have ha2 : 2 ≤ a.norm := by have : a.norm ≠ 0 := (fun h0 ↦ by simp [h0] at hnorm); omega
      have hb2 : 2 ≤ b.norm := by have : b.norm ≠ 0 := (fun h0 ↦ by simp [h0] at hnorm); omega
      nlinarith
    exact hor.elim (fun h ↦ Or.inl ((Zsqrtd.norm_eq_one_iff' (by decide) a).mp h))
      fun h ↦ Or.inr ((Zsqrtd.norm_eq_one_iff' (by decide) b).mp h)
  exact mem_primeFinset.mpr ⟨by norm_num [Zsqrtd.norm],
    UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr⟩

private lemma eq_re_add_im_mul_I (z : GaussianInt) :
    z = (z.re : GaussianInt) + (z.im : GaussianInt) * ⟨0, 1⟩ := by ext <;> simp

/-- Explicit ring isomorphism $\mathbb{Z}[i] \simeq+* \mathcal{O}_{\mathbb{Q}(\zeta_4)}$. -/
noncomputable def gaussianIntEquivCyclotomicFour :
    GaussianInt ≃+* NumberField.RingOfIntegers (CyclotomicField 4 ℚ) := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  let hζ := IsCyclotomicExtension.zeta_spec 4 ℚ (CyclotomicField 4 ℚ)
  let i₀ : NumberField.RingOfIntegers (CyclotomicField 4 ℚ) := hζ.toInteger
  have hi₀ : i₀ * i₀ = (-1 : ℤ) := by
    rw [← sq, hζ.toInteger_isPrimitiveRoot.sq_eq_neg_one]; simp
  let toRing : GaussianInt →+* NumberField.RingOfIntegers (CyclotomicField 4 ℚ) :=
    Zsqrtd.lift ⟨i₀, hi₀⟩
  have hmap : ∀ z : GaussianInt,
      toRing z = (z.re : NumberField.RingOfIntegers (CyclotomicField 4 ℚ)) + z.im * i₀ :=
    fun z ↦ by conv_lhs => rw [eq_re_add_im_mul_I z]; simp [toRing, i₀]
  refine RingEquiv.ofBijective toRing ⟨fun z₁ z₂ h ↦ ?_, fun x ↦ ?_⟩
  · have hsub : toRing (z₁ - z₂) = 0 := by rw [map_sub, h, sub_self]
    rw [hmap] at hsub
    have hnorm := congrArg (Algebra.norm ℤ) hsub
    rw [Algebra.norm_zero, hζ.norm_intCast_add_intCast_mul_toInteger_of_four] at hnorm
    exact sub_eq_zero.mp (Zsqrtd.ext
      (by rw [re_zero]; nlinarith [sq_nonneg (z₁ - z₂).im])
      (by rw [im_zero]; nlinarith [sq_nonneg (z₁ - z₂).re]))
  · obtain ⟨a, b, hab⟩ := hζ.exists_intCast_add_intCast_mul_toInteger_eq (by decide) x
    exact ⟨⟨a, b⟩, by rw [hmap]; simpa [i₀] using hab⟩

/-- `GaussianInt.gaussianIntEquivCyclotomicFour` preserves the algebraic norm over $\mathbb{Z}$. -/
theorem algebraNorm_gaussianIntEquivCyclotomicFour (z : GaussianInt) :
    Algebra.norm ℤ (gaussianIntEquivCyclotomicFour z) = z.norm := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  let hζ := IsCyclotomicExtension.zeta_spec 4 ℚ (CyclotomicField 4 ℚ)
  have hi₀ : gaussianIntEquivCyclotomicFour ⟨0, 1⟩ = hζ.toInteger := by
    change Zsqrtd.lift ⟨hζ.toInteger, _⟩ ⟨0, 1⟩ = hζ.toInteger; simp
  calc Algebra.norm ℤ (gaussianIntEquivCyclotomicFour z)
      = Algebra.norm ℤ ((z.re : NumberField.RingOfIntegers (CyclotomicField 4 ℚ)) +
          z.im * hζ.toInteger) := by
          conv_lhs => rw [eq_re_add_im_mul_I z, map_add, map_mul, map_intCast, map_intCast, hi₀]
    _ = z.re ^ 2 + z.im ^ 2 := hζ.norm_intCast_add_intCast_mul_toInteger_of_four z.re z.im
    _ = z.norm := (norm_eq_sq_add_sq z).symm

/-- Exact counting bridge identifying $\pi_{\mathbb{Z}[i]}(x)$ with
$4\,\pi_{\mathbb{Q}(\zeta_4)}(x)$. -/
theorem primeCount_eq_four_mul_tauCeti_primeCount (x : ℝ) :
    (primeCount x : ℝ) = 4 * TauCeti.primeCount (CyclotomicField 4 ℚ) Set.univ x := by
  classical
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  let e := gaussianIntEquivCyclotomicFour
  have hpir := TauCeti.isPrincipalIdealRing_ringOfIntegers_four (CyclotomicField 4 ℚ)
  let gen : IsDedekindDomain.HeightOneSpectrum
      (NumberField.RingOfIntegers (CyclotomicField 4 ℚ)) → GaussianInt :=
    fun v ↦ e.symm (Submodule.IsPrincipal.generator v.asIdeal)
  have hspan (v) : Ideal.span {e (gen v)} = v.asIdeal := by
    simp only [gen, RingEquiv.apply_symm_apply, Ideal.span_singleton_generator]
  have hprime_gen (v) : Prime (gen v) := by
    have hne : e (gen v) ≠ 0 := fun h0 ↦ v.ne_bot ((hspan v).symm.trans (by simp [h0]))
    exact (MulEquiv.prime_iff e).mp
      ((Ideal.span_singleton_prime hne).mp ((hspan v).symm ▸ v.isPrime))
  have hnorm_gen (v) : (gen v).norm = (Ideal.absNorm v.asIdeal : ℤ) := by
    rw [← hspan v, NumberField.RingOfIntegers.natCast_absNorm_span_singleton_of_four,
      algebraNorm_gaussianIntEquivCyclotomicFour]
  have hbi : primeFinset x = (TauCeti.primesLE (CyclotomicField 4 ℚ) x).biUnion
      fun v ↦ unitFinset.image (· * gen v) := by
    ext p
    simp only [mem_primeFinset, Finset.mem_biUnion, Finset.mem_image,
      TauCeti.mem_normLE, mem_unitFinset_iff_isUnit]
    constructor
    · rintro ⟨hpx, hp⟩
      have hp_e : Prime (e p) := (MulEquiv.prime_iff e).mpr hp
      let v : IsDedekindDomain.HeightOneSpectrum
          (NumberField.RingOfIntegers (CyclotomicField 4 ℚ)) :=
        ⟨Ideal.span {e p}, (Ideal.span_singleton_prime hp_e.ne_zero).mpr hp_e,
          mt Ideal.span_singleton_eq_bot.mp hp_e.ne_zero⟩
      have hv_norm : (Ideal.absNorm v.asIdeal : ℝ) ≤ x := by
        have h1 : (Ideal.absNorm (Ideal.span {e p}) : ℤ) = p.norm := by
          rw [NumberField.RingOfIntegers.natCast_absNorm_span_singleton_of_four,
            algebraNorm_gaussianIntEquivCyclotomicFour]
        exact (show (Ideal.absNorm v.asIdeal : ℝ) = p.norm by exact_mod_cast h1) ▸ hpx
      obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp (hspan v)
      obtain ⟨u', hu'⟩ : Associated (gen v) p :=
        ⟨Units.map e.symm.toMonoidHom u, by simpa using congrArg e.symm hu⟩
      exact ⟨v, hv_norm, (u' : GaussianInt), u'.isUnit, by rw [mul_comm, hu']⟩
    · rintro ⟨v, hvx, u, hu, rfl⟩
      have h1 : u.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by decide) u).mpr hu
      have hnu : ((u * gen v).norm : ℝ) = (Ideal.absNorm v.asIdeal : ℝ) := by
        exact_mod_cast (by rw [Zsqrtd.norm_mul, h1, one_mul]; exact hnorm_gen v :
          (u * gen v).norm = (Ideal.absNorm v.asIdeal : ℤ))
      exact ⟨hnu ▸ hvx, (associated_unit_mul_left _ _ hu).prime_iff.mpr (hprime_gen v)⟩
  have hdisj : Set.PairwiseDisjoint (TauCeti.primesLE (CyclotomicField 4 ℚ) x : Set _)
      fun v ↦ unitFinset.image (· * gen v) := by
    intro v₁ _ v₂ _ hne; refine Finset.disjoint_left.mpr fun z hz1 hz2 ↦ hne ?_
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨u₂, hu₂, hzeq⟩ := Finset.mem_image.mp hz2
    have hassoc : Associated (gen v₁) (gen v₂) :=
      (associated_unit_mul_left _ u₁ (mem_unitFinset_iff_isUnit.mp hu₁)).symm.trans
        (hzeq ▸ associated_unit_mul_left _ u₂ (mem_unitFinset_iff_isUnit.mp hu₂))
    exact IsDedekindDomain.HeightOneSpectrum.ext (by
      rw [← hspan v₁, ← hspan v₂, Ideal.span_singleton_eq_span_singleton]
      exact hassoc.map e.toRingHom)
  have hcard : primeCount x = 4 * (TauCeti.primesLE (CyclotomicField 4 ℚ) x).card := by
    rw [primeCount_def, hbi, Finset.card_biUnion hdisj, Finset.sum_congr rfl (fun v _ ↦ by
      rw [Finset.card_image_of_injective _ (mul_left_injective₀ (hprime_gen v).ne_zero),
        card_unitFinset])]
    simp [mul_comm]
  rw [hcard, Nat.cast_mul, Nat.cast_ofNat,
    TauCeti.primeCount_eq_card (K := CyclotomicField 4 ℚ) Set.univ x]
  simp

/-- **Unconditional Gaussian Prime Number Theorem**:
$\pi_{\mathbb{Z}[i]}(x) \sim 4 x / \log x$ as $x \to \infty$. -/
theorem primeCount_isEquivalent :
    (fun x : ℝ ↦ (primeCount x : ℝ)) ~[Filter.atTop] fun x ↦ 4 * x / Real.log x := by
  have heq : (fun x : ℝ ↦ (primeCount x : ℝ)) =
      fun x ↦ 4 * TauCeti.primeCount (CyclotomicField 4 ℚ) Set.univ x :=
    funext primeCount_eq_four_mul_tauCeti_primeCount
  rw [heq, show (fun x : ℝ ↦ 4 * x / Real.log x) = fun x ↦ 4 * (x / Real.log x) by ext; ring]
  exact (Asymptotics.IsEquivalent.refl : (fun _ : ℝ ↦ (4 : ℝ)) ~[Filter.atTop] _).mul
    (TauCeti.primeCount_univ_isEquivalent_div_log (CyclotomicField 4 ℚ))

/-- **Unconditional Dyadic Gaussian Prime Number Theorem**:
$\pi_{\mathbb{Z}[i]}(x) - \pi_{\mathbb{Z}[i]}(x / 2) \sim 2 x / \log x$ as $x \to \infty$. -/
theorem dyadicPrimeCount_isEquivalent :
    (fun x : ℝ ↦ (dyadicPrimeCount x : ℝ)) ~[Filter.atTop] fun x ↦ 2 * x / Real.log x := by
  have hne (c : ℝ) (hc : 0 < c) : ∀ᶠ x : ℝ in Filter.atTop, c * x / Real.log x ≠ 0 :=
    (Filter.eventually_ge_atTop (2 : ℝ)).mono fun x hx ↦
      (div_pos (mul_pos hc (by linarith)) (Real.log_pos (by linarith))).ne'
  have htend1 : Filter.Tendsto
      (fun x : ℝ ↦ (primeCount x : ℝ) / (4 * x / Real.log x)) Filter.atTop (nhds 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (hne 4 (by positivity))).mp primeCount_isEquivalent
  have htend2 : Filter.Tendsto
      (fun x : ℝ ↦ (primeCount (x / 2) : ℝ) / (4 * (x / 2) / Real.log (x / 2)))
      Filter.atTop (nhds 1) := htend1.comp (Filter.tendsto_id.atTop_div_const two_pos)
  have hlog_eq : (fun x : ℝ ↦ 1 - Real.log 2 / Real.log x) =ᶠ[Filter.atTop]
      fun x ↦ Real.log (x / 2) / Real.log x :=
    (Filter.eventually_ge_atTop (2 : ℝ)).mono fun x hx ↦ by
      dsimp only; rw [Real.log_div (by linarith) two_ne_zero, sub_div,
        div_self (Real.log_pos (by linarith)).ne']
  have hsub : Filter.Tendsto
      (fun x : ℝ ↦ 1 - Real.log 2 / Real.log x) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
  have hlog_ratio : Filter.Tendsto (fun x : ℝ ↦ Real.log x / Real.log (x / 2))
      Filter.atTop (nhds 1) := by
    simpa only [inv_div, inv_one] using (hsub.congr' hlog_eq).inv₀ one_ne_zero
  let f : ℝ → ℝ := fun x ↦ 2 * ((primeCount x : ℝ) / (4 * x / Real.log x)) -
    ((primeCount (x / 2) : ℝ) / (4 * (x / 2) / Real.log (x / 2))) *
      (Real.log x / Real.log (x / 2))
  have htend_comb : Filter.Tendsto f Filter.atTop (nhds 1) := by
    convert ((tendsto_const_nhds (x := (2 : ℝ))).mul htend1).sub (htend2.mul hlog_ratio) using 2
    norm_num
  have hev_eq :
      f =ᶠ[Filter.atTop] fun x : ℝ ↦ (dyadicPrimeCount x : ℝ) / (2 * x / Real.log x) :=
    (Filter.eventually_ge_atTop (4 : ℝ)).mono fun x hx ↦ by
      dsimp only [f]
      have hdyadic :
          (dyadicPrimeCount x : ℝ) = (primeCount x : ℝ) - (primeCount (x / 2) : ℝ) := by
        rw [dyadicPrimeCount_eq_sub, Nat.cast_sub (primeCount_mono (by linarith))]
      have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
      have hlogh : Real.log (x / 2) ≠ 0 := (Real.log_pos (by linarith)).ne'
      rw [hdyadic]; field_simp; ring
  exact (Asymptotics.isEquivalent_iff_tendsto_one (hne 2 (by positivity))).mpr
    (htend_comb.congr' hev_eq)

end GaussianInt
