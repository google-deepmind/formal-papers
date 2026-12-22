module

public import PaperLib.NumberTheory.Cyclotomic.PrimeAutomorphism
public import PaperLib.NumberTheory.Cyclotomic.RamanujanSum

/-!
# Cyclotomic Cosines, Complex Cyclotomic Galois Orbits, and Character Sums

This module develops real cyclotomic cosines `Complex.cyclotomicCos n j = cos (2πj / n)` and
finite complex Galois orbits `Complex.cyclotomicGalOrbit n x` inside `ℂ`, establishing their
minimal-polynomial conjugacy characterization, ambient-level independence, polynomial
root-multiplicity invariance, divisor reduction, pairwise disjointness across distinct divisors,
$2$-to-$1$ cosine projections and cardinality laws for $n \ge 3$ (contrasted with $n \in \{1, 2\}$),
Ramanujan/Möbius orbit sums, and universal and parity-split cosine square-sum identities.

## Main declarations

- `Complex.cyclotomicCos`, `Complex.ofReal_cyclotomicCos`,
  `Complex.cyclotomicCos_mem_cyclotomicIntermediateField`.
- `Complex.cyclotomicGalOrbit`, `Complex.mem_cyclotomicGalOrbit_iff`,
  `Complex.mem_cyclotomicGalOrbit_iff_minpoly_eq`, `Complex.mem_cyclotomicGalOrbit_of_minpoly_eq`,
  `Complex.cyclotomicGalOrbit_eq_of_mem`, `Complex.count_roots_map_eq_of_mem_cyclotomicGalOrbit`.
- `Complex.cyclotomicGalOrbit_zeta_pow_dvd`, `Complex.cyclotomicGalOrbit_cos_dvd`,
  `Complex.cyclotomicGalOrbit_zeta_eq_image_units`, `Complex.card_cyclotomicGalOrbit_zeta`,
  `Complex.disjoint_cyclotomicGalOrbit_zeta_pow`, `Complex.disjoint_cyclotomicGalOrbit_cos`.
- `Complex.filter_cyclotomicGalOrbit_zeta_eq_pair`,
  `Complex.card_filter_cyclotomicGalOrbit_zeta_eq_two`, `Complex.sum_cyclotomicGalOrbit_cos_eq`,
  `Complex.two_mul_card_cyclotomicGalOrbit_cos`,
  `Complex.two_mul_card_cyclotomicGalOrbit_cos_dvd`, `Complex.cyclotomicGalOrbit_cos_one_one`,
  `Complex.cyclotomicGalOrbit_cos_two_one`.
- `Complex.sum_cyclotomicGalOrbit_zeta`, `Complex.cyclotomicGalOrbit_zeta_zpow_neg`,
  `Complex.cyclotomicGalOrbit_zeta_sq_of_odd`, `Complex.cyclotomicGalOrbit_zeta_sq_of_even`,
  `Complex.sum_sq_cyclotomicGalOrbit_cos`, `Complex.sum_sq_cyclotomicGalOrbit_cos_of_odd`,
  `Complex.sum_sq_cyclotomicGalOrbit_cos_two_mul_of_odd`,
  `Complex.sum_sq_cyclotomicGalOrbit_cos_four_witness`.
-/

@[expose] public section

open scoped Finset Real ArithmeticFunction.Moebius
open Polynomial

namespace Complex

section CyclotomicCosines

/-- The real **cyclotomic cosine** $\cos(2\pi j / n)$ for $n \in \mathbb{N}$ and $j \in
\mathbb{Z}$. -/
noncomputable def cyclotomicCos (n : ℕ) (j : ℤ) : ℝ :=
  Real.cos (2 * Real.pi * j / n)

/-- Definitional unfolding of `Complex.cyclotomicCos`. -/
lemma cyclotomicCos_def (n : ℕ) (j : ℤ) :
    cyclotomicCos n j = Real.cos (2 * Real.pi * j / n) := rfl

/-- At $j = 0$, `Complex.cyclotomicCos n 0 = 1`. -/
@[simp, grind =]
theorem cyclotomicCos_zero_right (n : ℕ) : cyclotomicCos n 0 = 1 := by
  simp [cyclotomicCos_def]

/-- Evenness of `Complex.cyclotomicCos` in the numerator index: $\cos(-2\pi j / n) =
\cos(2\pi j / n)$. -/
@[simp, grind =]
theorem cyclotomicCos_neg (n : ℕ) (j : ℤ) : cyclotomicCos n (-j) = cyclotomicCos n j := by
  rw [cyclotomicCos_def, cyclotomicCos_def, Int.cast_neg, mul_neg, neg_div, Real.cos_neg]

/-- Shift periodicity of `Complex.cyclotomicCos` by integer multiples $k n$. -/
theorem cyclotomicCos_add_mul (n : ℕ) (j k : ℤ) :
    cyclotomicCos n (j + k * n) = cyclotomicCos n j := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [cyclotomicCos_def, cyclotomicCos_def]
  have harg : 2 * Real.pi * ((j + k * (n : ℤ) : ℤ) : ℝ) / n =
      2 * Real.pi * j / n + k * (2 * Real.pi) := by push_cast; field_simp [hnR]
  rw [harg, Real.cos_add_int_mul_two_pi]

/-- Periodicity of `Complex.cyclotomicCos`: `cyclotomicCos n (j + n) = cyclotomicCos n j`. -/
@[simp, grind =]
theorem cyclotomicCos_add (n : ℕ) (j : ℤ) : cyclotomicCos n (j + n) = cyclotomicCos n j := by
  simpa using cyclotomicCos_add_mul n j 1

/-- At $j = n$, `Complex.cyclotomicCos n n = 1`. -/
@[simp, grind =]
theorem cyclotomicCos_self (n : ℕ) : cyclotomicCos n n = 1 := by
  simpa using cyclotomicCos_add n 0

/-- At $n = 1$ and $j = 1$, `Complex.cyclotomicCos 1 1 = 1`. -/
@[simp, grind =]
theorem cyclotomicCos_one_one : cyclotomicCos 1 1 = 1 := by
  simpa using cyclotomicCos_self 1

/-- At $n = 2$ and $j = 1$, `Complex.cyclotomicCos 2 1 = -1`. -/
@[simp, grind =]
theorem cyclotomicCos_two_one : cyclotomicCos 2 1 = -1 := by
  rw [cyclotomicCos_def, show 2 * Real.pi * ((1 : ℤ) : ℝ) / (2 : ℕ) = Real.pi by norm_num,
    Real.cos_pi]

/-- Divisor cancellation for `Complex.cyclotomicCos`: if $m \mid n$ with $m, n \ne 0$, then
`cyclotomicCos n m = cyclotomicCos (n / m) 1`. -/
theorem cyclotomicCos_dvd {n m : ℕ} (hn : n ≠ 0) (hd : m ∣ n) (hm : m ≠ 0) :
    cyclotomicCos n m = cyclotomicCos (n / m) 1 := by
  obtain ⟨k, rfl⟩ := hd
  have hk : k ≠ 0 := fun h ↦ hn (by simp [h])
  rw [Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hm), cyclotomicCos_def, cyclotomicCos_def]
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  congr 1; push_cast; field_simp [hmR, hkR]

/-- Complex exponential bridge: for $n \ne 0$ and $j \in \mathbb{Z}$,
`(cyclotomicCos n j : ℂ) = (exp (2 * π * I / n) ^ j + exp (2 * π * I / n) ^ (-j)) / 2`. -/
theorem ofReal_cyclotomicCos {n : ℕ} (hn : n ≠ 0) (j : ℤ) :
    (cyclotomicCos n j : ℂ) =
      (exp (2 * π * I / n) ^ j + exp (2 * π * I / n) ^ (-j)) / 2 := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [cyclotomicCos_def, Complex.ofReal_cos, Complex.cos]
  push_cast
  rw [← exp_intCast_mul, ← exp_intCast_mul]
  congr 2 <;> [ (congr 1; field_simp [hnC]); (congr 1; push_cast; field_simp [hnC]) ]

/-- For $n \ne 0$, $e^{2\pi i / n}$ belongs to `Complex.cyclotomicIntermediateField n`. -/
theorem exp_two_pi_I_div_mem_cyclotomicIntermediateField {n : ℕ} (hn : n ≠ 0) :
    exp (2 * π * I / n) ∈ cyclotomicIntermediateField n :=
  have : NeZero n := ⟨hn⟩
  mem_cyclotomicIntermediateField_of_pow_eq_one (isPrimitiveRoot_exp n hn).pow_eq_one

/-- For $n \ne 0$ and $j \in \mathbb{Z}$, `(cyclotomicCos n j : ℂ)` belongs to
`Complex.cyclotomicIntermediateField n`. -/
theorem cyclotomicCos_mem_cyclotomicIntermediateField {n : ℕ} (hn : n ≠ 0) (j : ℤ) :
    (cyclotomicCos n j : ℂ) ∈ cyclotomicIntermediateField n := by
  rw [ofReal_cyclotomicCos hn j]
  have hζ := exp_two_pi_I_div_mem_cyclotomicIntermediateField hn
  exact div_mem (add_mem (zpow_mem hζ j) (zpow_mem hζ (-j))) (by simp)

end CyclotomicCosines

section CyclotomicGalOrbits

attribute [local instance] isCyclotomicExtension_cyclotomicIntermediateField

/-- The **complex cyclotomic Galois orbit** of $x \in \mathbb{C}$ at level $n$: the finite set of
Galois conjugates $\{\sigma(x) \mid \sigma \in \mathrm{Gal}(\mathbb{Q}(\zeta_n)/\mathbb{Q})\}$
whenever $n \ne 0$ and $x \in \mathbb{Q}(\zeta_n)$, and $\emptyset$ otherwise. -/
noncomputable def cyclotomicGalOrbit (n : ℕ) (x : ℂ) : Finset ℂ :=
  let _ := Classical.propDecidable
  if hx : n ≠ 0 ∧ x ∈ cyclotomicIntermediateField n then
    let : FiniteDimensional ℚ (cyclotomicIntermediateField n) :=
      IsCyclotomicExtension.finiteDimensional {n} ℚ _
    (Finset.univ : Finset Gal(cyclotomicIntermediateField n/ℚ)).image
      (fun σ ↦ (σ ⟨x, hx.2⟩ : ℂ))
  else ∅

/-- Definitional unfolding of `Complex.cyclotomicGalOrbit`. -/
lemma cyclotomicGalOrbit_def (n : ℕ) (x : ℂ) :
    cyclotomicGalOrbit n x =
      let _ := Classical.propDecidable
      if hx : n ≠ 0 ∧ x ∈ cyclotomicIntermediateField n then
        let : FiniteDimensional ℚ (cyclotomicIntermediateField n) :=
          IsCyclotomicExtension.finiteDimensional {n} ℚ _
        (Finset.univ : Finset Gal(cyclotomicIntermediateField n/ℚ)).image
          (fun σ ↦ (σ ⟨x, hx.2⟩ : ℂ))
      else ∅ := rfl

/-- At level $n = 0$, `Complex.cyclotomicGalOrbit 0 x` is empty. -/
@[simp, grind =]
theorem cyclotomicGalOrbit_zero (x : ℂ) : cyclotomicGalOrbit 0 x = ∅ := by
  rw [cyclotomicGalOrbit_def]; simp

/-- Outside `Complex.cyclotomicIntermediateField n`, `Complex.cyclotomicGalOrbit n x` is empty. -/
theorem cyclotomicGalOrbit_of_not_mem {n : ℕ} {x : ℂ}
    (hx : x ∉ cyclotomicIntermediateField n) : cyclotomicGalOrbit n x = ∅ := by
  rw [cyclotomicGalOrbit_def]; simp [hx]

/-- General membership characterization for `Complex.cyclotomicGalOrbit n x`. -/
theorem mem_cyclotomicGalOrbit_iff {n : ℕ} {x y : ℂ} :
    y ∈ cyclotomicGalOrbit n x ↔
      n ≠ 0 ∧ ∃ (hx : x ∈ cyclotomicIntermediateField n)
        (σ : Gal(cyclotomicIntermediateField n/ℚ)), (σ ⟨x, hx⟩ : ℂ) = y := by
  classical
  rw [cyclotomicGalOrbit_def]
  split_ifs with h
  · have : FiniteDimensional ℚ (cyclotomicIntermediateField n) :=
      IsCyclotomicExtension.finiteDimensional {n} ℚ _
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨σ, hσ⟩ ↦ ⟨h.1, h.2, σ, hσ⟩, fun ⟨_, _, σ, hσ⟩ ↦ ⟨σ, hσ⟩⟩
  · refine ⟨fun hy ↦ (Finset.notMem_empty y hy).elim, ?_⟩
    rintro ⟨hn, hx, _⟩
    exact (h ⟨hn, hx⟩).elim

/-- Membership characterization for `Complex.cyclotomicGalOrbit n x` when $n \ne 0$ and
$x \in \mathbb{Q}(\zeta_n)$. -/
theorem mem_cyclotomicGalOrbit_iff_of_mem {n : ℕ} (hn : n ≠ 0) {x : ℂ}
    (hx : x ∈ cyclotomicIntermediateField n) {y : ℂ} :
    y ∈ cyclotomicGalOrbit n x ↔
      ∃ σ : Gal(cyclotomicIntermediateField n/ℚ), (σ ⟨x, hx⟩ : ℂ) = y :=
  mem_cyclotomicGalOrbit_iff.trans
    ⟨fun ⟨_, _, σ, hσ⟩ ↦ ⟨σ, hσ⟩, fun ⟨σ, hσ⟩ ↦ ⟨hn, hx, σ, hσ⟩⟩

/-- Every element of `Complex.cyclotomicGalOrbit n x` lies in
`Complex.cyclotomicIntermediateField n`. -/
theorem mem_cyclotomicIntermediateField_of_mem_cyclotomicGalOrbit {n : ℕ} {x y : ℂ}
    (hy : y ∈ cyclotomicGalOrbit n x) : y ∈ cyclotomicIntermediateField n := by
  rcases mem_cyclotomicGalOrbit_iff.mp hy with ⟨_, hx, σ, rfl⟩; exact (σ ⟨x, hx⟩).property

/-- If `Complex.cyclotomicGalOrbit n x` is inhabited, then $n \ne 0$. -/
theorem ne_zero_of_mem_cyclotomicGalOrbit {n : ℕ} {x y : ℂ}
    (hy : y ∈ cyclotomicGalOrbit n x) : n ≠ 0 :=
  (mem_cyclotomicGalOrbit_iff.mp hy).1

/-- Any $x \in \mathbb{Q}(\zeta_n)$ at $n \ne 0$ lies in its own Galois orbit. -/
theorem self_mem_cyclotomicGalOrbit {n : ℕ} (hn : n ≠ 0) {x : ℂ}
    (hx : x ∈ cyclotomicIntermediateField n) : x ∈ cyclotomicGalOrbit n x :=
  (mem_cyclotomicGalOrbit_iff_of_mem hn hx).mpr ⟨1, rfl⟩

/-- If $x \in \mathbb{Q}(\zeta_n)$ and $\mathrm{minpoly}_{\mathbb{Q}}(y) =
\mathrm{minpoly}_{\mathbb{Q}}(x)$, then $y \in \mathbb{Q}(\zeta_n)$ (since
$\mathbb{Q}(\zeta_n)/\mathbb{Q}$ is normal). -/
theorem mem_cyclotomicIntermediateField_of_minpoly_eq {n : ℕ} {x y : ℂ}
    (hx : x ∈ cyclotomicIntermediateField n) (hmp : minpoly ℚ y = minpoly ℚ x) :
    y ∈ cyclotomicIntermediateField n := by
  have : IsGalois ℚ (cyclotomicIntermediateField n) := IsCyclotomicExtension.isGalois {n} ℚ _
  have : FiniteDimensional ℚ (cyclotomicIntermediateField n) :=
    IsCyclotomicExtension.finiteDimensional {n} ℚ _
  have hnorm : Normal ℚ (cyclotomicIntermediateField n) := inferInstance
  let x₀ : cyclotomicIntermediateField n := ⟨x, hx⟩
  have hsplitK : ((minpoly ℚ x).map (algebraMap ℚ (cyclotomicIntermediateField n))).Splits := by
    simpa [IntermediateField.minpoly_eq x₀] using hnorm.splits x₀
  have hsplitC : ((minpoly ℚ x).map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  have hne : minpoly ℚ x ≠ 0 := by
    rw [← IntermediateField.minpoly_eq x₀]
    exact minpoly.ne_zero (Algebra.IsIntegral.isIntegral x₀)
  have hy_root : y ∈ (minpoly ℚ x).rootSet ℂ := by
    rw [mem_rootSet_of_ne hne, ← hmp]
    exact minpoly.aeval ℚ y
  exact (IntermediateField.splits_iff_mem hsplitC).mp hsplitK y hy_root

/-- Minimal-polynomial characterization of `Complex.cyclotomicGalOrbit`: for $n \ne 0$ and
$x \in \mathbb{Q}(\zeta_n)$, $y \in \mathcal{O}_n(x) \iff y \in \mathbb{Q}(\zeta_n) \wedge
\mathrm{minpoly}_{\mathbb{Q}}(y) = \mathrm{minpoly}_{\mathbb{Q}}(x)$. -/
theorem mem_cyclotomicGalOrbit_iff_minpoly_eq {n : ℕ} (hn : n ≠ 0) {x : ℂ}
    (hx : x ∈ cyclotomicIntermediateField n) {y : ℂ} :
    y ∈ cyclotomicGalOrbit n x ↔
      y ∈ cyclotomicIntermediateField n ∧ minpoly ℚ y = minpoly ℚ x := by
  have : IsGalois ℚ (cyclotomicIntermediateField n) := IsCyclotomicExtension.isGalois {n} ℚ _
  have : FiniteDimensional ℚ (cyclotomicIntermediateField n) :=
    IsCyclotomicExtension.finiteDimensional {n} ℚ _
  rw [mem_cyclotomicGalOrbit_iff_of_mem hn hx]
  refine ⟨?_, ?_⟩
  · rintro ⟨σ, rfl⟩
    refine ⟨(σ ⟨x, hx⟩).property, ?_⟩
    rw [← IntermediateField.minpoly_eq (σ ⟨x, hx⟩), ← IntermediateField.minpoly_eq ⟨x, hx⟩]
    exact minpoly.algEquiv_eq σ ⟨x, hx⟩
  · rintro ⟨hy, hmp⟩
    obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := ℚ)
      (E := cyclotomicIntermediateField n)).mp
      (by simpa [IntermediateField.minpoly_eq] using hmp :
        minpoly ℚ (⟨y, hy⟩ : cyclotomicIntermediateField n) = minpoly ℚ ⟨x, hx⟩)
    exact ⟨σ, congrArg Subtype.val hσ⟩

/-- If $n \ne 0$, $x \in \mathbb{Q}(\zeta_n)$, and $\mathrm{minpoly}_{\mathbb{Q}}(y) =
\mathrm{minpoly}_{\mathbb{Q}}(x)$, then $y \in \mathrm{cyclotomicGalOrbit}\ n\ x$. -/
theorem mem_cyclotomicGalOrbit_of_minpoly_eq {n : ℕ} (hn : n ≠ 0) {x y : ℂ}
    (hx : x ∈ cyclotomicIntermediateField n) (hmp : minpoly ℚ y = minpoly ℚ x) :
    y ∈ cyclotomicGalOrbit n x :=
  (mem_cyclotomicGalOrbit_iff_minpoly_eq hn hx).mpr
    ⟨mem_cyclotomicIntermediateField_of_minpoly_eq hx hmp, hmp⟩

/-- **Ambient-level independence**: whenever $m, n \ne 0$ and $x$ lies in both
$\mathbb{Q}(\zeta_m)$ and $\mathbb{Q}(\zeta_n)$, `cyclotomicGalOrbit m x =
cyclotomicGalOrbit n x`. -/
theorem cyclotomicGalOrbit_eq_of_mem {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {x : ℂ}
    (hxm : x ∈ cyclotomicIntermediateField m) (hxn : x ∈ cyclotomicIntermediateField n) :
    cyclotomicGalOrbit m x = cyclotomicGalOrbit n x := by
  ext y
  exact ⟨fun hy ↦ mem_cyclotomicGalOrbit_of_minpoly_eq hn hxn
      ((mem_cyclotomicGalOrbit_iff_minpoly_eq hm hxm).mp hy).2,
    fun hy ↦ mem_cyclotomicGalOrbit_of_minpoly_eq hm hxm
      ((mem_cyclotomicGalOrbit_iff_minpoly_eq hn hxn).mp hy).2⟩

/-- Any element of `cyclotomicGalOrbit n x` generates the same orbit as $x$. -/
theorem eq_of_mem_cyclotomicGalOrbit {n : ℕ} {x y : ℂ} (hy : y ∈ cyclotomicGalOrbit n x) :
    cyclotomicGalOrbit n y = cyclotomicGalOrbit n x := by
  rcases mem_cyclotomicGalOrbit_iff.mp hy with ⟨hn, hx, σ, rfl⟩
  have hy_mem : (σ ⟨x, hx⟩ : ℂ) ∈ cyclotomicIntermediateField n := (σ ⟨x, hx⟩).property
  have hmp := ((mem_cyclotomicGalOrbit_iff_minpoly_eq hn hx).mp hy).2
  ext z
  rw [mem_cyclotomicGalOrbit_iff_minpoly_eq hn hy_mem, mem_cyclotomicGalOrbit_iff_minpoly_eq hn hx,
    hmp]

/-- Symmetry of membership in `Complex.cyclotomicGalOrbit`. -/
theorem mem_cyclotomicGalOrbit_comm {n : ℕ} {x y : ℂ} :
    y ∈ cyclotomicGalOrbit n x ↔ x ∈ cyclotomicGalOrbit n y := by
  refine ⟨fun hy ↦ ?_, fun hx ↦ ?_⟩
  · rcases mem_cyclotomicGalOrbit_iff.mp hy with ⟨hn, hxm, -⟩
    rw [eq_of_mem_cyclotomicGalOrbit hy]; exact self_mem_cyclotomicGalOrbit hn hxm
  · rcases mem_cyclotomicGalOrbit_iff.mp hx with ⟨hn, hym, -⟩
    rw [eq_of_mem_cyclotomicGalOrbit hx]; exact self_mem_cyclotomicGalOrbit hn hym

/-- Dichotomy for cyclotomic Galois orbits: any two orbits at level $n$ are either equal or
disjoint. -/
theorem cyclotomicGalOrbit_eq_or_disjoint (n : ℕ) (x y : ℂ) :
    cyclotomicGalOrbit n x = cyclotomicGalOrbit n y ∨
      Disjoint (cyclotomicGalOrbit n x) (cyclotomicGalOrbit n y) := by
  by_cases h : Disjoint (cyclotomicGalOrbit n x) (cyclotomicGalOrbit n y)
  · exact Or.inr h
  · obtain ⟨z, hzx, hzy⟩ := Finset.not_disjoint_iff.mp h
    exact Or.inl ((eq_of_mem_cyclotomicGalOrbit hzx).symm.trans (eq_of_mem_cyclotomicGalOrbit hzy))

/-- For $n \ne 0$ and any $q \in \mathbb{Q}$, the Galois orbit of $(q : \mathbb{C})$ at level $n$
is the singleton $\{(q : \mathbb{C})\}$. -/
theorem cyclotomicGalOrbit_ratCast {n : ℕ} (hn : n ≠ 0) (q : ℚ) :
    cyclotomicGalOrbit n (q : ℂ) = {(q : ℂ)} := by
  have hq : (q : ℂ) ∈ cyclotomicIntermediateField n := by simp
  ext y
  rw [Finset.mem_singleton, mem_cyclotomicGalOrbit_iff_of_mem hn hq]
  refine ⟨?_, fun h ↦ ⟨1, by simpa using h.symm⟩⟩
  rintro ⟨σ, rfl⟩
  change ((σ (algebraMap ℚ (cyclotomicIntermediateField n) q) : cyclotomicIntermediateField n) :
    ℂ) = algebraMap ℚ ℂ q
  rw [σ.commutes]; rfl

/-- **Root-multiplicity invariance across cyclotomic Galois orbits**: for any $p \in \mathbb{Q}[X]$
and $y \in \mathrm{cyclotomicGalOrbit}\ n\ x$, the multiplicity of $y$ as a root of $p$ in
$\mathbb{C}$ equals that of $x$. -/
theorem count_roots_map_eq_of_mem_cyclotomicGalOrbit (p : ℚ[X]) {n : ℕ} {x y : ℂ}
    (hy : y ∈ cyclotomicGalOrbit n x) :
    (p.map (algebraMap ℚ ℂ)).roots.count y = (p.map (algebraMap ℚ ℂ)).roots.count x := by
  rcases mem_cyclotomicGalOrbit_iff.mp hy with ⟨_, hx, σ, rfl⟩
  let K := cyclotomicIntermediateField n
  let x₀ : K := ⟨x, hx⟩
  rw [count_roots, count_roots]
  have hmap : p.map (algebraMap ℚ ℂ) = (p.map (algebraMap ℚ K)).map (algebraMap K ℂ) := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℚ K ℂ]
  have h1 : rootMultiplicity x (p.map (algebraMap ℚ ℂ)) =
      rootMultiplicity x₀ (p.map (algebraMap ℚ K)) := by
    change rootMultiplicity ((algebraMap K ℂ) x₀) _ = _
    rw [hmap, ← eq_rootMultiplicity_map (algebraMap K ℂ).injective x₀]
  have h2 : rootMultiplicity (σ x₀ : ℂ) (p.map (algebraMap ℚ ℂ)) =
      rootMultiplicity (σ x₀) (p.map (algebraMap ℚ K)) := by
    change rootMultiplicity ((algebraMap K ℂ) (σ x₀)) _ = _
    rw [hmap, ← eq_rootMultiplicity_map (algebraMap K ℂ).injective (σ x₀)]
  have hcomp : σ.toAlgHom.toRingHom.comp (algebraMap ℚ K) = algebraMap ℚ K :=
    RingHom.ext fun q ↦ σ.commutes q
  rw [h2, h1, eq_rootMultiplicity_map (f := σ.toAlgHom.toRingHom) σ.injective x₀,
    Polynomial.map_map, hcomp]; rfl

end CyclotomicGalOrbits

section OrbitIdentitiesAndSums

attribute [local instance] isCyclotomicExtension_cyclotomicIntermediateField

/-- Divisor power reduction for $e^{2\pi i / n}$: when $m \mid n$ and $m, n \ne 0$,
`(exp (2 * π * I / n)) ^ m = exp (2 * π * I / ↑(n / m))`. -/
theorem exp_two_pi_I_div_pow_dvd {n m : ℕ} (hn : n ≠ 0) (hd : m ∣ n) (hm : m ≠ 0) :
    exp (2 * π * I / n) ^ m = exp (2 * π * I / ↑(n / m)) := by
  obtain ⟨k, rfl⟩ := hd
  have hk : k ≠ 0 := fun h ↦ hn (by simp [h])
  rw [Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hm), ← exp_natCast_mul]
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  congr 1; push_cast; field_simp [hmC, hkC]

private lemma div_ne_zero_of_dvd {n m : ℕ} (hn : n ≠ 0) (hd : m ∣ n) (hm : m ≠ 0) :
    n / m ≠ 0 := fun h0 ↦ match Nat.div_eq_zero_iff.mp h0 with
  | Or.inl h => hm h
  | Or.inr hlt => absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (not_le_of_gt hlt)

private lemma eq_of_dvd_of_div_eq {n i j : ℕ} (hn : n ≠ 0) (hi : i ∣ n) (hj : j ∣ n)
    (hdiv : n / i = n / j) : i = j := by
  have hi0 : i ≠ 0 := fun h ↦ hn (zero_dvd_iff.mp (h ▸ hi))
  have hnm : 0 < n / i := Nat.pos_of_ne_zero (div_ne_zero_of_dvd hn hi hi0)
  have hmul : i * (n / i) = j * (n / j) := by rw [Nat.mul_div_cancel' hi, Nat.mul_div_cancel' hj]
  rw [← hdiv] at hmul; exact Nat.eq_of_mul_eq_mul_right hnm hmul

/-- Divisor reduction for primitive-root orbits: when $m \mid n$ and $m, n \ne 0$,
`cyclotomicGalOrbit n (exp (2 * π * I / n) ^ m) = cyclotomicGalOrbit (n / m)
(exp (2 * π * I / ↑(n / m)))`. -/
theorem cyclotomicGalOrbit_zeta_pow_dvd {n m : ℕ} (hn : n ≠ 0) (hd : m ∣ n) (hm : m ≠ 0) :
    cyclotomicGalOrbit n (exp (2 * π * I / n) ^ m) =
      cyclotomicGalOrbit (n / m) (exp (2 * π * I / ↑(n / m))) := by
  have hnm : n / m ≠ 0 := div_ne_zero_of_dvd hn hd hm
  rw [exp_two_pi_I_div_pow_dvd hn hd hm]
  have hsub := exp_two_pi_I_div_mem_cyclotomicIntermediateField hnm
  exact cyclotomicGalOrbit_eq_of_mem hn hnm
    (cyclotomicIntermediateField_le_of_dvd hn (Nat.div_dvd_of_dvd hd) hsub) hsub

/-- Divisor reduction for cyclotomic cosine orbits: when $m \mid n$ and $m, n \ne 0$,
`cyclotomicGalOrbit n (cyclotomicCos n m : ℂ) = cyclotomicGalOrbit (n / m)
(cyclotomicCos (n / m) 1 : ℂ)`. -/
theorem cyclotomicGalOrbit_cos_dvd {n m : ℕ} (hn : n ≠ 0) (hd : m ∣ n) (hm : m ≠ 0) :
    cyclotomicGalOrbit n (cyclotomicCos n m : ℂ) =
      cyclotomicGalOrbit (n / m) (cyclotomicCos (n / m) 1 : ℂ) := by
  have hnm : n / m ≠ 0 := div_ne_zero_of_dvd hn hd hm
  rw [cyclotomicCos_dvd hn hd hm]
  have hsub := cyclotomicCos_mem_cyclotomicIntermediateField hnm 1
  exact cyclotomicGalOrbit_eq_of_mem hn hnm
    (cyclotomicIntermediateField_le_of_dvd hn (Nat.div_dvd_of_dvd hd) hsub) hsub

/-- For $n \ne 0$, an element $w \in \mathbb{C}$ lies in the Galois orbit of $e^{2\pi i / n}$ iff
$w$ is a primitive $n$-th root of unity. -/
theorem mem_cyclotomicGalOrbit_zeta_iff {n : ℕ} (hn : n ≠ 0) {w : ℂ} :
    w ∈ cyclotomicGalOrbit n (exp (2 * π * I / n)) ↔ IsPrimitiveRoot w n := by
  have : NeZero n := ⟨hn⟩
  have hprim : IsPrimitiveRoot (exp (2 * π * I / n)) n := Complex.isPrimitiveRoot_exp n hn
  have hζ := exp_two_pi_I_div_mem_cyclotomicIntermediateField hn
  rw [mem_cyclotomicGalOrbit_iff_minpoly_eq hn hζ]
  refine ⟨?_, fun hw ↦ ⟨mem_cyclotomicIntermediateField_of_pow_eq_one hw.pow_eq_one, ?_⟩⟩
  · rintro ⟨-, hmp⟩
    have hw_root : IsRoot ((cyclotomic n ℚ).map (algebraMap ℚ ℂ)) w := by
      rw [IsRoot, eval_map, ← aeval_def, Polynomial.cyclotomic_eq_minpoly_rat hprim
        (Nat.pos_of_ne_zero hn), ← hmp]
      exact minpoly.aeval ℚ w
    rwa [map_cyclotomic, Polynomial.isRoot_cyclotomic_iff] at hw_root
  · rw [← Polynomial.cyclotomic_eq_minpoly_rat hw (Nat.pos_of_ne_zero hn),
      ← Polynomial.cyclotomic_eq_minpoly_rat hprim (Nat.pos_of_ne_zero hn)]

/-- Characterization of the Galois orbit of $e^{2\pi i / n}$ as the image over
$(\mathbb{Z}/n\mathbb{Z})^\times$. -/
theorem cyclotomicGalOrbit_zeta_eq_image_units {n : ℕ} [NeZero n] :
    cyclotomicGalOrbit n (exp (2 * π * I / n)) =
      (Finset.univ : Finset (ZMod n)ˣ).image
        (fun u : (ZMod n)ˣ ↦ exp (2 * π * I / n) ^ (u : ZMod n).val) := by
  have hn : n ≠ 0 := NeZero.ne n
  have hζ := exp_two_pi_I_div_mem_cyclotomicIntermediateField hn
  have hpow : (⟨exp (2 * π * I / n), hζ⟩ : cyclotomicIntermediateField n) ^ n = 1 :=
    Subtype.ext (by simpa using (isPrimitiveRoot_exp n hn).pow_eq_one)
  ext w
  rw [mem_cyclotomicGalOrbit_iff_of_mem hn hζ, Finset.mem_image]
  refine ⟨?_, fun ⟨u, _, hu⟩ ↦ ⟨cyclotomicSubfieldAut n u, hu ▸
    congrArg Subtype.val (cyclotomicSubfieldAut_apply_of_pow_eq_one u hpow)⟩⟩
  rintro ⟨σ, rfl⟩
  refine ⟨cyclotomicGalEquivUnitsZMod n σ, Finset.mem_univ _, ?_⟩
  conv_rhs => rw [← cyclotomicSubfieldAut_cyclotomicGalEquivUnitsZMod n σ]
  exact congrArg Subtype.val
    (cyclotomicSubfieldAut_apply_of_pow_eq_one (cyclotomicGalEquivUnitsZMod n σ) hpow).symm

/-- Characterization of the Galois orbit of $e^{2\pi i / n}$ as the image over
$\{a \in [1, n] \mid \gcd(a, n) = 1\}$. -/
theorem cyclotomicGalOrbit_zeta_eq_image_coprime {n : ℕ} (hn : n ≠ 0) :
    cyclotomicGalOrbit n (exp (2 * π * I / n)) =
      ((Finset.Icc 1 n).filter (·.Coprime n)).image (fun a : ℕ ↦ exp (2 * π * I / n) ^ a) := by
  have : NeZero n := ⟨hn⟩
  have hprim : IsPrimitiveRoot (exp (2 * π * I / n)) n := Complex.isPrimitiveRoot_exp n hn
  ext w
  rw [mem_cyclotomicGalOrbit_zeta_iff hn, Finset.mem_image]
  refine ⟨?_, fun ⟨a, ha, haw⟩ ↦ haw ▸ hprim.pow_of_coprime a (Finset.mem_filter.mp ha).2⟩
  intro hw
  rcases eq_or_ne n 1 with rfl | hn1
  · refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩,
      Nat.coprime_one_left 1⟩, ?_⟩
    simp [IsPrimitiveRoot.one_right_iff.mp hw]
  · obtain ⟨a, ha_lt, ha_eq⟩ := hprim.eq_pow_of_pow_eq_one hw.pow_eq_one
    have hcop : a.Coprime n := (hprim.pow_iff_coprime (Nat.pos_of_ne_zero hn) a).mp (ha_eq ▸ hw)
    have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero fun h0 ↦
      hn1 (Nat.coprime_zero_left n |>.mp (h0 ▸ hcop))
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_lt.le⟩, hcop⟩, ha_eq⟩

private lemma pow_eq_pow_imp_modEq {n a b : ℕ} {ζ : ℂ} (hn : n ≠ 0)
    (hprim : IsPrimitiveRoot ζ n) (hab : ζ ^ a = ζ ^ b) : a ≡ b [MOD n] := by
  have hζ0 : ζ ≠ 0 := hprim.ne_zero hn
  rcases le_total a b with hle | hle
  · have hdiff : ζ ^ (b - a) = 1 := mul_left_cancel₀ (pow_ne_zero a hζ0) <| by
      rw [← pow_add, Nat.add_sub_cancel' hle, hab, mul_one]
    exact (Nat.modEq_iff_dvd' hle).2 (hprim.dvd_of_pow_eq_one (b - a) hdiff)
  · have hdiff : ζ ^ (a - b) = 1 := mul_left_cancel₀ (pow_ne_zero b hζ0) <| by
      rw [← pow_add, Nat.add_sub_cancel' hle, ← hab, mul_one]
    exact ((Nat.modEq_iff_dvd' hle).2 (hprim.dvd_of_pow_eq_one (a - b) hdiff)).symm

/-- The cardinality of the Galois orbit of $e^{2\pi i / n}$ ($n \ne 0$) equals $\varphi(n)$. -/
theorem card_cyclotomicGalOrbit_zeta {n : ℕ} (hn : n ≠ 0) :
    (cyclotomicGalOrbit n (exp (2 * π * I / n))).card = n.totient := by
  have : NeZero n := ⟨hn⟩
  have hprim : IsPrimitiveRoot (exp (2 * π * I / n)) n := Complex.isPrimitiveRoot_exp n hn
  rw [cyclotomicGalOrbit_zeta_eq_image_units, Finset.card_image_of_injective]
  · simp
  · intro u v huv
    have hmod := pow_eq_pow_imp_modEq hn hprim huv
    exact Units.ext (ZMod.val_injective n (hmod.eq_of_lt_of_lt (ZMod.val_lt _) (ZMod.val_lt _)))

private lemma orderOf_zpow_inv_eq {G : Type*} [GroupWithZero G] (w : G) :
    orderOf w⁻¹ = orderOf w := by
  rw [orderOf_eq_orderOf_iff]; intro k; rw [inv_pow, inv_eq_one]

/-- Every element $w \in \mathrm{cyclotomicGalOrbit}\ n\ (e^{2\pi i / n})^m$ ($m \mid n$, $n \ne 0$)
has exact multiplicative order $n / m$. -/
theorem orderOf_eq_div_of_mem_cyclotomicGalOrbit_zeta_pow {n m : ℕ} (hn : n ≠ 0) (hd : m ∣ n)
    {w : ℂ} (hw : w ∈ cyclotomicGalOrbit n (exp (2 * π * I / n) ^ m)) :
    orderOf w = n / m := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact absurd (zero_dvd_iff.mp hd) hn
  rw [cyclotomicGalOrbit_zeta_pow_dvd hn hd hm] at hw
  exact ((mem_cyclotomicGalOrbit_zeta_iff (div_ne_zero_of_dvd hn hd hm)).mp hw).eq_orderOf.symm

private lemma ne_zero_of_mem_cyclotomicGalOrbit_zeta_pow {n m : ℕ} (hn : n ≠ 0) (hd : m ∣ n)
    {w : ℂ} (hw : w ∈ cyclotomicGalOrbit n (exp (2 * π * I / n) ^ m)) : w ≠ 0 := by
  intro h0
  have hord := orderOf_eq_div_of_mem_cyclotomicGalOrbit_zeta_pow hn hd hw
  have hm : m ≠ 0 := fun h ↦ hn (zero_dvd_iff.mp (h ▸ hd))
  have hpos : 0 < orderOf w := hord ▸ Nat.pos_of_ne_zero (div_ne_zero_of_dvd hn hd hm)
  rw [h0, orderOf_zero] at hpos; omega

/-- For distinct divisors $i, j \mid n$ ($n \ne 0$), the Galois orbits of
`(exp (2 * π * I / n)) ^ i` and `(exp (2 * π * I / n)) ^ j` are disjoint. -/
theorem disjoint_cyclotomicGalOrbit_zeta_pow {n i j : ℕ} (hn : n ≠ 0) (hi : i ∣ n) (hj : j ∣ n)
    (hij : i ≠ j) :
    Disjoint (cyclotomicGalOrbit n (exp (2 * π * I / n) ^ i))
      (cyclotomicGalOrbit n (exp (2 * π * I / n) ^ j)) := by
  refine Finset.disjoint_left.mpr fun w hwi hwj ↦ hij (eq_of_dvd_of_div_eq hn hi hj ?_)
  exact (orderOf_eq_div_of_mem_cyclotomicGalOrbit_zeta_pow hn hi hwi).symm.trans
    (orderOf_eq_div_of_mem_cyclotomicGalOrbit_zeta_pow hn hj hwj)

private lemma eq_or_eq_inv_of_add_inv_eq {w₁ w₂ : ℂ} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (h : (w₁ + w₁⁻¹) / 2 = (w₂ + w₂⁻¹) / 2) : w₁ = w₂ ∨ w₁ = w₂⁻¹ := by
  have hadd : w₁ + w₁⁻¹ = w₂ + w₂⁻¹ := by linear_combination 2 * h
  have hprod : (w₁ - w₂) * (w₁ * w₂ - 1) = 0 := by
    calc (w₁ - w₂) * (w₁ * w₂ - 1)
        = w₁ * w₂ * ((w₁ + w₁⁻¹) - (w₂ + w₂⁻¹)) := by field_simp [hw₁, hw₂]; ring
      _ = 0 := by rw [hadd, sub_self, mul_zero]
  rcases mul_eq_zero.mp hprod with hsub | hmul1
  · exact Or.inl (sub_eq_zero.mp hsub)
  · exact Or.inr (eq_inv_of_mul_eq_one_left (sub_eq_zero.mp hmul1))

/-- For distinct divisors $i, j \mid n$ ($n \ne 0$), the Galois orbits of
`(cyclotomicCos n i : ℂ)` and `(cyclotomicCos n j : ℂ)` are disjoint. -/
theorem disjoint_cyclotomicGalOrbit_cos {n i j : ℕ} (hn : n ≠ 0) (hi : i ∣ n) (hj : j ∣ n)
    (hij : i ≠ j) :
    Disjoint (cyclotomicGalOrbit n (cyclotomicCos n i : ℂ))
      (cyclotomicGalOrbit n (cyclotomicCos n j : ℂ)) := by
  refine Finset.disjoint_left.mpr fun α hαi hαj ↦ ?_
  have hcos_i : (cyclotomicCos n i : ℂ) =
      (exp (2 * π * I / n) ^ i + (exp (2 * π * I / n) ^ i)⁻¹) / 2 := by
    simpa [zpow_neg, zpow_natCast] using ofReal_cyclotomicCos hn i
  have hcos_j : (cyclotomicCos n j : ℂ) =
      (exp (2 * π * I / n) ^ j + (exp (2 * π * I / n) ^ j)⁻¹) / 2 := by
    simpa [zpow_neg, zpow_natCast] using ofReal_cyclotomicCos hn j
  rcases mem_cyclotomicGalOrbit_iff.mp hαi with ⟨-, hxi, σ₁, hσ₁⟩
  rcases mem_cyclotomicGalOrbit_iff.mp hαj with ⟨-, hxj, σ₂, hσ₂⟩
  have hζ := exp_two_pi_I_div_mem_cyclotomicIntermediateField hn
  let z₁ : cyclotomicIntermediateField n := ⟨exp (2 * π * I / n) ^ i, pow_mem hζ i⟩
  let z₂ : cyclotomicIntermediateField n := ⟨exp (2 * π * I / n) ^ j, pow_mem hζ j⟩
  let w₁ : ℂ := (σ₁ z₁ : ℂ)
  let w₂ : ℂ := (σ₂ z₂ : ℂ)
  have hw₁_mem : w₁ ∈ cyclotomicGalOrbit n (exp (2 * π * I / n) ^ i) :=
    (mem_cyclotomicGalOrbit_iff_of_mem hn (pow_mem hζ i)).mpr ⟨σ₁, rfl⟩
  have hw₂_mem : w₂ ∈ cyclotomicGalOrbit n (exp (2 * π * I / n) ^ j) :=
    (mem_cyclotomicGalOrbit_iff_of_mem hn (pow_mem hζ j)).mpr ⟨σ₂, rfl⟩
  have hα₁ : α = (w₁ + w₁⁻¹) / 2 := by
    rw [← hσ₁, show (⟨(cyclotomicCos n i : ℂ), hxi⟩ : cyclotomicIntermediateField n) =
      (z₁ + z₁⁻¹) / 2 from Subtype.ext hcos_i]
    simp [w₁, map_ofNat]; norm_cast
  have hα₂ : α = (w₂ + w₂⁻¹) / 2 := by
    rw [← hσ₂, show (⟨(cyclotomicCos n j : ℂ), hxj⟩ : cyclotomicIntermediateField n) =
      (z₂ + z₂⁻¹) / 2 from Subtype.ext hcos_j]
    simp [w₂, map_ofNat]; norm_cast
  have hord : orderOf w₁ = orderOf w₂ := by
    rcases eq_or_eq_inv_of_add_inv_eq (ne_zero_of_mem_cyclotomicGalOrbit_zeta_pow hn hi hw₁_mem)
      (ne_zero_of_mem_cyclotomicGalOrbit_zeta_pow hn hj hw₂_mem) (hα₁.symm.trans hα₂) with h | h
    · rw [h]
    · rw [h, orderOf_zpow_inv_eq]
  rw [orderOf_eq_div_of_mem_cyclotomicGalOrbit_zeta_pow hn hi hw₁_mem,
    orderOf_eq_div_of_mem_cyclotomicGalOrbit_zeta_pow hn hj hw₂_mem] at hord
  exact hij (eq_of_dvd_of_div_eq hn hi hj hord)

/-- For $n \ne 0$, the map $z \mapsto (z + z^{-1}) / 2$ sends the Galois orbit of
$e^{2\pi i / n}$ onto the Galois orbit of $\cos(2\pi / n)$. -/
theorem image_cos_cyclotomicGalOrbit_zeta {n : ℕ} (hn : n ≠ 0) :
    (cyclotomicGalOrbit n (exp (2 * π * I / n))).image (fun z ↦ (z + z⁻¹) / 2) =
      cyclotomicGalOrbit n (cyclotomicCos n 1 : ℂ) := by
  have hζ := exp_two_pi_I_div_mem_cyclotomicIntermediateField hn
  have hcos_mem := cyclotomicCos_mem_cyclotomicIntermediateField hn 1
  have hcos_eq : (cyclotomicCos n 1 : ℂ) =
      (exp (2 * π * I / n) + (exp (2 * π * I / n))⁻¹) / 2 := by
    simpa [zpow_neg, zpow_one] using ofReal_cyclotomicCos hn 1
  let z₀ : cyclotomicIntermediateField n := ⟨exp (2 * π * I / n), hζ⟩
  have hcos_sub : (⟨(cyclotomicCos n 1 : ℂ), hcos_mem⟩ : cyclotomicIntermediateField n) =
      (z₀ + z₀⁻¹) / 2 := Subtype.ext hcos_eq
  ext α
  rw [Finset.mem_image, mem_cyclotomicGalOrbit_iff_of_mem hn hcos_mem]
  refine ⟨?_, fun ⟨σ, hσ⟩ ↦ ⟨(σ z₀ : ℂ), (mem_cyclotomicGalOrbit_iff_of_mem hn hζ).mpr ⟨σ, rfl⟩,
    by rw [← hσ, hcos_sub]; simp [z₀, map_ofNat]; norm_cast⟩⟩
  rintro ⟨w, hw, rfl⟩
  obtain ⟨σ, hσ⟩ := (mem_cyclotomicGalOrbit_iff_of_mem hn hζ).mp hw
  refine ⟨σ, ?_⟩; rw [hcos_sub]; simp [z₀, ← hσ, map_ofNat]; norm_cast

private lemma inv_mem_cyclotomicGalOrbit_zeta {n : ℕ} (hn : n ≠ 0) {z : ℂ}
    (hz : z ∈ cyclotomicGalOrbit n (exp (2 * π * I / n))) :
    z⁻¹ ∈ cyclotomicGalOrbit n (exp (2 * π * I / n)) := by
  rw [mem_cyclotomicGalOrbit_zeta_iff hn] at hz ⊢; exact hz.inv

/-- For $n \ge 3$ and any $z_0 \in \mathcal{O}_n(e^{2\pi i / n})$, the fiber of
$z \mapsto (z + z^{-1})/2$ inside $\mathcal{O}_n(e^{2\pi i / n})$ over $(z_0 + z_0^{-1})/2$ is
the unordered pair $\{z_0, z_0^{-1}\}$. -/
theorem filter_cyclotomicGalOrbit_zeta_eq_pair {n : ℕ} (hn : 3 ≤ n) {z₀ : ℂ}
    (hz₀ : z₀ ∈ cyclotomicGalOrbit n (exp (2 * π * I / n))) :
    (cyclotomicGalOrbit n (exp (2 * π * I / n))).filter
        (fun z ↦ (z + z⁻¹) / 2 = (z₀ + z₀⁻¹) / 2) = {z₀, z₀⁻¹} := by
  have hn0 : n ≠ 0 := by omega
  have hz₀_ne : z₀ ≠ 0 := ((mem_cyclotomicGalOrbit_zeta_iff hn0).mp hz₀).ne_zero hn0
  have hinv_mem : z₀⁻¹ ∈ cyclotomicGalOrbit n (exp (2 * π * I / n)) :=
    inv_mem_cyclotomicGalOrbit_zeta hn0 hz₀
  ext z
  rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hzS, hgz⟩ ↦ eq_or_eq_inv_of_add_inv_eq
      (((mem_cyclotomicGalOrbit_zeta_iff hn0).mp hzS).ne_zero hn0) hz₀_ne hgz, ?_⟩
  rintro (rfl | rfl)
  · exact ⟨hz₀, rfl⟩
  · exact ⟨hinv_mem, by simp [inv_inv, add_comm]⟩

/-- For $n \ge 3$ and every $\alpha \in \mathcal{O}_n(\cos(2\pi/n))$, the fiber of
$z \mapsto (z + z^{-1})/2$ over $\alpha$ in $\mathcal{O}_n(e^{2\pi i / n})$ has cardinality $2$. -/
theorem card_filter_cyclotomicGalOrbit_zeta_eq_two {n : ℕ} (hn : 3 ≤ n) {α : ℂ}
    (hα : α ∈ cyclotomicGalOrbit n (cyclotomicCos n 1 : ℂ)) :
    ((cyclotomicGalOrbit n (exp (2 * π * I / n))).filter
        (fun z ↦ (z + z⁻¹) / 2 = α)).card = 2 := by
  have hn0 : n ≠ 0 := by omega
  rw [← image_cos_cyclotomicGalOrbit_zeta hn0] at hα
  obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.mp hα
  have hz₀_prim : IsPrimitiveRoot z₀ n := (mem_cyclotomicGalOrbit_zeta_iff hn0).mp hz₀
  have hne_inv : z₀ ≠ z₀⁻¹ := fun heq ↦ by
    have hsq : z₀ ^ 2 = 1 := by
      calc z₀ ^ 2 = z₀ * z₀ := sq z₀
        _ = z₀ * z₀⁻¹ := congrArg (z₀ * ·) heq
        _ = 1 := mul_inv_cancel₀ (hz₀_prim.ne_zero hn0)
    have hle : n ≤ 2 := Nat.le_of_dvd (by decide) (hz₀_prim.dvd_of_pow_eq_one 2 hsq)
    omega
  rw [filter_cyclotomicGalOrbit_zeta_eq_pair hn hz₀, Finset.card_pair hne_inv]

/-- **$2$-to-$1$ Galois cosine projection sum**: for all $n \ge 3$ and any function $f : \mathbb{C}
\to M$ into a semiring $M$,
$2 \sum_{\alpha \in \mathcal{O}_n(\cos(2\pi/n))} f(\alpha) =
\sum_{z \in \mathcal{O}_n(e^{2\pi i / n})} f((z + z^{-1}) / 2)$. -/
theorem sum_cyclotomicGalOrbit_cos_eq {n : ℕ} (hn : 3 ≤ n) {M : Type*} [Semiring M]
    (f : ℂ → M) :
    2 * ∑ α ∈ cyclotomicGalOrbit n (cyclotomicCos n 1 : ℂ), f α =
      ∑ z ∈ cyclotomicGalOrbit n (exp (2 * π * I / n)), f ((z + z⁻¹) / 2) := by
  have hn0 : n ≠ 0 := by omega
  let S := cyclotomicGalOrbit n (exp (2 * π * I / n))
  let T := cyclotomicGalOrbit n (cyclotomicCos n 1 : ℂ)
  let g : ℂ → ℂ := fun z ↦ (z + z⁻¹) / 2
  have himg : S.image g = T := image_cos_cyclotomicGalOrbit_zeta hn0
  have hfib : ∑ α ∈ T, ∑ z ∈ S with g z = α, f (g z) = ∑ z ∈ S, f (g z) :=
    Finset.sum_fiberwise_of_maps_to (fun z hz ↦ himg ▸ Finset.mem_image_of_mem g hz) _
  rw [← hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hsum_filt : ∑ z ∈ S with g z = α, f (g z) = ∑ _z ∈ S.filter (fun z ↦ g z = α), f α :=
    Finset.sum_congr rfl fun z hz ↦ by rw [(Finset.mem_filter.mp hz).2]
  rw [hsum_filt, Finset.sum_const,
    card_filter_cyclotomicGalOrbit_zeta_eq_two hn hα, two_smul, two_mul]

/-- For $n \ge 3$, twice the cardinality of the Galois orbit of $\cos(2\pi/n)$ equals
$\varphi(n)$. -/
theorem two_mul_card_cyclotomicGalOrbit_cos {n : ℕ} (hn : 3 ≤ n) :
    2 * (cyclotomicGalOrbit n (cyclotomicCos n 1 : ℂ)).card = n.totient := by
  simpa [card_cyclotomicGalOrbit_zeta (by omega : n ≠ 0)] using
    sum_cyclotomicGalOrbit_cos_eq hn (fun _ : ℂ ↦ (1 : ℕ))

/-- For $n \ne 0$ and $m \mid n$ with $m \ge 3$, twice the cardinality of the Galois orbit of
$\cos(2\pi / m) = \cos(2\pi (n / m) / n)$ equals $\varphi(m)$. -/
theorem two_mul_card_cyclotomicGalOrbit_cos_dvd {n m : ℕ} (hn : n ≠ 0) (hm : 3 ≤ m)
    (hd : m ∣ n) :
    2 * (cyclotomicGalOrbit n (cyclotomicCos n ↑(n / m) : ℂ)).card = m.totient := by
  have hm0 : m ≠ 0 := by omega
  rw [cyclotomicGalOrbit_cos_dvd hn (Nat.div_dvd_of_dvd hd) (div_ne_zero_of_dvd hn hd hm0),
    Nat.div_div_self hd hn]
  exact two_mul_card_cyclotomicGalOrbit_cos hm

/-- At $n = 1$, the Galois orbit of $\cos(2\pi/1) = 1$ is the singleton $\{1\}$. -/
theorem cyclotomicGalOrbit_cos_one_one :
    cyclotomicGalOrbit 1 (cyclotomicCos 1 1 : ℂ) = {1} := by
  simpa [cyclotomicCos_one_one] using cyclotomicGalOrbit_ratCast one_ne_zero 1

/-- At $n = 2$, the Galois orbit of $\cos(2\pi/2) = -1$ is the singleton $\{-1\}$. -/
theorem cyclotomicGalOrbit_cos_two_one :
    cyclotomicGalOrbit 2 (cyclotomicCos 2 1 : ℂ) = {-1} := by
  simpa [cyclotomicCos_two_one] using cyclotomicGalOrbit_ratCast two_ne_zero (-1)

/-- Sharpness witness at $n = 1$: $2 \cdot |\mathcal{O}_1(\cos(2\pi))| = 2 \ne 1 = \varphi(1)$. -/
theorem two_mul_card_cyclotomicGalOrbit_cos_one_ne :
    2 * (cyclotomicGalOrbit 1 (cyclotomicCos 1 1 : ℂ)).card ≠ Nat.totient 1 := by
  rw [cyclotomicGalOrbit_cos_one_one]; simp

/-- Sharpness witness at $n = 2$: $2 \cdot |\mathcal{O}_2(\cos(\pi))| = 2 \ne 1 = \varphi(2)$. -/
theorem two_mul_card_cyclotomicGalOrbit_cos_two_ne :
    2 * (cyclotomicGalOrbit 2 (cyclotomicCos 2 1 : ℂ)).card ≠ Nat.totient 2 := by
  rw [cyclotomicGalOrbit_cos_two_one]; simp

/-- For $n \ne 0$ and $r \in \mathbb{N}$, the $r$-th power sum over
`cyclotomicGalOrbit n (exp (2 * π * I / n))` equals the Ramanujan exponential sum $c_n(r)$. -/
theorem sum_pow_cyclotomicGalOrbit_zeta {n : ℕ} (hn : n ≠ 0) (r : ℕ) :
    ∑ z ∈ cyclotomicGalOrbit n (exp (2 * π * I / n)), z ^ r =
      PaperLib.Complex.ramanujanExpSum n r := by
  have hprim : IsPrimitiveRoot (exp (2 * π * I / n)) n := Complex.isPrimitiveRoot_exp n hn
  rw [cyclotomicGalOrbit_zeta_eq_image_coprime hn, Finset.sum_image]
  · simp_rw [← pow_mul, PaperLib.Complex.ramanujanExpSum_def]
  · intro a ha b hb hab
    have ha_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
    have hb_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
    have hmod : a ≡ b [MOD n] := by dsimp only at hab; exact pow_eq_pow_imp_modEq hn hprim hab
    rcases eq_or_ne n 1 with rfl | hn1
    · omega
    · have ha_ne : a ≠ n := fun h ↦ hn1 (by simpa [h] using (Finset.mem_filter.mp ha).2)
      have hb_ne : b ≠ n := fun h ↦ hn1 (by simpa [h] using (Finset.mem_filter.mp hb).2)
      change a % n = b % n at hmod
      rwa [Nat.mod_eq_of_lt (lt_of_le_of_ne ha_icc.2 ha_ne),
        Nat.mod_eq_of_lt (lt_of_le_of_ne hb_icc.2 hb_ne)] at hmod

/-- For $n \ne 0$, the sum of all primitive $n$-th roots of unity equals $\mu(n)$. -/
theorem sum_cyclotomicGalOrbit_zeta {n : ℕ} (hn : n ≠ 0) :
    ∑ z ∈ cyclotomicGalOrbit n (exp (2 * π * I / n)), z = (μ n : ℂ) := by
  simpa using
    (sum_pow_cyclotomicGalOrbit_zeta hn 1).trans (PaperLib.Complex.ramanujanExpSum_one_right n)

private lemma sum_inv_cyclotomicGalOrbit_zeta {n : ℕ} (hn : n ≠ 0) (f : ℂ → ℂ) :
    ∑ z ∈ cyclotomicGalOrbit n (exp (2 * π * I / n)), f z⁻¹ =
      ∑ z ∈ cyclotomicGalOrbit n (exp (2 * π * I / n)), f z :=
  Finset.sum_bij (fun z _ ↦ z⁻¹) (fun _ hz ↦ inv_mem_cyclotomicGalOrbit_zeta hn hz)
    (fun _ _ _ _ h ↦ inv_inj.mp h)
    (fun z hz ↦ ⟨z⁻¹, inv_mem_cyclotomicGalOrbit_zeta hn hz, inv_inv z⟩) (fun _ _ ↦ rfl)

/-- For $n \ge 3$, the sum over the cosine Galois orbit $\mathcal{O}_n(\cos(2\pi/n))$ equals
$\mu(n) / 2$. -/
theorem sum_cyclotomicGalOrbit_cos {n : ℕ} (hn : 3 ≤ n) :
    ∑ α ∈ cyclotomicGalOrbit n (cyclotomicCos n 1 : ℂ), α = (μ n : ℂ) / 2 := by
  have hn0 : n ≠ 0 := by omega
  have hproj := sum_cyclotomicGalOrbit_cos_eq hn (fun z : ℂ ↦ z)
  let S := cyclotomicGalOrbit n (exp (2 * π * I / n))
  have hsum : ∑ z ∈ S, (z + z⁻¹) / 2 = (μ n : ℂ) := by
    have hsplit : ∑ z ∈ S, (z + z⁻¹) / 2 = (∑ z ∈ S, z + ∑ z ∈ S, z⁻¹) / 2 := by
      simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
    rw [hsplit, sum_inv_cyclotomicGalOrbit_zeta hn0 (fun z ↦ z), sum_cyclotomicGalOrbit_zeta hn0]
    ring
  rw [hsum] at hproj
  linear_combination (1 / 2 : ℂ) * hproj

/-- Inversion invariance of Galois orbits of powers of $e^{2\pi i / n}$: for $n \ne 0$ and
$m \in \mathbb{Z}$, `cyclotomicGalOrbit n (exp (2 * π * I / n) ^ (-m)) =
cyclotomicGalOrbit n (exp (2 * π * I / n) ^ m)`. -/
theorem cyclotomicGalOrbit_zeta_zpow_neg {n : ℕ} (hn : n ≠ 0) (m : ℤ) :
    cyclotomicGalOrbit n (exp (2 * π * I / n) ^ (-m)) =
      cyclotomicGalOrbit n (exp (2 * π * I / n) ^ m) := by
  have : NeZero n := ⟨hn⟩
  have hζ := exp_two_pi_I_div_mem_cyclotomicIntermediateField hn
  let w : cyclotomicIntermediateField n := ⟨exp (2 * π * I / n) ^ m, zpow_mem hζ m⟩
  have hwn : w ^ n = 1 := Subtype.ext (by
    change (exp (2 * π * I / n) ^ m) ^ n = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm m (n : ℤ), zpow_mul, zpow_natCast,
      (isPrimitiveRoot_exp n hn).pow_eq_one, one_zpow])
  have hval_mod : ((-1 : (ZMod n)ˣ) : ZMod n).val + 1 ≡ 0 [MOD n] := by
    rw [← ZMod.natCast_eq_natCast_iff]; simp
  have hpow_inv : (w : ℂ) ^ ((-1 : (ZMod n)ˣ) : ZMod n).val = (w : ℂ)⁻¹ :=
    eq_inv_of_mul_eq_one_left <| by
      rw [← pow_succ, pow_eq_pow_of_modEq hval_mod (by simpa using congrArg Subtype.val hwn),
        pow_zero]
  have hmem : exp (2 * π * I / n) ^ (-m) ∈ cyclotomicGalOrbit n (exp (2 * π * I / n) ^ m) := by
    rw [mem_cyclotomicGalOrbit_iff_of_mem hn (zpow_mem hζ m)]
    refine ⟨cyclotomicSubfieldAut n (-1), ?_⟩
    rw [cyclotomicSubfieldAut_apply_of_pow_eq_one (-1) hwn, SubmonoidClass.coe_pow]
    simpa [w, zpow_neg] using hpow_inv
  exact eq_of_mem_cyclotomicGalOrbit hmem

/-- Squaring orbit identity for odd $n \ne 0$:
`cyclotomicGalOrbit n (exp (2 * π * I / n) ^ 2) = cyclotomicGalOrbit n (exp (2 * π * I / n))`. -/
theorem cyclotomicGalOrbit_zeta_sq_of_odd {n : ℕ} (hn : n ≠ 0) (hodd : Odd n) :
    cyclotomicGalOrbit n (exp (2 * π * I / n) ^ 2) =
      cyclotomicGalOrbit n (exp (2 * π * I / n)) := by
  have : NeZero n := ⟨hn⟩
  have hζ := exp_two_pi_I_div_mem_cyclotomicIntermediateField hn
  let z₀ : cyclotomicIntermediateField n := ⟨exp (2 * π * I / n), hζ⟩
  have hz₀n : z₀ ^ n = 1 :=
    Subtype.ext (by simpa using (isPrimitiveRoot_exp n hn).pow_eq_one)
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime 2 hodd.coprime_two_right.symm
  have hval : (u : ZMod n).val ≡ 2 [MOD n] := by
    rw [← ZMod.natCast_eq_natCast_iff]; simp [u]
  have hmem : exp (2 * π * I / n) ^ 2 ∈ cyclotomicGalOrbit n (exp (2 * π * I / n)) := by
    rw [mem_cyclotomicGalOrbit_iff_of_mem hn hζ]
    refine ⟨cyclotomicSubfieldAut n u, ?_⟩
    rw [cyclotomicSubfieldAut_apply_of_pow_eq_one u hz₀n, SubmonoidClass.coe_pow]
    exact pow_eq_pow_of_modEq hval (isPrimitiveRoot_exp n hn).pow_eq_one
  exact eq_of_mem_cyclotomicGalOrbit hmem

/-- Squaring orbit identity for even $n \ne 0$:
`cyclotomicGalOrbit n (exp (2 * π * I / n) ^ 2) =
cyclotomicGalOrbit (n / 2) (exp (2 * π * I / ↑(n / 2)))`. -/
theorem cyclotomicGalOrbit_zeta_sq_of_even {n : ℕ} (hn : n ≠ 0) (heven : Even n) :
    cyclotomicGalOrbit n (exp (2 * π * I / n) ^ 2) =
      cyclotomicGalOrbit (n / 2) (exp (2 * π * I / ↑(n / 2))) :=
  cyclotomicGalOrbit_zeta_pow_dvd hn (even_iff_two_dvd.mp heven) two_ne_zero

private lemma image_sq_cyclotomicGalOrbit_zeta {n : ℕ} (hn : n ≠ 0) :
    (cyclotomicGalOrbit n (exp (2 * π * I / n))).image (· ^ 2) =
      cyclotomicGalOrbit n (exp (2 * π * I / n) ^ 2) := by
  have hζ := exp_two_pi_I_div_mem_cyclotomicIntermediateField hn
  let z₀ : cyclotomicIntermediateField n := ⟨exp (2 * π * I / n), hζ⟩
  ext w
  rw [Finset.mem_image, mem_cyclotomicGalOrbit_iff_of_mem hn (pow_mem hζ 2)]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨σ, hσ⟩ := (mem_cyclotomicGalOrbit_iff_of_mem hn hζ).mp hz
    exact ⟨σ, by change (σ (z₀ ^ 2) : ℂ) = _; rw [map_pow]; simp [z₀, hσ]⟩
  · rintro ⟨σ, rfl⟩
    refine ⟨(σ z₀ : ℂ), (mem_cyclotomicGalOrbit_iff_of_mem hn hζ).mpr ⟨σ, rfl⟩, ?_⟩
    change _ = (σ (z₀ ^ 2) : ℂ); rw [map_pow]; rfl

private lemma ramanujanExpSum_two_of_odd {n : ℕ} (hodd : Odd n) :
    PaperLib.Complex.ramanujanExpSum n 2 = (μ n : ℂ) := by
  rw [PaperLib.Complex.ramanujanExpSum_eq_ramanujanSum, PaperLib.Nat.ramanujanSum_def]
  simp [Nat.Coprime.gcd_eq_one hodd.coprime_two_right]

private lemma ramanujanExpSum_two_mul_two_of_odd {m : ℕ} (hodd : Odd m) :
    PaperLib.Complex.ramanujanExpSum (2 * m) 2 = (μ m : ℂ) := by
  rw [PaperLib.Complex.ramanujanExpSum_eq_ramanujanSum, PaperLib.Nat.ramanujanSum_def,
    Nat.gcd_eq_right (dvd_mul_right 2 m), show (2 : ℕ).divisors = {1, 2} from by decide,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Nat.div_one, Nat.mul_div_cancel_left m two_pos,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hodd.coprime_two_right.symm,
    ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  push_cast; ring

/-- When $n \ne 0$ and $4 \nmid n$, squaring maps `cyclotomicGalOrbit n (exp (2 * π * I / n))`
bijectively onto `cyclotomicGalOrbit n (exp (2 * π * I / n) ^ 2)`, so their element sums match. -/
theorem sum_sq_cyclotomicGalOrbit_zeta_of_not_four_dvd {n : ℕ} (hn : n ≠ 0) (h4 : ¬ 4 ∣ n) :
    ∑ z ∈ cyclotomicGalOrbit n (exp (2 * π * I / n)), z ^ 2 =
      ∑ w ∈ cyclotomicGalOrbit n (exp (2 * π * I / n) ^ 2), w := by
  rw [← image_sq_cyclotomicGalOrbit_zeta hn, Finset.sum_image]
  intro z₁ hz₁ z₂ hz₂ hsq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | hneg
  · rfl
  · exfalso
    have hz₁_prim : IsPrimitiveRoot z₁ n := (mem_cyclotomicGalOrbit_zeta_iff hn).mp hz₁
    have hz₂_prim : IsPrimitiveRoot z₂ n := (mem_cyclotomicGalOrbit_zeta_iff hn).mp hz₂
    have hz₁_pow : z₁ ^ n = 1 := hz₁_prim.pow_eq_one
    have hz₂_pow : z₂ ^ n = 1 := hz₂_prim.pow_eq_one
    rw [hneg, neg_pow] at hz₁_pow
    by_cases heven : Even n
    · obtain ⟨m, hm⟩ := even_iff_two_dvd.mp heven
      have hm_odd : Odd m := Nat.odd_iff.mpr (by
        by_contra hmod
        obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero (by omega : m % 2 = 0)
        exact h4 (hm ▸ ⟨k, by ring⟩))
      have hz₂m_sq : (z₂ ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, ← hm, hz₂_pow]
      have hz₂m_ne : z₂ ^ m ≠ 1 := fun h ↦ by
        have hle := Nat.le_of_dvd (by omega) (hz₂_prim.dvd_of_pow_eq_one m h); omega
      have hneg_m : (-z₂) ^ m = 1 := by
        rw [neg_pow, hm_odd.neg_one_pow,
          (sq_eq_one_iff.mp hz₂m_sq).resolve_left hz₂m_ne, mul_neg_one, neg_neg]
      have hle := Nat.le_of_dvd (by omega) (hz₁_prim.dvd_of_pow_eq_one m (hneg ▸ hneg_m))
      omega
    · rw [(Nat.not_even_iff_odd.mp heven).neg_one_pow, hz₂_pow, mul_one] at hz₁_pow
      norm_num at hz₁_pow

/-- When $n \ne 0$ and $4 \mid n$, squaring maps `cyclotomicGalOrbit n (exp (2 * π * I / n))`
$2$-to-$1$ onto `cyclotomicGalOrbit n (exp (2 * π * I / n) ^ 2)`. -/
theorem sum_sq_cyclotomicGalOrbit_zeta_of_four_dvd {n : ℕ} (hn : n ≠ 0) (h4 : 4 ∣ n) :
    ∑ z ∈ cyclotomicGalOrbit n (exp (2 * π * I / n)), z ^ 2 =
      2 * ∑ w ∈ cyclotomicGalOrbit n (exp (2 * π * I / n) ^ 2), w := by
  have heven : Even n := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) h4)
  let S := cyclotomicGalOrbit n (exp (2 * π * I / n))
  let S₂ := cyclotomicGalOrbit n (exp (2 * π * I / n) ^ 2)
  have himg : S.image (· ^ 2) = S₂ := image_sq_cyclotomicGalOrbit_zeta hn
  have hfib : ∑ w ∈ S₂, ∑ z ∈ S with z ^ 2 = w, z ^ 2 = ∑ z ∈ S, z ^ 2 :=
    Finset.sum_fiberwise_of_maps_to (fun z hz ↦ himg ▸ Finset.mem_image_of_mem (· ^ 2) hz) _
  rw [← hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  obtain ⟨z₀, hz₀, hw_eq⟩ := Finset.mem_image.mp (show w ∈ S.image (· ^ 2) from himg.symm ▸ hw)
  rw [← hw_eq]
  have hz₀_prim : IsPrimitiveRoot z₀ n := (mem_cyclotomicGalOrbit_zeta_iff hn).mp hz₀
  have hneg_prim : IsPrimitiveRoot (-z₀) n := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by rw [neg_pow, heven.neg_one_pow, one_mul, hz₀_prim.pow_eq_one], fun l hl ↦ ?_⟩
    have hl2 : z₀ ^ (2 * l) = 1 := by
      calc z₀ ^ (2 * l) = (z₀ ^ 2) ^ l := by rw [pow_mul]
        _ = ((-z₀) ^ 2) ^ l := by rw [neg_sq]
        _ = ((-z₀) ^ l) ^ 2 := by rw [← pow_mul, mul_comm 2 l, pow_mul]
        _ = 1 := by rw [hl, one_pow]
    have hdvd2 := hz₀_prim.dvd_of_pow_eq_one (2 * l) hl2
    obtain ⟨k, hk⟩ := h4
    have h2k_dvd : 2 * k ∣ l := (Nat.mul_dvd_mul_iff_left two_pos).mp
      (by rwa [hk, show 4 * k = 2 * (2 * k) by ring] at hdvd2)
    have hl_even : Even l := even_iff_two_dvd.mpr (dvd_trans (dvd_mul_right 2 k) h2k_dvd)
    rw [neg_pow, hl_even.neg_one_pow, one_mul] at hl
    exact hz₀_prim.dvd_of_pow_eq_one l hl
  have hneg_mem : -z₀ ∈ S := (mem_cyclotomicGalOrbit_zeta_iff hn).mpr hneg_prim
  have hne : z₀ ≠ -z₀ := fun h ↦ hz₀_prim.ne_zero hn (by linear_combination (1 / 2 : ℂ) * h)
  have hfilt : S.filter (fun z ↦ z ^ 2 = z₀ ^ 2) = {z₀, -z₀} := by
    ext z; rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨_, hsq⟩ ↦ sq_eq_sq_iff_eq_or_eq_neg.mp hsq, ?_⟩
    rintro (rfl | rfl) <;> [exact ⟨hz₀, rfl⟩; exact ⟨hneg_mem, neg_sq z₀⟩]
  have hsum_filt : ∑ z ∈ S with z ^ 2 = z₀ ^ 2, z ^ 2 =
      ∑ _z ∈ S.filter (fun z ↦ z ^ 2 = z₀ ^ 2), z₀ ^ 2 :=
    Finset.sum_congr rfl fun z hz ↦ (Finset.mem_filter.mp hz).2
  rw [hsum_filt, hfilt, Finset.sum_pair hne, two_mul]

/-- Universal cosine square-sum identity for **all** $n \ge 3$:
$\sum_{\alpha \in \mathcal{O}_n(\cos(2\pi/n))} \alpha^2 =
\frac{1}{4}\left(\sum_{z \in \mathcal{O}_n(e^{2\pi i / n})} z^2 + \varphi(n)\right)$. -/
theorem sum_sq_cyclotomicGalOrbit_cos {n : ℕ} (hn : 3 ≤ n) :
    ∑ α ∈ cyclotomicGalOrbit n (cyclotomicCos n 1 : ℂ), α ^ 2 =
      (1 / 4 : ℂ) * (∑ z ∈ cyclotomicGalOrbit n (exp (2 * π * I / n)), z ^ 2 +
        (n.totient : ℂ)) := by
  have hn0 : n ≠ 0 := by omega
  let S := cyclotomicGalOrbit n (exp (2 * π * I / n))
  have hproj := sum_cyclotomicGalOrbit_cos_eq hn (fun α : ℂ ↦ α ^ 2)
  have hterm : ∑ z ∈ S, ((z + z⁻¹) / 2) ^ 2 =
      ∑ z ∈ S, ((1 / 4 : ℂ) * (z ^ 2 + (z⁻¹) ^ 2 + 2)) := by
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hz_ne : z ≠ 0 := ((mem_cyclotomicGalOrbit_zeta_iff hn0).mp hz).ne_zero hn0
    field_simp [hz_ne]; ring
  rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_inv_cyclotomicGalOrbit_zeta hn0 (· ^ 2), Finset.sum_const, nsmul_eq_mul,
    card_cyclotomicGalOrbit_zeta hn0] at hproj
  linear_combination (1 / 2 : ℂ) * hproj

/-- Universal Ramanujan evaluation of the cosine square-sum for all $n \ge 3$:
$\sum_{\alpha \in \mathcal{O}_n(\cos(2\pi/n))} \alpha^2 = (c_n(2) + \varphi(n)) / 4$. -/
theorem sum_sq_cyclotomicGalOrbit_cos_eq_ramanujanExpSum {n : ℕ} (hn : 3 ≤ n) :
    ∑ α ∈ cyclotomicGalOrbit n (cyclotomicCos n 1 : ℂ), α ^ 2 =
      (PaperLib.Complex.ramanujanExpSum n 2 + (n.totient : ℂ)) / 4 := by
  rw [sum_sq_cyclotomicGalOrbit_cos hn, sum_pow_cyclotomicGalOrbit_zeta (by omega) 2]; ring

/-- When $n \ge 3$ and $4 \nmid n$, the cosine square-sum simplifies via the orbit of
$e^{4\pi i / n}$ without multiplicity factor $2$. -/
theorem sum_sq_cyclotomicGalOrbit_cos_of_not_four_dvd {n : ℕ} (hn : 3 ≤ n) (h4 : ¬ 4 ∣ n) :
    ∑ α ∈ cyclotomicGalOrbit n (cyclotomicCos n 1 : ℂ), α ^ 2 =
      (1 / 4 : ℂ) * (∑ z ∈ cyclotomicGalOrbit n (exp (2 * π * I / n) ^ 2), z +
        (n.totient : ℂ)) := by
  rw [sum_sq_cyclotomicGalOrbit_cos hn,
    sum_sq_cyclotomicGalOrbit_zeta_of_not_four_dvd (by omega) h4]

/-- When $n \ge 3$ and $4 \mid n$, the cosine square-sum carries a factor $2$ on the orbit sum of
$e^{4\pi i / n}$. -/
theorem sum_sq_cyclotomicGalOrbit_cos_of_four_dvd {n : ℕ} (hn : 3 ≤ n) (h4 : 4 ∣ n) :
    ∑ α ∈ cyclotomicGalOrbit n (cyclotomicCos n 1 : ℂ), α ^ 2 =
      (1 / 4 : ℂ) * (2 * ∑ z ∈ cyclotomicGalOrbit n (exp (2 * π * I / n) ^ 2), z +
        (n.totient : ℂ)) := by
  rw [sum_sq_cyclotomicGalOrbit_cos hn, sum_sq_cyclotomicGalOrbit_zeta_of_four_dvd (by omega) h4]

/-- Closed-form cosine square-sum for odd $m \ge 3$:
$\sum_{\alpha \in \mathcal{O}_m(\cos(2\pi/m))} \alpha^2 = (\mu(m) + \varphi(m)) / 4$. -/
theorem sum_sq_cyclotomicGalOrbit_cos_of_odd {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    ∑ α ∈ cyclotomicGalOrbit m (cyclotomicCos m 1 : ℂ), α ^ 2 =
      ((μ m : ℂ) + (m.totient : ℂ)) / 4 := by
  rw [sum_sq_cyclotomicGalOrbit_cos_eq_ramanujanExpSum hm, ramanujanExpSum_two_of_odd hodd]

/-- Closed-form cosine square-sum for $n = 2m$ with odd $m \ge 3$:
$\sum_{\alpha \in \mathcal{O}_{2m}(\cos(\pi/m))} \alpha^2 = (\mu(m) + \varphi(m)) / 4$. -/
theorem sum_sq_cyclotomicGalOrbit_cos_two_mul_of_odd {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    ∑ α ∈ cyclotomicGalOrbit (2 * m) (cyclotomicCos (2 * m) 1 : ℂ), α ^ 2 =
      ((μ m : ℂ) + (m.totient : ℂ)) / 4 := by
  rw [sum_sq_cyclotomicGalOrbit_cos_eq_ramanujanExpSum (by omega),
    ramanujanExpSum_two_mul_two_of_odd hodd, Nat.totient_mul hodd.coprime_two_right.symm,
    Nat.totient_two, one_mul]

/-- Sharpness witness at $n = 4$: the true cosine square-sum is $0$, whereas omitting the
$2$-to-$1$ squaring multiplicity on $\mathcal{O}_4(e^{4\pi i / 4}) = \{-1\}$ gives $1/4 \ne 0$. -/
theorem sum_sq_cyclotomicGalOrbit_cos_four_witness :
    ∑ α ∈ cyclotomicGalOrbit 4 (cyclotomicCos 4 1 : ℂ), α ^ 2 = 0 ∧
      (1 / 4 : ℂ) * (∑ z ∈ cyclotomicGalOrbit 4 (exp (2 * π * I / 4) ^ 2), z +
        ((4 : ℕ).totient : ℂ)) = 1 / 4 := by
  have htwo_sum : ∑ z ∈ cyclotomicGalOrbit 4 (exp (2 * π * I / (4 : ℕ)) ^ 2), z = -1 := by
    have hpow : exp (2 * π * I / (4 : ℕ)) ^ 2 = ((-1 : ℚ) : ℂ) := by
      rw [← exp_natCast_mul, show (2 : ℕ) * (2 * π * I / (4 : ℕ)) = π * I by push_cast; ring,
        exp_pi_mul_I]
      norm_num
    rw [hpow, cyclotomicGalOrbit_ratCast (by decide) (-1), Finset.sum_singleton]; norm_num
  refine ⟨?_, ?_⟩
  · rw [sum_sq_cyclotomicGalOrbit_cos_of_four_dvd (by decide) (dvd_refl 4), htwo_sum,
      show (4 : ℕ).totient = 2 from by decide]
    norm_num
  · rw [show (4 : ℂ) = ((4 : ℕ) : ℂ) from by norm_num, htwo_sum,
      show (4 : ℕ).totient = 2 from by decide]
    norm_num

end OrbitIdentitiesAndSums

end Complex
