module

public import PaperLib.NumberTheory.LocalField.FourierPlancherel
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Non-Archimedean Vector Norms and Product Haar Measure on $K^n$

This module develops the ultrametric supremum norm `LocalFieldAnalysis.localVecNorm`, the
inhomogeneous bracket `LocalFieldAnalysis.localVecBracket`, valuation spheres
`LocalFieldAnalysis.localVecSphere`, and the normalized product Haar measure
`LocalFieldAnalysis.localVecHaar` on $K^n = (\mathrm{Fin}\,n \to K)$ over any nonarchimedean
local field $K$, reusing `TauCeti.integerBox`, `TauCeti.localLatticeBox`,
`TauCeti.valuationBall`, `TauCeti.valuationSphere`, `TauCeti.localAddHaar`, and
`TauCeti.normalizedAbsoluteValue`. All declarations are proved under standard Lean axioms.

## Main declarations

* `LocalFieldAnalysis.localVecNorm`, `LocalFieldAnalysis.localVecNorm_def`,
  `LocalFieldAnalysis.localVecNorm_apply`, `LocalFieldAnalysis.localVecNorm_fin_one`,
  `LocalFieldAnalysis.localVecNorm_pos_iff`, `LocalFieldAnalysis.isNonarchimedean_localVecNorm`,
  `LocalFieldAnalysis.mem_integerBox_iff_localVecNorm_le_one`,
  `LocalFieldAnalysis.mem_localLatticeBox_iff_localVecNorm_le`,
  `LocalFieldAnalysis.localVecNorm_eq_of_lt`, `LocalFieldAnalysis.localVecNorm_sub_eq_of_lt`,
  `LocalFieldAnalysis.exists_coord_localVecNorm_eq`, `LocalFieldAnalysis.continuous_localVecNorm`:
  $\mathbb{Q}_{\ge 0}$-valued supremum norm on $K^n$.
* `LocalFieldAnalysis.localVecBracket`, `LocalFieldAnalysis.localVecBracket_def`,
  `LocalFieldAnalysis.one_le_localVecBracket`, `LocalFieldAnalysis.localVecBracket_eq_one_iff`,
  `LocalFieldAnalysis.localVecBracket_add_le`, `LocalFieldAnalysis.localVecBracket_add_le_mul`,
  `LocalFieldAnalysis.continuous_localVecBracket`: inhomogeneous bracket
  $\langle x \rangle_K = \max(1, \|x\|_K)$.
* `LocalFieldAnalysis.localVecSphere`, `LocalFieldAnalysis.localVecSphere_def`,
  `LocalFieldAnalysis.mem_localVecSphere_iff`, `LocalFieldAnalysis.localVecSphere_eq_sdiff`,
  `LocalFieldAnalysis.isOpen_localVecSphere`, `LocalFieldAnalysis.isCompact_localVecSphere`,
  `LocalFieldAnalysis.measurableSet_localVecSphere`,
  `LocalFieldAnalysis.pairwiseDisjoint_localVecSphere`,
  `LocalFieldAnalysis.compl_singleton_zero_eq_iUnion_localVecSphere`: valuation spheres on $K^n$.
* `LocalFieldAnalysis.integerBoxPositiveCompacts`, `LocalFieldAnalysis.localVecHaar`,
  `LocalFieldAnalysis.localVecHaar_integerBox`, `LocalFieldAnalysis.localVecHaar_eq_iff`,
  `LocalFieldAnalysis.eq_localVecHaar_of_measure_integerBox_eq_one`,
  `LocalFieldAnalysis.localVecHaar_eq_pi`, `LocalFieldAnalysis.localVecHaar_apply_eq_pi`,
  `LocalFieldAnalysis.localVecHaar_localLatticeBox`,
  `LocalFieldAnalysis.localVecHaar_localVecSphere`, `LocalFieldAnalysis.localVecHaar_smul`,
  `LocalFieldAnalysis.localVecHaar_singleton_eq_zero`,
  `LocalFieldAnalysis.localVecHaar_real_localLatticeBox`,
  `LocalFieldAnalysis.localVecHaar_real_localVecSphere`,
  `LocalFieldAnalysis.localVecNorm_padic_two_witness`: normalized product Haar measure on $K^n$,
  exact volumes/scaling, and $\mathbb{Q}_2^2$ witnesses.

## References

* Alexandra V. Antoniouk, Anatoly N. Kochubei, *Non-Archimedean Kelvin Transformation*,
  arXiv:2511.02858 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace LocalFieldAnalysis

open Filter MeasureTheory Measure Set TauCeti Topology ValuativeRel
open scoped ENNReal NNRat NNReal Pointwise

/-! ### Non-Archimedean Vector Norm on $K^n$ -/

section VectorNorm
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

variable (K) in
/-- The ultrametric supremum norm $\|x\|_K = \max_i |x_i|_K \in \mathbb{Q}_{\ge 0}$ on $K^n$. -/
noncomputable def localVecNorm {n : ℕ} (x : Fin n → K) : ℚ≥0 :=
  Finset.univ.sup fun i ↦ normalizedAbsoluteValue K (x i)

variable (K) in
/-- Defining formula for `localVecNorm` as a function on $K^n$. -/
theorem localVecNorm_def {n : ℕ} :
    (localVecNorm K : (Fin n → K) → ℚ≥0) =
      fun x ↦ Finset.univ.sup fun i ↦ normalizedAbsoluteValue K (x i) := by rfl

/-- Evaluation formula for `localVecNorm` on a vector $x \in K^n$. -/
theorem localVecNorm_apply {n : ℕ} (x : Fin n → K) :
    localVecNorm K x = Finset.univ.sup fun i ↦ normalizedAbsoluteValue K (x i) := by rfl

/-- Each coordinate's normalized absolute value is at most `localVecNorm K x`. -/
theorem normalizedAbsoluteValue_le_localVecNorm {n : ℕ} (x : Fin n → K) (i : Fin n) :
    normalizedAbsoluteValue K (x i) ≤ localVecNorm K x := by
  rw [localVecNorm_apply]
  exact Finset.le_sup (f := fun j ↦ normalizedAbsoluteValue K (x j)) (Finset.mem_univ i)

variable (K) in
/-- The vector norm of $0 \in K^n$ is $0$. -/
@[simp, grind =] theorem localVecNorm_zero (n : ℕ) : localVecNorm K (0 : Fin n → K) = 0 := by
  simp [localVecNorm_apply]

/-- The vector norm vanishes on `Fin 0 → K`. -/
@[simp, grind =] theorem localVecNorm_fin_zero (x : Fin 0 → K) : localVecNorm K x = 0 := by
  rw [Subsingleton.elim x 0, localVecNorm_zero]

/-- On $K^1$, the vector norm equals the normalized absolute value of the unique coordinate. -/
@[simp, grind =] theorem localVecNorm_fin_one (x : Fin 1 → K) :
    localVecNorm K x = normalizedAbsoluteValue K (x 0) := by
  simp [localVecNorm_apply]

/-- Characterization of the zero vector: $\|x\|_K = 0 \iff x = 0$. -/
@[simp, grind =] theorem localVecNorm_eq_zero_iff {n : ℕ} {x : Fin n → K} :
    localVecNorm K x = 0 ↔ x = 0 := by
  rw [localVecNorm_apply, ← bot_eq_zero, Finset.sup_eq_bot_iff, bot_eq_zero, funext_iff]; simp

/-- Characterization of nonzero vectors: $0 < \|x\|_K \iff x \ne 0$. -/
@[simp, grind =] theorem localVecNorm_pos_iff {n : ℕ} {x : Fin n → K} :
    0 < localVecNorm K x ↔ x ≠ 0 := by
  rw [pos_iff_ne_zero, ne_eq, localVecNorm_eq_zero_iff]

private lemma localVecNorm_smul_le {n : ℕ} (c : K) (x : Fin n → K) :
    localVecNorm K (c • x) ≤ normalizedAbsoluteValue K c * localVecNorm K x := by
  rw [localVecNorm_apply, Finset.sup_le_iff]; intro i _
  rw [Pi.smul_apply, smul_eq_mul, map_mul]
  exact mul_le_mul_of_nonneg_left (normalizedAbsoluteValue_le_localVecNorm x i) zero_le

/-- Scalar homogeneity: $\|c \cdot x\|_K = |c|_K \, \|x\|_K$. -/
@[simp, grind =] theorem localVecNorm_smul {n : ℕ} (c : K) (x : Fin n → K) :
    localVecNorm K (c • x) = normalizedAbsoluteValue K c * localVecNorm K x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · refine le_antisymm (localVecNorm_smul_le c x) ?_
    have hinv : localVecNorm K x ≤
        (normalizedAbsoluteValue K c)⁻¹ * localVecNorm K (c • x) := by
      simpa [hc, map_inv₀] using localVecNorm_smul_le c⁻¹ (c • x)
    exact (mul_le_mul_of_nonneg_left hinv zero_le).trans_eq (by
      rw [← mul_assoc, mul_inv_cancel₀ ((normalizedAbsoluteValue K).ne_zero_iff.mpr hc), one_mul])

/-- Negation preserves `localVecNorm`. -/
@[simp, grind =] theorem localVecNorm_neg {n : ℕ} (x : Fin n → K) :
    localVecNorm K (-x) = localVecNorm K x := by
  have h1 : normalizedAbsoluteValue K (-1 : K) = 1 :=
    (normalizedAbsoluteValue_eq_one_iff (-1 : K)).mpr (by simp)
  rw [← neg_one_smul K x, localVecNorm_smul, h1, one_mul]

/-- The vector norm of a single-coordinate vector `Pi.single i a` is `|a|_K`. -/
@[simp, grind =] theorem localVecNorm_single {n : ℕ} (i : Fin n) (a : K) :
    localVecNorm K (Pi.single i a) = normalizedAbsoluteValue K a := by
  refine le_antisymm ?_ (by simpa using normalizedAbsoluteValue_le_localVecNorm (Pi.single i a) i)
  rw [localVecNorm_apply, Finset.sup_le_iff]; intro j _
  by_cases hji : j = i
  · subst hji; simp
  · simp [Pi.single_eq_of_ne hji]

/-- Upper bound characterization: $\|x\|_K \le r \iff \forall i,\, |x_i|_K \le r$. -/
theorem localVecNorm_le_iff {n : ℕ} {x : Fin n → K} {r : ℚ≥0} :
    localVecNorm K x ≤ r ↔ ∀ i : Fin n, normalizedAbsoluteValue K (x i) ≤ r := by
  simp [localVecNorm_apply]

/-- Strong triangle inequality (ultrametric inequality) for `localVecNorm`. -/
theorem isNonarchimedean_localVecNorm {n : ℕ} (x y : Fin n → K) :
    localVecNorm K (x + y) ≤ max (localVecNorm K x) (localVecNorm K y) :=
  localVecNorm_le_iff.mpr fun i ↦
    (isNonarchimedean_normalizedAbsoluteValue (x i) (y i)).trans
      (max_le_max (normalizedAbsoluteValue_le_localVecNorm x i)
        (normalizedAbsoluteValue_le_localVecNorm y i))

/-- Membership in `integerBox K (Fin n)` is equivalent to $\|x\|_K \le 1$. -/
theorem mem_integerBox_iff_localVecNorm_le_one {n : ℕ} {x : Fin n → K} :
    x ∈ integerBox K (Fin n) ↔ localVecNorm K x ≤ 1 := by
  rw [mem_integerBox, localVecNorm_le_iff]
  exact forall_congr' fun i ↦ mem_integer_iff_normalizedAbsoluteValue_le_one (x i)

/-- Membership in `localLatticeBox K n k` is equivalent to $\|x\|_K \le q^{-k}$. -/
theorem mem_localLatticeBox_iff_localVecNorm_le {n : ℕ} {k : ℤ} {x : Fin n → K} :
    x ∈ localLatticeBox K n k ↔ localVecNorm K x ≤ (Nat.card 𝓀[K] : ℚ≥0) ^ (-k) := by
  rw [mem_localLatticeBox_iff, localVecNorm_le_iff]
  exact forall_congr' fun i ↦ mem_valuationBall_iff_normalizedAbsoluteValue_le

/-- Ultrametric equality: if $\|y\|_K < \|x\|_K$, then $\|x + y\|_K = \|x\|_K$. -/
theorem localVecNorm_eq_of_lt {n : ℕ} {x y : Fin n → K}
    (h : localVecNorm K y < localVecNorm K x) :
    localVecNorm K (x + y) = localVecNorm K x := by
  refine le_antisymm ((isNonarchimedean_localVecNorm x y).trans (max_le le_rfl h.le)) ?_
  have hback : localVecNorm K x ≤ max (localVecNorm K (x + y)) (localVecNorm K y) := by
    simpa [localVecNorm_neg] using isNonarchimedean_localVecNorm (x + y) (-y)
  exact (le_max_iff.mp hback).resolve_right (not_le_of_gt h)

/-- Ultrametric invariance under small perturbations: if $\|x - y\|_K < \|x\|_K$, then
$\|y\|_K = \|x\|_K$. -/
theorem localVecNorm_sub_eq_of_lt {n : ℕ} {x y : Fin n → K}
    (h : localVecNorm K (x - y) < localVecNorm K x) :
    localVecNorm K y = localVecNorm K x := by
  have h' : localVecNorm K (y - x) < localVecNorm K x := by
    rwa [← neg_sub x y, localVecNorm_neg]
  have heq := localVecNorm_eq_of_lt h'
  rwa [show x + (y - x) = y by abel] at heq

/-- On $K^n$ with $1 \le n$, `localVecNorm` attains its supremum at some coordinate. -/
theorem exists_coord_localVecNorm_eq {n : ℕ} (hn : 1 ≤ n) (x : Fin n → K) :
    ∃ i : Fin n, normalizedAbsoluteValue K (x i) = localVecNorm K x := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne fun i ↦ normalizedAbsoluteValue K (x i)
  exact ⟨i, hi.symm.trans (by rw [localVecNorm_apply]; exact Finset.sup'_eq_sup hne _)⟩

private lemma dist_localVecNorm_le {n : ℕ} (x y : Fin n → K) :
    dist (localVecNorm K x) (localVecNorm K y) ≤ (localVecNorm K (x - y) : ℝ) := by
  have hle (a b : Fin n → K) :
      localVecNorm K a ≤ localVecNorm K b + localVecNorm K (a - b) := by
    have h := isNonarchimedean_localVecNorm b (a - b); rw [add_sub_cancel] at h
    exact h.trans (max_le (le_add_of_nonneg_right zero_le) (le_add_of_nonneg_left zero_le))
  have hxy_r : (localVecNorm K x : ℝ) ≤ (localVecNorm K y : ℝ) + localVecNorm K (x - y) := by
    exact_mod_cast hle x y
  have hyx_r : (localVecNorm K y : ℝ) ≤ (localVecNorm K x : ℝ) + localVecNorm K (x - y) := by
    have := hle y x; rw [← neg_sub x y, localVecNorm_neg] at this; exact_mod_cast this
  simp only [NNRat.dist_eq, Rat.dist_eq, abs_le]; push_cast; exact ⟨by linarith, by linarith⟩

variable (K) in
/-- Continuity of `localVecNorm` on $K^n$ with values in $\mathbb{Q}_{\ge 0}$. -/
@[fun_prop] theorem continuous_localVecNorm (n : ℕ) :
    Continuous (localVecNorm K : (Fin n → K) → ℚ≥0) := by
  rw [continuous_iff_continuousAt]; intro x₀; rw [Metric.continuousAt_iff']; intro ε hε
  have hq1 : (1 : ℝ) < Nat.card 𝓀[K] := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hq1)
  refine mem_of_superset (((isOpen_localLatticeBox (F := K) n k).vadd x₀).mem_nhds
    ⟨0, zero_mem _, add_zero x₀⟩) ?_
  rintro y ⟨u, hu, rfl⟩; dsimp only; rw [vadd_eq_add]
  have hle : (localVecNorm K (x₀ + u - x₀) : ℝ) ≤ ((Nat.card 𝓀[K] : ℝ)⁻¹) ^ k := by
    have h1 := mem_localLatticeBox_iff_localVecNorm_le.mp hu
    rw [add_sub_cancel_left]
    have hq_eq : ((Nat.card 𝓀[K] : ℚ≥0) ^ (-(k : ℤ)) : ℝ) = ((Nat.card 𝓀[K] : ℝ)⁻¹) ^ k := by
      push_cast; rw [zpow_neg, zpow_natCast, inv_pow]
    exact hq_eq ▸ by exact_mod_cast h1
  exact (dist_localVecNorm_le (x₀ + u) x₀).trans_lt (hle.trans_lt hk)
end VectorNorm

/-! ### Inhomogeneous Bracket $\langle x \rangle_K = \max(1, \|x\|_K)$ -/

section VectorBracket
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

variable (K) in
/-- The inhomogeneous bracket $\langle x \rangle_K = \max(1, \|x\|_K) \in \mathbb{R}$
on $K^n$. -/
noncomputable def localVecBracket {n : ℕ} (x : Fin n → K) : ℝ := max 1 (localVecNorm K x : ℝ)

/-- Defining formula for `localVecBracket`. -/
theorem localVecBracket_def {n : ℕ} (x : Fin n → K) :
    localVecBracket K x = max 1 (localVecNorm K x : ℝ) := by rfl

/-- The bracket $\langle x \rangle_K$ is always at least $1$. -/
theorem one_le_localVecBracket {n : ℕ} (x : Fin n → K) : 1 ≤ localVecBracket K x :=
  le_max_left _ _

/-- The bracket $\langle x \rangle_K$ is strictly positive everywhere. -/
theorem localVecBracket_pos {n : ℕ} (x : Fin n → K) : 0 < localVecBracket K x :=
  zero_lt_one.trans_le (one_le_localVecBracket x)

variable (K) in
/-- The bracket of $0 \in K^n$ is $1$. -/
@[simp, grind =] theorem localVecBracket_zero (n : ℕ) :
    localVecBracket K (0 : Fin n → K) = 1 := by simp [localVecBracket_def]

/-- Negation preserves `localVecBracket`. -/
@[simp, grind =] theorem localVecBracket_neg {n : ℕ} (x : Fin n → K) :
    localVecBracket K (-x) = localVecBracket K x := by simp [localVecBracket_def]

/-- The bracket equals $1$ on `Fin 0 → K`. -/
@[simp, grind =] theorem localVecBracket_fin_zero (x : Fin 0 → K) :
    localVecBracket K x = 1 := by simp [localVecBracket_def]

/-- Characterization $\langle x \rangle_K = 1 \iff \|x\|_K \le 1$. -/
@[simp, grind =] theorem localVecBracket_eq_one_iff {n : ℕ} {x : Fin n → K} :
    localVecBracket K x = 1 ↔ localVecNorm K x ≤ 1 := by
  rw [localVecBracket_def, max_eq_left_iff]; exact_mod_cast Iff.rfl

/-- Characterization $\langle x \rangle_K = 1 \iff x \in \mathcal{O}_K^n$. -/
theorem localVecBracket_eq_one_iff_mem_integerBox {n : ℕ} {x : Fin n → K} :
    localVecBracket K x = 1 ↔ x ∈ integerBox K (Fin n) :=
  localVecBracket_eq_one_iff.trans mem_integerBox_iff_localVecNorm_le_one.symm

/-- The vector norm is dominated by `localVecBracket`: $\|x\|_K \le \langle x \rangle_K$. -/
theorem localVecNorm_le_localVecBracket {n : ℕ} (x : Fin n → K) :
    (localVecNorm K x : ℝ) ≤ localVecBracket K x := le_max_right _ _

/-- Ultrametric inequality:
$\langle x + y \rangle_K \le \max(\langle x \rangle_K, \langle y \rangle_K)$. -/
theorem isNonarchimedean_localVecBracket {n : ℕ} (x y : Fin n → K) :
    localVecBracket K (x + y) ≤ max (localVecBracket K x) (localVecBracket K y) := by
  rw [localVecBracket_def, max_le_iff]
  refine ⟨le_max_of_le_left (one_le_localVecBracket x), ?_⟩
  have hna :
      (localVecNorm K (x + y) : ℝ) ≤ max (localVecNorm K x : ℝ) (localVecNorm K y : ℝ) := by
    exact_mod_cast isNonarchimedean_localVecNorm x y
  exact hna.trans
    (max_le_max (localVecNorm_le_localVecBracket x) (localVecNorm_le_localVecBracket y))

/-- Subadditivity: $\langle x + y \rangle_K \le \langle x \rangle_K + \langle y \rangle_K$. -/
theorem localVecBracket_add_le {n : ℕ} (x y : Fin n → K) :
    localVecBracket K (x + y) ≤ localVecBracket K x + localVecBracket K y :=
  (isNonarchimedean_localVecBracket x y).trans (max_le
    (le_add_of_nonneg_right (localVecBracket_pos y).le)
    (le_add_of_nonneg_left (localVecBracket_pos x).le))

/-- Multiplicative Peetre inequality:
$\langle x + y \rangle_K \le \langle x \rangle_K \, \langle y \rangle_K$. -/
theorem localVecBracket_add_le_mul {n : ℕ} (x y : Fin n → K) :
    localVecBracket K (x + y) ≤ localVecBracket K x * localVecBracket K y :=
  (isNonarchimedean_localVecBracket x y).trans (max_le
    (le_mul_of_one_le_right (localVecBracket_pos x).le (one_le_localVecBracket y))
    (le_mul_of_one_le_left (localVecBracket_pos y).le (one_le_localVecBracket x)))

variable (K) in
/-- Continuity of `localVecBracket` on $K^n$. -/
@[fun_prop] theorem continuous_localVecBracket (n : ℕ) :
    Continuous (localVecBracket K : (Fin n → K) → ℝ) := by
  have hcast : Continuous (fun q : ℚ≥0 ↦ (q : ℝ)) :=
    continuous_iff_continuousAt.mpr fun q ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun hr ↦ by simp [NNRat.dist_eq, Rat.dist_eq, Real.dist_eq]⟩
  exact continuous_const.max (hcast.comp (continuous_localVecNorm K n))
end VectorBracket

/-! ### Valuation Spheres on $K^n$ -/

section VectorSpheres
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

variable (K) in
/-- The valuation sphere $S_K^n(k) = \{x \in K^n \mid \|x\|_K = q^{-k}\}$ of level
$k \in \mathbb{Z}$. -/
def localVecSphere (n : ℕ) (k : ℤ) : Set (Fin n → K) :=
  {x | localVecNorm K x = (Nat.card 𝓀[K] : ℚ≥0) ^ (-k)}

variable (K) in
/-- Defining formula for `localVecSphere`. -/
theorem localVecSphere_def (n : ℕ) (k : ℤ) :
    localVecSphere K n k = {x | localVecNorm K x = (Nat.card 𝓀[K] : ℚ≥0) ^ (-k)} := by rfl

/-- Membership characterization of `localVecSphere K n k`. -/
@[simp, grind =] theorem mem_localVecSphere_iff {n : ℕ} {k : ℤ} {x : Fin n → K} :
    x ∈ localVecSphere K n k ↔ localVecNorm K x = (Nat.card 𝓀[K] : ℚ≥0) ^ (-k) := by rfl

/-- Zero does not belong to any valuation sphere `localVecSphere K n k`. -/
theorem zero_notMem_localVecSphere (n : ℕ) (k : ℤ) :
    (0 : Fin n → K) ∉ localVecSphere K n k := by
  rw [mem_localVecSphere_iff, localVecNorm_zero]
  exact (zpow_ne_zero (-k) (Nat.cast_ne_zero.mpr Nat.card_pos.ne')).symm

/-- Shell decomposition:
$S_K^n(k) = (\varpi^k \mathcal{O}_K)^n \setminus (\varpi^{k+1} \mathcal{O}_K)^n$. -/
theorem localVecSphere_eq_sdiff (n : ℕ) (k : ℤ) :
    localVecSphere K n k =
      (localLatticeBox K n k : Set (Fin n → K)) \
        (localLatticeBox K n (k + 1) : Set (Fin n → K)) := by
  have hq1 : (1 : ℚ≥0) < Nat.card 𝓀[K] := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  ext x; rw [Set.mem_sdiff, SetLike.mem_coe, SetLike.mem_coe, mem_localVecSphere_iff,
    mem_localLatticeBox_iff_localVecNorm_le, mem_localLatticeBox_iff_localVecNorm_le, not_le]
  constructor
  · intro hx; rw [hx]; exact ⟨le_rfl, (zpow_lt_zpow_iff_right₀ hq1).mpr (by omega)⟩
  · rintro ⟨hle, hlt⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact (not_lt_of_ge zero_le (localVecNorm_fin_zero x ▸ hlt)).elim
    · obtain ⟨i, hi⟩ := exists_coord_localVecNorm_eq hn x
      have hxi0 : x i ≠ 0 := fun h0 ↦ by
        rw [h0, map_zero] at hi; exact not_lt_of_ge zero_le (hi.symm ▸ hlt)
      set m : ℤ := (normalizedValuation K (Units.mk0 (x i) hxi0)).toAdd
      have hnorm : localVecNorm K x = (Nat.card 𝓀[K] : ℚ≥0) ^ (-m) := by
        rw [← hi, normalizedAbsoluteValue_apply_ne_zero (x i) hxi0]
      rw [hnorm] at hle hlt ⊢; rw [zpow_le_zpow_iff_right₀ hq1] at hle
      rw [zpow_lt_zpow_iff_right₀ hq1] at hlt; congr 1; omega

/-- Every valuation sphere `localVecSphere K n k` is open in $K^n$. -/
theorem isOpen_localVecSphere (n : ℕ) (k : ℤ) : IsOpen (localVecSphere K n k) := by
  rw [localVecSphere_eq_sdiff]
  exact (isOpen_localLatticeBox n k).sdiff
    (isCompact_localLatticeBox n (k + 1)).isClosed

/-- Every valuation sphere `localVecSphere K n k` is compact in $K^n$. -/
theorem isCompact_localVecSphere (n : ℕ) (k : ℤ) : IsCompact (localVecSphere K n k) := by
  rw [localVecSphere_eq_sdiff]
  exact (isCompact_localLatticeBox n k).diff (isOpen_localLatticeBox n (k + 1))

/-- Every valuation sphere `localVecSphere K n k` is measurable in $K^n$. -/
theorem measurableSet_localVecSphere (n : ℕ) [MeasurableSpace (Fin n → K)]
    [OpensMeasurableSpace (Fin n → K)] (k : ℤ) : MeasurableSet (localVecSphere K n k) :=
  (isOpen_localVecSphere n k).measurableSet

/-- Distinct valuation spheres `localVecSphere K n k` are pairwise disjoint. -/
theorem pairwiseDisjoint_localVecSphere (n : ℕ) :
    Pairwise (Function.onFun Disjoint (localVecSphere K n)) := by
  have hq0 : (0 : ℚ≥0) < Nat.card 𝓀[K] := Nat.cast_pos.mpr Nat.card_pos
  have hq1 : (Nat.card 𝓀[K] : ℚ≥0) ≠ 1 := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K]).ne'
  intro k₁ k₂ hne; refine disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
  rw [mem_localVecSphere_iff] at hx₁ hx₂
  have heq := hx₁.symm.trans hx₂; rw [zpow_right_inj₀ hq0 hq1] at heq; omega

/-- Punctured space decomposition:
$K^n \setminus \{0\} = \bigcup_{k \in \mathbb{Z}} S_K^n(k)$. -/
theorem compl_singleton_zero_eq_iUnion_localVecSphere (n : ℕ) :
    ({0} : Set (Fin n → K))ᶜ = ⋃ k : ℤ, localVecSphere K n k := by
  ext x; rw [mem_compl_iff, mem_singleton_iff, mem_iUnion]
  refine ⟨fun hx0 ↦ ?_, fun ⟨k, hk⟩ h0 ↦ zero_notMem_localVecSphere n k (h0 ▸ hk)⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (hx0 (Subsingleton.elim x 0)).elim
  · obtain ⟨i, hi⟩ := exists_coord_localVecNorm_eq hn x
    have hxi0 : x i ≠ 0 := fun h0 ↦
      hx0 (localVecNorm_eq_zero_iff.mp (hi.symm.trans (by simp [h0])))
    refine ⟨(normalizedValuation K (Units.mk0 (x i) hxi0)).toAdd, ?_⟩
    rw [mem_localVecSphere_iff, ← hi, normalizedAbsoluteValue_apply_ne_zero (x i) hxi0]
end VectorSpheres

/-! ### Normalized Product Haar Measure on $K^n$ -/

section ProductHaar
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

variable (K) in
/-- The integer box $\mathcal{O}_K^n \subseteq K^n$, bundled in
`PositiveCompacts (Fin n → K)`. -/
noncomputable def integerBoxPositiveCompacts (n : ℕ) :
    TopologicalSpace.PositiveCompacts (Fin n → K) :=
  ⟨⟨integerBox K (Fin n), isCompact_integerBox⟩, by
    rw [isOpen_integerBox.interior_eq]; exact ⟨0, mem_integerBox.mpr fun _ ↦ zero_mem _⟩⟩

variable (K) in
/-- Defining formula for `integerBoxPositiveCompacts`. -/
theorem integerBoxPositiveCompacts_def (n : ℕ) :
    integerBoxPositiveCompacts K n =
      ⟨⟨integerBox K (Fin n), isCompact_integerBox⟩, by
        rw [isOpen_integerBox.interior_eq]
        exact ⟨0, mem_integerBox.mpr fun _ ↦ zero_mem _⟩⟩ := by rfl

/-- The underlying set of `integerBoxPositiveCompacts K n` is `integerBox K (Fin n)`. -/
@[simp, grind =] theorem coe_integerBoxPositiveCompacts (n : ℕ) :
    (integerBoxPositiveCompacts K n : Set (Fin n → K)) = integerBox K (Fin n) := by rfl

section HaarAPI
variable (K) in
/-- The canonical regular additive Haar measure on $K^n$ normalized by
$\mu_{K^n}(\mathcal{O}_K^n) = 1$. -/
noncomputable def localVecHaar (n : ℕ) [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)] :
    Measure (Fin n → K) :=
  Measure.addHaarMeasure (integerBoxPositiveCompacts K n)

variable (K) in
/-- Defining formula for `localVecHaar`. -/
theorem localVecHaar_def (n : ℕ) [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)] :
    localVecHaar K n = Measure.addHaarMeasure (integerBoxPositiveCompacts K n) := by rfl

/-- `localVecHaar K n` is an additive Haar measure on $K^n$. -/
instance instIsAddHaarMeasureLocalVecHaar (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] : IsAddHaarMeasure (localVecHaar K n) :=
  isAddHaarMeasure_addHaarMeasure (integerBoxPositiveCompacts K n)

/-- `localVecHaar K n` is a regular Borel measure on $K^n$. -/
instance instRegularLocalVecHaar (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] : Regular (localVecHaar K n) := regular_addHaarMeasure

/-- `localVecHaar K n` is $\sigma$-finite on $K^n$. -/
instance instSigmaFiniteLocalVecHaar (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] : SigmaFinite (localVecHaar K n) :=
  sigmaFinite_addHaarMeasure

variable (K) in
/-- `localVecHaar K n` assigns measure $1$ to $\mathcal{O}_K^n$. -/
@[simp, grind =] theorem localVecHaar_integerBox (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] : localVecHaar K n (integerBox K (Fin n)) = 1 :=
  addHaarMeasure_self

variable (K) in
/-- A $\sigma$-finite left-invariant measure $\mu$ on $K^n$ equals `localVecHaar K n` iff
$\mu(\mathcal{O}_K^n) = 1$. -/
theorem localVecHaar_eq_iff (n : ℕ) [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    (μ : Measure (Fin n → K)) [SigmaFinite μ] [IsAddLeftInvariant μ] :
    localVecHaar K n = μ ↔ μ (integerBox K (Fin n)) = 1 :=
  addHaarMeasure_eq_iff (integerBoxPositiveCompacts K n) μ

variable (K) in
/-- Uniqueness of `localVecHaar K n` among $\sigma$-finite additive left-invariant measures giving
mass $1$ to $\mathcal{O}_K^n$. -/
theorem eq_localVecHaar_of_measure_integerBox_eq_one (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (μ : Measure (Fin n → K)) [SigmaFinite μ] [IsAddLeftInvariant μ]
    (hμ : μ (integerBox K (Fin n)) = 1) : μ = localVecHaar K n :=
  ((localVecHaar_eq_iff K n μ).mpr hμ).symm

variable (K) in
/-- Product measure identification: under the product Borel $\sigma$-algebra on $K^n$ (which
equals `borel (Fin n → K)` since $K$ is second countable), `localVecHaar K n` equals the $n$-fold
product of `localAddHaar K`. -/
theorem localVecHaar_eq_pi (n : ℕ) [MeasurableSpace K] [BorelSpace K] :
    localVecHaar K n = Measure.pi fun _ : Fin n ↦ localAddHaar K := by
  refine (localVecHaar_eq_iff K n (Measure.pi fun _ : Fin n ↦ localAddHaar K)).mpr ?_
  rw [integerBox_def, Measure.pi_pi]; simp [localAddHaar_integer]

private lemma localVecHaar_apply_congr (n : ℕ) {m₁ m₂ : MeasurableSpace (Fin n → K)}
    (hm : m₁ = m₂) [h₁ : @BorelSpace (Fin n → K) _ m₁] [h₂ : @BorelSpace (Fin n → K) _ m₂]
    (s : Set (Fin n → K)) :
    @localVecHaar K _ _ _ _ n m₁ h₁ s = @localVecHaar K _ _ _ _ n m₂ h₂ s := by subst hm; rfl

/-- Setwise product measure identification: for any Borel $\sigma$-algebras on $K$ and $K^n$,
`localVecHaar K n s` equals `(Measure.pi fun _ : Fin n ↦ localAddHaar K) s`. -/
theorem localVecHaar_apply_eq_pi (n : ℕ) [MeasurableSpace K] [BorelSpace K]
    [mPi : MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)] (s : Set (Fin n → K)) :
    localVecHaar K n s = Measure.pi (fun _ : Fin n ↦ localAddHaar K) s := by
  have hm : mPi = MeasurableSpace.pi :=
    BorelSpace.measurable_eq.trans Pi.borelSpace.measurable_eq.symm
  rw [localVecHaar_apply_congr n hm s, localVecHaar_eq_pi]

private lemma coe_localLatticeBox_eq_univ_pi (n : ℕ) (k : ℤ) :
    (localLatticeBox K n k : Set (Fin n → K)) =
      Set.univ.pi fun _ : Fin n ↦ valuationBall K k := by ext x; simp [mem_localLatticeBox_iff]

private lemma cast_nnrat_zpow_residueCard (m : ℤ) :
    (((Nat.card 𝓀[K] : ℚ≥0) ^ m : ℚ≥0) : ℝ≥0∞) = (Nat.card 𝓀[K] : ℝ≥0∞) ^ m := by
  change (((((Nat.card 𝓀[K] : ℚ≥0) ^ m) : ℚ≥0) : ℝ≥0) : ℝ≥0∞) = _
  rw [NNRat.cast_zpow, NNRat.cast_natCast,
    ENNReal.coe_zpow (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), ENNReal.coe_natCast]

private lemma toReal_residueCard_zpow (m : ℤ) :
    ((Nat.card 𝓀[K] : ℝ≥0∞) ^ m).toReal = (Nat.card 𝓀[K] : ℝ) ^ m := by
  have hq0 : (Nat.card 𝓀[K] : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [← ENNReal.coe_natCast, ← ENNReal.coe_zpow hq0, ENNReal.coe_toReal]; push_cast; rfl

/-- Exact volume of a coordinate lattice box:
$\mu_{K^n}((\varpi^k \mathcal{O}_K)^n) = q^{-n k}$. -/
@[simp, grind =] theorem localVecHaar_localLatticeBox (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (k : ℤ) :
    localVecHaar K n (localLatticeBox K n k : Set (Fin n → K)) =
      (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-((n : ℤ) * k)) := by
  borelize K; rw [localVecHaar_apply_eq_pi, coe_localLatticeBox_eq_univ_pi, Measure.pi_pi]
  simp_rw [localAddHaar_valuationBall]; rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hq_nn : (Nat.card 𝓀[K] : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  change (((Nat.card 𝓀[K] : ℝ≥0) : ℝ≥0∞) ^ (-k)) ^ n =
    ((Nat.card 𝓀[K] : ℝ≥0) : ℝ≥0∞) ^ (-((n : ℤ) * k))
  rw [← ENNReal.coe_zpow hq_nn, ← ENNReal.coe_pow, ← zpow_natCast, ← zpow_mul,
    ENNReal.coe_zpow hq_nn, neg_mul, mul_comm k n]

/-- Exact volume of a valuation sphere:
$\mu_{K^n}(S_K^n(k)) = (1 - q^{-n}) \, q^{-n k}$. -/
@[simp, grind =] theorem localVecHaar_localVecSphere (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (k : ℤ) :
    localVecHaar K n (localVecSphere K n k) =
      (1 - (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-(n : ℤ))) *
        (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-((n : ℤ) * k)) := by
  have hq0 : (Nat.card 𝓀[K] : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hq_top : (Nat.card 𝓀[K] : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hfin : localVecHaar K n (localLatticeBox K n (k + 1) : Set (Fin n → K)) ≠ ∞ := by
    rw [localVecHaar_localLatticeBox]; exact ENNReal.zpow_ne_top hq0 hq_top _
  rw [localVecSphere_eq_sdiff,
    measure_sdiff (localLatticeBox_antitone n (by omega))
      (isOpen_localLatticeBox n (k + 1)).measurableSet.nullMeasurableSet hfin,
    localVecHaar_localLatticeBox, localVecHaar_localLatticeBox,
    show -((n : ℤ) * (k + 1)) = -(n : ℤ) + -((n : ℤ) * k) by ring,
    ENNReal.zpow_add hq0 hq_top,
    ENNReal.sub_mul (fun _ _ ↦ ENNReal.zpow_ne_top hq0 hq_top _), one_mul]

/-- Singletons in $K^n$ ($1 \le n$) have measure zero under `localVecHaar K n`. -/
theorem localVecHaar_singleton_eq_zero {n : ℕ} (hn : 1 ≤ n) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (x : Fin n → K) :
    localVecHaar K n ({x} : Set (Fin n → K)) = 0 := by
  borelize K; rw [localVecHaar_apply_eq_pi, Measure.pi_singleton]
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩)
    (addHaar_singleton_eq_zero_of_isNonarchimedeanLocalField
      (localAddHaar K) (x ⟨0, hn⟩))

/-- Scalar dilation law for `localVecHaar`:
$\mu_{K^n}(c \cdot E) = |c|_K^n \, \mu_{K^n}(E)$ for all $c \in K$ and $E \subseteq K^n$. -/
theorem localVecHaar_smul {n : ℕ} [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    (c : K) (E : Set (Fin n → K)) :
    localVecHaar K n (c • E) = (normalizedAbsoluteValue K c : ℝ≥0∞) ^ n * localVecHaar K n E := by
  rcases eq_or_ne c 0 with rfl | hc
  · have hcast0 : ((normalizedAbsoluteValue K (0 : K) : ℚ≥0) : ℝ≥0∞) = 0 := by
      change (((normalizedAbsoluteValue K (0 : K) : ℚ≥0) : ℝ≥0) : ℝ≥0∞) = 0
      rw [map_zero, NNRat.cast_zero, ENNReal.coe_zero]
    rw [hcast0]; rcases E.eq_empty_or_nonempty with rfl | hE
    · simp
    · have h0 : (0 : K) • E = ({0} : Set (Fin n → K)) := zero_smul_set hE
      rw [h0]; rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hE_eq : E = {(0 : Fin 0 → K)} := by
          ext x; exact ⟨fun _ ↦ Subsingleton.elim x 0,
            fun hx ↦ hx.symm ▸ (Subsingleton.elim hE.some 0 ▸ hE.some_mem)⟩
        rw [hE_eq, pow_zero, one_mul]
      · rw [localVecHaar_singleton_eq_zero hn, zero_pow hn.ne', zero_mul]
  · let e_add : (Fin n → K) ≃+ (Fin n → K) :=
      { toFun := fun x ↦ c⁻¹ • x, invFun := fun x ↦ c • x,
        left_inv := fun x ↦ by simp [hc], right_inv := fun x ↦ by simp [hc],
        map_add' := fun x y ↦ smul_add c⁻¹ x y }
    let e : (Fin n → K) ≃ₜ (Fin n → K) := Homeomorph.smulOfNeZero c⁻¹ (inv_ne_zero hc)
    let ν : Measure (Fin n → K) := (localVecHaar K n).map e
    have hν_haar : ν.IsAddHaarMeasure := e_add.isAddHaarMeasure_map
      (localVecHaar K n) (continuous_const_smul c⁻¹) (continuous_const_smul c)
    have hν_apply (s : Set (Fin n → K)) : ν s = localVecHaar K n (c • s) := by
      change (localVecHaar K n).map e s = localVecHaar K n (c • s)
      rw [← e.toMeasurableEquiv_coe, MeasurableEquiv.map_apply,
        e.toMeasurableEquiv_coe, ← e.image_symm]
      congr 1; ext x; simp [e, inv_inv]
    set k : ℤ := (normalizedValuation K (Units.mk0 c hc)).toAdd
    have hbox : c • integerBox K (Fin n) = (localLatticeBox K n k : Set (Fin n → K)) := by
      ext x
      rw [mem_smul_set_iff_inv_smul_mem₀ hc, SetLike.mem_coe,
        mem_integerBox_iff_localVecNorm_le_one, mem_localLatticeBox_iff_localVecNorm_le,
        localVecNorm_smul, map_inv₀, ← normalizedAbsoluteValue_apply_ne_zero c hc,
        inv_mul_le_iff₀ ((normalizedAbsoluteValue K).pos hc), mul_one]
    have huniq := addHaarMeasure_unique ν (integerBoxPositiveCompacts K n)
    have hbox_meas : ν (integerBox K (Fin n)) = (normalizedAbsoluteValue K c : ℝ≥0∞) ^ n := by
      rw [hν_apply, hbox, localVecHaar_localLatticeBox,
        normalizedAbsoluteValue_apply_ne_zero c hc, cast_nnrat_zpow_residueCard]
      have hq_nn : (Nat.card 𝓀[K] : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
      rw [← ENNReal.coe_natCast, ← ENNReal.coe_zpow hq_nn, ← ENNReal.coe_zpow hq_nn,
        ← ENNReal.coe_pow, ENNReal.coe_inj, ← zpow_natCast, ← zpow_mul, neg_mul, mul_comm k n]
    rw [coe_integerBoxPositiveCompacts, hbox_meas, ← localVecHaar_def] at huniq
    have hE := DFunLike.congr_fun huniq E
    rwa [_root_.smul_apply, smul_eq_mul, hν_apply] at hE

/-- Real volume of `localLatticeBox K n k` under `localVecHaar K n`. -/
theorem localVecHaar_real_localLatticeBox (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (k : ℤ) :
    (localVecHaar K n).real (localLatticeBox K n k : Set (Fin n → K)) =
      (Nat.card 𝓀[K] : ℝ) ^ (-((n : ℤ) * k)) := by
  rw [Measure.real, localVecHaar_localLatticeBox, toReal_residueCard_zpow]

/-- Real volume of `localVecSphere K n k` under `localVecHaar K n`. -/
theorem localVecHaar_real_localVecSphere (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (k : ℤ) :
    (localVecHaar K n).real (localVecSphere K n k) =
      (1 - (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ))) * (Nat.card 𝓀[K] : ℝ) ^ (-((n : ℤ) * k)) := by
  have hle1 : (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-(n : ℤ)) ≤ 1 := by
    rw [ENNReal.zpow_neg, ENNReal.inv_le_one]
    exact_mod_cast Nat.one_le_pow n _ Nat.card_pos
  rw [Measure.real, localVecHaar_localVecSphere, ENNReal.toReal_mul,
    ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top, ENNReal.toReal_one,
    toReal_residueCard_zpow, toReal_residueCard_zpow]
end HaarAPI

end ProductHaar

/-! ### Concrete Non-Vacuity Check on $\mathbb{Q}_2$ and $\mathbb{Q}_2^2$ -/

section ConcreteWitnesses

/-- Concrete non-vacuity and normalization check on $\mathbb{Q}_2$ and $\mathbb{Q}_2^2$:
verifies `Nontrivial (Fin 2 → ℚ_[2])`, `localVecNorm`, `localVecBracket`, `integerBox`,
`localVecSphere`, and exact `localVecHaar` / real volumes of `integerBox`, `localLatticeBox`,
and `localVecSphere`. -/
theorem localVecNorm_padic_two_witness :
    let _ : MeasurableSpace (Fin 2 → ℚ_[2]) := borel (Fin 2 → ℚ_[2])
    have _ : BorelSpace (Fin 2 → ℚ_[2]) := ⟨rfl⟩
    Nontrivial (Fin 2 → ℚ_[2]) ∧
      localVecNorm ℚ_[2] ![(2 : ℚ_[2]), (1 : ℚ_[2])] = 1 ∧
      localVecBracket ℚ_[2] ![(2 : ℚ_[2]), (1 : ℚ_[2])] = 1 ∧
      ![(2 : ℚ_[2]), (1 : ℚ_[2])] ∈ integerBox ℚ_[2] (Fin 2) ∧
      ![(2 : ℚ_[2]), (1 : ℚ_[2])] ∈ localVecSphere ℚ_[2] 2 0 ∧
      localVecNorm ℚ_[2] ![(2 : ℚ_[2]), (2 : ℚ_[2])⁻¹] = 2 ∧
      localVecBracket ℚ_[2] ![(2 : ℚ_[2]), (2 : ℚ_[2])⁻¹] = 2 ∧
      ![(2 : ℚ_[2]), (2 : ℚ_[2])⁻¹] ∉ integerBox ℚ_[2] (Fin 2) ∧
      ![(2 : ℚ_[2]), (2 : ℚ_[2])⁻¹] ∈ localVecSphere ℚ_[2] 2 (-1) ∧
      localVecHaar ℚ_[2] 2 (integerBox ℚ_[2] (Fin 2)) = 1 ∧
      localVecHaar ℚ_[2] 2 (localLatticeBox ℚ_[2] 2 1 : Set (Fin 2 → ℚ_[2])) = (4 : ℝ≥0∞)⁻¹ ∧
      localVecHaar ℚ_[2] 2 (localVecSphere ℚ_[2] 2 0) = 3 / 4 ∧
      (localVecHaar ℚ_[2] 2).real (localVecSphere ℚ_[2] 2 0) = 3 / 4 := by
  let _ : MeasurableSpace (Fin 2 → ℚ_[2]) := borel (Fin 2 → ℚ_[2])
  have _ : BorelSpace (Fin 2 → ℚ_[2]) := ⟨rfl⟩
  have h2_abs : normalizedAbsoluteValue ℚ_[2] (2 : ℚ_[2]) = 2⁻¹ := by
    apply (NNRat.cast_strictMono (K := ℝ)).injective
    have h1 : (‖((2 : ℕ) : ℚ_[2])‖₊ : ℝ) = ((2⁻¹ : ℚ≥0) : ℝ) := by
      change ‖((2 : ℕ) : ℚ_[2])‖ = _; rw [Padic.norm_p]; norm_num
    have h2 : ((normalizedAbsoluteValue ℚ_[2] (2 : ℚ_[2]) : ℝ≥0) : ℝ) = ((2⁻¹ : ℚ≥0) : ℝ) :=
      (congrArg NNReal.toReal
        (_root_.Padic.normalizedAbsoluteValue_eq_nnnorm 2 2)).trans h1
    exact_mod_cast h2
  have h1_abs : normalizedAbsoluteValue ℚ_[2] (1 : ℚ_[2]) = 1 := map_one _
  have hinv_abs : normalizedAbsoluteValue ℚ_[2] ((2 : ℚ_[2])⁻¹) = 2 := by
    rw [map_inv₀, h2_abs, inv_inv]
  have hnorm1 : localVecNorm ℚ_[2] ![(2 : ℚ_[2]), (1 : ℚ_[2])] = 1 := by
    refine le_antisymm (localVecNorm_le_iff.mpr fun i ↦ ?_) ?_
    · fin_cases i
      · rw [Fin.zero_eta, Matrix.cons_val_zero, h2_abs]
        exact (NNRat.coe_le_coe (p := 2⁻¹) (q := 1)).mp (by norm_num)
      · simp [h1_abs]
    · simpa [h1_abs] using
        normalizedAbsoluteValue_le_localVecNorm ![(2 : ℚ_[2]), (1 : ℚ_[2])] 1
  have hnorm2 : localVecNorm ℚ_[2] ![(2 : ℚ_[2]), (2 : ℚ_[2])⁻¹] = 2 := by
    refine le_antisymm (localVecNorm_le_iff.mpr fun i ↦ ?_) ?_
    · fin_cases i
      · rw [Fin.zero_eta, Matrix.cons_val_zero, h2_abs]
        exact (NNRat.coe_le_coe (p := 2⁻¹) (q := 2)).mp (by norm_num)
      · simp [hinv_abs]
    · simpa [hinv_abs] using
        normalizedAbsoluteValue_le_localVecNorm ![(2 : ℚ_[2]), (2 : ℚ_[2])⁻¹] 1
  refine ⟨inferInstance, hnorm1, ?_, ?_, ?_, hnorm2, ?_, ?_, ?_,
    localVecHaar_integerBox ℚ_[2] 2, ?_, ?_, ?_⟩
  · rw [localVecBracket_def, hnorm1]; norm_num
  · rw [mem_integerBox_iff_localVecNorm_le_one, hnorm1]
  · rw [mem_localVecSphere_iff, hnorm1]; simp
  · rw [localVecBracket_def, hnorm2]; norm_num
  · rw [mem_integerBox_iff_localVecNorm_le_one, hnorm2]; norm_num
  · rw [mem_localVecSphere_iff, hnorm2, _root_.Padic.natCard_residueField 2]; norm_num
  · rw [localVecHaar_localLatticeBox, _root_.Padic.natCard_residueField 2,
      ENNReal.zpow_neg]
    norm_num
  · rw [localVecHaar_localVecSphere, _root_.Padic.natCard_residueField 2,
      ENNReal.zpow_neg]
    have h4 : (1 : ℝ≥0∞) - ((2 : ℝ≥0∞) ^ 2)⁻¹ = 3 / 4 := by
      rw [show ((2 : ℝ≥0∞) ^ 2) = (4 : ℝ≥0) from by norm_num,
        ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_one, ← ENNReal.coe_sub,
        show (3 : ℝ≥0∞) / 4 = ((3 / 4 : ℝ≥0) : ℝ≥0∞) by push_cast; rfl, ENNReal.coe_inj]
      apply NNReal.coe_injective
      rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]; norm_num
    simpa using h4
  · rw [localVecHaar_real_localVecSphere, _root_.Padic.natCard_residueField 2]; norm_num

end ConcreteWitnesses

end LocalFieldAnalysis
