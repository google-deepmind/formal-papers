module

public import PaperLib.Dynamics.IteratedFunctionSystem.SelfAffine.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Integral Self-Affine Tiles, Affine Open Set Condition, and Similarity Pressure

This module develops integral self-affine pairs and tiles, the affine Open Set Condition, Moran's
similarity pressure function and dimension root, and standard $m$-ary hypercube tiles building on
`PaperLib.Dynamics.IteratedFunctionSystem.SelfAffine.Basic`:
1. **Integral matrices, digit sets, and tiles**: `Dynamics.IsIntegralMatrix`,
   `Dynamics.IsIntegralVectorSet`, `Dynamics.finite_integral_norm_le`,
   `Dynamics.IsIntegralSelfAffinePair` (with level-$k$ closure
   `Dynamics.IsIntegralSelfAffinePair.pow_levelDigitSet`), `Dynamics.IsIntegralSelfAffineTile`,
   and the affine Open Set Condition `Dynamics.SatisfiesAffineOSC` with equivalence
   `Dynamics.satisfiesAffineOSC_iff_satisfiesOSC` to `Dynamics.SatisfiesOSC`.
2. **Moran's similarity pressure**: `Dynamics.similarityPressure` ($\Phi_{I, r}(s) =
   \sum_{i \in I} r_i^s$), continuity, decay at $+\infty$, strict antitonicity, and unique
   nonnegative dimension root `Dynamics.existsUnique_similarityPressure_eq_one`.
3. **Standard $m$-ary hypercube tiles**: `Dynamics.standardCubeDigitSet` ($D'_{n, m} =
   \{0, \dots, m - 1\}^n$), generating $[0, 1]^n$ as an integral self-affine tile satisfying the
   affine Open Set Condition with Hausdorff dimension $n$, together with positive and negative
   witnesses for all predicates.

## Main declarations

- `Dynamics.IsIntegralMatrix`, `Dynamics.IsIntegralVectorSet`, `Dynamics.finite_integral_norm_le`,
  `Dynamics.IsIntegralSelfAffinePair`, `Dynamics.IsIntegralSelfAffinePair.pow_levelDigitSet`,
  `Dynamics.IsIntegralSelfAffineTile`, `Dynamics.SatisfiesAffineOSC`,
  `Dynamics.satisfiesAffineOSC_iff_satisfiesOSC`: integral matrices, bounded integer vector
  finiteness, integral pairs and tiles, and the affine Open Set Condition.
- `Dynamics.similarityPressure`, `Dynamics.existsUnique_similarityPressure_eq_one`,
  `Dynamics.similarityPressure_const_inv_eq_one`: Moran's similarity pressure function and unique
  similarity dimension root.
- `Dynamics.standardCubeDigitSet`, `Dynamics.ncard_standardCubeDigitSet`,
  `Dynamics.isIntegralSelfAffinePair_standardCubeDigitSet`, `Dynamics.abs_det_natCast_smul_one`,
  `Dynamics.volume_univ_pi_Icc_pos`, `Dynamics.selfAffineAttractor_standardCubeDigitSet`,
  `Dynamics.isIntegralSelfAffineTile_standardCubeDigitSet`,
  `Dynamics.satisfiesAffineOSC_standardCubeDigitSet`,
  `Dynamics.dimH_selfAffineAttractor_standardCubeDigitSet`: standard $m$-ary hypercube tiles and
  dimension formula.

## References

* Takashi Maruyama, Tatsuki Seto, *A combinatorial integration on the Cantor dust*,
  arXiv:2209.03537 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

section IntegralSelfAffineTile

open MeasureTheory Set Matrix
variable {n : ℕ}

/-- A real matrix $T \in M_n(\mathbb{R})$ is integral if every entry $T_{i, j}$ lies in
$\mathbb{Z}$. -/
def IsIntegralMatrix (T : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, ∃ m : ℤ, T i j = (m : ℝ)

lemma isIntegralMatrix_def (T : Matrix (Fin n) (Fin n) ℝ) :
    IsIntegralMatrix T = ∀ i j : Fin n, ∃ m : ℤ, T i j = (m : ℝ) := rfl

@[simp, grind =] lemma isIntegralMatrix_iff {T : Matrix (Fin n) (Fin n) ℝ} :
    IsIntegralMatrix T ↔ ∀ i j : Fin n, ∃ m : ℤ, T i j = (m : ℝ) := Iff.rfl

/-- The identity matrix $I_n$ is integral. -/
lemma IsIntegralMatrix.one : IsIntegralMatrix (1 : Matrix (Fin n) (Fin n) ℝ) := fun i j ↦ by
  by_cases h : i = j
  · subst h; exact ⟨1, by simp⟩
  · exact ⟨0, by simp [Matrix.one_apply_ne h]⟩

/-- Any integer scalar multiple $m I_n$ ($m \in \mathbb{Z}$) of $I_n$ is integral. -/
lemma IsIntegralMatrix.smul_one (m : ℤ) :
    IsIntegralMatrix ((m : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) := fun i j ↦ by
  by_cases h : i = j
  · subst h; exact ⟨m, by simp⟩
  · exact ⟨0, by simp [Matrix.one_apply_ne h]⟩

/-- The product of two integral matrices is integral. -/
lemma IsIntegralMatrix.mul {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsIntegralMatrix S) (hT : IsIntegralMatrix T) : IsIntegralMatrix (S * T) := fun i j ↦ by
  choose fS hfS using hS; choose fT hfT using hT
  exact ⟨∑ k : Fin n, fS i k * fT k j, by
    rw [Matrix.mul_apply, Int.cast_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Int.cast_mul, hfS i k, hfT k j]⟩

/-- Every natural power $T^k$ of an integral matrix $T$ is integral. -/
lemma IsIntegralMatrix.pow {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsIntegralMatrix T) (k : ℕ) : IsIntegralMatrix (T ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact IsIntegralMatrix.one
  | succ k ih => rw [_root_.pow_succ]; exact ih.mul hT

/-- Left multiplication by an integral matrix preserves integer-coordinate vectors. -/
lemma IsIntegralMatrix.mulVec {T : Matrix (Fin n) (Fin n) ℝ} {v : Fin n → ℝ}
    (hT : IsIntegralMatrix T) (hv : ∀ i : Fin n, ∃ m : ℤ, v i = (m : ℝ)) (i : Fin n) :
    ∃ m : ℤ, (T *ᵥ v) i = (m : ℝ) := by
  choose fT hfT using hT; choose fv hfv using hv
  exact ⟨∑ j : Fin n, fT i j * fv j, by
    rw [Matrix.mulVec, dotProduct, Int.cast_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Int.cast_mul, hfT i j, hfv j]⟩

/-- For every $R \in \mathbb{R}$, the set of integer vectors in $\mathbb{R}^n$ of norm at most $R$
is finite. -/
theorem finite_integral_norm_le (R : ℝ) :
    {h : Fin n → ℝ | (∀ i : Fin n, ∃ m : ℤ, h i = (m : ℝ)) ∧ ‖h‖ ≤ R}.Finite := by
  let B : ℕ := ⌈|R|⌉₊
  have hR_le : R ≤ (B : ℝ) := (le_abs_self R).trans (Nat.le_ceil |R|)
  let box : Finset ℤ := Finset.Icc (-(B : ℤ)) (B : ℤ)
  refine (finite_range (fun f : Fin n → box ↦ fun i : Fin n ↦ ((f i : ℤ) : ℝ))).subset ?_
  rintro h ⟨hint, hnorm⟩; choose m hm using hint
  refine ⟨fun i ↦ ⟨m i, Finset.mem_Icc.mpr ?_⟩, funext fun i ↦ (hm i).symm⟩
  have habs : |(m i : ℝ)| ≤ (B : ℝ) := (hm i).symm ▸ (norm_le_pi_norm h i).trans (hnorm.trans hR_le)
  rw [abs_le] at habs; exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩

/-- Positive non-vacuity witness for `Dynamics.IsIntegralMatrix` ($n \ge 1$). -/
theorem exists_isIntegralMatrix [NeZero n] :
    ∃ T : Matrix (Fin n) (Fin n) ℝ, T ≠ 0 ∧ IsIntegralMatrix T := by
  refine ⟨(2 : ℝ) • 1, fun h ↦ ?_, by simpa using IsIntegralMatrix.smul_one (n := n) 2⟩
  have h00 : ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 = 0 := by rw [h, Matrix.zero_apply]
  simp at h00

/-- Negative non-tautology witness for `Dynamics.IsIntegralMatrix` ($n \ge 1$). -/
theorem exists_not_isIntegralMatrix [NeZero n] :
    ∃ T : Matrix (Fin n) (Fin n) ℝ, ¬ IsIntegralMatrix T := by
  refine ⟨(1 / 2 : ℝ) • 1, fun h ↦ ?_⟩
  rcases h 0 0 with ⟨m, hm⟩
  have h1 : (2 : ℝ) * (m : ℝ) = 1 := by
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hm; linarith
  have h2 : 2 * m = 1 := by exact_mod_cast h1
  omega

/-- A subset $A \subseteq \mathbb{R}^n$ is an integral vector set if every $a \in A$ has coordinates
in $\mathbb{Z}$. -/
def IsIntegralVectorSet (A : Set (Fin n → ℝ)) : Prop :=
  ∀ a ∈ A, ∀ i : Fin n, ∃ m : ℤ, a i = (m : ℝ)

lemma isIntegralVectorSet_def (A : Set (Fin n → ℝ)) :
    IsIntegralVectorSet A = ∀ a ∈ A, ∀ i : Fin n, ∃ m : ℤ, a i = (m : ℝ) := rfl

@[simp, grind =] lemma isIntegralVectorSet_iff {A : Set (Fin n → ℝ)} :
    IsIntegralVectorSet A ↔ ∀ a ∈ A, ∀ i : Fin n, ∃ m : ℤ, a i = (m : ℝ) := Iff.rfl

/-- Negative non-tautology witness for `Dynamics.IsIntegralVectorSet` ($n \ge 1$). -/
theorem exists_not_isIntegralVectorSet [NeZero n] :
    ∃ A : Set (Fin n → ℝ), ¬ IsIntegralVectorSet A := by
  refine ⟨{fun _ : Fin n ↦ (1 / 2 : ℝ)}, fun h ↦ ?_⟩
  rcases h (fun _ ↦ (1 / 2 : ℝ)) (mem_singleton _) 0 with ⟨m, hm⟩
  have h2 : 2 * m = 1 := by exact_mod_cast (show (2 : ℝ) * (m : ℝ) = 1 by linarith)
  omega

/-- A pair $(T, A)$ is an integral self-affine pair if $T$ is an expanding integral matrix and $A$
is a finite nonempty integral vector set in $\mathbb{R}^n$. -/
def IsIntegralSelfAffinePair (T : Matrix (Fin n) (Fin n) ℝ) (A : Set (Fin n → ℝ)) : Prop :=
  IsExpandingMatrix T ∧ IsIntegralMatrix T ∧ A.Finite ∧ A.Nonempty ∧ IsIntegralVectorSet A

lemma isIntegralSelfAffinePair_def (T : Matrix (Fin n) (Fin n) ℝ) (A : Set (Fin n → ℝ)) :
    IsIntegralSelfAffinePair T A =
      (IsExpandingMatrix T ∧ IsIntegralMatrix T ∧ A.Finite ∧ A.Nonempty ∧ IsIntegralVectorSet A) :=
  rfl

@[simp, grind =] lemma isIntegralSelfAffinePair_iff {T : Matrix (Fin n) (Fin n) ℝ}
    {A : Set (Fin n → ℝ)} :
    IsIntegralSelfAffinePair T A ↔
      IsExpandingMatrix T ∧ IsIntegralMatrix T ∧ A.Finite ∧ A.Nonempty ∧ IsIntegralVectorSet A :=
  Iff.rfl

/-- An integral self-affine pair has an expanding matrix $T$. -/
lemma IsIntegralSelfAffinePair.isExpandingMatrix {T : Matrix (Fin n) (Fin n) ℝ}
    {A : Set (Fin n → ℝ)} (h : IsIntegralSelfAffinePair T A) : IsExpandingMatrix T := h.1

/-- An integral self-affine pair has an integral matrix $T$. -/
lemma IsIntegralSelfAffinePair.isIntegralMatrix {T : Matrix (Fin n) (Fin n) ℝ}
    {A : Set (Fin n → ℝ)} (h : IsIntegralSelfAffinePair T A) : IsIntegralMatrix T := h.2.1

/-- The digit set of an integral self-affine pair is finite. -/
lemma IsIntegralSelfAffinePair.finite {T : Matrix (Fin n) (Fin n) ℝ}
    {A : Set (Fin n → ℝ)} (h : IsIntegralSelfAffinePair T A) : A.Finite := h.2.2.1

/-- The digit set of an integral self-affine pair is nonempty. -/
lemma IsIntegralSelfAffinePair.nonempty {T : Matrix (Fin n) (Fin n) ℝ}
    {A : Set (Fin n → ℝ)} (h : IsIntegralSelfAffinePair T A) : A.Nonempty := h.2.2.2.1

/-- The digit set of an integral self-affine pair is an integral vector set. -/
lemma IsIntegralSelfAffinePair.isIntegralVectorSet {T : Matrix (Fin n) (Fin n) ℝ}
    {A : Set (Fin n → ℝ)} (h : IsIntegralSelfAffinePair T A) : IsIntegralVectorSet A := h.2.2.2.2

/-- Negative witness for `Dynamics.IsIntegralSelfAffinePair` ($n \ge 1$). -/
theorem exists_not_isIntegralSelfAffinePair [NeZero n] :
    ∃ (T : Matrix (Fin n) (Fin n) ℝ) (A : Set (Fin n → ℝ)), ¬ IsIntegralSelfAffinePair T A :=
  ⟨0, ∅, fun h ↦ not_isExpandingMatrix_zero h.isExpandingMatrix⟩

/-- If $(T, A)$ is an integral self-affine pair and $k \ge 1$, then $(T^k, A_k)$ is an integral
self-affine pair. -/
theorem IsIntegralSelfAffinePair.pow_levelDigitSet {T : Matrix (Fin n) (Fin n) ℝ}
    {A : Set (Fin n → ℝ)} (h : IsIntegralSelfAffinePair T A) {k : ℕ} (hk : 0 < k) :
    IsIntegralSelfAffinePair (T ^ k) (levelDigitSet T A k) := by
  refine ⟨h.isExpandingMatrix.pow hk, h.isIntegralMatrix.pow k, finite_levelDigitSet h.finite k,
    levelDigitSet_nonempty h.nonempty k, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  choose f hf using fun j : Fin k ↦
    (h.isIntegralMatrix.pow (k - 1 - (j : ℕ))).mulVec (h.isIntegralVectorSet (w j) (hw j))
  exact fun i ↦ ⟨∑ j : Fin k, f j i, by
    rw [levelDigit_apply, Finset.sum_apply, Int.cast_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hf j i⟩

/-- A set $K \subseteq \mathbb{R}^n$ is an integral self-affine tile generated by $(T, A)$ if
$(T, A)$ is an integral self-affine pair, $K = F(T, A)$, $|\det(T)| = |A|$, and
$\mathrm{vol}(K) > 0$. -/
def IsIntegralSelfAffineTile (T : Matrix (Fin n) (Fin n) ℝ) (A K : Set (Fin n → ℝ)) : Prop :=
  IsIntegralSelfAffinePair T A ∧ K = selfAffineAttractor T A ∧
    |T.det| = (A.ncard : ℝ) ∧ 0 < volume K

lemma isIntegralSelfAffineTile_def (T : Matrix (Fin n) (Fin n) ℝ) (A K : Set (Fin n → ℝ)) :
    IsIntegralSelfAffineTile T A K =
      (IsIntegralSelfAffinePair T A ∧ K = selfAffineAttractor T A ∧
        |T.det| = (A.ncard : ℝ) ∧ 0 < volume K) := rfl

@[simp, grind =] lemma isIntegralSelfAffineTile_iff {T : Matrix (Fin n) (Fin n) ℝ}
    {A K : Set (Fin n → ℝ)} :
    IsIntegralSelfAffineTile T A K ↔
      IsIntegralSelfAffinePair T A ∧ K = selfAffineAttractor T A ∧
        |T.det| = (A.ncard : ℝ) ∧ 0 < volume K := Iff.rfl

/-- An integral self-affine tile is generated by an integral self-affine pair. -/
lemma IsIntegralSelfAffineTile.isIntegralSelfAffinePair {T : Matrix (Fin n) (Fin n) ℝ}
    {A K : Set (Fin n → ℝ)} (h : IsIntegralSelfAffineTile T A K) :
    IsIntegralSelfAffinePair T A := h.1

/-- An integral self-affine tile equals `Dynamics.selfAffineAttractor T A`. -/
lemma IsIntegralSelfAffineTile.eq_selfAffineAttractor {T : Matrix (Fin n) (Fin n) ℝ}
    {A K : Set (Fin n → ℝ)} (h : IsIntegralSelfAffineTile T A K) :
    K = selfAffineAttractor T A := h.2.1

/-- An integral self-affine tile satisfies $|\det(T)| = |A|$. -/
lemma IsIntegralSelfAffineTile.abs_det_eq_ncard {T : Matrix (Fin n) (Fin n) ℝ}
    {A K : Set (Fin n → ℝ)} (h : IsIntegralSelfAffineTile T A K) :
    |T.det| = (A.ncard : ℝ) := h.2.2.1

/-- Every integral self-affine tile has strictly positive Lebesgue volume. -/
lemma IsIntegralSelfAffineTile.volume_pos {T : Matrix (Fin n) (Fin n) ℝ}
    {A K : Set (Fin n → ℝ)} (h : IsIntegralSelfAffineTile T A K) : 0 < volume K := h.2.2.2

/-- Negative witness for `Dynamics.IsIntegralSelfAffineTile` ($n \ge 1$). -/
theorem exists_not_isIntegralSelfAffineTile [NeZero n] :
    ∃ (T : Matrix (Fin n) (Fin n) ℝ) (A K : Set (Fin n → ℝ)),
      ¬ IsIntegralSelfAffineTile T A K := by
  refine ⟨(2 : ℝ) • 1, {0}, {0}, fun h ↦ ?_⟩
  have hdet : |((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).det| = (2 : ℝ) ^ n := by
    rw [det_smul, det_one, mul_one, Fintype.card_fin, abs_of_nonneg (pow_nonneg (by norm_num) n)]
  have heq : (2 : ℝ) ^ n = 1 := hdet.symm.trans (h.abs_det_eq_ncard.trans (by simp))
  linarith [one_lt_pow₀ (show (1 : ℝ) < 2 by norm_num) (NeZero.ne n)]

/-- A self-affine pair $(T, A)$ satisfies the affine Open Set Condition if there exists a bounded
nonempty open set $U \subseteq \mathbb{R}^n$ such that $f_{T, a}(U) \subseteq U$ for all $a \in A$
and the images $f_{T, a}(U)$ ($a \in A$) are pairwise disjoint. -/
def SatisfiesAffineOSC (T : Matrix (Fin n) (Fin n) ℝ) (A : Set (Fin n → ℝ)) : Prop :=
  ∃ U : Set (Fin n → ℝ), IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty ∧
    (∀ a ∈ A, affineIFSMap T a '' U ⊆ U) ∧
    A.PairwiseDisjoint (fun a ↦ affineIFSMap T a '' U)

lemma satisfiesAffineOSC_def (T : Matrix (Fin n) (Fin n) ℝ) (A : Set (Fin n → ℝ)) :
    SatisfiesAffineOSC T A =
      (∃ U : Set (Fin n → ℝ), IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty ∧
        (∀ a ∈ A, affineIFSMap T a '' U ⊆ U) ∧
        A.PairwiseDisjoint (fun a ↦ affineIFSMap T a '' U)) := rfl

@[simp, grind =] lemma satisfiesAffineOSC_iff {T : Matrix (Fin n) (Fin n) ℝ}
    {A : Set (Fin n → ℝ)} :
    SatisfiesAffineOSC T A ↔
      ∃ U : Set (Fin n → ℝ), IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty ∧
        (∀ a ∈ A, affineIFSMap T a '' U ⊆ U) ∧
        A.PairwiseDisjoint (fun a ↦ affineIFSMap T a '' U) := Iff.rfl

/-- Exact equivalence between `Dynamics.SatisfiesAffineOSC` for $(T, A)$ and `Dynamics.SatisfiesOSC`
for $(f_{T, a})_{a \in A}$. -/
theorem satisfiesAffineOSC_iff_satisfiesOSC (T : Matrix (Fin n) (Fin n) ℝ) (A : Set (Fin n → ℝ)) :
    SatisfiesAffineOSC T A ↔ SatisfiesOSC (fun a : A ↦ affineIFSMap T (a : Fin n → ℝ)) := by
  rw [satisfiesAffineOSC_iff, satisfiesOSC_iff]
  exact ⟨fun ⟨U, h1, h2, h3, h4, h5⟩ ↦ ⟨U, h1, h2, h3, fun a ↦ h4 a.val a.property,
      fun a b hab ↦ h5 a.property b.property (Subtype.coe_ne_coe.mpr hab)⟩,
    fun ⟨U, h1, h2, h3, h4, h5⟩ ↦ ⟨U, h1, h2, h3, fun a ha ↦ h4 ⟨a, ha⟩,
      fun a ha b hb hab ↦ @h5 ⟨a, ha⟩ ⟨b, hb⟩ (fun h ↦ hab (congr_arg Subtype.val h))⟩⟩

/-- Negative witness for `Dynamics.SatisfiesAffineOSC` ($n \ge 1$). -/
theorem exists_not_satisfiesAffineOSC [NeZero n] :
    ∃ (T : Matrix (Fin n) (Fin n) ℝ) (A : Set (Fin n → ℝ)), ¬ SatisfiesAffineOSC T A := by
  refine ⟨0, {0, 1}, ?_⟩
  rintro ⟨U, _, _, ⟨u, hu⟩, _, hdisj⟩
  have h01 : (0 : Fin n → ℝ) ≠ 1 := fun h ↦ by
    have h0 := congr_fun h ⟨0, NeZero.pos n⟩; simp at h0
  have ha0 : ∀ a : Fin n → ℝ, affineIFSMap (0 : Matrix (Fin n) (Fin n) ℝ) a u = 0 := fun a ↦ by
    rw [affineIFSMap_apply]; simp
  exact disjoint_left.mp (hdisj (by simp) (by simp) h01) ⟨u, hu, ha0 0⟩ ⟨u, hu, ha0 1⟩

end IntegralSelfAffineTile

section SimilarityPressure

open Filter
open scoped Topology

/-- Moran's similarity pressure function $\Phi_{I, r}(s) := \sum_{i \in I} r_i^s$. -/
noncomputable def similarityPressure {ι : Type*} (I : Finset ι) (r : ι → ℝ) (s : ℝ) : ℝ :=
  ∑ i ∈ I, (r i) ^ s

lemma similarityPressure_def {ι : Type*} (I : Finset ι) (r : ι → ℝ) :
    similarityPressure I r = fun s : ℝ ↦ ∑ i ∈ I, (r i) ^ s := rfl

@[simp, grind =] lemma similarityPressure_apply {ι : Type*} (I : Finset ι) (r : ι → ℝ) (s : ℝ) :
    similarityPressure I r s = ∑ i ∈ I, (r i) ^ s := rfl

/-- At $s = 0$, `Dynamics.similarityPressure` evaluates to $|I|$. -/
lemma similarityPressure_zero {ι : Type*} (I : Finset ι) (r : ι → ℝ) :
    similarityPressure I r 0 = (I.card : ℝ) := by simp [similarityPressure]

/-- For $0 < r_i$ on $I$, `Dynamics.similarityPressure` is continuous on $\mathbb{R}$. -/
theorem continuous_similarityPressure {ι : Type*} {I : Finset ι} {r : ι → ℝ}
    (hr0 : ∀ i ∈ I, 0 < r i) : Continuous (similarityPressure I r) :=
  continuous_finsetSum I fun i hi ↦
    continuous_const.rpow continuous_id fun _ ↦ Or.inl (hr0 i hi).ne'

/-- When $0 < r_i < 1$ on $I$, `Dynamics.similarityPressure` tends to $0$ as $s \to +\infty$. -/
theorem tendsto_similarityPressure_atTop {ι : Type*} {I : Finset ι}
    {r : ι → ℝ} (hr0 : ∀ i ∈ I, 0 < r i) (hr1 : ∀ i ∈ I, r i < 1) :
    Tendsto (similarityPressure I r) atTop (𝓝 0) := by
  rw [show similarityPressure I r = fun s ↦ ∑ i ∈ I, (r i) ^ s from rfl,
    ← Finset.sum_const_zero (s := I)]
  exact tendsto_finsetSum I fun i hi ↦
    tendsto_rpow_atTop_of_base_lt_one (r i) (by linarith [hr0 i hi]) (hr1 i hi)

/-- For nonempty $I$ and $0 < r_i < 1$, `Dynamics.similarityPressure` is strictly decreasing. -/
theorem strictAnti_similarityPressure {ι : Type*} {I : Finset ι} (hI : I.Nonempty) {r : ι → ℝ}
    (hr0 : ∀ i ∈ I, 0 < r i) (hr1 : ∀ i ∈ I, r i < 1) : StrictAnti (similarityPressure I r) :=
  fun _ _ hst ↦ Finset.sum_lt_sum_of_nonempty hI fun i hi ↦
    Real.rpow_lt_rpow_of_exponent_gt (hr0 i hi) (hr1 i hi) hst

/-- Moran's similarity dimension root: for nonempty $I$ and $0 < r_i < 1$ ($i \in I$), there exists
a unique $s \ge 0$ such that $\Phi_{I, r}(s) = \sum_{i \in I} r_i^s = 1$. -/
theorem existsUnique_similarityPressure_eq_one {ι : Type*} {I : Finset ι} (hI : I.Nonempty)
    {r : ι → ℝ} (hr0 : ∀ i ∈ I, 0 < r i) (hr1 : ∀ i ∈ I, r i < 1) :
    ∃! s : ℝ, 0 ≤ s ∧ similarityPressure I r s = 1 := by
  have hanti := strictAnti_similarityPressure hI hr0 hr1
  have h0 : 1 ≤ similarityPressure I r 0 := by
    rw [similarityPressure_zero]; exact Nat.one_le_cast.mpr hI.card_pos
  rcases eventually_atTop.mp
      ((tendsto_similarityPressure_atTop hr0 hr1).eventually (gt_mem_nhds zero_lt_one))
      with ⟨B₀, hB₀⟩
  have hmem : (1 : ℝ) ∈ Set.Icc (similarityPressure I r (max 0 B₀)) (similarityPressure I r 0) :=
    ⟨(hB₀ _ (le_max_right 0 B₀)).le, h0⟩
  rcases intermediate_value_Icc' (le_max_left 0 B₀)
      (continuous_similarityPressure hr0).continuousOn hmem with ⟨s, ⟨hs0, _⟩, hs_eq⟩
  exact ⟨s, ⟨hs0, hs_eq⟩, fun t ⟨_, ht_eq⟩ ↦ hanti.injective (ht_eq.trans hs_eq.symm)⟩

/-- For $|I| = m^n$ ($m \ge 1$), $\Phi_{I, m^{-1}}(n) = 1$. -/
theorem similarityPressure_const_inv_eq_one {ι : Type*} {I : Finset ι} {m n : ℕ}
    (hm : 0 < m) (hcard : I.card = m ^ n) :
    similarityPressure I (fun _ ↦ (m : ℝ)⁻¹) (n : ℝ) = 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [similarityPressure_apply, Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_pow,
    Real.inv_rpow hm_pos.le, Real.rpow_natCast, mul_inv_cancel₀ (pow_ne_zero n hm_pos.ne')]

end SimilarityPressure

section StandardCubeTile

open MeasureTheory Set Matrix
variable {n : ℕ}

/-- The standard $m$-ary cube digit set $D'_{n, m} := \{0, 1, \dots, m - 1\}^n \subseteq
\mathbb{R}^n$. -/
def standardCubeDigitSet (n m : ℕ) : Set (Fin n → ℝ) :=
  {d : Fin n → ℝ | ∀ i : Fin n, ∃ k : ℕ, k < m ∧ d i = (k : ℝ)}

lemma standardCubeDigitSet_def (n m : ℕ) :
    standardCubeDigitSet n m =
      {d : Fin n → ℝ | ∀ i : Fin n, ∃ k : ℕ, k < m ∧ d i = (k : ℝ)} := rfl

@[simp, grind =] lemma mem_standardCubeDigitSet_iff {m : ℕ} {d : Fin n → ℝ} :
    d ∈ standardCubeDigitSet n m ↔ ∀ i : Fin n, ∃ k : ℕ, k < m ∧ d i = (k : ℝ) := Iff.rfl

private lemma standardCubeDigitSet_eq_range (n m : ℕ) :
    standardCubeDigitSet n m =
      range (fun f : Fin n → Fin m ↦ fun i : Fin n ↦ ((f i : ℕ) : ℝ)) := by
  ext d; simp only [mem_standardCubeDigitSet_iff, mem_range]
  refine ⟨fun hd ↦ ?_, fun ⟨f, hf⟩ i ↦ hf ▸ ⟨(f i : ℕ), (f i).isLt, rfl⟩⟩
  choose k hk_lt hk_eq using hd
  exact ⟨fun i ↦ ⟨k i, hk_lt i⟩, funext fun i ↦ (hk_eq i).symm⟩

/-- The standard $m$-ary cube digit set $D'_{n, m} \subseteq \mathbb{R}^n$ has cardinality $m^n$. -/
theorem ncard_standardCubeDigitSet (n m : ℕ) : (standardCubeDigitSet n m).ncard = m ^ n := by
  rw [standardCubeDigitSet_eq_range, Set.ncard_range_of_injective]
  · simp
  · intro f g hfg; ext i; exact Nat.cast_injective (congr_fun hfg i)

/-- For $m \ge 2$, $(m I_n, D'_{n, m})$ is an integral self-affine pair. -/
theorem isIntegralSelfAffinePair_standardCubeDigitSet {m : ℕ} (hm : 2 ≤ m) :
    IsIntegralSelfAffinePair ((m : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
      (standardCubeDigitSet n m) := by
  refine ⟨isExpandingMatrix_smul_one (by exact_mod_cast (show 1 < m by omega)),
    by simpa using IsIntegralMatrix.smul_one (n := n) m,
    standardCubeDigitSet_eq_range n m ▸ finite_range _,
    ⟨0, fun _ ↦ ⟨0, by omega, by simp⟩⟩, fun d hd i ↦ ?_⟩
  rcases hd i with ⟨k, _, hk⟩; exact ⟨(k : ℤ), by simp [hk]⟩

/-- Absolute determinant identity $|\det(m I_n)| = m^n$ for $m \in \mathbb{N}$. -/
lemma abs_det_natCast_smul_one (m : ℕ) :
    |((m : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).det| = ((m ^ n : ℕ) : ℝ) := by
  rw [det_smul, det_one, mul_one, Fintype.card_fin,
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg m) n), Nat.cast_pow]

private lemma interior_univ_pi_Icc_nonempty {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) :
    (interior (pi univ (fun i : Fin n ↦ Icc (a i) (b i)))).Nonempty :=
  ⟨fun i ↦ (a i + b i) / 2,
    interior_maximal (pi_mono fun _ _ ↦ Ioo_subset_Icc_self)
      (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo)
      fun i _ ↦ ⟨by linarith [hab i], by linarith [hab i]⟩⟩

/-- Every nondegenerate closed box $\prod_{i < n} [a_i, b_i]$ ($a_i < b_i$) has positive volume. -/
lemma volume_univ_pi_Icc_pos {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) :
    0 < volume (pi univ (fun i : Fin n ↦ Icc (a i) (b i))) :=
  (isOpen_interior.measure_pos volume (interior_univ_pi_Icc_nonempty hab)).trans_le
    (measure_mono interior_subset)

private lemma exists_nat_digit_of_mem_Icc {m : ℕ} (hm : 2 ≤ m) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) :
    ∃ k : ℕ, k < m ∧ (k : ℝ) ≤ (m : ℝ) * x ∧ (m : ℝ) * x ≤ (k : ℝ) + 1 := by
  have hmx0 : 0 ≤ (m : ℝ) * x := mul_nonneg (Nat.cast_nonneg m) hx0
  have hmx_le : (m : ℝ) * x ≤ (m : ℝ) :=
    (mul_le_mul_of_nonneg_left hx1 (Nat.cast_nonneg m)).trans_eq (mul_one _)
  refine ⟨min (m - 1) ⌊(m : ℝ) * x⌋₊, lt_of_le_of_lt (min_le_left _ _) (by omega),
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le hmx0), ?_⟩
  rcases min_cases (m - 1) ⌊(m : ℝ) * x⌋₊ with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [h1, Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel]; exact hmx_le
  · rw [h1]; exact (Nat.lt_floor_add_one ((m : ℝ) * x)).le

/-- For $m \ge 2$, $F(m I_n, D'_{n, m}) = [0, 1]^n$. -/
theorem selfAffineAttractor_standardCubeDigitSet {m : ℕ} (hm : 2 ≤ m) :
    selfAffineAttractor ((m : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) (standardCubeDigitSet n m) =
      pi univ (fun _ : Fin n ↦ Icc (0 : ℝ) 1) := by
  have hpair := isIntegralSelfAffinePair_standardCubeDigitSet (n := n) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  symm
  refine eq_selfAffineAttractor_of_isCompact_fixed hpair.isExpandingMatrix hpair.finite.isBounded
    (isCompact_univ_pi fun _ ↦ isCompact_Icc) ⟨0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩ ?_
  ext x; simp only [mem_univ_pi, mem_Icc, mem_iUnion, mem_image, exists_prop]
  refine ⟨fun hx ↦ ?_, fun ⟨d, hd, y, hy, hx⟩ i ↦ ?_⟩
  · choose k hk_lt hk_le hk_ge using fun i ↦ exists_nat_digit_of_mem_Icc hm (hx i).1 (hx i).2
    refine ⟨fun i ↦ (k i : ℝ), fun i ↦ ⟨k i, hk_lt i, rfl⟩, fun i ↦ (m : ℝ) * x i - (k i : ℝ),
      fun i ↦ ⟨sub_nonneg.mpr (hk_le i), by linarith [hk_ge i]⟩, ?_⟩
    ext i; rw [affineIFSMap_smul_one_apply hm_ne, sub_add_cancel, inv_mul_cancel_left₀ hm_ne]
  · rcases hd i with ⟨k, hk_lt, hdi⟩
    have hk_le : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show k + 1 ≤ m by omega)
    have hk_nonneg : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    rw [← hx, affineIFSMap_smul_one_apply hm_ne, hdi]
    exact ⟨mul_nonneg (inv_nonneg.mpr hm_pos.le) (by linarith [(hy i).1]),
      (inv_mul_le_iff₀ hm_pos).mpr (by linarith [(hy i).2])⟩

/-- For $m \ge 2$, $[0, 1]^n$ is an integral self-affine tile generated by $(m I_n, D'_{n, m})$. -/
theorem isIntegralSelfAffineTile_standardCubeDigitSet {m : ℕ} (hm : 2 ≤ m) :
    IsIntegralSelfAffineTile ((m : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
      (standardCubeDigitSet n m) (pi univ (fun _ : Fin n ↦ Icc (0 : ℝ) 1)) :=
  ⟨isIntegralSelfAffinePair_standardCubeDigitSet hm,
    (selfAffineAttractor_standardCubeDigitSet hm).symm,
    by rw [abs_det_natCast_smul_one, ncard_standardCubeDigitSet],
    volume_univ_pi_Icc_pos fun _ ↦ zero_lt_one⟩

/-- For $m \ge 2$, $(m I_n, D'_{n, m})$ satisfies `Dynamics.SatisfiesAffineOSC` on $(0, 1)^n$. -/
theorem satisfiesAffineOSC_standardCubeDigitSet {m : ℕ} (hm : 2 ≤ m) :
    SatisfiesAffineOSC ((m : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) (standardCubeDigitSet n m) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  let U : Set (Fin n → ℝ) := pi univ (fun _ : Fin n ↦ Ioo (0 : ℝ) 1)
  have hU_bdd : Bornology.IsBounded U :=
    (isCompact_univ_pi (s := fun _ : Fin n ↦ Icc (0 : ℝ) 1)
      fun _ ↦ isCompact_Icc).isBounded.subset fun x hx i hi ↦ Ioo_subset_Icc_self (hx i hi)
  refine ⟨U, isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo, hU_bdd,
    ⟨fun _ ↦ 1 / 2, fun _ _ ↦ ⟨by norm_num, by norm_num⟩⟩, ?_, ?_⟩
  · rintro d hd _ ⟨y, hy, rfl⟩ i _
    rcases hd i with ⟨k, hk_lt, hdi⟩
    have hk_le : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show k + 1 ≤ m by omega)
    have hk_nonneg : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hyi := hy i (mem_univ i)
    rw [affineIFSMap_smul_one_apply hm_ne, hdi]
    exact ⟨mul_pos (inv_pos.mpr hm_pos) (by linarith [hyi.1]),
      (inv_mul_lt_iff₀ hm_pos).mpr (by linarith [hyi.2])⟩
  · intro a ha b hb hab
    rw [Function.onFun, disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, heq⟩; apply hab; ext i
    rcases ha i with ⟨ka, _, hai⟩; rcases hb i with ⟨kb, _, hbi⟩
    have hyi := hy i (mem_univ i); have hzi := hz i (mem_univ i)
    have hcoord := congr_fun heq i
    rw [affineIFSMap_smul_one_apply hm_ne, affineIFSMap_smul_one_apply hm_ne,
      mul_right_inj' (inv_ne_zero hm_ne), hai, hbi] at hcoord
    have hka_lt : (ka : ℤ) < (kb : ℤ) + 1 := by
      exact_mod_cast (show (ka : ℝ) < (kb : ℝ) + 1 by linarith [hyi.1, hzi.2])
    have hkb_lt : (kb : ℤ) < (ka : ℤ) + 1 := by
      exact_mod_cast (show (kb : ℝ) < (ka : ℝ) + 1 by linarith [hyi.2, hzi.1])
    rw [hai, hbi, show ka = kb by omega]

/-- For $m \ge 2$, $\dim_{\mathrm{H}} F(m I_n, D'_{n, m}) = n$. -/
theorem dimH_selfAffineAttractor_standardCubeDigitSet {m : ℕ} (hm : 2 ≤ m) :
    dimH (selfAffineAttractor ((m : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
      (standardCubeDigitSet n m)) = n := by
  rw [selfAffineAttractor_standardCubeDigitSet hm,
    Real.dimH_of_nonempty_interior (interior_univ_pi_Icc_nonempty fun _ ↦ zero_lt_one),
    Module.finrank_fin_fun]

private lemma standardCubeDigitSet_nontrivial [NeZero n] {m : ℕ} (hm : 2 ≤ m) :
    (standardCubeDigitSet n m).Nontrivial := by
  refine ⟨0, fun _ ↦ ⟨0, by omega, by simp⟩, 1, fun _ ↦ ⟨1, by omega, by simp⟩, fun h ↦ ?_⟩
  have h0 : (0 : Fin n → ℝ) 0 = (1 : Fin n → ℝ) 0 := congr_fun h 0; norm_num at h0

/-- Positive non-vacuity witness for `Dynamics.IsIntegralVectorSet` ($n \ge 1$). -/
theorem exists_isIntegralVectorSet [NeZero n] :
    ∃ A : Set (Fin n → ℝ), A.Nontrivial ∧ IsIntegralVectorSet A :=
  ⟨standardCubeDigitSet n 2, standardCubeDigitSet_nontrivial (by omega),
    (isIntegralSelfAffinePair_standardCubeDigitSet (n := n) (by omega)).isIntegralVectorSet⟩

/-- Positive non-vacuity witness for `Dynamics.IsIntegralSelfAffinePair` ($n \ge 1$). -/
theorem exists_isIntegralSelfAffinePair [NeZero n] :
    ∃ (T : Matrix (Fin n) (Fin n) ℝ) (A : Set (Fin n → ℝ)),
      A.Nontrivial ∧ IsIntegralSelfAffinePair T A :=
  ⟨(2 : ℝ) • 1, standardCubeDigitSet n 2, standardCubeDigitSet_nontrivial (by omega),
    by simpa using isIntegralSelfAffinePair_standardCubeDigitSet (n := n) (m := 2) (by omega)⟩

/-- Positive non-vacuity witness for `Dynamics.IsIntegralSelfAffineTile` ($n \ge 1$). -/
theorem exists_isIntegralSelfAffineTile [NeZero n] :
    ∃ (T : Matrix (Fin n) (Fin n) ℝ) (A K : Set (Fin n → ℝ)),
      A.Nontrivial ∧ IsIntegralSelfAffineTile T A K :=
  ⟨(2 : ℝ) • 1, standardCubeDigitSet n 2, pi univ (fun _ : Fin n ↦ Icc (0 : ℝ) 1),
    standardCubeDigitSet_nontrivial (by omega),
    by simpa using isIntegralSelfAffineTile_standardCubeDigitSet (n := n) (m := 2) (by omega)⟩

/-- Positive non-vacuity witness for `Dynamics.SatisfiesAffineOSC` ($n \ge 1$). -/
theorem exists_satisfiesAffineOSC [NeZero n] :
    ∃ (T : Matrix (Fin n) (Fin n) ℝ) (A : Set (Fin n → ℝ)),
      A.Nontrivial ∧ SatisfiesAffineOSC T A :=
  ⟨(2 : ℝ) • 1, standardCubeDigitSet n 2, standardCubeDigitSet_nontrivial (by omega),
    by simpa using satisfiesAffineOSC_standardCubeDigitSet (n := n) (m := 2) (by omega)⟩

end StandardCubeTile

end Dynamics
