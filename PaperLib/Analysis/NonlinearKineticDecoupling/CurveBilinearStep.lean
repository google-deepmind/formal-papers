module

public import PaperLib.Analysis.NonlinearKineticDecoupling.CurvePhaseRescaling

/-!
# $K$-adic Bilinear Decoupling and Efficient-Congruencing Step for $C^2$ Planar Curves

$K$-adic interval hierarchy on $[-1, 1]$, rescaling-invariant $L^6$ decoupling constants
`curveDec6` and asymmetric $(2, 4)$-bilinear constants `curveBil6`, parabolic rescaling on
sub-blocks, base Hölder bound, global Plancherel orthogonality across banded $2b$-scale subarcs,
and the efficient-congruencing recurrence step `curveBil6_step`.

## Main declarations

* $K$-adic intervals and hierarchical sub-blocks:
  `MeasureTheory.kAdicInterval`, `MeasureTheory.kAdicMid`, `MeasureTheory.kAdicEmbed`,
  `MeasureTheory.kAdicSub`, `MeasureTheory.mem_kAdicSub_iff`,
  `MeasureTheory.preimage_kAdicInterval_kAdicEmbed`, `MeasureTheory.kAdicSub_biUnion`.
* $K$-adic decoupling and bilinear constants at $p = 6$, with non-vacuity witnesses:
  `MeasureTheory.IsKAdicSupported`, `MeasureTheory.isKAdicSupported_zero`,
  `MeasureTheory.KAdicSeparated`, `MeasureTheory.exists_kAdicSeparated`,
  `MeasureTheory.not_kAdicSeparated_self`, `MeasureTheory.HasCurveDec6`,
  `MeasureTheory.curveDec6`, `MeasureTheory.HasCurveBil6`, `MeasureTheory.curveBil6`,
  `MeasureTheory.curveDec6_le_iff`, `MeasureTheory.curveBil6_le_iff`.
* Core efficient-congruencing inequalities:
  `MeasureTheory.eLpNorm_kAdicSub_le_curveDec6`,
  `MeasureTheory.curveBil6_le_curveDec6_rpow`,
  `MeasureTheory.orthBandWidth`,
  `MeasureTheory.curveBil6_step`.

## Source correspondence

*
  `MeasureTheory.kAdicInterval`, `MeasureTheory.kAdicSub`, `MeasureTheory.curveDec6`,
  `MeasureTheory.curveBil6`, `MeasureTheory.curveBil6_step`
*
  `MeasureTheory.kAdicInterval`, `MeasureTheory.kAdicMid`, `MeasureTheory.kAdicEmbed`,
  `MeasureTheory.kAdicSub`, `MeasureTheory.IsKAdicSupported`, `MeasureTheory.KAdicSeparated`,
  `MeasureTheory.HasCurveDec6`, `MeasureTheory.curveDec6`,
  `MeasureTheory.HasCurveBil6`, `MeasureTheory.curveBil6`,
  `MeasureTheory.hasCurveDec6_curveDec6`, `MeasureTheory.curveDec6_le_iff`,
  `MeasureTheory.hasCurveBil6_curveBil6`, `MeasureTheory.curveBil6_le_iff`
*
  `MeasureTheory.eLpNorm_kAdicSub_le_curveDec6`,
  `MeasureTheory.curveBil6_le_curveDec6_rpow`,
  `MeasureTheory.orthBandWidth`,
  `MeasureTheory.curveBil6_step`
-/

@[expose] public section

open Set Function Filter MeasureTheory
open scoped ENNReal NNReal FourierTransform ComplexConjugate Pointwise

namespace MeasureTheory

/-! ### $K$-adic Intervals and Hierarchical Subdivision -/

section KAdicIntervals

/-- The $j$-th $K$-adic subinterval of $[-1, 1]$ at scale $n$:
$[-1 + 2 j / K^n,\, -1 + 2 (j + 1) / K^n]$. -/
noncomputable def kAdicInterval (K n : ℕ) (j : Fin (K ^ n)) : Set ℝ :=
  Icc (-1 + 2 * (j : ℝ) / (K : ℝ) ^ n) (-1 + 2 * ((j : ℝ) + 1) / (K : ℝ) ^ n)

/-- Definitional unfolding of `kAdicInterval` as a closed subinterval of $[-1, 1]$. -/
lemma kAdicInterval_def (K n : ℕ) (j : Fin (K ^ n)) :
    kAdicInterval K n j =
      Icc (-1 + 2 * (j : ℝ) / (K : ℝ) ^ n) (-1 + 2 * ((j : ℝ) + 1) / (K : ℝ) ^ n) := rfl

/-- Membership characterization for the $j$-th $K$-adic subinterval at scale $n$. -/
@[simp, grind =]
lemma mem_kAdicInterval_iff {K n : ℕ} {j : Fin (K ^ n)} {t : ℝ} :
    t ∈ kAdicInterval K n j ↔
      -1 + 2 * (j : ℝ) / (K : ℝ) ^ n ≤ t ∧ t ≤ -1 + 2 * ((j : ℝ) + 1) / (K : ℝ) ^ n := Iff.rfl

/-- Midpoint $-1 + (2 j + 1) / K^n$ of the $j$-th $K$-adic interval at scale $n$. -/
noncomputable def kAdicMid (K n : ℕ) (j : Fin (K ^ n)) : ℝ :=
  -1 + (2 * (j : ℝ) + 1) / (K : ℝ) ^ n

/-- Definitional formula for the $K$-adic interval midpoint `kAdicMid`. -/
lemma kAdicMid_def (K n : ℕ) (j : Fin (K ^ n)) :
    kAdicMid K n j = -1 + (2 * (j : ℝ) + 1) / (K : ℝ) ^ n := rfl

/-- Every $K$-adic subinterval `kAdicInterval K n j` is bounded in $\mathbb{R}$. -/
lemma isBounded_kAdicInterval (K n : ℕ) (j : Fin (K ^ n)) :
    Bornology.IsBounded (kAdicInterval K n j) :=
  Metric.isBounded_Icc _ _

/-- At scale $n = 0$, the unique $K$-adic subinterval equals $[-1, 1]$. -/
@[simp]
lemma kAdicInterval_zero (K : ℕ) (j : Fin (K ^ 0)) :
    kAdicInterval K 0 j = Icc (-1) 1 := by
  have hj : (j : ℕ) = 0 := by
    have := j.isLt
    simp only [pow_zero] at this
    omega
  simp only [kAdicInterval_def, hj, Nat.cast_zero, pow_zero]
  norm_num

/-- For $K \ge 1$, the midpoint `kAdicMid K n j` belongs to `kAdicInterval K n j`. -/
lemma kAdicMid_mem {K : ℕ} (hK : 1 ≤ K) (n : ℕ) (j : Fin (K ^ n)) :
    kAdicMid K n j ∈ kAdicInterval K n j := by
  have hKn : (0 : ℝ) < (K : ℝ) ^ n := pow_pos (by exact_mod_cast (by omega : 0 < K)) n
  rw [mem_kAdicInterval_iff, kAdicMid_def]
  constructor
  · have : 2 * (j : ℝ) / (K : ℝ) ^ n ≤ (2 * (j : ℝ) + 1) / (K : ℝ) ^ n :=
      div_le_div_of_nonneg_right (by linarith) hKn.le
    linarith
  · have : (2 * (j : ℝ) + 1) / (K : ℝ) ^ n ≤ 2 * ((j : ℝ) + 1) / (K : ℝ) ^ n :=
      div_le_div_of_nonneg_right (by linarith) hKn.le
    linarith

/-- For $K \ge 1$, every $K$-adic subinterval `kAdicInterval K n j` is contained in $[-1, 1]$. -/
lemma kAdicInterval_subset_unit {K : ℕ} (hK : 1 ≤ K) (n : ℕ) (j : Fin (K ^ n)) :
    kAdicInterval K n j ⊆ Icc (-1) 1 := by
  have hKn : (0 : ℝ) < (K : ℝ) ^ n := pow_pos (by exact_mod_cast (by omega : 0 < K)) n
  have hj_le : (j : ℝ) + 1 ≤ (K : ℝ) ^ n := by
    have : (j : ℕ) + 1 ≤ K ^ n := j.isLt
    exact_mod_cast this
  intro t ht
  rw [mem_kAdicInterval_iff] at ht
  refine ⟨?_, ?_⟩
  · have : 0 ≤ 2 * (j : ℝ) / (K : ℝ) ^ n := by positivity
    linarith
  · have : 2 * ((j : ℝ) + 1) / (K : ℝ) ^ n ≤ 2 := by
      rw [div_le_iff₀ hKn]
      linarith
    linarith

/-- For $K \ge 1$, every point of `kAdicInterval K n j` lies within $K^{-n}$ of `kAdicMid K n j`. -/
lemma abs_sub_kAdicMid_le {K : ℕ} (hK : 1 ≤ K) {n : ℕ} {j : Fin (K ^ n)} {t : ℝ}
    (ht : t ∈ kAdicInterval K n j) :
    |t - kAdicMid K n j| ≤ ((K : ℝ) ^ n)⁻¹ := by
  have hKn : (0 : ℝ) < (K : ℝ) ^ n := pow_pos (by exact_mod_cast (by omega : 0 < K)) n
  rw [mem_kAdicInterval_iff] at ht
  rw [kAdicMid_def, abs_le]
  have hL : -1 + 2 * (j : ℝ) / (K : ℝ) ^ n - (-1 + (2 * (j : ℝ) + 1) / (K : ℝ) ^ n) =
      -((K : ℝ) ^ n)⁻¹ := by field_simp [hKn.ne']; ring
  have hR : -1 + 2 * ((j : ℝ) + 1) / (K : ℝ) ^ n - (-1 + (2 * (j : ℝ) + 1) / (K : ℝ) ^ n) =
      ((K : ℝ) ^ n)⁻¹ := by field_simp [hKn.ne']; ring
  exact ⟨by linarith, by linarith⟩

/-- Canonical embedding of child $K$-adic indices `Fin (K ^ (n - a))` into `Fin (K ^ n)` inside
parent block `r : Fin (K ^ a)` ($a \le n$). -/
def kAdicEmbed (K : ℕ) {a n : ℕ} (h : a ≤ n) (r : Fin (K ^ a)) :
    Fin (K ^ (n - a)) ↪ Fin (K ^ n) where
  toFun j' := ⟨r.val * K ^ (n - a) + j'.val, by
    have hpow : K ^ a * K ^ (n - a) = K ^ n := by rw [← pow_add, Nat.add_sub_of_le h]
    calc r.val * K ^ (n - a) + j'.val
        < r.val * K ^ (n - a) + K ^ (n - a) := Nat.add_lt_add_left j'.isLt _
      _ = (r.val + 1) * K ^ (n - a) := by ring
      _ ≤ K ^ a * K ^ (n - a) := Nat.mul_le_mul_right _ r.isLt
      _ = K ^ n := hpow⟩
  inj' j₁ j₂ heq := by
    apply Fin.ext
    have hval : r.val * K ^ (n - a) + j₁.val = r.val * K ^ (n - a) + j₂.val :=
      congrArg Fin.val heq
    exact Nat.add_left_cancel hval

/-- Explicit natural-number value of the child-block embedding `kAdicEmbed`. -/
@[simp, grind =]
lemma kAdicEmbed_val (K : ℕ) {a n : ℕ} (h : a ≤ n) (r : Fin (K ^ a)) (j' : Fin (K ^ (n - a))) :
    (kAdicEmbed K h r j' : ℕ) = r.val * K ^ (n - a) + j'.val := rfl

/-- The finset of level-$n$ $K$-adic sub-indices contained in level-$a$ parent block `r`. -/
def kAdicSub (K a n : ℕ) (h : a ≤ n) (r : Fin (K ^ a)) : Finset (Fin (K ^ n)) :=
  Finset.univ.map (kAdicEmbed K h r)

/-- Definitional unfolding of `kAdicSub` as the image of `Finset.univ` under `kAdicEmbed`. -/
lemma kAdicSub_def (K a n : ℕ) (h : a ≤ n) (r : Fin (K ^ a)) :
    kAdicSub K a n h r = Finset.univ.map (kAdicEmbed K h r) := rfl

/-- For $K \ge 1$ and $a \le n$, `j` lies in `kAdicSub K a n h r` iff
`j.val / K ^ (n - a) = r.val`. -/
lemma mem_kAdicSub_iff {K : ℕ} (hK : 1 ≤ K) {a n : ℕ} (h : a ≤ n)
    {r : Fin (K ^ a)} {j : Fin (K ^ n)} :
    j ∈ kAdicSub K a n h r ↔ j.val / K ^ (n - a) = r.val := by
  have hM : 0 < K ^ (n - a) := pow_pos (by omega) _
  rw [kAdicSub_def, Finset.mem_map]
  constructor
  · rintro ⟨j', _, rfl⟩
    simp only [kAdicEmbed_val]
    rw [mul_comm r.val, Nat.mul_add_div hM, Nat.div_eq_of_lt j'.isLt, add_zero]
  · intro hdiv
    refine ⟨⟨j.val % K ^ (n - a), Nat.mod_lt _ hM⟩, Finset.mem_univ _, Fin.ext ?_⟩
    simp only [kAdicEmbed_val]
    rw [← hdiv, mul_comm, Nat.div_add_mod]

/-- For $K \ge 1$ and $a \le n$, distinct level-$a$ parent blocks yield disjoint level-$n$
sub-blocks `kAdicSub K a n h`. -/
lemma kAdicSub_disjoint {K : ℕ} (hK : 1 ≤ K) {a n : ℕ} (h : a ≤ n) :
    Set.PairwiseDisjoint (Finset.univ : Finset (Fin (K ^ a))) (kAdicSub K a n h) := by
  intro r₁ _ r₂ _ hne
  change Disjoint (kAdicSub K a n h r₁) (kAdicSub K a n h r₂)
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  rw [mem_kAdicSub_iff hK] at hj₁ hj₂
  exact hne (Fin.ext (hj₁.symm.trans hj₂))

/-- For $K \ge 1$ and $a \le n$, the level-$n$ sub-blocks `kAdicSub K a n h r` partition
`Fin (K ^ n)`. -/
lemma biUnion_kAdicSub_univ {K : ℕ} (hK : 1 ≤ K) {a n : ℕ} (h : a ≤ n) :
    (Finset.univ : Finset (Fin (K ^ a))).biUnion (kAdicSub K a n h) = Finset.univ := by
  ext j
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  have hM : 0 < K ^ (n - a) := pow_pos (by omega) _
  have hlt : j.val / K ^ (n - a) < K ^ a := by
    rw [Nat.div_lt_iff_lt_mul hM, ← pow_add, Nat.add_sub_of_le h]
    exact j.isLt
  exact ⟨⟨j.val / K ^ (n - a), hlt⟩, (mem_kAdicSub_iff hK h).mpr rfl⟩

/-- Transitivity of $K$-adic sub-block refinement across scales $a \le b \le n$ for $K \ge 1$. -/
lemma kAdicSub_biUnion {K : ℕ} (hK : 1 ≤ K) {a b n : ℕ} (hab : a ≤ b) (hbn : b ≤ n)
    (r : Fin (K ^ a)) :
    (kAdicSub K a b hab r).biUnion (kAdicSub K b n hbn) =
      kAdicSub K a n (hab.trans hbn) r := by
  ext j
  have hMb : 0 < K ^ (n - b) := pow_pos (by omega) _
  simp only [Finset.mem_biUnion, mem_kAdicSub_iff hK]
  constructor
  · rintro ⟨q, hq, hj⟩
    rw [← hq, ← hj, Nat.div_div_eq_div_mul, ← pow_add, show n - b + (b - a) = n - a by omega]
  · intro hj
    have hlt : j.val / K ^ (n - b) < K ^ b := by
      rw [Nat.div_lt_iff_lt_mul hMb, ← pow_add, Nat.add_sub_of_le hbn]
      exact j.isLt
    refine ⟨⟨j.val / K ^ (n - b), hlt⟩, ?_, rfl⟩
    rw [Nat.div_div_eq_div_mul, ← pow_add, show n - b + (b - a) = n - a by omega]
    exact hj

/-- Exact affine preimage of a child $K$-adic interval under the rescaling of parent block `r`. -/
lemma preimage_kAdicInterval_kAdicEmbed {K : ℕ} (hK : 1 ≤ K) {a n : ℕ} (h : a ≤ n)
    (r : Fin (K ^ a)) (j' : Fin (K ^ (n - a))) :
    (fun u : ℝ ↦ kAdicMid K a r + ((K : ℝ) ^ a)⁻¹ * u) ⁻¹'
        kAdicInterval K n (kAdicEmbed K h r j') =
      kAdicInterval K (n - a) j' := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hKa : (0 : ℝ) < (K : ℝ) ^ a := pow_pos hKpos a
  have hKna : (0 : ℝ) < (K : ℝ) ^ (n - a) := pow_pos hKpos (n - a)
  have hpow : (K : ℝ) ^ n = (K : ℝ) ^ a * (K : ℝ) ^ (n - a) := by
    rw [← pow_add, Nat.add_sub_of_le h]
  ext u
  simp only [Set.mem_preimage, mem_kAdicInterval_iff, kAdicMid_def, kAdicEmbed_val,
    Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  have hL : -1 + 2 * ((r : ℝ) * (K : ℝ) ^ (n - a) + (j' : ℝ)) / (K : ℝ) ^ n =
      (-1 + (2 * (r : ℝ) + 1) / (K : ℝ) ^ a) +
        ((K : ℝ) ^ a)⁻¹ * (-1 + 2 * (j' : ℝ) / (K : ℝ) ^ (n - a)) := by
    rw [hpow]; field_simp [hKa.ne', hKna.ne']; ring
  have hR : -1 + 2 * ((r : ℝ) * (K : ℝ) ^ (n - a) + (j' : ℝ) + 1) / (K : ℝ) ^ n =
      (-1 + (2 * (r : ℝ) + 1) / (K : ℝ) ^ a) +
        ((K : ℝ) ^ a)⁻¹ * (-1 + 2 * ((j' : ℝ) + 1) / (K : ℝ) ^ (n - a)) := by
    rw [hpow]; field_simp [hKa.ne', hKna.ne']; ring
  rw [hL, hR]
  have hinv_pos : (0 : ℝ) < ((K : ℝ) ^ a)⁻¹ := inv_pos.mpr hKa
  constructor <;> rintro ⟨hl, hr⟩
  · exact ⟨(mul_le_mul_iff_right₀ hinv_pos).mp (by linarith),
      (mul_le_mul_iff_right₀ hinv_pos).mp (by linarith)⟩
  · exact ⟨by linarith [(mul_le_mul_iff_right₀ hinv_pos).mpr hl],
      by linarith [(mul_le_mul_iff_right₀ hinv_pos).mpr hr]⟩

/-- For $K \ge 1$ and $a \le n$, every level-$n$ subinterval indexed in `kAdicSub K a n h r` is
contained in the parent interval `kAdicInterval K a r`. -/
lemma kAdicInterval_subset_of_mem_kAdicSub {K : ℕ} (hK : 1 ≤ K) {a n : ℕ} (h : a ≤ n)
    {r : Fin (K ^ a)} {j : Fin (K ^ n)} (hj : j ∈ kAdicSub K a n h r) :
    kAdicInterval K n j ⊆ kAdicInterval K a r := by
  rw [kAdicSub_def, Finset.mem_map] at hj
  rcases hj with ⟨j', _, rfl⟩
  have hKa : (0 : ℝ) < (K : ℝ) ^ a := pow_pos (by exact_mod_cast (by omega : 0 < K)) a
  intro t ht
  let u : ℝ := (K : ℝ) ^ a * (t - kAdicMid K a r)
  have htu : kAdicMid K a r + ((K : ℝ) ^ a)⁻¹ * u = t := by
    simp only [u]; field_simp [hKa.ne']; ring
  have hu_mem : u ∈ kAdicInterval K (n - a) j' := by
    rw [← preimage_kAdicInterval_kAdicEmbed hK h r j', Set.mem_preimage, htu]
    exact ht
  have hu_unit := kAdicInterval_subset_unit hK (n - a) j' hu_mem
  rw [mem_kAdicInterval_iff]
  have hmid : kAdicMid K a r - ((K : ℝ) ^ a)⁻¹ = -1 + 2 * (r : ℝ) / (K : ℝ) ^ a := by
    rw [kAdicMid_def]; field_simp [hKa.ne']; ring
  have hmid' : kAdicMid K a r + ((K : ℝ) ^ a)⁻¹ = -1 + 2 * ((r : ℝ) + 1) / (K : ℝ) ^ a := by
    rw [kAdicMid_def]; field_simp [hKa.ne']; ring
  have h1 : -((K : ℝ) ^ a)⁻¹ ≤ ((K : ℝ) ^ a)⁻¹ * u := by
    nlinarith [inv_pos.mpr hKa, hu_unit.1]
  have h2 : ((K : ℝ) ^ a)⁻¹ * u ≤ ((K : ℝ) ^ a)⁻¹ := by
    nlinarith [inv_pos.mpr hKa, hu_unit.2]
  exact ⟨by linarith, by linarith⟩

end KAdicIntervals

/-! ### $K$-adic Decoupling and Bilinear Constants at $p = 6$ -/

section Constants

/-- A family of $K^n$ functions supported in the vertical $K^{-2n}$-neighborhoods of $\eta$ over
the $K$-adic intervals at scale $n$. -/
def IsKAdicSupported (K : ℕ) (η : ℝ → ℝ) (n : ℕ)
    (f : Fin (K ^ n) → EuclideanSpace ℝ (Fin 2) → ℂ) : Prop :=
  ∀ j : Fin (K ^ n),
    IsCurvePacket (curveNbhd η (((K : ℝ) ^ (2 * n))⁻¹) (kAdicInterval K n j)) (f j)

/-- Definitional equality for `IsKAdicSupported`. -/
lemma isKAdicSupported_def (K : ℕ) (η : ℝ → ℝ) (n : ℕ)
    (f : Fin (K ^ n) → EuclideanSpace ℝ (Fin 2) → ℂ) :
    IsKAdicSupported K η n f =
      ∀ j : Fin (K ^ n),
        IsCurvePacket (curveNbhd η (((K : ℝ) ^ (2 * n))⁻¹) (kAdicInterval K n j)) (f j) := rfl

/-- Componentwise `IsCurvePacket` characterization of `IsKAdicSupported`. -/
@[grind =]
lemma isKAdicSupported_iff {K : ℕ} {η : ℝ → ℝ} {n : ℕ}
    {f : Fin (K ^ n) → EuclideanSpace ℝ (Fin 2) → ℂ} :
    IsKAdicSupported K η n f ↔
      ∀ j : Fin (K ^ n),
        IsCurvePacket (curveNbhd η (((K : ℝ) ^ (2 * n))⁻¹) (kAdicInterval K n j)) (f j) := Iff.rfl

/-- Positive non-vacuity witness: the identically zero packet family is $K$-adically supported
along any phase $\eta$ at any scale $n$. -/
lemma isKAdicSupported_zero (K : ℕ) (η : ℝ → ℝ) (n : ℕ) :
    IsKAdicSupported K η n 0 :=
  fun _ ↦ isCurvePacket_zero _

/-- Separation predicate stating that two $K$-adic intervals at scales $a$ and $b$ are at least
$2 / K$ apart. -/
def KAdicSeparated (K a b : ℕ) (r : Fin (K ^ a)) (s : Fin (K ^ b)) : Prop :=
  ∀ t₁ ∈ kAdicInterval K a r, ∀ t₂ ∈ kAdicInterval K b s, 2 / (K : ℝ) ≤ |t₁ - t₂|

/-- Definitional equality for `KAdicSeparated`. -/
lemma kAdicSeparated_def (K a b : ℕ) (r : Fin (K ^ a)) (s : Fin (K ^ b)) :
    KAdicSeparated K a b r s =
      ∀ t₁ ∈ kAdicInterval K a r, ∀ t₂ ∈ kAdicInterval K b s, 2 / (K : ℝ) ≤ |t₁ - t₂| := rfl

/-- Pointwise separation characterization of `KAdicSeparated`. -/
@[grind =]
lemma kAdicSeparated_iff {K a b : ℕ} {r : Fin (K ^ a)} {s : Fin (K ^ b)} :
    KAdicSeparated K a b r s ↔
      ∀ t₁ ∈ kAdicInterval K a r, ∀ t₂ ∈ kAdicInterval K b s, 2 / (K : ℝ) ≤ |t₁ - t₂| := Iff.rfl

/-- Symmetry of $K$-adic block separation `KAdicSeparated`. -/
lemma KAdicSeparated.symm {K a b : ℕ} {r : Fin (K ^ a)} {s : Fin (K ^ b)}
    (h : KAdicSeparated K a b r s) : KAdicSeparated K b a s r := fun t₁ ht₁ t₂ ht₂ ↦ by
  rw [abs_sub_comm]
  exact h t₂ ht₂ t₁ ht₁

/-- Refining the second block to a level-$b'$ child sub-block preserves `KAdicSeparated` for
$K \ge 1$ and $b \le b'$. -/
lemma KAdicSeparated.sub_right {K : ℕ} (hK : 1 ≤ K) {a b b' : ℕ} (hb : b ≤ b')
    {r : Fin (K ^ a)} {s : Fin (K ^ b)} {q : Fin (K ^ b')}
    (hsep : KAdicSeparated K a b r s) (hq : q ∈ kAdicSub K b b' hb s) :
    KAdicSeparated K a b' r q := fun t₁ ht₁ t₂ ht₂ ↦
  hsep t₁ ht₁ t₂ (kAdicInterval_subset_of_mem_kAdicSub hK hb hq ht₂)

/-- For $K \ge 1$, two level-$1$ indices at discrete distance at least $2$ are $K$-adically
separated. -/
lemma kAdicSeparated_level_one {K : ℕ} (hK : 1 ≤ K) {r s : Fin (K ^ 1)}
    (hsep : 2 ≤ Int.natAbs ((r.val : ℤ) - (s.val : ℤ))) :
    KAdicSeparated K 1 1 r s := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  intro t₁ ht₁ t₂ ht₂
  rw [mem_kAdicInterval_iff] at ht₁ ht₂
  simp only [pow_one] at ht₁ ht₂
  have hcases : r.val + 2 ≤ s.val ∨ s.val + 2 ≤ r.val := by omega
  rcases hcases with hlt | hgt
  · have hcast : (r : ℝ) + 2 ≤ (s : ℝ) := by exact_mod_cast hlt
    have hdiff : 2 / (K : ℝ) ≤ t₂ - t₁ := by
      have : 2 * ((r : ℝ) + 1) / (K : ℝ) + 2 / (K : ℝ) ≤ 2 * (s : ℝ) / (K : ℝ) := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hKpos.le
      linarith
    rw [abs_sub_comm]
    exact hdiff.trans (le_abs_self _)
  · have hcast : (s : ℝ) + 2 ≤ (r : ℝ) := by exact_mod_cast hgt
    have hdiff : 2 / (K : ℝ) ≤ t₁ - t₂ := by
      have : 2 * ((s : ℝ) + 1) / (K : ℝ) + 2 / (K : ℝ) ≤ 2 * (r : ℝ) / (K : ℝ) := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hKpos.le
      linarith
    exact hdiff.trans (le_abs_self _)

/-- Positive non-vacuity witness: for $K \ge 3$, there exist $K$-adically separated level-$1$
blocks. -/
lemma exists_kAdicSeparated {K : ℕ} (hK : 3 ≤ K) :
    ∃ r s : Fin (K ^ 1), KAdicSeparated K 1 1 r s := by
  refine ⟨⟨0, by simp; omega⟩, ⟨2, by simp; omega⟩, ?_⟩
  exact kAdicSeparated_level_one (by omega) (by norm_num)

/-- Negative witness: for $K \ge 1$, no $K$-adic block at any scale $a$ is $K$-adically separated
from itself. -/
lemma not_kAdicSeparated_self {K a : ℕ} (hK : 1 ≤ K) (r : Fin (K ^ a)) :
    ¬ KAdicSeparated K a a r r := by
  intro hsep
  have hmem : kAdicMid K a r ∈ kAdicInterval K a r := kAdicMid_mem hK a r
  have hle := hsep _ hmem _ hmem
  rw [sub_self, abs_zero] at hle
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hpos : (0 : ℝ) < 2 / (K : ℝ) := div_pos zero_lt_two hKpos
  linarith

/-- Uniform $K$-adic $\ell^2(L^6)$ decoupling predicate across the rescaling-invariant class
`IsCurvedPhase η c_eta M` at scale $n$. -/
def HasCurveDec6 (c_eta M : ℝ) (K n : ℕ) (D : ℝ≥0∞) : Prop :=
  ∀ (η : ℝ → ℝ), IsCurvedPhase η c_eta M →
    ∀ (f : Fin (K ^ n) → EuclideanSpace ℝ (Fin 2) → ℂ), IsKAdicSupported K η n f →
      eLpNorm (∑ j : Fin (K ^ n), f j) 6 volume ≤ D * finsetLpMixedNorm Finset.univ 2 6 f volume

/-- Definitional equality for the uniform $K$-adic $\ell^2(L^6)$ decoupling predicate
`HasCurveDec6`. -/
lemma hasCurveDec6_def (c_eta M : ℝ) (K n : ℕ) (D : ℝ≥0∞) :
    HasCurveDec6 c_eta M K n D =
      ∀ (η : ℝ → ℝ), IsCurvedPhase η c_eta M →
        ∀ (f : Fin (K ^ n) → EuclideanSpace ℝ (Fin 2) → ℂ), IsKAdicSupported K η n f →
          eLpNorm (∑ j : Fin (K ^ n), f j) 6 volume ≤
            D * finsetLpMixedNorm Finset.univ 2 6 f volume := rfl

/-- Optimal uniform $K$-adic $\ell^2(L^6)$ decoupling constant at scale $n$. -/
noncomputable def curveDec6 (c_eta M : ℝ) (K n : ℕ) : ℝ≥0∞ :=
  sInf {D : ℝ≥0∞ | HasCurveDec6 c_eta M K n D}

/-- Definitional equality for the optimal $K$-adic $\ell^2(L^6)$ decoupling constant
`curveDec6`. -/
lemma curveDec6_def (c_eta M : ℝ) (K n : ℕ) :
    curveDec6 c_eta M K n = sInf {D : ℝ≥0∞ | HasCurveDec6 c_eta M K n D} := rfl

/-- Uniform asymmetric $(2, 4)$-bilinear $L^6$ decoupling predicate at scales $(a, b)$ inside
scale $n$ for $2 / K$-separated $K$-adic blocks. -/
def HasCurveBil6 (c_eta M : ℝ) (K a b n : ℕ) (ha : a ≤ n) (hb : b ≤ n) (B : ℝ≥0∞) : Prop :=
  ∀ (η : ℝ → ℝ), IsCurvedPhase η c_eta M →
    ∀ (f : Fin (K ^ n) → EuclideanSpace ℝ (Fin 2) → ℂ), IsKAdicSupported K η n f →
      ∀ (r : Fin (K ^ a)) (s : Fin (K ^ b)), KAdicSeparated K a b r s →
        (∫⁻ x, ‖(∑ j ∈ kAdicSub K a n ha r, f j) x‖ₑ ^ (2 : ℝ) *
            ‖(∑ j ∈ kAdicSub K b n hb s, f j) x‖ₑ ^ (4 : ℝ) ∂volume) ^ (1 / (6 : ℝ)) ≤
          B * (finsetLpMixedNorm (kAdicSub K a n ha r) 2 6 f volume) ^ (1 / (3 : ℝ)) *
            (finsetLpMixedNorm (kAdicSub K b n hb s) 2 6 f volume) ^ (2 / (3 : ℝ))

/-- Definitional equality for the uniform $(2, 4)$-bilinear decoupling predicate
`HasCurveBil6`. -/
lemma hasCurveBil6_def (c_eta M : ℝ) (K a b n : ℕ) (ha : a ≤ n) (hb : b ≤ n) (B : ℝ≥0∞) :
    HasCurveBil6 c_eta M K a b n ha hb B =
      ∀ (η : ℝ → ℝ), IsCurvedPhase η c_eta M →
        ∀ (f : Fin (K ^ n) → EuclideanSpace ℝ (Fin 2) → ℂ), IsKAdicSupported K η n f →
          ∀ (r : Fin (K ^ a)) (s : Fin (K ^ b)), KAdicSeparated K a b r s →
            (∫⁻ x, ‖(∑ j ∈ kAdicSub K a n ha r, f j) x‖ₑ ^ (2 : ℝ) *
                ‖(∑ j ∈ kAdicSub K b n hb s, f j) x‖ₑ ^ (4 : ℝ) ∂volume) ^ (1 / (6 : ℝ)) ≤
              B * (finsetLpMixedNorm (kAdicSub K a n ha r) 2 6 f volume) ^ (1 / (3 : ℝ)) *
                (finsetLpMixedNorm (kAdicSub K b n hb s) 2 6 f volume) ^ (2 / (3 : ℝ)) := rfl

/-- Optimal uniform bilinear $(2, 4)$-decoupling constant $B(a, b; n)$. -/
noncomputable def curveBil6 (c_eta M : ℝ) (K a b n : ℕ) (ha : a ≤ n) (hb : b ≤ n) : ℝ≥0∞ :=
  sInf {B : ℝ≥0∞ | HasCurveBil6 c_eta M K a b n ha hb B}

/-- Definitional equality for the optimal $(2, 4)$-bilinear decoupling constant `curveBil6`. -/
lemma curveBil6_def (c_eta M : ℝ) (K a b n : ℕ) (ha : a ≤ n) (hb : b ≤ n) :
    curveBil6 c_eta M K a b n ha hb = sInf {B : ℝ≥0∞ | HasCurveBil6 c_eta M K a b n ha hb B} := rfl

private lemma memLp_of_isKAdicSupported {K n : ℕ} {η : ℝ → ℝ} {c_eta M : ℝ}
    (hη : IsCurvedPhase η c_eta M) {f : Fin (K ^ n) → EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : IsKAdicSupported K η n f) (j : Fin (K ^ n)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    MemLp (f j) p volume :=
  (hf j).memLp (isBounded_curveNbhd hη.1.continuous _ (isBounded_kAdicInterval K n j)) hp

private lemma sum_ae_zero_of_finsetLpMixedNorm_eq_zero {ι : Type*} (s : Finset ι) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) {f : ι → EuclideanSpace ℝ (Fin 2) → ℂ}
    (h0 : finsetLpMixedNorm s 2 p f volume = 0) :
    ∑ i ∈ s, f i =ᵐ[volume] 0 := by
  have h_each : ∀ i ∈ s, f i =ᵐ[volume] 0 := fun i hi ↦
    (eLpNorm_eq_zero_iff hp0).1 ((finsetLpMixedNorm_eq_zero_iff two_ne_zero).1 h0 i hi)
  filter_upwards [(ae_ball_iff s.countable_toSet).2 h_each] with x hx
  simp [Finset.sum_apply, Finset.sum_eq_zero hx]

/-- The optimal constant `curveDec6 c_eta M K n` is itself an admissible $\ell^2(L^6)$ decoupling
constant. -/
theorem hasCurveDec6_curveDec6 (c_eta M : ℝ) (K n : ℕ) :
    HasCurveDec6 c_eta M K n (curveDec6 c_eta M K n) := by
  intro η hη f hf
  set A := finsetLpMixedNorm Finset.univ 2 6 f volume
  rcases eq_or_ne A 0 with hA0 | hA0
  · have hsum : ∑ j : Fin (K ^ n), f j =ᵐ[volume] 0 :=
      sum_ae_zero_of_finsetLpMixedNorm_eq_zero Finset.univ (by norm_num) hA0
    rw [eLpNorm_congr_ae hsum, eLpNorm_zero]
    exact zero_le
  · have hA_top : A ≠ ∞ :=
      (finsetLpMixedNorm_lt_top_of_memLp fun j _ ↦
        memLp_of_isKAdicSupported hη hf j (by norm_num)).ne
    rw [← ENNReal.div_le_iff_le_mul (Or.inl hA0) (Or.inl hA_top)]
    exact le_sInf fun D hD ↦
      (ENNReal.div_le_iff_le_mul (Or.inl hA0) (Or.inl hA_top)).2 (hD η hη f hf)

/-- Infimum characterization: `curveDec6 c_eta M K n ≤ D` iff `HasCurveDec6 c_eta M K n D`. -/
theorem curveDec6_le_iff {c_eta M : ℝ} {K n : ℕ} {D : ℝ≥0∞} :
    curveDec6 c_eta M K n ≤ D ↔ HasCurveDec6 c_eta M K n D :=
  ⟨fun h η hη f hf ↦ (hasCurveDec6_curveDec6 c_eta M K n η hη f hf).trans (by gcongr),
    fun h ↦ sInf_le h⟩

/-- The optimal constant `curveBil6 c_eta M K a b n ha hb` is itself an admissible
$(2, 4)$-bilinear decoupling constant. -/
theorem hasCurveBil6_curveBil6 (c_eta M : ℝ) (K a b n : ℕ) (ha : a ≤ n) (hb : b ≤ n) :
    HasCurveBil6 c_eta M K a b n ha hb (curveBil6 c_eta M K a b n ha hb) := by
  intro η hη f hf r s hsep
  set NI := finsetLpMixedNorm (kAdicSub K a n ha r) 2 6 f volume
  set NJ := finsetLpMixedNorm (kAdicSub K b n hb s) 2 6 f volume
  set A := NI ^ (1 / (3 : ℝ)) * NJ ^ (2 / (3 : ℝ))
  have hmul : curveBil6 c_eta M K a b n ha hb * NI ^ (1 / (3 : ℝ)) * NJ ^ (2 / (3 : ℝ)) =
      curveBil6 c_eta M K a b n ha hb * A := by rw [mul_assoc]
  rw [hmul]
  rcases eq_or_ne NI 0 with hI0 | hI0
  · have hFI : ∑ j ∈ kAdicSub K a n ha r, f j =ᵐ[volume] 0 :=
      sum_ae_zero_of_finsetLpMixedNorm_eq_zero _ (by norm_num) hI0
    have hzero : (fun x ↦ ‖(∑ j ∈ kAdicSub K a n ha r, f j) x‖ₑ ^ (2 : ℝ) *
        ‖(∑ j ∈ kAdicSub K b n hb s, f j) x‖ₑ ^ (4 : ℝ)) =ᵐ[volume] fun _ ↦ 0 := by
      filter_upwards [hFI] with x hx
      simp [hx]
    rw [lintegral_congr_ae hzero, lintegral_zero, ENNReal.zero_rpow_of_pos (by positivity)]
    exact zero_le
  rcases eq_or_ne NJ 0 with hJ0 | hJ0
  · have hFJ : ∑ j ∈ kAdicSub K b n hb s, f j =ᵐ[volume] 0 :=
      sum_ae_zero_of_finsetLpMixedNorm_eq_zero _ (by norm_num) hJ0
    have hzero : (fun x ↦ ‖(∑ j ∈ kAdicSub K a n ha r, f j) x‖ₑ ^ (2 : ℝ) *
        ‖(∑ j ∈ kAdicSub K b n hb s, f j) x‖ₑ ^ (4 : ℝ)) =ᵐ[volume] fun _ ↦ 0 := by
      filter_upwards [hFJ] with x hx
      simp [hx]
    rw [lintegral_congr_ae hzero, lintegral_zero, ENNReal.zero_rpow_of_pos (by positivity)]
    exact zero_le
  have hI_top : NI ≠ ∞ :=
    (finsetLpMixedNorm_lt_top_of_memLp fun j _ ↦
      memLp_of_isKAdicSupported hη hf j (by norm_num)).ne
  have hJ_top : NJ ≠ ∞ :=
    (finsetLpMixedNorm_lt_top_of_memLp fun j _ ↦
      memLp_of_isKAdicSupported hη hf j (by norm_num)).ne
  have hA0 : A ≠ 0 := by
    have hI_pos : 0 < NI ^ (1 / (3 : ℝ)) := ENNReal.rpow_pos (pos_iff_ne_zero.mpr hI0) hI_top
    have hJ_pos : 0 < NJ ^ (2 / (3 : ℝ)) := ENNReal.rpow_pos (pos_iff_ne_zero.mpr hJ0) hJ_top
    exact mul_ne_zero hI_pos.ne' hJ_pos.ne'
  have hA_top : A ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hI_top)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hJ_top)
  rw [← ENNReal.div_le_iff_le_mul (Or.inl hA0) (Or.inl hA_top)]
  exact le_sInf fun B hB ↦
    (ENNReal.div_le_iff_le_mul (Or.inl hA0) (Or.inl hA_top)).2
      (by simpa [A, mul_assoc] using hB η hη f hf r s hsep)

/-- Infimum characterization: `curveBil6 c_eta M K a b n ha hb ≤ B` iff
`HasCurveBil6 c_eta M K a b n ha hb B`. -/
theorem curveBil6_le_iff {c_eta M : ℝ} {K a b n : ℕ} {ha : a ≤ n} {hb : b ≤ n} {B : ℝ≥0∞} :
    curveBil6 c_eta M K a b n ha hb ≤ B ↔ HasCurveBil6 c_eta M K a b n ha hb B :=
  ⟨fun h η hη f hf r s hsep ↦
    (hasCurveBil6_curveBil6 c_eta M K a b n ha hb η hη f hf r s hsep).trans (by gcongr),
    fun h ↦ sInf_le h⟩

/-- Trivial Cauchy–Schwarz ceiling $D(n) \le (K^n)^{1/2}$ for the optimal $K$-adic
$\ell^2(L^6)$ decoupling constant. -/
theorem curveDec6_le_sqrt_card (c_eta M : ℝ) (K n : ℕ) :
    curveDec6 c_eta M K n ≤ ((K ^ n : ℕ) : ℝ≥0∞) ^ (1 / (2 : ℝ)) := by
  rw [curveDec6_le_iff]
  intro η _ f _
  have h := eLpNorm_sum_le_card_rpow_mul_finsetLpMixedNorm (Finset.univ : Finset (Fin (K ^ n)))
    (p := 6) (q := 2) (by norm_num) (by norm_num) ENNReal.ofNat_ne_top f volume
  have hexp : (1 : ℝ) - 1 / (2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
  rw [hexp, Finset.card_univ, Fintype.card_fin] at h
  exact h

end Constants

/-! ### Parabolic Rescaling and Base Bilinear Bound -/

section RescalingAndBase

/-- Parabolic rescaling for a level-$a$ sub-block inside scale $n$:
$\lVert F_{a, r} \rVert_{L^6} \le D(n - a) \cdot (\sum_{j \in \mathrm{sub}_{a, n}(r)}
\lVert f_j \rVert_{L^6}^2)^{1/2}$. -/
theorem eLpNorm_kAdicSub_le_curveDec6 {c_eta M : ℝ} {K a n : ℕ} (hK : 1 ≤ K) (ha : a ≤ n)
    {η : ℝ → ℝ} (hη : IsCurvedPhase η c_eta M)
    {f : Fin (K ^ n) → EuclideanSpace ℝ (Fin 2) → ℂ} (hf : IsKAdicSupported K η n f)
    (r : Fin (K ^ a)) :
    eLpNorm (∑ j ∈ kAdicSub K a n ha r, f j) 6 volume ≤
      curveDec6 c_eta M K (n - a) * finsetLpMixedNorm (kAdicSub K a n ha r) 2 6 f volume := by
  let m : ℝ := kAdicMid K a r
  let σ : ℝ := ((K : ℝ) ^ a)⁻¹
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hσ : 0 < σ := inv_pos.mpr (pow_pos hKpos a)
  let ξ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![m, η m]
  let η' : ℝ → ℝ := rescalePhase η m σ
  have hη' : IsCurvedPhase η' c_eta M := hη.rescalePhase m hσ.ne'
  let g : Fin (K ^ (n - a)) → EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun j' ↦ rescalePacket ξ₀ (deriv η m) σ hσ.ne' (f (kAdicEmbed K ha r j'))
  have hg : IsKAdicSupported K η' (n - a) g := fun j' ↦ by
    have hresc := (hf (kAdicEmbed K ha r j')).rescalePacket m hσ
    have hthick : ((K : ℝ) ^ (2 * n))⁻¹ / σ ^ 2 = ((K : ℝ) ^ (2 * (n - a)))⁻¹ := by
      simp only [σ]
      have hpow : (K : ℝ) ^ (2 * n) = (K : ℝ) ^ (2 * a) * (K : ℝ) ^ (2 * (n - a)) := by
        rw [← pow_add, show 2 * a + 2 * (n - a) = 2 * n by omega]
      rw [hpow]
      have h1 : (K : ℝ) ^ a ≠ 0 := (pow_pos hKpos a).ne'
      have h2 : (K : ℝ) ^ (n - a) ≠ 0 := (pow_pos hKpos (n - a)).ne'
      field_simp [h1, h2]
      ring
    rw [hthick, preimage_kAdicInterval_kAdicEmbed hK ha r j'] at hresc
    exact hresc
  have hdec := hasCurveDec6_curveDec6 c_eta M K (n - a) η' hη' g hg
  set c : ℝ≥0∞ := (ENNReal.ofReal |σ ^ 3|) ^ (1 / (6 : ℝ≥0∞).toReal)
  have hc0 : c ≠ 0 := by
    refine (ENNReal.rpow_pos ?_ ENNReal.ofReal_ne_top).ne'
    exact ENNReal.ofReal_pos.mpr (abs_pos.mpr (pow_ne_zero 3 hσ.ne'))
  have hc_top : c ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have hlhs : eLpNorm (∑ j' : Fin (K ^ (n - a)), g j') 6 volume =
      c * eLpNorm (∑ j ∈ kAdicSub K a n ha r, f j) 6 volume := by
    rw [show ∑ j' : Fin (K ^ (n - a)), g j' =
        rescalePacket ξ₀ (deriv η m) σ hσ.ne' (∑ j ∈ kAdicSub K a n ha r, f j) by
      rw [kAdicSub_def, Finset.sum_map, rescalePacket_sum]]
    exact eLpNorm_rescalePacket ξ₀ (deriv η m) σ hσ.ne' _ 6
  have hrhs : finsetLpMixedNorm Finset.univ 2 6 g volume =
      c * finsetLpMixedNorm (kAdicSub K a n ha r) 2 6 f volume := by
    rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
      finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
      show (2 : ℝ≥0∞).toReal = 2 by simp, kAdicSub_def, Finset.sum_map]
    have hterm : ∀ j' : Fin (K ^ (n - a)),
        eLpNorm (g j') 6 volume ^ (2 : ℝ) =
          c ^ (2 : ℝ) * eLpNorm (f (kAdicEmbed K ha r j')) 6 volume ^ (2 : ℝ) := fun j' ↦ by
      rw [show eLpNorm (g j') 6 volume = c * eLpNorm (f (kAdicEmbed K ha r j')) 6 volume from
        eLpNorm_rescalePacket ξ₀ (deriv η m) σ hσ.ne' _ 6,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    simp_rw [hterm]
    rw [← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
  rw [hlhs, hrhs, mul_left_comm] at hdec
  calc eLpNorm (∑ j ∈ kAdicSub K a n ha r, f j) 6 volume
      = c⁻¹ * (c * eLpNorm (∑ j ∈ kAdicSub K a n ha r, f j) 6 volume) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hc_top, one_mul]
    _ ≤ c⁻¹ * (c * (curveDec6 c_eta M K (n - a) *
          finsetLpMixedNorm (kAdicSub K a n ha r) 2 6 f volume)) := by gcongr
    _ = curveDec6 c_eta M K (n - a) * finsetLpMixedNorm (kAdicSub K a n ha r) 2 6 f volume := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hc_top, one_mul]

/-- Base Hölder bilinear bound: $B(a, b; n) \le D(n - a)^{1/3} D(n - b)^{2/3}$. -/
theorem curveBil6_le_curveDec6_rpow {c_eta M : ℝ} {K a b n : ℕ} (hK : 1 ≤ K)
    (ha : a ≤ n) (hb : b ≤ n) :
    curveBil6 c_eta M K a b n ha hb ≤
      curveDec6 c_eta M K (n - a) ^ (1 / (3 : ℝ)) *
        curveDec6 c_eta M K (n - b) ^ (2 / (3 : ℝ)) := by
  rw [curveBil6_le_iff]
  intro η hη f hf r s _
  set FI := ∑ j ∈ kAdicSub K a n ha r, f j
  set FJ := ∑ j ∈ kAdicSub K b n hb s, f j
  have hFI_m : AEStronglyMeasurable FI volume :=
    Finset.aestronglyMeasurable_sum _ fun j _ ↦ (hf j).1.aestronglyMeasurable
  have hFJ_m : AEStronglyMeasurable FJ volume :=
    Finset.aestronglyMeasurable_sum _ fun j _ ↦ (hf j).1.aestronglyMeasurable
  have hhc : Real.HolderConjugate (3 : ℝ) (3 / 2 : ℝ) := by
    constructor <;> norm_num
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hhc
    (hFI_m.eNorm.pow_const (2 : ℝ)) (hFJ_m.eNorm.pow_const (4 : ℝ))
  have hpowI : (∫⁻ x, (‖FI x‖ₑ ^ (2 : ℝ)) ^ (3 : ℝ) ∂volume) ^ (1 / (3 : ℝ)) =
      (eLpNorm FI 6 volume) ^ (2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hFI_m,
      show (6 : ℝ≥0∞).toReal = 6 by simp, ← ENNReal.rpow_mul,
      show (1 / (6 : ℝ)) * 2 = 1 / 3 by norm_num]
    congr 1
    exact lintegral_congr fun x ↦ by rw [← ENNReal.rpow_mul]; norm_num
  have hpowJ : (∫⁻ x, (‖FJ x‖ₑ ^ (4 : ℝ)) ^ (3 / 2 : ℝ) ∂volume) ^ (1 / (3 / 2 : ℝ)) =
      (eLpNorm FJ 6 volume) ^ (4 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hFJ_m,
      show (6 : ℝ≥0∞).toReal = 6 by simp, ← ENNReal.rpow_mul,
      show (1 / (6 : ℝ)) * 4 = 1 / (3 / 2) by norm_num]
    congr 1
    exact lintegral_congr fun x ↦ by rw [← ENNReal.rpow_mul]; norm_num
  rw [hpowI, hpowJ] at hhold
  have h6 : (∫⁻ x, ‖FI x‖ₑ ^ (2 : ℝ) * ‖FJ x‖ₑ ^ (4 : ℝ) ∂volume) ^ (1 / (6 : ℝ)) ≤
      (eLpNorm FI 6 volume) ^ (1 / (3 : ℝ)) * (eLpNorm FJ 6 volume) ^ (2 / (3 : ℝ)) := by
    calc (∫⁻ x, ‖FI x‖ₑ ^ (2 : ℝ) * ‖FJ x‖ₑ ^ (4 : ℝ) ∂volume) ^ (1 / (6 : ℝ))
        ≤ ((eLpNorm FI 6 volume) ^ (2 : ℝ) * (eLpNorm FJ 6 volume) ^ (4 : ℝ)) ^ (1 / (6 : ℝ)) :=
          ENNReal.rpow_le_rpow hhold (by positivity)
      _ = (eLpNorm FI 6 volume) ^ (1 / (3 : ℝ)) * (eLpNorm FJ 6 volume) ^ (2 / (3 : ℝ)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul]
          norm_num
  have hI_dec := eLpNorm_kAdicSub_le_curveDec6 hK ha hη hf r
  have hJ_dec := eLpNorm_kAdicSub_le_curveDec6 hK hb hη hf s
  calc (∫⁻ x, ‖FI x‖ₑ ^ (2 : ℝ) * ‖FJ x‖ₑ ^ (4 : ℝ) ∂volume) ^ (1 / (6 : ℝ))
      ≤ (eLpNorm FI 6 volume) ^ (1 / (3 : ℝ)) * (eLpNorm FJ 6 volume) ^ (2 / (3 : ℝ)) := h6
    _ ≤ (curveDec6 c_eta M K (n - a) *
          finsetLpMixedNorm (kAdicSub K a n ha r) 2 6 f volume) ^ (1 / (3 : ℝ)) *
        (curveDec6 c_eta M K (n - b) *
          finsetLpMixedNorm (kAdicSub K b n hb s) 2 6 f volume) ^ (2 / (3 : ℝ)) :=
        mul_le_mul' (ENNReal.rpow_le_rpow hI_dec (by positivity))
          (ENNReal.rpow_le_rpow hJ_dec (by positivity))
    _ = curveDec6 c_eta M K (n - a) ^ (1 / (3 : ℝ)) *
          curveDec6 c_eta M K (n - b) ^ (2 / (3 : ℝ)) *
          (finsetLpMixedNorm (kAdicSub K a n ha r) 2 6 f volume) ^ (1 / (3 : ℝ)) *
          (finsetLpMixedNorm (kAdicSub K b n hb s) 2 6 f volume) ^ (2 / (3 : ℝ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
        ring

end RescalingAndBase

/-! ### Global Plancherel Orthogonality and Efficient-Congruencing Step -/

section EfficientCongruencing

/-- Band-width constant $B_{\mathrm{band}} = \lceil 1 + (M + 3) K / (2 c_\eta) \rceil$ controlling
frequency overlap of $S_{2b, q_1} + (S_{b, s} - S_{b, s} + S_{b, s} - S_{b, s})$ with
$S_{2b, q_2}$. -/
noncomputable def orthBandWidth (c_eta M : ℝ) (K : ℕ) : ℕ :=
  ⌈1 + (M + 3) * (K : ℝ) / (2 * c_eta)⌉₊

private lemma disjoint_band_curveNbhd {c_eta M : ℝ} (hc : 0 < c_eta) {K a b : ℕ}
    (hK : 1 ≤ K) (hab : a ≤ b) {η : ℝ → ℝ} (hη : IsCurvedPhase η c_eta M)
    {r : Fin (K ^ a)} {s : Fin (K ^ b)} (hsep : KAdicSeparated K a b r s)
    {q₁ q₂ : Fin (K ^ (2 * b))} (hq₁ : q₁ ∈ kAdicSub K a (2 * b) (by omega) r)
    (hq₂ : q₂ ∈ kAdicSub K a (2 * b) (by omega) r)
    (hfar : orthBandWidth c_eta M K < Int.natAbs ((q₂.val : ℤ) - (q₁.val : ℤ))) :
    let δ := ((K : ℝ) ^ (2 * b))⁻¹
    let SJ := curveNbhd η δ (kAdicInterval K b s)
    let SJ4 := (SJ + (-SJ)) + (SJ + (-SJ))
    Disjoint (curveNbhd η δ (kAdicInterval K (2 * b) q₁) + SJ4)
      (curveNbhd η δ (kAdicInterval K (2 * b) q₂)) := by
  intro δ SJ SJ4
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hKb : (0 : ℝ) < (K : ℝ) ^ b := pow_pos hKpos b
  have hK2b : (0 : ℝ) < (K : ℝ) ^ (2 * b) := pow_pos hKpos (2 * b)
  have hδ_pos : 0 < δ := inv_pos.mpr hK2b
  have hM0 : 0 ≤ M := le_trans hc.le ((hη.2.2 0).1.trans (hη.2.2 0).2)
  let tJ : ℝ := kAdicMid K b s
  have htJ_mem : tJ ∈ kAdicInterval K b s := kAdicMid_mem hK b s
  have hSJ_tan : ∀ ξ ∈ SJ, |(ξ 1 - η tJ) - deriv η tJ * (ξ 0 - tJ)| ≤ (M / 2 + 1) * δ := by
    intro ξ hξ
    rw [mem_curveNbhd_iff] at hξ
    have hdt : |ξ 0 - tJ| ≤ ((K : ℝ) ^ b)⁻¹ := abs_sub_kAdicMid_le hK hξ.1
    have htay := hη.abs_taylor_sub_le hc.le tJ (ξ 0)
    have hsq : (ξ 0 - tJ) ^ 2 ≤ δ := by
      have : |ξ 0 - tJ| ^ 2 ≤ (((K : ℝ) ^ b)⁻¹) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hdt 2
      rw [sq_abs] at this
      refine this.trans_eq ?_
      simp only [δ, inv_pow, ← pow_mul, mul_comm b 2]
    have h1 : |η (ξ 0) - η tJ - deriv η tJ * (ξ 0 - tJ)| ≤ (M / 2) * δ :=
      htay.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
    have hsplit : (ξ 1 - η tJ) - deriv η tJ * (ξ 0 - tJ) =
        (ξ 1 - η (ξ 0)) + (η (ξ 0) - η tJ - deriv η tJ * (ξ 0 - tJ)) := by ring
    rw [hsplit]
    calc |(ξ 1 - η (ξ 0)) + (η (ξ 0) - η tJ - deriv η tJ * (ξ 0 - tJ))|
        ≤ |ξ 1 - η (ξ 0)| + |η (ξ 0) - η tJ - deriv η tJ * (ξ 0 - tJ)| := abs_add_le _ _
      _ ≤ δ + (M / 2) * δ := add_le_add hξ.2 h1
      _ = (M / 2 + 1) * δ := by ring
  have hSJ2_tan : ∀ w ∈ SJ + (-SJ), |w 1 - deriv η tJ * w 0| ≤ (M + 2) * δ := by
    rintro w ⟨x, hx, y, hy, rfl⟩
    have hy' : -y ∈ SJ := by simpa [Set.mem_neg] using hy
    have hdecomp : (x + y) 1 - deriv η tJ * (x + y) 0 =
        ((x 1 - η tJ) - deriv η tJ * (x 0 - tJ)) -
          (((-y) 1 - η tJ) - deriv η tJ * ((-y) 0 - tJ)) := by
      simp only [PiLp.add_apply, PiLp.neg_apply]; ring
    rw [hdecomp]
    calc |((x 1 - η tJ) - deriv η tJ * (x 0 - tJ)) -
            (((-y) 1 - η tJ) - deriv η tJ * ((-y) 0 - tJ))|
        ≤ |(x 1 - η tJ) - deriv η tJ * (x 0 - tJ)| +
            |((-y) 1 - η tJ) - deriv η tJ * ((-y) 0 - tJ)| := abs_sub _ _
      _ ≤ (M / 2 + 1) * δ + (M / 2 + 1) * δ := add_le_add (hSJ_tan x hx) (hSJ_tan (-y) hy')
      _ = (M + 2) * δ := by ring
  have hSJ4_tan : ∀ ζ ∈ SJ4, |ζ 1 - deriv η tJ * ζ 0| ≤ (2 * M + 4) * δ := by
    rintro ζ ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    have hdecomp : (w₁ + w₂) 1 - deriv η tJ * (w₁ + w₂) 0 =
        (w₁ 1 - deriv η tJ * w₁ 0) + (w₂ 1 - deriv η tJ * w₂ 0) := by
      simp only [PiLp.add_apply]; ring
    rw [hdecomp]
    calc |(w₁ 1 - deriv η tJ * w₁ 0) + (w₂ 1 - deriv η tJ * w₂ 0)|
        ≤ |w₁ 1 - deriv η tJ * w₁ 0| + |w₂ 1 - deriv η tJ * w₂ 0| := abs_add_le _ _
      _ ≤ (M + 2) * δ + (M + 2) * δ := add_le_add (hSJ2_tan w₁ hw₁) (hSJ2_tan w₂ hw₂)
      _ = (2 * M + 4) * δ := by ring
  rw [Set.disjoint_left]
  rintro ξ₂ ⟨ξ₁, hξ₁, ζ, hζ, hsum⟩ hξ₂
  rw [mem_curveNbhd_iff] at hξ₁ hξ₂
  have hζ_eq0 : ζ 0 = ξ₂ 0 - ξ₁ 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hsum
    simp only [PiLp.add_apply] at this; linarith
  have hζ_eq1 : ζ 1 = ξ₂ 1 - ξ₁ 1 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hsum
    simp only [PiLp.add_apply] at this; linarith
  have hdiff_η : |(η (ξ₂ 0) - η (ξ₁ 0)) - deriv η tJ * (ξ₂ 0 - ξ₁ 0)| ≤ (2 * M + 6) * δ := by
    have hsplit : (η (ξ₂ 0) - η (ξ₁ 0)) - deriv η tJ * (ξ₂ 0 - ξ₁ 0) =
        (ζ 1 - deriv η tJ * ζ 0) - (ξ₂ 1 - η (ξ₂ 0)) + (ξ₁ 1 - η (ξ₁ 0)) := by
      rw [hζ_eq0, hζ_eq1]; ring
    rw [hsplit]
    calc |(ζ 1 - deriv η tJ * ζ 0) - (ξ₂ 1 - η (ξ₂ 0)) + (ξ₁ 1 - η (ξ₁ 0))|
        ≤ |(ζ 1 - deriv η tJ * ζ 0) - (ξ₂ 1 - η (ξ₂ 0))| + |ξ₁ 1 - η (ξ₁ 0)| := abs_add_le _ _
      _ ≤ |ζ 1 - deriv η tJ * ζ 0| + |ξ₂ 1 - η (ξ₂ 0)| + |ξ₁ 1 - η (ξ₁ 0)| :=
          add_le_add (abs_sub _ _) le_rfl
      _ ≤ (2 * M + 4) * δ + δ + δ :=
          add_le_add (add_le_add (hSJ4_tan ζ hζ) hξ₂.2) hξ₁.2
      _ = (2 * M + 6) * δ := by ring
  have hslope_bd : (2 * c_eta / (K : ℝ)) * |ξ₂ 0 - ξ₁ 0| ≤ (2 * M + 6) * δ := by
    have h1I : ξ₁ 0 ∈ kAdicInterval K a r :=
      kAdicInterval_subset_of_mem_kAdicSub hK (by omega) hq₁ hξ₁.1
    have h2I : ξ₂ 0 ∈ kAdicInterval K a r :=
      kAdicInterval_subset_of_mem_kAdicSub hK (by omega) hq₂ hξ₂.1
    rcases lt_trichotomy (ξ₁ 0) (ξ₂ 0) with hlt | heq | hgt
    · obtain ⟨u, hu, hdu⟩ := exists_hasDerivAt_eq_slope η (deriv η) hlt
        hη.1.continuous.continuousOn (fun x _ ↦ (hη.1 x).hasDerivAt)
      have huI : u ∈ kAdicInterval K a r := ⟨h1I.1.trans hu.1.le, hu.2.le.trans h2I.2⟩
      have hsep_u : 2 / (K : ℝ) ≤ |u - tJ| := hsep u huI tJ htJ_mem
      have hder_u : c_eta * |u - tJ| ≤ |deriv η u - deriv η tJ| :=
        (hη.abs_deriv_sub_bounds hc.le tJ u).1
      have hη_eq : η (ξ₂ 0) - η (ξ₁ 0) = deriv η u * (ξ₂ 0 - ξ₁ 0) := by
        have hne : ξ₂ 0 - ξ₁ 0 ≠ 0 := sub_ne_zero.mpr hlt.ne'
        rw [hdu, div_mul_cancel₀ _ hne]
      have hfac : |(η (ξ₂ 0) - η (ξ₁ 0)) - deriv η tJ * (ξ₂ 0 - ξ₁ 0)| =
          |deriv η u - deriv η tJ| * |ξ₂ 0 - ξ₁ 0| := by
        rw [hη_eq, ← sub_mul, abs_mul]
      calc (2 * c_eta / (K : ℝ)) * |ξ₂ 0 - ξ₁ 0|
          = (c_eta * (2 / (K : ℝ))) * |ξ₂ 0 - ξ₁ 0| := by ring
        _ ≤ (c_eta * |u - tJ|) * |ξ₂ 0 - ξ₁ 0| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsep_u hc.le) (abs_nonneg _)
        _ ≤ |deriv η u - deriv η tJ| * |ξ₂ 0 - ξ₁ 0| :=
            mul_le_mul_of_nonneg_right hder_u (abs_nonneg _)
        _ ≤ (2 * M + 6) * δ := hfac ▸ hdiff_η
    · rw [heq, sub_self, abs_zero, mul_zero]; positivity
    · obtain ⟨u, hu, hdu⟩ := exists_hasDerivAt_eq_slope η (deriv η) hgt
        hη.1.continuous.continuousOn (fun x _ ↦ (hη.1 x).hasDerivAt)
      have huI : u ∈ kAdicInterval K a r := ⟨h2I.1.trans hu.1.le, hu.2.le.trans h1I.2⟩
      have hsep_u : 2 / (K : ℝ) ≤ |u - tJ| := hsep u huI tJ htJ_mem
      have hder_u : c_eta * |u - tJ| ≤ |deriv η u - deriv η tJ| :=
        (hη.abs_deriv_sub_bounds hc.le tJ u).1
      have hη_eq : η (ξ₂ 0) - η (ξ₁ 0) = deriv η u * (ξ₂ 0 - ξ₁ 0) := by
        have hne : ξ₁ 0 - ξ₂ 0 ≠ 0 := sub_ne_zero.mpr hgt.ne'
        have := div_mul_cancel₀ (η (ξ₁ 0) - η (ξ₂ 0)) hne
        rw [← hdu] at this
        linarith
      have hfac : |(η (ξ₂ 0) - η (ξ₁ 0)) - deriv η tJ * (ξ₂ 0 - ξ₁ 0)| =
          |deriv η u - deriv η tJ| * |ξ₂ 0 - ξ₁ 0| := by
        rw [hη_eq, ← sub_mul, abs_mul]
      calc (2 * c_eta / (K : ℝ)) * |ξ₂ 0 - ξ₁ 0|
          = (c_eta * (2 / (K : ℝ))) * |ξ₂ 0 - ξ₁ 0| := by ring
        _ ≤ (c_eta * |u - tJ|) * |ξ₂ 0 - ξ₁ 0| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsep_u hc.le) (abs_nonneg _)
        _ ≤ |deriv η u - deriv η tJ| * |ξ₂ 0 - ξ₁ 0| :=
            mul_le_mul_of_nonneg_right hder_u (abs_nonneg _)
        _ ≤ (2 * M + 6) * δ := hfac ▸ hdiff_η
  have hdist_q :
      2 * ((Int.natAbs ((q₂.val : ℤ) - (q₁.val : ℤ)) : ℝ) - 1) * δ ≤ |ξ₂ 0 - ξ₁ 0| := by
    have h1 := mem_kAdicInterval_iff.mp hξ₁.1
    have h2 := mem_kAdicInterval_iff.mp hξ₂.1
    rcases le_total q₁.val q₂.val with hle | hle
    · have hnat : (Int.natAbs ((q₂.val : ℤ) - (q₁.val : ℤ)) : ℝ) = (q₂ : ℝ) - (q₁ : ℝ) := by
        have hsub : (0 : ℤ) ≤ (q₂.val : ℤ) - (q₁.val : ℤ) := by omega
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hsub]; push_cast; ring
      rw [hnat]
      have hstep : 2 * ((q₂ : ℝ) - (q₁ : ℝ) - 1) * δ ≤ ξ₂ 0 - ξ₁ 0 := by
        have heq : 2 * ((q₂ : ℝ) - (q₁ : ℝ) - 1) * δ =
            (-1 + 2 * (q₂ : ℝ) / (K : ℝ) ^ (2 * b)) -
              (-1 + 2 * ((q₁ : ℝ) + 1) / (K : ℝ) ^ (2 * b)) := by
          simp only [δ]; field_simp [hK2b.ne']; ring
        linarith
      exact hstep.trans (le_abs_self _)
    · have hnat : (Int.natAbs ((q₂.val : ℤ) - (q₁.val : ℤ)) : ℝ) = (q₁ : ℝ) - (q₂ : ℝ) := by
        have hsub : (0 : ℤ) ≤ (q₁.val : ℤ) - (q₂.val : ℤ) := by omega
        rw [← Int.natAbs_neg, neg_sub, ← Int.cast_natCast, Int.natAbs_of_nonneg hsub]
        push_cast; ring
      rw [hnat, abs_sub_comm]
      have hstep : 2 * ((q₁ : ℝ) - (q₂ : ℝ) - 1) * δ ≤ ξ₁ 0 - ξ₂ 0 := by
        have heq : 2 * ((q₁ : ℝ) - (q₂ : ℝ) - 1) * δ =
            (-1 + 2 * (q₁ : ℝ) / (K : ℝ) ^ (2 * b)) -
              (-1 + 2 * ((q₂ : ℝ) + 1) / (K : ℝ) ^ (2 * b)) := by
          simp only [δ]; field_simp [hK2b.ne']; ring
        linarith
      exact hstep.trans (le_abs_self _)
  have hcomb : (2 * c_eta / (K : ℝ)) *
      (2 * ((Int.natAbs ((q₂.val : ℤ) - (q₁.val : ℤ)) : ℝ) - 1) * δ) ≤ (2 * M + 6) * δ :=
    (mul_le_mul_of_nonneg_left hdist_q (by positivity)).trans hslope_bd
  have hcancel : (2 * c_eta / (K : ℝ)) *
      (2 * ((Int.natAbs ((q₂.val : ℤ) - (q₁.val : ℤ)) : ℝ) - 1)) ≤ 2 * M + 6 := by
    have : ((2 * c_eta / (K : ℝ)) *
        (2 * ((Int.natAbs ((q₂.val : ℤ) - (q₁.val : ℤ)) : ℝ) - 1))) * δ ≤ (2 * M + 6) * δ := by
      linarith
    exact le_of_mul_le_mul_right this hδ_pos
  have hbd_real : (Int.natAbs ((q₂.val : ℤ) - (q₁.val : ℤ)) : ℝ) ≤
      1 + (M + 3) * (K : ℝ) / (2 * c_eta) := by
    have h4c : 0 < 4 * c_eta / (K : ℝ) := by positivity
    have hmul : (4 * c_eta / (K : ℝ)) * ((Int.natAbs ((q₂.val : ℤ) - (q₁.val : ℤ)) : ℝ) - 1) ≤
        2 * M + 6 := by
      calc (4 * c_eta / (K : ℝ)) * ((Int.natAbs ((q₂.val : ℤ) - (q₁.val : ℤ)) : ℝ) - 1)
          = (2 * c_eta / (K : ℝ)) *
              (2 * ((Int.natAbs ((q₂.val : ℤ) - (q₁.val : ℤ)) : ℝ) - 1)) := by ring
        _ ≤ 2 * M + 6 := hcancel
    have hdiv := (le_div_iff₀' h4c).mpr hmul
    have hrhs : (2 * M + 6) / (4 * c_eta / (K : ℝ)) = (M + 3) * (K : ℝ) / (2 * c_eta) := by
      field_simp [hc.ne', hKpos.ne']; ring
    linarith
  have hle_ceil : Int.natAbs ((q₂.val : ℤ) - (q₁.val : ℤ)) ≤ orthBandWidth c_eta M K := by
    rw [orthBandWidth]
    exact_mod_cast hbd_real.trans (Nat.le_ceil _)
  omega

/-- Cardinality of a radius-$B$ discrete band inside any finset of `Fin N`. -/
lemma card_band_filter_le {N : ℕ} (Q : Finset (Fin N)) (B : ℕ) (q₀ : Fin N) :
    (Q.filter fun q ↦ Int.natAbs ((q.val : ℤ) - (q₀.val : ℤ)) ≤ B).card ≤ 2 * B + 1 := by
  let emb : Fin N → ℕ := fun q ↦ Int.toNat ((q.val : ℤ) - (q₀.val : ℤ) + (B : ℤ))
  have hinj :
      Set.InjOn emb ↑(Q.filter fun q ↦ Int.natAbs ((q.val : ℤ) - (q₀.val : ℤ)) ≤ B) := by
    intro q₁ hq₁ q₂ hq₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂
    have h1 : 0 ≤ (q₁.val : ℤ) - (q₀.val : ℤ) + (B : ℤ) := by omega
    have h2 : 0 ≤ (q₂.val : ℤ) - (q₀.val : ℤ) + (B : ℤ) := by omega
    have hz : ((emb q₁ : ℕ) : ℤ) = ((emb q₂ : ℕ) : ℤ) := by exact_mod_cast heq
    simp only [emb, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] at hz
    exact Fin.ext (by omega)
  have hsub : (Q.filter fun q ↦ Int.natAbs ((q.val : ℤ) - (q₀.val : ℤ)) ≤ B).image emb ⊆
      Finset.range (2 * B + 1) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
    simp only [Finset.mem_filter] at hq
    simp only [Finset.mem_range, emb]
    omega
  calc (Q.filter fun q ↦ Int.natAbs ((q.val : ℤ) - (q₀.val : ℤ)) ≤ B).card
      = ((Q.filter fun q ↦ Int.natAbs ((q.val : ℤ) - (q₀.val : ℤ)) ≤ B).image emb).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (2 * B + 1)).card := Finset.card_le_card hsub
    _ = 2 * B + 1 := Finset.card_range _

private theorem lintegral_orth_step {c_eta M : ℝ} (hc : 0 < c_eta) {K a b n : ℕ}
    (hK : 1 ≤ K) (hab : a ≤ b) (h2bn : 2 * b ≤ n) {η : ℝ → ℝ} (hη : IsCurvedPhase η c_eta M)
    {f : Fin (K ^ n) → EuclideanSpace ℝ (Fin 2) → ℂ} (hf : IsKAdicSupported K η n f)
    (r : Fin (K ^ a)) (s : Fin (K ^ b)) (hsep : KAdicSeparated K a b r s) :
    let Q := kAdicSub K a (2 * b) (by omega) r
    let FI := ∑ j ∈ kAdicSub K a n (by omega) r, f j
    let FJ := ∑ j ∈ kAdicSub K b n (by omega) s, f j
    let Fq := fun q : Fin (K ^ (2 * b)) ↦ ∑ j ∈ kAdicSub K (2 * b) n h2bn q, f j
    ∫⁻ x, ‖FI x‖ₑ ^ (2 : ℝ) * ‖FJ x‖ₑ ^ (4 : ℝ) ∂volume ≤
      ((2 * orthBandWidth c_eta M K + 1 : ℕ) : ℝ≥0∞) *
        ∑ q ∈ Q, ∫⁻ x, ‖Fq q x‖ₑ ^ (2 : ℝ) * ‖FJ x‖ₑ ^ (4 : ℝ) ∂volume := by
  intro Q FI FJ Fq
  let B : ℕ := orthBandWidth c_eta M K
  let δ : ℝ := ((K : ℝ) ^ (2 * b))⁻¹
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hδ_le : ((K : ℝ) ^ (2 * n))⁻¹ ≤ δ := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hpow : (K : ℝ) ^ (2 * b) ≤ (K : ℝ) ^ (2 * n) :=
      pow_le_pow_right₀ hK1 (by omega)
    exact inv_anti₀ (pow_pos hKpos (2 * b)) hpow
  let SJ : Set (EuclideanSpace ℝ (Fin 2)) := curveNbhd η δ (kAdicInterval K b s)
  let Sq : Fin (K ^ (2 * b)) → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun q ↦ curveNbhd η δ (kAdicInterval K (2 * b) q)
  have hSJ_bdd : Bornology.IsBounded SJ :=
    isBounded_curveNbhd hη.1.continuous δ (isBounded_kAdicInterval K b s)
  have hSq_bdd : ∀ q, Bornology.IsBounded (Sq q) := fun q ↦
    isBounded_curveNbhd hη.1.continuous δ (isBounded_kAdicInterval K (2 * b) q)
  have hFJ_pkt : IsCurvePacket SJ FJ :=
    isCurvePacket_finset_sum _ fun j hj ↦ (hf j).mono
      (curveNbhd_mono hδ_le (kAdicInterval_subset_of_mem_kAdicSub hK (by omega) hj))
  have hFq_pkt : ∀ q, IsCurvePacket (Sq q) (Fq q) := fun q ↦
    isCurvePacket_finset_sum _ fun j hj ↦ (hf j).mono
      (curveNbhd_mono hδ_le (kAdicInterval_subset_of_mem_kAdicSub hK h2bn hj))
  have hFI_eq : FI = ∑ q ∈ Q, Fq q := by
    simp only [FI, Fq, Q, ← kAdicSub_biUnion hK (by omega : a ≤ 2 * b) h2bn r]
    exact Finset.sum_biUnion (fun q₁ _ q₂ _ hne ↦ kAdicSub_disjoint hK h2bn
      (Finset.mem_univ q₁) (Finset.mem_univ q₂) hne)
  let SJ2 := SJ + (-SJ)
  let SJ4 := SJ2 + SJ2
  have hSJ2_bdd : Bornology.IsBounded SJ2 := hSJ_bdd.add hSJ_bdd.neg
  have hSJ4_bdd : Bornology.IsBounded SJ4 := hSJ2_bdd.add hSJ2_bdd
  have hFJ2_pkt : IsCurvePacket SJ2 (fun x ↦ FJ x * star (FJ x)) :=
    hFJ_pkt.mul hSJ_bdd hSJ_bdd.neg hFJ_pkt.conj
  have hFJ4_pkt : IsCurvePacket SJ4 (fun x ↦ ((‖FJ x‖ ^ 4 : ℝ) : ℂ)) := by
    have hmul := hFJ2_pkt.mul hSJ2_bdd hSJ2_bdd hFJ2_pkt
    have heq : (fun x ↦ (FJ x * star (FJ x)) * (FJ x * star (FJ x))) =
        fun x ↦ ((‖FJ x‖ ^ 4 : ℝ) : ℂ) := by
      ext x
      have hsq : FJ x * star (FJ x) = ((‖FJ x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      rw [hsq, ← Complex.ofReal_mul]
      congr 1; ring
    rwa [heq] at hmul
  obtain ⟨CJ, hCJ, hFJ_bdd⟩ := hFJ_pkt.bdd_norm hSJ_bdd
  have hint_cross : ∀ q₁ q₂,
      Integrable (fun x ↦ Fq q₁ x * ((‖FJ x‖ ^ 4 : ℝ) : ℂ) * star (Fq q₂ x)) volume := by
    intro q₁ q₂
    obtain ⟨C₁, hC₁, hq₁_bdd⟩ := (hFq_pkt q₁).bdd_norm (hSq_bdd q₁)
    refine ((hFq_pkt q₂).2.1.norm.const_mul (C₁ * CJ ^ 4)).mono
      (((hFq_pkt q₁).1.mul (Complex.continuous_ofReal.comp
        (hFJ_pkt.1.norm.pow 4))).mul (continuous_star.comp (hFq_pkt q₂).1)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hC₁ (pow_nonneg hCJ 4)) (norm_nonneg _)),
      norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4),
      norm_star]
    have h1 : ‖Fq q₁ x‖ * ‖FJ x‖ ^ 4 ≤ C₁ * CJ ^ 4 :=
      mul_le_mul (hq₁_bdd x) (pow_le_pow_left₀ (norm_nonneg _) (hFJ_bdd x) 4)
        (pow_nonneg (norm_nonneg _) 4) hC₁
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have hint_real : ∀ (S : Set (EuclideanSpace ℝ (Fin 2))) (G : EuclideanSpace ℝ (Fin 2) → ℂ),
      Bornology.IsBounded S → IsCurvePacket S G →
      Integrable (fun x ↦ ‖G x‖ ^ 2 * ‖FJ x‖ ^ 4) volume := by
    intro S G hS hG
    obtain ⟨CG, hCG, hG_bdd⟩ := hG.bdd_norm hS
    refine (hG.2.1.norm.const_mul (CG * CJ ^ 4)).mono
      ((hG.1.norm.pow 2).mul (hFJ_pkt.1.norm.pow 4)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hCG (pow_nonneg hCJ 4)) (norm_nonneg _)),
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) 4))]
    have hsq : ‖G x‖ ^ 2 ≤ CG * ‖G x‖ := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hG_bdd x) (norm_nonneg _)
    have h4 : ‖FJ x‖ ^ 4 ≤ CJ ^ 4 := pow_le_pow_left₀ (norm_nonneg _) (hFJ_bdd x) 4
    calc ‖G x‖ ^ 2 * ‖FJ x‖ ^ 4
        ≤ (CG * ‖G x‖) * CJ ^ 4 := mul_le_mul hsq h4 (pow_nonneg (norm_nonneg _) 4)
          (mul_nonneg hCG (norm_nonneg _))
      _ = CG * CJ ^ 4 * ‖G x‖ := by ring
  have hFI_pkt : IsCurvePacket (curveNbhd η δ (kAdicInterval K a r)) FI :=
    isCurvePacket_finset_sum _ fun j hj ↦ (hf j).mono
      (curveNbhd_mono hδ_le (kAdicInterval_subset_of_mem_kAdicSub hK (by omega) hj))
  have hint_FI : Integrable (fun x ↦ ‖FI x‖ ^ 2 * ‖FJ x‖ ^ 4) volume :=
    hint_real _ FI (isBounded_curveNbhd hη.1.continuous δ (isBounded_kAdicInterval K a r)) hFI_pkt
  have hint_Fq : ∀ q, Integrable (fun x ↦ ‖Fq q x‖ ^ 2 * ‖FJ x‖ ^ 4) volume := fun q ↦
    hint_real _ (Fq q) (hSq_bdd q) (hFq_pkt q)
  have horth_zero : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q,
      B < Int.natAbs ((q₂.val : ℤ) - (q₁.val : ℤ)) →
      ∫ x, Fq q₁ x * ((‖FJ x‖ ^ 4 : ℝ) : ℂ) * star (Fq q₂ x) ∂volume = 0 := by
    intro q₁ hq₁ q₂ hq₂ hfar
    have hprod : IsCurvePacket (Sq q₁ + SJ4) (fun x ↦ Fq q₁ x * ((‖FJ x‖ ^ 4 : ℝ) : ℂ)) :=
      (hFq_pkt q₁).mul (hSq_bdd q₁) hSJ4_bdd hFJ4_pkt
    have hdisj := disjoint_band_curveNbhd hc hK hab hη hsep hq₁ hq₂ hfar
    exact hprod.integral_mul_conj_eq_zero ((hSq_bdd q₁).add hSJ4_bdd) (hSq_bdd q₂)
      (hFq_pkt q₂) hdisj
  let Ireal : ℝ := ∫ x, ‖FI x‖ ^ 2 * ‖FJ x‖ ^ 4 ∂volume
  have hIreal_nn : 0 ≤ Ireal := integral_nonneg fun _ ↦ by positivity
  have hIreal_eq : (Ireal : ℂ) =
      ∑ q₁ ∈ Q, ∑ q₂ ∈ Q.filter (fun q₂ ↦ Int.natAbs ((q₂.val : ℤ) - (q₁.val : ℤ)) ≤ B),
        ∫ x, Fq q₁ x * ((‖FJ x‖ ^ 4 : ℝ) : ℂ) * star (Fq q₂ x) ∂volume := by
    rw [show (Ireal : ℂ) = ∫ x, ((‖FI x‖ ^ 2 * ‖FJ x‖ ^ 4 : ℝ) : ℂ) ∂volume from
      integral_ofReal.symm]
    have hpt : (fun x ↦ ((‖FI x‖ ^ 2 * ‖FJ x‖ ^ 4 : ℝ) : ℂ)) =
        fun x ↦ ∑ q₁ ∈ Q, ∑ q₂ ∈ Q, Fq q₁ x * ((‖FJ x‖ ^ 4 : ℝ) : ℂ) * star (Fq q₂ x) := by
      ext x
      have hsq : ((‖FI x‖ ^ 2 : ℝ) : ℂ) = FI x * star (FI x) := by
        rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      rw [Complex.ofReal_mul, hsq, hFI_eq, Finset.sum_apply, star_sum,
        Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q₂ _ ↦ by ring
    rw [hpt, integral_finsetSum Q fun q₁ _ ↦ integrable_finsetSum Q fun q₂ _ ↦ hint_cross q₁ q₂]
    refine Finset.sum_congr rfl fun q₁ hq₁ ↦ ?_
    rw [integral_finsetSum Q fun q₂ _ ↦ hint_cross q₁ q₂]
    rw [← Finset.sum_filter_add_sum_filter_not Q
      (fun q₂ ↦ Int.natAbs ((q₂.val : ℤ) - (q₁.val : ℤ)) ≤ B)]
    have hrem : ∑ q₂ ∈ Q.filter (fun q₂ ↦ ¬ Int.natAbs ((q₂.val : ℤ) - (q₁.val : ℤ)) ≤ B),
        ∫ x, Fq q₁ x * ((‖FJ x‖ ^ 4 : ℝ) : ℂ) * star (Fq q₂ x) ∂volume = 0 :=
      Finset.sum_eq_zero fun q₂ hq₂ ↦ by
        simp only [Finset.mem_filter, not_le] at hq₂
        exact horth_zero q₁ hq₁ q₂ hq₂.1 hq₂.2
    rw [hrem, add_zero]
  have hreal_bound : Ireal ≤ ((2 * B + 1 : ℕ) : ℝ) *
      ∑ q ∈ Q, ∫ x, ‖Fq q x‖ ^ 2 * ‖FJ x‖ ^ 4 ∂volume := by
    let diag : Fin (K ^ (2 * b)) → ℝ := fun q ↦ ∫ x, ‖Fq q x‖ ^ 2 * ‖FJ x‖ ^ 4 ∂volume
    have hdiag_nn : ∀ q, 0 ≤ diag q := fun q ↦ integral_nonneg fun _ ↦ by positivity
    have hnorm_cross : ∀ q₁ q₂,
        ‖∫ x, Fq q₁ x * ((‖FJ x‖ ^ 4 : ℝ) : ℂ) * star (Fq q₂ x) ∂volume‖ ≤
          (1 / 2 : ℝ) * (diag q₁ + diag q₂) := fun q₁ q₂ ↦ by
      have h1 : ‖∫ x, Fq q₁ x * ((‖FJ x‖ ^ 4 : ℝ) : ℂ) * star (Fq q₂ x) ∂volume‖ ≤
          ∫ x, ‖Fq q₁ x * ((‖FJ x‖ ^ 4 : ℝ) : ℂ) * star (Fq q₂ x)‖ ∂volume :=
        norm_integral_le_integral_norm _
      have h2 : ∫ x, ‖Fq q₁ x * ((‖FJ x‖ ^ 4 : ℝ) : ℂ) * star (Fq q₂ x)‖ ∂volume ≤
          ∫ x, (1 / 2 : ℝ) * (‖Fq q₁ x‖ ^ 2 * ‖FJ x‖ ^ 4 + ‖Fq q₂ x‖ ^ 2 * ‖FJ x‖ ^ 4) ∂volume := by
        refine integral_mono (hint_cross q₁ q₂).norm (((hint_Fq q₁).add (hint_Fq q₂)).const_mul _)
          fun x ↦ ?_
        rw [norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4), norm_star]
        have hamgm : ‖Fq q₁ x‖ * ‖Fq q₂ x‖ ≤ (1 / 2 : ℝ) * (‖Fq q₁ x‖ ^ 2 + ‖Fq q₂ x‖ ^ 2) := by
          nlinarith [sq_nonneg (‖Fq q₁ x‖ - ‖Fq q₂ x‖)]
        nlinarith [pow_nonneg (norm_nonneg (FJ x)) 4]
      rw [integral_const_mul, integral_add (hint_Fq q₁) (hint_Fq q₂)] at h2
      exact h1.trans h2
    have hIreal_norm : Ireal = ‖(Ireal : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hIreal_nn]
    rw [hIreal_norm, hIreal_eq]
    have htri :
        ‖∑ q₁ ∈ Q, ∑ q₂ ∈ Q.filter (fun q₂ ↦ Int.natAbs ((q₂.val : ℤ) - (q₁.val : ℤ)) ≤ B),
          ∫ x, Fq q₁ x * ((‖FJ x‖ ^ 4 : ℝ) : ℂ) * star (Fq q₂ x) ∂volume‖ ≤
        ∑ q₁ ∈ Q, ∑ q₂ ∈ Q.filter (fun q₂ ↦ Int.natAbs ((q₂.val : ℤ) - (q₁.val : ℤ)) ≤ B),
          (1 / 2 : ℝ) * (diag q₁ + diag q₂) :=
      (norm_sum_le _ _).trans <| Finset.sum_le_sum fun q₁ _ ↦
        (norm_sum_le _ _).trans <| Finset.sum_le_sum fun q₂ _ ↦ hnorm_cross q₁ q₂
    have hsum1 :
        ∑ q₁ ∈ Q, ∑ _q₂ ∈ Q.filter (fun q₂ ↦ Int.natAbs ((q₂.val : ℤ) - (q₁.val : ℤ)) ≤ B),
          diag q₁ ≤ ((2 * B + 1 : ℕ) : ℝ) * ∑ q ∈ Q, diag q := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q₁ _ ↦ ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_band_filter_le Q B q₁) (hdiag_nn q₁)
    have hsum2 :
        ∑ q₁ ∈ Q, ∑ q₂ ∈ Q.filter (fun q₂ ↦ Int.natAbs ((q₂.val : ℤ) - (q₁.val : ℤ)) ≤ B),
          diag q₂ ≤ ((2 * B + 1 : ℕ) : ℝ) * ∑ q ∈ Q, diag q := by
      have hswap :
          ∑ q₁ ∈ Q, ∑ q₂ ∈ Q.filter (fun q₂ ↦ Int.natAbs ((q₂.val : ℤ) - (q₁.val : ℤ)) ≤ B),
            diag q₂ =
          ∑ q₂ ∈ Q, ∑ _q₁ ∈ Q.filter (fun q₁ ↦ Int.natAbs ((q₁.val : ℤ) - (q₂.val : ℤ)) ≤ B),
            diag q₂ := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q₂ _ ↦ Finset.sum_congr rfl fun q₁ _ ↦ ?_
        rw [← Int.natAbs_neg ((q₁.val : ℤ) - (q₂.val : ℤ)), neg_sub]
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_le_sum fun q₂ _ ↦ ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_band_filter_le Q B q₂) (hdiag_nn q₂)
    have hsplit :
        ∑ q₁ ∈ Q, ∑ q₂ ∈ Q.filter (fun q₂ ↦ Int.natAbs ((q₂.val : ℤ) - (q₁.val : ℤ)) ≤ B),
          (1 / 2 : ℝ) * (diag q₁ + diag q₂) =
        (1 / 2 : ℝ) *
          (∑ q₁ ∈ Q, ∑ _q₂ ∈ Q.filter (fun q₂ ↦ Int.natAbs ((q₂.val : ℤ) - (q₁.val : ℤ)) ≤ B),
            diag q₁ +
          ∑ q₁ ∈ Q, ∑ q₂ ∈ Q.filter (fun q₂ ↦ Int.natAbs ((q₂.val : ℤ) - (q₁.val : ℤ)) ≤ B),
            diag q₂) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_add_distrib]
    linarith
  have hconv : ∀ (G : EuclideanSpace ℝ (Fin 2) → ℂ),
      Integrable (fun x ↦ ‖G x‖ ^ 2 * ‖FJ x‖ ^ 4) volume →
      ∫⁻ x, ‖G x‖ₑ ^ (2 : ℝ) * ‖FJ x‖ₑ ^ (4 : ℝ) ∂volume =
        ENNReal.ofReal (∫ x, ‖G x‖ ^ 2 * ‖FJ x‖ ^ 4 ∂volume) := fun G hG ↦ by
    rw [ofReal_integral_eq_lintegral_ofReal hG (Eventually.of_forall fun _ ↦ by positivity)]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm,
      ENNReal.rpow_two, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  rw [hconv FI hint_FI]
  have hrhs_eq : ∑ q ∈ Q, ∫⁻ x, ‖Fq q x‖ₑ ^ (2 : ℝ) * ‖FJ x‖ₑ ^ (4 : ℝ) ∂volume =
      ENNReal.ofReal (∑ q ∈ Q, ∫ x, ‖Fq q x‖ ^ 2 * ‖FJ x‖ ^ 4 ∂volume) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun q _ ↦ integral_nonneg fun _ ↦ by positivity]
    exact Finset.sum_congr rfl fun q _ ↦ hconv (Fq q) (hint_Fq q)
  rw [hrhs_eq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hreal_bound

/-- Efficient-congruencing recurrence step:
$B(a, b; n) \le (2 B_{\mathrm{band}} + 1)^{1/6} \, B(b, 2b; n)^{1/2} \, D(n - b)^{1/2}$. -/
theorem curveBil6_step {c_eta M : ℝ} (hc : 0 < c_eta) {K a b n : ℕ}
    (hK : 1 ≤ K) (hab : a ≤ b) (h2bn : 2 * b ≤ n) :
    curveBil6 c_eta M K a b n (by omega) (by omega) ≤
      ((2 * orthBandWidth c_eta M K + 1 : ℕ) : ℝ≥0∞) ^ (1 / (6 : ℝ)) *
        curveBil6 c_eta M K b (2 * b) n (by omega) h2bn ^ (1 / (2 : ℝ)) *
        curveDec6 c_eta M K (n - b) ^ (1 / (2 : ℝ)) := by
  rw [curveBil6_le_iff]
  intro η hη f hf r s hsep
  let Q := kAdicSub K a (2 * b) (by omega) r
  let FI := ∑ j ∈ kAdicSub K a n (by omega) r, f j
  let FJ := ∑ j ∈ kAdicSub K b n (by omega) s, f j
  let Fq : Fin (K ^ (2 * b)) → EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun q ↦ ∑ j ∈ kAdicSub K (2 * b) n h2bn q, f j
  let NI := finsetLpMixedNorm (kAdicSub K a n (by omega) r) 2 6 f volume
  let NJ := finsetLpMixedNorm (kAdicSub K b n (by omega) s) 2 6 f volume
  let Nq : Fin (K ^ (2 * b)) → ℝ≥0∞ :=
    fun q ↦ finsetLpMixedNorm (kAdicSub K (2 * b) n h2bn q) 2 6 f volume
  let Bnext := curveBil6 c_eta M K b (2 * b) n (by omega) h2bn
  let Db := curveDec6 c_eta M K (n - b)
  let Corth : ℝ≥0∞ := ((2 * orthBandWidth c_eta M K + 1 : ℕ) : ℝ≥0∞)
  have hFJ_m : AEStronglyMeasurable FJ volume :=
    Finset.aestronglyMeasurable_sum _ fun j _ ↦ (hf j).1.aestronglyMeasurable
  have horth := lintegral_orth_step hc hK hab h2bn hη hf r s hsep
  have hterm : ∀ q ∈ Q,
      ∫⁻ x, ‖Fq q x‖ₑ ^ (2 : ℝ) * ‖FJ x‖ₑ ^ (4 : ℝ) ∂volume ≤
        Bnext ^ (3 : ℝ) * Db ^ (3 : ℝ) * NJ ^ (4 : ℝ) * Nq q ^ (2 : ℝ) := by
    intro q hq
    have hFq_m : AEStronglyMeasurable (Fq q) volume :=
      Finset.aestronglyMeasurable_sum _ fun j _ ↦ (hf j).1.aestronglyMeasurable
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
      ((hFJ_m.eNorm.mul (hFq_m.eNorm.pow_const (2 : ℝ)))) (hFJ_m.eNorm.pow_const (3 : ℝ))
    have hlhs_cs : ∫⁻ x, ‖Fq q x‖ₑ ^ (2 : ℝ) * ‖FJ x‖ₑ ^ (4 : ℝ) ∂volume =
        ∫⁻ x, (‖FJ x‖ₑ * ‖Fq q x‖ₑ ^ (2 : ℝ)) * ‖FJ x‖ₑ ^ (3 : ℝ) ∂volume := by
      refine lintegral_congr fun x ↦ ?_
      have hpow4 : ‖FJ x‖ₑ * ‖FJ x‖ₑ ^ (3 : ℝ) = ‖FJ x‖ₑ ^ (4 : ℝ) := by
        calc ‖FJ x‖ₑ * ‖FJ x‖ₑ ^ (3 : ℝ)
            = ‖FJ x‖ₑ ^ (1 : ℝ) * ‖FJ x‖ₑ ^ (3 : ℝ) := by rw [ENNReal.rpow_one]
          _ = ‖FJ x‖ₑ ^ ((1 : ℝ) + 3) :=
              (ENNReal.rpow_add_of_nonneg 1 3 zero_le_one (by norm_num)).symm
          _ = ‖FJ x‖ₑ ^ (4 : ℝ) := by norm_num
      calc ‖Fq q x‖ₑ ^ (2 : ℝ) * ‖FJ x‖ₑ ^ (4 : ℝ)
          = ‖Fq q x‖ₑ ^ (2 : ℝ) * (‖FJ x‖ₑ * ‖FJ x‖ₑ ^ (3 : ℝ)) := by rw [hpow4]
        _ = (‖FJ x‖ₑ * ‖Fq q x‖ₑ ^ (2 : ℝ)) * ‖FJ x‖ₑ ^ (3 : ℝ) := by ring
    have hsq1 : (∫⁻ x, (‖FJ x‖ₑ * ‖Fq q x‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) =
        ((∫⁻ x, ‖FJ x‖ₑ ^ (2 : ℝ) * ‖Fq q x‖ₑ ^ (4 : ℝ) ∂volume) ^ (1 / (6 : ℝ))) ^ (3 : ℝ) := by
      rw [← ENNReal.rpow_mul, show (1 / (6 : ℝ)) * 3 = 1 / 2 by norm_num]
      congr 1
      refine lintegral_congr fun x ↦ ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul]; norm_num
    have hsq2 : (∫⁻ x, (‖FJ x‖ₑ ^ (3 : ℝ)) ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) =
        (eLpNorm FJ 6 volume) ^ (3 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hFJ_m,
        show (6 : ℝ≥0∞).toReal = 6 by simp, ← ENNReal.rpow_mul,
        show (1 / (6 : ℝ)) * 3 = 1 / 2 by norm_num]
      congr 1
      refine lintegral_congr fun x ↦ ?_
      rw [← ENNReal.rpow_mul]; norm_num
    have hsep_sq : KAdicSeparated K b (2 * b) s q :=
      hsep.symm.sub_right hK (by omega : a ≤ 2 * b) hq
    have hB := hasCurveBil6_curveBil6 c_eta M K b (2 * b) n (by omega) h2bn η hη f hf s q hsep_sq
    have hB3 : ((∫⁻ x, ‖FJ x‖ₑ ^ (2 : ℝ) * ‖Fq q x‖ₑ ^ (4 : ℝ) ∂volume) ^ (1 / (6 : ℝ))) ^ (3 : ℝ) ≤
        Bnext ^ (3 : ℝ) * NJ * Nq q ^ (2 : ℝ) := by
      calc ((∫⁻ x, ‖FJ x‖ₑ ^ (2 : ℝ) * ‖Fq q x‖ₑ ^ (4 : ℝ) ∂volume) ^ (1 / (6 : ℝ))) ^ (3 : ℝ)
          ≤ (Bnext * NJ ^ (1 / (3 : ℝ)) * Nq q ^ (2 / (3 : ℝ))) ^ (3 : ℝ) :=
            ENNReal.rpow_le_rpow hB (by positivity)
        _ = Bnext ^ (3 : ℝ) * NJ * Nq q ^ (2 : ℝ) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
              ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
              ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
            norm_num
    have hD3 : (eLpNorm FJ 6 volume) ^ (3 : ℝ) ≤ Db ^ (3 : ℝ) * NJ ^ (3 : ℝ) := by
      calc (eLpNorm FJ 6 volume) ^ (3 : ℝ)
          ≤ (Db * NJ) ^ (3 : ℝ) :=
            ENNReal.rpow_le_rpow
              (eLpNorm_kAdicSub_le_curveDec6 hK (by omega) hη hf s) (by positivity)
        _ = Db ^ (3 : ℝ) * NJ ^ (3 : ℝ) := ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    rw [hlhs_cs]
    calc ∫⁻ x, (‖FJ x‖ₑ * ‖Fq q x‖ₑ ^ (2 : ℝ)) * ‖FJ x‖ₑ ^ (3 : ℝ) ∂volume
        ≤ (∫⁻ x, (‖FJ x‖ₑ * ‖Fq q x‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) *
            (∫⁻ x, (‖FJ x‖ₑ ^ (3 : ℝ)) ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) := hcs
      _ = ((∫⁻ x, ‖FJ x‖ₑ ^ (2 : ℝ) * ‖Fq q x‖ₑ ^ (4 : ℝ) ∂volume) ^ (1 / (6 : ℝ))) ^ (3 : ℝ) *
            (eLpNorm FJ 6 volume) ^ (3 : ℝ) := by rw [hsq1, hsq2]
      _ ≤ (Bnext ^ (3 : ℝ) * NJ * Nq q ^ (2 : ℝ)) * (Db ^ (3 : ℝ) * NJ ^ (3 : ℝ)) :=
            mul_le_mul' hB3 hD3
      _ = Bnext ^ (3 : ℝ) * Db ^ (3 : ℝ) * NJ ^ (4 : ℝ) * Nq q ^ (2 : ℝ) := by
            have hNJ4 : NJ * NJ ^ (3 : ℝ) = NJ ^ (4 : ℝ) := by
              calc NJ * NJ ^ (3 : ℝ)
                  = NJ ^ (1 : ℝ) * NJ ^ (3 : ℝ) := by rw [ENNReal.rpow_one]
                _ = NJ ^ ((1 : ℝ) + 3) :=
                    (ENNReal.rpow_add_of_nonneg 1 3 zero_le_one (by norm_num)).symm
                _ = NJ ^ (4 : ℝ) := by norm_num
            calc (Bnext ^ (3 : ℝ) * NJ * Nq q ^ (2 : ℝ)) * (Db ^ (3 : ℝ) * NJ ^ (3 : ℝ))
                = Bnext ^ (3 : ℝ) * Db ^ (3 : ℝ) * (NJ * NJ ^ (3 : ℝ)) * Nq q ^ (2 : ℝ) := by ring
              _ = Bnext ^ (3 : ℝ) * Db ^ (3 : ℝ) * NJ ^ (4 : ℝ) * Nq q ^ (2 : ℝ) := by rw [hNJ4]
  have hsum_Nq : ∑ q ∈ Q, Nq q ^ (2 : ℝ) = NI ^ (2 : ℝ) := by
    have hsq : ∀ (s' : Finset (Fin (K ^ n))),
        (finsetLpMixedNorm s' 2 6 f volume) ^ (2 : ℝ) =
          ∑ j ∈ s', eLpNorm (f j) 6 volume ^ (2 : ℝ) := fun s' ↦ by
      rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
        show (2 : ℝ≥0∞).toReal = 2 by simp, ← ENNReal.rpow_mul]
      norm_num
    simp_rw [Nq, NI, hsq]
    rw [← Finset.sum_biUnion (fun q₁ _ q₂ _ hne ↦ kAdicSub_disjoint hK h2bn
      (Finset.mem_univ q₁) (Finset.mem_univ q₂) hne),
      kAdicSub_biUnion hK (by omega : a ≤ 2 * b) h2bn r]
  have hcomb : ∫⁻ x, ‖FI x‖ₑ ^ (2 : ℝ) * ‖FJ x‖ₑ ^ (4 : ℝ) ∂volume ≤
      Corth * Bnext ^ (3 : ℝ) * Db ^ (3 : ℝ) * NI ^ (2 : ℝ) * NJ ^ (4 : ℝ) := by
    calc ∫⁻ x, ‖FI x‖ₑ ^ (2 : ℝ) * ‖FJ x‖ₑ ^ (4 : ℝ) ∂volume
        ≤ Corth * ∑ q ∈ Q, ∫⁻ x, ‖Fq q x‖ₑ ^ (2 : ℝ) * ‖FJ x‖ₑ ^ (4 : ℝ) ∂volume := horth
      _ ≤ Corth * ∑ q ∈ Q, Bnext ^ (3 : ℝ) * Db ^ (3 : ℝ) * NJ ^ (4 : ℝ) * Nq q ^ (2 : ℝ) := by
          gcongr with q hq
          exact hterm q hq
      _ = Corth * (Bnext ^ (3 : ℝ) * Db ^ (3 : ℝ) * NJ ^ (4 : ℝ) * ∑ q ∈ Q, Nq q ^ (2 : ℝ)) := by
          rw [← Finset.mul_sum]
      _ = Corth * Bnext ^ (3 : ℝ) * Db ^ (3 : ℝ) * NI ^ (2 : ℝ) * NJ ^ (4 : ℝ) := by
          rw [hsum_Nq]; ring
  calc (∫⁻ x, ‖FI x‖ₑ ^ (2 : ℝ) * ‖FJ x‖ₑ ^ (4 : ℝ) ∂volume) ^ (1 / (6 : ℝ))
      ≤ (Corth * Bnext ^ (3 : ℝ) * Db ^ (3 : ℝ) * NI ^ (2 : ℝ) * NJ ^ (4 : ℝ)) ^ (1 / (6 : ℝ)) :=
        ENNReal.rpow_le_rpow hcomb (by positivity)
    _ = Corth ^ (1 / (6 : ℝ)) * Bnext ^ (1 / (2 : ℝ)) * Db ^ (1 / (2 : ℝ)) *
          NI ^ (1 / (3 : ℝ)) * NJ ^ (2 / (3 : ℝ)) := by
        simp only [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / 6),
          ← ENNReal.rpow_mul]
        norm_num

end EfficientCongruencing

end MeasureTheory
