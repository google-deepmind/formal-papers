module

public import PaperLib.Analysis.OperatorAlgebraClassification.Kirchberg.AsympIntertwining

/-!
# Universal Givens Rotation Tracking for Orthogonal Isometries

Given `N + 1` pairwise orthogonal isometries `s : Fin (N + 1) → D` in a unital $C^*$-algebra `D`
(with range projections `p i = s i * star (s i)`), this module constructs an explicit continuous
unitary path `givensTrackPath s : unitInterval → unitary D` starting at `1` that tracks a
continuous family `x : unitInterval → D` commuting with all `s i` from
`x 0 * p 0 + ∑ k, x ((k+1)/N) * p (k+1)` to `x t * p 0 + ∑ k, x ((k+1)/N) * p (k+1)`
with uniform norm error `≤ 2 δ` completely independent of `N`, whenever `‖x t - x t'‖ ≤ δ` on
every mesh interval `[k/N, (k+1)/N]`.
-/

@[expose] public section
noncomputable section

open scoped CStarAlgebra ComplexOrder unitInterval

namespace CStarAlgebra

section OrthogonalNorm

variable {D : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]

private lemma norm_one_le_one_cstar {E : Type*} [CStarAlgebra E] : ‖(1 : E)‖ ≤ 1 := by
  have h1 : ‖(1 : E)‖ ^ 2 = ‖(1 : E)‖ := by
    rw [sq, ← CStarRing.norm_star_mul_self, star_one, mul_one]
  nlinarith [norm_nonneg (1 : E)]

/-- A pairwise orthogonal family of self-adjoint projections has norm-bounded sum `≤ 1`. -/
lemma sum_orthogonal_projections_le_one {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (q : ι → D) (hq_sa : ∀ i ∈ S, IsSelfAdjoint (q i))
    (hq_mul : ∀ i ∈ S, ∀ j ∈ S, q i * q j = if i = j then q i else 0) :
    ∑ i ∈ S, q i ≤ 1 := by
  let P : D := ∑ i ∈ S, q i
  have hP_sa : IsSelfAdjoint P := by
    change star P = P
    simp only [P, star_sum]
    exact Finset.sum_congr rfl fun i hi ↦ hq_sa i hi
  have hP_idem : P * P = P := by
    simp only [P, Finset.sum_mul, Finset.mul_sum]
    trans ∑ i ∈ S, q i
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.sum_eq_single i]
      · simpa using hq_mul i hi i hi
      · intro j hj hji; simpa [hji] using hq_mul j hj i hi
      · intro hi'; exact (hi' hi).elim
    · rfl
  have h1mP : 0 ≤ 1 - P := by
    have heq : 1 - P = star (1 - P) * (1 - P) := by
      rw [star_sub, star_one, hP_sa.star_eq]
      calc 1 - P = 1 - P - P + P := by abel
        _ = 1 - P - P + P * P := by rw [hP_idem]
        _ = (1 - P) * (1 - P) := by noncomm_ring
    rw [heq]
    exact star_mul_self_nonneg (1 - P)
  exact sub_nonneg.mp h1mP

/-- Orthogonal direct-sum norm bound: if `q i` are pairwise orthogonal projections in `D` and
each `x i` lives in the corner `q i * D * q i` with `‖x i‖ ≤ C` (`0 ≤ C`), then
`‖∑ i ∈ S, x i‖ ≤ C`. -/
lemma norm_sum_orthogonal_corners {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (q x : ι → D) (hq_sa : ∀ i ∈ S, IsSelfAdjoint (q i))
    (hq_mul : ∀ i ∈ S, ∀ j ∈ S, q i * q j = if i = j then q i else 0)
    (hx_corner : ∀ i ∈ S, q i * x i * q i = x i)
    {C : ℝ} (hC : 0 ≤ C) (hx_norm : ∀ i ∈ S, ‖x i‖ ≤ C) :
    ‖∑ i ∈ S, x i‖ ≤ C := by
  have hstar_mul_zero : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → star (x i) * x j = 0 := by
    intro i hi j hj hij
    rw [← hx_corner i hi, ← hx_corner j hj, star_mul, star_mul, (hq_sa i hi).star_eq]
    have hqij : q i * q j = 0 := by simpa [hij] using hq_mul i hi j hj
    calc q i * (star (x i) * q i) * (q j * x j * q j)
        = q i * star (x i) * (q i * q j) * x j * q j := by noncomm_ring
      _ = q i * star (x i) * 0 * x j * q j := by rw [hqij]
      _ = 0 := by noncomm_ring
  have hXstarX : star (∑ i ∈ S, x i) * (∑ i ∈ S, x i) = ∑ i ∈ S, star (x i) * x i := by
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · intro j hj hji; exact hstar_mul_zero i hi j hj (Ne.symm hji)
    · intro hi'; exact (hi' hi).elim
  have hterm_le : ∀ i ∈ S, star (x i) * x i ≤ (C ^ 2 : ℝ) • q i := by
    intro i hi
    have hnn : 0 ≤ star (x i) * x i := star_mul_self_nonneg (x i)
    have hnorm_le : ‖star (x i) * x i‖ ≤ C ^ 2 := by
      rw [CStarRing.norm_star_mul_self]
      nlinarith [hx_norm i hi, norm_nonneg (x i)]
    have hle1 : star (x i) * x i ≤ (C ^ 2 : ℝ) • (1 : D) := by
      have h1 : star (x i) * x i ≤ ‖star (x i) * x i‖ • (1 : D) := by
        simpa [Algebra.algebraMap_eq_smul_one] using hnn.isSelfAdjoint.le_algebraMap_norm_self
      have h2 : ‖star (x i) * x i‖ • (1 : D) ≤ (C ^ 2 : ℝ) • (1 : D) := by
        rw [← sub_nonneg, ← sub_smul]
        exact smul_nonneg (sub_nonneg.mpr hnorm_le) zero_le_one
      exact h1.trans h2
    have hconj : star (q i) * (star (x i) * x i) * q i ≤
        star (q i) * ((C ^ 2 : ℝ) • (1 : D)) * q i :=
      star_left_conjugate_le_conjugate hle1 (q i)
    have hlhs : star (q i) * (star (x i) * x i) * q i = star (x i) * x i := by
      have hqi2 : q i * q i = q i := by simpa using hq_mul i hi i hi
      calc star (q i) * (star (x i) * x i) * q i
          = star (x i * q i) * (x i * q i) := by rw [star_mul]; noncomm_ring
        _ = star (q i * x i * q i * q i) * (q i * x i * q i * q i) := by rw [hx_corner i hi]
        _ = star (q i * x i * (q i * q i)) * (q i * x i * (q i * q i)) := by simp only [mul_assoc]
        _ = star (q i * x i * q i) * (q i * x i * q i) := by rw [hqi2]
        _ = star (x i) * x i := by rw [hx_corner i hi]
    have hrhs : star (q i) * ((C ^ 2 : ℝ) • (1 : D)) * q i = (C ^ 2 : ℝ) • q i := by
      rw [(hq_sa i hi).star_eq, mul_smul_comm, smul_mul_assoc, mul_one]
      have hqi2 : q i * q i = q i := by simpa using hq_mul i hi i hi
      rw [hqi2]
    rwa [hlhs, hrhs] at hconj
  have hsum_le : star (∑ i ∈ S, x i) * (∑ i ∈ S, x i) ≤ (C ^ 2 : ℝ) • (1 : D) := by
    rw [hXstarX]
    calc ∑ i ∈ S, star (x i) * x i
        ≤ ∑ i ∈ S, (C ^ 2 : ℝ) • q i := Finset.sum_le_sum hterm_le
      _ = (C ^ 2 : ℝ) • ∑ i ∈ S, q i := (Finset.smul_sum).symm
      _ ≤ (C ^ 2 : ℝ) • (1 : D) := by
          rw [← sub_nonneg, ← smul_sub]
          exact smul_nonneg (sq_nonneg C)
            (sub_nonneg.mpr (sum_orthogonal_projections_le_one S q hq_sa hq_mul))
  have hnorm_sq : ‖∑ i ∈ S, x i‖ ^ 2 ≤ C ^ 2 := by
    have hnn : 0 ≤ star (∑ i ∈ S, x i) * (∑ i ∈ S, x i) := star_mul_self_nonneg _
    have hle_norm : ‖star (∑ i ∈ S, x i) * (∑ i ∈ S, x i)‖ ≤ ‖(C ^ 2 : ℝ) • (1 : D)‖ :=
      CStarAlgebra.norm_le_norm_of_le_of_nonneg hsum_le hnn
    rw [CStarRing.norm_star_mul_self] at hle_norm
    have h1 : ‖(C ^ 2 : ℝ) • (1 : D)‖ ≤ C * C := by
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg C), sq]
      exact mul_le_of_le_one_right (mul_self_nonneg C) norm_one_le_one_cstar
    rw [sq, sq]
    exact hle_norm.trans h1
  nlinarith [norm_nonneg (∑ i ∈ S, x i)]

end OrthogonalNorm

section GivensRotation

variable {D : Type*} [CStarAlgebra D]

/-- Pairwise orthogonal isometries in a unital $C^*$-algebra `D`. -/
def IsOrthoIsometries {n : ℕ} (s : Fin n → D) : Prop :=
  ∀ i j : Fin n, star (s i) * s j = if i = j then 1 else 0

lemma IsOrthoIsometries.proj_mul {n : ℕ} {s : Fin n → D} (hs : IsOrthoIsometries s)
    (i j : Fin n) :
    (s i * star (s i)) * (s j * star (s j)) = if i = j then s i * star (s i) else 0 := by
  calc (s i * star (s i)) * (s j * star (s j))
      = s i * (star (s i) * s j) * star (s j) := by noncomm_ring
    _ = s i * (if i = j then 1 else 0) * star (s j) := by rw [hs i j]
    _ = if i = j then s i * star (s i) else 0 := by split_ifs with h <;> simp [h]

lemma IsOrthoIsometries.proj_sa {n : ℕ} {s : Fin n → D} (_hs : IsOrthoIsometries s) (i : Fin n) :
    IsSelfAdjoint (s i * star (s i)) := by
  change star (s i * star (s i)) = s i * star (s i)
  rw [star_mul, star_star]

lemma IsOrthoIsometries.proj_mul_iso {n : ℕ} {s : Fin n → D} (hs : IsOrthoIsometries s)
    (i j : Fin n) :
    (s i * star (s i)) * s j = if i = j then s i else 0 := by
  rw [mul_assoc, hs i j]; split_ifs with h <;> simp [h]

lemma IsOrthoIsometries.star_iso_mul_proj {n : ℕ} {s : Fin n → D} (hs : IsOrthoIsometries s)
    (i j : Fin n) :
    star (s i) * (s j * star (s j)) = if i = j then star (s i) else 0 := by
  rw [← mul_assoc, hs i j]; split_ifs with h <;> simp [h]

lemma IsOrthoIsometries.norm_proj_le {n : ℕ} {s : Fin n → D} (hs : IsOrthoIsometries s)
    (i : Fin n) : ‖s i * star (s i)‖ ≤ 1 := by
  have h1 : ‖s i * star (s i)‖ ^ 2 = ‖s i * star (s i)‖ := by
    have heq : star (s i * star (s i)) * (s i * star (s i)) = s i * star (s i) := by
      rw [(hs.proj_sa i).star_eq]; simpa using hs.proj_mul i i
    rw [sq, ← CStarRing.norm_star_mul_self, heq]
  nlinarith [norm_nonneg (s i * star (s i))]

/-- The 2-plane scalar Givens rotation unitary between orthogonal isometry slots `a ≠ b`
at angle `θ : ℝ`: acts as `cos θ (p_a + p_b) + sin θ (s_a s_b* - s_b s_a*)` on `p_a + p_b`
and as the identity on `1 - p_a - p_b`. -/
def givensRotElem {n : ℕ} (s : Fin n → D) (a b : Fin n) (θ : ℝ) : D :=
  (1 - s a * star (s a) - s b * star (s b)) +
    (Real.cos θ : ℝ) • (s a * star (s a) + s b * star (s b)) +
    (Real.sin θ : ℝ) • (s a * star (s b) - s b * star (s a))

lemma givensRotElem_star {n : ℕ} (s : Fin n → D) (a b : Fin n) (θ : ℝ) :
    star (givensRotElem s a b θ) = givensRotElem s a b (-θ) := by
  simp only [givensRotElem, star_add, star_sub, star_one, star_smul, star_mul, star_star,
    star_trivial, Real.cos_neg, Real.sin_neg, neg_smul]
  rw [← smul_neg, neg_sub]

private lemma orthoIsometries_matrix_table {n : ℕ} {s : Fin n → D} (hs : IsOrthoIsometries s)
    {a b : Fin n} (hab : a ≠ b) :
    let pa := s a * star (s a)
    let pb := s b * star (s b)
    let eab := s a * star (s b)
    let eba := s b * star (s a)
    pa * pa = pa ∧ pb * pb = pb ∧ pa * pb = 0 ∧ pb * pa = 0 ∧
    eab * eab = 0 ∧ eba * eba = 0 ∧ eab * eba = pa ∧ eba * eab = pb ∧
    pa * eab = eab ∧ pb * eab = 0 ∧ pa * eba = 0 ∧ pb * eba = eba ∧
    eab * pa = 0 ∧ eab * pb = eab ∧ eba * pa = eba ∧ eba * pb = 0 := by
  intro pa pb eab eba
  refine ⟨by simpa [pa] using hs.proj_mul a a,
    by simpa [pb] using hs.proj_mul b b,
    by simpa [pa, pb, hab] using hs.proj_mul a b,
    by simpa [pa, pb, hab.symm] using hs.proj_mul b a,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc eab * eab = s a * (star (s b) * s a) * star (s b) := by simp [eab, mul_assoc]
      _ = 0 := by rw [hs b a, ite_eq_right hab.symm]; simp
  · calc eba * eba = s b * (star (s a) * s b) * star (s a) := by simp [eba, mul_assoc]
      _ = 0 := by rw [hs a b, ite_eq_right hab]; simp
  · calc eab * eba = s a * (star (s b) * s b) * star (s a) := by simp [eab, eba, mul_assoc]
      _ = pa := by rw [hs b b, ite_eq_left rfl]; simp [pa]
  · calc eba * eab = s b * (star (s a) * s a) * star (s b) := by simp [eab, eba, mul_assoc]
      _ = pb := by rw [hs a a, ite_eq_left rfl]; simp [pb]
  · calc pa * eab = s a * (star (s a) * s a) * star (s b) := by simp [pa, eab, mul_assoc]
      _ = eab := by rw [hs a a, ite_eq_left rfl]; simp [eab]
  · calc pb * eab = s b * (star (s b) * s a) * star (s b) := by simp [pb, eab, mul_assoc]
      _ = 0 := by rw [hs b a, ite_eq_right hab.symm]; simp
  · calc pa * eba = s a * (star (s a) * s b) * star (s a) := by simp [pa, eba, mul_assoc]
      _ = 0 := by rw [hs a b, ite_eq_right hab]; simp
  · calc pb * eba = s b * (star (s b) * s b) * star (s a) := by simp [pb, eba, mul_assoc]
      _ = eba := by rw [hs b b, ite_eq_left rfl]; simp [eba]
  · calc eab * pa = s a * (star (s b) * s a) * star (s a) := by simp [pa, eab, mul_assoc]
      _ = 0 := by rw [hs b a, ite_eq_right hab.symm]; simp
  · calc eab * pb = s a * (star (s b) * s b) * star (s b) := by simp [pb, eab, mul_assoc]
      _ = eab := by rw [hs b b, ite_eq_left rfl]; simp [eab]
  · calc eba * pa = s b * (star (s a) * s a) * star (s a) := by simp [pa, eba, mul_assoc]
      _ = eba := by rw [hs a a, ite_eq_left rfl]; simp [eba]
  · calc eba * pb = s b * (star (s a) * s b) * star (s b) := by simp [pb, eba, mul_assoc]
      _ = 0 := by rw [hs a b, ite_eq_right hab]; simp

lemma givensRotElem_mul {n : ℕ} {s : Fin n → D} (hs : IsOrthoIsometries s)
    {a b : Fin n} (hab : a ≠ b) (θ φ : ℝ) :
    givensRotElem s a b θ * givensRotElem s a b φ = givensRotElem s a b (θ + φ) := by
  let pa := s a * star (s a)
  let pb := s b * star (s b)
  let eab := s a * star (s b)
  let eba := s b * star (s a)
  obtain ⟨hpa2, hpb2, hpab, hpba, heab_eab, heba_eba, heab_eba, heba_eab,
      hpa_eab, hpb_eab, hpa_eba, hpb_eba, heab_pa, heab_pb, heba_pa, heba_pb⟩ :=
    orthoIsometries_matrix_table hs hab
  let q := 1 - pa - pb
  let p := pa + pb
  let j := eab - eba
  have hq2 : q * q = q := by
    dsimp [q]; noncomm_ring; rw [hpa2, hpb2, hpab, hpba]; abel
  have hp2 : p * p = p := by
    dsimp [p]; noncomm_ring; rw [hpa2, hpb2, hpab, hpba]; abel
  have hqp : q * p = 0 := by
    dsimp [q, p]; noncomm_ring; rw [hpa2, hpb2, hpab, hpba]; abel
  have hpq : p * q = 0 := by
    dsimp [q, p]; noncomm_ring; rw [hpa2, hpb2, hpab, hpba]; abel
  have hqj : q * j = 0 := by
    dsimp [q, j]; noncomm_ring; rw [hpa_eab, hpb_eab, hpa_eba, hpb_eba]; abel
  have hjq : j * q = 0 := by
    dsimp [q, j]; noncomm_ring; rw [heab_pa, heab_pb, heba_pa, heba_pb]; abel
  have hpj : p * j = j := by
    dsimp [p, j]; noncomm_ring; rw [hpa_eab, hpb_eab, hpa_eba, hpb_eba]; abel
  have hjp : j * p = j := by
    dsimp [p, j]; noncomm_ring; rw [heab_pa, heab_pb, heba_pa, heba_pb]; abel
  have hj2 : j * j = -p := by
    dsimp [j, p]; noncomm_ring; rw [heab_eab, heba_eba, heab_eba, heba_eab]; abel
  change (q + Real.cos θ • p + Real.sin θ • j) * (q + Real.cos φ • p + Real.sin φ • j) =
    q + Real.cos (θ + φ) • p + Real.sin (θ + φ) • j
  rw [Real.cos_add, Real.sin_add]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    hq2, hp2, hqp, hpq, hqj, hjq, hpj, hjp, hj2, smul_zero, add_zero, zero_add,
    smul_add, smul_neg, smul_smul, sub_smul, add_smul,
    mul_comm (Real.cos φ) (Real.cos θ), mul_comm (Real.cos φ) (Real.sin θ),
    mul_comm (Real.sin φ) (Real.cos θ), mul_comm (Real.sin φ) (Real.sin θ)]
  abel

lemma givensRotElem_zero {n : ℕ} (s : Fin n → D) (a b : Fin n) :
    givensRotElem s a b 0 = 1 := by
  simp [givensRotElem]

/-- Bundled unitary Givens rotation `givensRot s hs hab θ ∈ unitary D`. -/
def givensRot {n : ℕ} {s : Fin n → D} (hs : IsOrthoIsometries s)
    {a b : Fin n} (hab : a ≠ b) (θ : ℝ) : unitary D :=
  ⟨givensRotElem s a b θ, by
    rw [Unitary.mem_iff, givensRotElem_star, givensRotElem_mul hs hab, givensRotElem_mul hs hab]
    simp [givensRotElem_zero]⟩

@[simp] lemma coe_givensRot {n : ℕ} {s : Fin n → D} (hs : IsOrthoIsometries s)
    {a b : Fin n} (hab : a ≠ b) (θ : ℝ) :
    (givensRot hs hab θ : D) = givensRotElem s a b θ := rfl

lemma continuous_givensRot {n : ℕ} {s : Fin n → D} (hs : IsOrthoIsometries s)
    {a b : Fin n} (hab : a ≠ b) : Continuous (givensRot hs hab) := by
  refine Continuous.subtype_mk ?_ _
  exact (continuous_const.add (Real.continuous_cos.smul continuous_const)).add
    (Real.continuous_sin.smul continuous_const)

lemma givensRot_zero {n : ℕ} {s : Fin n → D} (hs : IsOrthoIsometries s)
    {a b : Fin n} (hab : a ≠ b) : givensRot hs hab 0 = 1 :=
  Subtype.ext (givensRotElem_zero s a b)

/-- Action of `givensRot` on a diagonal sum `xa * p_a + xb * p_b` when `xa, xb` commute with
`s a, s b, star (s a), star (s b)`. -/
lemma givensRot_conj_two {n : ℕ} {s : Fin n → D} (hs : IsOrthoIsometries s)
    {a b : Fin n} (hab : a ≠ b) (θ : ℝ) {xa xb : D}
    (hca : Commute xa (s a) ∧ Commute xa (star (s a)) ∧
      Commute xa (s b) ∧ Commute xa (star (s b)))
    (hcb : Commute xb (s a) ∧ Commute xb (star (s a)) ∧
      Commute xb (s b) ∧ Commute xb (star (s b))) :
    (givensRot hs hab θ : D) * (xa * (s a * star (s a)) + xb * (s b * star (s b))) *
        star (givensRot hs hab θ : D) =
      ((Real.cos θ ^ 2 : ℝ) • xa + (Real.sin θ ^ 2 : ℝ) • xb) * (s a * star (s a)) +
      ((Real.sin θ ^ 2 : ℝ) • xa + (Real.cos θ ^ 2 : ℝ) • xb) * (s b * star (s b)) +
      (Real.cos θ * Real.sin θ : ℝ) • ((xb - xa) * (s a * star (s b) + s b * star (s a))) := by
  obtain ⟨hpa2, hpb2, hpab, hpba, heab_eab, heba_eba, heab_eba, heba_eab,
      hpa_eab, hpb_eab, hpa_eba, hpb_eba, heab_pa, heab_pb, heba_pa, heba_pb⟩ :=
    orthoIsometries_matrix_table hs hab
  set pa := s a * star (s a)
  set pb := s b * star (s b)
  set eab := s a * star (s b)
  set eba := s b * star (s a)
  have hca_pa : pa * xa = xa * pa := (hca.1.mul_right hca.2.1).symm
  have hca_pb : pb * xa = xa * pb := (hca.2.2.1.mul_right hca.2.2.2).symm
  have hca_eab : eab * xa = xa * eab := (hca.1.mul_right hca.2.2.2).symm
  have hca_eba : eba * xa = xa * eba := (hca.2.2.1.mul_right hca.2.1).symm
  have hcb_pa : pa * xb = xb * pa := (hcb.1.mul_right hcb.2.1).symm
  have hcb_pb : pb * xb = xb * pb := (hcb.2.2.1.mul_right hcb.2.2.2).symm
  have hcb_eab : eab * xb = xb * eab := (hcb.1.mul_right hcb.2.2.2).symm
  have hcb_eba : eba * xb = xb * eba := (hcb.2.2.1.mul_right hcb.2.1).symm
  -- Simplify left product `R * (xa * pa + xb * pb)`
  have hR_pa : givensRotElem s a b θ * pa = Real.cos θ • pa - Real.sin θ • eba := by
    change ((1 - pa - pb) + Real.cos θ • (pa + pb) + Real.sin θ • (eab - eba)) * pa = _
    simp only [add_mul, sub_mul, one_mul, smul_mul_assoc, hpa2, hpba, heab_pa, heba_pa,
      add_zero, sub_self, zero_add, zero_sub, smul_neg]
    abel
  have hR_pb : givensRotElem s a b θ * pb = Real.cos θ • pb + Real.sin θ • eab := by
    change ((1 - pa - pb) + Real.cos θ • (pa + pb) + Real.sin θ • (eab - eba)) * pb = _
    simp only [add_mul, sub_mul, one_mul, smul_mul_assoc, hpb2, hpab, heab_pb, heba_pb,
      sub_zero, sub_self, zero_add]
  have hpa_Rs : pa * givensRotElem s a b (-θ) = Real.cos θ • pa - Real.sin θ • eab := by
    change pa * ((1 - pa - pb) + Real.cos (-θ) • (pa + pb) + Real.sin (-θ) • (eab - eba)) = _
    rw [Real.cos_neg, Real.sin_neg]
    simp only [mul_add, mul_sub, mul_one, mul_smul_comm, neg_smul, mul_neg,
      hpa2, hpab, hpa_eab, hpa_eba, sub_zero, add_zero, sub_self, zero_add]
    abel
  have hpb_Rs : pb * givensRotElem s a b (-θ) = Real.cos θ • pb + Real.sin θ • eba := by
    change pb * ((1 - pa - pb) + Real.cos (-θ) • (pa + pb) + Real.sin (-θ) • (eab - eba)) = _
    rw [Real.cos_neg, Real.sin_neg]
    simp only [mul_add, mul_sub, mul_one, mul_smul_comm, neg_smul, mul_neg,
      hpb2, hpba, hpb_eab, hpb_eba, sub_zero, sub_self, zero_add, zero_sub, smul_neg, neg_neg]
  have hR_comm_a : givensRotElem s a b θ * xa = xa * givensRotElem s a b θ := by
    change ((1 - pa - pb) + Real.cos θ • (pa + pb) + Real.sin θ • (eab - eba)) * xa =
      xa * ((1 - pa - pb) + Real.cos θ • (pa + pb) + Real.sin θ • (eab - eba))
    simp only [add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      hca_pa, hca_pb, hca_eab, hca_eba]
  have hR_comm_b : givensRotElem s a b θ * xb = xb * givensRotElem s a b θ := by
    change ((1 - pa - pb) + Real.cos θ • (pa + pb) + Real.sin θ • (eab - eba)) * xb =
      xb * ((1 - pa - pb) + Real.cos θ • (pa + pb) + Real.sin θ • (eab - eba))
    simp only [add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      hcb_pa, hcb_pb, hcb_eab, hcb_eba]
  rw [coe_givensRot, givensRotElem_star]
  have htermA : givensRotElem s a b θ * (xa * pa) * givensRotElem s a b (-θ) =
      xa * ((Real.cos θ ^ 2 : ℝ) • pa + (Real.sin θ ^ 2 : ℝ) • pb -
        (Real.cos θ * Real.sin θ : ℝ) • (eab + eba)) := by
    calc givensRotElem s a b θ * (xa * pa) * givensRotElem s a b (-θ)
        = (givensRotElem s a b θ * xa) * (pa * pa) * givensRotElem s a b (-θ) := by
            rw [hpa2]; noncomm_ring
      _ = xa * ((givensRotElem s a b θ * pa) * (pa * givensRotElem s a b (-θ))) := by
            rw [hR_comm_a]; noncomm_ring
      _ = xa * ((Real.cos θ • pa - Real.sin θ • eba) * (Real.cos θ • pa - Real.sin θ • eab)) := by
            rw [hR_pa, hpa_Rs]
      _ = xa * ((Real.cos θ ^ 2 : ℝ) • pa + (Real.sin θ ^ 2 : ℝ) • pb -
            (Real.cos θ * Real.sin θ : ℝ) • (eab + eba)) := by
            congr 1
            simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add,
              smul_smul, hpa2, hpa_eab, heba_pa, heba_eab, sq,
              mul_comm (Real.sin θ) (Real.cos θ)]
            abel
  have htermB : givensRotElem s a b θ * (xb * pb) * givensRotElem s a b (-θ) =
      xb * ((Real.sin θ ^ 2 : ℝ) • pa + (Real.cos θ ^ 2 : ℝ) • pb +
        (Real.cos θ * Real.sin θ : ℝ) • (eab + eba)) := by
    calc givensRotElem s a b θ * (xb * pb) * givensRotElem s a b (-θ)
        = (givensRotElem s a b θ * xb) * (pb * pb) * givensRotElem s a b (-θ) := by
            rw [hpb2]; noncomm_ring
      _ = xb * ((givensRotElem s a b θ * pb) * (pb * givensRotElem s a b (-θ))) := by
            rw [hR_comm_b]; noncomm_ring
      _ = xb * ((Real.cos θ • pb + Real.sin θ • eab) * (Real.cos θ • pb + Real.sin θ • eba)) := by
            rw [hR_pb, hpb_Rs]
      _ = xb * ((Real.sin θ ^ 2 : ℝ) • pa + (Real.cos θ ^ 2 : ℝ) • pb +
            (Real.cos θ * Real.sin θ : ℝ) • (eab + eba)) := by
            congr 1
            simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
              hpb2, hpb_eba, heab_pb, heab_eba, sq, mul_comm (Real.sin θ) (Real.cos θ),
              smul_add]
            abel
  calc givensRotElem s a b θ * (xa * pa + xb * pb) * givensRotElem s a b (-θ)
      = givensRotElem s a b θ * (xa * pa) * givensRotElem s a b (-θ) +
        givensRotElem s a b θ * (xb * pb) * givensRotElem s a b (-θ) := by noncomm_ring
    _ = xa * ((Real.cos θ ^ 2 : ℝ) • pa + (Real.sin θ ^ 2 : ℝ) • pb -
          (Real.cos θ * Real.sin θ : ℝ) • (eab + eba)) +
        xb * ((Real.sin θ ^ 2 : ℝ) • pa + (Real.cos θ ^ 2 : ℝ) • pb +
          (Real.cos θ * Real.sin θ : ℝ) • (eab + eba)) := by rw [htermA, htermB]
    _ = ((Real.cos θ ^ 2 : ℝ) • xa + (Real.sin θ ^ 2 : ℝ) • xb) * pa +
        ((Real.sin θ ^ 2 : ℝ) • xa + (Real.cos θ ^ 2 : ℝ) • xb) * pb +
        (Real.cos θ * Real.sin θ : ℝ) • ((xb - xa) * (eab + eba)) := by
          simp only [mul_add, mul_sub, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc,
            smul_add, smul_sub]
          abel

/-- At `θ = π / 2`, `givensRot` swaps the diagonal entries on `p_a` and `p_b`. -/
lemma givensRot_conj_two_pi_div_two {n : ℕ} {s : Fin n → D} (hs : IsOrthoIsometries s)
    {a b : Fin n} (hab : a ≠ b) {xa xb : D}
    (hca : Commute xa (s a) ∧ Commute xa (star (s a)) ∧
      Commute xa (s b) ∧ Commute xa (star (s b)))
    (hcb : Commute xb (s a) ∧ Commute xb (star (s a)) ∧
      Commute xb (s b) ∧ Commute xb (star (s b))) :
    (givensRot hs hab (Real.pi / 2) : D) * (xa * (s a * star (s a)) + xb * (s b * star (s b))) *
        star (givensRot hs hab (Real.pi / 2) : D) =
      xb * (s a * star (s a)) + xa * (s b * star (s b)) := by
  rw [givensRot_conj_two hs hab (Real.pi / 2) hca hcb]
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- Perturbation bound for a single 2-plane Givens rotation: rotating `(xa, xb)` stays within
`‖xb - xa‖` of `(xa * p_a + xb * p_b)` for every angle `θ : ℝ`. -/
lemma norm_givensRot_conj_two_sub {n : ℕ} {s : Fin n → D} (hs : IsOrthoIsometries s)
    {a b : Fin n} (hab : a ≠ b) (θ : ℝ) {xa xb : D}
    (hca : Commute xa (s a) ∧ Commute xa (star (s a)) ∧
      Commute xa (s b) ∧ Commute xa (star (s b)))
    (hcb : Commute xb (s a) ∧ Commute xb (star (s a)) ∧
      Commute xb (s b) ∧ Commute xb (star (s b))) :
    ‖(givensRot hs hab θ : D) * (xa * (s a * star (s a)) + xb * (s b * star (s b))) *
        star (givensRot hs hab θ : D) -
      (xa * (s a * star (s a)) + xb * (s b * star (s b)))‖ ≤ ‖xb - xa‖ := by
  rw [givensRot_conj_two hs hab θ hca hcb]
  obtain ⟨hpa2, hpb2, hpab, hpba, heab_eab, heba_eba, heab_eba, heba_eab,
      hpa_eab, hpb_eab, hpa_eba, hpb_eba, heab_pa, heab_pb, heba_pa, heba_pb⟩ :=
    orthoIsometries_matrix_table hs hab
  set pa := s a * star (s a)
  set pb := s b * star (s b)
  set eab := s a * star (s b)
  set eba := s b * star (s a)
  let M : D := Real.sin θ • (pa - pb) + Real.cos θ • (eab + eba)
  have hcos2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  have hdiff : ((Real.cos θ ^ 2 : ℝ) • xa + (Real.sin θ ^ 2 : ℝ) • xb) * pa +
      ((Real.sin θ ^ 2 : ℝ) • xa + (Real.cos θ ^ 2 : ℝ) • xb) * pb +
      (Real.cos θ * Real.sin θ : ℝ) • ((xb - xa) * (eab + eba)) -
      (xa * pa + xb * pb) = Real.sin θ • ((xb - xa) * M) := by
    dsimp [M]
    rw [hcos2]
    simp only [sub_smul, one_smul, add_mul, sub_mul, mul_add, mul_sub,
      smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, sq,
      mul_comm (Real.cos θ) (Real.sin θ)]
    abel
  rw [hdiff, norm_smul, Real.norm_eq_abs]
  -- Show `‖M‖ ≤ 1` from `star M = M` and `M * M = pa + pb`
  have hM_sa : star M = M := by
    simp only [M, star_add, star_sub, star_smul, star_trivial,
      (hs.proj_sa a).star_eq, (hs.proj_sa b).star_eq, pa, pb, eab, eba, star_mul, star_star]
    rw [add_comm eba eab]
  have hM2 : M * M = pa + pb := by
    dsimp [M]
    have htrig : Real.sin θ * Real.sin θ + Real.cos θ * Real.cos θ = 1 := by
      simpa [sq] using Real.sin_sq_add_cos_sq θ
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      hpa2, hpb2, hpab, hpba, hpa_eab, hpb_eab, hpa_eba, hpb_eba, heab_pa, heab_pb,
      heba_pa, heba_pb, heab_eba, heba_eab, heab_eab, heba_eba,
      smul_add, smul_sub, smul_zero, smul_smul, mul_comm (Real.cos θ) (Real.sin θ)]
    have hcomb :
        (Real.sin θ * Real.sin θ) • pa + (Real.cos θ * Real.cos θ) • pa +
        ((Real.sin θ * Real.sin θ) • pb + (Real.cos θ * Real.cos θ) • pb) = pa + pb := by
      rw [← add_smul, ← add_smul, htrig, one_smul, one_smul]
    rw [← hcomb]
    abel
  have hpab_norm : ‖pa + pb‖ ≤ 1 := by
    have hpab_sa : star (pa + pb) = pa + pb := by
      rw [star_add, (hs.proj_sa a).star_eq, (hs.proj_sa b).star_eq]
    have hpab_sq : (pa + pb) * (pa + pb) = pa + pb := by
      simp only [add_mul, mul_add, hpa2, hpb2, hpab, hpba, add_zero, zero_add]
    have hsq : ‖pa + pb‖ ^ 2 = ‖pa + pb‖ := by
      rw [sq, ← CStarRing.norm_star_mul_self, hpab_sa, hpab_sq]
    nlinarith [norm_nonneg (pa + pb)]
  have hM_norm : ‖M‖ ≤ 1 := by
    have hsq : ‖M‖ ^ 2 ≤ 1 := by
      rw [sq, ← CStarRing.norm_star_mul_self, hM_sa, hM2]
      exact hpab_norm
    nlinarith [norm_nonneg M]
  calc |Real.sin θ| * ‖(xb - xa) * M‖
      ≤ 1 * (‖xb - xa‖ * ‖M‖) :=
        mul_le_mul (Real.abs_sin_le_one θ) (norm_mul_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ 1 * (‖xb - xa‖ * 1) := by
        gcongr
    _ = ‖xb - xa‖ := by ring

/-- `givensRot hs hab θ` fixes every orthogonal slot `c ∉ {a, b}` and any element orthogonal to
`p_a + p_b`. -/
lemma givensRot_mul_of_ortho {n : ℕ} {s : Fin n → D} (hs : IsOrthoIsometries s)
    {a b : Fin n} (hab : a ≠ b) (θ : ℝ) {y : D}
    (ha : (s a * star (s a)) * y = 0) (hb : (s b * star (s b)) * y = 0) :
    (givensRot hs hab θ : D) * y = y := by
  have hbb : star (s b) * s b = 1 := by simpa using hs b b
  have haa : star (s a) * s a = 1 := by simpa using hs a a
  have heab : (s a * star (s b)) * y = 0 := by
    calc (s a * star (s b)) * y
        = s a * (1 * star (s b)) * y := by rw [one_mul]
      _ = s a * ((star (s b) * s b) * star (s b)) * y := by rw [hbb]
      _ = (s a * star (s b)) * ((s b * star (s b)) * y) := by noncomm_ring
      _ = 0 := by rw [hb, mul_zero]
  have heba : (s b * star (s a)) * y = 0 := by
    calc (s b * star (s a)) * y
        = s b * (1 * star (s a)) * y := by rw [one_mul]
      _ = s b * ((star (s a) * s a) * star (s a)) * y := by rw [haa]
      _ = (s b * star (s a)) * ((s a * star (s a)) * y) := by noncomm_ring
      _ = 0 := by rw [ha, mul_zero]
  change ((1 - s a * star (s a) - s b * star (s b)) +
    Real.cos θ • (s a * star (s a) + s b * star (s b)) +
    Real.sin θ • (s a * star (s b) - s b * star (s a))) * y = y
  simp only [add_mul, sub_mul, one_mul, smul_mul_assoc, ha, hb, heab, heba,
    sub_zero, add_zero, smul_zero]

lemma mul_givensRot_star_of_ortho {n : ℕ} {s : Fin n → D} (hs : IsOrthoIsometries s)
    {a b : Fin n} (hab : a ≠ b) (θ : ℝ) {y : D}
    (ha : y * (s a * star (s a)) = 0) (hb : y * (s b * star (s b)) = 0) :
    y * star (givensRot hs hab θ : D) = y := by
  have h1 : (s a * star (s a)) * star y = 0 := by
    rw [← (hs.proj_sa a).star_eq, ← star_mul, ha, star_zero]
  have h2 : (s b * star (s b)) * star y = 0 := by
    rw [← (hs.proj_sa b).star_eq, ← star_mul, hb, star_zero]
  have h3 := givensRot_mul_of_ortho hs hab θ h1 h2
  have h4 := congrArg star h3
  simpa [star_mul, star_star] using h4

end GivensRotation

section GivensTracking

variable {D : Type*} [CStarAlgebra D]

/-- Cumulative product of `k` Givens swaps `R(0, k) * ... * R(0, 1)` at `θ = π / 2`. -/
def givensStepProd {N : ℕ} {s : Fin (N + 1) → D} (hs : IsOrthoIsometries s) :
    (k : ℕ) → k ≤ N → unitary D
  | 0, _ => 1
  | k + 1, hk =>
    givensRot hs (Fin.succ_ne_zero ⟨k, hk⟩).symm (Real.pi / 2) *
      givensStepProd hs k (Nat.le_of_succ_le hk)

/-- Continuous Givens tracking path `W : I → unitary D` for `N ≥ 1` orthogonal isometries
`s : Fin (N + 1) → D`: on `[k/N, (k+1)/N]`, rotates slot `0` with slot `k + 1` from `0` to `π/2`. -/
def givensTrackPath {N : ℕ} (hN : 0 < N) {s : Fin (N + 1) → D} (hs : IsOrthoIsometries s)
    (t : I) : unitary D :=
  if _h1 : (t : ℝ) = 1 then
    givensStepProd hs N le_rfl
  else
    let k : ℕ := min (N - 1) (Nat.floor ((N : ℝ) * (t : ℝ)))
    have hk : k < N := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hN zero_lt_one)
    let α : ℝ := (Real.pi / 2) * ((N : ℝ) * (t : ℝ) - (k : ℝ))
    givensRot hs (Fin.succ_ne_zero ⟨k, hk⟩).symm α * givensStepProd hs k hk.le

lemma givensTrackPath_zero {N : ℕ} (hN : 0 < N) {s : Fin (N + 1) → D}
    (hs : IsOrthoIsometries s) : givensTrackPath hN hs 0 = 1 := by
  simp [givensTrackPath, givensRot_zero, givensStepProd]

lemma givensTrackPath_eq_on {N : ℕ} (hN : 0 < N) {s : Fin (N + 1) → D}
    (hs : IsOrthoIsometries s) {k : ℕ} (hk : k < N) {t : I}
    (ht1 : (k : ℝ) ≤ (N : ℝ) * (t : ℝ)) (ht2 : (N : ℝ) * (t : ℝ) ≤ (k : ℝ) + 1) :
    givensTrackPath hN hs t =
      givensRot hs (Fin.succ_ne_zero ⟨k, hk⟩).symm
        ((Real.pi / 2) * ((N : ℝ) * (t : ℝ) - (k : ℝ))) * givensStepProd hs k hk.le := by
  have hNt_nn : 0 ≤ (N : ℝ) * (t : ℝ) := mul_nonneg (Nat.cast_nonneg N) t.property.1
  by_cases h1 : (t : ℝ) = 1
  · have hkN : k + 1 = N := by
      have hle : (N : ℝ) ≤ (k : ℝ) + 1 := by simpa [h1] using ht2
      have hle' : N ≤ k + 1 := by exact_mod_cast hle
      omega
    have hα : (Real.pi / 2) * ((N : ℝ) * (t : ℝ) - (k : ℝ)) = Real.pi / 2 := by
      rw [h1, mul_one, ← hkN]; push_cast; ring
    rw [givensTrackPath, dite_eq_left h1, hα]
    subst hkN
    rfl
  · rw [givensTrackPath, dite_eq_right h1]
    have ht_lt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 h1
    by_cases hlt : (N : ℝ) * (t : ℝ) < (k : ℝ) + 1
    · have hfl : Nat.floor ((N : ℝ) * (t : ℝ)) = k :=
        (Nat.floor_eq_iff hNt_nn).mpr ⟨ht1, hlt⟩
      have hmin : min (N - 1) (Nat.floor ((N : ℝ) * (t : ℝ))) = k := by
        rw [hfl]; exact min_eq_right (Nat.le_sub_one_of_lt hk)
      simp only [hmin]
    · have heq : (N : ℝ) * (t : ℝ) = (k + 1 : ℕ) := by
        push_cast; exact le_antisymm ht2 (le_of_not_gt hlt)
      have hk1_lt : k + 1 < N := by
        have hltN : ((k + 1 : ℕ) : ℝ) < (N : ℝ) := by
          rw [← heq]
          exact mul_lt_of_lt_one_right (Nat.cast_pos.mpr hN) ht_lt
        exact_mod_cast hltN
      have hfl : Nat.floor ((N : ℝ) * (t : ℝ)) = k + 1 := by rw [heq, Nat.floor_natCast]
      have hmin : min (N - 1) (Nat.floor ((N : ℝ) * (t : ℝ))) = k + 1 := by
        rw [hfl]; exact min_eq_right (Nat.le_sub_one_of_lt hk1_lt)
      simp only [hmin]
      have hsub0 : (N : ℝ) * (t : ℝ) - ((k + 1 : ℕ) : ℝ) = 0 := by rw [heq, sub_self]
      have hsub1 : (N : ℝ) * (t : ℝ) - (k : ℝ) = 1 := by rw [heq]; push_cast; ring
      rw [hsub0, hsub1, mul_zero, mul_one, givensRot_zero, one_mul]
      rfl

lemma continuous_givensTrackPath {N : ℕ} (hN : 0 < N) {s : Fin (N + 1) → D}
    (hs : IsOrthoIsometries s) : Continuous (givensTrackPath hN hs) := by
  have hcov : (Set.univ : Set I) =
      ⋃ k : Fin N, {t : I | (k.val : ℝ) ≤ (N : ℝ) * (t : ℝ) ∧
          (N : ℝ) * (t : ℝ) ≤ (k.val : ℝ) + 1} := by
    ext t
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    have hNt_nn : 0 ≤ (N : ℝ) * (t : ℝ) := mul_nonneg (Nat.cast_nonneg N) t.property.1
    by_cases h1 : (t : ℝ) = 1
    · refine ⟨⟨N - 1, Nat.sub_lt hN zero_lt_one⟩, ?_, ?_⟩
      · have hsub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          rw [Nat.cast_sub (Nat.one_le_of_lt hN)]; simp
        dsimp only; rw [h1, mul_one, hsub]; linarith
      · have hsub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          rw [Nat.cast_sub (Nat.one_le_of_lt hN)]; simp
        dsimp only; rw [h1, mul_one, hsub]; linarith
    · have ht_lt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 h1
      let k : ℕ := Nat.floor ((N : ℝ) * (t : ℝ))
      have hk : k < N := by
        have hlt : (N : ℝ) * (t : ℝ) < (N : ℝ) :=
          mul_lt_of_lt_one_right (Nat.cast_pos.mpr hN) ht_lt
        exact (Nat.floor_lt hNt_nn).mpr hlt
      exact ⟨⟨k, hk⟩, Nat.floor_le hNt_nn, (Nat.lt_floor_add_one _).le⟩
  rw [← continuousOn_univ, hcov]
  refine (locallyFinite_of_finite _).continuousOn_iUnion (fun k : Fin N ↦ ?_) (fun k : Fin N ↦ ?_)
  · exact (isClosed_le continuous_const (continuous_const.mul continuous_subtypeVal)).inter
      (isClosed_le (continuous_const.mul continuous_subtypeVal) continuous_const)
  · have hc : Continuous fun t : I ↦
        givensRot hs (Fin.succ_ne_zero k).symm
          ((Real.pi / 2) * ((N : ℝ) * (t : ℝ) - (k.val : ℝ))) * givensStepProd hs k.val k.isLt.le :=
      ((continuous_givensRot hs _).comp
        (continuous_const.mul
          ((continuous_const.mul continuous_subtypeVal).sub continuous_const))).mul
        continuous_const
    exact hc.continuousOn.congr fun t ht ↦ givensTrackPath_eq_on hN hs k.isLt ht.1 ht.2

/-- Inductive action of `givensStepProd hs k` on the diagonal sum `∑ i, x i * p i`:
slot `0` receives `x k`, slots `1..k` receive `x 0..x (k-1)`, slots `k+1..N` stay `x (k+1)..x N`. -/
lemma givensStepProd_conj {N : ℕ} {s : Fin (N + 1) → D} (hs : IsOrthoIsometries s)
    (x : Fin (N + 1) → D)
    (hcomm : ∀ i j : Fin (N + 1), Commute (x i) (s j) ∧ Commute (x i) (star (s j))) :
    ∀ (k : ℕ) (hk : k ≤ N),
      (givensStepProd hs k hk : D) * (∑ i : Fin (N + 1), x i * (s i * star (s i))) *
          star (givensStepProd hs k hk : D) =
        x ⟨k, Nat.lt_succ_of_le hk⟩ * (s 0 * star (s 0)) +
        ∑ j : Fin N,
          (if j.val < k then x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ else x j.succ) *
            (s j.succ * star (s j.succ)) := by
  intro k
  induction k with
  | zero =>
    intro hk
    simp [givensStepProd, Fin.sum_univ_succ]
  | succ k ih =>
    intro hk
    have hk' : k ≤ N := Nat.le_of_succ_le hk
    let R := givensRot hs (Fin.succ_ne_zero ⟨k, hk⟩).symm (Real.pi / 2)
    have hstep : (givensStepProd hs (k + 1) hk : D) =
        (R : D) * (givensStepProd hs k hk' : D) := rfl
    rw [hstep, star_mul]
    calc (R : D) * (givensStepProd hs k hk' : D) *
            (∑ i : Fin (N + 1), x i * (s i * star (s i))) *
            (star (givensStepProd hs k hk' : D) * star (R : D))
        = (R : D) * ((givensStepProd hs k hk' : D) *
            (∑ i : Fin (N + 1), x i * (s i * star (s i))) *
            star (givensStepProd hs k hk' : D)) * star (R : D) := by noncomm_ring
      _ = (R : D) * (x ⟨k, Nat.lt_succ_of_le hk'⟩ * (s 0 * star (s 0)) +
            ∑ j : Fin N,
              (if j.val < k then x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ else x j.succ) *
                (s j.succ * star (s j.succ))) * star (R : D) := by rw [ih hk']
      _ = _ := by
        let kFin : Fin N := ⟨k, hk⟩
        have hsplit : ∑ j : Fin N,
            (if j.val < k then x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ else x j.succ) *
              (s j.succ * star (s j.succ)) =
            x kFin.succ * (s kFin.succ * star (s kFin.succ)) +
            ∑ j ∈ Finset.univ.erase kFin,
              (if j.val < k then x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ else x j.succ) *
                (s j.succ * star (s j.succ)) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ kFin)]
          simp [kFin]
        rw [hsplit]
        have hreassoc : x ⟨k, Nat.lt_succ_of_le hk'⟩ * (s 0 * star (s 0)) +
            (x kFin.succ * (s kFin.succ * star (s kFin.succ)) +
              ∑ j ∈ Finset.univ.erase kFin,
                (if j.val < k then x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ else x j.succ) *
                  (s j.succ * star (s j.succ))) =
            (x ⟨k, Nat.lt_succ_of_le hk'⟩ * (s 0 * star (s 0)) +
              x kFin.succ * (s kFin.succ * star (s kFin.succ))) +
            ∑ j ∈ Finset.univ.erase kFin,
              (if j.val < k then x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ else x j.succ) *
                (s j.succ * star (s j.succ)) := by abel
        rw [hreassoc, mul_add, add_mul]
        let kIdx : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hk'⟩
        have hswap := givensRot_conj_two_pi_div_two hs (Fin.succ_ne_zero kFin).symm
          (xa := x kIdx) (xb := x kFin.succ)
          ⟨(hcomm kIdx 0).1, (hcomm kIdx 0).2, (hcomm kIdx kFin.succ).1, (hcomm kIdx kFin.succ).2⟩
          ⟨(hcomm kFin.succ 0).1, (hcomm kFin.succ 0).2,
            (hcomm kFin.succ kFin.succ).1, (hcomm kFin.succ kFin.succ).2⟩
        change (R : D) * _ * star (R : D) + (R : D) * _ * star (R : D) = _
        rw [hswap]
        have hfix : (R : D) * (∑ j ∈ Finset.univ.erase kFin,
            (if j.val < k then x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ else x j.succ) *
              (s j.succ * star (s j.succ))) * star (R : D) =
            ∑ j ∈ Finset.univ.erase kFin,
              (if j.val < k then x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ else x j.succ) *
                (s j.succ * star (s j.succ)) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjk : j ≠ kFin := Finset.ne_of_mem_erase hj
          have hne0 : (0 : Fin (N + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
          have hnek : kFin.succ ≠ j.succ := fun h ↦ hjk (Fin.succ_injective _ h).symm
          have hcomm_y : ∀ r : Fin (N + 1),
              Commute (if j.val < k then x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ else x j.succ)
                (s r * star (s r)) := by
            intro r; split_ifs
            · exact (hcomm _ r).1.mul_right (hcomm _ r).2
            · exact (hcomm _ r).1.mul_right (hcomm _ r).2
          have hl0 : (s 0 * star (s 0)) *
              ((if j.val < k then x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ else x j.succ) *
                (s j.succ * star (s j.succ))) = 0 := by
            rw [← mul_assoc, (hcomm_y 0).symm.eq, mul_assoc, hs.proj_mul 0 j.succ,
              ite_eq_right hne0, mul_zero]
          have hlk : (s kFin.succ * star (s kFin.succ)) *
              ((if j.val < k then x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ else x j.succ) *
                (s j.succ * star (s j.succ))) = 0 := by
            rw [← mul_assoc, (hcomm_y kFin.succ).symm.eq, mul_assoc, hs.proj_mul kFin.succ j.succ,
              ite_eq_right hnek, mul_zero]
          have hr0 : ((if j.val < k then x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ else x j.succ) *
                (s j.succ * star (s j.succ))) * (s 0 * star (s 0)) = 0 := by
            rw [mul_assoc, hs.proj_mul j.succ 0, ite_eq_right hne0.symm, mul_zero]
          have hrk : ((if j.val < k then x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ else x j.succ) *
                (s j.succ * star (s j.succ))) * (s kFin.succ * star (s kFin.succ)) = 0 := by
            rw [mul_assoc, hs.proj_mul j.succ kFin.succ, ite_eq_right hnek.symm, mul_zero]
          rw [givensRot_mul_of_ortho hs (Fin.succ_ne_zero kFin).symm (Real.pi / 2) hl0 hlk,
            mul_givensRot_star_of_ortho hs (Fin.succ_ne_zero kFin).symm (Real.pi / 2) hr0 hrk]
        rw [hfix]
        have hrhs : ∑ j : Fin N,
            (if j.val < k + 1 then x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ else x j.succ) *
              (s j.succ * star (s j.succ)) =
            x ⟨k, Nat.lt_succ_of_le hk'⟩ * (s kFin.succ * star (s kFin.succ)) +
            ∑ j ∈ Finset.univ.erase kFin,
              (if j.val < k then x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ else x j.succ) *
                (s j.succ * star (s j.succ)) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ kFin)]
          congr 1
          · simp [kFin]
          · refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjk : j.val ≠ k := fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext h)
            have hiff : (j.val < k + 1) ↔ (j.val < k) := by omega
            simp only [hiff]
        rw [hrhs]
        have hksucc : kFin.succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
        rw [hksucc]
        abel

/-- **Main Givens Tracking Estimate (uniform error `≤ 2 δ`, independent of `N`)**:
If `x : I → D` commutes with all `s i` and `star (s i)`, and satisfies `‖x t - x t'‖ ≤ δ`
whenever `|N * t - N * t'| ≤ 1`, then for `X₀ := ∑ i, x (i / N) * (s i * star (s i))` and
`X t := x t * (s 0 * star (s 0)) + ∑ j : Fin N, x ((j + 1) / N) * (s j.succ * star (s j.succ))`,
we have `‖W t * X₀ * star (W t) - X t‖ ≤ 2 * δ` for all `t : I`. -/
theorem norm_givensTrackPath_conj_sub [PartialOrder D] [StarOrderedRing D]
    {N : ℕ} (hN : 0 < N) {s : Fin (N + 1) → D}
    (hs : IsOrthoIsometries s) (x : I → D)
    (hcomm : ∀ (t : I) (j : Fin (N + 1)), Commute (x t) (s j) ∧ Commute (x t) (star (s j)))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hosc : ∀ t₁ t₂ : I, |(N : ℝ) * (t₁ : ℝ) - (N : ℝ) * (t₂ : ℝ)| ≤ 1 → ‖x t₁ - x t₂‖ ≤ δ)
    (t : I) :
    let grid : Fin (N + 1) → I := fun i ↦
      ⟨(i.val : ℝ) / (N : ℝ), by positivity,
        div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ i.isLt) (Nat.cast_nonneg N)⟩
    ‖(givensTrackPath hN hs t : D) *
        (∑ i : Fin (N + 1), x (grid i) * (s i * star (s i))) *
        star (givensTrackPath hN hs t : D) -
      (x t * (s 0 * star (s 0)) +
        ∑ j : Fin N, x (grid j.succ) * (s j.succ * star (s j.succ)))‖ ≤ 2 * δ := by
  intro grid
  -- Locate subinterval `k < N` with `k ≤ N * t ≤ k + 1`
  obtain ⟨k, hk, ht1, ht2⟩ : ∃ k : ℕ, ∃ _ : k < N,
      (k : ℝ) ≤ (N : ℝ) * (t : ℝ) ∧ (N : ℝ) * (t : ℝ) ≤ (k : ℝ) + 1 := by
    have hNt_nn : 0 ≤ (N : ℝ) * (t : ℝ) := mul_nonneg (Nat.cast_nonneg N) t.property.1
    by_cases h1 : (t : ℝ) = 1
    · refine ⟨N - 1, Nat.sub_lt hN zero_lt_one, ?_, ?_⟩
      · have hsub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          rw [Nat.cast_sub (Nat.one_le_of_lt hN)]; simp
        rw [h1, mul_one, hsub]; linarith
      · have hsub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          rw [Nat.cast_sub (Nat.one_le_of_lt hN)]; simp
        rw [h1, mul_one, hsub]; linarith
    · have ht_lt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 h1
      let k := Nat.floor ((N : ℝ) * (t : ℝ))
      have hk : k < N := (Nat.floor_lt hNt_nn).mpr
        (mul_lt_of_lt_one_right (Nat.cast_pos.mpr hN) ht_lt)
      exact ⟨k, hk, Nat.floor_le hNt_nn, (Nat.lt_floor_add_one _).le⟩
  let kFin : Fin N := ⟨k, hk⟩
  let α : ℝ := (Real.pi / 2) * ((N : ℝ) * (t : ℝ) - (k : ℝ))
  let R := givensRot hs (Fin.succ_ne_zero kFin).symm α
  rw [givensTrackPath_eq_on hN hs hk ht1 ht2]
  have hstep_conj := givensStepProd_conj hs (fun i ↦ x (grid i))
    (fun i j ↦ hcomm (grid i) j) k hk.le
  simp only [Submonoid.coe_mul, star_mul]
  have hrew : (R : D) * (givensStepProd hs k hk.le : D) *
      (∑ i : Fin (N + 1), x (grid i) * (s i * star (s i))) *
      (star (givensStepProd hs k hk.le : D) * star (R : D)) =
      (R : D) * (x (grid ⟨k, Nat.lt_succ_of_le hk.le⟩) * (s 0 * star (s 0)) +
        ∑ j : Fin N,
          (if j.val < k then x (grid ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) else x (grid j.succ)) *
            (s j.succ * star (s j.succ))) * star (R : D) := by
    calc (R : D) * (givensStepProd hs k hk.le : D) *
          (∑ i : Fin (N + 1), x (grid i) * (s i * star (s i))) *
          (star (givensStepProd hs k hk.le : D) * star (R : D))
        = (R : D) * ((givensStepProd hs k hk.le : D) *
            (∑ i : Fin (N + 1), x (grid i) * (s i * star (s i))) *
            star (givensStepProd hs k hk.le : D)) * star (R : D) := by noncomm_ring
      _ = _ := by rw [hstep_conj]
  rw [hrew]
  -- Split off `kFin` from `Fin N`, isolate orthogonal blocks `p_0 + p_{k+1}` and `p_j` (`j ≠ k`)
  let y_rest : Fin N → D := fun j ↦
    (if j.val < k then x (grid ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) else x (grid j.succ))
  have hsplit_lhs : ∑ j : Fin N, y_rest j * (s j.succ * star (s j.succ)) =
      x (grid kFin.succ) * (s kFin.succ * star (s kFin.succ)) +
      ∑ j ∈ Finset.univ.erase kFin, y_rest j * (s j.succ * star (s j.succ)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ kFin)]
    simp [y_rest, kFin]
  have hsplit_rhs : ∑ j : Fin N, x (grid j.succ) * (s j.succ * star (s j.succ)) =
      x (grid kFin.succ) * (s kFin.succ * star (s kFin.succ)) +
      ∑ j ∈ Finset.univ.erase kFin, x (grid j.succ) * (s j.succ * star (s j.succ)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ kFin)]
  have hfix : (R : D) * (∑ j ∈ Finset.univ.erase kFin, y_rest j * (s j.succ * star (s j.succ))) *
      star (R : D) =
      ∑ j ∈ Finset.univ.erase kFin, y_rest j * (s j.succ * star (s j.succ)) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≠ kFin := Finset.ne_of_mem_erase hj
    have hne0 : (0 : Fin (N + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
    have hnek : kFin.succ ≠ j.succ := fun h ↦ hjk (Fin.succ_injective _ h).symm
    have hcy : ∀ r : Fin (N + 1), Commute (y_rest j) (s r * star (s r)) := by
      intro r; dsimp [y_rest]; split_ifs
      · exact (hcomm _ r).1.mul_right (hcomm _ r).2
      · exact (hcomm _ r).1.mul_right (hcomm _ r).2
    have hl0 : (s 0 * star (s 0)) * (y_rest j * (s j.succ * star (s j.succ))) = 0 := by
      rw [← mul_assoc, (hcy 0).symm.eq, mul_assoc, hs.proj_mul 0 j.succ,
        ite_eq_right hne0, mul_zero]
    have hlk : (s kFin.succ * star (s kFin.succ)) *
        (y_rest j * (s j.succ * star (s j.succ))) = 0 := by
      rw [← mul_assoc, (hcy kFin.succ).symm.eq, mul_assoc, hs.proj_mul kFin.succ j.succ,
        ite_eq_right hnek, mul_zero]
    have hr0 : (y_rest j * (s j.succ * star (s j.succ))) * (s 0 * star (s 0)) = 0 := by
      rw [mul_assoc, hs.proj_mul j.succ 0, ite_eq_right hne0.symm, mul_zero]
    have hrk : (y_rest j * (s j.succ * star (s j.succ))) *
        (s kFin.succ * star (s kFin.succ)) = 0 := by
      rw [mul_assoc, hs.proj_mul j.succ kFin.succ, ite_eq_right hnek.symm, mul_zero]
    rw [givensRot_mul_of_ortho hs (Fin.succ_ne_zero kFin).symm α hl0 hlk,
      mul_givensRot_star_of_ortho hs (Fin.succ_ne_zero kFin).symm α hr0 hrk]
  -- Assemble the orthogonal block decomposition indexed by `Option (Fin N)`
  -- (`none` = the 2-plane `p_0 + p_{k+1}`, `some j` for `j ≠ kFin` = slot `p_{j+1}`)
  let blkProj : Option (Fin N) → D
    | none => s 0 * star (s 0) + s kFin.succ * star (s kFin.succ)
    | some j => s j.succ * star (s j.succ)
  let blkDiff : Option (Fin N) → D
    | none => (R : D) * (x (grid ⟨k, Nat.lt_succ_of_le hk.le⟩) * (s 0 * star (s 0)) +
          x (grid kFin.succ) * (s kFin.succ * star (s kFin.succ))) * star (R : D) -
        (x t * (s 0 * star (s 0)) + x (grid kFin.succ) * (s kFin.succ * star (s kFin.succ)))
    | some j => (y_rest j - x (grid j.succ)) * (s j.succ * star (s j.succ))
  let idxSet : Finset (Option (Fin N)) :=
    insert none ((Finset.univ.erase kFin).image some)
  have hsum_eq : (R : D) * (x (grid ⟨k, Nat.lt_succ_of_le hk.le⟩) * (s 0 * star (s 0)) +
        ∑ j : Fin N, y_rest j * (s j.succ * star (s j.succ))) * star (R : D) -
      (x t * (s 0 * star (s 0)) + ∑ j : Fin N, x (grid j.succ) * (s j.succ * star (s j.succ))) =
      ∑ o ∈ idxSet, blkDiff o := by
    rw [hsplit_lhs, hsplit_rhs]
    have hl : (R : D) * (x (grid ⟨k, Nat.lt_succ_of_le hk.le⟩) * (s 0 * star (s 0)) +
        (x (grid kFin.succ) * (s kFin.succ * star (s kFin.succ)) +
          ∑ j ∈ Finset.univ.erase kFin, y_rest j * (s j.succ * star (s j.succ)))) * star (R : D) =
        (R : D) * (x (grid ⟨k, Nat.lt_succ_of_le hk.le⟩) * (s 0 * star (s 0)) +
          x (grid kFin.succ) * (s kFin.succ * star (s kFin.succ))) * star (R : D) +
        ∑ j ∈ Finset.univ.erase kFin, y_rest j * (s j.succ * star (s j.succ)) := by
      have h1 : x (grid ⟨k, Nat.lt_succ_of_le hk.le⟩) * (s 0 * star (s 0)) +
          (x (grid kFin.succ) * (s kFin.succ * star (s kFin.succ)) +
            ∑ j ∈ Finset.univ.erase kFin, y_rest j * (s j.succ * star (s j.succ))) =
          (x (grid ⟨k, Nat.lt_succ_of_le hk.le⟩) * (s 0 * star (s 0)) +
            x (grid kFin.succ) * (s kFin.succ * star (s kFin.succ))) +
          ∑ j ∈ Finset.univ.erase kFin, y_rest j * (s j.succ * star (s j.succ)) := by abel
      rw [h1, mul_add, add_mul, hfix]
    rw [hl]
    have hnone_not_mem : (none : Option (Fin N)) ∉ (Finset.univ.erase kFin).image some := by
      simp
    rw [Finset.sum_insert hnone_not_mem,
      Finset.sum_image (by intro _ _ _ _ h; exact Option.some_injective _ h)]
    have hsub_sum : ∑ j ∈ Finset.univ.erase kFin, y_rest j * (s j.succ * star (s j.succ)) -
        ∑ j ∈ Finset.univ.erase kFin, x (grid j.succ) * (s j.succ * star (s j.succ)) =
        ∑ j ∈ Finset.univ.erase kFin, blkDiff (some j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [blkDiff, sub_mul]
    calc (R : D) * (x (grid ⟨k, Nat.lt_succ_of_le hk.le⟩) * (s 0 * star (s 0)) +
            x (grid kFin.succ) * (s kFin.succ * star (s kFin.succ))) * star (R : D) +
          ∑ j ∈ Finset.univ.erase kFin, y_rest j * (s j.succ * star (s j.succ)) -
          (x t * (s 0 * star (s 0)) +
            (x (grid kFin.succ) * (s kFin.succ * star (s kFin.succ)) +
              ∑ j ∈ Finset.univ.erase kFin, x (grid j.succ) * (s j.succ * star (s j.succ))))
        = blkDiff none +
          (∑ j ∈ Finset.univ.erase kFin, y_rest j * (s j.succ * star (s j.succ)) -
            ∑ j ∈ Finset.univ.erase kFin, x (grid j.succ) * (s j.succ * star (s j.succ))) := by
            dsimp [blkDiff]; abel
      _ = blkDiff none + ∑ j ∈ Finset.univ.erase kFin, blkDiff (some j) := by rw [hsub_sum]
  rw [hsum_eq]
  refine norm_sum_orthogonal_corners idxSet blkProj blkDiff ?_ ?_ ?_ (by linarith) ?_
  · intro o _
    cases o with
    | none => exact (hs.proj_sa 0).add (hs.proj_sa kFin.succ)
    | some j => exact hs.proj_sa j.succ
  · intro o₁ ho₁ o₂ ho₂
    cases o₁ with
    | none =>
      cases o₂ with
      | none =>
        simp only [blkProj, ↓reduceIte, add_mul, mul_add]
        rw [hs.proj_mul 0 0, hs.proj_mul 0 kFin.succ, hs.proj_mul kFin.succ 0,
          hs.proj_mul kFin.succ kFin.succ, ite_eq_left rfl,
          ite_eq_right (Fin.succ_ne_zero kFin).symm,
          ite_eq_right (Fin.succ_ne_zero kFin), ite_eq_left rfl]
        abel
      | some j₂ =>
        have hj₂ : j₂ ≠ kFin := by
          simp only [idxSet, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
            Finset.mem_univ, and_true, reduceCtorEq, false_or] at ho₂
          rcases ho₂ with ⟨j', hj', hjeq⟩
          exact (Option.some_injective _ hjeq) ▸ hj'
        simp only [blkProj, reduceCtorEq, ↓reduceIte, add_mul]
        rw [hs.proj_mul 0 j₂.succ, hs.proj_mul kFin.succ j₂.succ,
          ite_eq_right (Fin.succ_ne_zero j₂).symm,
          ite_eq_right (fun h ↦ hj₂ (Fin.succ_injective _ h).symm), add_zero]
    | some j₁ =>
      have hj₁ : j₁ ≠ kFin := by
        simp only [idxSet, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
          Finset.mem_univ, and_true, reduceCtorEq, false_or] at ho₁
        rcases ho₁ with ⟨j', hj', hjeq⟩
        exact (Option.some_injective _ hjeq) ▸ hj'
      cases o₂ with
      | none =>
        simp only [blkProj, reduceCtorEq, ↓reduceIte, mul_add]
        rw [hs.proj_mul j₁.succ 0, hs.proj_mul j₁.succ kFin.succ,
          ite_eq_right (Fin.succ_ne_zero j₁),
          ite_eq_right (fun h ↦ hj₁ (Fin.succ_injective _ h)), add_zero]
      | some j₂ =>
        simp only [blkProj, Option.some.injEq]
        rw [hs.proj_mul j₁.succ j₂.succ]
        by_cases h12 : j₁ = j₂
        · subst h12; simp
        · simp [h12]
  · intro o _
    cases o with
    | none =>
      let p0 := s 0 * star (s 0)
      let pk := s kFin.succ * star (s kFin.succ)
      let p0k := p0 + pk
      have hp0_mul : p0k * p0 = p0 := by
        simp [p0k, p0, pk, add_mul, hs.proj_mul 0 0, hs.proj_mul kFin.succ 0,
          Fin.succ_ne_zero kFin]
      have hpk_mul : p0k * pk = pk := by
        simp [p0k, p0, pk, add_mul, hs.proj_mul 0 kFin.succ, hs.proj_mul kFin.succ kFin.succ,
          (Fin.succ_ne_zero kFin).symm]
      have hp0_rmul : p0 * p0k = p0 := by
        simp [p0k, p0, pk, mul_add, hs.proj_mul 0 0, hs.proj_mul 0 kFin.succ,
          (Fin.succ_ne_zero kFin).symm]
      have hpk_rmul : pk * p0k = pk := by
        simp [p0k, p0, pk, mul_add, hs.proj_mul kFin.succ 0, hs.proj_mul kFin.succ kFin.succ,
          Fin.succ_ne_zero kFin]
      have hR_comm : p0k * (R : D) = (R : D) * p0k := by
        have hpa_eab : p0 * (s 0 * star (s kFin.succ)) = s 0 * star (s kFin.succ) := by
          calc p0 * (s 0 * star (s kFin.succ))
              = s 0 * (star (s 0) * s 0) * star (s kFin.succ) := by simp [p0, mul_assoc]
            _ = s 0 * star (s kFin.succ) := by rw [hs 0 0, ite_eq_left rfl]; simp
        have hpk_eab : pk * (s 0 * star (s kFin.succ)) = 0 := by
          calc pk * (s 0 * star (s kFin.succ))
              = s kFin.succ * (star (s kFin.succ) * s 0) * star (s kFin.succ) := by
                simp [pk, mul_assoc]
            _ = 0 := by rw [hs kFin.succ 0, ite_eq_right (Fin.succ_ne_zero kFin)]; simp
        have hpa_eba : p0 * (s kFin.succ * star (s 0)) = 0 := by
          calc p0 * (s kFin.succ * star (s 0))
              = s 0 * (star (s 0) * s kFin.succ) * star (s 0) := by simp [p0, mul_assoc]
            _ = 0 := by rw [hs 0 kFin.succ, ite_eq_right (Fin.succ_ne_zero kFin).symm]; simp
        have hpk_eba : pk * (s kFin.succ * star (s 0)) = s kFin.succ * star (s 0) := by
          calc pk * (s kFin.succ * star (s 0))
              = s kFin.succ * (star (s kFin.succ) * s kFin.succ) * star (s 0) := by
                simp [pk, mul_assoc]
            _ = s kFin.succ * star (s 0) := by rw [hs kFin.succ kFin.succ, ite_eq_left rfl]; simp
        have heab_pa : (s 0 * star (s kFin.succ)) * p0 = 0 := by
          calc (s 0 * star (s kFin.succ)) * p0
              = s 0 * (star (s kFin.succ) * s 0) * star (s 0) := by simp [p0, mul_assoc]
            _ = 0 := by rw [hs kFin.succ 0, ite_eq_right (Fin.succ_ne_zero kFin)]; simp
        have heab_pk : (s 0 * star (s kFin.succ)) * pk = s 0 * star (s kFin.succ) := by
          calc (s 0 * star (s kFin.succ)) * pk
              = s 0 * (star (s kFin.succ) * s kFin.succ) * star (s kFin.succ) := by
                simp [pk, mul_assoc]
            _ = s 0 * star (s kFin.succ) := by rw [hs kFin.succ kFin.succ, ite_eq_left rfl]; simp
        have heba_pa : (s kFin.succ * star (s 0)) * p0 = s kFin.succ * star (s 0) := by
          calc (s kFin.succ * star (s 0)) * p0
              = s kFin.succ * (star (s 0) * s 0) * star (s 0) := by simp [p0, mul_assoc]
            _ = s kFin.succ * star (s 0) := by rw [hs 0 0, ite_eq_left rfl]; simp
        have heba_pk : (s kFin.succ * star (s 0)) * pk = 0 := by
          calc (s kFin.succ * star (s 0)) * pk
              = s kFin.succ * (star (s 0) * s kFin.succ) * star (s kFin.succ) := by
                simp [pk, mul_assoc]
            _ = 0 := by rw [hs 0 kFin.succ, ite_eq_right (Fin.succ_ne_zero kFin).symm]; simp
        change p0k * ((1 - p0 - pk) + Real.cos α • (p0 + pk) +
            Real.sin α • (s 0 * star (s kFin.succ) - s kFin.succ * star (s 0))) =
          ((1 - p0 - pk) + Real.cos α • (p0 + pk) +
            Real.sin α • (s 0 * star (s kFin.succ) - s kFin.succ * star (s 0))) * p0k
        have h1 : p0k * (1 - p0 - pk) = 0 := by
          rw [mul_sub, mul_sub, mul_one, hp0_mul, hpk_mul]; dsimp [p0k]; abel
        have h2 : (1 - p0 - pk) * p0k = 0 := by
          rw [sub_mul, sub_mul, one_mul, hp0_rmul, hpk_rmul]; dsimp [p0k]; abel
        have h3 : p0k * (s 0 * star (s kFin.succ) - s kFin.succ * star (s 0)) =
            s 0 * star (s kFin.succ) - s kFin.succ * star (s 0) := by
          dsimp [p0k]; simp only [add_mul, mul_sub, hpa_eab, hpk_eab, hpa_eba, hpk_eba]; abel
        have h4 : (s 0 * star (s kFin.succ) - s kFin.succ * star (s 0)) * p0k =
            s 0 * star (s kFin.succ) - s kFin.succ * star (s 0) := by
          dsimp [p0k]; simp only [mul_add, sub_mul, heab_pa, heab_pk, heba_pa, heba_pk]; abel
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h1, h2, h3, h4,
          hp0_mul, hpk_mul, hp0_rmul, hpk_rmul]
      have hRs_comm : star (R : D) * p0k = p0k * star (R : D) := by
        have h := congrArg star hR_comm
        have hp0k_sa : star p0k = p0k := ((hs.proj_sa 0).add (hs.proj_sa kFin.succ)).star_eq
        simpa [star_mul, hp0k_sa] using h
      have hcomm_p0k : ∀ u : I, p0k * x u = x u * p0k := by
        intro u
        have h0 : p0 * x u = x u * p0 := ((hcomm u 0).1.mul_right (hcomm u 0).2).symm
        have hk' : pk * x u = x u * pk :=
          ((hcomm u kFin.succ).1.mul_right (hcomm u kFin.succ).2).symm
        dsimp [p0k]; rw [add_mul, mul_add, h0, hk']
      have hinner : ∀ u v : I, p0k * (x u * p0 + x v * pk) * p0k = x u * p0 + x v * pk := by
        intro u v
        calc p0k * (x u * p0 + x v * pk) * p0k
            = (p0k * x u * p0 + p0k * x v * pk) * p0k := by noncomm_ring
          _ = (x u * (p0k * p0) + x v * (p0k * pk)) * p0k := by
              rw [hcomm_p0k u, hcomm_p0k v]; noncomm_ring
          _ = x u * (p0 * p0k) + x v * (pk * p0k) := by
              rw [hp0_mul, hpk_mul]; noncomm_ring
          _ = x u * p0 + x v * pk := by rw [hp0_rmul, hpk_rmul]
      change p0k * ((R : D) * (x (grid ⟨k, Nat.lt_succ_of_le hk.le⟩) * p0 +
          x (grid kFin.succ) * pk) * star (R : D) - (x t * p0 + x (grid kFin.succ) * pk)) * p0k = _
      rw [mul_sub, sub_mul]
      congr 1
      · calc p0k * ((R : D) * (x (grid ⟨k, Nat.lt_succ_of_le hk.le⟩) * p0 +
                x (grid kFin.succ) * pk) * star (R : D)) * p0k
            = (p0k * (R : D)) * (x (grid ⟨k, Nat.lt_succ_of_le hk.le⟩) * p0 +
                x (grid kFin.succ) * pk) * (star (R : D) * p0k) := by noncomm_ring
          _ = (R : D) * (p0k * (x (grid ⟨k, Nat.lt_succ_of_le hk.le⟩) * p0 +
                x (grid kFin.succ) * pk) * p0k) * star (R : D) := by
              rw [hR_comm, hRs_comm]; noncomm_ring
          _ = _ := by rw [hinner]
      · exact hinner t (grid kFin.succ)
    | some j =>
      have hcy : Commute (y_rest j - x (grid j.succ)) (s j.succ * star (s j.succ)) := by
        dsimp [y_rest]
        split_ifs
        · exact ((hcomm _ j.succ).1.sub_left (hcomm _ j.succ).1).mul_right
            ((hcomm _ j.succ).2.sub_left (hcomm _ j.succ).2)
        · exact ((hcomm _ j.succ).1.sub_left (hcomm _ j.succ).1).mul_right
            ((hcomm _ j.succ).2.sub_left (hcomm _ j.succ).2)
      have hpj2 : (s j.succ * star (s j.succ)) * (s j.succ * star (s j.succ)) =
          s j.succ * star (s j.succ) := by simpa using hs.proj_mul j.succ j.succ
      let pj := s j.succ * star (s j.succ)
      calc pj * ((y_rest j - x (grid j.succ)) * pj) * pj
          = (pj * (y_rest j - x (grid j.succ))) * (pj * pj) := by noncomm_ring
        _ = ((y_rest j - x (grid j.succ)) * pj) * pj := by rw [hcy.symm.eq, hpj2]
        _ = (y_rest j - x (grid j.succ)) * (pj * pj) := by noncomm_ring
        _ = (y_rest j - x (grid j.succ)) * pj := by rw [hpj2]
  · intro o ho
    cases o with
    | none =>
      -- Norm on `p_0 + p_{k+1}` is `≤ ‖x(k+1/N) - x(k/N)‖ + ‖x(k/N) - x(t)‖ ≤ 2 δ`
      let xk := x (grid ⟨k, Nat.lt_succ_of_le hk.le⟩)
      let xk1 := x (grid kFin.succ)
      have h1 : ‖(R : D) * (xk * (s 0 * star (s 0)) + xk1 * (s kFin.succ * star (s kFin.succ))) *
            star (R : D) -
          (xk * (s 0 * star (s 0)) + xk1 * (s kFin.succ * star (s kFin.succ)))‖ ≤ ‖xk1 - xk‖ :=
        norm_givensRot_conj_two_sub hs (Fin.succ_ne_zero kFin).symm α
          ⟨(hcomm _ 0).1, (hcomm _ 0).2, (hcomm _ kFin.succ).1, (hcomm _ kFin.succ).2⟩
          ⟨(hcomm _ 0).1, (hcomm _ 0).2, (hcomm _ kFin.succ).1, (hcomm _ kFin.succ).2⟩
      have hosc1 : ‖xk1 - xk‖ ≤ δ := by
        apply hosc
        have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
        change |(N : ℝ) * (((k + 1 : ℕ) : ℝ) / (N : ℝ)) - (N : ℝ) * ((k : ℝ) / (N : ℝ))| ≤ 1
        rw [mul_div_cancel₀ _ hNne, mul_div_cancel₀ _ hNne]
        push_cast; norm_num
      have h2 : ‖(xk * (s 0 * star (s 0)) + xk1 * (s kFin.succ * star (s kFin.succ))) -
          (x t * (s 0 * star (s 0)) + xk1 * (s kFin.succ * star (s kFin.succ)))‖ ≤ δ := by
        have heq : (xk * (s 0 * star (s 0)) + xk1 * (s kFin.succ * star (s kFin.succ))) -
            (x t * (s 0 * star (s 0)) + xk1 * (s kFin.succ * star (s kFin.succ))) =
            (xk - x t) * (s 0 * star (s 0)) := by noncomm_ring
        rw [heq]
        have hosc2 : ‖xk - x t‖ ≤ δ := by
          apply hosc
          have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
          change |(N : ℝ) * ((k : ℝ) / (N : ℝ)) - (N : ℝ) * (t : ℝ)| ≤ 1
          rw [mul_div_cancel₀ _ hNne, abs_le]
          constructor <;> linarith
        exact (norm_mul_le _ _).trans
          ((mul_le_mul hosc2 (hs.norm_proj_le 0) (norm_nonneg _) hδ).trans_eq (mul_one _))
      have htri : ‖blkDiff none‖ ≤
          ‖(R : D) * (xk * (s 0 * star (s 0)) + xk1 * (s kFin.succ * star (s kFin.succ))) *
              star (R : D) -
            (xk * (s 0 * star (s 0)) + xk1 * (s kFin.succ * star (s kFin.succ)))‖ +
          ‖(xk * (s 0 * star (s 0)) + xk1 * (s kFin.succ * star (s kFin.succ))) -
            (x t * (s 0 * star (s 0)) + xk1 * (s kFin.succ * star (s kFin.succ)))‖ := by
        have heq : blkDiff none =
            ((R : D) * (xk * (s 0 * star (s 0)) + xk1 * (s kFin.succ * star (s kFin.succ))) *
                star (R : D) -
              (xk * (s 0 * star (s 0)) + xk1 * (s kFin.succ * star (s kFin.succ)))) +
            ((xk * (s 0 * star (s 0)) + xk1 * (s kFin.succ * star (s kFin.succ))) -
              (x t * (s 0 * star (s 0)) + xk1 * (s kFin.succ * star (s kFin.succ)))) := by
          dsimp [blkDiff, xk, xk1]; abel
        rw [heq]; exact norm_add_le _ _
      linarith
    | some j =>
      change ‖(y_rest j - x (grid j.succ)) * (s j.succ * star (s j.succ))‖ ≤ 2 * δ
      have hdiff_le : ‖y_rest j - x (grid j.succ)‖ ≤ δ := by
        dsimp [y_rest]
        split_ifs with hjk
        · apply hosc
          have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
          change |(N : ℝ) * ((j.val : ℝ) / (N : ℝ)) - (N : ℝ) * (((j.val +
              1 : ℕ) : ℝ) / (N : ℝ))| ≤ 1
          rw [mul_div_cancel₀ _ hNne, mul_div_cancel₀ _ hNne]
          push_cast; norm_num
        · simp [hδ]
      calc ‖(y_rest j - x (grid j.succ)) * (s j.succ * star (s j.succ))‖
          ≤ ‖y_rest j - x (grid j.succ)‖ * ‖s j.succ * star (s j.succ)‖ := norm_mul_le _ _
        _ ≤ δ * 1 := mul_le_mul hdiff_le (hs.norm_proj_le j.succ) (norm_nonneg _) hδ
        _ ≤ 2 * δ := by linarith

end GivensTracking

end CStarAlgebra
