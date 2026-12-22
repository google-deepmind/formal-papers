module

public import PaperLib.RingTheory.HabiroRing.QChuVandermonde

/-!
# Berkovich–Warnaar Positivity-Preserving Transformations

This module develops the three Berkovich–Warnaar positivity-preserving polynomial and semiring
transformation kernels $C_{L, k}(q)$, $W_{L, k}(q)$, and $O_{L, k}(q)$ together with their
universal polynomial lifts, fundamental $q$-binomial evaluation identities, linear-combination
transformation theorems, and coefficient-nonnegativity corollaries over ordered commutative rings.

## Main declarations

- `QAnalogue.cTransform`, `QAnalogue.wTransform`, `QAnalogue.oTransform`,
  `QAnalogue.polyCTransform`, `QAnalogue.polyWTransform`, `QAnalogue.polyOTransform`: the
  Berkovich–Warnaar $C$, $W$, and $O$ transformation kernels and their polynomial lifts in $R[X]$.
- `QAnalogue.sum_wTransform_mul_qBinomZ`, `QAnalogue.sum_oTransform_mul_qBinomZ`,
  `QAnalogue.sum_cTransform_mul_qBinomZ`: the three fundamental $q$-binomial transformation
  identities over any commutative semiring.
- `QAnalogue.sum_cTransform_mul_sum`, `QAnalogue.sum_wTransform_mul_sum`,
  `QAnalogue.sum_oTransform_mul_sum`: linear-combination transformation identities over any
  commutative semiring.
- `QAnalogue.hasNonnegCoeffs_polyCTransform`, `QAnalogue.hasNonnegCoeffs_polyWTransform`,
  `QAnalogue.hasNonnegCoeffs_polyOTransform`,
  `QAnalogue.hasNonnegCoeffs_sum_polyCTransform`,
  `QAnalogue.hasNonnegCoeffs_sum_polyWTransform`,
  `QAnalogue.hasNonnegCoeffs_sum_polyOTransform`: coefficient nonnegativity of the kernels and
  positivity preservation for admissible linear combinations.
- `QAnalogue.polyWTransform_two_one_eq`, `QAnalogue.polyOTransform_three_one_eq`: concrete positive
  evaluations of the transformation kernels.

## References

* Alexander Berkovich, *Bressoud's identities for even moduli. New companions and related
  positivity results*, arXiv:2111.13994 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace QAnalogue

section PositivityTransforms

section Defs
open scoped Polynomial

variable {A B : Type*} [CommSemiring A] [CommSemiring B]

/-- The Berkovich $C$-transformation kernel
$C_{L, k}(q) = \sum_{m = 0}^L q^{\binom{m + 1}{2} + \binom{m + k + 1}{2}}
  \binom{L}{m}_q \binom{L - m}{k}_q$. -/
def cTransform (q : A) (L k : ℕ) : A :=
  ∑ m ∈ Finset.range (L + 1),
    q ^ ((m + 1).choose 2 + (m + k + 1).choose 2) * qTrinomPair q L m k

/-- Explicit unfolding of `QAnalogue.cTransform`. -/
lemma cTransform_def (q : A) (L k : ℕ) :
    cTransform q L k =
      ∑ m ∈ Finset.range (L + 1),
        q ^ ((m + 1).choose 2 + (m + k + 1).choose 2) * qTrinomPair q L m k := rfl

/-- The Warnaar $W$-transformation kernel
$W_{L, k}(q) = \sum_{m = 0}^L q^{(m + k)^2 + k^2} \binom{L}{m}_q \binom{L - m}{2 k}_q$. -/
def wTransform (q : A) (L k : ℕ) : A :=
  ∑ m ∈ Finset.range (L + 1),
    q ^ ((m + k) ^ 2 + k ^ 2) * qTrinomPair q L m (2 * k)

/-- Explicit unfolding of `QAnalogue.wTransform`. -/
lemma wTransform_def (q : A) (L k : ℕ) :
    wTransform q L k =
      ∑ m ∈ Finset.range (L + 1),
        q ^ ((m + k) ^ 2 + k ^ 2) * qTrinomPair q L m (2 * k) := rfl

/-- The Berkovich–Warnaar odd transformation kernel
$O_{L, k}(q) = \sum_{m = 0}^L q^{2 T(m + k) + 2 T(k)} \binom{L}{m}_q \binom{L - m}{2 k + 1}_q$. -/
def oTransform (q : A) (L k : ℕ) : A :=
  ∑ m ∈ Finset.range (L + 1),
    q ^ ((m + k) * (m + k + 1) + k * (k + 1)) * qTrinomPair q L m (2 * k + 1)

/-- Explicit unfolding of `QAnalogue.oTransform`. -/
lemma oTransform_def (q : A) (L k : ℕ) :
    oTransform q L k =
      ∑ m ∈ Finset.range (L + 1),
        q ^ ((m + k) * (m + k + 1) + k * (k + 1)) * qTrinomPair q L m (2 * k + 1) := rfl

/-- Universal polynomial lift of `QAnalogue.cTransform` in $R[X]$. -/
noncomputable def polyCTransform (R : Type*) [CommSemiring R] (L k : ℕ) : R[X] :=
  cTransform (Polynomial.X : R[X]) L k

/-- Explicit unfolding of `QAnalogue.polyCTransform`. -/
lemma polyCTransform_def (R : Type*) [CommSemiring R] (L k : ℕ) :
    polyCTransform R L k = cTransform (Polynomial.X : R[X]) L k := rfl

/-- Universal polynomial lift of `QAnalogue.wTransform` in $R[X]$. -/
noncomputable def polyWTransform (R : Type*) [CommSemiring R] (L k : ℕ) : R[X] :=
  wTransform (Polynomial.X : R[X]) L k

/-- Explicit unfolding of `QAnalogue.polyWTransform`. -/
lemma polyWTransform_def (R : Type*) [CommSemiring R] (L k : ℕ) :
    polyWTransform R L k = wTransform (Polynomial.X : R[X]) L k := rfl

/-- Universal polynomial lift of `QAnalogue.oTransform` in $R[X]$. -/
noncomputable def polyOTransform (R : Type*) [CommSemiring R] (L k : ℕ) : R[X] :=
  oTransform (Polynomial.X : R[X]) L k

/-- Explicit unfolding of `QAnalogue.polyOTransform`. -/
lemma polyOTransform_def (R : Type*) [CommSemiring R] (L k : ℕ) :
    polyOTransform R L k = oTransform (Polynomial.X : R[X]) L k := rfl

/-- Vanishing $C_{L, k}(q) = 0$ for $L < k$. -/
@[simp, grind =] lemma cTransform_eq_zero_of_lt (q : A) {L k : ℕ} (h : L < k) :
    cTransform q L k = 0 := by
  rw [cTransform_def]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [qTrinomPair_def, qBinomZ_of_lt q (by omega : (L : ℤ) - (m : ℤ) < (k : ℤ)),
    mul_zero, mul_zero]

/-- Vanishing $W_{L, k}(q) = 0$ for $L < 2 k$. -/
@[simp, grind =] lemma wTransform_eq_zero_of_lt (q : A) {L k : ℕ} (h : L < 2 * k) :
    wTransform q L k = 0 := by
  rw [wTransform_def]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [qTrinomPair_def, qBinomZ_of_lt q (by omega : (L : ℤ) - (m : ℤ) < 2 * (k : ℤ)),
    mul_zero, mul_zero]

/-- Vanishing $O_{L, k}(q) = 0$ for $L < 2 k + 1$. -/
@[simp, grind =] lemma oTransform_eq_zero_of_lt (q : A) {L k : ℕ} (h : L < 2 * k + 1) :
    oTransform q L k = 0 := by
  rw [oTransform_def]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [qTrinomPair_def, qBinomZ_of_lt q (by omega : (L : ℤ) - (m : ℤ) < 2 * (k : ℤ) + 1),
    mul_zero, mul_zero]

/-- Base evaluation $C_{0, 0}(q) = 1$. -/
@[simp, grind =] lemma cTransform_zero_zero (q : A) : cTransform q 0 0 = 1 := by
  simp [cTransform_def, qTrinomPair_def]

/-- Base evaluation $W_{0, 0}(q) = 1$. -/
@[simp, grind =] lemma wTransform_zero_zero (q : A) : wTransform q 0 0 = 1 := by
  simp [wTransform_def, qTrinomPair_def]

/-- Base vanishing $O_{0, k}(q) = 0$. -/
@[grind =] lemma oTransform_zero_left (q : A) (k : ℕ) : oTransform q 0 k = 0 :=
  oTransform_eq_zero_of_lt q (by omega)

/-- Every ring homomorphism preserves `QAnalogue.cTransform`. -/
lemma map_cTransform (f : A →+* B) (q : A) (L k : ℕ) :
    f (cTransform q L k) = cTransform (f q) L k := by
  simp [cTransform_def, map_qTrinomPair]

/-- Every ring homomorphism preserves `QAnalogue.wTransform`. -/
lemma map_wTransform (f : A →+* B) (q : A) (L k : ℕ) :
    f (wTransform q L k) = wTransform (f q) L k := by
  simp [wTransform_def, map_qTrinomPair]

/-- Every ring homomorphism preserves `QAnalogue.oTransform`. -/
lemma map_oTransform (f : A →+* B) (q : A) (L k : ℕ) :
    f (oTransform q L k) = oTransform (f q) L k := by
  simp [oTransform_def, map_qTrinomPair]

/-- Evaluation of `QAnalogue.polyCTransform` at $q \in R$ recovers `QAnalogue.cTransform`. -/
@[simp, grind =] lemma eval_polyCTransform {R : Type*} [CommSemiring R] (q : R) (L k : ℕ) :
    (polyCTransform R L k).eval q = cTransform q L k := by
  simpa [polyCTransform_def] using
    map_cTransform (Polynomial.evalRingHom q) (Polynomial.X : R[X]) L k

/-- Evaluation of `QAnalogue.polyWTransform` at $q \in R$ recovers `QAnalogue.wTransform`. -/
@[simp, grind =] lemma eval_polyWTransform {R : Type*} [CommSemiring R] (q : R) (L k : ℕ) :
    (polyWTransform R L k).eval q = wTransform q L k := by
  simpa [polyWTransform_def] using
    map_wTransform (Polynomial.evalRingHom q) (Polynomial.X : R[X]) L k

/-- Evaluation of `QAnalogue.polyOTransform` at $q \in R$ recovers `QAnalogue.oTransform`. -/
@[simp, grind =] lemma eval_polyOTransform {R : Type*} [CommSemiring R] (q : R) (L k : ℕ) :
    (polyOTransform R L k).eval q = oTransform q L k := by
  simpa [polyOTransform_def] using
    map_oTransform (Polynomial.evalRingHom q) (Polynomial.X : R[X]) L k

/-- Mapping `QAnalogue.polyCTransform` along $f : R \to+* S$. -/
@[simp, grind =] lemma map_polyCTransform {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (L k : ℕ) : (polyCTransform R L k).map f = polyCTransform S L k := by
  simpa [polyCTransform_def] using
    map_cTransform (Polynomial.mapRingHom f) (Polynomial.X : R[X]) L k

/-- Mapping `QAnalogue.polyWTransform` along $f : R \to+* S$. -/
@[simp, grind =] lemma map_polyWTransform {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (L k : ℕ) : (polyWTransform R L k).map f = polyWTransform S L k := by
  simpa [polyWTransform_def] using
    map_wTransform (Polynomial.mapRingHom f) (Polynomial.X : R[X]) L k

/-- Mapping `QAnalogue.polyOTransform` along $f : R \to+* S$. -/
@[simp, grind =] lemma map_polyOTransform {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (L k : ℕ) : (polyOTransform R L k).map f = polyOTransform S L k := by
  simpa [polyOTransform_def] using
    map_oTransform (Polynomial.mapRingHom f) (Polynomial.X : R[X]) L k

/-- Every `polyCTransform` has nonnegative coefficients over any ordered commutative semiring. -/
theorem hasNonnegCoeffs_polyCTransform (R : Type*) [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] (L k : ℕ) : (polyCTransform R L k).HasNonnegCoeffs := by
  rw [polyCTransform_def, cTransform_def]
  exact Polynomial.HasNonnegCoeffs.sum _ fun m _ ↦
    (Polynomial.hasNonnegCoeffs_X_pow _).mul (hasNonnegCoeffs_polyQTrinomPair R L m k)

/-- Every `polyWTransform` has nonnegative coefficients over any ordered commutative semiring. -/
theorem hasNonnegCoeffs_polyWTransform (R : Type*) [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] (L k : ℕ) : (polyWTransform R L k).HasNonnegCoeffs := by
  rw [polyWTransform_def, wTransform_def]
  exact Polynomial.HasNonnegCoeffs.sum _ fun m _ ↦
    (Polynomial.hasNonnegCoeffs_X_pow _).mul (hasNonnegCoeffs_polyQTrinomPair R L m (2 * k))

/-- Every `polyOTransform` has nonnegative coefficients over any ordered commutative semiring. -/
theorem hasNonnegCoeffs_polyOTransform (R : Type*) [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] (L k : ℕ) : (polyOTransform R L k).HasNonnegCoeffs := by
  rw [polyOTransform_def, oTransform_def]
  exact Polynomial.HasNonnegCoeffs.sum _ fun m _ ↦
    (Polynomial.hasNonnegCoeffs_X_pow _).mul (hasNonnegCoeffs_polyQTrinomPair R L m (2 * k + 1))

end Defs

section TransformIdentities

private lemma qTrinomPair_mul_qBinomZ_split {A : Type*} [CommSemiring A] (q : A)
    (L m u v : ℤ) :
    qTrinomPair q L m (u + v) * qBinomZ q (u + v) u =
      qBinomZ q L (m + v) * qBinomZ q (m + v) v * qBinomZ q (L - (m + v)) u := by
  have hsym : qBinomZ q (m + v) v = qBinomZ q (m + v) m := by
    rw [← qBinomZ_sub_self q (m + v) v, show m + v - v = m by ring]
  rw [qTrinomPair_def, mul_assoc, qBinomZ_mul_qBinomZ_add q (L - m) u v,
    ← qBinomZ_mul_qBinomZ_sub q (L - m) v u, ← mul_assoc, hsym,
    ← qBinomZ_mul_qBinomZ_add q L m v, show L - m - v = L - (m + v) by ring]

private lemma sum_wo_inner_k {A : Type*} [CommSemiring A] (q : A) (L : ℕ) (a : ℤ)
    {p : ℕ} (hp : p ≤ 1) {r : ℤ} (hr0 : 0 ≤ r) (hrL : r ≤ (L : ℤ)) :
    ∑ k ∈ Finset.Icc (0 : ℤ) (L : ℤ),
      q ^ (r * (r + (p : ℤ)) + k * (k + (p : ℤ))).natAbs *
        qTrinomPair q (L : ℤ) (r - k) (2 * k + (p : ℤ)) *
        qBinomZ q (2 * k + (p : ℤ)) (k - a) =
      q ^ (r * (r + (p : ℤ)) + a * (a + (p : ℤ))).natAbs *
        qBinomZ q (L : ℤ) (r + a + (p : ℤ)) *
        qBinomZ q (L : ℤ) ((L : ℤ) - r + a) := by
  have ha_nn : 0 ≤ a * (a + (p : ℤ)) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp with rfl | rfl
    · simpa using mul_self_nonneg a
    · have h2 : 2 * triInt a = a * (a + 1) := two_mul_triInt a
      have htri : 0 ≤ triInt a := triInt_nonneg a
      push_cast; linarith
  have hsplit : ∀ k ∈ Finset.Icc (0 : ℤ) (L : ℤ),
      q ^ (r * (r + (p : ℤ)) + k * (k + (p : ℤ))).natAbs *
        qTrinomPair q (L : ℤ) (r - k) (2 * k + (p : ℤ)) *
        qBinomZ q (2 * k + (p : ℤ)) (k - a) =
      q ^ (r * (r + (p : ℤ)) + k * (k + (p : ℤ))).natAbs *
        qBinomZ q (L : ℤ) (r + a + (p : ℤ)) *
        qBinomZ q (r + a + (p : ℤ)) (k + a + (p : ℤ)) *
        qBinomZ q ((L : ℤ) - (r + a + (p : ℤ))) (k - a) := by
    intro k _
    have hsp := qTrinomPair_mul_qBinomZ_split q (L : ℤ) (r - k) (k - a) (k + a + (p : ℤ))
    have hu : (k - a) + (k + a + (p : ℤ)) = 2 * k + (p : ℤ) := by ring
    have hv : (r - k) + (k + a + (p : ℤ)) = r + a + (p : ℤ) := by ring
    rw [hu, hv] at hsp
    rw [mul_assoc, hsp]
    ring
  rw [Finset.sum_congr rfl hsplit]
  by_cases hrap : 0 ≤ r + a + (p : ℤ) ∧ r + a + (p : ℤ) ≤ (L : ℤ)
  · rcases hrap with ⟨hrap0, hrapL⟩
    obtain ⟨n₁, hn₁⟩ := Int.eq_ofNat_of_zero_le hrap0
    obtain ⟨n₂, hn₂⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ (L : ℤ) - (r + a + (p : ℤ)))
    have hterm : ∀ k ∈ Finset.Icc (0 : ℤ) (L : ℤ),
        q ^ (r * (r + (p : ℤ)) + k * (k + (p : ℤ))).natAbs *
          qBinomZ q (L : ℤ) (r + a + (p : ℤ)) *
          qBinomZ q (r + a + (p : ℤ)) (k + a + (p : ℤ)) *
          qBinomZ q ((L : ℤ) - (r + a + (p : ℤ))) (k - a) =
        (q ^ (r * (r + (p : ℤ)) + a * (a + (p : ℤ))).natAbs *
          qBinomZ q (L : ℤ) (r + a + (p : ℤ))) *
          (q ^ ((k + a + (p : ℤ)) *
            ((n₂ : ℤ) - ((L : ℤ) - r + a) + (k + a + (p : ℤ)))).natAbs *
            qBinomZ q (n₁ : ℤ) (k + a + (p : ℤ)) *
            qBinomZ q (n₂ : ℤ) (((L : ℤ) - r + a) - (k + a + (p : ℤ)))) := by
      intro k hk
      have hk' := Finset.mem_Icc.mp hk
      have hsym : qBinomZ q ((L : ℤ) - (r + a + (p : ℤ))) (k - a) =
          qBinomZ q (n₂ : ℤ) (((L : ℤ) - r + a) - (k + a + (p : ℤ))) := by
        rw [hn₂, ← qBinomZ_sub_self q (n₂ : ℤ) (k - a)]
        congr 1; omega
      rw [hsym, ← hn₁]
      by_cases hcond : 0 ≤ k + a + (p : ℤ) ∧ 0 ≤ k - a
      · rcases hcond with ⟨hc1, hc2⟩
        have hrp : 0 ≤ r * (r + (p : ℤ)) := mul_nonneg hr0 (by omega)
        have hkp : 0 ≤ k * (k + (p : ℤ)) := mul_nonneg hk'.1 (by omega)
        have hce :
            0 ≤ (k + a + (p : ℤ)) * ((n₂ : ℤ) - ((L : ℤ) - r + a) + (k + a + (p : ℤ))) := by
          rw [← hn₂]; exact mul_nonneg hc1 (by omega)
        have hZ :
            r * (r + (p : ℤ)) + k * (k + (p : ℤ)) =
              (r * (r + (p : ℤ)) + a * (a + (p : ℤ))) +
              (k + a + (p : ℤ)) * ((n₂ : ℤ) - ((L : ℤ) - r + a) + (k + a + (p : ℤ))) := by
          rw [← hn₂]; ring
        have hexp :
            (r * (r + (p : ℤ)) + k * (k + (p : ℤ))).natAbs =
              (r * (r + (p : ℤ)) + a * (a + (p : ℤ))).natAbs +
              ((k + a + (p : ℤ)) * ((n₂ : ℤ) - ((L : ℤ) - r + a) + (k + a + (p : ℤ)))).natAbs :=
          by omega
        rw [hexp, pow_add]; ring
      · push Not at hcond
        rcases lt_or_ge (k + a + (p : ℤ)) 0 with h1 | h1
        · rw [qBinomZ_of_neg_right q _ h1]; ring
        · have h2 : k - a < 0 := hcond h1
          have hgt : (n₂ : ℤ) < ((L : ℤ) - r + a) - (k + a + (p : ℤ)) := by omega
          rw [qBinomZ_of_lt q hgt]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hreidx :
        ∑ k ∈ Finset.Icc (0 : ℤ) (L : ℤ),
          q ^ ((k + a + (p : ℤ)) *
            ((n₂ : ℤ) - ((L : ℤ) - r + a) + (k + a + (p : ℤ)))).natAbs *
            qBinomZ q (n₁ : ℤ) (k + a + (p : ℤ)) *
            qBinomZ q (n₂ : ℤ) (((L : ℤ) - r + a) - (k + a + (p : ℤ))) =
          ∑ u ∈ Finset.Icc (0 : ℤ) (n₁ : ℤ),
            q ^ (u * ((n₂ : ℤ) - ((L : ℤ) - r + a) + u)).natAbs *
              qBinomZ q (n₁ : ℤ) u *
              qBinomZ q (n₂ : ℤ) (((L : ℤ) - r + a) - u) := by
      let S₁ := (Finset.Icc (0 : ℤ) (L : ℤ)).filter
        (fun k ↦ 0 ≤ k + a + (p : ℤ) ∧ k + a + (p : ℤ) ≤ (n₁ : ℤ))
      let S₂ := (Finset.Icc (0 : ℤ) (n₁ : ℤ)).filter
        (fun u ↦ 0 ≤ u - a - (p : ℤ) ∧ u - a - (p : ℤ) ≤ (L : ℤ))
      have hs1 :
          ∑ k ∈ Finset.Icc (0 : ℤ) (L : ℤ),
            q ^ ((k + a + (p : ℤ)) *
              ((n₂ : ℤ) - ((L : ℤ) - r + a) + (k + a + (p : ℤ)))).natAbs *
              qBinomZ q (n₁ : ℤ) (k + a + (p : ℤ)) *
              qBinomZ q (n₂ : ℤ) (((L : ℤ) - r + a) - (k + a + (p : ℤ))) =
            ∑ k ∈ S₁,
              q ^ ((k + a + (p : ℤ)) *
                ((n₂ : ℤ) - ((L : ℤ) - r + a) + (k + a + (p : ℤ)))).natAbs *
                qBinomZ q (n₁ : ℤ) (k + a + (p : ℤ)) *
                qBinomZ q (n₂ : ℤ) (((L : ℤ) - r + a) - (k + a + (p : ℤ))) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦ ?_
        rw [Finset.mem_filter] at hnot
        have hc : ¬ (0 ≤ k + a + (p : ℤ) ∧ k + a + (p : ℤ) ≤ (n₁ : ℤ)) :=
          fun h ↦ hnot ⟨hk, h⟩
        rcases lt_or_ge (k + a + (p : ℤ)) 0 with h1 | h1
        · rw [qBinomZ_of_neg_right q _ h1, mul_zero, zero_mul]
        · have hgt : (n₁ : ℤ) < k + a + (p : ℤ) := by omega
          rw [qBinomZ_of_lt q hgt, mul_zero, zero_mul]
      have hs2 :
          ∑ u ∈ Finset.Icc (0 : ℤ) (n₁ : ℤ),
            q ^ (u * ((n₂ : ℤ) - ((L : ℤ) - r + a) + u)).natAbs *
              qBinomZ q (n₁ : ℤ) u *
              qBinomZ q (n₂ : ℤ) (((L : ℤ) - r + a) - u) =
            ∑ u ∈ S₂,
              q ^ (u * ((n₂ : ℤ) - ((L : ℤ) - r + a) + u)).natAbs *
                qBinomZ q (n₁ : ℤ) u *
                qBinomZ q (n₂ : ℤ) (((L : ℤ) - r + a) - u) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnot ↦ ?_
        rw [Finset.mem_Icc] at hu
        rw [Finset.mem_filter] at hnot
        have hc : ¬ (0 ≤ u - a - (p : ℤ) ∧ u - a - (p : ℤ) ≤ (L : ℤ)) :=
          fun h ↦ hnot ⟨Finset.mem_Icc.mpr hu, h⟩
        have hle : u - a - (p : ℤ) ≤ (L : ℤ) := by omega
        have hneg : u - a - (p : ℤ) < 0 := by omega
        have ha_pos : 0 ≤ a := by omega
        have hgt : (n₂ : ℤ) < ((L : ℤ) - r + a) - u := by omega
        rw [qBinomZ_of_lt q hgt, mul_zero]
      rw [hs1, hs2]
      refine Finset.sum_bij (fun k _ ↦ k + a + (p : ℤ)) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
        exact ⟨⟨hk.2.1, hk.2.2⟩, by omega, by omega⟩
      · intro _ _ _ _ h; omega
      · intro u hu
        rw [Finset.mem_filter, Finset.mem_Icc] at hu
        refine ⟨u - a - (p : ℤ), ?_, by ring⟩
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hu.2.1, hu.2.2⟩, by omega, by omega⟩
      · intro _ _; rfl
    rw [hreidx, sum_qBinomZ_cauchy q n₁ n₂ ((L : ℤ) - r + a),
      show ((n₁ + n₂ : ℕ) : ℤ) = (L : ℤ) by omega]
  · push Not at hrap
    have hzero : qBinomZ q (L : ℤ) (r + a + (p : ℤ)) = 0 := by
      rcases lt_or_ge (r + a + (p : ℤ)) 0 with hneg | hnn
      · exact qBinomZ_of_neg_right q _ hneg
      · exact qBinomZ_of_lt q (hrap hnn)
    rw [hzero]
    simp

private lemma sum_wo_transform_aux {A : Type*} [CommSemiring A] (q : A) (L : ℕ) (a : ℤ)
    {p : ℕ} (hp : p ≤ 1) :
    ∑ k ∈ Finset.range (L + 1),
      (∑ m ∈ Finset.range (L + 1),
        q ^ ((m + k) * (m + k + p) + k * (k + p)) *
          qTrinomPair q (L : ℤ) (m : ℤ) ((2 * k + p : ℕ) : ℤ)) *
        qBinomZ q (2 * (k : ℤ) + (p : ℤ)) ((k : ℤ) - a) =
      q ^ (2 * (a * (a + (p : ℤ)))).natAbs *
        qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * a - (p : ℤ)) := by
  have ha_nn : 0 ≤ a * (a + (p : ℤ)) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp with rfl | rfl
    · simpa using mul_self_nonneg a
    · have h2 : 2 * triInt a = a * (a + 1) := two_mul_triInt a
      have htri : 0 ≤ triInt a := triInt_nonneg a
      push_cast; linarith
  have hsum1 :
      ∑ k ∈ Finset.range (L + 1),
        (∑ m ∈ Finset.range (L + 1),
          q ^ ((m + k) * (m + k + p) + k * (k + p)) *
            qTrinomPair q (L : ℤ) (m : ℤ) ((2 * k + p : ℕ) : ℤ)) *
          qBinomZ q (2 * (k : ℤ) + (p : ℤ)) ((k : ℤ) - a) =
        ∑ r ∈ Finset.Icc (0 : ℤ) (L : ℤ),
          ∑ k ∈ Finset.Icc (0 : ℤ) (L : ℤ),
            q ^ (r * (r + (p : ℤ)) + k * (k + (p : ℤ))).natAbs *
              qTrinomPair q (L : ℤ) (r - k) (2 * k + (p : ℤ)) *
              qBinomZ q (2 * k + (p : ℤ)) (k - a) := by
    have hprod1 :
        ∑ k ∈ Finset.range (L + 1),
          (∑ m ∈ Finset.range (L + 1),
            q ^ ((m + k) * (m + k + p) + k * (k + p)) *
              qTrinomPair q (L : ℤ) (m : ℤ) ((2 * k + p : ℕ) : ℤ)) *
            qBinomZ q (2 * (k : ℤ) + (p : ℤ)) ((k : ℤ) - a) =
          ∑ mk ∈ Finset.range (L + 1) ×ˢ Finset.range (L + 1),
            q ^ ((mk.1 + mk.2) * (mk.1 + mk.2 + p) + mk.2 * (mk.2 + p)) *
              qTrinomPair q (L : ℤ) (mk.1 : ℤ) (2 * (mk.2 : ℤ) + (p : ℤ)) *
              qBinomZ q (2 * (mk.2 : ℤ) + (p : ℤ)) ((mk.2 : ℤ) - a) := by
      rw [Finset.sum_product_right]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      push_cast; ring
    have hprod2 :
        ∑ r ∈ Finset.Icc (0 : ℤ) (L : ℤ),
          ∑ k ∈ Finset.Icc (0 : ℤ) (L : ℤ),
            q ^ (r * (r + (p : ℤ)) + k * (k + (p : ℤ))).natAbs *
              qTrinomPair q (L : ℤ) (r - k) (2 * k + (p : ℤ)) *
              qBinomZ q (2 * k + (p : ℤ)) (k - a) =
          ∑ rk ∈ Finset.Icc (0 : ℤ) (L : ℤ) ×ˢ Finset.Icc (0 : ℤ) (L : ℤ),
            q ^ (rk.1 * (rk.1 + (p : ℤ)) + rk.2 * (rk.2 + (p : ℤ))).natAbs *
              qTrinomPair q (L : ℤ) (rk.1 - rk.2) (2 * rk.2 + (p : ℤ)) *
              qBinomZ q (2 * rk.2 + (p : ℤ)) (rk.2 - a) := by
      rw [Finset.sum_product]
    let S₁ := (Finset.range (L + 1) ×ˢ Finset.range (L + 1)).filter (fun mk ↦ mk.1 + mk.2 ≤ L)
    let S₂ := (Finset.Icc (0 : ℤ) (L : ℤ) ×ˢ Finset.Icc (0 : ℤ) (L : ℤ)).filter
      (fun rk ↦ rk.2 ≤ rk.1)
    have hf1 :
        ∑ mk ∈ Finset.range (L + 1) ×ˢ Finset.range (L + 1),
          q ^ ((mk.1 + mk.2) * (mk.1 + mk.2 + p) + mk.2 * (mk.2 + p)) *
            qTrinomPair q (L : ℤ) (mk.1 : ℤ) (2 * (mk.2 : ℤ) + (p : ℤ)) *
            qBinomZ q (2 * (mk.2 : ℤ) + (p : ℤ)) ((mk.2 : ℤ) - a) =
          ∑ mk ∈ S₁,
            q ^ ((mk.1 + mk.2) * (mk.1 + mk.2 + p) + mk.2 * (mk.2 + p)) *
              qTrinomPair q (L : ℤ) (mk.1 : ℤ) (2 * (mk.2 : ℤ) + (p : ℤ)) *
              qBinomZ q (2 * (mk.2 : ℤ) + (p : ℤ)) ((mk.2 : ℤ) - a) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun mk hmk hnot ↦ ?_
      rw [Finset.mem_filter] at hnot
      have hgt : (L : ℤ) - (mk.1 : ℤ) < 2 * (mk.2 : ℤ) + (p : ℤ) := by
        have h1 : ¬ (mk.1 + mk.2 ≤ L) := fun h ↦ hnot ⟨hmk, h⟩
        omega
      rw [qTrinomPair_def, qBinomZ_of_lt q hgt, mul_zero, mul_zero, zero_mul]
    have hf2 :
        ∑ rk ∈ Finset.Icc (0 : ℤ) (L : ℤ) ×ˢ Finset.Icc (0 : ℤ) (L : ℤ),
          q ^ (rk.1 * (rk.1 + (p : ℤ)) + rk.2 * (rk.2 + (p : ℤ))).natAbs *
            qTrinomPair q (L : ℤ) (rk.1 - rk.2) (2 * rk.2 + (p : ℤ)) *
            qBinomZ q (2 * rk.2 + (p : ℤ)) (rk.2 - a) =
          ∑ rk ∈ S₂,
            q ^ (rk.1 * (rk.1 + (p : ℤ)) + rk.2 * (rk.2 + (p : ℤ))).natAbs *
              qTrinomPair q (L : ℤ) (rk.1 - rk.2) (2 * rk.2 + (p : ℤ)) *
              qBinomZ q (2 * rk.2 + (p : ℤ)) (rk.2 - a) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun rk hrk hnot ↦ ?_
      rw [Finset.mem_filter] at hnot
      have hneg : rk.1 - rk.2 < 0 := by
        have h1 : ¬ (rk.2 ≤ rk.1) := fun h ↦ hnot ⟨hrk, h⟩
        omega
      rw [qTrinomPair_def, qBinomZ_of_neg_right q _ hneg, zero_mul, mul_zero, zero_mul]
    rw [hprod1, hprod2, hf1, hf2]
    refine Finset.sum_bij (fun mk _ ↦ (((mk.1 + mk.2 : ℕ) : ℤ), (mk.2 : ℤ))) ?_ ?_ ?_ ?_
    · intro mk hmk
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hmk
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩
    · intro x y _ _ hxy
      obtain ⟨hx1, hx2⟩ := Prod.mk.inj hxy
      exact Prod.ext (by omega) (by omega)
    · intro rk hrk
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hrk
      refine ⟨((rk.1 - rk.2).natAbs, rk.2.natAbs), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · exact Prod.ext (by omega) (by omega)
    · intro mk _
      have hexp :
          (mk.1 + mk.2) * (mk.1 + mk.2 + p) + mk.2 * (mk.2 + p) =
            ((((mk.1 + mk.2 : ℕ) : ℤ) * (((mk.1 + mk.2 : ℕ) : ℤ) + (p : ℤ)) +
              (mk.2 : ℤ) * ((mk.2 : ℤ) + (p : ℤ)))).natAbs := by
        zify
        rw [abs_of_nonneg (by positivity)]
      rw [hexp, show (((mk.1 + mk.2 : ℕ) : ℤ) - (mk.2 : ℤ)) = (mk.1 : ℤ) by push_cast; ring]
  rw [hsum1]
  have hinner :
      ∑ r ∈ Finset.Icc (0 : ℤ) (L : ℤ),
        ∑ k ∈ Finset.Icc (0 : ℤ) (L : ℤ),
          q ^ (r * (r + (p : ℤ)) + k * (k + (p : ℤ))).natAbs *
            qTrinomPair q (L : ℤ) (r - k) (2 * k + (p : ℤ)) *
            qBinomZ q (2 * k + (p : ℤ)) (k - a) =
        ∑ r ∈ Finset.Icc (0 : ℤ) (L : ℤ),
          q ^ (r * (r + (p : ℤ)) + a * (a + (p : ℤ))).natAbs *
            qBinomZ q (L : ℤ) (r + a + (p : ℤ)) *
            qBinomZ q (L : ℤ) ((L : ℤ) - r + a) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr' := Finset.mem_Icc.mp hr
    exact sum_wo_inner_k q L a hp hr'.1 hr'.2
  rw [hinner]
  let U₁ := (Finset.Icc (0 : ℤ) (L : ℤ)).filter
    (fun r ↦ 0 ≤ r + a + (p : ℤ) ∧ r + a + (p : ℤ) ≤ (L : ℤ))
  let U₂ := (Finset.Icc (0 : ℤ) (L : ℤ)).filter
    (fun u ↦ 0 ≤ u - a - (p : ℤ) ∧ u - a - (p : ℤ) ≤ (L : ℤ))
  have hu1 :
      ∑ r ∈ Finset.Icc (0 : ℤ) (L : ℤ),
        q ^ (r * (r + (p : ℤ)) + a * (a + (p : ℤ))).natAbs *
          qBinomZ q (L : ℤ) (r + a + (p : ℤ)) *
          qBinomZ q (L : ℤ) ((L : ℤ) - r + a) =
        ∑ r ∈ U₁,
          q ^ (r * (r + (p : ℤ)) + a * (a + (p : ℤ))).natAbs *
            qBinomZ q (L : ℤ) (r + a + (p : ℤ)) *
            qBinomZ q (L : ℤ) ((L : ℤ) - r + a) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hnot ↦ ?_
    rw [Finset.mem_filter] at hnot
    have hc : ¬ (0 ≤ r + a + (p : ℤ) ∧ r + a + (p : ℤ) ≤ (L : ℤ)) := fun h ↦ hnot ⟨hr, h⟩
    rcases lt_or_ge (r + a + (p : ℤ)) 0 with hneg | hnn
    · rw [qBinomZ_of_neg_right q _ hneg, mul_zero, zero_mul]
    · rw [qBinomZ_of_lt q (by omega : (L : ℤ) < r + a + (p : ℤ)), mul_zero, zero_mul]
  have houter :
      ∑ u ∈ U₂,
        q ^ (2 * (a * (a + (p : ℤ)))).natAbs *
          (q ^ (u * ((L : ℤ) - ((L : ℤ) + 2 * a + (p : ℤ)) + u)).natAbs *
            qBinomZ q (L : ℤ) u *
            qBinomZ q (L : ℤ) (((L : ℤ) + 2 * a + (p : ℤ)) - u)) =
        ∑ u ∈ Finset.Icc (0 : ℤ) (L : ℤ),
          q ^ (2 * (a * (a + (p : ℤ)))).natAbs *
            (q ^ (u * ((L : ℤ) - ((L : ℤ) + 2 * a + (p : ℤ)) + u)).natAbs *
              qBinomZ q (L : ℤ) u *
              qBinomZ q (L : ℤ) (((L : ℤ) + 2 * a + (p : ℤ)) - u)) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnot ↦ ?_
    rw [Finset.mem_Icc] at hu
    rw [Finset.mem_filter] at hnot
    have hc : ¬ (0 ≤ u - a - (p : ℤ) ∧ u - a - (p : ℤ) ≤ (L : ℤ)) :=
      fun h ↦ hnot ⟨Finset.mem_Icc.mpr hu, h⟩
    rcases lt_or_ge (u - a - (p : ℤ)) 0 with hlt | hnn
    · have ha0 : 0 ≤ a := by omega
      have hgt : (L : ℤ) < (L : ℤ) + 2 * a + (p : ℤ) - u := by omega
      rw [qBinomZ_of_lt q hgt, mul_zero, mul_zero]
    · have hgt : (L : ℤ) < u - a - (p : ℤ) := by omega
      have ha_neg : a < 0 := by omega
      have hneg : (L : ℤ) + 2 * a + (p : ℤ) - u < 0 := by omega
      rw [qBinomZ_of_neg_right q _ hneg, mul_zero, mul_zero]
  have hbij :
      ∑ r ∈ U₁,
        q ^ (r * (r + (p : ℤ)) + a * (a + (p : ℤ))).natAbs *
          qBinomZ q (L : ℤ) (r + a + (p : ℤ)) *
          qBinomZ q (L : ℤ) ((L : ℤ) - r + a) =
        ∑ u ∈ U₂,
          q ^ (2 * (a * (a + (p : ℤ)))).natAbs *
            (q ^ (u * ((L : ℤ) - ((L : ℤ) + 2 * a + (p : ℤ)) + u)).natAbs *
              qBinomZ q (L : ℤ) u *
              qBinomZ q (L : ℤ) (((L : ℤ) + 2 * a + (p : ℤ)) - u)) := by
    refine Finset.sum_bij (fun r _ ↦ r + a + (p : ℤ)) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_filter, Finset.mem_Icc] at hr ⊢
      exact ⟨⟨hr.2.1, hr.2.2⟩, by omega, by omega⟩
    · intro _ _ _ _ h; omega
    · intro u hu
      rw [Finset.mem_filter, Finset.mem_Icc] at hu
      refine ⟨u - a - (p : ℤ), ?_, by ring⟩
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hu.2.1, hu.2.2⟩, by omega, by omega⟩
    · intro r hr
      rw [Finset.mem_filter, Finset.mem_Icc] at hr
      set u : ℤ := r + a + (p : ℤ)
      have hsub : (L : ℤ) - r + a = (L : ℤ) + 2 * a + (p : ℤ) - u := by dsimp [u]; ring
      by_cases hcond : 0 ≤ (L : ℤ) + 2 * a + (p : ℤ) - u ∧
          (L : ℤ) + 2 * a + (p : ℤ) - u ≤ (L : ℤ)
      · have hrp : 0 ≤ r * (r + (p : ℤ)) := mul_nonneg hr.1.1 (by omega)
        have huc : 0 ≤ u * ((L : ℤ) - ((L : ℤ) + 2 * a + (p : ℤ)) + u) := by
          have h1 : 0 ≤ (L : ℤ) - ((L : ℤ) + 2 * a + (p : ℤ)) + u := by omega
          exact mul_nonneg hr.2.1 h1
        have hZ :
            r * (r + (p : ℤ)) + a * (a + (p : ℤ)) =
              2 * (a * (a + (p : ℤ))) +
              u * ((L : ℤ) - ((L : ℤ) + 2 * a + (p : ℤ)) + u) := by
          dsimp [u]; ring
        have hexp :
            (r * (r + (p : ℤ)) + a * (a + (p : ℤ))).natAbs =
              (2 * (a * (a + (p : ℤ)))).natAbs +
              (u * ((L : ℤ) - ((L : ℤ) + 2 * a + (p : ℤ)) + u)).natAbs := by
          omega
        rw [hsub, hexp, pow_add]; ring
      · push Not at hcond
        rw [hsub]
        rcases lt_or_ge ((L : ℤ) + 2 * a + (p : ℤ) - u) 0 with hneg | hnn
        · rw [qBinomZ_of_neg_right q _ hneg]; simp only [mul_zero]
        · rw [qBinomZ_of_lt q (hcond hnn)]; simp only [mul_zero]
  rw [hu1, hbij, houter, ← Finset.mul_sum,
    sum_qBinomZ_cauchy q L L ((L : ℤ) + 2 * a + (p : ℤ)),
    ← qBinomZ_sub_self q ((L + L : ℕ) : ℤ) ((L : ℤ) + 2 * a + (p : ℤ))]
  congr 2 <;> (push_cast; ring)

/-- Warnaar's $W$-transformation identity over any commutative semiring `A`:
$\sum_{k = 0}^L W_{L, k}(q) \binom{2 k}{k - a}_q = q^{2 a^2} \binom{2 L}{L - 2 a}_q$. -/
theorem sum_wTransform_mul_qBinomZ {A : Type*} [CommSemiring A] (q : A) (L : ℕ) (a : ℤ) :
    ∑ k ∈ Finset.range (L + 1),
      wTransform q L k * qBinomZ q (2 * (k : ℤ)) ((k : ℤ) - a) =
      q ^ (2 * a * a).natAbs * qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * a) := by
  have h := sum_wo_transform_aux q L a (p := 0) (by decide)
  simpa [wTransform_def, pow_two, mul_assoc] using h

/-- Berkovich–Warnaar odd $O$-transformation identity over any commutative semiring `A`:
$\sum_{k = 0}^L O_{L, k}(q) \binom{2 k + 1}{k - a}_q =
q^{4 T(a)} \binom{2 L}{L - 2 a - 1}_q$. -/
theorem sum_oTransform_mul_qBinomZ {A : Type*} [CommSemiring A] (q : A) (L : ℕ) (a : ℤ) :
    ∑ k ∈ Finset.range (L + 1),
      oTransform q L k * qBinomZ q (2 * (k : ℤ) + 1) ((k : ℤ) - a) =
      q ^ (4 * (triInt a).natAbs) * qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * a - 1) := by
  have h := sum_wo_transform_aux q L a (p := 1) (by decide)
  have hexp : (2 * (a * (a + ((1 : ℕ) : ℤ)))).natAbs = 4 * (triInt a).natAbs := by
    have h2 : 2 * triInt a = a * (a + 1) := two_mul_triInt a
    have htri : 0 ≤ triInt a := triInt_nonneg a
    rw [Nat.cast_one, ← h2]
    omega
  rw [hexp] at h
  simpa [oTransform_def] using h

private lemma sum_c_branch {A : Type*} [CommSemiring A] (q : A) (L : ℕ) (a b : ℤ)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ∑ mk ∈ (Finset.range (L + 1) ×ˢ Finset.range (L + 1)).filter
        (fun mk ↦ ((mk.2 : ℤ) - a) % 2 = b),
      q ^ ((mk.1 + 1).choose 2 + (mk.1 + mk.2 + 1).choose 2) *
        qTrinomPair q (L : ℤ) (mk.1 : ℤ) (mk.2 : ℤ) *
        qBinomZ q (mk.2 : ℤ) (((mk.2 : ℤ) - a) / 2) =
      ∑ r ∈ Finset.Icc (0 : ℤ) (L : ℤ),
        q ^ (triInt r + triInt (r + a + b)).natAbs *
          qBinomZ q (L : ℤ) (r + a + b) * qBinomZ q (L : ℤ) r := by
  let S₁ := ((Finset.range (L + 1) ×ˢ Finset.range (L + 1)).filter
      (fun mk ↦ ((mk.2 : ℤ) - a) % 2 = b)).filter
    (fun mk ↦ 0 ≤ ((mk.2 : ℤ) - a) / 2 ∧
      ((mk.2 : ℤ) - a) / 2 ≤ (mk.2 : ℤ) ∧ mk.1 + mk.2 ≤ L)
  let S₂ := (Finset.Icc (0 : ℤ) (L : ℤ) ×ˢ Finset.Icc (0 : ℤ) (L : ℤ)).filter
    (fun rs ↦ rs.2 ≤ rs.1 ∧ 0 ≤ 2 * rs.2 + a + b ∧
      rs.2 ≤ 2 * rs.2 + a + b ∧ rs.1 + rs.2 + a + b ≤ (L : ℤ))
  have hs1 :
      ∑ mk ∈ (Finset.range (L + 1) ×ˢ Finset.range (L + 1)).filter
          (fun mk ↦ ((mk.2 : ℤ) - a) % 2 = b),
        q ^ ((mk.1 + 1).choose 2 + (mk.1 + mk.2 + 1).choose 2) *
          qTrinomPair q (L : ℤ) (mk.1 : ℤ) (mk.2 : ℤ) *
          qBinomZ q (mk.2 : ℤ) (((mk.2 : ℤ) - a) / 2) =
        ∑ mk ∈ S₁,
          q ^ ((mk.1 + 1).choose 2 + (mk.1 + mk.2 + 1).choose 2) *
            qTrinomPair q (L : ℤ) (mk.1 : ℤ) (mk.2 : ℤ) *
            qBinomZ q (mk.2 : ℤ) (((mk.2 : ℤ) - a) / 2) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun mk hmk hnot ↦ ?_
    rw [Finset.mem_filter] at hnot
    have hc : ¬ (0 ≤ ((mk.2 : ℤ) - a) / 2 ∧
        ((mk.2 : ℤ) - a) / 2 ≤ (mk.2 : ℤ) ∧ mk.1 + mk.2 ≤ L) := fun h ↦ hnot ⟨hmk, h⟩
    rcases lt_or_ge (((mk.2 : ℤ) - a) / 2) 0 with hneg | hnn
    · rw [qBinomZ_of_neg_right q _ hneg, mul_zero]
    · rcases lt_or_ge (mk.2 : ℤ) (((mk.2 : ℤ) - a) / 2) with hlt | hle
      · rw [qBinomZ_of_lt q hlt, mul_zero]
      · have hgt : (L : ℤ) - (mk.1 : ℤ) < (mk.2 : ℤ) := by omega
        rw [qTrinomPair_def, qBinomZ_of_lt q hgt, mul_zero, mul_zero, zero_mul]
  have hs2 :
      ∑ rs ∈ Finset.Icc (0 : ℤ) (L : ℤ) ×ˢ Finset.Icc (0 : ℤ) (L : ℤ),
        q ^ (triInt (rs.1 - rs.2) + triInt (rs.1 + rs.2 + a + b)).natAbs *
          qTrinomPair q (L : ℤ) (rs.1 - rs.2) (2 * rs.2 + a + b) *
          qBinomZ q (2 * rs.2 + a + b) rs.2 =
        ∑ rs ∈ S₂,
          q ^ (triInt (rs.1 - rs.2) + triInt (rs.1 + rs.2 + a + b)).natAbs *
            qTrinomPair q (L : ℤ) (rs.1 - rs.2) (2 * rs.2 + a + b) *
            qBinomZ q (2 * rs.2 + a + b) rs.2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun rs hrs hnot ↦ ?_
    rw [Finset.mem_filter] at hnot
    have hc : ¬ (rs.2 ≤ rs.1 ∧ 0 ≤ 2 * rs.2 + a + b ∧
        rs.2 ≤ 2 * rs.2 + a + b ∧ rs.1 + rs.2 + a + b ≤ (L : ℤ)) := fun h ↦ hnot ⟨hrs, h⟩
    rcases lt_or_ge rs.1 rs.2 with h1 | h1
    · rw [qTrinomPair_def, qBinomZ_of_neg_right q _ (by omega : rs.1 - rs.2 < 0),
        zero_mul, mul_zero, zero_mul]
    · rcases lt_or_ge (2 * rs.2 + a + b) 0 with h2 | h2
      · rw [qBinomZ_of_neg_left q h2, mul_zero]
      · rcases lt_or_ge (2 * rs.2 + a + b) rs.2 with h3 | h3
        · rw [qBinomZ_of_lt q h3, mul_zero]
        · have hgt : (L : ℤ) - (rs.1 - rs.2) < 2 * rs.2 + a + b := by omega
          rw [qTrinomPair_def, qBinomZ_of_lt q hgt, mul_zero, mul_zero, zero_mul]
  have hbij :
      ∑ mk ∈ S₁,
        q ^ ((mk.1 + 1).choose 2 + (mk.1 + mk.2 + 1).choose 2) *
          qTrinomPair q (L : ℤ) (mk.1 : ℤ) (mk.2 : ℤ) *
          qBinomZ q (mk.2 : ℤ) (((mk.2 : ℤ) - a) / 2) =
        ∑ rs ∈ S₂,
          q ^ (triInt (rs.1 - rs.2) + triInt (rs.1 + rs.2 + a + b)).natAbs *
            qTrinomPair q (L : ℤ) (rs.1 - rs.2) (2 * rs.2 + a + b) *
            qBinomZ q (2 * rs.2 + a + b) rs.2 := by
    refine Finset.sum_bij
      (fun mk _ ↦ ((mk.1 : ℤ) + ((mk.2 : ℤ) - a) / 2, ((mk.2 : ℤ) - a) / 2)) ?_ ?_ ?_ ?_
    · intro mk hmk
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_Icc] at hmk ⊢
      rcases hmk with ⟨⟨_, hmod⟩, hs0, hsle, hmkL⟩
      have hdiv : 2 * (((mk.2 : ℤ) - a) / 2) + b = (mk.2 : ℤ) - a := by omega
      exact ⟨⟨⟨by omega, by omega⟩, ⟨hs0, by omega⟩⟩,
        by omega, by omega, by omega, by omega⟩
    · intro x hx y hy hxy
      simp only [S₁, Finset.mem_filter] at hx hy
      obtain ⟨hx1, hx2⟩ := Prod.mk.inj hxy
      exact Prod.ext (by omega) (by omega)
    · intro rs hrs
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_Icc] at hrs ⊢
      rcases hrs with ⟨⟨⟨hr0, hrL⟩, ⟨hs0, hsL⟩⟩, hsr, h20, h2s, hrsL⟩
      refine ⟨((rs.1 - rs.2).natAbs, (2 * rs.2 + a + b).natAbs), ?_, ?_⟩
      · refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega, by omega, by omega⟩
      · exact Prod.ext (by omega) (by omega)
    · intro mk hmk
      simp only [S₁, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hmk
      rcases hmk with ⟨⟨_, hmod⟩, _⟩
      have hdiv : 2 * (((mk.2 : ℤ) - a) / 2) + a + b = (mk.2 : ℤ) := by omega
      have hexp :
          (mk.1 + 1).choose 2 + (mk.1 + mk.2 + 1).choose 2 =
            (triInt (((mk.1 : ℤ) + ((mk.2 : ℤ) - a) / 2) - ((mk.2 : ℤ) - a) / 2) +
              triInt (((mk.1 : ℤ) + ((mk.2 : ℤ) - a) / 2) +
                ((mk.2 : ℤ) - a) / 2 + a + b)).natAbs := by
        have ht1 : triInt (mk.1 : ℤ) = (((mk.1 + 1).choose 2 : ℕ) : ℤ) := triInt_natCast mk.1
        have ht2 : triInt ((mk.1 + mk.2 : ℕ) : ℤ) = (((mk.1 + mk.2 + 1).choose 2 : ℕ) : ℤ) :=
          triInt_natCast (mk.1 + mk.2)
        have ha1 : ((mk.1 : ℤ) + ((mk.2 : ℤ) - a) / 2) - ((mk.2 : ℤ) - a) / 2 = (mk.1 : ℤ) := by
          ring
        have ha2 : ((mk.1 : ℤ) + ((mk.2 : ℤ) - a) / 2) + ((mk.2 : ℤ) - a) / 2 + a + b =
            ((mk.1 + mk.2 : ℕ) : ℤ) := by
          push_cast; omega
        rw [ha1, ha2, ht1, ht2]
        omega
      rw [hexp, hdiv, show ((mk.1 : ℤ) + ((mk.2 : ℤ) - a) / 2) - ((mk.2 : ℤ) - a) / 2 =
        (mk.1 : ℤ) by ring]
  have hinner :
      ∑ rs ∈ Finset.Icc (0 : ℤ) (L : ℤ) ×ˢ Finset.Icc (0 : ℤ) (L : ℤ),
        q ^ (triInt (rs.1 - rs.2) + triInt (rs.1 + rs.2 + a + b)).natAbs *
          qTrinomPair q (L : ℤ) (rs.1 - rs.2) (2 * rs.2 + a + b) *
          qBinomZ q (2 * rs.2 + a + b) rs.2 =
        ∑ r ∈ Finset.Icc (0 : ℤ) (L : ℤ),
          q ^ (triInt r + triInt (r + a + b)).natAbs *
            qBinomZ q (L : ℤ) (r + a + b) * qBinomZ q (L : ℤ) r := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr' := Finset.mem_Icc.mp hr
    have hsplit : ∀ s ∈ Finset.Icc (0 : ℤ) (L : ℤ),
        q ^ (triInt (r - s) + triInt (r + s + a + b)).natAbs *
          qTrinomPair q (L : ℤ) (r - s) (2 * s + a + b) *
          qBinomZ q (2 * s + a + b) s =
        q ^ (triInt (r - s) + triInt (r + s + a + b)).natAbs *
          qBinomZ q (L : ℤ) (r + a + b) *
          qBinomZ q (r + a + b) (s + a + b) *
          qBinomZ q ((L : ℤ) - (r + a + b)) s := by
      intro s _
      have hsp := qTrinomPair_mul_qBinomZ_split q (L : ℤ) (r - s) s (s + a + b)
      have hu : s + (s + a + b) = 2 * s + a + b := by ring
      have hv : (r - s) + (s + a + b) = r + a + b := by ring
      rw [hu, hv] at hsp
      rw [mul_assoc, hsp]; ring
    rw [Finset.sum_congr rfl hsplit]
    by_cases hrab : 0 ≤ r + a + b ∧ r + a + b ≤ (L : ℤ)
    · rcases hrab with ⟨hrab0, hrabL⟩
      obtain ⟨n₁, hn₁⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ (L : ℤ) - (r + a + b))
      obtain ⟨n₂, hn₂⟩ := Int.eq_ofNat_of_zero_le hrab0
      have hn₁L : (n₁ : ℤ) ≤ (L : ℤ) := by omega
      have hterm : ∀ s ∈ Finset.Icc (0 : ℤ) (L : ℤ),
          q ^ (triInt (r - s) + triInt (r + s + a + b)).natAbs *
            qBinomZ q (L : ℤ) (r + a + b) *
            qBinomZ q (r + a + b) (s + a + b) *
            qBinomZ q ((L : ℤ) - (r + a + b)) s =
          (q ^ (triInt r + triInt (r + a + b)).natAbs *
            qBinomZ q (L : ℤ) (r + a + b)) *
            (q ^ (s * ((n₂ : ℤ) - r + s)).natAbs *
              qBinomZ q (n₁ : ℤ) s * qBinomZ q (n₂ : ℤ) (r - s)) := by
        intro s hs
        have hs' := Finset.mem_Icc.mp hs
        have hsym : qBinomZ q (r + a + b) (s + a + b) = qBinomZ q (n₂ : ℤ) (r - s) := by
          rw [hn₂, ← qBinomZ_sub_self q (n₂ : ℤ) (s + a + b)]
          congr 1; omega
        rw [hsym, ← hn₁]
        by_cases hcond : 0 ≤ s + a + b
        · have htr1 : 0 ≤ triInt r := triInt_nonneg r
          have htr2 : 0 ≤ triInt (r + a + b) := triInt_nonneg (r + a + b)
          have htr3 : 0 ≤ triInt (r - s) := triInt_nonneg (r - s)
          have htr4 : 0 ≤ triInt (r + s + a + b) := triInt_nonneg (r + s + a + b)
          have hsp_nn : 0 ≤ s * ((n₂ : ℤ) - r + s) := by
            rw [← hn₂]; exact mul_nonneg hs'.1 (by omega)
          have hm1 : 2 * triInt (r - s) = (r - s) * (r - s + 1) := two_mul_triInt _
          have hm2 : 2 * triInt (r + s + a + b) = (r + s + a + b) * (r + s + a + b + 1) :=
            two_mul_triInt _
          have hm3 : 2 * triInt r = r * (r + 1) := two_mul_triInt _
          have hm4 : 2 * triInt (r + a + b) = (r + a + b) * (r + a + b + 1) := two_mul_triInt _
          have hZ2 :
              2 * (triInt (r - s) + triInt (r + s + a + b)) =
                2 * (triInt r + triInt (r + a + b) + s * ((n₂ : ℤ) - r + s)) := by
            rw [mul_add 2, hm1, hm2, mul_add 2, mul_add 2, hm3, hm4, ← hn₂]; ring
          have hZ :
              triInt (r - s) + triInt (r + s + a + b) =
                triInt r + triInt (r + a + b) + s * ((n₂ : ℤ) - r + s) := by linarith
          have hexp :
              (triInt (r - s) + triInt (r + s + a + b)).natAbs =
                (triInt r + triInt (r + a + b)).natAbs + (s * ((n₂ : ℤ) - r + s)).natAbs := by
            omega
          rw [hexp, pow_add]; ring
        · have hneg : s + a + b < 0 := by omega
          have hgt : (n₂ : ℤ) < r - s := by omega
          rw [qBinomZ_of_lt q hgt]; simp only [mul_zero, zero_mul]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        sum_qBinomZ_cauchy_eq_Icc q n₁ n₂ le_rfl hn₁L r,
        show ((n₁ + n₂ : ℕ) : ℤ) = (L : ℤ) by omega]
    · push Not at hrab
      have hz : qBinomZ q (L : ℤ) (r + a + b) = 0 := by
        rcases lt_or_ge (r + a + b) 0 with hneg | hnn
        · exact qBinomZ_of_neg_right q _ hneg
        · exact qBinomZ_of_lt q (hrab hnn)
      rw [hz]; simp
  rw [hs1, hbij, ← hs2, hinner]

/-- Berkovich's $C$-transformation identity over any commutative semiring `A`:
$\sum_{k = 0}^L C_{L, k}(q) \binom{k}{\lfloor (k - a) / 2 \rfloor}_q =
q^{T(a)} \binom{2 L + 1}{L - a}_q$. -/
theorem sum_cTransform_mul_qBinomZ {A : Type*} [CommSemiring A] (q : A) (L : ℕ) (a : ℤ) :
    ∑ k ∈ Finset.range (L + 1),
      cTransform q L k * qBinomZ q (k : ℤ) (((k : ℤ) - a) / 2) =
      q ^ (triInt a).natAbs * qBinomZ q (2 * (L : ℤ) + 1) ((L : ℤ) - a) := by
  have hsplit :
      ∑ k ∈ Finset.range (L + 1),
        cTransform q L k * qBinomZ q (k : ℤ) (((k : ℤ) - a) / 2) =
      (∑ mk ∈ (Finset.range (L + 1) ×ˢ Finset.range (L + 1)).filter
          (fun mk ↦ ((mk.2 : ℤ) - a) % 2 = 0),
        q ^ ((mk.1 + 1).choose 2 + (mk.1 + mk.2 + 1).choose 2) *
          qTrinomPair q (L : ℤ) (mk.1 : ℤ) (mk.2 : ℤ) *
          qBinomZ q (mk.2 : ℤ) (((mk.2 : ℤ) - a) / 2)) +
      (∑ mk ∈ (Finset.range (L + 1) ×ˢ Finset.range (L + 1)).filter
          (fun mk ↦ ((mk.2 : ℤ) - a) % 2 = 1),
        q ^ ((mk.1 + 1).choose 2 + (mk.1 + mk.2 + 1).choose 2) *
          qTrinomPair q (L : ℤ) (mk.1 : ℤ) (mk.2 : ℤ) *
          qBinomZ q (mk.2 : ℤ) (((mk.2 : ℤ) - a) / 2)) := by
    have hprod :
        ∑ k ∈ Finset.range (L + 1),
          cTransform q L k * qBinomZ q (k : ℤ) (((k : ℤ) - a) / 2) =
          ∑ mk ∈ Finset.range (L + 1) ×ˢ Finset.range (L + 1),
            q ^ ((mk.1 + 1).choose 2 + (mk.1 + mk.2 + 1).choose 2) *
              qTrinomPair q (L : ℤ) (mk.1 : ℤ) (mk.2 : ℤ) *
              qBinomZ q (mk.2 : ℤ) (((mk.2 : ℤ) - a) / 2) := by
      rw [Finset.sum_product_right]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [cTransform_def, Finset.sum_mul]
    rw [hprod, ← Finset.sum_filter_add_sum_filter_not
      (Finset.range (L + 1) ×ˢ Finset.range (L + 1)) (fun mk ↦ ((mk.2 : ℤ) - a) % 2 = 0)]
    congr 1
    refine Finset.sum_congr (by
      ext mk
      simp only [Finset.mem_filter]
      rcases Int.emod_two_eq_zero_or_one ((mk.2 : ℤ) - a) with h | h <;> simp [h]) fun _ _ ↦ rfl
  rw [hsplit, sum_c_branch q L a 0 le_rfl (by decide), sum_c_branch q L a 1 (by decide) le_rfl,
    ← Finset.sum_add_distrib]
  have hcomb :
      ∑ r ∈ Finset.Icc (0 : ℤ) (L : ℤ),
        (q ^ (triInt r + triInt (r + a + 0)).natAbs * qBinomZ q (L : ℤ) (r + a + 0) *
            qBinomZ q (L : ℤ) r +
          q ^ (triInt r + triInt (r + a + 1)).natAbs * qBinomZ q (L : ℤ) (r + a + 1) *
            qBinomZ q (L : ℤ) r) =
      q ^ (triInt a).natAbs *
        ∑ r ∈ Finset.Icc (0 : ℤ) (L : ℤ),
          q ^ (r * (((L : ℤ) + 1) - ((L : ℤ) - a) + r)).natAbs *
            qBinomZ q (L : ℤ) r * qBinomZ q ((L : ℤ) + 1) (((L : ℤ) - a) - r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr' := Finset.mem_Icc.mp hr
    have hsym : qBinomZ q ((L : ℤ) + 1) (((L : ℤ) - a) - r) =
        qBinomZ q ((L : ℤ) + 1) (r + a + 1) := by
      rw [← qBinomZ_sub_self q ((L : ℤ) + 1) (((L : ℤ) - a) - r)]
      congr 1; ring
    rw [hsym, add_zero]
    have hsucc := triInt_succ (r + a)
    rcases lt_trichotomy (r + a + 1) 0 with hneg | hzero | hpos
    · rw [qBinomZ_of_neg_right q _ (by omega : r + a < 0),
        qBinomZ_of_neg_right q _ hneg, qBinomZ_of_neg_right q _ hneg]
      ring
    · have h0 : r + a + 1 = 0 := hzero
      have hm1 : r + a = -1 := by omega
      rw [h0, hm1, qBinomZ_of_neg_right q _ (by omega : (-1 : ℤ) < 0),
        qBinomZ_zero_right q (by omega : (0 : ℤ) ≤ L),
        qBinomZ_zero_right q (by omega : (0 : ℤ) ≤ (L : ℤ) + 1),
        triInt_zero, add_zero]
      have htr_eq : triInt r = triInt a + r * (((L : ℤ) + 1) - ((L : ℤ) - a) + r) := by
        have hx : r + a = -1 := hm1
        have h1 : 2 * triInt r = r * (r + 1) := two_mul_triInt r
        have h2 : 2 * triInt a = a * (a + 1) := two_mul_triInt a
        linarith [show r * (r + 1) = a * (a + 1) + 2 * (r * (((L : ℤ) + 1) - ((L : ℤ) - a) + r))
          from by rw [show a = -1 - r by omega]; ring]
      have htr_nn : 0 ≤ triInt r := triInt_nonneg r
      have ha_nn : 0 ≤ triInt a := triInt_nonneg a
      have hr_nn : 0 ≤ r * (((L : ℤ) + 1) - ((L : ℤ) - a) + r) := by
        have hrr : ((L : ℤ) + 1) - ((L : ℤ) - a) + r = 0 := by omega
        rw [hrr, mul_zero]
      have hexp : (triInt r).natAbs =
          (triInt a).natAbs + (r * (((L : ℤ) + 1) - ((L : ℤ) - a) + r)).natAbs := by omega
      rw [hexp, pow_add]; ring
    · have hrec := qBinomZ_recurrence_of_pos q (by omega : 0 < (L : ℤ) + 1) (r + a + 1)
      rw [show (L : ℤ) + 1 - 1 = (L : ℤ) by ring, show r + a + 1 - 1 = r + a by ring] at hrec
      have htr1 : 0 ≤ triInt r := triInt_nonneg r
      have htr2 : 0 ≤ triInt (r + a) := triInt_nonneg (r + a)
      have ha_nn : 0 ≤ triInt a := triInt_nonneg a
      have hexp1 : (triInt r + triInt (r + a + 1)).natAbs =
          (triInt r + triInt (r + a)).natAbs + (r + a + 1).natAbs := by omega
      have hZ2 : 2 * (triInt r + triInt (r + a)) =
          2 * (triInt a + r * (((L : ℤ) + 1) - ((L : ℤ) - a) + r)) := by
        have hm1 := two_mul_triInt r
        have hm2 := two_mul_triInt (r + a)
        have hm3 := two_mul_triInt a
        rw [mul_add 2 (triInt r), hm1, hm2, mul_add 2 (triInt a), hm3]; ring
      have hZ : triInt r + triInt (r + a) =
          triInt a + r * (((L : ℤ) + 1) - ((L : ℤ) - a) + r) := by linarith
      have hr_nn : 0 ≤ r * (((L : ℤ) + 1) - ((L : ℤ) - a) + r) :=
        mul_nonneg hr'.1 (by omega)
      have hexp2 : (triInt r + triInt (r + a)).natAbs =
          (triInt a).natAbs + (r * (((L : ℤ) + 1) - ((L : ℤ) - a) + r)).natAbs := by omega
      rw [hexp1, pow_add, hexp2, pow_add]
      calc
        q ^ (triInt a).natAbs * q ^ (r * (((L : ℤ) + 1) - ((L : ℤ) - a) + r)).natAbs *
              qBinomZ q (L : ℤ) (r + a) * qBinomZ q (L : ℤ) r +
            q ^ (triInt a).natAbs * q ^ (r * (((L : ℤ) + 1) - ((L : ℤ) - a) + r)).natAbs *
              q ^ (r + a + 1).natAbs * qBinomZ q (L : ℤ) (r + a + 1) * qBinomZ q (L : ℤ) r
          = q ^ (triInt a).natAbs * q ^ (r * (((L : ℤ) + 1) - ((L : ℤ) - a) + r)).natAbs *
              qBinomZ q (L : ℤ) r *
              (q ^ (r + a + 1).natAbs * qBinomZ q (L : ℤ) (r + a + 1) +
                qBinomZ q (L : ℤ) (r + a)) := by ring
        _ = q ^ (triInt a).natAbs *
              (q ^ (r * (((L : ℤ) + 1) - ((L : ℤ) - a) + r)).natAbs *
                qBinomZ q (L : ℤ) r * qBinomZ q ((L : ℤ) + 1) (r + a + 1)) := by
            rw [← hrec]; ring
  have hc := sum_qBinomZ_cauchy q L (L + 1) ((L : ℤ) - a)
  push_cast at hc
  rw [hcomb, hc]
  congr 2; ring

end TransformIdentities

section LinearCombinationTransforms
open scoped Polynomial

/-- Linear-combination $C$-transformation identity: if
$F_k = \sum_{j = -B}^B \alpha(j) \binom{k}{\lfloor (k - j) / 2 \rfloor}_q$ for all $k \le L$,
then $\sum_{k = 0}^L C_{L, k}(q) F_k =
\sum_{j = -B}^B \alpha(j) q^{T(j)} \binom{2 L + 1}{L - j}_q$. -/
theorem sum_cTransform_mul_sum {A : Type*} [CommSemiring A] (q : A) (L B : ℕ)
    (α : ℤ → A) (F : ℕ → A)
    (hF : ∀ k, k ≤ L →
      F k = ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), α j * qBinomZ q (k : ℤ) (((k : ℤ) - j) / 2)) :
    ∑ k ∈ Finset.range (L + 1), cTransform q L k * F k =
      ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
        α j * q ^ (triInt j).natAbs * qBinomZ q (2 * (L : ℤ) + 1) ((L : ℤ) - j) := by
  have h1 :
      ∑ k ∈ Finset.range (L + 1), cTransform q L k * F k =
        ∑ k ∈ Finset.range (L + 1),
          ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
            α j * (cTransform q L k * qBinomZ q (k : ℤ) (((k : ℤ) - j) / 2)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hF k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum, sum_cTransform_mul_qBinomZ]; ring

/-- Linear-combination $W$-transformation identity: if
$F_k = \sum_{j = -B}^B \alpha(j) \binom{2 k}{k - j}_q$ for all $k$ with $2 k \le L$, then
$\sum_{k = 0}^L W_{L, k}(q) F_k =
\sum_{j = -B}^B \alpha(j) q^{2 j^2} \binom{2 L}{L - 2 j}_q$. -/
theorem sum_wTransform_mul_sum {A : Type*} [CommSemiring A] (q : A) (L B : ℕ)
    (α : ℤ → A) (F : ℕ → A)
    (hF : ∀ k, 2 * k ≤ L →
      F k = ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), α j * qBinomZ q (2 * (k : ℤ)) ((k : ℤ) - j)) :
    ∑ k ∈ Finset.range (L + 1), wTransform q L k * F k =
      ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
        α j * q ^ (2 * j * j).natAbs * qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j) := by
  have h1 :
      ∑ k ∈ Finset.range (L + 1), wTransform q L k * F k =
        ∑ k ∈ Finset.range (L + 1),
          ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
            α j * (wTransform q L k * qBinomZ q (2 * (k : ℤ)) ((k : ℤ) - j)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : 2 * k ≤ L
    · rw [hF k hk, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    · have hw : wTransform q L k = 0 := wTransform_eq_zero_of_lt q (by omega)
      simp [hw]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum, sum_wTransform_mul_qBinomZ]; ring

/-- Linear-combination $O$-transformation identity: if
$F_k = \sum_{j = -B}^B \alpha(j) \binom{2 k + 1}{k - j}_q$ for all $k$ with $2 k + 1 \le L$, then
$\sum_{k = 0}^L O_{L, k}(q) F_k =
\sum_{j = -B}^B \alpha(j) q^{4 T(j)} \binom{2 L}{L - 2 j - 1}_q$. -/
theorem sum_oTransform_mul_sum {A : Type*} [CommSemiring A] (q : A) (L B : ℕ)
    (α : ℤ → A) (F : ℕ → A)
    (hF : ∀ k, 2 * k + 1 ≤ L →
      F k = ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
        α j * qBinomZ q (2 * (k : ℤ) + 1) ((k : ℤ) - j)) :
    ∑ k ∈ Finset.range (L + 1), oTransform q L k * F k =
      ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
        α j * q ^ (4 * (triInt j).natAbs) * qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j - 1) := by
  have h1 :
      ∑ k ∈ Finset.range (L + 1), oTransform q L k * F k =
        ∑ k ∈ Finset.range (L + 1),
          ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
            α j * (oTransform q L k * qBinomZ q (2 * (k : ℤ) + 1) ((k : ℤ) - j)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : 2 * k + 1 ≤ L
    · rw [hF k hk, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    · have ho : oTransform q L k = 0 := oTransform_eq_zero_of_lt q (by omega)
      simp [ho]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum, sum_oTransform_mul_qBinomZ]; ring

/-- Positivity preservation for Berkovich's $C$-transformation over ordered commutative semirings:
if $F_k \in R[X]$ has nonnegative coefficients for all $k \le L$ and admits a representation as
$\sum_{j = -B}^B \alpha(j) \binom{k}{\lfloor (k - j) / 2 \rfloor}_X$, then
$\sum_{j = -B}^B \alpha(j) X^{T(j)} \binom{2 L + 1}{L - j}_X$ has nonnegative coefficients. -/
theorem hasNonnegCoeffs_sum_polyCTransform (R : Type*) [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] (L B : ℕ) (α : ℤ → R[X]) (F : ℕ → R[X])
    (hF : ∀ k, k ≤ L →
      F k = ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
        α j * polyQBinomZ R (k : ℤ) (((k : ℤ) - j) / 2))
    (hnn : ∀ k, k ≤ L → (F k).HasNonnegCoeffs) :
    (∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
      α j * (Polynomial.X : R[X]) ^ (triInt j).natAbs *
        polyQBinomZ R (2 * (L : ℤ) + 1) ((L : ℤ) - j)).HasNonnegCoeffs := by
  have heq := sum_cTransform_mul_sum (Polynomial.X : R[X]) L B α F fun k hk ↦ by
    simpa only [polyQBinomZ_def] using hF k hk
  simp only [polyQBinomZ_def]
  rw [← heq]
  refine Polynomial.HasNonnegCoeffs.sum _ fun k hk ↦ ?_
  have hkL : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simpa only [polyCTransform_def] using (hasNonnegCoeffs_polyCTransform R L k).mul (hnn k hkL)

/-- Positivity preservation for Warnaar's $W$-transformation over ordered commutative semirings. -/
theorem hasNonnegCoeffs_sum_polyWTransform (R : Type*) [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] (L B : ℕ) (α : ℤ → R[X]) (F : ℕ → R[X])
    (hF : ∀ k, 2 * k ≤ L →
      F k = ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
        α j * polyQBinomZ R (2 * (k : ℤ)) ((k : ℤ) - j))
    (hnn : ∀ k, 2 * k ≤ L → (F k).HasNonnegCoeffs) :
    (∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
      α j * (Polynomial.X : R[X]) ^ (2 * j * j).natAbs *
        polyQBinomZ R (2 * (L : ℤ)) ((L : ℤ) - 2 * j)).HasNonnegCoeffs := by
  have heq := sum_wTransform_mul_sum (Polynomial.X : R[X]) L B α F fun k hk ↦ by
    simpa only [polyQBinomZ_def] using hF k hk
  simp only [polyQBinomZ_def]
  rw [← heq]
  refine Polynomial.HasNonnegCoeffs.sum _ fun k _ ↦ ?_
  by_cases hk : 2 * k ≤ L
  · simpa only [polyWTransform_def] using (hasNonnegCoeffs_polyWTransform R L k).mul (hnn k hk)
  · rw [wTransform_eq_zero_of_lt _ (by omega : L < 2 * k), zero_mul]
    exact Polynomial.hasNonnegCoeffs_zero

/-- Positivity preservation for the odd $O$-transformation over ordered commutative semirings. -/
theorem hasNonnegCoeffs_sum_polyOTransform (R : Type*) [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] (L B : ℕ) (α : ℤ → R[X]) (F : ℕ → R[X])
    (hF : ∀ k, 2 * k + 1 ≤ L →
      F k = ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
        α j * polyQBinomZ R (2 * (k : ℤ) + 1) ((k : ℤ) - j))
    (hnn : ∀ k, 2 * k + 1 ≤ L → (F k).HasNonnegCoeffs) :
    (∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
      α j * (Polynomial.X : R[X]) ^ (4 * (triInt j).natAbs) *
        polyQBinomZ R (2 * (L : ℤ)) ((L : ℤ) - 2 * j - 1)).HasNonnegCoeffs := by
  have heq := sum_oTransform_mul_sum (Polynomial.X : R[X]) L B α F fun k hk ↦ by
    simpa only [polyQBinomZ_def] using hF k hk
  simp only [polyQBinomZ_def]
  rw [← heq]
  refine Polynomial.HasNonnegCoeffs.sum _ fun k _ ↦ ?_
  by_cases hk : 2 * k + 1 ≤ L
  · simpa only [polyOTransform_def] using (hasNonnegCoeffs_polyOTransform R L k).mul (hnn k hk)
  · rw [oTransform_eq_zero_of_lt _ (by omega : L < 2 * k + 1), zero_mul]
    exact Polynomial.hasNonnegCoeffs_zero

end LinearCombinationTransforms

section ConcreteWitnesses
open scoped Polynomial

/-- Positive evaluation of Warnaar's $W$-kernel: $W_{2, 1}(X) = X^2$ in $\mathbb{Z}[X]$. -/
theorem polyWTransform_two_one_eq : polyWTransform ℤ 2 1 = (Polynomial.X : ℤ[X]) ^ 2 := by
  rw [polyWTransform_def, wTransform_def,
    show Finset.range 3 = {0, 1, 2} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [qTrinomPair_def]

/-- Positive evaluation of the odd $O$-kernel: $O_{3, 1}(X) = X^4$ in $\mathbb{Z}[X]$. -/
theorem polyOTransform_three_one_eq : polyOTransform ℤ 3 1 = (Polynomial.X : ℤ[X]) ^ 4 := by
  rw [polyOTransform_def, oTransform_def,
    show Finset.range 4 = {0, 1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [qTrinomPair_def]

end ConcreteWitnesses

end PositivityTransforms

end QAnalogue
