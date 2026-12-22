module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic

/-!
# Binomial `h`-Vector Formulas, Dual Face Reconstruction, and Join Multiplicativity

Explicit binomial formulas for simplicial `h`-numbers, dual polynomial and augmented face-count
reconstruction from the `h`-vector, boundary evaluations `h_0`, `h_1`, `∑ h_k`, and `h_d`,
simplicial join multiplicativity for `f`- and `h`-polynomials (and `h`-number convolution), and
cone invariance of `h`-polynomials and `h`-numbers.

## Main declarations

- `PreAbstractSimplicialComplex.hNumber_eq_sum`,
  `PreAbstractSimplicialComplex.hNumber_eq_zero_of_lt`,
  `PreAbstractSimplicialComplex.fPolynomial_eq_sum_hNumber`,
  `PreAbstractSimplicialComplex.augFaceCount_eq_sum_hNumber`.
- `PreAbstractSimplicialComplex.hNumber_zero`, `PreAbstractSimplicialComplex.hNumber_one`,
  `PreAbstractSimplicialComplex.eval_one_hPolynomial`, `PreAbstractSimplicialComplex.sum_hNumber`,
  `PreAbstractSimplicialComplex.hNumber_self`.
- `PreAbstractSimplicialComplex.fPolynomial_join`, `PreAbstractSimplicialComplex.hPolynomial_join`,
  `PreAbstractSimplicialComplex.hNumber_join`, `PreAbstractSimplicialComplex.hPolynomial_cone`,
  `PreAbstractSimplicialComplex.hNumber_cone`.
-/

public section

namespace PreAbstractSimplicialComplex

section BinomialAndJoin

variable {ι : Type*}

private theorem mem_faces_iff {K : PreAbstractSimplicialComplex ι} {σ : Finset ι} :
    σ ∈ K.faces ↔ σ ∈ K := Iff.rfl

private theorem coeff_linear_pow (a b : ℤ) (n m : ℕ) :
    ((Polynomial.C b * Polynomial.X + Polynomial.C a : Polynomial ℤ) ^ n).coeff m =
      if m ≤ n then b ^ m * a ^ (n - m) * (n.choose m : ℤ) else 0 := by
  rw [(Commute.all (Polynomial.C b * Polynomial.X) (Polynomial.C a)).add_pow,
    Polynomial.finsetSum_coeff]
  have hterm (j : ℕ) :
      ((Polynomial.C b * Polynomial.X : Polynomial ℤ) ^ j * Polynomial.C a ^ (n - j) *
        (n.choose j : Polynomial ℤ)).coeff m =
        if m = j then b ^ j * a ^ (n - j) * (n.choose j : ℤ) else 0 := by
    rw [mul_pow, ← map_pow, ← map_pow, ← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C,
      mul_right_comm, ← map_mul, Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> ring
  simp_rw [hterm]
  by_cases hm : m ≤ n
  · rw [ite_eq_left hm, Finset.sum_eq_single m]
    · simp
    · exact fun _ _ hjm ↦ ite_eq_right hjm.symm
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hmem
  · rw [ite_eq_right hm]
    exact Finset.sum_eq_zero fun j hj ↦ ite_eq_right (by have := Finset.mem_range.mp hj; omega)

private theorem coeff_one_sub_X_pow (n m : ℕ) :
    ((1 - Polynomial.X : Polynomial ℤ) ^ n).coeff m =
      if m ≤ n then (-1 : ℤ) ^ m * (n.choose m : ℤ) else 0 := by
  rw [show (1 - Polynomial.X : Polynomial ℤ) = Polynomial.C (-1) * Polynomial.X + Polynomial.C 1 by
    simp [sub_eq_neg_add], coeff_linear_pow]; simp

private theorem coeff_one_add_X_pow (n m : ℕ) :
    ((1 + Polynomial.X : Polynomial ℤ) ^ n).coeff m =
      if m ≤ n then (n.choose m : ℤ) else 0 := by
  rw [show (1 + Polynomial.X : Polynomial ℤ) = Polynomial.C 1 * Polynomial.X + Polynomial.C 1 by
    simp [add_comm], coeff_linear_pow]; simp

/-- Explicit binomial formula for `h_k(K, d)` when `k ≤ d`. -/
theorem hNumber_eq_sum {K : PreAbstractSimplicialComplex ι} {d k : ℕ} (hk : k ≤ d) :
    K.hNumber d k =
      ∑ i ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ (k - i) * ((d - i).choose (k - i) : ℤ) * (K.augFaceCount i : ℤ) := by
  rw [hNumber_def, hPolynomial_def, Polynomial.finsetSum_coeff,
    ← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hk 1))]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', ite_eq_left hik,
      coeff_one_sub_X_pow, ite_eq_left (Nat.sub_le_sub_right hk i)]; ring
  · intro i _ hik
    have hi' : ¬ i ≤ k := fun h ↦ hik (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', ite_eq_right hi', mul_zero]

/-- For `d < k`, the `k`-th `h`-number `h_k(K, d)` vanishes. -/
theorem hNumber_eq_zero_of_lt {K : PreAbstractSimplicialComplex ι} {d k : ℕ} (hk : d < k) :
    K.hNumber d k = 0 := by
  rw [hNumber_def, hPolynomial_def, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have := Finset.mem_range.mp hi
  rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  split_ifs with hik
  · rw [coeff_one_sub_X_pow, ite_eq_right (by omega), mul_zero]
  · exact mul_zero _

/-- Dual polynomial reconstruction: `F_{K, d}(X) = ∑_{k = 0}^d h_k(K, d) X^k (1 + X)^{d - k}`. -/
theorem fPolynomial_eq_sum_hNumber (K : PreAbstractSimplicialComplex ι) (d : ℕ) :
    K.fPolynomial d =
      ∑ k ∈ Finset.range (d + 1),
        Polynomial.C (K.hNumber d k) * Polynomial.X ^ k * (1 + Polynomial.X) ^ (d - k) := by
  symm
  let g (i k : ℕ) : Polynomial ℤ :=
    Polynomial.C (K.augFaceCount i : ℤ) * Polynomial.X ^ i *
      ((-Polynomial.X) ^ (k - i) * (1 + Polynomial.X) ^ (d - k) *
        ((d - i).choose (k - i) : Polynomial ℤ))
  have hstep : ∀ k ∈ Finset.range (d + 1),
      Polynomial.C (K.hNumber d k) * Polynomial.X ^ k * (1 + Polynomial.X) ^ (d - k) =
        ∑ i ∈ Finset.range (d + 1), if i ≤ k then g i k else 0 := fun k hk ↦ by
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hNumber_eq_sum hkd, map_sum, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hkd 1))
        (fun i _ hik ↦ ite_eq_right fun h ↦ hik (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [ite_eq_left hik]
    have hX : (Polynomial.X : Polynomial ℤ) ^ k = Polynomial.X ^ i * Polynomial.X ^ (k - i) := by
      rw [← pow_add, Nat.add_sub_of_le hik]
    have hneg : (-Polynomial.X : Polynomial ℤ) ^ (k - i) =
        Polynomial.C ((-1 : ℤ) ^ (k - i)) * Polynomial.X ^ (k - i) := by
      rw [show (-Polynomial.X : Polynomial ℤ) = Polynomial.C (-1) * Polynomial.X by simp,
        mul_pow, ← map_pow]
    dsimp only [g]; rw [hX, hneg, ← Polynomial.C_eq_natCast]; simp only [map_mul]; ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm, fPolynomial_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [show d + 1 = i + (d - i + 1) by omega, Finset.sum_range_add,
    Finset.sum_eq_zero fun k hk ↦ ite_eq_right (by have := Finset.mem_range.mp hk; omega), zero_add]
  have htail : (∑ m ∈ Finset.range (d - i + 1), if i ≤ i + m then g i (i + m) else 0) =
      Polynomial.C (K.augFaceCount i : ℤ) * Polynomial.X ^ i *
        ∑ m ∈ Finset.range (d - i + 1),
          (-Polynomial.X) ^ m * (1 + Polynomial.X) ^ (d - i - m) *
            ((d - i).choose m : Polynomial ℤ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [ite_eq_left (Nat.le_add_right i m)]; dsimp only [g]
    rw [Nat.add_sub_cancel_left, Nat.sub_add_eq]
  rw [htail, ← (Commute.all (-Polynomial.X : Polynomial ℤ) (1 + Polynomial.X)).add_pow,
    show (-Polynomial.X : Polynomial ℤ) + (1 + Polynomial.X) = 1 by ring, one_pow, mul_one]

/-- Dual face reconstruction:
`\tilde{f}_j(K) = ∑_{k = 0}^j \binom{d - k}{j - k} h_k(K, d)` for `j ≤ d`. -/
theorem augFaceCount_eq_sum_hNumber {K : PreAbstractSimplicialComplex ι} {d j : ℕ} (hj : j ≤ d) :
    (K.augFaceCount j : ℤ) =
      ∑ k ∈ Finset.range (j + 1), ((d - k).choose (j - k) : ℤ) * K.hNumber d k := by
  have hc := congrArg (fun p ↦ p.coeff j) (fPolynomial_eq_sum_hNumber K d)
  rw [coeff_fPolynomial, ite_eq_left hj, Polynomial.finsetSum_coeff] at hc
  rw [hc, ← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hj 1))]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', ite_eq_left hkj,
      coeff_one_add_X_pow, ite_eq_left (Nat.sub_le_sub_right hj k), mul_comm]
  · intro k _ hkj
    have hk' : ¬ k ≤ j := fun h ↦ hkj (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', ite_eq_right hk', mul_zero]

/-- At index `0`, `h_0(K, d) = 1` for every rank `d`. -/
@[simp, grind =]
theorem hNumber_zero (K : PreAbstractSimplicialComplex ι) (d : ℕ) : K.hNumber d 0 = 1 := by
  rw [hNumber_eq_sum (Nat.zero_le d)]; simp

/-- At index `1` with `1 ≤ d`, `h_1(K, d) = f_0(K) - d`. -/
theorem hNumber_one {K : PreAbstractSimplicialComplex ι} {d : ℕ} (hd : 1 ≤ d) :
    K.hNumber d 1 = (K.faceCount 0 : ℤ) - d := by
  rw [hNumber_eq_sum hd, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, Nat.choose_one_right, Nat.choose_zero_right,
    augFaceCount_zero, augFaceCount_succ]; ring

/-- For `1 ≤ d`, evaluating `H_{K, d}(X)` at `X = 1` yields `f_{d - 1}(K)`. -/
theorem eval_one_hPolynomial {K : PreAbstractSimplicialComplex ι} {d : ℕ} (hd : 1 ≤ d) :
    (K.hPolynomial d).eval 1 = (K.faceCount (d - 1) : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [hPolynomial_def, ← Polynomial.coe_evalRingHom, map_sum, Finset.sum_eq_single (m + 1)]
  · simp
  · intro i hi hid
    have hlt : i < m + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hid
    simp [zero_pow (by omega : m + 1 - i ≠ 0)]
  · exact fun hdmem ↦ absurd (Finset.self_mem_range_succ (m + 1)) hdmem

/-- For `1 ≤ d`, `∑_{k = 0}^d h_k(K, d) = f_{d - 1}(K)`. -/
theorem sum_hNumber {K : PreAbstractSimplicialComplex ι} {d : ℕ} (hd : 1 ≤ d) :
    ∑ k ∈ Finset.range (d + 1), K.hNumber d k = (K.faceCount (d - 1) : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  simpa [Nat.choose_self] using
    (augFaceCount_eq_sum_hNumber (K := K) (d := m + 1) (j := m + 1) le_rfl).symm

/-- For `K` finite with face cardinality at most `d`, `h_d(K, d) = (-1)^{d + 1} \tilde{χ}(K)`. -/
theorem hNumber_self {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.faces.Finite) (hd : ∀ σ ∈ K, σ.card ≤ d) :
    K.hNumber d d = (-1 : ℤ) ^ (d + 1) * K.reducedEulerChar := by
  rw [hNumber_eq_sum le_rfl, reducedEulerChar_def, eulerChar_eq_sum_faceCount hK hd,
    Finset.sum_range_succ']
  simp only [Nat.sub_zero, Nat.choose_self, Nat.cast_one, mul_one, augFaceCount_zero,
    augFaceCount_succ]
  rw [mul_sub, mul_one, Finset.mul_sum]
  have hpow0 : (-1 : ℤ) ^ d = -((-1 : ℤ) ^ (d + 1)) := by rw [pow_succ]; ring
  have hpow (k : ℕ) (hk : k ∈ Finset.range d) :
      (-1 : ℤ) ^ (d - (k + 1)) * (K.faceCount k : ℤ) =
        (-1 : ℤ) ^ (d + 1) * ((-1 : ℤ) ^ k * (K.faceCount k : ℤ)) := by
    have hkd : k + 1 ≤ d := Finset.mem_range.mp hk
    have hp : (-1 : ℤ) ^ (d + 1) * (-1 : ℤ) ^ k = (-1 : ℤ) ^ (d - (k + 1)) := by
      calc (-1 : ℤ) ^ (d + 1) * (-1 : ℤ) ^ k
          = (-1 : ℤ) ^ ((d - (k + 1)) + (k + 1)) * (-1 : ℤ) ^ (k + 1) := by
            rw [Nat.sub_add_cancel hkd, pow_succ, pow_succ']; ring
        _ = (-1 : ℤ) ^ (d - (k + 1)) * ((-1 : ℤ) * (-1 : ℤ)) ^ (k + 1) := by
            rw [pow_add, mul_assoc, ← mul_pow]
        _ = (-1 : ℤ) ^ (d - (k + 1)) := by norm_num
    rw [← mul_assoc, hp]
  rw [Finset.sum_congr rfl hpow, hpow0]; ring

end BinomialAndJoin

section JoinMultiplicativity

private theorem exists_augFaces_join {α β : Type*} {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β} {d₁ d₂ : ℕ}
    (hK : K.faces.Finite) (hL : L.faces.Finite)
    (hd₁ : ∀ σ ∈ K, σ.card ≤ d₁) (hd₂ : ∀ τ ∈ L, τ.card ≤ d₂) :
    ∃ (A₁ : Finset (Finset α)) (A₂ : Finset (Finset β)) (e : Finset α × Finset β ↪ Finset (α ⊕ β)),
      (∀ p, e p = p.1.disjSum p.2) ∧
      (∀ s, s ∈ A₁ ↔ s = ∅ ∨ s ∈ K) ∧
      (∀ t, t ∈ A₂ ↔ t = ∅ ∨ t ∈ L) ∧
      (∀ ω, ω ∈ (A₁ ×ˢ A₂).map e ↔ ω = ∅ ∨ ω ∈ K.join L) ∧
      (∀ ω ∈ K.join L, ω.card ≤ d₁ + d₂) := by
  classical
  let A₁ : Finset (Finset α) := insert ∅ hK.toFinset
  let A₂ : Finset (Finset β) := insert ∅ hL.toFinset
  let e : Finset α × Finset β ↪ Finset (α ⊕ β) :=
    ⟨fun p ↦ p.1.disjSum p.2, Finset.sumEquiv.symm.injective⟩
  have hA₁ : ∀ s, s ∈ A₁ ↔ s = ∅ ∨ s ∈ K := fun s ↦ by
    simp [A₁, Set.Finite.mem_toFinset, mem_faces_iff]
  have hA₂ : ∀ t, t ∈ A₂ ↔ t = ∅ ∨ t ∈ L := fun t ↦ by
    simp [A₂, Set.Finite.mem_toFinset, mem_faces_iff]
  refine ⟨A₁, A₂, e, fun _ ↦ rfl, hA₁, hA₂, fun ω ↦ ?_, fun ω hω ↦ ?_⟩
  · have hmem : ω ∈ (A₁ ×ˢ A₂).map e ↔ ω.toLeft ∈ A₁ ∧ ω.toRight ∈ A₂ := by
      simp only [Finset.mem_map, Finset.mem_product]
      refine ⟨?_, fun h ↦ ⟨(ω.toLeft, ω.toRight), h, Finset.toLeft_disjSum_toRight⟩⟩
      rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
      change (s.disjSum t).toLeft ∈ A₁ ∧ (s.disjSum t).toRight ∈ A₂
      simpa using ⟨hs, ht⟩
    rw [hmem, hA₁, hA₂, mem_join_iff]
    by_cases hω : ω = ∅
    · subst hω; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨Or.inl rfl, Or.inl rfl⟩⟩
    · simp [hω, Finset.ne_empty_iff_nonempty.mp hω]
  · obtain ⟨_, hleft, hright⟩ := mem_join_iff.mp hω
    have hl : ω.toLeft.card ≤ d₁ := hleft.elim (fun h ↦ by simp [h]) (hd₁ _)
    have hr : ω.toRight.card ≤ d₂ := hright.elim (fun h ↦ by simp [h]) (hd₂ _)
    have hcard : ω.card = ω.toLeft.card + ω.toRight.card := by
      conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := ω), Finset.card_disjSum]
    omega

/-- Simplicial join multiplicativity: `F_{K * L, d₁ + d₂}(X) = F_{K, d₁}(X) * F_{L, d₂}(X)`. -/
theorem fPolynomial_join {α β : Type*} {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β} {d₁ d₂ : ℕ}
    (hK : K.faces.Finite) (hL : L.faces.Finite)
    (hd₁ : ∀ σ ∈ K, σ.card ≤ d₁) (hd₂ : ∀ τ ∈ L, τ.card ≤ d₂) :
    (K.join L).fPolynomial (d₁ + d₂) = K.fPolynomial d₁ * L.fPolynomial d₂ := by
  obtain ⟨A₁, A₂, e, he, hA₁, hA₂, hA, hd⟩ := exists_augFaces_join hK hL hd₁ hd₂
  rw [fPolynomial_eq_sum_augFaces hA hd, fPolynomial_eq_sum_augFaces hA₁ hd₁,
    fPolynomial_eq_sum_augFaces hA₂ hd₂, Finset.sum_map, Finset.sum_product, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by
    rw [he, Finset.card_disjSum, pow_add]

/-- Simplicial join multiplicativity: `H_{K * L, d₁ + d₂}(X) = H_{K, d₁}(X) * H_{L, d₂}(X)`. -/
theorem hPolynomial_join {α β : Type*} {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β} {d₁ d₂ : ℕ}
    (hK : K.faces.Finite) (hL : L.faces.Finite)
    (hd₁ : ∀ σ ∈ K, σ.card ≤ d₁) (hd₂ : ∀ τ ∈ L, τ.card ≤ d₂) :
    (K.join L).hPolynomial (d₁ + d₂) = K.hPolynomial d₁ * L.hPolynomial d₂ := by
  obtain ⟨A₁, A₂, e, he, hA₁, hA₂, hA, hd⟩ := exists_augFaces_join hK hL hd₁ hd₂
  rw [hPolynomial_eq_sum_augFaces hA hd, hPolynomial_eq_sum_augFaces hA₁ hd₁,
    hPolynomial_eq_sum_augFaces hA₂ hd₂, Finset.sum_map, Finset.sum_product, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ Finset.sum_congr rfl fun t ht ↦ ?_
  have hsle : s.card ≤ d₁ := ((hA₁ s).mp hs).elim (fun h ↦ by simp [h]) (hd₁ s)
  have htle : t.card ≤ d₂ := ((hA₂ t).mp ht).elim (fun h ↦ by simp [h]) (hd₂ t)
  rw [he, Finset.card_disjSum, show d₁ + d₂ - (s.card + t.card) = (d₁ - s.card) + (d₂ - t.card)
    by omega, pow_add, pow_add]; ring

/-- Convolution formula `h_k(K * L, d₁ + d₂) = ∑_{a + b = k} h_a(K, d₁) h_b(L, d₂)`. -/
theorem hNumber_join {α β : Type*} {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β} {d₁ d₂ : ℕ}
    (hK : K.faces.Finite) (hL : L.faces.Finite)
    (hd₁ : ∀ σ ∈ K, σ.card ≤ d₁) (hd₂ : ∀ τ ∈ L, τ.card ≤ d₂) (k : ℕ) :
    (K.join L).hNumber (d₁ + d₂) k =
      ∑ p ∈ Finset.antidiagonal k, K.hNumber d₁ p.1 * L.hNumber d₂ p.2 := by
  rw [hNumber_def, hPolynomial_join hK hL hd₁ hd₂, Polynomial.coeff_mul]
  simp only [coeff_hPolynomial]

private theorem cone_eq_join_top {α : Type*} (K : PreAbstractSimplicialComplex α) :
    cone K = K.join (⊤ : PreAbstractSimplicialComplex PUnit) := by
  refine SetLike.ext fun ω ↦ ?_
  rw [mem_cone_iff, mem_join_iff]
  exact ⟨fun ⟨hne, hl⟩ ↦ ⟨hne, hl, ω.toRight.eq_empty_or_nonempty⟩, fun ⟨hne, hl, _⟩ ↦ ⟨hne, hl⟩⟩

private theorem hPolynomial_top_punit :
    (⊤ : PreAbstractSimplicialComplex PUnit).hPolynomial 1 = 1 := by
  have hf0 : (⊤ : PreAbstractSimplicialComplex PUnit).faceCount 0 = 1 := by
    have heq : {σ : Finset PUnit | σ ∈ (⊤ : PreAbstractSimplicialComplex PUnit) ∧ σ.card = 1} =
        {{PUnit.unit}} := by
      ext σ; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun ⟨_, hc⟩ ↦ ?_, fun h ↦ ⟨h ▸ Finset.singleton_nonempty _, h ▸ rfl⟩⟩
      obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hc
      exact congrArg singleton (Subsingleton.elim u PUnit.unit)
    rw [faceCount_def, heq, Set.ncard_singleton]
  rw [hPolynomial_def, Finset.sum_range_succ, Finset.sum_range_one, augFaceCount_zero,
    augFaceCount_succ, hf0]; simp only [Nat.cast_one, map_one]; ring

/-- Coning a finite precomplex `K` of face cardinality `≤ d` preserves `H_{K, d}(X)`. -/
theorem hPolynomial_cone {α : Type*} {K : PreAbstractSimplicialComplex α} {d : ℕ}
    (hK : K.faces.Finite) (hd : ∀ σ ∈ K, σ.card ≤ d) :
    (cone K).hPolynomial (d + 1) = K.hPolynomial d := by
  rw [cone_eq_join_top, hPolynomial_join hK (Set.toFinite _) hd
    (fun τ _ ↦ by simpa using Finset.card_le_univ τ), hPolynomial_top_punit, mul_one]

/-- Coning a finite precomplex `K` of face cardinality `≤ d` preserves all `h`-numbers. -/
theorem hNumber_cone {α : Type*} {K : PreAbstractSimplicialComplex α} {d : ℕ}
    (hK : K.faces.Finite) (hd : ∀ σ ∈ K, σ.card ≤ d) (k : ℕ) :
    (cone K).hNumber (d + 1) k = K.hNumber d k := by
  rw [hNumber_def, hPolynomial_cone hK hd, ← hNumber_def]

end JoinMultiplicativity

end PreAbstractSimplicialComplex
