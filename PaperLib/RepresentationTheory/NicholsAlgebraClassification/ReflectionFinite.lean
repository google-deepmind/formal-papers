module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.ReflectionDeriv

/-!
# Finiteness Preservation and Multi-Degree Support Reflection

This file proves the main consequences of the reflected Nichols surjection
`oreToReflected : oreAlgebra q i N →ₐ[K] NicholsAlgebra (valMatrix (reflMatrix q i))`:

1. **Finiteness preservation**: `finite_nicholsAlgebra_reflMatrix` and word-iterated
   `finite_nicholsAlgebra_reflMatrixWord`, together with `not_finite_of_diag_eq_one` under
   `[CharZero K]`.
2. **Reflection involutivity on `reflMatrix`**: `rootStringLen_reflMatrix`,
   `braidedCartanRow_reflMatrix`, `reflMatrix_reflMatrix`.
3. **Multi-degree support reflection**: `reflectVec`, `natToIntFinsupp`,
   `nicholsSupport_reflMatrix`, and the finite difference set `nicholsDiffSet` with
   `nicholsDiffSet_finite`, `single_mem_nicholsDiffSet`, `reflectVec_mem_nicholsDiffSet`,
   and word-iterated `reflectVecWord_single_mem_nicholsDiffSet`.
-/

@[expose] public section

namespace NicholsAlgebra

open QAnalogue

section ReflectionFiniteness

variable {I K : Type*} [Field K]

private theorem sub_one_mul_qInt (u : K) (n : ℕ) : (u - 1) * qInt u n = u ^ n - 1 := by
  induction n with
  | zero => simp [qInt_zero]
  | succ k ih =>
    rw [qInt_succ, mul_add, ih, pow_succ]
    ring

/-- In characteristic zero, a braiding matrix with a diagonal entry equal to `1` cannot have a
finite-dimensional Nichols algebra. -/
theorem not_finite_of_diag_eq_one [CharZero K] (q : Matrix I I K) (i : I) (h1 : q i i = 1) :
    ¬ Module.Finite K (NicholsAlgebra q) := by
  intro hfin
  have hne := quantumTruncOrder_ne_top_of_finite q i hfin
  rw [h1, quantumTruncOrder_one_of_charZero] at hne
  exact hne rfl

/-- Heckenberger reflection preserves finite-dimensionality of diagonal Nichols algebras. -/
theorem finite_nicholsAlgebra_reflMatrix (q : Matrix I I Kˣ) (i : I)
    (hfin : Module.Finite K (NicholsAlgebra (valMatrix q))) :
    Module.Finite K (NicholsAlgebra (valMatrix (reflMatrix q i))) := by
  obtain ⟨N, hN⟩ :=
    ENat.ne_top_iff_exists.mp (quantumTruncOrder_ne_top_of_finite (valMatrix q) i hfin)
  have hadm : ∀ j : I, IsAdmissibleAt (valMatrix q) i j :=
    fun j ↦ isAdmissibleAt_of_finite (valMatrix q) i j hfin
  have hfinOre : Module.Finite K (oreAlgebra q i N) :=
    Module.Finite.equiv (oreEquivNichols q i hN.symm).symm
  exact Module.Finite.of_surjective (oreToReflected q i hN.symm hadm).toLinearMap
    (oreToReflected_surjective q i hN.symm hadm)

/-- Iterated Heckenberger reflection along a word `w : List I` (left to right). -/
noncomputable def reflMatrixWord (q : Matrix I I Kˣ) : List I → Matrix I I Kˣ
  | [] => q
  | i :: w => reflMatrixWord (reflMatrix q i) w

@[simp] theorem reflMatrixWord_nil (q : Matrix I I Kˣ) : reflMatrixWord q [] = q := rfl

@[simp] theorem reflMatrixWord_cons (q : Matrix I I Kˣ) (i : I) (w : List I) :
    reflMatrixWord q (i :: w) = reflMatrixWord (reflMatrix q i) w := rfl

theorem reflMatrixWord_append (q : Matrix I I Kˣ) (w₁ w₂ : List I) :
    reflMatrixWord q (w₁ ++ w₂) = reflMatrixWord (reflMatrixWord q w₁) w₂ := by
  induction w₁ generalizing q with
  | nil => rfl
  | cons i w₁ ih => simp [ih]

/-- Iterated Heckenberger reflection preserves finite-dimensionality. -/
theorem finite_nicholsAlgebra_reflMatrixWord (q : Matrix I I Kˣ) (w : List I)
    (hfin : Module.Finite K (NicholsAlgebra (valMatrix q))) :
    Module.Finite K (NicholsAlgebra (valMatrix (reflMatrixWord q w))) := by
  induction w generalizing q with
  | nil => exact hfin
  | cons i w ih => exact ih (reflMatrix q i) (finite_nicholsAlgebra_reflMatrix q i hfin)

/-- Under admissibility at `(i, j)`, reflecting at `i` preserves `rootStringLen`. -/
theorem rootStringLen_reflMatrix (q : Matrix I I Kˣ) (i j : I)
    (hadm : IsAdmissibleAt (valMatrix q) i j) :
    rootStringLen (valMatrix (reflMatrix q i)) i j = rootStringLen (valMatrix q) i j := by
  by_cases hji : j = i
  · subst hji
    rw [rootStringLen_self, rootStringLen_self]
  · set m := rootStringLen (valMatrix q) i j
    set u : K := (q i i : K)
    set r : K := mutualBraiding (valMatrix q) i j
    have hu_ne : u ≠ 0 := (q i i).ne_zero
    have hq'ii : (valMatrix (reflMatrix q i)) i i = u := by
      rw [valMatrix_apply, reflMatrix_self_self]
    have hr' : mutualBraiding (valMatrix (reflMatrix q i)) i j =
        (u ^ (2 * m))⁻¹ * r⁻¹ := by
      have hm := mutualBraiding_reflectBraiding_self_left
        (braidedCartanInt_self (valMatrix q) i) q j
      have hcij : braidedCartanInt (valMatrix q) i j = -(m : ℤ) :=
        braidedCartanInt_of_ne (valMatrix q) (Ne.symm hji)
      rw [hcij] at hm
      have hcast := congrArg Units.val hm
      simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val] at hcast
      have hmut_lhs : mutualBraiding (valMatrix (reflMatrix q i)) i j =
          ((mutualBraiding (reflMatrix q i) i j : Kˣ) : K) := by
        simp [mutualBraiding_def, valMatrix_apply]
      have hmut_rhs : ((mutualBraiding q i j : Kˣ) : K) = r := by
        simp [mutualBraiding_def, valMatrix_apply, r]
      have hexp : (2 : ℤ) * -(m : ℤ) = -((2 * m : ℕ) : ℤ) := by push_cast; ring
      rw [hmut_lhs, hcast, hmut_rhs, hexp, zpow_neg, zpow_natCast]
    have hserre_eq : ∀ k, serreFactor (valMatrix (reflMatrix q i)) i j k = 0 ↔
        qInt u (k + 1) = 0 ∨ u ^ k * ((u ^ (2 * m))⁻¹ * r⁻¹) = 1 := fun k ↦ by
      rw [serreFactor_def, hq'ii, hr', mul_eq_zero, sub_eq_zero]
      exact or_congr Iff.rfl eq_comm
    have hserre_orig : ∀ k, serreFactor (valMatrix q) i j k = 0 ↔
        qInt u (k + 1) = 0 ∨ u ^ k * r = 1 := fun k ↦ by
      rw [serreFactor_def, mul_eq_zero, sub_eq_zero]
      exact or_congr Iff.rfl eq_comm
    have hm0 : serreFactor (valMatrix q) i j m = 0 :=
      serreFactor_rootStringLen_eq_zero (Ne.symm hji) hadm
    have hmlt : ∀ k < m, serreFactor (valMatrix q) i j k ≠ 0 :=
      fun k hk ↦ serreFactor_ne_zero_of_lt_rootStringLen hk
    have hm'_zero : serreFactor (valMatrix (reflMatrix q i)) i j m = 0 := by
      rw [hserre_eq]
      rcases (hserre_orig m).mp hm0 with hq | hr1
      · exact Or.inl hq
      · right
        have h2m : u ^ (2 * m) = u ^ m * u ^ m := by rw [two_mul, pow_add]
        rw [h2m, mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero m hu_ne), one_mul,
          ← mul_inv, hr1, inv_one]
    have hm'_min : ∀ k < m, serreFactor (valMatrix (reflMatrix q i)) i j k ≠ 0 := by
      intro k hk h0
      rw [hserre_eq] at h0
      rcases h0 with hq | hk1
      · exact hmlt k hk ((hserre_orig k).mpr (Or.inl hq))
      · have hmul : u ^ (2 * m - k) * r = 1 := by
          have hk2m : k ≤ 2 * m := by omega
          have hpow : u ^ k * (u ^ (2 * m))⁻¹ = (u ^ (2 * m - k))⁻¹ := by
            have hsplit : u ^ (2 * m) = u ^ k * u ^ (2 * m - k) := by
              rw [← pow_add, Nat.add_sub_of_le hk2m]
            rw [hsplit, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hu_ne), one_mul]
          rw [← mul_assoc, hpow, ← mul_inv, inv_eq_one] at hk1
          simpa [mul_comm] using hk1
        by_cases hu1 : u = 1
        · have hr_eq1 : r = 1 := by simpa [hu1] using hmul
          exact hmlt 0 (by omega) ((hserre_orig 0).mpr (Or.inr (by simp [hr_eq1])))
        · rcases (hserre_orig m).mp hm0 with hqm | hrm
          · have hum1 : u ^ (m + 1) = 1 := by
              have hq_id := sub_one_mul_qInt u (m + 1)
              rw [hqm, mul_zero] at hq_id
              exact sub_eq_zero.mp hq_id.symm
            have hlt' : m - 1 - k < m := by omega
            have hpow_eq : u ^ (2 * m - k) = u ^ (m + 1) * u ^ (m - 1 - k) := by
              rw [← pow_add]; congr 1; omega
            rw [hpow_eq, hum1, one_mul] at hmul
            exact hmlt (m - 1 - k) hlt' ((hserre_orig _).mpr (Or.inr hmul))
          · have hpow_eq : u ^ (2 * m - k) = u ^ (m - k) * u ^ m := by
              rw [← pow_add]; congr 1; omega
            rw [hpow_eq, mul_assoc, hrm, mul_one] at hmul
            have hqdiff : qInt u (m - k) = 0 := by
              have hq_id := sub_one_mul_qInt u (m - k)
              rw [hmul, sub_self] at hq_id
              exact (mul_eq_zero.mp hq_id).resolve_left (sub_ne_zero.mpr hu1)
            have hlt' : m - k - 1 < m := by omega
            have hsucc : m - k - 1 + 1 = m - k := by omega
            exact hmlt (m - k - 1) hlt' ((hserre_orig _).mpr (Or.inl (by rwa [hsucc])))
    exact (rootStringLen_eq_of_serreFactor_eq_zero (Ne.symm hji) hm'_zero hm'_min).2

/-- Under finite-dimensionality, reflecting at `i` preserves row `i` of the braided Cartan
integers. -/
theorem braidedCartanInt_reflMatrix (q : Matrix I I Kˣ) (i : I)
    (hfin : Module.Finite K (NicholsAlgebra (valMatrix q))) :
    braidedCartanInt (valMatrix (reflMatrix q i)) i = braidedCartanInt (valMatrix q) i := by
  funext j
  by_cases hji : j = i
  · subst hji
    rw [braidedCartanInt_self, braidedCartanInt_self]
  · rw [braidedCartanInt_of_ne _ (Ne.symm hji), braidedCartanInt_of_ne _ (Ne.symm hji),
      rootStringLen_reflMatrix q i j (isAdmissibleAt_of_finite (valMatrix q) i j hfin)]

/-- Under finite-dimensionality, `reflMatrix` at `i` is an involution. -/
theorem reflMatrix_reflMatrix (q : Matrix I I Kˣ) (i : I)
    (hfin : Module.Finite K (NicholsAlgebra (valMatrix q))) :
    reflMatrix (reflMatrix q i) i = q := by
  have hrow := braidedCartanInt_reflMatrix q i hfin
  change reflectBraiding i (braidedCartanInt (valMatrix (reflMatrix q i)) i) (reflMatrix q i) = q
  rw [hrow]
  exact reflectBraiding_reflectBraiding (braidedCartanInt_self (valMatrix q) i) q

end ReflectionFiniteness

section SupportReflection

variable {I K : Type*} [Field K]

/-- Cast a finitely supported `ℕ`-multidegree to a `ℤ`-multidegree. -/
noncomputable def natToIntFinsupp (d : I →₀ ℕ) : I →₀ ℤ :=
  d.mapRange Nat.cast rfl

@[simp] theorem natToIntFinsupp_apply (d : I →₀ ℕ) (j : I) :
    natToIntFinsupp d j = (d j : ℤ) := rfl

@[simp] theorem natToIntFinsupp_zero : natToIntFinsupp (0 : I →₀ ℕ) = 0 := by
  ext j; simp

@[simp] theorem natToIntFinsupp_add (d₁ d₂ : I →₀ ℕ) :
    natToIntFinsupp (d₁ + d₂) = natToIntFinsupp d₁ + natToIntFinsupp d₂ := by
  ext j; simp

@[simp] theorem natToIntFinsupp_smul (n : ℕ) (d : I →₀ ℕ) :
    natToIntFinsupp (n • d) = (n : ℤ) • natToIntFinsupp d := by
  ext j; simp

@[simp] theorem natToIntFinsupp_single (j : I) (n : ℕ) :
    natToIntFinsupp (Finsupp.single j n) = Finsupp.single j (n : ℤ) := by
  ext k; by_cases h : j = k <;> simp [h]

theorem natToIntFinsupp_injective : Function.Injective (natToIntFinsupp (I := I)) := by
  intro d₁ d₂ h
  ext j
  exact Nat.cast_injective (congrArg (fun f : I →₀ ℤ ↦ f j) h)

/-- Root-lattice reflection `s_i^{(c)}(v) = v - (∑_j v_j c_j) e_i` on `I →₀ ℤ`. -/
noncomputable def reflectVec (i : I) (c : I → ℤ) (v : I →₀ ℤ) : I →₀ ℤ :=
  v - (v.sum fun j t ↦ t * c j) • Finsupp.single i 1

@[simp] theorem reflectVec_zero (i : I) (c : I → ℤ) : reflectVec i c 0 = 0 := by
  simp [reflectVec]

theorem reflectVec_add (i : I) (c : I → ℤ) (v w : I →₀ ℤ) :
    reflectVec i c (v + w) = reflectVec i c v + reflectVec i c w := by
  simp only [reflectVec]
  rw [Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _), add_smul]
  abel

theorem reflectVec_sub (i : I) (c : I → ℤ) (v w : I →₀ ℤ) :
    reflectVec i c (v - w) = reflectVec i c v - reflectVec i c w := by
  have h := reflectVec_add i c (v - w) w
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem reflectVec_neg (i : I) (c : I → ℤ) (v : I →₀ ℤ) :
    reflectVec i c (-v) = -reflectVec i c v := by
  simpa using reflectVec_sub i c 0 v

theorem reflectVec_smul (i : I) (c : I → ℤ) (a : ℤ) (v : I →₀ ℤ) :
    reflectVec i c (a • v) = a • reflectVec i c v := by
  simp only [reflectVec]
  have hsum : (a • v).sum (fun j t ↦ t * c j) = a * v.sum (fun j t ↦ t * c j) := by
    rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _)]
    simp only [Finsupp.sum, Finset.mul_sum, smul_eq_mul, mul_assoc]
  rw [hsum, smul_sub, mul_smul]

theorem reflectVec_single (i : I) (c : I → ℤ) (j : I) (t : ℤ) :
    reflectVec i c (Finsupp.single j t) =
      Finsupp.single j t - (t * c j) • Finsupp.single i 1 := by
  simp [reflectVec, Finsupp.sum_single_index]

theorem reflectVec_single_self (i : I) {c : I → ℤ} (hc : c i = 2) :
    reflectVec i c (Finsupp.single i 1) = -Finsupp.single i 1 := by
  rw [reflectVec_single, one_mul, hc, two_smul]
  abel

theorem reflectVec_single_of_ne (i : I) (c : I → ℤ) {j : I} :
    reflectVec i c (Finsupp.single j 1) = Finsupp.single j 1 - c j • Finsupp.single i 1 := by
  rw [reflectVec_single, one_mul]

theorem reflectVec_apply [DecidableEq I] (i : I) (c : I → ℤ) (v : I →₀ ℤ) (k : I) :
    reflectVec i c v k = v k - if i = k then v.sum (fun j t ↦ t * c j) else 0 := by
  simp only [reflectVec, sub_apply, smul_apply, Finsupp.single_apply, smul_eq_mul,
    eq_comm (a := k)]
  split_ifs <;> ring

theorem reflectVec_reflectVec (i : I) {c : I → ℤ} (hc : c i = 2) (v : I →₀ ℤ) :
    reflectVec i c (reflectVec i c v) = v := by
  nth_rw 2 [reflectVec]
  rw [reflectVec_sub, reflectVec_smul, reflectVec_single_self i hc, smul_neg, sub_neg_eq_add]
  simp only [reflectVec]
  abel

/-- `ℤ`-indexed multi-degree submodule of `NicholsAlgebra Q`: equals `nicholsMultiDegSubmodule Q d`
when `z = natToIntFinsupp d`, and `⊥` when `z` has any negative coordinate. -/
noncomputable def nicholsMultiDegSubmoduleInt (Q : Matrix I I K) (z : I →₀ ℤ) :
    Submodule K (NicholsAlgebra Q) := by
  classical
  exact if ∀ j, 0 ≤ z j then nicholsMultiDegSubmodule Q (z.mapRange Int.toNat rfl) else ⊥

theorem mem_nicholsMultiDegSubmoduleInt_nat (Q : Matrix I I K) (d : I →₀ ℕ)
    {x : NicholsAlgebra Q} :
    x ∈ nicholsMultiDegSubmoduleInt Q (natToIntFinsupp d) ↔ x ∈ nicholsMultiDegSubmodule Q d := by
  classical
  have hmap : (natToIntFinsupp d).mapRange Int.toNat rfl = d := by
    ext j; simp [natToIntFinsupp]
  simp [nicholsMultiDegSubmoduleInt, hmap]

theorem mem_nicholsMultiDegSubmoduleInt_of_ne_zero (Q : Matrix I I K) {z : I →₀ ℤ}
    {x : NicholsAlgebra Q} (hx : x ∈ nicholsMultiDegSubmoduleInt Q z) (hne : x ≠ 0) :
    ∃ d : I →₀ ℕ, z = natToIntFinsupp d ∧ x ∈ nicholsMultiDegSubmodule Q d := by
  classical
  by_cases hnn : ∀ j, 0 ≤ z j
  · refine ⟨z.mapRange Int.toNat rfl, ?_, ?_⟩
    · ext j; simp only [natToIntFinsupp_apply, Finsupp.mapRange_apply]
      exact (Int.toNat_of_nonneg (hnn j)).symm
    · simpa [nicholsMultiDegSubmoduleInt, hnn] using hx
  · simp only [nicholsMultiDegSubmoduleInt, hnn, ↓reduceIte, Submodule.mem_bot] at hx
    exact absurd hx hne

theorem nicholsMultiDegSubmoduleInt_mul (Q : Matrix I I K) {z₁ z₂ : I →₀ ℤ}
    {x y : NicholsAlgebra Q}
    (hx : x ∈ nicholsMultiDegSubmoduleInt Q z₁) (hy : y ∈ nicholsMultiDegSubmoduleInt Q z₂) :
    x * y ∈ nicholsMultiDegSubmoduleInt Q (z₁ + z₂) := by
  by_cases hx0 : x = 0
  · rw [hx0, zero_mul]; exact Submodule.zero_mem _
  by_cases hy0 : y = 0
  · rw [hy0, mul_zero]; exact Submodule.zero_mem _
  rcases mem_nicholsMultiDegSubmoduleInt_of_ne_zero Q hx hx0 with ⟨d₁, rfl, hd₁⟩
  rcases mem_nicholsMultiDegSubmoduleInt_of_ne_zero Q hy hy0 with ⟨d₂, rfl, hd₂⟩
  rw [← natToIntFinsupp_add, mem_nicholsMultiDegSubmoduleInt_nat]
  exact nicholsMultiDegSubmodule_mul Q hd₁ hd₂

theorem nicholsColTwist_mem_multiDegInt (Q : Matrix I I K) (k : I) {z : I →₀ ℤ}
    {x : NicholsAlgebra Q} (hx : x ∈ nicholsMultiDegSubmoduleInt Q z) :
    nicholsColTwist Q k x ∈ nicholsMultiDegSubmoduleInt Q z := by
  by_cases hx0 : x = 0
  · rw [hx0, map_zero]; exact Submodule.zero_mem _
  rcases mem_nicholsMultiDegSubmoduleInt_of_ne_zero Q hx hx0 with ⟨d, rfl, hd⟩
  rw [mem_nicholsMultiDegSubmoduleInt_nat, nicholsColTwist_of_mem_multiDeg Q k hd]
  exact Submodule.smul_mem _ _ hd

theorem nicholsSkewDeriv_mem_multiDegInt (Q : Matrix I I K) (i : I) {z : I →₀ ℤ}
    {x : NicholsAlgebra Q} (hx : x ∈ nicholsMultiDegSubmoduleInt Q z) :
    nicholsSkewDeriv Q i x ∈ nicholsMultiDegSubmoduleInt Q (z - Finsupp.single i 1) := by
  classical
  by_cases hx0 : x = 0
  · rw [hx0, map_zero]; exact Submodule.zero_mem _
  rcases mem_nicholsMultiDegSubmoduleInt_of_ne_zero Q hx hx0 with ⟨d, rfl, hd⟩
  have hproj_x : nicholsMultiDegProj Q d x = x := (mem_nicholsMultiDegSubmodule_iff Q).mp hd
  have hproj_zero : ∀ d' : I →₀ ℕ, d' + Finsupp.single i 1 ≠ d →
      nicholsMultiDegProj Q d' (nicholsSkewDeriv Q i x) = 0 := fun d' hne ↦ by
    rw [nicholsMultiDegProj_skewDeriv, ← hproj_x, nicholsMultiDegProj_comp_of_ne Q hne, map_zero]
  by_cases hdi : d i = 0
  · have hzero : nicholsSkewDeriv Q i x = 0 := by
      rcases sum_nicholsMultiDegProj_eq Q (nicholsSkewDeriv Q i x) with ⟨s, hs⟩
      rw [← hs]
      refine Finset.sum_eq_zero fun d' _ ↦ hproj_zero d' fun heq ↦ ?_
      have hi := congrArg (fun f : I →₀ ℕ ↦ f i) heq
      simp only [add_apply, Finsupp.single_apply, ↓reduceIte, hdi] at hi
      omega
    rw [hzero]; exact Submodule.zero_mem _
  · let d₁ : I →₀ ℕ := d - Finsupp.single i 1
    have hd₁_add : d₁ + Finsupp.single i 1 = d := by
      ext j
      simp only [d₁, add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hij : j = i
      · subst hij; simp only [↓reduceIte]; omega
      · simp [hij]
    have hsub_eq : natToIntFinsupp d - Finsupp.single i 1 = natToIntFinsupp d₁ := by
      rw [← hd₁_add, natToIntFinsupp_add, natToIntFinsupp_single, Nat.cast_one,
        add_sub_cancel_right]
    rw [hsub_eq, mem_nicholsMultiDegSubmoduleInt_nat, mem_nicholsMultiDegSubmodule_iff]
    rcases sum_nicholsMultiDegProj_eq Q (nicholsSkewDeriv Q i x) with ⟨s, hs⟩
    have hs' : ∑ d' ∈ insert d₁ s, nicholsMultiDegProj Q d' (nicholsSkewDeriv Q i x) =
        nicholsSkewDeriv Q i x := by
      by_cases hmem : d₁ ∈ s
      · rwa [Finset.insert_eq_of_mem hmem]
      · rw [Finset.sum_insert hmem, hs]
        have hsum0 : ∑ d' ∈ s, nicholsMultiDegProj Q d' (nicholsSkewDeriv Q i x) = 0 :=
          Finset.sum_eq_zero fun d' hd' ↦ hproj_zero d' fun heq ↦
            hmem (by rwa [← add_right_cancel (heq.trans hd₁_add.symm)])
        rw [hsum0] at hs
        rw [← hs, map_zero, zero_add]
    conv_rhs => rw [← hs']
    rw [Finset.sum_eq_single d₁]
    · intro d' _ hne
      exact hproj_zero d' fun heq ↦ hne (add_right_cancel (heq.trans hd₁_add.symm))
    · intro hnot; exact absurd (Finset.mem_insert_self d₁ s) hnot

/-- Operator shift property on `Fin N → coinvSubalg q i`: `f` shifts `ℤ`-multi-degrees by `w`. -/
def HasOreShift (q : Matrix I I Kˣ) (i : I) (N : ℕ) (w : I →₀ ℤ)
    (f : Module.End K (Fin N → coinvSubalg q i)) : Prop :=
  ∀ (u : I →₀ ℤ) (v : Fin N → coinvSubalg q i),
    (∀ r : Fin N, (v r).val ∈
      nicholsMultiDegSubmoduleInt (valMatrix q) (u + (r : ℕ) • Finsupp.single i 1)) →
    ∀ r : Fin N, (f v r).val ∈
      nicholsMultiDegSubmoduleInt (valMatrix q) (w + u + (r : ℕ) • Finsupp.single i 1)

theorem hasOreShift_zero (q : Matrix I I Kˣ) (i : I) (N : ℕ) (w : I →₀ ℤ) :
    HasOreShift q i N w 0 := by
  intro _ _ _ _; exact Submodule.zero_mem _

theorem hasOreShift_one (q : Matrix I I Kˣ) (i : I) (N : ℕ) :
    HasOreShift q i N 0 1 := by
  intro u v hv r; simpa [zero_add] using hv r

theorem hasOreShift_add {q : Matrix I I Kˣ} {i : I} {N : ℕ} {w : I →₀ ℤ}
    {f g : Module.End K (Fin N → coinvSubalg q i)}
    (hf : HasOreShift q i N w f) (hg : HasOreShift q i N w g) :
    HasOreShift q i N w (f + g) := by
  intro u v hv r
  exact Submodule.add_mem _ (hf u v hv r) (hg u v hv r)

theorem hasOreShift_smul {q : Matrix I I Kˣ} {i : I} {N : ℕ} {w : I →₀ ℤ}
    (c : K) {f : Module.End K (Fin N → coinvSubalg q i)} (hf : HasOreShift q i N w f) :
    HasOreShift q i N w (c • f) := by
  intro u v hv r
  exact Submodule.smul_mem _ c (hf u v hv r)

theorem hasOreShift_mul {q : Matrix I I Kˣ} {i : I} {N : ℕ} {w₁ w₂ : I →₀ ℤ}
    {f g : Module.End K (Fin N → coinvSubalg q i)}
    (hf : HasOreShift q i N w₁ f) (hg : HasOreShift q i N w₂ g) :
    HasOreShift q i N (w₁ + w₂) (f * g) := by
  intro u v hv r
  have hg' := hg u v hv
  have hf' := hf (w₂ + u) (g v) hg' r
  rwa [← add_assoc] at hf'

theorem hasOreShift_oreZ (q : Matrix I I Kˣ) (i : I) (N : ℕ) :
    HasOreShift q i N (-Finsupp.single i 1) (oreZ q i N) := by
  intro u v hv r
  rw [oreZ_apply, Subalgebra.coe_add]
  refine Submodule.add_mem _ ?_ ?_
  · have h1 := nicholsSkewDeriv_mem_multiDegInt (valMatrix q) i (hv r)
    have hdeg : u + (r : ℕ) • Finsupp.single i 1 - Finsupp.single i 1 =
        -Finsupp.single i 1 + u + (r : ℕ) • Finsupp.single i 1 := by abel
    rwa [hdeg] at h1
  · split_ifs with hpos
    · have h2 := nicholsColTwist_mem_multiDegInt (valMatrix q) i (hv ⟨(r : ℕ) - 1, by omega⟩)
      have hdeg : u + ((r : ℕ) - 1) • Finsupp.single i 1 =
          -Finsupp.single i 1 + u + (r : ℕ) • Finsupp.single i 1 := by
        have hstep : (r : ℕ) • (Finsupp.single i (1 : ℤ)) =
            ((r : ℕ) - 1) • Finsupp.single i 1 + Finsupp.single i 1 := by
          rw [← succ_nsmul, Nat.sub_add_cancel hpos]
        rw [hstep]; abel
      rwa [hdeg] at h2
    · exact Submodule.zero_mem _

theorem hasOreShift_oreMulLeft (q : Matrix I I Kˣ) (i : I) (N : ℕ)
    {d : I →₀ ℕ} {a : coinvSubalg q i} (ha : a.val ∈ nicholsMultiDegSubmodule (valMatrix q) d) :
    HasOreShift q i N (natToIntFinsupp d) (oreMulLeft q i N a) := by
  intro u v hv r
  have h1 := nicholsMultiDegSubmoduleInt_mul (valMatrix q)
    ((mem_nicholsMultiDegSubmoduleInt_nat (valMatrix q) d).mpr ha) (hv r)
  rwa [← add_assoc] at h1

theorem hasOreShift_orePsiEnd_basisFreeMonoid (q : Matrix I I Kˣ) (i : I) (N : ℕ)
    (w : FreeMonoid I) :
    HasOreShift q i N
      (reflectVec i (braidedCartanMatrix (valMatrix q) i) (natToIntFinsupp (wordMultiDeg w)))
      (orePsiEnd q i N (FreeAlgebra.basisFreeMonoid K I w)) := by
  have hlist : ∀ l : List I,
      HasOreShift q i N
        (reflectVec i (braidedCartanMatrix (valMatrix q) i)
          (natToIntFinsupp (wordMultiDeg (FreeMonoid.ofList l))))
        (orePsiEnd q i N (FreeAlgebra.basisFreeMonoid K I (FreeMonoid.ofList l))) := by
    intro l
    induction l with
    | nil =>
      rw [TauCeti.basisFreeMonoid_apply, FreeMonoid.toList_ofList, List.map_nil, List.prod_nil,
        map_one, show FreeMonoid.ofList ([] : List I) = 1 from rfl, wordMultiDeg_one,
        natToIntFinsupp_zero, reflectVec_zero]
      exact hasOreShift_one q i N
    | cons a l ih =>
      have hmul : FreeAlgebra.basisFreeMonoid K I (FreeMonoid.ofList (a :: l)) =
          FreeAlgebra.ι K a * FreeAlgebra.basisFreeMonoid K I (FreeMonoid.ofList l) := by
        simp [TauCeti.basisFreeMonoid_apply]
      have hdeg_cons : wordMultiDeg (FreeMonoid.ofList (a :: l)) =
          Finsupp.single a 1 + wordMultiDeg (FreeMonoid.ofList l) := by
        rw [wordMultiDeg_ofList, List.map_cons, List.sum_cons, wordMultiDeg_ofList]
      rw [hmul, map_mul, hdeg_cons, natToIntFinsupp_add, reflectVec_add]
      refine hasOreShift_mul ?_ ih
      by_cases hai : a = i
      · subst hai
        have hcii : braidedCartanMatrix (valMatrix q) a a = 2 := by
          rw [braidedCartanMatrix_apply, braidedCartanInt_self]
        rw [orePsiEnd_ι_self, natToIntFinsupp_single, Nat.cast_one,
          reflectVec_single_self a hcii]
        exact hasOreShift_oreZ q a N
      · rw [orePsiEnd_ι_of_ne q hai N]
        have hdeg : reflectVec i (braidedCartanMatrix (valMatrix q) i)
              (natToIntFinsupp (Finsupp.single a 1)) =
            natToIntFinsupp (rootStringLen (valMatrix q) i a • Finsupp.single i 1 +
              Finsupp.single a 1) := by
          rw [natToIntFinsupp_single, Nat.cast_one, reflectVec_single_of_ne,
            braidedCartanMatrix_apply, braidedCartanInt_of_ne _ (Ne.symm hai), neg_smul,
            sub_neg_eq_add, natToIntFinsupp_add, natToIntFinsupp_smul, natToIntFinsupp_single,
            natToIntFinsupp_single, Nat.cast_one, add_comm]
        rw [hdeg]
        exact hasOreShift_oreMulLeft q i N
          (nicholsRootVector_mem_nicholsMultiDegSubmodule (valMatrix q) i a _)
  simpa using hlist (FreeMonoid.toList w)

theorem hasOreShift_orePsiEnd_of_mem_multiDeg (q : Matrix I I Kˣ) (i : I) (N : ℕ)
    {d : I →₀ ℕ} {u : FreeAlgebra K I} (hu : u ∈ multiDegSubmodule K I d) :
    HasOreShift q i N
      (reflectVec i (braidedCartanMatrix (valMatrix q) i) (natToIntFinsupp d))
      (orePsiEnd q i N u) := by
  classical
  let repr := (FreeAlgebra.basisFreeMonoid K I).repr u
  have hsum : ∑ w ∈ repr.support, repr w • FreeAlgebra.basisFreeMonoid K I w = u := by
    have h := (FreeAlgebra.basisFreeMonoid K I).linearCombination_repr u
    rwa [Finsupp.linearCombination_apply, Finsupp.sum] at h
  have hproj : multiDegProj K I d u = u := (mem_multiDegSubmodule_iff K I).mp hu
  rw [← hproj, ← hsum, map_sum, map_sum]
  have hsum_shift : ∀ (s : Finset (FreeMonoid I)),
      HasOreShift q i N
        (reflectVec i (braidedCartanMatrix (valMatrix q) i) (natToIntFinsupp d))
        (∑ w ∈ s, orePsiEnd q i N
          (multiDegProj K I d (repr w • FreeAlgebra.basisFreeMonoid K I w))) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · rw [Finset.sum_empty]; exact hasOreShift_zero q i N _
    · intro w s' hws ih
      rw [Finset.sum_insert hws]
      refine hasOreShift_add ?_ ih
      rw [map_smul, map_smul]
      by_cases hw : wordMultiDeg w = d
      · rw [multiDegProj_basisFreeMonoid_of_eq K I hw]
        refine hasOreShift_smul (repr w) ?_
        rw [← hw]
        exact hasOreShift_orePsiEnd_basisFreeMonoid q i N w
      · rw [multiDegProj_basisFreeMonoid_of_ne K I hw, map_zero, smul_zero]
        exact hasOreShift_zero q i N _
  exact hsum_shift repr.support

/-- Multi-degree support transformation under Heckenberger reflection: every degree `d'` in the
support of the reflected Nichols algebra lifts to `s_i(d') + (N - 1) e_i` in the support of the
original Nichols algebra. -/
theorem nicholsSupport_reflMatrix (q : Matrix I I Kˣ) (i : I) {N : ℕ}
    (hN : quantumTruncOrder (q i i : K) = (N : ℕ∞))
    (hadm : ∀ j : I, IsAdmissibleAt (valMatrix q) i j)
    {d' : I →₀ ℕ} (hd' : d' ∈ nicholsSupport (valMatrix (reflMatrix q i))) :
    ∃ d ∈ nicholsSupport (valMatrix q),
      natToIntFinsupp d =
        reflectVec i (braidedCartanMatrix (valMatrix q) i) (natToIntFinsupp d') +
          ((N - 1 : ℕ) : ℤ) • Finsupp.single i 1 := by
  classical
  have hN2 : 2 ≤ N := two_le_of_quantumTruncOrder_eq_coe hN
  have hN0 : 0 < N := by omega
  rw [mem_nicholsSupport_iff] at hd'
  rcases hd' with ⟨y, hy_mem, hy_ne⟩
  rcases mk_surjective (valMatrix (reflMatrix q i)) y with ⟨u₀, rfl⟩
  let u : FreeAlgebra K I := multiDegProj K I d' u₀
  have hu_mem : u ∈ multiDegSubmodule K I d' := multiDegProj_mem_multiDegSubmodule K I d' u₀
  have hmk_u : mk (valMatrix (reflMatrix q i)) u = mk (valMatrix (reflMatrix q i)) u₀ := by
    rw [← nicholsMultiDegProj_mk]
    exact (mem_nicholsMultiDegSubmodule_iff _).mp hy_mem
  have hpsi_ne : orePsi q i N u ≠ 0 := by
    intro h0
    have h1 := oreToReflected_orePsi q i hN hadm u
    rw [h0, map_zero, hmk_u] at h1
    exact hy_ne h1.symm
  have hev_ne : oreEquivFinCoinv q i hN (orePsi q i N u) ≠ 0 := by
    intro h0; exact hpsi_ne ((oreEquivFinCoinv q i hN).injective (by rwa [map_zero]))
  rw [oreEquivFinCoinv_apply] at hev_ne
  have hex : ∃ r : Fin N, ((orePsiEnd q i N u (oreBasisVec q i N ⟨0, hN0⟩)) r).val ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hev_ne (funext fun r ↦ Subtype.ext (hall r))
  rcases hex with ⟨r, hr_ne⟩
  have he0_mem : ∀ t : Fin N, (oreBasisVec q i N ⟨0, hN0⟩ t).val ∈
      nicholsMultiDegSubmoduleInt (valMatrix q) (0 + (t : ℕ) • Finsupp.single i 1) := by
    intro t
    by_cases ht : t = ⟨0, hN0⟩
    · subst ht
      simp only [oreBasisVec_apply_self, OneMemClass.coe_one, zero_smul, add_zero]
      rw [← natToIntFinsupp_zero, mem_nicholsMultiDegSubmoduleInt_nat]
      exact one_mem_nicholsMultiDegSubmodule_zero (valMatrix q)
    · simp only [oreBasisVec_apply_of_ne _ _ _ ht, ZeroMemClass.coe_zero]
      exact Submodule.zero_mem _
  have hshift := hasOreShift_orePsiEnd_of_mem_multiDeg q i N hu_mem 0
    (oreBasisVec q i N ⟨0, hN0⟩) he0_mem r
  rw [add_zero] at hshift
  rcases mem_nicholsMultiDegSubmoduleInt_of_ne_zero (valMatrix q) hshift hr_ne with
    ⟨c, hc_eq, hc_mem⟩
  let s : Fin N := ⟨N - 1 - (r : ℕ), by omega⟩
  let a : coinvSubalg q i := (orePsiEnd q i N u (oreBasisVec q i N ⟨0, hN0⟩)) r
  let v : Fin N → coinvSubalg q i := fun t ↦ if t = s then a else 0
  have hv_ne : v ≠ 0 := by
    intro h0
    have hs0 := congrFun h0 s
    simp only [v, ↓reduceIte, Pi.zero_apply] at hs0
    exact hr_ne (congrArg Subtype.val hs0)
  have hprod_ne : a.val * ι (valMatrix q) i ^ (s : ℕ) ≠ 0 := by
    have hbij := (finCoinvToNichols_bijective q i hN).1
    have hfv : finCoinvToNichols q i N v = a.val * ι (valMatrix q) i ^ (s : ℕ) := by
      change ∑ t : Fin N, (v t).val * ι (valMatrix q) i ^ (t : ℕ) = _
      rw [Finset.sum_eq_single s]
      · simp [v]
      · intro t _ ht; simp [v, ht]
      · intro hnot; exact absurd (Finset.mem_univ s) hnot
    intro h0
    apply hv_ne
    apply hbij
    rw [hfv, h0, map_zero]
  have hpow_mem : ι (valMatrix q) i ^ (s : ℕ) ∈
      nicholsMultiDegSubmodule (valMatrix q) ((s : ℕ) • Finsupp.single i 1) := by
    induction (s : ℕ) with
    | zero => simpa using one_mem_nicholsMultiDegSubmodule_zero (valMatrix q)
    | succ k ih =>
      rw [pow_succ, succ_nsmul]
      exact nicholsMultiDegSubmodule_mul (valMatrix q) ih (ι_mem_nicholsMultiDegSubmodule _ i)
  refine ⟨c + (s : ℕ) • Finsupp.single i 1,
    (mem_nicholsSupport_iff _ _).mpr
      ⟨a.val * ι (valMatrix q) i ^ (s : ℕ),
        nicholsMultiDegSubmodule_mul (valMatrix q) hc_mem hpow_mem, hprod_ne⟩, ?_⟩
  rw [natToIntFinsupp_add, ← hc_eq, natToIntFinsupp_smul, natToIntFinsupp_single, Nat.cast_one,
    add_assoc]
  congr 1
  ext j
  simp only [add_apply, smul_apply, Finsupp.single_apply, smul_eq_mul, nsmul_eq_mul]
  dsimp only [s]
  split_ifs <;> omega

/-- Difference set `Supp(B(Q)) - Supp(B(Q)) ⊆ (I →₀ ℤ)` of multi-degrees of `NicholsAlgebra Q`. -/
def nicholsDiffSet (Q : Matrix I I K) : Set (I →₀ ℤ) :=
  { v | ∃ a ∈ nicholsSupport Q, ∃ b ∈ nicholsSupport Q,
    v = natToIntFinsupp a - natToIntFinsupp b }

/-- A finite-dimensional Nichols algebra has a finite difference set `nicholsDiffSet Q`. -/
theorem nicholsDiffSet_finite (Q : Matrix I I K) (hfin : Module.Finite K (NicholsAlgebra Q)) :
    (nicholsDiffSet Q).Finite := by
  have hfinProd : (nicholsSupport Q ×ˢ nicholsSupport Q).Finite :=
    (nicholsSupport_finite Q hfin).prod (nicholsSupport_finite Q hfin)
  refine (hfinProd.image fun p : (I →₀ ℕ) × (I →₀ ℕ) ↦
    natToIntFinsupp p.1 - natToIntFinsupp p.2).subset ?_
  rintro v ⟨a, ha, b, hb, rfl⟩
  exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩

/-- Every simple root `e_j` lies in `nicholsDiffSet Q`. -/
theorem single_mem_nicholsDiffSet (Q : Matrix I I K) (j : I) :
    Finsupp.single j (1 : ℤ) ∈ nicholsDiffSet Q := by
  refine ⟨Finsupp.single j 1, single_mem_nicholsSupport Q j, 0, zero_mem_nicholsSupport Q, ?_⟩
  simp

/-- Reflection pulls back `nicholsDiffSet (valMatrix (reflMatrix q i))` into
`nicholsDiffSet (valMatrix q)`. -/
theorem reflectVec_mem_nicholsDiffSet (q : Matrix I I Kˣ) (i : I)
    (hfin : Module.Finite K (NicholsAlgebra (valMatrix q)))
    {v : I →₀ ℤ} (hv : v ∈ nicholsDiffSet (valMatrix (reflMatrix q i))) :
    reflectVec i (braidedCartanMatrix (valMatrix q) i) v ∈ nicholsDiffSet (valMatrix q) := by
  obtain ⟨N, hN⟩ :=
    ENat.ne_top_iff_exists.mp (quantumTruncOrder_ne_top_of_finite (valMatrix q) i hfin)
  have hadm : ∀ j : I, IsAdmissibleAt (valMatrix q) i j :=
    fun j ↦ isAdmissibleAt_of_finite (valMatrix q) i j hfin
  rcases hv with ⟨a', ha', b', hb', rfl⟩
  rcases nicholsSupport_reflMatrix q i hN.symm hadm ha' with ⟨a, ha, ha_eq⟩
  rcases nicholsSupport_reflMatrix q i hN.symm hadm hb' with ⟨b, hb, hb_eq⟩
  refine ⟨a, ha, b, hb, ?_⟩
  rw [reflectVec_sub, ha_eq, hb_eq, add_sub_add_right_eq_sub]

/-- Pullback of a root-lattice vector along a reflection word `w : List I`. -/
noncomputable def reflectVecWord (q : Matrix I I Kˣ) : List I → (I →₀ ℤ) → (I →₀ ℤ)
  | [], v => v
  | i :: w, v =>
    reflectVec i (braidedCartanMatrix (valMatrix q) i) (reflectVecWord (reflMatrix q i) w v)

@[simp] theorem reflectVecWord_nil (q : Matrix I I Kˣ) (v : I →₀ ℤ) :
    reflectVecWord q [] v = v := rfl

@[simp] theorem reflectVecWord_cons (q : Matrix I I Kˣ) (i : I) (w : List I) (v : I →₀ ℤ) :
    reflectVecWord q (i :: w) v =
      reflectVec i (braidedCartanMatrix (valMatrix q) i) (reflectVecWord (reflMatrix q i) w v) :=
  rfl

theorem reflectVecWord_append (q : Matrix I I Kˣ) (w₁ w₂ : List I) (v : I →₀ ℤ) :
    reflectVecWord q (w₁ ++ w₂) v =
      reflectVecWord q w₁ (reflectVecWord (reflMatrixWord q w₁) w₂ v) := by
  induction w₁ generalizing q with
  | nil => rfl
  | cons i w₁ ih => simp [ih]

theorem reflectVecWord_add (q : Matrix I I Kˣ) (w : List I) (v₁ v₂ : I →₀ ℤ) :
    reflectVecWord q w (v₁ + v₂) = reflectVecWord q w v₁ + reflectVecWord q w v₂ := by
  induction w generalizing q with
  | nil => rfl
  | cons i w ih => simp [ih, reflectVec_add]

theorem reflectVecWord_sub (q : Matrix I I Kˣ) (w : List I) (v₁ v₂ : I →₀ ℤ) :
    reflectVecWord q w (v₁ - v₂) = reflectVecWord q w v₁ - reflectVecWord q w v₂ := by
  induction w generalizing q with
  | nil => rfl
  | cons i w ih => simp [ih, reflectVec_sub]

theorem reflectVecWord_smul (q : Matrix I I Kˣ) (w : List I) (a : ℤ) (v : I →₀ ℤ) :
    reflectVecWord q w (a • v) = a • reflectVecWord q w v := by
  induction w generalizing q with
  | nil => rfl
  | cons i w ih => simp [ih, reflectVec_smul]

/-- Every vector in `nicholsDiffSet` of any reflected chamber pulls back into `nicholsDiffSet` of
the starting chamber. -/
theorem reflectVecWord_mem_nicholsDiffSet (q : Matrix I I Kˣ) (w : List I)
    (hfin : Module.Finite K (NicholsAlgebra (valMatrix q)))
    {v : I →₀ ℤ} (hv : v ∈ nicholsDiffSet (valMatrix (reflMatrixWord q w))) :
    reflectVecWord q w v ∈ nicholsDiffSet (valMatrix q) := by
  induction w generalizing q with
  | nil => exact hv
  | cons i w ih =>
    exact reflectVec_mem_nicholsDiffSet q i hfin
      (ih (reflMatrix q i) (finite_nicholsAlgebra_reflMatrix q i hfin) hv)

/-- Every real root pulled back from any chamber along any word `w : List I` lies in
`nicholsDiffSet (valMatrix q)`. -/
theorem reflectVecWord_single_mem_nicholsDiffSet (q : Matrix I I Kˣ) (w : List I) (j : I)
    (hfin : Module.Finite K (NicholsAlgebra (valMatrix q))) :
    reflectVecWord q w (Finsupp.single j 1) ∈ nicholsDiffSet (valMatrix q) :=
  reflectVecWord_mem_nicholsDiffSet q w hfin
    (single_mem_nicholsDiffSet (valMatrix (reflMatrixWord q w)) j)

end SupportReflection

end NicholsAlgebra
