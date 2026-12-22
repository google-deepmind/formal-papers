module

public import Mathlib.NumberTheory.Padics.Complex

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Residue Field, Finite-Field Roots, and Teichmüller Lifts in `ℂ_[p]`

Develops the algebraic and ultrametric properties of the residue field `ResField p` of the ring of
integers `𝓞_ℂ_[p]` of the `p`-adic complex numbers `ℂ_[p]`: characteristic `p`, algebraic closure,
the finite subfields `finFieldRoots p r` (modeling `𝔽_{p^r}`) and their unit groups
`finFieldUnits p r`, the unique Teichmüller lifting map `teichLift p : ResField p → 𝓞_ℂ_[p]` on
finite subfields, and the finite-field Frobenius trace `traceZMod p r : ResField p → ZMod p`.

## Main declarations

* `AlgebraicGeometry.Dwork.ResField`, `AlgebraicGeometry.Dwork.resMap`
* `AlgebraicGeometry.Dwork.charP_resField`, `AlgebraicGeometry.Dwork.isAlgClosed_resField`
* `AlgebraicGeometry.Dwork.finFieldRoots`, `AlgebraicGeometry.Dwork.finFieldUnits`
* `AlgebraicGeometry.Dwork.teichLift`, `AlgebraicGeometry.Dwork.teichLift_unique`,
  `AlgebraicGeometry.Dwork.teichLift_pow_eq`, `AlgebraicGeometry.Dwork.resMap_teichLift`,
  `AlgebraicGeometry.Dwork.teichLift_mul`, `AlgebraicGeometry.Dwork.teichLift_pow`
* `AlgebraicGeometry.Dwork.frobSum`, `AlgebraicGeometry.Dwork.traceZMod`,
  `AlgebraicGeometry.Dwork.cast_traceZMod`, `AlgebraicGeometry.Dwork.exists_traceZMod_ne_zero`
-/

@[expose] public section

open scoped Polynomial

namespace AlgebraicGeometry.Dwork

open Polynomial Finset IsUltrametricDist

/-- The norm on `ℂ_[p]` extends the `p`-adic norm on `ℚ_[p]` for rational numbers. -/
theorem norm_ratCast_cp (p : ℕ) [Fact p.Prime] (q : ℚ) :
    ‖(q : ℂ_[p])‖ = ‖(q : ℚ_[p])‖ := by
  have hcast : (q : ℂ_[p]) = (((q : ℚ_[p]) : PadicAlgCl p) : ℂ_[p]) := by
    rw [PadicComplex.coe_eq, map_ratCast, map_ratCast]
  rw [hcast, PadicComplex.norm_extends, PadicAlgCl.norm_extends]

private lemma norm_p_cp (p : ℕ) [Fact p.Prime] : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  simpa [Padic.norm_p] using norm_ratCast_cp p (p : ℚ)

/-- Every integer has norm at most `1` in `ℂ_[p]`. -/
theorem norm_intCast_le_one_cp (p : ℕ) [Fact p.Prime] (z : ℤ) :
    ‖(z : ℂ_[p])‖ ≤ 1 := by
  have h : ‖(z : ℂ_[p])‖ = ‖(z : ℚ_[p])‖ := by simpa using norm_ratCast_cp p (z : ℚ)
  exact h ▸ Padic.norm_int_le_one z

/-- An integer divisible by `p` has norm at most `p⁻¹` in `ℂ_[p]`. -/
theorem norm_intCast_le_inv_p_of_dvd {p : ℕ} [Fact p.Prime] {z : ℤ} (hd : (p : ℤ) ∣ z) :
    ‖(z : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := by
  rcases hd with ⟨m, rfl⟩
  rw [Int.cast_mul, Int.cast_natCast, norm_mul, norm_p_cp]
  exact mul_le_of_le_one_right (by positivity) (norm_intCast_le_one_cp p m)

/-- A natural number divisible by `p` has norm at most `p⁻¹` in `ℂ_[p]`. -/
theorem norm_natCast_le_inv_p_of_dvd {p : ℕ} [Fact p.Prime] {n : ℕ} (hd : p ∣ n) :
    ‖(n : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := by
  have h := norm_intCast_le_inv_p_of_dvd (p := p) (Int.natCast_dvd_natCast.mpr hd)
  simpa using h

/-- The residue field of `𝓞_ℂ_[p]`. -/
abbrev ResField (p : ℕ) [Fact p.Prime] : Type :=
  IsLocalRing.ResidueField 𝓞_ℂ_[p]

/-- The residue homomorphism `𝓞_ℂ_[p] →+* ResField p`. -/
noncomputable abbrev resMap (p : ℕ) [Fact p.Prime] : 𝓞_ℂ_[p] →+* ResField p :=
  IsLocalRing.residue 𝓞_ℂ_[p]

/-- An element of `ℂ_[p]` belongs to the ring of integers `𝓞_ℂ_[p]` iff its norm is at most `1`. -/
theorem mem_padicComplexInt_iff {p : ℕ} [Fact p.Prime] {x : ℂ_[p]} :
    x ∈ 𝓞_ℂ_[p] ↔ ‖x‖ ≤ 1 := by
  change (PadicComplex.valued p).v x ≤ 1 ↔ _
  simp [PadicComplex.norm_eq_norm, Valuation.norm_def]

/-- An element of `𝓞_ℂ_[p]` maps to `0` in `ResField p` iff its norm in `ℂ_[p]` is strictly less
than `1`. -/
theorem resMap_eq_zero_iff {p : ℕ} [Fact p.Prime] {x : 𝓞_ℂ_[p]} :
    resMap p x = 0 ↔ ‖(x : ℂ_[p])‖ < 1 := by
  rw [resMap, IsLocalRing.residue_eq_zero_iff]
  have hmax : x ∈ IsLocalRing.maximalIdeal 𝓞_ℂ_[p] ↔ (PadicComplex.valued p).v x < 1 :=
    Valuation.mem_maximalIdeal_iff (v := (PadicComplex.valued p).v) (a := x)
  rw [hmax]
  simp [PadicComplex.norm_eq_norm, Valuation.norm_def]

/-- The residue field `ResField p` of `𝓞_ℂ_[p]` has characteristic `p`. -/
scoped instance charP_resField (p : ℕ) [hp : Fact p.Prime] : CharP (ResField p) p := by
  have hp0 : ((p : ℕ) : ResField p) = 0 := by
    rw [← map_natCast (resMap p), resMap_eq_zero_iff]
    change ‖(p : ℂ_[p])‖ < 1
    rw [norm_p_cp]
    exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt)
  rcases (Nat.dvd_prime hp.out).mp ((ringChar.spec _ p).mp hp0) with h1 | heq
  · exact absurd h1 (CharP.ringChar_ne_one (R := ResField p))
  · have h := ringChar.charP (ResField p); rwa [heq] at h

/-- The residue field `ResField p` of `𝓞_ℂ_[p]` is algebraically closed. -/
scoped instance isAlgClosed_resField (p : ℕ) [Fact p.Prime] : IsAlgClosed (ResField p) := by
  refine IsAlgClosed.of_exists_root (ResField p) fun f hf_monic hf_irred ↦ ?_
  have hdeg : 1 ≤ f.natDegree := by
    by_contra hlt
    exact hf_irred.not_isUnit (eq_one_of_monic_natDegree_zero hf_monic (by omega) ▸ isUnit_one)
  choose lift hlift using fun i : ℕ ↦ IsLocalRing.residue_surjective (R := 𝓞_ℂ_[p]) (f.coeff i)
  let F : 𝓞_ℂ_[p][X] := X ^ f.natDegree + ∑ i ∈ range f.natDegree, C (lift i) * X ^ i
  have hF_coeff : ∀ n, F.coeff n =
      if n = f.natDegree then 1 else if n < f.natDegree then lift n else 0 := fun n ↦ by
    simp only [F, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow]
    split_ifs with h1 h2
    · rw [sum_eq_zero fun i hi ↦ by rw [mem_range] at hi; simp [show n ≠ i by omega], add_zero]
    · rw [zero_add, sum_eq_single n (fun i _ hi ↦ by simp [hi.symm]) (by simp [h2])]; simp
    · rw [zero_add, sum_eq_zero fun i hi ↦ by rw [mem_range] at hi; simp [show n ≠ i by omega]]
  have hF_map : F.map (resMap p) = f := by
    ext n; rw [coeff_map, hF_coeff]
    split_ifs with h1 h2
    · simp [h1, hf_monic.coeff_natDegree]
    · exact hlift n
    · simp [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < n)]
  have hdegF : F.natDegree = f.natDegree := le_antisymm
    (natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
      rw [hF_coeff]; simp [show n ≠ f.natDegree by omega, show ¬ n < f.natDegree by omega])
    (hF_map ▸ natDegree_map_le)
  have hF_monic : F.Monic := by rw [Monic, leadingCoeff, hdegF, hF_coeff]; simp
  let Fℂ : ℂ_[p][X] := F.map (algebraMap 𝓞_ℂ_[p] ℂ_[p])
  have hFℂ_deg : Fℂ.degree ≠ 0 := by
    rw [degree_eq_natDegree (hF_monic.map _).ne_zero, hF_monic.natDegree_map, hdegF]
    exact_mod_cast (by omega : f.natDegree ≠ 0)
  obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root Fℂ hFℂ_deg
  have hα_le1 : ‖α‖ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have heval : α ^ f.natDegree = -∑ i ∈ range f.natDegree, (lift i : ℂ_[p]) * α ^ i :=
      eq_neg_of_add_eq_zero_left <| by
        rw [IsRoot, ← coe_evalRingHom] at hα_root
        simpa [Fℂ, F, ValuationSubring.algebraMap_apply] using hα_root
    have hle : ‖α‖ ^ f.natDegree ≤ ‖α‖ ^ (f.natDegree - 1) := by
      rw [← norm_pow, heval, norm_neg]
      refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi ↦ ?_
      rw [mem_range] at hi; rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (by positivity)
        (mem_padicComplexInt_iff.mp (lift i).property)).trans
        (pow_le_pow_right₀ hgt.le (by omega))
    linarith [pow_lt_pow_right₀ hgt (by omega : f.natDegree - 1 < f.natDegree)]
  let α' : 𝓞_ℂ_[p] := ⟨α, mem_padicComplexInt_iff.mpr hα_le1⟩
  refine ⟨resMap p α', ?_⟩
  have hFα' : F.eval α' = 0 := Subtype.ext <| by
    simpa [Fℂ, α'] using (eval_map_apply (algebraMap 𝓞_ℂ_[p] ℂ_[p]) α' (p := F)).symm.trans hα_root
  rw [← hF_map, eval_map_apply, hFα', map_zero]

/-- Uniqueness of Teichmüller lifts: two elements of `𝓞_ℂ_[p]` fixed by `x ↦ x ^ (p ^ r)` (`r ≥ 1`)
that share the same residue in `ResField p` are equal. -/
theorem teichLift_unique {p r : ℕ} [hp : Fact p.Prime] (hr : 1 ≤ r)
    {t₁ t₂ : 𝓞_ℂ_[p]} (h₁ : t₁ ^ (p ^ r) = t₁) (h₂ : t₂ ^ (p ^ r) = t₂)
    (hres : resMap p t₁ = resMap p t₂) : t₁ = t₂ := by
  by_contra hne
  have hsum1 : ∑ i ∈ range (p ^ r), t₁ ^ i * t₂ ^ (p ^ r - 1 - i) = 1 :=
    sub_eq_zero.mp <| (mul_eq_zero.mp <| by
      rw [mul_sub, mul_one, mul_comm, geom_sum₂_mul, h₁, h₂, sub_self]).resolve_left
        (sub_ne_zero.mpr hne)
  have hmap := congrArg (resMap p) hsum1
  have hconst : ∑ i ∈ range (p ^ r), resMap p (t₁ ^ i * t₂ ^ (p ^ r - 1 - i)) =
      ((p ^ r : ℕ) : ResField p) * (resMap p t₂) ^ (p ^ r - 1) := by
    rw [show ∑ i ∈ range (p ^ r), resMap p (t₁ ^ i * t₂ ^ (p ^ r - 1 - i)) =
        ∑ _ ∈ range (p ^ r), (resMap p t₂) ^ (p ^ r - 1) from sum_congr rfl fun i hi ↦ by
      rw [mem_range] at hi
      rw [map_mul, map_pow, map_pow, hres, ← pow_add,
        show i + (p ^ r - 1 - i) = p ^ r - 1 by omega],
      sum_const, card_range, nsmul_eq_mul]
  rw [map_sum, map_one, hconst] at hmap
  simp [zero_pow (by omega : r ≠ 0)] at hmap

/-- The finite set of roots of `X ^ (p ^ r) - X` in `ResField p` (the subfield `𝔽_{p^r}`). -/
noncomputable def finFieldRoots (p r : ℕ) [Fact p.Prime] : Finset (ResField p) :=
  @Multiset.toFinset _ (Classical.decEq _)
    (X ^ (p ^ r) - X : (ResField p)[X]).roots

/-- The multiplicative group of `𝔽_{p^r}` inside `ResField p`. -/
noncomputable def finFieldUnits (p r : ℕ) [Fact p.Prime] : Finset (ResField p) :=
  @Finset.erase _ (Classical.decEq _) (finFieldRoots p r) 0

/-- An element of `ResField p` belongs to `finFieldUnits p r` iff it is nonzero and lies in
`finFieldRoots p r`. -/
theorem mem_finFieldUnits_iff_ne_zero {p r : ℕ} [Fact p.Prime] {y : ResField p} :
    y ∈ finFieldUnits p r ↔ y ≠ 0 ∧ y ∈ finFieldRoots p r := by
  classical
  rw [finFieldUnits, mem_erase]

private lemma natDegree_X_pow_sub_X {K : Type*} [Field K] {N : ℕ} (hN : 2 ≤ N) :
    (X ^ N - X : K[X]).natDegree = N := by
  rw [natDegree_sub_eq_left_of_natDegree_lt (by simp; omega), natDegree_X_pow]

private lemma X_pow_sub_X_ne_zero {K : Type*} [Field K] {N : ℕ} (hN : 2 ≤ N) :
    (X ^ N - X : K[X]) ≠ 0 := fun h ↦ by
  have := natDegree_X_pow_sub_X (K := K) hN; rw [h, natDegree_zero] at this; omega

/-- For `r ≥ 1`, membership in `finFieldRoots p r` is equivalent to `y ^ (p ^ r) = y`. -/
theorem mem_finFieldRoots_iff {p r : ℕ} [hp : Fact p.Prime] (hr : 1 ≤ r) (y : ResField p) :
    y ∈ finFieldRoots p r ↔ y ^ (p ^ r) = y := by
  classical
  have hN : 2 ≤ p ^ r := hp.out.two_le.trans (Nat.le_self_pow (by omega) p)
  simp [finFieldRoots, mem_roots (X_pow_sub_X_ne_zero hN), sub_eq_zero]

/-- For `r ≥ 1`, membership in `finFieldUnits p r` is equivalent to `y ^ (p ^ r - 1) = 1`. -/
theorem mem_finFieldUnits_iff {p r : ℕ} [hp : Fact p.Prime] (hr : 1 ≤ r) (y : ResField p) :
    y ∈ finFieldUnits p r ↔ y ^ (p ^ r - 1) = 1 := by
  classical
  have hN : 2 ≤ p ^ r := hp.out.two_le.trans (Nat.le_self_pow (by omega) p)
  rw [finFieldUnits, mem_erase, mem_finFieldRoots_iff hr,
    show y ^ (p ^ r) = y * y ^ (p ^ r - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
  refine ⟨fun ⟨h0, h⟩ ↦ mul_left_cancel₀ h0 (by rwa [mul_one]),
    fun h1 ↦ ⟨fun h0 ↦ ?_, by simp [h1]⟩⟩
  rw [h0, zero_pow (by omega)] at h1; exact zero_ne_one h1

private lemma exists_teichLift_and_card {p r : ℕ} [hp : Fact p.Prime] (hr : 1 ≤ r) :
    (∀ y ∈ finFieldRoots p r, ∃ t : 𝓞_ℂ_[p], t ^ (p ^ r) = t ∧ resMap p t = y) ∧
    (finFieldRoots p r).card = p ^ r := by
  classical
  let N : ℕ := p ^ r
  have hN : 2 ≤ N := hp.out.two_le.trans (Nat.le_self_pow (by omega) p)
  let P : ℂ_[p][X] := X ^ N - X
  have hP_ne : P ≠ 0 := X_pow_sub_X_ne_zero hN
  have hP_sep : P.Separable := by
    have hfac : P = X * (X ^ (N - 1) - 1) := by
      rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel (by omega)]
    have hcop : IsCoprime (X : ℂ_[p][X]) (X ^ (N - 1) - 1) :=
      ⟨X ^ (N - 2), -1, by rw [← pow_succ, show N - 2 + 1 = N - 1 by omega]; ring⟩
    rw [hfac]
    exact separable_X.mul (separable_X_pow_sub_C _ (by exact_mod_cast (by omega : N - 1 ≠ 0))
      one_ne_zero) hcop
  let S : Finset ℂ_[p] := P.roots.toFinset
  have hS_card : S.card = N := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hP_sep),
      ← (IsAlgClosed.splits P).natDegree_eq_card_roots, natDegree_X_pow_sub_X hN]
  have hS_pow : ∀ α ∈ S, α ^ N = α := fun α hα ↦ by
    simpa [P, sub_eq_zero] using (mem_roots hP_ne).mp (Multiset.mem_toFinset.mp hα)
  have hS_norm : ∀ α ∈ S, ‖α‖ ≤ 1 := fun α hα ↦ by
    by_contra hgt; push Not at hgt
    have hpow : ‖α‖ ^ N = ‖α‖ := by rw [← norm_pow, hS_pow α hα]
    linarith [show ‖α‖ < ‖α‖ ^ N by simpa using pow_lt_pow_right₀ hgt (by omega : 1 < N)]
  let mk : ∀ α, ‖α‖ ≤ 1 → 𝓞_ℂ_[p] := fun α h ↦ ⟨α, mem_padicComplexInt_iff.mpr h⟩
  let φ : ℂ_[p] → ResField p := fun α ↦ if h : ‖α‖ ≤ 1 then resMap p (mk α h) else 0
  have hmk_pow : ∀ α (hα : α ∈ S), mk α (hS_norm α hα) ^ N = mk α (hS_norm α hα) :=
    fun α hα ↦ Subtype.ext (hS_pow α hα)
  have hφ_mem : ∀ α ∈ S, φ α ∈ finFieldRoots p r := fun α hα ↦
    (mem_finFieldRoots_iff hr _).mpr <| by
      simp only [φ, hS_norm α hα, ↓reduceDIte, ← map_pow]
      exact congrArg (resMap p) (hmk_pow α hα)
  have hφ_inj : Set.InjOn φ S := fun α₁ h₁ α₂ h₂ heq ↦ congrArg Subtype.val <|
    teichLift_unique hr (hmk_pow α₁ h₁) (hmk_pow α₂ h₂)
      (by simpa only [φ, hS_norm α₁ h₁, hS_norm α₂ h₂, ↓reduceDIte] using heq)
  have hcard_le : (finFieldRoots p r).card ≤ N :=
    ((Multiset.toFinset_card_le _).trans (card_roots' _)).trans_eq (natDegree_X_pow_sub_X hN)
  have heq_set : S.image φ = finFieldRoots p r := eq_of_subset_of_card_le
    (image_subset_iff.mpr hφ_mem) (by rw [card_image_of_injOn hφ_inj, hS_card]; exact hcard_le)
  refine ⟨fun y hy ↦ ?_, by rw [← heq_set, card_image_of_injOn hφ_inj, hS_card]⟩
  rcases mem_image.mp (heq_set.symm ▸ hy) with ⟨α, hα, rfl⟩
  exact ⟨mk α (hS_norm α hα), hmk_pow α hα, by simp [φ, hS_norm α hα]⟩

/-- For `r ≥ 1`, the finite subfield `finFieldRoots p r` has cardinality `p ^ r`. -/
theorem card_finFieldRoots {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r) :
    (finFieldRoots p r).card = p ^ r :=
  (exists_teichLift_and_card hr).2

/-- For `r ≥ 1`, the unit group `finFieldUnits p r` has cardinality `p ^ r - 1`. -/
theorem card_finFieldUnits {p r : ℕ} [hp : Fact p.Prime] (hr : 1 ≤ r) :
    (finFieldUnits p r).card = p ^ r - 1 := by
  classical
  have h0 : (0 : ResField p) ∈ finFieldRoots p r := by
    rw [mem_finFieldRoots_iff hr, zero_pow (pow_ne_zero r hp.out.ne_zero)]
  rw [finFieldUnits, card_erase_of_mem h0, card_finFieldRoots hr]

private lemma pow_pow_mul_eq_self {M : Type*} [Monoid M] {p r k : ℕ} (hk : 1 ≤ k) {t : M}
    (ht : t ^ (p ^ r) = t) : t ^ (p ^ (r * k)) = t := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · simpa using ht
    · rw [Nat.mul_succ, pow_add, pow_mul, ih (by omega), ht]

/-- If `r ∣ s` with `1 ≤ r` and `1 ≤ s`, then `finFieldRoots p r ⊆ finFieldRoots p s`. -/
theorem finFieldRoots_subset_of_dvd {p r s : ℕ} [Fact p.Prime] (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hd : r ∣ s) : finFieldRoots p r ⊆ finFieldRoots p s := by
  rcases hd with ⟨k, rfl⟩
  intro y hy
  rw [mem_finFieldRoots_iff hr] at hy
  rw [mem_finFieldRoots_iff hs]
  exact pow_pow_mul_eq_self (by rcases k with _ | k <;> simp_all) hy

/-- For `r ≥ 1`, `0` belongs to `finFieldRoots p r`. -/
theorem zero_mem_finFieldRoots {p r : ℕ} [hp : Fact p.Prime] (hr : 1 ≤ r) :
    (0 : ResField p) ∈ finFieldRoots p r := by
  rw [mem_finFieldRoots_iff hr, zero_pow (pow_ne_zero r hp.out.ne_zero)]

/-- For `r ≥ 1`, `1` belongs to `finFieldRoots p r`. -/
theorem one_mem_finFieldRoots {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r) :
    (1 : ResField p) ∈ finFieldRoots p r := by
  rw [mem_finFieldRoots_iff hr, one_pow]

/-- For `r ≥ 1`, `finFieldRoots p r` is closed under addition. -/
theorem add_mem_finFieldRoots {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r) {x y : ResField p}
    (hx : x ∈ finFieldRoots p r) (hy : y ∈ finFieldRoots p r) :
    x + y ∈ finFieldRoots p r := by
  rw [mem_finFieldRoots_iff hr] at hx hy ⊢
  rw [add_pow_char_pow, hx, hy]

/-- For `r ≥ 1`, `finFieldRoots p r` is closed under multiplication. -/
theorem mul_mem_finFieldRoots {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r) {x y : ResField p}
    (hx : x ∈ finFieldRoots p r) (hy : y ∈ finFieldRoots p r) :
    x * y ∈ finFieldRoots p r := by
  rw [mem_finFieldRoots_iff hr] at hx hy ⊢
  rw [mul_pow, hx, hy]

/-- For `r ≥ 1`, `finFieldRoots p r` is closed under natural-number powers. -/
theorem pow_mem_finFieldRoots {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r) {x : ResField p}
    (hx : x ∈ finFieldRoots p r) (n : ℕ) : x ^ n ∈ finFieldRoots p r := by
  rw [mem_finFieldRoots_iff hr] at hx ⊢
  rw [← pow_mul, mul_comm, pow_mul, hx]

/-- For `r ≥ 1`, `finFieldRoots p r` is closed under negation. -/
theorem neg_mem_finFieldRoots {p r : ℕ} [hp : Fact p.Prime] (hr : 1 ≤ r) {x : ResField p}
    (hx : x ∈ finFieldRoots p r) : -x ∈ finFieldRoots p r := by
  rw [mem_finFieldRoots_iff hr] at hx ⊢
  have hsum := add_pow_char_pow x (-x) p r
  rw [add_neg_cancel, zero_pow (pow_ne_zero r hp.out.ne_zero), hx] at hsum
  exact eq_neg_of_add_eq_zero_right hsum.symm

/-- For `r ≥ 1`, `finFieldRoots p r` is closed under finite sums. -/
theorem sum_mem_finFieldRoots {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r) {ι : Type*} (s : Finset ι)
    {f : ι → ResField p} (hf : ∀ i ∈ s, f i ∈ finFieldRoots p r) :
    ∑ i ∈ s, f i ∈ finFieldRoots p r := by
  rw [mem_finFieldRoots_iff hr, sum_pow_char_pow]
  exact sum_congr rfl fun i hi ↦ (mem_finFieldRoots_iff hr _).mp (hf i hi)

/-- For `r ≥ 1`, `finFieldRoots p r` is closed under finite products. -/
theorem prod_mem_finFieldRoots {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r) {ι : Type*} (s : Finset ι)
    {f : ι → ResField p} (hf : ∀ i ∈ s, f i ∈ finFieldRoots p r) :
    ∏ i ∈ s, f i ∈ finFieldRoots p r := by
  rw [mem_finFieldRoots_iff hr, ← prod_pow]
  exact prod_congr rfl fun i hi ↦ (mem_finFieldRoots_iff hr _).mp (hf i hi)

/-- Every element of `finFieldUnits p r` belongs to `finFieldRoots p r`. -/
theorem finFieldUnits_subset_roots {p r : ℕ} [Fact p.Prime] :
    finFieldUnits p r ⊆ finFieldRoots p r := by
  classical
  exact erase_subset _ _

/-- For `r ≥ 1`, `finFieldUnits p r` is closed under multiplication. -/
theorem mul_mem_finFieldUnits {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r) {x y : ResField p}
    (hx : x ∈ finFieldUnits p r) (hy : y ∈ finFieldUnits p r) :
    x * y ∈ finFieldUnits p r := by
  rw [mem_finFieldUnits_iff hr] at hx hy ⊢
  rw [mul_pow, hx, hy, mul_one]

/-- For `r ≥ 1`, `finFieldUnits p r` is closed under multiplicative inversion. -/
theorem inv_mem_finFieldUnits {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r) {x : ResField p}
    (hx : x ∈ finFieldUnits p r) : x⁻¹ ∈ finFieldUnits p r := by
  rw [mem_finFieldUnits_iff hr] at hx ⊢
  rw [inv_pow, hx, inv_one]

/-- The unique Teichmüller lift `teichLift p y ∈ 𝓞_ℂ_[p]` of an element `y : ResField p` lying in
some finite subfield `finFieldRoots p r` (`r ≥ 1`), characterized by
`(teichLift p y) ^ (p ^ r) = teichLift p y` and `resMap p (teichLift p y) = y`, and defaulting to
`0` outside the union of finite subfields. -/
noncomputable def teichLift (p : ℕ) [Fact p.Prime] (y : ResField p) : 𝓞_ℂ_[p] :=
  @dite _ (∃ r : ℕ, 1 ≤ r ∧ ∃ t : 𝓞_ℂ_[p], t ^ (p ^ r) = t ∧ resMap p t = y)
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose (Classical.choose_spec h).2) (fun _ ↦ 0)

/-- Any element `t : 𝓞_ℂ_[p]` satisfying `t ^ (p ^ r) = t` (`r ≥ 1`) equals the Teichmüller lift
of its residue `resMap p t`. -/
theorem teichLift_eq_of_pow_eq {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r) {t : 𝓞_ℂ_[p]}
    (ht : t ^ (p ^ r) = t) : teichLift p (resMap p t) = t := by
  have hex : ∃ r' : ℕ, 1 ≤ r' ∧ ∃ t' : 𝓞_ℂ_[p], t' ^ (p ^ r') = t' ∧ resMap p t' = resMap p t :=
    ⟨r, hr, t, ht, rfl⟩
  simp only [teichLift, hex, ↓reduceDIte]
  have hsp := Classical.choose_spec hex
  have ht' := Classical.choose_spec hsp.2
  exact teichLift_unique (Nat.mul_pos hr hsp.1)
    (mul_comm r _ ▸ pow_pow_mul_eq_self hr ht'.1) (pow_pow_mul_eq_self hsp.1 ht) ht'.2

/-- For `r ≥ 1` and `y ∈ finFieldRoots p r`, the Teichmüller lift satisfies
`(teichLift p y) ^ (p ^ r) = teichLift p y`. -/
theorem teichLift_pow_eq {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r) {y : ResField p}
    (hy : y ∈ finFieldRoots p r) : (teichLift p y) ^ (p ^ r) = teichLift p y := by
  rcases (exists_teichLift_and_card hr).1 y hy with ⟨t, ht, rfl⟩
  rw [teichLift_eq_of_pow_eq hr ht, ht]

/-- For `r ≥ 1` and `y ∈ finFieldRoots p r`, the Teichmüller lift reduces modulo the maximal ideal
back to `y`. -/
theorem resMap_teichLift {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r) {y : ResField p}
    (hy : y ∈ finFieldRoots p r) : resMap p (teichLift p y) = y := by
  rcases (exists_teichLift_and_card hr).1 y hy with ⟨t, ht, rfl⟩
  rw [teichLift_eq_of_pow_eq hr ht]

/-- The Teichmüller lift of `0` is `0`. -/
@[simp, grind =]
theorem teichLift_zero (p : ℕ) [hp : Fact p.Prime] : teichLift p 0 = 0 := by
  simpa using teichLift_eq_of_pow_eq (p := p) (r := 1) le_rfl (t := 0)
    (by simp [zero_pow hp.out.ne_zero])

/-- The Teichmüller lift of `1` is `1`. -/
@[simp, grind =]
theorem teichLift_one (p : ℕ) [Fact p.Prime] : teichLift p 1 = 1 := by
  simpa using teichLift_eq_of_pow_eq (p := p) (r := 1) le_rfl (t := 1) (by simp)

/-- The Teichmüller lift is multiplicative on `finFieldRoots p r` (`r ≥ 1`). -/
theorem teichLift_mul {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r) {x y : ResField p}
    (hx : x ∈ finFieldRoots p r) (hy : y ∈ finFieldRoots p r) :
    teichLift p (x * y) = teichLift p x * teichLift p y := by
  have hres : resMap p (teichLift p x * teichLift p y) = x * y := by
    rw [map_mul, resMap_teichLift hr hx, resMap_teichLift hr hy]
  rw [← hres, teichLift_eq_of_pow_eq hr
    (by rw [mul_pow, teichLift_pow_eq hr hx, teichLift_pow_eq hr hy])]

/-- The Teichmüller lift commutes with natural-number powers on `finFieldRoots p r` (`r ≥ 1`). -/
theorem teichLift_pow {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r) {x : ResField p}
    (hx : x ∈ finFieldRoots p r) (n : ℕ) : teichLift p (x ^ n) = teichLift p x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, teichLift_mul hr (pow_mem_finFieldRoots hr hx n) hx, ih]

/-- For `r ≥ 1` and `y ∈ finFieldUnits p r`, the Teichmüller lift is a `(p ^ r - 1)`-th root of
unity in `ℂ_[p]`. -/
theorem teichLift_pow_sub_one_eq_one {p r : ℕ} [hp : Fact p.Prime] (hr : 1 ≤ r) {y : ResField p}
    (hy : y ∈ finFieldUnits p r) : ((teichLift p y : ℂ_[p])) ^ (p ^ r - 1) = 1 := by
  have ⟨hy0, hy_root⟩ := mem_finFieldUnits_iff_ne_zero.mp hy
  have ht0 : (teichLift p y : ℂ_[p]) ≠ 0 := fun h0 ↦ by
    have ht : teichLift p y = 0 := Subtype.ext h0
    exact hy0 <| by simpa [ht] using (resMap_teichLift hr hy_root).symm
  refine mul_left_cancel₀ ht0 ?_
  rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow r p hp.out.pos), mul_one]
  exact congrArg Subtype.val (teichLift_pow_eq hr hy_root)

/-- Every Teichmüller lift has `p`-adic norm at most `1` in `ℂ_[p]`. -/
theorem norm_teichLift_le_one {p : ℕ} [Fact p.Prime] (y : ResField p) :
    ‖(teichLift p y : ℂ_[p])‖ ≤ 1 :=
  mem_padicComplexInt_iff.mp (teichLift p y).property

/-- The Frobenius trace sum `∑_{i < r} y ^ (p ^ i)` in `ResField p`. -/
noncomputable def frobSum (p r : ℕ) [Fact p.Prime] (y : ResField p) : ResField p :=
  ∑ i ∈ range r, y ^ (p ^ i)

private lemma zmodCast_eq_val {p : ℕ} [hp : Fact p.Prime] (z : ZMod p) :
    ZMod.castHom (dvd_refl p) (ResField p) z = (z.val : ResField p) := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  rw [← map_natCast (ZMod.castHom (dvd_refl p) (ResField p)), ZMod.natCast_zmod_val]

/-- Trace from `finFieldRoots p r` to `ZMod p`. -/
noncomputable def traceZMod (p r : ℕ) [Fact p.Prime] (y : ResField p) : ZMod p :=
  @dite _ (∃ z : ZMod p, (z.val : ResField p) = frobSum p r y) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- For `r ≥ 1` and `y ∈ finFieldRoots p r`, casting `(traceZMod p r y).val` into `ResField p`
recovers the Frobenius trace sum `frobSum p r y`. -/
theorem cast_traceZMod {p r : ℕ} [hp : Fact p.Prime] (hr : 1 ≤ r) {y : ResField p}
    (hy : y ∈ finFieldRoots p r) : ((traceZMod p r y).val : ResField p) = frobSum p r y := by
  classical
  have hfrob : frobSum p r y ∈ finFieldRoots p 1 := by
    rw [mem_finFieldRoots_iff hr] at hy
    rw [mem_finFieldRoots_iff le_rfl, pow_one, frobSum, sum_pow_char]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    simp only [← pow_mul, ← pow_succ]
    rw [sum_range_succ, sum_range_succ', pow_zero, pow_one, hy, add_comm]
  let φ := ZMod.castHom (dvd_refl p) (ResField p)
  have hsub : univ.image φ ⊆ finFieldRoots p 1 := image_subset_iff.mpr fun z _ ↦ by
    rw [mem_finFieldRoots_iff le_rfl, pow_one, ← map_pow, ZMod.pow_card]
  have heq : univ.image φ = finFieldRoots p 1 := eq_of_subset_of_card_le hsub <| by
    rw [card_image_of_injective _ φ.injective, card_univ, ZMod.card, card_finFieldRoots le_rfl,
      pow_one]
  have hex : ∃ z : ZMod p, (z.val : ResField p) = frobSum p r y := by
    rcases mem_image.mp (heq.symm ▸ hfrob) with ⟨z, _, hz⟩
    exact ⟨z, zmodCast_eq_val z ▸ hz⟩
  simp only [traceZMod, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

/-- Characterization of `traceZMod p r y` by its image in `ResField p`: if `z : ZMod p` casts to
`frobSum p r y`, then `traceZMod p r y = z`. -/
theorem traceZMod_eq_of_cast {p r : ℕ} [hp : Fact p.Prime] (hr : 1 ≤ r) {y : ResField p}
    (hy : y ∈ finFieldRoots p r) {z : ZMod p} (hz : (z.val : ResField p) = frobSum p r y) :
    traceZMod p r y = z :=
  (ZMod.castHom (dvd_refl p) (ResField p)).injective <| by
    rw [zmodCast_eq_val, zmodCast_eq_val, cast_traceZMod hr hy, hz]

/-- The finite-field trace of `0` is `0`. -/
theorem traceZMod_zero {p r : ℕ} [hp : Fact p.Prime] (hr : 1 ≤ r) :
    traceZMod p r 0 = 0 := by
  apply traceZMod_eq_of_cast hr (zero_mem_finFieldRoots hr)
  simp [frobSum, zero_pow (pow_ne_zero _ hp.out.ne_zero)]

/-- The finite-field trace `traceZMod p r` is additive on `finFieldRoots p r` (`r ≥ 1`). -/
theorem traceZMod_add {p r : ℕ} [hp : Fact p.Prime] (hr : 1 ≤ r) {x y : ResField p}
    (hx : x ∈ finFieldRoots p r) (hy : y ∈ finFieldRoots p r) :
    traceZMod p r (x + y) = traceZMod p r x + traceZMod p r y := by
  apply traceZMod_eq_of_cast hr (add_mem_finFieldRoots hr hx hy)
  rw [← zmodCast_eq_val, map_add, zmodCast_eq_val, zmodCast_eq_val,
    cast_traceZMod hr hx, cast_traceZMod hr hy, frobSum, frobSum, frobSum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ (add_pow_char_pow x y p i).symm

/-- Non-degeneracy of the finite-field trace: for every `r ≥ 1`, there exists
`y ∈ finFieldRoots p r` with `traceZMod p r y ≠ 0`. -/
theorem exists_traceZMod_ne_zero {p r : ℕ} [hp : Fact p.Prime] (hr : 1 ≤ r) :
    ∃ y ∈ finFieldRoots p r, traceZMod p r y ≠ 0 := by
  classical
  let Ptr : (ResField p)[X] := ∑ i ∈ range r, X ^ (p ^ i)
  have hPtr_ne : Ptr ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun q : (ResField p)[X] ↦ q.coeff 1) h0
    simp only [Ptr, finsetSum_coeff, coeff_X_pow, coeff_zero] at hc
    rw [sum_eq_single 0 (fun i _ hi ↦ by
      have : 1 < p ^ i := hp.out.one_lt.trans_le (Nat.le_self_pow hi p)
      simp [show 1 ≠ p ^ i by omega]) (by simp [show 0 < r by omega])] at hc
    simp at hc
  have hPtr_deg : Ptr.natDegree ≤ p ^ (r - 1) :=
    (natDegree_sum_le _ _).trans <| Finset.sup_le fun i hi ↦ by
      simp only [Function.comp_apply, natDegree_X_pow]
      exact Nat.pow_le_pow_right hp.out.pos (Nat.le_sub_one_of_lt (mem_range.mp hi))
  have hlt : Ptr.roots.toFinset.card < (finFieldRoots p r).card :=
    ((Multiset.toFinset_card_le _).trans (card_roots' _)).trans hPtr_deg |>.trans_lt
      (Nat.pow_lt_pow_right hp.out.one_lt (by omega)) |>.trans_eq (card_finFieldRoots hr).symm
  obtain ⟨y, hy_mem, hy_not⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨y, hy_mem, fun htr0 ↦ hy_not ?_⟩
  rw [Multiset.mem_toFinset, mem_roots hPtr_ne, IsRoot, ← coe_evalRingHom]
  simp only [Ptr, map_sum, map_pow, coe_evalRingHom, eval_X]
  change frobSum p r y = 0
  rw [← cast_traceZMod hr hy_mem, htr0, ZMod.val_zero, Nat.cast_zero]

end AlgebraicGeometry.Dwork
