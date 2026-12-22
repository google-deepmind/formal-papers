module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.FieldTheory.Finite.GaloisField
public import PaperLib.InformationTheory.Coding.SingletonBound
public import TauCeti.InformationTheory.Coding.Systematic.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.InformationTheory.Coding.GeneratorParityCheck
import TauCeti.InformationTheory.Hamming

/-!
# Primitive Binary BCH Codes and Shortened Systematic Bounds

This module develops narrow-sense primitive binary Bose–Chaudhuri–Hocquenghem (BCH) codes of
length $2^m - 1$ over $\mathbb{F}_2 = \mathrm{ZMod}\ 2$, their characteristic-$2$ Frobenius
syndrome vanishing, the Vandermonde BCH minimum-distance bound, the rank–nullity dimension lower
bound, coordinate shortening to systematic binary encoders, and the logarithmic redundancy upper
bound:

1. **Binary BCH syndrome map and code**: `TauCeti.binaryBCHSyndromeMap` and
   `TauCeti.binaryBCHCode`, together with their definitional, membership, zero-radius, and
   antitonicity API.
2. **Characteristic-$2$ Frobenius vanishing and BCH distance bound**:
   `TauCeti.sum_cast_mul_pow_eq_zero_of_mem_binaryBCHCode` extends odd-power syndrome vanishing to
   all $1 \le j \le 2t$ by squaring in $\mathbb{F}_{2^m}$;
   `TauCeti.two_mul_add_one_le_hammingNorm_of_mem_binaryBCHCode` and
   `TauCeti.le_hammingMinDist_binaryBCHCode` deduce minimum Hamming weight and distance at least
   $2t + 1$ via Vandermonde nonsingularity.
3. **Rank–nullity dimension bound**: `TauCeti.le_finrank_binaryBCHCode` proves
   $2^m - 1 - mt \le \dim_{\mathbb{F}_2} \mathrm{BCH}(m, \alpha, t)$ for $m \neq 0$.
4. **Shortened systematic BCH encoders and logarithmic redundancy**:
   `TauCeti.exists_systematic_binary_code_of_bch` shortens a primitive binary BCH code along an
   information set to obtain systematic $\mathbb{F}_2$-linear encoders of message length $k$,
   redundancy $r \le mt$, and minimum distance at least $2t + 1$;
   `TauCeti.exists_systematic_binary_code_redundancy_lt` optimizes the extension degree $m$ to
   achieve redundancy $r < t \log_2(2k) / (1 - (t / k) \log_2 e)$ whenever $(t / k) \log_2 e < 1$.
5. **Concrete nontrivial witnesses**: `TauCeti.exists_binaryBCHCode_three_one` exhibits the
   $[7, 4, 3]_2$ primitive binary BCH code at $m = 3, t = 1$,
   `TauCeti.exists_systematic_binary_code_two_one` instantiates the logarithmic redundancy bound
   at $k = 2, t = 1$, and `TauCeti.hammingNorm_systematic_code_ne_zero` verifies zero-message
   vanishing and nonzero codeword weight.

## Main declarations

* `TauCeti.binaryBCHSyndromeMap`, `TauCeti.binaryBCHSyndromeMap_def`,
  `TauCeti.binaryBCHSyndromeMap_apply`.
* `TauCeti.binaryBCHCode`, `TauCeti.binaryBCHCode_def`, `TauCeti.mem_binaryBCHCode_iff`,
  `TauCeti.binaryBCHCode_zero_right`, `TauCeti.binaryBCHCode_antitone`.
* `TauCeti.sum_cast_mul_pow_eq_zero_of_mem_binaryBCHCode`,
  `TauCeti.two_mul_add_one_le_hammingNorm_of_mem_binaryBCHCode`,
  `TauCeti.le_hammingMinDist_binaryBCHCode`.
* `TauCeti.le_finrank_binaryBCHCode`.
* `TauCeti.exists_systematic_binary_code_of_bch`,
  `TauCeti.exists_systematic_binary_code_redundancy_lt`.
* `TauCeti.hammingNorm_systematic_code_ne_zero`, `TauCeti.exists_binaryBCHCode_three_one`,
  `TauCeti.exists_systematic_binary_code_two_one`.

## References

* Hoang Ly, Emina Soljanin, *On the Redundancy of Function-Correcting Codes over Finite Fields*,
  arXiv:2504.14410 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset

namespace TauCeti

/-! ### Binary BCH syndrome map and code -/

section Definitions

private lemma zmod_two_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

private lemma castHom_zmod_two_sq (m : ℕ) (x : ZMod 2) :
    ZMod.castHom (by norm_num) (GaloisField 2 m) x ^ 2 =
      ZMod.castHom (by norm_num) (GaloisField 2 m) x := by
  rw [← map_pow]
  congr 1
  fin_cases x <;> rfl

private lemma castHom_smul (m : ℕ) (a : ZMod 2) (x : GaloisField 2 m) :
    ZMod.castHom (by norm_num) (GaloisField 2 m) a * x = a • x := by
  rcases ZMod.natCast_zmod_surjective a with ⟨k, rfl⟩
  rw [map_natCast, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

/-- The $\mathbb{F}_2$-linear syndrome map of the narrow-sense binary BCH code of length
$2^m - 1$ and designed distance $2t + 1$ with respect to $\alpha \in \mathbb{F}_{2^m}^\times$,
mapping $c \in \mathbb{F}_2^{2^m - 1}$ to the tuple of odd-power syndromes
$\bigl(\sum_{i=0}^{2^m - 2} c_i \alpha^{(2s + 1)i}\bigr)_{0 \le s < t}$. -/
def binaryBCHSyndromeMap (m t : ℕ) (α : (GaloisField 2 m)ˣ) :
    (Fin (2 ^ m - 1) → ZMod 2) →ₗ[ZMod 2] (Fin t → GaloisField 2 m) where
  toFun c s := ∑ i : Fin (2 ^ m - 1),
    ZMod.castHom (by norm_num) (GaloisField 2 m) (c i) *
      (α : GaloisField 2 m) ^ ((2 * s.val + 1) * i.val)
  map_add' c₁ c₂ := by
    ext s
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    ext s
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, map_mul]
    rw [← castHom_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc]

/-- Definitional constructor equation for `binaryBCHSyndromeMap`. -/
theorem binaryBCHSyndromeMap_def (m t : ℕ) (α : (GaloisField 2 m)ˣ) :
    binaryBCHSyndromeMap m t α =
      { toFun := fun c s ↦ ∑ i : Fin (2 ^ m - 1),
          ZMod.castHom (by norm_num) (GaloisField 2 m) (c i) *
            (α : GaloisField 2 m) ^ ((2 * s.val + 1) * i.val)
        map_add' := fun c₁ c₂ ↦ by
          ext s
          simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
        map_smul' := fun a c ↦ by
          ext s
          simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, map_mul]
          rw [← castHom_smul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_assoc] } := (rfl)

/-- Pointwise evaluation of `binaryBCHSyndromeMap` at syndrome coordinate `s`. -/
@[simp, grind =]
theorem binaryBCHSyndromeMap_apply (m t : ℕ) (α : (GaloisField 2 m)ˣ)
    (c : Fin (2 ^ m - 1) → ZMod 2) (s : Fin t) :
    binaryBCHSyndromeMap m t α c s = ∑ i : Fin (2 ^ m - 1),
      ZMod.castHom (by norm_num) (GaloisField 2 m) (c i) *
        (α : GaloisField 2 m) ^ ((2 * s.val + 1) * i.val) := (rfl)

/-- The narrow-sense binary BCH code of length $2^m - 1$ and designed distance $2t + 1$ with
respect to $\alpha \in \mathbb{F}_{2^m}^\times$, defined as the kernel of
`binaryBCHSyndromeMap m t α`. -/
def binaryBCHCode {m : ℕ} (α : (GaloisField 2 m)ˣ) (t : ℕ) :
    LinearCode (ZMod 2) (Fin (2 ^ m - 1)) :=
  LinearMap.ker (binaryBCHSyndromeMap m t α)

/-- Definitional equation for `binaryBCHCode`. -/
theorem binaryBCHCode_def {m : ℕ} (α : (GaloisField 2 m)ˣ) (t : ℕ) :
    binaryBCHCode α t = LinearMap.ker (binaryBCHSyndromeMap m t α) := (rfl)

/-- A binary word belongs to `binaryBCHCode α t` if and only if all $t$ odd-power syndromes
$\sum_i c_i \alpha^{(2s+1)i}$ ($0 \le s < t$) vanish in $\mathbb{F}_{2^m}$. -/
@[simp, grind =]
theorem mem_binaryBCHCode_iff {m : ℕ} {α : (GaloisField 2 m)ˣ} {t : ℕ}
    {c : Fin (2 ^ m - 1) → ZMod 2} :
    c ∈ binaryBCHCode α t ↔ ∀ s : Fin t, ∑ i : Fin (2 ^ m - 1),
      ZMod.castHom (by norm_num) (GaloisField 2 m) (c i) *
        (α : GaloisField 2 m) ^ ((2 * s.val + 1) * i.val) = 0 := by
  rw [binaryBCHCode_def, LinearMap.mem_ker, funext_iff]
  simp only [binaryBCHSyndromeMap_apply, Pi.zero_apply]

/-- At designed error-correction radius $t = 0$, the binary BCH code is the entire word space
$\mathbb{F}_2^{2^m - 1}$. -/
@[simp]
theorem binaryBCHCode_zero_right {m : ℕ} (α : (GaloisField 2 m)ˣ) :
    binaryBCHCode α 0 = ⊤ := by
  ext c
  simp

/-- `binaryBCHCode α t` is antitone in the designed error-correction radius $t$. -/
@[gcongr]
theorem binaryBCHCode_antitone {m : ℕ} (α : (GaloisField 2 m)ˣ) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    binaryBCHCode α t₂ ≤ binaryBCHCode α t₁ := by
  intro c hc
  rw [mem_binaryBCHCode_iff] at hc ⊢
  intro s
  exact hc ⟨s.val, lt_of_lt_of_le s.isLt ht⟩

end Definitions

/-! ### Characteristic-2 Frobenius vanishing and BCH minimum-distance bound -/

section BCHBound

/-- In characteristic $2$, vanishing of the odd-power syndromes up to $2t - 1$ implies vanishing
of all consecutive power sums $\sum_i c_i \alpha^{j i}$ for $1 \le j \le 2t$. -/
theorem sum_cast_mul_pow_eq_zero_of_mem_binaryBCHCode {m : ℕ} (hm : m ≠ 0)
    {α : (GaloisField 2 m)ˣ} {t : ℕ} {c : Fin (2 ^ m - 1) → ZMod 2}
    (hc : c ∈ binaryBCHCode α t) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 2 * t) :
    ∑ i : Fin (2 ^ m - 1),
      ZMod.castHom (by norm_num) (GaloisField 2 m) (c i) *
        (α : GaloisField 2 m) ^ (j * i.val) = 0 := by
  rcases m with _ | m
  · exact absurd rfl hm
  · induction j using Nat.strong_induction_on with
    | ind j ih =>
      rcases Nat.mod_two_eq_zero_or_one j with hj_even | hj_odd
      · have hq_pos : 1 ≤ j / 2 := by omega
        have hq_lt : j / 2 < j := Nat.div_lt_self (by omega) (by norm_num)
        have hq_le : j / 2 ≤ 2 * t := by omega
        have h_prev := ih (j / 2) hq_lt hq_pos hq_le
        have hj_eq : j = 2 * (j / 2) := by omega
        have h_frob : (∑ i : Fin (2 ^ (m + 1) - 1),
            ZMod.castHom (by norm_num) (GaloisField 2 (m + 1)) (c i) *
              (α : GaloisField 2 (m + 1)) ^ ((j / 2) * i.val)) ^ 2 =
            ∑ i : Fin (2 ^ (m + 1) - 1),
              ZMod.castHom (by norm_num) (GaloisField 2 (m + 1)) (c i) *
                (α : GaloisField 2 (m + 1)) ^ (j * i.val) := by
          rw [sum_pow_char]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_pow, castHom_zmod_two_sq, ← pow_mul, mul_comm _ 2, ← mul_assoc, ← hj_eq]
        rw [← h_frob, h_prev, sq, mul_zero]
      · have hs_lt : j / 2 < t := by omega
        have hj_eq : j = 2 * (j / 2) + 1 := by omega
        rw [hj_eq]
        exact (mem_binaryBCHCode_iff.mp hc) ⟨j / 2, hs_lt⟩

/-- **BCH Minimum-Distance Bound**: if $\alpha \in \mathbb{F}_{2^m}^\times$ is a primitive
element (`orderOf α = 2 ^ m - 1`) and $2t + 1 \le 2^m - 1$, then every nonzero codeword in
`binaryBCHCode α t` has Hamming weight at least $2t + 1$. -/
theorem two_mul_add_one_le_hammingNorm_of_mem_binaryBCHCode {m : ℕ} (hm : m ≠ 0)
    {α : (GaloisField 2 m)ˣ} (hα : orderOf α = 2 ^ m - 1) {t : ℕ}
    (hnt : 2 * t + 1 ≤ 2 ^ m - 1) {c : Fin (2 ^ m - 1) → ZMod 2}
    (hc : c ∈ binaryBCHCode α t) (hc0 : c ≠ 0) :
    2 * t + 1 ≤ hammingNorm c := by
  by_cases hfull : hammingNorm c = 2 ^ m - 1
  · rw [hfull]
    exact hnt
  by_contra! hw_lt
  have hw_le : hammingNorm c ≤ 2 * t := Nat.lt_succ_iff.mp hw_lt
  let S : Finset (Fin (2 ^ m - 1)) := Finset.univ.filter (fun i ↦ c i ≠ 0)
  have hw_eq : S.card = hammingNorm c := rfl
  have hw_pos : 0 < S.card := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc0
    exact Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  let e : Fin S.card ≃ S := S.equivFin.symm
  let idx : Fin S.card → Fin (2 ^ m - 1) := fun l ↦ (e l).val
  let x : Fin S.card → GaloisField 2 m := fun l ↦ (α : GaloisField 2 m) ^ (idx l).val
  have hx_inj : Function.Injective x := by
    intro l₁ l₂ hl
    have hu : α ^ (idx l₁).val = α ^ (idx l₂).val := Units.ext hl
    have h1 : (idx l₁).val ∈ Set.Iio (orderOf α) := by
      rw [Set.mem_Iio, hα]
      exact (idx l₁).isLt
    have h2 : (idx l₂).val ∈ Set.Iio (orderOf α) := by
      rw [Set.mem_Iio, hα]
      exact (idx l₂).isLt
    have hval : (idx l₁).val = (idx l₂).val := pow_injOn_Iio_orderOf h1 h2 hu
    exact e.injective (Subtype.ext (Fin.ext hval))
  have hsum : ∀ r : Fin S.card, (∑ l : Fin S.card, x l * x l ^ r.val) = 0 := by
    intro r
    have hr1 : 1 ≤ r.val + 1 := Nat.succ_pos r.val
    have hr2 : r.val + 1 ≤ 2 * t := by
      have hrl : r.val + 1 ≤ S.card := r.isLt
      omega
    have hvan := sum_cast_mul_pow_eq_zero_of_mem_binaryBCHCode hm hc hr1 hr2
    have hsub : ∑ i : Fin (2 ^ m - 1),
        ZMod.castHom (by norm_num) (GaloisField 2 m) (c i) *
          (α : GaloisField 2 m) ^ ((r.val + 1) * i.val) =
        ∑ i ∈ S, ZMod.castHom (by norm_num) (GaloisField 2 m) (c i) *
          (α : GaloisField 2 m) ^ ((r.val + 1) * i.val) := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro i _ hiS
      have hci : c i = 0 := by
        simpa [S] using hiS
      rw [hci, map_zero, zero_mul]
    rw [hsub, ← Finset.sum_coe_sort S] at hvan
    have heqv := Fintype.sum_equiv e
      (fun l : Fin S.card ↦
        ZMod.castHom (by norm_num) (GaloisField 2 m) (c (idx l)) *
          (α : GaloisField 2 m) ^ ((r.val + 1) * (idx l).val))
      (fun i : S ↦ ZMod.castHom (by norm_num) (GaloisField 2 m) (c i.val) *
        (α : GaloisField 2 m) ^ ((r.val + 1) * i.val.val))
      (fun l ↦ rfl)
    rw [← heqv] at hvan
    refine Eq.trans (Finset.sum_congr rfl fun l _ ↦ ?_) hvan
    have hcl_ne : c (idx l) ≠ 0 := (Finset.mem_filter.mp (e l).property).2
    have hcl_one : c (idx l) = 1 := zmod_two_eq_one_of_ne_zero hcl_ne
    rw [hcl_one, map_one, one_mul]
    simp only [x, ← pow_mul, ← pow_add]
    congr 1
    ring
  have hx_zero : x = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hx_inj hsum
  have hl0 := congrFun hx_zero ⟨0, hw_pos⟩
  exact pow_ne_zero _ α.ne_zero hl0

/-- If `binaryBCHCode α t` is nontrivial with primitive $\alpha$ and $2t + 1 \le 2^m - 1$, then
its minimum Hamming distance is at least $2t + 1$. -/
theorem le_hammingMinDist_binaryBCHCode {m : ℕ} (hm : m ≠ 0) {α : (GaloisField 2 m)ˣ}
    (hα : orderOf α = 2 ^ m - 1) {t : ℕ} (hnt : 2 * t + 1 ≤ 2 ^ m - 1)
    (hne : binaryBCHCode α t ≠ ⊥) :
    2 * t + 1 ≤ (binaryBCHCode α t : Set (Fin (2 ^ m - 1) → ZMod 2)).hammingMinDist := by
  have hne' : (binaryBCHCode α t).toAddSubgroup ≠ ⊥ :=
    fun h ↦ hne (Submodule.toAddSubgroup_injective h)
  rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hne']
  intro c hc hc0
  exact two_mul_add_one_le_hammingNorm_of_mem_binaryBCHCode hm hα hnt hc hc0

end BCHBound

/-! ### Rank-nullity dimension bound -/

section Dimension

/-- **BCH Dimension Lower Bound**: for $m \neq 0$, the $\mathbb{F}_2$-dimension of
`binaryBCHCode α t` is at least $2^m - 1 - mt$. -/
theorem le_finrank_binaryBCHCode {m : ℕ} (hm : m ≠ 0) (α : (GaloisField 2 m)ˣ) (t : ℕ) :
    2 ^ m - 1 - m * t ≤ Module.finrank (ZMod 2) (binaryBCHCode α t) := by
  have h_rn := LinearMap.finrank_range_add_finrank_ker (binaryBCHSyndromeMap m t α)
  rw [← binaryBCHCode_def] at h_rn
  have h_dom : Module.finrank (ZMod 2) (Fin (2 ^ m - 1) → ZMod 2) = 2 ^ m - 1 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have h_range : Module.finrank (ZMod 2) (LinearMap.range (binaryBCHSyndromeMap m t α)) ≤
      Module.finrank (ZMod 2) (Fin t → GaloisField 2 m) :=
    Submodule.finrank_le _
  have h_cod : Module.finrank (ZMod 2) (Fin t → GaloisField 2 m) = m * t := by
    rw [Module.finrank_pi_fintype, GaloisField.finrank 2 hm, Finset.sum_const,
      Finset.card_fin, smul_eq_mul, mul_comm]
  omega

end Dimension

/-! ### Code shortening and systematic binary BCH existence -/

section SystematicShortening

private lemma exists_primitive_unit {m : ℕ} (hm : m ≠ 0) :
    ∃ α : (GaloisField 2 m)ˣ, orderOf α = 2 ^ m - 1 := by
  obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := (GaloisField 2 m)ˣ)
  refine ⟨α, ?_⟩
  rw [orderOf_eq_card_of_forall_mem_zpowers hα, Nat.card_units, GaloisField.card 2 m hm]

/-- **Shortened Systematic Binary BCH Code**: for $m \ge 2$, $t \ge 1$, and
$k \le 2^m - 1 - mt$, shortening a primitive binary BCH code of length $2^m - 1$ along an
information set produces a systematic $\mathbb{F}_2$-linear encoder
$c \colon \mathbb{F}_2^k \to \mathbb{F}_2^{k + r}$ with redundancy $r \le mt$ and minimum
Hamming distance at least $2t + 1$. -/
theorem exists_systematic_binary_code_of_bch (k t m : ℕ) (hm : 2 ≤ m) (ht : 1 ≤ t)
    (hk : k ≤ 2 ^ m - 1 - m * t) :
    ∃ r ≤ m * t, ∃ c : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (k + r) → ZMod 2),
      (∀ u (i : Fin k), c u (Fin.castAdd r i) = u i) ∧
      (∀ u₁ u₂, u₁ ≠ u₂ → 2 * t + 1 ≤ hammingDist (c u₁) (c u₂)) := by
  classical
  have hm_ne : m ≠ 0 := by omega
  obtain ⟨α, hα⟩ := exists_primitive_unit hm_ne
  let C := binaryBCHCode α t
  have hdim : 2 ^ m - 1 - m * t ≤ Module.finrank (ZMod 2) C :=
    le_finrank_binaryBCHCode hm_ne α t
  obtain ⟨I, hI_fin, hI⟩ := exists_isInformationSet C
  have hI_card : I.ncard = Module.finrank (ZMod 2) C := by
    have : Finite I := hI_fin
    exact hI.ncard_eq_finrank
  have hkI : k ≤ I.ncard := hk.trans (hdim.trans hI_card.symm.le)
  obtain ⟨I₀, hI₀_sub, hI₀_card⟩ := Set.exists_subset_card_eq hkI
  let r : ℕ := (2 ^ m - 1) - I.ncard
  have hI_le : I.ncard ≤ 2 ^ m - 1 := by
    have hsub := Set.ncard_le_ncard (Set.subset_univ I)
    simpa using hsub
  have hr_le : r ≤ m * t := by omega
  let e₀ : Fin k ≃ I₀ := by
    have : Fintype I₀ := Fintype.ofFinite I₀
    exact (Fintype.equivFinOfCardEq (Set.fintypeCard_eq_ncard I₀ |>.trans hI₀_card)).symm
  let e₁ : Fin r ≃ ↥(Iᶜ) := by
    have : Fintype ↥(Iᶜ) := Fintype.ofFinite ↥(Iᶜ)
    have hIc_card : Fintype.card ↥(Iᶜ) = r := by
      rw [Fintype.card_compl_set, Fintype.card_fin, Set.fintypeCard_eq_ncard]
    exact (Fintype.equivFinOfCardEq hIc_card).symm
  let S : Set (Fin (2 ^ m - 1)) := {x | x ∈ I ∧ x ∉ I₀}
  let eSc : Fin k ⊕ Fin r ≃ ↥(Sᶜ) :=
    { toFun := Sum.elim
        (fun i ↦ ⟨(e₀ i).val, fun hS ↦ hS.2 (e₀ i).property⟩)
        (fun j ↦ ⟨(e₁ j).val, fun hS ↦ (e₁ j).property hS.1⟩)
      invFun := fun x ↦
        if hx : x.val ∈ I₀ then Sum.inl (e₀.symm ⟨x.val, hx⟩)
        else Sum.inr (e₁.symm ⟨x.val, fun hIm ↦ x.property ⟨hIm, hx⟩⟩)
      left_inv := by
        rintro (i | j)
        · simp
        · have hj : (e₁ j).val ∉ I₀ := fun h ↦ (e₁ j).property (hI₀_sub h)
          simp [hj]
      right_inv := by
        rintro ⟨x, hx⟩
        by_cases hx₀ : x ∈ I₀
        · simp [hx₀]
        · simp [hx₀] }
  let eFinal : Fin (k + r) ≃ ↥(Sᶜ) := finSumFinEquiv.symm.trans eSc
  let extendToI : (Fin k → ZMod 2) →ₗ[ZMod 2] (I → ZMod 2) :=
    { toFun := fun u x ↦ if hx : x.val ∈ I₀ then u (e₀.symm ⟨x.val, hx⟩) else 0
      map_add' := fun u₁ u₂ ↦ by
        ext x
        by_cases hx : x.val ∈ I₀ <;> simp [hx]
      map_smul' := fun a u ↦ by
        ext x
        by_cases hx : x.val ∈ I₀ <;> simp [hx] }
  let enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (k + r) → ZMod 2) :=
    (LinearMap.funLeft (ZMod 2) (ZMod 2) (fun idx : Fin (k + r) ↦ (eFinal idx).val)).comp
      (C.subtype.comp (hI.equiv.symm.toLinearMap.comp extendToI))
  have henc_castAdd : ∀ (u : Fin k → ZMod 2) (i : Fin k),
      enc u (Fin.castAdd r i) = u i := by
    intro u i
    have heF : eFinal (Fin.castAdd r i) = ⟨(e₀ i).val, fun hS ↦ hS.2 (e₀ i).property⟩ := by
      simp [eFinal, eSc]
    have hiI : (e₀ i).val ∈ I := hI₀_sub (e₀ i).property
    have hval : (eFinal (Fin.castAdd r i)).val = (⟨(e₀ i).val, hiI⟩ : I).val :=
      congrArg Subtype.val heF
    simp only [enc, LinearMap.comp_apply, LinearMap.funLeft_apply, LinearEquiv.coe_toLinearMap,
      Submodule.subtype_apply, hval]
    rw [hI.equiv_symm_apply (extendToI u) ⟨(e₀ i).val, hiI⟩]
    simp [extendToI, (e₀ i).property]
  refine ⟨r, hr_le, enc, henc_castAdd, ?_⟩
  intro u₁ u₂ hu
  have hk_pos : 1 ≤ k := by
    by_contra! hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    exact hu (Subsingleton.elim u₁ u₂)
  have hnt : 2 * t + 1 ≤ 2 ^ m - 1 := by
    have hmt : 2 * t ≤ m * t := by
      simpa [mul_comm] using (mul_le_mul_iff_right₀ ht).mpr hm
    omega
  let w₁ := hI.equiv.symm (extendToI u₁)
  let w₂ := hI.equiv.symm (extendToI u₂)
  let d : Fin (2 ^ m - 1) → ZMod 2 := (w₁ : Fin (2 ^ m - 1) → ZMod 2) - w₂
  have hd_mem : d ∈ C := C.sub_mem w₁.property w₂.property
  have hd_ne : d ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    intro hd0
    have hdi : d (e₀ i).val = 0 := congrFun hd0 (e₀ i).val
    have h1 : (w₁ : Fin (2 ^ m - 1) → ZMod 2) (e₀ i).val = u₁ i := by
      simpa [enc, eFinal, eSc] using henc_castAdd u₁ i
    have h2 : (w₂ : Fin (2 ^ m - 1) → ZMod 2) (e₀ i).val = u₂ i := by
      simpa [enc, eFinal, eSc] using henc_castAdd u₂ i
    have hsub : u₁ i - u₂ i = 0 := by
      simpa [d, h1, h2] using hdi
    exact hi (sub_eq_zero.mp hsub)
  have hd_not_S : ∀ i : Fin (2 ^ m - 1), d i ≠ 0 → i ∈ Sᶜ := by
    intro i hdi ⟨hiI, hiI₀⟩
    have h1 : (w₁ : Fin (2 ^ m - 1) → ZMod 2) i = 0 := by
      change (hI.equiv.symm (extendToI u₁) : Fin (2 ^ m - 1) → ZMod 2) (⟨i, hiI⟩ : I).val = 0
      rw [hI.equiv_symm_apply]
      simp [extendToI, hiI₀]
    have h2 : (w₂ : Fin (2 ^ m - 1) → ZMod 2) i = 0 := by
      change (hI.equiv.symm (extendToI u₂) : Fin (2 ^ m - 1) → ZMod 2) (⟨i, hiI⟩ : I).val = 0
      rw [hI.equiv_symm_apply]
      simp [extendToI, hiI₀]
    exact hdi (by simp [d, h1, h2])
  have hnorm_eq : hammingNorm d = hammingDist (enc u₁) (enc u₂) := by
    refine Finset.card_bij
      (fun i hi ↦ eFinal.symm ⟨i, hd_not_S i (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
    · intro i hi
      have hdi : d i ≠ 0 := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hval : (eFinal (eFinal.symm ⟨i, hd_not_S i hdi⟩)).val = i :=
        congrArg Subtype.val (eFinal.apply_symm_apply ⟨i, hd_not_S i hdi⟩)
      have hsub : (w₁ : Fin (2 ^ m - 1) → ZMod 2) i -
          (w₂ : Fin (2 ^ m - 1) → ZMod 2) i ≠ 0 := hdi
      simpa [enc, hval, sub_ne_zero] using hsub
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : (eFinal (eFinal.symm ⟨i₁, hd_not_S i₁ (Finset.mem_filter.mp hi₁).2⟩)).val =
          (eFinal (eFinal.symm ⟨i₂, hd_not_S i₂ (Finset.mem_filter.mp hi₂).2⟩)).val :=
        congrArg (fun idx ↦ (eFinal idx).val) heq
      simpa using h1
    · intro idx hidx
      have henc_ne : enc u₁ idx ≠ enc u₂ idx := (Finset.mem_filter.mp hidx).2
      have hdi : d (eFinal idx).val ≠ 0 := by
        simpa [d, enc, sub_ne_zero] using henc_ne
      refine ⟨(eFinal idx).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdi⟩, ?_⟩
      exact eFinal.symm_apply_apply idx
  rw [← hnorm_eq]
  exact two_mul_add_one_le_hammingNorm_of_mem_binaryBCHCode hm_ne hα hnt hd_mem hd_ne

end SystematicShortening

/-! ### Logarithmic redundancy bound -/

section LogarithmicRedundancy

/-- **Logarithmic Redundancy Bound for Shortened Binary BCH Codes**: for $k \ge 2$ and $t \ge 1$
with $(t / k) \log_2 e < 1$, there exists a systematic $\mathbb{F}_2$-linear encoder
$c \colon \mathbb{F}_2^k \to \mathbb{F}_2^{k + r}$ of minimum distance at least $2t + 1$ whose
redundancy satisfies
$$r < \frac{t \log_2(2k)}{1 - (t / k) \log_2 e}.$$ -/
theorem exists_systematic_binary_code_redundancy_lt (k t : ℕ) (hk : 2 ≤ k) (ht : 1 ≤ t)
    (htk : (t : ℝ) / k * Real.logb 2 (Real.exp 1) < 1) :
    ∃ r : ℕ, ∃ c : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (k + r) → ZMod 2),
      (∀ u (i : Fin k), c u (Fin.castAdd r i) = u i) ∧
      (∀ u₁ u₂, u₁ ≠ u₂ → 2 * t + 1 ≤ hammingDist (c u₁) (c u₂)) ∧
      (r : ℝ) < t * Real.logb 2 (2 * k) / (1 - (t : ℝ) / k * Real.logb 2 (Real.exp 1)) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have ht_pos : (0 : ℝ) < t := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb_e_pos : 0 < Real.logb 2 (Real.exp 1) := by
    rw [Real.logb, Real.log_exp]
    exact div_pos one_pos hlog2_pos
  set η : ℝ := (t : ℝ) / k * Real.logb 2 (Real.exp 1)
  have hη_pos : 0 < η := mul_pos (div_pos ht_pos hk_pos) hlogb_e_pos
  have h1η_pos : 0 < 1 - η := sub_pos.mpr htk
  have h1η_lt_one : 1 - η < 1 := sub_lt_self 1 hη_pos
  have h2k_ge : (4 : ℝ) ≤ 2 * (k : ℝ) := by
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hlogb_2k_ge : 2 ≤ Real.logb 2 (2 * (k : ℝ)) := by
    calc (2 : ℝ)
        = (2 : ℕ) * Real.logb 2 2 := by
          rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
          norm_num
      _ = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := (Real.logb_pow 2 2 2).symm
      _ = Real.logb 2 4 := by norm_num
      _ ≤ Real.logb 2 (2 * (k : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2k_ge
  set B : ℝ := Real.logb 2 (2 * (k : ℝ)) / (1 - η)
  have hB_gt_two : 2 < B := by
    rw [lt_div_iff₀ h1η_pos]
    nlinarith
  set n : ℕ := Nat.ceil B
  have hn_gt_two : 2 < n := by
    by_contra! hn2
    have hBn : B ≤ n := Nat.le_ceil B
    have hn_real : (n : ℝ) ≤ 2 := by exact_mod_cast hn2
    linarith
  let m : ℕ := n - 1
  have hm_ge_two : 2 ≤ m := by omega
  have hm_lt_n : m < n := by omega
  have hm_lt_B : (m : ℝ) < B := Nat.lt_ceil.mp hm_lt_n
  have hB_le_m_add_one : B ≤ (m : ℝ) + 1 := by
    have hn_eq : (n : ℝ) = (m : ℝ) + 1 := by
      have h1 : n = m + 1 := by omega
      exact_mod_cast h1
    rw [← hn_eq]
    exact Nat.le_ceil B
  have h_mul : (m : ℝ) * (1 - η) ≥ Real.logb 2 (2 * (k : ℝ)) - (1 - η) := by
    have h1 : B - 1 ≤ m := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 h1η_pos.le
    have hB_mul : B * (1 - η) = Real.logb 2 (2 * (k : ℝ)) := div_mul_cancel₀ _ h1η_pos.ne'
    linarith
  have hlogb_2k_split : Real.logb 2 (2 * (k : ℝ)) = 1 + Real.logb 2 k := by
    rw [Real.logb_mul (by norm_num) hk_pos.ne', Real.logb_self_eq_one (by norm_num)]
  have hm_ge_log :
      Real.logb 2 k + ((m : ℝ) + 1) * (t : ℝ) / k * Real.logb 2 (Real.exp 1) ≤ m := by
    have h_expand : (m : ℝ) * (1 - η) = m - m * η := by ring
    have hmη_eq : (m : ℝ) * η = (m : ℝ) * (t : ℝ) / k * Real.logb 2 (Real.exp 1) := by
      dsimp [η]
      ring
    have hrhs : ((m : ℝ) + 1) * (t : ℝ) / k * Real.logb 2 (Real.exp 1) = (m : ℝ) * η + η := by
      rw [hmη_eq]
      dsimp [η]
      ring
    linarith
  set u : ℝ := ((m : ℝ) + 1) * (t : ℝ) / k
  have hexp_bound : ((k : ℝ) + (m : ℝ) * t + 1) ≤ (2 ^ m : ℕ) := by
    have ht_ge_one : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have h_lin : (k : ℝ) + (m : ℝ) * t + 1 ≤ k * (1 + u) := by
      have hku : (k : ℝ) * u = ((m : ℝ) + 1) * t := by
        dsimp [u]
        field_simp [hk_pos.ne']
      nlinarith
    have h_exp_le : k * (1 + u) ≤ k * Real.exp u := by
      refine mul_le_mul_of_nonneg_left ?_ hk_pos.le
      simpa [add_comm] using Real.add_one_le_exp u
    have h_two_pow :
        (k : ℝ) * Real.exp u = (2 : ℝ) ^ (Real.logb 2 k + u * Real.logb 2 (Real.exp 1)) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hk_pos,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 2
      rw [Real.logb, Real.log_exp]
      field_simp [hlog2_pos.ne']
    have h_rpow_le : (2 : ℝ) ^ (Real.logb 2 k + u * Real.logb 2 (Real.exp 1)) ≤ (2 ^ m : ℕ) := by
      push_cast
      rw [← Real.rpow_natCast 2 m]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hm_ge_log
    linarith
  have hk_nat : k ≤ 2 ^ m - 1 - m * t := by
    have hnat : k + m * t + 1 ≤ 2 ^ m := by exact_mod_cast hexp_bound
    omega
  obtain ⟨r, hr_le, c, hsys, hdist⟩ :=
    exists_systematic_binary_code_of_bch k t m hm_ge_two ht hk_nat
  refine ⟨r, c, hsys, hdist, ?_⟩
  have hr_real : (r : ℝ) ≤ (m : ℝ) * t := by exact_mod_cast hr_le
  have hmt_lt : (m : ℝ) * t < B * t := mul_lt_mul_of_pos_right hm_lt_B ht_pos
  have hBt_eq : B * t = t * Real.logb 2 (2 * k) / (1 - (t : ℝ) / k * Real.logb 2 (Real.exp 1)) := by
    dsimp [B, η]
    ring
  linarith

end LogarithmicRedundancy

/-! ### Concrete `[Nontrivial]` witnesses and zero-message sanity checks -/

section Witnesses

/-- Zero-message and minimum-weight sanity check for any systematic $\mathbb{F}_2$-linear encoder
with pairwise distance at least $d$: the zero message maps to the zero codeword of weight $0$, and
every nonzero message maps to a codeword of Hamming weight at least $d$. -/
theorem hammingNorm_systematic_code_ne_zero {k r d : ℕ}
    (c : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (k + r) → ZMod 2))
    (hdist : ∀ u₁ u₂, u₁ ≠ u₂ → d ≤ hammingDist (c u₁) (c u₂)) :
    c 0 = 0 ∧ hammingNorm (c 0) = 0 ∧ ∀ u ≠ 0, d ≤ hammingNorm (c u) := by
  refine ⟨map_zero c, ?_, ?_⟩
  · rw [map_zero, hammingNorm_zero]
  · intro u hu
    have h := hdist u 0 hu
    rwa [map_zero, hammingDist_zero_right] at h

/-- Concrete `[7, 4, 3]_2` primitive binary BCH code witness at $m = 3, t = 1$: there exists a
primitive element $\alpha \in \mathbb{F}_{2^3}^\times$ of order $7$ such that `binaryBCHCode α 1`
is nontrivial, has $\mathbb{F}_2$-dimension $4$, and has exact minimum Hamming distance $3$. -/
theorem exists_binaryBCHCode_three_one :
    ∃ α : (GaloisField 2 3)ˣ, orderOf α = 7 ∧ Nontrivial (binaryBCHCode α 1) ∧
      Module.finrank (ZMod 2) (binaryBCHCode α 1) = 4 ∧
      (binaryBCHCode α 1 : Set (Fin (2 ^ 3 - 1) → ZMod 2)).hammingMinDist = 3 := by
  obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := (GaloisField 2 3)ˣ)
  have hα_ord : orderOf α = 7 := by
    have h := orderOf_eq_card_of_forall_mem_zpowers hα_gen
    rw [Nat.card_units, GaloisField.card 2 3 (by norm_num)] at h
    exact h
  have hunit_pow : ∀ y : (GaloisField 2 3)ˣ, ∃ j : Fin 7, α ^ j.val = y := by
    intro y
    have hy_mem : y ∈ Submonoid.powers α := mem_powers_iff_mem_zpowers.mpr (hα_gen y)
    obtain ⟨n, hn⟩ := hy_mem
    have hmod : α ^ (n % orderOf α) = y := by
      rw [pow_mod_orderOf]
      exact hn
    have hlt : n % orderOf α < 7 := by
      rw [hα_ord]
      exact Nat.mod_lt n (by norm_num)
    exact ⟨⟨n % orderOf α, hlt⟩, hmod⟩
  have hsurj : Function.Surjective (binaryBCHSyndromeMap 3 1 α) := by
    intro y
    by_cases hy0 : y 0 = 0
    · refine ⟨0, ?_⟩
      ext s
      fin_cases s
      simp [hy0]
    · obtain ⟨j, hj⟩ := hunit_pow (Units.mk0 (y 0) hy0)
      let j' : Fin (2 ^ 3 - 1) := ⟨j.val, j.isLt⟩
      refine ⟨Pi.single j' 1, ?_⟩
      ext s
      fin_cases s
      simp only [binaryBCHSyndromeMap_apply, mul_zero, zero_add, one_mul]
      rw [Finset.sum_eq_single j']
      · simp only [Pi.single_eq_same, map_one, one_mul, j']
        exact congrArg Units.val hj
      · intro i _ hij
        simp [Pi.single_eq_of_ne hij]
      · intro hj_univ
        exact absurd (Finset.mem_univ j') hj_univ
  have hdim : Module.finrank (ZMod 2) (binaryBCHCode α 1) = 4 := by
    have h_rn := LinearMap.finrank_range_add_finrank_ker (binaryBCHSyndromeMap 3 1 α)
    rw [← binaryBCHCode_def, LinearMap.range_eq_top.mpr hsurj, finrank_top] at h_rn
    have h_dom : Module.finrank (ZMod 2) (Fin (2 ^ 3 - 1) → ZMod 2) = 7 := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      norm_num
    have h_cod : Module.finrank (ZMod 2) (Fin 1 → GaloisField 2 3) = 3 := by
      rw [Module.finrank_pi_fintype, GaloisField.finrank 2 (by norm_num : 3 ≠ 0)]
      simp
    omega
  have hnontriv : Nontrivial (binaryBCHCode α 1) :=
    Module.nontrivial_of_finrank_pos (R := ZMod 2) (by omega)
  have hne_bot : binaryBCHCode α 1 ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  have hdist_ge : 3 ≤ (binaryBCHCode α 1 : Set (Fin (2 ^ 3 - 1) → ZMod 2)).hammingMinDist :=
    le_hammingMinDist_binaryBCHCode (by norm_num) hα_ord (by norm_num) hne_bot
  have h1α_ne : (1 : GaloisField 2 3) + α ≠ 0 := by
    intro hsum
    have hα_eq_one : (α : GaloisField 2 3) = 1 := by
      have h2 : (1 : GaloisField 2 3) + 1 = 0 := CharTwo.add_self_eq_zero 1
      calc (α : GaloisField 2 3)
          = 0 + α := (zero_add _).symm
        _ = (1 + 1) + α := by rw [h2]
        _ = 1 + (1 + α) := add_assoc 1 1 (α : GaloisField 2 3)
        _ = 1 + 0 := by rw [hsum]
        _ = 1 := add_zero 1
    have hα1 : α = 1 := Units.ext hα_eq_one
    rw [hα1, orderOf_one] at hα_ord
    omega
  obtain ⟨k, hk⟩ := hunit_pow (Units.mk0 ((1 : GaloisField 2 3) + α) h1α_ne)
  have hk0 : k.val ≠ 0 := by
    intro hk_eq
    have h1 : (1 : GaloisField 2 3) = 1 + α := by
      simpa [hk_eq] using congrArg Units.val hk
    have hα0 : (α : GaloisField 2 3) = 0 := by
      calc (α : GaloisField 2 3) = (1 + α) - 1 := (add_sub_cancel_left 1 _).symm
        _ = 1 - 1 := by rw [← h1]
        _ = 0 := sub_self 1
    exact α.ne_zero hα0
  have hk1 : k.val ≠ 1 := by
    intro hk_eq
    have h1 : (α : GaloisField 2 3) = 1 + α := by
      simpa [hk_eq] using congrArg Units.val hk
    have h10 : (1 : GaloisField 2 3) = 0 := by
      calc (1 : GaloisField 2 3) = (1 + α) - α := (add_sub_cancel_right 1 _).symm
        _ = α - α := by rw [← h1]
        _ = 0 := sub_self _
    exact one_ne_zero h10
  let i0 : Fin (2 ^ 3 - 1) := ⟨0, by norm_num⟩
  let i1 : Fin (2 ^ 3 - 1) := ⟨1, by norm_num⟩
  let ik : Fin (2 ^ 3 - 1) := ⟨k.val, k.isLt⟩
  have h01 : i0 ≠ i1 := by decide
  have h0k : i0 ≠ ik := fun h ↦ hk0 (congrArg Fin.val h).symm
  have h1k : i1 ≠ ik := fun h ↦ hk1 (congrArg Fin.val h).symm
  let w : Fin (2 ^ 3 - 1) → ZMod 2 := fun i ↦ if i = i0 ∨ i = i1 ∨ i = ik then 1 else 0
  have hw_mem : w ∈ binaryBCHCode α 1 := by
    rw [mem_binaryBCHCode_iff]
    intro s
    fin_cases s
    have hsplit : ∑ i : Fin (2 ^ 3 - 1),
        ZMod.castHom (by norm_num) (GaloisField 2 3) (w i) *
          (α : GaloisField 2 3) ^ ((2 * 0 + 1) * i.val) =
        ∑ i ∈ ({i0, i1, ik} : Finset (Fin (2 ^ 3 - 1))),
          ZMod.castHom (by norm_num) (GaloisField 2 3) (w i) *
            (α : GaloisField 2 3) ^ i.val := by
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp
      · intro i _ hi
        have hwi : w i = 0 := by
          simp only [w, Finset.mem_insert, Finset.mem_singleton, not_or] at hi ⊢
          simp [hi.1, hi.2.1, hi.2.2]
        rw [hwi, map_zero, zero_mul]
    rw [hsplit, Finset.sum_insert (by simp [h01, h0k]), Finset.sum_insert (by simp [h1k]),
      Finset.sum_singleton]
    have hwi0 : w i0 = 1 := by simp [w]
    have hwi1 : w i1 = 1 := by simp [w]
    have hwik : w ik = 1 := by simp [w]
    rw [hwi0, hwi1, hwik, map_one, one_mul, one_mul, one_mul]
    have hi0_pow : (α : GaloisField 2 3) ^ i0.val = 1 := by simp [i0]
    have hi1_pow : (α : GaloisField 2 3) ^ i1.val = α := by simp [i1]
    have hik_pow : (α : GaloisField 2 3) ^ ik.val = 1 + α := congrArg Units.val hk
    rw [hi0_pow, hi1_pow, hik_pow, ← add_assoc]
    exact CharTwo.add_self_eq_zero ((1 : GaloisField 2 3) + α)
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hwi0 : w i0 = 0 := congrFun hw0 i0
    have hwi0' : w i0 = 1 := by simp [w]
    rw [hwi0'] at hwi0
    exact one_ne_zero hwi0
  have hw_norm : hammingNorm w ≤ 3 := by
    have hsub : Finset.univ.filter (fun i : Fin (2 ^ 3 - 1) ↦ w i ≠ 0) ⊆ {i0, i1, ik} := by
      intro i hi
      rw [Finset.mem_filter] at hi
      by_contra hmem
      have hwi : w i = 0 := by
        simp only [w, Finset.mem_insert, Finset.mem_singleton, not_or] at hmem ⊢
        simp [hmem.1, hmem.2.1, hmem.2.2]
      exact hi.2 hwi
    calc hammingNorm w
        = (Finset.univ.filter (fun i : Fin (2 ^ 3 - 1) ↦ w i ≠ 0)).card := rfl
      _ ≤ ({i0, i1, ik} : Finset (Fin (2 ^ 3 - 1))).card := Finset.card_le_card hsub
      _ ≤ 3 := by
          refine (Finset.card_insert_le _ _).trans ?_
          refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
          simp
  have hdist_le : (binaryBCHCode α 1 : Set (Fin (2 ^ 3 - 1) → ZMod 2)).hammingMinDist ≤ 3 :=
    (Set.hammingMinDist_le_hammingNorm (binaryBCHCode α 1).zero_mem hw_mem hw_ne).trans hw_norm
  exact ⟨α, hα_ord, hnontriv, hdim, le_antisymm hdist_le hdist_ge⟩

/-- Concrete nontrivial witness instantiating `exists_systematic_binary_code_redundancy_lt` at
$k = 2, t = 1$, together with its zero-message and all-ones message sanity checks. -/
theorem exists_systematic_binary_code_two_one :
    ∃ r : ℕ, ∃ c : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin (2 + r) → ZMod 2),
      (∀ u (i : Fin 2), c u (Fin.castAdd r i) = u i) ∧
      (∀ u₁ u₂, u₁ ≠ u₂ → 3 ≤ hammingDist (c u₁) (c u₂)) ∧
      (r : ℝ) < Real.logb 2 4 / (1 - (1 : ℝ) / 2 * Real.logb 2 (Real.exp 1)) ∧
      c 0 = 0 ∧ 3 ≤ hammingNorm (c (fun _ ↦ 1)) := by
  have htk : ((1 : ℕ) : ℝ) / (2 : ℕ) * Real.logb 2 (Real.exp 1) < 1 := by
    have hexp4 : Real.exp 1 < (2 : ℝ) ^ (2 : ℕ) :=
      lt_trans Real.exp_one_lt_three (by norm_num)
    have hlogb : Real.logb 2 (Real.exp 1) < 2 := by
      have h1 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (Real.exp_pos 1) hexp4
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h1
      exact h1
    norm_num
    linarith
  obtain ⟨r, c, hsys, hdist, hr⟩ :=
    exists_systematic_binary_code_redundancy_lt 2 1 (by norm_num) (by norm_num) htk
  have hsan := hammingNorm_systematic_code_ne_zero c hdist
  have h10 : (fun _ : Fin 2 ↦ (1 : ZMod 2)) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    exact one_ne_zero h0
  refine ⟨r, c, hsys, ?_, ?_, hsan.1, hsan.2.2 _ h10⟩
  · simpa using hdist
  · convert hr using 3 <;> norm_num

end Witnesses

end TauCeti
