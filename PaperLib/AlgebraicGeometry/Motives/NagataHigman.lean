module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient

import Mathlib.Tactic.NoncommRing
import TauCeti.RingTheory.TwoSidedIdeal.Operations
import TauCeti.RingTheory.TwoSidedIdeal.Span

/-!
# Characteristic-Zero Nagata–Higman Ideal Nilpotence and Newton–Hensel Idempotent Lifting

This module proves the characteristic-zero Dubnov–Ivanov–Nagata–Higman theorem for two-sided ideals
of associative $\mathbb{Q}$-algebras together with cubic Newton–Hensel idempotent lifting modulo nil
two-sided ideals:

- **Word-product nilpotence and Nagata–Higman**: bounded word-product vanishing
  `TwoSidedIdeal.IsNilpotentOfBound` ($J^N = 0$) on arbitrary (possibly noncommutative) rings, tuple
  equivalence, monotonicity, ring-isomorphism and quotient transport, and
  `TwoSidedIdeal.isNilpotentOfBound_nagata_higman` ($x^n = 0$ on $J$ for $n \ge 1$ implies
  $J^{2^n - 1} = 0$ over $\mathbb{Q}$), with `[Nontrivial]` noncommutative upper-triangular
  $3 \times 3$ matrix witnesses (`strictUpperIdeal3Rat`) and negative witness `⊤ : TwoSidedIdeal ℚ`.
- **Cubic Newton–Hensel idempotent lifting**: `TwoSidedIdeal.exists_idempotent_lift_of_isNilpotent`
  lifts any idempotent modulo a nil two-sided ideal $J$ via $a_{k + 1} = 3 a_k^2 - 2 a_k^3$.

## Main declarations

- `TwoSidedIdeal.IsNilpotentOfBound`, `TwoSidedIdeal.isNilpotentOfBound_iff_ofFn`,
  `TwoSidedIdeal.IsNilpotentOfBound.mono`, `TwoSidedIdeal.isNilpotentOfBound_quotient_iff`
- `TwoSidedIdeal.list_prod_eq_zero_of_pow_eq_zero`,
  `TwoSidedIdeal.ofFn_prod_eq_zero_of_pow_eq_zero`,
  `TwoSidedIdeal.isNilpotentOfBound_nagata_higman`,
  `TwoSidedIdeal.isNilpotent_of_pow_eq_zero_on_ideal`
- `TwoSidedIdeal.UpperTriangular3Rat`, `TwoSidedIdeal.strictUpperIdeal3Rat`,
  `TwoSidedIdeal.isNilpotentOfBound_strictUpperIdeal3Rat_seven`,
  `TwoSidedIdeal.not_isNilpotentOfBound_strictUpperIdeal3Rat_two`,
  `TwoSidedIdeal.not_isNilpotentOfBound_top_rat`
- `TwoSidedIdeal.exists_idempotent_lift_of_isNilpotent`

## References

* Leandro Cioletti, José Antônio Freitas, Dimas José Gonçalves, *Multihomogeneous Normed
  Algebras and Polynomial Identities*, arXiv:1304.2451 (2013) (source licensed under CC BY 3.0).
-/

public section

namespace TwoSidedIdeal

section NilpotentOfBound

variable {R S : Type*} [Ring R] [Ring S]

/-- A two-sided ideal $J$ of a ring $R$ is word-nilpotent of bound $N$ ($J^N = 0$) if the product
of every list of $N$ elements of $J$ vanishes. -/
@[expose] def IsNilpotentOfBound (J : TwoSidedIdeal R) (N : ℕ) : Prop :=
  ∀ l : List R, (∀ x ∈ l, x ∈ J) → l.length = N → l.prod = 0

/-- Explicit propositional unfolding of `TwoSidedIdeal.IsNilpotentOfBound`. -/
lemma isNilpotentOfBound_def (J : TwoSidedIdeal R) (N : ℕ) :
    J.IsNilpotentOfBound N = (∀ l : List R, (∀ x ∈ l, x ∈ J) → l.length = N → l.prod = 0) := rfl

/-- Word-product characterization of `TwoSidedIdeal.IsNilpotentOfBound`. -/
@[grind =] lemma isNilpotentOfBound_iff {J : TwoSidedIdeal R} {N : ℕ} :
    J.IsNilpotentOfBound N ↔ ∀ l : List R, (∀ x ∈ l, x ∈ J) → l.length = N → l.prod = 0 := Iff.rfl

/-- Tuple (`List.ofFn`) characterization of `TwoSidedIdeal.IsNilpotentOfBound`. -/
theorem isNilpotentOfBound_iff_ofFn {J : TwoSidedIdeal R} {N : ℕ} :
    J.IsNilpotentOfBound N ↔ ∀ f : Fin N → R, (∀ i, f i ∈ J) → (List.ofFn f).prod = 0 := by
  refine ⟨fun h f hf ↦ h (List.ofFn f) (fun x hx ↦ ?_) (List.length_ofFn (f := f)),
    fun h l hl hlen ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact hf i
  · subst hlen; simpa only [List.ofFn_getElem] using
      h (fun i : Fin l.length ↦ l[i.val]) (fun i ↦ hl _ (List.getElem_mem i.isLt))

/-- Monotonicity of `TwoSidedIdeal.IsNilpotentOfBound` in the exponent bound. -/
theorem IsNilpotentOfBound.mono {J : TwoSidedIdeal R} {M N : ℕ}
    (hM : J.IsNilpotentOfBound M) (hle : M ≤ N) : J.IsNilpotentOfBound N := fun l hl hlen ↦ by
  rw [← List.take_append_drop M l, List.prod_append,
    hM (l.take M) (fun x hx ↦ hl x (List.mem_of_mem_take hx)) (by simp [hlen, hle]), zero_mul]

/-- Every element of a word-nilpotent two-sided ideal has vanishing $N$-th power. -/
theorem IsNilpotentOfBound.pow_eq_zero {J : TwoSidedIdeal R} {N : ℕ}
    (hJ : J.IsNilpotentOfBound N) {x : R} (hx : x ∈ J) : x ^ N = 0 := by
  simpa using hJ (List.replicate N x)
    (fun y hy ↦ (List.eq_of_mem_replicate hy).symm ▸ hx) List.length_replicate

/-- Every element of a word-nilpotent two-sided ideal satisfies `IsNilpotent`. -/
theorem IsNilpotentOfBound.isNilpotent {J : TwoSidedIdeal R} {N : ℕ}
    (hJ : J.IsNilpotentOfBound N) {x : R} (hx : x ∈ J) : IsNilpotent x := ⟨N, hJ.pow_eq_zero hx⟩

/-- Transport of `IsNilpotentOfBound` across a ring equivalence. -/
theorem isNilpotentOfBound_comap_ringEquiv_iff (e : R ≃+* S) (J : TwoSidedIdeal S) (N : ℕ) :
    (J.comap e.toRingHom).IsNilpotentOfBound N ↔ J.IsNilpotentOfBound N := by
  refine ⟨fun h l hl hlen ↦ ?_, fun h l hl hlen ↦ ?_⟩
  · have himg := congrArg e <| h (l.map e.symm) (fun x hx ↦ by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      simpa [TwoSidedIdeal.mem_comap] using hl y hy) (by simp [hlen])
    rw [map_list_prod, map_zero, List.map_map] at himg; simpa [Function.comp_def] using himg
  · apply e.injective; rw [map_list_prod, map_zero]
    exact h (l.map e) (fun y hy ↦ by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact (TwoSidedIdeal.mem_comap e.toRingHom).mp (hl x hx)) (by simp [hlen])

/-- Quotient transport for `IsNilpotentOfBound`: the image ideal of $J$ in $R \mathbin{/\!/} I$ is
word-nilpotent of bound $N$ if and only if every product of $N$ elements of $J$ lies in $I$. -/
theorem isNilpotentOfBound_quotient_iff (I J : TwoSidedIdeal R) (N : ℕ) :
    (TwoSidedIdeal.map (Quotient.mkRingHom I) J).IsNilpotentOfBound N ↔
      ∀ l : List R, (∀ x ∈ l, x ∈ J) → l.length = N → l.prod ∈ I := by
  let π : R →+* R ⧸ I := Quotient.mkRingHom I
  have hπ : Function.Surjective π := Quotient.coe_mkRingHom I ▸ Quotient.mk_surjective I
  refine ⟨fun h l hl hlen ↦ ?_, fun h lbar hlbar hlen ↦ ?_⟩
  · rw [← Quotient.eq_zero_iff_mem, ← Quotient.coe_mkRingHom, map_list_prod]
    exact h (l.map π) (fun y hy ↦ by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact (TwoSidedIdeal.mem_map_iff_of_surjective hπ).mpr ⟨x, hl x hx, rfl⟩) (by simp [hlen])
  · choose liftFn hlift_mem hlift_eq using fun y : {y // y ∈ lbar} ↦
      (TwoSidedIdeal.mem_map_iff_of_surjective hπ).mp (hlbar y.val y.property)
    let l : List R := lbar.attach.map liftFn
    have hl_map : l.map π = lbar := by
      rw [List.map_map]; conv_rhs => rw [← List.attach_map_subtype_val lbar]
      exact List.map_congr_left fun y _ ↦ hlift_eq y
    rw [← hl_map, ← map_list_prod, Quotient.coe_mkRingHom, Quotient.eq_zero_iff_mem]
    refine h l (fun x hx ↦ ?_) (by simp [l, hlen])
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; exact hlift_mem y

end NilpotentOfBound

section NagataHigman

private lemma span_le_of_mul_zero {R : Type*} [Ring R] {S : Set R} (P : R → Prop)
    (h0 : P 0) (hadd : ∀ {x y}, P x → P y → P (x + y)) (hneg : ∀ {x}, P x → P (-x))
    (hgen : ∀ a, ∀ x ∈ S, ∀ b, P (a * x * b)) {u : R} (hu : u ∈ TwoSidedIdeal.span S) : P u :=
  let H : AddSubgroup R :=
    { carrier := {t : R | P t}, zero_mem' := h0, add_mem' := hadd, neg_mem' := hneg }
  (TauCeti.TwoSidedIdeal.coe_span_subset_addSubgroup_iff.mpr hgen :
    (TwoSidedIdeal.span S : Set R) ⊆ H) hu

private def linearPowCoeff {R : Type*} [Ring R] (x w : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, 0 => linearPowCoeff x w m 0 * x
  | m + 1, k + 1 => linearPowCoeff x w m (k + 1) * x + linearPowCoeff x w m k * w

private lemma linearPowCoeff_eq_zero_of_lt {R : Type*} [Ring R] (x w : R) :
    ∀ {m k : ℕ}, m < k → linearPowCoeff x w m k = 0
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | m + 1, k + 1, h => by
    rw [linearPowCoeff,
      linearPowCoeff_eq_zero_of_lt x w (Nat.lt_succ_of_lt (Nat.lt_of_succ_lt_succ h)),
      linearPowCoeff_eq_zero_of_lt x w (Nat.lt_of_succ_lt_succ h), zero_mul, zero_mul, add_zero]

private lemma linearPowCoeff_zero_right {R : Type*} [Ring R] (x w : R) :
    ∀ m : ℕ, linearPowCoeff x w m 0 = x ^ m
  | 0 => by simp [linearPowCoeff]
  | m + 1 => by rw [linearPowCoeff, linearPowCoeff_zero_right x w m, pow_succ]

private lemma linearPowCoeff_one_succ {R : Type*} [Ring R] (x w : R) :
    ∀ m : ℕ, linearPowCoeff x w (m + 1) 1 = ∑ i ∈ Finset.range (m + 1), x ^ i * w * x ^ (m - i)
  | 0 => by simp [linearPowCoeff]
  | m + 1 => by
    rw [linearPowCoeff, linearPowCoeff_one_succ x w m, linearPowCoeff_zero_right,
      Finset.sum_mul, Finset.sum_range_succ _ (m + 1)]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi ↦ ?_) (by simp)
    have hle : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_assoc, ← pow_succ, show m - i + 1 = m + 1 - i by omega]

section RatAlgebra

variable {R : Type*} [Ring R] [Algebra ℚ R]

private lemma eq_zero_of_forall_rat_sum_pow_smul_eq_zero :
    ∀ (d : ℕ) (c : ℕ → R),
      (∀ t : ℚ, ∑ k ∈ Finset.range (d + 1), (t ^ k) • c k = 0) → ∀ k ≤ d, c k = 0
  | 0, c, h, k, hk => by rw [Nat.le_zero.mp hk]; simpa using h 0
  | d + 1, c, h, k, hk => by
    have hlow : ∀ j ≤ d, ((2 : ℚ) ^ j - (2 : ℚ) ^ (d + 1)) • c j = 0 :=
      eq_zero_of_forall_rat_sum_pow_smul_eq_zero d
        (fun j ↦ ((2 : ℚ) ^ j - (2 : ℚ) ^ (d + 1)) • c j) fun t ↦ by
        have ht := congrArg ((2 : ℚ) ^ (d + 1) • ·) (h t)
        simp only [smul_zero, Finset.smul_sum, smul_smul] at ht
        have hdiff : (∑ j ∈ Finset.range (d + 2), ((2 * t) ^ j) • c j) -
            ∑ j ∈ Finset.range (d + 2), ((2 : ℚ) ^ (d + 1) * t ^ j) • c j = 0 := by
          rw [h (2 * t), ht, sub_zero]
        rw [← Finset.sum_sub_distrib, Finset.sum_range_succ, mul_pow, sub_self, add_zero] at hdiff
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hdiff
        rw [mul_pow, ← sub_smul, smul_smul]; exact congrArg (· • c j) (by ring)
    have hc_lt : ∀ j ≤ d, c j = 0 := fun j hj ↦
      (smul_eq_zero.mp (hlow j hj)).resolve_left <| sub_ne_zero.mpr <| ne_of_lt <|
        pow_lt_pow_right₀ (by norm_num : (1 : ℚ) < 2) (Nat.lt_succ_of_le hj)
    rcases Nat.of_le_succ hk with hkd | rfl
    · exact hc_lt k hkd
    · have h1 := h 1
      rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun j hj ↦ by
        rw [hc_lt j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), smul_zero]),
        zero_add, one_pow, one_smul] at h1
      exact h1

private lemma add_smul_pow_eq_sum_linearPowCoeff (x w : R) (t : ℚ) :
    ∀ m : ℕ, (x + t • w) ^ m = ∑ k ∈ Finset.range (m + 1), (t ^ k) • linearPowCoeff x w m k
  | 0 => by simp [linearPowCoeff]
  | m + 1 => by
    rw [pow_succ, add_smul_pow_eq_sum_linearPowCoeff x w t m, mul_add, Finset.sum_mul,
      Finset.sum_mul, Finset.sum_range_succ' _ (m + 1)]
    simp only [linearPowCoeff, smul_add, Finset.sum_add_distrib, pow_zero, one_smul]
    have h1 : (∑ k ∈ Finset.range (m + 1), (t ^ k) • linearPowCoeff x w m k * x) =
        linearPowCoeff x w m 0 * x +
          ∑ k ∈ Finset.range (m + 1), (t ^ (k + 1)) • (linearPowCoeff x w m (k + 1) * x) := by
      rw [Finset.sum_range_succ' _ m, pow_zero, one_smul, Finset.sum_range_succ _ m,
        linearPowCoeff_eq_zero_of_lt x w (Nat.lt_succ_self m), zero_mul, smul_zero, add_zero,
        add_comm]
      exact congrArg (linearPowCoeff x w m 0 * x + ·)
        (Finset.sum_congr rfl fun k _ ↦ smul_mul_assoc _ _ _)
    have h2 : (∑ k ∈ Finset.range (m + 1), (t ^ k) • linearPowCoeff x w m k * (t • w)) =
        ∑ k ∈ Finset.range (m + 1), (t ^ (k + 1)) • (linearPowCoeff x w m k * w) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [mul_smul_comm, smul_mul_assoc, smul_smul, mul_comm t, ← pow_succ]
    rw [h1, h2]; abel

private lemma sum_pow_mul_pow_eq_zero {J : TwoSidedIdeal R} {m : ℕ}
    (hnil : ∀ x ∈ J, x ^ (m + 1) = 0) {x w : R} (hx : x ∈ J) (hw : w ∈ J) :
    ∑ i ∈ Finset.range (m + 1), x ^ i * w * x ^ (m - i) = 0 := by
  rw [← linearPowCoeff_one_succ]
  refine eq_zero_of_forall_rat_sum_pow_smul_eq_zero (m + 1) (linearPowCoeff x w (m + 1))
    (fun t ↦ ?_) 1 (Nat.le_add_left 1 m)
  rw [← add_smul_pow_eq_sum_linearPowCoeff]
  refine hnil _ (J.add_mem hx ?_); rw [Algebra.smul_def]; exact J.mul_mem_left _ _ hw

private lemma pow_mul_pow_eq_zero {J : TwoSidedIdeal R} {m : ℕ}
    (hnil : ∀ x ∈ J, x ^ (m + 1) = 0) {x y z : R} (hx : x ∈ J) (hy : y ∈ J) (hz : z ∈ J) :
    x ^ m * y * z ^ m = 0 := by
  have hf1' : x ^ m * y * z ^ m = - ∑ i ∈ Finset.range m, x ^ i * y * (z ^ m * x ^ (m - i)) := by
    have h0 := sum_pow_mul_pow_eq_zero hnil hx (J.mul_mem_right y (z ^ m) hy)
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, ← mul_assoc, add_comm] at h0
    rw [eq_neg_of_add_eq_zero_left h0, neg_inj]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [mul_assoc]
  have hdouble : x ^ m * y * z ^ m = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
      x ^ i * y * z ^ j * x ^ (m - i) * z ^ (m - j) := by
    rw [hf1', ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hilt : i < m := Finset.mem_range.mp hi
    have hxmi : x ^ (m - i) ∈ J := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m - i ≠ 0)
      rw [hk, pow_succ]; exact J.mul_mem_left _ _ hx
    have hz0 := sum_pow_mul_pow_eq_zero hnil hz hxmi
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm] at hz0
    rw [eq_neg_of_add_eq_zero_left hz0, mul_neg, neg_neg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [mul_assoc]
  have hsum_j : ∑ j ∈ Finset.range m,
      (∑ i ∈ Finset.range (m + 1), x ^ i * (y * z ^ j) * x ^ (m - i)) * z ^ (m - j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [sum_pow_mul_pow_eq_zero hnil hx (J.mul_mem_right _ _ hy), zero_mul]
  have hsplit : (∑ j ∈ Finset.range m,
      (∑ i ∈ Finset.range (m + 1), x ^ i * (y * z ^ j) * x ^ (m - i)) * z ^ (m - j)) =
      (∑ j ∈ Finset.range m, x ^ m * y * z ^ m) + ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range m,
        x ^ i * y * z ^ j * x ^ (m - i) * z ^ (m - j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ m := Nat.le_of_lt (Finset.mem_range.mp hj)
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_mul, add_comm]
    refine congrArg₂ (· + ·) (by simp only [mul_assoc, ← pow_add, Nat.add_sub_of_le hjle]) ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by simp only [mul_assoc]
  rw [hsplit, Finset.sum_comm, ← hdouble, Finset.sum_const, Finset.card_range,
    ← succ_nsmul, ← Nat.cast_smul_eq_nsmul ℚ] at hsum_j
  exact (smul_eq_zero.mp hsum_j).resolve_left (by exact_mod_cast Nat.succ_ne_zero m)

private lemma span_pow_mul_mid_mul_span_pow_eq_zero {J : TwoSidedIdeal R} {m : ℕ}
    (hnil : ∀ x ∈ J, x ^ (m + 1) = 0) {u w v : R}
    (hu : u ∈ TwoSidedIdeal.span {t : R | ∃ z ∈ J, t = z ^ m}) (hw : w ∈ J)
    (hv : v ∈ TwoSidedIdeal.span {t : R | ∃ z ∈ J, t = z ^ m}) : u * w * v = 0 := by
  refine span_le_of_mul_zero (fun t ↦ t * w * v = 0) (by simp)
    (fun h1 h2 ↦ by rw [add_mul, add_mul, h1, h2, add_zero])
    (fun h1 ↦ by rw [neg_mul, neg_mul, h1, neg_zero]) (fun a x hx b ↦ ?_) hu
  rcases hx with ⟨x₀, hx₀, rfl⟩
  simpa only [mul_assoc] using
    span_le_of_mul_zero (fun t ↦ a * (x₀ ^ m * (b * w) * t) = 0) (by simp)
      (fun h1 h2 ↦ by rw [mul_add, mul_add, h1, h2, add_zero])
      (fun h1 ↦ by rw [mul_neg, mul_neg, h1, neg_zero]) (fun c z hz d ↦ by
        rcases hz with ⟨z₀, hz₀, rfl⟩
        have hzero := pow_mul_pow_eq_zero hnil hx₀
          (J.mul_mem_right (b * w) c (J.mul_mem_left b w hw)) hz₀
        calc
          a * (x₀ ^ m * (b * w) * (c * z₀ ^ m * d))
              = a * ((x₀ ^ m * (b * w * c) * z₀ ^ m) * d) := by simp only [mul_assoc]
          _ = 0 := by rw [hzero, zero_mul, mul_zero]) hv

end RatAlgebra

/-- **Characteristic-Zero Dubnov–Ivanov–Nagata–Higman Theorem** (list form): if $R$ is an
associative $\mathbb{Q}$-algebra and $J$ is a two-sided ideal of $R$ in which $x^n = 0$ for every
$x \in J$ ($n \ge 1$), then every product of $2^n - 1$ elements of $J$ vanishes. -/
theorem list_prod_eq_zero_of_pow_eq_zero :
    ∀ {n : ℕ} (_ : 1 ≤ n) {R : Type*} [Ring R] [Algebra ℚ R] {J : TwoSidedIdeal R}
      (_ : ∀ x ∈ J, x ^ n = 0) {l : List R},
      (∀ x ∈ l, x ∈ J) → l.length = 2 ^ n - 1 → l.prod = 0
  | 0, hn, _, _, _, _, _, _, _, _ => absurd hn (Nat.not_succ_le_zero 0)
  | 1, _, _, _, _, _, hnil, l, hl, hlen => by
    cases l with
    | nil => simp at hlen
    | cons x xs =>
      cases xs with
      | nil => simpa using hnil x (hl x List.mem_cons_self)
      | cons _ _ => simp at hlen
  | m + 2, _, R, _, _, J, hnil, l, hl, hlen => by
    let m' := m + 1
    let I : TwoSidedIdeal R := TwoSidedIdeal.span {t : R | ∃ z ∈ J, t = z ^ m'}
    let Jbar : TwoSidedIdeal (R ⧸ I) := TwoSidedIdeal.map (Quotient.mkRingHom I) J
    have hπ : Function.Surjective (Quotient.mkRingHom I) :=
      Quotient.coe_mkRingHom I ▸ Quotient.mk_surjective I
    have hJbar_nil : ∀ y ∈ Jbar, y ^ m' = 0 := fun y hy ↦ by
      obtain ⟨z, hz, rfl⟩ := (TwoSidedIdeal.mem_map_iff_of_surjective hπ).mp hy
      rw [← map_pow, Quotient.coe_mkRingHom, Quotient.eq_zero_iff_mem]
      exact TwoSidedIdeal.subset_span ⟨z, hz, rfl⟩
    let N := 2 ^ m' - 1
    have hIH : ∀ l' : List R, (∀ x ∈ l', x ∈ J) → l'.length = N → l'.prod ∈ I :=
      (isNilpotentOfBound_quotient_iff I J N).mp fun l' hl' hlen' ↦
        list_prod_eq_zero_of_pow_eq_zero (Nat.succ_pos m) hJbar_nil hl' hlen'
    have hpow : 1 ≤ 2 ^ m' := Nat.one_le_pow m' 2 (by decide)
    have hlen_eq : l.length = N + (1 + N) := by
      rw [hlen, show m + 2 = m' + 1 from rfl, pow_succ]
      change 2 ^ m' * 2 - 1 = (2 ^ m' - 1) + (1 + (2 ^ m' - 1)); omega
    have hdrop_len : (l.drop N).length = 1 + N := by rw [List.length_drop, hlen_eq]; omega
    have htake_len : (l.take N).length = N := List.length_take_of_le (by rw [hlen_eq]; omega)
    rw [← List.take_append_drop N l]
    have hdrop_mem : ∀ x ∈ l.drop N, x ∈ J := fun x hx ↦ hl x (List.mem_of_mem_drop hx)
    cases hdrop : l.drop N with
    | nil => rw [hdrop, List.length_nil] at hdrop_len; omega
    | cons w l₂ =>
      rw [hdrop] at hdrop_len hdrop_mem
      rw [List.prod_append, List.prod_cons, ← mul_assoc]
      exact span_pow_mul_mid_mul_span_pow_eq_zero hnil
        (hIH _ (fun x hx ↦ hl x (List.mem_of_mem_take hx)) htake_len)
        (hdrop_mem w List.mem_cons_self)
        (hIH _ (fun x hx ↦ hdrop_mem x (List.mem_cons_of_mem w hx))
          (by simp only [List.length_cons] at hdrop_len; omega))

/-- **Characteristic-Zero Dubnov–Ivanov–Nagata–Higman Theorem** (bundled `IsNilpotentOfBound`
form): for a two-sided ideal $J$ of a $\mathbb{Q}$-algebra $R$, if $1 \le n$ and $x^n = 0$ for all
$x \in J$, then `J.IsNilpotentOfBound (2 ^ n - 1)`. -/
theorem isNilpotentOfBound_nagata_higman {R : Type*} [Ring R] [Algebra ℚ R]
    {J : TwoSidedIdeal R} {n : ℕ} (hn : 1 ≤ n) (hnil : ∀ x ∈ J, x ^ n = 0) :
    J.IsNilpotentOfBound (2 ^ n - 1) :=
  fun _ hl hlen ↦ list_prod_eq_zero_of_pow_eq_zero hn hnil hl hlen

/-- **Characteristic-Zero Dubnov–Ivanov–Nagata–Higman Theorem** (tuple `List.ofFn` form): for a
two-sided ideal $J$ of a $\mathbb{Q}$-algebra $R$ with $1 \le n$ and $x^n = 0$ for all $x \in J$,
every family $f : \mathrm{Fin}(2^n - 1) \to R$ in $J$ satisfies `(List.ofFn f).prod = 0`. -/
theorem ofFn_prod_eq_zero_of_pow_eq_zero {R : Type*} [Ring R] [Algebra ℚ R]
    {J : TwoSidedIdeal R} {n : ℕ} (hn : 1 ≤ n) (hnil : ∀ x ∈ J, x ^ n = 0)
    (f : Fin (2 ^ n - 1) → R) (hf : ∀ i, f i ∈ J) : (List.ofFn f).prod = 0 :=
  isNilpotentOfBound_iff_ofFn.mp (isNilpotentOfBound_nagata_higman hn hnil) f hf

/-- Every element of a two-sided ideal of bounded nilindex $n \ge 1$ in a $\mathbb{Q}$-algebra is
nilpotent. -/
theorem isNilpotent_of_pow_eq_zero_on_ideal {R : Type*} [Ring R] [Algebra ℚ R]
    {J : TwoSidedIdeal R} {n : ℕ} (hn : 1 ≤ n) (hnil : ∀ x ∈ J, x ^ n = 0)
    {x : R} (hx : x ∈ J) : IsNilpotent x :=
  (isNilpotentOfBound_nagata_higman hn hnil).isNilpotent hx

end NagataHigman

section Witnesses

/-- The noncommutative $\mathbb{Q}$-algebra of upper-triangular $3 \times 3$ rational matrices. -/
abbrev UpperTriangular3Rat : Type := Matrix.blockTriangularSubalgebra ℚ ℚ (id : Fin 3 → Fin 3)

/-- The two-sided ideal of strictly upper-triangular $3 \times 3$ matrices inside
`UpperTriangular3Rat`. -/
@[expose] def strictUpperIdeal3Rat : TwoSidedIdeal UpperTriangular3Rat :=
  TwoSidedIdeal.mk' {M : UpperTriangular3Rat | ∀ i : Fin 3, M.val i i = 0} (fun _ ↦ rfl)
    (fun {A B} hA hB i ↦ by
      change (A.val + B.val) i i = 0; rw [Matrix.add_apply, hA i, hB i, add_zero])
    (fun {A} hA i ↦ by change (-A.val) i i = 0; rw [Matrix.neg_apply, hA i, neg_zero])
    (fun {A B} hB i ↦ by
      change (A.val * B.val) i i = 0; rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun j _ ↦ (lt_trichotomy i j).elim (fun h ↦ by rw [B.property h,
        mul_zero])
        (·.elim (fun h ↦ by subst h; rw [hB i, mul_zero]) (fun h ↦ by rw [A.property h, zero_mul])))
    (fun {A B} hA i ↦ by
      change (A.val * B.val) i i = 0; rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun j _ ↦ (lt_trichotomy i j).elim (fun h ↦ by rw [B.property h,
        mul_zero])
        (·.elim (fun h ↦ by subst h; rw [hA i, zero_mul]) (fun h ↦ by rw [A.property h, zero_mul])))

/-- Explicit membership characterization of `strictUpperIdeal3Rat` by vanishing diagonal entries. -/
lemma strictUpperIdeal3Rat_def (M : UpperTriangular3Rat) :
    M ∈ strictUpperIdeal3Rat ↔ ∀ i : Fin 3, M.val i i = 0 := TwoSidedIdeal.mem_mk' _ _ _ _ _ _ M

/-- A matrix in `UpperTriangular3Rat` lies in `strictUpperIdeal3Rat` iff its diagonal vanishes. -/
@[simp, grind =] lemma mem_strictUpperIdeal3Rat_iff {M : UpperTriangular3Rat} :
    M ∈ strictUpperIdeal3Rat ↔ ∀ i : Fin 3, M.val i i = 0 := TwoSidedIdeal.mem_mk' _ _ _ _ _ _ M

/-- Every matrix in `strictUpperIdeal3Rat` has cube zero ($M^3 = 0$). -/
theorem pow_three_eq_zero_of_mem_strictUpperIdeal3Rat {M : UpperTriangular3Rat}
    (hM : M ∈ strictUpperIdeal3Rat) : M ^ 3 = 0 := by
  have hstrict : ∀ i j : Fin 3, j ≤ i → M.val i j = 0 := fun i j hij ↦
    (lt_or_eq_of_le hij).elim (fun hlt ↦ M.property hlt)
      (fun heq ↦ heq ▸ mem_strictUpperIdeal3Rat_iff.mp hM j)
  apply Subtype.ext; change M.val ^ 3 = 0; ext i j
  rw [pow_succ, pow_two, Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_mul]; refine Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hil : l ≤ i
  · rw [hstrict i l hil, zero_mul, zero_mul]
  · by_cases hlk : k ≤ l
    · rw [hstrict l k hlk, mul_zero, zero_mul]
    · rw [hstrict k j (by omega), mul_zero]

/-- Positive `[Nontrivial]` noncommutative witness: `strictUpperIdeal3Rat` satisfies
`IsNilpotentOfBound 7` ($2^3 - 1 = 7$) by Nagata–Higman. -/
theorem isNilpotentOfBound_strictUpperIdeal3Rat_seven :
    Nontrivial UpperTriangular3Rat ∧ strictUpperIdeal3Rat.IsNilpotentOfBound 7 :=
  ⟨inferInstance, isNilpotentOfBound_nagata_higman (n := 3) (by decide)
    fun _ hM ↦ pow_three_eq_zero_of_mem_strictUpperIdeal3Rat hM⟩

/-- Noncommutativity and sharpness witness on `strictUpperIdeal3Rat`: the superdiagonal units
$E_{0, 1}$ and $E_{1, 2}$ do not commute ($E_{0, 1} E_{1, 2} \ne E_{1, 2} E_{0, 1}$) and witness
`¬ strictUpperIdeal3Rat.IsNilpotentOfBound 2`. -/
theorem not_isNilpotentOfBound_strictUpperIdeal3Rat_two :
    (∃ A B : UpperTriangular3Rat,
      A ∈ strictUpperIdeal3Rat ∧ B ∈ strictUpperIdeal3Rat ∧ A * B ≠ B * A ∧ A * B ≠ 0) ∧
      ¬ strictUpperIdeal3Rat.IsNilpotentOfBound 2 := by
  let e01 : UpperTriangular3Rat :=
    ⟨Matrix.single 0 1 1, Matrix.blockTriangular_single (by decide) 1⟩
  let e12 : UpperTriangular3Rat :=
    ⟨Matrix.single 1 2 1, Matrix.blockTriangular_single (by decide) 1⟩
  have he01 : e01 ∈ strictUpperIdeal3Rat :=
    mem_strictUpperIdeal3Rat_iff.mpr fun i ↦ by fin_cases i <;> simp [e01]
  have he12 : e12 ∈ strictUpperIdeal3Rat :=
    mem_strictUpperIdeal3Rat_iff.mpr fun i ↦ by fin_cases i <;> simp [e12]
  have hprod_ne : e01 * e12 ≠ 0 := fun h ↦ by
    have h02 := congrFun (congrFun (congrArg Subtype.val h) 0) 2
    have hmul : (e01 * e12).val = Matrix.single (0 : Fin 3) 2 (1 : ℚ) := by
      change Matrix.single 0 1 (1 : ℚ) * Matrix.single 1 2 1 = _; simp
    rw [hmul] at h02; simp at h02
  have hrev_zero : e12 * e01 = 0 := Subtype.ext <| by
    change Matrix.single (1 : Fin 3) 2 (1 : ℚ) * Matrix.single 0 1 1 = 0; simp
  refine ⟨⟨e01, e12, he01, he12, fun hcomm ↦ hprod_ne (hcomm.trans hrev_zero), hprod_ne⟩,
    fun hbound ↦ hprod_ne ?_⟩
  simpa using hbound [e01, e12] (fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ he01)
    fun hx' ↦ (List.mem_singleton.mp hx') ▸ he12) rfl

/-- Negative `[Nontrivial]` witness: the unit ideal `⊤ : TwoSidedIdeal ℚ` is not word-nilpotent of
any bound $N$. -/
theorem not_isNilpotentOfBound_top_rat {N : ℕ} :
    Nontrivial ℚ ∧ ¬ (⊤ : TwoSidedIdeal ℚ).IsNilpotentOfBound N :=
  ⟨inferInstance, fun h ↦ (one_ne_zero : (1 : ℚ) ≠ 0) <| by
    simpa using h.pow_eq_zero (TwoSidedIdeal.mem_top ℚ (x := (1 : ℚ)))⟩

end Witnesses

section IdempotentLift

private def newtonIdemStep {R : Type*} [Ring R] (a : R) : R := 3 * a ^ 2 - 2 * a ^ 3

/-- **Newton–Hensel Idempotent Lifting Modulo a Nil Two-Sided Ideal**: if every element of
`J : TwoSidedIdeal R` is nilpotent, then any element $a_0 \in R$ that is idempotent modulo $J$
($a_0^2 - a_0 \in J$) lifts via the polynomial iteration $a_{k + 1} = 3 a_k^2 - 2 a_k^3$ to a
strict idempotent $e = e^2 \in R$ with $e - a_0 \in J$. -/
theorem exists_idempotent_lift_of_isNilpotent {R : Type*} [Ring R] {J : TwoSidedIdeal R}
    (hnil : ∀ u ∈ J, IsNilpotent u) {a₀ : R} (ha₀ : a₀ ^ 2 - a₀ ∈ J) :
    ∃ e : R, e * e = e ∧ e - a₀ ∈ J := by
  let a : ℕ → R := fun k ↦ newtonIdemStep^[k] a₀
  let d₀ : R := a₀ ^ 2 - a₀
  have hcomm_a₀ : ∀ k, Commute a₀ (a k) := fun k ↦ by
    induction k with
    | zero => exact Commute.refl a₀
    | succ k ih =>
      rw [show a (k + 1) = 3 * a k ^ 2 - 2 * a k ^ 3 from Function.iterate_succ_apply' _ k a₀]
      have h3 : Commute a₀ (3 : R) := by exact_mod_cast Nat.commute_cast a₀ 3
      have h2 : Commute a₀ (2 : R) := by exact_mod_cast Nat.commute_cast a₀ 2
      exact (h3.mul_right (ih.pow_right 2)).sub_right (h2.mul_right (ih.pow_right 3))
  have hcomm_d₀ : ∀ k, Commute d₀ (a k) := fun k ↦
    ((hcomm_a₀ k).pow_left 2).sub_left (hcomm_a₀ k)
  have hmod : ∀ k, a k - a₀ ∈ J := fun k ↦ by
    induction k with
    | zero => simp [a, J.zero_mem]
    | succ k ih =>
      have hak : a (k + 1) = newtonIdemStep (a k) := Function.iterate_succ_apply' _ k a₀
      have hsq : a k ^ 2 - a k ∈ J := by
        rw [show a k ^ 2 - a k =
          (a k - a₀) * (a k + a₀ - 1) + a₀ * (a k - a₀) - (a k - a₀) * a₀ + d₀ by
            dsimp [d₀]; noncomm_ring]
        exact J.add_mem (J.sub_mem
          (J.add_mem (J.mul_mem_right _ _ ih) (J.mul_mem_left _ _ ih))
          (J.mul_mem_right _ _ ih)) ha₀
      rw [show a (k + 1) - a₀ = (1 - 2 * a k) * (a k ^ 2 - a k) + (a k - a₀) by
        rw [hak]; dsimp [newtonIdemStep]; noncomm_ring]
      exact J.add_mem (J.mul_mem_left _ _ hsq) ih
  have hdvd : ∀ k, ∃ c : R, Commute d₀ c ∧ a k ^ 2 - a k = c * d₀ ^ (2 ^ k) := fun k ↦ by
    induction k with
    | zero => exact ⟨1, Commute.one_right d₀, by simp [a, d₀]⟩
    | succ k ih =>
      obtain ⟨c, hc_comm, hc_eq⟩ := ih
      let factor := 4 * a k ^ 2 - 4 * a k - 3
      refine ⟨factor * c ^ 2, ?_, ?_⟩
      · have h4 : Commute d₀ (4 : R) := by exact_mod_cast Nat.commute_cast d₀ 4
        have h3 : Commute d₀ (3 : R) := by exact_mod_cast Nat.commute_cast d₀ 3
        exact (((h4.mul_right ((hcomm_d₀ k).pow_right 2)).sub_right
          (h4.mul_right (hcomm_d₀ k))).sub_right h3).mul_right (hc_comm.pow_right 2)
      · have hstep_sq : newtonIdemStep (a k) ^ 2 - newtonIdemStep (a k) =
            factor * (a k ^ 2 - a k) ^ 2 := by dsimp [newtonIdemStep, factor]; noncomm_ring
        rw [show a (k + 1) = newtonIdemStep (a k) from Function.iterate_succ_apply' _ k a₀,
          hstep_sq, hc_eq]
        calc
          factor * (c * d₀ ^ 2 ^ k) ^ 2
              = factor * (c * (d₀ ^ 2 ^ k * c) * d₀ ^ 2 ^ k) := by rw [sq]; simp only [mul_assoc]
          _ = factor * (c * (c * d₀ ^ 2 ^ k) * d₀ ^ 2 ^ k) := by rw [(hc_comm.pow_left (2 ^ k)).eq]
          _ = factor * c ^ 2 * d₀ ^ (2 ^ (k + 1)) := by
                rw [sq, pow_succ, mul_two, pow_add]; simp only [mul_assoc]
  obtain ⟨m, hm⟩ := hnil d₀ ha₀
  obtain ⟨c, -, hc_eq⟩ := hdvd m
  rw [pow_eq_zero_of_le (Nat.le_of_lt Nat.lt_two_pow_self) hm, mul_zero] at hc_eq
  exact ⟨a m, by rw [← sq, sub_eq_zero.mp hc_eq], hmod m⟩

end IdempotentLift

end TwoSidedIdeal
