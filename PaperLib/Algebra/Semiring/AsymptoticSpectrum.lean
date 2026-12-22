module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.Zorn
import Mathlib.Topology.Order.Compact

/-!
# Strassen Preordered Semirings and the Asymptotic Spectrum

Given a commutative semiring `S` equipped with a preorder satisfying Strassen's positivity,
monotonicity, and Archimedean boundedness axioms (`SemiringPreorder.IsStrassenPreorder`), the
asymptotic preorder `SemiringPreorder.AsymptoticLe` relates `a` and `b` when `a ^ n ≤ f n * b ^ n`
for all `n ≥ 1` and some subexponential sequence `f : ℕ → ℕ` with `(f n) ^ (1 / n) → 1`. Strassen's
duality theorem identifies this asymptotic preorder with pointwise order across the asymptotic
spectrum `SemiringPreorder.asymptoticSpectrum S` of monotone semiring homomorphisms `S →+* ℝ`,
established under standard Lean axioms via catalyst cancellation, Zorn's lemma, and Dedekind cuts.

## Main declarations

* `SemiringPreorder.IsStrassenPreorder`: Strassen's axioms on a preordered commutative semiring `S`.
* `SemiringPreorder.IsSubexponentialSeq`, `SemiringPreorder.AsymptoticLe`: the asymptotic preorder.
* `SemiringPreorder.asymptoticLe_of_forall_pow_asymptoticLe`,
  `SemiringPreorder.AsymptoticLe.cancel_mul_left`, `SemiringPreorder.AsymptoticLe.cancel_add_right`:
  root extraction and multiplicative/additive catalyst cancellation.
* `SemiringPreorder.asymptoticSpectrum`,
  `SemiringPreorder.asymptoticLe_iff_forall_asymptoticSpectrum`,
  `SemiringPreorder.isCompact_image_asymptoticSpectrum`: the asymptotic spectrum, Strassen's
  duality theorem, and compactness in `S → ℝ`.
* `SemiringPreorder.abstractRank`, `SemiringPreorder.asymptoticRank`,
  `SemiringPreorder.exists_mem_asymptoticSpectrum_eq_asymptoticRank`: abstract and asymptotic rank.

## References

* Alimzhan Amanov, Maxim van den Berg, Jeroen Zuiddam, *Multiplying matrices via polynomials:
  exposition and barriers*, arXiv:2610.30054 (2026) (source licensed under CC BY 4.0).
-/

public section

universe u

namespace SemiringPreorder

/-! ### Strassen preordered commutative semirings -/

section IsStrassenPreorder

/-- A commutative semiring `S` with a preorder is a Strassen preordered semiring if addition and
multiplication are monotone, `0` is a bottom element, the canonical map `ℕ → S` is order-reflecting
and cofinal, and every element not `≤ 0` has a positive integer multiple at least `1`. -/
class IsStrassenPreorder (S : Type u) [CommSemiring S] [Preorder S] : Prop where
  /-- Addition on the right preserves the preorder. -/
  add_le_add_right : ∀ a b c : S, a ≤ b → a + c ≤ b + c
  /-- Multiplication on the right preserves the preorder. -/
  mul_le_mul_right : ∀ a b c : S, a ≤ b → a * c ≤ b * c
  /-- Zero is less than or equal to every element of `S`. -/
  zero_le : ∀ x : S, 0 ≤ x
  /-- Natural number casts reflect and preserve the standard order on `ℕ`. -/
  natCast_le_iff : ∀ n m : ℕ, (n : S) ≤ (m : S) ↔ n ≤ m
  /-- Every element of `S` is bounded above by some natural number cast. -/
  exists_le_natCast : ∀ x : S, ∃ r : ℕ, x ≤ (r : S)
  /-- Every element is either `≤ 0` or has a positive natural multiple at least `1`. -/
  le_zero_or_exists_one_le : ∀ x : S, x ≤ 0 ∨ ∃ k : ℕ, 1 ≤ k ∧ (1 : S) ≤ (k : S) * x

@[simp, grind =]
theorem isStrassenPreorder_iff (S : Type u) [CommSemiring S] [Preorder S] :
    IsStrassenPreorder S ↔
      (∀ a b c : S, a ≤ b → a + c ≤ b + c) ∧ (∀ a b c : S, a ≤ b → a * c ≤ b * c) ∧
      (∀ x : S, 0 ≤ x) ∧ (∀ n m : ℕ, (n : S) ≤ (m : S) ↔ n ≤ m) ∧
      (∀ x : S, ∃ r : ℕ, x ≤ (r : S)) ∧
      (∀ x : S, x ≤ 0 ∨ ∃ k : ℕ, 1 ≤ k ∧ (1 : S) ≤ (k : S) * x) :=
  ⟨fun h ↦ ⟨h.add_le_add_right, h.mul_le_mul_right, h.zero_le, h.natCast_le_iff,
    h.exists_le_natCast,
    h.le_zero_or_exists_one_le⟩, fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

variable {S : Type u} [CommSemiring S] [Preorder S] [IsStrassenPreorder S]

/-- Addition on the left preserves the preorder in a Strassen preordered semiring. -/
theorem add_le_add_left {b c : S} (h : b ≤ c) (a : S) : a + b ≤ a + c :=
  add_comm b a ▸ add_comm c a ▸ IsStrassenPreorder.add_le_add_right b c a h

/-- Addition is monotone in both arguments in a Strassen preordered semiring. -/
theorem add_le_add {a b c d : S} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d :=
  le_trans (IsStrassenPreorder.add_le_add_right a b c hab) (add_le_add_left hcd b)

/-- Multiplication on the left preserves the preorder in a Strassen preordered semiring. -/
theorem mul_le_mul_left {b c : S} (h : b ≤ c) (a : S) : a * b ≤ a * c :=
  mul_comm b a ▸ mul_comm c a ▸ IsStrassenPreorder.mul_le_mul_right b c a h

/-- Multiplication is monotone in both arguments in a Strassen preordered semiring. -/
theorem mul_le_mul {a b c d : S} (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d :=
  le_trans (IsStrassenPreorder.mul_le_mul_right a b c hab) (mul_le_mul_left hcd b)

/-- Powers preserve the preorder in a Strassen preordered semiring. -/
theorem pow_le_pow_left {a b : S} (hab : a ≤ b) : ∀ n : ℕ, a ^ n ≤ b ^ n
  | 0 => by simp only [pow_zero, le_refl]
  | n + 1 => by simp only [pow_succ]; exact mul_le_mul (pow_le_pow_left hab n) hab

/-- The canonical cast `ℕ → S` is monotone in a Strassen preordered semiring. -/
theorem natCast_mono {n m : ℕ} (h : n ≤ m) : (n : S) ≤ (m : S) :=
  (IsStrassenPreorder.natCast_le_iff n m).mpr h

/-- In a Strassen preordered semiring, `1` is never bounded above by `0`. -/
theorem one_not_le_zero : ¬ (1 : S) ≤ 0 := fun h ↦
  Nat.not_succ_le_zero 0 ((IsStrassenPreorder.natCast_le_iff 1 0).mp (by simpa using h))

private lemma self_le_add_right (a b : S) : a ≤ a + b := by
  simpa only [add_zero] using add_le_add_left (IsStrassenPreorder.zero_le b) a

private lemma sum_le_sum {ι : Type*} {s : Finset ι} {f g : ι → S}
    (h : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, le_refl]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact add_le_add
        (h a (Finset.mem_insert_self a s)) (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

end IsStrassenPreorder

/-- The natural numbers with their standard order form a Strassen preordered semiring. -/
instance instIsStrassenPreorderNat : IsStrassenPreorder ℕ where
  add_le_add_right _ _ _ h := Nat.add_le_add_right h _
  mul_le_mul_right _ _ _ h := Nat.mul_le_mul_right _ h
  zero_le := Nat.zero_le
  natCast_le_iff _ _ := by simp only [Nat.cast_id]
  exists_le_natCast x := ⟨x, by simp only [Nat.cast_id, le_refl]⟩
  le_zero_or_exists_one_le x := (Nat.eq_zero_or_pos x).imp (fun h ↦ h.le)
    fun _ ↦ ⟨1, le_rfl, by simp only [Nat.cast_one, one_mul]; omega⟩

/-- `NNReal` with its standard order forms a Strassen preordered semiring. -/
instance instIsStrassenPreorderNNReal : IsStrassenPreorder NNReal where
  add_le_add_right _ _ _ h := _root_.add_le_add h le_rfl
  mul_le_mul_right _ _ c h := mul_le_mul_of_nonneg_right h (_root_.zero_le : 0 ≤ c)
  zero_le x := (_root_.zero_le : 0 ≤ x)
  natCast_le_iff _ _ := Nat.cast_le
  exists_le_natCast x := exists_nat_ge x
  le_zero_or_exists_one_le x := (eq_or_lt_of_le (_root_.zero_le : 0 ≤ x)).imp (fun h ↦ h.symm.le)
    fun hx ↦ by
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / x)
      refine ⟨max k 1, le_max_right k 1, ?_⟩
      have hk' := le_trans hk.le ((Nat.cast_le (α := NNReal)).mpr (le_max_left k 1))
      simpa only [one_div_mul_cancel hx.ne'] using
        mul_le_mul_of_nonneg_right hk' (_root_.zero_le : 0 ≤ x)

/-- `ℝ` with its standard order is not a Strassen preordered semiring (`0 ≤ -1` fails). -/
theorem not_isStrassenPreorder_real : ¬ IsStrassenPreorder ℝ := fun h ↦ by linarith [h.zero_le (-1)]

/-- `ℕ → ℕ` with the pointwise order fails Archimedean boundedness for `id`. -/
theorem not_isStrassenPreorder_nat_fun : ¬ IsStrassenPreorder (ℕ → ℕ) := fun h ↦ by
  obtain ⟨r, hr⟩ := h.exists_le_natCast id; exact Nat.not_succ_le_self r (hr (r + 1))

/-! ### Subexponential sequences and the asymptotic preorder -/

/-- A sequence `f : ℕ → ℕ` is subexponential if `(f n : ℝ) ^ (1 / n) → 1` as `n → ∞`. -/
def IsSubexponentialSeq (f : ℕ → ℕ) : Prop :=
  Filter.Tendsto (fun n : ℕ ↦ (f n : ℝ) ^ ((1 : ℝ) / (n : ℝ))) Filter.atTop (nhds 1)

theorem isSubexponentialSeq_def (f : ℕ → ℕ) : IsSubexponentialSeq f =
    Filter.Tendsto (fun n : ℕ ↦ (f n : ℝ) ^ ((1 : ℝ) / (n : ℝ))) Filter.atTop (nhds 1) := by rfl

@[simp, grind =]
theorem isSubexponentialSeq_iff {f : ℕ → ℕ} : IsSubexponentialSeq f ↔
    Filter.Tendsto (fun n : ℕ ↦ (f n : ℝ) ^ ((1 : ℝ) / (n : ℝ))) Filter.atTop (nhds 1) := by rfl

private lemma tendsto_one_div_natCast_atTop :
    Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
  (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun n ↦ (one_div (n : ℝ)).symm

private lemma rpow_natCast_mul_one_div {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    (x ^ n) ^ ((1 : ℝ) / (n : ℝ)) = x := by
  rw [← Real.rpow_natCast x n, ← Real.rpow_mul hx,
    mul_one_div_cancel (Nat.cast_pos.mpr hn).ne', Real.rpow_one]

/-- Every positive constant sequence `n ↦ c` (`1 ≤ c`) is subexponential. -/
theorem isSubexponentialSeq_const {c : ℕ} (hc : 1 ≤ c) : IsSubexponentialSeq (fun _ ↦ c) := by
  rw [isSubexponentialSeq_iff]
  have hcont : ContinuousAt (fun x : ℝ ↦ (c : ℝ) ^ x) 0 :=
    Real.continuousAt_const_rpow (Nat.cast_pos.mpr hc).ne'
  exact ((Real.rpow_zero (c : ℝ)) ▸ hcont.tendsto.comp tendsto_one_div_natCast_atTop).congr
    fun _ ↦ rfl

private lemma tendsto_subexp_rpow_one_div {f : ℕ → ℕ} (hf : IsSubexponentialSeq f) (k : ℕ) :
    Filter.Tendsto (fun m : ℕ ↦ ((f m : ℝ) ^ ((1 : ℝ) / (m : ℝ))) ^ ((1 : ℝ) / (k : ℝ)))
      Filter.atTop (nhds 1) := by
  have hcont := Real.continuousAt_rpow_const 1 ((1 : ℝ) / (k : ℝ)) (Or.inl one_ne_zero)
  exact ((Real.one_rpow _) ▸ hcont.tendsto.comp (isSubexponentialSeq_iff.mp hf)).congr fun _ ↦ rfl

/-- Every subexponential sequence is eventually at least `1`. -/
theorem IsSubexponentialSeq.eventually_one_le {f : ℕ → ℕ} (hf : IsSubexponentialSeq f) :
    ∀ᶠ n in Filter.atTop, 1 ≤ f n := by
  rw [isSubexponentialSeq_iff] at hf
  filter_upwards [hf.eventually (lt_mem_nhds one_pos), Filter.eventually_ge_atTop 1] with n hn hn1
  by_contra h0; push Not at h0
  have hexp := one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn1) : (n : ℝ) ≠ 0)
  rw [Nat.lt_one_iff.mp h0, Nat.cast_zero, Real.zero_rpow hexp] at hn; exact lt_irrefl 0 hn

/-- Clamping a subexponential sequence below by `1` preserves subexponentiality. -/
theorem IsSubexponentialSeq.max_one {f : ℕ → ℕ} (hf : IsSubexponentialSeq f) :
    IsSubexponentialSeq (fun n ↦ max (f n) 1) := by
  have hev := hf.eventually_one_le; rw [isSubexponentialSeq_iff] at hf ⊢
  refine hf.congr' ?_; filter_upwards [hev] with n hn; rw [Nat.max_eq_left hn]

/-- Pointwise products of subexponential sequences are subexponential. -/
theorem IsSubexponentialSeq.mul {f g : ℕ → ℕ}
    (hf : IsSubexponentialSeq f) (hg : IsSubexponentialSeq g) :
    IsSubexponentialSeq (fun n ↦ f n * g n) := by
  rw [isSubexponentialSeq_iff] at hf hg ⊢
  exact ((mul_one (1 : ℝ)) ▸ (hf.mul hg)).congr fun n ↦ by
    rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

private lemma le_of_pow_le_subexp {x y : ℝ} {f : ℕ → ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hf : IsSubexponentialSeq f) (h : ∀ n, 1 ≤ n → x ^ n ≤ (f n : ℝ) * y ^ n) : x ≤ y := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · have h1 := h 1 le_rfl; simp only [pow_one, mul_zero] at h1; linarith
  · refine (div_le_one hy_pos).mp (ge_of_tendsto (isSubexponentialSeq_iff.mp hf) ?_)
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hdiv : (x / y) ^ n ≤ (f n : ℝ) := by
      rw [div_pow, div_le_iff₀ (pow_pos hy_pos n)]; exact h n hn
    have hrpow := Real.rpow_le_rpow (pow_nonneg (div_nonneg hx hy) n) hdiv
      (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (n : ℝ))
    rwa [rpow_natCast_mul_one_div (div_nonneg hx hy) hn] at hrpow

private lemma isSubexponentialSeq_prefixSup {f : ℕ → ℕ} (hf : IsSubexponentialSeq f)
    (hf1 : ∀ n, 1 ≤ f n) : IsSubexponentialSeq
      (fun n ↦ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one f) := by
  let F : ℕ → ℕ := fun n ↦ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one f
  rw [isSubexponentialSeq_iff, Metric.tendsto_atTop] at hf ⊢; intro ε hε
  obtain ⟨K, hK⟩ := hf (ε / 2) (half_pos hε)
  let K₁ := max K 1
  let M := (Finset.range K₁).sup' (Finset.nonempty_range_iff.mpr (by omega)) f
  have hM_sub := isSubexponentialSeq_const
    (le_trans (hf1 0) (Finset.le_sup' f (Finset.mem_range.mpr (by omega))) : 1 ≤ M)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp (isSubexponentialSeq_iff.mp hM_sub)) ε hε
  refine ⟨max K₁ N₀, fun n hn ↦ ?_⟩
  have hFn1 : 1 ≤ F n :=
    le_trans (hf1 0) (Finset.le_sup' f (Finset.mem_range.mpr (Nat.succ_pos n)))
  have hlow := Real.one_le_rpow (Nat.one_le_cast.mpr hFn1)
    (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (n : ℝ))
  obtain ⟨k, hk_mem, hFk⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one f
  have hFk' : F n = f k := hFk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
  rw [Real.dist_eq, abs_lt]; refine ⟨by linarith, ?_⟩
  by_cases hkK : k < K₁
  · have hfkM : F n ≤ M := hFk'.symm ▸ Finset.le_sup' f (Finset.mem_range.mpr hkK)
    have hle := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hfkM)
      (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (n : ℝ))
    have hdist := hN₀ n (le_trans (le_max_right K₁ N₀) hn)
    rw [Real.dist_eq, abs_lt] at hdist; linarith
  · push Not at hkK
    have hexp : (1 : ℝ) / (n : ℝ) ≤ (1 : ℝ) / (k : ℝ) :=
      one_div_le_one_div_of_le (Nat.cast_pos.mpr (le_trans (le_max_right K 1) hkK))
        (Nat.cast_le.mpr hkn)
    have hle := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (hf1 k)) hexp
    have hdist := hK k (le_trans (le_max_left K 1) hkK)
    rw [Real.dist_eq, abs_lt] at hdist; rw [hFk]; linarith

/-- Strassen's asymptotic preorder `a ≲ b`: `a ^ n ≤ (f n : S) * b ^ n` for subexponential `f`. -/
def AsymptoticLe {S : Type u} [CommSemiring S] [Preorder S] (a b : S) : Prop :=
  ∃ f : ℕ → ℕ, IsSubexponentialSeq f ∧ ∀ n : ℕ, 1 ≤ n → a ^ n ≤ (f n : S) * b ^ n

theorem asymptoticLe_def {S : Type u} [CommSemiring S] [Preorder S] (a b : S) : AsymptoticLe a b =
    (∃ f : ℕ → ℕ, IsSubexponentialSeq f ∧ ∀ n : ℕ, 1 ≤ n → a ^ n ≤ (f n : S) * b ^ n) := by rfl

@[simp, grind =]
theorem asymptoticLe_iff {S : Type u} [CommSemiring S] [Preorder S] {a b : S} : AsymptoticLe a b ↔
    ∃ f : ℕ → ℕ, IsSubexponentialSeq f ∧ ∀ n : ℕ, 1 ≤ n → a ^ n ≤ (f n : S) * b ^ n := by rfl

section AsymptoticLe

variable {S : Type u} [CommSemiring S] [Preorder S] [IsStrassenPreorder S]

/-- The underlying preorder embeds into the asymptotic preorder. -/
theorem AsymptoticLe.of_le {a b : S} (h : a ≤ b) : AsymptoticLe a b :=
  ⟨fun _ ↦ 1, isSubexponentialSeq_const le_rfl, fun n _ ↦ by
    simpa only [Nat.cast_one, one_mul] using pow_le_pow_left h n⟩

/-- The asymptotic preorder is reflexive. -/
theorem AsymptoticLe.refl (a : S) : AsymptoticLe a a := AsymptoticLe.of_le le_rfl

/-- The asymptotic preorder is transitive. -/
theorem AsymptoticLe.trans {a b c : S} (hab : AsymptoticLe a b) (hbc : AsymptoticLe b c) :
    AsymptoticLe a c := by
  obtain ⟨f, hf, hfab⟩ := hab; obtain ⟨g, hg, hgbc⟩ := hbc
  refine ⟨fun n ↦ f n * g n, hf.mul hg, fun n hn ↦ le_trans (hfab n hn) ?_⟩
  simpa only [Nat.cast_mul, mul_assoc] using mul_le_mul_left (hgbc n hn) (f n : S)

private lemma prefixSup_pow_le {x y : S} {f : ℕ → ℕ}
    (hf : ∀ k, 1 ≤ k → x ^ k ≤ (f k : S) * y ^ k) {n k : ℕ} (hkn : k ≤ n) :
    x ^ k ≤ (((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun j ↦ max (f j) 1) : ℕ) : S) * y ^ k := by
  let f₁ : ℕ → ℕ := fun j ↦ max (f j) 1
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simpa only [pow_zero, mul_one, Nat.cast_one] using natCast_mono (S := S)
      (le_trans (le_max_right (f 0) 1)
        (Finset.le_sup' f₁ (Finset.mem_range.mpr (Nat.succ_pos n))))
  · exact le_trans (hf k hkpos) (IsStrassenPreorder.mul_le_mul_right _ _ _
      (natCast_mono (le_trans (le_max_left (f k) 1)
        (Finset.le_sup' f₁ (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))))))

/-- The asymptotic preorder is compatible with addition in both arguments. -/
theorem AsymptoticLe.add {a a' b b' : S}
    (ha : AsymptoticLe a a') (hb : AsymptoticLe b b') : AsymptoticLe (a + b) (a' + b') := by
  obtain ⟨f, hf, hfa⟩ := ha; obtain ⟨g, hg, hgb⟩ := hb
  let F : ℕ → ℕ := fun n ↦
    (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ max (f k) 1)
  let G : ℕ → ℕ := fun n ↦
    (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ max (g k) 1)
  have hF := isSubexponentialSeq_prefixSup hf.max_one (fun _ ↦ le_max_right _ _)
  have hG := isSubexponentialSeq_prefixSup hg.max_one (fun _ ↦ le_max_right _ _)
  refine ⟨fun n ↦ F n * G n, hF.mul hG, fun n _ ↦ ?_⟩
  rw [add_pow, add_pow]; refine le_trans (sum_le_sum fun k hk ↦ ?_) (by rw [← Finset.mul_sum])
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  calc
    a ^ k * b ^ (n - k) * (n.choose k : S)
        ≤ ((F n : S) * a' ^ k) * ((G n : S) * b' ^ (n - k)) * (n.choose k : S) :=
      IsStrassenPreorder.mul_le_mul_right _ _ _
        (mul_le_mul (prefixSup_pow_le hfa hkn) (prefixSup_pow_le hgb (Nat.sub_le n k)))
    _ = ((F n * G n : ℕ) : S) * (a' ^ k * b' ^ (n - k) * (n.choose k : S)) := by
      rw [Nat.cast_mul]; ring

/-- Addition on the right preserves the asymptotic preorder. -/
theorem AsymptoticLe.add_right {a b : S} (h : AsymptoticLe a b) (c : S) :
    AsymptoticLe (a + c) (b + c) := h.add (AsymptoticLe.refl c)

/-- Addition on the left preserves the asymptotic preorder. -/
theorem AsymptoticLe.add_left {b c : S} (h : AsymptoticLe b c) (a : S) :
    AsymptoticLe (a + b) (a + c) := (AsymptoticLe.refl a).add h

/-- The asymptotic preorder is compatible with multiplication in both arguments. -/
theorem AsymptoticLe.mul {a a' b b' : S}
    (ha : AsymptoticLe a a') (hb : AsymptoticLe b b') : AsymptoticLe (a * b) (a' * b') := by
  obtain ⟨f, hf, hfa⟩ := ha; obtain ⟨g, hg, hgb⟩ := hb
  refine ⟨fun n ↦ f n * g n, hf.mul hg, fun n hn ↦ ?_⟩
  rw [mul_pow, mul_pow]
  exact le_trans (mul_le_mul (hfa n hn) (hgb n hn)) (by rw [Nat.cast_mul]; ring_nf; exact le_rfl)

/-- Multiplication on the right preserves the asymptotic preorder. -/
theorem AsymptoticLe.mul_right {a b : S} (h : AsymptoticLe a b) (c : S) :
    AsymptoticLe (a * c) (b * c) := h.mul (AsymptoticLe.refl c)

/-- Multiplication on the left preserves the asymptotic preorder. -/
theorem AsymptoticLe.mul_left {b c : S} (h : AsymptoticLe b c) (a : S) :
    AsymptoticLe (a * b) (a * c) := (AsymptoticLe.refl a).mul h

/-- Natural powers preserve the asymptotic preorder. -/
theorem AsymptoticLe.pow {a b : S} (h : AsymptoticLe a b) : ∀ k : ℕ, AsymptoticLe (a ^ k) (b ^ k)
  | 0 => by simpa only [pow_zero] using AsymptoticLe.refl (1 : S)
  | k + 1 => by simp only [pow_succ]; exact (AsymptoticLe.pow h k).mul h

/-- Natural number casts reflect and preserve the asymptotic preorder. -/
theorem asymptoticLe_natCast_iff {n m : ℕ} : AsymptoticLe (n : S) (m : S) ↔ n ≤ m := by
  refine ⟨fun ⟨f, hf, hfnm⟩ ↦ ?_, fun h ↦ AsymptoticLe.of_le (natCast_mono h)⟩
  refine Nat.cast_le.mp
    (le_of_pow_le_subexp (Nat.cast_nonneg n) (Nat.cast_nonneg m) hf fun k hk ↦ ?_)
  have hcast : ((n ^ k : ℕ) : S) ≤ ((f k * m ^ k : ℕ) : S) := by
    simpa only [Nat.cast_pow, Nat.cast_mul] using hfnm k hk
  exact_mod_cast (IsStrassenPreorder.natCast_le_iff _ _).mp hcast

private lemma tendsto_div_atTop_nat {k : ℕ} (hk : 1 ≤ k) :
    Filter.Tendsto (fun N : ℕ ↦ N / k) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b * k, fun _ hN ↦ (Nat.le_div_iff_mul_le hk).mpr hN⟩

/-- Diagonal root extraction for the asymptotic preorder: if `g` is subexponential and
`a ^ k ≲ (g k : S) * b ^ k` for all `k ≥ 1`, then `a ≲ b`. -/
theorem asymptoticLe_of_forall_pow_asymptoticLe {a b : S} {g : ℕ → ℕ}
    (hg : IsSubexponentialSeq g)
    (h : ∀ k : ℕ, 1 ≤ k → AsymptoticLe (a ^ k) ((g k : S) * b ^ k)) :
    AsymptoticLe a b := by
  by_cases hb0 : b ≤ 0
  · obtain ⟨f₁, _, hf₁⟩ := h 1 le_rfl
    have hgb0 : (g 1 : S) * b ≤ 0 := by simpa only [mul_zero] using mul_le_mul_left hb0 (g 1 : S)
    have h0 : (f₁ 1 : S) * ((g 1 : S) * b) ≤ 0 := by
      simpa only [mul_zero] using mul_le_mul_left hgb0 (f₁ 1 : S)
    exact AsymptoticLe.of_le (le_trans (le_trans (by simpa only [pow_one] using hf₁ 1 le_rfl) h0)
      (IsStrassenPreorder.zero_le b))
  · obtain ⟨K₀, hK₀1, hK₀b⟩ := (IsStrassenPreorder.le_zero_or_exists_one_le b).resolve_left hb0
    obtain ⟨ra, hra⟩ := IsStrassenPreorder.exists_le_natCast a
    let Ra := max ra 1
    have hRK1 : 1 ≤ Ra * K₀ := Nat.mul_pos (le_max_right ra 1) hK₀1
    have ha_step : a ≤ ((Ra * K₀ : ℕ) : S) * b := by
      rw [Nat.cast_mul, mul_assoc]
      exact le_trans (le_trans hra (natCast_mono (le_max_left ra 1)))
        (by simpa only [mul_one] using mul_le_mul_left hK₀b (Ra : S))
    let g' : ℕ → ℕ := fun k ↦ max (g k) 1
    have hg' : IsSubexponentialSeq g' := hg.max_one
    have h' : ∀ k : ℕ, 1 ≤ k → AsymptoticLe (a ^ k) ((g' k : S) * b ^ k) := fun k hk ↦
      (h k hk).trans (AsymptoticLe.of_le
        (IsStrassenPreorder.mul_le_mul_right _ _ _ (natCast_mono (le_max_left (g k) 1))))
    have hex : ∀ N : ℕ, {D : ℕ | 1 ≤ D ∧ a ^ N ≤ (D : S) * b ^ N}.Nonempty := fun N ↦ by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · exact ⟨1, le_rfl, by simp only [pow_zero, Nat.cast_one, one_mul, le_refl]⟩
      · obtain ⟨f₁, _, hf₁⟩ := h' 1 le_rfl
        refine ⟨max (f₁ N * g' 1 ^ N) 1, le_max_right _ _, ?_⟩
        refine le_trans (by simpa only [pow_one] using hf₁ N hN) ?_
        rw [mul_pow, ← mul_assoc, ← Nat.cast_pow, ← Nat.cast_mul]
        exact IsStrassenPreorder.mul_le_mul_right _ _ _ (natCast_mono (le_max_left _ _))
    let F : ℕ → ℕ := fun N ↦ sInf {D : ℕ | 1 ≤ D ∧ a ^ N ≤ (D : S) * b ^ N}
    have hF_mem : ∀ N, 1 ≤ F N ∧ a ^ N ≤ (F N : S) * b ^ N := fun N ↦ Nat.sInf_mem (hex N)
    refine ⟨F, ?_, fun N _ ↦ (hF_mem N).2⟩
    rw [isSubexponentialSeq_iff, Metric.tendsto_atTop] at hg' ⊢; intro ε hε
    obtain ⟨K, hK⟩ := hg' (ε / 2) (half_pos hε)
    let k := max K 1; have hk1 : 1 ≤ k := le_max_right K 1
    have hgk_lt : (g' k : ℝ) ^ ((1 : ℝ) / (k : ℝ)) < 1 + ε / 2 := by
      have hd := hK k (le_max_left K 1); rw [Real.dist_eq, abs_lt] at hd; linarith
    obtain ⟨fk, hfk, hfk_le⟩ := h' k hk1
    let fk' : ℕ → ℕ := fun m ↦ max (fk m) 1
    let Bk : ℕ := (Ra * K₀) ^ k; have hBk1 : 1 ≤ Bk := Nat.one_le_pow k (Ra * K₀) hRK1
    let H : ℕ → ℝ := fun m ↦
      ((fk' m : ℝ) ^ ((1 : ℝ) / (m : ℝ))) ^ ((1 : ℝ) / (k : ℝ)) *
        (g' k : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * ((Bk : ℝ) ^ ((1 : ℝ) / (m : ℝ))) ^ ((1 : ℝ) / (k : ℝ))
    have hH_lim : Filter.Tendsto H Filter.atTop (nhds ((g' k : ℝ) ^ ((1 : ℝ) / (k : ℝ)))) := by
      simpa only [one_mul, mul_one] using
        ((tendsto_subexp_rpow_one_div hfk.max_one k).mul tendsto_const_nhds).mul
          (tendsto_subexp_rpow_one_div (isSubexponentialSeq_const hBk1) k)
    obtain ⟨N₁, hN₁⟩ :=
      (Metric.tendsto_atTop.mp (hH_lim.comp (tendsto_div_atTop_nat hk1))) (ε / 2) (half_pos hε)
    refine ⟨max k N₁, fun N hN ↦ ?_⟩
    let m := N / k; let r := N % k
    have hm1 : 1 ≤ m := (Nat.le_div_iff_mul_le hk1).mpr
      (by simpa only [one_mul] using le_trans (le_max_left k N₁) hN)
    let U : ℕ := fk' m * g' k ^ m * Bk
    have hU1 : 1 ≤ U := Nat.mul_pos
      (Nat.mul_pos (le_max_right (fk m) 1) (Nat.one_le_pow m _ (le_max_right (g k) 1))) hBk1
    have haN_U : a ^ N ≤ (U : S) * b ^ N := by
      have hkm : a ^ (k * m) ≤ ((fk' m * g' k ^ m : ℕ) : S) * b ^ (k * m) := by
        rw [pow_mul a k m, pow_mul b k m, Nat.cast_mul, Nat.cast_pow, mul_assoc, ← mul_pow]
        exact le_trans (hfk_le m hm1)
          (IsStrassenPreorder.mul_le_mul_right _ _ _ (natCast_mono (le_max_left (fk m) 1)))
      have har : a ^ r ≤ (Bk : S) * b ^ r := by
        refine le_trans (pow_le_pow_left ha_step r) ?_
        rw [mul_pow, ← Nat.cast_pow]
        exact IsStrassenPreorder.mul_le_mul_right _ _ _
          (natCast_mono (Nat.pow_le_pow_right hRK1 (le_of_lt (Nat.mod_lt N hk1))))
      have hdiv_eq : k * m + r = N := Nat.div_add_mod N k
      rw [← hdiv_eq, pow_add, pow_add]
      exact le_trans (mul_le_mul hkm har)
        (by dsimp only [U]; rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]; ring_nf; exact le_rfl)
    have hFU : F N ≤ U := Nat.sInf_le ⟨hU1, haN_U⟩
    have hexp_le : (1 : ℝ) / (N : ℝ) ≤ ((1 : ℝ) / (m : ℝ)) * ((1 : ℝ) / (k : ℝ)) := by
      have h1 := one_div_le_one_div_of_le (mul_pos (Nat.cast_pos.mpr hk1) (Nat.cast_pos.mpr hm1))
        (by exact_mod_cast Nat.mul_div_le N k : (k : ℝ) * (m : ℝ) ≤ (N : ℝ))
      rwa [mul_comm (k : ℝ) (m : ℝ), ← one_div_mul_one_div] at h1
    have hU_eq_H : (U : ℝ) ^ (((1 : ℝ) / (m : ℝ)) * ((1 : ℝ) / (k : ℝ))) = H m := by
      dsimp only [U, H]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
        Real.mul_rpow (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
          (Nat.cast_nonneg _),
        Real.mul_rpow (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _),
        Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_mul (pow_nonneg (Nat.cast_nonneg _) _),
        Real.rpow_mul (Nat.cast_nonneg _), rpow_natCast_mul_one_div (Nat.cast_nonneg _) hm1]
    have hFN_le_H : (F N : ℝ) ^ ((1 : ℝ) / (N : ℝ)) ≤ H m :=
      le_trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hFU) (by positivity))
        (hU_eq_H ▸ Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hU1) hexp_le)
    have hlow := Real.one_le_rpow (Nat.one_le_cast.mpr (hF_mem N).1)
      (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (N : ℝ))
    have hdist : dist (H m) ((g' k : ℝ) ^ ((1 : ℝ) / (k : ℝ))) < ε / 2 :=
      hN₁ N (le_trans (le_max_right k N₁) hN)
    rw [Real.dist_eq, abs_lt] at hdist ⊢; constructor <;> linarith

/-- Multiplicative catalyst cancellation for the asymptotic preorder: if `(1 : S) ≤ (k₀ : S) * c`
for some `k₀ ≥ 1` and `c * a ≲ c * b`, then `a ≲ b`. -/
theorem AsymptoticLe.cancel_mul_left {a b c : S} {k₀ : ℕ}
    (hk₀ : 1 ≤ k₀) (hc : (1 : S) ≤ (k₀ : S) * c) (h : AsymptoticLe (c * a) (c * b)) :
    AsymptoticLe a b := by
  obtain ⟨f, hf, hf_le⟩ := h
  let f' : ℕ → ℕ := fun n ↦ max (f n) 1
  obtain ⟨rc, hrc⟩ := IsStrassenPreorder.exists_le_natCast c
  let Rc := max rc 1
  have hcRc : c ≤ (Rc : S) := le_trans hrc (natCast_mono (le_max_left rc 1))
  refine asymptoticLe_of_forall_pow_asymptoticLe hf.max_one (fun n hn ↦ ?_)
  let C : S := c ^ n; let X₀ : S := a ^ n; let Y₀ : S := (f' n : S) * b ^ n
  have hbase : C * X₀ ≤ C * Y₀ := by
    rw [show C * X₀ = (c * a) ^ n from (mul_pow c a n).symm,
      show C * Y₀ = (f' n : S) * (c * b) ^ n by dsimp only [C, Y₀]; rw [mul_pow]; ring]
    exact le_trans (hf_le n hn)
      (IsStrassenPreorder.mul_le_mul_right _ _ _ (natCast_mono (le_max_left (f n) 1)))
  have hind : ∀ T : ℕ, C * X₀ ^ T ≤ C * Y₀ ^ T := fun T ↦ by
    induction T with
    | zero => simp only [pow_zero, le_refl]
    | succ T ih =>
        rw [pow_succ, ← mul_assoc, pow_succ]
        exact le_trans (IsStrassenPreorder.mul_le_mul_right _ _ _ ih)
          (by rw [show C * Y₀ ^ T * X₀ = (C * X₀) * Y₀ ^ T by ring,
            show C * (Y₀ ^ T * Y₀) = (C * Y₀) * Y₀ ^ T by ring]
              exact IsStrassenPreorder.mul_le_mul_right _ _ _ hbase)
  have h1C : (1 : S) ≤ ((k₀ ^ n : ℕ) : S) * C := by
    simpa only [one_pow, mul_pow, Nat.cast_pow] using pow_le_pow_left hc n
  have hCR : C ≤ ((Rc ^ n : ℕ) : S) := by simpa only [Nat.cast_pow] using pow_le_pow_left hcRc n
  have hconst1 : 1 ≤ k₀ ^ n * Rc ^ n :=
    Nat.mul_pos (Nat.one_le_pow n k₀ hk₀) (Nat.one_le_pow n Rc (le_max_right rc 1))
  refine ⟨fun _ ↦ k₀ ^ n * Rc ^ n, isSubexponentialSeq_const hconst1, fun T _ ↦ ?_⟩
  calc
    X₀ ^ T ≤ (((k₀ ^ n : ℕ) : S) * C) * X₀ ^ T := by
      simpa only [one_mul] using IsStrassenPreorder.mul_le_mul_right _ _ (X₀ ^ T) h1C
    _ ≤ ((k₀ ^ n : ℕ) : S) * (C * Y₀ ^ T) := by rw [mul_assoc]; exact mul_le_mul_left (hind T) _
    _ ≤ ((k₀ ^ n * Rc ^ n : ℕ) : S) * Y₀ ^ T := by
      rw [Nat.cast_mul, mul_assoc]
      exact mul_le_mul_left (IsStrassenPreorder.mul_le_mul_right _ _ _ hCR) _

private lemma asymptoticLe_natCast_mul_add {x y u : S} (h : AsymptoticLe (x + u) (y + u)) :
    ∀ L : ℕ, AsymptoticLe ((L : S) * x + u) ((L : S) * y + u)
  | 0 => by simpa only [Nat.cast_zero, zero_mul, zero_add] using AsymptoticLe.refl u
  | L + 1 => by
      have hstep := (h.add_left ((L : S) * x)).trans
        ((by ring : (L : S) * x + (y + u) = y + ((L : S) * x + u)) ▸
          (asymptoticLe_natCast_mul_add h L).add_left y)
      convert hstep using 1 <;> · push_cast; ring

/-- Additive catalyst cancellation for the asymptotic preorder: `a + u ≲ b + u → a ≲ b`. -/
theorem AsymptoticLe.cancel_add_right {a b u : S} (h : AsymptoticLe (a + u) (b + u)) :
    AsymptoticLe a b := by
  by_cases hb0 : b ≤ 0
  · rcases IsStrassenPreorder.le_zero_or_exists_one_le a with ha0 | ⟨K₁, _, hK₁a⟩
    · exact AsymptoticLe.of_le (le_trans ha0 (IsStrassenPreorder.zero_le b))
    · exfalso; obtain ⟨ru, hru⟩ := IsStrassenPreorder.exists_le_natCast u
      let L : ℕ := (ru + 1) * K₁
      have hLb : (L : S) * b + u ≤ (ru : S) := le_trans
        (IsStrassenPreorder.add_le_add_right _ _ u (mul_le_mul_left hb0 (L : S)))
        (by simpa only [mul_zero, zero_add] using hru)
      have hLa : ((ru + 1 : ℕ) : S) ≤ (L : S) * a + u := by
        dsimp only [L]; rw [Nat.cast_mul, mul_assoc]
        simpa only [mul_one, add_zero] using
          add_le_add (mul_le_mul_left hK₁a ((ru + 1 : ℕ) : S)) (IsStrassenPreorder.zero_le u)
      have hnat := (AsymptoticLe.of_le hLa).trans
        ((asymptoticLe_natCast_mul_add h L).trans (AsymptoticLe.of_le hLb))
      exact Nat.not_succ_le_self ru (asymptoticLe_natCast_iff.mp hnat)
  · obtain ⟨K₀, hK₀1, hK₀b⟩ := (IsStrassenPreorder.le_zero_or_exists_one_le b).resolve_left hb0
    refine asymptoticLe_of_forall_pow_asymptoticLe (isSubexponentialSeq_const (by omega : 1 ≤ 2))
      (fun k hk ↦ ?_)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
    let W : S := ∑ j ∈ Finset.range (m + 1), a ^ (m - j) * b ^ j
    let Smid : S := ∑ i ∈ Finset.range m, a ^ (m - i) * b ^ (i + 1)
    let U : S := Smid + u * W
    have haW : (a + u) * W = a ^ (m + 1) + U := by
      have hmul : a * W = ∑ j ∈ Finset.range (m + 1), a ^ (m - j + 1) * b ^ j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ', ← mul_assoc]
      rw [add_mul, hmul, Finset.sum_range_succ']
      have hsum_eq : (∑ i ∈ Finset.range m, a ^ (m - (i + 1) + 1) * b ^ (i + 1)) = Smid :=
        Finset.sum_congr rfl fun i hi ↦ by
          have him : i < m := Finset.mem_range.mp hi; rw [show m - (i + 1) + 1 = m - i by omega]
      rw [hsum_eq, Nat.sub_zero, pow_zero, mul_one]; dsimp only [U]; ring
    have hbW : (b + u) * W = b ^ (m + 1) + U := by
      have hmul : b * W = ∑ j ∈ Finset.range (m + 1), a ^ (m - j) * b ^ (j + 1) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring
      rw [add_mul, hmul, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
      dsimp only [U, Smid]; ring
    have hU_rel : AsymptoticLe (a ^ (m + 1) + U) (b ^ (m + 1) + U) := by
      rw [← haW, ← hbW]; exact h.mul_right W
    obtain ⟨rU, hrU⟩ := IsStrassenPreorder.exists_le_natCast U
    let Mk : ℕ := max rU 1; let Ck : ℕ := Mk * K₀ ^ (m + 1)
    have hCk1 : 1 ≤ Ck := Nat.mul_pos (le_max_right rU 1) (Nat.one_le_pow (m + 1) K₀ hK₀1)
    have hU_bound : U ≤ (Ck : S) * b ^ (m + 1) := by
      have h1b : (1 : S) ≤ ((K₀ ^ (m + 1) : ℕ) : S) * b ^ (m + 1) := by
        simpa only [one_pow, mul_pow, Nat.cast_pow] using pow_le_pow_left hK₀b (m + 1)
      dsimp only [Ck]; rw [Nat.cast_mul, mul_assoc]
      exact le_trans (le_trans hrU (natCast_mono (le_max_left rU 1)))
        (by simpa only [mul_one] using mul_le_mul_left h1b (Mk : S))
    have hupp : (Ck : S) * b ^ (m + 1) + U ≤ (Ck : S) * (((2 : ℕ) : S) * b ^ (m + 1)) :=
      le_trans (add_le_add_left hU_bound _) (by rw [Nat.cast_ofNat]; ring_nf; exact le_rfl)
    have h1Ck : (1 : S) ≤ ((1 : ℕ) : S) * (Ck : S) := by
      simpa only [Nat.cast_one, one_mul] using natCast_mono hCk1
    exact AsymptoticLe.cancel_mul_left le_rfl h1Ck
      ((AsymptoticLe.of_le (self_le_add_right _ U)).trans
        ((asymptoticLe_natCast_mul_add hU_rel Ck).trans (AsymptoticLe.of_le hupp)))

end AsymptoticLe

/-! ### The asymptotic spectrum and Strassen's duality theorem -/

/-- Strassen's asymptotic spectrum `Δ(S)` of monotone semiring homomorphisms `φ : S →+* ℝ`. -/
def asymptoticSpectrum (S : Type u) [CommSemiring S] [Preorder S] : Set (S →+* ℝ) :=
  {φ : S →+* ℝ | Monotone φ}

theorem asymptoticSpectrum_def (S : Type u) [CommSemiring S] [Preorder S] :
    asymptoticSpectrum S = {φ : S →+* ℝ | Monotone φ} := by rfl

@[simp, grind =]
theorem mem_asymptoticSpectrum_iff {S : Type u} [CommSemiring S] [Preorder S] {φ : S →+* ℝ} :
    φ ∈ asymptoticSpectrum S ↔ Monotone φ := by rfl

/-- Every semiring homomorphism into `ℝ` maps a natural-number cast `(n : S)` to `(n : ℝ)`. -/
theorem apply_natCast {S : Type u} [CommSemiring S] (φ : S →+* ℝ) (n : ℕ) :
    φ (n : S) = (n : ℝ) := map_natCast φ n

private def adjoinRel {S : Type u} [CommSemiring S] (R : S → S → Prop) (y x u v : S) : Prop :=
  ∃ c : S, R (u + c * x) (v + c * y)

section SpectrumPreorderOnly

variable {S : Type u} [CommSemiring S] [Preorder S]

/-- Every element of the asymptotic spectrum respects natural-number upper bounds. -/
theorem apply_le_natCast {φ : S →+* ℝ} (hφ : φ ∈ asymptoticSpectrum S) {x : S} {n : ℕ}
    (hx : x ≤ (n : S)) : φ x ≤ (n : ℝ) := by
  simpa only [map_natCast] using (mem_asymptoticSpectrum_iff.mp hφ) hx

private structure IsGoodPreorder (R : S → S → Prop) : Prop where
  refl : ∀ x : S, R x x
  trans : ∀ {x y z : S}, R x y → R y z → R x z
  of_asymptoticLe : ∀ {x y : S}, AsymptoticLe x y → R x y
  add_compat : ∀ {x₁ y₁ x₂ y₂ : S}, R x₁ y₁ → R x₂ y₂ → R (x₁ + x₂) (y₁ + y₂)
  mul_compat : ∀ {x₁ y₁ x₂ y₂ : S}, R x₁ y₁ → R x₂ y₂ → R (x₁ * x₂) (y₁ * y₂)
  natCast_imp_le : ∀ {n m : ℕ}, R (n : S) (m : S) → n ≤ m

private lemma adjoinRel_self (R : S → S → Prop) (hR : IsGoodPreorder R) (y x : S) :
    adjoinRel R y x y x := ⟨1, by rw [one_mul, one_mul, add_comm]; exact hR.refl (x + y)⟩

private lemma adjoinRel_trans {R : S → S → Prop} (hR : IsGoodPreorder R) {y x u v w : S}
    (huv : adjoinRel R y x u v) (hvw : adjoinRel R y x v w) : adjoinRel R y x u w := by
  obtain ⟨c₁, hc₁⟩ := huv; obtain ⟨c₂, hc₂⟩ := hvw
  refine ⟨c₁ + c₂, hR.trans (y := (v + c₂ * x) + c₁ * y) ?_ ?_⟩
  · convert hR.add_compat hc₁ (hR.refl (c₂ * x)) using 1 <;> ring
  · convert hR.add_compat hc₂ (hR.refl (c₁ * y)) using 1; ring

private lemma adjoinRel_add {R : S → S → Prop} (hR : IsGoodPreorder R) {y x u₁ v₁ u₂ v₂ : S}
    (h1 : adjoinRel R y x u₁ v₁) (h2 : adjoinRel R y x u₂ v₂) :
    adjoinRel R y x (u₁ + u₂) (v₁ + v₂) :=
  let ⟨c₁, hc₁⟩ := h1; let ⟨c₂, hc₂⟩ := h2
  ⟨c₁ + c₂, by convert hR.add_compat hc₁ hc₂ using 1 <;> ring⟩

private lemma adjoinRel_mul_right {R : S → S → Prop} (hR : IsGoodPreorder R) {y x u v : S}
    (h : adjoinRel R y x u v) (w : S) : adjoinRel R y x (u * w) (v * w) :=
  let ⟨c, hc⟩ := h; ⟨c * w, by convert hR.mul_compat hc (hR.refl w) using 1 <;> ring⟩

private lemma adjoinRel_mul {R : S → S → Prop} (hR : IsGoodPreorder R) {y x u₁ v₁ u₂ v₂ : S}
    (h1 : adjoinRel R y x u₁ v₁) (h2 : adjoinRel R y x u₂ v₂) :
    adjoinRel R y x (u₁ * u₂) (v₁ * v₂) :=
  adjoinRel_trans hR (adjoinRel_mul_right hR h1 u₂)
    (by rw [mul_comm v₁ u₂, mul_comm v₁ v₂]; exact adjoinRel_mul_right hR h2 v₁)

private lemma isGoodPreorder_adjoinRel_iff {R : S → S → Prop} (hR : IsGoodPreorder R) (y x : S) :
    IsGoodPreorder (adjoinRel R y x) ↔ ∀ {n m : ℕ}, adjoinRel R y x (n : S) (m : S) → n ≤ m :=
  ⟨fun h _ _ hnm ↦ h.natCast_imp_le hnm, fun hnat ↦
    { refl := fun u ↦ ⟨0, by simpa only [zero_mul, add_zero] using hR.refl u⟩
      trans := adjoinRel_trans hR
      of_asymptoticLe := fun h ↦ ⟨0, by simpa only [zero_mul, add_zero] using hR.of_asymptoticLe h⟩
      add_compat := adjoinRel_add hR, mul_compat := adjoinRel_mul hR, natCast_imp_le := hnat }⟩

private lemma exists_maximal_isGoodPreorder {R₀ : S → S → Prop} (hR₀ : IsGoodPreorder R₀) :
    ∃ R : S → S → Prop, R₀ ≤ R ∧ Maximal IsGoodPreorder R := by
  refine zorn_le_nonempty₀ {R : S → S → Prop | IsGoodPreorder R} ?_ R₀ hR₀
  intro c hc hchain y₀ hy₀
  refine ⟨fun u v ↦ ∃ R ∈ c, R u v,
    { refl := fun x ↦ ⟨y₀, hy₀, (hc hy₀).refl x⟩
      trans := fun ⟨R₁, hR₁, h₁⟩ ⟨R₂, hR₂, h₂⟩ ↦ ?_
      of_asymptoticLe := fun h ↦ ⟨y₀, hy₀, (hc hy₀).of_asymptoticLe h⟩
      add_compat := fun ⟨R₁, hR₁, h₁⟩ ⟨R₂, hR₂, h₂⟩ ↦ ?_
      mul_compat := fun ⟨R₁, hR₁, h₁⟩ ⟨R₂, hR₂, h₂⟩ ↦ ?_
      natCast_imp_le := fun ⟨R, hRc, hnm⟩ ↦ (hc hRc).natCast_imp_le hnm },
    fun z hz _ _ huv ↦ ⟨z, hz, huv⟩⟩
  · exact (hchain.total hR₁ hR₂).elim (fun hle ↦ ⟨R₂, hR₂, (hc hR₂).trans (hle _ _ h₁) h₂⟩)
      (fun hle ↦ ⟨R₁, hR₁, (hc hR₁).trans h₁ (hle _ _ h₂)⟩)
  · exact (hchain.total hR₁ hR₂).elim (fun hle ↦ ⟨R₂, hR₂, (hc hR₂).add_compat (hle _ _ h₁) h₂⟩)
      (fun hle ↦ ⟨R₁, hR₁, (hc hR₁).add_compat h₁ (hle _ _ h₂)⟩)
  · exact (hchain.total hR₁ hR₂).elim (fun hle ↦ ⟨R₂, hR₂, (hc hR₂).mul_compat (hle _ _ h₁) h₂⟩)
      (fun hle ↦ ⟨R₁, hR₁, (hc hR₁).mul_compat h₁ (hle _ _ h₂)⟩)

private def cutSet (R : S → S → Prop) (x : S) : Set ℝ :=
  {r : ℝ | ∃ p q : ℕ, 1 ≤ q ∧ R (p : S) ((q : S) * x) ∧ r = (p : ℝ) / (q : ℝ)}

private noncomputable def cutVal (R : S → S → Prop) (x : S) : ℝ := sSup (cutSet R x)

private lemma cutSet_mem_le_of_upper {R : S → S → Prop} (hR : IsGoodPreorder R) {x : S} {m q : ℕ}
    (hq : 1 ≤ q) (h : R ((q : S) * x) (m : S)) {r : ℝ} (hr : r ∈ cutSet R x) :
    r ≤ (m : ℝ) / (q : ℝ) := by
  obtain ⟨p', q', hq', hp', rfl⟩ := hr
  have hl : R ((q * p' : ℕ) : S) (((q * q' : ℕ) : S) * x) := by
    simpa only [Nat.cast_mul, mul_assoc] using hR.mul_compat (hR.refl (q : S)) hp'
  have hr' : R (((q * q' : ℕ) : S) * x) ((q' * m : ℕ) : S) := by
    convert hR.mul_compat (hR.refl (q' : S)) h using 1 <;> · push_cast; ring
  have hreal : (q : ℝ) * (p' : ℝ) ≤ (q' : ℝ) * (m : ℝ) := by
    exact_mod_cast hR.natCast_imp_le (hR.trans hl hr')
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hq') (Nat.cast_pos.mpr hq)]; linarith

/-- The abstract integer rank of `x : S`: the least `r : ℕ` with `x ≤ (r : S)`. -/
noncomputable def abstractRank (x : S) : ℕ := sInf {r : ℕ | x ≤ (r : S)}

theorem abstractRank_def (x : S) : abstractRank x = sInf {r : ℕ | x ≤ (r : S)} := by rfl

/-- Strassen's regularized asymptotic rank `inf_{n ≥ 1} (abstractRank (x ^ n)) ^ (1 / n)`. -/
noncomputable def asymptoticRank (x : S) : ℝ :=
  sInf ((fun n : ℕ ↦
    (abstractRank (x ^ (n + 1)) : ℝ) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))) '' Set.univ)

theorem asymptoticRank_def (x : S) : asymptoticRank x = sInf ((fun n : ℕ ↦
    (abstractRank (x ^ (n + 1)) : ℝ) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))) '' Set.univ) := by rfl

private lemma asymptoticRank_bddBelow (x : S) : BddBelow ((fun n : ℕ ↦
    (abstractRank (x ^ (n + 1)) : ℝ) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))) '' Set.univ) :=
  ⟨0, by rintro _ ⟨_, _, rfl⟩; positivity⟩

private lemma asymptoticRank_le_term (x : S) (n : ℕ) :
    asymptoticRank x ≤ (abstractRank (x ^ (n + 1)) : ℝ) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
  csInf_le (asymptoticRank_bddBelow x) ⟨n, trivial, rfl⟩

end SpectrumPreorderOnly

section SpectrumDuality

variable {S : Type u} [CommSemiring S] [Preorder S] [IsStrassenPreorder S]

/-- Every element of the asymptotic spectrum takes nonnegative values on `S`. -/
theorem apply_nonneg {φ : S →+* ℝ} (hφ : φ ∈ asymptoticSpectrum S) (x : S) : 0 ≤ φ x := by
  simpa only [map_zero] using (mem_asymptoticSpectrum_iff.mp hφ) (IsStrassenPreorder.zero_le x)

/-- Every element of the asymptotic spectrum is monotone with respect to the asymptotic preorder. -/
theorem apply_le_of_asymptoticLe {φ : S →+* ℝ} (hφ : φ ∈ asymptoticSpectrum S) {a b : S}
    (hab : AsymptoticLe a b) : φ a ≤ φ b := by
  obtain ⟨f, hf, hfab⟩ := hab
  refine le_of_pow_le_subexp (apply_nonneg hφ a) (apply_nonneg hφ b) hf fun n hn ↦ ?_
  simpa only [map_pow, map_mul, map_natCast] using (mem_asymptoticSpectrum_iff.mp hφ) (hfab n hn)

/-- Every element of the asymptotic spectrum is strictly positive on elements not `≤ 0`. -/
theorem pos_of_not_le_zero {φ : S →+* ℝ} (hφ : φ ∈ asymptoticSpectrum S) {x : S}
    (hx : ¬ x ≤ 0) : 0 < φ x := by
  obtain ⟨k, hk1, hkx⟩ := (IsStrassenPreorder.le_zero_or_exists_one_le x).resolve_left hx
  have h1 : (1 : ℝ) ≤ (k : ℝ) * φ x := by
    simpa only [map_one, map_mul, map_natCast] using (mem_asymptoticSpectrum_iff.mp hφ) hkx
  exact pos_of_mul_pos_right (lt_of_lt_of_le one_pos h1) (Nat.cast_pos.mpr hk1).le

private lemma IsGoodPreorder.of_le {R : S → S → Prop} (hR : IsGoodPreorder R) {x y : S}
    (h : x ≤ y) : R x y := hR.of_asymptoticLe (AsymptoticLe.of_le h)

private lemma isGoodPreorder_asymptoticLe : IsGoodPreorder (AsymptoticLe (S := S)) :=
  { refl := AsymptoticLe.refl, trans := AsymptoticLe.trans, of_asymptoticLe := id
    add_compat := AsymptoticLe.add, mul_compat := AsymptoticLe.mul
    natCast_imp_le := asymptoticLe_natCast_iff.mp }

private lemma IsGoodPreorder.natCast_cancel_add {R : S → S → Prop} (hR : IsGoodPreorder R)
    {n m : ℕ} {u : S} (h : R ((n : S) + u) ((m : S) + u)) : n ≤ m := by
  by_contra hlt; push Not at hlt
  have hm1 : R (((m + 1 : ℕ) : S) + u) ((m : S) + u) :=
    hR.trans (hR.of_le (IsStrassenPreorder.add_le_add_right _ _ u (natCast_mono hlt))) h
  have hind : ∀ L : ℕ, R (((m + L : ℕ) : S) + u) ((m : S) + u) := fun L ↦ by
    induction L with
    | zero => simpa only [Nat.add_zero] using hR.refl ((m : S) + u)
    | succ L ih =>
        refine hR.trans (y := ((m + 1 : ℕ) : S) + u) ?_ hm1
        convert hR.add_compat (hR.refl 1) ih using 1 <;> · push_cast; ring
  obtain ⟨ru, hru⟩ := IsStrassenPreorder.exists_le_natCast u
  have hupp : (m : S) + u ≤ ((m + ru : ℕ) : S) := by
    rw [Nat.cast_add]; exact add_le_add_left hru (m : S)
  have hle := hR.natCast_imp_le (hR.trans (hR.of_le (self_le_add_right _ u))
    (hR.trans (hind (ru + 1)) (hR.of_le hupp)))
  omega

private lemma maximal_cancel_add_right {R : S → S → Prop} (hR : Maximal IsGoodPreorder R)
    {a b u : S} (h : R (a + u) (b + u)) : R a b := by
  let R' : S → S → Prop := fun x y ↦ ∃ w : S, R (x + w) (y + w)
  have hRR' : R ≤ R' := fun x y hxy ↦ ⟨0, by simpa only [add_zero] using hxy⟩
  have hmul_right : ∀ {x y : S}, R' x y → ∀ z : S, R' (x * z) (y * z) := by
    rintro x y ⟨w, hw⟩ z
    exact ⟨w * z, by simpa only [add_mul] using hR.1.mul_compat hw (hR.1.refl z)⟩
  have htrans : ∀ {x y z : S}, R' x y → R' y z → R' x z := by
    rintro x y z ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
    refine ⟨w₁ + w₂, hR.1.trans (y := y + (w₁ + w₂)) ?_ ?_⟩
    · simpa only [add_assoc] using hR.1.add_compat hw₁ (hR.1.refl w₂)
    · convert hR.1.add_compat hw₂ (hR.1.refl w₁) using 1 <;> ring
  have hR'_good : IsGoodPreorder R' :=
    { refl := fun x ↦ hRR' x x (hR.1.refl x), trans := htrans
      of_asymptoticLe := fun hxy ↦ hRR' _ _ (hR.1.of_asymptoticLe hxy)
      add_compat := fun ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦
        ⟨w₁ + w₂, by convert hR.1.add_compat hw₁ hw₂ using 1 <;> ring⟩
      mul_compat := fun {x₁ y₁ x₂ y₂} h₁ h₂ ↦ htrans (hmul_right h₁ x₂)
        (by rw [mul_comm y₁ x₂, mul_comm y₁ y₂]; exact hmul_right h₂ y₁)
      natCast_imp_le := fun ⟨_, hw⟩ ↦ hR.1.natCast_cancel_add hw }
  exact hR.2 hR'_good hRR' a b ⟨u, h⟩

private lemma maximal_one_add_of_not_rel {R : S → S → Prop} (hR : Maximal IsGoodPreorder R)
    {x y : S} (hyx : ¬ R y x) : ∃ c : S, R (1 + c * x) (c * y) := by
  have hle_adj : R ≤ adjoinRel R y x := fun _ _ huv ↦
    ⟨0, by simpa only [zero_mul, add_zero] using huv⟩
  have hnot : ¬ IsGoodPreorder (adjoinRel R y x) := fun hg ↦
    hyx (hR.2 hg hle_adj y x (adjoinRel_self R hR.1 y x))
  rw [isGoodPreorder_adjoinRel_iff hR.1] at hnot; push Not at hnot
  obtain ⟨n, m, ⟨c, hc⟩, hmn⟩ := hnot
  refine ⟨c, maximal_cancel_add_right hR (u := (m : S)) ?_⟩
  have hle : (1 + c * x) + (m : S) ≤ (n : S) + c * x :=
    (by push_cast; ring : (1 + c * x) + (m : S) = ((m + 1 : ℕ) : S) + c * x) ▸
      IsStrassenPreorder.add_le_add_right _ _ _ (natCast_mono hmn)
  exact hR.1.trans (hR.1.of_le hle) (add_comm (m : S) (c * y) ▸ hc)

private lemma maximal_total {R : S → S → Prop} (hR : Maximal IsGoodPreorder R) (x y : S) :
    R x y ∨ R y x := by
  by_contra hnot; push Not at hnot
  obtain ⟨c₁, hA⟩ := maximal_one_add_of_not_rel hR hnot.2
  obtain ⟨c₂, hB⟩ := maximal_one_add_of_not_rel hR hnot.1
  have h1 : R ((c₁ + c₂) + c₁ * c₂ * x) (c₁ + c₁ * c₂ * y) := by
    convert hR.1.add_compat (hR.1.refl c₁) (hR.1.mul_compat (hR.1.refl c₂) hA) using 1 <;> ring
  have h2 : R (c₁ + c₁ * c₂ * y) (0 + c₁ * c₂ * x) := by
    convert hR.1.mul_compat (hR.1.refl c₁) hB using 1 <;> ring
  have hc12_zero : R (c₁ + c₂) 0 := maximal_cancel_add_right hR (hR.1.trans h1 h2)
  have hc1y_zero : R (c₁ * y) 0 := by
    simpa only [zero_mul] using
      hR.1.mul_compat (hR.1.trans (hR.1.of_le (self_le_add_right c₁ c₂)) hc12_zero) (hR.1.refl y)
  have h10 : R ((1 : ℕ) : S) ((0 : ℕ) : S) := by
    simpa only [Nat.cast_one, Nat.cast_zero] using
      hR.1.trans (hR.1.of_le (self_le_add_right 1 (c₁ * x))) (hR.1.trans hA hc1y_zero)
  exact Nat.not_succ_le_zero 0 (hR.1.natCast_imp_le h10)

private lemma cutSet_nonempty {R : S → S → Prop} (hR : IsGoodPreorder R) (x : S) :
    (cutSet R x).Nonempty :=
  ⟨0, ⟨0, 1, le_rfl, by simpa using hR.of_le (IsStrassenPreorder.zero_le x), by norm_num⟩⟩

private lemma cutVal_le_of_upper {R : S → S → Prop} (hR : IsGoodPreorder R) {x : S} {m q : ℕ}
    (hq : 1 ≤ q) (h : R ((q : S) * x) (m : S)) : cutVal R x ≤ (m : ℝ) / (q : ℝ) :=
  csSup_le (cutSet_nonempty hR x) fun _ hr ↦ cutSet_mem_le_of_upper hR hq h hr

private lemma cutSet_bddAbove {R : S → S → Prop} (hR : IsGoodPreorder R) (x : S) :
    BddAbove (cutSet R x) := by
  obtain ⟨rx, hrx⟩ := IsStrassenPreorder.exists_le_natCast x
  refine ⟨(rx : ℝ) / ((1 : ℕ) : ℝ), fun _ hr ↦ cutSet_mem_le_of_upper hR le_rfl ?_ hr⟩
  simpa only [Nat.cast_one, one_mul] using hR.of_le hrx

private lemma le_cutVal_of_lower {R : S → S → Prop} (hR : IsGoodPreorder R) {x : S} {p q : ℕ}
    (hq : 1 ≤ q) (h : R (p : S) ((q : S) * x)) : (p : ℝ) / (q : ℝ) ≤ cutVal R x :=
  le_csSup (cutSet_bddAbove hR x) ⟨p, q, hq, h, rfl⟩

private lemma cutVal_natCast {R : S → S → Prop} (hR : IsGoodPreorder R) (n : ℕ) :
    cutVal R (n : S) = (n : ℝ) := by
  have h1 : R (((1 : ℕ) : S) * (n : S)) (n : S) := by simpa using hR.refl (n : S)
  have h2 : R (n : S) (((1 : ℕ) : S) * (n : S)) := by simpa using hR.refl (n : S)
  exact le_antisymm (by simpa only [Nat.cast_one, div_one] using cutVal_le_of_upper hR le_rfl h1)
    (by simpa only [Nat.cast_one, div_one] using le_cutVal_of_lower hR le_rfl h2)

private lemma exists_cut_sandwich {R : S → S → Prop} (hR : Maximal IsGoodPreorder R)
    (x : S) (q : ℕ) : ∃ p : ℕ, R (p : S) ((q : S) * x) ∧ R ((q : S) * x) ((p + 1 : ℕ) : S) := by
  classical
  have hex : ∃ m : ℕ, ¬ R (m : S) ((q : S) * x) := by
    obtain ⟨rx, hrx⟩ := IsStrassenPreorder.exists_le_natCast x
    refine ⟨q * rx + 1, fun hbad ↦ Nat.not_succ_le_self (q * rx)
      (hR.1.natCast_imp_le (hR.1.trans hbad ?_))⟩
    rw [Nat.cast_mul]; exact hR.1.of_le (mul_le_mul_left hrx (q : S))
  let m := Nat.find hex; have hm_spec : ¬ R (m : S) ((q : S) * x) := Nat.find_spec hex
  have hm_ne : m ≠ 0 := fun hm0 ↦ hm_spec <| by
    rw [hm0, Nat.cast_zero]; exact hR.1.of_le (IsStrassenPreorder.zero_le ((q : S) * x))
  obtain ⟨p, hp_eq⟩ : ∃ p, m = p + 1 := Nat.exists_eq_succ_of_ne_zero hm_ne
  exact ⟨p, of_not_not (Nat.find_min hex (by omega : p < m)),
    hp_eq ▸ (maximal_total hR (m : S) ((q : S) * x)).resolve_left hm_spec⟩

private lemma exists_cut_seq_tendsto {R : S → S → Prop} (hR : Maximal IsGoodPreorder R) (z : S) :
    ∃ p : ℕ → ℕ, (∀ n, R (p n : S) (((n + 1 : ℕ) : S) * z)) ∧
      (∀ n, R (((n + 1 : ℕ) : S) * z) ((p n + 1 : ℕ) : S)) ∧
      Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ) / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds (cutVal R z)) ∧
      Filter.Tendsto (fun n : ℕ ↦ ((p n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))
        Filter.atTop (nhds (cutVal R z)) := by
  choose p hp_l hp_u using fun n : ℕ ↦ exists_cut_sandwich hR z (n + 1)
  have h1lim : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
    (tendsto_one_div_natCast_atTop.comp (Filter.tendsto_add_atTop_nat 1)).congr fun _ ↦ rfl
  have hpl : Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ) / ((n + 1 : ℕ) : ℝ))
      Filter.atTop (nhds (cutVal R z)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using tendsto_const_nhds.sub h1lim) tendsto_const_nhds ?_ ?_
    · filter_upwards with n
      have hu := cutVal_le_of_upper hR.1 (Nat.succ_pos n) (hp_u n)
      rw [Nat.cast_add, Nat.cast_one, add_div] at hu; linarith
    · filter_upwards with n; exact le_cutVal_of_lower hR.1 (Nat.succ_pos n) (hp_l n)
  have hsum : Filter.Tendsto
      (fun n : ℕ ↦ (p n : ℝ) / ((n + 1 : ℕ) : ℝ) + (1 : ℝ) / ((n + 1 : ℕ) : ℝ))
      Filter.atTop (nhds (cutVal R z)) := by simpa only [add_zero] using hpl.add h1lim
  exact ⟨p, hp_l, hp_u, hpl, hsum.congr fun _ ↦ by push_cast; ring⟩

private noncomputable def spectralOfMaximal {R : S → S → Prop}
    (hR : Maximal IsGoodPreorder R) : S →+* ℝ where
  toFun := cutVal R
  map_zero' := by simpa only [Nat.cast_zero] using cutVal_natCast hR.1 0
  map_one' := by simpa only [Nat.cast_one] using cutVal_natCast hR.1 1
  map_add' x y := by
    obtain ⟨px, hpx_l, hpx_u, hpx_lim, hpx1_lim⟩ := exists_cut_seq_tendsto hR x
    obtain ⟨py, hpy_l, hpy_u, hpy_lim, hpy1_lim⟩ := exists_cut_seq_tendsto hR y
    refine le_antisymm (ge_of_tendsto' (hpx1_lim.add hpy1_lim) fun n ↦ ?_)
      (le_of_tendsto' (hpx_lim.add hpy_lim) fun n ↦ ?_)
    · have hsum_u : R (((n + 1 : ℕ) : S) * (x + y)) (((px n + 1) + (py n + 1) : ℕ) : S) := by
        rw [mul_add, Nat.cast_add (px n + 1) (py n + 1)]; exact hR.1.add_compat (hpx_u n) (hpy_u n)
      have hub := cutVal_le_of_upper hR.1 (Nat.succ_pos n) hsum_u
      rwa [Nat.cast_add, add_div] at hub
    · have hsum_l : R ((px n + py n : ℕ) : S) (((n + 1 : ℕ) : S) * (x + y)) := by
        rw [Nat.cast_add (px n) (py n), mul_add]; exact hR.1.add_compat (hpx_l n) (hpy_l n)
      have hlb := le_cutVal_of_lower hR.1 (Nat.succ_pos n) hsum_l
      rwa [Nat.cast_add, add_div] at hlb
  map_mul' x y := by
    obtain ⟨px, hpx_l, hpx_u, hpx_lim, hpx1_lim⟩ := exists_cut_seq_tendsto hR x
    obtain ⟨py, hpy_l, hpy_u, hpy_lim, hpy1_lim⟩ := exists_cut_seq_tendsto hR y
    refine le_antisymm (ge_of_tendsto' (hpx1_lim.mul hpy1_lim) fun n ↦ ?_)
      (le_of_tendsto' (hpx_lim.mul hpy_lim) fun n ↦ ?_)
    · have hprod_u : R ((((n + 1) * (n + 1) : ℕ) : S) * (x * y))
          (((px n + 1) * (py n + 1) : ℕ) : S) := by
        convert hR.1.mul_compat (hpx_u n) (hpy_u n) using 1 <;> · push_cast; ring
      have hub := cutVal_le_of_upper hR.1 (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)) hprod_u
      rwa [Nat.cast_mul, Nat.cast_mul, ← div_mul_div_comm] at hub
    · have hprod_l : R ((px n * py n : ℕ) : S) ((((n + 1) * (n + 1) : ℕ) : S) * (x * y)) := by
        convert hR.1.mul_compat (hpx_l n) (hpy_l n) using 1 <;> · push_cast; ring
      have hlb := le_cutVal_of_lower hR.1 (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)) hprod_l
      rwa [Nat.cast_mul, Nat.cast_mul, ← div_mul_div_comm] at hlb

private lemma spectralOfMaximal_mono_rel {R : S → S → Prop} (hR : Maximal IsGoodPreorder R)
    {x y : S} (hxy : R x y) : spectralOfMaximal hR x ≤ spectralOfMaximal hR y :=
  csSup_le_csSup (cutSet_bddAbove hR.1 y) (cutSet_nonempty hR.1 x) fun _ ⟨p, q, hq, hp, hr⟩ ↦
    ⟨p, q, hq, hR.1.trans hp (hR.1.mul_compat (hR.1.refl (q : S)) hxy), hr⟩

private lemma spectralOfMaximal_mem {R : S → S → Prop} (hR : Maximal IsGoodPreorder R) :
    spectralOfMaximal hR ∈ asymptoticSpectrum S :=
  mem_asymptoticSpectrum_iff.mpr fun _ _ hxy ↦ spectralOfMaximal_mono_rel hR (hR.1.of_le hxy)

/-- The asymptotic spectrum of every Strassen preordered semiring is nonempty. -/
theorem asymptoticSpectrum_nonempty : (asymptoticSpectrum S).Nonempty :=
  let ⟨_, _, hR⟩ := exists_maximal_isGoodPreorder (S := S) isGoodPreorder_asymptoticLe
  ⟨spectralOfMaximal hR, spectralOfMaximal_mem hR⟩

/-- Strassen's asymptotic spectrum duality theorem: `a ≲ b` holds if and only if `φ a ≤ φ b`
for every `φ ∈ asymptoticSpectrum S`. -/
theorem asymptoticLe_iff_forall_asymptoticSpectrum {a b : S} :
    AsymptoticLe a b ↔ ∀ φ ∈ asymptoticSpectrum S, φ a ≤ φ b := by
  refine ⟨fun hab φ hφ ↦ apply_le_of_asymptoticLe hφ hab, fun hspec ↦ ?_⟩
  by_cases hb0 : b ≤ 0
  · obtain ⟨φ₀, hφ₀⟩ := asymptoticSpectrum_nonempty (S := S)
    have ha0 : a ≤ 0 := by
      by_contra ha
      exact not_le_of_gt (pos_of_not_le_zero hφ₀ ha) (le_trans (hspec φ₀ hφ₀)
        (by simpa only [map_zero] using (mem_asymptoticSpectrum_iff.mp hφ₀) hb0))
    exact AsymptoticLe.of_le (le_trans ha0 (IsStrassenPreorder.zero_le b))
  · by_contra hnot
    obtain ⟨m, _, hm_not⟩ : ∃ m : ℕ, 1 ≤ m ∧ ¬ AsymptoticLe (a ^ m) (((2 : ℕ) : S) * b ^ m) := by
      by_contra hall; push Not at hall
      exact hnot (asymptoticLe_of_forall_pow_asymptoticLe
        (isSubexponentialSeq_const (by omega : 1 ≤ 2)) hall)
    let X : S := a ^ m; let Y : S := ((2 : ℕ) : S) * b ^ m
    by_cases hadj : IsGoodPreorder (adjoinRel AsymptoticLe Y X)
    · obtain ⟨R, hleR, hR⟩ := exists_maximal_isGoodPreorder hadj
      let φ := spectralOfMaximal hR; have hφ := spectralOfMaximal_mem hR
      have hφYX : φ Y ≤ φ X := spectralOfMaximal_mono_rel hR
        (hleR Y X (adjoinRel_self AsymptoticLe isGoodPreorder_asymptoticLe Y X))
      have hφbm_pos : 0 < (φ b) ^ m := pow_pos (pos_of_not_le_zero hφ hb0) m
      have hφX_le : φ X ≤ (φ b) ^ m := by
        dsimp only [X]; rw [map_pow]; exact pow_le_pow_left₀ (apply_nonneg hφ a) (hspec φ hφ) m
      have hφY_eq : φ Y = 2 * (φ b) ^ m := by
        dsimp only [Y]; rw [map_mul, map_natCast, map_pow]; norm_num
      linarith
    · rw [isGoodPreorder_adjoinRel_iff isGoodPreorder_asymptoticLe] at hadj; push Not at hadj
      obtain ⟨n₁, n₂, ⟨c, hc⟩, hn₂n₁⟩ := hadj
      have hle : (1 + c * X) + (n₂ : S) ≤ (n₁ : S) + c * X :=
        (by push_cast; ring : (1 + c * X) + (n₂ : S) = ((n₂ + 1 : ℕ) : S) + c * X) ▸
          IsStrassenPreorder.add_le_add_right _ _ _ (natCast_mono hn₂n₁)
      have h1 : AsymptoticLe (1 + c * X) (c * Y) := AsymptoticLe.cancel_add_right
        ((AsymptoticLe.of_le hle).trans (add_comm (n₂ : S) (c * Y) ▸ hc))
      have hind : ∀ N : ℕ, AsymptoticLe (X ^ N + c * X ^ (N + 1)) (c * Y ^ (N + 1)) := fun N ↦ by
        induction N with
        | zero => simpa only [pow_zero, zero_add, pow_one] using h1
        | succ N ih =>
            have hstep1 : AsymptoticLe (X ^ (N + 1) + c * X ^ (N + 2))
                ((c * X ^ (N + 1)) * Y) := by
              convert h1.mul_right (X ^ (N + 1)) using 1; · rw [pow_succ X (N + 1)]; ring
              ring
            have hstep2 : (c * X ^ (N + 1)) * Y ≤ (X ^ N + c * X ^ (N + 1)) * Y :=
              IsStrassenPreorder.mul_le_mul_right _ _ Y
                (add_comm (c * X ^ (N + 1)) (X ^ N) ▸ self_le_add_right (c * X ^ (N + 1)) (X ^ N))
            have hstep3 : AsymptoticLe ((X ^ N + c * X ^ (N + 1)) * Y) (c * Y ^ (N + 2)) := by
              simpa only [pow_succ Y (N + 1), mul_assoc] using ih.mul_right Y
            exact hstep1.trans ((AsymptoticLe.of_le hstep2).trans hstep3)
      obtain ⟨rM, hrM⟩ := IsStrassenPreorder.exists_le_natCast (c * Y)
      have hcYM : c * Y ≤ ((max rM 1 : ℕ) : S) := le_trans hrM (natCast_mono (le_max_left rM 1))
      refine hm_not (asymptoticLe_of_forall_pow_asymptoticLe
        (isSubexponentialSeq_const (le_max_right rM 1)) fun N _ ↦ ?_)
      have hupp : c * Y ^ (N + 1) ≤ ((max rM 1 : ℕ) : S) * Y ^ N := by
        rw [pow_succ', ← mul_assoc]; exact IsStrassenPreorder.mul_le_mul_right _ _ _ hcYM
      exact (AsymptoticLe.of_le (self_le_add_right (X ^ N) _)).trans
        ((hind N).trans (AsymptoticLe.of_le hupp))

/-! ### Compactness of the asymptotic spectrum and attainment of continuous functionals -/

/-- The evaluation image of `asymptoticSpectrum S` inside the product space `S → ℝ` is compact. -/
theorem isCompact_image_asymptoticSpectrum :
    IsCompact ((fun φ : S →+* ℝ ↦ (φ : S → ℝ)) '' asymptoticSpectrum S) := by
  classical
  choose r hr using IsStrassenPreorder.exists_le_natCast (S := S)
  let K : Set (S → ℝ) := {f : S → ℝ | ∀ x : S, f x ∈ Set.Icc 0 (r x : ℝ)}
  let C : Set (S → ℝ) :=
    {f : S → ℝ | f 0 = 0 ∧ f 1 = 1 ∧ (∀ x y : S, f (x + y) = f x + f y) ∧
      (∀ x y : S, f (x * y) = f x * f y) ∧ Monotone f}
  have hC_eq : ((fun φ : S →+* ℝ ↦ (φ : S → ℝ)) '' asymptoticSpectrum S) = C := by
    ext f
    refine ⟨fun ⟨φ, hφ, hfeq⟩ ↦ hfeq ▸ ⟨φ.map_zero, φ.map_one, φ.map_add, φ.map_mul,
        mem_asymptoticSpectrum_iff.mp hφ⟩, fun ⟨hf0, hf1, hfadd, hfmul, hfmono⟩ ↦
      ⟨{ toFun := f, map_zero' := hf0, map_one' := hf1, map_add' := hfadd, map_mul' := hfmul },
        mem_asymptoticSpectrum_iff.mpr hfmono, rfl⟩⟩
  have hCK : C ⊆ K := fun f hf x ↦ by
    rw [← hC_eq] at hf; obtain ⟨φ, hφ, rfl⟩ := hf
    exact ⟨apply_nonneg hφ x, apply_le_natCast hφ (hr x)⟩
  have h1 : IsClosed {f : S → ℝ | f 0 = 0} := isClosed_eq (continuous_apply 0) continuous_const
  have h2 : IsClosed {f : S → ℝ | f 1 = 1} := isClosed_eq (continuous_apply 1) continuous_const
  have hadd : {f : S → ℝ | ∀ x y : S, f (x + y) = f x + f y} =
      ⋂ (x : S) (y : S), {f : S → ℝ | f (x + y) = f x + f y} := by
    ext; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  have h3 : IsClosed {f : S → ℝ | ∀ x y : S, f (x + y) = f x + f y} := hadd ▸
    isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_eq (continuous_apply (x + y)) ((continuous_apply x).add (continuous_apply y))
  have hmul : {f : S → ℝ | ∀ x y : S, f (x * y) = f x * f y} =
      ⋂ (x : S) (y : S), {f : S → ℝ | f (x * y) = f x * f y} := by
    ext; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  have h4 : IsClosed {f : S → ℝ | ∀ x y : S, f (x * y) = f x * f y} := hmul ▸
    isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_eq (continuous_apply (x * y)) ((continuous_apply x).mul (continuous_apply y))
  have hmon : {f : S → ℝ | Monotone f} =
      ⋂ (x : S) (y : S) (_ : x ≤ y), {f : S → ℝ | f x ≤ f y} := by
    ext; simp only [Monotone, Set.mem_ofPred_eq, Set.mem_iInter]
  have h5 : IsClosed {f : S → ℝ | Monotone f} := hmon ▸
    isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply x) (continuous_apply y)
  rw [hC_eq]
  exact (isCompact_pi_infinite fun _ ↦ isCompact_Icc).of_isClosed_subset
    (h1.inter (h2.inter (h3.inter (h4.inter h5)))) hCK

/-- Every continuous functional on `S → ℝ` has compact image over `asymptoticSpectrum S`. -/
theorem isCompact_continuous_image_asymptoticSpectrum {α : Type*} [TopologicalSpace α]
    {F : (S → ℝ) → α} (hF : Continuous F) :
    IsCompact ((fun φ : S →+* ℝ ↦ F φ) '' asymptoticSpectrum S) := by
  rw [← Set.image_image F (fun φ : S →+* ℝ ↦ (φ : S → ℝ)) (asymptoticSpectrum S)]
  exact isCompact_image_asymptoticSpectrum.image hF

/-- Every continuous real-valued functional on `S → ℝ` attains its maximum on
`asymptoticSpectrum S`. -/
theorem exists_mem_asymptoticSpectrum_isGreatest_of_continuous {F : (S → ℝ) → ℝ}
    (hF : Continuous F) : ∃ φ ∈ asymptoticSpectrum S,
      IsGreatest ((fun ψ : S →+* ℝ ↦ F ψ) '' asymptoticSpectrum S) (F φ) := by
  obtain ⟨_, hy⟩ := (isCompact_continuous_image_asymptoticSpectrum (S := S) hF).exists_isGreatest
    ((asymptoticSpectrum_nonempty (S := S)).image _)
  obtain ⟨φ, hφ, rfl⟩ := hy.1; exact ⟨φ, hφ, hy⟩

/-! ### Abstract integer rank and Strassen's asymptotic rank formula -/

/-- Every element is bounded above by the cast of its abstract rank. -/
theorem le_natCast_abstractRank (x : S) : x ≤ (abstractRank x : S) :=
  Nat.sInf_mem (s := {r : ℕ | x ≤ (r : S)}) (IsStrassenPreorder.exists_le_natCast x)

/-- `abstractRank x ≤ r` if and only if `x ≤ (r : S)`. -/
@[simp, grind =]
theorem abstractRank_le_iff {x : S} {r : ℕ} : abstractRank x ≤ r ↔ x ≤ (r : S) :=
  ⟨fun h ↦ le_trans (le_natCast_abstractRank x) (natCast_mono h), fun h ↦ Nat.sInf_le h⟩

@[simp]
theorem abstractRank_natCast (n : ℕ) : abstractRank (n : S) = n :=
  le_antisymm (abstractRank_le_iff.mpr le_rfl)
    ((IsStrassenPreorder.natCast_le_iff _ _).mp (le_natCast_abstractRank (n : S)))

/-- Abstract rank is submultiplicative on products. -/
theorem abstractRank_mul_le (x y : S) :
    abstractRank (x * y) ≤ abstractRank x * abstractRank y := by
  rw [abstractRank_le_iff, Nat.cast_mul]
  exact mul_le_mul (le_natCast_abstractRank x) (le_natCast_abstractRank y)

private lemma apply_le_asymptoticRank {φ : S →+* ℝ} (hφ : φ ∈ asymptoticSpectrum S) (x : S) :
    φ x ≤ asymptoticRank x := by
  refine le_csInf (Set.univ_nonempty.image _) ?_; rintro _ ⟨n, _, rfl⟩
  have hpow : (φ x) ^ (n + 1) ≤ (abstractRank (x ^ (n + 1)) : ℝ) := by
    simpa only [map_pow] using apply_le_natCast hφ (le_natCast_abstractRank (x ^ (n + 1)))
  have hrpow := Real.rpow_le_rpow (pow_nonneg (apply_nonneg hφ x) _) hpow
    (by positivity : (0 : ℝ) ≤ (1 : ℝ) / ((n + 1 : ℕ) : ℝ))
  rwa [rpow_natCast_mul_one_div (apply_nonneg hφ x) (Nat.succ_pos n)] at hrpow

/-- Whenever `x ≤ 0`, the asymptotic rank of `x` vanishes. -/
theorem asymptoticRank_eq_zero_of_le_zero {x : S} (hx : x ≤ 0) : asymptoticRank x = 0 := by
  obtain ⟨φ, hφ⟩ := asymptoticSpectrum_nonempty (S := S)
  refine le_antisymm ?_ (le_trans (apply_nonneg hφ x) (apply_le_asymptoticRank hφ x))
  have ht := asymptoticRank_le_term x 0
  have hrk0 : abstractRank (x ^ (0 + 1)) = 0 := Nat.eq_zero_of_le_zero
    (abstractRank_le_iff.mpr (by simpa only [zero_add, pow_one, Nat.cast_zero] using hx))
  rwa [hrk0, Nat.cast_zero, Real.zero_rpow (by norm_num)] at ht

private lemma asymptoticRank_le_floor_pow_succ_rpow {x : S} {φ₀ : S →+* ℝ}
    (hmax : ∀ ψ ∈ asymptoticSpectrum S, ψ x ≤ φ₀ x) {k : ℕ} (hk : 1 ≤ k) :
    asymptoticRank x ≤ ((⌊(φ₀ x) ^ k⌋₊ + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
  let p : ℕ := ⌊(φ₀ x) ^ k⌋₊ + 1
  have hxk_le_p : AsymptoticLe (x ^ k) (p : S) := by
    rw [asymptoticLe_iff_forall_asymptoticSpectrum]; intro ψ hψ
    have hψk : (ψ x) ^ k ≤ (p : ℝ) := by
      dsimp only [p]; push_cast
      exact le_trans (pow_le_pow_left₀ (apply_nonneg hψ x) (hmax ψ hψ) k)
        (Nat.lt_floor_add_one ((φ₀ x) ^ k)).le
    simpa only [map_pow, map_natCast] using hψk
  obtain ⟨f, hf, hfk⟩ := hxk_le_p
  let f' : ℕ → ℕ := fun m ↦ max (f m) 1
  have hflim : Filter.Tendsto
      (fun m : ℕ ↦ ((f' (m + 1) : ℝ) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))) ^ ((1 : ℝ) / (k : ℝ)) *
        (p : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
      Filter.atTop (nhds ((p : ℝ) ^ ((1 : ℝ) / (k : ℝ)))) := by
    have h2 := (tendsto_subexp_rpow_one_div hf.max_one k).comp (Filter.tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, one_mul] using h2.mul tendsto_const_nhds
  refine ge_of_tendsto' hflim fun m ↦ ?_
  let M := m + 1; have hM1 : 1 ≤ M := Nat.succ_pos m
  obtain ⟨N, hN⟩ : ∃ N, k * M = N + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp (Nat.mul_pos hk hM1))
  have hxpow : x ^ (N + 1) ≤ ((f' M * p ^ M : ℕ) : S) := by
    rw [← hN, pow_mul, Nat.cast_mul, Nat.cast_pow]
    exact le_trans (hfk M hM1)
      (IsStrassenPreorder.mul_le_mul_right _ _ _ (natCast_mono (le_max_left (f M) 1)))
  have hrpow_le := Real.rpow_le_rpow (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (abstractRank_le_iff.mpr hxpow))
    (by positivity : (0 : ℝ) ≤ (1 : ℝ) / ((N + 1 : ℕ) : ℝ))
  have hexp_eq : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) = ((1 : ℝ) / (M : ℝ)) * ((1 : ℝ) / (k : ℝ)) := by
    rw [← hN, Nat.cast_mul, mul_comm (k : ℝ) (M : ℝ), one_div_mul_one_div]
  have hval_eq : ((f' M * p ^ M : ℕ) : ℝ) ^ ((1 : ℝ) / ((N + 1 : ℕ) : ℝ)) =
      ((f' M : ℝ) ^ ((1 : ℝ) / (M : ℝ))) ^ ((1 : ℝ) / (k : ℝ)) *
        (p : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
    rw [hexp_eq, Nat.cast_mul, Nat.cast_pow,
      Real.mul_rpow (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _),
      Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_mul (pow_nonneg (Nat.cast_nonneg _) _),
      rpow_natCast_mul_one_div (Nat.cast_nonneg _) hM1]
  exact le_trans (asymptoticRank_le_term x N) (hval_eq ▸ hrpow_le)

/-- For `¬ x ≤ 0`, `asymptoticRank x = max (φ x) 1` where `φ ∈ asymptoticSpectrum S` maximizes
evaluation at `x`. -/
theorem exists_mem_asymptoticSpectrum_max_one_eq_asymptoticRank {x : S} (hx : ¬ x ≤ 0) :
    ∃ φ ∈ asymptoticSpectrum S,
      IsGreatest ((fun ψ : S →+* ℝ ↦ ψ x) '' asymptoticSpectrum S) (φ x) ∧
      max (φ x) 1 = asymptoticRank x := by
  obtain ⟨φ, hφ, hgreat⟩ :=
    exists_mem_asymptoticSpectrum_isGreatest_of_continuous (S := S) (continuous_apply x)
  refine ⟨φ, hφ, hgreat, ?_⟩
  have hmax : ∀ ψ ∈ asymptoticSpectrum S, ψ x ≤ φ x := fun ψ hψ ↦ hgreat.2 ⟨ψ, hψ, rfl⟩
  have h1_le : (1 : ℝ) ≤ asymptoticRank x := by
    refine le_csInf (Set.univ_nonempty.image _) ?_; rintro _ ⟨n, _, rfl⟩
    have hrk_pos : 1 ≤ abstractRank (x ^ (n + 1)) := by
      by_contra h0; push Not at h0
      have hxpow0 : x ^ (n + 1) ≤ 0 := by
        simpa only [Nat.lt_one_iff.mp h0, Nat.cast_zero] using le_natCast_abstractRank (x ^ (n + 1))
      exact not_le_of_gt (pow_pos (pos_of_not_le_zero hφ hx) (n + 1))
        (by simpa only [map_pow, map_zero] using (mem_asymptoticSpectrum_iff.mp hφ) hxpow0)
    exact Real.one_le_rpow (Nat.one_le_cast.mpr hrk_pos) (by positivity)
  apply le_antisymm (max_le (apply_le_asymptoticRank hφ x) h1_le)
  by_cases hφ1 : φ x < 1
  · have hfloor0 : ⌊(φ x) ^ 1⌋₊ = 0 := Nat.floor_eq_zero.mpr (by simpa only [pow_one] using hφ1)
    have hub := asymptoticRank_le_floor_pow_succ_rpow hmax (k := 1) le_rfl
    rw [hfloor0, zero_add, Nat.cast_one, Real.one_rpow] at hub
    exact le_trans hub (le_max_right (φ x) 1)
  · push Not at hφ1
    have h2sub := isSubexponentialSeq_iff.mp (isSubexponentialSeq_const (c := 2) (by omega))
    have hlim2 : Filter.Tendsto (fun m : ℕ ↦ ((2 : ℝ) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))) * φ x)
        Filter.atTop (nhds (φ x)) := by
      simpa only [Function.comp_def, Nat.cast_ofNat, one_mul] using
        (h2sub.comp (Filter.tendsto_add_atTop_nat 1)).mul tendsto_const_nhds
    refine le_trans (ge_of_tendsto' hlim2 fun m ↦ ?_) (le_max_left (φ x) 1)
    let k := m + 1; have hk1 : 1 ≤ k := Nat.succ_pos m
    have hfloor_le : ((⌊(φ x) ^ k⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * (φ x) ^ k := by
      have h1 := Nat.floor_le (pow_nonneg (by linarith : 0 ≤ φ x) k)
      have h2 : (1 : ℝ) ≤ (φ x) ^ k := one_le_pow₀ hφ1; push_cast; linarith
    have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hfloor_le
      (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (k : ℝ))
    have hval : (2 * (φ x) ^ k) ^ ((1 : ℝ) / (k : ℝ)) = (2 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * φ x := by
      rw [Real.mul_rpow zero_le_two (pow_nonneg (by linarith) k),
        rpow_natCast_mul_one_div (by linarith) hk1]
    exact le_trans (asymptoticRank_le_floor_pow_succ_rpow hmax hk1) (hval ▸ hrpow)

/-- Strassen's asymptotic rank formula: for `x ≤ 0 ∨ 1 ≤ x`, `asymptoticRank x` equals the
maximum of `ψ x` over `ψ ∈ asymptoticSpectrum S`. -/
theorem exists_mem_asymptoticSpectrum_eq_asymptoticRank {x : S} (hx : x ≤ 0 ∨ (1 : S) ≤ x) :
    ∃ φ ∈ asymptoticSpectrum S,
      IsGreatest ((fun ψ : S →+* ℝ ↦ ψ x) '' asymptoticSpectrum S) (φ x) ∧
      φ x = asymptoticRank x := by
  by_cases hx0 : x ≤ 0
  · obtain ⟨φ, hφ, hgreat⟩ :=
      exists_mem_asymptoticSpectrum_isGreatest_of_continuous (S := S) (continuous_apply x)
    have hφ0 : φ x = 0 := le_antisymm
      (by simpa only [map_zero] using (mem_asymptoticSpectrum_iff.mp hφ) hx0) (apply_nonneg hφ x)
    exact ⟨φ, hφ, hgreat, hφ0.trans (asymptoticRank_eq_zero_of_le_zero hx0).symm⟩
  · obtain ⟨φ, hφ, hgreat, hmax_eq⟩ := exists_mem_asymptoticSpectrum_max_one_eq_asymptoticRank hx0
    have h1φ : 1 ≤ φ x := by
      simpa only [map_one] using (mem_asymptoticSpectrum_iff.mp hφ) (hx.resolve_left hx0)
    rw [max_eq_left h1φ] at hmax_eq; exact ⟨φ, hφ, hgreat, hmax_eq⟩

/-- Under `x ≤ 0 ∨ 1 ≤ x`, `asymptoticRank x` equals `sSup` of `ψ x` over `asymptoticSpectrum S`. -/
theorem asymptoticRank_eq_sSup_asymptoticSpectrum {x : S} (hx : x ≤ 0 ∨ (1 : S) ≤ x) :
    asymptoticRank x = sSup ((fun ψ : S →+* ℝ ↦ ψ x) '' asymptoticSpectrum S) := by
  obtain ⟨φ, _, hgreat, hφ_eq⟩ := exists_mem_asymptoticSpectrum_eq_asymptoticRank hx
  rw [← hφ_eq, hgreat.csSup_eq]

end SpectrumDuality

/-- Sharpness of `x ≤ 0 ∨ 1 ≤ x` in `exists_mem_asymptoticSpectrum_eq_asymptoticRank`: in `NNReal`,
`asymptoticRank (1 / 2) = 1` whereas every `φ ∈ asymptoticSpectrum NNReal` has `φ (1 / 2) = 1 / 2`.
-/
theorem asymptoticRank_nnreal_half :
    asymptoticRank (1 / 2 : NNReal) = 1 ∧
      ∀ φ ∈ asymptoticSpectrum NNReal, φ (1 / 2 : NNReal) = 1 / 2 := by
  have hφ_eval : ∀ φ ∈ asymptoticSpectrum NNReal, φ (1 / 2 : NNReal) = 1 / 2 := fun φ _ ↦ by
    have hm : φ ((2 : NNReal) * (1 / 2 : NNReal)) = φ (2 : NNReal) * φ (1 / 2 : NNReal) :=
      φ.map_mul _ _
    rw [(by norm_num : (2 : NNReal) * (1 / 2 : NNReal) = 1), φ.map_one,
      (by simpa using map_natCast φ 2 : φ (2 : NNReal) = 2)] at hm; linarith
  obtain ⟨φ, hφ, _, hmax_eq⟩ := exists_mem_asymptoticSpectrum_max_one_eq_asymptoticRank
    (by norm_num : ¬ ((1 / 2 : NNReal) ≤ 0))
  rw [hφ_eval φ hφ, max_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hmax_eq
  exact ⟨hmax_eq.symm, hφ_eval⟩

end SemiringPreorder
