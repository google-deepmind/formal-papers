module

public import PaperLib.InformationTheory.Coding.ComplementarySeq.Basic

/-!
# Kronecker Products of Complementary Sequence Families

This module develops the Kronecker product calculus for finite complex sequences, modular phase
codes over `ZMod lam`, and complementary sequence families in namespace
`PaperLib.InformationTheory.ComplementarySeq`.

## Main definitions

* `PaperLib.InformationTheory.ComplementarySeq.kroneckerProd`: Kronecker product of finite complex
  sequences on `Fin L₁ → ℂ` and `Fin L₂ → ℂ`.
* `PaperLib.InformationTheory.ComplementarySeq.zmodKroneckerAdd`: modular Kronecker sum of phase
  sequences on `Fin L₁ → ZMod lam` and `Fin L₂ → ZMod lam`.
* `PaperLib.InformationTheory.ComplementarySeq.kroneckerFamily`: flat-indexed Kronecker product of
  two sequence families.
* `PaperLib.InformationTheory.ComplementarySeq.golaySetTwo`: canonical `(2, 2)`-Golay complementary
  set benchmark.

## Main results

* `PaperLib.InformationTheory.ComplementarySeq.kroneckerProd_mul_add`,
  `PaperLib.InformationTheory.ComplementarySeq.norm_kroneckerProd`,
  `PaperLib.InformationTheory.ComplementarySeq.norm_kroneckerProd_eq_one`,
  `PaperLib.InformationTheory.ComplementarySeq.zmodKroneckerAdd_mul_add`,
  `PaperLib.InformationTheory.ComplementarySeq.phaseCode_zmodKroneckerAdd`: indexing, modulus, and
  phase-coding homomorphism properties.
* `PaperLib.InformationTheory.ComplementarySeq.aperiodicCrossCorr_kroneckerProd`,
  `PaperLib.InformationTheory.ComplementarySeq.aperiodicAutoCorr_kroneckerProd`,
  `PaperLib.InformationTheory.ComplementarySeq.sum_aperiodicAutoCorr_kroneckerProd`,
  `PaperLib.InformationTheory.ComplementarySeq.sum_aperiodicAutoCorr_kroneckerFamily`: Euclidean
  quotient-remainder correlation factorizations for Kronecker products and families.
* `PaperLib.InformationTheory.ComplementarySeq.isMultipleShiftComplementarySet_kroneckerProd`,
  `PaperLib.InformationTheory.ComplementarySeq.isGolayComplementarySet_kroneckerProd`, and
  `isMultipleShiftComplementarySet_kroneckerProd_singleton` (in namespace
  `PaperLib.InformationTheory.ComplementarySeq`): Kronecker composition theorems for MSCSs, GCSs,
  and singleton lifts, together with length-`4` and length-`6` benchmark witnesses.

## References

* M. J. E. Golay, *Complementary series*, IRE Trans. Inform. Theory **7** (1961), no. 2, 82–87,
  doi:10.1109/TIT.1961.1057620.
* C.-C. Tseng and C. L. Liu, *Complementary sets of sequences*, IEEE Trans. Inform. Theory **18**
  (1972), no. 5, 644–652, doi:10.1109/TIT.1972.1054860.
* S. W. Golomb and G. Gong, *Signal Design for Good Correlation: For Wireless Communication,
  Cryptography, and Radar*, Cambridge University Press, 2005, ISBN 978-0-521-82104-9,
  doi:10.1017/CBO9780511546907.
* Abhishek Roy, Sudhan Majhi, *Direct Constructions of Multiple Shift Complementary Sets of
  Flexible Lengths*, arXiv:2305.04698 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace PaperLib.InformationTheory.ComplementarySeq

/-! ### Private Indexing and Integer Division Helpers -/

section PrivateHelpers

private lemma mul_add_lt_mul {L₁ L₂ : ℕ} (q : Fin L₁) (r : Fin L₂) :
    q.val * L₂ + r.val < L₁ * L₂ := by
  have h1 : q.val * L₂ + r.val < q.val * L₂ + L₂ := Nat.add_lt_add_left r.isLt (q.val * L₂)
  have h2 : q.val * L₂ + L₂ = (q.val + 1) * L₂ := by rw [Nat.succ_mul]
  have h3 : (q.val + 1) * L₂ ≤ L₁ * L₂ := Nat.mul_le_mul_right L₂ q.isLt
  exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3

private def finProdEquiv (L₁ L₂ : ℕ) : Fin L₁ × Fin L₂ ≃ Fin (L₁ * L₂) where
  toFun p := ⟨p.1.val * L₂ + p.2.val, mul_add_lt_mul p.1 p.2⟩
  invFun idx :=
    if hL₂ : 0 < L₂ then
      ⟨⟨idx.val / L₂, Nat.div_lt_of_lt_mul (mul_comm L₁ L₂ ▸ idx.isLt)⟩,
        ⟨idx.val % L₂, Nat.mod_lt _ hL₂⟩⟩
    else
      (idx.cast (by simp [Nat.eq_zero_of_not_pos hL₂])).elim0
  left_inv p := by
    have hL₂ : 0 < L₂ := p.2.pos
    split_ifs
    ext
    · simp only
      rw [add_comm, Nat.add_mul_div_right _ _ hL₂, Nat.div_eq_of_lt p.2.isLt, zero_add]
    · simp only
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]
  right_inv idx := by
    have hL₂ : 0 < L₂ := Nat.pos_of_mul_pos_left idx.pos
    ext
    simp [hL₂, mul_comm, Nat.div_add_mod]

private lemma int_mul_add_eq_iff_of_emod_eq_zero {L dq dr Q : ℤ} (hL : 0 < L)
    (hdr_low : -L < dr) (hdr_high : dr < L) :
    dq * L + dr = Q * L ↔ dq = Q ∧ dr = 0 := by
  constructor
  · intro h
    have hdr : dr = (Q - dq) * L := by linear_combination h
    have h1 : ¬ (Q < dq) := by
      intro hlt
      have hle : Q - dq ≤ -1 := by omega
      have hmul : (Q - dq) * L ≤ (-1) * L := mul_le_mul_of_nonneg_right hle hL.le
      linarith
    have h2 : ¬ (dq < Q) := by
      intro hlt
      have hle : 1 ≤ Q - dq := by omega
      have hmul : 1 * L ≤ (Q - dq) * L := mul_le_mul_of_nonneg_right hle hL.le
      linarith
    have hdq : dq = Q := by omega
    subst hdq
    refine ⟨rfl, ?_⟩
    linear_combination h
  · rintro ⟨rfl, rfl⟩
    ring

private lemma int_mul_add_eq_iff_of_pos_emod {L dq dr Q R : ℤ} (hL : 0 < L)
    (hR_pos : 0 < R) (hR_lt : R < L) (hdr_low : -L < dr) (hdr_high : dr < L) :
    dq * L + dr = Q * L + R ↔ (dq = Q ∧ dr = R) ∨ (dq = Q + 1 ∧ dr = R - L) := by
  constructor
  · intro h
    have hdr : dr - R = (Q - dq) * L := by linear_combination h
    have h1 : ¬ (Q - dq ≤ -2) := by
      intro hle
      have hmul : (Q - dq) * L ≤ (-2) * L := mul_le_mul_of_nonneg_right hle hL.le
      linarith
    have h2 : ¬ (1 ≤ Q - dq) := by
      intro hle
      have hmul : 1 * L ≤ (Q - dq) * L := mul_le_mul_of_nonneg_right hle hL.le
      linarith
    have hcases : Q - dq = 0 ∨ Q - dq = -1 := by omega
    rcases hcases with h0 | hm1
    · left
      have hdq : dq = Q := by omega
      subst hdq
      exact ⟨rfl, by linear_combination h⟩
    · right
      have hdq : dq = Q + 1 := by omega
      subst hdq
      exact ⟨rfl, by linear_combination h⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring

private lemma sum_prod_aperiodic_term {L₁ L₂ : ℕ}
    (a₁ a₂ : Fin L₁ → ℂ) (b₁ b₂ : Fin L₂ → ℂ) (τ₁ τ₂ : ℤ) :
    (∑ p₁ : Fin L₁ × Fin L₂, ∑ p₂ : Fin L₁ × Fin L₂,
      if (p₂.1 : ℤ) - (p₁.1 : ℤ) = τ₁ ∧ (p₂.2 : ℤ) - (p₁.2 : ℤ) = τ₂ then
        (a₁ p₁.1 * star (a₂ p₂.1)) * (b₁ p₁.2 * star (b₂ p₂.2))
      else 0) =
    aperiodicCrossCorr a₁ a₂ τ₁ * aperiodicCrossCorr b₁ b₂ τ₂ := by
  rw [aperiodicCrossCorr_eq_double_sum, aperiodicCrossCorr_eq_double_sum]
  simp_rw [Fintype.sum_prod_type]
  have hswap : ∀ q₁ : Fin L₁,
      (∑ r₁ : Fin L₂, ∑ q₂ : Fin L₁, ∑ r₂ : Fin L₂,
        if (q₂ : ℤ) - (q₁ : ℤ) = τ₁ ∧ (r₂ : ℤ) - (r₁ : ℤ) = τ₂ then
          (a₁ q₁ * star (a₂ q₂)) * (b₁ r₁ * star (b₂ r₂))
        else 0) =
      ∑ q₂ : Fin L₁, ∑ r₁ : Fin L₂, ∑ r₂ : Fin L₂,
        if (q₂ : ℤ) - (q₁ : ℤ) = τ₁ ∧ (r₂ : ℤ) - (r₁ : ℤ) = τ₂ then
          (a₁ q₁ * star (a₂ q₂)) * (b₁ r₁ * star (b₂ r₂))
        else 0 := fun q₁ ↦ Finset.sum_comm
  simp_rw [hswap]
  have hfactor : ∀ q₁ q₂ : Fin L₁,
      (∑ r₁ : Fin L₂, ∑ r₂ : Fin L₂,
        if (q₂ : ℤ) - (q₁ : ℤ) = τ₁ ∧ (r₂ : ℤ) - (r₁ : ℤ) = τ₂ then
          (a₁ q₁ * star (a₂ q₂)) * (b₁ r₁ * star (b₂ r₂))
        else 0) =
      (if (q₂ : ℤ) - (q₁ : ℤ) = τ₁ then a₁ q₁ * star (a₂ q₂) else 0) *
        (∑ r₁ : Fin L₂, ∑ r₂ : Fin L₂,
          if (r₂ : ℤ) - (r₁ : ℤ) = τ₂ then b₁ r₁ * star (b₂ r₂) else 0) := by
    intro q₁ q₂
    by_cases hq : (q₂ : ℤ) - (q₁ : ℤ) = τ₁
    · simp [hq, Finset.mul_sum]
    · simp [hq]
  simp_rw [hfactor, ← Finset.sum_mul]

end PrivateHelpers

/-! ### Kronecker Product of Complex Sequences -/

section KroneckerProduct

/-- Kronecker product $\mathbf{a} \otimes \mathbf{b} \in \mathbb{C}^{L_1 L_2}$ of complex
sequences `a : Fin L₁ → ℂ` and `b : Fin L₂ → ℂ`, sending `q * L₂ + r` (`0 ≤ q < L₁`,
`0 ≤ r < L₂`) to `a q * b r`. -/
def kroneckerProd {L₁ L₂ : ℕ} (a : Fin L₁ → ℂ) (b : Fin L₂ → ℂ)
    (idx : Fin (L₁ * L₂)) : ℂ :=
  if hL₂ : 0 < L₂ then
    a ⟨idx.val / L₂, Nat.div_lt_of_lt_mul (mul_comm L₁ L₂ ▸ idx.isLt)⟩ *
      b ⟨idx.val % L₂, Nat.mod_lt _ hL₂⟩
  else
    (idx.cast (by simp [Nat.eq_zero_of_not_pos hL₂])).elim0

/-- Definitional unfolding equation for `PaperLib.InformationTheory.ComplementarySeq.kroneckerProd`.
-/
theorem kroneckerProd_def {L₁ L₂ : ℕ} (a : Fin L₁ → ℂ) (b : Fin L₂ → ℂ) :
    kroneckerProd a b = fun idx : Fin (L₁ * L₂) ↦
      if hL₂ : 0 < L₂ then
        a ⟨idx.val / L₂, Nat.div_lt_of_lt_mul (mul_comm L₁ L₂ ▸ idx.isLt)⟩ *
          b ⟨idx.val % L₂, Nat.mod_lt _ hL₂⟩
      else
        (idx.cast (by simp [Nat.eq_zero_of_not_pos hL₂])).elim0 := by
  rfl

/-- Pointwise evaluation formula for `PaperLib.InformationTheory.ComplementarySeq.kroneckerProd`
when `0 < L₂`. -/
@[simp, grind =]
theorem kroneckerProd_apply {L₁ L₂ : ℕ} (hL₂ : 0 < L₂) (a : Fin L₁ → ℂ) (b : Fin L₂ → ℂ)
    (idx : Fin (L₁ * L₂)) :
    kroneckerProd a b idx =
      a ⟨idx.val / L₂, Nat.div_lt_of_lt_mul (mul_comm L₁ L₂ ▸ idx.isLt)⟩ *
        b ⟨idx.val % L₂, Nat.mod_lt _ hL₂⟩ := by
  rw [kroneckerProd_def]
  split_ifs
  rfl

/-- Mixed-radix evaluation `kroneckerProd a b ⟨q.val * L₂ + r.val, hqr⟩ = a q * b r`. -/
@[simp, grind =]
theorem kroneckerProd_mul_add {L₁ L₂ : ℕ} (a : Fin L₁ → ℂ) (b : Fin L₂ → ℂ)
    (q : Fin L₁) (r : Fin L₂) {hqr : q.val * L₂ + r.val < L₁ * L₂} :
    kroneckerProd a b ⟨q.val * L₂ + r.val, hqr⟩ = a q * b r := by
  have hL₂ : 0 < L₂ := r.pos
  rw [kroneckerProd_apply hL₂]
  have hdiv :
      (⟨(q.val * L₂ + r.val) / L₂,
        Nat.div_lt_of_lt_mul (mul_comm L₁ L₂ ▸ hqr)⟩ : Fin L₁) = q := by
    ext
    simp only
    rw [add_comm, Nat.add_mul_div_right _ _ hL₂, Nat.div_eq_of_lt r.isLt, zero_add]
  have hmod : (⟨(q.val * L₂ + r.val) % L₂, Nat.mod_lt _ hL₂⟩ : Fin L₂) = r := by
    ext
    simp only
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
  rw [hdiv, hmod]

/-- Pointwise modulus of `PaperLib.InformationTheory.ComplementarySeq.kroneckerProd`. -/
@[simp]
theorem norm_kroneckerProd {L₁ L₂ : ℕ} (a : Fin L₁ → ℂ) (b : Fin L₂ → ℂ)
    (idx : Fin (L₁ * L₂)) :
    ‖kroneckerProd a b idx‖ =
      ‖a ⟨idx.val / L₂, Nat.div_lt_of_lt_mul (mul_comm L₁ L₂ ▸ idx.isLt)⟩‖ *
        ‖b ⟨idx.val % L₂, Nat.mod_lt _ (Nat.pos_of_mul_pos_left idx.pos)⟩‖ := by
  have hL₂ : 0 < L₂ := Nat.pos_of_mul_pos_left idx.pos
  rw [kroneckerProd_apply hL₂, norm_mul]

/-- If `a` and `b` have entrywise unit modulus, then `kroneckerProd a b` has entrywise unit
modulus. -/
theorem norm_kroneckerProd_eq_one {L₁ L₂ : ℕ} {a : Fin L₁ → ℂ} {b : Fin L₂ → ℂ}
    (ha : ∀ i : Fin L₁, ‖a i‖ = 1) (hb : ∀ j : Fin L₂, ‖b j‖ = 1)
    (idx : Fin (L₁ * L₂)) :
    ‖kroneckerProd a b idx‖ = 1 := by
  rw [norm_kroneckerProd, ha, hb, mul_one]

end KroneckerProduct

/-! ### Modular Kronecker Phase Addition -/

section ZModKroneckerAdd

/-- Modular Kronecker sum `(f ⊕ g)_{q L₂ + r} = f_q + g_r` over `ZMod lam` for
`f : Fin L₁ → ZMod lam` and `g : Fin L₂ → ZMod lam`. -/
def zmodKroneckerAdd (lam : ℕ) {L₁ L₂ : ℕ} (f : Fin L₁ → ZMod lam)
    (g : Fin L₂ → ZMod lam) (idx : Fin (L₁ * L₂)) : ZMod lam :=
  if hL₂ : 0 < L₂ then
    f ⟨idx.val / L₂, Nat.div_lt_of_lt_mul (mul_comm L₁ L₂ ▸ idx.isLt)⟩ +
      g ⟨idx.val % L₂, Nat.mod_lt _ hL₂⟩
  else
    (idx.cast (by simp [Nat.eq_zero_of_not_pos hL₂])).elim0

/-- Definitional unfolding equation for
`PaperLib.InformationTheory.ComplementarySeq.zmodKroneckerAdd`. -/
theorem zmodKroneckerAdd_def (lam : ℕ) {L₁ L₂ : ℕ} (f : Fin L₁ → ZMod lam)
    (g : Fin L₂ → ZMod lam) :
    zmodKroneckerAdd lam f g = fun idx : Fin (L₁ * L₂) ↦
      if hL₂ : 0 < L₂ then
        f ⟨idx.val / L₂, Nat.div_lt_of_lt_mul (mul_comm L₁ L₂ ▸ idx.isLt)⟩ +
          g ⟨idx.val % L₂, Nat.mod_lt _ hL₂⟩
      else
        (idx.cast (by simp [Nat.eq_zero_of_not_pos hL₂])).elim0 := by
  rfl

/-- Pointwise evaluation formula for `PaperLib.InformationTheory.ComplementarySeq.zmodKroneckerAdd`
when `0 < L₂`. -/
@[simp, grind =]
theorem zmodKroneckerAdd_apply (lam : ℕ) {L₁ L₂ : ℕ} (hL₂ : 0 < L₂)
    (f : Fin L₁ → ZMod lam) (g : Fin L₂ → ZMod lam) (idx : Fin (L₁ * L₂)) :
    zmodKroneckerAdd lam f g idx =
      f ⟨idx.val / L₂, Nat.div_lt_of_lt_mul (mul_comm L₁ L₂ ▸ idx.isLt)⟩ +
        g ⟨idx.val % L₂, Nat.mod_lt _ hL₂⟩ := by
  rw [zmodKroneckerAdd_def]
  split_ifs
  rfl

/-- Mixed-radix evaluation `zmodKroneckerAdd lam f g ⟨q.val * L₂ + r.val, hqr⟩ = f q + g r`. -/
@[simp, grind =]
theorem zmodKroneckerAdd_mul_add (lam : ℕ) {L₁ L₂ : ℕ} (f : Fin L₁ → ZMod lam)
    (g : Fin L₂ → ZMod lam) (q : Fin L₁) (r : Fin L₂) {hqr : q.val * L₂ + r.val < L₁ * L₂} :
    zmodKroneckerAdd lam f g ⟨q.val * L₂ + r.val, hqr⟩ = f q + g r := by
  have hL₂ : 0 < L₂ := r.pos
  rw [zmodKroneckerAdd_apply lam hL₂]
  have hdiv :
      (⟨(q.val * L₂ + r.val) / L₂,
        Nat.div_lt_of_lt_mul (mul_comm L₁ L₂ ▸ hqr)⟩ : Fin L₁) = q := by
    ext
    simp only
    rw [add_comm, Nat.add_mul_div_right _ _ hL₂, Nat.div_eq_of_lt r.isLt, zero_add]
  have hmod : (⟨(q.val * L₂ + r.val) % L₂, Nat.mod_lt _ hL₂⟩ : Fin L₂) = r := by
    ext
    simp only
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
  rw [hdiv, hmod]

/-- Phase coding intertwines `PaperLib.InformationTheory.ComplementarySeq.zmodKroneckerAdd` with
`PaperLib.InformationTheory.ComplementarySeq.kroneckerProd`:
`phaseCode lam (zmodKroneckerAdd lam f g) = kroneckerProd (phaseCode lam f) (phaseCode lam g)`. -/
@[simp]
theorem phaseCode_zmodKroneckerAdd (lam : ℕ) [NeZero lam] {L₁ L₂ : ℕ}
    (f : Fin L₁ → ZMod lam) (g : Fin L₂ → ZMod lam) :
    phaseCode lam (zmodKroneckerAdd lam f g) =
      kroneckerProd (phaseCode lam f) (phaseCode lam g) := by
  ext idx
  have hL₂ : 0 < L₂ := Nat.pos_of_mul_pos_left idx.pos
  rw [phaseCode_apply, zmodKroneckerAdd_apply lam hL₂, kroneckerProd_apply hL₂,
    phaseCode_apply, phaseCode_apply, AddChar.map_add_eq_mul]

end ZModKroneckerAdd

/-! ### Aperiodic Correlation of Kronecker Products and Families -/

section KroneckerCorrelation

/-- Euclidean quotient-remainder identity for the aperiodic cross-correlation of Kronecker
products `kroneckerProd a₁ b₁` and `kroneckerProd a₂ b₂` when `0 < L₂`. -/
theorem aperiodicCrossCorr_kroneckerProd {L₁ L₂ : ℕ} (hL₂ : 0 < L₂)
    (a₁ a₂ : Fin L₁ → ℂ) (b₁ b₂ : Fin L₂ → ℂ) (τ : ℤ) :
    aperiodicCrossCorr (kroneckerProd a₁ b₁) (kroneckerProd a₂ b₂) τ =
      aperiodicCrossCorr a₁ a₂ (τ / (L₂ : ℤ)) * aperiodicCrossCorr b₁ b₂ (τ % (L₂ : ℤ)) +
        (if (L₂ : ℤ) ∣ τ then 0 else 1) *
          aperiodicCrossCorr a₁ a₂ (τ / (L₂ : ℤ) + 1) *
            aperiodicCrossCorr b₁ b₂ (τ % (L₂ : ℤ) - (L₂ : ℤ)) := by
  rw [aperiodicCrossCorr_eq_double_sum]
  have hreindex :
      (∑ i : Fin (L₁ * L₂), ∑ j : Fin (L₁ * L₂),
        if (j : ℤ) - (i : ℤ) = τ then
          kroneckerProd a₁ b₁ i * star (kroneckerProd a₂ b₂ j)
        else 0) =
      ∑ p₁ : Fin L₁ × Fin L₂, ∑ p₂ : Fin L₁ × Fin L₂,
        if ((finProdEquiv L₁ L₂ p₂ : Fin (L₁ * L₂)) : ℤ) -
              ((finProdEquiv L₁ L₂ p₁ : Fin (L₁ * L₂)) : ℤ) = τ then
          kroneckerProd a₁ b₁ (finProdEquiv L₁ L₂ p₁) *
            star (kroneckerProd a₂ b₂ (finProdEquiv L₁ L₂ p₂))
        else 0 := by
    symm
    refine Fintype.sum_equiv (finProdEquiv L₁ L₂) _ _ fun p₁ ↦ ?_
    exact Fintype.sum_equiv (finProdEquiv L₁ L₂) _ _ fun p₂ ↦ rfl
  rw [hreindex]
  have hterm : ∀ p₁ p₂ : Fin L₁ × Fin L₂,
      (if ((finProdEquiv L₁ L₂ p₂ : Fin (L₁ * L₂)) : ℤ) -
            ((finProdEquiv L₁ L₂ p₁ : Fin (L₁ * L₂)) : ℤ) = τ then
        kroneckerProd a₁ b₁ (finProdEquiv L₁ L₂ p₁) *
          star (kroneckerProd a₂ b₂ (finProdEquiv L₁ L₂ p₂))
      else 0) =
      (if ((p₂.1 : ℤ) - (p₁.1 : ℤ)) * (L₂ : ℤ) + ((p₂.2 : ℤ) - (p₁.2 : ℤ)) = τ then
        (a₁ p₁.1 * star (a₂ p₂.1)) * (b₁ p₁.2 * star (b₂ p₂.2))
      else 0) := by
    intro p₁ p₂
    have hidx : ((finProdEquiv L₁ L₂ p₂ : Fin (L₁ * L₂)) : ℤ) -
        ((finProdEquiv L₁ L₂ p₁ : Fin (L₁ * L₂)) : ℤ) =
        ((p₂.1 : ℤ) - (p₁.1 : ℤ)) * (L₂ : ℤ) + ((p₂.2 : ℤ) - (p₁.2 : ℤ)) := by
      change (((p₂.1.val * L₂ + p₂.2.val : ℕ) : ℤ) -
        ((p₁.1.val * L₂ + p₁.2.val : ℕ) : ℤ)) = _
      push_cast
      ring
    have hval : kroneckerProd a₁ b₁ (finProdEquiv L₁ L₂ p₁) *
        star (kroneckerProd a₂ b₂ (finProdEquiv L₁ L₂ p₂)) =
        (a₁ p₁.1 * star (a₂ p₂.1)) * (b₁ p₁.2 * star (b₂ p₂.2)) := by
      change kroneckerProd a₁ b₁ ⟨p₁.1.val * L₂ + p₁.2.val, _⟩ *
        star (kroneckerProd a₂ b₂ ⟨p₂.1.val * L₂ + p₂.2.val, _⟩) = _
      rw [kroneckerProd_mul_add, kroneckerProd_mul_add, star_mul']
      ring
    rw [hidx, hval]
  simp_rw [hterm]
  have hL₂_pos : (0 : ℤ) < (L₂ : ℤ) := Int.natCast_pos.mpr hL₂
  set Q : ℤ := τ / (L₂ : ℤ)
  set R : ℤ := τ % (L₂ : ℤ)
  have hQR : Q * (L₂ : ℤ) + R = τ := by
    have h := Int.mul_ediv_add_emod τ (L₂ : ℤ)
    linear_combination h
  have hR_nonneg : 0 ≤ R := Int.emod_nonneg τ hL₂_pos.ne'
  have hR_lt : R < (L₂ : ℤ) := Int.emod_lt_of_pos τ hL₂_pos
  by_cases hdvd : (L₂ : ℤ) ∣ τ
  · have hR0 : R = 0 := Int.dvd_iff_emod_eq_zero.mp hdvd
    have hτQ : τ = Q * (L₂ : ℤ) := by linear_combination -hQR + hR0
    have hiff : ∀ p₁ p₂ : Fin L₁ × Fin L₂,
        (((p₂.1 : ℤ) - (p₁.1 : ℤ)) * (L₂ : ℤ) + ((p₂.2 : ℤ) - (p₁.2 : ℤ)) = τ) ↔
          ((p₂.1 : ℤ) - (p₁.1 : ℤ) = Q ∧ (p₂.2 : ℤ) - (p₁.2 : ℤ) = 0) := by
      intro p₁ p₂
      rw [hτQ]
      exact int_mul_add_eq_iff_of_emod_eq_zero hL₂_pos (by omega) (by omega)
    simp_rw [hiff, sum_prod_aperiodic_term, hdvd, hR0]
    simp
  · have hR_ne : R ≠ 0 := mt Int.dvd_iff_emod_eq_zero.mpr hdvd
    have hR_pos : 0 < R := lt_of_le_of_ne hR_nonneg hR_ne.symm
    have hsplit : ∀ p₁ p₂ : Fin L₁ × Fin L₂,
        (if ((p₂.1 : ℤ) - (p₁.1 : ℤ)) * (L₂ : ℤ) + ((p₂.2 : ℤ) - (p₁.2 : ℤ)) = τ then
          (a₁ p₁.1 * star (a₂ p₂.1)) * (b₁ p₁.2 * star (b₂ p₂.2))
        else 0) =
        (if (p₂.1 : ℤ) - (p₁.1 : ℤ) = Q ∧ (p₂.2 : ℤ) - (p₁.2 : ℤ) = R then
          (a₁ p₁.1 * star (a₂ p₂.1)) * (b₁ p₁.2 * star (b₂ p₂.2))
        else 0) +
        (if (p₂.1 : ℤ) - (p₁.1 : ℤ) = Q + 1 ∧
            (p₂.2 : ℤ) - (p₁.2 : ℤ) = R - (L₂ : ℤ) then
          (a₁ p₁.1 * star (a₂ p₂.1)) * (b₁ p₁.2 * star (b₂ p₂.2))
        else 0) := by
      intro p₁ p₂
      have hiff :
          (((p₂.1 : ℤ) - (p₁.1 : ℤ)) * (L₂ : ℤ) + ((p₂.2 : ℤ) - (p₁.2 : ℤ)) = τ) ↔
            ((p₂.1 : ℤ) - (p₁.1 : ℤ) = Q ∧ (p₂.2 : ℤ) - (p₁.2 : ℤ) = R) ∨
            ((p₂.1 : ℤ) - (p₁.1 : ℤ) = Q + 1 ∧
              (p₂.2 : ℤ) - (p₁.2 : ℤ) = R - (L₂ : ℤ)) := by
        rw [← hQR]
        exact int_mul_add_eq_iff_of_pos_emod hL₂_pos hR_pos hR_lt (by omega) (by omega)
      rw [ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)]
      by_cases h1 : (p₂.1 : ℤ) - (p₁.1 : ℤ) = Q ∧ (p₂.2 : ℤ) - (p₁.2 : ℤ) = R
      · simp [h1]
      · by_cases h2 : (p₂.1 : ℤ) - (p₁.1 : ℤ) = Q + 1 ∧
            (p₂.2 : ℤ) - (p₁.2 : ℤ) = R - (L₂ : ℤ)
        · simp [h2]
        · simp [h1, h2]
    simp_rw [hsplit, Finset.sum_add_distrib, sum_prod_aperiodic_term, hdvd]
    simp

/-- Euclidean quotient-remainder identity for the aperiodic autocorrelation of a Kronecker
product `kroneckerProd a b` when `0 < L₂`. -/
theorem aperiodicAutoCorr_kroneckerProd {L₁ L₂ : ℕ} (hL₂ : 0 < L₂)
    (a : Fin L₁ → ℂ) (b : Fin L₂ → ℂ) (τ : ℤ) :
    aperiodicAutoCorr (kroneckerProd a b) τ =
      aperiodicAutoCorr a (τ / (L₂ : ℤ)) * aperiodicAutoCorr b (τ % (L₂ : ℤ)) +
        (if (L₂ : ℤ) ∣ τ then 0 else 1) *
          aperiodicAutoCorr a (τ / (L₂ : ℤ) + 1) *
            aperiodicAutoCorr b (τ % (L₂ : ℤ) - (L₂ : ℤ)) := by
  simp_rw [aperiodicAutoCorr_apply]
  exact aperiodicCrossCorr_kroneckerProd hL₂ a a b b τ

/-- Sum of aperiodic autocorrelations over the product family `(γ₁, γ₂) ↦ A₁ γ₁ ⊗ A₂ γ₂`
when `0 < L₂`. -/
theorem sum_aperiodicAutoCorr_kroneckerProd {M₁ M₂ L₁ L₂ : ℕ} (hL₂ : 0 < L₂)
    (A₁ : Fin M₁ → Fin L₁ → ℂ) (A₂ : Fin M₂ → Fin L₂ → ℂ) (τ : ℤ) :
    (∑ γ : Fin M₁ × Fin M₂, aperiodicAutoCorr (kroneckerProd (A₁ γ.1) (A₂ γ.2)) τ) =
      (∑ γ₁ : Fin M₁, aperiodicAutoCorr (A₁ γ₁) (τ / (L₂ : ℤ))) *
        (∑ γ₂ : Fin M₂, aperiodicAutoCorr (A₂ γ₂) (τ % (L₂ : ℤ))) +
      (if (L₂ : ℤ) ∣ τ then 0 else 1) *
        (∑ γ₁ : Fin M₁, aperiodicAutoCorr (A₁ γ₁) (τ / (L₂ : ℤ) + 1)) *
        (∑ γ₂ : Fin M₂, aperiodicAutoCorr (A₂ γ₂) (τ % (L₂ : ℤ) - (L₂ : ℤ))) := by
  simp_rw [aperiodicAutoCorr_kroneckerProd hL₂, Fintype.sum_prod_type, Finset.sum_add_distrib]
  have h1 :
      (∑ x : Fin M₁, ∑ y : Fin M₂,
        aperiodicAutoCorr (A₁ x) (τ / (L₂ : ℤ)) * aperiodicAutoCorr (A₂ y) (τ % (L₂ : ℤ))) =
      (∑ γ₁ : Fin M₁, aperiodicAutoCorr (A₁ γ₁) (τ / (L₂ : ℤ))) *
        (∑ γ₂ : Fin M₂, aperiodicAutoCorr (A₂ γ₂) (τ % (L₂ : ℤ))) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have h2 :
      (∑ x : Fin M₁, ∑ y : Fin M₂,
        (if (L₂ : ℤ) ∣ τ then (0 : ℂ) else 1) *
          aperiodicAutoCorr (A₁ x) (τ / (L₂ : ℤ) + 1) *
          aperiodicAutoCorr (A₂ y) (τ % (L₂ : ℤ) - (L₂ : ℤ))) =
      (if (L₂ : ℤ) ∣ τ then 0 else 1) *
        (∑ γ₁ : Fin M₁, aperiodicAutoCorr (A₁ γ₁) (τ / (L₂ : ℤ) + 1)) *
        (∑ γ₂ : Fin M₂, aperiodicAutoCorr (A₂ γ₂) (τ % (L₂ : ℤ) - (L₂ : ℤ))) := by
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [h1, h2]

/-- Flat-indexed Kronecker product family `Fin (M₁ * M₂) → Fin (L₁ * L₂) → ℂ` associated to
two sequence families `A₁ : Fin M₁ → Fin L₁ → ℂ` and `A₂ : Fin M₂ → Fin L₂ → ℂ`. -/
def kroneckerFamily {M₁ M₂ L₁ L₂ : ℕ} (A₁ : Fin M₁ → Fin L₁ → ℂ)
    (A₂ : Fin M₂ → Fin L₂ → ℂ) (γ : Fin (M₁ * M₂)) : Fin (L₁ * L₂) → ℂ :=
  if hM₂ : 0 < M₂ then
    kroneckerProd (A₁ ⟨γ.val / M₂, Nat.div_lt_of_lt_mul (mul_comm M₁ M₂ ▸ γ.isLt)⟩)
      (A₂ ⟨γ.val % M₂, Nat.mod_lt _ hM₂⟩)
  else
    (γ.cast (by simp [Nat.eq_zero_of_not_pos hM₂])).elim0

/-- Definitional unfolding equation for
`PaperLib.InformationTheory.ComplementarySeq.kroneckerFamily`. -/
theorem kroneckerFamily_def {M₁ M₂ L₁ L₂ : ℕ} (A₁ : Fin M₁ → Fin L₁ → ℂ)
    (A₂ : Fin M₂ → Fin L₂ → ℂ) :
    kroneckerFamily A₁ A₂ = fun γ : Fin (M₁ * M₂) ↦
      if hM₂ : 0 < M₂ then
        kroneckerProd (A₁ ⟨γ.val / M₂, Nat.div_lt_of_lt_mul (mul_comm M₁ M₂ ▸ γ.isLt)⟩)
          (A₂ ⟨γ.val % M₂, Nat.mod_lt _ hM₂⟩)
      else
        (γ.cast (by simp [Nat.eq_zero_of_not_pos hM₂])).elim0 := by
  rfl

/-- Pointwise evaluation formula for `PaperLib.InformationTheory.ComplementarySeq.kroneckerFamily`
when `0 < M₂`. -/
@[simp, grind =]
theorem kroneckerFamily_apply {M₁ M₂ L₁ L₂ : ℕ} (hM₂ : 0 < M₂)
    (A₁ : Fin M₁ → Fin L₁ → ℂ) (A₂ : Fin M₂ → Fin L₂ → ℂ) (γ : Fin (M₁ * M₂)) :
    kroneckerFamily A₁ A₂ γ =
      kroneckerProd (A₁ ⟨γ.val / M₂, Nat.div_lt_of_lt_mul (mul_comm M₁ M₂ ▸ γ.isLt)⟩)
        (A₂ ⟨γ.val % M₂, Nat.mod_lt _ hM₂⟩) := by
  rw [kroneckerFamily_def]
  split_ifs
  rfl

/-- Mixed-radix evaluation
`kroneckerFamily A₁ A₂ ⟨γ₁.val * M₂ + γ₂.val, hγ⟩ = kroneckerProd (A₁ γ₁) (A₂ γ₂)`. -/
@[simp, grind =]
theorem kroneckerFamily_mul_add {M₁ M₂ L₁ L₂ : ℕ}
    (A₁ : Fin M₁ → Fin L₁ → ℂ) (A₂ : Fin M₂ → Fin L₂ → ℂ)
    (γ₁ : Fin M₁) (γ₂ : Fin M₂) {hγ : γ₁.val * M₂ + γ₂.val < M₁ * M₂} :
    kroneckerFamily A₁ A₂ ⟨γ₁.val * M₂ + γ₂.val, hγ⟩ = kroneckerProd (A₁ γ₁) (A₂ γ₂) := by
  have hM₂ : 0 < M₂ := γ₂.pos
  rw [kroneckerFamily_apply hM₂]
  have hdiv :
      (⟨(γ₁.val * M₂ + γ₂.val) / M₂,
        Nat.div_lt_of_lt_mul (mul_comm M₁ M₂ ▸ hγ)⟩ : Fin M₁) = γ₁ := by
    ext
    simp only
    rw [add_comm, Nat.add_mul_div_right _ _ hM₂, Nat.div_eq_of_lt γ₂.isLt, zero_add]
  have hmod : (⟨(γ₁.val * M₂ + γ₂.val) % M₂, Nat.mod_lt _ hM₂⟩ : Fin M₂) = γ₂ := by
    ext
    simp only
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt γ₂.isLt]
  rw [hdiv, hmod]

private lemma kroneckerFamily_finProdEquiv {M₁ M₂ L₁ L₂ : ℕ}
    (A₁ : Fin M₁ → Fin L₁ → ℂ) (A₂ : Fin M₂ → Fin L₂ → ℂ) (γ : Fin M₁ × Fin M₂) :
    kroneckerFamily A₁ A₂ (finProdEquiv M₁ M₂ γ) = kroneckerProd (A₁ γ.1) (A₂ γ.2) :=
  kroneckerFamily_mul_add A₁ A₂ γ.1 γ.2

/-- Sum of aperiodic autocorrelations over
`PaperLib.InformationTheory.ComplementarySeq.kroneckerFamily A₁ A₂` when `0 < L₂`. -/
theorem sum_aperiodicAutoCorr_kroneckerFamily {M₁ M₂ L₁ L₂ : ℕ} (hL₂ : 0 < L₂)
    (A₁ : Fin M₁ → Fin L₁ → ℂ) (A₂ : Fin M₂ → Fin L₂ → ℂ) (τ : ℤ) :
    (∑ γ : Fin (M₁ * M₂), aperiodicAutoCorr (kroneckerFamily A₁ A₂ γ) τ) =
      (∑ γ₁ : Fin M₁, aperiodicAutoCorr (A₁ γ₁) (τ / (L₂ : ℤ))) *
        (∑ γ₂ : Fin M₂, aperiodicAutoCorr (A₂ γ₂) (τ % (L₂ : ℤ))) +
      (if (L₂ : ℤ) ∣ τ then 0 else 1) *
        (∑ γ₁ : Fin M₁, aperiodicAutoCorr (A₁ γ₁) (τ / (L₂ : ℤ) + 1)) *
        (∑ γ₂ : Fin M₂, aperiodicAutoCorr (A₂ γ₂) (τ % (L₂ : ℤ) - (L₂ : ℤ))) := by
  have hsum :
      (∑ γ : Fin M₁ × Fin M₂,
        aperiodicAutoCorr (kroneckerFamily A₁ A₂ (finProdEquiv M₁ M₂ γ)) τ) =
      ∑ γ : Fin (M₁ * M₂), aperiodicAutoCorr (kroneckerFamily A₁ A₂ γ) τ :=
    Fintype.sum_equiv (finProdEquiv M₁ M₂) _ _ fun _ ↦ rfl
  rw [← hsum]
  simp_rw [kroneckerFamily_finProdEquiv]
  exact sum_aperiodicAutoCorr_kroneckerProd hL₂ A₁ A₂ τ

end KroneckerCorrelation

/-! ### Kronecker Composition of Complementary Sequence Sets -/

section KroneckerComposition

private lemma sum_prod_aperiodicAutoCorr_kroneckerProd_eq_zero
    {M₁ M₂ L₁ L₂ S₁ S₂ : ℕ} (hL₂ : 0 < L₂)
    {A₁ : Fin M₁ → Fin L₁ → ℂ} {A₂ : Fin M₂ → Fin L₂ → ℂ}
    (hA₁ : IsMultipleShiftComplementarySet M₁ L₁ S₁ A₁)
    (hA₂ : IsMultipleShiftComplementarySet M₂ L₂ S₂ A₂)
    (hdvd : S₂ ∣ L₂) (hcop : Nat.Coprime S₁ (L₂ / S₂))
    {τ : ℤ} (hτ : τ ≠ 0) (hdvd_τ : ((S₁ * S₂ : ℕ) : ℤ) ∣ τ) :
    ∑ γ : Fin M₁ × Fin M₂, aperiodicAutoCorr (kroneckerProd (A₁ γ.1) (A₂ γ.2)) τ = 0 := by
  rw [sum_aperiodicAutoCorr_kroneckerProd hL₂]
  rcases isMultipleShiftComplementarySet_iff.mp hA₁ with ⟨hS₁, hA₁_sum⟩
  rcases isMultipleShiftComplementarySet_iff.mp hA₂ with ⟨hS₂, hA₂_sum⟩
  rcases hdvd_τ with ⟨β, hτ_eq⟩
  have hβ_ne : β ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hτ_eq
    exact hτ hτ_eq
  set K₂ : ℕ := L₂ / S₂
  have hL₂_eq : (L₂ : ℤ) = (K₂ : ℤ) * (S₂ : ℤ) := by
    exact_mod_cast (Nat.div_mul_cancel hdvd).symm
  by_cases hK₂ : (K₂ : ℤ) ∣ β
  · rcases hK₂ with ⟨β₀, hβ_eq⟩
    have hβ₀_ne : β₀ ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hβ_eq
      exact hβ_ne hβ_eq
    have hτ_mul : τ = (β₀ * (S₁ : ℤ)) * (L₂ : ℤ) := by
      rw [hτ_eq, hβ_eq, hL₂_eq]
      push_cast
      ring
    have hL₂_dvd : (L₂ : ℤ) ∣ τ := ⟨β₀ * (S₁ : ℤ), by rw [mul_comm]; exact hτ_mul⟩
    have hdiv_eq : τ / (L₂ : ℤ) = β₀ * (S₁ : ℤ) := by
      rw [hτ_mul, Int.mul_ediv_cancel _ (by omega)]
    have hdiv_ne : τ / (L₂ : ℤ) ≠ 0 := by
      rw [hdiv_eq]
      exact mul_ne_zero hβ₀_ne (by omega)
    have hdiv_dvd : (S₁ : ℤ) ∣ τ / (L₂ : ℤ) := ⟨β₀, by rw [hdiv_eq, mul_comm]⟩
    have hsum₁ : ∑ γ₁ : Fin M₁, aperiodicAutoCorr (A₁ γ₁) (τ / (L₂ : ℤ)) = 0 :=
      hA₁_sum _ hdiv_ne hdiv_dvd
    simp [hsum₁, hL₂_dvd]
  · have hL₂_not_dvd : ¬ ((L₂ : ℤ) ∣ τ) := by
      rintro ⟨c, hc⟩
      have hmul : (β * (S₁ : ℤ)) * (S₂ : ℤ) = (c * (K₂ : ℤ)) * (S₂ : ℤ) := by
        have h1 : ((S₁ * S₂ : ℕ) : ℤ) * β = (L₂ : ℤ) * c := hτ_eq.symm.trans hc
        rw [hL₂_eq] at h1
        push_cast at h1
        linear_combination h1
      have hcancel : β * (S₁ : ℤ) = c * (K₂ : ℤ) := mul_right_cancel₀ (by omega) hmul
      have hK₂_dvd_mul : K₂ ∣ β.natAbs * S₁ := by
        have hzdvd : (K₂ : ℤ) ∣ β * (S₁ : ℤ) := ⟨c, by rw [hcancel, mul_comm]⟩
        have hndvd : K₂ ∣ (β * (S₁ : ℤ)).natAbs := Int.natCast_dvd.mp hzdvd
        simpa [Int.natAbs_mul] using hndvd
      have hK₂_dvd_abs : K₂ ∣ β.natAbs := hcop.symm.dvd_of_dvd_mul_right hK₂_dvd_mul
      exact hK₂ (Int.natCast_dvd.mpr hK₂_dvd_abs)
    have hR_ne : τ % (L₂ : ℤ) ≠ 0 := mt Int.dvd_iff_emod_eq_zero.mpr hL₂_not_dvd
    have hR_lt : τ % (L₂ : ℤ) < (L₂ : ℤ) := Int.emod_lt_of_pos τ (by omega)
    have hRL₂_ne : τ % (L₂ : ℤ) - (L₂ : ℤ) ≠ 0 := by omega
    have hS₂_τ : (S₂ : ℤ) ∣ τ := by
      refine ⟨(S₁ : ℤ) * β, ?_⟩
      rw [hτ_eq]
      push_cast
      ring
    have hS₂_L₂ : (S₂ : ℤ) ∣ (L₂ : ℤ) := Int.natCast_dvd_natCast.mpr hdvd
    have hS₂_R : (S₂ : ℤ) ∣ τ % (L₂ : ℤ) := by
      have hrem : τ % (L₂ : ℤ) = τ - (L₂ : ℤ) * (τ / (L₂ : ℤ)) := by
        linear_combination Int.mul_ediv_add_emod τ (L₂ : ℤ)
      rw [hrem]
      exact Int.dvd_sub hS₂_τ (dvd_mul_of_dvd_left hS₂_L₂ _)
    have hS₂_RL₂ : (S₂ : ℤ) ∣ τ % (L₂ : ℤ) - (L₂ : ℤ) := Int.dvd_sub hS₂_R hS₂_L₂
    have hsumR : ∑ γ₂ : Fin M₂, aperiodicAutoCorr (A₂ γ₂) (τ % (L₂ : ℤ)) = 0 :=
      hA₂_sum _ hR_ne hS₂_R
    have hsumRL₂ : ∑ γ₂ : Fin M₂, aperiodicAutoCorr (A₂ γ₂) (τ % (L₂ : ℤ) - (L₂ : ℤ)) = 0 :=
      hA₂_sum _ hRL₂_ne hS₂_RL₂
    simp [hsumR, hsumRL₂]

/-- Kronecker product composition for multiple shift complementary sets: if `A₁` is an
`(M₁, L₁, S₁)`-MSCS, `A₂` is an `(M₂, L₂, S₂)`-MSCS with `0 < L₂`, `S₂ ∣ L₂`, and
`Nat.Coprime S₁ (L₂ / S₂)`, then `kroneckerFamily A₁ A₂` is an
`(M₁ * M₂, L₁ * L₂, S₁ * S₂)`-MSCS. -/
theorem isMultipleShiftComplementarySet_kroneckerProd
    {M₁ M₂ L₁ L₂ S₁ S₂ : ℕ} (hL₂ : 0 < L₂)
    {A₁ : Fin M₁ → Fin L₁ → ℂ} {A₂ : Fin M₂ → Fin L₂ → ℂ}
    (hA₁ : IsMultipleShiftComplementarySet M₁ L₁ S₁ A₁)
    (hA₂ : IsMultipleShiftComplementarySet M₂ L₂ S₂ A₂)
    (hdvd : S₂ ∣ L₂) (hcop : Nat.Coprime S₁ (L₂ / S₂)) :
    IsMultipleShiftComplementarySet (M₁ * M₂) (L₁ * L₂) (S₁ * S₂) (kroneckerFamily A₁ A₂) := by
  rw [isMultipleShiftComplementarySet_iff]
  refine ⟨Nat.mul_pos (isMultipleShiftComplementarySet_iff.mp hA₁).1
    (isMultipleShiftComplementarySet_iff.mp hA₂).1, fun τ hτ hdvd_τ ↦ ?_⟩
  have hsum :
      (∑ γ : Fin M₁ × Fin M₂,
        aperiodicAutoCorr (kroneckerFamily A₁ A₂ (finProdEquiv M₁ M₂ γ)) τ) =
      ∑ γ : Fin (M₁ * M₂), aperiodicAutoCorr (kroneckerFamily A₁ A₂ γ) τ :=
    Fintype.sum_equiv (finProdEquiv M₁ M₂) _ _ fun _ ↦ rfl
  rw [← hsum]
  simp_rw [kroneckerFamily_finProdEquiv]
  exact sum_prod_aperiodicAutoCorr_kroneckerProd_eq_zero hL₂ hA₁ hA₂ hdvd hcop hτ hdvd_τ

/-- Kronecker product composition for Golay complementary sets: if `A₁` is an `(M₁, L₁)`-GCS
and `A₂` is an `(M₂, L₂)`-GCS with `0 < L₂`, then `kroneckerFamily A₁ A₂` is an
`(M₁ * M₂, L₁ * L₂)`-GCS. -/
theorem isGolayComplementarySet_kroneckerProd
    {M₁ M₂ L₁ L₂ : ℕ} (hL₂ : 0 < L₂)
    {A₁ : Fin M₁ → Fin L₁ → ℂ} {A₂ : Fin M₂ → Fin L₂ → ℂ}
    (hA₁ : IsGolayComplementarySet A₁) (hA₂ : IsGolayComplementarySet A₂) :
    IsGolayComplementarySet (kroneckerFamily A₁ A₂) := by
  rw [← isMultipleShiftComplementarySet_one_iff]
  have h1 : (1 : ℕ) * 1 = 1 := rfl
  rw [← h1]
  exact isMultipleShiftComplementarySet_kroneckerProd hL₂
    (isMultipleShiftComplementarySet_one_iff.mpr hA₁)
    (isMultipleShiftComplementarySet_one_iff.mpr hA₂)
    (one_dvd L₂) (Nat.coprime_one_left _)

/-- Singleton Kronecker lift: for any single sequence `a₁ : Fin S₁ → ℂ` (`0 < S₁`) and any
`(M₂, L₂)`-GCS `A₂` (`0 < L₂`) with `Nat.Coprime S₁ L₂`, the family
`γ ↦ kroneckerProd a₁ (A₂ γ)` is an `(M₂, S₁ * L₂, S₁)`-MSCS. -/
theorem isMultipleShiftComplementarySet_kroneckerProd_singleton
    {M₂ S₁ L₂ : ℕ} (hS₁ : 0 < S₁) (hL₂ : 0 < L₂)
    (a₁ : Fin S₁ → ℂ) {A₂ : Fin M₂ → Fin L₂ → ℂ}
    (hA₂ : IsGolayComplementarySet A₂) (hcop : Nat.Coprime S₁ L₂) :
    IsMultipleShiftComplementarySet M₂ (S₁ * L₂) S₁ (fun γ ↦ kroneckerProd a₁ (A₂ γ)) := by
  have hA₁ : IsMultipleShiftComplementarySet 1 S₁ S₁ (fun _ : Fin 1 ↦ a₁) := by
    rw [isMultipleShiftComplementarySet_iff_pos]
    refine ⟨hS₁, fun τ hτ₀ hτS₁ hdvd_τ ↦ ?_⟩
    have hle : (S₁ : ℤ) ≤ τ := Int.le_of_dvd hτ₀ hdvd_τ
    omega
  rw [isMultipleShiftComplementarySet_iff]
  refine ⟨hS₁, fun τ hτ hdvd_τ ↦ ?_⟩
  have hprod :
      (∑ γ : Fin 1 × Fin M₂, aperiodicAutoCorr (kroneckerProd a₁ (A₂ γ.2)) τ) = 0 := by
    have hdvd_τ' : ((S₁ * 1 : ℕ) : ℤ) ∣ τ := by simpa using hdvd_τ
    have hcop' : Nat.Coprime S₁ (L₂ / 1) := by simpa using hcop
    exact sum_prod_aperiodicAutoCorr_kroneckerProd_eq_zero hL₂ hA₁
      (isMultipleShiftComplementarySet_one_iff.mpr hA₂) (one_dvd L₂) hcop' hτ hdvd_τ'
  simpa [Fintype.sum_prod_type] using hprod

end KroneckerComposition

/-! ### Concrete Length-`4` and Length-`6` Benchmark Witnesses -/

section Witnesses

/-- Canonical length-`2` Golay complementary pair `golayPairTwo` packaged as a `2`-sequence
family `Fin 2 → Fin 2 → ℂ`. -/
def golaySetTwo : Fin 2 → Fin 2 → ℂ :=
  Fin.cases golayPairTwo.1 (fun _ ↦ golayPairTwo.2)

/-- Definitional unfolding equation for `PaperLib.InformationTheory.ComplementarySeq.golaySetTwo`.
-/
theorem golaySetTwo_def :
    golaySetTwo = (Fin.cases golayPairTwo.1 (fun _ ↦ golayPairTwo.2) : Fin 2 → Fin 2 → ℂ) := by
  rfl

/-- `PaperLib.InformationTheory.ComplementarySeq.golaySetTwo` is a `(2, 2)`-Golay complementary set.
-/
theorem isGolayComplementarySet_golaySetTwo :
    IsGolayComplementarySet golaySetTwo := by
  rw [golaySetTwo_def, ← isGolayComplementaryPair_def]
  exact isGolayComplementaryPair_golayPairTwo

/-- Concrete `(4, 4)`-Golay complementary set obtained as the Kronecker self-product of
`PaperLib.InformationTheory.ComplementarySeq.golaySetTwo`. -/
theorem isGolayComplementarySet_kronecker_four :
    IsGolayComplementarySet (kroneckerFamily golaySetTwo golaySetTwo) :=
  isGolayComplementarySet_kroneckerProd (by decide)
    isGolayComplementarySet_golaySetTwo isGolayComplementarySet_golaySetTwo

/-- Concrete `(2, 6, 3)`-multiple shift complementary set obtained by lifting the constant-one
sequence of length `3` against `PaperLib.InformationTheory.ComplementarySeq.golaySetTwo`. -/
theorem isMultipleShiftComplementarySet_kronecker_six :
    IsMultipleShiftComplementarySet 2 (3 * 2) 3
      (fun γ ↦ kroneckerProd (fun _ : Fin 3 ↦ (1 : ℂ)) (golaySetTwo γ)) :=
  isMultipleShiftComplementarySet_kroneckerProd_singleton (by decide) (by decide)
    (fun _ : Fin 3 ↦ (1 : ℂ)) isGolayComplementarySet_golaySetTwo (by decide)

end Witnesses

end PaperLib.InformationTheory.ComplementarySeq
