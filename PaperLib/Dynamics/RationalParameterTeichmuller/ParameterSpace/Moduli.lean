module

public import PaperLib.Dynamics.RationalParameterTeichmuller.ParameterSpace.Basic

/-!
# Field Resultant Criterion, Rational Map Moduli, and Concrete Quadratic Witnesses

This module builds on `PaperLib.Dynamics.RationalParameterTeichmuller.ParameterSpace.Basic` to
establish the field resultant coprimality criterion
`Polynomial.isRationalMapPair_iff_resultant_ne_zero`, invariance of `IsRationalMapPair` and
equivariance of `Polynomial.evalP1` under `Polynomial.pairMobiusConj`, the projective parameter
space `Dynamics.RatMap d K`, moduli space `Dynamics.RationalModuli d K`, automorphism stabilizer
`Dynamics.RatMap.autGroup`, equivariance of evaluation, fixed points, and iteration, the stabilizer
conjugacy isomorphism `Dynamics.RatMap.autGroupMulEquiv`, and concrete quadratic witnesses over
$\mathbb{Q}$.

## Main declarations
- `Polynomial.isRationalMapPair_iff_resultant_ne_zero`,
  `Polynomial.IsRationalMapPair.pairMobiusConj`, `Polynomial.IsRationalMapPair.C_mul_unit`,
  `Polynomial.evalP1_pairMobiusConj`.
- `Dynamics.RatPair`, `Dynamics.ratPairSetoid`, `Dynamics.RatMap`, `Dynamics.RatMap.mkPair`,
  `Dynamics.RatMap.evalP1`, `Dynamics.RatMap.fixedPoints`, `Dynamics.RatMap.iterate`,
  `Dynamics.IsMobiusConjugate`, `Dynamics.RationalModuli`, `Dynamics.RatMap.toModuli`,
  `Dynamics.RatMap.autGroup`, `Dynamics.RatMap.evalP1_smul_apply`, `Dynamics.RatMap.iterate_smul`,
  `Dynamics.RatMap.autGroup_smul`, `Dynamics.RatMap.autGroupMulEquiv`.
- `Dynamics.swapGL`, `Dynamics.swapPGL`, `Dynamics.ratMapSq`, `Dynamics.ratMapSqAddX`,
  `Dynamics.ratMapSqAddOne`, `Dynamics.swapPGL_mem_autGroup_ratMapSq`,
  `Dynamics.swapPGL_notMem_autGroup_ratMapSqAddX`,
  `Dynamics.not_isMobiusConjugate_ratMapSq_ratMapSqAddOne`,
  `Dynamics.instNontrivialRationalModuliTwoRat`.
-/

@[expose] public section

open scoped Matrix MatrixGroups Pointwise Polynomial

namespace Polynomial

section FieldCriteriaAndEvaluation
variable {K : Type*} [Field K]

/-- Over a field $K$ for $d \ge 1$ and arbitrary $p, q \in K[X]$ (without prior degree assumptions),
$(p, q)$ is a coprime rational map pair of formal degree $d$ iff $\deg p, \deg q \le d$ and
$\mathrm{Res}_{d, d}(p, q) \neq 0$. -/
theorem isRationalMapPair_iff_resultant_ne_zero {d : ℕ} (hd : 1 ≤ d) (p q : K[X]) :
    IsRationalMapPair d p q ↔
      p.natDegree ≤ d ∧ q.natDegree ≤ d ∧ resultant p q d d ≠ 0 := by
  refine ⟨fun h ↦ ⟨h.natDegree_left_le, h.natDegree_right_le, ?_⟩, fun ⟨hp, hq, hres⟩ ↦ ?_⟩
  · have hmax := h.max_natDegree
    rcases max_choice p.natDegree q.natDegree with hdeg | hdeg
    · have hpd : p.natDegree = d := hdeg.symm.trans hmax
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h.natDegree_right_le
      have hp0 : p ≠ 0 := fun hp0 ↦ by simp [hp0] at hpd; omega
      have hpad : resultant p q p.natDegree (q.natDegree + k) =
          p.leadingCoeff ^ k * resultant p q p.natDegree q.natDegree := by
        rw [resultant_add_right_deg _ _ _ _ _ le_rfl, coeff_natDegree]
      have hmul_ne := mul_ne_zero (pow_ne_zero k (leadingCoeff_ne_zero.mpr hp0))
        (resultant_ne_zero p q h.isCoprime)
      rwa [← hpad, hpd, ← hk] at hmul_ne
    · have hqd : q.natDegree = d := hdeg.symm.trans hmax
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h.natDegree_left_le
      have hq0 : q ≠ 0 := fun hq0 ↦ by simp [hq0] at hqd; omega
      have hpad : resultant p q (p.natDegree + k) q.natDegree =
          ((-1 : K) ^ (q.natDegree * k) * q.leadingCoeff ^ k) *
            resultant p q p.natDegree q.natDegree := by
        rw [resultant_add_left_deg _ _ _ _ _ le_rfl, coeff_natDegree]
      have hsign_ne : (-1 : K) ^ (q.natDegree * k) ≠ 0 :=
        pow_ne_zero (q.natDegree * k) (neg_ne_zero.mpr one_ne_zero)
      have hmul_ne := mul_ne_zero
        (mul_ne_zero hsign_ne (pow_ne_zero k (leadingCoeff_ne_zero.mpr hq0)))
        (resultant_ne_zero p q h.isCoprime)
      rwa [← hpad, hqd, ← hk] at hmul_ne
  · have hmax : max p.natDegree q.natDegree = d := le_antisymm (max_le hp hq) (by
      by_contra! hlt
      exact hres (resultant_eq_zero_of_lt_lt p q d d (max_lt_iff.mp hlt).1 (max_lt_iff.mp hlt).2))
    have hne : p ≠ 0 ∨ q ≠ 0 := by
      by_contra! h0; rcases h0 with ⟨rfl, rfl⟩; simp at hmax; omega
    obtain ⟨u, v, _, _, huv⟩ := exists_mul_add_mul_eq_C_resultant p q hp hq (Or.inl (by omega))
    refine ⟨hne, hmax, C (resultant p q d d)⁻¹ * u, C (resultant p q d d)⁻¹ * v, ?_⟩
    calc C (resultant p q d d)⁻¹ * u * p + C (resultant p q d d)⁻¹ * v * q
        = C (resultant p q d d)⁻¹ * (p * u + q * v) := by ring
      _ = C (resultant p q d d)⁻¹ * C (resultant p q d d) := by rw [huv]
      _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hres, C_1]

private lemma isRationalMapPair_zero_iff {p q : K[X]} :
    IsRationalMapPair 0 p q ↔ (p ≠ 0 ∨ q ≠ 0) ∧ p.natDegree = 0 ∧ q.natDegree = 0 := by
  refine ⟨fun h ↦ ⟨h.1, Nat.eq_zero_of_le_zero h.natDegree_left_le,
    Nat.eq_zero_of_le_zero h.natDegree_right_le⟩, fun ⟨hne, hp0, hq0⟩ ↦ ⟨hne, by omega, ?_⟩⟩
  rcases hne with hp | hq
  · obtain ⟨a, rfl⟩ := natDegree_eq_zero.mp hp0
    have ha : a ≠ 0 := fun ha0 ↦ hp (by simp [ha0])
    exact ⟨C a⁻¹, 0, by rw [← C_mul, inv_mul_cancel₀ ha, C_1, zero_mul, add_zero]⟩
  · obtain ⟨b, rfl⟩ := natDegree_eq_zero.mp hq0
    have hb : b ≠ 0 := fun hb0 ↦ hq (by simp [hb0])
    exact ⟨0, C b⁻¹, by rw [← C_mul, inv_mul_cancel₀ hb, C_1, zero_mul, zero_add]⟩

/-- For every $d \in \mathbb{N}$ and $g \in \mathrm{GL}_2(K)$, `Polynomial.pairMobiusConj` preserves
`Polynomial.IsRationalMapPair`. -/
theorem IsRationalMapPair.pairMobiusConj {d : ℕ} {p q : K[X]}
    (h : IsRationalMapPair d p q) (g : GL (Fin 2) K) :
    IsRationalMapPair d (Polynomial.pairMobiusConj d g (p, q)).1
      (Polynomial.pairMobiusConj d g (p, q)).2 := by
  rcases eq_or_ne d 0 with rfl | hd0
  · rw [isRationalMapPair_zero_iff] at h ⊢; rcases h with ⟨hne, hp0, hq0⟩
    refine ⟨?_, Nat.eq_zero_of_le_zero (natDegree_pairMobiusConj_fst_le 0 g (p, q)),
      Nat.eq_zero_of_le_zero (natDegree_pairMobiusConj_snd_le 0 g (p, q))⟩
    by_contra! hc
    have hback := congrArg (Polynomial.pairMobiusConj 0 g⁻¹)
      (Prod.ext hc.1 hc.2 : Polynomial.pairMobiusConj 0 g (p, q) = (0, 0))
    rw [← pairMobiusConj_mul, inv_mul_cancel, pairMobiusConj_one (pq := (p, q)) hp0.le hq0.le,
      show Polynomial.pairMobiusConj 0 g⁻¹ (0, 0) = (0, 0) from Prod.ext (by simp) (by simp)]
      at hback
    exact hne.elim (fun hp ↦ hp (congrArg Prod.fst hback)) (fun hq ↦ hq (congrArg Prod.snd hback))
  · rw [isRationalMapPair_iff_resultant_ne_zero (Nat.one_le_iff_ne_zero.mpr hd0)] at h ⊢
    refine ⟨natDegree_pairMobiusConj_fst_le d g (p, q),
      natDegree_pairMobiusConj_snd_le d g (p, q), ?_⟩
    rw [resultant_pairMobiusConj g h.1 h.2.1]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero d (Units.ne_zero g.det))
      (pow_ne_zero (d ^ 2) (Units.ne_zero (g⁻¹).det))) h.2.2

/-- Scaling $(p, q)$ by $u \in K^\times$ preserves `Polynomial.IsRationalMapPair`. -/
lemma IsRationalMapPair.C_mul_unit {d : ℕ} {p q : K[X]}
    (h : IsRationalMapPair d p q) (u : Kˣ) :
    IsRationalMapPair d (C (u : K) * p) (C (u : K) * q) :=
  ⟨h.ne_zero_or_ne_zero.imp (mul_ne_zero (C_ne_zero.mpr u.ne_zero))
      (mul_ne_zero (C_ne_zero.mpr u.ne_zero)),
    by rw [natDegree_C_mul u.ne_zero, natDegree_C_mul u.ne_zero, h.max_natDegree],
    (isCoprime_mul_unit_left_left (isUnit_C.mpr u.isUnit) p _).mpr
      ((isCoprime_mul_unit_left_right (isUnit_C.mpr u.isUnit) p q).mpr h.isCoprime)⟩

private lemma aeval_homogenize_mobiusNum (M : Matrix (Fin 2) (Fin 2) K) (v : Fin 2 → K) :
    MvPolynomial.aeval v ((mobiusNum M).homogenize 1) = M 0 0 * v 0 + M 0 1 * v 1 := by
  rw [mobiusNum_def, homogenize_add, homogenize_C_mul, homogenize_X one_ne_zero, homogenize_C]
  simp

private lemma aeval_homogenize_mobiusDen (M : Matrix (Fin 2) (Fin 2) K) (v : Fin 2 → K) :
    MvPolynomial.aeval v ((mobiusDen M).homogenize 1) = M 1 0 * v 0 + M 1 1 * v 1 := by
  rw [mobiusDen_def, homogenize_add, homogenize_C_mul, homogenize_X one_ne_zero, homogenize_C]
  simp

private lemma evalP1_mobiusNum_mobiusDen (g : GL (Fin 2) K) (z : P1 K) :
    evalP1 K 1 (mobiusNum (g : Matrix (Fin 2) (Fin 2) K))
      (mobiusDen (g : Matrix (Fin 2) (Fin 2) K)) z = g • z := by
  rw [evalP1_def, MvPolynomial.homEvalP1_def, aeval_homogenize_mobiusNum,
    aeval_homogenize_mobiusDen, P1.smul_eq_mkHom]

private lemma hasNoCommonProjRoot_mobius (g : GL (Fin 2) K) :
    MvPolynomial.HasNoCommonProjRoot K
      ((mobiusNum (g : Matrix (Fin 2) (Fin 2) K)).homogenize 1)
      ((mobiusDen (g : Matrix (Fin 2) (Fin 2) K)).homogenize 1) := by
  rw [MvPolynomial.hasNoCommonProjRoot_iff]; intro z w hz hw
  rw [aeval_homogenize_mobiusNum] at hz; rw [aeval_homogenize_mobiusDen] at hw
  have hgv : (g : Matrix (Fin 2) (Fin 2) K) *ᵥ ![z, w] = 0 := by
    rw [Matrix.mulVec_fin_two]; ext i; fin_cases i <;> [exact hz; exact hw]
  have hv0 : (![z, w] : Fin 2 → K) = 0 := by
    have hinv := congrArg ((↑g⁻¹ : Matrix (Fin 2) (Fin 2) K) *ᵥ ·) hgv
    rwa [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
  exact ⟨congrFun hv0 0, congrFun hv0 1⟩

private lemma evalP1_pairLeftAct (d : ℕ) (g : GL (Fin 2) K) (p q : K[X])
    (h : MvPolynomial.HasNoCommonProjRoot K (p.homogenize d) (q.homogenize d)) (z : P1 K) :
    evalP1 K d (pairLeftAct (g : Matrix (Fin 2) (Fin 2) K) (p, q)).1
      (pairLeftAct (g : Matrix (Fin 2) (Fin 2) K) (p, q)).2 z = g • evalP1 K d p q z := by
  have h1 : (pairLeftAct (g : Matrix (Fin 2) (Fin 2) K) (p, q)).1.homogenize d =
      MvPolynomial.mvComp ((mobiusNum (g : Matrix (Fin 2) (Fin 2) K)).homogenize 1)
        (p.homogenize d) (q.homogenize d) := by
    rw [pairLeftAct_fst, mobiusNum_def, homogenize_add, homogenize_C_mul, homogenize_C_mul,
      homogenize_add, homogenize_C_mul, homogenize_X one_ne_zero, homogenize_C]; simp
  have h2 : (pairLeftAct (g : Matrix (Fin 2) (Fin 2) K) (p, q)).2.homogenize d =
      MvPolynomial.mvComp ((mobiusDen (g : Matrix (Fin 2) (Fin 2) K)).homogenize 1)
        (p.homogenize d) (q.homogenize d) := by
    rw [pairLeftAct_snd, mobiusDen_def, homogenize_add, homogenize_C_mul, homogenize_C_mul,
      homogenize_add, homogenize_C_mul, homogenize_X one_ne_zero, homogenize_C]; simp
  rw [evalP1_def, h1, h2, MvPolynomial.homEvalP1_mvComp (isHomogeneous_homogenize _)
    (isHomogeneous_homogenize _) h, ← evalP1_def, ← evalP1_def, evalP1_mobiusNum_mobiusDen]

private lemma evalP1_pairRightComp (d : ℕ) (p q : K[X]) (g : GL (Fin 2) K) (z : P1 K) :
    evalP1 K d (pairRightComp d (p, q) (g : Matrix (Fin 2) (Fin 2) K)).1
      (pairRightComp d (p, q) (g : Matrix (Fin 2) (Fin 2) K)).2 z = evalP1 K d p q (g • z) := by
  have h1 := homogenize_homComp d 1 p (natDegree_mobiusNum_le (g : Matrix (Fin 2) (Fin 2) K))
    (natDegree_mobiusDen_le (g : Matrix (Fin 2) (Fin 2) K))
  have h2 := homogenize_homComp d 1 q (natDegree_mobiusNum_le (g : Matrix (Fin 2) (Fin 2) K))
    (natDegree_mobiusDen_le (g : Matrix (Fin 2) (Fin 2) K))
  rw [mul_one] at h1 h2
  rw [evalP1_def, pairRightComp_fst, pairRightComp_snd, h1, h2,
    MvPolynomial.homEvalP1_mvComp (isHomogeneous_homogenize p) (isHomogeneous_homogenize q)
      (hasNoCommonProjRoot_mobius g), ← evalP1_def, ← evalP1_def, evalP1_mobiusNum_mobiusDen]

/-- Pair-level equivariance of `Polynomial.evalP1` under `Polynomial.pairMobiusConj`. -/
theorem evalP1_pairMobiusConj {d : ℕ} {p q : K[X]} (h : IsRationalMapPair d p q)
    (g : GL (Fin 2) K) (z : P1 K) :
    evalP1 K d (pairMobiusConj d g (p, q)).1 (pairMobiusConj d g (p, q)).2 (g • z) =
      g • evalP1 K d p q z := by
  have hrc : MvPolynomial.HasNoCommonProjRoot K
      ((pairRightComp d (p, q) (↑g⁻¹ : Matrix (Fin 2) (Fin 2) K)).1.homogenize d)
      ((pairRightComp d (p, q) (↑g⁻¹ : Matrix (Fin 2) (Fin 2) K)).2.homogenize d) := by
    rw [MvPolynomial.hasNoCommonProjRoot_iff]; intro x y hx hy
    have h1 := homogenize_homComp d 1 p (natDegree_mobiusNum_le (↑g⁻¹ : Matrix (Fin 2) (Fin 2) K))
      (natDegree_mobiusDen_le (↑g⁻¹ : Matrix (Fin 2) (Fin 2) K))
    have h2 := homogenize_homComp d 1 q (natDegree_mobiusNum_le (↑g⁻¹ : Matrix (Fin 2) (Fin 2) K))
      (natDegree_mobiusDen_le (↑g⁻¹ : Matrix (Fin 2) (Fin 2) K))
    rw [mul_one] at h1 h2
    rw [pairRightComp_fst, h1, MvPolynomial.aeval_mvComp] at hx
    rw [pairRightComp_snd, h2, MvPolynomial.aeval_mvComp] at hy
    have h0 := h.hasNoCommonProjRoot _ _ hx hy
    exact hasNoCommonProjRoot_mobius g⁻¹ x y h0.1 h0.2
  rw [pairMobiusConj_def, evalP1_pairLeftAct d g _ _ hrc, evalP1_pairRightComp, inv_smul_smul]

end FieldCriteriaAndEvaluation
end Polynomial

namespace Dynamics

section RatMapAndModuli
open Polynomial

/-- Subtype of coprime rational map pairs $(p, q) \in K[X]^2$ of formal degree $d$. -/
abbrev RatPair (d : ℕ) (K : Type*) [Field K] : Type _ :=
  {pq : K[X] × K[X] // IsRationalMapPair d pq.1 pq.2}

/-- Projective equivalence setoid on degree-$d$ rational map pairs over $K$. -/
def ratPairSetoid (d : ℕ) (K : Type*) [Field K] : Setoid (RatPair d K) where
  r pq₁ pq₂ := ∃ u : Kˣ, pq₂.val.1 = C (u : K) * pq₁.val.1 ∧ pq₂.val.2 = C (u : K) * pq₁.val.2
  iseqv := {
    refl _ := ⟨1, by simp, by simp⟩
    symm := fun ⟨u, hp, hq⟩ ↦
      ⟨u⁻¹, by rw [hp, ← mul_assoc, ← C_mul, Units.inv_mul, C_1, one_mul],
        by rw [hq, ← mul_assoc, ← C_mul, Units.inv_mul, C_1, one_mul]⟩
    trans := fun ⟨u₁, hp₁, hq₁⟩ ⟨u₂, hp₂, hq₂⟩ ↦
      ⟨u₂ * u₁, by rw [hp₂, hp₁, ← mul_assoc, ← C_mul, Units.val_mul],
        by rw [hq₂, hq₁, ← mul_assoc, ← C_mul, Units.val_mul]⟩ }

/-- Two degree-$d$ rational map pairs are projectively equivalent iff related by a unit scalar. -/
@[simp, grind =] lemma ratPairSetoid_rel_iff {d : ℕ} {K : Type*} [Field K]
    (pq₁ pq₂ : RatPair d K) : (ratPairSetoid d K).r pq₁ pq₂ ↔
      ∃ u : Kˣ, pq₂.val.1 = C (u : K) * pq₁.val.1 ∧ pq₂.val.2 = C (u : K) * pq₁.val.2 := Iff.rfl

/-- Parameter space $\mathrm{Rat}_d(K)$ of degree-$d$ rational maps over a field $K$. -/
def RatMap (d : ℕ) (K : Type*) [Field K] : Type _ := Quotient (ratPairSetoid d K)

namespace RatMap
variable {K : Type*} [Field K] {d : ℕ}

/-- Projective class $[p : q]_d \in \mathrm{Rat}_d(K)$ of a rational map pair $(p, q)$. -/
def mkPair (p q : K[X]) (h : IsRationalMapPair d p q) : RatMap d K :=
  Quotient.mk (ratPairSetoid d K) ⟨(p, q), h⟩

/-- Induction principle for `Dynamics.RatMap` reducing to representative pairs $(p, q)$. -/
@[elab_as_elim, cases_eliminator]
lemma induction_on {motive : RatMap d K → Prop} (f : RatMap d K)
    (mk : ∀ (p q : K[X]) (h : IsRationalMapPair d p q), motive (mkPair p q h)) : motive f :=
  Quotient.inductionOn f fun ⟨⟨p, q⟩, h⟩ ↦ mk p q h

/-- Two pairs determine the same element of $\mathrm{Rat}_d(K)$ iff related by $K^\times$. -/
@[simp] lemma mkPair_eq_mkPair_iff {p₁ q₁ p₂ q₂ : K[X]}
    (h₁ : IsRationalMapPair d p₁ q₁) (h₂ : IsRationalMapPair d p₂ q₂) :
    mkPair p₁ q₁ h₁ = mkPair p₂ q₂ h₂ ↔ ∃ u : Kˣ, p₂ = C (u : K) * p₁ ∧ q₂ = C (u : K) * q₁ :=
  Quotient.eq

/-- Rescaling both components of $(p, q)$ by $u \in K^\times$ leaves `RatMap.mkPair` unchanged. -/
lemma mkPair_C_mul_unit (p q : K[X]) (u : Kˣ) (h : IsRationalMapPair d p q)
    (hu : IsRationalMapPair d (C (u : K) * p) (C (u : K) * q)) :
    mkPair (C (u : K) * p) (C (u : K) * q) hu = mkPair p q h :=
  (mkPair_eq_mkPair_iff _ _).mpr
    ⟨u⁻¹, by rw [← mul_assoc, ← C_mul, Units.inv_mul, C_1, one_mul],
      by rw [← mul_assoc, ← C_mul, Units.inv_mul, C_1, one_mul]⟩

/-- For $d \ge 1$ over any field $K$, $\mathrm{Rat}_d(K)$ is nontrivial. -/
lemma nontrivial_of_one_le (hd : 1 ≤ d) : Nontrivial (RatMap d K) := by
  have hd_pos : 0 < d := hd
  have h1 : IsRationalMapPair d (X ^ d : K[X]) 1 :=
    (isRationalMapPair_iff d _ _).mpr ⟨Or.inr one_ne_zero, by simp, isCoprime_one_right⟩
  have hdeg : (X ^ d + 1 : K[X]).natDegree = d := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by simpa using hd_pos), natDegree_X_pow]
  have h2 : IsRationalMapPair d (X ^ d + 1 : K[X]) 1 :=
    (isRationalMapPair_iff d _ _).mpr ⟨Or.inr one_ne_zero, by simp [hdeg], isCoprime_one_right⟩
  refine ⟨⟨mkPair (X ^ d) 1 h1, mkPair (X ^ d + 1) 1 h2, ?_⟩⟩
  rw [ne_eq, mkPair_eq_mkPair_iff]; rintro ⟨u, hp, hq⟩
  have hu1 : (u : K) = 1 := by simpa using congrArg (fun f : K[X] ↦ f.coeff 0) hq.symm
  have hp0 := congrArg (fun f : K[X] ↦ f.coeff 0) hp
  simp [hu1, coeff_X_pow, hd_pos.ne] at hp0

/-- Non-degeneracy of $\mathrm{Rat}_{m + 1}(K)$ over any field $K$. -/
instance instNontrivialSucc (m : ℕ) : Nontrivial (RatMap (m + 1) K) :=
  nontrivial_of_one_le (Nat.succ_pos m)

/-- Projective evaluation $\mathrm{eval}(f) : \mathbb{P}^1(K) \to \mathbb{P}^1(K)$. -/
noncomputable def evalP1 (f : RatMap d K) : P1 K → P1 K :=
  Quotient.liftOn f (fun pq ↦ Polynomial.evalP1 K d pq.val.1 pq.val.2) fun pq₁ _ ⟨u, hp, hq⟩ ↦ by
    funext z; rw [hp, hq, Polynomial.evalP1_C_mul d pq₁.val.1 pq₁.val.2 u.ne_zero z]

/-- Evaluation of `[p : q]_d` on `z ∈ P1 K` agrees with `Polynomial.evalP1 K d p q z`. -/
@[simp, grind =] lemma evalP1_mkPair (p q : K[X]) (h : IsRationalMapPair d p q) (z : P1 K) :
    (mkPair p q h).evalP1 z = Polynomial.evalP1 K d p q z := rfl

/-- Fixed-point locus $\mathrm{Fix}(f) := \{z \in \mathbb{P}^1(K) \mid \mathrm{eval}(f)(z) =
z\}$. -/
noncomputable def fixedPoints (f : RatMap d K) : Set (P1 K) := Function.fixedPoints f.evalP1

/-- Definitional unfolding of `Dynamics.RatMap.fixedPoints`. -/
lemma fixedPoints_def (f : RatMap d K) : f.fixedPoints = Function.fixedPoints f.evalP1 := rfl

/-- A point $z \in \mathbb{P}^1(K)$ belongs to `f.fixedPoints` iff `f.evalP1 z = z`. -/
@[simp, grind =] lemma mem_fixedPoints_iff (f : RatMap d K) (z : P1 K) :
    z ∈ f.fixedPoints ↔ f.evalP1 z = z := Iff.rfl

/-- The $n$-th dynamical iterate $f^{[n]} \in \mathrm{Rat}_{d^n}(K)$ of $f$. -/
noncomputable def iterate (f : RatMap d K) (n : ℕ) : RatMap (d ^ n) K :=
  Quotient.liftOn f
    (fun pq ↦ mkPair (iterateP d pq.val.1 pq.val.2 n) (iterateQ d pq.val.1 pq.val.2 n)
        (pq.property.iterate n))
    fun _ _ ⟨u, hp, hq⟩ ↦ (mkPair_eq_mkPair_iff _ _).mpr
      ⟨u ^ Nat.geomSumExp d n, by simp [hp, hq, iterateP_C_mul], by simp [hp, hq, iterateQ_C_mul]⟩

/-- The `n`-th iterate of `[p : q]_d` is represented by `(iterateP d p q n, iterateQ d p q n)`. -/
@[simp, grind =] lemma iterate_mkPair (p q : K[X]) (h : IsRationalMapPair d p q) (n : ℕ) :
    (mkPair p q h).iterate n = mkPair (iterateP d p q n) (iterateQ d p q n) (h.iterate n) := rfl

/-- Projective evaluation of $f^{[n]} \in \mathrm{Rat}_{d^n}(K)$ equals `f.evalP1^[n]`. -/
@[simp] theorem evalP1_iterate (f : RatMap d K) (n : ℕ) : (f.iterate n).evalP1 = f.evalP1^[n] := by
  induction f using RatMap.induction_on with | mk p q h =>
  funext z; exact Polynomial.evalP1_iterate h n z

/-- Left action of $\mathrm{GL}_2(K)$ on $\mathrm{Rat}_d(K)$ by degree-$d$ Möbius conjugation. -/
noncomputable instance instMulActionGL : MulAction (GL (Fin 2) K) (RatMap d K) where
  smul g f := Quotient.liftOn f
    (fun pq ↦ mkPair (pairMobiusConj d g pq.val).1 (pairMobiusConj d g pq.val).2
      (pq.property.pairMobiusConj g))
    fun pq₁ pq₂ ⟨u, hp, hq⟩ ↦ by
      have hsc := pairMobiusConj_C_mul d g (u : K) pq₁.val
      have hpq : pq₂.val = (C (u : K) * pq₁.val.1, C (u : K) * pq₁.val.2) := Prod.ext hp hq
      exact (mkPair_eq_mkPair_iff _ _).mpr
        ⟨u, by rw [hpq, congrArg Prod.fst hsc], by rw [hpq, congrArg Prod.snd hsc]⟩
  one_smul f := by
    induction f using RatMap.induction_on with | mk p q h =>
    change mkPair (pairMobiusConj d 1 (p, q)).1 (pairMobiusConj d 1 (p, q)).2 _ = mkPair p q h
    have h1 := pairMobiusConj_one (pq := (p, q)) h.natDegree_left_le h.natDegree_right_le
    exact (mkPair_eq_mkPair_iff _ _).mpr ⟨1,
      by rw [Units.val_one, C_1, one_mul, congrArg Prod.fst h1],
      by rw [Units.val_one, C_1, one_mul, congrArg Prod.snd h1]⟩
  mul_smul g₁ g₂ f := by
    induction f using RatMap.induction_on with | mk p q h =>
    change mkPair (pairMobiusConj d (g₁ * g₂) (p, q)).1 (pairMobiusConj d (g₁ * g₂) (p, q)).2 _ =
      mkPair (pairMobiusConj d g₁ (pairMobiusConj d g₂ (p, q))).1
        (pairMobiusConj d g₁ (pairMobiusConj d g₂ (p, q))).2 _
    have hm := pairMobiusConj_mul d g₁ g₂ (p, q)
    exact (mkPair_eq_mkPair_iff _ _).mpr ⟨1,
      by rw [Units.val_one, C_1, one_mul, congrArg Prod.fst hm],
      by rw [Units.val_one, C_1, one_mul, congrArg Prod.snd hm]⟩

/-- Action of $g \in \mathrm{GL}_2(K)$ on `[p : q]_d` is represented by `pairMobiusConj d g`. -/
@[simp] lemma gl_smul_mkPair (g : GL (Fin 2) K) (p q : K[X]) (h : IsRationalMapPair d p q) :
    g • mkPair p q h =
      mkPair (pairMobiusConj d g (p, q)).1 (pairMobiusConj d g (p, q)).2 (h.pairMobiusConj g) := rfl

/-- Central scalar matrices $u I_2 \in \mathrm{GL}_2(K)$ act trivially on $\mathrm{Rat}_d(K)$. -/
@[simp] lemma scalar_gl_smul (u : Kˣ) (f : RatMap d K) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) u • f = f := by
  induction f using RatMap.induction_on with | mk p q h =>
  rw [gl_smul_mkPair, mkPair_eq_mkPair_iff]
  have hsc := pairMobiusConj_scalar u (pq := (p, q)) h.natDegree_left_le h.natDegree_right_le
  set v : Kˣ := u * (u⁻¹) ^ d
  have hv1 : (pairMobiusConj d (Matrix.GeneralLinearGroup.scalar (Fin 2) u) (p, q)).1 =
      C (v : K) * p := congrArg Prod.fst hsc
  have hv2 : (pairMobiusConj d (Matrix.GeneralLinearGroup.scalar (Fin 2) u) (p, q)).2 =
      C (v : K) * q := congrArg Prod.snd hsc
  exact ⟨v⁻¹, by rw [hv1, ← mul_assoc, ← C_mul, Units.inv_mul, C_1, one_mul],
    by rw [hv2, ← mul_assoc, ← C_mul, Units.inv_mul, C_1, one_mul]⟩

/-- Left action of $\mathrm{PGL}_2(K)$ on $\mathrm{Rat}_d(K)$ descended modulo central scalars. -/
noncomputable instance instMulActionPGL : MulAction PGL(2, K) (RatMap d K) :=
  Matrix.ProjGenLinGroup.mulActionOfGL scalar_gl_smul

/-- Action of `[g] ∈ PGL(2, K)` on `f ∈ RatMap d K` reduces to `g • f`. -/
@[simp] lemma mk_pgl_smul (g : GL (Fin 2) K) (f : RatMap d K) :
    (Matrix.ProjGenLinGroup.mk g : PGL(2, K)) • f = g • f := rfl

/-- Action of `[g] ∈ PGL(2, K)` on `[p : q]_d` is represented by `pairMobiusConj d g`. -/
lemma pgl_mk_smul_mkPair (g : GL (Fin 2) K) (p q : K[X]) (h : IsRationalMapPair d p q) :
    (Matrix.ProjGenLinGroup.mk g : PGL(2, K)) • mkPair p q h =
      mkPair (pairMobiusConj d g (p, q)).1 (pairMobiusConj d g (p, q)).2 (h.pairMobiusConj g) := rfl

end RatMap

/-- Predicate stating that $f_1, f_2 \in \mathrm{Rat}_d(K)$ are Möbius conjugate under
$\mathrm{PGL}_2(K)$. -/
def IsMobiusConjugate {K : Type*} [Field K] {d : ℕ} (f₁ f₂ : RatMap d K) : Prop :=
  ∃ γ : PGL(2, K), γ • f₁ = f₂

/-- Definitional unfolding of `Dynamics.IsMobiusConjugate`. -/
lemma isMobiusConjugate_def {K : Type*} [Field K] {d : ℕ} (f₁ f₂ : RatMap d K) :
    IsMobiusConjugate f₁ f₂ = (∃ γ : PGL(2, K), γ • f₁ = f₂) := rfl

/-- Unfolding characterization of `Dynamics.IsMobiusConjugate`. -/
@[simp, grind =] lemma isMobiusConjugate_iff {K : Type*} [Field K] {d : ℕ} (f₁ f₂ : RatMap d K) :
    IsMobiusConjugate f₁ f₂ ↔ ∃ γ : PGL(2, K), γ • f₁ = f₂ := Iff.rfl

/-- Two elements of $\mathrm{Rat}_d(K)$ are Möbius conjugate iff related by $\mathrm{GL}_2(K)$. -/
lemma isMobiusConjugate_iff_exists_gl {K : Type*} [Field K] {d : ℕ} (f₁ f₂ : RatMap d K) :
    IsMobiusConjugate f₁ f₂ ↔ ∃ g : GL (Fin 2) K, g • f₁ = f₂ := by
  refine ⟨fun ⟨γ, hγ⟩ ↦ ?_, fun ⟨g, hg⟩ ↦ ⟨Matrix.ProjGenLinGroup.mk g, hg⟩⟩
  induction γ using Matrix.ProjGenLinGroup.induction_on with | mk g => exact ⟨g, hγ⟩

/-- Reflexivity of Möbius conjugacy on $\mathrm{Rat}_d(K)$. -/
lemma IsMobiusConjugate.refl {K : Type*} [Field K] {d : ℕ} (f : RatMap d K) :
    IsMobiusConjugate f f := ⟨1, one_smul _ f⟩

/-- Symmetry of Möbius conjugacy on $\mathrm{Rat}_d(K)$. -/
lemma IsMobiusConjugate.symm {K : Type*} [Field K] {d : ℕ} {f₁ f₂ : RatMap d K}
    (h : IsMobiusConjugate f₁ f₂) : IsMobiusConjugate f₂ f₁ := by
  rcases h with ⟨γ, rfl⟩; exact ⟨γ⁻¹, inv_smul_smul γ f₁⟩

/-- Transitivity of Möbius conjugacy on $\mathrm{Rat}_d(K)$. -/
lemma IsMobiusConjugate.trans {K : Type*} [Field K] {d : ℕ} {f₁ f₂ f₃ : RatMap d K}
    (h₁₂ : IsMobiusConjugate f₁ f₂) (h₂₃ : IsMobiusConjugate f₂ f₃) :
    IsMobiusConjugate f₁ f₃ := by
  rcases h₁₂ with ⟨γ₁, rfl⟩; rcases h₂₃ with ⟨γ₂, rfl⟩; exact ⟨γ₂ * γ₁, mul_smul γ₂ γ₁ f₁⟩

/-- Dynamical moduli space $\mathcal{M}_d(K) := \mathrm{PGL}_2(K) \backslash \mathrm{Rat}_d(K)$. -/
def RationalModuli (d : ℕ) (K : Type*) [Field K] : Type _ :=
  MulAction.orbitRel.Quotient PGL(2, K) (RatMap d K)

namespace RatMap
variable {K : Type*} [Field K] {d : ℕ}

/-- Canonical moduli projection $\mathrm{Rat}_d(K) \to \mathcal{M}_d(K)$. -/
noncomputable def toModuli (f : RatMap d K) : RationalModuli d K :=
  Quotient.mk (MulAction.orbitRel PGL(2, K) (RatMap d K)) f

/-- Surjectivity of `RatMap.toModuli`. -/
lemma toModuli_surjective : Function.Surjective (toModuli : RatMap d K → RationalModuli d K) :=
  Quotient.mk_surjective

/-- Induction principle for `Dynamics.RationalModuli` reducing to elements of `RatMap d K`. -/
@[elab_as_elim, cases_eliminator]
lemma moduli_induction_on {motive : RationalModuli d K → Prop} (m : RationalModuli d K)
    (mk : ∀ f : RatMap d K, motive f.toModuli) : motive m := Quotient.inductionOn m mk

/-- Two elements project to the same moduli point iff they are Möbius conjugate. -/
@[simp] lemma toModuli_eq_iff {f₁ f₂ : RatMap d K} :
    f₁.toModuli = f₂.toModuli ↔ IsMobiusConjugate f₁ f₂ := by
  change Quotient.mk (MulAction.orbitRel PGL(2, K) (RatMap d K)) f₁ =
    Quotient.mk (MulAction.orbitRel PGL(2, K) (RatMap d K)) f₂ ↔ _
  rw [Quotient.eq]; exact ⟨fun ⟨γ, h⟩ ↦ IsMobiusConjugate.symm ⟨γ, h⟩, fun h ↦ h.symm⟩

/-- `RatMap.toModuli` is invariant under the $\mathrm{PGL}_2(K)$ Möbius conjugation action. -/
@[simp] lemma toModuli_smul (γ : PGL(2, K)) (f : RatMap d K) : (γ • f).toModuli = f.toModuli :=
  toModuli_eq_iff.mpr ⟨γ⁻¹, inv_smul_smul γ f⟩

/-- `RatMap.toModuli` is invariant under the $\mathrm{GL}_2(K)$ Möbius conjugation action. -/
@[simp] lemma toModuli_gl_smul (g : GL (Fin 2) K) (f : RatMap d K) :
    (g • f).toModuli = f.toModuli := toModuli_smul (Matrix.ProjGenLinGroup.mk g) f

/-- Dynamical automorphism group $\mathrm{Aut}(f) := \{\gamma \in \mathrm{PGL}_2(K) \mid
\gamma \star f = f\} \le \mathrm{PGL}_2(K)$. -/
noncomputable def autGroup (f : RatMap d K) : Subgroup PGL(2, K) :=
  MulAction.stabilizer PGL(2, K) f

/-- Definitional unfolding of `Dynamics.RatMap.autGroup`. -/
lemma autGroup_def (f : RatMap d K) : f.autGroup = MulAction.stabilizer PGL(2, K) f := rfl

/-- Membership characterization for `Dynamics.RatMap.autGroup`. -/
@[simp, grind =] lemma mem_autGroup_iff {f : RatMap d K} {γ : PGL(2, K)} :
    γ ∈ f.autGroup ↔ γ • f = f := MulAction.mem_stabilizer_iff

/-- Pointwise $\mathrm{GL}_2(K)$-equivariance of projective evaluation. -/
@[simp] theorem evalP1_gl_smul_apply (g : GL (Fin 2) K) (f : RatMap d K) (z : P1 K) :
    (g • f).evalP1 (g • z) = g • f.evalP1 z := by
  induction f using RatMap.induction_on with | mk p q h =>
  exact Polynomial.evalP1_pairMobiusConj h g z

/-- Functional $\mathrm{GL}_2(K)$-conjugacy formula for projective evaluation. -/
theorem evalP1_gl_smul (g : GL (Fin 2) K) (f : RatMap d K) :
    (g • f).evalP1 = (g • ·) ∘ f.evalP1 ∘ (g⁻¹ • ·) := by
  funext z; simpa [Function.comp_apply, smul_inv_smul] using evalP1_gl_smul_apply g f (g⁻¹ • z)

/-- Pointwise $\mathrm{PGL}_2(K)$-equivariance of projective evaluation. -/
@[simp] theorem evalP1_smul_apply (γ : PGL(2, K)) (f : RatMap d K) (z : P1 K) :
    (γ • f).evalP1 (γ • z) = γ • f.evalP1 z := by
  induction γ using Matrix.ProjGenLinGroup.induction_on with | mk g => simp [evalP1_gl_smul_apply]

/-- Functional $\mathrm{PGL}_2(K)$-conjugacy formula for projective evaluation. -/
theorem evalP1_smul (γ : PGL(2, K)) (f : RatMap d K) :
    (γ • f).evalP1 = (γ • ·) ∘ f.evalP1 ∘ (γ⁻¹ • ·) := by
  funext z; simpa [Function.comp_apply, smul_inv_smul] using evalP1_smul_apply γ f (γ⁻¹ • z)

/-- Equivariance of fixed-point sets under $\mathrm{PGL}_2(K)$ conjugation. -/
@[simp] theorem fixedPoints_smul (γ : PGL(2, K)) (f : RatMap d K) :
    (γ • f).fixedPoints = γ • f.fixedPoints := by
  ext z; rw [mem_fixedPoints_iff, Set.mem_smul_set_iff_inv_smul_mem, mem_fixedPoints_iff,
    evalP1_smul]; simp [Function.comp_apply, smul_eq_iff_eq_inv_smul]

/-- Equivariance of fixed-point sets under $\mathrm{GL}_2(K)$ conjugation. -/
@[simp] theorem fixedPoints_gl_smul (g : GL (Fin 2) K) (f : RatMap d K) :
    (g • f).fixedPoints = g • f.fixedPoints := by
  simpa [Set.ext_iff, Set.mem_smul_set_iff_inv_smul_mem, ← map_inv] using
    fixedPoints_smul (Matrix.ProjGenLinGroup.mk g) f

/-- $\mathrm{GL}_2(K)$ Möbius conjugation commutes with dynamical iteration. -/
@[simp] theorem iterate_gl_smul (g : GL (Fin 2) K) (f : RatMap d K) (n : ℕ) :
    (g • f).iterate n = g • f.iterate n := by
  induction f using RatMap.induction_on with | mk p q h =>
  rw [gl_smul_mkPair, iterate_mkPair, iterate_mkPair, gl_smul_mkPair, mkPair_eq_mkPair_iff]
  have hit := iteratePair_pairMobiusConj g h.natDegree_left_le h.natDegree_right_le n
  have h1 : (pairMobiusConj (d ^ n) g (iterateP d p q n, iterateQ d p q n)).1 =
      iterateP d (pairMobiusConj d g (p, q)).1 (pairMobiusConj d g (p, q)).2 n :=
    (congrArg Prod.fst hit).symm
  have h2 : (pairMobiusConj (d ^ n) g (iterateP d p q n, iterateQ d p q n)).2 =
      iterateQ d (pairMobiusConj d g (p, q)).1 (pairMobiusConj d g (p, q)).2 n :=
    (congrArg Prod.snd hit).symm
  exact ⟨1, by rw [Units.val_one, C_1, one_mul, h1], by rw [Units.val_one, C_1, one_mul, h2]⟩

/-- $\mathrm{PGL}_2(K)$ Möbius conjugation commutes with dynamical iteration. -/
@[simp] theorem iterate_smul (γ : PGL(2, K)) (f : RatMap d K) (n : ℕ) :
    (γ • f).iterate n = γ • f.iterate n := by
  induction γ using Matrix.ProjGenLinGroup.induction_on with | mk g => exact iterate_gl_smul g f n

/-- Inner conjugation in $\mathrm{PGL}_2(K)$ transports automorphism stabilizers. -/
theorem autGroup_smul (γ : PGL(2, K)) (f : RatMap d K) :
    (γ • f).autGroup = MulAut.conj γ • f.autGroup := by
  rw [autGroup_def, autGroup_def, MulAction.stabilizer_smul_eq_stabilizer_map_conj]; rfl

/-- Subgroup-map form of automorphism stabilizer conjugacy. -/
lemma autGroup_smul_eq_map (γ : PGL(2, K)) (f : RatMap d K) :
    (γ • f).autGroup = f.autGroup.map (MulAut.conj γ).toMonoidHom :=
  MulAction.stabilizer_smul_eq_stabilizer_map_conj γ f

/-- Explicit group isomorphism $\mathrm{Aut}(f) \simeq^* \mathrm{Aut}(\gamma \cdot f)$ induced by
inner conjugation $\eta \mapsto \gamma \eta \gamma^{-1}$. -/
noncomputable def autGroupMulEquiv (γ : PGL(2, K)) (f : RatMap d K) :
    f.autGroup ≃* (γ • f).autGroup where
  toFun η := ⟨γ * (η : PGL(2, K)) * γ⁻¹, by
    rw [mem_autGroup_iff, mul_smul, mul_smul, inv_smul_smul, mem_autGroup_iff.mp η.property]⟩
  invFun η := ⟨γ⁻¹ * (η : PGL(2, K)) * γ, by
    rw [mem_autGroup_iff]; apply MulAction.injective γ
    simpa [mul_smul] using mem_autGroup_iff.mp η.property⟩
  left_inv η := Subtype.ext (by group)
  right_inv η := Subtype.ext (by group)
  map_mul' η₁ η₂ := Subtype.ext (by
    change γ * (η₁.val * η₂.val) * γ⁻¹ = (γ * η₁.val * γ⁻¹) * (γ * η₂.val * γ⁻¹); group)

/-- Forward evaluation of `Dynamics.RatMap.autGroupMulEquiv` as inner conjugation in
$\mathrm{PGL}_2(K)$. -/
@[simp] lemma coe_autGroupMulEquiv_apply (γ : PGL(2, K)) (f : RatMap d K) (η : f.autGroup) :
    ((autGroupMulEquiv γ f η : (γ • f).autGroup) : PGL(2, K)) = γ * (η : PGL(2, K)) * γ⁻¹ := rfl

/-- Inverse evaluation of `Dynamics.RatMap.autGroupMulEquiv` as inverse inner conjugation in
$\mathrm{PGL}_2(K)$. -/
@[simp] lemma coe_autGroupMulEquiv_symm_apply (γ : PGL(2, K)) (f : RatMap d K)
    (η : (γ • f).autGroup) :
    (((autGroupMulEquiv γ f).symm η : f.autGroup) : PGL(2, K)) = γ⁻¹ * (η : PGL(2, K)) * γ := rfl

end RatMap
end RatMapAndModuli

section ConcreteWitnesses
open Polynomial

/-- Coordinate-inversion matrix $J = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix} \in
\mathrm{GL}_2(R)$. -/
def swapGL (R : Type*) [CommRing R] : GL (Fin 2) R where
  val := Matrix.of ![![(0 : R), 1], ![1, 0]]
  inv := Matrix.of ![![(0 : R), 1], ![1, 0]]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The coordinate-inversion matrix `Dynamics.swapGL R` is an involution ($J^{-1} = J$). -/
@[simp] lemma swapGL_inv (R : Type*) [CommRing R] : (swapGL R)⁻¹ = swapGL R := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Projective coordinate-inversion element $[J] \in \mathrm{PGL}_2(R)$. -/
def swapPGL (R : Type*) [CommRing R] : PGL(2, R) := Matrix.ProjGenLinGroup.mk (swapGL R)

/-- Over any nontrivial commutative ring $R$, $[J] \neq 1$ in $\mathrm{PGL}_2(R)$. -/
lemma swapPGL_ne_one {R : Type*} [CommRing R] [Nontrivial R] : swapPGL R ≠ 1 := by
  rw [swapPGL, ne_eq, Matrix.ProjGenLinGroup.mk_eq_one,
    Matrix.GeneralLinearGroup.center_eq_range_scalar]; rintro ⟨u, hu⟩
  have h01 : (swapGL R : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 := by rw [← hu]; simp
  exact one_ne_zero ((rfl : (swapGL R : Matrix (Fin 2) (Fin 2) R) 0 1 = 1).symm.trans h01)

/-- The fractional linear numerator polynomial of `Dynamics.swapGL R` is $1$. -/
@[simp] lemma mobiusNum_swapGL (R : Type*) [CommRing R] :
    mobiusNum (swapGL R : Matrix (Fin 2) (Fin 2) R) = 1 := by simp [mobiusNum_def, swapGL]

/-- The fractional linear denominator polynomial of `Dynamics.swapGL R` is $X$. -/
@[simp] lemma mobiusDen_swapGL (R : Type*) [CommRing R] :
    mobiusDen (swapGL R : Matrix (Fin 2) (Fin 2) R) = X := by simp [mobiusDen_def, swapGL]

private lemma isRationalMapPair_X_sq_add_C_one (c : ℚ) :
    IsRationalMapPair 2 (X ^ 2 + C c : ℚ[X]) 1 := by
  have hd : (X ^ 2 + C c : ℚ[X]).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  exact (isRationalMapPair_iff 2 _ _).mpr ⟨Or.inr one_ne_zero, by simp [hd], isCoprime_one_right⟩

/-- Coprimality and degree-$2$ witness for $(X^2, 1)$ over $\mathbb{Q}$. -/
lemma isRationalMapPair_X_sq_one : IsRationalMapPair 2 (X ^ 2 : ℚ[X]) 1 := by
  simpa using isRationalMapPair_X_sq_add_C_one 0

/-- Coprimality and degree-$2$ witness for $(X^2 + X, 1)$ over $\mathbb{Q}$. -/
lemma isRationalMapPair_X_sq_add_X_one : IsRationalMapPair 2 (X ^ 2 + X : ℚ[X]) 1 := by
  have hd : (X ^ 2 + X : ℚ[X]).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  exact (isRationalMapPair_iff 2 _ _).mpr ⟨Or.inr one_ne_zero, by simp [hd], isCoprime_one_right⟩

/-- Coprimality and degree-$2$ witness for $(X^2 + 1, 1)$ over $\mathbb{Q}$. -/
lemma isRationalMapPair_X_sq_add_one_one : IsRationalMapPair 2 (X ^ 2 + 1 : ℚ[X]) 1 := by
  simpa using isRationalMapPair_X_sq_add_C_one 1

/-- The quadratic squaring map $[X^2 : 1]_2 \in \mathrm{Rat}_2(\mathbb{Q})$. -/
noncomputable def ratMapSq : RatMap 2 ℚ :=
  RatMap.mkPair (X ^ 2 : ℚ[X]) 1 isRationalMapPair_X_sq_one

/-- The quadratic polynomial map $[X^2 + X : 1]_2 \in \mathrm{Rat}_2(\mathbb{Q})$. -/
noncomputable def ratMapSqAddX : RatMap 2 ℚ :=
  RatMap.mkPair (X ^ 2 + X : ℚ[X]) 1 isRationalMapPair_X_sq_add_X_one

/-- The quadratic polynomial map $[X^2 + 1 : 1]_2 \in \mathrm{Rat}_2(\mathbb{Q})$. -/
noncomputable def ratMapSqAddOne : RatMap 2 ℚ :=
  RatMap.mkPair (X ^ 2 + 1 : ℚ[X]) 1 isRationalMapPair_X_sq_add_one_one

/-- The nontrivial inversion $[J] \in \mathrm{PGL}_2(\mathbb{Q})$ belongs to $\mathrm{Aut}([X^2 :
1]_2)$. -/
theorem swapPGL_mem_autGroup_ratMapSq : swapPGL ℚ ∈ ratMapSq.autGroup := by
  rw [RatMap.mem_autGroup_iff, swapPGL, ratMapSq, RatMap.pgl_mk_smul_mkPair,
    RatMap.mkPair_eq_mkPair_iff]
  have hg00 : (swapGL ℚ : Matrix (Fin 2) (Fin 2) ℚ) 0 0 = 0 := rfl
  have hg01 : (swapGL ℚ : Matrix (Fin 2) (Fin 2) ℚ) 0 1 = 1 := rfl
  have hg10 : (swapGL ℚ : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 1 := rfl
  have hg11 : (swapGL ℚ : Matrix (Fin 2) (Fin 2) ℚ) 1 1 = 0 := rfl
  refine ⟨1, ?_, ?_⟩
  · rw [Units.val_one, C_1, one_mul, pairMobiusConj_fst, swapGL_inv, mobiusNum_swapGL,
      mobiusDen_swapGL, hg00, hg01, homComp_X_pow (le_rfl : 2 ≤ 2), homComp_one]; simp
  · rw [Units.val_one, C_1, one_mul, pairMobiusConj_snd, swapGL_inv, mobiusNum_swapGL,
      mobiusDen_swapGL, hg10, hg11, homComp_X_pow (le_rfl : 2 ≤ 2), homComp_one]; simp

/-- Non-vacuity witness that `[X^2 : 1]_2` over $\mathbb{Q}$ admits a nontrivial automorphism. -/
lemma exists_ne_one_mem_autGroup_ratMapSq : ∃ γ ∈ ratMapSq.autGroup, γ ≠ 1 :=
  ⟨swapPGL ℚ, swapPGL_mem_autGroup_ratMapSq, swapPGL_ne_one⟩

/-- The inversion $[J] \in \mathrm{PGL}_2(\mathbb{Q})$ does not fix $[X^2 + X : 1]_2$. -/
theorem swapPGL_notMem_autGroup_ratMapSqAddX : swapPGL ℚ ∉ ratMapSqAddX.autGroup := by
  rw [RatMap.mem_autGroup_iff, swapPGL, ratMapSqAddX, RatMap.pgl_mk_smul_mkPair,
    RatMap.mkPair_eq_mkPair_iff]; rintro ⟨u, _, hq⟩
  have hg10 : (swapGL ℚ : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 1 := rfl
  have hg11 : (swapGL ℚ : Matrix (Fin 2) (Fin 2) ℚ) 1 1 = 0 := rfl
  have hX : homComp 2 (X : ℚ[X]) 1 X = X := by
    simpa using homComp_X_pow (m := 2) (k := 1) (by decide) (1 : ℚ[X]) X
  have h2 : (pairMobiusConj 2 (swapGL ℚ) (X ^ 2 + X, 1)).2 = 1 + X := by
    rw [pairMobiusConj_snd, swapGL_inv, mobiusNum_swapGL, mobiusDen_swapGL, hg10, hg11,
      homComp_add, homComp_X_pow (le_rfl : 2 ≤ 2), hX, homComp_one]; simp
  rw [h2] at hq
  have hc1 := congrArg (fun f : ℚ[X] ↦ f.coeff 1) hq
  have hlhs : (1 : ℚ[X]).coeff 1 = 0 := by rw [← C_1]; exact coeff_C_of_ne_zero one_ne_zero
  have hrhs : (C (u : ℚ) * (1 + X)).coeff 1 = (u : ℚ) := by
    rw [coeff_C_mul, coeff_add, hlhs, coeff_X_one, zero_add, mul_one]
  exact u.ne_zero (hrhs.symm.trans (hc1.symm.trans hlhs))

/-- Non-tautology witness that membership in `RatMap.autGroup` can fail over $\mathbb{Q}$. -/
lemma exists_notMem_autGroup_ratMapSqAddX : ∃ γ : PGL(2, ℚ), γ ∉ ratMapSqAddX.autGroup :=
  ⟨swapPGL ℚ, swapPGL_notMem_autGroup_ratMapSqAddX⟩

/-- Over $\mathbb{Q}$, $[X^2 : 1]_2$ and $[X^2 + 1 : 1]_2$ are not Möbius conjugate. -/
theorem not_isMobiusConjugate_ratMapSq_ratMapSqAddOne :
    ¬ IsMobiusConjugate ratMapSq ratMapSqAddOne := by
  rintro ⟨γ, hγ⟩
  have hfix := congrArg RatMap.fixedPoints hγ; rw [RatMap.fixedPoints_smul] at hfix
  have h0_mem : P1.finite (0 : ℚ) ∈ ratMapSq.fixedPoints := by
    rw [RatMap.mem_fixedPoints_iff, ratMapSq, RatMap.evalP1_mkPair,
      evalP1_one_right_finite (natDegree_X_pow_le 2)]; simp
  have hinf_mem : (P1.infty : P1 ℚ) ∈ ratMapSq.fixedPoints := by
    rw [RatMap.mem_fixedPoints_iff, ratMapSq, RatMap.evalP1_mkPair, evalP1_infty]
    simp [coeff_one]
  have hone_only : ∀ z ∈ ratMapSqAddOne.fixedPoints, z = P1.infty := fun z hz ↦ by
    rw [RatMap.mem_fixedPoints_iff, ratMapSqAddOne, RatMap.evalP1_mkPair] at hz
    cases z with
    | infty => rfl
    | finite x =>
      have hp : (X ^ 2 + 1 : ℚ[X]).natDegree ≤ 2 := by
        rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
      rw [evalP1_one_right_finite hp, P1.finite_inj] at hz
      simp only [map_add, map_pow, aeval_X, map_one] at hz
      have h4 : (2 * x - 1) ^ 2 + 3 = 0 := by linear_combination 4 * hz
      linarith [show 0 < (2 * x - 1) ^ 2 + 3 by positivity]
  have hz0 : γ • P1.finite (0 : ℚ) = P1.infty := hone_only _ (hfix ▸ Set.smul_mem_smul_set h0_mem)
  have hzinf : γ • (P1.infty : P1 ℚ) = P1.infty :=
    hone_only _ (hfix ▸ Set.smul_mem_smul_set hinf_mem)
  exact P1.finite_ne_infty 0 (MulAction.injective γ (hz0.trans hzinf.symm))

/-- $[X^2 : 1]_2$ and $[X^2 + 1 : 1]_2$ give distinct classes in $\mathcal{M}_2(\mathbb{Q})$. -/
theorem toModuli_ratMapSq_ne_ratMapSqAddOne : ratMapSq.toModuli ≠ ratMapSqAddOne.toModuli := by
  rw [ne_eq, RatMap.toModuli_eq_iff]; exact not_isMobiusConjugate_ratMapSq_ratMapSqAddOne

/-- The quadratic dynamical moduli space $\mathcal{M}_2(\mathbb{Q})$ is nontrivial. -/
scoped instance instNontrivialRationalModuliTwoRat : Nontrivial (RationalModuli 2 ℚ) :=
  ⟨⟨ratMapSq.toModuli, ratMapSqAddOne.toModuli, toModuli_ratMapSq_ne_ratMapSqAddOne⟩⟩

end ConcreteWitnesses
end Dynamics
