module

public import PaperLib.KnotTheory.PuncturedTorusSkein.CoordSpan

import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# PBW Leading Terms of Chebyshev Curves in $K_A(\Sigma_{1,1})$

This module defines the canonical half-plane slope index set `HalfPlane`, the sector bijection
`mtIndexEquiv : ℕ × HalfPlane ≃ ℕ × ℕ × ℕ`, and the Chebyshev--peripheral family `mtBasisElem`,
and establishes that every `mtBasisElem A idx` agrees with a unit scalar multiple of the ordered
PBW monomial `pbwMonomial A (mtIndexEquiv idx)` modulo the lower PBW filtration piece
`pbwSpan A (deg - 1)`.

## Main declarations

* `KnotTheory.PuncturedTorusSkein.IsHalfPlane`,
  `KnotTheory.PuncturedTorusSkein.HalfPlane`,
  `KnotTheory.PuncturedTorusSkein.HalfPlane.toHalfPlane`:
  canonical half-plane slope index set $H \subseteq \mathbb{Z}^2$ and sign-normalization map.
* `KnotTheory.PuncturedTorusSkein.mtIndexEquiv`,
  `KnotTheory.PuncturedTorusSkein.mtIndexEquiv_deg_fst`,
  `KnotTheory.PuncturedTorusSkein.mtIndexEquiv_deg_snd`:
  explicit sector-by-sector bijection $\Phi \colon \mathbb{N} \times H \xrightarrow{\sim}
  \mathbb{N}^3$ preserving both coordinate degrees.
* `KnotTheory.PuncturedTorusSkein.mtBasisElem`,
  `KnotTheory.PuncturedTorusSkein.mtBasisElem_mem_coordSpan`,
  `KnotTheory.PuncturedTorusSkein.mtBasisElem_sub_leading_mem_pbwSpan`:
  the Chebyshev--peripheral family $\mathcal{M}_T$, its coordinate-span bounds, and its
  unit-diagonal PBW leading-term triangularity.

## References

* Siki Wang, Helen Wong, *Fast Algorithm for Multiplication on the Skein Algebra of One-hole
  Torus*, arXiv:2405.20159 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace KnotTheory

namespace PuncturedTorusSkein

section ChebyshevLeading

open Polynomial

variable {R : Type*} [CommRing R]

private lemma val_zpow_neg_two_cl (A : Rˣ) : (A ^ (-2 : ℤ) : Rˣ).val = (↑A⁻¹ : R) ^ 2 := by
  rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, _root_.zpow_neg, zpow_natCast, ← inv_pow,
    Units.val_pow_eq_pow_val]

private lemma val_zpow_neg_three_cl (A : Rˣ) : (A ^ (-3 : ℤ) : Rˣ).val = (↑A⁻¹ : R) ^ 3 := by
  rw [show (-3 : ℤ) = -(3 : ℕ) from rfl, _root_.zpow_neg, zpow_natCast, ← inv_pow,
    Units.val_pow_eq_pow_val]

private lemma a_inv_mul_sq_cl (A : Rˣ) : (↑A⁻¹ : R) * (A ^ 2 : Rˣ).val = A.val := by
  rw [← Units.val_mul]; exact congr_arg Units.val (by group)

private lemma a_mul_zpow_neg_two_cl (A : Rˣ) : A.val * (A ^ (-2 : ℤ) : Rˣ).val = (↑A⁻¹ : R) := by
  rw [← Units.val_mul]; exact congr_arg Units.val (by group)

private lemma y_mul_x_norm_cl (A : Rˣ) :
    y (R := R) A * x A =
      (A ^ 2 : Rˣ).val • (x A * y A) - ((A ^ 3 : Rˣ).val - (↑A⁻¹ : R)) • z A := by
  have h := qCommutator_x_y (R := R) A
  rw [qCommutator_def, qDiffSq_def] at h
  have h1 := congr_arg (A.val • ·) h
  simp only [smul_sub, smul_smul, Units.mul_inv, one_smul, ← sq, ← Units.val_pow_eq_pow_val,
    mul_sub, a_mul_zpow_neg_two_cl] at h1
  rw [← Units.val_mul, show A * A ^ 2 = A ^ 3 by group, sub_eq_iff_eq_add] at h1
  rw [h1]
  abel

private lemma z_mul_x_norm_cl (A : Rˣ) :
    z (R := R) A * x A =
      (A ^ (-2 : ℤ) : Rˣ).val • (x A * z A) + (A.val - (A ^ (-3 : ℤ) : Rˣ).val) • y A := by
  have h := qCommutator_z_x (R := R) A
  rw [qCommutator_def, qDiffSq_def] at h
  have h1 := congr_arg ((↑A⁻¹ : R) • ·) h
  simp only [smul_sub, smul_smul, Units.inv_mul, one_smul, val_zpow_neg_two_cl, ← sq, mul_sub,
    a_inv_mul_sq_cl] at h1
  have hpow3 : (↑A⁻¹ : R) * (↑A⁻¹ : R) ^ 2 = (A ^ (-3 : ℤ) : Rˣ).val := by
    rw [val_zpow_neg_three_cl]; ring
  rw [hpow3, sub_eq_iff_eq_add] at h1
  rw [h1, val_zpow_neg_two_cl]
  abel

private lemma z_mul_y_norm_cl (A : Rˣ) :
    z (R := R) A * y A =
      (A ^ 2 : Rˣ).val • (y A * z A) - ((A ^ 3 : Rˣ).val - (↑A⁻¹ : R)) • x A := by
  have h := qCommutator_y_z (R := R) A
  rw [qCommutator_def, qDiffSq_def] at h
  have h1 := congr_arg (A.val • ·) h
  simp only [smul_sub, smul_smul, Units.mul_inv, one_smul, ← sq, ← Units.val_pow_eq_pow_val,
    mul_sub, a_mul_zpow_neg_two_cl] at h1
  rw [← Units.val_mul, show A * A ^ 2 = A ^ 3 by group, sub_eq_iff_eq_add] at h1
  rw [h1]
  abel

/-- Canonical half-plane predicate $p > 0 \lor (p = 0 \land q \ge 0)$ choosing one representative
from each pair $\pm(p, q) \in \mathbb{Z}^2$. -/
def IsHalfPlane (p q : ℤ) : Prop :=
  0 < p ∨ (p = 0 ∧ 0 ≤ q)

theorem isHalfPlane_iff (p q : ℤ) :
    IsHalfPlane p q ↔ 0 < p ∨ (p = 0 ∧ 0 ≤ q) := by
  rw [IsHalfPlane]

instance instDecidableIsHalfPlane (p q : ℤ) : Decidable (IsHalfPlane p q) := by
  rw [isHalfPlane_iff]; infer_instance

/-- Canonical unoriented slope index set $H = \{(p, q) \in \mathbb{Z}^2 \mid p > 0 \lor
(p = 0 \land q \ge 0)\}$. -/
@[ext]
structure HalfPlane where
  /-- First (meridian) integer coordinate $p$. -/
  p : ℤ
  /-- Second (longitude) integer coordinate $q$. -/
  q : ℤ
  /-- Canonical half-plane sign condition $p > 0 \lor (p = 0 \land q \ge 0)$. -/
  hpq : IsHalfPlane p q
  deriving DecidableEq

/-- Origin element $(0, 0) \in H$. -/
def HalfPlane.zero : HalfPlane :=
  ⟨0, 0, (isHalfPlane_iff 0 0).mpr (Or.inr ⟨rfl, le_rfl⟩)⟩

@[simp] theorem HalfPlane.zero_p : HalfPlane.zero.p = 0 := by rw [HalfPlane.zero]

@[simp] theorem HalfPlane.zero_q : HalfPlane.zero.q = 0 := by rw [HalfPlane.zero]

/-- Canonical half-plane representative of any $(p, q) \in \mathbb{Z}^2$ up to overall sign. -/
def HalfPlane.toHalfPlane (p q : ℤ) : HalfPlane :=
  if h : IsHalfPlane p q then ⟨p, q, h⟩
  else ⟨-p, -q, (isHalfPlane_iff (-p) (-q)).mpr (by rw [isHalfPlane_iff] at h; omega)⟩

theorem HalfPlane.toHalfPlane_neg (p q : ℤ) :
    HalfPlane.toHalfPlane (-p) (-q) = HalfPlane.toHalfPlane p q := by
  rw [HalfPlane.toHalfPlane, HalfPlane.toHalfPlane]
  by_cases h1 : IsHalfPlane (-p) (-q) <;> by_cases h2 : IsHalfPlane p q
  · rw [dite_eq_left h1, dite_eq_left h2]
    rw [isHalfPlane_iff] at h1 h2
    ext <;> dsimp <;> omega
  · rw [dite_eq_left h1, dite_eq_right h2]
  · rw [dite_eq_right h1, dite_eq_left h2]
    ext <;> dsimp <;> omega
  · rw [isHalfPlane_iff] at h1 h2; omega

@[simp]
theorem HalfPlane.toHalfPlane_self (s : HalfPlane) :
    HalfPlane.toHalfPlane s.p s.q = s := by
  rw [HalfPlane.toHalfPlane]
  exact dite_eq_left s.hpq

@[simp]
theorem HalfPlane.toHalfPlane_zero : HalfPlane.toHalfPlane 0 0 = HalfPlane.zero := by
  ext <;> simp [HalfPlane.toHalfPlane, isHalfPlane_iff]

private def sectorTriple (s : HalfPlane) : ℕ × ℕ × ℕ :=
  if s.p = 0 then (0, s.q.toNat, 0)
  else if s.q ≤ 0 then (s.p.toNat, (-s.q).toNat, 0)
  else if s.q ≤ s.p then ((s.p - s.q).toNat, 0, s.q.toNat)
  else (0, (s.q - s.p).toNat, s.p.toNat)

private def unsectorTriple (a b c : ℕ) : HalfPlane :=
  if hc : c = 0 then
    if ha : a = 0 then ⟨0, (b : ℤ), (isHalfPlane_iff _ _).mpr (Or.inr ⟨rfl, Nat.cast_nonneg b⟩)⟩
    else ⟨(a : ℤ), -(b : ℤ), (isHalfPlane_iff _ _).mpr (Or.inl (by omega))⟩
  else
    ⟨((a + c : ℕ) : ℤ), ((b + c : ℕ) : ℤ),
      (isHalfPlane_iff _ _).mpr (Or.inl (by exact_mod_cast (by omega : 0 < a + c)))⟩

/-- Explicit sector-by-sector equivalence $\Phi \colon \mathbb{N} \times H \xrightarrow{\sim}
\mathbb{N} \times \mathbb{N} \times \mathbb{N}$ matching each $\mathcal{M}_T$-basis index with its
leading PBW monomial exponent triple. -/
def mtIndexEquiv : ℕ × HalfPlane ≃ ℕ × ℕ × ℕ where
  toFun idx :=
    let k := idx.1
    let t := sectorTriple idx.2
    (k + t.1, k + t.2.1, k + t.2.2)
  invFun m :=
    let k := min m.1 (min m.2.1 m.2.2)
    (k, unsectorTriple (m.1 - k) (m.2.1 - k) (m.2.2 - k))
  left_inv := by
    rintro ⟨k, ⟨p, q, hpq⟩⟩
    have hpq' := (isHalfPlane_iff p q).mp hpq
    change (let t := sectorTriple ⟨p, q, hpq⟩
      let k' := min (k + t.1) (min (k + t.2.1) (k + t.2.2))
      (k', unsectorTriple (k + t.1 - k') (k + t.2.1 - k') (k + t.2.2 - k'))) = (k, ⟨p, q, hpq⟩)
    dsimp only [sectorTriple]
    by_cases hp0 : p = 0
    · rw [ite_eq_left hp0]
      dsimp only [unsectorTriple]
      split_ifs <;> (ext <;> dsimp <;> omega)
    · rw [ite_eq_right hp0]
      by_cases hq0 : q ≤ 0
      · rw [ite_eq_left hq0]
        dsimp only [unsectorTriple]
        split_ifs <;> (ext <;> dsimp <;> omega)
      · rw [ite_eq_right hq0]
        by_cases hqp : q ≤ p
        · rw [ite_eq_left hqp]
          dsimp only [unsectorTriple]
          split_ifs <;> (ext <;> dsimp <;> omega)
        · rw [ite_eq_right hqp]
          dsimp only [unsectorTriple]
          split_ifs <;> (ext <;> dsimp <;> omega)
  right_inv := by
    rintro ⟨m₁, m₂, m₃⟩
    change (let k := min m₁ (min m₂ m₃)
      let t := sectorTriple (unsectorTriple (m₁ - k) (m₂ - k) (m₃ - k))
      (k + t.1, k + t.2.1, k + t.2.2)) = (m₁, m₂, m₃)
    set k := min m₁ (min m₂ m₃)
    have hk_eq : k = m₁ ∨ k = m₂ ∨ k = m₃ := by omega
    dsimp only [unsectorTriple]
    by_cases hc : m₃ - k = 0
    · rw [dite_eq_left hc]
      by_cases ha : m₁ - k = 0
      · rw [dite_eq_left ha]
        dsimp only [sectorTriple]
        split_ifs <;> (ext <;> dsimp <;> omega)
      · rw [dite_eq_right ha]
        dsimp only [sectorTriple]
        split_ifs <;> (ext <;> dsimp <;> omega)
    · rw [dite_eq_right hc]
      dsimp only [sectorTriple]
      split_ifs <;> (ext <;> dsimp <;> omega)

@[simp]
theorem mtIndexEquiv_zero : mtIndexEquiv (0, HalfPlane.zero) = (0, 0, 0) := by
  change (0 + (sectorTriple HalfPlane.zero).1, 0 + (sectorTriple HalfPlane.zero).2.1,
    0 + (sectorTriple HalfPlane.zero).2.2) = (0, 0, 0)
  have ht : sectorTriple HalfPlane.zero = (0, 0, 0) := by
    simp [sectorTriple, HalfPlane.zero]
  rw [ht]; simp

/-- Exact x-coordinate degree identity $m_1 + m_3 = 2 k + |p|$ for $m = \Phi(k, (p, q))$. -/
theorem mtIndexEquiv_deg_fst (k : ℕ) (s : HalfPlane) :
    (mtIndexEquiv (k, s)).1 + (mtIndexEquiv (k, s)).2.2 = 2 * k + s.p.natAbs := by
  rcases s with ⟨p, q, hpq⟩
  have hpq' := (isHalfPlane_iff p q).mp hpq
  change (let t := sectorTriple ⟨p, q, hpq⟩; (k + t.1) + (k + t.2.2)) = 2 * k + p.natAbs
  dsimp only [sectorTriple]
  split_ifs <;> dsimp <;> omega

/-- Exact y-coordinate degree identity $m_2 + m_3 = 2 k + |q|$ for $m = \Phi(k, (p, q))$. -/
theorem mtIndexEquiv_deg_snd (k : ℕ) (s : HalfPlane) :
    (mtIndexEquiv (k, s)).2.1 + (mtIndexEquiv (k, s)).2.2 = 2 * k + s.q.natAbs := by
  rcases s with ⟨p, q, hpq⟩
  have hpq' := (isHalfPlane_iff p q).mp hpq
  change (let t := sectorTriple ⟨p, q, hpq⟩; (k + t.2.1) + (k + t.2.2)) = 2 * k + q.natAbs
  dsimp only [sectorTriple]
  split_ifs <;> dsimp <;> omega

/-- The Chebyshev--peripheral family $\mathcal{M}_T(k, s) \in K_A(\Sigma_{1,1})$, equal to
$\eta^k$ at $s = (0, 0)$ and $\eta^k \binom{p}{q}_T$ for $s = (p, q) \neq (0, 0)$. -/
noncomputable def mtBasisElem (A : Rˣ) (idx : ℕ × HalfPlane) : PuncturedTorusSkein R A :=
  eta A ^ idx.1 * torusCurvePrime A idx.2.p idx.2.q

/-- Definitional formula for `mtBasisElem`. -/
theorem mtBasisElem_def (A : Rˣ) (idx : ℕ × HalfPlane) :
    mtBasisElem (R := R) A idx = eta A ^ idx.1 * torusCurvePrime A idx.2.p idx.2.q := by
  rw [mtBasisElem]

@[simp]
theorem mtBasisElem_zero_slope (A : Rˣ) (k : ℕ) :
    mtBasisElem (R := R) A (k, HalfPlane.zero) = eta A ^ k := by
  simp [mtBasisElem_def]

theorem mtBasisElem_of_ne_zero (A : Rˣ) (k : ℕ) {s : HalfPlane} (hs : s ≠ HalfPlane.zero) :
    mtBasisElem (R := R) A (k, s) = eta A ^ k * torusCurve A s.p s.q := by
  have hne : s.p ≠ 0 ∨ s.q ≠ 0 := by
    by_contra h
    push Not at h
    apply hs
    ext <;> simp [h.1, h.2]
  rw [mtBasisElem_def, torusCurvePrime_of_ne hne]

@[simp]
theorem eta_mul_mtBasisElem (A : Rˣ) (k : ℕ) (s : HalfPlane) :
    eta (R := R) A * mtBasisElem A (k, s) = mtBasisElem A (k + 1, s) := by
  rw [mtBasisElem_def, mtBasisElem_def, pow_succ', mul_assoc]

theorem mtBasisElem_mem_coordSpan (A : Rˣ) (k : ℕ) (s : HalfPlane) :
    mtBasisElem (R := R) A (k, s) ∈
      coordSpan A (2 * k + s.p.natAbs) (2 * k + s.q.natAbs) := by
  rw [mtBasisElem_def]
  have heta := coordSpan_pow A (eta_mem_coordSpan A) k
  rw [Nat.mul_comm k 2] at heta
  exact coordSpan_mul A heta (torusCurvePrime_mem_coordSpan A s.p s.q)

private def pbwDeg (m : ℕ × ℕ × ℕ) : ℕ :=
  m.1 + m.2.1 + m.2.2

private lemma pbwMonomial_mul_mod_pbwSpan (A : Rˣ) (m₁ m₂ : ℕ × ℕ × ℕ) :
    ∃ c : Rˣ, pbwMonomial (R := R) A m₁ * pbwMonomial A m₂ -
      c.val • pbwMonomial A (m₁.1 + m₂.1, m₁.2.1 + m₂.2.1, m₁.2.2 + m₂.2.2) ∈
        pbwSpan A ((m₁.1 + m₁.2.1 + m₁.2.2) + (m₂.1 + m₂.2.1 + m₂.2.2) - 1) := by
  have hgen : ∀ d : ℕ, ∀ a b c : ℕ, a + b + c = d →
      (∃ u : Rˣ, x (R := R) A * pbwMonomial A (a, b, c) -
        u.val • pbwMonomial A (a + 1, b, c) ∈ pbwSpan A d) ∧
      (∃ u : Rˣ, y (R := R) A * pbwMonomial A (a, b, c) -
        u.val • pbwMonomial A (a, b + 1, c) ∈ pbwSpan A d) ∧
      (∃ u : Rˣ, z (R := R) A * pbwMonomial A (a, b, c) -
        u.val • pbwMonomial A (a, b, c + 1) ∈ pbwSpan A d) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro a b c hd
      have hx : ∃ u : Rˣ, x (R := R) A * pbwMonomial A (a, b, c) -
          u.val • pbwMonomial A (a + 1, b, c) ∈ pbwSpan A d := by
        refine ⟨1, ?_⟩
        have heq : x (R := R) A * pbwMonomial A (a, b, c) = pbwMonomial A (a + 1, b, c) := by
          simp [pbwMonomial_def, pow_succ', mul_assoc]
        rw [heq, Units.val_one, one_smul, sub_self]
        exact Submodule.zero_mem _
      have hy : ∃ u : Rˣ, y (R := R) A * pbwMonomial A (a, b, c) -
          u.val • pbwMonomial A (a, b + 1, c) ∈ pbwSpan A d := by
        rcases a with _ | a
        · refine ⟨1, ?_⟩
          have heq : y (R := R) A * pbwMonomial A (0, b, c) = pbwMonomial A (0, b + 1, c) := by
            simp [pbwMonomial_def, pow_succ', mul_assoc]
          rw [heq, Units.val_one, one_smul, sub_self]
          exact Submodule.zero_mem _
        · obtain ⟨u₀, hu₀⟩ := (ih (a + b + c) (by omega) a b c rfl).2.1
          refine ⟨A ^ 2 * u₀, ?_⟩
          have hnorm : y (R := R) A * pbwMonomial A (a + 1, b, c) =
              (A ^ 2 : Rˣ).val • (x A * (y A * pbwMonomial A (a, b, c))) -
                ((A ^ 3 : Rˣ).val - (↑A⁻¹ : R)) • (z A * pbwMonomial A (a, b, c)) := by
            rw [pbwMonomial_def]
            dsimp only
            rw [pow_succ', mul_assoc (x A), mul_assoc (x A), ← mul_assoc (y A),
              y_mul_x_norm_cl, sub_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc (x A)]
            simp [pbwMonomial_def, mul_assoc]
          have hxm : x (R := R) A * pbwMonomial A (a, b + 1, c) =
              pbwMonomial A (a + 1, b + 1, c) := by
            simp [pbwMonomial_def, pow_succ', mul_assoc]
          have hdiff : y (R := R) A * pbwMonomial A (a + 1, b, c) -
              (A ^ 2 * u₀ : Rˣ).val • pbwMonomial A (a + 1, b + 1, c) =
              (A ^ 2 : Rˣ).val • (x A * (y A * pbwMonomial A (a, b, c) -
                u₀.val • pbwMonomial A (a, b + 1, c))) -
                ((A ^ 3 : Rˣ).val - (↑A⁻¹ : R)) • (z A * pbwMonomial A (a, b, c)) := by
            rw [hnorm, ← hxm, mul_sub, mul_smul_comm, smul_sub, smul_smul, Units.val_mul]
            abel
          rw [hdiff]
          have h1 : x A * (y A * pbwMonomial A (a, b, c) -
              u₀.val • pbwMonomial A (a, b + 1, c)) ∈ pbwSpan A d := by
            have hx1 : x (R := R) A ∈ pbwSpan A 1 := by
              simpa [pbwMonomial_def] using
                pbwMonomial_mem_pbwSpan (R := R) (A := A) (a := 1) (b := 0) (c := 0) le_rfl
            simpa [show 1 + (a + b + c) = d by omega] using pbwSpan_mul A hx1 hu₀
          have h2 : z (R := R) A * pbwMonomial A (a, b, c) ∈ pbwSpan A d := by
            have hz1 : z (R := R) A ∈ pbwSpan A 1 := by
              simpa [pbwMonomial_def] using
                pbwMonomial_mem_pbwSpan (R := R) (A := A) (a := 0) (b := 0) (c := 1) le_rfl
            have hm : pbwMonomial (R := R) A (a, b, c) ∈ pbwSpan A (a + b + c) :=
              pbwMonomial_mem_pbwSpan le_rfl
            simpa [show 1 + (a + b + c) = d by omega] using pbwSpan_mul A hz1 hm
          exact Submodule.sub_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)
      have hz : ∃ u : Rˣ, z (R := R) A * pbwMonomial A (a, b, c) -
          u.val • pbwMonomial A (a, b, c + 1) ∈ pbwSpan A d := by
        rcases a with _ | a
        · rcases b with _ | b
          · refine ⟨1, ?_⟩
            have heq : z (R := R) A * pbwMonomial A (0, 0, c) = pbwMonomial A (0, 0, c + 1) := by
              simp [pbwMonomial_def, pow_succ']
            rw [heq, Units.val_one, one_smul, sub_self]
            exact Submodule.zero_mem _
          · obtain ⟨u₀, hu₀⟩ := (ih (b + c) (by omega) 0 b c (by omega)).2.2
            refine ⟨A ^ 2 * u₀, ?_⟩
            have hnorm : z (R := R) A * pbwMonomial A (0, b + 1, c) =
                (A ^ 2 : Rˣ).val • (y A * (z A * pbwMonomial A (0, b, c))) -
                  ((A ^ 3 : Rˣ).val - (↑A⁻¹ : R)) • pbwMonomial A (1, b, c) := by
              rw [pbwMonomial_def]
              dsimp only
              rw [pow_zero, one_mul, pow_succ', mul_assoc (y A),
                ← mul_assoc (z A), z_mul_y_norm_cl, sub_mul, smul_mul_assoc, smul_mul_assoc,
                mul_assoc (y A)]
              simp [pbwMonomial_def, mul_assoc]
            have hym : y (R := R) A * pbwMonomial A (0, b, c + 1) =
                pbwMonomial A (0, b + 1, c + 1) := by
              simp [pbwMonomial_def, pow_succ', mul_assoc]
            have hdiff : z (R := R) A * pbwMonomial A (0, b + 1, c) -
                (A ^ 2 * u₀ : Rˣ).val • pbwMonomial A (0, b + 1, c + 1) =
                (A ^ 2 : Rˣ).val • (y A * (z A * pbwMonomial A (0, b, c) -
                  u₀.val • pbwMonomial A (0, b, c + 1))) -
                  ((A ^ 3 : Rˣ).val - (↑A⁻¹ : R)) • pbwMonomial A (1, b, c) := by
              rw [hnorm, ← hym, mul_sub, mul_smul_comm, smul_sub, smul_smul, Units.val_mul]
              abel
            rw [hdiff]
            have hy1 : y (R := R) A ∈ pbwSpan A 1 := by
              simpa [pbwMonomial_def] using
                pbwMonomial_mem_pbwSpan (R := R) (A := A) (a := 0) (b := 1) (c := 0) le_rfl
            have h1 : y A * (z A * pbwMonomial A (0, b, c) -
                u₀.val • pbwMonomial A (0, b, c + 1)) ∈ pbwSpan A d := by
              simpa [show 1 + (b + c) = d by omega] using pbwSpan_mul A hy1 hu₀
            have h2 : pbwMonomial (R := R) A (1, b, c) ∈ pbwSpan A d :=
              pbwMonomial_mem_pbwSpan (by omega)
            exact Submodule.sub_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)
        · obtain ⟨u₀, hu₀⟩ := (ih (a + b + c) (by omega) a b c rfl).2.2
          refine ⟨A ^ (-2 : ℤ) * u₀, ?_⟩
          have hnorm : z (R := R) A * pbwMonomial A (a + 1, b, c) =
              (A ^ (-2 : ℤ) : Rˣ).val • (x A * (z A * pbwMonomial A (a, b, c))) +
                (A.val - (A ^ (-3 : ℤ) : Rˣ).val) • (y A * pbwMonomial A (a, b, c)) := by
            rw [pbwMonomial_def]
            dsimp only
            rw [pow_succ', mul_assoc (x A), mul_assoc (x A), ← mul_assoc (z A),
              z_mul_x_norm_cl, add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc (x A)]
            simp [pbwMonomial_def, mul_assoc]
          have hxm : x (R := R) A * pbwMonomial A (a, b, c + 1) =
              pbwMonomial A (a + 1, b, c + 1) := by
            simp [pbwMonomial_def, pow_succ', mul_assoc]
          have hdiff : z (R := R) A * pbwMonomial A (a + 1, b, c) -
              (A ^ (-2 : ℤ) * u₀ : Rˣ).val • pbwMonomial A (a + 1, b, c + 1) =
              (A ^ (-2 : ℤ) : Rˣ).val • (x A * (z A * pbwMonomial A (a, b, c) -
                u₀.val • pbwMonomial A (a, b, c + 1))) +
                (A.val - (A ^ (-3 : ℤ) : Rˣ).val) • (y A * pbwMonomial A (a, b, c)) := by
            rw [hnorm, ← hxm, mul_sub, mul_smul_comm, smul_sub, smul_smul, Units.val_mul]
            abel
          rw [hdiff]
          have hx1 : x (R := R) A ∈ pbwSpan A 1 := by
            simpa [pbwMonomial_def] using
              pbwMonomial_mem_pbwSpan (R := R) (A := A) (a := 1) (b := 0) (c := 0) le_rfl
          have hy1 : y (R := R) A ∈ pbwSpan A 1 := by
            simpa [pbwMonomial_def] using
              pbwMonomial_mem_pbwSpan (R := R) (A := A) (a := 0) (b := 1) (c := 0) le_rfl
          have h1 : x A * (z A * pbwMonomial A (a, b, c) -
              u₀.val • pbwMonomial A (a, b, c + 1)) ∈ pbwSpan A d := by
            simpa [show 1 + (a + b + c) = d by omega] using pbwSpan_mul A hx1 hu₀
          have h2 : y (R := R) A * pbwMonomial A (a, b, c) ∈ pbwSpan A d := by
            have hm : pbwMonomial (R := R) A (a, b, c) ∈ pbwSpan A (a + b + c) :=
              pbwMonomial_mem_pbwSpan le_rfl
            simpa [show 1 + (a + b + c) = d by omega] using pbwSpan_mul A hy1 hm
          exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)
      exact ⟨hx, hy, hz⟩
  suffices hm1 : ∀ m₁ : ℕ, ∀ a₁ b₁ c₁ a₂ b₂ c₂ : ℕ, a₁ + b₁ + c₁ = m₁ →
      ∃ c : Rˣ, pbwMonomial (R := R) A (a₁, b₁, c₁) * pbwMonomial A (a₂, b₂, c₂) -
        c.val • pbwMonomial A (a₁ + a₂, b₁ + b₂, c₁ + c₂) ∈
          pbwSpan A (m₁ + (a₂ + b₂ + c₂) - 1) by
    exact hm1 (m₁.1 + m₁.2.1 + m₁.2.2) m₁.1 m₁.2.1 m₁.2.2 m₂.1 m₂.2.1 m₂.2.2 rfl
  intro m₁
  induction m₁ with
  | zero =>
    intro a₁ b₁ c₁ a₂ b₂ c₂ hm0
    have h0 : a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 := by omega
    rcases h0 with ⟨rfl, rfl, rfl⟩
    refine ⟨1, ?_⟩
    simp [pbwMonomial_zero]
  | succ m₁ ihm =>
    intro a₁ b₁ c₁ a₂ b₂ c₂ hm1
    by_cases hd0 : m₁ + (a₂ + b₂ + c₂) = 0
    · have ha2 : m₁ = 0 ∧ a₂ = 0 ∧ b₂ = 0 ∧ c₂ = 0 := by omega
      rcases ha2 with ⟨rfl, rfl, rfl, rfl⟩
      refine ⟨1, ?_⟩
      simp [pbwMonomial_zero, add_zero]
    · rcases a₁ with _ | a₁
      · rcases b₁ with _ | b₁
        · rcases c₁ with _ | c₁
          · omega
          · obtain ⟨u₁, hu₁⟩ := ihm 0 0 c₁ a₂ b₂ c₂ (by omega)
            obtain ⟨u₂, hu₂⟩ :=
              (hgen (c₁ + c₂ + (a₂ + b₂)) a₂ b₂ (c₁ + c₂) (by omega)).2.2
            refine ⟨u₁ * u₂, ?_⟩
            have hmul : pbwMonomial (R := R) A (0, 0, c₁ + 1) * pbwMonomial A (a₂, b₂, c₂) =
                z A * (pbwMonomial A (0, 0, c₁) * pbwMonomial A (a₂, b₂, c₂)) := by
              simp [pbwMonomial_def, pow_succ', mul_assoc]
            have hdiff : pbwMonomial (R := R) A (0, 0, c₁ + 1) * pbwMonomial A (a₂, b₂, c₂) -
                (u₁ * u₂ : Rˣ).val • pbwMonomial A (0 + a₂, 0 + b₂, c₁ + 1 + c₂) =
                z A * (pbwMonomial A (0, 0, c₁) * pbwMonomial A (a₂, b₂, c₂) -
                  u₁.val • pbwMonomial A (0 + a₂, 0 + b₂, c₁ + c₂)) +
                  u₁.val • (z A * pbwMonomial A (a₂, b₂, c₁ + c₂) -
                    u₂.val • pbwMonomial A (a₂, b₂, c₁ + c₂ + 1)) := by
              rw [hmul, mul_sub, mul_smul_comm, smul_sub, smul_smul, Units.val_mul]
              simp only [zero_add, show c₁ + 1 + c₂ = c₁ + c₂ + 1 by omega]
              abel
            rw [hdiff]
            have hz1 : z (R := R) A ∈ pbwSpan A 1 := by
              simpa [pbwMonomial_def] using
                pbwMonomial_mem_pbwSpan (R := R) (A := A) (a := 0) (b := 0) (c := 1) le_rfl
            have hdeg1 : 1 + (m₁ + (a₂ + b₂ + c₂) - 1) ≤ m₁ + 1 + (a₂ + b₂ + c₂) - 1 := by omega
            have hdeg2 : c₁ + c₂ + (a₂ + b₂) ≤ m₁ + 1 + (a₂ + b₂ + c₂) - 1 := by omega
            have h1 := pbwSpan_mono A hdeg1 (pbwSpan_mul A hz1 hu₁)
            have h2 := pbwSpan_mono A hdeg2 hu₂
            exact Submodule.add_mem _ h1 (Submodule.smul_mem _ _ h2)
        · obtain ⟨u₁, hu₁⟩ := ihm 0 b₁ c₁ a₂ b₂ c₂ (by omega)
          obtain ⟨u₂, hu₂⟩ :=
            (hgen (a₂ + (b₁ + b₂) + (c₁ + c₂)) a₂ (b₁ + b₂) (c₁ + c₂) (by omega)).2.1
          refine ⟨u₁ * u₂, ?_⟩
          have hmul : pbwMonomial (R := R) A (0, b₁ + 1, c₁) * pbwMonomial A (a₂, b₂, c₂) =
              y A * (pbwMonomial A (0, b₁, c₁) * pbwMonomial A (a₂, b₂, c₂)) := by
            simp [pbwMonomial_def, pow_succ', mul_assoc]
          have hdiff : pbwMonomial (R := R) A (0, b₁ + 1, c₁) * pbwMonomial A (a₂, b₂, c₂) -
              (u₁ * u₂ : Rˣ).val • pbwMonomial A (0 + a₂, b₁ + 1 + b₂, c₁ + c₂) =
              y A * (pbwMonomial A (0, b₁, c₁) * pbwMonomial A (a₂, b₂, c₂) -
                u₁.val • pbwMonomial A (0 + a₂, b₁ + b₂, c₁ + c₂)) +
                u₁.val • (y A * pbwMonomial A (a₂, b₁ + b₂, c₁ + c₂) -
                  u₂.val • pbwMonomial A (a₂, b₁ + b₂ + 1, c₁ + c₂)) := by
            rw [hmul, mul_sub, mul_smul_comm, smul_sub, smul_smul, Units.val_mul]
            simp only [zero_add, show b₁ + 1 + b₂ = b₁ + b₂ + 1 by omega]
            abel
          rw [hdiff]
          have hy1 : y (R := R) A ∈ pbwSpan A 1 := by
            simpa [pbwMonomial_def] using
              pbwMonomial_mem_pbwSpan (R := R) (A := A) (a := 0) (b := 1) (c := 0) le_rfl
          have hdeg1 : 1 + (m₁ + (a₂ + b₂ + c₂) - 1) ≤ m₁ + 1 + (a₂ + b₂ + c₂) - 1 := by omega
          have hdeg2 : a₂ + (b₁ + b₂) + (c₁ + c₂) ≤ m₁ + 1 + (a₂ + b₂ + c₂) - 1 := by omega
          have h1 := pbwSpan_mono A hdeg1 (pbwSpan_mul A hy1 hu₁)
          have h2 := pbwSpan_mono A hdeg2 hu₂
          exact Submodule.add_mem _ h1 (Submodule.smul_mem _ _ h2)
      · obtain ⟨u₁, hu₁⟩ := ihm a₁ b₁ c₁ a₂ b₂ c₂ (by omega)
        refine ⟨u₁, ?_⟩
        have hmul : pbwMonomial (R := R) A (a₁ + 1, b₁, c₁) * pbwMonomial A (a₂, b₂, c₂) =
            x A * (pbwMonomial A (a₁, b₁, c₁) * pbwMonomial A (a₂, b₂, c₂)) := by
          simp [pbwMonomial_def, pow_succ', mul_assoc]
        have hxm : x (R := R) A * pbwMonomial A (a₁ + a₂, b₁ + b₂, c₁ + c₂) =
            pbwMonomial A (a₁ + 1 + a₂, b₁ + b₂, c₁ + c₂) := by
          simp [pbwMonomial_def, pow_succ', mul_assoc, show a₁ + 1 + a₂ = a₁ + a₂ + 1 by omega]
        have hdiff : pbwMonomial (R := R) A (a₁ + 1, b₁, c₁) * pbwMonomial A (a₂, b₂, c₂) -
            u₁.val • pbwMonomial A (a₁ + 1 + a₂, b₁ + b₂, c₁ + c₂) =
            x A * (pbwMonomial A (a₁, b₁, c₁) * pbwMonomial A (a₂, b₂, c₂) -
              u₁.val • pbwMonomial A (a₁ + a₂, b₁ + b₂, c₁ + c₂)) := by
          rw [hmul, ← hxm, mul_sub, mul_smul_comm]
        rw [hdiff]
        have hx1 : x (R := R) A ∈ pbwSpan A 1 := by
          simpa [pbwMonomial_def] using
            pbwMonomial_mem_pbwSpan (R := R) (A := A) (a := 1) (b := 0) (c := 0) le_rfl
        have hdeg1 : 1 + (m₁ + (a₂ + b₂ + c₂) - 1) ≤ m₁ + 1 + (a₂ + b₂ + c₂) - 1 := by omega
        exact pbwSpan_mono A hdeg1 (pbwSpan_mul A hx1 hu₁)

private lemma mul_mod_pbwSpan {A : Rˣ} {u₁ u₂ : PuncturedTorusSkein R A}
    {m₁ m₂ : ℕ × ℕ × ℕ} {c₁ c₂ : Rˣ}
    (hd₁ : 0 < pbwDeg m₁) (hd₂ : 0 < pbwDeg m₂)
    (hu₁ : u₁ - c₁.val • pbwMonomial A m₁ ∈ pbwSpan A (pbwDeg m₁ - 1))
    (hu₂ : u₂ - c₂.val • pbwMonomial A m₂ ∈ pbwSpan A (pbwDeg m₂ - 1)) :
    ∃ c : Rˣ, u₁ * u₂ - c.val • pbwMonomial A (m₁.1 + m₂.1, m₁.2.1 + m₂.2.1, m₁.2.2 + m₂.2.2) ∈
      pbwSpan A (pbwDeg m₁ + pbwDeg m₂ - 1) := by
  obtain ⟨c₀, hc₀⟩ := pbwMonomial_mul_mod_pbwSpan (R := R) A m₁ m₂
  refine ⟨c₁ * c₂ * c₀, ?_⟩
  set r₁ := u₁ - c₁.val • pbwMonomial A m₁
  set r₂ := u₂ - c₂.val • pbwMonomial A m₂
  set M := (m₁.1 + m₂.1, m₁.2.1 + m₂.2.1, m₁.2.2 + m₂.2.2)
  have hu₁_eq : u₁ = r₁ + c₁.val • pbwMonomial A m₁ := by simp [r₁]
  have hu₂_eq : u₂ = r₂ + c₂.val • pbwMonomial A m₂ := by simp [r₂]
  have hdiff : u₁ * u₂ - (c₁ * c₂ * c₀ : Rˣ).val • pbwMonomial A M =
      r₁ * u₂ + c₁.val • (pbwMonomial A m₁ * r₂) +
        (c₁ * c₂ : Rˣ).val • (pbwMonomial A m₁ * pbwMonomial A m₂ - c₀.val • pbwMonomial A M) := by
    rw [hu₁_eq, hu₂_eq]
    simp only [add_mul, mul_add, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
      Units.val_mul]
    rw [mul_comm c₂.val c₁.val]
    abel
  rw [hdiff]
  have hu₂_mem : u₂ ∈ pbwSpan A (pbwDeg m₂) := by
    rw [hu₂_eq]
    exact Submodule.add_mem _ (pbwSpan_mono A (by omega) hu₂)
      (Submodule.smul_mem _ _ (pbwMonomial_mem_pbwSpan le_rfl))
  have hm₁_mem : pbwMonomial (R := R) A m₁ ∈ pbwSpan A (pbwDeg m₁) :=
    pbwMonomial_mem_pbwSpan le_rfl
  have h1 : r₁ * u₂ ∈ pbwSpan A (pbwDeg m₁ + pbwDeg m₂ - 1) :=
    pbwSpan_mono A (by omega) (pbwSpan_mul A hu₁ hu₂_mem)
  have h2 : pbwMonomial A m₁ * r₂ ∈ pbwSpan A (pbwDeg m₁ + pbwDeg m₂ - 1) :=
    pbwSpan_mono A (by omega) (pbwSpan_mul A hm₁_mem hu₂)
  have h3 : pbwMonomial A m₁ * pbwMonomial A m₂ - c₀.val • pbwMonomial A M ∈
      pbwSpan A (pbwDeg m₁ + pbwDeg m₂ - 1) := hc₀
  exact Submodule.add_mem _ (Submodule.add_mem _ h1 (Submodule.smul_mem _ _ h2))
    (Submodule.smul_mem _ _ h3)

private lemma bezout_pos_split {p q : ℤ} (hq : 0 < q) (hpq : q < p) (hcop : Int.gcd p q = 1) :
    ∃ p₁ q₁ : ℤ, 1 ≤ p₁ ∧ p₁ < p ∧ 1 ≤ q₁ ∧ q₁ ≤ q ∧ p * q₁ - q * p₁ = 1 ∧ q₁ ≤ p₁ ∧
      q - q₁ ≤ p - p₁ := by
  have hp : 0 < p := lt_trans hq hpq
  set a := Int.gcdA q p
  set p₁ := (-a) % p
  have hp₁_nonneg : 0 ≤ p₁ := Int.emod_nonneg (-a) (ne_of_gt hp)
  have hp₁_lt : p₁ < p := Int.emod_lt_of_pos (-a) hp
  have hbez : q * a + p * Int.gcdB q p = 1 := by
    have h := Int.gcd_eq_gcd_ab q p
    rw [Int.gcd_comm, hcop] at h
    simpa using h.symm
  have hdvd : p ∣ 1 + q * p₁ := by
    refine ⟨Int.gcdB q p - q * ((-a) / p), ?_⟩
    have hdiv : p * ((-a) / p) + (-a) % p = -a := Int.mul_ediv_add_emod (-a) p
    change 1 + q * ((-a) % p) = p * (Int.gcdB q p - q * ((-a) / p))
    linear_combination -hbez + q * hdiv
  rcases hdvd with ⟨q₁, hq₁⟩
  have hpq₁ : p * q₁ - q * p₁ = 1 := by linarith
  have hp₁_pos : 1 ≤ p₁ := by
    by_contra h0
    have hp₁0 : p₁ = 0 := by omega
    rw [hp₁0, mul_zero, sub_zero] at hpq₁
    have hle1 : q₁ ≤ 0 ∨ 1 ≤ q₁ := by omega
    rcases hle1 with hle | hge <;> nlinarith
  have hq₁_pos : 1 ≤ q₁ := by nlinarith
  have hq₁_le_q : q₁ ≤ q := by nlinarith
  have hq₁_le_p₁ : q₁ ≤ p₁ := by nlinarith
  have hdiff_le : q - q₁ ≤ p - p₁ := by
    have h1 : p * (q - q₁) = q * (p - p₁) - 1 := by linarith
    nlinarith
  exact ⟨p₁, q₁, hp₁_pos, hp₁_lt, hq₁_pos, hq₁_le_q, hpq₁, hq₁_le_p₁, hdiff_le⟩

private lemma torusCurve_toHalfPlane (A : Rˣ) (a b : ℤ) :
    torusCurve (R := R) A (HalfPlane.toHalfPlane a b).p (HalfPlane.toHalfPlane a b).q =
      torusCurve A a b := by
  rw [HalfPlane.toHalfPlane]
  by_cases h : IsHalfPlane a b
  · rw [dite_eq_left h]
  · rw [dite_eq_right h]; exact torusCurve_neg A a b

private lemma gcd_toHalfPlane (a b : ℤ) :
    Int.gcd (HalfPlane.toHalfPlane a b).p (HalfPlane.toHalfPlane a b).q = Int.gcd a b := by
  rw [HalfPlane.toHalfPlane]
  by_cases h : IsHalfPlane a b
  · rw [dite_eq_left h]
  · rw [dite_eq_right h]; simp

private lemma natAbs_toHalfPlane_sum (a b : ℤ) :
    (HalfPlane.toHalfPlane a b).p.natAbs + (HalfPlane.toHalfPlane a b).q.natAbs =
      a.natAbs + b.natAbs := by
  rw [HalfPlane.toHalfPlane]
  by_cases h : IsHalfPlane a b
  · rw [dite_eq_left h]
  · rw [dite_eq_right h]; simp

private lemma pbwDeg_sectorTriple_toHalfPlane_lt_of_pos {p q p₁ q₁ : ℤ}
    (_ : 1 ≤ p₁) (_ : p₁ < p) (_ : 1 ≤ q₁) (_ : q₁ ≤ q)
    (_ : q₁ ≤ p₁) (_ : q - q₁ ≤ p - p₁) (_ : q < p) :
    pbwDeg (sectorTriple (HalfPlane.toHalfPlane (p₁ - (p - p₁)) (q₁ - (q - q₁)))) < p.toNat := by
  set a := p₁ - (p - p₁)
  set b := q₁ - (q - q₁)
  have ha_abs : a.natAbs < p.toNat := by omega
  have hb_abs : b.natAbs < p.toNat := by omega
  have hab_opp : (0 ≤ a ∧ b ≤ 0) ∨ (a ≤ 0 ∧ 0 ≤ b) → a.natAbs + b.natAbs < p.toNat := by
    intro h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  rw [HalfPlane.toHalfPlane]
  by_cases h : IsHalfPlane a b
  · rw [dite_eq_left h]
    have h' := (isHalfPlane_iff a b).mp h
    dsimp only [sectorTriple, pbwDeg]
    split_ifs <;> dsimp <;> omega
  · rw [dite_eq_right h]
    rw [isHalfPlane_iff] at h
    dsimp only [sectorTriple, pbwDeg]
    split_ifs <;> dsimp <;> omega

private lemma pbwDeg_sectorTriple_toHalfPlane_swap (a b : ℤ) :
    pbwDeg (sectorTriple (HalfPlane.toHalfPlane a b)) =
      pbwDeg (sectorTriple (HalfPlane.toHalfPlane b a)) := by
  have hformula : ∀ x y : ℤ,
      pbwDeg (sectorTriple (HalfPlane.toHalfPlane x y)) =
        if (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0) then max x.natAbs y.natAbs
        else x.natAbs + y.natAbs := by
    intro x y
    rw [HalfPlane.toHalfPlane]
    by_cases h : IsHalfPlane x y
    · rw [dite_eq_left h]
      have h' := (isHalfPlane_iff x y).mp h
      dsimp only [sectorTriple, pbwDeg]
      split_ifs <;> dsimp <;> omega
    · rw [dite_eq_right h]
      rw [isHalfPlane_iff] at h
      dsimp only [sectorTriple, pbwDeg]
      split_ifs <;> dsimp <;> omega
  rw [hformula a b, hformula b a]
  split_ifs <;> omega

private lemma torusCurve_prim_mod_pbwSpan (A : Rˣ) :
    ∀ n : ℕ, ∀ s : HalfPlane, s.p.natAbs + s.q.natAbs = n → Int.gcd s.p s.q = 1 →
      ∃ u : Rˣ, torusCurve (R := R) A s.p s.q -
        u.val • pbwMonomial A (sectorTriple s) ∈ pbwSpan A (pbwDeg (sectorTriple s) - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hn hcop
    rcases s with ⟨p, q, hpq⟩
    dsimp only at hn hcop ⊢
    have hpq' := (isHalfPlane_iff p q).mp hpq
    by_cases hp0 : p = 0
    · subst hp0
      have hq1 : q = 1 := by
        have hqabs : q.natAbs = 1 := by simpa using hcop
        omega
      subst hq1
      refine ⟨1, ?_⟩
      have hsec : sectorTriple ⟨0, 1, hpq⟩ = (0, 1, 0) := rfl
      rw [hsec, torusCurve_zero_one, pbwMonomial_def]
      simp
    · have hp_pos : 0 < p := by omega
      by_cases hq0 : q = 0
      · subst hq0
        have hp1 : p = 1 := by
          have hpabs : p.natAbs = 1 := by simpa using hcop
          omega
        subst hp1
        refine ⟨1, ?_⟩
        have hsec : sectorTriple ⟨1, 0, hpq⟩ = (1, 0, 0) := rfl
        rw [hsec, torusCurve_one_zero, pbwMonomial_def]
        simp
      · by_cases hqp_eq : q = p
        · subst hqp_eq
          have hq1 : q = 1 := by
            have hqabs : q.natAbs = 1 := by simpa using hcop
            omega
          subst hq1
          refine ⟨1, ?_⟩
          have hsec : sectorTriple ⟨1, 1, hpq⟩ = (0, 0, 1) := rfl
          rw [hsec, torusCurve_one_one, pbwMonomial_def]
          simp
        · by_cases hqp_neg : q = -p
          · have hp1 : p = 1 := by
              have hpabs : p.natAbs = 1 := by
                rw [hqp_neg, Int.gcd_neg, Int.gcd_self] at hcop; exact hcop
              omega
            subst hp1
            have hq_neg1 : q = -1 := by omega
            subst hq_neg1
            refine ⟨A, ?_⟩
            have hsec : sectorTriple ⟨1, -1, hpq⟩ = (1, 1, 0) := rfl
            have hcurv : torusCurve (R := R) A 1 (-1) = zAlt A := by
              have hact : (tauPlus (R := R) A).symm (y A) = torusCurve A 1 (-1) := by
                rw [show y (R := R) A = torusCurve A 0 (-1) by
                  rw [show torusCurve (R := R) A 0 (-1) = torusCurve A (-0) (-1) by simp,
                    torusCurve_neg, torusCurve_zero_one]]
                apply (AlgEquiv.symm_apply_eq _).mpr
                rw [tauPlus_def, sl2Act_torusCurve]
                simp [ModularGroup.coe_T]
              rw [← hact, AlgEquiv.symm_apply_eq, tauPlus_def, sl2Act_T, AlgEquiv.mul_apply,
                sTwist_zAlt, uTwist_z]
            rw [hsec, hcurv, zAlt_eq]
            have hxy : pbwMonomial (R := R) A (1, 1, 0) = x A * y A := by
              simp [pbwMonomial_def]
            rw [hxy]
            have hdiff : A.val • (x (R := R) A * y A) - (A ^ 2 : Rˣ).val • z A -
                A.val • (x A * y A) = -((A ^ 2 : Rˣ).val • z A) := by abel
            rw [hdiff]
            have hz1 : z (R := R) A ∈ pbwSpan A 1 := by
              simpa [pbwMonomial_def] using
                pbwMonomial_mem_pbwSpan (R := R) (A := A) (a := 0) (b := 0) (c := 1) le_rfl
            exact Submodule.neg_mem _ (Submodule.smul_mem _ _ hz1)
          · by_cases hq_pos : 0 < q
            · by_cases hqp : q < p
              · obtain ⟨p₁, q₁, hp₁_pos, hp₁_lt, hq₁_pos, hq₁_le_q, hdet, hq₁_le_p₁, hdiff_le⟩ :=
                  bezout_pos_split hq_pos hqp hcop
                set p₂ := p - p₁
                set q₂ := q - q₁
                have hp₂_pos : 1 ≤ p₂ := by omega
                have hq₂_nonneg : 0 ≤ q₂ := by omega
                have hdet12 : p₁ * q₂ - p₂ * q₁ = -1 := by
                  change p₁ * (q - q₁) - (p - p₁) * q₁ = -1; linarith
                have hcop₁ : Int.gcd p₁ q₁ = 1 := by
                  apply Nat.eq_one_of_dvd_one
                  have hdvd : (Int.gcd p₁ q₁ : ℤ) ∣ p₁ * q₂ - p₂ * q₁ :=
                    dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left p₁ q₁) q₂)
                      (dvd_mul_of_dvd_right (Int.gcd_dvd_right p₁ q₁) p₂)
                  rw [hdet12] at hdvd
                  exact Int.ofNat_dvd.mp (dvd_neg.mp hdvd)
                have hcop₂ : Int.gcd p₂ q₂ = 1 := by
                  apply Nat.eq_one_of_dvd_one
                  have hdvd : (Int.gcd p₂ q₂ : ℤ) ∣ p₁ * q₂ - p₂ * q₁ :=
                    dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_right p₂ q₂) p₁)
                      (dvd_mul_of_dvd_left (Int.gcd_dvd_left p₂ q₂) q₁)
                  rw [hdet12] at hdvd
                  exact Int.ofNat_dvd.mp (dvd_neg.mp hdvd)
                let s₁ : HalfPlane := ⟨p₁, q₁, (isHalfPlane_iff _ _).mpr (Or.inl (by omega))⟩
                let s₂ : HalfPlane := ⟨p₂, q₂, (isHalfPlane_iff _ _).mpr (Or.inl (by omega))⟩
                obtain ⟨u₁, hu₁⟩ := ih (p₁.natAbs + q₁.natAbs) (by omega) s₁ rfl hcop₁
                obtain ⟨u₂, hu₂⟩ := ih (p₂.natAbs + q₂.natAbs) (by omega) s₂ rfl hcop₂
                have ht₁ : sectorTriple s₁ = ((p₁ - q₁).toNat, 0, q₁.toNat) := by
                  dsimp only [sectorTriple, s₁]; split_ifs <;> (ext <;> dsimp <;> omega)
                have ht₂ : sectorTriple s₂ = ((p₂ - q₂).toNat, 0, q₂.toNat) := by
                  dsimp only [sectorTriple, s₂]; split_ifs <;> (ext <;> dsimp <;> omega)
                have ht : sectorTriple ⟨p, q, hpq⟩ = ((p - q).toNat, 0, q.toNat) := by
                  dsimp only [sectorTriple]; split_ifs <;> (ext <;> dsimp <;> omega)
                have hsum_t : ((sectorTriple s₁).1 + (sectorTriple s₂).1,
                    (sectorTriple s₁).2.1 + (sectorTriple s₂).2.1,
                    (sectorTriple s₁).2.2 + (sectorTriple s₂).2.2) =
                    sectorTriple ⟨p, q, hpq⟩ := by
                  rw [ht₁, ht₂, ht]; ext <;> dsimp <;> omega
                have hd₁ : 0 < pbwDeg (sectorTriple s₁) := by rw [ht₁]; dsimp [pbwDeg]; omega
                have hd₂ : 0 < pbwDeg (sectorTriple s₂) := by rw [ht₂]; dsimp [pbwDeg]; omega
                obtain ⟨u_prod, hu_prod⟩ := mul_mod_pbwSpan hd₁ hd₂ hu₁ hu₂
                rw [hsum_t, show pbwDeg (sectorTriple s₁) + pbwDeg (sectorTriple s₂) =
                  pbwDeg (sectorTriple ⟨p, q, hpq⟩) by
                    rw [ht₁, ht₂, ht]; dsimp [pbwDeg]; omega] at hu_prod
                have hfg := torusCurve_mul_det_one (R := R) A
                  (p := p₁) (q := q₁) (r := p₂) (s := q₂) (by rw [hdet12]; rfl)
                rw [hdet12, neg_neg, zpow_neg_one, zpow_one,
                  show p₁ + p₂ = p by omega, show q₁ + q₂ = q by omega] at hfg
                have hrem : torusCurve (R := R) A (p₁ - p₂) (q₁ - q₂) ∈
                    pbwSpan A (pbwDeg (sectorTriple ⟨p, q, hpq⟩) - 1) := by
                  set sr := HalfPlane.toHalfPlane (p₁ - p₂) (q₁ - q₂)
                  have hcop_r : Int.gcd sr.p sr.q = 1 := by
                    rw [gcd_toHalfPlane]
                    apply Nat.eq_one_of_dvd_one
                    have hdet_r : (p₁ - p₂) * q₂ - p₂ * (q₁ - q₂) = -1 := by linarith
                    have hdvd : (Int.gcd (p₁ - p₂) (q₁ - q₂) : ℤ) ∣
                        (p₁ - p₂) * q₂ - p₂ * (q₁ - q₂) :=
                      dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) q₂)
                        (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) p₂)
                    rw [hdet_r] at hdvd
                    exact Int.ofNat_dvd.mp (dvd_neg.mp hdvd)
                  have hsum_lt : sr.p.natAbs + sr.q.natAbs < n := by
                    rw [natAbs_toHalfPlane_sum]; omega
                  obtain ⟨ur, hur⟩ := ih (sr.p.natAbs + sr.q.natAbs) hsum_lt sr rfl hcop_r
                  rw [torusCurve_toHalfPlane] at hur
                  have hmem_sr : torusCurve (R := R) A (p₁ - p₂) (q₁ - q₂) ∈
                      pbwSpan A (pbwDeg (sectorTriple sr)) := by
                    have heq : torusCurve (R := R) A (p₁ - p₂) (q₁ - q₂) =
                        (torusCurve A (p₁ - p₂) (q₁ - q₂) -
                          ur.val • pbwMonomial A (sectorTriple sr)) +
                          ur.val • pbwMonomial A (sectorTriple sr) := by abel
                    rw [heq]
                    exact Submodule.add_mem _ (pbwSpan_mono A (by omega) hur)
                      (Submodule.smul_mem _ _ (pbwMonomial_mem_pbwSpan le_rfl))
                  have hdeg_lt : pbwDeg (sectorTriple sr) < p.toNat :=
                    pbwDeg_sectorTriple_toHalfPlane_lt_of_pos hp₁_pos hp₁_lt hq₁_pos hq₁_le_q
                      hq₁_le_p₁ hdiff_le hqp
                  have hdeg_eq : pbwDeg (sectorTriple ⟨p, q, hpq⟩) = p.toNat := by
                    rw [ht]; dsimp [pbwDeg]; omega
                  exact pbwSpan_mono A (by omega) hmem_sr
                refine ⟨A * u_prod, ?_⟩
                have hrel : torusCurve (R := R) A p q -
                    (A * u_prod : Rˣ).val • pbwMonomial A (sectorTriple ⟨p, q, hpq⟩) =
                    A.val • (torusCurve A p₁ q₁ * torusCurve A p₂ q₂ -
                      u_prod.val • pbwMonomial A (sectorTriple ⟨p, q, hpq⟩)) -
                      (A ^ 2 : Rˣ).val • torusCurve A (p₁ - p₂) (q₁ - q₂) := by
                  have hfg' : A.val • (torusCurve (R := R) A p₁ q₁ * torusCurve A p₂ q₂) =
                      torusCurve A p q + (A ^ 2 : Rˣ).val • torusCurve A (p₁ - p₂) (q₁ - q₂) := by
                    rw [hfg, smul_add, Units.smul_def, Units.smul_def, smul_smul, smul_smul,
                      Units.mul_inv, one_smul, ← sq, ← Units.val_pow_eq_pow_val]
                  have hpq_eq : torusCurve (R := R) A p q =
                      A.val • (torusCurve A p₁ q₁ * torusCurve A p₂ q₂) -
                        (A ^ 2 : Rˣ).val • torusCurve A (p₁ - p₂) (q₁ - q₂) :=
                    eq_sub_of_add_eq hfg'.symm
                  rw [hpq_eq, smul_sub, smul_smul, Units.val_mul]
                  abel
                rw [hrel]
                exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hu_prod)
                  (Submodule.smul_mem _ _ hrem)
              · have hp_lt_q : p < q := by omega
                obtain ⟨q₁, p₁, hq₁_pos, hq₁_lt, hp₁_pos, hp₁_le, hdet, hp₁_le_q₁, hdiff_le⟩ :=
                  bezout_pos_split hp_pos hp_lt_q (by rw [Int.gcd_comm]; exact hcop)
                set q₂ := q - q₁
                set p₂ := p - p₁
                have hq₂_pos : 1 ≤ q₂ := by omega
                have hp₂_nonneg : 0 ≤ p₂ := by omega
                have hdet12 : p₁ * q₂ - p₂ * q₁ = 1 := by
                  change p₁ * (q - q₁) - (p - p₁) * q₁ = 1; linarith
                have hcop₁ : Int.gcd p₁ q₁ = 1 := by
                  apply Nat.eq_one_of_dvd_one
                  have hdvd : (Int.gcd p₁ q₁ : ℤ) ∣ p₁ * q₂ - p₂ * q₁ :=
                    dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left p₁ q₁) q₂)
                      (dvd_mul_of_dvd_right (Int.gcd_dvd_right p₁ q₁) p₂)
                  rw [hdet12] at hdvd
                  exact Int.ofNat_dvd.mp hdvd
                have hcop₂ : Int.gcd p₂ q₂ = 1 := by
                  apply Nat.eq_one_of_dvd_one
                  have hdvd : (Int.gcd p₂ q₂ : ℤ) ∣ p₁ * q₂ - p₂ * q₁ :=
                    dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_right p₂ q₂) p₁)
                      (dvd_mul_of_dvd_left (Int.gcd_dvd_left p₂ q₂) q₁)
                  rw [hdet12] at hdvd
                  exact Int.ofNat_dvd.mp hdvd
                let s₁ : HalfPlane := ⟨p₁, q₁, (isHalfPlane_iff _ _).mpr (Or.inl (by omega))⟩
                let s₂ : HalfPlane := ⟨p₂, q₂, (isHalfPlane_iff _ _).mpr (by omega)⟩
                obtain ⟨u₁, hu₁⟩ := ih (p₁.natAbs + q₁.natAbs) (by omega) s₁ rfl hcop₁
                obtain ⟨u₂, hu₂⟩ := ih (p₂.natAbs + q₂.natAbs) (by omega) s₂ rfl hcop₂
                have ht₁ : sectorTriple s₁ = (0, (q₁ - p₁).toNat, p₁.toNat) := by
                  dsimp only [sectorTriple, s₁]; split_ifs <;> (ext <;> dsimp <;> omega)
                have ht₂ : sectorTriple s₂ = (0, (q₂ - p₂).toNat, p₂.toNat) := by
                  dsimp only [sectorTriple, s₂]; split_ifs <;> (ext <;> dsimp <;> omega)
                have ht : sectorTriple ⟨p, q, hpq⟩ = (0, (q - p).toNat, p.toNat) := by
                  dsimp only [sectorTriple]; split_ifs <;> (ext <;> dsimp <;> omega)
                have hsum_t : ((sectorTriple s₁).1 + (sectorTriple s₂).1,
                    (sectorTriple s₁).2.1 + (sectorTriple s₂).2.1,
                    (sectorTriple s₁).2.2 + (sectorTriple s₂).2.2) =
                    sectorTriple ⟨p, q, hpq⟩ := by
                  rw [ht₁, ht₂, ht]; ext <;> dsimp <;> omega
                have hd₁ : 0 < pbwDeg (sectorTriple s₁) := by rw [ht₁]; dsimp [pbwDeg]; omega
                have hd₂ : 0 < pbwDeg (sectorTriple s₂) := by rw [ht₂]; dsimp [pbwDeg]; omega
                obtain ⟨u_prod, hu_prod⟩ := mul_mod_pbwSpan hd₁ hd₂ hu₁ hu₂
                rw [hsum_t, show pbwDeg (sectorTriple s₁) + pbwDeg (sectorTriple s₂) =
                  pbwDeg (sectorTriple ⟨p, q, hpq⟩) by
                    rw [ht₁, ht₂, ht]; dsimp [pbwDeg]; omega] at hu_prod
                have hfg := torusCurve_mul_det_one (R := R) A
                  (p := p₁) (q := q₁) (r := p₂) (s := q₂) (by rw [hdet12]; rfl)
                rw [hdet12, zpow_one, zpow_neg_one,
                  show p₁ + p₂ = p by omega, show q₁ + q₂ = q by omega] at hfg
                have hrem : torusCurve (R := R) A (p₁ - p₂) (q₁ - q₂) ∈
                    pbwSpan A (pbwDeg (sectorTriple ⟨p, q, hpq⟩) - 1) := by
                  set sr := HalfPlane.toHalfPlane (p₁ - p₂) (q₁ - q₂)
                  have hcop_r : Int.gcd sr.p sr.q = 1 := by
                    rw [gcd_toHalfPlane]
                    apply Nat.eq_one_of_dvd_one
                    have hdet_r : (p₁ - p₂) * q₂ - p₂ * (q₁ - q₂) = 1 := by linarith
                    have hdvd : (Int.gcd (p₁ - p₂) (q₁ - q₂) : ℤ) ∣
                        (p₁ - p₂) * q₂ - p₂ * (q₁ - q₂) :=
                      dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) q₂)
                        (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) p₂)
                    rw [hdet_r] at hdvd
                    exact Int.ofNat_dvd.mp hdvd
                  have hsum_lt : sr.p.natAbs + sr.q.natAbs < n := by
                    rw [natAbs_toHalfPlane_sum]; omega
                  obtain ⟨ur, hur⟩ := ih (sr.p.natAbs + sr.q.natAbs) hsum_lt sr rfl hcop_r
                  rw [torusCurve_toHalfPlane] at hur
                  have hmem_sr : torusCurve (R := R) A (p₁ - p₂) (q₁ - q₂) ∈
                      pbwSpan A (pbwDeg (sectorTriple sr)) := by
                    have heq : torusCurve (R := R) A (p₁ - p₂) (q₁ - q₂) =
                        (torusCurve A (p₁ - p₂) (q₁ - q₂) -
                          ur.val • pbwMonomial A (sectorTriple sr)) +
                          ur.val • pbwMonomial A (sectorTriple sr) := by abel
                    rw [heq]
                    exact Submodule.add_mem _ (pbwSpan_mono A (by omega) hur)
                      (Submodule.smul_mem _ _ (pbwMonomial_mem_pbwSpan le_rfl))
                  have hdeg_lt_swap :
                      pbwDeg (sectorTriple (HalfPlane.toHalfPlane (q₁ - q₂) (p₁ - p₂))) < q.toNat :=
                    pbwDeg_sectorTriple_toHalfPlane_lt_of_pos hq₁_pos hq₁_lt hp₁_pos hp₁_le
                      hp₁_le_q₁ hdiff_le hp_lt_q
                  have hdeg_sym :
                      pbwDeg (sectorTriple sr) =
                        pbwDeg (sectorTriple (HalfPlane.toHalfPlane (q₁ - q₂) (p₁ - p₂))) :=
                    pbwDeg_sectorTriple_toHalfPlane_swap (p₁ - p₂) (q₁ - q₂)
                  have hdeg_eq : pbwDeg (sectorTriple ⟨p, q, hpq⟩) = q.toNat := by
                    rw [ht]; dsimp [pbwDeg]; omega
                  exact pbwSpan_mono A (by omega) hmem_sr
                refine ⟨A⁻¹ * u_prod, ?_⟩
                have hrel : torusCurve (R := R) A p q -
                    (A⁻¹ * u_prod : Rˣ).val • pbwMonomial A (sectorTriple ⟨p, q, hpq⟩) =
                    (↑A⁻¹ : R) • (torusCurve A p₁ q₁ * torusCurve A p₂ q₂ -
                      u_prod.val • pbwMonomial A (sectorTriple ⟨p, q, hpq⟩)) -
                      (A ^ (-2 : ℤ) : Rˣ).val • torusCurve A (p₁ - p₂) (q₁ - q₂) := by
                  have hfg' : (↑A⁻¹ : R) • (torusCurve (R := R) A p₁ q₁ * torusCurve A p₂ q₂) =
                      torusCurve A p q +
                        (A ^ (-2 : ℤ) : Rˣ).val • torusCurve A (p₁ - p₂) (q₁ - q₂) := by
                    rw [hfg, smul_add, Units.smul_def, Units.smul_def, smul_smul, smul_smul,
                      Units.inv_mul, one_smul, ← sq, ← val_zpow_neg_two_cl]
                  have hpq_eq : torusCurve (R := R) A p q =
                      (↑A⁻¹ : R) • (torusCurve A p₁ q₁ * torusCurve A p₂ q₂) -
                        (A ^ (-2 : ℤ) : Rˣ).val • torusCurve A (p₁ - p₂) (q₁ - q₂) :=
                    eq_sub_of_add_eq hfg'.symm
                  rw [hpq_eq, smul_sub, smul_smul, Units.val_mul]
                  abel
                rw [hrel]
                exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hu_prod)
                  (Submodule.smul_mem _ _ hrem)
            · have hq_neg : q < 0 := by omega
              set q' := -q
              have hq'_pos : 0 < q' := by omega
              have hcop' : Int.gcd p q' = 1 := by simp [q', hcop]
              by_cases hqp' : q' < p
              · obtain ⟨p₁, q₁', hp₁_pos, hp₁_lt, hq₁'_pos, hq₁'_le, hdet, _, _⟩ :=
                  bezout_pos_split hq'_pos hqp' hcop'
                set p₂ := p - p₁
                set q₂' := q' - q₁'
                have hdet12 : p₁ * (-q₂') - p₂ * (-q₁') = 1 := by
                  change p₁ * -(q' - q₁') - (p - p₁) * (-q₁') = 1; linarith
                have hcop₁ : Int.gcd p₁ (-q₁') = 1 := by
                  apply Nat.eq_one_of_dvd_one
                  have hdvd : (Int.gcd p₁ (-q₁') : ℤ) ∣ p₁ * (-q₂') - p₂ * (-q₁') :=
                    dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left p₁ (-q₁')) (-q₂'))
                      (dvd_mul_of_dvd_right (Int.gcd_dvd_right p₁ (-q₁')) p₂)
                  rw [hdet12] at hdvd
                  exact Int.ofNat_dvd.mp hdvd
                have hcop₂ : Int.gcd p₂ (-q₂') = 1 := by
                  apply Nat.eq_one_of_dvd_one
                  have hdvd : (Int.gcd p₂ (-q₂') : ℤ) ∣ p₁ * (-q₂') - p₂ * (-q₁') :=
                    dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_right p₂ (-q₂')) p₁)
                      (dvd_mul_of_dvd_left (Int.gcd_dvd_left p₂ (-q₂')) (-q₁'))
                  rw [hdet12] at hdvd
                  exact Int.ofNat_dvd.mp hdvd
                let s₁ : HalfPlane := ⟨p₁, -q₁', (isHalfPlane_iff _ _).mpr (Or.inl (by omega))⟩
                let s₂ : HalfPlane := ⟨p₂, -q₂', (isHalfPlane_iff _ _).mpr (Or.inl (by omega))⟩
                obtain ⟨u₁, hu₁⟩ := ih (p₁.natAbs + (-q₁').natAbs) (by omega) s₁ rfl hcop₁
                obtain ⟨u₂, hu₂⟩ := ih (p₂.natAbs + (-q₂').natAbs) (by omega) s₂ rfl hcop₂
                have ht₁ : sectorTriple s₁ = (p₁.toNat, q₁'.toNat, 0) := by
                  dsimp only [sectorTriple, s₁]; split_ifs <;> (ext <;> dsimp <;> omega)
                have ht₂ : sectorTriple s₂ = (p₂.toNat, q₂'.toNat, 0) := by
                  dsimp only [sectorTriple, s₂]; split_ifs <;> (ext <;> dsimp <;> omega)
                have ht : sectorTriple ⟨p, q, hpq⟩ = (p.toNat, q'.toNat, 0) := by
                  dsimp only [sectorTriple]; split_ifs <;> (ext <;> dsimp <;> omega)
                have hsum_t : ((sectorTriple s₁).1 + (sectorTriple s₂).1,
                    (sectorTriple s₁).2.1 + (sectorTriple s₂).2.1,
                    (sectorTriple s₁).2.2 + (sectorTriple s₂).2.2) =
                    sectorTriple ⟨p, q, hpq⟩ := by
                  rw [ht₁, ht₂, ht]; ext <;> dsimp <;> omega
                have hd₁ : 0 < pbwDeg (sectorTriple s₁) := by rw [ht₁]; dsimp [pbwDeg]; omega
                have hd₂ : 0 < pbwDeg (sectorTriple s₂) := by rw [ht₂]; dsimp [pbwDeg]; omega
                obtain ⟨u_prod, hu_prod⟩ := mul_mod_pbwSpan hd₁ hd₂ hu₁ hu₂
                rw [hsum_t, show pbwDeg (sectorTriple s₁) + pbwDeg (sectorTriple s₂) =
                  pbwDeg (sectorTriple ⟨p, q, hpq⟩) by
                    rw [ht₁, ht₂, ht]; dsimp [pbwDeg]; omega] at hu_prod
                have hfg := torusCurve_mul_det_one (R := R) A
                  (p := p₁) (q := -q₁') (r := p₂) (s := -q₂') (by rw [hdet12]; rfl)
                rw [hdet12, zpow_one, zpow_neg_one,
                  show p₁ + p₂ = p by omega, show -q₁' + -q₂' = q by omega] at hfg
                have hrem : torusCurve (R := R) A (p₁ - p₂) (-q₁' - -q₂') ∈
                    pbwSpan A (pbwDeg (sectorTriple ⟨p, q, hpq⟩) - 1) := by
                  have hcs := torusCurve_mem_coordSpan (R := R) A (p₁ - p₂) (-q₁' - -q₂')
                  have hpbw := coordSpan_le_pbwSpan A (p₁ - p₂).natAbs (-q₁' - -q₂').natAbs hcs
                  refine pbwSpan_mono A ?_ hpbw
                  rw [ht]; dsimp [pbwDeg]; omega
                refine ⟨A⁻¹ * u_prod, ?_⟩
                have hrel : torusCurve (R := R) A p q -
                    (A⁻¹ * u_prod : Rˣ).val • pbwMonomial A (sectorTriple ⟨p, q, hpq⟩) =
                    (↑A⁻¹ : R) • (torusCurve A p₁ (-q₁') * torusCurve A p₂ (-q₂') -
                      u_prod.val • pbwMonomial A (sectorTriple ⟨p, q, hpq⟩)) -
                      (A ^ (-2 : ℤ) : Rˣ).val • torusCurve A (p₁ - p₂) (-q₁' - -q₂') := by
                  have hfg' : (↑A⁻¹ : R) • (torusCurve (R := R) A p₁ (-q₁') *
                        torusCurve A p₂ (-q₂')) =
                      torusCurve A p q +
                        (A ^ (-2 : ℤ) : Rˣ).val • torusCurve A (p₁ - p₂) (-q₁' - -q₂') := by
                    rw [hfg, smul_add, Units.smul_def, Units.smul_def, smul_smul, smul_smul,
                      Units.inv_mul, one_smul, ← sq, ← val_zpow_neg_two_cl]
                  have hpq_eq : torusCurve (R := R) A p q =
                      (↑A⁻¹ : R) • (torusCurve A p₁ (-q₁') * torusCurve A p₂ (-q₂')) -
                        (A ^ (-2 : ℤ) : Rˣ).val • torusCurve A (p₁ - p₂) (-q₁' - -q₂') :=
                    eq_sub_of_add_eq hfg'.symm
                  rw [hpq_eq, smul_sub, smul_smul, Units.val_mul]
                  abel
                rw [hrel]
                exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hu_prod)
                  (Submodule.smul_mem _ _ hrem)
              · have hp_lt_q' : p < q' := by omega
                have hcop'' : Int.gcd q' p = 1 := by rw [Int.gcd_comm]; exact hcop'
                obtain ⟨q₁', p₁, hq₁'_pos, hq₁'_lt, hp₁_pos, hp₁_le, hdet, _, _⟩ :=
                  bezout_pos_split hp_pos hp_lt_q' hcop''
                set q₂' := q' - q₁'
                set p₂ := p - p₁
                have hq₂'_pos : 1 ≤ q₂' := by omega
                have hp₂_nonneg : 0 ≤ p₂ := by omega
                have hdet12 : p₁ * (-q₂') - p₂ * (-q₁') = -1 := by
                  change p₁ * -(q' - q₁') - (p - p₁) * (-q₁') = -1; linarith
                have hcop₁ : Int.gcd p₁ (-q₁') = 1 := by
                  apply Nat.eq_one_of_dvd_one
                  have hdvd : (Int.gcd p₁ (-q₁') : ℤ) ∣ p₁ * (-q₂') - p₂ * (-q₁') :=
                    dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left p₁ (-q₁')) (-q₂'))
                      (dvd_mul_of_dvd_right (Int.gcd_dvd_right p₁ (-q₁')) p₂)
                  rw [hdet12] at hdvd
                  exact Int.ofNat_dvd.mp (dvd_neg.mp hdvd)
                have hcop₂ : Int.gcd p₂ (-q₂') = 1 := by
                  apply Nat.eq_one_of_dvd_one
                  have hdvd : (Int.gcd p₂ (-q₂') : ℤ) ∣ p₁ * (-q₂') - p₂ * (-q₁') :=
                    dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_right p₂ (-q₂')) p₁)
                      (dvd_mul_of_dvd_left (Int.gcd_dvd_left p₂ (-q₂')) (-q₁'))
                  rw [hdet12] at hdvd
                  exact Int.ofNat_dvd.mp (dvd_neg.mp hdvd)
                let s₁ : HalfPlane := ⟨p₁, -q₁', (isHalfPlane_iff _ _).mpr (Or.inl (by omega))⟩
                obtain ⟨u₁, hu₁⟩ := ih (p₁.natAbs + (-q₁').natAbs) (by omega) s₁ rfl hcop₁
                have ht₁ : sectorTriple s₁ = (p₁.toNat, q₁'.toNat, 0) := by
                  dsimp only [sectorTriple, s₁]; split_ifs <;> (ext <;> dsimp <;> omega)
                have ht : sectorTriple ⟨p, q, hpq⟩ = (p.toNat, q'.toNat, 0) := by
                  dsimp only [sectorTriple]; split_ifs <;> (ext <;> dsimp <;> omega)
                have hu₂_pair : ∃ u₂ : Rˣ, torusCurve (R := R) A p₂ (-q₂') -
                    u₂.val • pbwMonomial A (p₂.toNat, q₂'.toNat, 0) ∈
                      pbwSpan A (pbwDeg (p₂.toNat, q₂'.toNat, 0) - 1) := by
                  by_cases hp₂0 : p₂ = 0
                  · have hq₂'_eq : q₂' = 1 := by
                      rw [hp₂0] at hcop₂
                      have hqabs : (-q₂').natAbs = 1 := by simpa using hcop₂
                      omega
                    refine ⟨1, ?_⟩
                    rw [hp₂0, hq₂'_eq]
                    have hc : torusCurve (R := R) A 0 (-1) = y A := by
                      rw [show torusCurve (R := R) A 0 (-1) = torusCurve A (-0) (-1) by simp,
                        torusCurve_neg, torusCurve_zero_one]
                    rw [hc, pbwMonomial_def]; simp
                  · let s₂ : HalfPlane :=
                      ⟨p₂, -q₂', (isHalfPlane_iff _ _).mpr (Or.inl (by omega))⟩
                    obtain ⟨u₂, hu₂⟩ := ih (p₂.natAbs + (-q₂').natAbs) (by omega) s₂ rfl hcop₂
                    have ht₂ : sectorTriple s₂ = (p₂.toNat, q₂'.toNat, 0) := by
                      dsimp only [sectorTriple, s₂]; split_ifs <;> (ext <;> dsimp <;> omega)
                    rw [ht₂] at hu₂
                    exact ⟨u₂, hu₂⟩
                obtain ⟨u₂, hu₂⟩ := hu₂_pair
                have hd₁ : 0 < pbwDeg (sectorTriple s₁) := by rw [ht₁]; dsimp [pbwDeg]; omega
                have hd₂ : 0 < pbwDeg (p₂.toNat, q₂'.toNat, 0) := by dsimp [pbwDeg]; omega
                obtain ⟨u_prod, hu_prod⟩ := mul_mod_pbwSpan hd₁ hd₂ hu₁ hu₂
                have hsum_t : ((sectorTriple s₁).1 + p₂.toNat,
                    (sectorTriple s₁).2.1 + q₂'.toNat,
                    (sectorTriple s₁).2.2 + 0) =
                    sectorTriple ⟨p, q, hpq⟩ := by
                  rw [ht₁, ht]; ext <;> dsimp <;> omega
                rw [hsum_t, show pbwDeg (sectorTriple s₁) + pbwDeg (p₂.toNat, q₂'.toNat, 0) =
                  pbwDeg (sectorTriple ⟨p, q, hpq⟩) by
                    rw [ht₁, ht]; dsimp [pbwDeg]; omega] at hu_prod
                have hfg := torusCurve_mul_det_one (R := R) A
                  (p := p₁) (q := -q₁') (r := p₂) (s := -q₂') (by rw [hdet12]; rfl)
                rw [hdet12, neg_neg, zpow_neg_one, zpow_one,
                  show p₁ + p₂ = p by omega, show -q₁' + -q₂' = q by omega] at hfg
                have hrem : torusCurve (R := R) A (p₁ - p₂) (-q₁' - -q₂') ∈
                    pbwSpan A (pbwDeg (sectorTriple ⟨p, q, hpq⟩) - 1) := by
                  have hcs := torusCurve_mem_coordSpan (R := R) A (p₁ - p₂) (-q₁' - -q₂')
                  have hpbw := coordSpan_le_pbwSpan A (p₁ - p₂).natAbs (-q₁' - -q₂').natAbs hcs
                  refine pbwSpan_mono A ?_ hpbw
                  rw [ht]; dsimp [pbwDeg]; omega
                refine ⟨A * u_prod, ?_⟩
                have hrel : torusCurve (R := R) A p q -
                    (A * u_prod : Rˣ).val • pbwMonomial A (sectorTriple ⟨p, q, hpq⟩) =
                    A.val • (torusCurve A p₁ (-q₁') * torusCurve A p₂ (-q₂') -
                      u_prod.val • pbwMonomial A (sectorTriple ⟨p, q, hpq⟩)) -
                      (A ^ 2 : Rˣ).val • torusCurve A (p₁ - p₂) (-q₁' - -q₂') := by
                  have hfg' : A.val • (torusCurve (R := R) A p₁ (-q₁') *
                        torusCurve A p₂ (-q₂')) =
                      torusCurve A p q +
                        (A ^ 2 : Rˣ).val • torusCurve A (p₁ - p₂) (-q₁' - -q₂') := by
                    rw [hfg, smul_add, Units.smul_def, Units.smul_def, smul_smul, smul_smul,
                      Units.mul_inv, one_smul, ← sq, ← Units.val_pow_eq_pow_val]
                  have hpq_eq : torusCurve (R := R) A p q =
                      A.val • (torusCurve A p₁ (-q₁') * torusCurve A p₂ (-q₂')) -
                        (A ^ 2 : Rˣ).val • torusCurve A (p₁ - p₂) (-q₁' - -q₂') :=
                    eq_sub_of_add_eq hfg'.symm
                  rw [hpq_eq, smul_sub, smul_smul, Units.val_mul]
                  abel
                rw [hrel]
                exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hu_prod)
                  (Submodule.smul_mem _ _ hrem)

private lemma torusCurve_mod_pbwSpan (A : Rˣ) (s : HalfPlane) (hs : s ≠ HalfPlane.zero) :
    ∃ u : Rˣ, torusCurve (R := R) A s.p s.q -
      u.val • pbwMonomial A (sectorTriple s) ∈ pbwSpan A (pbwDeg (sectorTriple s) - 1) := by
  have hne : ¬(s.p = 0 ∧ s.q = 0) := by
    intro h; apply hs; ext <;> simp [h.1, h.2]
  set g : ℕ := Int.gcd s.p s.q
  have hg_pos : 0 < g := Nat.pos_of_ne_zero (mt Int.gcd_eq_zero_iff.mp hne)
  set p₀ : ℤ := s.p / (g : ℤ)
  set q₀ : ℤ := s.q / (g : ℤ)
  have hcop : Int.gcd p₀ q₀ = 1 := Int.gcd_ediv_gcd_ediv_gcd hg_pos
  have hp : (g : ℤ) * p₀ = s.p := Int.mul_ediv_cancel' (Int.gcd_dvd_left s.p s.q)
  have hq : (g : ℤ) * q₀ = s.q := Int.mul_ediv_cancel' (Int.gcd_dvd_right s.p s.q)
  have hpq₀ : IsHalfPlane p₀ q₀ := by
    rw [isHalfPlane_iff]
    have hs_hpq := (isHalfPlane_iff s.p s.q).mp s.hpq
    have hg_z : (0 : ℤ) < (g : ℤ) := Int.natCast_pos.mpr hg_pos
    rcases hs_hpq with hpos | ⟨hp0, hq0⟩
    · left; nlinarith
    · right
      have hp₀0 : p₀ = 0 := by nlinarith
      exact ⟨hp₀0, by nlinarith⟩
  let s₀ : HalfPlane := ⟨p₀, q₀, hpq₀⟩
  obtain ⟨u₀, hu₀⟩ := torusCurve_prim_mod_pbwSpan (R := R) A (p₀.natAbs + q₀.natAbs) s₀ rfl hcop
  have hdeg₀ : 0 < pbwDeg (sectorTriple s₀) := by
    have hne₀ : ¬(p₀ = 0 ∧ q₀ = 0) := by
      rintro ⟨h1, h2⟩; rw [h1, h2] at hcop; simp at hcop
    have hs₀_hpq := (isHalfPlane_iff p₀ q₀).mp hpq₀
    dsimp only [sectorTriple, pbwDeg, s₀]
    split_ifs <;> dsimp <;> omega
  have hscale : ∀ k : ℕ, 1 ≤ k →
      ∃ u : Rˣ, Polynomial.aeval (torusCurve (R := R) A p₀ q₀) (Polynomial.Chebyshev.C R (k : ℤ)) -
        u.val • pbwMonomial A
          (k * (sectorTriple s₀).1, k * (sectorTriple s₀).2.1, k * (sectorTriple s₀).2.2) ∈
          pbwSpan A (k * pbwDeg (sectorTriple s₀) - 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      rcases k with _ | _ | k
      · omega
      · refine ⟨u₀, ?_⟩
        simpa [one_mul] using hu₀
      · obtain ⟨u₁, hu₁⟩ := ih (k + 1) (by omega) (by omega)
        have hrec : Polynomial.Chebyshev.C R ((k + 2 : ℕ) : ℤ) =
            Polynomial.X * Polynomial.Chebyshev.C R ((k + 1 : ℕ) : ℤ) -
              Polynomial.Chebyshev.C R (k : ℤ) := by simp
        rw [hrec, map_sub, map_mul, Polynomial.aeval_X]
        set t₀ := sectorTriple s₀
        have hd₁ : 0 < pbwDeg ((k + 1) * t₀.1, (k + 1) * t₀.2.1, (k + 1) * t₀.2.2) := by
          dsimp [pbwDeg] at hdeg₀ ⊢; nlinarith
        have hdeg_mul : pbwDeg ((k + 1) * t₀.1, (k + 1) * t₀.2.1, (k + 1) * t₀.2.2) =
            (k + 1) * pbwDeg t₀ := by dsimp [pbwDeg]; ring
        rw [← hdeg_mul] at hu₁
        obtain ⟨u, hu⟩ := mul_mod_pbwSpan hdeg₀ hd₁ hu₀ hu₁
        refine ⟨u, ?_⟩
        have hsum_t : (t₀.1 + (k + 1) * t₀.1, t₀.2.1 + (k + 1) * t₀.2.1,
            t₀.2.2 + (k + 1) * t₀.2.2) =
            ((k + 2) * t₀.1, (k + 2) * t₀.2.1, (k + 2) * t₀.2.2) := by
          ext <;> dsimp <;> ring
        have hsum_d : pbwDeg t₀ + pbwDeg ((k + 1) * t₀.1, (k + 1) * t₀.2.1, (k + 1) * t₀.2.2) =
            (k + 2) * pbwDeg t₀ := by rw [hdeg_mul]; ring
        rw [hsum_t, hsum_d] at hu
        have hprev_mem : Polynomial.aeval (torusCurve (R := R) A p₀ q₀)
            (Polynomial.Chebyshev.C R (k : ℤ)) ∈ pbwSpan A ((k + 2) * pbwDeg t₀ - 1) := by
          rcases k with _ | k'
          · rw [Nat.cast_zero, Polynomial.Chebyshev.C_zero, map_ofNat]
            have h2 : (2 : PuncturedTorusSkein R A) = 1 + 1 := by rw [one_add_one_eq_two]
            rw [h2]
            exact Submodule.add_mem _ (one_mem_pbwSpan A _) (one_mem_pbwSpan A _)
          · obtain ⟨u₂, hu₂⟩ := ih (k' + 1) (by omega) (by omega)
            have heq : Polynomial.aeval (torusCurve (R := R) A p₀ q₀)
                (Polynomial.Chebyshev.C R ((k' + 1 : ℕ) : ℤ)) =
                (Polynomial.aeval (torusCurve (R := R) A p₀ q₀)
                  (Polynomial.Chebyshev.C R ((k' + 1 : ℕ) : ℤ)) -
                  u₂.val • pbwMonomial A
                    ((k' + 1) * t₀.1, (k' + 1) * t₀.2.1, (k' + 1) * t₀.2.2)) +
                  u₂.val • pbwMonomial A
                    ((k' + 1) * t₀.1, (k' + 1) * t₀.2.1, (k' + 1) * t₀.2.2) := by abel
            rw [heq]
            have hle_deg : (k' + 1) * pbwDeg t₀ ≤ (k' + 1 + 2) * pbwDeg t₀ - 1 := by
              have hlt : (k' + 1) * pbwDeg t₀ + 1 ≤ (k' + 1 + 2) * pbwDeg t₀ := by nlinarith
              omega
            have hle_deg' : (k' + 1) * pbwDeg t₀ - 1 ≤ (k' + 1 + 2) * pbwDeg t₀ - 1 := by omega
            have hsum_deg : (k' + 1) * t₀.1 + (k' + 1) * t₀.2.1 + (k' + 1) * t₀.2.2 =
                (k' + 1) * pbwDeg t₀ := by dsimp [pbwDeg]; ring
            exact Submodule.add_mem _ (pbwSpan_mono A hle_deg' hu₂)
              (Submodule.smul_mem _ _ (pbwMonomial_mem_pbwSpan (by rw [hsum_deg]; exact hle_deg)))
        have hsub : torusCurve (R := R) A p₀ q₀ *
              Polynomial.aeval (torusCurve A p₀ q₀) (Polynomial.Chebyshev.C R ((k + 1 : ℕ) : ℤ)) -
              Polynomial.aeval (torusCurve A p₀ q₀) (Polynomial.Chebyshev.C R (k : ℤ)) -
              u.val • pbwMonomial A ((k + 2) * t₀.1, (k + 2) * t₀.2.1, (k + 2) * t₀.2.2) =
            (torusCurve A p₀ q₀ *
              Polynomial.aeval (torusCurve A p₀ q₀) (Polynomial.Chebyshev.C R ((k + 1 : ℕ) : ℤ)) -
              u.val • pbwMonomial A ((k + 2) * t₀.1, (k + 2) * t₀.2.1, (k + 2) * t₀.2.2)) -
              Polynomial.aeval (torusCurve A p₀ q₀) (Polynomial.Chebyshev.C R (k : ℤ)) := by abel
        rw [hsub]
        exact Submodule.sub_mem _ hu hprev_mem
  obtain ⟨u, hu⟩ := hscale g hg_pos
  rw [aeval_chebyshev_C_torusCurve, hp, hq] at hu
  have hsec_scale : (g * (sectorTriple s₀).1, g * (sectorTriple s₀).2.1,
      g * (sectorTriple s₀).2.2) = sectorTriple s := by
    have htoNat : ∀ x : ℤ, 0 ≤ x → g * x.toNat = ((g : ℤ) * x).toNat := fun x hx ↦ by
      have h1 : (((g * x.toNat : ℕ) : ℤ)) = (g : ℤ) * x := by
        rw [Nat.cast_mul, Int.toNat_of_nonneg hx]
      have h2 : ((((g : ℤ) * x).toNat : ℕ) : ℤ) = (g : ℤ) * x :=
        Int.toNat_of_nonneg (mul_nonneg (Nat.cast_nonneg g) hx)
      exact Int.ofNat.inj (h1.trans h2.symm)
    rcases s with ⟨p, q, hpq⟩
    dsimp only [sectorTriple, s₀] at hp hq hpq₀ ⊢
    have hpq' := (isHalfPlane_iff p q).mp hpq
    have hpq₀' := (isHalfPlane_iff p₀ q₀).mp hpq₀
    have hg_z : (0 : ℤ) < (g : ℤ) := Int.natCast_pos.mpr hg_pos
    by_cases hp0 : p₀ = 0
    · have hp_0 : p = 0 := by rw [← hp, hp0, mul_zero]
      rw [ite_eq_left hp0, ite_eq_left hp_0]
      have hq₀_nn : 0 ≤ q₀ := by omega
      ext <;> dsimp
      · exact (htoNat q₀ hq₀_nn).trans (by rw [hq])
    · have hp₀_pos : 0 < p₀ := by omega
      have hp_ne0 : p ≠ 0 := by nlinarith
      rw [ite_eq_right hp0, ite_eq_right hp_ne0]
      by_cases hq0 : q₀ ≤ 0
      · have hq_le0 : q ≤ 0 := by nlinarith
        rw [ite_eq_left hq0, ite_eq_left hq_le0]
        ext <;> dsimp
        · exact (htoNat p₀ (by omega)).trans (by rw [hp])
        · exact (htoNat (-q₀) (by omega)).trans (by rw [show (g : ℤ) * -q₀ = -q by linarith])
      · have hq_gt0 : ¬q ≤ 0 := by nlinarith
        rw [ite_eq_right hq0, ite_eq_right hq_gt0]
        by_cases hqp : q₀ ≤ p₀
        · have hqp' : q ≤ p := by nlinarith
          rw [ite_eq_left hqp, ite_eq_left hqp']
          ext <;> dsimp
          · exact (htoNat (p₀ - q₀) (by omega)).trans
              (by rw [show (g : ℤ) * (p₀ - q₀) = p - q by linarith])
          · exact (htoNat q₀ (by omega)).trans (by rw [hq])
        · have hqp' : ¬q ≤ p := by nlinarith
          rw [ite_eq_right hqp, ite_eq_right hqp']
          ext <;> dsimp
          · exact (htoNat (q₀ - p₀) (by omega)).trans
              (by rw [show (g : ℤ) * (q₀ - p₀) = q - p by linarith])
          · exact (htoNat p₀ (by omega)).trans (by rw [hp])
  have hdeg_scale : g * pbwDeg (sectorTriple s₀) = pbwDeg (sectorTriple s) := by
    rw [← hsec_scale]; dsimp [pbwDeg]; ring
  rw [hsec_scale, hdeg_scale] at hu
  exact ⟨u, hu⟩

private lemma eta_pow_mod_pbwSpan (A : Rˣ) (k : ℕ) (hk : 1 ≤ k) :
    ∃ u : Rˣ, eta (R := R) A ^ k -
      u.val • pbwMonomial A (k, k, k) ∈ pbwSpan A (3 * k - 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · refine ⟨A, ?_⟩
      simpa using eta_sub_leading_mem_pbwSpan (R := R) A
    · obtain ⟨u₁, hu₁⟩ := ih (by omega)
      have h1 : eta (R := R) A - A.val • pbwMonomial A (1, 1, 1) ∈
          pbwSpan A (pbwDeg (1, 1, 1) - 1) := by
        simpa [pbwDeg] using eta_sub_leading_mem_pbwSpan (R := R) A
      have hd₁ : 0 < pbwDeg (1, 1, 1) := by decide
      have hd₂ : 0 < pbwDeg (k + 1, k + 1, k + 1) := by dsimp [pbwDeg]; omega
      have hu₁' : eta (R := R) A ^ (k + 1) - u₁.val • pbwMonomial A (k + 1, k + 1, k + 1) ∈
          pbwSpan A (pbwDeg (k + 1, k + 1, k + 1) - 1) := by
        simpa [pbwDeg, show k + 1 + (k + 1) + (k + 1) = 3 * (k + 1) by omega] using hu₁
      obtain ⟨u, hu⟩ := mul_mod_pbwSpan hd₁ hd₂ h1 hu₁'
      refine ⟨u, ?_⟩
      rw [pow_succ']
      simpa [pbwDeg, show 1 + (k + 1) = k + 2 by omega,
        show 3 + (k + 1 + (k + 1) + (k + 1)) = 3 * (k + 2) by omega] using hu

/-- Every non-origin $\mathcal{M}_T$-basis element differs from a unit scalar multiple of its
leading PBW monomial `pbwMonomial A (mtIndexEquiv idx)` by an element of `pbwSpan A (deg - 1)`. -/
theorem mtBasisElem_sub_leading_mem_pbwSpan (A : Rˣ) (idx : ℕ × HalfPlane)
    (hidx : idx ≠ (0, HalfPlane.zero)) :
    ∃ u : Rˣ, mtBasisElem (R := R) A idx -
      u.val • pbwMonomial A (mtIndexEquiv idx) ∈
        pbwSpan A ((mtIndexEquiv idx).1 + (mtIndexEquiv idx).2.1 + (mtIndexEquiv idx).2.2 - 1) := by
  rcases idx with ⟨k, s⟩
  by_cases hs : s = HalfPlane.zero
  · subst hs
    have hk : 1 ≤ k := by
      rcases k with _ | k
      · exact absurd rfl hidx
      · omega
    obtain ⟨u, hu⟩ := eta_pow_mod_pbwSpan (R := R) A k hk
    refine ⟨u, ?_⟩
    have hm : mtIndexEquiv (k, HalfPlane.zero) = (k, k, k) := by
      change (k + (sectorTriple HalfPlane.zero).1, k + (sectorTriple HalfPlane.zero).2.1,
        k + (sectorTriple HalfPlane.zero).2.2) = (k, k, k)
      have ht : sectorTriple HalfPlane.zero = (0, 0, 0) := by
        simp [sectorTriple, HalfPlane.zero]
      rw [ht]; simp
    rw [mtBasisElem_zero_slope, hm]
    simpa [show k + k + k = 3 * k by omega] using hu
  · obtain ⟨u_s, hu_s⟩ := torusCurve_mod_pbwSpan (R := R) A s hs
    rcases k with _ | k
    · refine ⟨u_s, ?_⟩
      have hm : mtIndexEquiv (0, s) = sectorTriple s := by
        change (0 + (sectorTriple s).1, 0 + (sectorTriple s).2.1,
          0 + (sectorTriple s).2.2) = sectorTriple s
        simp
      rw [mtBasisElem_of_ne_zero A 0 hs, pow_zero, one_mul, hm]
      exact hu_s
    · obtain ⟨u_k, hu_k⟩ := eta_pow_mod_pbwSpan (R := R) A (k + 1) (by omega)
      have hd₁ : 0 < pbwDeg (k + 1, k + 1, k + 1) := by dsimp [pbwDeg]; omega
      have hd₂ : 0 < pbwDeg (sectorTriple s) := by
        rcases s with ⟨p, q, hpq⟩
        have hne : ¬(p = 0 ∧ q = 0) := by
          intro h; apply hs; ext <;> simp [h.1, h.2]
        have hpq' := (isHalfPlane_iff p q).mp hpq
        dsimp only [sectorTriple, pbwDeg]
        split_ifs <;> dsimp <;> omega
      have hu_k' : eta (R := R) A ^ (k + 1) - u_k.val • pbwMonomial A (k + 1, k + 1, k + 1) ∈
          pbwSpan A (pbwDeg (k + 1, k + 1, k + 1) - 1) := by
        simpa [pbwDeg, show k + 1 + (k + 1) + (k + 1) = 3 * (k + 1) by omega] using hu_k
      obtain ⟨u, hu⟩ := mul_mod_pbwSpan hd₁ hd₂ hu_k' hu_s
      refine ⟨u, ?_⟩
      rw [mtBasisElem_of_ne_zero A (k + 1) hs]
      have hm : mtIndexEquiv (k + 1, s) =
          (k + 1 + (sectorTriple s).1, k + 1 + (sectorTriple s).2.1,
            k + 1 + (sectorTriple s).2.2) := rfl
      rw [hm]
      have hdeg : pbwDeg (k + 1, k + 1, k + 1) + pbwDeg (sectorTriple s) =
          (k + 1 + (sectorTriple s).1) + (k + 1 + (sectorTriple s).2.1) +
            (k + 1 + (sectorTriple s).2.2) := by dsimp [pbwDeg]; omega
      rw [← hdeg]
      exact hu

end ChebyshevLeading

end PuncturedTorusSkein

end KnotTheory
