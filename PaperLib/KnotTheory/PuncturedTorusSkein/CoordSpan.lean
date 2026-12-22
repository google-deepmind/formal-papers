module

public import PaperLib.KnotTheory.PuncturedTorusSkein.PBW
public import PaperLib.KnotTheory.PuncturedTorusSkein.Symmetries

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Coordinate Bifiltration of $K_A(\Sigma_{1,1})$

This module constructs the coordinate-bounded PBW submodules `coordSpan A a b` ($C_{a,b}
\subseteq K_A(\Sigma_{1,1})$), characterizes membership via PBW coordinate supports, proves
multiplicativity $C_{a_1, b_1} \cdot C_{a_2, b_2} \subseteq C_{a_1 + a_2, b_1 + b_2}$, establishes
stability under `reflHom`, `revEquiv`, `tauPlus`, and `tauMinus`, and proves that every Chebyshev
curve $\binom{p}{q}_T$ lies in `coordSpan A p.natAbs q.natAbs` and $\eta \in C_{2, 2}$.

## Main declarations

* `KnotTheory.PuncturedTorusSkein.coordSpan`:
  coordinate-bounded submodule $C_{a,b} \subseteq K_A(\Sigma_{1,1})$ spanned by $x^{m_1} y^{m_2}
  z^{m_3}$ with $m_1 + m_3 \le a$ and $m_2 + m_3 \le b$.
* `KnotTheory.PuncturedTorusSkein.mem_coordSpan_iff`,
  `KnotTheory.PuncturedTorusSkein.coordSpan_mul`:
  PBW-coordinate characterization and multiplicativity of $C_{a,b}$.
* `KnotTheory.PuncturedTorusSkein.reflHom_mem_coordSpan`,
  `KnotTheory.PuncturedTorusSkein.revEquiv_mem_coordSpan`,
  `KnotTheory.PuncturedTorusSkein.tauPlus_mem_coordSpan`,
  `KnotTheory.PuncturedTorusSkein.tauPlus_symm_mem_coordSpan`,
  `KnotTheory.PuncturedTorusSkein.tauMinus_mem_coordSpan`,
  `KnotTheory.PuncturedTorusSkein.tauMinus_symm_mem_coordSpan`:
  reflection, reverse, and Dehn-twist degree bounds on $C_{a,b}$.
* `KnotTheory.PuncturedTorusSkein.torusCurve_mem_coordSpan`,
  `KnotTheory.PuncturedTorusSkein.torusCurvePrime_mem_coordSpan`,
  `KnotTheory.PuncturedTorusSkein.eta_mem_coordSpan`:
  Chebyshev curve and peripheral shift containment in $C_{a,b}$.

## References

* Siki Wang, Helen Wong, *Fast Algorithm for Multiplication on the Skein Algebra of One-hole
  Torus*, arXiv:2405.20159 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace KnotTheory

namespace PuncturedTorusSkein

section CoordBifiltration

open Polynomial Matrix
open scoped MatrixGroups

variable {R : Type*} [CommRing R]

private lemma val_zpow_neg_two_cs (A : Rˣ) : (A ^ (-2 : ℤ) : Rˣ).val = (↑A⁻¹ : R) ^ 2 := by
  rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, _root_.zpow_neg, zpow_natCast, ← inv_pow,
    Units.val_pow_eq_pow_val]

private lemma val_zpow_neg_three_cs (A : Rˣ) : (A ^ (-3 : ℤ) : Rˣ).val = (↑A⁻¹ : R) ^ 3 := by
  rw [show (-3 : ℤ) = -(3 : ℕ) from rfl, _root_.zpow_neg, zpow_natCast, ← inv_pow,
    Units.val_pow_eq_pow_val]

private lemma a_inv_mul_sq_cs (A : Rˣ) : (↑A⁻¹ : R) * (A ^ 2 : Rˣ).val = A.val := by
  rw [← Units.val_mul]; exact congr_arg Units.val (by group)

private lemma a_mul_zpow_neg_two_cs (A : Rˣ) : A.val * (A ^ (-2 : ℤ) : Rˣ).val = (↑A⁻¹ : R) := by
  rw [← Units.val_mul]; exact congr_arg Units.val (by group)

private lemma y_mul_x_norm_cs (A : Rˣ) :
    y (R := R) A * x A =
      (A ^ 2 : Rˣ).val • (x A * y A) - ((A ^ 3 : Rˣ).val - (↑A⁻¹ : R)) • z A := by
  have h := qCommutator_x_y (R := R) A
  rw [qCommutator_def, qDiffSq_def] at h
  have h1 := congr_arg (A.val • ·) h
  simp only [smul_sub, smul_smul, Units.mul_inv, one_smul, ← sq, ← Units.val_pow_eq_pow_val,
    mul_sub, a_mul_zpow_neg_two_cs] at h1
  rw [← Units.val_mul, show A * A ^ 2 = A ^ 3 by group, sub_eq_iff_eq_add] at h1
  rw [h1]
  abel

private lemma z_mul_x_norm_cs (A : Rˣ) :
    z (R := R) A * x A =
      (A ^ (-2 : ℤ) : Rˣ).val • (x A * z A) + (A.val - (A ^ (-3 : ℤ) : Rˣ).val) • y A := by
  have h := qCommutator_z_x (R := R) A
  rw [qCommutator_def, qDiffSq_def] at h
  have h1 := congr_arg ((↑A⁻¹ : R) • ·) h
  simp only [smul_sub, smul_smul, Units.inv_mul, one_smul, val_zpow_neg_two_cs, ← sq, mul_sub,
    a_inv_mul_sq_cs] at h1
  have hpow3 : (↑A⁻¹ : R) * (↑A⁻¹ : R) ^ 2 = (A ^ (-3 : ℤ) : Rˣ).val := by
    rw [val_zpow_neg_three_cs]; ring
  rw [hpow3, sub_eq_iff_eq_add] at h1
  rw [h1, val_zpow_neg_two_cs]
  abel

private lemma z_mul_y_norm_cs (A : Rˣ) :
    z (R := R) A * y A =
      (A ^ 2 : Rˣ).val • (y A * z A) - ((A ^ 3 : Rˣ).val - (↑A⁻¹ : R)) • x A := by
  have h := qCommutator_y_z (R := R) A
  rw [qCommutator_def, qDiffSq_def] at h
  have h1 := congr_arg (A.val • ·) h
  simp only [smul_sub, smul_smul, Units.mul_inv, one_smul, ← sq, ← Units.val_pow_eq_pow_val,
    mul_sub, a_mul_zpow_neg_two_cs] at h1
  rw [← Units.val_mul, show A * A ^ 2 = A ^ 3 by group, sub_eq_iff_eq_add] at h1
  rw [h1]
  abel

/-- The coordinate-bounded PBW submodule $C_{a,b} \subseteq K_A(\Sigma_{1,1})$ spanned by ordered
monomials $x^{m_1} y^{m_2} z^{m_3}$ with $m_1 + m_3 \le a$ and $m_2 + m_3 \le b$. -/
def coordSpan (A : Rˣ) (a b : ℕ) : Submodule R (PuncturedTorusSkein R A) :=
  Submodule.span R
    { u | ∃ m₁ m₂ m₃ : ℕ, m₁ + m₃ ≤ a ∧ m₂ + m₃ ≤ b ∧ u = pbwMonomial A (m₁, m₂, m₃) }

/-- Definitional formula for `coordSpan`. -/
theorem coordSpan_def (A : Rˣ) (a b : ℕ) :
    coordSpan (R := R) A a b =
      Submodule.span R
        { u | ∃ m₁ m₂ m₃ : ℕ, m₁ + m₃ ≤ a ∧ m₂ + m₃ ≤ b ∧ u = pbwMonomial A (m₁, m₂, m₃) } := by
  rw [coordSpan]

theorem pbwMonomial_mem_coordSpan {A : Rˣ} {m₁ m₂ m₃ a b : ℕ}
    (ha : m₁ + m₃ ≤ a) (hb : m₂ + m₃ ≤ b) :
    pbwMonomial (R := R) A (m₁, m₂, m₃) ∈ coordSpan A a b :=
  Submodule.subset_span ⟨m₁, m₂, m₃, ha, hb, rfl⟩

theorem coordSpan_mono (A : Rˣ) {a₁ b₁ a₂ b₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    coordSpan (R := R) A a₁ b₁ ≤ coordSpan A a₂ b₂ := by
  rw [coordSpan_def, coordSpan_def]
  exact Submodule.span_mono fun _ ⟨m₁, m₂, m₃, h1, h2, hu⟩ ↦
    ⟨m₁, m₂, m₃, h1.trans ha, h2.trans hb, hu⟩

theorem one_mem_coordSpan (A : Rˣ) (a b : ℕ) :
    (1 : PuncturedTorusSkein R A) ∈ coordSpan A a b := by
  simpa [pbwMonomial_zero] using
    pbwMonomial_mem_coordSpan (R := R) (A := A) (m₁ := 0) (m₂ := 0) (m₃ := 0)
      (Nat.zero_le a) (Nat.zero_le b)

theorem coordSpan_le_pbwSpan (A : Rˣ) (a b : ℕ) :
    coordSpan (R := R) A a b ≤ pbwSpan A (a + b) := by
  rw [coordSpan_def, Submodule.span_le]
  rintro _ ⟨m₁, m₂, m₃, ha, hb, rfl⟩
  exact pbwMonomial_mem_pbwSpan (by omega)

/-- Membership in `coordSpan A a b` characterized via PBW coordinates. -/
theorem mem_coordSpan_iff (A : Rˣ) (a b : ℕ) (u : PuncturedTorusSkein R A) :
    u ∈ coordSpan A a b ↔
      ∀ m ∈ ((pbwBasis R A).repr u).support, m.1 + m.2.2 ≤ a ∧ m.2.1 + m.2.2 ≤ b := by
  constructor
  · intro hu
    have hle : coordSpan (R := R) A a b ≤
        { carrier := { v | ∀ m ∈ ((pbwBasis R A).repr v).support,
            m.1 + m.2.2 ≤ a ∧ m.2.1 + m.2.2 ≤ b }
          zero_mem' := by simp
          add_mem' := fun {u₁ u₂} h₁ h₂ m hm ↦ by
            rw [map_add] at hm
            rcases Finset.mem_union.mp (Finsupp.support_add hm) with hm₁ | hm₂
            exacts [h₁ m hm₁, h₂ m hm₂]
          smul_mem' := fun c {u₁} h₁ m hm ↦ by
            rw [map_smul] at hm
            exact h₁ m (Finsupp.support_smul hm) } := by
      rw [coordSpan_def, Submodule.span_le]
      rintro _ ⟨m₁, m₂, m₃, ha, hb, rfl⟩ m hm
      change m ∈ ((pbwBasis R A).repr (pbwMonomial A (m₁, m₂, m₃))).support at hm
      rw [pbwBasis_repr_apply, pbwToFinsuppEquiv_pbwMonomial] at hm
      rcases Finset.mem_singleton.mp (Finsupp.support_single_subset hm) with rfl
      exact ⟨ha, hb⟩
    exact hle hu
  · intro hu
    rw [← (pbwBasis R A).linearCombination_repr u, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun m hm ↦ ?_
    rw [pbwBasis_apply]
    exact Submodule.smul_mem _ _ (pbwMonomial_mem_coordSpan (hu m hm).1 (hu m hm).2)

private def truncSpan (A : Rˣ) (n a b : ℕ) : Submodule R (PuncturedTorusSkein R A) :=
  Submodule.span R
    { u | ∃ m₁ m₂ m₃ : ℕ,
        m₁ + m₂ + m₃ ≤ n ∧ m₁ + m₃ ≤ a ∧ m₂ + m₃ ≤ b ∧ u = pbwMonomial A (m₁, m₂, m₃) }

private lemma truncSpan_mono (A : Rˣ) {n₁ n₂ a₁ a₂ b₁ b₂ : ℕ}
    (hn : n₁ ≤ n₂) (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    truncSpan (R := R) A n₁ a₁ b₁ ≤ truncSpan A n₂ a₂ b₂ :=
  Submodule.span_mono fun _ ⟨m₁, m₂, m₃, h0, h1, h2, hu⟩ ↦
    ⟨m₁, m₂, m₃, h0.trans hn, h1.trans ha, h2.trans hb, hu⟩

private lemma truncSpan_le_coordSpan (A : Rˣ) (n a b : ℕ) :
    truncSpan (R := R) A n a b ≤ coordSpan A a b := by
  rw [truncSpan, Submodule.span_le]
  rintro _ ⟨m₁, m₂, m₃, _, ha, hb, rfl⟩
  exact pbwMonomial_mem_coordSpan ha hb

private lemma mul_left_gen_mem_truncSpan (A : Rˣ) (n : ℕ) :
    (∀ a b, ∀ u ∈ truncSpan (R := R) A n a b, x A * u ∈ truncSpan A (n + 1) (a + 1) b) ∧
    (∀ a b, ∀ u ∈ truncSpan (R := R) A n a b, y A * u ∈ truncSpan A (n + 1) a (b + 1)) ∧
    (∀ a b, ∀ u ∈ truncSpan (R := R) A n a b, z A * u ∈ truncSpan A (n + 1) (a + 1) (b + 1)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hx : ∀ a b, ∀ u ∈ truncSpan (R := R) A n a b,
        x A * u ∈ truncSpan A (n + 1) (a + 1) b := by
      intro a b u hu
      have hle : truncSpan (R := R) A n a b ≤
          Submodule.comap (LinearMap.mulLeft R (x A)) (truncSpan A (n + 1) (a + 1) b) := by
        rw [truncSpan, Submodule.span_le]
        rintro _ ⟨m₁, m₂, m₃, hn, ha, hb, rfl⟩
        change x A * pbwMonomial A (m₁, m₂, m₃) ∈ truncSpan A (n + 1) (a + 1) b
        rw [pbwMonomial_def, ← mul_assoc, ← mul_assoc, ← pow_succ']
        exact Submodule.subset_span ⟨m₁ + 1, m₂, m₃, by omega, by omega, hb,
          by simp [pbwMonomial_def, mul_assoc]⟩
      exact hle hu
    have hy_mon : ∀ m₁ m₂ m₃ a b, m₁ + m₂ + m₃ ≤ n → m₁ + m₃ ≤ a → m₂ + m₃ ≤ b →
        y A * pbwMonomial (R := R) A (m₁, m₂, m₃) ∈ truncSpan A (n + 1) a (b + 1) := by
      intro m₁
      induction m₁ with
      | zero =>
        intro m₂ m₃ a b hn ha hb
        rw [pbwMonomial_def, pow_zero, one_mul, ← mul_assoc, ← pow_succ']
        exact Submodule.subset_span ⟨0, m₂ + 1, m₃, by omega, ha, by omega,
          by simp [pbwMonomial_def]⟩
      | succ m₁ _ =>
        intro m₂ m₃ a b hn ha hb
        have hprev := ih (m₁ + m₂ + m₃) (by omega)
        have hm : pbwMonomial (R := R) A (m₁, m₂, m₃) ∈
            truncSpan A (m₁ + m₂ + m₃) (m₁ + m₃) (m₂ + m₃) :=
          Submodule.subset_span ⟨m₁, m₂, m₃, le_rfl, le_rfl, le_rfl, rfl⟩
        have hy_prev := hprev.2.1 (m₁ + m₃) (m₂ + m₃) _ hm
        have hz_prev := hprev.2.2 (m₁ + m₃) (m₂ + m₃) _ hm
        have hx_hy : x A * (y A * pbwMonomial A (m₁, m₂, m₃)) ∈
            truncSpan A (n + 1) ((m₁ + m₃) + 1) (m₂ + m₃ + 1) :=
          hx (m₁ + m₃) (m₂ + m₃ + 1) _ (truncSpan_mono A (by omega) le_rfl le_rfl hy_prev)
        have heq_hy : y (R := R) A * pbwMonomial A (m₁ + 1, m₂, m₃) =
            (A ^ 2 : Rˣ).val • (x A * (y A * pbwMonomial A (m₁, m₂, m₃))) -
              ((A ^ 3 : Rˣ).val - (↑A⁻¹ : R)) • (z A * pbwMonomial A (m₁, m₂, m₃)) := by
          rw [pbwMonomial_def]
          dsimp only
          rw [pow_succ', mul_assoc (x A), mul_assoc (x A), ← mul_assoc (y A),
            y_mul_x_norm_cs, sub_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc (x A)]
          simp [pbwMonomial_def, mul_assoc]
        rw [heq_hy]
        exact Submodule.sub_mem _
          (Submodule.smul_mem _ _ (truncSpan_mono A le_rfl (by omega) (by omega) hx_hy))
          (Submodule.smul_mem _ _ (truncSpan_mono A (by omega) (by omega) (by omega) hz_prev))
    have hy : ∀ a b, ∀ u ∈ truncSpan (R := R) A n a b,
        y A * u ∈ truncSpan A (n + 1) a (b + 1) := by
      intro a b u hu
      have hle : truncSpan (R := R) A n a b ≤
          Submodule.comap (LinearMap.mulLeft R (y A)) (truncSpan A (n + 1) a (b + 1)) := by
        rw [truncSpan, Submodule.span_le]
        rintro _ ⟨m₁, m₂, m₃, hn, ha, hb, rfl⟩
        exact hy_mon m₁ m₂ m₃ a b hn ha hb
      exact hle hu
    have hz_zero : ∀ m₂ m₃ a b, m₂ + m₃ ≤ n → m₃ ≤ a → m₂ + m₃ ≤ b →
        z A * pbwMonomial (R := R) A (0, m₂, m₃) ∈ truncSpan A (n + 1) (a + 1) (b + 1) := by
      intro m₂
      induction m₂ with
      | zero =>
        intro m₃ a b hn ha hb
        rw [pbwMonomial_def, pow_zero, one_mul, pow_zero, one_mul, ← pow_succ']
        exact Submodule.subset_span ⟨0, 0, m₃ + 1, by omega, by omega, by omega,
          by simp [pbwMonomial_def]⟩
      | succ m₂ _ =>
        intro m₃ a b hn ha hb
        have hprev := ih (m₂ + m₃) (by omega)
        have hm : pbwMonomial (R := R) A (0, m₂, m₃) ∈ truncSpan A (m₂ + m₃) m₃ (m₂ + m₃) :=
          Submodule.subset_span ⟨0, m₂, m₃, by omega, by omega, le_rfl, rfl⟩
        have hz_prev := hprev.2.2 m₃ (m₂ + m₃) _ hm
        have hy_hz := hy (m₃ + 1) (m₂ + m₃ + 1) _
          (truncSpan_mono A (by omega) le_rfl le_rfl hz_prev)
        have hx_m : pbwMonomial (R := R) A (1, m₂, m₃) ∈ truncSpan A (n + 1) (a + 1) (b + 1) :=
          Submodule.subset_span ⟨1, m₂, m₃, by omega, by omega, by omega, rfl⟩
        rw [pbwMonomial_def, pow_zero, one_mul, pow_succ', mul_assoc (y A), ← mul_assoc (z A),
          z_mul_y_norm_cs, sub_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc (y A)]
        have h1 : y A * (z A * (y A ^ m₂ * z A ^ m₃)) =
            y A * (z A * pbwMonomial A (0, m₂, m₃)) := by simp [pbwMonomial_def]
        have h2 : x A * (y A ^ m₂ * z A ^ m₃) = pbwMonomial A (1, m₂, m₃) := by
          simp [pbwMonomial_def, mul_assoc]
        rw [h1, h2]
        exact Submodule.sub_mem _
          (Submodule.smul_mem _ _ (truncSpan_mono A le_rfl (by omega) (by omega) hy_hz))
          (Submodule.smul_mem _ _ hx_m)
    have hz_mon : ∀ m₁ m₂ m₃ a b, m₁ + m₂ + m₃ ≤ n → m₁ + m₃ ≤ a → m₂ + m₃ ≤ b →
        z A * pbwMonomial (R := R) A (m₁, m₂, m₃) ∈ truncSpan A (n + 1) (a + 1) (b + 1) := by
      intro m₁
      induction m₁ with
      | zero =>
        intro m₂ m₃ a b hn ha hb
        exact hz_zero m₂ m₃ a b (by omega) (by omega) hb
      | succ m₁ _ =>
        intro m₂ m₃ a b hn ha hb
        have hprev := ih (m₁ + m₂ + m₃) (by omega)
        have hm : pbwMonomial (R := R) A (m₁, m₂, m₃) ∈
            truncSpan A (m₁ + m₂ + m₃) (m₁ + m₃) (m₂ + m₃) :=
          Submodule.subset_span ⟨m₁, m₂, m₃, le_rfl, le_rfl, le_rfl, rfl⟩
        have hz_prev := hprev.2.2 (m₁ + m₃) (m₂ + m₃) _ hm
        have hy_prev := hprev.2.1 (m₁ + m₃) (m₂ + m₃) _ hm
        have hx_hz := hx (m₁ + m₃ + 1) (m₂ + m₃ + 1) _
          (truncSpan_mono A (by omega) le_rfl le_rfl hz_prev)
        have heq_hz : z (R := R) A * pbwMonomial A (m₁ + 1, m₂, m₃) =
            (A ^ (-2 : ℤ) : Rˣ).val • (x A * (z A * pbwMonomial A (m₁, m₂, m₃))) +
              (A.val - (A ^ (-3 : ℤ) : Rˣ).val) • (y A * pbwMonomial A (m₁, m₂, m₃)) := by
          rw [pbwMonomial_def]
          dsimp only
          rw [pow_succ', mul_assoc (x A), mul_assoc (x A), ← mul_assoc (z A),
            z_mul_x_norm_cs, add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc (x A)]
          simp [pbwMonomial_def, mul_assoc]
        rw [heq_hz]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (truncSpan_mono A le_rfl (by omega) (by omega) hx_hz))
          (Submodule.smul_mem _ _ (truncSpan_mono A (by omega) (by omega) (by omega) hy_prev))
    have hz : ∀ a b, ∀ u ∈ truncSpan (R := R) A n a b,
        z A * u ∈ truncSpan A (n + 1) (a + 1) (b + 1) := by
      intro a b u hu
      have hle : truncSpan (R := R) A n a b ≤
          Submodule.comap (LinearMap.mulLeft R (z A)) (truncSpan A (n + 1) (a + 1) (b + 1)) := by
        rw [truncSpan, Submodule.span_le]
        rintro _ ⟨m₁, m₂, m₃, hn, ha, hb, rfl⟩
        exact hz_mon m₁ m₂ m₃ a b hn ha hb
      exact hle hu
    exact ⟨hx, hy, hz⟩

private lemma mul_left_gen_mem_coordSpan (A : Rˣ) (a b : ℕ) :
    (∀ u ∈ coordSpan (R := R) A a b, x A * u ∈ coordSpan A (a + 1) b) ∧
    (∀ u ∈ coordSpan (R := R) A a b, y A * u ∈ coordSpan A a (b + 1)) ∧
    (∀ u ∈ coordSpan (R := R) A a b, z A * u ∈ coordSpan A (a + 1) (b + 1)) := by
  have hsub : coordSpan (R := R) A a b ≤ truncSpan A (a + b) a b := by
    rw [coordSpan_def, Submodule.span_le]
    rintro _ ⟨m₁, m₂, m₃, ha, hb, rfl⟩
    exact Submodule.subset_span ⟨m₁, m₂, m₃, by omega, ha, hb, rfl⟩
  have htr := mul_left_gen_mem_truncSpan (R := R) A (a + b)
  refine ⟨fun u hu ↦ truncSpan_le_coordSpan A _ _ _ (htr.1 a b u (hsub hu)),
    fun u hu ↦ truncSpan_le_coordSpan A _ _ _ (htr.2.1 a b u (hsub hu)),
    fun u hu ↦ truncSpan_le_coordSpan A _ _ _ (htr.2.2 a b u (hsub hu))⟩

/-- Multiplicativity of the coordinate bifiltration:
$C_{a_1, b_1} \cdot C_{a_2, b_2} \subseteq C_{a_1 + a_2, b_1 + b_2}$. -/
theorem coordSpan_mul (A : Rˣ) {a₁ b₁ a₂ b₂ : ℕ} {u v : PuncturedTorusSkein R A}
    (hu : u ∈ coordSpan A a₁ b₁) (hv : v ∈ coordSpan A a₂ b₂) :
    u * v ∈ coordSpan A (a₁ + a₂) (b₁ + b₂) := by
  have hmon : ∀ d : ℕ, ∀ m₁ m₂ m₃ a₁ b₁, m₁ + m₂ + m₃ = d → m₁ + m₃ ≤ a₁ → m₂ + m₃ ≤ b₁ →
      pbwMonomial (R := R) A (m₁, m₂, m₃) * v ∈ coordSpan A (a₁ + a₂) (b₁ + b₂) := by
    intro d
    induction d with
    | zero =>
      intro m₁ m₂ m₃ a₁ b₁ hd _ _
      have hm1 : m₁ = 0 := by omega
      have hm2 : m₂ = 0 := by omega
      have hm3 : m₃ = 0 := by omega
      subst hm1; subst hm2; subst hm3
      rw [pbwMonomial_zero, one_mul]
      exact coordSpan_mono A (by omega) (by omega) hv
    | succ d ih =>
      intro m₁ m₂ m₃ a₁ b₁ hd ha hb
      rcases m₁ with _ | m₁
      · rcases m₂ with _ | m₂
        · rcases m₃ with _ | m₃
          · omega
          · have ha' : 0 + m₃ ≤ a₁ - 1 := by omega
            have hb' : 0 + m₃ ≤ b₁ - 1 := by omega
            have hinner := ih 0 0 m₃ (a₁ - 1) (b₁ - 1) (by omega) ha' hb'
            have hz := (mul_left_gen_mem_coordSpan A (a₁ - 1 + a₂) (b₁ - 1 + b₂)).2.2 _ hinner
            have heq : pbwMonomial (R := R) A (0, 0, m₃ + 1) * v =
                z A * (pbwMonomial A (0, 0, m₃) * v) := by
              simp [pbwMonomial_def, pow_succ', mul_assoc]
            rw [heq]
            exact coordSpan_mono A (by omega) (by omega) hz
        · have hb' : m₂ + m₃ ≤ b₁ - 1 := by omega
          have hinner := ih 0 m₂ m₃ a₁ (b₁ - 1) (by omega) ha hb'
          have hy := (mul_left_gen_mem_coordSpan A (a₁ + a₂) (b₁ - 1 + b₂)).2.1 _ hinner
          have heq : pbwMonomial (R := R) A (0, m₂ + 1, m₃) * v =
              y A * (pbwMonomial A (0, m₂, m₃) * v) := by
            simp [pbwMonomial_def, pow_succ', mul_assoc]
          rw [heq]
          exact coordSpan_mono A le_rfl (by omega) hy
      · have ha' : m₁ + m₃ ≤ a₁ - 1 := by omega
        have hinner := ih m₁ m₂ m₃ (a₁ - 1) b₁ (by omega) ha' hb
        have hx := (mul_left_gen_mem_coordSpan A (a₁ - 1 + a₂) (b₁ + b₂)).1 _ hinner
        have heq : pbwMonomial (R := R) A (m₁ + 1, m₂, m₃) * v =
            x A * (pbwMonomial A (m₁, m₂, m₃) * v) := by
          simp [pbwMonomial_def, pow_succ', mul_assoc]
        rw [heq]
        exact coordSpan_mono A (by omega) le_rfl hx
  have hle : coordSpan (R := R) A a₁ b₁ ≤
      Submodule.comap (LinearMap.mulRight R v) (coordSpan A (a₁ + a₂) (b₁ + b₂)) := by
    rw [coordSpan_def, Submodule.span_le]
    rintro _ ⟨m₁, m₂, m₃, ha, hb, rfl⟩
    exact hmon (m₁ + m₂ + m₃) m₁ m₂ m₃ a₁ b₁ rfl ha hb
  exact hle hu

theorem coordSpan_pow (A : Rˣ) {a b : ℕ} {u : PuncturedTorusSkein R A}
    (hu : u ∈ coordSpan A a b) (k : ℕ) :
    u ^ k ∈ coordSpan A (k * a) (k * b) := by
  induction k with
  | zero => simp [one_mem_coordSpan]
  | succ k ih =>
    rw [pow_succ', Nat.succ_mul, Nat.succ_mul, add_comm (k * a) a, add_comm (k * b) b]
    exact coordSpan_mul A hu ih

theorem x_mem_coordSpan (A : Rˣ) : x (R := R) A ∈ coordSpan A 1 0 := by
  simpa [pbwMonomial_def] using
    pbwMonomial_mem_coordSpan (R := R) (A := A) (m₁ := 1) (m₂ := 0) (m₃ := 0) le_rfl le_rfl

theorem y_mem_coordSpan (A : Rˣ) : y (R := R) A ∈ coordSpan A 0 1 := by
  simpa [pbwMonomial_def] using
    pbwMonomial_mem_coordSpan (R := R) (A := A) (m₁ := 0) (m₂ := 1) (m₃ := 0) le_rfl le_rfl

theorem z_mem_coordSpan (A : Rˣ) : z (R := R) A ∈ coordSpan A 1 1 := by
  simpa [pbwMonomial_def] using
    pbwMonomial_mem_coordSpan (R := R) (A := A) (m₁ := 0) (m₂ := 0) (m₃ := 1) le_rfl le_rfl

theorem zAlt_mem_coordSpan (A : Rˣ) : zAlt (R := R) A ∈ coordSpan A 1 1 := by
  rw [zAlt_eq]
  exact Submodule.sub_mem _
    (Submodule.smul_mem _ _ (coordSpan_mul A (x_mem_coordSpan A) (y_mem_coordSpan A)))
    (Submodule.smul_mem _ _ (z_mem_coordSpan A))

theorem yAlt_mem_coordSpan (A : Rˣ) : yAlt (R := R) A ∈ coordSpan A 2 1 := by
  rw [yAlt_eq]
  exact Submodule.sub_mem _
    (Submodule.smul_mem _ _ (coordSpan_mul A (z_mem_coordSpan A) (x_mem_coordSpan A)))
    (Submodule.smul_mem _ _ (coordSpan_mono A (by omega) le_rfl (y_mem_coordSpan A)))

theorem xAlt_mem_coordSpan (A : Rˣ) : xAlt (R := R) A ∈ coordSpan A 1 2 := by
  rw [xAlt_eq]
  exact Submodule.sub_mem _
    (Submodule.smul_mem _ _ (coordSpan_mul A (y_mem_coordSpan A) (z_mem_coordSpan A)))
    (Submodule.smul_mem _ _ (coordSpan_mono A le_rfl (by omega) (x_mem_coordSpan A)))

/-- The peripheral shift $\eta$ lies in $C_{2, 2}$. -/
theorem eta_mem_coordSpan (A : Rˣ) : eta (R := R) A ∈ coordSpan A 2 2 := by
  rw [eta_eq_sub_w, w_def, casimirExpr_def]
  refine Submodule.sub_mem _
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (one_mem_coordSpan A 2 2)))
    (Submodule.sub_mem _
      (Submodule.add_mem _
        (Submodule.add_mem _
          (Submodule.smul_mem _ _ (coordSpan_mono A le_rfl (by omega)
            (coordSpan_pow A (x_mem_coordSpan A) 2)))
          (Submodule.smul_mem _ _ (coordSpan_mono A (by omega) le_rfl
            (coordSpan_pow A (y_mem_coordSpan A) 2))))
        (Submodule.smul_mem _ _ (coordSpan_pow A (z_mem_coordSpan A) 2)))
      (Submodule.smul_mem _ _
        (coordSpan_mul A (coordSpan_mul A (x_mem_coordSpan A) (y_mem_coordSpan A))
          (z_mem_coordSpan A))))

private lemma ringHom_mem_coordSpan_of_gen {A : Rˣ} {σ : R →+* R}
    (f : PuncturedTorusSkein R A →+* PuncturedTorusSkein R A)
    (hf : ∀ r u, f (r • u) = σ r • f u)
    {ax bx ay by_ az bz : ℕ}
    (hx : f (x A) ∈ coordSpan A ax bx)
    (hy : f (y A) ∈ coordSpan A ay by_)
    (hz : f (z A) ∈ coordSpan A az bz)
    {a b a' b' : ℕ}
    (hbound : ∀ m₁ m₂ m₃, m₁ + m₃ ≤ a → m₂ + m₃ ≤ b →
      m₁ * ax + m₂ * ay + m₃ * az ≤ a' ∧ m₁ * bx + m₂ * by_ + m₃ * bz ≤ b')
    {u : PuncturedTorusSkein R A} (hu : u ∈ coordSpan A a b) :
    f u ∈ coordSpan A a' b' := by
  have hsub : coordSpan (R := R) A a b ≤
      { carrier := { v | f v ∈ coordSpan A a' b' }
        zero_mem' := by simp
        add_mem' := fun {v₁ v₂} hv₁ hv₂ ↦ by
          change f (v₁ + v₂) ∈ coordSpan A a' b'
          rw [map_add]; exact Submodule.add_mem _ hv₁ hv₂
        smul_mem' := fun r {v} hv ↦ by
          change f (r • v) ∈ coordSpan A a' b'
          rw [hf]; exact Submodule.smul_mem _ (σ r) hv } := by
    rw [coordSpan_def, Submodule.span_le]
    rintro _ ⟨m₁, m₂, m₃, ha, hb, rfl⟩
    change f (pbwMonomial A (m₁, m₂, m₃)) ∈ coordSpan A a' b'
    rw [pbwMonomial_def, map_mul, map_mul, map_pow, map_pow, map_pow]
    have hm := coordSpan_mul A
      (coordSpan_mul A (coordSpan_pow A hx m₁) (coordSpan_pow A hy m₂))
      (coordSpan_pow A hz m₃)
    obtain ⟨hb1, hb2⟩ := hbound m₁ m₂ m₃ ha hb
    exact coordSpan_mono A hb1 hb2 hm
  exact hsub hu

/-- `reflHom` preserves `coordSpan A a b`. -/
theorem reflHom_mem_coordSpan {σ : R →+* R} {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R))
    {a b : ℕ} {u : PuncturedTorusSkein R A} (hu : u ∈ coordSpan A a b) :
    reflHom σ hσA u ∈ coordSpan A a b :=
  ringHom_mem_coordSpan_of_gen (reflHom σ hσA) (reflHom_smul hσA)
    (by rw [reflHom_x]; exact x_mem_coordSpan A)
    (by rw [reflHom_y]; exact y_mem_coordSpan A)
    (by rw [reflHom_z]; exact zAlt_mem_coordSpan A)
    (fun m₁ m₂ m₃ ha hb ↦ ⟨by omega, by omega⟩) hu

/-- `revEquiv` maps `coordSpan A a b` into `coordSpan A b a`. -/
theorem revEquiv_mem_coordSpan (A : Rˣ) {a b : ℕ} {u : PuncturedTorusSkein R A}
    (hu : u ∈ coordSpan A a b) :
    revEquiv A u ∈ coordSpan A b a := by
  have hle : coordSpan (R := R) A a b ≤
      Submodule.comap (revEquiv A).toLinearMap (coordSpan A b a) := by
    rw [coordSpan_def, Submodule.span_le]
    rintro _ ⟨m₁, m₂, m₃, ha, hb, rfl⟩
    change revEquiv A (pbwMonomial A (m₁, m₂, m₃)) ∈ coordSpan A b a
    have hpow_x : ∀ k, revEquiv (R := R) A (x A ^ k) = y A ^ k := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', revEquiv_mul, ih, revEquiv_x, pow_succ]
    have hpow_y : ∀ k, revEquiv (R := R) A (y A ^ k) = x A ^ k := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', revEquiv_mul, ih, revEquiv_y, pow_succ]
    have hpow_z : ∀ k, revEquiv (R := R) A (z A ^ k) = z A ^ k := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', revEquiv_mul, ih, revEquiv_z, ← pow_succ, pow_succ']
    rw [pbwMonomial_def, revEquiv_mul, revEquiv_mul, hpow_x, hpow_y, hpow_z]
    have hm := coordSpan_mul A (coordSpan_pow A (z_mem_coordSpan A) m₃)
      (coordSpan_mul A (coordSpan_pow A (x_mem_coordSpan A) m₂)
        (coordSpan_pow A (y_mem_coordSpan A) m₁))
    exact coordSpan_mono A (by omega) (by omega) hm
  exact hle hu

/-- `tauPlus` maps `coordSpan A a b` into `coordSpan A (a + b) b`. -/
theorem tauPlus_mem_coordSpan (A : Rˣ) {a b : ℕ} {u : PuncturedTorusSkein R A}
    (hu : u ∈ coordSpan A a b) :
    tauPlus A u ∈ coordSpan A (a + b) b :=
  ringHom_mem_coordSpan_of_gen (σ := RingHom.id R) (tauPlus A).toRingHom
    (fun r v ↦ by
      change tauPlus A (r • v) = r • tauPlus A v
      exact map_smul (tauPlus A) r v)
    (by change tauPlus A (x A) ∈ _; rw [tauPlus_x]; exact x_mem_coordSpan A)
    (by change tauPlus A (y A) ∈ _; rw [tauPlus_y]; exact z_mem_coordSpan A)
    (by change tauPlus A (z A) ∈ _; rw [tauPlus_z]; exact yAlt_mem_coordSpan A)
    (fun m₁ m₂ m₃ ha hb ↦ ⟨by omega, by omega⟩) hu

/-- `tauPlus.symm` maps `coordSpan A a b` into `coordSpan A (a + b) b`. -/
theorem tauPlus_symm_mem_coordSpan (A : Rˣ) {a b : ℕ} {u : PuncturedTorusSkein R A}
    (hu : u ∈ coordSpan A a b) :
    (tauPlus A).symm u ∈ coordSpan A (a + b) b := by
  have hx : (tauPlus (R := R) A).symm (x A) = x A :=
    (AlgEquiv.symm_apply_eq _).mpr (tauPlus_x A).symm
  have hy : (tauPlus (R := R) A).symm (y A) = zAlt A := by
    rw [AlgEquiv.symm_apply_eq, tauPlus_def, sl2Act_T, AlgEquiv.mul_apply, sTwist_zAlt, uTwist_z]
  have hz : (tauPlus (R := R) A).symm (z A) = y A :=
    (AlgEquiv.symm_apply_eq _).mpr (tauPlus_y A).symm
  have hz' : (tauPlus (R := R) A).symm (z A) ∈ coordSpan A 2 1 := by
    rw [hz]; exact coordSpan_mono A (by omega) le_rfl (y_mem_coordSpan A)
  exact ringHom_mem_coordSpan_of_gen (σ := RingHom.id R) (tauPlus A).symm.toRingHom
    (fun r v ↦ by
      change (tauPlus A).symm (r • v) = r • (tauPlus A).symm v
      exact map_smul (tauPlus A).symm r v)
    (by change (tauPlus A).symm (x A) ∈ _; rw [hx]; exact x_mem_coordSpan A)
    (by change (tauPlus A).symm (y A) ∈ _; rw [hy]; exact zAlt_mem_coordSpan A)
    (by change (tauPlus A).symm (z A) ∈ _; exact hz')
    (fun m₁ m₂ m₃ ha hb ↦ ⟨by omega, by omega⟩) hu

/-- `tauMinus` maps `coordSpan A a b` into `coordSpan A a (a + b)`. -/
theorem tauMinus_mem_coordSpan (A : Rˣ) {a b : ℕ} {u : PuncturedTorusSkein R A}
    (hu : u ∈ coordSpan A a b) :
    tauMinus A u ∈ coordSpan A a (a + b) :=
  ringHom_mem_coordSpan_of_gen (σ := RingHom.id R) (tauMinus A).toRingHom
    (fun r v ↦ by
      change tauMinus A (r • v) = r • tauMinus A v
      exact map_smul (tauMinus A) r v)
    (by change tauMinus A (x A) ∈ _; rw [tauMinus_x]; exact z_mem_coordSpan A)
    (by change tauMinus A (y A) ∈ _; rw [tauMinus_y]; exact y_mem_coordSpan A)
    (by change tauMinus A (z A) ∈ _; rw [tauMinus_z]; exact xAlt_mem_coordSpan A)
    (fun m₁ m₂ m₃ ha hb ↦ ⟨by omega, by omega⟩) hu

/-- `tauMinus.symm` maps `coordSpan A a b` into `coordSpan A a (a + b)`. -/
theorem tauMinus_symm_mem_coordSpan (A : Rˣ) {a b : ℕ} {u : PuncturedTorusSkein R A}
    (hu : u ∈ coordSpan A a b) :
    (tauMinus A).symm u ∈ coordSpan A a (a + b) := by
  have hx : (tauMinus (R := R) A).symm (x A) = zAlt A :=
    (AlgEquiv.symm_apply_eq _).mpr (tauMinus_zAlt A).symm
  have hy : (tauMinus (R := R) A).symm (y A) = y A :=
    (AlgEquiv.symm_apply_eq _).mpr (tauMinus_y A).symm
  have hz : (tauMinus (R := R) A).symm (z A) = x A :=
    (AlgEquiv.symm_apply_eq _).mpr (tauMinus_x A).symm
  have hz' : (tauMinus (R := R) A).symm (z A) ∈ coordSpan A 1 2 := by
    rw [hz]; exact coordSpan_mono A le_rfl (by omega) (x_mem_coordSpan A)
  exact ringHom_mem_coordSpan_of_gen (σ := RingHom.id R) (tauMinus A).symm.toRingHom
    (fun r v ↦ by
      change (tauMinus A).symm (r • v) = r • (tauMinus A).symm v
      exact map_smul (tauMinus A).symm r v)
    (by change (tauMinus A).symm (x A) ∈ _; rw [hx]; exact zAlt_mem_coordSpan A)
    (by change (tauMinus A).symm (y A) ∈ _; rw [hy]; exact y_mem_coordSpan A)
    (by change (tauMinus A).symm (z A) ∈ _; exact hz')
    (fun m₁ m₂ m₃ ha hb ↦ ⟨by omega, by omega⟩) hu

private lemma torusCurve_mem_coordSpan_coprime (A : Rˣ) :
    ∀ s : ℕ, ∀ p q : ℤ, p.natAbs + q.natAbs = s → Int.gcd p q = 1 →
      torusCurve (R := R) A p q ∈ coordSpan A p.natAbs q.natAbs := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro p q hs hcop
    by_cases hp0 : p = 0
    · subst hp0
      have hq1 : q.natAbs = 1 := by simpa using hcop
      rcases Int.natAbs_eq q with hq | hq
      · have hq' : q = 1 := by omega
        subst hq'; simpa using y_mem_coordSpan A
      · have hq' : q = -1 := by omega
        subst hq'
        rw [show torusCurve (R := R) A 0 (-1) = torusCurve A (-0) (-1) by simp, torusCurve_neg]
        simpa using y_mem_coordSpan A
    · by_cases hq0 : q = 0
      · subst hq0
        have hp1 : p.natAbs = 1 := by simpa using hcop
        rcases Int.natAbs_eq p with hp | hp
        · have hp' : p = 1 := by omega
          subst hp'; simpa using x_mem_coordSpan A
        · have hp' : p = -1 := by omega
          subst hp'
          rw [show torusCurve (R := R) A (-1) 0 = torusCurve A (-1) (-0) by simp, torusCurve_neg]
          simpa using x_mem_coordSpan A
      · by_cases hle : q.natAbs ≤ p.natAbs
        · rcases lt_or_gt_of_ne hp0 with hp_neg | hp_pos <;>
            rcases lt_or_gt_of_ne hq0 with hq_neg | hq_pos
          · have hlt : (p - q).natAbs < p.natAbs := by omega
            have hadd : (p - q).natAbs + q.natAbs = p.natAbs := by omega
            have hcop' : Int.gcd (p - q) q = 1 := by
              rw [Int.gcd_sub_self_left]; exact hcop
            have hprev := ih ((p - q).natAbs + q.natAbs) (by omega) (p - q) q rfl hcop'
            have htw := tauPlus_mem_coordSpan A hprev
            have hact : tauPlus (R := R) A (torusCurve A (p - q) q) = torusCurve A p q := by
              rw [tauPlus_def, sl2Act_torusCurve]; simp [ModularGroup.coe_T]
            rw [hact, hadd] at htw; exact htw
          · have hlt : (p + q).natAbs < p.natAbs := by omega
            have hadd : (p + q).natAbs + q.natAbs = p.natAbs := by omega
            have hcop' : Int.gcd (p + q) q = 1 := by
              rw [Int.gcd_add_self_left]; exact hcop
            have hprev := ih ((p + q).natAbs + q.natAbs) (by omega) (p + q) q rfl hcop'
            have htw := tauPlus_symm_mem_coordSpan A hprev
            have hact : (tauPlus (R := R) A).symm (torusCurve A (p + q) q) = torusCurve A p q := by
              apply (AlgEquiv.symm_apply_eq _).mpr
              rw [tauPlus_def, sl2Act_torusCurve]; simp [ModularGroup.coe_T]
            rw [hact, hadd] at htw; exact htw
          · have hlt : (p + q).natAbs < p.natAbs := by omega
            have hadd : (p + q).natAbs + q.natAbs = p.natAbs := by omega
            have hcop' : Int.gcd (p + q) q = 1 := by
              rw [Int.gcd_add_self_left]; exact hcop
            have hprev := ih ((p + q).natAbs + q.natAbs) (by omega) (p + q) q rfl hcop'
            have htw := tauPlus_symm_mem_coordSpan A hprev
            have hact : (tauPlus (R := R) A).symm (torusCurve A (p + q) q) = torusCurve A p q := by
              apply (AlgEquiv.symm_apply_eq _).mpr
              rw [tauPlus_def, sl2Act_torusCurve]; simp [ModularGroup.coe_T]
            rw [hact, hadd] at htw; exact htw
          · have hlt : (p - q).natAbs < p.natAbs := by omega
            have hadd : (p - q).natAbs + q.natAbs = p.natAbs := by omega
            have hcop' : Int.gcd (p - q) q = 1 := by
              rw [Int.gcd_sub_self_left]; exact hcop
            have hprev := ih ((p - q).natAbs + q.natAbs) (by omega) (p - q) q rfl hcop'
            have htw := tauPlus_mem_coordSpan A hprev
            have hact : tauPlus (R := R) A (torusCurve A (p - q) q) = torusCurve A p q := by
              rw [tauPlus_def, sl2Act_torusCurve]; simp [ModularGroup.coe_T]
            rw [hact, hadd] at htw; exact htw
        · push Not at hle
          rcases lt_or_gt_of_ne hp0 with hp_neg | hp_pos <;>
            rcases lt_or_gt_of_ne hq0 with hq_neg | hq_pos
          · have hlt : (q - p).natAbs < q.natAbs := by omega
            have hadd : p.natAbs + (q - p).natAbs = q.natAbs := by omega
            have hcop'' : Int.gcd p (q - p) = 1 := by
              rw [Int.gcd_comm, Int.gcd_sub_self_left, Int.gcd_comm]; exact hcop
            have hprev' := ih (p.natAbs + (q - p).natAbs) (by omega) p (q - p) rfl hcop''
            have htw := tauMinus_mem_coordSpan A hprev'
            have hact : tauMinus (R := R) A (torusCurve A p (q - p)) = torusCurve A p q := by
              rw [tauMinus_def, sl2Act_torusCurve]; simp [TauCeti.ModularGroup.coe_tPrime]
            rw [hact, hadd] at htw; exact htw
          · have hlt : (q + p).natAbs < q.natAbs := by omega
            have hadd : p.natAbs + (q + p).natAbs = q.natAbs := by omega
            have hcop'' : Int.gcd p (q + p) = 1 := by
              rw [Int.gcd_comm, Int.gcd_add_self_left, Int.gcd_comm]; exact hcop
            have hprev' := ih (p.natAbs + (q + p).natAbs) (by omega) p (q + p) rfl hcop''
            have htw := tauMinus_symm_mem_coordSpan A hprev'
            have hact : (tauMinus (R := R) A).symm (torusCurve A p (q + p)) = torusCurve A p q := by
              apply (AlgEquiv.symm_apply_eq _).mpr
              rw [tauMinus_def, sl2Act_torusCurve]
              simp [TauCeti.ModularGroup.coe_tPrime, add_comm]
            rw [hact, hadd] at htw; exact htw
          · have hlt : (q + p).natAbs < q.natAbs := by omega
            have hadd : p.natAbs + (q + p).natAbs = q.natAbs := by omega
            have hcop'' : Int.gcd p (q + p) = 1 := by
              rw [Int.gcd_comm, Int.gcd_add_self_left, Int.gcd_comm]; exact hcop
            have hprev' := ih (p.natAbs + (q + p).natAbs) (by omega) p (q + p) rfl hcop''
            have htw := tauMinus_symm_mem_coordSpan A hprev'
            have hact : (tauMinus (R := R) A).symm (torusCurve A p (q + p)) = torusCurve A p q := by
              apply (AlgEquiv.symm_apply_eq _).mpr
              rw [tauMinus_def, sl2Act_torusCurve]
              simp [TauCeti.ModularGroup.coe_tPrime, add_comm]
            rw [hact, hadd] at htw; exact htw
          · have hlt : (q - p).natAbs < q.natAbs := by omega
            have hadd : p.natAbs + (q - p).natAbs = q.natAbs := by omega
            have hcop'' : Int.gcd p (q - p) = 1 := by
              rw [Int.gcd_comm, Int.gcd_sub_self_left, Int.gcd_comm]; exact hcop
            have hprev' := ih (p.natAbs + (q - p).natAbs) (by omega) p (q - p) rfl hcop''
            have htw := tauMinus_mem_coordSpan A hprev'
            have hact : tauMinus (R := R) A (torusCurve A p (q - p)) = torusCurve A p q := by
              rw [tauMinus_def, sl2Act_torusCurve]; simp [TauCeti.ModularGroup.coe_tPrime]
            rw [hact, hadd] at htw; exact htw

/-- Every Chebyshev curve $\binom{p}{q}_T$ lies in `coordSpan A p.natAbs q.natAbs`. -/
theorem torusCurve_mem_coordSpan (A : Rˣ) (p q : ℤ) :
    torusCurve (R := R) A p q ∈ coordSpan A p.natAbs q.natAbs := by
  by_cases h0 : p = 0 ∧ q = 0
  · rcases h0 with ⟨rfl, rfl⟩
    simp [one_mem_coordSpan, Submodule.smul_mem]
  · set g : ℕ := Int.gcd p q
    set p₀ : ℤ := p / (g : ℤ)
    set q₀ : ℤ := q / (g : ℤ)
    have hcop : Int.gcd p₀ q₀ = 1 :=
      Int.gcd_ediv_gcd_ediv_gcd (Nat.pos_of_ne_zero (mt Int.gcd_eq_zero_iff.mp h0))
    have hp : (g : ℤ) * p₀ = p := Int.mul_ediv_cancel' (Int.gcd_dvd_left p q)
    have hq : (g : ℤ) * q₀ = q := Int.mul_ediv_cancel' (Int.gcd_dvd_right p q)
    have hp_abs : g * p₀.natAbs = p.natAbs := by
      rw [← hp, Int.natAbs_mul, Int.natAbs_natCast]
    have hq_abs : g * q₀.natAbs = q.natAbs := by
      rw [← hq, Int.natAbs_mul, Int.natAbs_natCast]
    have hbase : torusCurve (R := R) A p₀ q₀ ∈ coordSpan A p₀.natAbs q₀.natAbs :=
      torusCurve_mem_coordSpan_coprime A _ p₀ q₀ rfl hcop
    have hcheb : ∀ k : ℕ,
        Polynomial.aeval (torusCurve (R := R) A p₀ q₀) (Polynomial.Chebyshev.C R (k : ℤ)) ∈
          coordSpan A (k * p₀.natAbs) (k * q₀.natAbs) := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        rcases k with _ | _ | k
        · rw [Nat.cast_zero, Polynomial.Chebyshev.C_zero, map_ofNat, ← one_add_one_eq_two,
            zero_mul, zero_mul]
          exact Submodule.add_mem _ (one_mem_coordSpan A 0 0) (one_mem_coordSpan A 0 0)
        · simpa using hbase
        · have hrec : Polynomial.Chebyshev.C R ((k + 2 : ℕ) : ℤ) =
              Polynomial.X * Polynomial.Chebyshev.C R ((k + 1 : ℕ) : ℤ) -
                Polynomial.Chebyshev.C R (k : ℤ) := by
            simp
          rw [hrec, map_sub, map_mul, Polynomial.aeval_X]
          have h1 := coordSpan_mul A hbase (ih (k + 1) (by omega))
          have h2 := ih k (by omega)
          have hle1 : p₀.natAbs + (k + 1) * p₀.natAbs ≤ (k + 2) * p₀.natAbs := by
            rw [Nat.succ_mul (k + 1), add_comm]
          have hle2 : q₀.natAbs + (k + 1) * q₀.natAbs ≤ (k + 2) * q₀.natAbs := by
            rw [Nat.succ_mul (k + 1), add_comm]
          have hle3 : k * p₀.natAbs ≤ (k + 2) * p₀.natAbs :=
            Nat.mul_le_mul_right _ (by omega)
          have hle4 : k * q₀.natAbs ≤ (k + 2) * q₀.natAbs :=
            Nat.mul_le_mul_right _ (by omega)
          exact Submodule.sub_mem _
            (coordSpan_mono A hle1 hle2 h1)
            (coordSpan_mono A hle3 hle4 h2)
    have hg := hcheb g
    rw [aeval_chebyshev_C_torusCurve, hp, hq, hp_abs, hq_abs] at hg
    exact hg

/-- Every modified Chebyshev curve $\binom{p}{q}_{T'}$ lies in `coordSpan A p.natAbs q.natAbs`. -/
theorem torusCurvePrime_mem_coordSpan (A : Rˣ) (p q : ℤ) :
    torusCurvePrime (R := R) A p q ∈ coordSpan A p.natAbs q.natAbs := by
  by_cases h : p = 0 ∧ q = 0
  · rcases h with ⟨rfl, rfl⟩; simp [one_mem_coordSpan]
  · rw [torusCurvePrime_of_ne (by tauto)]; exact torusCurve_mem_coordSpan A p q

end CoordBifiltration

end PuncturedTorusSkein

end KnotTheory
