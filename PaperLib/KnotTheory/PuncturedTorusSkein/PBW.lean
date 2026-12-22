module

public import PaperLib.KnotTheory.PuncturedTorusSkein.Algebra
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Unconditional PBW Basis and Filtration for the Once-Punctured Torus Skein Algebra

This module proves that the ordered monomials $\{x^a y^b z^c \mid a, b, c \in \mathbb{N}\}$ form
an unconditional $R$-module basis of `KnotTheory.PuncturedTorusSkein R A` over an arbitrary
commutative ring $R$ and unit $A \in R^\times$, constructs the multiplicative PBW degree filtration
$F_n$, and exhibits non-vacuity over nontrivial rings.

## Main declarations

* `KnotTheory.PuncturedTorusSkein.pbwMonomial`, `KnotTheory.PuncturedTorusSkein.pbwSpan`,
  `KnotTheory.PuncturedTorusSkein.pbwSpan_mono`, `KnotTheory.PuncturedTorusSkein.one_mem_pbwSpan`,
  `KnotTheory.PuncturedTorusSkein.pbwSpan_mul`,
  `KnotTheory.PuncturedTorusSkein.exists_mem_pbwSpan`,
  `KnotTheory.PuncturedTorusSkein.span_pbwMonomial_eq_top`,
  `KnotTheory.PuncturedTorusSkein.eta_sub_leading_mem_pbwSpan`: ordered monomials and
  multiplicative PBW degree filtration.
* `KnotTheory.PuncturedTorusSkein.pbwRep`,
  `KnotTheory.PuncturedTorusSkein.pbwToFinsuppEquiv`,
  `KnotTheory.PuncturedTorusSkein.pbwBasis`, `KnotTheory.PuncturedTorusSkein.mem_pbwSpan_iff`,
  `KnotTheory.PuncturedTorusSkein.instNontrivial`: left-regular diamond representation on
  `((ℕ × ℕ × ℕ) →₀ R)`, unconditional PBW basis, coordinate characterization of $F_n$, and
  non-vacuity.

## References

* Siki Wang, Helen Wong, *Fast Algorithm for Multiplication on the Skein Algebra of One-hole
  Torus*, arXiv:2405.20159 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace KnotTheory

namespace PuncturedTorusSkein

section PBW

variable {R : Type*} [CommRing R]

private lemma val_zpow_neg_two_pbw (A : Rˣ) : (A ^ (-2 : ℤ) : Rˣ).val = (↑A⁻¹ : R) ^ 2 := by
  rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_natCast, ← inv_pow,
    Units.val_pow_eq_pow_val]

private lemma val_zpow_neg_three_pbw (A : Rˣ) : (A ^ (-3 : ℤ) : Rˣ).val = (↑A⁻¹ : R) ^ 3 := by
  rw [show (-3 : ℤ) = -(3 : ℕ) from rfl, zpow_neg, zpow_natCast, ← inv_pow,
    Units.val_pow_eq_pow_val]

private lemma a_inv_mul_sq_pbw (A : Rˣ) : (↑A⁻¹ : R) * (A ^ 2 : Rˣ).val = A.val := by
  rw [← Units.val_mul]; exact congr_arg Units.val (by group)

private lemma a_mul_zpow_neg_two_pbw (A : Rˣ) : A.val * (A ^ (-2 : ℤ) : Rˣ).val = (↑A⁻¹ : R) := by
  rw [← Units.val_mul]; exact congr_arg Units.val (by group)

private lemma a_sq_mul_inv_pbw (A : Rˣ) : (A ^ 2 : Rˣ).val * (↑A⁻¹ : R) = A.val := by
  rw [← Units.val_mul]; exact congr_arg Units.val (by group)

private lemma a_zpow_neg_two_mul_pbw (A : Rˣ) : (A ^ (-2 : ℤ) : Rˣ).val * A.val = (↑A⁻¹ : R) := by
  rw [← Units.val_mul]; exact congr_arg Units.val (by group)

private lemma a_sq_mul_zpow_neg_two_pbw (A : Rˣ) :
    (A ^ 2 : Rˣ).val * (A ^ (-2 : ℤ) : Rˣ).val = 1 := by
  rw [← Units.val_mul, ← Units.val_one]; exact congr_arg Units.val (by group)

/-- The ordered PBW monomial $x^a y^b z^c \in K_A(\Sigma_{1,1})$. -/
@[expose] def pbwMonomial (A : Rˣ) (m : ℕ × ℕ × ℕ) : PuncturedTorusSkein R A :=
  x A ^ m.1 * y A ^ m.2.1 * z A ^ m.2.2

/-- Definitional formula for `pbwMonomial`. -/
theorem pbwMonomial_def (A : Rˣ) (m : ℕ × ℕ × ℕ) :
    pbwMonomial (R := R) A m = x A ^ m.1 * y A ^ m.2.1 * z A ^ m.2.2 := rfl

@[simp]
theorem pbwMonomial_zero (A : Rˣ) : pbwMonomial (R := R) A (0, 0, 0) = 1 := by
  simp [pbwMonomial_def]

/-- The PBW degree-$n$ filtration submodule $F_n \subseteq K_A(\Sigma_{1,1})$ spanned by ordered
monomials $x^a y^b z^c$ with $a + b + c \le n$. -/
@[expose] def pbwSpan (A : Rˣ) (n : ℕ) : Submodule R (PuncturedTorusSkein R A) :=
  Submodule.span R { u | ∃ a b c : ℕ, a + b + c ≤ n ∧ u = x A ^ a * y A ^ b * z A ^ c }

/-- Definitional formula for `pbwSpan`. -/
theorem pbwSpan_def (A : Rˣ) (n : ℕ) :
    pbwSpan (R := R) A n =
      Submodule.span R { u | ∃ a b c : ℕ, a + b + c ≤ n ∧ u = x A ^ a * y A ^ b * z A ^ c } := rfl

/-- Containment of a PBW monomial of total degree at most $n$ in $F_n$. -/
theorem pbwMonomial_mem_pbwSpan {A : Rˣ} {a b c n : ℕ} (h : a + b + c ≤ n) :
    pbwMonomial (R := R) A (a, b, c) ∈ pbwSpan A n :=
  Submodule.subset_span ⟨a, b, c, h, rfl⟩

/-- Monotonicity of the PBW filtration $F_m \subseteq F_n$ for $m \le n$. -/
theorem pbwSpan_mono (A : Rˣ) {m n : ℕ} (h : m ≤ n) :
    pbwSpan (R := R) A m ≤ pbwSpan A n := by
  rw [pbwSpan_def, pbwSpan_def]
  exact Submodule.span_mono fun _ ⟨a, b, c, hle, hu⟩ ↦ ⟨a, b, c, hle.trans h, hu⟩

/-- Containment of $1$ in every PBW filtration piece $F_n$. -/
theorem one_mem_pbwSpan (A : Rˣ) (n : ℕ) : (1 : PuncturedTorusSkein R A) ∈ pbwSpan A n := by
  simpa [pbwMonomial_zero] using
    pbwMonomial_mem_pbwSpan (R := R) (A := A) (a := 0) (b := 0) (c := 0) (Nat.zero_le n)

private lemma y_mul_x_norm (A : Rˣ) :
    y (R := R) A * x A =
      (A ^ 2 : Rˣ).val • (x A * y A) - ((A ^ 3 : Rˣ).val - (↑A⁻¹ : R)) • z A := by
  have h := qCommutator_x_y (R := R) A
  rw [qCommutator_def, qDiffSq_def, sub_smul] at h
  have h1 := congr_arg (A.val • ·) h
  simp only [smul_sub, smul_smul, Units.mul_inv, one_smul, ← sq, ← Units.val_pow_eq_pow_val,
    a_mul_zpow_neg_two_pbw] at h1
  rw [← Units.val_mul, show A * A ^ 2 = A ^ 3 by group, sub_eq_iff_eq_add] at h1
  have h2 : y A * x A =
      (A ^ 2 : Rˣ).val • (x A * y A) - ((A ^ 3 : Rˣ).val - (↑A⁻¹ : R)) • z A := by
    rw [h1, sub_smul]
    abel
  exact h2

private lemma z_mul_x_norm (A : Rˣ) :
    z (R := R) A * x A =
      (A ^ (-2 : ℤ) : Rˣ).val • (x A * z A) + (A.val - (A ^ (-3 : ℤ) : Rˣ).val) • y A := by
  have h := qCommutator_z_x (R := R) A
  rw [qCommutator_def, qDiffSq_def, sub_smul] at h
  have h1 := congr_arg ((↑A⁻¹ : R) • ·) h
  simp only [smul_sub, smul_smul, Units.inv_mul, one_smul, val_zpow_neg_two_pbw, ← sq,
    a_inv_mul_sq_pbw] at h1
  have hpow3 : (↑A⁻¹ : R) * (↑A⁻¹ : R) ^ 2 = (A ^ (-3 : ℤ) : Rˣ).val := by
    rw [val_zpow_neg_three_pbw]; ring
  rw [hpow3] at h1
  rw [sub_eq_iff_eq_add] at h1
  rw [h1, val_zpow_neg_two_pbw, sub_smul]
  abel

private lemma z_mul_y_norm (A : Rˣ) :
    z (R := R) A * y A =
      (A ^ 2 : Rˣ).val • (y A * z A) - ((A ^ 3 : Rˣ).val - (↑A⁻¹ : R)) • x A := by
  have h := qCommutator_y_z (R := R) A
  rw [qCommutator_def, qDiffSq_def, sub_smul] at h
  have h1 := congr_arg (A.val • ·) h
  simp only [smul_sub, smul_smul, Units.mul_inv, one_smul, ← sq, ← Units.val_pow_eq_pow_val,
    a_mul_zpow_neg_two_pbw] at h1
  rw [← Units.val_mul, show A * A ^ 2 = A ^ 3 by group, sub_eq_iff_eq_add] at h1
  have h2 : z A * y A =
      (A ^ 2 : Rˣ).val • (y A * z A) - ((A ^ 3 : Rˣ).val - (↑A⁻¹ : R)) • x A := by
    rw [h1, sub_smul]
    abel
  exact h2

private lemma mul_left_gen_mem_pbwSpan (A : Rˣ) (n : ℕ) :
    (∀ u ∈ pbwSpan (R := R) A n, x A * u ∈ pbwSpan A (n + 1)) ∧
    (∀ u ∈ pbwSpan (R := R) A n, y A * u ∈ pbwSpan A (n + 1)) ∧
    (∀ u ∈ pbwSpan (R := R) A n, z A * u ∈ pbwSpan A (n + 1)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hx : ∀ u ∈ pbwSpan (R := R) A n, x A * u ∈ pbwSpan A (n + 1) := by
      intro u hu
      have hle : pbwSpan (R := R) A n ≤
          Submodule.comap (LinearMap.mulLeft R (x A)) (pbwSpan A (n + 1)) := by
        rw [pbwSpan_def, Submodule.span_le]
        rintro _ ⟨a, b, c, hle, rfl⟩
        change x A * (x A ^ a * y A ^ b * z A ^ c) ∈ pbwSpan A (n + 1)
        rw [← mul_assoc, ← mul_assoc, ← pow_succ']
        exact Submodule.subset_span ⟨a + 1, b, c, by omega, by simp [mul_assoc]⟩
      exact hle hu
    have hy_mon : ∀ a b c, a + b + c ≤ n →
        y A * (x A ^ a * y A ^ b * z A ^ c) ∈ pbwSpan A (n + 1) := by
      intro a
      induction a with
      | zero =>
        intro b c hle
        simp only [pow_zero, one_mul, ← mul_assoc, ← pow_succ']
        exact Submodule.subset_span ⟨0, b + 1, c, by omega, by simp⟩
      | succ a iha =>
        intro b c hle
        have hprev := ih (a + b + c) (by omega)
        have hm : x A ^ a * y A ^ b * z A ^ c ∈ pbwSpan A (a + b + c) :=
          pbwMonomial_mem_pbwSpan le_rfl
        have hy_prev : y A * (x A ^ a * y A ^ b * z A ^ c) ∈ pbwSpan A (a + b + c + 1) :=
          hprev.2.1 _ hm
        have hz_prev : z A * (x A ^ a * y A ^ b * z A ^ c) ∈ pbwSpan A (a + b + c + 1) :=
          hprev.2.2 _ hm
        have hx_hy : x A * (y A * (x A ^ a * y A ^ b * z A ^ c)) ∈ pbwSpan A (n + 1) :=
          hx _ (pbwSpan_mono A (by omega) hy_prev)
        rw [pow_succ', mul_assoc (x A), mul_assoc (x A), ← mul_assoc (y A), y_mul_x_norm,
          sub_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc (x A)]
        exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hx_hy)
          (Submodule.smul_mem _ _ (pbwSpan_mono A (by omega) hz_prev))
    have hy : ∀ u ∈ pbwSpan (R := R) A n, y A * u ∈ pbwSpan A (n + 1) := by
      intro u hu
      have hle : pbwSpan (R := R) A n ≤
          Submodule.comap (LinearMap.mulLeft R (y A)) (pbwSpan A (n + 1)) := by
        rw [pbwSpan_def, Submodule.span_le]
        rintro _ ⟨a, b, c, hle, rfl⟩
        exact hy_mon a b c hle
      exact hle hu
    have hz_mon_zero : ∀ b c, b + c ≤ n →
        z A * (y A ^ b * z A ^ c) ∈ pbwSpan A (n + 1) := by
      intro b
      induction b with
      | zero =>
        intro c hle
        simp only [pow_zero, one_mul, ← pow_succ']
        exact Submodule.subset_span ⟨0, 0, c + 1, by omega, by simp⟩
      | succ b ihb =>
        intro c hle
        have hlt : b + c < n := by omega
        have hm : y A ^ b * z A ^ c ∈ pbwSpan A (b + c) := by
          have hmem := pbwMonomial_mem_pbwSpan (R := R) (A := A) (a := 0) (b := b) (c := c) le_rfl
          rw [pbwMonomial_def] at hmem
          simpa [pow_zero, one_mul] using hmem
        have hz_prev : z A * (y A ^ b * z A ^ c) ∈ pbwSpan A (b + c + 1) :=
          (ih (b + c) hlt).2.2 _ hm
        have hy_hz : y A * (z A * (y A ^ b * z A ^ c)) ∈ pbwSpan A (n + 1) :=
          hy _ (pbwSpan_mono A (by omega) hz_prev)
        have hx_m : x A * (y A ^ b * z A ^ c) ∈ pbwSpan A (n + 1) :=
          Submodule.subset_span ⟨1, b, c, by omega, by simp [pow_one, mul_assoc]⟩
        rw [pow_succ', mul_assoc (y A), ← mul_assoc (z A), z_mul_y_norm,
          sub_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc (y A)]
        exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hy_hz)
          (Submodule.smul_mem _ _ hx_m)
    have hz_mon : ∀ a b c, a + b + c ≤ n →
        z A * (x A ^ a * y A ^ b * z A ^ c) ∈ pbwSpan A (n + 1) := by
      intro a
      induction a with
      | zero =>
        intro b c hle
        simpa [pow_zero, one_mul] using hz_mon_zero b c (by omega)
      | succ a iha =>
        intro b c hle
        have hprev := ih (a + b + c) (by omega)
        have hm : x A ^ a * y A ^ b * z A ^ c ∈ pbwSpan A (a + b + c) :=
          pbwMonomial_mem_pbwSpan le_rfl
        have hz_prev : z A * (x A ^ a * y A ^ b * z A ^ c) ∈ pbwSpan A (a + b + c + 1) :=
          hprev.2.2 _ hm
        have hy_prev : y A * (x A ^ a * y A ^ b * z A ^ c) ∈ pbwSpan A (a + b + c + 1) :=
          hprev.2.1 _ hm
        have hx_hz : x A * (z A * (x A ^ a * y A ^ b * z A ^ c)) ∈ pbwSpan A (n + 1) :=
          hx _ (pbwSpan_mono A (by omega) hz_prev)
        rw [pow_succ', mul_assoc (x A), mul_assoc (x A), ← mul_assoc (z A), z_mul_x_norm,
          add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc (x A)]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx_hz)
          (Submodule.smul_mem _ _ (pbwSpan_mono A (by omega) hy_prev))
    have hz : ∀ u ∈ pbwSpan (R := R) A n, z A * u ∈ pbwSpan A (n + 1) := by
      intro u hu
      have hle : pbwSpan (R := R) A n ≤
          Submodule.comap (LinearMap.mulLeft R (z A)) (pbwSpan A (n + 1)) := by
        rw [pbwSpan_def, Submodule.span_le]
        rintro _ ⟨a, b, c, hle, rfl⟩
        exact hz_mon a b c hle
      exact hle hu
    exact ⟨hx, hy, hz⟩

/-- Multiplicativity of the PBW degree filtration: $F_m \cdot F_n \subseteq F_{m+n}$. -/
theorem pbwSpan_mul (A : Rˣ) {m n : ℕ} {u v : PuncturedTorusSkein R A}
    (hu : u ∈ pbwSpan A m) (hv : v ∈ pbwSpan A n) : u * v ∈ pbwSpan A (m + n) := by
  induction m generalizing u n v with
  | zero =>
    rw [zero_add]
    have hle : pbwSpan (R := R) A 0 ≤ Submodule.span R {(1 : PuncturedTorusSkein R A)} := by
      rw [pbwSpan_def, Submodule.span_le]
      rintro _ ⟨a, b, c, hle, rfl⟩
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      have hc : c = 0 := by omega
      subst ha; subst hb; subst hc
      simp only [pow_zero, mul_one]
      exact Submodule.subset_span rfl
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (hle hu)
    rw [smul_mul_assoc, one_mul]
    exact Submodule.smul_mem _ r hv
  | succ m ihm =>
    have hle : pbwSpan (R := R) A (m + 1) ≤
        Submodule.comap (LinearMap.mulRight R v) (pbwSpan A (m + 1 + n)) := by
      rw [pbwSpan_def, Submodule.span_le]
      rintro _ ⟨a, b, c, hle, rfl⟩
      change x A ^ a * y A ^ b * z A ^ c * v ∈ pbwSpan A (m + 1 + n)
      rcases a with _ | a
      · rcases b with _ | b
        · rcases c with _ | c
          · simp only [pow_zero, mul_one, one_mul]
            exact pbwSpan_mono A (by omega) hv
          · rw [pow_zero, one_mul, pow_zero, one_mul, pow_succ', mul_assoc]
            have hz_c : pbwMonomial (R := R) A (0, 0, c) ∈ pbwSpan A m :=
              pbwMonomial_mem_pbwSpan (by omega)
            rw [pbwMonomial_def, pow_zero, pow_zero, one_mul, one_mul] at hz_c
            exact pbwSpan_mono A (by omega)
              ((mul_left_gen_mem_pbwSpan A (m + n)).2.2 _ (ihm hz_c hv))
        · rw [pow_zero, one_mul, pow_succ', mul_assoc (y A), mul_assoc (y A)]
          have hyz : pbwMonomial (R := R) A (0, b, c) ∈ pbwSpan A m :=
            pbwMonomial_mem_pbwSpan (by omega)
          rw [pbwMonomial_def, pow_zero, one_mul] at hyz
          have hinner : y A ^ b * z A ^ c * v ∈ pbwSpan A (m + n) := ihm hyz hv
          exact pbwSpan_mono A (by omega)
            ((mul_left_gen_mem_pbwSpan A (m + n)).2.1 _ hinner)
      · rw [pow_succ', mul_assoc (x A), mul_assoc (x A), mul_assoc (x A)]
        have hinner : x A ^ a * y A ^ b * z A ^ c * v ∈ pbwSpan A (m + n) :=
          ihm (pbwMonomial_mem_pbwSpan (by omega)) hv
        exact pbwSpan_mono A (by omega) ((mul_left_gen_mem_pbwSpan A (m + n)).1 _ hinner)
    exact hle hu

/-- Every element of $K_A(\Sigma_{1,1})$ lies in some PBW filtration piece $F_n$. -/
theorem exists_mem_pbwSpan (A : Rˣ) (u : PuncturedTorusSkein R A) : ∃ n, u ∈ pbwSpan A n := by
  induction u using induction with
  | grade0 r =>
    refine ⟨0, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (one_mem_pbwSpan A 0)
  | hx =>
    refine ⟨1, ?_⟩
    have hm := pbwMonomial_mem_pbwSpan (R := R) (A := A) (a := 1) (b := 0) (c := 0) (n := 1) le_rfl
    simpa [pbwMonomial_def] using hm
  | hy =>
    refine ⟨1, ?_⟩
    have hm := pbwMonomial_mem_pbwSpan (R := R) (A := A) (a := 0) (b := 1) (c := 0) (n := 1) le_rfl
    simpa [pbwMonomial_def] using hm
  | hz =>
    refine ⟨1, ?_⟩
    have hm := pbwMonomial_mem_pbwSpan (R := R) (A := A) (a := 0) (b := 0) (c := 1) (n := 1) le_rfl
    simpa [pbwMonomial_def] using hm
  | add _ _ ha hb =>
    obtain ⟨m, hm⟩ := ha
    obtain ⟨n, hn⟩ := hb
    exact ⟨max m n, Submodule.add_mem _ (pbwSpan_mono A (le_max_left m n) hm)
      (pbwSpan_mono A (le_max_right m n) hn)⟩
  | mul _ _ ha hb =>
    obtain ⟨m, hm⟩ := ha
    obtain ⟨n, hn⟩ := hb
    exact ⟨m + n, pbwSpan_mul A hm hn⟩

/-- The ordered PBW monomials span $K_A(\Sigma_{1,1})$ over $R$. -/
theorem span_pbwMonomial_eq_top (A : Rˣ) :
    Submodule.span R (Set.range (pbwMonomial (R := R) A)) = ⊤ := by
  rw [eq_top_iff]
  intro u _
  obtain ⟨n, hn⟩ := exists_mem_pbwSpan A u
  have hle : pbwSpan (R := R) A n ≤ Submodule.span R (Set.range (pbwMonomial (R := R) A)) := by
    rw [pbwSpan_def, Submodule.span_le]
    rintro _ ⟨a, b, c, _, rfl⟩
    exact Submodule.subset_span ⟨(a, b, c), rfl⟩
  exact hle hn

/-- Leading-term decomposition of $\eta$ in the PBW filtration: $\eta - A x y z \in F_2$. -/
theorem eta_sub_leading_mem_pbwSpan (A : Rˣ) :
    eta (R := R) A - A.val • pbwMonomial A (1, 1, 1) ∈ pbwSpan A 2 := by
  have heq : eta (R := R) A - A.val • pbwMonomial A (1, 1, 1) =
      (2 : R) • (((A ^ 2 : Rˣ).val + (A ^ (-2 : ℤ) : Rˣ).val) • 1) -
        ((A ^ 2 : Rˣ).val • (x A ^ 2) + (A ^ (-2 : ℤ) : Rˣ).val • (y A ^ 2) +
          (A ^ 2 : Rˣ).val • (z A ^ 2)) := by
    rw [eta_eq_sub_w, w_def, casimirExpr_def, pbwMonomial_def]
    simp only [pow_one]
    abel
  rw [heq]
  refine Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (one_mem_pbwSpan A 2)))
    (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_)
  · exact Submodule.smul_mem _ _ (by
      simpa [pbwMonomial_def] using
        pbwMonomial_mem_pbwSpan (R := R) (A := A) (a := 2) (b := 0) (c := 0) (n := 2) le_rfl)
  · exact Submodule.smul_mem _ _ (by
      simpa [pbwMonomial_def] using
        pbwMonomial_mem_pbwSpan (R := R) (A := A) (a := 0) (b := 2) (c := 0) (n := 2) le_rfl)
  · exact Submodule.smul_mem _ _ (by
      simpa [pbwMonomial_def] using
        pbwMonomial_mem_pbwSpan (R := R) (A := A) (a := 0) (b := 0) (c := 2) (n := 2) le_rfl)

private noncomputable def shiftX (v : (ℕ × ℕ × ℕ) →₀ R) : (ℕ × ℕ × ℕ) →₀ R :=
  Finsupp.mapDomain (fun m ↦ (m.1 + 1, m.2.1, m.2.2)) v

private lemma support_shiftX_bound {v : (ℕ × ℕ × ℕ) →₀ R} {d : ℕ}
    (hv : ∀ m ∈ v.support, m.1 + m.2.1 + m.2.2 ≤ d) :
    ∀ m ∈ (shiftX v).support, m.1 + m.2.1 + m.2.2 ≤ d + 1 := by
  intro m hm
  have hm' := Finsupp.mapDomain_support hm
  rcases Finset.mem_image.mp hm' with ⟨m₀, hm₀, rfl⟩
  have h := hv m₀ hm₀
  dsimp only
  omega

private lemma support_finset_sum_mem {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → (α →₀ M)) {m : α} (hm : m ∈ (s.sum f).support) :
    ∃ x ∈ s, m ∈ (f x).support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hm
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx] at hm
    rcases Finset.mem_union.mp (Finsupp.support_add hm) with h1 | h2
    · exact ⟨x, Finset.mem_insert_self x s, h1⟩
    · obtain ⟨y, hy, hym⟩ := ih h2
      exact ⟨y, Finset.mem_insert_of_mem hy, hym⟩

private noncomputable def pbwActAux (A : Rˣ) : (isZ : Bool) → (a b c : ℕ) →
    { v : (ℕ × ℕ × ℕ) →₀ R // ∀ m ∈ v.support, m.1 + m.2.1 + m.2.2 ≤ a + b + c + 1 }
  | false, 0, b, c =>
    ⟨Finsupp.single (0, b + 1, c) 1, fun m hm ↦ by
      rcases Finset.mem_singleton.mp (Finsupp.support_single_subset hm) with rfl
      dsimp only
      omega⟩
  | false, a + 1, b, c =>
    let vy := pbwActAux A false a b c
    let vz := pbwActAux A true a b c
    ⟨(A ^ 2 : Rˣ).val • shiftX vy.val - ((A ^ 3 : Rˣ).val - (↑A⁻¹ : R)) • vz.val, fun m hm ↦ by
      have hm1 := Finsupp.support_sub hm
      rcases Finset.mem_union.mp hm1 with hm_l | hm_r
      · have h := support_shiftX_bound vy.property m (Finsupp.support_smul hm_l)
        omega
      · have h := vz.property m (Finsupp.support_smul hm_r)
        omega⟩
  | true, 0, 0, c =>
    ⟨Finsupp.single (0, 0, c + 1) 1, fun m hm ↦ by
      rcases Finset.mem_singleton.mp (Finsupp.support_single_subset hm) with rfl
      dsimp only
      omega⟩
  | true, a + 1, b, c =>
    let vz := pbwActAux A true a b c
    let vy := pbwActAux A false a b c
    ⟨(A ^ (-2 : ℤ) : Rˣ).val • shiftX vz.val + (A.val - (A ^ (-3 : ℤ) : Rˣ).val) • vy.val,
      fun m hm ↦ by
        have hm1 := Finsupp.support_add hm
        rcases Finset.mem_union.mp hm1 with hm_l | hm_r
        · have h := support_shiftX_bound vz.property m (Finsupp.support_smul hm_l)
          omega
        · have h := vy.property m (Finsupp.support_smul hm_r)
          omega⟩
  | true, 0, b + 1, c =>
    let vz := pbwActAux A true 0 b c
    let term : { x : ℕ × ℕ × ℕ // x ∈ vz.val.support } →
        { v : (ℕ × ℕ × ℕ) →₀ R // ∀ m ∈ v.support, m.1 + m.2.1 + m.2.2 ≤ 0 + (b + 1) + c + 1 } :=
      fun ⟨m₀, hm₀⟩ ↦
        let res := pbwActAux A false m₀.1 m₀.2.1 m₀.2.2
        ⟨vz.val m₀ • res.val, fun m hm ↦ by
          have h0 := vz.property m₀ hm₀
          have h1 := res.property m (Finsupp.support_smul hm)
          omega⟩
    let yvz : (ℕ × ℕ × ℕ) →₀ R := vz.val.support.attach.sum fun m₀ ↦ (term m₀).val
    ⟨(A ^ 2 : Rˣ).val • yvz - ((A ^ 3 : Rˣ).val - (↑A⁻¹ : R)) • Finsupp.single (1, b, c) 1,
      fun m hm ↦ by
        have hm1 := Finsupp.support_sub hm
        rcases Finset.mem_union.mp hm1 with hm_l | hm_r
        · obtain ⟨m₀, _, hm₀_sub⟩ := support_finset_sum_mem vz.val.support.attach
            (fun m₀ ↦ (term m₀).val) (Finsupp.support_smul hm_l)
          exact (term m₀).property m hm₀_sub
        · rcases Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hm_r))
            with rfl
          dsimp only
          omega⟩
termination_by isZ a b c => 2 * (a + b + c) + if isZ then 1 else 0
decreasing_by
  all_goals simp_wf
  all_goals try have h_wf := vz.property _ ‹_ ∈ vz.val.support›
  all_goals omega

private lemma pbwActAux_false_zero (A : Rˣ) (b c : ℕ) :
    (pbwActAux A false 0 b c).val = Finsupp.single (0, b + 1, c) 1 := by
  rw [pbwActAux]

private lemma pbwActAux_false_succ (A : Rˣ) (a b c : ℕ) :
    (pbwActAux A false (a + 1) b c).val =
      (A ^ 2 : Rˣ).val • shiftX (pbwActAux A false a b c).val -
        ((A ^ 3 : Rˣ).val - (↑A⁻¹ : R)) • (pbwActAux A true a b c).val := by
  rw [pbwActAux]

private lemma pbwActAux_true_zero_zero (A : Rˣ) (c : ℕ) :
    (pbwActAux A true 0 0 c).val = Finsupp.single (0, 0, c + 1) 1 := by
  rw [pbwActAux]

private lemma pbwActAux_true_succ (A : Rˣ) (a b c : ℕ) :
    (pbwActAux A true (a + 1) b c).val =
      (A ^ (-2 : ℤ) : Rˣ).val • shiftX (pbwActAux A true a b c).val +
        (A.val - (A ^ (-3 : ℤ) : Rˣ).val) • (pbwActAux A false a b c).val := by
  rw [pbwActAux]

private lemma pbwActAux_true_zero_succ (A : Rˣ) (b c : ℕ) :
    (pbwActAux A true 0 (b + 1) c).val =
      (A ^ 2 : Rˣ).val •
          ((pbwActAux A true 0 b c).val.sum fun m r ↦ r • (pbwActAux A false m.1 m.2.1 m.2.2).val) -
        ((A ^ 3 : Rˣ).val - (↑A⁻¹ : R)) • Finsupp.single (1, b, c) 1 := by
  rw [pbwActAux]
  simp only [Finsupp.sum]
  rw [Finset.sum_attach (pbwActAux A true 0 b c).val.support
    fun m ↦ (pbwActAux A true 0 b c).val m • (pbwActAux A false m.1 m.2.1 m.2.2).val]

private noncomputable def pbwX :
    Module.End R ((ℕ × ℕ × ℕ) →₀ R) :=
  Finsupp.lmapDomain R R (fun m : ℕ × ℕ × ℕ ↦ (m.1 + 1, m.2.1, m.2.2))

private noncomputable def pbwY (A : Rˣ) : Module.End R ((ℕ × ℕ × ℕ) →₀ R) :=
  Finsupp.linearCombination R fun m : ℕ × ℕ × ℕ ↦ (pbwActAux A false m.1 m.2.1 m.2.2).val

private noncomputable def pbwZ (A : Rˣ) : Module.End R ((ℕ × ℕ × ℕ) →₀ R) :=
  Finsupp.linearCombination R fun m : ℕ × ℕ × ℕ ↦ (pbwActAux A true m.1 m.2.1 m.2.2).val

private lemma pbwX_single (a b c : ℕ) :
    pbwX (Finsupp.single (a, b, c) (1 : R)) = Finsupp.single (a + 1, b, c) (1 : R) := by
  simp [pbwX, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

private lemma pbwX_apply (v : (ℕ × ℕ × ℕ) →₀ R) : pbwX v = shiftX v := rfl

private lemma pbwY_single (A : Rˣ) (a b c : ℕ) :
    pbwY A (Finsupp.single (a, b, c) 1) = (pbwActAux A false a b c).val := by
  simp [pbwY]

private lemma pbwZ_single (A : Rˣ) (a b c : ℕ) :
    pbwZ A (Finsupp.single (a, b, c) 1) = (pbwActAux A true a b c).val := by
  simp [pbwZ]

private lemma pbwY_mul_pbwX (A : Rˣ) :
    pbwY A * pbwX =
      (A ^ 2 : Rˣ).val • (pbwX * pbwY A) - ((A ^ 3 : Rˣ).val - (↑A⁻¹ : R)) • pbwZ A := by
  refine Finsupp.lhom_ext' fun ⟨a, b, c⟩ ↦ LinearMap.ext_ring ?_
  change pbwY A (pbwX (Finsupp.single (a, b, c) 1)) =
    (A ^ 2 : Rˣ).val • (pbwX (pbwY A (Finsupp.single (a, b, c) 1))) -
      ((A ^ 3 : Rˣ).val - (↑A⁻¹ : R)) • pbwZ A (Finsupp.single (a, b, c) 1)
  rw [pbwX_single, pbwY_single, pbwY_single, pbwZ_single, pbwX_apply, pbwActAux_false_succ]

private lemma pbwZ_mul_pbwX (A : Rˣ) :
    pbwZ A * pbwX =
      (A ^ (-2 : ℤ) : Rˣ).val • (pbwX * pbwZ A) + (A.val - (A ^ (-3 : ℤ) : Rˣ).val) • pbwY A := by
  refine Finsupp.lhom_ext' fun ⟨a, b, c⟩ ↦ LinearMap.ext_ring ?_
  change pbwZ A (pbwX (Finsupp.single (a, b, c) 1)) =
    (A ^ (-2 : ℤ) : Rˣ).val • (pbwX (pbwZ A (Finsupp.single (a, b, c) 1))) +
      (A.val - (A ^ (-3 : ℤ) : Rˣ).val) • pbwY A (Finsupp.single (a, b, c) 1)
  rw [pbwX_single, pbwZ_single, pbwZ_single, pbwY_single, pbwX_apply, pbwActAux_true_succ]

private lemma pbwZ_mul_pbwY (A : Rˣ) :
    pbwZ A * pbwY A =
      (A ^ 2 : Rˣ).val • (pbwY A * pbwZ A) - ((A ^ 3 : Rˣ).val - (↑A⁻¹ : R)) • pbwX := by
  refine Finsupp.lhom_ext' fun ⟨a, b, c⟩ ↦ LinearMap.ext_ring ?_
  change pbwZ A (pbwY A (Finsupp.single (a, b, c) 1)) =
    (A ^ 2 : Rˣ).val • (pbwY A (pbwZ A (Finsupp.single (a, b, c) 1))) -
      ((A ^ 3 : Rˣ).val - (↑A⁻¹ : R)) • pbwX (Finsupp.single (a, b, c) 1)
  induction a with
  | zero =>
    rw [pbwY_single, pbwActAux_false_zero, pbwZ_single, pbwZ_single, pbwActAux_true_zero_succ,
      pbwX_single]
    simp only [pbwY, Finsupp.linearCombination_apply]
  | succ a iha =>
    set u := Finsupp.single (a, b, c) (1 : R)
    have hsu : Finsupp.single (a + 1, b, c) (1 : R) = pbwX u := (pbwX_single a b c).symm
    rw [hsu]
    have hyx : pbwY A (pbwX u) =
        (A ^ 2 : Rˣ).val • pbwX (pbwY A u) - ((A ^ 3 : Rˣ).val - (↑A⁻¹ : R)) • pbwZ A u :=
      DFunLike.congr_fun (pbwY_mul_pbwX A) u
    have hzx : pbwZ A (pbwX u) =
        (A ^ (-2 : ℤ) : Rˣ).val • pbwX (pbwZ A u) +
          (A.val - (A ^ (-3 : ℤ) : Rˣ).val) • pbwY A u :=
      DFunLike.congr_fun (pbwZ_mul_pbwX A) u
    have hzx_y : pbwZ A (pbwX (pbwY A u)) =
        (A ^ (-2 : ℤ) : Rˣ).val • pbwX (pbwZ A (pbwY A u)) +
          (A.val - (A ^ (-3 : ℤ) : Rˣ).val) • pbwY A (pbwY A u) :=
      DFunLike.congr_fun (pbwZ_mul_pbwX A) (pbwY A u)
    have hyx_z : pbwY A (pbwX (pbwZ A u)) =
        (A ^ 2 : Rˣ).val • pbwX (pbwY A (pbwZ A u)) -
          ((A ^ 3 : Rˣ).val - (↑A⁻¹ : R)) • pbwZ A (pbwZ A u) :=
      DFunLike.congr_fun (pbwY_mul_pbwX A) (pbwZ A u)
    have hc1 : (A ^ 2 : Rˣ).val * (A ^ (-2 : ℤ) : Rˣ).val = 1 := a_sq_mul_zpow_neg_two_pbw A
    have hc2 : (A ^ 2 : Rˣ).val * (A.val - (A ^ (-3 : ℤ) : Rˣ).val) =
        (A ^ 3 : Rˣ).val - (↑A⁻¹ : R) := by
      rw [mul_sub, ← Units.val_mul]
      simp only [Units.val_pow_eq_pow_val, val_zpow_neg_three_pbw]
      rw [show (A ^ (2 : ℕ) : Rˣ) * A = A ^ 3 by group, Units.val_pow_eq_pow_val,
        show A.val ^ 2 * (↑A⁻¹ : R) ^ 3 = (↑A⁻¹ : R) by
          calc A.val ^ 2 * (↑A⁻¹ : R) ^ 3 =
              (A.val * (↑A⁻¹ : R)) ^ 2 * (↑A⁻¹ : R) := by ring
            _ = (↑A⁻¹ : R) := by rw [Units.mul_inv, one_pow, one_mul]]
    rw [hyx, hzx, map_sub, map_smul, map_smul, map_add, map_smul, map_smul, hzx_y, iha]
    simp only [map_sub, map_smul, smul_sub, smul_add, smul_smul, ← mul_assoc, hc1, hc2,
      one_mul, one_smul]
    have hsolve_xyz :
        (A ^ 2 : Rˣ).val • pbwX (pbwY A (pbwZ A u)) =
          pbwY A (pbwX (pbwZ A u)) + ((A ^ 3 : Rˣ).val - (↑A⁻¹ : R)) • pbwZ A (pbwZ A u) := by
      rw [hyx_z]
      abel
    rw [hsolve_xyz]
    abel

private lemma pbw_qCommutator_x_y (A : Rˣ) :
    qCommutator A (pbwX) (pbwY A) = qDiffSq A • pbwZ A := by
  have h := congr_arg ((↑A⁻¹ : R) • ·) (pbwY_mul_pbwX A)
  simp only [smul_sub, smul_smul, a_inv_mul_sq_pbw] at h
  have h2 : (↑A⁻¹ : R) * ((A ^ 3 : Rˣ).val - (↑A⁻¹ : R)) =
      (A ^ 2 : Rˣ).val - (A ^ (-2 : ℤ) : Rˣ).val := by
    rw [mul_sub, ← Units.val_mul, show A⁻¹ * A ^ 3 = A ^ 2 by group, ← sq, val_zpow_neg_two_pbw]
  rw [h2, ← qDiffSq_def] at h
  rw [qCommutator_def]
  have heq : A.val • (pbwX * pbwY A) =
      (↑A⁻¹ : R) • (pbwY A * pbwX) + qDiffSq A • pbwZ A := by
    rw [h]
    abel
  rw [heq]
  abel

private lemma pbw_qCommutator_z_x (A : Rˣ) :
    qCommutator A (pbwZ A) (pbwX) = qDiffSq A • pbwY A := by
  have h := congr_arg (A.val • ·) (pbwZ_mul_pbwX A)
  simp only [smul_add, smul_smul, a_mul_zpow_neg_two_pbw] at h
  have h2 : A.val * (A.val - (A ^ (-3 : ℤ) : Rˣ).val) =
      (A ^ 2 : Rˣ).val - (A ^ (-2 : ℤ) : Rˣ).val := by
    rw [mul_sub, ← Units.val_mul, ← Units.val_mul, (sq A).symm,
      show A * A ^ (-3 : ℤ) = A ^ (-2 : ℤ) by group]
  rw [h2, ← qDiffSq_def] at h
  rw [qCommutator_def, h]
  abel

private lemma pbw_qCommutator_y_z (A : Rˣ) :
    qCommutator A (pbwY A) (pbwZ A) = qDiffSq A • pbwX := by
  have h := congr_arg ((↑A⁻¹ : R) • ·) (pbwZ_mul_pbwY A)
  simp only [smul_sub, smul_smul, a_inv_mul_sq_pbw] at h
  have h2 : (↑A⁻¹ : R) * ((A ^ 3 : Rˣ).val - (↑A⁻¹ : R)) =
      (A ^ 2 : Rˣ).val - (A ^ (-2 : ℤ) : Rˣ).val := by
    rw [mul_sub, ← Units.val_mul, show A⁻¹ * A ^ 3 = A ^ 2 by group, ← sq, val_zpow_neg_two_pbw]
  rw [h2, ← qDiffSq_def] at h
  rw [qCommutator_def]
  have heq : A.val • (pbwY A * pbwZ A) =
      (↑A⁻¹ : R) • (pbwZ A * pbwY A) + qDiffSq A • pbwX := by
    rw [h]
    abel
  rw [heq]
  abel

/-- Left-regular PBW representation
$K_A(\Sigma_{1,1}) \toₐ[R] \mathrm{End}_R(R^{(\mathbb{N}^3)})$. -/
noncomputable def pbwRep (A : Rˣ) :
    PuncturedTorusSkein R A →ₐ[R] Module.End R ((ℕ × ℕ × ℕ) →₀ R) :=
  liftOfTriple A (pbwX) (pbwY A) (pbwZ A)
    (pbw_qCommutator_x_y A) (pbw_qCommutator_z_x A) (pbw_qCommutator_y_z A)

private lemma pbwRep_x (A : Rˣ) : pbwRep (R := R) A (x A) = pbwX := by
  rw [pbwRep, liftOfTriple_x]

private lemma pbwRep_y (A : Rˣ) : pbwRep (R := R) A (y A) = pbwY A := by
  rw [pbwRep, liftOfTriple_y]

private lemma pbwRep_z (A : Rˣ) : pbwRep (R := R) A (z A) = pbwZ A := by
  rw [pbwRep, liftOfTriple_z]

private lemma pbwZ_pow_single (A : Rˣ) (c : ℕ) :
    ((pbwZ A ^ c) (Finsupp.single (0, 0, 0) 1)) = Finsupp.single (0, 0, c) 1 := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pbwZ_single, pbwActAux_true_zero_zero]

private lemma pbwY_pow_single (A : Rˣ) (b c : ℕ) :
    ((pbwY A ^ b) (Finsupp.single (0, 0, c) 1)) = Finsupp.single (0, b, c) 1 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pbwY_single, pbwActAux_false_zero]

private lemma pbwX_pow_single (a b c : ℕ) :
    ((pbwX ^ a) (Finsupp.single (0, b, c) (1 : R))) = Finsupp.single (a, b, c) (1 : R) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pbwX_single]

/-- Action of the PBW representation on `pbwMonomial` evaluated at the vacuum vector `e_{0,0,0}`. -/
@[simp]
theorem pbwRep_pbwMonomial_vacuum (A : Rˣ) (m : ℕ × ℕ × ℕ) :
    pbwRep A (pbwMonomial A m) (Finsupp.single (0, 0, 0) 1) = Finsupp.single m 1 := by
  rcases m with ⟨a, b, c⟩
  rw [pbwMonomial_def, map_mul, map_mul, map_pow, map_pow, map_pow, pbwRep_x, pbwRep_y, pbwRep_z,
    mul_apply_eq_comp, mul_apply_eq_comp, pbwZ_pow_single, pbwY_pow_single, pbwX_pow_single]

variable (R) in
/-- Explicit $R$-linear equivalence identifying `PuncturedTorusSkein R A` with
`((ℕ × ℕ × ℕ) →₀ R)` in the PBW basis $\{x^a y^b z^c\}$. -/
noncomputable def pbwToFinsuppEquiv (A : Rˣ) :
    PuncturedTorusSkein R A ≃ₗ[R] ((ℕ × ℕ × ℕ) →₀ R) :=
  let toFun : PuncturedTorusSkein R A →ₗ[R] ((ℕ × ℕ × ℕ) →₀ R) :=
    (LinearMap.applyₗ (Finsupp.single (0, 0, 0) (1 : R))).comp (pbwRep A).toLinearMap
  let invFun : ((ℕ × ℕ × ℕ) →₀ R) →ₗ[R] PuncturedTorusSkein R A :=
    Finsupp.linearCombination R (pbwMonomial A)
  have hright : ∀ v : (ℕ × ℕ × ℕ) →₀ R, toFun (invFun v) = v := fun v ↦
    Finsupp.induction_linear v (by simp) (fun _ _ ha hb ↦ by simp only [map_add, ha, hb])
      fun m r ↦ by simp [toFun, invFun, Finsupp.smul_single]
  have hleft : ∀ u : PuncturedTorusSkein R A, invFun (toFun u) = u := fun u ↦ by
    have hu : u ∈ Submodule.span R (Set.range (pbwMonomial (R := R) A)) := by
      rw [span_pbwMonomial_eq_top]; trivial
    induction hu using Submodule.span_induction with
    | mem _ hm =>
      rcases hm with ⟨m, rfl⟩
      have h1 : toFun (pbwMonomial A m) = Finsupp.single m 1 := pbwRep_pbwMonomial_vacuum A m
      rw [h1]
      simp [invFun]
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add, map_add, ha, hb]
    | smul c _ _ ha => rw [map_smul, map_smul, ha]
  LinearEquiv.ofLinearMap toFun invFun (LinearMap.ext hright) (LinearMap.ext hleft)

@[simp]
theorem pbwToFinsuppEquiv_pbwMonomial (A : Rˣ) (m : ℕ × ℕ × ℕ) :
    pbwToFinsuppEquiv R A (pbwMonomial A m) = Finsupp.single m 1 :=
  pbwRep_pbwMonomial_vacuum A m

@[simp]
theorem pbwToFinsuppEquiv_symm_single (A : Rˣ) (m : ℕ × ℕ × ℕ) (r : R) :
    (pbwToFinsuppEquiv R A).symm (Finsupp.single m r) = r • pbwMonomial A m := by
  change Finsupp.linearCombination R (pbwMonomial A) (Finsupp.single m r) = _
  simp

variable (R) in
/-- Unconditional PBW $R$-module basis $\{x^a y^b z^c \mid a, b, c \in \mathbb{N}\}$ of
`PuncturedTorusSkein R A` over any commutative ring $R$. -/
noncomputable def pbwBasis (A : Rˣ) : Module.Basis (ℕ × ℕ × ℕ) R (PuncturedTorusSkein R A) :=
  Module.Basis.ofRepr (pbwToFinsuppEquiv R A)

@[simp]
theorem pbwBasis_apply (A : Rˣ) (m : ℕ × ℕ × ℕ) :
    pbwBasis R A m = pbwMonomial A m := by
  rw [pbwBasis]
  simp

@[simp]
theorem pbwBasis_repr_apply (A : Rˣ) (u : PuncturedTorusSkein R A) :
    (pbwBasis R A).repr u = pbwToFinsuppEquiv R A u := by
  rw [pbwBasis]

/-- Membership in `pbwSpan A n` characterized via support of the PBW coordinate representation. -/
theorem mem_pbwSpan_iff (A : Rˣ) (n : ℕ) (u : PuncturedTorusSkein R A) :
    u ∈ pbwSpan A n ↔ ∀ m ∈ ((pbwBasis R A).repr u).support, m.1 + m.2.1 + m.2.2 ≤ n := by
  constructor
  · intro hu
    have hle : pbwSpan (R := R) A n ≤
        { carrier := { v | ∀ m ∈ ((pbwBasis R A).repr v).support, m.1 + m.2.1 + m.2.2 ≤ n }
          zero_mem' := by simp
          add_mem' := fun {u₁ u₂} h₁ h₂ m hm ↦ by
            rw [map_add] at hm
            rcases Finset.mem_union.mp (Finsupp.support_add hm) with hm₁ | hm₂
            exacts [h₁ m hm₁, h₂ m hm₂]
          smul_mem' := fun c {u₁} h₁ m hm ↦ by
            rw [map_smul] at hm
            exact h₁ m (Finsupp.support_smul hm) } := by
      rw [pbwSpan_def, Submodule.span_le]
      rintro _ ⟨a, b, c, hle, rfl⟩ m hm
      change m ∈ ((pbwBasis R A).repr (pbwMonomial A (a, b, c))).support at hm
      rw [pbwBasis_repr_apply, pbwToFinsuppEquiv_pbwMonomial] at hm
      rcases Finset.mem_singleton.mp (Finsupp.support_single_subset hm) with rfl
      exact hle
    exact hle hu
  · intro hu
    rw [← (pbwBasis R A).linearCombination_repr u, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun m hm ↦ ?_
    rw [pbwBasis_apply]
    exact Submodule.smul_mem _ _ (pbwMonomial_mem_pbwSpan (hu m hm))

/-- Over any nontrivial commutative ring $R$, `PuncturedTorusSkein R A` is nontrivial. -/
instance instNontrivial [Nontrivial R] {A : Rˣ} : Nontrivial (PuncturedTorusSkein R A) :=
  ⟨⟨1, 0, fun h ↦ by
    have h0 := congr_arg (fun u ↦ (pbwBasis R A).repr u (0, 0, 0)) h
    rw [← pbwMonomial_zero A, pbwBasis_repr_apply, pbwToFinsuppEquiv_pbwMonomial, map_zero] at h0
    simp at h0⟩⟩

end PBW

end PuncturedTorusSkein

end KnotTheory
