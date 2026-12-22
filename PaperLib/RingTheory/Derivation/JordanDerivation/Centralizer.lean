module

public import PaperLib.RingTheory.Derivation.JordanDerivation.Defs
public import PaperLib.RingTheory.TwoSidedIdeal.Prime

import Mathlib.Algebra.BigOperators.Fin

/-!
# Zalar's Theorem and Brešar–Zalar Two-Sided Centralizers on Prime Rings

This module develops Zalar's characterization of Jordan left and right centralizers on
`2`-torsion-free associative (possibly non-unital) prime rings and Brešar–Zalar's two-sided
centralizer upgrade for commuting Jordan left centralizers:

1. **McCoy's sandwich criterion and opposite-ring primality**
   (`PaperLib.IsPrimeRing.eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero`,
   `PaperLib.IsPrimeRing.exists_mul_mul_ne_zero`, `PaperLib.IsPrimeRing.mulOpposite`):
   elementwise sandwich elimination `(∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0` on any
   (possibly non-unital) associative prime ring `R`, together with primality of `Rᵐᵒᵖ`.
2. **Zalar's theorem** (`PaperLib.AddMonoidHom.IsJordanLeftCentralizer.map_mul_self_mul`,
   `PaperLib.AddMonoidHom.IsJordanLeftCentralizer.map_mul_mul_add_mul_mul`,
   `PaperLib.AddMonoidHom.IsJordanLeftCentralizer.isLeftCentralizer`,
   `PaperLib.AddMonoidHom.IsJordanRightCentralizer.isRightCentralizer`):
   over any `2`-torsion-free associative (possibly non-unital) prime ring `R`, every additive
   Jordan left centralizer is a left centralizer (`D (a * b) = D a * b`) and every additive
   Jordan right centralizer is a right centralizer (`D (a * b) = a * D b`).
3. **Brešar–Zalar theorem**
   (`PaperLib.AddMonoidHom.IsCommutingJordanLeftCentralizer.isTwoSidedCentralizer`,
   `PaperLib.AddMonoidHom.IsCommutingJordanLeftCentralizer.toCentroidHom`):
   every commuting Jordan left centralizer on a `2`-torsion-free prime ring is a two-sided
   centralizer (centroid endomorphism `CentroidHom R`).
4. **Nontrivial matrix witness and primality-sharpness benchmark**
   (`PaperLib.AddMonoidHom.twoSmulHom`,
   `PaperLib.AddMonoidHom.isCommutingJordanLeftCentralizer_twoSmulHom_matrix_rat`,
   `PaperLib.AddMonoidHom.exteriorNonUnitalSubring`,
   `PaperLib.AddMonoidHom.not_isPrimeRing_exteriorNonUnitalSubring`,
   `PaperLib.AddMonoidHom.exteriorNonUnitalProj`,
   `PaperLib.AddMonoidHom.isCommutingJordanLeftCentralizer_exteriorNonUnitalProj`,
   `PaperLib.AddMonoidHom.not_isLeftCentralizer_exteriorNonUnitalProj`,
   `PaperLib.AddMonoidHom.not_isRightCentralizer_exteriorNonUnitalProj`):
   a nonzero commuting two-sided centralizer on `Matrix (Fin 2) (Fin 2) ℚ` and a
   three-dimensional `2`-torsion-free non-unital subring of `Matrix (Fin 4) (Fin 4) ℚ` with
   nonzero multiplication demonstrating that primality cannot be omitted.

## Main declarations

- `PaperLib.IsPrimeRing.eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero`,
  `PaperLib.IsPrimeRing.exists_mul_mul_ne_zero`, `PaperLib.IsPrimeRing.mulOpposite`
- `PaperLib.AddMonoidHom.IsJordanLeftCentralizer.map_mul_self_mul`,
  `PaperLib.AddMonoidHom.IsJordanLeftCentralizer.map_mul_mul_add_mul_mul`,
  `PaperLib.AddMonoidHom.IsJordanLeftCentralizer.isLeftCentralizer`,
  `PaperLib.AddMonoidHom.IsJordanRightCentralizer.isRightCentralizer`
- `PaperLib.AddMonoidHom.IsCommutingJordanLeftCentralizer.isTwoSidedCentralizer`,
  `PaperLib.AddMonoidHom.IsCommutingJordanLeftCentralizer.toCentroidHom`
- `PaperLib.AddMonoidHom.twoSmulHom`,
  `PaperLib.AddMonoidHom.isCommutingJordanLeftCentralizer_twoSmulHom_matrix_rat`,
  `PaperLib.AddMonoidHom.twoSmulHom_matrix_rat_ne_zero`,
  `PaperLib.AddMonoidHom.exteriorNonUnitalSubring`,
  `PaperLib.AddMonoidHom.not_isPrimeRing_exteriorNonUnitalSubring`,
  `PaperLib.AddMonoidHom.exteriorNonUnitalProj`,
  `PaperLib.AddMonoidHom.isCommutingJordanLeftCentralizer_exteriorNonUnitalProj`,
  `PaperLib.AddMonoidHom.not_isLeftCentralizer_exteriorNonUnitalProj`,
  `PaperLib.AddMonoidHom.not_isRightCentralizer_exteriorNonUnitalProj`

## References

* Sk Aziz, Om Prakash, Arindam Ghosh, *Commuting Jordan derivations over a Ring with
  idempotents*, arXiv:2412.09300 (2024) (source licensed under CC BY 4.0).
-/

public section

open MulOpposite

/-! ### 1. McCoy's elementwise criterion and opposite-ring primality -/

namespace PaperLib.IsPrimeRing

section NonUnitalPrime

variable {R : Type*} [NonUnitalRing R]

private def leftAnnihilatorRightIdeal (b : R) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {x : R | ∀ r : R, x * r * b = 0}
    (fun r ↦ by simp)
    (fun {x y} hx hy r ↦ by rw [add_mul, add_mul, hx r, hy r, add_zero])
    (fun {x} hx r ↦ by rw [neg_mul, neg_mul, hx r, neg_zero])
    (fun {u x} hx r ↦ by rw [mul_assoc u x r, mul_assoc u (x * r) b, hx r, mul_zero])
    (fun {x v} hx r ↦ by rw [mul_assoc x v r, hx (v * r)])

private def rightAnnihilatorLeftIdeal (x : R) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {y : R | ∀ r : R, x * r * y = 0}
    (fun r ↦ by simp)
    (fun {y z} hy hz r ↦ by rw [mul_add, hy r, hz r, add_zero])
    (fun {y} hy r ↦ by rw [mul_neg, hy r, neg_zero])
    (fun {u y} hy r ↦ by rw [← mul_assoc (x * r) u y, mul_assoc x r u]; exact hy (r * u))
    (fun {y v} hy r ↦ by rw [← mul_assoc (x * r) y v, hy r, zero_mul])

/-- **McCoy's sandwich criterion** on an associative (possibly non-unital) prime ring `R`:
if `a * r * b = 0` for every `r : R`, then `a = 0` or `b = 0`. -/
theorem eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero [hP : IsPrimeRing R] {a b : R}
    (hab : ∀ r : R, a * r * b = 0) : a = 0 ∨ b = 0 := by
  have hspanA : TwoSidedIdeal.span ({a} : Set R) ≤ leftAnnihilatorRightIdeal b :=
    TwoSidedIdeal.span_le.mpr
      (Set.singleton_subset_iff.mpr (by simpa [leftAnnihilatorRightIdeal] using hab))
  have hsand : ∀ x ∈ TwoSidedIdeal.span ({a} : Set R),
      ∀ y ∈ TwoSidedIdeal.span ({b} : Set R), ∀ r : R, x * r * y = 0 := by
    intro x hx y hy
    have hxb : ∀ r : R, x * r * b = 0 := by simpa [leftAnnihilatorRightIdeal] using hspanA hx
    have hspanB : TwoSidedIdeal.span ({b} : Set R) ≤ rightAnnihilatorLeftIdeal x :=
      TwoSidedIdeal.span_le.mpr
        (Set.singleton_subset_iff.mpr (by simpa [rightAnnihilatorLeftIdeal] using hxb))
    simpa [rightAnnihilatorLeftIdeal] using hspanB hy
  let K : TwoSidedIdeal R :=
    TwoSidedIdeal.span ({a} : Set R) * TwoSidedIdeal.span ({b} : Set R)
  have hKK : K * K ≤ (⊥ : TwoSidedIdeal R) := by
    refine TwoSidedIdeal.mul_le.mpr fun u hu v hv ↦ ?_
    rw [TwoSidedIdeal.mem_mul_iff_mem_closure] at hu hv
    refine AddSubgroup.closure_induction
      (fun u' hu' ↦ AddSubgroup.closure_induction
        (fun v' hv' ↦ ?_)
        (by rw [mul_zero]; exact (⊥ : TwoSidedIdeal R).zero_mem)
        (fun _ _ _ _ ih1 ih2 ↦ by rw [mul_add]; exact (⊥ : TwoSidedIdeal R).add_mem ih1 ih2)
        (fun _ _ ih ↦ by rw [mul_neg]; exact (⊥ : TwoSidedIdeal R).neg_mem ih) hv)
      (by rw [zero_mul]; exact (⊥ : TwoSidedIdeal R).zero_mem)
      (fun _ _ _ _ ih1 ih2 ↦ by rw [add_mul]; exact (⊥ : TwoSidedIdeal R).add_mem ih1 ih2)
      (fun _ _ ih ↦ by rw [neg_mul]; exact (⊥ : TwoSidedIdeal R).neg_mem ih) hu
    rcases Set.mem_mul.mp hu' with ⟨x₁, hx₁, y₁, hy₁, rfl⟩
    rcases Set.mem_mul.mp hv' with ⟨x₂, hx₂, y₂, hy₂, rfl⟩
    rw [TwoSidedIdeal.mem_bot]
    calc
      (x₁ * y₁) * (x₂ * y₂) = x₁ * (y₁ * x₂) * y₂ := by simp only [mul_assoc]
      _ = 0 := hsand x₁ hx₁ y₂ hy₂ (y₁ * x₂)
  have hKbot : K ≤ (⊥ : TwoSidedIdeal R) :=
    hP.isPrime_bot.isSemiprime.le_of_mul_self_le hKK
  rcases hP.isPrime_bot.le_or_le hKbot with ha | hb
  · left
    exact (TwoSidedIdeal.mem_bot R).mp (ha (TwoSidedIdeal.subset_span rfl))
  · right
    exact (TwoSidedIdeal.mem_bot R).mp (hb (TwoSidedIdeal.subset_span rfl))

/-- In an associative (possibly non-unital) prime ring `R`, if `a ≠ 0` and `b ≠ 0`, there exists
`r : R` with `a * r * b ≠ 0`. -/
theorem exists_mul_mul_ne_zero [IsPrimeRing R] {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ r : R, a * r * b ≠ 0 := by
  by_contra h
  push Not at h
  exact (eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero h).elim ha hb

/-- The opposite ring `Rᵐᵒᵖ` of a (possibly non-unital) associative prime ring `R` is prime. -/
instance mulOpposite [hP : IsPrimeRing R] : IsPrimeRing Rᵐᵒᵖ where
  isPrime_bot := by
    rw [TwoSidedIdeal.isPrime_iff]
    refine ⟨fun htop ↦ ?_, fun {I J} hIJ ↦ ?_⟩
    · have hnt : Nontrivial R := inferInstance
      rcases exists_pair_ne R with ⟨x, y, hxy⟩
      have hx : MulOpposite.op x = (0 : Rᵐᵒᵖ) :=
        (TwoSidedIdeal.mem_bot Rᵐᵒᵖ).mp (htop.symm ▸ TwoSidedIdeal.mem_top _)
      have hy : MulOpposite.op y = (0 : Rᵐᵒᵖ) :=
        (TwoSidedIdeal.mem_bot Rᵐᵒᵖ).mp (htop.symm ▸ TwoSidedIdeal.mem_top _)
      exact hxy (MulOpposite.op_injective (hx.trans hy.symm))
    · by_cases hI : I ≤ ⊥
      · exact Or.inl hI
      · right
        obtain ⟨a, haI, ha0⟩ : ∃ a ∈ I, a ≠ 0 := by
          by_contra! hle
          exact hI fun x hx ↦ (TwoSidedIdeal.mem_bot Rᵐᵒᵖ).mpr (hle x hx)
        intro b hbJ
        rw [TwoSidedIdeal.mem_bot]
        have hba : MulOpposite.unop b = 0 ∨ MulOpposite.unop a = 0 :=
          eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero fun r ↦ by
            have hmul : a * MulOpposite.op r * b ∈ (⊥ : TwoSidedIdeal Rᵐᵒᵖ) :=
              hIJ (TwoSidedIdeal.mul_mem_mul (I.mul_mem_right a (MulOpposite.op r) haI) hbJ)
            have hmul0 := (TwoSidedIdeal.mem_bot Rᵐᵒᵖ).mp hmul
            have hunop := congr_arg MulOpposite.unop hmul0
            simpa [mul_assoc] using hunop
        exact MulOpposite.unop_injective
          (hba.resolve_right fun ha0' ↦ ha0 (MulOpposite.unop_injective ha0'))

end NonUnitalPrime

end PaperLib.IsPrimeRing

/-! ### 2. Zalar's Theorem and Brešar–Zalar Two-Sided Centralizers -/

namespace PaperLib.AddMonoidHom

section ZalarIdentities

variable {R : Type*} [NonUnitalRing R]

private lemma anticommutator_sandwich_eq (x y : R) :
    x * (x * y + y * x) + (x * y + y * x) * x =
      (x * x * y + y * (x * x)) + (2 : ℕ) • (x * y * x) := by
  simp only [mul_add, add_mul, mul_assoc, two_nsmul]
  abel

/-- **Zalar's symmetric triple-product identity**: on a `2`-torsion-free associative (possibly
non-unital) ring `R`, every additive Jordan left centralizer `g` satisfies
`g (x * y * x) = g x * y * x`. -/
theorem IsJordanLeftCentralizer.map_mul_self_mul {g : R →+ R}
    (hg : IsJordanLeftCentralizer g) (h2 : ∀ r : R, (2 : ℕ) • r = 0 → r = 0) (x y : R) :
    g (x * y * x) = g x * y * x := by
  have hlhs : g (x * (x * y + y * x) + (x * y + y * x) * x) =
      g x * x * y + (2 : ℕ) • (g x * y * x) + g y * (x * x) := by
    rw [hg.map_mul_add_mul x (x * y + y * x), hg.map_mul_add_mul x y]
    simp only [mul_add, add_mul, mul_assoc, two_nsmul]
    abel
  have hrhs : g (x * (x * y + y * x) + (x * y + y * x) * x) =
      g x * x * y + g y * (x * x) + (2 : ℕ) • g (x * y * x) := by
    rw [anticommutator_sandwich_eq, map_add, hg.map_mul_add_mul (x * x) y, hg x, map_nsmul,
      mul_assoc]
  refine sub_eq_zero.mp (h2 _ ?_)
  have hdiff :
      (g x * x * y + g y * (x * x) + (2 : ℕ) • g (x * y * x)) -
        (g x * x * y + (2 : ℕ) • (g x * y * x) + g y * (x * x)) = 0 :=
    sub_eq_zero.mpr (hrhs.symm.trans hlhs)
  rw [smul_sub]
  have hrearr :
      (2 : ℕ) • g (x * y * x) - (2 : ℕ) • (g x * y * x) =
        (g x * x * y + g y * (x * x) + (2 : ℕ) • g (x * y * x)) -
          (g x * x * y + (2 : ℕ) • (g x * y * x) + g y * (x * x)) := by
    abel
  exact hrearr.trans hdiff

/-- **Zalar's linearized triple-product identity**: on a `2`-torsion-free associative (possibly
non-unital) ring `R`, every additive Jordan left centralizer `g` satisfies
`g (x * y * z + z * y * x) = g x * y * z + g z * y * x`. -/
theorem IsJordanLeftCentralizer.map_mul_mul_add_mul_mul {g : R →+ R}
    (hg : IsJordanLeftCentralizer g) (h2 : ∀ r : R, (2 : ℕ) • r = 0 → r = 0) (x y z : R) :
    g (x * y * z + z * y * x) = g x * y * z + g z * y * x := by
  have hsum := hg.map_mul_self_mul h2 (x + z) y
  have hexp : (x + z) * y * (x + z) = x * y * x + (x * y * z + z * y * x) + z * y * z := by
    simp only [add_mul, mul_add]
    abel
  rw [hexp, map_add, map_add, hg.map_mul_self_mul h2 x y, hg.map_mul_self_mul h2 z y,
    map_add] at hsum
  have hsub : g (x * y * z + z * y * x) - (g x * y * z + g z * y * x) = 0 := by
    have h0 := sub_eq_zero.mpr hsum
    rw [map_add] at h0 ⊢
    simp only [add_mul, mul_add] at h0
    abel_nf at h0 ⊢
    exact h0
  exact sub_eq_zero.mp hsub

private def leftCentralizerDefect (g : R →+ R) (a b : R) : R := g (a * b) - g a * b

private lemma leftCentralizerDefect_skew {g : R →+ R} (hg : IsJordanLeftCentralizer g)
    (a b : R) : leftCentralizerDefect g b a = -leftCentralizerDefect g a b := by
  have hpol := hg.map_mul_add_mul a b
  rw [map_add] at hpol
  unfold leftCentralizerDefect
  have h0 := sub_eq_zero.mpr hpol
  have h1 : (g (b * a) - g b * a) + (g (a * b) - g a * b) = 0 := by
    abel_nf at h0 ⊢
    exact h0
  exact eq_neg_of_add_eq_zero_left h1

private lemma leftCentralizerDefect_add_left (g : R →+ R) (a c b : R) :
    leftCentralizerDefect g (a + c) b =
      leftCentralizerDefect g a b + leftCentralizerDefect g c b := by
  unfold leftCentralizerDefect
  simp only [add_mul, map_add]
  abel

private lemma leftCentralizerDefect_mul_commutator {g : R →+ R}
    (hg : IsJordanLeftCentralizer g) (h2 : ∀ r : R, (2 : ℕ) • r = 0 → r = 0)
    (a b r : R) : leftCentralizerDefect g a b * r * (a * b - b * a) = 0 := by
  let W : R := a * b * r * (b * a) + b * a * r * (a * b)
  have hW_eq : W = a * (b * r * b) * a + b * (a * r * a) * b := by
    dsimp [W]
    simp only [mul_assoc]
  have h1 : g W = g (a * b) * r * (b * a) + g (b * a) * r * (a * b) :=
    hg.map_mul_mul_add_mul_mul h2 (a * b) r (b * a)
  have h2W : g W = g a * (b * r * b) * a + g b * (a * r * a) * b := by
    rw [hW_eq, map_add, hg.map_mul_self_mul h2 a (b * r * b),
      hg.map_mul_self_mul h2 b (a * r * a)]
  have hdiff :
      leftCentralizerDefect g a b * r * (b * a) +
        leftCentralizerDefect g b a * r * (a * b) = 0 := by
    unfold leftCentralizerDefect
    have h0 := sub_eq_zero.mpr (h1.symm.trans h2W)
    simp only [sub_mul, mul_assoc] at h0 ⊢
    abel_nf at h0 ⊢
    exact h0
  rw [leftCentralizerDefect_skew hg a b] at hdiff
  have hneg : -(leftCentralizerDefect g a b * r * (a * b - b * a)) = 0 := by
    have hrew :
        -(leftCentralizerDefect g a b * r * (a * b - b * a)) =
          leftCentralizerDefect g a b * r * (b * a) +
            (-leftCentralizerDefect g a b) * r * (a * b) := by
      simp only [mul_sub, neg_mul]
      abel
    exact hrew.trans hdiff
  exact neg_eq_zero.mp hneg

private lemma leftCentralizerDefect_decoupled {g : R →+ R}
    (hg : IsJordanLeftCentralizer g) (h2 : ∀ r : R, (2 : ℕ) • r = 0 → r = 0)
    (a b c r s : R) :
    (leftCentralizerDefect g a b * r * leftCentralizerDefect g a b) * s * (c * b - b * c) = 0 := by
  have hlin :=
    leftCentralizerDefect_mul_commutator hg h2 (a + c) b (r * leftCentralizerDefect g a b * s)
  rw [leftCentralizerDefect_add_left] at hlin
  have hexp :
      (leftCentralizerDefect g a b + leftCentralizerDefect g c b) *
          (r * leftCentralizerDefect g a b * s) * ((a + c) * b - b * (a + c)) =
        leftCentralizerDefect g a b * (r * leftCentralizerDefect g a b * s) * (a * b - b * a) +
          (leftCentralizerDefect g a b * r * leftCentralizerDefect g a b) * s * (c * b - b * c) +
          leftCentralizerDefect g c b * r *
            (leftCentralizerDefect g a b * s * (a * b - b * a)) +
          leftCentralizerDefect g c b * (r * leftCentralizerDefect g a b * s) *
            (c * b - b * c) := by
    simp only [add_mul, mul_add, mul_sub, mul_assoc]
    abel
  rw [hexp, leftCentralizerDefect_mul_commutator hg h2 a b _,
    leftCentralizerDefect_mul_commutator hg h2 a b s,
    leftCentralizerDefect_mul_commutator hg h2 c b _] at hlin
  simpa using hlin

private lemma leftCentralizerDefect_eq_zero_of_commute {g : R →+ R}
    (hg : IsJordanLeftCentralizer g) (h2 : ∀ r : R, (2 : ℕ) • r = 0 → r = 0)
    [IsPrimeRing R] (a b : R) (hcomm : ∀ c : R, c * b = b * c) :
    leftCentralizerDefect g a b = 0 := by
  by_cases hb : b = 0
  · subst hb; simp [leftCentralizerDefect]
  · have hcube_eq : b * b * a + a * (b * b) = (2 : ℕ) • (b * a * b) := by
      have hba : b * a = a * b := (hcomm a).symm
      calc
        b * b * a + a * (b * b) = b * (b * a) + (a * b) * b := by simp only [mul_assoc]
        _ = b * (a * b) + (b * a) * b := by rw [hba]
        _ = (2 : ℕ) • (b * a * b) := by simp only [mul_assoc, two_nsmul]
    have hg_cube : g (b * b * a + a * (b * b)) = g b * (b * a) + g a * (b * b) := by
      rw [hg.map_mul_add_mul (b * b) a, hg b, mul_assoc]
    have hg_rhs : g ((2 : ℕ) • (b * a * b)) = (2 : ℕ) • (g b * (a * b)) := by
      rw [map_nsmul, hg.map_mul_self_mul h2 b a, mul_assoc]
    have h1 : g a * (b * b) = g b * (a * b) := by
      rw [hcube_eq, hg_rhs] at hg_cube
      have hba : b * a = a * b := (hcomm a).symm
      rw [hba, two_nsmul] at hg_cube
      exact add_left_cancel hg_cube.symm
    have h2ab : (2 : ℕ) • (g (a * b) * b) = (2 : ℕ) • (g a * b * b) := by
      have hpol := hg.map_mul_add_mul a b
      rw [← hcomm a, ← two_nsmul, map_nsmul] at hpol
      have hmul := congr_arg (· * b) hpol
      simp only [smul_mul_assoc, add_mul, mul_assoc] at hmul
      rw [← h1] at hmul
      simpa [two_nsmul, mul_assoc] using hmul
    have hBb : leftCentralizerDefect g a b * b = 0 := by
      unfold leftCentralizerDefect
      rw [sub_mul]
      exact h2 (g (a * b) * b - g a * b * b) (by rw [nsmul_sub, h2ab, sub_self])
    refine (IsPrimeRing.eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero fun s ↦ ?_).resolve_right hb
    calc
      leftCentralizerDefect g a b * s * b = leftCentralizerDefect g a b * (s * b) := mul_assoc _ _ _
      _ = leftCentralizerDefect g a b * (b * s) := by rw [hcomm s]
      _ = (leftCentralizerDefect g a b * b) * s := (mul_assoc _ _ _).symm
      _ = 0 := by rw [hBb, zero_mul]

/-- **Zalar's theorem (left centralizers)**: over a `2`-torsion-free associative (possibly
non-unital) prime ring `R`, every additive Jordan left centralizer `g` is a left centralizer:
`g (a * b) = g a * b` for all `a, b : R`. -/
theorem IsJordanLeftCentralizer.isLeftCentralizer {g : R →+ R}
    (hg : IsJordanLeftCentralizer g) (h2 : ∀ r : R, (2 : ℕ) • r = 0 → r = 0)
    [IsPrimeRing R] : IsLeftCentralizer g := by
  intro a b
  refine sub_eq_zero.mp ?_
  change leftCentralizerDefect g a b = 0
  by_cases hcomm : ∀ c : R, c * b = b * c
  · exact leftCentralizerDefect_eq_zero_of_commute hg h2 a b hcomm
  · push Not at hcomm
    rcases hcomm with ⟨c, hcb⟩
    have hcb0 : c * b - b * c ≠ 0 := sub_ne_zero.mpr hcb
    have hquad : ∀ r : R, leftCentralizerDefect g a b * r * leftCentralizerDefect g a b = 0 :=
      fun r ↦ (IsPrimeRing.eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero fun s ↦
        leftCentralizerDefect_decoupled hg h2 a b c r s).resolve_right hcb0
    exact (IsPrimeRing.eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero hquad).elim
      (fun h ↦ h) (fun h ↦ h)

/-- **Zalar's theorem (right centralizers)**: over a `2`-torsion-free associative (possibly
non-unital) prime ring `R`, every additive Jordan right centralizer `g` is a right centralizer:
`g (a * b) = a * g b` for all `a, b : R`. -/
theorem IsJordanRightCentralizer.isRightCentralizer {g : R →+ R}
    (hg : IsJordanRightCentralizer g) (h2 : ∀ r : R, (2 : ℕ) • r = 0 → r = 0)
    [IsPrimeRing R] : IsRightCentralizer g := by
  let gOp : Rᵐᵒᵖ →+ Rᵐᵒᵖ :=
    { toFun := fun x ↦ MulOpposite.op (g (MulOpposite.unop x))
      map_zero' := by simp
      map_add' := fun x y ↦ by
        change MulOpposite.op (g (MulOpposite.unop x + MulOpposite.unop y)) =
          MulOpposite.op (g (MulOpposite.unop x)) + MulOpposite.op (g (MulOpposite.unop y))
        rw [map_add, MulOpposite.op_add] }
  have hgOp : IsJordanLeftCentralizer gOp := fun x ↦ by
    change MulOpposite.op (g (MulOpposite.unop x * MulOpposite.unop x)) =
      MulOpposite.op (MulOpposite.unop x * g (MulOpposite.unop x))
    rw [hg (MulOpposite.unop x)]
  have h2Op : ∀ r : Rᵐᵒᵖ, (2 : ℕ) • r = 0 → r = 0 := fun r hr ↦
    MulOpposite.unop_injective (h2 (MulOpposite.unop r) (congr_arg MulOpposite.unop hr))
  have hleft := hgOp.isLeftCentralizer h2Op
  intro a b
  have h := congr_arg MulOpposite.unop (hleft (MulOpposite.op b) (MulOpposite.op a))
  exact h

/-- **Brešar–Zalar theorem**: over a `2`-torsion-free associative (possibly non-unital) prime ring
`R`, every commuting Jordan left centralizer `D` is a two-sided centralizer (`D (a * b) = D a * b`
and `D (a * b) = a * D b` for all `a, b : R`). -/
theorem IsCommutingJordanLeftCentralizer.isTwoSidedCentralizer {D : R →+ R}
    (hD : IsCommutingJordanLeftCentralizer D) (h2 : ∀ r : R, (2 : ℕ) • r = 0 → r = 0)
    [IsPrimeRing R] : IsLeftCentralizer D ∧ IsRightCentralizer D :=
  ⟨hD.isJordanLeftCentralizer.isLeftCentralizer h2,
    hD.isJordanRightCentralizer.isRightCentralizer h2⟩

/-- Bundle a commuting Jordan left centralizer `D` on a `2`-torsion-free associative (possibly
non-unital) prime ring `R` as a centroid endomorphism `CentroidHom R`. -/
def IsCommutingJordanLeftCentralizer.toCentroidHom {D : R →+ R}
    (hD : IsCommutingJordanLeftCentralizer D) (h2 : ∀ r : R, (2 : ℕ) • r = 0 → r = 0)
    [IsPrimeRing R] : CentroidHom R :=
  PaperLib.AddMonoidHom.toCentroidHom D
    (hD.isJordanLeftCentralizer.isLeftCentralizer h2)
    (hD.isJordanRightCentralizer.isRightCentralizer h2)

theorem IsCommutingJordanLeftCentralizer.toCentroidHom_toAddMonoidHom {D : R →+ R}
    (hD : IsCommutingJordanLeftCentralizer D) (h2 : ∀ r : R, (2 : ℕ) • r = 0 → r = 0)
    [IsPrimeRing R] : (hD.toCentroidHom h2 : R →+ R) = D := by rfl

@[simp, grind =] theorem IsCommutingJordanLeftCentralizer.toCentroidHom_apply {D : R →+ R}
    (hD : IsCommutingJordanLeftCentralizer D) (h2 : ∀ r : R, (2 : ℕ) • r = 0 → r = 0)
    [IsPrimeRing R] (x : R) : hD.toCentroidHom h2 x = D x := by rfl

end ZalarIdentities

/-! ### 3. Nontrivial matrix witness and primality-sharpness benchmark -/

section Benchmarks

/-- The doubling additive endomorphism `x ↦ (2 : ℕ) • x` on an additive commutative monoid `R`. -/
def twoSmulHom (R : Type*) [AddCommMonoid R] : R →+ R where
  toFun x := (2 : ℕ) • x
  map_zero' := by simp
  map_add' _ _ := nsmul_add _ _ _

theorem twoSmulHom_def (R : Type*) [AddCommMonoid R] (x : R) :
    twoSmulHom R x = (2 : ℕ) • x := by rfl

@[simp, grind =] theorem twoSmulHom_apply (R : Type*) [AddCommMonoid R] (x : R) :
    twoSmulHom R x = (2 : ℕ) • x := by rfl

/-- `twoSmulHom (Matrix (Fin 2) (Fin 2) ℚ)` is a commuting Jordan left centralizer on the
noncommutative prime ring `Matrix (Fin 2) (Fin 2) ℚ`. -/
theorem isCommutingJordanLeftCentralizer_twoSmulHom_matrix_rat :
    IsCommutingJordanLeftCentralizer (twoSmulHom (Matrix (Fin 2) (Fin 2) ℚ)) := by
  refine ⟨fun X ↦ ?_, fun X ↦ ?_⟩
  · rw [twoSmulHom_apply, twoSmulHom_apply, smul_mul_assoc]
  · rw [commute_iff_eq, twoSmulHom_apply, smul_mul_assoc, mul_smul_comm]

/-- `twoSmulHom (Matrix (Fin 2) (Fin 2) ℚ)` is nonzero. -/
theorem twoSmulHom_matrix_rat_ne_zero :
    twoSmulHom (Matrix (Fin 2) (Fin 2) ℚ) ≠ 0 := by
  intro h
  have h1 := congr_arg (fun f : Matrix (Fin 2) (Fin 2) ℚ →+ Matrix (Fin 2) (Fin 2) ℚ ↦
    f 1 0 0) h
  simp [twoSmulHom_apply] at h1

private noncomputable def exteriorElem (α β γ : ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  α • (Matrix.single 0 1 1 + Matrix.single 2 3 1) +
    β • (Matrix.single 1 3 1 - Matrix.single 0 2 1) +
    γ • Matrix.single 0 3 1

private lemma exteriorElem_mul (α₁ β₁ γ₁ α₂ β₂ γ₂ : ℚ) :
    exteriorElem α₁ β₁ γ₁ * exteriorElem α₂ β₂ γ₂ =
      exteriorElem 0 0 (α₁ * β₂ - β₁ * α₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exteriorElem, Matrix.mul_apply, Fin.sum_univ_four]; ring

/-- Three-dimensional `2`-torsion-free non-unital subring of `Matrix (Fin 4) (Fin 4) ℚ` spanned by
`u₁ = E₀₁ + E₂₃`, `u₂ = E₁₃ - E₀₂`, and `u₃ = E₀₃` (the positive-degree exterior algebra on
`ℚ²`). -/
noncomputable def exteriorNonUnitalSubring : NonUnitalSubring (Matrix (Fin 4) (Fin 4) ℚ) where
  carrier := {M | ∃ α β γ : ℚ,
    M = α • (Matrix.single 0 1 1 + Matrix.single 2 3 1) +
      β • (Matrix.single 1 3 1 - Matrix.single 0 2 1) +
      γ • Matrix.single 0 3 1}
  zero_mem' := ⟨0, 0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨α₁, β₁, γ₁, rfl⟩ ⟨α₂, β₂, γ₂, rfl⟩
    refine ⟨α₁ + α₂, β₁ + β₂, γ₁ + γ₂, ?_⟩
    simp only [add_smul]; abel
  neg_mem' := by
    rintro _ ⟨α, β, γ, rfl⟩
    refine ⟨-α, -β, -γ, ?_⟩
    simp only [neg_smul]; abel
  mul_mem' := by
    rintro _ _ ⟨α₁, β₁, γ₁, rfl⟩ ⟨α₂, β₂, γ₂, rfl⟩
    exact ⟨0, 0, α₁ * β₂ - β₁ * α₂, exteriorElem_mul α₁ β₁ γ₁ α₂ β₂ γ₂⟩

private lemma exteriorElem_mem (α β γ : ℚ) :
    exteriorElem α β γ ∈ exteriorNonUnitalSubring :=
  ⟨α, β, γ, rfl⟩

/-- `exteriorNonUnitalSubring` is not a prime ring: the nonzero central element `E₀₃` satisfies
`E₀₃ * X * E₀₃ = 0` for all `X ∈ exteriorNonUnitalSubring`. -/
theorem not_isPrimeRing_exteriorNonUnitalSubring : ¬ IsPrimeRing exteriorNonUnitalSubring := by
  intro hP
  let u3 : exteriorNonUnitalSubring := ⟨exteriorElem 0 0 1, exteriorElem_mem 0 0 1⟩
  have hu3_ne : u3 ≠ 0 := by
    intro h0
    have hval := congr_arg
      (fun z : exteriorNonUnitalSubring ↦ (z : Matrix (Fin 4) (Fin 4) ℚ) 0 3) h0
    simp [u3, exteriorElem] at hval
  have hsand : ∀ r : exteriorNonUnitalSubring, u3 * r * u3 = 0 := by
    intro r
    rcases r.property with ⟨α, β, γ, hr⟩
    apply Subtype.ext
    have hr' : (r : Matrix (Fin 4) (Fin 4) ℚ) = exteriorElem α β γ := hr
    change exteriorElem 0 0 1 * (r : Matrix (Fin 4) (Fin 4) ℚ) * exteriorElem 0 0 1 = 0
    rw [hr', exteriorElem_mul, exteriorElem_mul]
    simp [exteriorElem]
  exact hu3_ne ((IsPrimeRing.eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero hsand).elim
    (fun h ↦ h) (fun h ↦ h))

/-- Additive projection `M(α, β, γ) ↦ M(0, 0, γ)` onto the top exterior degree inside
`exteriorNonUnitalSubring`. -/
noncomputable def exteriorNonUnitalProj : exteriorNonUnitalSubring →+ exteriorNonUnitalSubring where
  toFun M :=
    ⟨(M : Matrix (Fin 4) (Fin 4) ℚ) 0 3 • Matrix.single 0 3 1,
      by simpa [exteriorElem] using exteriorElem_mem 0 0 ((M : Matrix (Fin 4) (Fin 4) ℚ) 0 3)⟩
  map_zero' := Subtype.ext (by simp)
  map_add' M N := Subtype.ext (by simp [add_smul])

theorem exteriorNonUnitalProj_def (M : exteriorNonUnitalSubring) :
    exteriorNonUnitalProj M =
      ⟨(M : Matrix (Fin 4) (Fin 4) ℚ) 0 3 • Matrix.single 0 3 1,
        by simpa [exteriorElem] using
          exteriorElem_mem 0 0 ((M : Matrix (Fin 4) (Fin 4) ℚ) 0 3)⟩ := by
  rfl

@[simp, grind =] theorem coe_exteriorNonUnitalProj_apply (M : exteriorNonUnitalSubring) :
    (exteriorNonUnitalProj M : Matrix (Fin 4) (Fin 4) ℚ) =
      (M : Matrix (Fin 4) (Fin 4) ℚ) 0 3 • Matrix.single 0 3 1 := by rfl

private lemma exteriorNonUnitalSubring_sq_zero (M : exteriorNonUnitalSubring) : M * M = 0 := by
  rcases M.property with ⟨α, β, γ, hM⟩
  apply Subtype.ext
  have hM' : (M : Matrix (Fin 4) (Fin 4) ℚ) = exteriorElem α β γ := hM
  change (M : Matrix (Fin 4) (Fin 4) ℚ) * (M : Matrix (Fin 4) (Fin 4) ℚ) = 0
  rw [hM', exteriorElem_mul, mul_comm β α, sub_self]
  simp [exteriorElem]

private lemma exteriorNonUnitalProj_mul_eq_zero (M N : exteriorNonUnitalSubring) :
    exteriorNonUnitalProj M * N = 0 ∧ N * exteriorNonUnitalProj M = 0 := by
  rcases N.property with ⟨α, β, γ, hN⟩
  have hN' : (N : Matrix (Fin 4) (Fin 4) ℚ) = exteriorElem α β γ := hN
  have hproj : (exteriorNonUnitalProj M : Matrix (Fin 4) (Fin 4) ℚ) =
      exteriorElem 0 0 ((M : Matrix (Fin 4) (Fin 4) ℚ) 0 3) := by
    simp [coe_exteriorNonUnitalProj_apply, exteriorElem]
  constructor <;> apply Subtype.ext
  · change (exteriorNonUnitalProj M : Matrix (Fin 4) (Fin 4) ℚ) *
      (N : Matrix (Fin 4) (Fin 4) ℚ) = 0
    rw [hproj, hN', exteriorElem_mul]
    simp [exteriorElem]
  · change (N : Matrix (Fin 4) (Fin 4) ℚ) *
      (exteriorNonUnitalProj M : Matrix (Fin 4) (Fin 4) ℚ) = 0
    rw [hproj, hN', exteriorElem_mul]
    simp [exteriorElem]

/-- `exteriorNonUnitalProj` is a commuting Jordan left centralizer on the `2`-torsion-free
non-prime ring `exteriorNonUnitalSubring`. -/
theorem isCommutingJordanLeftCentralizer_exteriorNonUnitalProj :
    IsCommutingJordanLeftCentralizer exteriorNonUnitalProj := by
  refine ⟨fun M ↦ ?_, fun M ↦ ?_⟩
  · rw [exteriorNonUnitalSubring_sq_zero M, map_zero, (exteriorNonUnitalProj_mul_eq_zero M M).1]
  · rw [commute_iff_eq, (exteriorNonUnitalProj_mul_eq_zero M M).1,
      (exteriorNonUnitalProj_mul_eq_zero M M).2]

/-- Sharpness of primality in Zalar's theorem: `exteriorNonUnitalProj` is not a left centralizer
on `exteriorNonUnitalSubring`. -/
theorem not_isLeftCentralizer_exteriorNonUnitalProj :
    ¬ IsLeftCentralizer exteriorNonUnitalProj := by
  intro hL
  let u1 : exteriorNonUnitalSubring := ⟨exteriorElem 1 0 0, exteriorElem_mem 1 0 0⟩
  let u2 : exteriorNonUnitalSubring := ⟨exteriorElem 0 1 0, exteriorElem_mem 0 1 0⟩
  have heq := congr_arg
    (fun z : exteriorNonUnitalSubring ↦ (z : Matrix (Fin 4) (Fin 4) ℚ) 0 3) (hL u1 u2)
  change (exteriorNonUnitalProj (u1 * u2) : Matrix (Fin 4) (Fin 4) ℚ) 0 3 =
    ((exteriorNonUnitalProj u1 : Matrix (Fin 4) (Fin 4) ℚ) * (u2 : Matrix (Fin 4) (Fin 4) ℚ)) 0 3
    at heq
  have hprod : (u1 * u2 : exteriorNonUnitalSubring) =
      ⟨exteriorElem 0 0 1, exteriorElem_mem 0 0 1⟩ :=
    Subtype.ext (by simpa [u1, u2] using exteriorElem_mul 1 0 0 0 1 0)
  have hproj1 : exteriorNonUnitalProj u1 = 0 := by
    apply Subtype.ext
    rw [coe_exteriorNonUnitalProj_apply]
    have hu1_03 : (u1 : Matrix (Fin 4) (Fin 4) ℚ) 0 3 = 0 := by simp [u1, exteriorElem]
    rw [hu1_03, zero_smul]
    rfl
  rw [hprod, coe_exteriorNonUnitalProj_apply, hproj1] at heq
  simp [exteriorElem] at heq

/-- Sharpness of primality in Zalar's theorem: `exteriorNonUnitalProj` is not a right centralizer
on `exteriorNonUnitalSubring`. -/
theorem not_isRightCentralizer_exteriorNonUnitalProj :
    ¬ IsRightCentralizer exteriorNonUnitalProj := by
  intro hR
  let u1 : exteriorNonUnitalSubring := ⟨exteriorElem 1 0 0, exteriorElem_mem 1 0 0⟩
  let u2 : exteriorNonUnitalSubring := ⟨exteriorElem 0 1 0, exteriorElem_mem 0 1 0⟩
  have heq := congr_arg
    (fun z : exteriorNonUnitalSubring ↦ (z : Matrix (Fin 4) (Fin 4) ℚ) 0 3) (hR u1 u2)
  change (exteriorNonUnitalProj (u1 * u2) : Matrix (Fin 4) (Fin 4) ℚ) 0 3 =
    ((u1 : Matrix (Fin 4) (Fin 4) ℚ) * (exteriorNonUnitalProj u2 : Matrix (Fin 4) (Fin 4) ℚ)) 0 3
    at heq
  have hprod : (u1 * u2 : exteriorNonUnitalSubring) =
      ⟨exteriorElem 0 0 1, exteriorElem_mem 0 0 1⟩ :=
    Subtype.ext (by simpa [u1, u2] using exteriorElem_mul 1 0 0 0 1 0)
  have hproj2 : exteriorNonUnitalProj u2 = 0 := by
    apply Subtype.ext
    rw [coe_exteriorNonUnitalProj_apply]
    have hu2_03 : (u2 : Matrix (Fin 4) (Fin 4) ℚ) 0 3 = 0 := by simp [u2, exteriorElem]
    rw [hu2_03, zero_smul]
    rfl
  rw [hprod, coe_exteriorNonUnitalProj_apply, hproj2] at heq
  simp [exteriorElem] at heq

end Benchmarks

end PaperLib.AddMonoidHom
