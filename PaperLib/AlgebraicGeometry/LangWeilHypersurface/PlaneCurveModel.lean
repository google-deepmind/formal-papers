module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AffineHypersurface
public import TauCeti.FieldTheory.FunctionField.Place.Basic

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.FieldTheory.AlgebraicClosure
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.FieldTheory.FunctionField.Place.Zeros
import TauCeti.FieldTheory.FunctionField.PlaneCurve.Basic
import TauCeti.FieldTheory.FunctionField.PlaneCurve.ConstantField

/-!
# Projective Closure, Function Field, and Place Centers of Plane Curves

Sets up the projective closure and function-field model of an absolutely irreducible bivariate
polynomial $f \in F[X_0, X_1]$ of total degree $d \ge 2$ over a finite field $F$:

1. **Projective homogenization and count at infinity**: canonical normalized representatives
   (`MvPolynomial.IsNormalizedProj`), degree-$n$ homogeneous evaluation
   (`MvPolynomial.homEvalDeg`, `MvPolynomial.homEval`), the projective zero finset
   (`MvPolynomial.projZeroFinset`), splitting into the affine zeros (count `affineHypersurfaceCard`)
   and at most $d$ points at infinity.
2. **Function field of $f = 0$**: constructs $K = \mathrm{Frac}(F[X_0, X_1]/(f))$, proves that
   both coordinates $x, y \in K$ are transcendental over $F$, and verifies that $K / F$ is an
   algebraic function field with exact constant field $F$.
3. **Centers of places**: defines when a place $P$ of $K / F$ is centered at a normalized
   projective point $a \in \mathbb{P}^2(F)$ (`MvPolynomial.IsPlaceCenterAt`), proves uniqueness of
   centers, proves that centers lie in `projZeroFinset f`, shows every degree-$1$ place has a
   center, and proves that every point of `projZeroFinset f` has a finite nonempty set of places
   centered at it.

## Main declarations

* `MvPolynomial.homEvalDeg`, `MvPolynomial.homEval`, `MvPolynomial.IsNormalizedProj`,
  `MvPolynomial.projZeroFinset`, `MvPolynomial.IsPlaceCenterAt`.
* `MvPolynomial.card_projZeroFinset_eq_add`, `MvPolynomial.card_projZeroFinset_inf_le`,
  `MvPolynomial.curveFunctionField_data`, `MvPolynomial.exists_center_of_degree_eq_one`,
  `MvPolynomial.finite_setOf_isPlaceCenterAt`, `MvPolynomial.exists_place_isPlaceCenterAt`.
-/

@[expose] public section

open scoped IntermediateField Polynomial

namespace MvPolynomial

universe u

/-! ### 1. Projective homogenization and zero count at infinity -/

section ProjectiveClosure

/-- Degree-$n$ homogeneous evaluation $\sum_s c_s v_0^{s_0} v_1^{s_1} v_2^{n - s_0 - s_1}$ of
$p \in R[X_0, X_1]$ at $v \in R^3$. -/
def homEvalDeg {R : Type*} [CommSemiring R] (n : ℕ) (p : MvPolynomial (Fin 2) R)
    (v : Fin 3 → R) : R :=
  ∑ s ∈ p.support, p.coeff s * (v 0 ^ s 0 * v 1 ^ s 1 * v 2 ^ (n - (s 0 + s 1)))

/-- Projective evaluation of $f \in R[X_0, X_1]$ at its own total degree. -/
def homEval {R : Type*} [CommSemiring R] (f : MvPolynomial (Fin 2) R) (v : Fin 3 → R) : R :=
  homEvalDeg f.totalDegree f v

@[simp]
lemma homEvalDeg_zero {R : Type*} [CommSemiring R] (n : ℕ) (v : Fin 3 → R) :
    homEvalDeg n (0 : MvPolynomial (Fin 2) R) v = 0 := by
  simp [homEvalDeg]

lemma homEvalDeg_add {R : Type*} [CommSemiring R] (n : ℕ)
    (p q : MvPolynomial (Fin 2) R) (v : Fin 3 → R) :
    homEvalDeg n (p + q) v = homEvalDeg n p v + homEvalDeg n q v := by
  classical
  unfold homEvalDeg
  calc ∑ s ∈ (p + q).support,
          (p + q).coeff s * (v 0 ^ s 0 * v 1 ^ s 1 * v 2 ^ (n - (s 0 + s 1)))
      = ∑ s ∈ p.support ∪ q.support,
          (p + q).coeff s * (v 0 ^ s 0 * v 1 ^ s 1 * v 2 ^ (n - (s 0 + s 1))) :=
        Finset.sum_subset support_add fun s _ hs ↦ by rw [notMem_support_iff.mp hs, zero_mul]
    _ = ∑ s ∈ p.support ∪ q.support,
          (p.coeff s * (v 0 ^ s 0 * v 1 ^ s 1 * v 2 ^ (n - (s 0 + s 1))) +
            q.coeff s * (v 0 ^ s 0 * v 1 ^ s 1 * v 2 ^ (n - (s 0 + s 1)))) :=
        Finset.sum_congr rfl fun s _ ↦ by simp [add_mul]
    _ = ∑ s ∈ p.support ∪ q.support,
          p.coeff s * (v 0 ^ s 0 * v 1 ^ s 1 * v 2 ^ (n - (s 0 + s 1))) +
        ∑ s ∈ p.support ∪ q.support,
          q.coeff s * (v 0 ^ s 0 * v 1 ^ s 1 * v 2 ^ (n - (s 0 + s 1))) :=
        Finset.sum_add_distrib
    _ = ∑ s ∈ p.support, p.coeff s * (v 0 ^ s 0 * v 1 ^ s 1 * v 2 ^ (n - (s 0 + s 1))) +
        ∑ s ∈ q.support, q.coeff s * (v 0 ^ s 0 * v 1 ^ s 1 * v 2 ^ (n - (s 0 + s 1))) := by
      congr 1
      · exact (Finset.sum_subset Finset.subset_union_left
          fun s _ hs ↦ by rw [notMem_support_iff.mp hs, zero_mul]).symm
      · exact (Finset.sum_subset Finset.subset_union_right
          fun s _ hs ↦ by rw [notMem_support_iff.mp hs, zero_mul]).symm

@[simp]
lemma homEvalDeg_monomial {R : Type*} [CommSemiring R] (n : ℕ)
    (s : Fin 2 →₀ ℕ) (c : R) (v : Fin 3 → R) :
    homEvalDeg n (monomial s c) v = c * (v 0 ^ s 0 * v 1 ^ s 1 * v 2 ^ (n - (s 0 + s 1))) := by
  classical
  unfold homEvalDeg
  by_cases hc : c = 0
  · simp [hc]
  · simp [support_monomial, hc]

lemma homEvalDeg_finset_sum {R ι : Type*} [CommSemiring R] (n : ℕ)
    (t : Finset ι) (g : ι → MvPolynomial (Fin 2) R) (v : Fin 3 → R) :
    homEvalDeg n (∑ i ∈ t, g i) v = ∑ i ∈ t, homEvalDeg n (g i) v := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, homEvalDeg_add, ih, Finset.sum_insert ha]

lemma homEvalDeg_mul {R : Type*} [CommSemiring R] {n₁ n₂ : ℕ}
    {p₁ p₂ : MvPolynomial (Fin 2) R}
    (h₁ : p₁.totalDegree ≤ n₁) (h₂ : p₂.totalDegree ≤ n₂) (v : Fin 3 → R) :
    homEvalDeg (n₁ + n₂) (p₁ * p₂) v = homEvalDeg n₁ p₁ v * homEvalDeg n₂ p₂ v := by
  conv_lhs => rw [p₁.as_sum, p₂.as_sum, Finset.sum_mul]
  rw [homEvalDeg_finset_sum]
  conv_rhs => rw [p₁.as_sum, p₂.as_sum, homEvalDeg_finset_sum, homEvalDeg_finset_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun s₁ hs₁ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, homEvalDeg_finset_sum]
  refine Finset.sum_congr rfl fun s₂ hs₂ ↦ ?_
  rw [monomial_mul_monomial, homEvalDeg_monomial, homEvalDeg_monomial, homEvalDeg_monomial]
  have hd₁ : s₁ 0 + s₁ 1 ≤ n₁ := (add_le_totalDegree_of_mem_support hs₁).trans h₁
  have hd₂ : s₂ 0 + s₂ 1 ≤ n₂ := (add_le_totalDegree_of_mem_support hs₂).trans h₂
  have hexp : n₁ + n₂ - ((s₁ + s₂) 0 + (s₁ + s₂) 1) =
      (n₁ - (s₁ 0 + s₁ 1)) + (n₂ - (s₂ 0 + s₂ 1)) := by
    simp only [add_apply]; omega
  rw [hexp, add_apply, add_apply, pow_add, pow_add, pow_add]
  ring

lemma homEvalDeg_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    (σ : R →+* S) (n : ℕ) (p : MvPolynomial (Fin 2) R) (v : Fin 3 → R) :
    homEvalDeg n (MvPolynomial.map σ p) (fun i ↦ σ (v i)) = σ (homEvalDeg n p v) := by
  conv_lhs => rw [p.as_sum, map_sum, homEvalDeg_finset_sum]
  conv_rhs => rw [p.as_sum, homEvalDeg_finset_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_monomial, homEvalDeg_monomial, homEvalDeg_monomial]
  simp only [map_mul, map_pow]

lemma homEvalDeg_eq_eval {R : Type*} [CommSemiring R] (n : ℕ)
    (p : MvPolynomial (Fin 2) R) (a b : R) :
    homEvalDeg n p ![a, b, 1] = eval ![a, b] p := by
  rw [homEvalDeg, eval_eq']
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp [Fin.prod_univ_two]

lemma homEvalDeg_inf_one {R : Type*} [CommSemiring R] {n : ℕ}
    {p : MvPolynomial (Fin 2) R} (hp : p.totalDegree ≤ n) (c : R) :
    homEvalDeg n p ![c, 1, 0] =
      ∑ s ∈ p.support with s 0 + s 1 = n, p.coeff s * c ^ s 0 := by
  classical
  rw [homEvalDeg, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hd : s 0 + s 1 ≤ n := (add_le_totalDegree_of_mem_support hs).trans hp
  by_cases heq : s 0 + s 1 = n
  · simp [heq]
  · have hpos : n - (s 0 + s 1) ≠ 0 := by omega
    simp [heq, zero_pow hpos]

lemma homEvalDeg_inf_zero {R : Type*} [CommSemiring R] {n : ℕ}
    {p : MvPolynomial (Fin 2) R} (hp : p.totalDegree ≤ n) :
    homEvalDeg n p ![1, 0, 0] = p.coeff (Finsupp.single 0 n) := by
  classical
  rw [homEvalDeg]
  by_cases hmem : Finsupp.single 0 n ∈ p.support
  · rw [Finset.sum_eq_single (Finsupp.single 0 n)]
    · simp
    · intro s hs hne
      have hd : s 0 + s 1 ≤ n := (add_le_totalDegree_of_mem_support hs).trans hp
      by_cases hs1 : s 1 = 0
      · have hpos : n - (s 0 + s 1) ≠ 0 := by
          intro h0
          apply hne
          ext i
          fin_cases i
          · simp; omega
          · simp [hs1]
        simp [zero_pow hpos]
      · simp [zero_pow hs1]
    · intro h; exact (h hmem).elim
  · rw [notMem_support_iff.mp hmem]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hd : s 0 + s 1 ≤ n := (add_le_totalDegree_of_mem_support hs).trans hp
    by_cases hs1 : s 1 = 0
    · have hpos : n - (s 0 + s 1) ≠ 0 := by
        intro h0
        apply hmem
        convert hs using 1
        ext i
        fin_cases i
        · simp; omega
        · simp [hs1]
      simp [zero_pow hpos]
    · simp [zero_pow hs1]

lemma totalDegree_map_eq_of_injective {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    {f : R →+* S} (hf : Function.Injective f) (p : MvPolynomial σ R) :
    (MvPolynomial.map f p).totalDegree = p.totalDegree := by
  have hsupp : (MvPolynomial.map f p).support = p.support := by
    ext s
    rw [mem_support_iff, mem_support_iff, coeff_map, ne_eq, map_eq_zero_iff f hf]
  unfold totalDegree
  rw [hsupp]

/-- Canonical projective representative in $\mathbb{P}^2(F)$: the last nonzero coordinate is $1$. -/
def IsNormalizedProj {F : Type*} [Zero F] [One F] (a : Fin 3 → F) : Prop :=
  a 2 = 1 ∨ (a 2 = 0 ∧ a 1 = 1) ∨ (a 2 = 0 ∧ a 1 = 0 ∧ a 0 = 1)

/-- The finite set of normalized projective $F$-rational points on the projective closure of
$f = 0$. -/
noncomputable def projZeroFinset {F : Type*} [Field F] [Fintype F]
    (f : MvPolynomial (Fin 2) F) : Finset (Fin 3 → F) := by
  classical
  exact Finset.univ.filter fun a ↦ IsNormalizedProj a ∧ homEval f a = 0

@[simp]
theorem mem_projZeroFinset {F : Type*} [Field F] [Fintype F]
    {f : MvPolynomial (Fin 2) F} {a : Fin 3 → F} :
    a ∈ projZeroFinset f ↔ IsNormalizedProj a ∧ homEval f a = 0 := by
  classical
  simp [projZeroFinset]

private lemma card_projZeroFinset_aff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : MvPolynomial (Fin 2) F) :
    ((projZeroFinset f).filter fun a ↦ a 2 = 1).card = affineHypersurfaceCard F f := by
  rw [affineHypersurfaceCard_eq_card_zeroFinset]
  refine Finset.card_bij (fun a _ ↦ ![a 0, a 1]) (fun a ha ↦ ?_)
    (fun a₁ ha₁ a₂ ha₂ h ↦ ?_) (fun b hb ↦ ?_)
  · simp only [Finset.mem_filter, mem_projZeroFinset] at ha
    rw [mem_affineHypersurfaceZeroFinset_iff]
    have ha_eq : a = ![a 0, a 1, 1] := by ext i; fin_cases i <;> simp [ha.2]
    rw [← homEvalDeg_eq_eval f.totalDegree f (a 0) (a 1), ← ha_eq]
    exact ha.1.2
  · simp only [Finset.mem_filter] at ha₁ ha₂
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact ha₁.2.trans ha₂.2.symm
  · rw [mem_affineHypersurfaceZeroFinset_iff] at hb
    refine ⟨![b 0, b 1, 1], ?_, by ext i; fin_cases i <;> simp⟩
    simp only [Finset.mem_filter, mem_projZeroFinset,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, and_true]
    refine ⟨Or.inl rfl, ?_⟩
    rw [homEval, homEvalDeg_eq_eval]
    have hb_eq : ![b 0, b 1] = b := by ext i; fin_cases i <;> simp
    rw [hb_eq]
    exact hb

/-- The projective closure of a nonzero plane curve of degree $d$ has at most $d$ points at
infinity. -/
theorem card_projZeroFinset_inf_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {f : MvPolynomial (Fin 2) F} (hf : f ≠ 0) :
    ((projZeroFinset f).filter fun a ↦ a 2 = 0).card ≤ f.totalDegree := by
  set d := f.totalDegree
  set Cinf := (projZeroFinset f).filter fun a ↦ a 2 = 0
  set Ptop : F[X] :=
    ∑ s ∈ f.support with s 0 + s 1 = d, Polynomial.monomial (s 0) (f.coeff s)
  have hPtop_eval : ∀ c : F, Ptop.eval c = homEval f ![c, 1, 0] := fun c ↦ by
    rw [homEval, homEvalDeg_inf_one le_rfl c]
    change Polynomial.evalRingHom c Ptop = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [Polynomial.eval_monomial]
  have hPtop_coeff : ∀ k : ℕ, Ptop.coeff k =
      if k ≤ d then f.coeff (Finsupp.single 0 k + Finsupp.single 1 (d - k)) else 0 := by
    intro k
    change (Polynomial.lcoeff F k) Ptop = _
    rw [map_sum]
    simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply]
    split_ifs with hk
    · set s₀ : Fin 2 →₀ ℕ := Finsupp.single 0 k + Finsupp.single 1 (d - k)
      by_cases hs₀ : s₀ ∈ f.support
      · rw [Finset.sum_eq_single s₀]
        · simp [s₀]
        · intro s hs hne
          simp only [Finset.mem_filter] at hs
          rw [ite_eq_right_iff]
          intro h0
          exfalso
          apply hne
          ext i
          fin_cases i
          · simp [s₀, h0]
          · simp [s₀]; omega
        · intro hnot
          exfalso
          apply hnot
          simp only [Finset.mem_filter, hs₀, true_and, s₀, add_apply,
            Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add]
          omega
      · rw [notMem_support_iff.mp hs₀]
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        simp only [Finset.mem_filter] at hs
        rw [ite_eq_right_iff]
        intro h0
        exfalso
        apply hs₀
        convert hs.1 using 1
        ext i
        fin_cases i
        · simp [s₀, h0]
        · simp [s₀]; omega
    · refine Finset.sum_eq_zero fun s hs ↦ ?_
      simp only [Finset.mem_filter] at hs
      rw [ite_eq_right_iff]; intro h0; omega
  have hPtop_ne : Ptop ≠ 0 := by
    obtain ⟨s, hs, hsd⟩ := exists_mem_support_add_eq_totalDegree hf
    intro h0
    have hc := congrArg (fun p : F[X] ↦ p.coeff (s 0)) h0
    rw [hPtop_coeff (s 0), ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
      Polynomial.coeff_zero] at hc
    have hseq : Finsupp.single 0 (s 0) + Finsupp.single 1 (d - s 0) = s := by
      ext i; fin_cases i <;> simp; omega
    rw [hseq] at hc
    exact mem_support_iff.mp hs hc
  set Cinf₁ := Cinf.filter fun a ↦ a 1 = 1
  have hCinf₁_le : Cinf₁.card ≤ Ptop.natDegree := by
    have hinj : Cinf₁.card ≤ Ptop.roots.toFinset.card := by
      refine Finset.card_le_card_of_injOn (fun a ↦ a 0) (fun a ha ↦ ?_)
        (fun a₁ ha₁ a₂ ha₂ h ↦ ?_)
      · simp only [Finset.mem_coe, Cinf₁, Cinf, projZeroFinset, Finset.mem_filter,
          Finset.mem_univ, true_and] at ha ⊢
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hPtop_ne, Polynomial.IsRoot.def,
          hPtop_eval]
        have ha_eq : a = ![a 0, 1, 0] := by ext i; fin_cases i <;> simp [ha.1.2, ha.2]
        rw [← ha_eq]
        exact ha.1.1.2
      · simp only [Finset.mem_coe, Cinf₁, Cinf, Finset.mem_filter] at ha₁ ha₂
        ext i
        fin_cases i
        · exact h
        · exact ha₁.2.trans ha₂.2.symm
        · exact ha₁.1.2.trans ha₂.1.2.symm
    exact hinj.trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' Ptop))
  by_cases hpt : (![1, 0, 0] : Fin 3 → F) ∈ Cinf
  · have hcoeff_d : f.coeff (Finsupp.single 0 d) = 0 := by
      simp only [Cinf, projZeroFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hpt
      rw [← homEvalDeg_inf_zero (n := d) le_rfl]
      exact hpt.1.2
    have hdeg_le : Ptop.natDegree ≤ d - 1 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [hPtop_coeff k]
      split_ifs with hkd
      · have hkd_eq : k = d := by omega
        subst hkd_eq
        simp [hcoeff_d]
      · rfl
    have hsub : Cinf ⊆ insert (![1, 0, 0] : Fin 3 → F) Cinf₁ := by
      intro a ha
      simp only [Finset.mem_insert, Cinf₁, Finset.mem_filter]
      have ha' := ha
      simp only [Cinf, projZeroFinset, Finset.mem_filter, Finset.mem_univ, true_and] at ha'
      rcases ha'.1.1 with h2 | ⟨_, h1⟩ | ⟨h2, h1, h0⟩
      · exact absurd (h2.symm.trans ha'.2) one_ne_zero
      · exact Or.inr ⟨ha, h1⟩
      · left
        ext i; fin_cases i <;> simp [h0, h1, h2]
    have hd_pos : 1 ≤ d := by
      by_contra hd0
      have hd_eq : d = 0 := by omega
      have h0 := hcoeff_d
      rw [hd_eq, Finsupp.single_zero] at h0
      obtain ⟨s, hs, hsd⟩ := exists_mem_support_add_eq_totalDegree hf
      have hsd0 : s 0 + s 1 = 0 := hsd.trans hd_eq
      have hs0 : s = 0 := by
        ext i
        fin_cases i
        · change s 0 = 0; omega
        · change s 1 = 0; omega
      exact mem_support_iff.mp hs (hs0 ▸ h0)
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    omega
  · have hdeg_le : Ptop.natDegree ≤ d := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [hPtop_coeff k, ite_eq_right_iff.mpr (fun h ↦ by omega)]
    have hsub : Cinf ⊆ Cinf₁ := by
      intro a ha
      simp only [Cinf₁, Finset.mem_filter]
      refine ⟨ha, ?_⟩
      have ha' := ha
      simp only [Cinf, projZeroFinset, Finset.mem_filter, Finset.mem_univ, true_and] at ha'
      rcases ha'.1.1 with h2 | ⟨_, h1⟩ | ⟨h2, h1, h0⟩
      · exact absurd (h2.symm.trans ha'.2) one_ne_zero
      · exact h1
      · exfalso
        apply hpt
        have ha_eq : a = ![1, 0, 0] := by ext i; fin_cases i <;> simp [h0, h1, h2]
        rwa [← ha_eq]
    exact ((Finset.card_le_card hsub).trans hCinf₁_le).trans hdeg_le

/-- The projective zero count splits into the affine zero count plus the points at infinity. -/
theorem card_projZeroFinset_eq_add {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : MvPolynomial (Fin 2) F) :
    (projZeroFinset f).card =
      affineHypersurfaceCard F f + ((projZeroFinset f).filter fun a ↦ a 2 = 0).card := by
  have hdisj : Disjoint ((projZeroFinset f).filter fun a ↦ a 2 = 1)
      ((projZeroFinset f).filter fun a ↦ a 2 = 0) := by
    rw [Finset.disjoint_filter]
    intro a _ h1 h0
    exact one_ne_zero (h1.symm.trans h0)
  have hunion : ((projZeroFinset f).filter fun a ↦ a 2 = 1) ∪
      ((projZeroFinset f).filter fun a ↦ a 2 = 0) = projZeroFinset f := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
    · intro ha
      have hnorm : IsNormalizedProj a := by
        simp only [projZeroFinset, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact ha.1
      rcases hnorm with h2 | ⟨h2, _⟩ | ⟨h2, _, _⟩
      · exact Or.inl ⟨ha, h2⟩
      · exact Or.inr ⟨ha, h2⟩
      · exact Or.inr ⟨ha, h2⟩
  conv_lhs => rw [← hunion]
  rw [Finset.card_union_of_disjoint hdisj, card_projZeroFinset_aff]

end ProjectiveClosure

/-! ### 2. Function field of an absolutely irreducible plane curve -/

section CurveFunctionField

private lemma not_dvd_aeval_X_zero_of_isAbsolutelyIrreducible {F : Type u} [Field F]
    {f : MvPolynomial (Fin 2) F} (hf : f.IsAbsolutelyIrreducible) (hd : 2 ≤ f.totalDegree)
    {p : F[X]} (hp : p ≠ 0) : ¬ (f ∣ Polynomial.aeval (X 0 : MvPolynomial (Fin 2) F) p) := by
  rintro ⟨g, hfg⟩
  set L := AlgebraicClosure F
  let ι : F →+* L := algebraMap F L
  have hirr : Irreducible (f.map ι) := hf.irreducible_map_algebraicClosure
  have hfgL : f.map ι * g.map ι =
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) (p.map ι) := by
    rw [← map_mul, ← hfg]
    change MvPolynomial.map ι (Polynomial.eval₂ (MvPolynomial.C.comp (RingHom.id F)) (X 0) p) = _
    rw [Polynomial.hom_eval₂, Polynomial.aeval_def, Polynomial.eval₂_map]
    congr 1
    · ext c
      simp [ι]
    · exact map_X ι 0
  set e := Polynomial.Bivariate.equivMvPolynomial L
  have he_aeval : ∀ q : L[X], e.symm (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) q) =
      Polynomial.C q := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, map_mul, map_pow, Algebra.algebraMap_eq_smul_one, smul_eq_C_mul,
        mul_one, Polynomial.Bivariate.equivMvPolynomial_symm_C,
        Polynomial.Bivariate.equivMvPolynomial_symm_X_0, ← map_pow, ← map_mul]
  have hmul : e.symm (f.map ι) * e.symm (g.map ι) = Polynomial.C (p.map ι) := by
    rw [← map_mul, hfgL, he_aeval]
  have hpL : p.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr hp
  have hfL0 : e.symm (f.map ι) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hmul; exact hpL (Polynomial.C_eq_zero.mp hmul.symm)
  have hgL0 : e.symm (g.map ι) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmul; exact hpL (Polynomial.C_eq_zero.mp hmul.symm)
  have hdeg0 : (e.symm (f.map ι)).natDegree = 0 := by
    have hsum := Polynomial.natDegree_mul hfL0 hgL0
    rw [hmul, Polynomial.natDegree_C] at hsum
    omega
  obtain ⟨q, hq⟩ := Polynomial.natDegree_eq_zero.mp hdeg0
  have hq_irr : Irreducible q := by
    have hCq_irr : Irreducible (Polynomial.C q) := by
      rw [hq]
      exact (MulEquiv.irreducible_iff e.symm.toMulEquiv).mpr hirr
    refine ⟨fun hu ↦ hCq_irr.not_isUnit (hu.map Polynomial.C), fun a b hab ↦ ?_⟩
    rcases hCq_irr.isUnit_or_isUnit (by rw [← map_mul, hab] :
        Polynomial.C q = Polynomial.C a * Polynomial.C b) with ha | hb
    · exact Or.inl (Polynomial.isUnit_C.mp ha)
    · exact Or.inr (Polynomial.isUnit_C.mp hb)
  have hq_deg : q.natDegree = 1 :=
    Polynomial.natDegree_eq_of_degree_eq_some (IsAlgClosed.degree_eq_one_of_irreducible L hq_irr)
  have hf_eq : f.map ι = Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) q := by
    apply e.symm.injective
    rw [← hq, he_aeval]
  have htot_eq : (f.map ι).totalDegree = f.totalDegree :=
    totalDegree_map_eq_of_injective ι.injective f
  have htot_le : (f.map ι).totalDegree ≤ 1 := by
    rw [hf_eq, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk ↦ ?_)
    have hk_le : k ≤ 1 := by
      rw [Finset.mem_range, hq_deg] at hk; omega
    calc (C (q.coeff k) * (X 0 : MvPolynomial (Fin 2) L) ^ k).totalDegree
        ≤ (C (q.coeff k)).totalDegree + ((X 0 : MvPolynomial (Fin 2) L) ^ k).totalDegree :=
          totalDegree_mul _ _
      _ ≤ 0 + k * (X 0 : MvPolynomial (Fin 2) L).totalDegree := by
          gcongr
          · simp
          · exact totalDegree_pow _ _
      _ ≤ 1 := by simp [totalDegree_X]; omega
  omega

private lemma not_dvd_aeval_X_one_of_isAbsolutelyIrreducible {F : Type u} [Field F]
    {f : MvPolynomial (Fin 2) F} (hf : f.IsAbsolutelyIrreducible) (hd : 2 ≤ f.totalDegree)
    {p : F[X]} (hp : p ≠ 0) : ¬ (f ∣ Polynomial.aeval (X 1 : MvPolynomial (Fin 2) F) p) := by
  let sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hsw_irr : (rename sw f).IsAbsolutelyIrreducible :=
    isAbsolutelyIrreducible_rename_iff.mpr hf
  have hsw_deg : 2 ≤ (rename sw f).totalDegree := by
    rwa [← renameEquiv_apply (R := F) sw f, totalDegree_renameEquiv]
  intro hdvd
  apply not_dvd_aeval_X_zero_of_isAbsolutelyIrreducible hsw_irr hsw_deg hp
  have hdvd' := map_dvd (rename sw) hdvd
  convert hdvd' using 1
  have hcomm : (rename sw : MvPolynomial (Fin 2) F →ₐ[F] MvPolynomial (Fin 2) F)
      (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) F) p) =
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) F) p := by
    rw [← Polynomial.aeval_algHom_apply, rename_X]
    simp [sw]
  exact hcomm.symm

/-- For an absolutely irreducible bivariate polynomial $f$ of degree $\ge 2$, the fraction field
$K = \mathrm{Frac}(F[X_0, X_1] / (f))$ is an algebraic function field over $F$ with exact constant
field $F$, generated by transcendental coordinates $x = \overline{X_0}$ and $y = \overline{X_1}$
whose relation ideal is $(f)$. -/
theorem curveFunctionField_data {F : Type u} [Field F]
    {f : MvPolynomial (Fin 2) F} (hf : f.IsAbsolutelyIrreducible) (hd : 2 ≤ f.totalDegree)
    [(Ideal.span ({f} : Set (MvPolynomial (Fin 2) F))).IsPrime] :
    let K := FractionRing (MvPolynomial (Fin 2) F ⧸ Ideal.span {f})
    let π : MvPolynomial (Fin 2) F →ₐ[F] K :=
      (IsScalarTower.toAlgHom F (MvPolynomial (Fin 2) F ⧸ Ideal.span {f}) K).comp
        (Ideal.Quotient.mkₐ F (Ideal.span {f}))
    let x : K := π (X 0)
    let y : K := π (X 1)
    (∀ p : MvPolynomial (Fin 2) F, aeval ![x, y] p = π p) ∧
    (RingHom.ker (aeval ![x, y] : MvPolynomial (Fin 2) F →ₐ[F] K).toRingHom = Ideal.span {f}) ∧
    (F⟮x, y⟯ = ⊤) ∧
    Transcendental F x ∧ Transcendental F y ∧
    TauCeti.IsFunctionField F K ∧ IsIntegrallyClosedIn F K := by
  set R := MvPolynomial (Fin 2) F ⧸ Ideal.span ({f} : Set (MvPolynomial (Fin 2) F))
  set K := FractionRing R
  set π : MvPolynomial (Fin 2) F →ₐ[F] K :=
    (IsScalarTower.toAlgHom F R K).comp (Ideal.Quotient.mkₐ F (Ideal.span {f}))
  set x : K := π (X 0)
  set y : K := π (X 1)
  have haeval : ∀ p : MvPolynomial (Fin 2) F, aeval ![x, y] p = π p := by
    intro p
    have heq : (aeval ![x, y] : MvPolynomial (Fin 2) F →ₐ[F] K) = π := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [x, y]
    exact DFunLike.congr_fun heq p
  have hker : RingHom.ker (aeval ![x, y] : MvPolynomial (Fin 2) F →ₐ[F] K).toRingHom =
      Ideal.span {f} := by
    ext p
    rw [RingHom.mem_ker]
    change aeval ![x, y] p = 0 ↔ _
    rw [haeval p]
    change algebraMap R K (Ideal.Quotient.mk (Ideal.span {f}) p) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective R K), Ideal.Quotient.eq_zero_iff_mem]
  have hgen : F⟮x, y⟯ = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    obtain ⟨pa, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨pb, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hmem : ∀ p : MvPolynomial (Fin 2) F, π p ∈ F⟮x, y⟯ := by
      intro p
      rw [← haeval p]
      have hsub : (aeval ![x, y] : MvPolynomial (Fin 2) F →ₐ[F] K).range ≤
          F⟮x, y⟯.toSubalgebra := by
        rw [← Algebra.adjoin_range_eq_range_aeval, Matrix.range_cons_cons_empty,
          Algebra.adjoin_le_iff]
        rintro _ (rfl | rfl)
        · exact IntermediateField.mem_adjoin_pair_left F x y
        · exact IntermediateField.mem_adjoin_pair_right F x y
      exact hsub ⟨p, rfl⟩
    exact div_mem (hmem pa) (hmem pb)
  have hx_tr : Transcendental F x := by
    rintro ⟨p, hp, hpx⟩
    have hmem : Polynomial.aeval (X 0 : MvPolynomial (Fin 2) F) p ∈
        RingHom.ker (aeval ![x, y] : MvPolynomial (Fin 2) F →ₐ[F] K).toRingHom := by
      rw [RingHom.mem_ker]
      change aeval ![x, y] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) F) p) = 0
      have hcomp : aeval ![x, y] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) F) p) =
          Polynomial.aeval x p := by
        rw [← Polynomial.aeval_algHom_apply, aeval_X]
        rfl
      rw [hcomp, hpx]
    rw [hker, Ideal.mem_span_singleton] at hmem
    exact not_dvd_aeval_X_zero_of_isAbsolutelyIrreducible hf hd hp hmem
  have hy_tr : Transcendental F y := by
    rintro ⟨p, hp, hpy⟩
    have hmem : Polynomial.aeval (X 1 : MvPolynomial (Fin 2) F) p ∈
        RingHom.ker (aeval ![x, y] : MvPolynomial (Fin 2) F →ₐ[F] K).toRingHom := by
      rw [RingHom.mem_ker]
      change aeval ![x, y] (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) F) p) = 0
      have hcomp : aeval ![x, y] (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) F) p) =
          Polynomial.aeval y p := by
        rw [← Polynomial.aeval_algHom_apply, aeval_X]
        rfl
      rw [hcomp, hpy]
    rw [hker, Ideal.mem_span_singleton] at hmem
    exact not_dvd_aeval_X_one_of_isAbsolutelyIrreducible hf hd hp hmem
  have hfxy : aeval ![x, y] f = 0 := by
    have : f ∈ RingHom.ker (aeval ![x, y] : MvPolynomial (Fin 2) F →ₐ[F] K).toRingHom := by
      rw [hker]; exact Ideal.subset_span rfl
    exact this
  have hK : TauCeti.IsFunctionField F K :=
    TauCeti.isFunctionField_of_aeval_eq_zero hf.ne_zero hx_tr hgen hfxy
  have hex : IsIntegrallyClosedIn F K := by
    rw [← TauCeti.algebraicClosure_eq_bot_iff_isIntegrallyClosedIn]
    have _ : IsDomain (TensorProduct F K (AlgebraicClosure F)) :=
      TauCeti.isDomain_tensorProduct_of_irreducible_map (AlgebraicClosure F)
        hf.irreducible_map_algebraicClosure hx_tr hgen hfxy
    exact TauCeti.algebraicClosure_eq_bot_of_isDomain_tensorProduct (AlgebraicClosure F)
  exact ⟨haeval, hker, hgen, hx_tr, hy_tr, hK, hex⟩

end CurveFunctionField

/-! ### 3. Centers of places on the projective closure -/

section PlaceCenters

/-- A place $P$ of $K/F$ is centered at the normalized projective point $a \in \mathbb{P}^2(F)$
with respect to the affine coordinates $x, y \in K$. -/
def IsPlaceCenterAt {F K : Type*} [Field F] [Field K] [Algebra F K]
    (x y : K) (P : TauCeti.Place F K) (a : Fin 3 → F) : Prop :=
  (a 2 = 1 ∧ P.valuation (x - algebraMap F K (a 0)) < 1 ∧
      P.valuation (y - algebraMap F K (a 1)) < 1) ∨
    (a 2 = 0 ∧ a 1 = 1 ∧ 1 < P.valuation y ∧
      P.valuation (x / y - algebraMap F K (a 0)) < 1) ∨
    (a 2 = 0 ∧ a 1 = 0 ∧ a 0 = 1 ∧ 1 < P.valuation x ∧ P.valuation (y / x) < 1)

lemma IsPlaceCenterAt.isNormalizedProj {F K : Type*} [Field F] [Field K] [Algebra F K]
    {x y : K} {P : TauCeti.Place F K} {a : Fin 3 → F} (h : IsPlaceCenterAt x y P a) :
    IsNormalizedProj a := by
  rcases h with ⟨h2, _, _⟩ | ⟨h2, h1, _, _⟩ | ⟨h2, h1, h0, _, _⟩
  · exact Or.inl h2
  · exact Or.inr (Or.inl ⟨h2, h1⟩)
  · exact Or.inr (Or.inr ⟨h2, h1, h0⟩)

lemma valuation_sub_lt_one_imp_le_one {F K : Type*} [Field F] [Field K] [Algebra F K]
    {P : TauCeti.Place F K} {z : K} {c : F} (h : P.valuation (z - algebraMap F K c) < 1) :
    P.valuation z ≤ 1 := by
  have hz : z = (z - algebraMap F K c) + algebraMap F K c := by ring
  rw [hz]
  exact (P.valuation.map_add _ _).trans
    (max_le h.le (Valuation.IsTrivialOn.valuation_algebraMap_le_one P.valuation c))

private lemma eq_of_valuation_sub_lt_one {F K : Type*} [Field F] [Field K] [Algebra F K]
    {P : TauCeti.Place F K} {z : K} {c₁ c₂ : F}
    (h₁ : P.valuation (z - algebraMap F K c₁) < 1)
    (h₂ : P.valuation (z - algebraMap F K c₂) < 1) : c₁ = c₂ := by
  by_contra hne
  have hsub : algebraMap F K (c₂ - c₁) =
      (z - algebraMap F K c₁) - (z - algebraMap F K c₂) := by
    rw [map_sub]; ring
  have h1 : P.valuation (algebraMap F K (c₂ - c₁)) = 1 :=
    Valuation.IsTrivialOn.eq_one _ (sub_ne_zero.mpr (Ne.symm hne))
  have hlt : P.valuation (algebraMap F K (c₂ - c₁)) < 1 := by
    rw [hsub]
    exact (P.valuation.map_sub _ _).trans_lt (max_lt h₁ h₂)
  exact lt_irrefl _ (h1 ▸ hlt)

lemma IsPlaceCenterAt.unique {F K : Type*} [Field F] [Field K] [Algebra F K]
    {x y : K} {P : TauCeti.Place F K} {a b : Fin 3 → F}
    (ha : IsPlaceCenterAt x y P a) (hb : IsPlaceCenterAt x y P b) : a = b := by
  have hchart_a : (a 2 = 1 → P.valuation x ≤ 1 ∧ P.valuation y ≤ 1) ∧
      (a 2 = 0 ∧ a 1 = 1 → 1 < P.valuation y ∧ P.valuation x ≤ P.valuation y) ∧
      (a 2 = 0 ∧ a 1 = 0 → 1 < P.valuation x ∧ P.valuation y < P.valuation x) := by
    rcases ha with ⟨h2, hx, hy⟩ | ⟨h2, h1, hy, hxy⟩ | ⟨h2, h1, _, hx, hyx⟩
    · refine ⟨fun _ ↦
        ⟨valuation_sub_lt_one_imp_le_one hx, valuation_sub_lt_one_imp_le_one hy⟩,
        fun h ↦ absurd (h2.symm.trans h.1) one_ne_zero,
        fun h ↦ absurd (h2.symm.trans h.1) one_ne_zero⟩
    · have hxy_le : P.valuation (x / y) ≤ 1 := valuation_sub_lt_one_imp_le_one hxy
      have hx_le : P.valuation x ≤ P.valuation y := by
        rw [map_div₀, div_le_one₀ (zero_lt_one.trans hy)] at hxy_le
        exact hxy_le
      refine ⟨fun h ↦ absurd (h.symm.trans h2) one_ne_zero,
        fun _ ↦ ⟨hy, hx_le⟩, fun h ↦ absurd (h1.symm.trans h.2) one_ne_zero⟩
    · have hy_lt : P.valuation y < P.valuation x := by
        rw [map_div₀, div_lt_one₀ (zero_lt_one.trans hx)] at hyx
        exact hyx
      refine ⟨fun h ↦ absurd (h.symm.trans h2) one_ne_zero,
        fun h ↦ absurd (h.2.symm.trans h1) one_ne_zero, fun _ ↦ ⟨hx, hy_lt⟩⟩
  rcases ha with ⟨ha2, hax, hay⟩ | ⟨ha2, ha1, hay, haxy⟩ | ⟨ha2, ha1, ha0, hax, hayx⟩
  · rcases hb with ⟨hb2, hbx, hby⟩ | ⟨_, _, hby, _⟩ | ⟨_, _, _, hbx, _⟩
    · ext i
      fin_cases i
      · exact eq_of_valuation_sub_lt_one hax hbx
      · exact eq_of_valuation_sub_lt_one hay hby
      · exact ha2.trans hb2.symm
    · exact absurd hby (not_lt_of_ge (valuation_sub_lt_one_imp_le_one hay))
    · exact absurd hbx (not_lt_of_ge (valuation_sub_lt_one_imp_le_one hax))
  · rcases hb with ⟨_, _, hby⟩ | ⟨hb2, hb1, _, hbxy⟩ | ⟨_, _, _, hbx, hbyx⟩
    · exact absurd hay (not_lt_of_ge (valuation_sub_lt_one_imp_le_one hby))
    · ext i
      fin_cases i
      · exact eq_of_valuation_sub_lt_one haxy hbxy
      · exact ha1.trans hb1.symm
      · exact ha2.trans hb2.symm
    · have h1 := (hchart_a.2.1 ⟨ha2, ha1⟩).2
      rw [map_div₀, div_lt_one₀ (zero_lt_one.trans hbx)] at hbyx
      exact absurd (hbyx.trans_le h1) (lt_irrefl _)
  · rcases hb with ⟨_, hbx, _⟩ | ⟨_, _, hby, hbxy⟩ | ⟨hb2, hb1, hb0, _, _⟩
    · exact absurd hax (not_lt_of_ge (valuation_sub_lt_one_imp_le_one hbx))
    · have h1 := (hchart_a.2.2 ⟨ha2, ha1⟩).2
      have hxy_le : P.valuation (x / y) ≤ 1 := valuation_sub_lt_one_imp_le_one hbxy
      rw [map_div₀, div_le_one₀ (zero_lt_one.trans hby)] at hxy_le
      exact absurd (h1.trans_le hxy_le) (lt_irrefl _)
    · ext i
      fin_cases i
      · exact ha0.trans hb0.symm
      · exact ha1.trans hb1.symm
      · exact ha2.trans hb2.symm

lemma residue_eq_algebraMap_of_valuation_sub_lt_one {F K : Type*} [Field F] [Field K]
    [Algebra F K] {P : TauCeti.Place F K} {z : K} (hz : z ∈ P.integers) {c : F}
    (h : P.valuation (z - algebraMap F K c) < 1) :
    IsLocalRing.residue P.integers ⟨z, hz⟩ = algebraMap F P.ResidueField c := by
  have hsub : (⟨z, hz⟩ - algebraMap F P.integers c : P.integers) =
      ⟨z - algebraMap F K c, P.mem_integers_iff.mpr h.le⟩ := by
    ext; simp [TauCeti.Place.coe_algebraMap_constants]
  have hres0 : IsLocalRing.residue P.integers (⟨z, hz⟩ - algebraMap F P.integers c) = 0 := by
    rw [hsub, P.residue_eq_zero_iff_valuation_lt_one]
    exact h
  rw [map_sub, sub_eq_zero] at hres0
  rw [hres0, P.algebraMap_residueField]

lemma IsPlaceCenterAt.homEval_eq_zero {F K : Type*} [Field F] [Field K] [Algebra F K]
    {f : MvPolynomial (Fin 2) F} {x y : K} (hfxy : aeval ![x, y] f = 0)
    {P : TauCeti.Place F K} {a : Fin 3 → F} (ha : IsPlaceCenterAt x y P a) :
    homEval f a = 0 := by
  have hinj : Function.Injective (algebraMap F P.ResidueField) := RingHom.injective _
  apply hinj
  rw [map_zero]
  set d := f.totalDegree
  rcases ha with ⟨h2, hx, hy⟩ | ⟨h2, h1, hy, hxy⟩ | ⟨h2, h1, h0, hx, hyx⟩
  · have hx_int : x ∈ P.integers := P.mem_integers_iff.mpr (valuation_sub_lt_one_imp_le_one hx)
    have hy_int : y ∈ P.integers := P.mem_integers_iff.mpr (valuation_sub_lt_one_imp_le_one hy)
    have hrx := residue_eq_algebraMap_of_valuation_sub_lt_one hx_int hx
    have hry := residue_eq_algebraMap_of_valuation_sub_lt_one hy_int hy
    have hsum : (∑ s ∈ f.support, algebraMap F P.integers (f.coeff s) *
        (⟨x, hx_int⟩ ^ s 0 * ⟨y, hy_int⟩ ^ s 1) : P.integers) = 0 := by
      apply Subtype.ext
      rw [ZeroMemClass.coe_zero, ← hfxy, aeval_fin_two_eq_sum]
      change (P.integers.subtype) (∑ s ∈ f.support, _) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [TauCeti.Place.coe_algebraMap_constants]
    have hres := congrArg (IsLocalRing.residue P.integers) hsum
    simp only [map_sum, map_mul, map_pow, map_zero, ← P.algebraMap_residueField, hrx, hry] at hres
    have ha_eq : a = ![a 0, a 1, 1] := by ext i; fin_cases i <;> simp [h2]
    rw [ha_eq, homEval, homEvalDeg_eq_eval, eval_eq', map_sum]
    convert hres using 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [Fin.prod_univ_two]
  · have hy0 : y ≠ 0 := by rintro rfl; simp at hy
    have hyinv_lt : P.valuation y⁻¹ < 1 := by
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hy
    have hxy_int : x / y ∈ P.integers :=
      P.mem_integers_iff.mpr (valuation_sub_lt_one_imp_le_one hxy)
    have hyinv_int : y⁻¹ ∈ P.integers := P.mem_integers_iff.mpr hyinv_lt.le
    have hrxy := residue_eq_algebraMap_of_valuation_sub_lt_one hxy_int hxy
    have hryinv : IsLocalRing.residue P.integers ⟨y⁻¹, hyinv_int⟩ = 0 :=
      P.residue_eq_zero_iff_valuation_lt_one.mpr hyinv_lt
    have hsum : (∑ s ∈ f.support, algebraMap F P.integers (f.coeff s) *
        (⟨x / y, hxy_int⟩ ^ s 0 *
          ⟨y⁻¹, hyinv_int⟩ ^ (d - (s 0 + s 1))) : P.integers) = 0 := by
      apply Subtype.ext
      rw [ZeroMemClass.coe_zero]
      change (P.integers.subtype) (∑ s ∈ f.support, _) = 0
      rw [map_sum, ← sum_coeff_mul_div_pow_mul_inv_pow_eq_zero hfxy hy0]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [d, TauCeti.Place.coe_algebraMap_constants, mul_assoc]
    have hres := congrArg (IsLocalRing.residue P.integers) hsum
    simp only [map_sum, map_mul, map_pow, map_zero, ← P.algebraMap_residueField,
      hrxy, hryinv] at hres
    have ha_eq : a = ![a 0, 1, 0] := by ext i; fin_cases i <;> simp [h1, h2]
    rw [ha_eq, homEval, homEvalDeg, map_sum]
    convert hres using 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [d]
  · have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    have hxinv_lt : P.valuation x⁻¹ < 1 := by
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hx
    have hyx_int : y / x ∈ P.integers := P.mem_integers_iff.mpr hyx.le
    have hxinv_int : x⁻¹ ∈ P.integers := P.mem_integers_iff.mpr hxinv_lt.le
    have hryx : IsLocalRing.residue P.integers ⟨y / x, hyx_int⟩ = 0 :=
      P.residue_eq_zero_iff_valuation_lt_one.mpr hyx
    have hrxinv : IsLocalRing.residue P.integers ⟨x⁻¹, hxinv_int⟩ = 0 :=
      P.residue_eq_zero_iff_valuation_lt_one.mpr hxinv_lt
    have hsum_K : ∑ s ∈ f.support, algebraMap F K (f.coeff s) *
        ((y / x) ^ s 1 * x⁻¹ ^ (d - (s 0 + s 1))) = 0 := by
      have hmul : x⁻¹ ^ d * aeval ![x, y] f = 0 := by rw [hfxy, mul_zero]
      rw [← hmul, aeval_fin_two_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hd_le : s 0 + s 1 ≤ d := add_le_totalDegree_of_mem_support hs
      have hexp : d = s 0 + s 1 + (d - (s 0 + s 1)) := by omega
      conv_rhs => rw [hexp]
      rw [pow_add, pow_add, div_eq_mul_inv, mul_pow]
      have hcancel : x⁻¹ ^ s 0 * x ^ s 0 = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hx0, one_pow]
      calc algebraMap F K (f.coeff s) * ((y ^ s 1 * x⁻¹ ^ s 1) * x⁻¹ ^ (d - (s 0 + s 1)))
          = algebraMap F K (f.coeff s) * (x⁻¹ ^ s 0 * x ^ s 0) *
              (y ^ s 1 * x⁻¹ ^ s 1 * x⁻¹ ^ (d - (s 0 + s 1))) := by
                rw [hcancel, mul_one]
        _ = x⁻¹ ^ s 0 * x⁻¹ ^ s 1 * x⁻¹ ^ (d - (s 0 + s 1)) *
              (algebraMap F K (f.coeff s) * (x ^ s 0 * y ^ s 1)) := by ring
    have hsum : (∑ s ∈ f.support, algebraMap F P.integers (f.coeff s) *
        (⟨y / x, hyx_int⟩ ^ s 1 *
          ⟨x⁻¹, hxinv_int⟩ ^ (d - (s 0 + s 1))) : P.integers) = 0 := by
      apply Subtype.ext
      rw [ZeroMemClass.coe_zero, ← hsum_K]
      change (P.integers.subtype) (∑ s ∈ f.support, _) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [TauCeti.Place.coe_algebraMap_constants]
    have hres := congrArg (IsLocalRing.residue P.integers) hsum
    simp only [map_sum, map_mul, map_pow, map_zero, ← P.algebraMap_residueField,
      hryx, hrxinv] at hres
    have ha_eq : a = ![1, 0, 0] := by ext i; fin_cases i <;> simp [h0, h1, h2]
    rw [ha_eq, homEval, homEvalDeg, map_sum]
    convert hres using 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [d]

/-- Every degree-$1$ place of $K / F$ has a normalized center in $\mathbb{P}^2(F)$. -/
theorem exists_center_of_degree_eq_one {F K : Type*} [Field F] [Field K] [Algebra F K]
    (x y : K) {P : TauCeti.Place F K} (hP : P.degree = 1) :
    ∃ a : Fin 3 → F, IsPlaceCenterAt x y P a := by
  by_cases hxy : P.valuation x ≤ 1 ∧ P.valuation y ≤ 1
  · obtain ⟨a₀, ha₀⟩ :=
      (P.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hP) x
        (P.mem_integers_iff.mpr hxy.1)
    obtain ⟨a₁, ha₁⟩ :=
      (P.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hP) y
        (P.mem_integers_iff.mpr hxy.2)
    exact ⟨![a₀, a₁, 1], Or.inl ⟨rfl, ha₀, ha₁⟩⟩
  · by_cases hy : 1 < P.valuation y ∧ P.valuation x ≤ P.valuation y
    · have hdiv : P.valuation (x / y) ≤ 1 := by
        rw [map_div₀, div_le_one₀ (zero_lt_one.trans hy.1)]
        exact hy.2
      obtain ⟨a₀, ha₀⟩ :=
        (P.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hP) (x / y)
          (P.mem_integers_iff.mpr hdiv)
      exact ⟨![a₀, 1, 0], Or.inr (Or.inl ⟨rfl, rfl, hy.1, ha₀⟩)⟩
    · have hx : 1 < P.valuation x := by
        by_contra hle
        push Not at hle
        have hyle : P.valuation y ≤ 1 := by
          by_contra hylt
          push Not at hylt
          exact hy ⟨hylt, hle.trans hylt.le⟩
        exact hxy ⟨hle, hyle⟩
      have hy_lt : P.valuation y < P.valuation x := by
        by_contra hle
        push Not at hle
        exact hy ⟨hx.trans_le hle, hle⟩
      have hdiv : P.valuation (y / x) < 1 := by
        rw [map_div₀, div_lt_one₀ (zero_lt_one.trans hx)]
        exact hy_lt
      exact ⟨![1, 0, 0], Or.inr (Or.inr ⟨rfl, rfl, rfl, hx, hdiv⟩)⟩

/-- Only finitely many places of $K / F$ are centered at any given projective point $a$. -/
theorem finite_setOf_isPlaceCenterAt {F K : Type*} [Field F] [Field K] [Algebra F K]
    (hK : TauCeti.IsFunctionField F K) {x y : K}
    (hx : Transcendental F x) (hy : Transcendental F y) (a : Fin 3 → F) :
    {P : TauCeti.Place F K | IsPlaceCenterAt x y P a}.Finite := by
  by_cases ha2 : a 2 = 1
  · have hne : x - algebraMap F K (a 0) ≠ 0 := by
      intro h0
      have : x = algebraMap F K (a 0) := sub_eq_zero.mp h0
      exact hx (this ▸ isAlgebraic_algebraMap (a 0))
    refine (TauCeti.Place.finite_setOf_ord_pos hK (x - algebraMap F K (a 0))).subset fun P hP ↦ ?_
    rcases hP with ⟨_, hlt, _⟩ | ⟨h0, _, _, _⟩ | ⟨h0, _, _, _, _⟩
    · exact (P.valuation_lt_one_iff_ord_pos hne).mp hlt
    · exact absurd (ha2.symm.trans h0) one_ne_zero
    · exact absurd (ha2.symm.trans h0) one_ne_zero
  · by_cases ha1 : a 1 = 1
    · have hy0 : y ≠ 0 := fun h ↦ hy (h ▸ isAlgebraic_zero)
      refine (TauCeti.Place.finite_setOf_ord_pos hK y⁻¹).subset fun P hP ↦ ?_
      rcases hP with ⟨h2, _, _⟩ | ⟨_, _, hlt, _⟩ | ⟨_, h1, _, _, _⟩
      · exact absurd h2 ha2
      · exact (P.valuation_lt_one_iff_ord_pos (inv_ne_zero hy0)).mp
          (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hlt)
      · exact absurd (ha1.symm.trans h1) one_ne_zero
    · have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ isAlgebraic_zero)
      refine (TauCeti.Place.finite_setOf_ord_pos hK x⁻¹).subset fun P hP ↦ ?_
      rcases hP with ⟨h2, _, _⟩ | ⟨_, h1, _, _⟩ | ⟨_, _, _, hlt, _⟩
      · exact absurd h2 ha2
      · exact absurd h1 ha1
      · exact (P.valuation_lt_one_iff_ord_pos (inv_ne_zero hx0)).mp
          (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hlt)

private lemma exists_place_valuation_sub_lt_one_of_ker_le {F K : Type*} [Field F] [Field K]
    [Algebra F K] (hK : TauCeti.IsFunctionField F K) {u v : K} {c₀ c₁ : F}
    (hker_le : ∀ p : MvPolynomial (Fin 2) F, aeval ![u, v] p = 0 → eval ![c₀, c₁] p = 0)
    (hne : u - algebraMap F K c₀ ≠ 0 ∨ v - algebraMap F K c₁ ≠ 0) :
    ∃ P : TauCeti.Place F K,
      P.valuation (u - algebraMap F K c₀) < 1 ∧ P.valuation (v - algebraMap F K c₁) < 1 := by
  let φ : MvPolynomial (Fin 2) F →ₐ[F] K := aeval ![u, v]
  let R : Subring K := φ.range.toSubring
  have hmemR : ∀ p : MvPolynomial (Fin 2) F, φ p ∈ R := fun p ↦ ⟨p, rfl⟩
  have hmem_iff : ∀ r : K, r ∈ R ↔ ∃ p : MvPolynomial (Fin 2) F, φ p = r :=
    fun _ ↦ Iff.rfl
  have hwell : ∀ r : R, ∃ c : F,
      ∀ p : MvPolynomial (Fin 2) F, φ p = r.val → eval ![c₀, c₁] p = c := by
    intro r
    obtain ⟨p, hp⟩ := (hmem_iff r.val).mp r.property
    refine ⟨eval ![c₀, c₁] p, fun q hq ↦ ?_⟩
    have hdiff : φ (q - p) = 0 := by rw [map_sub, hq, hp, sub_self]
    have hev := hker_le (q - p) hdiff
    rw [map_sub, sub_eq_zero] at hev
    exact hev
  let evR : R →+* F :=
    { toFun := fun r ↦ Classical.choose (hwell r)
      map_one' := Classical.choose_spec (hwell 1) 1 (map_one φ) |>.symm.trans (map_one _)
      map_mul' := fun r₁ r₂ ↦ by
        obtain ⟨p₁, hp₁⟩ := (hmem_iff r₁.val).mp r₁.property
        obtain ⟨p₂, hp₂⟩ := (hmem_iff r₂.val).mp r₂.property
        have h1 := Classical.choose_spec (hwell r₁) p₁ hp₁
        have h2 := Classical.choose_spec (hwell r₂) p₂ hp₂
        have h12 := Classical.choose_spec (hwell (r₁ * r₂)) (p₁ * p₂) (by
          change φ (p₁ * p₂) = r₁.val * r₂.val; rw [map_mul, hp₁, hp₂])
        rw [← h12, ← h1, ← h2, map_mul]
      map_zero' := Classical.choose_spec (hwell 0) 0 (map_zero φ) |>.symm.trans (map_zero _)
      map_add' := fun r₁ r₂ ↦ by
        obtain ⟨p₁, hp₁⟩ := (hmem_iff r₁.val).mp r₁.property
        obtain ⟨p₂, hp₂⟩ := (hmem_iff r₂.val).mp r₂.property
        have h1 := Classical.choose_spec (hwell r₁) p₁ hp₁
        have h2 := Classical.choose_spec (hwell r₂) p₂ hp₂
        have h12 := Classical.choose_spec (hwell (r₁ + r₂)) (p₁ + p₂) (by
          change φ (p₁ + p₂) = r₁.val + r₂.val; rw [map_add, hp₁, hp₂])
        rw [← h12, ← h1, ← h2, map_add] }
  have hevR_eq : ∀ p : MvPolynomial (Fin 2) F, evR ⟨φ p, hmemR p⟩ = eval ![c₀, c₁] p :=
    fun p ↦ (Classical.choose_spec (hwell ⟨φ p, hmemR p⟩) p rfl).symm
  let I : Ideal R := RingHom.ker evR
  have hI_top : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ I := htop ▸ Submodule.mem_top
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  have hu_eq : φ (X 0 - C c₀) = u - algebraMap F K c₀ := by simp [φ]
  have hv_eq : φ (X 1 - C c₁) = v - algebraMap F K c₁ := by simp [φ]
  let uR : R := ⟨φ (X 0 - C c₀), hmemR (X 0 - C c₀)⟩
  let vR : R := ⟨φ (X 1 - C c₁), hmemR (X 1 - C c₁)⟩
  have hu_mem : uR ∈ I := by
    rw [RingHom.mem_ker, hevR_eq]; simp
  have hv_mem : vR ∈ I := by
    rw [RingHom.mem_ker, hevR_eq]; simp
  have hI_bot : I ≠ ⊥ := by
    intro hbot
    rcases hne with hu0 | hv0
    · rw [hbot, Submodule.mem_bot] at hu_mem
      exact hu0 (hu_eq.symm.trans (congrArg Subtype.val hu_mem))
    · rw [hbot, Submodule.mem_bot] at hv_mem
      exact hv0 (hv_eq.symm.trans (congrArg Subtype.val hv_mem))
  have hkR : ∀ c : F, algebraMap F K c ∈ R := fun c ↦ ⟨C c, by simp [φ]⟩
  obtain ⟨P, _, hIlt⟩ :=
    TauCeti.Place.exists_forall_mem_integers_and_valuation_lt_one hK hkR hI_top hI_bot
  exact ⟨P, hu_eq ▸ hIlt uR hu_mem, hv_eq ▸ hIlt vR hv_mem⟩

/-- Every normalized projective $F$-rational zero of $f$ is the center of at least one place of
$K / F$. -/
theorem exists_place_isPlaceCenterAt {F K : Type*} [Field F] [Field K] [Algebra F K]
    (hK : TauCeti.IsFunctionField F K) {f : MvPolynomial (Fin 2) F} (hf0 : f ≠ 0)
    {x y : K} (hx : Transcendental F x) (hy : Transcendental F y)
    (hker : RingHom.ker (aeval ![x, y] : MvPolynomial (Fin 2) F →ₐ[F] K).toRingHom =
      Ideal.span {f})
    {a : Fin 3 → F} (hnorm : IsNormalizedProj a) (ha : homEval f a = 0) :
    ∃ P : TauCeti.Place F K, IsPlaceCenterAt x y P a := by
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ isAlgebraic_zero)
  have hy0 : y ≠ 0 := fun h ↦ hy (h ▸ isAlgebraic_zero)
  rcases hnorm with h2 | ⟨h2, h1⟩ | ⟨h2, h1, h0⟩
  · have hker_le : ∀ p : MvPolynomial (Fin 2) F,
        aeval ![x, y] p = 0 → eval ![a 0, a 1] p = 0 := by
      intro p hp
      have hmem : p ∈ Ideal.span {f} := hker ▸ hp
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hmem
      have ha_eq : a = ![a 0, a 1, 1] := by ext i; fin_cases i <;> simp [h2]
      rw [map_mul, ← homEvalDeg_eq_eval f.totalDegree f (a 0) (a 1), ← ha_eq]
      change homEval f a * _ = 0
      rw [ha, zero_mul]
    have hne : x - algebraMap F K (a 0) ≠ 0 := by
      intro h; exact hx ((sub_eq_zero.mp h) ▸ isAlgebraic_algebraMap (a 0))
    obtain ⟨P, hPx, hPy⟩ := exists_place_valuation_sub_lt_one_of_ker_le hK hker_le (Or.inl hne)
    exact ⟨P, Or.inl ⟨h2, hPx, hPy⟩⟩
  · have hker_le : ∀ p : MvPolynomial (Fin 2) F,
        aeval ![x / y, y⁻¹] p = 0 → eval ![a 0, 0] p = 0 := by
      intro p hp
      set m := p.totalDegree
      set pBack : MvPolynomial (Fin 2) F :=
        ∑ t ∈ p.support,
          monomial (Finsupp.single 0 (t 0) + Finsupp.single 1 (m - (t 0 + t 1))) (p.coeff t)
      have hpBack_eval : aeval ![x, y] pBack = y ^ m * aeval ![x / y, y⁻¹] p := by
        dsimp only [pBack]
        rw [map_sum, aeval_fin_two_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have htm : t 0 + t 1 ≤ m := add_le_totalDegree_of_mem_support ht
        rw [aeval_monomial_fin_two]
        simp only [add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add]
        have hexp : m = t 0 + t 1 + (m - (t 0 + t 1)) := by omega
        conv_rhs => rw [hexp]
        rw [pow_add, pow_add, div_eq_mul_inv, mul_pow]
        have hc0 : y ^ t 0 * y⁻¹ ^ t 0 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hy0, one_pow]
        have hc1 : y ^ t 1 * y⁻¹ ^ t 1 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hy0, one_pow]
        calc algebraMap F K (p.coeff t) * (x ^ t 0 * y ^ (m - (t 0 + t 1)))
            = algebraMap F K (p.coeff t) * (y ^ t 0 * y⁻¹ ^ t 0) * (y ^ t 1 * y⁻¹ ^ t 1) *
                (x ^ t 0 * y ^ (m - (t 0 + t 1))) := by rw [hc0, hc1, mul_one, mul_one]
          _ = y ^ t 0 * y ^ t 1 * y ^ (m - (t 0 + t 1)) *
                (algebraMap F K (p.coeff t) * (x ^ t 0 * y⁻¹ ^ t 0 * y⁻¹ ^ t 1)) := by ring
      have hpBack_zero : aeval ![x, y] pBack = 0 := by rw [hpBack_eval, hp, mul_zero]
      have hdvd : f ∣ pBack := Ideal.mem_span_singleton.mp (hker ▸ hpBack_zero)
      have hhom_lhs : homEvalDeg m pBack ![a 0, 1, 0] = eval ![a 0, 0] p := by
        dsimp only [pBack]
        rw [homEvalDeg_finset_sum, eval_eq']
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have htm : t 0 + t 1 ≤ m := add_le_totalDegree_of_mem_support ht
        rw [homEvalDeg_monomial]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add,
          one_pow, mul_one, Fin.prod_univ_two]
        have hsub : m - (t 0 + (m - (t 0 + t 1))) = t 1 := by omega
        rw [hsub]
      rw [← hhom_lhs]
      rcases eq_or_ne pBack 0 with h0' | hne'
      · rw [h0', homEvalDeg_zero]
      · obtain ⟨q, hq⟩ := hdvd
        have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hne' hq
        have hpBack_deg : pBack.totalDegree ≤ m := by
          dsimp only [pBack]
          refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun t ht ↦ ?_)
          have htm : t 0 + t 1 ≤ m := add_le_totalDegree_of_mem_support ht
          refine (totalDegree_monomial_le _ _).trans ?_
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
          simp only [id_eq, add_apply,
            Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add]
          omega
        have hdeg_sum : f.totalDegree + q.totalDegree ≤ m := by
          rw [← totalDegree_mul_of_isDomain hf0 hq0, ← hq]
          exact hpBack_deg
        have hm_eq : f.totalDegree + (m - f.totalDegree) = m := by omega
        have ha_eq : a = ![a 0, 1, 0] := by ext i; fin_cases i <;> simp [h1, h2]
        rw [hq, ← hm_eq, homEvalDeg_mul le_rfl (by omega : q.totalDegree ≤ m - f.totalDegree),
          ← ha_eq]
        change homEval f a * _ = 0
        rw [ha, zero_mul]
    have hne : y⁻¹ - algebraMap F K 0 ≠ 0 := by simp [hy0]
    obtain ⟨P, hPxy, hPyinv⟩ :=
      exists_place_valuation_sub_lt_one_of_ker_le hK hker_le (Or.inr hne)
    rw [map_zero, sub_zero, map_inv₀, inv_lt_one_iff₀] at hPyinv
    have hPy : 1 < P.valuation y := hPyinv.resolve_left (by simp [hy0])
    exact ⟨P, Or.inr (Or.inl ⟨h2, h1, hPy, hPxy⟩)⟩
  · have hker_le : ∀ p : MvPolynomial (Fin 2) F,
        aeval ![x⁻¹, y / x] p = 0 → eval ![0, 0] p = 0 := by
      intro p hp
      set m := p.totalDegree
      set pBack : MvPolynomial (Fin 2) F :=
        ∑ t ∈ p.support,
          monomial (Finsupp.single 0 (m - (t 0 + t 1)) + Finsupp.single 1 (t 1)) (p.coeff t)
      have hpBack_eval : aeval ![x, y] pBack = x ^ m * aeval ![x⁻¹, y / x] p := by
        dsimp only [pBack]
        rw [map_sum, aeval_fin_two_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have htm : t 0 + t 1 ≤ m := add_le_totalDegree_of_mem_support ht
        rw [aeval_monomial_fin_two]
        simp only [add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add]
        have hexp : m = t 0 + t 1 + (m - (t 0 + t 1)) := by omega
        conv_rhs => rw [hexp]
        rw [pow_add, pow_add, div_eq_mul_inv, mul_pow]
        have hc0 : x ^ t 0 * x⁻¹ ^ t 0 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hx0, one_pow]
        have hc1 : x ^ t 1 * x⁻¹ ^ t 1 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hx0, one_pow]
        calc algebraMap F K (p.coeff t) * (x ^ (m - (t 0 + t 1)) * y ^ t 1)
            = algebraMap F K (p.coeff t) * (x ^ t 0 * x⁻¹ ^ t 0) * (x ^ t 1 * x⁻¹ ^ t 1) *
                (x ^ (m - (t 0 + t 1)) * y ^ t 1) := by rw [hc0, hc1, mul_one, mul_one]
          _ = x ^ t 0 * x ^ t 1 * x ^ (m - (t 0 + t 1)) *
                (algebraMap F K (p.coeff t) * (x⁻¹ ^ t 0 * (y ^ t 1 * x⁻¹ ^ t 1))) := by ring
      have hpBack_zero : aeval ![x, y] pBack = 0 := by rw [hpBack_eval, hp, mul_zero]
      have hdvd : f ∣ pBack := Ideal.mem_span_singleton.mp (hker ▸ hpBack_zero)
      have hhom_lhs : homEvalDeg m pBack ![1, 0, 0] = eval ![0, 0] p := by
        dsimp only [pBack]
        rw [homEvalDeg_finset_sum, eval_eq']
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have htm : t 0 + t 1 ≤ m := add_le_totalDegree_of_mem_support ht
        rw [homEvalDeg_monomial]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add,
          one_pow, one_mul, Fin.prod_univ_two]
        have hsub : m - (m - (t 0 + t 1) + t 1) = t 0 := by omega
        rw [hsub, mul_comm (0 ^ t 1)]
      rw [← hhom_lhs]
      rcases eq_or_ne pBack 0 with h0' | hne'
      · rw [h0', homEvalDeg_zero]
      · obtain ⟨q, hq⟩ := hdvd
        have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hne' hq
        have hpBack_deg : pBack.totalDegree ≤ m := by
          dsimp only [pBack]
          refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun t ht ↦ ?_)
          have htm : t 0 + t 1 ≤ m := add_le_totalDegree_of_mem_support ht
          refine (totalDegree_monomial_le _ _).trans ?_
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
          simp only [id_eq, add_apply,
            Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add]
          omega
        have hdeg_sum : f.totalDegree + q.totalDegree ≤ m := by
          rw [← totalDegree_mul_of_isDomain hf0 hq0, ← hq]
          exact hpBack_deg
        have hm_eq : f.totalDegree + (m - f.totalDegree) = m := by omega
        have ha_eq : a = ![1, 0, 0] := by ext i; fin_cases i <;> simp [h0, h1, h2]
        rw [hq, ← hm_eq, homEvalDeg_mul le_rfl (by omega : q.totalDegree ≤ m - f.totalDegree),
          ← ha_eq]
        change homEval f a * _ = 0
        rw [ha, zero_mul]
    have hne : x⁻¹ - algebraMap F K 0 ≠ 0 := by simp [hx0]
    obtain ⟨P, hPxinv, hPyx⟩ :=
      exists_place_valuation_sub_lt_one_of_ker_le hK hker_le (Or.inl hne)
    rw [map_zero, sub_zero, map_inv₀, inv_lt_one_iff₀] at hPxinv
    rw [map_zero, sub_zero] at hPyx
    have hPx : 1 < P.valuation x := hPxinv.resolve_left (by simp [hx0])
    exact ⟨P, Or.inr (Or.inr ⟨h2, h1, h0, hPx, hPyx⟩)⟩

end PlaceCenters

end MvPolynomial
