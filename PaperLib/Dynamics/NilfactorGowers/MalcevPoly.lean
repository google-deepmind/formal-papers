module

public import PaperLib.Dynamics.NilfactorGowers.MalcevGraded

/-!
# Coordinate Malcev Polynomial Sequences and Hall–Petresco Equivalence

Discrete calculus and polynomial-sequence infrastructure in coordinate Malcev form:

* `QuotientGroup.choosePoly`, `QuotientGroup.realFwdDiff`: binomial polynomials and real forward
  differences, with polynomial recovery and binomial basis conversion.
* `QuotientGroup.IsCoordPolySeq`, `QuotientGroup.isCoordPolySeq_iff_iterCoordDeriv`: full
  Hall–Petresco equivalence between weighted polynomial coordinates and iterated coordinate
  discrete derivatives, plus $g(0) = 0$ normalization via `exists_coordPolySeq_zero_origin`.
-/

@[expose] public section

open MeasureTheory Set Filter AddCircle
open scoped Real ENNReal Topology

namespace QuotientGroup

/-! ### Section 4: Discrete Calculus, Coordinate Filtration, and Hall–Petresco Equivalence -/

/-- Binomial polynomial $\binom{X}{k} = \frac{1}{k!} \prod_{j=0}^{k-1} (X - j)$ over
$\mathbb{R}$. -/
noncomputable def choosePoly : ℕ → Polynomial ℝ
  | 0 => 1
  | k + 1 => Polynomial.C (((k + 1 : ℕ) : ℝ)⁻¹) * choosePoly k *
      (Polynomial.X - Polynomial.C (k : ℝ))

@[simp] theorem choosePoly_zero : choosePoly 0 = 1 := rfl

theorem natDegree_choosePoly_le : ∀ k : ℕ, (choosePoly k).natDegree ≤ k
  | 0 => by simp [choosePoly]
  | k + 1 => by
    rw [choosePoly]
    refine (Polynomial.natDegree_mul_le).trans ?_
    have h1 := (Polynomial.natDegree_C_mul_le (((k + 1 : ℕ) : ℝ)⁻¹) (choosePoly k)).trans
      (natDegree_choosePoly_le k)
    have h2 : (Polynomial.X - Polynomial.C (k : ℝ)).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    omega

theorem choosePoly_eval_zero : ∀ k : ℕ, (choosePoly k).eval 0 = if k = 0 then 1 else 0
  | 0 => by simp [choosePoly]
  | 1 => by simp [choosePoly]
  | k + 2 => by
    rw [choosePoly]
    simp [choosePoly_eval_zero (k + 1)]

theorem choosePoly_comp_X_add_one : ∀ k : ℕ,
    (choosePoly (k + 1)).comp (Polynomial.X + 1) - choosePoly (k + 1) = choosePoly k
  | 0 => by
    simp [choosePoly]
  | k + 1 => by
    have ih := choosePoly_comp_X_add_one k
    have hcomp : (choosePoly (k + 1)).comp (Polynomial.X + 1) =
        choosePoly (k + 1) + choosePoly k := eq_add_of_sub_eq' ih
    have hmul : choosePoly k * (Polynomial.X - Polynomial.C (k : ℝ)) =
        Polynomial.C ((k + 1 : ℕ) : ℝ) * choosePoly (k + 1) := by
      have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [choosePoly, ← mul_assoc, ← mul_assoc, ← Polynomial.C_mul,
        mul_inv_cancel₀ hne, Polynomial.C_1, one_mul]
    have hcomp2 : (choosePoly (k + 2)).comp (Polynomial.X + 1) =
        Polynomial.C (((k + 2 : ℕ) : ℝ)⁻¹) * (choosePoly (k + 1) + choosePoly k) *
          (Polynomial.X - Polynomial.C (k : ℝ)) := by
      rw [choosePoly, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp, hcomp,
        Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
      congr 1
      have : Polynomial.C ((k + 1 : ℕ) : ℝ) = Polynomial.C (k : ℝ) + 1 := by
        push_cast; simp [Polynomial.C_add]
      rw [this]; ring
    have hdef2 : choosePoly (k + 2) = Polynomial.C (((k + 2 : ℕ) : ℝ)⁻¹) * choosePoly (k + 1) *
        (Polynomial.X - Polynomial.C ((k + 1 : ℕ) : ℝ)) := rfl
    have hne2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hstep : Polynomial.C (((k + 2 : ℕ) : ℝ)⁻¹) *
        ((choosePoly (k + 1) + choosePoly k) * (Polynomial.X - Polynomial.C (k : ℝ)) -
          choosePoly (k + 1) * (Polynomial.X - Polynomial.C ((k + 1 : ℕ) : ℝ))) =
        choosePoly (k + 1) := by
      have hdiff : (choosePoly (k + 1) + choosePoly k) * (Polynomial.X - Polynomial.C (k : ℝ)) -
          choosePoly (k + 1) * (Polynomial.X - Polynomial.C ((k + 1 : ℕ) : ℝ)) =
          choosePoly (k + 1) * (Polynomial.C ((k + 1 : ℕ) : ℝ) - Polynomial.C (k : ℝ)) +
            choosePoly k * (Polynomial.X - Polynomial.C (k : ℝ)) := by ring
      rw [hdiff, hmul]
      have hsub : Polynomial.C ((k + 1 : ℕ) : ℝ) - Polynomial.C (k : ℝ) = 1 := by
        rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring, Polynomial.C_add,
          Polynomial.C_1]; ring
      rw [hsub, mul_one]
      have hcomb : choosePoly (k + 1) + Polynomial.C ((k + 1 : ℕ) : ℝ) * choosePoly (k + 1) =
          Polynomial.C ((k + 2 : ℕ) : ℝ) * choosePoly (k + 1) := by
        have : Polynomial.C ((k + 2 : ℕ) : ℝ) = 1 + Polynomial.C ((k + 1 : ℕ) : ℝ) := by
          rw [show ((k + 2 : ℕ) : ℝ) = 1 + ((k + 1 : ℕ) : ℝ) by push_cast; ring, Polynomial.C_add,
            Polynomial.C_1]
        rw [this]; ring
      rw [hcomb, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hne2, Polynomial.C_1, one_mul]
    rw [hcomp2, hdef2]; conv_rhs => rw [← hstep]
    ring

theorem choosePoly_eval_int (k : ℕ) (n : ℤ) :
    (choosePoly k).eval (n : ℝ) = ((Ring.choose n k : ℤ) : ℝ) := by
  induction k generalizing n with
  | zero => simp [choosePoly]
  | succ k ih =>
    have hstep (m : ℤ) : (choosePoly (k + 1)).eval ((m + 1 : ℤ) : ℝ) -
        (choosePoly (k + 1)).eval (m : ℝ) = ((Ring.choose m k : ℤ) : ℝ) := by
      have h := congrArg (fun p : Polynomial ℝ ↦ p.eval (m : ℝ)) (choosePoly_comp_X_add_one k)
      rw [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one, ih m] at h
      simpa using h
    have hrstep (m : ℤ) : ((Ring.choose (m + 1) (k + 1) : ℤ) : ℝ) -
        ((Ring.choose m (k + 1) : ℤ) : ℝ) = ((Ring.choose m k : ℤ) : ℝ) := by
      rw [Ring.choose_succ_succ]; push_cast; ring
    induction n using Int.induction_on with
    | zero =>
      simp [choosePoly_eval_zero (k + 1), Ring.choose_zero_succ]
    | succ m hm =>
      have h1 := hstep (m : ℤ); have h2 := hrstep (m : ℤ)
      push_cast at hm h1 h2 ⊢; linarith
    | pred m hm =>
      have h1 := hstep (-(m : ℤ) - 1); have h2 := hrstep (-(m : ℤ) - 1)
      have heq : (-(m : ℤ) - 1) + 1 = -(m : ℤ) := by ring
      rw [heq] at h1 h2
      push_cast at hm h1 h2 ⊢; linarith

/-- Iterated unit forward difference on `ℤ → ℝ`. -/
def realFwdDiff : ℕ → (ℤ → ℝ) → ℤ → ℝ
  | 0, f, n => f n
  | k + 1, f, n => realFwdDiff k f (n + 1) - realFwdDiff k f n

@[simp] theorem realFwdDiff_zero (f : ℤ → ℝ) (n : ℤ) : realFwdDiff 0 f n = f n := rfl

theorem realFwdDiff_succ (k : ℕ) (f : ℤ → ℝ) (n : ℤ) :
    realFwdDiff (k + 1) f n = realFwdDiff k f (n + 1) - realFwdDiff k f n := rfl

theorem realFwdDiff_succ_eq_shift : ∀ (k : ℕ) (g : ℤ → ℝ) (n : ℤ),
    realFwdDiff (k + 1) g n = realFwdDiff k (fun m ↦ g (m + 1) - g m) n
  | 0, _, _ => rfl
  | k + 1, g, n => by
    rw [realFwdDiff_succ (k + 1), realFwdDiff_succ_eq_shift k g (n + 1),
      realFwdDiff_succ_eq_shift k g n, realFwdDiff_succ]

private lemma exists_antidiff_poly : ∀ (s : ℕ) (p : Polynomial ℝ), p.natDegree ≤ s →
    ∃ P : Polynomial ℝ, P.natDegree ≤ s + 1 ∧ P.comp (Polynomial.X + 1) - P = p := by
  intro s
  induction s with
  | zero =>
    intro p hp
    refine ⟨Polynomial.C (p.coeff 0) * Polynomial.X, ?_, ?_⟩
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · have hp_eq : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
      conv_rhs => rw [hp_eq]
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]; ring
  | succ s ih =>
    intro p hp
    let a : ℝ := ((s + 1).factorial : ℝ) * p.coeff (s + 1)
    let q : Polynomial ℝ := p - Polynomial.C a * choosePoly (s + 1)
    have hlead : ∀ k : ℕ, (choosePoly k).coeff k = ((k.factorial : ℝ)⁻¹) := by
      intro k
      induction k with
      | zero => simp [choosePoly]
      | succ k ihk =>
        rw [choosePoly]
        have hdeg : (Polynomial.C (((k + 1 : ℕ) : ℝ)⁻¹) * choosePoly k).natDegree ≤ k :=
          (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_choosePoly_le k)
        have h1 : (Polynomial.C (((k + 1 : ℕ) : ℝ)⁻¹) * choosePoly k *
            (Polynomial.X - Polynomial.C (k : ℝ))).coeff (k + 1) =
            (Polynomial.C (((k + 1 : ℕ) : ℝ)⁻¹) * choosePoly k).coeff k := by
          rw [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : _ < k + 1), zero_mul, sub_zero]
        rw [h1, Polynomial.coeff_C_mul, ihk, Nat.factorial_succ, Nat.cast_mul, mul_inv]
    have hq_deg : q.natDegree ≤ s := by
      rw [Polynomial.natDegree_le_iff_degree_le, Polynomial.degree_le_iff_coeff_zero]
      intro m hm
      have hgt : s < m := WithBot.coe_lt_coe.mp hm
      dsimp only [q]
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | hgt2
      · rw [hlead (s + 1)]
        have hne : ((s + 1).factorial : ℝ) ≠ 0 := by positivity
        dsimp only [a]; field_simp [hne]; ring
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < m),
          Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (natDegree_choosePoly_le (s + 1)) hgt2), mul_zero, sub_zero]
    obtain ⟨Q, hQ_deg, hQ_eq⟩ := ih q hq_deg
    refine ⟨Q + Polynomial.C a * choosePoly (s + 2), ?_, ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by omega) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_choosePoly_le (s + 2))
    · rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp]
      have hsub : (Q.comp (Polynomial.X + 1) +
          Polynomial.C a * (choosePoly (s + 2)).comp (Polynomial.X + 1)) -
          (Q + Polynomial.C a * choosePoly (s + 2)) =
          (Q.comp (Polynomial.X + 1) - Q) +
            Polynomial.C a * ((choosePoly (s + 2)).comp (Polynomial.X + 1) - choosePoly (s + 2)) :=
        by ring
      rw [hsub, hQ_eq, choosePoly_comp_X_add_one (s + 1)]
      dsimp only [q]; ring

/-- Discrete calculus: if the $(s+1)$-st forward difference of $f : \mathbb{Z} \to \mathbb{R}$
vanishes identically, then $f$ is given by a real polynomial of degree at most $s$. -/
theorem exists_poly_of_realFwdDiff_eq_zero : ∀ (s : ℕ) (f : ℤ → ℝ),
    (∀ n : ℤ, realFwdDiff (s + 1) f n = 0) →
    ∃ P : Polynomial ℝ, P.natDegree ≤ s ∧ ∀ n : ℤ, f n = P.eval (n : ℝ) := by
  intro s
  induction s with
  | zero =>
    intro f hf
    refine ⟨Polynomial.C (f 0), by simp, fun n ↦ ?_⟩
    rw [Polynomial.eval_C]
    induction n using Int.induction_on with
    | zero => rfl
    | succ m hm =>
      have h := hf (m : ℤ); simp only [realFwdDiff] at h; linarith
    | pred m hm =>
      have h := hf (-(m : ℤ) - 1); simp only [realFwdDiff] at h
      have heq : (-(m : ℤ) - 1) + 1 = -(m : ℤ) := by ring
      rw [heq] at h; linarith
  | succ s ih =>
    intro f hf
    have hf' : ∀ n : ℤ, realFwdDiff (s + 1) (fun m ↦ f (m + 1) - f m) n = 0 := fun n ↦ by
      rw [← realFwdDiff_succ_eq_shift (s + 1) f n]; exact hf n
    obtain ⟨Q, hQ_deg, hQ_eval⟩ := ih (fun m ↦ f (m + 1) - f m) hf'
    obtain ⟨P, hP_deg, hP_eq⟩ := exists_antidiff_poly s Q hQ_deg
    let h : ℤ → ℝ := fun n ↦ f n - P.eval (n : ℝ)
    have hh1 : ∀ n : ℤ, realFwdDiff 1 h n = 0 := fun n ↦ by
      simp only [realFwdDiff, h]
      have h1 := congrArg (fun p : Polynomial ℝ ↦ p.eval (n : ℝ)) hP_eq
      rw [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one, ← hQ_eval n] at h1
      push_cast; linarith
    have hh_const : ∀ n : ℤ, h n = h 0 := fun n ↦ by
      induction n using Int.induction_on with
      | zero => rfl
      | succ m hm => have := hh1 (m : ℤ); simp only [realFwdDiff] at this; linarith
      | pred m hm =>
        have := hh1 (-(m : ℤ) - 1); simp only [realFwdDiff] at this
        have heq : (-(m : ℤ) - 1) + 1 = -(m : ℤ) := by ring
        rw [heq] at this; linarith
    refine ⟨P + Polynomial.C (h 0),
      (Polynomial.natDegree_add_le _ _).trans (max_le hP_deg (by simp)), fun n ↦ ?_⟩
    rw [Polynomial.eval_add, Polynomial.eval_C]
    have := hh_const n; dsimp only [h] at this; linarith

/-- Every real polynomial of degree $\le s$ admits an exact binomial expansion on $\mathbb{Z}$. -/
theorem exists_binom_coeffs_of_natDegree_le {s : ℕ} {P : Polynomial ℝ} (hP : P.natDegree ≤ s) :
    ∃ a : ℕ → ℝ, ∀ n : ℤ,
      P.eval (n : ℝ) = ∑ j ∈ Finset.range (s + 1), ((Ring.choose n j : ℤ) : ℝ) * a j := by
  have hex : ∀ k : ℕ, ∀ p : Polynomial ℝ, p.natDegree ≤ k →
      ∃ a : ℕ → ℝ, p = ∑ j ∈ Finset.range (k + 1), Polynomial.C (a j) * choosePoly j := by
    intro k
    induction k with
    | zero =>
      intro p hp
      refine ⟨fun _ ↦ p.coeff 0, ?_⟩
      rw [Finset.sum_range_one, choosePoly_zero, mul_one]
      exact Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    | succ k ih =>
      intro p hp
      have hlead : ∀ m : ℕ, (choosePoly m).coeff m = ((m.factorial : ℝ)⁻¹) := by
        intro m
        induction m with
        | zero => simp [choosePoly]
        | succ m ihm =>
          rw [choosePoly]
          have h1 : (Polynomial.C (((m + 1 : ℕ) : ℝ)⁻¹) * choosePoly m *
              (Polynomial.X - Polynomial.C (m : ℝ))).coeff (m + 1) =
              (Polynomial.C (((m + 1 : ℕ) : ℝ)⁻¹) * choosePoly m).coeff m := by
            have hdeg := (Polynomial.natDegree_C_mul_le (((m + 1 : ℕ) : ℝ)⁻¹) (choosePoly m)).trans
              (natDegree_choosePoly_le m)
            rw [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : _ < m + 1), zero_mul, sub_zero]
          rw [h1, Polynomial.coeff_C_mul, ihm, Nat.factorial_succ, Nat.cast_mul, mul_inv]
      let cTop : ℝ := ((k + 1).factorial : ℝ) * p.coeff (k + 1)
      let q : Polynomial ℝ := p - Polynomial.C cTop * choosePoly (k + 1)
      have hq_deg : q.natDegree ≤ k := by
        rw [Polynomial.natDegree_le_iff_degree_le, Polynomial.degree_le_iff_coeff_zero]
        intro m hm
        have hgt : k < m := WithBot.coe_lt_coe.mp hm
        dsimp only [q]
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | hgt2
        · rw [hlead (k + 1)]
          have hne : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
          dsimp only [cTop]; field_simp [hne]; ring
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < m),
            Polynomial.coeff_eq_zero_of_natDegree_lt
              (lt_of_le_of_lt (natDegree_choosePoly_le (k + 1)) hgt2), mul_zero, sub_zero]
      obtain ⟨a, ha⟩ := ih q hq_deg
      refine ⟨fun j ↦ if j = k + 1 then cTop else a j, ?_⟩
      rw [Finset.sum_range_succ]
      dsimp only
      simp only [↓reduceIte]
      have hsum_eq : ∑ j ∈ Finset.range (k + 1),
          Polynomial.C (if j = k + 1 then cTop else a j) * choosePoly j = q := by
        rw [ha]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : j ≠ k + 1 := ne_of_lt (Finset.mem_range.mp hj)
        simp [hne]
      rw [hsum_eq]; dsimp only [q]; ring
  obtain ⟨a, ha⟩ := hex s P hP
  refine ⟨a, fun n ↦ ?_⟩
  rw [ha, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    choosePoly_eval_int]
  ring

theorem exists_poly_of_binom_coeffs (s : ℕ) (a : ℕ → ℝ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ s ∧ ∀ n : ℤ,
      P.eval (n : ℝ) = ∑ j ∈ Finset.range (s + 1), ((Ring.choose n j : ℤ) : ℝ) * a j := by
  refine ⟨∑ j ∈ Finset.range (s + 1), Polynomial.C (a j) * choosePoly j, ?_, fun n ↦ ?_⟩
  · refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((natDegree_choosePoly_le j).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  · rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      choosePoly_eval_int]
    ring

/-- Coordinate discrete multiplicative derivative $(\partial_h g)(n) = g(n+h) \cdot g(n)^{-1}$
in second-kind Malcev coordinates. -/
noncomputable def coordDeriv {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ)
    (h : ℤ) (g : ℤ → Fin d → ℝ) (n : ℤ) : Fin d → ℝ :=
  malcevMul c (g (n + h)) (malcevInv c (g n))

@[simp] theorem coordDeriv_apply {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ)
    (h : ℤ) (g : ℤ → Fin d → ℝ) (n : ℤ) :
    coordDeriv c h g n = malcevMul c (g (n + h)) (malcevInv c (g n)) := rfl

/-- Iterated coordinate discrete multiplicative derivative along a step list `hs`. -/
noncomputable def iterCoordDeriv {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ) :
    List ℤ → (ℤ → Fin d → ℝ) → ℤ → Fin d → ℝ
  | [], g => g
  | h :: hs, g => iterCoordDeriv c hs (coordDeriv c h g)

@[simp] theorem iterCoordDeriv_nil {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ)
    (g : ℤ → Fin d → ℝ) : iterCoordDeriv c [] g = g := rfl

@[simp] theorem iterCoordDeriv_cons {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ)
    (h : ℤ) (hs : List ℤ) (g : ℤ → Fin d → ℝ) :
    iterCoordDeriv c (h :: hs) g = iterCoordDeriv c hs (coordDeriv c h g) := rfl

private lemma aeval_real_eq_eval (a : ℝ) (p : Polynomial ℝ) :
    Polynomial.aeval a p = p.eval a := by
  rw [Polynomial.aeval_def, Algebra.algebraMap_self]; rfl

/-- Polynomial sequence in second-kind Malcev coordinates with coordinate degrees `deg`. -/
def IsCoordPolySeq {d : ℕ} (deg : Fin d → ℕ) (_c : Fin d → Fin d → Fin d → ℝ)
    (g : ℤ → Fin d → ℝ) : Prop :=
  ∃ P : Fin d → Polynomial ℝ, HasWeightedDeg deg 0 P ∧ ∀ n : ℤ, g n = fun r ↦ (P r).eval (n : ℝ)

theorem isCoordPolySeq_const {d : ℕ} (deg : Fin d → ℕ) (c : Fin d → Fin d → Fin d → ℝ)
    (a : Fin d → ℝ) : IsCoordPolySeq deg c (fun _ ↦ a) :=
  ⟨fun r ↦ Polynomial.C (a r), fun r ↦ ⟨fun h ↦ by omega, by simp⟩, fun _ ↦ funext fun _ ↦ by simp⟩

theorem IsCoordPolySeq.malcevToExp {d : ℕ} {deg : Fin d → ℕ} {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (hgr : ∀ i j r : Fin d, c i j r ≠ 0 → deg i + deg j ≤ deg r)
    {g : ℤ → Fin d → ℝ} (hg : IsCoordPolySeq deg c g) :
    IsCoordPolySeq deg c (fun n ↦ QuotientGroup.malcevToExp c (g n)) := by
  obtain ⟨P, hP, hPg⟩ := hg
  refine ⟨QuotientGroup.malcevToExp c P, hasWeightedDeg_malcevToExp hgr hP,
    fun n ↦ funext fun r ↦ ?_⟩
  have hr := map_malcevToExp (Polynomial.aeval (n : ℝ)) hstrict P r
  simp only [Function.comp_def, aeval_real_eq_eval] at hr
  dsimp only; rw [hPg n, ← hr]

theorem IsCoordPolySeq.expToMalcev {d : ℕ} {deg : Fin d → ℕ} {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (hgr : ∀ i j r : Fin d, c i j r ≠ 0 → deg i + deg j ≤ deg r)
    {g : ℤ → Fin d → ℝ} (hg : IsCoordPolySeq deg c g) :
    IsCoordPolySeq deg c (fun n ↦ QuotientGroup.expToMalcev c (g n)) := by
  obtain ⟨P, hP, hPg⟩ := hg
  refine ⟨QuotientGroup.expToMalcev c P, hasWeightedDeg_expToMalcev hgr hP,
    fun n ↦ funext fun r ↦ ?_⟩
  have hr := map_expToMalcev (Polynomial.aeval (n : ℝ)) hstrict P r
  simp only [Function.comp_def, aeval_real_eq_eval] at hr
  dsimp only; rw [hPg n, ← hr]

theorem IsCoordPolySeq.malcevMul {d : ℕ} {deg : Fin d → ℕ} {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (hgr : ∀ i j r : Fin d, c i j r ≠ 0 → deg i + deg j ≤ deg r)
    {g₁ g₂ : ℤ → Fin d → ℝ} (h₁ : IsCoordPolySeq deg c g₁) (h₂ : IsCoordPolySeq deg c g₂) :
    IsCoordPolySeq deg c (fun n ↦ QuotientGroup.malcevMul c (g₁ n) (g₂ n)) := by
  obtain ⟨P₁, hP₁, hg₁⟩ := h₁; obtain ⟨P₂, hP₂, hg₂⟩ := h₂
  refine ⟨QuotientGroup.malcevMul c P₁ P₂, hasWeightedDeg_malcevMul hgr hP₁ hP₂,
    fun n ↦ funext fun r ↦ ?_⟩
  have hr := map_malcevMul (Polynomial.aeval (n : ℝ)) hstrict P₁ P₂ r
  simp only [Function.comp_def, aeval_real_eq_eval] at hr
  dsimp only; rw [hg₁ n, hg₂ n, ← hr]

theorem IsCoordPolySeq.malcevInv {d : ℕ} {deg : Fin d → ℕ} {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (hgr : ∀ i j r : Fin d, c i j r ≠ 0 → deg i + deg j ≤ deg r)
    {g : ℤ → Fin d → ℝ} (hg : IsCoordPolySeq deg c g) :
    IsCoordPolySeq deg c (fun n ↦ QuotientGroup.malcevInv c (g n)) := by
  obtain ⟨P, hP, hPg⟩ := hg
  refine ⟨QuotientGroup.malcevInv c P, hasWeightedDeg_malcevInv hgr hP,
    fun n ↦ funext fun r ↦ ?_⟩
  have hr := map_malcevInv (Polynomial.aeval (n : ℝ)) hstrict P r
  simp only [Function.comp_def, aeval_real_eq_eval] at hr
  dsimp only; rw [hPg n, ← hr]

theorem IsCoordPolySeq.comp_affine {d : ℕ} {deg : Fin d → ℕ} {c : Fin d → Fin d → Fin d → ℝ}
    {g : ℤ → Fin d → ℝ} (hg : IsCoordPolySeq deg c g) (a b : ℤ) :
    IsCoordPolySeq deg c (fun n ↦ g (a * n + b)) := by
  obtain ⟨P, hP, hPg⟩ := hg
  let L : Polynomial ℝ := Polynomial.C (a : ℝ) * Polynomial.X + Polynomial.C (b : ℝ)
  have hLdeg : L.natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  refine ⟨fun r ↦ (P r).comp L, fun r ↦ ⟨fun h ↦ by omega, ?_⟩, fun n ↦ ?_⟩
  · exact (Polynomial.natDegree_comp_le).trans
      (by have := (hP r).2; exact (Nat.mul_le_mul_left _ hLdeg).trans (by omega))
  · funext r; dsimp only
    rw [hPg (a * n + b), Polynomial.eval_comp]
    simp [L]

/-- Modulo `F (i + j)`, `bchCoord c x y` agrees with ordinary addition when `x ∈ F i`, `y ∈ F j`. -/
theorem bchCoord_eq_add_of_lt_add {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (h : IsCoordMalcev s d Q deg c)
    {i j : ℕ} {x y : Fin d → ℝ}
    (hx : ∀ a : Fin d, deg a < i → x a = 0) (hy : ∀ b : Fin d, deg b < j → y b = 0)
    {r : Fin d} (hr : deg r < i + j) :
    bchCoord c x y r = x r + y r := by
  let Z := bchPoly c x y
  let L : Fin d → Polynomial ℝ := fun a ↦ Polynomial.C (x a) + Polynomial.C (y a) * Polynomial.X
  let R : Fin d → Polynomial ℝ := fun a ↦ Z a - L a
  have hR0 : ∀ m : ℕ, ∀ a : Fin d, a.val < m → deg a < i + j → R a = 0 := by
    intro m
    induction m with
    | zero => intro a ha; omega
    | succ m ih =>
      intro a ha hda
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ha) with hlt | heq
      · exact ih a hlt hda
      · have hRlt : ∀ u : Fin d, u.val < a.val → deg u < i + j → R u = 0 :=
          fun u hu hdu ↦ ih u (by omega) hdu
        have hW1 : ∀ a' : Fin d, a'.val ≤ a.val → deg a' < i + j →
            adPoly c Z (fun b ↦ (Z b).derivative) a' = 0 := by
          intro a' ha' hda'
          have hZe (u : Fin d) : Z u = L u + R u := by dsimp only [R]; ring
          have hZ'e (u : Fin d) : (Z u).derivative = Polynomial.C (y u) + (R u).derivative := by
            dsimp only [R, L]; simp
          have hX_Y : adPoly c (fun u ↦ Polynomial.C (x u))
              (fun v ↦ Polynomial.C (y v)) a' = 0 := by
            rw [adPoly_def]
            refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
            by_cases hc : c u v a' = 0
            · simp [hc]
            · have hgr := h.graded u v a' hc
              by_cases hu : deg u < i
              · rw [hx u hu]; simp
              · have hv : deg v < j := by omega
                rw [hy v hv]; simp
          have hY_Y : adPoly c (fun u ↦ Polynomial.C (y u) * Polynomial.X)
              (fun v ↦ Polynomial.C (y v)) a' = 0 := by
            have hsk := congrFun (adPoly_smul_self_eq_zero h.skew Polynomial.X 1 y) a'
            have heq' : adPoly c (fun u ↦ Polynomial.C (y u) * Polynomial.X)
                (fun v ↦ Polynomial.C (y v)) a' =
                adPoly c (fun u ↦ Polynomial.X * Polynomial.C (y u))
                  (fun v ↦ 1 * Polynomial.C (y v)) a' := by
              simp only [adPoly_def]; refine Finset.sum_congr rfl fun u _ ↦
                Finset.sum_congr rfl fun v _ ↦ by ring
            rw [heq', hsk]; rfl
          have hR_Y : adPoly c R (fun v ↦ Polynomial.C (y v)) a' = 0 := by
            rw [adPoly_def]
            refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
            by_cases hc : c u v a' = 0
            · simp [hc]
            · have hult : u.val < a'.val := by
                by_contra hge
                exact hc (h.strict u v a' (le_trans (not_lt.mp hge) (le_max_left u v)))
              have hdu : deg u < i + j := lt_of_le_of_lt (h.2.2.2.2.2.1 (le_of_lt hult)) hda'
              rw [hRlt u (lt_of_lt_of_le hult ha') hdu]; simp
          have hZ_R' : adPoly c Z (fun v ↦ (R v).derivative) a' = 0 := by
            rw [adPoly_def]
            refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
            by_cases hc : c u v a' = 0
            · simp [hc]
            · have hvlt : v.val < a'.val := by
                by_contra hge
                exact hc (h.strict u v a' (le_trans (not_lt.mp hge) (le_max_right u v)))
              have hdv : deg v < i + j := lt_of_le_of_lt (h.2.2.2.2.2.1 (le_of_lt hvlt)) hda'
              rw [hRlt v (lt_of_lt_of_le hvlt ha') hdv]; simp
          have hexp : adPoly c Z (fun b ↦ (Z b).derivative) a' =
              adPoly c (fun u ↦ Polynomial.C (x u)) (fun v ↦ Polynomial.C (y v)) a' +
              adPoly c (fun u ↦ Polynomial.C (y u) * Polynomial.X)
                (fun v ↦ Polynomial.C (y v)) a' +
              adPoly c R (fun v ↦ Polynomial.C (y v)) a' +
              adPoly c Z (fun v ↦ (R v).derivative) a' := by
            simp only [adPoly_def, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
            rw [hZe u, hZ'e v]; dsimp only [L]; ring
          rw [hexp, hX_Y, hY_Y, hR_Y, hZ_R']; ring
        have hWk : ∀ t : ℕ, 1 ≤ t → ∀ a' : Fin d, a'.val ≤ a.val → deg a' < i + j →
            iterAdPoly c Z t (fun b ↦ (Z b).derivative) a' = 0 := by
          intro t ht
          rcases Nat.exists_eq_add_of_le ht with ⟨t', rfl⟩
          clear ht
          induction t' with
          | zero =>
            intro a' ha' hda'; rw [add_zero, iterAdPoly_succ, iterAdPoly_zero]
            exact hW1 a' ha' hda'
          | succ t' iht =>
            intro a' ha' hda'
            rw [show 1 + (t' + 1) = (1 + t') + 1 by omega, iterAdPoly_succ, adPoly_def]
            refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
            by_cases hc : c u v a' = 0
            · simp [hc]
            · have hvlt : v.val < a'.val := by
                by_contra hge
                exact hc (h.strict u v a' (le_trans (not_lt.mp hge) (le_max_right u v)))
              have hdv : deg v < i + j := lt_of_le_of_lt (h.2.2.2.2.2.1 (le_of_lt hvlt)) hda'
              rw [iht v (by omega) hdv, mul_zero]
        refine poly_eq_of_eval_zero_eq_of_derivative_eq ?_ ?_
        · simp [R, Z, L]
        · dsimp only [R, L]
          rw [Polynomial.derivative_sub, bchPoly_derivative h.strict x y a]
          have hsum0 : ∑ t ∈ Finset.Ico 1 d,
              Polynomial.C (algebraMap ℝ ℝ ((-1 : ℝ) ^ t / ((t + 1).factorial : ℝ))) *
                iterAdPoly c Z t (fun b ↦ (Z b).derivative) a = 0 :=
            Finset.sum_eq_zero fun t ht ↦ by
              rw [hWk t (Finset.mem_Ico.mp ht).1 a le_rfl hda, mul_zero]
          rw [hsum0, sub_zero]; simp
  have hRr := hR0 d r r.isLt hr
  have hZr : Z r = L r := sub_eq_zero.mp hRr
  rw [bchCoord_def, show bchPoly c x y r = L r from hZr]; simp [L]

@[ext]
private structure BCHPoint (d : ℕ) where
  val : Fin d → ℝ

@[instance_reducible]
private noncomputable def bchGroup {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (h : IsCoordMalcev s d Q deg c) : Group (BCHPoint d) where
  mul x y := ⟨bchCoord c x.val y.val⟩
  one := ⟨0⟩
  inv x := ⟨-x.val⟩
  mul_assoc x y z := BCHPoint.ext (h.bchCoord_assoc_real x.val y.val z.val)
  one_mul x := BCHPoint.ext (bchCoord_zero_left h.strict h.skew x.val)
  mul_one x := BCHPoint.ext (bchCoord_zero_right h.strict x.val)
  inv_mul_cancel x := BCHPoint.ext (bchCoord_neg_left h.strict h.skew x.val)

private noncomputable def bchFiltSubgroup {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (h : IsCoordMalcev s d Q deg c) (i : ℕ) :
    @Subgroup (BCHPoint d) (bchGroup h) := by
  let _ : Group (BCHPoint d) := bchGroup h
  exact
    { carrier := {x : BCHPoint d | ∀ r : Fin d, deg r < i → x.val r = 0}
      one_mem' := fun r _ ↦ rfl
      mul_mem' := fun {x y} hx hy r hr ↦ by
        have h1 : bchCoord c x.val y.val r = (bchCoord c (fun a ↦ Polynomial.C (x.val a))
            (fun a ↦ Polynomial.C (y.val a)) r).eval 0 := by
          have hm := map_bchCoord (Polynomial.aeval (0 : ℝ)) h.strict
            (fun a ↦ Polynomial.C (x.val a)) (fun a ↦ Polynomial.C (y.val a)) r
          simp only [Function.comp_def, Polynomial.aeval_C, Algebra.algebraMap_self,
            RingHom.id_apply] at hm
          rw [← hm, aeval_real_eq_eval]
        have hwd := hasWeightedDeg_bchCoord h.graded
          (U := fun a ↦ Polynomial.C (x.val a)) (V := fun a ↦ Polynomial.C (y.val a))
          (fun a ↦ ⟨fun ha ↦ by dsimp only; rw [hx a ha]; simp, by simp⟩)
          (fun a ↦ ⟨fun ha ↦ by dsimp only; rw [hy a ha]; simp, by simp⟩) r
        change bchCoord c x.val y.val r = 0
        rw [h1, hwd.1 hr, Polynomial.eval_zero]
      inv_mem' := fun {x} hx r hr ↦ by
        change (-x.val) r = 0; rw [Pi.neg_apply, hx r hr, neg_zero] }

private lemma isFiltration_bchFiltSubgroup {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (h : IsCoordMalcev s d Q deg c) :
    @Group.IsFiltration (BCHPoint d) (bchGroup h) (bchFiltSubgroup h) := by
  let _ : Group (BCHPoint d) := bchGroup h
  rw [Group.isFiltration_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x; simp [bchFiltSubgroup]
  · ext x; simp only [bchFiltSubgroup, Subgroup.mem_mk, Subgroup.mem_top, iff_true]
    intro r hr; have := (h.2.2.2.2.1 r).1; omega
  · intro i j hij x hx r hr; exact hx r (lt_of_lt_of_le hr hij)
  · intro i j
    rw [Subgroup.commutator_le]
    intro x hx y hy r hr
    have hxy_yx : ∀ k : Fin d, k.val ≤ r.val →
        bchCoord c x.val y.val k = bchCoord c y.val x.val k := fun k hk ↦ by
      have hdk : deg k < i + j := lt_of_le_of_lt (h.2.2.2.2.2.1 hk) hr
      rw [bchCoord_eq_add_of_lt_add h hx hy hdk,
        bchCoord_eq_add_of_lt_add h hy hx (by omega), add_comm]
    have hcomm_eq : (x * y * x⁻¹ * y⁻¹).val =
        bchCoord c (bchCoord c x.val y.val) (-(bchCoord c y.val x.val)) := by
      have heq : x * y * x⁻¹ * y⁻¹ = (x * y) * (y * x)⁻¹ := by
        rw [mul_assoc, mul_inv_rev]
      rw [heq]; rfl
    change (x * y * x⁻¹ * y⁻¹).val r = 0
    rw [hcomm_eq, bchCoord_congr_le h.strict (x₂ := bchCoord c y.val x.val)
      (y₂ := -(bchCoord c y.val x.val)) (fun k hk ↦ ⟨hxy_yx k hk, rfl⟩),
      bchCoord_neg_right h.strict h.skew]
    rfl

/-- **Hall–Petresco Coordinate Equivalence**: a sequence $g : \mathbb{Z} \to \mathbb{R}^d$ in
second-kind Malcev coordinates is a weighted polynomial sequence of degrees `deg` iff every
iterated coordinate discrete derivative of length $k$ vanishes on all coordinates with
$\deg(r) < k$. -/
theorem isCoordPolySeq_iff_iterCoordDeriv {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (h : IsCoordMalcev s d Q deg c) (g : ℤ → Fin d → ℝ) :
    IsCoordPolySeq deg c g ↔
      ∀ (hs : List ℤ) (n : ℤ) (r : Fin d), deg r < hs.length → iterCoordDeriv c hs g n r = 0 := by
  let _ : Group (BCHPoint d) := bchGroup h
  have hiter_exp : ∀ (hs : List ℤ) (u : ℤ → Fin d → ℝ) (n : ℤ),
      (⟨malcevToExp c (iterCoordDeriv c hs u n)⟩ : BCHPoint d) =
        Group.iterDiscreteMulDeriv hs (fun m ↦ (⟨malcevToExp c (u m)⟩ : BCHPoint d)) n := by
    intro hs
    induction hs with
    | nil => intro u n; rw [iterCoordDeriv_nil, Group.iterDiscreteMulDeriv_nil]
    | cons step hs ih =>
      intro u n
      rw [iterCoordDeriv_cons, Group.iterDiscreteMulDeriv_cons, ih]
      congr 1; funext m
      rw [Group.discreteMulDeriv_apply]
      apply BCHPoint.ext
      change malcevToExp c (malcevMul c (u (m + step)) (malcevInv c (u m))) =
        bchCoord c (malcevToExp c (u (m + step))) (-(malcevToExp c (u m)))
      rw [malcevMul_def, malcevInv_def, malcevToExp_expToMalcev h.strict,
        malcevToExp_expToMalcev h.strict]
  have hzero_iff (k : ℕ) (v : Fin d → ℝ) :
      (∀ r : Fin d, deg r < k → v r = 0) ↔
      (∀ r : Fin d, deg r < k → malcevToExp c v r = 0) := by
    constructor
    · intro hv r hr
      have h1 := hasWeightedDeg_malcevToExp h.graded (d₀ := k)
        (U := fun a ↦ Polynomial.C (v a))
        (fun a ↦ ⟨fun ha ↦ by dsimp only; rw [hv a ha]; simp, by simp⟩) r
      have hev := map_malcevToExp (Polynomial.aeval (0 : ℝ)) h.strict
        (fun a ↦ Polynomial.C (v a)) r
      simp only [Function.comp_def, Polynomial.aeval_C, Algebra.algebraMap_self,
        RingHom.id_apply] at hev
      rw [← hev, h1.1 hr, map_zero]
    · intro hv r hr
      have h1 := hasWeightedDeg_expToMalcev h.graded (d₀ := k)
        (U := fun a ↦ Polynomial.C (malcevToExp c v a))
        (fun a ↦ ⟨fun ha ↦ by dsimp only; rw [hv a ha]; simp, by simp⟩) r
      have hev := map_expToMalcev (Polynomial.aeval (0 : ℝ)) h.strict
        (fun a ↦ Polynomial.C (malcevToExp c v a)) r
      simp only [Function.comp_def, Polynomial.aeval_C, Algebra.algebraMap_self,
        RingHom.id_apply] at hev
      rw [expToMalcev_malcevToExp h.strict] at hev
      rw [← hev, h1.1 hr, map_zero]
  have hpoly_iter : ∀ (l : List ℤ) (U : Fin d → Polynomial ℝ) (d₀ : ℕ),
      HasWeightedDeg deg d₀ U →
      ∃ W : Fin d → Polynomial ℝ, HasWeightedDeg deg (d₀ + l.length) W ∧
        ∀ m : ℤ, Group.iterDiscreteMulDeriv l
          (fun k ↦ (⟨fun r ↦ (U r).eval (k : ℝ)⟩ : BCHPoint d)) m =
          ⟨fun r ↦ (W r).eval (m : ℝ)⟩ := by
    intro l
    induction l with
    | nil =>
      intro U d₀ hU
      exact ⟨U, hU, fun m ↦ by rw [Group.iterDiscreteMulDeriv_nil]⟩
    | cons step l ihl =>
      intro U d₀ hU
      let D : Fin d → Polynomial ℝ :=
        fun r ↦ (U r).comp (Polynomial.X + Polynomial.C (step : ℝ)) - U r
      have hD : HasWeightedDeg deg (d₀ + 1) D := hasWeightedDeg_shift_sub hU (step : ℝ)
      let U' : Fin d → Polynomial ℝ := bchCoord c (U + D) (-U)
      have hU' : HasWeightedDeg deg (d₀ + 1) U' :=
        hasWeightedDeg_bchCoord_add_neg h.strict h.skew h.graded hU hD
      obtain ⟨W, hW, hWm⟩ := ihl U' (d₀ + 1) hU'
      have hlen : d₀ + 1 + l.length = d₀ + (step :: l).length := by
        rw [List.length_cons]; omega
      refine ⟨W, hlen ▸ hW, fun m ↦ ?_⟩
      rw [Group.iterDiscreteMulDeriv_cons, ← hWm m]
      congr 1; funext k
      rw [Group.discreteMulDeriv_apply]
      apply BCHPoint.ext
      change bchCoord c (fun r ↦ (U r).eval ((k + step : ℤ) : ℝ))
          (-(fun r ↦ (U r).eval (k : ℝ))) = fun r ↦ (U' r).eval (k : ℝ)
      funext r
      have hr := map_bchCoord (Polynomial.aeval (k : ℝ)) h.strict (U + D) (-U) r
      simp only [Function.comp_def, aeval_real_eq_eval] at hr
      rw [hr]
      congr 1
      · funext a; simp [D, Polynomial.eval_comp]
      · funext a; simp
  constructor
  · intro hg hs n
    have hg_exp : IsCoordPolySeq deg c (fun m ↦ malcevToExp c (g m)) :=
      hg.malcevToExp h.strict h.graded
    obtain ⟨P, hP, hPx⟩ := hg_exp
    obtain ⟨W, hW, hWm⟩ := hpoly_iter hs P 0 hP
    rw [zero_add] at hW
    have hmem : ∀ r : Fin d, deg r < hs.length → malcevToExp c (iterCoordDeriv c hs g n) r = 0 := by
      intro r hr
      have h1 := congrArg (fun p : BCHPoint d ↦ p.val r) (hiter_exp hs g n)
      dsimp only at h1; rw [h1]
      have hfun : (fun m : ℤ ↦ (⟨malcevToExp c (g m)⟩ : BCHPoint d)) =
          fun m : ℤ ↦ ⟨fun a ↦ (P a).eval (m : ℝ)⟩ := funext fun m ↦ BCHPoint.ext (hPx m)
      rw [hfun, hWm n]; dsimp only
      rw [(hW r).1 hr, Polynomial.eval_zero]
    exact (hzero_iff hs.length (iterCoordDeriv c hs g n)).mpr hmem
  · intro hderiv
    let x : ℤ → BCHPoint d := fun m ↦ ⟨malcevToExp c (g m)⟩
    have hx_poly : Group.IsPolySeq (bchFiltSubgroup h) x := by
      rw [Group.isPolySeq_iff]
      intro hs n
      change ∀ r : Fin d, deg r < hs.length → (Group.iterDiscreteMulDeriv hs x n).val r = 0
      intro r hr
      have h1 := congrArg (fun p : BCHPoint d ↦ p.val r) (hiter_exp hs g n)
      dsimp only at h1; rw [← h1]
      exact (hzero_iff hs.length (iterCoordDeriv c hs g n)).mp (hderiv hs n) r hr
    have hfilt := isFiltration_bchFiltSubgroup h
    have hex_prefix : ∀ m : ℕ, ∃ P : Fin d → Polynomial ℝ, HasWeightedDeg deg 0 P ∧
        ∀ (r : Fin d), r.val < m → ∀ n : ℤ, (x n).val r = (P r).eval (n : ℝ) := by
      intro m
      induction m with
      | zero => exact ⟨0, hasWeightedDeg_zero deg 0, fun r hr ↦ by omega⟩
      | succ m ih =>
        obtain ⟨P₀, hP₀, hP₀_eq⟩ := ih
        by_cases hm : m < d
        · let rm : Fin d := ⟨m, hm⟩
          let Q : Fin d → Polynomial ℝ := fun i ↦ if i.val < m then P₀ i else 0
          have hQ : HasWeightedDeg deg 0 Q := fun i ↦ by
            dsimp only [Q]; split_ifs
            · exact hP₀ i
            · exact ⟨fun _ ↦ rfl, by simp⟩
          let y : ℤ → BCHPoint d := fun n ↦ ⟨fun i ↦ (Q i).eval (n : ℝ)⟩
          have hy_poly : Group.IsPolySeq (bchFiltSubgroup h) y := by
            rw [Group.isPolySeq_iff]
            intro hs n
            obtain ⟨W, hW, hWm⟩ := hpoly_iter hs Q 0 hQ
            rw [zero_add] at hW
            change ∀ r : Fin d, deg r < hs.length → (Group.iterDiscreteMulDeriv hs y n).val r = 0
            intro r hr
            rw [hWm n]; dsimp only
            rw [(hW r).1 hr, Polynomial.eval_zero]
          let w : ℤ → BCHPoint d := fun n ↦ x n * (y n)⁻¹
          have hw_poly : Group.IsPolySeq (bchFiltSubgroup h) w :=
            hx_poly.mul hfilt (hy_poly.inv hfilt)
          have hxy_lt (n : ℤ) (i : Fin d) (hi : i.val < m) : (x n).val i = (y n).val i := by
            simp [y, Q, hi, hP₀_eq i hi n]
          have hw_zero_lt (n : ℤ) (i : Fin d) (hi : i.val < m) : (w n).val i = 0 := by
            change bchCoord c (x n).val (-(y n).val) i = 0
            rw [bchCoord_congr_le h.strict (x₂ := (y n).val) (y₂ := -(y n).val)
              (fun j hj ↦ ⟨hxy_lt n j (lt_of_le_of_lt hj hi), rfl⟩),
              bchCoord_neg_right h.strict h.skew]
            rfl
          have hw_rm (n : ℤ) : (w n).val rm = (x n).val rm := by
            change bchCoord c (x n).val (-(y n).val) rm = (x n).val rm
            rw [bchCoord_eq_add_rem h.strict (x n).val (-(y n).val) rm]
            have hyrm : (y n).val rm = 0 := by simp [y, Q, rm]
            have htr : truncFin rm (x n).val = truncFin rm (y n).val := by
              funext i; by_cases hi : i.val < m
              · rw [truncFin_apply_of_lt hi, truncFin_apply_of_lt hi, hxy_lt n i hi]
              · rw [truncFin_apply_of_le (not_lt.mp hi), truncFin_apply_of_le (not_lt.mp hi)]
            have htr_neg : truncFin rm (-(y n).val) = -(truncFin rm (y n).val) := by
              funext i; by_cases hi : i.val < m
              · rw [truncFin_apply_of_lt hi, Pi.neg_apply, Pi.neg_apply, truncFin_apply_of_lt hi]
              · rw [truncFin_apply_of_le (not_lt.mp hi), Pi.neg_apply,
                  truncFin_apply_of_le (not_lt.mp hi), neg_zero]
            rw [htr, htr_neg, bchCoord_neg_right h.strict h.skew, Pi.neg_apply, hyrm]; simp
          have hiter_add : ∀ (k : ℕ) (u : ℤ → BCHPoint d),
              (∀ n (i : Fin d), i.val < m → (u n).val i = 0) →
              (∀ n (i : Fin d), i.val < m →
                (Group.iterDiscreteMulDeriv (List.replicate k 1) u n).val i = 0) ∧
              (∀ n, (Group.iterDiscreteMulDeriv (List.replicate k 1) u n).val rm =
                realFwdDiff k (fun t ↦ (u t).val rm) n) := by
            intro k
            induction k with
            | zero =>
              intro u hu
              refine ⟨fun n i hi ↦ ?_, fun n ↦ ?_⟩
              · rw [List.replicate_zero, Group.iterDiscreteMulDeriv_nil]; exact hu n i hi
              · rw [List.replicate_zero, Group.iterDiscreteMulDeriv_nil, realFwdDiff_zero]
            | succ k ihk =>
              intro u hu
              have hstep_zero : ∀ n (i : Fin d), i.val < m →
                  (Group.discreteMulDeriv 1 u n).val i = 0 := by
                intro n i hi
                rw [Group.discreteMulDeriv_apply]
                change bchCoord c (u (n + 1)).val (-(u n).val) i = 0
                rw [bchCoord_congr_le h.strict (x₂ := 0) (y₂ := 0)
                  (fun j hj ↦ ⟨hu (n + 1) j (lt_of_le_of_lt hj hi),
                    by simp [hu n j (lt_of_le_of_lt hj hi)]⟩),
                  bchCoord_zero_right h.strict]
                rfl
              have hstep_rm (n : ℤ) :
                  (Group.discreteMulDeriv 1 u n).val rm = (u (n + 1)).val rm - (u n).val rm := by
                rw [Group.discreteMulDeriv_apply]
                change bchCoord c (u (n + 1)).val (-(u n).val) rm =
                  (u (n + 1)).val rm - (u n).val rm
                rw [bchCoord_eq_add_rem h.strict (u (n + 1)).val (-(u n).val) rm]
                have ht1 : truncFin rm (u (n + 1)).val = 0 := funext fun i ↦ by
                  by_cases hi : i.val < m
                  · rw [truncFin_apply_of_lt hi]; exact hu (n + 1) i hi
                  · rw [truncFin_apply_of_le (not_lt.mp hi)]; rfl
                have ht2 : truncFin rm (-(u n).val) = 0 := funext fun i ↦ by
                  by_cases hi : i.val < m
                  · rw [truncFin_apply_of_lt hi, Pi.neg_apply, hu n i hi, neg_zero]; rfl
                  · rw [truncFin_apply_of_le (not_lt.mp hi)]; rfl
                rw [ht1, ht2, bchCoord_zero_right h.strict, Pi.neg_apply]; simp [sub_eq_add_neg]
              have hres := ihk (Group.discreteMulDeriv 1 u) hstep_zero
              refine ⟨fun n i hi ↦ ?_, fun n ↦ ?_⟩
              · rw [List.replicate_succ, Group.iterDiscreteMulDeriv_cons]
                exact hres.1 n i hi
              · rw [List.replicate_succ, Group.iterDiscreteMulDeriv_cons, hres.2 n,
                  realFwdDiff_succ_eq_shift]
                congr 1; funext t; exact hstep_rm t
          have hfwd0 : ∀ n : ℤ, realFwdDiff (deg rm + 1) (fun t ↦ (w t).val rm) n = 0 := fun n ↦ by
            rw [← (hiter_add (deg rm + 1) w hw_zero_lt).2 n]
            exact (Group.isPolySeq_iff _ _).mp hw_poly
              (List.replicate (deg rm + 1) 1) n rm (by simp)
          obtain ⟨R, hR_deg, hR_eval⟩ := exists_poly_of_realFwdDiff_eq_zero (deg rm)
            (fun t ↦ (w t).val rm) hfwd0
          refine ⟨fun i ↦ if i = rm then R else Q i, fun i ↦ ?_, fun r hr n ↦ ?_⟩
          · dsimp only; split_ifs with hi
            · subst hi; exact ⟨fun h0 ↦ by omega, by simpa using hR_deg⟩
            · exact hQ i
          · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hlt | heq
            · have hne : r ≠ rm := fun he ↦ by rw [he] at hlt; exact lt_irrefl _ hlt
              simp only [hne, ↓reduceIte]; exact hxy_lt n r hlt
            · have he : r = rm := Fin.ext heq
              subst he; simp only [↓reduceIte, ← hw_rm n]; exact hR_eval n
        · exact ⟨P₀, hP₀, fun r hr n ↦ hP₀_eq r (by have := r.isLt; omega) n⟩
    obtain ⟨P, hP, hPx⟩ := hex_prefix d
    have hx_coord : IsCoordPolySeq deg c (fun m ↦ (x m).val) :=
      ⟨P, hP, fun n ↦ funext fun r ↦ hPx r r.isLt n⟩
    have hg_eq : g = fun n ↦ expToMalcev c (x n).val :=
      funext fun n ↦ (expToMalcev_malcevToExp h.strict (g n)).symm
    rw [hg_eq]
    exact hx_coord.expToMalcev h.strict h.graded

/-- Normalization of a coordinate polynomial sequence to $g(0) = 0$ via `malcevModInt` and
`malcevRightFloor`: $g_0 = \{g(0)\} \in [0, 1)^d$, $\gamma_0 \in \mathbb{Z}^d$,
$\tilde{g}(n) = g_0^{-1} \cdot g(n) \cdot \gamma_0$ satisfies $\tilde{g}(0) = 0$ and
$g_0 \cdot \tilde{g}(n) = g(n) \cdot \gamma_0$. -/
theorem exists_coordPolySeq_zero_origin {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (h : IsCoordMalcev s d Q deg c)
    {g : ℤ → Fin d → ℝ} (hg : IsCoordPolySeq deg c g) :
    ∃ (g₀ : Fin d → ℝ) (γ₀ : Fin d → ℤ) (g' : ℤ → Fin d → ℝ),
      (∀ r : Fin d, 0 ≤ g₀ r ∧ g₀ r < 1) ∧
      IsCoordPolySeq deg c g' ∧
      g' 0 = 0 ∧
      (∀ n : ℤ, malcevMul c g₀ (g' n) = malcevMul c (g n) (fun r ↦ (γ₀ r : ℝ))) := by
  let g₀ : Fin d → ℝ := malcevModInt c (g 0)
  let γ₀ : Fin d → ℤ := malcevRightFloor c (g 0)
  let g' : ℤ → Fin d → ℝ :=
    fun n ↦ malcevMul c (malcevInv c g₀) (malcevMul c (g n) (fun r ↦ (γ₀ r : ℝ)))
  refine ⟨g₀, γ₀, g', fun r ↦ malcevModInt_mem_Ico h.strict (g 0) r, ?_, ?_, fun n ↦ ?_⟩
  · exact (isCoordPolySeq_const deg c (malcevInv c g₀)).malcevMul h.strict h.graded
      (hg.malcevMul h.strict h.graded (isCoordPolySeq_const deg c (fun r ↦ (γ₀ r : ℝ))))
  · dsimp only [g', g₀, γ₀]
    rw [← malcevModInt_def, malcevMul_inv_left h.strict h.skew]
  · dsimp only [g']
    rw [← h.malcevMul_assoc_real, malcevMul_inv_right h.strict h.skew,
      malcevMul_zero_left h.strict h.skew]

end QuotientGroup
