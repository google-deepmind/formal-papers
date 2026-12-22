module

public import PaperLib.Dynamics.NilfactorGowers.MalcevHaar

/-!
# Polynomial Size Bounds, Lipschitz Estimates, and Integrality for Malcev Operations

Explicit polynomial-in-$(Q, M)$ size bounds, Lipschitz moduli, and `bchIntScale` integrality
theorems for `bchCoord`, `malcevToExp`, `expToMalcev`, `malcevMul`, `malcevInv`, and
`malcevRightFloor`.
-/

@[expose] public section

open MeasureTheory Set Filter AddCircle
open scoped Real ENNReal Topology

namespace QuotientGroup

private lemma coeff_finset_sum {ι A : Type*} [CommRing A] (s : Finset ι)
    (f : ι → Polynomial A) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  rw [← Polynomial.lcoeff_apply, map_sum]; rfl

/-! ### Section 2: Polynomial Size and Lipschitz Bounds -/

/-- The $\ell^1$ coefficient norm $\sum_{k=0}^{\deg p} |p_k|$ of a real polynomial. -/
noncomputable def polyL1Norm (p : Polynomial ℝ) : ℝ :=
  ∑ k ∈ Finset.range (p.natDegree + 1), |p.coeff k|

lemma polyL1Norm_def (p : Polynomial ℝ) :
    polyL1Norm p = ∑ k ∈ Finset.range (p.natDegree + 1), |p.coeff k| := rfl

theorem polyL1Norm_nonneg (p : Polynomial ℝ) : 0 ≤ polyL1Norm p :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp] theorem polyL1Norm_zero : polyL1Norm 0 = 0 := by simp [polyL1Norm_def]

@[simp] theorem polyL1Norm_C (a : ℝ) : polyL1Norm (Polynomial.C a) = |a| := by
  simp [polyL1Norm_def]

theorem polyL1Norm_eq_sum_of_natDegree_le {p : Polynomial ℝ} {D : ℕ} (hD : p.natDegree ≤ D) :
    polyL1Norm p = ∑ k ∈ Finset.range (D + 1), |p.coeff k| := by
  rw [polyL1Norm_def]
  exact Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hD 1)) fun k _ hk ↦ by
    have hgt : p.natDegree < k := by
      simp only [Finset.mem_range, not_lt] at hk; omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

@[simp] theorem polyL1Norm_neg (p : Polynomial ℝ) : polyL1Norm (-p) = polyL1Norm p := by
  simp [polyL1Norm_def]

theorem polyL1Norm_add_le (p q : Polynomial ℝ) :
    polyL1Norm (p + q) ≤ polyL1Norm p + polyL1Norm q := by
  set D := max p.natDegree q.natDegree
  rw [polyL1Norm_eq_sum_of_natDegree_le (p := p + q) (D := D) (Polynomial.natDegree_add_le p q),
    polyL1Norm_eq_sum_of_natDegree_le (le_max_left _ _),
    polyL1Norm_eq_sum_of_natDegree_le (le_max_right _ _), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Polynomial.coeff_add]; exact abs_add_le _ _

theorem polyL1Norm_sub_le (p q : Polynomial ℝ) :
    polyL1Norm (p - q) ≤ polyL1Norm p + polyL1Norm q := by
  rw [sub_eq_add_neg]; exact (polyL1Norm_add_le p (-q)).trans_eq (by rw [polyL1Norm_neg])

theorem polyL1Norm_C_mul (a : ℝ) (p : Polynomial ℝ) :
    polyL1Norm (Polynomial.C a * p) = |a| * polyL1Norm p := by
  rw [polyL1Norm_eq_sum_of_natDegree_le (D := p.natDegree)
      (Polynomial.natDegree_C_mul_le a p),
    polyL1Norm_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.coeff_C_mul, abs_mul]

theorem polyL1Norm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) :
    polyL1Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyL1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (polyL1Norm_add_le _ _).trans (add_le_add le_rfl ih)

theorem polyL1Norm_mul_le (p q : Polynomial ℝ) :
    polyL1Norm (p * q) ≤ polyL1Norm p * polyL1Norm q := by
  rw [polyL1Norm_eq_sum_of_natDegree_le (D := p.natDegree + q.natDegree)
      Polynomial.natDegree_mul_le]
  calc ∑ k ∈ Finset.range (p.natDegree + q.natDegree + 1), |(p * q).coeff k|
    _ ≤ ∑ k ∈ Finset.range (p.natDegree + q.natDegree + 1),
          ∑ ij ∈ Finset.antidiagonal k, |p.coeff ij.1| * |q.coeff ij.2| := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [Polynomial.coeff_mul]
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun ij _ ↦ abs_mul _ _)
    _ = ∑ ij ∈ (Finset.range (p.natDegree + q.natDegree + 1)).biUnion Finset.antidiagonal,
          |p.coeff ij.1| * |q.coeff ij.2| := by
        rw [Finset.sum_biUnion]
        intro k₁ _ k₂ _ hne
        refine Finset.disjoint_left.mpr fun ij h1 h2 ↦ hne ?_
        rw [← Finset.mem_antidiagonal.mp h1, Finset.mem_antidiagonal.mp h2]
    _ ≤ ∑ ij ∈ Finset.range (p.natDegree + 1) ×ˢ Finset.range (q.natDegree + 1),
          |p.coeff ij.1| * |q.coeff ij.2| := by
        rw [← Finset.sum_filter_ne_zero]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun ij hij ↦ ?_) (fun _ _ _ ↦ by positivity)
        have hne : |p.coeff ij.1| * |q.coeff ij.2| ≠ 0 := (Finset.mem_filter.mp hij).2
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        have hp : p.coeff ij.1 ≠ 0 := fun h ↦ hne (by simp [h])
        have hq : q.coeff ij.2 ≠ 0 := fun h ↦ hne (by simp [h])
        exact ⟨Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hp),
          Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hq)⟩
    _ = polyL1Norm p * polyL1Norm q := by
        rw [polyL1Norm_def, polyL1Norm_def, Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Finset.mul_sum]

theorem polyL1Norm_derivative_le (p : Polynomial ℝ) :
    polyL1Norm p.derivative ≤ (p.natDegree : ℝ) * polyL1Norm p := by
  rw [polyL1Norm_eq_sum_of_natDegree_le (D := p.natDegree)
      ((Polynomial.natDegree_derivative_le p).trans (Nat.sub_le _ _)),
    polyL1Norm_def, Finset.mul_sum]
  calc ∑ k ∈ Finset.range (p.natDegree + 1), |p.derivative.coeff k|
    _ = ∑ k ∈ Finset.range p.natDegree, |p.coeff (k + 1)| * ((k : ℝ) + 1) := by
        rw [Finset.sum_range_succ, Polynomial.coeff_derivative,
          Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), zero_mul, abs_zero,
          add_zero]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Polynomial.coeff_derivative, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
    _ ≤ ∑ k ∈ Finset.range p.natDegree, (p.natDegree : ℝ) * |p.coeff (k + 1)| := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hlt : k + 1 ≤ p.natDegree := Finset.mem_range.mp hk
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) (abs_nonneg _)
    _ ≤ ∑ k ∈ Finset.range (p.natDegree + 1), (p.natDegree : ℝ) * |p.coeff k| := by
        rw [Finset.sum_range_succ']
        linarith [mul_nonneg (Nat.cast_nonneg p.natDegree) (abs_nonneg (p.coeff 0))]

theorem polyL1Norm_integratePoly_le (p : Polynomial ℝ) :
    polyL1Norm (integratePoly p) ≤ polyL1Norm p := by
  rw [polyL1Norm_eq_sum_of_natDegree_le (D := p.natDegree + 1) (natDegree_integratePoly_le p),
    Finset.sum_range_succ', coeff_integratePoly_zero, abs_zero, add_zero, polyL1Norm_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [coeff_integratePoly_succ, Algebra.algebraMap_self, RingHom.id_apply, abs_mul,
    abs_of_nonneg (by positivity)]
  have hinv : ((k : ℝ) + 1)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  nlinarith [abs_nonneg (p.coeff k)]

theorem abs_eval_one_le_polyL1Norm (p : Polynomial ℝ) : |p.eval 1| ≤ polyL1Norm p := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self p.natDegree), polyL1Norm_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun k _ ↦ by simp

private lemma polyL1Norm_adPoly_le {d : ℕ} {c : Fin d → Fin d → Fin d → ℝ} {Q B₁ B₂ : ℝ}
    (hQ : 0 ≤ Q) (hB₁ : 0 ≤ B₁) (hc : ∀ i j r, |c i j r| ≤ Q)
    {U V : Fin d → Polynomial ℝ}
    (hU : ∀ i, polyL1Norm (U i) ≤ B₁) (hV : ∀ j, polyL1Norm (V j) ≤ B₂) (r : Fin d) :
    polyL1Norm (adPoly c U V r) ≤ (d : ℝ) ^ 2 * Q * B₁ * B₂ := by
  rw [adPoly_def]
  refine (polyL1Norm_sum_le _ _).trans ?_
  have hterm (i j : Fin d) :
      polyL1Norm (Polynomial.C (algebraMap ℝ ℝ (c i j r)) * U i * V j) ≤ Q * B₁ * B₂ := by
    rw [Algebra.algebraMap_self, RingHom.id_apply, mul_assoc, polyL1Norm_C_mul]
    calc |c i j r| * polyL1Norm (U i * V j)
      _ ≤ |c i j r| * (polyL1Norm (U i) * polyL1Norm (V j)) :=
          mul_le_mul_of_nonneg_left (polyL1Norm_mul_le _ _) (abs_nonneg _)
      _ ≤ Q * (B₁ * B₂) := mul_le_mul (hc i j r)
          (mul_le_mul (hU i) (hV j) (polyL1Norm_nonneg _) hB₁)
          (mul_nonneg (polyL1Norm_nonneg _) (polyL1Norm_nonneg _)) hQ
      _ = Q * B₁ * B₂ := by ring
  calc ∑ i : Fin d, polyL1Norm (∑ j : Fin d,
          Polynomial.C (algebraMap ℝ ℝ (c i j r)) * U i * V j)
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, (Q * B₁ * B₂) :=
        Finset.sum_le_sum fun i _ ↦ (polyL1Norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ ↦ hterm i j)
    _ = (d : ℝ) ^ 2 * Q * B₁ * B₂ := by simp [Finset.sum_const, Finset.card_univ]; ring

private lemma polyL1Norm_iterAdPoly_le {d : ℕ} {c : Fin d → Fin d → Fin d → ℝ} {Q B : ℝ}
    (hQ : 0 ≤ Q) (hB : 0 ≤ B) (hc : ∀ i j r, |c i j r| ≤ Q)
    {U V : Fin d → Polynomial ℝ}
    (hU : ∀ i, polyL1Norm (U i) ≤ B) (hV : ∀ j, polyL1Norm (V j) ≤ B) :
    ∀ (k : ℕ) (r : Fin d), polyL1Norm (iterAdPoly c U k V r) ≤ ((d : ℝ) ^ 2 * Q * B) ^ k * B
  | 0, r => by simpa using hV r
  | k + 1, r => by
    rw [iterAdPoly_succ]
    have hprev := polyL1Norm_iterAdPoly_le hQ hB hc hU hV k
    refine (polyL1Norm_adPoly_le hQ hB hc hU hprev r).trans_eq ?_
    rw [pow_succ]; ring

private lemma adPoly_sub_adPoly {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ)
    (U₁ V₁ U₂ V₂ : Fin d → Polynomial ℝ) (r : Fin d) :
    adPoly c U₁ V₁ r - adPoly c U₂ V₂ r =
      adPoly c (fun i ↦ U₁ i - U₂ i) V₁ r + adPoly c U₂ (fun j ↦ V₁ j - V₂ j) r := by
  simp only [adPoly_def, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma polyL1Norm_iterAdPoly_sub_le {d : ℕ} {c : Fin d → Fin d → Fin d → ℝ} {Q B Δ : ℝ}
    (hQ : 0 ≤ Q) (hB : 0 ≤ B) (hΔ : 0 ≤ Δ) (hc : ∀ i j r, |c i j r| ≤ Q)
    {U₁ U₂ V₁ V₂ : Fin d → Polynomial ℝ}
    (hU₁ : ∀ i, polyL1Norm (U₁ i) ≤ B) (hU₂ : ∀ i, polyL1Norm (U₂ i) ≤ B)
    (hV₁ : ∀ j, polyL1Norm (V₁ j) ≤ B)
    (hdU : ∀ i, polyL1Norm (U₁ i - U₂ i) ≤ Δ) (hdV : ∀ j, polyL1Norm (V₁ j - V₂ j) ≤ Δ) :
    ∀ (k : ℕ) (r : Fin d),
      polyL1Norm (iterAdPoly c U₁ k V₁ r - iterAdPoly c U₂ k V₂ r) ≤
        ((k : ℝ) + 1) * ((d : ℝ) ^ 2 * Q * B) ^ k * Δ
  | 0, r => by simpa using hdV r
  | k + 1, r => by
    rw [iterAdPoly_succ, iterAdPoly_succ, adPoly_sub_adPoly]
    refine (polyL1Norm_add_le _ _).trans ?_
    have h1 := polyL1Norm_adPoly_le hQ hΔ hc hdU
      (polyL1Norm_iterAdPoly_le hQ hB hc hU₁ hV₁ k) r
    have h2 := polyL1Norm_adPoly_le hQ hB hc hU₂
      (polyL1Norm_iterAdPoly_sub_le hQ hB hΔ hc hU₁ hU₂ hV₁ hdU hdV k) r
    have hsum := add_le_add h1 h2
    refine hsum.trans_eq ?_
    push_cast; rw [pow_succ]; ring

/-- Uniform polynomial-in-$(Q, M)$ $\ell^1$ bound for `bchPolyAux`. -/
theorem exists_bchPolyAux_bound (d m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ E : ℕ, ∀ (c : Fin d → Fin d → Fin d → ℝ) (Q M : ℝ)
      (x y : Fin d → ℝ), 1 ≤ Q → 1 ≤ M → (∀ i j r, |c i j r| ≤ Q) →
      (∀ i, |x i| ≤ M) → (∀ i, |y i| ≤ M) →
      ∀ r : Fin d, polyL1Norm (bchPolyAux c x y m r) ≤ C * (Q * M) ^ E := by
  induction m with
  | zero =>
    refine ⟨1, le_rfl, 0, fun _ _ _ _ _ _ _ _ _ _ r ↦ ?_⟩
    simp
  | succ m ih =>
    obtain ⟨C₀, hC₀, E₀, hB₀⟩ := ih
    set D := bchDegBound d m
    set Bcoef : ℝ := (D : ℝ) + 1
    set K : ℝ := (d : ℝ) ^ 2 * Bcoef * C₀
    set C₁ : ℝ := 2 + (d : ℝ) * (K ^ d * (Bcoef * C₀)) + C₀
    set E₁ : ℕ := (d + 1) * (E₀ + 1)
    refine ⟨C₁, by
      have h1 : 0 ≤ (d : ℝ) * (K ^ d * (Bcoef * C₀)) := by positivity
      linarith, E₁, fun c Q M x y hQ hM hc hx hy r ↦ ?_⟩
    have hQM : 1 ≤ Q * M := one_le_mul_of_one_le_of_one_le hQ hM
    have hprev (j : Fin d) : polyL1Norm (bchPolyAux c x y m j) ≤ C₀ * (Q * M) ^ E₀ :=
      hB₀ c Q M x y hQ hM hc hx hy j
    have hprev' (j : Fin d) :
        polyL1Norm ((bchPolyAux c x y m j).derivative) ≤ Bcoef * C₀ * (Q * M) ^ E₀ := by
      refine (polyL1Norm_derivative_le _).trans ?_
      have hdeg : ((bchPolyAux c x y m j).natDegree : ℝ) ≤ Bcoef := by
        have := natDegree_bchPolyAux_le c x y m j
        dsimp only [Bcoef, D]; exact_mod_cast (this.trans (Nat.le_succ _))
      calc ((bchPolyAux c x y m j).natDegree : ℝ) * polyL1Norm (bchPolyAux c x y m j)
        _ ≤ Bcoef * (C₀ * (Q * M) ^ E₀) := mul_le_mul hdeg (hprev j) (polyL1Norm_nonneg _)
            (by positivity)
        _ = Bcoef * C₀ * (Q * M) ^ E₀ := by ring
    have hB_le (j : Fin d) : polyL1Norm (bchPolyAux c x y m j) ≤ Bcoef * C₀ * (Q * M) ^ E₀ := by
      have h1 : 1 ≤ Bcoef := by dsimp only [Bcoef]; linarith [Nat.cast_nonneg (α := ℝ) D]
      have hnn : 0 ≤ C₀ * (Q * M) ^ E₀ := by positivity
      nlinarith [hprev j]
    simp only [bchPolyAux_succ]
    split_ifs with hlt heq
    · have hpow : (Q * M) ^ E₀ ≤ (Q * M) ^ E₁ :=
        pow_le_pow_right₀ hQM (by dsimp only [E₁]; nlinarith)
      have hC_le : C₀ ≤ C₁ := by
        dsimp only [C₁]
        have : 0 ≤ (d : ℝ) * (K ^ d * (Bcoef * C₀)) := by positivity
        linarith
      calc polyL1Norm (bchPolyAux c x y m r)
        _ ≤ C₀ * (Q * M) ^ E₀ := hprev r
        _ ≤ C₁ * (Q * M) ^ E₁ := mul_le_mul hC_le hpow (by positivity) (by positivity)
    · refine (polyL1Norm_add_le _ _).trans ?_
      refine (add_le_add le_rfl (polyL1Norm_integratePoly_le _)).trans ?_
      refine (add_le_add le_rfl (polyL1Norm_sub_le _ _)).trans ?_
      rw [polyL1Norm_C, polyL1Norm_C]
      have hsum_le : polyL1Norm (∑ k ∈ Finset.Ico 1 d,
          Polynomial.C (algebraMap ℝ ℝ ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ))) *
            iterAdPoly c (bchPolyAux c x y m) k
              (fun j ↦ (bchPolyAux c x y m j).derivative) r) ≤
          (d : ℝ) * (K ^ d * (Bcoef * C₀)) * (Q * M) ^ E₁ := by
        refine (polyL1Norm_sum_le _ _).trans ?_
        have hterm (k : ℕ) (hk : k ∈ Finset.Ico 1 d) :
            polyL1Norm (Polynomial.C (algebraMap ℝ ℝ ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ))) *
              iterAdPoly c (bchPolyAux c x y m) k
                (fun j ↦ (bchPolyAux c x y m j).derivative) r) ≤
            K ^ d * (Bcoef * C₀) * (Q * M) ^ E₁ := by
          rw [Algebra.algebraMap_self, RingHom.id_apply, polyL1Norm_C_mul]
          have hcoef : |(-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)| ≤ 1 := by
            rw [abs_div, abs_pow, abs_neg, abs_one, one_pow,
              abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))]
            exact div_le_one_of_le₀ (by exact_mod_cast Nat.factorial_pos _) (by positivity)
          have hiter := polyL1Norm_iterAdPoly_le (by linarith) (by positivity) hc hB_le hprev' k r
          have hQ_le : Q ≤ Q * M := le_mul_of_one_le_right (by linarith) hM
          have hbase : (d : ℝ) ^ 2 * Q * (Bcoef * C₀ * (Q * M) ^ E₀) ≤
              K * (Q * M) ^ (E₀ + 1) := by
            have : K * (Q * M) ^ (E₀ + 1) =
                (d : ℝ) ^ 2 * (Q * M) * (Bcoef * C₀ * (Q * M) ^ E₀) := by
              dsimp only [K]; rw [pow_succ]; ring
            rw [this]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hQ_le (by positivity)) (by positivity)
          have hK1 : 1 ≤ K := by
            have hd1 : (1 : ℝ) ≤ (d : ℝ) := by
              exact_mod_cast Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) r.isLt)
            have hB1 : 1 ≤ Bcoef := by dsimp only [Bcoef]; linarith [Nat.cast_nonneg (α := ℝ) D]
            exact one_le_mul_of_one_le_of_one_le
              (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd1) hB1) hC₀
          have hk_le : k ≤ d := (Finset.mem_Ico.mp hk).2.le
          calc |(-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)| *
                polyL1Norm (iterAdPoly c (bchPolyAux c x y m) k
                  (fun j ↦ (bchPolyAux c x y m j).derivative) r)
            _ ≤ 1 * (((d : ℝ) ^ 2 * Q * (Bcoef * C₀ * (Q * M) ^ E₀)) ^ k *
                  (Bcoef * C₀ * (Q * M) ^ E₀)) :=
                mul_le_mul hcoef hiter (polyL1Norm_nonneg _) zero_le_one
            _ ≤ (K * (Q * M) ^ (E₀ + 1)) ^ k * (Bcoef * C₀ * (Q * M) ^ E₀) := by
                rw [one_mul]
                exact mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (by positivity) hbase k) (by positivity)
            _ = K ^ k * (Bcoef * C₀) * (Q * M) ^ (k * (E₀ + 1) + E₀) := by
                rw [mul_pow, ← pow_mul, pow_add]; ring
            _ ≤ K ^ d * (Bcoef * C₀) * (Q * M) ^ E₁ := by
                refine mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK1 hk_le)
                    (by positivity))
                  (pow_le_pow_right₀ hQM (by dsimp only [E₁]; nlinarith))
                  (by positivity) (by positivity)
        calc ∑ k ∈ Finset.Ico 1 d, _
          _ ≤ ∑ _k ∈ Finset.Ico 1 d, (K ^ d * (Bcoef * C₀) * (Q * M) ^ E₁) :=
              Finset.sum_le_sum hterm
          _ = ((Finset.Ico 1 d).card : ℝ) * (K ^ d * (Bcoef * C₀) * (Q * M) ^ E₁) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (d : ℝ) * (K ^ d * (Bcoef * C₀)) * (Q * M) ^ E₁ := by
              have hcard : ((Finset.Ico 1 d).card : ℝ) ≤ (d : ℝ) := by
                rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le d 1
              rw [show (d : ℝ) * (K ^ d * (Bcoef * C₀)) * (Q * M) ^ E₁ =
                  (d : ℝ) * (K ^ d * (Bcoef * C₀) * (Q * M) ^ E₁) by ring]
              exact mul_le_mul_of_nonneg_right hcard (by positivity)
      have hM_le : M ≤ (Q * M) ^ E₁ := by
        have hM1 : M ≤ Q * M := le_mul_of_one_le_left (by linarith) hQ
        have hE1 : 1 ≤ E₁ := by dsimp only [E₁]; nlinarith
        exact hM1.trans (le_self_pow₀ hQM (by omega))
      have h1 : |x r| + (|y r| + polyL1Norm (∑ k ∈ Finset.Ico 1 d,
          Polynomial.C (algebraMap ℝ ℝ ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ))) *
            iterAdPoly c (bchPolyAux c x y m) k
              (fun j ↦ (bchPolyAux c x y m j).derivative) r)) ≤
          2 * (Q * M) ^ E₁ + (d : ℝ) * (K ^ d * (Bcoef * C₀)) * (Q * M) ^ E₁ := by
        linarith [hx r, hy r, hM_le, hsum_le]
      have hC0 : 0 ≤ C₀ * (Q * M) ^ E₁ := by positivity
      dsimp only [C₁]; linarith
    · rw [polyL1Norm_zero]; positivity

/-- Uniform polynomial-in-$(Q, M)$ Lipschitz bound for `bchPolyAux`. -/
theorem exists_bchPolyAux_lip (d m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ E : ℕ, ∀ (c : Fin d → Fin d → Fin d → ℝ) (Q M δ : ℝ)
      (x₁ y₁ x₂ y₂ : Fin d → ℝ), 1 ≤ Q → 1 ≤ M → 0 ≤ δ → (∀ i j r, |c i j r| ≤ Q) →
      (∀ i, |x₁ i| ≤ M) → (∀ i, |y₁ i| ≤ M) →
      (∀ i, |x₂ i| ≤ M) → (∀ i, |y₂ i| ≤ M) →
      (∀ i, |x₁ i - x₂ i| ≤ δ) → (∀ i, |y₁ i - y₂ i| ≤ δ) →
      ∀ r : Fin d, polyL1Norm (bchPolyAux c x₁ y₁ m r - bchPolyAux c x₂ y₂ m r) ≤
        C * (Q * M) ^ E * δ := by
  induction m with
  | zero =>
    refine ⟨1, le_rfl, 0, fun _ _ _ δ _ _ _ _ _ _ hδ _ _ _ _ _ _ _ _ ↦ ?_⟩
    simp [hδ]
  | succ m ih =>
    obtain ⟨C_lip, hC_lip, E_lip, hLip⟩ := ih
    obtain ⟨C_b, hC_b, E_b, hBnd⟩ := exists_bchPolyAux_bound d m
    set D := bchDegBound d m
    set Bcoef : ℝ := (D : ℝ) + 1
    set K : ℝ := (d : ℝ) ^ 2 * Bcoef * C_b
    set C₁ : ℝ := 2 + (d : ℝ) * (((d : ℝ) + 1) * K ^ d * (Bcoef * C_lip)) + C_lip
    set E₁ : ℕ := d * (E_b + 1) + E_lip
    refine ⟨C₁, by
      have : 0 ≤ (d : ℝ) * (((d : ℝ) + 1) * K ^ d * (Bcoef * C_lip)) := by positivity
      linarith, E₁, fun c Q M δ x₁ y₁ x₂ y₂ hQ hM hδ hc hx₁ hy₁ hx₂ hy₂ hdx hdy r ↦ ?_⟩
    have hQM : 1 ≤ Q * M := one_le_mul_of_one_le_of_one_le hQ hM
    have hB1 : 1 ≤ Bcoef := by dsimp only [Bcoef]; linarith [Nat.cast_nonneg (α := ℝ) D]
    have hb1 (j : Fin d) : polyL1Norm (bchPolyAux c x₁ y₁ m j) ≤ Bcoef * C_b * (Q * M) ^ E_b := by
      have := hBnd c Q M x₁ y₁ hQ hM hc hx₁ hy₁ j
      have hnn : 0 ≤ C_b * (Q * M) ^ E_b := by positivity
      nlinarith
    have hb2 (j : Fin d) : polyL1Norm (bchPolyAux c x₂ y₂ m j) ≤ Bcoef * C_b * (Q * M) ^ E_b := by
      have := hBnd c Q M x₂ y₂ hQ hM hc hx₂ hy₂ j
      have hnn : 0 ≤ C_b * (Q * M) ^ E_b := by positivity
      nlinarith
    have hb1' (j : Fin d) :
        polyL1Norm ((bchPolyAux c x₁ y₁ m j).derivative) ≤ Bcoef * C_b * (Q * M) ^ E_b := by
      refine (polyL1Norm_derivative_le _).trans ?_
      have hdeg : ((bchPolyAux c x₁ y₁ m j).natDegree : ℝ) ≤ Bcoef := by
        have := natDegree_bchPolyAux_le c x₁ y₁ m j
        dsimp only [Bcoef, D]; exact_mod_cast (this.trans (Nat.le_succ _))
      calc ((bchPolyAux c x₁ y₁ m j).natDegree : ℝ) * polyL1Norm (bchPolyAux c x₁ y₁ m j)
        _ ≤ Bcoef * (C_b * (Q * M) ^ E_b) := mul_le_mul hdeg
            (hBnd c Q M x₁ y₁ hQ hM hc hx₁ hy₁ j) (polyL1Norm_nonneg _) (by positivity)
        _ = Bcoef * C_b * (Q * M) ^ E_b := by ring
    have hd_prev (j : Fin d) :
        polyL1Norm (bchPolyAux c x₁ y₁ m j - bchPolyAux c x₂ y₂ m j) ≤
          Bcoef * C_lip * (Q * M) ^ E_lip * δ := by
      have := hLip c Q M δ x₁ y₁ x₂ y₂ hQ hM hδ hc hx₁ hy₁ hx₂ hy₂ hdx hdy j
      have hnn : 0 ≤ C_lip * (Q * M) ^ E_lip * δ := by positivity
      nlinarith
    have hd_prev' (j : Fin d) :
        polyL1Norm ((bchPolyAux c x₁ y₁ m j).derivative - (bchPolyAux c x₂ y₂ m j).derivative) ≤
          Bcoef * C_lip * (Q * M) ^ E_lip * δ := by
      rw [← Polynomial.derivative_sub]
      refine (polyL1Norm_derivative_le _).trans ?_
      have hdeg : ((bchPolyAux c x₁ y₁ m j - bchPolyAux c x₂ y₂ m j).natDegree : ℝ) ≤ Bcoef := by
        have hle := (Polynomial.natDegree_sub_le _ _).trans
          (max_le (natDegree_bchPolyAux_le c x₁ y₁ m j) (natDegree_bchPolyAux_le c x₂ y₂ m j))
        dsimp only [Bcoef, D]; exact_mod_cast (hle.trans (Nat.le_succ _))
      calc _ ≤ Bcoef * (C_lip * (Q * M) ^ E_lip * δ) :=
            mul_le_mul hdeg (hLip c Q M δ x₁ y₁ x₂ y₂ hQ hM hδ hc hx₁ hy₁ hx₂ hy₂ hdx hdy j)
              (polyL1Norm_nonneg _) (by positivity)
        _ = Bcoef * C_lip * (Q * M) ^ E_lip * δ := by ring
    simp only [bchPolyAux_succ]
    split_ifs with hlt heq
    · have hpow : (Q * M) ^ E_lip ≤ (Q * M) ^ E₁ :=
        pow_le_pow_right₀ hQM (by dsimp only [E₁]; omega)
      have hC_le : C_lip ≤ C₁ := by
        dsimp only [C₁]; have : 0 ≤ (d : ℝ) * (((d : ℝ) + 1) * K ^ d * (Bcoef * C_lip)) := by
          positivity
        linarith
      calc polyL1Norm (bchPolyAux c x₁ y₁ m r - bchPolyAux c x₂ y₂ m r)
        _ ≤ C_lip * (Q * M) ^ E_lip * δ :=
            hLip c Q M δ x₁ y₁ x₂ y₂ hQ hM hδ hc hx₁ hy₁ hx₂ hy₂ hdx hdy r
        _ ≤ C₁ * (Q * M) ^ E₁ * δ := mul_le_mul_of_nonneg_right
            (mul_le_mul hC_le hpow (by positivity) (by positivity)) hδ
    · set P₁ := Polynomial.C (y₁ r) - ∑ k ∈ Finset.Ico 1 d,
          Polynomial.C (algebraMap ℝ ℝ ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ))) *
            iterAdPoly c (bchPolyAux c x₁ y₁ m) k
              (fun j ↦ (bchPolyAux c x₁ y₁ m j).derivative) r
      set P₂ := Polynomial.C (y₂ r) - ∑ k ∈ Finset.Ico 1 d,
          Polynomial.C (algebraMap ℝ ℝ ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ))) *
            iterAdPoly c (bchPolyAux c x₂ y₂ m) k
              (fun j ↦ (bchPolyAux c x₂ y₂ m j).derivative) r
      have hsplit : (Polynomial.C (x₁ r) + integratePoly P₁) -
          (Polynomial.C (x₂ r) + integratePoly P₂) =
          Polynomial.C (x₁ r - x₂ r) + integratePoly (P₁ - P₂) := by
        rw [map_sub Polynomial.C, integratePoly_sub P₁ P₂]; ring
      rw [hsplit]
      refine (polyL1Norm_add_le _ _).trans ?_
      rw [polyL1Norm_C]
      refine (add_le_add le_rfl (polyL1Norm_integratePoly_le _)).trans ?_
      have hPsub : P₁ - P₂ = Polynomial.C (y₁ r - y₂ r) - ∑ k ∈ Finset.Ico 1 d,
          Polynomial.C (algebraMap ℝ ℝ ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ))) *
            (iterAdPoly c (bchPolyAux c x₁ y₁ m) k
              (fun j ↦ (bchPolyAux c x₁ y₁ m j).derivative) r -
             iterAdPoly c (bchPolyAux c x₂ y₂ m) k
              (fun j ↦ (bchPolyAux c x₂ y₂ m j).derivative) r) := by
        dsimp only [P₁, P₂]
        rw [sub_sub_sub_comm, ← map_sub Polynomial.C, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hPsub]
      refine (add_le_add le_rfl (polyL1Norm_sub_le _ _)).trans ?_
      rw [polyL1Norm_C]
      have hsum_le : polyL1Norm (∑ k ∈ Finset.Ico 1 d,
          Polynomial.C (algebraMap ℝ ℝ ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ))) *
            (iterAdPoly c (bchPolyAux c x₁ y₁ m) k
              (fun j ↦ (bchPolyAux c x₁ y₁ m j).derivative) r -
             iterAdPoly c (bchPolyAux c x₂ y₂ m) k
              (fun j ↦ (bchPolyAux c x₂ y₂ m j).derivative) r)) ≤
          (d : ℝ) * (((d : ℝ) + 1) * K ^ d * (Bcoef * C_lip)) * (Q * M) ^ E₁ * δ := by
        refine (polyL1Norm_sum_le _ _).trans ?_
        have hterm (k : ℕ) (hk : k ∈ Finset.Ico 1 d) :
            polyL1Norm (Polynomial.C (algebraMap ℝ ℝ ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ))) *
              (iterAdPoly c (bchPolyAux c x₁ y₁ m) k
                (fun j ↦ (bchPolyAux c x₁ y₁ m j).derivative) r -
               iterAdPoly c (bchPolyAux c x₂ y₂ m) k
                (fun j ↦ (bchPolyAux c x₂ y₂ m j).derivative) r)) ≤
            ((d : ℝ) + 1) * K ^ d * (Bcoef * C_lip) * (Q * M) ^ E₁ * δ := by
          rw [Algebra.algebraMap_self, RingHom.id_apply, polyL1Norm_C_mul]
          have hcoef : |(-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)| ≤ 1 := by
            rw [abs_div, abs_pow, abs_neg, abs_one, one_pow,
              abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))]
            exact div_le_one_of_le₀ (by exact_mod_cast Nat.factorial_pos _) (by positivity)
          have hiter := polyL1Norm_iterAdPoly_sub_le (by linarith) (by positivity) (by positivity)
            hc hb1 hb2 hb1' hd_prev hd_prev' k r
          have hQ_le : Q ≤ Q * M := le_mul_of_one_le_right (by linarith) hM
          have hbase : (d : ℝ) ^ 2 * Q * (Bcoef * C_b * (Q * M) ^ E_b) ≤
              K * (Q * M) ^ (E_b + 1) := by
            have : K * (Q * M) ^ (E_b + 1) =
                (d : ℝ) ^ 2 * (Q * M) * (Bcoef * C_b * (Q * M) ^ E_b) := by
              dsimp only [K]; rw [pow_succ]; ring
            rw [this]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hQ_le (by positivity)) (by positivity)
          have hK1 : 1 ≤ K := by
            have hd1 : (1 : ℝ) ≤ (d : ℝ) := by
              exact_mod_cast Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) r.isLt)
            exact one_le_mul_of_one_le_of_one_le
              (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd1) hB1) hC_b
          have hk_le : k ≤ d := (Finset.mem_Ico.mp hk).2.le
          have hk_cast : (k : ℝ) + 1 ≤ (d : ℝ) + 1 := by
            exact_mod_cast Nat.add_le_add_right hk_le 1
          calc |(-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)| * _
            _ ≤ 1 * (((k : ℝ) + 1) * ((d : ℝ) ^ 2 * Q * (Bcoef * C_b * (Q * M) ^ E_b)) ^ k *
                  (Bcoef * C_lip * (Q * M) ^ E_lip * δ)) :=
                mul_le_mul hcoef hiter (polyL1Norm_nonneg _) zero_le_one
            _ ≤ ((d : ℝ) + 1) * (K * (Q * M) ^ (E_b + 1)) ^ k *
                  (Bcoef * C_lip * (Q * M) ^ E_lip * δ) := by
                rw [one_mul]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul hk_cast (pow_le_pow_left₀ (by positivity) hbase k)
                    (by positivity) (by positivity)) (by positivity)
            _ = ((d : ℝ) + 1) * K ^ k * (Bcoef * C_lip) *
                  (Q * M) ^ (k * (E_b + 1) + E_lip) * δ := by
                rw [mul_pow, ← pow_mul, pow_add]; ring
            _ ≤ ((d : ℝ) + 1) * K ^ d * (Bcoef * C_lip) * (Q * M) ^ E₁ * δ := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK1 hk_le) (by positivity))
                    (by positivity))
                  (pow_le_pow_right₀ hQM (by dsimp only [E₁]; nlinarith))
                  (by positivity) (by positivity)) hδ
        calc ∑ k ∈ Finset.Ico 1 d, _
          _ ≤ ∑ _k ∈ Finset.Ico 1 d, (((d : ℝ) + 1) * K ^ d * (Bcoef * C_lip) *
                (Q * M) ^ E₁ * δ) := Finset.sum_le_sum hterm
          _ = ((Finset.Ico 1 d).card : ℝ) * (((d : ℝ) + 1) * K ^ d * (Bcoef * C_lip) *
                (Q * M) ^ E₁ * δ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (d : ℝ) * (((d : ℝ) + 1) * K ^ d * (Bcoef * C_lip)) * (Q * M) ^ E₁ * δ := by
              have hcard : ((Finset.Ico 1 d).card : ℝ) ≤ (d : ℝ) := by
                rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le d 1
              have h1 : ((Finset.Ico 1 d).card : ℝ) * (((d : ℝ) + 1) * K ^ d * (Bcoef * C_lip) *
                  (Q * M) ^ E₁ * δ) ≤
                  (d : ℝ) * (((d : ℝ) + 1) * K ^ d * (Bcoef * C_lip) * (Q * M) ^ E₁ * δ) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
              linarith
      have h1 : 1 ≤ (Q * M) ^ E₁ := one_le_pow₀ hQM
      have h2 : δ ≤ (Q * M) ^ E₁ * δ := by nlinarith
      have hC0 : 0 ≤ C_lip * (Q * M) ^ E₁ * δ := by positivity
      dsimp only [C₁]
      linarith [hdx r, hdy r, hsum_le, h2, hC0]
    · rw [sub_self, polyL1Norm_zero]; positivity

theorem exists_bchCoord_bound (d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ E : ℕ, ∀ (c : Fin d → Fin d → Fin d → ℝ) (Q M : ℝ)
      (x y : Fin d → ℝ), 1 ≤ Q → 1 ≤ M → (∀ i j r, |c i j r| ≤ Q) →
      (∀ i, |x i| ≤ M) → (∀ i, |y i| ≤ M) →
      ∀ r : Fin d, |bchCoord c x y r| ≤ C * (Q * M) ^ E := by
  obtain ⟨C, hC, E, hB⟩ := exists_bchPolyAux_bound d d
  exact ⟨C, hC, E, fun c Q M x y hQ hM hc hx hy r ↦
    (abs_eval_one_le_polyL1Norm _).trans (hB c Q M x y hQ hM hc hx hy r)⟩

theorem exists_bchCoord_lip (d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ E : ℕ, ∀ (c : Fin d → Fin d → Fin d → ℝ) (Q M δ : ℝ)
      (x₁ y₁ x₂ y₂ : Fin d → ℝ), 1 ≤ Q → 1 ≤ M → 0 ≤ δ → (∀ i j r, |c i j r| ≤ Q) →
      (∀ i, |x₁ i| ≤ M) → (∀ i, |y₁ i| ≤ M) →
      (∀ i, |x₂ i| ≤ M) → (∀ i, |y₂ i| ≤ M) →
      (∀ i, |x₁ i - x₂ i| ≤ δ) → (∀ i, |y₁ i - y₂ i| ≤ δ) →
      ∀ r : Fin d, |bchCoord c x₁ y₁ r - bchCoord c x₂ y₂ r| ≤ C * (Q * M) ^ E * δ := by
  obtain ⟨C, hC, E, hL⟩ := exists_bchPolyAux_lip d d
  refine ⟨C, hC, E, fun c Q M δ x₁ y₁ x₂ y₂ hQ hM hδ hc hx₁ hy₁ hx₂ hy₂ hdx hdy r ↦ ?_⟩
  rw [bchCoord_def, bchCoord_def, ← Polynomial.eval_sub]
  exact (abs_eval_one_le_polyL1Norm _).trans
    (hL c Q M δ x₁ y₁ x₂ y₂ hQ hM hδ hc hx₁ hy₁ hx₂ hy₂ hdx hdy r)

theorem exists_malcevToExpAux_bound (d m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ E : ℕ, ∀ (c : Fin d → Fin d → Fin d → ℝ) (Q M : ℝ) (t : Fin d → ℝ),
      1 ≤ Q → 1 ≤ M → (∀ i j r, |c i j r| ≤ Q) → (∀ i, |t i| ≤ M) →
      ∀ r : Fin d, |malcevToExpAux c t m r| ≤ C * (Q * M) ^ E := by
  obtain ⟨Cb, hCb, Eb, hB⟩ := exists_bchCoord_bound d
  induction m with
  | zero => exact ⟨1, le_rfl, 0, fun _ _ _ _ _ _ _ _ _ ↦ by simp⟩
  | succ m ih =>
    obtain ⟨C₀, hC₀, E₀, hB₀⟩ := ih
    refine ⟨Cb * C₀ ^ (Eb + 1), by
      have : 1 ≤ C₀ ^ (Eb + 1) := one_le_pow₀ hC₀; nlinarith,
      Eb * (E₀ + 2) + E₀, fun c Q M t hQ hM hc ht r ↦ ?_⟩
    have hQM : 1 ≤ Q * M := one_le_mul_of_one_le_of_one_le hQ hM
    simp only [malcevToExpAux_succ]
    split_ifs with hm
    · set M₁ : ℝ := C₀ * (Q * M) ^ (E₀ + 1)
      have hM₁ : 1 ≤ M₁ := one_le_mul_of_one_le_of_one_le hC₀ (one_le_pow₀ hQM)
      have h1 (i : Fin d) : |malcevToExpAux c t m i| ≤ M₁ :=
        (hB₀ c Q M t hQ hM hc ht i).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hQM (Nat.le_succ E₀)) (by positivity))
      have h2 (i : Fin d) :
          |Pi.single (M := fun _ : Fin d ↦ ℝ) ⟨m, hm⟩ (t ⟨m, hm⟩) i| ≤ M₁ := by
        by_cases hi : i = ⟨m, hm⟩
        · subst hi; rw [Pi.single_eq_same]
          have hM_le : M ≤ (Q * M) ^ (E₀ + 1) :=
            (le_mul_of_one_le_left (by linarith) hQ).trans (le_self_pow₀ hQM (Nat.succ_ne_zero _))
          exact (ht _).trans (hM_le.trans (le_mul_of_one_le_left (by positivity) hC₀))
        · rw [Pi.single_eq_of_ne hi, abs_zero]; linarith
      have hQM₁ : Q * M₁ ≤ C₀ * (Q * M) ^ (E₀ + 2) := by
        have hQ_le : Q ≤ Q * M := le_mul_of_one_le_right (by linarith) hM
        calc Q * M₁ = C₀ * (Q * (Q * M) ^ (E₀ + 1)) := by dsimp only [M₁]; ring
          _ ≤ C₀ * ((Q * M) * (Q * M) ^ (E₀ + 1)) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hQ_le (by positivity)) (by positivity)
          _ = C₀ * (Q * M) ^ (E₀ + 2) := by rw [← pow_succ']
      calc |bchCoord c (malcevToExpAux c t m)
              (Pi.single (M := fun _ : Fin d ↦ ℝ) ⟨m, hm⟩ (t ⟨m, hm⟩)) r|
        _ ≤ Cb * (Q * M₁) ^ Eb := hB c Q M₁ _ _ hQ hM₁ hc h1 h2 r
        _ ≤ Cb * (C₀ * (Q * M) ^ (E₀ + 2)) ^ Eb :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hQM₁ Eb) (by positivity)
        _ = Cb * C₀ ^ Eb * (Q * M) ^ (Eb * (E₀ + 2)) := by rw [mul_pow, ← pow_mul]; ring
        _ ≤ Cb * C₀ ^ (Eb + 1) * (Q * M) ^ (Eb * (E₀ + 2) + E₀) := mul_le_mul
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC₀ (Nat.le_succ Eb)) (by positivity))
            (pow_le_pow_right₀ hQM (Nat.le_add_right _ _)) (by positivity) (by positivity)
    · have hC_le : C₀ ≤ Cb * C₀ ^ (Eb + 1) :=
        (le_self_pow₀ hC₀ (Nat.succ_ne_zero _)).trans (le_mul_of_one_le_left (by positivity) hCb)
      exact (hB₀ c Q M t hQ hM hc ht r).trans
        (mul_le_mul hC_le (pow_le_pow_right₀ hQM (Nat.le_add_left _ _))
          (by positivity) (by positivity))

theorem exists_malcevToExpAux_lip (d m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ E : ℕ, ∀ (c : Fin d → Fin d → Fin d → ℝ) (Q M δ : ℝ)
      (t₁ t₂ : Fin d → ℝ), 1 ≤ Q → 1 ≤ M → 0 ≤ δ → (∀ i j r, |c i j r| ≤ Q) →
      (∀ i, |t₁ i| ≤ M) → (∀ i, |t₂ i| ≤ M) → (∀ i, |t₁ i - t₂ i| ≤ δ) →
      ∀ r : Fin d, |malcevToExpAux c t₁ m r - malcevToExpAux c t₂ m r| ≤ C * (Q * M) ^ E * δ := by
  obtain ⟨Cl, hCl, El, hL⟩ := exists_bchCoord_lip d
  induction m with
  | zero => exact ⟨1, le_rfl, 0, fun _ _ _ δ _ _ _ _ hδ _ _ _ _ _ ↦ by simp [hδ]⟩
  | succ m ih =>
    obtain ⟨C₀, hC₀, E₀, hL₀⟩ := ih
    obtain ⟨Cb, hCb, Eb, hB⟩ := exists_malcevToExpAux_bound d m
    refine ⟨Cl * Cb ^ El * C₀,
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCl (one_le_pow₀ hCb)) hC₀,
      El * (Eb + 2) + E₀, fun c Q M δ t₁ t₂ hQ hM hδ hc ht₁ ht₂ hdt r ↦ ?_⟩
    have hQM : 1 ≤ Q * M := one_le_mul_of_one_le_of_one_le hQ hM
    simp only [malcevToExpAux_succ]
    split_ifs with hm
    · set M₁ : ℝ := Cb * (Q * M) ^ (Eb + 1)
      have hM₁ : 1 ≤ M₁ := one_le_mul_of_one_le_of_one_le hCb (one_le_pow₀ hQM)
      have hM_le : M ≤ M₁ :=
        ((le_mul_of_one_le_left (by linarith) hQ).trans
          (le_self_pow₀ hQM (Nat.succ_ne_zero _))).trans (le_mul_of_one_le_left (by positivity) hCb)
      have hb1 (i : Fin d) : |malcevToExpAux c t₁ m i| ≤ M₁ :=
        (hB c Q M t₁ hQ hM hc ht₁ i).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQM (Nat.le_succ Eb)) (by positivity))
      have hb2 (i : Fin d) : |malcevToExpAux c t₂ m i| ≤ M₁ :=
        (hB c Q M t₂ hQ hM hc ht₂ i).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQM (Nat.le_succ Eb)) (by positivity))
      have hs1 (i : Fin d) : |Pi.single (M := fun _ : Fin d ↦ ℝ) ⟨m, hm⟩ (t₁ ⟨m, hm⟩) i| ≤ M₁ := by
        by_cases hi : i = ⟨m, hm⟩
        · subst hi; rw [Pi.single_eq_same]; exact (ht₁ _).trans hM_le
        · rw [Pi.single_eq_of_ne hi, abs_zero]; linarith
      have hs2 (i : Fin d) : |Pi.single (M := fun _ : Fin d ↦ ℝ) ⟨m, hm⟩ (t₂ ⟨m, hm⟩) i| ≤ M₁ := by
        by_cases hi : i = ⟨m, hm⟩
        · subst hi; rw [Pi.single_eq_same]; exact (ht₂ _).trans hM_le
        · rw [Pi.single_eq_of_ne hi, abs_zero]; linarith
      set δ₁ : ℝ := C₀ * (Q * M) ^ E₀ * δ
      have hδ₁ : 0 ≤ δ₁ := by positivity
      have hd1 (i : Fin d) : |malcevToExpAux c t₁ m i - malcevToExpAux c t₂ m i| ≤ δ₁ :=
        hL₀ c Q M δ t₁ t₂ hQ hM hδ hc ht₁ ht₂ hdt i
      have hd2 (i : Fin d) : |Pi.single (M := fun _ : Fin d ↦ ℝ) ⟨m, hm⟩ (t₁ ⟨m, hm⟩) i -
          Pi.single (M := fun _ : Fin d ↦ ℝ) ⟨m, hm⟩ (t₂ ⟨m, hm⟩) i| ≤ δ₁ := by
        by_cases hi : i = ⟨m, hm⟩
        · subst hi; rw [Pi.single_eq_same, Pi.single_eq_same]
          have h1 : 1 ≤ C₀ * (Q * M) ^ E₀ := one_le_mul_of_one_le_of_one_le hC₀ (one_le_pow₀ hQM)
          exact (hdt _).trans (by dsimp only [δ₁]; nlinarith)
        · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi, sub_self, abs_zero]; exact hδ₁
      have hQM₁ : Q * M₁ ≤ Cb * (Q * M) ^ (Eb + 2) := by
        have hQ_le : Q ≤ Q * M := le_mul_of_one_le_right (by linarith) hM
        calc Q * M₁ = Cb * (Q * (Q * M) ^ (Eb + 1)) := by dsimp only [M₁]; ring
          _ ≤ Cb * ((Q * M) * (Q * M) ^ (Eb + 1)) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hQ_le (by positivity)) (by positivity)
          _ = Cb * (Q * M) ^ (Eb + 2) := by rw [← pow_succ']
      calc |bchCoord c (malcevToExpAux c t₁ m)
              (Pi.single (M := fun _ : Fin d ↦ ℝ) ⟨m, hm⟩ (t₁ ⟨m, hm⟩)) r -
            bchCoord c (malcevToExpAux c t₂ m)
              (Pi.single (M := fun _ : Fin d ↦ ℝ) ⟨m, hm⟩ (t₂ ⟨m, hm⟩)) r|
        _ ≤ Cl * (Q * M₁) ^ El * δ₁ := hL c Q M₁ δ₁ _ _ _ _ hQ hM₁ hδ₁ hc hb1 hs1 hb2 hs2 hd1 hd2 r
        _ ≤ Cl * (Cb * (Q * M) ^ (Eb + 2)) ^ El * (C₀ * (Q * M) ^ E₀ * δ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hQM₁ El) (by positivity))
              hδ₁
        _ = Cl * Cb ^ El * C₀ * (Q * M) ^ (El * (Eb + 2) + E₀) * δ := by
            rw [mul_pow, ← pow_mul, pow_add]; ring
    · have hC_le : C₀ ≤ Cl * Cb ^ El * C₀ := by
        have h1 : 1 ≤ Cl * Cb ^ El := one_le_mul_of_one_le_of_one_le hCl (one_le_pow₀ hCb)
        nlinarith
      exact (hL₀ c Q M δ t₁ t₂ hQ hM hδ hc ht₁ ht₂ hdt r).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul hC_le (pow_le_pow_right₀ hQM (Nat.le_add_left _ _))
          (by positivity) (by positivity)) hδ)

theorem exists_malcevToExp_bound (d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ E : ℕ, ∀ (c : Fin d → Fin d → Fin d → ℝ) (Q M : ℝ) (t : Fin d → ℝ),
      1 ≤ Q → 1 ≤ M → (∀ i j r, |c i j r| ≤ Q) → (∀ i, |t i| ≤ M) →
      ∀ r : Fin d, |malcevToExp c t r| ≤ C * (Q * M) ^ E :=
  exists_malcevToExpAux_bound d d

theorem exists_malcevToExp_lip (d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ E : ℕ, ∀ (c : Fin d → Fin d → Fin d → ℝ) (Q M δ : ℝ)
      (t₁ t₂ : Fin d → ℝ), 1 ≤ Q → 1 ≤ M → 0 ≤ δ → (∀ i j r, |c i j r| ≤ Q) →
      (∀ i, |t₁ i| ≤ M) → (∀ i, |t₂ i| ≤ M) → (∀ i, |t₁ i - t₂ i| ≤ δ) →
      ∀ r : Fin d, |malcevToExp c t₁ r - malcevToExp c t₂ r| ≤ C * (Q * M) ^ E * δ :=
  exists_malcevToExpAux_lip d d

theorem exists_expToMalcevAux_bound (d m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ E : ℕ, ∀ (c : Fin d → Fin d → Fin d → ℝ) (Q M : ℝ) (x : Fin d → ℝ),
      1 ≤ Q → 1 ≤ M → (∀ i j r, |c i j r| ≤ Q) → (∀ i, |x i| ≤ M) →
      ∀ r : Fin d, |expToMalcevAux c x m r| ≤ C * (Q * M) ^ E := by
  induction m with
  | zero => exact ⟨1, le_rfl, 0, fun _ _ _ _ _ _ _ _ _ ↦ by simp⟩
  | succ m ih =>
    obtain ⟨C₀, hC₀, E₀, hB₀⟩ := ih
    obtain ⟨Cm, hCm, Em, hBm⟩ := exists_malcevToExpAux_bound d m
    refine ⟨1 + Cm * C₀ ^ Em + C₀, by
        have : 0 ≤ Cm * C₀ ^ Em := by positivity
        linarith,
      Em * (E₀ + 1) + E₀ + 1, fun c Q M x hQ hM hc hx r ↦ ?_⟩
    have hQM : 1 ≤ Q * M := one_le_mul_of_one_le_of_one_le hQ hM
    simp only [expToMalcevAux_succ]
    split_ifs with hlt heq
    · refine (hB₀ c Q M x hQ hM hc hx r).trans (mul_le_mul ?_
        (pow_le_pow_right₀ hQM (by omega)) (by positivity) (by positivity))
      have : 0 ≤ Cm * C₀ ^ Em := by positivity
      linarith
    · set M₁ : ℝ := C₀ * (Q * M) ^ E₀
      have hM₁ : 1 ≤ M₁ := one_le_mul_of_one_le_of_one_le hC₀ (one_le_pow₀ hQM)
      have hQM₁ : Q * M₁ ≤ C₀ * (Q * M) ^ (E₀ + 1) := by
        have hQ_le : Q ≤ Q * M := le_mul_of_one_le_right (by linarith) hM
        calc Q * M₁ = C₀ * (Q * (Q * M) ^ E₀) := by dsimp only [M₁]; ring
          _ ≤ C₀ * ((Q * M) * (Q * M) ^ E₀) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hQ_le (by positivity)) (by positivity)
          _ = C₀ * (Q * M) ^ (E₀ + 1) := by rw [← pow_succ']
      have h1 : |x r| ≤ (Q * M) ^ (Em * (E₀ + 1) + E₀ + 1) :=
        (hx r).trans ((le_mul_of_one_le_left (by linarith) hQ).trans
          (le_self_pow₀ hQM (Nat.succ_ne_zero _)))
      have h2 : |malcevToExpAux c (expToMalcevAux c x m) m r| ≤
          Cm * C₀ ^ Em * (Q * M) ^ (Em * (E₀ + 1) + E₀ + 1) := calc
        _ ≤ Cm * (Q * M₁) ^ Em := hBm c Q M₁ _ hQ hM₁ hc (hB₀ c Q M x hQ hM hc hx) r
        _ ≤ Cm * (C₀ * (Q * M) ^ (E₀ + 1)) ^ Em :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hQM₁ Em) (by positivity)
        _ = Cm * C₀ ^ Em * (Q * M) ^ (Em * (E₀ + 1)) := by rw [mul_pow, ← pow_mul]; ring
        _ ≤ Cm * C₀ ^ Em * (Q * M) ^ (Em * (E₀ + 1) + E₀ + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQM (by omega)) (by positivity)
      have h3 : 0 ≤ C₀ * (Q * M) ^ (Em * (E₀ + 1) + E₀ + 1) := by positivity
      linarith [abs_sub (x r) (malcevToExpAux c (expToMalcevAux c x m) m r)]
    · rw [abs_zero]; positivity

theorem exists_expToMalcevAux_lip (d m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ E : ℕ, ∀ (c : Fin d → Fin d → Fin d → ℝ) (Q M δ : ℝ)
      (x₁ x₂ : Fin d → ℝ), 1 ≤ Q → 1 ≤ M → 0 ≤ δ → (∀ i j r, |c i j r| ≤ Q) →
      (∀ i, |x₁ i| ≤ M) → (∀ i, |x₂ i| ≤ M) → (∀ i, |x₁ i - x₂ i| ≤ δ) →
      ∀ r : Fin d, |expToMalcevAux c x₁ m r - expToMalcevAux c x₂ m r| ≤ C * (Q * M) ^ E * δ := by
  induction m with
  | zero => exact ⟨1, le_rfl, 0, fun _ _ _ δ _ _ _ _ hδ _ _ _ _ _ ↦ by simp [hδ]⟩
  | succ m ih =>
    obtain ⟨C₀, hC₀, E₀, hL₀⟩ := ih
    obtain ⟨Cb, hCb, Eb, hB⟩ := exists_expToMalcevAux_bound d m
    obtain ⟨Cl, hCl, El, hLm⟩ := exists_malcevToExpAux_lip d m
    refine ⟨1 + Cl * Cb ^ El * C₀ + C₀, by
        have : 0 ≤ Cl * Cb ^ El * C₀ := by positivity
        linarith,
      El * (Eb + 1) + E₀, fun c Q M δ x₁ x₂ hQ hM hδ hc hx₁ hx₂ hdx r ↦ ?_⟩
    have hQM : 1 ≤ Q * M := one_le_mul_of_one_le_of_one_le hQ hM
    simp only [expToMalcevAux_succ]
    split_ifs with hlt heq
    · refine (hL₀ c Q M δ x₁ x₂ hQ hM hδ hc hx₁ hx₂ hdx r).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul ?_
          (pow_le_pow_right₀ hQM (Nat.le_add_left _ _)) (by positivity) (by positivity)) hδ)
      have : 0 ≤ Cl * Cb ^ El * C₀ := by positivity
      linarith
    · set M₁ : ℝ := Cb * (Q * M) ^ Eb
      have hM₁ : 1 ≤ M₁ := one_le_mul_of_one_le_of_one_le hCb (one_le_pow₀ hQM)
      have hQM₁ : Q * M₁ ≤ Cb * (Q * M) ^ (Eb + 1) := by
        have hQ_le : Q ≤ Q * M := le_mul_of_one_le_right (by linarith) hM
        calc Q * M₁ = Cb * (Q * (Q * M) ^ Eb) := by dsimp only [M₁]; ring
          _ ≤ Cb * ((Q * M) * (Q * M) ^ Eb) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hQ_le (by positivity)) (by positivity)
          _ = Cb * (Q * M) ^ (Eb + 1) := by rw [← pow_succ']
      set δ₁ : ℝ := C₀ * (Q * M) ^ E₀ * δ
      have hδ₁ : 0 ≤ δ₁ := by positivity
      have h2 : |malcevToExpAux c (expToMalcevAux c x₁ m) m r -
          malcevToExpAux c (expToMalcevAux c x₂ m) m r| ≤
          Cl * Cb ^ El * C₀ * (Q * M) ^ (El * (Eb + 1) + E₀) * δ := calc
        _ ≤ Cl * (Q * M₁) ^ El * δ₁ := hLm c Q M₁ δ₁ _ _ hQ hM₁ hδ₁ hc
            (hB c Q M x₁ hQ hM hc hx₁) (hB c Q M x₂ hQ hM hc hx₂)
            (hL₀ c Q M δ x₁ x₂ hQ hM hδ hc hx₁ hx₂ hdx) r
        _ ≤ Cl * (Cb * (Q * M) ^ (Eb + 1)) ^ El * (C₀ * (Q * M) ^ E₀ * δ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hQM₁ El) (by positivity)) hδ₁
        _ = Cl * Cb ^ El * C₀ * (Q * M) ^ (El * (Eb + 1) + E₀) * δ := by
            rw [mul_pow, ← pow_mul, pow_add]; ring
      have htri : |(x₁ r - malcevToExpAux c (expToMalcevAux c x₁ m) m r) -
          (x₂ r - malcevToExpAux c (expToMalcevAux c x₂ m) m r)| ≤
          |x₁ r - x₂ r| + |malcevToExpAux c (expToMalcevAux c x₁ m) m r -
            malcevToExpAux c (expToMalcevAux c x₂ m) m r| := by
        have : (x₁ r - malcevToExpAux c (expToMalcevAux c x₁ m) m r) -
            (x₂ r - malcevToExpAux c (expToMalcevAux c x₂ m) m r) =
            (x₁ r - x₂ r) - (malcevToExpAux c (expToMalcevAux c x₁ m) m r -
              malcevToExpAux c (expToMalcevAux c x₂ m) m r) := by ring
        rw [this]; exact abs_sub _ _
      have h1 : δ ≤ (Q * M) ^ (El * (Eb + 1) + E₀) * δ := by
        have := one_le_pow₀ (n := El * (Eb + 1) + E₀) hQM; nlinarith
      have h3 : 0 ≤ C₀ * (Q * M) ^ (El * (Eb + 1) + E₀) * δ := by positivity
      linarith [htri, hdx r, h1, h2, h3]
    · rw [sub_self, abs_zero]; positivity

theorem exists_expToMalcev_bound (d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ E : ℕ, ∀ (c : Fin d → Fin d → Fin d → ℝ) (Q M : ℝ) (x : Fin d → ℝ),
      1 ≤ Q → 1 ≤ M → (∀ i j r, |c i j r| ≤ Q) → (∀ i, |x i| ≤ M) →
      ∀ r : Fin d, |expToMalcev c x r| ≤ C * (Q * M) ^ E :=
  exists_expToMalcevAux_bound d d

theorem exists_expToMalcev_lip (d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ E : ℕ, ∀ (c : Fin d → Fin d → Fin d → ℝ) (Q M δ : ℝ)
      (x₁ x₂ : Fin d → ℝ), 1 ≤ Q → 1 ≤ M → 0 ≤ δ → (∀ i j r, |c i j r| ≤ Q) →
      (∀ i, |x₁ i| ≤ M) → (∀ i, |x₂ i| ≤ M) → (∀ i, |x₁ i - x₂ i| ≤ δ) →
      ∀ r : Fin d, |expToMalcev c x₁ r - expToMalcev c x₂ r| ≤ C * (Q * M) ^ E * δ :=
  exists_expToMalcevAux_lip d d

private lemma comp_bound_aux {Q M C₁ C₂ : ℝ} {E₁ E₂ : ℕ}
    (hQ : 1 ≤ Q) (hM : 1 ≤ M) (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂) :
    C₂ * (Q * (C₁ * (Q * M) ^ E₁)) ^ E₂ ≤ C₂ * C₁ ^ E₂ * (Q * M) ^ (E₂ * (E₁ + 1)) := by
  have hQ_le : Q ≤ Q * M := le_mul_of_one_le_right (by linarith) hM
  have hQM₁ : Q * (C₁ * (Q * M) ^ E₁) ≤ C₁ * (Q * M) ^ (E₁ + 1) := by
    calc Q * (C₁ * (Q * M) ^ E₁) = C₁ * (Q * (Q * M) ^ E₁) := by ring
      _ ≤ C₁ * ((Q * M) * (Q * M) ^ E₁) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hQ_le (by positivity)) (by positivity)
      _ = C₁ * (Q * M) ^ (E₁ + 1) := by rw [← pow_succ']
  calc C₂ * (Q * (C₁ * (Q * M) ^ E₁)) ^ E₂
    _ ≤ C₂ * (C₁ * (Q * M) ^ (E₁ + 1)) ^ E₂ :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hQM₁ E₂) (by positivity)
    _ = C₂ * C₁ ^ E₂ * (Q * M) ^ (E₂ * (E₁ + 1)) := by rw [mul_pow, ← pow_mul]; ring

theorem exists_malcevMul_bound (d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ E : ℕ, ∀ (c : Fin d → Fin d → Fin d → ℝ) (Q M : ℝ)
      (t u : Fin d → ℝ), 1 ≤ Q → 1 ≤ M → (∀ i j r, |c i j r| ≤ Q) →
      (∀ i, |t i| ≤ M) → (∀ i, |u i| ≤ M) →
      ∀ r : Fin d, |malcevMul c t u r| ≤ C * (Q * M) ^ E := by
  obtain ⟨C₁, hC₁, E₁, hB₁⟩ := exists_malcevToExp_bound d
  obtain ⟨C₂, hC₂, E₂, hB₂⟩ := exists_bchCoord_bound d
  obtain ⟨C₃, hC₃, E₃, hB₃⟩ := exists_expToMalcev_bound d
  set C₁₂ := C₂ * C₁ ^ E₂
  set E₁₂ := E₂ * (E₁ + 1)
  have hC₁₂ : 1 ≤ C₁₂ := one_le_mul_of_one_le_of_one_le hC₂ (one_le_pow₀ hC₁)
  refine ⟨C₃ * C₁₂ ^ E₃, one_le_mul_of_one_le_of_one_le hC₃ (one_le_pow₀ hC₁₂),
    E₃ * (E₁₂ + 1), fun c Q M t u hQ hM hc ht hu r ↦ ?_⟩
  have hQM : 1 ≤ Q * M := one_le_mul_of_one_le_of_one_le hQ hM
  set M₁ := C₁ * (Q * M) ^ E₁
  have hM₁ : 1 ≤ M₁ := one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ hQM)
  set M₂ := C₁₂ * (Q * M) ^ E₁₂
  have hM₂ : 1 ≤ M₂ := one_le_mul_of_one_le_of_one_le hC₁₂ (one_le_pow₀ hQM)
  have hb2 (i : Fin d) : |bchCoord c (malcevToExp c t) (malcevToExp c u) i| ≤ M₂ :=
    (hB₂ c Q M₁ _ _ hQ hM₁ hc (hB₁ c Q M t hQ hM hc ht) (hB₁ c Q M u hQ hM hc hu) i).trans
      (comp_bound_aux hQ hM hC₁ hC₂)
  exact (hB₃ c Q M₂ _ hQ hM₂ hc hb2 r).trans (comp_bound_aux hQ hM hC₁₂ hC₃)

theorem exists_malcevMul_lip (d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ E : ℕ, ∀ (c : Fin d → Fin d → Fin d → ℝ) (Q M δ : ℝ)
      (t₁ u₁ t₂ u₂ : Fin d → ℝ), 1 ≤ Q → 1 ≤ M → 0 ≤ δ → (∀ i j r, |c i j r| ≤ Q) →
      (∀ i, |t₁ i| ≤ M) → (∀ i, |u₁ i| ≤ M) → (∀ i, |t₂ i| ≤ M) → (∀ i, |u₂ i| ≤ M) →
      (∀ i, |t₁ i - t₂ i| ≤ δ) → (∀ i, |u₁ i - u₂ i| ≤ δ) →
      ∀ r : Fin d, |malcevMul c t₁ u₁ r - malcevMul c t₂ u₂ r| ≤ C * (Q * M) ^ E * δ := by
  obtain ⟨Cb₁, hCb₁, Eb₁, hB₁⟩ := exists_malcevToExp_bound d
  obtain ⟨Cl₁, hCl₁, El₁, hL₁⟩ := exists_malcevToExp_lip d
  obtain ⟨Cb₂, hCb₂, Eb₂, hB₂⟩ := exists_bchCoord_bound d
  obtain ⟨Cl₂, hCl₂, El₂, hL₂⟩ := exists_bchCoord_lip d
  obtain ⟨Cl₃, hCl₃, El₃, hL₃⟩ := exists_expToMalcev_lip d
  set C₁₂ := Cb₂ * Cb₁ ^ Eb₂
  set E₁₂ := Eb₂ * (Eb₁ + 1)
  have hC₁₂ : 1 ≤ C₁₂ := one_le_mul_of_one_le_of_one_le hCb₂ (one_le_pow₀ hCb₁)
  set D₂ := Cl₂ * Cb₁ ^ El₂ * Cl₁
  set F₂ := El₂ * (Eb₁ + 1) + El₁
  have hD₂ : 1 ≤ D₂ := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hCl₂ (one_le_pow₀ hCb₁)) hCl₁
  refine ⟨Cl₃ * C₁₂ ^ El₃ * D₂, one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hCl₃ (one_le_pow₀ hC₁₂)) hD₂,
    El₃ * (E₁₂ + 1) + F₂, fun c Q M δ t₁ u₁ t₂ u₂ hQ hM hδ hc ht₁ hu₁ ht₂ hu₂ hdt hdu r ↦ ?_⟩
  have hQM : 1 ≤ Q * M := one_le_mul_of_one_le_of_one_le hQ hM
  set M₁ := Cb₁ * (Q * M) ^ Eb₁
  have hM₁ : 1 ≤ M₁ := one_le_mul_of_one_le_of_one_le hCb₁ (one_le_pow₀ hQM)
  set M₂ := C₁₂ * (Q * M) ^ E₁₂
  have hM₂ : 1 ≤ M₂ := one_le_mul_of_one_le_of_one_le hC₁₂ (one_le_pow₀ hQM)
  have hb21 (i : Fin d) : |bchCoord c (malcevToExp c t₁) (malcevToExp c u₁) i| ≤ M₂ :=
    (hB₂ c Q M₁ _ _ hQ hM₁ hc (hB₁ c Q M t₁ hQ hM hc ht₁) (hB₁ c Q M u₁ hQ hM hc hu₁) i).trans
      (comp_bound_aux hQ hM hCb₁ hCb₂)
  have hb22 (i : Fin d) : |bchCoord c (malcevToExp c t₂) (malcevToExp c u₂) i| ≤ M₂ :=
    (hB₂ c Q M₁ _ _ hQ hM₁ hc (hB₁ c Q M t₂ hQ hM hc ht₂) (hB₁ c Q M u₂ hQ hM hc hu₂) i).trans
      (comp_bound_aux hQ hM hCb₁ hCb₂)
  set δ₁ := Cl₁ * (Q * M) ^ El₁ * δ
  set δ₂ := D₂ * (Q * M) ^ F₂ * δ
  have hδ₁ : 0 ≤ δ₁ := by positivity
  have hδ₂ : 0 ≤ δ₂ := by positivity
  have hd2 (i : Fin d) : |bchCoord c (malcevToExp c t₁) (malcevToExp c u₁) i -
      bchCoord c (malcevToExp c t₂) (malcevToExp c u₂) i| ≤ δ₂ := calc
    _ ≤ Cl₂ * (Q * M₁) ^ El₂ * δ₁ := hL₂ c Q M₁ δ₁ _ _ _ _ hQ hM₁ hδ₁ hc
        (hB₁ c Q M t₁ hQ hM hc ht₁) (hB₁ c Q M u₁ hQ hM hc hu₁)
        (hB₁ c Q M t₂ hQ hM hc ht₂) (hB₁ c Q M u₂ hQ hM hc hu₂)
        (hL₁ c Q M δ t₁ t₂ hQ hM hδ hc ht₁ ht₂ hdt)
        (hL₁ c Q M δ u₁ u₂ hQ hM hδ hc hu₁ hu₂ hdu) i
    _ ≤ (Cl₂ * Cb₁ ^ El₂ * (Q * M) ^ (El₂ * (Eb₁ + 1))) * (Cl₁ * (Q * M) ^ El₁ * δ) :=
        mul_le_mul_of_nonneg_right (comp_bound_aux hQ hM hCb₁ hCl₂) hδ₁
    _ = δ₂ := by dsimp only [δ₂, D₂, F₂]; rw [pow_add]; ring
  calc |malcevMul c t₁ u₁ r - malcevMul c t₂ u₂ r|
    _ ≤ Cl₃ * (Q * M₂) ^ El₃ * δ₂ := hL₃ c Q M₂ δ₂ _ _ hQ hM₂ hδ₂ hc hb21 hb22 hd2 r
    _ ≤ (Cl₃ * C₁₂ ^ El₃ * (Q * M) ^ (El₃ * (E₁₂ + 1))) * (D₂ * (Q * M) ^ F₂ * δ) :=
        mul_le_mul_of_nonneg_right (comp_bound_aux hQ hM hC₁₂ hCl₃) hδ₂
    _ = Cl₃ * C₁₂ ^ El₃ * D₂ * (Q * M) ^ (El₃ * (E₁₂ + 1) + F₂) * δ := by rw [pow_add]; ring

theorem exists_malcevInv_bound (d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ E : ℕ, ∀ (c : Fin d → Fin d → Fin d → ℝ) (Q M : ℝ) (t : Fin d → ℝ),
      1 ≤ Q → 1 ≤ M → (∀ i j r, |c i j r| ≤ Q) → (∀ i, |t i| ≤ M) →
      ∀ r : Fin d, |malcevInv c t r| ≤ C * (Q * M) ^ E := by
  obtain ⟨C₁, hC₁, E₁, hB₁⟩ := exists_malcevToExp_bound d
  obtain ⟨C₂, hC₂, E₂, hB₂⟩ := exists_expToMalcev_bound d
  refine ⟨C₂ * C₁ ^ E₂, one_le_mul_of_one_le_of_one_le hC₂ (one_le_pow₀ hC₁),
    E₂ * (E₁ + 1), fun c Q M t hQ hM hc ht r ↦ ?_⟩
  have hQM : 1 ≤ Q * M := one_le_mul_of_one_le_of_one_le hQ hM
  set M₁ := C₁ * (Q * M) ^ E₁
  have hM₁ : 1 ≤ M₁ := one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ hQM)
  have hneg (i : Fin d) : |(-malcevToExp c t) i| ≤ M₁ := by
    rw [Pi.neg_apply, abs_neg]; exact hB₁ c Q M t hQ hM hc ht i
  exact (hB₂ c Q M₁ _ hQ hM₁ hc hneg r).trans (comp_bound_aux hQ hM hC₁ hC₂)

theorem exists_malcevInv_lip (d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ E : ℕ, ∀ (c : Fin d → Fin d → Fin d → ℝ) (Q M δ : ℝ)
      (t₁ t₂ : Fin d → ℝ), 1 ≤ Q → 1 ≤ M → 0 ≤ δ → (∀ i j r, |c i j r| ≤ Q) →
      (∀ i, |t₁ i| ≤ M) → (∀ i, |t₂ i| ≤ M) → (∀ i, |t₁ i - t₂ i| ≤ δ) →
      ∀ r : Fin d, |malcevInv c t₁ r - malcevInv c t₂ r| ≤ C * (Q * M) ^ E * δ := by
  obtain ⟨Cb₁, hCb₁, Eb₁, hB₁⟩ := exists_malcevToExp_bound d
  obtain ⟨Cl₁, hCl₁, El₁, hL₁⟩ := exists_malcevToExp_lip d
  obtain ⟨Cl₂, hCl₂, El₂, hL₂⟩ := exists_expToMalcev_lip d
  refine ⟨Cl₂ * Cb₁ ^ El₂ * Cl₁, one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hCl₂ (one_le_pow₀ hCb₁)) hCl₁,
    El₂ * (Eb₁ + 1) + El₁, fun c Q M δ t₁ t₂ hQ hM hδ hc ht₁ ht₂ hdt r ↦ ?_⟩
  have hQM : 1 ≤ Q * M := one_le_mul_of_one_le_of_one_le hQ hM
  set M₁ := Cb₁ * (Q * M) ^ Eb₁
  have hM₁ : 1 ≤ M₁ := one_le_mul_of_one_le_of_one_le hCb₁ (one_le_pow₀ hQM)
  set δ₁ := Cl₁ * (Q * M) ^ El₁ * δ
  have hδ₁ : 0 ≤ δ₁ := by positivity
  have hneg1 (i : Fin d) : |(-malcevToExp c t₁) i| ≤ M₁ := by
    rw [Pi.neg_apply, abs_neg]; exact hB₁ c Q M t₁ hQ hM hc ht₁ i
  have hneg2 (i : Fin d) : |(-malcevToExp c t₂) i| ≤ M₁ := by
    rw [Pi.neg_apply, abs_neg]; exact hB₁ c Q M t₂ hQ hM hc ht₂ i
  have hnd (i : Fin d) : |(-malcevToExp c t₁) i - (-malcevToExp c t₂) i| ≤ δ₁ := by
    rw [Pi.neg_apply, Pi.neg_apply, show -malcevToExp c t₁ i - -malcevToExp c t₂ i =
      -(malcevToExp c t₁ i - malcevToExp c t₂ i) by ring, abs_neg]
    exact hL₁ c Q M δ t₁ t₂ hQ hM hδ hc ht₁ ht₂ hdt i
  calc |malcevInv c t₁ r - malcevInv c t₂ r|
    _ ≤ Cl₂ * (Q * M₁) ^ El₂ * δ₁ := hL₂ c Q M₁ δ₁ _ _ hQ hM₁ hδ₁ hc hneg1 hneg2 hnd r
    _ ≤ (Cl₂ * Cb₁ ^ El₂ * (Q * M) ^ (El₂ * (Eb₁ + 1))) * (Cl₁ * (Q * M) ^ El₁ * δ) :=
        mul_le_mul_of_nonneg_right (comp_bound_aux hQ hM hCb₁ hCl₂) hδ₁
    _ = Cl₂ * Cb₁ ^ El₂ * Cl₁ * (Q * M) ^ (El₂ * (Eb₁ + 1) + El₁) * δ := by rw [pow_add]; ring

theorem exists_malcevRightFloor_bound (d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ E : ℕ, ∀ (c : Fin d → Fin d → Fin d → ℝ) (Q M : ℝ) (w : Fin d → ℝ),
      1 ≤ Q → 1 ≤ M → (∀ i j r, |c i j r| ≤ Q) → (∀ i, |w i| ≤ M) →
      ∀ r : Fin d, |(malcevRightFloor c w r : ℝ)| ≤ C * (Q * M) ^ E := by
  obtain ⟨Cm, hCm, Em, hBm⟩ := exists_malcevMul_bound d
  have haux : ∀ m : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∃ E : ℕ, ∀ (c : Fin d → Fin d → Fin d → ℝ) (Q M : ℝ)
      (w : Fin d → ℝ), 1 ≤ Q → 1 ≤ M → (∀ i j r, |c i j r| ≤ Q) → (∀ i, |w i| ≤ M) →
      ∀ r : Fin d, |(malcevRightFloorAux c w m r : ℝ)| ≤ C * (Q * M) ^ E := fun m ↦ by
    induction m with
    | zero => exact ⟨1, le_rfl, 0, fun _ _ _ _ _ _ _ _ _ ↦ by simp⟩
    | succ m ih =>
      obtain ⟨C₀, hC₀, E₀, hB₀⟩ := ih
      refine ⟨1 + Cm * C₀ ^ Em + C₀, by
          have : 0 ≤ Cm * C₀ ^ Em := by positivity
          linarith,
        Em * (E₀ + 2) + E₀ + 1, fun c Q M w hQ hM hc hw r ↦ ?_⟩
      have hQM : 1 ≤ Q * M := one_le_mul_of_one_le_of_one_le hQ hM
      simp only [malcevRightFloorAux_succ]
      split_ifs with hlt heq
      · refine (hB₀ c Q M w hQ hM hc hw r).trans (mul_le_mul ?_
          (pow_le_pow_right₀ hQM (by omega)) (by positivity) (by positivity))
        have : 0 ≤ Cm * C₀ ^ Em := by positivity
        linarith
      · set M₁ := C₀ * (Q * M) ^ (E₀ + 1)
        have hM₁ : 1 ≤ M₁ := one_le_mul_of_one_le_of_one_le hC₀ (one_le_pow₀ hQM)
        have hw1 (i : Fin d) : |w i| ≤ M₁ :=
          (hw i).trans (((le_mul_of_one_le_left (by linarith) hQ).trans
            (le_self_pow₀ hQM (Nat.succ_ne_zero _))).trans
            (le_mul_of_one_le_left (by positivity) hC₀))
        have hf1 (i : Fin d) : |(malcevRightFloorAux c w m i : ℝ)| ≤ M₁ :=
          (hB₀ c Q M w hQ hM hc hw i).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQM (Nat.le_succ _)) (by positivity))
        have hmul := (hBm c Q M₁ w _ hQ hM₁ hc hw1 hf1 r).trans (comp_bound_aux hQ hM hC₀ hCm)
        set val := malcevMul c w (fun i ↦ (malcevRightFloorAux c w m i : ℝ)) r
        have hfl : |((-⌊val⌋ : ℤ) : ℝ)| ≤ |val| + 1 := by
          rw [Int.cast_neg, abs_neg]
          have h1 : (⌊val⌋ : ℝ) ≤ val := Int.floor_le val
          have h2 : val - 1 < (⌊val⌋ : ℝ) := Int.sub_one_lt_floor val
          rw [abs_le]; constructor <;> linarith [neg_abs_le val, le_abs_self val]
        have h1 : 1 ≤ (Q * M) ^ (Em * (E₀ + 2) + E₀ + 1) := one_le_pow₀ hQM
        have hpow_le : Em * (E₀ + 1 + 1) ≤ Em * (E₀ + 2) + E₀ + 1 := by
          have : E₀ + 1 + 1 = E₀ + 2 := by omega
          rw [this]; omega
        have hmul' : |val| ≤ Cm * C₀ ^ Em * (Q * M) ^ (Em * (E₀ + 2) + E₀ + 1) :=
          hmul.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQM hpow_le) (by positivity))
        have hC0 : 0 ≤ C₀ * (Q * M) ^ (Em * (E₀ + 2) + E₀ + 1) := by positivity
        linarith
      · simp only [Int.cast_zero, abs_zero]; positivity
  exact haux d

/-! ### Section 3: Lattice Integrality under Scaling by `bchIntScale` -/

/-- Explicit integer scaling factor clearing all rational denominators in coordinate BCH
and Malcev operations in dimension $d$. -/
def bchIntScale (d : ℕ) : ℕ :=
  d.factorial * (bchDegBound d d + 1).factorial

theorem bchIntScale_pos (d : ℕ) : 0 < bchIntScale d :=
  Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

theorem bchDegBound_mono {d : ℕ} (hd : 1 ≤ d) : Monotone (bchDegBound d) :=
  monotone_nat_of_le_succ fun m ↦ by
    rw [bchDegBound_succ]
    have : 1 * bchDegBound d m ≤ d * bchDegBound d m := Nat.mul_le_mul_right _ hd
    omega

private lemma exists_int_add {a b : ℝ} (ha : ∃ z : ℤ, a = z) (hb : ∃ z : ℤ, b = z) :
    ∃ z : ℤ, a + b = z := by
  obtain ⟨z₁, rfl⟩ := ha; obtain ⟨z₂, rfl⟩ := hb; exact ⟨z₁ + z₂, by push_cast; rfl⟩

private lemma exists_int_sub {a b : ℝ} (ha : ∃ z : ℤ, a = z) (hb : ∃ z : ℤ, b = z) :
    ∃ z : ℤ, a - b = z := by
  obtain ⟨z₁, rfl⟩ := ha; obtain ⟨z₂, rfl⟩ := hb; exact ⟨z₁ - z₂, by push_cast; rfl⟩

private lemma exists_int_mul {a b : ℝ} (ha : ∃ z : ℤ, a = z) (hb : ∃ z : ℤ, b = z) :
    ∃ z : ℤ, a * b = z := by
  obtain ⟨z₁, rfl⟩ := ha; obtain ⟨z₂, rfl⟩ := hb; exact ⟨z₁ * z₂, by push_cast; rfl⟩

private lemma exists_int_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, ∃ z : ℤ, f i = z) : ∃ z : ℤ, ∑ i ∈ s, f i = z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact exists_int_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_int_coeff_mul {p q : Polynomial ℝ}
    (hp : ∀ k, ∃ z : ℤ, p.coeff k = z) (hq : ∀ k, ∃ z : ℤ, q.coeff k = z) (k : ℕ) :
    ∃ z : ℤ, (p * q).coeff k = z := by
  rw [Polynomial.coeff_mul]
  exact exists_int_sum _ fun ij _ ↦ exists_int_mul (hp ij.1) (hq ij.2)

private lemma exists_int_div_scale_adPoly {d : ℕ} {c : Fin d → Fin d → Fin d → ℝ}
    (hc : ∀ i j r, ∃ z : ℤ, c i j r = (bchIntScale d : ℝ) * (z : ℝ))
    {U V : Fin d → Polynomial ℝ}
    (hU : ∀ i k, ∃ z : ℤ, (U i).coeff k = z) (hV : ∀ j k, ∃ z : ℤ, (V j).coeff k = z)
    (r : Fin d) (k : ℕ) :
    ∃ z : ℤ, (adPoly c U V r).coeff k = (bchIntScale d : ℝ) * (z : ℝ) := by
  rw [adPoly_def, coeff_finset_sum]
  have h1 : ∀ i : Fin d, ∃ z : ℤ,
      (∑ j : Fin d, Polynomial.C (algebraMap ℝ ℝ (c i j r)) * U i * V j).coeff k =
        (bchIntScale d : ℝ) * (z : ℝ) := fun i ↦ by
    rw [coeff_finset_sum]
    have h2 : ∀ j : Fin d, ∃ z : ℤ,
        (Polynomial.C (algebraMap ℝ ℝ (c i j r)) * U i * V j).coeff k =
          (bchIntScale d : ℝ) * (z : ℝ) := fun j ↦ by
      obtain ⟨zc, hzc⟩ := hc i j r
      obtain ⟨zm, hzm⟩ := exists_int_coeff_mul (hU i) (hV j) k
      refine ⟨zc * zm, ?_⟩
      rw [Algebra.algebraMap_self, RingHom.id_apply, mul_assoc, Polynomial.coeff_C_mul, hzc, hzm]
      push_cast; ring
    choose zj hzj using h2
    refine ⟨∑ j : Fin d, zj j, ?_⟩
    simp_rw [hzj, ← Finset.mul_sum]; push_cast; rfl
  choose zi hzi using h1
  refine ⟨∑ i : Fin d, zi i, ?_⟩
  simp_rw [hzi, ← Finset.mul_sum]; push_cast; rfl

private lemma exists_int_coeff_iterAdPoly {d : ℕ} {c : Fin d → Fin d → Fin d → ℝ}
    (hc : ∀ i j r, ∃ z : ℤ, c i j r = (bchIntScale d : ℝ) * (z : ℝ))
    {U V : Fin d → Polynomial ℝ}
    (hU : ∀ i k, ∃ z : ℤ, (U i).coeff k = z) (hV : ∀ j k, ∃ z : ℤ, (V j).coeff k = z) :
    ∀ (n : ℕ) (r : Fin d) (k : ℕ), ∃ z : ℤ, (iterAdPoly c U n V r).coeff k = z
  | 0, r, k => hV r k
  | n + 1, r, k => by
    obtain ⟨z, hz⟩ := exists_int_div_scale_adPoly hc hU
      (exists_int_coeff_iterAdPoly hc hU hV n) r k
    exact ⟨(bchIntScale d : ℤ) * z, by rw [iterAdPoly_succ, hz]; push_cast; rfl⟩

/-- If all structure constants are integer multiples of `bchIntScale d` and $x, y \in \mathbb{Z}^d$,
then every polynomial coefficient of `bchPolyAux c x y m r` ($m \le d$) is an integer. -/
theorem exists_int_coeff_bchPolyAux {d : ℕ} {c : Fin d → Fin d → Fin d → ℝ}
    (hc : ∀ i j r, ∃ z : ℤ, c i j r = (bchIntScale d : ℝ) * (z : ℝ))
    {x y : Fin d → ℝ} (hx : ∀ i, ∃ z : ℤ, x i = z) (hy : ∀ i, ∃ z : ℤ, y i = z) :
    ∀ {m : ℕ}, m ≤ d → ∀ (r : Fin d) (k : ℕ), ∃ z : ℤ, (bchPolyAux c x y m r).coeff k = z
  | 0, _, _, _ => ⟨0, by simp [bchPolyAux]⟩
  | m + 1, hm, r, k => by
    have ih := exists_int_coeff_bchPolyAux hc hx hy (Nat.le_of_succ_le hm)
    have ih' (j : Fin d) (k' : ℕ) :
        ∃ z : ℤ, ((bchPolyAux c x y m j).derivative).coeff k' = z := by
      rw [Polynomial.coeff_derivative]
      exact exists_int_mul (ih j (k' + 1)) ⟨(k' : ℤ) + 1, by push_cast; rfl⟩
    simp only [bchPolyAux_succ]
    split_ifs with hlt heq
    · exact ih r k
    · rw [integratePoly_sub, integratePoly_C, Polynomial.coeff_add, Polynomial.coeff_sub]
      refine exists_int_add ?_ (exists_int_sub ?_ ?_)
      · cases k with
        | zero => rw [Polynomial.coeff_C_zero]; exact hx r
        | succ k => rw [Polynomial.coeff_C_succ]; exact ⟨0, by simp⟩
      · cases k with
        | zero => exact ⟨0, by simp⟩
        | succ k' =>
          rw [Polynomial.coeff_mul_X]
          cases k' with
          | zero => rw [Polynomial.coeff_C_zero]; exact hy r
          | succ _ => rw [Polynomial.coeff_C_succ]; exact ⟨0, by simp⟩
      · cases k with
        | zero => rw [coeff_integratePoly_zero]; exact ⟨0, by simp⟩
        | succ n =>
          rw [coeff_integratePoly_succ, Algebra.algebraMap_self, RingHom.id_apply,
            coeff_finset_sum, Finset.mul_sum]
          refine exists_int_sum _ fun j hj ↦ ?_
          have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
          have hjd : j < d := (Finset.mem_Ico.mp hj).2
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨j', rfl⟩
          rw [RingHom.id_apply, Polynomial.coeff_C_mul]
          by_cases hn : n ≤ bchDegBound d d
          · obtain ⟨z, hz⟩ := exists_int_div_scale_adPoly hc ih
              (exists_int_coeff_iterAdPoly hc ih ih' j') r n
            rw [iterAdPoly_succ, hz]
            obtain ⟨q₁, hq₁⟩ := Nat.factorial_dvd_factorial (show j' + 1 + 1 ≤ d by omega)
            obtain ⟨q₂, hq₂⟩ := Nat.dvd_factorial (Nat.succ_pos n) (Nat.add_le_add_right hn 1)
            refine ⟨(-1 : ℤ) ^ (j' + 1) * (q₁ : ℤ) * (q₂ : ℤ) * z, ?_⟩
            have hscale : (bchIntScale d : ℝ) =
                (((j' + 1 + 1).factorial : ℝ) * (q₁ : ℝ)) * (((n : ℝ) + 1) * (q₂ : ℝ)) := by
              rw [bchIntScale, hq₁, hq₂]; push_cast; ring
            have hne1 : ((n : ℝ) + 1) ≠ 0 := by positivity
            have hne2 : ((j' + 1 + 1).factorial : ℝ) ≠ 0 := by positivity
            rw [hscale]; push_cast; field_simp [hne1, hne2]
          · have hd1 : 1 ≤ d := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) r.isLt)
            have hdeg : (iterAdPoly c (bchPolyAux c x y m) (j' + 1)
                (fun i ↦ (bchPolyAux c x y m i).derivative) r).natDegree ≤ bchDegBound d d := by
              have h1 := natDegree_iterAdPoly_le c (natDegree_bchPolyAux_le c x y m)
                (fun i ↦ (Polynomial.natDegree_derivative_le _).trans
                  ((Nat.sub_le _ 1).trans (natDegree_bchPolyAux_le c x y m i))) (j' + 1) r
              have h2 : (j' + 1 + 1) * bchDegBound d m ≤ d * bchDegBound d m :=
                Nat.mul_le_mul_right _ (by omega)
              have h3 : d * bchDegBound d m ≤ bchDegBound d (m + 1) := by
                rw [bchDegBound_succ]; omega
              exact h1.trans (h2.trans (h3.trans (bchDegBound_mono hd1 hm)))
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt
              (lt_of_le_of_lt hdeg (by omega)), mul_zero, mul_zero]
            exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩

theorem exists_int_bchCoord {d : ℕ} {c : Fin d → Fin d → Fin d → ℝ}
    (hc : ∀ i j r, ∃ z : ℤ, c i j r = (bchIntScale d : ℝ) * (z : ℝ))
    {x y : Fin d → ℝ} (hx : ∀ i, ∃ z : ℤ, x i = z) (hy : ∀ i, ∃ z : ℤ, y i = z) (r : Fin d) :
    ∃ z : ℤ, bchCoord c x y r = z := by
  rw [bchCoord_def,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_bchPoly_le c _ _ r))]
  simp only [one_pow, mul_one]
  exact exists_int_sum _ fun k _ ↦ exists_int_coeff_bchPolyAux hc hx hy le_rfl r k

theorem exists_int_malcevToExp {d : ℕ} {c : Fin d → Fin d → Fin d → ℝ}
    (hc : ∀ i j r, ∃ z : ℤ, c i j r = (bchIntScale d : ℝ) * (z : ℝ))
    {t : Fin d → ℝ} (ht : ∀ i, ∃ z : ℤ, t i = z) (r : Fin d) :
    ∃ z : ℤ, malcevToExp c t r = z := by
  have haux : ∀ m : ℕ, ∀ i : Fin d, ∃ z : ℤ, malcevToExpAux c t m i = z := fun m ↦ by
    induction m with
    | zero => exact fun _ ↦ ⟨0, by simp⟩
    | succ m ih =>
      intro i
      simp only [malcevToExpAux_succ]
      split_ifs with hm
      · refine exists_int_bchCoord hc ih (fun j ↦ ?_) i
        by_cases hj : j = ⟨m, hm⟩
        · subst hj; rw [Pi.single_eq_same]; exact ht _
        · rw [Pi.single_eq_of_ne hj]; exact ⟨0, by simp⟩
      · exact ih i
  exact haux d r

theorem exists_int_expToMalcev {d : ℕ} {c : Fin d → Fin d → Fin d → ℝ}
    (hc : ∀ i j r, ∃ z : ℤ, c i j r = (bchIntScale d : ℝ) * (z : ℝ))
    {x : Fin d → ℝ} (hx : ∀ i, ∃ z : ℤ, x i = z) (r : Fin d) :
    ∃ z : ℤ, expToMalcev c x r = z := by
  have haux : ∀ m : ℕ, ∀ i : Fin d, ∃ z : ℤ, expToMalcevAux c x m i = z := fun m ↦ by
    induction m with
    | zero => exact fun _ ↦ ⟨0, by simp⟩
    | succ m ih =>
      intro i
      simp only [expToMalcevAux_succ]
      split_ifs with hlt heq
      · exact ih i
      · refine exists_int_sub (hx i) ?_
        have haux2 : ∀ n : ℕ, ∀ j : Fin d,
            ∃ z : ℤ, malcevToExpAux c (expToMalcevAux c x m) n j = z := fun n ↦ by
          induction n with
          | zero => exact fun _ ↦ ⟨0, by simp⟩
          | succ n ihn =>
            intro j
            simp only [malcevToExpAux_succ]
            split_ifs with hn
            · refine exists_int_bchCoord hc ihn (fun a ↦ ?_) j
              by_cases ha : a = ⟨n, hn⟩
              · subst ha; rw [Pi.single_eq_same]; exact ih _
              · rw [Pi.single_eq_of_ne ha]; exact ⟨0, by simp⟩
            · exact ihn j
        exact haux2 m i
      · exact ⟨0, by simp⟩
  exact haux d r

theorem exists_int_malcevMul {d : ℕ} {c : Fin d → Fin d → Fin d → ℝ}
    (hc : ∀ i j r, ∃ z : ℤ, c i j r = (bchIntScale d : ℝ) * (z : ℝ))
    {t u : Fin d → ℝ} (ht : ∀ i, ∃ z : ℤ, t i = z) (hu : ∀ i, ∃ z : ℤ, u i = z) (r : Fin d) :
    ∃ z : ℤ, malcevMul c t u r = z :=
  exists_int_expToMalcev hc (exists_int_bchCoord hc (exists_int_malcevToExp hc ht)
    (exists_int_malcevToExp hc hu)) r

theorem exists_int_malcevInv {d : ℕ} {c : Fin d → Fin d → Fin d → ℝ}
    (hc : ∀ i j r, ∃ z : ℤ, c i j r = (bchIntScale d : ℝ) * (z : ℝ))
    {t : Fin d → ℝ} (ht : ∀ i, ∃ z : ℤ, t i = z) (r : Fin d) :
    ∃ z : ℤ, malcevInv c t r = z :=
  exists_int_expToMalcev hc (fun i ↦ by
    obtain ⟨z, hz⟩ := exists_int_malcevToExp hc ht i
    exact ⟨-z, by rw [Pi.neg_apply, hz]; push_cast; rfl⟩) r

end QuotientGroup
