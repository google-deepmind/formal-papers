module

public import PaperLib.Combinatorics.HypergraphRegularity.MultipartiteThreshold
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Concentration Inequalities, Multipartite Blowups, and Threshold Lower Bound

Elementary finite probabilistic tools, Erdős's multipartite blowup lemma, and the sharp
`1 - 1 / (r + 1)` lower bound on `SimpleGraph.fractionalCliqueDecompThreshold r` for `3 ≤ r`.

## Main declarations

* `real_exp_le_one_add_add_sq`: elementary bound `exp x ≤ 1 + x + x ^ 2` for `|x| ≤ 1`.
* `prodDistWeight`, `prodDist_upper_tail`, `prodDist_lower_tail`, `prodDist_abs_tail`:
  finite independent product Freedman/Bernstein concentration inequality covering Bernoulli,
  McDiarmid, and sparse categorical random edge-splitting distributions.
* `exists_adaptive_path_of_mgf`: deterministic pessimistic-estimator existence theorem for
  adaptive sequences of uniform random choices with bounded average increments.
* `exists_complete_multipartite_blowup`: Erdős (1964) / Kővári–Sós–Turán multipartite blowup
  lemma for dense `k`-partite `k`-uniform hypergraphs.
* `SimpleGraph.one_sub_inv_succ_le_fractionalCliqueDecompThreshold`: lower bound
  `1 - 1 / (r + 1 : ℝ) ≤ fractionalCliqueDecompThreshold r` for all `3 ≤ r`.
-/

@[expose] public section

open Finset

/-! ### Section 1: Elementary Exponential Bounds -/

section ExponentialBounds

/-- Elementary quadratic upper bound `exp x ≤ 1 + x + x ^ 2` for `|x| ≤ 1`. -/
lemma real_exp_le_one_add_add_sq {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have hb := Real.exp_bound hx (n := 2) (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat,
    Nat.succ_eq_add_one, Nat.reduceAdd] at hb
  have h1 := (abs_le.mp hb).2
  have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
  nlinarith [sq_nonneg x]

/-- Convexity upper bound `exp (t * x) ≤ 1 + (exp t - 1) * x` for `x ∈ [0, 1]` and `t ∈ ℝ`. -/
lemma real_exp_mul_le_linear {t x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (t * x) ≤ 1 + (Real.exp t - 1) * x := by
  have hconv := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ t) (sub_nonneg.mpr hx1) hx0
    (by ring : (1 - x) + x = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  rw [mul_comm] at hconv
  linarith

/-- Explicit bound `exp 1 - 1 ≤ 2`. -/
private lemma real_exp_one_sub_one_le_two : Real.exp 1 - 1 ≤ 2 := by
  linarith [Real.exp_one_lt_d9]

end ExponentialBounds

/-! ### Section 2: Finite Independent Product Freedman/Bernstein Inequality -/

section ProductConcentration

/-- Product probability weight on `∀ i : Fin m, α i`. -/
def prodDistWeight {m : ℕ} {α : Fin m → Type*} (w : ∀ i, α i → ℝ) (ω : ∀ i, α i) : ℝ :=
  ∏ i : Fin m, w i (ω i)

/-- Definitional equality unfolding `prodDistWeight`. -/
lemma prodDistWeight_def {m : ℕ} {α : Fin m → Type*} (w : ∀ i, α i → ℝ) (ω : ∀ i, α i) :
    prodDistWeight w ω = ∏ i : Fin m, w i (ω i) := rfl

/-- `prodDistWeight` is nonnegative when all factor weights are nonnegative. -/
lemma prodDistWeight_nonneg {m : ℕ} {α : Fin m → Type*} {w : ∀ i, α i → ℝ}
    (hw : ∀ i a, 0 ≤ w i a) (ω : ∀ i, α i) : 0 ≤ prodDistWeight w ω :=
  Finset.prod_nonneg fun i _ ↦ hw i (ω i)

/-- `prodDistWeight` sums to `1` over `∀ i, α i` when each factor sums to `1`. -/
lemma sum_prodDistWeight {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    {w : ∀ i, α i → ℝ} (hsum : ∀ i, ∑ a : α i, w i a = 1) :
    ∑ ω : ∀ i, α i, prodDistWeight w ω = 1 := by
  simp only [prodDistWeight_def]
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ ↦ hsum i

/-- Single-coordinate MGF bound for a centered random variable with bounded oscillation and
support concentrated outside a constant value set. -/
private lemma single_coord_mgf_bound {β : Type*} [Fintype β]
    {p : β → ℝ} (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    {S : Finset β} {g : β → ℝ} {c t : ℝ} (hc : 0 ≤ c) (htc : |t| * c ≤ 1)
    (hlip : ∀ a a', |g a - g a'| ≤ c)
    (hconst : ∀ a ∉ S, ∀ a' ∉ S, g a = g a') :
    let μ := ∑ a, p a * g a
    ∑ a, p a * Real.exp (t * (g a - μ)) ≤
      Real.exp (t ^ 2 * ((∑ a ∈ S, p a) * c ^ 2)) := by
  classical
  intro μ
  have hne : Nonempty β := by
    by_contra h
    have h0 : (∑ a : β, p a) = 0 := Finset.sum_eq_zero fun a _ ↦ (h ⟨a⟩).elim
    linarith
  have hdiff : ∀ a, |g a - μ| ≤ c := fun a ↦ by
    have h1 : g a - μ = ∑ a', p a' * (g a - g a') := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul, μ]
    rw [h1]
    calc |∑ a', p a' * (g a - g a')|
        ≤ ∑ a', |p a' * (g a - g a')| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a', p a' * |g a - g a'| :=
          Finset.sum_congr rfl fun a' _ ↦ by rw [abs_mul, abs_of_nonneg (hp0 a')]
      _ ≤ ∑ a', p a' * c :=
          Finset.sum_le_sum fun a' _ ↦ mul_le_mul_of_nonneg_left (hlip a a') (hp0 a')
      _ = c := by rw [← Finset.sum_mul, hp1, one_mul]
  have hvar : ∑ a, p a * (g a - μ) ^ 2 ≤ (∑ a ∈ S, p a) * c ^ 2 := by
    obtain ⟨a₀, ha₀⟩ : ∃ a₀ : β, (∀ a ∉ S, g a = g a₀) ∧
        (a₀ ∉ S ∨ S = Finset.univ) := by
      by_cases hall : ∀ a : β, a ∈ S
      · exact ⟨Classical.arbitrary β, fun a ha ↦ (ha (hall a)).elim,
          Or.inr (Finset.eq_univ_iff_forall.mpr hall)⟩
      · push Not at hall
        rcases hall with ⟨a₀, ha₀⟩
        exact ⟨a₀, fun a ha ↦ hconst a ha a₀ ha₀, Or.inl ha₀⟩
    let h : β → ℝ := fun a ↦ g a - g a₀
    have hμh : ∑ a, p a * h a = μ - g a₀ := by
      simp only [h, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul, μ]
    have hexpand : ∑ a, p a * (g a - μ) ^ 2 =
        (∑ a, p a * (h a) ^ 2) - (μ - g a₀) ^ 2 := by
      have hterm : ∀ a, p a * (g a - μ) ^ 2 =
          p a * (h a) ^ 2 - 2 * (μ - g a₀) * (p a * h a) + (μ - g a₀) ^ 2 * p a := fun a ↦ by
        simp only [h]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hμh, hp1]
      ring
    have hle1 : ∑ a, p a * (g a - μ) ^ 2 ≤ ∑ a, p a * (h a) ^ 2 := by
      linarith [sq_nonneg (μ - g a₀)]
    have hle2 : ∑ a, p a * (h a) ^ 2 = ∑ a ∈ S, p a * (h a) ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun a _ haS ↦ ?_
      simp [h, ha₀.1 a haS]
    calc ∑ a, p a * (g a - μ) ^ 2
        ≤ ∑ a ∈ S, p a * (h a) ^ 2 := hle2 ▸ hle1
      _ ≤ ∑ a ∈ S, p a * c ^ 2 := by
          refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (hp0 a)
          have hha : |h a| ≤ c := hlip a a₀
          nlinarith [sq_abs (h a), abs_nonneg (h a)]
      _ = (∑ a ∈ S, p a) * c ^ 2 := by rw [Finset.sum_mul]
  have hzero : ∑ a, p a * (g a - μ) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul, μ, sub_self]
  have hmgf : ∑ a, p a * Real.exp (t * (g a - μ)) ≤
      1 + t ^ 2 * ((∑ a ∈ S, p a) * c ^ 2) := by
    calc ∑ a, p a * Real.exp (t * (g a - μ))
        ≤ ∑ a, p a * (1 + t * (g a - μ) + (t * (g a - μ)) ^ 2) := by
          refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (hp0 a)
          refine real_exp_le_one_add_add_sq ?_
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_left (hdiff a) (abs_nonneg t)).trans htc
      _ = (∑ a, p a) + t * (∑ a, p a * (g a - μ)) + t ^ 2 * (∑ a, p a * (g a - μ) ^ 2) := by
          simp_rw [mul_add, Finset.sum_add_distrib, mul_one]
          congr 1
          · congr 1; simp_rw [← mul_assoc, mul_comm _ t, mul_assoc, ← Finset.mul_sum]
          · simp_rw [mul_pow, ← mul_assoc, mul_comm _ (t ^ 2), mul_assoc, ← Finset.mul_sum]
      _ = 1 + t ^ 2 * (∑ a, p a * (g a - μ) ^ 2) := by rw [hp1, hzero, mul_zero, add_zero]
      _ ≤ 1 + t ^ 2 * ((∑ a ∈ S, p a) * c ^ 2) := by
          linarith [mul_le_mul_of_nonneg_left hvar (sq_nonneg t)]
  exact hmgf.trans (by linarith [Real.add_one_le_exp (t ^ 2 * ((∑ a ∈ S, p a) * c ^ 2))])

/-- Product MGF bound for a Lipschitz function on a finite independent product distribution. -/
theorem prodDist_mgf_le {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    {w : ∀ i, α i → ℝ}
    (hw0 : ∀ i a, 0 ≤ w i a) (hw1 : ∀ i, ∑ a, w i a = 1)
    (f : (∀ i, α i) → ℝ) (S : ∀ i, Finset (α i)) (c : Fin m → ℝ)
    (hc0 : ∀ i, 0 ≤ c i)
    (hlip : ∀ (i : Fin m) (ω : ∀ j, α j) (a a' : α i),
      |f (Function.update ω i a) - f (Function.update ω i a')| ≤ c i)
    (hconst : ∀ (i : Fin m) (ω : ∀ j, α j) (a a' : α i),
      a ∉ S i → a' ∉ S i → f (Function.update ω i a) = f (Function.update ω i a'))
    {t : ℝ} (ht : ∀ i, |t| * c i ≤ 1) :
    let μ := ∑ ω, prodDistWeight w ω * f ω
    ∑ ω, prodDistWeight w ω * Real.exp (t * (f ω - μ)) ≤
      Real.exp (t ^ 2 * ∑ i : Fin m, (∑ a ∈ S i, w i a) * (c i) ^ 2) := by
  induction m with
  | zero =>
    intro μ
    let ω₀ : ∀ i : Fin 0, α i := fun i ↦ Fin.elim0 i
    have huniq : ∀ ω : ∀ i : Fin 0, α i, ω = ω₀ := fun _ ↦ funext fun i ↦ Fin.elim0 i
    have hμ : μ = f ω₀ := by
      simp [μ, prodDistWeight_def, Finset.univ_unique, huniq]
    simp [prodDistWeight_def, Finset.univ_unique, huniq, hμ]
  | succ m ih =>
    intro μ
    let e : (∀ i : Fin (m + 1), α i) ≃ (∀ i : Fin m, α i.castSucc) × α (Fin.last m) :=
      { toFun := fun ω ↦ (fun i ↦ ω i.castSucc, ω (Fin.last m))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun ω ↦ funext fun i ↦ by
          refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
        right_inv := fun ⟨ω', a⟩ ↦ Prod.ext (funext fun j ↦ by simp) (by simp) }
    let w' : ∀ i : Fin m, α i.castSucc → ℝ := fun i ↦ w i.castSucc
    let g : (∀ i : Fin m, α i.castSucc) → ℝ :=
      fun ω' ↦ ∑ a : α (Fin.last m), w (Fin.last m) a * f (Fin.snoc ω' a)
    have hweight : ∀ (ω' : ∀ i : Fin m, α i.castSucc) (a : α (Fin.last m)),
        prodDistWeight w (Fin.snoc ω' a) =
          prodDistWeight w' ω' * w (Fin.last m) a := fun ω' a ↦ by
      simp only [prodDistWeight_def, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, w']
    have hsum_eq : ∀ F : (∀ i : Fin (m + 1), α i) → ℝ,
        ∑ ω, F ω = ∑ ω' : ∀ i : Fin m, α i.castSucc, ∑ a : α (Fin.last m), F (Fin.snoc ω' a) := by
      intro F
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      rfl
    have hμ : μ = ∑ ω', prodDistWeight w' ω' * g ω' := by
      simp only [μ, hsum_eq, hweight, g, Finset.mul_sum, mul_assoc]
    have hstep1 : ∀ ω' : ∀ i : Fin m, α i.castSucc,
        ∑ a : α (Fin.last m), w (Fin.last m) a * Real.exp (t * (f (Fin.snoc ω' a) - g ω')) ≤
          Real.exp (t ^ 2 * ((∑ a ∈ S (Fin.last m), w (Fin.last m) a) * (c (Fin.last m)) ^ 2)) := by
      intro ω'
      refine single_coord_mgf_bound (hw0 (Fin.last m)) (hw1 (Fin.last m)) (hc0 (Fin.last m))
        (ht (Fin.last m)) (fun a a' ↦ ?_) (fun a ha a' ha' ↦ ?_)
      · have h1 : Function.update (Fin.snoc ω' a) (Fin.last m) a = Fin.snoc ω' a := by
          ext i; refine Fin.lastCases (by simp) (fun j ↦ ?_) i
          simp [Fin.castSucc_ne_last]
        have h2 : Function.update (Fin.snoc ω' a) (Fin.last m) a' = Fin.snoc ω' a' := by
          ext i; refine Fin.lastCases (by simp) (fun j ↦ ?_) i
          simp [Fin.castSucc_ne_last]
        simpa only [h1, h2] using hlip (Fin.last m) (Fin.snoc ω' a) a a'
      · have h1 : Function.update (Fin.snoc ω' a) (Fin.last m) a = Fin.snoc ω' a := by
          ext i; refine Fin.lastCases (by simp) (fun j ↦ ?_) i
          simp [Fin.castSucc_ne_last]
        have h2 : Function.update (Fin.snoc ω' a) (Fin.last m) a' = Fin.snoc ω' a' := by
          ext i; refine Fin.lastCases (by simp) (fun j ↦ ?_) i
          simp [Fin.castSucc_ne_last]
        simpa only [h1, h2] using hconst (Fin.last m) (Fin.snoc ω' a) a a' ha ha'
    have hlip_g : ∀ (i : Fin m) (ω' : ∀ j : Fin m, α j.castSucc) (a a' : α i.castSucc),
        |g (Function.update ω' i a) - g (Function.update ω' i a')| ≤ c i.castSucc := by
      intro i ω' a a'
      simp only [g, ← Finset.sum_sub_distrib, ← mul_sub]
      let df (b : α (Fin.last m)) : ℝ :=
        f (Fin.snoc (Function.update ω' i a) b) - f (Fin.snoc (Function.update ω' i a') b)
      calc |∑ b, w (Fin.last m) b * df b|
          ≤ ∑ b, |w (Fin.last m) b * df b| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ b, w (Fin.last m) b * |df b| :=
            Finset.sum_congr rfl fun b _ ↦ by rw [abs_mul, abs_of_nonneg (hw0 _ b)]
        _ ≤ ∑ b, w (Fin.last m) b * c i.castSucc := by
            refine Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left ?_ (hw0 _ b)
            have hu1 : Function.update (Fin.snoc ω' b) i.castSucc a =
                Fin.snoc (Function.update ω' i a) b := by
              ext k; refine Fin.lastCases ?_ (fun j ↦ ?_) k
              · simp [(Fin.castSucc_ne_last i).symm]
              · by_cases hji : j = i
                · subst hji; simp
                · have hne : j.castSucc ≠ i.castSucc := fun h ↦ hji (Fin.castSucc_inj.mp h)
                  simp [hji, hne]
            have hu2 : Function.update (Fin.snoc ω' b) i.castSucc a' =
                Fin.snoc (Function.update ω' i a') b := by
              ext k; refine Fin.lastCases ?_ (fun j ↦ ?_) k
              · simp [(Fin.castSucc_ne_last i).symm]
              · by_cases hji : j = i
                · subst hji; simp
                · have hne : j.castSucc ≠ i.castSucc := fun h ↦ hji (Fin.castSucc_inj.mp h)
                  simp [hji, hne]
            dsimp only [df]; rw [← hu1, ← hu2]; exact hlip i.castSucc (Fin.snoc ω' b) a a'
        _ = c i.castSucc := by rw [← Finset.sum_mul, hw1, one_mul]
    have hconst_g : ∀ (i : Fin m) (ω' : ∀ j : Fin m, α j.castSucc) (a a' : α i.castSucc),
        a ∉ S i.castSucc → a' ∉ S i.castSucc →
        g (Function.update ω' i a) = g (Function.update ω' i a') := by
      intro i ω' a a' ha ha'
      refine Finset.sum_congr rfl fun b _ ↦ congrArg _ ?_
      have hu1 : Function.update (Fin.snoc ω' b) i.castSucc a =
          Fin.snoc (Function.update ω' i a) b := by
        ext k; refine Fin.lastCases ?_ (fun j ↦ ?_) k
        · simp [(Fin.castSucc_ne_last i).symm]
        · by_cases hji : j = i
          · subst hji; simp
          · have hne : j.castSucc ≠ i.castSucc := fun h ↦ hji (Fin.castSucc_inj.mp h)
            simp [hji, hne]
      have hu2 : Function.update (Fin.snoc ω' b) i.castSucc a' =
          Fin.snoc (Function.update ω' i a') b := by
        ext k; refine Fin.lastCases ?_ (fun j ↦ ?_) k
        · simp [(Fin.castSucc_ne_last i).symm]
        · by_cases hji : j = i
          · subst hji; simp
          · have hne : j.castSucc ≠ i.castSucc := fun h ↦ hji (Fin.castSucc_inj.mp h)
            simp [hji, hne]
      rw [← hu1, ← hu2]; exact hconst i.castSucc (Fin.snoc ω' b) a a' ha ha'
    have hih := ih (w := w') (fun i ↦ hw0 i.castSucc) (fun i ↦ hw1 i.castSucc) g
      (fun i ↦ S i.castSucc) (fun i ↦ c i.castSucc) (fun i ↦ hc0 i.castSucc)
      hlip_g hconst_g (fun i ↦ ht i.castSucc)
    have hsplit : ∑ ω, prodDistWeight w ω * Real.exp (t * (f ω - μ)) =
        ∑ ω', prodDistWeight w' ω' * Real.exp (t * (g ω' - μ)) *
          ∑ a, w (Fin.last m) a * Real.exp (t * (f (Fin.snoc ω' a) - g ω')) := by
      rw [hsum_eq]
      refine Finset.sum_congr rfl fun ω' _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hweight, show t * (f (Fin.snoc ω' a) - μ) =
        t * (g ω' - μ) + t * (f (Fin.snoc ω' a) - g ω') by ring, Real.exp_add]
      ring
    rw [hsplit, Fin.sum_univ_castSucc, mul_add, Real.exp_add]
    calc ∑ ω', prodDistWeight w' ω' * Real.exp (t * (g ω' - μ)) *
            ∑ a, w (Fin.last m) a * Real.exp (t * (f (Fin.snoc ω' a) - g ω'))
        ≤ ∑ ω', prodDistWeight w' ω' * Real.exp (t * (g ω' - μ)) *
            Real.exp (t ^ 2 * ((∑ a ∈ S (Fin.last m), w (Fin.last m) a) *
              (c (Fin.last m)) ^ 2)) :=
          Finset.sum_le_sum fun ω' _ ↦ mul_le_mul_of_nonneg_left (hstep1 ω')
            (mul_nonneg (prodDistWeight_nonneg (fun i ↦ hw0 i.castSucc) ω') (Real.exp_pos _).le)
      _ = (∑ ω', prodDistWeight w' ω' * Real.exp (t * (g ω' - μ))) *
            Real.exp (t ^ 2 * ((∑ a ∈ S (Fin.last m), w (Fin.last m) a) *
              (c (Fin.last m)) ^ 2)) := by rw [← Finset.sum_mul]
      _ ≤ Real.exp (t ^ 2 * ∑ i : Fin m, (∑ a ∈ S i.castSucc, w i.castSucc a) *
              (c i.castSucc) ^ 2) *
            Real.exp (t ^ 2 * ((∑ a ∈ S (Fin.last m), w (Fin.last m) a) *
              (c (Fin.last m)) ^ 2)) :=
          mul_le_mul_of_nonneg_right (hμ ▸ hih) (Real.exp_pos _).le

/-- **Upper-tail Freedman/Bernstein inequality** for a finite independent product distribution. -/
theorem prodDist_upper_tail {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    {w : ∀ i, α i → ℝ}
    (hw0 : ∀ i a, 0 ≤ w i a) (hw1 : ∀ i, ∑ a, w i a = 1)
    (f : (∀ i, α i) → ℝ) (S : ∀ i, Finset (α i)) (c : Fin m → ℝ) {b V u : ℝ}
    (hc0 : ∀ i, 0 ≤ c i) (hcb : ∀ i, c i ≤ b) (hb0 : 0 ≤ b)
    (hV : ∑ i : Fin m, (∑ a ∈ S i, w i a) * (c i) ^ 2 ≤ V) (hu : 0 < u)
    (hlip : ∀ (i : Fin m) (ω : ∀ j, α j) (a a' : α i),
      |f (Function.update ω i a) - f (Function.update ω i a')| ≤ c i)
    (hconst : ∀ (i : Fin m) (ω : ∀ j, α j) (a a' : α i),
      a ∉ S i → a' ∉ S i → f (Function.update ω i a) = f (Function.update ω i a'))
    (hdenom : 0 < 2 * V + b * u) :
    let μ := ∑ ω, prodDistWeight w ω * f ω
    ∑ ω ∈ Finset.univ.filter (fun ω ↦ u ≤ f ω - μ), prodDistWeight w ω ≤
      Real.exp (- u ^ 2 / (4 * V + 2 * b * u)) := by
  intro μ
  have hV0 : 0 ≤ V := le_trans (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (Finset.sum_nonneg fun a _ ↦ hw0 i a) (sq_nonneg _)) hV
  let t : ℝ := u / (2 * V + b * u)
  have ht0 : 0 ≤ t := div_nonneg hu.le hdenom.le
  have htc : ∀ i, |t| * c i ≤ 1 := fun i ↦ by
    rw [abs_of_nonneg ht0]
    calc t * c i ≤ t * b := mul_le_mul_of_nonneg_left (hcb i) ht0
      _ = (b * u) / (2 * V + b * u) := by dsimp [t]; ring
      _ ≤ 1 := (div_le_one hdenom).mpr (by linarith)
  have hmgf := prodDist_mgf_le hw0 hw1 f S c hc0 hlip hconst htc
  have hmarkov : Real.exp (t * u) *
      (∑ ω ∈ Finset.univ.filter (fun ω ↦ u ≤ f ω - μ), prodDistWeight w ω) ≤
      ∑ ω, prodDistWeight w ω * Real.exp (t * (f ω - μ)) := by
    rw [Finset.mul_sum]
    calc ∑ ω ∈ Finset.univ.filter (fun ω ↦ u ≤ f ω - μ),
            Real.exp (t * u) * prodDistWeight w ω
        ≤ ∑ ω ∈ Finset.univ.filter (fun ω ↦ u ≤ f ω - μ),
            prodDistWeight w ω * Real.exp (t * (f ω - μ)) := by
          refine Finset.sum_le_sum fun ω hω ↦ ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hω).2 ht0))
            (prodDistWeight_nonneg hw0 ω)
      _ ≤ ∑ ω, prodDistWeight w ω * Real.exp (t * (f ω - μ)) :=
          Finset.sum_le_univ_sum_of_nonneg fun ω ↦
            mul_nonneg (prodDistWeight_nonneg hw0 ω) (Real.exp_pos _).le
  have h1 : ∑ ω ∈ Finset.univ.filter (fun ω ↦ u ≤ f ω - μ), prodDistWeight w ω ≤
      Real.exp (t ^ 2 * V - t * u) := by
    have h2 : Real.exp (t * u) *
        (∑ ω ∈ Finset.univ.filter (fun ω ↦ u ≤ f ω - μ), prodDistWeight w ω) ≤
        Real.exp (t ^ 2 * V) :=
      hmarkov.trans (hmgf.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hV (sq_nonneg t))))
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact h2
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  have hden2 : 0 < 4 * V + 2 * b * u := by linarith
  have hmain : t ^ 2 * V - t * u ≤ - u ^ 2 / (4 * V + 2 * b * u) := by
    rw [le_div_iff₀ hden2]
    have ht_mul : t * (2 * V + b * u) = u := div_mul_cancel₀ u hdenom.ne'
    have h4 : 4 * V + 2 * b * u = 2 * (2 * V + b * u) := by ring
    rw [h4]
    have hcal : (t ^ 2 * V - t * u) * (2 * (2 * V + b * u)) = 2 * t * u * V - 2 * u ^ 2 := by
      calc (t ^ 2 * V - t * u) * (2 * (2 * V + b * u))
          = 2 * t * (t * (2 * V + b * u)) * V - 2 * (t * (2 * V + b * u)) * u := by ring
        _ = 2 * t * u * V - 2 * u ^ 2 := by rw [ht_mul]; ring
    rw [hcal]
    have h2tV : 2 * t * V ≤ u := by
      have : 2 * t * V ≤ t * (2 * V + b * u) := by nlinarith
      linarith
    nlinarith
  exact hmain

/-- **Lower-tail Freedman/Bernstein inequality** for a finite independent product distribution. -/
theorem prodDist_lower_tail {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    {w : ∀ i, α i → ℝ}
    (hw0 : ∀ i a, 0 ≤ w i a) (hw1 : ∀ i, ∑ a, w i a = 1)
    (f : (∀ i, α i) → ℝ) (S : ∀ i, Finset (α i)) (c : Fin m → ℝ) {b V u : ℝ}
    (hc0 : ∀ i, 0 ≤ c i) (hcb : ∀ i, c i ≤ b) (hb0 : 0 ≤ b)
    (hV : ∑ i : Fin m, (∑ a ∈ S i, w i a) * (c i) ^ 2 ≤ V) (hu : 0 < u)
    (hlip : ∀ (i : Fin m) (ω : ∀ j, α j) (a a' : α i),
      |f (Function.update ω i a) - f (Function.update ω i a')| ≤ c i)
    (hconst : ∀ (i : Fin m) (ω : ∀ j, α j) (a a' : α i),
      a ∉ S i → a' ∉ S i → f (Function.update ω i a) = f (Function.update ω i a'))
    (hdenom : 0 < 2 * V + b * u) :
    let μ := ∑ ω, prodDistWeight w ω * f ω
    ∑ ω ∈ Finset.univ.filter (fun ω ↦ u ≤ μ - f ω), prodDistWeight w ω ≤
      Real.exp (- u ^ 2 / (4 * V + 2 * b * u)) := by
  intro μ
  have hneg := prodDist_upper_tail hw0 hw1 (fun ω ↦ - f ω) S c hc0 hcb hb0 hV hu
    (fun i ω a a' ↦ by simpa only [neg_sub_neg, abs_sub_comm] using hlip i ω a a')
    (fun i ω a a' ha ha' ↦ congrArg Neg.neg (hconst i ω a a' ha ha')) hdenom
  have hμneg : ∑ ω, prodDistWeight w ω * (- f ω) = - μ := by
    simp only [mul_neg, Finset.sum_neg_distrib, μ]
  simpa only [hμneg, sub_neg_eq_add, neg_add_eq_sub] using hneg

/-- **Two-sided Freedman/Bernstein inequality** for a finite independent product distribution. -/
theorem prodDist_abs_tail {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    {w : ∀ i, α i → ℝ}
    (hw0 : ∀ i a, 0 ≤ w i a) (hw1 : ∀ i, ∑ a, w i a = 1)
    (f : (∀ i, α i) → ℝ) (S : ∀ i, Finset (α i)) (c : Fin m → ℝ) {b V u : ℝ}
    (hc0 : ∀ i, 0 ≤ c i) (hcb : ∀ i, c i ≤ b) (hb0 : 0 ≤ b)
    (hV : ∑ i : Fin m, (∑ a ∈ S i, w i a) * (c i) ^ 2 ≤ V) (hu : 0 < u)
    (hlip : ∀ (i : Fin m) (ω : ∀ j, α j) (a a' : α i),
      |f (Function.update ω i a) - f (Function.update ω i a')| ≤ c i)
    (hconst : ∀ (i : Fin m) (ω : ∀ j, α j) (a a' : α i),
      a ∉ S i → a' ∉ S i → f (Function.update ω i a) = f (Function.update ω i a'))
    (hdenom : 0 < 2 * V + b * u) :
    let μ := ∑ ω, prodDistWeight w ω * f ω
    ∑ ω ∈ Finset.univ.filter (fun ω ↦ u ≤ |f ω - μ|), prodDistWeight w ω ≤
      2 * Real.exp (- u ^ 2 / (4 * V + 2 * b * u)) := by
  classical
  intro μ
  let A := Finset.univ.filter (fun ω ↦ u ≤ f ω - μ)
  let B := Finset.univ.filter (fun ω ↦ u ≤ μ - f ω)
  have hsub : Finset.univ.filter (fun ω ↦ u ≤ |f ω - μ|) ⊆ A ∪ B := by
    intro ω hω
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    rcases le_abs.mp hω with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  calc ∑ ω ∈ Finset.univ.filter (fun ω ↦ u ≤ |f ω - μ|), prodDistWeight w ω
      ≤ ∑ ω ∈ A ∪ B, prodDistWeight w ω :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ ↦ prodDistWeight_nonneg hw0 ω
    _ ≤ (∑ ω ∈ A, prodDistWeight w ω) + (∑ ω ∈ B, prodDistWeight w ω) := by
        have hnonneg : 0 ≤ ∑ ω ∈ A ∩ B, prodDistWeight w ω :=
          Finset.sum_nonneg fun ω _ ↦ prodDistWeight_nonneg hw0 ω
        linarith [Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := prodDistWeight w)]
    _ ≤ 2 * Real.exp (- u ^ 2 / (4 * V + 2 * b * u)) := by
        linarith [prodDist_upper_tail hw0 hw1 f S c hc0 hcb hb0 hV hu hlip hconst hdenom,
          prodDist_lower_tail hw0 hw1 f S c hc0 hcb hb0 hV hu hlip hconst hdenom]

/-- Bernoulli weight function on `Bool` with parameter `p`. -/
def bernoulliBoolWeight (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- Definitional equality unfolding `bernoulliBoolWeight`. -/
lemma bernoulliBoolWeight_def (p : ℝ) (b : Bool) :
    bernoulliBoolWeight p b = if b then p else 1 - p := rfl

/-- `bernoulliBoolWeight p` is nonnegative for `p ∈ [0, 1]`. -/
lemma bernoulliBoolWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    0 ≤ bernoulliBoolWeight p b := by
  cases b <;> simp [bernoulliBoolWeight_def] <;> linarith

/-- `bernoulliBoolWeight p` sums to `1` over `Bool`. -/
lemma sum_bernoulliBoolWeight (p : ℝ) : ∑ b : Bool, bernoulliBoolWeight p b = 1 := by
  simp [bernoulliBoolWeight_def]

/-- **Bernoulli product Freedman/Bernstein two-sided concentration** on `Fin m → Bool`. -/
theorem bernoulliBool_abs_tail {m : ℕ} {q : Fin m → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)
    (f : (Fin m → Bool) → ℝ) (c : Fin m → ℝ) {b V u : ℝ}
    (hc0 : ∀ i, 0 ≤ c i) (hcb : ∀ i, c i ≤ b) (hb0 : 0 ≤ b)
    (hV : ∑ i : Fin m, q i * (c i) ^ 2 ≤ V) (hu : 0 < u)
    (hlip : ∀ (i : Fin m) (ω : Fin m → Bool),
      |f (Function.update ω i true) - f (Function.update ω i false)| ≤ c i)
    (hdenom : 0 < 2 * V + b * u) :
    let w : ∀ _ : Fin m, Bool → ℝ := fun i ↦ bernoulliBoolWeight (q i)
    let μ := ∑ ω, prodDistWeight w ω * f ω
    ∑ ω ∈ Finset.univ.filter (fun ω ↦ u ≤ |f ω - μ|), prodDistWeight w ω ≤
      2 * Real.exp (- u ^ 2 / (4 * V + 2 * b * u)) := by
  refine prodDist_abs_tail (fun i ↦ bernoulliBoolWeight_nonneg (hq0 i) (hq1 i))
    (fun i ↦ sum_bernoulliBoolWeight (q i)) f (fun _ ↦ {true}) c hc0 hcb hb0 ?_ hu ?_ ?_ hdenom
  · simpa [bernoulliBoolWeight_def] using hV
  · intro i ω a a'
    cases a <;> cases a'
    · simp [hc0 i]
    · rw [abs_sub_comm]; exact hlip i ω
    · exact hlip i ω
    · simp [hc0 i]
  · intro i ω a a' ha ha'
    cases a <;> cases a' <;> simp_all

/-- Expectation of a sum of indicator variables under `prodDistWeight (bernoulliBoolWeight q)`. -/
lemma sum_prodDistWeight_bernoulli_sum {m : ℕ} (q : Fin m → ℝ) (s : Finset (Fin m))
    (a : Fin m → ℝ) :
    let w : ∀ _ : Fin m, Bool → ℝ := fun i ↦ bernoulliBoolWeight (q i)
    ∑ ω : Fin m → Bool, prodDistWeight w ω * (∑ i ∈ s, if ω i then a i else 0) =
      ∑ i ∈ s, q i * a i := by
  intro w
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : ∀ ω : Fin m → Bool,
      prodDistWeight w ω * (if ω i then a i else 0) =
        ∏ j : Fin m, if j = i then (if ω j then q i * a i else 0) else w j (ω j) := fun ω ↦ by
    simp only [prodDistWeight_def]
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ w j (ω j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ
        (fun j ↦ if j = i then (if ω j then q i * a i else 0) else w j (ω j))
        (Finset.mem_univ i)]
    have hrest : ∏ j ∈ Finset.univ.erase i,
        (if j = i then (if ω j then q i * a i else 0) else w j (ω j)) =
        ∏ j ∈ Finset.univ.erase i, w j (ω j) :=
      Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
    rw [hrest]
    cases ω i <;> simp [w, bernoulliBoolWeight_def]; ring
  let g (j : Fin m) (b : Bool) : ℝ :=
    if j = i then (if b then q i * a i else 0) else w j b
  have hsum_eq : (∑ ω : Fin m → Bool, ∏ j : Fin m, g j (ω j)) =
      ∏ j : Fin m, ∑ b : Bool, g j b := (Fintype.prod_sum g).symm
  simp_rw [h1]
  change (∑ ω : Fin m → Bool, ∏ j : Fin m, g j (ω j)) = q i * a i
  rw [hsum_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest : ∏ j ∈ Finset.univ.erase i, ∑ b : Bool, g j b = 1 :=
    Finset.prod_eq_one fun j hj ↦ by
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hterm : (∑ b : Bool, g j b) = ∑ b : Bool, bernoulliBoolWeight (q j) b :=
        Finset.sum_congr rfl fun b _ ↦ by simp [g, hji, w]
      rw [hterm, sum_bernoulliBoolWeight]
  rw [hrest, mul_one]
  simp [g]

/-- **Probabilistic existence on a finite product space**: if the total weight of all bad events
is strictly less than `1`, there exists an outcome avoiding every bad event. -/
theorem exists_good_of_prodDist_sum_lt_one {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    {w : ∀ i, α i → ℝ} (hw0 : ∀ i a, 0 ≤ w i a) (hw1 : ∀ i, ∑ a, w i a = 1)
    {ι : Type*} (I : Finset ι) (Bad : ι → (∀ i, α i) → Prop) [∀ j ω, Decidable (Bad j ω)]
    (hsum : ∑ j ∈ I, ∑ ω ∈ Finset.univ.filter (Bad j), prodDistWeight w ω < 1) :
    ∃ ω : ∀ i, α i, ∀ j ∈ I, ¬ Bad j ω := by
  classical
  have hsub : ∀ s : Finset ι,
      ∑ ω ∈ s.biUnion (fun j ↦ Finset.univ.filter (Bad j)), prodDistWeight w ω ≤
        ∑ j ∈ s, ∑ ω ∈ Finset.univ.filter (Bad j), prodDistWeight w ω := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hu := Finset.sum_union_inter (s₁ := Finset.univ.filter (Bad a))
        (s₂ := s.biUnion (fun j ↦ Finset.univ.filter (Bad j))) (f := prodDistWeight w)
      have hnonneg : 0 ≤ ∑ ω ∈ Finset.univ.filter (Bad a) ∩
          s.biUnion (fun j ↦ Finset.univ.filter (Bad j)), prodDistWeight w ω :=
        Finset.sum_nonneg fun ω _ ↦ prodDistWeight_nonneg hw0 ω
      linarith
  by_contra hall
  push Not at hall
  have hcov : Finset.univ ⊆ I.biUnion (fun j ↦ Finset.univ.filter (Bad j)) := by
    intro ω _
    rcases hall ω with ⟨j, hjI, hbad⟩
    exact Finset.mem_biUnion.mpr ⟨j, hjI, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩⟩
  have h1 : (1 : ℝ) ≤ ∑ ω ∈ I.biUnion (fun j ↦ Finset.univ.filter (Bad j)),
      prodDistWeight w ω := by
    rw [← sum_prodDistWeight hw1]
    exact Finset.sum_le_sum_of_subset_of_nonneg hcov fun ω _ _ ↦ prodDistWeight_nonneg hw0 ω
  linarith [hsub I]

end ProductConcentration

/-! ### Section 3: Adaptive Martingale Pessimistic Estimator -/

section AdaptiveMartingale

/-- **Adaptive martingale existence via pessimistic estimator**: given `m` steps starting from
`s₀` where each step chooses from a nonempty set `step t s` such that every monitor `Φ j`
increases by an amount in `[0, 1]` with average at most `q j t`, if the MGF potential at `t = 0`
is strictly less than `1`, there exists a valid path keeping `Φ j (s t) < B j` at all steps. -/
theorem exists_adaptive_path_of_mgf {S ι : Type*} (m : ℕ) (s₀ : S)
    (step : Fin m → S → Finset S) (hne : ∀ t s, (step t s).Nonempty)
    (J : Finset ι) (Φ : ι → S → ℝ) (q : ι → Fin m → ℝ) (B : ι → ℝ) {tParam : ℝ}
    (htPos : 0 < tParam)
    (hinit : ∀ j ∈ J, Φ j s₀ = 0)
    (hinc0 : ∀ j ∈ J, ∀ (t : Fin m) (s : S), ∀ s' ∈ step t s, 0 ≤ Φ j s' - Φ j s)
    (hinc1 : ∀ j ∈ J, ∀ (t : Fin m) (s : S), ∀ s' ∈ step t s, Φ j s' - Φ j s ≤ 1)
    (havg : ∀ j ∈ J, ∀ (t : Fin m) (s : S),
      (∑ s' ∈ step t s, (Φ j s' - Φ j s)) ≤ ((step t s).card : ℝ) * q j t)
    (hpot : ∑ j ∈ J, Real.exp ((Real.exp tParam - 1) * (∑ t : Fin m, q j t) - tParam * B j) < 1) :
    ∃ path : Fin (m + 1) → S,
      path 0 = s₀ ∧
      (∀ t : Fin m, path t.succ ∈ step t (path t.castSucc)) ∧
      (∀ j ∈ J, ∀ k : Fin (m + 1), Φ j (path k) < B j) := by
  let pot (k : ℕ) (s : S) : ℝ :=
    ∑ j ∈ J, Real.exp (tParam * (Φ j s - B j) +
      (Real.exp tParam - 1) * ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ k ≤ t.val), q j t)
  have hstep : ∀ (t : Fin m) (s : S),
      ∃ s' ∈ step t s, pot (t.val + 1) s' ≤ pot t.val s := by
    intro t s
    have hcard_pos : (0 : ℝ) < ((step t s).card : ℝ) := by
      exact_mod_cast (hne t s).card_pos
    have hsum_le : ∑ s' ∈ step t s, pot (t.val + 1) s' ≤ ((step t s).card : ℝ) * pot t.val s := by
      simp only [pot]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      let tail := ∑ u ∈ Finset.univ.filter (fun u : Fin m ↦ t.val + 1 ≤ u.val), q j u
      have hsplit_tail : ∑ u ∈ Finset.univ.filter (fun u : Fin m ↦ t.val ≤ u.val), q j u =
          q j t + tail := by
        have hfilt : Finset.univ.filter (fun u : Fin m ↦ t.val ≤ u.val) =
            insert t (Finset.univ.filter (fun u : Fin m ↦ t.val + 1 ≤ u.val)) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          exact ⟨fun hu ↦ by
            by_cases htu : u = t
            · exact Or.inl htu
            · exact Or.inr (by omega),
            fun h ↦ h.elim (fun h ↦ h ▸ le_rfl) (fun h ↦ by omega)⟩
        have hnotmem : t ∉ Finset.univ.filter (fun u : Fin m ↦ t.val + 1 ≤ u.val) := by
          simp
        rw [hfilt, Finset.sum_insert hnotmem]
      have hbase_nonneg : 0 ≤ Real.exp (tParam * (Φ j s - B j) +
          (Real.exp tParam - 1) * tail) := (Real.exp_pos _).le
      calc ∑ s' ∈ step t s, Real.exp (tParam * (Φ j s' - B j) + (Real.exp tParam - 1) * tail)
          = Real.exp (tParam * (Φ j s - B j) + (Real.exp tParam - 1) * tail) *
              ∑ s' ∈ step t s, Real.exp (tParam * (Φ j s' - Φ j s)) := by
            rw [Finset.mul_sum (s := step t s)]
            exact Finset.sum_congr rfl fun s' _ ↦ by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (tParam * (Φ j s - B j) + (Real.exp tParam - 1) * tail) *
              ∑ s' ∈ step t s, ((1 : ℝ) + (Real.exp tParam - 1) * (Φ j s' - Φ j s)) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun s' hs' ↦
                real_exp_mul_le_linear (hinc0 j hj t s s' hs') (hinc1 j hj t s s' hs'))
              hbase_nonneg
        _ ≤ Real.exp (tParam * (Φ j s - B j) + (Real.exp tParam - 1) * tail) *
              (((step t s).card : ℝ) * (1 + (Real.exp tParam - 1) * q j t)) := by
            refine mul_le_mul_of_nonneg_left ?_ hbase_nonneg
            have hsum1 : ∑ s' ∈ step t s, ((1 : ℝ) + (Real.exp tParam - 1) * (Φ j s' - Φ j s)) =
                ((step t s).card : ℝ) +
                  (Real.exp tParam - 1) * ∑ s' ∈ step t s, (Φ j s' - Φ j s) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
                ← Finset.mul_sum]
            rw [hsum1]
            have hexp_pos : 0 ≤ Real.exp tParam - 1 := by
              linarith [Real.add_one_le_exp tParam]
            have hmul := mul_le_mul_of_nonneg_left (havg j hj t s) hexp_pos
            linarith
        _ ≤ Real.exp (tParam * (Φ j s - B j) + (Real.exp tParam - 1) * tail) *
              (((step t s).card : ℝ) * Real.exp ((Real.exp tParam - 1) * q j t)) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (by linarith [Real.add_one_le_exp ((Real.exp tParam - 1) * q j t)])
                hcard_pos.le)
              hbase_nonneg
        _ = ((step t s).card : ℝ) *
              Real.exp (tParam * (Φ j s - B j) +
                (Real.exp tParam - 1) * (q j t + tail)) := by
            rw [← mul_assoc, mul_comm _ ((step t s).card : ℝ), mul_assoc, ← Real.exp_add]
            congr 2; ring
        _ = ((step t s).card : ℝ) *
              Real.exp (tParam * (Φ j s - B j) +
                (Real.exp tParam - 1) * ∑ u ∈ Finset.univ.filter (fun u : Fin m ↦ t.val ≤ u.val),
                  q j u) := by rw [hsplit_tail]
    by_contra hall
    push Not at hall
    have hgt : ((step t s).card : ℝ) * pot t.val s < ∑ s' ∈ step t s, pot (t.val + 1) s' := by
      have := Finset.sum_lt_sum_of_nonempty (hne t s) hall
      simpa [Finset.sum_const, nsmul_eq_mul] using this
    linarith
  let next (t : Fin m) (s : S) : S := (hstep t s).choose
  have hnext_mem : ∀ t s, next t s ∈ step t s := fun t s ↦ (hstep t s).choose_spec.1
  have hnext_pot : ∀ t s, pot (t.val + 1) (next t s) ≤ pot t.val s :=
    fun t s ↦ (hstep t s).choose_spec.2
  let go : (k : ℕ) → k ≤ m → S := fun k ↦ Nat.rec (fun _ ↦ s₀)
    (fun k ih hk ↦ next ⟨k, by omega⟩ (ih (by omega))) k
  let path : Fin (m + 1) → S := fun k ↦ go k.val (by omega)
  have hpath0 : path 0 = s₀ := rfl
  have hpath_step : ∀ t : Fin m, path t.succ ∈ step t (path t.castSucc) := fun t ↦
    hnext_mem t (go t.val (by omega))
  have hpot_le : ∀ (k : ℕ) (hk : k ≤ m), pot k (go k hk) ≤ pot 0 s₀ := by
    intro k hk
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      exact (hnext_pot ⟨k, by omega⟩ (go k (by omega))).trans (ih (by omega))
  have hpot0 : pot 0 s₀ =
      ∑ j ∈ J, Real.exp ((Real.exp tParam - 1) * (∑ t : Fin m, q j t) - tParam * B j) := by
    refine Finset.sum_congr rfl fun j hj ↦ congrArg Real.exp ?_
    have hfilt : Finset.univ.filter (fun t : Fin m ↦ 0 ≤ t.val) = Finset.univ := by ext; simp
    rw [hinit j hj, hfilt]; ring
  have hmono : ∀ j ∈ J, ∀ (k : ℕ) (hk : k ≤ m), Φ j (go k hk) ≤ Φ j (go m le_rfl) := by
    intro j hj k hk
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    induction d generalizing k with
    | zero =>
      have hkm : k = m := by omega
      subst hkm; exact le_rfl
    | succ d ih =>
      have hk1 : k + 1 ≤ m := by omega
      have h1 : Φ j (go k hk) ≤ Φ j (go (k + 1) hk1) := by
        linarith [hinc0 j hj ⟨k, by omega⟩ (go k hk) (go (k + 1) hk1) (hnext_mem ⟨k, by omega⟩ _)]
      exact h1.trans (ih (k + 1) hk1 (by omega))
  refine ⟨path, hpath0, hpath_step, fun j hj k ↦ ?_⟩
  have hpot_m : pot m (go m le_rfl) < 1 := (hpot_le m le_rfl).trans_lt (hpot0 ▸ hpot)
  have hfilt_m : Finset.univ.filter (fun t : Fin m ↦ m ≤ t.val) = ∅ := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    omega
  have hterm_le : Real.exp (tParam * (Φ j (go m le_rfl) - B j)) ≤ pot m (go m le_rfl) := by
    have hsingle := Finset.single_le_sum
      (f := fun j' ↦ Real.exp (tParam * (Φ j' (go m le_rfl) - B j') +
        (Real.exp tParam - 1) *
          ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ m ≤ t.val), q j' t))
      (fun j' _ ↦ (Real.exp_pos _).le) hj
    dsimp only [pot]
    simpa only [hfilt_m, Finset.sum_empty, mul_zero, add_zero] using hsingle
  have hexp_lt : Real.exp (tParam * (Φ j (go m le_rfl) - B j)) < 1 := hterm_le.trans_lt hpot_m
  have hneg : tParam * (Φ j (go m le_rfl) - B j) < 0 := by
    rwa [← Real.exp_zero, Real.exp_lt_exp] at hexp_lt
  have hlt_m : Φ j (go m le_rfl) < B j := by nlinarith
  exact (hmono j hj k.val (by omega)).trans_lt hlt_m

end AdaptiveMartingale

/-! ### Section 4: Erdős (1964) / Kővári–Sós–Turán Multipartite Blowup Lemma -/

section MultipartiteBlowup

/-- Elementary ratio lower bound `(Nat.choose d M : ℝ) / (Nat.choose n M : ℝ) ≥ ((d - M) / n)^M`. -/
private lemma choose_ratio_ge_pow {n d M : ℕ} (hd : M ≤ d) (hn : 0 < n) :
    (((d - M : ℕ) : ℝ) / (n : ℝ)) ^ M * (Nat.choose n M : ℝ) ≤ (Nat.choose d M : ℝ) := by
  have hfac_pos : (0 : ℝ) < (M.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos M
  have h1 : (M.factorial : ℝ) * (Nat.choose n M : ℝ) = (Nat.descFactorial n M : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n M).symm
  have h2 : (M.factorial : ℝ) * (Nat.choose d M : ℝ) = (Nat.descFactorial d M : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose d M).symm
  have hdesc_le : Nat.descFactorial n M ≤ n ^ M := Nat.descFactorial_le_pow n M
  have hdesc_ge : (d - M) ^ M ≤ Nat.descFactorial d M := by
    clear h1 h2 hdesc_le hfac_pos
    induction M generalizing d with
    | zero => simp
    | succ M ih =>
      rw [Nat.descFactorial_succ, pow_succ']
      have hsub : d - (M + 1) ≤ d - M := by omega
      have h1 : (d - (M + 1)) ^ M ≤ (d - M) ^ M := Nat.pow_le_pow_left hsub M
      exact Nat.mul_le_mul (by omega) (h1.trans (ih (by omega)))
  have hmul : (((d - M : ℕ) : ℝ) / (n : ℝ)) ^ M * (Nat.descFactorial n M : ℝ) ≤
      (Nat.descFactorial d M : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ M := pow_pos (by exact_mod_cast hn) M
    rw [div_pow]
    calc ((d - M : ℕ) : ℝ) ^ M / (n : ℝ) ^ M * (Nat.descFactorial n M : ℝ)
        ≤ ((d - M : ℕ) : ℝ) ^ M / (n : ℝ) ^ M * (n : ℝ) ^ M :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hdesc_le) (by positivity)
      _ = ((d - M : ℕ) : ℝ) ^ M := div_mul_cancel₀ _ hn_pos.ne'
      _ ≤ (Nat.descFactorial d M : ℝ) := by exact_mod_cast hdesc_ge
  refine le_of_mul_le_mul_left ?_ hfac_pos
  calc (M.factorial : ℝ) * ((((d - M : ℕ) : ℝ) / (n : ℝ)) ^ M * (Nat.choose n M : ℝ))
      = (((d - M : ℕ) : ℝ) / (n : ℝ)) ^ M * ((M.factorial : ℝ) * (Nat.choose n M : ℝ)) := by ring
    _ = (((d - M : ℕ) : ℝ) / (n : ℝ)) ^ M * (Nat.descFactorial n M : ℝ) := by rw [h1]
    _ ≤ (Nat.descFactorial d M : ℝ) := hmul
    _ = (M.factorial : ℝ) * (Nat.choose d M : ℝ) := h2.symm

/-- **Erdős (1964) / Kővári–Sós–Turán Multipartite Blowup Lemma**: every dense `k`-partite
`k`-uniform hypergraph of density at least `c > 0` on `Fin k → Fin n` contains a complete
balanced `k`-partite blowup `∏ i, S i` with `#(S i) = M` for sufficiently large `n`. -/
theorem exists_complete_multipartite_blowup (k M : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ H : Finset (Fin k → Fin n), c * (n : ℝ) ^ k ≤ (H.card : ℝ) →
        ∃ S : Fin k → Finset (Fin n),
          (∀ i, (S i).card = M) ∧ ∀ f : Fin k → Fin n, (∀ i, f i ∈ S i) → f ∈ H := by
  induction k generalizing c with
  | zero =>
    refine ⟨M, fun n _ H hH ↦ ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun f _ ↦ ?_⟩⟩
    have hpos : 0 < H.card := by
      have hc' : c ≤ (H.card : ℝ) := by simpa using hH
      have : (0 : ℝ) < (H.card : ℝ) := hc.trans_le hc'
      exact_mod_cast this
    rcases Finset.card_pos.mp hpos with ⟨g, hg⟩
    rwa [show f = g from funext fun i ↦ Fin.elim0 i]
  | succ k ih =>
    rcases Nat.eq_zero_or_pos M with rfl | hMpos
    · exact ⟨0, fun n _ H _ ↦
        ⟨fun _ ↦ ∅, fun _ ↦ rfl, fun f hf ↦ (Finset.notMem_empty _ (hf 0)).elim⟩⟩
    let c' : ℝ := (c / 2) * (c / 4) ^ M
    have hc' : 0 < c' := by positivity
    obtain ⟨N₁, hN₁⟩ := ih hc'
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((4 * (M : ℝ) + 4) / c)
    refine ⟨max (max N₁ N₂) (M + 1), fun n hn H hH ↦ ?_⟩
    have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hnM : M + 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : 0 < n := by omega
    have hn_gt : (4 * (M : ℝ) + 4) / c < (n : ℝ) := hN₂.trans_le (by exact_mod_cast hn2)
    have hcn : 4 * (M : ℝ) + 4 < c * (n : ℝ) := by linarith [(div_lt_iff₀ hc).mp hn_gt]
    let deg (g : Fin k → Fin n) : Finset (Fin n) :=
      Finset.univ.filter (fun x ↦ Fin.cons x g ∈ H)
    have hsum_deg : ∑ g : Fin k → Fin n, (deg g).card = H.card := by
      have hcard_eq : (∑ g : Fin k → Fin n, (deg g).card) =
          (Finset.univ.sigma deg).card := (Finset.card_sigma _ _).symm
      rw [hcard_eq]
      refine Finset.card_bij (fun p _ ↦ Fin.cons p.2 p.1)
        (fun p hp ↦ (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2)
        (fun p₁ _ p₂ _ heq ↦ Sigma.ext
          (funext fun j ↦ by simpa using congrFun heq j.succ)
          (heq_of_eq (by simpa using congrFun heq 0)))
        (fun f hf ↦ ⟨⟨fun j ↦ f j.succ, f 0⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            convert hf using 1; exact Fin.cons_self_tail f⟩⟩, Fin.cons_self_tail f⟩)
    let d₀ : ℕ := Nat.floor ((c / 2) * (n : ℝ))
    have hd₀_le : (d₀ : ℝ) ≤ (c / 2) * (n : ℝ) := Nat.floor_le (by positivity)
    have hd₀_gt : (c / 2) * (n : ℝ) - 1 < (d₀ : ℝ) := Nat.sub_one_lt_floor _
    have hMd₀ : M ≤ d₀ := by
      have : (M : ℝ) < (d₀ : ℝ) := by linarith
      exact_mod_cast this.le
    let Good : Finset (Fin k → Fin n) := Finset.univ.filter (fun g ↦ d₀ ≤ (deg g).card)
    have hGood_card : (c / 2) * (n : ℝ) ^ k ≤ (Good.card : ℝ) := by
      have hsplit : (H.card : ℝ) =
          (∑ g ∈ Good, ((deg g).card : ℝ)) + (∑ g ∈ Goodᶜ, ((deg g).card : ℝ)) := by
        rw [← hsum_deg, Nat.cast_sum, ← Finset.sum_add_sum_compl Good]
      have h1 : ∑ g ∈ Good, ((deg g).card : ℝ) ≤ (Good.card : ℝ) * (n : ℝ) := by
        calc ∑ g ∈ Good, ((deg g).card : ℝ)
            ≤ ∑ _g ∈ Good, (n : ℝ) := Finset.sum_le_sum fun g _ ↦ by
              exact_mod_cast (Finset.card_le_univ (deg g)).trans_eq (Fintype.card_fin n)
          _ = (Good.card : ℝ) * (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ g ∈ Goodᶜ, ((deg g).card : ℝ) ≤ (n : ℝ) ^ k * ((c / 2) * (n : ℝ)) := by
        calc ∑ g ∈ Goodᶜ, ((deg g).card : ℝ)
            ≤ ∑ _g ∈ Goodᶜ, (d₀ : ℝ) := Finset.sum_le_sum fun g hg ↦ by
              have hlt : (deg g).card < d₀ := by
                have hnot : ¬ d₀ ≤ (deg g).card := by
                  simpa [Good] using Finset.mem_compl.mp hg
                omega
              exact_mod_cast hlt.le
          _ = (Goodᶜ.card : ℝ) * (d₀ : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (n : ℝ) ^ k * ((c / 2) * (n : ℝ)) := by
              have hcardc : (Goodᶜ.card : ℝ) ≤ (n : ℝ) ^ k := by
                have hc' := (Finset.card_le_univ Goodᶜ).trans_eq
                  (by simp [Fintype.card_fin] :
                    Fintype.card (Fin k → Fin n) = n ^ k)
                exact_mod_cast hc'
              exact mul_le_mul hcardc hd₀_le (Nat.cast_nonneg _) (by positivity)
      have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      have hpow_succ : (n : ℝ) ^ (k + 1) = (n : ℝ) ^ k * (n : ℝ) := pow_succ _ _
      nlinarith
    let P := (Finset.univ : Finset (Fin n)).powersetCard M
    have hPcard : P.card = Nat.choose n M := by simp [P]
    have hPne : P.Nonempty := Finset.card_pos.mp (hPcard ▸ Nat.choose_pos (by omega))
    let fiber (A : Finset (Fin n)) : Finset (Fin k → Fin n) :=
      Finset.univ.filter (fun g ↦ A ⊆ deg g)
    have hdouble : ∑ A ∈ P, (fiber A).card =
        ∑ g : Fin k → Fin n, Nat.choose (deg g).card M := by
      calc ∑ A ∈ P, (fiber A).card
          = ∑ A ∈ P, ∑ g : Fin k → Fin n, if A ⊆ deg g then 1 else 0 :=
            Finset.sum_congr rfl fun A _ ↦ by simp [fiber]
        _ = ∑ g : Fin k → Fin n, ∑ A ∈ P, if A ⊆ deg g then 1 else 0 := Finset.sum_comm
        _ = ∑ g : Fin k → Fin n, (P.filter (fun A ↦ A ⊆ deg g)).card :=
            Finset.sum_congr rfl fun g _ ↦ by simp
        _ = ∑ g : Fin k → Fin n, Nat.choose (deg g).card M :=
            Finset.sum_congr rfl fun g _ ↦ by
              have heq : P.filter (fun A ↦ A ⊆ deg g) = (deg g).powersetCard M := by
                ext A
                simp only [P, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
                  true_and, and_comm]
              rw [heq, Finset.card_powersetCard]
    have hsum_lb : (P.card : ℝ) * (c' * (n : ℝ) ^ k) ≤ ∑ A ∈ P, ((fiber A).card : ℝ) := by
      rw [← Nat.cast_sum, hdouble, hPcard]
      have hge1 : Good.card * Nat.choose d₀ M ≤
          ∑ g : Fin k → Fin n, Nat.choose (deg g).card M := by
        calc Good.card * Nat.choose d₀ M
            = ∑ _g ∈ Good, Nat.choose d₀ M := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ g ∈ Good, Nat.choose (deg g).card M :=
              Finset.sum_le_sum fun g hg ↦ Nat.choose_le_choose M (Finset.mem_filter.mp hg).2
          _ ≤ ∑ g : Fin k → Fin n, Nat.choose (deg g).card M :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      have hge1R : (Good.card : ℝ) * (Nat.choose d₀ M : ℝ) ≤
          ((∑ g : Fin k → Fin n, Nat.choose (deg g).card M : ℕ) : ℝ) := by
        exact_mod_cast hge1
      have hratio : (c / 4) ^ M * (Nat.choose n M : ℝ) ≤ (Nat.choose d₀ M : ℝ) := by
        have hstep := choose_ratio_ge_pow hMd₀ hn_pos
        have hbase : c / 4 ≤ ((d₀ - M : ℕ) : ℝ) / (n : ℝ) := by
          rw [Nat.cast_sub hMd₀, le_div_iff₀ (by exact_mod_cast hn_pos)]
          linarith
        have hpow_le : (c / 4) ^ M ≤ (((d₀ - M : ℕ) : ℝ) / (n : ℝ)) ^ M :=
          pow_le_pow_left₀ (by positivity) hbase M
        exact (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)).trans hstep
      have hmul : (c / 2) * (n : ℝ) ^ k * ((c / 4) ^ M * (Nat.choose n M : ℝ)) ≤
          (Good.card : ℝ) * (Nat.choose d₀ M : ℝ) :=
        mul_le_mul hGood_card hratio (by positivity) (Nat.cast_nonneg _)
      calc (Nat.choose n M : ℝ) * (c' * (n : ℝ) ^ k)
          = (c / 2) * (n : ℝ) ^ k * ((c / 4) ^ M * (Nat.choose n M : ℝ)) := by dsimp [c']; ring
        _ ≤ (Good.card : ℝ) * (Nat.choose d₀ M : ℝ) := hmul
        _ ≤ ((∑ g : Fin k → Fin n, Nat.choose (deg g).card M : ℕ) : ℝ) := hge1R
    obtain ⟨A, hAP, hAcard⟩ : ∃ A ∈ P, c' * (n : ℝ) ^ k ≤ ((fiber A).card : ℝ) := by
      by_contra hall
      push Not at hall
      have hlt : ∑ A ∈ P, ((fiber A).card : ℝ) < (P.card : ℝ) * (c' * (n : ℝ) ^ k) := by
        simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_lt_sum_of_nonempty hPne hall
      linarith
    obtain ⟨S', hS'card, hS'mem⟩ := hN₁ n hn1 (fiber A) hAcard
    refine ⟨Fin.cons A S', fun i ↦ Fin.cases (Finset.mem_powersetCard.mp hAP).2 hS'card i,
      fun f hf ↦ ?_⟩
    have htail : (fun j : Fin k ↦ f j.succ) ∈ fiber A :=
      hS'mem (fun j ↦ f j.succ) fun j ↦ by simpa using hf j.succ
    have hsub : A ⊆ deg (fun j ↦ f j.succ) := (Finset.mem_filter.mp htail).2
    have h0 : f 0 ∈ A := by simpa using hf 0
    have hcons : Fin.cons (f 0) (fun j ↦ f j.succ) ∈ H := (Finset.mem_filter.mp (hsub h0)).2
    convert hcons using 1
    exact (Fin.cons_self_tail f).symm

end MultipartiteBlowup

/-! ### Section 5: Threshold Lower Bound `1 - 1 / (r + 1) ≤ δ*_{K_r}` -/

namespace SimpleGraph

section ThresholdLowerBound

/-- Balanced `r`-partite graph on `Fin r × Fin ((r - 1) * m)` partitioning each part into `r - 1`
color blocks of size `m`, with all bichromatic edges and `d`-regular monochromatic blocks. -/
def colorBlockGraph (r m d : ℕ) : SimpleGraph (Fin r × Fin ((r - 1) * m)) where
  Adj u v := u.1 ≠ v.1 ∧ (u.2.val / m ≠ v.2.val / m ∨ (u.2.val % m + v.2.val % m) % m < d)
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.elim (fun h ↦ Or.inl h.symm)
    (fun h ↦ Or.inr (by rwa [Nat.add_comm]))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional equality unfolding `colorBlockGraph`. -/
lemma colorBlockGraph_def (r m d : ℕ) :
    colorBlockGraph r m d =
      { Adj := fun u v ↦ u.1 ≠ v.1 ∧
          (u.2.val / m ≠ v.2.val / m ∨ (u.2.val % m + v.2.val % m) % m < d)
        symm := (colorBlockGraph r m d).symm
        loopless := (colorBlockGraph r m d).loopless } := rfl

/-- Adjacency characterization for `colorBlockGraph`. -/
@[simp, grind =] lemma colorBlockGraph_adj {r m d : ℕ} {u v : Fin r × Fin ((r - 1) * m)} :
    (colorBlockGraph r m d).Adj u v ↔
      u.1 ≠ v.1 ∧ (u.2.val / m ≠ v.2.val / m ∨ (u.2.val % m + v.2.val % m) % m < d) := Iff.rfl

/-- Decidable adjacency for `colorBlockGraph`. -/
instance instDecidableRelColorBlockGraphAdj (r m d : ℕ) :
    DecidableRel (colorBlockGraph r m d).Adj :=
  fun _ _ ↦ decidable_of_iff' _ colorBlockGraph_adj

/-- Bijection between `Fin ((r - 1) * m)` and `Fin (r - 1) × Fin m` via division and remainder
by `m`. -/
private def divModEquiv {r m : ℕ} (hm : 0 < m) :
    Fin ((r - 1) * m) ≃ Fin (r - 1) × Fin m where
  toFun u := (⟨u.val / m, (Nat.div_lt_iff_lt_mul hm).mpr u.isLt⟩, ⟨u.val % m, Nat.mod_lt u.val hm⟩)
  invFun p := ⟨p.1.val * m + p.2.val, by
    calc p.1.val * m + p.2.val < p.1.val * m + m := Nat.add_lt_add_left p.2.isLt _
      _ = (p.1.val + 1) * m := by ring
      _ ≤ (r - 1) * m := Nat.mul_le_mul_right m p.1.isLt⟩
  left_inv u := Fin.ext (by dsimp only; rw [mul_comm]; exact Nat.div_add_mod u.val m)
  right_inv p := Prod.ext
    (Fin.ext (by
      dsimp only
      rw [mul_comm p.1.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt p.2.isLt, add_zero]))
    (Fin.ext (by
      dsimp only
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]))

/-- Every vertex in part `i` of `colorBlockGraph r m d` (`2 ≤ r`, `0 < m`, `d ≤ m`) has
cross-degree `(r - 2) * m + d` into every other part `j ≠ i`. -/
lemma crossDegree_colorBlockGraph {r m d : ℕ} (_hr : 2 ≤ r) (hm : 0 < m) (hd : d ≤ m)
    {i j : Fin r} (hij : i ≠ j) (u : Fin ((r - 1) * m)) :
    (colorBlockGraph r m d).crossDegree (multipartitePart r ((r - 1) * m) j) (i, u) =
      (r - 2) * m + d := by
  let e := divModEquiv (r := r) hm
  let cu : Fin (r - 1) := (e u).1
  let xu : Fin m := (e u).2
  have hnb : (colorBlockGraph r m d).crossNeighbors (multipartitePart r ((r - 1) * m) j) (i, u) =
      (multipartitePart r ((r - 1) * m) j).filter
        (fun v ↦ v.2.val / m ≠ u.val / m ∨ (u.val % m + v.2.val % m) % m < d) := by
    ext ⟨k, w⟩
    simp only [mem_crossNeighbors_iff, Finset.mem_filter, mem_multipartitePart_iff,
      colorBlockGraph_adj]
    refine ⟨fun ⟨hk, _, h⟩ ↦ ⟨hk, h.elim (fun hc ↦ Or.inl hc.symm) Or.inr⟩,
      fun ⟨hk, h⟩ ↦ ⟨hk, hk ▸ hij, h.elim (fun hc ↦ Or.inl hc.symm) Or.inr⟩⟩
  rw [crossDegree_def, hnb, multipartitePart_def, Finset.filter_image,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
  have hbij : (Finset.univ.filter
      (fun w : Fin ((r - 1) * m) ↦ w.val / m ≠ u.val / m ∨ (u.val % m + w.val % m) % m < d)).card =
      (Finset.univ.filter
        (fun p : Fin (r - 1) × Fin m ↦ p.1 ≠ cu ∨ (xu.val + p.2.val) % m < d)).card := by
    refine Finset.card_bij (fun w _ ↦ e w)
      (fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rcases (Finset.mem_filter.mp hw).2 with hc | hmod
        · exact Or.inl (fun h ↦ hc (congrArg Fin.val h))
        · exact Or.inr hmod⟩)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun p hp ↦ ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hpe : e (e.symm p) = p := e.apply_symm_apply p
        have h1 : (e.symm p).val / m = p.1.val := congrArg (fun q ↦ q.1.val) hpe
        have h2 : (e.symm p).val % m = p.2.val := congrArg (fun q ↦ q.2.val) hpe
        rcases (Finset.mem_filter.mp hp).2 with hc | hmod
        · exact Or.inl (by rw [h1]; intro h; exact hc (Fin.ext h))
        · exact Or.inr (by rwa [h2])⟩, e.apply_symm_apply p⟩)
  rw [hbij]
  let A := Finset.univ.filter (fun p : Fin (r - 1) × Fin m ↦ p.1 ≠ cu)
  let B := Finset.univ.filter (fun p : Fin (r - 1) × Fin m ↦ p.1 = cu ∧ (xu.val + p.2.val) % m < d)
  have hunion : Finset.univ.filter
      (fun p : Fin (r - 1) × Fin m ↦ p.1 ≠ cu ∨ (xu.val + p.2.val) % m < d) = A ∪ B := by
    ext p; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun p hpA hpB ↦
    (Finset.mem_filter.mp hpA).2 (Finset.mem_filter.mp hpB).2.1
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hA : A.card = (r - 2) * m := by
    have hprod : A = (Finset.univ.erase cu) ×ˢ (Finset.univ : Finset (Fin m)) := by
      ext p; simp [A]
    rw [hprod, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ cu),
      Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_fin, Nat.sub_sub]
  have hB : B.card = d := by
    refine (Finset.card_bij (fun (p : Fin (r - 1) × Fin m) hp ↦
        (⟨(xu.val + p.2.val) % m, (Finset.mem_filter.mp hp).2.2⟩ : Fin d))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        have h1 := (Finset.mem_filter.mp hp₁).2.1
        have h2 := (Finset.mem_filter.mp hp₂).2.1
        have hmod : (xu.val + p₁.2.val) % m = (xu.val + p₂.2.val) % m := congrArg Fin.val heq
        refine Prod.ext (h1.trans h2.symm) (Fin.ext ?_)
        have hle1 := p₁.2.isLt; have hle2 := p₂.2.isLt; have hxu := xu.isLt
        have hrem : ∀ a < m, (xu.val + a) % m =
            if xu.val + a < m then xu.val + a else xu.val + a - m := fun a ha ↦ by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hrem p₁.2.val hle1, hrem p₂.2.val hle2] at hmod
        split_ifs at hmod <;> omega)
      (fun k _ ↦ by
        let y : ℕ := (k.val + m - xu.val) % m
        have hy : y < m := Nat.mod_lt _ hm
        refine ⟨(cu, ⟨y, hy⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ?_⟩, Fin.ext ?_⟩
        · have hmod : (xu.val + y) % m = k.val := by
            have hk : k.val < m := lt_of_lt_of_le k.isLt hd
            have hxu : xu.val < m := xu.isLt
            dsimp [y]
            rw [Nat.add_mod_mod, show xu.val + (k.val + m - xu.val) = k.val + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hk]
          rw [hmod]; exact k.isLt
        · have hk : k.val < m := lt_of_lt_of_le k.isLt hd
          have hxu : xu.val < m := xu.isLt
          dsimp [y]
          rw [Nat.add_mod_mod, show xu.val + (k.val + m - xu.val) = k.val + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hk])).trans (by simp)
  rw [hA, hB]

/-- Every vertex in `colorBlockGraph r m d` has exactly `d` monochromatic neighbors and
`(r - 2) * m` bichromatic neighbors in every other part `j`. -/
private lemma card_mono_neighbors_colorBlockGraph {r m d : ℕ} (hm : 0 < m) (hd : d ≤ m)
    {i j : Fin r} (hij : i ≠ j) (u : Fin ((r - 1) * m)) :
    ((colorBlockGraph r m d).crossNeighbors (multipartitePart r ((r - 1) * m) j) (i, u) |>.filter
      (fun v ↦ v.2.val / m = u.val / m)).card = d := by
  let e := divModEquiv (r := r) hm
  let cu : Fin (r - 1) := (e u).1
  have hfilt : ((colorBlockGraph r m d).crossNeighbors
      (multipartitePart r ((r - 1) * m) j) (i, u)).filter (fun v ↦ v.2.val / m = u.val / m) =
      (multipartitePart r ((r - 1) * m) j).filter
        (fun v ↦ v.2.val / m = u.val / m ∧ (u.val % m + v.2.val % m) % m < d) := by
    ext ⟨k, w⟩
    simp only [Finset.mem_filter, mem_crossNeighbors_iff, mem_multipartitePart_iff,
      colorBlockGraph_adj]
    refine ⟨fun ⟨⟨hk, _, h⟩, heq⟩ ↦ ⟨hk, heq, h.resolve_left (fun hne ↦ hne heq.symm)⟩,
      fun ⟨hk, heq, hmod⟩ ↦ ⟨⟨hk, hk ▸ hij, Or.inr hmod⟩, heq⟩⟩
  rw [hfilt, multipartitePart_def, Finset.filter_image,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
  refine (Finset.card_bij (fun (w : Fin ((r - 1) * m)) hw ↦
      (⟨(u.val % m + w.val % m) % m, (Finset.mem_filter.mp hw).2.2⟩ : Fin d))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun w₁ hw₁ w₂ hw₂ heq ↦ by
      have hdiv1 := (Finset.mem_filter.mp hw₁).2.1
      have hdiv2 := (Finset.mem_filter.mp hw₂).2.1
      have hmod : (u.val % m + w₁.val % m) % m = (u.val % m + w₂.val % m) % m :=
          congrArg Fin.val heq
      have hmu : u.val % m < m := Nat.mod_lt u.val hm
      have hm1 : w₁.val % m < m := Nat.mod_lt w₁.val hm
      have hm2 : w₂.val % m < m := Nat.mod_lt w₂.val hm
      have hrem : ∀ a < m, (u.val % m + a) % m =
          if u.val % m + a < m then u.val % m + a else u.val % m + a - m := fun a ha ↦ by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hrem (w₁.val % m) hm1, hrem (w₂.val % m) hm2] at hmod
      have hmod_eq : w₁.val % m = w₂.val % m := by split_ifs at hmod <;> omega
      exact Fin.ext (by
        rw [← Nat.div_add_mod w₁.val m, ← Nat.div_add_mod w₂.val m, hdiv1, hdiv2, hmod_eq]))
    (fun k _ ↦ by
      let y : ℕ := (k.val + m - u.val % m) % m
      have hy : y < m := Nat.mod_lt _ hm
      let w : Fin ((r - 1) * m) := e.symm (cu, ⟨y, hy⟩)
      have hw : e w = (cu, ⟨y, hy⟩) := e.apply_symm_apply _
      have hdiv : w.val / m = u.val / m := congrArg (fun q ↦ q.1.val) hw
      have hrem : w.val % m = y := congrArg (fun q ↦ q.2.val) hw
      have hsum : (u.val % m + w.val % m) % m = k.val := by
        have hk : k.val < m := lt_of_lt_of_le k.isLt hd
        have hmu : u.val % m < m := Nat.mod_lt u.val hm
        rw [hrem]; dsimp [y]
        rw [Nat.add_mod_mod, show u.val % m + (k.val + m - u.val % m) = k.val + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiv, hsum ▸ k.isLt⟩,
        Fin.ext hsum⟩)).trans (by simp)

/-- For `3 ≤ r`, `0 < m`, `d ≤ m`, and `(r + 1) * d < 2 * m`, `colorBlockGraph r m d` admits
no fractional `K_r`-decomposition. -/
theorem not_hasFractionalCliqueDecomposition_colorBlockGraph {r m d : ℕ}
    (hr : 3 ≤ r) (hm : 0 < m) (hd : d ≤ m) (hsmall : (r + 1) * d < 2 * m) :
    ¬ (colorBlockGraph r m d).HasFractionalCliqueDecomposition r := by
  rintro ⟨w, hw⟩
  let G := colorBlockGraph r m d
  let n := (r - 1) * m
  let M : ℝ := ((r.choose 2 : ℕ) : ℝ)
  have hM : M = (r : ℝ) * ((r : ℝ) - 1) / 2 := by
    have h2nat : 2 * r.choose 2 = r * (r - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd]
    have h2R : 2 * M = (r : ℝ) * ((r : ℝ) - 1) := by
      have hcast : ((2 * r.choose 2 : ℕ) : ℝ) = ((r * (r - 1) : ℕ) : ℝ) := by exact_mod_cast h2nat
      push_cast [show 1 ≤ r by omega] at hcast
      simpa [M] using hcast
    linarith
  let f : Sym2 (Fin r × Fin n) → ℝ :=
    Sym2.lift ⟨fun p q ↦ if p.2.val / m = q.2.val / m then M - 1 else -1,
      fun p q ↦ by dsimp only; split_ifs with h1 h2 <;> simp_all⟩
  have hf_mk : ∀ p q : Fin r × Fin n,
      f s(p, q) = if p.2.val / m = q.2.val / m then M - 1 else -1 := fun _ _ ↦ rfl
  -- Step 1: Every r-clique K has ∑_{e ∈ G.edgeFinset, e ⊆ K} f e ≥ 0.
  have hclique_nonneg : ∀ K ∈ G.cliqueFinset r,
      0 ≤ ∑ e ∈ G.edgeFinset.filter (fun e ↦ ∀ v ∈ e, v ∈ K), f e := by
    intro K hK
    have hcl := mem_cliqueFinset_iff.mp hK
    have hcard_lt : Fintype.card (Fin (r - 1)) < Fintype.card {v : Fin r × Fin n // v ∈ K} := by
      rw [Fintype.card_fin, Fintype.card_coe, hcl.card_eq]; omega
    let col : {v : Fin r × Fin n // v ∈ K} → Fin (r - 1) :=
      fun v ↦ ⟨v.val.2.val / m, (Nat.div_lt_iff_lt_mul hm).mpr v.val.2.isLt⟩
    obtain ⟨v₁, v₂, hne, hcol⟩ := Fintype.exists_ne_map_eq_of_card_lt col hcard_lt
    have hvne : v₁.val ≠ v₂.val := fun h ↦ hne (Subtype.ext h)
    have he₀ : s(v₁.val, v₂.val) ∈ G.edgeFinset.filter (fun e ↦ ∀ v ∈ e, v ∈ K) := by
      refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr
          (hcl.isClique v₁.property v₂.property hvne), fun v hv ↦ ?_⟩
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      exacts [v₁.property, v₂.property]
    let E_K := G.edgeFinset.filter (fun e ↦ ∀ v ∈ e, v ∈ K)
    have hEK_card : E_K.card = r.choose 2 := by
      have hbij : E_K.card = (K.powersetCard 2).card := by
        refine Finset.card_bij
          (fun e _ ↦ e.toFinset)
          (fun e he ↦ by
            induction e with | _ u v =>
            have hadj : G.Adj u v := by simpa using (Finset.mem_filter.mp he).1
            have huv : u ≠ v := hadj.ne
            rw [Finset.mem_powersetCard, Sym2.toFinset_mk_eq]
            exact ⟨fun x hx ↦ (Finset.mem_filter.mp he).2 x (by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              exact Sym2.mem_iff.mpr hx), Finset.card_pair huv⟩)
          (fun e₁ _ e₂ _ heq ↦ by
            induction e₁ with | _ u₁ v₁ =>
            induction e₂ with | _ u₂ v₂ =>
            rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq] at heq
            have h1 : u₁ ∈ ({u₂, v₂} : Finset _) := heq ▸ Finset.mem_insert_self u₁ {v₁}
            have h2 : v₁ ∈ ({u₂, v₂} : Finset _) :=
              heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
            have h3 : u₂ ∈ ({u₁, v₁} : Finset _) := heq.symm ▸ Finset.mem_insert_self u₂ {v₂}
            have h4 : v₂ ∈ ({u₁, v₁} : Finset _) :=
              heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂)
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4
            rw [Sym2.eq_iff]
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · exact Or.inl ⟨h1, h4.elim (fun h ↦ h2.trans (h1.symm.trans h.symm)) Eq.symm⟩
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr ⟨h1, h2⟩
            · exact Or.inr ⟨h1, h3.elim (fun h ↦ h2.trans (h1.symm.trans h.symm)) Eq.symm⟩)
          (fun s hs ↦ by
            rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2 with ⟨u, v, huv, rfl⟩
            have hsub := (Finset.mem_powersetCard.mp hs).1
            have hu : u ∈ K := hsub (Finset.mem_insert_self _ _)
            have hv : v ∈ K := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            refine ⟨s(u, v), Finset.mem_filter.mpr
              ⟨mem_edgeFinset.mpr (hcl.isClique (Finset.mem_coe.mpr hu)
                  (Finset.mem_coe.mpr hv) huv),
                fun x hx ↦ (Sym2.mem_iff.mp hx).elim (· ▸ hu) (· ▸ hv)⟩,
              Sym2.toFinset_mk_eq⟩)
      rw [hbij, Finset.card_powersetCard, hcl.card_eq]
    have hsplit : ∑ e ∈ E_K, f e = f s(v₁.val, v₂.val) + ∑ e ∈ E_K.erase s(v₁.val, v₂.val), f e :=
      (Finset.add_sum_erase E_K f he₀).symm
    have hf0 : f s(v₁.val, v₂.val) = M - 1 := by
      rw [hf_mk]; exact ite_eq_left_iff.mpr fun h ↦ (h (congrArg Fin.val hcol)).elim
    have hflb : ∀ e, -1 ≤ f e := fun e ↦ by
      induction e with | _ u v =>
      rw [hf_mk]; split_ifs
      · have hM1 : (1 : ℝ) ≤ M := by
          have h1c : 1 ≤ r.choose 2 := by
            rw [Nat.choose_two_right]; have : 3 * 2 ≤ r * (r - 1) := Nat.mul_le_mul hr (by omega)
            omega
          dsimp [M]; exact_mod_cast h1c
        linarith
      · exact le_rfl
    have hrest : ∑ e ∈ E_K.erase s(v₁.val, v₂.val), f e ≥ - (M - 1) := by
      calc ∑ e ∈ E_K.erase s(v₁.val, v₂.val), f e
          ≥ ∑ _e ∈ E_K.erase s(v₁.val, v₂.val), (-1 : ℝ) := Finset.sum_le_sum fun e _ ↦ hflb e
        _ = - ((E_K.erase s(v₁.val, v₂.val)).card : ℝ) := by simp
        _ = - (M - 1) := by
            have h1c : 1 ≤ r.choose 2 := by
              rw [Nat.choose_two_right]
              have := Nat.mul_le_mul hr (show 2 ≤ r - 1 by omega); omega
            rw [Finset.card_erase_of_mem he₀, hEK_card, Nat.cast_sub h1c]
            simp [M]
    linarith
  -- Step 2: Double-sum gives 0 ≤ ∑_{e ∈ G.edgeFinset} f e.
  have hsum_nonneg : 0 ≤ ∑ e ∈ G.edgeFinset, f e := by
    have h1 : 0 ≤ ∑ K ∈ G.cliqueFinset r,
        w K * ∑ e ∈ G.edgeFinset.filter (fun e ↦ ∀ v ∈ e, v ∈ K), f e :=
      Finset.sum_nonneg fun K hK ↦ mul_nonneg (hw.1 K) (hclique_nonneg K hK)
    have h2 : ∑ K ∈ G.cliqueFinset r,
        w K * ∑ e ∈ G.edgeFinset.filter (fun e ↦ ∀ v ∈ e, v ∈ K), f e =
        ∑ e ∈ G.edgeFinset, f e := by
      calc ∑ K ∈ G.cliqueFinset r,
            w K * ∑ e ∈ G.edgeFinset.filter (fun e ↦ ∀ v ∈ e, v ∈ K), f e
          = ∑ K ∈ G.cliqueFinset r, ∑ e ∈ G.edgeFinset,
              if (∀ v ∈ e, v ∈ K) then w K * f e else 0 :=
            Finset.sum_congr rfl fun K _ ↦ by
              rw [Finset.mul_sum, Finset.sum_filter]
        _ = ∑ e ∈ G.edgeFinset, ∑ K ∈ G.cliqueFinset r,
              if (∀ v ∈ e, v ∈ K) then w K * f e else 0 := Finset.sum_comm
        _ = ∑ e ∈ G.edgeFinset, f e *
              ∑ K ∈ (G.cliqueFinset r).filter (fun K ↦ ∀ v ∈ e, v ∈ K), w K :=
            Finset.sum_congr rfl fun e _ ↦ by
              rw [Finset.mul_sum, Finset.sum_filter]
              exact Finset.sum_congr rfl fun K _ ↦ by split_ifs <;> ring
        _ = ∑ e ∈ G.edgeFinset, f e :=
            Finset.sum_congr rfl fun e he ↦ by rw [hw.2.2 e he, mul_one]
    linarith
  -- Step 3: 2 * ∑_{e ∈ G.edgeFinset} f e = ∑_{(p, q), G.Adj p q} f s(p, q) < 0.
  have hdouble : 2 * ∑ e ∈ G.edgeFinset, f e =
      ∑ p : Fin r × Fin n, ∑ q ∈ Finset.univ.filter (G.Adj p), f s(p, q) := by
    have hpair : ∑ p : Fin r × Fin n, ∑ q ∈ Finset.univ.filter (G.Adj p), f s(p, q) =
        ∑ pq ∈ (Finset.univ ×ˢ Finset.univ).filter (fun pq : (Fin r × Fin n) × (Fin r × Fin n) ↦
          G.Adj pq.1 pq.2), f s(pq.1, pq.2) := by
      rw [Finset.sum_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [Finset.sum_filter]
    rw [hpair]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ ×ˢ Finset.univ).filter
        (fun pq : (Fin r × Fin n) × (Fin r × Fin n) ↦ G.Adj pq.1 pq.2))
      (t := G.edgeFinset) (g := fun pq ↦ s(pq.1, pq.2))
      (fun pq hpq ↦ mem_edgeFinset.mpr (Finset.mem_filter.mp hpq).2)
      (fun pq ↦ f s(pq.1, pq.2))
    rw [← hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e with | _ u v =>
    have huv : G.Adj u v := mem_edgeFinset.mp he
    have hset : ((Finset.univ ×ˢ Finset.univ).filter
        (fun pq : (Fin r × Fin n) × (Fin r × Fin n) ↦ G.Adj pq.1 pq.2)).filter
        (fun pq ↦ s(pq.1, pq.2) = s(u, v)) = {(u, v), (v, u)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
      refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ?_⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨huv, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨huv.symm, Or.inr ⟨rfl, rfl⟩⟩
    have hneq : (u, v) ≠ (v, u) := fun h ↦ huv.ne (Prod.mk.inj h).1
    rw [hset, Finset.sum_pair hneq, Sym2.eq_swap]; ring
  have hrow_neg : ∀ p : Fin r × Fin n,
      ∑ q ∈ Finset.univ.filter (G.Adj p), f s(p, q) < 0 := by
    intro ⟨i, u⟩
    have hpart : Finset.univ.filter (G.Adj (i, u)) =
        (Finset.univ.erase i).biUnion
          (fun j ↦ G.crossNeighbors (multipartitePart r n j) (i, u)) := by
      ext ⟨k, w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_erase, mem_crossNeighbors_iff, mem_multipartitePart_iff]
      exact ⟨fun hadj ↦ ⟨k, ⟨hadj.1.symm, trivial⟩, rfl, hadj⟩,
        fun ⟨_, _, _, hadj⟩ ↦ hadj⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.erase i) : Set (Fin r))
        (fun j ↦ G.crossNeighbors (multipartitePart r n j) (i, u)) := fun j₁ _ j₂ _ hne ↦
      Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
        hne ((mem_multipartitePart_iff.mp ((G.mem_crossNeighbors_iff _ _ _).mp hv₁).1).symm.trans
          (mem_multipartitePart_iff.mp ((G.mem_crossNeighbors_iff _ _ _).mp hv₂).1))
    rw [hpart, Finset.sum_biUnion hdisj]
    have hne_i : (Finset.univ.erase i).Nonempty := by
      refine ⟨if i = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩,
        Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
      split_ifs with h
      · rw [h]; simp [Fin.ext_iff]
      · exact Ne.symm h
    refine Finset.sum_neg (fun j hj ↦ ?_) hne_i
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    let N := G.crossNeighbors (multipartitePart r n j) (i, u)
    let Nmono := N.filter (fun v ↦ v.2.val / m = u.val / m)
    let Nbi := N.filter (fun v ↦ v.2.val / m ≠ u.val / m)
    have hNcard : N.card = (r - 2) * m + d := crossDegree_colorBlockGraph (by omega) hm hd hij u
    have hmono : Nmono.card = d := card_mono_neighbors_colorBlockGraph hm hd hij u
    have hbi : Nbi.card = (r - 2) * m := by
      have hunion : Nmono ∪ Nbi = N := by
        ext v; simp only [Nmono, Nbi, Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj_nb : Disjoint Nmono Nbi := Finset.disjoint_left.mpr fun v h1 h2 ↦
        (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have htot : Nmono.card + Nbi.card = N.card := by
        rw [← Finset.card_union_of_disjoint hdisj_nb, hunion]
      omega
    have hsplit_sum : ∑ q ∈ N, f s((i, u), q) =
        (∑ q ∈ Nmono, f s((i, u), q)) + (∑ q ∈ Nbi, f s((i, u), q)) :=
      (Finset.sum_filter_add_sum_filter_not N (fun v ↦ v.2.val / m = u.val / m) _).symm
    have hs1 : ∑ q ∈ Nmono, f s((i, u), q) = (d : ℝ) * (M - 1) := by
      have hcongr : ∑ q ∈ Nmono, f s((i, u), q) = ∑ _q ∈ Nmono, (M - 1) :=
        Finset.sum_congr rfl fun q hq ↦ by
          rw [hf_mk]; exact ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_filter.mp hq).2.symm).elim
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, hmono]
    have hs2 : ∑ q ∈ Nbi, f s((i, u), q) = - (((r - 2) * m : ℕ) : ℝ) := by
      have hcongr : ∑ q ∈ Nbi, f s((i, u), q) = ∑ _q ∈ Nbi, (-1 : ℝ) :=
        Finset.sum_congr rfl fun q hq ↦ by
          rw [hf_mk]; exact ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_filter.mp hq).2 h.symm).elim
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, hbi]; ring
    rw [hsplit_sum, hs1, hs2, hM]
    have hsmallR : ((r : ℝ) + 1) * (d : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hsmall
    have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hcast : (((r - 2) * m : ℕ) : ℝ) = ((r : ℝ) - 2) * (m : ℝ) := by
      push_cast [show 2 ≤ r by omega]; ring
    rw [hcast]
    nlinarith
  have hVne : (Finset.univ : Finset (Fin r × Fin n)).Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨0, Nat.mul_pos (by omega) hm⟩), Finset.mem_univ _⟩
  have hneg : 2 * ∑ e ∈ G.edgeFinset, f e < 0 := by
    rw [hdouble]; exact Finset.sum_neg (fun p _ ↦ hrow_neg p) hVne
  linarith

/-- Sharp lower bound `1 - 1 / (r + 1) ≤ fractionalCliqueDecompThreshold r` for all `3 ≤ r`. -/
theorem one_sub_inv_succ_le_fractionalCliqueDecompThreshold {r : ℕ} (hr : 3 ≤ r) :
    1 - 1 / ((r : ℝ) + 1) ≤ fractionalCliqueDecompThreshold r := by
  refine le_csInf ⟨1, isAsymptoticFractionalCliqueDecompBound_one (by omega)⟩ fun c hc ↦ ?_
  by_contra hlt
  push Not at hlt
  rcases hc with ⟨_, N₀, hN₀⟩
  let ε : ℝ := (1 - 1 / ((r : ℝ) + 1)) - c
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (2 / (((r : ℝ) - 1) * ε))
  let m : ℕ := max (max m₀ (N₀ + 1)) (r + 1)
  have hm_pos : 0 < m := by omega
  have hm_ge_N0 : N₀ ≤ (r - 1) * m := by
    have h1 : N₀ + 1 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) le_rfl
    have h2 : 1 ≤ r - 1 := by omega
    calc N₀ ≤ m := by omega
      _ = 1 * m := (one_mul m).symm
      _ ≤ (r - 1) * m := Nat.mul_le_mul_right m h2
  let d : ℕ := (2 * m - 1) / (r + 1)
  have hd_small : (r + 1) * d < 2 * m := by
    have h1 : (r + 1) * d ≤ 2 * m - 1 := Nat.mul_div_le (2 * m - 1) (r + 1)
    omega
  have hd_le_m : d ≤ m := by
    have : (r + 1) * d < (r + 1) * m := by
      have : 2 * m ≤ (r + 1) * m := Nat.mul_le_mul_right m (by omega)
      omega
    exact le_of_lt (Nat.lt_of_mul_lt_mul_left this)
  have hd_lb : 2 * (m : ℝ) / ((r : ℝ) + 1) - 1 ≤ (d : ℝ) := by
    have hrem : 2 * m - 1 < (r + 1) * (d + 1) := by
      have hdiv := Nat.div_add_mod (2 * m - 1) (r + 1)
      have hmod := Nat.mod_lt (2 * m - 1) (show 0 < r + 1 by omega)
      have hdmul : (r + 1) * d + (2 * m - 1) % (r + 1) = 2 * m - 1 := hdiv
      have hexp : (r + 1) * (d + 1) = (r + 1) * d + (r + 1) := by ring
      omega
    have hrem' : 2 * m ≤ (r + 1) * (d + 1) := by omega
    have hremR : 2 * (m : ℝ) ≤ ((r : ℝ) + 1) * ((d : ℝ) + 1) := by exact_mod_cast hrem'
    have hrp : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    rw [sub_le_iff_le_add, div_le_iff₀ hrp]
    linarith
  have hm_eps : 2 < ((r : ℝ) - 1) * ε * (m : ℝ) := by
    have hm_gt : 2 / (((r : ℝ) - 1) * ε) < (m : ℝ) :=
      hm₀.trans_le (by exact_mod_cast le_trans (le_max_left m₀ (N₀ + 1)) (le_max_left _ _))
    have hden : 0 < ((r : ℝ) - 1) * ε := mul_pos hr1_pos hε
    have := (div_lt_iff₀ hden).mp hm_gt
    linarith
  let G := colorBlockGraph r m d
  have hdiv : G.IsCliqueDivisibleMultipartite (multipartitePart r ((r - 1) * m)) := by
    refine ⟨isMultipartiteWith_of_not_adj_fst_eq fun _ _ heq hadj ↦ hadj.1 heq,
      fun i j k hij hik ⟨i', u⟩ hv ↦ ?_⟩
    obtain rfl : i' = i := mem_multipartitePart_iff.mp hv
    rw [crossDegree_colorBlockGraph (by omega) hm_pos hd_le_m hij,
      crossDegree_colorBlockGraph (by omega) hm_pos hd_le_m hik]
  have hmin_eq : (r - 2) * m + d ≤ G.multipartiteMinDegree (multipartitePart r ((r - 1) * m)) := by
    rw [le_multipartiteMinDegree_iff_of_card_eq (by omega) G (card_multipartitePart r _)
      (by have : (r - 2) * m + m = (r - 1) * m := by
            rw [show r - 1 = (r - 2) + 1 by omega, Nat.add_mul, one_mul]
          omega)]
    intro i j hij ⟨i', u⟩ hv
    obtain rfl : i' = i := mem_multipartitePart_iff.mp hv
    rw [crossDegree_colorBlockGraph (by omega) hm_pos hd_le_m hij]
  have hmin : c * (((r - 1) * m : ℕ) : ℝ) ≤
      (G.multipartiteMinDegree (multipartitePart r ((r - 1) * m)) : ℝ) := by
    have h1 : (((r - 2) * m + d : ℕ) : ℝ) ≤
        (G.multipartiteMinDegree (multipartitePart r ((r - 1) * m)) : ℝ) := by
      exact_mod_cast hmin_eq
    refine le_trans ?_ h1
    have hcast1 : (((r - 1) * m : ℕ) : ℝ) = ((r : ℝ) - 1) * (m : ℝ) := by
      push_cast [show 1 ≤ r by omega]; ring
    have hcast2 : (((r - 2) * m + d : ℕ) : ℝ) = ((r : ℝ) - 2) * (m : ℝ) + (d : ℝ) := by
      push_cast [show 2 ≤ r by omega]; ring
    rw [hcast1, hcast2]
    have hc_eq : c = 1 - 1 / ((r : ℝ) + 1) - ε := by dsimp [ε]; ring
    rw [hc_eq]
    have hrp : ((r : ℝ) + 1) ≠ 0 := by positivity
    have hid : (1 - 1 / ((r : ℝ) + 1)) * ((r : ℝ) - 1) - ((r : ℝ) - 2) = 2 / ((r : ℝ) + 1) := by
      field_simp; ring
    have hmul : (1 - 1 / ((r : ℝ) + 1) - ε) * (((r : ℝ) - 1) * (m : ℝ)) -
        ((r : ℝ) - 2) * (m : ℝ) =
        2 * (m : ℝ) / ((r : ℝ) + 1) - ((r : ℝ) - 1) * ε * (m : ℝ) := by
      calc (1 - 1 / ((r : ℝ) + 1) - ε) * (((r : ℝ) - 1) * (m : ℝ)) - ((r : ℝ) - 2) * (m : ℝ)
          = ((1 - 1 / ((r : ℝ) + 1)) * ((r : ℝ) - 1) - ((r : ℝ) - 2)) * (m : ℝ) -
              ((r : ℝ) - 1) * ε * (m : ℝ) := by ring
        _ = 2 / ((r : ℝ) + 1) * (m : ℝ) - ((r : ℝ) - 1) * ε * (m : ℝ) := by rw [hid]
        _ = 2 * (m : ℝ) / ((r : ℝ) + 1) - ((r : ℝ) - 1) * ε * (m : ℝ) := by ring
    linarith
  exact not_hasFractionalCliqueDecomposition_colorBlockGraph hr hm_pos hd_le_m hd_small
    (hN₀ ((r - 1) * m) hm_ge_N0 G hdiv hmin)

end ThresholdLowerBound

end SimpleGraph
