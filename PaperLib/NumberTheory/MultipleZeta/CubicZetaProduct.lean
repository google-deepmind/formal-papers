module

public import PaperLib.NumberTheory.MultipleZeta.HarmonicRegularization
public import PaperLib.NumberTheory.MultipleZeta.OneTwoRecurrence
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cubic Multiple Zeta Value Generating Function and Infinite Product

This module studies the generating function of repeated-three multiple zeta values,
$$\Phi(t) = \sum_{\ell = 0}^{\infty} \zeta(\{3\}_\ell)\,t^\ell
  = \prod_{j = 1}^{\infty} \left(1 + \frac{t}{j^3}\right),$$
on $\mathbb{C}$ together with its real restriction on $\mathbb{R}$.

## Main declarations

- `MultipleZeta.cubicPartialProdComplex`: complex partial products
  $\prod_{j = 1}^{m} (1 + t / j^3)$
- `MultipleZeta.cubicZetaGen`, `MultipleZeta.cubicZetaGenReal`: complex and real power series
  $\sum_{\ell = 0}^{\infty} \zeta(\{3\}_\ell)\,t^\ell$
- `MultipleZeta.summable_norm_mzv_replicate_three_mul_pow`: absolute convergence for every
  $t \in \mathbb{C}$
- `MultipleZeta.cubicPartialProdComplex_eq_sum`: expansion of the partial product in terms of
  finite multiple harmonic sums `MultipleZeta.multipleHarmonic`
- `MultipleZeta.tendsto_cubicPartialProdComplex`, `MultipleZeta.tendsto_cubicPartialProd`:
  convergence of partial products to the generating series
- `MultipleZeta.cubicZetaGenReal_pos`: positivity on $[0, \infty)$
- `MultipleZeta.hasFPowerSeriesAt_cubicZetaGen`, `MultipleZeta.differentiable_cubicZetaGen`:
  entireness and Taylor series at the origin
- `MultipleZeta.cubicZetaGen_eq_zero_iff`, `MultipleZeta.exists_holomorphic_factor_cubicZetaGen`,
  `MultipleZeta.deriv_cubicZetaGen_neg_cube_ne_zero`: exact zero set $\{-m^3 : m \ge 1\}$ and
  simplicity of every zero
- `MultipleZeta.exp_neg_five_mul_le_norm_cubicZetaGen`: lower bound
  $\exp(-5N) \le \|\Phi(t)\|$ on circles $\|t\| = (N + 1/2)^3$ for $N \ge 1$

## References

* Ce Xu, Jianqiang Zhao, *On Some Unramified Families of Motivic Euler Sums*, arXiv:2309.06925
  (2023) (source licensed under CC BY 4.0).
-/

public section

namespace MultipleZeta

open Filter Finset
open scoped Topology

/-! ### Definitions and basic algebraic identities -/

/-- The complex partial cubic product $\prod_{j=1}^{m} (1 + t / j^3)$. -/
noncomputable def cubicPartialProdComplex (m : ℕ) (t : ℂ) : ℂ :=
  ∏ j ∈ Finset.range m, (1 + t / ((j + 1 : ℕ) : ℂ) ^ 3)

/-- Definitional expansion of `cubicPartialProdComplex`. -/
theorem cubicPartialProdComplex_def (m : ℕ) (t : ℂ) :
    cubicPartialProdComplex m t =
      ∏ j ∈ Finset.range m, (1 + t / ((j + 1 : ℕ) : ℂ) ^ 3) := by
  rfl

/-- The empty complex partial cubic product equals `1`. -/
@[simp]
theorem cubicPartialProdComplex_zero (t : ℂ) : cubicPartialProdComplex 0 t = 1 := by
  simp [cubicPartialProdComplex_def]

/-- One-step recurrence for `cubicPartialProdComplex`. -/
theorem cubicPartialProdComplex_succ (m : ℕ) (t : ℂ) :
    cubicPartialProdComplex (m + 1) t =
      cubicPartialProdComplex m t * (1 + t / ((m + 1 : ℕ) : ℂ) ^ 3) := by
  rw [cubicPartialProdComplex_def, cubicPartialProdComplex_def, Finset.prod_range_succ]

/-- Casting `cubicPartialProd` from `ℝ` to `ℂ` yields `cubicPartialProdComplex`. -/
theorem ofReal_cubicPartialProd (m : ℕ) (t : ℝ) :
    (cubicPartialProd m t : ℂ) = cubicPartialProdComplex m (t : ℂ) := by
  rw [cubicPartialProd_def, cubicPartialProdComplex_def]
  push_cast
  rfl

/-- The complex generating function $\sum_{\ell = 0}^{\infty} \zeta(\{3\}_\ell)\, t^\ell$. -/
noncomputable def cubicZetaGen (t : ℂ) : ℂ :=
  ∑' l : ℕ, (mzv (List.replicate l 3) : ℂ) * t ^ l

/-- Definitional expansion of `cubicZetaGen`. -/
theorem cubicZetaGen_def (t : ℂ) :
    cubicZetaGen t = ∑' l : ℕ, (mzv (List.replicate l 3) : ℂ) * t ^ l := by
  rfl

/-- The real generating function $\sum_{\ell = 0}^{\infty} \zeta(\{3\}_\ell)\, t^\ell$. -/
noncomputable def cubicZetaGenReal (t : ℝ) : ℝ :=
  ∑' l : ℕ, mzv (List.replicate l 3) * t ^ l

/-- Definitional expansion of `cubicZetaGenReal`. -/
theorem cubicZetaGenReal_def (t : ℝ) :
    cubicZetaGenReal t = ∑' l : ℕ, mzv (List.replicate l 3) * t ^ l := by
  rfl

/-- Casting `cubicZetaGenReal` to `ℂ` agrees with `cubicZetaGen`. -/
theorem ofReal_cubicZetaGenReal (t : ℝ) :
    (cubicZetaGenReal t : ℂ) = cubicZetaGen (t : ℂ) := by
  rw [cubicZetaGenReal_def, cubicZetaGen_def, Complex.ofReal_tsum]
  congr 1
  ext l
  push_cast
  rfl

/-- The complex generating function evaluates to `1` at `0`. -/
@[simp]
theorem cubicZetaGen_zero : cubicZetaGen 0 = 1 := by
  rw [cubicZetaGen_def, tsum_eq_single 0]
  · simp [mzv_nil]
  · intro l hl
    simp [zero_pow hl]

/-- The real generating function evaluates to `1` at `0`. -/
@[simp]
theorem cubicZetaGenReal_zero : cubicZetaGenReal 0 = 1 := by
  rw [cubicZetaGenReal_def, tsum_eq_single 0]
  · simp [mzv_nil]
  · intro l hl
    simp [zero_pow hl]

/-! ### Factorial bounds and absolute convergence -/

private theorem strictMono_fin_id_le {l : ℕ} {f : Fin l → Fin l} (hf : StrictMono f) :
    ∀ k : Fin l, k ≤ f k := by
  have haux : ∀ n : ℕ, ∀ hn : n < l, n ≤ (f ⟨n, hn⟩).val := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      have hlt : f ⟨n, Nat.lt_of_succ_lt hn⟩ < f ⟨n + 1, hn⟩ :=
        hf (show (⟨n, Nat.lt_of_succ_lt hn⟩ : Fin l) < ⟨n + 1, hn⟩ from Nat.lt_succ_self n)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hn)) hlt)
  intro k
  exact haux k.val k.isLt

private theorem strictMono_perm_eq_one {l : ℕ} {τ : Equiv.Perm (Fin l)}
    (hτ : StrictMono τ) (hτ' : StrictMono τ.symm) : τ = 1 := by
  refine Equiv.ext fun i ↦ le_antisymm ?_ (strictMono_fin_id_le hτ i)
  simpa using strictMono_fin_id_le hτ' (τ i)

private theorem sum_strictAnti_prod_le_pow_div_factorial (m l : ℕ) (a : ℕ → ℝ)
    (ha : ∀ j, 0 ≤ a j) :
    ∑ u : {u : Fin l → Fin m // StrictAnti u}, ∏ i : Fin l, a (u.val i : ℕ) ≤
      (∑ j ∈ Finset.range m, a j) ^ l / (l.factorial : ℝ) := by
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (l.factorial : ℝ))]
  let Φ : Equiv.Perm (Fin l) × {u : Fin l → Fin m // StrictAnti u} → (Fin l → Fin m) :=
    fun p i ↦ p.2.val (p.1 i)
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨σ₁, u₁⟩ ⟨σ₂, u₂⟩ hEq
    let τ : Equiv.Perm (Fin l) := σ₁.symm.trans σ₂
    have hrel : ∀ i, u₁.val i = u₂.val (τ i) := fun i ↦ by
      simpa [τ, Φ] using congrFun hEq (σ₁.symm i)
    have hrel' : ∀ i, u₂.val i = u₁.val (τ.symm i) := fun i ↦ by
      simpa using (hrel (τ.symm i)).symm
    have hτ : StrictMono τ := fun i j hij ↦ by
      by_contra hnot
      have h2 : u₂.val (τ i) ≤ u₂.val (τ j) := u₂.property.antitone (not_lt.mp hnot)
      rw [← hrel i, ← hrel j] at h2
      exact not_lt_of_ge h2 (u₁.property hij)
    have hτ' : StrictMono τ.symm := fun i j hij ↦ by
      by_contra hnot
      have h2 : u₁.val (τ.symm i) ≤ u₁.val (τ.symm j) := u₁.property.antitone (not_lt.mp hnot)
      rw [← hrel' i, ← hrel' j] at h2
      exact not_lt_of_ge h2 (u₂.property hij)
    have hτ1 : τ = 1 := strictMono_perm_eq_one hτ hτ'
    have hσ : σ₁ = σ₂ := Equiv.ext fun i ↦ by
      have hi : τ (σ₁ i) = σ₁ i := by simp [hτ1]
      simpa [τ] using hi.symm
    have hu : u₁ = u₂ := Subtype.ext (funext fun i ↦ by simpa [hτ1] using hrel i)
    exact Prod.ext hσ hu
  have hmul :
      (∑ u : {u : Fin l → Fin m // StrictAnti u}, ∏ i : Fin l, a (u.val i : ℕ)) *
          (l.factorial : ℝ) =
        ∑ p : Equiv.Perm (Fin l) × {u : Fin l → Fin m // StrictAnti u},
          ∏ i : Fin l, a (Φ p i : ℕ) := by
    rw [Fintype.sum_prod_type]
    have hinner :
        ∀ σ : Equiv.Perm (Fin l),
          (∑ u : {u : Fin l → Fin m // StrictAnti u}, ∏ i : Fin l, a (Φ (σ, u) i : ℕ)) =
            ∑ u : {u : Fin l → Fin m // StrictAnti u}, ∏ i : Fin l, a (u.val i : ℕ) :=
      fun σ ↦ Finset.sum_congr rfl fun u _ ↦ Equiv.prod_comp σ fun j ↦ a (u.val j : ℕ)
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, mul_comm]
  rw [hmul]
  have hmap :
      (∑ p : Equiv.Perm (Fin l) × {u : Fin l → Fin m // StrictAnti u},
          ∏ i : Fin l, a (Φ p i : ℕ)) =
        ∑ f ∈ Finset.univ.map ⟨Φ, hΦ_inj⟩, ∏ i : Fin l, a (f i : ℕ) :=
    (Finset.sum_map Finset.univ ⟨Φ, hΦ_inj⟩ fun f ↦ ∏ i : Fin l, a (f i : ℕ)).symm
  rw [hmap]
  have hsub :
      (∑ f ∈ Finset.univ.map ⟨Φ, hΦ_inj⟩, ∏ i : Fin l, a (f i : ℕ)) ≤
        ∑ f : Fin l → Fin m, ∏ i : Fin l, a (f i : ℕ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun f _ _ ↦
      Finset.prod_nonneg fun i _ ↦ ha _
  refine hsub.trans_eq ?_
  rw [← Fintype.prod_sum (fun (_ : Fin l) (j : Fin m) ↦ a (j : ℕ)),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_eq_sum_range]

private theorem sum_inv_cube_le_two (m : ℕ) :
    ∑ j ∈ Finset.range m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 3 ≤ 2 := by
  cases m with
  | zero => simp
  | succ n =>
    have haux :
        ∀ k : ℕ,
          ∑ j ∈ Finset.range (k + 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 3 ≤
            2 - 1 / ((k + 1 : ℕ) : ℝ) := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hstep :
            (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 3 ≤
              1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) := by
          have hk1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
          have hk2 : (0 : ℝ) < (k + 2 : ℝ) := by positivity
          push_cast
          have h1 :
              ((1 : ℝ) / (k + 2 : ℝ) ^ 3) * ((k + 1 : ℝ) * (k + 2 : ℝ) ^ 3) = k + 1 := by
            field_simp
          have h2 :
              (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) * ((k + 1 : ℝ) * (k + 2 : ℝ) ^ 3) =
                (k + 2 : ℝ) ^ 2 := by
            field_simp
            ring
          refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < (k + 1 : ℝ) * (k + 2 : ℝ) ^ 3)
          rw [h1, h2]
          nlinarith
        have hcast : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast]
        linarith
    have hpos : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
    linarith [haux n]

private theorem multipleHarmonic_replicate_three_eq (m l : ℕ) :
    multipleHarmonic m (List.replicate l (SignedIndex.pos 3)) =
      ∑ u : {u : Fin l → Fin m // StrictAnti u},
        ∏ i : Fin l, (1 : ℝ) / (((u.val i : ℕ) + 1 : ℝ) ^ 3) := by
  rw [multipleHarmonic_def]
  let e : {k : Fin (List.replicate l (SignedIndex.pos 3)).length → Fin m // StrictAnti k} ≃
      {u : Fin l → Fin m // StrictAnti u} :=
    { toFun := fun k ↦ ⟨fun i ↦ k.val (i.cast
        (List.length_replicate).symm), fun _ _ h ↦ k.property h⟩
      invFun := fun u ↦ ⟨fun i ↦ u.val (i.cast List.length_replicate), fun _ _ h ↦ u.property h⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)
      right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
  rw [Fintype.sum_equiv e]
  intro k
  refine Fintype.prod_equiv (finCongr List.length_replicate) _ _ fun i ↦ ?_
  simp [e, SignedIndex.pos_sgn, SignedIndex.pos_abs]

private theorem multipleHarmonic_replicate_three_nonneg (m l : ℕ) :
    0 ≤ multipleHarmonic m (List.replicate l (SignedIndex.pos 3)) := by
  rw [multipleHarmonic_replicate_three_eq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity

private theorem multipleHarmonic_replicate_three_le (m l : ℕ) :
    multipleHarmonic m (List.replicate l (SignedIndex.pos 3)) ≤
      (2 : ℝ) ^ l / (l.factorial : ℝ) := by
  rw [multipleHarmonic_replicate_three_eq]
  have h1 := sum_strictAnti_prod_le_pow_div_factorial m l
    (fun j ↦ (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 3) (fun _ ↦ by positivity)
  have h2 : (∑ j ∈ Finset.range m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 3) ^ l ≤ (2 : ℝ) ^ l :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) (sum_inv_cube_le_two m) l
  have hconv :
      (∑ u : {u : Fin l → Fin m // StrictAnti u},
          ∏ i : Fin l, (1 : ℝ) / (((u.val i : ℕ) + 1 : ℝ) ^ 3)) =
        ∑ u : {u : Fin l → Fin m // StrictAnti u},
          ∏ i : Fin l, (1 : ℝ) / ((((u.val i : ℕ) + 1 : ℕ) : ℝ) ^ 3) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by push_cast; rfl
  rw [hconv]
  exact h1.trans (div_le_div_of_nonneg_right h2 (by positivity))

private theorem ofPosList_replicate_three (l : ℕ) (hs : ∀ c ∈ List.replicate l 3, 1 ≤ c) :
    SignedIndex.ofPosList (List.replicate l 3) hs = List.replicate l (SignedIndex.pos 3) := by
  induction l with
  | zero => simp [SignedIndex.ofPosList_nil]
  | succ l ih =>
    simp only [List.replicate_succ, SignedIndex.ofPosList_cons, SignedIndex.ofPos_def]
    congr 1
    exact ih _

private theorem tendsto_multipleHarmonic_replicate_three (l : ℕ) :
    Tendsto (fun m ↦ multipleHarmonic m (List.replicate l (SignedIndex.pos 3))) atTop
      (𝓝 (mzv (List.replicate l 3))) := by
  have hpos : ∀ c ∈ List.replicate l 3, 1 ≤ c := fun c hc ↦ by
    rw [List.mem_replicate] at hc; omega
  have hhead : ∀ hne : List.replicate l 3 ≠ [], 2 ≤ (List.replicate l 3).head hne := by
    cases l with
    | zero => intro hne; exact (hne rfl).elim
    | succ _ => intro _; simp
  have hheadS :
      ∀ hne : List.replicate l (SignedIndex.pos 3) ≠ [],
        2 ≤ ((List.replicate l (SignedIndex.pos 3)).head hne).abs := by
    cases l with
    | zero => intro hne; exact (hne rfl).elim
    | succ _ => intro _; simp [SignedIndex.pos_abs]
  have heq : mzv (List.replicate l 3) =
      ∑' k, eulerSumTerm (List.replicate l (SignedIndex.pos 3)) k := by
    rw [mzv_def, List.reverse_replicate, ← eulerSum_pos_eq_multipleZeta hpos hhead,
      ofPosList_replicate_three l hpos, eulerSum_eq_tsum hheadS]
  rw [heq]
  exact tendsto_multipleHarmonic hheadS

private theorem mzv_replicate_three_nonneg (l : ℕ) : 0 ≤ mzv (List.replicate l 3) :=
  ge_of_tendsto' (tendsto_multipleHarmonic_replicate_three l)
    (fun m ↦ multipleHarmonic_replicate_three_nonneg m l)

private theorem mzv_replicate_three_le (l : ℕ) :
    mzv (List.replicate l 3) ≤ (2 : ℝ) ^ l / (l.factorial : ℝ) :=
  le_of_tendsto' (tendsto_multipleHarmonic_replicate_three l)
    (fun m ↦ multipleHarmonic_replicate_three_le m l)

/-- The generating series $\sum_{\ell = 0}^{\infty} \zeta(\{3\}_\ell)\, t^\ell$ converges
absolutely for every $t \in \mathbb{C}$. -/
theorem summable_norm_mzv_replicate_three_mul_pow (t : ℂ) :
    Summable fun l : ℕ ↦ ‖(mzv (List.replicate l 3) : ℂ) * t ^ l‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ ?_)
    (Real.summable_pow_div_factorial (2 * ‖t‖))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mzv_replicate_three_nonneg l),
    norm_pow, mul_pow, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (mzv_replicate_three_le l) (pow_nonneg (norm_nonneg _) l)

/-! ### Partial product expansion and convergence -/

/-- Expansion of the complex partial cubic product into finite multiple harmonic sums. -/
theorem cubicPartialProdComplex_eq_sum (m : ℕ) (t : ℂ) :
    cubicPartialProdComplex m t =
      ∑ l ∈ Finset.range (m + 1),
        (multipleHarmonic m (List.replicate l (SignedIndex.pos 3)) : ℂ) * t ^ l := by
  induction m with
  | zero => simp [multipleHarmonic_nil]
  | succ m ih =>
    rw [cubicPartialProdComplex_succ, ih, mul_add, mul_one, Finset.sum_mul]
    have hsplit :
        ∑ l ∈ Finset.range (m + 2),
            (multipleHarmonic (m + 1) (List.replicate l (SignedIndex.pos 3)) : ℂ) * t ^ l =
          1 + ∑ l ∈ Finset.range (m + 1),
            (multipleHarmonic (m + 1) (List.replicate (l + 1) (SignedIndex.pos 3)) : ℂ) *
              t ^ (l + 1) := by
      rw [Finset.sum_range_succ', List.replicate_zero, multipleHarmonic_nil]
      simp [add_comm]
    rw [hsplit]
    have hstep :
        ∀ l : ℕ,
          (multipleHarmonic (m + 1) (List.replicate (l + 1) (SignedIndex.pos 3)) : ℂ) =
            (multipleHarmonic m (List.replicate (l + 1) (SignedIndex.pos 3)) : ℂ) +
              (multipleHarmonic m (List.replicate l (SignedIndex.pos 3)) : ℂ) /
                ((m + 1 : ℕ) : ℂ) ^ 3 := by
      intro l
      rw [List.replicate_succ, multipleHarmonic_cons_succ]
      simp only [SignedIndex.pos_sgn, SignedIndex.pos_abs, PNat.val_ofNat, one_pow]
      push_cast
      ring
    simp_rw [hstep, add_mul, Finset.sum_add_distrib]
    have htail :
        (∑ l ∈ Finset.range (m + 1),
            (multipleHarmonic m (List.replicate (l + 1) (SignedIndex.pos 3)) : ℂ) * t ^ (l + 1)) =
          ∑ l ∈ Finset.range m,
            (multipleHarmonic m (List.replicate (l + 1) (SignedIndex.pos 3)) : ℂ) *
              t ^ (l + 1) := by
      rw [Finset.sum_range_succ]
      have hzero : multipleHarmonic m (List.replicate (m + 1) (SignedIndex.pos 3)) = 0 :=
        multipleHarmonic_of_lt_length (by simp)
      simp [hzero]
    rw [htail]
    have hfirst :
        ∑ l ∈ Finset.range (m + 1),
            (multipleHarmonic m (List.replicate l (SignedIndex.pos 3)) : ℂ) * t ^ l =
          1 + ∑ l ∈ Finset.range m,
            (multipleHarmonic m (List.replicate (l + 1) (SignedIndex.pos 3)) : ℂ) *
              t ^ (l + 1) := by
      rw [Finset.sum_range_succ', List.replicate_zero, multipleHarmonic_nil]
      simp [add_comm]
    rw [hfirst]
    have hsecond :
        (∑ l ∈ Finset.range (m + 1),
            (multipleHarmonic m (List.replicate l (SignedIndex.pos 3)) : ℂ) * t ^ l *
              (t / ((m + 1 : ℕ) : ℂ) ^ 3)) =
          ∑ l ∈ Finset.range (m + 1),
            (multipleHarmonic m (List.replicate l (SignedIndex.pos 3)) : ℂ) /
              ((m + 1 : ℕ) : ℂ) ^ 3 * t ^ (l + 1) :=
      Finset.sum_congr rfl fun l _ ↦ by rw [pow_succ]; ring
    rw [hsecond, add_assoc]

/-- The partial cubic products converge to `cubicZetaGen t` for every $t \in \mathbb{C}$. -/
theorem tendsto_cubicPartialProdComplex (t : ℂ) :
    Tendsto (fun m ↦ cubicPartialProdComplex m t) atTop (𝓝 (cubicZetaGen t)) := by
  let f : ℕ → ℕ → ℂ := fun m l ↦
    if l ≤ m then (multipleHarmonic m (List.replicate l (SignedIndex.pos 3)) : ℂ) * t ^ l
    else 0
  have hf_tsum : ∀ m, cubicPartialProdComplex m t = ∑' l : ℕ, f m l := by
    intro m
    rw [cubicPartialProdComplex_eq_sum]
    symm
    rw [tsum_eq_sum (s := Finset.range (m + 1))]
    · exact Finset.sum_congr rfl fun l hl ↦ by
        simp [f, Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)]
    · intro l hl
      rw [Finset.mem_range, Nat.lt_succ_iff] at hl
      simp [f, hl]
  simp_rw [hf_tsum, cubicZetaGen_def]
  refine tendsto_tsum_of_dominated_convergence (Real.summable_pow_div_factorial (2 * ‖t‖))
    (fun l ↦ ?_) (Filter.Eventually.of_forall fun m l ↦ ?_)
  · have hlim :
        Tendsto (fun m ↦ (multipleHarmonic m (List.replicate l (SignedIndex.pos 3)) : ℂ) * t ^ l)
          atTop (𝓝 ((mzv (List.replicate l 3) : ℂ) * t ^ l)) :=
      ((Complex.continuous_ofReal.tendsto _).comp
        (tendsto_multipleHarmonic_replicate_three l)).mul_const (t ^ l)
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop l] with m hm
    simp [f, hm]
  · dsimp only [f]
    split_ifs with hlm
    · rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (multipleHarmonic_replicate_three_nonneg m l), norm_pow,
        mul_pow, ← div_mul_eq_mul_div]
      exact mul_le_mul_of_nonneg_right (multipleHarmonic_replicate_three_le m l)
        (pow_nonneg (norm_nonneg _) l)
    · rw [norm_zero]
      positivity

/-- The real partial cubic products converge to `cubicZetaGenReal t` for every
$t \in \mathbb{R}$. -/
theorem tendsto_cubicPartialProd (t : ℝ) :
    Tendsto (fun m ↦ cubicPartialProd m t) atTop (𝓝 (cubicZetaGenReal t)) := by
  have hc := (Complex.continuous_re.tendsto (cubicZetaGen (t : ℂ))).comp
    (tendsto_cubicPartialProdComplex (t : ℂ))
  have h1 : (fun m ↦ (cubicPartialProdComplex m (t : ℂ)).re) = fun m ↦ cubicPartialProd m t :=
    funext fun m ↦ by rw [← ofReal_cubicPartialProd, Complex.ofReal_re]
  have h2 : (cubicZetaGen (t : ℂ)).re = cubicZetaGenReal t := by
    rw [← ofReal_cubicZetaGenReal, Complex.ofReal_re]
  simpa [Function.comp_def, h1, h2] using hc

/-- For $t \ge 0$, the real cubic generating function is strictly positive. -/
theorem cubicZetaGenReal_pos {t : ℝ} (ht : 0 ≤ t) : 0 < cubicZetaGenReal t := by
  have hge : ∀ m, (1 : ℝ) ≤ cubicPartialProd m t := by
    intro m
    rw [cubicPartialProd_def]
    refine Finset.one_le_prod₀ fun j _ ↦ ?_
    have : (0 : ℝ) ≤ t / ((j + 1 : ℕ) : ℝ) ^ 3 := by positivity
    linarith
  have h1 : (1 : ℝ) ≤ cubicZetaGenReal t := ge_of_tendsto' (tendsto_cubicPartialProd t) hge
  linarith

/-! ### Entireness and Taylor power series -/

/-- The complex generating function `cubicZetaGen` has its defining Taylor power series at `0`. -/
theorem hasFPowerSeriesAt_cubicZetaGen :
    HasFPowerSeriesAt cubicZetaGen
      (FormalMultilinearSeries.ofScalars ℂ fun l ↦ (mzv (List.replicate l 3) : ℂ)) 0 := by
  rw [hasFPowerSeriesAt_iff]
  refine Filter.Eventually.of_forall fun z ↦ ?_
  have hs : Summable fun l : ℕ ↦ (mzv (List.replicate l 3) : ℂ) * z ^ l :=
    (summable_norm_mzv_replicate_three_mul_pow z).of_norm
  simpa [zero_add, smul_eq_mul, mul_comm, cubicZetaGen_def] using hs.hasSum

/-- The complex generating function `cubicZetaGen` is entire. -/
theorem differentiable_cubicZetaGen : Differentiable ℂ cubicZetaGen := by
  intro z
  let R : ℝ := ‖z‖ + 1
  have hz : z ∈ Metric.ball (0 : ℂ) R := by simp [R, Metric.mem_ball]
  have hdiff : DifferentiableOn ℂ cubicZetaGen (Metric.ball (0 : ℂ) R) := by
    rw [show cubicZetaGen = fun w ↦ ∑' l : ℕ, (mzv (List.replicate l 3) : ℂ) * w ^ l from
      funext cubicZetaGen_def]
    refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun l ↦ (2 * R) ^ l / (l.factorial : ℝ))
      (Real.summable_pow_div_factorial (2 * R))
      (fun l ↦ ((differentiable_pow l).const_mul _).differentiableOn)
      Metric.isOpen_ball
      (fun l w hw ↦ ?_)
    have hwR : ‖w‖ ≤ R := le_of_lt (by simpa [Metric.mem_ball] using hw)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mzv_replicate_three_nonneg l),
      norm_pow, mul_pow, ← div_mul_eq_mul_div]
    calc
      mzv (List.replicate l 3) * ‖w‖ ^ l
          ≤ ((2 : ℝ) ^ l / (l.factorial : ℝ)) * ‖w‖ ^ l :=
        mul_le_mul_of_nonneg_right (mzv_replicate_three_le l) (pow_nonneg (norm_nonneg _) l)
      _ ≤ ((2 : ℝ) ^ l / (l.factorial : ℝ)) * R ^ l :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hwR l) (by positivity)
  exact hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hz)

/-! ### Local infinite-product factorization and simple zeros -/

private theorem local_factorization {R : ℝ} (hR : 0 < R) :
    ∃ N : ℕ, 2 * R ≤ ((N + 1 : ℕ) : ℝ) ^ 3 ∧
      ∃ tailProd : ℂ → ℂ,
        DifferentiableOn ℂ tailProd (Metric.ball (0 : ℂ) R) ∧
        (∀ t ∈ Metric.ball (0 : ℂ) R, tailProd t ≠ 0) ∧
        (∀ t ∈ Metric.ball (0 : ℂ) R,
          cubicZetaGen t = cubicPartialProdComplex N t * tailProd t) := by
  let N : ℕ := Nat.ceil (2 * R)
  have hN : 2 * R ≤ ((N + 1 : ℕ) : ℝ) ^ 3 := by
    have h1 : 2 * R ≤ (N : ℝ) := Nat.le_ceil (2 * R)
    have h2 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
    have hsq : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have h3 : ((N + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ 3 := by nlinarith
    have h4 : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
    linarith
  let term : ℕ → ℂ → ℂ := fun j t ↦ Complex.log (1 + t / ((j + N + 1 : ℕ) : ℂ) ^ 3)
  let bound : ℕ → ℝ := fun j ↦ (3 / 2 : ℝ) * R / ((j + N + 1 : ℕ) : ℝ) ^ 3
  have hdiv_le :
      ∀ (j : ℕ) {t : ℂ}, t ∈ Metric.ball (0 : ℂ) R →
        ‖t / ((j + N + 1 : ℕ) : ℂ) ^ 3‖ ≤ 1 / 2 := by
    intro j t ht
    have htR : ‖t‖ < R := by simpa [Metric.mem_ball] using ht
    rw [norm_div, norm_pow, Complex.norm_natCast]
    have hpow : ((N + 1 : ℕ) : ℝ) ^ 3 ≤ ((j + N + 1 : ℕ) : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show N + 1 ≤ j + N + 1 by omega)) 3
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((j + N + 1 : ℕ) : ℝ) ^ 3)]
    linarith
  have hslit :
      ∀ (j : ℕ) {t : ℂ}, t ∈ Metric.ball (0 : ℂ) R →
        1 + t / ((j + N + 1 : ℕ) : ℂ) ^ 3 ∈ Complex.slitPlane := by
    intro j t ht
    left
    have hb := hdiv_le j ht
    have hre1 := neg_abs_le (t / ((j + N + 1 : ℕ) : ℂ) ^ 3).re
    have hre2 := Complex.abs_re_le_norm (t / ((j + N + 1 : ℕ) : ℂ) ^ 3)
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hbound_sum : Summable bound := by
    have hbase : Summable fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 3 :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have hshift : Summable fun j : ℕ ↦ (1 : ℝ) / ((j + (N + 1) : ℕ) : ℝ) ^ 3 :=
      hbase.comp_injective (add_left_injective (N + 1))
    refine (hshift.mul_left ((3 / 2 : ℝ) * R)).congr fun j ↦ ?_
    simp only [bound, mul_one_div, add_assoc]
  have hterm_le :
      ∀ (j : ℕ) (t : ℂ), t ∈ Metric.ball (0 : ℂ) R → ‖term j t‖ ≤ bound j := by
    intro j t ht
    have h1 := Complex.norm_log_one_add_half_le_self (hdiv_le j ht)
    have htR : ‖t‖ ≤ R := le_of_lt (by simpa [Metric.mem_ball] using ht)
    have h2 :
        ‖t / ((j + N + 1 : ℕ) : ℂ) ^ 3‖ ≤ R / ((j + N + 1 : ℕ) : ℝ) ^ 3 := by
      rw [norm_div, norm_pow, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right htR (by positivity)
    calc
      ‖term j t‖ ≤ (3 / 2 : ℝ) * ‖t / ((j + N + 1 : ℕ) : ℂ) ^ 3‖ := h1
      _ ≤ (3 / 2 : ℝ) * (R / ((j + N + 1 : ℕ) : ℝ) ^ 3) := by linarith
      _ = bound j := by simp [bound, mul_div_assoc]
  have hterm_diff : ∀ j : ℕ, DifferentiableOn ℂ (term j) (Metric.ball (0 : ℂ) R) := by
    intro j t ht
    have hlin : DifferentiableAt ℂ (fun w : ℂ ↦ 1 + w / ((j + N + 1 : ℕ) : ℂ) ^ 3) t :=
      (differentiableAt_id.div_const _).const_add 1
    exact (((Complex.hasDerivAt_log (hslit j ht)).differentiableAt).comp t
      hlin).differentiableWithinAt
  let tailLog : ℂ → ℂ := fun t ↦ ∑' j : ℕ, term j t
  have hlog_diff : DifferentiableOn ℂ tailLog (Metric.ball (0 : ℂ) R) :=
    Complex.differentiableOn_tsum_of_summable_norm hbound_sum hterm_diff
      Metric.isOpen_ball hterm_le
  let tailProd : ℂ → ℂ := fun t ↦ Complex.exp (tailLog t)
  refine ⟨N, hN, tailProd, ?_, fun _ _ ↦ Complex.exp_ne_zero _, fun t ht ↦ ?_⟩
  · exact fun t ht ↦ (Complex.differentiableAt_exp.comp t
      (hlog_diff.differentiableAt (Metric.isOpen_ball.mem_nhds ht))).differentiableWithinAt
  · have hsum_t : Summable fun j : ℕ ↦ term j t :=
      Summable.of_norm_bounded hbound_sum (fun j ↦ hterm_le j t ht)
    have hexp_lim :
        Tendsto (fun k ↦ cubicPartialProdComplex N t *
            Complex.exp (∑ j ∈ Finset.range k, term j t))
          atTop (𝓝 (cubicPartialProdComplex N t * tailProd t)) :=
      ((Complex.continuous_exp.tendsto _).comp hsum_t.hasSum.tendsto_sum_nat).const_mul _
    have hpart_eq :
        ∀ k : ℕ,
          cubicPartialProdComplex (N + k) t =
            cubicPartialProdComplex N t * Complex.exp (∑ j ∈ Finset.range k, term j t) := by
      intro k
      rw [cubicPartialProdComplex_def, cubicPartialProdComplex_def, Finset.prod_range_add,
        Complex.exp_sum]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [show N + j + 1 = j + N + 1 by omega]
      exact (Complex.exp_log (Complex.slitPlane_ne_zero (hslit j ht))).symm
    have hlim1 :
        Tendsto (fun k ↦ cubicPartialProdComplex (N + k) t) atTop (𝓝 (cubicZetaGen t)) :=
      (tendsto_cubicPartialProdComplex t).comp
        ((tendsto_add_atTop_nat N).congr fun k ↦ Nat.add_comm k N)
    exact tendsto_nhds_unique hlim1 (by simpa [hpart_eq] using hexp_lim)

/-- The zeros of `cubicZetaGen` are precisely the negative cubes $-m^3$ for $m \ge 1$. -/
theorem cubicZetaGen_eq_zero_iff (t : ℂ) :
    cubicZetaGen t = 0 ↔ ∃ m : ℕ, 1 ≤ m ∧ t = -((m : ℂ) ^ 3) := by
  let R : ℝ := ‖t‖ + 1
  have ht : t ∈ Metric.ball (0 : ℂ) R := by simp [R, Metric.mem_ball]
  obtain ⟨N, hN, tailProd, _, htail_ne, hfac⟩ := local_factorization (by positivity : 0 < R)
  rw [hfac t ht, mul_eq_zero, or_iff_left (htail_ne t ht),
    cubicPartialProdComplex_def, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨j, _, hj⟩
    refine ⟨j + 1, Nat.succ_pos j, ?_⟩
    have hden : ((j + 1 : ℕ) : ℂ) ^ 3 ≠ 0 :=
      pow_ne_zero 3 (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))
    have hmul := congrArg (· * ((j + 1 : ℕ) : ℂ) ^ 3) hj
    simp only [add_mul, one_mul, div_mul_cancel₀ _ hden, zero_mul] at hmul
    exact eq_neg_of_add_eq_zero_right hmul
  · rintro ⟨m, hm, rfl⟩
    have hm_lt : m < N + 1 := by
      by_contra hnot
      have h1 : ((N + 1 : ℕ) : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast not_lt.mp hnot) 3
      have hR' : R = (m : ℝ) ^ 3 + 1 := by simp [R]
      have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
      linarith
    refine ⟨m - 1, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Nat.sub_add_cancel hm]
    have hden : ((m : ℂ) ^ 3) ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.mpr (by omega))
    rw [neg_div, div_self hden, add_neg_cancel]

/-- Near every zero $-m^3$ ($m \ge 1$), `cubicZetaGen` factors as $(t - (-m^3)) \Psi(t)$
with $\Psi$ holomorphic on the unit ball around $-m^3$ and $\Psi(-m^3) \ne 0$. -/
theorem exists_holomorphic_factor_cubicZetaGen {m : ℕ} (hm : 1 ≤ m) :
    ∃ Ψ : ℂ → ℂ,
      DifferentiableOn ℂ Ψ (Metric.ball (-((m : ℂ) ^ 3)) 1) ∧
      Ψ (-((m : ℂ) ^ 3)) ≠ 0 ∧
      ∀ t ∈ Metric.ball (-((m : ℂ) ^ 3)) 1,
        cubicZetaGen t = (t - -((m : ℂ) ^ 3)) * Ψ t := by
  let z₀ : ℂ := -((m : ℂ) ^ 3)
  let R : ℝ := (m : ℝ) ^ 3 + 2
  obtain ⟨N, hN, tailProd, htail_diff, htail_ne, hfac⟩ :=
    local_factorization (by positivity : 0 < R)
  have hball_sub : Metric.ball z₀ 1 ⊆ Metric.ball (0 : ℂ) R := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm] at ht
    have hz₀ : ‖z₀‖ = (m : ℝ) ^ 3 := by simp [z₀]
    have htri : ‖t‖ ≤ ‖t - z₀‖ + ‖z₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (t - z₀) z₀
    linarith
  have hm_mem : m - 1 ∈ Finset.range N := by
    refine Finset.mem_range.mpr ?_
    by_contra hnot
    have h1 : ((N + 1 : ℕ) : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show N + 1 ≤ m by omega)) 3
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
    linarith
  have hden_ne : ((m : ℂ) ^ 3) ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.mpr (by omega))
  let Ψ : ℂ → ℂ := fun t ↦
    (1 / ((m : ℂ) ^ 3)) *
      (∏ j ∈ (Finset.range N).erase (m - 1), (1 + t / ((j + 1 : ℕ) : ℂ) ^ 3)) *
      tailProd t
  refine ⟨Ψ, ?_, ?_, ?_⟩
  · have hprod_diff :
        DifferentiableOn ℂ
          (fun t : ℂ ↦ ∏ j ∈ (Finset.range N).erase (m - 1),
            (1 + t / ((j + 1 : ℕ) : ℂ) ^ 3))
          (Metric.ball z₀ 1) := by
      refine Finset.induction_on ((Finset.range N).erase (m - 1)) ?_ ?_
      · simp
      · intro a s ha ih
        simp_rw [Finset.prod_insert ha]
        exact ((differentiableOn_id.div_const _).const_add 1).mul ih
    exact ((differentiableOn_const _).mul hprod_diff).mul (htail_diff.mono hball_sub)
  · dsimp only [Ψ]
    refine mul_ne_zero (mul_ne_zero (one_div_ne_zero hden_ne) ?_)
      (htail_ne z₀ (hball_sub (Metric.mem_ball_self zero_lt_one)))
    rw [Finset.prod_ne_zero_iff]
    intro j hj hzero
    have hj_nat : j + 1 ≠ m := by
      have : j ≠ m - 1 := (Finset.mem_erase.mp hj).1
      omega
    have hjden : ((j + 1 : ℕ) : ℂ) ^ 3 ≠ 0 :=
      pow_ne_zero 3 (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))
    have hmul := congrArg (· * ((j + 1 : ℕ) : ℂ) ^ 3) hzero
    simp only [add_mul, one_mul, div_mul_cancel₀ _ hjden, zero_mul] at hmul
    have hcubeC : ((j + 1 : ℕ) : ℂ) ^ 3 = (m : ℂ) ^ 3 := by
      have := eq_neg_of_add_eq_zero_left hmul
      simpa using this
    have hcubeR : ((j + 1 : ℕ) : ℝ) ^ 3 = (m : ℝ) ^ 3 := by exact_mod_cast hcubeC
    rcases lt_or_gt_of_ne hj_nat with h | h
    · have hlt : ((j + 1 : ℕ) : ℝ) ^ 3 < (m : ℝ) ^ 3 :=
        pow_lt_pow_left₀ (by exact_mod_cast h) (by positivity) (by norm_num)
      linarith
    · have hlt : (m : ℝ) ^ 3 < ((j + 1 : ℕ) : ℝ) ^ 3 :=
        pow_lt_pow_left₀ (by exact_mod_cast h) (by positivity) (by norm_num)
      linarith
  · intro t ht
    rw [hfac t (hball_sub ht), cubicPartialProdComplex_def,
      ← Finset.mul_prod_erase (Finset.range N) _ hm_mem, Nat.sub_add_cancel hm]
    dsimp only [Ψ]
    have hlin : (1 + t / (m : ℂ) ^ 3) = (t - -((m : ℂ) ^ 3)) * (1 / (m : ℂ) ^ 3) := by
      rw [sub_neg_eq_add, add_mul, one_div, mul_inv_cancel₀ hden_ne, ← div_eq_mul_inv, add_comm]
    rw [hlin]
    ring

/-- Every zero $-m^3$ ($m \ge 1$) of `cubicZetaGen` is simple: its derivative does not vanish. -/
theorem deriv_cubicZetaGen_neg_cube_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    deriv cubicZetaGen (-((m : ℂ) ^ 3)) ≠ 0 := by
  let z₀ : ℂ := -((m : ℂ) ^ 3)
  obtain ⟨Ψ, hΨ_diff, hΨ_ne, hΨ_eq⟩ := exists_holomorphic_factor_cubicZetaGen hm
  have hnhds : Metric.ball z₀ 1 ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ zero_lt_one
  have hmul : HasDerivAt (fun t ↦ (t - z₀) * Ψ t) (1 * Ψ z₀ + (z₀ - z₀) * deriv Ψ z₀) z₀ :=
    ((hasDerivAt_id z₀).sub_const z₀).mul (hΨ_diff.differentiableAt hnhds).hasDerivAt
  have hderiv : HasDerivAt cubicZetaGen (Ψ z₀) z₀ := by
    simpa using hmul.congr_of_eventuallyEq (Filter.eventually_of_mem hnhds hΨ_eq)
  rw [hderiv.deriv]
  exact hΨ_ne

/-! ### Elementary circle lower bound -/

private theorem exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have hprod : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
  have hexp : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have h1 : 1 ≤ (1 - x) * Real.exp (2 * x) :=
    hprod.trans (mul_le_mul_of_nonneg_left hexp (by linarith))
  rw [show (-2 * x) = -(2 * x) by ring, Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  linarith

private theorem sum_Ico_inv_cube_le (a m : ℕ) (ha : 1 ≤ a) (ham : a ≤ m) :
    ∑ j ∈ Finset.Ico a m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 3 ≤ 1 / (2 * (a : ℝ) ^ 2) := by
  have hstep :
      ∀ j ∈ Finset.Ico a m,
        (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 3 ≤
          (1 / 2 : ℝ) * (1 / (j : ℝ) ^ 2 - 1 / ((j + 1 : ℕ) : ℝ) ^ 2) := by
    intro j hj
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (le_trans ha (Finset.mem_Ico.mp hj).1)
    have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
    have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hL :
        ((1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 3) * (2 * (j : ℝ) ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 3) =
          2 * (j : ℝ) ^ 2 := by
      field_simp
    have hR :
        ((1 / 2 : ℝ) * (1 / (j : ℝ) ^ 2 - 1 / ((j + 1 : ℕ) : ℝ) ^ 2)) *
            (2 * (j : ℝ) ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 3) =
          ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) ^ 2 - (j : ℝ) ^ 2) := by
      field_simp
    refine le_of_mul_le_mul_right ?_ (by positivity :
      (0 : ℝ) < 2 * (j : ℝ) ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 3)
    rw [hL, hR]
    push_cast
    nlinarith
  have htele :
      ∀ k : ℕ, a ≤ k →
        ∑ j ∈ Finset.Ico a k, ((1 : ℝ) / (j : ℝ) ^ 2 - 1 / ((j + 1 : ℕ) : ℝ) ^ 2) =
          1 / (a : ℝ) ^ 2 - 1 / (k : ℝ) ^ 2 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hka ih => rw [Finset.sum_Ico_succ_top hka, ih]; ring
  calc
    ∑ j ∈ Finset.Ico a m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 3
        ≤ ∑ j ∈ Finset.Ico a m,
            (1 / 2 : ℝ) * (1 / (j : ℝ) ^ 2 - 1 / ((j + 1 : ℕ) : ℝ) ^ 2) :=
      Finset.sum_le_sum hstep
    _ = (1 / 2 : ℝ) * (1 / (a : ℝ) ^ 2 - 1 / (m : ℝ) ^ 2) := by
      rw [← Finset.mul_sum, htele m ham]
    _ ≤ 1 / (2 * (a : ℝ) ^ 2) := by
      have h1 : (0 : ℝ) ≤ 1 / (m : ℝ) ^ 2 := by positivity
      have h2 : (1 / 2 : ℝ) * (1 / (a : ℝ) ^ 2) = 1 / (2 * (a : ℝ) ^ 2) := by ring
      linarith

private theorem prod_range_lower_bound {N : ℕ} {t : ℂ}
    (ht : ‖t‖ = ((N : ℝ) + 1 / 2) ^ 3) :
    ((2 : ℝ) ^ N)⁻¹ ≤
      ∏ j ∈ Finset.range N, ‖1 + t / ((j + 1 : ℕ) : ℂ) ^ 3‖ := by
  let a : ℝ := (N : ℝ) + 1 / 2
  have ha_pos : 0 < a := by positivity
  have hterm :
      ∀ j ∈ Finset.range N,
        (1 / 2 : ℝ) * ((N - j : ℕ) : ℝ) * a ^ 2 / ((j + 1 : ℕ) : ℝ) ^ 3 ≤
          ‖1 + t / ((j + 1 : ℕ) : ℂ) ^ 3‖ := by
    intro j hj
    have hjN : j < N := Finset.mem_range.mp hj
    have hk_le : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hjN
    have htri : a ^ 3 / ((j + 1 : ℕ) : ℝ) ^ 3 - 1 ≤ ‖1 + t / ((j + 1 : ℕ) : ℂ) ^ 3‖ := by
      have h1 := norm_sub_norm_le (t / ((j + 1 : ℕ) : ℂ) ^ 3) (-1 : ℂ)
      have hnorm : ‖t / ((j + 1 : ℕ) : ℂ) ^ 3‖ = a ^ 3 / ((j + 1 : ℕ) : ℝ) ^ 3 := by
        rw [norm_div, norm_pow, Complex.norm_natCast, ht]
      rw [sub_neg_eq_add, norm_neg, norm_one, hnorm] at h1
      rwa [add_comm (1 : ℂ)]
    have hnum :
        (1 / 2 : ℝ) * ((N - j : ℕ) : ℝ) * a ^ 2 ≤ a ^ 3 - ((j + 1 : ℕ) : ℝ) ^ 3 := by
      rw [Nat.cast_sub (le_of_lt hjN)]
      have h1 : (1 / 2 : ℝ) * ((N : ℝ) - (j : ℝ)) ≤ a - ((j + 1 : ℕ) : ℝ) := by
        simp only [a]
        push_cast at hk_le ⊢
        linarith
      have hpos1 : 0 ≤ a - ((j + 1 : ℕ) : ℝ) := by simp only [a]; linarith
      have hdiff_id :
          a ^ 3 - ((j + 1 : ℕ) : ℝ) ^ 3 - (a - ((j + 1 : ℕ) : ℝ)) * a ^ 2 =
            (a - ((j + 1 : ℕ) : ℝ)) * ((j + 1 : ℕ) : ℝ) * (a + ((j + 1 : ℕ) : ℝ)) := by
        ring
      have hdiff_nonneg :
          0 ≤ (a - ((j + 1 : ℕ) : ℝ)) * ((j + 1 : ℕ) : ℝ) * (a + ((j + 1 : ℕ) : ℝ)) := by
        positivity
      nlinarith
    have hden_ne : ((j + 1 : ℕ) : ℝ) ^ 3 ≠ 0 := by positivity
    have hdiv :
        (1 / 2 : ℝ) * ((N - j : ℕ) : ℝ) * a ^ 2 / ((j + 1 : ℕ) : ℝ) ^ 3 ≤
          a ^ 3 / ((j + 1 : ℕ) : ℝ) ^ 3 - 1 := by
      calc
        (1 / 2 : ℝ) * ((N - j : ℕ) : ℝ) * a ^ 2 / ((j + 1 : ℕ) : ℝ) ^ 3
            ≤ (a ^ 3 - ((j + 1 : ℕ) : ℝ) ^ 3) / ((j + 1 : ℕ) : ℝ) ^ 3 :=
          div_le_div_of_nonneg_right hnum (by positivity)
        _ = a ^ 3 / ((j + 1 : ℕ) : ℝ) ^ 3 - 1 := by
          rw [sub_div, div_self hden_ne]
    exact hdiv.trans htri
  refine le_trans ?_ (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hterm)
  have hsplit :
      ∏ j ∈ Finset.range N,
          ((1 / 2 : ℝ) * ((N - j : ℕ) : ℝ) * a ^ 2 / ((j + 1 : ℕ) : ℝ) ^ 3) =
        ((2 : ℝ) ^ N)⁻¹ *
          ((∏ j ∈ Finset.range N, ((N - j : ℕ) : ℝ)) /
            (∏ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ))) *
          (∏ j ∈ Finset.range N, (a / ((j + 1 : ℕ) : ℝ)) ^ 2) := by
    simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, one_div, inv_pow, div_pow, Finset.prod_pow]
    ring
  rw [hsplit]
  have hrefl :
      (∏ j ∈ Finset.range N, ((N - j : ℕ) : ℝ)) =
        ∏ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) := by
    rw [← Finset.prod_range_reflect (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ)) N]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjN : j < N := Finset.mem_range.mp hj
    rw [show N - 1 - j + 1 = N - j by omega]
  have hden_ne : (∏ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by positivity
  rw [hrefl, div_self hden_ne, mul_one]
  have hge1 : (1 : ℝ) ≤ ∏ j ∈ Finset.range N, (a / ((j + 1 : ℕ) : ℝ)) ^ 2 := by
    refine Finset.one_le_prod₀ fun j hj ↦ ?_
    have hle : ((j + 1 : ℕ) : ℝ) ≤ a := by
      have : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
      simp only [a]; linarith
    have h1 : (1 : ℝ) ≤ a / ((j + 1 : ℕ) : ℝ) := (one_le_div (by positivity)).mpr hle
    nlinarith
  simpa using mul_le_mul_of_nonneg_left hge1 (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ N)⁻¹)

private theorem prod_middle_lower_bound {N : ℕ} (hN : 1 ≤ N) {t : ℂ}
    (ht : ‖t‖ = ((N : ℝ) + 1 / 2) ^ 3) :
    ((4 : ℝ) ^ N)⁻¹ * Real.exp (-(N : ℝ)) ≤
      ∏ j ∈ Finset.Ico N (2 * N), ‖1 + t / ((j + 1 : ℕ) : ℂ) ^ 3‖ := by
  have hshift :
      ∏ j ∈ Finset.Ico N (2 * N), ‖1 + t / ((j + 1 : ℕ) : ℂ) ^ 3‖ =
        ∏ i ∈ Finset.range N, ‖1 + t / ((N + i + 1 : ℕ) : ℂ) ^ 3‖ := by
    rw [show 2 * N = N + N by omega, Finset.prod_Ico_eq_prod_range, add_tsub_cancel_left]
  rw [hshift]
  have hterm :
      ∀ i ∈ Finset.range N,
        ((i + 1 : ℕ) : ℝ) / (4 * (N : ℝ)) ≤
          ‖1 + t / ((N + i + 1 : ℕ) : ℂ) ^ 3‖ := by
    intro i hi
    have hiN : i < N := Finset.mem_range.mp hi
    let u : ℝ := ((N : ℝ) + 1 / 2) / ((N + i + 1 : ℕ) : ℝ)
    have hden_pos : (0 : ℝ) < ((N + i + 1 : ℕ) : ℝ) := by positivity
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u ≤ 1 := by
      dsimp only [u]; rw [div_le_one hden_pos]; push_cast; linarith
    have htri : 1 - u ^ 3 ≤ ‖1 + t / ((N + i + 1 : ℕ) : ℂ) ^ 3‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (-(t / ((N + i + 1 : ℕ) : ℂ) ^ 3))
      have hnorm : ‖t / ((N + i + 1 : ℕ) : ℂ) ^ 3‖ = u ^ 3 := by
        rw [norm_div, norm_pow, Complex.norm_natCast, ht, div_pow]
      rw [sub_neg_eq_add, norm_one, norm_neg, hnorm] at h1
      exact h1
    have hu2 : u ^ 2 ≤ 1 := by nlinarith
    have hu3 : u ^ 3 ≤ u := by nlinarith
    have hdiff : 1 - u = (((i + 1 : ℕ) : ℝ) - 1 / 2) / ((N + i + 1 : ℕ) : ℝ) := by
      dsimp only [u]; field_simp [hden_pos.ne']; push_cast; ring
    have hnum : ((i + 1 : ℕ) : ℝ) / 2 ≤ ((i + 1 : ℕ) : ℝ) - 1 / 2 := by
      have : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
      linarith
    have hden_le : ((N + i + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      exact_mod_cast (show N + i + 1 ≤ 2 * N by omega)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hstep :
        ((i + 1 : ℕ) : ℝ) / (4 * (N : ℝ)) ≤
          (((i + 1 : ℕ) : ℝ) - 1 / 2) / ((N + i + 1 : ℕ) : ℝ) :=
      calc
        ((i + 1 : ℕ) : ℝ) / (4 * (N : ℝ))
            = (((i + 1 : ℕ) : ℝ) / 2) / (2 * (N : ℝ)) := by ring
        _ ≤ (((i + 1 : ℕ) : ℝ) / 2) / ((N + i + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
        _ ≤ (((i + 1 : ℕ) : ℝ) - 1 / 2) / ((N + i + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hnum (le_of_lt hden_pos)
    linarith
  refine le_trans ?_ (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hterm)
  have hfac :
      ∏ i ∈ Finset.range N, (((i + 1 : ℕ) : ℝ) / (4 * (N : ℝ))) =
        ((4 : ℝ) ^ N)⁻¹ * ((N.factorial : ℝ) / (N : ℝ) ^ N) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
      show (∏ i ∈ Finset.range N, ((i + 1 : ℕ) : ℝ)) = (N.factorial : ℝ) from by
        exact_mod_cast Finset.prod_range_add_one_eq_factorial N,
      mul_pow]
    ring
  rw [hfac]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hexp : (N : ℝ) ^ N / (N.factorial : ℝ) ≤ Real.exp (N : ℝ) :=
    Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hN_pos : (0 : ℝ) < (N : ℝ) ^ N := by
    have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    positivity
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := by positivity
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hN_pos, one_mul]
  rw [div_le_iff₀ hfac_pos] at hexp
  linarith

private theorem prod_tail_lower_bound {N m : ℕ} (hN : 1 ≤ N) (hm : 2 * N ≤ m) {t : ℂ}
    (ht : ‖t‖ = ((N : ℝ) + 1 / 2) ^ 3) :
    Real.exp (-(N : ℝ)) ≤
      ∏ j ∈ Finset.Ico (2 * N) m, ‖1 + t / ((j + 1 : ℕ) : ℂ) ^ 3‖ := by
  let x : ℕ → ℝ := fun j ↦ ((N : ℝ) + 1 / 2) ^ 3 / ((j + 1 : ℕ) : ℝ) ^ 3
  have hterm :
      ∀ j ∈ Finset.Ico (2 * N) m,
        Real.exp (-2 * x j) ≤ ‖1 + t / ((j + 1 : ℕ) : ℂ) ^ 3‖ := by
    intro j hj
    have hjN : 2 * N ≤ j := (Finset.mem_Ico.mp hj).1
    have hx1 : x j ≤ 1 / 2 := by
      dsimp only [x]
      have hden_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      have hcast : ((2 * N + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 2 * N + 1 ≤ j + 1 by omega)
      have hfrac : ((N : ℝ) + 1 / 2) / ((j + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 2)]
        push_cast at hcast ⊢
        linarith
      rw [← div_pow]
      have hcube : (((N : ℝ) + 1 / 2) / ((j + 1 : ℕ) : ℝ)) ^ 3 ≤ (1 / 2 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hfrac 3
      linarith [show (1 / 2 : ℝ) ^ 3 = 1 / 8 by norm_num]
    have htri : 1 - x j ≤ ‖1 + t / ((j + 1 : ℕ) : ℂ) ^ 3‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (-(t / ((j + 1 : ℕ) : ℂ) ^ 3))
      have hnorm : ‖t / ((j + 1 : ℕ) : ℂ) ^ 3‖ = x j := by
        rw [norm_div, norm_pow, Complex.norm_natCast, ht]
      rw [sub_neg_eq_add, norm_one, norm_neg, hnorm] at h1
      exact h1
    exact (exp_neg_two_mul_le_one_sub (by positivity) hx1).trans htri
  refine le_trans ?_
    (Finset.prod_le_prod₀ (fun _ _ ↦ le_of_lt (Real.exp_pos _)) hterm)
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have hsum_eq :
      ∑ j ∈ Finset.Ico (2 * N) m, (-2 * x j) =
        -(2 * ((N : ℝ) + 1 / 2) ^ 3 *
          ∑ j ∈ Finset.Ico (2 * N) m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 3) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [x]; ring
  rw [hsum_eq, neg_le_neg_iff]
  have hIco :
      ∑ j ∈ Finset.Ico (2 * N) m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 3 ≤
        1 / (8 * (N : ℝ) ^ 2) := by
    have h := sum_Ico_inv_cube_le (2 * N) m (by omega) hm
    rw [show 2 * ((2 * N : ℕ) : ℝ) ^ 2 = 8 * (N : ℝ) ^ 2 by push_cast; ring] at h
    exact h
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hcube : ((N : ℝ) + 1 / 2) ^ 3 ≤ (27 / 8 : ℝ) * (N : ℝ) ^ 3 := by
    have hpow := pow_le_pow_left₀ (by positivity) (by linarith : (N : ℝ) + 1 / 2 ≤ 3 / 2 * N) 3
    linarith [show ((3 / 2 : ℝ) * (N : ℝ)) ^ 3 = (27 / 8 : ℝ) * (N : ℝ) ^ 3 by ring]
  have hmul :
      2 * ((N : ℝ) + 1 / 2) ^ 3 *
          (∑ j ∈ Finset.Ico (2 * N) m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 3) ≤
        2 * ((27 / 8 : ℝ) * (N : ℝ) ^ 3) * (1 / (8 * (N : ℝ) ^ 2)) :=
    mul_le_mul (by linarith) hIco (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
  have hsimp :
      2 * ((27 / 8 : ℝ) * (N : ℝ) ^ 3) * (1 / (8 * (N : ℝ) ^ 2)) = (27 / 32 : ℝ) * (N : ℝ) := by
    have hN_ne : (N : ℝ) ≠ 0 := by linarith
    field_simp [hN_ne]
    ring
  linarith

/-- On every circle $\|t\| = (N + 1/2)^3$ ($N \ge 1$), the generating function satisfies
$\exp(-5N) \le \|\Phi(t)\|$. -/
theorem exp_neg_five_mul_le_norm_cubicZetaGen {N : ℕ} (hN : 1 ≤ N) {t : ℂ}
    (ht : ‖t‖ = ((N : ℝ) + 1 / 2) ^ 3) :
    Real.exp (-5 * (N : ℝ)) ≤ ‖cubicZetaGen t‖ := by
  have hlim :
      Tendsto (fun m ↦ ‖cubicPartialProdComplex m t‖) atTop (𝓝 ‖cubicZetaGen t‖) :=
    (continuous_norm.tendsto _).comp (tendsto_cubicPartialProdComplex t)
  refine ge_of_tendsto hlim ?_
  filter_upwards [Filter.eventually_ge_atTop (2 * N)] with m hm
  rw [cubicPartialProdComplex_def, norm_prod,
    ← Finset.prod_range_mul_prod_Ico _ hm,
    ← Finset.prod_range_mul_prod_Ico _ (by omega : N ≤ 2 * N)]
  have h12 := mul_le_mul (prod_range_lower_bound ht) (prod_middle_lower_bound hN ht)
    (by positivity) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  have h123 := mul_le_mul h12 (prod_tail_lower_bound hN hm ht) (by positivity)
    (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
  refine le_trans ?_ h123
  have h8 : (8 : ℝ) ^ N ≤ Real.exp (3 * (N : ℝ)) := by
    have h8e : (8 : ℝ) ≤ Real.exp 3 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h := pow_le_pow_left₀ (by norm_num) h2e 3
      rw [← Real.exp_natCast_mul] at h
      norm_num at h
      exact h
    have hpow := pow_le_pow_left₀ (by norm_num) h8e N
    rw [← Real.exp_natCast_mul] at hpow
    simpa [mul_comm] using hpow
  have h8inv : Real.exp (-3 * (N : ℝ)) ≤ ((8 : ℝ) ^ N)⁻¹ := by
    rw [show (-3 * (N : ℝ)) = -(3 * (N : ℝ)) by ring, Real.exp_neg]
    exact inv_anti₀ (by positivity) h8
  have hlhs :
      ((2 : ℝ) ^ N)⁻¹ * (((4 : ℝ) ^ N)⁻¹ * Real.exp (-(N : ℝ))) * Real.exp (-(N : ℝ)) =
        ((8 : ℝ) ^ N)⁻¹ * Real.exp (-2 * (N : ℝ)) := by
    have h24 : (2 : ℝ) ^ N * (4 : ℝ) ^ N = (8 : ℝ) ^ N := by rw [← mul_pow]; norm_num
    have hexp2 : Real.exp (-(N : ℝ)) * Real.exp (-(N : ℝ)) = Real.exp (-2 * (N : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      ((2 : ℝ) ^ N)⁻¹ * (((4 : ℝ) ^ N)⁻¹ * Real.exp (-(N : ℝ))) * Real.exp (-(N : ℝ))
          = (((2 : ℝ) ^ N)⁻¹ * ((4 : ℝ) ^ N)⁻¹) *
              (Real.exp (-(N : ℝ)) * Real.exp (-(N : ℝ))) := by ring
      _ = ((8 : ℝ) ^ N)⁻¹ * Real.exp (-2 * (N : ℝ)) := by rw [← mul_inv, h24, hexp2]
  rw [hlhs, show Real.exp (-5 * (N : ℝ)) = Real.exp (-3 * (N : ℝ)) * Real.exp (-2 * (N : ℝ)) from
    by rw [← Real.exp_add]; congr 1; ring]
  exact mul_le_mul_of_nonneg_right h8inv (le_of_lt (Real.exp_pos _))

end MultipleZeta
