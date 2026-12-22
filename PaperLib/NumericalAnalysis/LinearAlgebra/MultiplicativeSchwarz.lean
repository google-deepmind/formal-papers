module

public import PaperLib.NumericalAnalysis.LinearAlgebra.AdditiveSchwarz

/-!
# Abstract Multiplicative Schwarz Error Propagation and Energy Contraction

Abstract energy-form theory of multiplicative Schwarz subspace correction methods
(Toselli–Widlund, Chapter 2, §2.3):

1. **Multiplicative Schwarz operators (`Matrix.multiplicativeSchwarzErrorOp`,
   `Matrix.multiplicativeSchwarzOp`)**: sequential composition
   $E_{\mathrm{mu}} = (I - R_{i_m} P_{i_m}) \cdots (I - R_{i_1} P_{i_1})$ along an ordered sweep
   `order : List ι` and preconditioner operator $P_{\mathrm{mu}} = I - E_{\mathrm{mu}}$.
2. **Single-step and telescoping energy dissipation**: exact quadratic expansion
   $a(v, v) - a((I - R_i P_i)v, (I - R_i P_i)v) \ge (2 - \omega)\, b_i(P_i v, P_i v)$ under local
   stability $a(R_i w, R_i w) \le \omega\, b_i(w, w)$, inductive telescoping along `order`, and
   unconditional energy non-expansiveness for $0 \le \omega \le 2$.
3. **Toselli–Widlund Theorem 2.9 energy contraction bound**: combining telescoping dissipation,
   strengthened Cauchy–Schwarz Schur-test bounds, and Lions' Lemma yields
   $$a(E_{\mathrm{mu}} u, E_{\mathrm{mu}} u) \le
     \Bigl(1 - \frac{2 - \omega}{C_0^2 (1 + \omega \rho_\varepsilon)^2}\Bigr) a(u, u)$$
   with contraction factor strictly below $1$ for $0 < \omega < 2$, together with color-class
   product collapse and a two-level finite-coloring bound independent of the subdomain count.
4. **Nontrivial `Fin 2` positive and sharpness witnesses**: exact geometric energy contraction on
   `Fin 2 → ℝ` and sharpness of $\omega < 2$ when $\omega = 2$.

## Main declarations

- `Matrix.multiplicativeSchwarzErrorOp`, `Matrix.multiplicativeSchwarzOp`,
  `Matrix.multiplicativeSchwarzStepError`.
- `Matrix.multiplicativeSchwarzErrorOp_eq_id_sub_sum_of_orth`,
  `Matrix.IsSchwarzProjection.single_step_energy_sub_le`,
  `Matrix.IsSchwarzProjection.multiplicativeSchwarzErrorOp_energy_sub_le`,
  `Matrix.IsSchwarzProjection.multiplicativeSchwarzErrorOp_energy_le_self`,
  `Matrix.IsSchwarzProjection.multiplicativeSchwarzErrorOp_energy_le`,
  `Matrix.multiplicativeSchwarz_contraction_factor_lt_one`,
  `Matrix.IsSchwarzProjection.multiplicativeSchwarzErrorOp_energy_le_of_twoLevel_coloring`.
- `Matrix.exists_twoLevel_multiplicativeSchwarz_witness_fin_two`,
  `Matrix.exists_not_contraction_multiplicativeSchwarz_fin_two`.

## References

* Stefan Meggendorfer, Guido Kanschat, Johannes Kraus, *Monolithic two-level Schwarz
  preconditioner for Biot's consolidation model in two space dimensions*, arXiv:2404.16684
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### 1. Multiplicative Schwarz Error and Preconditioned Operators -/

section MultiplicativeSchwarzDef

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]
  {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)]

/-- The **multiplicative Schwarz error propagation operator**
`E_mu = (I - R_{i_m} P_{i_m}) ∘ ⋯ ∘ (I - R_{i_1} P_{i_1})` along a sweep `order : List ι`. -/
def multiplicativeSchwarzErrorOp (R : ∀ i, W i →ₗ[ℝ] V) (P : ∀ i, V →ₗ[ℝ] W i) :
    List ι → (V →ₗ[ℝ] V)
  | [] => LinearMap.id
  | i :: is => (multiplicativeSchwarzErrorOp R P is).comp (LinearMap.id - (R i).comp (P i))

/-- The **multiplicative Schwarz preconditioned operator** `P_mu = I - E_mu : V →ₗ[ℝ] V`. -/
def multiplicativeSchwarzOp (R : ∀ i, W i →ₗ[ℝ] V) (P : ∀ i, V →ₗ[ℝ] W i)
    (order : List ι) : V →ₗ[ℝ] V :=
  LinearMap.id - multiplicativeSchwarzErrorOp R P order

/-- Partial error operator after the first `k` steps of `order : List ι`. -/
def multiplicativeSchwarzStepError (R : ∀ i, W i →ₗ[ℝ] V) (P : ∀ i, V →ₗ[ℝ] W i) :
    List ι → ℕ → (V →ₗ[ℝ] V)
  | _, 0 => LinearMap.id
  | [], _ + 1 => LinearMap.id
  | i :: is, k + 1 =>
      (multiplicativeSchwarzStepError R P is k).comp (LinearMap.id - (R i).comp (P i))

@[simp, grind =] theorem multiplicativeSchwarzErrorOp_nil
    (R : ∀ i, W i →ₗ[ℝ] V) (P : ∀ i, V →ₗ[ℝ] W i) :
    multiplicativeSchwarzErrorOp R P [] = LinearMap.id := rfl

@[simp, grind =] theorem multiplicativeSchwarzErrorOp_cons
    (R : ∀ i, W i →ₗ[ℝ] V) (P : ∀ i, V →ₗ[ℝ] W i) (i : ι) (is : List ι) :
    multiplicativeSchwarzErrorOp R P (i :: is) =
      (multiplicativeSchwarzErrorOp R P is).comp (LinearMap.id - (R i).comp (P i)) := rfl

theorem multiplicativeSchwarzOp_def (R : ∀ i, W i →ₗ[ℝ] V) (P : ∀ i, V →ₗ[ℝ] W i)
    (order : List ι) :
    multiplicativeSchwarzOp R P order = LinearMap.id - multiplicativeSchwarzErrorOp R P order := rfl

@[simp, grind =] theorem multiplicativeSchwarzOp_apply
    (R : ∀ i, W i →ₗ[ℝ] V) (P : ∀ i, V →ₗ[ℝ] W i) (order : List ι) (u : V) :
    multiplicativeSchwarzOp R P order u = u - multiplicativeSchwarzErrorOp R P order u := rfl

@[simp, grind =] theorem multiplicativeSchwarzOp_nil
    (R : ∀ i, W i →ₗ[ℝ] V) (P : ∀ i, V →ₗ[ℝ] W i) :
    multiplicativeSchwarzOp R P [] = 0 := by
  ext u; simp

@[simp, grind =] theorem multiplicativeSchwarzStepError_zero
    (R : ∀ i, W i →ₗ[ℝ] V) (P : ∀ i, V →ₗ[ℝ] W i) (order : List ι) :
    multiplicativeSchwarzStepError R P order 0 = LinearMap.id := by
  cases order <;> rfl

@[simp, grind =] theorem multiplicativeSchwarzStepError_nil
    (R : ∀ i, W i →ₗ[ℝ] V) (P : ∀ i, V →ₗ[ℝ] W i) (k : ℕ) :
    multiplicativeSchwarzStepError R P [] k = LinearMap.id := by
  cases k <;> rfl

@[simp, grind =] theorem multiplicativeSchwarzStepError_cons_succ
    (R : ∀ i, W i →ₗ[ℝ] V) (P : ∀ i, V →ₗ[ℝ] W i) (i : ι) (is : List ι) (k : ℕ) :
    multiplicativeSchwarzStepError R P (i :: is) (k + 1) =
      (multiplicativeSchwarzStepError R P is k).comp (LinearMap.id - (R i).comp (P i)) := rfl

@[simp, grind =] theorem multiplicativeSchwarzStepError_length
    (R : ∀ i, W i →ₗ[ℝ] V) (P : ∀ i, V →ₗ[ℝ] W i) (order : List ι) :
    multiplicativeSchwarzStepError R P order order.length =
      multiplicativeSchwarzErrorOp R P order := by
  induction order with
  | nil => rfl
  | cons i is ih =>
      simp only [List.length_cons, multiplicativeSchwarzStepError_cons_succ,
        multiplicativeSchwarzErrorOp_cons, ih]

/-- **Color-class product collapse**: if `P j (R i w) = 0` for distinct indices `i ≠ j` in a
duplicate-free list `order`, then `∏_{i ∈ order} (I - R_i P_i) = I - ∑_{i ∈ order} R_i P_i`. -/
theorem multiplicativeSchwarzErrorOp_eq_id_sub_sum_of_orth
    (R : ∀ i, W i →ₗ[ℝ] V) (P : ∀ i, V →ₗ[ℝ] W i) {order : List ι} (h_nodup : order.Nodup)
    (horth : ∀ i ∈ order, ∀ j ∈ order, i ≠ j → ∀ (w : W i), P j (R i w) = 0) :
    multiplicativeSchwarzErrorOp R P order =
      LinearMap.id - (order.map fun i ↦ (R i).comp (P i)).sum := by
  induction order with
  | nil => simp
  | cons i is ih =>
      obtain ⟨hi_not, h_nodup'⟩ := List.nodup_cons.mp h_nodup
      clear h_nodup
      have ih_is := ih h_nodup' fun a ha b hb hab w ↦
        horth a (List.mem_cons_of_mem i ha) b (List.mem_cons_of_mem i hb) hab w
      ext u
      simp only [multiplicativeSchwarzErrorOp_cons, ih_is, LinearMap.comp_apply,
        LinearMap.sub_apply, LinearMap.id_apply, List.map_cons, List.sum_cons,
        LinearMap.add_apply]
      have hzero : ((is.map fun j ↦ (R j).comp (P j)).sum) (R i (P i u)) = 0 := by
        clear ih ih_is h_nodup'
        induction is with
        | nil => simp
        | cons j js ih_js =>
            simp only [List.map_cons, List.sum_cons, LinearMap.add_apply, LinearMap.comp_apply]
            have hij : i ≠ j := fun h ↦ hi_not (h ▸ List.mem_cons_self ..)
            have hj_zero : P j (R i (P i u)) = 0 :=
              horth i (List.mem_cons_self ..) j
                (List.mem_cons_of_mem i (List.mem_cons_self ..)) hij (P i u)
            rw [hj_zero, map_zero, zero_add]
            exact ih_js
              (fun a ha b hb hab w ↦
                horth a (by
                  rcases List.mem_cons.mp ha with rfl | ha'
                  · exact List.mem_cons_self ..
                  · exact List.mem_cons_of_mem i (List.mem_cons_of_mem j ha'))
                  b (by
                  rcases List.mem_cons.mp hb with rfl | hb'
                  · exact List.mem_cons_self ..
                  · exact List.mem_cons_of_mem i (List.mem_cons_of_mem j hb')) hab w)
              (fun hmem ↦ hi_not (List.mem_cons_of_mem j hmem))
      rw [map_sub, hzero, sub_zero]
      abel

/-- Telescoping expansion of `u - e_r` into partial corrections along `order : List ι`. -/
theorem sub_multiplicativeSchwarzStepError_eq_sum
    (R : ∀ i, W i →ₗ[ℝ] V) (P : ∀ i, V →ₗ[ℝ] W i) (order : List ι) {r : ℕ}
    (hr : r ≤ order.length) (u : V) :
    u - multiplicativeSchwarzStepError R P order r u =
      ∑ s ∈ Finset.range r,
        if hs : s < order.length then
          R order[s] (P order[s] (multiplicativeSchwarzStepError R P order s u))
        else 0 := by
  induction order generalizing r u with
  | nil =>
      have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
      subst hr0; simp
  | cons i is ih =>
      cases r with
      | zero => simp
      | succ r =>
          have hr' : r ≤ is.length := Nat.succ_le_succ_iff.mp hr
          let v := u - R i (P i u)
          have hstep : multiplicativeSchwarzStepError R P (i :: is) (r + 1) u =
              multiplicativeSchwarzStepError R P is r v := rfl
          rw [hstep, Finset.sum_range_succ']
          simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero,
            multiplicativeSchwarzStepError_zero, LinearMap.id_apply,
            Nat.add_lt_add_iff_right, List.getElem_cons_succ]
          have ih_v := ih hr' v
          have hdiff : u - multiplicativeSchwarzStepError R P is r v =
              (v - multiplicativeSchwarzStepError R P is r v) + R i (P i u) := by
            simp only [v]; abel
          rw [hdiff, ih_v]
          rfl

end MultiplicativeSchwarzDef

/-! ### 2. Energy Dissipation and Toselli–Widlund Theorem 2.9 Contraction -/

section MultiplicativeSchwarzBounds

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]
  {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)]
  {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {R : ∀ i, W i →ₗ[ℝ] V}
  {b : ∀ i, W i →ₗ[ℝ] W i →ₗ[ℝ] ℝ} {P : ∀ i, V →ₗ[ℝ] W i}

/-- **Single-step multiplicative Schwarz energy drop**: under local stability
`a (R i w) (R i w) ≤ ω * b i w w`, one step reduces the `a`-energy by at least
`(2 - ω) * b i (P i v) (P i v)`. -/
theorem IsSchwarzProjection.single_step_energy_sub_le
    (hP : IsSchwarzProjection a R b P) (ha_symm : ∀ u v, a u v = a v u)
    {i : ι} {ω : ℝ} (hω : ∀ w : W i, a (R i w) (R i w) ≤ ω * b i w w) (v : V) :
    (2 - ω) * b i (P i v) (P i v) ≤ a v v - a (v - R i (P i v)) (v - R i (P i v)) := by
  have hexp : a (v - R i (P i v)) (v - R i (P i v)) =
      a v v - 2 * b i (P i v) (P i v) + a (R i (P i v)) (R i (P i v)) := by
    simp only [map_sub, LinearMap.sub_apply]
    rw [ha_symm v (R i (P i v)), hP.energy_self ha_symm i v]
    ring
  have hloc := hω (P i v)
  linarith

/-- **Telescoping multi-step energy dissipation**: summing the single-step drops along `order`
bounds `(2 - ω) * ∑ k, b_{i_k}(P_{i_k} e_k, P_{i_k} e_k)` by `a u u - a (E_mu u) (E_mu u)`. -/
theorem IsSchwarzProjection.multiplicativeSchwarzErrorOp_energy_sub_le
    (hP : IsSchwarzProjection a R b P) (ha_symm : ∀ u v, a u v = a v u)
    {ω : ℝ} (hω : ∀ i (w : W i), a (R i w) (R i w) ≤ ω * b i w w)
    (order : List ι) (u : V) :
    (2 - ω) * ∑ k : Fin order.length,
      b order[k] (P order[k] (multiplicativeSchwarzStepError R P order k u))
        (P order[k] (multiplicativeSchwarzStepError R P order k u)) ≤
      a u u - a (multiplicativeSchwarzErrorOp R P order u)
        (multiplicativeSchwarzErrorOp R P order u) := by
  induction order generalizing u with
  | nil => simp
  | cons i is ih =>
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, multiplicativeSchwarzStepError_zero,
        LinearMap.id_apply, Fin.val_succ,
        multiplicativeSchwarzStepError_cons_succ, LinearMap.comp_apply, LinearMap.sub_apply,
        multiplicativeSchwarzErrorOp_cons]
      change (2 - ω) * (b i (P i u) (P i u) +
          ∑ k : Fin is.length,
            b is[k] (P is[k] (multiplicativeSchwarzStepError R P is k (u - R i (P i u))))
              (P is[k] (multiplicativeSchwarzStepError R P is k (u - R i (P i u))))) ≤
        a u u - a (multiplicativeSchwarzErrorOp R P is (u - R i (P i u)))
          (multiplicativeSchwarzErrorOp R P is (u - R i (P i u)))
      have h1 := hP.single_step_energy_sub_le ha_symm (hω i) u
      have h2 := ih (u - R i (P i u))
      linarith

/-- **Unconditional energy non-expansiveness**: for `0 ≤ ω ≤ 2`, multiplicative Schwarz never
increases the `a`-energy. -/
theorem IsSchwarzProjection.multiplicativeSchwarzErrorOp_energy_le_self
    (hP : IsSchwarzProjection a R b P) (ha_symm : ∀ u v, a u v = a v u)
    (hb_psd : ∀ i w, 0 ≤ b i w w) {ω : ℝ} (hω_le_two : ω ≤ 2)
    (hω : ∀ i (w : W i), a (R i w) (R i w) ≤ ω * b i w w)
    (order : List ι) (u : V) :
    a (multiplicativeSchwarzErrorOp R P order u) (multiplicativeSchwarzErrorOp R P order u) ≤
      a u u := by
  have hsub := hP.multiplicativeSchwarzErrorOp_energy_sub_le ha_symm hω order u
  have hnonneg : 0 ≤ (2 - ω) * ∑ k : Fin order.length,
      b order[k] (P order[k] (multiplicativeSchwarzStepError R P order k u))
        (P order[k] (multiplicativeSchwarzStepError R P order k u)) :=
    mul_nonneg (sub_nonneg.mpr hω_le_two) (Finset.sum_nonneg fun k _ ↦ hb_psd _ _)
  linarith

private lemma schur_lower_triangular_bound {m : ℕ} (x y : Fin m → ℝ)
    (M : Fin m → Fin m → ℝ) (hM_nonneg : ∀ r s, 0 ≤ M r s) {c : ℝ} (hc : 0 ≤ c)
    (hM_row : ∀ r, ∑ s, M r s ≤ c) (hM_col : ∀ s, ∑ r, M r s ≤ c)
    (hxy : ∀ r, x r ^ 2 ≤ ∑ s, M r s * x r * y s) :
    ∑ r, x r ^ 2 ≤ c ^ 2 * ∑ s, y s ^ 2 := by
  have hsum : ∑ r, x r ^ 2 ≤ ∑ r, ∑ s, M r s * (x r * y s) := by
    refine Finset.sum_le_sum fun r _ ↦ (hxy r).trans_eq ?_
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  have hcs : ∑ r, ∑ s, M r s * (x r * y s) ≤
      c * Real.sqrt (∑ r, x r ^ 2) * Real.sqrt (∑ s, y s ^ 2) := by
    have hsplit : ∑ r, ∑ s, M r s * (x r * y s) =
        ∑ p : Fin m × Fin m, (Real.sqrt (M p.1 p.2) * x p.1) * (Real.sqrt (M p.1 p.2) * y p.2) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      calc M r s * (x r * y s) = (Real.sqrt (M r s) * Real.sqrt (M r s)) * (x r * y s) := by
            rw [Real.mul_self_sqrt (hM_nonneg r s)]
        _ = (Real.sqrt (M r s) * x r) * (Real.sqrt (M r s) * y s) := by ring
    rw [hsplit]
    have hfin := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin m × Fin m))
      (fun p ↦ Real.sqrt (M p.1 p.2) * x p.1) (fun p ↦ Real.sqrt (M p.1 p.2) * y p.2)
    have hleft : ∑ p : Fin m × Fin m, (Real.sqrt (M p.1 p.2) * x p.1) ^ 2 ≤ c * ∑ r, x r ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      have hterm : ∑ s, (Real.sqrt (M r s) * x r) ^ 2 = (∑ s, M r s) * x r ^ 2 := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _ ↦ by
          rw [mul_pow, Real.sq_sqrt (hM_nonneg r s)]
      rw [hterm]
      exact mul_le_mul_of_nonneg_right (hM_row r) (sq_nonneg _)
    have hright : ∑ p : Fin m × Fin m, (Real.sqrt (M p.1 p.2) * y p.2) ^ 2 ≤ c * ∑ s, y s ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      have hterm : ∑ r, (Real.sqrt (M r s) * y s) ^ 2 = (∑ r, M r s) * y s ^ 2 := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ ↦ by
          rw [mul_pow, Real.sq_sqrt (hM_nonneg r s)]
      rw [hterm]
      exact mul_le_mul_of_nonneg_right (hM_col s) (sq_nonneg _)
    calc ∑ p : Fin m × Fin m, (Real.sqrt (M p.1 p.2) * x p.1) * (Real.sqrt (M p.1 p.2) * y p.2)
        ≤ Real.sqrt (∑ p : Fin m × Fin m, (Real.sqrt (M p.1 p.2) * x p.1) ^ 2) *
            Real.sqrt (∑ p : Fin m × Fin m, (Real.sqrt (M p.1 p.2) * y p.2) ^ 2) := hfin
      _ ≤ Real.sqrt (c * ∑ r, x r ^ 2) * Real.sqrt (c * ∑ s, y s ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt hleft) (Real.sqrt_le_sqrt hright)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = (Real.sqrt c * Real.sqrt (∑ r, x r ^ 2)) * (Real.sqrt c * Real.sqrt (∑ s, y s ^ 2)) := by
          rw [Real.sqrt_mul hc, Real.sqrt_mul hc]
      _ = c * Real.sqrt (∑ r, x r ^ 2) * Real.sqrt (∑ s, y s ^ 2) := by
          calc (Real.sqrt c * Real.sqrt (∑ r, x r ^ 2)) * (Real.sqrt c * Real.sqrt (∑ s, y s ^ 2))
              = (Real.sqrt c * Real.sqrt c) *
                  Real.sqrt (∑ r, x r ^ 2) * Real.sqrt (∑ s, y s ^ 2) := by ring
            _ = c * Real.sqrt (∑ r, x r ^ 2) * Real.sqrt (∑ s, y s ^ 2) := by
                  rw [Real.mul_self_sqrt hc]
  have hle := hsum.trans hcs
  by_cases hx0 : ∑ r, x r ^ 2 = 0
  · rw [hx0]; exact mul_nonneg (sq_nonneg c) (Finset.sum_nonneg fun s _ ↦ sq_nonneg _)
  · have hpos : 0 < ∑ r, x r ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun r _ ↦ sq_nonneg _) (Ne.symm hx0)
    have hsqrt_pos : 0 < Real.sqrt (∑ r, x r ^ 2) := Real.sqrt_pos.mpr hpos
    have hdiv : Real.sqrt (∑ r, x r ^ 2) ≤ c * Real.sqrt (∑ s, y s ^ 2) := by
      nlinarith [Real.mul_self_sqrt hpos.le]
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hdiv 2
    rw [Real.sq_sqrt hpos.le, mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun s _ ↦ sq_nonneg _)] at hsq
    exact hsq

private lemma bilin_cs_sqrt {E : Type*} [AddCommGroup E] [Module ℝ E]
    {c : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hsym : ∀ x y, c x y = c y x) (hpsd : ∀ x, 0 ≤ c x x)
    (x y : E) : |c x y| ≤ Real.sqrt (c x x) * Real.sqrt (c y y) := by
  have hquad : ∀ t : ℝ, 0 ≤ c x x + 2 * t * c x y + t ^ 2 * c y y := fun t ↦ by
    have h := hpsd (x + t • y)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hsym y x] at h
    linarith
  have hsq : (c x y) ^ 2 ≤ c x x * c y y := by
    by_cases hy : c y y = 0
    · have hxy : c x y = 0 := by
        by_contra hne
        have h := hquad (-(c x x + 1) / (2 * c x y))
        rw [hy, mul_zero, add_zero] at h
        have : 2 * (-(c x x + 1) / (2 * c x y)) * c x y = -(c x x + 1) := by field_simp [hne]
        linarith
      rw [hxy, hy, mul_zero, zero_pow two_ne_zero]
    · have hypos : 0 < c y y := lt_of_le_of_ne (hpsd y) (Ne.symm hy)
      have hmul := mul_nonneg (hquad (-c x y / c y y)) hypos.le
      have : (c x x + 2 * (-c x y / c y y) * c x y + (-c x y / c y y) ^ 2 * c y y) * c y y =
          c x x * c y y - (c x y) ^ 2 := by field_simp [hypos.ne']; ring
      linarith
  rw [← Real.sqrt_mul (hpsd x), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

private lemma step_diag_bound {ι : Type*}
    {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)]
    {b : ∀ i, W i →ₗ[ℝ] W i →ₗ[ℝ] ℝ} (P : ∀ i, V →ₗ[ℝ] W i)
    (hb_symm : ∀ i w₁ w₂, b i w₁ w₂ = b i w₂ w₁) (hb_psd : ∀ i w, 0 ≤ b i w w)
    (i : ι) (v u : V) :
    b i (P i v) (P i u) ≤
      Real.sqrt (b i (P i u) (P i u)) * Real.sqrt (b i (P i v) (P i v)) := by
  calc b i (P i v) (P i u)
      ≤ |b i (P i v) (P i u)| := le_abs_self _
    _ ≤ Real.sqrt (b i (P i v) (P i v)) * Real.sqrt (b i (P i u) (P i u)) :=
        bilin_cs_sqrt (hb_symm i) (hb_psd i) (P i v) (P i u)
    _ = Real.sqrt (b i (P i u) (P i u)) * Real.sqrt (b i (P i v) (P i v)) := mul_comm _ _

private lemma step_offdiag_bound {ι : Type*}
    {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)]
    {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {R : ∀ i, W i →ₗ[ℝ] V}
    {b : ∀ i, W i →ₗ[ℝ] W i →ₗ[ℝ] ℝ} {P : ∀ i, V →ₗ[ℝ] W i}
    (ha_symm : ∀ u v, a u v = a v u)
    {ω : ℝ} (hω_pos : 0 < ω) (hω : ∀ i (w : W i), a (R i w) (R i w) ≤ ω * b i w w)
    {ε : ι → ι → ℝ} (hε_nonneg : ∀ i j, 0 ≤ ε i j)
    (hε_scs : ∀ i j (w_i : W i) (w_j : W j),
      |a (R i w_i) (R j w_j)| ≤
        ε i j * Real.sqrt (a (R i w_i) (R i w_i)) * Real.sqrt (a (R j w_j) (R j w_j)))
    (i j : ι) (v u : V) :
    a (R j (P j v)) (R i (P i u)) ≤
      ω * ε i j * Real.sqrt (b i (P i u) (P i u)) * Real.sqrt (b j (P j v) (P j v)) := by
  rw [ha_symm]
  have hloc_i : Real.sqrt (a (R i (P i u)) (R i (P i u))) ≤
      Real.sqrt ω * Real.sqrt (b i (P i u) (P i u)) := by
    rw [← Real.sqrt_mul hω_pos.le]
    exact Real.sqrt_le_sqrt (hω i (P i u))
  have hloc_j : Real.sqrt (a (R j (P j v)) (R j (P j v))) ≤
      Real.sqrt ω * Real.sqrt (b j (P j v) (P j v)) := by
    rw [← Real.sqrt_mul hω_pos.le]
    exact Real.sqrt_le_sqrt (hω j (P j v))
  calc a (R i (P i u)) (R j (P j v))
      ≤ |a (R i (P i u)) (R j (P j v))| := le_abs_self _
    _ ≤ ε i j * Real.sqrt (a (R i (P i u)) (R i (P i u))) *
          Real.sqrt (a (R j (P j v)) (R j (P j v))) := hε_scs i j (P i u) (P j v)
    _ ≤ ε i j * (Real.sqrt ω * Real.sqrt (b i (P i u) (P i u))) *
          (Real.sqrt ω * Real.sqrt (b j (P j v) (P j v))) := by
        have h1 := mul_le_mul_of_nonneg_left hloc_i (hε_nonneg i j)
        exact mul_le_mul h1 hloc_j (Real.sqrt_nonneg _)
          (mul_nonneg (hε_nonneg _ _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    _ = (Real.sqrt ω * Real.sqrt ω) * ε i j *
          Real.sqrt (b i (P i u) (P i u)) * Real.sqrt (b j (P j v) (P j v)) := by ring
    _ = ω * ε i j * Real.sqrt (b i (P i u) (P i u)) * Real.sqrt (b j (P j v) (P j v)) := by
        rw [Real.mul_self_sqrt hω_pos.le]

private lemma fin_sum_lt_eq_range_ite {n : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Fin n → M) (k : ℕ) (hk : k ≤ n) :
    (∑ s : Fin k, f ⟨s.val, Nat.lt_of_lt_of_le s.isLt hk⟩) =
      ∑ s ∈ Finset.range k, if hs : s < n then f ⟨s, hs⟩ else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Fin.sum_univ_castSucc, Finset.sum_range_succ]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hk)]
      congr 1
      split_ifs with hlt
      · rfl
      · exact (hlt hk).elim

private lemma fin_sum_lt_eq_univ_ite {n : ℕ} (f : Fin n → ℝ) (k : ℕ) (hk : k ≤ n) :
    (∑ s : Fin k, f ⟨s.val, Nat.lt_of_lt_of_le s.isLt hk⟩) =
      ∑ s : Fin n, if s.val < k then f s else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hk)]
      let sk : Fin n := ⟨k, hk⟩
      rw [← Finset.add_sum_erase Finset.univ (fun s : Fin n ↦ if s.val < k then f s else 0)
        (Finset.mem_univ sk)]
      rw [← Finset.add_sum_erase Finset.univ (fun s : Fin n ↦ if s.val < k + 1 then f s else 0)
        (Finset.mem_univ sk)]
      have hsk1 : (if sk.val < k + 1 then f sk else 0) = f sk := by
        split_ifs with h
        · rfl
        · exact (h (Nat.lt_succ_self k)).elim
      have hsk0 : (if sk.val < k then f sk else 0) = 0 := by
        split_ifs with h
        · exact (Nat.lt_irrefl k h).elim
        · rfl
      rw [hsk1, hsk0, zero_add, add_comm (f sk)]
      congr 1
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hne : s.val ≠ k := fun h ↦ (Finset.ne_of_mem_erase hs) (Fin.ext h)
      split_ifs with hlt1 hlt2 hlt3
      · rfl
      · omega
      · omega
      · rfl

private lemma schur_step_row_col_bounds {ι : Type*} [Fintype ι]
    {order : List ι} (h_nodup : order.Nodup)
    {ω : ℝ} (hω_pos : 0 < ω)
    {ε : ι → ι → ℝ} (hε_nonneg : ∀ i j, 0 ≤ ε i j) (hε_symm : ∀ i j, ε i j = ε j i)
    {ρ_ε : ℝ} (hε_row : ∀ i, ∑ j, ε i j ≤ ρ_ε) :
    let M : Fin order.length → Fin order.length → ℝ := fun r s ↦
      (if r = s then (1 : ℝ) else 0) + (if s < r then ω * ε order[r] order[s] else 0)
    (∀ r s, 0 ≤ M r s) ∧
    (∀ r, ∑ s, M r s ≤ 1 + ω * ρ_ε) ∧
    (∀ s, ∑ r, M r s ≤ 1 + ω * ρ_ε) := by
  classical
  dsimp only
  have hM_nonneg : ∀ r s : Fin order.length,
      0 ≤ (if r = s then (1 : ℝ) else 0) + (if s < r then ω * ε order[r] order[s] else 0) :=
    fun r s ↦ by
      split_ifs
      · exact add_nonneg zero_le_one (mul_nonneg hω_pos.le (hε_nonneg _ _))
      · norm_num
      · exact add_nonneg (le_refl (0 : ℝ)) (mul_nonneg hω_pos.le (hε_nonneg _ _))
      · norm_num
  have h_inj : Function.Injective (fun r : Fin order.length ↦ order[r]) := fun r s hrs ↦
    Fin.ext ((List.Nodup.getElem_inj_iff h_nodup).mp hrs)
  have hM_row : ∀ r : Fin order.length,
      ∑ s : Fin order.length,
        ((if r = s then (1 : ℝ) else 0) + (if s < r then ω * ε order[r] order[s] else 0)) ≤
      1 + ω * ρ_ε := fun r ↦ by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ r (fun _ ↦ (1 : ℝ))]
    simp only [Finset.mem_univ, ↓reduceIte, add_le_add_iff_left]
    calc ∑ s : Fin order.length, (if s < r then ω * ε order[r] order[s] else 0)
        ≤ ∑ s : Fin order.length, ω * ε order[r] order[s] :=
          Finset.sum_le_sum fun s _ ↦ by
            split_ifs
            · exact le_rfl
            · exact mul_nonneg hω_pos.le (hε_nonneg _ _)
      _ = ω * ∑ s : Fin order.length, ε order[r] order[s] := by rw [← Finset.mul_sum]
      _ = ω * ∑ j ∈ Finset.univ.image (fun s : Fin order.length ↦ order[s]), ε order[r] j := by
          rw [Finset.sum_image (fun a _ b _ h ↦ h_inj h)]
      _ ≤ ω * ∑ j : ι, ε order[r] j :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun j _ _ ↦ hε_nonneg _ _)) hω_pos.le
      _ ≤ ω * ρ_ε := mul_le_mul_of_nonneg_left (hε_row _) hω_pos.le
  have hM_col : ∀ s : Fin order.length,
      ∑ r : Fin order.length,
        ((if r = s then (1 : ℝ) else 0) + (if s < r then ω * ε order[r] order[s] else 0)) ≤
      1 + ω * ρ_ε := fun s ↦ by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ s (fun _ ↦ (1 : ℝ))]
    simp only [Finset.mem_univ, ↓reduceIte, add_le_add_iff_left]
    calc ∑ r : Fin order.length, (if s < r then ω * ε order[r] order[s] else 0)
        ≤ ∑ r : Fin order.length, ω * ε order[s] order[r] :=
          Finset.sum_le_sum fun r _ ↦ by
            split_ifs with hsr
            · rw [hε_symm order[r] order[s]]
            · exact mul_nonneg hω_pos.le (hε_nonneg _ _)
      _ = ω * ∑ r : Fin order.length, ε order[s] order[r] := by rw [← Finset.mul_sum]
      _ = ω * ∑ j ∈ Finset.univ.image (fun r : Fin order.length ↦ order[r]), ε order[s] j := by
          rw [Finset.sum_image (fun a _ b _ h ↦ h_inj h)]
      _ ≤ ω * ∑ j : ι, ε order[s] j :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun j _ _ ↦ hε_nonneg _ _)) hω_pos.le
      _ ≤ ω * ρ_ε := mul_le_mul_of_nonneg_left (hε_row _) hω_pos.le
  exact ⟨hM_nonneg, hM_row, hM_col⟩

private lemma sum_ite_eq_add_offdiag {n : ℕ} (r : Fin n) (f : Fin n → ℝ) (a : ℝ) (c : Fin n → ℝ) :
    (∑ s : Fin n, ((if r = s then (1 : ℝ) else 0) + f s) * a * c s) =
      a * c r + ∑ s : Fin n, f s * a * c s := by
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
  simp only [↓reduceIte, one_mul]
  have hrest : ∑ s ∈ Finset.univ.erase r,
      (if r = s then (1 : ℝ) else 0) * a * c s = 0 :=
    Finset.sum_eq_zero fun s hs ↦ by
      have hne : r ≠ s := Ne.symm (Finset.ne_of_mem_erase hs)
      simp only [hne, ↓reduceIte, zero_mul]
  rw [hrest, add_zero]

private lemma schur_step_matrix_bounds {ι : Type*} [Fintype ι]
    {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)]
    {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {R : ∀ i, W i →ₗ[ℝ] V}
    {b : ∀ i, W i →ₗ[ℝ] W i →ₗ[ℝ] ℝ} {P : ∀ i, V →ₗ[ℝ] W i}
    (hP : IsSchwarzProjection a R b P) (ha_symm : ∀ u v, a u v = a v u)
    (hb_symm : ∀ i w₁ w₂, b i w₁ w₂ = b i w₂ w₁) (hb_psd : ∀ i w, 0 ≤ b i w w)
    {order : List ι} (h_nodup : order.Nodup)
    {ω : ℝ} (hω_pos : 0 < ω) (hω : ∀ i (w : W i), a (R i w) (R i w) ≤ ω * b i w w)
    {ε : ι → ι → ℝ} (hε_nonneg : ∀ i j, 0 ≤ ε i j) (hε_symm : ∀ i j, ε i j = ε j i)
    (hε_scs : ∀ i j (w_i : W i) (w_j : W j),
      |a (R i w_i) (R j w_j)| ≤
        ε i j * Real.sqrt (a (R i w_i) (R i w_i)) * Real.sqrt (a (R j w_j) (R j w_j)))
    {ρ_ε : ℝ} (hε_row : ∀ i, ∑ j, ε i j ≤ ρ_ε)
    (u : V) (e : Fin order.length → V)
    (he_def : ∀ r, e r = multiplicativeSchwarzStepError R P order r u) :
    let x : Fin order.length → ℝ := fun r ↦ Real.sqrt (b order[r] (P order[r] u) (P order[r] u))
    let y : Fin order.length → ℝ := fun r ↦
      Real.sqrt (b order[r] (P order[r] (e r)) (P order[r] (e r)))
    let M : Fin order.length → Fin order.length → ℝ := fun r s ↦
      (if r = s then (1 : ℝ) else 0) + (if s < r then ω * ε order[r] order[s] else 0)
    (∀ r s, 0 ≤ M r s) ∧
    (∀ r, ∑ s, M r s ≤ 1 + ω * ρ_ε) ∧
    (∀ s, ∑ r, M r s ≤ 1 + ω * ρ_ε) ∧
    (∀ r : Fin order.length, x r ^ 2 ≤ ∑ s, M r s * x r * y s) := by
  classical
  dsimp only
  obtain ⟨hM_nonneg, hM_row, hM_col⟩ :=
    schur_step_row_col_bounds h_nodup hω_pos hε_nonneg hε_symm hε_row
  refine ⟨hM_nonneg, hM_row, hM_col, fun r ↦ ?_⟩
  have hx_sq : Real.sqrt (b order[r] (P order[r] u) (P order[r] u)) ^ 2 =
      b order[r] (P order[r] u) (P order[r] u) :=
    Real.sq_sqrt (hb_psd _ _)
  conv_lhs => rw [hx_sq, hP.energy_identity order[r] u]
  have htele := sub_multiplicativeSchwarzStepError_eq_sum R P order r.isLt.le u
  let g : Fin order.length → V := fun s ↦ R order[s] (P order[s] (e s))
  have hg_eq : ∀ s : Fin order.length,
      g s = R order[s] (P order[s] (multiplicativeSchwarzStepError R P order s u)) :=
    fun s ↦ congrArg (fun z ↦ R order[s] (P order[s] z)) (he_def s)
  have hu_eq : u = e r + ∑ s : Fin r.val, g ⟨s.val, Nat.lt_trans s.isLt r.isLt⟩ := by
    rw [fin_sum_lt_eq_range_ite g r.val r.isLt.le]
    have hcongr : (∑ s ∈ Finset.range r.val, if hs : s < order.length then g ⟨s, hs⟩ else 0) =
        ∑ s ∈ Finset.range r.val,
          if hs : s < order.length then
            R order[s] (P order[s] (multiplicativeSchwarzStepError R P order s u))
          else 0 := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs with hs
      · exact hg_eq ⟨s, hs⟩
      · rfl
    rw [hcongr, ← htele, he_def r]
    abel
  have hlin : a u (R order[r] (P order[r] u)) =
      b order[r] (P order[r] (e r)) (P order[r] u) +
        ∑ s : Fin r.val, a (g ⟨s.val, Nat.lt_trans s.isLt r.isLt⟩) (R order[r] (P order[r] u)) := by
    have ha_split : a u (R order[r] (P order[r] u)) =
        a (e r + ∑ s : Fin r.val, g ⟨s.val, Nat.lt_trans s.isLt r.isLt⟩) (R order[r]
            (P order[r] u)) :=
      congrArg (fun z ↦ a z (R order[r] (P order[r] u))) hu_eq
    rw [ha_split, map_add, LinearMap.add_apply, hP order[r] (e r) (P order[r] u)]
    congr 1
    rw [map_sum, LinearMap.sum_apply]
  conv_lhs => rw [hlin]
  have hdiag := step_diag_bound P hb_symm hb_psd order[r] (e r) u
  have hoff : ∑ s : Fin r.val, a (g ⟨s.val, Nat.lt_trans s.isLt r.isLt⟩) (R order[r]
      (P order[r] u)) ≤
      ∑ s : Fin order.length,
        (if s < r then ω * ε order[r] order[s] else 0) *
          Real.sqrt (b order[r] (P order[r] u) (P order[r] u)) *
          Real.sqrt (b order[s] (P order[s] (e s)) (P order[s] (e s))) := by
    rw [fin_sum_lt_eq_univ_ite (fun s ↦ a (g s) (R order[r] (P order[r] u))) r.val r.isLt.le]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    by_cases hsr : s < r
    · have hsr' : s.val < r.val := hsr
      simp only [hsr, hsr', ↓reduceIte]
      exact step_offdiag_bound ha_symm hω_pos hω hε_nonneg hε_scs order[r] order[s] (e s) u
    · have hsr' : ¬ s.val < r.val := hsr
      simp only [hsr, hsr', ↓reduceIte, zero_mul, le_refl]
  exact (add_le_add hdiag hoff).trans_eq
    (sum_ite_eq_add_offdiag r (fun s ↦ if s < r then ω * ε order[r] order[s] else 0)
      (Real.sqrt (b order[r] (P order[r] u) (P order[r] u)))
      (fun s ↦ Real.sqrt (b order[s] (P order[s] (e s)) (P order[s] (e s))))).symm

/-- **Toselli–Widlund Theorem 2.9 (Abstract Multiplicative Schwarz Energy Contraction)**:
for a duplicate-free covering sweep `order : List ι`, stable decomposition constant `C0 > 0`,
local stability `0 < ω < 2`, and strengthened Cauchy–Schwarz matrix `ε` with row sums `≤ ρ_ε`,
$$a(E_{\mathrm{mu}} u, E_{\mathrm{mu}} u) \le
  \Bigl(1 - \frac{2 - \omega}{C_0^2 (1 + \omega \rho_\varepsilon)^2}\Bigr) a(u, u).$$ -/
theorem IsSchwarzProjection.multiplicativeSchwarzErrorOp_energy_le
    [Fintype ι]
    (hP : IsSchwarzProjection a R b P) (ha_symm : ∀ u v, a u v = a v u)
    (ha_psd : ∀ u, 0 ≤ a u u) (hb_symm : ∀ i w₁ w₂, b i w₁ w₂ = b i w₂ w₁)
    (hb_psd : ∀ i w, 0 ≤ b i w w)
    {order : List ι} (h_nodup : order.Nodup) (h_cover : ∀ i : ι, i ∈ order)
    {C0 : ℝ} (hC0 : 0 < C0)
    (hstab : ∀ u : V, ∃ u_i : ∀ i, W i,
      u = ∑ i, R i (u_i i) ∧ ∑ i, b i (u_i i) (u_i i) ≤ C0 ^ 2 * a u u)
    {ω : ℝ} (hω_pos : 0 < ω) (hω_lt_two : ω < 2)
    (hω : ∀ i (w : W i), a (R i w) (R i w) ≤ ω * b i w w)
    {ε : ι → ι → ℝ} (hε_nonneg : ∀ i j, 0 ≤ ε i j) (hε_symm : ∀ i j, ε i j = ε j i)
    (hε_scs : ∀ i j (w_i : W i) (w_j : W j),
      |a (R i w_i) (R j w_j)| ≤
        ε i j * Real.sqrt (a (R i w_i) (R i w_i)) * Real.sqrt (a (R j w_j) (R j w_j)))
    {ρ_ε : ℝ} (hρ_nonneg : 0 ≤ ρ_ε) (hε_row : ∀ i, ∑ j, ε i j ≤ ρ_ε)
    (u : V) :
    a (multiplicativeSchwarzErrorOp R P order u) (multiplicativeSchwarzErrorOp R P order u) ≤
      (1 - (2 - ω) / (C0 ^ 2 * (1 + ω * ρ_ε) ^ 2)) * a u u := by
  classical
  obtain ⟨e, he_def⟩ : ∃ e : Fin order.length → V,
      ∀ r, e r = multiplicativeSchwarzStepError R P order r u := ⟨_, fun _ ↦ rfl⟩
  let x : Fin order.length → ℝ := fun r ↦ Real.sqrt (b order[r] (P order[r] u) (P order[r] u))
  let y : Fin order.length → ℝ := fun r ↦
    Real.sqrt (b order[r] (P order[r] (e r)) (P order[r] (e r)))
  let M : Fin order.length → Fin order.length → ℝ := fun r s ↦
    (if r = s then (1 : ℝ) else 0) + (if s < r then ω * ε order[r] order[s] else 0)
  obtain ⟨hM_nonneg, hM_row, hM_col, hxy⟩ :=
    schur_step_matrix_bounds hP ha_symm hb_symm hb_psd h_nodup hω_pos hω hε_nonneg hε_symm
      hε_scs hε_row u e he_def
  have h_inj : Function.Injective (fun r : Fin order.length ↦ order[r]) := fun r s hrs ↦
    Fin.ext ((List.Nodup.getElem_inj_iff h_nodup).mp hrs)
  have hc_nonneg : 0 ≤ 1 + ω * ρ_ε := by linarith [mul_nonneg hω_pos.le hρ_nonneg]
  have hschur := schur_lower_triangular_bound x y M hM_nonneg hc_nonneg hM_row hM_col hxy
  have hx_sum : ∑ r : Fin order.length, x r ^ 2 = ∑ i : ι, b i (P i u) (P i u) := by
    have hxq : ∀ r : Fin order.length, x r ^ 2 = b order[r] (P order[r] u) (P order[r] u) :=
      fun r ↦ Real.sq_sqrt (hb_psd _ _)
    simp_rw [hxq]
    refine Finset.sum_bij (fun (r : Fin order.length) _ ↦ order[r])
      (fun r _ ↦ Finset.mem_univ _)
      (fun r₁ _ r₂ _ h ↦ h_inj h)
      (fun i _ ↦ ?_)
      (fun _ _ ↦ rfl)
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (h_cover i)
    exact ⟨⟨k, hk⟩, Finset.mem_univ _, hget⟩
  have hy_sum : ∑ s : Fin order.length, y s ^ 2 =
      ∑ s : Fin order.length, b order[s] (P order[s] (e s)) (P order[s] (e s)) :=
    Finset.sum_congr rfl fun s _ ↦ Real.sq_sqrt (hb_psd _ _)
  simp_rw [he_def] at hy_sum
  obtain ⟨u_i, hdecomp, hstab_u⟩ := hstab u
  have hlions := hP.inv_sq_mul_energy_le_additiveSchwarzOp ha_symm ha_psd hb_symm hb_psd hC0
    hdecomp hstab_u
  rw [hP.additiveSchwarzOp_energy ha_symm u, ← hx_sum] at hlions
  have hdiss := hP.multiplicativeSchwarzErrorOp_energy_sub_le ha_symm hω order u
  rw [← hy_sum] at hdiss
  have hc_pos : 0 < 1 + ω * ρ_ε := by linarith [mul_nonneg hω_pos.le hρ_nonneg]
  have hdenom_pos : 0 < C0 ^ 2 * (1 + ω * ρ_ε) ^ 2 := by positivity
  have h2w_pos : 0 < 2 - ω := sub_pos.mpr hω_lt_two
  have hchain : (2 - ω) / (C0 ^ 2 * (1 + ω * ρ_ε) ^ 2) * a u u ≤
      (2 - ω) * ∑ s : Fin order.length, y s ^ 2 := by
    calc (2 - ω) / (C0 ^ 2 * (1 + ω * ρ_ε) ^ 2) * a u u
        = ((2 - ω) / (1 + ω * ρ_ε) ^ 2) * (C0⁻¹ ^ 2 * a u u) := by
          rw [div_eq_mul_inv, mul_inv, inv_pow]; ring
      _ ≤ ((2 - ω) / (1 + ω * ρ_ε) ^ 2) * (∑ r : Fin order.length, x r ^ 2) :=
          mul_le_mul_of_nonneg_left hlions (by positivity)
      _ ≤ ((2 - ω) / (1 + ω * ρ_ε) ^ 2) *
            ((1 + ω * ρ_ε) ^ 2 * ∑ s : Fin order.length, y s ^ 2) :=
          mul_le_mul_of_nonneg_left hschur (by positivity)
      _ = (2 - ω) * ∑ s : Fin order.length, y s ^ 2 := by
          have h1w : (1 + ω * ρ_ε) ^ 2 ≠ 0 := by positivity
          field_simp [h1w]
  linarith

/-- The Toselli–Widlund contraction factor `1 - (2 - ω) / (C0 ^ 2 * (1 + ω * ρ_ε) ^ 2)` is
strictly less than `1` whenever `0 < C0`, `ω < 2`, `0 ≤ ω`, and `0 ≤ ρ_ε`. -/
theorem multiplicativeSchwarz_contraction_factor_lt_one
    {C0 ω ρ_ε : ℝ} (hC0 : 0 < C0) (hω_nonneg : 0 ≤ ω) (hω_lt_two : ω < 2) (hρ_nonneg : 0 ≤ ρ_ε) :
    1 - (2 - ω) / (C0 ^ 2 * (1 + ω * ρ_ε) ^ 2) < 1 := by
  have hnum : 0 < 2 - ω := sub_pos.mpr hω_lt_two
  have hc_pos : 0 < 1 + ω * ρ_ε := by linarith [mul_nonneg hω_nonneg hρ_nonneg]
  have hden : 0 < C0 ^ 2 * (1 + ω * ρ_ε) ^ 2 := by positivity
  linarith [div_pos hnum hden]

private abbrev TwoLevelColorSpace {ι : Type u_1} (W : Option ι → Type u_3)
    {nc : ℕ} (color : ι → Fin nc) : Option (Fin nc) → Type (max u_1 u_3)
  | none => ULift.{u_1} (W none)
  | some c => ∀ i : {i : ι // color i = c}, W (some i.val)

private instance {ι : Type u_1} {W : Option ι → Type u_3} [∀ k, AddCommGroup (W k)]
    {nc : ℕ} {color : ι → Fin nc} : ∀ k, AddCommGroup (TwoLevelColorSpace W color k)
  | none => inferInstanceAs (AddCommGroup (ULift.{u_1} (W none)))
  | some _ => inferInstanceAs (AddCommGroup (∀ i : {i : ι // color i = _}, W (some i.val)))

private instance {ι : Type u_1} {W : Option ι → Type u_3}
    [∀ k, AddCommGroup (W k)] [∀ k, Module ℝ (W k)]
    {nc : ℕ} {color : ι → Fin nc} : ∀ k, Module ℝ (TwoLevelColorSpace W color k)
  | none => inferInstanceAs (Module ℝ (ULift.{u_1} (W none)))
  | some _ => inferInstanceAs (Module ℝ (∀ i : {i : ι // color i = _}, W (some i.val)))

/-- **Two-level finite-coloring multiplicative Schwarz contraction** (independent of subdomain
count): given coarse space `none` followed by color-grouped sweeps over `nc`-colored local spaces
`some i` (`P (some j) (R (some i) w) = 0` and `a (R (some i) w_i) (R (some j) w_j) = 0` within each
color), the energy contraction factor is bounded by
`1 - (2 - ω) / (C0 ^ 2 * (1 + ω * (nc + 1)) ^ 2)`. -/
theorem IsSchwarzProjection.multiplicativeSchwarzErrorOp_energy_le_of_twoLevel_coloring
    {ι : Type u_1} [Fintype ι]
    {W : Option ι → Type u_3} [∀ k, AddCommGroup (W k)] [∀ k, Module ℝ (W k)]
    {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {R : ∀ k, W k →ₗ[ℝ] V}
    {b : ∀ k, W k →ₗ[ℝ] W k →ₗ[ℝ] ℝ} {P : ∀ k, V →ₗ[ℝ] W k}
    (hP : IsSchwarzProjection a R b P) (ha_symm : ∀ u v, a u v = a v u)
    (ha_psd : ∀ u, 0 ≤ a u u) (hb_symm : ∀ k w₁ w₂, b k w₁ w₂ = b k w₂ w₁)
    (hb_psd : ∀ k w, 0 ≤ b k w w)
    {C0 : ℝ} (hC0 : 0 < C0)
    (hstab : ∀ u : V, ∃ u_k : ∀ k, W k,
      u = ∑ k, R k (u_k k) ∧ ∑ k, b k (u_k k) (u_k k) ≤ C0 ^ 2 * a u u)
    {ω : ℝ} (hω_pos : 0 < ω) (hω_lt_two : ω < 2)
    (hω : ∀ k (w : W k), a (R k w) (R k w) ≤ ω * b k w w)
    {nc : ℕ} (color : ι → Fin nc)
    (horth : ∀ i j, color i = color j → i ≠ j → ∀ (w_i : W (some i)) (w_j : W (some j)),
      a (R (some i) w_i) (R (some j) w_j) = 0)
    (horth_proj : ∀ i j, color i = color j → i ≠ j → ∀ (w : W (some i)),
      P (some j) (R (some i) w) = 0)
    (colorLists : Fin nc → List ι)
    (h_nodup : ∀ c, (colorLists c).Nodup)
    (h_mem_iff : ∀ c i, i ∈ colorLists c ↔ color i = c)
    (u : V) :
    let order : List (Option ι) :=
      none :: ((List.finRange nc).flatMap fun c ↦ (colorLists c).map Option.some)
    a (multiplicativeSchwarzErrorOp R P order u) (multiplicativeSchwarzErrorOp R P order u) ≤
      (1 - (2 - ω) / (C0 ^ 2 * (1 + ω * ((nc : ℝ) + 1)) ^ 2)) * a u u := by
  classical
  intro order
  let Rcol : ∀ k, TwoLevelColorSpace W color k →ₗ[ℝ] V
    | none => (R none).comp (ULift.moduleEquiv (R := ℝ) (M := W none)).toLinearMap
    | some c =>
        { toFun := fun w ↦ ∑ i : {i : ι // color i = c}, R (some i.val) (w i)
          map_add' := fun w₁ w₂ ↦ by simp [Finset.sum_add_distrib]
          map_smul' := fun r w ↦ by simp [Finset.smul_sum] }
  let bcol : ∀ k, TwoLevelColorSpace W color k →ₗ[ℝ] TwoLevelColorSpace W color k →ₗ[ℝ] ℝ
    | none =>
        { toFun := fun w₁ ↦
            { toFun := fun w₂ ↦ b none w₁.down w₂.down
              map_add' := fun w₂ w₃ ↦ by simp
              map_smul' := fun r w₂ ↦ by simp }
          map_add' := fun w₁ w₂ ↦ by ext w₃; simp
          map_smul' := fun r w₁ ↦ by ext w₃; simp }
    | some c =>
        { toFun := fun w₁ ↦
            { toFun := fun w₂ ↦ ∑ i : {i : ι // color i = c}, b (some i.val) (w₁ i) (w₂ i)
              map_add' := fun w₂ w₃ ↦ by simp [Finset.sum_add_distrib]
              map_smul' := fun r w₂ ↦ by simp [← Finset.mul_sum, smul_eq_mul] }
          map_add' := fun w₁ w₂ ↦ by ext w₃; simp [Finset.sum_add_distrib]
          map_smul' := fun r w₁ ↦ by ext w₃; simp [← Finset.mul_sum, smul_eq_mul] }
  let Pcol : ∀ k, V →ₗ[ℝ] TwoLevelColorSpace W color k
    | none => (ULift.moduleEquiv (R := ℝ) (M := W none)).symm.toLinearMap.comp (P none)
    | some c =>
        { toFun := fun v i ↦ P (some i.val) v
          map_add' := fun v₁ v₂ ↦ by ext i; exact map_add (P (some i.val)) v₁ v₂
          map_smul' := fun r v ↦ by ext i; exact map_smul (P (some i.val)) r v }
  have hPcol : IsSchwarzProjection a Rcol bcol Pcol := by
    intro k v w
    cases k with
    | none => exact hP none v w.down
    | some c =>
        dsimp [Rcol, bcol, Pcol]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ hP (some i.val) v (w i)
  have hbcol_symm : ∀ k w₁ w₂, bcol k w₁ w₂ = bcol k w₂ w₁ := by
    intro k w₁ w₂
    cases k with
    | none => exact hb_symm none w₁.down w₂.down
    | some c =>
        dsimp [bcol]
        exact Finset.sum_congr rfl fun i _ ↦ hb_symm (some i.val) (w₁ i) (w₂ i)
  have hbcol_psd : ∀ k w, 0 ≤ bcol k w w := by
    intro k w
    cases k with
    | none => exact hb_psd none w.down
    | some c =>
        dsimp [bcol]
        exact Finset.sum_nonneg fun i _ ↦ hb_psd (some i.val) (w i)
  have hωcol : ∀ k (w : TwoLevelColorSpace W color k),
      a (Rcol k w) (Rcol k w) ≤ ω * bcol k w w := by
    intro k w
    cases k with
    | none => exact hω none w.down
    | some c =>
        dsimp [Rcol, bcol]
        simp_rw [map_sum, LinearMap.sum_apply]
        have hdiag : ∑ i : {i : ι // color i = c},
              ∑ j : {i : ι // color i = c}, a (R (some j.val) (w j)) (R (some i.val) (w i)) =
            ∑ i : {i : ι // color i = c}, a (R (some i.val) (w i)) (R (some i.val) (w i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          refine Finset.sum_eq_single i (fun j _ hji ↦ ?_)
            (fun hni ↦ (hni (Finset.mem_univ i)).elim)
          exact horth j.val i.val (j.property.trans i.property.symm) (fun h ↦ hji
              (Subtype.ext h)) (w j) (w i)
        rw [hdiag, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ hω (some i.val) (w i)
  have hstab_col : ∀ v : V, ∃ w_k : ∀ k, TwoLevelColorSpace W color k,
      v = ∑ k, Rcol k (w_k k) ∧ ∑ k, bcol k (w_k k) (w_k k) ≤ C0 ^ 2 * a v v := by
    intro v
    obtain ⟨u_k, hdec, hst⟩ := hstab v
    refine ⟨Option.rec (ULift.up (u_k none)) (fun c i ↦ u_k (some i.val)), ?_, ?_⟩
    · rw [Fintype.sum_option] at hdec ⊢
      dsimp [Rcol]
      simp only [ULift.moduleEquiv_apply]
      rw [hdec]
      congr 1
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := color)
        (fun _ _ ↦ Finset.mem_univ _) (fun i ↦ R (some i) (u_k (some i)))]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      exact Finset.sum_subtype (Finset.univ.filter fun i ↦ color i = c)
        (fun i ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i)))
        (fun i ↦ R (some i) (u_k (some i)))
    · rw [Fintype.sum_option] at hst ⊢
      dsimp [bcol]
      refine le_of_eq_of_le ?_ hst
      congr 1
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := color)
        (fun _ _ ↦ Finset.mem_univ _) (fun i ↦ b (some i) (u_k (some i)) (u_k (some i)))]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      refine (Finset.sum_subtype (Finset.univ.filter fun i ↦ color i = c)
        (fun i ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i)))
        (fun i ↦ b (some i) (u_k (some i)) (u_k (some i)))).symm
  have hcollapse : ∀ c : Fin nc,
      multiplicativeSchwarzErrorOp R P ((colorLists c).map Option.some) =
        LinearMap.id - (Rcol (some c)).comp (Pcol (some c)) := by
    intro c
    have hnd : ((colorLists c).map Option.some).Nodup :=
      (h_nodup c).map (Option.some_injective (α := ι))
    rw [multiplicativeSchwarzErrorOp_eq_id_sub_sum_of_orth R P hnd]
    · ext v
      simp only [LinearMap.sub_apply, LinearMap.id_apply, List.map_map, Function.comp_def,
        Rcol, Pcol, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
      congr 1
      have hlist_sum : (((colorLists c).map fun i ↦ (R (some i)).comp (P (some i))).sum) v =
          ∑ i ∈ (colorLists c).toFinset, R (some i) (P (some i) v) := by
        rw [← List.sum_toFinset _ (h_nodup c)]
        simp [LinearMap.sum_apply]
      rw [hlist_sum]
      refine (Finset.sum_bij (s := (Finset.univ : Finset {i : ι // color i = c}))
        (t := (colorLists c).toFinset)
        (fun i _ ↦ i.val)
        (fun i _ ↦ List.mem_toFinset.mpr ((h_mem_iff c i.val).mpr i.property))
        (fun i₁ _ i₂ _ h ↦ Subtype.ext h)
        (fun i hi ↦ ⟨⟨i, (h_mem_iff c i).mp (List.mem_toFinset.mp hi)⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)).symm
    · intro k₁ hk₁ k₂ hk₂ hne w
      rcases List.mem_map.mp hk₁ with ⟨i, hi, rfl⟩
      rcases List.mem_map.mp hk₂ with ⟨j, hj, rfl⟩
      exact horth_proj i j (((h_mem_iff c i).mp hi).trans ((h_mem_iff c j).mp hj).symm)
        (fun h ↦ hne (congrArg Option.some h)) w
  have happend : ∀ (L₁ L₂ : List (Option ι)),
      multiplicativeSchwarzErrorOp R P (L₁ ++ L₂) =
        (multiplicativeSchwarzErrorOp R P L₂).comp (multiplicativeSchwarzErrorOp R P L₁) := by
    intro L₁ L₂
    induction L₁ with
    | nil => simp
    | cons a as ih =>
        simp only [List.cons_append, multiplicativeSchwarzErrorOp_cons, ih, LinearMap.comp_assoc]
  have heq_op : multiplicativeSchwarzErrorOp R P order =
      multiplicativeSchwarzErrorOp Rcol Pcol (none :: (List.finRange nc).map Option.some) := by
    change multiplicativeSchwarzErrorOp R P
      (none :: ((List.finRange nc).flatMap fun c ↦ (colorLists c).map Option.some)) = _
    rw [multiplicativeSchwarzErrorOp_cons, multiplicativeSchwarzErrorOp_cons]
    congr 1
    generalize List.finRange nc = cs
    induction cs with
    | nil => simp
    | cons c cs ih =>
        rw [List.flatMap_cons, happend, hcollapse c, List.map_cons,
          multiplicativeSchwarzErrorOp_cons, ih]
  rw [heq_op]
  let εcol : Option (Fin nc) → Option (Fin nc) → ℝ := fun _ _ ↦ 1
  have hcol_nodup : (none :: (List.finRange nc).map Option.some).Nodup := by
    rw [List.nodup_cons]
    exact ⟨by simp, (List.nodup_finRange nc).map (Option.some_injective (α := Fin nc))⟩
  have hcol_cover : ∀ k : Option (Fin nc), k ∈ none :: (List.finRange nc).map Option.some := by
    intro k
    cases k with
    | none => exact List.mem_cons_self ..
    | some c => exact List.mem_cons_of_mem none (List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩)
  have hrow_col : ∀ k₁ : Option (Fin nc), ∑ k₂ : Option (Fin nc), εcol k₁ k₂ ≤ (nc : ℝ) + 1 := by
    intro k₁
    simp [εcol]
  exact hPcol.multiplicativeSchwarzErrorOp_energy_le ha_symm ha_psd hbcol_symm hbcol_psd
    hcol_nodup hcol_cover hC0 hstab_col hω_pos hω_lt_two hωcol
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ rfl)
    (fun k₁ k₂ w₁ w₂ ↦ by
      simpa only [εcol, one_mul] using
        bilin_cs_sqrt ha_symm ha_psd (Rcol k₁ w₁) (Rcol k₂ w₂))
    (by positivity) hrow_col u

end MultiplicativeSchwarzBounds

/-! ### 3. Concrete Nontrivial Witnesses on `Fin 2` -/

section Witnesses

private def multWitnessR : Fin 2 → (ℝ →ₗ[ℝ] (Fin 2 → ℝ))
  | 0 => { toFun := fun t i ↦ if i = 0 then t else 0
           map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
           map_smul' := fun r a ↦ by ext i; fin_cases i <;> simp }
  | 1 => { toFun := fun t i ↦ if i = 1 then t else 0
           map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
           map_smul' := fun r a ↦ by ext i; fin_cases i <;> simp }

private def multWitnessP : Fin 2 → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ)
  | 0 => { toFun := fun u ↦ u 0
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl }
  | 1 => { toFun := fun u ↦ u 1
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl }

private def multWitnessBilin : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  Matrix.toBilin' (1 : Matrix (Fin 2) (Fin 2) ℝ)

private noncomputable def multWitnessLocalBilin (ω : ℝ) : Fin 2 → (ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) :=
  fun _ ↦ ω⁻¹ • LinearMap.mul ℝ ℝ

/-- **Positive `Fin 2` multiplicative Schwarz contraction witness**: on `ℝ²` with `a(u, u) = ‖u‖₂²`,
orthogonal coordinate subspaces, and over-relaxation `ω = 1 / 2 ∈ (0, 2)`, the projections satisfy
`IsSchwarzProjection` and `E_mu = (1 / 2) • I` contracts energy by `(1 / 4) < 1`. -/
theorem exists_twoLevel_multiplicativeSchwarz_witness_fin_two :
    ∃ (a : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ)
      (R : Fin 2 → (ℝ →ₗ[ℝ] (Fin 2 → ℝ)))
      (b : Fin 2 → (ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ))
      (P : Fin 2 → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ)),
      IsSchwarzProjection a R b P ∧
      (∀ u : Fin 2 → ℝ,
        a (multiplicativeSchwarzErrorOp R P [0, 1] u)
          (multiplicativeSchwarzErrorOp R P [0, 1] u) = (1 / 4 : ℝ) * a u u) := by
  let P' : Fin 2 → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ) := fun i ↦ (1 / 2 : ℝ) • multWitnessP i
  refine ⟨multWitnessBilin, multWitnessR, multWitnessLocalBilin (1 / 2), P', ?_, ?_⟩
  · intro i u w
    fin_cases i <;>
      simp [multWitnessBilin, multWitnessR, multWitnessLocalBilin, multWitnessP, P',
        Matrix.toBilin'_apply', dotProduct] <;> ring
  · intro u
    simp [multWitnessBilin, multWitnessR, multWitnessP, P', multiplicativeSchwarzErrorOp,
      Matrix.toBilin'_apply', dotProduct]
    ring

/-- **Sharpness witness at `ω = 2` on `Fin 2`**: when the local stability threshold `ω < 2` is
violated at `ω = 2` (`b_i(w, w) = (1 / 2) w²`), `E_mu = -I` preserves energy identically
(`a(E_mu u, E_mu u) = a(u, u)`) and fails to contract. -/
theorem exists_not_contraction_multiplicativeSchwarz_fin_two :
    ∃ (a : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ)
      (R : Fin 2 → (ℝ →ₗ[ℝ] (Fin 2 → ℝ)))
      (b : Fin 2 → (ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ))
      (P : Fin 2 → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ)),
      IsSchwarzProjection a R b P ∧
      (∀ i w, a (R i w) (R i w) ≤ 2 * b i w w) ∧
      (∀ u : Fin 2 → ℝ,
        a (multiplicativeSchwarzErrorOp R P [0, 1] u)
          (multiplicativeSchwarzErrorOp R P [0, 1] u) = a u u) := by
  let P' : Fin 2 → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ) := fun i ↦ (2 : ℝ) • multWitnessP i
  refine ⟨multWitnessBilin, multWitnessR, multWitnessLocalBilin 2, P', ?_, ?_, ?_⟩
  · intro i u w
    fin_cases i <;>
      simp [multWitnessBilin, multWitnessR, multWitnessLocalBilin, multWitnessP, P',
        Matrix.toBilin'_apply', dotProduct] <;> ring
  · intro i w
    fin_cases i <;>
      simp [multWitnessBilin, multWitnessR, multWitnessLocalBilin,
        Matrix.toBilin'_apply', dotProduct]
  · intro u
    simp [multWitnessBilin, multWitnessR, multWitnessP, P', multiplicativeSchwarzErrorOp,
      Matrix.toBilin'_apply', dotProduct]
    ring

end Witnesses

end Matrix
