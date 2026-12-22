module

public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative

/-!
# Ceiling-Order Caputo Fractional Derivative and Power Rules

Develops the unified ceiling-order left-sided Caputo fractional derivative
${}^C D_{a^+}^\gamma f$ on real normed vector spaces, splicing in the classical $n$-th derivative
at integer orders $\gamma = n \in \mathbb{N}$ and `caputoDerivOrder ⌈γ⌉₊ γ a f` otherwise, together
with its specialization, zero/negation/scalar/constant/locality/linearity API and power rules for
orders $\beta \in (0, 1]$ and $\alpha \in (1, 2]$ (as well as the basepoint-$0$ Riemann–Liouville
power rule including $x = 0$).

## Main declarations

- `MeasureTheory.caputoDerivCeil`, `MeasureTheory.caputoDerivCeil_def`,
  `MeasureTheory.caputoDerivCeil_natCast`, `MeasureTheory.caputoDerivCeil_one`,
  `MeasureTheory.caputoDerivCeil_two`, `MeasureTheory.caputoDerivCeil_eq_caputoDerivOrder`,
  `MeasureTheory.caputoDerivCeil_eq_caputoDeriv`, `MeasureTheory.caputoDerivCeil_zero_fun`,
  `MeasureTheory.caputoDerivCeil_neg`, `MeasureTheory.caputoDerivCeil_const_smul`,
  `MeasureTheory.caputoDerivCeil_const`, `MeasureTheory.caputoDerivCeil_congr`,
  `MeasureTheory.caputoDerivCeil_add`, `MeasureTheory.caputoDerivCeil_finset_sum`,
  `MeasureTheory.caputoDerivCeil_add_of_contDiffOn`,
  `MeasureTheory.caputoDerivCeil_finset_sum_of_contDiffOn`:
  unified ceiling-order Caputo derivative and its algebraic, locality, and linearity API.
- `MeasureTheory.riemannLiouvilleIntegral_rpow_zero`,
  `MeasureTheory.caputoDerivCeil_sub_id`, `MeasureTheory.caputoDerivCeil_id`,
  `MeasureTheory.caputoDerivCeil_sub_rpow`, `MeasureTheory.caputoDerivCeil_sub_rpow_order_two`:
  power rules for Riemann–Liouville integrals at basepoint $0$ and ceiling-order Caputo
  derivatives of orders $\beta \in (0, 1]$ and $\alpha \in (1, 2]$.

## References

* Narendra Kumar, Lok Nath Kannaujiya, Amit K. Verma, *Uniform Haar Wavelet Solutions for
  Fractional Regular $\beta$-Singular BVPs Modeling Human Head Heat Conduction under Febrifuge
  Effects*, arXiv:2408.10212 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace MeasureTheory

/-! ### Unified Ceiling-Order Caputo Fractional Derivative -/

section CaputoCeil

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Unified ceiling-order left-sided Caputo fractional derivative of order $\gamma \in \mathbb{R}$
anchored at $a \in \mathbb{R}$: equals the classical $\lceil \gamma \rceil_+$-th derivative at
natural-number orders $\gamma = \lceil \gamma \rceil_+$ and
`caputoDerivOrder ⌈γ⌉₊ γ a f x` otherwise. -/
noncomputable def caputoDerivCeil (γ a : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  if γ = (Nat.ceil γ : ℝ) then iteratedDeriv (Nat.ceil γ) f x
  else caputoDerivOrder (Nat.ceil γ) γ a f x

/-- Definitional unfolding of `MeasureTheory.caputoDerivCeil`. -/
lemma caputoDerivCeil_def (γ a : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoDerivCeil γ a f x =
      if γ = (Nat.ceil γ : ℝ) then iteratedDeriv (Nat.ceil γ) f x
      else caputoDerivOrder (Nat.ceil γ) γ a f x := by
  rw [caputoDerivCeil]

/-- At natural-number orders $\gamma = n \in \mathbb{N}$, `caputoDerivCeil` reduces to
`iteratedDeriv n f x`. -/
@[simp, grind =] theorem caputoDerivCeil_natCast (n : ℕ) (a : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoDerivCeil (n : ℝ) a f x = iteratedDeriv n f x := by
  simp [caputoDerivCeil_def]

/-- At order $\gamma = 1$, `caputoDerivCeil` reduces to `deriv f x`. -/
@[simp, grind =] theorem caputoDerivCeil_one (a : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoDerivCeil 1 a f x = deriv f x := by
  simpa only [Nat.cast_one, iteratedDeriv_one] using caputoDerivCeil_natCast 1 a f x

/-- At order $\gamma = 2$, `caputoDerivCeil` reduces to `iteratedDeriv 2 f x`. -/
@[simp, grind =] theorem caputoDerivCeil_two (a : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoDerivCeil 2 a f x = iteratedDeriv 2 f x := by
  simpa only [Nat.cast_ofNat] using caputoDerivCeil_natCast 2 a f x

private lemma ceil_eq_of_mem_Ioo {n : ℕ} {γ : ℝ} (hlo : (n : ℝ) - 1 < γ) (hhi : γ < n) :
    Nat.ceil γ = n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact Nat.ceil_eq_zero.mpr (by simpa using hhi.le)
  · rw [Nat.ceil_eq_iff hn.ne', Nat.cast_sub hn, Nat.cast_one]
    exact ⟨hlo, hhi.le⟩

/-- For non-integer order $\gamma \in (n - 1, n)$, `caputoDerivCeil` equals
`caputoDerivOrder n γ a f x`. -/
theorem caputoDerivCeil_eq_caputoDerivOrder {n : ℕ} {γ a : ℝ} {f : ℝ → E} {x : ℝ}
    (hlo : (n : ℝ) - 1 < γ) (hhi : γ < n) :
    caputoDerivCeil γ a f x = caputoDerivOrder n γ a f x := by
  rw [caputoDerivCeil_def, ceil_eq_of_mem_Ioo hlo hhi, ite_eq_right hhi.ne]

/-- For $0 < \gamma < 1$, `caputoDerivCeil` equals `caputoDeriv γ a f x`. -/
theorem caputoDerivCeil_eq_caputoDeriv {γ a : ℝ} {f : ℝ → E} {x : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    caputoDerivCeil γ a f x = caputoDeriv γ a f x := by
  rw [caputoDerivCeil_eq_caputoDerivOrder (n := 1) (by simpa using hγ0) (by simpa using hγ1),
    caputoDerivOrder_one]

/-- `caputoDerivCeil` maps the zero function to `0`. -/
@[simp, grind =] theorem caputoDerivCeil_zero_fun (γ a x : ℝ) :
    caputoDerivCeil γ a (0 : ℝ → E) x = 0 := by
  rw [caputoDerivCeil_def]
  split_ifs
  · exact iteratedDeriv_const_zero
  · exact caputoDerivOrder_zero ..

/-- `caputoDerivCeil` commutes with negation. -/
@[simp, grind =] theorem caputoDerivCeil_neg (γ a : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoDerivCeil γ a (-f) x = -caputoDerivCeil γ a f x := by
  rw [caputoDerivCeil_def, caputoDerivCeil_def]
  split_ifs
  · exact iteratedDeriv_neg _ f x
  · exact caputoDerivOrder_neg ..

/-- `caputoDerivCeil` commutes with real scalar multiplication. -/
@[simp, grind =] theorem caputoDerivCeil_const_smul (γ a c : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoDerivCeil γ a (c • f) x = c • caputoDerivCeil γ a f x := by
  rw [caputoDerivCeil_def, caputoDerivCeil_def]
  split_ifs
  · exact iteratedDeriv_const_smul_field c f
  · exact caputoDerivOrder_const_smul ..

/-- For $\gamma > 0$, `caputoDerivCeil` annihilates constant functions. -/
theorem caputoDerivCeil_const {γ : ℝ} (hγ : 0 < γ) (a : ℝ) (c : E) (x : ℝ) :
    caputoDerivCeil γ a (fun _ ↦ c) x = 0 := by
  have hm : 1 ≤ Nat.ceil γ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hγ).ne'
  rw [caputoDerivCeil_def]
  split_ifs
  · rw [iteratedDeriv_const, ite_eq_right (by omega)]
  · exact caputoDerivOrder_const hm γ a c x

/-- Locality of `caputoDerivCeil` on `Set.Ioo a b` for $x \in (a, b)$. -/
theorem caputoDerivCeil_congr {γ a b x : ℝ} {f g : ℝ → E}
    (hx : x ∈ Ioo a b) (h : EqOn f g (Ioo a b)) :
    caputoDerivCeil γ a f x = caputoDerivCeil γ a g x := by
  rw [caputoDerivCeil_def, caputoDerivCeil_def]
  split_ifs
  · exact h.iteratedDeriv_of_isOpen isOpen_Ioo (Nat.ceil γ) hx
  · exact caputoDerivOrder_congr (h.mono (Ioo_subset_Ioo_right hx.2.le))

/-- Additivity of `caputoDerivCeil` under branch-matched regularity and integrability hypotheses:
`ContDiffAt ℝ (Nat.ceil γ)` at `x` when `γ = Nat.ceil γ`, and `ContDiffAt ℝ (Nat.ceil γ)` on
`Ioo a x` together with `RiemannLiouvilleIntegrable` of the `Nat.ceil γ`-th derivatives when
`γ ≠ Nat.ceil γ`. -/
theorem caputoDerivCeil_add {γ a x : ℝ} {f g : ℝ → E}
    (h_int : γ = (Nat.ceil γ : ℝ) →
      ContDiffAt ℝ (Nat.ceil γ) f x ∧ ContDiffAt ℝ (Nat.ceil γ) g x)
    (h_frac : γ ≠ (Nat.ceil γ : ℝ) →
      (∀ t ∈ Ioo a x, ContDiffAt ℝ (Nat.ceil γ) f t ∧ ContDiffAt ℝ (Nat.ceil γ) g t) ∧
      RiemannLiouvilleIntegrable ((Nat.ceil γ : ℝ) - γ) a (iteratedDeriv (Nat.ceil γ) f) x ∧
      RiemannLiouvilleIntegrable ((Nat.ceil γ : ℝ) - γ) a (iteratedDeriv (Nat.ceil γ) g) x) :
    caputoDerivCeil γ a (f + g) x =
      caputoDerivCeil γ a f x + caputoDerivCeil γ a g x := by
  rw [caputoDerivCeil_def, caputoDerivCeil_def, caputoDerivCeil_def]
  split_ifs with h
  · obtain ⟨hf, hg⟩ := h_int h
    exact iteratedDeriv_add hf hg
  · obtain ⟨hcd, hf_int, hg_int⟩ := h_frac h
    rw [caputoDerivOrder_def, caputoDerivOrder_def, caputoDerivOrder_def,
      ← riemannLiouvilleIntegral_add hf_int hg_int]
    refine riemannLiouvilleIntegral_congr fun t ht ↦ ?_
    exact iteratedDeriv_add (hcd t ht).1 (hcd t ht).2

/-- Finite-sum linearity of `caputoDerivCeil` under branch-matched regularity and integrability
hypotheses for each summand. -/
theorem caputoDerivCeil_finset_sum {ι : Type*} (s : Finset ι) {γ a x : ℝ} {f : ι → ℝ → E}
    (h_int : γ = (Nat.ceil γ : ℝ) → ∀ i ∈ s, ContDiffAt ℝ (Nat.ceil γ) (f i) x)
    (h_frac : γ ≠ (Nat.ceil γ : ℝ) →
      (∀ i ∈ s, ∀ t ∈ Ioo a x, ContDiffAt ℝ (Nat.ceil γ) (f i) t) ∧
      (∀ i ∈ s, RiemannLiouvilleIntegrable ((Nat.ceil γ : ℝ) - γ) a
        (iteratedDeriv (Nat.ceil γ) (f i)) x)) :
    caputoDerivCeil γ a (fun t ↦ ∑ i ∈ s, f i t) x =
      ∑ i ∈ s, caputoDerivCeil γ a (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact caputoDerivCeil_zero_fun γ a x
  | insert i s hi ih =>
    have hfun : (fun t ↦ ∑ j ∈ insert i s, f j t) = f i + fun t ↦ ∑ j ∈ s, f j t :=
      funext fun t ↦ by simp [Finset.sum_insert hi]
    rw [hfun, Finset.sum_insert hi]
    have h_int_s : γ = (Nat.ceil γ : ℝ) → ∀ j ∈ s, ContDiffAt ℝ (Nat.ceil γ) (f j) x :=
      fun h j hj ↦ h_int h j (Finset.mem_insert_of_mem hj)
    have h_frac_s : γ ≠ (Nat.ceil γ : ℝ) →
        (∀ j ∈ s, ∀ t ∈ Ioo a x, ContDiffAt ℝ (Nat.ceil γ) (f j) t) ∧
        (∀ j ∈ s, RiemannLiouvilleIntegrable ((Nat.ceil γ : ℝ) - γ) a
          (iteratedDeriv (Nat.ceil γ) (f j)) x) := fun h ↦
      ⟨fun j hj t ht ↦ (h_frac h).1 j (Finset.mem_insert_of_mem hj) t ht,
        fun j hj ↦ (h_frac h).2 j (Finset.mem_insert_of_mem hj)⟩
    rw [caputoDerivCeil_add, ih h_int_s h_frac_s]
    · intro h
      exact ⟨h_int h i (Finset.mem_insert_self i s), ContDiffAt.sum (h_int_s h)⟩
    · intro h
      have hcd_s : ∀ t ∈ Ioo a x,
          ContDiffAt ℝ (Nat.ceil γ) (fun u ↦ ∑ j ∈ s, f j u) t :=
        fun t ht ↦ ContDiffAt.sum fun j hj ↦ (h_frac_s h).1 j hj t ht
      have hint_s : RiemannLiouvilleIntegrable ((Nat.ceil γ : ℝ) - γ) a
          (iteratedDeriv (Nat.ceil γ) (fun u ↦ ∑ j ∈ s, f j u)) x := by
        have hsum_int : ∀ (t_set : Finset ι),
            (∀ j ∈ t_set, RiemannLiouvilleIntegrable ((Nat.ceil γ : ℝ) - γ) a
              (iteratedDeriv (Nat.ceil γ) (f j)) x) →
            RiemannLiouvilleIntegrable ((Nat.ceil γ : ℝ) - γ) a
              (fun t ↦ ∑ j ∈ t_set, iteratedDeriv (Nat.ceil γ) (f j) t) x := by
          intro t_set
          induction t_set using Finset.induction_on with
          | empty =>
            intro _
            simp only [Finset.sum_empty]
            exact riemannLiouvilleIntegrable_zero _ _ _
          | insert k s' hk ih' =>
            intro hmem
            have hk_int := hmem k (Finset.mem_insert_self k s')
            have hs'_int := ih' fun j hj ↦ hmem j (Finset.mem_insert_of_mem hj)
            rw [show (fun t ↦ ∑ j ∈ insert k s', iteratedDeriv (Nat.ceil γ) (f j) t) =
                iteratedDeriv (Nat.ceil γ) (f k) +
                  fun t ↦ ∑ j ∈ s', iteratedDeriv (Nat.ceil γ) (f j) t from
              funext fun t ↦ by simp [Finset.sum_insert hk]]
            exact hk_int.add hs'_int
        have hsum_s := hsum_int s (h_frac_s h).2
        rw [riemannLiouvilleIntegrable_iff] at hsum_s ⊢
        refine hsum_s.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
        dsimp only
        rw [iteratedDeriv_fun_sum fun j hj ↦ (h_frac_s h).1 j hj t ht]
      exact ⟨fun t ht ↦ ⟨(h_frac h).1 i (Finset.mem_insert_self i s) t ht, hcd_s t ht⟩,
        (h_frac h).2 i (Finset.mem_insert_self i s), hint_s⟩

private lemma riemannLiouvilleIntegrable_iteratedDeriv_of_contDiffOn {γ a b x : ℝ} {f : ℝ → E}
    (hγ_ne : γ ≠ (Nat.ceil γ : ℝ)) (hf : ContDiffOn ℝ (Nat.ceil γ) f (Icc a b))
    (hx : x ∈ Ioo a b) :
    RiemannLiouvilleIntegrable ((Nat.ceil γ : ℝ) - γ) a (iteratedDeriv (Nat.ceil γ) f) x := by
  have hab : a < b := hx.1.trans hx.2
  have hpos : 0 < (Nat.ceil γ : ℝ) - γ := sub_pos.mpr (lt_of_le_of_ne (Nat.le_ceil γ) hγ_ne)
  have hcont : ContinuousOn (iteratedDerivWithin (Nat.ceil γ) f (Icc a b)) (Icc a x) :=
    (hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)).mono
      (Icc_subset_Icc_right hx.2.le)
  have hint := ContinuousOn.riemannLiouvilleIntegrable hpos hcont
  rw [riemannLiouvilleIntegrable_iff] at hint ⊢
  refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
  dsimp only
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
    (hf.contDiffAt (Icc_mem_nhds ht.1 (ht.2.trans hx.2))) ⟨ht.1.le, ht.2.le.trans hx.2.le⟩]

/-- Additivity of `caputoDerivCeil` on $(a, b)$ for functions $C^{\lceil \gamma \rceil_+}$ on
$[a, b]$. -/
theorem caputoDerivCeil_add_of_contDiffOn {γ a b x : ℝ} {f g : ℝ → E}
    (hf : ContDiffOn ℝ (Nat.ceil γ) f (Icc a b)) (hg : ContDiffOn ℝ (Nat.ceil γ) g (Icc a b))
    (hx : x ∈ Ioo a b) :
    caputoDerivCeil γ a (f + g) x =
      caputoDerivCeil γ a f x + caputoDerivCeil γ a g x :=
  caputoDerivCeil_add
    (fun _ ↦ ⟨hf.contDiffAt (Icc_mem_nhds hx.1 hx.2), hg.contDiffAt (Icc_mem_nhds hx.1 hx.2)⟩)
    (fun hne ↦ ⟨fun _ ht ↦
      ⟨hf.contDiffAt (Icc_mem_nhds ht.1 (ht.2.trans hx.2)),
        hg.contDiffAt (Icc_mem_nhds ht.1 (ht.2.trans hx.2))⟩,
      riemannLiouvilleIntegrable_iteratedDeriv_of_contDiffOn hne hf hx,
      riemannLiouvilleIntegrable_iteratedDeriv_of_contDiffOn hne hg hx⟩)

/-- Finite-sum linearity of `caputoDerivCeil` on $(a, b)$ for functions
$C^{\lceil \gamma \rceil_+}$ on $[a, b]$. -/
theorem caputoDerivCeil_finset_sum_of_contDiffOn {ι : Type*} (s : Finset ι) {γ a b x : ℝ}
    {f : ι → ℝ → E} (hf : ∀ i ∈ s, ContDiffOn ℝ (Nat.ceil γ) (f i) (Icc a b))
    (hx : x ∈ Ioo a b) :
    caputoDerivCeil γ a (fun t ↦ ∑ i ∈ s, f i t) x =
      ∑ i ∈ s, caputoDerivCeil γ a (f i) x :=
  caputoDerivCeil_finset_sum s
    (fun _ i hi ↦ (hf i hi).contDiffAt (Icc_mem_nhds hx.1 hx.2))
    (fun hne ↦ ⟨fun i hi _ ht ↦ (hf i hi).contDiffAt (Icc_mem_nhds ht.1 (ht.2.trans hx.2)),
      fun i hi ↦ riemannLiouvilleIntegrable_iteratedDeriv_of_contDiffOn hne (hf i hi) hx⟩)

end CaputoCeil

/-! ### Power Rules for Riemann–Liouville Integrals and Ceiling-Order Caputo Derivatives -/

section PowerRules

/-- Power rule for the left-sided Riemann–Liouville fractional integral anchored at $0$, including
the endpoint $x = 0$: for $\gamma > 0$, $\nu > -1$, $x \ge 0$, and $\gamma + \nu > 0$,
$(I_{0^+}^\gamma (t \mapsto t^\nu))(x) =
\frac{\Gamma(\nu + 1)}{\Gamma(\nu + \gamma + 1)} x^{\gamma + \nu}$. -/
theorem riemannLiouvilleIntegral_rpow_zero {γ ν x : ℝ}
    (hγ : 0 < γ) (hν : -1 < ν) (hx : 0 ≤ x) (hγν : 0 < γ + ν) :
    riemannLiouvilleIntegral γ 0 (fun t : ℝ ↦ t ^ ν) x =
      Real.Gamma (ν + 1) / Real.Gamma (ν + γ + 1) * x ^ (γ + ν) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [Real.zero_rpow hγν.ne']
  · simpa only [sub_zero, add_comm γ ν] using
      riemannLiouvilleIntegral_sub_rpow (a := 0) hγ hν hx_pos

/-- Ceiling-order Caputo derivative of $t \mapsto t - a$ for $0 < \beta \le 1$ and $a < x$:
$({}^C D_{a^+}^\beta (t \mapsto t - a))(x) =
\frac{\Gamma(2)}{\Gamma(2 - \beta)} (x - a)^{1 - \beta}$. -/
theorem caputoDerivCeil_sub_id {β a x : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hax : a < x) :
    caputoDerivCeil β a (fun t : ℝ ↦ t - a) x =
      Real.Gamma 2 / Real.Gamma (2 - β) * (x - a) ^ (1 - β) := by
  rcases eq_or_lt_of_le hβ1 with rfl | hβ_lt
  · rw [caputoDerivCeil_one, ((hasDerivAt_id' x).sub_const a).deriv,
      show (2 : ℝ) - 1 = 1 by norm_num, sub_self, Real.rpow_zero, mul_one,
      show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
    norm_num
  · rw [caputoDerivCeil_eq_caputoDeriv hβ0 hβ_lt, caputoDeriv_def]
    have hderiv : deriv (fun t : ℝ ↦ t - a) = fun _ ↦ (1 : ℝ) :=
      funext fun t ↦ ((hasDerivAt_id' t).sub_const a).deriv
    rw [hderiv, riemannLiouvilleIntegral_const (sub_pos.mpr hβ_lt) hax.le (1 : ℝ),
      show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
      mul_one, show (1 : ℝ) - β + 1 = 1 + 1 - β by ring, smul_eq_mul, mul_one, one_div,
      div_eq_inv_mul]

/-- Ceiling-order Caputo derivative of the identity function anchored at $0$ for $0 < \beta \le 1$
and $x > 0$:
$({}^C D_{0^+}^\beta \mathrm{id})(x) = \frac{\Gamma(2)}{\Gamma(2 - \beta)} x^{1 - \beta}$. -/
theorem caputoDerivCeil_id {β x : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hx : 0 < x) :
    caputoDerivCeil β 0 (fun t : ℝ ↦ t) x =
      Real.Gamma 2 / Real.Gamma (2 - β) * x ^ (1 - β) := by
  simpa only [sub_zero] using caputoDerivCeil_sub_id (a := 0) hβ0 hβ1 hx

/-- Power rule for `caputoDerivCeil` of order $0 < \beta \le 1$: for $\nu \ge 1$ and $a < x$,
$({}^C D_{a^+}^\beta (t \mapsto (t - a)^\nu))(x) =
\frac{\Gamma(\nu + 1)}{\Gamma(\nu + 1 - \beta)} (x - a)^{\nu - \beta}$. -/
theorem caputoDerivCeil_sub_rpow {β ν a x : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hν : 1 ≤ ν) (hax : a < x) :
    caputoDerivCeil β a (fun t : ℝ ↦ (t - a) ^ ν) x =
      Real.Gamma (ν + 1) / Real.Gamma (ν + 1 - β) * (x - a) ^ (ν - β) := by
  rcases eq_or_lt_of_le hβ1 with rfl | hβ_lt
  · rw [caputoDerivCeil_one]
    have hd : HasDerivAt (fun t : ℝ ↦ (t - a) ^ ν) (1 * ν * (x - a) ^ (ν - 1)) x :=
      ((hasDerivAt_id' x).sub_const a).rpow_const (p := ν) (Or.inl (sub_pos.mpr hax).ne')
    have hν0 : (0 : ℝ) < ν := by linarith
    rw [hd.deriv, one_mul, add_sub_cancel_right, Real.Gamma_add_one hν0.ne',
      mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hν0).ne']
  · rw [caputoDerivCeil_eq_caputoDeriv hβ0 hβ_lt]
    exact caputoDeriv_sub_rpow hβ_lt (by linarith) hax

/-- Power rule for `caputoDerivCeil` of order $1 < \alpha \le 2$: for $\nu \ge 2$ and $a < x$,
$({}^C D_{a^+}^\alpha (t \mapsto (t - a)^\nu))(x) =
\frac{\Gamma(\nu + 1)}{\Gamma(\nu + 1 - \alpha)} (x - a)^{\nu - \alpha}$. -/
theorem caputoDerivCeil_sub_rpow_order_two {α ν a x : ℝ}
    (hα1 : 1 < α) (hα2 : α ≤ 2) (hν : 2 ≤ ν) (hax : a < x) :
    caputoDerivCeil α a (fun t : ℝ ↦ (t - a) ^ ν) x =
      Real.Gamma (ν + 1) / Real.Gamma (ν + 1 - α) * (x - a) ^ (ν - α) := by
  have hν0 : (0 : ℝ) < ν := by linarith
  have hν1 : (0 : ℝ) < ν - 1 := by linarith
  have hGν1 : Real.Gamma (ν + 1) = ν * (ν - 1) * Real.Gamma (ν - 1) := by
    have hGν : Real.Gamma ν = (ν - 1) * Real.Gamma (ν - 1) := by
      simpa [sub_add_cancel] using Real.Gamma_add_one hν1.ne'
    rw [Real.Gamma_add_one hν0.ne', hGν]
    ring
  rcases eq_or_lt_of_le hα2 with rfl | hα_lt
  · rw [caputoDerivCeil_two, iteratedDeriv_sub_rpow 2 ν hax, Finset.prod_range_succ,
      Finset.prod_range_one, Nat.cast_zero, Nat.cast_one, sub_zero, Nat.cast_ofNat,
      show ν + 1 - 2 = ν - 1 by ring, hGν1,
      mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hν1).ne']
  · rw [caputoDerivCeil_eq_caputoDerivOrder (n := 2) (by norm_num; linarith)
        (by norm_num; linarith), caputoDerivOrder_def, Nat.cast_ofNat]
    have hcongr : riemannLiouvilleIntegral (2 - α) a
          (iteratedDeriv 2 fun t : ℝ ↦ (t - a) ^ ν) x =
        riemannLiouvilleIntegral (2 - α) a
          ((ν * (ν - 1)) • fun t : ℝ ↦ (t - a) ^ (ν - 2)) x := by
      refine riemannLiouvilleIntegral_congr fun t ht ↦ ?_
      rw [iteratedDeriv_sub_rpow 2 ν ht.1, Finset.prod_range_succ, Finset.prod_range_one,
        Nat.cast_zero, Nat.cast_one, sub_zero, Nat.cast_ofNat, Pi.smul_apply, smul_eq_mul]
    rw [hcongr, riemannLiouvilleIntegral_const_smul, smul_eq_mul,
      riemannLiouvilleIntegral_sub_rpow (sub_pos.mpr hα_lt) (by linarith) hax,
      show ν - 2 + 1 = ν - 1 by ring, show 2 - α + (ν - 2) + 1 = ν + 1 - α by ring,
      show 2 - α + (ν - 2) = ν - α by ring, ← mul_assoc, ← mul_div_assoc, ← hGν1]

end PowerRules

end MeasureTheory
