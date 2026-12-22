module

public import PaperLib.Analysis.SpecialFunctions.HilferFractional.PsiHilferDerivative

/-!
# Higher-Order $\psi$-Hilfer Fractional Fundamental Theorem of Calculus

Establishes the higher-order fractional Fundamental Theorem of Calculus for the $\psi$-Hilfer
fractional derivative $\mathcal{D}_{a^+}^{\mu, \nu; \psi, n}$ on $\psi$-weighted continuous spaces
$C_{\eta; \psi}([a, b]; E)$ over general real Banach spaces $E$ under standard Lean axioms,
expanding $(I_{a^+}^{\mu; \psi}(\mathcal{D}_{a^+}^{\mu, \nu; \psi, n} f))(x)$ in terms of $f(x)$
and the $n$ singular boundary projectors $(\psi(x) - \psi(a))^{\xi_n(\mu, \nu) - k} /
\Gamma(\xi_n(\mu, \nu) - k + 1)$, together with explicit second-order ($n = 2$), smooth-$C^n$, and
$\psi$-Caputo ($\nu = 1$) Taylor specializations.

## Main declarations

- `PsiHilfer.riemannLiouvilleIntegral_one_eq_sub_of_hasDeriv_on_Ioo_of_tendsto`:
  weighted first-order Fundamental Theorem of Calculus on $(A, B)$ with right-hand limit at $A^+$.
- `PsiHilfer.psiRiemannLiouvilleIntegral_psiHilferDerivOrder`:
  general-$n$ $\psi$-Hilfer fractional Fundamental Theorem of Calculus on $(a, b]$.
- `PsiHilfer.psiRiemannLiouvilleIntegral_psiHilferDerivOrder_two`:
  explicit second-order ($n = 2$) expansion with singular exponents $\xi - 1$ and $\xi - 2$.
- `PsiHilfer.psiRiemannLiouvilleIntegral_psiHilferDerivOrder_of_contDiffOn`:
  smooth $C^n$ specialization when $u \circ \psi_{[a, b]}^{-1} \in C^n([\psi(a), \psi(b)]; E)$.
- `PsiHilfer.psiRiemannLiouvilleIntegral_psiHilferDerivOrder_one_right_of_contDiffOn`:
  $\psi$-Caputo ($\nu = 1$) fractional Taylor formula.
- `PsiHilfer.exists_psiRiemannLiouvilleIntegral_psiHilferDerivOrder_ne_self`:
  non-vacuity witness showing non-vanishing singular boundary terms.

## References

* Ashwini D. Mali, Kishor D. Kucche, *Nonlocal Boundary Value Problem for Generalized Hilfer
  Implicit Fractional Differential Equations*, arXiv:2001.08479 (2020) (source licensed under CC
  BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology Interval

namespace PsiHilfer

section NormedHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma sum_Icc_one_sub_eq_sum_range {n : ℕ} (A s : ℝ) (c : ℕ → E) :
    (∑ k ∈ Finset.Icc 1 n,
        ((s - A) ^ ((n : ℝ) - (k : ℝ)) / Real.Gamma ((n : ℝ) - (k : ℝ) + 1)) • c (n - k)) =
      ∑ j ∈ Finset.range n, ((s - A) ^ j / (j.factorial : ℝ)) • c j := by
  refine Finset.sum_bij (fun k _ ↦ n - k) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
    (fun j hj ↦ ?_) (fun k hk ↦ ?_)
  · rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
  · rw [Finset.mem_Icc] at hk₁ hk₂; omega
  · rw [Finset.mem_range] at hj
    exact ⟨n - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · rw [Finset.mem_Icc] at hk
    rw [← Nat.cast_sub hk.2, Real.rpow_natCast, Real.Gamma_nat_eq_factorial]

private lemma memWeightedContinuousOn_finset_sum {ι : Type*} (S : Finset ι) {γ A B : ℝ}
    {g : ι → ℝ → E} (hg : ∀ i ∈ S, MemWeightedContinuousOn γ A B (g i)) :
    MemWeightedContinuousOn γ A B (fun w ↦ ∑ i ∈ S, g i w) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact MemWeightedContinuousOn.zero_fun γ A B
  | @insert m T hm ih =>
    simp only [Finset.sum_insert hm]
    exact (hg m (Finset.mem_insert_self m T)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma mem_Ioo_psi_of_mem_Ioo {a b t : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsPsiScaleOn a b ψ) (ht : t ∈ Ioo a b) : ψ t ∈ Ioo (ψ a) (ψ b) := by
  have hab : a ≤ b := (ht.1.trans ht.2).le
  have hmono := hψ.strictMonoOn hab
  exact ⟨hmono (left_mem_Icc.mpr hab) (Ioo_subset_Icc_self ht) ht.1,
    hmono (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr hab) ht.2⟩

private lemma mem_Ioc_psi_of_mem_Ioc {a b t : ℝ} {ψ : ℝ → ℝ}
    (hab : a < b) (hψ : IsPsiScaleOn a b ψ) (ht : t ∈ Ioc a b) : ψ t ∈ Ioc (ψ a) (ψ b) := by
  have hmono := hψ.strictMonoOn hab.le
  refine ⟨hmono (left_mem_Icc.mpr hab.le) (Ioc_subset_Icc_self ht) ht.1, ?_⟩
  rcases ht.2.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (hmono (Ioc_subset_Icc_self ht) (right_mem_Icc.mpr hab.le) hlt).le

private lemma unitalRiemannLiouvilleIntegral_congr_on_Ioo {α A B w : ℝ} {F G : ℝ → E}
    (hw : w ∈ Ioo A B) (h : EqOn F G (Ioo A B)) :
    unitalRiemannLiouvilleIntegral α A F w = unitalRiemannLiouvilleIntegral α A G w := by
  rw [unitalRiemannLiouvilleIntegral_def, unitalRiemannLiouvilleIntegral_def]
  split_ifs
  · exact h hw
  · exact riemannLiouvilleIntegral_congr fun s hs ↦ h ⟨hs.1, hs.2.trans hw.2⟩

private lemma riemannLiouvilleIntegral_finset_sum {ι : Type*} (S : Finset ι) {α γ A B s : ℝ}
    {g : ι → ℝ → E} (hα : 0 < α) (hγ : γ < 1)
    (hg : ∀ i ∈ S, MemWeightedContinuousOn γ A B (g i)) (hs : s ∈ Icc A B) :
    riemannLiouvilleIntegral α A (fun w ↦ ∑ i ∈ S, g i w) s =
      ∑ i ∈ S, riemannLiouvilleIntegral α A (g i) s := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact riemannLiouvilleIntegral_zero α A s
  | @insert m T hm ih =>
    simp only [Finset.sum_insert hm]
    have hT := memWeightedContinuousOn_finset_sum T fun i hi ↦
      hg i (Finset.mem_insert_of_mem hi)
    change riemannLiouvilleIntegral α A (g m + fun w ↦ ∑ i ∈ T, g i w) s = _
    rw [riemannLiouvilleIntegral_add
        (riemannLiouvilleIntegrable_of_memWeightedContinuousOn hα hγ
          (hg m (Finset.mem_insert_self m T)) hs)
        (riemannLiouvilleIntegrable_of_memWeightedContinuousOn hα hγ hT hs),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma memWeightedContinuousOn_boundary_sum {n : ℕ} {ξ A B : ℝ} (c : ℕ → E) :
    MemWeightedContinuousOn ((n : ℝ) - ξ) A B
      (fun w ↦ ∑ k ∈ Finset.Icc 1 n,
        ((w - A) ^ (ξ - (k : ℝ)) / Real.Gamma (ξ - (k : ℝ) + 1)) • c (n - k)) := by
  refine memWeightedContinuousOn_finset_sum _ fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hk_le : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk.2
  have heq : (fun w ↦ ((w - A) ^ (ξ - (k : ℝ)) / Real.Gamma (ξ - (k : ℝ) + 1)) • c (n - k)) =
      fun w ↦ (w - A) ^ ((ξ - (k : ℝ) + 1) - 1) •
        ((Real.Gamma (ξ - (k : ℝ) + 1))⁻¹ • c (n - k)) := by
    ext w; rw [add_sub_cancel_right, div_eq_mul_inv, mul_smul]
  rw [heq]
  exact memWeightedContinuousOn_sub_rpow_smul (by linarith) _

end NormedHelpers

section Complete

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma eqOn_zero_of_riemannLiouvilleIntegral_eq_zero_Ioo_aux
    {α μ A B : ℝ} {g : ℝ → E} (hα₀ : 0 < α) (hα₁ : α < 1) (hμ₁ : μ < 1)
    (hg : MemWeightedContinuousOn μ A B g)
    (hzero : ∀ s ∈ Ioo A B, riemannLiouvilleIntegral α A g s = 0) : EqOn g 0 (Ioc A B) :=
  eqOn_zero_of_riemannLiouvilleIntegral_eq_zero_of_memWeightedContinuousOn hα₀ hα₁ hμ₁ hg
    (eqOn_Ioc_of_eqOn_Ioo_of_memWeightedContinuousOn
      (memWeightedContinuousOn_riemannLiouvilleIntegral hα₀ hμ₁ hg)
      (MemWeightedContinuousOn.zero_fun 0 A B) hzero)

/-- Weighted first-order Fundamental Theorem of Calculus on $(A, B)$: if $V$ is differentiable on
$(A, B)$ with $\lim_{w \to A^+} V(w) = v_0$ and $V'$ agrees on $(A, B)$ with $R \in C_\gamma([A,
B]; E)$ ($\gamma < 1$), then $(I_{A^+}^1 R)(s) = V(s) - v_0$ for every $s \in (A, B)$. -/
theorem riemannLiouvilleIntegral_one_eq_sub_of_hasDeriv_on_Ioo_of_tendsto
    {γ A B s : ℝ} {V R : ℝ → E} {v₀ : E} (hγ : γ < 1)
    (hdiff : ∀ w ∈ Ioo A B, DifferentiableAt ℝ V w)
    (hlim : Tendsto V (𝓝[>] A) (𝓝 v₀))
    (hR_mem : MemWeightedContinuousOn γ A B R)
    (hR_eq : EqOn (deriv V) R (Ioo A B)) (hs : s ∈ Ioo A B) :
    riemannLiouvilleIntegral 1 A R s = V s - v₀ := by
  classical
  let V_ext : ℝ → E := Function.update V A v₀
  have hcont : ContinuousOn V_ext (Icc A s) := by
    intro w hw
    rcases eq_or_lt_of_le hw.1 with rfl | hAw
    · have hIcc : Icc A s = insert A (Ioc A s) := by
        ext z; simp only [mem_Icc, mem_insert_iff, mem_Ioc]
        exact ⟨fun h ↦ (eq_or_lt_of_le h.1).imp Eq.symm fun hlt ↦ ⟨hlt, h.2⟩,
          fun h ↦ h.elim (fun h1 ↦ ⟨h1.ge, h1 ▸ hs.1.le⟩) fun h2 ↦ ⟨h2.1.le, h2.2⟩⟩
      rw [ContinuousWithinAt, hIcc, nhdsWithin_insert, tendsto_sup]
      refine ⟨?_, ?_⟩
      · rw [tendsto_pure_left]
        intro S hS; simpa [V_ext] using mem_of_mem_nhds hS
      · dsimp only [V_ext]; rw [Function.update_self]
        have hsub : Ioc A s ⊆ Ioi A := fun _ hz ↦ hz.1
        exact (hlim.mono_left (nhdsWithin_mono A hsub)).congr'
          (eventuallyEq_of_mem self_mem_nhdsWithin fun z hz ↦
            (Function.update_of_ne hz.1.ne' _ _).symm)
    · have hev : V =ᶠ[𝓝 w] V_ext :=
        eventuallyEq_of_mem (Ioi_mem_nhds hAw) fun z hz ↦
          (Function.update_of_ne (ne_of_gt hz) _ _).symm
      exact ((hdiff w ⟨hAw, hw.2.trans_lt hs.2⟩).continuousAt.congr hev).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1.le hcont
    (fun w hw ↦ by
      have hw_ab : w ∈ Ioo A B := ⟨hw.1, hw.2.trans hs.2⟩
      rw [← hR_eq hw_ab]
      exact (hdiff w hw_ab).hasDerivAt.congr_of_eventuallyEq
        (eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hw) fun z hz ↦
          Function.update_of_ne hz.1.ne' _ _))
    (hR_mem.intervalIntegrable hγ (Ioo_subset_Icc_self hs))
  dsimp only [V_ext] at hftc
  rw [Function.update_of_ne hs.1.ne', Function.update_self] at hftc
  rw [riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hs.1.le, hftc]

private lemma riemannLiouvilleIntegral_one_sub_pow_div_factorial
    (j : ℕ) {A s : ℝ} (hAs : A ≤ s) (v : E) :
    riemannLiouvilleIntegral 1 A (fun w ↦ ((w - A) ^ j / (j.factorial : ℝ)) • v) s =
      ((s - A) ^ (j + 1) / ((j + 1).factorial : ℝ)) • v := by
  rw [riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hAs]
  have hderiv : ∀ w : ℝ, HasDerivAt
      (fun z ↦ ((z - A) ^ (j + 1) / ((j + 1).factorial : ℝ)) • v)
      (((w - A) ^ j / (j.factorial : ℝ)) • v) w := fun w ↦ by
    refine ((((hasDerivAt_id w).sub_const A).pow (j + 1)).div_const
      ((j + 1).factorial : ℝ) |>.congr_deriv ?_).smul_const v
    simp only [id_eq, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, mul_one]
    have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    field_simp [hne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ ↦ hderiv w)
    ((((continuous_id.sub continuous_const).pow j).div_const _ |>.smul
      continuous_const).intervalIntegrable A s)]
  simp

private lemma iterated_ftc_unitalRiemannLiouvilleIntegral :
    ∀ (m : ℕ) {γ A B : ℝ} {V D : ℝ → E} {c : ℕ → E},
      γ < 1 →
      (∀ j < m, ∀ w ∈ Ioo A B, DifferentiableAt ℝ (iteratedDeriv j V) w) →
      (∀ j < m, Tendsto (iteratedDeriv j V) (𝓝[>] A) (𝓝 (c j))) →
      MemWeightedContinuousOn γ A B D →
      EqOn (iteratedDeriv m V) D (Ioo A B) →
      ∀ s ∈ Ioo A B,
        V s = (∑ j ∈ Finset.range m, ((s - A) ^ j / (j.factorial : ℝ)) • c j) +
          unitalRiemannLiouvilleIntegral (m : ℝ) A D s
  | 0, _, _, _, _, _, _, _, _, _, _, hD_eq, s, hs => by
    simp [unitalRiemannLiouvilleIntegral_zero_order, ← hD_eq hs]
  | m + 1, γ, A, B, V, D, c, hγ, hdiff, hlim, hD_mem, hD_eq, s, hs => by
    have ih := iterated_ftc_unitalRiemannLiouvilleIntegral m (V := deriv V)
      (c := fun j ↦ c (j + 1)) hγ
      (fun j hj w hw ↦ by rw [← iteratedDeriv_succ']; exact hdiff _ (Nat.succ_lt_succ hj) w hw)
      (fun j hj ↦ by rw [← iteratedDeriv_succ']; exact hlim _ (Nat.succ_lt_succ hj))
      hD_mem (by rw [← iteratedDeriv_succ']; exact hD_eq)
    set P : ℝ → E := fun w ↦
      ∑ j ∈ Finset.range m, ((w - A) ^ j / (j.factorial : ℝ)) • c (j + 1)
    set U_m : ℝ → E := unitalRiemannLiouvilleIntegral (m : ℝ) A D
    have hP_mem0 : MemWeightedContinuousOn 0 A B P :=
      memWeightedContinuousOn_finset_sum _ fun j _ ↦ MemWeightedContinuousOn.of_continuousOn le_rfl
        ((((continuous_id.sub continuous_const).pow j).div_const _ |>.smul
          continuous_const).continuousOn)
    have hU_m_mem : MemWeightedContinuousOn (max 0 γ) A B U_m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · have heq : U_m = D := funext fun w ↦ by simp [U_m]
        exact heq ▸ hD_mem.mono_weight (le_max_right 0 γ)
      · have hm_pos' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
        have heq : U_m = riemannLiouvilleIntegral (m : ℝ) A D :=
          funext (unitalRiemannLiouvilleIntegral_of_pos hm_pos' A D)
        exact heq ▸ (memWeightedContinuousOn_riemannLiouvilleIntegral hm_pos' hγ
          hD_mem).mono_weight (le_max_right 0 γ)
    have hP_mem : MemWeightedContinuousOn (max 0 γ) A B P :=
      hP_mem0.mono_weight (le_max_left 0 γ)
    have hmax_lt : max 0 γ < 1 := max_lt zero_lt_one hγ
    have hs_cc : s ∈ Icc A B := Ioo_subset_Icc_self hs
    have hV_ftc : riemannLiouvilleIntegral 1 A (P + U_m) s = V s - c 0 :=
      riemannLiouvilleIntegral_one_eq_sub_of_hasDeriv_on_Ioo_of_tendsto hmax_lt
        (by simpa using hdiff 0 (Nat.zero_lt_succ m))
        (by simpa using hlim 0 (Nat.zero_lt_succ m))
        (hP_mem.add hU_m_mem) ih hs
    have hP_eval : riemannLiouvilleIntegral 1 A P s =
        ∑ j ∈ Finset.range m, ((s - A) ^ (j + 1) / ((j + 1).factorial : ℝ)) • c (j + 1) := by
      dsimp only [P]
      rw [riemannLiouvilleIntegral_finset_sum (Finset.range m)
        (g := fun j w ↦ ((w - A) ^ j / (j.factorial : ℝ)) • c (j + 1)) one_pos zero_lt_one
        (fun j _ ↦ MemWeightedContinuousOn.of_continuousOn le_rfl
          ((((continuous_id.sub continuous_const).pow j).div_const _ |>.smul
            continuous_const).continuousOn)) hs_cc]
      exact Finset.sum_congr rfl fun j _ ↦
        riemannLiouvilleIntegral_one_sub_pow_div_factorial j hs.1.le (c (j + 1))
    have hUm_eval : riemannLiouvilleIntegral 1 A U_m s =
        unitalRiemannLiouvilleIntegral ((m + 1 : ℕ) : ℝ) A D s := by
      rw [unitalRiemannLiouvilleIntegral_of_pos (Nat.cast_pos.mpr (Nat.succ_pos m))]
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp [U_m]
      · have hm_pos' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
        rw [show U_m = riemannLiouvilleIntegral (m : ℝ) A D from
            funext (unitalRiemannLiouvilleIntegral_of_pos hm_pos' A D),
          riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn one_pos hm_pos' hγ hD_mem hs_cc]
        congr 1; push_cast; ring
    have hV_eq : V s = c 0 + (riemannLiouvilleIntegral 1 A P s +
        riemannLiouvilleIntegral 1 A U_m s) := by
      rw [← riemannLiouvilleIntegral_add
          (riemannLiouvilleIntegrable_of_memWeightedContinuousOn one_pos hmax_lt hP_mem hs_cc)
          (riemannLiouvilleIntegrable_of_memWeightedContinuousOn one_pos hmax_lt hU_m_mem hs_cc),
        hV_ftc, add_sub_cancel]
    rw [hV_eq, hP_eval, hUm_eval, Finset.sum_range_succ']
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul]
    abel

private lemma riemannLiouvilleIntegral_sum_boundary {n : ℕ} {ξ A B s : ℝ}
    (hξ_gt : (n : ℝ) - 1 < ξ) (hξ_lt : ξ < (n : ℝ)) (c : ℕ → E) (hs : s ∈ Ioc A B) :
    riemannLiouvilleIntegral ((n : ℝ) - ξ) A
      (fun w ↦ ∑ k ∈ Finset.Icc 1 n,
        ((w - A) ^ (ξ - (k : ℝ)) / Real.Gamma (ξ - (k : ℝ) + 1)) • c (n - k)) s =
      ∑ j ∈ Finset.range n, ((s - A) ^ j / (j.factorial : ℝ)) • c j := by
  have hnξ_pos : 0 < (n : ℝ) - ξ := sub_pos.mpr hξ_lt
  have hnξ_lt : (n : ℝ) - ξ < 1 := by linarith
  rw [riemannLiouvilleIntegral_finset_sum _ hnξ_pos hnξ_lt
    (fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      have hk_le : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk.2
      have heq : (fun w ↦ ((w - A) ^ (ξ - (k : ℝ)) / Real.Gamma (ξ - (k : ℝ) + 1)) • c (n - k)) =
          fun w ↦ (w - A) ^ ((ξ - (k : ℝ) + 1) - 1) •
            ((Real.Gamma (ξ - (k : ℝ) + 1))⁻¹ • c (n - k)) := by
        ext w; rw [add_sub_cancel_right, div_eq_mul_inv, mul_smul]
      rw [heq]; exact memWeightedContinuousOn_sub_rpow_smul (by linarith) _)
    (Ioc_subset_Icc_self hs)]
  refine Finset.sum_bij (fun k _ ↦ n - k) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
    (fun j hj ↦ ?_) (fun k hk ↦ ?_)
  · rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
  · rw [Finset.mem_Icc] at hk₁ hk₂; omega
  · rw [Finset.mem_range] at hj
    exact ⟨n - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · rw [Finset.mem_Icc] at hk
    have hk_le : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk.2
    have hδ_pos : 0 < ξ - (k : ℝ) + 1 := by linarith
    have hsmul : riemannLiouvilleIntegral ((n : ℝ) - ξ) A
        (fun w ↦ ((w - A) ^ (ξ - (k : ℝ)) / Real.Gamma (ξ - (k : ℝ) + 1)) • c (n - k)) s =
        (riemannLiouvilleIntegral ((n : ℝ) - ξ) A (fun w ↦ (w - A) ^ (ξ - (k : ℝ))) s /
          Real.Gamma (ξ - (k : ℝ) + 1)) • c (n - k) := by
      rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← integral_div,
        ← integral_smul_const]
      refine setIntegral_congr_fun measurableSet_Ioo fun w _ ↦ ?_
      rw [smul_smul, smul_eq_mul, mul_div_assoc]
    rw [hsmul, riemannLiouvilleIntegral_sub_rpow hnξ_pos (by linarith) hs.1]
    have hsum1 : (n : ℝ) - ξ + (ξ - (k : ℝ)) + 1 = ((n - k : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub hk.2]; ring
    have hsum2 : (n : ℝ) - ξ + (ξ - (k : ℝ)) = ((n - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk.2]; ring
    rw [hsum1, hsum2, Real.rpow_natCast, Real.Gamma_nat_eq_factorial]
    congr 1
    have hGne : Real.Gamma (ξ - (k : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos hδ_pos).ne'
    field_simp [hGne]

/-- **Higher-order $\psi$-Hilfer Fractional Fundamental Theorem of Calculus**:
for $n \ge 1$, $n - 1 < \mu < n$, $0 \le \nu \le 1$, $\xi = \xi_n(\mu, \nu)$, $a < b$, an
admissible $C^1$ scale function $\psi$ on $[a, b]$, and $f \in C_{\eta; \psi}([a, b]; E)$
($\eta < 1$), if the intermediate function $u = \widetilde{I}_{a^+}^{n - \xi; \psi} f$ has
differentiable $\psi$-iterates $\delta_\psi^j u$ on $(a, b)$ with right-hand limits $c_j$ at
$a^+$ for all $j < n$, and $\delta_\psi^n u$ agrees on $(a, b)$ with $d \in C_{\gamma; \psi}
([a, b]; E)$ ($\gamma < 1$), then for all $x \in (a, b]$,
$(I_{a^+}^{\mu; \psi}(\mathcal{D}_{a^+}^{\mu, \nu; \psi, n} f))(x) =
f(x) - \sum_{k=1}^n \frac{(\psi(x) - \psi(a))^{\xi - k}}{\Gamma(\xi - k + 1)} c_{n - k}$. -/
theorem psiRiemannLiouvilleIntegral_psiHilferDerivOrder
    {n : ℕ} {μ ν γ η a b x : ℝ} {ψ : ℝ → ℝ} {f d : ℝ → E} {c : ℕ → E}
    (hn : 1 ≤ n) (hμ_lo : (n : ℝ) - 1 < μ) (hμ_hi : μ < (n : ℝ))
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hab : a < b) (hψ : IsPsiScaleOn a b ψ)
    (hγ : γ < 1) (hη : η < 1) (hf : MemPsiWeightedContinuousOn η a b ψ f)
    (hdiff : ∀ j < n, ∀ t ∈ Ioo a b, DifferentiableAt ℝ
      (iteratedPsiDeriv j ψ
        (unitalPsiRiemannLiouvilleIntegral ((n : ℝ) - hilferParamOrder n μ ν) a ψ f)) t)
    (hlim : ∀ j < n, Tendsto
      (iteratedPsiDeriv j ψ
        (unitalPsiRiemannLiouvilleIntegral ((n : ℝ) - hilferParamOrder n μ ν) a ψ f))
      (𝓝[>] a) (𝓝 (c j)))
    (hd_mem : MemPsiWeightedContinuousOn γ a b ψ d)
    (hd_eq : EqOn
      (iteratedPsiDeriv n ψ
        (unitalPsiRiemannLiouvilleIntegral ((n : ℝ) - hilferParamOrder n μ ν) a ψ f))
      d (Ioo a b))
    (hx : x ∈ Ioc a b) :
    psiRiemannLiouvilleIntegral μ a ψ (psiHilferDerivOrder n μ ν a ψ f) x =
      f x - ∑ k ∈ Finset.Icc 1 n,
        ((ψ x - ψ a) ^ (hilferParamOrder n μ ν - (k : ℝ)) /
          Real.Gamma (hilferParamOrder n μ ν - (k : ℝ) + 1)) • c (n - k) := by
  set ξ := hilferParamOrder n μ ν
  set A := ψ a
  set B := ψ b
  set φ := psiInvOn a b ψ
  have hAB : A < B :=
    hψ.strictMonoOn hab.le (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  have hμ_pos : 0 < μ := by
    linarith [(Nat.one_le_cast.mpr hn : (1 : ℝ) ≤ (n : ℝ))]
  have hξ_gt : (n : ℝ) - 1 < ξ := hilferParamOrder_gt hμ_lo hμ_hi.le hν₀
  set F := f ∘ φ
  set D := d ∘ φ
  have hF_mem : MemWeightedContinuousOn η A B F :=
    (memPsiWeightedContinuousOn_iff_comp_psiInvOn hab hψ).mp hf
  have hD_mem : MemWeightedContinuousOn γ A B D :=
    (memPsiWeightedContinuousOn_iff_comp_psiInvOn hab hψ).mp hd_mem
  set u := unitalPsiRiemannLiouvilleIntegral ((n : ℝ) - ξ) a ψ f
  set U := unitalRiemannLiouvilleIntegral ((n : ℝ) - ξ) A F
  have hu_sub : unitalPsiRiemannLiouvilleIntegral ((1 - ν) * ((n : ℝ) - μ)) a ψ f = u := by
    dsimp only [u]; rw [sub_hilferParamOrder]
  have hU_eq : EqOn (u ∘ φ) U (Icc A B) := fun w hw ↦ by
    dsimp only [Function.comp_apply, u, U]
    rw [unitalPsiRiemannLiouvilleIntegral_eq_unitalRiemannLiouvilleIntegral hab hψ
        (psiInvOn_mem_Icc hab.le hψ hw),
      apply_psiInvOn hab.le hψ hw]
  obtain ⟨hdiff_inv, -⟩ := iteratedDeriv_comp_psiInvOn_eq_on_Ioo hab hψ hdiff
  have hU_iter_eq : ∀ j ≤ n, ∀ w ∈ Ioo A B,
      iteratedDeriv j U w = iteratedPsiDeriv j ψ u (φ w) := fun j hj w hw ↦ by
    have hev : iteratedDeriv j (u ∘ φ) w = iteratedDeriv j U w :=
      Filter.EventuallyEq.iteratedDeriv_eq j
        (eventuallyEq_of_mem (Ioo_mem_nhds hw.1 hw.2) (hU_eq.mono Ioo_subset_Icc_self))
    rw [← hev]
    exact (iteratedDeriv_comp_psiInvOn_eq_on_Ioo hab hψ
      (fun i hi ↦ hdiff i (lt_of_lt_of_le hi hj))).2 w hw
  have hU_diff : ∀ j < n, ∀ w ∈ Ioo A B, DifferentiableAt ℝ (iteratedDeriv j U) w := by
    intro j hj w hw
    have hev : iteratedDeriv j U =ᶠ[𝓝 w] iteratedDeriv j (u ∘ φ) := by
      filter_upwards [Ioo_mem_nhds hw.1 hw.2] with z hz
      exact (Filter.EventuallyEq.iteratedDeriv_eq j
        (eventuallyEq_of_mem (Ioo_mem_nhds hz.1 hz.2) (hU_eq.mono Ioo_subset_Icc_self))).symm
    exact (hdiff_inv j hj w hw).congr_of_eventuallyEq hev
  have hU_lim : ∀ j < n, Tendsto (iteratedDeriv j U) (𝓝[>] A) (𝓝 (c j)) := fun j hj ↦
    ((hlim j hj).comp (tendsto_psiInvOn_nhdsGT hab hψ)).congr'
      (eventuallyEq_of_mem (Ioo_mem_nhdsGT hAB) fun w hw ↦ (hU_iter_eq j hj.le w hw).symm)
  have hU_D : EqOn (iteratedDeriv n U) D (Ioo A B) := fun w hw ↦ by
    rw [hU_iter_eq n le_rfl w hw]; exact hd_eq (psiInvOn_mem_Ioo hab hψ hw)
  have htaylor : ∀ s ∈ Ioo A B,
      U s = (∑ j ∈ Finset.range n, ((s - A) ^ j / (j.factorial : ℝ)) • c j) +
        riemannLiouvilleIntegral (n : ℝ) A D s := fun s hs ↦ by
    have h := iterated_ftc_unitalRiemannLiouvilleIntegral n hγ hU_diff hU_lim hD_mem hU_D s hs
    rwa [unitalRiemannLiouvilleIntegral_of_pos (Nat.cast_pos.mpr hn)] at h
  set H := unitalRiemannLiouvilleIntegral (ν * ((n : ℝ) - μ)) A D
  have hH_mem : MemWeightedContinuousOn γ A B H := by
    rcases hν₀.eq_or_lt with rfl | hν_pos
    · have heq : H = D := funext fun w ↦ by simp [H]
      rwa [heq]
    · have hpos : 0 < ν * ((n : ℝ) - μ) := mul_pos hν_pos (sub_pos.mpr hμ_hi)
      have heq : H = riemannLiouvilleIntegral (ν * ((n : ℝ) - μ)) A D :=
        funext (unitalRiemannLiouvilleIntegral_of_pos hpos A D)
      exact heq ▸ memWeightedContinuousOn_riemannLiouvilleIntegral hpos hγ hD_mem
  have hψx_oc : ψ x ∈ Ioc A B := mem_Ioc_psi_of_mem_Ioc hab hψ hx
  have hlhs_eq : psiRiemannLiouvilleIntegral μ a ψ (psiHilferDerivOrder n μ ν a ψ f) x =
      riemannLiouvilleIntegral μ A H (ψ x) := by
    rw [psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral hab hψ (Ioc_subset_Icc_self hx)]
    refine riemannLiouvilleIntegral_congr fun w hw ↦ ?_
    have hw_ab : w ∈ Ioo A B := ⟨hw.1, hw.2.trans_le hψx_oc.2⟩
    dsimp only [Function.comp_apply]
    rw [psiHilferDerivOrder_eq_hilferDerivOrder_on_Ioo_of_psiDeriv hab hψ
        (by rwa [hu_sub]) (psiInvOn_mem_Ioo hab hψ hw_ab),
      apply_psiInvOn hab.le hψ (Ioo_subset_Icc_self hw_ab),
      hilferDerivOrder_def, ← sub_hilferParamOrder]
    exact unitalRiemannLiouvilleIntegral_congr_on_Ioo hw_ab hU_D
  set Bnd : ℝ → E := fun w ↦ ∑ k ∈ Finset.Icc 1 n,
    ((w - A) ^ (ξ - (k : ℝ)) / Real.Gamma (ξ - (k : ℝ) + 1)) • c (n - k)
  set RHS : ℝ → E := F - Bnd
  have hBnd_mem : MemWeightedContinuousOn ((n : ℝ) - ξ) A B Bnd :=
    memWeightedContinuousOn_boundary_sum c
  have hRHS_mem : MemWeightedContinuousOn (max η ((n : ℝ) - ξ)) A B RHS :=
    (hF_mem.mono_weight (le_max_left _ _)).sub (hBnd_mem.mono_weight (le_max_right _ _))
  have hLHS_mem : MemWeightedContinuousOn γ A B (riemannLiouvilleIntegral μ A H) :=
    memWeightedContinuousOn_riemannLiouvilleIntegral hμ_pos hγ hH_mem
  have hrhs_eval : RHS (ψ x) = f x - ∑ k ∈ Finset.Icc 1 n,
      ((ψ x - ψ a) ^ (ξ - (k : ℝ)) / Real.Gamma (ξ - (k : ℝ) + 1)) • c (n - k) := by
    change f (psiInvOn a b ψ (ψ x)) - Bnd (ψ x) = _
    rw [psiInvOn_apply_self hab.le hψ (Ioc_subset_Icc_self hx)]
  rw [hlhs_eq, ← hrhs_eval]
  rcases hν₁.eq_or_lt with rfl | hν_lt
  · refine eqOn_Ioc_of_eqOn_Ioo_of_memWeightedContinuousOn hLHS_mem hRHS_mem (fun s hs ↦ ?_) hψx_oc
    have hξ_eq : ξ = (n : ℝ) := hilferParamOrder_one_right n μ
    have hpos : 0 < 1 * ((n : ℝ) - μ) := by linarith
    rw [show H = riemannLiouvilleIntegral (1 * ((n : ℝ) - μ)) A D from
        funext (unitalRiemannLiouvilleIntegral_of_pos hpos A D),
      riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn hμ_pos hpos hγ hD_mem
        (Ioo_subset_Icc_self hs),
      show μ + 1 * ((n : ℝ) - μ) = (n : ℝ) by ring]
    have ht := htaylor s hs
    have hUs : U s = F s := by
      dsimp only [U]; rw [hξ_eq, sub_self, unitalRiemannLiouvilleIntegral_zero_order]
    rw [hUs] at ht
    change _ = F s - Bnd s
    dsimp only [Bnd]
    rw [hξ_eq, sum_Icc_one_sub_eq_sum_range A s c, ht, add_sub_cancel_left]
  · have hnξ_pos : 0 < (n : ℝ) - ξ := sub_hilferParamOrder_pos hμ_hi hν_lt
    have hnξ_lt : (n : ℝ) - ξ < 1 := sub_hilferParamOrder_lt_one hμ_lo hμ_hi.le hν₀
    have hρ_lt : max γ (max η ((n : ℝ) - ξ)) < 1 := max_lt hγ (max_lt hη hnξ_lt)
    have hdiff_zero : ∀ s ∈ Ioo A B,
        riemannLiouvilleIntegral ((n : ℝ) - ξ) A
          (riemannLiouvilleIntegral μ A H - RHS) s = 0 := fun s hs ↦ by
      have hs_cc : s ∈ Icc A B := Ioo_subset_Icc_self hs
      rw [riemannLiouvilleIntegral_sub
        (riemannLiouvilleIntegrable_of_memWeightedContinuousOn hnξ_pos hγ hLHS_mem hs_cc)
        (riemannLiouvilleIntegrable_of_memWeightedContinuousOn hnξ_pos (max_lt hη hnξ_lt)
          hRHS_mem hs_cc)]
      have hlhs_s : riemannLiouvilleIntegral ((n : ℝ) - ξ) A
          (riemannLiouvilleIntegral μ A H) s = riemannLiouvilleIntegral (n : ℝ) A D s := by
        rw [riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn hnξ_pos hμ_pos hγ hH_mem
          hs_cc]
        rcases hν₀.eq_or_lt with rfl | hν_pos
        · have hH0 : H = D := funext fun w ↦ by simp [H]
          have hξ0 : (n : ℝ) - ξ + μ = (n : ℝ) := by
            dsimp only [ξ]; rw [hilferParamOrder_zero_right]; ring
          rw [hH0, hξ0]
        · have hpos : 0 < ν * ((n : ℝ) - μ) := mul_pos hν_pos (sub_pos.mpr hμ_hi)
          have hnξμ_pos : 0 < (n : ℝ) - ξ + μ := by linarith
          rw [show H = riemannLiouvilleIntegral (ν * ((n : ℝ) - μ)) A D from
              funext (unitalRiemannLiouvilleIntegral_of_pos hpos A D),
            riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn hnξμ_pos hpos hγ hD_mem hs_cc]
          congr 1; dsimp only [ξ]; rw [hilferParamOrder_def]; ring
      have hrhs_s : riemannLiouvilleIntegral ((n : ℝ) - ξ) A RHS s =
          riemannLiouvilleIntegral (n : ℝ) A D s := by
        rw [riemannLiouvilleIntegral_sub
            (riemannLiouvilleIntegrable_of_memWeightedContinuousOn hnξ_pos hη hF_mem hs_cc)
            (riemannLiouvilleIntegrable_of_memWeightedContinuousOn hnξ_pos hnξ_lt hBnd_mem hs_cc),
          ← unitalRiemannLiouvilleIntegral_of_pos hnξ_pos A F s,
          show unitalRiemannLiouvilleIntegral ((n : ℝ) - ξ) A F s = U s from rfl,
          riemannLiouvilleIntegral_sum_boundary hξ_gt (hilferParamOrder_lt hμ_hi hν_lt) c
            ⟨hs.1, hs.2.le⟩,
          htaylor s hs, add_sub_cancel_left]
      rw [hlhs_s, hrhs_s, sub_self]
    exact sub_eq_zero.mp (eqOn_zero_of_riemannLiouvilleIntegral_eq_zero_Ioo_aux
      hnξ_pos hnξ_lt hρ_lt
      ((hLHS_mem.mono_weight (le_max_left _ _)).sub (hRHS_mem.mono_weight (le_max_right _ _)))
      hdiff_zero hψx_oc)

/-- Explicit second-order ($n = 2$) $\psi$-Hilfer Fractional Fundamental Theorem of Calculus
expanding the two singular boundary projectors of exponents $\xi - 1$ and $\xi - 2$. -/
theorem psiRiemannLiouvilleIntegral_psiHilferDerivOrder_two
    {μ ν γ η a b x : ℝ} {ψ : ℝ → ℝ} {f d : ℝ → E} {c₀ c₁ : E}
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hab : a < b) (hψ : IsPsiScaleOn a b ψ)
    (hγ : γ < 1) (hη : η < 1) (hf : MemPsiWeightedContinuousOn η a b ψ f)
    (hdiff₀ : ∀ t ∈ Ioo a b, DifferentiableAt ℝ
      (unitalPsiRiemannLiouvilleIntegral (2 - hilferParamOrder 2 μ ν) a ψ f) t)
    (hdiff₁ : ∀ t ∈ Ioo a b, DifferentiableAt ℝ
      (psiDeriv ψ (unitalPsiRiemannLiouvilleIntegral (2 - hilferParamOrder 2 μ ν) a ψ f)) t)
    (hlim₀ : Tendsto
      (unitalPsiRiemannLiouvilleIntegral (2 - hilferParamOrder 2 μ ν) a ψ f)
      (𝓝[>] a) (𝓝 c₀))
    (hlim₁ : Tendsto
      (psiDeriv ψ (unitalPsiRiemannLiouvilleIntegral (2 - hilferParamOrder 2 μ ν) a ψ f))
      (𝓝[>] a) (𝓝 c₁))
    (hd_mem : MemPsiWeightedContinuousOn γ a b ψ d)
    (hd_eq : EqOn
      (iteratedPsiDeriv 2 ψ
        (unitalPsiRiemannLiouvilleIntegral (2 - hilferParamOrder 2 μ ν) a ψ f))
      d (Ioo a b))
    (hx : x ∈ Ioc a b) :
    psiRiemannLiouvilleIntegral μ a ψ (psiHilferDerivOrder 2 μ ν a ψ f) x =
      f x -
        ((ψ x - ψ a) ^ (hilferParamOrder 2 μ ν - 1) / Real.Gamma (hilferParamOrder 2 μ ν)) • c₁ -
        ((ψ x - ψ a) ^ (hilferParamOrder 2 μ ν - 2) /
          Real.Gamma (hilferParamOrder 2 μ ν - 1)) • c₀ := by
  let c : ℕ → E := fun j ↦ if j = 0 then c₀ else c₁
  have hgen := psiRiemannLiouvilleIntegral_psiHilferDerivOrder (n := 2) (c := c)
    (by omega) (by norm_num; exact hμ_lo) (by norm_num; exact hμ_hi) hν₀ hν₁ hab hψ hγ hη hf
    (fun j hj t ht ↦ by
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · simpa using hdiff₀ t ht
      · simpa using hdiff₁ t ht)
    (fun j hj ↦ by
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · simpa [c] using hlim₀
      · simpa [c] using hlim₁)
    hd_mem (by simpa using hd_eq) hx
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by ext k; simp; omega
  rw [hgen, hIcc, Finset.sum_pair (by decide)]
  simp only [c, Nat.reduceSub, Nat.cast_one, Nat.cast_ofNat, reduceCtorEq, ↓reduceIte,
    sub_add_cancel, sub_sub]
  congr 2
  rw [show hilferParamOrder 2 μ ν - 2 + 1 = hilferParamOrder 2 μ ν - 1 by ring]

/-- Smooth $C^n$ specialization of the higher-order $\psi$-Hilfer Fractional Fundamental Theorem
of Calculus when $u \circ \psi_{[a, b]}^{-1} \in C^n([\psi(a), \psi(b)]; E)$. -/
theorem psiRiemannLiouvilleIntegral_psiHilferDerivOrder_of_contDiffOn
    {n : ℕ} {μ ν η a b x : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E}
    (hn : 1 ≤ n) (hμ_lo : (n : ℝ) - 1 < μ) (hμ_hi : μ < (n : ℝ))
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hab : a < b) (hψ : IsPsiScaleOn a b ψ)
    (hη : η < 1) (hf : MemPsiWeightedContinuousOn η a b ψ f)
    (hu_cd : ContDiffOn ℝ n
      (unitalPsiRiemannLiouvilleIntegral ((n : ℝ) - hilferParamOrder n μ ν) a ψ f ∘
        psiInvOn a b ψ)
      (Icc (ψ a) (ψ b)))
    (hx : x ∈ Ioc a b) :
    psiRiemannLiouvilleIntegral μ a ψ (psiHilferDerivOrder n μ ν a ψ f) x =
      f x - ∑ k ∈ Finset.Icc 1 n,
        ((ψ x - ψ a) ^ (hilferParamOrder n μ ν - (k : ℝ)) /
          Real.Gamma (hilferParamOrder n μ ν - (k : ℝ) + 1)) •
        iteratedDerivWithin (n - k)
          (unitalPsiRiemannLiouvilleIntegral ((n : ℝ) - hilferParamOrder n μ ν) a ψ f ∘
            psiInvOn a b ψ)
          (Icc (ψ a) (ψ b)) (ψ a) := by
  set u := unitalPsiRiemannLiouvilleIntegral ((n : ℝ) - hilferParamOrder n μ ν) a ψ f
  set G := u ∘ psiInvOn a b ψ
  set A := ψ a
  set B := ψ b
  have hAB : A < B :=
    hψ.strictMonoOn hab.le (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  have hu_eq : EqOn u (G ∘ ψ) (Ioo a b) := fun t ht ↦ by
    dsimp only [G, Function.comp_apply]
    rw [psiInvOn_apply_self hab.le hψ (Ioo_subset_Icc_self ht)]
  have hG_diff : ∀ j < n, ∀ w ∈ Ioo A B, DifferentiableAt ℝ (iteratedDeriv j G) w := by
    intro j hj w hw
    exact (((hu_cd.mono Ioo_subset_Icc_self).differentiableOn_iteratedDerivWithin
      (Nat.cast_lt.mpr hj) isOpen_Ioo.uniqueDiffOn).differentiableAt
      (Ioo_mem_nhds hw.1 hw.2)).congr_of_eventuallyEq
      (eventuallyEq_of_mem (Ioo_mem_nhds hw.1 hw.2) fun z hz ↦
        (iteratedDerivWithin_of_isOpen isOpen_Ioo hz).symm)
  have hG_within : ∀ j ≤ n, ∀ w ∈ Ioo A B,
      iteratedDerivWithin j G (Icc A B) w = iteratedDeriv j G w := fun j hj w hw ↦
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hAB)
      ((hu_cd.contDiffAt (Icc_mem_nhds hw.1 hw.2)).of_le (Nat.cast_le.mpr hj))
      (Ioo_subset_Icc_self hw)
  have hu_iter : ∀ j ≤ n, ∀ t ∈ Ioo a b,
      iteratedPsiDeriv j ψ u t = iteratedDerivWithin j G (Icc A B) (ψ t) := fun j hj t ht ↦ by
    rw [iteratedPsiDeriv_congr_on_Ioo ht hu_eq,
      iteratedPsiDeriv_comp_eq_on_Ioo hψ (fun i hi ↦ hG_diff i (lt_of_lt_of_le hi hj)) ht,
      hG_within j hj (ψ t) (mem_Ioo_psi_of_mem_Ioo hψ ht)]
  refine psiRiemannLiouvilleIntegral_psiHilferDerivOrder (n := n)
    (c := fun j ↦ iteratedDerivWithin j G (Icc A B) A)
    (d := fun t ↦ iteratedDerivWithin n G (Icc A B) (ψ t))
    hn hμ_lo hμ_hi hν₀ hν₁ hab hψ zero_lt_one hη hf
    (fun j hj t ht ↦
      (differentiableAt_iteratedPsiDeriv_comp_on_Ioo hψ hG_diff hj ht).congr_of_eventuallyEq
        (eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
          iteratedPsiDeriv_congr_on_Ioo hs hu_eq))
    (fun j hj ↦ ?_)
    (MemPsiWeightedContinuousOn.of_continuousOn le_rfl hψ
      ((hu_cd.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hAB)).comp hψ.continuousOn
        fun t ht ↦ ⟨(hψ.strictMonoOn hab.le).monotoneOn (left_mem_Icc.mpr hab.le) ht ht.1,
          (hψ.strictMonoOn hab.le).monotoneOn ht (right_mem_Icc.mpr hab.le) ht.2⟩))
    (fun t ht ↦ hu_iter n le_rfl t ht) hx
  have hcont_j := (hu_cd.continuousOn_iteratedDerivWithin (Nat.cast_le.mpr hj.le)
    (uniqueDiffOn_Icc hAB)).continuousWithinAt (left_mem_Icc.mpr hAB.le)
  have hψ_tend : Tendsto ψ (𝓝[>] a) (𝓝[Icc A B] A) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(hψ.continuousOn.continuousWithinAt (left_mem_Icc.mpr hab.le)).mono_left
      (nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT hab) Ioc_subset_Icc_self)),
      eventually_of_mem (Ioc_mem_nhdsGT hab) fun t ht ↦
        Ioc_subset_Icc_self (mem_Ioc_psi_of_mem_Ioc hab hψ ht)⟩
  exact (Tendsto.comp hcont_j hψ_tend).congr'
    (eventuallyEq_of_mem (Ioo_mem_nhdsGT hab) fun t ht ↦ (hu_iter j hj.le t ht).symm)

/-- $\psi$-Caputo ($\nu = 1$) Fractional Taylor Theorem for functions satisfying
$f \circ \psi_{[a, b]}^{-1} \in C^n([\psi(a), \psi(b)]; E)$. -/
theorem psiRiemannLiouvilleIntegral_psiHilferDerivOrder_one_right_of_contDiffOn
    {n : ℕ} {μ a b x : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E}
    (hn : 1 ≤ n) (hμ_lo : (n : ℝ) - 1 < μ) (hμ_hi : μ < (n : ℝ))
    (hab : a < b) (hψ : IsPsiScaleOn a b ψ)
    (hf_cd : ContDiffOn ℝ n (f ∘ psiInvOn a b ψ) (Icc (ψ a) (ψ b)))
    (hx : x ∈ Ioc a b) :
    psiRiemannLiouvilleIntegral μ a ψ (psiHilferDerivOrder n μ 1 a ψ f) x =
      f x - ∑ j ∈ Finset.range n,
        ((ψ x - ψ a) ^ j / (j.factorial : ℝ)) •
          iteratedDerivWithin j (f ∘ psiInvOn a b ψ) (Icc (ψ a) (ψ b)) (ψ a) := by
  have hf_cont : ContinuousOn f (Icc a b) := by
    refine (hf_cd.continuousOn.comp hψ.continuousOn fun t ht ↦ ?_).congr fun t ht ↦ ?_
    · exact ⟨(hψ.strictMonoOn hab.le).monotoneOn (left_mem_Icc.mpr hab.le) ht ht.1,
        (hψ.strictMonoOn hab.le).monotoneOn ht (right_mem_Icc.mpr hab.le) ht.2⟩
    · dsimp only [Function.comp_apply]; rw [psiInvOn_apply_self hab.le hψ ht]
  have hu_eq : unitalPsiRiemannLiouvilleIntegral ((n : ℝ) - hilferParamOrder n μ 1) a ψ f = f := by
    ext t; rw [hilferParamOrder_one_right, sub_self, unitalPsiRiemannLiouvilleIntegral_zero_order]
  have h := psiRiemannLiouvilleIntegral_psiHilferDerivOrder_of_contDiffOn hn hμ_lo hμ_hi
    zero_le_one le_rfl hab hψ zero_lt_one
    (MemPsiWeightedContinuousOn.of_continuousOn le_rfl hψ hf_cont)
    (by rwa [hu_eq]) hx
  rw [h, hu_eq, hilferParamOrder_one_right,
    sum_Icc_one_sub_eq_sum_range (ψ a) (ψ x)
      (fun j ↦ iteratedDerivWithin j (f ∘ psiInvOn a b ψ) (Icc (ψ a) (ψ b)) (ψ a))]

end Complete

section Witness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

/-- Non-vacuity and sharpness witness for boundary terms in the $\psi$-Hilfer Fractional
Fundamental Theorem of Calculus: on any nontrivial normed space $E$, a nonzero constant function in
the $\psi$-Caputo ($\nu = 1$) regime satisfies
$(I_{a^+}^{\mu; \psi}(\mathcal{D}_{a^+}^{\mu, 1; \psi, n} f))(x) = 0 \ne f(x)$. -/
theorem exists_psiRiemannLiouvilleIntegral_psiHilferDerivOrder_ne_self
    {n : ℕ} {μ a b x : ℝ} {ψ : ℝ → ℝ}
    (hn : 1 ≤ n) (hμ_lo : (n : ℝ) - 1 < μ) (hμ_hi : μ < (n : ℝ))
    (hab : a < b) (hψ : IsPsiScaleOn a b ψ) (hx : x ∈ Ioc a b) :
    ∃ f : ℝ → E, ContDiffOn ℝ n (f ∘ psiInvOn a b ψ) (Icc (ψ a) (ψ b)) ∧
      psiRiemannLiouvilleIntegral μ a ψ (psiHilferDerivOrder n μ 1 a ψ f) x ≠ f x := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun _ ↦ v, contDiffOn_const, ?_⟩
  have hker : ∀ y ∈ Ioo a b, psiHilferDerivOrder n μ 1 a ψ (fun _ ↦ v) y = 0 := fun y hy ↦ by
    have heq : (fun _ : ℝ ↦ v) =
        fun t ↦ (ψ t - ψ a) ^ (hilferParamOrder n μ 1 - (n : ℝ)) • v := by
      ext t; rw [hilferParamOrder_one_right, sub_self, Real.rpow_zero, one_smul]
    rw [heq]
    exact psiHilferDerivOrder_sub_rpow_sub_nat_eq_zero hn le_rfl hμ_lo hμ_hi zero_le_one le_rfl
      hab hψ v hy
  rw [psiRiemannLiouvilleIntegral_congr (g := 0) (fun y hy ↦ hker y ⟨hy.1, hy.2.trans_le hx.2⟩),
    psiRiemannLiouvilleIntegral_zero]
  exact hv.symm

end Witness

end PsiHilfer
