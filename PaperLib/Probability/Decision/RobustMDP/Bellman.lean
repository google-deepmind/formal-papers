module

public import PaperLib.Probability.Decision.RobustMDP.Basic

/-! # Finite-State Robust MDPs: Bellman Operators, Contractions, and Stationary Optimality

Bellman operators, Banach contractions, Neumann resolvent/series formulas, kernel continuity,
rectangular extension evaluation, and stationary/deterministic max--min optimality for finite-state
discounted robust MDPs.

## Main declarations

- Operators: `ProbabilityTheory.rmdpNominalBellmanOp`, `ProbabilityTheory.rmdpNominalOptBellmanOp`,
  `ProbabilityTheory.rmdpSBellmanOp`, `ProbabilityTheory.rmdpSABellmanOp`,
  `ProbabilityTheory.rmdpSOptBellmanOp`, `ProbabilityTheory.rmdpSAOptBellmanOp`.
- Guarded values: `ProbabilityTheory.rmdpNominalValue`, `ProbabilityTheory.rmdpNominalOptValue`,
  `ProbabilityTheory.rmdpSValue`, `ProbabilityTheory.rmdpSAValue`,
  `ProbabilityTheory.rmdpSOptValue`, `ProbabilityTheory.rmdpSAOptValue`.
- Matrix/continuity: `ProbabilityTheory.rmdpPolicyMatrix`, `ProbabilityTheory.rmdpPolicyReward`,
  `ProbabilityTheory.rmdpNominalValue_eq_inv_mulVec`, `ProbabilityTheory.rmdpNominalValue_eq_tsum`,
  `ProbabilityTheory.continuousOn_rmdpNominalValue`.
- Ordering/optimality: `ProbabilityTheory.rmdpSAValue_le_rmdpSValue`,
  `ProbabilityTheory.rmdpSValue_le_rmdpNominalValue`,
  `ProbabilityTheory.sum_mul_rmdpSValue_eq_sInf_sRectExt`,
  `ProbabilityTheory.sum_mul_rmdpSAValue_eq_sInf_saRectExt`,
  `ProbabilityTheory.exists_stationary_rmdpSValue_eq_rmdpSOptValue`,
  `ProbabilityTheory.exists_det_rmdpSAValue_eq_rmdpSAOptValue`,
  `ProbabilityTheory.sSup_sInf_eq_sum_mul_rmdpSOptValue`,
  `ProbabilityTheory.sSup_sInf_eq_sum_mul_rmdpSAOptValue`.

## References

* Julien Grand-Clément, Nian Si, Shengbo Wang, *Dynamic Programming-Compatible Uncertainty Sets
  in Robust Markov Decision Processes*, arXiv:2411.08435 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped BigOperators NNReal Topology
open Finset Matrix

namespace ProbabilityTheory

/-! ### Private Order, Contraction, and Finite-Sum Helpers -/

section PrivateHelpers

private lemma sInf_image_add_mul_of_nonneg {α : Type*} {s : Set α} (hs : s.Nonempty) {f : α → ℝ}
    (hb : BddBelow (f '' s)) (c : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    sInf ((fun x ↦ c + γ * f x) '' s) = c + γ * sInf (f '' s) := by
  rcases hγ.eq_or_lt with rfl | hγ_pos
  · simp [hs.image_const]
  · obtain ⟨m, hm⟩ := hb
    have hbd : BddBelow ((fun x ↦ c + γ * f x) '' s) := ⟨c + γ * m, fun _ ⟨x, hx, h⟩ ↦
      h ▸ by linarith [mul_le_mul_of_nonneg_left (hm ⟨x, hx, rfl⟩) hγ]⟩
    refine le_antisymm ?_ (le_csInf (hs.image _) fun _ ⟨x, hx, h⟩ ↦
      h ▸ by linarith [mul_le_mul_of_nonneg_left (csInf_le ⟨m, hm⟩ ⟨x, hx, rfl⟩) hγ])
    have hdiv : (sInf ((fun x ↦ c + γ * f x) '' s) - c) / γ ≤ sInf (f '' s) :=
      le_csInf (hs.image _) fun _ ⟨x, hx, h⟩ ↦ by
        rw [div_le_iff₀ hγ_pos, ← h]; linarith [csInf_le hbd ⟨x, hx, rfl⟩]
    linarith [(div_le_iff₀ hγ_pos).mp hdiv]

private lemma sInf_image_add_const {α : Type*} {s : Set α} (hs : s.Nonempty) {f : α → ℝ}
    (hb : BddBelow (f '' s)) (d : ℝ) : sInf ((fun x ↦ f x + d) '' s) = sInf (f '' s) + d := by
  simpa [add_comm, one_mul] using sInf_image_add_mul_of_nonneg hs hb d zero_le_one

private lemma sSup_image_add_const {α : Type*} {s : Set α} (hs : s.Nonempty) {f : α → ℝ}
    (hb : BddAbove (f '' s)) (d : ℝ) : sSup ((fun x ↦ f x + d) '' s) = sSup (f '' s) + d := by
  obtain ⟨M, hM⟩ := hb; have hbd : BddAbove ((fun x ↦ f x + d) '' s) :=
    ⟨M + d, fun _ ⟨x, hx, h⟩ ↦ h ▸ by linarith [hM ⟨x, hx, rfl⟩]⟩
  refine le_antisymm (csSup_le (hs.image _) fun _ ⟨x, hx, h⟩ ↦
    h ▸ by linarith [le_csSup ⟨M, hM⟩ ⟨x, hx, rfl⟩]) ?_
  have hsub : sSup (f '' s) ≤ sSup ((fun x ↦ f x + d) '' s) - d :=
    csSup_le (hs.image _) fun _ ⟨x, hx, h⟩ ↦ h ▸ by linarith [le_csSup hbd ⟨x, hx, rfl⟩]
  linarith
private lemma abs_sInf_image_sub_le {α : Type*} {s : Set α} (hs : s.Nonempty) {f g : α → ℝ}
    (hbf : BddBelow (f '' s)) (hbg : BddBelow (g '' s)) {C : ℝ}
    (h : ∀ x ∈ s, |f x - g x| ≤ C) : |sInf (f '' s) - sInf (g '' s)| ≤ C := by
  have h1 : sInf (f '' s) - C ≤ sInf (g '' s) := le_csInf (hs.image _) fun _ ⟨x, hx, h'⟩ ↦
    h' ▸ by linarith [csInf_le hbf ⟨x, hx, rfl⟩, (abs_le.mp (h x hx)).2]
  have h2 : sInf (g '' s) - C ≤ sInf (f '' s) := le_csInf (hs.image _) fun _ ⟨x, hx, h'⟩ ↦
    h' ▸ by linarith [csInf_le hbg ⟨x, hx, rfl⟩, (abs_le.mp (h x hx)).1]
  exact abs_le.mpr ⟨by linarith, by linarith⟩
private lemma exists_eq_sInf_of_isCompact {α : Type*} [TopologicalSpace α] {Ps : Set α}
    (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) {f : α → ℝ} (hf : Continuous f) :
    ∃ P ∈ Ps, f P = sInf (f '' Ps) := by
  obtain ⟨P, hP, hmin⟩ := hc.exists_isMinOn hPs_ne hf.continuousOn
  exact ⟨P, hP, le_antisymm (le_csInf (hPs_ne.image _) fun _ ⟨Q, hQ, h⟩ ↦ h ▸ hmin hQ)
    (csInf_le ⟨f P, fun _ ⟨Q, hQ, h⟩ ↦ h ▸ hmin hQ⟩ ⟨P, hP, rfl⟩)⟩
private lemma sup'_add_const {A : Type*} [Nonempty A] [Fintype A] (f : A → ℝ) (c : ℝ) :
    univ.sup' univ_nonempty (fun a ↦ f a + c) = univ.sup' univ_nonempty f + c := by
  refine le_antisymm (sup'_le univ_nonempty _ fun a _ ↦ by linarith [le_sup' f (mem_univ a)]) ?_
  obtain ⟨a, _, ha⟩ := exists_mem_eq_sup' univ_nonempty f
  rw [ha]; exact le_sup' (fun b ↦ f b + c) (mem_univ a)
private lemma abs_sum_probDist_mul_le {X : Type*} [Fintype X] {p f : X → ℝ}
    (hp : IsProbDist p) {C : ℝ} (hf : ∀ x, |f x| ≤ C) : |∑ x, p x * f x| ≤ C := by
  calc |∑ x, p x * f x| ≤ ∑ x, |p x * f x| := abs_sum_le_sum_abs _ _
    _ = ∑ x, p x * |f x| := sum_congr rfl fun x _ ↦ by rw [abs_mul, abs_of_nonneg (hp.nonneg x)]
    _ ≤ ∑ x, p x * C := sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hf x) (hp.nonneg x)
    _ = C := by rw [← sum_mul, hp.sum_eq_one, one_mul]
private lemma sum_probDist_mul_le_const {X : Type*} [Fintype X] {p f : X → ℝ}
    (hp : IsProbDist p) {C : ℝ} (hf : ∀ x, f x ≤ C) : ∑ x, p x * f x ≤ C :=
  (sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hf x) (hp.nonneg x)).trans_eq
    (by rw [← sum_mul, hp.sum_eq_one, one_mul])
private lemma abs_sum_kernel_add_mul_le {S A : Type*} [Fintype S] [Fintype A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (r : S → A → S → ℝ) (γ : ℝ)
    (v : S → ℝ) (s : S) (a : A) : |∑ s', P s a s' * (r s a s' + γ * v s')| ≤ ‖r‖ + |γ| * ‖v‖ :=
  abs_sum_probDist_mul_le (isMDPTransitionKernel_iff_forall_isProbDist.mp hP s a) fun s' ↦
    (abs_add_le _ _).trans (add_le_add (Real.norm_eq_abs (r s a s') ▸
      (norm_le_pi_norm (r s a) s').trans ((norm_le_pi_norm (r s) a).trans (norm_le_pi_norm r s)))
      (abs_mul γ (v s') ▸ mul_le_mul_of_nonneg_left
        (Real.norm_eq_abs (v s') ▸ norm_le_pi_norm v s') (abs_nonneg γ)))
private lemma sum_kernel_add_const {S A : Type*} [Fintype S] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (r : S → A → S → ℝ) (γ : ℝ) (v : S → ℝ) (c : ℝ)
    (s : S) (a : A) : ∑ s', P s a s' * (r s a s' + γ * (v s' + c)) =
      (∑ s', P s a s' * (r s a s' + γ * v s')) + γ * c := by
  have hsum : ∀ s', P s a s' * (r s a s' + γ * (v s' + c)) =
      P s a s' * (r s a s' + γ * v s') + P s a s' * (γ * c) := fun s' ↦ by ring
  simp_rw [hsum, sum_add_distrib, ← sum_mul, hP.sum_eq_one s a, one_mul]
private lemma norm_op_sub_le_of_mono_add_const {S : Type*} [Fintype S]
    {T : (S → ℝ) → (S → ℝ)} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hmono : Monotone T)
    (hshift : ∀ (v : S → ℝ) (c : ℝ), T (v + Function.const S c) = T v + Function.const S (γ * c))
    (v w : S → ℝ) : ‖T v - T w‖ ≤ γ * ‖v - w‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg (v - w)))).mpr fun s ↦ ?_
  have hb : ∀ x y : S → ℝ, x ≤ y + Function.const S ‖x - y‖ := fun x y s' ↦ by
    have hn : ‖(x - y) s'‖ ≤ ‖x - y‖ := norm_le_pi_norm (x - y) s'
    rw [Pi.sub_apply, Real.norm_eq_abs] at hn; rw [Pi.add_apply, Function.const_apply]
    linarith [le_abs_self (x s' - y s')]
  have hup := hmono (hb v w) s; have hlo := hmono (hb w v) s
  rw [hshift, Pi.add_apply, Function.const_apply] at hup hlo; rw [norm_sub_rev] at hlo
  rw [Pi.sub_apply, Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith, by linarith⟩
private lemma contractingWith_of_norm_sub_le {S : Type*} [Fintype S]
    {T : (S → ℝ) → (S → ℝ)} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hnorm : ∀ v w : S → ℝ, ‖T v - T w‖ ≤ γ * ‖v - w‖) : ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) T :=
  ⟨NNReal.coe_lt_coe.mp hγ₁, LipschitzWith.of_dist_le_mul fun v w ↦ by
    change dist (T v) (T w) ≤ γ * dist v w; simpa only [dist_eq_norm] using hnorm v w⟩
private lemma fixedPoint_le_add_const_of_op_le_add_const {S : Type*} [Fintype S]
    {T : (S → ℝ) → (S → ℝ)} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hmono : Monotone T)
    (hshift : ∀ (v : S → ℝ) (c : ℝ), T (v + Function.const S c) = T v + Function.const S (γ * c))
    (hf : ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) T) {v : S → ℝ} {c : ℝ}
    (hv : T v ≤ v + Function.const S c) : hf.fixedPoint T ≤ v + Function.const S (c / (1 - γ)) := by
  have hiter : ∀ n : ℕ, T^[n] v ≤ v + Function.const S (c * ∑ j ∈ range n, γ ^ j) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']; refine (hmono ih).trans ?_; rw [hshift]; intro s
      have hgeom : ∑ j ∈ range (n + 1), γ ^ j = 1 + γ * ∑ j ∈ range n, γ ^ j := by
        rw [sum_range_succ', pow_zero, mul_sum]; simp_rw [← pow_succ']; ring
      have hvs := hv s; simp only [Pi.add_apply, Function.const_apply] at hvs ⊢; rw [hgeom]
      linarith
  intro s; rw [div_eq_mul_inv]; exact le_of_tendsto_of_tendsto'
    ((continuous_apply s).tendsto _ |>.comp (hf.tendsto_iterate_fixedPoint v))
    (tendsto_const_nhds.add
      (tendsto_const_nhds.mul (hasSum_geometric_of_lt_one hγ₀ hγ₁).tendsto_sum_nat))
    fun n ↦ hiter n s
private lemma fixedPoint_le_of_op_le {S : Type*} [Fintype S] {T : (S → ℝ) → (S → ℝ)} {K : ℝ≥0}
    (hmono : Monotone T) (hf : ContractingWith K T) {v : S → ℝ} (hv : T v ≤ v) :
    hf.fixedPoint T ≤ v := fun s ↦ le_of_tendsto'
  ((continuous_apply s).tendsto _ |>.comp (hf.tendsto_iterate_fixedPoint v)) fun n ↦ by
    have : T^[n] v ≤ v := by
      induction n with
      | zero => exact le_rfl
      | succ m ihm => exact Function.iterate_succ_apply' T m v ▸ (hmono ihm).trans hv
    exact this s
private lemma le_fixedPoint_of_le_op {S : Type*} [Fintype S] {T : (S → ℝ) → (S → ℝ)} {K : ℝ≥0}
    (hmono : Monotone T) (hf : ContractingWith K T) {v : S → ℝ} (hv : v ≤ T v) :
    v ≤ hf.fixedPoint T := fun s ↦ ge_of_tendsto'
  ((continuous_apply s).tendsto _ |>.comp (hf.tendsto_iterate_fixedPoint v)) fun n ↦ by
    have : v ≤ T^[n] v := by
      induction n with
      | zero => exact le_rfl
      | succ m ihm => exact Function.iterate_succ_apply' T m v ▸ hv.trans (hmono ihm)
    exact this s
private lemma norm_fixedPoint_le_of_norm_zero {S : Type*} [Fintype S] {T : (S → ℝ) → (S → ℝ)}
    {γ C : ℝ} (hγ₁ : γ < 1) {v : S → ℝ} (hv : T v = v) (hzero : ‖T 0‖ ≤ C)
    (hlip : ∀ u w : S → ℝ, ‖T u - T w‖ ≤ γ * ‖u - w‖) : ‖v‖ ≤ C / (1 - γ) := by
  have h1 : ‖v‖ ≤ γ * ‖v‖ + C := calc ‖v‖ = ‖T v‖ := by rw [hv]
    _ = ‖(T v - T 0) + T 0‖ := by simp
    _ ≤ ‖T v - T 0‖ + ‖T 0‖ := norm_add_le _ _
    _ ≤ γ * ‖v‖ + C := add_le_add (by simpa using hlip v 0) hzero
  exact (le_div_iff₀ (sub_pos.mpr hγ₁)).mpr (by linarith)

end PrivateHelpers

/-! ### Bellman Operators and Basic Properties -/

section RewardFactorization
variable {S A : Type*} [Fintype S]
/-- Expected state-action reward under any probability distribution `p : S → ℝ`. -/
lemma sum_stateActionReward_mul {p : S → ℝ} (hp : IsProbDist p) (r₀ : S → A → ℝ)
    (s : S) (a : A) : ∑ s', p s' * stateActionReward r₀ s a s' = r₀ s a := by
  simp only [stateActionReward_apply, ← sum_mul, hp.sum_eq_one, one_mul]
/-- One-step Bellman expectation factorization for state-action rewards `stateActionReward r₀`. -/
lemma sum_stateActionReward_add_mul {p : S → ℝ} (hp : IsProbDist p) (r₀ : S → A → ℝ) (γ : ℝ)
    (v : S → ℝ) (s : S) (a : A) :
    ∑ s', p s' * (stateActionReward r₀ s a s' + γ * v s') = r₀ s a + γ * ∑ s', p s' * v s' := by
  simp only [mul_add, sum_add_distrib, sum_stateActionReward_mul hp]
  congr 1; rw [mul_sum]; exact sum_congr rfl fun s' _ ↦ by ring
end RewardFactorization

section NominalBellmanOperators
variable {S A : Type*} [Fintype S] [Fintype A]
/-- Nominal policy Bellman operator
`(T^π_P v)(s) = ∑ a, π s a * ∑ s', P s a s' * (r s a s' + γ * v s')`. -/
def rmdpNominalBellmanOp (r : S → A → S → ℝ) (γ : ℝ) (π : S → A → ℝ) (P : S → A → S → ℝ)
    (v : S → ℝ) (s : S) : ℝ := ∑ a, π s a * ∑ s', P s a s' * (r s a s' + γ * v s')
lemma rmdpNominalBellmanOp_def (r : S → A → S → ℝ) (γ : ℝ) (π : S → A → ℝ) (P : S → A → S → ℝ)
    (v : S → ℝ) : rmdpNominalBellmanOp r γ π P v =
      fun s ↦ ∑ a, π s a * ∑ s', P s a s' * (r s a s' + γ * v s') := rfl
@[simp, grind =] lemma rmdpNominalBellmanOp_apply (r : S → A → S → ℝ) (γ : ℝ) (π : S → A → ℝ)
    (P : S → A → S → ℝ) (v : S → ℝ) (s : S) : rmdpNominalBellmanOp r γ π P v s =
      ∑ a, π s a * ∑ s', P s a s' * (r s a s' + γ * v s') := rfl
lemma rmdpNominalBellmanOp_detStationaryPolicy (r : S → A → S → ℝ) (γ : ℝ) (d : S → A)
    (P : S → A → S → ℝ) (v : S → ℝ) (s : S) : rmdpNominalBellmanOp r γ (detStationaryPolicy d)
      P v s = ∑ s', P s (d s) s' * (r s (d s) s' + γ * v s') := by
  rw [rmdpNominalBellmanOp_apply, sum_eq_single (d s)
    (fun a _ ha ↦ by rw [detStationaryPolicy_apply_of_ne d ha.symm, zero_mul])
    (fun h ↦ absurd (mem_univ (d s)) h), detStationaryPolicy_apply_self, one_mul]
lemma rmdpNominalBellmanOp_stateActionReward {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (r₀ : S → A → ℝ) (γ : ℝ) (π : S → A → ℝ) (v : S → ℝ) (s : S) :
    rmdpNominalBellmanOp (stateActionReward r₀) γ π P v s =
      ∑ a, π s a * (r₀ s a + γ * ∑ s', P s a s' * v s') := by
  rw [rmdpNominalBellmanOp_apply]; exact sum_congr rfl fun a _ ↦ by
    rw [sum_stateActionReward_add_mul (isMDPTransitionKernel_iff_forall_isProbDist.mp hP s a)]
/-- Nominal optimal Bellman operator
`(T^*_P v)(s) = max_{a ∈ A} ∑ s', P s a s' * (r s a s' + γ * v s')`. -/
def rmdpNominalOptBellmanOp [Nonempty A] (r : S → A → S → ℝ) (γ : ℝ) (P : S → A → S → ℝ)
    (v : S → ℝ) (s : S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun a ↦ ∑ s', P s a s' * (r s a s' + γ * v s')
lemma rmdpNominalOptBellmanOp_def [Nonempty A] (r : S → A → S → ℝ) (γ : ℝ) (P : S → A → S → ℝ)
    (v : S → ℝ) : rmdpNominalOptBellmanOp r γ P v = fun s ↦ Finset.univ.sup' Finset.univ_nonempty
      fun a ↦ ∑ s', P s a s' * (r s a s' + γ * v s') := rfl
@[simp, grind =] lemma rmdpNominalOptBellmanOp_apply [Nonempty A] (r : S → A → S → ℝ) (γ : ℝ)
    (P : S → A → S → ℝ) (v : S → ℝ) (s : S) : rmdpNominalOptBellmanOp r γ P v s =
      Finset.univ.sup' Finset.univ_nonempty fun a ↦ ∑ s', P s a s' * (r s a s' + γ * v s') := rfl
lemma rmdpNominalOptBellmanOp_le_iff [Nonempty A] (r : S → A → S → ℝ) (γ : ℝ) (P : S → A → S → ℝ)
    (v w : S → ℝ) :
    rmdpNominalOptBellmanOp r γ P v ≤ w ↔ ∀ s a, ∑ s', P s a s' * (r s a s' + γ * v s') ≤ w s :=
  ⟨fun h s a ↦ (le_sup' (f := fun b ↦ ∑ s', P s b s' * (r s b s' + γ * v s'))
      (mem_univ a)).trans (h s), fun h s ↦ sup'_le univ_nonempty _ fun a _ ↦ h s a⟩
lemma rmdpNominalOptBellmanOp_stateActionReward [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (r₀ : S → A → ℝ) (γ : ℝ) (v : S → ℝ) (s : S) :
    rmdpNominalOptBellmanOp (stateActionReward r₀) γ P v s =
      Finset.univ.sup' Finset.univ_nonempty fun a ↦ r₀ s a + γ * ∑ s', P s a s' * v s' := by
  rw [rmdpNominalOptBellmanOp_apply]; exact congr_arg (Finset.univ.sup' Finset.univ_nonempty)
    (funext fun a ↦ sum_stateActionReward_add_mul
      (isMDPTransitionKernel_iff_forall_isProbDist.mp hP s a) _ _ _ _ _)
lemma rmdpNominalBellmanOp_le_rmdpNominalOptBellmanOp [Nonempty A] (r : S → A → S → ℝ) (γ : ℝ)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (P : S → A → S → ℝ) (v : S → ℝ) :
    rmdpNominalBellmanOp r γ π P v ≤ rmdpNominalOptBellmanOp r γ P v := fun s ↦
  sum_probDist_mul_le_const (hπ s) fun a ↦
    le_sup' (f := fun b ↦ ∑ s', P s b s' * (r s b s' + γ * v s')) (mem_univ a)
/-- Existence of a deterministic stationary policy attaining `rmdpNominalOptBellmanOp`. -/
theorem exists_det_rmdpNominalBellmanOp_eq_rmdpNominalOptBellmanOp [Nonempty A] (r : S → A → S → ℝ)
    (γ : ℝ) (P : S → A → S → ℝ) (v : S → ℝ) : ∃ d : S → A,
      rmdpNominalBellmanOp r γ (detStationaryPolicy d) P v = rmdpNominalOptBellmanOp r γ P v := by
  have hex : ∀ s : S, ∃ a ∈ (univ : Finset A),
      Finset.univ.sup' Finset.univ_nonempty (fun b ↦ ∑ s', P s b s' * (r s b s' + γ * v s')) =
        ∑ s', P s a s' * (r s a s' + γ * v s') := fun s ↦
    exists_mem_eq_sup' univ_nonempty fun b ↦ ∑ s', P s b s' * (r s b s' + γ * v s')
  refine ⟨fun s ↦ (hex s).choose, funext fun s ↦ ?_⟩
  rw [rmdpNominalBellmanOp_detStationaryPolicy, rmdpNominalOptBellmanOp_apply]
  exact (hex s).choose_spec.2.symm
end NominalBellmanOperators

private lemma bddBelow_image_saStageVal {S A : Type*} [Fintype S] {Ps : Set (S → A → S → ℝ)}
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) (γ : ℝ) (v : S → ℝ) (s : S) (a : A) :
    BddBelow ((fun P ↦ ∑ s', P s a s' * (r s a s' + γ * v s')) '' Ps) := by
  refine ⟨-∑ s', |r s a s' + γ * v s'|, fun _ ⟨P, hP, h⟩ ↦ h ▸ ?_⟩
  have hp := isMDPTransitionKernel_iff_forall_isProbDist.mp (isMDPKernelSet_iff.mp hPs P hP) s a
  exact (abs_le.mp <| (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s' _ ↦ by
    rw [abs_mul, abs_of_nonneg (hp.nonneg s')]
    exact mul_le_of_le_one_left (abs_nonneg _) (hp.le_one s'))).1

section RobustBellmanOperators
variable {S A : Type*} [Fintype S] [Fintype A]
private lemma bddBelow_image_rmdpNominalBellmanOp {Ps : Set (S → A → S → ℝ)}
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) (γ : ℝ) (π : S → A → ℝ) (v : S → ℝ) (s : S) :
    BddBelow ((fun P ↦ rmdpNominalBellmanOp r γ π P v s) '' Ps) := by
  refine ⟨-∑ a, |π s a| * ∑ s', |r s a s' + γ * v s'|, fun _ ⟨P, hP, h⟩ ↦ h ▸ ?_⟩
  have hbd : |rmdpNominalBellmanOp r γ π P v s| ≤ ∑ a, |π s a| * ∑ s', |r s a s' + γ * v s'| := by
    rw [rmdpNominalBellmanOp_apply]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ ↦ ?_); rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s' _ ↦ ?_))
      (abs_nonneg _)
    have hp := isMDPTransitionKernel_iff_forall_isProbDist.mp (isMDPKernelSet_iff.mp hPs P hP) s a
    rw [abs_mul, abs_of_nonneg (hp.nonneg s')]; exact mul_le_of_le_one_left (abs_nonneg _)
      (hp.le_one s')
  exact (abs_le.mp hbd).1
/-- Robust `s`-rectangular policy Bellman operator `(T^π v)(s) = inf_{P ∈ Ps} (T^π_P v)(s)`. -/
noncomputable def rmdpSBellmanOp (Ps : Set (S → A → S → ℝ)) (r : S → A → S → ℝ) (γ : ℝ)
    (π : S → A → ℝ) (v : S → ℝ) (s : S) : ℝ :=
  sInf ((fun P ↦ rmdpNominalBellmanOp r γ π P v s) '' Ps)
lemma rmdpSBellmanOp_def (Ps : Set (S → A → S → ℝ)) (r : S → A → S → ℝ) (γ : ℝ) (π : S → A → ℝ)
    (v : S → ℝ) : rmdpSBellmanOp Ps r γ π v =
      fun s ↦ sInf ((fun P ↦ rmdpNominalBellmanOp r γ π P v s) '' Ps) := rfl
@[simp, grind =] lemma rmdpSBellmanOp_apply (Ps : Set (S → A → S → ℝ)) (r : S → A → S → ℝ)
    (γ : ℝ) (π : S → A → ℝ) (v : S → ℝ) (s : S) : rmdpSBellmanOp Ps r γ π v s =
      sInf ((fun P ↦ rmdpNominalBellmanOp r γ π P v s) '' Ps) := rfl
lemma rmdpSBellmanOp_le_nominal {Ps : Set (S → A → S → ℝ)} (hPs : IsMDPKernelSet Ps)
    (r : S → A → S → ℝ) (γ : ℝ) (π : S → A → ℝ) (v : S → ℝ) {P : S → A → S → ℝ} (hP : P ∈ Ps) :
    rmdpSBellmanOp Ps r γ π v ≤ rmdpNominalBellmanOp r γ π P v := fun s ↦
  csInf_le (bddBelow_image_rmdpNominalBellmanOp hPs r γ π v s) ⟨P, hP, rfl⟩
lemma le_rmdpSBellmanOp_iff {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) (γ : ℝ) (π : S → A → ℝ) (v w : S → ℝ) :
    w ≤ rmdpSBellmanOp Ps r γ π v ↔ ∀ P ∈ Ps, w ≤ rmdpNominalBellmanOp r γ π P v :=
  ⟨fun h P hP s ↦ (h s).trans (rmdpSBellmanOp_le_nominal hPs r γ π v hP s),
    fun h s ↦ le_csInf (hPs_ne.image _) <| by rintro _ ⟨P, hP, rfl⟩; exact h P hP s⟩
/-- Compact attainment for `rmdpSBellmanOp` at each state `s`. -/
theorem exists_eq_rmdpSBellmanOp_of_isCompact {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hc : IsCompact Ps) (r : S → A → S → ℝ) (γ : ℝ) (π : S → A → ℝ) (v : S → ℝ) (s : S) :
    ∃ P ∈ Ps, rmdpNominalBellmanOp r γ π P v s = rmdpSBellmanOp Ps r γ π v s :=
  exists_eq_sInf_of_isCompact hPs_ne hc (by simp only [rmdpNominalBellmanOp_def]; fun_prop)
/-- Invariance of `rmdpSBellmanOp` under `s`-rectangular extension `sRectExt Ps`. -/
theorem rmdpSBellmanOp_sRectExt (Ps : Set (S → A → S → ℝ)) (r : S → A → S → ℝ) (γ : ℝ)
    (π : S → A → ℝ) (v : S → ℝ) :
    rmdpSBellmanOp (sRectExt Ps) r γ π v = rmdpSBellmanOp Ps r γ π v := by
  ext s; simp only [rmdpSBellmanOp_apply]; refine congr_arg sInf (Set.ext fun y ↦ ⟨?_, ?_⟩)
  · rintro ⟨P, hP, rfl⟩; obtain ⟨Q, hQ, hQs⟩ := mem_sMarginal_iff.mp (mem_sRectExt_iff.mp hP s)
    exact ⟨Q, hQ, by simp only [rmdpNominalBellmanOp_apply, hQs]⟩
  · rintro ⟨P, hP, rfl⟩; exact ⟨P, subset_sRectExt Ps hP, rfl⟩
lemma rmdpSBellmanOp_stateActionReward {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r₀ : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : S → A → ℝ)
    (v : S → ℝ) (s : S) : rmdpSBellmanOp Ps (stateActionReward r₀) γ π v s =
      (∑ a, π s a * r₀ s a) + γ * sInf ((fun P ↦ ∑ a, π s a * ∑ s', P s a s' * v s') '' Ps) := by
  have heq : (fun P ↦ rmdpNominalBellmanOp (stateActionReward r₀) γ π P v s) '' Ps =
      (fun P ↦ (∑ a, π s a * r₀ s a) + γ * ∑ a, π s a * ∑ s', P s a s' * v s') '' Ps := by
    refine Set.EqOn.image_eq fun P hP ↦ ?_
    rw [rmdpNominalBellmanOp_stateActionReward (isMDPKernelSet_iff.mp hPs P hP)]
    simp only [mul_add, sum_add_distrib]; congr 1; rw [mul_sum]
    exact sum_congr rfl fun a _ ↦ by ring
  have hbd : BddBelow ((fun P ↦ ∑ a, π s a * ∑ s', P s a s' * v s') '' Ps) := by
    simpa [rmdpNominalBellmanOp_apply] using
      bddBelow_image_rmdpNominalBellmanOp hPs (fun _ _ _ ↦ 0) 1 π v s
  rw [rmdpSBellmanOp_apply, heq, sInf_image_add_mul_of_nonneg hPs_ne hbd _ hγ₀]
/-- Robust `sa`-rectangular policy Bellman operator
`(T̂^π v)(s) = ∑ a, π s a * inf_{P ∈ Ps} ∑ s', P s a s' * (r s a s' + γ * v s')`. -/
noncomputable def rmdpSABellmanOp (Ps : Set (S → A → S → ℝ)) (r : S → A → S → ℝ) (γ : ℝ)
    (π : S → A → ℝ) (v : S → ℝ) (s : S) : ℝ :=
  ∑ a, π s a * sInf ((fun P ↦ ∑ s', P s a s' * (r s a s' + γ * v s')) '' Ps)
lemma rmdpSABellmanOp_def (Ps : Set (S → A → S → ℝ)) (r : S → A → S → ℝ) (γ : ℝ) (π : S → A → ℝ)
    (v : S → ℝ) : rmdpSABellmanOp Ps r γ π v =
      fun s ↦ ∑ a, π s a * sInf ((fun P ↦ ∑ s', P s a s' * (r s a s' + γ * v s')) '' Ps) := rfl
@[simp, grind =] lemma rmdpSABellmanOp_apply (Ps : Set (S → A → S → ℝ)) (r : S → A → S → ℝ)
    (γ : ℝ) (π : S → A → ℝ) (v : S → ℝ) (s : S) : rmdpSABellmanOp Ps r γ π v s =
      ∑ a, π s a * sInf ((fun P ↦ ∑ s', P s a s' * (r s a s' + γ * v s')) '' Ps) := rfl
/-- For every stationary policy, `rmdpSABellmanOp` is bounded above by `rmdpSBellmanOp`. -/
theorem rmdpSABellmanOp_le_rmdpSBellmanOp {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) (γ : ℝ) {π : S → A → ℝ}
    (hπ : IsStationaryPolicy π) (v : S → ℝ) :
    rmdpSABellmanOp Ps r γ π v ≤ rmdpSBellmanOp Ps r γ π v := fun s ↦ by
  rw [rmdpSABellmanOp_apply, rmdpSBellmanOp_apply]; refine le_csInf (hPs_ne.image _) ?_
  rintro _ ⟨P, hP, rfl⟩; dsimp only; rw [rmdpNominalBellmanOp_apply]
  exact sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
    (csInf_le (bddBelow_image_saStageVal hPs r γ v s a) ⟨P, hP, rfl⟩) ((hπ s).nonneg a)
lemma rmdpSABellmanOp_detStationaryPolicy (Ps : Set (S → A → S → ℝ)) (r : S → A → S → ℝ)
    (γ : ℝ) (d : S → A) (v : S → ℝ) (s : S) : rmdpSABellmanOp Ps r γ (detStationaryPolicy d) v s =
      sInf ((fun P ↦ ∑ s', P s (d s) s' * (r s (d s) s' + γ * v s')) '' Ps) := by
  rw [rmdpSABellmanOp_apply, sum_eq_single (d s)
    (fun a _ ha ↦ by rw [detStationaryPolicy_apply_of_ne d ha.symm, zero_mul])
    (fun h ↦ absurd (mem_univ (d s)) h), detStationaryPolicy_apply_self, one_mul]
lemma rmdpSBellmanOp_detStationaryPolicy_eq_rmdpSABellmanOp (Ps : Set (S → A → S → ℝ))
    (r : S → A → S → ℝ) (γ : ℝ) (d : S → A) (v : S → ℝ) : rmdpSBellmanOp Ps r γ
      (detStationaryPolicy d) v = rmdpSABellmanOp Ps r γ (detStationaryPolicy d) v := by
  ext s; rw [rmdpSBellmanOp_apply, rmdpSABellmanOp_detStationaryPolicy]
  simp only [rmdpNominalBellmanOp_detStationaryPolicy]
/-- Compact attainment in `saRectExt Ps` for `rmdpSABellmanOp`, simultaneously across all `π`. -/
theorem exists_eq_rmdpSABellmanOp_of_isCompact {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hc : IsCompact Ps) (r : S → A → S → ℝ) (γ : ℝ) (v : S → ℝ) :
    ∃ P ∈ saRectExt Ps, ∀ π, rmdpNominalBellmanOp r γ π P v = rmdpSABellmanOp Ps r γ π v := by
  have hex : ∀ (s : S) (a : A), ∃ Q ∈ Ps, ∑ s', Q s a s' * (r s a s' + γ * v s') =
      sInf ((fun R ↦ ∑ s', R s a s' * (r s a s' + γ * v s')) '' Ps) := fun s a ↦
    exists_eq_sInf_of_isCompact hPs_ne hc (by fun_prop)
  refine ⟨fun s a ↦ (hex s a).choose s a, mem_saRectExt_iff.mpr fun s a ↦
      mem_saMarginal_iff.mpr ⟨(hex s a).choose, (hex s a).choose_spec.1, rfl⟩, fun π ↦ ?_⟩
  ext s; exact sum_congr rfl fun a _ ↦ congr_arg (π s a * ·) (hex s a).choose_spec.2
/-- Invariance of `rmdpSABellmanOp` under `(s, a)`-rectangular extension `saRectExt Ps`. -/
theorem rmdpSABellmanOp_saRectExt (Ps : Set (S → A → S → ℝ)) (r : S → A → S → ℝ) (γ : ℝ)
    (π : S → A → ℝ) (v : S → ℝ) :
    rmdpSABellmanOp (saRectExt Ps) r γ π v = rmdpSABellmanOp Ps r γ π v := by
  ext s; simp only [rmdpSABellmanOp_apply]
  refine sum_congr rfl fun a _ ↦ congr_arg (π s a * ·) <| congr_arg sInf ?_
  ext y; constructor
  · rintro ⟨P, hP, rfl⟩; obtain ⟨Q, hQ, hQsa⟩ := mem_saMarginal_iff.mp (mem_saRectExt_iff.mp hP s a)
    exact ⟨Q, hQ, by simp [hQsa]⟩
  · rintro ⟨P, hP, rfl⟩; exact ⟨P, subset_saRectExt Ps hP, rfl⟩
lemma rmdpSABellmanOp_stateActionReward {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r₀ : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : S → A → ℝ)
    (v : S → ℝ) (s : S) : rmdpSABellmanOp Ps (stateActionReward r₀) γ π v s =
      ∑ a, π s a * (r₀ s a + γ * sInf ((fun P ↦ ∑ s', P s a s' * v s') '' Ps)) := by
  refine sum_congr rfl fun a _ ↦ congr_arg (π s a * ·) ?_
  have heq : (fun P ↦ ∑ s', P s a s' * (stateActionReward r₀ s a s' + γ * v s')) '' Ps =
      (fun P ↦ r₀ s a + γ * ∑ s', P s a s' * v s') '' Ps := Set.EqOn.image_eq fun P hP ↦
    sum_stateActionReward_add_mul
      (isMDPTransitionKernel_iff_forall_isProbDist.mp (isMDPKernelSet_iff.mp hPs P hP) s a)
      r₀ γ v s a
  have hbd : BddBelow ((fun P ↦ ∑ s', P s a s' * v s') '' Ps) := by
    simpa using bddBelow_image_saStageVal hPs (fun _ _ _ ↦ 0) 1 v s a
  rw [heq, sInf_image_add_mul_of_nonneg hPs_ne hbd _ hγ₀]
/-- Robust `s`-rectangular optimal Bellman operator `(T v)(s) = sup_{π ∈ Π_S} (T^π v)(s)`. -/
noncomputable def rmdpSOptBellmanOp (Ps : Set (S → A → S → ℝ)) (r : S → A → S → ℝ) (γ : ℝ)
    (v : S → ℝ) (s : S) : ℝ :=
  sSup ((fun π ↦ rmdpSBellmanOp Ps r γ π v s) '' stationaryPolicySet S A)
lemma rmdpSOptBellmanOp_def (Ps : Set (S → A → S → ℝ)) (r : S → A → S → ℝ) (γ : ℝ) (v : S → ℝ) :
    rmdpSOptBellmanOp Ps r γ v =
      fun s ↦ sSup ((fun π ↦ rmdpSBellmanOp Ps r γ π v s) '' stationaryPolicySet S A) := rfl
@[simp, grind =] lemma rmdpSOptBellmanOp_apply (Ps : Set (S → A → S → ℝ)) (r : S → A → S → ℝ)
    (γ : ℝ) (v : S → ℝ) (s : S) : rmdpSOptBellmanOp Ps r γ v s =
      sSup ((fun π ↦ rmdpSBellmanOp Ps r γ π v s) '' stationaryPolicySet S A) := rfl
private lemma abs_rmdpSBellmanOp_le {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) (γ : ℝ) {π : S → A → ℝ}
    (hπ : IsStationaryPolicy π) (v : S → ℝ) (s : S) :
    |rmdpSBellmanOp Ps r γ π v s| ≤ ‖r‖ + |γ| * ‖v‖ := by
  have hbd : ∀ P ∈ Ps, |rmdpNominalBellmanOp r γ π P v s| ≤ ‖r‖ + |γ| * ‖v‖ := fun P hP ↦ by
    rw [rmdpNominalBellmanOp_apply]
    exact abs_sum_probDist_mul_le (hπ s) fun a ↦
      abs_sum_kernel_add_mul_le (isMDPKernelSet_iff.mp hPs P hP) r γ v s a
  rw [rmdpSBellmanOp_apply]; refine abs_le.mpr ⟨?_, ?_⟩
  · exact le_csInf (hPs_ne.image _) fun _ ⟨Q, hQ, h⟩ ↦ h ▸ (abs_le.mp (hbd Q hQ)).1
  · obtain ⟨P, hP⟩ := hPs_ne
    exact (csInf_le (bddBelow_image_rmdpNominalBellmanOp hPs r γ π v s) ⟨P, hP, rfl⟩).trans
      (abs_le.mp (hbd P hP)).2
private lemma bddAbove_image_rmdpSBellmanOp {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) (γ : ℝ) (v : S → ℝ) (s : S) :
    BddAbove ((fun π ↦ rmdpSBellmanOp Ps r γ π v s) '' stationaryPolicySet S A) :=
  ⟨‖r‖ + |γ| * ‖v‖, fun _ ⟨_, hπ, h⟩ ↦ h ▸ (abs_le.mp (abs_rmdpSBellmanOp_le hPs_ne hPs r γ
    (mem_stationaryPolicySet_iff.mp hπ) v s)).2⟩
lemma rmdpSBellmanOp_le_rmdpSOptBellmanOp {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) (γ : ℝ) {π : S → A → ℝ}
    (hπ : IsStationaryPolicy π) (v : S → ℝ) :
    rmdpSBellmanOp Ps r γ π v ≤ rmdpSOptBellmanOp Ps r γ v := fun s ↦
  le_csSup (bddAbove_image_rmdpSBellmanOp hPs_ne hPs r γ v s)
    ⟨π, mem_stationaryPolicySet_iff.mpr hπ, rfl⟩
/-- Invariance of `rmdpSOptBellmanOp` under `s`-rectangular extension `sRectExt Ps`. -/
theorem rmdpSOptBellmanOp_sRectExt (Ps : Set (S → A → S → ℝ)) (r : S → A → S → ℝ) (γ : ℝ)
    (v : S → ℝ) : rmdpSOptBellmanOp (sRectExt Ps) r γ v = rmdpSOptBellmanOp Ps r γ v := by
  ext s; simp only [rmdpSOptBellmanOp_apply, rmdpSBellmanOp_sRectExt]
/-- Quantitative `ℓ¹`-Lipschitz bound for the simplex stage functional `q ↦ inf_{P ∈ Ps} ...`. -/
theorem abs_sInf_sum_mul_sub_le {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) (γ : ℝ) (v : S → ℝ) (s : S) (q q' : A → ℝ) :
    |sInf ((fun P ↦ ∑ a, q a * ∑ s', P s a s' * (r s a s' + γ * v s')) '' Ps) -
      sInf ((fun P ↦ ∑ a, q' a * ∑ s', P s a s' * (r s a s' + γ * v s')) '' Ps)| ≤
      (‖r‖ + |γ| * ‖v‖) * ∑ a, |q a - q' a| := by
  let f : (A → ℝ) → (S → A → S → ℝ) → ℝ := fun u P ↦
    ∑ a, u a * ∑ s', P s a s' * (r s a s' + γ * v s')
  have hbd : ∀ u, BddBelow (f u '' Ps) := fun u ↦ by
    simpa [f, rmdpNominalBellmanOp_apply] using bddBelow_image_rmdpNominalBellmanOp hPs r γ
      (fun _ ↦ u) v s
  refine abs_sInf_image_sub_le hPs_ne (hbd q) (hbd q') fun P hP ↦ ?_
  calc |f q P - f q' P| = |∑ a, (q a - q' a) * ∑ s', P s a s' * (r s a s' + γ * v s')| := by
        simp only [f, ← sum_sub_distrib, sub_mul]
    _ ≤ ∑ a, |q a - q' a| * (‖r‖ + |γ| * ‖v‖) := (abs_sum_le_sum_abs _ _).trans <|
        sum_le_sum fun a _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left
            (abs_sum_kernel_add_mul_le (isMDPKernelSet_iff.mp hPs P hP) r γ v s a) (abs_nonneg _)
    _ = (‖r‖ + |γ| * ‖v‖) * ∑ a, |q a - q' a| := by rw [← sum_mul, mul_comm]
/-- Global Lipschitz continuity of the simplex stage functional `q ↦ inf_{P ∈ Ps} ...`. -/
theorem lipschitzWith_sInf_sum_mul {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) (γ : ℝ) (v : S → ℝ) (s : S) :
    LipschitzWith ⟨(‖r‖ + |γ| * ‖v‖) * (Fintype.card A : ℝ),
        mul_nonneg (add_nonneg (norm_nonneg r) (mul_nonneg (abs_nonneg γ) (norm_nonneg v)))
          (Nat.cast_nonneg _)⟩
      (fun q : A → ℝ ↦ sInf ((fun P ↦ ∑ a, q a * ∑ s', P s a s' * (r s a s' + γ * v s')) ''
        Ps)) := by
  refine LipschitzWith.of_dist_le_mul fun q q' ↦ ?_; rw [Real.dist_eq, dist_eq_norm]
  change _ ≤ ((‖r‖ + |γ| * ‖v‖) * (Fintype.card A : ℝ)) * ‖q - q'‖; rw [mul_assoc]
  refine (abs_sInf_sum_mul_sub_le hPs_ne hPs r γ v s q q').trans (mul_le_mul_of_nonneg_left ?_
    (add_nonneg (norm_nonneg r) (mul_nonneg (abs_nonneg γ) (norm_nonneg v))))
  exact (sum_le_sum fun a _ ↦ Real.norm_eq_abs (q a - q' a) ▸ norm_le_pi_norm (q - q') a).trans_eq
    (by simp)
/-- Continuity on `probDistSet A` of the simplex stage functional `q ↦ inf_{P ∈ Ps} ...`. -/
theorem continuousOn_sInf_sum_mul_probDistSet {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) (γ : ℝ) (v : S → ℝ) (s : S) :
    ContinuousOn (fun q : A → ℝ ↦
      sInf ((fun P ↦ ∑ a, q a * ∑ s', P s a s' * (r s a s' + γ * v s')) '' Ps)) (probDistSet A) :=
  (lipschitzWith_sInf_sum_mul hPs_ne hPs r γ v s).continuous.continuousOn
/-- Attainment of `rmdpSOptBellmanOp Ps r γ v` by a stationary policy `π ∈ Π_S`. -/
theorem exists_stationary_rmdpSBellmanOp_eq_rmdpSOptBellmanOp [Nonempty A]
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps)
    (r : S → A → S → ℝ) (γ : ℝ) (v : S → ℝ) :
    ∃ π, IsStationaryPolicy π ∧ rmdpSBellmanOp Ps r γ π v = rmdpSOptBellmanOp Ps r γ v := by
  have hex : ∀ s : S, ∃ q ∈ probDistSet A, IsMaxOn
      (fun q' : A → ℝ ↦ sInf ((fun P ↦ ∑ a, q' a * ∑ s', P s a s' * (r s a s' + γ * v s')) '' Ps))
      (probDistSet A) q := fun s ↦ (isCompact_probDistSet A).exists_isMaxOn
    (nonempty_probDistSet A) (continuousOn_sInf_sum_mul_probDistSet hPs_ne hPs r γ v s)
  refine ⟨fun s ↦ (hex s).choose, fun s ↦ mem_probDistSet_iff.mp (hex s).choose_spec.1,
    funext fun s ↦ le_antisymm (rmdpSBellmanOp_le_rmdpSOptBellmanOp hPs_ne hPs r γ
      (fun u ↦ mem_probDistSet_iff.mp (hex u).choose_spec.1) v s)
      (csSup_le ((nonempty_stationaryPolicySet S A).image _) ?_)⟩
  rintro _ ⟨π', hπ', rfl⟩
  exact (hex s).choose_spec.2 (mem_probDistSet_iff.mpr (mem_stationaryPolicySet_iff.mp hπ' s))
/-- Robust `sa`-rectangular optimal Bellman operator
`(T̂ v)(s) = max_{a ∈ A} inf_{P ∈ Ps} ∑ s', P s a s' * (r s a s' + γ * v s')`. -/
noncomputable def rmdpSAOptBellmanOp [Nonempty A] (Ps : Set (S → A → S → ℝ))
    (r : S → A → S → ℝ) (γ : ℝ) (v : S → ℝ) (s : S) : ℝ := Finset.univ.sup' Finset.univ_nonempty
  fun a ↦ sInf ((fun P ↦ ∑ s', P s a s' * (r s a s' + γ * v s')) '' Ps)
lemma rmdpSAOptBellmanOp_def [Nonempty A] (Ps : Set (S → A → S → ℝ)) (r : S → A → S → ℝ)
    (γ : ℝ) (v : S → ℝ) : rmdpSAOptBellmanOp Ps r γ v = fun s ↦ Finset.univ.sup'
      Finset.univ_nonempty fun a ↦ sInf ((fun P ↦ ∑ s', P s a s' * (r s a s' + γ * v s')) '' Ps) :=
  rfl
@[simp, grind =] lemma rmdpSAOptBellmanOp_apply [Nonempty A] (Ps : Set (S → A → S → ℝ))
    (r : S → A → S → ℝ) (γ : ℝ) (v : S → ℝ) (s : S) : rmdpSAOptBellmanOp Ps r γ v s =
      Finset.univ.sup' Finset.univ_nonempty
        fun a ↦ sInf ((fun P ↦ ∑ s', P s a s' * (r s a s' + γ * v s')) '' Ps) := rfl
lemma rmdpSAOptBellmanOp_le_iff [Nonempty A] (Ps : Set (S → A → S → ℝ)) (r : S → A → S → ℝ)
    (γ : ℝ) (v w : S → ℝ) : rmdpSAOptBellmanOp Ps r γ v ≤ w ↔
      ∀ s a, sInf ((fun P ↦ ∑ s', P s a s' * (r s a s' + γ * v s')) '' Ps) ≤ w s :=
  ⟨fun h s a ↦ (le_sup' (f := fun b ↦
      sInf ((fun P ↦ ∑ s', P s b s' * (r s b s' + γ * v s')) '' Ps)) (mem_univ a)).trans
      (by simpa only [rmdpSAOptBellmanOp_apply] using h s),
    fun h s ↦ by rw [rmdpSAOptBellmanOp_apply]; exact sup'_le univ_nonempty _ fun a _ ↦ h s a⟩
lemma rmdpSABellmanOp_le_rmdpSAOptBellmanOp [Nonempty A] (Ps : Set (S → A → S → ℝ))
    (r : S → A → S → ℝ) (γ : ℝ) {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (v : S → ℝ) :
    rmdpSABellmanOp Ps r γ π v ≤ rmdpSAOptBellmanOp Ps r γ v := fun s ↦ by
  rw [rmdpSABellmanOp_apply, rmdpSAOptBellmanOp_apply]
  exact sum_probDist_mul_le_const (hπ s) fun a ↦ le_sup' (f := fun b ↦
    sInf ((fun P ↦ ∑ s', P s b s' * (r s b s' + γ * v s')) '' Ps)) (mem_univ a)
/-- Existence of a deterministic stationary policy attaining `rmdpSAOptBellmanOp`. -/
theorem exists_det_rmdpSABellmanOp_eq_rmdpSAOptBellmanOp [Nonempty A] (Ps : Set (S → A → S → ℝ))
    (r : S → A → S → ℝ) (γ : ℝ) (v : S → ℝ) : ∃ d : S → A,
      rmdpSABellmanOp Ps r γ (detStationaryPolicy d) v = rmdpSAOptBellmanOp Ps r γ v := by
  let g : S → A → ℝ := fun s a ↦ sInf ((fun P ↦ ∑ s', P s a s' * (r s a s' + γ * v s')) '' Ps)
  have hex : ∀ s : S, ∃ a ∈ (univ : Finset A), univ.sup' univ_nonempty (g s) = g s a := fun s ↦
    exists_mem_eq_sup' univ_nonempty (g s)
  refine ⟨fun s ↦ (hex s).choose, funext fun s ↦ ?_⟩; rw [rmdpSABellmanOp_detStationaryPolicy,
    rmdpSAOptBellmanOp_apply]; exact (hex s).choose_spec.2.symm
/-- Supremum characterization of `rmdpSAOptBellmanOp` over all stationary policies. -/
theorem rmdpSAOptBellmanOp_eq_sSup [Nonempty A] (Ps : Set (S → A → S → ℝ)) (r : S → A → S → ℝ)
    (γ : ℝ) (v : S → ℝ) (s : S) : rmdpSAOptBellmanOp Ps r γ v s =
      sSup ((fun π ↦ rmdpSABellmanOp Ps r γ π v s) '' stationaryPolicySet S A) := by
  refine le_antisymm ?_ (csSup_le ((nonempty_stationaryPolicySet S A).image _)
    fun _ ⟨_, hπ, h⟩ ↦ h ▸ rmdpSABellmanOp_le_rmdpSAOptBellmanOp Ps r γ
      (mem_stationaryPolicySet_iff.mp hπ) v s)
  obtain ⟨d, hd⟩ := exists_det_rmdpSABellmanOp_eq_rmdpSAOptBellmanOp Ps r γ v; rw [← congr_fun hd s]
  exact le_csSup ⟨rmdpSAOptBellmanOp Ps r γ v s, fun _ ⟨_, hπ, h⟩ ↦
    h ▸ rmdpSABellmanOp_le_rmdpSAOptBellmanOp Ps r γ (mem_stationaryPolicySet_iff.mp hπ) v s⟩
    ⟨detStationaryPolicy d,
      mem_stationaryPolicySet_iff.mpr (isStationaryPolicy_detStationaryPolicy d), rfl⟩
/-- Pointwise inequality `rmdpSAOptBellmanOp ≤ rmdpSOptBellmanOp`. -/
theorem rmdpSAOptBellmanOp_le_rmdpSOptBellmanOp [Nonempty A] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) (γ : ℝ) (v : S → ℝ) :
    rmdpSAOptBellmanOp Ps r γ v ≤ rmdpSOptBellmanOp Ps r γ v := by
  obtain ⟨d, hd⟩ := exists_det_rmdpSABellmanOp_eq_rmdpSAOptBellmanOp Ps r γ v
  rw [← hd, ← rmdpSBellmanOp_detStationaryPolicy_eq_rmdpSABellmanOp]
  exact rmdpSBellmanOp_le_rmdpSOptBellmanOp hPs_ne hPs r γ
    (isStationaryPolicy_detStationaryPolicy d) v
/-- Invariance of `rmdpSAOptBellmanOp` under `(s, a)`-rectangular extension `saRectExt Ps`. -/
theorem rmdpSAOptBellmanOp_saRectExt [Nonempty A] (Ps : Set (S → A → S → ℝ)) (r : S → A → S → ℝ)
    (γ : ℝ) (v : S → ℝ) :
    rmdpSAOptBellmanOp (saRectExt Ps) r γ v = rmdpSAOptBellmanOp Ps r γ v := by
  ext s; simp only [rmdpSAOptBellmanOp_eq_sSup, rmdpSABellmanOp_saRectExt]
lemma rmdpSAOptBellmanOp_stateActionReward [Nonempty A] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) (r₀ : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (v : S → ℝ) (s : S) : rmdpSAOptBellmanOp Ps (stateActionReward r₀) γ v s =
      Finset.univ.sup' Finset.univ_nonempty
        fun a ↦ r₀ s a + γ * sInf ((fun P ↦ ∑ s', P s a s' * v s') '' Ps) := by
  rw [rmdpSAOptBellmanOp_apply]; refine congr_arg (Finset.univ.sup' Finset.univ_nonempty)
    (funext fun a ↦ ?_); have h1 := rmdpSABellmanOp_stateActionReward hPs_ne hPs r₀ hγ₀
    (detStationaryPolicy (fun _ ↦ a)) v s
  rw [rmdpSABellmanOp_detStationaryPolicy, sum_eq_single a (fun b _ hb ↦ by
      rw [detStationaryPolicy_apply_of_ne _ hb.symm, zero_mul])
      (fun h ↦ absurd (mem_univ a) h), detStationaryPolicy_apply_self, one_mul] at h1; exact h1
end RobustBellmanOperators

/-! ### Monotonicity, Shift Equivariance, Contractions, and Fixed Points -/

section ContractionAndValues
variable {S A : Type*} [Fintype S] [Fintype A]
/-- Monotonicity of `rmdpNominalBellmanOp` for `γ ≥ 0`. -/
theorem rmdpNominalBellmanOp_mono (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) {π : S → A → ℝ}
    (hπ : IsStationaryPolicy π) {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) :
    Monotone (rmdpNominalBellmanOp r γ π P) := fun v w hvw s ↦
  sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
    (sum_le_sum fun s' _ ↦ by have h1 := hP.nonneg s a s'; have h2 := hvw s'; gcongr)
    ((hπ s).nonneg a)
/-- Constant-shift equivariance of `rmdpNominalBellmanOp`. -/
theorem rmdpNominalBellmanOp_add_const (r : S → A → S → ℝ) (γ : ℝ) {π : S → A → ℝ}
    (hπ : IsStationaryPolicy π) {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (v : S → ℝ) (c : ℝ) : rmdpNominalBellmanOp r γ π P (v + Function.const S c) =
      rmdpNominalBellmanOp r γ π P v + Function.const S (γ * c) := by
  ext s; simp only [rmdpNominalBellmanOp_apply, Pi.add_apply, Function.const_apply]
  simp_rw [sum_kernel_add_const hP r γ v c s, mul_add, sum_add_distrib, ← sum_mul,
    (hπ s).sum_eq_one, one_mul]
lemma norm_rmdpNominalBellmanOp_sub_le (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (v w : S → ℝ) :
    ‖rmdpNominalBellmanOp r γ π P v - rmdpNominalBellmanOp r γ π P w‖ ≤ γ * ‖v - w‖ :=
  norm_op_sub_le_of_mono_add_const hγ₀ (rmdpNominalBellmanOp_mono r hγ₀ hπ hP)
    (rmdpNominalBellmanOp_add_const r γ hπ hP) v w
/-- Contraction property of `rmdpNominalBellmanOp` for `0 ≤ γ < 1`. -/
theorem contractingWith_rmdpNominalBellmanOp (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {π : S → A → ℝ} (hπ : IsStationaryPolicy π) {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (rmdpNominalBellmanOp r γ π P) :=
  contractingWith_of_norm_sub_le hγ₀ hγ₁ (norm_rmdpNominalBellmanOp_sub_le r hγ₀ hπ hP)
/-- Guarded nominal stationary policy value `v^{π, P}`. -/
noncomputable def rmdpNominalValue (r : S → A → S → ℝ) (γ : ℝ) (π : S → A → ℝ)
    (P : S → A → S → ℝ) : S → ℝ := by
  classical
  exact if h : IsStationaryPolicy π ∧ IsMDPTransitionKernel P ∧ 0 ≤ γ ∧ γ < 1 then
    (contractingWith_rmdpNominalBellmanOp r h.2.2.1 h.2.2.2 h.1 h.2.1).fixedPoint
      (rmdpNominalBellmanOp r γ π P) else 0
lemma rmdpNominalValue_of_not (r : S → A → S → ℝ) (γ : ℝ) (π : S → A → ℝ) (P : S → A → S → ℝ)
    (h : ¬ (IsStationaryPolicy π ∧ IsMDPTransitionKernel P ∧ 0 ≤ γ ∧ γ < 1)) :
    rmdpNominalValue r γ π P = 0 := dite_eq_right h
/-- Fixed-point equation `T^π_P v^{π, P} = v^{π, P}`. -/
theorem rmdpNominalBellmanOp_rmdpNominalValue (r : S → A → S → ℝ) {γ : ℝ} {π : S → A → ℝ}
    {P : S → A → S → ℝ} (hπ : IsStationaryPolicy π) (hP : IsMDPTransitionKernel P)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    rmdpNominalBellmanOp r γ π P (rmdpNominalValue r γ π P) = rmdpNominalValue r γ π P := by
  rw [rmdpNominalValue, dite_eq_left ⟨hπ, hP, hγ₀, hγ₁⟩]
  exact (contractingWith_rmdpNominalBellmanOp r hγ₀ hγ₁ hπ hP).fixedPoint_isFixedPt
/-- Uniqueness of the nominal Bellman fixed point. -/
theorem eq_rmdpNominalValue_of_fixedPt (r : S → A → S → ℝ) {γ : ℝ} {π : S → A → ℝ}
    {P : S → A → S → ℝ} (hπ : IsStationaryPolicy π) (hP : IsMDPTransitionKernel P)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {v : S → ℝ} (hv : rmdpNominalBellmanOp r γ π P v = v) :
    v = rmdpNominalValue r γ π P := by
  rw [rmdpNominalValue, dite_eq_left ⟨hπ, hP, hγ₀, hγ₁⟩]
  exact (contractingWith_rmdpNominalBellmanOp r hγ₀ hγ₁ hπ hP).fixedPoint_unique hv
/-- Value-iteration convergence for `rmdpNominalBellmanOp`. -/
theorem tendsto_iterate_rmdpNominalBellmanOp (r : S → A → S → ℝ) {γ : ℝ} {π : S → A → ℝ}
    {P : S → A → S → ℝ} (hπ : IsStationaryPolicy π) (hP : IsMDPTransitionKernel P)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (v₀ : S → ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ (rmdpNominalBellmanOp r γ π P)^[n] v₀) Filter.atTop
      (𝓝 (rmdpNominalValue r γ π P)) := by
  rw [rmdpNominalValue, dite_eq_left ⟨hπ, hP, hγ₀, hγ₁⟩]
  exact (contractingWith_rmdpNominalBellmanOp r hγ₀ hγ₁ hπ hP).tendsto_iterate_fixedPoint v₀
/-- Approximate superharmonic verification principle for `rmdpNominalValue`. -/
theorem rmdpNominalValue_le_of_op_le_add_const (r : S → A → S → ℝ) {γ : ℝ} {π : S → A → ℝ}
    {P : S → A → S → ℝ} (hπ : IsStationaryPolicy π) (hP : IsMDPTransitionKernel P)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {v : S → ℝ} {c : ℝ}
    (hv : rmdpNominalBellmanOp r γ π P v ≤ v + Function.const S c) :
    rmdpNominalValue r γ π P ≤ v + Function.const S (c / (1 - γ)) := by
  rw [rmdpNominalValue, dite_eq_left ⟨hπ, hP, hγ₀, hγ₁⟩]
  exact fixedPoint_le_add_const_of_op_le_add_const hγ₀ hγ₁
    (rmdpNominalBellmanOp_mono r hγ₀ hπ hP) (rmdpNominalBellmanOp_add_const r γ hπ hP) _ hv
/-- Superharmonic verification principle for `rmdpNominalValue`. -/
theorem rmdpNominalValue_le_of_op_le (r : S → A → S → ℝ) {γ : ℝ} {π : S → A → ℝ}
    {P : S → A → S → ℝ} (hπ : IsStationaryPolicy π) (hP : IsMDPTransitionKernel P)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {v : S → ℝ} (hv : rmdpNominalBellmanOp r γ π P v ≤ v) :
    rmdpNominalValue r γ π P ≤ v := by
  rw [rmdpNominalValue, dite_eq_left ⟨hπ, hP, hγ₀, hγ₁⟩]
  exact fixedPoint_le_of_op_le (rmdpNominalBellmanOp_mono r hγ₀ hπ hP) _ hv
/-- Subharmonic verification principle for `rmdpNominalValue`. -/
theorem le_rmdpNominalValue_of_le_op (r : S → A → S → ℝ) {γ : ℝ} {π : S → A → ℝ}
    {P : S → A → S → ℝ} (hπ : IsStationaryPolicy π) (hP : IsMDPTransitionKernel P)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {v : S → ℝ} (hv : v ≤ rmdpNominalBellmanOp r γ π P v) :
    v ≤ rmdpNominalValue r γ π P := by
  rw [rmdpNominalValue, dite_eq_left ⟨hπ, hP, hγ₀, hγ₁⟩]
  exact le_fixedPoint_of_le_op (rmdpNominalBellmanOp_mono r hγ₀ hπ hP) _ hv
/-- Uniform supremum-norm bound `‖v^{π, P}‖ ≤ ‖r‖ / (1 - γ)`. -/
theorem norm_rmdpNominalValue_le (r : S → A → S → ℝ) {γ : ℝ} {π : S → A → ℝ}
    {P : S → A → S → ℝ} (hπ : IsStationaryPolicy π) (hP : IsMDPTransitionKernel P)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : ‖rmdpNominalValue r γ π P‖ ≤ ‖r‖ / (1 - γ) :=
  norm_fixedPoint_le_of_norm_zero hγ₁ (rmdpNominalBellmanOp_rmdpNominalValue r hπ hP hγ₀ hγ₁)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg r)).mpr fun s ↦ by
      rw [Real.norm_eq_abs, rmdpNominalBellmanOp_apply]
      exact abs_sum_probDist_mul_le (hπ s) fun a ↦ by
        simpa using abs_sum_kernel_add_mul_le hP r γ 0 s a)
    (norm_rmdpNominalBellmanOp_sub_le r hγ₀ hπ hP)
/-- Monotonicity of `rmdpNominalOptBellmanOp` for `γ ≥ 0`. -/
theorem rmdpNominalOptBellmanOp_mono [Nonempty A] (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) :
    Monotone (rmdpNominalOptBellmanOp r γ P) := fun v w hvw s ↦ sup'_le univ_nonempty _ fun a _ ↦
  (sum_le_sum fun s' _ ↦ by have h1 := hP.nonneg s a s'; have h2 := hvw s'; gcongr).trans
    (le_sup' (f := fun b ↦ ∑ s', P s b s' * (r s b s' + γ * w s')) (mem_univ a))
/-- Constant-shift equivariance of `rmdpNominalOptBellmanOp`. -/
theorem rmdpNominalOptBellmanOp_add_const [Nonempty A] (r : S → A → S → ℝ) (γ : ℝ)
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (v : S → ℝ) (c : ℝ) :
    rmdpNominalOptBellmanOp r γ P (v + Function.const S c) =
      rmdpNominalOptBellmanOp r γ P v + Function.const S (γ * c) := by
  ext s; simp only [rmdpNominalOptBellmanOp_apply, Pi.add_apply, Function.const_apply]
  simp_rw [sum_kernel_add_const hP r γ v c s]
  exact sup'_add_const (fun a ↦ ∑ s', P s a s' * (r s a s' + γ * v s')) (γ * c)
lemma norm_rmdpNominalOptBellmanOp_sub_le [Nonempty A] (r : S → A → S → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (v w : S → ℝ) :
    ‖rmdpNominalOptBellmanOp r γ P v - rmdpNominalOptBellmanOp r γ P w‖ ≤ γ * ‖v - w‖ :=
  norm_op_sub_le_of_mono_add_const hγ₀ (rmdpNominalOptBellmanOp_mono r hγ₀ hP)
    (rmdpNominalOptBellmanOp_add_const r γ hP) v w
/-- Contraction property of `rmdpNominalOptBellmanOp` for `0 ≤ γ < 1`. -/
theorem contractingWith_rmdpNominalOptBellmanOp [Nonempty A] (r : S → A → S → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (rmdpNominalOptBellmanOp r γ P) :=
  contractingWith_of_norm_sub_le hγ₀ hγ₁ (norm_rmdpNominalOptBellmanOp_sub_le r hγ₀ hP)
/-- Guarded nominal optimal value `v^*_P`. -/
noncomputable def rmdpNominalOptValue [Nonempty A] (r : S → A → S → ℝ) (γ : ℝ)
    (P : S → A → S → ℝ) : S → ℝ := by
  classical
  exact if h : IsMDPTransitionKernel P ∧ 0 ≤ γ ∧ γ < 1 then
    (contractingWith_rmdpNominalOptBellmanOp r h.2.1 h.2.2 h.1).fixedPoint
      (rmdpNominalOptBellmanOp r γ P) else 0
lemma rmdpNominalOptValue_of_not [Nonempty A] (r : S → A → S → ℝ) (γ : ℝ) (P : S → A → S → ℝ)
    (h : ¬ (IsMDPTransitionKernel P ∧ 0 ≤ γ ∧ γ < 1)) : rmdpNominalOptValue r γ P = 0 :=
  dite_eq_right h
/-- Fixed-point equation `T^*_P v^*_P = v^*_P`. -/
theorem rmdpNominalOptBellmanOp_rmdpNominalOptValue [Nonempty A] (r : S → A → S → ℝ) {γ : ℝ}
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    rmdpNominalOptBellmanOp r γ P (rmdpNominalOptValue r γ P) = rmdpNominalOptValue r γ P := by
  rw [rmdpNominalOptValue, dite_eq_left ⟨hP, hγ₀, hγ₁⟩]
  exact (contractingWith_rmdpNominalOptBellmanOp r hγ₀ hγ₁ hP).fixedPoint_isFixedPt
/-- Uniqueness of the nominal optimal Bellman fixed point. -/
theorem eq_rmdpNominalOptValue_of_fixedPt [Nonempty A] (r : S → A → S → ℝ) {γ : ℝ}
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {v : S → ℝ}
    (hv : rmdpNominalOptBellmanOp r γ P v = v) : v = rmdpNominalOptValue r γ P := by
  rw [rmdpNominalOptValue, dite_eq_left ⟨hP, hγ₀, hγ₁⟩]
  exact (contractingWith_rmdpNominalOptBellmanOp r hγ₀ hγ₁ hP).fixedPoint_unique hv
/-- Monotonicity of `rmdpSBellmanOp` for `γ ≥ 0`. -/
theorem rmdpSBellmanOp_mono {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) {π : S → A → ℝ}
    (hπ : IsStationaryPolicy π) : Monotone (rmdpSBellmanOp Ps r γ π) := fun v _ hvw s ↦
  le_csInf (hPs_ne.image _) fun _ ⟨P, hP, h⟩ ↦ h ▸
    (rmdpSBellmanOp_le_nominal hPs r γ π v hP s).trans
      (rmdpNominalBellmanOp_mono r hγ₀ hπ (isMDPKernelSet_iff.mp hPs P hP) hvw s)
/-- Constant-shift equivariance of `rmdpSBellmanOp`. -/
theorem rmdpSBellmanOp_add_const {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) (γ : ℝ) {π : S → A → ℝ}
    (hπ : IsStationaryPolicy π) (v : S → ℝ) (c : ℝ) :
    rmdpSBellmanOp Ps r γ π (v + Function.const S c) =
      rmdpSBellmanOp Ps r γ π v + Function.const S (γ * c) := by
  ext s; have heq : (fun P ↦ rmdpNominalBellmanOp r γ π P (v + Function.const S c) s) '' Ps =
      (fun P ↦ rmdpNominalBellmanOp r γ π P v s + γ * c) '' Ps := Set.EqOn.image_eq fun P hP ↦ by
    simpa only [Pi.add_apply, Function.const_apply] using
      congr_fun (rmdpNominalBellmanOp_add_const r γ hπ (isMDPKernelSet_iff.mp hPs P hP) v c) s
  rw [rmdpSBellmanOp_apply, heq, sInf_image_add_const hPs_ne
    (bddBelow_image_rmdpNominalBellmanOp hPs r γ π v s)]; rfl
lemma norm_rmdpSBellmanOp_sub_le {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) {π : S → A → ℝ}
    (hπ : IsStationaryPolicy π) (v w : S → ℝ) :
    ‖rmdpSBellmanOp Ps r γ π v - rmdpSBellmanOp Ps r γ π w‖ ≤ γ * ‖v - w‖ :=
  norm_op_sub_le_of_mono_add_const hγ₀ (rmdpSBellmanOp_mono hPs_ne hPs r hγ₀ hπ)
    (rmdpSBellmanOp_add_const hPs_ne hPs r γ hπ) v w
/-- Contraction property of `rmdpSBellmanOp` for `0 ≤ γ < 1`. -/
theorem contractingWith_rmdpSBellmanOp {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (rmdpSBellmanOp Ps r γ π) :=
  contractingWith_of_norm_sub_le hγ₀ hγ₁ (norm_rmdpSBellmanOp_sub_le hPs_ne hPs r hγ₀ hπ)
/-- Guarded robust `s`-rectangular policy value `u^π`. -/
noncomputable def rmdpSValue (Ps : Set (S → A → S → ℝ)) (r : S → A → S → ℝ) (γ : ℝ)
    (π : S → A → ℝ) : S → ℝ := by
  classical
  exact if h : Ps.Nonempty ∧ IsMDPKernelSet Ps ∧ IsStationaryPolicy π ∧ 0 ≤ γ ∧ γ < 1 then
    (contractingWith_rmdpSBellmanOp h.1 h.2.1 r h.2.2.2.1 h.2.2.2.2 h.2.2.1).fixedPoint
      (rmdpSBellmanOp Ps r γ π) else 0
lemma rmdpSValue_of_not (Ps : Set (S → A → S → ℝ)) (r : S → A → S → ℝ) (γ : ℝ) (π : S → A → ℝ)
    (h : ¬ (Ps.Nonempty ∧ IsMDPKernelSet Ps ∧ IsStationaryPolicy π ∧ 0 ≤ γ ∧ γ < 1)) :
    rmdpSValue Ps r γ π = 0 := dite_eq_right h
/-- Fixed-point equation `T^π u^π = u^π`. -/
theorem rmdpSBellmanOp_rmdpSValue {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) :
    rmdpSBellmanOp Ps r γ π (rmdpSValue Ps r γ π) = rmdpSValue Ps r γ π := by
  rw [rmdpSValue, dite_eq_left ⟨hPs_ne, hPs, hπ, hγ₀, hγ₁⟩]
  exact (contractingWith_rmdpSBellmanOp hPs_ne hPs r hγ₀ hγ₁ hπ).fixedPoint_isFixedPt
/-- Uniqueness of the `s`-rectangular policy Bellman fixed point. -/
theorem eq_rmdpSValue_of_fixedPt {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) {v : S → ℝ}
    (hv : rmdpSBellmanOp Ps r γ π v = v) : v = rmdpSValue Ps r γ π := by
  rw [rmdpSValue, dite_eq_left ⟨hPs_ne, hPs, hπ, hγ₀, hγ₁⟩]
  exact (contractingWith_rmdpSBellmanOp hPs_ne hPs r hγ₀ hγ₁ hπ).fixedPoint_unique hv
/-- Superharmonic verification principle for `rmdpSValue`. -/
theorem rmdpSValue_le_of_op_le {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) {v : S → ℝ}
    (hv : rmdpSBellmanOp Ps r γ π v ≤ v) : rmdpSValue Ps r γ π ≤ v := by
  rw [rmdpSValue, dite_eq_left ⟨hPs_ne, hPs, hπ, hγ₀, hγ₁⟩]
  exact fixedPoint_le_of_op_le (rmdpSBellmanOp_mono hPs_ne hPs r hγ₀ hπ) _ hv
/-- Subharmonic verification principle for `rmdpSValue`. -/
theorem le_rmdpSValue_of_le_op {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) {v : S → ℝ}
    (hv : v ≤ rmdpSBellmanOp Ps r γ π v) : v ≤ rmdpSValue Ps r γ π := by
  rw [rmdpSValue, dite_eq_left ⟨hPs_ne, hPs, hπ, hγ₀, hγ₁⟩]
  exact le_fixedPoint_of_le_op (rmdpSBellmanOp_mono hPs_ne hPs r hγ₀ hπ) _ hv
/-- Uniform supremum-norm bound `‖u^π‖ ≤ ‖r‖ / (1 - γ)`. -/
theorem norm_rmdpSValue_le {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) : ‖rmdpSValue Ps r γ π‖ ≤ ‖r‖ / (1 - γ) :=
  norm_fixedPoint_le_of_norm_zero hγ₁ (rmdpSBellmanOp_rmdpSValue hPs_ne hPs r hγ₀ hγ₁ hπ)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg r)).mpr fun s ↦ by
      simpa using abs_rmdpSBellmanOp_le hPs_ne hPs r γ hπ 0 s)
    (norm_rmdpSBellmanOp_sub_le hPs_ne hPs r hγ₀ hπ)
/-- Monotonicity of `rmdpSABellmanOp` for `γ ≥ 0`. -/
theorem rmdpSABellmanOp_mono {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) {π : S → A → ℝ}
    (hπ : IsStationaryPolicy π) : Monotone (rmdpSABellmanOp Ps r γ π) := fun v w hvw s ↦
  sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (le_csInf (hPs_ne.image _) fun _ ⟨P, hP, h⟩ ↦
    h ▸ (csInf_le (bddBelow_image_saStageVal hPs r γ v s a) ⟨P, hP, rfl⟩).trans
      (sum_le_sum fun s' _ ↦ by have h1 := hPs.nonneg hP s a s'; have h2 := hvw s'; gcongr))
    ((hπ s).nonneg a)
/-- Constant-shift equivariance of `rmdpSABellmanOp`. -/
theorem rmdpSABellmanOp_add_const {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) (γ : ℝ) {π : S → A → ℝ}
    (hπ : IsStationaryPolicy π) (v : S → ℝ) (c : ℝ) :
    rmdpSABellmanOp Ps r γ π (v + Function.const S c) =
      rmdpSABellmanOp Ps r γ π v + Function.const S (γ * c) := by
  ext s; have hterm : ∀ a, sInf ((fun P ↦ ∑ s', P s a s' * (r s a s' + γ * (v s' + c))) '' Ps) =
      sInf ((fun P ↦ ∑ s', P s a s' * (r s a s' + γ * v s')) '' Ps) + γ * c := fun a ↦ by
    have heq : (fun P ↦ ∑ s', P s a s' * (r s a s' + γ * (v s' + c))) '' Ps =
        (fun P ↦ (∑ s', P s a s' * (r s a s' + γ * v s')) + γ * c) '' Ps :=
      Set.EqOn.image_eq fun P hP ↦ sum_kernel_add_const (isMDPKernelSet_iff.mp hPs P hP) r γ v c s a
    rw [heq, sInf_image_add_const hPs_ne (bddBelow_image_saStageVal hPs r γ v s a)]
  simp only [rmdpSABellmanOp_apply, Pi.add_apply, Function.const_apply]
  simp_rw [hterm, mul_add, sum_add_distrib, ← sum_mul, (hπ s).sum_eq_one, one_mul]
lemma norm_rmdpSABellmanOp_sub_le {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) {π : S → A → ℝ}
    (hπ : IsStationaryPolicy π) (v w : S → ℝ) :
    ‖rmdpSABellmanOp Ps r γ π v - rmdpSABellmanOp Ps r γ π w‖ ≤ γ * ‖v - w‖ :=
  norm_op_sub_le_of_mono_add_const hγ₀ (rmdpSABellmanOp_mono hPs_ne hPs r hγ₀ hπ)
    (rmdpSABellmanOp_add_const hPs_ne hPs r γ hπ) v w
/-- Contraction property of `rmdpSABellmanOp` for `0 ≤ γ < 1`. -/
theorem contractingWith_rmdpSABellmanOp {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (rmdpSABellmanOp Ps r γ π) :=
  contractingWith_of_norm_sub_le hγ₀ hγ₁ (norm_rmdpSABellmanOp_sub_le hPs_ne hPs r hγ₀ hπ)
/-- Guarded robust `sa`-rectangular policy value `û^π`. -/
noncomputable def rmdpSAValue (Ps : Set (S → A → S → ℝ)) (r : S → A → S → ℝ) (γ : ℝ)
    (π : S → A → ℝ) : S → ℝ := by
  classical
  exact if h : Ps.Nonempty ∧ IsMDPKernelSet Ps ∧ IsStationaryPolicy π ∧ 0 ≤ γ ∧ γ < 1 then
    (contractingWith_rmdpSABellmanOp h.1 h.2.1 r h.2.2.2.1 h.2.2.2.2 h.2.2.1).fixedPoint
      (rmdpSABellmanOp Ps r γ π) else 0
lemma rmdpSAValue_of_not (Ps : Set (S → A → S → ℝ)) (r : S → A → S → ℝ) (γ : ℝ) (π : S → A → ℝ)
    (h : ¬ (Ps.Nonempty ∧ IsMDPKernelSet Ps ∧ IsStationaryPolicy π ∧ 0 ≤ γ ∧ γ < 1)) :
    rmdpSAValue Ps r γ π = 0 := dite_eq_right h
/-- Fixed-point equation `T̂^π û^π = û^π`. -/
theorem rmdpSABellmanOp_rmdpSAValue {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) :
    rmdpSABellmanOp Ps r γ π (rmdpSAValue Ps r γ π) = rmdpSAValue Ps r γ π := by
  rw [rmdpSAValue, dite_eq_left ⟨hPs_ne, hPs, hπ, hγ₀, hγ₁⟩]
  exact (contractingWith_rmdpSABellmanOp hPs_ne hPs r hγ₀ hγ₁ hπ).fixedPoint_isFixedPt
/-- Uniqueness of the `sa`-rectangular policy Bellman fixed point. -/
theorem eq_rmdpSAValue_of_fixedPt {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) {v : S → ℝ}
    (hv : rmdpSABellmanOp Ps r γ π v = v) : v = rmdpSAValue Ps r γ π := by
  rw [rmdpSAValue, dite_eq_left ⟨hPs_ne, hPs, hπ, hγ₀, hγ₁⟩]
  exact (contractingWith_rmdpSABellmanOp hPs_ne hPs r hγ₀ hγ₁ hπ).fixedPoint_unique hv
/-- Superharmonic verification principle for `rmdpSAValue`. -/
theorem rmdpSAValue_le_of_op_le {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) {v : S → ℝ}
    (hv : rmdpSABellmanOp Ps r γ π v ≤ v) : rmdpSAValue Ps r γ π ≤ v := by
  rw [rmdpSAValue, dite_eq_left ⟨hPs_ne, hPs, hπ, hγ₀, hγ₁⟩]
  exact fixedPoint_le_of_op_le (rmdpSABellmanOp_mono hPs_ne hPs r hγ₀ hπ) _ hv
/-- Subharmonic verification principle for `rmdpSAValue`. -/
theorem le_rmdpSAValue_of_le_op {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) {v : S → ℝ}
    (hv : v ≤ rmdpSABellmanOp Ps r γ π v) : v ≤ rmdpSAValue Ps r γ π := by
  rw [rmdpSAValue, dite_eq_left ⟨hPs_ne, hPs, hπ, hγ₀, hγ₁⟩]
  exact le_fixedPoint_of_le_op (rmdpSABellmanOp_mono hPs_ne hPs r hγ₀ hπ) _ hv
/-- For deterministic stationary policies, `rmdpSValue` agrees with `rmdpSAValue`. -/
theorem rmdpSValue_detStationaryPolicy_eq_rmdpSAValue (Ps : Set (S → A → S → ℝ))
    (r : S → A → S → ℝ) (γ : ℝ) (d : S → A) :
    rmdpSValue Ps r γ (detStationaryPolicy d) = rmdpSAValue Ps r γ (detStationaryPolicy d) := by
  by_cases h : Ps.Nonempty ∧ IsMDPKernelSet Ps ∧ IsStationaryPolicy (detStationaryPolicy d) ∧
      0 ≤ γ ∧ γ < 1
  · obtain ⟨hPs_ne, hPs, hd, hγ₀, hγ₁⟩ := h
    symm; refine eq_rmdpSValue_of_fixedPt hPs_ne hPs r hγ₀ hγ₁ hd ?_
    rw [rmdpSBellmanOp_detStationaryPolicy_eq_rmdpSABellmanOp,
      rmdpSABellmanOp_rmdpSAValue hPs_ne hPs r hγ₀ hγ₁ hd]
  · rw [rmdpSValue_of_not Ps r γ _ h, rmdpSAValue_of_not Ps r γ _ h]
/-- Monotonicity of `rmdpSOptBellmanOp` for `γ ≥ 0`. -/
theorem rmdpSOptBellmanOp_mono {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) :
    Monotone (rmdpSOptBellmanOp Ps r γ) := fun v w hvw s ↦ by
  by_cases hne : (stationaryPolicySet S A).Nonempty
  · refine csSup_le (hne.image _) ?_; rintro _ ⟨π, hπ, rfl⟩
    exact (rmdpSBellmanOp_mono hPs_ne hPs r hγ₀ (mem_stationaryPolicySet_iff.mp hπ) hvw s).trans
      (rmdpSBellmanOp_le_rmdpSOptBellmanOp hPs_ne hPs r γ (mem_stationaryPolicySet_iff.mp hπ) w s)
  · rw [Set.not_nonempty_iff_eq_empty] at hne; simp [rmdpSOptBellmanOp_apply, hne]
/-- Constant-shift equivariance of `rmdpSOptBellmanOp`. -/
theorem rmdpSOptBellmanOp_add_const [Nonempty A] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) (γ : ℝ) (v : S → ℝ)
    (c : ℝ) : rmdpSOptBellmanOp Ps r γ (v + Function.const S c) =
      rmdpSOptBellmanOp Ps r γ v + Function.const S (γ * c) := by
  ext s; have heq : (fun π ↦ rmdpSBellmanOp Ps r γ π (v + Function.const S c) s) ''
      stationaryPolicySet S A =
      (fun π ↦ rmdpSBellmanOp Ps r γ π v s + γ * c) '' stationaryPolicySet S A :=
    Set.EqOn.image_eq fun π hπ ↦ by
      simpa only [Pi.add_apply, Function.const_apply] using
        congr_fun (rmdpSBellmanOp_add_const hPs_ne hPs r γ
          (mem_stationaryPolicySet_iff.mp hπ) v c) s
  rw [rmdpSOptBellmanOp_apply, heq, sSup_image_add_const (nonempty_stationaryPolicySet S A)
    (bddAbove_image_rmdpSBellmanOp hPs_ne hPs r γ v s)]; rfl
lemma norm_rmdpSOptBellmanOp_sub_le [Nonempty A] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (v w : S → ℝ) : ‖rmdpSOptBellmanOp Ps r γ v - rmdpSOptBellmanOp Ps r γ w‖ ≤ γ * ‖v - w‖ :=
  norm_op_sub_le_of_mono_add_const hγ₀ (rmdpSOptBellmanOp_mono hPs_ne hPs r hγ₀)
    (rmdpSOptBellmanOp_add_const hPs_ne hPs r γ) v w
/-- Contraction property of `rmdpSOptBellmanOp` for `0 ≤ γ < 1`. -/
theorem contractingWith_rmdpSOptBellmanOp [Nonempty A] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) : ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (rmdpSOptBellmanOp Ps r γ) :=
  contractingWith_of_norm_sub_le hγ₀ hγ₁ (norm_rmdpSOptBellmanOp_sub_le hPs_ne hPs r hγ₀)
/-- Guarded robust `s`-rectangular optimal value `u^*`. -/
noncomputable def rmdpSOptValue [Nonempty A] (Ps : Set (S → A → S → ℝ)) (r : S → A → S → ℝ)
    (γ : ℝ) : S → ℝ := by
  classical
  exact if h : Ps.Nonempty ∧ IsMDPKernelSet Ps ∧ 0 ≤ γ ∧ γ < 1 then
    (contractingWith_rmdpSOptBellmanOp h.1 h.2.1 r h.2.2.1 h.2.2.2).fixedPoint
      (rmdpSOptBellmanOp Ps r γ) else 0
lemma rmdpSOptValue_of_not [Nonempty A] (Ps : Set (S → A → S → ℝ)) (r : S → A → S → ℝ) (γ : ℝ)
    (h : ¬ (Ps.Nonempty ∧ IsMDPKernelSet Ps ∧ 0 ≤ γ ∧ γ < 1)) : rmdpSOptValue Ps r γ = 0 :=
  dite_eq_right h
/-- Fixed-point equation `T u^* = u^*`. -/
theorem rmdpSOptBellmanOp_rmdpSOptValue [Nonempty A] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) : rmdpSOptBellmanOp Ps r γ (rmdpSOptValue Ps r γ) = rmdpSOptValue Ps r γ := by
  rw [rmdpSOptValue, dite_eq_left ⟨hPs_ne, hPs, hγ₀, hγ₁⟩]
  exact (contractingWith_rmdpSOptBellmanOp hPs_ne hPs r hγ₀ hγ₁).fixedPoint_isFixedPt
/-- Uniqueness of the `s`-rectangular optimal Bellman fixed point. -/
theorem eq_rmdpSOptValue_of_fixedPt [Nonempty A] {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {v : S → ℝ} (hv : rmdpSOptBellmanOp Ps r γ v = v) : v = rmdpSOptValue Ps r γ := by
  rw [rmdpSOptValue, dite_eq_left ⟨hPs_ne, hPs, hγ₀, hγ₁⟩]
  exact (contractingWith_rmdpSOptBellmanOp hPs_ne hPs r hγ₀ hγ₁).fixedPoint_unique hv
/-- Monotonicity of `rmdpSAOptBellmanOp` for `γ ≥ 0`. -/
theorem rmdpSAOptBellmanOp_mono [Nonempty A] {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) :
    Monotone (rmdpSAOptBellmanOp Ps r γ) := fun v w hvw s ↦ by
  let g : (S → ℝ) → A → ℝ := fun u a ↦ sInf ((fun P ↦ ∑ s', P s a s' * (r s a s' + γ * u s')) '' Ps)
  change univ.sup' univ_nonempty (g v) ≤ univ.sup' univ_nonempty (g w)
  refine sup'_le univ_nonempty (g v) fun a _ ↦ le_trans (le_csInf (hPs_ne.image _) ?_)
    (le_sup' (g w) (mem_univ a))
  rintro _ ⟨P, hP, rfl⟩
  exact (csInf_le (bddBelow_image_saStageVal hPs r γ v s a) ⟨P, hP, rfl⟩).trans
    (sum_le_sum fun s' _ ↦ by have h1 := hPs.nonneg hP s a s'; have h2 := hvw s'; gcongr)
/-- Constant-shift equivariance of `rmdpSAOptBellmanOp`. -/
theorem rmdpSAOptBellmanOp_add_const [Nonempty A] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) (γ : ℝ) (v : S → ℝ)
    (c : ℝ) : rmdpSAOptBellmanOp Ps r γ (v + Function.const S c) =
      rmdpSAOptBellmanOp Ps r γ v + Function.const S (γ * c) := by
  ext s; have heq : (fun π ↦ rmdpSABellmanOp Ps r γ π (v + Function.const S c) s) ''
      stationaryPolicySet S A =
      (fun π ↦ rmdpSABellmanOp Ps r γ π v s + γ * c) '' stationaryPolicySet S A :=
    Set.EqOn.image_eq fun π hπ ↦ by
      simpa only [Pi.add_apply, Function.const_apply] using
        congr_fun (rmdpSABellmanOp_add_const hPs_ne hPs r γ
          (mem_stationaryPolicySet_iff.mp hπ) v c) s
  have hbd : BddAbove ((fun π ↦ rmdpSABellmanOp Ps r γ π v s) '' stationaryPolicySet S A) :=
    ⟨rmdpSAOptBellmanOp Ps r γ v s, fun _ ⟨_, hπ, h⟩ ↦
      h ▸ rmdpSABellmanOp_le_rmdpSAOptBellmanOp Ps r γ (mem_stationaryPolicySet_iff.mp hπ) v s⟩
  simp only [Pi.add_apply, Function.const_apply]
  rw [rmdpSAOptBellmanOp_eq_sSup, rmdpSAOptBellmanOp_eq_sSup, heq,
    sSup_image_add_const (nonempty_stationaryPolicySet S A) hbd]
lemma norm_rmdpSAOptBellmanOp_sub_le [Nonempty A] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (v w : S → ℝ) : ‖rmdpSAOptBellmanOp Ps r γ v - rmdpSAOptBellmanOp Ps r γ w‖ ≤ γ * ‖v - w‖ :=
  norm_op_sub_le_of_mono_add_const hγ₀ (rmdpSAOptBellmanOp_mono hPs_ne hPs r hγ₀)
    (rmdpSAOptBellmanOp_add_const hPs_ne hPs r γ) v w
/-- Contraction property of `rmdpSAOptBellmanOp` for `0 ≤ γ < 1`. -/
theorem contractingWith_rmdpSAOptBellmanOp [Nonempty A] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) : ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (rmdpSAOptBellmanOp Ps r γ) :=
  contractingWith_of_norm_sub_le hγ₀ hγ₁ (norm_rmdpSAOptBellmanOp_sub_le hPs_ne hPs r hγ₀)
/-- Guarded robust `sa`-rectangular optimal value `û^*`. -/
noncomputable def rmdpSAOptValue [Nonempty A] (Ps : Set (S → A → S → ℝ)) (r : S → A → S → ℝ)
    (γ : ℝ) : S → ℝ := by
  classical
  exact if h : Ps.Nonempty ∧ IsMDPKernelSet Ps ∧ 0 ≤ γ ∧ γ < 1 then
    (contractingWith_rmdpSAOptBellmanOp h.1 h.2.1 r h.2.2.1 h.2.2.2).fixedPoint
      (rmdpSAOptBellmanOp Ps r γ) else 0
lemma rmdpSAOptValue_of_not [Nonempty A] (Ps : Set (S → A → S → ℝ)) (r : S → A → S → ℝ) (γ : ℝ)
    (h : ¬ (Ps.Nonempty ∧ IsMDPKernelSet Ps ∧ 0 ≤ γ ∧ γ < 1)) : rmdpSAOptValue Ps r γ = 0 :=
  dite_eq_right h
/-- Fixed-point equation `T̂ û^* = û^*`. -/
theorem rmdpSAOptBellmanOp_rmdpSAOptValue [Nonempty A] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) : rmdpSAOptBellmanOp Ps r γ (rmdpSAOptValue Ps r γ) = rmdpSAOptValue Ps r γ := by
  rw [rmdpSAOptValue, dite_eq_left ⟨hPs_ne, hPs, hγ₀, hγ₁⟩]
  exact (contractingWith_rmdpSAOptBellmanOp hPs_ne hPs r hγ₀ hγ₁).fixedPoint_isFixedPt
/-- Uniqueness of the `sa`-rectangular optimal Bellman fixed point. -/
theorem eq_rmdpSAOptValue_of_fixedPt [Nonempty A] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {v : S → ℝ} (hv : rmdpSAOptBellmanOp Ps r γ v = v) :
    v = rmdpSAOptValue Ps r γ := by
  rw [rmdpSAOptValue, dite_eq_left ⟨hPs_ne, hPs, hγ₀, hγ₁⟩]
  exact (contractingWith_rmdpSAOptBellmanOp hPs_ne hPs r hγ₀ hγ₁).fixedPoint_unique hv
end ContractionAndValues

/-! ### Policy Matrix, Neumann Series, Continuity in `P`, and Nominal Optimality -/

section PolicyMatrixNeumannAndContinuity
variable {S A : Type*}
/-- Induced policy transition matrix `P_π(s, s') = ∑ a, π s a * P s a s'`. -/
def rmdpPolicyMatrix [Fintype A] (P : S → A → S → ℝ) (π : S → A → ℝ) : Matrix S S ℝ :=
  Matrix.of fun s s' ↦ ∑ a, π s a * P s a s'
lemma rmdpPolicyMatrix_def [Fintype A] (P : S → A → S → ℝ) (π : S → A → ℝ) :
    rmdpPolicyMatrix P π = Matrix.of fun s s' ↦ ∑ a, π s a * P s a s' := rfl
@[simp, grind =] lemma rmdpPolicyMatrix_apply [Fintype A] (P : S → A → S → ℝ) (π : S → A → ℝ)
    (s s' : S) : rmdpPolicyMatrix P π s s' = ∑ a, π s a * P s a s' := rfl
lemma rmdpPolicyMatrix_eq_mdpPolicyTransitionMatrix [Fintype A] (P : S → A → S → ℝ)
    (π : S → A → ℝ) : rmdpPolicyMatrix P π = mdpPolicyTransitionMatrix P (Matrix.of π) := by
  ext s s'; simp only [rmdpPolicyMatrix_apply, mdpPolicyTransitionMatrix_apply, Matrix.of_apply]
  exact sum_congr rfl fun a _ ↦ mul_comm _ _
/-- Row-stochasticity of `rmdpPolicyMatrix P π` for an MDP kernel `P` and stationary policy `π`. -/
theorem isStochasticMatrix_rmdpPolicyMatrix [Fintype S] [Fintype A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {π : S → A → ℝ} (hπ : IsStationaryPolicy π) :
    IsStochasticMatrix (rmdpPolicyMatrix P π) := by
  rw [rmdpPolicyMatrix_eq_mdpPolicyTransitionMatrix]
  exact isStochasticMatrix_mdpPolicyTransitionMatrix hP
    (isStochasticMatrix_iff_isStationaryPolicy.mpr hπ)
/-- Induced policy one-step expected reward `r_π(s) = ∑ a, π s a * ∑ s', P s a s' * r s a s'`. -/
def rmdpPolicyReward [Fintype S] [Fintype A] (r : S → A → S → ℝ) (π : S → A → ℝ)
    (P : S → A → S → ℝ) (s : S) : ℝ := ∑ a, π s a * ∑ s', P s a s' * r s a s'
lemma rmdpPolicyReward_def [Fintype S] [Fintype A] (r : S → A → S → ℝ) (π : S → A → ℝ)
    (P : S → A → S → ℝ) :
    rmdpPolicyReward r π P = fun s ↦ ∑ a, π s a * ∑ s', P s a s' * r s a s' := rfl
@[simp, grind =] lemma rmdpPolicyReward_apply [Fintype S] [Fintype A] (r : S → A → S → ℝ)
    (π : S → A → ℝ) (P : S → A → S → ℝ) (s : S) :
    rmdpPolicyReward r π P s = ∑ a, π s a * ∑ s', P s a s' * r s a s' := rfl
lemma rmdpNominalBellmanOp_eq_add_smul_mulVec [Fintype S] [Fintype A] (r : S → A → S → ℝ)
    (γ : ℝ) (π : S → A → ℝ) (P : S → A → S → ℝ) (v : S → ℝ) :
    rmdpNominalBellmanOp r γ π P v = rmdpPolicyReward r π P + γ • (rmdpPolicyMatrix P π *ᵥ v) := by
  ext s; simp only [rmdpNominalBellmanOp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    rmdpPolicyReward_apply, Matrix.mulVec, dotProduct, rmdpPolicyMatrix_apply]
  have h1 : ∀ a, π s a * ∑ s', P s a s' * (r s a s' + γ * v s') =
      π s a * ∑ s', P s a s' * r s a s' + ∑ s', π s a * P s a s' * (γ * v s') := fun a ↦ by
    have h2 : ∀ s', P s a s' * (r s a s' + γ * v s') =
        P s a s' * r s a s' + P s a s' * (γ * v s') := fun s' ↦ by ring
    simp_rw [h2, sum_add_distrib, mul_add, mul_sum]; congr 1
    exact sum_congr rfl fun s' _ ↦ by ring
  simp_rw [h1, sum_add_distrib]; congr 1; rw [sum_comm, mul_sum]
  exact sum_congr rfl fun s' _ ↦ by rw [sum_mul, mul_sum]; exact sum_congr rfl fun a _ ↦ by ring
/-- Neumann resolvent formula `v^{π, P} = (1 - γ • P_π)⁻¹ *ᵥ r_π`. -/
theorem rmdpNominalValue_eq_inv_mulVec [Fintype S] [DecidableEq S] [Fintype A]
    (r : S → A → S → ℝ) {γ : ℝ} {π : S → A → ℝ} {P : S → A → S → ℝ} (hπ : IsStationaryPolicy π)
    (hP : IsMDPTransitionKernel P) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    rmdpNominalValue r γ π P = (1 - γ • rmdpPolicyMatrix P π)⁻¹ *ᵥ rmdpPolicyReward r π P := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_one_sub_smul_of_isStochasticMatrix (isStochasticMatrix_rmdpPolicyMatrix hP hπ) hγ₀ hγ₁)
  refine (eq_rmdpNominalValue_of_fixedPt r hπ hP hγ₀ hγ₁ ?_).symm
  let w := (1 - γ • rmdpPolicyMatrix P π)⁻¹ *ᵥ rmdpPolicyReward r π P
  have hmul : (1 - γ • rmdpPolicyMatrix P π) *ᵥ w = rmdpPolicyReward r π P := by
    dsimp only [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hmul
  rw [rmdpNominalBellmanOp_eq_add_smul_mulVec]; nth_rw 1 [← hmul]
  exact sub_add_cancel w (γ • (rmdpPolicyMatrix P π *ᵥ w))
/-- Neumann series representation `v^{π, P}(s) = ∑' t, γ ^ t * ((P_π ^ t) *ᵥ r_π)(s)`. -/
theorem rmdpNominalValue_eq_tsum [Fintype S] [DecidableEq S] [Fintype A] (r : S → A → S → ℝ)
    {γ : ℝ} {π : S → A → ℝ} {P : S → A → S → ℝ} (hπ : IsStationaryPolicy π)
    (hP : IsMDPTransitionKernel P) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    rmdpNominalValue r γ π P s =
      ∑' t : ℕ, γ ^ t * (((rmdpPolicyMatrix P π) ^ t) *ᵥ rmdpPolicyReward r π P) s := by
  rw [rmdpNominalValue_eq_inv_mulVec r hπ hP hγ₀ hγ₁]
  exact one_sub_smul_inv_mulVec_eq_tsum (isStochasticMatrix_rmdpPolicyMatrix hP hπ) hγ₀ hγ₁ _ s
/-- Continuity of `P ↦ v^{π, P}` on `mdpKernelSet S A` for stationary `π` and `0 ≤ γ < 1`. -/
theorem continuousOn_rmdpNominalValue [Fintype S] [Fintype A] (r : S → A → S → ℝ) {γ : ℝ}
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ContinuousOn (rmdpNominalValue r γ π) (mdpKernelSet S A) := by
  classical
  let A_mat : (S → A → S → ℝ) → Matrix S S ℝ := fun P ↦ 1 - γ • rmdpPolicyMatrix P π
  have hP_cont : Continuous (fun P : S → A → S → ℝ ↦ rmdpPolicyMatrix P π) :=
    continuous_matrix fun s s' ↦ by simp only [rmdpPolicyMatrix_apply]; fun_prop
  have hA_cont : Continuous A_mat := continuous_const.sub (hP_cont.const_smul γ)
  have hr_cont : Continuous (fun P ↦ rmdpPolicyReward r π P) :=
    continuous_pi fun s ↦ by simp only [rmdpPolicyReward_apply]; fun_prop
  have hdet_ne : ∀ P ∈ mdpKernelSet S A, (A_mat P).det ≠ 0 := fun P hP ↦
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_one_sub_smul_of_isStochasticMatrix
        (isStochasticMatrix_rmdpPolicyMatrix (mem_mdpKernelSet_iff.mp hP) hπ) hγ₀ hγ₁))
  have hinv_cont : ContinuousOn (fun P ↦ (A_mat P)⁻¹) (mdpKernelSet S A) :=
    ((hA_cont.matrix_det.continuousOn.inv₀ hdet_ne).smul
      hA_cont.matrix_adjugate.continuousOn).congr fun P hP ↦ by
        have hdet_u : IsUnit (A_mat P).det := isUnit_iff_ne_zero.mpr (hdet_ne P hP)
        rw [Matrix.nonsing_inv_apply _ hdet_u, Units.val_inv_eq_inv_val, hdet_u.unit_spec]; rfl
  refine (continuousOn_pi.mpr fun s ↦ ?_).congr fun P hP ↦
    rmdpNominalValue_eq_inv_mulVec r hπ (mem_mdpKernelSet_iff.mp hP) hγ₀ hγ₁
  simp only [Matrix.mulVec, dotProduct]; exact continuousOn_finsetSum univ fun s' _ ↦
    ((continuous_apply_apply s s').comp_continuousOn hinv_cont).mul
      ((continuous_apply s').comp_continuousOn hr_cont.continuousOn)
/-- Continuity of `P ↦ ∑ s, μ s * v^{π, P}(s)` on `mdpKernelSet S A`. -/
theorem continuousOn_sum_mul_rmdpNominalValue [Fintype S] [Fintype A] (r : S → A → S → ℝ)
    {γ : ℝ} {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ : S → ℝ) :
    ContinuousOn (fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) (mdpKernelSet S A) :=
  continuousOn_finsetSum univ fun s _ ↦ continuousOn_const.mul
    ((continuous_apply s).comp_continuousOn (continuousOn_rmdpNominalValue r hπ hγ₀ hγ₁))
private lemma abs_sum_mul_rmdpNominalValue_le [Fintype S] [Fintype A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (r : S → A → S → ℝ) {γ : ℝ} {π : S → A → ℝ}
    (hπ : IsStationaryPolicy π) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ : S → ℝ) :
    |∑ s, μ s * rmdpNominalValue r γ π P s| ≤ ∑ s, |μ s| * (‖r‖ / (1 - γ)) :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left
      ((Real.norm_eq_abs _ ▸ norm_le_pi_norm (rmdpNominalValue r γ π P) s).trans
        (norm_rmdpNominalValue_le r hπ hP hγ₀ hγ₁)) (abs_nonneg _))
/-- Lower boundedness of `{∑ s, μ s * v^{π, P}(s) : P ∈ Ps}` when `IsMDPKernelSet Ps`. -/
theorem bddBelow_image_sum_mul_rmdpNominalValue [Fintype S] [Fintype A]
    {Ps : Set (S → A → S → ℝ)} (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ}
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ : S → ℝ) :
    BddBelow ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) '' Ps) :=
  ⟨-(∑ s, |μ s| * (‖r‖ / (1 - γ))), fun _ ⟨P, hP, h⟩ ↦ h ▸
    (abs_le.mp (abs_sum_mul_rmdpNominalValue_le (isMDPKernelSet_iff.mp hPs P hP)
      r hπ hγ₀ hγ₁ μ)).1⟩
/-- Upper boundedness of `{∑ s, μ s * v^{π, P}(s) : P ∈ Ps}` when `IsMDPKernelSet Ps`. -/
theorem bddAbove_image_sum_mul_rmdpNominalValue [Fintype S] [Fintype A]
    {Ps : Set (S → A → S → ℝ)} (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ}
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ : S → ℝ) :
    BddAbove ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) '' Ps) :=
  ⟨∑ s, |μ s| * (‖r‖ / (1 - γ)), fun _ ⟨P, hP, h⟩ ↦ h ▸
    (abs_le.mp (abs_sum_mul_rmdpNominalValue_le (isMDPKernelSet_iff.mp hPs P hP)
      r hπ hγ₀ hγ₁ μ)).2⟩
/-- Every stationary policy value in a fixed-kernel MDP is bounded above by
`rmdpNominalOptValue`. -/
theorem rmdpNominalValue_le_rmdpNominalOptValue [Fintype S] [Fintype A] [Nonempty A]
    (r : S → A → S → ℝ) {γ : ℝ} {π : S → A → ℝ} {P : S → A → S → ℝ}
    (hπ : IsStationaryPolicy π) (hP : IsMDPTransitionKernel P) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    rmdpNominalValue r γ π P ≤ rmdpNominalOptValue r γ P :=
  rmdpNominalValue_le_of_op_le r hπ hP hγ₀ hγ₁
    ((rmdpNominalBellmanOp_le_rmdpNominalOptBellmanOp r γ hπ P _).trans_eq
      (rmdpNominalOptBellmanOp_rmdpNominalOptValue r hP hγ₀ hγ₁))
/-- Existence of a deterministic stationary policy attaining `rmdpNominalOptValue` for `P`. -/
theorem exists_det_rmdpNominalValue_eq_rmdpNominalOptValue [Fintype S] [Fintype A] [Nonempty A]
    (r : S → A → S → ℝ) {γ : ℝ} {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∃ d : S → A, rmdpNominalValue r γ (detStationaryPolicy d) P = rmdpNominalOptValue r γ P := by
  obtain ⟨d, hd⟩ := exists_det_rmdpNominalBellmanOp_eq_rmdpNominalOptBellmanOp r γ P
    (rmdpNominalOptValue r γ P)
  exact ⟨d, (eq_rmdpNominalValue_of_fixedPt r (isStationaryPolicy_detStationaryPolicy d) hP hγ₀ hγ₁
    (hd.trans (rmdpNominalOptBellmanOp_rmdpNominalOptValue r hP hγ₀ hγ₁))).symm⟩
/-- Uniform supremum-norm bound `‖v^*_P‖ ≤ ‖r‖ / (1 - γ)`. -/
theorem norm_rmdpNominalOptValue_le [Fintype S] [Fintype A] [Nonempty A] (r : S → A → S → ℝ)
    {γ : ℝ} {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ‖rmdpNominalOptValue r γ P‖ ≤ ‖r‖ / (1 - γ) := by
  obtain ⟨d, hd⟩ := exists_det_rmdpNominalValue_eq_rmdpNominalOptValue r hP hγ₀ hγ₁
  exact hd ▸ norm_rmdpNominalValue_le r (isStationaryPolicy_detStationaryPolicy d) hP hγ₀ hγ₁
end PolicyMatrixNeumannAndContinuity

/-! ### Fixed-Point Ordering and Rectangular Extension Policy Evaluation -/

private lemma sRectExt_regime_iff {S A : Type*} [Fintype S] [Nonempty S]
    {Ps : Set (S → A → S → ℝ)} :
    (sRectExt Ps).Nonempty ∧ IsMDPKernelSet (sRectExt Ps) ↔ Ps.Nonempty ∧ IsMDPKernelSet Ps := by
  constructor
  · rintro ⟨⟨P, hP⟩, hk⟩; obtain ⟨s⟩ := ‹Nonempty S›
    obtain ⟨Q, hQ, _⟩ := mem_sMarginal_iff.mp (mem_sRectExt_iff.mp hP s)
    exact ⟨⟨Q, hQ⟩, hk.subset (subset_sRectExt Ps)⟩
  · rintro ⟨hne, hk⟩; exact ⟨nonempty_sRectExt hne, hk.sRectExt⟩
private lemma saRectExt_regime_iff {S A : Type*} [Fintype S] [Nonempty S] [Nonempty A]
    {Ps : Set (S → A → S → ℝ)} :
    (saRectExt Ps).Nonempty ∧ IsMDPKernelSet (saRectExt Ps) ↔ Ps.Nonempty ∧ IsMDPKernelSet Ps := by
  constructor
  · rintro ⟨⟨P, hP⟩, hk⟩; obtain ⟨s⟩ := ‹Nonempty S›; obtain ⟨a⟩ := ‹Nonempty A›
    obtain ⟨Q, hQ, _⟩ := mem_saMarginal_iff.mp (mem_saRectExt_iff.mp hP s a)
    exact ⟨⟨Q, hQ⟩, hk.subset (subset_saRectExt Ps)⟩
  · rintro ⟨hne, hk⟩; exact ⟨nonempty_saRectExt hne, hk.saRectExt⟩

section ValueOrderingAndRectangularEvaluation
variable {S A : Type*} [Fintype S] [Fintype A]
/-- One-step inequality `T̂^π u^π ≤ u^π`. -/
theorem rmdpSABellmanOp_rmdpSValue_le_rmdpSValue {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {π : S → A → ℝ} (hπ : IsStationaryPolicy π) :
    rmdpSABellmanOp Ps r γ π (rmdpSValue Ps r γ π) ≤ rmdpSValue Ps r γ π :=
  (rmdpSABellmanOp_le_rmdpSBellmanOp hPs_ne hPs r γ hπ _).trans_eq
    (rmdpSBellmanOp_rmdpSValue hPs_ne hPs r hγ₀ hγ₁ hπ)
/-- Pointwise ordering `û^π ≤ u^π` between `sa`- and `s`-rectangular policy values. -/
theorem rmdpSAValue_le_rmdpSValue {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) : rmdpSAValue Ps r γ π ≤ rmdpSValue Ps r γ π :=
  rmdpSAValue_le_of_op_le hPs_ne hPs r hγ₀ hγ₁ hπ
    (rmdpSABellmanOp_rmdpSValue_le_rmdpSValue hPs_ne hPs r hγ₀ hγ₁ hπ)
/-- Refined ordering `û^π ≤ T̂^π u^π`. -/
theorem rmdpSAValue_le_rmdpSABellmanOp_rmdpSValue {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {π : S → A → ℝ} (hπ : IsStationaryPolicy π) :
    rmdpSAValue Ps r γ π ≤ rmdpSABellmanOp Ps r γ π (rmdpSValue Ps r γ π) :=
  (rmdpSABellmanOp_rmdpSAValue hPs_ne hPs r hγ₀ hγ₁ hπ).symm.trans_le
    (rmdpSABellmanOp_mono hPs_ne hPs r hγ₀ hπ (rmdpSAValue_le_rmdpSValue hPs_ne hPs r hγ₀ hγ₁ hπ))
/-- Pointwise ordering `u^π ≤ v^{π, P}` for every `P ∈ Ps`. -/
theorem rmdpSValue_le_rmdpNominalValue {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) {P : S → A → S → ℝ} (hP : P ∈ Ps) :
    rmdpSValue Ps r γ π ≤ rmdpNominalValue r γ π P :=
  rmdpSValue_le_of_op_le hPs_ne hPs r hγ₀ hγ₁ hπ
    ((rmdpSBellmanOp_le_nominal hPs r γ π _ hP).trans_eq
      (rmdpNominalBellmanOp_rmdpNominalValue r hπ (isMDPKernelSet_iff.mp hPs P hP) hγ₀ hγ₁))
/-- Pointwise ordering `û^π ≤ v^{π, P}` for every `P ∈ Ps`. -/
theorem rmdpSAValue_le_rmdpNominalValue {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) {P : S → A → S → ℝ} (hP : P ∈ Ps) :
    rmdpSAValue Ps r γ π ≤ rmdpNominalValue r γ π P :=
  (rmdpSAValue_le_rmdpSValue hPs_ne hPs r hγ₀ hγ₁ hπ).trans
    (rmdpSValue_le_rmdpNominalValue hPs_ne hPs r hγ₀ hγ₁ hπ hP)
/-- Invariance of `rmdpSValue` under `s`-rectangular extension `sRectExt Ps`. -/
theorem rmdpSValue_sRectExt (Ps : Set (S → A → S → ℝ)) (r : S → A → S → ℝ) (γ : ℝ)
    (π : S → A → ℝ) : rmdpSValue (sRectExt Ps) r γ π = rmdpSValue Ps r γ π := by
  by_cases hS : Nonempty S
  · by_cases h : Ps.Nonempty ∧ IsMDPKernelSet Ps ∧ IsStationaryPolicy π ∧ 0 ≤ γ ∧ γ < 1
    · obtain ⟨h1, h2, h3, h4, h5⟩ := h
      refine (eq_rmdpSValue_of_fixedPt (nonempty_sRectExt h1) h2.sRectExt r h4 h5 h3 ?_).symm
      rw [rmdpSBellmanOp_sRectExt, rmdpSBellmanOp_rmdpSValue h1 h2 r h4 h5 h3]
    · rw [rmdpSValue_of_not _ _ _ _ (mt (fun ⟨a, b, c⟩ ↦
        ⟨(sRectExt_regime_iff.mp ⟨a, b⟩).1, (sRectExt_regime_iff.mp ⟨a, b⟩).2, c⟩) h),
        rmdpSValue_of_not _ _ _ _ h]
  · ext s; exact (hS ⟨s⟩).elim
/-- Invariance of `rmdpSAValue` under `(s, a)`-rectangular extension `saRectExt Ps`. -/
theorem rmdpSAValue_saRectExt (Ps : Set (S → A → S → ℝ)) (r : S → A → S → ℝ) (γ : ℝ)
    (π : S → A → ℝ) : rmdpSAValue (saRectExt Ps) r γ π = rmdpSAValue Ps r γ π := by
  by_cases hS : Nonempty S
  · by_cases hA : Nonempty A
    · by_cases h : Ps.Nonempty ∧ IsMDPKernelSet Ps ∧ IsStationaryPolicy π ∧ 0 ≤ γ ∧ γ < 1
      · obtain ⟨h1, h2, h3, h4, h5⟩ := h
        refine (eq_rmdpSAValue_of_fixedPt (nonempty_saRectExt h1) h2.saRectExt r h4 h5 h3 ?_).symm
        rw [rmdpSABellmanOp_saRectExt, rmdpSABellmanOp_rmdpSAValue h1 h2 r h4 h5 h3]
      · rw [rmdpSAValue_of_not _ _ _ _ (mt (fun ⟨a, b, c⟩ ↦
          ⟨(saRectExt_regime_iff.mp ⟨a, b⟩).1, (saRectExt_regime_iff.mp ⟨a, b⟩).2, c⟩) h),
          rmdpSAValue_of_not _ _ _ _ h]
    · have hnot : ¬ IsStationaryPolicy π := fun hπ ↦ let ⟨s⟩ := hS; hA (hπ s).nonempty
      rw [rmdpSAValue_of_not _ _ _ _ (fun h ↦ hnot h.2.2.1),
        rmdpSAValue_of_not _ _ _ _ (fun h ↦ hnot h.2.2.1)]
  · ext s; exact (hS ⟨s⟩).elim
/-- Invariance of `rmdpSOptValue` under `s`-rectangular extension `sRectExt Ps`. -/
theorem rmdpSOptValue_sRectExt [Nonempty A] (Ps : Set (S → A → S → ℝ)) (r : S → A → S → ℝ)
    (γ : ℝ) : rmdpSOptValue (sRectExt Ps) r γ = rmdpSOptValue Ps r γ := by
  by_cases hS : Nonempty S
  · by_cases h : Ps.Nonempty ∧ IsMDPKernelSet Ps ∧ 0 ≤ γ ∧ γ < 1
    · obtain ⟨h1, h2, h3, h4⟩ := h
      refine (eq_rmdpSOptValue_of_fixedPt (nonempty_sRectExt h1) h2.sRectExt r h3 h4 ?_).symm
      rw [rmdpSOptBellmanOp_sRectExt, rmdpSOptBellmanOp_rmdpSOptValue h1 h2 r h3 h4]
    · rw [rmdpSOptValue_of_not _ _ _ (mt (fun ⟨a, b, c⟩ ↦
        ⟨(sRectExt_regime_iff.mp ⟨a, b⟩).1, (sRectExt_regime_iff.mp ⟨a, b⟩).2, c⟩) h),
        rmdpSOptValue_of_not _ _ _ h]
  · ext s; exact (hS ⟨s⟩).elim
/-- Invariance of `rmdpSAOptValue` under `(s, a)`-rectangular extension `saRectExt Ps`. -/
theorem rmdpSAOptValue_saRectExt [Nonempty A] (Ps : Set (S → A → S → ℝ)) (r : S → A → S → ℝ)
    (γ : ℝ) : rmdpSAOptValue (saRectExt Ps) r γ = rmdpSAOptValue Ps r γ := by
  by_cases hS : Nonempty S
  · by_cases h : Ps.Nonempty ∧ IsMDPKernelSet Ps ∧ 0 ≤ γ ∧ γ < 1
    · obtain ⟨h1, h2, h3, h4⟩ := h
      refine (eq_rmdpSAOptValue_of_fixedPt (nonempty_saRectExt h1) h2.saRectExt r h3 h4 ?_).symm
      rw [rmdpSAOptBellmanOp_saRectExt, rmdpSAOptBellmanOp_rmdpSAOptValue h1 h2 r h3 h4]
    · rw [rmdpSAOptValue_of_not _ _ _ (mt (fun ⟨a, b, c⟩ ↦
        ⟨(saRectExt_regime_iff.mp ⟨a, b⟩).1, (saRectExt_regime_iff.mp ⟨a, b⟩).2, c⟩) h),
        rmdpSAOptValue_of_not _ _ _ h]
  · ext s; exact (hS ⟨s⟩).elim
private lemma sInf_sum_mul_le_of_op_le_add {Qs : Set (S → A → S → ℝ)} (hQs : IsMDPKernelSet Qs)
    (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : S → A → ℝ}
    (hπ : IsStationaryPolicy π) {μ : S → ℝ} (hμ : IsProbDist μ) {u : S → ℝ} {ε : ℝ}
    {Pε : S → A → S → ℝ} (hPε : Pε ∈ Qs)
    (hop : rmdpNominalBellmanOp r γ π Pε u ≤ u + Function.const S ((1 - γ) * ε)) :
    sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) '' Qs) ≤ ∑ s, μ s * u s + ε := by
  have hval := rmdpNominalValue_le_of_op_le_add_const r hπ (isMDPKernelSet_iff.mp hQs Pε hPε)
    hγ₀ hγ₁ hop
  have hdiv : (1 - γ) * ε / (1 - γ) = ε := mul_div_cancel_left₀ ε (sub_pos.mpr hγ₁).ne'
  refine (csInf_le (bddBelow_image_sum_mul_rmdpNominalValue hQs r hπ hγ₀ hγ₁ μ)
    ⟨Pε, hPε, rfl⟩).trans ?_; calc ∑ s, μ s * rmdpNominalValue r γ π Pε s
    _ ≤ ∑ s, μ s * (u s + ε) := sum_le_sum fun s _ ↦
        mul_le_mul_of_nonneg_left (by simpa [hdiv] using hval s) (hμ.nonneg s)
    _ = ∑ s, μ s * u s + ε := by simp_rw [mul_add, sum_add_distrib, ← sum_mul, hμ.sum_eq_one,
        one_mul]
/-- `s`-rectangular extension evaluation identity
`∑ s, μ s * u^π(s) = inf_{P ∈ sRectExt Ps} ∑ s, μ s * v^{π, P}(s)`. -/
theorem sum_mul_rmdpSValue_eq_sInf_sRectExt {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) {μ : S → ℝ} (hμ : IsProbDist μ) :
    ∑ s, μ s * rmdpSValue Ps r γ π s =
      sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) '' sRectExt Ps) := by
  refine le_antisymm (le_csInf ((nonempty_sRectExt hPs_ne).image _) ?_)
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  · rintro _ ⟨P, hP, rfl⟩; refine sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ (hμ.nonneg s)
    rw [← rmdpSValue_sRectExt Ps r γ π]
    exact rmdpSValue_le_rmdpNominalValue (nonempty_sRectExt hPs_ne) hPs.sRectExt r hγ₀ hγ₁ hπ hP s
  · have hex : ∀ s : S, ∃ Q ∈ Ps, rmdpNominalBellmanOp r γ π Q (rmdpSValue Ps r γ π) s <
        rmdpSValue Ps r γ π s + (1 - γ) * ε := fun s ↦ by
      obtain ⟨_, ⟨Q, hQ, rfl⟩, hlt⟩ := Real.lt_sInf_add_pos (hPs_ne.image _)
        (mul_pos (sub_pos.mpr hγ₁) hε); exact ⟨Q, hQ, by
          rwa [← rmdpSBellmanOp_apply, rmdpSBellmanOp_rmdpSValue hPs_ne hPs r hγ₀ hγ₁ hπ] at hlt⟩
    exact sInf_sum_mul_le_of_op_le_add hPs.sRectExt r hγ₀ hγ₁ hπ hμ
      (mem_sRectExt_iff.mpr fun s ↦ mem_sMarginal_iff.mpr ⟨(hex s).choose,
        (hex s).choose_spec.1, rfl⟩) fun s ↦ ((hex s).choose_spec.2).le
/-- `sa`-rectangular extension evaluation identity
`∑ s, μ s * û^π(s) = inf_{P ∈ saRectExt Ps} ∑ s, μ s * v^{π, P}(s)`. -/
theorem sum_mul_rmdpSAValue_eq_sInf_saRectExt {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) {μ : S → ℝ} (hμ : IsProbDist μ) :
    ∑ s, μ s * rmdpSAValue Ps r γ π s =
      sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) '' saRectExt Ps) := by
  refine le_antisymm (le_csInf ((nonempty_saRectExt hPs_ne).image _) ?_)
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  · rintro _ ⟨P, hP, rfl⟩; refine sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ (hμ.nonneg s)
    rw [← rmdpSAValue_saRectExt Ps r γ π]
    exact rmdpSAValue_le_rmdpNominalValue (nonempty_saRectExt hPs_ne) hPs.saRectExt
      r hγ₀ hγ₁ hπ hP s
  · have hex : ∀ (s : S) (a : A), ∃ Q ∈ Ps,
        ∑ s', Q s a s' * (r s a s' + γ * rmdpSAValue Ps r γ π s') <
          sInf ((fun P ↦ ∑ s', P s a s' * (r s a s' + γ * rmdpSAValue Ps r γ π s')) '' Ps) +
            (1 - γ) * ε := fun s a ↦ by
      obtain ⟨_, ⟨Q, hQ, rfl⟩, hlt⟩ := Real.lt_sInf_add_pos (hPs_ne.image _)
        (mul_pos (sub_pos.mpr hγ₁) hε); exact ⟨Q, hQ, hlt⟩
    refine sInf_sum_mul_le_of_op_le_add hPs.saRectExt r hγ₀ hγ₁ hπ hμ
      (mem_saRectExt_iff.mpr fun s a ↦ mem_saMarginal_iff.mpr ⟨(hex s a).choose,
        (hex s a).choose_spec.1, rfl⟩) fun s ↦ ?_
    rw [rmdpNominalBellmanOp_apply, Pi.add_apply, Function.const_apply,
      ← congr_fun (rmdpSABellmanOp_rmdpSAValue hPs_ne hPs r hγ₀ hγ₁ hπ) s, rmdpSABellmanOp_apply]
    refine (sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ((hex s a).choose_spec.2).le
      ((hπ s).nonneg a)).trans_eq ?_
    simp_rw [mul_add, sum_add_distrib, ← sum_mul, (hπ s).sum_eq_one, one_mul]
/-- Compact attainment in `sRectExt Ps` for `rmdpSValue`. -/
theorem exists_eq_rmdpSValue_sRectExt_of_isCompact {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : S → A → ℝ} (hπ : IsStationaryPolicy π) :
    ∃ P ∈ sRectExt Ps, rmdpNominalValue r γ π P = rmdpSValue Ps r γ π := by
  have hex : ∀ s : S, ∃ Q ∈ Ps, rmdpNominalBellmanOp r γ π Q (rmdpSValue Ps r γ π) s =
      rmdpSBellmanOp Ps r γ π (rmdpSValue Ps r γ π) s :=
    fun s ↦ exists_eq_rmdpSBellmanOp_of_isCompact hPs_ne hc r γ π (rmdpSValue Ps r γ π) s
  let P : S → A → S → ℝ := fun s ↦ (hex s).choose s
  have hP : P ∈ sRectExt Ps := mem_sRectExt_iff.mpr fun s ↦
    mem_sMarginal_iff.mpr ⟨(hex s).choose, (hex s).choose_spec.1, rfl⟩
  refine ⟨P, hP, (eq_rmdpNominalValue_of_fixedPt r hπ (hPs.sRectExt P hP) hγ₀ hγ₁ ?_).symm⟩
  ext s; exact ((hex s).choose_spec.2).trans
    (congr_fun (rmdpSBellmanOp_rmdpSValue hPs_ne hPs r hγ₀ hγ₁ hπ) s)
/-- Compact attainment in `saRectExt Ps` for `rmdpSAValue`. -/
theorem exists_eq_rmdpSAValue_saRectExt_of_isCompact {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : S → A → ℝ} (hπ : IsStationaryPolicy π) :
    ∃ P ∈ saRectExt Ps, rmdpNominalValue r γ π P = rmdpSAValue Ps r γ π := by
  obtain ⟨P, hP, heq⟩ := exists_eq_rmdpSABellmanOp_of_isCompact hPs_ne hc r γ (rmdpSAValue Ps r γ π)
  exact ⟨P, hP, (eq_rmdpNominalValue_of_fixedPt r hπ (hPs.saRectExt P hP) hγ₀ hγ₁
    ((heq π).trans (rmdpSABellmanOp_rmdpSAValue hPs_ne hPs r hγ₀ hγ₁ hπ))).symm⟩
end ValueOrderingAndRectangularEvaluation

/-! ### Stationary Max--Min Optimality and Reduction -/

section MaxMinOptimality
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
/-- Pointwise dominance `u^π ≤ u^*` for every stationary policy `π`. -/
theorem rmdpSValue_le_rmdpSOptValue {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) : rmdpSValue Ps r γ π ≤ rmdpSOptValue Ps r γ :=
  rmdpSValue_le_of_op_le hPs_ne hPs r hγ₀ hγ₁ hπ
    ((rmdpSBellmanOp_le_rmdpSOptBellmanOp hPs_ne hPs r γ hπ _).trans_eq
      (rmdpSOptBellmanOp_rmdpSOptValue hPs_ne hPs r hγ₀ hγ₁))
/-- Distribution-independent stationary optimality for `s`-rectangular RMDPs. -/
theorem exists_stationary_rmdpSValue_eq_rmdpSOptValue {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) : ∃ πstar, IsStationaryPolicy πstar ∧
      rmdpSBellmanOp Ps r γ πstar (rmdpSOptValue Ps r γ) = rmdpSOptValue Ps r γ ∧
      rmdpSValue Ps r γ πstar = rmdpSOptValue Ps r γ ∧
      ∀ π, IsStationaryPolicy π → rmdpSValue Ps r γ π ≤ rmdpSValue Ps r γ πstar := by
  obtain ⟨πstar, hπstar, hbell⟩ :=
    exists_stationary_rmdpSBellmanOp_eq_rmdpSOptBellmanOp hPs_ne hPs r γ (rmdpSOptValue Ps r γ)
  have hfix := hbell.trans (rmdpSOptBellmanOp_rmdpSOptValue hPs_ne hPs r hγ₀ hγ₁)
  have hval := (eq_rmdpSValue_of_fixedPt hPs_ne hPs r hγ₀ hγ₁ hπstar hfix).symm
  exact ⟨πstar, hπstar, hfix, hval, fun π hπ ↦
    (rmdpSValue_le_rmdpSOptValue hPs_ne hPs r hγ₀ hγ₁ hπ).trans_eq hval.symm⟩
/-- Weighted optimal value identity `∑ s, μ s * u^*(s) = sup_{π ∈ Π_S} ∑ s, μ s * u^π(s)`. -/
theorem sum_mul_rmdpSOptValue_eq_sSup {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s) : ∑ s, μ s * rmdpSOptValue Ps r γ s =
      sSup ((fun π ↦ ∑ s, μ s * rmdpSValue Ps r γ π s) '' stationaryPolicySet S A) := by
  obtain ⟨πstar, hπstar, _, hval, hopt⟩ :=
    exists_stationary_rmdpSValue_eq_rmdpSOptValue hPs_ne hPs r hγ₀ hγ₁
  refine le_antisymm ?_ (csSup_le ((nonempty_stationaryPolicySet S A).image _)
    fun _ ⟨_, hπ, h⟩ ↦ h ▸ sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
      (rmdpSValue_le_rmdpSOptValue hPs_ne hPs r hγ₀ hγ₁ (mem_stationaryPolicySet_iff.mp hπ) s)
      (hμ s))
  rw [← hval]; exact le_csSup ⟨∑ s, μ s * rmdpSValue Ps r γ πstar s, fun _ ⟨_, hπ, h⟩ ↦ h ▸
      sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
        (hopt _ (mem_stationaryPolicySet_iff.mp hπ) s) (hμ s)⟩
    ⟨πstar, mem_stationaryPolicySet_iff.mpr hπstar, rfl⟩
/-- Pointwise dominance `û^π ≤ û^*` for every stationary policy `π`. -/
theorem rmdpSAValue_le_rmdpSAOptValue {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) : rmdpSAValue Ps r γ π ≤ rmdpSAOptValue Ps r γ :=
  rmdpSAValue_le_of_op_le hPs_ne hPs r hγ₀ hγ₁ hπ
    ((rmdpSABellmanOp_le_rmdpSAOptBellmanOp Ps r γ hπ _).trans_eq
      (rmdpSAOptBellmanOp_rmdpSAOptValue hPs_ne hPs r hγ₀ hγ₁))
/-- Distribution-independent deterministic stationary optimality for `sa`-rectangular RMDPs. -/
theorem exists_det_rmdpSAValue_eq_rmdpSAOptValue {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) : ∃ dstar : S → A,
      rmdpSABellmanOp Ps r γ (detStationaryPolicy dstar) (rmdpSAOptValue Ps r γ) =
        rmdpSAOptValue Ps r γ ∧
      rmdpSAValue Ps r γ (detStationaryPolicy dstar) = rmdpSAOptValue Ps r γ ∧
      ∀ π, IsStationaryPolicy π →
        rmdpSAValue Ps r γ π ≤ rmdpSAValue Ps r γ (detStationaryPolicy dstar) := by
  obtain ⟨dstar, hbell⟩ :=
    exists_det_rmdpSABellmanOp_eq_rmdpSAOptBellmanOp Ps r γ (rmdpSAOptValue Ps r γ)
  have hfix := hbell.trans (rmdpSAOptBellmanOp_rmdpSAOptValue hPs_ne hPs r hγ₀ hγ₁)
  have hval := (eq_rmdpSAValue_of_fixedPt hPs_ne hPs r hγ₀ hγ₁
    (isStationaryPolicy_detStationaryPolicy dstar) hfix).symm; exact ⟨dstar, hfix, hval, fun π hπ ↦
    (rmdpSAValue_le_rmdpSAOptValue hPs_ne hPs r hγ₀ hγ₁ hπ).trans_eq hval.symm⟩
/-- Weighted optimal value identity `∑ s, μ s * û^*(s) = sup_{π ∈ Π_S} ∑ s, μ s * û^π(s)`. -/
theorem sum_mul_rmdpSAOptValue_eq_sSup {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s) : ∑ s, μ s * rmdpSAOptValue Ps r γ s =
      sSup ((fun π ↦ ∑ s, μ s * rmdpSAValue Ps r γ π s) '' stationaryPolicySet S A) := by
  obtain ⟨dstar, _, hval, hopt⟩ :=
    exists_det_rmdpSAValue_eq_rmdpSAOptValue hPs_ne hPs r hγ₀ hγ₁
  refine le_antisymm ?_ (csSup_le ((nonempty_stationaryPolicySet S A).image _)
    fun _ ⟨_, hπ, h⟩ ↦ h ▸ sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
      (rmdpSAValue_le_rmdpSAOptValue hPs_ne hPs r hγ₀ hγ₁ (mem_stationaryPolicySet_iff.mp hπ) s)
      (hμ s))
  rw [← hval]; exact le_csSup ⟨∑ s, μ s * rmdpSAValue Ps r γ (detStationaryPolicy dstar) s,
    fun _ ⟨_, hπ, h⟩ ↦ h ▸ sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
      (hopt _ (mem_stationaryPolicySet_iff.mp hπ) s) (hμ s)⟩ ⟨detStationaryPolicy dstar,
      mem_stationaryPolicySet_iff.mpr (isStationaryPolicy_detStationaryPolicy dstar), rfl⟩
/-- Reduction of the stationary max--min RMDP problem to `rmdpSOptValue`. -/
theorem sSup_sInf_eq_sum_mul_rmdpSOptValue {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s) (hEval : ∀ π, IsStationaryPolicy π →
      sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) '' Ps) =
        ∑ s, μ s * rmdpSValue Ps r γ π s) :
    sSup ((fun π ↦ sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) '' Ps)) ''
        stationaryPolicySet S A) = ∑ s, μ s * rmdpSOptValue Ps r γ s := by
  rw [Set.EqOn.image_eq fun π hπ ↦ hEval π (mem_stationaryPolicySet_iff.mp hπ),
    sum_mul_rmdpSOptValue_eq_sSup hPs_ne hPs r hγ₀ hγ₁ hμ]
/-- Reduction of the stationary max--min RMDP problem to `rmdpSAOptValue`. -/
theorem sSup_sInf_eq_sum_mul_rmdpSAOptValue {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s) (hEval : ∀ π, IsStationaryPolicy π →
      sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) '' Ps) =
        ∑ s, μ s * rmdpSAValue Ps r γ π s) :
    sSup ((fun π ↦ sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) '' Ps)) ''
        stationaryPolicySet S A) = ∑ s, μ s * rmdpSAOptValue Ps r γ s := by
  rw [Set.EqOn.image_eq fun π hπ ↦ hEval π (mem_stationaryPolicySet_iff.mp hπ),
    sum_mul_rmdpSAOptValue_eq_sSup hPs_ne hPs r hγ₀ hγ₁ hμ]
end MaxMinOptimality

/-! ### `Fin 2` Non-Vacuity and Strict Separation Witnesses -/

section FinTwoWitnesses
/-- Non-vacuity witness on `Fin 2` with non-constant, nonzero `rmdpNominalValue`. -/
theorem exists_nonzero_rmdpNominalValue_fin_two :
    ∃ (r : Fin 2 → Fin 2 → Fin 2 → ℝ) (π : Fin 2 → Fin 2 → ℝ) (P : Fin 2 → Fin 2 → Fin 2 → ℝ),
      IsStationaryPolicy π ∧ IsMDPTransitionKernel P ∧
      rmdpNominalValue r (1 / 2) π P ≠ 0 ∧ rmdpNominalValue r (1 / 2) π P 0 = 2 := by
  let r : Fin 2 → Fin 2 → Fin 2 → ℝ := stateActionReward fun s _ ↦ if s = 0 then 1 else 0
  let π : Fin 2 → Fin 2 → ℝ := uniformStationaryPolicy
  let P : Fin 2 → Fin 2 → Fin 2 → ℝ := fun s _ s' ↦ if s' = s then 1 else 0
  have hπ := isStationaryPolicy_uniformStationaryPolicy (Fin 2) (Fin 2)
  have hP : IsMDPTransitionKernel P :=
    isMDPTransitionKernel_iff_forall_isProbDist.mpr fun s _ ↦ isProbDist_ite_eq s
  have hfix : rmdpNominalBellmanOp r (1 / 2) π P (fun s ↦ if s = 0 then 2 else 0) =
      fun s ↦ if s = 0 then 2 else 0 := by
    ext s; rw [rmdpNominalBellmanOp_stateActionReward hP]
    fin_cases s <;> simp [π, P, uniformStationaryPolicy_apply]; norm_num
  have hval := (eq_rmdpNominalValue_of_fixedPt r hπ hP (by norm_num) (by norm_num) hfix).symm
  refine ⟨r, π, P, hπ, hP, fun h0 ↦ ?_, by rw [hval]; simp⟩
  have h00 := congr_fun h0 0; rw [hval] at h00; simp at h00
/-- Strict separation witness on `Fin 2`: compact `s`-rectangular set with
`rmdpSAValue < rmdpSValue` at every state. -/
theorem exists_rmdpSAValue_lt_rmdpSValue_fin_two :
    ∃ (Ps : Set (Fin 2 → Fin 2 → Fin 2 → ℝ)) (r : Fin 2 → Fin 2 → Fin 2 → ℝ)
      (π : Fin 2 → Fin 2 → ℝ), IsSRectangular Ps ∧ Ps.Nonempty ∧ IsMDPKernelSet Ps ∧
      IsStationaryPolicy π ∧ ∀ s, rmdpSAValue Ps r (1 / 2) π s < rmdpSValue Ps r (1 / 2) π s := by
  let P₀ : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ a s' ↦ if s' = a then 1 else 0
  let P₁ : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ a s' ↦ if s' ≠ a then 1 else 0
  let Ps₀ : Set (Fin 2 → Fin 2 → Fin 2 → ℝ) := {P₀, P₁}
  let Ps : Set (Fin 2 → Fin 2 → Fin 2 → ℝ) := sRectExt Ps₀
  let r : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ _ s' ↦ if s' = 0 then 1 else 0
  let π : Fin 2 → Fin 2 → ℝ := uniformStationaryPolicy; have hP₀ : IsMDPTransitionKernel P₀ :=
    isMDPTransitionKernel_iff_forall_isProbDist.mpr fun _ a ↦ isProbDist_ite_eq a
  have hP₁ : IsMDPTransitionKernel P₁ :=
    isMDPTransitionKernel_iff_forall_isProbDist.mpr fun _ a ↦ by
      rw [isProbDist_iff]; refine ⟨fun s' ↦ by dsimp only [P₁]; split_ifs <;> norm_num, ?_⟩
      fin_cases a <;> simp [P₁, Fin.sum_univ_two]
  have hPs₀ : IsMDPKernelSet Ps₀ := fun P hP ↦ by rcases hP with rfl | rfl <;> assumption
  have hPs₀_ne : Ps₀.Nonempty := ⟨P₀, Set.mem_insert _ _⟩
  have hPs_ne : Ps.Nonempty := nonempty_sRectExt hPs₀_ne; have hPs : IsMDPKernelSet Ps :=
    hPs₀.sRectExt; have hπ := isStationaryPolicy_uniformStationaryPolicy (Fin 2) (Fin 2)
  have hS_fix : rmdpSBellmanOp Ps₀ r (1 / 2) π (fun _ ↦ 1) = fun _ ↦ 1 := by
    ext s; rw [rmdpSBellmanOp_apply]
    have h1 : ∀ P ∈ Ps₀, rmdpNominalBellmanOp r (1 / 2) π P (fun _ ↦ 1) s = 1 := fun P hP ↦ by
      rcases hP with rfl | rfl <;> simp [rmdpNominalBellmanOp_apply, π, P₀, P₁, r,
        uniformStationaryPolicy_apply, Fin.sum_univ_two] <;> norm_num
    rw [Set.EqOn.image_eq h1, hPs₀_ne.image_const, csInf_singleton]
  have hSA_fix : rmdpSABellmanOp Ps r (1 / 2) π (fun _ ↦ 0) = fun _ ↦ 0 := by
    ext s; rw [rmdpSABellmanOp_apply]; refine sum_eq_zero fun a _ ↦ ?_
    have hinf : sInf ((fun P ↦ ∑ s', P s a s' * (r s a s' + 1 / 2 * (0 : ℝ))) '' Ps) = 0 := by
      refine le_antisymm ?_ (le_csInf (hPs_ne.image _) fun _ ⟨P, hP, h⟩ ↦ h ▸
        sum_nonneg fun s' _ ↦ mul_nonneg (hPs.nonneg hP s a s') (by
          dsimp only [r]; split_ifs <;> norm_num)); fin_cases a
      · exact csInf_le (bddBelow_image_saStageVal hPs r (1 / 2) 0 s 0)
          ⟨P₁, subset_sRectExt Ps₀ (Set.mem_insert_of_mem _ rfl), by simp [P₁, r]⟩
      · exact csInf_le (bddBelow_image_saStageVal hPs r (1 / 2) 0 s 1)
          ⟨P₀, subset_sRectExt Ps₀ (Set.mem_insert _ _), by simp [P₀, r]⟩
    rw [hinf, mul_zero]
  have hS_val : rmdpSValue Ps r (1 / 2) π = fun _ ↦ 1 := by
    rw [rmdpSValue_sRectExt]
    exact (eq_rmdpSValue_of_fixedPt hPs₀_ne hPs₀ r (by norm_num) (by norm_num) hπ hS_fix).symm
  have hSA_val : rmdpSAValue Ps r (1 / 2) π = fun _ ↦ 0 :=
    (eq_rmdpSAValue_of_fixedPt hPs_ne hPs r (by norm_num) (by norm_num) hπ hSA_fix).symm
  exact ⟨Ps, r, π, isSRectangular_sRectExt Ps₀, hPs_ne, hPs, hπ,
    fun s ↦ by rw [hSA_val, hS_val]; norm_num⟩
end FinTwoWitnesses
end ProbabilityTheory
