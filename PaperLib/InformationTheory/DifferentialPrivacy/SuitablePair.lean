module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Suitable Pairs and Differential Privacy Bounds

This module develops the axiomatic framework of suitable pairs $(L, U)$ on $[0, 1]$ together with
the tight single-step and closed-form $d$-step upper and lower privacy bound functions for
approximate $(\varepsilon, \delta)$-differential privacy:

1. **Suitable pairs and Galois calculus**: the `InformationTheory.IsSuitablePair` structure on
   $[0, 1]$, projection and complement-duality inequalities, identity pair inhabitation, invariance
   and monotonicity under $d$-fold iteration, the Galois connection equivalence
   $L^d(\alpha) \le \beta \leftrightarrow \alpha \le U^d(\beta)$, interval symmetry,
   complement-duality iteration $U^d(\alpha) \le 1 - L^d(1 - \alpha)$, upper-bound sufficiency
   across complements, and preservation of nonempty infima on $[0, 1]$.
2. **Differential privacy single-step bound functions**: `InformationTheory.dpUpperFn` and
   `InformationTheory.dpLowerFn`, exact complement duality
   $U_{\mathrm{DP}}(\alpha) + L_{\mathrm{DP}}(1 - \alpha) = 1$, three-piece linear/constant
   characterizations on $\mathbb{R}$, enclosure and adjunction composition bounds, and proof that
   $(L_{\mathrm{DP}}, U_{\mathrm{DP}})$ forms a suitable pair
   (`InformationTheory.isSuitablePair_dp`) for all $\varepsilon \ge 0$ and $0 \le \delta < 1$.
3. **Closed-form $d$-step iteration and separation witnesses**: the switching threshold
   `InformationTheory.dpSwitchStep`, closed-form $d$-step bounds `InformationTheory.dpUpperBound`
   and `InformationTheory.dpLowerBound`, exact iteration identities
   $(U_{\mathrm{DP}})^d(\alpha) = p_{\varepsilon, \delta}(d, \alpha)$ and
   $(L_{\mathrm{DP}})^d(\alpha) = q_{\varepsilon, \delta}(d, \alpha)$ across all regimes
   ($\varepsilon = 0$, $\alpha = \delta = 0$, $d \le \tau$, and $d > \tau$), and nontrivial positive
   and negative separation witnesses.

## Main declarations

- `InformationTheory.IsSuitablePair`, `InformationTheory.isSuitablePair_iff`,
  `InformationTheory.isSuitablePair_id`, `InformationTheory.IsSuitablePair.galois_iff`,
  `InformationTheory.IsSuitablePair.symm_mem_Icc`,
  `InformationTheory.IsSuitablePair.iterate_upper_le_one_sub_lower`,
  `InformationTheory.IsSuitablePair.self_le_iterate_comp`,
  `InformationTheory.IsSuitablePair.iterate_comp_le_self`,
  `InformationTheory.IsSuitablePair.iterate_galois_iff`,
  `InformationTheory.IsSuitablePair.iterate_mono_steps_right`,
  `InformationTheory.IsSuitablePair.iterate_antitone_steps_left`,
  `InformationTheory.IsSuitablePair.sufficient_of_upper`,
  `InformationTheory.IsSuitablePair.le_U_sInf_of_forall`,
  `InformationTheory.IsSuitablePair.le_iterate_sInf_of_forall`: suitable pairs and calculus.
- `InformationTheory.dpUpperFn`, `InformationTheory.dpLowerFn`,
  `InformationTheory.dpUpperFn_add_dpLowerFn_one_sub`,
  `InformationTheory.dpLowerFn_eq_one_sub_dpUpperFn`, `InformationTheory.isSuitablePair_dp`:
  single-step differential privacy bound functions and suitability theorem.
- `InformationTheory.dpSwitchStep`, `InformationTheory.dpUpperBound`,
  `InformationTheory.dpLowerBound`, `InformationTheory.dpUpperBound_zero`,
  `InformationTheory.dpUpperBound_mem_Icc`, `InformationTheory.dpUpperFn_iterate_eq_dpUpperBound`,
  `InformationTheory.dpLowerFn_iterate_eq_dpLowerBound`: closed-form $d$-step privacy bounds.
- `InformationTheory.exists_isSuitablePair_nontrivial`,
  `InformationTheory.exists_not_isSuitablePair`: positive and negative separation witnesses.

## References

* Sahel Torkamani, Javad B. Ebrahimi, Parastoo Sadeghi, Rafael G. L. D'Oliveira, Muriel Médard,
  *Optimal Binary Differential Privacy via Graphs*, arXiv:2310.20486 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace InformationTheory

/-! ### Suitable pairs and Galois / iteration calculus -/

/-- A pair $(L, U)$ of real functions forms a suitable pair on $[0, 1]$ if both map $[0, 1]$ into
$[0, 1]$, both are nondecreasing on $[0, 1]$, and for every $\alpha \in [0, 1]$,
$L(\alpha) \le \alpha \le U(\alpha)$, $L(U(\alpha)) \le \alpha \le U(L(\alpha))$, and
$U(\alpha) \le 1 - L(1 - \alpha)$. -/
@[ext]
structure IsSuitablePair (L U : ℝ → ℝ) : Prop where
  /-- $L$ maps $[0, 1]$ into $[0, 1]$. -/
  mapsTo_left : Set.MapsTo L (Set.Icc 0 1) (Set.Icc 0 1)
  /-- $U$ maps $[0, 1]$ into $[0, 1]$. -/
  mapsTo_right : Set.MapsTo U (Set.Icc 0 1) (Set.Icc 0 1)
  /-- $L$ is nondecreasing on $[0, 1]$. -/
  mono_left : MonotoneOn L (Set.Icc 0 1)
  /-- $U$ is nondecreasing on $[0, 1]$. -/
  mono_right : MonotoneOn U (Set.Icc 0 1)
  /-- Pointwise enclosure $L(\alpha) \le \alpha \le U(\alpha)$ on $[0, 1]$. -/
  le_self_le : ∀ ⦃α : ℝ⦄, α ∈ Set.Icc 0 1 → L α ≤ α ∧ α ≤ U α
  /-- Adjunction composition bounds $L(U(\alpha)) \le \alpha \le U(L(\alpha))$ on $[0, 1]$. -/
  comp_le_self_le : ∀ ⦃α : ℝ⦄, α ∈ Set.Icc 0 1 → L (U α) ≤ α ∧ α ≤ U (L α)
  /-- Complement duality $U(\alpha) \le 1 - L(1 - \alpha)$ on $[0, 1]$. -/
  upper_le_one_sub_lower : ∀ ⦃α : ℝ⦄, α ∈ Set.Icc 0 1 → U α ≤ 1 - L (1 - α)

/-- Characterization of `InformationTheory.IsSuitablePair` by its defining conditions. -/
@[grind =]
lemma isSuitablePair_iff (L U : ℝ → ℝ) :
    IsSuitablePair L U ↔
      Set.MapsTo L (Set.Icc 0 1) (Set.Icc 0 1) ∧
      Set.MapsTo U (Set.Icc 0 1) (Set.Icc 0 1) ∧
      MonotoneOn L (Set.Icc 0 1) ∧
      MonotoneOn U (Set.Icc 0 1) ∧
      (∀ ⦃α : ℝ⦄, α ∈ Set.Icc 0 1 → L α ≤ α ∧ α ≤ U α) ∧
      (∀ ⦃α : ℝ⦄, α ∈ Set.Icc 0 1 → L (U α) ≤ α ∧ α ≤ U (L α)) ∧
      (∀ ⦃α : ℝ⦄, α ∈ Set.Icc 0 1 → U α ≤ 1 - L (1 - α)) :=
  ⟨fun h ↦ ⟨h.mapsTo_left, h.mapsTo_right, h.mono_left, h.mono_right,
      h.le_self_le, h.comp_le_self_le, h.upper_le_one_sub_lower⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

private lemma one_sub_mem_Icc {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    1 - α ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr hα.2, sub_le_self 1 hα.1⟩

private lemma monotoneOn_iterate_of {f : ℝ → ℝ} (hmap : Set.MapsTo f (Set.Icc 0 1) (Set.Icc 0 1))
    (hmono : MonotoneOn f (Set.Icc 0 1)) (d : ℕ) :
    MonotoneOn (f^[d]) (Set.Icc 0 1) := by
  induction d with
  | zero => exact monotoneOn_id
  | succ d ih =>
      intro x hx y hy hxy
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hmono (hmap.iterate d hx) (hmap.iterate d hy) (ih hx hy hxy)

section SuitablePairCalculus

variable {L U : ℝ → ℝ}

/-- Lower enclosure $L(\alpha) \le \alpha$ for $\alpha \in [0, 1]$. -/
lemma IsSuitablePair.le_self (h : IsSuitablePair L U) {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    L α ≤ α :=
  (h.le_self_le hα).1

/-- Upper enclosure $\alpha \le U(\alpha)$ for $\alpha \in [0, 1]$. -/
lemma IsSuitablePair.self_le (h : IsSuitablePair L U) {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    α ≤ U α :=
  (h.le_self_le hα).2

/-- Composition upper bound $L(U(\alpha)) \le \alpha$ for $\alpha \in [0, 1]$. -/
lemma IsSuitablePair.comp_le (h : IsSuitablePair L U) {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    L (U α) ≤ α :=
  (h.comp_le_self_le hα).1

/-- Composition lower bound $\alpha \le U(L(\alpha))$ for $\alpha \in [0, 1]$. -/
lemma IsSuitablePair.le_comp (h : IsSuitablePair L U) {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    α ≤ U (L α) :=
  (h.comp_le_self_le hα).2

/-- Dual lower enclosure $1 - U(1 - \alpha) \le \alpha$ for $\alpha \in [0, 1]$. -/
lemma IsSuitablePair.one_sub_upper_le (h : IsSuitablePair L U) {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    1 - U (1 - α) ≤ α := by
  linarith [h.self_le (one_sub_mem_Icc hα)]

/-- Complement upper bound $L(1 - \alpha) \le 1 - U(\alpha)$ for $\alpha \in [0, 1]$. -/
lemma IsSuitablePair.lower_one_sub_le (h : IsSuitablePair L U) {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    L (1 - α) ≤ 1 - U α := by
  linarith [h.upper_le_one_sub_lower hα]

/-- The identity pair $(\mathrm{id}, \mathrm{id})$ is a suitable pair on $[0, 1]$. -/
theorem isSuitablePair_id : IsSuitablePair id id where
  mapsTo_left := Set.mapsTo_id _
  mapsTo_right := Set.mapsTo_id _
  mono_left := monotoneOn_id
  mono_right := monotoneOn_id
  le_self_le := fun _ _ ↦ ⟨le_rfl, le_rfl⟩
  comp_le_self_le := fun _ _ ↦ ⟨le_rfl, le_rfl⟩
  upper_le_one_sub_lower := fun _ _ ↦ by simp

/-- $d$-fold iteration of $L$ maps $[0, 1]$ into $[0, 1]$. -/
lemma IsSuitablePair.iterate_mem_Icc_left (h : IsSuitablePair L U) (d : ℕ)
    {α : ℝ} (hα : α ∈ Set.Icc 0 1) : L^[d] α ∈ Set.Icc 0 1 :=
  h.mapsTo_left.iterate d hα

/-- $d$-fold iteration of $U$ maps $[0, 1]$ into $[0, 1]$. -/
lemma IsSuitablePair.iterate_mem_Icc_right (h : IsSuitablePair L U) (d : ℕ)
    {α : ℝ} (hα : α ∈ Set.Icc 0 1) : U^[d] α ∈ Set.Icc 0 1 :=
  h.mapsTo_right.iterate d hα

/-- $d$-fold iteration of $L$ is nondecreasing on $[0, 1]$. -/
lemma IsSuitablePair.monoOn_iterate_left (h : IsSuitablePair L U) (d : ℕ) :
    MonotoneOn (L^[d]) (Set.Icc 0 1) :=
  monotoneOn_iterate_of h.mapsTo_left h.mono_left d

/-- $d$-fold iteration of $U$ is nondecreasing on $[0, 1]$. -/
lemma IsSuitablePair.monoOn_iterate_right (h : IsSuitablePair L U) (d : ℕ) :
    MonotoneOn (U^[d]) (Set.Icc 0 1) :=
  monotoneOn_iterate_of h.mapsTo_right h.mono_right d

/-- Galois adjunction equivalence
$L(\alpha_1) \le \alpha_2 \leftrightarrow \alpha_1 \le U(\alpha_2)$
for $\alpha_1, \alpha_2 \in [0, 1]$. -/
theorem IsSuitablePair.galois_iff (h : IsSuitablePair L U) {α₁ α₂ : ℝ}
    (h₁ : α₁ ∈ Set.Icc 0 1) (h₂ : α₂ ∈ Set.Icc 0 1) :
    L α₁ ≤ α₂ ↔ α₁ ≤ U α₂ :=
  ⟨fun hle ↦ le_trans (h.le_comp h₁) (h.mono_right (h.mapsTo_left h₁) h₂ hle),
   fun hle ↦ le_trans (h.mono_left h₁ (h.mapsTo_right h₂) hle) (h.comp_le h₂)⟩

/-- Interval symmetry $\alpha_2 \in [L(\alpha_1), U(\alpha_1)] \leftrightarrow
\alpha_1 \in [L(\alpha_2), U(\alpha_2)]$ for $\alpha_1, \alpha_2 \in [0, 1]$. -/
theorem IsSuitablePair.symm_mem_Icc (h : IsSuitablePair L U) {α₁ α₂ : ℝ}
    (h₁ : α₁ ∈ Set.Icc 0 1) (h₂ : α₂ ∈ Set.Icc 0 1) :
    α₂ ∈ Set.Icc (L α₁) (U α₁) ↔ α₁ ∈ Set.Icc (L α₂) (U α₂) := by
  simp only [Set.mem_Icc, h.galois_iff h₁ h₂, ← h.galois_iff h₂ h₁, and_comm]

/-- $d$-step complement duality $U^d(\alpha) \le 1 - L^d(1 - \alpha)$ for $\alpha \in [0, 1]$
and $d \in \mathbb{N}$. -/
theorem IsSuitablePair.iterate_upper_le_one_sub_lower (h : IsSuitablePair L U)
    {α : ℝ} (hα : α ∈ Set.Icc 0 1) (d : ℕ) :
    U^[d] α ≤ 1 - L^[d] (1 - α) := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hL : 1 - L^[d] (1 - α) ∈ Set.Icc 0 1 :=
        one_sub_mem_Icc (h.iterate_mem_Icc_left d (one_sub_mem_Icc hα))
      have h1 : U (U^[d] α) ≤ U (1 - L^[d] (1 - α)) :=
        h.mono_right (h.iterate_mem_Icc_right d hα) hL ih
      have h2 : U (1 - L^[d] (1 - α)) ≤ 1 - L (1 - (1 - L^[d] (1 - α))) :=
        h.upper_le_one_sub_lower hL
      simpa [sub_sub_cancel] using le_trans h1 h2

/-- $d$-step adjunction lower bound $\alpha \le U^d(L^d(\alpha))$ for $\alpha \in [0, 1]$
and $d \in \mathbb{N}$. -/
theorem IsSuitablePair.self_le_iterate_comp (h : IsSuitablePair L U)
    {α : ℝ} (hα : α ∈ Set.Icc 0 1) (d : ℕ) :
    α ≤ U^[d] (L^[d] α) := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
      have hLd : L^[d] α ∈ Set.Icc 0 1 := h.iterate_mem_Icc_left d hα
      have hULd : U (L (L^[d] α)) ∈ Set.Icc 0 1 :=
        h.mapsTo_right (h.mapsTo_left hLd)
      exact le_trans ih (h.monoOn_iterate_right d hLd hULd (h.le_comp hLd))

/-- $d$-step adjunction upper bound $L^d(U^d(\alpha)) \le \alpha$ for $\alpha \in [0, 1]$
and $d \in \mathbb{N}$. -/
theorem IsSuitablePair.iterate_comp_le_self (h : IsSuitablePair L U)
    {α : ℝ} (hα : α ∈ Set.Icc 0 1) (d : ℕ) :
    L^[d] (U^[d] α) ≤ α := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
      have hUd : U^[d] α ∈ Set.Icc 0 1 := h.iterate_mem_Icc_right d hα
      have hLUd : L (U (U^[d] α)) ∈ Set.Icc 0 1 :=
        h.mapsTo_left (h.mapsTo_right hUd)
      exact le_trans (h.monoOn_iterate_left d hLUd hUd (h.comp_le hUd)) ih

/-- $d$-step Galois adjunction equivalence
$L^d(\alpha) \le \beta \leftrightarrow \alpha \le U^d(\beta)$ for $\alpha, \beta \in [0, 1]$
and $d \in \mathbb{N}$. -/
theorem IsSuitablePair.iterate_galois_iff (h : IsSuitablePair L U) {α β : ℝ}
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (d : ℕ) :
    L^[d] α ≤ β ↔ α ≤ U^[d] β :=
  ⟨fun hle ↦ le_trans (h.self_le_iterate_comp hα d)
      (h.monoOn_iterate_right d (h.iterate_mem_Icc_left d hα) hβ hle),
   fun hle ↦ le_trans (h.monoOn_iterate_left d hα (h.iterate_mem_Icc_right d hβ) hle)
      (h.iterate_comp_le_self hβ d)⟩

/-- Monotonicity of $U^d(\alpha)$ in the step count $d \in \mathbb{N}$ for
$\alpha \in [0, 1]$. -/
theorem IsSuitablePair.iterate_mono_steps_right (h : IsSuitablePair L U)
    {α : ℝ} (hα : α ∈ Set.Icc 0 1) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    U^[d₁] α ≤ U^[d₂] α := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  clear hd
  induction k with
  | zero => simp
  | succ k ih =>
      rw [← add_assoc, Function.iterate_succ_apply']
      exact le_trans ih (h.self_le (h.iterate_mem_Icc_right (d₁ + k) hα))

/-- Antitonicity of $L^d(\alpha)$ in the step count $d \in \mathbb{N}$ for
$\alpha \in [0, 1]$. -/
theorem IsSuitablePair.iterate_antitone_steps_left (h : IsSuitablePair L U)
    {α : ℝ} (hα : α ∈ Set.Icc 0 1) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    L^[d₂] α ≤ L^[d₁] α := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  clear hd
  induction k with
  | zero => simp
  | succ k ih =>
      rw [← add_assoc, Function.iterate_succ_apply']
      exact le_trans (h.le_self (h.iterate_mem_Icc_left (d₁ + k) hα)) ih

/-- Sufficiency of mutual $d$-step upper bounds $\alpha \le U^d(\beta)$ and $\beta \le U^d(\alpha)$
for all six complementary lower and upper $d$-step inequalities. -/
theorem IsSuitablePair.sufficient_of_upper (h : IsSuitablePair L U) {α β : ℝ}
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (d : ℕ)
    (hαβ : α ≤ U^[d] β) (hβα : β ≤ U^[d] α) :
    L^[d] (1 - α) ≤ 1 - β ∧
    1 - α ≤ U^[d] (1 - β) ∧
    L^[d] (1 - β) ≤ 1 - α ∧
    1 - β ≤ U^[d] (1 - α) ∧
    L^[d] β ≤ α ∧
    L^[d] α ≤ β := by
  have h1 : L^[d] (1 - α) ≤ 1 - β := by
    linarith [h.iterate_upper_le_one_sub_lower hα d]
  have h3 : L^[d] (1 - β) ≤ 1 - α := by
    linarith [h.iterate_upper_le_one_sub_lower hβ d]
  have h2 : 1 - α ≤ U^[d] (1 - β) :=
    (h.iterate_galois_iff (one_sub_mem_Icc hα) (one_sub_mem_Icc hβ) d).mp h1
  have h4 : 1 - β ≤ U^[d] (1 - α) :=
    (h.iterate_galois_iff (one_sub_mem_Icc hβ) (one_sub_mem_Icc hα) d).mp h3
  have h5 : L^[d] β ≤ α := (h.iterate_galois_iff hβ hα d).mpr hβα
  have h6 : L^[d] α ≤ β := (h.iterate_galois_iff hα hβ d).mpr hαβ
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private lemma sInf_mem_Icc {S : Set ℝ} (hSne : S.Nonempty)
    (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) : sInf S ∈ Set.Icc (0 : ℝ) 1 := by
  have ⟨y₀, hy₀⟩ := hSne
  have hbdd : BddBelow S := ⟨0, fun y hy ↦ (hS y hy).1⟩
  exact ⟨le_csInf hSne fun y hy ↦ (hS y hy).1, le_trans (csInf_le hbdd hy₀) (hS y₀ hy₀).2⟩

/-- Preservation of nonempty infima on $[0, 1]$ by $U^d$: if $\gamma \le U^d(y)$ for all
$y \in S$, then $\gamma \le U^d(\inf S)$. -/
theorem IsSuitablePair.le_iterate_sInf_of_forall (h : IsSuitablePair L U) {S : Set ℝ}
    (hSne : S.Nonempty) (hS : ∀ y ∈ S, y ∈ Set.Icc 0 1) {γ : ℝ}
    (hγ : γ ∈ Set.Icc 0 1) (d : ℕ) (hbound : ∀ y ∈ S, γ ≤ U^[d] y) :
    γ ≤ U^[d] (sInf S) := by
  have hsInf : sInf S ∈ Set.Icc 0 1 := sInf_mem_Icc hSne hS
  rw [← h.iterate_galois_iff hγ hsInf d]
  exact le_csInf hSne fun y hy ↦ (h.iterate_galois_iff hγ (hS y hy) d).mpr (hbound y hy)

/-- Preservation of nonempty infima on $[0, 1]$ by $U$: if $\gamma \le U(y)$ for all
$y \in S$, then $\gamma \le U(\inf S)$. -/
theorem IsSuitablePair.le_U_sInf_of_forall (h : IsSuitablePair L U) {S : Set ℝ}
    (hSne : S.Nonempty) (hS : ∀ y ∈ S, y ∈ Set.Icc 0 1) {γ : ℝ}
    (hγ : γ ∈ Set.Icc 0 1) (hbound : ∀ y ∈ S, γ ≤ U y) :
    γ ≤ U (sInf S) := by
  simpa using h.le_iterate_sInf_of_forall hSne hS hγ 1 hbound

end SuitablePairCalculus

/-! ### Single-step differential privacy bound functions -/

section SingleStepDP

/-- Tight single-step $(\varepsilon, \delta)$-differential privacy upper bound function
$U_{\mathrm{DP}}(\alpha) = \min\bigl(e^\varepsilon \alpha + \delta,
(e^\varepsilon + \delta - 1 + \alpha) / e^\varepsilon, 1\bigr)$. -/
noncomputable def dpUpperFn (ε δ α : ℝ) : ℝ :=
  min (Real.exp ε * α + δ) (min ((Real.exp ε + δ - 1 + α) / Real.exp ε) 1)

/-- Unfolding formula for `InformationTheory.dpUpperFn`. -/
lemma dpUpperFn_def (ε δ : ℝ) :
    dpUpperFn ε δ = fun α ↦
      min (Real.exp ε * α + δ) (min ((Real.exp ε + δ - 1 + α) / Real.exp ε) 1) := rfl

/-- Pointwise evaluation of `InformationTheory.dpUpperFn`. -/
@[simp, grind =]
lemma dpUpperFn_apply (ε δ α : ℝ) :
    dpUpperFn ε δ α =
      min (Real.exp ε * α + δ) (min ((Real.exp ε + δ - 1 + α) / Real.exp ε) 1) := rfl

/-- Tight single-step $(\varepsilon, \delta)$-differential privacy lower bound function
$L_{\mathrm{DP}}(\alpha) = \max\bigl(e^\varepsilon \alpha - \delta - e^\varepsilon + 1,
(\alpha - \delta) / e^\varepsilon, 0\bigr)$. -/
noncomputable def dpLowerFn (ε δ α : ℝ) : ℝ :=
  max (Real.exp ε * α - δ - Real.exp ε + 1) (max ((α - δ) / Real.exp ε) 0)

/-- Unfolding formula for `InformationTheory.dpLowerFn`. -/
lemma dpLowerFn_def (ε δ : ℝ) :
    dpLowerFn ε δ = fun α ↦
      max (Real.exp ε * α - δ - Real.exp ε + 1) (max ((α - δ) / Real.exp ε) 0) := rfl

/-- Pointwise evaluation of `InformationTheory.dpLowerFn`. -/
@[simp, grind =]
lemma dpLowerFn_apply (ε δ α : ℝ) :
    dpLowerFn ε δ α =
      max (Real.exp ε * α - δ - Real.exp ε + 1) (max ((α - δ) / Real.exp ε) 0) := rfl

/-- Complement duality $U_{\mathrm{DP}}(\alpha) + L_{\mathrm{DP}}(1 - \alpha) = 1$ for all
$\varepsilon, \delta, \alpha \in \mathbb{R}$. -/
theorem dpUpperFn_add_dpLowerFn_one_sub (ε δ α : ℝ) :
    dpUpperFn ε δ α + dpLowerFn ε δ (1 - α) = 1 := by
  have hexp : Real.exp ε ≠ 0 := Real.exp_ne_zero ε
  have h1 : Real.exp ε * (1 - α) - δ - Real.exp ε + 1 = 1 - (Real.exp ε * α + δ) := by ring
  have h2 : (1 - α - δ) / Real.exp ε = 1 - (Real.exp ε + δ - 1 + α) / Real.exp ε := by
    field_simp
    ring
  simp only [dpUpperFn_apply, dpLowerFn_apply, h1, h2]
  grind

/-- Complement representation $L_{\mathrm{DP}}(\alpha) = 1 - U_{\mathrm{DP}}(1 - \alpha)$ for all
$\varepsilon, \delta, \alpha \in \mathbb{R}$. -/
lemma dpLowerFn_eq_one_sub_dpUpperFn (ε δ α : ℝ) :
    dpLowerFn ε δ α = 1 - dpUpperFn ε δ (1 - α) := by
  have h := dpUpperFn_add_dpLowerFn_one_sub ε δ (1 - α)
  rw [sub_sub_cancel] at h
  linarith

private lemma exp_mul_add_le_div_of_le {ε δ α : ℝ} (hε : 0 ≤ ε)
    (hα : α ≤ (1 - δ) / (Real.exp ε + 1)) :
    Real.exp ε * α + δ ≤ (Real.exp ε + δ - 1 + α) / Real.exp ε := by
  have hexp_pos : 0 < Real.exp ε := Real.exp_pos ε
  have hexp_ge : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hplus_pos : 0 < Real.exp ε + 1 := by positivity
  have hmul : (Real.exp ε + 1) * α ≤ 1 - δ := by
    rw [mul_comm]
    exact (le_div_iff₀ hplus_pos).mp hα
  have hprod : (Real.exp ε - 1) * ((Real.exp ε + 1) * α - (1 - δ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hexp_ge) (sub_nonpos.mpr hmul)
  rw [le_div_iff₀ hexp_pos]
  nlinarith

private lemma div_le_exp_mul_add_of_le {ε δ α : ℝ} (hε : 0 ≤ ε)
    (hα : (1 - δ) / (Real.exp ε + 1) ≤ α) :
    (Real.exp ε + δ - 1 + α) / Real.exp ε ≤ Real.exp ε * α + δ := by
  have hexp_pos : 0 < Real.exp ε := Real.exp_pos ε
  have hexp_ge : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hplus_pos : 0 < Real.exp ε + 1 := by positivity
  have hmul : 1 - δ ≤ (Real.exp ε + 1) * α := by
    rw [mul_comm]
    exact (div_le_iff₀ hplus_pos).mp hα
  have hprod : 0 ≤ (Real.exp ε - 1) * ((Real.exp ε + 1) * α - (1 - δ)) :=
    mul_nonneg (sub_nonneg.mpr hexp_ge) (sub_nonneg.mpr hmul)
  rw [div_le_iff₀ hexp_pos]
  nlinarith

/-- First linear branch of `InformationTheory.dpUpperFn`: for
$\alpha \le (1 - \delta)/(e^\varepsilon + 1)$,
$U_{\mathrm{DP}}(\alpha) = e^\varepsilon \alpha + \delta$. -/
lemma dpUpperFn_eq_of_le {ε δ : ℝ} (hε : 0 ≤ ε) (_hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {α : ℝ} (hα : α ≤ (1 - δ) / (Real.exp ε + 1)) :
    dpUpperFn ε δ α = Real.exp ε * α + δ := by
  have hexp_ge : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hplus_pos : 0 < Real.exp ε + 1 := by positivity
  have hmul : (Real.exp ε + 1) * α ≤ 1 - δ := by
    rw [mul_comm]
    exact (le_div_iff₀ hplus_pos).mp hα
  have hle1 : Real.exp ε * α + δ ≤ 1 := by
    rcases le_total 0 α with hα0 | hα0
    · linarith
    · nlinarith
  rw [dpUpperFn_apply, min_eq_left]
  exact le_min (exp_mul_add_le_div_of_le hε hα) hle1

/-- Middle linear branch of `InformationTheory.dpUpperFn`: for
$\alpha \in [(1 - \delta)/(e^\varepsilon + 1), 1 - \delta]$,
$U_{\mathrm{DP}}(\alpha) = (e^\varepsilon + \delta - 1 + \alpha) / e^\varepsilon$. -/
lemma dpUpperFn_eq_of_mem_Icc {ε δ : ℝ} (hε : 0 ≤ ε) (_hδ0 : 0 ≤ δ) (_hδ1 : δ < 1)
    {α : ℝ} (hα : α ∈ Set.Icc ((1 - δ) / (Real.exp ε + 1)) (1 - δ)) :
    dpUpperFn ε δ α = (Real.exp ε + δ - 1 + α) / Real.exp ε := by
  have hexp_pos : 0 < Real.exp ε := Real.exp_pos ε
  have hle1 : (Real.exp ε + δ - 1 + α) / Real.exp ε ≤ 1 := by
    rw [div_le_one hexp_pos]
    linarith [hα.2]
  rw [dpUpperFn_apply, min_eq_left hle1, min_eq_right (div_le_exp_mul_add_of_le hε hα.1)]

/-- Saturated constant branch of `InformationTheory.dpUpperFn`: for $1 - \delta \le \alpha$,
$U_{\mathrm{DP}}(\alpha) = 1$. -/
lemma dpUpperFn_eq_one_of_le {ε δ : ℝ} (hε : 0 ≤ ε) (_hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {α : ℝ} (hα : 1 - δ ≤ α) :
    dpUpperFn ε δ α = 1 := by
  have hexp_pos : 0 < Real.exp ε := Real.exp_pos ε
  have hexp_ge : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hα_pos : 0 < α := by linarith
  have h1 : 1 ≤ Real.exp ε * α + δ := by nlinarith
  have h2 : 1 ≤ (Real.exp ε + δ - 1 + α) / Real.exp ε := by
    rw [le_div_iff₀ hexp_pos]
    linarith
  rw [dpUpperFn_apply, min_eq_right h2, min_eq_right h1]

/-- Zero floor branch of `InformationTheory.dpLowerFn`: for $\alpha \le \delta$,
$L_{\mathrm{DP}}(\alpha) = 0$. -/
lemma dpLowerFn_eq_zero_of_le {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {α : ℝ} (hα : α ≤ δ) :
    dpLowerFn ε δ α = 0 := by
  rw [dpLowerFn_eq_one_sub_dpUpperFn, dpUpperFn_eq_one_of_le hε hδ0 hδ1 (by linarith), sub_self]

/-- Middle linear branch of `InformationTheory.dpLowerFn`: for
$\alpha \in [\delta, (\delta + e^\varepsilon)/(e^\varepsilon + 1)]$,
$L_{\mathrm{DP}}(\alpha) = (\alpha - \delta) / e^\varepsilon$. -/
lemma dpLowerFn_eq_of_mem_Icc {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {α : ℝ} (hα : α ∈ Set.Icc δ ((δ + Real.exp ε) / (Real.exp ε + 1))) :
    dpLowerFn ε δ α = (α - δ) / Real.exp ε := by
  have hexp_ne : Real.exp ε ≠ 0 := Real.exp_ne_zero ε
  have hplus_ne : Real.exp ε + 1 ≠ 0 := by positivity
  have h1 : (1 - δ) / (Real.exp ε + 1) ≤ 1 - α := by
    have hsub : 1 - (δ + Real.exp ε) / (Real.exp ε + 1) ≤ 1 - α := sub_le_sub_left hα.2 1
    have heq : 1 - (δ + Real.exp ε) / (Real.exp ε + 1) = (1 - δ) / (Real.exp ε + 1) := by
      field_simp
      ring
    rwa [heq] at hsub
  have h2 : 1 - α ≤ 1 - δ := sub_le_sub_left hα.1 1
  rw [dpLowerFn_eq_one_sub_dpUpperFn, dpUpperFn_eq_of_mem_Icc hε hδ0 hδ1 ⟨h1, h2⟩]
  field_simp
  ring

/-- Upper linear branch of `InformationTheory.dpLowerFn`: for
$(\delta + e^\varepsilon)/(e^\varepsilon + 1) \le \alpha$,
$L_{\mathrm{DP}}(\alpha) = e^\varepsilon \alpha - \delta - e^\varepsilon + 1$. -/
lemma dpLowerFn_eq_of_le {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {α : ℝ} (hα : (δ + Real.exp ε) / (Real.exp ε + 1) ≤ α) :
    dpLowerFn ε δ α = Real.exp ε * α - δ - Real.exp ε + 1 := by
  have hplus_ne : Real.exp ε + 1 ≠ 0 := by positivity
  have h1 : 1 - α ≤ (1 - δ) / (Real.exp ε + 1) := by
    have hsub : 1 - α ≤ 1 - (δ + Real.exp ε) / (Real.exp ε + 1) := sub_le_sub_left hα 1
    have heq : 1 - (δ + Real.exp ε) / (Real.exp ε + 1) = (1 - δ) / (Real.exp ε + 1) := by
      field_simp
      ring
    rwa [heq] at hsub
  rw [dpLowerFn_eq_one_sub_dpUpperFn, dpUpperFn_eq_of_le hε hδ0 hδ1 h1]
  ring

private lemma self_le_dpUpperFn {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ)
    {α : ℝ} (hα : α ∈ Set.Icc 0 1) : α ≤ dpUpperFn ε δ α := by
  have hexp_pos : 0 < Real.exp ε := Real.exp_pos ε
  have hexp_ge : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have h1 : α ≤ Real.exp ε * α + δ := by nlinarith [hα.1]
  have h2 : α ≤ (Real.exp ε + δ - 1 + α) / Real.exp ε := by
    rw [le_div_iff₀ hexp_pos]
    nlinarith [hα.2]
  rw [dpUpperFn_apply]
  exact le_min h1 (le_min h2 hα.2)

/-- Pointwise enclosure $L_{\mathrm{DP}}(\alpha) \le \alpha \le U_{\mathrm{DP}}(\alpha)$ for
$\varepsilon \ge 0$, $0 \le \delta < 1$, and $\alpha \in [0, 1]$. -/
lemma dpLowerFn_le_self_and_self_le_dpUpperFn {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (_hδ1 : δ < 1) {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    dpLowerFn ε δ α ≤ α ∧ α ≤ dpUpperFn ε δ α := by
  refine ⟨?_, self_le_dpUpperFn hε hδ0 hα⟩
  rw [dpLowerFn_eq_one_sub_dpUpperFn]
  linarith [self_le_dpUpperFn hε hδ0 (one_sub_mem_Icc hα)]

private lemma dpLowerFn_dpUpperFn_le {ε δ : ℝ} {α : ℝ} (hα : 0 ≤ α) :
    dpLowerFn ε δ (dpUpperFn ε δ α) ≤ α := by
  have hexp_pos : 0 < Real.exp ε := Real.exp_pos ε
  have hU1 : dpUpperFn ε δ α ≤ Real.exp ε * α + δ := by
    rw [dpUpperFn_apply]
    exact min_le_left _ _
  have hU2 : dpUpperFn ε δ α ≤ (Real.exp ε + δ - 1 + α) / Real.exp ε := by
    rw [dpUpperFn_apply]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  rw [dpLowerFn_apply]
  refine max_le ?_ (max_le ?_ hα)
  · rw [le_div_iff₀ hexp_pos] at hU2
    linarith
  · rw [div_le_iff₀ hexp_pos]
    linarith

/-- Adjunction composition bounds
$L_{\mathrm{DP}}(U_{\mathrm{DP}}(\alpha)) \le \alpha \le
U_{\mathrm{DP}}(L_{\mathrm{DP}}(\alpha))$ for
$\varepsilon \ge 0$, $0 \le \delta < 1$, and $\alpha \in [0, 1]$. -/
lemma dpLowerFn_dpUpperFn_le_and_le_dpUpperFn_dpLowerFn {ε δ : ℝ}
    (_hε : 0 ≤ ε) (_hδ0 : 0 ≤ δ) (_hδ1 : δ < 1) {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    dpLowerFn ε δ (dpUpperFn ε δ α) ≤ α ∧ α ≤ dpUpperFn ε δ (dpLowerFn ε δ α) := by
  refine ⟨dpLowerFn_dpUpperFn_le hα.1, ?_⟩
  have h := dpLowerFn_dpUpperFn_le (ε := ε) (δ := δ) (one_sub_mem_Icc hα).1
  rw [dpLowerFn_eq_one_sub_dpUpperFn] at h
  rw [dpLowerFn_eq_one_sub_dpUpperFn]
  linarith

/-- For all $\varepsilon \ge 0$ and $0 \le \delta < 1$, $(L_{\mathrm{DP}}, U_{\mathrm{DP}})$ forms
a suitable pair on $[0, 1]$. -/
theorem isSuitablePair_dp {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsSuitablePair (dpLowerFn ε δ) (dpUpperFn ε δ) := by
  have hexp_pos : 0 < Real.exp ε := Real.exp_pos ε
  have hexp_ge : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hmaps_right : Set.MapsTo (dpUpperFn ε δ) (Set.Icc 0 1) (Set.Icc 0 1) := by
    rintro α ⟨hα0, _⟩
    rw [Set.mem_Icc, dpUpperFn_apply]
    refine ⟨le_min (by positivity) (le_min ?_ zero_le_one),
      le_trans (min_le_right _ _) (min_le_right _ _)⟩
    exact div_nonneg (by linarith) hexp_pos.le
  have hmaps_left : Set.MapsTo (dpLowerFn ε δ) (Set.Icc 0 1) (Set.Icc 0 1) := by
    intro α hα
    rw [dpLowerFn_eq_one_sub_dpUpperFn]
    exact one_sub_mem_Icc (hmaps_right (one_sub_mem_Icc hα))
  have hmono_right : MonotoneOn (dpUpperFn ε δ) (Set.Icc 0 1) := by
    intro a _ b _ hab
    simp only [dpUpperFn_apply]
    refine min_le_min (by gcongr) (min_le_min ?_ le_rfl)
    exact div_le_div_of_nonneg_right (by linarith) hexp_pos.le
  have hmono_left : MonotoneOn (dpLowerFn ε δ) (Set.Icc 0 1) := by
    intro a _ b _ hab
    simp only [dpLowerFn_apply]
    refine max_le_max (by gcongr) (max_le_max ?_ le_rfl)
    exact div_le_div_of_nonneg_right (by linarith) hexp_pos.le
  exact
    { mapsTo_left := hmaps_left
      mapsTo_right := hmaps_right
      mono_left := hmono_left
      mono_right := hmono_right
      le_self_le := fun α hα ↦ dpLowerFn_le_self_and_self_le_dpUpperFn hε hδ0 hδ1 hα
      comp_le_self_le := fun α hα ↦
        dpLowerFn_dpUpperFn_le_and_le_dpUpperFn_dpLowerFn hε hδ0 hδ1 hα
      upper_le_one_sub_lower := fun α _ ↦ by
        linarith [dpUpperFn_add_dpLowerFn_one_sub ε δ α] }

end SingleStepDP

/-! ### Closed-form $d$-step iteration and separation witnesses -/

section ClosedFormIteration

/-- Switching step threshold $\tau_{\varepsilon, \delta}(\alpha)$ for iterated
$(\varepsilon, \delta)$-differential privacy upper bounds. -/
noncomputable def dpSwitchStep (ε δ α : ℝ) : ℕ :=
  Int.toNat ⌈(1 / ε) * Real.log
    ((Real.exp ε + 2 * δ - 1) / ((Real.exp ε + 1) * (Real.exp ε * α - α + δ)))⌉

/-- Unfolding formula for `InformationTheory.dpSwitchStep`. -/
lemma dpSwitchStep_def (ε δ : ℝ) :
    dpSwitchStep ε δ = fun α ↦ Int.toNat ⌈(1 / ε) * Real.log
      ((Real.exp ε + 2 * δ - 1) / ((Real.exp ε + 1) * (Real.exp ε * α - α + δ)))⌉ := rfl

/-- Pointwise evaluation of `InformationTheory.dpSwitchStep`. -/
@[simp, grind =]
lemma dpSwitchStep_apply (ε δ α : ℝ) :
    dpSwitchStep ε δ α = Int.toNat ⌈(1 / ε) * Real.log
      ((Real.exp ε + 2 * δ - 1) / ((Real.exp ε + 1) * (Real.exp ε * α - α + δ)))⌉ := rfl

/-- Closed-form $d$-step $(\varepsilon, \delta)$-differential privacy upper bound
$p_{\varepsilon, \delta}(d, \alpha)$. -/
noncomputable def dpUpperBound (ε δ : ℝ) (d : ℕ) (α : ℝ) : ℝ :=
  if ε = 0 then min (α + d * δ) 1
  else if α = 0 ∧ δ = 0 then 0
  else if d ≤ dpSwitchStep ε δ α then
    Real.exp (d * ε) * α + δ * (Real.exp (d * ε) - 1) / (Real.exp ε - 1)
  else
    min 1 (Real.exp ((2 * (dpSwitchStep ε δ α : ℝ) - d) * ε) * α + 1 -
      1 / Real.exp ((d - (dpSwitchStep ε δ α : ℝ)) * ε) +
      δ * (Real.exp ((dpSwitchStep ε δ α : ℝ) * ε) +
        Real.exp ((d - (dpSwitchStep ε δ α : ℝ)) * ε) - 2) /
      (Real.exp ((d - (dpSwitchStep ε δ α : ℝ)) * ε) * (Real.exp ε - 1)))

/-- Unfolding formula for `InformationTheory.dpUpperBound`. -/
lemma dpUpperBound_def (ε δ : ℝ) (d : ℕ) :
    dpUpperBound ε δ d = fun α ↦
      if ε = 0 then min (α + d * δ) 1
      else if α = 0 ∧ δ = 0 then 0
      else if d ≤ dpSwitchStep ε δ α then
        Real.exp (d * ε) * α + δ * (Real.exp (d * ε) - 1) / (Real.exp ε - 1)
      else
        min 1 (Real.exp ((2 * (dpSwitchStep ε δ α : ℝ) - d) * ε) * α + 1 -
          1 / Real.exp ((d - (dpSwitchStep ε δ α : ℝ)) * ε) +
          δ * (Real.exp ((dpSwitchStep ε δ α : ℝ) * ε) +
            Real.exp ((d - (dpSwitchStep ε δ α : ℝ)) * ε) - 2) /
          (Real.exp ((d - (dpSwitchStep ε δ α : ℝ)) * ε) * (Real.exp ε - 1))) := rfl

/-- Pointwise evaluation of `InformationTheory.dpUpperBound`. -/
@[simp, grind =]
lemma dpUpperBound_apply (ε δ : ℝ) (d : ℕ) (α : ℝ) :
    dpUpperBound ε δ d α =
      if ε = 0 then min (α + d * δ) 1
      else if α = 0 ∧ δ = 0 then 0
      else if d ≤ dpSwitchStep ε δ α then
        Real.exp (d * ε) * α + δ * (Real.exp (d * ε) - 1) / (Real.exp ε - 1)
      else
        min 1 (Real.exp ((2 * (dpSwitchStep ε δ α : ℝ) - d) * ε) * α + 1 -
          1 / Real.exp ((d - (dpSwitchStep ε δ α : ℝ)) * ε) +
          δ * (Real.exp ((dpSwitchStep ε δ α : ℝ) * ε) +
            Real.exp ((d - (dpSwitchStep ε δ α : ℝ)) * ε) - 2) /
          (Real.exp ((d - (dpSwitchStep ε δ α : ℝ)) * ε) * (Real.exp ε - 1))) := rfl

/-- Closed-form $d$-step $(\varepsilon, \delta)$-differential privacy lower bound
$1 - p_{\varepsilon, \delta}(d, 1 - \alpha)$. -/
noncomputable def dpLowerBound (ε δ : ℝ) (d : ℕ) (α : ℝ) : ℝ :=
  1 - dpUpperBound ε δ d (1 - α)

/-- Unfolding formula for `InformationTheory.dpLowerBound`. -/
lemma dpLowerBound_def (ε δ : ℝ) (d : ℕ) :
    dpLowerBound ε δ d = fun α ↦ 1 - dpUpperBound ε δ d (1 - α) := rfl

/-- Pointwise evaluation of `InformationTheory.dpLowerBound`. -/
@[simp, grind =]
lemma dpLowerBound_apply (ε δ : ℝ) (d : ℕ) (α : ℝ) :
    dpLowerBound ε δ d α = 1 - dpUpperBound ε δ d (1 - α) := rfl

/-- Zero-step evaluation of `InformationTheory.dpUpperBound`:
$p_{\varepsilon, \delta}(0, \alpha) = \alpha$ for $\alpha \in [0, 1]$. -/
@[grind =]
lemma dpUpperBound_zero (ε δ : ℝ) {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    dpUpperBound ε δ 0 α = α := by
  rw [dpUpperBound_apply]
  split_ifs with hε h0 h1
  · simp [hα.2]
  · exact h0.1.symm
  · simp
  · exact absurd (Nat.zero_le _) h1

private noncomputable def dpStepOne (ε δ x : ℝ) : ℝ := Real.exp ε * x + δ

private noncomputable def dpStepTwo (ε δ y : ℝ) : ℝ := (Real.exp ε + δ - 1 + y) / Real.exp ε

private lemma exp_succ_mul (ε : ℝ) (k : ℕ) :
    Real.exp (((k + 1 : ℕ) : ℝ) * ε) = Real.exp ((k : ℝ) * ε) * Real.exp ε := by
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

private lemma dpStepOne_iterate {ε : ℝ} (hε : Real.exp ε - 1 ≠ 0) (δ α : ℝ) (k : ℕ) :
    (dpStepOne ε δ)^[k] α =
      Real.exp ((k : ℝ) * ε) * α + δ * (Real.exp ((k : ℝ) * ε) - 1) / (Real.exp ε - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, dpStepOne, exp_succ_mul]
      field_simp
      ring

private lemma dpStepTwo_iterate {ε : ℝ} (hε : Real.exp ε - 1 ≠ 0) (δ y₀ : ℝ) (m : ℕ) :
    (dpStepTwo ε δ)^[m] y₀ =
      Real.exp (-((m : ℝ) * ε)) * y₀ + 1 - Real.exp (-((m : ℝ) * ε)) +
        δ * (Real.exp ((m : ℝ) * ε) - 1) / (Real.exp ((m : ℝ) * ε) * (Real.exp ε - 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Function.iterate_succ_apply', ih, dpStepTwo]
      have hexp_pos : Real.exp ε ≠ 0 := Real.exp_ne_zero ε
      have hexp_m_pos : Real.exp ((m : ℝ) * ε) ≠ 0 := Real.exp_ne_zero _
      have hexp1 : Real.exp (-(((m + 1 : ℕ) : ℝ) * ε)) =
          Real.exp (-((m : ℝ) * ε)) / Real.exp ε := by
        rw [Real.exp_neg, Real.exp_neg, exp_succ_mul, div_eq_mul_inv, mul_inv]
      rw [hexp1, exp_succ_mul]
      field_simp
      ring

private lemma dpUpperFn_zero_iterate {δ α : ℝ} (hδ0 : 0 ≤ δ) (hα : α ≤ 1) (d : ℕ) :
    (dpUpperFn 0 δ)^[d] α = min (α + (d : ℝ) * δ) 1 := by
  have hstep : ∀ x : ℝ, dpUpperFn 0 δ x = min (x + δ) 1 := fun x ↦ by
    simp [dpUpperFn_apply, add_comm]
  induction d with
  | zero => simp [hα]
  | succ d ih =>
      rw [Function.iterate_succ_apply', ih, hstep, ← min_add_add_right, min_assoc,
        min_eq_right (by linarith : (1 : ℝ) ≤ 1 + δ)]
      congr 1
      push_cast
      ring

private lemma dpUpperFn_eq_min_dpStepTwo {ε δ y : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hy : y ∈ Set.Icc ((1 - δ) / (Real.exp ε + 1)) 1) :
    dpUpperFn ε δ y = min 1 (dpStepTwo ε δ y) := by
  have hexp_pos : 0 < Real.exp ε := Real.exp_pos ε
  rcases le_total y (1 - δ) with hy_le | hy_ge
  · rw [dpUpperFn_eq_of_mem_Icc hε hδ0 hδ1 ⟨hy.1, hy_le⟩]
    have hle1 : dpStepTwo ε δ y ≤ 1 := by
      rw [dpStepTwo, div_le_one hexp_pos]
      linarith
    exact (min_eq_right hle1).symm
  · rw [dpUpperFn_eq_one_of_le hε hδ0 hδ1 hy_ge]
    have hge1 : 1 ≤ dpStepTwo ε δ y := by
      rw [dpStepTwo, le_div_iff₀ hexp_pos]
      linarith
    exact (min_eq_left hge1).symm

private lemma dpStepTwo_ge_threshold {ε δ y : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ)
    (hy : (1 - δ) / (Real.exp ε + 1) ≤ y) :
    (1 - δ) / (Real.exp ε + 1) ≤ dpStepTwo ε δ y := by
  have hexp_pos : 0 < Real.exp ε := Real.exp_pos ε
  have hexp_ge : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hplus_pos : 0 < Real.exp ε + 1 := by positivity
  have h1 : 1 - δ ≤ (Real.exp ε + 1) * y := by
    rw [mul_comm]
    exact (div_le_iff₀ hplus_pos).mp hy
  rw [dpStepTwo, le_div_iff₀ hexp_pos, div_mul_eq_mul_div, div_le_iff₀ hplus_pos]
  nlinarith

private lemma dpUpperFn_iterate_second_phase {ε δ y₀ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hy₀ : y₀ ∈ Set.Icc ((1 - δ) / (Real.exp ε + 1)) 1) (m : ℕ) :
    (dpUpperFn ε δ)^[m] y₀ = min 1 ((dpStepTwo ε δ)^[m] y₀) := by
  have hexp_pos : 0 < Real.exp ε := Real.exp_pos ε
  have hplus_pos : 0 < Real.exp ε + 1 := by positivity
  have hthr_le_one : (1 - δ) / (Real.exp ε + 1) ≤ 1 := by
    rw [div_le_one hplus_pos]
    linarith
  have hge_thr : ∀ k : ℕ, (1 - δ) / (Real.exp ε + 1) ≤ (dpStepTwo ε δ)^[k] y₀ := by
    intro k
    induction k with
    | zero => exact hy₀.1
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact dpStepTwo_ge_threshold hε hδ0 ih
  have hmono_two : Monotone (dpStepTwo ε δ) := by
    intro a b hab
    exact div_le_div_of_nonneg_right (by linarith) hexp_pos.le
  have h1_le_two1 : 1 ≤ dpStepTwo ε δ 1 := by
    rw [dpStepTwo, le_div_iff₀ hexp_pos]
    linarith
  induction m with
  | zero => simp [hy₀.2]
  | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      have hmem : min 1 ((dpStepTwo ε δ)^[m] y₀) ∈ Set.Icc ((1 - δ) / (Real.exp ε + 1)) 1 :=
        ⟨le_min hthr_le_one (hge_thr m), min_le_left _ _⟩
      rw [dpUpperFn_eq_min_dpStepTwo hε hδ0 hδ1 hmem, hmono_two.map_min, ← min_assoc,
        min_eq_left h1_le_two1, Function.iterate_succ_apply']

private lemma dpSwitchStep_spec {ε δ α : ℝ} (hε_pos : 0 < ε) (hδ0 : 0 ≤ δ)
    (hα0 : 0 ≤ α) (hne : ¬(α = 0 ∧ δ = 0)) :
    (∀ k : ℕ, k < dpSwitchStep ε δ α →
      (dpStepOne ε δ)^[k] α ≤ (1 - δ) / (Real.exp ε + 1)) ∧
    (1 - δ) / (Real.exp ε + 1) ≤ (dpStepOne ε δ)^[dpSwitchStep ε δ α] α := by
  have hexp_gt : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε_pos
  have hexp_sub_pos : 0 < Real.exp ε - 1 := sub_pos.mpr hexp_gt
  have hexp_plus_pos : 0 < Real.exp ε + 1 := by positivity
  set C : ℝ := Real.exp ε * α - α + δ
  have hC_pos : 0 < C := by
    have hC_eq : C = (Real.exp ε - 1) * α + δ := by ring
    rw [hC_eq]
    rcases eq_or_lt_of_le hα0 with rfl | hα_pos
    · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ0 (fun h ↦ hne ⟨rfl, h.symm⟩)
      linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos hexp_sub_pos hα_pos) hδ0
  have hnum_pos : 0 < Real.exp ε + 2 * δ - 1 := by linarith
  set q : ℝ := (Real.exp ε + 2 * δ - 1) / ((Real.exp ε + 1) * C)
  have hq_pos : 0 < q := div_pos hnum_pos (mul_pos hexp_plus_pos hC_pos)
  set r : ℝ := (1 / ε) * Real.log q
  have hstep_eq : ∀ k : ℕ, (dpStepOne ε δ)^[k] α =
      (Real.exp ((k : ℝ) * ε) * C - δ) / (Real.exp ε - 1) := fun k ↦ by
    rw [dpStepOne_iterate hexp_sub_pos.ne' δ α k]
    field_simp [hexp_sub_pos.ne']
    ring
  have hdiv_iff : ∀ k : ℕ,
      (dpStepOne ε δ)^[k] α ≤ (1 - δ) / (Real.exp ε + 1) ↔
        Real.exp ((k : ℝ) * ε) ≤ q := fun k ↦ by
    rw [hstep_eq k, div_le_div_iff₀ hexp_sub_pos hexp_plus_pos]
    change _ ↔ Real.exp ((k : ℝ) * ε) ≤ (Real.exp ε + 2 * δ - 1) / ((Real.exp ε + 1) * C)
    rw [le_div_iff₀ (mul_pos hexp_plus_pos hC_pos)]
    constructor <;> intro h <;> linarith
  have hdiv_iff' : ∀ k : ℕ,
      (1 - δ) / (Real.exp ε + 1) ≤ (dpStepOne ε δ)^[k] α ↔
        q ≤ Real.exp ((k : ℝ) * ε) := fun k ↦ by
    rw [hstep_eq k, div_le_div_iff₀ hexp_plus_pos hexp_sub_pos]
    change _ ↔ (Real.exp ε + 2 * δ - 1) / ((Real.exp ε + 1) * C) ≤ Real.exp ((k : ℝ) * ε)
    rw [div_le_iff₀ (mul_pos hexp_plus_pos hC_pos)]
    constructor <;> intro h <;> linarith
  refine ⟨fun k hk ↦ (hdiv_iff k).mpr ?_, (hdiv_iff' (dpSwitchStep ε δ α)).mpr ?_⟩
  · rw [← Real.le_log_iff_exp_le hq_pos, ← le_div_iff₀ hε_pos, ← one_div_mul_eq_div]
    have hlt_nat : k < Int.toNat ⌈r⌉ := hk
    have hceil_pos : (0 : ℤ) < ⌈r⌉ := by
      by_contra hle0
      rw [Int.toNat_of_nonpos (not_lt.mp hle0)] at hlt_nat
      exact Nat.not_lt_zero k hlt_nat
    have hlt_int : (k : ℤ) < ⌈r⌉ := by
      have hk_int : (k : ℤ) < (Int.toNat ⌈r⌉ : ℤ) := Int.ofNat_lt.mpr hlt_nat
      rwa [Int.toNat_of_nonneg hceil_pos.le] at hk_int
    exact (Int.lt_ceil.mp hlt_int).le
  · rw [← Real.log_le_iff_le_exp hq_pos, ← div_le_iff₀ hε_pos, ← one_div_mul_eq_div]
    exact le_trans (Int.le_ceil r) (by exact_mod_cast Int.self_le_toNat ⌈r⌉)

/-- Exact closed-form evaluation of $d$-fold iteration of `InformationTheory.dpUpperFn`:
$(U_{\mathrm{DP}})^d(\alpha) = p_{\varepsilon, \delta}(d, \alpha)$ for all $\varepsilon \ge 0$,
$0 \le \delta < 1$, $\alpha \in [0, 1]$, and $d \in \mathbb{N}$. -/
theorem dpUpperFn_iterate_eq_dpUpperBound {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {α : ℝ} (hα : α ∈ Set.Icc 0 1) (d : ℕ) :
    (dpUpperFn ε δ)^[d] α = dpUpperBound ε δ d α := by
  by_cases hε0 : ε = 0
  · subst hε0
    simp only [dpUpperBound_apply, ↓reduceIte]
    exact dpUpperFn_zero_iterate hδ0 hα.2 d
  have hε_pos : 0 < ε := lt_of_le_of_ne hε (Ne.symm hε0)
  by_cases h0 : α = 0 ∧ δ = 0
  · rcases h0 with ⟨rfl, rfl⟩
    simp only [dpUpperBound_apply, hε0, ↓reduceIte, and_self]
    have hfix : dpUpperFn ε 0 0 = 0 := by
      rw [dpUpperFn_eq_of_le hε le_rfl zero_lt_one (by positivity)]
      simp
    exact Function.iterate_fixed hfix d
  simp only [dpUpperBound_apply, hε0, ↓reduceIte, h0]
  set τ : ℕ := dpSwitchStep ε δ α
  obtain ⟨h_lt, h_ge⟩ := dpSwitchStep_spec hε_pos hδ0 hα.1 h0
  have h_first : ∀ k : ℕ, k ≤ τ → (dpUpperFn ε δ)^[k] α = (dpStepOne ε δ)^[k] α := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          ih (Nat.le_of_succ_le hk)]
        exact dpUpperFn_eq_of_le hε hδ0 hδ1 (h_lt k hk)
  have hexp_sub_ne : Real.exp ε - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε_pos)).ne'
  split_ifs with hd
  · rw [h_first d hd, dpStepOne_iterate hexp_sub_ne]
  · have hd_gt : τ < d := not_le.mp hd
    set m : ℕ := d - τ
    have hm_add : m + τ = d := Nat.sub_add_cancel hd_gt.le
    have hy₀_mem : (dpUpperFn ε δ)^[τ] α ∈ Set.Icc ((1 - δ) / (Real.exp ε + 1)) 1 := by
      refine ⟨?_, ((isSuitablePair_dp hε hδ0 hδ1).iterate_mem_Icc_right τ hα).2⟩
      rw [h_first τ le_rfl]
      exact h_ge
    nth_rw 1 [← hm_add]
    rw [Function.iterate_add_apply,
      dpUpperFn_iterate_second_phase hε hδ0 hδ1 hy₀_mem m,
      h_first τ le_rfl, dpStepOne_iterate hexp_sub_ne, dpStepTwo_iterate hexp_sub_ne]
    congr 1
    have hm_real : (m : ℝ) = (d : ℝ) - (τ : ℝ) := by exact_mod_cast Nat.cast_sub hd_gt.le
    have hexp_m_ne : Real.exp (((d : ℝ) - (τ : ℝ)) * ε) ≠ 0 := Real.exp_ne_zero _
    have hexp_sub : Real.exp ((2 * (τ : ℝ) - (d : ℝ)) * ε) =
        Real.exp ((τ : ℝ) * ε) / Real.exp (((d : ℝ) - (τ : ℝ)) * ε) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    rw [hm_real, Real.exp_neg, one_div, hexp_sub]
    field_simp
    ring

/-- Exact closed-form evaluation of $d$-fold iteration of `InformationTheory.dpLowerFn`:
$(L_{\mathrm{DP}})^d(\alpha) = q_{\varepsilon, \delta}(d, \alpha)$ for all $\varepsilon \ge 0$,
$0 \le \delta < 1$, $\alpha \in [0, 1]$, and $d \in \mathbb{N}$. -/
theorem dpLowerFn_iterate_eq_dpLowerBound {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {α : ℝ} (hα : α ∈ Set.Icc 0 1) (d : ℕ) :
    (dpLowerFn ε δ)^[d] α = dpLowerBound ε δ d α := by
  have hiter : ∀ x : ℝ, (dpLowerFn ε δ)^[d] x = 1 - (dpUpperFn ε δ)^[d] (1 - x) := by
    intro x
    induction d generalizing x with
    | zero => simp
    | succ d ih =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
          dpLowerFn_eq_one_sub_dpUpperFn, ih, sub_sub_cancel]
  rw [hiter α, dpUpperFn_iterate_eq_dpUpperBound hε hδ0 hδ1 (one_sub_mem_Icc hα) d,
    dpLowerBound_apply]

/-- Range invariance of `InformationTheory.dpUpperBound`:
$p_{\varepsilon, \delta}(d, \alpha) \in [0, 1]$ for $\varepsilon \ge 0$, $0 \le \delta < 1$,
$\alpha \in [0, 1]$, and $d \in \mathbb{N}$. -/
lemma dpUpperBound_mem_Icc {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {α : ℝ} (hα : α ∈ Set.Icc 0 1) (d : ℕ) :
    dpUpperBound ε δ d α ∈ Set.Icc 0 1 := by
  rw [← dpUpperFn_iterate_eq_dpUpperBound hε hδ0 hδ1 hα d]
  exact (isSuitablePair_dp hε hδ0 hδ1).iterate_mem_Icc_right d hα

/-- Positive nontriviality witness: there exist functions $L, U \ne \mathrm{id}$ forming a
suitable pair on $[0, 1]$ (realized by $(L_{\mathrm{DP}}, U_{\mathrm{DP}})$ at
$\varepsilon = \ln 2, \delta = 0$). -/
theorem exists_isSuitablePair_nontrivial :
    ∃ L U : ℝ → ℝ, L ≠ id ∧ U ≠ id ∧ IsSuitablePair L U := by
  refine ⟨dpLowerFn (Real.log 2) 0, dpUpperFn (Real.log 2) 0, ?_, ?_,
    isSuitablePair_dp (Real.log_nonneg (by norm_num)) le_rfl zero_lt_one⟩
  · intro hL
    have hval := congrArg (fun f ↦ f (1 / 2)) hL
    simp only [dpLowerFn_apply, Real.exp_log (by norm_num : (0 : ℝ) < 2), id_eq] at hval
    norm_num at hval
  · intro hU
    have hval := congrArg (fun f ↦ f (1 / 2)) hU
    simp only [dpUpperFn_apply, Real.exp_log (by norm_num : (0 : ℝ) < 2), id_eq] at hval
    norm_num at hval

/-- Negative separation witness: there exist monotone functions mapping $[0, 1]$ into $[0, 1]$
that fail to form a suitable pair. -/
theorem exists_not_isSuitablePair :
    ∃ L U : ℝ → ℝ, ¬ IsSuitablePair L U := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 0, fun h ↦ ?_⟩
  have hle := h.le_self (by simp : (0 : ℝ) ∈ Set.Icc 0 1)
  norm_num at hle

end ClosedFormIteration

end InformationTheory
