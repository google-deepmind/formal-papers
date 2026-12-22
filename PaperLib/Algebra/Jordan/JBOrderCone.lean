module

public import PaperLib.Algebra.Jordan.JBFunctionalCalculus
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Topology.Order.Basic

import Mathlib.Topology.Connected.Basic

/-!
# Positive Cone, Ordered Banach Space Structure, and Quadratic Operator Positivity in JB-Algebras

Order structure of a unital $JB$-algebra over $\mathbb{R}$ (Alfsen–Shultz, *Geometry of State
Spaces of Operator Algebras*, Chapter 1, §1.3; Hanche-Olsen–Størmer, *Jordan Operator Algebras*,
Chapter 3, §3.3):

1. **Positive cone and strictly positive elements**: `CommJordan.IsJBPositive a` ($a \ge 0$,
   defined by $\|\,\|a\|\cdot 1 - a\| \le \|a\|$) and `CommJordan.IsJBPosInvertible a` ($a > 0$,
   meaning $a \ge 0$ and $a$ is Jordan-invertible), together with spectral and square
   characterizations ($\mathrm{Sp}(a) \subseteq [0, \infty) \iff a \ge 0 \iff \exists x, a = x^2$).
2. **Closed proper convex cone and scoped order instances**: `CommJordan.isJBPositive_add`,
   `CommJordan.isJBPositive_smul`, `CommJordan.isJBPositive_antisymm`,
   `CommJordan.isClosed_isJBPositive`, and `scoped[CommJordan.JBOrder]` instances equipping `A`
   with `PartialOrder`, `IsOrderedAddMonoid`, `PosSMulStrictMono ℝ`, and `OrderClosedTopology`.
3. **Jacobson spectrum symmetry and positivity of quadratic operators**:
   `CommJordan.isJordanInvertible_one_add_quadOp_mul_self_iff` and
   `CommJordan.quadOp_nonneg` ($b \ge 0 \implies U_a(b) \ge 0$) as well as
   `CommJordan.quadOp_posInvertible` ($b > 0 \wedge a \text{ invertible} \implies U_a(b) > 0$).

## Main declarations

- `CommJordan.IsJBPositive`, `CommJordan.IsJBPosInvertible`
- `CommJordan.isJBPositive_iff_jbSpectrum_subset_Ici`, `CommJordan.isJBPositive_iff_exists_sq`,
  `CommJordan.isJBPositive_of_jbCfc`, `CommJordan.isJBPosInvertible_iff_jbSpectrum_subset_Ioi`,
  `CommJordan.isJBPosInvertible_iff_exists_isJordanInvertible_sq`,
  `CommJordan.IsJBPosInvertible.exists_pos_smul_one_le`
- `CommJordan.isJBPositive_zero`, `CommJordan.isJBPositive_one`, `CommJordan.isJBPositive_sq`,
  `CommJordan.isJBPositive_smul`, `CommJordan.isJBPositive_add`,
  `CommJordan.isJBPositive_antisymm`, `CommJordan.isClosed_isJBPositive`,
  `CommJordan.isJBPositive_of_add_pos_smul_one`
- `CommJordan.JBOrder.instPartialOrderJBAlgebra`,
  `CommJordan.JBOrder.instIsOrderedAddMonoidJBAlgebra`,
  `CommJordan.JBOrder.instPosSMulStrictMonoJBAlgebra`,
  `CommJordan.JBOrder.instOrderClosedTopologyJBAlgebra`
- `CommJordan.isJordanInvertible_one_add_quadOp_mul_self_iff`,
  `CommJordan.quadOp_nonneg`, `CommJordan.quadOp_posInvertible`

## References

* Amir Ghasem Ghazanfari, Somayeh Malekinejad, *An extension of the weighted geometric mean in
  unital $JB$-algebras*, arXiv:2306.06685 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace CommJordan

open Filter Topology PaperLib.CommJordan

section PositiveCone

variable {A : Type*} [JBAlgebra A]

/-- An element `a` of a unital $JB$-algebra is positive ($a \ge 0$) if
$\|\,\|a\| \cdot 1 - a\| \le \|a\|$. -/
def IsJBPositive (a : A) : Prop :=
  ‖‖a‖ • (1 : A) - a‖ ≤ ‖a‖

/-- An element `a` of a unital $JB$-algebra is strictly positive ($a > 0$) if it is positive and
Jordan-invertible. -/
def IsJBPosInvertible (a : A) : Prop :=
  IsJBPositive a ∧ IsJordanInvertible ℝ a

/-- Zero is positive in any unital $JB$-algebra. -/
@[simp] theorem isJBPositive_zero : IsJBPositive (0 : A) := by
  simp [IsJBPositive]

/-- The unit `1` is positive in any unital $JB$-algebra. -/
@[simp] theorem isJBPositive_one : IsJBPositive (1 : A) := by
  unfold IsJBPositive
  by_cases hA : Nontrivial A
  · rw [jb_norm_one, one_smul, sub_self, norm_zero]
    exact zero_le_one
  · rw [not_nontrivial_iff_subsingleton] at hA
    rw [Subsingleton.elim (1 : A) 0, norm_zero, zero_smul, sub_zero, norm_zero]

/-- The positive cone `{a : A | IsJBPositive a}` is norm-closed. -/
theorem isClosed_isJBPositive : IsClosed {a : A | IsJBPositive a} :=
  isClosed_le
    (continuous_norm.comp ((continuous_norm.smul continuous_const).sub continuous_id))
    continuous_norm

/-- Nonnegative scalar multiplication preserves `CommJordan.IsJBPositive`. -/
theorem isJBPositive_smul {c : ℝ} (hc : 0 ≤ c) {a : A} (ha : IsJBPositive a) :
    IsJBPositive (c • a) := by
  unfold IsJBPositive at ha ⊢
  rw [norm_smul, Real.norm_of_nonneg hc, mul_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left ha hc

/-- If `a + ε • 1` is positive for every `ε > 0`, then `a` is positive. -/
theorem isJBPositive_of_add_pos_smul_one {a : A}
    (h : ∀ ε : ℝ, 0 < ε → IsJBPositive (a + ε • (1 : A))) :
    IsJBPositive a := by
  have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun n ↦ by simp [one_div]
  have ht : Tendsto (fun n : ℕ ↦ a + ((n + 1 : ℕ) : ℝ)⁻¹ • (1 : A)) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.add (h1.smul (tendsto_const_nhds (x := (1 : A))))
  exact isClosed_isJBPositive.mem_of_tendsto ht
    (Eventually.of_forall fun n ↦ h _ (by positivity))

end PositiveCone

section SpectralCharacterization

variable {A : Type*} [JBAlgebra A] [Nontrivial A]

private lemma norm_sub_smul_one_eq_sup (a : A) (c : ℝ) :
    ‖c • (1 : A) - a‖ =
      ‖(⟨fun t : jbSpectrum a ↦ c - t.val, continuous_const.sub continuous_subtypeVal⟩ :
        C(jbSpectrum a, ℝ))‖ := by
  have heq : c • (1 : A) - a =
      jbCfcHom a ⟨fun t : jbSpectrum a ↦ c -
          t.val, continuous_const.sub continuous_subtypeVal⟩ := by
    have hf : (⟨fun t : jbSpectrum a ↦ c - t.val, continuous_const.sub continuous_subtypeVal⟩ :
        C(jbSpectrum a, ℝ)) = c • 1 - ⟨Subtype.val, continuous_subtypeVal⟩ := by
      ext t; simp
    rw [hf, map_sub, map_smul, jbCfcHom_one, jbCfcHom_id]
  rw [heq, LinearIsometry.norm_map]

/-- Spectral characterization of positivity in a nontrivial unital $JB$-algebra:
`IsJBPositive a` holds if and only if $\mathrm{Sp}(a) \subseteq [0, \infty)$. -/
theorem isJBPositive_iff_jbSpectrum_subset_Ici (a : A) :
    IsJBPositive a ↔ jbSpectrum a ⊆ Set.Ici 0 := by
  unfold IsJBPositive
  rw [norm_sub_smul_one_eq_sup, ContinuousMap.norm_le _ (norm_nonneg a)]
  refine ⟨fun h r hr ↦ ?_, fun h t ↦ ?_⟩
  · have hle := h ⟨r, hr⟩
    change |‖a‖ - r| ≤ ‖a‖ at hle
    have hsub : ‖a‖ - r ≤ |‖a‖ - r| := le_abs_self _
    change (0 : ℝ) ≤ r
    linarith
  · have h0 : 0 ≤ t.val := h t.property
    have hle : t.val ≤ ‖a‖ := (le_abs_self t.val).trans (mem_jbSpectrum_norm_le a t.property)
    change |‖a‖ - t.val| ≤ ‖a‖
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- Any function `f : ℝ → ℝ` continuous and nonnegative on $\mathrm{Sp}(a)$ produces a positive
element `CommJordan.jbCfc a f`. -/
theorem isJBPositive_of_jbCfc (a : A) {f : ℝ → ℝ} (hf : ContinuousOn f (jbSpectrum a))
    (hnonneg : ∀ r ∈ jbSpectrum a, 0 ≤ f r) :
    IsJBPositive (jbCfc a f) := by
  rw [isJBPositive_iff_jbSpectrum_subset_Ici, jbSpectrum_jbCfc a hf]
  rintro _ ⟨r, hr, rfl⟩
  exact hnonneg r hr

/-- Every square $x^2$ in a unital $JB$-algebra is positive. -/
theorem isJBPositive_sq (x : A) : IsJBPositive (x * x) := by
  have heq : x * x = jbCfc x (fun t : ℝ ↦ t * t) := by
    have hm := jbCfc_mul x (f := id) (g := id) continuousOn_id continuousOn_id
    rw [jbCfc_id] at hm
    exact hm.symm
  rw [heq]
  exact isJBPositive_of_jbCfc x (continuousOn_id.mul continuousOn_id) fun r _ ↦ mul_self_nonneg r

/-- Square root characterization of positivity: `IsJBPositive a` if and only if $a = x^2$ for
some $x \in A$. -/
theorem isJBPositive_iff_exists_sq (a : A) :
    IsJBPositive a ↔ ∃ x : A, a = x * x := by
  refine ⟨fun ha ↦ ?_, ?_⟩
  · have hsp : jbSpectrum a ⊆ Set.Ici 0 := (isJBPositive_iff_jbSpectrum_subset_Ici a).mp ha
    let x : A := jbCfc a Real.sqrt
    refine ⟨x, ?_⟩
    have hcont : ContinuousOn Real.sqrt (jbSpectrum a) := Real.continuous_sqrt.continuousOn
    have hmul : x * x = jbCfc a (Real.sqrt * Real.sqrt) :=
      (jbCfc_mul a (f := Real.sqrt) (g := Real.sqrt) hcont hcont).symm
    have hcongr : jbCfc a (Real.sqrt * Real.sqrt) = jbCfc a id := by
      rw [jbCfc_apply_of_continuousOn a (hcont.mul hcont),
        jbCfc_apply_of_continuousOn a continuousOn_id]
      congr 1
      ext t
      exact Real.mul_self_sqrt (hsp t.property)
    rw [hmul, hcongr, jbCfc_id]
  · rintro ⟨x, rfl⟩
    exact isJBPositive_sq x

private lemma zero_not_mem_jbSpectrum_of_isJordanInvertible {u : A}
    (hu : IsJordanInvertible ℝ u) : (0 : ℝ) ∉ jbSpectrum u := by
  intro h0
  let e : A ≃L[ℝ] A := quadOpCLE hu
  let C : ℝ := ‖(e.symm : A →L[ℝ] A)‖ + 1
  have hC_pos : 0 < C := by positivity
  have hC : ∀ x : A, ‖x‖ ≤ C * ‖quadOp ℝ u x‖ := by
    intro x
    have h1 : ‖e.symm (e x)‖ ≤ ‖(e.symm : A →L[ℝ] A)‖ * ‖e x‖ :=
      (e.symm : A →L[ℝ] A).le_opNorm (e x)
    rw [ContinuousLinearEquiv.symm_apply_apply, quadOpCLE_apply] at h1
    exact h1.trans (by nlinarith [norm_nonneg (quadOp ℝ u x)])
  have hex : ∃ ε : ℝ, 0 < ε ∧ 2 * ‖u‖ * ε + ε ^ 2 < C⁻¹ := by
    let δ : ℝ := min 1 (C⁻¹ / (2 * ‖u‖ + 2))
    have hδ : 0 < δ := lt_min zero_lt_one (div_pos (inv_pos.mpr hC_pos) (by positivity))
    refine ⟨δ, hδ, ?_⟩
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδ2 : δ ≤ C⁻¹ / (2 * ‖u‖ + 2) := min_le_right _ _
    have hsq : δ ^ 2 ≤ δ := by nlinarith
    have hlin : δ * (2 * ‖u‖ + 2) ≤ C⁻¹ := (le_div_iff₀ (by positivity)).mp hδ2
    nlinarith [norm_nonneg u]
  obtain ⟨ε, hε, hε_bound⟩ := hex
  let f : C(jbSpectrum u, ℝ) :=
    ⟨fun x ↦ max 0 (1 - |x.val| / ε),
     continuous_const.max
       (continuous_const.sub ((continuous_abs.comp continuous_subtypeVal).div_const ε))⟩
  have hf_norm : ‖f‖ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [ContinuousMap.norm_le _ zero_le_one]
      intro x
      change |max 0 (1 - |x.val| / ε)| ≤ 1
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (sub_le_self 1 (by positivity))
    · have hle := ContinuousMap.norm_coe_le_norm f ⟨0, h0⟩
      change |max 0 (1 - |(0 : ℝ)| / ε)| ≤ ‖f‖ at hle
      simpa using hle
  let x : A := jbCfcHom u f
  have hx_norm : ‖x‖ = 1 := by
    rw [LinearIsometry.norm_map, hf_norm]
  have hid_mul_f : ∀ t : jbSpectrum u, |t.val * f t| ≤ ε := by
    intro t
    change |t.val * max 0 (1 - |t.val| / ε)| ≤ ε
    rw [abs_mul, abs_of_nonneg (le_max_left (0 : ℝ) _)]
    by_cases ht : |t.val| ≤ ε
    · have hmax : max 0 (1 - |t.val| / ε) ≤ 1 :=
        max_le zero_le_one (sub_le_self 1 (by positivity))
      exact (mul_le_of_le_one_right (abs_nonneg _) hmax).trans ht
    · have ht' : ε < |t.val| := lt_of_not_ge ht
      have hdiv : 1 ≤ |t.val| / ε := (one_le_div hε).mpr ht'.le
      have hmax : max 0 (1 - |t.val| / ε) = 0 := max_eq_left (sub_nonpos.mpr hdiv)
      rw [hmax, mul_zero]; exact hε.le
  have hux : ‖u * x‖ ≤ ε := by
    have heq : u * x = jbCfcHom u (⟨Subtype.val, continuous_subtypeVal⟩ * f) := by
      rw [jbCfcHom_mul, jbCfcHom_id]
    rw [heq, LinearIsometry.norm_map, ContinuousMap.norm_le _ hε.le]
    exact hid_mul_f
  have huux : ‖(u * u) * x‖ ≤ ε ^ 2 := by
    have heq : (u * u) * x =
        jbCfcHom u ((⟨Subtype.val, continuous_subtypeVal⟩ *
          ⟨Subtype.val, continuous_subtypeVal⟩) * f) := by
      rw [jbCfcHom_mul, jbCfcHom_mul, jbCfcHom_id]
    rw [heq, LinearIsometry.norm_map, ContinuousMap.norm_le _ (sq_nonneg ε)]
    intro t
    have h1 : |(t.val * t.val) * f t| = |t.val| * |t.val * f t| := by
      rw [abs_mul, abs_mul, mul_assoc, abs_mul]
    change |(t.val * t.val) * f t| ≤ ε ^ 2
    rw [h1]
    by_cases ht : |t.val| ≤ ε
    · nlinarith [hid_mul_f t, abs_nonneg t.val, abs_nonneg (t.val * f t)]
    · have ht' : ε < |t.val| := lt_of_not_ge ht
      have hdiv : 1 ≤ |t.val| / ε := (one_le_div hε).mpr ht'.le
      have h0f : f t = 0 := max_eq_left (sub_nonpos.mpr hdiv)
      simp [h0f, sq_nonneg]
  have hquad_norm : ‖quadOp ℝ u x‖ ≤ 2 * ‖u‖ * ε + ε ^ 2 := by
    rw [quadOp_apply]
    calc
      ‖(2 : ℝ) • (u * (u * x)) - (u * u) * x‖ ≤
          ‖(2 : ℝ) • (u * (u * x))‖ + ‖(u * u) * x‖ := norm_sub_le _ _
      _ = 2 * ‖u * (u * x)‖ + ‖(u * u) * x‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ ≤ 2 * (‖u‖ * ‖u * x‖) + ‖(u * u) * x‖ := by
          gcongr; exact JordanBanachAlgebra.norm_mul_le u (u * x)
      _ ≤ 2 * (‖u‖ * ε) + ε ^ 2 := by gcongr
      _ = 2 * ‖u‖ * ε + ε ^ 2 := by ring
  have hanti := hC x
  rw [hx_norm] at hanti
  have hlt : C * ‖quadOp ℝ u x‖ < 1 := by
    have h1 : C * ‖quadOp ℝ u x‖ ≤ C * (2 * ‖u‖ * ε + ε ^ 2) :=
      mul_le_mul_of_nonneg_left hquad_norm hC_pos.le
    have h2 : C * (2 * ‖u‖ * ε + ε ^ 2) < C * C⁻¹ :=
      mul_lt_mul_of_pos_left hε_bound hC_pos
    rw [mul_inv_cancel₀ hC_pos.ne'] at h2
    exact h1.trans_lt h2
  linarith

private lemma isJordanInvertible_iff_zero_not_mem_jbSpectrum (u : A) :
    IsJordanInvertible ℝ u ↔ (0 : ℝ) ∉ jbSpectrum u := by
  refine ⟨zero_not_mem_jbSpectrum_of_isJordanInvertible, fun h0 ↦ ?_⟩
  have hne : ∀ t : jbSpectrum u, t.val ≠ 0 := fun t ht ↦ h0 (ht ▸ t.property)
  let g : C(jbSpectrum u, ℝ) :=
    ⟨fun t ↦ t.val⁻¹, Continuous.inv₀ continuous_subtypeVal hne⟩
  have hidg : (⟨Subtype.val, continuous_subtypeVal⟩ : C(jbSpectrum u, ℝ)) * g = 1 := by
    ext t; exact mul_inv_cancel₀ (hne t)
  have hmul1 : u * jbCfcHom u g = 1 := by
    have hid : u = jbCfcHom u ⟨Subtype.val, continuous_subtypeVal⟩ := (jbCfcHom_id u).symm
    calc
      u * jbCfcHom u g = jbCfcHom u ⟨Subtype.val, continuous_subtypeVal⟩ * jbCfcHom u g := by
        rw [← hid]
      _ = jbCfcHom u (⟨Subtype.val, continuous_subtypeVal⟩ * g) := (jbCfcHom_mul u _ _).symm
      _ = jbCfcHom u 1 := by rw [hidg]
      _ = 1 := jbCfcHom_one u
  have hsq : (u * u) * jbCfcHom u g = u := by
    have hassoc : (u * u) * jbCfcHom u g = u * (u * jbCfcHom u g) :=
      singleGenSubalgebra_mul_assoc (self_mem_singleGenSubalgebra u)
        (self_mem_singleGenSubalgebra u) (jbCfcHom_mem_singleGenSubalgebra u g)
    rw [hassoc, hmul1, mul_one]
  exact (isJordanInvertible_iff ℝ u).mpr
    ⟨jbCfcHom u g, (isJordanInverse_iff_mul_eq_one_and_sq_mul_eq_self u _).mpr ⟨hmul1, hsq⟩⟩

/-- Spectral characterization of strict positivity: `IsJBPosInvertible a` holds if and only if
$\mathrm{Sp}(a) \subseteq (0, \infty)$. -/
theorem isJBPosInvertible_iff_jbSpectrum_subset_Ioi (a : A) :
    IsJBPosInvertible a ↔ jbSpectrum a ⊆ Set.Ioi 0 := by
  unfold IsJBPosInvertible
  rw [isJBPositive_iff_jbSpectrum_subset_Ici, isJordanInvertible_iff_zero_not_mem_jbSpectrum]
  refine ⟨fun ⟨hnonneg, h0⟩ r hr ↦ ?_, fun hpos ↦ ⟨fun r hr ↦ (hpos hr).le, fun h0 ↦
    lt_irrefl (0 : ℝ) (hpos h0)⟩⟩
  have hne : r ≠ 0 := fun h ↦ h0 (h ▸ hr)
  exact lt_of_le_of_ne (hnonneg hr) hne.symm

/-- Every strictly positive element $a > 0$ satisfies $a = x^2$ for some Jordan-invertible
$x \in A$, and conversely. -/
theorem isJBPosInvertible_iff_exists_isJordanInvertible_sq (a : A) :
    IsJBPosInvertible a ↔ ∃ x : A, IsJordanInvertible ℝ x ∧ a = x * x := by
  refine ⟨fun ha ↦ ?_, ?_⟩
  · have hsp : jbSpectrum a ⊆ Set.Ioi 0 := (isJBPosInvertible_iff_jbSpectrum_subset_Ioi a).mp ha
    let x : A := jbCfc a Real.sqrt
    have hx_inv : IsJordanInvertible ℝ x := by
      have hpos_x : IsJBPosInvertible x := by
        rw [isJBPosInvertible_iff_jbSpectrum_subset_Ioi,
          jbSpectrum_jbCfc a Real.continuous_sqrt.continuousOn]
        rintro _ ⟨r, hr, rfl⟩
        exact Real.sqrt_pos.mpr (hsp hr)
      exact hpos_x.2
    refine ⟨x, hx_inv, ?_⟩
    have hcont : ContinuousOn Real.sqrt (jbSpectrum a) := Real.continuous_sqrt.continuousOn
    have hmul : x * x = jbCfc a (Real.sqrt * Real.sqrt) :=
      (jbCfc_mul a (f := Real.sqrt) (g := Real.sqrt) hcont hcont).symm
    have hcongr : jbCfc a (Real.sqrt * Real.sqrt) = jbCfc a id := by
      rw [jbCfc_apply_of_continuousOn a (hcont.mul hcont),
        jbCfc_apply_of_continuousOn a continuousOn_id]
      congr 1
      ext t
      exact Real.mul_self_sqrt (hsp t.property).le
    rw [hmul, hcongr, jbCfc_id]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨isJBPositive_sq x, ?_⟩
    have hq : quadOp ℝ x (1 : A) = x * x := by
      rw [quadOp_apply, mul_one, mul_one, two_smul, add_sub_cancel_right]
    rw [← hq]
    exact (isJordanInvertible_quadOp_iff ℝ x (1 : A)).mpr ⟨hx, isJordanInvertible_one ℝ⟩

/-- Every strictly positive element $a > 0$ dominates a positive scalar multiple $c \cdot 1$
($c > 0$). -/
theorem IsJBPosInvertible.exists_pos_smul_one_le {a : A} (ha : IsJBPosInvertible a) :
    ∃ c : ℝ, 0 < c ∧ IsJBPositive (a - c • (1 : A)) := by
  have hsp : jbSpectrum a ⊆ Set.Ioi 0 := (isJBPosInvertible_iff_jbSpectrum_subset_Ioi a).mp ha
  obtain ⟨r₀, hr₀, hmin⟩ :=
    (isCompact_jbSpectrum a).exists_isMinOn (jbSpectrum_nonempty a)
      (continuousOn_id (s := jbSpectrum a))
  refine ⟨r₀, hsp hr₀, ?_⟩
  have heq : a - r₀ • (1 : A) = jbCfc a (fun t : ℝ ↦ t - r₀) := by
    have hsub : jbCfc a (fun t : ℝ ↦ t + (-r₀)) = jbCfc a id + jbCfc a (fun _ : ℝ ↦ -r₀) :=
      jbCfc_add a continuousOn_id continuousOn_const
    have hconst : jbCfc a (fun _ : ℝ ↦ -r₀) = (-r₀) • (1 : A) := by
      have hm := jbCfc_smul a (-r₀) (f := fun _ : ℝ ↦ (1 : ℝ)) continuousOn_const
      simpa [jbCfc_one] using hm
    have hfn : (fun t : ℝ ↦ t - r₀) = (fun t : ℝ ↦ t + (-r₀)) := by
      ext t; exact sub_eq_add_neg t r₀
    rw [hfn, sub_eq_add_neg, hsub, jbCfc_id, hconst, neg_smul]
  rw [heq]
  refine isJBPositive_of_jbCfc a (continuousOn_id.sub continuousOn_const) fun t ht ↦ ?_
  exact sub_nonneg.mpr (hmin ht)

/-- Addition preserves `CommJordan.IsJBPositive`: the positive elements form a convex cone. -/
theorem isJBPositive_add {a b : A} (ha : IsJBPositive a) (hb : IsJBPositive b) :
    IsJBPositive (a + b) := by
  let M : ℝ := ‖a‖ + ‖b‖
  have hM : ‖M • (1 : A) - (a + b)‖ ≤ M := by
    have heq : M • (1 : A) - (a + b) = (‖a‖ • (1 : A) - a) + (‖b‖ • (1 : A) - b) := by
      dsimp [M]
      rw [add_smul]
      abel
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add ha hb)
  let z : A := M • (1 : A) - (a + b)
  have hz_norm : ‖z‖ ≤ M := hM
  have hab : a + b = jbCfc z (fun t : ℝ ↦ M - t) := by
    have hsub : jbCfc z (fun t : ℝ ↦ M + (-t)) =
        jbCfc z (fun _ : ℝ ↦ M) + jbCfc z (fun t : ℝ ↦ -t) :=
      jbCfc_add z continuousOn_const continuousOn_neg
    have hM1 : jbCfc z (fun _ : ℝ ↦ M) = M • (1 : A) := by
      have hm := jbCfc_smul z M (f := fun _ : ℝ ↦ (1 : ℝ)) continuousOn_const
      simpa [jbCfc_one] using hm
    have hneg : jbCfc z (fun t : ℝ ↦ -t) = (-1 : ℝ) • z := by
      have hm := jbCfc_smul z (-1 : ℝ) (f := id) continuousOn_id
      simpa [jbCfc_id] using hm
    have hfn : (fun t : ℝ ↦ M - t) = (fun t : ℝ ↦ M + (-t)) := by
      ext t; exact sub_eq_add_neg M t
    have heq : a + b = M • (1 : A) - z := by dsimp [z]; abel
    rw [hfn, heq, sub_eq_add_neg, hsub, hM1, hneg, neg_one_smul]
  rw [hab]
  refine isJBPositive_of_jbCfc z (continuousOn_const.sub continuousOn_id) fun t ht ↦ ?_
  have ht_le : t ≤ M := (le_abs_self t).trans ((mem_jbSpectrum_norm_le z ht).trans hz_norm)
  linarith

/-- The positive cone is pointed (proper): if `a ≥ 0` and `-a ≥ 0`, then `a = 0`. -/
theorem isJBPositive_antisymm {a : A} (ha : IsJBPositive a) (hna : IsJBPositive (-a)) :
    a = 0 := by
  have hsp1 : jbSpectrum a ⊆ Set.Ici 0 := (isJBPositive_iff_jbSpectrum_subset_Ici a).mp ha
  have hsp2 : jbSpectrum (-a) ⊆ Set.Ici 0 := (isJBPositive_iff_jbSpectrum_subset_Ici (-a)).mp hna
  have hna_eq : -a = jbCfc a (fun t : ℝ ↦ -t) := by
    have hm := jbCfc_smul a (-1 : ℝ) (f := id) continuousOn_id
    simpa [jbCfc_id] using hm.symm
  rw [hna_eq, jbSpectrum_jbCfc a continuousOn_neg] at hsp2
  have hzero : ∀ t : jbSpectrum a, t.val = 0 := by
    intro t
    have h1 : 0 ≤ t.val := hsp1 t.property
    have h2 : 0 ≤ -t.val := hsp2 ⟨t.val, t.property, rfl⟩
    linarith
  have hid0 : (⟨Subtype.val, continuous_subtypeVal⟩ : C(jbSpectrum a, ℝ)) = 0 := by
    ext t; exact hzero t
  have hn : ‖a‖ = 0 := by
    rw [← jbCfcHom_id a, hid0, map_zero, norm_zero]
  exact norm_eq_zero.mp hn

end SpectralCharacterization

/-! ### Scoped ordered Banach space instances (`CommJordan.JBOrder`) -/

section ScopedOrder

namespace JBOrder

variable {A : Type*} [JBAlgebra A] [Nontrivial A]

/-- Partial order on a unital $JB$-algebra induced by its positive cone
(`a ≤ b ↔ IsJBPositive (b - a)`). -/
scoped instance instPartialOrderJBAlgebra : PartialOrder A where
  le a b := IsJBPositive (b - a)
  le_refl a := by simp
  le_trans a b c hab hbc := by
    have heq : c - a = (c - b) + (b - a) := by abel
    rw [heq]
    exact isJBPositive_add hbc hab
  le_antisymm a b hab hba := by
    have hneg : -(b - a) = a - b := neg_sub b a
    have h0 : b - a = 0 := isJBPositive_antisymm hab (hneg ▸ hba)
    exact (sub_eq_zero.mp h0).symm

/-- Ordered additive commutative monoid structure on a unital $JB$-algebra under
`CommJordan.JBOrder`. -/
scoped instance instIsOrderedAddMonoidJBAlgebra : IsOrderedAddMonoid A where
  add_le_add_left a b hab c := by
    change IsJBPositive ((b + c) - (a + c))
    have heq : (b + c) - (a + c) = b - a := by abel
    rw [heq]
    exact hab

/-- Strict scalar monotonicity on a unital $JB$-algebra under `CommJordan.JBOrder`. -/
scoped instance instPosSMulStrictMonoJBAlgebra : PosSMulStrictMono ℝ A where
  smul_lt_smul_of_pos_left c hc a b hab := by
    rw [lt_iff_le_and_ne] at hab ⊢
    refine ⟨?_, fun heq ↦ hab.2 (smul_right_injective A hc.ne' heq)⟩
    change IsJBPositive (c • b - c • a)
    rw [← smul_sub]
    exact isJBPositive_smul hc.le hab.1

/-- Closedness of the order relation in the norm topology under `CommJordan.JBOrder`. -/
scoped instance instOrderClosedTopologyJBAlgebra : OrderClosedTopology A where
  isClosed_le' := by
    have heq : {p : A × A | p.1 ≤ p.2} = (fun p : A × A ↦ p.2 - p.1) ⁻¹' {x : A | IsJBPositive x} :=
      rfl
    rw [heq]
    exact isClosed_isJBPositive.preimage (continuous_snd.sub continuous_fst)

end JBOrder

section OrderLemmas

variable {A : Type*} [JBAlgebra A] [Nontrivial A]

open scoped JBOrder

/-- Characterization of `a ≤ b` in `CommJordan.JBOrder` via `IsJBPositive (b - a)`. -/
theorem le_iff_isJBPositive_sub (a b : A) : a ≤ b ↔ IsJBPositive (b - a) := Iff.rfl

/-- Characterization of `0 ≤ a` in `CommJordan.JBOrder` via `IsJBPositive a`. -/
theorem nonneg_iff_isJBPositive (a : A) : (0 : A) ≤ a ↔ IsJBPositive a := by
  rw [le_iff_isJBPositive_sub, sub_zero]

end OrderLemmas

end ScopedOrder

/-! ### Jacobson spectrum symmetry and positivity of quadratic operators -/

section QuadOpPositivity

private lemma quadOp_self_one {J : Type*} [NonAssocCommRing J] [Module ℝ J]
    [SMulCommClass ℝ J J] (x : J) :
    quadOp ℝ x (1 : J) = x * x := by
  rw [quadOp_apply, mul_one, mul_one, two_smul, add_sub_cancel_right]

private lemma triple_one_left {J : Type*} [NonAssocCommRing J] [Module ℝ J]
    [SMulCommClass ℝ J J] (x y : J) :
    triple ℝ (1 : J) x y = (2 : ℝ) • (x * y) := by
  simp only [triple_apply, one_mul, mul_one, mul_comm y x, two_smul ℝ]
  abel

private lemma triple_one_mid {J : Type*} [NonAssocCommRing J] [Module ℝ J]
    [SMulCommClass ℝ J J] (x y : J) :
    triple ℝ x (1 : J) y = (2 : ℝ) • (x * y) := by
  simp only [triple_apply, mul_one, mul_comm y x, two_smul ℝ]
  abel

private lemma quadOp_mul_self_apply {J : Type*} [NonAssocCommRing J] [Module ℝ J]
    [SMulCommClass ℝ J J] [IsCommJordan J] (x z : J) :
    quadOp ℝ (x * x) z = quadOp ℝ x (quadOp ℝ x z) := by
  rw [quadOp_mul_self]; rfl

private lemma quadOp_one_sub_apply {J : Type*} [NonAssocCommRing J] [Module ℝ J]
    [SMulCommClass ℝ J J] (a y : J) :
    quadOp ℝ ((1 : J) - a) y = y - (2 : ℝ) • (a * y) + quadOp ℝ a y := by
  rw [quadOp_apply, quadOp_apply]
  simp only [sub_mul, mul_sub, one_mul, mul_one, two_smul ℝ]
  abel

/-- Jacobson's spectrum symmetry for quadratic operators in a unital commutative Jordan
$\mathbb{R}$-algebra: $1 + U_u(v^2)$ is Jordan-invertible if and only if $1 + U_v(u^2)$ is
Jordan-invertible. -/
theorem isJordanInvertible_one_add_quadOp_mul_self_iff {J : Type*} [NonAssocCommRing J]
    [Module ℝ J] [SMulCommClass ℝ J J] [IsCommJordan J] (u v : J) :
    IsJordanInvertible ℝ ((1 : J) + quadOp ℝ u (v * v)) ↔
      IsJordanInvertible ℝ ((1 : J) + quadOp ℝ v (u * u)) := by
  suffices hdir : ∀ x y : J,
      IsJordanInvertible ℝ ((1 : J) + quadOp ℝ x (y * y)) →
        IsJordanInvertible ℝ ((1 : J) + quadOp ℝ y (x * x)) from
    ⟨hdir u v, hdir v u⟩
  intro x y hz
  let z : J := (1 : J) + quadOp ℝ x (y * y)
  let w : J := hz.inv
  have hw1 : z * w = 1 := hz.mul_inv
  have hw2 : quadOp ℝ z w = z := hz.quadOp_inv
  let z' : J := (1 : J) + quadOp ℝ y (x * x)
  let w' : J := (1 : J) - quadOp ℝ y (quadOp ℝ x w)
  have hcross : quadOp ℝ y (x * x) * quadOp ℝ y (quadOp ℝ x w) =
      quadOp ℝ y (quadOp ℝ x (quadOp ℝ x (y * y) * w)) := by
    apply (isUnit_of_invertible (2 : ℝ)).smul_left_cancel.mp
    have hx1 : quadOp ℝ y (x * x) = quadOp ℝ y (quadOp ℝ x 1) := by rw [quadOp_self_one]
    calc
      (2 : ℝ) • (quadOp ℝ y (x * x) * quadOp ℝ y (quadOp ℝ x w))
        = triple ℝ (quadOp ℝ y (quadOp ℝ x 1)) 1 (quadOp ℝ y (quadOp ℝ x w)) := by
            rw [hx1, triple_one_mid]
      _ = quadOp ℝ y (triple ℝ (quadOp ℝ x 1) (quadOp ℝ y 1) (quadOp ℝ x w)) :=
            triple_quadOp_quadOp ℝ y (quadOp ℝ x 1) (quadOp ℝ x w) 1
      _ = quadOp ℝ y (triple ℝ (quadOp ℝ x 1) (y * y) (quadOp ℝ x w)) := by
            congr 1; congr 1; rw [quadOp_self_one]
      _ = quadOp ℝ y (quadOp ℝ x (triple ℝ 1 (quadOp ℝ x (y * y)) w)) := by
            rw [triple_quadOp_quadOp ℝ x 1 w (y * y)]
      _ = (2 : ℝ) • quadOp ℝ y (quadOp ℝ x (quadOp ℝ x (y * y) * w)) := by
            rw [triple_one_left, map_smul, map_smul]
  have hmul_one : z' * w' = 1 := by
    have hexp : z' * w' = (1 : J) - quadOp ℝ y (quadOp ℝ x w) + quadOp ℝ y (x * x) -
        quadOp ℝ y (x * x) * quadOp ℝ y (quadOp ℝ x w) := by
      dsimp [z', w']
      rw [add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one]; abel
    have hzw : quadOp ℝ x (y * y) * w = 1 - w := by
      have h1 : (1 + quadOp ℝ x (y * y)) * w = 1 := hw1
      rw [add_mul, one_mul] at h1
      exact eq_sub_of_add_eq' h1
    rw [hexp, hcross, hzw, map_sub (quadOp ℝ x), map_sub (quadOp ℝ y), quadOp_self_one]
    abel
  have hquad_self : quadOp ℝ z' w' = z' := by
    have hz'_eq : z' = (1 : J) - (-quadOp ℝ y (x * x)) := (sub_neg_eq_add _ _).symm
    have hq1 : quadOp ℝ z' w' = w' + (2 : ℝ) • (quadOp ℝ y (x * x) * w') +
        quadOp ℝ (quadOp ℝ y (x * x)) w' := by
      rw [hz'_eq, quadOp_one_sub_apply, neg_mul, smul_neg, sub_neg_eq_add, quadOp_neg]
    have hq_mid : quadOp ℝ y (x * x) * w' =
        quadOp ℝ y (x * x) - quadOp ℝ y (quadOp ℝ x (quadOp ℝ x (y * y) * w)) := by
      dsimp [w']
      rw [mul_sub, mul_one, hcross]
    have hq_end : quadOp ℝ (quadOp ℝ y (x * x)) w' =
        quadOp ℝ y (quadOp ℝ x (quadOp ℝ x (y * y) - quadOp ℝ (quadOp ℝ x (y * y)) w)) := by
      dsimp [w']
      have hy1 : quadOp ℝ y 1 = y * y := quadOp_self_one y
      rw [quadOp_quadOp_apply, quadOp_mul_self_apply, map_sub (quadOp ℝ y),
        map_sub (quadOp ℝ x), quadOp_quadOp_apply, quadOp_mul_self_apply, hy1]
    have hinner : w + (2 : ℝ) • (quadOp ℝ x (y * y) * w) +
        quadOp ℝ (quadOp ℝ x (y * y)) w = z := by
      have hz_eq : z = (1 : J) - (-quadOp ℝ x (y * y)) := (sub_neg_eq_add _ _).symm
      rw [← hw2, hz_eq, quadOp_one_sub_apply, neg_mul, smul_neg, sub_neg_eq_add, quadOp_neg]
    rw [hq1, hq_mid, hq_end]
    dsimp [w', z']
    have hlin : (1 : J) - quadOp ℝ y (quadOp ℝ x w) +
          (2 : ℝ) • (quadOp ℝ y (x * x) - quadOp ℝ y (quadOp ℝ x (quadOp ℝ x (y * y) * w))) +
          quadOp ℝ y (quadOp ℝ x (quadOp ℝ x (y * y) - quadOp ℝ (quadOp ℝ x (y * y)) w)) =
        (1 : J) + (2 : ℝ) • quadOp ℝ y (x * x) -
          quadOp ℝ y (quadOp ℝ x (w + (2 : ℝ) • (quadOp ℝ x (y * y) * w) -
            quadOp ℝ x (y * y) + quadOp ℝ (quadOp ℝ x (y * y)) w)) := by
      simp only [smul_sub, map_sub, map_add, map_smul]; abel
    have hinner' : w + (2 : ℝ) • (quadOp ℝ x (y * y) * w) -
        quadOp ℝ x (y * y) + quadOp ℝ (quadOp ℝ x (y * y)) w = (1 : J) := by
      have hz_def : z = (1 : J) + quadOp ℝ x (y * y) := rfl
      rw [hz_def] at hinner
      linear_combination (norm := abel) hinner
    rw [hlin, hinner', quadOp_self_one]
    simp only [two_smul ℝ]; abel
  have hsq_self : (z' * z') * w' = z' := by
    have hq := hquad_self
    rw [quadOp_apply, hmul_one, mul_one, two_smul] at hq
    linear_combination (norm := abel) -hq
  have hba : w' * z' = 1 := by rw [mul_comm, hmul_one]
  have hbaa : w' * (z' * z') = z' := by rw [mul_comm, hsq_self]
  have haa_bb : z' * z' * (w' * w') = 1 := by
    have hfive := mul_mul_mul_apply ℝ w' z' w' z'
    rw [hba, one_mul, hba, one_mul, hmul_one, mul_one, hbaa, hba, mul_one, hmul_one,
      mul_comm (w' * w') (z' * z')] at hfive
    linear_combination (norm := abel) -hfive
  have ha_abb : z' * (z' * (w' * w')) = 1 := by
    have hfive := mul_mul_mul_apply ℝ w' z' z' w'
    rw [hba, one_mul, hmul_one, mul_one, haa_bb, mul_one, hba, add_sub_cancel_right] at hfive
    exact add_left_cancel (sub_eq_iff_eq_add.mp hfive.symm).symm
  have hquad_one : quadOp ℝ z' (w' * w') = 1 := by
    rw [quadOp_apply, ha_abb, haa_bb, two_smul]; abel
  exact (isJordanInvertible_iff ℝ z').mpr
    ⟨w', (isJordanInverse_iff ℝ z' w').mpr ⟨hquad_self, hquad_one⟩⟩

variable {A : Type*} [JBAlgebra A] [Nontrivial A]

open scoped JBOrder

private lemma jbCfc_sub_smul_one (a : A) (c : ℝ) :
    a - c • (1 : A) = jbCfc a (id - fun _ : ℝ ↦ c) := by
  have hsub : jbCfc a (id - fun _ : ℝ ↦ c) = jbCfc a id + jbCfc a (fun _ : ℝ ↦ -c) :=
    jbCfc_add a continuousOn_id (continuousOn_const (c := -c))
  have hconst : jbCfc a (fun _ : ℝ ↦ -c) = (-c) • (1 : A) := by
    have hm := jbCfc_smul a (-c) (f := fun _ : ℝ ↦ (1 : ℝ)) continuousOn_const
    simpa [jbCfc_one] using hm
  rw [sub_eq_add_neg, hsub, jbCfc_id, hconst, neg_smul]

private lemma jbCfc_add_smul_one (a : A) (c : ℝ) :
    a + c • (1 : A) = jbCfc a (id + fun _ : ℝ ↦ c) := by
  have hadd : jbCfc a (id + fun _ : ℝ ↦ c) = jbCfc a id + jbCfc a (fun _ : ℝ ↦ c) :=
    jbCfc_add a continuousOn_id (continuousOn_const (c := c))
  have hconst : jbCfc a (fun _ : ℝ ↦ c) = c • (1 : A) := by
    have hm := jbCfc_smul a c (f := fun _ : ℝ ↦ (1 : ℝ)) continuousOn_const
    simpa [jbCfc_one] using hm
  rw [hadd, jbCfc_id, hconst]

/-- Strict positivity of the quadratic operator $U_a(b) > 0$ when $a$ is Jordan-invertible and
$b > 0$ (Alfsen–Shultz Proposition 1.24). -/
theorem quadOp_posInvertible {a b : A} (ha : IsJordanInvertible ℝ a) (hb : IsJBPosInvertible b) :
    IsJBPosInvertible (quadOp ℝ a b) := by
  obtain ⟨c, hc_pos, hc_le⟩ := hb.exists_pos_smul_one_le
  let γ : ℝ → A := fun t ↦ (1 - t) • (1 : A) + t • b
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hγ_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsJBPosInvertible (γ t) := by
    intro t ht
    let δ : ℝ := min 1 c
    have hδ : 0 < δ := lt_min zero_lt_one hc_pos
    have hδ_le : δ • (1 : A) ≤ γ t := by
      have h1 : (1 - t) • (δ • (1 : A)) ≤ (1 - t) • (1 : A) := by
        rw [le_iff_isJBPositive_sub, ← smul_sub]
        refine isJBPositive_smul (sub_nonneg.mpr ht.2) ?_
        have h1d : (1 : A) - δ • (1 : A) = (1 - δ) • (1 : A) := by rw [sub_smul, one_smul]
        rw [h1d]
        exact isJBPositive_smul (sub_nonneg.mpr (min_le_left _ _)) isJBPositive_one
      have h2 : t • (δ • (1 : A)) ≤ t • b := by
        rw [le_iff_isJBPositive_sub, ← smul_sub]
        refine isJBPositive_smul ht.1 ?_
        have hsub : b - δ • (1 : A) = (b - c • (1 : A)) + (c - δ) • (1 : A) := by
          rw [sub_smul]; abel
        rw [hsub]
        exact isJBPositive_add hc_le
          (isJBPositive_smul (sub_nonneg.mpr (min_le_right _ _)) isJBPositive_one)
      have hsum : (1 - t) • (δ • (1 : A)) + t • (δ • (1 : A)) = δ • (1 : A) := by
        rw [← add_smul, sub_add_cancel, one_smul]
      rw [← hsum]
      exact add_le_add h1 h2
    have h0_le : (0 : A) ≤ δ • (1 : A) :=
      (nonneg_iff_isJBPositive _).mpr (isJBPositive_smul hδ.le isJBPositive_one)
    have hpos_γ : IsJBPositive (γ t) :=
      (nonneg_iff_isJBPositive (γ t)).mp (le_trans h0_le hδ_le)
    have hinv_γ : IsJordanInvertible ℝ (γ t) := by
      rw [isJordanInvertible_iff_zero_not_mem_jbSpectrum]
      intro h0
      have hsp : jbSpectrum (γ t - δ • (1 : A)) ⊆ Set.Ici 0 :=
        (isJBPositive_iff_jbSpectrum_subset_Ici _).mp hδ_le
      rw [jbCfc_sub_smul_one, jbSpectrum_jbCfc (γ t) (continuousOn_id.sub continuousOn_const)]
        at hsp
      have hle0 : (0 : ℝ) ≤ 0 - δ := hsp ⟨0, h0, rfl⟩
      linarith
    exact ⟨hpos_γ, hinv_γ⟩
  let u : ℝ → A := fun t ↦ quadOp ℝ a (γ t)
  have hu_cont : Continuous u := by
    have hu_eq : u = (quadOpCLM a) ∘ γ := by
      ext t; exact (quadOpCLM_apply a (γ t)).symm
    rw [hu_eq]
    exact (quadOpCLM a).continuous.comp hγ_cont
  let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | IsJBPositive (u t)}
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_isJBPositive.preimage hu_cont)
  have hS_open : IsOpen {t : Set.Icc (0 : ℝ) 1 | (t : ℝ) ∈ S} := by
    rw [Metric.isOpen_iff]
    rintro ⟨t₀, ht₀_icc⟩ ht₀
    have hu₀_pos : IsJBPosInvertible (u t₀) :=
      ⟨ht₀.2, (isJordanInvertible_quadOp_iff ℝ a (γ t₀)).mpr ⟨ha, (hγ_pos t₀ ht₀_icc).2⟩⟩
    obtain ⟨ε, hε, hε_le⟩ := hu₀_pos.exists_pos_smul_one_le
    obtain ⟨η, hη, hη_cont⟩ := Metric.continuousAt_iff.mp hu_cont.continuousAt ε hε
    refine ⟨η, hη, fun ⟨t, ht_icc⟩ ht_dist ↦ ⟨ht_icc, ?_⟩⟩
    have hnorm : ‖u t - u t₀‖ ≤ ε := by
      rw [← dist_eq_norm]
      exact (hη_cont ht_dist).le
    have hdiff : IsJBPositive ((u t - u t₀) + ε • (1 : A)) := by
      rw [jbCfc_add_smul_one]
      refine isJBPositive_of_jbCfc _ (continuousOn_id.add continuousOn_const) fun r hr ↦ ?_
      have hr_ge : -ε ≤ r :=
        neg_le_of_abs_le ((mem_jbSpectrum_norm_le _ hr).trans hnorm)
      change (0 : ℝ) ≤ r + ε
      linarith
    have hut_eq : u t = (u t₀ - ε • (1 : A)) + ((u t - u t₀) + ε • (1 : A)) := by abel
    rw [hut_eq]
    exact isJBPositive_add hε_le hdiff
  have h0_mem : (0 : ℝ) ∈ S := by
    refine ⟨Set.left_mem_Icc.mpr zero_le_one, ?_⟩
    have hu0 : u 0 = a * a := by
      dsimp [u, γ]
      simp
    rw [hu0]
    exact isJBPositive_sq a
  have h1_mem : (1 : ℝ) ∈ S := by
    have hpre : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
      Subtype.preconnectedSpace (isConnected_Icc (zero_le_one : (0 : ℝ) ≤ 1)).isPreconnected
    let S' : Set (Set.Icc (0 : ℝ) 1) := {t : Set.Icc (0 : ℝ) 1 | (t : ℝ) ∈ S}
    have hS'_closed : IsClosed S' := hS_closed.preimage continuous_subtypeVal
    have hsub : (Set.univ : Set (Set.Icc (0 : ℝ) 1)) ⊆ S' :=
      isPreconnected_univ.subset_isClopen ⟨hS'_closed, hS_open⟩
        ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, trivial, h0_mem⟩
    exact hsub (Set.mem_univ (⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0 : ℝ) 1))
  have hu1 : u 1 = quadOp ℝ a b := by
    dsimp [u, γ]
    simp
  rw [← hu1]
  exact ⟨h1_mem.2, (isJordanInvertible_quadOp_iff ℝ a (γ 1)).mpr ⟨ha, (hγ_pos 1 h1_mem.1).2⟩⟩

private lemma quadOp_pos_of_isJBPosInvertible (a : A) {b : A} (hb : IsJBPosInvertible b) :
    IsJBPositive (quadOp ℝ a b) := by
  obtain ⟨c, hc_inv, rfl⟩ := (isJBPosInvertible_iff_exists_isJordanInvertible_sq b).mp hb
  rw [isJBPositive_iff_jbSpectrum_subset_Ici]
  intro r hr
  by_contra hlt_not
  have hlt : r < 0 := lt_of_not_ge hlt_not
  have hpos_neg_r : 0 < -r := neg_pos.mpr hlt
  let s : ℝ := Real.sqrt (-r)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos_neg_r
  have hs_sq : s * s = -r := Real.mul_self_sqrt hpos_neg_r.le
  have hnot_inv : ¬ IsJordanInvertible ℝ (r • (1 : A) - quadOp ℝ a (c * c)) := by
    rw [isJordanInvertible_iff_zero_not_mem_jbSpectrum, not_not]
    have hsp := jbSpectrum_jbCfc (quadOp ℝ a (c * c))
      (continuousOn_const (c := r).sub continuousOn_id)
    have heq : r • (1 : A) - quadOp ℝ a (c * c) =
        jbCfc (quadOp ℝ a (c * c)) ((fun _ : ℝ ↦ r) - id) := by
      have hsub := jbCfc_add (quadOp ℝ a (c * c)) (continuousOn_const (c := r)) continuousOn_neg
      have hconst : jbCfc (quadOp ℝ a (c * c)) (fun _ : ℝ ↦ r) = r • (1 : A) := by
        have hm := jbCfc_smul (quadOp ℝ a (c * c)) r (f := fun _ : ℝ ↦ (1 : ℝ)) continuousOn_const
        simpa [jbCfc_one] using hm
      have hneg : jbCfc (quadOp ℝ a (c * c)) (fun t : ℝ ↦ -t) = (-1 : ℝ) • quadOp ℝ a (c * c) := by
        have hm := jbCfc_smul (quadOp ℝ a (c * c)) (-1 : ℝ) (f := id) continuousOn_id
        simpa [jbCfc_id] using hm
      have hfn : ((fun _ : ℝ ↦ r) - id) = (fun t : ℝ ↦ r + (-t)) := by
        ext t; exact sub_eq_add_neg r t
      rw [hfn, sub_eq_add_neg, hsub, hconst, hneg, neg_one_smul]
    rw [heq, hsp]
    exact ⟨r, hr, sub_self r⟩
  have h1_not_inv : ¬ IsJordanInvertible ℝ ((1 : A) + quadOp ℝ (s⁻¹ • a) (c * c)) := by
    intro hinv1
    apply hnot_inv
    have hinv_sq : s⁻¹ * s⁻¹ = (-r)⁻¹ := by
      rw [← mul_inv, hs_sq]
    have hcoeff : r * s⁻¹ ^ 2 = -1 := by
      rw [sq, hinv_sq, inv_neg, mul_neg, mul_inv_cancel₀ hlt.ne]
    have hscale : r • (1 : A) - quadOp ℝ a (c * c) =
        r • ((1 : A) + quadOp ℝ (s⁻¹ • a) (c * c)) := by
      rw [quadOp_smul, LinearMap.smul_apply, smul_add, smul_smul, hcoeff,
        neg_one_smul, sub_eq_add_neg]
    rw [hscale]
    exact (isJordanInvertible_smul_unit_iff (Units.mk0 r hlt.ne) _).mpr hinv1
  have h1_inv_swap : IsJordanInvertible ℝ ((1 : A) + quadOp ℝ c ((s⁻¹ • a) * (s⁻¹ • a))) := by
    have hcinv_inv : IsJordanInvertible ℝ hc_inv.inv :=
      (isJordanInvertible_iff ℝ hc_inv.inv).mpr ⟨c, hc_inv.isJordanInverse_inv.symm⟩
    have hinner : IsJBPosInvertible (hc_inv.inv * hc_inv.inv + (s⁻¹ • a) * (s⁻¹ • a)) := by
      have hcinv_pos : IsJBPosInvertible (hc_inv.inv * hc_inv.inv) :=
        (isJBPosInvertible_iff_exists_isJordanInvertible_sq _).mpr
          ⟨hc_inv.inv, hcinv_inv, rfl⟩
      obtain ⟨δ, hδ, hδ_le⟩ := hcinv_pos.exists_pos_smul_one_le
      have hsum_pos : IsJBPositive (hc_inv.inv * hc_inv.inv + (s⁻¹ • a) * (s⁻¹ • a)) :=
        isJBPositive_add hcinv_pos.1 (isJBPositive_sq _)
      have hsum_inv : IsJordanInvertible ℝ (hc_inv.inv * hc_inv.inv + (s⁻¹ • a) * (s⁻¹ • a)) := by
        rw [isJordanInvertible_iff_zero_not_mem_jbSpectrum]
        intro h0
        have hdom : IsJBPositive
            ((hc_inv.inv * hc_inv.inv + (s⁻¹ • a) * (s⁻¹ • a)) - δ • (1 : A)) := by
          have heq : (hc_inv.inv * hc_inv.inv + (s⁻¹ • a) * (s⁻¹ • a)) - δ • (1 : A) =
              ((hc_inv.inv * hc_inv.inv) - δ • (1 : A)) + (s⁻¹ • a) * (s⁻¹ • a) := by abel
          rw [heq]
          exact isJBPositive_add hδ_le (isJBPositive_sq _)
        have hsp := (isJBPositive_iff_jbSpectrum_subset_Ici _).mp hdom
        rw [jbCfc_sub_smul_one, jbSpectrum_jbCfc _ (continuousOn_id.sub continuousOn_const)]
          at hsp
        have hle0 : (0 : ℝ) ≤ 0 - δ := hsp ⟨0, h0, rfl⟩
        linarith
      exact ⟨hsum_pos, hsum_inv⟩
    have hq := (quadOp_posInvertible hc_inv hinner).2
    have heq_q : quadOp ℝ c (hc_inv.inv * hc_inv.inv + (s⁻¹ • a) * (s⁻¹ • a)) =
        (1 : A) + quadOp ℝ c ((s⁻¹ • a) * (s⁻¹ • a)) := by
      rw [map_add, hc_inv.quadOp_inv_mul_self]
    rwa [heq_q] at hq
  exact h1_not_inv ((isJordanInvertible_one_add_quadOp_mul_self_iff (s⁻¹ • a) c).mpr h1_inv_swap)

/-- Positivity of the quadratic operator $U_a(b) \ge 0$ for any $a \in A$ and $b \ge 0$
(Alfsen–Shultz Proposition 1.24). -/
theorem quadOp_nonneg (a : A) {b : A} (hb : IsJBPositive b) :
    IsJBPositive (quadOp ℝ a b) := by
  have hbε : ∀ ε : ℝ, 0 < ε → IsJBPosInvertible (b + ε • (1 : A)) := by
    intro ε hε
    refine ⟨isJBPositive_add hb (isJBPositive_smul hε.le isJBPositive_one), ?_⟩
    rw [isJordanInvertible_iff_zero_not_mem_jbSpectrum]
    intro h0
    have hsp := (isJBPositive_iff_jbSpectrum_subset_Ici b).mp hb
    rw [jbCfc_add_smul_one, jbSpectrum_jbCfc b (continuousOn_id.add continuousOn_const)] at h0
    obtain ⟨t, ht, hteq⟩ := h0
    have ht0 : 0 ≤ t := hsp ht
    change t + ε = 0 at hteq
    linarith
  have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun n ↦ by simp [one_div]
  have ht : Tendsto (fun n : ℕ ↦ b + ((n + 1 : ℕ) : ℝ)⁻¹ • (1 : A)) atTop (𝓝 b) := by
    simpa using tendsto_const_nhds.add (h1.smul (tendsto_const_nhds (x := (1 : A))))
  have hqt : Tendsto ((quadOpCLM a) ∘ fun n : ℕ ↦ b + ((n + 1 : ℕ) : ℝ)⁻¹ • (1 : A))
      atTop (𝓝 ((quadOpCLM a) b)) :=
    ((quadOpCLM a).continuous.tendsto b).comp ht
  rw [quadOpCLM_apply] at hqt
  have hqt' : Tendsto (fun n : ℕ ↦ quadOp ℝ a (b + ((n + 1 : ℕ) : ℝ)⁻¹ • (1 : A)))
      atTop (𝓝 (quadOp ℝ a b)) :=
    hqt.congr fun n ↦ quadOpCLM_apply a _
  have hpos_n : ∀ n : ℕ, (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := fun n ↦
    inv_pos.mpr (by exact_mod_cast Nat.succ_pos n)
  exact isClosed_isJBPositive.mem_of_tendsto hqt'
    (Eventually.of_forall fun n ↦ quadOp_pos_of_isJBPosInvertible a (hbε _ (hpos_n n)))

end QuadOpPositivity

end CommJordan
