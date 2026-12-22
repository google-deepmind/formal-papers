module

public import PaperLib.Dynamics.IteratedFunctionSystem.ReadBajraktarevic

import TauCeti.Data.Fin.Basic

/-!
# Univariate Fractal Interpolation Functions and Planar Graph Attractors

Specializes `PaperLib.Dynamics.IteratedFunctionSystem.ReadBajraktarevic` to finite subdivisions
of $[p_0, p_M] \subseteq \mathbb{R}$, constructing the affine subinterval maps, endpoint join-up
witnesses, Read–Bajraktarević compatibility bridge, and Barnsley's univariate fractal interpolation
function together with its self-affine planar graph attractor on $\mathbb{R} \times \mathbb{R}$ and
`Dynamics.WeightedSkewProd ℝ ℝ θ`.

## Main declarations

- `Dynamics.fifScaleCoeff`, `Dynamics.fifShiftCoeff`, `Dynamics.fifSubMap`, `Dynamics.fifSubInvMap`,
  `Dynamics.fifBoundaryInterp`, `Dynamics.IsFIFEndpointJoined`, `Dynamics.image_fifSubMap_Icc`,
  `Dynamics.iUnion_Icc_eq_Icc`, `Dynamics.isRBCompatible_univariateFIF`,
  `Dynamics.rbOperator_univariateFIF_node`.
- `Dynamics.univariateFIF`, `Dynamics.univariateFIF_node`, `Dynamics.univariateFIF_fifSubMap_eq`,
  `Dynamics.eqOn_univariateFIF_iff`, `Dynamics.univariateFIFGraph`,
  `Dynamics.univariateGraphCompacts_eq_attractor`,
  `Dynamics.toProd_image_attractor_eq_univariateFIFGraph`.

## References

* Aiswarya T, Srijanani Anurag Prasad, *Nonlinear Fractal Histopolation Function*,
  arXiv:2509.18657 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

section UnivariateSchemeAndWitnesses

open Set

variable {M : ℕ}

/-- Affine scaling coefficient $a_i := (p_{i+1} - p_i) / (p_M - p_0)$ of the $i$-th subinterval. -/
noncomputable def fifScaleCoeff (p : Fin (M + 1) → ℝ) (i : Fin M) : ℝ :=
  (p i.succ - p i.castSucc) / (p (Fin.last M) - p 0)

lemma fifScaleCoeff_def (p : Fin (M + 1) → ℝ) :
    fifScaleCoeff p = fun i ↦ (p i.succ - p i.castSucc) / (p (Fin.last M) - p 0) := rfl

@[simp, grind =] lemma fifScaleCoeff_apply (p : Fin (M + 1) → ℝ) (i : Fin M) :
    fifScaleCoeff p i = (p i.succ - p i.castSucc) / (p (Fin.last M) - p 0) := rfl

/-- Affine translation coefficient $b_i := p_i - a_i p_0$ of the $i$-th subinterval map. -/
noncomputable def fifShiftCoeff (p : Fin (M + 1) → ℝ) (i : Fin M) : ℝ :=
  p i.castSucc - fifScaleCoeff p i * p 0

lemma fifShiftCoeff_def (p : Fin (M + 1) → ℝ) :
    fifShiftCoeff p = fun i ↦ p i.castSucc - fifScaleCoeff p i * p 0 := rfl

@[simp, grind =] lemma fifShiftCoeff_apply (p : Fin (M + 1) → ℝ) (i : Fin M) :
    fifShiftCoeff p i = p i.castSucc - fifScaleCoeff p i * p 0 := rfl

/-- Affine subinterval map $S_i(t) := a_i t + b_i$ sending $[p_0, p_M]$ onto $[p_i, p_{i+1}]$. -/
noncomputable def fifSubMap (p : Fin (M + 1) → ℝ) (i : Fin M) (t : ℝ) : ℝ :=
  fifScaleCoeff p i * t + fifShiftCoeff p i

lemma fifSubMap_def (p : Fin (M + 1) → ℝ) (i : Fin M) :
    fifSubMap p i = fun t ↦ fifScaleCoeff p i * t + fifShiftCoeff p i := rfl

lemma fifSubMap_apply (p : Fin (M + 1) → ℝ) (i : Fin M) (t : ℝ) :
    fifSubMap p i t = fifScaleCoeff p i * t + fifShiftCoeff p i := rfl

@[fun_prop] lemma continuous_fifSubMap (p : Fin (M + 1) → ℝ) (i : Fin M) :
    Continuous (fifSubMap p i) := by rw [fifSubMap_def]; fun_prop

/-- Inverse affine subinterval map $S_i^{-1}(x) := p_0 + (x - p_i) / a_i$. -/
noncomputable def fifSubInvMap (p : Fin (M + 1) → ℝ) (i : Fin M) (x : ℝ) : ℝ :=
  p 0 + (x - p i.castSucc) / fifScaleCoeff p i

lemma fifSubInvMap_def (p : Fin (M + 1) → ℝ) (i : Fin M) :
    fifSubInvMap p i = fun x ↦ p 0 + (x - p i.castSucc) / fifScaleCoeff p i := rfl

lemma fifSubInvMap_apply (p : Fin (M + 1) → ℝ) (i : Fin M) (x : ℝ) :
    fifSubInvMap p i x = p 0 + (x - p i.castSucc) / fifScaleCoeff p i := rfl

@[fun_prop] lemma continuous_fifSubInvMap (p : Fin (M + 1) → ℝ) (i : Fin M) :
    Continuous (fifSubInvMap p i) := by rw [fifSubInvMap_def]; fun_prop

/-- Boundary linear interpolant $q_0 + \frac{q_M - q_0}{p_M - p_0}(x - p_0)$ joining $(p_0, q_0)$
and $(p_M, q_M)$. -/
noncomputable def fifBoundaryInterp (p q : Fin (M + 1) → ℝ) (x : ℝ) : ℝ :=
  q 0 + (q (Fin.last M) - q 0) / (p (Fin.last M) - p 0) * (x - p 0)

lemma fifBoundaryInterp_def (p q : Fin (M + 1) → ℝ) :
    fifBoundaryInterp p q =
      fun x ↦ q 0 + (q (Fin.last M) - q 0) / (p (Fin.last M) - p 0) * (x - p 0) := rfl

lemma fifBoundaryInterp_apply (p q : Fin (M + 1) → ℝ) (x : ℝ) :
    fifBoundaryInterp p q x =
      q 0 + (q (Fin.last M) - q 0) / (p (Fin.last M) - p 0) * (x - p 0) := rfl

@[fun_prop] lemma continuous_fifBoundaryInterp (p q : Fin (M + 1) → ℝ) :
    Continuous (fifBoundaryInterp p q) := by rw [fifBoundaryInterp_def]; fun_prop

/-- Endpoint join-up condition $\alpha_i q_0 + V_i(p_0) = q_i$ and
$\alpha_i q_M + V_i(p_M) = q_{i+1}$ for all $i \in \mathrm{Fin}\,M$. -/
def IsFIFEndpointJoined (p q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) (V : Fin M → ℝ → ℝ) : Prop :=
  (∀ i : Fin M, α i * q 0 + V i (p 0) = q i.castSucc) ∧
  (∀ i : Fin M, α i * q (Fin.last M) + V i (p (Fin.last M)) = q i.succ)

lemma isFIFEndpointJoined_def (p q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) (V : Fin M → ℝ → ℝ) :
    IsFIFEndpointJoined p q α V =
      ((∀ i : Fin M, α i * q 0 + V i (p 0) = q i.castSucc) ∧
        (∀ i : Fin M, α i * q (Fin.last M) + V i (p (Fin.last M)) = q i.succ)) := rfl

@[simp, grind =] lemma isFIFEndpointJoined_iff {p q : Fin (M + 1) → ℝ} {α : Fin M → ℝ}
    {V : Fin M → ℝ → ℝ} :
    IsFIFEndpointJoined p q α V ↔
      (∀ i : Fin M, α i * q 0 + V i (p 0) = q i.castSucc) ∧
      (∀ i : Fin M, α i * q (Fin.last M) + V i (p (Fin.last M)) = q i.succ) := Iff.rfl

lemma IsFIFEndpointJoined.left_eq {p q : Fin (M + 1) → ℝ} {α : Fin M → ℝ} {V : Fin M → ℝ → ℝ}
    (h : IsFIFEndpointJoined p q α V) (i : Fin M) : α i * q 0 + V i (p 0) = q i.castSucc := h.1 i

lemma IsFIFEndpointJoined.right_eq {p q : Fin (M + 1) → ℝ} {α : Fin M → ℝ} {V : Fin M → ℝ → ℝ}
    (h : IsFIFEndpointJoined p q α V) (i : Fin M) :
    α i * q (Fin.last M) + V i (p (Fin.last M)) = q i.succ := h.2 i

/-- Positive two-subinterval witness on $[0, 2]$ ($M = 2$) with $\alpha_i = 1 / 2$ and
$V_i(t) = i$. -/
theorem isFIFEndpointJoined_twoSubinterval :
    IsFIFEndpointJoined (fun k : Fin 3 ↦ (k : ℝ)) (fun k : Fin 3 ↦ (k : ℝ))
      (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (fun (i : Fin 2) (_ : ℝ) ↦ (i : ℝ)) := by
  refine ⟨fun i ↦ by simp [Fin.val_castSucc], fun i ↦ ?_⟩; fin_cases i <;> norm_num [Fin.last]

/-- Negative two-subinterval witness on $[0, 2]$ ($M = 2$) with $\alpha_i = 2$ and $V_i(t) = i$. -/
theorem not_isFIFEndpointJoined_twoSubinterval_expanding :
    ¬ IsFIFEndpointJoined (fun k : Fin 3 ↦ (k : ℝ)) (fun k : Fin 3 ↦ (k : ℝ))
        (fun _ : Fin 2 ↦ (2 : ℝ)) (fun (i : Fin 2) (_ : ℝ) ↦ (i : ℝ)) := fun h ↦ by
  have h0 := h.right_eq 0; norm_num [Fin.last] at h0

/-- Joint non-vacuity witness on $[0, 2]$ ($M = 2$) satisfying `StrictMono p`,
`Dynamics.IsRBVerticallyContractive α`, continuity of $V_i$, and `Dynamics.IsFIFEndpointJoined`. -/
theorem exists_isFIFEndpointJoined_and_contractive :
    ∃ (p q : Fin 3 → ℝ) (α : Fin 2 → ℝ) (V : Fin 2 → ℝ → ℝ),
      StrictMono p ∧ IsRBVerticallyContractive α ∧
        (∀ i : Fin 2, ContinuousOn (V i) (Icc (p 0) (p (Fin.last 2)))) ∧
        IsFIFEndpointJoined p q α V :=
  ⟨fun k ↦ (k : ℝ), fun k ↦ (k : ℝ), fun _ ↦ 1 / 2, fun i _ ↦ (i : ℝ),
    fun _ _ hij ↦ Nat.cast_lt.mpr hij, isRBVerticallyContractive_rbTwoBranch,
    fun _ ↦ continuousOn_const, isFIFEndpointJoined_twoSubinterval⟩

/-- Negative witness on $[0, 2]$ ($M = 2$) failing both `Dynamics.IsRBVerticallyContractive` and
`Dynamics.IsFIFEndpointJoined`. -/
theorem exists_not_isFIFEndpointJoined_and_not_contractive :
    ∃ (p q : Fin 3 → ℝ) (α : Fin 2 → ℝ) (V : Fin 2 → ℝ → ℝ),
      StrictMono p ∧ (∀ i : Fin 2, ContinuousOn (V i) (Icc (p 0) (p (Fin.last 2)))) ∧
        ¬ IsRBVerticallyContractive α ∧ ¬ IsFIFEndpointJoined p q α V :=
  ⟨fun k ↦ (k : ℝ), fun k ↦ (k : ℝ), fun _ ↦ 2, fun i _ ↦ (i : ℝ),
    fun _ _ hij ↦ Nat.cast_lt.mpr hij, fun _ ↦ continuousOn_const,
    not_isRBVerticallyContractive_rbTwoBranchExpanding,
    not_isFIFEndpointJoined_twoSubinterval_expanding⟩

end UnivariateSchemeAndWitnesses

section UnivariateRBBridge

open Set

variable {M : ℕ}

/-- For strictly increasing nodes $p_0 < \dots < p_M$, `Dynamics.fifScaleCoeff p i > 0`. -/
theorem fifScaleCoeff_pos {p : Fin (M + 1) → ℝ} (hp : StrictMono p) (i : Fin M) :
    0 < fifScaleCoeff p i :=
  div_pos (sub_pos.mpr (hp i.castSucc_lt_succ)) (sub_pos.mpr (hp (Fin.lt_def.mpr i.pos)))

/-- For strictly increasing nodes $p$, every scaling coefficient `Dynamics.fifScaleCoeff p i` is
nonzero. -/
lemma fifScaleCoeff_ne_zero {p : Fin (M + 1) → ℝ} (hp : StrictMono p) (i : Fin M) :
    fifScaleCoeff p i ≠ 0 := (fifScaleCoeff_pos hp i).ne'

/-- Left endpoint identity $S_i(p_0) = p_i$ for `Dynamics.fifSubMap`. -/
@[simp, grind =] theorem fifSubMap_zero (p : Fin (M + 1) → ℝ) (i : Fin M) :
    fifSubMap p i (p 0) = p i.castSucc := by rw [fifSubMap_apply, fifShiftCoeff_apply]; ring

/-- Right endpoint identity $S_i(p_M) = p_{i+1}$ for `Dynamics.fifSubMap` under `StrictMono p`. -/
theorem fifSubMap_last {p : Fin (M + 1) → ℝ} (hp : StrictMono p) (i : Fin M) :
    fifSubMap p i (p (Fin.last M)) = p i.succ := by
  have hne : p (Fin.last M) - p 0 ≠ 0 := (sub_pos.mpr (hp (Fin.lt_def.mpr i.pos))).ne'
  rw [fifSubMap_apply, fifShiftCoeff_apply, fifScaleCoeff_apply]
  have hring : (p i.succ - p i.castSucc) / (p (Fin.last M) - p 0) * p (Fin.last M) +
      (p i.castSucc - (p i.succ - p i.castSucc) / (p (Fin.last M) - p 0) * p 0) =
      p i.castSucc + (p i.succ - p i.castSucc) / (p (Fin.last M) - p 0) * (p (Fin.last M) - p 0) :=
    by ring
  rw [hring, div_mul_cancel₀ _ hne]; ring

/-- Pointwise left-inverse identity $S_i^{-1}(S_i(t)) = t$ under `StrictMono p`. -/
theorem fifSubInvMap_fifSubMap {p : Fin (M + 1) → ℝ} (hp : StrictMono p) (i : Fin M) (t : ℝ) :
    fifSubInvMap p i (fifSubMap p i t) = t := by
  have ha : fifScaleCoeff p i ≠ 0 := fifScaleCoeff_ne_zero hp i
  rw [fifSubInvMap_apply, fifSubMap_apply, fifShiftCoeff_apply]
  have hsub : fifScaleCoeff p i * t + (p i.castSucc - fifScaleCoeff p i * p 0) - p i.castSucc =
      fifScaleCoeff p i * (t - p 0) := by ring
  rw [hsub, mul_div_cancel_left₀ _ ha]; ring

/-- Pointwise right-inverse identity $S_i(S_i^{-1}(x)) = x$ under `StrictMono p`. -/
theorem fifSubMap_fifSubInvMap {p : Fin (M + 1) → ℝ} (hp : StrictMono p) (i : Fin M) (x : ℝ) :
    fifSubMap p i (fifSubInvMap p i x) = x := by
  have ha : fifScaleCoeff p i ≠ 0 := fifScaleCoeff_ne_zero hp i
  rw [fifSubMap_apply, fifSubInvMap_apply, fifShiftCoeff_apply]
  have hring : fifScaleCoeff p i * (p 0 + (x - p i.castSucc) / fifScaleCoeff p i) +
      (p i.castSucc - fifScaleCoeff p i * p 0) =
      p i.castSucc + fifScaleCoeff p i * ((x - p i.castSucc) / fifScaleCoeff p i) := by ring
  rw [hring, mul_div_cancel₀ _ ha]; ring

/-- Functional left-inverse identity $S_i^{-1} \circ S_i = \mathrm{id}_{\mathbb{R}}$. -/
theorem fifSubInvMap_comp_fifSubMap {p : Fin (M + 1) → ℝ} (hp : StrictMono p) (i : Fin M) :
    fifSubInvMap p i ∘ fifSubMap p i = id := funext (fifSubInvMap_fifSubMap hp i)

/-- Functional right-inverse identity $S_i \circ S_i^{-1} = \mathrm{id}_{\mathbb{R}}$. -/
theorem fifSubMap_comp_fifSubInvMap {p : Fin (M + 1) → ℝ} (hp : StrictMono p) (i : Fin M) :
    fifSubMap p i ∘ fifSubInvMap p i = id := funext (fifSubMap_fifSubInvMap hp i)

/-- Left subinterval endpoint evaluation $S_i^{-1}(p_i) = p_0$. -/
@[simp, grind =] theorem fifSubInvMap_castSucc (p : Fin (M + 1) → ℝ) (i : Fin M) :
    fifSubInvMap p i (p i.castSucc) = p 0 := by simp [fifSubInvMap_apply]

/-- Right subinterval endpoint evaluation $S_i^{-1}(p_{i+1}) = p_M$ under `StrictMono p`. -/
theorem fifSubInvMap_succ {p : Fin (M + 1) → ℝ} (hp : StrictMono p) (i : Fin M) :
    fifSubInvMap p i (p i.succ) = p (Fin.last M) := by
  rw [← fifSubMap_last hp i, fifSubInvMap_fifSubMap hp i]

private lemma fifSubMap_mem_Icc {p : Fin (M + 1) → ℝ} (hp : StrictMono p) (i : Fin M) {t : ℝ}
    (ht : t ∈ Icc (p 0) (p (Fin.last M))) : fifSubMap p i t ∈ Icc (p i.castSucc) (p i.succ) := by
  have ha : 0 ≤ fifScaleCoeff p i := (fifScaleCoeff_pos hp i).le
  refine ⟨by rw [← fifSubMap_zero p i, fifSubMap_apply, fifSubMap_apply]
             linarith [mul_le_mul_of_nonneg_left ht.1 ha],
    by rw [← fifSubMap_last hp i, fifSubMap_apply, fifSubMap_apply]
       linarith [mul_le_mul_of_nonneg_left ht.2 ha]⟩

private lemma fifSubInvMap_mem_Icc {p : Fin (M + 1) → ℝ} (hp : StrictMono p) (i : Fin M) {x : ℝ}
    (hx : x ∈ Icc (p i.castSucc) (p i.succ)) : fifSubInvMap p i x ∈ Icc (p 0) (p (Fin.last M)) := by
  have ha : 0 ≤ fifScaleCoeff p i := (fifScaleCoeff_pos hp i).le
  have hdiv : (x - p i.castSucc) / fifScaleCoeff p i ≤
      (p i.succ - p i.castSucc) / fifScaleCoeff p i :=
    div_le_div_of_nonneg_right (by linarith [hx.2]) ha
  refine ⟨by rw [fifSubInvMap_apply]; linarith [div_nonneg (sub_nonneg.mpr hx.1) ha], ?_⟩
  exact (show fifSubInvMap p i x ≤ fifSubInvMap p i (p i.succ) by
    rw [fifSubInvMap_apply, fifSubInvMap_apply]; linarith).trans_eq (fifSubInvMap_succ hp i)

/-- Exact subinterval image identity $S_i([p_0, p_M]) = [p_i, p_{i+1}]$ under `StrictMono p`. -/
theorem image_fifSubMap_Icc {p : Fin (M + 1) → ℝ} (hp : StrictMono p) (i : Fin M) :
    fifSubMap p i '' Icc (p 0) (p (Fin.last M)) = Icc (p i.castSucc) (p i.succ) := by
  refine Subset.antisymm ?_ fun x hx ↦
    ⟨fifSubInvMap p i x, fifSubInvMap_mem_Icc hp i hx, fifSubMap_fifSubInvMap hp i x⟩
  rintro _ ⟨t, ht, rfl⟩; exact fifSubMap_mem_Icc hp i ht

/-- For $M \ge 1$ and monotone nodes $p_0 \le \dots \le p_M$, $\bigcup_i [p_i, p_{i+1}] =
[p_0, p_M]$. -/
theorem iUnion_Icc_eq_Icc [NeZero M] {p : Fin (M + 1) → ℝ} (hp : Monotone p) :
    (⋃ i : Fin M, Icc (p i.castSucc) (p i.succ)) = Icc (p 0) (p (Fin.last M)) :=
  Subset.antisymm (iUnion_subset fun _ ↦
      Icc_subset_Icc (hp (Fin.zero_le _)) (hp (Fin.le_last _)))
    fun _ hx ↦ mem_iUnion.mpr (TauCeti.exists_mem_Icc_castSucc_succ p (NeZero.ne M) hx)

/-- Left boundary evaluation $L_{\mathrm{lin}}(p_0) = q_0$ of `Dynamics.fifBoundaryInterp`. -/
@[simp, grind =] theorem fifBoundaryInterp_zero (p q : Fin (M + 1) → ℝ) :
    fifBoundaryInterp p q (p 0) = q 0 := by simp [fifBoundaryInterp_apply]

/-- Right boundary evaluation $L_{\mathrm{lin}}(p_M) = q_M$ of `Dynamics.fifBoundaryInterp`. -/
theorem fifBoundaryInterp_last [NeZero M] {p : Fin (M + 1) → ℝ} (hp : StrictMono p)
    (q : Fin (M + 1) → ℝ) : fifBoundaryInterp p q (p (Fin.last M)) = q (Fin.last M) := by
  have hne : p (Fin.last M) - p 0 ≠ 0 := (sub_pos.mpr (hp (Fin.lt_def.mpr (NeZero.pos M)))).ne'
  rw [fifBoundaryInterp_apply, div_mul_cancel₀ _ hne, add_sub_cancel]

private lemma rbBranch_fifSubInvMap_castSucc {p q : Fin (M + 1) → ℝ} {α : Fin M → ℝ}
    {V : Fin M → ℝ → ℝ} (hjoin : IsFIFEndpointJoined p q α V) (i : Fin M) {ψ : ℝ → ℝ}
    (h0 : ψ (p 0) = q 0) :
    rbBranch (fifSubInvMap p i) (α i) (V i) ψ (p i.castSucc) = q i.castSucc := by
  simp only [rbBranch_apply, rbVerticalMap_apply, fifSubInvMap_castSucc, h0, smul_eq_mul]
  exact hjoin.left_eq i

private lemma rbBranch_fifSubInvMap_succ {p q : Fin (M + 1) → ℝ} {α : Fin M → ℝ}
    {V : Fin M → ℝ → ℝ} (hp : StrictMono p) (hjoin : IsFIFEndpointJoined p q α V) (i : Fin M)
    {ψ : ℝ → ℝ} (hM : ψ (p (Fin.last M)) = q (Fin.last M)) :
    rbBranch (fifSubInvMap p i) (α i) (V i) ψ (p i.succ) = q i.succ := by
  simp only [rbBranch_apply, rbVerticalMap_apply, fifSubInvMap_succ hp i, hM, smul_eq_mul]
  exact hjoin.right_eq i

private lemma rbBranch_fifSubInvMap_overlap {p q : Fin (M + 1) → ℝ} {α : Fin M → ℝ}
    {V : Fin M → ℝ → ℝ} (hp : StrictMono p) (hjoin : IsFIFEndpointJoined p q α V) {ψ : ℝ → ℝ}
    (h0 : ψ (p 0) = q 0) (hM : ψ (p (Fin.last M)) = q (Fin.last M)) {i j : Fin M} {x : ℝ}
    (hi : x ∈ Icc (p i.castSucc) (p i.succ)) (hj : x ∈ Icc (p j.castSucc) (p j.succ)) :
    rbBranch (fifSubInvMap p i) (α i) (V i) ψ x = rbBranch (fifSubInvMap p j) (α j) (V j) ψ x := by
  have hlt : ∀ {a b : Fin M}, a < b → x ∈ Icc (p a.castSucc) (p a.succ) →
      x ∈ Icc (p b.castSucc) (p b.succ) →
      rbBranch (fifSubInvMap p a) (α a) (V a) ψ x =
        rbBranch (fifSubInvMap p b) (α b) (V b) ψ x := by
    intro a b hab ha hb
    have hpa_le : p a.succ ≤ p b.castSucc := hp.monotone <| by
      rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]; exact hab
    have hxa : x = p a.succ := le_antisymm ha.2 (hpa_le.trans hb.1)
    have hxb : x = p b.castSucc := le_antisymm (ha.2.trans hpa_le) hb.1
    rw [hxa, rbBranch_fifSubInvMap_succ hp hjoin a hM, hp.injective (hxa.symm.trans hxb), ← hxb,
      hxb, rbBranch_fifSubInvMap_castSucc hjoin b h0]
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hlt hij hi hj
  · rfl
  · exact (hlt hji hj hi).symm

/-- Read–Bajraktarević compatibility bridge for Barnsley's univariate scheme on $[p_0, p_M]$. -/
theorem isRBCompatible_univariateFIF [NeZero M] {p q : Fin (M + 1) → ℝ} {α : Fin M → ℝ}
    {V : Fin M → ℝ → ℝ} (hp : StrictMono p)
    (hV : ∀ i : Fin M, ContinuousOn (V i) (Icc (p 0) (p (Fin.last M))))
    (hjoin : IsFIFEndpointJoined p q α V) :
    IsRBCompatible (Icc (p 0) (p (Fin.last M))) (fifSubMap p) (fifSubInvMap p)
      {p 0, p (Fin.last M)} (fifBoundaryInterp p q) α V := by
  have hle : p 0 ≤ p (Fin.last M) := hp.monotone (Fin.zero_le _)
  rw [isRBCompatible_iff]
  refine ⟨nonempty_Icc.mpr hle, isCompact_Icc, ?_,
    ⟨fifBoundaryInterp p q, (continuous_fifBoundaryInterp p q).continuousOn, fun _ _ ↦ rfl⟩, ?_,
    fun i ↦ (continuous_fifSubMap p i).continuousOn,
    fun i ↦ (continuous_fifSubInvMap p i).continuousOn,
    fun i u _ ↦ fifSubInvMap_fifSubMap hp i u, hV,
    fun _ hf _ _ _ hi hj ↦ ?_, fun _ hf i _ hr hi ↦ ?_⟩
  · rintro x (rfl | rfl); exacts [left_mem_Icc.mpr hle, right_mem_Icc.mpr hle]
  · simp_rw [image_fifSubMap_Icc hp]; exact iUnion_Icc_eq_Icc hp.monotone
  · rw [image_fifSubMap_Icc hp] at hi hj
    exact rbBranch_fifSubInvMap_overlap hp hjoin
      ((hf (p 0) (Or.inl rfl)).trans (fifBoundaryInterp_zero p q))
      ((hf (p (Fin.last M)) (Or.inr rfl)).trans (fifBoundaryInterp_last hp q)) hi hj
  · rw [image_fifSubMap_Icc hp] at hi
    have h0 := (hf (p 0) (Or.inl rfl)).trans (fifBoundaryInterp_zero p q)
    have hM := (hf (p (Fin.last M)) (Or.inr rfl)).trans (fifBoundaryInterp_last hp q)
    rcases hr with rfl | rfl
    · have hp_eq : p i.castSucc = p 0 := le_antisymm hi.1 (hp.monotone (Fin.zero_le _))
      rw [← hp_eq, rbBranch_fifSubInvMap_castSucc hjoin i h0, hp_eq, hp.injective hp_eq,
        fifBoundaryInterp_zero]
    · have hp_eq : p i.succ = p (Fin.last M) := le_antisymm (hp.monotone (Fin.le_last _)) hi.2
      rw [← hp_eq, rbBranch_fifSubInvMap_succ hp hjoin i hM, hp_eq, hp.injective hp_eq,
        fifBoundaryInterp_last hp q]

/-- On $[p_i, p_{i+1}]$, `Dynamics.rbOperator` agrees with the $i$-th branch when
$\psi(p_0) = q_0$ and $\psi(p_M) = q_M$. -/
theorem rbOperator_univariateFIF_eq_rbBranch {p q : Fin (M + 1) → ℝ} {α : Fin M → ℝ}
    {V : Fin M → ℝ → ℝ} (hp : StrictMono p) (hjoin : IsFIFEndpointJoined p q α V) {ψ : ℝ → ℝ}
    (h0 : ψ (p 0) = q 0) (hM : ψ (p (Fin.last M)) = q (Fin.last M)) {i : Fin M} {x : ℝ}
    (hx : x ∈ Icc (p i.castSucc) (p i.succ)) :
    rbOperator (Icc (p 0) (p (Fin.last M))) (fifSubMap p) (fifSubInvMap p) α V ψ x =
      rbBranch (fifSubInvMap p i) (α i) (V i) ψ x := by
  rw [rbOperator_def]
  refine Set.piecewiseCover_of_mem (fun _ _ _ hj hk ↦ ?_) ((image_fifSubMap_Icc hp i).symm ▸ hx)
  rw [image_fifSubMap_Icc hp] at hj hk
  exact rbBranch_fifSubInvMap_overlap hp hjoin h0 hM hj hk

/-- Evaluating `Dynamics.rbOperator` at $S_i(t)$ ($t \in [p_0, p_M]$) yields
$\alpha_i \psi(t) + V_i(t)$ when $\psi(p_0) = q_0$ and $\psi(p_M) = q_M$. -/
theorem rbOperator_univariateFIF_fifSubMap {p q : Fin (M + 1) → ℝ} {α : Fin M → ℝ}
    {V : Fin M → ℝ → ℝ} (hp : StrictMono p) (hjoin : IsFIFEndpointJoined p q α V) {ψ : ℝ → ℝ}
    (h0 : ψ (p 0) = q 0) (hM : ψ (p (Fin.last M)) = q (Fin.last M)) (i : Fin M) {t : ℝ}
    (ht : t ∈ Icc (p 0) (p (Fin.last M))) :
    rbOperator (Icc (p 0) (p (Fin.last M))) (fifSubMap p) (fifSubInvMap p) α V ψ
        (fifSubMap p i t) = α i * ψ t + V i t := by
  rw [rbOperator_univariateFIF_eq_rbBranch hp hjoin h0 hM (fifSubMap_mem_Icc hp i ht)]
  simp [fifSubInvMap_fifSubMap hp i t]

/-- Node interpolation: when $\psi(p_0) = q_0$ and $\psi(p_M) = q_M$, $(K\psi)(p_k) = q_k$ for all
$k \in \{0, \dots, M\}$. -/
theorem rbOperator_univariateFIF_node [NeZero M] {p q : Fin (M + 1) → ℝ} {α : Fin M → ℝ}
    {V : Fin M → ℝ → ℝ} (hp : StrictMono p) (hjoin : IsFIFEndpointJoined p q α V) {ψ : ℝ → ℝ}
    (h0 : ψ (p 0) = q 0) (hM : ψ (p (Fin.last M)) = q (Fin.last M)) (k : Fin (M + 1)) :
    rbOperator (Icc (p 0) (p (Fin.last M))) (fifSubMap p) (fifSubInvMap p) α V ψ (p k) = q k := by
  refine k.lastCases ?_ fun i ↦ ?_
  · let iLast : Fin M := ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.zero_lt_one⟩
    have hi_succ : iLast.succ = Fin.last M := Fin.ext (Nat.sub_add_cancel (NeZero.pos M))
    have hmem : p (Fin.last M) ∈ Icc (p iLast.castSucc) (p iLast.succ) := by
      rw [← hi_succ]; exact ⟨(hp iLast.castSucc_lt_succ).le, le_rfl⟩
    rw [rbOperator_univariateFIF_eq_rbBranch hp hjoin h0 hM hmem, ← hi_succ,
      rbBranch_fifSubInvMap_succ hp hjoin iLast hM]
  · rw [rbOperator_univariateFIF_eq_rbBranch hp hjoin h0 hM ⟨le_rfl, (hp i.castSucc_lt_succ).le⟩,
      rbBranch_fifSubInvMap_castSucc hjoin i h0]

end UnivariateRBBridge

section UnivariateFIFExistenceAndGraph

open Set TopologicalSpace BoundedContinuousFunction
open scoped NNReal

variable {M : ℕ} [NeZero M] {p q : Fin (M + 1) → ℝ} {α : Fin M → ℝ} {V : Fin M → ℝ → ℝ}
  (hp : StrictMono p) (hα : IsRBVerticallyContractive α)
  (hV : ∀ i : Fin M, ContinuousOn (V i) (Icc (p 0) (p (Fin.last M))))
  (hjoin : IsFIFEndpointJoined p q α V)
/-- Barnsley's univariate fractal interpolation function $\psi : \mathbb{R} \to \mathbb{R}$,
clamping `Dynamics.IsRBCompatible.fixedPoint` to $[p_0, p_M]$ via $\min(\max(x, p_0), p_M)$. -/
noncomputable def univariateFIF (x : ℝ) : ℝ :=
  ((isRBCompatible_univariateFIF hp hV hjoin).fixedPoint hα).val
    ⟨min (max x (p 0)) (p (Fin.last M)),
      le_min (le_max_right x (p 0)) (hp.monotone (Fin.zero_le _)), min_le_right _ _⟩

lemma univariateFIF_def (x : ℝ) :
    univariateFIF hp hα hV hjoin x =
      ((isRBCompatible_univariateFIF hp hV hjoin).fixedPoint hα).val
        ⟨min (max x (p 0)) (p (Fin.last M)),
          le_min (le_max_right x (p 0)) (hp.monotone (Fin.zero_le _)),
          min_le_right _ _⟩ := rfl

/-- On $[p_0, p_M]$, `Dynamics.univariateFIF` agrees with `Dynamics.IsRBCompatible.fif`. -/
theorem univariateFIF_eq_fif {x : ℝ} (hx : x ∈ Icc (p 0) (p (Fin.last M))) :
    univariateFIF hp hα hV hjoin x = (isRBCompatible_univariateFIF hp hV hjoin).fif hα x := by
  have hclamp : (⟨min (max x (p 0)) (p (Fin.last M)),
      le_min (le_max_right x (p 0)) (hp.monotone (Fin.zero_le _)),
      min_le_right _ _⟩ : Icc (p 0) (p (Fin.last M))) = ⟨x, hx⟩ := by
    ext; simp [max_eq_left hx.1, min_eq_left hx.2]
  rw [univariateFIF_def, hclamp,
    ← (isRBCompatible_univariateFIF hp hV hjoin).fif_eq_fixedPoint hα hx]

/-- Global continuity of `Dynamics.univariateFIF` on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_univariateFIF : Continuous (univariateFIF hp hα hV hjoin) :=
  ((isRBCompatible_univariateFIF hp hV hjoin).fixedPoint hα).val.continuous.comp
    (((continuous_id.max continuous_const).min continuous_const).subtype_mk _)

/-- Continuity of `Dynamics.univariateFIF` on $[p_0, p_M]$. -/
theorem continuousOn_univariateFIF :
    ContinuousOn (univariateFIF hp hα hV hjoin) (Icc (p 0) (p (Fin.last M))) :=
  (continuous_univariateFIF hp hα hV hjoin).continuousOn

private lemma univariateFIF_zero_eq : univariateFIF hp hα hV hjoin (p 0) = q 0 := by
  rw [univariateFIF_eq_fif hp hα hV hjoin (left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))),
    (isRBCompatible_univariateFIF hp hV hjoin).fif_interp hα (Or.inl rfl), fifBoundaryInterp_zero]

private lemma univariateFIF_last_eq :
    univariateFIF hp hα hV hjoin (p (Fin.last M)) = q (Fin.last M) := by
  rw [univariateFIF_eq_fif hp hα hV hjoin (right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))),
    (isRBCompatible_univariateFIF hp hV hjoin).fif_interp hα (Or.inr rfl),
    fifBoundaryInterp_last hp q]

/-- On $[p_0, p_M]$, `Dynamics.univariateFIF` is a fixed point of `Dynamics.rbOperator`. -/
theorem rbOperator_univariateFIF_eq {x : ℝ} (hx : x ∈ Icc (p 0) (p (Fin.last M))) :
    rbOperator (Icc (p 0) (p (Fin.last M))) (fifSubMap p) (fifSubInvMap p) α V
        (univariateFIF hp hα hV hjoin) x = univariateFIF hp hα hV hjoin x := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp ((iUnion_Icc_eq_Icc hp.monotone).symm ▸ hx)
  rw [rbOperator_univariateFIF_eq_rbBranch hp hjoin (univariateFIF_zero_eq hp hα hV hjoin)
      (univariateFIF_last_eq hp hα hV hjoin) hi, univariateFIF_eq_fif hp hα hV hjoin hx,
    (isRBCompatible_univariateFIF hp hV hjoin).fif_eq_on_subdomain hα i
      ((image_fifSubMap_Icc hp i).symm ▸ hi)]
  simp [univariateFIF_eq_fif hp hα hV hjoin (fifSubInvMap_mem_Icc hp i hi)]

/-- Node interpolation: `Dynamics.univariateFIF` matches $\psi(p_k) = q_k$ for all $k$. -/
@[simp] theorem univariateFIF_node (k : Fin (M + 1)) :
    univariateFIF hp hα hV hjoin (p k) = q k := by
  rw [← rbOperator_univariateFIF_eq hp hα hV hjoin
      ⟨hp.monotone (Fin.zero_le k), hp.monotone (Fin.le_last k)⟩,
    rbOperator_univariateFIF_node hp hjoin (univariateFIF_zero_eq hp hα hV hjoin)
      (univariateFIF_last_eq hp hα hV hjoin) k]

/-- Domain functional equation $\psi(S_i(t)) = \alpha_i \psi(t) + V_i(t)$ for $t \in [p_0, p_M]$. -/
theorem univariateFIF_fifSubMap_eq (i : Fin M) {t : ℝ} (ht : t ∈ Icc (p 0) (p (Fin.last M))) :
    univariateFIF hp hα hV hjoin (fifSubMap p i t) =
      α i * univariateFIF hp hα hV hjoin t + V i t := by
  rw [univariateFIF_eq_fif hp hα hV hjoin
      ((isRBCompatible_univariateFIF hp hV hjoin).domainMap_mem_domain i ht),
    univariateFIF_eq_fif hp hα hV hjoin ht]
  simpa only [smul_eq_mul] using
    (isRBCompatible_univariateFIF hp hV hjoin).fif_domainMap_eq hα i ht

/-- Subinterval functional equation $\psi(x) = \alpha_i \psi(S_i^{-1}(x)) + V_i(S_i^{-1}(x))$ for
$x \in [p_i, p_{i+1}]$. -/
theorem univariateFIF_eq_on_Icc (i : Fin M) {x : ℝ} (hx : x ∈ Icc (p i.castSucc) (p i.succ)) :
    univariateFIF hp hα hV hjoin x =
      α i * univariateFIF hp hα hV hjoin (fifSubInvMap p i x) + V i (fifSubInvMap p i x) := by
  have hx_sub : x ∈ fifSubMap p i '' Icc (p 0) (p (Fin.last M)) :=
    (image_fifSubMap_Icc hp i).symm ▸ hx
  rw [univariateFIF_eq_fif hp hα hV hjoin
      ((isRBCompatible_univariateFIF hp hV hjoin).subdomain_subset_domain i hx_sub),
    univariateFIF_eq_fif hp hα hV hjoin (fifSubInvMap_mem_Icc hp i hx)]
  simpa only [smul_eq_mul] using
    (isRBCompatible_univariateFIF hp hV hjoin).fif_eq_on_subdomain hα i hx_sub

/-- Boundary-free uniqueness on $[p_0, p_M]$: any $\phi$ continuous on $[p_0, p_M]$ satisfying
$\phi(S_i(t)) = \alpha_i \phi(t) + V_i(t)$ on $[p_0, p_M]$ agrees with `Dynamics.univariateFIF`. -/
theorem eqOn_univariateFIF_of_functional_eq {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc (p 0) (p (Fin.last M))))
    (hfunc : ∀ i : Fin M, ∀ t ∈ Icc (p 0) (p (Fin.last M)),
      φ (fifSubMap p i t) = α i * φ t + V i t) :
    EqOn φ (univariateFIF hp hα hV hjoin) (Icc (p 0) (p (Fin.last M))) := by
  have hle : p 0 ≤ p (Fin.last M) := hp.monotone (Fin.zero_le _)
  have hlin {c x y : ℝ} (hc : |c| < 1) (heq : (1 - c) * (x - y) = 0) : x = y :=
    sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left (by linarith [(abs_lt.mp hc).2]))
  have h0 : φ (p 0) = q 0 := by
    let i₀ : Fin M := ⟨0, NeZero.pos M⟩
    have hi₀ : i₀.castSucc = 0 := rfl
    have h1 := hfunc i₀ (p 0) (left_mem_Icc.mpr hle); rw [fifSubMap_zero p i₀, hi₀] at h1
    have hj0 : α i₀ * q 0 + V i₀ (p 0) = q 0 := by rw [hjoin.left_eq i₀, hi₀]
    exact hlin (hα.abs_lt_one i₀) (by linarith)
  have hM : φ (p (Fin.last M)) = q (Fin.last M) := by
    let iL : Fin M := ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.zero_lt_one⟩
    have hiL : iL.succ = Fin.last M := Fin.ext (Nat.sub_add_cancel (NeZero.pos M))
    have h1 := hfunc iL (p (Fin.last M)) (right_mem_Icc.mpr hle)
    rw [fifSubMap_last hp iL, hiL] at h1
    have hjM : α iL * q (Fin.last M) + V iL (p (Fin.last M)) = q (Fin.last M) := by
      rw [hjoin.right_eq iL, hiL]
    exact hlin (hα.abs_lt_one iL) (by linarith)
  have heq_rb : EqOn φ ((isRBCompatible_univariateFIF hp hV hjoin).fif hα)
      (Icc (p 0) (p (Fin.last M))) := by
    refine (isRBCompatible_univariateFIF hp hV hjoin).eqOn_fif_of_functional_eq hα hφ ?_
      fun i t ht ↦ by simpa only [smul_eq_mul] using hfunc i t ht
    rintro x (rfl | rfl)
    · exact h0.trans (fifBoundaryInterp_zero p q).symm
    · exact hM.trans (fifBoundaryInterp_last hp q).symm
  exact fun x hx ↦ (heq_rb hx).trans (univariateFIF_eq_fif hp hα hV hjoin hx).symm

/-- Characterization of `Dynamics.univariateFIF` on $[p_0, p_M]$ among maps continuous on
$[p_0, p_M]$ by $\phi(S_i(t)) = \alpha_i \phi(t) + V_i(t)$ alone. -/
theorem eqOn_univariateFIF_iff {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (p 0) (p (Fin.last M)))) :
    EqOn φ (univariateFIF hp hα hV hjoin) (Icc (p 0) (p (Fin.last M))) ↔
      ∀ i : Fin M, ∀ t ∈ Icc (p 0) (p (Fin.last M)),
        φ (fifSubMap p i t) = α i * φ t + V i t := by
  refine ⟨fun heq i t ht ↦ ?_, eqOn_univariateFIF_of_functional_eq hp hα hV hjoin hφ⟩
  rw [heq ((isRBCompatible_univariateFIF hp hV hjoin).domainMap_mem_domain i ht), heq ht,
    univariateFIF_fifSubMap_eq hp hα hV hjoin i ht]

/-- Planar graph $G_1 := \{(t, \psi(t)) \mid t \in [p_0, p_M]\} \subseteq \mathbb{R} \times
\mathbb{R}$ of `Dynamics.univariateFIF`. -/
noncomputable def univariateFIFGraph : Set (ℝ × ℝ) :=
  (fun t : ℝ ↦ (t, univariateFIF hp hα hV hjoin t)) '' Icc (p 0) (p (Fin.last M))

lemma univariateFIFGraph_def :
    univariateFIFGraph hp hα hV hjoin =
      (fun t : ℝ ↦ (t, univariateFIF hp hα hV hjoin t)) '' Icc (p 0) (p (Fin.last M)) := rfl

@[simp, grind =] lemma mem_univariateFIFGraph_iff {u : ℝ × ℝ} :
    u ∈ univariateFIFGraph hp hα hV hjoin ↔
      ∃ t ∈ Icc (p 0) (p (Fin.last M)), (t, univariateFIF hp hα hV hjoin t) = u :=
  mem_image _ _ _

private lemma univariateFIFGraph_eq_fifGraph :
    univariateFIFGraph hp hα hV hjoin =
      (isRBCompatible_univariateFIF hp hV hjoin).fifGraph hα := by
  rw [univariateFIFGraph_def, (isRBCompatible_univariateFIF hp hV hjoin).fifGraph_def hα]
  exact image_congr fun _ ht ↦ Prod.ext rfl (univariateFIF_eq_fif hp hα hV hjoin ht)

/-- Compactness of `Dynamics.univariateFIFGraph` in $\mathbb{R} \times \mathbb{R}$. -/
theorem isCompact_univariateFIFGraph : IsCompact (univariateFIFGraph hp hα hV hjoin) :=
  univariateFIFGraph_eq_fifGraph hp hα hV hjoin ▸
    (isRBCompatible_univariateFIF hp hV hjoin).isCompact_fifGraph hα

/-- Nonemptiness of `Dynamics.univariateFIFGraph`. -/
theorem nonempty_univariateFIFGraph : (univariateFIFGraph hp hα hV hjoin).Nonempty :=
  univariateFIFGraph_eq_fifGraph hp hα hV hjoin ▸
    (isRBCompatible_univariateFIF hp hV hjoin).nonempty_fifGraph hα

/-- Self-referential planar union invariance $\bigcup_{i \in \mathrm{Fin}\,M} w_i(G_1) = G_1$. -/
theorem iUnion_rbSkewMap_univariateFIFGraph_eq :
    (⋃ i : Fin M,
        rbSkewMap (fifSubMap p i) (α i) (V i) '' univariateFIFGraph hp hα hV hjoin) =
      univariateFIFGraph hp hα hV hjoin := by
  rw [univariateFIFGraph_eq_fifGraph]
  exact (isRBCompatible_univariateFIF hp hV hjoin).iUnion_rbSkewMap_fifGraph_eq hα

/-- Compact planar graph `Dynamics.univariateFIFGraph` bundled in
`TopologicalSpace.NonemptyCompacts (ℝ × ℝ)`. -/
noncomputable def univariateGraphCompacts : NonemptyCompacts (ℝ × ℝ) :=
  ⟨⟨univariateFIFGraph hp hα hV hjoin, isCompact_univariateFIFGraph hp hα hV hjoin⟩,
    nonempty_univariateFIFGraph hp hα hV hjoin⟩

lemma univariateGraphCompacts_def :
    univariateGraphCompacts hp hα hV hjoin =
      ⟨⟨univariateFIFGraph hp hα hV hjoin, isCompact_univariateFIFGraph hp hα hV hjoin⟩,
        nonempty_univariateFIFGraph hp hα hV hjoin⟩ := rfl

@[simp, norm_cast, grind =] lemma coe_univariateGraphCompacts :
    (univariateGraphCompacts hp hα hV hjoin : Set (ℝ × ℝ)) =
      univariateFIFGraph hp hα hV hjoin := rfl

private lemma univariateGraphCompacts_eq_graphCompacts :
    univariateGraphCompacts hp hα hV hjoin =
      (isRBCompatible_univariateFIF hp hV hjoin).graphCompacts hα :=
  NonemptyCompacts.ext (univariateFIFGraph_eq_fifGraph hp hα hV hjoin)

/-- Whenever a hyperbolic IFS $w$ on $\mathbb{R} \times \mathbb{R}$ agrees pointwise with
`Dynamics.rbSkewMap (fifSubMap p i) (α i) (V i)`, `Dynamics.univariateGraphCompacts` equals
`hw.attractor`. -/
theorem univariateGraphCompacts_eq_attractor {w : Fin M → ℝ × ℝ → ℝ × ℝ}
    (hw_eq : ∀ i u, w i u = rbSkewMap (fifSubMap p i) (α i) (V i) u) (hw : IsHyperbolicIFS w) :
    univariateGraphCompacts hp hα hV hjoin = hw.attractor :=
  univariateGraphCompacts_eq_graphCompacts hp hα hV hjoin ▸
    (isRBCompatible_univariateFIF hp hV hjoin).graphCompacts_eq_attractor hα hw_eq hw

/-- When `fun i ↦ rbSkewMap (fifSubMap p i) (α i) (V i)` is hyperbolic on
$\mathbb{R} \times \mathbb{R}$, its attractor equals `Dynamics.univariateGraphCompacts`. -/
theorem attractor_univariateFIF_eq
    (hw : IsHyperbolicIFS (fun i ↦ rbSkewMap (fifSubMap p i) (α i) (V i))) :
    hw.attractor = univariateGraphCompacts hp hα hV hjoin :=
  (univariateGraphCompacts_eq_attractor hp hα hV hjoin (fun _ _ ↦ rfl) hw).symm

/-- Compact planar graph `Dynamics.univariateFIFGraph` lifted to
`Dynamics.WeightedSkewProd ℝ ℝ θ` for $\theta > 0$. -/
noncomputable def univariateWeightedGraphCompacts (θ : ℝ) [Fact (0 < θ)] :
    NonemptyCompacts (WeightedSkewProd ℝ ℝ θ) :=
  (univariateGraphCompacts hp hα hV hjoin).map (WeightedSkewProd.homeomorphProd ℝ ℝ θ).symm
    (WeightedSkewProd.homeomorphProd ℝ ℝ θ).symm.continuous

lemma univariateWeightedGraphCompacts_def (θ : ℝ) [Fact (0 < θ)] :
    univariateWeightedGraphCompacts hp hα hV hjoin θ =
      (univariateGraphCompacts hp hα hV hjoin).map (WeightedSkewProd.homeomorphProd ℝ ℝ θ).symm
        (WeightedSkewProd.homeomorphProd ℝ ℝ θ).symm.continuous := rfl

@[simp, norm_cast, grind =] lemma coe_univariateWeightedGraphCompacts (θ : ℝ) [Fact (0 < θ)] :
    (univariateWeightedGraphCompacts hp hα hV hjoin θ : Set (WeightedSkewProd ℝ ℝ θ)) =
      WeightedSkewProd.ofProd '' univariateFIFGraph hp hα hV hjoin := rfl

/-- Whenever a hyperbolic IFS $w$ on `Dynamics.WeightedSkewProd ℝ ℝ θ` ($\theta > 0$) agrees
pointwise with `Dynamics.rbWeightedSkewMap θ (fifSubMap p i) (α i) (V i)`, its attractor equals
`Dynamics.univariateWeightedGraphCompacts`. -/
theorem univariateWeightedGraphCompacts_eq_attractor {θ : ℝ} [Fact (0 < θ)]
    {w : Fin M → WeightedSkewProd ℝ ℝ θ → WeightedSkewProd ℝ ℝ θ}
    (hw_eq : ∀ i u, w i u = rbWeightedSkewMap θ (fifSubMap p i) (α i) (V i) u)
    (hw : IsHyperbolicIFS w) :
    univariateWeightedGraphCompacts hp hα hV hjoin θ = hw.attractor := by
  rw [univariateWeightedGraphCompacts_def, univariateGraphCompacts_eq_graphCompacts]
  exact (isRBCompatible_univariateFIF hp hV hjoin).map_symm_graphCompacts_eq_attractor hα
    (WeightedSkewProd.homeomorphProd ℝ ℝ θ) (fun i u ↦ by simp [hw_eq i u]) hw

/-- When `fun i ↦ rbWeightedSkewMap θ (fifSubMap p i) (α i) (V i)` is hyperbolic on
`Dynamics.WeightedSkewProd ℝ ℝ θ`, its attractor equals
`Dynamics.univariateWeightedGraphCompacts`. -/
theorem attractor_weightedUnivariateFIF_eq {θ : ℝ} [Fact (0 < θ)]
    (hw : IsHyperbolicIFS (fun i ↦ rbWeightedSkewMap θ (fifSubMap p i) (α i) (V i))) :
    hw.attractor = univariateWeightedGraphCompacts hp hα hV hjoin θ :=
  (univariateWeightedGraphCompacts_eq_attractor hp hα hV hjoin (fun _ _ ↦ rfl) hw).symm

/-- Projecting the attractor of any hyperbolic IFS on `Dynamics.WeightedSkewProd ℝ ℝ θ` agreeing
with `Dynamics.rbWeightedSkewMap θ (fifSubMap p i) (α i) (V i)` recovers
`Dynamics.univariateFIFGraph`. -/
theorem toProd_image_attractor_eq_univariateFIFGraph {θ : ℝ} [Fact (0 < θ)]
    {w : Fin M → WeightedSkewProd ℝ ℝ θ → WeightedSkewProd ℝ ℝ θ}
    (hw_eq : ∀ i u, w i u = rbWeightedSkewMap θ (fifSubMap p i) (α i) (V i) u)
    (hw : IsHyperbolicIFS w) :
    WeightedSkewProd.toProd '' (hw.attractor : Set (WeightedSkewProd ℝ ℝ θ)) =
      univariateFIFGraph hp hα hV hjoin :=
  univariateFIFGraph_eq_fifGraph hp hα hV hjoin ▸
    (isRBCompatible_univariateFIF hp hV hjoin).image_attractor_eq_fifGraph hα
      (WeightedSkewProd.homeomorphProd ℝ ℝ θ) (fun i u ↦ by simp [hw_eq i u]) hw

/-- When `fun i ↦ rbWeightedSkewMap θ (fifSubMap p i) (α i) (V i)` is hyperbolic on
`Dynamics.WeightedSkewProd ℝ ℝ θ`, projecting its attractor recovers
`Dynamics.univariateFIFGraph`. -/
theorem toProd_image_attractor_weightedUnivariateFIF_eq {θ : ℝ} [Fact (0 < θ)]
    (hw : IsHyperbolicIFS (fun i ↦ rbWeightedSkewMap θ (fifSubMap p i) (α i) (V i))) :
    WeightedSkewProd.toProd '' (hw.attractor : Set (WeightedSkewProd ℝ ℝ θ)) =
      univariateFIFGraph hp hα hV hjoin :=
  toProd_image_attractor_eq_univariateFIFGraph hp hα hV hjoin (fun _ _ ↦ rfl) hw

end UnivariateFIFExistenceAndGraph

end Dynamics
