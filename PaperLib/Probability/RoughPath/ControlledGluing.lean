module

public import PaperLib.Probability.RoughPath.RoughIntegral

/-!
# Controlled Rough Path Pushforward, Subinterval Restriction, and Gluing

Continuous $\mathbb{R}$-linear pushforward $(S \circ Y, S \circ Y')$, subinterval restrictions on
$[u, v] \subseteq [a, b]$ with rough-integral restriction invariance, and binary gluing of
controlled rough paths across $a \le c \le b$.

## Main declarations

- `RoughPath.controlledRemainder_comp_clm`, `RoughPath.IsControlledPath.comp_clm`,
  `RoughPath.ControlledPath.mapCLM`: continuous $\mathbb{R}$-linear pushforward and norm bounds.
- `RoughPath.iccIncl`, `RoughPath.TwoParamHolderSpace.restrictIcc`,
  `RoughPath.HolderRoughPath.restrict`, `RoughPath.ControlledPath.restrict`,
  `RoughPath.roughIntegral_restrict`, `RoughPath.roughIntegral_self`: subinterval restriction,
  rough-integral restriction invariance, and unconditional diagonal vanishing.
- `RoughPath.ControlledPath.glue`, `RoughPath.ControlledPath.restrict_glue_left`,
  `RoughPath.ControlledPath.restrict_glue_right`, `RoughPath.ControlledPath.glue_restrict_self`,
  `RoughPath.ControlledPath.norm_derivIncrement_glue_le`,
  `RoughPath.ControlledPath.norm_remainder_glue_le`: binary gluing across $a \le c \le b$.

## References

* Francesco Cellarosi, Zachary Selk, *Rough Paths above Weierstrass Functions*, arXiv:2304.11646
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section
open scoped NNReal
namespace RoughPath
universe u v w x

/-! ### Continuous linear pushforward of controlled rough paths -/

section Pushforward
variable {T : Type*} {V : Type u} {E : Type w} {F : Type x}

/-- Continuous linear maps commute with `RoughPath.controlledRemainder`. -/
theorem controlledRemainder_comp_clm [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (X : T × T → V) (Y : T → E) (Y' : T → V →L[ℝ] E) (S : E →L[ℝ] F) (st : T × T) :
    controlledRemainder X (fun t ↦ S (Y t)) (fun t ↦ S.comp (Y' t)) st =
      S (controlledRemainder X Y Y' st) := by simp [controlledRemainder_apply]

/-- Pushforward of `RoughPath.IsControlledPath` along a continuous $\mathbb{R}$-linear map. -/
theorem IsControlledPath.comp_clm [PseudoMetricSpace T] [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] {α : ℝ≥0} {X : T × T → V} {Y : T → E} {Y' : T → V →L[ℝ] E}
    (h : IsControlledPath α X Y Y') (S : E →L[ℝ] F) :
    IsControlledPath α X (fun t ↦ S (Y t)) (fun t ↦ S.comp (Y' t)) := by
  let _ : SeminormedAddCommGroup (V →L[ℝ] E) := ContinuousLinearMap.toSeminormedAddCommGroup
  let _ : SeminormedAddCommGroup (V →L[ℝ] F) := ContinuousLinearMap.toSeminormedAddCommGroup
  obtain ⟨⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩⟩ := h; refine ⟨⟨‖S‖₊ * C₁, fun s t ↦ ?_⟩, ⟨‖S‖₊ * C₂, fun s t ↦ ?_⟩⟩
  · dsimp only; rw [show S.comp (Y' t) - S.comp (Y' s) = S.comp (Y' t - Y' s) by ext; simp]
    exact (S.opNorm_comp_le _).trans ((mul_le_mul_of_nonneg_left (hC₁ s t)
      (norm_nonneg S)).trans_eq (by simp only [NNReal.coe_mul, coe_nnNorm, mul_assoc]))
  · rw [controlledRemainder_comp_clm]; exact (S.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (hC₂ s t) (norm_nonneg S)).trans_eq
        (by simp only [NNReal.coe_mul, coe_nnNorm, mul_assoc]))

namespace ControlledPath
variable {α : ℝ≥0} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {hab : a ≤ b}
  {X : TwoParamHolderSpace α (Set.Icc a b) V}
/-- Pushforward $(S \circ Y, S \circ Y')$ of $Y \in \mathscr{D}_X^{2\alpha}([a, b], E)$. -/
def mapCLM (Y : ControlledPath α a b hab X E) (S : E →L[ℝ] F) : ControlledPath α a b hab X F :=
  ofIsControlledPath (fun t ↦ S (Y.path t)) (fun t ↦ S.comp (Y.deriv t))
    (Y.isControlledPath.comp_clm S)
section MapCLMAPI
variable (Y : ControlledPath α a b hab X E) (S : E →L[ℝ] F)
/-- Definitional expansion of `ControlledPath.mapCLM`. -/
theorem mapCLM_def : Y.mapCLM S = ofIsControlledPath (fun t ↦ S (Y.path t))
    (fun t ↦ S.comp (Y.deriv t)) (Y.isControlledPath.comp_clm S) := rfl

/-- Underlying trajectory of `ControlledPath.mapCLM`. -/
@[simp, grind =] theorem mapCLM_path : (Y.mapCLM S).path = fun t ↦ S (Y.path t) := rfl

/-- Gubinelli derivative of `ControlledPath.mapCLM`. -/
@[simp, grind =] theorem mapCLM_deriv : (Y.mapCLM S).deriv = fun t ↦ S.comp (Y.deriv t) := rfl

/-- Pointwise evaluation of `(Y.mapCLM S).derivIncrement`. -/
@[simp, grind =] theorem derivIncrement_mapCLM_apply (st : Set.Icc a b × Set.Icc a b) :
    (Y.mapCLM S).derivIncrement st = S.comp (Y.derivIncrement st) := by
  ext v; simp [derivIncrement_apply]

/-- Pointwise evaluation of `(Y.mapCLM S).remainder`. -/
@[simp, grind =] theorem remainder_mapCLM_apply (st : Set.Icc a b × Set.Icc a b) :
    (Y.mapCLM S).remainder st = S (Y.remainder st) := by simp [remainder_apply]

/-- Derivative-increment Hölder norm bound for `ControlledPath.mapCLM`. -/
theorem norm_derivIncrement_mapCLM_le :
    ‖(Y.mapCLM S).derivIncrement‖ ≤ ‖S‖ * ‖Y.derivIncrement‖ :=
  TwoParamHolderSpace.norm_le_of_twoParamHolderWith (C := ‖S‖₊ * ‖Y.derivIncrement‖₊) fun s t ↦ by
    rw [derivIncrement_mapCLM_apply]; exact (S.opNorm_comp_le _).trans
      ((mul_le_mul_of_nonneg_left (Y.derivIncrement.norm_apply_le s t) (norm_nonneg S)).trans_eq
        (by simp only [NNReal.coe_mul, coe_nnNorm, mul_assoc]))

/-- Controlled Taylor remainder Hölder norm bound for `ControlledPath.mapCLM`. -/
theorem norm_remainder_mapCLM_le : ‖(Y.mapCLM S).remainder‖ ≤ ‖S‖ * ‖Y.remainder‖ :=
  TwoParamHolderSpace.norm_le_of_twoParamHolderWith (C := ‖S‖₊ * ‖Y.remainder‖₊) fun s t ↦ by
    rw [remainder_mapCLM_apply]; exact (S.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (Y.remainder.norm_apply_le s t) (norm_nonneg S)).trans_eq
        (by simp only [NNReal.coe_mul, coe_nnNorm, mul_assoc]))

/-- Homogeneous controlled seminorm bound for `ControlledPath.mapCLM`. -/
theorem controlledSeminorm_mapCLM_le :
    (Y.mapCLM S).controlledSeminorm ≤ ‖S‖ * Y.controlledSeminorm := by
  rw [controlledSeminorm_def, controlledSeminorm_def, mul_add]
  exact add_le_add (Y.norm_derivIncrement_mapCLM_le S) (Y.norm_remainder_mapCLM_le S)

/-- Full basepoint-pinned controlled norm bound $\|Y.\mathrm{mapCLM}(S)\| \le \|S\|\,\|Y\|$. -/
theorem norm_mapCLM_le : ‖Y.mapCLM S‖ ≤ ‖S‖ * ‖Y‖ := by
  rw [norm_def, norm_def]; dsimp only [mapCLM_path, mapCLM_deriv]
  linarith [S.le_opNorm (Y.path (controlledBasepoint hab)),
    S.opNorm_comp_le (Y.deriv (controlledBasepoint hab)),
    Y.norm_derivIncrement_mapCLM_le S, Y.norm_remainder_mapCLM_le S]

/-- Negation linearity of `ControlledPath.mapCLM`. -/
@[simp, grind =] theorem mapCLM_neg : (-Y).mapCLM S = -(Y.mapCLM S) := by ext t <;> simp

/-- Real scalar linearity of `ControlledPath.mapCLM`. -/
@[simp, grind =] theorem mapCLM_smul (c : ℝ) : (c • Y).mapCLM S = c • Y.mapCLM S := by
  ext t <;> simp
end MapCLMAPI
/-- Additivity of `ControlledPath.mapCLM`. -/
@[simp, grind =] theorem mapCLM_add (Y₁ Y₂ : ControlledPath α a b hab X E) (S : E →L[ℝ] F) :
    (Y₁ + Y₂).mapCLM S = Y₁.mapCLM S + Y₂.mapCLM S := by ext t <;> simp

/-- Subtraction linearity of `ControlledPath.mapCLM`. -/
@[simp, grind =] theorem mapCLM_sub (Y₁ Y₂ : ControlledPath α a b hab X E) (S : E →L[ℝ] F) :
    (Y₁ - Y₂).mapCLM S = Y₁.mapCLM S - Y₂.mapCLM S := by ext t <;> simp

/-- Pushforward of the zero controlled path vanishes. -/
@[simp, grind =] theorem mapCLM_zero (S : E →L[ℝ] F) :
    (0 : ControlledPath α a b hab X E).mapCLM S = 0 := by ext t <;> simp

/-- Pushforward along the zero continuous linear map vanishes. -/
@[simp, grind =] theorem mapCLM_zero_right (Y : ControlledPath α a b hab X E) :
    Y.mapCLM (0 : E →L[ℝ] F) = 0 := by ext t <;> simp

/-- Pushforward along the identity continuous linear map is the identity. -/
@[simp, grind =] theorem mapCLM_id (Y : ControlledPath α a b hab X E) :
    Y.mapCLM (ContinuousLinearMap.id ℝ E) = Y := by ext t <;> rfl
end ControlledPath
end Pushforward

/-! ### Subinterval restriction of rough paths, controlled paths, and rough integrals -/

section Restriction
/-- Isometric inclusion of `[u, v]` into `[a, b]` when $a \le u$ and $v \le b$. -/
def iccIncl {a b u v : ℝ} (au : a ≤ u) (vb : v ≤ b) (t : Set.Icc u v) : Set.Icc a b :=
  ⟨t.val, au.trans t.property.1, t.property.2.trans vb⟩

/-- Definitional expansion of `RoughPath.iccIncl`. -/
theorem iccIncl_def {a b u v : ℝ} (au : a ≤ u) (vb : v ≤ b) (t : Set.Icc u v) :
    iccIncl au vb t = ⟨t.val, au.trans t.property.1, t.property.2.trans vb⟩ := rfl

/-- Coercion of `RoughPath.iccIncl` to $\mathbb{R}$ preserves the underlying coordinate. -/
@[simp, grind =] theorem coe_iccIncl {a b u v : ℝ} (au : a ≤ u) (vb : v ≤ b) (t : Set.Icc u v) :
    ((iccIncl au vb t : Set.Icc a b) : ℝ) = (t : ℝ) := rfl

namespace TwoParamHolderSpace
variable {γ : ℝ≥0} {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b u v : ℝ}
  (A : TwoParamHolderSpace γ (Set.Icc a b) E) (au : a ≤ u) (vb : v ≤ b)
/-- Restriction of $A \in \mathcal{C}_2^\gamma([a, b], E)$ to $[u, v] \subseteq [a, b]$. -/
noncomputable def restrictIcc : TwoParamHolderSpace γ (Set.Icc u v) E :=
  ofHolderWith ‖A‖₊ (fun pq ↦ A (iccIncl au vb pq.1, iccIncl au vb pq.2)) fun p q ↦ by
    simpa only [coe_nnNorm, Subtype.dist_eq, coe_iccIncl] using
      A.norm_apply_le (iccIncl au vb p) (iccIncl au vb q)

/-- Definitional expansion of `TwoParamHolderSpace.restrictIcc`. -/
theorem restrictIcc_def : A.restrictIcc au vb = ofMem
    (fun pq ↦ A (iccIncl au vb pq.1, iccIncl au vb pq.2))
    (A.restrictIcc au vb).memTwoParamHolder := rfl

/-- Pointwise evaluation of `TwoParamHolderSpace.restrictIcc`. -/
@[simp, grind =] theorem restrictIcc_apply (pq : Set.Icc u v × Set.Icc u v) :
    A.restrictIcc au vb pq = A (iccIncl au vb pq.1, iccIncl au vb pq.2) := rfl

/-- Subinterval restriction does not increase the two-parameter Hölder norm. -/
theorem norm_restrictIcc_le : ‖A.restrictIcc au vb‖ ≤ ‖A‖ :=
  norm_le_of_twoParamHolderWith (C := ‖A‖₊) fun p q ↦ by
    simpa only [restrictIcc_apply, coe_nnNorm, Subtype.dist_eq, coe_iccIncl] using
      A.norm_apply_le (iccIncl au vb p) (iccIncl au vb q)

/-- Subtraction preservation for `TwoParamHolderSpace.restrictIcc`. -/
@[simp, grind =] theorem restrictIcc_sub (A₁ A₂ : TwoParamHolderSpace γ (Set.Icc a b) E)
    (au : a ≤ u) (vb : v ≤ b) :
    (A₁ - A₂).restrictIcc au vb = A₁.restrictIcc au vb - A₂.restrictIcc au vb := by ext pq; simp
end TwoParamHolderSpace

namespace HolderRoughPath
variable {V : Type u} {W : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {B : V →L[ℝ] V →L[ℝ] W} {α : ℝ≥0} {a b u v : ℝ}
  (X : HolderRoughPath B α (Set.Icc a b)) (au : a ≤ u) (vb : v ≤ b)
/-- Restriction of a step-two $\alpha$-Hölder rough path on $[a, b]$ to $[u, v]$. -/
noncomputable def restrict : HolderRoughPath B α (Set.Icc u v) :=
  ⟨(X.val.1.restrictIcc au vb, X.val.2.restrictIcc au vb), fun p r q ↦
    X.property (iccIncl au vb p) (iccIncl au vb r) (iccIncl au vb q)⟩

/-- Definitional expansion of `HolderRoughPath.restrict`. -/
theorem restrict_def : X.restrict au vb = ⟨(X.val.1.restrictIcc au vb, X.val.2.restrictIcc au vb),
    fun p r q ↦ X.property (iccIncl au vb p) (iccIncl au vb r) (iccIncl au vb q)⟩ := rfl

/-- First-level component of `HolderRoughPath.restrict`. -/
@[simp, grind =] theorem fst_restrict : (X.restrict au vb).val.1 = X.val.1.restrictIcc au vb := rfl

/-- Second-level component of `HolderRoughPath.restrict`. -/
@[simp, grind =] theorem snd_restrict : (X.restrict au vb).val.2 = X.val.2.restrictIcc au vb := rfl

/-- Transitivity of `HolderRoughPath.restrict` across nested subintervals. -/
@[simp, grind =] theorem restrict_restrict {p q : ℝ} (up : u ≤ p) (qv : q ≤ v) :
    (X.restrict au vb).restrict up qv = X.restrict (au.trans up) (qv.trans vb) :=
  Subtype.ext (Prod.ext (TwoParamHolderSpace.ext fun _ ↦ rfl)
    (TwoParamHolderSpace.ext fun _ ↦ rfl))
end HolderRoughPath

namespace ControlledPath
variable {α : ℝ≥0} {V : Type u} {E : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {a b u v : ℝ} {hab : a ≤ b}
  {X : TwoParamHolderSpace α (Set.Icc a b) V} (Y : ControlledPath α a b hab X E)
  (au : a ≤ u) (huv : u ≤ v) (vb : v ≤ b)
/-- Subinterval restriction of $Y \in \mathscr{D}_X^{2\alpha}([a, b], E)$ to $[u, v]$. -/
noncomputable def restrict : ControlledPath α u v huv (X.restrictIcc au vb) E :=
  ofIsControlledPath (X := X.restrictIcc au vb) (fun t ↦ Y.path (iccIncl au vb t))
    (fun t ↦ Y.deriv (iccIncl au vb t)) ⟨(Y.derivIncrement.restrictIcc au vb).memTwoParamHolder,
      (Y.remainder.restrictIcc au vb).memTwoParamHolder⟩

/-- Definitional expansion of `ControlledPath.restrict`. -/
theorem restrict_def : Y.restrict au huv vb = ofIsControlledPath (X := X.restrictIcc au vb)
    (fun t ↦ Y.path (iccIncl au vb t)) (fun t ↦ Y.deriv (iccIncl au vb t))
    ⟨(Y.derivIncrement.restrictIcc au vb).memTwoParamHolder,
      (Y.remainder.restrictIcc au vb).memTwoParamHolder⟩ := rfl

/-- Underlying trajectory of `ControlledPath.restrict`. -/
@[simp, grind =] theorem restrict_path :
    (Y.restrict au huv vb).path = fun t ↦ Y.path (iccIncl au vb t) := rfl

/-- Gubinelli derivative of `ControlledPath.restrict`. -/
@[simp, grind =] theorem restrict_deriv :
    (Y.restrict au huv vb).deriv = fun t ↦ Y.deriv (iccIncl au vb t) := rfl

/-- Derivative increment of `ControlledPath.restrict`. -/
@[simp, grind =] theorem derivIncrement_restrict :
    (Y.restrict au huv vb).derivIncrement = Y.derivIncrement.restrictIcc au vb := by ext pq; rfl

/-- Controlled Taylor remainder of `ControlledPath.restrict`. -/
@[simp, grind =] theorem remainder_restrict :
    (Y.restrict au huv vb).remainder = Y.remainder.restrictIcc au vb := by ext pq; rfl

/-- Commutativity of `ControlledPath.restrict` with `ControlledPath.mapCLM`. -/
@[simp, grind =] theorem mapCLM_restrict {F : Type x} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : E →L[ℝ] F) : (Y.restrict au huv vb).mapCLM S = (Y.mapCLM S).restrict au huv vb := by
  ext t <;> rfl

/-- Transitivity of `ControlledPath.restrict` across nested subintervals. -/
@[simp, grind =] theorem restrict_restrict {p q : ℝ} (up : u ≤ p) (hpq : p ≤ q) (qv : q ≤ v) :
    (Y.restrict au huv vb).restrict up hpq qv =
      Y.restrict (au.trans up) hpq (qv.trans vb) := by ext t <;> rfl
end ControlledPath

private lemma sewingMap_congr_Icc {E : Type*} [TopologicalSpace E] [AddCommGroup E] {u v : ℝ}
    {Ξ₁ Ξ₂ : ℝ × ℝ → E} (h : ∀ x ∈ Set.Icc u v, ∀ y ∈ Set.Icc u v, Ξ₁ (x, y) = Ξ₂ (x, y))
    {s t : ℝ} (hs : s ∈ Set.Icc u v) (ht : t ∈ Set.Icc u v) :
    sewingMap Ξ₁ (s, t) = sewingMap Ξ₂ (s, t) := by
  have hd : ∀ ⦃p q : ℝ⦄, p ∈ Set.Icc u v → q ∈ Set.Icc u v → p ≤ q →
      (fun n ↦ dyadicGermSum n Ξ₁ (p, q)) = fun n ↦ dyadicGermSum n Ξ₂ (p, q) :=
    fun p q hp hq hpq ↦ funext fun n ↦ by
      simp only [dyadicGermSum_apply, partitionGermSum_def]
      exact Finset.sum_congr rfl fun i _ ↦ h _
        ((convex_Icc u v).ordConnected.out hp hq
          (dyadicInterpNode_mem_Icc n hpq (Fin.castSucc i)))
        _ ((convex_Icc u v).ordConnected.out hp hq (dyadicInterpNode_mem_Icc n hpq (Fin.succ i)))
  rw [sewingMap_def, sewingMap_def]; dsimp only; by_cases hst : s ≤ t
  · rw [ite_eq_left hst, ite_eq_left hst, hd hs ht hst]
  · rw [ite_eq_right hst, ite_eq_right hst, hd ht hs (le_of_not_ge hst)]

section RoughIntegralRestrict
variable {V : Type u} {W : Type v} {F : Type x}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {B : V →L[ℝ] V →L[ℝ] W} {α : ℝ≥0}
/-- Subinterval restriction invariance of `RoughPath.roughIntegral` on $[u, v]$. -/
theorem roughIntegral_restrict {a b u v : ℝ} {hab : a ≤ b} (au : a ≤ u) (huv : u ≤ v) (vb : v ≤ b)
    (X : HolderRoughPath B α (Set.Icc a b)) (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (Y : ControlledPath α a b hab X.val.1 (V →L[ℝ] F)) (p q : Set.Icc u v) :
    roughIntegral huv (X.restrict au vb) Λ (Y.restrict au huv vb) (p, q) =
      roughIntegral hab X Λ Y (iccIncl au vb p, iccIncl au vb q) := by
  simp only [roughIntegral_apply, coe_iccIncl]
  exact sewingMap_congr_Icc (fun x hx y hy ↦ (roughGerm_coe huv (X.restrict au vb) Λ
    (Y.restrict au huv vb) ⟨x, hx⟩ ⟨y, hy⟩).trans (roughGerm_coe hab X Λ Y
    ⟨x, au.trans hx.1, hx.2.trans vb⟩ ⟨y, au.trans hy.1, hy.2.trans vb⟩).symm) p.property q.property

/-- Unconditional diagonal vanishing of `RoughPath.roughIntegral`. -/
@[grind =] theorem roughIntegral_self {a b : ℝ} (hab : a ≤ b)
    (X : HolderRoughPath B α (Set.Icc a b)) (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (Y : ControlledPath α a b hab X.val.1 (V →L[ℝ] F)) (t : Set.Icc a b) :
    roughIntegral hab X Λ Y (t, t) = 0 := by
  rw [roughIntegral_apply]; refine sewingMap_of_tendsto_of_le le_rfl ?_
  have h0 : ∀ n, dyadicGermSum n (roughGerm hab X Λ Y) ((t : ℝ), (t : ℝ)) = 0 := fun n ↦ by
    simp only [dyadicGermSum_apply, partitionGermSum_def]
    exact Finset.sum_eq_zero fun _ _ ↦ by simp [dyadicInterpNode_apply]
  simp_rw [h0]; exact tendsto_const_nhds
end RoughIntegralRestrict
end Restriction

/-! ### Binary gluing of controlled rough paths -/

namespace ControlledPath
variable {α : ℝ≥0} {V : Type u} {E : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {a c b : ℝ}

private lemma dist_Icc_of_le {u v : ℝ} {s t : Set.Icc u v} (h : (s : ℝ) ≤ t) :
    dist s t = (t : ℝ) - s := by
  rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]

private lemma rpow_mul_rpow_le_two_mul {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxz : x ≤ z)
    (hyz : y ≤ z) (α : ℝ≥0) : x ^ (α : ℝ) * y ^ (α : ℝ) ≤ z ^ ((2 * α : ℝ≥0) : ℝ) := by
  have hz : 0 ≤ z := hx.trans hxz
  refine (mul_le_mul (Real.rpow_le_rpow hx hxz α.coe_nonneg)
    (Real.rpow_le_rpow hy hyz α.coe_nonneg) (Real.rpow_nonneg hy _)
    (Real.rpow_nonneg hz _)).trans_eq ?_
  rw [NNReal.coe_mul, NNReal.coe_ofNat, Real.rpow_mul hz, Real.rpow_two, sq, Real.mul_rpow hz hz]

private noncomputable def gluePath {G : Type*} (c : ℝ) (f₁ : Set.Icc a c → G)
    (f₂ : Set.Icc c b → G) (t : Set.Icc a b) : G :=
  let _ := Classical.propDecidable
  if ht : (t : ℝ) ≤
      c then f₁ ⟨t.val, t.property.1, ht⟩ else f₂ ⟨t.val, le_of_not_ge ht, t.property.2⟩

private lemma gluePath_of_le {G : Type*} {f₁ : Set.Icc a c → G} {f₂ : Set.Icc c b → G}
    (t : Set.Icc a b) (ht : (t : ℝ) ≤ c) : gluePath c f₁ f₂ t = f₁ ⟨t.val, t.property.1, ht⟩ :=
  dite_eq_left_of_eq_true (eq_true ht)

private lemma gluePath_of_ge {G : Type*} (hac : a ≤ c) (hcb : c ≤ b) {f₁ : Set.Icc a c → G}
    {f₂ : Set.Icc c b → G} (hm : f₁ ⟨c, hac, le_rfl⟩ = f₂ ⟨c, le_rfl, hcb⟩)
    (t : Set.Icc a b) (ht : c ≤ (t : ℝ)) : gluePath c f₁ f₂ t = f₂ ⟨t.val, ht, t.property.2⟩ := by
  rcases t with ⟨t, ha, hb⟩
  dsimp only [gluePath]; split_ifs with hle
  · obtain rfl : t = c := le_antisymm hle ht
    exact hm
  · rfl

private lemma glue_holder_bounds (hac : a ≤ c) (hcb : c ≤ b)
    {X : TwoParamHolderSpace α (Set.Icc a b) V}
    (hX : ∀ s u t : Set.Icc a b, X (s, t) = X (s, u) + X (u, t))
    (Y₁ : ControlledPath α a c hac (X.restrictIcc le_rfl hcb) E)
    (Y₂ : ControlledPath α c b hcb (X.restrictIcc hac le_rfl) E)
    (hpath : Y₁.path ⟨c, hac, le_rfl⟩ = Y₂.path ⟨c, le_rfl, hcb⟩)
    (hderiv : Y₁.deriv ⟨c, hac, le_rfl⟩ = Y₂.deriv ⟨c, le_rfl, hcb⟩) :
    TwoParamHolderWith (‖Y₁.derivIncrement‖₊ + ‖Y₂.derivIncrement‖₊) α
        (fun st : Set.Icc a b × Set.Icc a b ↦
          gluePath c Y₁.deriv Y₂.deriv st.2 - gluePath c Y₁.deriv Y₂.deriv st.1) ∧
      TwoParamHolderWith
        (‖Y₁.remainder‖₊ + ‖Y₂.remainder‖₊ + (‖Y₁.derivIncrement‖₊ + ‖Y₂.derivIncrement‖₊) * ‖X‖₊)
        (2 * α) (controlledRemainder X (gluePath c Y₁.path Y₂.path)
          (gluePath c Y₁.deriv Y₂.deriv)) := by
  let _ : NormedAddCommGroup (V →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  let y := gluePath c Y₁.path Y₂.path; let y' := gluePath c Y₁.deriv Y₂.deriv
  let c' : Set.Icc a b := ⟨c, hac, hcb⟩
  let c₁ : Set.Icc a c := ⟨c, hac, le_rfl⟩; let c₂ : Set.Icc c b := ⟨c, le_rfl, hcb⟩
  have hord : ∀ s t : Set.Icc a b, (s : ℝ) ≤ t → ‖y' t - y' s‖ ≤
      (‖Y₁.derivIncrement‖ + ‖Y₂.derivIncrement‖) * dist s t ^ (α : ℝ) := by
    intro s t hst; dsimp only [y']; rcases le_total (t : ℝ) c with ht | ht
    · rw [gluePath_of_le s (hst.trans ht), gluePath_of_le t ht]
      exact (Y₁.derivIncrement.norm_apply_le ⟨s.val, s.property.1, hst.trans ht⟩ ⟨t.val,
          t.property.1, ht⟩).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _))
          (Real.rpow_nonneg dist_nonneg _))
    · rcases le_total c (s : ℝ) with hs | hs
      · rw [gluePath_of_ge hac hcb hderiv s hs, gluePath_of_ge hac hcb hderiv t ht]
        exact (Y₂.derivIncrement.norm_apply_le ⟨s.val, hs, s.property.2⟩ ⟨t.val, ht,
            t.property.2⟩).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _))
            (Real.rpow_nonneg dist_nonneg _))
      · let s₁ : Set.Icc a c := ⟨s.val, s.property.1, hs⟩; let t₂ : Set.Icc c b :=
          ⟨t.val, ht, t.property.2⟩
        have hd1 : dist c₂ t₂ ≤ dist s t := by rw [dist_Icc_of_le ht, dist_Icc_of_le hst]; linarith
        have hd2 : dist s₁ c₁ ≤ dist s t := by rw [dist_Icc_of_le hs, dist_Icc_of_le hst]; linarith
        rw [show gluePath c Y₁.deriv Y₂.deriv t - gluePath c Y₁.deriv Y₂.deriv s =
            Y₂.derivIncrement (c₂, t₂) + Y₁.derivIncrement (s₁, c₁) by
          rw [gluePath_of_ge hac hcb hderiv t ht, gluePath_of_le s hs, derivIncrement_apply,
            derivIncrement_apply, hderiv]; abel]
        exact ((norm_add_le _ _).trans (add_le_add
          ((Y₂.derivIncrement.norm_apply_le c₂ t₂).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow dist_nonneg hd1 α.coe_nonneg) (norm_nonneg _)))
          ((Y₁.derivIncrement.norm_apply_le s₁ c₁).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow dist_nonneg hd2 α.coe_nonneg)
              (norm_nonneg _))))).trans_eq (by ring)
  have hderiv_bd : TwoParamHolderWith (‖Y₁.derivIncrement‖₊ + ‖Y₂.derivIncrement‖₊) α
      (fun st : Set.Icc a b × Set.Icc a b ↦ y' st.2 - y' st.1) := fun s t ↦ by
    change ‖y' t - y' s‖ ≤ ((‖Y₁.derivIncrement‖₊ + ‖Y₂.derivIncrement‖₊ : ℝ≥0) : ℝ) * _
    push_cast; rcases le_total (s : ℝ) t with hst | hts
    · exact hord s t hst
    · rw [← norm_neg, neg_sub, dist_comm]; exact hord t s hts
  refine ⟨hderiv_bd, fun s t ↦ ?_⟩; push_cast
  let Ctot : ℝ := ‖Y₁.remainder‖ + ‖Y₂.remainder‖ +
    (‖Y₁.derivIncrement‖ + ‖Y₂.derivIncrement‖) * ‖X‖
  change ‖controlledRemainder X y y' (s, t)‖ ≤ Ctot * dist s t ^ ((2 * α : ℝ≥0) : ℝ)
  have hL : ∀ (p q : Set.Icc a b) (hp : (p : ℝ) ≤ c) (hq : (q : ℝ) ≤ c),
      ‖controlledRemainder X y y' (p, q)‖ ≤ ‖Y₁.remainder‖ * dist p q ^ ((2 * α : ℝ≥0) : ℝ) :=
    fun p q hp hq ↦ by
      rw [controlledRemainder_apply]; dsimp only [y, y']
      rw [gluePath_of_le p hp, gluePath_of_le q hq, gluePath_of_le p hp]
      exact Y₁.remainder.norm_apply_le ⟨p.val, p.property.1, hp⟩ ⟨q.val, q.property.1, hq⟩
  have hR : ∀ (p q : Set.Icc a b) (hp : c ≤ (p : ℝ)) (hq : c ≤ (q : ℝ)),
      ‖controlledRemainder X y y' (p, q)‖ ≤ ‖Y₂.remainder‖ * dist p q ^ ((2 * α : ℝ≥0) : ℝ) :=
    fun p q hp hq ↦ by
      rw [controlledRemainder_apply]; dsimp only [y, y']
      rw [gluePath_of_ge hac hcb hpath p hp, gluePath_of_ge hac hcb hpath q hq,
        gluePath_of_ge hac hcb hderiv p hp]
      exact Y₂.remainder.norm_apply_le ⟨p.val, hp, p.property.2⟩ ⟨q.val, hq, q.property.2⟩
  have hcross : dist s c' ≤ dist s t → dist c' t ≤ dist s t →
      ‖controlledRemainder X y y' (s, c')‖ + ‖controlledRemainder X y y' (c', t)‖ ≤
        (‖Y₁.remainder‖ + ‖Y₂.remainder‖) * dist s t ^ ((2 * α : ℝ≥0) : ℝ) →
      ‖controlledRemainder X y y' (s, t)‖ ≤ Ctot * dist s t ^ ((2 * α : ℝ≥0) : ℝ) := by
    intro hd1 hd2 hsum
    have hsplit : controlledRemainder X y y' (s, t) = controlledRemainder X y y' (s, c') +
        controlledRemainder X y y' (c', t) + (y' c' - y' s) (X (c', t)) := by
      simp only [controlledRemainder_apply, hX s c' t, map_add, sub_apply]; abel
    have hd' := hderiv_bd s c'; push_cast at hd'
    have hterm : ‖(y' c' - y' s) (X (c', t))‖ ≤
        (‖Y₁.derivIncrement‖ + ‖Y₂.derivIncrement‖) * ‖X‖ * dist s t ^ ((2 * α : ℝ≥0) : ℝ) :=
      (((y' c' - y' s).le_opNorm _).trans (mul_le_mul hd' (X.norm_apply_le c' t)
        (norm_nonneg _) (by positivity))).trans ((mul_le_mul_of_nonneg_left
          (rpow_mul_rpow_le_two_mul dist_nonneg dist_nonneg hd1 hd2 α)
          (by positivity : 0 ≤ (‖Y₁.derivIncrement‖ + ‖Y₂.derivIncrement‖) * ‖X‖)).trans_eq'
            (by ring))
    rw [hsplit]; exact ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans hsum) hterm)).trans_eq (by dsimp [Ctot]; ring)
  have hmul_nn : 0 ≤ (‖Y₁.derivIncrement‖ + ‖Y₂.derivIncrement‖) * ‖X‖ := by positivity
  rcases le_total (s : ℝ) c with hs | hs <;> rcases le_total (t : ℝ) c with ht | ht
  · exact (hL s t hs ht).trans (mul_le_mul_of_nonneg_right
      (by dsimp [Ctot]; linarith [norm_nonneg Y₂.remainder]) (Real.rpow_nonneg dist_nonneg _))
  · have hd1 : dist s c' ≤ dist s t := by
      rw [dist_Icc_of_le (s := s) (t := c') hs, dist_Icc_of_le (hs.trans ht)]; linarith
    have hd2 : dist c' t ≤ dist s t := by
      rw [dist_Icc_of_le (s := c') (t := t) ht, dist_Icc_of_le (hs.trans ht)]; linarith
    exact hcross hd1 hd2 ((add_le_add ((hL s c' hs le_rfl).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg hd1 (2 * α).coe_nonneg) (norm_nonneg _)))
      ((hR c' t le_rfl ht).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg hd2 (2 * α).coe_nonneg)
          (norm_nonneg _)))).trans_eq (by ring))
  · have hd1 : dist s c' ≤ dist s t := by
      rw [dist_comm s c', dist_Icc_of_le (s := c') hs, dist_comm s t,
        dist_Icc_of_le (ht.trans hs)]; linarith
    have hd2 : dist c' t ≤ dist s t := by
      rw [dist_comm c' t, dist_Icc_of_le (t := c') ht, dist_comm s t,
        dist_Icc_of_le (ht.trans hs)]; linarith
    exact hcross hd1 hd2 ((add_le_add ((hR s c' hs le_rfl).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg hd1 (2 * α).coe_nonneg) (norm_nonneg _)))
      ((hL c' t le_rfl ht).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg hd2 (2 * α).coe_nonneg)
          (norm_nonneg _)))).trans_eq (by ring))
  · exact (hR s t hs ht).trans (mul_le_mul_of_nonneg_right
      (by dsimp [Ctot]; linarith [norm_nonneg Y₁.remainder]) (Real.rpow_nonneg dist_nonneg _))

/-- Binary gluing of $Y_1 \in \mathscr{D}_X^{2\alpha}([a, c], E)$ and
$Y_2 \in \mathscr{D}_X^{2\alpha}([c, b], E)$ across $a \le c \le b$ when values match at $c$. -/
noncomputable def glue {hab : a ≤ b} (hac : a ≤ c) (hcb : c ≤ b)
    {X : TwoParamHolderSpace α (Set.Icc a b) V}
    (hX : ∀ s u t : Set.Icc a b, X (s, t) = X (s, u) + X (u, t))
    (Y₁ : ControlledPath α a c hac (X.restrictIcc le_rfl hcb) E)
    (Y₂ : ControlledPath α c b hcb (X.restrictIcc hac le_rfl) E)
    (hpath : Y₁.path ⟨c, hac, le_rfl⟩ = Y₂.path ⟨c, le_rfl, hcb⟩)
    (hderiv : Y₁.deriv ⟨c, hac, le_rfl⟩ = Y₂.deriv ⟨c, le_rfl, hcb⟩) :
    ControlledPath α a b hab X E :=
  ofIsControlledPath
    (fun t ↦ let _ := Classical.propDecidable
      if ht : (t : ℝ) ≤ c then Y₁.path ⟨t.val, t.property.1, ht⟩
      else Y₂.path ⟨t.val, le_of_not_ge ht, t.property.2⟩)
    (fun t ↦ let _ := Classical.propDecidable
      if ht : (t : ℝ) ≤ c then Y₁.deriv ⟨t.val, t.property.1, ht⟩
      else Y₂.deriv ⟨t.val, le_of_not_ge ht, t.property.2⟩)
    (by obtain ⟨h1, h2⟩ := glue_holder_bounds hac hcb hX Y₁ Y₂ hpath hderiv
        exact ⟨h1.memTwoParamHolder, h2.memTwoParamHolder⟩)

section GlueAPI
variable {hab : a ≤ b} (hac : a ≤ c) (hcb : c ≤ b) {X : TwoParamHolderSpace α (Set.Icc a b) V}
  (hX : ∀ s u t : Set.Icc a b, X (s, t) = X (s, u) + X (u, t))
  (Y₁ : ControlledPath α a c hac (X.restrictIcc le_rfl hcb) E)
  (Y₂ : ControlledPath α c b hcb (X.restrictIcc hac le_rfl) E)
  (hpath : Y₁.path ⟨c, hac, le_rfl⟩ = Y₂.path ⟨c, le_rfl, hcb⟩)
  (hderiv : Y₁.deriv ⟨c, hac, le_rfl⟩ = Y₂.deriv ⟨c, le_rfl, hcb⟩)
/-- Evaluation of `(ControlledPath.glue ...).path` on $t \le c$. -/
theorem glue_path_of_le (t : Set.Icc a b) (ht : (t : ℝ) ≤ c) :
    (glue (hab := hab) hac hcb hX Y₁ Y₂ hpath hderiv).path t = Y₁.path ⟨t.val, t.property.1, ht⟩ :=
  gluePath_of_le t ht

/-- Evaluation of `(ControlledPath.glue ...).path` on $c \le t$. -/
theorem glue_path_of_ge (t : Set.Icc a b) (ht : c ≤ (t : ℝ)) :
    (glue (hab := hab) hac hcb hX Y₁ Y₂ hpath hderiv).path t = Y₂.path ⟨t.val, ht, t.property.2⟩ :=
  gluePath_of_ge hac hcb hpath t ht

/-- Evaluation of `(ControlledPath.glue ...).deriv` on $t \le c$. -/
theorem glue_deriv_of_le (t : Set.Icc a b) (ht : (t : ℝ) ≤ c) :
    (glue (hab := hab) hac hcb hX Y₁ Y₂ hpath hderiv).deriv t =
        Y₁.deriv ⟨t.val, t.property.1, ht⟩ :=
  gluePath_of_le t ht

/-- Evaluation of `(ControlledPath.glue ...).deriv` on $c \le t$. -/
theorem glue_deriv_of_ge (t : Set.Icc a b) (ht : c ≤ (t : ℝ)) :
    (glue (hab := hab) hac hcb hX Y₁ Y₂ hpath hderiv).deriv t =
        Y₂.deriv ⟨t.val, ht, t.property.2⟩ :=
  gluePath_of_ge hac hcb hderiv t ht

/-- Restricting `ControlledPath.glue` to $[a, c]$ recovers $Y_1$. -/
@[simp, grind =] theorem restrict_glue_left :
    (glue (hab := hab) hac hcb hX Y₁ Y₂ hpath hderiv).restrict le_rfl hac hcb = Y₁ :=
  ControlledPath.ext (funext fun t ↦ glue_path_of_le (hab := hab) hac hcb hX Y₁ Y₂ hpath hderiv
    (iccIncl le_rfl hcb t) t.property.2) (funext fun t ↦ glue_deriv_of_le (hab :=
        hab) hac hcb hX Y₁ Y₂
      hpath hderiv (iccIncl le_rfl hcb t) t.property.2)

/-- Restricting `ControlledPath.glue` to $[c, b]$ recovers $Y_2$. -/
@[simp, grind =] theorem restrict_glue_right :
    (glue (hab := hab) hac hcb hX Y₁ Y₂ hpath hderiv).restrict hac hcb le_rfl = Y₂ :=
  ControlledPath.ext (funext fun t ↦ glue_path_of_ge (hab := hab) hac hcb hX Y₁ Y₂ hpath hderiv
    (iccIncl hac le_rfl t) t.property.1) (funext fun t ↦ glue_deriv_of_ge (hab :=
        hab) hac hcb hX Y₁ Y₂
      hpath hderiv (iccIncl hac le_rfl t) t.property.1)

/-- Subadditive derivative-increment norm bound for `ControlledPath.glue`. -/
theorem norm_derivIncrement_glue_le :
    ‖(glue (hab := hab) hac hcb hX Y₁ Y₂ hpath hderiv).derivIncrement‖ ≤
      ‖Y₁.derivIncrement‖ + ‖Y₂.derivIncrement‖ := by
  let _ : NormedAddCommGroup (V →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  exact (TwoParamHolderSpace.norm_le_of_twoParamHolderWith
    (fun s t ↦ (glue_holder_bounds hac hcb hX Y₁ Y₂ hpath hderiv).1 s t)).trans_eq
    (by simp only [NNReal.coe_add, coe_nnNorm])

/-- Controlled remainder norm bound for `ControlledPath.glue`. -/
theorem norm_remainder_glue_le :
    ‖(glue (hab := hab) hac hcb hX Y₁ Y₂ hpath hderiv).remainder‖ ≤
      ‖Y₁.remainder‖ + ‖Y₂.remainder‖ + (‖Y₁.derivIncrement‖ + ‖Y₂.derivIncrement‖) * ‖X‖ := by
  let _ : NormedAddCommGroup (V →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  exact (TwoParamHolderSpace.norm_le_of_twoParamHolderWith
    (fun s t ↦ (glue_holder_bounds hac hcb hX Y₁ Y₂ hpath hderiv).2 s t)).trans_eq
    (by simp only [NNReal.coe_add, NNReal.coe_mul, coe_nnNorm])
end GlueAPI

/-- Gluing the restrictions of a controlled path $D$ on $[a, c]$ and $[c, b]$ recovers $D$. -/
theorem glue_restrict_self {hab : a ≤ b} (hac : a ≤ c) (hcb : c ≤ b)
    {X : TwoParamHolderSpace α (Set.Icc a b) V}
    (hX : ∀ s u t : Set.Icc a b, X (s, t) = X (s, u) + X (u, t))
    (D : ControlledPath α a b hab X E) :
    glue (hab := hab) hac hcb hX
      (D.restrict le_rfl hac hcb) (D.restrict hac hcb le_rfl) rfl rfl = D := by
  let Y₁ := D.restrict le_rfl hac hcb; let Y₂ := D.restrict hac hcb le_rfl
  refine ControlledPath.ext (funext fun t ↦ ?_) (funext fun t ↦ ?_)
  · rcases le_total (t : ℝ) c with ht | ht
    · exact glue_path_of_le hac hcb hX Y₁ Y₂ rfl rfl t ht
    · exact glue_path_of_ge hac hcb hX Y₁ Y₂ rfl rfl t ht
  · rcases le_total (t : ℝ) c with ht | ht
    · exact glue_deriv_of_le hac hcb hX Y₁ Y₂ rfl rfl t ht
    · exact glue_deriv_of_ge hac hcb hX Y₁ Y₂ rfl rfl t ht

end ControlledPath
end RoughPath
