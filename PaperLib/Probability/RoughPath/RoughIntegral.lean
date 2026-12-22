module

public import PaperLib.Probability.RoughPath.ControlledPath
public import PaperLib.Probability.RoughPath.Sewing
public import PaperLib.Topology.ConstrainedRoughPaths.LevelSet
public import PaperLib.Topology.ConstrainedRoughPaths.RoughPathSpace

/-!
# Enhanced Rough Germs, Gubinelli's Rough Integration Theorem, and Rough Integration by Parts

Gubinelli's rough path integral for controlled rough paths against step-two inhomogeneous
$\alpha$-Hölder rough paths on $[a, b]$ ($a \le b$): exact coboundary cancellation, $3\alpha$
rough sewing ($\alpha > 1/3$), continuous $\mathbb{R}$-linear closure of $\mathscr{D}_X^{2\alpha}$,
and scalar rough integration of anchored traces with geometric integration by parts and Itô
correction.

## Main declarations

- `RoughPath.coe_projIcc_eq_min_max`, `RoughPath.roughGerm`, `RoughPath.roughIntegral`,
  `RoughPath.roughIntegralPath`: metric projection, enhanced rough germ, and rough integral.
- `RoughPath.germCoboundary_roughGerm_coe`, `RoughPath.roughCoboundaryConst`,
  `RoughPath.norm_germCoboundary_roughGerm_le`, `RoughPath.norm_roughGerm_add_swap_le`:
  exact unordered coboundary formula, coboundary constant, and $(t - s)^{3\alpha}$ bounds.
- `RoughPath.roughIntegral_add_chasles`, `RoughPath.norm_roughIntegral_sub_le_of_le`,
  `RoughPath.norm_roughIntegral_sub_le`, `RoughPath.isControlledPath_roughIntegralPath`,
  `RoughPath.roughIntegralControlled`, `RoughPath.roughIntegralCLM`: Chasles additivity, linearity,
  ordered and two-sided $3\alpha$ bounds, controlled closure, and continuous linear integration.
- `RoughPath.scalarRoughContraction`, `RoughPath.anchoredTraceControlledPath`,
  `RoughPath.roughIntegral_anchoredTraceControlledPath`,
  `RoughPath.roughIntegral_anchoredTraceControlledPath_of_isGeometricStepTwo`,
  `RoughPath.roughIntegral_anchoredTraceControlledPath_of_ito`: scalar contraction, anchored trace
  controlled path, exact integral ($\alpha \ge 0$), geometric IBP, and Itô correction.
-/

@[expose] public section

open scoped NNReal

namespace RoughPath

/-- Scoped operator seminorm shortcut on
$\mathcal{L}(\mathcal{L}(V, \mathcal{L}(V, F)), \mathcal{L}(W, F))$. -/
noncomputable scoped instance instSeminormedAddCommGroupContractionCLM {V W F : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] :
    SeminormedAddCommGroup ((V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F)) :=
  let _ : SeminormedAddCommGroup (V →L[ℝ] F) := ContinuousLinearMap.toSeminormedAddCommGroup
  let _ : NormedSpace ℝ (V →L[ℝ] F) := ContinuousLinearMap.toNormedSpace
  let _ : SeminormedAddCommGroup (V →L[ℝ] V →L[ℝ] F) := ContinuousLinearMap.toSeminormedAddCommGroup
  let _ : NormedSpace ℝ (V →L[ℝ] V →L[ℝ] F) := ContinuousLinearMap.toNormedSpace
  let _ : SeminormedAddCommGroup (W →L[ℝ] F) := ContinuousLinearMap.toSeminormedAddCommGroup
  let _ : NormedSpace ℝ (W →L[ℝ] F) := ContinuousLinearMap.toNormedSpace
  ContinuousLinearMap.toSeminormedAddCommGroup

private theorem norm_contraction_apply_le {V W F : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F)) (Φ : V →L[ℝ] V →L[ℝ] F) (w : W) :
    let _ : SeminormedAddCommGroup (V →L[ℝ] F) := ContinuousLinearMap.toSeminormedAddCommGroup
    let _ : NormedSpace ℝ (V →L[ℝ] F) := ContinuousLinearMap.toNormedSpace
    let _ : SeminormedAddCommGroup (V →L[ℝ] V →L[ℝ] F) :=
      ContinuousLinearMap.toSeminormedAddCommGroup
    ‖Λ Φ w‖ ≤ ‖Λ‖ * ‖Φ‖ * ‖w‖ := by
  let _ : SeminormedAddCommGroup (V →L[ℝ] F) := ContinuousLinearMap.toSeminormedAddCommGroup
  let _ : NormedSpace ℝ (V →L[ℝ] F) := ContinuousLinearMap.toNormedSpace
  let _ : SeminormedAddCommGroup (V →L[ℝ] V →L[ℝ] F) := ContinuousLinearMap.toSeminormedAddCommGroup
  let _ : NormedSpace ℝ (V →L[ℝ] V →L[ℝ] F) := ContinuousLinearMap.toNormedSpace
  let _ : SeminormedAddCommGroup (W →L[ℝ] F) := ContinuousLinearMap.toSeminormedAddCommGroup
  let _ : NormedSpace ℝ (W →L[ℝ] F) := ContinuousLinearMap.toNormedSpace
  exact ((Λ Φ).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm Λ Φ) (norm_nonneg w))

/-- Metric projection `Set.projIcc a b hab` agrees with $\min(\max(t, a), b)$. -/
theorem coe_projIcc_eq_min_max {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    (Set.projIcc a b hab t : ℝ) = min (max t a) b := by
  rw [Set.coe_projIcc]
  rcases le_total t a with hta | hat
  · rw [min_eq_right (hta.trans hab), max_eq_left hta, max_eq_right hta, min_eq_left hab]
  · rcases le_total t b with htb | hbt
    · rw [min_eq_right htb, max_eq_right hat, max_eq_left hat, min_eq_left htb]
    · rw [min_eq_left hbt, max_eq_right hab, max_eq_left hat, min_eq_right hbt]

section RoughGermAndCoboundary
variable {V W F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a b : ℝ} {B : V →L[ℝ] V →L[ℝ] W} {α : ℝ≥0}
/-- Gubinelli's enhanced rough germ $\Xi_{\mathbf{X}, \Lambda, Y, Y'}$, extended via `projIcc`. -/
noncomputable def roughGerm (hab : a ≤ b) (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (Y : ControlledPath α a b hab X.val.1 (V →L[ℝ] F)) (st : ℝ × ℝ) : F :=
  Y.path (Set.projIcc a b hab st.1) (X.val.1 (Set.projIcc a b hab st.1, Set.projIcc a b hab st.2)) +
    Λ (Y.deriv (Set.projIcc a b hab st.1))
      (X.val.2 (Set.projIcc a b hab st.1, Set.projIcc a b hab st.2))

/-- Definitional expansion of `RoughPath.roughGerm`. -/
theorem roughGerm_def (hab : a ≤ b) (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F)) (Y : ControlledPath α a b hab X.val.1 (V →L[ℝ] F)) :
    roughGerm hab X Λ Y = fun st : ℝ × ℝ ↦
      Y.path (Set.projIcc a b hab st.1)
          (X.val.1 (Set.projIcc a b hab st.1, Set.projIcc a b hab st.2)) +
        Λ (Y.deriv (Set.projIcc a b hab st.1))
          (X.val.2 (Set.projIcc a b hab st.1, Set.projIcc a b hab st.2)) := rfl

/-- Pointwise evaluation of `RoughPath.roughGerm` on $\mathbb{R} \times \mathbb{R}$. -/
theorem roughGerm_apply (hab : a ≤ b) (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F)) (Y : ControlledPath α a b hab X.val.1 (V →L[ℝ] F))
    (st : ℝ × ℝ) : roughGerm hab X Λ Y st =
      Y.path (Set.projIcc a b hab st.1)
          (X.val.1 (Set.projIcc a b hab st.1, Set.projIcc a b hab st.2)) +
        Λ (Y.deriv (Set.projIcc a b hab st.1))
          (X.val.2 (Set.projIcc a b hab st.1, Set.projIcc a b hab st.2)) := rfl

/-- Evaluation of `RoughPath.roughGerm` at coerced points `(s, t) ∈ [a, b] × [a, b]`. -/
@[simp, grind =] theorem roughGerm_coe (hab : a ≤ b) (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F)) (Y : ControlledPath α a b hab X.val.1 (V →L[ℝ] F))
    (s t : Set.Icc a b) : roughGerm hab X Λ Y ((s : ℝ), (t : ℝ)) =
      Y.path s (X.val.1 (s, t)) + Λ (Y.deriv s) (X.val.2 (s, t)) := by
  simp only [roughGerm_apply, Set.projIcc_val]

/-- Every enhanced rough germ vanishes along the diagonal `(t, t)`. -/
@[simp, grind =] theorem roughGerm_diag (hab : a ≤ b) (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F)) (Y : ControlledPath α a b hab X.val.1 (V →L[ℝ] F))
    (t : ℝ) : roughGerm hab X Λ Y (t, t) = 0 := by
  have hdiag := X.property.diag_eq_zero (Set.projIcc a b hab t)
  have h1 : X.val.1 (Set.projIcc a b hab t, Set.projIcc a b hab t) = 0 := congrArg Prod.fst hdiag
  have h2 : X.val.2 (Set.projIcc a b hab t, Set.projIcc a b hab t) = 0 := congrArg Prod.snd hdiag
  rw [roughGerm_apply]; dsimp only; rw [h1, h2, map_zero, map_zero, add_zero]

/-- The enhanced rough germ of the zero controlled path vanishes identically. -/
@[simp, grind =] theorem roughGerm_zero (hab : a ≤ b) (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F)) : roughGerm hab X Λ 0 = 0 := by
  ext st; simp [roughGerm_apply]

/-- Additivity of `RoughPath.roughGerm` in the controlled path $Y$. -/
theorem roughGerm_add (hab : a ≤ b) (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (Y₁ Y₂ : ControlledPath α a b hab X.val.1 (V →L[ℝ] F)) :
    roughGerm hab X Λ (Y₁ + Y₂) = roughGerm hab X Λ Y₁ + roughGerm hab X Λ Y₂ := by
  ext st; simp only [roughGerm_apply, Pi.add_apply, ControlledPath.path_add,
    ControlledPath.deriv_add, map_add, FunLike.coe_add]; abel

/-- Real scalar linearity of `RoughPath.roughGerm` in the controlled path $Y$. -/
theorem roughGerm_smul (hab : a ≤ b) (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F)) (c : ℝ)
    (Y : ControlledPath α a b hab X.val.1 (V →L[ℝ] F)) :
    roughGerm hab X Λ (c • Y) = c • roughGerm hab X Λ Y := by
  ext st; simp only [roughGerm_apply, Pi.smul_apply, ControlledPath.path_smul,
    ControlledPath.deriv_smul, map_smul, FunLike.coe_smul, smul_add]

/-- Subtraction linearity of `RoughPath.roughGerm` in the controlled path $Y$. -/
theorem roughGerm_sub (hab : a ≤ b) (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (Y₁ Y₂ : ControlledPath α a b hab X.val.1 (V →L[ℝ] F)) :
    roughGerm hab X Λ (Y₁ - Y₂) = roughGerm hab X Λ Y₁ - roughGerm hab X Λ Y₂ := by
  ext st; simp only [roughGerm_apply, Pi.sub_apply, ControlledPath.path_sub,
    ControlledPath.deriv_sub, map_sub, FunLike.coe_sub]; abel

/-- Rough path integral increment $\int_s^t (Y, Y')\,\mathrm{d}\mathbf{X}$ on $[a, b]$. -/
noncomputable def roughIntegral (hab : a ≤ b) (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F)) (Y : ControlledPath α a b hab X.val.1 (V →L[ℝ] F))
    (st : Set.Icc a b × Set.Icc a b) : F :=
  sewingMap (roughGerm hab X Λ Y) ((st.1 : ℝ), (st.2 : ℝ))

/-- Definitional expansion of `RoughPath.roughIntegral`. -/
theorem roughIntegral_def (hab : a ≤ b) (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F)) (Y : ControlledPath α a b hab X.val.1 (V →L[ℝ] F)) :
    roughIntegral hab X Λ Y = fun st : Set.Icc a b × Set.Icc a b ↦
      sewingMap (roughGerm hab X Λ Y) ((st.1 : ℝ), (st.2 : ℝ)) := rfl

/-- Pointwise evaluation of `RoughPath.roughIntegral` in terms of `RoughPath.sewingMap`. -/
@[simp, grind =] theorem roughIntegral_apply (hab : a ≤ b) (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F)) (Y : ControlledPath α a b hab X.val.1 (V →L[ℝ] F))
    (st : Set.Icc a b × Set.Icc a b) :
    roughIntegral hab X Λ Y st = sewingMap (roughGerm hab X Λ Y) ((st.1 : ℝ), (st.2 : ℝ)) := rfl

/-- Anchored rough integral trajectory $Z(t) := \int_a^t (Y, Y')\,\mathrm{d}\mathbf{X}$. -/
noncomputable def roughIntegralPath (hab : a ≤ b) (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F)) (Y : ControlledPath α a b hab X.val.1 (V →L[ℝ] F))
    (t : Set.Icc a b) : F :=
  roughIntegral hab X Λ Y (controlledBasepoint hab, t)

/-- Definitional expansion of `RoughPath.roughIntegralPath`. -/
theorem roughIntegralPath_def (hab : a ≤ b) (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F)) (Y : ControlledPath α a b hab X.val.1 (V →L[ℝ] F)) :
    roughIntegralPath hab X Λ Y =
      fun t : Set.Icc a b ↦ roughIntegral hab X Λ Y (controlledBasepoint hab, t) := rfl

/-- Pointwise evaluation of `RoughPath.roughIntegralPath` at `t ∈ [a, b]`. -/
@[simp, grind =] theorem roughIntegralPath_apply (hab : a ≤ b)
    (X : HolderRoughPath B α (Set.Icc a b)) (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (Y : ControlledPath α a b hab X.val.1 (V →L[ℝ] F)) (t : Set.Icc a b) :
    roughIntegralPath hab X Λ Y t = roughIntegral hab X Λ Y (controlledBasepoint hab, t) := rfl

/-- Exact unordered coboundary formula for `RoughPath.roughGerm` across all $s, u, t \in [a, b]$. -/
theorem germCoboundary_roughGerm_coe {hab : a ≤ b} (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] F) (u v : V), Λ Φ (B u v) = Φ u v)
    (Y : ControlledPath α a b hab X.val.1 (V →L[ℝ] F)) (s u t : Set.Icc a b) :
    germCoboundary (roughGerm hab X Λ Y) ((s : ℝ), (u : ℝ), (t : ℝ)) =
      -Y.remainder (s, u) (X.val.1 (u, t)) - Λ (Y.deriv u - Y.deriv s) (X.val.2 (u, t)) := by
  have hB : ∀ x y : V, B.toLinearMap₁₂ x y = B x y := fun _ _ ↦ rfl
  have hfst := X.property.fst_add s u t; have hsnd := X.property.snd_eq s u t
  dsimp only at hfst hsnd; rw [hB] at hsnd
  rw [germCoboundary_apply, roughGerm_coe, roughGerm_coe, roughGerm_coe, hfst, hsnd, map_add,
    map_add, map_add, hΛ (Y.deriv s) (X.val.1 (s, u)) (X.val.1
        (u, t)), ControlledPath.remainder_apply,
    map_sub]; simp only [FunLike.coe_sub, Pi.sub_apply]; abel

/-- Explicit coboundary constant $K_{\mathbf{X}, \Lambda}(Y, Y')$. -/
noncomputable def roughCoboundaryConst {hab : a ≤ b} (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (Y : ControlledPath α a b hab X.val.1 (V →L[ℝ] F)) : ℝ :=
  ‖Y.remainder‖ * ‖X.val.1‖ + ‖Λ‖ * ‖Y.derivIncrement‖ * ‖X.val.2‖

/-- Definitional expansion of `RoughPath.roughCoboundaryConst`. -/
theorem roughCoboundaryConst_def {hab : a ≤ b} (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F)) (Y : ControlledPath α a b hab X.val.1 (V →L[ℝ] F)) :
    roughCoboundaryConst X Λ Y =
        ‖Y.remainder‖ * ‖X.val.1‖ + ‖Λ‖ * ‖Y.derivIncrement‖ * ‖X.val.2‖ := rfl

/-- Nonnegativity of `RoughPath.roughCoboundaryConst`. -/
theorem roughCoboundaryConst_nonneg {hab : a ≤ b} (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F)) (Y : ControlledPath α a b hab X.val.1 (V →L[ℝ] F)) :
    0 ≤ roughCoboundaryConst X Λ Y := by
  let _ : NormedAddCommGroup (V →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
  rw [roughCoboundaryConst_def]; positivity

/-- Explicit operator norm bound constant for `RoughPath.roughIntegralControlled`. -/
noncomputable def roughIntegralBoundConst (a b : ℝ) (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F)) : ℝ :=
  let Csew : ℝ := 1 / (1 - (2 : ℝ) ^ (1 - 3 * (α : ℝ))) + 1
  1 + (1 + (b - a) ^ (α : ℝ)) * ‖X.val.1‖ + (b - a) ^ (α : ℝ) +
    Csew * (‖X.val.1‖ + ‖Λ‖ * ‖X.val.2‖) * (b - a) ^ (α : ℝ) +
    ‖Λ‖ * (1 + (b - a) ^ (α : ℝ)) * ‖X.val.2‖

/-- Definitional expansion of `RoughPath.roughIntegralBoundConst`. -/
theorem roughIntegralBoundConst_def (a b : ℝ) (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F)) :
    roughIntegralBoundConst a b X Λ =
      let Csew : ℝ := 1 / (1 - (2 : ℝ) ^ (1 - 3 * (α : ℝ))) + 1
      1 + (1 + (b - a) ^ (α : ℝ)) * ‖X.val.1‖ + (b - a) ^ (α : ℝ) +
        Csew * (‖X.val.1‖ + ‖Λ‖ * ‖X.val.2‖) * (b - a) ^ (α : ℝ) +
        ‖Λ‖ * (1 + (b - a) ^ (α : ℝ)) * ‖X.val.2‖ := rfl

private theorem rpow_two_add_one {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ y) (α : ℝ≥0) :
    x ^ ((2 * α : ℝ≥0) : ℝ) * y ^ (α : ℝ) ≤ y ^ (3 * (α : ℝ)) := by
  by_cases hα : α = 0
  · subst hα; simp
  · have hα_pos : 0 < (α : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hα)
    have h1 : x ^ ((2 * α : ℝ≥0) : ℝ) ≤ y ^ (2 * (α : ℝ)) := by
      rw [NNReal.coe_mul, NNReal.coe_ofNat]; exact Real.rpow_le_rpow hx hxy (by positivity)
    exact (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hy _)).trans_eq
      (by rw [← Real.rpow_add' hy (by linarith)]; congr 1; ring)

/-- Pointwise unordered coboundary norm bound on $[a, b]$ in terms of $d(s, u)$ and $d(u, t)$. -/
theorem norm_germCoboundary_roughGerm_coe_le {hab : a ≤ b} (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] F) (u v : V), Λ Φ (B u v) = Φ u v)
    (Y : ControlledPath α a b hab X.val.1 (V →L[ℝ] F)) (s u t : Set.Icc a b) :
    ‖germCoboundary (roughGerm hab X Λ Y) ((s : ℝ), (u : ℝ), (t : ℝ))‖ ≤
      ‖Y.remainder‖ * ‖X.val.1‖ * (dist s u ^ ((2 * α : ℝ≥0) : ℝ) * dist u t ^ (α : ℝ)) +
        ‖Λ‖ * ‖Y.derivIncrement‖ * ‖X.val.2‖ *
          (dist s u ^ (α : ℝ) * dist u t ^ ((2 * α : ℝ≥0) : ℝ)) := by
  let _ : NormedAddCommGroup (V →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
  rw [germCoboundary_roughGerm_coe X Λ hΛ Y s u t,
    show -Y.remainder (s, u) (X.val.1 (u, t)) - Λ (Y.deriv u - Y.deriv s) (X.val.2 (u, t)) =
      -(Y.remainder (s, u) (X.val.1 (u, t)) + Λ (Y.derivIncrement (s, u)) (X.val.2 (u, t))) by
      rw [ControlledPath.derivIncrement_apply]; abel, norm_neg]
  have h1 : ‖Y.remainder (s, u) (X.val.1 (u, t))‖ ≤
      ‖Y.remainder‖ * ‖X.val.1‖ * (dist s u ^ ((2 * α : ℝ≥0) : ℝ) * dist u t ^ (α : ℝ)) :=
    ((Y.remainder (s, u)).le_opNorm _).trans ((mul_le_mul (Y.remainder.norm_apply_le s u)
      (X.val.1.norm_apply_le u t) (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have h2 : ‖Λ (Y.derivIncrement (s, u)) (X.val.2 (u, t))‖ ≤
      ‖Λ‖ * ‖Y.derivIncrement‖ * ‖X.val.2‖ *
        (dist s u ^ (α : ℝ) * dist u t ^ ((2 * α : ℝ≥0) : ℝ)) :=
    (norm_contraction_apply_le Λ (Y.derivIncrement (s, u)) (X.val.2 (u, t))).trans
      ((mul_le_mul (mul_le_mul_of_nonneg_left (Y.derivIncrement.norm_apply_le s u) (norm_nonneg Λ))
        (X.val.2.norm_apply_le u t) (norm_nonneg _) (by positivity)).trans_eq (by ring))
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Ordered $(t - s)^{3\alpha}$ coboundary estimate on $[a, b]$. -/
theorem norm_germCoboundary_roughGerm_le {hab : a ≤ b} (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] F) (u v : V), Λ Φ (B u v) = Φ u v)
    (Y : ControlledPath α a b hab X.val.1 (V →L[ℝ] F)) {s u t : ℝ}
    (hs : s ∈ Set.Icc a b) (hu : u ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b)
    (hsu : s ≤ u) (hut : u ≤ t) :
    ‖germCoboundary (roughGerm hab X Λ Y) (s, u, t)‖ ≤
      roughCoboundaryConst X Λ Y * (t - s) ^ (3 * (α : ℝ)) := by
  let _ : NormedAddCommGroup (V →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
  let s' : Set.Icc a b := ⟨s, hs⟩; let u' : Set.Icc a b := ⟨u, hu⟩; let t' : Set.Icc a b := ⟨t, ht⟩
  have hdsu : dist s' u' ≤ t - s := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsu)]; linarith
  have hdut : dist u' t' ≤ t - s := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hut)]; linarith
  have hts : 0 ≤ t - s := by linarith
  have hb1 := (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdut α.coe_nonneg)
    (Real.rpow_nonneg dist_nonneg _)).trans (rpow_two_add_one dist_nonneg hts hdsu α)
  have hb2 : dist s' u' ^ (α : ℝ) * dist u' t' ^ ((2 * α : ℝ≥0) : ℝ) ≤ (t - s) ^ (3 * (α : ℝ)) := by
    rw [mul_comm]; exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg hdsu α.coe_nonneg) (Real.rpow_nonneg dist_nonneg _)).trans
      (rpow_two_add_one dist_nonneg hts hdut α)
  exact ((norm_germCoboundary_roughGerm_coe_le X Λ hΛ Y s' u' t').trans
    (add_le_add (mul_le_mul_of_nonneg_left hb1 (by positivity))
      (mul_le_mul_of_nonneg_left hb2 (by positivity)))).trans_eq
    (by rw [roughCoboundaryConst_def]; ring)

/-- Unordered endpoint swap defect bound $\|\Xi(s, t) + \Xi(t, s)\| \le K |t - s|^{3\alpha}$. -/
theorem norm_roughGerm_add_swap_le {hab : a ≤ b} (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] F) (u v : V), Λ Φ (B u v) = Φ u v)
    (Y : ControlledPath α a b hab X.val.1 (V →L[ℝ] F)) (s t : Set.Icc a b) :
    ‖roughGerm hab X Λ Y ((s : ℝ), (t : ℝ)) + roughGerm hab X Λ Y ((t : ℝ), (s : ℝ))‖ ≤
      roughCoboundaryConst X Λ Y * |(t : ℝ) - (s : ℝ)| ^ (3 * (α : ℝ)) := by
  let _ : NormedAddCommGroup (V →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
  have heq : roughGerm hab X Λ Y ((s : ℝ), (t : ℝ)) + roughGerm hab X Λ Y ((t : ℝ), (s : ℝ)) =
      -germCoboundary (roughGerm hab X Λ Y) ((s : ℝ), (t : ℝ), (s : ℝ)) := by
    rw [germCoboundary_apply, roughGerm_diag]; abel
  have hd : dist s t = |(t : ℝ) - (s : ℝ)| := by rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
  have hr : |(t : ℝ) - (s : ℝ)| ^ ((2 * α : ℝ≥0) : ℝ) * |(t : ℝ) - (s : ℝ)| ^ (α : ℝ) =
      |(t : ℝ) - (s : ℝ)| ^ (3 * (α : ℝ)) := by
    by_cases hα : α = 0
    · subst hα; simp
    · have hα_pos : 0 < (α : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hα)
      rw [NNReal.coe_mul, NNReal.coe_ofNat, ← Real.rpow_add' (abs_nonneg _) (by linarith)]
      congr 1; ring
  have hcob := norm_germCoboundary_roughGerm_coe_le X Λ hΛ Y s t s
  rw [dist_comm t s, hd, mul_comm (|(t : ℝ) - (s : ℝ)| ^ (α : ℝ)), hr] at hcob
  rw [heq, norm_neg]; exact hcob.trans_eq (by rw [roughCoboundaryConst_def]; ring)

/-- The rough integral of the zero controlled path vanishes identically on $[a, b]$. -/
@[simp, grind =] theorem roughIntegral_zero (hab : a ≤ b) (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F)) : roughIntegral hab X Λ 0 = 0 := by
  ext ⟨s, t⟩; rw [roughIntegral_apply, roughGerm_zero,
    show (0 : ℝ × ℝ → F) = chordalIncrement (0 : ℝ → F) by ext; simp [chordalIncrement_apply],
    sewingMap_chordalIncrement]; simp

private lemma norm_germCoboundary_roughGerm_timeControl_le {hab : a ≤ b}
    (X : HolderRoughPath B α (Set.Icc a b)) (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] F) (u v : V), Λ Φ (B u v) = Φ u v)
    (Y : ControlledPath α a b hab X.val.1 (V →L[ℝ] F)) :
    ∀ ⦃s u t : ℝ⦄, s ∈ Set.Icc a b → u ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ u → u ≤ t →
      ‖germCoboundary (roughGerm hab X Λ Y) (s, u, t)‖ ≤
        roughCoboundaryConst X Λ Y * (timeControl (s, t) : ℝ) ^ (3 * (α : ℝ)) := by
  intro s u t hs hu ht hsu hut
  rw [timeControl_of_le (hsu.trans hut)]
  exact norm_germCoboundary_roughGerm_le X Λ hΛ Y hs hu ht hsu hut
end RoughGermAndCoboundary

section RoughSewingAndClosure
variable {V W F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {a b : ℝ} {B : V →L[ℝ] V →L[ℝ] W} {α : ℝ≥0}
/-- Full Chasles additivity of `sewingMap (roughGerm hab X Λ Y)` when $1 / 3 < \alpha$. -/
theorem isChaslesAdditiveOn_sewingMap_roughGerm {hab : a ≤ b}
    (X : HolderRoughPath B α (Set.Icc a b)) (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] F) (u v : V), Λ Φ (B u v) = Φ u v) (hα : (1 / 3 : ℝ) < (α : ℝ))
    (Y : ControlledPath α a b hab X.val.1 (V →L[ℝ] F)) :
    IsChaslesAdditiveOn (sewingMap (roughGerm hab X Λ Y)) (Set.Icc a b) :=
  isChaslesAdditiveOn_sewingMap (isControlOn_timeControl (Set.Icc a b))
    continuous_timeControl.continuousOn (by linarith) (roughCoboundaryConst_nonneg X Λ Y)
    (norm_germCoboundary_roughGerm_timeControl_le X Λ hΛ Y)

/-- Chasles additivity of `RoughPath.roughIntegral` across $[a, b]$ when $1 / 3 < \alpha$. -/
theorem roughIntegral_add_chasles {hab : a ≤ b} (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] F) (u v : V), Λ Φ (B u v) = Φ u v) (hα : (1 / 3 : ℝ) < (α : ℝ))
    (Y : ControlledPath α a b hab X.val.1 (V →L[ℝ] F)) (s u t : Set.Icc a b) :
    roughIntegral hab X Λ Y (s, t) =
      roughIntegral hab X Λ Y (s, u) + roughIntegral hab X Λ Y (u, t) :=
  isChaslesAdditiveOn_sewingMap_roughGerm X Λ hΛ hα Y s.property u.property t.property

/-- Diagonal vanishing of `RoughPath.roughIntegral` when $1 / 3 < \alpha$. -/
theorem roughIntegral_diag {hab : a ≤ b} (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] F) (u v : V), Λ Φ (B u v) = Φ u v) (hα : (1 / 3 : ℝ) < (α : ℝ))
    (Y : ControlledPath α a b hab X.val.1 (V →L[ℝ] F)) (t : Set.Icc a b) :
    roughIntegral hab X Λ Y (t, t) = 0 :=
  (isChaslesAdditiveOn_sewingMap_roughGerm X Λ hΛ hα Y).diag_eq_zero t.property

/-- Endpoint antisymmetry of `RoughPath.roughIntegral` across $[a, b]$ when $1 / 3 < \alpha$. -/
theorem roughIntegral_swap {hab : a ≤ b} (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] F) (u v : V), Λ Φ (B u v) = Φ u v) (hα : (1 / 3 : ℝ) < (α : ℝ))
    (Y : ControlledPath α a b hab X.val.1 (V →L[ℝ] F)) (s t : Set.Icc a b) :
    roughIntegral hab X Λ Y (t, s) = -roughIntegral hab X Λ Y (s, t) :=
  (isChaslesAdditiveOn_sewingMap_roughGerm X Λ hΛ hα Y).swap_eq_neg s.property t.property

/-- Additivity of `RoughPath.roughIntegral` in $(Y, Y')$ when $1 / 3 < \alpha$. -/
theorem roughIntegral_add {hab : a ≤ b} (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] F) (u v : V), Λ Φ (B u v) = Φ u v) (hα : (1 / 3 : ℝ) < (α : ℝ))
    (Y₁ Y₂ : ControlledPath α a b hab X.val.1 (V →L[ℝ] F)) (st : Set.Icc a b × Set.Icc a b) :
    roughIntegral hab X Λ (Y₁ + Y₂) st =
      roughIntegral hab X Λ Y₁ st + roughIntegral hab X Λ Y₂ st := by
  rcases st with ⟨s, t⟩; rw [roughIntegral_apply, roughGerm_add]
  exact sewingMap_add (isControlOn_timeControl (Set.Icc a b)) continuous_timeControl.continuousOn
    (by linarith) (roughCoboundaryConst_nonneg X Λ Y₁) (roughCoboundaryConst_nonneg X Λ Y₂)
    (norm_germCoboundary_roughGerm_timeControl_le X Λ hΛ Y₁)
    (norm_germCoboundary_roughGerm_timeControl_le X Λ hΛ Y₂) s.property t.property

/-- Real scalar linearity of `RoughPath.roughIntegral` in $(Y, Y')$ when $1 / 3 < \alpha$. -/
theorem roughIntegral_smul {hab : a ≤ b} (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] F) (u v : V), Λ Φ (B u v) = Φ u v) (hα : (1 / 3 : ℝ) < (α : ℝ))
    (c : ℝ) (Y : ControlledPath α a b hab X.val.1 (V →L[ℝ] F)) (st : Set.Icc a b × Set.Icc a b) :
    roughIntegral hab X Λ (c • Y) st = c • roughIntegral hab X Λ Y st := by
  rcases st with ⟨s, t⟩; rw [roughIntegral_apply, roughGerm_smul]
  exact sewingMap_smul (isControlOn_timeControl (Set.Icc a b)) continuous_timeControl.continuousOn
    (by linarith) (roughCoboundaryConst_nonneg X Λ Y)
    (norm_germCoboundary_roughGerm_timeControl_le X Λ hΛ Y) c s.property t.property

/-- Subtraction linearity of `RoughPath.roughIntegral` in $(Y, Y')$ when $1 / 3 < \alpha$. -/
theorem roughIntegral_sub {hab : a ≤ b} (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] F) (u v : V), Λ Φ (B u v) = Φ u v) (hα : (1 / 3 : ℝ) < (α : ℝ))
    (Y₁ Y₂ : ControlledPath α a b hab X.val.1 (V →L[ℝ] F)) (st : Set.Icc a b × Set.Icc a b) :
    roughIntegral hab X Λ (Y₁ - Y₂) st =
      roughIntegral hab X Λ Y₁ st - roughIntegral hab X Λ Y₂ st := by
  rcases st with ⟨s, t⟩; rw [roughIntegral_apply, roughGerm_sub]
  exact sewingMap_sub (isControlOn_timeControl (Set.Icc a b)) continuous_timeControl.continuousOn
    (by linarith) (roughCoboundaryConst_nonneg X Λ Y₁) (roughCoboundaryConst_nonneg X Λ Y₂)
    (norm_germCoboundary_roughGerm_timeControl_le X Λ hΛ Y₁)
    (norm_germCoboundary_roughGerm_timeControl_le X Λ hΛ Y₂) s.property t.property

/-- Ordered local $3\alpha$ rough approximation bound for $s \le t$ ($1 / 3 < \alpha$). -/
theorem norm_roughIntegral_sub_le_of_le {hab : a ≤ b} (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] F) (u v : V), Λ Φ (B u v) = Φ u v) (hα : (1 / 3 : ℝ) < (α : ℝ))
    (Y : ControlledPath α a b hab X.val.1 (V →L[ℝ] F)) {s t : Set.Icc a b} (hst : s ≤ t) :
    ‖roughIntegral hab X Λ Y (s, t) - Y.path s (X.val.1 (s, t)) - Λ (Y.deriv s) (X.val.2 (s, t))‖ ≤
      (roughCoboundaryConst X Λ Y / (1 - (2 : ℝ) ^ (1 - 3 * (α : ℝ)))) *
        ((t : ℝ) - (s : ℝ)) ^ (3 * (α : ℝ)) := by
  rw [show roughIntegral hab X Λ Y (s, t) - Y.path s (X.val.1 (s, t)) -
      Λ (Y.deriv s) (X.val.2 (s, t)) =
    sewingMap (roughGerm hab X Λ Y) ((s : ℝ), (t : ℝ)) - roughGerm hab X Λ Y ((s : ℝ), (t : ℝ)) by
    rw [roughIntegral_apply, roughGerm_coe]; abel]
  exact norm_sewingMap_sub_le (by linarith) (roughCoboundaryConst_nonneg X Λ Y)
    (fun _ _ _ hp hu hq hpu huq ↦ norm_germCoboundary_roughGerm_le X Λ hΛ Y hp hu hq hpu huq)
    s.property t.property hst

/-- Two-sided unordered $3\alpha$ rough approximation bound across $[a, b]$ ($1 / 3 < \alpha$). -/
theorem norm_roughIntegral_sub_le {hab : a ≤ b} (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] F) (u v : V), Λ Φ (B u v) = Φ u v) (hα : (1 / 3 : ℝ) < (α : ℝ))
    (Y : ControlledPath α a b hab X.val.1 (V →L[ℝ] F)) (s t : Set.Icc a b) :
    ‖roughIntegral hab X Λ Y (s, t) - Y.path s (X.val.1 (s, t)) - Λ (Y.deriv s) (X.val.2 (s, t))‖ ≤
      (1 / (1 - (2 : ℝ) ^ (1 - 3 * (α : ℝ))) + 1) * roughCoboundaryConst X Λ Y *
        |(t : ℝ) - (s : ℝ)| ^ (3 * (α : ℝ)) := by
  have h1mr : 0 < 1 - (2 : ℝ) ^ (1 - 3 * (α : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  have hK : 0 ≤ roughCoboundaryConst X Λ Y := roughCoboundaryConst_nonneg X Λ Y
  rcases le_total s t with hst | hts
  · have hts_nn : 0 ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr hst
    calc
      ‖roughIntegral hab X Λ Y (s, t) - Y.path s (X.val.1 (s, t)) - Λ (Y.deriv s) (X.val.2 (s, t))‖
          ≤ (roughCoboundaryConst X Λ Y / (1 - (2 : ℝ) ^ (1 - 3 * (α : ℝ)))) *
              ((t : ℝ) - (s : ℝ)) ^ (3 * (α : ℝ)) :=
        norm_roughIntegral_sub_le_of_le X Λ hΛ hα Y hst
      _ = (1 / (1 - (2 : ℝ) ^ (1 - 3 * (α : ℝ)))) * roughCoboundaryConst X Λ Y *
            |(t : ℝ) - (s : ℝ)| ^ (3 * (α : ℝ)) := by rw [abs_of_nonneg hts_nn]; ring
      _ ≤ (1 / (1 - (2 : ℝ) ^ (1 - 3 * (α : ℝ))) + 1) * roughCoboundaryConst X Λ Y *
            |(t : ℝ) - (s : ℝ)| ^ (3 * (α : ℝ)) := by gcongr; linarith
  · have habs : |(t : ℝ) - (s : ℝ)| = (s : ℝ) - (t : ℝ) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (show (t : ℝ) ≤ s from hts))]
    have hsplit : roughIntegral hab X Λ Y (s, t) - Y.path s (X.val.1 (s, t)) -
          Λ (Y.deriv s) (X.val.2 (s, t)) =
        -(roughIntegral hab X Λ Y (t, s) - Y.path t (X.val.1 (t, s)) -
            Λ (Y.deriv t) (X.val.2 (t, s))) -
          (roughGerm hab X Λ Y ((s : ℝ), (t : ℝ)) + roughGerm hab X Λ Y ((t : ℝ), (s : ℝ))) := by
      rw [roughIntegral_swap X Λ hΛ hα Y t s, roughGerm_coe, roughGerm_coe]; abel
    have hord := norm_roughIntegral_sub_le_of_le X Λ hΛ hα Y hts
    rw [← habs] at hord; rw [hsplit, sub_eq_add_neg]
    exact (((norm_add_le _ _).trans_eq (by rw [norm_neg, norm_neg])).trans
      (add_le_add hord (norm_roughGerm_add_swap_le X Λ hΛ Y s t))).trans_eq (by ring)

private theorem rpow_three_le_mul_two_alpha (hab : a ≤ b) (hα : (1 / 3 : ℝ) < (α : ℝ))
    (s t : Set.Icc a b) :
    dist s t ^ (3 * (α : ℝ)) ≤ (b - a) ^ (α : ℝ) * dist s t ^ ((2 * α : ℝ≥0) : ℝ) := by
  rw [show (3 * (α : ℝ)) = (α : ℝ) + ((2 * α : ℝ≥0) : ℝ) by
      rw [NNReal.coe_mul, NNReal.coe_ofNat]; ring,
    Real.rpow_add' dist_nonneg (by rw [NNReal.coe_mul, NNReal.coe_ofNat]; linarith)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow dist_nonneg ((Subtype.dist_eq s t).trans_le
      ((Metric.dist_le_diam_of_mem (Metric.isBounded_Icc a b) s.property t.property).trans_eq
        (Real.diam_Icc hab))) α.coe_nonneg)
    (Real.rpow_nonneg dist_nonneg _)

private theorem norm_controlledRemainder_roughIntegralPath_le {hab : a ≤ b}
    (X : HolderRoughPath B α (Set.Icc a b)) (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] F) (u v : V), Λ Φ (B u v) = Φ u v)
    (hα : (1 / 3 : ℝ) < (α : ℝ)) (Y : ControlledPath α a b hab X.val.1 (V →L[ℝ] F))
    (s t : Set.Icc a b) :
    let _ : NormedAddCommGroup (V →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
    let _ : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
    ‖controlledRemainder (X.val.1 : Set.Icc a b × Set.Icc a b → V)
        (roughIntegralPath hab X Λ Y) Y.path (s, t)‖ ≤
      ((1 / (1 - (2 : ℝ) ^ (1 - 3 * (α : ℝ))) + 1) * roughCoboundaryConst X Λ Y *
          (b - a) ^ (α : ℝ) +
        ‖Λ‖ * (‖Y.deriv (controlledBasepoint hab)‖ + ‖Y.derivIncrement‖ * (b - a) ^ (α : ℝ)) *
          ‖X.val.2‖) * dist s t ^ ((2 * α : ℝ≥0) : ℝ) := by
  let _ : NormedAddCommGroup (V →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have h1mr : 0 < 1 - (2 : ℝ) ^ (1 - 3 * (α : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  have hK : 0 ≤ roughCoboundaryConst X Λ Y := roughCoboundaryConst_nonneg X Λ Y
  let t₀ := controlledBasepoint hab
  let DY' : ℝ := ‖Y.deriv t₀‖ + ‖Y.derivIncrement‖ * (b - a) ^ (α : ℝ)
  have hDY' : 0 ≤ DY' := by positivity
  let Csew : ℝ := 1 / (1 - (2 : ℝ) ^ (1 - 3 * (α : ℝ))) + 1
  have hCsew : 0 ≤ Csew := by positivity
  have hchasles : roughIntegralPath hab X Λ Y t - roughIntegralPath hab X Λ Y s =
      roughIntegral hab X Λ Y (s, t) := by
    rw [roughIntegralPath_apply, roughIntegralPath_apply,
      roughIntegral_add_chasles X Λ hΛ hα Y t₀ s t]; abel
  have hrem_eq : controlledRemainder (X.val.1 : Set.Icc a b × Set.Icc a b → V)
        (roughIntegralPath hab X Λ Y) Y.path (s, t) =
      (roughIntegral hab X Λ Y (s, t) - Y.path s (X.val.1 (s, t)) -
        Λ (Y.deriv s) (X.val.2 (s, t))) + Λ (Y.deriv s) (X.val.2 (s, t)) := by
    rw [controlledRemainder_apply]; dsimp only; rw [hchasles]; abel
  have hd : |(t : ℝ) - (s : ℝ)| = dist s t := by rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
  have hb1 : ‖roughIntegral hab X Λ Y (s, t) - Y.path s (X.val.1 (s, t)) -
        Λ (Y.deriv s) (X.val.2 (s, t))‖ ≤
      Csew * roughCoboundaryConst X Λ Y * (b - a) ^ (α : ℝ) * dist s t ^ ((2 * α : ℝ≥0) : ℝ) :=
    ((by simpa only [hd] using norm_roughIntegral_sub_le X Λ hΛ hα Y s t :
      _ ≤ Csew * roughCoboundaryConst X Λ Y * dist s t ^ (3 * (α : ℝ))).trans
      (mul_le_mul_of_nonneg_left (rpow_three_le_mul_two_alpha hab hα s t)
        (mul_nonneg hCsew hK))).trans_eq (by ring)
  have hb2 : ‖Λ (Y.deriv s) (X.val.2 (s, t))‖ ≤
      ‖Λ‖ * DY' * ‖X.val.2‖ * dist s t ^ ((2 * α : ℝ≥0) : ℝ) :=
    ((norm_contraction_apply_le Λ (Y.deriv s) (X.val.2 (s, t))).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (Y.norm_deriv_apply_le s) (norm_nonneg Λ))
        (X.val.2.norm_apply_le s t) (norm_nonneg _) (mul_nonneg (norm_nonneg Λ) hDY'))).trans_eq
      (by ring)
  rw [hrem_eq]; exact ((norm_add_le _ _).trans (add_le_add hb1 hb2)).trans_eq (by ring)

/-- Controlled closure: `(roughIntegralPath hab X Λ Y, Y.path)` satisfies `IsControlledPath`. -/
theorem isControlledPath_roughIntegralPath {hab : a ≤ b} (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] F) (u v : V), Λ Φ (B u v) = Φ u v)
    (hα : (1 / 3 : ℝ) < (α : ℝ)) (Y : ControlledPath α a b hab X.val.1 (V →L[ℝ] F)) :
    IsControlledPath α (X.val.1 : Set.Icc a b × Set.Icc a b → V)
      (roughIntegralPath hab X Λ Y) Y.path := by
  let _ : NormedAddCommGroup (V →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have h1mr : 0 < 1 - (2 : ℝ) ^ (1 - 3 * (α : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  have hK : 0 ≤ roughCoboundaryConst X Λ Y := roughCoboundaryConst_nonneg X Λ Y
  let DY' : ℝ := ‖Y.deriv (controlledBasepoint hab)‖ + ‖Y.derivIncrement‖ * (b - a) ^ (α : ℝ)
  let CY : ℝ := DY' * ‖X.val.1‖ + ‖Y.remainder‖ * (b - a) ^ (α : ℝ)
  let CR : ℝ := (1 / (1 - (2 : ℝ) ^ (1 - 3 * (α : ℝ))) + 1) * roughCoboundaryConst X Λ Y *
    (b - a) ^ (α : ℝ) + ‖Λ‖ * DY' * ‖X.val.2‖
  refine ⟨⟨⟨CY, by positivity⟩, fun s t ↦ ?_⟩,
    ⟨⟨CR, by positivity⟩, fun s t ↦
      norm_controlledRemainder_roughIntegralPath_le X Λ hΛ hα Y s t⟩⟩
  have hd : |(t : ℝ) - (s : ℝ)| = dist s t := by rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
  change ‖Y.path t - Y.path s‖ ≤ CY * dist s t ^ (α : ℝ)
  simpa only [hd] using Y.norm_path_sub_le s t

/-- Bundled controlled rough integral $(Z, Y) \in \mathscr{D}_X^{2\alpha}([a, b], F)$. -/
noncomputable def roughIntegralControlled (hab : a ≤ b) (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] F) (u v : V), Λ Φ (B u v) = Φ u v)
    (hα : (1 / 3 : ℝ) < (α : ℝ)) (Y : ControlledPath α a b hab X.val.1 (V →L[ℝ] F)) :
    ControlledPath α a b hab X.val.1 F :=
  ControlledPath.ofIsControlledPath (roughIntegralPath hab X Λ Y) Y.path
    (isControlledPath_roughIntegralPath X Λ hΛ hα Y)

/-- Definitional expansion of `RoughPath.roughIntegralControlled`. -/
theorem roughIntegralControlled_def (hab : a ≤ b) (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] F) (u v : V), Λ Φ (B u v) = Φ u v)
    (hα : (1 / 3 : ℝ) < (α : ℝ)) (Y : ControlledPath α a b hab X.val.1 (V →L[ℝ] F)) :
    roughIntegralControlled hab X Λ hΛ hα Y =
      ControlledPath.ofIsControlledPath (roughIntegralPath hab X Λ Y) Y.path
        (isControlledPath_roughIntegralPath X Λ hΛ hα Y) := rfl

/-- Underlying trajectory of `RoughPath.roughIntegralControlled`. -/
@[simp, grind =] theorem roughIntegralControlled_path (hab : a ≤ b)
    (X : HolderRoughPath B α (Set.Icc a b)) (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] F) (u v : V), Λ Φ (B u v) = Φ u v)
    (hα : (1 / 3 : ℝ) < (α : ℝ)) (Y : ControlledPath α a b hab X.val.1 (V →L[ℝ] F)) :
    (roughIntegralControlled hab X Λ hΛ hα Y).path = roughIntegralPath hab X Λ Y := rfl

/-- Gubinelli derivative of `RoughPath.roughIntegralControlled`. -/
@[simp, grind =] theorem roughIntegralControlled_deriv (hab : a ≤ b)
    (X : HolderRoughPath B α (Set.Icc a b)) (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] F) (u v : V), Λ Φ (B u v) = Φ u v)
    (hα : (1 / 3 : ℝ) < (α : ℝ)) (Y : ControlledPath α a b hab X.val.1 (V →L[ℝ] F)) :
    (roughIntegralControlled hab X Λ hΛ hα Y).deriv = Y.path := rfl

/-- Boundedness of `RoughPath.roughIntegralControlled` with respect to the controlled path norm. -/
theorem norm_roughIntegralControlled_le (hab : a ≤ b) (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] F) (u v : V), Λ Φ (B u v) = Φ u v)
    (hα : (1 / 3 : ℝ) < (α : ℝ)) (Y : ControlledPath α a b hab X.val.1 (V →L[ℝ] F)) :
    ‖roughIntegralControlled hab X Λ hΛ hα Y‖ ≤ roughIntegralBoundConst a b X Λ * ‖Y‖ := by
  let _ : NormedAddCommGroup (V →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
  let t₀ := controlledBasepoint hab; have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have h1mr : 0 < 1 - (2 : ℝ) ^ (1 - 3 * (α : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  let Csew : ℝ := 1 / (1 - (2 : ℝ) ^ (1 - 3 * (α : ℝ))) + 1; have hCsew : 0 ≤ Csew := by positivity
  let Z := roughIntegralControlled hab X Λ hΛ hα Y
  have hZ0 : ‖Z.path t₀‖ = 0 := by
    rw [roughIntegralControlled_path, roughIntegralPath_apply, roughIntegral_diag X Λ hΛ hα Y t₀,
      norm_zero]
  have hcomp : ‖Y.path t₀‖ ≤ ‖Y‖ ∧ ‖Y.deriv t₀‖ ≤ ‖Y‖ ∧ ‖Y.derivIncrement‖ ≤ ‖Y‖ ∧
      ‖Y.remainder‖ ≤ ‖Y‖ := by
    rw [ControlledPath.norm_def]
    have hp := norm_nonneg (Y.path t₀); have hd := norm_nonneg (Y.deriv t₀)
    have hi := norm_nonneg Y.derivIncrement; have hr := norm_nonneg Y.remainder
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hDY_le : ‖Y.deriv t₀‖ + ‖Y.derivIncrement‖ * (b - a) ^ (α : ℝ) ≤
      (1 + (b - a) ^ (α : ℝ)) * ‖Y‖ := by
    have := mul_le_mul_of_nonneg_right hcomp.2.2.1 (Real.rpow_nonneg hba (α : ℝ))
    linarith [hcomp.2.1]
  let Cinc : ℝ := ((1 + (b - a) ^ (α : ℝ)) * ‖X.val.1‖ + (b - a) ^ (α : ℝ)) * ‖Y‖
  have hZ_inc : ‖Z.derivIncrement‖ ≤ Cinc := by
    refine TwoParamHolderSpace.norm_le_of_twoParamHolderWith (C := ⟨Cinc, by positivity⟩)
      fun s t ↦ ?_
    have hd : |(t : ℝ) - (s : ℝ)| = dist s t := by rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
    have hcoeff : (‖Y.deriv t₀‖ + ‖Y.derivIncrement‖ * (b - a) ^ (α : ℝ)) * ‖X.val.1‖ +
          ‖Y.remainder‖ * (b - a) ^ (α : ℝ) ≤ Cinc := by
      dsimp only [Cinc]; linarith [mul_le_mul_of_nonneg_right hDY_le (norm_nonneg X.val.1),
        mul_le_mul_of_nonneg_right hcomp.2.2.2 (Real.rpow_nonneg hba (α : ℝ))]
    rw [ControlledPath.derivIncrement_apply, roughIntegralControlled_deriv]
    exact ((by simpa only [hd] using Y.norm_path_sub_le s t : ‖Y.path t - Y.path s‖ ≤ _)).trans
      (mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg dist_nonneg _))
  let Crem : ℝ := (Csew * (‖X.val.1‖ + ‖Λ‖ * ‖X.val.2‖) * (b - a) ^ (α : ℝ) +
      ‖Λ‖ * (1 + (b - a) ^ (α : ℝ)) * ‖X.val.2‖) * ‖Y‖
  have hK_le : roughCoboundaryConst X Λ Y ≤ (‖X.val.1‖ + ‖Λ‖ * ‖X.val.2‖) * ‖Y‖ := by
    rw [roughCoboundaryConst_def]
    linarith [mul_le_mul_of_nonneg_right hcomp.2.2.2 (norm_nonneg X.val.1),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcomp.2.2.1 (norm_nonneg Λ))
        (norm_nonneg X.val.2)]
  have hZ_rem : ‖Z.remainder‖ ≤ Crem := by
    refine TwoParamHolderSpace.norm_le_of_twoParamHolderWith (C := ⟨Crem, by positivity⟩)
      fun s t ↦ ?_
    have hcoeff_rem : Csew * roughCoboundaryConst X Λ Y * (b - a) ^ (α : ℝ) +
        ‖Λ‖ * (‖Y.deriv t₀‖ + ‖Y.derivIncrement‖ * (b - a) ^ (α : ℝ)) * ‖X.val.2‖ ≤ Crem := by
      dsimp only [Crem]
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_le hCsew)
        (Real.rpow_nonneg hba (α : ℝ))
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDY_le (norm_nonneg Λ))
        (norm_nonneg X.val.2)
      linarith
    exact (norm_controlledRemainder_roughIntegralPath_le X Λ hΛ hα Y s t).trans
      (mul_le_mul_of_nonneg_right hcoeff_rem (Real.rpow_nonneg dist_nonneg _))
  rw [ControlledPath.norm_def, hZ0, roughIntegralControlled_deriv]
  calc
    0 + ‖Y.path t₀‖ + ‖Z.derivIncrement‖ + ‖Z.remainder‖ ≤ ‖Y‖ + Cinc + Crem := by
      linarith [hcomp.1]
    _ = roughIntegralBoundConst a b X Λ * ‖Y‖ := by
      dsimp only [roughIntegralBoundConst, Cinc, Crem, Csew]; ring

/-- Underlying $\mathbb{R}$-linear rough integration map on controlled paths ($1 / 3 < \alpha$). -/
noncomputable def roughIntegralLinearMap (hab : a ≤ b) (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] F) (u v : V), Λ Φ (B u v) = Φ u v) (hα : (1 / 3 : ℝ) < (α : ℝ)) :
    ControlledPath α a b hab X.val.1 (V →L[ℝ] F) →ₗ[ℝ] ControlledPath α a b hab X.val.1 F where
  toFun := roughIntegralControlled hab X Λ hΛ hα
  map_add' Y₁ Y₂ := by
    ext t <;> [simp only [roughIntegralControlled_path, roughIntegralPath_apply,
      ControlledPath.path_add, Pi.add_apply, roughIntegral_add X Λ hΛ hα Y₁ Y₂]; rfl]
  map_smul' c Y := by
    ext t <;> [simp only [roughIntegralControlled_path, roughIntegralPath_apply,
      ControlledPath.path_smul, Pi.smul_apply, RingHom.id_apply, roughIntegral_smul X Λ hΛ hα c Y];
      rfl]

/-- Evaluation of `RoughPath.roughIntegralLinearMap` on a controlled path `Y`. -/
@[simp, grind =] theorem roughIntegralLinearMap_apply (hab : a ≤ b)
    (X : HolderRoughPath B α (Set.Icc a b)) (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] F) (u v : V), Λ Φ (B u v) = Φ u v) (hα : (1 / 3 : ℝ) < (α : ℝ))
    (Y : ControlledPath α a b hab X.val.1 (V →L[ℝ] F)) :
    roughIntegralLinearMap hab X Λ hΛ hα Y = roughIntegralControlled hab X Λ hΛ hα Y := rfl

/-- Continuous $\mathbb{R}$-linear rough integration operator ($1 / 3 < \alpha$). -/
noncomputable def roughIntegralCLM (hab : a ≤ b) (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] F) (u v : V), Λ Φ (B u v) = Φ u v) (hα : (1 / 3 : ℝ) < (α : ℝ)) :
    ControlledPath α a b hab X.val.1 (V →L[ℝ] F) →L[ℝ] ControlledPath α a b hab X.val.1 F :=
  LinearMap.mkContinuous (roughIntegralLinearMap hab X Λ hΛ hα)
    (roughIntegralBoundConst a b X Λ) (norm_roughIntegralControlled_le hab X Λ hΛ hα)

/-- Definitional expansion of `RoughPath.roughIntegralCLM`. -/
theorem roughIntegralCLM_def (hab : a ≤ b) (X : HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] F) (u v : V), Λ Φ (B u v) = Φ u v) (hα : (1 / 3 : ℝ) < (α : ℝ)) :
    roughIntegralCLM hab X Λ hΛ hα = LinearMap.mkContinuous (roughIntegralLinearMap hab X Λ hΛ hα)
      (roughIntegralBoundConst a b X Λ) (norm_roughIntegralControlled_le hab X Λ hΛ hα) := rfl

/-- Evaluation of `RoughPath.roughIntegralCLM` on a controlled path `Y`. -/
@[simp, grind =] theorem roughIntegralCLM_apply (hab : a ≤ b)
    (X : HolderRoughPath B α (Set.Icc a b)) (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] F) (u v : V), Λ Φ (B u v) = Φ u v)
    (hα : (1 / 3 : ℝ) < (α : ℝ)) (Y : ControlledPath α a b hab X.val.1 (V →L[ℝ] F)) :
    roughIntegralCLM hab X Λ hΛ hα Y = roughIntegralControlled hab X Λ hΛ hα Y := rfl
end RoughSewingAndClosure

section ScalarAnchoredTrace
/-- Scalar rough contraction sending $\Phi \mapsto \Phi(1)(1) \cdot \mathrm{id}_{\mathbb{R}}$. -/
noncomputable def scalarRoughContraction : (ℝ →L[ℝ] ℝ →L[ℝ] ℝ) →L[ℝ] (ℝ →L[ℝ] ℝ) :=
  ((ContinuousLinearMap.apply ℝ ℝ 1).comp
    (ContinuousLinearMap.apply ℝ (ℝ →L[ℝ] ℝ) 1)).smulRight (ContinuousLinearMap.id ℝ ℝ)

/-- Definitional expansion of `RoughPath.scalarRoughContraction`. -/
theorem scalarRoughContraction_def : scalarRoughContraction =
    ((ContinuousLinearMap.apply ℝ ℝ 1).comp
      (ContinuousLinearMap.apply ℝ (ℝ →L[ℝ] ℝ) 1)).smulRight (ContinuousLinearMap.id ℝ ℝ) := rfl

/-- Pointwise evaluation of `RoughPath.scalarRoughContraction`. -/
@[simp, grind =] theorem scalarRoughContraction_apply (Φ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) :
    scalarRoughContraction Φ = Φ 1 1 • ContinuousLinearMap.id ℝ ℝ := rfl

/-- Contraction identity $\Lambda(\Phi)(u v) = \Phi(u)(v)$ for `scalarRoughContraction`. -/
theorem scalarRoughContraction_mul (Φ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) (u v : ℝ) :
    scalarRoughContraction Φ (ContinuousLinearMap.mul ℝ ℝ u v) = Φ u v := by
  have h1 : Φ u v = u • v • Φ 1 1 := by
    conv_lhs => rw [show u = u • (1 : ℝ) by simp, show v = v • (1 : ℝ) by simp]
    rw [map_smul, map_smul, smul_apply, smul_comm]
  rw [scalarRoughContraction_apply, ContinuousLinearMap.mul_apply', smul_apply,
    ContinuousLinearMap.id_apply, h1, smul_smul, smul_eq_mul]; ring

/-- Scalar anchored trace $x_0 + X(a, \cdot)$ with derivative $1$ satisfies `IsControlledPath`. -/
theorem isControlledPath_anchoredTrace {a b : ℝ} (hab : a ≤ b) {α : ℝ≥0}
    (X : HolderRoughPath (ContinuousLinearMap.mul ℝ ℝ) α (Set.Icc a b)) (x₀ : ℝ) :
    IsControlledPath α (X.val.1 : Set.Icc a b × Set.Icc a b → ℝ)
      (fun t ↦ ContinuousLinearMap.mul ℝ ℝ
        (anchoredTrace x₀ (controlledBasepoint hab) (fun st ↦ (X.val.1 st, X.val.2 st)) t))
      (fun _ ↦ ContinuousLinearMap.mul ℝ ℝ) := by
  refine ⟨by simp only [sub_self]; exact memTwoParamHolder_zero α, ?_⟩
  have hrem0 : controlledRemainder (X.val.1 : Set.Icc a b × Set.Icc a b → ℝ)
      (fun t ↦ ContinuousLinearMap.mul ℝ ℝ
        (anchoredTrace x₀ (controlledBasepoint hab) (fun st ↦ (X.val.1 st, X.val.2 st)) t))
      (fun _ ↦ ContinuousLinearMap.mul ℝ ℝ) = 0 := by
    funext ⟨s, t⟩; have hxt := X.property.anchoredTrace_add_fst x₀ (controlledBasepoint hab) s t
    dsimp only at hxt; rw [controlledRemainder_apply, Pi.zero_apply]; dsimp only
    rw [hxt, map_add, add_sub_cancel_left, sub_self]
  rw [hrem0]; exact memTwoParamHolder_zero (2 * α)

/-- Bundled controlled path $(x, 1)$ of the anchored trace $x(t) = x_0 + X(a, t)$. -/
noncomputable def anchoredTraceControlledPath {a b : ℝ} (hab : a ≤ b) {α : ℝ≥0}
    (X : HolderRoughPath (ContinuousLinearMap.mul ℝ ℝ) α (Set.Icc a b)) (x₀ : ℝ) :
    ControlledPath α a b hab X.val.1 (ℝ →L[ℝ] ℝ) :=
  ControlledPath.ofIsControlledPath
    (fun t ↦ ContinuousLinearMap.mul ℝ ℝ
      (anchoredTrace x₀ (controlledBasepoint hab) (fun st ↦ (X.val.1 st, X.val.2 st)) t))
    (fun _ ↦ ContinuousLinearMap.mul ℝ ℝ) (isControlledPath_anchoredTrace hab X x₀)

/-- Definitional expansion of `RoughPath.anchoredTraceControlledPath`. -/
theorem anchoredTraceControlledPath_def {a b : ℝ} (hab : a ≤ b) {α : ℝ≥0}
    (X : HolderRoughPath (ContinuousLinearMap.mul ℝ ℝ) α (Set.Icc a b)) (x₀ : ℝ) :
    anchoredTraceControlledPath hab X x₀ = ControlledPath.ofIsControlledPath
      (fun t ↦ ContinuousLinearMap.mul ℝ ℝ
        (anchoredTrace x₀ (controlledBasepoint hab) (fun st ↦ (X.val.1 st, X.val.2 st)) t))
      (fun _ ↦ ContinuousLinearMap.mul ℝ ℝ) (isControlledPath_anchoredTrace hab X x₀) := rfl

/-- Underlying trajectory of `RoughPath.anchoredTraceControlledPath`. -/
@[simp, grind =] theorem anchoredTraceControlledPath_path {a b : ℝ} (hab : a ≤ b) {α : ℝ≥0}
    (X : HolderRoughPath (ContinuousLinearMap.mul ℝ ℝ) α (Set.Icc a b)) (x₀ : ℝ) :
    (anchoredTraceControlledPath hab X x₀).path = fun t ↦ ContinuousLinearMap.mul ℝ ℝ
      (anchoredTrace x₀ (controlledBasepoint hab) (fun st ↦ (X.val.1 st, X.val.2 st)) t) := rfl

/-- Gubinelli derivative of `RoughPath.anchoredTraceControlledPath`. -/
@[simp, grind =] theorem anchoredTraceControlledPath_deriv {a b : ℝ} (hab : a ≤ b) {α : ℝ≥0}
    (X : HolderRoughPath (ContinuousLinearMap.mul ℝ ℝ) α (Set.Icc a b)) (x₀ : ℝ) :
    (anchoredTraceControlledPath hab X x₀).deriv = fun _ ↦ ContinuousLinearMap.mul ℝ ℝ := rfl

/-- The controlled Taylor remainder of `RoughPath.anchoredTraceControlledPath` vanishes. -/
@[simp, grind =] theorem remainder_anchoredTraceControlledPath {a b : ℝ} (hab : a ≤ b) {α : ℝ≥0}
    (X : HolderRoughPath (ContinuousLinearMap.mul ℝ ℝ) α (Set.Icc a b)) (x₀ : ℝ) :
    (anchoredTraceControlledPath hab X x₀).remainder = 0 := by
  apply TwoParamHolderSpace.ext; rintro ⟨s, t⟩
  have hxt := X.property.anchoredTrace_add_fst x₀ (controlledBasepoint hab) s t; dsimp only at hxt
  rw [ControlledPath.remainder_apply, TwoParamHolderSpace.zero_apply,
    anchoredTraceControlledPath_path, anchoredTraceControlledPath_deriv]
  dsimp only; rw [hxt, map_add, add_sub_cancel_left, sub_self]

private lemma dyadicGermSum_anchoredTrace_eq_of_le {a b : ℝ} (hab : a ≤ b) {α : ℝ≥0}
    (X : HolderRoughPath (ContinuousLinearMap.mul ℝ ℝ) α (Set.Icc a b)) (x₀ : ℝ)
    (s t : Set.Icc a b) (hst : (s : ℝ) ≤ (t : ℝ)) (n : ℕ) :
    dyadicGermSum n
        (roughGerm hab X scalarRoughContraction (anchoredTraceControlledPath hab X x₀))
        ((s : ℝ), (t : ℝ)) =
      anchoredTrace x₀ (controlledBasepoint hab) (fun pq ↦ (X.val.1 pq, X.val.2 pq)) s *
        X.val.1 (s, t) + X.val.2 (s, t) := by
  have hsub : Set.Icc (s : ℝ) (t : ℝ) ⊆ Set.Icc a b :=
      (convex_Icc a b).ordConnected.out s.property t.property
  induction n with
  | zero =>
    rw [dyadicGermSum_zero, roughGerm_coe, anchoredTraceControlledPath_path,
      anchoredTraceControlledPath_deriv]
    simp only [scalarRoughContraction_apply, ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.id_apply, mul_one, one_smul]
  | succ n ih =>
    have hdiff := dyadicGermSum_sub_succ_eq_sum_germCoboundary n
      (roughGerm hab X scalarRoughContraction (anchoredTraceControlledPath hab X x₀)) s t
    have hsum0 : ∑ k : Fin (2 ^ n), germCoboundary
        (roughGerm hab X scalarRoughContraction (anchoredTraceControlledPath hab X x₀))
        (dyadicInterpNode n s t k.castSucc,
          (dyadicInterpNode n s t k.castSucc + dyadicInterpNode n s t k.succ) / 2,
          dyadicInterpNode n s t k.succ) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hu := hsub (dyadicInterpNode_mem_Icc n hst k.castSucc)
      have hw := hsub (dyadicInterpNode_mem_Icc n hst k.succ)
      have hv : (dyadicInterpNode n s t k.castSucc + dyadicInterpNode n s t k.succ) / 2 ∈
          Set.Icc a b := ⟨by linarith [hu.1, hw.1], by linarith [hu.2, hw.2]⟩
      let u' : Set.Icc a b := ⟨_, hu⟩; let v' : Set.Icc a b := ⟨_, hv⟩
      let w' : Set.Icc a b := ⟨_, hw⟩
      change germCoboundary _ ((u' : ℝ), (v' : ℝ), (w' : ℝ)) = 0
      rw [germCoboundary_roughGerm_coe X scalarRoughContraction scalarRoughContraction_mul
        (anchoredTraceControlledPath hab X x₀) u' v' w', remainder_anchoredTraceControlledPath,
        TwoParamHolderSpace.zero_apply, anchoredTraceControlledPath_deriv, sub_self, map_zero]
      simp
    rw [hsum0, sub_eq_zero] at hdiff; rw [← hdiff, ih]

/-- Exact rough integral $\int_s^t (x, 1)\,\mathrm{d}\mathbf{X} = x(s) X(s, t) + \mathbb{X}(s, t)$
for all $\alpha \ge 0$ and $s, t \in [a, b]$. -/
theorem roughIntegral_anchoredTraceControlledPath {a b : ℝ} (hab : a ≤ b) {α : ℝ≥0}
    (X : HolderRoughPath (ContinuousLinearMap.mul ℝ ℝ) α (Set.Icc a b)) (x₀ : ℝ)
    (s t : Set.Icc a b) :
    roughIntegral hab X scalarRoughContraction (anchoredTraceControlledPath hab X x₀) (s, t) =
      anchoredTrace x₀ (controlledBasepoint hab) (fun st ↦ (X.val.1 st, X.val.2 st)) s *
        X.val.1 (s, t) + X.val.2 (s, t) := by
  rw [roughIntegral_apply]; rcases le_or_gt (s : ℝ) (t : ℝ) with hst | hts
  · refine sewingMap_of_tendsto_of_le hst ?_
    simp_rw [dyadicGermSum_anchoredTrace_eq_of_le hab X x₀ s t hst]; exact tendsto_const_nhds
  · rw [sewingMap_swap_of_lt _ hts]
    have hle : sewingMap
          (roughGerm hab X scalarRoughContraction (anchoredTraceControlledPath hab X x₀))
          ((t : ℝ), (s : ℝ)) =
        anchoredTrace x₀ (controlledBasepoint hab) (fun st ↦ (X.val.1 st, X.val.2 st)) t *
          X.val.1 (t, s) + X.val.2 (t, s) := by
      refine sewingMap_of_tendsto_of_le hts.le ?_
      simp_rw [dyadicGermSum_anchoredTrace_eq_of_le hab X x₀ t s hts.le]; exact tendsto_const_nhds
    have hswap := X.property.swap_eq_chenInv s t
    have hfst_swap : X.val.1 (t, s) = -X.val.1 (s, t) := by
      simpa only [fst_chenInv] using congrArg Prod.fst hswap
    have hsnd_swap : X.val.2 (t, s) = -X.val.2 (s, t) + X.val.1 (s, t) * X.val.1 (s, t) := by
      have hmul : (ContinuousLinearMap.mul ℝ ℝ).toLinearMap₁₂ (X.val.1 (s, t)) (X.val.1 (s, t)) =
          X.val.1 (s, t) * X.val.1 (s, t) := rfl
      simpa only [snd_chenInv, hmul] using congrArg Prod.snd hswap
    have htr := X.property.anchoredTrace_add_fst x₀ (controlledBasepoint hab) s t
    dsimp only at htr; rw [hle, htr, hfst_swap, hsnd_swap]; ring

/-- Scalar weakly geometric rough integration by parts ($\alpha \ge 0$). -/
theorem roughIntegral_anchoredTraceControlledPath_of_isGeometricStepTwo {a b : ℝ} (hab : a ≤ b)
    {α : ℝ≥0} (X : HolderRoughPath (ContinuousLinearMap.mul ℝ ℝ) α (Set.Icc a b)) (x₀ : ℝ)
    (hgeom : ∀ p q : Set.Icc a b,
      IsGeometricStepTwo (ContinuousLinearMap.mul ℝ ℝ).toLinearMap₁₂
        (ContinuousLinearMap.id ℝ ℝ).toLinearMap (X.val.1 (p, q), X.val.2 (p, q)))
    (s t : Set.Icc a b) :
    roughIntegral hab X scalarRoughContraction (anchoredTraceControlledPath hab X x₀) (s, t) =
      (1 / 2 : ℝ) *
        (anchoredTrace x₀ (controlledBasepoint hab) (fun st ↦ (X.val.1 st, X.val.2 st)) t ^ 2 -
          anchoredTrace x₀ (controlledBasepoint hab) (fun st ↦
              (X.val.1 st, X.val.2 st)) s ^ 2) := by
  have hshuf := isGeometricStepTwo_iff.mp (hgeom s t)
  change X.val.2 (s, t) + X.val.2 (s, t) = X.val.1 (s, t) * X.val.1 (s, t) at hshuf
  have hsnd : X.val.2 (s, t) = (1 / 2 : ℝ) * X.val.1 (s, t) ^ 2 := by linarith [sq (X.val.1 (s, t))]
  have htr := X.property.anchoredTrace_add_fst x₀ (controlledBasepoint hab) s t
  dsimp only at htr; rw [roughIntegral_anchoredTraceControlledPath hab X x₀ s t, hsnd, htr]; ring

/-- Scalar Itô rough integration by parts with quadratic-variation drift $c \in \mathbb{R}$. -/
theorem roughIntegral_anchoredTraceControlledPath_of_ito {a b : ℝ} (hab : a ≤ b) {α : ℝ≥0}
    (X : HolderRoughPath (ContinuousLinearMap.mul ℝ ℝ) α (Set.Icc a b)) (x₀ c : ℝ)
    (hito : ∀ p q : Set.Icc a b,
      X.val.2 (p, q) = (1 / 2 : ℝ) * (X.val.1 (p, q)) ^ 2 - (1 / 2 : ℝ) * c * ((q : ℝ) - (p : ℝ)))
    (s t : Set.Icc a b) :
    roughIntegral hab X scalarRoughContraction (anchoredTraceControlledPath hab X x₀) (s, t) =
      (1 / 2 : ℝ) *
        (anchoredTrace x₀ (controlledBasepoint hab) (fun st ↦ (X.val.1 st, X.val.2 st)) t ^ 2 -
          anchoredTrace x₀ (controlledBasepoint hab) (fun st ↦ (X.val.1 st, X.val.2 st)) s ^ 2) -
        (1 / 2 : ℝ) * c * ((t : ℝ) - (s : ℝ)) := by
  have htr := X.property.anchoredTrace_add_fst x₀ (controlledBasepoint hab) s t
  dsimp only at htr
  rw [roughIntegral_anchoredTraceControlledPath hab X x₀ s t, hito s t, htr]; ring
end ScalarAnchoredTrace

end RoughPath
