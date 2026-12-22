module

public import PaperLib.Geometry.Metric.FirmlyNonexpansive
public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone

/-!
# Jointly Firmly Nonexpansive Maximally Monotone Resolvents

This module establishes the reusable Hilbert-space resolvent family properties due to
Leu\c{s}tean--Nicolae--Sipo\c{s}: for any maximally monotone operator $A : H \to \mathcal{P}(H)$
on a real Hilbert space $H$ and any family of positive step parameters $(\gamma_i)_{i \in I}$, the
resolvent family $(J_{\gamma_i A})_{i \in I}$ is jointly $(P_2)$, jointly firmly nonexpansive with
respect to the affine $W$-hyperbolic structure, and satisfies condition~(C1) (giving the explicit
step-perturbation estimate), each individual resolvent $J_{\gamma A}$ is $1$-Lipschitz, $(P_2)$,
and $W$-hyperbolic firmly nonexpansive, and the common fixed-point set
$\bigcap_{i \in I} \mathrm{Fix}(J_{\gamma_i A})$ coincides with $\mathrm{zer}(A)$ whenever $I$ is
nonempty. It also provides explicit resolvent formulas for scalar multiples of the identity and
nontrivial positive and monotonicity-sharpness witnesses.

## Main declarations

- `MonotoneOperator.IsMaximalMonotone.isJointlyP2_resolvent`
- `MonotoneOperator.IsMaximalMonotone.isJointlyFirmlyNonexpansive_resolvent`
- `MonotoneOperator.IsMaximalMonotone.isConditionC1_resolvent`
- `MonotoneOperator.IsMaximalMonotone.isP2_resolvent`
- `MonotoneOperator.IsMaximalMonotone.isFirmlyNonexpansive_ofNormedSpace_resolvent`
- `MonotoneOperator.IsMaximalMonotone.lipschitzWith_one_resolvent`
- `MonotoneOperator.IsMaximalMonotone.norm_resolvent_sub_resolvent_le`
- `MonotoneOperator.IsMaximalMonotone.iInter_fixedPoints_resolvent`
- `MonotoneOperator.existsUnique_resolvent_ofFun_smul`
- `MonotoneOperator.resolvent_ofFun_smul`
- `MonotoneOperator.resolvent_ofFun_id`
- `MonotoneOperator.exists_isJointlyFirmlyNonexpansive_resolvent_nontrivial`
- `MonotoneOperator.exists_not_isSetMonotone_resolvent_not_isJointlyFirmlyNonexpansive`

## References

* Horaţiu Cheval, Laurenţiu Leuştean, *Linear rates of asymptotic regularity for Halpern-type
  iterations*, arXiv:2303.05406 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace

namespace MonotoneOperator

/-! ### Jointly Firmly Nonexpansive Resolvent Families -/

section JointResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For every maximally monotone operator $A$ on a real Hilbert space $H$ and every family of
positive parameters $\gamma : \iota \to \mathbb{R}$, the resolvent family
$(J_{\gamma_i A})_{i \in \iota}$ is jointly $(P_2)$ with respect to $\gamma$. -/
theorem IsMaximalMonotone.isJointlyP2_resolvent {ι : Type*} {A : H → Set H}
    (hA : IsMaximalMonotone A) {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i) :
    Metric.IsJointlyP2 (fun i ↦ resolvent A (γ i)) γ := by
  rw [Metric.isJointlyP2_inner_iff]
  refine ⟨hγ, fun n m x y ↦ ?_⟩
  set u : H := resolvent A (γ n) x
  set v : H := resolvent A (γ m) y
  have hmono : 0 ≤ ⟪u - v, (γ n)⁻¹ • (x - u) - (γ m)⁻¹ • (y - v)⟫_ℝ :=
    hA.isSetMonotone (hA.sub_resolvent_mem (hγ n) x) (hA.sub_resolvent_mem (hγ m) y)
  have hscaled : 0 ≤ (γ n * γ m) * ⟪u - v, (γ n)⁻¹ • (x - u) - (γ m)⁻¹ • (y - v)⟫_ℝ :=
    mul_nonneg (mul_pos (hγ n) (hγ m)).le hmono
  have hexp : (γ n * γ m) * ⟪u - v, (γ n)⁻¹ • (x - u) - (γ m)⁻¹ • (y - v)⟫_ℝ =
      γ m * ⟪x - u, u - v⟫_ℝ + γ n * ⟪y - v, v - u⟫_ℝ := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (u - v) (x - u),
      show ⟪u - v, y - v⟫_ℝ = -⟪y - v, v - u⟫_ℝ by
        rw [real_inner_comm, ← neg_sub v u, inner_neg_right]]
    field_simp [(hγ n).ne', (hγ m).ne']
    ring
  linarith

/-- For every maximally monotone operator $A$ on a real Hilbert space $H$ and every family of
positive parameters $\gamma : \iota \to \mathbb{R}$, the resolvent family
$(J_{\gamma_i A})_{i \in \iota}$ is jointly firmly nonexpansive with respect to the affine
$W$-hyperbolic structure on $H$. -/
theorem IsMaximalMonotone.isJointlyFirmlyNonexpansive_resolvent {ι : Type*} {A : H → Set H}
    (hA : IsMaximalMonotone A) {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i) :
    (Metric.WHyperbolicSpace.ofNormedSpace H).IsJointlyFirmlyNonexpansive
      (fun i ↦ resolvent A (γ i)) γ :=
  Metric.WHyperbolicSpace.isJointlyFirmlyNonexpansive_ofNormedSpace_iff_isJointlyP2.mpr
    (hA.isJointlyP2_resolvent hγ)

/-- For every maximally monotone operator $A$ on a real Hilbert space $H$ and every family of
positive parameters $\gamma : \iota \to \mathbb{R}$, the resolvent family
$(J_{\gamma_i A})_{i \in \iota}$ satisfies condition~(C1) with respect to $\gamma$. -/
theorem IsMaximalMonotone.isConditionC1_resolvent {ι : Type*} {A : H → Set H}
    (hA : IsMaximalMonotone A) {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i) :
    Metric.IsConditionC1 (fun i ↦ resolvent A (γ i)) γ :=
  (hA.isJointlyP2_resolvent hγ).isConditionC1

/-- For every maximally monotone operator $A$ on a real Hilbert space $H$ and $\gamma > 0$, the
resolvent $J_{\gamma A}$ satisfies metric property~$(P_2)$. -/
theorem IsMaximalMonotone.isP2_resolvent {A : H → Set H} (hA : IsMaximalMonotone A)
    {γ : ℝ} (hγ : 0 < γ) : Metric.IsP2 (resolvent A γ) :=
  (hA.isJointlyP2_resolvent (γ := fun _ : Unit ↦ γ) fun _ ↦ hγ).isP2 ()

/-- For every maximally monotone operator $A$ on a real Hilbert space $H$ and $\gamma > 0$, the
resolvent $J_{\gamma A}$ is firmly nonexpansive with respect to the affine $W$-hyperbolic
structure on $H$. -/
theorem IsMaximalMonotone.isFirmlyNonexpansive_ofNormedSpace_resolvent {A : H → Set H}
    (hA : IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) :
    (Metric.WHyperbolicSpace.ofNormedSpace H).IsFirmlyNonexpansive (resolvent A γ) :=
  Metric.WHyperbolicSpace.isFirmlyNonexpansive_ofNormedSpace_iff.mpr
    (hA.isFirmlyNonexpansive_resolvent hγ)

/-- For every maximally monotone operator $A$ on a real Hilbert space $H$ and $\gamma > 0$, the
resolvent $J_{\gamma A}$ is $1$-Lipschitz. -/
theorem IsMaximalMonotone.lipschitzWith_one_resolvent {A : H → Set H} (hA : IsMaximalMonotone A)
    {γ : ℝ} (hγ : 0 < γ) : LipschitzWith 1 (resolvent A γ) :=
  (hA.isFirmlyNonexpansive_resolvent hγ).lipschitzWith_one

/-- Resolvent step-perturbation bound from condition~(C1): for maximally monotone $A$ on a real
Hilbert space $H$ and $\gamma, \mu > 0$,
$\|J_{\gamma A}(y) - J_{\mu A}(y)\| \le \frac{|\gamma - \mu|}{\gamma} \|y - J_{\gamma A}(y)\|$. -/
theorem IsMaximalMonotone.norm_resolvent_sub_resolvent_le {A : H → Set H}
    (hA : IsMaximalMonotone A) {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) (y : H) :
    ‖resolvent A γ y - resolvent A μ y‖ ≤ |γ - μ| / γ * ‖y - resolvent A γ y‖ := by
  let g : Bool → ℝ := fun b ↦ if b then γ else μ
  have hg : ∀ b : Bool, 0 < g b := fun b ↦ by cases b <;> simpa [g]
  simpa only [g, ↓reduceIte, Bool.false_eq_true, dist_eq_norm] using
    (hA.isConditionC1_resolvent hg).dist_le true false y

/-- For every maximally monotone operator $A$ on a real Hilbert space $H$ and every nonempty family
of positive parameters $\gamma : \iota \to \mathbb{R}$, the common fixed-point set of
$(J_{\gamma_i A})_{i \in \iota}$ equals $\mathrm{zer}(A)$. -/
theorem IsMaximalMonotone.iInter_fixedPoints_resolvent {ι : Type*} [Nonempty ι] {A : H → Set H}
    (hA : IsMaximalMonotone A) {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i) :
    (⋂ i : ι, Function.fixedPoints (resolvent A (γ i))) = zeroSet A := by
  ext x
  simp only [Set.mem_iInter, Function.mem_fixedPoints_iff]
  exact ⟨fun hx ↦ Nonempty.elim ‹Nonempty ι› fun i ↦ (hA.isFixedPt_resolvent_iff (hγ i)).mp (hx i),
    fun hx i ↦ (hA.isFixedPt_resolvent_iff (hγ i)).mpr hx⟩

end JointResolvent

/-! ### Scalar Resolvent Formulas and Nontrivial Witnesses -/

section Witnesses

/-- For any real module $H$ and scalars $c, \gamma \in \mathbb{R}$ with $1 + \gamma c \neq 0$, the
resolvent inclusion $y \in x + \gamma (c x)$ admits a unique solution for every $y \in H$. -/
theorem existsUnique_resolvent_ofFun_smul {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {c γ : ℝ} (h : 1 + γ * c ≠ 0) (y : H) :
    ∃! x : H, ∃ u ∈ ofFun (fun z : H ↦ c • z) x, x + γ • u = y := by
  have hlin : ∀ z : H, z + γ • (c • z) = (1 + γ * c) • z := fun z ↦ by
    rw [smul_smul, add_smul, one_smul]
  refine ⟨(1 + γ * c)⁻¹ • y, ⟨c • ((1 + γ * c)⁻¹ • y), mem_ofFun_iff.mpr rfl,
    by rw [hlin, smul_inv_smul₀ h]⟩, fun x' ⟨u, hu, heq⟩ ↦ ?_⟩
  rw [mem_ofFun_iff] at hu
  rw [hu, hlin] at heq
  rw [← heq, inv_smul_smul₀ h]

/-- Closed-form resolvent of scalar multiplication `ofFun (fun z ↦ c • z)` whenever
$1 + \gamma c \neq 0$: `resolvent (ofFun (fun z ↦ c • z)) γ y = (1 + γ * c)⁻¹ • y`. -/
theorem resolvent_ofFun_smul {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {c γ : ℝ} (h : 1 + γ * c ≠ 0) (y : H) :
    resolvent (ofFun (fun z : H ↦ c • z)) γ y = (1 + γ * c)⁻¹ • y := by
  obtain ⟨u, hu, heq⟩ := resolvent_spec_of_exists (existsUnique_resolvent_ofFun_smul h y).exists
  rw [mem_ofFun_iff] at hu
  have hmul : (1 + γ * c) • resolvent (ofFun (fun z : H ↦ c • z)) γ y = y := by
    rw [add_smul, one_smul, ← smul_smul, ← hu, heq]
  exact (inv_smul_smul₀ h _).symm.trans (congrArg ((1 + γ * c)⁻¹ • ·) hmul)

/-- Closed-form resolvent of the identity operator `ofFun id` whenever $1 + \gamma \neq 0$:
`resolvent (ofFun id) γ y = (1 + γ)⁻¹ • y`. -/
theorem resolvent_ofFun_id {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {γ : ℝ} (h : 1 + γ ≠ 0) (y : H) :
    resolvent (ofFun (id : H → H)) γ y = (1 + γ)⁻¹ • y := by
  have hid : (fun z : H ↦ (1 : ℝ) • z) = (id : H → H) := funext fun _ ↦ one_smul ℝ _
  have h1 : 1 + γ * (1 : ℝ) ≠ 0 := by simpa only [mul_one] using h
  simpa only [hid, mul_one] using resolvent_ofFun_smul (H := H) h1 y

/-- Nontrivial positive witness on any nontrivial real Hilbert space $H$: the maximally monotone
identity operator $A = \widehat{\mathrm{Id}}$ with step parameters
$\gamma_n = (n + 2) / (n + 1)$ has resolvents $J_{\gamma_n A}(x) = (1 + \gamma_n)^{-1} x$ moving a
nonzero point, is jointly firmly nonexpansive, jointly $(P_2)$, and satisfies condition~(C1), and
has common fixed-point set $\{0\}$. -/
theorem exists_isJointlyFirmlyNonexpansive_resolvent_nontrivial (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    let A : H → Set H := ofFun (id : H → H)
    let γ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2) / ((n : ℝ) + 1)
    IsMaximalMonotone A ∧
      (∀ n x, resolvent A (γ n) x = (1 + γ n)⁻¹ • x) ∧
      (∃ v : H, v ≠ 0 ∧ resolvent A (γ 0) v ≠ v) ∧
      (Metric.WHyperbolicSpace.ofNormedSpace H).IsJointlyFirmlyNonexpansive
        (fun n ↦ resolvent A (γ n)) γ ∧
      Metric.IsJointlyP2 (fun n ↦ resolvent A (γ n)) γ ∧
      Metric.IsConditionC1 (fun n ↦ resolvent A (γ n)) γ ∧
      (⋂ n : ℕ, Function.fixedPoints (resolvent A (γ n))) = {0} := by
  intro A γ
  have hA : IsMaximalMonotone A := isMaximalMonotone_ofFun_id
  have hγ : ∀ n : ℕ, 0 < γ n := fun n ↦ by dsimp only [γ]; positivity
  have hres : ∀ n x, resolvent A (γ n) x = (1 + γ n)⁻¹ • x := fun n x ↦
    resolvent_ofFun_id (by linarith [hγ n]) x
  have hdisp : ∃ v : H, v ≠ 0 ∧ resolvent A (γ 0) v ≠ v := by
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    refine ⟨v, hv, fun heq ↦ hv ?_⟩
    rw [hres 0 v] at heq
    have hsub : ((1 + γ 0)⁻¹ - (1 : ℝ)) • v = 0 := by
      rw [sub_smul, one_smul, heq, sub_self]
    have hcoeff : (1 + γ 0)⁻¹ - (1 : ℝ) ≠ 0 := by
      dsimp only [γ]
      norm_num
    exact (smul_eq_zero.mp hsub).resolve_left hcoeff
  have hfix : (⋂ n : ℕ, Function.fixedPoints (resolvent A (γ n))) = {0} := by
    rw [hA.iInter_fixedPoints_resolvent hγ, zeroSet_ofFun]
    ext x
    simp
  exact ⟨hA, hres, hdisp, hA.isJointlyFirmlyNonexpansive_resolvent hγ,
    hA.isJointlyP2_resolvent hγ, hA.isConditionC1_resolvent hγ, hfix⟩

/-- Sharpness witness showing monotonicity is essential on any nontrivial real inner product space
$H$: for $A(x) = \{-2 x\}$, $A$ fails monotonicity, yet $y \in x + 1 \cdot A(x)$ admits a globally
unique solution $J_A(y) = -y$ for every $y \in H$, while the constant family
$(J_A)_{n \in \mathbb{N}}$ with $\gamma_n \equiv 1$ fails both joint firm nonexpansiveness and
joint~$(P_2)$. -/
theorem exists_not_isSetMonotone_resolvent_not_isJointlyFirmlyNonexpansive (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    let A : H → Set H := ofFun (fun x : H ↦ (-2 : ℝ) • x)
    ¬ IsSetMonotone A ∧
      (∀ y : H, ∃! x : H, ∃ u ∈ A x, x + (1 : ℝ) • u = y) ∧
      (∀ y : H, resolvent A 1 y = -y) ∧
      ¬ (Metric.WHyperbolicSpace.ofNormedSpace H).IsJointlyFirmlyNonexpansive
        (fun _ : ℕ ↦ resolvent A 1) (fun _ ↦ (1 : ℝ)) ∧
      ¬ Metric.IsJointlyP2 (fun _ : ℕ ↦ resolvent A 1) (fun _ ↦ (1 : ℝ)) := by
  intro A
  have hnot_mono : ¬ IsSetMonotone A := by
    intro hmono
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have hineq : 0 ≤ ⟪v - 0, (-2 : ℝ) • v - (-2 : ℝ) • (0 : H)⟫_ℝ :=
      hmono (x := v) (y := 0) (mem_ofFun_iff.mpr rfl) (mem_ofFun_iff.mpr rfl)
    rw [sub_zero, smul_zero, sub_zero, real_inner_smul_right, real_inner_self_eq_norm_sq] at hineq
    linarith [sq_pos_of_pos (norm_pos_iff.mpr hv)]
  have hne : (1 : ℝ) + (1 : ℝ) * (-2 : ℝ) ≠ 0 := by norm_num
  have huniq : ∀ y : H, ∃! x : H, ∃ u ∈ A x, x + (1 : ℝ) • u = y :=
    existsUnique_resolvent_ofFun_smul hne
  have hres : ∀ y : H, resolvent A 1 y = -y := fun y ↦ by
    rw [resolvent_ofFun_smul hne y]
    norm_num
  have hfun : resolvent A 1 = fun y : H ↦ -y := funext hres
  have hsep := Metric.exists_lipschitzWith_one_not_isP2_and_not_isFirmlyNonexpansive H
  refine ⟨hnot_mono, huniq, hres, ?_, ?_⟩
  · simpa only [hfun] using hsep.2.2.2.2.2
  · simpa only [hfun] using hsep.2.2.2.2.1

end Witnesses

end MonotoneOperator
