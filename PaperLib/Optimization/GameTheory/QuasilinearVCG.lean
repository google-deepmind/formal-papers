module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quasilinear Mechanism Design, Vickrey–Clarke–Groves Mechanisms, and the Clarke Pivot Rule

This module develops the theory of direct revelation mechanisms under quasilinear preferences over
arbitrary outcome spaces $\alpha$ and agent index types $\iota$ (Vickrey 1961; Clarke 1971;
Groves 1973; Green–Laffont 1977; Nisan–Ronen 2001). All results are proved under standard Lean
axioms.

- **Quasilinear direct revelation mechanisms**: quasilinear utility (`quasilinearUtility`),
  dominant-strategy incentive compatibility on product domains and on the full valuation space
  (`IsDSICOn`, `IsDSIC`), ex-post individual rationality (`IsExPostIROn`, `IsExPostIR`),
  truthful-profile equivalences, and domain monotonicity.
- **Welfare maximization and VCG mechanisms**: utilitarian social-welfare maximization
  (`MaximizesWelfareOn`, `MaximizesWelfare`), Groves payment schemes (`grovesPayment`), VCG
  mechanisms (`IsVCGMechanismOn`, `IsVCGMechanism`), and **Groves' truthfulness theorem**
  (`isDSICOn_of_isVCGMechanismOn`, `isDSIC_of_isVCGMechanism`).
- **Clarke pivot rule and sharpness**: the Clarke externality pivot (`clarkePivot`) and payment
  rule (`clarkePayment`) over finite nonempty outcome spaces, unconditional payment nonnegativity
  (`clarkePayment_nonneg`), DSIC (`isDSICOn_clarkePayment`, `isDSIC_clarkePayment`), nonnegative
  valuation ex-post IR (`isExPostIROn_clarkePayment`), canonical welfare maximization
  (`welfareMaximizer`), and sharpness counterexamples (`not_isDSICOn_zero_of_maximizesWelfareOn`,
  `not_isDSIC_zero_of_maximizesWelfare`, `not_isExPostIR_clarkePayment`).

## Main declarations

- `MechanismDesign.quasilinearUtility`, `MechanismDesign.IsDSICOn`, `MechanismDesign.IsDSIC`,
  `MechanismDesign.IsExPostIROn`, `MechanismDesign.IsExPostIR`.
- `MechanismDesign.MaximizesWelfareOn`, `MechanismDesign.MaximizesWelfare`,
  `MechanismDesign.grovesPayment`, `MechanismDesign.IsVCGMechanismOn`,
  `MechanismDesign.IsVCGMechanism`, `MechanismDesign.isDSICOn_of_isVCGMechanismOn`,
  `MechanismDesign.isDSIC_of_isVCGMechanism`.
- `MechanismDesign.clarkePivot`, `MechanismDesign.clarkePayment`,
  `MechanismDesign.clarkePayment_nonneg`, `MechanismDesign.isDSICOn_clarkePayment`,
  `MechanismDesign.isDSIC_clarkePayment`, `MechanismDesign.isExPostIROn_clarkePayment`.
- `MechanismDesign.welfareMaximizer`, `MechanismDesign.maximizesWelfare_welfareMaximizer`,
  `MechanismDesign.not_isDSICOn_zero_of_maximizesWelfareOn`,
  `MechanismDesign.not_isDSIC_zero_of_maximizesWelfare`,
  `MechanismDesign.not_isExPostIR_clarkePayment`.
-/

public section

namespace MechanismDesign

/-! ### Quasilinear utility, DSIC, and ex-post individual rationality -/

section QuasilinearMechanism

variable {ι α : Type*}

/-- Quasilinear utility $v_i(f(b)) - p_i(b)$ of agent $i$ with true valuation
$v_i : \alpha \to \mathbb{R}$ at reported profile $b : \iota \to \alpha \to \mathbb{R}$ under
allocation rule $f$ and payment rule $p$. -/
def quasilinearUtility (f : (ι → α → ℝ) → α) (p : (ι → α → ℝ) → ι → ℝ)
    (v_i : α → ℝ) (b : ι → α → ℝ) (i : ι) : ℝ :=
  v_i (f b) - p b i

theorem quasilinearUtility_def (f : (ι → α → ℝ) → α) (p : (ι → α → ℝ) → ι → ℝ)
    (v_i : α → ℝ) (b : ι → α → ℝ) (i : ι) :
    quasilinearUtility f p v_i b i = v_i (f b) - p b i := by
  rfl

@[simp, grind =]
theorem quasilinearUtility_apply (f : (ι → α → ℝ) → α) (p : (ι → α → ℝ) → ι → ℝ)
    (v_i : α → ℝ) (b : ι → α → ℝ) (i : ι) :
    quasilinearUtility f p v_i b i = v_i (f b) - p b i := by
  rfl

/-- Dominant-strategy incentive compatibility (DSIC / truthfulness) of mechanism $(f, p)$ on the
product valuation domain $\prod_{i \in \iota} V_i$: for every agent $i$, true valuation
$v_i \in V_i$, admissible bid profile $b \in \prod_j V_j$, and unilateral report $b'_i \in V_i$,
truthful reporting $(v_i, b_{-i})$ achieves at least the utility of $(b'_i, b_{-i})$. -/
def IsDSICOn (f : (ι → α → ℝ) → α) (p : (ι → α → ℝ) → ι → ℝ)
    (V : ι → Set (α → ℝ)) : Prop := by
  classical
  exact ∀ (i : ι) (v_i : α → ℝ), v_i ∈ V i →
    ∀ (b : ι → α → ℝ), (∀ j, b j ∈ V j) →
      ∀ b'_i ∈ V i,
        quasilinearUtility f p v_i (Function.update b i b'_i) i ≤
          quasilinearUtility f p v_i (Function.update b i v_i) i

theorem isDSICOn_def [DecidableEq ι] (f : (ι → α → ℝ) → α) (p : (ι → α → ℝ) → ι → ℝ)
    (V : ι → Set (α → ℝ)) :
    IsDSICOn f p V =
      (∀ (i : ι) (v_i : α → ℝ), v_i ∈ V i →
        ∀ (b : ι → α → ℝ), (∀ j, b j ∈ V j) →
          ∀ b'_i ∈ V i,
            quasilinearUtility f p v_i (Function.update b i b'_i) i ≤
              quasilinearUtility f p v_i (Function.update b i v_i) i) := by
  unfold IsDSICOn; congr!

@[grind =]
theorem isDSICOn_iff [DecidableEq ι] {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ}
    {V : ι → Set (α → ℝ)} :
    IsDSICOn f p V ↔
      ∀ (i : ι) (v_i : α → ℝ), v_i ∈ V i →
        ∀ (b : ι → α → ℝ), (∀ j, b j ∈ V j) →
          ∀ b'_i ∈ V i,
            quasilinearUtility f p v_i (Function.update b i b'_i) i ≤
              quasilinearUtility f p v_i (Function.update b i v_i) i :=
  Eq.to_iff (isDSICOn_def f p V)

/-- Truthful-profile reformulation of `IsDSICOn`: $(f, p)$ is DSIC on $\prod_j V_j$ if and only if
no agent $i$ can strictly gain by unilaterally deviating from a truthful profile $v \in \prod_j V_j$
to another valuation $b'_i \in V_i$. -/
theorem isDSICOn_iff_forall_profile [DecidableEq ι] {f : (ι → α → ℝ) → α}
    {p : (ι → α → ℝ) → ι → ℝ} {V : ι → Set (α → ℝ)} :
    IsDSICOn f p V ↔
      ∀ v : ι → α → ℝ, (∀ j, v j ∈ V j) →
        ∀ (i : ι), ∀ b'_i ∈ V i,
          quasilinearUtility f p (v i) (Function.update v i b'_i) i ≤
            quasilinearUtility f p (v i) v i := by
  rw [isDSICOn_iff]
  refine ⟨fun h v hv i b'_i hb' ↦ ?_, fun h i v_i hv_i b hb b'_i hb' ↦ ?_⟩
  · simpa only [Function.update_eq_self] using h i (v i) (hv i) v hv b'_i hb'
  · have hmem : ∀ j, Function.update b i v_i j ∈ V j := fun j ↦ by
      rcases eq_or_ne j i with rfl | hne
      · simpa only [Function.update_self] using hv_i
      · simpa only [Function.update_of_ne hne] using hb j
    simpa only [Function.update_self, Function.update_idem] using
      h (Function.update b i v_i) hmem i b'_i hb'

/-- Domain monotonicity of `IsDSICOn`: restricting admissible valuation sets preserves DSIC. -/
theorem IsDSICOn.mono {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ}
    {V₁ V₂ : ι → Set (α → ℝ)} (h : IsDSICOn f p V₂) (hsub : ∀ i, V₁ i ⊆ V₂ i) :
    IsDSICOn f p V₁ := by
  classical
  rw [isDSICOn_iff] at h ⊢
  exact fun i v_i hv_i b hb b'_i hb' ↦
    h i v_i (hsub i hv_i) b (fun j ↦ hsub j (hb j)) b'_i (hsub i hb')

/-- Unrestricted dominant-strategy incentive compatibility (DSIC / truthfulness) of mechanism
$(f, p)$ across all valuations in $\mathbb{R}^\alpha$. -/
def IsDSIC (f : (ι → α → ℝ) → α) (p : (ι → α → ℝ) → ι → ℝ) : Prop := by
  classical
  exact ∀ (i : ι) (v_i : α → ℝ) (b : ι → α → ℝ) (b'_i : α → ℝ),
    quasilinearUtility f p v_i (Function.update b i b'_i) i ≤
      quasilinearUtility f p v_i (Function.update b i v_i) i

theorem isDSIC_def [DecidableEq ι] (f : (ι → α → ℝ) → α) (p : (ι → α → ℝ) → ι → ℝ) :
    IsDSIC f p =
      (∀ (i : ι) (v_i : α → ℝ) (b : ι → α → ℝ) (b'_i : α → ℝ),
        quasilinearUtility f p v_i (Function.update b i b'_i) i ≤
          quasilinearUtility f p v_i (Function.update b i v_i) i) := by
  unfold IsDSIC; congr!

@[grind =]
theorem isDSIC_iff [DecidableEq ι] {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ} :
    IsDSIC f p ↔
      ∀ (i : ι) (v_i : α → ℝ) (b : ι → α → ℝ) (b'_i : α → ℝ),
        quasilinearUtility f p v_i (Function.update b i b'_i) i ≤
          quasilinearUtility f p v_i (Function.update b i v_i) i :=
  Eq.to_iff (isDSIC_def f p)

@[simp]
theorem isDSICOn_univ_iff {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ} :
    IsDSICOn f p (fun _ ↦ Set.univ) ↔ IsDSIC f p := by
  classical
  simp only [isDSICOn_iff, Set.mem_univ, forall_const, isDSIC_iff]

/-- Truthful-profile reformulation of unrestricted `IsDSIC`. -/
theorem isDSIC_iff_forall_profile [DecidableEq ι] {f : (ι → α → ℝ) → α}
    {p : (ι → α → ℝ) → ι → ℝ} :
    IsDSIC f p ↔
      ∀ (v : ι → α → ℝ) (i : ι) (b'_i : α → ℝ),
        quasilinearUtility f p (v i) (Function.update v i b'_i) i ≤
          quasilinearUtility f p (v i) v i := by
  rw [← isDSICOn_univ_iff, isDSICOn_iff_forall_profile]
  simp only [Set.mem_univ, forall_const]

/-- Unrestricted `IsDSIC` implies `IsDSICOn` on every valuation domain $V$. -/
theorem IsDSIC.isDSICOn {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ}
    (h : IsDSIC f p) (V : ι → Set (α → ℝ)) : IsDSICOn f p V :=
  (isDSICOn_univ_iff.mpr h).mono fun _ _ _ ↦ trivial

/-- Ex-post individual rationality (voluntary participation) of mechanism $(f, p)$ on the product
valuation domain $\prod_{i \in \iota} V_i$: truthful reporting guarantees nonnegative quasilinear
utility against all admissible rival bid profiles. -/
def IsExPostIROn (f : (ι → α → ℝ) → α) (p : (ι → α → ℝ) → ι → ℝ)
    (V : ι → Set (α → ℝ)) : Prop := by
  classical
  exact ∀ (i : ι) (v_i : α → ℝ), v_i ∈ V i →
    ∀ (b : ι → α → ℝ), (∀ j, b j ∈ V j) →
      0 ≤ quasilinearUtility f p v_i (Function.update b i v_i) i

theorem isExPostIROn_def [DecidableEq ι] (f : (ι → α → ℝ) → α) (p : (ι → α → ℝ) → ι → ℝ)
    (V : ι → Set (α → ℝ)) :
    IsExPostIROn f p V =
      (∀ (i : ι) (v_i : α → ℝ), v_i ∈ V i →
        ∀ (b : ι → α → ℝ), (∀ j, b j ∈ V j) →
          0 ≤ quasilinearUtility f p v_i (Function.update b i v_i) i) := by
  unfold IsExPostIROn; congr!

@[grind =]
theorem isExPostIROn_iff [DecidableEq ι] {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ}
    {V : ι → Set (α → ℝ)} :
    IsExPostIROn f p V ↔
      ∀ (i : ι) (v_i : α → ℝ), v_i ∈ V i →
        ∀ (b : ι → α → ℝ), (∀ j, b j ∈ V j) →
          0 ≤ quasilinearUtility f p v_i (Function.update b i v_i) i :=
  Eq.to_iff (isExPostIROn_def f p V)

/-- Truthful-profile reformulation of `IsExPostIROn`: $(f, p)$ is ex-post individually rational on
$\prod_j V_j$ if and only if $0 \le u_i(v_i, v)$ for every profile $v \in \prod_j V_j$ and agent
$i$. -/
theorem isExPostIROn_iff_forall_profile {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ}
    {V : ι → Set (α → ℝ)} :
    IsExPostIROn f p V ↔
      ∀ v : ι → α → ℝ, (∀ j, v j ∈ V j) →
        ∀ i : ι, 0 ≤ quasilinearUtility f p (v i) v i := by
  classical
  rw [isExPostIROn_iff]
  refine ⟨fun h v hv i ↦ ?_, fun h i v_i hv_i b hb ↦ ?_⟩
  · simpa only [Function.update_eq_self] using h i (v i) (hv i) v hv
  · have hmem : ∀ j, Function.update b i v_i j ∈ V j := fun j ↦ by
      rcases eq_or_ne j i with rfl | hne
      · simpa only [Function.update_self] using hv_i
      · simpa only [Function.update_of_ne hne] using hb j
    simpa only [Function.update_self] using h (Function.update b i v_i) hmem i

/-- Domain monotonicity of `IsExPostIROn`: restricting admissible valuation sets preserves ex-post
individual rationality. -/
theorem IsExPostIROn.mono {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ}
    {V₁ V₂ : ι → Set (α → ℝ)} (h : IsExPostIROn f p V₂) (hsub : ∀ i, V₁ i ⊆ V₂ i) :
    IsExPostIROn f p V₁ := by
  rw [isExPostIROn_iff_forall_profile] at h ⊢
  exact fun v hv i ↦ h v (fun j ↦ hsub j (hv j)) i

/-- Unrestricted ex-post individual rationality across all valuations in $\mathbb{R}^\alpha$. -/
def IsExPostIR (f : (ι → α → ℝ) → α) (p : (ι → α → ℝ) → ι → ℝ) : Prop := by
  classical
  exact ∀ (i : ι) (v_i : α → ℝ) (b : ι → α → ℝ),
    0 ≤ quasilinearUtility f p v_i (Function.update b i v_i) i

theorem isExPostIR_def [DecidableEq ι] (f : (ι → α → ℝ) → α) (p : (ι → α → ℝ) → ι → ℝ) :
    IsExPostIR f p =
      (∀ (i : ι) (v_i : α → ℝ) (b : ι → α → ℝ),
        0 ≤ quasilinearUtility f p v_i (Function.update b i v_i) i) := by
  unfold IsExPostIR; congr!

@[grind =]
theorem isExPostIR_iff [DecidableEq ι] {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ} :
    IsExPostIR f p ↔
      ∀ (i : ι) (v_i : α → ℝ) (b : ι → α → ℝ),
        0 ≤ quasilinearUtility f p v_i (Function.update b i v_i) i :=
  Eq.to_iff (isExPostIR_def f p)

@[simp]
theorem isExPostIROn_univ_iff {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ} :
    IsExPostIROn f p (fun _ ↦ Set.univ) ↔ IsExPostIR f p := by
  classical
  simp only [isExPostIROn_iff, Set.mem_univ, forall_const, isExPostIR_iff]

/-- Truthful-profile reformulation of unrestricted `IsExPostIR`. -/
theorem isExPostIR_iff_forall_profile {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ} :
    IsExPostIR f p ↔ ∀ (v : ι → α → ℝ) (i : ι), 0 ≤ quasilinearUtility f p (v i) v i := by
  rw [← isExPostIROn_univ_iff, isExPostIROn_iff_forall_profile]
  simp only [Set.mem_univ, forall_const]

/-- Unrestricted `IsExPostIR` implies `IsExPostIROn` on every valuation domain $V$. -/
theorem IsExPostIR.isExPostIROn {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ}
    (h : IsExPostIR f p) (V : ι → Set (α → ℝ)) : IsExPostIROn f p V :=
  (isExPostIROn_univ_iff.mpr h).mono fun _ _ _ ↦ trivial

end QuasilinearMechanism

/-! ### Utilitarian welfare maximization, Groves payments, and VCG truthfulness -/

section WelfareAndVCG

variable {ι α : Type*} [Fintype ι]

/-- Allocation rule $f$ maximizes utilitarian social welfare on $\prod_{i \in \iota} V_i$ if
$\sum_{i \in \iota} b_i(a) \le \sum_{i \in \iota} b_i(f(b))$ for every admissible profile
$b \in \prod_i V_i$ and candidate outcome $a \in \alpha$. -/
def MaximizesWelfareOn (f : (ι → α → ℝ) → α) (V : ι → Set (α → ℝ)) : Prop :=
  ∀ b : ι → α → ℝ, (∀ i, b i ∈ V i) → ∀ a : α, ∑ i : ι, b i a ≤ ∑ i : ι, b i (f b)

theorem maximizesWelfareOn_def (f : (ι → α → ℝ) → α) (V : ι → Set (α → ℝ)) :
    MaximizesWelfareOn f V =
      (∀ b : ι → α → ℝ, (∀ i, b i ∈ V i) → ∀ a : α, ∑ i : ι, b i a ≤ ∑ i : ι, b i (f b)) := by
  rfl

@[grind =]
theorem maximizesWelfareOn_iff {f : (ι → α → ℝ) → α} {V : ι → Set (α → ℝ)} :
    MaximizesWelfareOn f V ↔
      ∀ b : ι → α → ℝ, (∀ i, b i ∈ V i) → ∀ a : α, ∑ i : ι, b i a ≤ ∑ i : ι, b i (f b) :=
  Iff.rfl

/-- Domain monotonicity of `MaximizesWelfareOn`. -/
theorem MaximizesWelfareOn.mono {f : (ι → α → ℝ) → α} {V₁ V₂ : ι → Set (α → ℝ)}
    (h : MaximizesWelfareOn f V₂) (hsub : ∀ i, V₁ i ⊆ V₂ i) : MaximizesWelfareOn f V₁ :=
  fun b hb a ↦ h b (fun i ↦ hsub i (hb i)) a

/-- Unrestricted utilitarian social-welfare maximization across all valuation profiles
$b : \iota \to \alpha \to \mathbb{R}$. -/
def MaximizesWelfare (f : (ι → α → ℝ) → α) : Prop :=
  ∀ (b : ι → α → ℝ) (a : α), ∑ i : ι, b i a ≤ ∑ i : ι, b i (f b)

theorem maximizesWelfare_def (f : (ι → α → ℝ) → α) :
    MaximizesWelfare f = (∀ (b : ι → α → ℝ) (a : α), ∑ i : ι, b i a ≤ ∑ i : ι, b i (f b)) := by
  rfl

@[grind =]
theorem maximizesWelfare_iff {f : (ι → α → ℝ) → α} :
    MaximizesWelfare f ↔ ∀ (b : ι → α → ℝ) (a : α), ∑ i : ι, b i a ≤ ∑ i : ι, b i (f b) :=
  Iff.rfl

@[simp]
theorem maximizesWelfareOn_univ_iff {f : (ι → α → ℝ) → α} :
    MaximizesWelfareOn f (fun _ ↦ Set.univ) ↔ MaximizesWelfare f := by
  simp only [maximizesWelfareOn_iff, Set.mem_univ, forall_const, maximizesWelfare_iff]

/-- Unrestricted `MaximizesWelfare` implies `MaximizesWelfareOn` on every valuation domain $V$. -/
theorem MaximizesWelfare.maximizesWelfareOn {f : (ι → α → ℝ) → α} (h : MaximizesWelfare f)
    (V : ι → Set (α → ℝ)) : MaximizesWelfareOn f V :=
  fun b _ a ↦ h b a

/-- Groves payment rule $p_i(b) = h_i(b_{-i}) - \sum_{j \ne i} b_j(f(b))$ associated with
allocation rule $f$ and pivot functions $h_i$ depending only on the other agents' valuations
$b_{-i}$. -/
noncomputable def grovesPayment (f : (ι → α → ℝ) → α)
    (h : ∀ i : ι, ({j : ι // j ≠ i} → α → ℝ) → ℝ) (b : ι → α → ℝ) (i : ι) : ℝ := by
  classical
  exact h i (fun j ↦ b j.val) - ∑ j ∈ Finset.univ.erase i, b j (f b)

theorem grovesPayment_def [DecidableEq ι] (f : (ι → α → ℝ) → α)
    (h : ∀ i : ι, ({j : ι // j ≠ i} → α → ℝ) → ℝ) (b : ι → α → ℝ) (i : ι) :
    grovesPayment f h b i = h i (fun j ↦ b j.val) - ∑ j ∈ Finset.univ.erase i, b j (f b) := by
  unfold grovesPayment; congr!

@[grind =]
theorem grovesPayment_apply [DecidableEq ι] (f : (ι → α → ℝ) → α)
    (h : ∀ i : ι, ({j : ι // j ≠ i} → α → ℝ) → ℝ) (b : ι → α → ℝ) (i : ι) :
    grovesPayment f h b i = h i (fun j ↦ b j.val) - ∑ j ∈ Finset.univ.erase i, b j (f b) :=
  grovesPayment_def f h b i

/-- Payoff alignment identity for Groves payments: agent $i$'s quasilinear utility equals total
reported-plus-true welfare $v_i(f(b)) + \sum_{j \ne i} b_j(f(b))$ minus the rival-only baseline
$h_i(b_{-i})$. -/
theorem quasilinearUtility_grovesPayment [DecidableEq ι] (f : (ι → α → ℝ) → α)
    (h : ∀ i : ι, ({j : ι // j ≠ i} → α → ℝ) → ℝ)
    (v_i : α → ℝ) (b : ι → α → ℝ) (i : ι) :
    quasilinearUtility f (grovesPayment f h) v_i b i =
      (v_i (f b) + ∑ j ∈ Finset.univ.erase i, b j (f b)) - h i (fun j ↦ b j.val) := by
  rw [quasilinearUtility_apply, grovesPayment_apply]; ring

/-- A mechanism $(f, p)$ is a *Vickrey–Clarke–Groves (VCG) mechanism* on $\prod_{i \in \iota} V_i$
if $f$ maximizes utilitarian welfare on $\prod_i V_i$ and $p$ agrees on $\prod_i V_i$ with a Groves
payment rule for some family of pivot functions $h$. -/
def IsVCGMechanismOn (f : (ι → α → ℝ) → α) (p : (ι → α → ℝ) → ι → ℝ)
    (V : ι → Set (α → ℝ)) : Prop :=
  MaximizesWelfareOn f V ∧
    ∃ h : ∀ i : ι, ({j : ι // j ≠ i} → α → ℝ) → ℝ,
      ∀ b : ι → α → ℝ, (∀ j, b j ∈ V j) → ∀ i : ι, p b i = grovesPayment f h b i

theorem isVCGMechanismOn_def (f : (ι → α → ℝ) → α) (p : (ι → α → ℝ) → ι → ℝ)
    (V : ι → Set (α → ℝ)) :
    IsVCGMechanismOn f p V =
      (MaximizesWelfareOn f V ∧
        ∃ h : ∀ i : ι, ({j : ι // j ≠ i} → α → ℝ) → ℝ,
          ∀ b : ι → α → ℝ, (∀ j, b j ∈ V j) → ∀ i : ι, p b i = grovesPayment f h b i) := by
  rfl

@[grind =]
theorem isVCGMechanismOn_iff {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ}
    {V : ι → Set (α → ℝ)} :
    IsVCGMechanismOn f p V ↔
      MaximizesWelfareOn f V ∧
        ∃ h : ∀ i : ι, ({j : ι // j ≠ i} → α → ℝ) → ℝ,
          ∀ b : ι → α → ℝ, (∀ j, b j ∈ V j) → ∀ i : ι, p b i = grovesPayment f h b i :=
  Iff.rfl

/-- Every VCG mechanism on $V$ maximizes utilitarian welfare on $V$. -/
theorem IsVCGMechanismOn.maximizesWelfareOn {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ}
    {V : ι → Set (α → ℝ)} (hvcg : IsVCGMechanismOn f p V) : MaximizesWelfareOn f V :=
  hvcg.1

/-- Domain monotonicity of `IsVCGMechanismOn`. -/
theorem IsVCGMechanismOn.mono {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ}
    {V₁ V₂ : ι → Set (α → ℝ)} (hvcg : IsVCGMechanismOn f p V₂) (hsub : ∀ i, V₁ i ⊆ V₂ i) :
    IsVCGMechanismOn f p V₁ := by
  rcases hvcg with ⟨hf, h, hp⟩
  exact ⟨hf.mono hsub, h, fun b hb i ↦ hp b (fun j ↦ hsub j (hb j)) i⟩

/-- Pairing a welfare-maximizing allocation rule on $V$ with any Groves payment rule yields a VCG
mechanism on $V$. -/
theorem isVCGMechanismOn_grovesPayment {f : (ι → α → ℝ) → α} {V : ι → Set (α → ℝ)}
    (hf : MaximizesWelfareOn f V) (h : ∀ i : ι, ({j : ι // j ≠ i} → α → ℝ) → ℝ) :
    IsVCGMechanismOn f (grovesPayment f h) V :=
  ⟨hf, h, fun _ _ _ ↦ rfl⟩

/-- Unrestricted VCG mechanism across all valuation profiles in $(\mathbb{R}^\alpha)^\iota$. -/
def IsVCGMechanism (f : (ι → α → ℝ) → α) (p : (ι → α → ℝ) → ι → ℝ) : Prop :=
  MaximizesWelfare f ∧ ∃ h : ∀ i : ι, ({j : ι // j ≠ i} → α → ℝ) → ℝ, p = grovesPayment f h

theorem isVCGMechanism_def (f : (ι → α → ℝ) → α) (p : (ι → α → ℝ) → ι → ℝ) :
    IsVCGMechanism f p =
      (MaximizesWelfare f ∧
        ∃ h : ∀ i : ι, ({j : ι // j ≠ i} → α → ℝ) → ℝ, p = grovesPayment f h) := by
  rfl

@[grind =]
theorem isVCGMechanism_iff {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ} :
    IsVCGMechanism f p ↔
      MaximizesWelfare f ∧
        ∃ h : ∀ i : ι, ({j : ι // j ≠ i} → α → ℝ) → ℝ, p = grovesPayment f h :=
  Iff.rfl

/-- Every unrestricted VCG mechanism maximizes utilitarian welfare. -/
theorem IsVCGMechanism.maximizesWelfare {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ}
    (hvcg : IsVCGMechanism f p) : MaximizesWelfare f :=
  hvcg.1

@[simp]
theorem isVCGMechanismOn_univ_iff {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ} :
    IsVCGMechanismOn f p (fun _ ↦ Set.univ) ↔ IsVCGMechanism f p := by
  simp only [isVCGMechanismOn_iff, maximizesWelfareOn_univ_iff, Set.mem_univ, forall_const,
    isVCGMechanism_iff, funext_iff]

/-- Every unrestricted VCG mechanism restricts to a VCG mechanism on any valuation domain $V$. -/
theorem IsVCGMechanism.isVCGMechanismOn {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ}
    (hvcg : IsVCGMechanism f p) (V : ι → Set (α → ℝ)) : IsVCGMechanismOn f p V :=
  (isVCGMechanismOn_univ_iff.mpr hvcg).mono fun _ _ _ ↦ trivial

/-- Pairing an unrestricted welfare-maximizing allocation rule with any Groves payment rule yields
an unrestricted VCG mechanism. -/
theorem isVCGMechanism_grovesPayment {f : (ι → α → ℝ) → α} (hf : MaximizesWelfare f)
    (h : ∀ i : ι, ({j : ι // j ≠ i} → α → ℝ) → ℝ) :
    IsVCGMechanism f (grovesPayment f h) :=
  ⟨hf, h, rfl⟩

/-- **Groves' Truthfulness Theorem (restricted valuation domains)**: every VCG mechanism $(f, p)$
on $\prod_{i \in \iota} V_i$ is dominant-strategy incentive compatible on
$\prod_{i \in \iota} V_i$. -/
theorem isDSICOn_of_isVCGMechanismOn {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ}
    {V : ι → Set (α → ℝ)} (hvcg : IsVCGMechanismOn f p V) : IsDSICOn f p V := by
  classical
  rcases hvcg with ⟨hf, h, hp⟩
  rw [isDSICOn_iff]
  intro i v_i hv_i b hb b'_i hb'_i
  let bTrue := Function.update b i v_i
  let bDev := Function.update b i b'_i
  have hbTrue : ∀ j, bTrue j ∈ V j := fun j ↦ by
    rcases eq_or_ne j i with rfl | hne
    · simpa only [bTrue, Function.update_self] using hv_i
    · simpa only [bTrue, Function.update_of_ne hne] using hb j
  have hbDev : ∀ j, bDev j ∈ V j := fun j ↦ by
    rcases eq_or_ne j i with rfl | hne
    · simpa only [bDev, Function.update_self] using hb'_i
    · simpa only [bDev, Function.update_of_ne hne] using hb j
  have hsubTrue : (fun j : {j : ι // j ≠ i} ↦ bTrue j.val) = fun j ↦ b j.val := by
    ext j a; exact congr_fun (Function.update_of_ne j.property v_i b) a
  have hsubDev : (fun j : {j : ι // j ≠ i} ↦ bDev j.val) = fun j ↦ b j.val := by
    ext j a; exact congr_fun (Function.update_of_ne j.property b'_i b) a
  have hsumTrue : v_i (f bTrue) + ∑ j ∈ Finset.univ.erase i, bTrue j (f bTrue) =
      ∑ j : ι, bTrue j (f bTrue) := by
    have hi : v_i (f bTrue) = bTrue i (f bTrue) := by simp only [bTrue, Function.update_self]
    rw [hi, Finset.add_sum_erase Finset.univ (fun j ↦ bTrue j (f bTrue)) (Finset.mem_univ i)]
  have hsumDev : v_i (f bDev) + ∑ j ∈ Finset.univ.erase i, bDev j (f bDev) =
      ∑ j : ι, bTrue j (f bDev) := by
    have hi : v_i (f bDev) = bTrue i (f bDev) := by simp only [bTrue, Function.update_self]
    have herase : ∑ j ∈ Finset.univ.erase i, bDev j (f bDev) =
        ∑ j ∈ Finset.univ.erase i, bTrue j (f bDev) :=
      Finset.sum_congr rfl fun j hj ↦ by
        simp only [bDev, bTrue, Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [hi, herase,
      Finset.add_sum_erase Finset.univ (fun j ↦ bTrue j (f bDev)) (Finset.mem_univ i)]
  rw [quasilinearUtility_apply, hp bDev hbDev i, grovesPayment_apply, hsubDev,
    quasilinearUtility_apply, hp bTrue hbTrue i, grovesPayment_apply, hsubTrue]
  have hwelf : ∑ j : ι, bTrue j (f bDev) ≤ ∑ j : ι, bTrue j (f bTrue) := hf bTrue hbTrue (f bDev)
  linarith

/-- **Groves' Truthfulness Theorem**: every unrestricted VCG mechanism $(f, p)$ is
dominant-strategy incentive compatible across all valuation profiles. -/
theorem isDSIC_of_isVCGMechanism {f : (ι → α → ℝ) → α} {p : (ι → α → ℝ) → ι → ℝ}
    (hvcg : IsVCGMechanism f p) : IsDSIC f p :=
  isDSICOn_univ_iff.mp (isDSICOn_of_isVCGMechanismOn (isVCGMechanismOn_univ_iff.mpr hvcg))

/-- Any Groves payment rule paired with a welfare-maximizing allocation on $V$ is DSIC on $V$. -/
theorem isDSICOn_grovesPayment {f : (ι → α → ℝ) → α} {V : ι → Set (α → ℝ)}
    (hf : MaximizesWelfareOn f V) (h : ∀ i : ι, ({j : ι // j ≠ i} → α → ℝ) → ℝ) :
    IsDSICOn f (grovesPayment f h) V :=
  isDSICOn_of_isVCGMechanismOn (isVCGMechanismOn_grovesPayment hf h)

/-- Any Groves payment rule paired with an unrestricted welfare-maximizing allocation is DSIC. -/
theorem isDSIC_grovesPayment {f : (ι → α → ℝ) → α} (hf : MaximizesWelfare f)
    (h : ∀ i : ι, ({j : ι // j ≠ i} → α → ℝ) → ℝ) :
    IsDSIC f (grovesPayment f h) :=
  isDSIC_of_isVCGMechanism (isVCGMechanism_grovesPayment hf h)

end WelfareAndVCG

/-! ### Clarke pivot payment rule, nonnegativity, and ex-post individual rationality -/

section ClarkePivot

variable {ι α : Type*} [Fintype ι] [Fintype α] [Nonempty α]

/-- The *Clarke pivot function* $h_i^{\mathrm{C}}(b_{-i}) = \max_{a \in \alpha} \sum_{j \ne i}
b_j(a)$ over a finite nonempty outcome space $\alpha$, measuring the maximum utilitarian welfare
attainable by the coalition $\iota \setminus \{i\}$ without agent $i$. -/
noncomputable def clarkePivot (i : ι) (b_other : {j : ι // j ≠ i} → α → ℝ) : ℝ := by
  classical
  exact Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ∑ j : {j : ι // j ≠ i}, b_other j a)

theorem clarkePivot_def [DecidableEq ι] (i : ι) (b_other : {j : ι // j ≠ i} → α → ℝ) :
    clarkePivot i b_other =
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ∑ j : {j : ι // j ≠ i}, b_other j a) := by
  unfold clarkePivot; congr!

/-- Evaluating `clarkePivot` on the restricted profile $j \mapsto b_j$ equals
$\max_{a \in \alpha} \sum_{j \in \mathrm{univ}.\mathrm{erase}(i)} b_j(a)$. -/
theorem clarkePivot_restrict_eq [DecidableEq ι] (b : ι → α → ℝ) (i : ι) :
    clarkePivot i (fun j : {j : ι // j ≠ i} ↦ b j.val) =
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ∑ j ∈ Finset.univ.erase i, b j a) := by
  rw [clarkePivot_def]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun a _ ↦ ?_
  rw [← Finset.sum_subtype (Finset.univ.erase i)
    (fun j ↦ by simp only [Finset.mem_erase, Finset.mem_univ, and_true]) (fun j ↦ b j a)]

/-- The *Clarke pivot payment rule* $p_i^{\mathrm{C}}(b) = \max_{a \in \alpha} \sum_{j \ne i} b_j(a)
- \sum_{j \ne i} b_j(f(b))$, defined as the Groves payment rule with `clarkePivot`. -/
noncomputable def clarkePayment (f : (ι → α → ℝ) → α) (b : ι → α → ℝ) (i : ι) : ℝ :=
  grovesPayment f clarkePivot b i

/-- Representation of `clarkePayment` as `grovesPayment` with `clarkePivot`. -/
theorem clarkePayment_eq_grovesPayment (f : (ι → α → ℝ) → α) :
    clarkePayment f = grovesPayment f clarkePivot := by
  rfl

theorem clarkePayment_def [DecidableEq ι] (f : (ι → α → ℝ) → α) (b : ι → α → ℝ) (i : ι) :
    clarkePayment f b i =
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ∑ j ∈ Finset.univ.erase i, b j a) -
        ∑ j ∈ Finset.univ.erase i, b j (f b) := by
  rw [clarkePayment, grovesPayment_apply, clarkePivot_restrict_eq]

@[grind =]
theorem clarkePayment_apply [DecidableEq ι] (f : (ι → α → ℝ) → α) (b : ι → α → ℝ) (i : ι) :
    clarkePayment f b i =
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ∑ j ∈ Finset.univ.erase i, b j a) -
        ∑ j ∈ Finset.univ.erase i, b j (f b) :=
  clarkePayment_def f b i

/-- **Unconditional nonnegativity (no-deficit / non-subsidy) of Clarke payments**: for *every*
allocation rule $f$, profile $b$, and agent $i$, the Clarke payment satisfies
$0 \le p_i^{\mathrm{C}}(b)$. -/
theorem clarkePayment_nonneg (f : (ι → α → ℝ) → α) (b : ι → α → ℝ) (i : ι) :
    0 ≤ clarkePayment f b i := by
  classical
  rw [clarkePayment_apply, sub_nonneg]
  exact Finset.le_sup' (fun a ↦ ∑ j ∈ Finset.univ.erase i, b j a) (Finset.mem_univ (f b))

/-- Pairing a welfare-maximizing allocation rule on $V$ with `clarkePayment` yields a VCG
mechanism on $V$. -/
theorem isVCGMechanismOn_clarkePayment {f : (ι → α → ℝ) → α} {V : ι → Set (α → ℝ)}
    (hf : MaximizesWelfareOn f V) : IsVCGMechanismOn f (clarkePayment f) V :=
  isVCGMechanismOn_grovesPayment hf clarkePivot

/-- Pairing an unrestricted welfare-maximizing allocation rule with `clarkePayment` yields an
unrestricted VCG mechanism. -/
theorem isVCGMechanism_clarkePayment {f : (ι → α → ℝ) → α} (hf : MaximizesWelfare f) :
    IsVCGMechanism f (clarkePayment f) :=
  isVCGMechanism_grovesPayment hf clarkePivot

/-- Every welfare-maximizing allocation rule on $V$ paired with `clarkePayment` is DSIC on $V$. -/
theorem isDSICOn_clarkePayment {f : (ι → α → ℝ) → α} {V : ι → Set (α → ℝ)}
    (hf : MaximizesWelfareOn f V) : IsDSICOn f (clarkePayment f) V :=
  isDSICOn_of_isVCGMechanismOn (isVCGMechanismOn_clarkePayment hf)

/-- Every unrestricted welfare-maximizing allocation rule paired with `clarkePayment` is DSIC. -/
theorem isDSIC_clarkePayment {f : (ι → α → ℝ) → α} (hf : MaximizesWelfare f) :
    IsDSIC f (clarkePayment f) :=
  isDSIC_of_isVCGMechanism (isVCGMechanism_clarkePayment hf)

/-- **Ex-post individual rationality of the Clarke pivot mechanism**: when $f$ maximizes utilitarian
welfare on $V$ and every admissible valuation in $V$ is pointwise nonnegative on $\alpha$, the
Clarke mechanism $(f, p^{\mathrm{C}})$ is ex-post individually rational on $V$. -/
theorem isExPostIROn_clarkePayment {f : (ι → α → ℝ) → α} {V : ι → Set (α → ℝ)}
    (hf : MaximizesWelfareOn f V) (hnonneg : ∀ (i : ι), ∀ v_i ∈ V i, ∀ a : α, 0 ≤ v_i a) :
    IsExPostIROn f (clarkePayment f) V := by
  classical
  rw [isExPostIROn_iff_forall_profile]
  intro v hv i
  rw [quasilinearUtility_apply, clarkePayment_apply]
  have hsum : v i (f v) + ∑ j ∈ Finset.univ.erase i, v j (f v) = ∑ j : ι, v j (f v) :=
    Finset.add_sum_erase Finset.univ (fun j ↦ v j (f v)) (Finset.mem_univ i)
  have hsup :
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ∑ j ∈ Finset.univ.erase i, v j a) ≤
        ∑ j : ι, v j (f v) := by
    refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
    have hvi : 0 ≤ v i a := hnonneg i (v i) (hv i) a
    have hsplit : v i a + ∑ j ∈ Finset.univ.erase i, v j a = ∑ j : ι, v j a :=
      Finset.add_sum_erase Finset.univ (fun j ↦ v j a) (Finset.mem_univ i)
    have hwelf : ∑ j : ι, v j a ≤ ∑ j : ι, v j (f v) := hf v hv a
    linarith
  linarith

/-! ### Canonical welfare maximizer and hypothesis-sharpness witnesses -/

/-- Canonical utilitarian welfare-maximizing allocation rule on a finite nonempty outcome space
$\alpha$, selecting an outcome attaining $\max_{a \in \alpha} \sum_{i \in \iota} b_i(a)$. -/
noncomputable def welfareMaximizer (b : ι → α → ℝ) : α :=
  (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a ↦ ∑ i : ι, b i a)).choose

/-- `welfareMaximizer` maximizes utilitarian social welfare across all valuation profiles. -/
theorem maximizesWelfare_welfareMaximizer :
    MaximizesWelfare (ι := ι) (α := α) welfareMaximizer := by
  intro b a
  have hspec :=
    (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a' ↦ ∑ i : ι, b i a')).choose_spec.2
  change ∑ i : ι, b i a ≤ ∑ i : ι, b i (welfareMaximizer b)
  unfold welfareMaximizer
  rw [← hspec]
  exact Finset.le_sup' (fun a' ↦ ∑ i : ι, b i a') (Finset.mem_univ a)

/-- Sharpness of nonnegative valuations for Clarke individual rationality: whenever $\iota$ is
nonempty, `(f, clarkePayment f)` fails unrestricted `IsExPostIR` on signed valuations. -/
theorem not_isExPostIR_clarkePayment [Nonempty ι] (f : (ι → α → ℝ) → α) :
    ¬ IsExPostIR f (clarkePayment f) := by
  classical
  intro hir
  rw [isExPostIR_iff_forall_profile] at hir
  obtain ⟨i⟩ := ‹Nonempty ι›
  let v : ι → α → ℝ := Function.update 0 i (fun _ ↦ -1)
  have hle := hir v i
  rw [quasilinearUtility_apply, clarkePayment_apply] at hle
  have herase : ∀ a, ∑ j ∈ Finset.univ.erase i, v j a = 0 := fun a ↦
    Finset.sum_eq_zero fun j hj ↦ by
      simp only [v, Function.update_of_ne (Finset.mem_erase.mp hj).1, Pi.zero_apply]
  have hsup :
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ∑ j ∈ Finset.univ.erase i, v j a) = 0 := by
    simp only [herase, Finset.sup'_const]
  have hvi : v i (f v) = -1 := by simp only [v, Function.update_self]
  rw [hsup, herase (f v), hvi] at hle
  norm_num at hle

end ClarkePivot

section ZeroPaymentSharpness

variable {ι α : Type*} [Fintype ι] [Fintype α]

/-- Sharpness of Groves transfers: when $|\iota| \ge 2$ and $|\alpha| \ge 2$, pairing any
welfare-maximizing allocation rule on nonnegative valuations with identically zero payments fails
DSIC on nonnegative valuations. -/
theorem not_isDSICOn_zero_of_maximizesWelfareOn (hι : 1 < Fintype.card ι)
    (hα : 1 < Fintype.card α) {f : (ι → α → ℝ) → α}
    (hf : MaximizesWelfareOn f (fun _ ↦ {v : α → ℝ | ∀ a, 0 ≤ v a})) :
    ¬ IsDSICOn f 0 (fun _ ↦ {v : α → ℝ | ∀ a, 0 ≤ v a}) := by
  classical
  obtain ⟨i, k, hik⟩ := Fintype.exists_pair_of_one_lt_card hι
  obtain ⟨a₀, a₁, ha⟩ := Fintype.exists_pair_of_one_lt_card hα
  intro hdsic
  rw [isDSICOn_iff] at hdsic
  let v_i : α → ℝ := fun a ↦ if a = a₁ then 1 else 0
  let b : ι → α → ℝ := fun j a ↦ if j = k ∧ a = a₀ then 2 else 0
  let b'_i : α → ℝ := fun a ↦ if a = a₁ then 3 else 0
  have hv_i : ∀ a, 0 ≤ v_i a := fun a ↦ by dsimp only [v_i]; split_ifs <;> norm_num
  have hb : ∀ j a, 0 ≤ b j a := fun j a ↦ by dsimp only [b]; split_ifs <;> norm_num
  have hb'_i : ∀ a, 0 ≤ b'_i a := fun a ↦ by dsimp only [b'_i]; split_ifs <;> norm_num
  have hineq := hdsic i v_i hv_i b hb b'_i hb'_i
  let bTrue := Function.update b i v_i
  let bDev := Function.update b i b'_i
  have hbTrue_mem : ∀ j, bTrue j ∈ {v : α → ℝ | ∀ a, 0 ≤ v a} := fun j a ↦ by
    rcases eq_or_ne j i with rfl | hne
    · simpa only [bTrue, Function.update_self] using hv_i a
    · simpa only [bTrue, Function.update_of_ne hne] using hb j a
  have hbDev_mem : ∀ j, bDev j ∈ {v : α → ℝ | ∀ a, 0 ≤ v a} := fun j a ↦ by
    rcases eq_or_ne j i with rfl | hne
    · simpa only [bDev, Function.update_self] using hb'_i a
    · simpa only [bDev, Function.update_of_ne hne] using hb j a
  have hsum_erase : ∀ a, ∑ j ∈ Finset.univ.erase i, b j a = if a = a₀ then 2 else 0 := fun a ↦ by
    have hk_mem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
    rw [← Finset.add_sum_erase _ _ hk_mem]
    have hrest : ∑ j ∈ (Finset.univ.erase i).erase k, b j a = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp only [b, (Finset.mem_erase.mp hj).1, false_and, ↓reduceIte]
    rw [hrest, add_zero]; simp only [b, true_and]
  have hwTrue_eval : ∀ a, ∑ j : ι, bTrue j a = v_i a + (if a = a₀ then 2 else 0) := fun a ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp only [bTrue, Function.update_self]
    · rw [← hsum_erase a]
      exact Finset.sum_congr rfl fun j hj ↦ by
        simp only [bTrue, Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hwDev_eval : ∀ a, ∑ j : ι, bDev j a = b'_i a + (if a = a₀ then 2 else 0) := fun a ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp only [bDev, Function.update_self]
    · rw [← hsum_erase a]
      exact Finset.sum_congr rfl fun j hj ↦ by
        simp only [bDev, Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hfTrue_ne : f bTrue ≠ a₁ := by
    intro h_eq
    have hle := hf bTrue hbTrue_mem a₀
    rw [h_eq, hwTrue_eval a₀, hwTrue_eval a₁] at hle
    simp only [v_i, ha, ha.symm, ↓reduceIte] at hle; norm_num at hle
  have hfDev_eq : f bDev = a₁ := by
    by_contra h_ne
    have hle := hf bDev hbDev_mem a₁
    rw [hwDev_eval a₁, hwDev_eval (f bDev)] at hle
    by_cases h0 : f bDev = a₀
    · simp only [b'_i, h0, ha, ha.symm, ↓reduceIte] at hle; norm_num at hle
    · simp only [b'_i, h_ne, h0, ha.symm, ↓reduceIte] at hle; norm_num at hle
  simp only [quasilinearUtility_apply, Pi.zero_apply, sub_zero] at hineq
  change v_i (f bDev) ≤ v_i (f bTrue) at hineq
  rw [hfDev_eq] at hineq
  simp only [v_i, hfTrue_ne, ↓reduceIte] at hineq
  norm_num at hineq

/-- Sharpness of Groves transfers on $(\mathbb{R}^\alpha)^\iota$: when $|\iota| \ge 2$ and
$|\alpha| \ge 2$, pairing any welfare-maximizing allocation rule with zero payments fails
unrestricted DSIC. -/
theorem not_isDSIC_zero_of_maximizesWelfare (hι : 1 < Fintype.card ι) (hα : 1 < Fintype.card α)
    {f : (ι → α → ℝ) → α} (hf : MaximizesWelfare f) : ¬ IsDSIC f 0 :=
  fun h ↦ not_isDSICOn_zero_of_maximizesWelfareOn hι hα (hf.maximizesWelfareOn _) (h.isDSICOn _)

end ZeroPaymentSharpness

end MechanismDesign
