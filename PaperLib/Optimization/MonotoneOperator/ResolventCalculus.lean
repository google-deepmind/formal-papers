module

public import PaperLib.Optimization.GameTheory.InverseVariationalInequality
public import PaperLib.Optimization.MonotoneOperator.Yosida
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus

import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Set-Valued Resolvent Calculus and Operator-Property Characterizations

Reusable resolvent calculus and operator-property characterizations for set-valued operators
`A : α → Set β` and `A : H → Set H` on real vector, inner product, and Hilbert spaces, extending
`PaperLib.Optimization.MonotoneOperator.MaximalMonotone` and `Yosida`.

## Main declarations

- Domain, range & combinators: `effectiveDomain`, `operatorRange`, `shiftValOp`, `shiftArgOp`,
  `compSmulOp`, `weightedSumOp`, `opAdd_ofFun_cancel_right`, `IsMaximalMonotone.shiftValOp`,
  `IsMaximalMonotone.shiftArgOp`, `IsMaximalMonotone.eq_ofFun_id_of_opInv_eq`.
- Set-valued & single-valued resolvent calculus: `setResolvent`, `setResolvent_opSmul`,
  `setResolvent_shiftValOp`, `setResolvent_shiftArgOp`, `eq_of_setResolvent_eq`,
  `setResolvent_one_eq_id_sub_opInv`, `setResolvent_opInv_eq_id_sub`,
  `setResolvent_eq_id_sub_opInv`, `opInv_opAdd_inv_smul_id_eq`,
  `opInv_opAdd_inv_smul_id_eq_smul_sub`, `eq_opInv_of_opInv_opAdd_eq`,
  `IsMaximalMonotone.setResolvent_eq_singleton_resolvent`, `IsMaximalMonotone.eq_of_resolvent_eq`,
  `IsMaximalMonotone.resolvent_opSmul`, `IsMaximalMonotone.resolvent_shiftValOp`,
  `IsMaximalMonotone.resolvent_shiftArgOp`, `IsMaximalMonotone.graph_eq_range_resolvent`.
- Firmly nonexpansive operators as resolvents: `isMaximalMonotone_opInv_ofFun_sub_id`,
  `resolvent_opInv_ofFun_sub_id_one`, `resolvent_opSmul_inv_opInv_ofFun_sub_id`,
  `IsMaximalMonotone.eq_opInv_resolvent_sub_id`,
  `isFirmlyNonexpansive_iff_exists_isMaximalMonotone_resolvent`.
- Affine identities & convex combinations: `inner_sum_smul_add_half_sum_eq`, `norm_sum_smul_sq_eq`,
  `lipschitzWith_one_sum_smul`, `isFirmlyNonexpansive_sum_smul`,
  `sub_eq_sum_smul_sub_of_norm_sq_eq_inner`, `injective_sum_smul_of_isFirmlyNonexpansive`,
  `sub_eq_sum_smul_sub_of_norm_eq`, `fixedPoints_sum_smul_eq_biInter_of_lipschitzWith_one`,
  `isWeakSeqContinuous_sum_smul`.
- Operator predicates & characterizations: `IsAtMostSingleValued`, `IsDisjointlyInjective`,
  `IsStrictlyNonexpansive`, `IsStrictlyFirmlyNonexpansive`, `IsSetStrictlyMonotone`,
  `HasWeaklySeqClosedGraph`, and their resolvent equivalences on Hilbert spaces.
- Subdifferential bridge: `isMaximalMonotone_subdifferential`,
  `resolvent_subdifferential_eq_proximalOp`, `setResolvent_subdifferential_eq_singleton_proximalOp`.
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal

namespace MonotoneOperator

/-! ### Effective Domain, Operator Range, and Combinators -/

section DomainRangeCombinators
variable {ι α β : Type*}

/-- The effective domain $\mathrm{dom}(A) = \{x \mid A(x) \neq \varnothing\}$ of $A$. -/
def effectiveDomain (A : α → Set β) : Set α := {x | (A x).Nonempty}

theorem effectiveDomain_def (A : α → Set β) : effectiveDomain A = {x | (A x).Nonempty} := rfl

@[simp, grind =] theorem mem_effectiveDomain_iff {A : α → Set β} {x : α} :
    x ∈ effectiveDomain A ↔ (A x).Nonempty := Iff.rfl

/-- The range $\mathrm{ran}(A) = \{y \mid \exists x,\, y \in A(x)\}$ of $A$. -/
def operatorRange (A : α → Set β) : Set β := {y | ∃ x, y ∈ A x}

theorem operatorRange_def (A : α → Set β) : operatorRange A = {y | ∃ x, y ∈ A x} := rfl

@[simp, grind =] theorem mem_operatorRange_iff {A : α → Set β} {y : β} :
    y ∈ operatorRange A ↔ ∃ x, y ∈ A x := Iff.rfl

/-- The operator range equals the indexed union $\bigcup_x A(x)$. -/
theorem operatorRange_eq_iUnion (A : α → Set β) : operatorRange A = ⋃ x, A x := by ext; simp

/-- The range of $A$ coincides with the effective domain of $A^{-1}$. -/
theorem operatorRange_eq_effectiveDomain_opInv (A : α → Set β) :
    operatorRange A = effectiveDomain (opInv A) := rfl

/-- The effective domain of $A^{-1}$ coincides with the range of $A$. -/
theorem effectiveDomain_opInv_eq_operatorRange (A : α → Set β) :
    effectiveDomain (opInv A) = operatorRange A := rfl

@[simp] theorem effectiveDomain_ofFun (B : α → β) : effectiveDomain (ofFun B) = Set.univ := by
  ext; simp [ofFun_def]

@[simp] theorem operatorRange_ofFun (B : α → β) : operatorRange (ofFun B) = Set.range B := by
  ext; simp [eq_comm]

@[simp] theorem effectiveDomain_opSmul [SMul ℝ β] (c : ℝ) (A : α → Set β) :
    effectiveDomain (opSmul c A) = effectiveDomain A := by
  ext x; exact ⟨fun ⟨_, u, hu, _⟩ ↦ ⟨u, hu⟩, fun ⟨u, hu⟩ ↦ ⟨c • u, u, hu, rfl⟩⟩

/-- The range of `opSmul c A` is the scalar image `(c • ·) '' operatorRange A`. -/
theorem operatorRange_opSmul [SMul ℝ β] (c : ℝ) (A : α → Set β) :
    operatorRange (opSmul c A) = (c • ·) '' operatorRange A := by
  ext y; exact ⟨fun ⟨x, u, hu, h⟩ ↦ ⟨u, ⟨x, hu⟩, h⟩, fun ⟨u, ⟨x, hu⟩, h⟩ ↦ ⟨x, u, hu, h⟩⟩

@[simp] theorem effectiveDomain_opAdd [Add β] (A B : α → Set β) :
    effectiveDomain (opAdd A B) = effectiveDomain A ∩ effectiveDomain B := by
  ext x; exact ⟨fun ⟨_, u, hu, v, hv, _⟩ ↦ ⟨⟨u, hu⟩, ⟨v, hv⟩⟩,
    fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ↦ ⟨u + v, u, hu, v, hv, rfl⟩⟩

/-- Value-shifted operator $(A + u)(x) = \{v + u \mid v \in A(x)\}$; $A - u$ is
`shiftValOp A (-u)`. -/
def shiftValOp [Add β] (A : α → Set β) (u : β) (x : α) : Set β := {w | ∃ v ∈ A x, v + u = w}

theorem shiftValOp_def [Add β] (A : α → Set β) (u : β) (x : α) :
    shiftValOp A u x = {w | ∃ v ∈ A x, v + u = w} := rfl

@[simp, grind =] theorem mem_shiftValOp_iff [Add β] {A : α → Set β} {u : β} {x : α} {w : β} :
    w ∈ shiftValOp A u x ↔ ∃ v ∈ A x, v + u = w := Iff.rfl

/-- `shiftValOp A u` coincides with `opAdd A (ofFun fun _ ↦ u)`. -/
theorem shiftValOp_eq_opAdd [Add β] (A : α → Set β) (u : β) :
    shiftValOp A u = opAdd A (ofFun fun _ ↦ u) := by funext x; ext w; simp

theorem mem_shiftValOp_iff_sub [AddCommGroup β] {A : α → Set β} {u : β} {x : α} {w : β} :
    w ∈ shiftValOp A u x ↔ w - u ∈ A x :=
  ⟨fun ⟨_, hv, h⟩ ↦ by subst h; simpa using hv, fun h ↦ ⟨w - u, h, sub_add_cancel w u⟩⟩

@[simp] theorem shiftValOp_zero [AddZeroClass β] (A : α → Set β) : shiftValOp A 0 = A := by
  funext x; ext w; simp

/-- Argument-shifted operator $x \mapsto A(x + z)$; $A((\cdot) - z)$ is `shiftArgOp A (-z)`. -/
def shiftArgOp [Add α] (A : α → Set β) (z : α) (x : α) : Set β := A (x + z)

theorem shiftArgOp_def [Add α] (A : α → Set β) (z : α) (x : α) :
    shiftArgOp A z x = A (x + z) := rfl

@[simp, grind =] theorem mem_shiftArgOp_iff [Add α] {A : α → Set β} {z x : α} {w : β} :
    w ∈ shiftArgOp A z x ↔ w ∈ A (x + z) := Iff.rfl

@[simp] theorem shiftArgOp_zero [AddZeroClass α] (A : α → Set β) : shiftArgOp A 0 = A := by
  funext x; simp [shiftArgOp_def]

/-- Relational inverse of a value-shifted operator: $(A + u)^{-1} = A^{-1}((\cdot) - u)$. -/
theorem opInv_shiftValOp [AddCommGroup β] (A : α → Set β) (u : β) :
    opInv (shiftValOp A u) = shiftArgOp (opInv A) (-u) := by
  funext y; ext x
  simp only [mem_opInv_iff, mem_shiftValOp_iff_sub, mem_shiftArgOp_iff, sub_eq_add_neg]

/-- Relational inverse of an argument-shifted operator: $(A((\cdot) + z))^{-1} = A^{-1} - z$. -/
theorem opInv_shiftArgOp [AddCommGroup α] (A : α → Set β) (z : α) :
    opInv (shiftArgOp A z) = shiftValOp (opInv A) (-z) := by
  funext y; ext x
  simp only [mem_opInv_iff, mem_shiftArgOp_iff, mem_shiftValOp_iff_sub, sub_neg_eq_add]

/-- Right-cancellation of adding a single-valued operator `ofFun f`. -/
theorem opAdd_ofFun_cancel_right [AddCommGroup β] {A B : α → Set β} {f : α → β}
    (h : opAdd A (ofFun f) = opAdd B (ofFun f)) : A = B := by
  funext x; ext u
  have hx := Set.ext_iff.mp (congrFun h x) (u + f x)
  simp only [mem_opAdd_iff, mem_ofFun_iff] at hx
  exact ⟨fun hu ↦ let ⟨_, hv, _, h1, heq⟩ := hx.mp ⟨u, hu, f x, rfl, rfl⟩
      (add_right_cancel (h1 ▸ heq)) ▸ hv,
    fun hu ↦ let ⟨_, hv, _, h1, heq⟩ := hx.mpr ⟨u, hu, f x, rfl, rfl⟩
      (add_right_cancel (h1 ▸ heq)) ▸ hv⟩

/-- Precomposition of a set-valued operator with scalar multiplication: $x \mapsto A(c \cdot x)$. -/
def compSmulOp [SMul ℝ α] (c : ℝ) (A : α → Set β) (x : α) : Set β := A (c • x)

theorem compSmulOp_def [SMul ℝ α] (c : ℝ) (A : α → Set β) (x : α) :
    compSmulOp c A x = A (c • x) := rfl

@[simp, grind =] theorem mem_compSmulOp_iff [SMul ℝ α] {c : ℝ} {A : α → Set β} {x : α} {w : β} :
    w ∈ compSmulOp c A x ↔ w ∈ A (c • x) := Iff.rfl

@[simp] theorem compSmulOp_one [MulAction ℝ α] (A : α → Set β) : compSmulOp (1 : ℝ) A = A := by
  funext x; simp [compSmulOp_def]

/-- For nonzero $c \in \mathbb{R}$, $(c A)^{-1}(y) = A^{-1}(c^{-1} y)$. -/
theorem opInv_opSmul [AddCommGroup β] [Module ℝ β] {c : ℝ} (hc : c ≠ 0) (A : α → Set β) :
    opInv (opSmul c A) = compSmulOp c⁻¹ (opInv A) := by
  funext y; ext x; simp only [mem_opInv_iff, mem_opSmul_iff, mem_compSmulOp_iff]
  exact ⟨fun ⟨_, hu, heq⟩ ↦ by rw [← heq, inv_smul_smul₀ hc]; exact hu,
    fun h ↦ ⟨c⁻¹ • y, h, smul_inv_smul₀ hc y⟩⟩

/-- For nonzero $c \in \mathbb{R}$, $(A \circ (c\,\mathrm{Id}))^{-1} = c^{-1} A^{-1}$. -/
theorem opInv_compSmulOp [AddCommGroup α] [Module ℝ α] {c : ℝ} (hc : c ≠ 0) (A : α → Set β) :
    opInv (compSmulOp c A) = opSmul c⁻¹ (opInv A) := by
  funext y; ext x; simp only [mem_opInv_iff, mem_compSmulOp_iff, mem_opSmul_iff]
  exact ⟨fun h ↦ ⟨c • x, h, inv_smul_smul₀ hc x⟩,
    fun ⟨_, hz, heq⟩ ↦ by rw [← heq, smul_inv_smul₀ hc]; exact hz⟩

section WeightedSum
variable [AddCommMonoid β] [SMul ℝ β]

/-- Finite weighted pointwise sum $\bigl(\sum_{i \in s} w_i A_i\bigr)(x)$ of operators. -/
def weightedSumOp (s : Finset ι) (w : ι → ℝ) (A : ι → α → Set β) (x : α) : Set β :=
  {v | ∃ u : ι → β, (∀ i ∈ s, u i ∈ A i x) ∧ ∑ i ∈ s, w i • u i = v}

theorem weightedSumOp_def (s : Finset ι) (w : ι → ℝ) (A : ι → α → Set β) (x : α) :
    weightedSumOp s w A x =
      {v | ∃ u : ι → β, (∀ i ∈ s, u i ∈ A i x) ∧ ∑ i ∈ s, w i • u i = v} := rfl

@[simp, grind =] theorem mem_weightedSumOp_iff {s : Finset ι} {w : ι → ℝ} {A : ι → α → Set β}
    {x : α} {v : β} : v ∈ weightedSumOp s w A x ↔
      ∃ u : ι → β, (∀ i ∈ s, u i ∈ A i x) ∧ ∑ i ∈ s, w i • u i = v := Iff.rfl

/-- `weightedSumOp s w A` equals `opSum s (fun i ↦ opSmul (w i) (A i))`. -/
theorem weightedSumOp_eq_opSum_opSmul (s : Finset ι) (w : ι → ℝ) (A : ι → α → Set β) :
    weightedSumOp s w A = opSum s (fun i ↦ opSmul (w i) (A i)) := by
  classical
  funext x; ext v; simp only [mem_weightedSumOp_iff, mem_opSum_iff, mem_opSmul_iff]
  refine ⟨fun ⟨u, hu, h⟩ ↦ ⟨fun i ↦ w i • u i, fun i hi ↦ ⟨u i, hu i hi, rfl⟩, h⟩, ?_⟩
  rintro ⟨z, hz, rfl⟩
  refine ⟨fun i ↦ if hi : i ∈ s then (hz i hi).choose else 0, fun i hi ↦ ?_,
    Finset.sum_congr rfl fun i hi ↦ ?_⟩
  · simp only [hi, ↓reduceDIte]; exact (hz i hi).choose_spec.1
  · simp only [hi, ↓reduceDIte]; exact (hz i hi).choose_spec.2

@[simp] theorem weightedSumOp_empty (w : ι → ℝ) (A : ι → α → Set β) (x : α) :
    weightedSumOp (∅ : Finset ι) w A x = {0} := by ext; simp [eq_comm]

@[simp] theorem weightedSumOp_singleton (i : ι) (w : ι → ℝ) (A : ι → α → Set β) (x : α) :
    weightedSumOp ({i} : Finset ι) w A x = opSmul (w i) (A i) x := by
  ext v; simp only [mem_weightedSumOp_iff, Finset.mem_singleton, forall_eq, Finset.sum_singleton,
    mem_opSmul_iff]
  exact ⟨fun ⟨u, hu, heq⟩ ↦ ⟨u i, hu, heq⟩, fun ⟨u, hu, heq⟩ ↦ ⟨fun _ ↦ u, hu, heq⟩⟩

@[simp] theorem weightedSumOp_ofFun (s : Finset ι) (w : ι → ℝ) (T : ι → α → β) :
    weightedSumOp s w (fun i ↦ ofFun (T i)) = ofFun (fun x ↦ ∑ i ∈ s, w i • T i x) := by
  funext x; ext v; simp only [mem_weightedSumOp_iff, mem_ofFun_iff]
  exact ⟨fun ⟨u, hu, hv⟩ ↦ hv ▸ Finset.sum_congr rfl fun i hi ↦ by rw [hu i hi],
    fun hv ↦ ⟨fun i ↦ T i x, fun _ _ ↦ rfl, hv.symm⟩⟩
end WeightedSum
end DomainRangeCombinators

section ShiftMonotonicityAndSelfDual
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Value shifting preserves monotonicity of set-valued operators. -/
theorem IsSetMonotone.shiftValOp {A : H → Set H} (hA : IsSetMonotone A) (u : H) :
    IsSetMonotone (MonotoneOperator.shiftValOp A u) := fun _ _ w₁ w₂ hw₁ hw₂ ↦ by
  rw [mem_shiftValOp_iff_sub] at hw₁ hw₂
  rw [show w₁ - w₂ = (w₁ - u) - (w₂ - u) by abel]; exact hA hw₁ hw₂

/-- Value shifting preserves maximal monotonicity of set-valued operators. -/
theorem IsMaximalMonotone.shiftValOp {A : H → Set H} (hA : IsMaximalMonotone A) (u : H) :
    IsMaximalMonotone (MonotoneOperator.shiftValOp A u) :=
  ⟨hA.isSetMonotone.shiftValOp u, fun x w h ↦ (mem_shiftValOp_iff_sub).mpr <|
    hA.mem_of_monotone fun y v hv ↦ by
      have hineq := h (show v + u ∈ MonotoneOperator.shiftValOp A u y from ⟨v, hv, rfl⟩)
      rwa [show w - (v + u) = (w - u) - v by abel] at hineq⟩

/-- Argument shifting preserves monotonicity of set-valued operators. -/
theorem IsSetMonotone.shiftArgOp {A : H → Set H} (hA : IsSetMonotone A) (z : H) :
    IsSetMonotone (MonotoneOperator.shiftArgOp A z) := fun x y _ _ hu hv ↦ by
  rw [show x - y = (x + z) - (y + z) by abel]; exact hA hu hv

/-- Argument shifting preserves maximal monotonicity of set-valued operators. -/
theorem IsMaximalMonotone.shiftArgOp {A : H → Set H} (hA : IsMaximalMonotone A) (z : H) :
    IsMaximalMonotone (MonotoneOperator.shiftArgOp A z) :=
  ⟨hA.isSetMonotone.shiftArgOp z, fun x u h ↦ hA.mem_of_monotone fun y v hv ↦ by
    have hineq := h (show v ∈ MonotoneOperator.shiftArgOp A z (y - z) by
      rw [mem_shiftArgOp_iff, sub_add_cancel]; exact hv)
    rwa [show x - (y - z) = (x + z) - y by abel] at hineq⟩

/-- Any monotone operator satisfying $A^{-1} = A$ has graph contained in the identity graph. -/
theorem IsSetMonotone.eq_of_opInv_eq {A : H → Set H} (hA : IsSetMonotone A)
    (hself : MonotoneOperator.opInv A = A) {x u : H} (hu : u ∈ A x) : u = x := by
  have hx : x ∈ A u := by rw [← hself, mem_opInv_iff]; exact hu
  have hmono := hA hu hx
  rw [show u - x = -(x - u) by abel, inner_neg_right, real_inner_self_eq_norm_sq,
    neg_nonneg] at hmono
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (x - u)]))).symm

/-- Every maximally monotone operator satisfying $A^{-1} = A$ equals `ofFun id`. -/
theorem IsMaximalMonotone.eq_ofFun_id_of_opInv_eq {A : H → Set H} (hA : IsMaximalMonotone A)
    (hself : MonotoneOperator.opInv A = A) : A = ofFun id := by
  funext x; ext u; simp only [mem_ofFun_iff, id_eq]
  refine ⟨fun hu ↦ hA.isSetMonotone.eq_of_opInv_eq hself hu, fun heq ↦ heq ▸
    hA.mem_of_monotone fun y v hv ↦ by
      rw [hA.isSetMonotone.eq_of_opInv_eq hself hv, real_inner_self_eq_norm_sq]; exact sq_nonneg _⟩
end ShiftMonotonicityAndSelfDual

/-! ### Set-Valued Resolvent and General Resolvent Identities -/

section SetResolvent
variable {H : Type*}

section Monoid
variable [AddCommMonoid H] [Module ℝ H]

/-- The set-valued resolvent $J_{\gamma A} = (\mathrm{Id} + \gamma A)^{-1}$ of an arbitrary
set-valued operator $A : H \to \mathcal{P}(H)$, without requiring monotonicity. -/
def setResolvent (A : H → Set H) (γ : ℝ) : H → Set H :=
  opInv (opAdd (ofFun id) (opSmul γ A))

theorem setResolvent_def (A : H → Set H) (γ : ℝ) :
    setResolvent A γ = opInv (opAdd (ofFun id) (opSmul γ A)) := rfl

@[simp, grind =] theorem mem_setResolvent_iff {A : H → Set H} {γ : ℝ} {x y : H} :
    x ∈ setResolvent A γ y ↔ ∃ u ∈ A x, x + γ • u = y := by
  simp only [setResolvent_def, mem_opInv_iff, mem_opAdd_iff, mem_ofFun_iff, id_eq, mem_opSmul_iff]
  exact ⟨fun ⟨_, h1, _, ⟨u, hu, h2⟩, h3⟩ ↦ ⟨u, hu, by rw [← h1, h2, h3]⟩,
    fun ⟨u, hu, h⟩ ↦ ⟨x, rfl, γ • u, ⟨u, hu, rfl⟩, h⟩⟩

/-- Scaling rule for set-valued resolvents: $J_{\gamma (\alpha A)} = J_{(\gamma \alpha) A}$. -/
theorem setResolvent_opSmul (α γ : ℝ) (A : H → Set H) :
    setResolvent (opSmul α A) γ = setResolvent A (γ * α) := by
  funext y; ext x; simp only [mem_setResolvent_iff, mem_opSmul_iff]
  exact ⟨fun ⟨_, ⟨v, hv, h1⟩, h2⟩ ↦ ⟨v, hv, by simpa [smul_smul, ← h1] using h2⟩,
    fun ⟨v, hv, h⟩ ↦ ⟨α • v, ⟨v, hv, rfl⟩, by simpa [smul_smul] using h⟩⟩
end Monoid

variable [AddCommGroup H] [Module ℝ H]

/-- Inclusion characterization of `setResolvent` for nonzero $\gamma$:
$x \in J_{\gamma A}(y) \iff \gamma^{-1}(y - x) \in A(x)$. -/
theorem mem_setResolvent_iff_mem {A : H → Set H} {γ : ℝ} (hγ : γ ≠ 0) {x y : H} :
    x ∈ setResolvent A γ y ↔ γ⁻¹ • (y - x) ∈ A x := by
  rw [mem_setResolvent_iff]
  exact ⟨fun ⟨u, hu, h⟩ ↦ by rw [← h, add_sub_cancel_left, inv_smul_smul₀ hγ]; exact hu,
    fun h ↦ ⟨γ⁻¹ • (y - x), h, by rw [smul_inv_smul₀ hγ, add_sub_cancel]⟩⟩

/-- Unit-step membership characterization: $x \in J_A(y) \iff y - x \in A(x)$. -/
theorem mem_setResolvent_one_iff {A : H → Set H} {x y : H} :
    x ∈ setResolvent A 1 y ↔ y - x ∈ A x := by
  simpa using mem_setResolvent_iff_mem (A := A) one_ne_zero (x := x) (y := y)

/-- Value-shift rule: $J_{\gamma(A + u)}(y) = J_{\gamma A}(y - \gamma u)$. -/
theorem setResolvent_shiftValOp (A : H → Set H) (u : H) (γ : ℝ) :
    setResolvent (shiftValOp A u) γ = shiftArgOp (setResolvent A γ) (-(γ • u)) := by
  funext y; ext x; simp only [mem_setResolvent_iff, mem_shiftValOp_iff, mem_shiftArgOp_iff]
  refine ⟨fun ⟨_, ⟨v, hv, h1⟩, h2⟩ ↦ ⟨v, hv, by rw [← h2, ← h1, smul_add]; abel⟩,
    fun ⟨v, hv, h⟩ ↦ ⟨v + u, ⟨v, hv, rfl⟩, by rw [smul_add, ← add_assoc, h, neg_add_cancel_right]⟩⟩

/-- Argument-shift rule: $J_{\gamma(A((\cdot) + z))}(y) = J_{\gamma A}(y + z) - z$. -/
theorem setResolvent_shiftArgOp (A : H → Set H) (z : H) (γ : ℝ) :
    setResolvent (shiftArgOp A z) γ = shiftValOp (shiftArgOp (setResolvent A γ) z) (-z) := by
  funext y; ext x
  simp only [mem_setResolvent_iff, mem_shiftArgOp_iff, mem_shiftValOp_iff_sub, sub_neg_eq_add]
  exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨v, hv, by rw [← h]; abel⟩,
    fun ⟨v, hv, h⟩ ↦ ⟨v, hv, add_right_cancel (b := z) (by rw [← h]; abel)⟩⟩

/-- Cancellation of `setResolvent` for nonzero $\gamma$: equal resolvents imply equal operators. -/
theorem eq_of_setResolvent_eq {A B : H → Set H} {γ : ℝ} (hγ : γ ≠ 0)
    (h : setResolvent A γ = setResolvent B γ) : A = B := by
  funext x; ext u
  have hx := Set.ext_iff.mp (congrFun h (x + γ • u)) x
  simpa only [mem_setResolvent_iff_mem hγ, add_sub_cancel_left, inv_smul_smul₀ hγ] using hx

/-- General unit-step inverse-resolvent equivalence:
$x \in J_A(y) \iff y - x \in J_{A^{-1}}(y)$. -/
theorem mem_setResolvent_one_iff_sub_mem_opInv {A : H → Set H} {x y : H} :
    x ∈ setResolvent A 1 y ↔ y - x ∈ setResolvent (opInv A) 1 y := by
  rw [mem_setResolvent_one_iff, mem_setResolvent_one_iff, mem_opInv_iff, sub_sub_cancel]

/-- General unit-step resolvent identity (without monotonicity): $J_A = \mathrm{Id} - J_{A^{-1}}$.
-/
theorem setResolvent_one_eq_id_sub_opInv (A : H → Set H) :
    setResolvent A 1 = opAdd (ofFun id) (opSmul (-1 : ℝ) (setResolvent (opInv A) 1)) := by
  funext y; ext x; rw [mem_setResolvent_one_iff_sub_mem_opInv]
  simp only [mem_opAdd_iff, mem_ofFun_iff, id_eq, mem_opSmul_iff, neg_one_smul]
  refine ⟨fun h ↦ ⟨y, rfl, -(y - x), ⟨y - x, h, rfl⟩, by abel⟩, fun ⟨_, ha, _, ⟨z, hz, hb⟩, h⟩ ↦ ?_⟩
  rwa [show y - x = z by rw [← h, ← ha, ← hb]; abel]

/-- General scaled inverse-resolvent identity for $\gamma \ne 0$:
$J_{\gamma A^{-1}} = \mathrm{Id} - \gamma J_{\gamma^{-1} A} \circ (\gamma^{-1} \mathrm{Id})$. -/
theorem setResolvent_opInv_eq_id_sub (A : H → Set H) {γ : ℝ} (hγ : γ ≠ 0) :
    setResolvent (opInv A) γ =
      opAdd (ofFun id) (opSmul (-γ) (compSmulOp γ⁻¹ (setResolvent A γ⁻¹))) := by
  funext y; ext x
  simp only [mem_setResolvent_iff_mem hγ, mem_opInv_iff, mem_opAdd_iff, mem_ofFun_iff, id_eq,
    mem_opSmul_iff, mem_compSmulOp_iff, mem_setResolvent_iff_mem (inv_ne_zero hγ), inv_inv]
  constructor
  · intro h; refine ⟨y, rfl, (-γ) • (γ⁻¹ • (y - x)), ⟨γ⁻¹ • (y - x), ?_, rfl⟩,
      by rw [neg_smul, smul_inv_smul₀ hγ]; abel⟩
    rwa [show γ • (γ⁻¹ • y - γ⁻¹ • (y - x)) = x by
      rw [smul_sub, smul_inv_smul₀ hγ, smul_inv_smul₀ hγ, sub_sub_cancel]]
  · rintro ⟨_, ha, _, ⟨z, hz, hb⟩, heq⟩
    have hx : x = y - γ • z := by rw [← heq, ha, ← hb, neg_smul, sub_eq_add_neg]
    rw [show γ⁻¹ • (y - x) = z by rw [hx, sub_sub_cancel, inv_smul_smul₀ hγ], hx]
    rwa [show γ • (γ⁻¹ • y - z) = y - γ • z by rw [smul_sub, smul_inv_smul₀ hγ]] at hz

/-- Symmetric form of the scaled inverse-resolvent identity for $\gamma \ne 0$:
$J_{\gamma A} = \mathrm{Id} - \gamma J_{\gamma^{-1} A^{-1}} \circ (\gamma^{-1} \mathrm{Id})$. -/
theorem setResolvent_eq_id_sub_opInv (A : H → Set H) {γ : ℝ} (hγ : γ ≠ 0) :
    setResolvent A γ =
      opAdd (ofFun id) (opSmul (-γ) (compSmulOp γ⁻¹ (setResolvent (opInv A) γ⁻¹))) := by
  simpa only [opInv_opInv] using setResolvent_opInv_eq_id_sub (opInv A) hγ

/-- For any operator $A$ and $\mu \ne 0$,
$(A + \mu^{-1} \mathrm{Id})^{-1} = J_{\mu A} \circ (\mu\,\mathrm{Id})$. -/
theorem opInv_opAdd_smul_id_eq_compSmulOp_setResolvent (A : H → Set H) {μ : ℝ} (hμ : μ ≠ 0) :
    opInv (opAdd A (opSmul μ⁻¹ (ofFun id))) = compSmulOp μ (setResolvent A μ) := by
  funext y; ext x
  simp only [mem_opInv_iff, mem_opAdd_iff, mem_opSmul_iff, mem_ofFun_iff, id_eq,
    mem_compSmulOp_iff, mem_setResolvent_iff_mem hμ]
  refine ⟨fun ⟨u, hu, _, ⟨_, ha, hb⟩, heq⟩ ↦ ?_,
    fun h ↦ ⟨μ⁻¹ • (μ • y - x), h, μ⁻¹ • x, ⟨x, rfl, rfl⟩,
      by rw [smul_sub, inv_smul_smul₀ hμ, sub_add_cancel]⟩⟩
  rwa [show μ⁻¹ • (μ • y - x) = u by
    rw [← heq, ← hb, ha, smul_add, smul_inv_smul₀ hμ, add_sub_cancel_right, inv_smul_smul₀ hμ]]

/-- General operator-inversion identity for $\mu \ne 0$:
$(A + \mu^{-1} \mathrm{Id})^{-1} = (\mathrm{Id} - \mu(A^{-1} + \mu \mathrm{Id})^{-1})
\circ (\mu\,\mathrm{Id})$. -/
theorem opInv_opAdd_inv_smul_id_eq (A : H → Set H) {μ : ℝ} (hμ : μ ≠ 0) :
    opInv (opAdd A (opSmul μ⁻¹ (ofFun id))) =
      compSmulOp μ
        (opAdd (ofFun id) (opSmul (-μ) (opInv (opAdd (opInv A) (opSmul μ (ofFun id)))))) := by
  rw [opInv_opAdd_smul_id_eq_compSmulOp_setResolvent A hμ, setResolvent_eq_id_sub_opInv A hμ]
  have hinv := opInv_opAdd_smul_id_eq_compSmulOp_setResolvent (opInv A) (inv_ne_zero hμ)
  rw [inv_inv] at hinv; rw [hinv]

/-- Second form of the operator-inversion identity for $\mu \ne 0$:
$(A + \mu^{-1} \mathrm{Id})^{-1} = \mu (\mathrm{Id} - (\mu^{-1} A^{-1} + \mathrm{Id})^{-1})$. -/
theorem opInv_opAdd_inv_smul_id_eq_smul_sub (A : H → Set H) {μ : ℝ} (hμ : μ ≠ 0) :
    opInv (opAdd A (opSmul μ⁻¹ (ofFun id))) =
      opSmul μ (opAdd (ofFun id) (opSmul (-1 : ℝ) (setResolvent (opInv A) μ⁻¹))) := by
  rw [opInv_opAdd_smul_id_eq_compSmulOp_setResolvent A hμ, setResolvent_eq_id_sub_opInv A hμ]
  funext y; ext x
  simp only [mem_compSmulOp_iff, mem_opAdd_iff, mem_ofFun_iff, id_eq, mem_opSmul_iff,
    inv_smul_smul₀ hμ, neg_one_smul]
  exact ⟨fun ⟨_, ha, _, ⟨z, hz, hb⟩, heq⟩ ↦
      ⟨y + -z, ⟨y, rfl, -z, ⟨z, hz, rfl⟩, rfl⟩,
        by rw [← heq, ha, ← hb, smul_add, smul_neg, neg_smul]⟩,
    fun ⟨_, ⟨_, ha, _, ⟨z, hz, hb⟩, hw⟩, heq⟩ ↦
      ⟨μ • y, rfl, (-μ) • z, ⟨z, hz, rfl⟩,
        by rw [← heq, ← hw, ha, ← hb, smul_add, smul_neg, neg_smul]⟩⟩

/-- Characterization of $A^{-1}$ via the scaled resolvent identity ($\mu \ne 0$). -/
theorem eq_opInv_of_opInv_opAdd_eq {A B : H → Set H} {μ : ℝ} (hμ : μ ≠ 0)
    (h : opInv (opAdd A (opSmul μ⁻¹ (ofFun id))) =
      compSmulOp μ
        (opAdd (ofFun id) (opSmul (-μ) (opInv (opAdd B (opSmul μ (ofFun id))))))) :
    B = opInv A := by
  have hB := opInv_opAdd_inv_smul_id_eq (opInv B) hμ
  rw [opInv_opInv] at hB
  have hadd : opAdd A (opSmul μ⁻¹ (ofFun id)) = opAdd (opInv B) (opSmul μ⁻¹ (ofFun id)) := by
    simpa only [opInv_opInv] using congrArg opInv (h.trans hB.symm)
  rw [opSmul_ofFun] at hadd; rw [opAdd_ofFun_cancel_right hadd, opInv_opInv]
end SetResolvent

section HilbertSetResolvent
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For maximally monotone $A$ and $\gamma > 0$, `resolvent A γ y ∈ setResolvent A γ y`. -/
theorem IsMaximalMonotone.resolvent_mem_setResolvent {A : H → Set H} (hA : IsMaximalMonotone A)
    {γ : ℝ} (hγ : 0 < γ) (y : H) : resolvent A γ y ∈ setResolvent A γ y :=
  mem_setResolvent_iff.mpr (hA.resolvent_spec hγ y)

/-- For maximally monotone $A$ and $\gamma > 0$, `setResolvent A γ y = {resolvent A γ y}`. -/
theorem IsMaximalMonotone.setResolvent_eq_singleton_resolvent {A : H → Set H}
    (hA : IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) (y : H) :
    setResolvent A γ y = {resolvent A γ y} := by
  ext x; rw [mem_setResolvent_iff, Set.mem_singleton_iff, hA.eq_resolvent_iff hγ]

/-- For maximally monotone $A$ and $\gamma > 0$, `setResolvent A γ = ofFun (resolvent A γ)`. -/
theorem IsMaximalMonotone.setResolvent_eq_ofFun_resolvent {A : H → Set H}
    (hA : IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) :
    setResolvent A γ = ofFun (resolvent A γ) :=
  funext fun y ↦ hA.setResolvent_eq_singleton_resolvent hγ y

/-- Maximally monotone operators with equal single-valued resolvents ($\gamma > 0$) coincide. -/
theorem IsMaximalMonotone.eq_of_resolvent_eq {A B : H → Set H} (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) {γ : ℝ} (hγ : 0 < γ) (h : resolvent A γ = resolvent B γ) : A = B :=
  eq_of_setResolvent_eq hγ.ne' <| by
    rw [hA.setResolvent_eq_ofFun_resolvent hγ, hB.setResolvent_eq_ofFun_resolvent hγ, h]

/-- Scaling rule for single-valued resolvents: $J_{\gamma (\alpha A)} = J_{(\gamma \alpha) A}$. -/
theorem IsMaximalMonotone.resolvent_opSmul {A : H → Set H} (hA : IsMaximalMonotone A)
    {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (y : H) :
    resolvent (MonotoneOperator.opSmul α A) γ y = resolvent A (γ * α) y := by
  have hmem : resolvent (MonotoneOperator.opSmul α A) γ y ∈ setResolvent A (γ * α) y := by
    rw [← setResolvent_opSmul α γ A]; exact (hA.opSmul hα).resolvent_mem_setResolvent hγ y
  rwa [hA.setResolvent_eq_singleton_resolvent (mul_pos hγ hα) y, Set.mem_singleton_iff] at hmem

/-- Value-shift rule: $J_{\gamma(A + u)}(y) = J_{\gamma A}(y - \gamma u)$. -/
theorem IsMaximalMonotone.resolvent_shiftValOp {A : H → Set H} (hA : IsMaximalMonotone A)
    (u : H) {γ : ℝ} (hγ : 0 < γ) (y : H) :
    resolvent (MonotoneOperator.shiftValOp A u) γ y = resolvent A γ (y - γ • u) := by
  have h1 := (hA.shiftValOp u).resolvent_mem_setResolvent hγ y
  rwa [setResolvent_shiftValOp, mem_shiftArgOp_iff, ← sub_eq_add_neg,
    hA.setResolvent_eq_singleton_resolvent hγ (y - γ • u), Set.mem_singleton_iff] at h1

/-- Argument-shift rule: $J_{\gamma(A((\cdot) + z))}(y) = J_{\gamma A}(y + z) - z$. -/
theorem IsMaximalMonotone.resolvent_shiftArgOp {A : H → Set H} (hA : IsMaximalMonotone A)
    (z : H) {γ : ℝ} (hγ : 0 < γ) (y : H) :
    resolvent (MonotoneOperator.shiftArgOp A z) γ y = resolvent A γ (y + z) - z := by
  have h1 := (hA.shiftArgOp z).resolvent_mem_setResolvent hγ y
  rw [setResolvent_shiftArgOp, mem_shiftValOp_iff_sub, sub_neg_eq_add, mem_shiftArgOp_iff,
    hA.setResolvent_eq_singleton_resolvent hγ (y + z), Set.mem_singleton_iff] at h1
  exact eq_sub_of_add_eq h1

/-- **Minty's graph parametrization**: for maximally monotone $A$ and $\gamma > 0$,
$\mathrm{gra}(A) = \{(J_{\gamma A}(y),\, \gamma^{-1}(y - J_{\gamma A}(y))) \mid y \in H\}$. -/
theorem IsMaximalMonotone.graph_eq_range_resolvent {A : H → Set H} (hA : IsMaximalMonotone A)
    {γ : ℝ} (hγ : 0 < γ) :
    graph A = Set.range (fun y : H ↦ (resolvent A γ y, γ⁻¹ • (y - resolvent A γ y))) := by
  ext ⟨x, u⟩; simp only [mem_graph_iff, Set.mem_range, Prod.mk.injEq]
  refine ⟨fun hu ↦ ?_, fun ⟨y, hx, hu⟩ ↦ by subst hx; subst hu; exact hA.sub_resolvent_mem hγ y⟩
  have hres : resolvent A γ (x + γ • u) = x := ((hA.eq_resolvent_iff hγ).mpr ⟨u, hu, rfl⟩).symm
  exact ⟨x + γ • u, hres, by rw [hres, add_sub_cancel_left, inv_smul_smul₀ hγ.ne']⟩

/-- For maximally monotone $A$ and $\gamma > 0$, $\mathrm{dom}(A) = \mathrm{ran}(J_{\gamma A})$. -/
theorem IsMaximalMonotone.effectiveDomain_eq_range_resolvent {A : H → Set H}
    (hA : IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) :
    effectiveDomain A = Set.range (resolvent A γ) := by
  ext x; simp only [mem_effectiveDomain_iff, Set.Nonempty, Set.mem_range]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨x + γ • u, ((hA.eq_resolvent_iff hγ).mpr ⟨u, hu, rfl⟩).symm⟩,
    fun ⟨y, hy⟩ ↦ ⟨γ⁻¹ • (y - x), hy ▸ hA.sub_resolvent_mem hγ y⟩⟩

/-- For maximally monotone $A$ and $\gamma > 0$, $\mathrm{ran}(A) = \mathrm{ran}({}^\gamma A)$. -/
theorem IsMaximalMonotone.operatorRange_eq_range_yosidaApprox {A : H → Set H}
    (hA : IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) :
    operatorRange A = Set.range (yosidaApprox A γ) := by
  ext u; simp only [mem_operatorRange_iff, Set.mem_range]
  refine ⟨fun ⟨x, hu⟩ ↦ ⟨x + γ • u, ?_⟩, fun ⟨y, hy⟩ ↦
    ⟨resolvent A γ y, hy ▸ yosidaApprox_mem_resolvent hA hγ y⟩⟩
  have hres : resolvent A γ (x + γ • u) = x := ((hA.eq_resolvent_iff hγ).mpr ⟨u, hu, rfl⟩).symm
  rw [yosidaApprox_apply, hres, add_sub_cancel_left, inv_smul_smul₀ hγ.ne']
end HilbertSetResolvent

/-! ### Firmly Nonexpansive Operators as Resolvents -/

section FirmlyNonexpansiveAsResolvent

section AlgebraicGroup
variable {H : Type*} [AddCommGroup H]
/-- Membership characterization of $T^{-1} - \mathrm{Id}$:
$u \in (T^{-1} - \mathrm{Id})(x) \iff T(x + u) = x$. -/
@[grind =] theorem mem_opInv_ofFun_sub_id_iff {T : H → H} {x u : H} :
    u ∈ opAdd (opInv (ofFun T)) (ofFun (-id)) x ↔ T (x + u) = x := by
  simp only [mem_opAdd_iff, mem_opInv_iff, mem_ofFun_iff, Pi.neg_apply, id_eq]
  exact ⟨fun ⟨y, hxy, _, h1, h2⟩ ↦ by rw [← h2, h1, show x + (y + -x) = y by abel]; exact hxy.symm,
    fun h ↦ ⟨x + u, h.symm, -x, rfl, by abel⟩⟩
end AlgebraicGroup

section AlgebraicModule
variable {H : Type*} [AddCommGroup H] [Module ℝ H]
/-- For any map $T : H \to H$, the unit-step set-valued resolvent of $T^{-1} - \mathrm{Id}$ is
$\{T(y)\}$. -/
theorem setResolvent_opInv_ofFun_sub_id_one (T : H → H) (y : H) :
    setResolvent (opAdd (opInv (ofFun T)) (ofFun (-id))) 1 y = {T y} := by
  ext x; rw [mem_setResolvent_one_iff, mem_opInv_ofFun_sub_id_iff, add_sub_cancel,
    Set.mem_singleton_iff, eq_comm]

/-- For any map $T : H \to H$ and $\gamma \ne 0$,
`resolvent (opSmul γ⁻¹ (opAdd (opInv (ofFun T)) (ofFun (-id)))) γ = T`. -/
theorem resolvent_opSmul_inv_opInv_ofFun_sub_id (T : H → H) {γ : ℝ} (hγ : γ ≠ 0) :
    resolvent (opSmul γ⁻¹ (opAdd (opInv (ofFun T)) (ofFun (-id)))) γ = T := by
  funext y
  have hex : ∃ x : H, ∃ u ∈ opSmul γ⁻¹ (opAdd (opInv (ofFun T)) (ofFun (-id))) x,
      x + γ • u = y :=
    ⟨T y, γ⁻¹ • (y - T y), ⟨y - T y, mem_opInv_ofFun_sub_id_iff.mpr (by rw [add_sub_cancel]), rfl⟩,
      by rw [smul_inv_smul₀ hγ, add_sub_cancel]⟩
  obtain ⟨_, ⟨v, hv, rfl⟩, heq⟩ := resolvent_spec_of_exists hex
  rw [smul_inv_smul₀ hγ] at heq; have hT := mem_opInv_ofFun_sub_id_iff.mp hv
  rw [heq] at hT; exact hT.symm

/-- For any map $T : H \to H$, `resolvent (opAdd (opInv (ofFun T)) (ofFun (-id))) 1 = T`. -/
theorem resolvent_opInv_ofFun_sub_id_one (T : H → H) :
    resolvent (opAdd (opInv (ofFun T)) (ofFun (-id))) 1 = T := by
  simpa using resolvent_opSmul_inv_opInv_ofFun_sub_id T one_ne_zero
end AlgebraicModule

section InnerProduct
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- **Eckstein–Bertsekas / Minty theorem**: if $T : H \to H$ is firmly nonexpansive on a real inner
product space, then $T^{-1} - \mathrm{Id}$ is maximally monotone. -/
theorem isMaximalMonotone_opInv_ofFun_sub_id {T : H → H} (hT : IsFirmlyNonexpansive T) :
    IsMaximalMonotone (opAdd (opInv (ofFun T)) (ofFun (-id))) := by
  have hcoc : IsCocoercive 1 T := isFirmlyNonexpansive_iff_isCocoercive_one.mp hT
  have hmono : IsSetMonotone (opAdd (opInv (ofFun T)) (ofFun (-id))) := fun x y u v hu hv ↦ by
    rw [mem_opInv_ofFun_sub_id_iff] at hu hv
    have hle := (isCocoercive_iff.mp hcoc) (x + u) (y + v)
    rw [one_mul, hu, hv, show (x + u) - (y + v) = (x - y) + (u - v) by abel,
      inner_add_right, real_inner_self_eq_norm_sq] at hle; linarith
  exact hmono.isMaximalMonotone_of_surjective_id_add fun y ↦
    ⟨T y, mem_opInv_ofFun_sub_id_iff.mpr (by rw [add_sub_cancel])⟩

/-- Scaled version: for firmly nonexpansive $T$ and $\gamma > 0$,
$\gamma^{-1}(T^{-1} - \mathrm{Id})$ is maximally monotone. -/
theorem isMaximalMonotone_opSmul_inv_opInv_ofFun_sub_id {T : H → H} (hT : IsFirmlyNonexpansive T)
    {γ : ℝ} (hγ : 0 < γ) :
    IsMaximalMonotone (opSmul γ⁻¹ (opAdd (opInv (ofFun T)) (ofFun (-id)))) :=
  (isMaximalMonotone_opInv_ofFun_sub_id hT).opSmul (inv_pos.mpr hγ)

/-- For maximally monotone $A$ and $\gamma > 0$,
$A = \gamma^{-1}(J_{\gamma A}^{-1} - \mathrm{Id})$. -/
theorem IsMaximalMonotone.eq_opSmul_inv_opInv_resolvent_sub_id [CompleteSpace H] {A : H → Set H}
    (hA : IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) :
    A = MonotoneOperator.opSmul γ⁻¹
      (opAdd (MonotoneOperator.opInv (ofFun (resolvent A γ))) (ofFun (-id))) :=
  hA.eq_of_resolvent_eq
    (isMaximalMonotone_opSmul_inv_opInv_ofFun_sub_id (hA.isFirmlyNonexpansive_resolvent hγ) hγ) hγ
    (resolvent_opSmul_inv_opInv_ofFun_sub_id (resolvent A γ) hγ.ne').symm

/-- For maximally monotone $A$, $A = J_A^{-1} - \mathrm{Id}$. -/
theorem IsMaximalMonotone.eq_opInv_resolvent_sub_id [CompleteSpace H] {A : H → Set H}
    (hA : IsMaximalMonotone A) :
    A = opAdd (MonotoneOperator.opInv (ofFun (resolvent A 1))) (ofFun (-id)) := by
  simpa using hA.eq_opSmul_inv_opInv_resolvent_sub_id zero_lt_one

/-- On a real Hilbert space, $T : H \to H$ is firmly nonexpansive iff $T$ is the $\gamma$-resolvent
of a maximally monotone operator (for any fixed $\gamma > 0$). -/
theorem isFirmlyNonexpansive_iff_exists_isMaximalMonotone_resolvent [CompleteSpace H]
    {T : H → H} {γ : ℝ} (hγ : 0 < γ) :
    IsFirmlyNonexpansive T ↔ ∃ A : H → Set H, IsMaximalMonotone A ∧ resolvent A γ = T :=
  ⟨fun hT ↦ ⟨opSmul γ⁻¹ (opAdd (opInv (ofFun T)) (ofFun (-id))),
      isMaximalMonotone_opSmul_inv_opInv_ofFun_sub_id hT hγ,
      resolvent_opSmul_inv_opInv_ofFun_sub_id T hγ.ne'⟩,
    fun ⟨_, hA, heq⟩ ↦ heq ▸ hA.isFirmlyNonexpansive_resolvent hγ⟩
end InnerProduct
end FirmlyNonexpansiveAsResolvent

/-! ### Affine Inner-Product Identities and Convex Combinations -/

section AffineAndConvexCombinations
variable {ι H : Type*}

private lemma sum_smul_sub [AddCommGroup H] [Module ℝ H] (s : Finset ι) (w : ι → ℝ)
    (f g : ι → H) :
    (∑ i ∈ s, w i • f i) - (∑ i ∈ s, w i • g i) = ∑ i ∈ s, w i • (f i - g i) := by
  rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm

private lemma norm_sum_smul_sub_le [NormedAddCommGroup H] [NormedSpace ℝ H] {s : Finset ι}
    {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (f g : ι → H) :
    ‖(∑ i ∈ s, w i • f i) - (∑ i ∈ s, w i • g i)‖ ≤ ∑ i ∈ s, w i * ‖f i - g i‖ := by
  rw [sum_smul_sub]
  refine (norm_sum_le _ _).trans_eq <| Finset.sum_congr rfl fun i hi ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg (hw i hi)]

/-- Convex combinations of $1$-Lipschitz maps are $1$-Lipschitz on any real normed space. -/
theorem lipschitzWith_one_sum_smul [NormedAddCommGroup H] [NormedSpace ℝ H]
    {s : Finset ι} {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    {N : ι → H → H} (hN : ∀ i ∈ s, LipschitzWith 1 (N i)) :
    LipschitzWith 1 (fun x ↦ ∑ i ∈ s, w i • N i x) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    calc ‖(∑ i ∈ s, w i • N i x) - (∑ i ∈ s, w i • N i y)‖
        ≤ ∑ i ∈ s, w i * ‖N i x - N i y‖ := norm_sum_smul_sub_le hw _ _
      _ ≤ ∑ i ∈ s, w i * ‖x - y‖ := Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using (hN i hi).dist_le_mul x y)
            (hw i hi)
      _ = ‖x - y‖ := by rw [← Finset.sum_mul, hw_sum, one_mul]

/-- Weighted sums of sequentially weakly continuous maps are sequentially weakly continuous. -/
theorem isWeakSeqContinuous_sum_smul [AddCommMonoid H] [Module ℝ H] [TopologicalSpace H]
    (s : Finset ι) (w : ι → ℝ) {T : ι → H → H} (hT : ∀ i ∈ s, IsWeakSeqContinuous (T i)) :
    IsWeakSeqContinuous (fun x ↦ ∑ i ∈ s, w i • T i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isWeakSeqContinuous_const (0 : H)
  | insert a t ha ih =>
    simpa only [Finset.sum_insert ha] using
      ((hT a (Finset.mem_insert_self a t)).const_smul (w a)).add
        (ih fun i hi ↦ hT i (Finset.mem_insert_of_mem hi))

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Affine inner-product identity**: if $\sum_{i \in s} w_i = 1$, then
$\bigl\langle \sum_{i \in s} w_i x_i,\, \sum_{j \in s} w_j u_j \bigr\rangle
+ \frac{1}{2} \sum_{i,j \in s} w_i w_j \langle x_i - x_j, u_i - u_j \rangle
= \sum_{i \in s} w_i \langle x_i, u_i \rangle$. -/
theorem inner_sum_smul_add_half_sum_eq {s : Finset ι} {w : ι → ℝ} (hw : ∑ i ∈ s, w i = 1)
    (x u : ι → H) :
    ⟪∑ i ∈ s, w i • x i, ∑ j ∈ s, w j • u j⟫_ℝ +
        (1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s, w i * w j * ⟪x i - x j, u i - u j⟫_ℝ =
      ∑ i ∈ s, w i * ⟪x i, u i⟫_ℝ := by
  have hinner : ⟪∑ i ∈ s, w i • x i, ∑ j ∈ s, w j • u j⟫_ℝ =
      ∑ i ∈ s, ∑ j ∈ s, w i * w j * ⟪x i, u j⟫_ℝ := by
    rw [sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
  have hswap : ∑ i ∈ s, ∑ j ∈ s, w i * w j * ⟪x j, u i⟫_ℝ =
      ∑ i ∈ s, ∑ j ∈ s, w i * w j * ⟪x i, u j⟫_ℝ := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdiag : ∑ i ∈ s, ∑ j ∈ s, w i * w j * ⟪x i, u i⟫_ℝ = ∑ i ∈ s, w i * ⟪x i, u i⟫_ℝ := by
    have : ∀ i : ι, ∑ j ∈ s, w i * w j * ⟪x i, u i⟫_ℝ = (∑ j ∈ s, w j) * (w i * ⟪x i, u i⟫_ℝ) :=
      fun i ↦ by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp [this, hw]
  have hdiag2 : ∑ i ∈ s, ∑ j ∈ s, w i * w j * ⟪x j, u j⟫_ℝ = ∑ i ∈ s, w i * ⟪x i, u i⟫_ℝ := by
    rw [Finset.sum_comm]
    calc ∑ j ∈ s, ∑ i ∈ s, w i * w j * ⟪x j, u j⟫_ℝ
        = ∑ j ∈ s, ∑ i ∈ s, w j * w i * ⟪x j, u j⟫_ℝ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ i ∈ s, w i * ⟪x i, u i⟫_ℝ := hdiag
  have hsplit : ∀ i j : ι, w i * w j * ⟪x i - x j, u i - u j⟫_ℝ =
      (w i * w j * ⟪x i, u i⟫_ℝ + w i * w j * ⟪x j, u j⟫_ℝ) -
        (w i * w j * ⟪x i, u j⟫_ℝ + w i * w j * ⟪x j, u i⟫_ℝ) := fun _ _ ↦ by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hdiag, hdiag2, hswap, ← hinner]; ring

/-- **Affine norm-square identity**: if $\sum_{i \in s} w_i = 1$, then
$\bigl\|\sum_{i \in s} w_i x_i\bigr\|^2 = \sum_{i \in s} w_i \|x_i\|^2
- \frac{1}{2} \sum_{i,j \in s} w_i w_j \|x_i - x_j\|^2$. -/
theorem norm_sum_smul_sq_eq {s : Finset ι} {w : ι → ℝ} (hw : ∑ i ∈ s, w i = 1) (x : ι → H) :
    ‖∑ i ∈ s, w i • x i‖ ^ 2 = ∑ i ∈ s, w i * ‖x i‖ ^ 2 -
      (1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s, w i * w j * ‖x i - x j‖ ^ 2 := by
  have h := inner_sum_smul_add_half_sum_eq hw x x
  simp only [real_inner_self_eq_norm_sq] at h; linarith

/-- Convex combinations of firmly nonexpansive operators are firmly nonexpansive. -/
theorem isFirmlyNonexpansive_sum_smul {s : Finset ι} {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (hw_sum : ∑ i ∈ s, w i = 1) {T : ι → H → H} (hT : ∀ i ∈ s, IsFirmlyNonexpansive (T i)) :
    IsFirmlyNonexpansive (fun x ↦ ∑ i ∈ s, w i • T i x) := by
  rw [isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id]
  have hrew : (fun x ↦ (2 : ℝ) • (∑ i ∈ s, w i • T i x) - x) =
      fun x ↦ ∑ i ∈ s, w i • ((2 : ℝ) • T i x - x) := by
    funext x; simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul]
    congr 1; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
  rw [hrew]; exact lipschitzWith_one_sum_smul hw hw_sum fun i hi ↦
    isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id.mp (hT i hi)

/-- **Equality in a strictly positive convex combination of firmly nonexpansive operators**: if
$\|T x - T y\|^2 = \langle x - y, T x - T y \rangle$ for $T = \sum_{i \in s} w_i T_i$, then
$T_i x - T_i y = T x - T y$ for every $i \in s$. -/
theorem sub_eq_sum_smul_sub_of_norm_sq_eq_inner {s : Finset ι} {w : ι → ℝ}
    (hw_pos : ∀ i ∈ s, 0 < w i) (hw_sum : ∑ i ∈ s, w i = 1) {T : ι → H → H}
    (hT : ∀ i ∈ s, IsFirmlyNonexpansive (T i)) {x y : H}
    (heq : ‖(∑ i ∈ s, w i • T i x) - (∑ i ∈ s, w i • T i y)‖ ^ 2 =
      ⟪x - y, (∑ i ∈ s, w i • T i x) - (∑ i ∈ s, w i • T i y)⟫_ℝ) :
    ∀ i ∈ s, T i x - T i y = (∑ j ∈ s, w j • T j x) - (∑ j ∈ s, w j • T j y) := by
  let d : ι → H := fun i ↦ T i x - T i y
  have hsub : (∑ j ∈ s, w j • T j x) - (∑ j ∈ s, w j • T j y) = ∑ j ∈ s, w j • d j :=
    sum_smul_sub s w (fun j ↦ T j x) (fun j ↦ T j y)
  have hsum_le : ∑ i ∈ s, w i * ‖d i‖ ^ 2 ≤ ⟪x - y, ∑ j ∈ s, w j • d j⟫_ℝ := by
    rw [inner_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [real_inner_smul_right, real_inner_comm (d i) (x - y)]
    exact mul_le_mul_of_nonneg_left (by simpa [d] using (isCocoercive_iff.mp
      (isFirmlyNonexpansive_iff_isCocoercive_one.mp (hT i hi))) x y) (hw_pos i hi).le
  have hnorm := norm_sum_smul_sq_eq hw_sum d; rw [hsub] at heq
  have hterm_nn : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ w i * w j * ‖d i - d j‖ ^ 2 := fun i hi j hj ↦
    mul_nonneg (mul_nonneg (hw_pos i hi).le (hw_pos j hj).le) (sq_nonneg _)
  have hdbl0 : ∑ i ∈ s, ∑ j ∈ s, w i * w j * ‖d i - d j‖ ^ 2 = 0 := by
    have hnn := Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ hterm_nn i hi j hj
    linarith
  have hpair : ∀ i ∈ s, ∀ j ∈ s, d i = d j := fun i hi j hj ↦ by
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦
      Finset.sum_nonneg fun l hl ↦ hterm_nn k hk l hl).mp hdbl0 i hi
    have hij0 := (Finset.sum_eq_zero_iff_of_nonneg fun l hl ↦ hterm_nn i hi l hl).mp hi0 j hj
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hij0).resolve_left (mul_pos (hw_pos i hi) (hw_pos j hj)).ne')))
  intro i hi; rw [hsub]
  calc d i = (∑ j ∈ s, w j) • d i := by rw [hw_sum, one_smul]
    _ = ∑ j ∈ s, w j • d i := Finset.sum_smul
    _ = ∑ j ∈ s, w j • d j := Finset.sum_congr rfl fun j hj ↦ by rw [hpair i hi j hj]

/-- Dominance of injectivity for strictly positive convex combinations of firmly nonexpansive
operators. -/
theorem injective_sum_smul_of_isFirmlyNonexpansive {s : Finset ι} {w : ι → ℝ}
    (hw_pos : ∀ i ∈ s, 0 < w i) (hw_sum : ∑ i ∈ s, w i = 1) {T : ι → H → H}
    (hT : ∀ i ∈ s, IsFirmlyNonexpansive (T i)) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hinj : Function.Injective (T i₀)) : Function.Injective (fun x ↦ ∑ i ∈ s, w i • T i x) := by
  intro x y hxy; dsimp only at hxy
  have heq : ‖(∑ i ∈ s, w i • T i x) - (∑ i ∈ s, w i • T i y)‖ ^ 2 =
      ⟪x - y, (∑ i ∈ s, w i • T i x) - (∑ i ∈ s, w i • T i y)⟫_ℝ := by
    rw [hxy, sub_self, norm_zero, sq, zero_mul, inner_zero_right]
  have hi := sub_eq_sum_smul_sub_of_norm_sq_eq_inner hw_pos hw_sum hT heq i₀ hi₀
  rw [hxy, sub_self] at hi; exact hinj (sub_eq_zero.mp hi)

/-- Equality in a strictly positive convex combination of nonexpansive maps: if
$\|N x - N y\| = \|x - y\|$ for $N = \sum_{i \in s} w_i N_i$, then $N_i x - N_i y = N x - N y$ for
every $i \in s$. -/
theorem sub_eq_sum_smul_sub_of_norm_eq {s : Finset ι} {w : ι → ℝ}
    (hw_pos : ∀ i ∈ s, 0 < w i) (hw_sum : ∑ i ∈ s, w i = 1) {N : ι → H → H}
    (hN : ∀ i ∈ s, LipschitzWith 1 (N i)) {x y : H}
    (heq : ‖(∑ i ∈ s, w i • N i x) - (∑ i ∈ s, w i • N i y)‖ = ‖x - y‖) :
    ∀ i ∈ s, N i x - N i y = (∑ j ∈ s, w j • N j x) - (∑ j ∈ s, w j • N j y) := by
  let T : ι → H → H := fun i z ↦ (1 / 2 : ℝ) • (N i z + z)
  have hT : ∀ i ∈ s, IsFirmlyNonexpansive (T i) := fun i hi ↦ by
    rw [isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id]
    convert hN i hi using 1; funext z; simp only [T, smul_smul]; norm_num
  have hsumT : ∀ z : H, ∑ i ∈ s, w i • T i z = (1 / 2 : ℝ) • ((∑ i ∈ s, w i • N i z) + z) := by
    intro z
    calc ∑ i ∈ s, w i • T i z
        = ∑ i ∈ s, (1 / 2 : ℝ) • (w i • N i z + w i • z) := Finset.sum_congr rfl fun i _ ↦ by
            simp only [T, smul_add, smul_smul]; congr 1 <;> rw [mul_comm]
      _ = (1 / 2 : ℝ) • ∑ i ∈ s, (w i • N i z + w i • z) := Finset.smul_sum.symm
      _ = (1 / 2 : ℝ) • ((∑ i ∈ s, w i • N i z) + z) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_smul, hw_sum, one_smul]
  set dx : H := x - y; set dN : H := (∑ i ∈ s, w i • N i x) - (∑ i ∈ s, w i • N i y)
  have hdT : (∑ i ∈ s, w i • T i x) - (∑ i ∈ s, w i • T i y) = (1 / 2 : ℝ) • (dN + dx) := by
    rw [hsumT x, hsumT y, ← smul_sub]; congr 1; simp only [dN, dx]; abel
  have hTeq : ‖(∑ i ∈ s, w i • T i x) - (∑ i ∈ s, w i • T i y)‖ ^ 2 =
      ⟪x - y, (∑ i ∈ s, w i • T i x) - (∑ i ∈ s, w i • T i y)⟫_ℝ := by
    rw [hdT, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow,
      norm_add_sq_real, real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_comm dN dx, show ‖dN‖ ^ 2 = ‖dx‖ ^ 2 by rw [heq]]; ring
  intro i hi
  have hTi := sub_eq_sum_smul_sub_of_norm_sq_eq_inner hw_pos hw_sum hT hTeq i hi
  rw [hdT] at hTi
  have hTi' : (1 / 2 : ℝ) • ((N i x - N i y) + dx) = (1 / 2 : ℝ) • (dN + dx) := by
    rw [← hTi]; simp only [T, dx, ← smul_sub]; congr 1; abel
  exact add_right_cancel (smul_right_injective H (by norm_num : (1 / 2 : ℝ) ≠ 0) hTi')

/-- **Reich's common fixed-point characterization**: for $1$-Lipschitz maps $N_i$ ($i \in s$) and
strictly positive weights summing to $1$, if $\bigcap_{i \in s} \mathrm{Fix}(N_i)$ is nonempty,
then $\mathrm{Fix}\bigl(\sum_{i \in s} w_i N_i\bigr) = \bigcap_{i \in s} \mathrm{Fix}(N_i)$. -/
theorem fixedPoints_sum_smul_eq_biInter_of_lipschitzWith_one {s : Finset ι} {w : ι → ℝ}
    (hw_pos : ∀ i ∈ s, 0 < w i) (hw_sum : ∑ i ∈ s, w i = 1) {N : ι → H → H}
    (hN : ∀ i ∈ s, LipschitzWith 1 (N i))
    (hne : (⋂ i ∈ s, Function.fixedPoints (N i)).Nonempty) :
    Function.fixedPoints (fun x ↦ ∑ i ∈ s, w i • N i x) =
      ⋂ i ∈ s, Function.fixedPoints (N i) := by
  have hfix : ∀ z : H, (∀ j ∈ s, N j z = z) → ∑ j ∈ s, w j • N j z = z := fun z hz ↦ by
    calc ∑ j ∈ s, w j • N j z = ∑ j ∈ s, w j • z := Finset.sum_congr rfl fun j hj ↦ by rw [hz j hj]
      _ = z := by rw [← Finset.sum_smul, hw_sum, one_smul]
  ext x; simp only [Function.mem_fixedPoints, Function.IsFixedPt, Set.mem_iInter]
  refine ⟨fun hx i hi ↦ ?_, hfix x⟩
  obtain ⟨y, hy⟩ := hne
  simp only [Set.mem_iInter, Function.mem_fixedPoints, Function.IsFixedPt] at hy
  have hNy := hfix y hy
  have hsub := sub_eq_sum_smul_sub_of_norm_eq hw_pos hw_sum hN (x := x) (y := y)
    (by rw [hx, hNy]) i hi
  rw [hx, hNy, hy i hi] at hsub; exact sub_left_inj.mp hsub

/-- Common fixed-point characterization for a strictly positive convex combination of firmly
nonexpansive operators. -/
theorem fixedPoints_sum_smul_eq_biInter_of_isFirmlyNonexpansive {s : Finset ι} {w : ι → ℝ}
    (hw_pos : ∀ i ∈ s, 0 < w i) (hw_sum : ∑ i ∈ s, w i = 1) {T : ι → H → H}
    (hT : ∀ i ∈ s, IsFirmlyNonexpansive (T i))
    (hne : (⋂ i ∈ s, Function.fixedPoints (T i)).Nonempty) :
    Function.fixedPoints (fun x ↦ ∑ i ∈ s, w i • T i x) =
      ⋂ i ∈ s, Function.fixedPoints (T i) :=
  fixedPoints_sum_smul_eq_biInter_of_lipschitzWith_one hw_pos hw_sum
    (fun i hi ↦ (hT i hi).lipschitzWith_one) hne
end AffineAndConvexCombinations

/-! ### Operator Properties and Resolvent Characterizations -/

section OperatorPredicates
variable {α β : Type*}

/-- A set-valued operator $A : \alpha \to \mathcal{P}(\beta)$ is *at most single-valued* if every
value $A(x)$ has at most one element. -/
def IsAtMostSingleValued (A : α → Set β) : Prop := ∀ x : α, (A x).Subsingleton

theorem isAtMostSingleValued_def (A : α → Set β) :
    IsAtMostSingleValued A = ∀ x : α, (A x).Subsingleton := rfl

@[simp, grind =] theorem isAtMostSingleValued_iff {A : α → Set β} :
    IsAtMostSingleValued A ↔ ∀ x : α, (A x).Subsingleton := Iff.rfl

/-- Every single-valued lift `ofFun B` is at most single-valued. -/
theorem isAtMostSingleValued_ofFun (B : α → β) : IsAtMostSingleValued (ofFun B) :=
  fun _ ↦ by rw [ofFun_def]; exact Set.subsingleton_singleton

/-- For nonzero $c \in \mathbb{R}$, `opSmul c A` is at most single-valued iff `A` is. -/
theorem isAtMostSingleValued_opSmul_iff [AddCommGroup β] [Module ℝ β] {c : ℝ} (hc : c ≠ 0)
    {A : α → Set β} : IsAtMostSingleValued (opSmul c A) ↔ IsAtMostSingleValued A := by
  simp only [isAtMostSingleValued_iff, Set.Subsingleton, mem_opSmul_iff]
  exact ⟨fun h x u hu v hv ↦ smul_right_injective β hc (h x ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩),
    fun h x _ ⟨_, hu, h1⟩ _ ⟨_, hv, h2⟩ ↦ by rw [← h1, ← h2, h x hu hv]⟩

/-- A set-valued operator $A : \alpha \to \mathcal{P}(\beta)$ is *disjointly injective* if
distinct points have disjoint images, equivalently $A^{-1}$ is at most single-valued. -/
def IsDisjointlyInjective (A : α → Set β) : Prop := IsAtMostSingleValued (opInv A)

theorem isDisjointlyInjective_def (A : α → Set β) :
    IsDisjointlyInjective A = IsAtMostSingleValued (opInv A) := rfl

@[simp, grind =] theorem isDisjointlyInjective_iff {A : α → Set β} :
    IsDisjointlyInjective A ↔ ∀ ⦃x y : α⦄ ⦃u : β⦄, u ∈ A x → u ∈ A y → x = y := by
  simp only [isDisjointlyInjective_def, isAtMostSingleValued_iff, Set.Subsingleton, mem_opInv_iff]
  exact ⟨fun h _ _ u hx hy ↦ h u hx hy, fun h _ _ hx _ hy ↦ h hx hy⟩

/-- Disjoint-image characterization of `IsDisjointlyInjective`. -/
theorem isDisjointlyInjective_iff_disjoint {A : α → Set β} :
    IsDisjointlyInjective A ↔ ∀ ⦃x y : α⦄, x ≠ y → Disjoint (A x) (A y) := by
  rw [isDisjointlyInjective_iff]
  exact ⟨fun h _ _ hxy ↦ Set.disjoint_left.mpr fun _ hx hy ↦ hxy (h hx hy),
    fun h _ _ _ hx hy ↦ by_contra fun hxy ↦ Set.disjoint_left.mp (h hxy) hx hy⟩

/-- Empty-intersection characterization: $x \neq y \implies A(x) \cap A(y) = \varnothing$. -/
theorem isDisjointlyInjective_iff_inter_eq_empty {A : α → Set β} :
    IsDisjointlyInjective A ↔ ∀ ⦃x y : α⦄, x ≠ y → A x ∩ A y = ∅ := by
  simp only [isDisjointlyInjective_iff_disjoint, Set.disjoint_iff_inter_eq_empty]

theorem isDisjointlyInjective_opInv_iff {A : α → Set β} :
    IsDisjointlyInjective (opInv A) ↔ IsAtMostSingleValued A := by
  rw [isDisjointlyInjective_def, opInv_opInv]

/-- For nonzero $c \in \mathbb{R}$, `opSmul c A` is disjointly injective iff `A` is. -/
theorem isDisjointlyInjective_opSmul_iff [AddCommGroup β] [Module ℝ β] {c : ℝ} (hc : c ≠ 0)
    {A : α → Set β} : IsDisjointlyInjective (opSmul c A) ↔ IsDisjointlyInjective A := by
  simp only [isDisjointlyInjective_iff, mem_opSmul_iff]
  exact ⟨fun h _ _ u hx hy ↦ h ⟨u, hx, rfl⟩ ⟨u, hy, rfl⟩,
    fun h _ _ _ ⟨_, hx, h1⟩ ⟨_, hy, h2⟩ ↦
      h hx ((smul_right_injective β hc (h2.trans h1.symm)) ▸ hy)⟩
end OperatorPredicates

section StrictNonexpansive
variable {H : Type*}

section Seminormed
variable [SeminormedAddCommGroup H]
/-- A map $T : H \to H$ is *strictly nonexpansive* if $\|T(x) - T(y)\| < \|x - y\|$ for $x \ne y$.
-/
def IsStrictlyNonexpansive (T : H → H) : Prop := ∀ ⦃x y : H⦄, x ≠ y → ‖T x - T y‖ < ‖x - y‖

theorem isStrictlyNonexpansive_def (T : H → H) :
    IsStrictlyNonexpansive T = ∀ ⦃x y : H⦄, x ≠ y → ‖T x - T y‖ < ‖x - y‖ := rfl

@[simp, grind =] theorem isStrictlyNonexpansive_iff {T : H → H} :
    IsStrictlyNonexpansive T ↔ ∀ ⦃x y : H⦄, x ≠ y → ‖T x - T y‖ < ‖x - y‖ := Iff.rfl

/-- Every strictly nonexpansive map is $1$-Lipschitz. -/
theorem IsStrictlyNonexpansive.lipschitzWith_one {T : H → H} (hT : IsStrictlyNonexpansive T) :
    LipschitzWith 1 T :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    rcases eq_or_ne x y with rfl | hne <;> [simp; exact (hT hne).le]
end Seminormed

/-- Dominance of strict nonexpansiveness under strictly positive convex combinations. -/
theorem isStrictlyNonexpansive_sum_smul_of_exists {ι : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {s : Finset ι} {w : ι → ℝ} (hw_pos : ∀ i ∈ s, 0 < w i)
    (hw_sum : ∑ i ∈ s, w i = 1) {N : ι → H → H} (hN : ∀ i ∈ s, LipschitzWith 1 (N i))
    {i₀ : ι} (hi₀ : i₀ ∈ s) (hstrict : IsStrictlyNonexpansive (N i₀)) :
    IsStrictlyNonexpansive (fun x ↦ ∑ i ∈ s, w i • N i x) := fun x y hne ↦ by
  calc ‖(∑ i ∈ s, w i • N i x) - (∑ i ∈ s, w i • N i y)‖
      ≤ ∑ i ∈ s, w i * ‖N i x - N i y‖ := norm_sum_smul_sub_le (fun i hi ↦ (hw_pos i hi).le) _ _
    _ < ∑ i ∈ s, w i * ‖x - y‖ := Finset.sum_lt_sum
        (fun i hi ↦ mul_le_mul_of_nonneg_left
          (by simpa [dist_eq_norm] using (hN i hi).dist_le_mul x y) (hw_pos i hi).le)
        ⟨i₀, hi₀, mul_lt_mul_of_pos_left (hstrict hne) (hw_pos i₀ hi₀)⟩
    _ = ‖x - y‖ := by rw [← Finset.sum_mul, hw_sum, one_mul]
end StrictNonexpansive

section WeakClosedGraph
variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]

section MonoidTarget
variable [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F]
/-- A set-valued operator $A : E \to \mathcal{P}(F)$ has a *weakly sequentially closed graph* if
$u_n \in A(x_n)$, $x_n \rightharpoonup x_0$, and $u_n \rightharpoonup u_0$ weakly imply
$u_0 \in A(x_0)$. -/
def HasWeaklySeqClosedGraph (A : E → Set F) : Prop :=
  ∀ (x : ℕ → E) (u : ℕ → F) (x₀ : E) (u₀ : F), (∀ n, u n ∈ A (x n)) →
    Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E x₀)) →
    Tendsto (fun n ↦ toWeakSpace ℝ F (u n)) atTop (𝓝 (toWeakSpace ℝ F u₀)) → u₀ ∈ A x₀

theorem hasWeaklySeqClosedGraph_def (A : E → Set F) :
    HasWeaklySeqClosedGraph A = (∀ (x : ℕ → E) (u : ℕ → F) (x₀ : E) (u₀ : F),
      (∀ n, u n ∈ A (x n)) →
      Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E x₀)) →
      Tendsto (fun n ↦ toWeakSpace ℝ F (u n)) atTop (𝓝 (toWeakSpace ℝ F u₀)) → u₀ ∈ A x₀) := rfl

@[simp, grind =] theorem hasWeaklySeqClosedGraph_iff {A : E → Set F} :
    HasWeaklySeqClosedGraph A ↔ ∀ (x : ℕ → E) (u : ℕ → F) (x₀ : E) (u₀ : F),
      (∀ n, u n ∈ A (x n)) →
      Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E x₀)) →
      Tendsto (fun n ↦ toWeakSpace ℝ F (u n)) atTop (𝓝 (toWeakSpace ℝ F u₀)) → u₀ ∈ A x₀ := Iff.rfl

theorem hasWeaklySeqClosedGraph_opInv_iff {A : E → Set F} :
    HasWeaklySeqClosedGraph (opInv A) ↔ HasWeaklySeqClosedGraph A :=
  ⟨fun h x u x₀ u₀ hm hx hu ↦ h u x u₀ x₀ hm hu hx,
    fun h u x u₀ x₀ hm hu hx ↦ h x u x₀ u₀ hm hx hu⟩
end MonoidTarget

/-- For nonzero $c \in \mathbb{R}$, `opSmul c A` has a weakly sequentially closed graph iff `A`
does. -/
theorem hasWeaklySeqClosedGraph_opSmul_iff [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {c : ℝ} (hc : c ≠ 0) {A : E → Set F} :
    HasWeaklySeqClosedGraph (opSmul c A) ↔ HasWeaklySeqClosedGraph A := by
  have hsmul : ∀ (a : ℝ) {u : ℕ → F} {u₀ : F},
      Tendsto (fun n ↦ toWeakSpace ℝ F (u n)) atTop (𝓝 (toWeakSpace ℝ F u₀)) →
      Tendsto (fun n ↦ toWeakSpace ℝ F (a • u n)) atTop (𝓝 (toWeakSpace ℝ F (a • u₀))) :=
    fun a _ _ hu ↦ (isWeakSeqContinuous_id.const_smul a) _ _ hu
  constructor
  · intro h x u x₀ u₀ hmem hx hu
    obtain ⟨_, hv, heq⟩ := mem_opSmul_iff.mp <| h x (fun n ↦ c • u n) x₀ (c • u₀)
      (fun n ↦ ⟨u n, hmem n, rfl⟩) hx (hsmul c hu)
    exact (smul_right_injective F hc heq) ▸ hv
  · intro h x u x₀ u₀ hmem hx hu
    refine mem_opSmul_iff.mpr ⟨c⁻¹ • u₀, h x (fun n ↦ c⁻¹ • u n) x₀ (c⁻¹ • u₀) (fun n ↦ ?_) hx
      (hsmul c⁻¹ hu), smul_inv_smul₀ hc u₀⟩
    obtain ⟨_, hv, heq⟩ := mem_opSmul_iff.mp (hmem n); rwa [← heq, inv_smul_smul₀ hc]
end WeakClosedGraph

/-- Every sequentially weakly continuous map lifts to an operator with weakly sequentially closed
graph on a real inner product space. -/
theorem hasWeaklySeqClosedGraph_ofFun_of_isWeakSeqContinuous {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : H → H} (hT : IsWeakSeqContinuous T) :
    HasWeaklySeqClosedGraph (ofFun T) := fun x u x₀ u₀ hmem hx hu ↦ by
  rw [mem_ofFun_iff]; refine ext_inner_left ℝ fun w ↦ ?_
  have h1 := tendsto_inner_of_tendsto_toWeakSpace hu w
  simp_rw [fun n ↦ mem_ofFun_iff.mp (hmem n)] at h1
  exact tendsto_nhds_unique h1 (tendsto_inner_of_tendsto_toWeakSpace (hT x x₀ hx) w)

section InnerProductPredicates
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A map $T : H \to H$ is *strictly firmly nonexpansive* if
$T(x) \ne T(y) \implies \|T(x) - T(y)\|^2 < \langle x - y, T(x) - T(y) \rangle$. -/
def IsStrictlyFirmlyNonexpansive (T : H → H) : Prop :=
  ∀ x y : H, T x ≠ T y → ‖T x - T y‖ ^ 2 < ⟪x - y, T x - T y⟫_ℝ

theorem isStrictlyFirmlyNonexpansive_def (T : H → H) :
    IsStrictlyFirmlyNonexpansive T =
      ∀ x y : H, T x ≠ T y → ‖T x - T y‖ ^ 2 < ⟪x - y, T x - T y⟫_ℝ := rfl

@[simp, grind =] theorem isStrictlyFirmlyNonexpansive_iff {T : H → H} :
    IsStrictlyFirmlyNonexpansive T ↔
      ∀ x y : H, T x ≠ T y → ‖T x - T y‖ ^ 2 < ⟪x - y, T x - T y⟫_ℝ := Iff.rfl

/-- Every strictly firmly nonexpansive map is firmly nonexpansive. -/
theorem IsStrictlyFirmlyNonexpansive.isFirmlyNonexpansive {T : H → H}
    (hT : IsStrictlyFirmlyNonexpansive T) : IsFirmlyNonexpansive T := by
  rw [isFirmlyNonexpansive_iff_isCocoercive_one, isCocoercive_iff]
  intro x y; rw [one_mul, real_inner_comm]
  rcases eq_or_ne (T x) (T y) with heq | hne <;> [simp [heq]; exact (hT x y hne).le]

/-- Dominance of strict firm nonexpansiveness under strictly positive convex combinations. -/
theorem isStrictlyFirmlyNonexpansive_sum_smul_of_exists {ι : Type*} {s : Finset ι} {w : ι → ℝ}
    (hw_pos : ∀ i ∈ s, 0 < w i) (hw_sum : ∑ i ∈ s, w i = 1) {T : ι → H → H}
    (hT : ∀ i ∈ s, IsFirmlyNonexpansive (T i)) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hstrict : IsStrictlyFirmlyNonexpansive (T i₀)) :
    IsStrictlyFirmlyNonexpansive (fun x ↦ ∑ i ∈ s, w i • T i x) := fun x y hne ↦ by
  have hfirm := isFirmlyNonexpansive_sum_smul (fun i hi ↦ (hw_pos i hi).le) hw_sum hT
  have hle : ‖(∑ i ∈ s, w i • T i x) - (∑ i ∈ s, w i • T i y)‖ ^ 2 ≤
      ⟪x - y, (∑ i ∈ s, w i • T i x) - (∑ i ∈ s, w i • T i y)⟫_ℝ := by
    rw [real_inner_comm]
    simpa using (isCocoercive_iff.mp (isFirmlyNonexpansive_iff_isCocoercive_one.mp hfirm)) x y
  refine lt_of_le_of_ne hle fun heq ↦ hne ?_
  have hi := sub_eq_sum_smul_sub_of_norm_sq_eq_inner hw_pos hw_sum hT heq i₀ hi₀
  by_contra hxy_ne
  have hne0 : T i₀ x ≠ T i₀ y := fun h ↦ by
    rw [h, sub_self] at hi; exact hxy_ne (sub_eq_zero.mp hi.symm)
  exact lt_irrefl _ (heq ▸ (hi ▸ hstrict x y hne0))

/-- A set-valued operator $A : H \to \mathcal{P}(H)$ is *strictly monotone* if
$0 < \langle x - y, u - v \rangle$ whenever $u \in A(x)$, $v \in A(y)$, and $x \ne y$. -/
def IsSetStrictlyMonotone (A : H → Set H) : Prop :=
  ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → x ≠ y → 0 < ⟪x - y, u - v⟫_ℝ

theorem isSetStrictlyMonotone_def (A : H → Set H) :
    IsSetStrictlyMonotone A =
      ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → x ≠ y → 0 < ⟪x - y, u - v⟫_ℝ := rfl

@[simp, grind =] theorem isSetStrictlyMonotone_iff {A : H → Set H} :
    IsSetStrictlyMonotone A ↔
      ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → x ≠ y → 0 < ⟪x - y, u - v⟫_ℝ := Iff.rfl

/-- Every strictly monotone set-valued operator is monotone. -/
theorem IsSetStrictlyMonotone.isSetMonotone {A : H → Set H} (hA : IsSetStrictlyMonotone A) :
    IsSetMonotone A := fun x y _ _ hu hv ↦ by
  rcases eq_or_ne x y with rfl | hne <;> [simp; exact (hA hu hv hne).le]

/-- Every $\mu$-strongly monotone operator with $\mu > 0$ is strictly monotone. -/
theorem IsSetStronglyMonotone.isSetStrictlyMonotone {μ : ℝ} {A : H → Set H}
    (hA : IsSetStronglyMonotone μ A) (hμ : 0 < μ) : IsSetStrictlyMonotone A :=
  fun _ _ _ _ hu hv hne ↦
    lt_of_lt_of_le (mul_pos hμ (sq_pos_of_pos (norm_sub_pos_iff.mpr hne))) (hA hu hv)

/-- Every strictly monotone set-valued operator is disjointly injective. -/
theorem IsSetStrictlyMonotone.isDisjointlyInjective {A : H → Set H}
    (hA : IsSetStrictlyMonotone A) : IsDisjointlyInjective A := by
  rw [isDisjointlyInjective_iff]; intro x y u hx hy; by_contra hne
  simpa using hA hx hy hne

/-- For positive $c \in \mathbb{R}$, `opSmul c A` is strictly monotone iff `A` is. -/
theorem isSetStrictlyMonotone_opSmul_iff {c : ℝ} (hc : 0 < c) {A : H → Set H} :
    IsSetStrictlyMonotone (opSmul c A) ↔ IsSetStrictlyMonotone A := by
  simp only [isSetStrictlyMonotone_iff, mem_opSmul_iff]
  refine ⟨fun h _ _ _ _ hu hv hne ↦ ?_, fun h _ _ _ _ ⟨_, hu, h1⟩ ⟨_, hv, h2⟩ hne ↦ ?_⟩
  · have hlt := h ⟨_, hu, rfl⟩ ⟨_, hv, rfl⟩ hne
    rw [← smul_sub, real_inner_smul_right] at hlt; exact pos_of_mul_pos_right hlt hc.le
  · rw [← h1, ← h2, ← smul_sub, real_inner_smul_right]; exact mul_pos hc (h hu hv hne)
end InnerProductPredicates

/-- For a firmly nonexpansive operator $T : H \to H$ on a normed additive commutative group, strict
nonexpansiveness of $T$ is equivalent to injectivity of $\mathrm{Id} - T$. -/
theorem _root_.IsFirmlyNonexpansive.isStrictlyNonexpansive_iff_injective_sub {H : Type*}
    [NormedAddCommGroup H] {T : H → H} (hT : IsFirmlyNonexpansive T) :
    IsStrictlyNonexpansive T ↔ Function.Injective (fun x ↦ x - T x) := by
  constructor
  · intro hstrict x y hsub; dsimp only at hsub; by_contra hne
    have hTeq : T x - T y = x - y := by
      rw [show T x - T y = (x - (x - T x)) - (y - (y - T y)) by abel, hsub]; abel
    exact lt_irrefl _ (hTeq ▸ hstrict hne)
  · intro hinj x y hne
    have hpos : 0 < ‖(x - T x) - (y - T y)‖ ^ 2 :=
      sq_pos_of_pos (norm_sub_pos_iff.mpr fun h ↦ hne (hinj h))
    have hfirm := (isFirmlyNonexpansive_iff.mp hT) x y
    nlinarith [norm_nonneg (T x - T y), norm_nonneg (x - y)]

section ResolventCharacterizations
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A maximally monotone operator $A$ is at most single-valued iff its resolvent $J_{\gamma A}$
($\gamma > 0$) is injective. -/
theorem IsMaximalMonotone.isAtMostSingleValued_iff_injective_resolvent {A : H → Set H}
    (hA : IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) :
    IsAtMostSingleValued A ↔ Function.Injective (resolvent A γ) := by
  refine ⟨fun hsingle x y hxy ↦ ?_, fun hinj x u hu v hv ↦ ?_⟩
  · have hx := hA.sub_resolvent_mem hγ x; rw [hxy] at hx
    exact sub_left_inj.mp (smul_right_injective H (inv_ne_zero hγ.ne')
      (hsingle (resolvent A γ y) hx (hA.sub_resolvent_mem hγ y)))
  · have hx : x = resolvent A γ (x + γ • u) := (hA.eq_resolvent_iff hγ).mpr ⟨u, hu, rfl⟩
    have hy : x = resolvent A γ (x + γ • v) := (hA.eq_resolvent_iff hγ).mpr ⟨v, hv, rfl⟩
    exact smul_right_injective H hγ.ne' (add_left_cancel (hinj (hx.symm.trans hy)))

/-- A maximally monotone operator $A$ is strictly monotone iff its resolvent $J_{\gamma A}$
($\gamma > 0$) is strictly firmly nonexpansive. -/
theorem IsMaximalMonotone.isSetStrictlyMonotone_iff_isStrictlyFirmlyNonexpansive_resolvent
    {A : H → Set H} (hA : IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) :
    IsSetStrictlyMonotone A ↔ IsStrictlyFirmlyNonexpansive (resolvent A γ) := by
  refine ⟨fun hstrict x y hne ↦ ?_, fun hstrict x y u v hu hv hne ↦ ?_⟩
  · have hlt := hstrict (hA.sub_resolvent_mem hγ x) (hA.sub_resolvent_mem hγ y) hne
    have hrew : γ⁻¹ • (x - resolvent A γ x) - γ⁻¹ • (y - resolvent A γ y) =
        γ⁻¹ • ((x - y) - (resolvent A γ x - resolvent A γ y)) := by rw [← smul_sub]; congr 1; abel
    rw [hrew, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_comm (x - y)] at hlt
    linarith [pos_of_mul_pos_right hlt (inv_nonneg.mpr hγ.le)]
  · have hx : x = resolvent A γ (x + γ • u) := (hA.eq_resolvent_iff hγ).mpr ⟨u, hu, rfl⟩
    have hy : y = resolvent A γ (y + γ • v) := (hA.eq_resolvent_iff hγ).mpr ⟨v, hv, rfl⟩
    have hlt := hstrict (x + γ • u) (y + γ • v) (by rw [← hx, ← hy]; exact hne)
    rw [← hx, ← hy, show (x + γ • u) - (y + γ • v) = (x - y) + γ • (u - v) by rw [smul_sub]; abel,
      inner_add_left, real_inner_self_eq_norm_sq, real_inner_smul_left,
      real_inner_comm (x - y)] at hlt
    exact pos_of_mul_pos_right (by linarith) hγ.le

/-- A maximally monotone operator $A$ is disjointly injective iff $\mathrm{Id} - J_{\gamma A}$
($\gamma > 0$) is injective. -/
theorem IsMaximalMonotone.isDisjointlyInjective_iff_injective_sub_resolvent {A : H → Set H}
    (hA : IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) :
    IsDisjointlyInjective A ↔ Function.Injective (fun x ↦ x - resolvent A γ x) := by
  rw [isDisjointlyInjective_iff]
  refine ⟨fun hdisj x y hsub ↦ ?_, fun hinj x y u hx hy ↦ ?_⟩
  · dsimp only at hsub; have hx := hA.sub_resolvent_mem hγ x; rw [hsub] at hx
    have hp := hdisj hx (hA.sub_resolvent_mem hγ y)
    rw [← sub_add_cancel x (resolvent A γ x), hsub, hp, sub_add_cancel]
  · have hrx : resolvent A γ (x + γ • u) = x := ((hA.eq_resolvent_iff hγ).mpr ⟨u, hx, rfl⟩).symm
    have hry : resolvent A γ (y + γ • u) = y := ((hA.eq_resolvent_iff hγ).mpr ⟨u, hy, rfl⟩).symm
    exact add_right_cancel <| hinj <| by
      change (x + γ • u) - resolvent A γ (x + γ • u) = (y + γ • u) - resolvent A γ (y + γ • u)
      rw [hrx, hry, add_sub_cancel_left, add_sub_cancel_left]

/-- A maximally monotone operator $A$ is disjointly injective iff $J_{\gamma A}$ ($\gamma > 0$) is
strictly nonexpansive. -/
theorem IsMaximalMonotone.isDisjointlyInjective_iff_isStrictlyNonexpansive_resolvent
    {A : H → Set H} (hA : IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) :
    IsDisjointlyInjective A ↔ IsStrictlyNonexpansive (resolvent A γ) :=
  (hA.isDisjointlyInjective_iff_injective_sub_resolvent hγ).trans
    (hA.isFirmlyNonexpansive_resolvent hγ).isStrictlyNonexpansive_iff_injective_sub.symm

/-- Three-way equivalence for disjoint injectivity of a maximally monotone operator $A$
($\gamma > 0$). -/
theorem IsMaximalMonotone.tfae_isDisjointlyInjective_resolvent {A : H → Set H}
    (hA : IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) :
    List.TFAE [IsDisjointlyInjective A, Function.Injective (fun x ↦ x - resolvent A γ x),
      IsStrictlyNonexpansive (resolvent A γ)] := by
  refine List.tfae_of_forall (b := IsDisjointlyInjective A) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Iff.rfl
  · exact (hA.isDisjointlyInjective_iff_injective_sub_resolvent hγ).symm
  · exact (hA.isDisjointlyInjective_iff_isStrictlyNonexpansive_resolvent hγ).symm

/-- A maximally monotone operator $A$ on a real Hilbert space has a weakly sequentially closed graph
iff its resolvent $J_{\gamma A}$ ($\gamma > 0$) is sequentially weakly continuous. -/
theorem IsMaximalMonotone.hasWeaklySeqClosedGraph_iff_isWeakSeqContinuous_resolvent
    {A : H → Set H} (hA : IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) :
    HasWeaklySeqClosedGraph A ↔ IsWeakSeqContinuous (resolvent A γ) := by
  constructor
  · intro hclosed x x₀ hx
    have hlip := (hA.isFirmlyNonexpansive_resolvent hγ).lipschitzWith_one
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hx.isBounded_range_of_toWeakSpace
    have hbd_res : Bornology.IsBounded (Set.range (fun n ↦ resolvent A γ (x n))) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨‖resolvent A γ (x 0)‖ + max 0 C + ‖x 0‖, ?_⟩
      rintro _ ⟨n, rfl⟩
      have hd : ‖resolvent A γ (x n) - resolvent A γ (x 0)‖ ≤ ‖x n - x 0‖ := by
        simpa [dist_eq_norm] using hlip.dist_le_mul (x n) (x 0)
      have hxn : ‖x n‖ ≤ max 0 C := (hC (x n) (Set.mem_range_self n)).trans (le_max_right 0 C)
      linarith [norm_le_norm_sub_add (resolvent A γ (x n)) (resolvent A γ (x 0)),
        norm_sub_le (x n) (x 0)]
    refine tendsto_toWeakSpace_of_isBounded_of_subseq_eq hbd_res fun φ hφ z hz ↦ ?_
    have hu_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (γ⁻¹ • (x (φ k) - resolvent A γ (x (φ k)))))
        atTop (𝓝 (toWeakSpace ℝ H (γ⁻¹ • (x₀ - z)))) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]; intro f
      simpa only [map_smul, map_sub, smul_eq_mul] using
        ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (hx.comp hφ.tendsto_atTop) f).sub
          (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hz f)).const_mul γ⁻¹
    exact (hA.eq_resolvent_iff_mem hγ).mpr <| hclosed (fun k ↦ resolvent A γ (x (φ k)))
      (fun k ↦ γ⁻¹ • (x (φ k) - resolvent A γ (x (φ k)))) z (γ⁻¹ • (x₀ - z))
      (fun k ↦ hA.sub_resolvent_mem hγ (x (φ k))) hz hu_weak
  · intro hcont x u x₀ u₀ hmem hx hu
    have hy_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (x n + γ • u n)) atTop
        (𝓝 (toWeakSpace ℝ H (x₀ + γ • u₀))) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]; intro f
      simpa only [map_add, map_smul, smul_eq_mul] using
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx f).add
          ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu f).const_mul γ)
    have hlim_res := hcont (fun n ↦ x n + γ • u n) (x₀ + γ • u₀) hy_weak
    simp_rw [fun n ↦ ((hA.eq_resolvent_iff hγ).mpr ⟨u n, hmem n, rfl⟩).symm] at hlim_res
    have hx₀_eq : x₀ = resolvent A γ (x₀ + γ • u₀) := ext_inner_left ℝ fun w ↦
      tendsto_nhds_unique (tendsto_inner_of_tendsto_toWeakSpace hx w)
        (tendsto_inner_of_tendsto_toWeakSpace hlim_res w)
    simpa [add_sub_cancel_left, inv_smul_smul₀ hγ.ne'] using (hA.eq_resolvent_iff_mem hγ).mp hx₀_eq
end ResolventCharacterizations

/-! ### Rockafellar's Subdifferential Maximal Monotonicity Bridge -/

section SubdifferentialBridge
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {φ : H → EReal} (hφ : VariationalAnalysis.IsProperPotential φ)
  (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous φ)
include hφ hconv hlsc

/-- **Rockafellar's theorem**: the convex subdifferential `TauCeti.subdifferential (innerₗ H) φ` of
a proper, epigraph-convex, lower-semicontinuous potential $\varphi : H \to \overline{\mathbb{R}}$
on a real Hilbert space is maximally monotone. -/
theorem isMaximalMonotone_subdifferential :
    IsMaximalMonotone (TauCeti.subdifferential (innerₗ H) φ) :=
  (isSetMonotone_subdifferential φ).isMaximalMonotone_of_surjective_id_add fun y ↦
    ⟨VariationalAnalysis.proximalOp φ 1 y, by
      simpa using VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential
        hφ hconv hlsc zero_lt_one y⟩

/-- For proper, epigraph-convex, lower-semicontinuous $\varphi$ and $\tau > 0$, the resolvent of
$\partial \varphi$ equals `VariationalAnalysis.proximalOp φ τ`. -/
theorem resolvent_subdifferential_eq_proximalOp {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    resolvent (TauCeti.subdifferential (innerₗ H) φ) (τ : ℝ) x =
      VariationalAnalysis.proximalOp φ τ x := by
  symm
  rw [(isMaximalMonotone_subdifferential hφ hconv hlsc).eq_resolvent_iff_mem (NNReal.coe_pos.2 hτ)]
  exact VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential hφ hconv hlsc hτ x

/-- Real-parameter form of `resolvent_subdifferential_eq_proximalOp` for $\gamma > 0$. -/
theorem resolvent_subdifferential_eq_proximalOp_of_pos {γ : ℝ} (hγ : 0 < γ) (x : H) :
    resolvent (TauCeti.subdifferential (innerₗ H) φ) γ x =
      VariationalAnalysis.proximalOp φ ⟨γ, hγ.le⟩ x :=
  resolvent_subdifferential_eq_proximalOp hφ hconv hlsc (show (0 : ℝ≥0) < ⟨γ, hγ.le⟩ from hγ) x

/-- Set-valued resolvent of $\partial \varphi$ equals `{VariationalAnalysis.proximalOp φ τ x}`. -/
theorem setResolvent_subdifferential_eq_singleton_proximalOp {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    setResolvent (TauCeti.subdifferential (innerₗ H) φ) (τ : ℝ) x =
      {VariationalAnalysis.proximalOp φ τ x} := by
  rw [(isMaximalMonotone_subdifferential hφ hconv hlsc).setResolvent_eq_singleton_resolvent
    (NNReal.coe_pos.2 hτ) x, resolvent_subdifferential_eq_proximalOp hφ hconv hlsc hτ x]
end SubdifferentialBridge

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses
/-- `ofFun id` is disjointly injective on any type. -/
theorem isDisjointlyInjective_ofFun_id {α : Type*} :
    IsDisjointlyInjective (ofFun (id : α → α)) := by
  rw [isDisjointlyInjective_iff]; intro _ _ _ hx hy
  rw [mem_ofFun_iff, id_eq] at hx hy; exact hx.symm.trans hy

/-- On any nontrivial zero-pointed type, `ofFun 0` is not disjointly injective. -/
theorem not_isDisjointlyInjective_zero {α : Type*} [Zero α] [Nontrivial α] :
    ¬ IsDisjointlyInjective (ofFun (0 : α → α)) := by
  rw [isDisjointlyInjective_iff]; intro h; obtain ⟨v, hv⟩ := exists_ne (0 : α)
  exact hv (h (x := v) (y := 0) (u := 0) rfl rfl)

/-- On any nontrivial zero-pointed type, `opInv (ofFun 0)` is not at most single-valued. -/
theorem not_isAtMostSingleValued_opInv_zero {α : Type*} [Zero α] [Nontrivial α] :
    ¬ IsAtMostSingleValued (opInv (ofFun (0 : α → α))) := by
  rw [← isDisjointlyInjective_def]; exact not_isDisjointlyInjective_zero

/-- On any nontrivial seminormed group, `id` is not strictly nonexpansive. -/
theorem not_isStrictlyNonexpansive_id {H : Type*} [SeminormedAddCommGroup H] [Nontrivial H] :
    ¬ IsStrictlyNonexpansive (id : H → H) := fun h ↦
  let ⟨_, hv⟩ := exists_ne (0 : H); lt_irrefl _ (h hv)

section InnerProductWitnesses
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- `ofFun id` is strictly monotone on any real inner product space. -/
theorem isSetStrictlyMonotone_ofFun_id : IsSetStrictlyMonotone (ofFun (id : H → H)) :=
  isSetStronglyMonotone_ofFun_id.isSetStrictlyMonotone zero_lt_one

/-- On any nontrivial real inner product space, `ofFun 0` is not strictly monotone. -/
theorem not_isSetStrictlyMonotone_zero [Nontrivial H] :
    ¬ IsSetStrictlyMonotone (ofFun (0 : H → H)) := fun h ↦ by
  obtain ⟨v, hv⟩ := exists_ne (0 : H); simpa using h (x := v) (y := 0) rfl rfl hv

/-- The half-contraction `fun x ↦ (1 / 2 : ℝ) • x` is strictly firmly nonexpansive. -/
theorem isStrictlyFirmlyNonexpansive_half_smul :
    IsStrictlyFirmlyNonexpansive (fun x : H ↦ (1 / 2 : ℝ) • x) := fun x y hne ↦ by
  have hpos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr fun h ↦ hne (by rw [h]))
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow,
    real_inner_smul_right, real_inner_self_eq_norm_sq]; linarith

/-- On any nontrivial real inner product space, `id` is not strictly firmly nonexpansive. -/
theorem not_isStrictlyFirmlyNonexpansive_id [Nontrivial H] :
    ¬ IsStrictlyFirmlyNonexpansive (id : H → H) := fun h ↦ by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  simpa [real_inner_self_eq_norm_sq] using h v 0 hv

/-- The half-contraction `fun x ↦ (1 / 2 : ℝ) • x` is strictly nonexpansive. -/
theorem isStrictlyNonexpansive_half_smul :
    IsStrictlyNonexpansive (fun x : H ↦ (1 / 2 : ℝ) • x) := fun x y hne ↦ by
  have hpos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hne
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith

/-- `ofFun id` has a weakly sequentially closed graph. -/
theorem hasWeaklySeqClosedGraph_ofFun_id : HasWeaklySeqClosedGraph (ofFun (id : H → H)) :=
  hasWeaklySeqClosedGraph_ofFun_of_isWeakSeqContinuous isWeakSeqContinuous_id
end InnerProductWitnesses

/-- Nontrivial sharpness witness for `IsAtMostSingleValued` within maximally monotone operators. -/
theorem exists_nontrivial_isMaximalMonotone_and_isAtMostSingleValued_witness (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    (∃ A : H → Set H, (graph A).Nonempty ∧ IsMaximalMonotone A ∧ IsAtMostSingleValued A) ∧
      (∃ B : H → Set H, (graph B).Nonempty ∧ IsMaximalMonotone B ∧ ¬ IsAtMostSingleValued B) :=
  ⟨⟨ofFun id, ⟨(0, 0), rfl⟩, isMaximalMonotone_ofFun_id, isAtMostSingleValued_ofFun id⟩,
    ⟨opInv (ofFun 0), ⟨(0, 0), rfl⟩, isMaximalMonotone_zero.opInv,
      not_isAtMostSingleValued_opInv_zero⟩⟩

/-- Nontrivial witnesses for `IsSetStrictlyMonotone` within maximally monotone operators. -/
theorem exists_nontrivial_isSetStrictlyMonotone_witness (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    (∃ A : H → Set H, (graph A).Nonempty ∧ IsMaximalMonotone A ∧ IsSetStrictlyMonotone A) ∧
      (∃ B : H → Set H, (graph B).Nonempty ∧ IsMaximalMonotone B ∧ ¬ IsSetStrictlyMonotone B) :=
  ⟨⟨ofFun id, ⟨(0, 0), rfl⟩, isMaximalMonotone_ofFun_id, isSetStrictlyMonotone_ofFun_id⟩,
    ⟨ofFun 0, ⟨(0, 0), rfl⟩, isMaximalMonotone_zero, not_isSetStrictlyMonotone_zero⟩⟩

/-- Nontrivial witnesses for `IsDisjointlyInjective` within maximally monotone operators. -/
theorem exists_nontrivial_isDisjointlyInjective_witness (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    (∃ A : H → Set H, (graph A).Nonempty ∧ IsMaximalMonotone A ∧ IsDisjointlyInjective A) ∧
      (∃ B : H → Set H, (graph B).Nonempty ∧ IsMaximalMonotone B ∧ ¬ IsDisjointlyInjective B) :=
  ⟨⟨ofFun id, ⟨(0, 0), rfl⟩, isMaximalMonotone_ofFun_id, isDisjointlyInjective_ofFun_id⟩,
    ⟨ofFun 0, ⟨(0, 0), rfl⟩, isMaximalMonotone_zero, not_isDisjointlyInjective_zero⟩⟩

/-- Nontrivial witnesses for `IsStrictlyFirmlyNonexpansive` and `IsStrictlyNonexpansive`. -/
theorem exists_nontrivial_strict_firm_and_nonexpansive_witness (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    (∃ T : H → H, IsFirmlyNonexpansive T ∧ IsStrictlyFirmlyNonexpansive T ∧
        IsStrictlyNonexpansive T) ∧
      (∃ S : H → H, IsFirmlyNonexpansive S ∧ ¬ IsStrictlyFirmlyNonexpansive S ∧
        ¬ IsStrictlyNonexpansive S) :=
  ⟨⟨fun x ↦ (1 / 2 : ℝ) • x, isFirmlyNonexpansive_half_smul_id,
      isStrictlyFirmlyNonexpansive_half_smul, isStrictlyNonexpansive_half_smul⟩,
    ⟨id, isFirmlyNonexpansive_iff.mpr fun _ _ ↦ by simp,
      not_isStrictlyFirmlyNonexpansive_id, not_isStrictlyNonexpansive_id⟩⟩

/-- Nontrivial witnesses for `HasWeaklySeqClosedGraph` within monotone operators. -/
theorem exists_nontrivial_hasWeaklySeqClosedGraph_witness (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    (∃ A : H → Set H, (graph A).Nonempty ∧ IsMaximalMonotone A ∧ HasWeaklySeqClosedGraph A) ∧
      (∃ B : H → Set H, (graph B).Nonempty ∧ IsSetMonotone B ∧ ¬ HasWeaklySeqClosedGraph B) := by
  classical
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨⟨ofFun id, ⟨(0, 0), rfl⟩, isMaximalMonotone_ofFun_id, hasWeaklySeqClosedGraph_ofFun_id⟩,
    ⟨fun x ↦ if x = 0 then (∅ : Set H) else {0}, ⟨(v, 0), by simp [hv]⟩, ?_, fun hclosed ↦ ?_⟩⟩
  · intro x y _ _ _ _; by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp_all
  · let seq : ℕ → H := fun n ↦ (1 / ((n : ℝ) + 1)) • v
    have hnorm : Tendsto seq atTop (𝓝 (0 : H)) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • v) atTop (𝓝 (0 : H)) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v
      exact h0.congr fun n ↦ by simp [seq, one_div]
    have hweak := ((toWeakSpaceCLM ℝ H).continuous.tendsto 0).comp hnorm
    have hmem : ∀ n : ℕ, (0 : H) ∈ (if seq n = 0 then (∅ : Set H) else {0}) := fun n ↦ by
      have hne : seq n ≠ 0 := smul_ne_zero (Nat.one_div_pos_of_nat (n := n)).ne' hv
      simp [hne]
    simpa using hclosed seq (fun _ ↦ 0) 0 0 hmem hweak tendsto_const_nhds
end Witnesses

end MonotoneOperator
