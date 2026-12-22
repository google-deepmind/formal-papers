module

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke

import PaperLib.Topology.FixedPoint.KyFanEquilibrium
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Maximal Monotone Set-Valued Operators, Minty's Theorem, and Resolvents

Set-valued monotone and maximally monotone operators `A : H → Set H` on real inner product and
Hilbert spaces: algebraic operations (`graph`, `zeroSet`, `ofFun`, `opAdd`, `opSmul`, `opInv`,
`opSum`, `prodOp`), monotonicity and maximal monotonicity (including continuous monotone maps,
convex subdifferentials, and convex normal cones), an unconditional proof in Lean with standard
axioms of Minty's
surjectivity theorem and monotone continuous linear perturbations via KKM and weak compactness,
the resolvent API (firm nonexpansiveness, fixed points = zero set, nearest-point projection),
weak-strong demiclosedness, and nontrivial separation witnesses.

## Main declarations

- `MonotoneOperator.graph`, `MonotoneOperator.zeroSet`, `MonotoneOperator.ofFun`,
  `MonotoneOperator.opAdd`, `MonotoneOperator.opSmul`, `MonotoneOperator.opInv`,
  `MonotoneOperator.opSum`, `MonotoneOperator.prodOp`
- `MonotoneOperator.IsSetMonotone`, `MonotoneOperator.IsMaximalMonotone`,
  `MonotoneOperator.IsMaximalMonotone.graph_nonempty`, `MonotoneOperator.IsMaximalMonotone.opInv`,
  `MonotoneOperator.IsMaximalMonotone.opSmul`, `MonotoneOperator.IsMaximalMonotone.prodOp`,
  `MonotoneOperator.isMaximalMonotone_ofFun_of_continuous`,
  `MonotoneOperator.isMaximalMonotone_zero`,
  `MonotoneOperator.isMaximalMonotone_ofFun_of_isCocoercive`,
  `MonotoneOperator.isMaximalMonotone_ofFun_continuousLinearMap`,
  `MonotoneOperator.isSetMonotone_subdifferential`,
  `MonotoneOperator.isSetMonotone_convexNormalCone`,
  `MonotoneOperator.isMaximalMonotone_convexNormalCone`
- `MonotoneOperator.IsSetMonotone.isMaximalMonotone_of_surjective_id_add`,
  `MonotoneOperator.IsMaximalMonotone.exists_sub_sub_mem_of_continuousLinearMap`,
  `MonotoneOperator.IsMaximalMonotone.surjective_id_add`,
  `MonotoneOperator.isMaximalMonotone_iff_surjective_id_add`,
  `MonotoneOperator.IsMaximalMonotone.existsUnique_resolvent_eq`,
  `MonotoneOperator.IsMaximalMonotone.add_continuousLinearMap`
- `MonotoneOperator.resolvent`, `MonotoneOperator.resolvent_eq_zero_of_not_exists`,
  `MonotoneOperator.IsMaximalMonotone.resolvent_spec`,
  `MonotoneOperator.IsMaximalMonotone.sub_resolvent_mem`,
  `MonotoneOperator.IsMaximalMonotone.eq_resolvent_iff`,
  `MonotoneOperator.IsMaximalMonotone.eq_resolvent_iff_mem`,
  `MonotoneOperator.IsMaximalMonotone.isFirmlyNonexpansive_resolvent`,
  `MonotoneOperator.IsMaximalMonotone.isFixedPt_resolvent_iff`,
  `MonotoneOperator.IsMaximalMonotone.fixedPoints_resolvent`,
  `MonotoneOperator.resolvent_convexNormalCone_eq_nearestPointProj`
- `MonotoneOperator.IsMaximalMonotone.mem_of_tendsto_toWeakSpace_of_tendsto`,
  `MonotoneOperator.IsMaximalMonotone.mem_of_tendsto_of_tendsto_toWeakSpace`

## References

* Dmitry Kramkov, Yan Xu, *An optimal transport problem with backward martingale constraints
  motivated by insider trading*, arXiv:1906.03309 (2019) (source licensed under CC0 1.0).
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal

namespace MonotoneOperator

/-! ### Set-Valued Operator Algebra -/

section OperatorAlgebra

variable {ι α β H : Type*}

/-- The graph $\mathrm{gra}(A) = \{(x, u) \mid u \in A(x)\}$ of a set-valued operator $A$. -/
def graph (A : α → Set β) : Set (α × β) := {p | p.2 ∈ A p.1}

/-- Definitional unfolding of `MonotoneOperator.graph`. -/
theorem graph_def (A : α → Set β) : graph A = {p | p.2 ∈ A p.1} := rfl

/-- Membership characterization for `MonotoneOperator.graph`. -/
@[simp, grind =] theorem mem_graph_iff {A : α → Set β} {p : α × β} :
    p ∈ graph A ↔ p.2 ∈ A p.1 := Iff.rfl

/-- The zero set $\mathrm{zer}(A) = \{x \mid 0 \in A(x)\}$ of $A$. -/
def zeroSet [Zero β] (A : α → Set β) : Set α := {x | (0 : β) ∈ A x}

/-- Definitional unfolding of `MonotoneOperator.zeroSet`. -/
theorem zeroSet_def [Zero β] (A : α → Set β) : zeroSet A = {x | (0 : β) ∈ A x} := rfl

/-- Membership characterization for `MonotoneOperator.zeroSet`. -/
@[simp, grind =] theorem mem_zeroSet_iff [Zero β] {A : α → Set β} {x : α} :
    x ∈ zeroSet A ↔ (0 : β) ∈ A x := Iff.rfl

/-- Lift of a single-valued operator $B : \alpha \to \beta$ to $x \mapsto \{B(x)\}$. -/
def ofFun (B : α → β) (x : α) : Set β := {B x}

/-- Definitional unfolding of `MonotoneOperator.ofFun`. -/
theorem ofFun_def (B : α → β) (x : α) : ofFun B x = {B x} := rfl

/-- Membership characterization for `MonotoneOperator.ofFun`. -/
@[simp, grind =] theorem mem_ofFun_iff {B : α → β} {x : α} {u : β} :
    u ∈ ofFun B x ↔ u = B x := Iff.rfl

/-- The zero set of `ofFun B` is `{x | B x = 0}`. -/
@[simp] theorem zeroSet_ofFun [Zero β] (B : α → β) : zeroSet (ofFun B) = {x | B x = 0} := by
  ext x; simp [eq_comm]

/-- Pointwise Minkowski sum $(A + B)(x) = \{u + v \mid u \in A(x),\, v \in B(x)\}$. -/
def opAdd [Add β] (A B : α → Set β) (x : α) : Set β := {w | ∃ u ∈ A x, ∃ v ∈ B x, u + v = w}

/-- Definitional unfolding of `MonotoneOperator.opAdd`. -/
theorem opAdd_def [Add β] (A B : α → Set β) (x : α) :
    opAdd A B x = {w | ∃ u ∈ A x, ∃ v ∈ B x, u + v = w} := rfl

/-- Membership characterization for `MonotoneOperator.opAdd`. -/
@[simp, grind =] theorem mem_opAdd_iff [Add β] {A B : α → Set β} {x : α} {w : β} :
    w ∈ opAdd A B x ↔ ∃ u ∈ A x, ∃ v ∈ B x, u + v = w := Iff.rfl

/-- Pointwise addition of set-valued operators is commutative. -/
theorem opAdd_comm [AddCommMagma β] (A B : α → Set β) : opAdd A B = opAdd B A := by
  funext x; ext w; simp only [mem_opAdd_iff]
  exact ⟨fun ⟨u, hu, v, hv, h⟩ ↦ ⟨v, hv, u, hu, (add_comm v u).trans h⟩,
    fun ⟨v, hv, u, hu, h⟩ ↦ ⟨u, hu, v, hv, (add_comm u v).trans h⟩⟩

/-- Pointwise addition of set-valued operators is associative. -/
theorem opAdd_assoc [AddSemigroup β] (A B C : α → Set β) :
    opAdd (opAdd A B) C = opAdd A (opAdd B C) := by
  funext x; ext w; simp only [mem_opAdd_iff]; constructor
  · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, z, hz, rfl⟩
    exact ⟨u, hu, v + z, ⟨v, hv, z, hz, rfl⟩, (add_assoc u v z).symm⟩
  · rintro ⟨u, hu, _, ⟨v, hv, z, hz, rfl⟩, rfl⟩
    exact ⟨u + v, ⟨u, hu, v, hv, rfl⟩, z, hz, add_assoc u v z⟩

/-- Pointwise sum of two single-valued operators agrees with `ofFun` of their pointwise sum. -/
@[simp] theorem opAdd_ofFun [Add β] (B C : α → β) :
    opAdd (ofFun B) (ofFun C) = ofFun (fun x ↦ B x + C x) := by funext x; ext w; simp [eq_comm]

/-- Pointwise scalar multiple $(c A)(x) = \{c \cdot u \mid u \in A(x)\}$. -/
def opSmul [SMul ℝ β] (c : ℝ) (A : α → Set β) (x : α) : Set β := (c • ·) '' A x

/-- Definitional unfolding of `MonotoneOperator.opSmul`. -/
theorem opSmul_def [SMul ℝ β] (c : ℝ) (A : α → Set β) (x : α) :
    opSmul c A x = (c • ·) '' A x := rfl

/-- Membership characterization for `MonotoneOperator.opSmul`. -/
@[simp, grind =] theorem mem_opSmul_iff [SMul ℝ β] {c : ℝ} {A : α → Set β} {x : α} {w : β} :
    w ∈ opSmul c A x ↔ ∃ u ∈ A x, c • u = w := Iff.rfl

/-- Scaling a set-valued operator by `1` leaves it unchanged. -/
@[simp] theorem opSmul_one [MulAction ℝ β] (A : α → Set β) : opSmul (1 : ℝ) A = A := by
  funext x; ext w; simp

/-- Associativity of scalar multiplication on set-valued operators. -/
theorem opSmul_smul [MulAction ℝ β] (a b : ℝ) (A : α → Set β) :
    opSmul a (opSmul b A) = opSmul (a * b) A := by
  funext x; ext w; simp only [mem_opSmul_iff]; constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, mul_smul a b u⟩
  · rintro ⟨u, hu, rfl⟩; exact ⟨b • u, ⟨u, hu, rfl⟩, (mul_smul a b u).symm⟩

/-- Scaling `ofFun B` by `c` agrees with `ofFun (fun x ↦ c • B x)`. -/
@[simp] theorem opSmul_ofFun [SMul ℝ β] (c : ℝ) (B : α → β) :
    opSmul c (ofFun B) = ofFun (fun x ↦ c • B x) := by funext x; ext w; simp [eq_comm]

/-- Nonzero scalar multiplication preserves the zero set of a set-valued operator. -/
theorem zeroSet_opSmul [AddCommGroup β] [Module ℝ β] {c : ℝ} (hc : c ≠ 0) (A : α → Set β) :
    zeroSet (opSmul c A) = zeroSet A := by
  ext x; simp only [mem_zeroSet_iff, mem_opSmul_iff]
  exact ⟨fun ⟨u, hu, hcu⟩ ↦ ((smul_eq_zero.mp hcu).resolve_left hc) ▸ hu,
    fun h0 ↦ ⟨0, h0, smul_zero c⟩⟩

/-- The relational inverse $A^{-1}(y) = \{x \mid y \in A(x)\}$ of $A$. -/
def opInv (A : α → Set β) (y : β) : Set α := {x | y ∈ A x}

/-- Definitional unfolding of `MonotoneOperator.opInv`. -/
theorem opInv_def (A : α → Set β) (y : β) : opInv A y = {x | y ∈ A x} := rfl

/-- Membership characterization for `MonotoneOperator.opInv`. -/
@[simp, grind =] theorem mem_opInv_iff {A : α → Set β} {y : β} {x : α} :
    x ∈ opInv A y ↔ y ∈ A x := Iff.rfl

/-- Relational inversion is an involution on set-valued operators. -/
@[simp] theorem opInv_opInv (A : α → Set β) : opInv (opInv A) = A := rfl

/-- Finite pointwise sum $\bigl(\sum_{i \in s} A_i\bigr)(x)$ of set-valued operators. -/
def opSum [AddCommMonoid β] (s : Finset ι) (A : ι → α → Set β) (x : α) : Set β :=
  {w | ∃ u : ι → β, (∀ i ∈ s, u i ∈ A i x) ∧ ∑ i ∈ s, u i = w}

/-- Definitional unfolding of `MonotoneOperator.opSum`. -/
theorem opSum_def [AddCommMonoid β] (s : Finset ι) (A : ι → α → Set β) (x : α) :
    opSum s A x = {w | ∃ u : ι → β, (∀ i ∈ s, u i ∈ A i x) ∧ ∑ i ∈ s, u i = w} := rfl

/-- Membership characterization for `MonotoneOperator.opSum`. -/
@[simp, grind =] theorem mem_opSum_iff [AddCommMonoid β] {s : Finset ι} {A : ι → α → Set β}
    {x : α} {w : β} : w ∈ opSum s A x ↔ ∃ u : ι → β, (∀ i ∈ s, u i ∈ A i x) ∧ ∑ i ∈ s, u i = w :=
  Iff.rfl

/-- The empty pointwise sum of set-valued operators is the constant `{0}` operator. -/
@[simp] theorem opSum_empty [AddCommMonoid β] (A : ι → α → Set β) (x : α) :
    opSum (∅ : Finset ι) A x = {0} := by ext w; simp [eq_comm]

/-- A singleton pointwise sum of set-valued operators recovers the single operator. -/
@[simp] theorem opSum_singleton [AddCommMonoid β] (i : ι) (A : ι → α → Set β) (x : α) :
    opSum ({i} : Finset ι) A x = A i x := by
  ext w; simp only [mem_opSum_iff, Finset.mem_singleton, forall_eq, Finset.sum_singleton]
  exact ⟨fun ⟨_, hu, heq⟩ ↦ heq ▸ hu, fun hw ↦ ⟨fun _ ↦ w, hw, rfl⟩⟩

/-- Coordinatewise $L^2$-product operator on `PiLp 2 (fun _ : ι ↦ H)`. -/
def prodOp (A : ι → H → Set H) (x : PiLp 2 (fun _ : ι ↦ H)) : Set (PiLp 2 (fun _ : ι ↦ H)) :=
  {u | ∀ i, u i ∈ A i (x i)}

/-- Definitional unfolding of `MonotoneOperator.prodOp`. -/
theorem prodOp_def (A : ι → H → Set H) (x : PiLp 2 (fun _ : ι ↦ H)) :
    prodOp A x = {u | ∀ i, u i ∈ A i (x i)} := rfl

/-- Membership characterization for `MonotoneOperator.prodOp`. -/
@[simp, grind =] theorem mem_prodOp_iff {A : ι → H → Set H} {x u : PiLp 2 (fun _ : ι ↦ H)} :
    u ∈ prodOp A x ↔ ∀ i, u i ∈ A i (x i) := Iff.rfl

/-- A point belongs to `zeroSet (prodOp A)` iff each coordinate belongs to `zeroSet (A i)`. -/
theorem mem_zeroSet_prodOp_iff [AddCommGroup H] {A : ι → H → Set H}
    {x : PiLp 2 (fun _ : ι ↦ H)} : x ∈ zeroSet (prodOp A) ↔ ∀ i, x i ∈ zeroSet (A i) := Iff.rfl

end OperatorAlgebra

/-! ### Monotonicity and Maximal Monotonicity -/

section Monotonicity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A set-valued operator $A : H \to \mathcal{P}(H)$ on a real inner product space is *monotone*
if $\langle x - y, u - v \rangle \ge 0$ for all $(x, u), (y, v) \in \mathrm{gra}(A)$. -/
def IsSetMonotone (A : H → Set H) : Prop :=
  ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → 0 ≤ ⟪x - y, u - v⟫_ℝ

/-- Definitional unfolding of `MonotoneOperator.IsSetMonotone`. -/
theorem isSetMonotone_def (A : H → Set H) :
    IsSetMonotone A ↔ ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → 0 ≤ ⟪x - y, u - v⟫_ℝ := Iff.rfl

/-- Unfolding characterization of `MonotoneOperator.IsSetMonotone`. -/
@[simp, grind =]
theorem isSetMonotone_iff {A : H → Set H} :
    IsSetMonotone A ↔ ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → 0 ≤ ⟪x - y, u - v⟫_ℝ := Iff.rfl

/-- A set-valued operator $A : H \to \mathcal{P}(H)$ is *maximally monotone* if it is monotone
and every pair $(x, u)$ monotonically related to $\mathrm{gra}(A)$ belongs to $\mathrm{gra}(A)$. -/
def IsMaximalMonotone (A : H → Set H) : Prop :=
  IsSetMonotone A ∧ ∀ x u : H, (∀ ⦃y v : H⦄, v ∈ A y → 0 ≤ ⟪x - y, u - v⟫_ℝ) → u ∈ A x

/-- Definitional unfolding of `MonotoneOperator.IsMaximalMonotone`. -/
theorem isMaximalMonotone_def (A : H → Set H) :
    IsMaximalMonotone A ↔
      IsSetMonotone A ∧ ∀ x u : H, (∀ ⦃y v : H⦄, v ∈ A y → 0 ≤ ⟪x - y, u - v⟫_ℝ) → u ∈ A x :=
  Iff.rfl

/-- Unfolding characterization of `MonotoneOperator.IsMaximalMonotone`. -/
@[grind =]
theorem isMaximalMonotone_iff {A : H → Set H} :
    IsMaximalMonotone A ↔
      IsSetMonotone A ∧ ∀ x u : H, (∀ ⦃y v : H⦄, v ∈ A y → 0 ≤ ⟪x - y, u - v⟫_ℝ) → u ∈ A x :=
  Iff.rfl

/-- Every maximally monotone operator is monotone. -/
theorem IsMaximalMonotone.isSetMonotone {A : H → Set H} (hA : IsMaximalMonotone A) :
    IsSetMonotone A := hA.1

/-- Maximality criterion: if `(x, u)` is monotonically related to every pair in `graph A`, then
`u ∈ A x`. -/
theorem IsMaximalMonotone.mem_of_monotone {A : H → Set H} (hA : IsMaximalMonotone A)
    {x u : H} (h : ∀ ⦃y v : H⦄, v ∈ A y → 0 ≤ ⟪x - y, u - v⟫_ℝ) : u ∈ A x := hA.2 x u h

/-- Every maximally monotone operator on a real inner product space has a nonempty graph. -/
theorem IsMaximalMonotone.graph_nonempty {A : H → Set H} (hA : IsMaximalMonotone A) :
    (graph A).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have h0 : (0 : H) ∈ A 0 := hA.mem_of_monotone fun y v hv ↦
    False.elim (show (y, v) ∈ (∅ : Set (H × H)) from hne ▸ hv)
  exact False.elim (show ((0 : H), (0 : H)) ∈ (∅ : Set (H × H)) from hne ▸ h0)

/-- A single-valued lift `ofFun B` is set-monotone iff `B` satisfies `IsMonotoneOperator B`. -/
theorem isSetMonotone_ofFun_iff {B : H → H} :
    IsSetMonotone (ofFun B) ↔ IsMonotoneOperator B := by
  simp only [isSetMonotone_iff, mem_ofFun_iff, isMonotoneOperator_iff]
  refine ⟨fun h x y ↦ by rw [real_inner_comm]; exact h rfl rfl,
    fun h x y u v hu hv ↦ by subst hu; subst hv; rw [real_inner_comm]; exact h x y⟩

/-- Pointwise sum of two monotone set-valued operators is monotone. -/
theorem isSetMonotone_opAdd {A B : H → Set H}
    (hA : IsSetMonotone A) (hB : IsSetMonotone B) : IsSetMonotone (opAdd A B) := by
  rintro x y _ _ ⟨u₁, hu₁, v₁, hv₁, rfl⟩ ⟨u₂, hu₂, v₂, hv₂, rfl⟩
  rw [show (u₁ + v₁) - (u₂ + v₂) = (u₁ - u₂) + (v₁ - v₂) by abel, inner_add_right]
  exact add_nonneg (hA hu₁ hu₂) (hB hv₁ hv₂)

/-- Nonnegative scalar multiplication preserves monotonicity of set-valued operators. -/
theorem isSetMonotone_opSmul {c : ℝ} (hc : 0 ≤ c) {A : H → Set H} (hA : IsSetMonotone A) :
    IsSetMonotone (opSmul c A) := by
  rintro x y _ _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩
  rw [← smul_sub, real_inner_smul_right]
  exact mul_nonneg hc (hA hu₁ hu₂)

/-- The relational inverse of a monotone operator is monotone. -/
theorem isSetMonotone_opInv {A : H → Set H} (hA : IsSetMonotone A) :
    IsSetMonotone (opInv A) := fun _ _ _ _ hu hv ↦ by rw [real_inner_comm]; exact hA hu hv

/-- Relational inversion preserves and reflects monotonicity. -/
theorem isSetMonotone_opInv_iff {A : H → Set H} :
    IsSetMonotone (opInv A) ↔ IsSetMonotone A :=
  ⟨isSetMonotone_opInv, isSetMonotone_opInv⟩

/-- Finite pointwise sum of monotone set-valued operators is monotone. -/
theorem isSetMonotone_opSum {ι : Type*} {s : Finset ι} {A : ι → H → Set H}
    (hA : ∀ i ∈ s, IsSetMonotone (A i)) : IsSetMonotone (opSum s A) := by
  rintro x y _ _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩
  rw [← Finset.sum_sub_distrib, inner_sum]
  exact Finset.sum_nonneg fun i hi ↦ hA i hi (hu₁ i hi) (hu₂ i hi)

/-- Coordinatewise $L^2$-product of a finite family of monotone operators is monotone. -/
theorem isSetMonotone_prodOp {ι : Type*} [Fintype ι] {A : ι → H → Set H}
    (hA : ∀ i, IsSetMonotone (A i)) : IsSetMonotone (prodOp A) := fun _ _ _ _ hu hv ↦ by
  rw [PiLp.inner_apply]; exact Finset.sum_nonneg fun i _ ↦ hA i (hu i) (hv i)

/-- The relational inverse of a maximally monotone operator is maximally monotone. -/
theorem IsMaximalMonotone.opInv {A : H → Set H} (hA : IsMaximalMonotone A) :
    IsMaximalMonotone (opInv A) :=
  ⟨isSetMonotone_opInv hA.isSetMonotone,
    fun _ _ h ↦ hA.mem_of_monotone fun _ _ hv ↦ by rw [real_inner_comm]; exact h hv⟩

/-- Positive scalar multiplication preserves maximal monotonicity. -/
theorem IsMaximalMonotone.opSmul {c : ℝ} (hc : 0 < c) {A : H → Set H}
    (hA : IsMaximalMonotone A) : IsMaximalMonotone (opSmul c A) := by
  refine ⟨isSetMonotone_opSmul hc.le hA.isSetMonotone, fun x u h ↦ ?_⟩
  refine ⟨c⁻¹ • u, hA.mem_of_monotone fun y v hv ↦ ?_, smul_inv_smul₀ hc.ne' u⟩
  have hineq := h (show c • v ∈ MonotoneOperator.opSmul c A y from ⟨v, hv, rfl⟩)
  rw [show u - c • v = c • (c⁻¹ • u - v) by rw [smul_sub, smul_inv_smul₀ hc.ne'],
    real_inner_smul_right] at hineq
  exact nonneg_of_mul_nonneg_right hineq hc

/-- Finite coordinatewise $L^2$-product of maximally monotone operators is maximally monotone. -/
theorem IsMaximalMonotone.prodOp {ι : Type*} [Fintype ι] {A : ι → H → Set H}
    (hA : ∀ i, IsMaximalMonotone (A i)) : IsMaximalMonotone (prodOp A) := by
  refine ⟨isSetMonotone_prodOp fun i ↦ (hA i).isSetMonotone, fun x u h ↦ ?_⟩
  classical
  by_contra hnot
  rw [mem_prodOp_iff] at hnot
  push Not at hnot
  obtain ⟨j, hj⟩ := hnot
  have hcoord : ∀ i : ι, ∃ p : H × H, p.2 ∈ A i p.1 ∧
      (if u i ∈ A i (x i) then ⟪x i - p.1, u i - p.2⟫_ℝ = 0
        else ⟪x i - p.1, u i - p.2⟫_ℝ < 0) := fun i ↦ by
    by_cases hi : u i ∈ A i (x i)
    · exact ⟨(x i, u i), hi, by simp [hi]⟩
    · have hfail : ¬ ∀ ⦃y v : H⦄, v ∈ A i y → 0 ≤ ⟪x i - y, u i - v⟫_ℝ :=
        fun hmono ↦ hi ((hA i).mem_of_monotone hmono)
      push Not at hfail
      obtain ⟨y, v, hv, hlt⟩ := hfail
      exact ⟨(y, v), hv, by simp [hi, hlt]⟩
  choose p hp_mem hp_in using hcoord
  let y : PiLp 2 (fun _ : ι ↦ H) := WithLp.toLp 2 (fun i ↦ (p i).1)
  let v : PiLp 2 (fun _ : ι ↦ H) := WithLp.toLp 2 (fun i ↦ (p i).2)
  have hnonneg : 0 ≤ ⟪x - y, u - v⟫_ℝ := h (show v ∈ MonotoneOperator.prodOp A y from hp_mem)
  have hterm_le : ∀ i : ι, ⟪x i - y i, u i - v i⟫_ℝ ≤ 0 := fun i ↦ by
    have hi := hp_in i; by_cases hmem : u i ∈ A i (x i) <;> simp only [hmem, ↓reduceIte] at hi
    · exact hi.le
    · exact hi.le
  have hj_lt : ⟪x j - y j, u j - v j⟫_ℝ < 0 := by simpa [hj] using hp_in j
  have hsum_lt : ∑ i : ι, ⟪x i - y i, u i - v i⟫_ℝ < 0 := by
    simpa using Finset.sum_lt_sum (fun i _ ↦ hterm_le i) ⟨j, Finset.mem_univ j, hj_lt⟩
  rw [PiLp.inner_apply] at hnonneg
  exact not_lt_of_ge hnonneg hsum_lt

/-- Every continuous single-valued monotone operator $B : H \to H$ is maximally monotone. -/
theorem isMaximalMonotone_ofFun_of_continuous {B : H → H}
    (hB_mono : IsMonotoneOperator B) (hB_cont : Continuous B) :
    IsMaximalMonotone (ofFun B) := by
  refine ⟨isSetMonotone_ofFun_iff.mpr hB_mono, fun x u h ↦ ?_⟩
  have hall : ∀ z : H, 0 ≤ ⟪z, u - B x⟫_ℝ := fun z ↦ by
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ ⟪z, u - B (x - t • z)⟫_ℝ := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hty := h (y := x - t • z) (v := B (x - t • z)) rfl
      rw [show x - (x - t • z) = t • z by abel, real_inner_smul_left] at hty
      exact nonneg_of_mul_nonneg_right hty ht
    have harg : Tendsto (fun t : ℝ ↦ x - t • z) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
      have h0 : Tendsto (fun t : ℝ ↦ x - t • z) (𝓝 (0 : ℝ)) (𝓝 (x - (0 : ℝ) • z)) :=
        tendsto_const_nhds.sub (continuous_id.tendsto 0 |>.smul_const z)
      simpa using h0.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto (tendsto_const_nhds.inner
      (tendsto_const_nhds.sub (hB_cont.continuousAt.tendsto.comp harg))) hpos
  have hneg := hall (-(u - B x))
  rw [inner_neg_left, real_inner_self_eq_norm_sq, neg_nonneg] at hneg
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (u - B x)]))

/-- The constant zero single-valued operator `ofFun 0` is maximally monotone. -/
theorem isMaximalMonotone_zero : IsMaximalMonotone (ofFun (0 : H → H)) :=
  isMaximalMonotone_ofFun_of_continuous (fun _ _ ↦ by simp) continuous_const

/-- Every $\beta$-cocoercive operator with $\beta > 0$ is maximally monotone. -/
theorem isMaximalMonotone_ofFun_of_isCocoercive {β : ℝ} {B : H → H}
    (hB : IsCocoercive β B) (hβ : 0 < β) : IsMaximalMonotone (ofFun B) :=
  isMaximalMonotone_ofFun_of_continuous (hB.isMonotoneOperator hβ.le)
    (hB.lipschitzWith hβ).continuous

/-- Every monotone continuous linear operator $S : H \to_L H$ (satisfying
$\langle x, S x \rangle \ge 0$ for all $x \in H$) is maximally monotone. -/
theorem isMaximalMonotone_ofFun_continuousLinearMap {S : H →L[ℝ] H}
    (hS : ∀ x : H, 0 ≤ ⟪x, S x⟫_ℝ) : IsMaximalMonotone (ofFun S) :=
  isMaximalMonotone_ofFun_of_continuous
    (fun x y ↦ by rw [← map_sub, real_inner_comm]; exact hS (x - y)) S.continuous

/-- The convex subdifferential `TauCeti.subdifferential (innerₗ H) f` of any extended-real
function $f : H \to \overline{\mathbb{R}}$ is a set-valued monotone operator. -/
theorem isSetMonotone_subdifferential (f : H → EReal) :
    IsSetMonotone (TauCeti.subdifferential (innerₗ H) f) := fun _ _ _ _ hu hv ↦ by
  have hle := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ H) hv hu
  rw [innerₗ_apply_apply, innerₗ_apply_apply] at hle
  rw [inner_sub_right]; linarith

/-- The convex normal cone `VariationalAnalysis.convexNormalCone C` of any subset $C \subseteq H$
is a set-valued monotone operator. -/
theorem isSetMonotone_convexNormalCone (C : Set H) :
    IsSetMonotone (VariationalAnalysis.convexNormalCone C) := fun x y u v hu hv ↦ by
  have h1 : ⟪u, y - x⟫_ℝ ≤ 0 := hu.2 y hv.1
  have h2 : ⟪v, x - y⟫_ℝ ≤ 0 := hv.2 x hu.1
  have hexp : ⟪x - y, u - v⟫_ℝ = -⟪u, y - x⟫_ℝ - ⟪v, x - y⟫_ℝ := by
    rw [inner_sub_right, real_inner_comm u (x - y), real_inner_comm v (x - y),
      show y - x = -(x - y) by abel, inner_neg_right]; ring
  linarith

end Monotonicity

/-! ### Minty's Surjectivity Theorem and Monotone Linear Perturbations -/

section Minty

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Converse half of Minty's theorem (valid in any real inner product space without completeness):
if $A$ is monotone and $I + A$ is surjective, then $A$ is maximally monotone. -/
theorem IsSetMonotone.isMaximalMonotone_of_surjective_id_add {A : H → Set H}
    (hA : IsSetMonotone A) (hsurj : ∀ y : H, ∃ x : H, y - x ∈ A x) :
    IsMaximalMonotone A := by
  refine ⟨hA, fun x u h ↦ ?_⟩
  obtain ⟨z, hz⟩ := hsurj (x + u)
  have hineq := h hz
  rw [show u - (x + u - z) = -(x - z) by abel, inner_neg_right, real_inner_self_eq_norm_sq,
    neg_nonneg] at hineq
  have hxz : x = z := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x - z)]))
  subst hxz; simpa [add_sub_cancel_left] using hz

/-- The convex normal cone of a nonempty closed convex set $C \subseteq H$ in a real Hilbert space
is maximally monotone. -/
theorem isMaximalMonotone_convexNormalCone [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) :
    IsMaximalMonotone (VariationalAnalysis.convexNormalCone C) :=
  (isSetMonotone_convexNormalCone C).isMaximalMonotone_of_surjective_id_add fun y ↦
    ⟨Metric.nearestPointProj C y,
      VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj hC_ne hC_closed hC_conv y⟩

private lemma surjective_inclusionInDoubleDual_hilbert [CompleteSpace H] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro Φ
  let e : H ≃L[ℝ] StrongDual ℝ H := (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv
  let x : H := e.symm (Φ.comp e.toContinuousLinearMap)
  refine ⟨x, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hfe : f = e (e.symm f) := (e.apply_symm_apply f).symm
  conv_lhs => rw [hfe]
  conv_rhs => rw [hfe]
  change (InnerProductSpace.toDual ℝ H (e.symm f)) x =
    (Φ.comp e.toContinuousLinearMap) (e.symm f)
  simp only [InnerProductSpace.toDual_apply_apply]
  rw [real_inner_comm]
  exact DFunLike.congr_fun (e.apply_symm_apply (Φ.comp e.toContinuousLinearMap)) (e.symm f)

private lemma convex_mintySet {S : H →L[ℝ] H} (hS : ∀ x : H, 0 ≤ ⟪x, S x⟫_ℝ)
    (y z w : H) : Convex ℝ {x : H | 0 ≤ ⟪x - z, y - x - S x - w⟫_ℝ} := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  let u₁ : H := x₁ - z; let u₂ : H := x₂ - z; let c : H := y - z - S z - w
  have hexp : ∀ x : H, ⟪x - z, y - x - S x - w⟫_ℝ =
      ⟪x - z, c⟫_ℝ - ‖x - z‖ ^ 2 - ⟪x - z, S (x - z)⟫_ℝ := fun x ↦ by
    rw [show y - x - S x - w = c - (x - z) - S (x - z) by simp only [c, map_sub]; abel,
      inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq]
  have hcomb : (a • x₁ + b • x₂) - z = a • u₁ + b • u₂ := by
    have hz : z = (a + b) • z := by rw [hab, one_smul]
    calc a • x₁ + b • x₂ - z = a • x₁ + b • x₂ - (a + b) • z := by rw [← hz]
      _ = a • (x₁ - z) + b • (x₂ - z) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hquad_norm : a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2 - ‖a • u₁ + b • u₂‖ ^ 2 =
      a * b * ‖u₁ - u₂‖ ^ 2 := by
    have h1 := norm_one_sub_smul_add_smul_sq b u₁ u₂
    rw [show 1 - b = a by linarith] at h1; linarith
  have hquad_S : a * ⟪u₁, S u₁⟫_ℝ + b * ⟪u₂, S u₂⟫_ℝ -
      ⟪a • u₁ + b • u₂, S (a • u₁ + b • u₂)⟫_ℝ = a * b * ⟪u₁ - u₂, S (u₁ - u₂)⟫_ℝ := by
    have hlhs : ⟪a • u₁ + b • u₂, S (a • u₁ + b • u₂)⟫_ℝ =
        a ^ 2 * ⟪u₁, S u₁⟫_ℝ + a * b * ⟪u₁, S u₂⟫_ℝ + b * a * ⟪u₂, S u₁⟫_ℝ +
          b ^ 2 * ⟪u₂, S u₂⟫_ℝ := by
      rw [map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
      ring
    have hrhs : ⟪u₁ - u₂, S (u₁ - u₂)⟫_ℝ =
        ⟪u₁, S u₁⟫_ℝ - ⟪u₁, S u₂⟫_ℝ - ⟪u₂, S u₁⟫_ℝ + ⟪u₂, S u₂⟫_ℝ := by
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]; ring
    rw [hlhs, hrhs]
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq; ring
  have h1 : 0 ≤ ⟪u₁, c⟫_ℝ - ‖u₁‖ ^ 2 - ⟪u₁, S u₁⟫_ℝ := by simpa [u₁, hexp] using hx₁
  have h2 : 0 ≤ ⟪u₂, c⟫_ℝ - ‖u₂‖ ^ 2 - ⟪u₂, S u₂⟫_ℝ := by simpa [u₂, hexp] using hx₂
  change 0 ≤ ⟪(a • x₁ + b • x₂) - z, y - (a • x₁ + b • x₂) - S (a • x₁ + b • x₂) - w⟫_ℝ
  rw [hexp, hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hnn : 0 ≤ a * b * ‖u₁ - u₂‖ ^ 2 + a * b * ⟪u₁ - u₂, S (u₁ - u₂)⟫_ℝ :=
    add_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))
      (mul_nonneg (mul_nonneg ha hb) (hS (u₁ - u₂)))
  nlinarith

private lemma isBounded_mintySet {S : H →L[ℝ] H} (hS : ∀ x : H, 0 ≤ ⟪x, S x⟫_ℝ)
    (y z w : H) : IsBounded {x : H | 0 ≤ ⟪x - z, y - x - S x - w⟫_ℝ} := by
  refine (Metric.isBounded_closedBall (x := z) (r := ‖y - z - S z - w‖)).subset fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm]
  have h0 : 0 ≤ ⟪x - z, y - z - S z - w⟫_ℝ - ‖x - z‖ ^ 2 - ⟪x - z, S (x - z)⟫_ℝ := by
    have := hx; change 0 ≤ ⟪x - z, y - x - S x - w⟫_ℝ at this
    rwa [show y - x - S x - w = (y - z - S z - w) - (x - z) - S (x - z) by rw [map_sub]; abel,
      inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq] at this
  have hsq : ‖x - z‖ ^ 2 ≤ ‖x - z‖ * ‖y - z - S z - w‖ := by
    linarith [real_inner_le_norm (x - z) (y - z - S z - w), hS (x - z)]
  rcases eq_or_lt_of_le (norm_nonneg (x - z)) with hxz | hpos
  · rw [← hxz]; exact norm_nonneg _
  · nlinarith

private lemma finite_inter_mintySet {A : H → Set H} (hA : IsSetMonotone A)
    (S : H →L[ℝ] H) (y : H) {ι : Type*} [Finite ι] [Nonempty ι]
    (p : ι → H × H) (hp : ∀ i, p i ∈ graph A) :
    ∃ x : H, ∀ i : ι, 0 ≤ ⟪x - (p i).1, y - x - S x - (p i).2⟫_ℝ := by
  cases nonempty_fintype ι
  let z : ι → H := fun i ↦ (p i).1
  let w : ι → H := fun i ↦ (p i).2
  let C : ι → Set (ι → ℝ) := fun i ↦ kkmSimplex ι ∩ {t : ι → ℝ |
    0 ≤ ⟪(∑ j, t j • z j) - z i, y - (∑ j, t j • z j) - S (∑ j, t j • z j) - w i⟫_ℝ}
  have hsum_cont : Continuous (fun t : ι → ℝ ↦ ∑ j, t j • z j) :=
    continuous_finsetSum _ fun j _ ↦ (continuous_apply j).smul continuous_const
  have hC_closed : ∀ i, IsClosed (C i) := fun i ↦
    (isCompact_kkmSimplex ι).isClosed.inter <| isClosed_le continuous_const <|
      (hsum_cont.sub continuous_const).inner
        (((continuous_const.sub hsum_cont).sub (S.continuous.comp hsum_cont)).sub continuous_const)
  have hC_ne : ∀ i, (C i).Nonempty := fun i ↦ by
    classical
    refine ⟨fun j ↦ if j = i then 1 else 0, ⟨fun j ↦ ?_, by simp⟩, by simp [ite_smul]⟩
    by_cases hj : j = i <;> simp [hj]
  have hcov : ∀ t ∈ kkmSimplex ι, ∃ i, 0 < t i ∧ t ∈ C i := fun t ht ↦ by
    let x : H := ∑ j, t j • z j
    have hdrop : ∑ i, t i * ⟪x - z i, y - x - S x⟫_ℝ = 0 := by
      have h0 : ∑ i, t i • (x - z i) = 0 := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ht.2, one_smul, x, sub_self]
      have heq : ∑ i, t i * ⟪x - z i, y - x - S x⟫_ℝ = ⟪∑ i, t i • (x - z i), y - x - S x⟫_ℝ := by
        rw [sum_inner]; exact Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm
      rw [heq, h0, inner_zero_left]
    have hsum_eq : ∑ i, t i * ⟪x - z i, y - x - S x - w i⟫_ℝ =
        ∑ i, ∑ j, t i * t j * ⟪z i - z j, w i⟫_ℝ := by
      calc ∑ i, t i * ⟪x - z i, y - x - S x - w i⟫_ℝ
          = ∑ i, t i * ⟪x - z i, y - x - S x⟫_ℝ - ∑ i, t i * ⟪x - z i, w i⟫_ℝ := by
            simp only [inner_sub_right, mul_sub, Finset.sum_sub_distrib]
        _ = ∑ i, t i * ⟪z i - x, w i⟫_ℝ := by
            rw [hdrop, zero_sub, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [show z i - x = -(x - z i) by abel, inner_neg_left, mul_neg]
        _ = ∑ i, ∑ j, t i * t j * ⟪z i - z j, w i⟫_ℝ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hzx : z i - x = ∑ j, t j • (z i - z j) := by
              simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ht.2, one_smul, x]
            rw [hzx, sum_inner, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_left, mul_assoc]
    have hsum_nonneg : 0 ≤ ∑ i, t i * ⟪x - z i, y - x - S x - w i⟫_ℝ := by
      have hswap : ∑ i, ∑ j, t i * t j * ⟪z i - z j, w i⟫_ℝ =
          ∑ i, ∑ j, t i * t j * ⟪z j - z i, w j⟫_ℝ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hdbl : 2 * ∑ i, t i * ⟪x - z i, y - x - S x - w i⟫_ℝ =
          ∑ i, ∑ j, t i * t j * ⟪z i - z j, w i - w j⟫_ℝ := by
        rw [hsum_eq, show 2 * ∑ i, ∑ j, t i * t j * ⟪z i - z j, w i⟫_ℝ =
          (∑ i, ∑ j, t i * t j * ⟪z i - z j, w i⟫_ℝ) +
            (∑ i, ∑ j, t i * t j * ⟪z j - z i, w j⟫_ℝ) by rw [← hswap]; ring]
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show z j - z i = -(z i - z j) by abel, inner_neg_left, inner_sub_right]; ring
      have hnn : 0 ≤ ∑ i, ∑ j, t i * t j * ⟪z i - z j, w i - w j⟫_ℝ :=
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
          mul_nonneg (mul_nonneg (ht.1 i) (ht.1 j)) (hA (hp i) (hp j))
      linarith
    by_contra hno; push Not at hno
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, 0 < t i₀ := by
      by_contra hall0; push Not at hall0
      linarith [ht.2, Finset.sum_eq_zero (s := Finset.univ) fun i _ ↦
        le_antisymm (hall0 i) (ht.1 i)]
    have hlt_of_pos : ∀ i, 0 < t i → t i * ⟪x - z i, y - x - S x - w i⟫_ℝ < 0 := fun i hti ↦
      mul_neg_of_pos_of_neg hti (lt_of_not_ge fun hge ↦ hno i hti ⟨ht, hge⟩)
    have hterm_le : ∀ i : ι, t i * ⟪x - z i, y - x - S x - w i⟫_ℝ ≤ 0 := fun i ↦ by
      rcases eq_or_lt_of_le (ht.1 i) with hti | hti
      · rw [← hti, zero_mul]
      · exact (hlt_of_pos i hti).le
    have hsum_lt : ∑ i, t i * ⟪x - z i, y - x - S x - w i⟫_ℝ < 0 := by
      simpa using Finset.sum_lt_sum (fun i _ ↦ hterm_le i)
        ⟨i₀, Finset.mem_univ i₀, hlt_of_pos i₀ hi₀⟩
    exact not_lt_of_ge hsum_nonneg hsum_lt
  obtain ⟨t, _, hall⟩ := exists_mem_kkmSimplex_forall_mem_of_isClosed hC_closed hC_ne hcov
  exact ⟨∑ j, t j • z j, fun i ↦ (hall i).2⟩

/-- Generalized Minty surjectivity with a monotone continuous linear perturbation: if $A$ is
maximally monotone on a real Hilbert space $H$ and $S : H \to_L H$ satisfies
$\langle x, S x \rangle \ge 0$ for all $x \in H$, then for every $y \in H$ there exists $x \in H$
such that $y - x - S(x) \in A(x)$. -/
theorem IsMaximalMonotone.exists_sub_sub_mem_of_continuousLinearMap [CompleteSpace H]
    {A : H → Set H} (hA : IsMaximalMonotone A) {S : H →L[ℝ] H}
    (hS : ∀ x : H, 0 ≤ ⟪x, S x⟫_ℝ) (y : H) :
    ∃ x : H, y - x - S x ∈ A x := by
  classical
  let F : H × H → Set H := fun p ↦ {x : H | 0 ≤ ⟪x - p.1, y - x - S x - p.2⟫_ℝ}
  have hF_closed : ∀ p : H × H, IsClosed (F p) := fun p ↦
    isClosed_le continuous_const <| (continuous_id.sub continuous_const).inner
      (((continuous_const.sub continuous_id).sub S.continuous).sub continuous_const)
  have hF_conv : ∀ p : H × H, Convex ℝ (F p) := fun p ↦ convex_mintySet hS y p.1 p.2
  have hF_weak_closed : ∀ p : H × H, IsClosed (toWeakSpace ℝ H '' F p) := fun p ↦ by
    rw [← (hF_closed p).closure_eq, (hF_conv p).toWeakSpace_closure ℝ]; exact isClosed_closure
  obtain ⟨p₀, hp₀⟩ := hA.graph_nonempty
  let K : Set (WeakSpace ℝ H) := toWeakSpace ℝ H '' F p₀
  have hK_comp : IsCompact K :=
    TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded
      surjective_inclusionInDoubleDual_hilbert (hF_closed p₀) (hF_conv p₀)
      (isBounded_mintySet hS y p₀.1 p₀.2)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  let T : graph A → Set K := fun p ↦ ((↑) : K → WeakSpace ℝ H) ⁻¹' (toWeakSpace ℝ H '' F p.val)
  have hT_closed : ∀ p : graph A, IsClosed (T p) := fun p ↦
    (hF_weak_closed p.val).preimage continuous_subtypeVal
  have hT_fip : ∀ t : Finset (graph A), (⋂ p ∈ t, T p).Nonempty := fun t ↦ by
    let p₀' : graph A := ⟨p₀, hp₀⟩
    let s : Finset (graph A) := insert p₀' t
    have : Nonempty s := ⟨⟨p₀', Finset.mem_insert_self p₀' t⟩⟩
    obtain ⟨x, hx⟩ := finite_inter_mintySet hA.isSetMonotone S y
      (fun i : s ↦ i.val.val) (fun i : s ↦ i.val.property)
    refine ⟨⟨toWeakSpace ℝ H x, mem_image_of_mem _ (hx ⟨p₀', Finset.mem_insert_self p₀' t⟩)⟩,
      Set.mem_iInter₂.mpr fun p hp ↦ mem_image_of_mem _ (hx ⟨p, Finset.mem_insert_of_mem hp⟩)⟩
  have : Nonempty (graph A) := ⟨⟨p₀, hp₀⟩⟩
  obtain ⟨w, hw⟩ := CompactSpace.iInter_nonempty hT_closed hT_fip
  obtain ⟨x, -, hwx_eq⟩ : ∃ x ∈ F p₀, toWeakSpace ℝ H x = w.val := w.property
  refine ⟨x, hA.mem_of_monotone fun z w' hw' ↦ ?_⟩
  have hmem : toWeakSpace ℝ H x ∈ toWeakSpace ℝ H '' F (z, w') := by
    rw [hwx_eq]; exact Set.mem_iInter.mp hw ⟨(z, w'), hw'⟩
  obtain ⟨x', hx', hxx'⟩ := hmem
  exact ((toWeakSpace ℝ H).injective hxx') ▸ hx'

/-- **Minty's surjectivity theorem**: for every maximally monotone operator $A$ on a real Hilbert
space $H$, $I + A$ is surjective: for every $y \in H$ there exists $x \in H$ with $y - x \in A(x)$.
-/
theorem IsMaximalMonotone.surjective_id_add [CompleteSpace H] {A : H → Set H}
    (hA : IsMaximalMonotone A) (y : H) : ∃ x : H, y - x ∈ A x := by
  obtain ⟨x, hx⟩ := hA.exists_sub_sub_mem_of_continuousLinearMap
    (S := (0 : H →L[ℝ] H)) (fun _ ↦ by simp) y
  exact ⟨x, by simpa using hx⟩

/-- **Minty's characterization of maximal monotonicity**: in a real Hilbert space $H$, $A$ is
maximally monotone if and only if it is monotone and $I + A$ is surjective. -/
theorem isMaximalMonotone_iff_surjective_id_add [CompleteSpace H] {A : H → Set H} :
    IsMaximalMonotone A ↔ IsSetMonotone A ∧ ∀ y : H, ∃ x : H, y - x ∈ A x :=
  ⟨fun hA ↦ ⟨hA.isSetMonotone, hA.surjective_id_add⟩,
    fun ⟨hmono, hsurj⟩ ↦ hmono.isMaximalMonotone_of_surjective_id_add hsurj⟩

/-- Unique resolvent solvability: if $A$ is maximally monotone on a real Hilbert space $H$ and
$\gamma > 0$, then for every $y \in H$ there exists a unique $x \in H$ with $y \in x + \gamma A(x)$.
-/
theorem IsMaximalMonotone.existsUnique_resolvent_eq [CompleteSpace H] {A : H → Set H}
    (hA : IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) (y : H) :
    ∃! x : H, ∃ u ∈ A x, x + γ • u = y := by
  obtain ⟨x, u, hu, hgu⟩ := (hA.opSmul hγ).surjective_id_add y
  dsimp only at hgu
  have hx_eq : x + γ • u = y := by rw [hgu, add_sub_cancel]
  refine ⟨x, ⟨u, hu, hx_eq⟩, ?_⟩
  rintro x' ⟨u', hu', hx'⟩
  have hdiff : x' - x = -(γ • (u' - u)) := by
    have h1 : x' + γ • u' = x + γ • u := hx'.trans hx_eq.symm
    have h2 : x' - x = γ • u - γ • u' := by
      calc x' - x = x' + γ • u' - x - γ • u' := by abel
        _ = x + γ • u - x - γ • u' := by rw [h1]
        _ = γ • u - γ • u' := by abel
    rw [h2, smul_sub]; abel
  have hsq : ‖x' - x‖ ^ 2 ≤ 0 := by
    calc ‖x' - x‖ ^ 2 = ⟪x' - x, x' - x⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪x' - x, -(γ • (u' - u))⟫_ℝ := by rw [← hdiff]
      _ = -(γ * ⟪x' - x, u' - u⟫_ℝ) := by rw [inner_neg_right, real_inner_smul_right]
      _ ≤ 0 := neg_nonpos.mpr (mul_nonneg hγ.le (hA.isSetMonotone hu' hu))
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x' - x)]))

/-- Adding a monotone continuous linear operator $S : H \to_L H$ (including any skew-symmetric
operator) to a maximally monotone operator $A$ on a real Hilbert space $H$ yields a maximally
monotone operator `opAdd A (ofFun S)`. -/
theorem IsMaximalMonotone.add_continuousLinearMap [CompleteSpace H] {A : H → Set H}
    (hA : IsMaximalMonotone A) {S : H →L[ℝ] H} (hS : ∀ x : H, 0 ≤ ⟪x, S x⟫_ℝ) :
    IsMaximalMonotone (opAdd A (ofFun S)) := by
  have hmono : IsSetMonotone (opAdd A (ofFun S)) :=
    isSetMonotone_opAdd hA.isSetMonotone (isMaximalMonotone_ofFun_continuousLinearMap hS).1
  refine hmono.isMaximalMonotone_of_surjective_id_add fun y ↦ ?_
  obtain ⟨x, hx⟩ := hA.exists_sub_sub_mem_of_continuousLinearMap hS y
  exact ⟨x, y - x - S x, hx, S x, rfl, by abel⟩

end Minty

/-! ### Resolvents of Maximally Monotone Operators -/

section Resolvent

/-- The resolvent $J_{\gamma A}(y) = (I + \gamma A)^{-1}(y)$ of $A : H \to \mathcal{P}(H)$,
returning a solution $x$ to $y \in x + \gamma A(x)$ when one exists and `0` otherwise. -/
noncomputable def resolvent {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (A : H → Set H) (γ : ℝ) (y : H) : H := by
  classical
  exact if h : ∃ x : H, ∃ u ∈ A x, x + γ • u = y then Classical.choose h else 0

/-- Definitional unfolding of `MonotoneOperator.resolvent`. -/
theorem resolvent_def {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (A : H → Set H) (γ : ℝ) (y : H) :
    resolvent A γ y = by
      classical
      exact if h : ∃ x : H, ∃ u ∈ A x, x + γ • u = y then Classical.choose h else 0 := rfl

/-- Totalized-value guard: when no solution $x$ to $y \in x + \gamma A(x)$ exists, `resolvent`
returns `0`. -/
theorem resolvent_eq_zero_of_not_exists {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {A : H → Set H} {γ : ℝ} {y : H} (h : ¬ ∃ x : H, ∃ u ∈ A x, x + γ • u = y) :
    resolvent A γ y = 0 := by
  classical
  rw [resolvent_def, dite_eq_right_of_eq_false (eq_false h)]

/-- Whenever a solution to $y \in x + \gamma A(x)$ exists, `resolvent A γ y` satisfies the
resolvent inclusion. -/
theorem resolvent_spec_of_exists {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {A : H → Set H} {γ : ℝ} {y : H} (h : ∃ x : H, ∃ u ∈ A x, x + γ • u = y) :
    ∃ u ∈ A (resolvent A γ y), resolvent A γ y + γ • u = y := by
  classical
  have heq : resolvent A γ y = Classical.choose h := by simp only [resolvent_def, h, ↓reduceDIte]
  rw [heq]; exact Classical.choose_spec h

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For maximally monotone $A$ on a real Hilbert space and $\gamma > 0$, `resolvent A γ y`
satisfies $y \in J_{\gamma A}(y) + \gamma A(J_{\gamma A}(y))$. -/
theorem IsMaximalMonotone.resolvent_spec {A : H → Set H} (hA : IsMaximalMonotone A)
    {γ : ℝ} (hγ : 0 < γ) (y : H) :
    ∃ u ∈ A (resolvent A γ y), resolvent A γ y + γ • u = y :=
  resolvent_spec_of_exists (hA.existsUnique_resolvent_eq hγ y).exists

/-- Explicit inclusion $\gamma^{-1}(y - J_{\gamma A}(y)) \in A(J_{\gamma A}(y))$ for $\gamma > 0$.
-/
theorem IsMaximalMonotone.sub_resolvent_mem {A : H → Set H} (hA : IsMaximalMonotone A)
    {γ : ℝ} (hγ : 0 < γ) (y : H) :
    γ⁻¹ • (y - resolvent A γ y) ∈ A (resolvent A γ y) := by
  obtain ⟨u, hu, heq⟩ := hA.resolvent_spec hγ y
  rw [(eq_sub_of_add_eq' heq).symm, inv_smul_smul₀ hγ.ne']; exact hu

/-- Characterization of `resolvent A γ y` for maximally monotone $A$ and $\gamma > 0$:
$x = J_{\gamma A}(y) \iff y \in x + \gamma A(x)$. -/
theorem IsMaximalMonotone.eq_resolvent_iff {A : H → Set H} (hA : IsMaximalMonotone A)
    {γ : ℝ} (hγ : 0 < γ) {x y : H} :
    x = resolvent A γ y ↔ ∃ u ∈ A x, x + γ • u = y := by
  refine ⟨fun h ↦ h ▸ hA.resolvent_spec hγ y, fun hx ↦ ?_⟩
  obtain ⟨_, -, huniq⟩ := hA.existsUnique_resolvent_eq hγ y
  exact (huniq x hx).trans (huniq (resolvent A γ y) (hA.resolvent_spec hγ y)).symm

/-- Inclusion characterization of `resolvent A γ y` for maximally monotone $A$ and $\gamma > 0$:
$x = J_{\gamma A}(y) \iff \gamma^{-1}(y - x) \in A(x)$. -/
theorem IsMaximalMonotone.eq_resolvent_iff_mem {A : H → Set H} (hA : IsMaximalMonotone A)
    {γ : ℝ} (hγ : 0 < γ) {x y : H} :
    x = resolvent A γ y ↔ γ⁻¹ • (y - x) ∈ A x := by
  rw [hA.eq_resolvent_iff hγ]
  exact ⟨fun ⟨u, hu, h⟩ ↦ by rw [← h, add_sub_cancel_left, inv_smul_smul₀ hγ.ne']; exact hu,
    fun hmem ↦ ⟨γ⁻¹ • (y - x), hmem, by rw [smul_inv_smul₀ hγ.ne', add_sub_cancel]⟩⟩

/-- For every maximally monotone operator $A$ on a real Hilbert space and $\gamma > 0$, the
resolvent `resolvent A γ` is firmly nonexpansive. -/
theorem IsMaximalMonotone.isFirmlyNonexpansive_resolvent {A : H → Set H}
    (hA : IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) :
    IsFirmlyNonexpansive (resolvent A γ) := by
  rw [isFirmlyNonexpansive_iff_isCocoercive_one, isCocoercive_iff]
  intro x y
  have hmono := hA.isSetMonotone (hA.sub_resolvent_mem hγ x) (hA.sub_resolvent_mem hγ y)
  rw [show γ⁻¹ • (x - resolvent A γ x) - γ⁻¹ • (y - resolvent A γ y) =
      γ⁻¹ • ((x - y) - (resolvent A γ x - resolvent A γ y)) by rw [← smul_sub]; congr 1; abel,
    real_inner_smul_right] at hmono
  have hnn := nonneg_of_mul_nonneg_right hmono (inv_pos.mpr hγ)
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at hnn; linarith

/-- Fixed points of `resolvent A γ` ($\gamma > 0$) are precisely the zeros of $A$. -/
theorem IsMaximalMonotone.isFixedPt_resolvent_iff {A : H → Set H}
    (hA : IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) {x : H} :
    resolvent A γ x = x ↔ x ∈ zeroSet A := by
  rw [eq_comm, hA.eq_resolvent_iff_mem hγ]; simp

/-- For maximally monotone $A$ and $\gamma > 0$, `Function.fixedPoints (resolvent A γ) = zeroSet A`.
-/
theorem IsMaximalMonotone.fixedPoints_resolvent {A : H → Set H}
    (hA : IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) :
    Function.fixedPoints (resolvent A γ) = zeroSet A :=
  Set.ext fun _ ↦ hA.isFixedPt_resolvent_iff hγ

/-- For nonempty closed convex $C \subseteq H$ and $\gamma > 0$, the resolvent of
`VariationalAnalysis.convexNormalCone C` is `Metric.nearestPointProj C`. -/
theorem resolvent_convexNormalCone_eq_nearestPointProj {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {γ : ℝ} (hγ : 0 < γ) (y : H) :
    resolvent (VariationalAnalysis.convexNormalCone C) γ y = Metric.nearestPointProj C y := by
  symm
  rw [(isMaximalMonotone_convexNormalCone hC_ne hC_closed hC_conv).eq_resolvent_iff_mem hγ]
  exact VariationalAnalysis.smul_mem_convexNormalCone (inv_nonneg.mpr hγ.le)
    (VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj hC_ne hC_closed hC_conv y)

end Resolvent

/-! ### Weak-Strong Demiclosedness of Maximally Monotone Graphs -/

section Demiclosedness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Weak-strong demiclosedness**: if $A$ is maximally monotone on a real inner product space,
$x_k \rightharpoonup x_0$ weakly, $u_k \to u_0$ strongly, and $u_k \in A(x_k)$ for all $k$, then
$u_0 \in A(x_0)$. -/
theorem IsMaximalMonotone.mem_of_tendsto_toWeakSpace_of_tendsto {A : H → Set H}
    (hA : IsMaximalMonotone A) {x u : ℕ → H} {x₀ u₀ : H}
    (hx : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H x₀)))
    (hu : Tendsto u atTop (𝓝 u₀)) (hmem : ∀ k, u k ∈ A (x k)) :
    u₀ ∈ A x₀ := by
  refine hA.mem_of_monotone fun y v hv ↦ ?_
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hx.isBounded_range_of_toWeakSpace
  let M : ℝ := max 0 C + ‖y‖
  have hbd : ∀ k : ℕ, ‖x k - y‖ ≤ M := fun k ↦
    (norm_sub_le (x k) y).trans <|
      (add_le_add_left (hC (x k) (mem_range_self k)) _).trans
        (add_le_add_left (le_max_right 0 C) _)
  have hnorm_u : Tendsto (fun k ↦ ‖u k - u₀‖) atTop (𝓝 0) := by
    simpa using (hu.sub (tendsto_const_nhds (x := u₀))).norm
  have hterm1 : Tendsto (fun k ↦ ⟪x k - y, u k - u₀⟫_ℝ) atTop (𝓝 0) :=
    squeeze_zero_norm (a := fun k ↦ M * ‖u k - u₀‖)
      (fun k ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hbd k) (norm_nonneg _)))
      (by simpa using hnorm_u.const_mul M)
  have hterm2 : Tendsto (fun k ↦ ⟪x k - y, u₀ - v⟫_ℝ) atTop (𝓝 ⟪x₀ - y, u₀ - v⟫_ℝ) := by
    let f : StrongDual ℝ H := innerSL ℝ (u₀ - v)
    have hsub := ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx) f).sub
      (tendsto_const_nhds (x := ⟪y, u₀ - v⟫_ℝ))
    have heq_f : ∀ z : H, f z - ⟪y, u₀ - v⟫_ℝ = ⟪z - y, u₀ - v⟫_ℝ := fun z ↦ by
      change ⟪u₀ - v, z⟫_ℝ - ⟪y, u₀ - v⟫_ℝ = ⟪z - y, u₀ - v⟫_ℝ
      rw [real_inner_comm z (u₀ - v), inner_sub_left]
    simpa only [heq_f] using hsub
  have hlim : Tendsto (fun k ↦ ⟪x k - y, u k - v⟫_ℝ) atTop (𝓝 ⟪x₀ - y, u₀ - v⟫_ℝ) := by
    have hadd := hterm1.add hterm2
    rw [zero_add] at hadd
    exact hadd.congr fun k ↦ by rw [← inner_add_right, sub_add_sub_cancel]
  exact ge_of_tendsto hlim (Eventually.of_forall fun k ↦ hA.isSetMonotone (hmem k) hv)

/-- **Strong-weak demiclosedness**: if $A$ is maximally monotone on a real inner product space,
$x_k \to x_0$ strongly, $u_k \rightharpoonup u_0$ weakly, and $u_k \in A(x_k)$ for all $k$, then
$u_0 \in A(x_0)$. -/
theorem IsMaximalMonotone.mem_of_tendsto_of_tendsto_toWeakSpace {A : H → Set H}
    (hA : IsMaximalMonotone A) {x u : ℕ → H} {x₀ u₀ : H}
    (hx : Tendsto x atTop (𝓝 x₀))
    (hu : Tendsto (fun k ↦ toWeakSpace ℝ H (u k)) atTop (𝓝 (toWeakSpace ℝ H u₀)))
    (hmem : ∀ k, u k ∈ A (x k)) :
    u₀ ∈ A x₀ :=
  hA.opInv.mem_of_tendsto_toWeakSpace_of_tendsto hu hx hmem

end Demiclosedness

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- The identity operator `ofFun id` is monotone on any real inner product space. -/
theorem isSetMonotone_ofFun_id {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    IsSetMonotone (ofFun (id : H → H)) :=
  isSetMonotone_ofFun_iff.mpr fun _ _ ↦ by simp

/-- On any nontrivial real inner product space, `ofFun (-id)` is not monotone. -/
theorem not_isSetMonotone_ofFun_neg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Nontrivial H] : ¬ IsSetMonotone (ofFun (fun x : H ↦ -x)) := by
  intro h; obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hineq : 0 ≤ ⟪x - 0, -x - (-0)⟫_ℝ := h (x := x) (y := 0) rfl rfl
  simp only [sub_zero, neg_zero, inner_neg_right, real_inner_self_eq_norm_sq, neg_nonneg] at hineq
  linarith [sq_pos_of_pos (norm_pos_iff.mpr hx)]

/-- The identity operator `ofFun id` is maximally monotone on any real inner product space. -/
theorem isMaximalMonotone_ofFun_id {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    IsMaximalMonotone (ofFun (id : H → H)) :=
  isMaximalMonotone_ofFun_of_continuous (isSetMonotone_ofFun_iff.mp isSetMonotone_ofFun_id)
    continuous_id

/-- The empty-graph operator `fun _ ↦ ∅` is vacuously monotone. -/
theorem isSetMonotone_empty {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    IsSetMonotone (fun _ : H ↦ (∅ : Set H)) := fun _ _ _ _ hu ↦ False.elim hu

/-- The empty-graph operator `fun _ ↦ ∅` is not maximally monotone. -/
theorem not_isMaximalMonotone_empty {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    ¬ IsMaximalMonotone (fun _ : H ↦ (∅ : Set H)) := fun h ↦
  let ⟨⟨_, _⟩, hmem⟩ := h.graph_nonempty; False.elim hmem

/-- Nontrivial positive witness for `IsSetMonotone`. -/
theorem exists_nontrivial_isSetMonotone (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ A : H → Set H, (∃ x : H, x ≠ 0 ∧ x ∈ A x) ∧ IsSetMonotone A :=
  let ⟨x, hx⟩ := exists_ne (0 : H)
  ⟨ofFun id, ⟨x, hx, rfl⟩, isSetMonotone_ofFun_id⟩

/-- Nontrivial negative witness for `IsSetMonotone`. -/
theorem exists_nontrivial_not_isSetMonotone (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ A : H → Set H, (graph A).Nonempty ∧ ¬ IsSetMonotone A :=
  ⟨ofFun (fun x : H ↦ -x), ⟨(0, 0), by simp⟩, not_isSetMonotone_ofFun_neg⟩

/-- Nontrivial positive witness for `IsMaximalMonotone`. -/
theorem exists_nontrivial_isMaximalMonotone (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ A : H → Set H, (∃ x : H, x ≠ 0 ∧ x ∈ A x) ∧ IsMaximalMonotone A :=
  let ⟨x, hx⟩ := exists_ne (0 : H)
  ⟨ofFun id, ⟨x, hx, rfl⟩, isMaximalMonotone_ofFun_id⟩

/-- Nontrivial sharpness witness separating `IsSetMonotone` from `IsMaximalMonotone`. -/
theorem exists_nontrivial_isSetMonotone_not_isMaximalMonotone (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ A : H → Set H, (graph A).Nonempty ∧ IsSetMonotone A ∧ ¬ IsMaximalMonotone A := by
  classical
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨fun x ↦ if x = 0 then {0} else ∅, ⟨(0, 0), by simp⟩, ?_, ?_⟩
  · intro x y u v' hu hv'
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp_all
  · intro hmax
    have hvmem : v ∈ (if v = 0 then ({0} : Set H) else ∅) := by
      refine hmax.mem_of_monotone fun y w hw ↦ ?_
      by_cases hy : y = 0
      · subst hy; simp only [↓reduceIte, Set.mem_singleton_iff] at hw; subst hw
        simp
      · simp [hy] at hw
    simp [hv] at hvmem

end Witnesses

end MonotoneOperator
