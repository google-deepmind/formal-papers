module

public import PaperLib.Dynamics.BirkhoffSum.Defs
public import Mathlib.Analysis.Normed.Module.Basic

import PaperLib.Dynamics.BirkhoffSum.Basic
import Mathlib.Dynamics.BirkhoffSum.NormedSpace

/-!
# Invariance, Cohomology, and Structure of Multifractal Birkhoff Level Sets

This module establishes the dynamical, topological, and cohomological structure of single-potential
Birkhoff level sets (`birkhoffLevelSet`) and simultaneous family Birkhoff level sets
(`birkhoffFamilyLevelSet`) for discrete-time dynamical systems $T : X \to X$ and observables
valued in topological $\mathbb{R}$-modules and real normed spaces:

- Pullback identities along semiconjugacies (`Function.Semiconj.birkhoffLevelSet_comp`,
  `Function.Semiconj.birkhoffFamilyLevelSet_comp`), strict preimage invariance, iterate membership
  equivalence, and forward invariance (`preimage_birkhoffLevelSet`,
  `mem_birkhoffLevelSet_apply_iff`, `mem_birkhoffLevelSet_iterate_iff`, `mapsTo_birkhoffLevelSet`,
  `preimage_birkhoffFamilyLevelSet`, `mem_birkhoffFamilyLevelSet_apply_iff`,
  `mem_birkhoffFamilyLevelSet_iterate_iff`, `mapsTo_birkhoffFamilyLevelSet`).
- Pairwise disjointness in Hausdorff codomains (`disjoint_birkhoffLevelSet`,
  `disjoint_birkhoffFamilyLevelSet`) and evaluation on constant potentials
  (`birkhoffLevelSet_const_eq_univ`, `birkhoffLevelSet_const_eq_empty_of_ne`).
- Affine transformation laws (`birkhoffLevelSet_neg`, `birkhoffLevelSet_smul`,
  `birkhoffLevelSet_add_const`) and invariance under addition of bounded dynamical coboundaries
  (`birkhoffLevelSet_coboundary_zero_of_isBounded_range`,
  `birkhoffLevelSet_coboundary_zero_of_norm_le`,
  `birkhoffLevelSet_add_coboundary_of_isBounded_range`,
  `birkhoffLevelSet_add_coboundary_of_norm_le`).
- Membership of fixed and periodic points (`Function.IsFixedPt.mem_birkhoffLevelSet`,
  `Function.IsPeriodicPt.mem_birkhoffLevelSet`), factor and additive potentials on product
  dynamical systems (`birkhoffLevelSet_prod_fst`, `birkhoffLevelSet_prod_snd`,
  `birkhoffLevelSet_prod_subset_prod_add`), closedness under $1$-Lipschitz maps and uniformly
  continuous observables (`isClosed_birkhoffLevelSet`), and nonlinear quadratic separation
  witnesses on $\mathbb{R}$ (`one_mem_birkhoffLevelSet_sq`, `zero_notMem_birkhoffLevelSet_sq`,
  `one_mem_birkhoffFamilyLevelSet_sq`, `zero_notMem_birkhoffFamilyLevelSet_sq`).

## Main declarations

- `Function.Semiconj.birkhoffLevelSet_comp`, `Function.Semiconj.birkhoffFamilyLevelSet_comp`:
  semiconjugacy pullback formulas for Birkhoff level sets.
- `preimage_birkhoffLevelSet`, `mem_birkhoffLevelSet_iterate_iff`, `mapsTo_birkhoffLevelSet`,
  `preimage_birkhoffFamilyLevelSet`, `mem_birkhoffFamilyLevelSet_iterate_iff`,
  `mapsTo_birkhoffFamilyLevelSet`: strict and forward $T$-invariance of single-potential and
  simultaneous family level sets.
- `disjoint_birkhoffLevelSet`, `disjoint_birkhoffFamilyLevelSet`,
  `birkhoffLevelSet_const_eq_univ`, `birkhoffLevelSet_const_eq_empty_of_ne`: pairwise disjointness
  in Hausdorff spaces and constant-observable level sets.
- `birkhoffLevelSet_neg`, `birkhoffLevelSet_smul`, `birkhoffLevelSet_add_const`,
  `birkhoffLevelSet_coboundary_zero_of_isBounded_range`,
  `birkhoffLevelSet_add_coboundary_of_isBounded_range`: affine and bounded-coboundary
  transformations of Birkhoff level sets.
- `Function.IsFixedPt.mem_birkhoffLevelSet`, `Function.IsPeriodicPt.mem_birkhoffLevelSet`,
  `birkhoffLevelSet_prod_fst`, `birkhoffLevelSet_prod_snd`,
  `birkhoffLevelSet_prod_subset_prod_add`, `isClosed_birkhoffLevelSet`: fixed and periodic orbits,
  Cartesian product systems, and topological closedness under non-expansive dynamics.
- `one_mem_birkhoffLevelSet_sq`, `zero_notMem_birkhoffLevelSet_sq`,
  `one_mem_birkhoffFamilyLevelSet_sq`, `zero_notMem_birkhoffFamilyLevelSet_sq`: nonlinear
  quadratic separation witnesses on $\mathbb{R}$.

## References

* Matias Alvarado, Nicolás Arévalo-Hurtado, *The Lyapunov spectrum for Schneider map on
  $p\mathbb{Z}_p$*, arXiv:2601.05915 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set
open scoped Topology

section TopologicalModule

variable {X E : Type*} [AddCommMonoid E] [TopologicalSpace E] [Module ℝ E]

/-- Under a semiconjugacy $\pi : X \to Y$ from $T$ to $S$, the Birkhoff level set of
$\psi \circ \pi$ under $T$ at level $\alpha$ equals the preimage under $\pi$ of the Birkhoff level
set of $\psi$ under $S$ at level $\alpha$. -/
theorem Function.Semiconj.birkhoffLevelSet_comp {Y : Type*} {π : X → Y} {T : X → X} {S : Y → Y}
    (hπ : Function.Semiconj π T S) (ψ : Y → E) (α : E) :
    birkhoffLevelSet T (ψ ∘ π) α = π ⁻¹' birkhoffLevelSet S ψ α := by
  ext x
  simp only [mem_birkhoffLevelSet, mem_preimage, hπ.birkhoffAverage_comp_apply ℝ]

/-- Under a semiconjugacy $\pi : X \to Y$ from $T$ to $S$, the simultaneous Birkhoff family level
set of $(\psi_i \circ \pi)_{i \in \iota}$ under $T$ equals the preimage under $\pi$ of the family
level set of $(\psi_i)_{i \in \iota}$ under $S$. -/
theorem Function.Semiconj.birkhoffFamilyLevelSet_comp {Y ι : Type*} {π : X → Y} {T : X → X}
    {S : Y → Y} (hπ : Function.Semiconj π T S) (ψ : ι → Y → E) (α : ι → E) :
    birkhoffFamilyLevelSet T (fun i ↦ ψ i ∘ π) α = π ⁻¹' birkhoffFamilyLevelSet S ψ α := by
  ext x
  simp only [mem_birkhoffFamilyLevelSet, mem_preimage, hπ.birkhoffAverage_comp_apply ℝ]

/-- In any topological $\mathbb{R}$-module $E$, the Birkhoff level set of a constant observable
$x \mapsto c$ at level $c$ is the entire space `Set.univ`. -/
@[simp]
theorem birkhoffLevelSet_const_eq_univ (T : X → X) (c : E) :
    birkhoffLevelSet T (fun _ ↦ c) c = Set.univ := by
  ext x
  simp only [mem_birkhoffLevelSet, mem_univ, iff_true]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact (birkhoffAverage_const_apply ℝ T c (Nat.cast_ne_zero.mpr hn) x).symm

/-- Every fixed point $x$ of $T : X \to X$ belongs to the Birkhoff level set of any observable
$\varphi : X \to E$ valued in a topological $\mathbb{R}$-module at level $\varphi(x)$. -/
theorem Function.IsFixedPt.mem_birkhoffLevelSet {T : X → X} {x : X} (hx : Function.IsFixedPt T x)
    (φ : X → E) : x ∈ birkhoffLevelSet T φ (φ x) :=
  _root_.mem_birkhoffLevelSet.mpr (hx.tendsto_birkhoffAverage ℝ φ)

/-- On a product dynamical system `Prod.map f g`, the Birkhoff level set of an observable pulled
back from the first factor coincides with the Cartesian product `birkhoffLevelSet f φ α ×ˢ univ`. -/
@[simp]
theorem birkhoffLevelSet_prod_fst {Y : Type*} (f : X → X) (g : Y → Y) (φ : X → E) (α : E) :
    birkhoffLevelSet (Prod.map f g) (fun q ↦ φ q.1) α =
      birkhoffLevelSet f φ α ×ˢ (Set.univ : Set Y) := by
  ext ⟨x, y⟩
  simp

/-- On a product dynamical system `Prod.map f g`, the Birkhoff level set of an observable pulled
back from the second factor coincides with the Cartesian product
`univ ×ˢ birkhoffLevelSet g ψ β`. -/
@[simp]
theorem birkhoffLevelSet_prod_snd {Y : Type*} (f : X → X) (g : Y → Y) (ψ : Y → E) (β : E) :
    birkhoffLevelSet (Prod.map f g) (fun q ↦ ψ q.2) β =
      (Set.univ : Set X) ×ˢ birkhoffLevelSet g ψ β := by
  ext ⟨x, y⟩
  simp

end TopologicalModule

section ContinuousSMulModule

variable {X E : Type*} [AddCommMonoid E] [TopologicalSpace E] [Module ℝ E] [ContinuousSMul ℝ E]

/-- Scaling an observable and its target level by the same nonzero real scalar $c \ne 0$ leaves
the Birkhoff level set unchanged: $L_T(c \cdot \varphi, c \cdot \alpha) = L_T(\varphi, \alpha)$. -/
theorem birkhoffLevelSet_smul (T : X → X) {c : ℝ} (hc : c ≠ 0) (φ : X → E) (α : E) :
    birkhoffLevelSet T (fun x ↦ c • φ x) (c • α) = birkhoffLevelSet T φ α := by
  ext x
  simp only [mem_birkhoffLevelSet, birkhoffAverage_smul_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ h.const_smul c⟩
  simpa only [inv_smul_smul₀ hc] using h.const_smul c⁻¹

end ContinuousSMulModule

section ContinuousAddModule

variable {X Y E : Type*} [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E] [Module ℝ E]

/-- On a product dynamical system `Prod.map f g` with values in a topological $\mathbb{R}$-module
with continuous addition, the Cartesian product of factor Birkhoff level sets is contained in the
level set of the sum observable $(x, y) \mapsto \varphi(x) + \psi(y)$ at level $\alpha + \beta$. -/
theorem birkhoffLevelSet_prod_subset_prod_add (f : X → X) (g : Y → Y) (φ : X → E) (ψ : Y → E)
    (α β : E) :
    birkhoffLevelSet f φ α ×ˢ birkhoffLevelSet g ψ β ⊆
      birkhoffLevelSet (Prod.map f g) (fun q ↦ φ q.1 + ψ q.2) (α + β) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  rw [mem_birkhoffLevelSet]
  simp only [birkhoffAverage_prod_add]
  exact (mem_birkhoffLevelSet.mp hx).add (mem_birkhoffLevelSet.mp hy)

end ContinuousAddModule

section HausdorffModule

variable {X E : Type*} [AddCommMonoid E] [TopologicalSpace E] [T2Space E] [Module ℝ E]

/-- In a Hausdorff topological $\mathbb{R}$-module $E$, single-potential Birkhoff level sets at
distinct target levels $\alpha \ne \beta$ are disjoint. -/
theorem disjoint_birkhoffLevelSet {T : X → X} {φ : X → E} {α β : E} (h : α ≠ β) :
    Disjoint (birkhoffLevelSet T φ α) (birkhoffLevelSet T φ β) :=
  disjoint_left.mpr fun _ hxα hxβ ↦
    h (tendsto_nhds_unique (mem_birkhoffLevelSet.mp hxα) (mem_birkhoffLevelSet.mp hxβ))

/-- In a Hausdorff topological $\mathbb{R}$-module $E$, simultaneous family Birkhoff level sets at
distinct target profiles $\alpha \ne \beta$ are disjoint. -/
theorem disjoint_birkhoffFamilyLevelSet {ι : Type*} {T : X → X} {φ : ι → X → E} {α β : ι → E}
    (h : α ≠ β) : Disjoint (birkhoffFamilyLevelSet T φ α) (birkhoffFamilyLevelSet T φ β) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  refine disjoint_left.mpr fun x hxα hxβ ↦ hi ?_
  exact tendsto_nhds_unique (mem_birkhoffFamilyLevelSet.mp hxα i)
    (mem_birkhoffFamilyLevelSet.mp hxβ i)

/-- In a Hausdorff topological $\mathbb{R}$-module $E$, the Birkhoff level set of a constant
observable $x \mapsto c$ at any distinct target level $d$ with $c \ne d$ is empty. -/
theorem birkhoffLevelSet_const_eq_empty_of_ne (T : X → X) {c d : E} (h : c ≠ d) :
    birkhoffLevelSet T (fun _ ↦ c) d = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  have hc : x ∈ birkhoffLevelSet T (fun _ ↦ c) c := by simp
  exact disjoint_left.mp (disjoint_birkhoffLevelSet h) hc hx

end HausdorffModule

section ContinuousNegModule

variable {X E : Type*} [AddCommGroup E] [TopologicalSpace E] [ContinuousNeg E] [Module ℝ E]

/-- Negating the observable negates the target level:
$L_T(-\varphi, \alpha) = L_T(\varphi, -\alpha)$. -/
@[simp]
theorem birkhoffLevelSet_neg (T : X → X) (φ : X → E) (α : E) :
    birkhoffLevelSet T (fun x ↦ -φ x) α = birkhoffLevelSet T φ (-α) := by
  ext x
  simp only [mem_birkhoffLevelSet]
  have hneg : (fun n ↦ birkhoffAverage ℝ T (fun y ↦ -φ y) n x) =
      fun n ↦ -birkhoffAverage ℝ T φ n x := by
    ext n
    exact birkhoffAverage_neg_apply n x
  rw [hneg]
  exact ⟨fun h ↦ by simpa only [neg_neg] using h.neg, fun h ↦ by simpa only [neg_neg] using h.neg⟩

end ContinuousNegModule

section TopologicalAddGroupModule

variable {X E : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [Module ℝ E]

/-- Translating both an observable and its target level by a constant vector $c \in E$ leaves the
Birkhoff level set unchanged: $L_T(\varphi + c, \alpha + c) = L_T(\varphi, \alpha)$. -/
@[simp]
theorem birkhoffLevelSet_add_const (T : X → X) (φ : X → E) (c α : E) :
    birkhoffLevelSet T (fun x ↦ φ x + c) (α + c) = birkhoffLevelSet T φ α := by
  ext x
  simp only [mem_birkhoffLevelSet]
  have hc : Tendsto (fun n ↦ birkhoffAverage ℝ T (fun _ : X ↦ c) n x) atTop (𝓝 c) := by
    have hmem : x ∈ birkhoffLevelSet T (fun _ : X ↦ c) c := by simp
    exact mem_birkhoffLevelSet.mp hmem
  have hadd : (fun n ↦ birkhoffAverage ℝ T (fun y ↦ φ y + c) n x) =
      fun n ↦ birkhoffAverage ℝ T φ n x + birkhoffAverage ℝ T (fun _ : X ↦ c) n x := by
    ext n
    exact birkhoffAverage_add_apply ℝ n x
  rw [hadd]
  exact ⟨fun h ↦ by simpa only [add_sub_cancel_right] using h.sub hc, fun h ↦ h.add hc⟩

end TopologicalAddGroupModule

section TopologicalVectorSpace

variable {X E : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [Module ℝ E] [ContinuousSMul ℝ E]

/-- In a topological $\mathbb{R}$-vector space $E$, every single-potential Birkhoff level set is
strictly $T$-invariant under preimages: $T^{-1}(L_T(\varphi, \alpha)) = L_T(\varphi, \alpha)$. -/
@[simp, grind =]
theorem preimage_birkhoffLevelSet (T : X → X) (φ : X → E) (α : E) :
    T ⁻¹' birkhoffLevelSet T φ α = birkhoffLevelSet T φ α := by
  ext x
  simp only [mem_preimage, mem_birkhoffLevelSet, tendsto_birkhoffAverage_apply_iff]

/-- In a topological $\mathbb{R}$-vector space $E$, $T(x)$ belongs to `birkhoffLevelSet T φ α` if
and only if $x$ belongs to `birkhoffLevelSet T φ α`. -/
theorem mem_birkhoffLevelSet_apply_iff {T : X → X} {φ : X → E} {α : E} {x : X} :
    T x ∈ birkhoffLevelSet T φ α ↔ x ∈ birkhoffLevelSet T φ α := by
  simp only [mem_birkhoffLevelSet, tendsto_birkhoffAverage_apply_iff]

/-- In a topological $\mathbb{R}$-vector space $E$, any forward iterate $T^k(x)$ belongs to
`birkhoffLevelSet T φ α` if and only if $x$ belongs to `birkhoffLevelSet T φ α`. -/
theorem mem_birkhoffLevelSet_iterate_iff {T : X → X} {φ : X → E} {α : E} (k : ℕ) {x : X} :
    T^[k] x ∈ birkhoffLevelSet T φ α ↔ x ∈ birkhoffLevelSet T φ α := by
  simp only [mem_birkhoffLevelSet, tendsto_birkhoffAverage_iterate_iff]

/-- In a topological $\mathbb{R}$-vector space $E$, every single-potential Birkhoff level set is
forward-invariant under $T$. -/
theorem mapsTo_birkhoffLevelSet (T : X → X) (φ : X → E) (α : E) :
    Set.MapsTo T (birkhoffLevelSet T φ α) (birkhoffLevelSet T φ α) :=
  fun _ hx ↦ mem_birkhoffLevelSet_apply_iff.mpr hx

/-- In a topological $\mathbb{R}$-vector space $E$, every simultaneous family Birkhoff level set is
strictly $T$-invariant under preimages. -/
@[simp, grind =]
theorem preimage_birkhoffFamilyLevelSet {ι : Type*} (T : X → X) (φ : ι → X → E) (α : ι → E) :
    T ⁻¹' birkhoffFamilyLevelSet T φ α = birkhoffFamilyLevelSet T φ α := by
  ext x
  simp only [mem_preimage, mem_birkhoffFamilyLevelSet, tendsto_birkhoffAverage_apply_iff]

/-- In a topological $\mathbb{R}$-vector space $E$, $T(x)$ belongs to
`birkhoffFamilyLevelSet T φ α` if and only if $x$ belongs to `birkhoffFamilyLevelSet T φ α`. -/
theorem mem_birkhoffFamilyLevelSet_apply_iff {ι : Type*} {T : X → X} {φ : ι → X → E}
    {α : ι → E} {x : X} :
    T x ∈ birkhoffFamilyLevelSet T φ α ↔ x ∈ birkhoffFamilyLevelSet T φ α := by
  simp only [mem_birkhoffFamilyLevelSet, tendsto_birkhoffAverage_apply_iff]

/-- In a topological $\mathbb{R}$-vector space $E$, any forward iterate $T^k(x)$ belongs to
`birkhoffFamilyLevelSet T φ α` if and only if $x$ belongs to `birkhoffFamilyLevelSet T φ α`. -/
theorem mem_birkhoffFamilyLevelSet_iterate_iff {ι : Type*} {T : X → X} {φ : ι → X → E}
    {α : ι → E} (k : ℕ) {x : X} :
    T^[k] x ∈ birkhoffFamilyLevelSet T φ α ↔ x ∈ birkhoffFamilyLevelSet T φ α := by
  simp only [mem_birkhoffFamilyLevelSet, tendsto_birkhoffAverage_iterate_iff]

/-- In a topological $\mathbb{R}$-vector space $E$, every simultaneous family Birkhoff level set is
forward-invariant under $T$. -/
theorem mapsTo_birkhoffFamilyLevelSet {ι : Type*} (T : X → X) (φ : ι → X → E) (α : ι → E) :
    Set.MapsTo T (birkhoffFamilyLevelSet T φ α) (birkhoffFamilyLevelSet T φ α) :=
  fun _ hx ↦ mem_birkhoffFamilyLevelSet_apply_iff.mpr hx

end TopologicalVectorSpace

section SeminormedSpace

variable {X E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a real seminormed space $E$, the $0$-level set of the dynamical coboundary
$x \mapsto u(T x) - u(x)$ of any map $u : X \to E$ with bounded range is `Set.univ`. -/
theorem birkhoffLevelSet_coboundary_zero_of_isBounded_range (T : X → X) {u : X → E}
    (hu : Bornology.IsBounded (Set.range u)) :
    birkhoffLevelSet T (fun x ↦ u (T x) - u x) 0 = Set.univ := by
  ext x
  simp only [mem_birkhoffLevelSet, mem_univ, iff_true]
  exact tendsto_birkhoffAverage_coboundary_of_isBounded_range T hu x

/-- In a real seminormed space $E$, the $0$-level set of the dynamical coboundary
$x \mapsto u(T x) - u(x)$ of any uniformly norm-bounded map $\|u(x)\| \le M$ is `Set.univ`. -/
theorem birkhoffLevelSet_coboundary_zero_of_norm_le (T : X → X) {u : X → E} {M : ℝ}
    (hu : ∀ x, ‖u x‖ ≤ M) :
    birkhoffLevelSet T (fun x ↦ u (T x) - u x) 0 = Set.univ := by
  ext x
  simp only [mem_birkhoffLevelSet, mem_univ, iff_true]
  exact tendsto_birkhoffAverage_coboundary_of_norm_le T hu x

/-- In a real seminormed space $E$, adding the dynamical coboundary $x \mapsto u(T x) - u(x)$ of
any map $u : X \to E$ with bounded range leaves every Birkhoff level set unchanged. -/
theorem birkhoffLevelSet_add_coboundary_of_isBounded_range (T : X → X) (φ : X → E) {u : X → E}
    (hu : Bornology.IsBounded (Set.range u)) (α : E) :
    birkhoffLevelSet T (fun x ↦ φ x + (u (T x) - u x)) α = birkhoffLevelSet T φ α := by
  ext x
  simp only [mem_birkhoffLevelSet]
  have hcob := tendsto_birkhoffAverage_coboundary_of_isBounded_range T hu x
  have hadd : (fun n ↦ birkhoffAverage ℝ T (fun y ↦ φ y + (u (T y) - u y)) n x) =
      fun n ↦ birkhoffAverage ℝ T φ n x + birkhoffAverage ℝ T (fun y ↦ u (T y) - u y) n x := by
    ext n
    exact birkhoffAverage_add_apply ℝ n x
  rw [hadd]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [add_sub_cancel_right, sub_zero] using h.sub hcob
  · simpa only [add_zero] using h.add hcob

/-- In a real seminormed space $E$, adding the dynamical coboundary $x \mapsto u(T x) - u(x)$ of
any uniformly norm-bounded map $\|u(x)\| \le M$ leaves every Birkhoff level set unchanged. -/
theorem birkhoffLevelSet_add_coboundary_of_norm_le (T : X → X) (φ : X → E) {u : X → E} {M : ℝ}
    (hu : ∀ x, ‖u x‖ ≤ M) (α : E) :
    birkhoffLevelSet T (fun x ↦ φ x + (u (T x) - u x)) α = birkhoffLevelSet T φ α :=
  birkhoffLevelSet_add_coboundary_of_isBounded_range T φ
    (isBounded_iff_forall_norm_le.mpr ⟨M, by rintro _ ⟨y, rfl⟩; exact hu y⟩) α

/-- Every periodic point $x$ of positive period $0 < p$ under $T : X \to X$ belongs to the
Birkhoff level set of any observable $\varphi : X \to E$ valued in a real seminormed space at its
period average `birkhoffAverage ℝ T φ p x`. -/
theorem Function.IsPeriodicPt.mem_birkhoffLevelSet {T : X → X} {x : X} {p : ℕ}
    (hx : Function.IsPeriodicPt T p x) (hp : 0 < p) (φ : X → E) :
    x ∈ birkhoffLevelSet T φ (birkhoffAverage ℝ T φ p x) :=
  _root_.mem_birkhoffLevelSet.mpr (hx.tendsto_birkhoffAverage hp φ)

end SeminormedSpace

section LipschitzClosed

variable {X E : Type*} [PseudoEMetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If $T : X \to X$ is $1$-Lipschitz on a pseudo-extended-metric space $X$ and $\varphi : X \to E$
is a uniformly continuous observable into a real normed space $E$, then every Birkhoff level set
`birkhoffLevelSet T φ α` is closed in $X$. -/
theorem isClosed_birkhoffLevelSet {T : X → X} {φ : X → E} (hT : LipschitzWith 1 T)
    (hφ : UniformContinuous φ) (α : E) : IsClosed (birkhoffLevelSet T φ α) := by
  have h_eq : birkhoffLevelSet T φ α =
      {x : X | Tendsto (fun n ↦ birkhoffAverage ℝ T φ n x) atTop (𝓝 α)} := by
    ext x
    simp
  rw [h_eq]
  exact isClosed_setOfPred_tendsto_birkhoffAverage ℝ hT hφ continuous_const

end LipschitzClosed

section QuadraticWitnesses

/-- Nonlinear separation witness on $\mathbb{R}$: under $T(x) = x^2$, the fixed point $1$ belongs
to the Birkhoff level set of $\varphi(x) = 2x + 1$ at target level $3$. -/
theorem one_mem_birkhoffLevelSet_sq :
    (1 : ℝ) ∈ birkhoffLevelSet (fun x : ℝ ↦ x ^ 2) (fun x : ℝ ↦ 2 * x + 1) 3 := by
  have hfix : IsFixedPt (fun x : ℝ ↦ x ^ 2) (1 : ℝ) := by simp [IsFixedPt]
  have hmem := hfix.mem_birkhoffLevelSet (fun x : ℝ ↦ 2 * x + 1)
  norm_num at hmem
  exact hmem

/-- Nonlinear separation witness on $\mathbb{R}$: under $T(x) = x^2$, the fixed point $0$ does not
belong to the Birkhoff level set of $\varphi(x) = 2x + 1$ at target level $3$. -/
theorem zero_notMem_birkhoffLevelSet_sq :
    (0 : ℝ) ∉ birkhoffLevelSet (fun x : ℝ ↦ x ^ 2) (fun x : ℝ ↦ 2 * x + 1) 3 := by
  have hfix : IsFixedPt (fun x : ℝ ↦ x ^ 2) (0 : ℝ) := by simp [IsFixedPt]
  have h0 : (0 : ℝ) ∈ birkhoffLevelSet (fun x : ℝ ↦ x ^ 2) (fun x : ℝ ↦ 2 * x + 1) 1 := by
    have hmem := hfix.mem_birkhoffLevelSet (fun x : ℝ ↦ 2 * x + 1)
    norm_num at hmem
    exact hmem
  exact disjoint_left.mp (disjoint_birkhoffLevelSet (by norm_num : (1 : ℝ) ≠ 3)) h0

/-- Nonlinear separation witness for `birkhoffFamilyLevelSet` on $\mathbb{R}$ under $T(x) = x^2$:
the point $1$ belongs to the `Bool`-indexed family level set of $(2x + 1, x)$ at target $(3, 1)$. -/
theorem one_mem_birkhoffFamilyLevelSet_sq :
    (1 : ℝ) ∈ birkhoffFamilyLevelSet (fun x : ℝ ↦ x ^ 2)
      (fun (b : Bool) (x : ℝ) ↦ if b then 2 * x + 1 else x)
      (fun (b : Bool) ↦ if b then 3 else 1) := by
  rw [mem_birkhoffFamilyLevelSet]
  intro b
  have hfix : IsFixedPt (fun x : ℝ ↦ x ^ 2) (1 : ℝ) := by simp [IsFixedPt]
  cases b
  · simpa using mem_birkhoffLevelSet.mp (hfix.mem_birkhoffLevelSet (fun x : ℝ ↦ x))
  · simpa using mem_birkhoffLevelSet.mp one_mem_birkhoffLevelSet_sq

/-- Nonlinear separation witness for `birkhoffFamilyLevelSet` on $\mathbb{R}$ under $T(x) = x^2$:
the point $0$ does not belong to the `Bool`-indexed family level set of $(2x + 1, x)$ at target
$(3, 1)$. -/
theorem zero_notMem_birkhoffFamilyLevelSet_sq :
    (0 : ℝ) ∉ birkhoffFamilyLevelSet (fun x : ℝ ↦ x ^ 2)
      (fun (b : Bool) (x : ℝ) ↦ if b then 2 * x + 1 else x)
      (fun (b : Bool) ↦ if b then 3 else 1) := by
  rw [mem_birkhoffFamilyLevelSet]
  intro h
  exact zero_notMem_birkhoffLevelSet_sq (mem_birkhoffLevelSet.mpr (by simpa using h true))

end QuadraticWitnesses
