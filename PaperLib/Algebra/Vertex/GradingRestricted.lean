module

public import PaperLib.Algebra.Vertex.Conformal
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Dual.Basis

import Mathlib.Algebra.Polynomial.Basis

/-!
# Grading-Restricted Vertex Algebras, Dual-Basis Contractions, Shuffles, and Coboundaries

Reusable algebraic and combinatorial foundations for vertex operator algebra cohomology, invariant
bilinear pairings, and configuration-space correlation functions on `TauCeti.FormalVertexAxioms`:

1. **Grading-restricted vertex algebras** (`TauCeti.FormalVertexAxioms.IsGradingRestricted`):
   axiomatizes $V = \bigoplus_{n \in \mathbb{Z}} V_{(n)}$ with finite-dimensional $L_0$-eigenspaces
   truncated from below, $\lvert 0 \rangle \in V_{(0)}$, and $u_{(k)} v \in V_{(m+n-k-1)}$, proving
   $L_0 \lvert 0 \rangle = 0$, $T(V_{(n)}) \subseteq V_{(n+1)}$, global $[L_0, u_{(k)}]$ commutator
   formulas across all $v \in V$, characteristic-zero eigenspace recovery, and `HasConformalWeight`.
2. **$L_0$-symmetric bilinear forms & dual-basis contraction** (`LinearMap.BilinForm`):
   `IsL0Symmetric`, orthogonality of distinct eigenspaces, and basis-independent `dualContraction`
   with `dualContraction_eq_sum`, basis independence, linearity, adjoint/trace, and scalar formulas.
3. **Shuffles & complex configuration spaces** (`Equiv.Perm`, `Complex`):
   `IsShuffle`, `shuffles`, `invShuffles` (`#(shuffles l s) = l.choose s` for `s ≤ l`), open
   `Complex.configSpace`, and `IsShuffleAlternating` with module closure and `(2, 1)` swap symmetry.
4. **Cosimplicial coboundary operator** (`TauCeti.cosimplicialCoboundary`):
   $\delta^n = \sum_{i=0}^{n+1} (-1)^i d^i$ satisfying $\delta^{n+1} \circ \delta^n = 0$.
5. **Non-vacuity & separation witnesses**: grading-restricted witnesses on $\mathbb{C}$ and
   $\mathbb{C}[X]$ (Euler grading), negative witness on $\mathbb{C}[X]$ (trivial grading), and
   separation witnesses for `IsShuffleAlternating`.

## Main declarations

- `TauCeti.FormalVertexAxioms.IsGradingRestricted`: `L0_vacuum`, `translation_mem`,
  `L0_ncoeff_apply`, `commutator_L0_ncoeff`, `lie_L0_ncoeff`, `mem_weight_iff`,
  `hasConformalWeight`.
- `LinearMap.BilinForm`: `IsL0Symmetric`, `IsL0Symmetric.apply_eq_zero_of_ne`,
  `IsL0Symmetric.apply_eq_zero_of_intCast_ne`, `apply_dualBasis_left_self`,
  `apply_dualBasis_left_of_ne`, `apply_dualBasis_right_self`, `apply_dualBasis_right_of_ne`,
  `dualContraction`, `dualContraction_eq_sum`, `dualContraction_basis_independent`,
  `dualContraction_mul_apply`, `dualContraction_comp_eq_trace`.
- `Equiv.Perm` & `Complex`: `IsShuffle`, `shuffles`, `invShuffles`, `card_shuffles`,
  `card_invShuffles`, `card_invShuffles_six_two_ne`, `Complex.configSpace`, `isOpen_configSpace`,
  `perm_mem_configSpace`, `smul_mem_configSpace`, `add_const_mem_configSpace`,
  `IsShuffleAlternating`, `isShuffleAlternating_two_one_iff`.
- `TauCeti.cosimplicialCoboundary`, `cosimplicialCoboundary_apply`,
  `cosimplicialCoboundary_comp_eq_zero`, `isGradingRestricted_zero_derivation_complex`,
  `isGradingRestricted_euler_polynomial_complex`,
  `not_isGradingRestricted_trivial_polynomial_complex`.

## References

* A. Zuevsky, *Product-type classes for vertex algebra cohomology of foliations on complex
  curves*, arXiv:2106.06538 (2021) (source licensed under CC0 1.0).
-/

public section

open Finset
open scoped DirectSum VertexOperator

/-! ### 1. Grading-restricted vertex algebras -/

namespace TauCeti.FormalVertexAxioms

attribute [local instance 100] LieRing.ofAssociativeRing

section GradingRestricted

variable {R V : Type*} [Field R] [AddCommGroup V] [Module R V]

/-- A formal vertex algebra `va` over a field `R` is **grading-restricted** with respect to
`L0 : V →ₗ[R] V` and `weight : ℤ → Submodule R V` if `V` is the internal direct sum of
finite-dimensional `L0`-eigenspaces truncated from below, `va.vacuum ∈ weight 0`, and
`((va.field u)[[k]]) v ∈ weight (m + n - k - 1)` for `u ∈ weight m` and `v ∈ weight n`. -/
structure IsGradingRestricted (va : FormalVertexAxioms R V) (L0 : V →ₗ[R] V)
    (weight : ℤ → Submodule R V) : Prop where
  /-- `V` decomposes as the internal direct sum of `weight n` (`n : ℤ`). -/
  isInternal : DirectSum.IsInternal weight
  /-- On `weight n`, `L0` acts as scalar multiplication by `(n : R)`. -/
  eigenspace : ∀ (n : ℤ) {v : V}, v ∈ weight n → L0 v = (n : R) • v
  /-- Lower truncation: `weight n = ⊥` for all sufficiently negative `n`. -/
  lowerTrunc : ∃ N : ℤ, ∀ n < N, weight n = ⊥
  /-- Every weight subspace `weight n` is finite-dimensional over `R`. -/
  finiteDim : ∀ n : ℤ, Module.Finite R (weight n)
  /-- The vacuum vector lies in weight `0`. -/
  vacuum_mem : va.vacuum ∈ weight 0
  /-- Mode grading shift: `u_(k) v ∈ weight (m + n - k - 1)` for homogeneous `u, v`. -/
  ncoeff_mem : ∀ {m n : ℤ} (k : ℤ) {u v : V},
    u ∈ weight m → v ∈ weight n → ((va.field u)[[k]]) v ∈ weight (m + n - k - 1)

/-- Explicit characterization of `TauCeti.FormalVertexAxioms.IsGradingRestricted`. -/
theorem isGradingRestricted_iff {va : FormalVertexAxioms R V} {L0 : V →ₗ[R] V}
    {weight : ℤ → Submodule R V} :
    va.IsGradingRestricted L0 weight ↔
      DirectSum.IsInternal weight ∧
      (∀ (n : ℤ) {v : V}, v ∈ weight n → L0 v = (n : R) • v) ∧
      (∃ N : ℤ, ∀ n < N, weight n = ⊥) ∧ (∀ n : ℤ, Module.Finite R (weight n)) ∧
      va.vacuum ∈ weight 0 ∧
      (∀ {m n : ℤ} (k : ℤ) {u v : V},
        u ∈ weight m → v ∈ weight n → ((va.field u)[[k]]) v ∈ weight (m + n - k - 1)) :=
  ⟨fun h ↦ ⟨h.isInternal, h.eigenspace, h.lowerTrunc, h.finiteDim, h.vacuum_mem, h.ncoeff_mem⟩,
   fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

namespace IsGradingRestricted

variable {va : FormalVertexAxioms R V} {L0 : V →ₗ[R] V} {weight : ℤ → Submodule R V}

/-- The grading operator `L0` annihilates the vacuum vector `va.vacuum`. -/
theorem L0_vacuum (h : va.IsGradingRestricted L0 weight) : L0 va.vacuum = 0 := by
  simpa using h.eigenspace 0 h.vacuum_mem

/-- Translation raises weights by `+1`: `v ∈ weight n → va.translation v ∈ weight (n + 1)`. -/
theorem translation_mem (h : va.IsGradingRestricted L0 weight) {n : ℤ} {v : V}
    (hv : v ∈ weight n) : va.translation v ∈ weight (n + 1) := by
  rw [va.translation_apply]
  have hmem := h.ncoeff_mem (-2) hv h.vacuum_mem
  rwa [show n + 0 - (-2) - 1 = n + 1 by omega] at hmem

/-- Action of `L0` on `va.translation v` for a homogeneous element `v ∈ weight n`. -/
theorem L0_translation_apply (h : va.IsGradingRestricted L0 weight) {n : ℤ} {v : V}
    (hv : v ∈ weight n) : L0 (va.translation v) = ((n + 1 : ℤ) : R) • va.translation v :=
  h.eigenspace (n + 1) (h.translation_mem hv)

/-- For `u ∈ weight m` and `v ∈ weight n`, `L0 (u_(k) v) = (m + n - k - 1) • u_(k) v`. -/
theorem L0_ncoeff_apply (h : va.IsGradingRestricted L0 weight) {m n : ℤ} (k : ℤ) {u v : V}
    (hu : u ∈ weight m) (hv : v ∈ weight n) :
    L0 (((va.field u)[[k]]) v) = ((m + n - k - 1 : ℤ) : R) • ((va.field u)[[k]]) v :=
  h.eigenspace (m + n - k - 1) (h.ncoeff_mem k hu hv)

/-- Global commutator identity `[L0, u_(k)] v = (m - k - 1) u_(k) v` for `u ∈ weight m` and **all**
`v : V`, proved via the internal direct-sum decomposition of `V`. -/
theorem commutator_L0_ncoeff (h : va.IsGradingRestricted L0 weight) {m : ℤ} (k : ℤ) {u : V}
    (hu : u ∈ weight m) (v : V) :
    L0 (((va.field u)[[k]]) v) - ((va.field u)[[k]]) (L0 v) =
      ((m - k - 1 : ℤ) : R) • ((va.field u)[[k]]) v := by
  let D : V →ₗ[R] V :=
    L0 ∘ₗ (va.field u)[[k]] - (va.field u)[[k]] ∘ₗ L0 - ((m - k - 1 : ℤ) : R) • (va.field u)[[k]]
  suffices hv : v ∈ LinearMap.ker D by simpa [D, sub_eq_zero] using LinearMap.mem_ker.mp hv
  have htop : (⊤ : Submodule R V) ≤ LinearMap.ker D := by
    rw [← h.isInternal.submodule_iSup_eq_top]
    refine iSup_le fun n w hw ↦ LinearMap.mem_ker.mpr ?_
    simp only [D, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply]
    rw [h.L0_ncoeff_apply k hu hw, h.eigenspace n hw, map_smul, ← sub_smul, ← sub_smul]
    have hscalar : ((m + n - k - 1 : ℤ) : R) - (n : R) - ((m - k - 1 : ℤ) : R) = 0 := by
      push_cast; ring
    rw [hscalar, zero_smul]
  exact htop Submodule.mem_top

/-- Operator Lie-bracket form `⁅L0, (va.field u)[[k]]⁆ = ((m - k - 1 : ℤ) : R) • (va.field u)[[k]]`
for `u ∈ weight m`. -/
theorem lie_L0_ncoeff (h : va.IsGradingRestricted L0 weight) {m : ℤ} (k : ℤ) {u : V}
    (hu : u ∈ weight m) :
    ⁅L0, (va.field u)[[k]]⁆ = ((m - k - 1 : ℤ) : R) • (va.field u)[[k]] := by
  ext v; simpa [Ring.lie_def] using h.commutator_L0_ncoeff k hu v

/-- Over a characteristic-zero field, `weight n` coincides with the `(n : R)`-eigenspace of `L0`. -/
theorem mem_weight_iff [CharZero R] (h : va.IsGradingRestricted L0 weight) (n : ℤ) (v : V) :
    v ∈ weight n ↔ L0 v = (n : R) • v := by
  refine ⟨h.eigenspace n, fun hv ↦ ?_⟩
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap weight) h.isInternal
  let f : ⨁ i : ℤ, weight i := e.symm v
  have hcoe : DirectSum.coeLinearMap weight f = v := e.apply_symm_apply v
  have hinter : L0 ∘ₗ DirectSum.coeLinearMap weight = DirectSum.coeLinearMap weight ∘ₗ
      DirectSum.lmap (fun i : ℤ ↦ ((i : R) • LinearMap.id : weight i →ₗ[R] weight i)) := by
    refine DirectSum.linearMap_ext R fun i ↦ ?_
    ext x; simpa using h.eigenspace i x.property
  have hlmap : DirectSum.lmap (fun i : ℤ ↦ ((i : R) • LinearMap.id : weight i →ₗ[R] weight i)) f =
      (n : R) • f := e.injective <| by
    have h1 := LinearMap.congr_fun hinter f
    simp only [LinearMap.comp_apply] at h1
    change DirectSum.coeLinearMap weight _ = DirectSum.coeLinearMap weight _
    rw [← h1, hcoe, hv, ← hcoe, map_smul]
  have hf_eq : f = DirectSum.lof R ℤ (fun i ↦ weight i) n (f n) := by
    ext i : 1
    by_cases hin : i = n
    · subst hin; rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]
    · have hi : (i : R) • f i = (n : R) • f i := DFunLike.congr_fun hlmap i
      have hsub : ((i : R) - (n : R)) • f i = 0 := by rw [sub_smul, hi, sub_self]
      have hfi : f i = 0 :=
        (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Int.cast_injective.ne hin))
      rw [hfi, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hin]
  rw [hf_eq, DirectSum.coeLinearMap_lof] at hcoe
  exact hcoe ▸ (f n).property

/-- Bridge to `HasConformalWeight`: when `L0 = va.virasoroMode ω 0`, `v ∈ weight n` implies
`va.HasConformalWeight ω v (n : R)`. -/
theorem hasConformalWeight (h : va.IsGradingRestricted L0 weight) {ω : V}
    (hL0 : L0 = va.virasoroMode ω 0) {n : ℤ} {v : V} (hv : v ∈ weight n) :
    va.HasConformalWeight ω v (n : R) := by
  rw [hasConformalWeight_iff, ← hL0]; exact h.eigenspace n hv

end IsGradingRestricted

end GradingRestricted

end TauCeti.FormalVertexAxioms

/-! ### 2. $L_0$-symmetric bilinear forms and basis-independent dual-basis contraction -/

namespace LinearMap.BilinForm

section L0Symmetric

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- A bilinear form `B` on `V` is **$L_0$-symmetric** if `B (L0 u) v = B u (L0 v)` for all `u, v`.
-/
def IsL0Symmetric (B : LinearMap.BilinForm R V) (L0 : V →ₗ[R] V) : Prop :=
  ∀ u v : V, B (L0 u) v = B u (L0 v)

/-- Definitional equation for `LinearMap.BilinForm.IsL0Symmetric`. -/
lemma isL0Symmetric_def (B : LinearMap.BilinForm R V) (L0 : V →ₗ[R] V) :
    B.IsL0Symmetric L0 = ∀ u v : V, B (L0 u) v = B u (L0 v) := by rfl

/-- Characterization of `LinearMap.BilinForm.IsL0Symmetric`. -/
@[grind =] theorem isL0Symmetric_iff {B : LinearMap.BilinForm R V} {L0 : V →ₗ[R] V} :
    B.IsL0Symmetric L0 ↔ ∀ u v : V, B (L0 u) v = B u (L0 v) := by rfl

/-- The zero bilinear form is $L_0$-symmetric for every operator `L0`. -/
@[simp] theorem isL0Symmetric_zero_left (L0 : V →ₗ[R] V) :
    (0 : LinearMap.BilinForm R V).IsL0Symmetric L0 := fun _ _ ↦ rfl

/-- Every bilinear form is $L_0$-symmetric with respect to `0`. -/
@[simp] theorem isL0Symmetric_zero_right (B : LinearMap.BilinForm R V) : B.IsL0Symmetric 0 := by
  intro u v; simp

/-- Closure of `IsL0Symmetric` under addition of bilinear forms. -/
theorem IsL0Symmetric.add {B₁ B₂ : LinearMap.BilinForm R V} {L0 : V →ₗ[R] V}
    (h₁ : B₁.IsL0Symmetric L0) (h₂ : B₂.IsL0Symmetric L0) : (B₁ + B₂).IsL0Symmetric L0 :=
  fun u v ↦ by simp [h₁ u v, h₂ u v]

/-- Closure of `IsL0Symmetric` under scalar multiplication of bilinear forms. -/
theorem IsL0Symmetric.smul {B : LinearMap.BilinForm R V} {L0 : V →ₗ[R] V}
    (h : B.IsL0Symmetric L0) (c : R) : (c • B).IsL0Symmetric L0 :=
  fun u v ↦ by simp [h u v]

/-- Over a field `K`, `L0`-eigenvectors of distinct eigenvalues `r ≠ s` are `B`-orthogonal. -/
theorem IsL0Symmetric.apply_eq_zero_of_ne {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    {B : LinearMap.BilinForm K E} {L0 : E →ₗ[K] E} (hB : B.IsL0Symmetric L0) {r s : K} {u v : E}
    (hu : L0 u = r • u) (hv : L0 v = s • v) (hrs : r ≠ s) : B u v = 0 := by
  have h := hB u v
  rw [hu, hv, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul] at h
  have hsub : (r - s) * B u v = 0 := by linear_combination h
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hrs)

/-- Over a characteristic-zero field `K`, `L0`-eigenvectors of distinct integer weights `m ≠ n`
are `B`-orthogonal. -/
theorem IsL0Symmetric.apply_eq_zero_of_intCast_ne {K E : Type*} [Field K] [CharZero K]
    [AddCommGroup E] [Module K E] {B : LinearMap.BilinForm K E} {L0 : E →ₗ[K] E}
    (hB : B.IsL0Symmetric L0) {m n : ℤ} {u v : E}
    (hu : L0 u = (m : K) • u) (hv : L0 v = (n : K) • v) (hmn : m ≠ n) : B u v = 0 :=
  hB.apply_eq_zero_of_ne hu hv (Int.cast_injective.ne hmn)

end L0Symmetric

section DualContraction

variable {K E P ι ι' : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup P] [Module K P] [DecidableEq ι] [DecidableEq ι']

/-- Diagonal pairing `B (B.dualBasis hB b i) (b i) = 1` for `LinearMap.BilinForm.dualBasis`. -/
@[simp] theorem apply_dualBasis_left_self [Finite ι] {B : LinearMap.BilinForm K E}
    (hB : B.Nondegenerate) (b : Module.Basis ι K E) (i : ι) : B (B.dualBasis hB b i) (b i) = 1 := by
  simp [B.apply_dualBasis_left hB b i i]

/-- Off-diagonal pairing `B (B.dualBasis hB b i) (b j) = 0` for `i ≠ j`. -/
theorem apply_dualBasis_left_of_ne [Finite ι] {B : LinearMap.BilinForm K E} (hB : B.Nondegenerate)
    (b : Module.Basis ι K E) {i j : ι} (hij : i ≠ j) : B (B.dualBasis hB b i) (b j) = 0 := by
  simp [B.apply_dualBasis_left hB b i j, hij.symm]

/-- Symmetric diagonal pairing `B (b i) (B.dualBasis hB b i) = 1` when `B.IsSymm`. -/
@[simp] theorem apply_dualBasis_right_self [Finite ι] {B : LinearMap.BilinForm K E}
    (hB : B.Nondegenerate) (hsymm : B.IsSymm) (b : Module.Basis ι K E) (i : ι) :
    B (b i) (B.dualBasis hB b i) = 1 := by simp [B.apply_dualBasis_right hB hsymm b i i]

/-- Symmetric off-diagonal pairing `B (b i) (B.dualBasis hB b j) = 0` when `B.IsSymm` (`i ≠ j`). -/
theorem apply_dualBasis_right_of_ne [Finite ι] {B : LinearMap.BilinForm K E} (hB : B.Nondegenerate)
    (hsymm : B.IsSymm) (b : Module.Basis ι K E) {i j : ι} (hij : i ≠ j) :
    B (b i) (B.dualBasis hB b j) = 0 := by simp [B.apply_dualBasis_right hB hsymm b i j, hij]

/-- **Basis independence of dual-basis contraction**: for any two finite bases `b₁` and `b₂` of
`E`, the dual-basis sums coincide. -/
theorem dualContraction_basis_independent [Fintype ι] [Fintype ι'] (B : LinearMap.BilinForm K E)
    (hB : B.Nondegenerate) (Φ : E →ₗ[K] E →ₗ[K] P)
    (b₁ : Module.Basis ι K E) (b₂ : Module.Basis ι' K E) :
    ∑ i, Φ (b₁ i) (B.dualBasis hB b₁ i) = ∑ j, Φ (b₂ j) (B.dualBasis hB b₂ j) :=
  Φ.sum_apply_dualBasis_eq hB b₁ b₂

/-- Field multiplication `LinearMap.mul K K` is a nondegenerate bilinear form on `K`. -/
theorem nondegenerate_mul : (LinearMap.mul K K : LinearMap.BilinForm K K).Nondegenerate :=
  ⟨fun x hx ↦ by simpa using hx 1, fun y hy ↦ by simpa using hy 1⟩

variable [Module.Finite K E]

/-- Intrinsic **basis-independent dual-basis contraction** of `Φ : E →ₗ[K] E →ₗ[K] P` against a
nondegenerate bilinear form `B` on a finite-dimensional `K`-vector space `E`. -/
noncomputable def dualContraction (B : LinearMap.BilinForm K E) (hB : B.Nondegenerate)
    (Φ : E →ₗ[K] E →ₗ[K] P) : P :=
  ∑ i, Φ (Module.finBasis K E i) (B.dualBasis hB (Module.finBasis K E) i)

/-- Definitional unfolding of `LinearMap.BilinForm.dualContraction`. -/
lemma dualContraction_def (B : LinearMap.BilinForm K E) (hB : B.Nondegenerate)
    (Φ : E →ₗ[K] E →ₗ[K] P) : B.dualContraction hB Φ =
      ∑ i, Φ (Module.finBasis K E i) (B.dualBasis hB (Module.finBasis K E) i) := by rfl

/-- **Fundamental theorem of `dualContraction`**: for **every** finite basis `b` of `E`,
`B.dualContraction hB Φ = ∑ i, Φ (b i) (B.dualBasis hB b i)`. -/
theorem dualContraction_eq_sum [Fintype ι] (B : LinearMap.BilinForm K E) (hB : B.Nondegenerate)
    (Φ : E →ₗ[K] E →ₗ[K] P) (b : Module.Basis ι K E) :
    B.dualContraction hB Φ = ∑ i, Φ (b i) (B.dualBasis hB b i) :=
  Φ.sum_apply_dualBasis_eq hB (Module.finBasis K E) b

/-- `dualContraction` sends the zero bilinear map to `0`. -/
@[simp] theorem dualContraction_zero (B : LinearMap.BilinForm K E) (hB : B.Nondegenerate) :
    B.dualContraction hB (0 : E →ₗ[K] E →ₗ[K] P) = 0 := by simp [dualContraction]

/-- Additivity of `dualContraction` in `Φ`. -/
@[simp] theorem dualContraction_add (B : LinearMap.BilinForm K E) (hB : B.Nondegenerate)
    (Φ Ψ : E →ₗ[K] E →ₗ[K] P) :
    B.dualContraction hB (Φ + Ψ) = B.dualContraction hB Φ + B.dualContraction hB Ψ := by
  simp [dualContraction, sum_add_distrib]

/-- Negation compatibility of `dualContraction` in `Φ`. -/
@[simp] theorem dualContraction_neg (B : LinearMap.BilinForm K E) (hB : B.Nondegenerate)
    (Φ : E →ₗ[K] E →ₗ[K] P) : B.dualContraction hB (-Φ) = -B.dualContraction hB Φ := by
  simp [dualContraction, sum_neg_distrib]

/-- Subtraction compatibility of `dualContraction` in `Φ`. -/
@[simp] theorem dualContraction_sub (B : LinearMap.BilinForm K E) (hB : B.Nondegenerate)
    (Φ Ψ : E →ₗ[K] E →ₗ[K] P) :
    B.dualContraction hB (Φ - Ψ) = B.dualContraction hB Φ - B.dualContraction hB Ψ := by
  simp [sub_eq_add_neg]

/-- Scalar-multiplication linearity of `dualContraction` in `Φ`. -/
@[simp] theorem dualContraction_smul (B : LinearMap.BilinForm K E) (hB : B.Nondegenerate) (c : K)
    (Φ : E →ₗ[K] E →ₗ[K] P) : B.dualContraction hB (c • Φ) = c • B.dualContraction hB Φ := by
  simp [dualContraction, smul_sum]

/-- Adjoint-pair invariance of `dualContraction`: `q` in slot `1` moves to `p` in slot `2`. -/
theorem dualContraction_of_isAdjointPair (B : LinearMap.BilinForm K E) (hB : B.Nondegenerate)
    (Φ : E →ₗ[K] E →ₗ[K] P) {p q : E →ₗ[K] E} (hpq : LinearMap.IsAdjointPair B B p q) :
    B.dualContraction hB (Φ ∘ₗ q) = B.dualContraction hB (Φ.compl₂ p) :=
  Φ.sum_apply_dualBasis_of_isAdjointPair hB (Module.finBasis K E) hpq

/-- Trace specialization: contracting `B.flip ∘ₗ p` recovers `LinearMap.trace K E p`. -/
theorem dualContraction_comp_eq_trace (B : LinearMap.BilinForm K E) (hB : B.Nondegenerate)
    (p : E →ₗ[K] E) : B.dualContraction hB (B.flip ∘ₗ p) = LinearMap.trace K E p :=
  B.sum_apply_dualBasis_eq_trace hB (Module.finBasis K E) p

omit [Module.Finite K E] in
/-- **Scalar specialization of `dualContraction`**: for `LinearMap.mul K K` on `K`, contracting
any bilinear map `Φ : K →ₗ[K] K →ₗ[K] P` evaluates `Φ 1 1`. -/
@[simp] theorem dualContraction_mul_apply
    (hB : (LinearMap.mul K K : LinearMap.BilinForm K K).Nondegenerate) (Φ : K →ₗ[K] K →ₗ[K] P) :
    dualContraction (LinearMap.mul K K : LinearMap.BilinForm K K) hB Φ = Φ 1 1 := by
  let B : LinearMap.BilinForm K K := LinearMap.mul K K
  let b : Module.Basis Unit K K := Module.Basis.singleton Unit K
  rw [B.dualContraction_eq_sum hB Φ b, Fintype.sum_unique]
  have hb : b () = 1 := Module.Basis.singleton_apply Unit K ()
  have hdual : B.dualBasis hB b () = 1 := by simpa [B, hb] using B.apply_dualBasis_left_self hB b ()
  rw [hb, hdual]

end DualContraction

end LinearMap.BilinForm

/-! ### 3. Shuffles, complex configuration spaces, and shuffle-alternating maps -/

namespace Equiv.Perm

section Shuffles

/-- A permutation `σ : Equiv.Perm (Fin l)` is an **`(l, s)`-shuffle** (unshuffle) if `σ` is
strictly monotone on `{i | i.val < s}` and strictly monotone on `{i | s ≤ i.val}`. -/
@[expose]
def IsShuffle (l s : ℕ) (σ : Equiv.Perm (Fin l)) : Prop :=
  (∀ i j : Fin l, i < j → j.val < s → σ i < σ j) ∧
  (∀ i j : Fin l, s ≤ i.val → i < j → σ i < σ j)

/-- Computable decidability of `Equiv.Perm.IsShuffle`. -/
instance instDecidablePredIsShuffle (l s : ℕ) : DecidablePred (IsShuffle l s) :=
  fun σ ↦ by unfold IsShuffle; infer_instance

/-- Definitional equation for `Equiv.Perm.IsShuffle`. -/
lemma isShuffle_def (l s : ℕ) (σ : Equiv.Perm (Fin l)) :
    IsShuffle l s σ = ((∀ i j : Fin l, i < j → j.val < s → σ i < σ j) ∧
      (∀ i j : Fin l, s ≤ i.val → i < j → σ i < σ j)) := by rfl

/-- Characterization of `Equiv.Perm.IsShuffle`. -/
@[grind =] theorem isShuffle_iff {l s : ℕ} {σ : Equiv.Perm (Fin l)} :
    IsShuffle l s σ ↔ (∀ i j : Fin l, i < j → j.val < s → σ i < σ j) ∧
      (∀ i j : Fin l, s ≤ i.val → i < j → σ i < σ j) := by rfl

/-- The identity permutation `1` is an `(l, s)`-shuffle for all `l, s : ℕ`. -/
@[simp] theorem isShuffle_one (l s : ℕ) : IsShuffle l s 1 :=
  ⟨fun _ _ hij _ ↦ hij, fun _ _ _ hij ↦ hij⟩

/-- The finite set of `(l, s)`-shuffles inside `Equiv.Perm (Fin l)`. -/
def shuffles (l s : ℕ) : Finset (Equiv.Perm (Fin l)) := univ.filter (IsShuffle l s)

/-- Definitional equation for `Equiv.Perm.shuffles`. -/
lemma shuffles_def (l s : ℕ) : shuffles l s = univ.filter (IsShuffle l s) := by rfl

/-- Membership in `Equiv.Perm.shuffles l s`. -/
@[simp, grind =] theorem mem_shuffles {l s : ℕ} {σ : Equiv.Perm (Fin l)} :
    σ ∈ shuffles l s ↔ IsShuffle l s σ := by simp [shuffles]

/-- The finite set of **inverse `(l, s)`-shuffles** `(shuffles l s).image (·⁻¹)`. -/
def invShuffles (l s : ℕ) : Finset (Equiv.Perm (Fin l)) := (shuffles l s).image (·⁻¹)

/-- Definitional equation for `Equiv.Perm.invShuffles`. -/
lemma invShuffles_def (l s : ℕ) : invShuffles l s = (shuffles l s).image (·⁻¹) := by rfl

/-- Membership in `Equiv.Perm.invShuffles l s`: `σ ∈ invShuffles l s ↔ IsShuffle l s σ⁻¹`. -/
@[simp, grind =] theorem mem_invShuffles {l s : ℕ} {σ : Equiv.Perm (Fin l)} :
    σ ∈ invShuffles l s ↔ IsShuffle l s σ⁻¹ := by
  rw [invShuffles, mem_image]
  exact ⟨fun ⟨τ, hτ, hτσ⟩ ↦ by simpa [← hτσ] using hτ,
    fun hσ ↦ ⟨σ⁻¹, mem_shuffles.mpr hσ, inv_inv σ⟩⟩

private lemma le_of_strictMonoOn_image_subset {l : ℕ} {S : Finset (Fin l)}
    {σ τ : Equiv.Perm (Fin l)} (hσ : ∀ a ∈ S, ∀ b ∈ S, a < b → σ a < σ b)
    (hτ : ∀ a ∈ S, ∀ b ∈ S, a < b → τ a < τ b) (hsub : S.image τ ⊆ S.image σ) :
    ∀ i ∈ S, σ i ≤ τ i := by
  intro i₀ hi₀; by_contra! hgt
  let B := S.filter (fun i ↦ τ i < σ i)
  have hBne : B.Nonempty := ⟨i₀, mem_filter.mpr ⟨hi₀, hgt⟩⟩
  let m := B.min' hBne
  obtain ⟨hmS, hm_lt⟩ := mem_filter.mp (min'_mem B hBne)
  obtain ⟨j, hjS, hj_eq⟩ := mem_image.mp (hsub (mem_image_of_mem τ hmS))
  rcases lt_trichotomy j m with hjm | hjm | hmj
  · have hj_le : σ j ≤ τ j :=
      le_of_not_gt fun h ↦ not_lt_of_ge (min'_le B j (mem_filter.mpr ⟨hjS, h⟩)) hjm
    exact lt_irrefl (τ m) (lt_of_le_of_lt (hj_eq.symm.trans_le hj_le) (hτ j hjS m hmS hjm))
  · rw [hjm] at hj_eq; exact lt_irrefl (τ m) (hj_eq ▸ hm_lt)
  · exact lt_irrefl (σ m) ((hσ m hmS j hjS hmj).trans (hj_eq.trans_lt hm_lt))

private lemma perm_eq_one_of_strictMono {l : ℕ} {σ : Equiv.Perm (Fin l)}
    (hmono : StrictMono σ) : σ = 1 := by
  have hsub : (univ : Finset (Fin l)).image σ ⊆ univ.image (1 : Equiv.Perm (Fin l)) :=
    fun x _ ↦ mem_image.mpr ⟨x, mem_univ x, rfl⟩
  have hsub' : (univ : Finset (Fin l)).image (1 : Equiv.Perm (Fin l)) ⊆ univ.image σ :=
    fun x _ ↦ mem_image.mpr ⟨σ⁻¹ x, mem_univ _, σ.apply_symm_apply x⟩
  ext i; exact Fin.val_eq_of_eq (le_antisymm
    (le_of_strictMonoOn_image_subset (fun _ _ _ _ h ↦ hmono h) (fun _ _ _ _ h ↦ h) hsub' i
      (mem_univ i))
    (le_of_strictMonoOn_image_subset (fun _ _ _ _ h ↦ h) (fun _ _ _ _ h ↦ hmono h) hsub i
      (mem_univ i)))

/-- At `s = 0`, the only `(l, 0)`-shuffle is `1`. -/
@[simp] theorem shuffles_zero (l : ℕ) : shuffles l 0 = {1} := by
  ext σ; simp only [mem_shuffles, mem_singleton]
  exact ⟨fun h ↦ perm_eq_one_of_strictMono fun i j hij ↦ h.2 i j (Nat.zero_le _) hij,
    fun h ↦ h ▸ isShuffle_one l 0⟩

/-- Whenever `l ≤ s`, the only `(l, s)`-shuffle is `1`. -/
theorem shuffles_of_le {l s : ℕ} (h : l ≤ s) : shuffles l s = {1} := by
  ext σ; simp only [mem_shuffles, mem_singleton]
  exact ⟨fun hσ ↦ perm_eq_one_of_strictMono fun i j hij ↦ hσ.1 i j hij (lt_of_lt_of_le j.isLt h),
    fun hσ ↦ hσ ▸ isShuffle_one l s⟩

/-- **Cardinality of `(l, s)`-shuffles**: for `s ≤ l`, `(shuffles l s).card = l.choose s`. -/
theorem card_shuffles {l s : ℕ} (h : s ≤ l) : (shuffles l s).card = l.choose s := by
  let I₀ : Finset (Fin l) := univ.filter (fun i : Fin l ↦ i.val < s)
  have hI₀_card : I₀.card = s := by
    have hI₀_eq : I₀ = univ.map ⟨Fin.castLE h, Fin.castLE_injective h⟩ := by
      ext i; simp only [I₀, mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.isLt⟩
    rw [hI₀_eq, card_map, card_fin]
  have hbij : (shuffles l s).card = (powersetCard s (univ : Finset (Fin l))).card := by
    refine card_bij (fun σ _ ↦ I₀.image σ) ?_ ?_ ?_
    · exact fun σ _ ↦ mem_powersetCard.mpr
        ⟨subset_univ _, (card_image_of_injective I₀ σ.injective).trans hI₀_card⟩
    · intro σ₁ hσ₁ σ₂ hσ₂ himg
      rw [mem_shuffles] at hσ₁ hσ₂
      have himg_compl : I₀ᶜ.image σ₁ = I₀ᶜ.image σ₂ := by
        have hcomp (σ : Equiv.Perm (Fin l)) : (I₀.image σ)ᶜ = I₀ᶜ.image σ := by
          ext x; simp only [mem_compl, mem_image]
          exact ⟨fun hx ↦ ⟨σ⁻¹ x, fun hm ↦ hx ⟨σ⁻¹ x, hm, σ.apply_symm_apply x⟩,
            σ.apply_symm_apply x⟩, fun ⟨i, hi, hix⟩ ⟨k, hk, hkx⟩ ↦
            hi (σ.injective (hkx.trans hix.symm) ▸ hk)⟩
        rw [← hcomp σ₁, ← hcomp σ₂, himg]
      have hm (σ : Equiv.Perm (Fin l)) (hσ : IsShuffle l s σ) :
          ∀ a ∈ I₀, ∀ b ∈ I₀, a < b → σ a < σ b :=
        fun a _ b hb hab ↦ hσ.1 a b hab (mem_filter.mp hb).2
      have hcm (σ : Equiv.Perm (Fin l)) (hσ : IsShuffle l s σ) :
          ∀ a ∈ I₀ᶜ, ∀ b ∈ I₀ᶜ, a < b → σ a < σ b := fun a ha b _ hab ↦ by
        simp only [I₀, mem_compl, mem_filter, mem_univ, true_and, not_lt] at ha
        exact hσ.2 a b ha hab
      ext i; by_cases hi : i ∈ I₀
      · exact Fin.val_eq_of_eq (le_antisymm
          (le_of_strictMonoOn_image_subset (hm σ₁ hσ₁) (hm σ₂ hσ₂) himg.symm.subset i hi)
          (le_of_strictMonoOn_image_subset (hm σ₂ hσ₂) (hm σ₁ hσ₁) himg.subset i hi))
      · have hic : i ∈ I₀ᶜ := mem_compl.mpr hi
        exact Fin.val_eq_of_eq (le_antisymm
          (le_of_strictMonoOn_image_subset (hcm σ₁ hσ₁) (hcm σ₂ hσ₂) himg_compl.symm.subset i hic)
          (le_of_strictMonoOn_image_subset (hcm σ₂ hσ₂) (hcm σ₁ hσ₁) himg_compl.subset i hic))
    · intro A hA
      rw [mem_powersetCard] at hA
      have hAc : Aᶜ.card = l - s := by rw [card_compl, Fintype.card_fin, hA.2]
      let e₁ : Fin s ↪o Fin l := A.orderEmbOfFin hA.2
      let e₂ : Fin (l - s) ↪o Fin l := Aᶜ.orderEmbOfFin hAc
      let g : Fin l → Fin l := fun i ↦
        if hi : i.val < s then e₁ ⟨i.val, hi⟩ else e₂ ⟨i.val - s, by omega⟩
      have hg_inj : Function.Injective g := by
        intro i j hij
        by_cases hi : i.val < s <;> by_cases hj : j.val < s <;>
          simp only [g, hi, hj, ↓reduceDIte] at hij
        · exact Fin.ext (by simpa using congrArg Fin.val (e₁.injective hij))
        · exact False.elim (mem_compl.mp (orderEmbOfFin_mem Aᶜ hAc _)
            (hij ▸ orderEmbOfFin_mem A hA.2 _))
        · exact False.elim (mem_compl.mp (orderEmbOfFin_mem Aᶜ hAc _)
            (hij.symm ▸ orderEmbOfFin_mem A hA.2 _))
        · have hsub : i.val - s = j.val - s := by simpa using congrArg Fin.val (e₂.injective hij)
          exact Fin.ext (by omega)
      let σ : Equiv.Perm (Fin l) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
      have hσ_mem : σ ∈ shuffles l s := by
        rw [mem_shuffles, isShuffle_iff]
        refine ⟨fun i j hij hj ↦ ?_, fun i j hi hij ↦ ?_⟩
        · have hi : i.val < s := lt_trans hij hj
          have hlt : (⟨i.val, hi⟩ : Fin s) < ⟨j.val, hj⟩ := hij
          simpa [σ, g, hi, hj] using e₁.strictMono hlt
        · have hni : ¬ i.val < s := not_lt.mpr hi
          have hnj : ¬ j.val < s := not_lt.mpr (le_trans hi (le_of_lt hij))
          have hlt : (⟨i.val - s, by omega⟩ : Fin (l - s)) < ⟨j.val - s, by omega⟩ := by
            change i.val - s < j.val - s; omega
          simpa [σ, g, hni, hnj] using e₂.strictMono hlt
      refine ⟨σ, hσ_mem, eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_⟩
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
        have his : i.val < s := (mem_filter.mp hi).2
        simp only [σ, g, his, ↓reduceDIte, Equiv.ofBijective_apply]
        exact orderEmbOfFin_mem A hA.2 ⟨i.val, his⟩
      · rw [card_image_of_injective I₀ σ.injective, hI₀_card, hA.2]
  rw [hbij, card_powersetCard, card_fin]

/-- **Cardinality of `invShuffles`**: for `s ≤ l`, `(invShuffles l s).card = l.choose s`. -/
theorem card_invShuffles {l s : ℕ} (h : s ≤ l) : (invShuffles l s).card = l.choose s := by
  rw [invShuffles, card_image_of_injective _ inv_injective, card_shuffles h]

/-- Combinatorial non-factorization witness `#invShuffles(6, 2) ≠ #invShuffles(3, 2)^2`. -/
theorem card_invShuffles_six_two_ne :
    (invShuffles 6 2).card ≠ (invShuffles 3 2).card * (invShuffles 3 2).card := by
  rw [card_invShuffles (by decide : 2 ≤ 6), card_invShuffles (by decide : 2 ≤ 3)]; decide

end Shuffles

end Equiv.Perm

namespace Complex

/-- The $n$-point **complex configuration space** $F_n(\mathbb{C}) = \{z \mid \text{Injective } z\}$
of pairwise distinct $n$-tuples of complex numbers. -/
def configSpace (n : ℕ) : Set (Fin n → ℂ) := {z | Function.Injective z}

/-- Definitional equation for `Complex.configSpace`. -/
lemma configSpace_def (n : ℕ) : configSpace n = {z | Function.Injective z} := by rfl

/-- Membership in `Complex.configSpace n`. -/
@[simp, grind =] theorem mem_configSpace {n : ℕ} {z : Fin n → ℂ} :
    z ∈ configSpace n ↔ Function.Injective z := by rfl

/-- `Complex.configSpace n` is open in `Fin n → ℂ`. -/
theorem isOpen_configSpace (n : ℕ) : IsOpen (configSpace n) := by
  have heq : configSpace n =
      (⋃ p : {p : Fin n × Fin n // p.1 ≠ p.2}, {z : Fin n → ℂ | z p.val.1 = z p.val.2})ᶜ := by
    ext z
    simp only [mem_configSpace, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred, Subtype.exists,
      Prod.exists, not_exists]
    exact ⟨fun hz i j hij hzij ↦ hij (hz hzij),
      fun hz i j hzij ↦ Decidable.byContradiction fun hij ↦ hz i j hij hzij⟩
  rw [heq]
  exact (isClosed_iUnion_of_finite fun p ↦
    isClosed_eq (continuous_apply p.val.1) (continuous_apply p.val.2)).isOpen_compl

/-- Permuting coordinates preserves `Complex.configSpace n`. -/
theorem perm_mem_configSpace {n : ℕ} {z : Fin n → ℂ} (hz : z ∈ configSpace n)
    (σ : Equiv.Perm (Fin n)) : z ∘ σ ∈ configSpace n := hz.comp σ.injective

/-- Two-way permutation invariance of `Complex.configSpace n`. -/
theorem perm_mem_configSpace_iff {n : ℕ} (z : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :
    z ∘ σ ∈ configSpace n ↔ z ∈ configSpace n :=
  ⟨fun h ↦ by simpa [Function.comp_assoc] using perm_mem_configSpace h σ⁻¹,
   fun h ↦ perm_mem_configSpace h σ⟩

/-- Scaling by any nonzero `c : ℂ` preserves `Complex.configSpace n`. -/
theorem smul_mem_configSpace {n : ℕ} {z : Fin n → ℂ} (hz : z ∈ configSpace n) {c : ℂ}
    (hc : c ≠ 0) : c • z ∈ configSpace n := by
  intro i j hij
  simp only [Pi.smul_apply, smul_eq_mul, mul_eq_mul_left_iff, hc, or_false] at hij
  exact hz hij

/-- Translating all coordinates by `w : ℂ` preserves `Complex.configSpace n`. -/
theorem add_const_mem_configSpace {n : ℕ} {z : Fin n → ℂ} (hz : z ∈ configSpace n) (w : ℂ) :
    (fun i ↦ z i + w) ∈ configSpace n := fun _ _ hij ↦ hz (add_right_cancel hij)

end Complex

namespace Equiv.Perm

section ShuffleAlternating

variable {V M : Type*} [AddCommGroup M]

/-- A function `F : (Fin n → V) → (Fin n → ℂ) → M` is **`(n, s)`-shuffle-alternating** on
`Complex.configSpace n` if the signed sum over `σ ∈ invShuffles n s` vanishes on `configSpace n`. -/
def IsShuffleAlternating (n s : ℕ) (F : (Fin n → V) → (Fin n → ℂ) → M) : Prop :=
  ∀ (v : Fin n → V) (z : Fin n → ℂ), z ∈ Complex.configSpace n →
    ∑ σ ∈ invShuffles n s, (Equiv.Perm.sign σ : ℤ) • F (v ∘ σ) (z ∘ σ) = 0

/-- Definitional equation for `Equiv.Perm.IsShuffleAlternating`. -/
lemma isShuffleAlternating_def (n s : ℕ) (F : (Fin n → V) → (Fin n → ℂ) → M) :
    IsShuffleAlternating n s F = ∀ (v : Fin n → V) (z : Fin n → ℂ), z ∈ Complex.configSpace n →
      ∑ σ ∈ invShuffles n s, (Equiv.Perm.sign σ : ℤ) • F (v ∘ σ) (z ∘ σ) = 0 := by rfl

/-- Characterization of `Equiv.Perm.IsShuffleAlternating`. -/
@[grind =] theorem isShuffleAlternating_iff {n s : ℕ} {F : (Fin n → V) → (Fin n → ℂ) → M} :
    IsShuffleAlternating n s F ↔ ∀ (v : Fin n → V) (z : Fin n → ℂ), z ∈ Complex.configSpace n →
      ∑ σ ∈ invShuffles n s, (Equiv.Perm.sign σ : ℤ) • F (v ∘ σ) (z ∘ σ) = 0 := by rfl

/-- The zero map is `(n, s)`-shuffle-alternating. -/
@[simp] theorem isShuffleAlternating_zero (n s : ℕ) :
    IsShuffleAlternating n s (0 : (Fin n → V) → (Fin n → ℂ) → M) := by intro v z _; simp

/-- Closure of `IsShuffleAlternating` under addition. -/
theorem IsShuffleAlternating.add {n s : ℕ} {F G : (Fin n → V) → (Fin n → ℂ) → M}
    (hF : IsShuffleAlternating n s F) (hG : IsShuffleAlternating n s G) :
    IsShuffleAlternating n s (F + G) := fun v z hz ↦ by
  simp only [Pi.add_apply, smul_add, sum_add_distrib, hF v z hz, hG v z hz, add_zero]

/-- Closure of `IsShuffleAlternating` under negation. -/
theorem IsShuffleAlternating.neg {n s : ℕ} {F : (Fin n → V) → (Fin n → ℂ) → M}
    (hF : IsShuffleAlternating n s F) : IsShuffleAlternating n s (-F) := fun v z hz ↦ by
  simp only [Pi.neg_apply, smul_neg, sum_neg_distrib, hF v z hz, neg_zero]

/-- Closure of `IsShuffleAlternating` under subtraction. -/
theorem IsShuffleAlternating.sub {n s : ℕ} {F G : (Fin n → V) → (Fin n → ℂ) → M}
    (hF : IsShuffleAlternating n s F) (hG : IsShuffleAlternating n s G) :
    IsShuffleAlternating n s (F - G) := by rw [sub_eq_add_neg]; exact hF.add hG.neg

/-- Closure of `IsShuffleAlternating` under scalar multiplication over any `Semiring R`. -/
theorem IsShuffleAlternating.smul {R : Type*} [Semiring R] [Module R M] {n s : ℕ}
    {F : (Fin n → V) → (Fin n → ℂ) → M} (hF : IsShuffleAlternating n s F) (c : R) :
    IsShuffleAlternating n s (c • F) := by
  intro v z hz
  have hcomm : ∑ σ ∈ invShuffles n s, (Equiv.Perm.sign σ : ℤ) • (c • F (v ∘ σ) (z ∘ σ)) =
      c • ∑ σ ∈ invShuffles n s, (Equiv.Perm.sign σ : ℤ) • F (v ∘ σ) (z ∘ σ) := by
    rw [smul_sum]; exact sum_congr rfl fun σ _ ↦ smul_comm _ c _
  simp only [Pi.smul_apply]; rw [hcomm, hF v z hz, smul_zero]

/-- Two-point symmetry characterization: `IsShuffleAlternating 2 1 F` holds iff `F` is invariant
under swapping the two state and complex arguments on `Complex.configSpace 2`. -/
theorem isShuffleAlternating_two_one_iff {F : (Fin 2 → V) → (Fin 2 → ℂ) → M} :
    IsShuffleAlternating 2 1 F ↔
      ∀ (v : Fin 2 → V) (z : Fin 2 → ℂ), z ∈ Complex.configSpace 2 →
        F v z = F (v ∘ Equiv.swap 0 1) (z ∘ Equiv.swap 0 1) := by
  have hinv : invShuffles 2 1 = {1, Equiv.swap 0 1} := by
    ext σ; simp only [mem_invShuffles, isShuffle_iff, mem_insert, mem_singleton]
    refine ⟨fun _ ↦ ?_, fun _ ↦ ⟨fun i j hij hj ↦ by omega, fun i j hi hij ↦ by omega⟩⟩
    fin_cases σ <;> decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have hsign_swap : Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 :=
    Equiv.Perm.sign_swap (by decide)
  simp only [IsShuffleAlternating, hinv, sum_pair hne, Equiv.Perm.sign_one, Units.val_one,
    one_smul, Equiv.Perm.coe_one, Function.comp_id, hsign_swap, Units.val_neg, Units.val_one,
    neg_one_smul, ← sub_eq_add_neg, sub_eq_zero]

end ShuffleAlternating

end Equiv.Perm

/-! ### 4. Cosimplicial coboundary operator $\delta^n$ and $\delta^{n+1} \circ \delta^n = 0$ -/

namespace TauCeti

section Cosimplicial

variable {R : Type*} [CommRing R] {C : ℕ → Type*} [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
  (face : ∀ n, Fin (n + 2) → C n →ₗ[R] C (n + 1))

/-- The **cosimplicial coboundary operator** $\delta^n = \sum_{i = 0}^{n + 1} (-1)^i d^i$. -/
def cosimplicialCoboundary (n : ℕ) : C n →ₗ[R] C (n + 1) :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • face n i

/-- Definitional equation for `TauCeti.cosimplicialCoboundary`. -/
lemma cosimplicialCoboundary_def (n : ℕ) :
    cosimplicialCoboundary face n = ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • face n i := by rfl

/-- Pointwise evaluation of `TauCeti.cosimplicialCoboundary`. -/
@[simp, grind =] theorem cosimplicialCoboundary_apply (n : ℕ) (x : C n) :
    cosimplicialCoboundary face n x = ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • face n i x := by
  simp [cosimplicialCoboundary]

/-- **Cochain complex identity $\delta^{n+1} \circ \delta^n = 0$** from the cosimplicial relations
$d^{j+1} \circ d^i = d^i \circ d^j$ ($i \le j$). -/
theorem cosimplicialCoboundary_comp_eq_zero
    (hface : ∀ n (i j : Fin (n + 2)), i ≤ j →
      face (n + 1) j.succ ∘ₗ face n i = face (n + 1) i.castSucc ∘ₗ face n j)
    (n : ℕ) :
    cosimplicialCoboundary face (n + 1) ∘ₗ cosimplicialCoboundary face n = 0 := by
  have hexpand : cosimplicialCoboundary face (n + 1) ∘ₗ cosimplicialCoboundary face n =
      ∑ p : Fin (n + 3) × Fin (n + 2),
        ((-1 : ℤ) ^ (p.1.val + p.2.val)) • (face (n + 1) p.1 ∘ₗ face n p.2) := by
    ext x
    simp only [LinearMap.comp_apply, cosimplicialCoboundary_apply, map_sum, map_zsmul, smul_sum,
      smul_smul, ← pow_add, LinearMap.sum_apply, LinearMap.smul_apply, Fintype.sum_prod_type]
    rw [sum_comm]
    exact sum_congr rfl fun k _ ↦ sum_congr rfl fun i _ ↦ by rw [add_comm i.val k.val]
  rw [hexpand, ← sum_filter_add_sum_filter_not univ (fun p : Fin (n + 3) × Fin (n + 2) ↦
    p.2.val < p.1.val)]
  let T : Finset (Fin (n + 2) × Fin (n + 2)) :=
    univ.filter (fun q : Fin (n + 2) × Fin (n + 2) ↦ q.1 ≤ q.2)
  have hS₁ : ∑ p ∈ univ.filter (fun p : Fin (n + 3) × Fin (n + 2) ↦ p.2.val < p.1.val),
        ((-1 : ℤ) ^ (p.1.val + p.2.val)) • (face (n + 1) p.1 ∘ₗ face n p.2) =
      ∑ q ∈ T, ((-1 : ℤ) ^ (q.2.val + 1 + q.1.val)) • (face (n + 1) q.2.succ ∘ₗ face n q.1) := by
    symm; refine sum_bij (fun q _ ↦ (q.2.succ, q.1)) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro q hq; have hle : q.1.val ≤ q.2.val := (mem_filter.mp hq).2
      simp only [mem_filter, mem_univ, true_and, Fin.val_succ]; omega
    · exact fun _ _ _ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Fin.succ_injective _ (Prod.mk.inj h).1)
    · intro p hp; have hlt : p.2.val < p.1.val := (mem_filter.mp hp).2
      let j : Fin (n + 2) := ⟨p.1.val - 1, by omega⟩
      refine ⟨(p.2, j), ?_, Prod.ext (Fin.ext ?_) rfl⟩ <;>
        simp only [T, mem_filter, mem_univ, true_and, Fin.le_def, Fin.val_succ, j] <;> omega
  have hS₂ : ∑ p ∈ univ.filter (fun p : Fin (n + 3) × Fin (n + 2) ↦ ¬ p.2.val < p.1.val),
        ((-1 : ℤ) ^ (p.1.val + p.2.val)) • (face (n + 1) p.1 ∘ₗ face n p.2) =
      ∑ q ∈ T, ((-1 : ℤ) ^ (q.1.val + q.2.val)) • (face (n + 1) q.1.castSucc ∘ₗ face n q.2) := by
    symm; refine sum_bij (fun q _ ↦ (q.1.castSucc, q.2)) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro q hq; have hle : q.1.val ≤ q.2.val := (mem_filter.mp hq).2
      simp only [mem_filter, mem_univ, true_and, Fin.val_castSucc, not_lt]; exact hle
    · exact fun _ _ _ _ h ↦ Prod.ext (Fin.castSucc_injective _ (Prod.mk.inj h).1) (Prod.mk.inj h).2
    · intro p hp; have hle : p.1.val ≤ p.2.val := not_lt.mp (mem_filter.mp hp).2
      refine ⟨(⟨p.1.val, lt_of_le_of_lt hle p.2.isLt⟩, p.2), ?_, Prod.ext (Fin.ext rfl) rfl⟩
      simp only [T, mem_filter, mem_univ, true_and, Fin.le_def]; exact hle
  rw [hS₁, hS₂, ← sum_add_distrib]
  refine sum_eq_zero fun q hq ↦ ?_
  rw [hface n q.1 q.2 (mem_filter.mp hq).2, ← add_smul]
  have hsign : (-1 : ℤ) ^ (q.2.val + 1 + q.1.val) + (-1 : ℤ) ^ (q.1.val + q.2.val) = 0 := by
    rw [show q.2.val + 1 + q.1.val = (q.1.val + q.2.val) + 1 by omega, pow_succ, mul_neg_one,
      neg_add_cancel]
  rw [hsign, zero_smul]

end Cosimplicial

end TauCeti

/-! ### 5. Non-vacuity and polynomial grading separation witnesses -/

namespace TauCeti.FormalVertexAxioms

section Witnesses

private lemma ncoeff_zero_derivation_of_ne_neg_one {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Algebra ℚ A] (a : A) {k : ℤ} (hk : k ≠ -1) :
    (((0 : Derivation R A A).formalVertexAxioms.field a)[[k]]) = 0 := by
  rcases le_or_gt 0 k with hnonneg | hneg
  · exact Derivation.ncoeff_formalVertexAxioms_field_of_nonneg (0 : Derivation R A A) a hnonneg
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = -(j + 1 : ℕ) - 1 := ⟨(-k - 2).toNat, by omega⟩
    rw [Derivation.ncoeff_formalVertexAxioms_field_neg (0 : Derivation R A A) a (j + 1)]
    simp [pow_succ]

/-- **Positive witness 1**: the $1$-dimensional commutative vertex algebra over `ℂ`
(`Derivation.formalVertexAxioms (0 : Derivation ℂ ℂ ℂ)`) is grading-restricted with `L0 = 0` and
weight spaces concentrated in degree `0`, paired with the nondegenerate $L_0$-symmetric
multiplication form `LinearMap.mul ℂ ℂ`. -/
theorem isGradingRestricted_zero_derivation_complex :
    ((0 : Derivation ℂ ℂ ℂ).formalVertexAxioms).IsGradingRestricted 0
      (fun n : ℤ ↦ if n = 0 then ⊤ else ⊥) ∧
    LinearMap.BilinForm.Nondegenerate (LinearMap.mul ℂ ℂ) ∧
    LinearMap.BilinForm.IsL0Symmetric (LinearMap.mul ℂ ℂ) (0 : ℂ →ₗ[ℂ] ℂ) := by
  let weight : ℤ → Submodule ℂ ℂ := fun n ↦ if n = 0 then ⊤ else ⊥
  refine ⟨?_, LinearMap.BilinForm.nondegenerate_mul, LinearMap.BilinForm.isL0Symmetric_zero_right _⟩
  refine
    { isInternal := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top weight).mpr
        ⟨iSupIndep_def.mpr fun i ↦ ?_, eq_top_iff.mpr (by simpa [weight] using le_iSup weight 0)⟩
      eigenspace := fun n v hv ↦ by
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · simp [show v = 0 by simpa [weight, hn] using hv]
      lowerTrunc := ⟨0, fun n hn ↦ by simp [hn.ne]⟩
      finiteDim := fun _ ↦ inferInstance
      vacuum_mem := by simp
      ncoeff_mem := fun {m n} k {u v} hu hv ↦ ?_ }
  · rcases eq_or_ne i 0 with rfl | hi
    · have hsup : (⨆ (j : ℤ) (_ : j ≠ 0), weight j) = ⊥ := by simp [weight]
      simp [hsup]
    · simp [weight, hi]
  · rcases eq_or_ne m 0 with rfl | hm; swap
    · simp [show u = 0 by simpa [weight, hm] using hu]
    rcases eq_or_ne n 0 with rfl | hn; swap
    · simp [show v = 0 by simpa [weight, hn] using hv]
    rcases eq_or_ne k (-1) with rfl | hk
    · simp
    · rw [LinearMap.congr_fun (ncoeff_zero_derivation_of_ne_neg_one u hk) v]
      exact Submodule.zero_mem _

/-- Euler derivation operator `X * (d/dX)` on `Polynomial ℂ`, scaling `X ^ k` by `(k : ℂ)`. -/
noncomputable def eulerOperatorComplex : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ :=
  LinearMap.mulLeft ℂ Polynomial.X ∘ₗ Polynomial.derivative

/-- Definitional equation for `TauCeti.FormalVertexAxioms.eulerOperatorComplex`. -/
lemma eulerOperatorComplex_def :
    eulerOperatorComplex = LinearMap.mulLeft ℂ Polynomial.X ∘ₗ Polynomial.derivative := by rfl

/-- Action of `eulerOperatorComplex` on monomials `X ^ k`. -/
@[simp] theorem eulerOperatorComplex_X_pow (k : ℕ) :
    eulerOperatorComplex (Polynomial.X ^ k) = (k : ℂ) • Polynomial.X ^ k := by
  cases k with
  | zero => simp [eulerOperatorComplex]
  | succ m =>
    rw [eulerOperatorComplex_def, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      Polynomial.derivative_X_pow_succ, mul_left_comm, ← pow_succ', Polynomial.smul_eq_C_mul]
    push_cast; ring

/-- The Euler weight subspaces `eulerWeightComplex n` on `Polynomial ℂ`: `span ℂ {X ^ n.toNat}`
for `0 ≤ n` and `⊥` for `n < 0`. -/
noncomputable def eulerWeightComplex (n : ℤ) : Submodule ℂ (Polynomial ℂ) :=
  if 0 ≤ n then Submodule.span ℂ {Polynomial.X ^ n.toNat} else ⊥

/-- Definitional equation for `TauCeti.FormalVertexAxioms.eulerWeightComplex`. -/
lemma eulerWeightComplex_def (n : ℤ) :
    eulerWeightComplex n = if 0 ≤ n then Submodule.span ℂ {Polynomial.X ^ n.toNat} else ⊥ := by rfl

/-- For `n < 0`, `eulerWeightComplex n = ⊥`. -/
@[simp] theorem eulerWeightComplex_of_neg {n : ℤ} (hn : n < 0) : eulerWeightComplex n = ⊥ := by
  simp [eulerWeightComplex, not_le.mpr hn]

/-- For `k : ℕ`, `eulerWeightComplex k = Submodule.span ℂ {X ^ k}`. -/
@[simp] theorem eulerWeightComplex_natCast (k : ℕ) :
    eulerWeightComplex (k : ℤ) = Submodule.span ℂ {Polynomial.X ^ k} := by simp [eulerWeightComplex]

private lemma eulerWeightComplex_le_ker_lcoeff {m : ℤ} {k : ℕ} (hmk : m ≠ (k : ℤ)) :
    eulerWeightComplex m ≤ LinearMap.ker (Polynomial.lcoeff ℂ k) := by
  rcases lt_or_ge m 0 with hm | hm
  · simp [eulerWeightComplex_of_neg hm]
  · obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [eulerWeightComplex_natCast, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker,
      Polynomial.lcoeff_apply]
    simp [Polynomial.coeff_X_pow, show k ≠ r from fun h ↦ hmk (h ▸ rfl)]

/-- **Positive witness 2**: `Polynomial ℂ` with zero derivation, `eulerOperatorComplex`, and
`eulerWeightComplex` satisfies `IsGradingRestricted` with infinitely many nontrivial weight spaces.
-/
theorem isGradingRestricted_euler_polynomial_complex :
    ((0 : Derivation ℂ (Polynomial ℂ) (Polynomial ℂ)).formalVertexAxioms).IsGradingRestricted
      eulerOperatorComplex eulerWeightComplex ∧
    ∀ k : ℕ, Nontrivial (eulerWeightComplex (k : ℤ)) := by
  refine ⟨?_, fun k ↦ ⟨⟨0, Submodule.zero_mem _⟩,
    ⟨Polynomial.X ^ k, by rw [eulerWeightComplex_natCast]; exact Submodule.subset_span rfl⟩,
    fun h ↦ pow_ne_zero k Polynomial.X_ne_zero (congrArg Subtype.val h).symm⟩⟩
  refine
    { isInternal := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top
        eulerWeightComplex).mpr ⟨iSupIndep_def.mpr fun i ↦ ?_, eq_top_iff.mpr fun p _ ↦ ?_⟩
      eigenspace := fun n p hp ↦ ?_
      lowerTrunc := ⟨0, fun n hn ↦ eulerWeightComplex_of_neg hn⟩
      finiteDim := fun n ↦ by
        rcases lt_or_ge n 0 with hn | hn
        · rw [eulerWeightComplex_of_neg hn]; infer_instance
        · obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hn
          rw [eulerWeightComplex_natCast]
          exact Module.Finite.span_of_finite ℂ (Set.finite_singleton _)
      vacuum_mem := by
        rw [Derivation.formalVertexAxioms_vacuum, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
          eulerWeightComplex_natCast, pow_zero]
        exact Submodule.subset_span rfl
      ncoeff_mem := fun {m n} k {u v} hu hv ↦ ?_ }
  · rcases lt_or_ge i 0 with hi | hi
    · simp [eulerWeightComplex_of_neg hi]
    · obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hi
      rw [Submodule.disjoint_def]; intro p hp₁ hp₂
      rw [eulerWeightComplex_natCast, Submodule.mem_span_singleton] at hp₁
      obtain ⟨c, rfl⟩ := hp₁
      have hker : (⨆ j, ⨆ (_ : j ≠ (r : ℤ)), eulerWeightComplex j) ≤
          LinearMap.ker (Polynomial.lcoeff ℂ r) :=
        iSup_le fun j ↦ iSup_le fun hjr ↦ eulerWeightComplex_le_ker_lcoeff hjr
      have hc0 := LinearMap.mem_ker.mp (hker hp₂)
      simp only [Polynomial.lcoeff_apply, AddMonoidAlgebra.coeff_smul_apply,
        Polynomial.coeff_X_pow_self, smul_eq_mul, mul_one] at hc0
      simp [hc0]
  · rw [p.as_sum_support_C_mul_X_pow]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [← Polynomial.smul_eq_C_mul]
    refine Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (k : ℤ) ?_)
    rw [eulerWeightComplex_natCast]; exact Submodule.subset_span rfl
  · rcases lt_or_ge n 0 with hn | hn
    · rw [eulerWeightComplex_of_neg hn, Submodule.mem_bot] at hp; simp [hp]
    · obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      rw [eulerWeightComplex_natCast, Submodule.mem_span_singleton] at hp
      obtain ⟨c, rfl⟩ := hp
      rw [map_smul, eulerOperatorComplex_X_pow, Int.cast_natCast, smul_comm]
  · rcases eq_or_ne k (-1) with rfl | hk; swap
    · rw [LinearMap.congr_fun (ncoeff_zero_derivation_of_ne_neg_one u hk) v]
      exact Submodule.zero_mem _
    rw [Derivation.ncoeff_neg_one_formalVertexAxioms_field_apply]
    rcases lt_or_ge m 0 with hm | hm
    · rw [eulerWeightComplex_of_neg hm, Submodule.mem_bot] at hu; simp [hu]
    rcases lt_or_ge n 0 with hn | hn
    · rw [eulerWeightComplex_of_neg hn, Submodule.mem_bot] at hv; simp [hv]
    obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [eulerWeightComplex_natCast, Submodule.mem_span_singleton] at hu hv
    obtain ⟨a, rfl⟩ := hu; obtain ⟨b, rfl⟩ := hv
    have hidx : (r : ℤ) + (s : ℤ) - -1 - 1 = ((r + s : ℕ) : ℤ) := by omega
    rw [hidx, eulerWeightComplex_natCast, smul_mul_smul_comm, ← pow_add]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- **Negative witness**: `Polynomial ℂ` with `L0 = 0` and trivial weight grading concentrated in
degree `0` fails `IsGradingRestricted` because `Polynomial ℂ` is infinite-dimensional over `ℂ`. -/
theorem not_isGradingRestricted_trivial_polynomial_complex :
    ¬ ((0 : Derivation ℂ (Polynomial ℂ) (Polynomial ℂ)).formalVertexAxioms).IsGradingRestricted 0
      (fun n : ℤ ↦ if n = 0 then ⊤ else ⊥) := by
  intro h
  have hfinTop : Module.Finite ℂ (⊤ : Submodule ℂ (Polynomial ℂ)) := by simpa using h.finiteDim 0
  have : Module.Finite ℂ (Polynomial ℂ) := Module.Finite.equiv Submodule.topEquiv
  have : Finite ℕ :=
    @Fintype.finite ℕ (FiniteDimensional.fintypeBasisIndex (Polynomial.basisMonomials ℂ))
  exact not_finite ℕ

/-- Non-vacuity and separation witnesses for `Equiv.Perm.IsShuffleAlternating` at `(n, s) = (2, 1)`:
`z ↦ z 0 + z 1` is `(2, 1)`-shuffle-alternating while `z ↦ z 0` is not. -/
theorem isShuffleAlternating_two_one_witnesses :
    Equiv.Perm.IsShuffleAlternating 2 1 (fun (_ : Fin 2 → ℂ) (z : Fin 2 → ℂ) ↦ z 0 + z 1) ∧
    ¬ Equiv.Perm.IsShuffleAlternating 2 1 (fun (_ : Fin 2 → ℂ) (z : Fin 2 → ℂ) ↦ z 0) := by
  rw [Equiv.Perm.isShuffleAlternating_two_one_iff, Equiv.Perm.isShuffleAlternating_two_one_iff]
  refine ⟨fun _ z _ ↦ by simp [add_comm], fun h ↦ ?_⟩
  have hz : (fun i : Fin 2 ↦ (i.val : ℂ)) ∈ Complex.configSpace 2 :=
    fun i j hij ↦ Fin.ext (Nat.cast_injective hij)
  have h01 := h 0 (fun i : Fin 2 ↦ (i.val : ℂ)) hz
  simp at h01

end Witnesses

end TauCeti.FormalVertexAxioms
