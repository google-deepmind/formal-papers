module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Dynamics.BirkhoffSum.Average
public import TauCeti.Dynamics.BirkhoffSum.Average

import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Algebraic, Order, and Asymptotic Properties of Birkhoff Sums and Averages

This module develops general algebraic, order-theoretic, and topological/normed-space properties of
Birkhoff sums (`birkhoffSum`) and Birkhoff averages (`birkhoffAverage`) for discrete-time dynamical
systems `T : X → X`:

- Sum recovery from Birkhoff averages (`smul_birkhoffAverage_eq_birkhoffSum`,
  `mul_birkhoffAverage_eq_birkhoffSum`), evaluation on constant potentials (`birkhoffSum_const`,
  `birkhoffAverage_const`), and scalar homogeneity (`birkhoffSum_smul`, `birkhoffAverage_smul`).
- Pullback invariance along semiconjugacies (`Function.Semiconj.birkhoffSum_comp`,
  `Function.Semiconj.birkhoffAverage_comp`), factor projections and additive potentials on product
  dynamical systems (`birkhoffSum_prod_fst`, `birkhoffSum_prod_snd`, `birkhoffSum_prod_add`,
  `birkhoffAverage_prod_fst`, `birkhoffAverage_prod_snd`, `birkhoffAverage_prod_add`), and
  telescoping coboundary identities (`birkhoffSum_sub_comp`, `birkhoffAverage_sub_comp`).
- Pointwise and finite-orbit monotonicity and upper and lower bounds
  (`birkhoffSum_mono_of_forall_le`, `birkhoffSum_mono`, `birkhoffSum_le_nsmul_of_forall_le`,
  `nsmul_le_birkhoffSum_of_forall_le`, `birkhoffAverage_mono_of_forall_le`,
  `birkhoffAverage_mono`, `birkhoffAverage_le_of_forall_le`, `le_birkhoffAverage_of_forall_le`).
- One-step shift recurrences (`birkhoffAverage_succ_nsmul`, `birkhoffAverage_succ_eq_smul_add`,
  `birkhoffAverage_apply_eq_of_ne_zero`), asymptotic shift equivalence along orbits in topological
  vector spaces (`tendsto_birkhoffAverage_apply_iff`, `tendsto_birkhoffAverage_iterate_iff`),
  asymptotic vanishing of bounded coboundaries
  (`tendsto_birkhoffAverage_coboundary_of_isBounded_range`,
  `tendsto_birkhoffAverage_coboundary_of_norm_le`), and periodic-orbit multi-period identities and
  convergence (`Function.IsPeriodicPt.birkhoffSum_mul`,
  `Function.IsPeriodicPt.tendsto_birkhoffAverage`, complementing
  `Function.IsPeriodicPt.birkhoffAverage_mul` from `TauCeti.Dynamics.BirkhoffSum.Average`).

## Main declarations

- `smul_birkhoffAverage_eq_birkhoffSum`, `birkhoffSum_const_apply`, `birkhoffAverage_const_apply`,
  `birkhoffSum_smul`, `birkhoffAverage_smul`: sum recovery, constant potentials, and scalar
  homogeneity.
- `Function.Semiconj.birkhoffSum_comp`, `Function.Semiconj.birkhoffAverage_comp`,
  `birkhoffSum_prod_add`, `birkhoffAverage_prod_add`, `birkhoffSum_sub_comp`,
  `birkhoffAverage_sub_comp`: semiconjugacy pullbacks, product systems, and telescoping
  coboundaries.
- `birkhoffSum_mono_of_forall_le`, `birkhoffSum_mono`, `birkhoffAverage_mono_of_forall_le`,
  `birkhoffAverage_mono`, `birkhoffAverage_le_of_forall_le`, `le_birkhoffAverage_of_forall_le`:
  order monotonicity and finite-orbit bounds.
- `tendsto_birkhoffAverage_apply_iff`, `tendsto_birkhoffAverage_iterate_iff`,
  `tendsto_birkhoffAverage_coboundary_of_isBounded_range`,
  `Function.IsPeriodicPt.tendsto_birkhoffAverage`: shift invariance of convergence, vanishing of
  bounded coboundaries, and convergence along periodic orbits.

## References

* Matias Alvarado, Nicolás Arévalo-Hurtado, *The Lyapunov spectrum for Schneider map on
  $p\mathbb{Z}_p$*, arXiv:2601.05915 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Function
open scoped Topology

section AlgebraicIdentities

/-- Multiplying the `n`-th Birkhoff average by `(n : R)` recovers the `n`-th Birkhoff sum whenever
`(n : R) ≠ 0`. -/
theorem smul_birkhoffAverage_eq_birkhoffSum (R : Type*) [DivisionSemiring R] {X M : Type*}
    [AddCommMonoid M] [Module R M] (T : X → X) (φ : X → M) {n : ℕ} (hn : (n : R) ≠ 0) (x : X) :
    (n : R) • birkhoffAverage R T φ n x = birkhoffSum T φ n x :=
  smul_inv_smul₀ hn (birkhoffSum T φ n x)

/-- Multiplying the `n`-th Birkhoff average of a scalar-valued potential `φ : X → R` by `(n : R)`
recovers the `n`-th Birkhoff sum whenever `(n : R) ≠ 0`. -/
theorem mul_birkhoffAverage_eq_birkhoffSum {R X : Type*} [DivisionSemiring R] (T : X → X)
    (φ : X → R) {n : ℕ} (hn : (n : R) ≠ 0) (x : X) :
    (n : R) * birkhoffAverage R T φ n x = birkhoffSum T φ n x :=
  smul_birkhoffAverage_eq_birkhoffSum R T φ hn x

/-- The `n`-th Birkhoff sum of a constant potential `fun _ ↦ c` at `x` equals `n • c`. -/
@[simp]
theorem birkhoffSum_const_apply {X M : Type*} [AddCommMonoid M] (T : X → X) (c : M) (n : ℕ)
    (x : X) : birkhoffSum T (fun _ ↦ c) n x = n • c :=
  birkhoffSum_apply_of_comp_eq rfl n x

/-- The `n`-th Birkhoff average of a constant potential `fun _ ↦ c` at `x` equals `c` whenever
`(n : R) ≠ 0`. -/
theorem birkhoffAverage_const_apply (R : Type*) [DivisionSemiring R] {X M : Type*}
    [AddCommMonoid M] [Module R M] (T : X → X) (c : M) {n : ℕ} (hn : (n : R) ≠ 0) (x : X) :
    birkhoffAverage R T (fun _ ↦ c) n x = c :=
  birkhoffAverage_apply_of_comp_eq R rfl hn x

/-- Pointwise scalar homogeneity of Birkhoff sums under a distributive scalar action. -/
theorem birkhoffSum_smul_apply {S X M : Type*} [AddCommMonoid M] [DistribSMul S M] (T : X → X)
    (c : S) (φ : X → M) (n : ℕ) (x : X) :
    birkhoffSum T (fun y ↦ c • φ y) n x = c • birkhoffSum T φ n x := by
  simp only [birkhoffSum, Finset.smul_sum]

/-- Scalar homogeneity of Birkhoff sums under a distributive scalar action. -/
@[simp]
theorem birkhoffSum_smul {S X M : Type*} [AddCommMonoid M] [DistribSMul S M] (T : X → X) (c : S)
    (φ : X → M) (n : ℕ) : birkhoffSum T (c • φ) n = c • birkhoffSum T φ n :=
  funext <| birkhoffSum_smul_apply T c φ n

/-- Pointwise scalar homogeneity of Birkhoff averages under a commuting distributive scalar
action. -/
theorem birkhoffAverage_smul_apply (R : Type*) [DivisionSemiring R] {S X M : Type*}
    [AddCommMonoid M] [Module R M] [DistribSMul S M] [SMulCommClass R S M] (T : X → X) (c : S)
    (φ : X → M) (n : ℕ) (x : X) :
    birkhoffAverage R T (fun y ↦ c • φ y) n x = c • birkhoffAverage R T φ n x := by
  rw [birkhoffAverage, birkhoffAverage, birkhoffSum_smul_apply, smul_comm]

/-- Scalar homogeneity of Birkhoff averages under a commuting distributive scalar action. -/
@[simp]
theorem birkhoffAverage_smul (R : Type*) [DivisionSemiring R] {S X M : Type*} [AddCommMonoid M]
    [Module R M] [DistribSMul S M] [SMulCommClass R S M] (T : X → X) (c : S) (φ : X → M) (n : ℕ) :
    birkhoffAverage R T (c • φ) n = c • birkhoffAverage R T φ n :=
  funext <| birkhoffAverage_smul_apply R T c φ n

/-- If `π : X → Y` semiconjugates `T` to `S`, then the Birkhoff sum of `ψ ∘ π` under `T` at `x`
equals the Birkhoff sum of `ψ` under `S` at `π x`. -/
theorem Function.Semiconj.birkhoffSum_comp_apply {X Y M : Type*} [AddCommMonoid M] {π : X → Y}
    {T : X → X} {S : Y → Y} (hπ : Function.Semiconj π T S) (ψ : Y → M) (n : ℕ) (x : X) :
    birkhoffSum T (ψ ∘ π) n x = birkhoffSum S ψ n (π x) := by
  simp only [birkhoffSum, comp_apply, hπ.iterate_right _ x]

/-- Function-level pullback identity for Birkhoff sums along a semiconjugacy `π : X → Y`. -/
theorem Function.Semiconj.birkhoffSum_comp {X Y M : Type*} [AddCommMonoid M] {π : X → Y}
    {T : X → X} {S : Y → Y} (hπ : Function.Semiconj π T S) (ψ : Y → M) (n : ℕ) :
    birkhoffSum T (ψ ∘ π) n = birkhoffSum S ψ n ∘ π :=
  funext <| hπ.birkhoffSum_comp_apply ψ n

/-- If `π : X → Y` semiconjugates `T` to `S`, then the Birkhoff average of `ψ ∘ π` under `T` at
`x` equals the Birkhoff average of `ψ` under `S` at `π x`. -/
theorem Function.Semiconj.birkhoffAverage_comp_apply (R : Type*) [DivisionSemiring R]
    {X Y M : Type*} [AddCommMonoid M] [Module R M] {π : X → Y} {T : X → X} {S : Y → Y}
    (hπ : Function.Semiconj π T S) (ψ : Y → M) (n : ℕ) (x : X) :
    birkhoffAverage R T (ψ ∘ π) n x = birkhoffAverage R S ψ n (π x) := by
  simp only [birkhoffAverage, hπ.birkhoffSum_comp_apply]

/-- Function-level pullback identity for Birkhoff averages along a semiconjugacy `π : X → Y`. -/
theorem Function.Semiconj.birkhoffAverage_comp (R : Type*) [DivisionSemiring R] {X Y M : Type*}
    [AddCommMonoid M] [Module R M] {π : X → Y} {T : X → X} {S : Y → Y}
    (hπ : Function.Semiconj π T S) (ψ : Y → M) (n : ℕ) :
    birkhoffAverage R T (ψ ∘ π) n = birkhoffAverage R S ψ n ∘ π :=
  funext <| hπ.birkhoffAverage_comp_apply R ψ n

/-- On a product dynamical system `Prod.map f g`, the Birkhoff sum of a potential depending only on
the first coordinate coincides with the Birkhoff sum on the first factor. -/
@[simp]
theorem birkhoffSum_prod_fst {X Y M : Type*} [AddCommMonoid M] (f : X → X) (g : Y → Y)
    (φ : X → M) (n : ℕ) (p : X × Y) :
    birkhoffSum (Prod.map f g) (fun q ↦ φ q.1) n p = birkhoffSum f φ n p.1 :=
  Semiconj.birkhoffSum_comp_apply (π := Prod.fst) (T := Prod.map f g) (fun _ ↦ rfl) φ n p

/-- On a product dynamical system `Prod.map f g`, the Birkhoff sum of a potential depending only on
the second coordinate coincides with the Birkhoff sum on the second factor. -/
@[simp]
theorem birkhoffSum_prod_snd {X Y M : Type*} [AddCommMonoid M] (f : X → X) (g : Y → Y)
    (ψ : Y → M) (n : ℕ) (p : X × Y) :
    birkhoffSum (Prod.map f g) (fun q ↦ ψ q.2) n p = birkhoffSum g ψ n p.2 :=
  Semiconj.birkhoffSum_comp_apply (π := Prod.snd) (T := Prod.map f g) (fun _ ↦ rfl) ψ n p

/-- On a product dynamical system `Prod.map f g`, the Birkhoff sum of a separable additive
potential `(x, y) ↦ φ x + ψ y` splits into the sum of the factor Birkhoff sums. -/
theorem birkhoffSum_prod_add {X Y M : Type*} [AddCommMonoid M] (f : X → X) (g : Y → Y)
    (φ : X → M) (ψ : Y → M) (n : ℕ) (p : X × Y) :
    birkhoffSum (Prod.map f g) (fun q ↦ φ q.1 + ψ q.2) n p =
      birkhoffSum f φ n p.1 + birkhoffSum g ψ n p.2 := by
  rw [show (fun q : X × Y ↦ φ q.1 + ψ q.2) = (fun q ↦ φ q.1) + (fun q ↦ ψ q.2) from rfl,
    birkhoffSum_add_apply, birkhoffSum_prod_fst, birkhoffSum_prod_snd]

/-- On a product dynamical system `Prod.map f g`, the Birkhoff average of a potential depending
only on the first coordinate coincides with the Birkhoff average on the first factor. -/
@[simp]
theorem birkhoffAverage_prod_fst (R : Type*) [DivisionSemiring R] {X Y M : Type*}
    [AddCommMonoid M] [Module R M] (f : X → X) (g : Y → Y) (φ : X → M) (n : ℕ) (p : X × Y) :
    birkhoffAverage R (Prod.map f g) (fun q ↦ φ q.1) n p = birkhoffAverage R f φ n p.1 := by
  simp only [birkhoffAverage, birkhoffSum_prod_fst]

/-- On a product dynamical system `Prod.map f g`, the Birkhoff average of a potential depending
only on the second coordinate coincides with the Birkhoff average on the second factor. -/
@[simp]
theorem birkhoffAverage_prod_snd (R : Type*) [DivisionSemiring R] {X Y M : Type*}
    [AddCommMonoid M] [Module R M] (f : X → X) (g : Y → Y) (ψ : Y → M) (n : ℕ) (p : X × Y) :
    birkhoffAverage R (Prod.map f g) (fun q ↦ ψ q.2) n p = birkhoffAverage R g ψ n p.2 := by
  simp only [birkhoffAverage, birkhoffSum_prod_snd]

/-- On a product dynamical system `Prod.map f g`, the Birkhoff average of a separable additive
potential `(x, y) ↦ φ x + ψ y` splits into the sum of the factor Birkhoff averages. -/
theorem birkhoffAverage_prod_add (R : Type*) [DivisionSemiring R] {X Y M : Type*}
    [AddCommMonoid M] [Module R M] (f : X → X) (g : Y → Y) (φ : X → M) (ψ : Y → M) (n : ℕ)
    (p : X × Y) :
    birkhoffAverage R (Prod.map f g) (fun q ↦ φ q.1 + ψ q.2) n p =
      birkhoffAverage R f φ n p.1 + birkhoffAverage R g ψ n p.2 := by
  rw [show (fun q : X × Y ↦ φ q.1 + ψ q.2) = (fun q ↦ φ q.1) + (fun q ↦ ψ q.2) from rfl,
    birkhoffAverage_add_apply, birkhoffAverage_prod_fst, birkhoffAverage_prod_snd]

/-- Telescoping identity for the Birkhoff sum of a coboundary `y ↦ u (T y) - u y` at `x`. -/
theorem birkhoffSum_sub_comp_apply {X G : Type*} [AddCommGroup G] (T : X → X) (u : X → G) (n : ℕ)
    (x : X) : birkhoffSum T (fun y ↦ u (T y) - u y) n x = u (T^[n] x) - u x := by
  rw [show (fun y ↦ u (T y) - u y) = u ∘ T - u from rfl, birkhoffSum_sub_apply,
    birkhoffSum_comp_apply, birkhoffSum_apply_sub_birkhoffSum]

/-- Function-level telescoping identity for the Birkhoff sum of a coboundary `u ∘ T - u`. -/
theorem birkhoffSum_sub_comp {X G : Type*} [AddCommGroup G] (T : X → X) (u : X → G) (n : ℕ) :
    birkhoffSum T (u ∘ T - u) n = u ∘ T^[n] - u :=
  funext <| birkhoffSum_sub_comp_apply T u n

/-- Telescoping formula for the Birkhoff average of a coboundary `y ↦ u (T y) - u y` at `x`. -/
theorem birkhoffAverage_sub_comp_apply (R : Type*) [DivisionSemiring R] {X G : Type*}
    [AddCommGroup G] [Module R G] (T : X → X) (u : X → G) (n : ℕ) (x : X) :
    birkhoffAverage R T (fun y ↦ u (T y) - u y) n x = (n : R)⁻¹ • (u (T^[n] x) - u x) := by
  rw [birkhoffAverage, birkhoffSum_sub_comp_apply]

/-- Function-level telescoping formula for the Birkhoff average of a coboundary `u ∘ T - u`. -/
theorem birkhoffAverage_sub_comp (R : Type*) [DivisionSemiring R] {X G : Type*} [AddCommGroup G]
    [Module R G] (T : X → X) (u : X → G) (n : ℕ) :
    birkhoffAverage R T (u ∘ T - u) n = (n : R)⁻¹ • (u ∘ T^[n] - u) :=
  funext <| birkhoffAverage_sub_comp_apply R T u n

end AlgebraicIdentities

section OrderBounds

/-- Finite-orbit monotonicity of Birkhoff sums in a preordered additive commutative monoid: if
`φ (T^[k] x) ≤ ψ (T^[k] x)` for all `k < n`, then `birkhoffSum T φ n x ≤ birkhoffSum T ψ n x`. -/
theorem birkhoffSum_mono_of_forall_le {X M : Type*} [AddCommMonoid M] [Preorder M]
    [IsOrderedAddMonoid M] {T : X → X} {φ ψ : X → M} {n : ℕ} {x : X}
    (h : ∀ k < n, φ (T^[k] x) ≤ ψ (T^[k] x)) : birkhoffSum T φ n x ≤ birkhoffSum T ψ n x :=
  Finset.sum_le_sum fun k hk ↦ h k (Finset.mem_range.mp hk)

/-- Pointwise monotonicity of Birkhoff sums in a preordered additive commutative monoid. -/
theorem birkhoffSum_mono {X M : Type*} [AddCommMonoid M] [Preorder M] [IsOrderedAddMonoid M]
    {T : X → X} {φ ψ : X → M} (h : ∀ x, φ x ≤ ψ x) (n : ℕ) (x : X) :
    birkhoffSum T φ n x ≤ birkhoffSum T ψ n x :=
  birkhoffSum_mono_of_forall_le fun k _ ↦ h (T^[k] x)

/-- Upper bound `n • B` on `birkhoffSum T φ n x` when `φ (T^[k] x) ≤ B` along the first `n` orbit
points. -/
theorem birkhoffSum_le_nsmul_of_forall_le {X M : Type*} [AddCommMonoid M] [Preorder M]
    [IsOrderedAddMonoid M] {T : X → X} {φ : X → M} {B : M} {n : ℕ} {x : X}
    (h : ∀ k < n, φ (T^[k] x) ≤ B) : birkhoffSum T φ n x ≤ n • B := by
  simpa only [birkhoffSum, Finset.sum_const, Finset.card_range] using
    Finset.sum_le_sum fun k hk ↦ h k (Finset.mem_range.mp hk)

/-- Lower bound `n • b` on `birkhoffSum T φ n x` when `b ≤ φ (T^[k] x)` along the first `n` orbit
points. -/
theorem nsmul_le_birkhoffSum_of_forall_le {X M : Type*} [AddCommMonoid M] [Preorder M]
    [IsOrderedAddMonoid M] {T : X → X} {φ : X → M} {b : M} {n : ℕ} {x : X}
    (h : ∀ k < n, b ≤ φ (T^[k] x)) : n • b ≤ birkhoffSum T φ n x := by
  simpa only [birkhoffSum, Finset.sum_const, Finset.card_range] using
    Finset.sum_le_sum fun k hk ↦ h k (Finset.mem_range.mp hk)

/-- Finite-orbit monotonicity of real-scalar Birkhoff averages in a preordered `ℝ`-module with
non-negative scalar monotonicity: if `φ (T^[k] x) ≤ ψ (T^[k] x)` for all `k < n`, then
`birkhoffAverage ℝ T φ n x ≤ birkhoffAverage ℝ T ψ n x`. -/
theorem birkhoffAverage_mono_of_forall_le {X M : Type*} [AddCommMonoid M] [Preorder M]
    [IsOrderedAddMonoid M] [Module ℝ M] [PosSMulMono ℝ M] {T : X → X} {φ ψ : X → M} {n : ℕ}
    {x : X} (h : ∀ k < n, φ (T^[k] x) ≤ ψ (T^[k] x)) :
    birkhoffAverage ℝ T φ n x ≤ birkhoffAverage ℝ T ψ n x :=
  smul_le_smul_of_nonneg_left (birkhoffSum_mono_of_forall_le h)
    (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- Pointwise monotonicity of real-scalar Birkhoff averages in a preordered `ℝ`-module with
non-negative scalar monotonicity. -/
theorem birkhoffAverage_mono {X M : Type*} [AddCommMonoid M] [Preorder M] [IsOrderedAddMonoid M]
    [Module ℝ M] [PosSMulMono ℝ M] {T : X → X} {φ ψ : X → M} (h : ∀ x, φ x ≤ ψ x) (n : ℕ)
    (x : X) : birkhoffAverage ℝ T φ n x ≤ birkhoffAverage ℝ T ψ n x :=
  birkhoffAverage_mono_of_forall_le fun k _ ↦ h (T^[k] x)

/-- Upper bound `B` on the real-scalar Birkhoff average `birkhoffAverage ℝ T φ n x` in a preordered
`ℝ`-module with non-negative scalar monotonicity when `0 < n` and `φ (T^[k] x) ≤ B` for all
`k < n`. -/
theorem birkhoffAverage_le_of_forall_le {X M : Type*} [AddCommMonoid M] [Preorder M]
    [IsOrderedAddMonoid M] [Module ℝ M] [PosSMulMono ℝ M] {T : X → X} {φ : X → M} {B : M}
    {n : ℕ} (hn : 0 < n) {x : X} (h : ∀ k < n, φ (T^[k] x) ≤ B) :
    birkhoffAverage ℝ T φ n x ≤ B := by
  rw [← birkhoffAverage_const_apply ℝ T B (Nat.cast_ne_zero.mpr hn.ne') x]
  exact birkhoffAverage_mono_of_forall_le h

/-- Lower bound `b` on the real-scalar Birkhoff average `birkhoffAverage ℝ T φ n x` in a preordered
`ℝ`-module with non-negative scalar monotonicity when `0 < n` and `b ≤ φ (T^[k] x)` for all
`k < n`. -/
theorem le_birkhoffAverage_of_forall_le {X M : Type*} [AddCommMonoid M] [Preorder M]
    [IsOrderedAddMonoid M] [Module ℝ M] [PosSMulMono ℝ M] {T : X → X} {φ : X → M} {b : M}
    {n : ℕ} (hn : 0 < n) {x : X} (h : ∀ k < n, b ≤ φ (T^[k] x)) :
    b ≤ birkhoffAverage ℝ T φ n x := by
  rw [← birkhoffAverage_const_apply ℝ T b (Nat.cast_ne_zero.mpr hn.ne') x]
  exact birkhoffAverage_mono_of_forall_le h

end OrderBounds

section ShiftAndPeriodic

/-- Unnormalized one-step shift recurrence relating `birkhoffAverage ℝ T φ (n + 1) x` and
`birkhoffAverage ℝ T φ n (T x)`. -/
theorem birkhoffAverage_succ_nsmul {X E : Type*} [AddCommMonoid E] [Module ℝ E] (T : X → X)
    (φ : X → E) (n : ℕ) (x : X) :
    ((n : ℝ) + 1) • birkhoffAverage ℝ T φ (n + 1) x =
      φ x + (n : ℝ) • birkhoffAverage ℝ T φ n (T x) := by
  rw [← Nat.cast_add_one,
    smul_birkhoffAverage_eq_birkhoffSum ℝ T φ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) x,
    birkhoffSum_succ_apply']
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [smul_birkhoffAverage_eq_birkhoffSum ℝ T φ (Nat.cast_ne_zero.mpr hn) (T x)]

/-- Convex-combination recurrence expressing `birkhoffAverage ℝ T φ (n + 1) x` in terms of
`birkhoffAverage ℝ T φ n (T x)` and `φ x`. -/
theorem birkhoffAverage_succ_eq_smul_add {X E : Type*} [AddCommMonoid E] [Module ℝ E] (T : X → X)
    (φ : X → E) (n : ℕ) (x : X) :
    birkhoffAverage ℝ T φ (n + 1) x =
      ((n : ℝ) / ((n : ℝ) + 1)) • birkhoffAverage ℝ T φ n (T x) + ((n : ℝ) + 1)⁻¹ • φ x := by
  have hn1 : (n : ℝ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  rw [← inv_smul_smul₀ hn1 (birkhoffAverage ℝ T φ (n + 1) x), birkhoffAverage_succ_nsmul,
    smul_add, smul_smul, inv_mul_eq_div, add_comm]

/-- Inverse one-step shift formula expressing `birkhoffAverage ℝ T φ n (T x)` in terms of
`birkhoffAverage ℝ T φ (n + 1) x` and `φ x` when `n ≠ 0`. -/
theorem birkhoffAverage_apply_eq_of_ne_zero {X E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : X → X) (φ : X → E) {n : ℕ} (hn : n ≠ 0) (x : X) :
    birkhoffAverage ℝ T φ n (T x) =
      (((n : ℝ) + 1) / (n : ℝ)) • birkhoffAverage ℝ T φ (n + 1) x - (n : ℝ)⁻¹ • φ x := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hsub : (n : ℝ) • birkhoffAverage ℝ T φ n (T x) =
      ((n : ℝ) + 1) • birkhoffAverage ℝ T φ (n + 1) x - φ x :=
    eq_sub_of_add_eq' (birkhoffAverage_succ_nsmul T φ n x).symm
  rw [← inv_smul_smul₀ hn' (birkhoffAverage ℝ T φ n (T x)), hsub, smul_sub, smul_smul,
    inv_mul_eq_div]

private lemma tendsto_inv_natCast_atTop_zero :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))

private lemma tendsto_natCast_add_one_div_atTop :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
  have h_ev : (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) =ᶠ[atTop] fun n : ℕ ↦ 1 + (n : ℝ)⁻¹ := by
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [add_div, div_self hn', one_div]
  rw [tendsto_congr' h_ev]
  simpa using tendsto_const_nhds.add tendsto_inv_natCast_atTop_zero

private lemma tendsto_natCast_div_add_one_atTop :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
  have h_eq : (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) =
      fun n : ℕ ↦ (((n : ℝ) + 1) / (n : ℝ))⁻¹ := by
    ext n
    rw [inv_div]
  rw [h_eq]
  simpa only [inv_one] using tendsto_natCast_add_one_div_atTop.inv₀ one_ne_zero

/-- In a topological `ℝ`-module, the Birkhoff averages at `T x` converge to `α` if and only if the
Birkhoff averages at `x` converge to `α`. -/
theorem tendsto_birkhoffAverage_apply_iff {X E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [Module ℝ E] [ContinuousSMul ℝ E] {T : X → X} {φ : X → E} {x : X}
    {α : E} :
    Tendsto (fun n ↦ birkhoffAverage ℝ T φ n (T x)) atTop (𝓝 α) ↔
      Tendsto (fun n ↦ birkhoffAverage ℝ T φ n x) atTop (𝓝 α) := by
  have h_inv_phi : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • φ x) atTop (𝓝 0) := by
    simpa using tendsto_inv_natCast_atTop_zero.smul_const (φ x)
  constructor
  · intro hTx
    rw [← tendsto_add_atTop_iff_nat 1]
    simp_rw [birkhoffAverage_succ_eq_smul_add T φ _ x]
    have h_inv_succ : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • φ x) atTop (𝓝 0) := by
      simpa [Nat.cast_add, Nat.cast_one] using (tendsto_add_atTop_iff_nat 1).mpr h_inv_phi
    simpa using (tendsto_natCast_div_add_one_atTop.smul hTx).add h_inv_succ
  · intro hx
    have h_ev : (fun n ↦ birkhoffAverage ℝ T φ n (T x)) =ᶠ[atTop]
        fun n ↦
          (((n : ℝ) + 1) / (n : ℝ)) • birkhoffAverage ℝ T φ (n + 1) x - (n : ℝ)⁻¹ • φ x := by
      filter_upwards [eventually_ne_atTop 0] with n hn
      exact birkhoffAverage_apply_eq_of_ne_zero T φ hn x
    rw [tendsto_congr' h_ev]
    have hx1 : Tendsto (fun n ↦ birkhoffAverage ℝ T φ (n + 1) x) atTop (𝓝 α) :=
      (tendsto_add_atTop_iff_nat 1).mpr hx
    simpa using (tendsto_natCast_add_one_div_atTop.smul hx1).sub h_inv_phi

/-- In a topological `ℝ`-module, the Birkhoff averages at any forward iterate `T^[k] x` converge to
`α` if and only if the Birkhoff averages at `x` converge to `α`. -/
theorem tendsto_birkhoffAverage_iterate_iff {X E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [Module ℝ E] [ContinuousSMul ℝ E] {T : X → X} {φ : X → E} (k : ℕ)
    {x : X} {α : E} :
    Tendsto (fun n ↦ birkhoffAverage ℝ T φ n (T^[k] x)) atTop (𝓝 α) ↔
      Tendsto (fun n ↦ birkhoffAverage ℝ T φ n x) atTop (𝓝 α) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, tendsto_birkhoffAverage_apply_iff]

/-- In a seminormed `ℝ`-space, the Birkhoff averages of a coboundary `y ↦ u (T y) - u y` with
bounded range tend to `0` at every point `x`. -/
theorem tendsto_birkhoffAverage_coboundary_of_isBounded_range {X E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (T : X → X) {u : X → E}
    (hu : Bornology.IsBounded (Set.range u)) (x : X) :
    Tendsto (fun n ↦ birkhoffAverage ℝ T (fun y ↦ u (T y) - u y) n x) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hu
  have h_tendsto : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (M + M)) atTop (𝓝 0) := by
    simpa using tendsto_inv_natCast_atTop_zero.mul_const (M + M)
  refine squeeze_zero_norm (fun n ↦ ?_) h_tendsto
  rw [birkhoffAverage_sub_comp_apply, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg n))
  exact add_le_add (hM _ (Set.mem_range_self _)) (hM _ (Set.mem_range_self _))

/-- In a seminormed `ℝ`-space, the Birkhoff averages of a coboundary `y ↦ u (T y) - u y` of a
uniformly norm-bounded function `‖u x‖ ≤ M` tend to `0` at every point `x`. -/
theorem tendsto_birkhoffAverage_coboundary_of_norm_le {X E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (T : X → X) {u : X → E} {M : ℝ} (hu : ∀ x, ‖u x‖ ≤ M) (x : X) :
    Tendsto (fun n ↦ birkhoffAverage ℝ T (fun y ↦ u (T y) - u y) n x) atTop (𝓝 0) :=
  tendsto_birkhoffAverage_coboundary_of_isBounded_range T
    (isBounded_iff_forall_norm_le.mpr ⟨M, by rintro _ ⟨y, rfl⟩; exact hu y⟩) x

/-- At a periodic point `x` of period `p`, the Birkhoff sum over `p * q` steps equals `q` times the
single-period sum `birkhoffSum T φ p x`. -/
theorem Function.IsPeriodicPt.birkhoffSum_mul {X M : Type*} [AddCommMonoid M] {T : X → X} {x : X}
    {p : ℕ} (hx : Function.IsPeriodicPt T p x) (φ : X → M) (q : ℕ) :
    birkhoffSum T φ (p * q) x = q • birkhoffSum T φ p x := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, birkhoffSum_add_right_apply, ih, (hx.mul_const q).eq, add_nsmul, one_nsmul]

/-- At a periodic point `x` of positive period `0 < p`, the Birkhoff averages of any observable
`φ : X → E` valued in a seminormed `ℝ`-space converge to the period average
`birkhoffAverage ℝ T φ p x`. -/
theorem Function.IsPeriodicPt.tendsto_birkhoffAverage {X E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {T : X → X} {x : X} {p : ℕ} (hx : Function.IsPeriodicPt T p x) (hp : 0 < p)
    (φ : X → E) :
    Tendsto (fun n ↦ birkhoffAverage ℝ T φ n x) atTop (𝓝 (birkhoffAverage ℝ T φ p x)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  let α : E := birkhoffAverage ℝ T φ p x
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  let M : ℝ := (Finset.range p).sup' ⟨0, Finset.mem_range.mpr hp⟩
    fun r ↦ ‖birkhoffSum T φ r x - (r : ℝ) • α‖
  have h_tendsto : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * M) atTop (𝓝 0) := by
    simpa using tendsto_inv_natCast_atTop_zero.mul_const M
  refine squeeze_zero_norm' ?_ h_tendsto
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hsum : birkhoffSum T φ n x - (n : ℝ) • α =
      birkhoffSum T φ (n % p) x - ((n % p : ℕ) : ℝ) • α := by
    conv_lhs => rw [← Nat.div_add_mod n p]
    rw [birkhoffSum_add_right_apply, hx.birkhoffSum_mul, (hx.mul_const (n / p)).eq,
      ← smul_birkhoffAverage_eq_birkhoffSum ℝ T φ hp' x, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      Nat.cast_add, Nat.cast_mul, mul_comm (p : ℝ), add_smul]
    exact add_sub_add_left_eq_sub _ _ _
  have havg : birkhoffAverage ℝ T φ n x - α =
      (n : ℝ)⁻¹ • (birkhoffSum T φ (n % p) x - ((n % p : ℕ) : ℝ) • α) := by
    rw [← hsum, smul_sub, ← birkhoffAverage, inv_smul_smul₀ hn']
  rw [havg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
  exact Finset.le_sup' (fun r ↦ ‖birkhoffSum T φ r x - (r : ℝ) • α‖)
    (Finset.mem_range.mpr (Nat.mod_lt n hp))

end ShiftAndPeriodic
