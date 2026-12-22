module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import TauCeti.Topology.Grassmannian.Basic

/-!
# The Subspace Grassmannian, Dimension Duality, and Canonical Bridges

This module develops the Grassmannian dimension formula $d_{\mathrm{Gr}}(k, n) = k(n - k)$ over
$\mathbb{N}$ and $\mathbb{Z}$, proves its Grassmannian duality symmetry and incidence fiber
identities, constructs the subspace Grassmannian $\mathrm{Gr}_K(k, V)$ of $k$-dimensional subspaces
of a $K$-module $V$ over a division ring $K$ together with its universal quotient bundle fiber
$V / U$ and functorial pushforwards along injective linear maps, and establishes the canonical
equivalences with projective space $\mathbb{P}(V)$, with Mathlib's quotient-rank
`Module.Grassmannian` of quotient rank $\dim_F W - k$, and with Layer 2's coordinate-space
Grassmannian `TauCeti.finiteGrassmannian`.

## Main declarations

- `grassmannianDim`, `grassmannianDimInt`: the dimension formula $k(n - k)$ of $\mathrm{Gr}(k, n)$
  over $\mathbb{N}$ and $\mathbb{Z}$, together with duality symmetry (`grassmannianDim_sub`,
  `grassmannianDim_eq_sub`, `grassmannianDimInt_sub`), incidence fiber identities, and classical
  values (`grassmannianDim_two_four`, `grassmannianDim_three_six`).
- `Submodule.IsGrassmannianSubspace`, `Grassmannian`, `Grassmannian.quotientFiber`,
  `Grassmannian.map`, `Grassmannian.mapEquiv`: the predicate characterizing finite-dimensional
  $k$-dimensional subspaces of $V$, the vector-space Grassmannian $\mathrm{Gr}_K(k, V)$, its
  universal quotient bundle fiber $V / U$, and functorial pushforwards along injective linear maps
  and linear equivalences.
- `Grassmannian.equivProjectivization`, `Grassmannian.equivModuleGrassmannian`,
  `Grassmannian.equivFiniteGrassmannian`: canonical equivalences $\mathrm{Gr}_K(1, V) \simeq
  \mathbb{P}(V)$, $\mathrm{Gr}_F(k, W) \simeq
  \mathrm{Module.Grassmannian}\,F\,W\,(\dim_F W - k)$, and
  $\mathrm{Gr}_F(r, F^N) \simeq \mathrm{TauCeti.finiteGrassmannian}\,F\,r\,N$.

## References

* C. Durán, D. Otero, *The projective symplectic geometry of higher order variational problems:
  minimality conditions*, arXiv:1510.02762 (2015) (source licensed under CC0 1.0).
-/

@[expose] public section

section GrassmannianDimension

/-- The dimension $k(n - k)$ of the Grassmannian $\mathrm{Gr}(k, n)$ of $k$-dimensional subspaces
of an $n$-dimensional vector space (equivalently, $(k - 1)$-planes in $\mathbb{P}^{n - 1}$). -/
def grassmannianDim (k n : ℕ) : ℕ :=
  k * (n - k)

/-- Definitional unfolding of `grassmannianDim`. -/
theorem grassmannianDim_def (k n : ℕ) :
    grassmannianDim k n = k * (n - k) :=
  rfl

/-- The Grassmannian of $0$-planes has dimension $0$. -/
@[simp, grind =]
theorem grassmannianDim_zero_left (n : ℕ) :
    grassmannianDim 0 n = 0 :=
  Nat.zero_mul (n - 0)

/-- The Grassmannian in ambient dimension $0$ has dimension $0$. -/
@[simp, grind =]
theorem grassmannianDim_zero_right (k : ℕ) :
    grassmannianDim k 0 = 0 := by
  rw [grassmannianDim_def, Nat.zero_sub, mul_zero]

/-- The Grassmannian $\mathrm{Gr}(k, k)$ has dimension $0$. -/
@[simp, grind =]
theorem grassmannianDim_self (k : ℕ) :
    grassmannianDim k k = 0 := by
  rw [grassmannianDim_def, Nat.sub_self, mul_zero]

/-- Codimension-$1$ subspaces $\mathrm{Gr}(k, k + 1)$ have Grassmannian dimension $k$. -/
@[simp, grind =]
theorem grassmannianDim_succ_self (k : ℕ) :
    grassmannianDim k (k + 1) = k := by
  rw [grassmannianDim_def, Nat.add_sub_cancel_left, mul_one]

/-- For $n \le k$, `grassmannianDim` at $(k, n)$ vanishes by natural subtraction truncation. -/
theorem grassmannianDim_eq_zero_of_le {k n : ℕ} (h : n ≤ k) :
    grassmannianDim k n = 0 := by
  rw [grassmannianDim_def, Nat.sub_eq_zero_of_le h, mul_zero]

/-- Projective space $\mathrm{Gr}(1, n)$ has dimension $n - 1$. -/
@[simp, grind =]
theorem grassmannianDim_one (n : ℕ) :
    grassmannianDim 1 n = n - 1 :=
  Nat.one_mul (n - 1)

/-- Projective space $\mathbb{P}^n = \mathrm{Gr}(1, n + 1)$ has dimension $n$. -/
theorem grassmannianDim_one_succ (n : ℕ) :
    grassmannianDim 1 (n + 1) = n := by
  simp

/-- Dual projective space $\mathrm{Gr}(n - 1, n)$ has dimension $n - 1$ for $1 \le n$. -/
theorem grassmannianDim_pred_self {n : ℕ} (hn : 1 ≤ n) :
    grassmannianDim (n - 1) n = n - 1 := by
  rw [grassmannianDim_def, show n - (n - 1) = 1 by omega, mul_one]

/-- Grassmannian duality symmetry: for $k \le n$, the Grassmannian $\mathrm{Gr}(n - k, n)$ has the
same dimension $k(n - k)$ as $\mathrm{Gr}(k, n)$. -/
theorem grassmannianDim_sub {k n : ℕ} (hkn : k ≤ n) :
    grassmannianDim (n - k) n = grassmannianDim k n := by
  rw [grassmannianDim_def, grassmannianDim_def, Nat.sub_sub_self hkn, Nat.mul_comm]

/-- Symmetric form of Grassmannian duality: $\dim \mathrm{Gr}(k, n) = \dim \mathrm{Gr}(n - k, n)$
for $k \le n$. -/
theorem grassmannianDim_eq_sub {k n : ℕ} (hkn : k ≤ n) :
    grassmannianDim k n = grassmannianDim (n - k) n :=
  (grassmannianDim_sub hkn).symm

/-- For $k, n \in \mathbb{N}$, `grassmannianDim` at $(k, n)$ equals $0$ if and only if $k = 0$ or
$n \le k$. -/
theorem grassmannianDim_eq_zero_iff {k n : ℕ} :
    grassmannianDim k n = 0 ↔ k = 0 ∨ n ≤ k := by
  rw [grassmannianDim_def, mul_eq_zero, Nat.sub_eq_zero_iff_le]

/-- For $0 < k < n$, the Grassmannian dimension $k(n - k)$ is strictly positive. -/
theorem grassmannianDim_pos {k n : ℕ} (hk : 0 < k) (hkn : k < n) :
    0 < grassmannianDim k n :=
  Nat.mul_pos hk (Nat.sub_pos_of_lt hkn)

/-- For $k < n$, $k \le k(n - k)$ (`grassmannianDim`). -/
theorem le_grassmannianDim_of_lt {k n : ℕ} (hkn : k < n) :
    k ≤ grassmannianDim k n :=
  Nat.le_mul_of_pos_right k (Nat.sub_pos_of_lt hkn)

/-- For $k \le n$ and $l \le n - k$, the Grassmannian $\mathrm{Gr}(n - k - l + 1, n + 1)$ of
$(n - k - l)$-planes in $\mathbb{P}^n$ has dimension $(n - k - l + 1)(k + l)$. -/
theorem grassmannianDim_plane_incidence {n k l : ℕ} (hk : k ≤ n) (hl : l ≤ n - k) :
    grassmannianDim (n - k - l + 1) (n + 1) = (n - k - l + 1) * (k + l) := by
  rw [grassmannianDim_def]
  congr 1
  omega

/-- Incidence correspondence fiber dimension identity: for $k \le n$ and $l \le n - k$,
$k + \dim \mathrm{Gr}(n - k - l, n) + l = \dim \mathrm{Gr}(n - k - l + 1, n + 1)$. -/
theorem grassmannianDim_fiber_identity {n k l : ℕ} (hk : k ≤ n) (hl : l ≤ n - k) :
    k + grassmannianDim (n - k - l) n + l = grassmannianDim (n - k - l + 1) (n + 1) := by
  rw [grassmannianDim_plane_incidence hk hl, grassmannianDim_def,
    show n - (n - k - l) = k + l by omega]
  ring

/-- Subtracted form of the incidence correspondence fiber dimension identity. -/
theorem grassmannianDim_fiber_sub {n k l : ℕ} (hk : k ≤ n) (hl : l ≤ n - k) :
    k + grassmannianDim (n - k - l) n = grassmannianDim (n - k - l + 1) (n + 1) - l := by
  rw [← grassmannianDim_fiber_identity hk hl, Nat.add_sub_cancel]

/-- The Grassmannian $\mathrm{Gr}(2, 4)$ of lines in $\mathbb{P}^3$ has dimension $4$. -/
@[simp, grind =]
theorem grassmannianDim_two_four : grassmannianDim 2 4 = 4 :=
  rfl

/-- The Grassmannian $\mathrm{Gr}(3, 6)$ of $2$-planes in $\mathbb{P}^5$ has dimension $9$. -/
@[simp, grind =]
theorem grassmannianDim_three_six : grassmannianDim 3 6 = 9 :=
  rfl

/-- The signed integer Grassmannian dimension $k(n - k) \in \mathbb{Z}$. -/
def grassmannianDimInt (k n : ℤ) : ℤ :=
  k * (n - k)

/-- Definitional unfolding of `grassmannianDimInt`. -/
theorem grassmannianDimInt_def (k n : ℤ) :
    grassmannianDimInt k n = k * (n - k) :=
  rfl

/-- At $k = 0$, `grassmannianDimInt` at $(0, n)$ equals $0$. -/
@[simp, grind =]
theorem grassmannianDimInt_zero_left (n : ℤ) :
    grassmannianDimInt 0 n = 0 :=
  zero_mul (n - 0)

/-- At $n = k$, `grassmannianDimInt` at $(k, k)$ equals $0$. -/
@[simp, grind =]
theorem grassmannianDimInt_self (k : ℤ) :
    grassmannianDimInt k k = 0 := by
  rw [grassmannianDimInt_def, sub_self, mul_zero]

/-- At $n = k + 1$, `grassmannianDimInt` at $(k, k + 1)$ equals $k$. -/
@[simp, grind =]
theorem grassmannianDimInt_succ_self (k : ℤ) :
    grassmannianDimInt k (k + 1) = k := by
  rw [grassmannianDimInt_def]
  ring

/-- At $k = 1$, `grassmannianDimInt` at $(1, n)$ equals $n - 1$. -/
@[simp, grind =]
theorem grassmannianDimInt_one (n : ℤ) :
    grassmannianDimInt 1 n = n - 1 :=
  one_mul (n - 1)

/-- Over $\mathbb{Z}$, Grassmannian duality symmetry holds unconditionally for all $k, n \in
\mathbb{Z}$. -/
theorem grassmannianDimInt_sub (k n : ℤ) :
    grassmannianDimInt (n - k) n = grassmannianDimInt k n := by
  rw [grassmannianDimInt_def, grassmannianDimInt_def]
  ring

/-- Codimension identity for the sub-Grassmannian $\mathrm{Gr}(k, n - 1) \subseteq \mathrm{Gr}(k,
n)$ of $k$-planes in a hyperplane: $k(n - k) - k((n - 1) - k) = k$. -/
theorem grassmannianDimInt_sub_pred (k n : ℤ) :
    grassmannianDimInt k n - grassmannianDimInt k (n - 1) = k := by
  rw [grassmannianDimInt_def, grassmannianDimInt_def]
  ring

/-- For $0 < k < n$ in $\mathbb{Z}$, `grassmannianDimInt` at $(k, n)$ is strictly positive. -/
theorem grassmannianDimInt_pos {k n : ℤ} (hk : 0 < k) (hkn : k < n) :
    0 < grassmannianDimInt k n :=
  mul_pos hk (sub_pos.mpr hkn)

/-- For $1 \le k$ in $\mathbb{Z}$, `grassmannianDimInt` at $(k, n)$ vanishes if and only if
$n = k$. -/
theorem grassmannianDimInt_eq_zero_iff_of_one_le {k n : ℤ} (hk : 1 ≤ k) :
    grassmannianDimInt k n = 0 ↔ n = k := by
  rw [grassmannianDimInt_def, mul_eq_zero, sub_eq_zero]
  omega

/-- For $k \le n$ in $\mathbb{N}$, casting `grassmannianDim` at $(k, n)$ to $\mathbb{Z}$ agrees
with `grassmannianDimInt` at $((k : \mathbb{Z}), (n : \mathbb{Z}))$. -/
theorem coe_grassmannianDim {k n : ℕ} (hkn : k ≤ n) :
    (grassmannianDim k n : ℤ) = grassmannianDimInt k n := by
  rw [grassmannianDim_def, grassmannianDimInt_def, Nat.cast_mul, Nat.cast_sub hkn]

end GrassmannianDimension

section GrassmannianSubspaces

/-- A submodule $U \le V$ over a division ring $K$ is a $k$-dimensional Grassmannian subspace if
it is finite-dimensional over $K$ and has dimension (`Module.finrank`) equal to $k$. -/
def Submodule.IsGrassmannianSubspace {K : Type*} [DivisionRing K] {V : Type*}
    [AddCommGroup V] [Module K V] (k : ℕ) (U : Submodule K V) : Prop :=
  FiniteDimensional K U ∧ Module.finrank K U = k

/-- Unfolding characterization of `Submodule.IsGrassmannianSubspace`. -/
@[simp, grind =]
theorem Submodule.isGrassmannianSubspace_iff {K : Type*} [DivisionRing K] {V : Type*}
    [AddCommGroup V] [Module K V] (k : ℕ) (U : Submodule K V) :
    U.IsGrassmannianSubspace k ↔ FiniteDimensional K U ∧ Module.finrank K U = k :=
  Iff.rfl

/-- The zero submodule $\bot \le V$ is a $0$-dimensional Grassmannian subspace. -/
theorem Submodule.isGrassmannianSubspace_bot (K : Type*) [DivisionRing K] (V : Type*)
    [AddCommGroup V] [Module K V] :
    (⊥ : Submodule K V).IsGrassmannianSubspace 0 :=
  ⟨inferInstance, finrank_bot K V⟩

/-- For $k \ne 0$, the zero submodule $\bot \le V$ is not a $k$-dimensional Grassmannian
subspace. -/
theorem Submodule.not_isGrassmannianSubspace_bot_of_ne_zero (K : Type*) [DivisionRing K]
    (V : Type*) [AddCommGroup V] [Module K V] {k : ℕ} (hk : k ≠ 0) :
    ¬ (⊥ : Submodule K V).IsGrassmannianSubspace k := by
  rw [Submodule.isGrassmannianSubspace_iff, finrank_bot]
  exact fun h ↦ hk h.2.symm

/-- Each coordinate line $K \cdot e_i \le K^2$ ($i \in \mathrm{Fin}\,2$) over a division ring $K$
is a $1$-dimensional Grassmannian subspace. -/
theorem Submodule.isGrassmannianSubspace_span_single_fin_two (K : Type*) [DivisionRing K]
    (i : Fin 2) :
    (Submodule.span K {(Pi.single i (1 : K) : Fin 2 → K)}).IsGrassmannianSubspace 1 := by
  refine ⟨inferInstance, finrank_span_singleton ?_⟩
  intro h
  exact (one_ne_zero : (1 : K) ≠ 0) (by simpa using congr_fun h i)

/-- The ambient $2$-dimensional space $\top \le K^2$ over a division ring $K$ is not a
$1$-dimensional Grassmannian subspace. -/
theorem Submodule.not_isGrassmannianSubspace_top_fin_two_one (K : Type*) [DivisionRing K] :
    ¬ (⊤ : Submodule K (Fin 2 → K)).IsGrassmannianSubspace 1 := by
  rintro ⟨_, h⟩
  rw [finrank_top, Module.finrank_fin_fun] at h
  omega

/-- Non-vacuity witness for `Submodule.IsGrassmannianSubspace`: over any division ring $K$, $K^2$
admits a $1$-dimensional Grassmannian subspace. -/
theorem Submodule.exists_isGrassmannianSubspace (K : Type*) [DivisionRing K] :
    ∃ U : Submodule K (Fin 2 → K), U.IsGrassmannianSubspace 1 :=
  ⟨Submodule.span K {Pi.single 0 1}, Submodule.isGrassmannianSubspace_span_single_fin_two K 0⟩

/-- Non-tautology witness for `Submodule.IsGrassmannianSubspace`: over any division ring $K$, $K^2$
contains a submodule ($\top$) that is not a $1$-dimensional Grassmannian subspace. -/
theorem Submodule.exists_not_isGrassmannianSubspace (K : Type*) [DivisionRing K] :
    ∃ U : Submodule K (Fin 2 → K), ¬ U.IsGrassmannianSubspace 1 :=
  ⟨⊤, Submodule.not_isGrassmannianSubspace_top_fin_two_one K⟩

/-- The Grassmannian $\mathrm{Gr}_K(k, V)$ of finite-dimensional $k$-dimensional subspaces of a
$K$-module $V$ over a division ring $K$. -/
def Grassmannian (K : Type*) [DivisionRing K] (k : ℕ) (V : Type*)
    [AddCommGroup V] [Module K V] : Type _ :=
  {U : Submodule K V // U.IsGrassmannianSubspace k}

namespace Grassmannian

section DivisionRing

variable {K : Type*} [DivisionRing K] {k : ℕ} {V : Type*} [AddCommGroup V] [Module K V]

/-- The underlying $k$-dimensional submodule of a point $U \in \mathrm{Gr}_K(k, V)$. -/
def submodule (U : Grassmannian K k V) : Submodule K V :=
  U.val

/-- Definitional unfolding of `Grassmannian.submodule`. -/
theorem submodule_def (U : Grassmannian K k V) :
    U.submodule = U.val :=
  rfl

/-- Every point $U \in \mathrm{Gr}_K(k, V)$ has a finite-dimensional underlying submodule. -/
instance instFiniteDimensionalSubmodule (U : Grassmannian K k V) :
    FiniteDimensional K U.submodule :=
  U.property.1

/-- The dimension (`Module.finrank`) of `Grassmannian.submodule` over $K$ is $k$. -/
@[simp]
theorem finrank_submodule (U : Grassmannian K k V) :
    Module.finrank K U.submodule = k :=
  U.property.2

grind_pattern finrank_submodule => U.submodule

/-- Extensionality for points of $\mathrm{Gr}_K(k, V)$ (`Grassmannian`): two points are equal if
their underlying submodules are equal. -/
@[ext]
theorem ext {U₁ U₂ : Grassmannian K k V} (h : U₁.submodule = U₂.submodule) :
    U₁ = U₂ :=
  Subtype.ext h

/-- `SetLike` instance identifying a point $U \in \mathrm{Gr}_K(k, V)$ with the underlying subset
of `Grassmannian.submodule`. -/
instance instSetLike : SetLike (Grassmannian K k V) V where
  coe U := U.submodule
  coe_injective _ _ h := Grassmannian.ext (SetLike.coe_injective h)

/-- Coercion from `Grassmannian` to `Submodule` given by `Grassmannian.submodule`. -/
instance instCoeSubmodule : CoeOut (Grassmannian K k V) (Submodule K V) where
  coe := Grassmannian.submodule

/-- The underlying carrier set of `Grassmannian.submodule` applied to $U$ coincides with the
`SetLike` carrier set of $U$ in $V$. -/
@[simp]
theorem coe_submodule (U : Grassmannian K k V) :
    (U.submodule : Set V) = ↑U :=
  rfl

/-- Membership in `Grassmannian.submodule` is equivalent to membership in $U$. -/
@[simp, grind =]
theorem mem_submodule_iff {U : Grassmannian K k V} {v : V} :
    v ∈ U.submodule ↔ v ∈ U :=
  Iff.rfl

/-- The projection `Grassmannian.submodule` is injective. -/
theorem submodule_injective :
    Function.Injective (Grassmannian.submodule : Grassmannian K k V → Submodule K V) :=
  fun _ _ ↦ Grassmannian.ext

/-- Two points of $\mathrm{Gr}_K(k, V)$ (`Grassmannian`) are equal if and only if their submodules
are equal. -/
@[simp]
theorem submodule_inj {U₁ U₂ : Grassmannian K k V} :
    U₁.submodule = U₂.submodule ↔ U₁ = U₂ :=
  submodule_injective.eq_iff

/-- For $1 \le k$, the underlying submodule of any $U \in \mathrm{Gr}_K(k, V)$ is nonzero. -/
theorem submodule_ne_bot_of_one_le (U : Grassmannian K k V) (hk : 1 ≤ k) :
    U.submodule ≠ ⊥ := by
  intro h
  have hk0 : k = 0 := by
    rw [← U.finrank_submodule, h, finrank_bot]
  omega

/-- The underlying submodule of $U \in \mathrm{Gr}_K(k, V)$ is $\bot$ if and only if $k = 0$. -/
@[simp, grind =]
theorem submodule_eq_bot_iff (U : Grassmannian K k V) :
    U.submodule = ⊥ ↔ k = 0 := by
  rw [← Submodule.finrank_eq_zero, U.finrank_submodule]

variable (K V) in
/-- The zero submodule $\bot \le V$ as a point of $\mathrm{Gr}_K(0, V)$. -/
def defaultZero : Grassmannian K 0 V :=
  ⟨⊥, Submodule.isGrassmannianSubspace_bot K V⟩

/-- The underlying submodule of `Grassmannian.defaultZero` is $\bot$. -/
@[simp, grind =]
theorem defaultZero_submodule :
    (defaultZero K V).submodule = ⊥ :=
  rfl

/-- Membership in `Grassmannian.defaultZero` holds if and only if the vector is zero. -/
@[simp, grind =]
theorem mem_defaultZero_iff {v : V} :
    v ∈ defaultZero K V ↔ v = 0 :=
  Submodule.mem_bot K

/-- The $0$-Grassmannian $\mathrm{Gr}_K(0, V)$ of any $K$-module $V$ is a subsingleton. -/
theorem subsingleton_zero : Subsingleton (Grassmannian K 0 V) :=
  ⟨fun U₁ U₂ ↦ Grassmannian.ext
    ((U₁.submodule_eq_bot_iff.mpr rfl).trans (U₂.submodule_eq_bot_iff.mpr rfl).symm)⟩

/-- Over a finite-dimensional space $V$ with $\dim_K V = k$, the top submodule $\top \le V$ defines
a point of $\mathrm{Gr}_K(k, V)$. -/
def ofFinrankEq [FiniteDimensional K V] (h : Module.finrank K V = k) : Grassmannian K k V :=
  ⟨⊤, inferInstance, (finrank_top K V).trans h⟩

/-- The underlying submodule of `Grassmannian.ofFinrankEq` applied to $h$ is $\top$. -/
@[simp, grind =]
theorem ofFinrankEq_submodule [FiniteDimensional K V] (h : Module.finrank K V = k) :
    (ofFinrankEq h).submodule = ⊤ :=
  rfl

/-- Every vector in $V$ belongs to `Grassmannian.ofFinrankEq` applied to $h$. -/
@[simp]
theorem mem_ofFinrankEq [FiniteDimensional K V] (h : Module.finrank K V = k) (v : V) :
    v ∈ ofFinrankEq h :=
  trivial

/-- Over a finite-dimensional space $V$, if $\dim_K V \le k$ then $\mathrm{Gr}_K(k, V)$ is a
subsingleton. -/
theorem subsingleton_of_finrank_le [FiniteDimensional K V]
    (h : Module.finrank K V ≤ k) : Subsingleton (Grassmannian K k V) := by
  refine ⟨fun U₁ U₂ ↦ Grassmannian.ext ?_⟩
  have h₁ : U₁.submodule = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le U₁.submodule)
      (h.trans_eq U₁.finrank_submodule.symm))
  have h₂ : U₂.submodule = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le U₂.submodule)
      (h.trans_eq U₂.finrank_submodule.symm))
  exact h₁.trans h₂.symm

variable (K) in
/-- The projective line $\mathrm{Gr}_K(1, K^2)$ over any division ring $K$ is nontrivial, witnessed
by the two distinct coordinate lines $K \cdot e_0$ and $K \cdot e_1$. -/
instance instNontrivialFinTwo :
    Nontrivial (Grassmannian K 1 (Fin 2 → K)) := by
  refine ⟨⟨_, Submodule.isGrassmannianSubspace_span_single_fin_two K 0⟩,
    ⟨_, Submodule.isGrassmannianSubspace_span_single_fin_two K 1⟩, fun h ↦ ?_⟩
  have hsub : Submodule.span K {(Pi.single 0 1 : Fin 2 → K)} =
      Submodule.span K {Pi.single 1 1} := congr_arg submodule h
  have hmem : (Pi.single 0 (1 : K) : Fin 2 → K) ∈ Submodule.span K {Pi.single 1 (1 : K)} := by
    rw [← hsub]
    exact Submodule.subset_span (Set.mem_singleton _)
  rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
  exact (one_ne_zero : (1 : K) ≠ 0) (by simpa using (congr_fun hc 0).symm)

/-- The fiber $V / U$ of the universal quotient bundle on $\mathrm{Gr}_K(k, V)$ at a point $U$. -/
abbrev quotientFiber (U : Grassmannian K k V) : Type _ :=
  V ⧸ U.submodule

/-- Rank-nullity identity for the universal quotient bundle fiber:
$\dim_K(V / U) + k = \dim_K V$. -/
theorem finrank_quotientFiber_add [FiniteDimensional K V] (U : Grassmannian K k V) :
    Module.finrank K U.quotientFiber + k = Module.finrank K V :=
  (congr_arg (Module.finrank K U.quotientFiber + ·) U.finrank_submodule.symm).trans
    (Submodule.finrank_quotient_add_finrank U.submodule)

/-- Dimension of the universal quotient bundle fiber: $\dim_K(V / U) = \dim_K V - k$. -/
@[simp]
theorem finrank_quotientFiber [FiniteDimensional K V] (U : Grassmannian K k V) :
    Module.finrank K U.quotientFiber = Module.finrank K V - k :=
  Nat.eq_sub_of_add_eq U.finrank_quotientFiber_add

/-- Pushforward of a Grassmannian point $U \in \mathrm{Gr}_K(k, V)$ along an injective $K$-linear
map $f : V \to_K W$. -/
def map {W : Type*} [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (hf : Function.Injective f) (U : Grassmannian K k V) :
    Grassmannian K k W :=
  ⟨U.submodule.map f, Module.Finite.equiv (U.submodule.equivMapOfInjective f hf),
    (LinearEquiv.finrank_eq (U.submodule.equivMapOfInjective f hf)).symm.trans
      U.finrank_submodule⟩

/-- The underlying submodule of `Grassmannian.map` applied to $f$ and $U$ is `Submodule.map` of
$U$'s submodule along $f$. -/
@[simp, grind =]
theorem map_submodule {W : Type*} [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (hf : Function.Injective f) (U : Grassmannian K k V) :
    (U.map f hf).submodule = U.submodule.map f :=
  rfl

/-- Membership characterization for `Grassmannian.map` along an injective linear map $f$. -/
@[simp]
theorem mem_map {W : Type*} [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (hf : Function.Injective f) (U : Grassmannian K k V) {w : W} :
    w ∈ U.map f hf ↔ ∃ v ∈ U, f v = w :=
  Submodule.mem_map

/-- Pushing forward along an injective linear map is injective on $\mathrm{Gr}_K(k, V)$. -/
theorem map_injective {W : Type*} [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (hf : Function.Injective f) :
    Function.Injective (Grassmannian.map f hf : Grassmannian K k V → Grassmannian K k W) :=
  fun _ _ h ↦ Grassmannian.ext (Submodule.map_injective_of_injective hf (congr_arg submodule h))

/-- Pushing forward along the identity linear map is the identity on $\mathrm{Gr}_K(k, V)$
(`Grassmannian`). -/
@[simp]
theorem map_id (U : Grassmannian K k V) :
    U.map LinearMap.id Function.injective_id = U :=
  Grassmannian.ext (Submodule.map_id U.submodule)

/-- Functoriality of `Grassmannian.map` under composition of injective linear maps. -/
theorem map_comp {W Z : Type*} [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    (f : V →ₗ[K] W) (hf : Function.Injective f)
    (g : W →ₗ[K] Z) (hg : Function.Injective g) (U : Grassmannian K k V) :
    (U.map f hf).map g hg = U.map (g.comp f) (hg.comp hf) :=
  Grassmannian.ext (Submodule.map_comp f g U.submodule).symm

/-- Equivalence $\mathrm{Gr}_K(k, V) \simeq \mathrm{Gr}_K(k, W)$ induced by a $K$-linear
equivalence $e : V \simeq_K W$. -/
def mapEquiv {W : Type*} [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) : Grassmannian K k V ≃ Grassmannian K k W where
  toFun := map e.toLinearMap e.injective
  invFun := map e.symm.toLinearMap e.symm.injective
  left_inv U := by
    ext x
    simp
  right_inv U := by
    ext x
    simp

/-- Forward evaluation of `Grassmannian.mapEquiv`. -/
@[simp, grind =]
theorem mapEquiv_apply {W : Type*} [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) (U : Grassmannian K k V) :
    mapEquiv e U = U.map e.toLinearMap e.injective :=
  rfl

/-- Inverse evaluation of `Grassmannian.mapEquiv`. -/
@[simp, grind =]
theorem mapEquiv_symm_apply {W : Type*} [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) (U : Grassmannian K k W) :
    (mapEquiv e).symm U = U.map e.symm.toLinearMap e.symm.injective :=
  rfl

/-- Underlying submodule of `Grassmannian.mapEquiv` applied to $e$ and $U$. -/
theorem mapEquiv_submodule {W : Type*} [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) (U : Grassmannian K k V) :
    (mapEquiv e U).submodule = U.submodule.map e.toLinearMap :=
  rfl

/-- Induced equivalence `Grassmannian.mapEquiv` of the identity linear equivalence is the identity
equivalence on $\mathrm{Gr}_K(k, V)$. -/
@[simp]
theorem mapEquiv_refl :
    mapEquiv (k := k) (LinearEquiv.refl K V) = Equiv.refl (Grassmannian K k V) := by
  ext U x
  simp

/-- Functoriality of `Grassmannian.mapEquiv` under composition (`LinearEquiv.trans`) of linear
equivalences. -/
theorem mapEquiv_trans {W Z : Type*} [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z] (e₁ : V ≃ₗ[K] W) (e₂ : W ≃ₗ[K] Z) :
    mapEquiv (k := k) (e₁.trans e₂) = (mapEquiv e₁).trans (mapEquiv e₂) := by
  ext U x
  simp

variable (K V) in
/-- The canonical bijection $\mathrm{Gr}_K(1, V) \simeq \mathbb{P}(V)$ between the $1$-Grassmannian
and the projectivization of $V$. -/
noncomputable def equivProjectivization :
    Grassmannian K 1 V ≃ Projectivization K V where
  toFun U := (Projectivization.equivSubmodule K V).symm ⟨U.submodule, U.finrank_submodule⟩
  invFun p :=
    ⟨p.submodule, FiniteDimensional.of_finrank_eq_succ p.finrank_submodule, p.finrank_submodule⟩
  left_inv U := by
    have h :
        ((Projectivization.equivSubmodule K V).symm
          ⟨U.submodule, U.finrank_submodule⟩).submodule = U.submodule :=
      Subtype.ext_iff.mp ((Projectivization.equivSubmodule K V).apply_symm_apply
        ⟨U.submodule, U.finrank_submodule⟩)
    exact Grassmannian.ext h
  right_inv p := (Projectivization.equivSubmodule K V).symm_apply_apply p

/-- Forward evaluation of `Grassmannian.equivProjectivization`. -/
@[simp, grind =]
theorem equivProjectivization_apply (U : Grassmannian K 1 V) :
    equivProjectivization K V U =
      (Projectivization.equivSubmodule K V).symm ⟨U.submodule, U.finrank_submodule⟩ :=
  rfl

/-- Inverse evaluation of `Grassmannian.equivProjectivization`. -/
@[simp, grind =]
theorem equivProjectivization_symm_apply (p : Projectivization K V) :
    (equivProjectivization K V).symm p =
      ⟨p.submodule, FiniteDimensional.of_finrank_eq_succ p.finrank_submodule,
        p.finrank_submodule⟩ :=
  rfl

/-- Applying `Grassmannian.equivProjectivization` to $U$ preserves the underlying submodule. -/
theorem submodule_equivProjectivization (U : Grassmannian K 1 V) :
    (equivProjectivization K V U).submodule = U.submodule :=
  Subtype.ext_iff.mp ((Projectivization.equivSubmodule K V).apply_symm_apply
    ⟨U.submodule, U.finrank_submodule⟩)

/-- Applying the inverse of `Grassmannian.equivProjectivization` to $p$ preserves
`Projectivization.submodule`. -/
theorem equivProjectivization_symm_submodule (p : Projectivization K V) :
    ((equivProjectivization K V).symm p).submodule = p.submodule :=
  rfl

end DivisionRing

section FieldBridges

/-- Over a field $F$ and a finite-dimensional $F$-vector space $W$, every point of Mathlib's
quotient-rank `Module.Grassmannian` of quotient rank $\dim_F W - k$ (with $k \le \dim_F W$) has
underlying submodule of dimension $k$. -/
theorem _root_.Module.Grassmannian.isGrassmannianSubspace_toSubmodule {F : Type*} [Field F]
    {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W] {k : ℕ}
    (hk : k ≤ Module.finrank F W)
    (N : Module.Grassmannian F W (Module.finrank F W - k)) :
    N.toSubmodule.IsGrassmannianSubspace k := by
  refine ⟨inferInstance, ?_⟩
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum F) := inferInstance
  have hp : Module.finrank F (W ⧸ N.toSubmodule) = Module.finrank F W - k :=
    (congr_fun (Module.rankAtStalk_eq_finrank_of_free
      (R := F) (M := W ⧸ N.toSubmodule)) p).symm.trans (N.rankAtStalk_eq p)
  have hadd : Module.finrank F (W ⧸ N.toSubmodule) + Module.finrank F N.toSubmodule =
      Module.finrank F W := Submodule.finrank_quotient_add_finrank N.toSubmodule
  omega

/-- Canonical equivalence between the $k$-plane `Grassmannian` of $W$ over a field $F$ and
Mathlib's quotient-rank `Module.Grassmannian` of quotient rank $\dim_F W - k$ for any
finite-dimensional $F$-vector space $W$ with $k \le \dim_F W$. -/
def equivModuleGrassmannian (F : Type*) [Field F] (W : Type*) [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] {k : ℕ} (hk : k ≤ Module.finrank F W) :
    Grassmannian F k W ≃ Module.Grassmannian F W (Module.finrank F W - k) where
  toFun U :=
    { toSubmodule := U.submodule
      finite_quotient := inferInstance
      projective_quotient := inferInstance
      rankAtStalk_eq p :=
        (congr_fun (Module.rankAtStalk_eq_finrank_of_free
          (R := F) (M := U.quotientFiber)) p).trans U.finrank_quotientFiber }
  invFun N := ⟨N.toSubmodule, N.isGrassmannianSubspace_toSubmodule hk⟩
  left_inv _ := rfl
  right_inv _ := by ext : 1; rfl

/-- Evaluating `Grassmannian.equivModuleGrassmannian` preserves the underlying submodule given by
`Grassmannian.submodule`. -/
@[simp, grind =]
theorem equivModuleGrassmannian_toSubmodule {F : Type*} [Field F] {W : Type*} [AddCommGroup W]
    [Module F W] [FiniteDimensional F W] {k : ℕ} (hk : k ≤ Module.finrank F W)
    (U : Grassmannian F k W) :
    (equivModuleGrassmannian F W hk U).toSubmodule = U.submodule :=
  rfl

/-- Inverse evaluation of `Grassmannian.equivModuleGrassmannian` on a quotient-rank Grassmannian
point $N$. -/
@[simp, grind =]
theorem equivModuleGrassmannian_symm_apply {F : Type*} [Field F] {W : Type*} [AddCommGroup W]
    [Module F W] [FiniteDimensional F W] {k : ℕ} (hk : k ≤ Module.finrank F W)
    (N : Module.Grassmannian F W (Module.finrank F W - k)) :
    (equivModuleGrassmannian F W hk).symm N =
      ⟨N.toSubmodule, N.isGrassmannianSubspace_toSubmodule hk⟩ :=
  rfl

/-- Applying the inverse of `Grassmannian.equivModuleGrassmannian` preserves the underlying
submodule. -/
theorem submodule_equivModuleGrassmannian_symm_apply {F : Type*} [Field F] {W : Type*}
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] {k : ℕ} (hk : k ≤ Module.finrank F W)
    (N : Module.Grassmannian F W (Module.finrank F W - k)) :
    ((equivModuleGrassmannian F W hk).symm N).submodule = N.toSubmodule :=
  rfl

/-- Canonical equivalence between the subspace Grassmannian `Grassmannian F r (Fin N → F)` over a
field $F$ and Layer 2's coordinate-space Grassmannian `TauCeti.finiteGrassmannian F r N`, acting
as the identity on underlying submodules. -/
def equivFiniteGrassmannian (F : Type*) [Field F] (r N : ℕ) :
    Grassmannian F r (Fin N → F) ≃ TauCeti.finiteGrassmannian F r N where
  toFun U := ⟨U.submodule, U.finrank_submodule⟩
  invFun V := ⟨V.val, inferInstance, V.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional forward evaluation of `Grassmannian.equivFiniteGrassmannian`. -/
theorem equivFiniteGrassmannian_def (F : Type*) [Field F] (r N : ℕ)
    (U : Grassmannian F r (Fin N → F)) :
    equivFiniteGrassmannian F r N U = ⟨U.submodule, U.finrank_submodule⟩ :=
  rfl

/-- Definitional inverse evaluation of `Grassmannian.equivFiniteGrassmannian`. -/
theorem equivFiniteGrassmannian_symm_def (F : Type*) [Field F] (r N : ℕ)
    (V : TauCeti.finiteGrassmannian F r N) :
    (equivFiniteGrassmannian F r N).symm V = ⟨V.val, inferInstance, V.property⟩ :=
  rfl

/-- Evaluating `Grassmannian.equivFiniteGrassmannian` preserves the underlying submodule. -/
@[simp, grind =]
theorem coe_equivFiniteGrassmannian_apply {F : Type*} [Field F] {r N : ℕ}
    (U : Grassmannian F r (Fin N → F)) :
    (equivFiniteGrassmannian F r N U).val = U.submodule :=
  rfl

/-- Evaluating `(Grassmannian.equivFiniteGrassmannian F r N).symm` preserves the underlying
submodule. -/
@[simp, grind =]
theorem submodule_equivFiniteGrassmannian_symm_apply {F : Type*} [Field F] {r N : ℕ}
    (V : TauCeti.finiteGrassmannian F r N) :
    ((equivFiniteGrassmannian F r N).symm V).submodule = V.val :=
  rfl

/-- Naturality of `Grassmannian.equivFiniteGrassmannian` with respect to pushforward
`Grassmannian.map` along an injective linear map between coordinate spaces: the underlying
submodule of the pushed-forward point is `Submodule.map f` of the underlying submodule. -/
theorem coe_equivFiniteGrassmannian_map {F : Type*} [Field F] {r M N : ℕ}
    (f : (Fin M → F) →ₗ[F] (Fin N → F)) (hf : Function.Injective f)
    (U : Grassmannian F r (Fin M → F)) :
    (equivFiniteGrassmannian F r N (U.map f hf)).val =
      (equivFiniteGrassmannian F r M U).val.map f :=
  rfl

/-- Naturality of `(Grassmannian.equivFiniteGrassmannian F r M).symm` under pushforward
`Grassmannian.map` along an injective linear map between coordinate spaces. -/
theorem coe_equivFiniteGrassmannian_map_symm {F : Type*} [Field F] {r M N : ℕ}
    (f : (Fin M → F) →ₗ[F] (Fin N → F)) (hf : Function.Injective f)
    (V : TauCeti.finiteGrassmannian F r M) :
    (equivFiniteGrassmannian F r N (((equivFiniteGrassmannian F r M).symm V).map f hf)).val =
      V.val.map f :=
  rfl

/-- Compatibility of `Grassmannian.equivFiniteGrassmannian` with Layer 2's
`TauCeti.finiteGrassmannian.equivModuleGrassmannian` on underlying submodules for $r \le N$. -/
theorem toSubmodule_equivModuleGrassmannian_equivFiniteGrassmannian
    {F : Type*} [Field F] {r N : ℕ} (h : r ≤ N) (U : Grassmannian F r (Fin N → F)) :
    (TauCeti.finiteGrassmannian.equivModuleGrassmannian F h
      (equivFiniteGrassmannian F r N U)).toSubmodule = U.submodule :=
  TauCeti.finiteGrassmannian.toSubmodule_equivModuleGrassmannian_apply h
    (equivFiniteGrassmannian F r N U)

end FieldBridges

end Grassmannian

end GrassmannianSubspaces
