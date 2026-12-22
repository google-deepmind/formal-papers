module

public import Mathlib.LinearAlgebra.Basis.Flag
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.RingTheory.Grassmannian.Chart.Basic

/-!
# Complete and Partial Flags, Homogeneous Borel Cosets, and Grassmannian Charts

This module develops complete and partial subspace filtrations over division rings and fields,
identifies the complete flag set $\mathrm{Fl}_n(K^n)$ with the homogeneous coset space
$\mathrm{GL}_n(K) / B_n(K)$ of the upper-triangular Borel subgroup, and constructs the canonical
pointed bijection between any standard affine chart of `Module.Grassmannian` and
$\mathrm{Hom}_R(N_0, M / N_0)$.

## Main declarations

- `Module.IsCompleteFlag`, `Module.CompleteFlag`, `Module.CompleteFlag.ofBasis`,
  `Module.stdCompleteFlag`, `Module.CompleteFlag.mapEquiv`,
  `Module.CompleteFlag.universalQuotientFiber`, `Module.CompleteFlag.universalQuotientStepMap`,
  `Module.CompleteFlag.lineBundleFiber`
- `Module.IsPartialFlag`, `Module.PartialFlag`, `Module.CompleteFlag.forgetToPartialFlag`,
  `Module.CompleteFlag.forgetToGrassmannian`
- `Module.completeFlagTwoEquivGrassmannian`, `Module.completeFlagTwoEquivProjectivization`
- `Module.CompleteFlag.stabilizer_stdCompleteFlag`,
  `Module.CompleteFlag.equivQuotientUpperTriangular`
- `Module.Grassmannian.chartEquivHomQuotient`

## References

* Nicholas Ovenhouse, *$q$-Rationals and Finite Schubert Varieties*, arXiv:2111.07912 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Complete and partial flags over division rings -/

namespace Module

section CompleteFlag

/-- A chain $F : \mathrm{Fin}(n + 1) \to \mathrm{Submodule}\,K\,V$ over a division ring $K$ is a
**complete flag** of length $n$ in $V$ if $F(0) = \bot$, $F(\mathrm{Fin.last}\,n) = \top$, $F$ is
monotone, and $\mathrm{finrank}_K(F(i)) = i$ for every $0 \le i \le n$. -/
def IsCompleteFlag (K : Type*) [DivisionRing K] (n : ℕ) (V : Type*)
    [AddCommGroup V] [Module K V] (F : Fin (n + 1) → Submodule K V) : Prop :=
  F 0 = ⊥ ∧ F (Fin.last n) = ⊤ ∧ Monotone F ∧
    ∀ i : Fin (n + 1), Module.finrank K (F i) = i.val

/-- The set $\mathrm{Fl}_n(V)$ of complete flags of length $n$ in a left $K$-vector space $V$
over a division ring $K$, parametrizing chains $0 = F_0 \le F_1 \le \dots \le F_n = V$ with
$\dim_K F_i = i$. -/
@[ext]
structure CompleteFlag (K : Type*) [DivisionRing K] (n : ℕ) (V : Type*)
    [AddCommGroup V] [Module K V] where
  /-- The $i$-th subspace $F_i \le V$ ($0 \le i \le n$). -/
  subspace : Fin (n + 1) → Submodule K V
  /-- The $0$-th subspace is $\bot$. -/
  subspace_zero : subspace 0 = ⊥
  /-- The $n$-th subspace is $\top$. -/
  subspace_last : subspace (Fin.last n) = ⊤
  /-- Monotonicity $F_i \le F_j$ for $i \le j$. -/
  mono : Monotone subspace
  /-- Exact dimension $\dim_K F_i = i$ for every $0 \le i \le n$. -/
  finrank_subspace : ∀ i : Fin (n + 1), Module.finrank K (subspace i) = i.val

variable {K : Type*} [DivisionRing K] {n : ℕ} {V W : Type*}
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Definitional characterization of `Module.IsCompleteFlag` over a division ring. -/
@[grind =]
theorem isCompleteFlag_iff {F : Fin (n + 1) → Submodule K V} :
    IsCompleteFlag K n V F ↔
      F 0 = ⊥ ∧ F (Fin.last n) = ⊤ ∧ Monotone F ∧
        ∀ i : Fin (n + 1), Module.finrank K (F i) = i.val :=
  Iff.rfl

namespace CompleteFlag

attribute [simp] subspace_zero subspace_last finrank_subspace

/-- The subspace family of `CompleteFlag.mk subspace h₀ hₙ hm hr` is `subspace`. -/
@[simp]
theorem mk_subspace (subspace : Fin (n + 1) → Submodule K V) (h₀ : subspace 0 = ⊥)
    (hₙ : subspace (Fin.last n) = ⊤) (hm : Monotone subspace)
    (hr : ∀ i : Fin (n + 1), Module.finrank K (subspace i) = i.val) :
    (CompleteFlag.mk subspace h₀ hₙ hm hr).subspace = subspace :=
  rfl

/-- Every subspace $F_i$ of a complete flag $F \in \mathrm{Fl}_n(V)$ is finite-dimensional. -/
instance instFiniteDimensionalSubspace (F : CompleteFlag K n V) (i : Fin (n + 1)) :
    FiniteDimensional K (F.subspace i) := by
  rcases i with ⟨_ | m, hm⟩
  · rw [show (⟨0, hm⟩ : Fin (n + 1)) = 0 from rfl, F.subspace_zero]; infer_instance
  · exact FiniteDimensional.of_finrank_eq_succ (F.finrank_subspace ⟨m + 1, hm⟩)

/-- Any vector space $V$ admitting $F \in \mathrm{Fl}_n(V)$ is finite-dimensional over $K$. -/
theorem finiteDimensional_ambient (F : CompleteFlag K n V) : FiniteDimensional K V := by
  rcases n with _ | m
  · have hbot : (⊥ : Submodule K V) = ⊤ := F.subspace_zero.symm.trans F.subspace_last
    have : Subsingleton V := (Submodule.subsingleton_iff K).mp (subsingleton_of_bot_eq_top hbot)
    infer_instance
  · have : FiniteDimensional K (⊤ : Submodule K V) :=
      F.subspace_last ▸ F.instFiniteDimensionalSubspace (Fin.last (m + 1))
    exact Module.Finite.equiv Submodule.topEquiv

/-- Every $F \in \mathrm{Fl}_n(V)$ satisfies `Module.IsCompleteFlag` on its subspace chain. -/
theorem isCompleteFlag (F : CompleteFlag K n V) : IsCompleteFlag K n V F.subspace :=
  ⟨F.subspace_zero, F.subspace_last, F.mono, F.finrank_subspace⟩

/-- If $F \in \mathrm{Fl}_n(V)$, then $\dim_K V = n$. -/
theorem finrank_ambient (F : CompleteFlag K n V) : Module.finrank K V = n := by
  have htop := F.finrank_subspace (Fin.last n)
  rwa [F.subspace_last, finrank_top, Fin.val_last] at htop

/-- The subspaces of any complete flag $F \in \mathrm{Fl}_n(V)$ are strictly monotone:
$F_i < F_j$ whenever $i < j$. -/
theorem strictMono_subspace (F : CompleteFlag K n V) : StrictMono F.subspace := by
  intro i j hij
  refine lt_of_le_of_ne (F.mono hij.le) fun heq ↦ ?_
  have hdim : i.val = j.val := by rw [← F.finrank_subspace i, ← F.finrank_subspace j, heq]
  exact hij.ne (Fin.ext hdim)

/-- Consecutive subspaces $F_i$ and $F_{i+1}$ satisfy the strict covering relation
$F_i \lessdot F_{i+1}$. -/
theorem covBy_subspace_succ (F : CompleteFlag K n V) (i : Fin n) :
    F.subspace i.castSucc ⋖ F.subspace i.succ := by
  refine ⟨F.strictMono_subspace Fin.castSucc_lt_succ, fun Z hUZ hZW ↦ ?_⟩
  have : FiniteDimensional K Z := Submodule.finiteDimensional_of_le hZW.le
  have h1 : Module.finrank K (F.subspace i.castSucc) < Module.finrank K Z :=
    lt_of_le_of_ne (Submodule.finrank_mono hUZ.le) fun heq ↦
      hUZ.ne (Submodule.eq_of_le_of_finrank_eq hUZ.le heq)
  have h2 : Module.finrank K Z < Module.finrank K (F.subspace i.succ) :=
    lt_of_le_of_ne (Submodule.finrank_mono hZW.le) fun heq ↦
      hZW.ne (Submodule.eq_of_le_of_finrank_eq hZW.le heq)
  have hcast := F.finrank_subspace i.castSucc
  have hsucc := F.finrank_subspace i.succ
  rw [Fin.val_castSucc] at hcast; rw [Fin.val_succ] at hsucc; omega

/-- Consecutive subspaces $F_i$ and $F_{i+1}$ satisfy $F_i \mathrel{\⩿} F_{i+1}$. -/
theorem wcovBy_subspace_succ (F : CompleteFlag K n V) (i : Fin n) :
    F.subspace i.castSucc ⩿ F.subspace i.succ :=
  (F.covBy_subspace_succ i).wcovBy

/-- The range $\{F_0, \dots, F_n\}$ of subspaces occurring in $F \in \mathrm{Fl}_n(V)$. -/
def subspaceSet (F : CompleteFlag K n V) : Set (Submodule K V) := Set.range F.subspace

/-- Definitional unfolding of `Module.CompleteFlag.subspaceSet` as `Set.range F.subspace`. -/
theorem subspaceSet_def (F : CompleteFlag K n V) : F.subspaceSet = Set.range F.subspace := rfl

/-- A submodule lies in `F.subspaceSet` if and only if it equals `F.subspace i` for some index
`i`. -/
@[simp, grind =]
theorem mem_subspaceSet_iff (F : CompleteFlag K n V) {U : Submodule K V} :
    U ∈ F.subspaceSet ↔ ∃ i : Fin (n + 1), F.subspace i = U :=
  Iff.rfl

/-- Canonical conversion of $F \in \mathrm{Fl}_n(V)$ to an order-theoretic `Flag` in
`Submodule K V`. -/
def toFlag (F : CompleteFlag K n V) : Flag (Submodule K V) :=
  Flag.rangeFin F.subspace F.subspace_zero F.subspace_last F.wcovBy_subspace_succ

/-- Definitional unfolding of `Module.CompleteFlag.toFlag` via `Flag.rangeFin`. -/
theorem toFlag_def (F : CompleteFlag K n V) :
    F.toFlag = Flag.rangeFin F.subspace F.subspace_zero F.subspace_last F.wcovBy_subspace_succ :=
  rfl

/-- The underlying set of submodules of `F.toFlag` is `F.subspaceSet`. -/
@[simp]
theorem coe_toFlag (F : CompleteFlag K n V) :
    (F.toFlag : Set (Submodule K V)) = F.subspaceSet := rfl

/-- A submodule belongs to `F.toFlag` if and only if it equals `F.subspace i` for some index
`i`. -/
@[simp, grind =]
theorem mem_toFlag_iff (F : CompleteFlag K n V) {U : Submodule K V} :
    U ∈ F.toFlag ↔ ∃ i : Fin (n + 1), F.subspace i = U := Iff.rfl

/-- The set $\{F_0, \dots, F_n\}$ of subspaces of $F \in \mathrm{Fl}_n(V)$ is a maximal chain in
`Submodule K V`. -/
theorem isMaxChain_subspaceSet (F : CompleteFlag K n V) :
    IsMaxChain (· ≤ ·) F.subspaceSet := F.toFlag.maxChain

/-- Complete flag associated to an ordered basis $b : \mathrm{Basis}\,(\mathrm{Fin}\,n)\,K\,V$,
with $i$-th subspace $\mathrm{span}_K\{b_0, \dots, b_{i-1}\}$ (`Module.Basis.flag`). -/
noncomputable def ofBasis (b : Module.Basis (Fin n) K V) : CompleteFlag K n V where
  subspace := b.flag
  subspace_zero := b.flag_zero
  subspace_last := b.flag_last
  mono := b.flag_mono
  finrank_subspace i := by
    rw [Module.Basis.flag, Set.image_eq_range]
    refine (finrank_span_eq_card (b.linearIndependent.comp _ Subtype.val_injective)).trans ?_
    exact (Fintype.card_of_bijective (f := fun j : Fin i.val ↦
      (⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ i.isLt)⟩, j.isLt⟩ :
        {x : Fin n | x.castSucc < i}))
      ⟨fun _ _ h ↦ Fin.ext (Fin.mk.inj (Subtype.mk.inj h)),
        fun ⟨x, hx⟩ ↦ ⟨⟨x.val, hx⟩, rfl⟩⟩).symm.trans (Fintype.card_fin i.val)

/-- The subspace family of `Module.CompleteFlag.ofBasis b` is `b.flag`. -/
@[simp, grind =]
theorem ofBasis_subspace (b : Module.Basis (Fin n) K V) : (ofBasis b).subspace = b.flag := rfl

/-- A $K$-linear equivalence $e : V \simeq_K W$ induces a bijection
$\mathrm{Fl}_n(V) \simeq \mathrm{Fl}_n(W)$ pushing forward each subspace. -/
def mapEquiv (e : V ≃ₗ[K] W) : CompleteFlag K n V ≃ CompleteFlag K n W where
  toFun F :=
    { subspace := fun i ↦ (F.subspace i).map e.toLinearMap
      subspace_zero := by simp
      subspace_last := by simp [LinearMap.range_eq_top.mpr e.surjective]
      mono := fun _ _ hij ↦ Submodule.map_mono (F.mono hij)
      finrank_subspace := fun i ↦ (e.finrank_map_eq (F.subspace i)).trans (F.finrank_subspace i) }
  invFun F :=
    { subspace := fun i ↦ (F.subspace i).map e.symm.toLinearMap
      subspace_zero := by simp
      subspace_last := by simp [LinearMap.range_eq_top.mpr e.symm.surjective]
      mono := fun _ _ hij ↦ Submodule.map_mono (F.mono hij)
      finrank_subspace := fun i ↦
        (e.symm.finrank_map_eq (F.subspace i)).trans (F.finrank_subspace i) }
  left_inv F := by ext i x; simp [Submodule.map_equiv_eq_comap_symm]
  right_inv F := by ext i x; simp [Submodule.map_equiv_eq_comap_symm]

/-- Pushing forward a complete flag along a $K$-linear equivalence `e` maps each subspace by
`e.toLinearMap`. -/
@[simp, grind =]
theorem mapEquiv_subspace (e : V ≃ₗ[K] W) (F : CompleteFlag K n V) (i : Fin (n + 1)) :
    (mapEquiv e F).subspace i = (F.subspace i).map e.toLinearMap := rfl

/-- The inverse of `Module.CompleteFlag.mapEquiv e` is `Module.CompleteFlag.mapEquiv e.symm`. -/
@[simp]
theorem mapEquiv_symm (e : V ≃ₗ[K] W) :
    (mapEquiv e : CompleteFlag K n V ≃ CompleteFlag K n W).symm = mapEquiv e.symm := rfl

/-- The identity $K$-linear equivalence induces the identity bijection on complete flags. -/
@[simp]
theorem mapEquiv_refl : mapEquiv (LinearEquiv.refl K V) = Equiv.refl (CompleteFlag K n V) := by
  ext F i x; simp

/-- Functoriality of `Module.CompleteFlag.mapEquiv` under composition of $K$-linear
equivalences. -/
@[simp]
theorem mapEquiv_trans {U : Type*} [AddCommGroup U] [Module K U]
    (e₁ : V ≃ₗ[K] W) (e₂ : W ≃ₗ[K] U) :
    mapEquiv (e₁.trans e₂) = (mapEquiv e₁ : CompleteFlag K n V ≃ _).trans (mapEquiv e₂) := by
  ext F i x; simp

/-- Pushing forward `Module.CompleteFlag.ofBasis b` along a $K$-linear equivalence `e` yields
`Module.CompleteFlag.ofBasis (b.map e)`. -/
@[simp]
theorem mapEquiv_ofBasis (b : Module.Basis (Fin n) K V) (e : V ≃ₗ[K] W) :
    mapEquiv e (ofBasis b) = ofBasis (b.map e) := by
  ext i x; simp [b.flag_map e i]

/-- The $i$-th **universal quotient fiber** $Q_i(F_\bullet) \coloneqq V / F_{n - i}$
($0 \le i \le n$) at $F \in \mathrm{Fl}_n(V)$, indexed via `Fin.rev`. -/
abbrev universalQuotientFiber (F : CompleteFlag K n V) (i : Fin (n + 1)) : Type _ :=
  V ⧸ F.subspace i.rev

/-- Definitional unfolding of `Module.CompleteFlag.universalQuotientFiber` as
`V ⧸ F.subspace i.rev`. -/
theorem universalQuotientFiber_def (F : CompleteFlag K n V) (i : Fin (n + 1)) :
    F.universalQuotientFiber i = (V ⧸ F.subspace i.rev) := rfl

/-- Every universal quotient fiber $Q_i(F_\bullet) = V / F_{n - i}$ ($0 \le i \le n$) has
dimension $\dim_K Q_i(F_\bullet) = i$. -/
theorem finrank_universalQuotientFiber (F : CompleteFlag K n V) (i : Fin (n + 1)) :
    Module.finrank K (F.universalQuotientFiber i) = i.val := by
  have := F.finiteDimensional_ambient
  have hsum := (F.subspace i.rev).finrank_quotient_add_finrank
  rw [F.finrank_subspace, F.finrank_ambient, Fin.val_rev] at hsum
  have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  dsimp only [universalQuotientFiber]; omega

/-- The canonical surjective step homomorphism
$Q_{i+1}(F_\bullet) = V / F_{n - i - 1} \twoheadrightarrow Q_i(F_\bullet) = V / F_{n - i}$
for $0 \le i < n$. -/
def universalQuotientStepMap (F : CompleteFlag K n V) (i : Fin n) :
    F.universalQuotientFiber i.succ →ₗ[K] F.universalQuotientFiber i.castSucc :=
  Submodule.factor (F.mono (Fin.rev_le_rev.mpr (Fin.castSucc_le_succ i)))

/-- Definitional unfolding of `Module.CompleteFlag.universalQuotientStepMap` via
`Submodule.factor`. -/
theorem universalQuotientStepMap_def (F : CompleteFlag K n V) (i : Fin n) :
    F.universalQuotientStepMap i =
      Submodule.factor (F.mono (Fin.rev_le_rev.mpr (Fin.castSucc_le_succ i))) := rfl

/-- Evaluation of `Module.CompleteFlag.universalQuotientStepMap` on a quotient coset
`Submodule.Quotient.mk v`. -/
@[simp, grind =]
theorem universalQuotientStepMap_mk (F : CompleteFlag K n V) (i : Fin n) (v : V) :
    F.universalQuotientStepMap i (Submodule.Quotient.mk v) = Submodule.Quotient.mk v := rfl

/-- Surjectivity of `Module.CompleteFlag.universalQuotientStepMap`. -/
theorem universalQuotientStepMap_surjective (F : CompleteFlag K n V) (i : Fin n) :
    Function.Surjective (F.universalQuotientStepMap i) :=
  Submodule.factor_surjective (F.mono (Fin.rev_le_rev.mpr (Fin.castSucc_le_succ i)))

/-- The $i$-th **step kernel line**
$L_i(F_\bullet) \coloneqq \ker(Q_{i+1}(F_\bullet) \twoheadrightarrow Q_i(F_\bullet))$
($0 \le i < n$) at $F \in \mathrm{Fl}_n(V)$. -/
def lineBundleFiber (F : CompleteFlag K n V) (i : Fin n) :
    Submodule K (F.universalQuotientFiber i.succ) :=
  LinearMap.ker (F.universalQuotientStepMap i)

/-- Definitional unfolding of `Module.CompleteFlag.lineBundleFiber` as the kernel of
`Module.CompleteFlag.universalQuotientStepMap`. -/
theorem lineBundleFiber_def (F : CompleteFlag K n V) (i : Fin n) :
    F.lineBundleFiber i = LinearMap.ker (F.universalQuotientStepMap i) := rfl

/-- Membership in `F.lineBundleFiber i` is equivalent to vanishing under
`F.universalQuotientStepMap i`. -/
@[simp, grind =]
theorem mem_lineBundleFiber_iff (F : CompleteFlag K n V) (i : Fin n)
    (x : F.universalQuotientFiber i.succ) :
    x ∈ F.lineBundleFiber i ↔ F.universalQuotientStepMap i x = 0 := Iff.rfl

/-- Every step kernel line $L_i(F_\bullet)$ ($0 \le i < n$) has dimension
$\dim_K L_i(F_\bullet) = 1$. -/
theorem finrank_lineBundleFiber (F : CompleteFlag K n V) (i : Fin n) :
    Module.finrank K (F.lineBundleFiber i) = 1 := by
  have := F.finiteDimensional_ambient
  have hNull := LinearMap.finrank_range_add_finrank_ker (F.universalQuotientStepMap i)
  have hRange : LinearMap.range (F.universalQuotientStepMap i) = ⊤ :=
    LinearMap.range_eq_top.mpr (F.universalQuotientStepMap_surjective i)
  rw [hRange, finrank_top, F.finrank_universalQuotientFiber i.castSucc,
    F.finrank_universalQuotientFiber i.succ, Fin.val_castSucc, Fin.val_succ] at hNull
  rw [lineBundleFiber_def]; omega

/-- The $i$-th Grassmannian forgetful projection $\mathrm{Fl}_n(V) \to \mathrm{Gr}_i(V)$ sending
$F_\bullet \mapsto F_i$ into the set of $i$-dimensional $K$-subspaces of $V$. -/
def forgetToGrassmannian (i : Fin (n + 1)) (F : CompleteFlag K n V) :
    {U : Submodule K V // Module.finrank K U = i.val} :=
  ⟨F.subspace i, F.finrank_subspace i⟩

/-- Definitional unfolding of `Module.CompleteFlag.forgetToGrassmannian`. -/
theorem forgetToGrassmannian_def (i : Fin (n + 1)) (F : CompleteFlag K n V) :
    F.forgetToGrassmannian i = ⟨F.subspace i, F.finrank_subspace i⟩ := rfl

/-- The underlying submodule of `F.forgetToGrassmannian i` is `F.subspace i`. -/
@[simp, grind =]
theorem coe_forgetToGrassmannian (i : Fin (n + 1)) (F : CompleteFlag K n V) :
    (F.forgetToGrassmannian i : Submodule K V) = F.subspace i := rfl

end CompleteFlag

variable (K n) in
/-- The **standard complete flag** $F^{\mathrm{std}}_\bullet \in \mathrm{Fl}_n(K^n)$ associated to
the standard coordinate basis $(e_0, \dots, e_{n-1})$ of $\mathrm{Fin}\,n \to K$. -/
noncomputable def stdCompleteFlag : CompleteFlag K n (Fin n → K) :=
  CompleteFlag.ofBasis (Pi.basisFun K (Fin n))

variable (K n) in
/-- Definitional unfolding of `Module.stdCompleteFlag` as `CompleteFlag.ofBasis` of the standard
coordinate basis `Pi.basisFun K (Fin n)`. -/
theorem stdCompleteFlag_def :
    stdCompleteFlag K n = CompleteFlag.ofBasis (Pi.basisFun K (Fin n)) := rfl

variable (K n) in
/-- The $i$-th subspace of `Module.stdCompleteFlag K n` is `(Pi.basisFun K (Fin n)).flag i`. -/
@[simp, grind =]
theorem stdCompleteFlag_subspace (i : Fin (n + 1)) :
    (stdCompleteFlag K n).subspace i = (Pi.basisFun K (Fin n)).flag i := rfl

/-- A vector $v \in K^n$ lies in the $i$-th subspace of `Module.stdCompleteFlag` if and only if
$v_j = 0$ for every $j \ge i$. -/
theorem mem_stdCompleteFlag_subspace_iff {i : Fin (n + 1)} {v : Fin n → K} :
    v ∈ (stdCompleteFlag K n).subspace i ↔ ∀ j : Fin n, i ≤ j.castSucc → v j = 0 := by
  rw [stdCompleteFlag_subspace, Module.Basis.mem_flag_iff_repr_eq_zero]; simp

/-- Positive non-vacuity witness for `Module.IsCompleteFlag` on $\mathbb{Q}^2$. -/
theorem exists_isCompleteFlag_fin_two_rat :
    ∃ F : Fin 3 → Submodule ℚ (Fin 2 → ℚ), IsCompleteFlag ℚ 2 (Fin 2 → ℚ) F :=
  ⟨(stdCompleteFlag ℚ 2).subspace, (stdCompleteFlag ℚ 2).isCompleteFlag⟩

/-- Negative non-tautology witness for `Module.IsCompleteFlag` on $\mathbb{Q}^2$. -/
theorem exists_not_isCompleteFlag_fin_two_rat :
    ∃ F : Fin 3 → Submodule ℚ (Fin 2 → ℚ), ¬ IsCompleteFlag ℚ 2 (Fin 2 → ℚ) F := by
  refine ⟨fun _ ↦ ⊥, fun h ↦ ?_⟩
  have h1 := h.2.2.2 1
  simp at h1

/-- When $\dim_K V = 2$ over a division ring $K$, the forgetful projection $F_\bullet \mapsto F_1$
defines a canonical bijection $\mathrm{Fl}_2(V) \xrightarrow{\sim} \mathrm{Gr}_1(V)$. -/
def completeFlagTwoEquivGrassmannian (hV : Module.finrank K V = 2) :
    CompleteFlag K 2 V ≃ {U : Submodule K V // Module.finrank K U = 1} where
  toFun F := F.forgetToGrassmannian 1
  invFun U :=
    { subspace := ![⊥, U.val, ⊤]
      subspace_zero := rfl
      subspace_last := rfl
      mono := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢
      finrank_subspace := fun i ↦ by
        fin_cases i
        · exact finrank_bot K V
        · exact U.property
        · exact (finrank_top K V).trans hV }
  left_inv F := by
    ext i x; fin_cases i
    · simp [F.subspace_zero]
    · rfl
    · exact Iff.symm (by simpa [Fin.last] using SetLike.ext_iff.mp F.subspace_last x)
  right_inv _ := Subtype.ext rfl

/-- Evaluation of `Module.completeFlagTwoEquivGrassmannian` on a complete flag in a $2$-dimensional
vector space $V$ over a division ring $K$. -/
@[simp, grind =]
theorem completeFlagTwoEquivGrassmannian_apply (hV : Module.finrank K V = 2)
    (F : CompleteFlag K 2 V) :
    completeFlagTwoEquivGrassmannian hV F = F.forgetToGrassmannian 1 := rfl

/-- The subspace family of `(Module.completeFlagTwoEquivGrassmannian hV).symm U` is
`![⊥, U.1, ⊤]`. -/
@[simp, grind =]
theorem completeFlagTwoEquivGrassmannian_symm_subspace (hV : Module.finrank K V = 2)
    (U : {U : Submodule K V // Module.finrank K U = 1}) :
    ((completeFlagTwoEquivGrassmannian hV).symm U).subspace = ![⊥, U.val, ⊤] := rfl

/-- The middle subspace of `(Module.completeFlagTwoEquivGrassmannian hV).symm U` is `U.1`. -/
@[simp]
theorem completeFlagTwoEquivGrassmannian_symm_subspace_one (hV : Module.finrank K V = 2)
    (U : {U : Submodule K V // Module.finrank K U = 1}) :
    ((completeFlagTwoEquivGrassmannian hV).symm U).subspace 1 = U.val := rfl

/-- When $\dim_K V = 2$ over a division ring $K$, composing
`Module.completeFlagTwoEquivGrassmannian` with `(Projectivization.equivSubmodule K V).symm`
identifies $\mathrm{Fl}_2(V) \xrightarrow{\sim} \mathbb{P}(V)$. -/
noncomputable def completeFlagTwoEquivProjectivization (hV : Module.finrank K V = 2) :
    CompleteFlag K 2 V ≃ Projectivization K V :=
  (completeFlagTwoEquivGrassmannian hV).trans (Projectivization.equivSubmodule K V).symm

/-- Definitional unfolding of `Module.completeFlagTwoEquivProjectivization` as a composition of
equivalences. -/
theorem completeFlagTwoEquivProjectivization_def (hV : Module.finrank K V = 2) :
    completeFlagTwoEquivProjectivization hV =
      (completeFlagTwoEquivGrassmannian hV).trans (Projectivization.equivSubmodule K V).symm := rfl

/-- Evaluation of `Module.completeFlagTwoEquivProjectivization` on a complete flag $F$ in a
$2$-dimensional vector space $V$ over a division ring $K$. -/
@[simp, grind =]
theorem completeFlagTwoEquivProjectivization_apply (hV : Module.finrank K V = 2)
    (F : CompleteFlag K 2 V) :
    completeFlagTwoEquivProjectivization hV F =
      (Projectivization.equivSubmodule K V).symm (F.forgetToGrassmannian 1) := rfl

/-- Evaluation of the inverse of `Module.completeFlagTwoEquivProjectivization` on a projective
point $p \in \mathbb{P}(V)$. -/
@[simp, grind =]
theorem completeFlagTwoEquivProjectivization_symm_apply (hV : Module.finrank K V = 2)
    (p : Projectivization K V) :
    (completeFlagTwoEquivProjectivization hV).symm p =
      (completeFlagTwoEquivGrassmannian hV).symm (Projectivization.equivSubmodule K V p) := rfl

/-- The inverse of `Module.completeFlagTwoEquivProjectivization` sends $[v]$ to the complete flag
with middle subspace $K \cdot v$. -/
theorem completeFlagTwoEquivProjectivization_symm_mk_subspace_one (hV : Module.finrank K V = 2)
    {v : V} (hv : v ≠ 0) :
    ((completeFlagTwoEquivProjectivization hV).symm (Projectivization.mk K v hv)).subspace 1 =
      K ∙ v := rfl

end CompleteFlag

/-! ### Partial subspace filtrations and forgetful maps -/

section PartialFlag

/-- A chain $E : \mathrm{Fin}\,r \to \mathrm{Submodule}\,K\,V$ over a division ring $K$ is a
**partial flag** of dimension profile $d : \mathrm{Fin}\,r \to \mathbb{N}$ in $V$ if $V$ is
finite-dimensional over $K$, $E$ is monotone, and $\mathrm{finrank}_K(E_j) = d_j$ for every
$0 \le j < r$. -/
def IsPartialFlag {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {r : ℕ} (d : Fin r → ℕ) (E : Fin r → Submodule K V) : Prop :=
  FiniteDimensional K V ∧ Monotone E ∧ ∀ j : Fin r, Module.finrank K (E j) = d j

/-- The set $\mathrm{Fl}(d; V)$ of partial flags of dimension profile $d \in \mathbb{N}^r$ in a
finite-dimensional $K$-vector space $V$. -/
@[ext]
structure PartialFlag (K : Type*) [DivisionRing K] {r : ℕ} (d : Fin r → ℕ)
    (V : Type*) [AddCommGroup V] [Module K V] where
  /-- The $j$-th subspace $E_j \le V$ ($0 \le j < r$). -/
  subspace : Fin r → Submodule K V
  /-- Finite-dimensionality of the ambient space $V$ over $K$. -/
  finiteDimensional : FiniteDimensional K V
  /-- Monotonicity $E_i \le E_j$ for $i \le j$. -/
  mono : Monotone subspace
  /-- Exact dimension $\dim_K E_j = d_j$ for every $0 \le j < r$. -/
  finrank_subspace : ∀ j : Fin r, Module.finrank K (subspace j) = d j

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] {r n : ℕ}

/-- Definitional characterization of `Module.IsPartialFlag` over a division ring. -/
@[grind =]
theorem isPartialFlag_iff {d : Fin r → ℕ} {E : Fin r → Submodule K V} :
    IsPartialFlag d E ↔
      FiniteDimensional K V ∧ Monotone E ∧ ∀ j : Fin r, Module.finrank K (E j) = d j := Iff.rfl

attribute [simp] PartialFlag.finrank_subspace

namespace PartialFlag

/-- The subspace family of `PartialFlag.mk subspace hfd hm hr` is `subspace`. -/
@[simp]
theorem mk_subspace {d : Fin r → ℕ} (subspace : Fin r → Submodule K V)
    (hfd : FiniteDimensional K V) (hm : Monotone subspace)
    (hr : ∀ j : Fin r, Module.finrank K (subspace j) = d j) :
    (PartialFlag.mk subspace hfd hm hr).subspace = subspace := rfl

/-- Every $E \in \mathrm{Fl}(d; V)$ satisfies `Module.IsPartialFlag`. -/
theorem isPartialFlag {d : Fin r → ℕ} (E : PartialFlag K d V) :
    IsPartialFlag d E.subspace :=
  ⟨E.finiteDimensional, E.mono, E.finrank_subspace⟩

end PartialFlag

namespace CompleteFlag

/-- Every monotone index map $\iota : \mathrm{Fin}\,r \to \mathrm{Fin}(n + 1)$ induces a canonical
forgetful map $\mathrm{Fl}_n(V) \to \mathrm{Fl}(\iota; V)$ sending
$F_\bullet \mapsto (F_{\iota(0)}, \dots, F_{\iota(r - 1)})$. -/
def forgetToPartialFlag {ι : Fin r → Fin (n + 1)} (hι : Monotone ι)
    (F : CompleteFlag K n V) :
    PartialFlag K (fun j ↦ (ι j).val) V where
  subspace j := F.subspace (ι j)
  finiteDimensional := F.finiteDimensional_ambient
  mono := F.mono.comp hι
  finrank_subspace j := F.finrank_subspace (ι j)

/-- Definitional unfolding of `Module.CompleteFlag.forgetToPartialFlag`. -/
theorem forgetToPartialFlag_def {ι : Fin r → Fin (n + 1)} (hι : Monotone ι)
    (F : CompleteFlag K n V) :
    F.forgetToPartialFlag hι =
      ⟨fun j ↦ F.subspace (ι j), F.finiteDimensional_ambient, F.mono.comp hι,
        fun j ↦ F.finrank_subspace (ι j)⟩ := rfl

/-- The $j$-th subspace of `F.forgetToPartialFlag hι` is `F.subspace (ι j)`. -/
@[simp, grind =]
theorem forgetToPartialFlag_subspace {ι : Fin r → Fin (n + 1)} (hι : Monotone ι)
    (F : CompleteFlag K n V) (j : Fin r) :
    (F.forgetToPartialFlag hι).subspace j = F.subspace (ι j) := rfl

end CompleteFlag

/-- Positive non-vacuity witness for `Module.IsPartialFlag` on $\mathbb{Q}^2$. -/
theorem exists_isPartialFlag_fin_two_rat :
    ∃ E : Fin 2 → Submodule ℚ (Fin 2 → ℚ), IsPartialFlag ![0, 1] E := by
  have hι : Monotone (Fin.castSucc : Fin 2 → Fin 3) :=
    fun _ _ h ↦ Fin.castSucc_le_castSucc_iff.mpr h
  refine ⟨((stdCompleteFlag ℚ 2).forgetToPartialFlag hι).subspace, ?_⟩
  have hprof : (fun j : Fin 2 ↦ (Fin.castSucc j : Fin 3).val) = ![0, 1] := by
    ext j; fin_cases j <;> rfl
  exact hprof ▸ ((stdCompleteFlag ℚ 2).forgetToPartialFlag hι).isPartialFlag

/-- Negative non-tautology witness for `Module.IsPartialFlag` on $\mathbb{Q}^2$. -/
theorem exists_not_isPartialFlag_fin_two_rat :
    ∃ E : Fin 2 → Submodule ℚ (Fin 2 → ℚ), ¬ IsPartialFlag ![0, 1] E := by
  refine ⟨fun _ ↦ ⊥, fun h ↦ ?_⟩
  have h1 := h.2.2 1
  simp at h1

end PartialFlag

/-! ### Transitive $\mathrm{GL}_n(K)$-action and homogeneous Borel coset identification -/

namespace CompleteFlag

section DivisionRingTransitivity

variable {K : Type*} [DivisionRing K]

private def restrictInit {n : ℕ} {V : Type*} [AddCommGroup V] [Module K V]
    (F : CompleteFlag K (n + 1) V) :
    CompleteFlag K n (F.subspace (Fin.castSucc (Fin.last n))) where
  subspace j := (F.subspace j.castSucc).comap (F.subspace (Fin.castSucc (Fin.last n))).subtype
  subspace_zero := by simp [F.subspace_zero]
  subspace_last := by ext ⟨x, _⟩; simp
  mono _ _ hij := Submodule.comap_mono (F.mono (Fin.castSucc_le_castSucc_iff.mpr hij))
  finrank_subspace j := by
    let W := F.subspace (Fin.castSucc (Fin.last n))
    have hle : F.subspace j.castSucc ≤ W :=
      F.mono (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j))
    have hmap : ((F.subspace j.castSucc).comap W.subtype).map W.subtype =
        F.subspace j.castSucc := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hle]
    have heq := (((F.subspace j.castSucc).comap W.subtype).equivMapOfInjective
      W.subtype W.injective_subtype).finrank_eq
    rwa [hmap, F.finrank_subspace] at heq

private theorem map_restrictInit_subspace {n : ℕ} {V : Type*} [AddCommGroup V] [Module K V]
    (F : CompleteFlag K (n + 1) V) (j : Fin (n + 1)) :
    (F.restrictInit.subspace j).map (F.subspace (Fin.castSucc (Fin.last n))).subtype =
      F.subspace j.castSucc := by
  change (((F.subspace j.castSucc).comap _).map _) = _
  rw [Submodule.map_comap_eq, Submodule.range_subtype,
    inf_eq_right.mpr (F.mono (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j)))]

private def extendFlagLinearMap {n : ℕ} {V : Type*} [AddCommGroup V] [Module K V]
    (W : Submodule K V) (e' : (Fin n → K) ≃ₗ[K] W) (v₀ : V) :
    (Fin (n + 1) → K) →ₗ[K] V where
  toFun x := W.subtype (e' (Fin.init x)) + x (Fin.last n) • v₀
  map_add' x y := by
    have hinit : Fin.init (x + y) = Fin.init x + Fin.init y := rfl
    simp only [hinit, map_add, Pi.add_apply, add_smul]; abel
  map_smul' c x := by
    have hinit : Fin.init (c • x) = c • Fin.init x := rfl
    simp only [hinit, map_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add]

private theorem extendFlagLinearMap_injective {n : ℕ} {V : Type*} [AddCommGroup V] [Module K V]
    (W : Submodule K V) (e' : (Fin n → K) ≃ₗ[K] W) {v₀ : V} (hv₀ : v₀ ∉ W) :
    Function.Injective (extendFlagLinearMap W e' v₀) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  have hlast : x (Fin.last n) = 0 := by
    by_contra hne
    have hmem : x (Fin.last n) • v₀ ∈ W := by
      rw [eq_neg_of_add_eq_zero_right hx]; exact W.neg_mem (e' (Fin.init x)).property
    exact hv₀ ((Submodule.smul_mem_iff W hne).mp hmem)
  have hinit : Fin.init x = 0 := by simpa [extendFlagLinearMap, hlast] using hx
  exact funext (Fin.lastCases hlast (congr_fun hinit))

private theorem map_stdCompleteFlag_extendFlagLinearMap_le {n : ℕ} {V : Type*}
    [AddCommGroup V] [Module K V] (F : CompleteFlag K (n + 1) V)
    (e' : (Fin n → K) ≃ₗ[K] F.subspace (Fin.castSucc (Fin.last n))) (v₀ : V)
    (he' : ∀ j : Fin (n + 1),
      ((stdCompleteFlag K n).subspace j).map
        ((F.subspace (Fin.castSucc (Fin.last n))).subtype ∘ₗ e'.toLinearMap) =
        F.subspace j.castSucc)
    (j : Fin (n + 1)) :
    ((stdCompleteFlag K (n + 1)).subspace j.castSucc).map
      (extendFlagLinearMap (F.subspace (Fin.castSucc (Fin.last n))) e' v₀) ≤
      F.subspace j.castSucc := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' : ∀ m : Fin (n + 1), j.castSucc ≤ m.castSucc → x m = 0 :=
    mem_stdCompleteFlag_subspace_iff.mp hx
  have hlast : x (Fin.last n) = 0 :=
    hx' (Fin.last n) (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j))
  have hinit : Fin.init x ∈ (stdCompleteFlag K n).subspace j :=
    mem_stdCompleteFlag_subspace_iff.mpr fun m hm ↦
      hx' m.castSucc (Fin.castSucc_le_castSucc_iff.mpr hm)
  have hfx : extendFlagLinearMap (F.subspace (Fin.castSucc (Fin.last n))) e' v₀ x =
      ((F.subspace (Fin.castSucc (Fin.last n))).subtype ∘ₗ e'.toLinearMap) (Fin.init x) := by
    simp [extendFlagLinearMap, hlast]
  rw [hfx, ← he' j]
  exact Submodule.mem_map_of_mem hinit

/-- Over any division ring $K$, every complete flag $F \in \mathrm{Fl}_n(V)$ is the image of
`Module.stdCompleteFlag` under a $K$-linear equivalence $e : (\mathrm{Fin}\,n \to K) \simeq_K V$. -/
theorem exists_linearEquiv_stdCompleteFlag :
    ∀ {n : ℕ} {V : Type*} [AddCommGroup V] [Module K V] (F : CompleteFlag K n V),
      ∃ e : (Fin n → K) ≃ₗ[K] V, mapEquiv e (stdCompleteFlag K n) = F
  | 0, V, _, _, F => by
    have hbot : (⊥ : Submodule K V) = ⊤ := F.subspace_zero.symm.trans F.subspace_last
    have : Subsingleton V := (Submodule.subsingleton_iff K).mp (subsingleton_of_bot_eq_top hbot)
    refine ⟨LinearEquiv.ofSubsingleton (Fin 0 → K) V, ?_⟩
    ext i x; fin_cases i; simp [F.subspace_zero]
  | n + 1, V, _, _, F => by
    obtain ⟨e', he'⟩ := exists_linearEquiv_stdCompleteFlag F.restrictInit
    let W := F.subspace (Fin.castSucc (Fin.last n))
    have hlt : W < ⊤ := F.subspace_last ▸ F.strictMono_subspace (Fin.castSucc_lt_last _)
    obtain ⟨v₀, -, hv₀⟩ := exists_mem_notMem_of_lt hlt
    have hf_inj := extendFlagLinearMap_injective W e' hv₀
    have := F.finiteDimensional_ambient
    have hrange : LinearMap.range (extendFlagLinearMap W e' v₀) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        ((LinearMap.finrank_range_of_inj hf_inj).trans
          ((Module.finrank_fin_fun K).trans F.finrank_ambient.symm))
    let e := LinearEquiv.ofBijective (extendFlagLinearMap W e' v₀)
      ⟨hf_inj, LinearMap.range_eq_top.mp hrange⟩
    have he'_map : ∀ j : Fin (n + 1),
        ((stdCompleteFlag K n).subspace j).map (W.subtype ∘ₗ e'.toLinearMap) =
          F.subspace j.castSucc := fun j ↦ by
      rw [Submodule.map_comp]
      simpa [W, map_restrictInit_subspace] using
        congrArg (fun G ↦ (G.subspace j).map W.subtype) he'
    refine ⟨e, CompleteFlag.ext (funext (Fin.lastCases (by simp) fun j ↦ ?_))⟩
    rw [mapEquiv_subspace]
    exact Submodule.eq_of_le_of_finrank_eq
      (map_stdCompleteFlag_extendFlagLinearMap_le F e' v₀ he'_map j)
      ((e.finrank_map_eq _).trans (((stdCompleteFlag K (n + 1)).finrank_subspace _).trans
        (F.finrank_subspace _).symm))

end DivisionRingTransitivity

section BorelAction

variable {K : Type*} [Field K] {n : ℕ}

/-- Left action $(g \cdot F_\bullet)_i \coloneqq g(F_i)$ of $\mathrm{GL}_n(K)$ on
$\mathrm{Fl}_n(K^n)$ via `Module.CompleteFlag.mapEquiv`. -/
instance instSMulGL :
    SMul (Matrix.GeneralLinearGroup (Fin n) K) (CompleteFlag K n (Fin n → K)) where
  smul g F := mapEquiv (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv F

/-- Definitional unfolding of the $\mathrm{GL}_n(K)$-action on $\mathrm{Fl}_n(K^n)$ via
`Module.CompleteFlag.mapEquiv`. -/
theorem smul_def (g : Matrix.GeneralLinearGroup (Fin n) K)
    (F : CompleteFlag K n (Fin n → K)) :
    g • F = mapEquiv (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv F := rfl

/-- The $i$-th subspace of $g \cdot F$ is the image of `F.subspace i` under multiplication by
$g$. -/
@[simp, grind =]
theorem smul_subspace (g : Matrix.GeneralLinearGroup (Fin n) K)
    (F : CompleteFlag K n (Fin n → K)) (i : Fin (n + 1)) :
    (g • F).subspace i = (F.subspace i).map (g : Matrix (Fin n) (Fin n) K).mulVecLin := rfl

/-- Multiplicative left action of $\mathrm{GL}_n(K)$ on $\mathrm{Fl}_n(K^n)$. -/
instance instMulActionGL :
    MulAction (Matrix.GeneralLinearGroup (Fin n) K) (CompleteFlag K n (Fin n → K)) where
  one_smul F := by ext i x; simp
  mul_smul g₁ g₂ F := by ext i x; simp [Matrix.mulVecLin_mul, Submodule.map_comp]

/-- Every complete flag $F \in \mathrm{Fl}_n(K^n)$ lies in the $\mathrm{GL}_n(K)$-orbit of
`Module.stdCompleteFlag`. -/
theorem exists_gl_smul_stdCompleteFlag (F : CompleteFlag K n (Fin n → K)) :
    ∃ g : Matrix.GeneralLinearGroup (Fin n) K, g • stdCompleteFlag K n = F := by
  obtain ⟨e, he⟩ := exists_linearEquiv_stdCompleteFlag F
  let g : Matrix.GeneralLinearGroup (Fin n) K :=
    Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv e)
  have hlin : (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv = e := by
    simp only [g, MulEquiv.apply_symm_apply]; rfl
  exact ⟨g, (smul_def g (stdCompleteFlag K n)).trans (hlin.symm ▸ he)⟩

/-- The left action of $\mathrm{GL}_n(K)$ on $\mathrm{Fl}_n(K^n)$ is transitive. -/
instance instIsPretransitiveGL :
    MulAction.IsPretransitive (Matrix.GeneralLinearGroup (Fin n) K)
      (CompleteFlag K n (Fin n → K)) where
  exists_smul_eq F₁ F₂ := by
    obtain ⟨g₁, rfl⟩ := exists_gl_smul_stdCompleteFlag F₁
    obtain ⟨g₂, rfl⟩ := exists_gl_smul_stdCompleteFlag F₂
    exact ⟨g₂ * g₁⁻¹, by simp [mul_smul]⟩

private theorem map_stdCompleteFlag_le_of_isUpperTriangular
    {g : Matrix.GeneralLinearGroup (Fin n) K}
    (hg : (g : Matrix (Fin n) (Fin n) K).IsUpperTriangular) (i : Fin (n + 1)) :
    ((stdCompleteFlag K n).subspace i).map (g : Matrix (Fin n) (Fin n) K).mulVecLin ≤
      (stdCompleteFlag K n).subspace i := by
  rintro _ ⟨v, hv, rfl⟩
  have hv' : ∀ j : Fin n, i ≤ j.castSucc → v j = 0 := mem_stdCompleteFlag_subspace_iff.mp hv
  refine mem_stdCompleteFlag_subspace_iff.mpr fun r hr ↦ ?_
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  by_cases hc : c.castSucc < i
  · rw [hg (Fin.castSucc_lt_castSucc_iff.mp (hc.trans_le hr)), zero_mul]
  · rw [hv' c (not_lt.mp hc), mul_zero]

/-- An invertible matrix $g \in \mathrm{GL}_n(K)$ fixes `Module.stdCompleteFlag` if and only if
$g$ is upper triangular (`Matrix.IsUpperTriangular`). -/
theorem smul_stdCompleteFlag_eq_iff (g : Matrix.GeneralLinearGroup (Fin n) K) :
    g • stdCompleteFlag K n = stdCompleteFlag K n ↔
      (g : Matrix (Fin n) (Fin n) K).IsUpperTriangular := by
  refine ⟨fun h r c hcr ↦ ?_, fun hg ↦ CompleteFlag.ext (funext fun i ↦ ?_)⟩
  · have hmem : Pi.single c (1 : K) ∈ (stdCompleteFlag K n).subspace c.succ :=
      mem_stdCompleteFlag_subspace_iff.mpr fun j hj ↦
        Pi.single_eq_of_ne (Fin.succ_le_castSucc_iff.mp hj).ne' 1
    have himg : (g : Matrix (Fin n) (Fin n) K).mulVecLin (Pi.single c 1) ∈
        (g • stdCompleteFlag K n).subspace c.succ := Submodule.mem_map_of_mem hmem
    rw [h, mem_stdCompleteFlag_subspace_iff] at himg
    simpa [Matrix.mulVec_single_one] using himg r (Fin.succ_le_castSucc_iff.mpr hcr)
  · refine Submodule.eq_of_le_of_finrank_eq
      (map_stdCompleteFlag_le_of_isUpperTriangular hg i) ?_
    have h1 := (g • stdCompleteFlag K n).finrank_subspace i
    rw [smul_subspace] at h1
    exact h1.trans ((stdCompleteFlag K n).finrank_subspace i).symm

variable (K n) in
/-- The stabilizer in $\mathrm{GL}_n(K)$ of $F^{\mathrm{std}}_\bullet$ is the upper-triangular
Borel subgroup `TauCeti.upperTriangularGroup (Fin n) K`. -/
theorem stabilizer_stdCompleteFlag :
    MulAction.stabilizer (Matrix.GeneralLinearGroup (Fin n) K) (stdCompleteFlag K n) =
      TauCeti.upperTriangularGroup (Fin n) K := by
  ext g
  rw [MulAction.mem_stabilizer_iff, smul_stdCompleteFlag_eq_iff,
    TauCeti.UpperTriangularGroup.mem_iff]

/-- The canonical $\mathrm{GL}_n(K)$-equivariant bijection
$\mathrm{GL}_n(K) / B_n(K) \xrightarrow{\sim} \mathrm{Fl}_n(K^n)$ sending a Borel coset
$g B_n(K)$ to $g \cdot F^{\mathrm{std}}_\bullet$. -/
noncomputable def equivQuotientUpperTriangular :
    (Matrix.GeneralLinearGroup (Fin n) K ⧸ TauCeti.upperTriangularGroup (Fin n) K) ≃
      CompleteFlag K n (Fin n → K) :=
  Equiv.ofBijective
    (fun q ↦ Quotient.liftOn' q (fun g ↦ g • stdCompleteFlag K n) fun a b hab ↦ by
      rw [QuotientGroup.leftRel_apply, TauCeti.UpperTriangularGroup.mem_iff,
        ← smul_stdCompleteFlag_eq_iff] at hab
      calc
        a • stdCompleteFlag K n = a • ((a⁻¹ * b) • stdCompleteFlag K n) := by rw [hab]
        _ = b • stdCompleteFlag K n := by simp [mul_smul])
    ⟨fun q₁ q₂ h ↦ Quotient.inductionOn₂ q₁ q₂
        (fun a b (hab : a • stdCompleteFlag K n = b • stdCompleteFlag K n) ↦
          Quotient.sound' <| by
            rw [QuotientGroup.leftRel_apply, TauCeti.UpperTriangularGroup.mem_iff,
              ← smul_stdCompleteFlag_eq_iff, mul_smul, ← hab, inv_smul_smul]) h,
      fun F ↦ by
        obtain ⟨g, rfl⟩ := exists_gl_smul_stdCompleteFlag F
        exact ⟨QuotientGroup.mk g, rfl⟩⟩

/-- Evaluation of `Module.CompleteFlag.equivQuotientUpperTriangular` on a Borel coset
`QuotientGroup.mk g`. -/
@[simp, grind =]
theorem equivQuotientUpperTriangular_mk (g : Matrix.GeneralLinearGroup (Fin n) K) :
    equivQuotientUpperTriangular
        (QuotientGroup.mk g :
          Matrix.GeneralLinearGroup (Fin n) K ⧸ TauCeti.upperTriangularGroup (Fin n) K) =
      g • stdCompleteFlag K n := rfl

/-- $\mathrm{GL}_n(K)$-equivariance of `Module.CompleteFlag.equivQuotientUpperTriangular`. -/
@[simp, grind =]
theorem equivQuotientUpperTriangular_smul (g : Matrix.GeneralLinearGroup (Fin n) K)
    (q : Matrix.GeneralLinearGroup (Fin n) K ⧸ TauCeti.upperTriangularGroup (Fin n) K) :
    equivQuotientUpperTriangular (g • q) = g • equivQuotientUpperTriangular q := by
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
  change equivQuotientUpperTriangular (QuotientGroup.mk (g * h)) = _
  rw [equivQuotientUpperTriangular_mk, equivQuotientUpperTriangular_mk, mul_smul]

/-- The inverse of `Module.CompleteFlag.equivQuotientUpperTriangular` sends
$g \cdot F^{\mathrm{std}}_\bullet$ to $g B_n(K)$. -/
theorem equivQuotientUpperTriangular_symm_smul_stdCompleteFlag
    (g : Matrix.GeneralLinearGroup (Fin n) K) :
    equivQuotientUpperTriangular.symm (g • stdCompleteFlag K n) = QuotientGroup.mk g :=
  equivQuotientUpperTriangular.injective (by simp)

/-- The inverse of `Module.CompleteFlag.equivQuotientUpperTriangular` sends `stdCompleteFlag K n`
to the identity Borel coset. -/
@[simp]
theorem equivQuotientUpperTriangular_symm_stdCompleteFlag :
    equivQuotientUpperTriangular.symm (stdCompleteFlag K n) =
      QuotientGroup.mk (1 : Matrix.GeneralLinearGroup (Fin n) K) := by
  simpa only [one_smul] using
    equivQuotientUpperTriangular_symm_smul_stdCompleteFlag (1 : Matrix.GeneralLinearGroup (Fin n) K)

/-- $\mathrm{GL}_n(K)$-equivariance of the inverse of
`Module.CompleteFlag.equivQuotientUpperTriangular`. -/
@[simp]
theorem equivQuotientUpperTriangular_symm_smul (g : Matrix.GeneralLinearGroup (Fin n) K)
    (F : CompleteFlag K n (Fin n → K)) :
    equivQuotientUpperTriangular.symm (g • F) = g • equivQuotientUpperTriangular.symm F :=
  equivQuotientUpperTriangular.injective (by simp)

end BorelAction

end CompleteFlag

end Module

/-! ### Pointed Grassmannian chart homomorphisms -/

namespace Module.Grassmannian

universe u v

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
  {k : ℕ} {x : Fin k → M}

private theorem chartEquiv_comp_linearCombination {x : Fin k → M}
    {φ : M →ₗ[R] Fin k → R} (hφ : ∀ i, φ (x i) = Pi.single i 1) (v : Fin k → R) :
    φ (Fintype.linearCombination R x v) = v := by
  rw [Fintype.linearCombination_apply, map_sum]; ext j; simp [hφ, Pi.single_apply]

/-- The canonical $R$-linear retraction $M \to_R N_0$ onto a base point $N_0 \in U_x$ along the
splitting $M = N_0 \oplus \mathrm{span}_R\{x_0, \dots, x_{k-1}\}$. -/
noncomputable def chartBaseRetraction (N₀ : chart R x) :
    M →ₗ[R] N₀.val.toSubmodule :=
  (LinearMap.id - Fintype.linearCombination R x ∘ₗ (chartEquiv R x N₀).val).codRestrict
    N₀.val.toSubmodule fun m ↦ by
      rw [← ker_chartEquiv_apply x N₀, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.comp_apply, map_sub,
          chartEquiv_comp_linearCombination (chartEquiv R x N₀).property,
        sub_self]

/-- The retraction `Module.Grassmannian.chartBaseRetraction N₀` fixes every element of
`N₀.1.toSubmodule`. -/
@[simp]
theorem chartBaseRetraction_apply_coe (N₀ : chart R x) (n : N₀.val.toSubmodule) :
    chartBaseRetraction N₀ (n : M) = n := by
  apply Subtype.ext
  have hn : (chartEquiv R x N₀).val (n : M) = 0 := by
    rw [← LinearMap.mem_ker, ker_chartEquiv_apply]; exact n.property
  simp [chartBaseRetraction, hn]

/-- The retraction `Module.Grassmannian.chartBaseRetraction N₀` vanishes on every generator
`x i`. -/
@[simp]
theorem chartBaseRetraction_apply_self (N₀ : chart R x) (i : Fin k) :
    chartBaseRetraction N₀ (x i) = 0 := by
  apply Subtype.ext
  simp [chartBaseRetraction, Fintype.linearCombination_apply, Pi.single_apply]

/-- For any base point $N_0 \in U_x$ of the standard affine Grassmannian chart `chart R x`,
`chart R x` stands in canonical pointed bijection with the $R$-module of linear homomorphisms
$\mathrm{Hom}_R(N_0, M / N_0)$, mapping $N_0$ to $0$. -/
noncomputable def chartEquivHomQuotient (N₀ : chart R x) :
    chart R x ≃ (N₀.val.toSubmodule →ₗ[R] M ⧸ N₀.val.toSubmodule) where
  toFun N :=
    (chartQuotEquiv N₀).toLinearMap ∘ₗ (chartEquiv R x N).val ∘ₗ N₀.val.toSubmodule.subtype
  invFun ψ :=
    (chartEquiv R x).symm
      ⟨(chartEquiv R x N₀).val +
          (chartQuotEquiv N₀).symm.toLinearMap ∘ₗ ψ ∘ₗ chartBaseRetraction N₀,
        fun i ↦ by simp⟩
  left_inv N := by
    apply (chartEquiv R x).injective
    rw [Equiv.apply_symm_apply]
    ext m i
    have hret : ((chartEquiv R x N).val ∘ₗ N₀.val.toSubmodule.subtype) (chartBaseRetraction N₀ m) =
        (chartEquiv R x N).val m - (chartEquiv R x N₀).val m := by
      change (chartEquiv R x N).val (m - Fintype.linearCombination R x
        ((chartEquiv R x N₀).val m)) =
        _
      rw [map_sub, chartEquiv_comp_linearCombination (chartEquiv R x N).property]
    have hcomp : ((chartQuotEquiv N₀).symm.toLinearMap ∘ₗ
        ((chartQuotEquiv N₀).toLinearMap ∘ₗ (chartEquiv R x N).val ∘ₗ N₀.val.toSubmodule.subtype) ∘ₗ
          chartBaseRetraction N₀) m =
        (chartEquiv R x N).val m - (chartEquiv R x N₀).val m := by
      simpa only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
        LinearEquiv.symm_apply_apply] using hret
    simp [hcomp]
  right_inv ψ := by
    ext n
    have hn : (chartEquiv R x N₀).val (n : M) = 0 := by
      rw [← LinearMap.mem_ker, ker_chartEquiv_apply]; exact n.property
    simp [hn]

/-- Pointwise evaluation of `Module.Grassmannian.chartEquivHomQuotient`. -/
theorem chartEquivHomQuotient_apply (N₀ N : chart R x) (n : N₀.val.toSubmodule) :
    chartEquivHomQuotient N₀ N n = chartQuotEquiv N₀ ((chartEquiv R x N).val (n : M)) := rfl

/-- `Module.Grassmannian.chartEquivHomQuotient` maps the chosen base point $N_0 \in U_x$ to $0$. -/
@[simp, grind =]
theorem chartEquivHomQuotient_self (N₀ : chart R x) :
    chartEquivHomQuotient N₀ N₀ = 0 := by
  ext n
  have hn : (chartEquiv R x N₀).val (n : M) = 0 := by
    rw [← LinearMap.mem_ker, ker_chartEquiv_apply]; exact n.property
  simp [chartEquivHomQuotient_apply, hn]

/-- The inverse of `Module.Grassmannian.chartEquivHomQuotient` maps $0$ back to $N_0$. -/
@[simp, grind =]
theorem chartEquivHomQuotient_symm_zero (N₀ : chart R x) :
    (chartEquivHomQuotient N₀).symm 0 = N₀ :=
  (chartEquivHomQuotient N₀).injective (by simp)

/-- Underlying submodule of `(chartEquivHomQuotient N₀).symm ψ`. -/
@[simp]
theorem toSubmodule_chartEquivHomQuotient_symm_apply (N₀ : chart R x)
    (ψ : N₀.val.toSubmodule →ₗ[R] M ⧸ N₀.val.toSubmodule) :
    ((chartEquivHomQuotient N₀).symm ψ).val.toSubmodule =
      LinearMap.ker ((chartEquiv R x N₀).val +
        (chartQuotEquiv N₀).symm.toLinearMap ∘ₗ ψ ∘ₗ chartBaseRetraction N₀) :=
  toSubmodule_chartEquiv_symm_apply x _

end Module.Grassmannian
