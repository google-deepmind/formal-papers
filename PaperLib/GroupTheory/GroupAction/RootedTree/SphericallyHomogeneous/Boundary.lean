/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.GroupAction.Germ
public import PaperLib.GroupTheory.GroupAction.RootedTree.SphericallyHomogeneous.Basic
public import PaperLib.GroupTheory.GroupAction.RootedTree.SphericallyHomogeneous.Truncated

/-!
# Boundary Space and Group of Germs of Spherically Homogeneous Rooted Trees

This module develops the boundary space $\partial \mathcal{T}_X = \prod_{n \in \mathbb{N}} X_n$
of infinite rays in a spherically homogeneous rooted tree $\mathcal{T}_X$, its product topology
from discrete coordinate spaces, its clopen cylinder neighborhood basis, the continuous action of
`SeqTreeAut X`, and the exact vertex-section criterion for trivial germs, all proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Boundary rays, prefixes, shifts, and concatenation (`SeqTreeBoundary`)**:
   `SeqTreeBoundary X := ∀ n : ℕ, X n` equipped with the product topology of discrete coordinate
   spaces (`instTopologicalSpace`, `T2Space`, `@[ext] ext`), length-`n` prefixes `takeLevel`, tail
   shifts `shift`, and concatenation `append` with `@[simp, grind =]` laws.
2. **Cylinder sets and neighborhood basis**:
   `SeqTreeBoundary.cylinder` with `mem_cylinder_iff`, `mem_cylinder_takeLevel`,
   `cylinder_eq_range_append`, `isOpen_cylinder`, `isClosed_cylinder`, `isClopen_cylinder`, and
   `nhds_hasBasis_cylinder`.
3. **Continuous action of `SeqTreeAut X` and germ characterization**:
   `MulAction (SeqTreeAut X) (SeqTreeBoundary X)`, `takeLevel_smul`, `smul_append`,
   `ContinuousConstSMul (SeqTreeAut X) (SeqTreeBoundary X)`,
   `stabilizer_boundary_iff_forall_takeLevel`, and the vertex-section germ criterion
   `germ_mk_eq_one_iff_exists_restrict_eq_one`: an element `g` stabilizing `ω` has trivial germ
   at `ω` iff `(g : SeqTreeAut X).restrict (ω.takeLevel n) = 1` for some `n : ℕ`.
4. **Concrete witnesses on `fun n ↦ Fin (n + 2)`**:
   Nontrivial boundary rays (`SeqTreeBoundary.instNontrivial`), a nontrivial automorphism
   stabilizing `growingFinZeroRay` with trivial germ (`growingFinOffZeroRootedSwap`), and a
   nontrivial automorphism stabilizing `growingFinZeroRay` with nontrivial germ
   (`growingFinOffZeroDiagonalSwap`), witnessing
   `Nontrivial (MulAction.Germ (SeqTreeAut (fun n ↦ Fin (n + 2))) growingFinZeroRay)`.

## Main definitions

* `SeqTreeBoundary`, `SeqTreeBoundary.instTopologicalSpace`, `SeqTreeBoundary.takeLevel`,
  `SeqTreeBoundary.shift`, `SeqTreeBoundary.append`, `SeqTreeBoundary.cylinder`,
  `SeqTreeBoundary.instMulAction`: boundary space of infinite rays, product topology of discrete
  level alphabets, prefix truncation, tail shift, concatenation, cylinder sets, and automorphism
  group action.
* `SeqTreeBoundary.growingFinZeroRay`, `SeqTreeBoundary.offZeroSwapFun`,
  `SeqTreeBoundary.growingFinOffZeroRootedSwap`, `SeqTreeBoundary.growingFinOffZeroDiagonalSwap`:
  concrete non-degeneracy witnesses on the growing-alphabet tree `fun n ↦ Fin (n + 2)`.

## Main results

* `SeqTreeBoundary.ext`, `SeqTreeBoundary.instT2Space`, `SeqTreeBoundary.append_right_injective`:
  extensionality, Hausdorff separation, and left cancellation for boundary concatenation.
* `SeqTreeBoundary.cylinder_eq_range_append`, `SeqTreeBoundary.isOpen_cylinder`,
  `SeqTreeBoundary.isClosed_cylinder`, `SeqTreeBoundary.isClopen_cylinder`,
  `SeqTreeBoundary.nhds_hasBasis_cylinder`: clopenness and neighborhood-basis properties of
  cylinder sets.
* `SeqTreeBoundary.takeLevel_smul`, `SeqTreeBoundary.smul_append`,
  `SeqTreeBoundary.smul_mem_cylinder_iff`, `SeqTreeBoundary.preimage_smul_cylinder`,
  `SeqTreeBoundary.instContinuousConstSMul`,
  `SeqTreeBoundary.stabilizer_boundary_iff_forall_takeLevel`,
  `SeqTreeBoundary.germ_mk_seqTreeAut_eq_one_iff_exists_restrict_eq_one`,
  `SeqTreeBoundary.germ_mk_eq_one_iff_exists_restrict_eq_one`: equivariance, continuity,
  stabilizer characterization, and vertex-section characterization of trivial germs.
* `SeqTreeBoundary.instNontrivial`, `SeqTreeBoundary.growingFinOffZeroRootedSwap_stabilizes`,
  `SeqTreeBoundary.growingFinOffZeroRootedSwap_ne_one`,
  `SeqTreeBoundary.germ_mk_growingFinOffZeroRootedSwap_eq_one`,
  `SeqTreeBoundary.growingFinOffZeroDiagonalSwap_stabilizes`,
  `SeqTreeBoundary.germ_mk_growingFinOffZeroDiagonalSwap_ne_one`,
  `SeqTreeBoundary.instNontrivialGermGrowingFinZeroRay`: nontriviality of the boundary and
  separation between trivial and nontrivial germs at `growingFinZeroRay`.

## References

* [R. Engelking, *General topology*][engelking1989] (1989), Sigma Series in Pure Mathematics 6,
  viii+529, Ch. 2, §2.3, ISBN 3-88538-006-4, MR1039321.
* V. Nekrashevych, *Self-similar groups* (2005), Mathematical Surveys and Monographs 117,
  American Mathematical Society, Providence, RI.
* R. I. Grigorchuk, *Just infinite branch groups* (2000), in *New Horizons in Pro-$p$ Groups*,
  Progress in Mathematics 184, Birkhäuser, Boston.
* Alex Bishop, Eduard Schesler, *A branch group with unsolvable conjugacy problem*,
  arXiv:2509.12161 (2025) (source licensed under CC BY 4.0).

## Tags

rooted tree, boundary space, cylinder set, group of germs, spherically homogeneous tree
-/

public section

open scoped SeqTreeWord Topology MulAction.Germ

/-! ### 1. Boundary Space, Discrete Product Topology, Prefix Taking, Shift, and Append -/

/-- Boundary $\partial \mathcal{T}_X = \prod_{n \in \mathbb{N}} X_n$ of infinite rays in the
spherically homogeneous rooted tree associated with $X : \mathbb{N} \to \mathrm{Type}^*$. -/
@[expose] def SeqTreeBoundary (X : ℕ → Type*) : Type _ := ∀ n : ℕ, X n

namespace SeqTreeBoundary

variable {X : ℕ → Type*}

/-- Extensionality for infinite boundary rays in `SeqTreeBoundary X`. -/
@[ext]
theorem ext {ξ η : SeqTreeBoundary X} (h : ∀ n : ℕ, ξ n = η n) : ξ = η :=
  funext h

/-- Product topology on `SeqTreeBoundary X` induced by discrete topologies on all levels $X_n$. -/
instance instTopologicalSpace (X : ℕ → Type*) : TopologicalSpace (SeqTreeBoundary X) :=
  @Pi.topologicalSpace ℕ X (fun _ ↦ ⊥)

/-- `SeqTreeBoundary X` is Hausdorff since each discrete coordinate space is Hausdorff. -/
instance instT2Space (X : ℕ → Type*) : T2Space (SeqTreeBoundary X) :=
  @Pi.t2Space ℕ X (fun _ ↦ ⊥) fun _ ↦
    @T2Space.mk _ ⊥ fun _ _ h ↦ ⟨{_}, {_}, trivial, trivial, rfl, rfl, Set.disjoint_singleton.mpr h⟩

/-- Length-$n$ prefix $\xi|_n \in X^n$ of a boundary ray $\xi \in \partial \mathcal{T}_X$. -/
@[expose] def takeLevel (ξ : SeqTreeBoundary X) (n : ℕ) : LevelWord X n :=
  fun i ↦ ξ i.val

/-- Unfolding formula for `SeqTreeBoundary.takeLevel`. -/
theorem takeLevel_def (ξ : SeqTreeBoundary X) (n : ℕ) :
    ξ.takeLevel n = fun i : Fin n ↦ ξ i.val := rfl

/-- Coordinate evaluation of `SeqTreeBoundary.takeLevel`. -/
@[simp, grind =]
theorem takeLevel_apply (ξ : SeqTreeBoundary X) (n : ℕ) (i : Fin n) :
    ξ.takeLevel n i = ξ i.val := rfl

/-- The length-`0` prefix of any boundary ray is `LevelWord.nil`. -/
@[simp, grind =]
theorem takeLevel_zero (ξ : SeqTreeBoundary X) : ξ.takeLevel 0 = LevelWord.nil :=
  LevelWord.eq_of_zero rfl _ _

/-- Tail shift $\sigma^\ell(\xi) \in \partial \mathcal{T}_{X^{[\ell]}}$ given by
$k \mapsto \xi(\ell + k)$. -/
@[expose] def shift (ℓ : ℕ) (ξ : SeqTreeBoundary X) : SeqTreeBoundary (SeqTreeShift X ℓ) :=
  fun k ↦ ξ (ℓ + k)

/-- Unfolding formula for `SeqTreeBoundary.shift`. -/
theorem shift_def (ℓ : ℕ) (ξ : SeqTreeBoundary X) :
    ξ.shift ℓ = fun k ↦ ξ (ℓ + k) := rfl

/-- Coordinate evaluation of `SeqTreeBoundary.shift`. -/
@[simp, grind =]
theorem shift_apply (ℓ : ℕ) (ξ : SeqTreeBoundary X) (k : ℕ) :
    ξ.shift ℓ k = ξ (ℓ + k) := rfl

/-- Concatenation $v \eta \in \partial \mathcal{T}_X$ of a finite prefix $v \in X^\ell$ and an
infinite shifted ray $\eta \in \partial \mathcal{T}_{X^{[\ell]}}$. -/
@[expose] def append {ℓ : ℕ} (v : LevelWord X ℓ) (η : SeqTreeBoundary (SeqTreeShift X ℓ)) :
    SeqTreeBoundary X :=
  fun n ↦ if h : n < ℓ then v ⟨n, h⟩ else
    Equiv.cast (congrArg X (Nat.add_sub_cancel' (Nat.le_of_not_lt h))) (η (n - ℓ))

/-- Evaluation of `SeqTreeBoundary.append` on coordinates strictly before the prefix length. -/
@[simp, grind =]
theorem append_lt {ℓ : ℕ} (v : LevelWord X ℓ) (η : SeqTreeBoundary (SeqTreeShift X ℓ))
    {n : ℕ} (hn : n < ℓ) : append v η n = v ⟨n, hn⟩ := by
  simp [append, hn]

private lemma cast_shift_apply {ℓ m k : ℕ} (hmk : m = k)
    (hm : ℓ + m = ℓ + k) (η : SeqTreeBoundary (SeqTreeShift X ℓ)) :
    Equiv.cast (congrArg X hm) (η m) = η k := by
  subst hmk
  rfl

/-- Evaluation of `SeqTreeBoundary.append` on coordinates from the prefix length onward. -/
@[simp, grind =]
theorem append_add {ℓ : ℕ} (v : LevelWord X ℓ) (η : SeqTreeBoundary (SeqTreeShift X ℓ))
    (k : ℕ) : append v η (ℓ + k) = η k := by
  have hnot : ¬ (ℓ + k < ℓ) := Nat.not_lt.mpr (Nat.le_add_right ℓ k)
  simp only [append, hnot, ↓reduceDIte]
  exact cast_shift_apply (Nat.add_sub_cancel_left ℓ k)
    (Nat.add_sub_cancel' (Nat.le_add_right ℓ k)) η

/-- Taking the length-`ℓ` prefix of `append v η` recovers `v`. -/
@[simp, grind =]
theorem takeLevel_append {ℓ : ℕ} (v : LevelWord X ℓ) (η : SeqTreeBoundary (SeqTreeShift X ℓ)) :
    (append v η).takeLevel ℓ = v := by
  ext i
  exact append_lt v η i.isLt

/-- Shifting `append v η` by `ℓ` recovers `η`. -/
@[simp, grind =]
theorem shift_append {ℓ : ℕ} (v : LevelWord X ℓ) (η : SeqTreeBoundary (SeqTreeShift X ℓ)) :
    (append v η).shift ℓ = η := by
  ext k
  exact append_add v η k

/-- Any boundary ray `ξ` decomposes as `append (ξ.takeLevel ℓ) (ξ.shift ℓ)`. -/
@[simp, grind =]
theorem append_takeLevel_shift {ℓ : ℕ} (ξ : SeqTreeBoundary X) :
    append (ξ.takeLevel ℓ) (ξ.shift ℓ) = ξ := by
  ext n
  by_cases hn : n < ℓ
  · simp [hn]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hn)
    simp

/-- Left cancellation for `SeqTreeBoundary.append` at a fixed finite prefix `v`. -/
theorem append_right_injective {ℓ : ℕ} (v : LevelWord X ℓ) : Function.Injective (append v) :=
  fun _ _ h ↦ by simpa using congrArg (shift ℓ) h

/-! ### 2. Cylinder Sets and Neighborhood Basis -/

/-- Cylinder set $C(v) = \{\xi \in \partial \mathcal{T}_X \mid \xi|_n = v\}$ determined by a
level-$n$ word $v \in X^n$. -/
@[expose] def cylinder {n : ℕ} (v : LevelWord X n) : Set (SeqTreeBoundary X) :=
  {ξ | ξ.takeLevel n = v}

/-- Unfolding formula for `SeqTreeBoundary.cylinder`. -/
theorem cylinder_def {n : ℕ} (v : LevelWord X n) :
    cylinder v = {ξ : SeqTreeBoundary X | ξ.takeLevel n = v} := rfl

/-- Membership criterion in a cylinder set `cylinder v`. -/
@[simp, grind =]
theorem mem_cylinder_iff {n : ℕ} {v : LevelWord X n} {ξ : SeqTreeBoundary X} :
    ξ ∈ cylinder v ↔ ξ.takeLevel n = v := Iff.rfl

/-- Every ray belongs to the cylinder determined by its own length-`n` prefix. -/
theorem mem_cylinder_takeLevel (ξ : SeqTreeBoundary X) (n : ℕ) :
    ξ ∈ cylinder (ξ.takeLevel n) := rfl

/-- Every cylinder `cylinder v` coincides with `Set.range (append v)`. -/
theorem cylinder_eq_range_append {n : ℕ} (v : LevelWord X n) :
    cylinder v = Set.range (append v) := by
  ext ξ
  refine ⟨fun h ↦ ⟨ξ.shift n, ?_⟩, ?_⟩
  · have hv : ξ.takeLevel n = v := h
    rw [← hv, append_takeLevel_shift]
  · rintro ⟨η, rfl⟩
    exact takeLevel_append v η

private lemma cylinder_eq_pi {n : ℕ} (v : LevelWord X n) :
    cylinder v = (Set.Iio n).pi fun k ↦ if hk : k < n then {v ⟨k, hk⟩} else Set.univ := by
  ext ξ
  simp only [mem_cylinder_iff]
  refine ⟨fun h k hk ↦ ?_, fun h ↦ ?_⟩
  · have hk' : k < n := hk
    change ξ k ∈ if hlt : k < n then {v ⟨k, hlt⟩} else Set.univ
    simp only [hk', ↓reduceDIte, Set.mem_singleton_iff]
    exact congrFun h ⟨k, hk'⟩
  · ext ⟨k, hk⟩
    have hmem : ξ k ∈ if hlt : k < n then {v ⟨k, hlt⟩} else Set.univ := h k hk
    simp only [hk, ↓reduceDIte, Set.mem_singleton_iff] at hmem
    exact hmem

/-- Every cylinder `cylinder v` is open in `SeqTreeBoundary X`. -/
theorem isOpen_cylinder {n : ℕ} (v : LevelWord X n) : IsOpen (cylinder v) := by
  let _instDisc : ∀ k : ℕ, TopologicalSpace (X k) := fun _ ↦ ⊥
  rw [cylinder_eq_pi]
  change @IsOpen (∀ k : ℕ, X k) Pi.topologicalSpace _
  refine isOpen_set_pi (Set.finite_Iio n) fun k _ ↦ ?_
  by_cases hk : k < n
  · simp only [hk, ↓reduceDIte]
    exact trivial
  · simp only [hk, ↓reduceDIte]
    exact isOpen_univ

/-- Every cylinder `cylinder v` is closed in `SeqTreeBoundary X`. -/
theorem isClosed_cylinder {n : ℕ} (v : LevelWord X n) : IsClosed (cylinder v) := by
  let _instDisc : ∀ k : ℕ, TopologicalSpace (X k) := fun _ ↦ ⊥
  rw [cylinder_eq_pi]
  change @IsClosed (∀ k : ℕ, X k) Pi.topologicalSpace _
  refine isClosed_set_pi fun k _ ↦ ?_
  by_cases hk : k < n
  · simp only [hk, ↓reduceDIte]
    exact @isClosed_discrete (X k) ⊥ (DiscreteTopology.mk rfl) _
  · simp only [hk, ↓reduceDIte]
    exact isClosed_univ

/-- Every cylinder `cylinder v` is clopen in `SeqTreeBoundary X`. -/
theorem isClopen_cylinder {n : ℕ} (v : LevelWord X n) : IsClopen (cylinder v) :=
  ⟨isClosed_cylinder v, isOpen_cylinder v⟩

/-- Prefix cylinders `{cylinder (ω.takeLevel n) | n : ℕ}` form a neighborhood basis at `ω`. -/
theorem nhds_hasBasis_cylinder (ω : SeqTreeBoundary X) :
    (𝓝 ω).HasBasis (fun _ : ℕ ↦ True) fun n ↦ cylinder (ω.takeLevel n) := by
  refine Filter.hasBasis_iff.mpr fun U ↦ ⟨fun hU ↦ ?_, ?_⟩
  · have hU' : (U : Set (∀ k : ℕ, X k)) ∈
        @nhds (∀ k : ℕ, X k) (@Pi.topologicalSpace ℕ X (fun _ ↦ ⊥)) ω := hU
    rw [@nhds_pi ℕ X (fun _ ↦ ⊥) ω] at hU'
    obtain ⟨I, t, ht, hIU⟩ := (Filter.mem_pi' (f := fun k ↦ @nhds (X k) ⊥ (ω k))
      (s := (U : Set (∀ k : ℕ, X k)))).mp hU'
    let n : ℕ := I.sup Nat.succ
    refine ⟨n, trivial, fun ξ hξ ↦ hIU fun k hkI ↦ ?_⟩
    have hkn : k < n := lt_of_lt_of_le (Nat.lt_succ_self k) (Finset.le_sup hkI)
    have htk : t k ∈ @nhds (X k) ⊥ (ω k) := ht k
    have hωk : ω k ∈ t k := @mem_of_mem_nhds (X k) ⊥ (ω k) (t k) htk
    have hξk : ξ k = ω k := congrFun hξ ⟨k, hkn⟩
    rwa [hξk]
  · rintro ⟨n, -, hsub⟩
    exact Filter.mem_of_superset ((isOpen_cylinder (ω.takeLevel n)).mem_nhds
      (mem_cylinder_takeLevel ω n)) hsub

/-! ### 3. Continuous Action of `SeqTreeAut X` on `SeqTreeBoundary X` and Germs -/

private lemma smul_coord_compat (g : SeqTreeAut X) (ξ : SeqTreeBoundary X) {m n : ℕ}
    (hmn : m ≤ n) (i : Fin m) :
    (g • (ξ.takeLevel m)) i = (g • (ξ.takeLevel n)) ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩ := by
  have hpref : (⟨m, ξ.takeLevel m⟩ : SeqTreeWord X) ≤_pref ⟨n, ξ.takeLevel n⟩ :=
    ⟨hmn, fun _ ↦ rfl⟩
  have hgpref := g.isPrefix_apply hpref
  rw [← SeqTreeAut.mk_smul_levelWord, ← SeqTreeAut.mk_smul_levelWord] at hgpref
  exact hgpref.2 i

/-- Left action of `SeqTreeAut X` on `SeqTreeBoundary X` given at level $n$ by the $(n+1)$-st
level action on $\xi|_{n+1}$. -/
instance instMulAction : MulAction (SeqTreeAut X) (SeqTreeBoundary X) where
  smul g ξ n := (g • (ξ.takeLevel (n + 1))) ⟨n, Nat.lt_succ_self n⟩
  one_smul ξ := by
    ext n
    change ((1 : SeqTreeAut X) • (ξ.takeLevel (n + 1))) ⟨n, Nat.lt_succ_self n⟩ = ξ n
    rw [one_smul, takeLevel_apply]
  mul_smul g h ξ := by
    ext n
    change ((g * h) • (ξ.takeLevel (n + 1))) ⟨n, Nat.lt_succ_self n⟩ =
      (g • (takeLevel (fun m ↦ (h • (ξ.takeLevel (m + 1))) ⟨m, Nat.lt_succ_self m⟩ :
        SeqTreeBoundary X) (n + 1))) ⟨n, Nat.lt_succ_self n⟩
    have htake : takeLevel (fun m ↦ (h • (ξ.takeLevel (m + 1))) ⟨m, Nat.lt_succ_self m⟩ :
        SeqTreeBoundary X) (n + 1) = h • (ξ.takeLevel (n + 1)) := by
      ext ⟨m, hm⟩
      exact smul_coord_compat h ξ (Nat.succ_le_of_lt hm) ⟨m, Nat.lt_succ_self m⟩
    rw [htake, mul_smul]

/-- Coordinate evaluation of the `SeqTreeAut X` action on `SeqTreeBoundary X`. -/
theorem smul_apply (g : SeqTreeAut X) (ξ : SeqTreeBoundary X) (n : ℕ) :
    (g • ξ) n = (g • (ξ.takeLevel (n + 1))) ⟨n, Nat.lt_succ_self n⟩ := rfl

/-- Equivariance of `SeqTreeBoundary.takeLevel` under `SeqTreeAut X`. -/
@[simp, grind =]
theorem takeLevel_smul (g : SeqTreeAut X) (ξ : SeqTreeBoundary X) (n : ℕ) :
    (g • ξ).takeLevel n = g • (ξ.takeLevel n) := by
  ext ⟨k, hk⟩
  rw [takeLevel_apply, smul_apply]
  exact smul_coord_compat g ξ (Nat.succ_le_of_lt hk) ⟨k, Nat.lt_succ_self k⟩

private lemma takeLevel_append_add {ℓ k : ℕ} (v : LevelWord X ℓ)
    (η : SeqTreeBoundary (SeqTreeShift X ℓ)) :
    (append v η).takeLevel (ℓ + k) = LevelWord.append v (η.takeLevel k) := by
  ext ⟨i, hi⟩
  by_cases hiℓ : i < ℓ
  · rw [takeLevel_apply, append_lt v η hiℓ]
    exact (LevelWord.append_castAdd v (η.takeLevel k) ⟨i, hiℓ⟩).symm
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hiℓ)
    have hfn := LevelWord.append_natAdd v (η.takeLevel k) ⟨j, by omega⟩
    have hcast := LevelWord.cast_apply (LevelWord.append v (η.takeLevel k)) hj hi (by omega)
    rw [← hcast]
    have hlhs : (append v η).takeLevel (ℓ + k) ⟨i, hi⟩ =
        Equiv.cast (congrArg X hj.symm) (η j) := by
      rw [takeLevel_apply]
      have hadd := append_add v η j
      cases hj
      exact hadd
    exact hlhs.trans (congrArg (Equiv.cast (congrArg X hj.symm)) hfn.symm)

/-- Compatibility of `SeqTreeAut.restrict` with `SeqTreeBoundary.append`:
$g \cdot (v \eta) = (g \cdot v)\,(g|_v \cdot \eta)$. -/
@[simp, grind =]
theorem smul_append (g : SeqTreeAut X) {ℓ : ℕ} (v : LevelWord X ℓ)
    (η : SeqTreeBoundary (SeqTreeShift X ℓ)) :
    g • append v η = append (g • v) (g.restrict v • η) := by
  ext n
  by_cases hn : n < ℓ
  · rw [append_lt _ _ hn]
    have h := congrFun (takeLevel_smul g (append v η) ℓ) ⟨n, hn⟩
    simpa [takeLevel_append] using h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hn)
    rw [append_add]
    have hsmul := SeqTreeAut.smul_levelWord_append g v (η.takeLevel (k + 1))
    have hleft : (g • append v η) (ℓ + k) =
        (g • (append v η).takeLevel (ℓ + (k + 1))) ⟨ℓ + k, by omega⟩ := by
      rw [smul_apply]
      exact (smul_coord_compat g (append v η) (by omega) ⟨ℓ + k, Nat.lt_succ_self (ℓ + k)⟩).symm
    rw [hleft, takeLevel_append_add, hsmul]
    exact LevelWord.append_natAdd (g • v) (g.restrict v • η.takeLevel (k + 1))
      ⟨k, Nat.lt_succ_self k⟩

/-- Equivalence characterizing when `g • ξ` lies in a cylinder `cylinder v`. -/
theorem smul_mem_cylinder_iff (g : SeqTreeAut X) {n : ℕ} (v : LevelWord X n)
    (ξ : SeqTreeBoundary X) : g • ξ ∈ cylinder v ↔ ξ ∈ cylinder (g⁻¹ • v) := by
  simp only [mem_cylinder_iff, takeLevel_smul]
  exact ⟨fun h ↦ by rw [← h, inv_smul_smul], fun h ↦ by rw [h, smul_inv_smul]⟩

/-- Preimage of a cylinder `cylinder v` under left translation by `g : SeqTreeAut X`. -/
@[simp]
theorem preimage_smul_cylinder (g : SeqTreeAut X) {n : ℕ} (v : LevelWord X n) :
    (fun ξ : SeqTreeBoundary X ↦ g • ξ) ⁻¹' cylinder v = cylinder (g⁻¹ • v) := by
  ext ξ
  exact smul_mem_cylinder_iff g v ξ

/-- Each `g : SeqTreeAut X` acts continuously (hence by homeomorphisms) on `SeqTreeBoundary X`. -/
instance instContinuousConstSMul : ContinuousConstSMul (SeqTreeAut X) (SeqTreeBoundary X) where
  continuous_const_smul g := by
    let _instDisc : ∀ k : ℕ, TopologicalSpace (X k) := fun _ ↦ ⊥
    change @Continuous (SeqTreeBoundary X) (∀ n : ℕ, X n) _ Pi.topologicalSpace
      (fun ξ ↦ g • ξ)
    refine continuous_pi fun n ↦ ?_
    change @Continuous (SeqTreeBoundary X) (X n) _ ⊥ (fun ξ ↦ (g • ξ) n)
    rw [continuous_def]
    intro U _
    have hpre : (fun ξ : SeqTreeBoundary X ↦ (g • ξ) n) ⁻¹' U =
        ⋃ w ∈ {w : LevelWord X (n + 1) | w ⟨n, Nat.lt_succ_self n⟩ ∈ U},
          cylinder (g⁻¹ • w) := by
      ext ξ
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
      refine ⟨fun hU ↦ ⟨(g • ξ).takeLevel (n + 1), ?_, ?_⟩, ?_⟩
      · simpa [smul_apply, takeLevel_smul] using hU
      · rw [mem_cylinder_iff, takeLevel_smul, inv_smul_smul]
      · rintro ⟨w, hwU, hwξ⟩
        rw [mem_cylinder_iff] at hwξ
        have hξ' : (g • ξ).takeLevel (n + 1) = w := by
          rw [takeLevel_smul, hwξ, smul_inv_smul]
        have hpt := congrFun hξ' ⟨n, Nat.lt_succ_self n⟩
        change (g • ξ) n = w ⟨n, Nat.lt_succ_self n⟩ at hpt
        rwa [hpt]
    rw [hpre]
    exact isOpen_biUnion fun w _ ↦ isOpen_cylinder (g⁻¹ • w)

/-- An automorphism `g : SeqTreeAut X` stabilizes `ω : SeqTreeBoundary X` iff it fixes every
finite prefix `ω.takeLevel n`. -/
theorem stabilizer_boundary_iff_forall_takeLevel (g : SeqTreeAut X) (ω : SeqTreeBoundary X) :
    g ∈ MulAction.stabilizer (SeqTreeAut X) ω ↔ ∀ n : ℕ, g • ω.takeLevel n = ω.takeLevel n := by
  rw [MulAction.mem_stabilizer_iff]
  refine ⟨fun h n ↦ ?_, fun h ↦ ?_⟩
  · rw [← takeLevel_smul, h]
  · ext n
    exact congrFun (h (n + 1)) ⟨n, Nat.lt_succ_self n⟩

/-- An element `g` in the stabilizer of `ω` has trivial germ at `ω` in `SeqTreeAut X` if and only
if some vertex section `(g : SeqTreeAut X).restrict (ω.takeLevel n)` is `1`. -/
theorem germ_mk_seqTreeAut_eq_one_iff_exists_restrict_eq_one
    (ω : SeqTreeBoundary X) (g : MulAction.stabilizer (SeqTreeAut X) ω) :
    MulAction.Germ.mk (SeqTreeAut X) ω g = 1 ↔
      ∃ n : ℕ, (g : SeqTreeAut X).restrict (ω.takeLevel n) = 1 := by
  rw [MulAction.Germ.mk_eq_one_iff_exists_basis (SeqTreeAut X) (nhds_hasBasis_cylinder ω) g]
  refine exists_congr fun n ↦ ?_
  have hstab : (g : SeqTreeAut X) • ω.takeLevel n = ω.takeLevel n := by
    have hω : (g : SeqTreeAut X) • ω = ω := g.property
    rw [← takeLevel_smul, hω]
  rw [true_and, cylinder_eq_range_append]
  refine ⟨fun hfix ↦ ?_, fun hres ξ hξ ↦ ?_⟩
  · ext1 w
    let tail : SeqTreeBoundary (SeqTreeShift (SeqTreeShift X n) w.1) := fun k ↦
      Equiv.cast (congrArg X (Nat.add_assoc n w.1 k)) (ω (n + w.1 + k))
    let η : SeqTreeBoundary (SeqTreeShift X n) := append w.2 tail
    have hpt := hfix (append (ω.takeLevel n) η) ⟨η, rfl⟩
    change (g : SeqTreeAut X) • append (ω.takeLevel n) η = append (ω.takeLevel n) η at hpt
    rw [smul_append, hstab] at hpt
    have hη : (g : SeqTreeAut X).restrict (ω.takeLevel n) • η = η :=
      append_right_injective (ω.takeLevel n) hpt
    have htake : η.takeLevel w.1 = w.2 := takeLevel_append w.2 tail
    have hres_w : ((g : SeqTreeAut X).restrict (ω.takeLevel n)) • w.2 = w.2 := by
      rw [← htake, ← takeLevel_smul, hη]
    exact (SeqTreeAut.mk_smul_levelWord
      ((g : SeqTreeAut X).restrict (ω.takeLevel n)) w.2).symm.trans
      (congrArg (Sigma.mk w.1) hres_w)
  · obtain ⟨η, rfl⟩ := hξ
    rw [smul_append, hstab, hres, one_smul]

/-- An element `g` in the stabilizer of `ω` has trivial germ at `ω` inside a subgroup `H`
if and only if some vertex section `(g : SeqTreeAut X).restrict (ω.takeLevel n)` is `1`. -/
theorem germ_mk_eq_one_iff_exists_restrict_eq_one (H : Subgroup (SeqTreeAut X))
    (ω : SeqTreeBoundary X) (g : MulAction.stabilizer H ω) :
    MulAction.Germ.mk H ω g = 1 ↔ ∃ n : ℕ, (g : SeqTreeAut X).restrict (ω.takeLevel n) = 1 := by
  have hinj :
      MulAction.Germ.subtypeLift (G := SeqTreeAut X) (H := H) ω (MulAction.Germ.mk H ω g) = 1 ↔
        MulAction.Germ.mk H ω g = 1 := by
    refine ⟨fun h ↦ MulAction.Germ.subtypeLift_injective ω (h.trans (map_one _).symm), fun h ↦ ?_⟩
    rw [h, map_one]
  rw [← hinj, MulAction.Germ.subtypeLift_mk]
  exact germ_mk_seqTreeAut_eq_one_iff_exists_restrict_eq_one ω ⟨g.val.val, g.property⟩

/-! ### 4. Concrete Witnesses on `fun n ↦ Fin (n + 2)` -/

/-- When every level alphabet $X_n$ is nontrivial, `SeqTreeBoundary X` is nontrivial. -/
instance instNontrivial [∀ n, Nontrivial (X n)] : Nontrivial (SeqTreeBoundary X) :=
  ⟨⟨fun _ ↦ (exists_pair_ne (X _)).choose,
    fun n ↦ (exists_pair_ne (X n)).choose_spec.choose,
    fun h ↦ (exists_pair_ne (X 0)).choose_spec.choose_spec (congrFun h 0)⟩⟩

/-- Constant all-zero boundary ray `fun _ ↦ 0` in `SeqTreeBoundary (fun n ↦ Fin (n + 2))`. -/
@[expose] def growingFinZeroRay : SeqTreeBoundary (fun n ↦ Fin (n + 2)) :=
  fun _ ↦ 0

/-- Level-wise permutation on `Fin (k + 2)` that is `1` at `k = 0` and swaps `1` and `2`
for `k ≥ 1`. -/
@[expose] def offZeroSwapFun (k : ℕ) : Equiv.Perm (Fin (k + 2)) :=
  if hk : k = 0 then 1 else Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩

private lemma offZeroSwapFun_zero_eq (k : ℕ) : offZeroSwapFun k 0 = 0 := by
  by_cases hk : k = 0
  · simp [offZeroSwapFun, hk]
  · simp only [offZeroSwapFun, hk, ↓reduceDIte]
    refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;> intro h <;> have hv := congrArg Fin.val h <;>
      simp at hv

/-- Rooted automorphism at depth 2 on `fun n ↦ Fin (n + 2)` fixing the first-level letter `0` and
swapping `1` and `2` on level 2 (at the branch `1`), thus stabilizing `growingFinZeroRay` with
trivial germ. -/
@[expose] def growingFinOffZeroRootedSwap : SeqTreeAut (fun n ↦ Fin (n + 2)) :=
  SeqTreeAut.wreathMk 1 (fun x ↦ if x = 0 then 1 else SeqTreeAut.rootedAut (Equiv.swap 1 2))

private def growingFinZeroTail :
    SeqTreeBoundary (SeqTreeShift (fun n ↦ Fin (n + 2)) 1) :=
  fun _ ↦ 0

private lemma val_eq_of_idx_eq (f : ∀ m : ℕ, Fin (m + 2)) {a b : ℕ} (h : a = b) :
    (f a).val = (f b).val := by
  subst h
  rfl

private lemma growingFinZeroRay_eq_append :
    growingFinZeroRay =
      append (LevelWord.singletonEquiv (0 : Fin 2)) growingFinZeroTail := by
  ext n
  rcases n with _ | n
  · exact (congrArg Fin.val (append_lt (LevelWord.singletonEquiv (0 : Fin 2)) growingFinZeroTail
      Nat.one_pos)).symm
  · have hadd := append_add (LevelWord.singletonEquiv (0 : Fin 2)) growingFinZeroTail n
    have hcast := val_eq_of_idx_eq (append (LevelWord.singletonEquiv (0 : Fin 2))
      growingFinZeroTail) (Nat.add_comm n 1)
    change (growingFinZeroRay (n + 1)).val =
      (append (LevelWord.singletonEquiv (0 : Fin 2)) growingFinZeroTail (n + 1)).val
    rw [hcast]
    exact (congrArg Fin.val hadd).symm

/-- `growingFinOffZeroRootedSwap` stabilizes the all-zero boundary ray `growingFinZeroRay`. -/
theorem growingFinOffZeroRootedSwap_stabilizes :
    growingFinOffZeroRootedSwap • growingFinZeroRay = growingFinZeroRay := by
  conv_lhs => rw [growingFinZeroRay_eq_append]
  rw [smul_append, growingFinOffZeroRootedSwap, SeqTreeAut.smul_singletonEquiv,
    SeqTreeAut.firstLevelPerm_wreathMk, Equiv.Perm.one_apply, SeqTreeAut.restrict_singletonEquiv,
    SeqTreeAut.restrictLetter_wreathMk]
  simp only [↓reduceIte, one_smul]
  exact growingFinZeroRay_eq_append.symm

/-- `growingFinOffZeroRootedSwap` is nontrivial in `SeqTreeAut (fun n ↦ Fin (n + 2))`. -/
theorem growingFinOffZeroRootedSwap_ne_one : growingFinOffZeroRootedSwap ≠ 1 := fun h ↦ by
  have h1 := congrArg (fun g : SeqTreeAut (fun n ↦ Fin (n + 2)) ↦
      (g.restrictLetter 1).firstLevelPerm 1) h
  simp [growingFinOffZeroRootedSwap] at h1

/-- `growingFinOffZeroRootedSwap` lies in the stabilizer of `growingFinZeroRay` and has trivial
germ at `growingFinZeroRay`. -/
theorem germ_mk_growingFinOffZeroRootedSwap_eq_one :
    MulAction.Germ.mk (SeqTreeAut (fun n ↦ Fin (n + 2))) growingFinZeroRay
      ⟨growingFinOffZeroRootedSwap,
        (MulAction.mem_stabilizer_iff).mpr growingFinOffZeroRootedSwap_stabilizes⟩ = 1 := by
  rw [germ_mk_seqTreeAut_eq_one_iff_exists_restrict_eq_one]
  refine ⟨1, ?_⟩
  have htake : growingFinZeroRay.takeLevel 1 = LevelWord.singletonEquiv (0 : Fin 2) := by
    ext i
    rw [Fin.eq_zero i]
    rfl
  rw [htake, SeqTreeAut.restrict_singletonEquiv]
  change growingFinOffZeroRootedSwap.restrictLetter 0 = 1
  rw [growingFinOffZeroRootedSwap, SeqTreeAut.restrictLetter_wreathMk]
  simp only [↓reduceIte]

/-- Coordinatewise automorphism on `fun n ↦ Fin (n + 2)` fixing `0` everywhere (and level 0
entirely) while swapping `1` and `2` at every level `n ≥ 1`. -/
@[expose] def growingFinOffZeroDiagonalSwap : SeqTreeAut (fun n ↦ Fin (n + 2)) :=
  ⟨{ toFun := fun u ↦ ⟨u.1, fun i ↦ offZeroSwapFun i.val (u.2 i)⟩
     invFun := fun u ↦ ⟨u.1, fun i ↦ offZeroSwapFun i.val (u.2 i)⟩
     left_inv := fun u ↦ SeqTreeWord.ext rfl fun i _ ↦ by
       by_cases hi0 : i = 0 <;> simp [offZeroSwapFun, hi0]
     right_inv := fun u ↦ SeqTreeWord.ext rfl fun i _ ↦ by
       by_cases hi0 : i = 0 <;> simp [offZeroSwapFun, hi0] },
    fun _ ↦ rfl,
    fun {_ _} ⟨hle, h⟩ ↦ ⟨hle, fun i ↦ congrArg (offZeroSwapFun i.val) (h i)⟩⟩

private lemma smul_growingFinOffZeroDiagonalSwap_levelWord {n : ℕ}
    (v : LevelWord (fun m ↦ Fin (m + 2)) n) :
    growingFinOffZeroDiagonalSwap • v = fun i ↦ offZeroSwapFun i.val (v i) := by
  have hmk : (⟨n, growingFinOffZeroDiagonalSwap • v⟩ : SeqTreeWord (fun m ↦ Fin (m + 2))) =
      ⟨n, fun i ↦ offZeroSwapFun i.val (v i)⟩ :=
    (SeqTreeAut.mk_smul_levelWord growingFinOffZeroDiagonalSwap v).trans rfl
  exact eq_of_heq (Sigma.mk.inj_iff.mp hmk).2

/-- `growingFinOffZeroDiagonalSwap` stabilizes the all-zero boundary ray `growingFinZeroRay`. -/
theorem growingFinOffZeroDiagonalSwap_stabilizes :
    growingFinOffZeroDiagonalSwap • growingFinZeroRay = growingFinZeroRay := by
  ext n
  rw [smul_apply, smul_growingFinOffZeroDiagonalSwap_levelWord]
  exact congrArg Fin.val (offZeroSwapFun_zero_eq n)

/-- `growingFinOffZeroDiagonalSwap` stabilizes `growingFinZeroRay` yet has nontrivial germ at
`growingFinZeroRay`. -/
theorem germ_mk_growingFinOffZeroDiagonalSwap_ne_one :
    MulAction.Germ.mk (SeqTreeAut (fun n ↦ Fin (n + 2))) growingFinZeroRay
      ⟨growingFinOffZeroDiagonalSwap,
        (MulAction.mem_stabilizer_iff).mpr growingFinOffZeroDiagonalSwap_stabilizes⟩ ≠ 1 := by
  intro h1
  rw [germ_mk_seqTreeAut_eq_one_iff_exists_restrict_eq_one] at h1
  obtain ⟨n, hn⟩ := h1
  let v := growingFinZeroRay.takeLevel n
  let w : SeqTreeWord (SeqTreeShift (fun m ↦ Fin (m + 2)) n) :=
    ⟨2, fun _ ↦ ⟨1, by omega⟩⟩
  have hw1 : w.1 = 2 := rfl
  have hvw := SeqTreeAut.apply_append growingFinOffZeroDiagonalSwap v w
  rw [hn, SeqTreeAut.one_apply] at hvw
  have hlen : n + 1 < (SeqTreeWord.append v w).1 := by
    rw [SeqTreeWord.fst_append, hw1]; omega
  have hlen' : n + 1 < (growingFinOffZeroDiagonalSwap (SeqTreeWord.append v w)).1 := by
    rwa [SeqTreeAut.length_apply]
  have hlen'' : n + 1 < (SeqTreeWord.append (growingFinOffZeroDiagonalSwap • v) w).1 := by
    rw [SeqTreeWord.fst_append, hw1]; omega
  have hidx := congrArg Fin.val (congrFun (eq_of_heq (Sigma.mk.inj_iff.mp hvw).2) ⟨n + 1, hlen'⟩)
  have hlhs : ((growingFinOffZeroDiagonalSwap (SeqTreeWord.append v w)).2
      ⟨n + 1, hlen'⟩).val = 2 := by
    have h1 := SeqTreeWord.append_snd_add v w 1 hlen
    have h2 : offZeroSwapFun (n + 1) ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
      simp [offZeroSwapFun]
    exact congrArg Fin.val ((congrArg (offZeroSwapFun (n + 1)) h1).trans h2)
  have hrhs : ((SeqTreeWord.append (growingFinOffZeroDiagonalSwap • v) w).2
      ⟨n + 1, hlen''⟩).val = 1 := by
    have h1 := SeqTreeWord.append_snd_add (growingFinOffZeroDiagonalSwap • v) w 1 hlen''
    exact congrArg Fin.val h1
  have h21 : (2 : ℕ) = 1 := hlhs.symm.trans (hidx.trans hrhs)
  omega

/-- The germ group at `growingFinZeroRay` of `SeqTreeAut (fun n ↦ Fin (n + 2))` is nontrivial. -/
instance instNontrivialGermGrowingFinZeroRay :
    Nontrivial (MulAction.Germ (SeqTreeAut (fun n ↦ Fin (n + 2))) growingFinZeroRay) :=
  ⟨⟨MulAction.Germ.mk (SeqTreeAut (fun n ↦ Fin (n + 2))) growingFinZeroRay
      ⟨growingFinOffZeroDiagonalSwap,
        (MulAction.mem_stabilizer_iff).mpr growingFinOffZeroDiagonalSwap_stabilizes⟩,
    1, germ_mk_growingFinOffZeroDiagonalSwap_ne_one⟩⟩

end SeqTreeBoundary

end
