module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import TauCeti.Analysis.Normed.Module.Annihilator
public import TauCeti.Analysis.Normed.Module.Dual.Functoriality
public import TauCeti.Analysis.Normed.Module.Dual.Submodule

import Mathlib.Analysis.Normed.Algebra.Spectrum

/-!
# Banach-Space Nests, Nest Algebras, and Ringrose–Spivac Rank-One Criterion

This module develops the foundational theory of nests and nest algebras on a general real or
complex Banach space `X`, modeled canonically on `ClosedSubmodule 𝕜 X`, `StrongDual 𝕜 X`, and
`X →L[𝕜] X`.

## Main declarations

- `BanachNest.dualAnnihilator`: norm-closed annihilator `N⊥` inside `StrongDual 𝕜 X` of a
  closed subspace `N : ClosedSubmodule 𝕜 X`.
- `BanachNest.precomp_smulRight`, `BanachNest.smulRight_mul_smulRight`: rank-one operator
  adjoint and composition formulas for `ContinuousLinearMap.smulRight`.
- `BanachNest.IsNest`, `BanachNest.predSubspace`, `BanachNest.succSubspace`: Banach-space
  nests (complete chains of closed subspaces containing `⊥` and `⊤`) and their immediate
  predecessor/successor subspaces `N₋` and `N₊`.
- `BanachNest.nestAlgebra`, `BanachNest.isClosed_nestAlgebra`,
  `BanachNest.inv_smul_one_sub_mem_nestAlgebra`: the nest algebra `Alg 𝒩`, its norm-closedness,
  and invariance under resolvents `(μ • 1 - T)⁻¹ʳ` for `‖T‖ < ‖μ‖`.
- `BanachNest.suppSubspace`, `BanachNest.smulRight_mem_nestAlgebra_iff`: support subspaces and
  the Ringrose–Spivac characterization of rank-one operators `f.smulRight x ∈ nestAlgebra 𝒩`.
- `BanachNest.leftDenseSubspace`, `BanachNest.dense_leftDenseSubspace`,
  `BanachNest.rightAnnihilatorSubspace`: the canonical subspaces `𝒟₁(𝒩)` (norm-dense in `X`)
  and `𝒟₂(𝒩) ⊆ StrongDual 𝕜 X`, together with invariance under `nestAlgebra 𝒩`.

## References

* Yanfang Zhang, Jinchuan Hou, Xiaofei Qi, *Characterizing derivations for any nest algebras on
  Banach spaces by their behaviors at an injective operator*, arXiv:1311.5276 (2013) (source
  licensed under CC BY 3.0).
-/

public section

namespace BanachNest

open Filter Topology ContinuousLinearMap
open scoped Ring

/-! ### Annihilators and Rank-One Operator Calculus -/

section AnnihilatorAndRankOne

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The norm-closed annihilator `N⊥` of a closed subspace `N : ClosedSubmodule 𝕜 X` in
`StrongDual 𝕜 X`. -/
def dualAnnihilator (N : ClosedSubmodule 𝕜 X) : ClosedSubmodule 𝕜 (StrongDual 𝕜 X) where
  toSubmodule := N.toSubmodule.orthogonalBilin (topDualPairing 𝕜 X).flip
  isClosed' := N.toSubmodule.isClosed_orthogonalBilin_topDualPairing_flip

lemma dualAnnihilator_def (N : ClosedSubmodule 𝕜 X) :
    (dualAnnihilator N).toSubmodule = N.toSubmodule.orthogonalBilin (topDualPairing 𝕜 X).flip := by
  unfold dualAnnihilator
  rfl

@[simp]
lemma mem_dualAnnihilator_iff {N : ClosedSubmodule 𝕜 X} {f : StrongDual 𝕜 X} :
    f ∈ dualAnnihilator N ↔ ∀ x ∈ N, f x = 0 := by
  rw [← ClosedSubmodule.mem_toSubmodule_iff, dualAnnihilator_def, Submodule.mem_orthogonalBilin]
  simp [topDualPairing_apply]

lemma dualAnnihilator_anti {M N : ClosedSubmodule 𝕜 X} (h : M ≤ N) :
    dualAnnihilator N ≤ dualAnnihilator M :=
  fun _ hf x hx ↦ mem_dualAnnihilator_iff.mp hf x (h hx)

@[simp]
lemma dualAnnihilator_bot : dualAnnihilator (⊥ : ClosedSubmodule 𝕜 X) = ⊤ := by
  ext f; simp

@[simp]
lemma dualAnnihilator_top : dualAnnihilator (⊤ : ClosedSubmodule 𝕜 X) = ⊥ := by
  ext f; simp [ContinuousLinearMap.ext_iff]

/-- Hahn–Banach separation for a closed subspace: if `x ∉ N`, there exists `f ∈ N⊥` with
`f x = 1`. -/
theorem exists_mem_dualAnnihilator_apply_eq_one {N : ClosedSubmodule 𝕜 X} {x : X} (hx : x ∉ N) :
    ∃ f : StrongDual 𝕜 X, f ∈ dualAnnihilator N ∧ f x = 1 := by
  obtain ⟨f, hfn, hfx⟩ := Submodule.exists_dual_forall_mem_eq_zero_eq_one N.isClosed hx
  exact ⟨f, mem_dualAnnihilator_iff.mpr hfn, hfx⟩

/-- Every proper closed subspace `N < ⊤` has a nonzero functional in `N⊥`. -/
theorem exists_ne_zero_mem_dualAnnihilator_of_lt_top {N : ClosedSubmodule 𝕜 X} (hN : N < ⊤) :
    ∃ f : StrongDual 𝕜 X, f ∈ dualAnnihilator N ∧ f ≠ 0 := by
  obtain ⟨x, -, hxN⟩ := exists_mem_notMem_of_lt hN
  obtain ⟨f, hfN, hfx⟩ := exists_mem_dualAnnihilator_apply_eq_one hxN
  exact ⟨f, hfN, fun h0 ↦ by simp [h0] at hfx⟩

/-- The Banach adjoint of a rank-one operator `f.smulRight x` is `(κ x).smulRight f`. -/
@[scoped simp]
theorem precomp_smulRight (x : X) (f : StrongDual 𝕜 X) :
    (ContinuousLinearMap.precomp 𝕜 (f.smulRight x) : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) =
      (NormedSpace.inclusionInDoubleDual 𝕜 X x).smulRight f := by
  ext g y
  simp [NormedSpace.dual_def, mul_comm]

/-- Composition identity for rank-one operators:
`(f.smulRight x) * (g.smulRight y) = f y • g.smulRight x`. -/
@[scoped simp]
theorem smulRight_mul_smulRight (x y : X) (f g : StrongDual 𝕜 X) :
    f.smulRight x * g.smulRight y = f y • g.smulRight x := by
  ext z
  simp [mul_apply_eq_comp, smul_smul, mul_comm]

lemma smulRight_sq (x : X) (f : StrongDual 𝕜 X) :
    f.smulRight x * f.smulRight x = f x • f.smulRight x :=
  smulRight_mul_smulRight x x f f

@[scoped simp]
theorem smulRight_eq_zero_iff {x : X} {f : StrongDual 𝕜 X} :
    f.smulRight x = 0 ↔ x = 0 ∨ f = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hf : f = 0
    · exact Or.inr hf
    · obtain ⟨y, hy⟩ : ∃ y : X, f y ≠ 0 :=
        not_forall.mp fun h0 ↦ hf (ContinuousLinearMap.ext h0)
      have h0 : f y • x = 0 := by simpa using DFunLike.congr_fun h y
      exact Or.inl ((smul_eq_zero.mp h0).resolve_left hy)
  · rintro (rfl | rfl) <;> simp

lemma isIdempotentElem_smulRight_of_apply_eq_one {x : X} {f : StrongDual 𝕜 X} (h : f x = 1) :
    IsIdempotentElem (f.smulRight x) := by
  change f.smulRight x * f.smulRight x = f.smulRight x
  rw [smulRight_sq, h, one_smul]

lemma smulRight_sq_eq_zero_of_apply_eq_zero {x : X} {f : StrongDual 𝕜 X} (h : f x = 0) :
    (f.smulRight x) ^ 2 = 0 := by
  rw [sq, smulRight_sq, h, zero_smul]

end AnnihilatorAndRankOne

/-! ### Banach-Space Nests and Predecessor/Successor Subspaces -/

section NestDefs

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {𝒩 : Set (ClosedSubmodule 𝕜 X)} {M N P Q : ClosedSubmodule 𝕜 X}

/-- A **nest** on a Banach space `X` is a chain of closed linear subspaces containing `⊥` and
`⊤` and closed under arbitrary closed linear spans (`sSup`) and arbitrary intersections
(`sInf`). -/
def IsNest (𝒩 : Set (ClosedSubmodule 𝕜 X)) : Prop :=
  ⊥ ∈ 𝒩 ∧ ⊤ ∈ 𝒩 ∧ (∀ S ⊆ 𝒩, sSup S ∈ 𝒩) ∧ (∀ S ⊆ 𝒩, sInf S ∈ 𝒩) ∧ IsChain (· ≤ ·) 𝒩

lemma isNest_def (𝒩 : Set (ClosedSubmodule 𝕜 X)) :
    IsNest 𝒩 =
      (⊥ ∈ 𝒩 ∧ ⊤ ∈ 𝒩 ∧ (∀ S ⊆ 𝒩, sSup S ∈ 𝒩) ∧ (∀ S ⊆ 𝒩, sInf S ∈ 𝒩) ∧
        IsChain (· ≤ ·) 𝒩) := by
  unfold IsNest
  rfl

lemma isNest_iff :
    IsNest 𝒩 ↔
      ⊥ ∈ 𝒩 ∧ ⊤ ∈ 𝒩 ∧ (∀ S ⊆ 𝒩, sSup S ∈ 𝒩) ∧ (∀ S ⊆ 𝒩, sInf S ∈ 𝒩) ∧
        IsChain (· ≤ ·) 𝒩 := by
  unfold IsNest
  exact Iff.rfl

lemma IsNest.bot_mem (h𝒩 : IsNest 𝒩) : ⊥ ∈ 𝒩 := h𝒩.1

lemma IsNest.top_mem (h𝒩 : IsNest 𝒩) : ⊤ ∈ 𝒩 := h𝒩.2.1

lemma IsNest.sSup_mem (h𝒩 : IsNest 𝒩) {S : Set (ClosedSubmodule 𝕜 X)} (hS : S ⊆ 𝒩) :
    sSup S ∈ 𝒩 := h𝒩.2.2.1 S hS

lemma IsNest.sInf_mem (h𝒩 : IsNest 𝒩) {S : Set (ClosedSubmodule 𝕜 X)} (hS : S ⊆ 𝒩) :
    sInf S ∈ 𝒩 := h𝒩.2.2.2.1 S hS

lemma IsNest.isChain (h𝒩 : IsNest 𝒩) : IsChain (· ≤ ·) 𝒩 := h𝒩.2.2.2.2

lemma IsNest.total (h𝒩 : IsNest 𝒩) (hM : M ∈ 𝒩) (hN : N ∈ 𝒩) : M ≤ N ∨ N ≤ M :=
  h𝒩.isChain.total hM hN

lemma IsNest.le_or_lt (h𝒩 : IsNest 𝒩) (hM : M ∈ 𝒩) (hN : N ∈ 𝒩) : M ≤ N ∨ N < M :=
  (h𝒩.total hM hN).elim Or.inl fun h ↦
    (eq_or_lt_of_le h).elim (fun h' ↦ h' ▸ Or.inl le_rfl) Or.inr

/-- The trivial pair `{⊥, ⊤}` is a nest on any normed space `X`. -/
theorem isNest_pair_bot_top : IsNest ({⊥, ⊤} : Set (ClosedSubmodule 𝕜 X)) := by
  refine ⟨by simp, by simp, fun S hS ↦ ?_, fun S hS ↦ ?_, fun P hP Q hQ _ ↦ ?_⟩
  · by_cases htop : (⊤ : ClosedSubmodule 𝕜 X) ∈ S
    · exact Or.inr (top_le_iff.mp (le_sSup htop))
    · have hle : sSup S ≤ (⊥ : ClosedSubmodule 𝕜 X) := sSup_le fun K hK ↦ by
        rcases hS hK with rfl | rfl
        · exact le_rfl
        · exact absurd hK htop
      exact Or.inl (le_bot_iff.mp hle)
  · by_cases hbot : (⊥ : ClosedSubmodule 𝕜 X) ∈ S
    · exact Or.inl (le_bot_iff.mp (sInf_le hbot))
    · have hle : (⊤ : ClosedSubmodule 𝕜 X) ≤ sInf S := le_sInf fun K hK ↦ by
        rcases hS hK with rfl | rfl
        · exact absurd hK hbot
        · exact le_rfl
      exact Or.inr (top_le_iff.mp hle)
  · rcases hP with rfl | rfl <;> rcases hQ with rfl | rfl <;> simp

/-- The immediate predecessor subspace `N₋ = ⋁ {M ∈ 𝒩 | M < N}` in a nest `𝒩`. -/
noncomputable def predSubspace (𝒩 : Set (ClosedSubmodule 𝕜 X)) (N : ClosedSubmodule 𝕜 X) :
    ClosedSubmodule 𝕜 X :=
  sSup {M ∈ 𝒩 | M < N}

lemma predSubspace_def (𝒩 : Set (ClosedSubmodule 𝕜 X)) (N : ClosedSubmodule 𝕜 X) :
    predSubspace 𝒩 N = sSup {M ∈ 𝒩 | M < N} := by
  unfold predSubspace
  rfl

/-- The immediate successor subspace `N₊ = ⋀ {M ∈ 𝒩 | N < M}` in a nest `𝒩`. -/
noncomputable def succSubspace (𝒩 : Set (ClosedSubmodule 𝕜 X)) (N : ClosedSubmodule 𝕜 X) :
    ClosedSubmodule 𝕜 X :=
  sInf {M ∈ 𝒩 | N < M}

lemma succSubspace_def (𝒩 : Set (ClosedSubmodule 𝕜 X)) (N : ClosedSubmodule 𝕜 X) :
    succSubspace 𝒩 N = sInf {M ∈ 𝒩 | N < M} := by
  unfold succSubspace
  rfl

lemma predSubspace_le (𝒩 : Set (ClosedSubmodule 𝕜 X)) (N : ClosedSubmodule 𝕜 X) :
    predSubspace 𝒩 N ≤ N :=
  sSup_le fun _ h ↦ h.2.le

lemma le_succSubspace (𝒩 : Set (ClosedSubmodule 𝕜 X)) (N : ClosedSubmodule 𝕜 X) :
    N ≤ succSubspace 𝒩 N :=
  le_sInf fun _ h ↦ h.2.le

lemma le_predSubspace_of_lt (hM : M ∈ 𝒩) (hlt : M < N) : M ≤ predSubspace 𝒩 N :=
  le_sSup ⟨hM, hlt⟩

lemma succSubspace_le_of_lt (hM : M ∈ 𝒩) (hlt : N < M) : succSubspace 𝒩 N ≤ M :=
  sInf_le ⟨hM, hlt⟩

@[simp]
lemma predSubspace_bot (𝒩 : Set (ClosedSubmodule 𝕜 X)) : predSubspace 𝒩 ⊥ = ⊥ :=
  le_bot_iff.mp (predSubspace_le 𝒩 ⊥)

@[simp]
lemma succSubspace_top (𝒩 : Set (ClosedSubmodule 𝕜 X)) : succSubspace 𝒩 ⊤ = ⊤ :=
  top_le_iff.mp (le_succSubspace 𝒩 ⊤)

lemma IsNest.predSubspace_mem (h𝒩 : IsNest 𝒩) (N : ClosedSubmodule 𝕜 X) :
    predSubspace 𝒩 N ∈ 𝒩 :=
  h𝒩.sSup_mem fun _ h ↦ h.1

lemma IsNest.succSubspace_mem (h𝒩 : IsNest 𝒩) (N : ClosedSubmodule 𝕜 X) :
    succSubspace 𝒩 N ∈ 𝒩 :=
  h𝒩.sInf_mem fun _ h ↦ h.1

lemma IsNest.le_of_predSubspace_lt (h𝒩 : IsNest 𝒩) (hN : N ∈ 𝒩) (hM : M ∈ 𝒩)
    (h : predSubspace 𝒩 N < M) : N ≤ M :=
  (h𝒩.le_or_lt hN hM).elim id fun hlt ↦ absurd (le_predSubspace_of_lt hM hlt) (not_le_of_gt h)

lemma IsNest.le_of_lt_succSubspace (h𝒩 : IsNest 𝒩) (hN : N ∈ 𝒩) (hM : M ∈ 𝒩)
    (h : M < succSubspace 𝒩 N) : M ≤ N :=
  (h𝒩.le_or_lt hM hN).elim id fun hlt ↦ absurd (succSubspace_le_of_lt hM hlt) (not_le_of_gt h)

/-- If `succSubspace 𝒩 ⊥ = ⊥` and `⊥ < N` in `𝒩`, there exists `K ∈ 𝒩` strictly between `⊥`
and `N`. -/
theorem IsNest.exists_between_of_succSubspace_eq_bot (h𝒩 : IsNest 𝒩)
    (hsucc : succSubspace 𝒩 ⊥ = ⊥) {N : ClosedSubmodule 𝕜 X} (hN : N ∈ 𝒩) (hbot : ⊥ < N) :
    ∃ K ∈ 𝒩, ⊥ < K ∧ K < N := by
  by_contra hnone
  push Not at hnone
  have hle : N ≤ succSubspace 𝒩 ⊥ := le_sInf fun K ⟨hK𝒩, hKbot⟩ ↦
    (h𝒩.le_or_lt hN hK𝒩).elim id fun hKN ↦ absurd hKN (hnone K hK𝒩 hKbot)
  rw [hsucc] at hle
  exact not_le_of_gt hbot hle

/-- If `predSubspace 𝒩 ⊤ = ⊤` and `N < ⊤` in `𝒩`, there exists `K ∈ 𝒩` strictly between `N`
and `⊤`. -/
theorem IsNest.exists_between_of_predSubspace_eq_top (h𝒩 : IsNest 𝒩)
    (hpred : predSubspace 𝒩 ⊤ = ⊤) {N : ClosedSubmodule 𝕜 X} (hN : N ∈ 𝒩) (htop : N < ⊤) :
    ∃ K ∈ 𝒩, N < K ∧ K < ⊤ := by
  by_contra hnone
  push Not at hnone
  have hle : predSubspace 𝒩 ⊤ ≤ N := sSup_le fun K ⟨hK𝒩, hKtop⟩ ↦
    (h𝒩.le_or_lt hK𝒩 hN).elim id fun hNK ↦ absurd hKtop (hnone K hK𝒩 hNK)
  rw [hpred] at hle
  exact not_le_of_gt htop hle

private lemma bot_lt_top_of_nontrivial [Nontrivial X] : (⊥ : ClosedSubmodule 𝕜 X) < ⊤ := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  exact lt_of_le_of_ne bot_le fun h ↦ hx (by
    have hx0 : x ∈ (⊥ : ClosedSubmodule 𝕜 X) := h.symm ▸ trivial
    exact ClosedSubmodule.mem_bot.mp hx0)

/-- When `succSubspace 𝒩 ⊥ = ⊥` on a nontrivial space `X`, there exists a nontrivial proper
element `M ∈ 𝒩` with `⊥ < M < ⊤`. -/
theorem IsNest.exists_nontrivial_of_succSubspace_eq_bot [Nontrivial X] (h𝒩 : IsNest 𝒩)
    (hsucc : succSubspace 𝒩 ⊥ = ⊥) : ∃ M ∈ 𝒩, ⊥ < M ∧ M < ⊤ :=
  h𝒩.exists_between_of_succSubspace_eq_bot hsucc h𝒩.top_mem bot_lt_top_of_nontrivial

/-- When `predSubspace 𝒩 ⊤ = ⊤` on a nontrivial space `X`, there exists a nontrivial proper
element `M ∈ 𝒩` with `⊥ < M < ⊤`. -/
theorem IsNest.exists_nontrivial_of_predSubspace_eq_top [Nontrivial X] (h𝒩 : IsNest 𝒩)
    (hpred : predSubspace 𝒩 ⊤ = ⊤) : ∃ M ∈ 𝒩, ⊥ < M ∧ M < ⊤ :=
  h𝒩.exists_between_of_predSubspace_eq_top hpred h𝒩.bot_mem bot_lt_top_of_nontrivial

end NestDefs

/-! ### Nest Algebras, Norm-Closedness, and Resolvent Invariance -/

section NestAlgebraDefs

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {𝒩 𝒩₁ 𝒩₂ : Set (ClosedSubmodule 𝕜 X)} {T : X →L[𝕜] X}

/-- The **nest algebra** (invariant-subspace algebra) `Alg 𝒩` of all bounded linear operators
on `X` leaving every subspace `N ∈ 𝒩` invariant. -/
def nestAlgebra (𝒩 : Set (ClosedSubmodule 𝕜 X)) : Subalgebra 𝕜 (X →L[𝕜] X) where
  carrier := {T : X →L[𝕜] X | ∀ N ∈ 𝒩, ∀ x ∈ N, T x ∈ N}
  mul_mem' hS hT N hN _ hx := hS N hN _ (hT N hN _ hx)
  one_mem' _ _ _ hx := hx
  add_mem' hS hT N hN x hx := add_mem (hS N hN x hx) (hT N hN x hx)
  zero_mem' N _ _ _ := zero_mem N
  algebraMap_mem' c N _ _ hx := by
    simpa only [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self] using
      SMulMemClass.smul_mem c hx

@[simp]
lemma mem_nestAlgebra_iff : T ∈ nestAlgebra 𝒩 ↔ ∀ N ∈ 𝒩, ∀ x ∈ N, T x ∈ N := Iff.rfl

theorem nestAlgebra_anti (h : 𝒩₁ ⊆ 𝒩₂) : nestAlgebra 𝒩₂ ≤ nestAlgebra 𝒩₁ :=
  fun _ hT N hN ↦ hT N (h hN)

/-- Every nest algebra `nestAlgebra 𝒩` is norm-closed in `X →L[𝕜] X`. -/
theorem isClosed_nestAlgebra (𝒩 : Set (ClosedSubmodule 𝕜 X)) :
    IsClosed (nestAlgebra 𝒩 : Set (X →L[𝕜] X)) := by
  have hEq : (nestAlgebra 𝒩 : Set (X →L[𝕜] X)) =
      ⋂ N ∈ 𝒩, ⋂ x ∈ (N : Set X), (fun T : X →L[𝕜] X ↦ T x) ⁻¹' (N : Set X) := by
    ext T; simp [mem_nestAlgebra_iff]
  rw [hEq]
  exact isClosed_biInter fun N _ ↦ isClosed_biInter fun x _ ↦
    N.isClosed.preimage (ContinuousLinearMap.apply 𝕜 X x).continuous

/-- If `T ∈ nestAlgebra 𝒩` and `N ∈ 𝒩`, then the Banach adjoint `precomp 𝕜 T` leaves
`dualAnnihilator N` invariant. -/
theorem precomp_mem_dualAnnihilator_of_mem_nestAlgebra (hT : T ∈ nestAlgebra 𝒩)
    {N : ClosedSubmodule 𝕜 X} (hN : N ∈ 𝒩) {f : StrongDual 𝕜 X} (hf : f ∈ dualAnnihilator N) :
    (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) f ∈
      dualAnnihilator N := by
  rw [mem_dualAnnihilator_iff] at hf ⊢
  intro x hx
  exact hf (T x) (hT N hN x hx)

end NestAlgebraDefs

section ResolventInvariance

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

private noncomputable def unitSmulOneSub {T : X →L[𝕜] X} {μ : 𝕜} (hμ : ‖T‖ < ‖μ‖) :
    (X →L[𝕜] X)ˣ :=
  have hμ0 : μ ≠ 0 := norm_ne_zero_iff.mp (lt_of_le_of_lt (norm_nonneg T) hμ).ne'
  have ha : ‖μ⁻¹ • T‖ < 1 := by
    rw [norm_smul, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.mpr hμ0)]
    simpa only [mul_one] using hμ
  let u := Units.oneSub (μ⁻¹ • T) ha
  { val := μ • (1 : X →L[𝕜] X) - T
    inv := μ⁻¹ • ((u⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X)
    val_inv := by
      calc (μ • (1 : X →L[𝕜] X) - T) * (μ⁻¹ • ((u⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X))
          = (μ • (1 - μ⁻¹ • T)) * (μ⁻¹ • ((u⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X)) := by
              rw [smul_sub, smul_smul, mul_inv_cancel₀ hμ0, one_smul]
        _ = (μ * μ⁻¹) • ((u : X →L[𝕜] X) * ((u⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X)) :=
              smul_mul_smul_comm _ _ _ _
        _ = 1 := by simp [hμ0]
    inv_val := by
      calc (μ⁻¹ • ((u⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X)) * (μ • (1 : X →L[𝕜] X) - T)
          = (μ⁻¹ • ((u⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X)) * (μ • (1 - μ⁻¹ • T)) := by
              rw [smul_sub, smul_smul, mul_inv_cancel₀ hμ0, one_smul]
        _ = (μ⁻¹ * μ) • (((u⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) * (u : X →L[𝕜] X)) :=
              smul_mul_smul_comm _ _ _ _
        _ = 1 := by simp [hμ0] }

/-- If `‖T‖ < ‖μ‖`, then `μ • 1 - T` is a unit in `X →L[𝕜] X`. -/
theorem isUnit_smul_one_sub_of_norm_lt {T : X →L[𝕜] X} {μ : 𝕜} (hμ : ‖T‖ < ‖μ‖) :
    IsUnit (μ • (1 : X →L[𝕜] X) - T) :=
  ⟨unitSmulOneSub hμ, rfl⟩

private lemma inv_smul_one_sub_eq {T : X →L[𝕜] X} {μ : 𝕜} (hμ : ‖T‖ < ‖μ‖) :
    (μ • (1 : X →L[𝕜] X) - T)⁻¹ʳ = μ⁻¹ • (1 - μ⁻¹ • T)⁻¹ʳ := by
  have hμ0 : μ ≠ 0 := norm_ne_zero_iff.mp (lt_of_le_of_lt (norm_nonneg T) hμ).ne'
  have ha : ‖μ⁻¹ • T‖ < 1 := by
    rw [norm_smul, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.mpr hμ0)]
    simpa only [mul_one] using hμ
  rw [show (μ • (1 : X →L[𝕜] X) - T) = (unitSmulOneSub hμ : X →L[𝕜] X) from rfl]
  rw [Ring.inverse_unit (unitSmulOneSub hμ)]
  change μ⁻¹ • (((Units.oneSub (μ⁻¹ • T) ha)⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) =
    μ⁻¹ • (1 - μ⁻¹ • T)⁻¹ʳ
  rw [← Ring.inverse_unit (Units.oneSub (μ⁻¹ • T) ha)]
  rfl

/-- For `T ∈ nestAlgebra 𝒩` and `‖T‖ < ‖μ‖`, the resolvent `(μ • 1 - T)⁻¹ʳ` belongs to
`nestAlgebra 𝒩`. -/
theorem inv_smul_one_sub_mem_nestAlgebra {𝒩 : Set (ClosedSubmodule 𝕜 X)}
    {T : X →L[𝕜] X} (hT : T ∈ nestAlgebra 𝒩) {μ : 𝕜} (hμ : ‖T‖ < ‖μ‖) :
    (μ • (1 : X →L[𝕜] X) - T)⁻¹ʳ ∈ nestAlgebra 𝒩 := by
  have hμ0 : μ ≠ 0 := norm_ne_zero_iff.mp (lt_of_le_of_lt (norm_nonneg T) hμ).ne'
  set a : X →L[𝕜] X := μ⁻¹ • T
  have ha_mem : a ∈ nestAlgebra 𝒩 := (nestAlgebra 𝒩).smul_mem hT μ⁻¹
  have ha_norm : ‖a‖ < 1 := by
    rw [norm_smul, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.mpr hμ0)]
    simpa only [mul_one] using hμ
  have hsum : HasSum (fun n : ℕ ↦ a ^ n) (1 - a)⁻¹ʳ := hasSum_geom_series_inverse a ha_norm
  have hinv_one_sub : (1 - a)⁻¹ʳ ∈ nestAlgebra 𝒩 := by
    refine (isClosed_nestAlgebra 𝒩).mem_of_tendsto hsum.tendsto_sum_nat ?_
    exact Eventually.of_forall fun n ↦ (nestAlgebra 𝒩).sum_mem fun k _ ↦
      (nestAlgebra 𝒩).pow_mem ha_mem k
  rw [inv_smul_one_sub_eq hμ]
  exact (nestAlgebra 𝒩).smul_mem hinv_one_sub μ⁻¹

/-- Norm estimate on the resolvent: `‖(μ • 1 - T)⁻¹ʳ‖ ≤ (‖μ‖ - ‖T‖)⁻¹` whenever `‖T‖ < ‖μ‖`. -/
theorem norm_inv_smul_one_sub_le {T : X →L[𝕜] X} {μ : 𝕜} (hμ : ‖T‖ < ‖μ‖) :
    ‖(μ • (1 : X →L[𝕜] X) - T)⁻¹ʳ‖ ≤ (‖μ‖ - ‖T‖)⁻¹ := by
  have hμ0 : μ ≠ 0 := norm_ne_zero_iff.mp (lt_of_le_of_lt (norm_nonneg T) hμ).ne'
  have hμpos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ0
  set a : X →L[𝕜] X := μ⁻¹ • T
  have ha_norm : ‖a‖ < 1 := by
    rw [norm_smul, norm_inv, inv_mul_lt_iff₀ hμpos]
    simpa only [mul_one] using hμ
  have hpow : ∀ n : ℕ, ‖a ^ n‖ ≤ ‖a‖ ^ n := fun n ↦ by
    cases n with
    | zero =>
        rw [pow_zero, pow_zero, ContinuousLinearMap.one_def]
        exact ContinuousLinearMap.norm_id_le
    | succ k => exact norm_pow_le' a k.succ_pos
  have hgeom : Summable (fun n : ℕ ↦ ‖a‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg a) ha_norm
  have hsna : Summable (fun n : ℕ ↦ ‖a ^ n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpow hgeom
  have h1 : ‖(1 - a)⁻¹ʳ‖ ≤ (1 - ‖a‖)⁻¹ := by
    rw [← geom_series_eq_inverse a ha_norm]
    calc ‖∑' n : ℕ, a ^ n‖
        ≤ ∑' n : ℕ, ‖a ^ n‖ := norm_tsum_le_tsum_norm hsna
      _ ≤ ∑' n : ℕ, ‖a‖ ^ n := hsna.tsum_le_tsum hpow hgeom
      _ = (1 - ‖a‖)⁻¹ := tsum_geometric_of_lt_one (norm_nonneg a) ha_norm
  rw [inv_smul_one_sub_eq hμ, norm_smul, norm_inv]
  calc ‖μ‖⁻¹ * ‖(1 - a)⁻¹ʳ‖
      ≤ ‖μ‖⁻¹ * (1 - ‖a‖)⁻¹ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hμpos.le)
    _ = (‖μ‖ - ‖T‖)⁻¹ := by
        rw [norm_smul, norm_inv, ← mul_inv]
        congr 1
        rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hμpos.ne', one_mul]

end ResolventInvariance

/-! ### Support Subspaces and Ringrose–Spivac Rank-One Criterion -/

section RankOneCriterion

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {𝒩 : Set (ClosedSubmodule 𝕜 X)} {N : ClosedSubmodule 𝕜 X}

/-- The **support subspace** `⋂ {N ∈ 𝒩 | x ∈ N}` of a vector `x` relative to `𝒩`. -/
noncomputable def suppSubspace (𝒩 : Set (ClosedSubmodule 𝕜 X)) (x : X) : ClosedSubmodule 𝕜 X :=
  sInf {N ∈ 𝒩 | x ∈ N}

lemma suppSubspace_def (𝒩 : Set (ClosedSubmodule 𝕜 X)) (x : X) :
    suppSubspace 𝒩 x = sInf {N ∈ 𝒩 | x ∈ N} := by
  unfold suppSubspace
  rfl

@[simp]
lemma mem_suppSubspace (𝒩 : Set (ClosedSubmodule 𝕜 X)) (x : X) : x ∈ suppSubspace 𝒩 x :=
  ClosedSubmodule.mem_sInf.mpr fun _ h ↦ h.2

lemma suppSubspace_le_of_mem {x : X} (hN : N ∈ 𝒩) (hx : x ∈ N) : suppSubspace 𝒩 x ≤ N :=
  sInf_le ⟨hN, hx⟩

lemma suppSubspace_le_iff (hN : N ∈ 𝒩) {x : X} : suppSubspace 𝒩 x ≤ N ↔ x ∈ N :=
  ⟨fun h ↦ h (mem_suppSubspace 𝒩 x), suppSubspace_le_of_mem hN⟩

lemma IsNest.suppSubspace_mem (h𝒩 : IsNest 𝒩) (x : X) : suppSubspace 𝒩 x ∈ 𝒩 :=
  h𝒩.sInf_mem fun _ h ↦ h.1

lemma IsNest.suppSubspace_eq_bot_iff (h𝒩 : IsNest 𝒩) {x : X} :
    suppSubspace 𝒩 x = ⊥ ↔ x = 0 := by
  rw [← le_bot_iff, suppSubspace_le_iff h𝒩.bot_mem, ClosedSubmodule.mem_bot]

/-- **Ringrose–Spivac rank-one criterion**: for a nest `𝒩` on a Banach space `X`, a rank-one
operator `f.smulRight x` belongs to `nestAlgebra 𝒩` iff there exists `N ∈ 𝒩` such that `x ∈ N`
and `f ∈ dualAnnihilator (predSubspace 𝒩 N)`. -/
theorem smulRight_mem_nestAlgebra_iff (h𝒩 : IsNest 𝒩) (x : X) (f : StrongDual 𝕜 X) :
    f.smulRight x ∈ nestAlgebra 𝒩 ↔
      ∃ N ∈ 𝒩, x ∈ N ∧ f ∈ dualAnnihilator (predSubspace 𝒩 N) := by
  refine ⟨fun hmem ↦ ?_, fun ⟨N, hN, hxN, hfN⟩ M hM y hyM ↦ ?_⟩
  · by_cases hx0 : x = 0
    · refine ⟨⊥, h𝒩.bot_mem, hx0 ▸ zero_mem _, ?_⟩
      simp [predSubspace_bot]
    · refine ⟨suppSubspace 𝒩 x, h𝒩.suppSubspace_mem x, mem_suppSubspace 𝒩 x, ?_⟩
      let K : ClosedSubmodule 𝕜 X :=
        ⟨LinearMap.ker (f : X →ₗ[𝕜] 𝕜), isClosed_singleton.preimage f.continuous⟩
      have hpred_le_K : predSubspace 𝒩 (suppSubspace 𝒩 x) ≤ K := by
        refine sSup_le fun M ⟨hM, hMN⟩ z hzM ↦ ?_
        have hz_mem : f z • x ∈ M := by
          simpa only [smulRight_apply] using hmem M hM z hzM
        by_contra hfz
        have hxM : x ∈ M := by
          rw [← inv_smul_smul₀ hfz x]
          exact M.smul_mem (f z)⁻¹ hz_mem
        exact not_le_of_gt hMN (suppSubspace_le_of_mem hM hxM)
      rw [mem_dualAnnihilator_iff]
      intro y hy
      exact LinearMap.mem_ker.mp (hpred_le_K hy)
  · simp only [smulRight_apply]
    rcases h𝒩.le_or_lt hN hM with hNM | hMN
    · exact M.smul_mem (f y) (hNM hxN)
    · have hy_pred : y ∈ predSubspace 𝒩 N := le_predSubspace_of_lt hM hMN hyM
      rw [mem_dualAnnihilator_iff.mp hfN y hy_pred, zero_smul]
      exact zero_mem M

/-- Sufficient condition for rank-one membership: if `N ∈ 𝒩`, `x ∈ N`, and
`f ∈ dualAnnihilator N`, then `f.smulRight x ∈ nestAlgebra 𝒩`. -/
theorem smulRight_mem_nestAlgebra_of_mem_dualAnnihilator (h𝒩 : IsNest 𝒩)
    {N : ClosedSubmodule 𝕜 X} (hN : N ∈ 𝒩) {x : X} (hx : x ∈ N)
    {f : StrongDual 𝕜 X} (hf : f ∈ dualAnnihilator N) :
    f.smulRight x ∈ nestAlgebra 𝒩 :=
  (smulRight_mem_nestAlgebra_iff h𝒩 x f).mpr
    ⟨N, hN, hx, dualAnnihilator_anti (predSubspace_le 𝒩 N) hf⟩

end RankOneCriterion

/-! ### Canonical Subspaces `𝒟₁(𝒩)` and `𝒟₂(𝒩)` -/

section CanonicalSubspaces

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {𝒩 : Set (ClosedSubmodule 𝕜 X)}

/-- The subspace `𝒟₁(𝒩) = ⨆ {N ∈ 𝒩 | predSubspace 𝒩 N ≠ ⊤}` of `X`. When `𝒩` is a nest on a
nontrivial space `X`, this coincides with the set-theoretic union of all `N ∈ 𝒩` with
`N₋ ≠ ⊤`. -/
noncomputable def leftDenseSubspace (𝒩 : Set (ClosedSubmodule 𝕜 X)) : Submodule 𝕜 X :=
  ⨆ N ∈ {N ∈ 𝒩 | predSubspace 𝒩 N ≠ ⊤}, N.toSubmodule

lemma leftDenseSubspace_def (𝒩 : Set (ClosedSubmodule 𝕜 X)) :
    leftDenseSubspace 𝒩 = ⨆ N ∈ {N ∈ 𝒩 | predSubspace 𝒩 N ≠ ⊤}, N.toSubmodule := by
  unfold leftDenseSubspace
  rfl

lemma mem_leftDenseSubspace_of_mem {N : ClosedSubmodule 𝕜 X} (hN : N ∈ 𝒩)
    (hpred : predSubspace 𝒩 N ≠ ⊤) {x : X} (hx : x ∈ N) : x ∈ leftDenseSubspace 𝒩 := by
  rw [leftDenseSubspace_def]
  exact Submodule.mem_iSup_of_mem N (Submodule.mem_iSup_of_mem ⟨hN, hpred⟩ hx)

/-- Characterization of membership in `leftDenseSubspace 𝒩` on a nontrivial space. -/
theorem mem_leftDenseSubspace_iff [Nontrivial X] (h𝒩 : IsNest 𝒩) {x : X} :
    x ∈ leftDenseSubspace 𝒩 ↔ ∃ N ∈ 𝒩, predSubspace 𝒩 N ≠ ⊤ ∧ x ∈ N := by
  refine ⟨fun hx ↦ ?_, fun ⟨N, hN, hpred, hx⟩ ↦ mem_leftDenseSubspace_of_mem hN hpred hx⟩
  rw [leftDenseSubspace_def] at hx
  have hbot_ne_top : (⊥ : ClosedSubmodule 𝕜 X) ≠ ⊤ := bot_lt_top_of_nontrivial.ne
  refine Submodule.iSup_induction
    (motive := fun z ↦ ∃ N ∈ 𝒩, predSubspace 𝒩 N ≠ ⊤ ∧ z ∈ N)
    _ hx (fun N y hy ↦ ?_)
    ⟨⊥, h𝒩.bot_mem, by simp [predSubspace_bot, hbot_ne_top], zero_mem _⟩ ?_
  · by_cases hNS : N ∈ {N ∈ 𝒩 | predSubspace 𝒩 N ≠ ⊤}
    · rw [iSup_pos hNS] at hy
      exact ⟨N, hNS.1, hNS.2, hy⟩
    · rw [iSup_neg hNS, Submodule.mem_bot] at hy
      exact ⟨⊥, h𝒩.bot_mem, by simp [predSubspace_bot, hbot_ne_top], hy ▸ zero_mem _⟩
  · rintro _ _ ⟨M, hM, hMp, hxM⟩ ⟨N, hN, hNp, hyN⟩
    rcases h𝒩.total hM hN with hMN | hNM
    · exact ⟨N, hN, hNp, add_mem (hMN hxM) hyN⟩
    · exact ⟨M, hM, hMp, add_mem hxM (hNM hyN)⟩

/-- If `predSubspace 𝒩 ⊤ ≠ ⊤`, then `leftDenseSubspace 𝒩 = ⊤`. -/
theorem leftDenseSubspace_eq_top_of_predSubspace_ne_top (h𝒩 : IsNest 𝒩)
    (hpred : predSubspace 𝒩 ⊤ ≠ ⊤) : leftDenseSubspace 𝒩 = ⊤ :=
  top_le_iff.mp fun _ _ ↦ mem_leftDenseSubspace_of_mem h𝒩.top_mem hpred trivial

/-- `leftDenseSubspace 𝒩` is norm-dense in `X`. -/
theorem dense_leftDenseSubspace (h𝒩 : IsNest 𝒩) :
    Dense (leftDenseSubspace 𝒩 : Set X) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  by_cases hnt : Nontrivial X
  · by_cases hpred : predSubspace 𝒩 ⊤ = ⊤
    · have hEq : {N ∈ 𝒩 | predSubspace 𝒩 N ≠ ⊤} = {N ∈ 𝒩 | N < ⊤} := by
        ext N
        refine ⟨fun ⟨hN, hne⟩ ↦ ⟨hN, lt_of_le_of_ne le_top fun h ↦ hne (h ▸ hpred)⟩,
          fun ⟨hN, hlt⟩ ↦ ⟨hN, fun h ↦ not_le_of_gt hlt (h ▸ predSubspace_le 𝒩 N)⟩⟩
      have hsup_eq : (leftDenseSubspace 𝒩).topologicalClosure =
          (predSubspace 𝒩 ⊤).toSubmodule := by
        rw [leftDenseSubspace_def, hEq, predSubspace_def, ClosedSubmodule.toSubmodule_sSup]
        rfl
      rw [hsup_eq, hpred, ClosedSubmodule.toSubmodule_top]
    · rw [leftDenseSubspace_eq_top_of_predSubspace_ne_top h𝒩 hpred]
      exact top_le_iff.mp (Submodule.le_topologicalClosure ⊤)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact top_le_iff.mp fun x _ ↦ Subsingleton.elim x 0 ▸ Submodule.zero_mem _

/-- Every operator `T ∈ nestAlgebra 𝒩` preserves `leftDenseSubspace 𝒩`. -/
theorem map_mem_leftDenseSubspace_of_mem_nestAlgebra {T : X →L[𝕜] X} (hT : T ∈ nestAlgebra 𝒩)
    {x : X} (hx : x ∈ leftDenseSubspace 𝒩) : T x ∈ leftDenseSubspace 𝒩 := by
  rw [leftDenseSubspace_def] at hx ⊢
  refine Submodule.iSup_induction
    (motive := fun z ↦ T z ∈ ⨆ N ∈ {N ∈ 𝒩 | predSubspace 𝒩 N ≠ ⊤}, N.toSubmodule)
    _ hx (fun N y hy ↦ ?_) (by rw [map_zero]; exact zero_mem _)
    (fun _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
  by_cases hNS : N ∈ {N ∈ 𝒩 | predSubspace 𝒩 N ≠ ⊤}
  · rw [iSup_pos hNS] at hy
    exact Submodule.mem_iSup_of_mem N (Submodule.mem_iSup_of_mem hNS (hT N hNS.1 y hy))
  · rw [iSup_neg hNS, Submodule.mem_bot] at hy
    rw [hy, map_zero]
    exact zero_mem _

/-- The subspace `𝒟₂(𝒩) = ⨆ {dualAnnihilator (predSubspace 𝒩 N) | N ∈ 𝒩, N ≠ ⊥}` in
`StrongDual 𝕜 X`. -/
noncomputable def rightAnnihilatorSubspace (𝒩 : Set (ClosedSubmodule 𝕜 X)) :
    Submodule 𝕜 (StrongDual 𝕜 X) :=
  ⨆ N ∈ {N ∈ 𝒩 | N ≠ ⊥}, (dualAnnihilator (predSubspace 𝒩 N)).toSubmodule

lemma rightAnnihilatorSubspace_def (𝒩 : Set (ClosedSubmodule 𝕜 X)) :
    rightAnnihilatorSubspace 𝒩 =
      ⨆ N ∈ {N ∈ 𝒩 | N ≠ ⊥}, (dualAnnihilator (predSubspace 𝒩 N)).toSubmodule := by
  unfold rightAnnihilatorSubspace
  rfl

lemma mem_rightAnnihilatorSubspace_of_mem {N : ClosedSubmodule 𝕜 X} (hN : N ∈ 𝒩) (hN0 : N ≠ ⊥)
    {f : StrongDual 𝕜 X} (hf : f ∈ dualAnnihilator (predSubspace 𝒩 N)) :
    f ∈ rightAnnihilatorSubspace 𝒩 := by
  rw [rightAnnihilatorSubspace_def]
  exact Submodule.mem_iSup_of_mem N (Submodule.mem_iSup_of_mem ⟨hN, hN0⟩ hf)

/-- If `succSubspace 𝒩 ⊥ ≠ ⊥`, then `rightAnnihilatorSubspace 𝒩 = ⊤`. -/
theorem rightAnnihilatorSubspace_eq_top_of_succSubspace_ne_bot (h𝒩 : IsNest 𝒩)
    (hsucc : succSubspace 𝒩 ⊥ ≠ ⊥) : rightAnnihilatorSubspace 𝒩 = ⊤ := by
  refine top_le_iff.mp fun f _ ↦ ?_
  have hpred_eq : predSubspace 𝒩 (succSubspace 𝒩 ⊥) = ⊥ := by
    refine le_bot_iff.mp (sSup_le fun K ⟨hK, hKlt⟩ ↦ ?_)
    exact h𝒩.le_of_lt_succSubspace h𝒩.bot_mem hK hKlt
  refine mem_rightAnnihilatorSubspace_of_mem (h𝒩.succSubspace_mem ⊥) hsucc ?_
  rw [hpred_eq, dualAnnihilator_bot]
  trivial

/-- Characterization of membership in `rightAnnihilatorSubspace 𝒩` on a nontrivial space. -/
theorem mem_rightAnnihilatorSubspace_iff [Nontrivial X] (h𝒩 : IsNest 𝒩) {f : StrongDual 𝕜 X} :
    f ∈ rightAnnihilatorSubspace 𝒩 ↔
      ∃ N ∈ 𝒩, N ≠ ⊥ ∧ f ∈ dualAnnihilator (predSubspace 𝒩 N) := by
  refine ⟨fun hf ↦ ?_, fun ⟨N, hN, hN0, hf⟩ ↦ mem_rightAnnihilatorSubspace_of_mem hN hN0 hf⟩
  rw [rightAnnihilatorSubspace_def] at hf
  have htop_ne_bot : (⊤ : ClosedSubmodule 𝕜 X) ≠ ⊥ := bot_lt_top_of_nontrivial.ne'
  refine Submodule.iSup_induction
    (motive := fun g ↦ ∃ N ∈ 𝒩, N ≠ ⊥ ∧ g ∈ dualAnnihilator (predSubspace 𝒩 N))
    _ hf (fun N g hg ↦ ?_)
    ⟨⊤, h𝒩.top_mem, htop_ne_bot, zero_mem _⟩ ?_
  · by_cases hNS : N ∈ {N ∈ 𝒩 | N ≠ ⊥}
    · rw [iSup_pos hNS] at hg
      exact ⟨N, hNS.1, hNS.2, hg⟩
    · rw [iSup_neg hNS, Submodule.mem_bot] at hg
      exact ⟨⊤, h𝒩.top_mem, htop_ne_bot, hg ▸ zero_mem _⟩
  · rintro _ _ ⟨M, hM, hM0, hfM⟩ ⟨N, hN, hN0, hgN⟩
    have hpred_mono : ∀ {A B : ClosedSubmodule 𝕜 X}, A ≤ B →
        predSubspace 𝒩 A ≤ predSubspace 𝒩 B := fun hAB ↦
      sSup_le fun K ⟨hK, hKA⟩ ↦ le_predSubspace_of_lt hK (lt_of_lt_of_le hKA hAB)
    rcases h𝒩.total hM hN with hMN | hNM
    · exact ⟨M, hM, hM0, add_mem hfM (dualAnnihilator_anti (hpred_mono hMN) hgN)⟩
    · exact ⟨N, hN, hN0, add_mem (dualAnnihilator_anti (hpred_mono hNM) hfM) hgN⟩

/-- Every adjoint `precomp 𝕜 T` of `T ∈ nestAlgebra 𝒩` preserves `rightAnnihilatorSubspace 𝒩`. -/
theorem precomp_mem_rightAnnihilatorSubspace_of_mem_nestAlgebra (h𝒩 : IsNest 𝒩)
    {T : X →L[𝕜] X} (hT : T ∈ nestAlgebra 𝒩) {f : StrongDual 𝕜 X}
    (hf : f ∈ rightAnnihilatorSubspace 𝒩) :
    (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) f ∈
      rightAnnihilatorSubspace 𝒩 := by
  rw [rightAnnihilatorSubspace_def] at hf ⊢
  refine Submodule.iSup_induction
    (motive := fun g : StrongDual 𝕜 X ↦
      (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) g ∈
        ⨆ N ∈ {N ∈ 𝒩 | N ≠ ⊥}, (dualAnnihilator (predSubspace 𝒩 N)).toSubmodule)
    _ hf (fun N g hg ↦ ?_) (by simp)
    (fun _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
  by_cases hNS : N ∈ {N ∈ 𝒩 | N ≠ ⊥}
  · rw [iSup_pos hNS] at hg
    have hg' : g ∈ dualAnnihilator (predSubspace 𝒩 N) :=
      (ClosedSubmodule.mem_toSubmodule_iff g _).mp hg
    exact Submodule.mem_iSup_of_mem N (Submodule.mem_iSup_of_mem hNS
      ((ClosedSubmodule.mem_toSubmodule_iff _ _).mpr
        (precomp_mem_dualAnnihilator_of_mem_nestAlgebra hT (h𝒩.predSubspace_mem N) hg')))
  · rw [iSup_neg hNS, Submodule.mem_bot] at hg
    rw [hg, map_zero]
    exact zero_mem _

end CanonicalSubspaces

/-! ### Concrete Finite-Dimensional Banach Nest Witness -/

section ConcreteWitness

/-- The 1-dimensional coordinate subspace `span {e₀}` in `Fin 2 → 𝕜`. -/
noncomputable def fin2Span0 (𝕜 : Type*) [RCLike 𝕜] : ClosedSubmodule 𝕜 (Fin 2 → 𝕜) where
  toSubmodule := Submodule.span 𝕜 {![1, 0]}
  isClosed' := Submodule.isClosed_of_finiteDimensional _

/-- The canonical coordinate flag nest `{⊥, span {e₀}, ⊤}` on `Fin 2 → 𝕜`. -/
noncomputable def fin2Chain (𝕜 : Type*) [RCLike 𝕜] :
    Set (ClosedSubmodule 𝕜 (Fin 2 → 𝕜)) :=
  {⊥, fin2Span0 𝕜, ⊤}

/-- The coordinate flag `{⊥, span {e₀}, ⊤}` on `Fin 2 → 𝕜` is a nontrivial nest. -/
theorem isNest_fin2Chain (𝕜 : Type*) [RCLike 𝕜] : IsNest (fin2Chain 𝕜) := by
  refine ⟨by simp [fin2Chain], by simp [fin2Chain], fun S hS ↦ ?_, fun S hS ↦ ?_,
    fun P hP Q hQ _ ↦ ?_⟩
  · by_cases htop : (⊤ : ClosedSubmodule 𝕜 (Fin 2 → 𝕜)) ∈ S
    · exact Or.inr (Or.inr (top_le_iff.mp (le_sSup htop)))
    · by_cases hmid : fin2Span0 𝕜 ∈ S
      · have hle : sSup S ≤ fin2Span0 𝕜 := sSup_le fun K hK ↦ by
          rcases hS hK with rfl | rfl | rfl
          · exact bot_le
          · exact le_rfl
          · exact absurd hK htop
        exact Or.inr (Or.inl (le_antisymm hle (le_sSup hmid)))
      · have hle : sSup S ≤ ⊥ := sSup_le fun K hK ↦ by
          rcases hS hK with rfl | rfl | rfl
          · exact le_rfl
          · exact absurd hK hmid
          · exact absurd hK htop
        exact Or.inl (le_bot_iff.mp hle)
  · by_cases hbot : (⊥ : ClosedSubmodule 𝕜 (Fin 2 → 𝕜)) ∈ S
    · exact Or.inl (le_bot_iff.mp (sInf_le hbot))
    · by_cases hmid : fin2Span0 𝕜 ∈ S
      · have hle : fin2Span0 𝕜 ≤ sInf S := le_sInf fun K hK ↦ by
          rcases hS hK with rfl | rfl | rfl
          · exact absurd hK hbot
          · exact le_rfl
          · exact le_top
        exact Or.inr (Or.inl (le_antisymm (sInf_le hmid) hle))
      · have hle : ⊤ ≤ sInf S := le_sInf fun K hK ↦ by
          rcases hS hK with rfl | rfl | rfl
          · exact absurd hK hbot
          · exact absurd hK hmid
          · exact le_rfl
        exact Or.inr (Or.inr (top_le_iff.mp hle))
  · rcases hP with rfl | rfl | rfl <;> rcases hQ with rfl | rfl | rfl <;> simp

/-- Strictly upper-triangular rank-one operator `e₀ ⊗ e₁*` lies in `nestAlgebra (fin2Chain 𝕜)`.
-/
theorem smulRight_mem_nestAlgebra_fin2Chain (𝕜 : Type*) [RCLike 𝕜] :
    let e₀ : Fin 2 → 𝕜 := ![1, 0]
    let f₁ : StrongDual 𝕜 (Fin 2 → 𝕜) := ContinuousLinearMap.proj 1
    f₁.smulRight e₀ ∈ nestAlgebra (fin2Chain 𝕜) := by
  intro e₀ f₁
  refine (smulRight_mem_nestAlgebra_iff (isNest_fin2Chain 𝕜) e₀ f₁).mpr ?_
  refine ⟨fin2Span0 𝕜, by simp [fin2Chain], Submodule.subset_span (Set.mem_singleton _), ?_⟩
  have hpred : predSubspace (fin2Chain 𝕜) (fin2Span0 𝕜) = ⊥ := by
    refine le_bot_iff.mp (sSup_le fun K ⟨hK, hKlt⟩ ↦ ?_)
    rcases hK with rfl | rfl | rfl
    · exact le_rfl
    · exact absurd hKlt (lt_irrefl _)
    · exact absurd hKlt (not_lt_of_ge le_top)
  rw [hpred, dualAnnihilator_bot]
  trivial

/-- Strictly lower-triangular rank-one operator `e₁ ⊗ e₀*` does NOT lie in
`nestAlgebra (fin2Chain 𝕜)`. -/
theorem smulRight_not_mem_nestAlgebra_fin2Chain (𝕜 : Type*) [RCLike 𝕜] :
    let e₁ : Fin 2 → 𝕜 := ![0, 1]
    let f₀ : StrongDual 𝕜 (Fin 2 → 𝕜) := ContinuousLinearMap.proj 0
    f₀.smulRight e₁ ∉ nestAlgebra (fin2Chain 𝕜) := by
  intro e₁ f₀ hmem
  have he0 : (![1, 0] : Fin 2 → 𝕜) ∈ fin2Span0 𝕜 :=
    Submodule.subset_span (Set.mem_singleton _)
  have happ := hmem (fin2Span0 𝕜) (by simp [fin2Chain]) ![1, 0] he0
  simp only [smulRight_apply, fin2Span0, ClosedSubmodule.mem_mk,
    Submodule.mem_span_singleton] at happ
  obtain ⟨c, hc⟩ := happ
  have h0 : c = 0 := by
    have h0' := congrArg (fun v : Fin 2 → 𝕜 ↦ v 0) hc
    simpa [f₀, e₁] using h0'
  have h1 : False := by
    have h1' := congrArg (fun v : Fin 2 → 𝕜 ↦ v 1) hc
    simp [f₀, e₁, h0] at h1'
  exact h1

end ConcreteWitness

end BanachNest
