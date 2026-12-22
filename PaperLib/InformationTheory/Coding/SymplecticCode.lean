/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.SymplecticCode.Basic
public import PaperLib.FieldTheory.Finite.QuadraticInvolution
public import PaperLib.InformationTheory.ConstacyclicQMDS.GaloisDescent
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

/-!
# Minimum Symplectic Distances and Normal-Basis Hermitian-to-Symplectic Reduction

This module builds on `PaperLib.InformationTheory.Coding.SymplecticCode.Basic`,
`PaperLib.FieldTheory.Finite.QuadraticInvolution`, and
`PaperLib.InformationTheory.ConstacyclicQMDS.GaloisDescent` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) to provide:

1. Extended-natural minimum Hamming and symplectic distances `PaperLib.Set.enatHammingMinDist` and
   `PaperLib.Set.enatSymplecticMinDist` (with `⊥ ↦ ⊤`) and guarded natural minimum symplectic
   distance `PaperLib.Set.symplecticMinDist`.
2. Phase-space `(ι → R) × (ι → R)` symplectic pairing `PaperLib.QuantumInformation.symplecticForm`
   (bridged to `PaperLib.Coding.symplecticForm`), orthogonal complement
   `PaperLib.QuantumInformation.symplecticDual`, support
   `PaperLib.QuantumInformation.symplecticSupp`, and weight
   `PaperLib.QuantumInformation.symplecticWeight` (bridged to
   `PaperLib.Coding.symplecticWeight`).
3. Normal-basis existence in arbitrary characteristic
   (`PaperLib.QuantumInformation.exists_normal_basis_quadraticInvolution`), the explicit
   Cramer-rule `F`-linear isomorphism `PaperLib.QuantumInformation.normalCoordEquiv` and
   coordinatewise equivalence `PaperLib.QuantumInformation.normalWordEquiv`, weight preservation
   `PaperLib.QuantumInformation.hammingNorm_normalWordEquiv`, and the Hermitian-to-symplectic
   duality theorem `PaperLib.QuantumInformation.symplecticDual_symplecticCodePullback`.

## Main definitions

* `PaperLib.Set.enatHammingMinDist`, `PaperLib.Set.symplecticMinDist`,
  `PaperLib.Set.enatSymplecticMinDist`.
* `PaperLib.QuantumInformation.symplecticForm`, `PaperLib.QuantumInformation.symplecticDual`,
  `PaperLib.QuantumInformation.symplecticSupp`, `PaperLib.QuantumInformation.symplecticWeight`.
* `PaperLib.QuantumInformation.normalCoordEquiv`, `PaperLib.QuantumInformation.normalWordEquiv`,
  `PaperLib.QuantumInformation.symplecticCodePullback`.

## Main results

* `PaperLib.Set.enatHammingMinDist_eq_coe`, `PaperLib.Set.enatSymplecticMinDist_eq_coe`,
  `PaperLib.Set.symplecticMinDist_blockReindex`.
* `PaperLib.QuantumInformation.symplecticForm_eq_coding`,
  `PaperLib.QuantumInformation.symplecticWeight_eq_coding`,
  `PaperLib.QuantumInformation.exists_normal_basis_quadraticInvolution`,
  `PaperLib.QuantumInformation.hammingNorm_normalWordEquiv`,
  `PaperLib.QuantumInformation.hermitianInner_sub_map_eq_symplecticForm`,
  `PaperLib.QuantumInformation.symplecticDual_symplecticCodePullback`,
  `PaperLib.QuantumInformation.symplecticCodePullback_le_symplecticDual`.

## References

* A. R. Calderbank, E. M. Rains, P. W. Shor, and N. J. A. Sloane, *Quantum Error Correction and
  Orthogonal Geometry*, Phys. Rev. Lett. **78** (1997), 405–408, `doi:10.1103/physrevlett.78.405`.
* A. Ashikhmin and E. Knill, *Nonbinary quantum stabilizer codes*, IEEE Trans. Inform. Theory
  **47** (2001), 3065–3072, `doi:10.1109/18.959288`.
* A. Ketkar, A. Klappenecker, S. Kumar, and P. K. Sarvepalli, *Nonbinary Stabilizer Codes Over
  Finite Fields*, IEEE Trans. Inform. Theory **52** (2006), 4892–4914,
  `doi:10.1109/tit.2006.883612`.
* R. Lidl and H. Niederreiter, *Finite Fields*, Cambridge University Press, 1996,
  `doi:10.1017/cbo9780511525926`.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University Press,
  Cambridge, 2003, ISBN 978-0-521-78280-7.
* Chaofeng Guan, Ruihu Li, Jingjie Lv, Zhi Ma, *Symplectic Self-Orthogonal Quasi-Cyclic Codes*,
  arXiv:2212.14225 (2022) (source licensed under CC BY 4.0).

## Tags

coding theory, symplectic code, minimum symplectic distance, normal basis, stabilizer reduction
-/

public section

open Finset Matrix Module

/-! ### Extended-natural (`WithTop ℕ`) and guarded `ℕ` minimum distances -/

namespace PaperLib.Set

open TauCeti

section EnatMinDist

variable {ι κ : Type*} {β : ι → Type*} {γ : κ → Type*}

/-- The extended-natural minimum Hamming distance of `C : _root_.Set (∀ i, β i)`, taking `⊥ ↦ ⊤`
(or any `Subsingleton` code to `⊤`). -/
@[expose] noncomputable def enatHammingMinDist [Fintype ι] [∀ i, DecidableEq (β i)]
    (C : _root_.Set (∀ i, β i)) : WithTop ℕ :=
  sInf {d : WithTop ℕ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ (hammingDist x y : WithTop ℕ) = d}

theorem enatHammingMinDist_def [Fintype ι] [∀ i, DecidableEq (β i)]
    (C : _root_.Set (∀ i, β i)) :
    enatHammingMinDist C =
      sInf {d : WithTop ℕ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ (hammingDist x y : WithTop ℕ) = d} := by rfl

theorem enatHammingMinDist_eq_top_of_subsingleton [Fintype ι] [∀ i, DecidableEq (β i)]
    {C : _root_.Set (∀ i, β i)} (hC : C.Subsingleton) : enatHammingMinDist C = ⊤ := by
  rw [enatHammingMinDist_def]
  have hempty : {d : WithTop ℕ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ (hammingDist x y : WithTop ℕ) = d} =
      ∅ := _root_.Set.eq_empty_of_forall_notMem fun _ ⟨_, hx, _, hy, hxy, _⟩ ↦ hxy (hC hx hy)
  rw [hempty, sInf_empty]

@[simp]
theorem enatHammingMinDist_empty [Fintype ι] [∀ i, DecidableEq (β i)] :
    enatHammingMinDist (∅ : _root_.Set (∀ i, β i)) = ⊤ :=
  enatHammingMinDist_eq_top_of_subsingleton _root_.Set.subsingleton_empty

@[simp]
theorem enatHammingMinDist_singleton [Fintype ι] [∀ i, DecidableEq (β i)]
    (x : ∀ i, β i) : enatHammingMinDist ({x} : _root_.Set (∀ i, β i)) = ⊤ :=
  enatHammingMinDist_eq_top_of_subsingleton _root_.Set.subsingleton_singleton

theorem enatHammingMinDist_le [Fintype ι] [∀ i, DecidableEq (β i)]
    {C : _root_.Set (∀ i, β i)} {x y : ∀ i, β i} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    enatHammingMinDist C ≤ (hammingDist x y : WithTop ℕ) :=
  sInf_le ⟨x, hx, y, hy, hxy, rfl⟩

/-- On any nontrivial code, `enatHammingMinDist C` agrees with `(hammingMinDist C : WithTop ℕ)`. -/
theorem enatHammingMinDist_eq_coe [Fintype ι] [∀ i, DecidableEq (β i)]
    {C : _root_.Set (∀ i, β i)} (hC : C.Nontrivial) :
    enatHammingMinDist C = (_root_.Set.hammingMinDist C : WithTop ℕ) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hx, y, hy, hxy, hdist⟩ := _root_.Set.exists_hammingDist_eq_hammingMinDist hC
    exact hdist ▸ enatHammingMinDist_le hx hy hxy
  · refine le_sInf ?_
    rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
    exact Nat.cast_le.mpr (_root_.Set.hammingMinDist_le hx hy hxy)

@[simp]
theorem enatHammingMinDist_eq_top_iff [Fintype ι] [∀ i, DecidableEq (β i)]
    {C : _root_.Set (∀ i, β i)} : enatHammingMinDist C = ⊤ ↔ C.Subsingleton := by
  refine ⟨fun h ↦ by_contra fun hnt ↦ ?_, enatHammingMinDist_eq_top_of_subsingleton⟩
  have hne : C.Nontrivial := _root_.Set.not_subsingleton_iff.mp hnt
  rw [enatHammingMinDist_eq_coe hne] at h
  exact WithTop.coe_ne_top h

theorem enatHammingMinDist_mono [Fintype ι] [∀ i, DecidableEq (β i)]
    {C D : _root_.Set (∀ i, β i)} (hCD : C ⊆ D) :
    enatHammingMinDist D ≤ enatHammingMinDist C := by
  refine sInf_le_sInf fun d ⟨x, hx, y, hy, hxy, hd⟩ ↦ ⟨x, hCD hx, y, hCD hy, hxy, hd⟩

theorem enatHammingMinDist_image [Fintype ι] [∀ i, DecidableEq (β i)]
    [Fintype κ] [∀ i, DecidableEq (γ i)] {C : _root_.Set (∀ i, β i)}
    (f : (∀ i, β i) → (∀ i, γ i))
    (hf : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → hammingDist (f x) (f y) = hammingDist x y) :
    enatHammingMinDist (f '' C) = enatHammingMinDist C := by
  simp only [enatHammingMinDist_def]
  congr 1
  ext d
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy, hd⟩
    have hne : x ≠ y := fun h ↦ hxy (congrArg f h)
    exact ⟨x, hx, y, hy, hne, by rw [← hf x hx y hy hne]; exact hd⟩
  · rintro ⟨x, hx, y, hy, hxy, hd⟩
    refine ⟨f x, _root_.Set.mem_image_of_mem f hx, f y, _root_.Set.mem_image_of_mem f hy,
      fun heq ↦ hxy ?_, by rw [hf x hx y hy hxy]; exact hd⟩
    rw [← hammingDist_eq_zero, ← hf x hx y hy hxy, heq, hammingDist_self]

theorem enatHammingMinDist_eq_sInf_hammingNorm {A : ι → Type*} [Fintype ι]
    [∀ i, DecidableEq (A i)] [∀ i, AddGroup (A i)] (E : AddSubgroup (∀ i, A i)) :
    enatHammingMinDist (E : _root_.Set (∀ i, A i)) =
      sInf {d : WithTop ℕ | ∃ x ∈ E, x ≠ 0 ∧ (hammingNorm x : WithTop ℕ) = d} := by
  rw [enatHammingMinDist_def]
  congr 1
  ext d
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨-x + y, E.add_mem (E.neg_mem hx) hy, fun h ↦ hxy (neg_add_eq_zero.mp h),
      congrArg Nat.cast (hammingDist_eq_hammingNorm x y).symm⟩
  · rintro ⟨x, hx, hx0, rfl⟩
    exact ⟨0, E.zero_mem, x, hx, hx0.symm,
      congrArg Nat.cast (congrFun hammingDist_zero_left x)⟩

theorem le_enatHammingMinDist_iff_hammingNorm {A : ι → Type*} [Fintype ι]
    [∀ i, DecidableEq (A i)] [∀ i, AddGroup (A i)] (E : AddSubgroup (∀ i, A i))
    {d : WithTop ℕ} :
    d ≤ enatHammingMinDist (E : _root_.Set (∀ i, A i)) ↔
      ∀ x ∈ E, x ≠ 0 → d ≤ (hammingNorm x : WithTop ℕ) := by
  rw [enatHammingMinDist_eq_sInf_hammingNorm, le_sInf_iff]
  exact ⟨fun h x hx hx0 ↦ h _ ⟨x, hx, hx0, rfl⟩,
    fun h _ ⟨x, hx, hx0, hd⟩ ↦ hd ▸ h x hx hx0⟩

end EnatMinDist

section SymplecticMinDist

variable {β ι κ : Type*} [Fintype ι]

/-- The natural minimum symplectic distance of `C : _root_.Set (ι ⊕ ι → β)` (`0` if
`C.Subsingleton`), factored onto `TauCeti.symplecticMinDist`. -/
@[expose] noncomputable def symplecticMinDist [DecidableEq β] (C : _root_.Set (ι ⊕ ι → β)) : ℕ :=
  TauCeti.symplecticMinDist ((fun x : ι ⊕ ι → β ↦ (x ∘ Sum.inl, x ∘ Sum.inr)) '' C)

theorem symplecticMinDist_def [DecidableEq β] (C : _root_.Set (ι ⊕ ι → β)) :
    symplecticMinDist C =
      sInf {d | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ PaperLib.Coding.symplecticDist x y = d} := by
  let φ : (ι ⊕ ι → β) → (ι → β × β) := fun x i ↦ (x (.inl i), x (.inr i))
  have hφ_inj : Function.Injective φ := fun x y h ↦ funext fun s ↦ by
    cases s with
    | inl i => exact congrArg Prod.fst (congrFun h i)
    | inr i => exact congrArg Prod.snd (congrFun h i)
  have hφ_dist (x y : ι ⊕ ι → β) :
      hammingDist (φ x) (φ y) = PaperLib.Coding.symplecticDist x y := by
    rw [hammingDist, PaperLib.Coding.symplecticDist_def]
    congr 1; ext i; by_cases hx : x (.inl i) = y (.inl i) <;> simp [φ, Prod.ext_iff, hx]
  rw [symplecticMinDist, TauCeti.symplecticMinDist_def, _root_.Set.image_image]
  change (φ '' C).hammingMinDist = _
  rw [_root_.Set.hammingMinDist_def]
  congr 1
  ext d
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy, rfl⟩
    exact ⟨x, hx, y, hy, fun h ↦ hxy (congrArg φ h), (hφ_dist x y).symm⟩
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨φ x, ⟨x, hx, rfl⟩, φ y, ⟨y, hy, rfl⟩, fun h ↦ hxy (hφ_inj h), hφ_dist x y⟩

/-- The extended-natural minimum symplectic distance of `C : _root_.Set (ι ⊕ ι → β)` (`⊤` if
`C.Subsingleton`). -/
@[expose] noncomputable def enatSymplecticMinDist [DecidableEq β]
    (C : _root_.Set (ι ⊕ ι → β)) : WithTop ℕ :=
  sInf {d : WithTop ℕ |
    ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ (PaperLib.Coding.symplecticDist x y : WithTop ℕ) = d}

theorem enatSymplecticMinDist_def [DecidableEq β] (C : _root_.Set (ι ⊕ ι → β)) :
    enatSymplecticMinDist C =
      sInf {d : WithTop ℕ |
        ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ (PaperLib.Coding.symplecticDist x y : WithTop ℕ) = d} := by rfl

theorem symplecticMinDist_eq_zero_of_subsingleton [DecidableEq β]
    {C : _root_.Set (ι ⊕ ι → β)} (hC : C.Subsingleton) : symplecticMinDist C = 0 := by
  rw [symplecticMinDist_def]
  exact Nat.sInf_eq_zero.2 <| .inr <| _root_.Set.eq_empty_of_forall_notMem
    fun _ ⟨_, hx, _, hy, hxy, _⟩ ↦ hxy (hC hx hy)

theorem enatSymplecticMinDist_eq_top_of_subsingleton [DecidableEq β]
    {C : _root_.Set (ι ⊕ ι → β)} (hC : C.Subsingleton) : enatSymplecticMinDist C = ⊤ := by
  rw [enatSymplecticMinDist_def]
  have hempty : {d : WithTop ℕ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧
      (PaperLib.Coding.symplecticDist x y : WithTop ℕ) = d} = ∅ :=
    _root_.Set.eq_empty_of_forall_notMem fun _ ⟨_, hx, _, hy, hxy, _⟩ ↦ hxy (hC hx hy)
  rw [hempty, sInf_empty]

@[simp]
theorem symplecticMinDist_empty [DecidableEq β] :
    symplecticMinDist (∅ : _root_.Set (ι ⊕ ι → β)) = 0 :=
  symplecticMinDist_eq_zero_of_subsingleton _root_.Set.subsingleton_empty

@[simp]
theorem symplecticMinDist_singleton [DecidableEq β] (x : ι ⊕ ι → β) :
    symplecticMinDist ({x} : _root_.Set (ι ⊕ ι → β)) = 0 :=
  symplecticMinDist_eq_zero_of_subsingleton _root_.Set.subsingleton_singleton

@[simp]
theorem enatSymplecticMinDist_empty [DecidableEq β] :
    enatSymplecticMinDist (∅ : _root_.Set (ι ⊕ ι → β)) = ⊤ :=
  enatSymplecticMinDist_eq_top_of_subsingleton _root_.Set.subsingleton_empty

@[simp]
theorem enatSymplecticMinDist_singleton [DecidableEq β] (x : ι ⊕ ι → β) :
    enatSymplecticMinDist ({x} : _root_.Set (ι ⊕ ι → β)) = ⊤ :=
  enatSymplecticMinDist_eq_top_of_subsingleton _root_.Set.subsingleton_singleton

theorem symplecticMinDist_le [DecidableEq β] {C : _root_.Set (ι ⊕ ι → β)} {x y : ι ⊕ ι → β}
    (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    symplecticMinDist C ≤ PaperLib.Coding.symplecticDist x y := by
  rw [symplecticMinDist_def]
  exact Nat.sInf_le ⟨x, hx, y, hy, hxy, rfl⟩

theorem enatSymplecticMinDist_le [DecidableEq β] {C : _root_.Set (ι ⊕ ι → β)}
    {x y : ι ⊕ ι → β} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    enatSymplecticMinDist C ≤ (PaperLib.Coding.symplecticDist x y : WithTop ℕ) :=
  sInf_le ⟨x, hx, y, hy, hxy, rfl⟩

theorem exists_symplecticDist_eq_symplecticMinDist [DecidableEq β] {C : _root_.Set (ι ⊕ ι → β)}
    (hC : C.Nontrivial) :
    ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧
      PaperLib.Coding.symplecticDist x y = symplecticMinDist C := by
  rw [symplecticMinDist_def]
  obtain ⟨x, hx, y, hy, hxy⟩ := hC
  have hne : {d | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ PaperLib.Coding.symplecticDist x y = d}.Nonempty :=
    ⟨PaperLib.Coding.symplecticDist x y, ⟨x, hx, y, hy, hxy, rfl⟩⟩
  exact Nat.sInf_mem hne

theorem le_symplecticMinDist_iff [DecidableEq β] {C : _root_.Set (ι ⊕ ι → β)}
    (hC : C.Nontrivial) {d : ℕ} :
    d ≤ symplecticMinDist C ↔
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ PaperLib.Coding.symplecticDist x y := by
  refine ⟨fun hd x hx y hy hxy ↦ hd.trans (symplecticMinDist_le hx hy hxy), fun hd ↦ ?_⟩
  obtain ⟨x, hx, y, hy, hxy, hdist⟩ := exists_symplecticDist_eq_symplecticMinDist hC
  exact hdist ▸ hd x hx y hy hxy

theorem enatSymplecticMinDist_eq_coe [DecidableEq β] {C : _root_.Set (ι ⊕ ι → β)}
    (hC : C.Nontrivial) :
    enatSymplecticMinDist C = (symplecticMinDist C : WithTop ℕ) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hx, y, hy, hxy, hdist⟩ := exists_symplecticDist_eq_symplecticMinDist hC
    exact hdist ▸ enatSymplecticMinDist_le hx hy hxy
  · refine le_sInf ?_
    rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
    exact Nat.cast_le.mpr (symplecticMinDist_le hx hy hxy)

@[simp]
theorem symplecticMinDist_pos_iff [DecidableEq β] {C : _root_.Set (ι ⊕ ι → β)} :
    0 < symplecticMinDist C ↔ C.Nontrivial :=
  ⟨fun h ↦ _root_.Set.not_subsingleton_iff.1
      fun hC ↦ h.ne' (symplecticMinDist_eq_zero_of_subsingleton hC),
    fun hC ↦ (le_symplecticMinDist_iff hC).2
      fun _ _ _ _ hxy ↦ PaperLib.Coding.symplecticDist_pos.2 hxy⟩

@[simp]
theorem enatSymplecticMinDist_eq_top_iff [DecidableEq β] {C : _root_.Set (ι ⊕ ι → β)} :
    enatSymplecticMinDist C = ⊤ ↔ C.Subsingleton := by
  refine ⟨fun h ↦ by_contra fun hnt ↦ ?_, enatSymplecticMinDist_eq_top_of_subsingleton⟩
  rw [enatSymplecticMinDist_eq_coe (_root_.Set.not_subsingleton_iff.mp hnt)] at h
  exact WithTop.coe_ne_top h

theorem symplecticMinDist_le_card [DecidableEq β] (C : _root_.Set (ι ⊕ ι → β)) :
    symplecticMinDist C ≤ Fintype.card ι := by
  rcases C.subsingleton_or_nontrivial with hC | ⟨x, hx, y, hy, hxy⟩
  · exact (symplecticMinDist_eq_zero_of_subsingleton hC).trans_le (Nat.zero_le _)
  · exact (symplecticMinDist_le hx hy hxy).trans (PaperLib.Coding.symplecticDist_le_card x y)

theorem enatSymplecticMinDist_mono [DecidableEq β] {C D : _root_.Set (ι ⊕ ι → β)}
    (hCD : C ⊆ D) : enatSymplecticMinDist D ≤ enatSymplecticMinDist C :=
  sInf_le_sInf fun _ ⟨x, hx, y, hy, hxy, hd⟩ ↦ ⟨x, hCD hx, y, hCD hy, hxy, hd⟩

theorem symplecticMinDist_le_symplecticWeight [Zero β] [DecidableEq β]
    {C : _root_.Set (ι ⊕ ι → β)} (h0 : 0 ∈ C) {x : ι ⊕ ι → β} (hx : x ∈ C) (hx0 : x ≠ 0) :
    symplecticMinDist C ≤ PaperLib.Coding.symplecticWeight x := by
  simpa only [PaperLib.Coding.symplecticDist_zero_left] using symplecticMinDist_le h0 hx hx0.symm

theorem symplecticMinDist_eq_sInf_symplecticWeight {A : Type*} [AddCommGroup A] [DecidableEq A]
    (E : AddSubgroup (ι ⊕ ι → A)) :
    symplecticMinDist (E : _root_.Set (ι ⊕ ι → A)) =
      sInf {d | ∃ x ∈ E, x ≠ 0 ∧ PaperLib.Coding.symplecticWeight x = d} := by
  rw [symplecticMinDist_def]
  congr 1
  ext d
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨x - y, E.sub_mem hx hy, sub_ne_zero.mpr hxy,
      (PaperLib.Coding.symplecticDist_eq_symplecticWeight_sub x y).symm⟩
  · rintro ⟨x, hx, hx0, rfl⟩
    exact ⟨0, E.zero_mem, x, hx, hx0.symm, PaperLib.Coding.symplecticDist_zero_left x⟩

theorem enatSymplecticMinDist_eq_sInf_symplecticWeight {A : Type*} [AddCommGroup A]
    [DecidableEq A] (E : AddSubgroup (ι ⊕ ι → A)) :
    enatSymplecticMinDist (E : _root_.Set (ι ⊕ ι → A)) =
      sInf {d : WithTop ℕ |
        ∃ x ∈ E, x ≠ 0 ∧ (PaperLib.Coding.symplecticWeight x : WithTop ℕ) = d} := by
  rw [enatSymplecticMinDist_def]
  congr 1
  ext d
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨x - y, E.sub_mem hx hy, sub_ne_zero.mpr hxy,
      congrArg Nat.cast (PaperLib.Coding.symplecticDist_eq_symplecticWeight_sub x y).symm⟩
  · rintro ⟨x, hx, hx0, rfl⟩
    exact ⟨0, E.zero_mem, x, hx, hx0.symm,
      congrArg Nat.cast (PaperLib.Coding.symplecticDist_zero_left x)⟩

theorem exists_symplecticWeight_eq_symplecticMinDist {A : Type*} [AddCommGroup A] [DecidableEq A]
    {E : AddSubgroup (ι ⊕ ι → A)} (hE : E ≠ ⊥) :
    ∃ x ∈ E, x ≠ 0 ∧
      PaperLib.Coding.symplecticWeight x = symplecticMinDist (E : _root_.Set (ι ⊕ ι → A)) := by
  rw [symplecticMinDist_eq_sInf_symplecticWeight]
  obtain ⟨x, hx, hx0⟩ := E.bot_or_exists_ne_zero.resolve_left hE
  have hne : {d | ∃ x ∈ E, x ≠ 0 ∧ PaperLib.Coding.symplecticWeight x = d}.Nonempty :=
    ⟨PaperLib.Coding.symplecticWeight x, ⟨x, hx, hx0, rfl⟩⟩
  exact Nat.sInf_mem hne

theorem le_symplecticMinDist_iff_symplecticWeight {A : Type*} [AddCommGroup A] [DecidableEq A]
    {E : AddSubgroup (ι ⊕ ι → A)} (hE : E ≠ ⊥) {d : ℕ} :
    d ≤ symplecticMinDist (E : _root_.Set (ι ⊕ ι → A)) ↔
      ∀ x ∈ E, x ≠ 0 → d ≤ PaperLib.Coding.symplecticWeight x := by
  refine ⟨fun hd x hx hx0 ↦ hd.trans (symplecticMinDist_le_symplecticWeight E.zero_mem hx hx0),
    fun hd ↦ ?_⟩
  obtain ⟨x, hx, hx0, hdist⟩ := exists_symplecticWeight_eq_symplecticMinDist hE
  exact hdist ▸ hd x hx hx0

theorem le_enatSymplecticMinDist_iff_symplecticWeight {A : Type*} [AddCommGroup A]
    [DecidableEq A] {E : AddSubgroup (ι ⊕ ι → A)} {d : WithTop ℕ} :
    d ≤ enatSymplecticMinDist (E : _root_.Set (ι ⊕ ι → A)) ↔
      ∀ x ∈ E, x ≠ 0 → d ≤ (PaperLib.Coding.symplecticWeight x : WithTop ℕ) := by
  rw [enatSymplecticMinDist_eq_sInf_symplecticWeight, le_sInf_iff]
  exact ⟨fun h x hx hx0 ↦ h _ ⟨x, hx, hx0, rfl⟩,
    fun h _ ⟨x, hx, hx0, hd⟩ ↦ hd ▸ h x hx hx0⟩

theorem symplecticMinDist_blockReindex [Fintype κ] [DecidableEq β]
    (C : _root_.Set (ι ⊕ ι → β)) (e : κ ≃ ι) :
    symplecticMinDist ((fun x : ι ⊕ ι → β ↦ x ∘ e.sumCongr e) '' C) =
      symplecticMinDist C := by
  simp only [symplecticMinDist_def]
  congr 1; ext d; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy, rfl⟩
    have hne : x ≠ y := fun h ↦ hxy (by rw [h])
    refine ⟨x, hx, y, hy, hne, ?_⟩
    exact (Finset.card_equiv e fun i ↦ by simp).symm
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    have hne : x ∘ e.sumCongr e ≠ y ∘ e.sumCongr e := fun h ↦ hxy <| funext fun s ↦ by
      have hs := congrFun h (e.symm.sumCongr e.symm s)
      cases s <;> simpa using hs
    refine ⟨x ∘ e.sumCongr e, _root_.Set.mem_image_of_mem _ hx,
      y ∘ e.sumCongr e, _root_.Set.mem_image_of_mem _ hy, hne, ?_⟩
    exact Finset.card_equiv e fun i ↦ by simp

end SymplecticMinDist

end PaperLib.Set

/-! ### Phase-space symplectic pairing and normal-basis Hermitian reduction -/

namespace PaperLib.QuantumInformation

section SymplecticPhaseSpace

/-- Standard symplectic bilinear form `ω((x, z), (x', z')) = x ⬝ᵥ z' - z ⬝ᵥ x'` on
`(ι → R) × (ι → R)`, factored onto `TauCeti.symplecticPairing`. -/
@[expose] def symplecticForm {R ι : Type*} [Ring R] [Fintype ι]
    (u v : (ι → R) × (ι → R)) : R :=
  TauCeti.symplecticPairing u v

/-- Definitional formula `symplecticForm u v = u.1 ⬝ᵥ v.2 - u.2 ⬝ᵥ v.1`. -/
theorem symplecticForm_def {R ι : Type*} [Ring R] [Fintype ι] (u v : (ι → R) × (ι → R)) :
    symplecticForm u v = u.1 ⬝ᵥ v.2 - u.2 ⬝ᵥ v.1 :=
  rfl

/-- Exact identification of `symplecticForm` with `TauCeti.symplecticPairing`. -/
theorem symplecticForm_eq_tauCeti {R ι : Type*} [Ring R] [Fintype ι]
    (u v : (ι → R) × (ι → R)) :
    symplecticForm u v = TauCeti.symplecticPairing u v :=
  rfl

/-- Exact identification of `symplecticForm` with `PaperLib.Coding.symplecticForm`. -/
theorem symplecticForm_eq_coding {R ι : Type*} [Ring R] [Fintype ι]
    (u v : (ι → R) × (ι → R)) :
    symplecticForm u v =
      PaperLib.Coding.symplecticForm (Sum.elim u.1 u.2) (Sum.elim v.1 v.2) :=
  rfl

/-- Left additivity of `symplecticForm`. -/
theorem symplecticForm_add_left {R ι : Type*} [Ring R] [Fintype ι]
    (u₁ u₂ v : (ι → R) × (ι → R)) :
    symplecticForm (u₁ + u₂) v = symplecticForm u₁ v + symplecticForm u₂ v := by
  simp only [symplecticForm_def, Prod.fst_add, Prod.snd_add, add_dotProduct, add_sub_add_comm]

/-- Right additivity of `symplecticForm`. -/
theorem symplecticForm_add_right {R ι : Type*} [Ring R] [Fintype ι]
    (u v₁ v₂ : (ι → R) × (ι → R)) :
    symplecticForm u (v₁ + v₂) = symplecticForm u v₁ + symplecticForm u v₂ := by
  simp only [symplecticForm_def, Prod.fst_add, Prod.snd_add, dotProduct_add, add_sub_add_comm]

/-- Left scalar linearity of `symplecticForm`. -/
theorem symplecticForm_smul_left {R ι : Type*} [CommRing R] [Fintype ι] (c : R)
    (u v : (ι → R) × (ι → R)) :
    symplecticForm (c • u) v = c * symplecticForm u v := by
  change TauCeti.symplecticForm (c • u) v = c * TauCeti.symplecticForm u v
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- Right scalar linearity of `symplecticForm`. -/
theorem symplecticForm_smul_right {R ι : Type*} [CommRing R] [Fintype ι] (c : R)
    (u v : (ι → R) × (ι → R)) :
    symplecticForm u (c • v) = c * symplecticForm u v := by
  change TauCeti.symplecticForm u (c • v) = c * TauCeti.symplecticForm u v
  rw [map_smul, smul_eq_mul]

/-- Skew-symmetry `symplecticForm v u = -symplecticForm u v`. -/
theorem symplecticForm_anticomm {R ι : Type*} [CommRing R] [Fintype ι]
    (u v : (ι → R) × (ι → R)) :
    symplecticForm v u = -symplecticForm u v := by
  simp only [symplecticForm_def, dotProduct_comm u.1 v.2, dotProduct_comm u.2 v.1, neg_sub]

/-- Alternating property `symplecticForm u u = 0`. -/
@[simp]
theorem symplecticForm_self {R ι : Type*} [CommRing R] [Fintype ι] (u : (ι → R) × (ι → R)) :
    symplecticForm u u = 0 :=
  TauCeti.isAlt_symplecticForm u

/-- Zero on left of `symplecticForm`. -/
@[simp]
theorem symplecticForm_zero_left {R ι : Type*} [Ring R] [Fintype ι] (v : (ι → R) × (ι → R)) :
    symplecticForm 0 v = 0 := by
  simp [symplecticForm_def]

/-- Zero on right of `symplecticForm`. -/
@[simp]
theorem symplecticForm_zero_right {R ι : Type*} [Ring R] [Fintype ι] (u : (ι → R) × (ι → R)) :
    symplecticForm u 0 = 0 := by
  simp [symplecticForm_def]

/-- Symplectic orthogonal complement `S^{\perp_s}` of an `R`-submodule
`S ≤ (ι → R) × (ι → R)`, factored onto `TauCeti.symplecticDual`. -/
@[expose] def symplecticDual {R ι : Type*} [CommRing R] [Fintype ι]
    (S : Submodule R ((ι → R) × (ι → R))) : Submodule R ((ι → R) × (ι → R)) :=
  TauCeti.symplecticDual S

/-- Membership in `symplecticDual S`. -/
@[simp]
theorem mem_symplecticDual {R ι : Type*} [CommRing R] [Fintype ι]
    {S : Submodule R ((ι → R) × (ι → R))} {w : (ι → R) × (ι → R)} :
    w ∈ symplecticDual S ↔ ∀ s ∈ S, symplecticForm s w = 0 :=
  Iff.rfl

/-- Symplectic support `{i : ι | (w.1 i, w.2 i) ≠ (0, 0)}` of a phase-space vector `(x, z)`. -/
@[expose] def symplecticSupp {R ι : Type*} [Zero R] [DecidableEq R] [Fintype ι]
    (w : (ι → R) × (ι → R)) : Finset ι :=
  Finset.univ.filter fun i ↦ (w.1 i, w.2 i) ≠ (0 : R × R)

/-- Membership in `symplecticSupp w`. -/
@[simp]
theorem mem_symplecticSupp {R ι : Type*} [Zero R] [DecidableEq R] [Fintype ι]
    {w : (ι → R) × (ι → R)} {i : ι} :
    i ∈ symplecticSupp w ↔ w.1 i ≠ 0 ∨ w.2 i ≠ 0 := by
  simp only [symplecticSupp, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
    Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, not_and_or]

/-- Symplectic weight of a phase-space vector `w = (x, z)`, factored onto
`TauCeti.symplecticWeight`. -/
@[expose] def symplecticWeight {R ι : Type*} [Zero R] [DecidableEq R] [Fintype ι]
    (w : (ι → R) × (ι → R)) : ℕ :=
  TauCeti.symplecticWeight w

/-- `symplecticWeight w` equals `(symplecticSupp w).card`. -/
theorem symplecticWeight_eq_card_symplecticSupp {R ι : Type*} [Zero R] [DecidableEq R] [Fintype ι]
    (w : (ι → R) × (ι → R)) :
    symplecticWeight w = (symplecticSupp w).card :=
  rfl

/-- Exact identification of `symplecticWeight w` with
`PaperLib.Coding.symplecticWeight (Sum.elim w.1 w.2)`. -/
theorem symplecticWeight_eq_coding {R ι : Type*} [Zero R] [DecidableEq R] [Fintype ι]
    (w : (ι → R) × (ι → R)) :
    symplecticWeight w = PaperLib.Coding.symplecticWeight (Sum.elim w.1 w.2) :=
  rfl

end SymplecticPhaseSpace

section NormalBasisBridge

/-- **Normal-basis existence in arbitrary characteristic**: for every finite field `E` with
quadratic involution `σ : E ≃+* E`, there exists `β : E` such that `β ≠ σ β`, `β + σ β ≠ 0`, and
`β ^ 2 - (σ β) ^ 2 ≠ 0`. -/
theorem exists_normal_basis_quadraticInvolution {E : Type*} [Field E] [Finite E] (σ : E ≃+* E)
    [hσ : FiniteField.IsQuadraticInvolution (σ : E →+* E)] :
    ∃ β : E, β ≠ σ β ∧ β + σ β ≠ 0 ∧ β ^ 2 - (σ β) ^ 2 ≠ 0 := by
  obtain ⟨u, hu⟩ := FiniteField.IsQuadraticInvolution.relTrace_surjective (σ := (σ : E →+* E)) 1
  have hu_tr : u + σ u = 1 := by
    have hval := congrArg Subtype.val hu
    simpa only [RingHom.coe_relTrace_apply, RingHom.coe_coe, OneMemClass.coe_one] using hval
  have hmk : ∀ β : E, β ≠ σ β → β + σ β ≠ 0 →
      β ≠ σ β ∧ β + σ β ≠ 0 ∧ β ^ 2 - (σ β) ^ 2 ≠ 0 := fun β hne htr ↦
    ⟨hne, htr, by
      have hfac : β ^ 2 - (σ β) ^ 2 = (β - σ β) * (β + σ β) := by ring
      rw [hfac]
      exact mul_ne_zero (sub_ne_zero.mpr hne) htr⟩
  by_cases hu_ne : u ≠ σ u
  · exact ⟨u, hmk u hu_ne (by rw [hu_tr]; exact one_ne_zero)⟩
  · push Not at hu_ne
    obtain ⟨y, hy⟩ := RingHom.exists_notMem_eqLocusField hσ.ne_id
    have hy_ne : y ≠ σ y := fun h ↦ hy (by simpa [RingHom.mem_eqLocusField] using h.symm)
    by_cases hy_tr : y + σ y ≠ 0
    · exact ⟨y, hmk y hy_ne hy_tr⟩
    · push Not at hy_tr
      refine ⟨y + u, hmk (y + u) ?_ ?_⟩
      · intro heq
        rw [map_add, ← hu_ne] at heq
        exact hy_ne (add_right_cancel heq)
      · rw [map_add, ← hu_ne]
        have hsum : y + u + (σ y + u) = (y + σ y) + (u + σ u) := by
          conv_rhs => rw [← hu_ne]
          ring
        rw [hsum, hy_tr, zero_add, hu_tr]
        exact one_ne_zero

/-- Explicit Cramer-rule `F`-linear isomorphism `F × F ≃ₗ[F] E` associated to `β : E` satisfying
`β ≠ σ β` and `β + σ β ≠ 0`, where `F = (σ : E →+* E).eqLocusField (RingHom.id E)`. -/
@[expose] noncomputable def normalCoordEquiv {E : Type*} [Field E] {σ : E ≃+* E}
    (hσ : Function.Involutive σ) {β : E} (hβ_ne : β ≠ σ β) (hβ_tr : β + σ β ≠ 0) :
    ((σ : E →+* E).eqLocusField (RingHom.id E) ×
      (σ : E →+* E).eqLocusField (RingHom.id E)) ≃ₗ[(σ : E →+* E).eqLocusField (RingHom.id E)]
    E := by
  let F := (σ : E →+* E).eqLocusField (RingHom.id E)
  let Δ : E := β ^ 2 - (σ β) ^ 2
  have hΔ_ne : Δ ≠ 0 := by
    have hfac : Δ = (β - σ β) * (β + σ β) := by dsimp [Δ]; ring
    rw [hfac]
    exact mul_ne_zero (sub_ne_zero.mpr hβ_ne) hβ_tr
  have hσΔ : σ Δ = -Δ := by
    dsimp [Δ]
    rw [map_sub, map_pow, map_pow, hσ β]
    ring
  have ha_fixed : ∀ x : E, (x * β - σ x * σ β) / Δ ∈ F := fun x ↦ by
    rw [RingHom.mem_eqLocusField, RingHom.id_apply, RingHom.coe_coe, map_div₀, map_sub,
      map_mul, map_mul, hσ x, hσ β, hσΔ, div_neg]
    ring
  have hb_fixed : ∀ x : E, (σ x * β - x * σ β) / Δ ∈ F := fun x ↦ by
    rw [RingHom.mem_eqLocusField, RingHom.id_apply, RingHom.coe_coe, map_div₀, map_sub,
      map_mul, map_mul, hσ x, hσ β, hσΔ, div_neg]
    ring
  exact
    { toFun := fun p ↦ (p.1 : E) * β + (p.2 : E) * σ β
      map_add' := fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add, Subfield.coe_add]; ring
      map_smul' := fun c p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
        change ((c * p.1 : F) : E) * β + ((c * p.2 : F) : E) * σ β =
          (c : E) * ((p.1 : E) * β + (p.2 : E) * σ β)
        simp only [Subfield.coe_mul]
        ring
      invFun := fun x ↦ (⟨(x * β - σ x * σ β) / Δ, ha_fixed x⟩,
        ⟨(σ x * β - x * σ β) / Δ, hb_fixed x⟩)
      left_inv := fun ⟨a, b⟩ ↦ by
        have ha_fix : σ (a : E) = (a : E) := a.property
        have hb_fix : σ (b : E) = (b : E) := b.property
        have hx_map : σ ((a : E) * β + (b : E) * σ β) = (a : E) * σ β + (b : E) * β := by
          rw [map_add, map_mul, map_mul, ha_fix, hb_fix, hσ β]
        ext
        · dsimp only
          rw [hx_map]
          have hnum : (((a : E) * β + (b : E) * σ β) * β -
              ((a : E) * σ β + (b : E) * β) * σ β) = (a : E) * Δ := by dsimp [Δ]; ring
          rw [hnum, mul_div_cancel_right₀ _ hΔ_ne]
        · dsimp only
          rw [hx_map]
          have hnum : (((a : E) * σ β + (b : E) * β) * β -
              ((a : E) * β + (b : E) * σ β) * σ β) = (b : E) * Δ := by dsimp [Δ]; ring
          rw [hnum, mul_div_cancel_right₀ _ hΔ_ne]
      right_inv := fun x ↦ by
        dsimp only
        have hnum : (x * β - σ x * σ β) / Δ * β + (σ x * β - x * σ β) / Δ * σ β =
            (x * Δ) / Δ := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
          congr 1
          dsimp [Δ]
          ring
        rw [hnum, mul_div_cancel_right₀ _ hΔ_ne] }

/-- Pointwise evaluation formula for `normalCoordEquiv`. -/
@[simp]
theorem normalCoordEquiv_apply {E : Type*} [Field E] {σ : E ≃+* E} (hσ : Function.Involutive σ)
    {β : E} (hβ_ne : β ≠ σ β) (hβ_tr : β + σ β ≠ 0)
    (p : (σ : E →+* E).eqLocusField (RingHom.id E) ×
      (σ : E →+* E).eqLocusField (RingHom.id E)) :
    normalCoordEquiv hσ hβ_ne hβ_tr p = (p.1 : E) * β + (p.2 : E) * σ β :=
  rfl

/-- Coordinatewise `F`-linear isomorphism `((ι → F) × (ι → F)) ≃ₗ[F] (ι → E)` (`Φ_β`) induced by
`normalCoordEquiv`. -/
@[expose] noncomputable def normalWordEquiv {E : Type*} [Field E] (ι : Type*) {σ : E ≃+* E}
    (hσ : Function.Involutive σ) {β : E} (hβ_ne : β ≠ σ β) (hβ_tr : β + σ β ≠ 0) :
    ((ι → (σ : E →+* E).eqLocusField (RingHom.id E)) ×
      (ι → (σ : E →+* E).eqLocusField (RingHom.id E))) ≃ₗ[(σ : E →+* E).eqLocusField (RingHom.id E)]
    (ι → E) where
  toFun w i := normalCoordEquiv hσ hβ_ne hβ_tr (w.1 i, w.2 i)
  map_add' w₁ w₂ := by
    ext i; exact (normalCoordEquiv hσ hβ_ne hβ_tr).map_add (w₁.1 i, w₁.2 i) (w₂.1 i, w₂.2 i)
  map_smul' c w := by
    ext i; exact (normalCoordEquiv hσ hβ_ne hβ_tr).map_smul c (w.1 i, w.2 i)
  invFun u := (fun i ↦ ((normalCoordEquiv hσ hβ_ne hβ_tr).symm (u i)).1,
    fun i ↦ ((normalCoordEquiv hσ hβ_ne hβ_tr).symm (u i)).2)
  left_inv w := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · exact congrArg Prod.fst ((normalCoordEquiv hσ hβ_ne hβ_tr).symm_apply_apply (w.1 i, w.2 i))
    · exact congrArg Prod.snd ((normalCoordEquiv hσ hβ_ne hβ_tr).symm_apply_apply (w.1 i, w.2 i))
  right_inv u := by
    ext i; exact (normalCoordEquiv hσ hβ_ne hβ_tr).apply_symm_apply (u i)

/-- Coordinate evaluation of `normalWordEquiv`. -/
@[simp]
theorem normalWordEquiv_apply {E ι : Type*} [Field E] {σ : E ≃+* E} (hσ : Function.Involutive σ)
    {β : E} (hβ_ne : β ≠ σ β) (hβ_tr : β + σ β ≠ 0)
    (w : (ι → (σ : E →+* E).eqLocusField (RingHom.id E)) ×
      (ι → (σ : E →+* E).eqLocusField (RingHom.id E))) (i : ι) :
    normalWordEquiv ι hσ hβ_ne hβ_tr w i = (w.1 i : E) * β + (w.2 i : E) * σ β :=
  rfl

/-- `normalWordEquiv` vanishes at coordinate `i` iff both `w.1 i = 0` and `w.2 i = 0`. -/
theorem normalWordEquiv_apply_eq_zero_iff {E ι : Type*} [Field E] {σ : E ≃+* E}
    (hσ : Function.Involutive σ) {β : E} (hβ_ne : β ≠ σ β) (hβ_tr : β + σ β ≠ 0)
    (w : (ι → (σ : E →+* E).eqLocusField (RingHom.id E)) ×
      (ι → (σ : E →+* E).eqLocusField (RingHom.id E))) (i : ι) :
    normalWordEquiv ι hσ hβ_ne hβ_tr w i = 0 ↔ w.1 i = 0 ∧ w.2 i = 0 := by
  change normalCoordEquiv hσ hβ_ne hβ_tr (w.1 i, w.2 i) = 0 ↔ _
  rw [map_eq_zero_iff (normalCoordEquiv hσ hβ_ne hβ_tr)
    (normalCoordEquiv hσ hβ_ne hβ_tr).injective, Prod.ext_iff]
  rfl

/-- **Support preservation**: `normalWordEquiv` identifies `symplecticSupp w` with the Hamming
support `{i : ι | (Φ_β w)_i ≠ 0}`. -/
theorem support_normalWordEquiv {E ι : Type*} [Field E] [DecidableEq E] [Fintype ι]
    {σ : E ≃+* E} [DecidableEq ((σ : E →+* E).eqLocusField (RingHom.id E))]
    (hσ : Function.Involutive σ) {β : E} (hβ_ne : β ≠ σ β) (hβ_tr : β + σ β ≠ 0)
    (w : (ι → (σ : E →+* E).eqLocusField (RingHom.id E)) ×
      (ι → (σ : E →+* E).eqLocusField (RingHom.id E))) :
    (Finset.univ.filter fun i : ι ↦ normalWordEquiv ι hσ hβ_ne hβ_tr w i ≠ 0) =
      symplecticSupp w := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
    normalWordEquiv_apply_eq_zero_iff, mem_symplecticSupp, not_and_or]

/-- **Weight preservation**: `hammingNorm (normalWordEquiv w) = symplecticWeight w`. -/
@[simp]
theorem hammingNorm_normalWordEquiv {E ι : Type*} [Field E] [DecidableEq E] [Fintype ι]
    {σ : E ≃+* E} [DecidableEq ((σ : E →+* E).eqLocusField (RingHom.id E))]
    (hσ : Function.Involutive σ) {β : E} (hβ_ne : β ≠ σ β) (hβ_tr : β + σ β ≠ 0)
    (w : (ι → (σ : E →+* E).eqLocusField (RingHom.id E)) ×
      (ι → (σ : E →+* E).eqLocusField (RingHom.id E))) :
    hammingNorm (normalWordEquiv ι hσ hβ_ne hβ_tr w) = symplecticWeight w := by
  simp only [hammingNorm, symplecticWeight_eq_card_symplecticSupp, support_normalWordEquiv]

/-- **Hermitian-to-symplectic pairing identity**: for `u = Φ_β(w₁)` and `v = Φ_β(w₂)`,
`⟨u, v⟩_σ - σ(⟨u, v⟩_σ) = (β^2 - (σ β)^2) * ω(w₁, w₂)`. -/
theorem hermitianInner_sub_map_eq_symplecticForm {E ι : Type*} [Field E] [Fintype ι]
    {σ : E ≃+* E} (hσ : Function.Involutive σ) {β : E} (hβ_ne : β ≠ σ β) (hβ_tr : β + σ β ≠ 0)
    (w₁ w₂ : (ι → (σ : E →+* E).eqLocusField (RingHom.id E)) ×
      (ι → (σ : E →+* E).eqLocusField (RingHom.id E))) :
    (∑ i : ι, normalWordEquiv ι hσ hβ_ne hβ_tr w₁ i *
        σ (normalWordEquiv ι hσ hβ_ne hβ_tr w₂ i)) -
      σ (∑ i : ι, normalWordEquiv ι hσ hβ_ne hβ_tr w₁ i *
        σ (normalWordEquiv ι hσ hβ_ne hβ_tr w₂ i)) =
      (β ^ 2 - (σ β) ^ 2) *
        ((symplecticForm w₁ w₂ : (σ : E →+* E).eqLocusField (RingHom.id E)) : E) := by
  let F := (σ : E →+* E).eqLocusField (RingHom.id E)
  have hcoe_rhs : ((symplecticForm w₁ w₂ : F) : E) =
      ∑ i : ι, ((w₁.1 i : E) * (w₂.2 i : E) - (w₁.2 i : E) * (w₂.1 i : E)) := by
    simp only [symplecticForm_def, dotProduct, Subfield.coe_sub]
    have hcoe_sum : ∀ g : ι → F, ((∑ i : ι, g i : F) : E) = ∑ i : ι, (g i : E) :=
      fun g ↦ map_sum F.subtype g Finset.univ
    rw [hcoe_sum, hcoe_sum, ← Finset.sum_sub_distrib]
    rfl
  rw [map_sum, ← Finset.sum_sub_distrib, hcoe_rhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hx₁ : σ (w₁.1 i : E) = (w₁.1 i : E) := (w₁.1 i).property
  have hz₁ : σ (w₁.2 i : E) = (w₁.2 i : E) := (w₁.2 i).property
  have hx₂ : σ (w₂.1 i : E) = (w₂.1 i : E) := (w₂.1 i).property
  have hz₂ : σ (w₂.2 i : E) = (w₂.2 i : E) := (w₂.2 i).property
  simp only [normalWordEquiv_apply, map_add, map_mul, hx₁, hz₁, hx₂, hz₂, hσ β]
  ring

/-- `F`-linear pullback `Φ_β⁻¹(C) ≤ (ι → F) × (ι → F)` of an `E`-linear code
`C : Submodule E (ι → E)`.
-/
@[expose] noncomputable def symplecticCodePullback {E ι : Type*} [Field E] {σ : E ≃+* E}
    (hσ : Function.Involutive σ) {β : E} (hβ_ne : β ≠ σ β) (hβ_tr : β + σ β ≠ 0)
    (C : Submodule E (ι → E)) :
    Submodule ((σ : E →+* E).eqLocusField (RingHom.id E))
      ((ι → (σ : E →+* E).eqLocusField (RingHom.id E)) ×
        (ι → (σ : E →+* E).eqLocusField (RingHom.id E))) :=
  (C.restrictScalars ((σ : E →+* E).eqLocusField (RingHom.id E))).comap
    (normalWordEquiv ι hσ hβ_ne hβ_tr).toLinearMap

/-- Membership in `symplecticCodePullback`. -/
@[simp]
theorem mem_symplecticCodePullback {E ι : Type*} [Field E] {σ : E ≃+* E}
    (hσ : Function.Involutive σ) {β : E} (hβ_ne : β ≠ σ β) (hβ_tr : β + σ β ≠ 0)
    {C : Submodule E (ι → E)}
    {w : (ι → (σ : E →+* E).eqLocusField (RingHom.id E)) ×
      (ι → (σ : E →+* E).eqLocusField (RingHom.id E))} :
    w ∈ symplecticCodePullback hσ hβ_ne hβ_tr C ↔
      normalWordEquiv ι hσ hβ_ne hβ_tr w ∈ C :=
  Iff.rfl

/-- **Exact symplectic-to-Hermitian dual correspondence**: `symplecticDual (Φ_β⁻¹(C)) =
Φ_β⁻¹(σ.galoisDual C)`. -/
theorem symplecticDual_symplecticCodePullback {E ι : Type*} [Field E] [Fintype ι] {σ : E ≃+* E}
    (hσ : Function.Involutive σ) {β : E} (hβ_ne : β ≠ σ β) (hβ_tr : β + σ β ≠ 0)
    (C : Submodule E (ι → E)) :
    symplecticDual (symplecticCodePullback hσ hβ_ne hβ_tr C) =
      symplecticCodePullback hσ hβ_ne hβ_tr (σ.galoisDual C) := by
  have hΔ_ne : β ^ 2 - (σ β) ^ 2 ≠ 0 := by
    have hfac : β ^ 2 - (σ β) ^ 2 = (β - σ β) * (β + σ β) := by ring
    rw [hfac]
    exact mul_ne_zero (sub_ne_zero.mpr hβ_ne) hβ_tr
  ext w₂
  rw [mem_symplecticDual, mem_symplecticCodePullback, RingEquiv.mem_galoisDual]
  constructor
  · intro hw₂ u hu
    by_contra hz_ne
    set z : E := ∑ i : ι, u i * σ (normalWordEquiv ι hσ hβ_ne hβ_tr w₂ i)
    let lam : E := z⁻¹ * β
    let w₁ := (normalWordEquiv ι hσ hβ_ne hβ_tr).symm (lam • u)
    have hw₁_mem : w₁ ∈ symplecticCodePullback hσ hβ_ne hβ_tr C := by
      rw [mem_symplecticCodePullback, LinearEquiv.apply_symm_apply]
      exact C.smul_mem lam hu
    have h0 := hw₂ w₁ hw₁_mem
    have hpair := hermitianInner_sub_map_eq_symplecticForm hσ hβ_ne hβ_tr w₁ w₂
    rw [LinearEquiv.apply_symm_apply, h0, ZeroMemClass.coe_zero, mul_zero] at hpair
    have hinner_eq : (∑ i : ι, (lam • u) i * σ (normalWordEquiv ι hσ hβ_ne hβ_tr w₂ i)) = β := by
      have hpull :
          (∑ i : ι, (lam • u) i * σ (normalWordEquiv ι hσ hβ_ne hβ_tr w₂ i)) = lam * z := by
        dsimp only [z]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
      rw [hpull]
      dsimp only [lam]
      rw [mul_comm z⁻¹ β, mul_assoc, inv_mul_cancel₀ hz_ne, mul_one]
    rw [hinner_eq] at hpair
    exact hβ_ne (sub_eq_zero.mp hpair)
  · intro hv w₁ hw₁
    rw [mem_symplecticCodePullback] at hw₁
    have h0 := hv (normalWordEquiv ι hσ hβ_ne hβ_tr w₁) hw₁
    have hpair := hermitianInner_sub_map_eq_symplecticForm hσ hβ_ne hβ_tr w₁ w₂
    rw [h0, map_zero, sub_zero] at hpair
    have hcoe0 : ((symplecticForm w₁ w₂ : (σ : E →+* E).eqLocusField (RingHom.id E)) : E) = 0 :=
      (mul_eq_zero.mp hpair.symm).resolve_left hΔ_ne
    exact Subtype.ext hcoe0

/-- If `C` is `σ`-Hermitian self-orthogonal (`C ≤ σ.galoisDual C`), then `Φ_β⁻¹(C)` is symplectic
isotropic (`S ≤ symplecticDual S`). -/
theorem symplecticCodePullback_le_symplecticDual {E ι : Type*} [Field E] [Fintype ι] {σ : E ≃+* E}
    (hσ : Function.Involutive σ) {β : E} (hβ_ne : β ≠ σ β) (hβ_tr : β + σ β ≠ 0)
    {C : Submodule E (ι → E)} (hC : C ≤ σ.galoisDual C) :
    symplecticCodePullback hσ hβ_ne hβ_tr C ≤
      symplecticDual (symplecticCodePullback hσ hβ_ne hβ_tr C) := by
  rw [symplecticDual_symplecticCodePullback]
  intro w hw
  exact hC hw

end NormalBasisBridge

end PaperLib.QuantumInformation

/-! ### Concrete `[Nontrivial]` symplectic code witnesses on `ZMod 2` and `ZMod 3` -/

namespace PaperLib.Coding

open PaperLib.Submodule

section ConcreteWitnesses

private local instance instFactPrimeTwoWitness : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private local instance instFactPrimeThreeWitness : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Positive witness: `span (ZMod 2) {![1, 1] ⊕ᵥ ![0, 0]}` (`u = (1, 1), v = (0, 0)` on `Fin 2`)
is symplectic self-orthogonal. -/
private theorem isSymplecticSelfOrthogonal_zmod_two_witness :
    PaperLib.Submodule.IsSymplecticSelfOrthogonal
      (_root_.Submodule.span (ZMod 2) ({Sum.elim (![1, 1] : Fin 2 → ZMod 2) ![0, 0]} :
        _root_.Set (Fin 2 ⊕ Fin 2 → ZMod 2))) := by
  rw [PaperLib.Submodule.isSymplecticSelfOrthogonal_iff_le]
  intro x hx
  rw [PaperLib.Submodule.mem_symplecticDual_span]
  obtain ⟨c, rfl⟩ := _root_.Submodule.mem_span_singleton.mp hx
  intro y hy
  rw [_root_.Set.mem_singleton_iff.mp hy, symplecticForm_smul_right, symplecticForm_self, mul_zero]

/-- Positive self-dual witness over `ZMod 2`: `span { (1,0; 0,0), (0,0; 0,1) }` is
`[4, 2, 1]_2^s` symplectic self-dual. -/
private theorem isSymplecticSelfDual_zmod_two_witness :
    PaperLib.Submodule.IsSymplecticSelfDual
      (_root_.Submodule.span (ZMod 2) ({Sum.elim (![1, 0] : Fin 2 → ZMod 2) ![0, 0],
        Sum.elim ![0, 0] (![0, 1] : Fin 2 → ZMod 2)} :
          _root_.Set (Fin 2 ⊕ Fin 2 → ZMod 2))) := by
  set C := _root_.Submodule.span (ZMod 2) ({Sum.elim (![1, 0] : Fin 2 → ZMod 2) ![0, 0],
    Sum.elim ![0, 0] (![0, 1] : Fin 2 → ZMod 2)} : _root_.Set (Fin 2 ⊕ Fin 2 → ZMod 2))
  have hSO : PaperLib.Submodule.IsSymplecticSelfOrthogonal C := by
    rw [PaperLib.Submodule.isSymplecticSelfOrthogonal_iff_le, _root_.Submodule.span_le]
    intro x hx
    dsimp only [C]
    rw [SetLike.mem_coe, PaperLib.Submodule.mem_symplecticDual_span]
    intro y hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  apply hSO.isSymplecticSelfDual_of_card_le_finrank
  have hli : LinearIndependent (ZMod 2)
      (![Sum.elim (![1, 0] : Fin 2 → ZMod 2) ![0, 0],
         Sum.elim ![0, 0] (![0, 1] : Fin 2 → ZMod 2)] : Fin 2 → Fin 2 ⊕ Fin 2 → ZMod 2) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 : (∑ j, g j • ![Sum.elim (![1, 0] : Fin 2 → ZMod 2) ![0, 0],
        Sum.elim ![0, 0] (![0, 1] : Fin 2 → ZMod 2)] j) (.inl 0) = 0 := congrFun hg (.inl 0)
    have h1 : (∑ j, g j • ![Sum.elim (![1, 0] : Fin 2 → ZMod 2) ![0, 0],
        Sum.elim ![0, 0] (![0, 1] : Fin 2 → ZMod 2)] j) (.inr 1) = 0 := congrFun hg (.inr 1)
    fin_cases i
    · simpa [Fin.sum_univ_two] using h0
    · simpa [Fin.sum_univ_two] using h1
  have hsp : _root_.Submodule.span (ZMod 2) (_root_.Set.range
      (![Sum.elim (![1, 0] : Fin 2 → ZMod 2) ![0, 0],
         Sum.elim ![0, 0] (![0, 1] : Fin 2 → ZMod 2)] : Fin 2 → Fin 2 ⊕ Fin 2 → ZMod 2)) = C := by
    congr 1; ext x; simp; tauto
  have hdim : Module.finrank (ZMod 2) C = 2 := by
    rw [← hsp, finrank_span_eq_card hli, Fintype.card_fin]
  rw [hdim, Fintype.card_fin]

/-- Negative witness on `ZMod 3` (sensitivity to antisymmetry):
`span { (1, 0; 0, 0), (0, 0; 1, 0) }` has symplectic pairing `1 ≠ 0`, hence is not symplectic
self-orthogonal. -/
private theorem not_isSymplecticSelfOrthogonal_zmod_three_witness :
    ¬ PaperLib.Submodule.IsSymplecticSelfOrthogonal
      (_root_.Submodule.span (ZMod 3) ({Sum.elim (![1, 0] : Fin 2 → ZMod 3) ![0, 0],
        Sum.elim ![0, 0] (![1, 0] : Fin 2 → ZMod 3)} :
          _root_.Set (Fin 2 ⊕ Fin 2 → ZMod 3))) := by
  rw [PaperLib.Submodule.isSymplecticSelfOrthogonal_iff]
  push Not
  refine ⟨Sum.elim ![1, 0] ![0, 0], _root_.Submodule.subset_span (by simp),
    Sum.elim ![0, 0] ![1, 0], _root_.Submodule.subset_span (by simp), ?_⟩
  decide

end ConcreteWitnesses

end PaperLib.Coding
