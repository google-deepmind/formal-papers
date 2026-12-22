/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.ArrayCode

/-!
# $\varepsilon$-MSR Codes, Help-by-Transfer Repair, and Multi-Node Repair

This module extends the array-code framework in `PaperLib.InformationTheory.Coding.ArrayCode`
with **help-by-transfer (optimal-access) repair**, **multi-node centralized repair**,
**$\varepsilon$-MSR codes**, and **$(h, d)$ $\varepsilon$-optimal repair**, proved under standard
Lean axioms over arbitrary fields, node index types `ν`, and subpacket coordinate types `α`.

## Main definitions

* `PaperLib.InformationTheory.HasMultiExactRepair`,
  `PaperLib.InformationTheory.HasMultiLinearRepair`: centralized exact and linear repair of a
  failed node subset `Fset` from surviving helpers `D`.
* `PaperLib.InformationTheory.HasExactHelpByTransferRepair`,
  `PaperLib.InformationTheory.HasHelpByTransferRepair`: exact and linear help-by-transfer
  (optimal-access) repair where each helper `j ∈ D` accesses and transmits only the coordinate
  subset `S j ⊆ α`.
* `PaperLib.InformationTheory.IsEpsilonMSRCode`,
  `PaperLib.InformationTheory.IsEpsilonMSRHBTCode`: `(n, k)` MDS array codes supporting
  single-node `(1 + ε)`-suboptimal linear (resp. linear help-by-transfer) repair from any `d`
  helpers.
* `PaperLib.InformationTheory.IsMultiEpsilonOptimalRepair`,
  `PaperLib.InformationTheory.IsMultiEpsilonOptimalHBT`: `(n, k)` MDS array codes supporting
  centralized `(h, d)` `(1 + ε)`-suboptimal linear (resp. linear help-by-transfer) repair of any `h`
  failed nodes from any `d` helpers.

## Main results

* `PaperLib.InformationTheory.HasHelpByTransferRepair.hasMultiLinearRepair`,
  `PaperLib.InformationTheory.HasHelpByTransferRepair.hasLinearRepair_singleton`: conversion from
  help-by-transfer repair to general linear repair.
* `PaperLib.InformationTheory.isMultiEpsilonOptimalRepair_one_iff_isEpsilonMSRCode`,
  `PaperLib.InformationTheory.isMultiEpsilonOptimalHBT_one_iff_isEpsilonMSRHBTCode`:
  identification of `(1, d)` `ε`-optimal repair with `ε`-MSR codes.
* `PaperLib.InformationTheory.IsEpsilonMSRCode.isMSRCode_of_zero_of_dvd`: reduction of `0`-MSR
  codes to exact `TauCeti.IsMSRCode` when `(d - k + 1) ∣ Fintype.card α`.
* `PaperLib.InformationTheory.IsMDSArrayCode.isMultiEpsilonOptimalHBT_top`: automatic
  `(n - k, k)` `ε`-optimal help-by-transfer repair for every `(n, k)` MDS array code.
* `PaperLib.InformationTheory.exists_isEpsilonMSRHBTCode_fin_three_fin_two`,
  `PaperLib.InformationTheory.exists_isMDSArrayCode_not_isEpsilonMSRCode`,
  `PaperLib.InformationTheory.exists_hasLinearRepair_not_hasHelpByTransferRepair`: concrete
  positive and separation witnesses.

## References

* A. G. Dimakis, P. B. Godfrey, Y. Wu, M. J. Wainwright, and K. Ramchandran,
  *Network Coding for Distributed Storage Systems*, IEEE Trans. Information Theory **56** (2010),
  no. 9, 4539–4551, `doi:10.1109/TIT.2010.2054295` (also IEEE INFOCOM 2007, 2000–2008,
  `doi:10.1109/INFCOM.2007.232`).
* A. S. Rawat, I. Tamo, V. Guruswami, and K. Efremenko,
  *MDS Code Constructions With Small Sub-Packetization and Near-Optimal Repair Bandwidth*,
  IEEE Trans. Information Theory **64** (2018), no. 10, 6506–6525,
  `doi:10.1109/TIT.2018.2810095`.
* R. M. Roth, *Introduction to Coding Theory*, Cambridge University Press, 2006,
  `doi:10.1017/CBO9780511808968`, `ISBN 0-521-84504-1`.
* Vinayak Ramkumar, Netanel Raviv, Itzhak Tamo, *$\varepsilon$-MSR Codes for Any Set of Helper
  Nodes*, arXiv:2408.16584 (2024) (source licensed under CC BY 4.0).
-/

public section

open TauCeti

namespace PaperLib.InformationTheory

/-! ### Multi-node repair and help-by-transfer (optimal-access) repair -/

section MultiAndHBT

variable {F ν α : Type*}

/-- An array code `C ⊆ ν → (α → F)` admits centralized exact repair of failed node subset `Fset`
from surviving helper subset `D` downloading `β j` symbols from each helper `j ∈ D` when `Fset`
and `D` are disjoint and there exist helper encoders and a joint recovery map reconstructing `c`
on `Fset` for every codeword `c ∈ C`. -/
def HasMultiExactRepair (C : Set (ν → (α → F))) (Fset D : Set ν) (β : D → ℕ) : Prop :=
  Disjoint Fset D ∧
    ∃ (helper : ∀ j : D, (α → F) → (Fin (β j) → F))
      (recover : (∀ j : D, Fin (β j) → F) → (Fset → α → F)),
      ∀ c ∈ C, recover (fun j ↦ helper j (c j.val)) = fun i ↦ c i.val

/-- Defining characterization of `PaperLib.InformationTheory.HasMultiExactRepair`. -/
theorem hasMultiExactRepair_def (C : Set (ν → (α → F))) (Fset D : Set ν) (β : D → ℕ) :
    HasMultiExactRepair C Fset D β =
      (Disjoint Fset D ∧
        ∃ (helper : ∀ j : D, (α → F) → (Fin (β j) → F))
          (recover : (∀ j : D, Fin (β j) → F) → (Fset → α → F)),
          ∀ c ∈ C, recover (fun j ↦ helper j (c j.val)) = fun i ↦ c i.val) := by
  rfl

/-- An array code `C ⊆ ν → (α → F)` admits exact help-by-transfer (optimal-access) repair of
failed node subset `Fset` from surviving helper subset `D` reading only coordinate subset `S j` at
helper `j ∈ D` when `Fset` and `D` are disjoint and there exists a recovery map reconstructing `c`
on `Fset` from the projections `fun j (a : S j) ↦ c j.val a.val`. -/
def HasExactHelpByTransferRepair (C : Set (ν → (α → F))) (Fset D : Set ν) (S : D → Set α) : Prop :=
  Disjoint Fset D ∧
    ∃ recover : (∀ j : D, S j → F) → (Fset → α → F),
      ∀ c ∈ C, recover (fun j a ↦ c j.val a.val) = fun i ↦ c i.val

/-- Defining characterization of `PaperLib.InformationTheory.HasExactHelpByTransferRepair`. -/
theorem hasExactHelpByTransferRepair_def (C : Set (ν → (α → F))) (Fset D : Set ν)
    (S : D → Set α) :
    HasExactHelpByTransferRepair C Fset D S =
      (Disjoint Fset D ∧
        ∃ recover : (∀ j : D, S j → F) → (Fset → α → F),
          ∀ c ∈ C, recover (fun j a ↦ c j.val a.val) = fun i ↦ c i.val) := by
  rfl

/-- For a singleton failed set `{j₀}`, `HasMultiExactRepair` coincides with
`TauCeti.HasExactRepair`. -/
@[simp]
theorem hasMultiExactRepair_singleton_iff (C : Set (ν → (α → F))) (j₀ : ν) (D : Set ν)
    (β : D → ℕ) :
    HasMultiExactRepair C {j₀} D β ↔ HasExactRepair C j₀ D β := by
  rw [hasMultiExactRepair_def, hasExactRepair_def, Set.disjoint_singleton_left]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨helper, recover, hrec⟩
    refine ⟨helper, fun m a ↦ recover m ⟨j₀, Set.mem_singleton j₀⟩ a, fun c hc ↦ ?_⟩
    exact congrFun (hrec c hc) ⟨j₀, Set.mem_singleton j₀⟩
  · rintro ⟨helper, recover, hrec⟩
    refine ⟨helper, fun m _ ↦ recover m, fun c hc ↦ ?_⟩
    ext ⟨i, hi⟩ a
    obtain rfl : i = j₀ := hi
    exact congrFun (hrec c hc) a

private noncomputable def subsetEquivFin [Finite α] (S : Set α) : S ≃ Fin S.ncard := by
  classical
  exact @Fintype.equivFinOfCardEq S (Fintype.ofFinite S) S.ncard
    (@Set.fintypeCard_eq_ncard _ S (Fintype.ofFinite S))

/-- Over finite subpackets `α`, exact help-by-transfer repair with accessed coordinate sets `S`
induces centralized exact repair downloading `(S j).ncard` symbols from each helper `j ∈ D`. -/
theorem HasExactHelpByTransferRepair.hasMultiExactRepair [Finite α]
    {C : Set (ν → (α → F))} {Fset D : Set ν} {S : D → Set α}
    (h : HasExactHelpByTransferRepair C Fset D S) :
    HasMultiExactRepair C Fset D (fun j ↦ (S j).ncard) := by
  rcases h with ⟨hdisj, recover, hrec⟩
  let e : ∀ j : D, S j ≃ Fin (S j).ncard := fun j ↦ subsetEquivFin (S j)
  refine ⟨hdisj, fun j v k ↦ v ((e j).symm k).val,
    fun m ↦ recover fun j a ↦ m j (e j a), fun c hc ↦ ?_⟩
  simpa only [Equiv.symm_apply_apply] using hrec c hc

/-- For a singleton failed set `{j₀}` and finite subpackets `α`, exact help-by-transfer repair
induces `TauCeti.HasExactRepair` downloading `(S j).ncard` symbols from each helper `j ∈ D`. -/
theorem HasExactHelpByTransferRepair.hasExactRepair_singleton [Finite α]
    {C : Set (ν → (α → F))} {j₀ : ν} {D : Set ν} {S : D → Set α}
    (h : HasExactHelpByTransferRepair C {j₀} D S) :
    HasExactRepair C j₀ D (fun j ↦ (S j).ncard) :=
  (hasMultiExactRepair_singleton_iff C j₀ D (fun j ↦ (S j).ncard)).mp h.hasMultiExactRepair

/-- Enlarging accessed coordinate subsets preserves exact help-by-transfer repair. -/
theorem HasExactHelpByTransferRepair.mono {C : Set (ν → (α → F))} {Fset D : Set ν}
    {S S' : D → Set α} (h : HasExactHelpByTransferRepair C Fset D S) (hsub : ∀ j, S j ⊆ S' j) :
    HasExactHelpByTransferRepair C Fset D S' := by
  rcases h with ⟨hdisj, recover, hrec⟩
  refine ⟨hdisj, fun m ↦ recover (fun j a ↦ m j ⟨a.val, hsub j a.property⟩), hrec⟩

section Semiring

variable [Semiring F]

/-- A linear array code `C : LinearArrayCode F ν α` admits centralized `F`-linear repair of failed
node subset `Fset` from helper subset `D` downloading `β j` symbols from each helper `j ∈ D` when
`Fset` and `D` are disjoint and there exist `F`-linear helper encoders and a joint `F`-linear
recovery map reconstructing `c` on `Fset` for every `c ∈ C`. -/
def HasMultiLinearRepair (C : LinearArrayCode F ν α) (Fset D : Set ν) (β : D → ℕ) : Prop :=
  Disjoint Fset D ∧
    ∃ (helper : ∀ j : D, (α → F) →ₗ[F] (Fin (β j) → F))
      (recover : (∀ j : D, Fin (β j) → F) →ₗ[F] (Fset → α → F)),
      ∀ c ∈ C, recover (fun j ↦ helper j (c j.val)) = fun i ↦ c i.val

/-- Defining characterization of `PaperLib.InformationTheory.HasMultiLinearRepair`. -/
theorem hasMultiLinearRepair_def (C : LinearArrayCode F ν α) (Fset D : Set ν) (β : D → ℕ) :
    HasMultiLinearRepair C Fset D β =
      (Disjoint Fset D ∧
        ∃ (helper : ∀ j : D, (α → F) →ₗ[F] (Fin (β j) → F))
          (recover : (∀ j : D, Fin (β j) → F) →ₗ[F] (Fset → α → F)),
          ∀ c ∈ C, recover (fun j ↦ helper j (c j.val)) = fun i ↦ c i.val) := by
  rfl

/-- A linear array code `C : LinearArrayCode F ν α` admits `F`-linear help-by-transfer
(optimal-access) repair of `Fset` from helpers `D` accessing coordinate subsets `S : D → Set α`
when `Fset` and `D` are disjoint and there exists an `F`-linear recovery map reconstructing `c` on
`Fset` from the projections `fun j (a : S j) ↦ c j.val a.val`. -/
def HasHelpByTransferRepair (C : LinearArrayCode F ν α) (Fset D : Set ν)
    (S : D → Set α) : Prop :=
  Disjoint Fset D ∧
    ∃ recover : (∀ j : D, S j → F) →ₗ[F] (Fset → α → F),
      ∀ c ∈ C, recover (fun j a ↦ c j.val a.val) = fun i ↦ c i.val

/-- Defining characterization of `PaperLib.InformationTheory.HasHelpByTransferRepair`. -/
theorem hasHelpByTransferRepair_def (C : LinearArrayCode F ν α) (Fset D : Set ν)
    (S : D → Set α) :
    HasHelpByTransferRepair C Fset D S =
      (Disjoint Fset D ∧
        ∃ recover : (∀ j : D, S j → F) →ₗ[F] (Fset → α → F),
          ∀ c ∈ C, recover (fun j a ↦ c j.val a.val) = fun i ↦ c i.val) := by
  rfl

/-- Every `F`-linear multi-node repair procedure induces a centralized exact repair procedure. -/
theorem HasMultiLinearRepair.hasMultiExactRepair {C : LinearArrayCode F ν α} {Fset D : Set ν}
    {β : D → ℕ} (h : HasMultiLinearRepair C Fset D β) :
    HasMultiExactRepair (C : Set (ν → (α → F))) Fset D β := by
  rcases h with ⟨hdisj, helper, recover, hrec⟩
  exact ⟨hdisj, fun j ↦ helper j, recover, fun c hc ↦ hrec c hc⟩

/-- Every `F`-linear help-by-transfer repair procedure induces an exact help-by-transfer repair
procedure. -/
theorem HasHelpByTransferRepair.hasExactHelpByTransferRepair {C : LinearArrayCode F ν α}
    {Fset D : Set ν} {S : D → Set α} (h : HasHelpByTransferRepair C Fset D S) :
    HasExactHelpByTransferRepair (C : Set (ν → (α → F))) Fset D S := by
  rcases h with ⟨hdisj, recover, hrec⟩
  exact ⟨hdisj, recover, fun c hc ↦ hrec c hc⟩

/-- For a singleton failed set `{j₀}`, `HasMultiLinearRepair` coincides with
`TauCeti.HasLinearRepair`. -/
@[simp]
theorem hasMultiLinearRepair_singleton_iff (C : LinearArrayCode F ν α) (j₀ : ν) (D : Set ν)
    (β : D → ℕ) :
    HasMultiLinearRepair C {j₀} D β ↔ HasLinearRepair C j₀ D β := by
  rw [hasMultiLinearRepair_def, hasLinearRepair_def, Set.disjoint_singleton_left]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨helper, recover, hrec⟩
    let proj : (({j₀} : Set ν) → α → F) →ₗ[F] (α → F) :=
      { toFun := fun f ↦ f ⟨j₀, Set.mem_singleton j₀⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    refine ⟨helper, proj.comp recover, fun c hc ↦ ?_⟩
    exact congrFun (hrec c hc) ⟨j₀, Set.mem_singleton j₀⟩
  · rintro ⟨helper, recover, hrec⟩
    let lift : (α → F) →ₗ[F] (({j₀} : Set ν) → α → F) :=
      { toFun := fun v _ ↦ v
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    refine ⟨helper, lift.comp recover, fun c hc ↦ ?_⟩
    ext ⟨i, hi⟩ a
    obtain rfl : i = j₀ := hi
    exact congrFun (hrec c hc) a

/-- Over finite subpackets `α`, linear help-by-transfer repair with accessed coordinate sets `S`
induces centralized linear repair downloading `(S j).ncard` symbols from each helper `j ∈ D`. -/
theorem HasHelpByTransferRepair.hasMultiLinearRepair [Finite α]
    {C : LinearArrayCode F ν α} {Fset D : Set ν} {S : D → Set α}
    (h : HasHelpByTransferRepair C Fset D S) :
    HasMultiLinearRepair C Fset D (fun j ↦ (S j).ncard) := by
  rcases h with ⟨hdisj, recover, hrec⟩
  let e : ∀ j : D, S j ≃ Fin (S j).ncard := fun j ↦ subsetEquivFin (S j)
  let helper : ∀ j : D, (α → F) →ₗ[F] (Fin (S j).ncard → F) := fun j ↦
    { toFun := fun v k ↦ v ((e j).symm k).val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let pull : (∀ j : D, Fin (S j).ncard → F) →ₗ[F] (∀ j : D, S j → F) :=
    { toFun := fun m j a ↦ m j (e j a)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨hdisj, helper, recover.comp pull, fun c hc ↦ ?_⟩
  simpa only [LinearMap.comp_apply, pull, helper, LinearMap.coe_mk, AddHom.coe_mk,
    Equiv.symm_apply_apply] using hrec c hc

/-- For a singleton failed set `{j₀}` and finite subpackets `α`, linear help-by-transfer repair
induces `TauCeti.HasLinearRepair` downloading `(S j).ncard` symbols from each helper `j ∈ D`. -/
theorem HasHelpByTransferRepair.hasLinearRepair_singleton [Finite α]
    {C : LinearArrayCode F ν α} {j₀ : ν} {D : Set ν} {S : D → Set α}
    (h : HasHelpByTransferRepair C {j₀} D S) :
    HasLinearRepair C j₀ D (fun j ↦ (S j).ncard) :=
  (hasMultiLinearRepair_singleton_iff C j₀ D (fun j ↦ (S j).ncard)).mp h.hasMultiLinearRepair

/-- Enlarging accessed coordinate subsets preserves linear help-by-transfer repair. -/
theorem HasHelpByTransferRepair.mono {C : LinearArrayCode F ν α} {Fset D : Set ν}
    {S S' : D → Set α} (h : HasHelpByTransferRepair C Fset D S) (hsub : ∀ j, S j ⊆ S' j) :
    HasHelpByTransferRepair C Fset D S' := by
  rcases h with ⟨hdisj, recover, hrec⟩
  let restrict : (∀ j : D, S' j → F) →ₗ[F] (∀ j : D, S j → F) :=
    { toFun := fun m j a ↦ m j ⟨a.val, hsub j a.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact ⟨hdisj, recover.comp restrict, fun c hc ↦ hrec c hc⟩

end Semiring

end MultiAndHBT

/-! ### $\varepsilon$-MSR codes and $(h, d)$ $\varepsilon$-optimal repair -/

section EpsilonMSRDefs

variable {F ν α : Type*} [Field F] [Fintype ν] [Fintype α]

/-- An `(n, k)` MDS array code `C : LinearArrayCode F ν α` is an **$\varepsilon$-MSR code** for
`d` helper nodes (`1 ≤ k ≤ d < Fintype.card ν`, `0 ≤ ε`) if any single failed node `j` can be
linearly repaired from any `d` helper nodes `D` by downloading at most
`(1 + ε) * Fintype.card α / (d - k + 1)` symbols over `F` from each helper node. -/
def IsEpsilonMSRCode (C : LinearArrayCode F ν α) (k d : ℕ) (ε : ℝ) : Prop :=
  IsMDSArrayCode C k ∧ 1 ≤ k ∧ k ≤ d ∧ d + 1 ≤ Fintype.card ν ∧ 0 ≤ ε ∧
    ∀ (j : ν) (D : Set ν), j ∉ D → D.ncard = d →
      ∃ β : D → ℕ, HasLinearRepair C j D β ∧
        ∀ i : D, (β i : ℝ) ≤ (1 + ε) * (Fintype.card α : ℝ) / ((d - k + 1 : ℕ) : ℝ)

/-- Defining expansion of `PaperLib.InformationTheory.IsEpsilonMSRCode`. -/
theorem isEpsilonMSRCode_def (C : LinearArrayCode F ν α) (k d : ℕ) (ε : ℝ) :
    IsEpsilonMSRCode C k d ε =
      (IsMDSArrayCode C k ∧ 1 ≤ k ∧ k ≤ d ∧ d + 1 ≤ Fintype.card ν ∧ 0 ≤ ε ∧
        ∀ (j : ν) (D : Set ν), j ∉ D → D.ncard = d →
          ∃ β : D → ℕ, HasLinearRepair C j D β ∧
            ∀ i : D, (β i : ℝ) ≤ (1 + ε) * (Fintype.card α : ℝ) / ((d - k + 1 : ℕ) : ℝ)) := by
  rfl

/-- Equivalence characterization of `PaperLib.InformationTheory.IsEpsilonMSRCode`. -/
theorem isEpsilonMSRCode_iff (C : LinearArrayCode F ν α) (k d : ℕ) (ε : ℝ) :
    IsEpsilonMSRCode C k d ε ↔
      IsMDSArrayCode C k ∧ 1 ≤ k ∧ k ≤ d ∧ d + 1 ≤ Fintype.card ν ∧ 0 ≤ ε ∧
        ∀ (j : ν) (D : Set ν), j ∉ D → D.ncard = d →
          ∃ β : D → ℕ, HasLinearRepair C j D β ∧
            ∀ i : D, (β i : ℝ) ≤ (1 + ε) * (Fintype.card α : ℝ) / ((d - k + 1 : ℕ) : ℝ) := by
  rw [isEpsilonMSRCode_def]

/-- An `(n, k)` MDS array code `C : LinearArrayCode F ν α` is an **$\varepsilon$-MSR code with the
help-by-transfer property** for `d` helper nodes when any failed node `j` can be linearly repaired
from any `d` helper nodes `D` while each helper `i ∈ D` accesses and transmits only a coordinate
subset `S i ⊆ α` of cardinality at most `(1 + ε) * Fintype.card α / (d - k + 1)`. -/
def IsEpsilonMSRHBTCode (C : LinearArrayCode F ν α) (k d : ℕ) (ε : ℝ) : Prop :=
  IsMDSArrayCode C k ∧ 1 ≤ k ∧ k ≤ d ∧ d + 1 ≤ Fintype.card ν ∧ 0 ≤ ε ∧
    ∀ (j : ν) (D : Set ν), j ∉ D → D.ncard = d →
      ∃ S : D → Set α, HasHelpByTransferRepair C {j} D S ∧
        ∀ i : D, ((S i).ncard : ℝ) ≤ (1 + ε) * (Fintype.card α : ℝ) / ((d - k + 1 : ℕ) : ℝ)

/-- Defining expansion of `PaperLib.InformationTheory.IsEpsilonMSRHBTCode`. -/
theorem isEpsilonMSRHBTCode_def (C : LinearArrayCode F ν α) (k d : ℕ) (ε : ℝ) :
    IsEpsilonMSRHBTCode C k d ε =
      (IsMDSArrayCode C k ∧ 1 ≤ k ∧ k ≤ d ∧ d + 1 ≤ Fintype.card ν ∧ 0 ≤ ε ∧
        ∀ (j : ν) (D : Set ν), j ∉ D → D.ncard = d →
          ∃ S : D → Set α, HasHelpByTransferRepair C {j} D S ∧
            ∀ i : D, ((S i).ncard : ℝ) ≤
              (1 + ε) * (Fintype.card α : ℝ) / ((d - k + 1 : ℕ) : ℝ)) := by
  rfl

/-- Equivalence characterization of `PaperLib.InformationTheory.IsEpsilonMSRHBTCode`. -/
theorem isEpsilonMSRHBTCode_iff (C : LinearArrayCode F ν α) (k d : ℕ) (ε : ℝ) :
    IsEpsilonMSRHBTCode C k d ε ↔
      IsMDSArrayCode C k ∧ 1 ≤ k ∧ k ≤ d ∧ d + 1 ≤ Fintype.card ν ∧ 0 ≤ ε ∧
        ∀ (j : ν) (D : Set ν), j ∉ D → D.ncard = d →
          ∃ S : D → Set α, HasHelpByTransferRepair C {j} D S ∧
            ∀ i : D, ((S i).ncard : ℝ) ≤
              (1 + ε) * (Fintype.card α : ℝ) / ((d - k + 1 : ℕ) : ℝ) := by
  rw [isEpsilonMSRHBTCode_def]

/-- An `(n, k)` MDS array code `C : LinearArrayCode F ν α` has the **$(h, d)$ $\varepsilon$-optimal
repair property** (`1 ≤ h ≤ Fintype.card ν - k`, `1 ≤ k ≤ d ≤ Fintype.card ν - h`, `0 ≤ ε`) if
any `h` failed nodes `Fset` can be linearly repaired from any `d` surviving helpers `D` by
downloading at most `(1 + ε) * h * Fintype.card α / (d - k + h)` symbols over `F` from each
helper `j ∈ D`. -/
def IsMultiEpsilonOptimalRepair (C : LinearArrayCode F ν α) (k h d : ℕ) (ε : ℝ) : Prop :=
  IsMDSArrayCode C k ∧ 1 ≤ h ∧ h ≤ Fintype.card ν - k ∧ 1 ≤ k ∧ k ≤ d ∧
    d + h ≤ Fintype.card ν ∧ 0 ≤ ε ∧
    ∀ (Fset D : Set ν), Disjoint Fset D → Fset.ncard = h → D.ncard = d →
      ∃ β : D → ℕ, HasMultiLinearRepair C Fset D β ∧
        ∀ j : D, (β j : ℝ) ≤
          (1 + ε) * ((h : ℝ) * (Fintype.card α : ℝ)) / ((d - k + h : ℕ) : ℝ)

/-- Defining expansion of `PaperLib.InformationTheory.IsMultiEpsilonOptimalRepair`. -/
theorem isMultiEpsilonOptimalRepair_def (C : LinearArrayCode F ν α) (k h d : ℕ) (ε : ℝ) :
    IsMultiEpsilonOptimalRepair C k h d ε =
      (IsMDSArrayCode C k ∧ 1 ≤ h ∧ h ≤ Fintype.card ν - k ∧ 1 ≤ k ∧ k ≤ d ∧
        d + h ≤ Fintype.card ν ∧ 0 ≤ ε ∧
        ∀ (Fset D : Set ν), Disjoint Fset D → Fset.ncard = h → D.ncard = d →
          ∃ β : D → ℕ, HasMultiLinearRepair C Fset D β ∧
            ∀ j : D, (β j : ℝ) ≤
              (1 + ε) * ((h : ℝ) * (Fintype.card α : ℝ)) / ((d - k + h : ℕ) : ℝ)) := by
  rfl

/-- Equivalence characterization of `PaperLib.InformationTheory.IsMultiEpsilonOptimalRepair`. -/
theorem isMultiEpsilonOptimalRepair_iff (C : LinearArrayCode F ν α) (k h d : ℕ) (ε : ℝ) :
    IsMultiEpsilonOptimalRepair C k h d ε ↔
      IsMDSArrayCode C k ∧ 1 ≤ h ∧ h ≤ Fintype.card ν - k ∧ 1 ≤ k ∧ k ≤ d ∧
        d + h ≤ Fintype.card ν ∧ 0 ≤ ε ∧
        ∀ (Fset D : Set ν), Disjoint Fset D → Fset.ncard = h → D.ncard = d →
          ∃ β : D → ℕ, HasMultiLinearRepair C Fset D β ∧
            ∀ j : D, (β j : ℝ) ≤
              (1 + ε) * ((h : ℝ) * (Fintype.card α : ℝ)) / ((d - k + h : ℕ) : ℝ) := by
  rw [isMultiEpsilonOptimalRepair_def]

/-- An `(n, k)` MDS array code `C : LinearArrayCode F ν α` has the **$(h, d)$ $\varepsilon$-optimal
help-by-transfer property** when any `h` failed nodes `Fset` can be linearly repaired from any `d`
helpers `D` while each helper `j ∈ D` accesses and transmits only a coordinate subset `S j ⊆ α` of
cardinality at most `(1 + ε) * h * Fintype.card α / (d - k + h)`. -/
def IsMultiEpsilonOptimalHBT (C : LinearArrayCode F ν α) (k h d : ℕ) (ε : ℝ) : Prop :=
  IsMDSArrayCode C k ∧ 1 ≤ h ∧ h ≤ Fintype.card ν - k ∧ 1 ≤ k ∧ k ≤ d ∧
    d + h ≤ Fintype.card ν ∧ 0 ≤ ε ∧
    ∀ (Fset D : Set ν), Disjoint Fset D → Fset.ncard = h → D.ncard = d →
      ∃ S : D → Set α, HasHelpByTransferRepair C Fset D S ∧
        ∀ j : D, ((S j).ncard : ℝ) ≤
          (1 + ε) * ((h : ℝ) * (Fintype.card α : ℝ)) / ((d - k + h : ℕ) : ℝ)

/-- Defining expansion of `PaperLib.InformationTheory.IsMultiEpsilonOptimalHBT`. -/
theorem isMultiEpsilonOptimalHBT_def (C : LinearArrayCode F ν α) (k h d : ℕ) (ε : ℝ) :
    IsMultiEpsilonOptimalHBT C k h d ε =
      (IsMDSArrayCode C k ∧ 1 ≤ h ∧ h ≤ Fintype.card ν - k ∧ 1 ≤ k ∧ k ≤ d ∧
        d + h ≤ Fintype.card ν ∧ 0 ≤ ε ∧
        ∀ (Fset D : Set ν), Disjoint Fset D → Fset.ncard = h → D.ncard = d →
          ∃ S : D → Set α, HasHelpByTransferRepair C Fset D S ∧
            ∀ j : D, ((S j).ncard : ℝ) ≤
              (1 + ε) * ((h : ℝ) * (Fintype.card α : ℝ)) / ((d - k + h : ℕ) : ℝ)) := by
  rfl

/-- Equivalence characterization of `PaperLib.InformationTheory.IsMultiEpsilonOptimalHBT`. -/
theorem isMultiEpsilonOptimalHBT_iff (C : LinearArrayCode F ν α) (k h d : ℕ) (ε : ℝ) :
    IsMultiEpsilonOptimalHBT C k h d ε ↔
      IsMDSArrayCode C k ∧ 1 ≤ h ∧ h ≤ Fintype.card ν - k ∧ 1 ≤ k ∧ k ≤ d ∧
        d + h ≤ Fintype.card ν ∧ 0 ≤ ε ∧
        ∀ (Fset D : Set ν), Disjoint Fset D → Fset.ncard = h → D.ncard = d →
          ∃ S : D → Set α, HasHelpByTransferRepair C Fset D S ∧
            ∀ j : D, ((S j).ncard : ℝ) ≤
              (1 + ε) * ((h : ℝ) * (Fintype.card α : ℝ)) / ((d - k + h : ℕ) : ℝ) := by
  rw [isMultiEpsilonOptimalHBT_def]

end EpsilonMSRDefs

/-! ### Structural relations and bridges to `IsMSRCode` -/

section Relations

variable {F ν α : Type*} [Field F] [Fintype ν] [Fintype α]

/-- An `ε`-MSR code is an MDS array code. -/
theorem IsEpsilonMSRCode.isMDSArrayCode {C : LinearArrayCode F ν α} {k d : ℕ} {ε : ℝ}
    (h : IsEpsilonMSRCode C k d ε) : IsMDSArrayCode C k := h.1

/-- An `ε`-MSR code with help-by-transfer is an MDS array code. -/
theorem IsEpsilonMSRHBTCode.isMDSArrayCode {C : LinearArrayCode F ν α} {k d : ℕ} {ε : ℝ}
    (h : IsEpsilonMSRHBTCode C k d ε) : IsMDSArrayCode C k := h.1

/-- A code with the `(h, d)` `ε`-optimal repair property is an MDS array code. -/
theorem IsMultiEpsilonOptimalRepair.isMDSArrayCode {C : LinearArrayCode F ν α} {k h d : ℕ}
    {ε : ℝ} (hopt : IsMultiEpsilonOptimalRepair C k h d ε) : IsMDSArrayCode C k := hopt.1

/-- A code with the `(h, d)` `ε`-optimal help-by-transfer property is an MDS array code. -/
theorem IsMultiEpsilonOptimalHBT.isMDSArrayCode {C : LinearArrayCode F ν α} {k h d : ℕ} {ε : ℝ}
    (hopt : IsMultiEpsilonOptimalHBT C k h d ε) : IsMDSArrayCode C k := hopt.1

/-- An `ε`-MSR code with the help-by-transfer property is in particular an `ε`-MSR code. -/
theorem IsEpsilonMSRHBTCode.isEpsilonMSRCode {C : LinearArrayCode F ν α} {k d : ℕ} {ε : ℝ}
    (h : IsEpsilonMSRHBTCode C k d ε) : IsEpsilonMSRCode C k d ε := by
  rcases h with ⟨hmds, hk, hkd, hdn, hε, hrep⟩
  refine ⟨hmds, hk, hkd, hdn, hε, fun j D hjD hD ↦ ?_⟩
  obtain ⟨S, hbt, hcard⟩ := hrep j D hjD hD
  exact ⟨fun i ↦ (S i).ncard, hbt.hasLinearRepair_singleton, hcard⟩

/-- A code with the `(h, d)` `ε`-optimal help-by-transfer property satisfies the `(h, d)`
`ε`-optimal repair property. -/
theorem IsMultiEpsilonOptimalHBT.isMultiEpsilonOptimalRepair {C : LinearArrayCode F ν α}
    {k h d : ℕ} {ε : ℝ} (hopt : IsMultiEpsilonOptimalHBT C k h d ε) :
    IsMultiEpsilonOptimalRepair C k h d ε := by
  rcases hopt with ⟨hmds, hh, hhr, hk, hkd, hdh, hε, hrep⟩
  refine ⟨hmds, hh, hhr, hk, hkd, hdh, hε, fun Fset D hdisj hF hD ↦ ?_⟩
  obtain ⟨S, hbt, hcard⟩ := hrep Fset D hdisj hF hD
  exact ⟨fun j ↦ (S j).ncard, hbt.hasMultiLinearRepair, hcard⟩

private lemma eps_bound_mono {ε₁ ε₂ x : ℝ} {m : ℕ} (hε : ε₁ ≤ ε₂) (hx : 0 ≤ x) (hm : 0 < m) :
    (1 + ε₁) * x / (m : ℝ) ≤ (1 + ε₂) * x / (m : ℝ) := by
  have hden : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hx) hden.le

/-- Monotonicity of `IsEpsilonMSRCode` in `ε`. -/
theorem IsEpsilonMSRCode.mono_eps {C : LinearArrayCode F ν α} {k d : ℕ} {ε₁ ε₂ : ℝ}
    (h : IsEpsilonMSRCode C k d ε₁) (hε : ε₁ ≤ ε₂) : IsEpsilonMSRCode C k d ε₂ := by
  rcases h with ⟨hmds, hk, hkd, hdn, hε₁, hrep⟩
  refine ⟨hmds, hk, hkd, hdn, hε₁.trans hε, fun j D hjD hD ↦ ?_⟩
  obtain ⟨β, hlin, hle⟩ := hrep j D hjD hD
  exact ⟨β, hlin, fun i ↦ (hle i).trans (eps_bound_mono hε (Nat.cast_nonneg _) (by omega))⟩

/-- Monotonicity of `IsEpsilonMSRHBTCode` in `ε`. -/
theorem IsEpsilonMSRHBTCode.mono_eps {C : LinearArrayCode F ν α} {k d : ℕ} {ε₁ ε₂ : ℝ}
    (h : IsEpsilonMSRHBTCode C k d ε₁) (hε : ε₁ ≤ ε₂) : IsEpsilonMSRHBTCode C k d ε₂ := by
  rcases h with ⟨hmds, hk, hkd, hdn, hε₁, hrep⟩
  refine ⟨hmds, hk, hkd, hdn, hε₁.trans hε, fun j D hjD hD ↦ ?_⟩
  obtain ⟨S, hbt, hle⟩ := hrep j D hjD hD
  exact ⟨S, hbt, fun i ↦ (hle i).trans (eps_bound_mono hε (Nat.cast_nonneg _) (by omega))⟩

/-- Monotonicity of `IsMultiEpsilonOptimalRepair` in `ε`. -/
theorem IsMultiEpsilonOptimalRepair.mono_eps {C : LinearArrayCode F ν α} {k h d : ℕ} {ε₁ ε₂ : ℝ}
    (hopt : IsMultiEpsilonOptimalRepair C k h d ε₁) (hε : ε₁ ≤ ε₂) :
    IsMultiEpsilonOptimalRepair C k h d ε₂ := by
  rcases hopt with ⟨hmds, hh, hhr, hk, hkd, hdh, hε₁, hrep⟩
  refine ⟨hmds, hh, hhr, hk, hkd, hdh, hε₁.trans hε, fun Fset D hdisj hF hD ↦ ?_⟩
  obtain ⟨β, hlin, hle⟩ := hrep Fset D hdisj hF hD
  exact ⟨β, hlin, fun j ↦ (hle j).trans (eps_bound_mono hε (by positivity) (by omega))⟩

/-- Monotonicity of `IsMultiEpsilonOptimalHBT` in `ε`. -/
theorem IsMultiEpsilonOptimalHBT.mono_eps {C : LinearArrayCode F ν α} {k h d : ℕ} {ε₁ ε₂ : ℝ}
    (hopt : IsMultiEpsilonOptimalHBT C k h d ε₁) (hε : ε₁ ≤ ε₂) :
    IsMultiEpsilonOptimalHBT C k h d ε₂ := by
  rcases hopt with ⟨hmds, hh, hhr, hk, hkd, hdh, hε₁, hrep⟩
  refine ⟨hmds, hh, hhr, hk, hkd, hdh, hε₁.trans hε, fun Fset D hdisj hF hD ↦ ?_⟩
  obtain ⟨S, hbt, hle⟩ := hrep Fset D hdisj hF hD
  exact ⟨S, hbt, fun j ↦ (hle j).trans (eps_bound_mono hε (by positivity) (by omega))⟩

/-- The `(1, d)` `ε`-optimal repair property coincides with being an `ε`-MSR code. -/
@[simp]
theorem isMultiEpsilonOptimalRepair_one_iff_isEpsilonMSRCode (C : LinearArrayCode F ν α)
    (k d : ℕ) (ε : ℝ) :
    IsMultiEpsilonOptimalRepair C k 1 d ε ↔ IsEpsilonMSRCode C k d ε := by
  rw [isMultiEpsilonOptimalRepair_iff, isEpsilonMSRCode_iff]
  constructor
  · rintro ⟨hmds, -, -, hk, hkd, hdn, hε, hrep⟩
    refine ⟨hmds, hk, hkd, hdn, hε, fun j D hjD hD ↦ ?_⟩
    obtain ⟨β, hlin, hle⟩ :=
      hrep {j} D (Set.disjoint_singleton_left.mpr hjD) (Set.ncard_singleton j) hD
    refine ⟨β, (hasMultiLinearRepair_singleton_iff C j D β).mp hlin, fun i ↦ ?_⟩
    simpa only [Nat.cast_one, one_mul] using hle i
  · rintro ⟨hmds, hk, hkd, hdn, hε, hrep⟩
    have hh_le : 1 ≤ Fintype.card ν - k := by omega
    refine ⟨hmds, le_rfl, hh_le, hk, hkd, hdn, hε, fun Fset D hdisj hF hD ↦ ?_⟩
    rw [Set.ncard_eq_one] at hF
    obtain ⟨j, rfl⟩ := hF
    have hjD : j ∉ D := Set.disjoint_singleton_left.mp hdisj
    obtain ⟨β, hlin, hle⟩ := hrep j D hjD hD
    refine ⟨β, (hasMultiLinearRepair_singleton_iff C j D β).mpr hlin, fun i ↦ ?_⟩
    simpa only [Nat.cast_one, one_mul] using hle i

/-- The `(1, d)` `ε`-optimal help-by-transfer property coincides with being an `ε`-MSR code with
the help-by-transfer property. -/
@[simp]
theorem isMultiEpsilonOptimalHBT_one_iff_isEpsilonMSRHBTCode (C : LinearArrayCode F ν α)
    (k d : ℕ) (ε : ℝ) :
    IsMultiEpsilonOptimalHBT C k 1 d ε ↔ IsEpsilonMSRHBTCode C k d ε := by
  rw [isMultiEpsilonOptimalHBT_iff, isEpsilonMSRHBTCode_iff]
  constructor
  · rintro ⟨hmds, -, -, hk, hkd, hdn, hε, hrep⟩
    refine ⟨hmds, hk, hkd, hdn, hε, fun j D hjD hD ↦ ?_⟩
    obtain ⟨S, hbt, hle⟩ := hrep {j} D (Set.disjoint_singleton_left.mpr hjD) (Set.ncard_singleton j)
      hD
    refine ⟨S, hbt, fun i ↦ ?_⟩
    simpa only [Nat.cast_one, one_mul] using hle i
  · rintro ⟨hmds, hk, hkd, hdn, hε, hrep⟩
    have hh_le : 1 ≤ Fintype.card ν - k := by omega
    refine ⟨hmds, le_rfl, hh_le, hk, hkd, hdn, hε, fun Fset D hdisj hF hD ↦ ?_⟩
    rw [Set.ncard_eq_one] at hF
    obtain ⟨j, rfl⟩ := hF
    have hjD : j ∉ D := Set.disjoint_singleton_left.mp hdisj
    obtain ⟨S, hbt, hle⟩ := hrep j D hjD hD
    refine ⟨S, hbt, fun i ↦ ?_⟩
    simpa only [Nat.cast_one, one_mul] using hle i

/-- A `0`-MSR code whose single-helper bandwidth `(d - k + 1)` divides `Fintype.card α` is an
optimal MSR code (`TauCeti.IsMSRCode C k d`). -/
theorem IsEpsilonMSRCode.isMSRCode_of_zero_of_dvd {C : LinearArrayCode F ν α} {k d : ℕ}
    (h : IsEpsilonMSRCode C k d 0) (hdvd : (d - k + 1) ∣ Fintype.card α) :
    IsMSRCode C k d := by
  classical
  rcases h with ⟨hmds, hk, hkd, hdn, -, hrep⟩
  have hdiv : (d - k + 1) ∣ d * Fintype.card α := dvd_mul_of_dvd_right hdvd d
  refine ⟨hmds, hk, hkd, hdn, hdiv, fun j D hjD hD ↦ ?_⟩
  obtain ⟨β, hlin, hle⟩ := hrep j D hjD hD
  let instD : Fintype D := Fintype.ofFinite D
  have hcut := hmds.linear_cutSet_bound hk hD hkd hlin
  have hm_pos : (0 : ℝ) < ((d - k + 1 : ℕ) : ℝ) := by positivity
  have hle_nat : ∀ i : D, (d - k + 1) * β i ≤ Fintype.card α := fun i ↦ by
    have hi := hle i
    rw [add_zero, one_mul, le_div_iff₀ hm_pos] at hi
    exact_mod_cast (mul_comm ((d - k + 1 : ℕ) : ℝ) (β i : ℝ)).symm ▸ hi
  have hsum_le : (d - k + 1) * ∑ i : D, β i ≤ d * Fintype.card α := by
    rw [Finset.mul_sum]
    have hcardD : Fintype.card D = d := by rwa [Set.fintypeCard_eq_ncard]
    calc
      ∑ i : D, (d - k + 1) * β i ≤ ∑ _i : D, Fintype.card α :=
        Finset.sum_le_sum fun i _ ↦ hle_nat i
      _ = d * Fintype.card α := by rw [Finset.sum_const, Finset.card_univ, hcardD, smul_eq_mul]
  refine ⟨β, hlin, ?_⟩
  rw [finsum_eq_sum_of_fintype]
  exact le_antisymm hsum_le hcut

/-- For the boundary case `(h = Fintype.card ν - k, d = k)`, every `(n, k)` MDS array code with
`1 ≤ k < Fintype.card ν` automatically satisfies the `(h, d)` `ε`-optimal help-by-transfer
property for all `ε ≥ 0` by downloading full contents from any `k` helpers. -/
theorem IsMDSArrayCode.isMultiEpsilonOptimalHBT_top {C : LinearArrayCode F ν α} {k : ℕ}
    (hmds : IsMDSArrayCode C k) (hk : 1 ≤ k) (hkn : k + 1 ≤ Fintype.card ν)
    {ε : ℝ} (hε : 0 ≤ ε) :
    IsMultiEpsilonOptimalHBT C k (Fintype.card ν - k) k ε := by
  classical
  refine ⟨hmds, by omega, le_rfl, hk, le_rfl, by omega, hε, fun Fset D _ _ hD ↦ ?_⟩
  let S : D → Set α := fun _ ↦ Set.univ
  let dec : (∀ j : D, S j → F) →ₗ[F] C :=
    { toFun := fun m ↦ (hmds.equiv hD).symm (fun j a ↦ m j ⟨a, Set.mem_univ a⟩)
      map_add' := fun m₁ m₂ ↦ by
        rw [← map_add]; congr
      map_smul' := fun r m ↦ by
        rw [← map_smul]; congr }
  let recover : (∀ j : D, S j → F) →ₗ[F] (Fset → α → F) :=
    { toFun := fun m i ↦ (dec m).val i.val
      map_add' := fun m₁ m₂ ↦ by
        ext i a
        change ((dec (m₁ + m₂)).val i.val a) = (dec m₁).val i.val a + (dec m₂).val i.val a
        rw [map_add]; rfl
      map_smul' := fun r m ↦ by
        ext i a
        change ((dec (r • m)).val i.val a) = r * (dec m).val i.val a
        rw [map_smul]; rfl }
  refine ⟨S, ⟨‹_›, recover, fun c hc ↦ ?_⟩, fun j ↦ ?_⟩
  · have hdec : dec (fun j a ↦ c j.val a.val) = ⟨c, hc⟩ := by
      change (hmds.equiv hD).symm (hmds.equiv hD ⟨c, hc⟩) = ⟨c, hc⟩
      exact (hmds.equiv hD).symm_apply_apply ⟨c, hc⟩
    ext i a
    change (dec (fun j a ↦ c j.val a.val)).val i.val a = c i.val a
    rw [hdec]
  · have hS : (S j).ncard = Fintype.card α := by simp [S, Set.ncard_univ, Nat.card_eq_fintype_card]
    have hh_pos : (0 : ℝ) < ((Fintype.card ν - k : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < Fintype.card ν - k)
    have hkk : ((k - k + (Fintype.card ν - k) : ℕ) : ℝ) = ((Fintype.card ν - k : ℕ) : ℝ) := by
      rw [Nat.sub_self, zero_add]
    rw [hS, hkk, mul_div_assoc, mul_div_cancel_left₀ _ hh_pos.ne']
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)

end Relations

/-! ### Concrete positive and negative witnesses -/

section Witnesses

/-- Positive intended-domain witness: over every field `F`, the `(3, 1)` repetition array code of
subpacketization `2` is a `0`-MSR code with the help-by-transfer property (for `d = 2` helpers), and
hence an `ε`-MSR code with help-by-transfer for every `ε ≥ 0`. -/
theorem exists_isEpsilonMSRHBTCode_fin_three_fin_two (F : Type*) [Field F] :
    ∃ C : LinearArrayCode F (Fin 3) (Fin 2),
      C ≠ ⊥ ∧ C ≠ ⊤ ∧ IsEpsilonMSRHBTCode C 1 2 0 := by
  classical
  let repMap : (Fin 2 → F) →ₗ[F] (Fin 3 → (Fin 2 → F)) :=
    { toFun := fun v _ ↦ v, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let C : LinearArrayCode F (Fin 3) (Fin 2) := LinearMap.range repMap
  have hne_bot : C ≠ ⊥ := by
    intro h
    have hmem : (fun (_ : Fin 3) (_ : Fin 2) ↦ (1 : F)) ∈ C := ⟨fun _ ↦ 1, rfl⟩
    rw [h, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrFun (congrFun hmem 0) 0)
  have hne_top : C ≠ ⊤ := by
    intro h
    have hx : (fun (i : Fin 3) (_ : Fin 2) ↦ if i = 0 then (1 : F) else 0) ∈ C :=
      h ▸ Submodule.mem_top
    obtain ⟨v, hv⟩ := hx
    exact one_ne_zero ((congrFun (congrFun hv 0) 0).symm.trans (congrFun (congrFun hv 1) 0))
  have hmds : IsMDSArrayCode C 1 := by
    refine ⟨by simp, fun s hs ↦ ?_⟩
    rw [Set.ncard_eq_one] at hs
    obtain ⟨i₀, rfl⟩ := hs
    refine ⟨?_, fun w ↦ ⟨⟨repMap (w ⟨i₀, rfl⟩), ⟨w ⟨i₀, rfl⟩, rfl⟩⟩, ?_⟩⟩
    · rintro ⟨_, v₁, rfl⟩ ⟨_, v₂, rfl⟩ heq
      obtain rfl : v₁ = v₂ := congrFun heq ⟨i₀, rfl⟩
      rfl
    · ext j a
      obtain rfl : j = ⟨i₀, rfl⟩ := Subsingleton.elim _ _
      rfl
  refine ⟨C, hne_bot, hne_top, hmds, le_rfl, by decide, by decide, le_rfl, fun j D hjD hD ↦ ?_⟩
  have hcardD : @Fintype.card D (Fintype.ofFinite D) = 2 := by
    rwa [@Set.fintypeCard_eq_ncard _ D (Fintype.ofFinite D)]
  let e : D ≃ Fin 2 := @Fintype.equivFinOfCardEq D (Fintype.ofFinite D) 2 hcardD
  let S : D → Set (Fin 2) := fun i ↦ {e i}
  let recover : (∀ i : D, S i → F) →ₗ[F] (({j} : Set (Fin 3)) → Fin 2 → F) :=
    { toFun := fun m _ a ↦ m (e.symm a) ⟨a, by simp [S]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨S, ⟨Set.disjoint_singleton_left.mpr hjD, recover, fun c hc ↦ ?_⟩, fun i ↦ ?_⟩
  · rcases hc with ⟨v, rfl⟩
    ext _ a
    rfl
  · simp [S, Set.ncard_singleton, Fintype.card_fin]

/-- Negative non-tautology witness: over every field `F`, there exists a `(4, 2)` MDS array code
of subpacketization `3` (`C ≠ ⊥` and `C ≠ ⊤`) that fails to be an `ε`-MSR code for `d = 3` and
`ε = 1 / 4` (showing `IsMDSArrayCode` does not imply `IsEpsilonMSRCode`). -/
theorem exists_isMDSArrayCode_not_isEpsilonMSRCode (F : Type*) [Field F] :
    ∃ C : LinearArrayCode F (Fin 4) (Fin 3),
      C ≠ ⊥ ∧ C ≠ ⊤ ∧ IsMDSArrayCode C 2 ∧ ¬ IsEpsilonMSRCode C 2 3 (1 / 4) := by
  obtain ⟨C, hne_bot, hne_top, hmds, -⟩ := exists_isMDSArrayCode_not_isMSRCode F
  refine ⟨C, hne_bot, hne_top, hmds, fun heps ↦ ?_⟩
  rcases heps with ⟨-, -, -, -, -, hrep⟩
  have h0D : (0 : Fin 4) ∉ ({1, 2, 3} : Set (Fin 4)) := by decide
  have hDcard : ({1, 2, 3} : Set (Fin 4)).ncard = 3 := by
    rw [show ({1, 2, 3} : Set (Fin 4)) = ↑({1, 2, 3} : Finset (Fin 4)) by simp,
      Set.ncard_coe_finset]
    decide
  obtain ⟨β, hlin, hle⟩ := hrep 0 {1, 2, 3} h0D hDcard
  classical
  let instD : Fintype ({1, 2, 3} : Set (Fin 4)) := Fintype.ofFinite _
  have hcut := hmds.linear_cutSet_bound (hk := by decide) hDcard (hkd := by decide) hlin
  have hβ_le : ∀ i : ({1, 2, 3} : Set (Fin 4)), β i ≤ 1 := fun i ↦ by
    have hi := hle i
    rw [Fintype.card_fin] at hi
    norm_num at hi
    have hi' : (β i : ℝ) < 2 := hi.trans_lt (by norm_num)
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hi')
  have hsum : ∑ i : ({1, 2, 3} : Set (Fin 4)), β i ≤ 3 := by
    calc
      ∑ i : ({1, 2, 3} : Set (Fin 4)), β i ≤ ∑ _i : ({1, 2, 3} : Set (Fin 4)), 1 :=
        Finset.sum_le_sum fun i _ ↦ hβ_le i
      _ = ({1, 2, 3} : Set (Fin 4)).ncard := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Set.fintypeCard_eq_ncard]
      _ = 3 := hDcard
  rw [Fintype.card_fin] at hcut
  omega

/-- Negative non-tautology witness separating linear repair from help-by-transfer: over every field
`F`, there exists a linear array code on `Fin 2` nodes with subpacketization `2` admitting a
`1`-symbol linear repair of node `0` from node `1` (`HasLinearRepair`), yet admitting no
`1`-coordinate help-by-transfer repair (`HasHelpByTransferRepair`). -/
theorem exists_hasLinearRepair_not_hasHelpByTransferRepair (F : Type*) [Field F] :
    ∃ C : LinearArrayCode F (Fin 2) (Fin 2),
      HasLinearRepair C 0 {1} (fun _ ↦ 1) ∧
      ∀ S : ({1} : Set (Fin 2)) → Set (Fin 2),
        (S ⟨1, Set.mem_singleton 1⟩).ncard ≤ 1 → ¬ HasHelpByTransferRepair C {0} {1} S := by
  let enc : (F × F) →ₗ[F] (Fin 2 → (Fin 2 → F)) :=
    { toFun := fun p i a ↦
        if i = 0 then (if a = 0 then p.1 else 0)
        else (if a = 0 then p.2 else p.1 - p.2)
      map_add' := fun p q ↦ by
        ext i a
        fin_cases i <;> fin_cases a <;> simp [add_sub_add_comm]
      map_smul' := fun r p ↦ by
        ext i a
        fin_cases i <;> fin_cases a <;> simp [mul_sub] }
  let C : LinearArrayCode F (Fin 2) (Fin 2) := LinearMap.range enc
  refine ⟨C, ?_, ?_⟩
  · refine ⟨by decide, ?_, ?_, ?_⟩
    · exact fun _ ↦
        { toFun := fun v _ ↦ v 0 + v 1
          map_add' := fun v w ↦ by ext _; simp only [Pi.add_apply]; ring
          map_smul' := fun r v ↦ by
            ext _; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    · exact
        { toFun := fun m a ↦ if a = 0 then m ⟨1, Set.mem_singleton 1⟩ 0 else 0
          map_add' := fun _ _ ↦ by ext a; fin_cases a <;> simp
          map_smul' := fun _ _ ↦ by ext a; fin_cases a <;> simp }
    · rintro c ⟨p, rfl⟩
      ext a
      fin_cases a <;> simp [enc]
  · rintro S hScard ⟨-, recover, hrec⟩
    have hcontra : ∀ b : F,
        (∀ a ∈ S ⟨1, Set.mem_singleton 1⟩, enc (0, b) 1 a = enc (1, 1) 1 a) → False := by
      intro b hagree
      have hsame : (fun (j : ({1} : Set (Fin 2))) (a : S j) ↦ enc (0, b) j.val a.val) =
          (fun (j : ({1} : Set (Fin 2))) (a : S j) ↦ enc (1, 1) j.val a.val) := by
        ext ⟨j, hj⟩ ⟨a, ha⟩
        obtain rfl : j = 1 := hj
        exact hagree a ha
      have h12 : enc (0, b) 0 0 = enc (1, 1) 0 0 := by
        have r1 := congrFun (congrFun (hrec (enc (0, b)) ⟨(0, b), rfl⟩) ⟨0, Set.mem_singleton 0⟩) 0
        have r2 := congrFun (congrFun (hrec (enc (1, 1)) ⟨(1, 1), rfl⟩) ⟨0, Set.mem_singleton 0⟩) 0
        rw [← r1, ← r2, hsame]
      simp [enc] at h12
    by_cases h0 : (0 : Fin 2) ∈ S ⟨1, Set.mem_singleton 1⟩
    · have h1 : (1 : Fin 2) ∉ S ⟨1, Set.mem_singleton 1⟩ := fun h1 ↦ by
        have hpair : ({0, 1} : Set (Fin 2)) ⊆ S ⟨1, Set.mem_singleton 1⟩ := by
          rintro x (rfl | rfl) <;> assumption
        have hle := Set.ncard_le_ncard hpair (Set.toFinite _)
        have h2 : ({0, 1} : Set (Fin 2)).ncard = 2 := by
          rw [show ({0, 1} : Set (Fin 2)) = ↑({0, 1} : Finset (Fin 2)) by simp,
            Set.ncard_coe_finset]
          decide
        omega
      refine hcontra 1 fun a ha ↦ ?_
      fin_cases a
      · simp [enc]
      · exact absurd ha h1
    · refine hcontra 0 fun a ha ↦ ?_
      fin_cases a
      · exact absurd ha h0
      · simp [enc]

end Witnesses

end PaperLib.InformationTheory
