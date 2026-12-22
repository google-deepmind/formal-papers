/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.ComplementClosure
public import PaperLib.Analysis.AnalyticOMinimality.ExpansionBridge.Pfaffian

import PaperLib.Analysis.AnalyticOMinimality.RestrictedAnalytic

/-!
# Proof of Speissegger's Pfaffian Closure Theorem

Completes the pure-proof under standard Lean axioms of Speissegger's Pfaffian closure theorem
(`Real.speissegger_pfaffianClosure_proof`):
1. `pfaffianStep D`: the one-step o-minimal expansion of `D` whose `n`-ary definable sets are
   `{A | IsProjOpenCompact D (OMinimalStructure.squashPi '' A)}`, expanding `D` and containing all
   Rolle leaves of `D`-definable nowhere-vanishing `C¹` 1-forms.
2. `pfaffianChain D` and `pfaffianUnion D`: the countable union `⋃ k, pfaffianStep^[k] D`, which
   is a Pfaffian-closed o-minimal expansion of `D`.
3. `pfaffianClosureMin D`: the intersection of all Pfaffian-closed o-minimal expansions of `D`,
   witnessing `D.IsPfaffianClosureOf (pfaffianClosureMin D)`.
-/

@[expose] public section

open Filter Set Topology

namespace Real

private lemma sp_squashPi_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    OMinimalStructure.squashPi x i = OMinimalStructure.squash (x i) := rfl

private lemma sp_unsquashPi_apply {n : ℕ} (u : Fin n → ℝ) (i : Fin n) :
    OMinimalStructure.unsquashPi u i = OMinimalStructure.unsquash (u i) := rfl

private lemma sp_splitLeft_apply {p n : ℕ} (z : Fin (p + n) → ℝ) (i : Fin p) :
    OMinimalStructure.splitLeft (p := p) (n := n) z i = z (Fin.castAdd n i) := rfl

private lemma sp_splitRight_apply {p n : ℕ} (z : Fin (p + n) → ℝ) (j : Fin n) :
    OMinimalStructure.splitRight (p := p) (n := n) z j = z (Fin.natAdd p j) := rfl

private lemma squashPi_injective {n : ℕ} :
    Function.Injective (OMinimalStructure.squashPi (n := n)) := fun x y h ↦ by
  have h' := congrArg OMinimalStructure.unsquashPi h
  simpa only [OMinimalStructure.unsquashPi_squashPi] using h'

private lemma isProjOpenCompact_squashPi_of_isDefinable {D : OMinimalStructure} {n : ℕ}
    {A : Set (Fin n → ℝ)} (hA : D.IsDefinable A) :
    IsProjOpenCompact D (OMinimalStructure.squashPi '' A) :=
  IsProjOpenCompact.of_definable_subset_closedCube
    (OMinimalStructure.IsDefinable.image_map (OMinimalStructure.IsDefinableMap.squashPi D n)
      hA (Set.subset_univ A))
    (by rintro _ ⟨x, _, rfl⟩; exact squashPi_mem_closedCube x)

/-! ### 1. One-Step Pfaffian Expansion `pfaffianStep D` -/

/-- One-step Speissegger expansion of `D`: `A ⊆ ℝ^n` is definable iff `squashPi '' A ∈ ℰ_n(D)`. -/
noncomputable def pfaffianStep (D : OMinimalStructure) : OMinimalStructure :=
  ⟨fun n ↦ {A : Set (Fin n → ℝ) | IsProjOpenCompact D (OMinimalStructure.squashPi '' A)}, by
    rw [isOMinimalCollection_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- (1) Empty set
      intro n
      change IsProjOpenCompact D (OMinimalStructure.squashPi '' (∅ : Set (Fin n → ℝ)))
      rw [Set.image_empty]
      exact IsProjOpenCompact.empty D n
    · -- (2) Complements
      intro n A hA
      change IsProjOpenCompact D (OMinimalStructure.squashPi '' A) at hA
      change IsProjOpenCompact D (OMinimalStructure.squashPi '' Aᶜ)
      have hEq : OMinimalStructure.squashPi '' Aᶜ =
          (closedCube n \ (OMinimalStructure.squashPi '' A)) ∩ OMinimalStructure.unitCube n := by
        ext u
        simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_sdiff]
        constructor
        · rintro ⟨x, hxA, rfl⟩
          refine ⟨⟨squashPi_mem_closedCube x, ?_⟩, OMinimalStructure.squashPi_mem_unitCube x⟩
          rintro ⟨y, hyA, hyx⟩
          exact hxA (squashPi_injective hyx ▸ hyA)
        · rintro ⟨⟨_, hu_not⟩, hu_unit⟩
          refine ⟨OMinimalStructure.unsquashPi u, ?_, OMinimalStructure.squashPi_unsquashPi hu_unit⟩
          intro hmem
          exact hu_not ⟨OMinimalStructure.unsquashPi u, hmem,
            OMinimalStructure.squashPi_unsquashPi hu_unit⟩
      rw [hEq]
      exact hA.compl.inter_open_definable
        (OMinimalStructure.IsDefinable.unitCube D n) (OMinimalStructure.isOpen_unitCube n)
    · -- (3) Unions
      intro n A B hA hB
      change IsProjOpenCompact D (OMinimalStructure.squashPi '' A) at hA
      change IsProjOpenCompact D (OMinimalStructure.squashPi '' B) at hB
      change IsProjOpenCompact D (OMinimalStructure.squashPi '' (A ∪ B))
      rw [Set.image_union]
      exact hA.union hB
    · -- (4) Right cylinder `{z | Fin.init z ∈ A}`
      intro n A hA
      change IsProjOpenCompact D (OMinimalStructure.squashPi '' A) at hA
      change IsProjOpenCompact D
        (OMinimalStructure.squashPi '' {z : Fin (n + 1) → ℝ | Fin.init z ∈ A})
      have hCube1 : IsProjOpenCompact D (OMinimalStructure.unitCube 1) :=
        IsProjOpenCompact.of_definable_subset_closedCube
          (OMinimalStructure.IsDefinable.unitCube D 1) (unitCube_subset_closedCube 1)
      have hprod := hA.prod_append hCube1
      have hEq : {w : Fin (n + 1) → ℝ |
            OMinimalStructure.splitLeft (p := n) (n := 1) w ∈ OMinimalStructure.squashPi '' A ∧
            OMinimalStructure.splitRight (p := n) (n := 1) w ∈ OMinimalStructure.unitCube 1} =
          OMinimalStructure.squashPi '' {z : Fin (n + 1) → ℝ | Fin.init z ∈ A} := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_image]
        constructor
        · rintro ⟨⟨x, hxA, hxL⟩, hwR⟩
          let z : Fin (n + 1) → ℝ :=
            Fin.snoc x (OMinimalStructure.unsquash (w (Fin.last n)))
          refine ⟨z, by simpa [z] using hxA, ?_⟩
          ext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · have h0 := congrFun (OMinimalStructure.squashPi_unsquashPi hwR) (0 : Fin 1)
            have hlast : Fin.natAdd n (0 : Fin 1) = Fin.last n := by ext; simp
            simpa [z, sp_squashPi_apply, sp_unsquashPi_apply, sp_splitRight_apply, hlast] using h0
          · have hj := congrFun hxL j
            have hcs : Fin.castAdd 1 j = j.castSucc := rfl
            simpa [z, sp_squashPi_apply, sp_splitLeft_apply, hcs] using hj
        · rintro ⟨z, hzA, rfl⟩
          refine ⟨⟨Fin.init z, hzA, ?_⟩, ?_⟩
          · ext j
            rfl
          · have hR : OMinimalStructure.splitRight (p := n) (n := 1)
                (OMinimalStructure.squashPi z) =
                OMinimalStructure.squashPi (fun _ : Fin 1 ↦ z (Fin.last n)) := by
              ext a
              have ha0 : a = 0 := Subsingleton.elim a 0
              subst ha0
              have hlast : Fin.natAdd n (0 : Fin 1) = Fin.last n := by ext; simp
              simp [sp_squashPi_apply, sp_splitRight_apply, hlast]
            rw [hR]
            exact OMinimalStructure.squashPi_mem_unitCube _
      rwa [hEq] at hprod
    · -- (5) Left cylinder `{z | (fun i ↦ z i.succ) ∈ A}`
      intro n A hA
      change IsProjOpenCompact D (OMinimalStructure.squashPi '' A) at hA
      change IsProjOpenCompact D
        (OMinimalStructure.squashPi '' {z : Fin (n + 1) → ℝ | (fun i ↦ z i.succ) ∈ A})
      have hCube1 : IsProjOpenCompact D (OMinimalStructure.unitCube 1) :=
        IsProjOpenCompact.of_definable_subset_closedCube
          (OMinimalStructure.IsDefinable.unitCube D 1) (unitCube_subset_closedCube 1)
      have hcast := (hCube1.prod_append hA).cast_dim (Nat.add_comm 1 n)
      have hEq : {u : Fin (n + 1) → ℝ |
            u ∘ Fin.cast (Nat.add_comm 1 n) ∈
              {w : Fin (1 + n) → ℝ |
                OMinimalStructure.splitLeft (p := 1) (n := n) w ∈ OMinimalStructure.unitCube 1 ∧
                OMinimalStructure.splitRight (p := 1) (n := n) w ∈
                  OMinimalStructure.squashPi '' A}} =
          OMinimalStructure.squashPi '' {z : Fin (n + 1) → ℝ | (fun i ↦ z i.succ) ∈ A} := by
        ext u
        simp only [Set.mem_ofPred_eq, Set.mem_image]
        have hc0 : Fin.cast (Nat.add_comm 1 n) (Fin.castAdd n (0 : Fin 1)) = (0 : Fin (n + 1)) := by
          ext; simp
        have hci : ∀ i : Fin n,
            Fin.cast (Nat.add_comm 1 n) (Fin.natAdd 1 i) = i.succ := fun i ↦ by
          ext; simp
        constructor
        · rintro ⟨huL, x, hxA, hxR⟩
          let z : Fin (n + 1) → ℝ := Fin.cons (OMinimalStructure.unsquash (u 0)) x
          refine ⟨z, by simpa [z] using hxA, ?_⟩
          ext i
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · have h0 := congrFun (OMinimalStructure.squashPi_unsquashPi huL) (0 : Fin 1)
            simpa [z, sp_squashPi_apply, sp_unsquashPi_apply, sp_splitLeft_apply, hc0] using h0
          · have hj := congrFun hxR j
            simpa [z, sp_squashPi_apply, sp_splitRight_apply, hci j] using hj
        · rintro ⟨z, hzA, rfl⟩
          refine ⟨?_, fun i ↦ z i.succ, hzA, ?_⟩
          · have hL : OMinimalStructure.splitLeft (p := 1) (n := n)
                (OMinimalStructure.squashPi z ∘ Fin.cast (Nat.add_comm 1 n)) =
                OMinimalStructure.squashPi (fun _ : Fin 1 ↦ z 0) := by
              ext a
              have ha0 : a = 0 := Subsingleton.elim a 0
              subst ha0
              simp [sp_squashPi_apply, sp_splitLeft_apply, hc0]
            rw [hL]
            exact OMinimalStructure.squashPi_mem_unitCube _
          · ext j
            simp [sp_squashPi_apply, sp_splitRight_apply, hci j]
      rwa [hEq] at hcast
    · -- (6) Existential projection `{x | ∃ t, Fin.snoc x t ∈ A}`
      intro n A hA
      change IsProjOpenCompact D (OMinimalStructure.squashPi '' A) at hA
      change IsProjOpenCompact D
        (OMinimalStructure.squashPi '' {x : Fin n → ℝ | ∃ t : ℝ, Fin.snoc x t ∈ A})
      have hEq : OMinimalStructure.squashPi '' {x : Fin n → ℝ | ∃ t : ℝ, Fin.snoc x t ∈ A} =
          Fin.init '' (OMinimalStructure.squashPi '' A) := by
        ext u
        simp only [Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨x, ⟨t, hxt⟩, rfl⟩
          refine ⟨OMinimalStructure.squashPi (Fin.snoc x t), ⟨Fin.snoc x t, hxt, rfl⟩, ?_⟩
          ext i
          simp [sp_squashPi_apply, Fin.init]
        · rintro ⟨_, ⟨z, hzA, rfl⟩, rfl⟩
          refine ⟨Fin.init z, ⟨z (Fin.last n), by simpa using hzA⟩, ?_⟩
          ext i
          simp [sp_squashPi_apply, Fin.init]
      rw [hEq]
      exact hA.proj_init
    · -- (7) Strict coordinate order `<`
      intro n i j
      change IsProjOpenCompact D (OMinimalStructure.squashPi '' {x : Fin n → ℝ | x i < x j})
      exact isProjOpenCompact_squashPi_of_isDefinable (OMinimalStructure.IsDefinable.lt_coord D i j)
    · -- (8) Polynomial zero sets
      intro n P
      change IsProjOpenCompact D
        (OMinimalStructure.squashPi '' {x : Fin n → ℝ | MvPolynomial.eval x P = 0})
      exact isProjOpenCompact_squashPi_of_isDefinable (OMinimalStructure.IsDefinable.poly_zero D P)
    · -- (9) 1D o-minimality via bounded connected components
      intro A hA
      change IsProjOpenCompact D (OMinimalStructure.squashPi '' A) at hA
      let X : Set (Fin 1 → ℝ) := OMinimalStructure.squashPi '' A
      let T : Set ℝ := {t : ℝ | ![t] ∈ A}
      obtain ⟨_, s, _, _, hs_cov⟩ := hA.hasBoundedComponents
      let φ : ℝ → Fin 1 → ℝ := fun t ↦ OMinimalStructure.squashPi ![t]
      let ψ : (Fin 1 → ℝ) → ℝ := fun u ↦ OMinimalStructure.unsquashPi u 0
      have hψφ : ∀ t : ℝ, ψ (φ t) = t := fun t ↦ by
        simp [ψ, φ, OMinimalStructure.unsquashPi_squashPi]
      have hφ_mem : ∀ t ∈ T, φ t ∈ X := fun t ht ↦ ⟨![t], ht, rfl⟩
      have hX_unit : X ⊆ OMinimalStructure.unitCube 1 := by
        rintro _ ⟨v, _, rfl⟩
        exact OMinimalStructure.squashPi_mem_unitCube v
      have hψ_img : ψ '' X ⊆ T := by
        rintro _ ⟨_, ⟨v, hvA, rfl⟩, rfl⟩
        have hveq : ![ψ (OMinimalStructure.squashPi v)] = v := by
          ext i; fin_cases i
          simp [ψ, OMinimalStructure.unsquashPi_squashPi]
        change ![ψ (OMinimalStructure.squashPi v)] ∈ A
        rwa [hveq]
      have hψ_cont : ContinuousOn ψ (OMinimalStructure.unitCube 1) :=
        (continuous_apply (0 : Fin 1)).continuousOn.comp
          (OMinimalStructure.contDiffOn_unsquashPi 1).continuousOn (fun _ _ ↦ Set.mem_univ _)
      have hfin : (connectedComponentIn T '' T).Finite := by
        refine (s.finite_toSet.image (fun p ↦ connectedComponentIn T (ψ p))).subset ?_
        rintro _ ⟨t, htT, rfl⟩
        obtain ⟨p, hps, hp_conn⟩ := hs_cov (φ t) (hφ_mem t htT)
        have hC_sub_unit : connectedComponentIn X (φ t) ⊆ OMinimalStructure.unitCube 1 :=
          (connectedComponentIn_subset X (φ t)).trans hX_unit
        have hImg_conn : IsPreconnected (ψ '' connectedComponentIn X (φ t)) :=
          isPreconnected_connectedComponentIn.image ψ (hψ_cont.mono hC_sub_unit)
        have hImg_sub : ψ '' connectedComponentIn X (φ t) ⊆ T :=
          (Set.image_mono (connectedComponentIn_subset X (φ t))).trans hψ_img
        have ht_in : t ∈ ψ '' connectedComponentIn X (φ t) :=
          ⟨φ t, mem_connectedComponentIn (hφ_mem t htT), hψφ t⟩
        have hp_in : ψ p ∈ ψ '' connectedComponentIn X (φ t) := ⟨p, hp_conn, rfl⟩
        have hp_mem_comp : ψ p ∈ connectedComponentIn T t :=
          hImg_conn.subset_connectedComponentIn ht_in hImg_sub hp_in
        exact ⟨p, hps, (connectedComponentIn_eq hp_mem_comp).symm⟩
      exact Set.isFiniteUnionOfPointsAndIntervals_iff_finite_connectedComponentIn.mpr hfin⟩

/-- Characterization of definability in `pfaffianStep D`. -/
@[simp] theorem mem_pfaffianStep_definableSets_iff {D : OMinimalStructure} {n : ℕ}
    {A : Set (Fin n → ℝ)} :
    A ∈ (pfaffianStep D).definableSets n ↔
      IsProjOpenCompact D (OMinimalStructure.squashPi '' A) :=
  Iff.rfl

/-- `pfaffianStep D` expands `D`. -/
theorem le_pfaffianStep (D : OMinimalStructure) : D ≤ pfaffianStep D := by
  rw [OMinimalStructure.le_iff]
  intro n A hA
  exact isProjOpenCompact_squashPi_of_isDefinable hA

/-- Every Rolle leaf of a `D`-definable nowhere-vanishing `C¹` 1-form is definable in
`pfaffianStep D`. -/
theorem isDefinable_rolleLeaf_pfaffianStep {D : OMinimalStructure} {n : ℕ}
    {U L : Set (Fin n → ℝ)} {a : (Fin n → ℝ) → (Fin n → ℝ)}
    (hU_open : IsOpen U) (hU_def : D.IsDefinable U) (ha_c1 : ContDiffOn ℝ 1 a U)
    (ha_def : D.IsDefinableMap U a) (ha_nz : ∀ x ∈ U, a x ≠ 0) (hL : IsRolleLeaf U a L) :
    (pfaffianStep D).IsDefinable L :=
  IsProjOpenCompact.of_squashPi_rolleLeaf hU_def hU_open ha_def ha_c1 ha_nz hL

/-! ### 2. Countable Pfaffian Chain and Pfaffian-Closed Union -/

/-- Iterated one-step Pfaffian expansions `pfaffianStep^[k] D`. -/
noncomputable def pfaffianChain (D : OMinimalStructure) : ℕ → OMinimalStructure
  | 0 => D
  | k + 1 => pfaffianStep (pfaffianChain D k)

/-- Base stage of `pfaffianChain`. -/
@[simp] theorem pfaffianChain_zero (D : OMinimalStructure) : pfaffianChain D 0 = D := rfl

/-- Successor stage of `pfaffianChain`. -/
@[simp] theorem pfaffianChain_succ (D : OMinimalStructure) (k : ℕ) :
    pfaffianChain D (k + 1) = pfaffianStep (pfaffianChain D k) := rfl

/-- The Pfaffian chain `pfaffianChain D` is monotone in the iteration index. -/
theorem pfaffianChain_mono (D : OMinimalStructure) : Monotone (pfaffianChain D) :=
  monotone_nat_of_le_succ fun k ↦ le_pfaffianStep (pfaffianChain D k)

/-- The countable union of `pfaffianChain D`, forming a Pfaffian-closed o-minimal expansion of `D`.
-/
noncomputable def pfaffianUnion (D : OMinimalStructure) : OMinimalStructure :=
  ⟨fun n ↦ ⋃ k : ℕ, (pfaffianChain D k).definableSets n, by
    rw [isOMinimalCollection_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n
      exact Set.mem_iUnion.mpr ⟨0, OMinimalStructure.IsDefinable.empty D n⟩
    · intro n A hA
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hA
      exact Set.mem_iUnion.mpr ⟨k, (pfaffianChain D k).property.2.1 n A hk⟩
    · intro n A B hA hB
      obtain ⟨k₁, hk₁⟩ := Set.mem_iUnion.mp hA
      obtain ⟨k₂, hk₂⟩ := Set.mem_iUnion.mp hB
      have h1 : (pfaffianChain D (max k₁ k₂)).IsDefinable A :=
        (OMinimalStructure.le_iff.mp (pfaffianChain_mono D (le_max_left k₁ k₂))) n A hk₁
      have h2 : (pfaffianChain D (max k₁ k₂)).IsDefinable B :=
        (OMinimalStructure.le_iff.mp (pfaffianChain_mono D (le_max_right k₁ k₂))) n B hk₂
      exact Set.mem_iUnion.mpr ⟨max k₁ k₂, h1.union h2⟩
    · intro n A hA
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hA
      exact Set.mem_iUnion.mpr ⟨k, (pfaffianChain D k).property.2.2.2.1 n A hk⟩
    · intro n A hA
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hA
      exact Set.mem_iUnion.mpr ⟨k, (pfaffianChain D k).property.2.2.2.2.1 n A hk⟩
    · intro n A hA
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hA
      exact Set.mem_iUnion.mpr ⟨k, (pfaffianChain D k).property.2.2.2.2.2.1 n A hk⟩
    · intro n i j
      exact Set.mem_iUnion.mpr ⟨0, OMinimalStructure.IsDefinable.lt_coord D i j⟩
    · intro n P
      exact Set.mem_iUnion.mpr ⟨0, OMinimalStructure.IsDefinable.poly_zero D P⟩
    · intro A hA
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hA
      exact (pfaffianChain D k).property.2.2.2.2.2.2.2.2 A hk⟩

/-- `pfaffianUnion D` expands `D`. -/
theorem le_pfaffianUnion (D : OMinimalStructure) : D ≤ pfaffianUnion D := by
  rw [OMinimalStructure.le_iff]
  intro n A hA
  exact Set.mem_iUnion.mpr ⟨0, hA⟩

/-- `pfaffianUnion D` is Pfaffian closed. -/
theorem isPfaffianClosed_pfaffianUnion (D : OMinimalStructure) :
    (pfaffianUnion D).IsPfaffianClosed := by
  rw [OMinimalStructure.isPfaffianClosed_iff]
  intro n U a L hU_open hU_def ha_c1 ha_def ha_nz hL
  rw [OMinimalStructure.isDefinableMap_iff] at ha_def
  obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp hU_def
  have hcoords : ∀ i : Fin n, ∃ k : ℕ,
      (pfaffianChain D k).IsDefinableFun U (fun x ↦ a x i) := fun i ↦ by
    have hi := ha_def.2 i
    rw [OMinimalStructure.isDefinableFun_iff] at hi
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hi
    exact ⟨k, hk⟩
  choose ka hka using hcoords
  let K : ℕ := max k₀ (Finset.univ.sup ka)
  have hU_K : (pfaffianChain D K).IsDefinable U :=
    (OMinimalStructure.le_iff.mp (pfaffianChain_mono D (le_max_left k₀ _))) n U hk₀
  have ha_K : (pfaffianChain D K).IsDefinableMap U a := by
    rw [OMinimalStructure.isDefinableMap_iff]
    refine ⟨hU_K, fun i ↦ ?_⟩
    have hle : ka i ≤ K :=
      (Finset.le_sup (f := ka) (Finset.mem_univ i)).trans (le_max_right k₀ _)
    rw [OMinimalStructure.isDefinableFun_iff]
    exact (OMinimalStructure.le_iff.mp (pfaffianChain_mono D hle)) (n + 1) _ (hka i)
  have hL_succ : (pfaffianChain D (K + 1)).IsDefinable L :=
    isDefinable_rolleLeaf_pfaffianStep hU_open hU_K ha_c1 ha_K ha_nz hL
  exact Set.mem_iUnion.mpr ⟨K + 1, hL_succ⟩

/-! ### 3. Minimal Pfaffian-Closed Expansion and Main Theorem -/

/-- The minimal Pfaffian-closed o-minimal expansion of `D`, constructed as the intersection of all
Pfaffian-closed o-minimal expansions of `D`. -/
noncomputable def pfaffianClosureMin (D : OMinimalStructure) : OMinimalStructure :=
  let 𝒰 : Set OMinimalStructure := {Q | D ≤ Q ∧ Q.IsPfaffianClosed}
  ⟨fun n ↦ ⋂ Q ∈ 𝒰, Q.definableSets n, by
    rw [isOMinimalCollection_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n
      exact Set.mem_iInter₂.mpr fun Q _ ↦ OMinimalStructure.IsDefinable.empty Q n
    · intro n A hA
      exact Set.mem_iInter₂.mpr fun Q hQ ↦ Q.property.2.1 n A (Set.mem_iInter₂.mp hA Q hQ)
    · intro n A B hA hB
      exact Set.mem_iInter₂.mpr fun Q hQ ↦
        Q.property.2.2.1 n A B (Set.mem_iInter₂.mp hA Q hQ) (Set.mem_iInter₂.mp hB Q hQ)
    · intro n A hA
      exact Set.mem_iInter₂.mpr fun Q hQ ↦ Q.property.2.2.2.1 n A (Set.mem_iInter₂.mp hA Q hQ)
    · intro n A hA
      exact Set.mem_iInter₂.mpr fun Q hQ ↦ Q.property.2.2.2.2.1 n A (Set.mem_iInter₂.mp hA Q hQ)
    · intro n A hA
      exact Set.mem_iInter₂.mpr fun Q hQ ↦ Q.property.2.2.2.2.2.1 n A (Set.mem_iInter₂.mp hA Q hQ)
    · intro n i j
      exact Set.mem_iInter₂.mpr fun Q _ ↦ OMinimalStructure.IsDefinable.lt_coord Q i j
    · intro n P
      exact Set.mem_iInter₂.mpr fun Q _ ↦ OMinimalStructure.IsDefinable.poly_zero Q P
    · intro A hA
      have hU : pfaffianUnion D ∈ 𝒰 := ⟨le_pfaffianUnion D, isPfaffianClosed_pfaffianUnion D⟩
      exact (pfaffianUnion D).property.2.2.2.2.2.2.2.2 A (Set.mem_iInter₂.mp hA
          (pfaffianUnion D) hU)⟩

/-- Pure-proof under standard Lean axioms of **Speissegger's Pfaffian Closure Theorem**: every
geometric o-minimal
structure `D` on `ℝ` admits a minimal Pfaffian-closed o-minimal expansion `P`. -/
theorem speissegger_pfaffianClosure_proof (D : OMinimalStructure) :
    ∃ P : OMinimalStructure, D.IsPfaffianClosureOf P := by
  refine ⟨pfaffianClosureMin D, ?_⟩
  rw [OMinimalStructure.isPfaffianClosureOf_iff_forall]
  refine ⟨?_, ?_, ?_⟩
  · -- `D ≤ pfaffianClosureMin D`
    rw [OMinimalStructure.le_iff]
    intro n A hA
    exact Set.mem_iInter₂.mpr fun Q hQ ↦ (OMinimalStructure.le_iff.mp hQ.1) n A hA
  · -- `(pfaffianClosureMin D).IsPfaffianClosed`
    rw [OMinimalStructure.isPfaffianClosed_iff]
    intro n U a L hU_open hU_def ha_c1 ha_def ha_nz hL
    rw [OMinimalStructure.isDefinableMap_iff] at ha_def
    refine Set.mem_iInter₂.mpr fun Q hQ ↦ ?_
    have hU_Q : Q.IsDefinable U := Set.mem_iInter₂.mp hU_def Q hQ
    have ha_Q : Q.IsDefinableMap U a := by
      rw [OMinimalStructure.isDefinableMap_iff]
      refine ⟨hU_Q, fun i ↦ ?_⟩
      rw [OMinimalStructure.isDefinableFun_iff]
      exact Set.mem_iInter₂.mp (ha_def.2 i) Q hQ
    exact (OMinimalStructure.isPfaffianClosed_iff.mp hQ.2) n U a L
      hU_open hU_Q ha_c1 ha_Q ha_nz hL
  · -- Minimality: `∀ Q, D ≤ Q → Q.IsPfaffianClosed → pfaffianClosureMin D ≤ Q`
    intro Q hDQ hQPf
    rw [OMinimalStructure.le_iff]
    intro n A hA
    exact Set.mem_iInter₂.mp hA Q ⟨hDQ, hQPf⟩

end Real
