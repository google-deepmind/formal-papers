/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Antipodal
public import PaperLib.InformationTheory.Coding.SpherePacking
public import TauCeti.InformationTheory.Coding.Equivalence

/-!
# Completely Regular Codes, Completely Transitive Codes, and Coset Graphs

This module develops completely regular codes, completely transitive linear codes, antipodal
codes, and the coset graph $\Gamma_C$ on canonical `TauCeti` (`LinearCode`, `monomialAut`,
`hammingMinDist`) and `PaperLib` (`coveringRadius`, `hammingDistInf`, `LinearCode.cosetWeight`,
`SimpleGraph.IntersectionArray`, `SimpleGraph.IsDistanceRegular`,
`SimpleGraph.IsDistanceTransitive`, `SimpleGraph.IsAntipodal`) carriers under standard Lean axioms.

## Main declarations (all in `namespace PaperLib.InformationTheory.Coding`)

- **Shells, support, covering, neighbors, antipodality**: `packingRadius`, `codeDistShell`,
  `codeWeightShell`, `wordSupport`, `CoversWord`, `AreNeighborWords`, `IsAntipodalCode`.
- **Completely regular codes**: `neighborShellCount`, `IsCompletelyRegularCode`,
  `IsCompletelyRegularCode.cVal_spec`, `IsCompletelyRegularCode.bVal_spec`,
  `hammingDistInf_neighbor_cases`, `IsCompletelyRegularCode.cast`.
- **Completely transitive linear codes (`monomialAut C`)**: `LinearCode.autQuotientEquiv`,
  `LinearCode.cosetWeight_autQuotientEquiv`, `IsCompletelyTransitiveCode`,
  `LinearCode.exists_cosetWeight_eq_of_le_coveringRadius`,
  `IsCompletelyTransitiveCode.exists_isCompletelyRegularCode`.
- **Coset graph $\Gamma_C$**: `LinearCode.cosetGraph`, `LinearCode.cosetGraph_adj_iff`,
  `LinearCode.cosetGraph_connected`, `LinearCode.cosetGraph_dist_eq_cosetWeight_sub`,
  `LinearCode.cosetGraph_diam`, `LinearCode.cosetGraph_isDistanceRegular`,
  `LinearCode.cosetGraph_isDistanceTransitive`,
  `LinearCode.cosetGraph_isAntipodal_of_unique_max_cosetWeight`,
  `LinearCode.cosetGraph_isImprimitive_of_unique_max_cosetWeight`.
- **Witnesses**: `coveringRadius_repetitionCode_fin_three`,
  `isCompletelyTransitiveCode_repetitionCode_fin_three`,
  `isCompletelyTransitiveCode_repetitionCode_fin_three_zmod_three`,
  `isCompletelyRegularCode_repetitionCode_fin_three`, `nonCRFourCode`,
  `not_isCompletelyRegularCode_nonCRFourCode`, `isCompletelyRegularCode_repetitionCode_fin_two`,
  `not_cosetGraph_isDistanceRegular_repetitionCode_fin_two`.

## References

- A. E. Brouwer, A. M. Cohen, and A. Neumaier, *Distance-Regular Graphs*, Springer, 1989,
  doi:10.1007/978-3-642-74341-2.
- P. Solé, *Completely regular codes and completely transitive codes*, Discrete Mathematics **81**
  (1990), no. 2, 193–201, doi:10.1016/0012-365x(90)90152-8.
- G. Cohen, I. Honkala, S. Litsyn, and A. Lobstein, *Covering Codes*, North-Holland, 1997,
  doi:10.1016/s0924-6509(97)x8001-8.
- F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  1977, ISBN 0-444-85193-3, Zbl 0369.94008.
-/

public section

open Finset SimpleGraph TauCeti

namespace PaperLib.InformationTheory.Coding

/-! ### 1. Distance Shells, Support, Covering, Neighbors, and Antipodal Codes -/

section ShellsAndSupport

variable {ι α : Type*}

/-- Packing radius $e = \lfloor (d - 1) / 2 \rfloor$ of a code `C` of minimum distance `d`. -/
@[expose] noncomputable def packingRadius [Fintype ι] [DecidableEq α] (C : Set (ι → α)) : ℕ :=
  (C.hammingMinDist - 1) / 2

/-- The distance-$l$ shell $C(l) = \{x \in \alpha^\iota \mid d(x, C) = l\}$ around a code `C`. -/
@[expose] def codeDistShell [Fintype ι] [DecidableEq α] (C : Set (ι → α)) (l : ℕ) :
    Set (ι → α) :=
  {x : ι → α | hammingDistInf x C = l}

/-- Membership in `codeDistShell C l`. -/
@[simp, grind =] theorem mem_codeDistShell [Fintype ι] [DecidableEq α]
    {C : Set (ι → α)} {l : ℕ} {x : ι → α} :
    x ∈ codeDistShell C l ↔ hammingDistInf x C = l := Iff.rfl

/-- The weight-$w$ shell $C_w = \{c \in C \mid \mathrm{wt}(c) = w\}$ of a code `C`. -/
@[expose] def codeWeightShell [Fintype ι] [Zero α] [DecidableEq α] (C : Set (ι → α)) (w : ℕ) :
    Set (ι → α) :=
  {c : ι → α | c ∈ C ∧ hammingNorm c = w}

/-- Membership in `codeWeightShell C w`. -/
@[simp, grind =] theorem mem_codeWeightShell [Fintype ι] [Zero α] [DecidableEq α]
    {C : Set (ι → α)} {w : ℕ} {c : ι → α} :
    c ∈ codeWeightShell C w ↔ c ∈ C ∧ hammingNorm c = w := Iff.rfl

/-- Coordinate support $\mathrm{supp}(x) = \{i \in \iota \mid x_i \ne 0\}$ of a word `x`. -/
@[expose] def wordSupport [Fintype ι] [Zero α] [DecidableEq α] (x : ι → α) : Finset ι :=
  Finset.univ.filter fun i ↦ x i ≠ 0

/-- Membership in `wordSupport x`. -/
@[simp, grind =] theorem mem_wordSupport [Fintype ι] [Zero α] [DecidableEq α]
    {x : ι → α} {i : ι} : i ∈ wordSupport x ↔ x i ≠ 0 := by
  simp [wordSupport]

/-- The cardinality of `wordSupport x` equals `hammingNorm x`. -/
@[simp] theorem card_wordSupport [Fintype ι] [Zero α] [DecidableEq α] (x : ι → α) :
    (wordSupport x).card = hammingNorm x := rfl

/-- A word `x` *covers* a word `y` if `wordSupport y ⊆ wordSupport x`. -/
@[expose] def CoversWord [Fintype ι] [Zero α] [DecidableEq α] (x y : ι → α) : Prop :=
  wordSupport y ⊆ wordSupport x

/-- Characterization of `CoversWord`. -/
theorem coversWord_iff [Fintype ι] [Zero α] [DecidableEq α] {x y : ι → α} :
    CoversWord x y ↔ wordSupport y ⊆ wordSupport x := Iff.rfl

/-- Two words `x` and `y` are *neighbors* if `hammingDist x y = 1`. -/
@[expose] def AreNeighborWords [Fintype ι] [DecidableEq α] (x y : ι → α) : Prop :=
  hammingDist x y = 1

/-- Characterization of `AreNeighborWords`. -/
theorem areNeighborWords_iff [Fintype ι] [DecidableEq α] {x y : ι → α} :
    AreNeighborWords x y ↔ hammingDist x y = 1 := Iff.rfl

/-- A binary code `C` is *antipodal* (complement-invariant) if `c + 1 ∈ C` for every `c ∈ C`, so
that binary complementation $c \mapsto c + \mathbf{1}$ is an involution of `C`. -/
@[expose] def IsAntipodalCode (C : Set (ι → ZMod 2)) : Prop :=
  ∀ c ∈ C, c + Function.const ι (1 : ZMod 2) ∈ C

/-- Characterization of `PaperLib.InformationTheory.Coding.IsAntipodalCode`. -/
theorem isAntipodalCode_iff {C : Set (ι → ZMod 2)} :
    IsAntipodalCode C ↔ ∀ c ∈ C, c + Function.const ι (1 : ZMod 2) ∈ C := Iff.rfl

/-- A binary linear code is antipodal if and only if it contains the all-ones word $\mathbf{1}$. -/
@[simp] theorem isAntipodalCode_linearCode_iff {C : LinearCode (ZMod 2) ι} :
    IsAntipodalCode (C : Set (ι → ZMod 2)) ↔ Function.const ι (1 : ZMod 2) ∈ C :=
  ⟨fun h ↦ by simpa using h 0 C.zero_mem, fun h1 c hc ↦ C.add_mem hc h1⟩

end ShellsAndSupport

/-! ### 2. Completely Regular Codes -/

section CompletelyRegular

variable {ι α : Type*}

/-- Number of Hamming-distance-`1` neighbors of `x` lying in `codeDistShell C j`. -/
@[expose] noncomputable def neighborShellCount [Fintype ι] [DecidableEq α] (C : Set (ι → α))
    (x : ι → α) (j : ℕ) : ℕ :=
  ({y : ι → α | hammingDist x y = 1} ∩ codeDistShell C j).ncard

/-- A nonempty code `C` over a finite alphabet `α` is *completely regular* with covering radius
`ρ` and intersection array `arr` if `coveringRadius C = ρ` and for every `l : ℕ` and every
`x ∈ codeDistShell C l`:
- if `1 ≤ l`, `x` has `arr.cVal l` neighbors in `codeDistShell C (l - 1)`;
- `x` has `arr.bVal l` neighbors in `codeDistShell C (l + 1)`. -/
structure IsCompletelyRegularCode [Fintype ι] [Fintype α] [DecidableEq α]
    (C : Set (ι → α)) (ρ : ℕ) (arr : IntersectionArray ρ) : Prop where
  /-- The code is nonempty. -/
  nonempty : C.Nonempty
  /-- The covering radius of `C` equals `ρ`. -/
  coveringRadius_eq : coveringRadius C = ρ
  /-- Backward neighbor count for every `x ∈ C(l)` (`1 ≤ l`). -/
  cVal_spec : ∀ ⦃l : ℕ⦄ ⦃x : ι → α⦄, 1 ≤ l → x ∈ codeDistShell C l →
    neighborShellCount C x (l - 1) = arr.cVal l
  /-- Forward neighbor count for every `x ∈ C(l)`. -/
  bVal_spec : ∀ ⦃l : ℕ⦄ ⦃x : ι → α⦄, x ∈ codeDistShell C l →
    neighborShellCount C x (l + 1) = arr.bVal l

/-- In any nonempty code, every neighbor `y` of `x ∈ C(l)` lies in `C(l - 1)`, `C(l)`, or
`C(l + 1)` (distance triangle inequality). -/
theorem hammingDistInf_neighbor_cases [Fintype ι] [DecidableEq α] {C : Set (ι → α)}
    (hC : C.Nonempty) {x y : ι → α} (hxy : hammingDist x y = 1) :
    hammingDistInf y C = hammingDistInf x C - 1 ∨
      hammingDistInf y C = hammingDistInf x C ∨
      hammingDistInf y C = hammingDistInf x C + 1 := by
  obtain ⟨cx, hcx, hdx⟩ := exists_mem_hammingDist_eq_hammingDistInf x hC
  obtain ⟨cy, hcy, hdy⟩ := exists_mem_hammingDist_eq_hammingDistInf y hC
  have hle1 : hammingDistInf y C ≤ hammingDistInf x C + 1 := by
    calc
      hammingDistInf y C ≤ hammingDist y cx := hammingDistInf_le hcx
      _ ≤ hammingDist y x + hammingDist x cx := hammingDist_triangle y x cx
      _ = hammingDistInf x C + 1 := by rw [hammingDist_comm y x, hxy, hdx, add_comm]
  have hle2 : hammingDistInf x C ≤ hammingDistInf y C + 1 := by
    calc
      hammingDistInf x C ≤ hammingDist x cy := hammingDistInf_le hcy
      _ ≤ hammingDist x y + hammingDist y cy := hammingDist_triangle x y cy
      _ = hammingDistInf y C + 1 := by rw [hxy, hdy, add_comm]
  omega

/-- Transport `IsCompletelyRegularCode` along an equality of covering radii. -/
theorem IsCompletelyRegularCode.cast [Fintype ι] [Fintype α] [DecidableEq α]
    {C : Set (ι → α)} {ρ₁ ρ₂ : ℕ} {arr : IntersectionArray ρ₁}
    (hCR : IsCompletelyRegularCode C ρ₁ arr) (hρ : ρ₁ = ρ₂) :
    IsCompletelyRegularCode C ρ₂ (arr.cast hρ) := by
  subst hρ; exact hCR

end CompletelyRegular

/-! ### 3. Quotient Action of `monomialAut C` and Completely Transitive Linear Codes -/

section CompletelyTransitive

variable {F ι : Type*} [Field F]

/-- Membership in `C` is preserved by `g : monomialAut C`. -/
theorem monomialAut_mem_iff {C : LinearCode F ι} (g : monomialAut C) (x : ι → F) :
    g.val x ∈ C ↔ x ∈ C := by
  have hmap : C.map g.val.toLinearMap = C := (mem_monomialAut.mp g.property).2
  constructor
  · intro h
    have hmem : g.val x ∈ C.map g.val.toLinearMap := by rwa [hmap]
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hmem
    have : y = x := g.val.injective hyx
    exact this ▸ hy
  · intro hx
    have hmem : g.val x ∈ C.map g.val.toLinearMap := Submodule.mem_map_of_mem hx
    rwa [hmap] at hmem

/-- `g : monomialAut C` preserves `hammingDistInf x C`. -/
theorem hammingDistInf_monomialAut_apply [Fintype ι] [DecidableEq F] {C : LinearCode F ι}
    (g : monomialAut C) (x : ι → F) :
    hammingDistInf (g.val x) (C : Set (ι → F)) = hammingDistInf x (C : Set (ι → F)) := by
  have hC : (C : Set (ι → F)).Nonempty := ⟨0, C.zero_mem⟩
  obtain ⟨c₁, hc₁, hd₁⟩ := exists_mem_hammingDist_eq_hammingDistInf x hC
  obtain ⟨c₂, hc₂, hd₂⟩ := exists_mem_hammingDist_eq_hammingDistInf (g.val x) hC
  refine le_antisymm ?_ ?_
  · calc
      hammingDistInf (g.val x) (C : Set (ι → F)) ≤ hammingDist (g.val x) (g.val c₁) :=
        hammingDistInf_le ((monomialAut_mem_iff g c₁).mpr hc₁)
      _ = hammingDist x c₁ := hammingDist_monomialAut_apply g x c₁
      _ = hammingDistInf x (C : Set (ι → F)) := hd₁
  · have hc₂' : g.val.symm c₂ ∈ C :=
      (monomialAut_mem_iff g (g.val.symm c₂)).mp (by simpa using hc₂)
    calc
      hammingDistInf x (C : Set (ι → F)) ≤ hammingDist x (g.val.symm c₂) :=
        hammingDistInf_le hc₂'
      _ = hammingDist (g.val x) (g.val (g.val.symm c₂)) :=
        (hammingDist_monomialAut_apply g x (g.val.symm c₂)).symm
      _ = hammingDist (g.val x) c₂ := by simp
      _ = hammingDistInf (g.val x) (C : Set (ι → F)) := hd₂

/-- Induced linear automorphism of the coset space `(ι → F) ⧸ C` associated to
`g : monomialAut C`. -/
@[expose] noncomputable def LinearCode.autQuotientEquiv {C : LinearCode F ι}
    (g : monomialAut C) : ((ι → F) ⧸ C) ≃ₗ[F] ((ι → F) ⧸ C) :=
  let L₁ : ((ι → F) ⧸ C) →ₗ[F] ((ι → F) ⧸ C) :=
    Submodule.mapQ C C g.val.toLinearMap (fun x hx ↦ (monomialAut_mem_iff g x).mpr hx)
  let L₂ : ((ι → F) ⧸ C) →ₗ[F] ((ι → F) ⧸ C) :=
    Submodule.mapQ C C g.val.symm.toLinearMap
      (fun x hx ↦ (monomialAut_mem_iff g (g.val.symm x)).mp (by simpa using hx))
  { toFun := L₁
    map_add' := L₁.map_add
    map_smul' := L₁.map_smul
    invFun := L₂
    left_inv := fun q ↦ Submodule.Quotient.induction_on C q fun x ↦ by
      simp [L₁, L₂]
    right_inv := fun q ↦ Submodule.Quotient.induction_on C q fun x ↦ by
      simp [L₁, L₂] }

/-- Action of `LinearCode.autQuotientEquiv` on quotient classes. -/
@[simp] theorem LinearCode.autQuotientEquiv_mk {C : LinearCode F ι}
    (g : monomialAut C) (x : ι → F) :
    LinearCode.autQuotientEquiv g (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (g.val x) := rfl

/-- `LinearCode.autQuotientEquiv` preserves `LinearCode.cosetWeight`. -/
@[simp] theorem LinearCode.cosetWeight_autQuotientEquiv [Fintype ι] [DecidableEq F]
    {C : LinearCode F ι} (g : monomialAut C) (D : (ι → F) ⧸ C) :
    C.cosetWeight (LinearCode.autQuotientEquiv g D) = C.cosetWeight D := by
  refine Submodule.Quotient.induction_on C D fun x ↦ ?_
  rw [LinearCode.autQuotientEquiv_mk, LinearCode.cosetWeight_mk_eq_hammingDistInf,
    LinearCode.cosetWeight_mk_eq_hammingDistInf]
  exact hammingDistInf_monomialAut_apply g x

/-- A linear code `C` over a finite field `F` is *completely transitive* if its monomial
automorphism group `monomialAut C` acts transitively on each coset weight class
`{D : (ι → F) ⧸ C | C.cosetWeight D = l}`. Over `ZMod 2`, `monomialAut C` coincides with
`permutationAut C`; for general finite fields `|F| ≥ 3`, monomial scaling is essential so that
non-binary codes of minimum distance at least `3` can act transitively on weight-`1` cosets. -/
@[expose] def IsCompletelyTransitiveCode [Fintype ι] [DecidableEq F] (C : LinearCode F ι) : Prop :=
  ∀ ⦃D₁ D₂ : (ι → F) ⧸ C⦄, C.cosetWeight D₁ = C.cosetWeight D₂ →
    ∃ g : monomialAut C, LinearCode.autQuotientEquiv g D₁ = D₂

/-- Characterization of `PaperLib.InformationTheory.Coding.IsCompletelyTransitiveCode`. -/
theorem isCompletelyTransitiveCode_iff [Fintype ι] [DecidableEq F] {C : LinearCode F ι} :
    IsCompletelyTransitiveCode C ↔
      ∀ ⦃D₁ D₂ : (ι → F) ⧸ C⦄, C.cosetWeight D₁ = C.cosetWeight D₂ →
        ∃ g : monomialAut C, LinearCode.autQuotientEquiv g D₁ = D₂ := Iff.rfl

/-- Every value `l ≤ coveringRadius C` is attained by `C.cosetWeight` on some coset (walking one
coordinate at a time from a coset of weight `ρ` down to `0`). -/
theorem LinearCode.exists_cosetWeight_eq_of_le_coveringRadius [Fintype F] [DecidableEq F]
    [Fintype ι] (C : LinearCode F ι) {l : ℕ}
    (hl : l ≤ coveringRadius (C : Set (ι → F))) :
    ∃ D : (ι → F) ⧸ C, C.cosetWeight D = l := by
  classical
  have hC : (C : Set (ι → F)).Nonempty := ⟨0, C.zero_mem⟩
  have hex_top : ∃ x : ι → F,
      hammingDistInf x (C : Set (ι → F)) = coveringRadius (C : Set (ι → F)) := by
    obtain ⟨m, _, hm_max⟩ := Finset.exists_max_image
      (Finset.univ : Finset (ι → F)) (fun y ↦ hammingDistInf y (C : Set (ι → F)))
      ⟨0, Finset.mem_univ 0⟩
    refine ⟨m, le_antisymm (hammingDistInf_le_coveringRadius hC m) ?_⟩
    rw [coveringRadius_le_iff hC]
    intro y
    obtain ⟨c, hc, hdist⟩ := exists_mem_hammingDist_eq_hammingDistInf y hC
    refine ⟨c, hc, mem_hammingBall.mpr ?_⟩
    rw [hammingDist_comm, hdist]
    exact hm_max y (Finset.mem_univ y)
  obtain ⟨x₀, hx₀⟩ := hex_top
  suffices ∀ d : ℕ, l ≤ d → (∃ x : ι → F, hammingDistInf x (C : Set (ι → F)) = d) →
      ∃ x : ι → F, hammingDistInf x (C : Set (ι → F)) = l by
    obtain ⟨x, hx⟩ := this (coveringRadius (C : Set (ι → F))) hl ⟨x₀, hx₀⟩
    exact ⟨Submodule.Quotient.mk x, by rw [LinearCode.cosetWeight_mk_eq_hammingDistInf, hx]⟩
  intro d
  induction d with
  | zero =>
    intro hle hex
    have : l = 0 := by omega
    subst this; exact hex
  | succ k ih =>
    intro hle hex
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hex
    · apply ih (by omega)
      obtain ⟨x, hx⟩ := hex
      obtain ⟨c, hc, hdist⟩ := exists_mem_hammingDist_eq_hammingDistInf x hC
      rw [hx] at hdist
      have hpos : 0 < (Finset.univ.filter fun i ↦ x i ≠ c i).card := by
        simpa [hammingDist] using (by omega : 0 < hammingDist x c)
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
      have hjne : x j ≠ c j := (Finset.mem_filter.mp hj).2
      let x' : ι → F := Function.update x j (c j)
      have hxx' : hammingDist x x' = 1 := by
        have hfilt : (Finset.univ.filter fun i ↦ x i ≠ x' i) = {j} := by
          ext i
          by_cases hij : i = j
          · subst hij; simp [x', hjne]
          · simp [x', hij]
        rw [hammingDist, hfilt, Finset.card_singleton]
      have hx'c : hammingDist x' c = k := by
        have hfilt : (Finset.univ.filter fun i ↦ x' i ≠ c i) =
            (Finset.univ.filter fun i ↦ x i ≠ c i).erase j := by
          ext i
          by_cases hij : i = j
          · subst hij; simp [x']
          · simp [x', hij]
        have hcard : (Finset.univ.filter fun i ↦ x i ≠ c i).card = k + 1 := hdist
        rw [hammingDist, hfilt, Finset.card_erase_of_mem hj, hcard]; omega
      have hle_k : hammingDistInf x' (C : Set (ι → F)) ≤ k :=
        (hammingDistInf_le hc).trans_eq hx'c
      have hcases := hammingDistInf_neighbor_cases hC hxx'
      rw [hx] at hcases
      exact ⟨x', by omega⟩

/-- Every completely transitive linear code is completely regular. -/
theorem IsCompletelyTransitiveCode.exists_isCompletelyRegularCode [Fintype F] [DecidableEq F]
    [Fintype ι] {C : LinearCode F ι} (hCT : IsCompletelyTransitiveCode C) :
    ∃ arr : IntersectionArray (coveringRadius (C : Set (ι → F))),
      IsCompletelyRegularCode (C : Set (ι → F)) (coveringRadius (C : Set (ι → F))) arr := by
  classical
  have hC : (C : Set (ι → F)).Nonempty := ⟨0, C.zero_mem⟩
  have hinv : ∀ {x₁ x₂ : ι → F} (j : ℕ),
      hammingDistInf x₁ (C : Set (ι → F)) = hammingDistInf x₂ (C : Set (ι → F)) →
      neighborShellCount (C : Set (ι → F)) x₁ j = neighborShellCount (C : Set (ι → F)) x₂ j := by
    intro x₁ x₂ j hdist
    have hcw : C.cosetWeight (Submodule.Quotient.mk x₁) =
        C.cosetWeight (Submodule.Quotient.mk x₂) := by
      simpa [LinearCode.cosetWeight_mk_eq_hammingDistInf] using hdist
    obtain ⟨g, hg⟩ := hCT hcw
    rw [LinearCode.autQuotientEquiv_mk, Submodule.Quotient.eq] at hg
    let c : ι → F := x₂ - g.val x₁
    have hc : c ∈ C := by
      have hneg : -(g.val x₁ - x₂) ∈ C := C.neg_mem hg
      simpa [c, sub_eq_add_neg, add_comm] using hneg
    let φ : (ι → F) ≃ (ι → F) := g.val.toEquiv.trans (Equiv.addRight c)
    have hφ_x₁ : φ x₁ = x₂ := by simp [φ, c]
    have hφ_dist : ∀ y : ι → F, hammingDist x₂ (φ y) = hammingDist x₁ y := by
      intro y
      rw [← hφ_x₁]
      change hammingDist (g.val x₁ + c) (g.val y + c) = hammingDist x₁ y
      rw [hammingDist_eq_hammingNorm]
      have hsub : -(g.val x₁ + c) + (g.val y + c) = -g.val x₁ + g.val y := by abel
      rw [hsub, ← hammingDist_eq_hammingNorm, hammingDist_monomialAut_apply g]
    have hφ_inf : ∀ y : ι → F,
        hammingDistInf (φ y) (C : Set (ι → F)) = hammingDistInf y (C : Set (ι → F)) := by
      intro y
      change hammingDistInf (g.val y + c) (C : Set (ι → F)) = hammingDistInf y (C : Set (ι → F))
      rw [← LinearCode.cosetWeight_mk_eq_hammingDistInf]
      have hq : (Submodule.Quotient.mk (g.val y + c) : (ι → F) ⧸ C) =
          Submodule.Quotient.mk (g.val y) := by
        rw [Submodule.Quotient.eq]; simpa using hc
      rw [hq, LinearCode.cosetWeight_mk_eq_hammingDistInf, hammingDistInf_monomialAut_apply]
    have himg : ({y : ι → F | hammingDist x₂ y = 1} ∩ codeDistShell (C : Set (ι → F)) j) =
        φ '' ({y : ι → F | hammingDist x₁ y = 1} ∩ codeDistShell (C : Set (ι → F)) j) := by
      ext z
      constructor
      · intro ⟨hz1, hzj⟩
        refine ⟨φ.symm z, ⟨?_, ?_⟩, φ.apply_symm_apply z⟩
        · have h1 := hφ_dist (φ.symm z)
          rw [φ.apply_symm_apply] at h1
          exact h1.symm.trans hz1
        · rw [mem_codeDistShell] at hzj ⊢
          have h2 := hφ_inf (φ.symm z)
          rw [φ.apply_symm_apply] at h2
          exact h2.symm.trans hzj
      · rintro ⟨y, ⟨hy1, hyj⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [Set.mem_ofPred_eq, hφ_dist]; exact hy1
        · rw [mem_codeDistShell] at hyj ⊢; rw [hφ_inf]; exact hyj
    rw [neighborShellCount, neighborShellCount, himg,
      Set.ncard_image_of_injective _ φ.injective]
  set ρ := coveringRadius (C : Set (ι → F))
  have hex : ∀ l ≤ ρ, ∃ x : ι → F, hammingDistInf x (C : Set (ι → F)) = l := by
    intro l hl
    obtain ⟨D, hD⟩ := LinearCode.exists_cosetWeight_eq_of_le_coveringRadius C hl
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective C D
    rw [LinearCode.cosetWeight_mk_eq_hammingDistInf] at hD
    exact ⟨x, hD⟩
  let bFun : Fin ρ → ℕ := fun i ↦
    neighborShellCount (C : Set (ι → F)) (Classical.choose (hex i.val i.isLt.le)) (i.val + 1)
  let cFun : Fin ρ → ℕ := fun i ↦
    neighborShellCount (C : Set (ι → F)) (Classical.choose (hex (i.val + 1) i.isLt)) i.val
  refine ⟨⟨bFun, cFun⟩, ⟨hC, rfl, fun l x hl hx ↦ ?_, fun l x hx ↦ ?_⟩⟩
  · have hlρ : l ≤ ρ := by
      rw [mem_codeDistShell] at hx; rw [← hx]; exact hammingDistInf_le_coveringRadius hC x
    rw [IntersectionArray.cVal_eq_of_pos_le _ (by omega) hlρ]
    let i : Fin ρ := ⟨l - 1, by omega⟩
    have hidx : i.val + 1 = l := by simp [i]; omega
    have hrep : hammingDistInf (Classical.choose (hex (i.val + 1) i.isLt))
        (C : Set (ι → F)) = l := by
      rw [Classical.choose_spec (hex (i.val + 1) i.isLt)]; exact hidx
    exact hinv (l - 1) ((mem_codeDistShell.mp hx).trans hrep.symm)
  · have hlρ : l ≤ ρ := by
      rw [mem_codeDistShell] at hx; rw [← hx]; exact hammingDistInf_le_coveringRadius hC x
    by_cases hlt : l < ρ
    · rw [IntersectionArray.bVal_eq_of_lt _ hlt]
      have hrep := Classical.choose_spec (hex l hlt.le)
      exact hinv (l + 1) ((mem_codeDistShell.mp hx).trans hrep.symm)
    · have hle : ρ ≤ l := Nat.le_of_not_lt hlt
      rw [IntersectionArray.bVal_eq_zero_of_le _ hle, neighborShellCount, Set.ncard_eq_zero]
      ext y
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_codeDistShell, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro _ hy
      have hle_y : hammingDistInf y (C : Set (ι → F)) ≤ ρ := hammingDistInf_le_coveringRadius hC y
      omega

end CompletelyTransitive

/-! ### 4. Coset Graph $\Gamma_C$ -/

section CosetGraph

variable {F ι : Type*} [Field F]

/-- **Coset graph $\Gamma_C$** of a linear code `C`: vertices are the cosets `(ι → F) ⧸ C`, and
two cosets `D₁, D₂` are adjacent iff `C.cosetWeight (D₁ - D₂) = 1` (equivalently, `D₁ ≠ D₂` and
they contain Hamming-distance-`1` neighbor words). -/
@[expose] def LinearCode.cosetGraph [DecidableEq F] [Fintype ι] (C : LinearCode F ι) :
    SimpleGraph ((ι → F) ⧸ C) where
  Adj D₁ D₂ := C.cosetWeight (D₁ - D₂) = 1
  symm := ⟨fun D₁ D₂ h ↦ by
    have hneg : D₂ - D₁ = -(D₁ - D₂) := (neg_sub D₁ D₂).symm
    rw [hneg]
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective C (D₁ - D₂)
    rw [← hx] at h ⊢
    rw [← Submodule.Quotient.mk_neg, LinearCode.cosetWeight_mk_eq_hammingDistInf]
    rw [LinearCode.cosetWeight_mk_eq_hammingDistInf] at h
    have hC : (C : Set (ι → F)).Nonempty := ⟨0, C.zero_mem⟩
    have hEq : hammingDistInf (-x) (C : Set (ι → F)) = hammingDistInf x (C : Set (ι → F)) := by
      obtain ⟨c₁, hc₁, hd₁⟩ := exists_mem_hammingDist_eq_hammingDistInf x hC
      obtain ⟨c₂, hc₂, hd₂⟩ := exists_mem_hammingDist_eq_hammingDistInf (-x) hC
      refine le_antisymm ?_ ?_
      · calc
          hammingDistInf (-x) (C : Set (ι → F)) ≤ hammingDist (-x) (-c₁) :=
            hammingDistInf_le (C.neg_mem hc₁)
          _ = hammingDist x c₁ := by
            rw [hammingDist_eq_hammingNorm, hammingDist_eq_hammingNorm, ← hammingNorm_neg (-x + c₁)]
            congr 1; abel
          _ = hammingDistInf x (C : Set (ι → F)) := hd₁
      · calc
          hammingDistInf x (C : Set (ι → F)) ≤ hammingDist x (-c₂) :=
            hammingDistInf_le (C.neg_mem hc₂)
          _ = hammingDist (-x) c₂ := by
            rw [hammingDist_eq_hammingNorm, hammingDist_eq_hammingNorm,
              ← hammingNorm_neg (-(-x) + c₂)]
            congr 1; abel
          _ = hammingDistInf (-x) (C : Set (ι → F)) := hd₂
    rw [hEq, h]⟩
  loopless := ⟨fun D h ↦ by
    rw [sub_self] at h
    have h0 : C.cosetWeight (0 : (ι → F) ⧸ C) = 0 := by
      change C.cosetWeight (Submodule.Quotient.mk 0) = 0
      rw [LinearCode.cosetWeight_mk_eq_hammingDistInf]
      exact hammingDistInf_eq_zero_of_mem C.zero_mem
    omega⟩

/-- Definitional expansion of adjacency in `LinearCode.cosetGraph`. -/
@[simp] theorem LinearCode.cosetGraph_adj_iff [DecidableEq F] [Fintype ι] (C : LinearCode F ι)
    (D₁ D₂ : (ι → F) ⧸ C) :
    (LinearCode.cosetGraph C).Adj D₁ D₂ ↔ C.cosetWeight (D₁ - D₂) = 1 := Iff.rfl

/-- Adjacency in `LinearCode.cosetGraph C` in terms of distinct cosets containing
Hamming-distance-`1` neighbor words. -/
theorem LinearCode.cosetGraph_adj_iff_exists_neighbor [DecidableEq F] [Fintype ι]
    (C : LinearCode F ι) (D₁ D₂ : (ι → F) ⧸ C) :
    (LinearCode.cosetGraph C).Adj D₁ D₂ ↔
      D₁ ≠ D₂ ∧ ∃ v₁ v₂ : ι → F,
        Submodule.Quotient.mk v₁ = D₁ ∧ Submodule.Quotient.mk v₂ = D₂ ∧
          hammingDist v₁ v₂ = 1 := by
  rw [LinearCode.cosetGraph_adj_iff]
  constructor
  · intro h
    have hne : D₁ ≠ D₂ := by
      rintro rfl
      rw [sub_self] at h
      have h0 : C.cosetWeight (0 : (ι → F) ⧸ C) = 0 := by
        change C.cosetWeight (Submodule.Quotient.mk 0) = 0
        rw [LinearCode.cosetWeight_mk_eq_hammingDistInf]
        exact hammingDistInf_eq_zero_of_mem C.zero_mem
      omega
    obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective C D₁
    obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective C D₂
    have hC : (C : Set (ι → F)).Nonempty := ⟨0, C.zero_mem⟩
    have hinf : hammingDistInf (x₁ - x₂) (C : Set (ι → F)) = 1 := by
      rw [← Submodule.Quotient.mk_sub, LinearCode.cosetWeight_mk_eq_hammingDistInf] at h
      exact h
    obtain ⟨c, hc, hdist⟩ := exists_mem_hammingDist_eq_hammingDistInf (x₁ - x₂) hC
    rw [hinf] at hdist
    refine ⟨hne, x₁, x₂ + c, rfl, ?_, ?_⟩
    · rw [Submodule.Quotient.eq]
      have : x₂ + c - x₂ = c := by abel
      rw [this]; exact hc
    · rw [hammingDist_eq_hammingNorm]
      rw [hammingDist_eq_hammingNorm] at hdist
      have : -x₁ + (x₂ + c) = -(x₁ - x₂) + c := by abel
      rw [this, hdist]
  · rintro ⟨hne, v₁, v₂, rfl, rfl, hdist⟩
    have hC : (C : Set (ι → F)).Nonempty := ⟨0, C.zero_mem⟩
    have hle : C.cosetWeight (Submodule.Quotient.mk v₁ - Submodule.Quotient.mk v₂) ≤ 1 := by
      rw [← Submodule.Quotient.mk_sub, LinearCode.cosetWeight_mk_eq_hammingDistInf]
      calc
        hammingDistInf (v₁ - v₂) (C : Set (ι → F)) ≤ hammingDist (v₁ - v₂) 0 :=
          hammingDistInf_le C.zero_mem
        _ = hammingDist v₁ v₂ := by
          rw [hammingDist_zero_right, hammingDist_eq_hammingNorm, ← hammingNorm_neg (-v₁ + v₂)]
          congr 1; abel
        _ = 1 := hdist
    have hne0 : C.cosetWeight (Submodule.Quotient.mk v₁ - Submodule.Quotient.mk v₂) ≠ 0 := by
      intro h0
      rw [← Submodule.Quotient.mk_sub, LinearCode.cosetWeight_mk_eq_hammingDistInf] at h0
      obtain ⟨c, hc, hdc⟩ := exists_mem_hammingDist_eq_hammingDistInf (v₁ - v₂) hC
      rw [h0, hammingDist_eq_zero] at hdc
      have hmem : v₁ - v₂ ∈ C := hdc ▸ hc
      exact hne ((Submodule.Quotient.eq C).mpr hmem)
    omega

/-- Every `g : monomialAut C` induces a graph automorphism of `LinearCode.cosetGraph C`. -/
@[expose] noncomputable def LinearCode.cosetGraphIsoOfAut [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} (g : monomialAut C) :
    LinearCode.cosetGraph C ≃g LinearCode.cosetGraph C where
  toEquiv := (LinearCode.autQuotientEquiv g).toEquiv
  map_rel_iff' := by
    intro D₁ D₂
    simp only [LinearEquiv.coe_toEquiv, LinearCode.cosetGraph_adj_iff]
    rw [← map_sub (LinearCode.autQuotientEquiv g), LinearCode.cosetWeight_autQuotientEquiv]

/-- Translation by a fixed coset `E` is a graph automorphism of `LinearCode.cosetGraph C`. -/
@[expose] def LinearCode.cosetGraphIsoOfAdd [DecidableEq F] [Fintype ι] (C : LinearCode F ι)
    (E : (ι → F) ⧸ C) : LinearCode.cosetGraph C ≃g LinearCode.cosetGraph C where
  toEquiv := Equiv.addRight E
  map_rel_iff' := by
    intro D₁ D₂
    simp only [Equiv.coe_addRight, LinearCode.cosetGraph_adj_iff, add_sub_add_right_eq_sub]

/-- Every step of `LinearCode.cosetGraph C` changes `C.cosetWeight (D - E)` by at most `1`, so walk
length is an upper bound on `C.cosetWeight (D₁ - D₂)`. -/
theorem LinearCode.cosetWeight_sub_le_walk_length [DecidableEq F] [Fintype ι] (C : LinearCode F ι)
    {D₁ D₂ : (ι → F) ⧸ C} (p : (LinearCode.cosetGraph C).Walk D₁ D₂) :
    C.cosetWeight (D₁ - D₂) ≤ p.length := by
  induction p with
  | nil =>
    rw [sub_self]
    change C.cosetWeight (Submodule.Quotient.mk 0) ≤ 0
    rw [LinearCode.cosetWeight_mk_eq_hammingDistInf, hammingDistInf_eq_zero_of_mem C.zero_mem]
  | @cons u v w hadj p ih =>
    simp only [SimpleGraph.Walk.length_cons]
    have htri : C.cosetWeight (u - w) ≤ C.cosetWeight (u - v) + C.cosetWeight (v - w) := by
      obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective C (u - v)
      obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective C (v - w)
      have hsum : u - w = Submodule.Quotient.mk (x + y) := by
        rw [Submodule.Quotient.mk_add, hx, hy]; abel
      rw [hsum, ← hx, ← hy, LinearCode.cosetWeight_mk_eq_hammingDistInf,
        LinearCode.cosetWeight_mk_eq_hammingDistInf,
        LinearCode.cosetWeight_mk_eq_hammingDistInf]
      have hC : (C : Set (ι → F)).Nonempty := ⟨0, C.zero_mem⟩
      obtain ⟨cx, hcx, hdx⟩ := exists_mem_hammingDist_eq_hammingDistInf x hC
      obtain ⟨cy, hcy, hdy⟩ := exists_mem_hammingDist_eq_hammingDistInf y hC
      calc
        hammingDistInf (x + y) (C : Set (ι → F)) ≤ hammingDist (x + y) (cx + cy) :=
          hammingDistInf_le (C.add_mem hcx hcy)
        _ ≤ hammingDist (x + y) (cx + y) + hammingDist (cx + y) (cx + cy) :=
          hammingDist_triangle _ _ _
        _ = hammingDist x cx + hammingDist y cy := by
          have h1 : hammingDist (x + y) (cx + y) = hammingDist x cx := by
            rw [hammingDist_eq_hammingNorm, hammingDist_eq_hammingNorm]; congr 1; abel
          have h2 : hammingDist (cx + y) (cx + cy) = hammingDist y cy := by
            rw [hammingDist_eq_hammingNorm, hammingDist_eq_hammingNorm]; congr 1; abel
          rw [h1, h2]
        _ = hammingDistInf x (C : Set (ι → F)) + hammingDistInf y (C : Set (ι → F)) := by
          rw [hdx, hdy]
    have h1 : C.cosetWeight (u - v) = 1 := (LinearCode.cosetGraph_adj_iff C u v).mp hadj
    omega

/-- Any two cosets `D₁, D₂` are connected in `LinearCode.cosetGraph C` by a walk of length at most
`C.cosetWeight (D₁ - D₂)`. -/
theorem LinearCode.exists_walk_cosetGraph_le [DecidableEq F] [Fintype ι] (C : LinearCode F ι)
    (D₁ D₂ : (ι → F) ⧸ C) :
    ∃ p : (LinearCode.cosetGraph C).Walk D₁ D₂, p.length ≤ C.cosetWeight (D₁ - D₂) := by
  classical
  suffices ∀ k : ℕ, ∀ D₁ D₂ : (ι → F) ⧸ C, C.cosetWeight (D₁ - D₂) = k →
      ∃ p : (LinearCode.cosetGraph C).Walk D₁ D₂, p.length ≤ k from
    this (C.cosetWeight (D₁ - D₂)) D₁ D₂ rfl
  intro k
  induction k with
  | zero =>
    intro D₁ D₂ h0
    obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective C D₁
    obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective C D₂
    rw [← Submodule.Quotient.mk_sub, LinearCode.cosetWeight_mk_eq_hammingDistInf] at h0
    have hC : (C : Set (ι → F)).Nonempty := ⟨0, C.zero_mem⟩
    obtain ⟨c, hc, hdc⟩ := exists_mem_hammingDist_eq_hammingDistInf (x₁ - x₂) hC
    rw [h0, hammingDist_eq_zero] at hdc
    have heq : (Submodule.Quotient.mk x₁ : (ι → F) ⧸ C) = Submodule.Quotient.mk x₂ :=
      (Submodule.Quotient.eq C).mpr (hdc ▸ hc)
    rw [heq]
    exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
  | succ k ih =>
    intro D₁ D₂ hk
    obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective C D₁
    obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective C D₂
    have hC : (C : Set (ι → F)).Nonempty := ⟨0, C.zero_mem⟩
    have hinf : hammingDistInf (x₁ - x₂) (C : Set (ι → F)) = k + 1 := by
      rw [← Submodule.Quotient.mk_sub, LinearCode.cosetWeight_mk_eq_hammingDistInf] at hk
      exact hk
    obtain ⟨c, hc, hdist⟩ := exists_mem_hammingDist_eq_hammingDistInf (x₁ - x₂) hC
    rw [hinf] at hdist
    have hpos : 0 < (Finset.univ.filter fun i ↦ (x₁ - x₂) i ≠ c i).card := by
      simpa [hammingDist] using (by omega : 0 < hammingDist (x₁ - x₂) c)
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    have hjne : (x₁ - x₂) j ≠ c j := (Finset.mem_filter.mp hj).2
    let x₁' : ι → F := Function.update x₁ j (x₂ j + c j)
    let D₁' : (ι → F) ⧸ C := Submodule.Quotient.mk x₁'
    have hstep_dist : hammingDist x₁ x₁' = 1 := by
      have hfilt : (Finset.univ.filter fun i ↦ x₁ i ≠ x₁' i) = {j} := by
        ext i
        by_cases hij : i = j
        · subst hij
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, x₁',
            Function.update_self, iff_true]
          intro heq
          apply hjne
          simp [Pi.sub_apply, heq]
        · simp [x₁', hij]
      rw [hammingDist, hfilt, Finset.card_singleton]
    have hdiff_dist : hammingDist (x₁' - x₂) c = k := by
      have hfilt : (Finset.univ.filter fun i ↦ (x₁' - x₂) i ≠ c i) =
          (Finset.univ.filter fun i ↦ (x₁ - x₂) i ≠ c i).erase j := by
        ext i
        by_cases hij : i = j
        · subst hij; simp [x₁', Pi.sub_apply]
        · simp [x₁', hij, Pi.sub_apply]
      have hcard : (Finset.univ.filter fun i ↦ (x₁ - x₂) i ≠ c i).card = k + 1 := hdist
      rw [hammingDist, hfilt, Finset.card_erase_of_mem hj, hcard]; omega
    have hcw_le : C.cosetWeight (D₁' - Submodule.Quotient.mk x₂) ≤ k := by
      change C.cosetWeight (Submodule.Quotient.mk x₁' - Submodule.Quotient.mk x₂) ≤ k
      rw [← Submodule.Quotient.mk_sub, LinearCode.cosetWeight_mk_eq_hammingDistInf]
      exact (hammingDistInf_le hc).trans_eq hdiff_dist
    have hstep_sub : hammingDist (x₁ - x₂) (x₁' - x₂) = 1 := by
      rw [hammingDist_eq_hammingNorm]
      have hsub : -(x₁ - x₂) + (x₁' - x₂) = -x₁ + x₁' := by abel
      rw [hsub, ← hammingDist_eq_hammingNorm]
      exact hstep_dist
    have hcases := hammingDistInf_neighbor_cases hC hstep_sub
    rw [hinf] at hcases
    have hcw_eq : C.cosetWeight (D₁' - Submodule.Quotient.mk x₂) = k := by
      have hinf' : hammingDistInf (x₁' - x₂) (C : Set (ι → F)) = k := by
        have hle' : hammingDistInf (x₁' - x₂) (C : Set (ι → F)) ≤ k := by
          simpa [D₁', ← Submodule.Quotient.mk_sub,
            LinearCode.cosetWeight_mk_eq_hammingDistInf] using hcw_le
        omega
      simpa [D₁', ← Submodule.Quotient.mk_sub,
        LinearCode.cosetWeight_mk_eq_hammingDistInf] using hinf'
    have hne : (Submodule.Quotient.mk x₁ : (ι → F) ⧸ C) ≠ D₁' := by
      intro heq
      rw [heq] at hk
      omega
    have hadj : (LinearCode.cosetGraph C).Adj (Submodule.Quotient.mk x₁) D₁' :=
      (LinearCode.cosetGraph_adj_iff_exists_neighbor C _ _).mpr
        ⟨hne, x₁, x₁', rfl, rfl, hstep_dist⟩
    obtain ⟨p, hp⟩ := ih D₁' (Submodule.Quotient.mk x₂) hcw_eq
    exact ⟨SimpleGraph.Walk.cons hadj p, by simp only [SimpleGraph.Walk.length_cons]; omega⟩

/-- The coset graph `LinearCode.cosetGraph C` of every linear code is connected. -/
theorem LinearCode.cosetGraph_connected [DecidableEq F] [Fintype ι] (C : LinearCode F ι) :
    (LinearCode.cosetGraph C).Connected where
  preconnected D₁ D₂ := by
    obtain ⟨p, _⟩ := LinearCode.exists_walk_cosetGraph_le C D₁ D₂
    exact ⟨p⟩
  nonempty := ⟨0⟩

/-- In `LinearCode.cosetGraph C`, the extended graph distance equals `C.cosetWeight (D₁ - D₂)`. -/
theorem LinearCode.cosetGraph_edist_eq_cosetWeight_sub [DecidableEq F] [Fintype ι]
    (C : LinearCode F ι) (D₁ D₂ : (ι → F) ⧸ C) :
    (LinearCode.cosetGraph C).edist D₁ D₂ = (C.cosetWeight (D₁ - D₂) : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := LinearCode.exists_walk_cosetGraph_le C D₁ D₂
    exact (SimpleGraph.edist_le p).trans (by exact_mod_cast hp)
  · rw [SimpleGraph.edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨p, rfl⟩
    exact Nat.cast_le.mpr (LinearCode.cosetWeight_sub_le_walk_length C p)

/-- In `LinearCode.cosetGraph C`, the graph distance equals `C.cosetWeight (D₁ - D₂)`. -/
@[simp] theorem LinearCode.cosetGraph_dist_eq_cosetWeight_sub [DecidableEq F] [Fintype ι]
    (C : LinearCode F ι) (D₁ D₂ : (ι → F) ⧸ C) :
    (LinearCode.cosetGraph C).dist D₁ D₂ = C.cosetWeight (D₁ - D₂) := by
  have hr : (LinearCode.cosetGraph C).Reachable D₁ D₂ :=
    (LinearCode.cosetGraph_connected C) D₁ D₂
  have h := hr.coe_dist_eq_edist
  rw [LinearCode.cosetGraph_edist_eq_cosetWeight_sub] at h
  exact_mod_cast h

/-- The diameter of `LinearCode.cosetGraph C` equals `coveringRadius C`. -/
theorem LinearCode.cosetGraph_diam [Fintype F] [DecidableEq F] [Fintype ι] (C : LinearCode F ι) :
    (LinearCode.cosetGraph C).diam = coveringRadius (C : Set (ι → F)) := by
  have hC : (C : Set (ι → F)).Nonempty := ⟨0, C.zero_mem⟩
  have hediam : (LinearCode.cosetGraph C).ediam = (coveringRadius (C : Set (ι → F)) : ℕ∞) := by
    rw [SimpleGraph.ediam_eq_iSup_iSup_edist]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun D₁ D₂ ↦ ?_
      rw [LinearCode.cosetGraph_edist_eq_cosetWeight_sub]
      obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective C (D₁ - D₂)
      rw [← hx, LinearCode.cosetWeight_mk_eq_hammingDistInf]
      exact_mod_cast hammingDistInf_le_coveringRadius hC x
    · obtain ⟨D, hD⟩ := LinearCode.exists_cosetWeight_eq_of_le_coveringRadius C le_rfl
      calc
        (coveringRadius (C : Set (ι → F)) : ℕ∞) = (C.cosetWeight (D - 0) : ℕ∞) := by
          rw [sub_zero, hD]
        _ = (LinearCode.cosetGraph C).edist D 0 :=
          (LinearCode.cosetGraph_edist_eq_cosetWeight_sub C D 0).symm
        _ ≤ ⨆ u, ⨆ v, (LinearCode.cosetGraph C).edist u v := le_iSup₂_of_le D 0 le_rfl
  change (LinearCode.cosetGraph C).ediam.toNat = coveringRadius (C : Set (ι → F))
  rw [hediam, ENat.toNat_natCast]

/-- **Brouwer–Cohen–Neumaier**: if a linear code `C` of minimum distance at least `3`
is completely regular with covering radius `ρ` and intersection array `arr`, then its coset graph
`LinearCode.cosetGraph C` is distance-regular of valency `arr.bVal 0`, diameter `ρ`, and the same
intersection array `arr`.

(The hypothesis `3 ≤ C.hammingMinDist` ensures that distinct Hamming-distance-`1` neighbors of any
word `x` lie in distinct cosets of `C`, so coset-graph neighbor counts coincide with Hamming-space
shell counts; see `not_cosetGraph_isDistanceRegular_repetitionCode_fin_two` for sharpness.) -/
theorem LinearCode.cosetGraph_isDistanceRegular [Fintype F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} [Fintype ((ι → F) ⧸ C)] {ρ : ℕ} {arr : IntersectionArray ρ}
    (hd : 3 ≤ (C : Set (ι → F)).hammingMinDist)
    (hCR : IsCompletelyRegularCode (C : Set (ι → F)) ρ arr) :
    (LinearCode.cosetGraph C).IsDistanceRegular (arr.bVal 0) ρ arr := by
  classical
  have hinj : ∀ x : ι → F, Set.InjOn (Submodule.Quotient.mk : (ι → F) → (ι → F) ⧸ C)
      {y : ι → F | hammingDist x y = 1} := by
    intro x y₁ hy₁ y₂ hy₂ hq
    by_contra hne
    have hmem : y₁ - y₂ ∈ C := (Submodule.Quotient.eq C).mp hq
    have hne0 : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr hne
    have hmin : (C : Set (ι → F)).hammingMinDist ≤ hammingDist (y₁ - y₂) 0 :=
      Set.hammingMinDist_le hmem C.zero_mem hne0
    have hdist_le : hammingDist (y₁ - y₂) 0 ≤ 2 := by
      have heq : hammingDist (y₁ - y₂) 0 = hammingDist y₁ y₂ := by
        rw [hammingDist_zero_right, hammingDist_eq_hammingNorm, ← hammingNorm_neg (-y₁ + y₂)]
        congr 1; abel
      rw [heq]
      calc
        hammingDist y₁ y₂ ≤ hammingDist y₁ x + hammingDist x y₂ := hammingDist_triangle y₁ x y₂
        _ = 1 + 1 := by rw [hammingDist_comm y₁ x, hy₁, hy₂]
        _ = 2 := rfl
    omega
  have himg_nbr : ∀ (x : ι → F) (j : ℕ),
      (Submodule.Quotient.mk : (ι → F) → (ι → F) ⧸ C) ''
        ({y : ι → F | hammingDist x y = 1} ∩ codeDistShell (C : Set (ι → F)) j) =
      (LinearCode.cosetGraph C).neighborSet (Submodule.Quotient.mk x) ∩
        (LinearCode.cosetGraph C).distSphere (0 : (ι → F) ⧸ C) j := by
    intro x j
    ext D
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_codeDistShell,
      SimpleGraph.mem_neighborSet, SimpleGraph.mem_distSphere]
    constructor
    · rintro ⟨y, ⟨hxy, hyj⟩, rfl⟩
      have hne : (Submodule.Quotient.mk x : (ι → F) ⧸ C) ≠ Submodule.Quotient.mk y := by
        intro hq
        have hmem : x - y ∈ C := (Submodule.Quotient.eq C).mp hq
        have hne0 : x - y ≠ 0 := by
          intro h0; have : x = y := sub_eq_zero.mp h0; subst this; simp at hxy
        have hmin : (C : Set (ι → F)).hammingMinDist ≤ hammingDist (x - y) 0 :=
          Set.hammingMinDist_le hmem C.zero_mem hne0
        have h1 : hammingDist (x - y) 0 = 1 := by
          rw [hammingDist_zero_right, ← hxy, hammingDist_eq_hammingNorm,
            ← hammingNorm_neg (-x + y)]
          congr 1; abel
        omega
      refine ⟨(LinearCode.cosetGraph_adj_iff_exists_neighbor C _ _).mpr
        ⟨hne, x, y, rfl, rfl, hxy⟩, ?_⟩
      rw [SimpleGraph.edist_comm, LinearCode.cosetGraph_edist_eq_cosetWeight_sub, sub_zero,
        LinearCode.cosetWeight_mk_eq_hammingDistInf, hyj]
    · rintro ⟨hadj, hdist⟩
      rw [LinearCode.cosetGraph_adj_iff_exists_neighbor] at hadj
      obtain ⟨_, v₁, v₂, hv₁, hv₂, hv12⟩ := hadj
      have hsub : x - v₁ ∈ C := (Submodule.Quotient.eq C).mp hv₁.symm
      let y : ι → F := v₂ + (x - v₁)
      have hy_mk : (Submodule.Quotient.mk y : (ι → F) ⧸ C) = D := by
        rw [← hv₂, Submodule.Quotient.eq]
        have : v₂ + (x - v₁) - v₂ = x - v₁ := by abel
        rw [this]; exact hsub
      have hxy : hammingDist x y = 1 := by
        rw [hammingDist_eq_hammingNorm]
        have : -x + y = -v₁ + v₂ := by simp only [y]; abel
        rw [this, ← hammingDist_eq_hammingNorm]
        exact hv12
      have hyj : hammingDistInf y (C : Set (ι → F)) = j := by
        rw [SimpleGraph.edist_comm, LinearCode.cosetGraph_edist_eq_cosetWeight_sub, sub_zero,
          ← hy_mk, LinearCode.cosetWeight_mk_eq_hammingDistInf] at hdist
        exact_mod_cast hdist
      exact ⟨y, ⟨hxy, hyj⟩, hy_mk⟩
  have hncard_zero : ∀ (x : ι → F) (j : ℕ),
      (LinearCode.cosetGraph C).neighborSphereCount (0 : (ι → F) ⧸ C)
        (Submodule.Quotient.mk x) j = neighborShellCount (C : Set (ι → F)) x j := by
    intro x j
    rw [SimpleGraph.neighborSphereCount_def, ← himg_nbr x j, neighborShellCount]
    exact ((hinj x).mono Set.inter_subset_left).ncard_image
  have hncard_any : ∀ (D₁ D₂ : (ι → F) ⧸ C) (j : ℕ),
      (LinearCode.cosetGraph C).neighborSphereCount D₁ D₂ j =
        (LinearCode.cosetGraph C).neighborSphereCount (0 : (ι → F) ⧸ C) (D₂ - D₁) j := by
    intro D₁ D₂ j
    have h := (LinearCode.cosetGraphIsoOfAdd C (-D₁)).neighborSphereCount_eq D₁ D₂ j
    change (LinearCode.cosetGraph C).neighborSphereCount (D₁ + -D₁) (D₂ + -D₁) j =
      (LinearCode.cosetGraph C).neighborSphereCount D₁ D₂ j at h
    rw [add_neg_cancel, ← sub_eq_add_neg] at h
    exact h.symm
  have hreg : ∀ D : (ι → F) ⧸ C, ((LinearCode.cosetGraph C).neighborSet D).ncard = arr.bVal 0 := by
    intro D
    let hiso := LinearCode.cosetGraphIsoOfAdd C (-D)
    have hdeg_eq : ((LinearCode.cosetGraph C).neighborSet D).ncard =
        ((LinearCode.cosetGraph C).neighborSet 0).ncard := by
      have himg : hiso '' (LinearCode.cosetGraph C).neighborSet D =
          (LinearCode.cosetGraph C).neighborSet 0 := by
        ext E
        simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
        constructor
        · rintro ⟨w, hDw, rfl⟩
          have h0 : hiso D = 0 := by change D + -D = 0; exact add_neg_cancel D
          rw [← h0]; exact hiso.map_rel_iff.mpr hDw
        · intro h0E
          refine ⟨hiso.symm E, ?_, hiso.apply_symm_apply E⟩
          have h0 : hiso D = 0 := by change D + -D = 0; exact add_neg_cancel D
          exact hiso.map_rel_iff.mp (by rw [h0, hiso.apply_symm_apply]; exact h0E)
      rw [← himg, Set.ncard_image_of_injective _ hiso.injective]
    rw [hdeg_eq]
    have hset : (LinearCode.cosetGraph C).neighborSet (0 : (ι → F) ⧸ C) =
        (LinearCode.cosetGraph C).neighborSet (0 : (ι → F) ⧸ C) ∩
          (LinearCode.cosetGraph C).distSphere (0 : (ι → F) ⧸ C) 1 := by
      ext E
      simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, SimpleGraph.mem_distSphere,
        iff_self_and]
      intro hadj
      have h1 : (LinearCode.cosetGraph C).edist 0 E = 1 :=
        SimpleGraph.edist_eq_one_iff_adj.mpr hadj
      exact h1
    rw [hset]
    change (LinearCode.cosetGraph C).neighborSphereCount 0 (Submodule.Quotient.mk 0) 1 = arr.bVal 0
    rw [hncard_zero 0 1]
    exact hCR.bVal_spec (mem_codeDistShell.mpr (hammingDistInf_eq_zero_of_mem C.zero_mem))
  refine ⟨LinearCode.cosetGraph_connected C, hreg,
    by rw [LinearCode.cosetGraph_diam, hCR.coveringRadius_eq],
    fun D₁ D₂ i hdist ↦ ?_, fun D₁ D₂ i hdist ↦ ?_⟩
  · rw [hncard_any]
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective C (D₂ - D₁)
    rw [← hx, hncard_zero]
    have hx_shell : x ∈ codeDistShell (C : Set (ι → F)) (i.val + 1) := by
      rw [mem_codeDistShell, ← LinearCode.cosetWeight_mk_eq_hammingDistInf, hx,
        ← LinearCode.cosetGraph_dist_eq_cosetWeight_sub, SimpleGraph.dist_comm, hdist]
    have hc := hCR.cVal_spec (by omega : 1 ≤ i.val + 1) hx_shell
    rw [IntersectionArray.cVal_eq_of_pos_le _ (by omega) i.isLt] at hc
    simpa using hc
  · rw [hncard_any]
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective C (D₂ - D₁)
    rw [← hx, hncard_zero]
    have hx_shell : x ∈ codeDistShell (C : Set (ι → F)) i.val := by
      rw [mem_codeDistShell, ← LinearCode.cosetWeight_mk_eq_hammingDistInf, hx,
        ← LinearCode.cosetGraph_dist_eq_cosetWeight_sub, SimpleGraph.dist_comm, hdist]
    have hb := hCR.bVal_spec hx_shell
    rw [IntersectionArray.bVal_eq_of_lt _ i.isLt] at hb
    exact hb

/-- **Solé / Brouwer–Cohen–Neumaier**: if a linear code `C` is completely transitive, then
its coset graph `LinearCode.cosetGraph C` is distance-transitive. -/
theorem LinearCode.cosetGraph_isDistanceTransitive [DecidableEq F] [Fintype ι] {C : LinearCode F ι}
    (hCT : IsCompletelyTransitiveCode C) :
    (LinearCode.cosetGraph C).IsDistanceTransitive := by
  rw [SimpleGraph.isDistanceTransitive_iff_connected_and_dist]
  refine ⟨LinearCode.cosetGraph_connected C, fun u₁ v₁ u₂ v₂ hdist ↦ ?_⟩
  rw [LinearCode.cosetGraph_dist_eq_cosetWeight_sub,
    LinearCode.cosetGraph_dist_eq_cosetWeight_sub] at hdist
  have hcw : C.cosetWeight (v₁ - u₁) = C.cosetWeight (v₂ - u₂) := by
    have h1 : C.cosetWeight (v₁ - u₁) = C.cosetWeight (u₁ - v₁) := by
      rw [← LinearCode.cosetGraph_dist_eq_cosetWeight_sub,
        ← LinearCode.cosetGraph_dist_eq_cosetWeight_sub, SimpleGraph.dist_comm]
    have h2 : C.cosetWeight (v₂ - u₂) = C.cosetWeight (u₂ - v₂) := by
      rw [← LinearCode.cosetGraph_dist_eq_cosetWeight_sub,
        ← LinearCode.cosetGraph_dist_eq_cosetWeight_sub, SimpleGraph.dist_comm]
    rw [h1, h2, hdist]
  obtain ⟨g, hg⟩ := hCT hcw
  let φ : LinearCode.cosetGraph C ≃g LinearCode.cosetGraph C :=
    ((LinearCode.cosetGraphIsoOfAdd C (-u₁)).trans (LinearCode.cosetGraphIsoOfAut g)).trans
      (LinearCode.cosetGraphIsoOfAdd C u₂)
  refine ⟨φ, ?_, ?_⟩
  · change LinearCode.autQuotientEquiv g (u₁ + -u₁) + u₂ = u₂
    simp
  · change LinearCode.autQuotientEquiv g (v₁ + -u₁) + u₂ = v₂
    have hsub : v₁ + -u₁ = v₁ - u₁ := (sub_eq_add_neg v₁ u₁).symm
    rw [hsub, hg, sub_add_cancel]

/-- If a linear code `C` has covering radius at least `2` and a unique coset of maximum weight
`coveringRadius C`, then its coset graph `LinearCode.cosetGraph C` is antipodal. -/
theorem LinearCode.cosetGraph_isAntipodal_of_unique_max_cosetWeight [Fintype F] [DecidableEq F]
    [Fintype ι] {C : LinearCode F ι} (hρ : 2 ≤ coveringRadius (C : Set (ι → F)))
    (huniq : ∃! E : (ι → F) ⧸ C, C.cosetWeight E = coveringRadius (C : Set (ι → F))) :
    (LinearCode.cosetGraph C).IsAntipodal := by
  refine SimpleGraph.isAntipodal_of_existsUnique_dist_eq_diam (LinearCode.cosetGraph_connected C)
    (by rw [LinearCode.cosetGraph_diam]; exact hρ) fun D ↦ ?_
  obtain ⟨E, hE, hEuniq⟩ := huniq
  refine ⟨D - E, ?_, fun D' hD' ↦ ?_⟩
  · dsimp only
    rw [LinearCode.cosetGraph_dist_eq_cosetWeight_sub, LinearCode.cosetGraph_diam,
      sub_sub_cancel, hE]
  · dsimp only at hD'
    rw [LinearCode.cosetGraph_dist_eq_cosetWeight_sub, LinearCode.cosetGraph_diam] at hD'
    have hEq : D - D' = E := hEuniq (D - D') hD'
    have : D' = D - (D - D') := by abel
    rw [this, hEq]

/-- If a linear code `C` has covering radius at least `2` and a unique coset of maximum weight
`coveringRadius C`, then its coset graph `LinearCode.cosetGraph C` is imprimitive. -/
theorem LinearCode.cosetGraph_isImprimitive_of_unique_max_cosetWeight [Fintype F] [DecidableEq F]
    [Fintype ι] {C : LinearCode F ι} (hρ : 2 ≤ coveringRadius (C : Set (ι → F)))
    (huniq : ∃! E : (ι → F) ⧸ C, C.cosetWeight E = coveringRadius (C : Set (ι → F))) :
    (LinearCode.cosetGraph C).IsImprimitive := by
  have _ : Finite ((ι → F) ⧸ C) := Finite.of_surjective _ (Submodule.Quotient.mk_surjective C)
  exact (LinearCode.cosetGraph_isAntipodal_of_unique_max_cosetWeight hρ huniq).isImprimitive

end CosetGraph

/-! ### 5. Non-Vacuity and Sharpness Witnesses (`[Nontrivial]` Carriers) -/

section Witnesses

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod3_cases (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma mem_repThreeCode_iff (x : Fin 3 → ZMod 2) :
    x ∈ repetitionCode (ZMod 2) (Fin 3) ↔ x 0 = x 1 ∧ x 1 = x 2 := by
  rw [mem_repetitionCode]
  refine ⟨fun ⟨a, ha⟩ ↦ by subst ha; simp, fun ⟨h01, h12⟩ ↦ ⟨x 0, ?_⟩⟩
  ext i; fin_cases i <;> simp [h01, h12]

private lemma hammingDistInf_repThreeCode (x : Fin 3 → ZMod 2) :
    hammingDistInf x (repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) =
      if x 0 = x 1 ∧ x 1 = x 2 then 0 else 1 := by
  have hC : (repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)).Nonempty :=
    ⟨0, (repetitionCode (ZMod 2) (Fin 3)).zero_mem⟩
  split_ifs with h
  · exact hammingDistInf_eq_zero_of_mem ((mem_repThreeCode_iff x).mpr h)
  · have hne0 : hammingDistInf x (repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) ≠ 0 := by
      intro h0
      obtain ⟨c, hc, hdc⟩ := exists_mem_hammingDist_eq_hammingDistInf x hC
      exact h ((mem_repThreeCode_iff x).mp ((hammingDist_eq_zero.mp (hdc.trans h0)) ▸ hc))
    have h0C : (0 : Fin 3 → ZMod 2) ∈ repetitionCode (ZMod 2) (Fin 3) := Submodule.zero_mem _
    have h1C : Function.const (Fin 3) (1 : ZMod 2) ∈ repetitionCode (ZMod 2) (Fin 3) :=
      (mem_repThreeCode_iff _).mpr ⟨rfl, rfl⟩
    have hx : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
    have hle1 : hammingDistInf x (repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) ≤ 1 := by
      rcases zmod2_eq_zero_or_one (x 0) with h0 | h0 <;>
        rcases zmod2_eq_zero_or_one (x 1) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (x 2) with h2 | h2
      · exact absurd ⟨h0.trans h1.symm, h1.trans h2.symm⟩ h
      · exact (hammingDistInf_le h0C).trans_eq (by rw [hx, h0, h1, h2]; decide)
      · exact (hammingDistInf_le h0C).trans_eq (by rw [hx, h0, h1, h2]; decide)
      · exact (hammingDistInf_le h1C).trans_eq (by rw [hx, h0, h1, h2]; decide)
      · exact (hammingDistInf_le h0C).trans_eq (by rw [hx, h0, h1, h2]; decide)
      · exact (hammingDistInf_le h1C).trans_eq (by rw [hx, h0, h1, h2]; decide)
      · exact (hammingDistInf_le h1C).trans_eq (by rw [hx, h0, h1, h2]; decide)
      · exact absurd ⟨h0.trans h1.symm, h1.trans h2.symm⟩ h
    omega

/-- The binary repetition code of length `3` has covering radius `1`. -/
theorem coveringRadius_repetitionCode_fin_three :
    coveringRadius (repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) = 1 := by
  have hC : (repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)).Nonempty :=
    ⟨0, (repetitionCode (ZMod 2) (Fin 3)).zero_mem⟩
  refine le_antisymm ?_ ?_
  · rw [coveringRadius_le_iff hC]
    intro x
    obtain ⟨c, hc, hdc⟩ := exists_mem_hammingDist_eq_hammingDistInf x hC
    refine ⟨c, hc, mem_hammingBall.mpr ?_⟩
    rw [hammingDist_comm, hdc, hammingDistInf_repThreeCode]; split_ifs <;> omega
  · have h1 : hammingDistInf (Pi.single (0 : Fin 3) (1 : ZMod 2))
        (repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) = 1 := by
      rw [hammingDistInf_repThreeCode, ite_eq_right_iff.mpr (by decide)]
    simpa [h1] using hammingDistInf_le_coveringRadius hC (Pi.single (0 : Fin 3) (1 : ZMod 2))

private noncomputable def repThreeAutOfPerm (π : Equiv.Perm (Fin 3)) :
    monomialAut (repetitionCode (ZMod 2) (Fin 3)) :=
  ⟨LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) π.symm, permutationAut_le_monomialAut <| by
    rw [mem_permutationAut]
    refine ⟨mem_permutationGroup.mpr ⟨π, rfl⟩, ?_⟩
    ext x
    simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, mem_repThreeCode_iff]
    refine ⟨fun ⟨y, ⟨h01, h12⟩, hy⟩ ↦ ?_, fun ⟨h01, h12⟩ ↦ ⟨x ∘ π, ?_, by ext i; simp⟩⟩
    · have hc : ∀ i j : Fin 3, y i = y j := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp_all
      subst hy; exact ⟨hc _ _, hc _ _⟩
    · have hc : ∀ i j : Fin 3, x i = x j := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp_all
      exact ⟨hc _ _, hc _ _⟩⟩

/-- **Positive witness**: the binary repetition code `repetitionCode (ZMod 2) (Fin 3)` is
completely transitive (and hence completely regular with distance-transitive coset graph). -/
theorem isCompletelyTransitiveCode_repetitionCode_fin_three :
    IsCompletelyTransitiveCode (repetitionCode (ZMod 2) (Fin 3)) := by
  intro D₁ D₂ hcw
  obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective (repetitionCode (ZMod 2) (Fin 3)) D₁
  obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective (repetitionCode (ZMod 2) (Fin 3)) D₂
  rw [LinearCode.cosetWeight_mk_eq_hammingDistInf, LinearCode.cosetWeight_mk_eq_hammingDistInf,
    hammingDistInf_repThreeCode, hammingDistInf_repThreeCode] at hcw
  by_cases h1 : x₁ 0 = x₁ 1 ∧ x₁ 1 = x₁ 2
  · have h2 : x₂ 0 = x₂ 1 ∧ x₂ 1 = x₂ 2 := by
      by_contra h2; simp [h1, h2] at hcw
    refine ⟨1, ?_⟩
    rw [LinearCode.autQuotientEquiv_mk, Submodule.Quotient.eq]
    change x₁ - x₂ ∈ repetitionCode (ZMod 2) (Fin 3)
    exact (repetitionCode (ZMod 2) (Fin 3)).sub_mem ((mem_repThreeCode_iff x₁).mpr h1)
      ((mem_repThreeCode_iff x₂).mpr h2)
  · have h2 : ¬ (x₂ 0 = x₂ 1 ∧ x₂ 1 = x₂ 2) := fun h2 ↦ by simp [h1, h2] at hcw
    have hex_unit : ∀ x : Fin 3 → ZMod 2, ¬ (x 0 = x 1 ∧ x 1 = x 2) →
        ∃ i : Fin 3, x - Pi.single i (1 : ZMod 2) ∈ repetitionCode (ZMod 2) (Fin 3) := by
      intro x hx
      have hxp : x = ![x 0, x 1, x 2] := by ext k; fin_cases k <;> rfl
      rcases zmod2_eq_zero_or_one (x 0) with ha | ha <;>
        rcases zmod2_eq_zero_or_one (x 1) with hb | hb <;>
        rcases zmod2_eq_zero_or_one (x 2) with hc | hc
      · exact absurd ⟨ha.trans hb.symm, hb.trans hc.symm⟩ hx
      · exact ⟨2, (mem_repThreeCode_iff _).mpr (by rw [hxp, ha, hb, hc]; decide)⟩
      · exact ⟨1, (mem_repThreeCode_iff _).mpr (by rw [hxp, ha, hb, hc]; decide)⟩
      · exact ⟨0, (mem_repThreeCode_iff _).mpr (by rw [hxp, ha, hb, hc]; decide)⟩
      · exact ⟨0, (mem_repThreeCode_iff _).mpr (by rw [hxp, ha, hb, hc]; decide)⟩
      · exact ⟨1, (mem_repThreeCode_iff _).mpr (by rw [hxp, ha, hb, hc]; decide)⟩
      · exact ⟨2, (mem_repThreeCode_iff _).mpr (by rw [hxp, ha, hb, hc]; decide)⟩
      · exact absurd ⟨ha.trans hb.symm, hb.trans hc.symm⟩ hx
    obtain ⟨i₁, hi₁⟩ := hex_unit x₁ h1
    obtain ⟨i₂, hi₂⟩ := hex_unit x₂ h2
    refine ⟨repThreeAutOfPerm (Equiv.swap i₁ i₂), ?_⟩
    rw [LinearCode.autQuotientEquiv_mk, Submodule.Quotient.eq]
    have hsub1 : (repThreeAutOfPerm (Equiv.swap i₁ i₂)).val (x₁ - Pi.single i₁ 1) ∈
        repetitionCode (ZMod 2) (Fin 3) := (monomialAut_mem_iff _ _).mpr hi₁
    have hact : (repThreeAutOfPerm (Equiv.swap i₁ i₂)).val (Pi.single i₁ (1 : ZMod 2)) =
        Pi.single i₂ (1 : ZMod 2) := by
      ext j
      change (Pi.single i₁ (1 : ZMod 2) : Fin 3 → ZMod 2) ((Equiv.swap i₁ i₂) j) =
        (Pi.single i₂ (1 : ZMod 2) : Fin 3 → ZMod 2) j
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j <;> decide
    have hcomb : (repThreeAutOfPerm (Equiv.swap i₁ i₂)).val x₁ - x₂ =
        (repThreeAutOfPerm (Equiv.swap i₁ i₂)).val (x₁ - Pi.single i₁ 1) -
          (x₂ - Pi.single i₂ 1) := by
      rw [map_sub, hact]; abel
    rw [hcomb]
    exact (repetitionCode (ZMod 2) (Fin 3)).sub_mem hsub1 hi₂

private noncomputable def repThreeZMod3Aut (u : (ZMod 3)ˣ) (π : Equiv.Perm (Fin 3)) :
    monomialAut (repetitionCode (ZMod 3) (Fin 3)) :=
  ⟨monomialEquiv (fun _ ↦ u) π, by
    rw [mem_monomialAut]
    refine ⟨monomialEquiv_mem_monomialGroup (fun _ ↦ u) π, ?_⟩
    ext x
    simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, mem_repetitionCode]
    constructor
    · rintro ⟨y, ⟨a, rfl⟩, rfl⟩
      exact ⟨(u : ZMod 3) * a, by ext j; simp [monomialEquiv_apply]⟩
    · rintro ⟨a, rfl⟩
      refine ⟨Function.const (Fin 3) ((u⁻¹ : (ZMod 3)ˣ) * a), ⟨_, rfl⟩, ?_⟩
      ext j
      simp only [monomialEquiv_apply, Function.const_apply]
      rw [← mul_assoc, Units.val_inv_eq_inv_val, mul_inv_cancel₀ u.ne_zero, one_mul]⟩

private lemma repThreeZMod3_cw_single (i : Fin 3) (a : ZMod 3) (ha : a ≠ 0) :
    LinearCode.cosetWeight (repetitionCode (ZMod 3) (Fin 3))
      (Submodule.Quotient.mk (Pi.single i a)) = 1 := by
  let C : LinearCode (ZMod 3) (Fin 3) := repetitionCode (ZMod 3) (Fin 3)
  rw [LinearCode.cosetWeight_mk_eq_hammingDistInf]
  change hammingDistInf (Pi.single i a) (C : Set (Fin 3 → ZMod 3)) = 1
  refine le_antisymm ((hammingDistInf_le C.zero_mem).trans_eq (by
    fin_cases i <;> revert a <;> decide)) ?_
  by_contra hlt
  obtain ⟨c, hc, hdc⟩ := exists_mem_hammingDist_eq_hammingDistInf (Pi.single i a) ⟨0, C.zero_mem⟩
  obtain ⟨b, hb⟩ := (mem_repetitionCode (ZMod 3) (Fin 3)).mp hc
  subst hb
  have heq : Pi.single i a = Function.const (Fin 3) b := hammingDist_eq_zero.mp (by omega)
  have hj : ∃ j : Fin 3, j ≠ i := by
    fin_cases i <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
  rcases hj with ⟨j, hji⟩
  have hi0 := congrFun heq i; have hj0 := congrFun heq j
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne hji, Function.const_apply] at hi0 hj0
  exact ha (hi0.trans hj0.symm)

private lemma repThreeZMod3_coset_cases (x : Fin 3 → ZMod 3) :
    let C : LinearCode (ZMod 3) (Fin 3) := repetitionCode (ZMod 3) (Fin 3)
    (Submodule.Quotient.mk x = (0 : (Fin 3 → ZMod 3) ⧸ C) ∧
        C.cosetWeight (Submodule.Quotient.mk x) = 0) ∨
      ((∃ (i : Fin 3) (a : ZMod 3), a ≠ 0 ∧ Submodule.Quotient.mk x =
          (Submodule.Quotient.mk (Pi.single i a) : (Fin 3 → ZMod 3) ⧸ C)) ∧
        C.cosetWeight (Submodule.Quotient.mk x) = 1) ∨
      ((Submodule.Quotient.mk x = (Submodule.Quotient.mk ![0, 1, 2] : (Fin 3 → ZMod 3) ⧸ C) ∨
          Submodule.Quotient.mk x = (Submodule.Quotient.mk ![0, 2, 1] : (Fin 3 → ZMod 3) ⧸ C)) ∧
        C.cosetWeight (Submodule.Quotient.mk x) = 2) := by
  intro C
  have hC : (C : Set (Fin 3 → ZMod 3)).Nonempty := ⟨0, C.zero_mem⟩
  let x' : Fin 3 → ZMod 3 := x - Function.const (Fin 3) (x 0)
  have hx_eq : (Submodule.Quotient.mk x : (Fin 3 → ZMod 3) ⧸ C) = Submodule.Quotient.mk x' := by
    rw [Submodule.Quotient.eq]
    have : x - x' = Function.const (Fin 3) (x 0) := by ext i; simp [x']
    rw [this, mem_repetitionCode]; exact ⟨x 0, rfl⟩
  have hx' : x' = ![0, x' 1, x' 2] := by ext i; fin_cases i <;> simp [x']
  rw [hx_eq, hx']
  have hcase1 : ∀ {y : Fin 3 → ZMod 3} (i : Fin 3) (a : ZMod 3), a ≠ 0 →
      (Submodule.Quotient.mk y : (Fin 3 → ZMod 3) ⧸ C) = Submodule.Quotient.mk (Pi.single i a) →
      ((∃ (i : Fin 3) (a : ZMod 3), a ≠ 0 ∧ (Submodule.Quotient.mk y : (Fin 3 → ZMod 3) ⧸ C) =
          Submodule.Quotient.mk (Pi.single i a)) ∧
        C.cosetWeight (Submodule.Quotient.mk y) = 1) := by
    intro y i a ha heq
    exact ⟨⟨i, a, ha, heq⟩, by rw [heq]; exact repThreeZMod3_cw_single i a ha⟩
  have hwt_two : ∀ y : Fin 3 → ZMod 3, y = ![0, 1, 2] ∨ y = ![0, 2, 1] →
      hammingDistInf y (C : Set (Fin 3 → ZMod 3)) = 2 := by
    intro y hy
    obtain ⟨c, hc, hdc⟩ := exists_mem_hammingDist_eq_hammingDistInf y hC
    obtain ⟨b, hb⟩ := (mem_repetitionCode (ZMod 3) (Fin 3)).mp hc
    subst hb
    refine le_antisymm ?_ ?_
    · rcases hy with rfl | rfl <;> exact (hammingDistInf_le C.zero_mem).trans_eq (by decide)
    · rw [← hdc]
      rcases hy with rfl | rfl <;> fin_cases b <;> decide
  rcases zmod3_cases (x' 1) with h1 | h1 | h1 <;>
    rcases zmod3_cases (x' 2) with h2 | h2 | h2 <;>
    rw [h1, h2]
  · have hz : (![0, 0, 0] : Fin 3 → ZMod 3) = 0 := by decide
    rw [hz]
    exact Or.inl ⟨Submodule.Quotient.mk_zero C, by
      rw [LinearCode.cosetWeight_mk_eq_hammingDistInf]
      exact hammingDistInf_eq_zero_of_mem C.zero_mem⟩
  · exact Or.inr (Or.inl (hcase1 2 1 (by decide) (by rw [Submodule.Quotient.eq]; simp [show
      (![0, 0, 1] : Fin 3 → ZMod 3) - Pi.single 2 1 = 0 by decide])))
  · exact Or.inr (Or.inl (hcase1 2 2 (by decide) (by rw [Submodule.Quotient.eq]; simp [show
      (![0, 0, 2] : Fin 3 → ZMod 3) - Pi.single 2 2 = 0 by decide])))
  · exact Or.inr (Or.inl (hcase1 1 1 (by decide) (by rw [Submodule.Quotient.eq]; simp [show
      (![0, 1, 0] : Fin 3 → ZMod 3) - Pi.single 1 1 = 0 by decide])))
  · exact Or.inr (Or.inl (hcase1 0 2 (by decide)
      (by rw [Submodule.Quotient.eq, mem_repetitionCode]; exact ⟨1, by decide⟩)))
  · exact Or.inr (Or.inr ⟨Or.inl rfl, by
      rw [LinearCode.cosetWeight_mk_eq_hammingDistInf]; exact hwt_two _ (Or.inl rfl)⟩)
  · exact Or.inr (Or.inl (hcase1 1 2 (by decide) (by rw [Submodule.Quotient.eq]; simp [show
      (![0, 2, 0] : Fin 3 → ZMod 3) - Pi.single 1 2 = 0 by decide])))
  · exact Or.inr (Or.inr ⟨Or.inr rfl, by
      rw [LinearCode.cosetWeight_mk_eq_hammingDistInf]; exact hwt_two _ (Or.inr rfl)⟩)
  · exact Or.inr (Or.inl (hcase1 0 1 (by decide)
      (by rw [Submodule.Quotient.eq, mem_repetitionCode]; exact ⟨2, by decide⟩)))

/-- **Ternary witness (`|F| ≥ 3`, `d(C) ≥ 3`)**: `repetitionCode (ZMod 3) (Fin 3)` is
completely transitive under `monomialAut` (having covering radius `2` and minimum distance `3`). -/
theorem isCompletelyTransitiveCode_repetitionCode_fin_three_zmod_three :
    IsCompletelyTransitiveCode (repetitionCode (ZMod 3) (Fin 3)) := by
  intro D₁ D₂ hcw
  obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective (repetitionCode (ZMod 3) (Fin 3)) D₁
  obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective (repetitionCode (ZMod 3) (Fin 3)) D₂
  rcases repThreeZMod3_coset_cases x₁ with ⟨h1, hw1⟩ | ⟨⟨i₁, a₁, ha₁, h1⟩, hw1⟩ | ⟨h1, hw1⟩ <;>
    rcases repThreeZMod3_coset_cases x₂ with ⟨h2, hw2⟩ | ⟨⟨i₂, a₂, ha₂, h2⟩, hw2⟩ | ⟨h2, hw2⟩
  · exact ⟨1, by simp [h1, h2]⟩
  · exfalso; rw [hw1, hw2] at hcw; exact (by decide : 0 ≠ 1) hcw
  · exfalso; rw [hw1, hw2] at hcw; exact (by decide : 0 ≠ 2) hcw
  · exfalso; rw [hw1, hw2] at hcw; exact (by decide : 1 ≠ 0) hcw
  · refine ⟨repThreeZMod3Aut (Units.mk0 (a₂ / a₁) (div_ne_zero ha₂ ha₁)) (Equiv.swap i₁ i₂), ?_⟩
    rw [h1, h2, LinearCode.autQuotientEquiv_mk]
    congr 1; ext j
    simp only [repThreeZMod3Aut, monomialEquiv_apply, Units.val_mk0, Equiv.symm_swap]
    by_cases hj : j = i₂
    · subst hj; simp [div_mul_cancel₀ _ ha₁]
    · have hne : Equiv.swap i₁ i₂ j ≠ i₁ := fun h ↦ hj <| by
        simpa using congrArg (Equiv.swap i₁ i₂) h
      simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hj]
  · exfalso; rw [hw1, hw2] at hcw; exact (by decide : 1 ≠ 2) hcw
  · exfalso; rw [hw1, hw2] at hcw; exact (by decide : 2 ≠ 0) hcw
  · exfalso; rw [hw1, hw2] at hcw; exact (by decide : 2 ≠ 1) hcw
  · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact ⟨1, by simp [h1, h2]⟩
    · refine ⟨repThreeZMod3Aut (-1) (Equiv.refl (Fin 3)), ?_⟩
      rw [h1, h2, LinearCode.autQuotientEquiv_mk]; congr 1; ext j
      simp only [repThreeZMod3Aut, monomialEquiv_apply, Equiv.refl_symm, Equiv.refl_apply,
        Units.val_neg, Units.val_one]
      fin_cases j <;> decide
    · refine ⟨repThreeZMod3Aut (-1) (Equiv.refl (Fin 3)), ?_⟩
      rw [h1, h2, LinearCode.autQuotientEquiv_mk]; congr 1; ext j
      simp only [repThreeZMod3Aut, monomialEquiv_apply, Equiv.refl_symm, Equiv.refl_apply,
        Units.val_neg, Units.val_one]
      fin_cases j <;> decide
    · exact ⟨1, by simp [h1, h2]⟩

-- Complement-invariance separation for `IsAntipodalCode`: the binary `[3, 1, 3]_2` repetition code
-- is antipodal, whereas `{1}` contains `1` yet fails `IsAntipodalCode`.
example : IsAntipodalCode (repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) ∧
    ¬ IsAntipodalCode ({Function.const (Fin 3) (1 : ZMod 2)} : Set (Fin 3 → ZMod 2)) := by
  refine ⟨isAntipodalCode_linearCode_iff.mpr ((mem_repThreeCode_iff _).mpr ⟨rfl, rfl⟩), fun h ↦ ?_⟩
  have hmem := h (Function.const (Fin 3) (1 : ZMod 2)) (Set.mem_singleton _)
  exact zero_ne_one (by simpa using congrFun (Set.mem_singleton_iff.mp hmem) 0 : (0 : ZMod 2) = 1)

-- Non-binary separation between `permutationAut` and `monomialAut`: on
-- `repetitionCode (ZMod 3) (Fin 3)`, `Pi.single 0 1` and `Pi.single 0 2` both lie in weight-`1`
-- cosets, yet no `g : permutationAut` maps one coset to the other.
example :
    let C : LinearCode (ZMod 3) (Fin 3) := repetitionCode (ZMod 3) (Fin 3)
    C.cosetWeight (Submodule.Quotient.mk (Pi.single 0 1)) = 1 ∧
      C.cosetWeight (Submodule.Quotient.mk (Pi.single 0 2)) = 1 ∧
      ¬ ∃ g : permutationAut C,
        Submodule.Quotient.mk (g.val (Pi.single (0 : Fin 3) (1 : ZMod 3))) =
          (Submodule.Quotient.mk (Pi.single (0 : Fin 3) (2 : ZMod 3)) : (Fin 3 → ZMod 3) ⧸ C) := by
  intro C
  refine ⟨repThreeZMod3_cw_single 0 1 (by decide), repThreeZMod3_cw_single 0 2 (by decide), ?_⟩
  rintro ⟨g, hg⟩
  obtain ⟨π, hπ⟩ := mem_permutationGroup.mp (mem_permutationAut.mp g.property).1
  obtain ⟨a, ha⟩ := (mem_repetitionCode (ZMod 3) (Fin 3)).mp ((Submodule.Quotient.eq _).mp hg)
  have hgval : ∀ i : Fin 3,
      g.val (Pi.single (0 : Fin 3) (1 : ZMod 3)) i =
        (Pi.single (0 : Fin 3) (1 : ZMod 3) : Fin 3 → ZMod 3) (π.symm i) :=
    fun i ↦ by rw [← hπ]; rfl
  let k : Fin 3 := if π 0 = 1 then 2 else 1
  have hk0 : k ≠ 0 := by dsimp [k]; split_ifs <;> decide
  have hkπ : k ≠ π 0 := by
    dsimp [k]; split_ifs with h
    · rw [h]; decide
    · exact Ne.symm h
  have ha0 : a = 0 := by
    have hk := congrFun ha k
    have hs : π.symm k ≠ 0 := fun h ↦ hkπ (by simpa using congrArg π h)
    simpa [hgval k, Pi.single_eq_of_ne hk0, Pi.single_eq_of_ne hs] using hk
  subst ha0
  have h0 := congrFun ha 0
  simp only [Function.const_apply, Pi.sub_apply, hgval 0, Pi.single_eq_same] at h0
  by_cases hs0 : π.symm 0 = 0
  · rw [hs0, Pi.single_eq_same] at h0; exact (by decide : (0 : ZMod 3) ≠ 1 - 2) h0
  · rw [Pi.single_eq_of_ne hs0] at h0; exact (by decide : (0 : ZMod 3) ≠ 0 - 2) h0

/-- **Positive witness**: the binary repetition code `repetitionCode (ZMod 2) (Fin 3)` is
completely regular with intersection array `(3; 1)` (valency `3`, covering radius `1`,
coset graph $K_4$). -/
theorem isCompletelyRegularCode_repetitionCode_fin_three :
    IsCompletelyRegularCode (repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) 1
      ⟨fun _ ↦ 3, fun _ ↦ 1⟩ := by
  have hC : (repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)).Nonempty :=
    ⟨0, (repetitionCode (ZMod 2) (Fin 3)).zero_mem⟩
  have hcount : ∀ (x : Fin 3 → ZMod 2) (j : ℕ),
      neighborShellCount (repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) x j =
        (Finset.univ.filter fun y : Fin 3 → ZMod 2 ↦
          hammingDist x y = 1 ∧ (if y 0 = y 1 ∧ y 1 = y 2 then 0 else 1) = j).card := by
    intro x j
    rw [neighborShellCount, ← Set.ncard_coe_finset]
    congr 1; ext y
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_codeDistShell, hammingDistInf_repThreeCode,
      Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨hC, coveringRadius_repetitionCode_fin_three, fun l x hl hx ↦ ?_, fun l x hx ↦ ?_⟩
  · rw [mem_codeDistShell, hammingDistInf_repThreeCode] at hx
    split_ifs at hx with h
    · omega
    · subst hx
      rw [IntersectionArray.cVal_eq_of_pos_le _ (by omega) le_rfl, hcount]
      have hxp : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
      rcases zmod2_eq_zero_or_one (x 0) with h0 | h0 <;>
        rcases zmod2_eq_zero_or_one (x 1) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (x 2) with h2 | h2
      · exact absurd ⟨h0.trans h1.symm, h1.trans h2.symm⟩ h
      · rw [hxp, h0, h1, h2]; decide
      · rw [hxp, h0, h1, h2]; decide
      · rw [hxp, h0, h1, h2]; decide
      · rw [hxp, h0, h1, h2]; decide
      · rw [hxp, h0, h1, h2]; decide
      · rw [hxp, h0, h1, h2]; decide
      · exact absurd ⟨h0.trans h1.symm, h1.trans h2.symm⟩ h
  · rw [mem_codeDistShell, hammingDistInf_repThreeCode] at hx
    split_ifs at hx with h
    · subst hx
      rw [IntersectionArray.bVal_eq_of_lt _ (by omega), hcount]
      have hxp : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
      rcases zmod2_eq_zero_or_one (x 0) with h0 | h0 <;>
        (rw [hxp, ← h.2, ← h.1, h0]; decide)
    · subst hx
      rw [IntersectionArray.bVal_eq_zero_of_le _ le_rfl, hcount, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro y _ ⟨_, hy⟩; split_ifs at hy; omega

/-- Concrete length-`4` binary linear code `span {(1, 1, 0, 0)}` that is NOT completely regular:
the distance-`1` words `(1, 0, 0, 0)` and `(0, 0, 1, 0)` have `2` and `1` neighbors in the code,
respectively. -/
@[expose] def nonCRFourCode : LinearCode (ZMod 2) (Fin 4) :=
  Submodule.span (ZMod 2) {fun i : Fin 4 ↦ if i.val < 2 then 1 else 0}

private lemma mem_nonCRFourCode_iff (x : Fin 4 → ZMod 2) :
    x ∈ nonCRFourCode ↔ x 0 = x 1 ∧ x 2 = 0 ∧ x 3 = 0 := by
  simp only [nonCRFourCode, Submodule.mem_span_singleton]
  exact ⟨fun ⟨a, ha⟩ ↦ by subst ha; simp,
    fun ⟨h01, h2, h3⟩ ↦ ⟨x 0, by ext i; fin_cases i <;> simp [h01, h2, h3]⟩⟩

/-- **Negative witness**: `nonCRFourCode` is not completely regular for any covering radius and
intersection array (hence also not completely transitive). -/
theorem not_isCompletelyRegularCode_nonCRFourCode :
    ¬ ∃ (ρ : ℕ) (arr : IntersectionArray ρ),
        IsCompletelyRegularCode (nonCRFourCode : Set (Fin 4 → ZMod 2)) ρ arr := by
  rintro ⟨ρ, arr, hCR⟩
  let x₁ : Fin 4 → ZMod 2 := Pi.single 0 1
  let x₂ : Fin 4 → ZMod 2 := Pi.single 2 1
  let c₀ : Fin 4 → ZMod 2 := 0
  let c₁ : Fin 4 → ZMod 2 := fun i : Fin 4 ↦ if i.val < 2 then 1 else 0
  have hc₀ : c₀ ∈ nonCRFourCode := nonCRFourCode.zero_mem
  have hc₁ : c₁ ∈ nonCRFourCode := (mem_nonCRFourCode_iff c₁).mpr ⟨rfl, rfl, rfl⟩
  have hC_nonempty : (nonCRFourCode : Set (Fin 4 → ZMod 2)).Nonempty := ⟨0, hc₀⟩
  have hshell : ∀ (x : Fin 4 → ZMod 2), ¬ (x 0 = x 1 ∧ x 2 = 0 ∧ x 3 = 0) →
      hammingDist x 0 = 1 → x ∈ codeDistShell (nonCRFourCode : Set (Fin 4 → ZMod 2)) 1 := by
    intro x hnot h1
    refine mem_codeDistShell.mpr (le_antisymm ((hammingDistInf_le hc₀).trans_eq h1) ?_)
    by_contra hlt
    obtain ⟨c, hc, hdc⟩ := exists_mem_hammingDist_eq_hammingDistInf x hC_nonempty
    exact hnot ((mem_nonCRFourCode_iff x).mp ((hammingDist_eq_zero.mp (by rw [hdc]; omega)) ▸ hc))
  have hx₁_shell : x₁ ∈ codeDistShell (nonCRFourCode : Set (Fin 4 → ZMod 2)) 1 :=
    hshell x₁ (by decide) (by decide)
  have hx₂_shell : x₂ ∈ codeDistShell (nonCRFourCode : Set (Fin 4 → ZMod 2)) 1 :=
    hshell x₂ (by decide) (by decide)
  have heq : neighborShellCount (nonCRFourCode : Set (Fin 4 → ZMod 2)) x₁ 0 =
      neighborShellCount (nonCRFourCode : Set (Fin 4 → ZMod 2)) x₂ 0 :=
    (hCR.cVal_spec (by omega : 1 ≤ 1) hx₁_shell).trans
      (hCR.cVal_spec (by omega : 1 ≤ 1) hx₂_shell).symm
  have hge2 : 2 ≤ neighborShellCount (nonCRFourCode : Set (Fin 4 → ZMod 2)) x₁ 0 := by
    rw [neighborShellCount]
    have hsub : ({c₀, c₁} : Set (Fin 4 → ZMod 2)) ⊆
        {y : Fin 4 → ZMod 2 | hammingDist x₁ y = 1} ∩
          codeDistShell (nonCRFourCode : Set (Fin 4 → ZMod 2)) 0 := by
      rintro y (rfl | rfl) <;> exact ⟨by decide, hammingDistInf_eq_zero_of_mem (by assumption)⟩
    have hne : c₀ ≠ c₁ := fun h01 ↦ by simpa [c₀, c₁] using congrFun h01 0
    exact (Set.ncard_pair hne).symm.trans_le (Set.ncard_le_ncard hsub (Set.toFinite _))
  have hle1 : neighborShellCount (nonCRFourCode : Set (Fin 4 → ZMod 2)) x₂ 0 ≤ 1 := by
    rw [neighborShellCount]
    have hsub : ({y : Fin 4 → ZMod 2 | hammingDist x₂ y = 1} ∩
        codeDistShell (nonCRFourCode : Set (Fin 4 → ZMod 2)) 0) ⊆ {c₀} := by
      rintro y ⟨hxy, hy0⟩
      rw [mem_codeDistShell] at hy0
      obtain ⟨c, hc, hdc⟩ := exists_mem_hammingDist_eq_hammingDistInf y hC_nonempty
      have hy' := (mem_nonCRFourCode_iff y).mp ((hammingDist_eq_zero.mp (hdc.trans hy0)) ▸ hc)
      have hy0_eq : y 0 = 0 := by
        rcases zmod2_eq_zero_or_one (y 0) with h0 | hy01
        · exact h0
        · exfalso
          have hy_eq : y = c₁ := by
            ext i; fin_cases i <;> simp [c₁, hy01, ← hy'.1, hy'.2.1, hy'.2.2]
          have h1 : hammingDist x₂ y = 1 := hxy
          have h3 : hammingDist x₂ y = 3 := by rw [hy_eq]; decide
          omega
      rw [Set.mem_singleton_iff]
      ext i; fin_cases i <;> simp [c₀, hy0_eq, ← hy'.1, hy'.2.1, hy'.2.2]
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq (Set.ncard_singleton c₀)
  omega

private lemma mem_repTwoCode_iff (x : Fin 2 → ZMod 2) :
    x ∈ repetitionCode (ZMod 2) (Fin 2) ↔ x 0 = x 1 := by
  rw [mem_repetitionCode]
  exact ⟨fun ⟨a, ha⟩ ↦ by subst ha; rfl, fun h ↦ ⟨x 0, by ext i; fin_cases i <;> simp [h]⟩⟩

private lemma hammingDistInf_repTwoCode (x : Fin 2 → ZMod 2) :
    hammingDistInf x (repetitionCode (ZMod 2) (Fin 2) : Set (Fin 2 → ZMod 2)) =
      if x 0 = x 1 then 0 else 1 := by
  split_ifs with h
  · exact hammingDistInf_eq_zero_of_mem ((mem_repTwoCode_iff x).mpr h)
  · have h0 : (0 : Fin 2 → ZMod 2) ∈ repetitionCode (ZMod 2) (Fin 2) := Submodule.zero_mem _
    have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    have hle : hammingDistInf x (repetitionCode (ZMod 2) (Fin 2) : Set (Fin 2 → ZMod 2)) ≤ 1 := by
      rcases zmod2_eq_zero_or_one (x 0) with hx0 | hx0 <;>
        rcases zmod2_eq_zero_or_one (x 1) with hx1 | hx1
      · exact (h (hx0.trans hx1.symm)).elim
      · exact (hammingDistInf_le h0).trans_eq (by rw [hx, hx0, hx1]; decide)
      · exact (hammingDistInf_le h0).trans_eq (by rw [hx, hx0, hx1]; decide)
      · exact (h (hx0.trans hx1.symm)).elim
    have hpos : 0 < hammingDistInf x (repetitionCode (ZMod 2) (Fin 2) : Set (Fin 2 → ZMod 2)) := by
      by_contra h0'
      obtain ⟨c, hc, hdc⟩ := exists_mem_hammingDist_eq_hammingDistInf x ⟨0, h0⟩
      exact h ((mem_repTwoCode_iff x).mp ((hammingDist_eq_zero.mp (by rw [hdc]; omega)) ▸ hc))
    omega

/-- **Sharpness witness**: the binary `[2, 1, 2]` repetition code `repetitionCode (ZMod 2) (Fin 2)`
is completely regular of covering radius `1` with intersection array `(2; 2)`. -/
theorem isCompletelyRegularCode_repetitionCode_fin_two :
    IsCompletelyRegularCode (repetitionCode (ZMod 2) (Fin 2) : Set (Fin 2 → ZMod 2)) 1
      ⟨fun _ ↦ 2, fun _ ↦ 2⟩ := by
  have hC : (repetitionCode (ZMod 2) (Fin 2) : Set (Fin 2 → ZMod 2)).Nonempty :=
    ⟨0, Submodule.zero_mem _⟩
  have hρ : coveringRadius (repetitionCode (ZMod 2) (Fin 2) : Set (Fin 2 → ZMod 2)) = 1 := by
    refine le_antisymm ?_ ?_
    · rw [coveringRadius_le_iff hC]
      intro x
      obtain ⟨c, hc, hdc⟩ := exists_mem_hammingDist_eq_hammingDistInf x hC
      refine ⟨c, hc, mem_hammingBall.mpr ?_⟩
      rw [hammingDist_comm, hdc, hammingDistInf_repTwoCode]; split_ifs <;> omega
    · have h1 : hammingDistInf (![1, 0] : Fin 2 → ZMod 2)
          (repetitionCode (ZMod 2) (Fin 2) : Set (Fin 2 → ZMod 2)) = 1 := by
        rw [hammingDistInf_repTwoCode]; decide
      simpa [h1] using hammingDistInf_le_coveringRadius hC (![1, 0] : Fin 2 → ZMod 2)
  have hcount : ∀ (x : Fin 2 → ZMod 2) (j : ℕ),
      neighborShellCount (repetitionCode (ZMod 2) (Fin 2) : Set (Fin 2 → ZMod 2)) x j =
        (Finset.univ.filter fun y : Fin 2 → ZMod 2 ↦
          hammingDist x y = 1 ∧ (if y 0 = y 1 then 0 else 1) = j).card := by
    intro x j
    rw [neighborShellCount, ← Set.ncard_coe_finset]
    congr 1; ext y
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_codeDistShell, hammingDistInf_repTwoCode,
      Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
  have hflip : ∀ x : Fin 2 → ZMod 2,
      neighborShellCount (repetitionCode (ZMod 2) (Fin 2) : Set (Fin 2 → ZMod 2)) x
        (if x 0 = x 1 then 1 else 0) = 2 := by
    intro x
    rw [hcount]
    have hx' : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    rcases zmod2_eq_zero_or_one (x 0) with hx0 | hx0 <;>
      rcases zmod2_eq_zero_or_one (x 1) with hx1 | hx1 <;>
      (rw [hx', hx0, hx1]; decide)
  refine ⟨hC, hρ, fun l x hl hx ↦ ?_, fun l x hx ↦ ?_⟩
  · rw [mem_codeDistShell, hammingDistInf_repTwoCode] at hx
    split_ifs at hx with h
    · omega
    · subst hx
      rw [IntersectionArray.cVal_eq_of_pos_le _ (by omega) le_rfl]
      simpa [h] using hflip x
  · rw [mem_codeDistShell, hammingDistInf_repTwoCode] at hx
    split_ifs at hx with h
    · subst hx
      rw [IntersectionArray.bVal_eq_of_lt _ (by omega)]
      simpa [h] using hflip x
    · subst hx
      rw [IntersectionArray.bVal_self, hcount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y _ ⟨_, hy⟩; split_ifs at hy; omega

/-- **Sharpness counterexample** for `3 ≤ C.hammingMinDist` in
`LinearCode.cosetGraph_isDistanceRegular`: `repetitionCode (ZMod 2) (Fin 2)` has minimum distance
`2 < 3` and is completely regular with intersection array `(2; 2)`, yet its coset graph has only
`2` vertices ($K_2$, valency `1`) and is not distance-regular with intersection array `(2; 2)`. -/
theorem not_cosetGraph_isDistanceRegular_repetitionCode_fin_two :
    ¬ ∃ k, (LinearCode.cosetGraph (repetitionCode (ZMod 2) (Fin 2))).IsDistanceRegular k 1
        ⟨fun _ ↦ 2, fun _ ↦ 2⟩ := by
  rintro ⟨k, hDR⟩
  let C : LinearCode (ZMod 2) (Fin 2) := repetitionCode (ZMod 2) (Fin 2)
  have hsub : (LinearCode.cosetGraph C).neighborSet 0 ⊆
      {Submodule.Quotient.mk (![1, 0] : Fin 2 → ZMod 2)} := by
    intro D hD
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ D
    have hcw : C.cosetWeight (0 - Submodule.Quotient.mk x) = 1 := hD
    rw [zero_sub, ← Submodule.Quotient.mk_neg, LinearCode.cosetWeight_mk_eq_hammingDistInf,
      hammingDistInf_repTwoCode] at hcw
    have hne : x 0 ≠ x 1 := fun heq ↦ by
      have : (-x) 0 = (-x) 1 := by simp [heq]
      simp [this] at hcw
    rw [Set.mem_singleton_iff, Submodule.Quotient.eq, mem_repTwoCode_iff]
    rcases zmod2_eq_zero_or_one (x 0) with hx0 | hx0 <;>
      rcases zmod2_eq_zero_or_one (x 1) with hx1 | hx1 <;>
      simp [hx0, hx1] at hne ⊢
  have hk_le : k ≤ 1 := by
    rw [← hDR.regular 0]
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq (Set.ncard_singleton _)
  have hk_eq : k = 2 := by
    simpa [IntersectionArray.bVal_eq_of_lt _ (by omega : 0 < 1)] using hDR.bVal_zero.symm
  omega

end Witnesses

end PaperLib.InformationTheory.Coding
