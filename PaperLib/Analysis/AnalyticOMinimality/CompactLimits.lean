/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.HausdorffLimits

/-!
# The Compact Hausdorff Limit Family `ℋ_n(D)` (`Real.IsCompactLimit`)

This module defines the family `Real.IsCompactLimit D A` (`ℋ_n(D)`) of compact subsets of the
closed unit cube `closedCube n = [-1, 1]^n` arising as Hausdorff limits of projections of
`D`-definable sets intersected with finitely many `D`-definable Rolle leaves (embedded into
`(-1, 1)^n` via `squashPi`), and establishes its complete closure calculus and uniform fiber
connected-component bounds.

## Main declarations

* `Real.exists_rolleLeaf_preimage_comp_inj`: pulling back a `D`-definable `C¹` nowhere-vanishing
  Rolle leaf along any injective coordinate map `e : Fin n → Fin m` (unifying cylinders, products,
  reassociations, and coordinate permutations).
* `Real.IsCompactLimit`: the family `ℋ_n(D)`.
* Closure properties: `empty`, `closedCube`, `definable_closed`, `closure_squashPi_rolleLeaf`,
  `exists_subseq`, `proj_init`, `proj_splitLeft`, `preimage_equiv`, `prod_append`, `union`,
  `inter`.
* `Real.IsCompactLimit.uniform_fiber_components`, `Real.IsCompactLimit.hasBoundedComponents`:
  uniform fiber connected-component finiteness across `ℋ_n(D)`.
-/

@[expose] public section

open Set Filter Topology

namespace Real

/-! ### 1. Pulling Back Rolle Leaves Along Injective Coordinate Maps -/

/-- Pulling back a `D`-definable `C¹` nowhere-vanishing Rolle leaf `(U, a, L)` in `Fin n → ℝ`
along an injective coordinate reindexing `e : Fin n → Fin m` (i.e. along `z ↦ z ∘ e`) yields a
`D`-definable `C¹` nowhere-vanishing Rolle leaf in `Fin m → ℝ` whose leaf is `{z | z ∘ e ∈ L}`. -/
theorem exists_rolleLeaf_preimage_comp_inj {D : OMinimalStructure} {n m : ℕ}
    {e : Fin n → Fin m} (he : Function.Injective e)
    {U : Set (Fin n → ℝ)} {a : (Fin n → ℝ) → Fin n → ℝ} {L : Set (Fin n → ℝ)}
    (hU_def : D.IsDefinable U) (hU_open : IsOpen U)
    (ha_def : D.IsDefinableMap U a) (ha_cd : ContDiffOn ℝ 1 a U)
    (ha_nz : ∀ y ∈ U, a y ≠ 0) (hL : IsRolleLeaf U a L) :
    ∃ (U' : Set (Fin m → ℝ)) (a' : (Fin m → ℝ) → Fin m → ℝ),
      D.IsDefinable U' ∧ IsOpen U' ∧ D.IsDefinableMap U' a' ∧
      ContDiffOn ℝ 1 a' U' ∧ (∀ z ∈ U', a' z ≠ 0) ∧
      IsRolleLeaf U' a' {z : Fin m → ℝ | z ∘ e ∈ L} := by
  classical
  let πCLM : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (R := ℝ) (e i)
  have hπ_apply : ∀ z : Fin m → ℝ, πCLM z = z ∘ e := fun _ ↦ rfl
  let U' : Set (Fin m → ℝ) := {z : Fin m → ℝ | z ∘ e ∈ U}
  let a' : (Fin m → ℝ) → Fin m → ℝ :=
    fun z j ↦ if h : ∃ i : Fin n, e i = j then a (z ∘ e) h.choose else 0
  let L' : Set (Fin m → ℝ) := {z : Fin m → ℝ | z ∘ e ∈ L}
  have ha'_e : ∀ z i, a' z (e i) = a (z ∘ e) i := fun z i ↦ by
    dsimp only [a']
    split_ifs with h
    · rw [he h.choose_spec]
    · exact (h ⟨i, rfl⟩).elim
  have ha'_not : ∀ z j, (∀ i, e i ≠ j) → a' z j = 0 := fun z j hj ↦ by
    dsimp only [a']
    split_ifs with h
    · exact (hj h.choose h.choose_spec).elim
    · rfl
  have hsum_e : ∀ (c : Fin n → ℝ) (v : Fin m → ℝ),
      ∑ j : Fin m, (if h : ∃ i : Fin n, e i = j then c h.choose else 0) * v j =
      ∑ i : Fin n, c i * v (e i) := by
    intro c v
    have hsub : ∑ j ∈ Finset.univ.image e,
        (if h : ∃ i : Fin n, e i = j then c h.choose else 0) * v j =
        ∑ j : Fin m, (if h : ∃ i : Fin n, e i = j then c h.choose else 0) * v j := by
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      have hno : ¬ ∃ i : Fin n, e i = j := fun ⟨i, hi⟩ ↦
        hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
      simp [hno]
    rw [← hsub, Finset.sum_image (fun _ _ _ _ hij ↦ he hij)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h
    · rw [he h.choose_spec]
    · exact (h ⟨i, rfl⟩).elim
  have hU'_def : D.IsDefinable U' := hU_def.preimage_coord e
  have hU'_open : IsOpen U' := hU_open.preimage πCLM.continuous
  have hπ_def : D.IsDefinableMap U' (fun z ↦ z ∘ e) :=
    ⟨hU'_def, fun i ↦ OMinimalStructure.IsDefinableFun.proj hU'_def (e i)⟩
  have ha'_def : D.IsDefinableMap U' a' := by
    refine ⟨hU'_def, fun j ↦ ?_⟩
    by_cases h : ∃ i : Fin n, e i = j
    · obtain ⟨i, rfl⟩ := h
      exact ((ha_def.2 i).comp_map hπ_def (fun _ hz ↦ hz)).congr fun z _ ↦ (ha'_e z i).symm
    · push Not at h
      exact (OMinimalStructure.IsDefinableFun.const hU'_def 0).congr fun z _ ↦
        (ha'_not z j h).symm
  have ha'_cd : ContDiffOn ℝ 1 a' U' := by
    rw [contDiffOn_pi]
    intro j
    by_cases h : ∃ i : Fin n, e i = j
    · obtain ⟨i, rfl⟩ := h
      exact ((contDiffOn_pi.mp ha_cd i).comp πCLM.contDiff.contDiffOn (fun _ hz ↦ hz)).congr
        fun z _ ↦ ha'_e z i
    · push Not at h
      exact contDiffOn_const.congr fun z _ ↦ ha'_not z j h
  have ha'_nz : ∀ z ∈ U', a' z ≠ 0 := fun z hz h0 ↦ by
    apply ha_nz (z ∘ e) hz
    ext i
    rw [← ha'_e z i, h0]; rfl
  have hL'_sub : L' ⊆ U' := fun _ hz ↦ hL.1 hz
  have hL'_conn : IsConnected L' := by
    let Φ : (Fin n → ℝ) × (Fin m → ℝ) → Fin m → ℝ :=
      fun p j ↦ if h : ∃ i : Fin n, e i = j then p.1 h.choose else p.2 j
    have hΦ_cont : Continuous Φ := by
      refine continuous_pi fun j ↦ ?_
      dsimp only [Φ]
      split_ifs with h
      · exact (continuous_apply h.choose).comp continuous_fst
      · exact (continuous_apply j).comp continuous_snd
    have hΦ_img : Φ '' (L ×ˢ (Set.univ : Set (Fin m → ℝ))) = L' := by
      ext z
      constructor
      · rintro ⟨⟨x, w⟩, ⟨hxL, -⟩, rfl⟩
        have hcomp : Φ (x, w) ∘ e = x := funext fun i ↦ by
          change (if h : ∃ i', e i' = e i then x h.choose else w (e i)) = x i
          split_ifs with h
          · rw [he h.choose_spec]
          · exact (h ⟨i, rfl⟩).elim
        simpa [L', hcomp] using hxL
      · intro hz
        refine ⟨(z ∘ e, z), ⟨hz, Set.mem_univ _⟩, funext fun j ↦ ?_⟩
        dsimp only [Φ]
        split_ifs with h
        · exact congrArg z h.choose_spec
        · rfl
    rw [← hΦ_img]
    exact (hL.2.1.prod isConnected_univ).image Φ hΦ_cont.continuousOn
  have hL'_cl : IsClosed (((↑) : U' → Fin m → ℝ) ⁻¹' L') := by
    let g : U' → U := fun z ↦ ⟨z.val ∘ e, z.property⟩
    have hg_cont : Continuous g :=
      Continuous.subtype_mk (πCLM.continuous.comp continuous_subtypeVal) _
    exact hL.2.2.1.preimage hg_cont
  have hL'_loc : ∀ p ∈ L', ∃ V' : Set (Fin m → ℝ), IsOpen V' ∧ V' ⊆ U' ∧ p ∈ V' ∧
      ∃ F' : (Fin m → ℝ) → ℝ, ContDiffOn ℝ 1 F' V' ∧
        L' ∩ V' = {z ∈ V' | F' z = 0} ∧
        ∀ x ∈ L' ∩ V', ∃ lam : ℝ, lam ≠ 0 ∧ HasFDerivAt F'
          (lam • (∑ j : Fin m, a' x j • ContinuousLinearMap.proj (R := ℝ) j)) x := by
    intro p hp
    obtain ⟨V, hV_open, hVU, hpV, F, hF_cd, hLV, hFd⟩ := hL.2.2.2.1 (p ∘ e) hp
    refine ⟨{z : Fin m → ℝ | z ∘ e ∈ V}, hV_open.preimage πCLM.continuous, fun _ hz ↦ hVU hz, hpV,
      fun z ↦ F (z ∘ e), hF_cd.comp πCLM.contDiff.contDiffOn (fun _ hz ↦ hz), ?_, ?_⟩
    · ext z
      simp only [L', mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨hzL, hzV⟩
        have hmem : z ∘ e ∈ {x ∈ V | F x = 0} := hLV ▸ ⟨hzL, hzV⟩
        exact ⟨hzV, hmem.2⟩
      · rintro ⟨hzV, hFz⟩
        have hmem : z ∘ e ∈ L ∩ V := hLV.symm ▸ ⟨hzV, hFz⟩
        exact ⟨hmem.1, hzV⟩
    · intro x ⟨hxL, hxV⟩
      obtain ⟨lam, hlam, hFdx⟩ := hFd (x ∘ e) ⟨hxL, hxV⟩
      refine ⟨lam, hlam, ?_⟩
      have hcomp := hFdx.comp x πCLM.hasFDerivAt
      have hclm_eq : (lam • ∑ i : Fin n, a (x ∘ e) i •
          ContinuousLinearMap.proj (R := ℝ) i).comp πCLM =
          lam • ∑ j : Fin m, a' x j • ContinuousLinearMap.proj (R := ℝ) j := by
        ext v
        simp only [ContinuousLinearMap.comp_apply, smul_apply, sum_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul, hπ_apply, Function.comp_apply]
        congr 1
        exact (hsum_e (a (x ∘ e)) v).symm
      rwa [hclm_eq] at hcomp
  have hL'_rolle : ∀ γ : ℝ → Fin m → ℝ, ContDiff ℝ 1 γ → (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U') →
      γ 0 ∈ L' → γ 1 ∈ L' →
      ∃ t ∈ Ioo (0 : ℝ) 1, ∑ j : Fin m, a' (γ t) j * deriv (fun s ↦ γ s j) t = 0 := by
    intro γ hγ hγU hγ0 hγ1
    obtain ⟨t, ht, hzero⟩ := hL.2.2.2.2 (fun s ↦ πCLM (γ s)) (πCLM.contDiff.comp hγ)
      hγU hγ0 hγ1
    refine ⟨t, ht, ?_⟩
    simpa [a', hπ_apply] using (hsum_e (a (γ t ∘ e)) (fun j ↦ deriv (fun s ↦ γ s j) t)).trans hzero
  exact ⟨U', a', hU'_def, hU'_open, ha'_def, ha'_cd, ha'_nz,
    hL'_sub, hL'_conn, hL'_cl, hL'_loc, hL'_rolle⟩

private lemma pull_rolleLeaves_pair {D : OMinimalStructure} {d₁ d₂ d k₁ k₂ : ℕ}
    {e₁ : Fin d₁ → Fin d} {e₂ : Fin d₂ → Fin d}
    (he₁ : Function.Injective e₁) (he₂ : Function.Injective e₂)
    {U₁ : Fin k₁ → Set (Fin d₁ → ℝ)} {a₁ : Fin k₁ → (Fin d₁ → ℝ) → Fin d₁ → ℝ}
    {L₁ : Fin k₁ → Set (Fin d₁ → ℝ)}
    {U₂ : Fin k₂ → Set (Fin d₂ → ℝ)} {a₂ : Fin k₂ → (Fin d₂ → ℝ) → Fin d₂ → ℝ}
    {L₂ : Fin k₂ → Set (Fin d₂ → ℝ)}
    (hU₁_def : ∀ j, D.IsDefinable (U₁ j)) (hU₁_open : ∀ j, IsOpen (U₁ j))
    (ha₁_def : ∀ j, D.IsDefinableMap (U₁ j) (a₁ j)) (ha₁_cd : ∀ j, ContDiffOn ℝ 1 (a₁ j) (U₁ j))
    (ha₁_nz : ∀ j, ∀ y ∈ U₁ j, a₁ j y ≠ 0) (hL₁ : ∀ j, IsRolleLeaf (U₁ j) (a₁ j) (L₁ j))
    (hU₂_def : ∀ j, D.IsDefinable (U₂ j)) (hU₂_open : ∀ j, IsOpen (U₂ j))
    (ha₂_def : ∀ j, D.IsDefinableMap (U₂ j) (a₂ j)) (ha₂_cd : ∀ j, ContDiffOn ℝ 1 (a₂ j) (U₂ j))
    (ha₂_nz : ∀ j, ∀ y ∈ U₂ j, a₂ j y ≠ 0) (hL₂ : ∀ j, IsRolleLeaf (U₂ j) (a₂ j) (L₂ j)) :
    ∃ (U : Fin (k₁ + k₂) → Set (Fin d → ℝ)) (a : Fin (k₁ + k₂) → (Fin d → ℝ) → Fin d → ℝ),
      (∀ j, D.IsDefinable (U j)) ∧ (∀ j, IsOpen (U j)) ∧
      (∀ j, D.IsDefinableMap (U j) (a j)) ∧ (∀ j, ContDiffOn ℝ 1 (a j) (U j)) ∧
      (∀ j, ∀ y ∈ U j, a j y ≠ 0) ∧
      ∀ j, IsRolleLeaf (U j) (a j)
        (Fin.addCases (fun l ↦ {y | y ∘ e₁ ∈ L₁ l}) (fun l ↦ {y | y ∘ e₂ ∈ L₂ l}) j) := by
  have h1 := fun j : Fin k₁ ↦ exists_rolleLeaf_preimage_comp_inj he₁
    (hU₁_def j) (hU₁_open j) (ha₁_def j) (ha₁_cd j) (ha₁_nz j) (hL₁ j)
  have h2 := fun j : Fin k₂ ↦ exists_rolleLeaf_preimage_comp_inj he₂
    (hU₂_def j) (hU₂_open j) (ha₂_def j) (ha₂_cd j) (ha₂_nz j) (hL₂ j)
  choose U₁' a₁' hU₁'_def hU₁'_open ha₁'_def ha₁'_cd ha₁'_nz hL₁' using h1
  choose U₂' a₂' hU₂'_def hU₂'_open ha₂'_def ha₂'_cd ha₂'_nz hL₂' using h2
  refine ⟨Fin.addCases U₁' U₂', Fin.addCases a₁' a₂',
    fun j ↦ Fin.addCases (fun i ↦ by simpa using hU₁'_def i) (fun i ↦ by simpa using hU₂'_def i) j,
    fun j ↦ Fin.addCases (fun i ↦ by simpa using hU₁'_open i)
      (fun i ↦ by simpa using hU₂'_open i) j,
    fun j ↦ Fin.addCases (fun i ↦ by simpa using ha₁'_def i) (fun i ↦ by simpa using ha₂'_def i) j,
    fun j ↦ Fin.addCases (fun i ↦ by simpa using ha₁'_cd i) (fun i ↦ by simpa using ha₂'_cd i) j,
    fun j ↦ Fin.addCases (fun i ↦ by simpa using ha₁'_nz i) (fun i ↦ by simpa using ha₂'_nz i) j,
    fun j ↦ Fin.addCases (fun i ↦ by simpa using hL₁' i) (fun i ↦ by simpa using hL₂' i) j⟩

/-! ### 2. The Compact Hausdorff Limit Family `ℋ_n(D)` -/

/-- `IsCompactLimit D A` (`A ∈ ℋ_n(D)`) holds if `A` is a closed subset of `closedCube n` that is
the Hausdorff limit of projections `(splitLeft ∘ squashPi) '' T m` of fibers
`T m = {y : Fin (n + r) → ℝ | Fin.append (w m) y ∈ S ∧ ∀ j : Fin k, y ∈ L j}` of a `D`-definable
family `S` intersected with finitely many `D`-definable `C¹` nowhere-vanishing Rolle leaves. -/
def IsCompactLimit (D : OMinimalStructure) {n : ℕ} (A : Set (Fin n → ℝ)) : Prop :=
  A ⊆ closedCube n ∧ IsClosed A ∧
  ∃ (p r k : ℕ) (S : Set (Fin (p + (n + r)) → ℝ))
    (U : Fin k → Set (Fin (n + r) → ℝ))
    (a : Fin k → (Fin (n + r) → ℝ) → Fin (n + r) → ℝ)
    (L : Fin k → Set (Fin (n + r) → ℝ))
    (w : ℕ → Fin p → ℝ),
    D.IsDefinable S ∧
    (∀ j, D.IsDefinable (U j)) ∧ (∀ j, IsOpen (U j)) ∧
    (∀ j, D.IsDefinableMap (U j) (a j)) ∧ (∀ j, ContDiffOn ℝ 1 (a j) (U j)) ∧
    (∀ j, ∀ y ∈ U j, a j y ≠ 0) ∧ (∀ j, IsRolleLeaf (U j) (a j) (L j)) ∧
    HausdorffLimit
      (fun m ↦ (OMinimalStructure.splitLeft (p := n) (n := r) ∘ OMinimalStructure.squashPi) ''
        {y : Fin (n + r) → ℝ | Fin.append (w m) y ∈ S ∧ ∀ j : Fin k, y ∈ L j})
      A

lemma isCompactLimit_iff {D : OMinimalStructure} {n : ℕ} {A : Set (Fin n → ℝ)} :
    IsCompactLimit D A ↔
      A ⊆ closedCube n ∧ IsClosed A ∧
      ∃ (p r k : ℕ) (S : Set (Fin (p + (n + r)) → ℝ))
        (U : Fin k → Set (Fin (n + r) → ℝ))
        (a : Fin k → (Fin (n + r) → ℝ) → Fin (n + r) → ℝ)
        (L : Fin k → Set (Fin (n + r) → ℝ))
        (w : ℕ → Fin p → ℝ),
        D.IsDefinable S ∧
        (∀ j, D.IsDefinable (U j)) ∧ (∀ j, IsOpen (U j)) ∧
        (∀ j, D.IsDefinableMap (U j) (a j)) ∧ (∀ j, ContDiffOn ℝ 1 (a j) (U j)) ∧
        (∀ j, ∀ y ∈ U j, a j y ≠ 0) ∧ (∀ j, IsRolleLeaf (U j) (a j) (L j)) ∧
        HausdorffLimit
          (fun m ↦ (OMinimalStructure.splitLeft (p := n) (n := r) ∘ OMinimalStructure.squashPi) ''
            {y : Fin (n + r) → ℝ | Fin.append (w m) y ∈ S ∧ ∀ j : Fin k, y ∈ L j})
          A := Iff.rfl

theorem IsCompactLimit.subset_closedCube {D : OMinimalStructure} {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : IsCompactLimit D A) : A ⊆ closedCube n := hA.1

theorem IsCompactLimit.isClosed {D : OMinimalStructure} {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : IsCompactLimit D A) : IsClosed A := hA.2.1

theorem IsCompactLimit.isCompact {D : OMinimalStructure} {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : IsCompactLimit D A) : IsCompact A :=
  (isCompact_closedCube n).of_isClosed_subset hA.isClosed hA.subset_closedCube

private lemma splitLeft_squashPi_eq {n r : ℕ} (y : Fin (n + r) → ℝ) :
    OMinimalStructure.splitLeft (p := n) (n := r) (OMinimalStructure.squashPi y) =
    OMinimalStructure.squashPi (OMinimalStructure.splitLeft (p := n) (n := r) y) := rfl

private lemma splitLeft_zero_eq {n : ℕ} (u : Fin (n + 0) → ℝ) :
    OMinimalStructure.splitLeft (p := n) (n := 0) u = u := rfl

theorem IsCompactLimit.empty (D : OMinimalStructure) (n : ℕ) :
    IsCompactLimit D (∅ : Set (Fin n → ℝ)) := by
  refine ⟨Set.empty_subset _, isClosed_empty, 0, 0, 0, ∅, Fin.elim0, Fin.elim0, Fin.elim0,
    fun _ ↦ Fin.elim0, OMinimalStructure.IsDefinable.empty D _,
    fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0,
    fun j ↦ j.elim0, fun j ↦ j.elim0, ?_⟩
  rw [HausdorffLimit.eventually_eq_empty_iff]
  exact ⟨0, fun _ _ ↦ by simp⟩

theorem IsCompactLimit.of_closedCube (D : OMinimalStructure) (n : ℕ) :
    IsCompactLimit D (closedCube n) := by
  refine ⟨Subset.rfl, isClosed_closedCube n, 0, 0, 0, Set.univ, Fin.elim0, Fin.elim0, Fin.elim0,
    fun _ ↦ Fin.elim0, OMinimalStructure.IsDefinable.univ D _,
    fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0,
    fun j ↦ j.elim0, fun j ↦ j.elim0, fun ε hε ↦ ?_⟩
  refine ⟨0, fun m _ ↦ ⟨?_, ?_⟩⟩
  · rintro _ ⟨y, -, rfl⟩
    exact ⟨OMinimalStructure.squashPi y, squashPi_mem_closedCube y,
      by simpa [Function.comp_apply, splitLeft_zero_eq] using hε⟩
  · intro y hy
    let s : ℝ := 1 - min (ε / 2) (1 / 2)
    have hs_pos : 0 < s := by
      have : min (ε / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
      dsimp only [s]; linarith
    have hs_lt : s < 1 := by
      have : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε) (by norm_num)
      dsimp only [s]; linarith
    have hsy : s • y ∈ OMinimalStructure.unitCube n := by
      intro i _
      have hi := (mem_closedCube.mp hy) i
      simp only [Pi.smul_apply, smul_eq_mul, Set.mem_Ioo]
      constructor <;> nlinarith
    refine ⟨s • y, ⟨OMinimalStructure.unsquashPi (s • y), ⟨trivial, fun j ↦ j.elim0⟩, by
      simp [Function.comp_apply, splitLeft_zero_eq, OMinimalStructure.squashPi_unsquashPi hsy]⟩, ?_⟩
    rw [dist_pi_lt_iff hε]
    intro i
    have hi := (mem_closedCube.mp hy) i
    have hle : min (ε / 2) (1 / 2) ≤ ε / 2 := min_le_left _ _
    simp only [Pi.smul_apply, smul_eq_mul, Real.dist_eq]
    rw [show s * y i - y i = -(min (ε / 2) (1 / 2)) * y i by dsimp only [s]; ring,
      abs_mul, abs_neg, abs_of_pos (lt_min (half_pos hε) (by norm_num))]
    have hyi : |y i| ≤ 1 := abs_le.mpr hi
    nlinarith

theorem IsCompactLimit.definable_closed {D : OMinimalStructure} {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA_def : D.IsDefinable A) (hA_sub : A ⊆ closedCube n) (hA_cl : IsClosed A) :
    IsCompactLimit D A := by
  let posDom : Set (Fin (1 + n) → ℝ) := {z | 0 < z 0}
  have hpos_def : D.IsDefinable posDom := OMinimalStructure.IsDefinable.const_lt_coord D 0 0
  let Φ : (Fin (1 + n) → ℝ) → Fin n → ℝ :=
    fun z i ↦ OMinimalStructure.squashPi (OMinimalStructure.splitRight (p := 1) (n := n) z) i / z 0
  have hΦ_def : D.IsDefinableMap posDom Φ := by
    have hsr : D.IsDefinableMap posDom (OMinimalStructure.splitRight (p := 1) (n := n)) :=
      ⟨hpos_def, fun i ↦ OMinimalStructure.IsDefinableFun.proj hpos_def (Fin.natAdd 1 i)⟩
    have hsq : D.IsDefinableMap posDom
        (fun z ↦ OMinimalStructure.squashPi (OMinimalStructure.splitRight (p := 1) (n := n) z)) :=
      (OMinimalStructure.IsDefinableMap.squashPi D n).comp hsr (fun _ _ ↦ Set.mem_univ _)
    have hz0 : D.IsDefinableFun posDom (fun z ↦ z 0) :=
      OMinimalStructure.IsDefinableFun.proj hpos_def 0
    exact ⟨hpos_def, fun i ↦ (hsq.2 i).div hz0 fun _ hz ↦ ne_of_gt hz⟩
  let S : Set (Fin (1 + (n + 0)) → ℝ) := {z ∈ posDom | Φ z ∈ A}
  have hS_def : D.IsDefinable S := OMinimalStructure.IsDefinable.preimage_map hΦ_def hA_def
  let w : ℕ → Fin 1 → ℝ := fun m ↦ ![1 - 1 / (m + 2 : ℝ)]
  refine ⟨hA_sub, hA_cl, 1, 0, 0, S, Fin.elim0, Fin.elim0, Fin.elim0, w, hS_def,
    fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0,
    fun j ↦ j.elim0, fun j ↦ j.elim0, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun m hm ↦ ?_⟩
  let s : ℝ := 1 - 1 / (m + 2 : ℝ)
  have hsm_pos : 0 < s := by
    have hlt : 1 / (m + 2 : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    dsimp only [s]; linarith
  have hsm_lt : s < 1 := by
    have : (0 : ℝ) < 1 / (m + 2 : ℝ) := by positivity
    dsimp only [s]; linarith
  have hgap : 1 - s < ε := by
    have hle : (N : ℝ) + 1 ≤ (m : ℝ) + 2 := by exact_mod_cast (by omega : N + 1 ≤ m + 2)
    have h1 : 1 / ((m : ℝ) + 2) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hle
    dsimp only [s]; linarith
  have hw0 : ∀ y : Fin (n + 0) → ℝ, Fin.append (w m) y 0 = s := fun y ↦ by
    have h0 : (0 : Fin (1 + (n + 0))) = Fin.castAdd (n + 0) 0 := rfl
    rw [h0, Fin.append_left]; rfl
  constructor
  · rintro _ ⟨y, ⟨hyS, -⟩, rfl⟩
    have hyA : Φ (Fin.append (w m) y) ∈ A := hyS.2
    refine ⟨Φ (Fin.append (w m) y), hyA, ?_⟩
    rw [dist_pi_lt_iff hε]
    intro i
    have hiA := (mem_closedCube.mp (hA_sub hyA)) i
    have hxi : OMinimalStructure.squashPi y i = s * Φ (Fin.append (w m) y) i := by
      simp only [Φ, OMinimalStructure.splitRight_append, hw0]
      exact (mul_div_cancel₀ _ (ne_of_gt hsm_pos)).symm
    change dist (OMinimalStructure.squashPi y i) (Φ (Fin.append (w m) y) i) < ε
    rw [hxi, Real.dist_eq, show s * Φ (Fin.append (w m) y) i - Φ (Fin.append (w m) y) i =
      -(1 - s) * Φ (Fin.append (w m) y) i by ring, abs_mul, abs_neg,
      abs_of_pos (sub_pos.mpr hsm_lt)]
    have hab : |Φ (Fin.append (w m) y) i| ≤ 1 := abs_le.mpr hiA
    nlinarith
  · intro x hxA
    have hsx : s • x ∈ OMinimalStructure.unitCube n := by
      intro i _
      have hi := (mem_closedCube.mp (hA_sub hxA)) i
      simp only [Pi.smul_apply, smul_eq_mul, Set.mem_Ioo]
      constructor <;> nlinarith
    let y : Fin (n + 0) → ℝ := OMinimalStructure.unsquashPi (s • x)
    have hsqy : OMinimalStructure.squashPi y = s • x := OMinimalStructure.squashPi_unsquashPi hsx
    have hΦy : Φ (Fin.append (w m) y) = x := funext fun i ↦ by
      simp only [Φ, OMinimalStructure.splitRight_append, hw0, hsqy, Pi.smul_apply, smul_eq_mul]
      exact mul_div_cancel_left₀ (x i) (ne_of_gt hsm_pos)
    refine ⟨s • x, ⟨y, ⟨⟨by simpa [posDom, hw0] using hsm_pos, by rwa [hΦy]⟩, fun j ↦ j.elim0⟩,
      by simp [Function.comp_apply, splitLeft_zero_eq, hsqy]⟩, ?_⟩
    rw [dist_pi_lt_iff hε]
    intro i
    have hi := (mem_closedCube.mp (hA_sub hxA)) i
    simp only [Pi.smul_apply, smul_eq_mul, Real.dist_eq]
    rw [show s * x i - x i = -(1 - s) * x i by ring, abs_mul, abs_neg,
      abs_of_pos (sub_pos.mpr hsm_lt)]
    have hab : |x i| ≤ 1 := abs_le.mpr hi
    nlinarith

theorem IsCompactLimit.closure_squashPi_rolleLeaf {D : OMinimalStructure} {n : ℕ}
    {U : Set (Fin n → ℝ)} {a : (Fin n → ℝ) → Fin n → ℝ} {L : Set (Fin n → ℝ)}
    (hU_def : D.IsDefinable U) (hU_open : IsOpen U)
    (ha_def : D.IsDefinableMap U a) (ha_cd : ContDiffOn ℝ 1 a U)
    (ha_nz : ∀ y ∈ U, a y ≠ 0) (hL : IsRolleLeaf U a L) :
    IsCompactLimit D (closure (OMinimalStructure.squashPi '' L)) := by
  have hsub : closure (OMinimalStructure.squashPi '' L) ⊆ closedCube n :=
    closure_minimal (fun _ ⟨y, _, hy⟩ ↦ hy ▸ squashPi_mem_closedCube y) (isClosed_closedCube n)
  refine ⟨hsub, isClosed_closure, 0, 0, 1, Set.univ, fun _ ↦ U, fun _ ↦ a, fun _ ↦ L,
    fun _ ↦ Fin.elim0, OMinimalStructure.IsDefinable.univ D _,
    fun _ ↦ hU_def, fun _ ↦ hU_open, fun _ ↦ ha_def, fun _ ↦ ha_cd,
    fun _ ↦ ha_nz, fun _ ↦ hL, ?_⟩
  have hEq : (fun m : ℕ ↦ (OMinimalStructure.splitLeft (p := n) (n := 0) ∘
      OMinimalStructure.squashPi) ''
      {y : Fin (n + 0) → ℝ | Fin.append (Fin.elim0 : Fin 0 → ℝ) y ∈ (Set.univ : Set _) ∧
        ∀ _ : Fin 1, y ∈ L}) = fun _ ↦ OMinimalStructure.squashPi '' L := by
    funext _
    congr 1
    ext y
    simp
  rw [hEq]
  exact HausdorffLimit.const_closure _

/-- Blaschke selection inside `ℋ_n(D)`: any sequence of fibers `F (w m)` of a `D`-definable
Pfaffian family has a subsequence converging in Hausdorff distance to a member of `ℋ_n(D)`. -/
theorem exists_subseq_isCompactLimit {D : OMinimalStructure} {p n r k : ℕ}
    {S : Set (Fin (p + (n + r)) → ℝ)} (hS : D.IsDefinable S)
    {U : Fin k → Set (Fin (n + r) → ℝ)} {a : Fin k → (Fin (n + r) → ℝ) → Fin (n + r) → ℝ}
    {L : Fin k → Set (Fin (n + r) → ℝ)}
    (hU_def : ∀ j, D.IsDefinable (U j)) (hU_open : ∀ j, IsOpen (U j))
    (ha_def : ∀ j, D.IsDefinableMap (U j) (a j)) (ha_cd : ∀ j, ContDiffOn ℝ 1 (a j) (U j))
    (ha_nz : ∀ j, ∀ y ∈ U j, a j y ≠ 0) (hL : ∀ j, IsRolleLeaf (U j) (a j) (L j))
    (w : ℕ → Fin p → ℝ) :
    ∃ (φ : ℕ → ℕ) (A : Set (Fin n → ℝ)),
      StrictMono φ ∧ IsCompactLimit D A ∧
      HausdorffLimit
        (fun m ↦ (OMinimalStructure.splitLeft (p := n) (n := r) ∘ OMinimalStructure.squashPi) ''
          {y : Fin (n + r) → ℝ | Fin.append (w (φ m)) y ∈ S ∧ ∀ j : Fin k, y ∈ L j})
        A := by
  let K : ℕ → Set (Fin n → ℝ) := fun m ↦
    (OMinimalStructure.splitLeft (p := n) (n := r) ∘ OMinimalStructure.squashPi) ''
      {y : Fin (n + r) → ℝ | Fin.append (w m) y ∈ S ∧ ∀ j : Fin k, y ∈ L j}
  have hK_sub : ∀ m, K m ⊆ closedCube n := by
    rintro m _ ⟨y, -, rfl⟩
    exact squashPi_mem_closedCube (OMinimalStructure.splitLeft (p := n) (n := r) y)
  obtain ⟨φ, A, hφ, hA_sub, hA_cl, hlim⟩ := blaschke_selection K hK_sub
  exact ⟨φ, A, hφ, ⟨hA_sub, hA_cl, p, r, k, S, U, a, L, w ∘ φ,
    hS, hU_def, hU_open, ha_def, ha_cd, ha_nz, hL, hlim⟩, hlim⟩

/-! ### 3. Closure of `ℋ_n(D)` under Projections, Permutations, and Products -/

theorem IsCompactLimit.proj_init {D : OMinimalStructure} {n : ℕ} {A : Set (Fin (n + 1) → ℝ)}
    (hA : IsCompactLimit D A) : IsCompactLimit D (Fin.init '' A) := by
  have hsub : Fin.init '' A ⊆ closedCube n := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedCube]
    intro i
    exact (mem_closedCube.mp (hA.subset_closedCube hx)) i.castSucc
  have hcl : IsClosed (Fin.init '' A) :=
    (hA.isCompact.image (continuous_pi fun i : Fin n ↦ continuous_apply i.castSucc)).isClosed
  obtain ⟨-, -, p, r, k, S, U, a, L, w, hS, hU_def, hU_open, ha_def, ha_cd, ha_nz, hL, hlim⟩ := hA
  let e : Fin ((n + 1) + r) ≃ Fin (n + (1 + r)) := finCongr (Nat.add_assoc n 1 r)
  have hleaf : ∀ j : Fin k, ∃ (U' : Set (Fin (n + (1 + r)) → ℝ))
      (a' : (Fin (n + (1 + r)) → ℝ) → Fin (n + (1 + r)) → ℝ),
      D.IsDefinable U' ∧ IsOpen U' ∧ D.IsDefinableMap U' a' ∧
      ContDiffOn ℝ 1 a' U' ∧ (∀ y ∈ U', a' y ≠ 0) ∧
      IsRolleLeaf U' a' {y : Fin (n + (1 + r)) → ℝ | y ∘ e ∈ L j} := fun j ↦
    exists_rolleLeaf_preimage_comp_inj e.injective (hU_def j) (hU_open j) (ha_def j) (ha_cd j)
      (ha_nz j) (hL j)
  choose U' a' hU'_def hU'_open ha'_def ha'_cd ha'_nz hL' using hleaf
  let σS : Fin (p + ((n + 1) + r)) → Fin (p + (n + (1 + r))) :=
    Fin.addCases (fun i ↦ Fin.castAdd (n + (1 + r)) i) (fun j ↦ Fin.natAdd p (e j))
  let S' : Set (Fin (p + (n + (1 + r))) → ℝ) := {z | z ∘ σS ∈ S}
  have hS'_def : D.IsDefinable S' := hS.preimage_coord σS
  have hcomp_S : ∀ (u : Fin p → ℝ) (y' : Fin (n + (1 + r)) → ℝ),
      Fin.append u y' ∘ σS = Fin.append u (y' ∘ e) := fun u y' ↦ by
    ext idx
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · simp only [Function.comp_apply, σS, Fin.addCases_left, Fin.append_left]
    · simp only [Function.comp_apply, σS, Fin.addCases_right, Fin.append_right]
  refine ⟨hsub, hcl, p, 1 + r, k, S', U', a', fun j ↦ {y' | y' ∘ e ∈ L j}, w,
    hS'_def, hU'_def, hU'_open, ha'_def, ha'_cd, ha'_nz, hL', ?_⟩
  have hEq : (fun m ↦ (OMinimalStructure.splitLeft (p := n) (n := 1 + r) ∘
      OMinimalStructure.squashPi) ''
        {y' : Fin (n + (1 + r)) → ℝ | Fin.append (w m) y' ∈ S' ∧ ∀ j : Fin k, y' ∘ e ∈ L j}) =
      (fun m ↦ Fin.init '' ((OMinimalStructure.splitLeft (p := n + 1) (n := r) ∘
        OMinimalStructure.squashPi) ''
        {y : Fin ((n + 1) + r) → ℝ | Fin.append (w m) y ∈ S ∧ ∀ j : Fin k, y ∈ L j})) := by
    funext m
    ext x
    constructor
    · rintro ⟨y', ⟨hy'S, hy'L⟩, rfl⟩
      refine ⟨(OMinimalStructure.splitLeft (p := n + 1) (n := r) ∘ OMinimalStructure.squashPi)
          (y' ∘ e), ⟨y' ∘ e, ⟨?_, hy'L⟩, rfl⟩, funext fun i ↦ ?_⟩
      · simpa [S', hcomp_S] using hy'S
      · exact congrArg (fun idx ↦ OMinimalStructure.squash (y' idx)) (Fin.ext rfl)
    · rintro ⟨_, ⟨y, ⟨hyS, hyL⟩, rfl⟩, rfl⟩
      have he_eq : (y ∘ e.symm) ∘ e = y := by ext idx; simp
      refine ⟨y ∘ e.symm, ⟨?_, fun j ↦ by simpa [he_eq] using hyL j⟩, funext fun i ↦ ?_⟩
      · simpa [S', hcomp_S, he_eq] using hyS
      · have hidx : e.symm (Fin.castAdd (1 + r) i) = Fin.castAdd r i.castSucc :=
          e.injective (by simp [e, Fin.ext_iff])
        exact congrArg (fun idx ↦ OMinimalStructure.squash (y idx)) hidx
  change HausdorffLimit (fun m ↦ (OMinimalStructure.splitLeft (p := n) (n := 1 + r) ∘
      OMinimalStructure.squashPi) ''
        {y' | Fin.append (w m) y' ∈ S' ∧ ∀ j : Fin k, y' ∘ e ∈ L j}) _
  rw [hEq]
  exact hlim.image_one_lipschitz dist_init_le

theorem IsCompactLimit.proj_splitLeft {D : OMinimalStructure} {p q : ℕ}
    {A : Set (Fin (p + q) → ℝ)} (hA : IsCompactLimit D A) :
    IsCompactLimit D (OMinimalStructure.splitLeft (p := p) (n := q) '' A) := by
  induction q with
  | zero =>
    have hEq : OMinimalStructure.splitLeft (p := p) (n := 0) '' A = A := by
      ext x; simp [splitLeft_zero_eq]
    rwa [hEq]
  | succ q ih =>
    have hEq : OMinimalStructure.splitLeft (p := p) (n := q + 1) '' A =
        OMinimalStructure.splitLeft (p := p) (n := q) '' (Fin.init '' A) := by
      rw [← Set.image_comp]
      congr 1
    rw [hEq]
    exact ih hA.proj_init

theorem IsCompactLimit.preimage_equiv {D : OMinimalStructure} {n : ℕ} (σ : Fin n ≃ Fin n)
    {A : Set (Fin n → ℝ)} (hA : IsCompactLimit D A) :
    IsCompactLimit D {x : Fin n → ℝ | x ∘ σ ∈ A} := by
  have hEqA : {x : Fin n → ℝ | x ∘ σ ∈ A} = (fun u ↦ u ∘ σ.symm) '' A := by
    ext x
    constructor
    · intro hx; exact ⟨x ∘ σ, hx, by ext i; simp⟩
    · rintro ⟨u, hu, rfl⟩; simpa [Function.comp_assoc] using hu
  have hsub : {x : Fin n → ℝ | x ∘ σ ∈ A} ⊆ closedCube n := fun x hx ↦ by
    rw [mem_closedCube]
    intro i
    have h := (mem_closedCube.mp (hA.subset_closedCube hx)) (σ.symm i)
    simpa [Function.comp_apply] using h
  have hcl : IsClosed {x : Fin n → ℝ | x ∘ σ ∈ A} :=
    hA.isClosed.preimage (continuous_pi fun i ↦ continuous_apply (σ i))
  obtain ⟨-, -, p, r, k, S, U, a, L, w, hS, hU_def, hU_open, ha_def, ha_cd, ha_nz, hL, hlim⟩ := hA
  let eFun : Fin (n + r) → Fin (n + r) :=
    Fin.addCases (fun i ↦ Fin.castAdd r (σ i)) (fun j ↦ Fin.natAdd n j)
  let eInv : Fin (n + r) → Fin (n + r) :=
    Fin.addCases (fun i ↦ Fin.castAdd r (σ.symm i)) (fun j ↦ Fin.natAdd n j)
  have he_left : Function.LeftInverse eInv eFun := fun idx ↦ by
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx <;> simp [eFun, eInv]
  have he_right : Function.RightInverse eInv eFun := fun idx ↦ by
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx <;> simp [eFun, eInv]
  let e : Fin (n + r) ≃ Fin (n + r) := ⟨eFun, eInv, he_left, he_right⟩
  have hleaf : ∀ j : Fin k, ∃ (U' : Set (Fin (n + r) → ℝ))
      (a' : (Fin (n + r) → ℝ) → Fin (n + r) → ℝ),
      D.IsDefinable U' ∧ IsOpen U' ∧ D.IsDefinableMap U' a' ∧
      ContDiffOn ℝ 1 a' U' ∧ (∀ y ∈ U', a' y ≠ 0) ∧
      IsRolleLeaf U' a' {y : Fin (n + r) → ℝ | y ∘ e ∈ L j} := fun j ↦
    exists_rolleLeaf_preimage_comp_inj e.injective (hU_def j) (hU_open j) (ha_def j) (ha_cd j)
      (ha_nz j) (hL j)
  choose U' a' hU'_def hU'_open ha'_def ha'_cd ha'_nz hL' using hleaf
  let σS : Fin (p + (n + r)) → Fin (p + (n + r)) :=
    Fin.addCases (fun i ↦ Fin.castAdd (n + r) i) (fun j ↦ Fin.natAdd p (e j))
  let S' : Set (Fin (p + (n + r)) → ℝ) := {z | z ∘ σS ∈ S}
  have hS'_def : D.IsDefinable S' := hS.preimage_coord σS
  have hcomp_S : ∀ (u : Fin p → ℝ) (y' : Fin (n + r) → ℝ),
      Fin.append u y' ∘ σS = Fin.append u (y' ∘ e) := fun u y' ↦ by
    ext idx
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · simp only [Function.comp_apply, σS, Fin.addCases_left, Fin.append_left]
    · simp only [Function.comp_apply, σS, Fin.addCases_right, Fin.append_right]
  refine ⟨hsub, hcl, p, r, k, S', U', a', fun j ↦ {y' | y' ∘ e ∈ L j}, w,
    hS'_def, hU'_def, hU'_open, ha'_def, ha'_cd, ha'_nz, hL', ?_⟩
  have hEq : (fun m ↦ (OMinimalStructure.splitLeft (p := n) (n := r) ∘
      OMinimalStructure.squashPi) ''
        {y' : Fin (n + r) → ℝ | Fin.append (w m) y' ∈ S' ∧ ∀ j : Fin k, y' ∘ e ∈ L j}) =
      (fun m ↦ (fun u ↦ u ∘ σ.symm) '' ((OMinimalStructure.splitLeft (p := n) (n := r) ∘
        OMinimalStructure.squashPi) ''
        {y : Fin (n + r) → ℝ | Fin.append (w m) y ∈ S ∧ ∀ j : Fin k, y ∈ L j})) := by
    funext m
    ext x
    constructor
    · rintro ⟨y', ⟨hy'S, hy'L⟩, rfl⟩
      refine ⟨(OMinimalStructure.splitLeft (p := n) (n := r) ∘ OMinimalStructure.squashPi)
          (y' ∘ e), ⟨y' ∘ e, ⟨by simpa [S', hcomp_S] using hy'S, hy'L⟩, rfl⟩, funext fun i ↦ ?_⟩
      change OMinimalStructure.squash (y' (eFun (Fin.castAdd r (σ.symm i)))) =
        OMinimalStructure.squash (y' (Fin.castAdd r i))
      simp [eFun]
    · rintro ⟨_, ⟨y, ⟨hyS, hyL⟩, rfl⟩, rfl⟩
      have he_eq : (y ∘ e.symm) ∘ e = y := by ext idx; simp
      refine ⟨y ∘ e.symm, ⟨by simpa [S', hcomp_S, he_eq] using hyS,
        fun j ↦ by simpa [he_eq] using hyL j⟩, funext fun i ↦ ?_⟩
      change OMinimalStructure.squash (y (eInv (Fin.castAdd r i))) =
        OMinimalStructure.squash (y (Fin.castAdd r (σ.symm i)))
      simp [eInv]
  change HausdorffLimit (fun m ↦ (OMinimalStructure.splitLeft (p := n) (n := r) ∘
      OMinimalStructure.squashPi) ''
        {y' | Fin.append (w m) y' ∈ S' ∧ ∀ j : Fin k, y' ∘ e ∈ L j}) _
  rw [hEq, hEqA]
  exact hlim.image_one_lipschitz fun x y ↦ (dist_comp_equiv σ.symm x y).le

theorem IsCompactLimit.prod_append {D : OMinimalStructure} {n₁ n₂ : ℕ}
    {A₁ : Set (Fin n₁ → ℝ)} {A₂ : Set (Fin n₂ → ℝ)}
    (hA₁ : IsCompactLimit D A₁) (hA₂ : IsCompactLimit D A₂) :
    IsCompactLimit D {z : Fin (n₁ + n₂) → ℝ |
      OMinimalStructure.splitLeft z ∈ A₁ ∧ OMinimalStructure.splitRight z ∈ A₂} := by
  let A : Set (Fin (n₁ + n₂) → ℝ) :=
    {z | OMinimalStructure.splitLeft z ∈ A₁ ∧ OMinimalStructure.splitRight z ∈ A₂}
  have hsub : A ⊆ closedCube (n₁ + n₂) := fun z ⟨hz₁, hz₂⟩ ↦ by
    rw [mem_closedCube]
    intro i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · exact (mem_closedCube.mp (hA₁.subset_closedCube hz₁)) a
    · exact (mem_closedCube.mp (hA₂.subset_closedCube hz₂)) b
  have hcl : IsClosed A :=
    (hA₁.isClosed.preimage (continuous_pi fun i ↦ continuous_apply (Fin.castAdd n₂ i))).inter
      (hA₂.isClosed.preimage (continuous_pi fun j ↦ continuous_apply (Fin.natAdd n₁ j)))
  obtain ⟨-, -, p₁, r₁, k₁, S₁, U₁, a₁, L₁, w₁, hS₁, hU₁_def, hU₁_open, ha₁_def, ha₁_cd,
    ha₁_nz, hL₁, hlim₁⟩ := hA₁
  obtain ⟨-, -, p₂, r₂, k₂, S₂, U₂, a₂, L₂, w₂, hS₂, hU₂_def, hU₂_open, ha₂_def, ha₂_cd,
    ha₂_nz, hL₂, hlim₂⟩ := hA₂
  let e₁ : Fin (n₁ + r₁) → Fin ((n₁ + n₂) + (r₁ + r₂)) :=
    Fin.addCases (fun i ↦ Fin.castAdd (r₁ + r₂) (Fin.castAdd n₂ i))
      (fun j ↦ Fin.natAdd (n₁ + n₂) (Fin.castAdd r₂ j))
  let e₂ : Fin (n₂ + r₂) → Fin ((n₁ + n₂) + (r₁ + r₂)) :=
    Fin.addCases (fun i ↦ Fin.castAdd (r₁ + r₂) (Fin.natAdd n₁ i))
      (fun j ↦ Fin.natAdd (n₁ + n₂) (Fin.natAdd r₁ j))
  have he₁_inj : Function.Injective e₁ := fun x y hxy ↦ by
    refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) y)
      (fun j₁ ↦ Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) y) x hxy
    · intro h; simp only [e₁, Fin.addCases_left] at h
      have h' : (i₁ : ℕ) = (i₂ : ℕ) := by simpa [Fin.ext_iff] using h
      exact congrArg (Fin.castAdd r₁) (Fin.ext h')
    · intro h; simp only [e₁, Fin.addCases_left, Fin.addCases_right] at h
      have h' : (i₁ : ℕ) = (n₁ + n₂) + (j₂ : ℕ) := by simpa [Fin.ext_iff] using h
      omega
    · intro h; simp only [e₁, Fin.addCases_left, Fin.addCases_right] at h
      have h' : (n₁ + n₂) + (j₁ : ℕ) = (i₂ : ℕ) := by simpa [Fin.ext_iff] using h
      omega
    · intro h; simp only [e₁, Fin.addCases_right] at h
      have h' : (n₁ + n₂) + (j₁ : ℕ) = (n₁ + n₂) + (j₂ : ℕ) := by simpa [Fin.ext_iff] using h
      exact congrArg (Fin.natAdd n₁) (Fin.ext (by omega))
  have he₂_inj : Function.Injective e₂ := fun x y hxy ↦ by
    refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) y)
      (fun j₁ ↦ Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) y) x hxy
    · intro h; simp only [e₂, Fin.addCases_left] at h
      have h' : n₁ + (i₁ : ℕ) = n₁ + (i₂ : ℕ) := by simpa [Fin.ext_iff] using h
      exact congrArg (Fin.castAdd r₂) (Fin.ext (by omega))
    · intro h; simp only [e₂, Fin.addCases_left, Fin.addCases_right] at h
      have h' : n₁ + (i₁ : ℕ) = (n₁ + n₂) + (r₁ + (j₂ : ℕ)) := by simpa [Fin.ext_iff] using h
      omega
    · intro h; simp only [e₂, Fin.addCases_left, Fin.addCases_right] at h
      have h' : (n₁ + n₂) + (r₁ + (j₁ : ℕ)) = n₁ + (i₂ : ℕ) := by simpa [Fin.ext_iff] using h
      omega
    · intro h; simp only [e₂, Fin.addCases_right] at h
      have h' : (n₁ + n₂) + (r₁ + (j₁ : ℕ)) = (n₁ + n₂) + (r₁ + (j₂ : ℕ)) := by
        simpa [Fin.ext_iff] using h
      exact congrArg (Fin.natAdd n₂) (Fin.ext (by omega))
  obtain ⟨U, a, hU_def, hU_open, ha_def, ha_cd, ha_nz, hL⟩ := pull_rolleLeaves_pair he₁_inj he₂_inj
    hU₁_def hU₁_open ha₁_def ha₁_cd ha₁_nz hL₁ hU₂_def hU₂_open ha₂_def ha₂_cd ha₂_nz hL₂
  let L : Fin (k₁ + k₂) → Set (Fin ((n₁ + n₂) + (r₁ + r₂)) → ℝ) :=
    Fin.addCases (fun j ↦ {y | y ∘ e₁ ∈ L₁ j}) (fun j ↦ {y | y ∘ e₂ ∈ L₂ j})
  let σ₁ : Fin (p₁ + (n₁ + r₁)) → Fin ((p₁ + p₂) + ((n₁ + n₂) + (r₁ + r₂))) :=
    Fin.addCases (fun i ↦ Fin.castAdd _ (Fin.castAdd p₂ i)) (fun j ↦ Fin.natAdd (p₁ + p₂) (e₁ j))
  let σ₂ : Fin (p₂ + (n₂ + r₂)) → Fin ((p₁ + p₂) + ((n₁ + n₂) + (r₁ + r₂))) :=
    Fin.addCases (fun i ↦ Fin.castAdd _ (Fin.natAdd p₁ i)) (fun j ↦ Fin.natAdd (p₁ + p₂) (e₂ j))
  let S : Set (Fin ((p₁ + p₂) + ((n₁ + n₂) + (r₁ + r₂))) → ℝ) :=
    {z | z ∘ σ₁ ∈ S₁} ∩ {z | z ∘ σ₂ ∈ S₂}
  have hS_def : D.IsDefinable S := (hS₁.preimage_coord σ₁).inter (hS₂.preimage_coord σ₂)
  let w : ℕ → Fin (p₁ + p₂) → ℝ := fun m ↦ Fin.append (w₁ m) (w₂ m)
  have hcomp₁ : ∀ (m : ℕ) (y : Fin ((n₁ + n₂) + (r₁ + r₂)) → ℝ),
      Fin.append (w m) y ∘ σ₁ = Fin.append (w₁ m) (y ∘ e₁) := fun m y ↦ by
    ext idx
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · simp only [Function.comp_apply, σ₁, w, Fin.addCases_left, Fin.append_left]
    · simp only [Function.comp_apply, σ₁, Fin.addCases_right, Fin.append_right]
  have hcomp₂ : ∀ (m : ℕ) (y : Fin ((n₁ + n₂) + (r₁ + r₂)) → ℝ),
      Fin.append (w m) y ∘ σ₂ = Fin.append (w₂ m) (y ∘ e₂) := fun m y ↦ by
    ext idx
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · simp only [Function.comp_apply, σ₂, w, Fin.addCases_left, Fin.append_left, Fin.append_right]
    · simp only [Function.comp_apply, σ₂, Fin.addCases_right, Fin.append_right]
  refine ⟨hsub, hcl, p₁ + p₂, r₁ + r₂, k₁ + k₂, S, U, a, L, w, hS_def,
    hU_def, hU_open, ha_def, ha_cd, ha_nz, hL, ?_⟩
  have hEq : (fun m ↦ (OMinimalStructure.splitLeft (p := n₁ + n₂) (n := r₁ + r₂) ∘
      OMinimalStructure.squashPi) ''
        {y | Fin.append (w m) y ∈ S ∧ ∀ j : Fin (k₁ + k₂), y ∈ L j}) =
      fun m ↦ {z : Fin (n₁ + n₂) → ℝ |
        OMinimalStructure.splitLeft z ∈
          (OMinimalStructure.splitLeft (p := n₁) (n := r₁) ∘ OMinimalStructure.squashPi) ''
            {y₁ | Fin.append (w₁ m) y₁ ∈ S₁ ∧ ∀ j : Fin k₁, y₁ ∈ L₁ j} ∧
        OMinimalStructure.splitRight z ∈
          (OMinimalStructure.splitLeft (p := n₂) (n := r₂) ∘ OMinimalStructure.squashPi) ''
            {y₂ | Fin.append (w₂ m) y₂ ∈ S₂ ∧ ∀ j : Fin k₂, y₂ ∈ L₂ j}} := by
    funext m
    ext z
    constructor
    · rintro ⟨y, ⟨⟨hyS₁, hyS₂⟩, hyL⟩, rfl⟩
      refine ⟨⟨y ∘ e₁, ⟨by simpa [hcomp₁] using hyS₁,
          fun j₁ ↦ by simpa [L] using hyL (Fin.castAdd k₂ j₁)⟩, funext fun i ↦ ?_⟩,
        ⟨y ∘ e₂, ⟨by simpa [hcomp₂] using hyS₂,
          fun j₂ ↦ by simpa [L] using hyL (Fin.natAdd k₁ j₂)⟩, funext fun i ↦ ?_⟩⟩
      · change OMinimalStructure.squash (y (e₁ (Fin.castAdd r₁ i))) =
          OMinimalStructure.squash (y (Fin.castAdd (r₁ + r₂) (Fin.castAdd n₂ i)))
        simp only [e₁, Fin.addCases_left]
      · change OMinimalStructure.squash (y (e₂ (Fin.castAdd r₂ i))) =
          OMinimalStructure.squash (y (Fin.castAdd (r₁ + r₂) (Fin.natAdd n₁ i)))
        simp only [e₂, Fin.addCases_left]
    · rintro ⟨⟨y₁, ⟨hy₁S, hy₁L⟩, hzy₁⟩, ⟨y₂, ⟨hy₂S, hy₂L⟩, hzy₂⟩⟩
      let y : Fin ((n₁ + n₂) + (r₁ + r₂)) → ℝ :=
        Fin.append
          (Fin.append (OMinimalStructure.splitLeft (p := n₁) (n := r₁) y₁)
            (OMinimalStructure.splitLeft (p := n₂) (n := r₂) y₂))
          (Fin.append (OMinimalStructure.splitRight (p := n₁) (n := r₁) y₁)
            (OMinimalStructure.splitRight (p := n₂) (n := r₂) y₂))
      have hye₁ : y ∘ e₁ = y₁ := by
        ext idx
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
        · change y (e₁ (Fin.castAdd r₁ i)) = y₁ (Fin.castAdd r₁ i)
          dsimp only [y, e₁]; rw [Fin.addCases_left, Fin.append_left, Fin.append_left]; rfl
        · change y (e₁ (Fin.natAdd n₁ j)) = y₁ (Fin.natAdd n₁ j)
          dsimp only [y, e₁]; rw [Fin.addCases_right, Fin.append_right, Fin.append_left]; rfl
      have hye₂ : y ∘ e₂ = y₂ := by
        ext idx
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
        · change y (e₂ (Fin.castAdd r₂ i)) = y₂ (Fin.castAdd r₂ i)
          dsimp only [y, e₂]; rw [Fin.addCases_left, Fin.append_left, Fin.append_right]; rfl
        · change y (e₂ (Fin.natAdd n₂ j)) = y₂ (Fin.natAdd n₂ j)
          dsimp only [y, e₂]; rw [Fin.addCases_right, Fin.append_right, Fin.append_right]; rfl
      refine ⟨y, ⟨⟨by simpa [S, hcomp₁, hye₁] using hy₁S,
          by simpa [S, hcomp₂, hye₂] using hy₂S⟩, fun j ↦ ?_⟩, ?_⟩
      · refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
        · simpa [L, hye₁] using hy₁L j₁
        · simpa [L, hye₂] using hy₂L j₂
      · ext idx
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
        · have hi := congrFun hzy₁ i
          change OMinimalStructure.squash (y (Fin.castAdd (r₁ + r₂) (Fin.castAdd n₂ i))) =
            z (Fin.castAdd n₂ i)
          dsimp only [y]; rw [Fin.append_left, Fin.append_left]; exact hi
        · have hj := congrFun hzy₂ j
          change OMinimalStructure.squash (y (Fin.castAdd (r₁ + r₂) (Fin.natAdd n₁ j))) =
            z (Fin.natAdd n₁ j)
          dsimp only [y]; rw [Fin.append_left, Fin.append_right]; exact hj
  rw [hEq]
  exact hlim₁.prod_append hlim₂

/-! ### 4. Closure of `ℋ_n(D)` under Unions, Intersections, and Uniform Fiber Bounds -/

theorem IsCompactLimit.union {D : OMinimalStructure} {n : ℕ}
    {A₁ A₂ : Set (Fin n → ℝ)} (hA₁ : IsCompactLimit D A₁) (hA₂ : IsCompactLimit D A₂) :
    IsCompactLimit D (A₁ ∪ A₂) := by
  by_cases h1 : A₁ = ∅
  · simpa [h1] using hA₂
  by_cases h2 : A₂ = ∅
  · simpa [h2] using hA₁
  have hne₁ : A₁.Nonempty := Set.ne_empty_iff_nonempty.mp h1
  have hne₂ : A₂.Nonempty := Set.ne_empty_iff_nonempty.mp h2
  have hsub : A₁ ∪ A₂ ⊆ closedCube n :=
    Set.union_subset hA₁.subset_closedCube hA₂.subset_closedCube
  have hcl : IsClosed (A₁ ∪ A₂) := hA₁.isClosed.union hA₂.isClosed
  obtain ⟨-, -, p₁, r₁, k₁, S₁, U₁, a₁, L₁, w₁, hS₁, hU₁_def, hU₁_open, ha₁_def, ha₁_cd,
    ha₁_nz, hL₁, hlim₁⟩ := hA₁
  obtain ⟨-, -, p₂, r₂, k₂, S₂, U₂, a₂, L₂, w₂, hS₂, hU₂_def, hU₂_open, ha₂_def, ha₂_cd,
    ha₂_nz, hL₂, hlim₂⟩ := hA₂
  obtain ⟨N₁, hN₁⟩ := hlim₁.eventually_nonempty hne₁
  obtain ⟨N₂, hN₂⟩ := hlim₂.eventually_nonempty hne₂
  let N₀ := max N₁ N₂
  let w₁' : ℕ → Fin p₁ → ℝ := fun m ↦ w₁ (m + N₀)
  let w₂' : ℕ → Fin p₂ → ℝ := fun m ↦ w₂ (m + N₀)
  have hex₁ : ∀ m, ∃ c : Fin (n + r₁) → ℝ, Fin.append (w₁' m) c ∈ S₁ ∧ ∀ j : Fin k₁, c ∈ L₁ j :=
    fun m ↦ by
      obtain ⟨_, ⟨c, hc, rfl⟩⟩ := hN₁ (m + N₀) ((le_max_left N₁ N₂).trans (Nat.le_add_left N₀ m))
      exact ⟨c, hc⟩
  have hex₂ : ∀ m, ∃ c : Fin (n + r₂) → ℝ, Fin.append (w₂' m) c ∈ S₂ ∧ ∀ j : Fin k₂, c ∈ L₂ j :=
    fun m ↦ by
      obtain ⟨_, ⟨c, hc, rfl⟩⟩ := hN₂ (m + N₀) ((le_max_right N₁ N₂).trans (Nat.le_add_left N₀ m))
      exact ⟨c, hc⟩
  choose c₁ hc₁S hc₁L using hex₁
  choose c₂ hc₂S hc₂L using hex₂
  let d₁ := n + r₁
  let d₂ := n + r₂
  let r := d₁ + d₂
  let p := (p₁ + d₁) + (p₂ + d₂)
  let e₁ : Fin d₁ → Fin (n + r) := fun j ↦ Fin.natAdd n (Fin.castAdd d₂ j)
  let e₂ : Fin d₂ → Fin (n + r) := fun j ↦ Fin.natAdd n (Fin.natAdd d₁ j)
  have he₁_inj : Function.Injective e₁ := fun _ _ h ↦
    Fin.ext (by have := congrArg Fin.val h; simp [e₁] at this; omega)
  have he₂_inj : Function.Injective e₂ := fun _ _ h ↦
    Fin.ext (by have := congrArg Fin.val h; simp [e₂] at this; omega)
  obtain ⟨U, a, hU_def, hU_open, ha_def, ha_cd, ha_nz, hL⟩ :=
    pull_rolleLeaves_pair he₁_inj he₂_inj hU₁_def hU₁_open ha₁_def ha₁_cd ha₁_nz hL₁
      hU₂_def hU₂_open ha₂_def ha₂_cd ha₂_nz hL₂
  let L : Fin (k₁ + k₂) → Set (Fin (n + r) → ℝ) :=
    Fin.addCases (fun j ↦ {y | y ∘ e₁ ∈ L₁ j}) (fun j ↦ {y | y ∘ e₂ ∈ L₂ j})
  let σ₁ : Fin (p₁ + d₁) → Fin (p + (n + r)) :=
    Fin.addCases (fun i ↦ Fin.castAdd (n + r) (Fin.castAdd (p₂ + d₂) (Fin.castAdd d₁ i)))
      (fun j ↦ Fin.natAdd p (e₁ j))
  let σ₂ : Fin (p₂ + d₂) → Fin (p + (n + r)) :=
    Fin.addCases (fun i ↦ Fin.castAdd (n + r) (Fin.natAdd (p₁ + d₁) (Fin.castAdd d₂ i)))
      (fun j ↦ Fin.natAdd p (e₂ j))
  let B₁ : Set (Fin (p + (n + r)) → ℝ) :=
    {z | z ∘ σ₁ ∈ S₁} ∩
    (⋂ i : Fin n, {z | z (Fin.natAdd p (Fin.castAdd r i)) =
      z (Fin.natAdd p (e₁ (Fin.castAdd r₁ i)))}) ∩
    (⋂ j : Fin d₂, {z | z (Fin.natAdd p (e₂ j)) =
      z (Fin.castAdd (n + r) (Fin.natAdd (p₁ + d₁) (Fin.natAdd p₂ j)))})
  let B₂ : Set (Fin (p + (n + r)) → ℝ) :=
    {z | z ∘ σ₂ ∈ S₂} ∩
    (⋂ i : Fin n, {z | z (Fin.natAdd p (Fin.castAdd r i)) =
      z (Fin.natAdd p (e₂ (Fin.castAdd r₂ i)))}) ∩
    (⋂ j : Fin d₁, {z | z (Fin.natAdd p (e₁ j)) =
      z (Fin.castAdd (n + r) (Fin.castAdd (p₂ + d₂) (Fin.natAdd p₁ j)))})
  have hB₁_def : D.IsDefinable B₁ :=
    ((hS₁.preimage_coord σ₁).inter
      (OMinimalStructure.IsDefinable.iInter_fin fun i ↦
        OMinimalStructure.IsDefinable.eq_coord D _ _)).inter
      (OMinimalStructure.IsDefinable.iInter_fin fun j ↦
        OMinimalStructure.IsDefinable.eq_coord D _ _)
  have hB₂_def : D.IsDefinable B₂ :=
    ((hS₂.preimage_coord σ₂).inter
      (OMinimalStructure.IsDefinable.iInter_fin fun i ↦
        OMinimalStructure.IsDefinable.eq_coord D _ _)).inter
      (OMinimalStructure.IsDefinable.iInter_fin fun j ↦
        OMinimalStructure.IsDefinable.eq_coord D _ _)
  let w : ℕ → Fin p → ℝ :=
    fun m ↦ Fin.append (Fin.append (w₁' m) (c₁ m)) (Fin.append (w₂' m) (c₂ m))
  have hcomp₁ : ∀ (m : ℕ) (y : Fin (n + r) → ℝ),
      Fin.append (w m) y ∘ σ₁ = Fin.append (w₁' m) (y ∘ e₁) := fun m y ↦ by
    ext idx
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · simp only [Function.comp_apply, σ₁, w, Fin.addCases_left, Fin.append_left]
    · simp only [Function.comp_apply, σ₁, Fin.addCases_right, Fin.append_right]
  have hcomp₂ : ∀ (m : ℕ) (y : Fin (n + r) → ℝ),
      Fin.append (w m) y ∘ σ₂ = Fin.append (w₂' m) (y ∘ e₂) := fun m y ↦ by
    ext idx
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · simp only [Function.comp_apply, σ₂, w, Fin.addCases_left, Fin.append_left, Fin.append_right]
    · simp only [Function.comp_apply, σ₂, Fin.addCases_right, Fin.append_right]
  refine ⟨hsub, hcl, p, r, k₁ + k₂, B₁ ∪ B₂, U, a, L, w, hB₁_def.union hB₂_def,
    hU_def, hU_open, ha_def, ha_cd, ha_nz, hL, ?_⟩
  have hEq : (fun m ↦ (OMinimalStructure.splitLeft (p := n) (n := r) ∘
      OMinimalStructure.squashPi) ''
        {y | Fin.append (w m) y ∈ B₁ ∪ B₂ ∧ ∀ j : Fin (k₁ + k₂), y ∈ L j}) =
      fun m ↦
        ((OMinimalStructure.splitLeft (p := n) (n := r₁) ∘ OMinimalStructure.squashPi) ''
          {y₁ | Fin.append (w₁' m) y₁ ∈ S₁ ∧ ∀ j : Fin k₁, y₁ ∈ L₁ j}) ∪
        ((OMinimalStructure.splitLeft (p := n) (n := r₂) ∘ OMinimalStructure.squashPi) ''
          {y₂ | Fin.append (w₂' m) y₂ ∈ S₂ ∧ ∀ j : Fin k₂, y₂ ∈ L₂ j}) := by
    funext m
    ext x
    constructor
    · rintro ⟨y, ⟨hyB₁ | hyB₂, hyL⟩, rfl⟩
      · refine Or.inl ⟨y ∘ e₁, ⟨by simpa [B₁, hcomp₁] using hyB₁.1.1,
            fun j₁ ↦ by simpa [L] using hyL (Fin.castAdd k₂ j₁)⟩, funext fun i ↦ ?_⟩
        have heq_i := Set.mem_iInter.mp hyB₁.1.2 i
        simp only [mem_ofPred_eq, Fin.append_right] at heq_i
        change OMinimalStructure.squash (y (e₁ (Fin.castAdd r₁ i))) =
          OMinimalStructure.squash (y (Fin.castAdd r i))
        rw [heq_i]
      · refine Or.inr ⟨y ∘ e₂, ⟨by simpa [B₂, hcomp₂] using hyB₂.1.1,
            fun j₂ ↦ by simpa [L] using hyL (Fin.natAdd k₁ j₂)⟩, funext fun i ↦ ?_⟩
        have heq_i := Set.mem_iInter.mp hyB₂.1.2 i
        simp only [mem_ofPred_eq, Fin.append_right] at heq_i
        change OMinimalStructure.squash (y (e₂ (Fin.castAdd r₂ i))) =
          OMinimalStructure.squash (y (Fin.castAdd r i))
        rw [heq_i]
    · rintro (⟨y₁, ⟨hy₁S, hy₁L⟩, rfl⟩ | ⟨y₂, ⟨hy₂S, hy₂L⟩, rfl⟩)
      · let y : Fin (n + r) → ℝ :=
          Fin.append (OMinimalStructure.splitLeft (p := n) (n := r₁) y₁) (Fin.append y₁ (c₂ m))
        have hye₁ : y ∘ e₁ = y₁ := funext fun j ↦ by
          change y (Fin.natAdd n (Fin.castAdd d₂ j)) = y₁ j
          dsimp only [y]; rw [Fin.append_right, Fin.append_left]
        have hye₂ : y ∘ e₂ = c₂ m := funext fun j ↦ by
          change y (Fin.natAdd n (Fin.natAdd d₁ j)) = c₂ m j
          dsimp only [y]; rw [Fin.append_right, Fin.append_right]
        refine ⟨y, ⟨Or.inl ⟨⟨by simpa [B₁, hcomp₁, hye₁] using hy₁S,
            Set.mem_iInter.mpr fun i ↦ ?_⟩, Set.mem_iInter.mpr fun j ↦ ?_⟩, fun j ↦ ?_⟩,
          funext fun i ↦ ?_⟩
        · simp only [mem_ofPred_eq, Fin.append_right]
          dsimp only [y, e₁]; rw [Fin.append_left, Fin.append_right, Fin.append_left]; rfl
        · simp only [mem_ofPred_eq, Fin.append_right, Fin.append_left]
          dsimp only [y, w, e₂]
          rw [Fin.append_right, Fin.append_right, Fin.append_right, Fin.append_right]
        · refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
          · simpa [L, hye₁] using hy₁L j₁
          · simpa [L, hye₂] using hc₂L m j₂
        · change OMinimalStructure.squash (y (Fin.castAdd r i)) =
            OMinimalStructure.squash (y₁ (Fin.castAdd r₁ i))
          dsimp only [y]; rw [Fin.append_left]; rfl
      · let y : Fin (n + r) → ℝ :=
          Fin.append (OMinimalStructure.splitLeft (p := n) (n := r₂) y₂) (Fin.append (c₁ m) y₂)
        have hye₁ : y ∘ e₁ = c₁ m := funext fun j ↦ by
          change y (Fin.natAdd n (Fin.castAdd d₂ j)) = c₁ m j
          dsimp only [y]; rw [Fin.append_right, Fin.append_left]
        have hye₂ : y ∘ e₂ = y₂ := funext fun j ↦ by
          change y (Fin.natAdd n (Fin.natAdd d₁ j)) = y₂ j
          dsimp only [y]; rw [Fin.append_right, Fin.append_right]
        refine ⟨y, ⟨Or.inr ⟨⟨by simpa [B₂, hcomp₂, hye₂] using hy₂S,
            Set.mem_iInter.mpr fun i ↦ ?_⟩, Set.mem_iInter.mpr fun j ↦ ?_⟩, fun j ↦ ?_⟩,
          funext fun i ↦ ?_⟩
        · simp only [mem_ofPred_eq, Fin.append_right]
          dsimp only [y, e₂]; rw [Fin.append_left, Fin.append_right, Fin.append_right]; rfl
        · simp only [mem_ofPred_eq, Fin.append_right, Fin.append_left]
          dsimp only [y, w, e₁]
          rw [Fin.append_right, Fin.append_left, Fin.append_left, Fin.append_right]
        · refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
          · simpa [L, hye₁] using hc₁L m j₁
          · simpa [L, hye₂] using hy₂L j₂
        · change OMinimalStructure.squash (y (Fin.castAdd r i)) =
            OMinimalStructure.squash (y₂ (Fin.castAdd r₂ i))
          dsimp only [y]; rw [Fin.append_left]; rfl
  rw [hEq]
  have hshift : StrictMono (fun m : ℕ ↦ m + N₀) := fun _ _ h ↦ Nat.add_lt_add_right h N₀
  exact (hlim₁.comp_strictMono hshift).union (hlim₂.comp_strictMono hshift)

theorem IsCompactLimit.inter {D : OMinimalStructure} {n : ℕ}
    {A₁ A₂ : Set (Fin n → ℝ)} (hA₁ : IsCompactLimit D A₁) (hA₂ : IsCompactLimit D A₂) :
    IsCompactLimit D (A₁ ∩ A₂) := by
  have hA₁_cl : IsClosed A₁ := hA₁.isClosed
  have hA₂_cl : IsClosed A₂ := hA₂.isClosed
  have hsub : A₁ ∩ A₂ ⊆ closedCube n := Set.inter_subset_left.trans hA₁.subset_closedCube
  have hcl : IsClosed (A₁ ∩ A₂) := hA₁_cl.inter hA₂_cl
  obtain ⟨-, -, p₁, r₁, k₁, S₁, U₁, a₁, L₁, w₁, hS₁, hU₁_def, hU₁_open, ha₁_def, ha₁_cd,
    ha₁_nz, hL₁, hlim₁⟩ := hA₁
  obtain ⟨-, -, p₂, r₂, k₂, S₂, U₂, a₂, L₂, w₂, hS₂, hU₂_def, hU₂_open, ha₂_def, ha₂_cd,
    ha₂_nz, hL₂, hlim₂⟩ := hA₂
  let F₁ : ℕ → Set (Fin n → ℝ) := fun m ↦
    (OMinimalStructure.splitLeft (p := n) (n := r₁) ∘ OMinimalStructure.squashPi) ''
      {y₁ | Fin.append (w₁ m) y₁ ∈ S₁ ∧ ∀ j : Fin k₁, y₁ ∈ L₁ j}
  let F₂ : ℕ → Set (Fin n → ℝ) := fun m ↦
    (OMinimalStructure.splitLeft (p := n) (n := r₂) ∘ OMinimalStructure.squashPi) ''
      {y₂ | Fin.append (w₂ m) y₂ ∈ S₂ ∧ ∀ j : Fin k₂, y₂ ∈ L₂ j}
  let ε : ℕ → ℝ := fun j ↦ 1 / (j + 1 : ℝ)
  have hε_pos : ∀ j, 0 < ε j := fun j ↦ by positivity
  have hex_m : ∀ j : ℕ, ∃ m : ℕ,
      ((∀ x ∈ F₁ m, ∃ y ∈ A₁, dist x y < ε j / 4) ∧
        (∀ y ∈ A₁, ∃ x ∈ F₁ m, dist x y < ε j / 4)) ∧
      ((∀ x ∈ F₂ m, ∃ y ∈ A₂, dist x y < ε j / 4) ∧
        (∀ y ∈ A₂, ∃ x ∈ F₂ m, dist x y < ε j / 4)) := by
    intro j
    obtain ⟨N₁, hN₁⟩ := hlim₁ (ε j / 4) (by linarith [hε_pos j])
    obtain ⟨N₂, hN₂⟩ := hlim₂ (ε j / 4) (by linarith [hε_pos j])
    exact ⟨max N₁ N₂, hN₁ _ (le_max_left _ _), hN₂ _ (le_max_right _ _)⟩
  choose m_of hm₁ hm₂ using hex_m
  let r := r₁ + (n + r₂)
  let p := (p₁ + p₂) + 1
  let e₁ : Fin (n + r₁) → Fin (n + r) :=
    Fin.addCases (fun i ↦ Fin.castAdd r i) (fun j ↦ Fin.natAdd n (Fin.castAdd (n + r₂) j))
  let e₂ : Fin (n + r₂) → Fin (n + r) := fun j ↦ Fin.natAdd n (Fin.natAdd r₁ j)
  have he₁_inj : Function.Injective e₁ := fun x y hxy ↦ by
    refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) y)
      (fun j₁ ↦ Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) y) x hxy
    · intro h; simp only [e₁, Fin.addCases_left] at h
      exact congrArg (Fin.castAdd r₁) (Fin.ext (by simpa [Fin.ext_iff] using h))
    · intro h; simp only [e₁, Fin.addCases_left, Fin.addCases_right] at h
      have h' : (i₁ : ℕ) = n + (j₂ : ℕ) := by simpa [Fin.ext_iff] using h
      omega
    · intro h; simp only [e₁, Fin.addCases_left, Fin.addCases_right] at h
      have h' : n + (j₁ : ℕ) = (i₂ : ℕ) := by simpa [Fin.ext_iff] using h
      omega
    · intro h; simp only [e₁, Fin.addCases_right] at h
      have h' : n + (j₁ : ℕ) = n + (j₂ : ℕ) := by simpa [Fin.ext_iff] using h
      exact congrArg (Fin.natAdd n) (Fin.ext (by omega))
  have he₂_inj : Function.Injective e₂ := fun _ _ h ↦
    Fin.ext (by have := congrArg Fin.val h; simp [e₂] at this; omega)
  obtain ⟨U, a, hU_def, hU_open, ha_def, ha_cd, ha_nz, hL⟩ := pull_rolleLeaves_pair he₁_inj he₂_inj
    hU₁_def hU₁_open ha₁_def ha₁_cd ha₁_nz hL₁ hU₂_def hU₂_open ha₂_def ha₂_cd ha₂_nz hL₂
  let L : Fin (k₁ + k₂) → Set (Fin (n + r) → ℝ) :=
    Fin.addCases (fun j ↦ {y | y ∘ e₁ ∈ L₁ j}) (fun j ↦ {y | y ∘ e₂ ∈ L₂ j})
  let σ₁ : Fin (p₁ + (n + r₁)) → Fin (p + (n + r)) :=
    Fin.addCases (fun i ↦ Fin.castAdd (n + r) (Fin.castAdd p₂ i).castSucc)
      (fun j ↦ Fin.natAdd p (e₁ j))
  let σ₂ : Fin (p₂ + (n + r₂)) → Fin (p + (n + r)) :=
    Fin.addCases (fun i ↦ Fin.castAdd (n + r) (Fin.natAdd p₁ i).castSucc)
      (fun j ↦ Fin.natAdd p (e₂ j))
  let Φdist : (Fin (p + (n + r)) → ℝ) → Fin ((n + n) + 1) → ℝ := fun z ↦
    Fin.snoc (Fin.append
      (fun i : Fin n ↦ OMinimalStructure.squash (z (Fin.natAdd p (Fin.castAdd r i))))
      (fun i : Fin n ↦ OMinimalStructure.squash (z (Fin.natAdd p (e₂ (Fin.castAdd r₂ i))))))
      (z (Fin.castAdd (n + r) (Fin.last (p₁ + p₂))))
  have hΦdist_def : D.IsDefinableMap Set.univ Φdist := by
    have h1 : D.IsDefinableMap Set.univ (fun z : Fin (p + (n + r)) → ℝ ↦
        fun i : Fin n ↦ OMinimalStructure.squash (z (Fin.natAdd p (Fin.castAdd r i)))) :=
      (OMinimalStructure.IsDefinableMap.squashPi D n).comp
        ⟨OMinimalStructure.IsDefinable.univ D _, fun i ↦
          OMinimalStructure.IsDefinableFun.proj (OMinimalStructure.IsDefinable.univ D _) _⟩
        (fun _ _ ↦ Set.mem_univ _)
    have h2 : D.IsDefinableMap Set.univ (fun z : Fin (p + (n + r)) → ℝ ↦
        fun i : Fin n ↦ OMinimalStructure.squash (z (Fin.natAdd p (e₂ (Fin.castAdd r₂ i))))) :=
      (OMinimalStructure.IsDefinableMap.squashPi D n).comp
        ⟨OMinimalStructure.IsDefinable.univ D _, fun i ↦
          OMinimalStructure.IsDefinableFun.proj (OMinimalStructure.IsDefinable.univ D _) _⟩
        (fun _ _ ↦ Set.mem_univ _)
    refine ⟨OMinimalStructure.IsDefinable.univ D _, fun idx ↦ ?_⟩
    refine Fin.lastCases ?_ (fun k ↦ ?_) idx
    · exact (OMinimalStructure.IsDefinableFun.proj (OMinimalStructure.IsDefinable.univ D _) _).congr
        fun z _ ↦ by dsimp only [Φdist]; rw [Fin.snoc_last]
    · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
      · exact (h1.2 i).congr fun z _ ↦ by
          dsimp only [Φdist]; rw [Fin.snoc_castSucc, Fin.append_left]
      · exact (h2.2 i).congr fun z _ ↦ by
          dsimp only [Φdist]; rw [Fin.snoc_castSucc, Fin.append_right]
  let Sdist : Set (Fin (p + (n + r)) → ℝ) :=
    {z | z ∈ Set.univ ∧ Φdist z ∈ {u : Fin ((n + n) + 1) → ℝ |
      dist (OMinimalStructure.splitLeft (Fin.init u))
        (OMinimalStructure.splitRight (Fin.init u)) ≤ u (Fin.last (n + n))}}
  have hSdist_def : D.IsDefinable Sdist :=
    OMinimalStructure.IsDefinable.preimage_map hΦdist_def
      (OMinimalStructure.IsDefinable.dist_le D n)
  let S : Set (Fin (p + (n + r)) → ℝ) := ({z | z ∘ σ₁ ∈ S₁} ∩ {z | z ∘ σ₂ ∈ S₂}) ∩ Sdist
  have hS_def : D.IsDefinable S :=
    ((hS₁.preimage_coord σ₁).inter (hS₂.preimage_coord σ₂)).inter hSdist_def
  let w : ℕ → Fin p → ℝ := fun j ↦ Fin.snoc (Fin.append (w₁ (m_of j)) (w₂ (m_of j))) (ε j)
  have hcomp₁ : ∀ (j : ℕ) (y : Fin (n + r) → ℝ),
      Fin.append (w j) y ∘ σ₁ = Fin.append (w₁ (m_of j)) (y ∘ e₁) := fun j y ↦ by
    ext idx
    refine Fin.addCases (fun i ↦ ?_) (fun l ↦ ?_) idx
    · simp only [Function.comp_apply, σ₁, w, Fin.addCases_left, Fin.append_left, Fin.snoc_castSucc]
    · simp only [Function.comp_apply, σ₁, Fin.addCases_right, Fin.append_right]
  have hcomp₂ : ∀ (j : ℕ) (y : Fin (n + r) → ℝ),
      Fin.append (w j) y ∘ σ₂ = Fin.append (w₂ (m_of j)) (y ∘ e₂) := fun j y ↦ by
    ext idx
    refine Fin.addCases (fun i ↦ ?_) (fun l ↦ ?_) idx
    · simp only [Function.comp_apply, σ₂, w, Fin.addCases_left, Fin.append_left,
        Fin.snoc_castSucc, Fin.append_right]
    · simp only [Function.comp_apply, σ₂, Fin.addCases_right, Fin.append_right]
  have hdist_iff : ∀ (j : ℕ) (y : Fin (n + r) → ℝ),
      Fin.append (w j) y ∈ Sdist ↔
        dist ((OMinimalStructure.splitLeft (p := n) (n := r₁) ∘ OMinimalStructure.squashPi)
            (y ∘ e₁))
          ((OMinimalStructure.splitLeft (p := n) (n := r₂) ∘ OMinimalStructure.squashPi)
            (y ∘ e₂)) ≤ ε j := fun j y ↦ by
    have h1 : OMinimalStructure.splitLeft (Fin.init (Φdist (Fin.append (w j) y))) =
        (OMinimalStructure.splitLeft (p := n) (n := r₁) ∘ OMinimalStructure.squashPi) (y ∘ e₁) := by
      ext i
      change Φdist (Fin.append (w j) y) (Fin.castAdd n i).castSucc =
        OMinimalStructure.squash (y (e₁ (Fin.castAdd r₁ i)))
      dsimp only [Φdist]
      rw [Fin.snoc_castSucc, Fin.append_left, Fin.append_right]
      simp only [e₁, Fin.addCases_left]
    have h2 : OMinimalStructure.splitRight (Fin.init (Φdist (Fin.append (w j) y))) =
        (OMinimalStructure.splitLeft (p := n) (n := r₂) ∘ OMinimalStructure.squashPi) (y ∘ e₂) := by
      ext i
      change Φdist (Fin.append (w j) y) (Fin.natAdd n i).castSucc =
        OMinimalStructure.squash (y (e₂ (Fin.castAdd r₂ i)))
      dsimp only [Φdist]
      rw [Fin.snoc_castSucc, Fin.append_right, Fin.append_right]
    have h3 : Φdist (Fin.append (w j) y) (Fin.last (n + n)) = ε j := by
      dsimp only [Φdist, w]; rw [Fin.snoc_last, Fin.append_left, Fin.snoc_last]
    simp only [Sdist, mem_ofPred_eq, mem_univ, true_and, h1, h2, h3]
  refine ⟨hsub, hcl, p, r, k₁ + k₂, S, U, a, L, w, hS_def,
    hU_def, hU_open, ha_def, ha_cd, ha_nz, hL, ?_⟩
  let G : ℕ → Set (Fin n → ℝ) :=
    fun j ↦ {u ∈ F₁ (m_of j) | ∃ v ∈ F₂ (m_of j), dist u v ≤ ε j}
  have hEq : (fun j ↦ (OMinimalStructure.splitLeft (p := n) (n := r) ∘
      OMinimalStructure.squashPi) ''
        {y | Fin.append (w j) y ∈ S ∧ ∀ l : Fin (k₁ + k₂), y ∈ L l}) = G := by
    funext j
    ext u
    constructor
    · rintro ⟨y, ⟨⟨⟨hyS₁, hyS₂⟩, hyDist⟩, hyL⟩, rfl⟩
      have hu₁ : (OMinimalStructure.splitLeft (p := n) (n := r) ∘ OMinimalStructure.squashPi) y =
          (OMinimalStructure.splitLeft (p := n) (n := r₁) ∘
            OMinimalStructure.squashPi) (y ∘ e₁) := by
        ext i
        change OMinimalStructure.squash (y (Fin.castAdd r i)) =
          OMinimalStructure.squash (y (e₁ (Fin.castAdd r₁ i)))
        simp only [e₁, Fin.addCases_left]
      refine ⟨⟨y ∘ e₁, ⟨by simpa [hcomp₁] using hyS₁,
          fun j₁ ↦ by simpa [L] using hyL (Fin.castAdd k₂ j₁)⟩, hu₁.symm⟩,
        (OMinimalStructure.splitLeft (p := n) (n := r₂) ∘ OMinimalStructure.squashPi) (y ∘ e₂),
        ⟨y ∘ e₂, ⟨by simpa [hcomp₂] using hyS₂,
          fun j₂ ↦ by simpa [L] using hyL (Fin.natAdd k₁ j₂)⟩, rfl⟩, ?_⟩
      rw [hu₁]
      exact (hdist_iff j y).mp hyDist
    · rintro ⟨⟨y₁, ⟨hy₁S, hy₁L⟩, rfl⟩, v, ⟨y₂, ⟨hy₂S, hy₂L⟩, rfl⟩, hd⟩
      let y : Fin (n + r) → ℝ := Fin.append (OMinimalStructure.splitLeft (p := n) (n := r₁) y₁)
        (Fin.append (OMinimalStructure.splitRight (p := n) (n := r₁) y₁) y₂)
      have hye₁ : y ∘ e₁ = y₁ := by
        ext idx
        refine Fin.addCases (fun i ↦ ?_) (fun l ↦ ?_) idx
        · change y (e₁ (Fin.castAdd r₁ i)) = y₁ (Fin.castAdd r₁ i)
          dsimp only [y, e₁]; rw [Fin.addCases_left, Fin.append_left]; rfl
        · change y (e₁ (Fin.natAdd n l)) = y₁ (Fin.natAdd n l)
          dsimp only [y, e₁]; rw [Fin.addCases_right, Fin.append_right, Fin.append_left]; rfl
      have hye₂ : y ∘ e₂ = y₂ := funext fun l ↦ by
        change y (Fin.natAdd n (Fin.natAdd r₁ l)) = y₂ l
        dsimp only [y]; rw [Fin.append_right, Fin.append_right]
      refine ⟨y, ⟨⟨⟨by simpa [hcomp₁, hye₁] using hy₁S, by simpa [hcomp₂, hye₂] using hy₂S⟩,
        (hdist_iff j y).mpr (by simpa [hye₁, hye₂] using hd)⟩, fun l ↦ ?_⟩, funext fun i ↦ ?_⟩
      · refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) l
        · simpa [L, hye₁] using hy₁L j₁
        · simpa [L, hye₂] using hy₂L j₂
      · change OMinimalStructure.squash (y (Fin.castAdd r i)) =
          OMinimalStructure.squash (y₁ (Fin.castAdd r₁ i))
        dsimp only [y]; rw [Fin.append_left]; rfl
  rw [hEq]
  intro δ hδ
  have hdir1 : ∃ J₁ : ℕ, ∀ j ≥ J₁, ∀ u ∈ G j, ∃ y ∈ A₁ ∩ A₂, dist u y < δ := by
    by_contra hno
    push Not at hno
    choose j_of hj_ge u_of huG hufar using hno
    let req : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ j_of prev + 1
    let idx : ℕ → ℕ := fun r ↦ j_of (req r)
    have hidx_strict : StrictMono idx :=
      strictMono_nat_of_lt_succ fun r ↦ Nat.lt_of_succ_le (hj_ge (j_of (req r) + 1))
    have hu_cube : ∀ r, u_of (req r) ∈ closedCube n := fun r ↦ by
      obtain ⟨y₁, -, hy₁⟩ := (huG (req r)).1
      rw [← hy₁]
      exact mem_closedCube.mpr fun i ↦
        ⟨(OMinimalStructure.squash_mem_Ioo _).1.le, (OMinimalStructure.squash_mem_Ioo _).2.le⟩
    obtain ⟨u₀, -, τ, hτ, hlim_u⟩ := (isCompact_closedCube n).tendsto_subseq hu_cube
    have hu₀A₁ : u₀ ∈ A₁ := by
      rw [← hA₁_cl.closure_eq, Metric.mem_closure_iff]
      intro η hη
      obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp hlim_u (η / 2) (half_pos hη)
      obtain ⟨R₂, hR₂⟩ := exists_nat_one_div_lt (half_pos hη)
      let r := max R₁ R₂
      have hidx_ge : R₂ ≤ idx (τ r) := (le_max_right R₁ R₂).trans ((hidx_strict.comp hτ).id_le r)
      have hε_lt : ε (idx (τ r)) / 4 < η / 2 := by
        have hle : (R₂ : ℝ) + 1 ≤ (idx (τ r) : ℝ) + 1 := by
          exact_mod_cast Nat.add_le_add_right hidx_ge 1
        have h1 : 1 / ((idx (τ r) : ℝ) + 1) ≤ 1 / ((R₂ : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) hle
        dsimp only [ε]; linarith
      obtain ⟨y₁, hy₁A, hd₁⟩ := (hm₁ (idx (τ r))).1 (u_of (req (τ r))) (huG (req (τ r))).1
      refine ⟨y₁, hy₁A, ?_⟩
      have hu_lt : dist u₀ (u_of (req (τ r))) < η / 2 := by
        rw [dist_comm]; exact hR₁ r (le_max_left R₁ R₂)
      linarith [dist_triangle u₀ (u_of (req (τ r))) y₁]
    have hu₀A₂ : u₀ ∈ A₂ := by
      rw [← hA₂_cl.closure_eq, Metric.mem_closure_iff]
      intro η hη
      obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp hlim_u (η / 3) (by linarith)
      obtain ⟨R₂, hR₂⟩ := exists_nat_one_div_lt (show (0 : ℝ) < η / 3 by linarith)
      let r := max R₁ R₂
      have hidx_ge : R₂ ≤ idx (τ r) := (le_max_right R₁ R₂).trans ((hidx_strict.comp hτ).id_le r)
      have hε_lt : ε (idx (τ r)) < η / 3 := by
        have hle : (R₂ : ℝ) + 1 ≤ (idx (τ r) : ℝ) + 1 := by
          exact_mod_cast Nat.add_le_add_right hidx_ge 1
        have h1 : 1 / ((idx (τ r) : ℝ) + 1) ≤ 1 / ((R₂ : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) hle
        dsimp only [ε]; linarith
      obtain ⟨v, hvF₂, huv⟩ := (huG (req (τ r))).2
      obtain ⟨y₂, hy₂A, hvy₂⟩ := (hm₂ (idx (τ r))).1 v hvF₂
      refine ⟨y₂, hy₂A, ?_⟩
      have hu_lt : dist u₀ (u_of (req (τ r))) < η / 3 := by
        rw [dist_comm]; exact hR₁ r (le_max_left R₁ R₂)
      have huv' : dist (u_of (req (τ r))) v ≤ ε (idx (τ r)) := huv
      have htri1 := dist_triangle u₀ (u_of (req (τ r))) y₂
      have htri2 := dist_triangle (u_of (req (τ r))) v y₂
      linarith [hε_pos (idx (τ r))]
    obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp hlim_u δ hδ
    exact not_lt_of_ge (hufar (req (τ R)) u₀ ⟨hu₀A₁, hu₀A₂⟩) (hR R le_rfl)
  obtain ⟨J₁, hJ₁⟩ := hdir1
  obtain ⟨J₂, hJ₂⟩ := exists_nat_one_div_lt hδ
  refine ⟨max J₁ J₂, fun j hj ↦ ⟨hJ₁ j (le_of_max_le_left hj), fun y ⟨hy₁, hy₂⟩ ↦ ?_⟩⟩
  obtain ⟨u, huF₁, huy⟩ := (hm₁ j).2 y hy₁
  obtain ⟨v, hvF₂, hvy⟩ := (hm₂ j).2 y hy₂
  have huv : dist u v ≤ ε j := by
    have htri := dist_triangle u y v
    rw [dist_comm y v] at htri
    linarith [hε_pos j]
  have hε_lt : ε j < δ := by
    have hle : (J₂ : ℝ) + 1 ≤ (j : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (le_of_max_le_right hj) 1
    exact (one_div_le_one_div_of_le (by positivity) hle).trans_lt hJ₂
  exact ⟨u, ⟨huF₁, v, hvF₂, huv⟩, by linarith [hε_pos j]⟩

/-- **Uniform Fiber Component Bound for `ℋ_n(D)`**: for every `A ∈ ℋ_{p + q}(D)`, there is a
single uniform bound `N : ℕ` such that every fiber `{y : Fin q → ℝ | Fin.append x y ∈ A}` has at
most `N` connected components. -/
theorem IsCompactLimit.uniform_fiber_components {D : OMinimalStructure} {p q : ℕ}
    {A : Set (Fin (p + q) → ℝ)} (hA : IsCompactLimit D A) :
    ∃ N : ℕ, ∀ x : Fin p → ℝ,
      HasBoundedComponents N {y : Fin q → ℝ | Fin.append x y ∈ A} := by
  obtain ⟨hA_sub, hA_cl, p₀, r, k, S, U, a, L, w, hS, hU_def, hU_open, ha_def, ha_cd,
    ha_nz, hL, hlim⟩ := hA
  let P := (p₀ + p) + 1
  let d := (p + q) + r
  let σS : Fin (p₀ + d) → Fin (P + d) :=
    Fin.addCases (fun i ↦ Fin.castAdd d (Fin.castAdd p i).castSucc) (fun j ↦ Fin.natAdd P j)
  let Φdist : (Fin (P + d) → ℝ) → Fin ((p + p) + 1) → ℝ := fun z ↦
    Fin.snoc (Fin.append
      (fun i : Fin p ↦
        OMinimalStructure.squash (z (Fin.natAdd P (Fin.castAdd r (Fin.castAdd q i)))))
      (fun i : Fin p ↦ z (Fin.castAdd d (Fin.natAdd p₀ i).castSucc)))
      (z (Fin.castAdd d (Fin.last (p₀ + p))))
  have hΦdist_def : D.IsDefinableMap Set.univ Φdist := by
    have h1 : D.IsDefinableMap Set.univ (fun z : Fin (P + d) → ℝ ↦
        fun i : Fin p ↦ OMinimalStructure.squash
          (z (Fin.natAdd P (Fin.castAdd r (Fin.castAdd q i))))) :=
      (OMinimalStructure.IsDefinableMap.squashPi D p).comp
        ⟨OMinimalStructure.IsDefinable.univ D _, fun i ↦
          OMinimalStructure.IsDefinableFun.proj (OMinimalStructure.IsDefinable.univ D _) _⟩
        (fun _ _ ↦ Set.mem_univ _)
    refine ⟨OMinimalStructure.IsDefinable.univ D _, fun idx ↦ ?_⟩
    refine Fin.lastCases ?_ (fun m ↦ ?_) idx
    · exact (OMinimalStructure.IsDefinableFun.proj (OMinimalStructure.IsDefinable.univ D _) _).congr
        fun z _ ↦ by dsimp only [Φdist]; rw [Fin.snoc_last]
    · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) m
      · exact (h1.2 i).congr fun z _ ↦ by
          dsimp only [Φdist]; rw [Fin.snoc_castSucc, Fin.append_left]
      · exact (OMinimalStructure.IsDefinableFun.proj
          (OMinimalStructure.IsDefinable.univ D _) _).congr fun z _ ↦ by
            dsimp only [Φdist]; rw [Fin.snoc_castSucc, Fin.append_right]
  let Sdist : Set (Fin (P + d) → ℝ) :=
    {z | z ∈ Set.univ ∧ Φdist z ∈ {u : Fin ((p + p) + 1) → ℝ |
      dist (OMinimalStructure.splitLeft (Fin.init u))
        (OMinimalStructure.splitRight (Fin.init u)) ≤ u (Fin.last (p + p))}}
  have hSdist_def : D.IsDefinable Sdist :=
    OMinimalStructure.IsDefinable.preimage_map hΦdist_def
      (OMinimalStructure.IsDefinable.dist_le D p)
  let S_slice : Set (Fin (P + d) → ℝ) := {z | z ∘ σS ∈ S} ∩ Sdist
  have hSslice_def : D.IsDefinable S_slice := (hS.preimage_coord σS).inter hSdist_def
  obtain ⟨N, hN⟩ := khovanskii_rolle_uniform_fibers hSslice_def hU_def hU_open ha_def ha_cd ha_nz hL
  let projR : (Fin d → ℝ) → Fin q → ℝ :=
    fun y i ↦ OMinimalStructure.squash (y (Fin.castAdd r (Fin.natAdd p i)))
  have hprojR_cont : Continuous projR := continuous_pi fun i ↦
    OMinimalStructure.contDiff_squash.continuous.comp (continuous_apply _)
  let F : ℕ → Set (Fin (p + q) → ℝ) := fun m ↦
    (OMinimalStructure.splitLeft (p := p + q) (n := r) ∘ OMinimalStructure.squashPi) ''
      {y : Fin d → ℝ | Fin.append (w m) y ∈ S ∧ ∀ j : Fin k, y ∈ L j}
  refine ⟨N, fun x ↦ ?_⟩
  let Ax : Set (Fin q → ℝ) := {y : Fin q → ℝ | Fin.append x y ∈ A}
  have hAx_sub : Ax ⊆ closedCube q := fun y hy ↦ by
    rw [mem_closedCube]
    intro i
    have h := (mem_closedCube.mp (hA_sub hy)) (Fin.natAdd p i)
    simpa [Fin.append_right] using h
  have hAx_cl : IsClosed Ax := hA_cl.preimage (continuous_pi fun idx ↦
    Fin.addCases (fun i ↦ by simpa [Fin.append_left] using continuous_const)
      (fun j ↦ by simpa [Fin.append_right] using continuous_apply j) idx)
  have hAx_comp : IsCompact Ax := (isCompact_closedCube q).of_isClosed_subset hAx_cl hAx_sub
  let ε : ℕ → ℝ := fun j ↦ 1 / (j + 1 : ℝ)
  have hε_pos : ∀ j, 0 < ε j := fun j ↦ by positivity
  have hex_m : ∀ j : ℕ, ∃ m : ℕ,
      (∀ z ∈ F m, ∃ z' ∈ A, dist z z' < ε j / 2) ∧
      (∀ z' ∈ A, ∃ z ∈ F m, dist z z' < ε j / 2) := fun j ↦ by
    obtain ⟨M, hM⟩ := hlim (ε j / 2) (half_pos (hε_pos j))
    exact ⟨M, hM M le_rfl⟩
  choose m_of hm₁ hm₂ using hex_m
  let param : ℕ → Fin P → ℝ := fun j ↦ Fin.snoc (Fin.append (w (m_of j)) x) (ε j)
  let H : ℕ → Set (Fin q → ℝ) := fun j ↦ projR ''
    {y : Fin d → ℝ | Fin.append (param j) y ∈ S_slice ∧ ∀ l : Fin k, y ∈ L l}
  have hH_bdd : ∀ j, HasBoundedComponents N (H j) := fun j ↦
    HasBoundedComponents.image (hN (param j)) hprojR_cont.continuousOn
  have hH_eq : ∀ j, H j = {v : Fin q → ℝ | ∃ u : Fin p → ℝ,
      Fin.append u v ∈ F (m_of j) ∧ dist u x ≤ ε j} := by
    intro j
    have hcompS : ∀ y : Fin d → ℝ,
        Fin.append (param j) y ∘ σS = Fin.append (w (m_of j)) y := fun y ↦ by
      ext idx
      refine Fin.addCases (fun i ↦ ?_) (fun l ↦ ?_) idx
      · simp only [Function.comp_apply, σS, param, Fin.addCases_left, Fin.append_left,
          Fin.snoc_castSucc]
      · simp only [Function.comp_apply, σS, Fin.addCases_right, Fin.append_right]
    have hdist_y : ∀ y : Fin d → ℝ, Fin.append (param j) y ∈ Sdist ↔
        dist (fun i : Fin p ↦ OMinimalStructure.squash (y (Fin.castAdd r (Fin.castAdd q i)))) x ≤
          ε j := fun y ↦ by
      have h1 : OMinimalStructure.splitLeft (Fin.init (Φdist (Fin.append (param j) y))) =
          fun i : Fin p ↦ OMinimalStructure.squash (y (Fin.castAdd r (Fin.castAdd q i))) := by
        ext i
        change Φdist (Fin.append (param j) y) (Fin.castAdd p i).castSucc = _
        dsimp only [Φdist]; rw [Fin.snoc_castSucc, Fin.append_left, Fin.append_right]
      have h2 : OMinimalStructure.splitRight (Fin.init (Φdist (Fin.append (param j) y))) = x := by
        ext i
        change Φdist (Fin.append (param j) y) (Fin.natAdd p i).castSucc = x i
        dsimp only [Φdist, param]
        rw [Fin.snoc_castSucc, Fin.append_right, Fin.append_left, Fin.snoc_castSucc,
          Fin.append_right]
      have h3 : Φdist (Fin.append (param j) y) (Fin.last (p + p)) = ε j := by
        dsimp only [Φdist, param]; rw [Fin.snoc_last, Fin.append_left, Fin.snoc_last]
      simp only [Sdist, mem_ofPred_eq, mem_univ, true_and, h1, h2, h3]
    ext v
    constructor
    · rintro ⟨y, ⟨⟨hyS, hyD⟩, hyL⟩, rfl⟩
      refine ⟨fun i ↦ OMinimalStructure.squash (y (Fin.castAdd r (Fin.castAdd q i))),
        ⟨y, ⟨by simpa [hcompS] using hyS, hyL⟩, ?_⟩, (hdist_y y).mp hyD⟩
      ext idx
      refine Fin.addCases (fun i ↦ ?_) (fun l ↦ ?_) idx
      · change OMinimalStructure.squash (y (Fin.castAdd r (Fin.castAdd q i))) = _
        rw [Fin.append_left]
      · change OMinimalStructure.squash (y (Fin.castAdd r (Fin.natAdd p l))) = _
        rw [Fin.append_right]
    · rintro ⟨u, ⟨y, ⟨hyS, hyL⟩, hyuv⟩, hux⟩
      have hu_eq : (fun i : Fin p ↦
          OMinimalStructure.squash (y (Fin.castAdd r (Fin.castAdd q i)))) = u := funext fun i ↦ by
        have hi := congrFun hyuv (Fin.castAdd q i)
        rw [Fin.append_left] at hi
        exact hi
      have hv_eq : projR y = v := funext fun l ↦ by
        have hl := congrFun hyuv (Fin.natAdd p l)
        rw [Fin.append_right] at hl
        exact hl
      exact ⟨y, ⟨⟨by simpa [hcompS] using hyS, (hdist_y y).mpr (hu_eq ▸ hux)⟩, hyL⟩, hv_eq⟩
  have hH_lim : HausdorffLimit H Ax := by
    intro δ hδ
    have hdir1 : ∃ J₁ : ℕ, ∀ j ≥ J₁, ∀ v ∈ H j, ∃ y ∈ Ax, dist v y < δ := by
      by_contra hno
      push Not at hno
      choose j_of hj_ge v_of hvH hvfar using hno
      let req : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ j_of prev + 1
      let idx : ℕ → ℕ := fun r ↦ j_of (req r)
      have hidx_strict : StrictMono idx :=
        strictMono_nat_of_lt_succ fun r ↦ Nat.lt_of_succ_le (hj_ge (j_of (req r) + 1))
      have hv_cube : ∀ r, v_of (req r) ∈ closedCube q := fun r ↦ by
        obtain ⟨y, -, hy⟩ := hvH (req r)
        rw [← hy]
        exact mem_closedCube.mpr fun i ↦
          ⟨(OMinimalStructure.squash_mem_Ioo _).1.le, (OMinimalStructure.squash_mem_Ioo _).2.le⟩
      obtain ⟨v₀, -, τ, hτ, hlim_v⟩ := (isCompact_closedCube q).tendsto_subseq hv_cube
      have hv₀Ax : v₀ ∈ Ax := by
        change Fin.append x v₀ ∈ A
        rw [← hA_cl.closure_eq, Metric.mem_closure_iff]
        intro η hη
        obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp hlim_v (η / 2) (half_pos hη)
        obtain ⟨R₂, hR₂⟩ := exists_nat_one_div_lt (half_pos hη)
        let r := max R₁ R₂
        have hidx_ge : R₂ ≤ idx (τ r) := (le_max_right R₁ R₂).trans ((hidx_strict.comp hτ).id_le r)
        have hε_lt : ε (idx (τ r)) < η / 2 := by
          have hle : (R₂ : ℝ) + 1 ≤ (idx (τ r) : ℝ) + 1 := by
            exact_mod_cast Nat.add_le_add_right hidx_ge 1
          exact (one_div_le_one_div_of_le (by positivity) hle).trans_lt hR₂
        obtain ⟨u, huvF, hux⟩ := (hH_eq (idx (τ r))) ▸ hvH (req (τ r))
        obtain ⟨z', hz'A, hdz'⟩ := hm₁ (idx (τ r)) _ huvF
        refine ⟨z', hz'A, ?_⟩
        have hv_lt := hR₁ r (le_max_left R₁ R₂)
        rw [dist_comm] at hv_lt
        have hdu : dist x u < η / 2 := by rw [dist_comm]; exact hux.trans_lt hε_lt
        have hda : dist (Fin.append x v₀) (Fin.append u (v_of (req (τ r)))) < η / 2 :=
          (dist_append_le_max _ _ _ _).trans_lt (max_lt hdu hv_lt)
        have htri := dist_triangle (Fin.append x v₀) (Fin.append u (v_of (req (τ r)))) z'
        linarith [hε_pos (idx (τ r))]
      obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp hlim_v δ hδ
      exact not_lt_of_ge (hvfar (req (τ R)) v₀ hv₀Ax) (hR R le_rfl)
    obtain ⟨J₁, hJ₁⟩ := hdir1
    obtain ⟨J₂, hJ₂⟩ := exists_nat_one_div_lt hδ
    refine ⟨max J₁ J₂, fun j hj ↦ ⟨hJ₁ j (le_of_max_le_left hj), fun y hy ↦ ?_⟩⟩
    obtain ⟨z, hzF, hdz⟩ := hm₂ j (Fin.append x y) hy
    have hε_lt : ε j < δ := by
      have hle : (J₂ : ℝ) + 1 ≤ (j : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (le_of_max_le_right hj) 1
      exact (one_div_le_one_div_of_le (by positivity) hle).trans_lt hJ₂
    have hux : dist (OMinimalStructure.splitLeft (p := p) (n := q) z) x ≤ ε j := by
      have h1 := dist_splitLeft_le z (Fin.append x y)
      rw [OMinimalStructure.splitLeft_append] at h1
      linarith [hε_pos j]
    have hvy : dist (OMinimalStructure.splitRight (p := p) (n := q) z) y < δ := by
      have h2 := dist_splitRight_le z (Fin.append x y)
      rw [OMinimalStructure.splitRight_append] at h2
      linarith [hε_pos j]
    refine ⟨OMinimalStructure.splitRight (p := p) (n := q) z, ?_, hvy⟩
    rw [hH_eq j]
    exact ⟨OMinimalStructure.splitLeft (p := p) (n := q) z,
      by rwa [OMinimalStructure.append_splitLeft_splitRight], hux⟩
  exact hasBoundedComponents_of_hausdorffLimit hAx_comp hH_lim hH_bdd

theorem IsCompactLimit.hasBoundedComponents {D : OMinimalStructure} {n : ℕ}
    {A : Set (Fin n → ℝ)} (hA : IsCompactLimit D A) :
    ∃ N : ℕ, HasBoundedComponents N A := by
  have hcomp := hA.isCompact
  obtain ⟨-, -, p, r, k, S, U, a, L, w, hS, hU_def, hU_open, ha_def, ha_cd, ha_nz, hL, hlim⟩ := hA
  obtain ⟨N, hN⟩ := khovanskii_rolle_uniform_fibers hS hU_def hU_open ha_def ha_cd ha_nz hL
  have hcont : Continuous (OMinimalStructure.splitLeft (p := n) (n := r) ∘
      OMinimalStructure.squashPi) :=
    (continuous_pi fun i ↦ continuous_apply (Fin.castAdd r i)).comp
      (OMinimalStructure.contDiff_squashPi (n + r)).continuous
  exact ⟨N, hasBoundedComponents_of_hausdorffLimit hcomp hlim fun m ↦
    HasBoundedComponents.image (hN (w m)) hcont.continuousOn⟩

end Real
