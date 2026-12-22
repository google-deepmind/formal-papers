module

public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.CWComplex.Classical.Basic

import PaperLib.Topology.Compactness.Michael
import TauCeti.Topology.CWComplex.Classical.Normal
import TauCeti.Topology.CWComplex.Classical.Skeleton.Basic

/-!
# Paracompactness of Hausdorff CW Complexes

Every CW complex in a Hausdorff space is paracompact (Miyazaki's theorem), proved
unconditionally without countability or local finiteness assumptions via $\sigma$-locally finite
open refinements constructed by radial collar extension across the skeletal filtration (using
normality from `TauCeti.Topology.CWComplex.Classical.Normal`).

## Main declarations

- `Topology.CWComplex.paracompactSpace_of_cwComplex`: every classical CW complex in a Hausdorff
  space is paracompact (Miyazaki's theorem).
- `Topology.CWComplex.paracompactSpace_univ`: every Hausdorff space with a classical CW structure
  on `Set.univ` is paracompact.
-/

public section

open Filter Function Metric Set Topology Topology.RelCWComplex

universe u

namespace Topology.CWComplex

section CollarExtension

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]

/-- Radial collar extension of `S ⊆ skeletonLT C n` into the open `n`-cell `j` over the outer
half-annulus `1 / 2 < ‖z‖ < 1`. -/
private def radialCollar (n : ℕ) (j : cell C n) (S : Set X) : Set X :=
  map (C := C) n j ''
    { z : Fin n → ℝ | z ∈ ball 0 1 ∧ 1 / 2 < ‖z‖ ∧ map (C := C) n j (‖z‖⁻¹ • z) ∈ S }

/-- One-step collar extension of `S ⊆ skeletonLT C n` into `skeletonLT C (n + 1)` clipped inside
`U`. -/
private def extendStep (U : Set X) (n : ℕ) (S : Set X) : Set X :=
  S ∪ (⋃ j : cell C n, radialCollar (C := C) n j S) ∩ U

omit [T2Space X] in
private lemma radialCollar_subset_openCell {n : ℕ} (j : cell C n) (S : Set X) :
    radialCollar (C := C) n j S ⊆ openCell (C := C) n j :=
  image_mono fun _ hz ↦ hz.1

private lemma extendStep_subset_skeletonLT_succ {U : Set X} {n : ℕ} {S : Set X}
    (hS : S ⊆ skeletonLT C (n : ℕ∞)) :
    extendStep (C := C) U n S ⊆ skeletonLT C ((n + 1 : ℕ) : ℕ∞) := by
  refine union_subset (hS.trans (skeletonLT_mono (Nat.cast_le.mpr n.le_succ))) ?_
  refine inter_subset_left.trans (iUnion_subset fun j ↦ ?_)
  exact (radialCollar_subset_openCell j S).trans
    (by rw [Nat.cast_succ]; exact openCell_subset_skeletonLT n j)

omit [T2Space X] in
private lemma extendStep_subset {U : Set X} {n : ℕ} {S : Set X} (hSU : S ⊆ U) :
    extendStep (C := C) U n S ⊆ U :=
  union_subset hSU inter_subset_right

private lemma extendStep_inter_skeletonLT {U : Set X} {n : ℕ} {S : Set X}
    (hS : S ⊆ skeletonLT C (n : ℕ∞)) :
    extendStep (C := C) U n S ∩ (skeletonLT C (n : ℕ∞) : Set X) = S := by
  ext x
  constructor
  · rintro ⟨hx | ⟨hx_col, -⟩, hx_sk⟩
    · exact hx
    · exfalso
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx_col
      exact (disjoint_skeletonLT_openCell (C := C) le_rfl).notMem_of_mem_left hx_sk
        (radialCollar_subset_openCell j S hj)
  · intro hx
    exact ⟨Or.inl hx, hS hx⟩

private lemma mem_extendStep_map_iff {U : Set X} {n : ℕ} {S : Set X}
    (hS : S ⊆ skeletonLT C (n : ℕ∞)) (hSU : S ⊆ U) (i : cell C n)
    {z : Fin n → ℝ} (hz : z ∈ closedBall (0 : Fin n → ℝ) 1) :
    map (C := C) n i z ∈ extendStep (C := C) U n S ↔
      1 / 2 < ‖z‖ ∧ map (C := C) n i (‖z‖⁻¹ • z) ∈ S ∧ map (C := C) n i z ∈ U := by
  rcases (mem_closedBall_zero_iff.mp hz).lt_or_eq with hz_lt | hz_eq
  · have hz_ball : z ∈ ball (0 : Fin n → ℝ) 1 := mem_ball_zero_iff.mpr hz_lt
    have hop_i : map (C := C) n i z ∈ openCell (C := C) n i := ⟨z, hz_ball, rfl⟩
    have hnotS : map (C := C) n i z ∉ S := fun hs ↦
      (disjoint_skeletonLT_openCell (C := C) le_rfl).notMem_of_mem_left (hS hs) hop_i
    constructor
    · rintro (hs | ⟨hx_col, hxU⟩)
      · exact False.elim (hnotS hs)
      · obtain ⟨j, w, ⟨hw_ball, hw_half, hw_S⟩, hw_eq⟩ := mem_iUnion.mp hx_col
        have hij : j = i := by
          by_contra hne
          have hne' : (⟨n, j⟩ : Σ m, cell C m) ≠ ⟨n, i⟩ := fun h ↦
            hne (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
          exact (disjoint_openCell_of_ne hne').notMem_of_mem_left ⟨w, hw_ball, hw_eq⟩ hop_i
        subst hij
        have hwz : w = z := (map (C := C) n j).injOn
          (by rw [source_eq]; exact hw_ball) (by rw [source_eq]; exact hz_ball) hw_eq
        subst hwz
        exact ⟨hw_half, hw_S, hxU⟩
    · rintro ⟨hz_half, hz_S, hz_U⟩
      right
      exact ⟨mem_iUnion.mpr ⟨i, z, ⟨hz_ball, hz_half, hz_S⟩, rfl⟩, hz_U⟩
  · have hsk : map (C := C) n i z ∈ (skeletonLT C (n : ℕ∞) : Set X) :=
      cellFrontier_subset_skeletonLT n i ⟨z, mem_sphere_zero_iff_norm.mpr hz_eq, rfl⟩
    have himg : map (C := C) n i z ∈ extendStep (C := C) U n S ↔ map (C := C) n i z ∈ S := by
      constructor
      · intro h
        have hmem :
            map (C := C) n i z ∈ extendStep (C := C) U n S ∩ (skeletonLT C (n : ℕ∞) : Set X) :=
          ⟨h, hsk⟩
        rwa [extendStep_inter_skeletonLT hS] at hmem
      · exact fun h ↦ Or.inl h
    rw [himg, hz_eq, inv_one, one_smul]
    exact ⟨fun hs ↦ ⟨by norm_num, hs, hSU hs⟩, fun h ↦ h.2.1⟩

private lemma extendStep_inter_nonempty_imp {U₁ U₂ : Set X} {n : ℕ} {S₁ S₂ : Set X}
    (hS₁ : S₁ ⊆ skeletonLT C (n : ℕ∞)) (hS₂ : S₂ ⊆ skeletonLT C (n : ℕ∞))
    (hne : (extendStep (C := C) U₁ n S₁ ∩ extendStep (C := C) U₂ n S₂).Nonempty) :
    (S₁ ∩ S₂).Nonempty := by
  obtain ⟨y, hy₁, hy₂⟩ := hne
  by_cases hy_sk : y ∈ (skeletonLT C (n : ℕ∞) : Set X)
  · have h₁ : y ∈ extendStep (C := C) U₁ n S₁ ∩ (skeletonLT C (n : ℕ∞) : Set X) := ⟨hy₁, hy_sk⟩
    have h₂ : y ∈ extendStep (C := C) U₂ n S₂ ∩ (skeletonLT C (n : ℕ∞) : Set X) := ⟨hy₂, hy_sk⟩
    rw [extendStep_inter_skeletonLT hS₁] at h₁
    rw [extendStep_inter_skeletonLT hS₂] at h₂
    exact ⟨y, h₁, h₂⟩
  · have hy₁' : y ∈ ⋃ j : cell C n, radialCollar (C := C) n j S₁ := by
      rcases hy₁ with h | h
      · exact False.elim (hy_sk (hS₁ h))
      · exact h.1
    have hy₂' : y ∈ ⋃ j : cell C n, radialCollar (C := C) n j S₂ := by
      rcases hy₂ with h | h
      · exact False.elim (hy_sk (hS₂ h))
      · exact h.1
    obtain ⟨j₁, z₁, ⟨hz₁_ball, -, hz₁_S⟩, hz₁_eq⟩ := mem_iUnion.mp hy₁'
    obtain ⟨j₂, z₂, ⟨hz₂_ball, -, hz₂_S⟩, hz₂_eq⟩ := mem_iUnion.mp hy₂'
    have hj : j₁ = j₂ := by
      by_contra hne_j
      have hne_sig : (⟨n, j₁⟩ : Σ m, cell C m) ≠ ⟨n, j₂⟩ := fun h ↦
        hne_j (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
      exact (disjoint_openCell_of_ne hne_sig).notMem_of_mem_left
        ⟨z₁, hz₁_ball, hz₁_eq⟩ ⟨z₂, hz₂_ball, hz₂_eq⟩
    subst hj
    have hz_eq : z₁ = z₂ := (map (C := C) n j₁).injOn
      (by rw [source_eq]; exact hz₁_ball) (by rw [source_eq]; exact hz₂_ball)
      (hz₁_eq.trans hz₂_eq.symm)
    subst hz_eq
    exact ⟨map (C := C) n j₁ (‖z₁‖⁻¹ • z₁), hz₁_S, hz₂_S⟩

/-- Iterated collar extension of `S₀ ⊆ skeletonLT C k` after `d` skeleton steps inside `U`. -/
private def extendFrom (U : Set X) (k : ℕ) (S₀ : Set X) : ℕ → Set X
  | 0 => S₀
  | d + 1 => extendStep (C := C) U (k + d) (extendFrom U k S₀ d)

/-- Full collar extension of `S₀ ⊆ skeletonLT C k` to all of `C`. -/
private def extendLimit (U : Set X) (k : ℕ) (S₀ : Set X) : Set X :=
  ⋃ d : ℕ, extendFrom (C := C) U k S₀ d

private lemma extendFrom_subset_skeletonLT {U : Set X} {k : ℕ} {S₀ : Set X}
    (hS₀ : S₀ ⊆ skeletonLT C (k : ℕ∞)) (d : ℕ) :
    extendFrom (C := C) U k S₀ d ⊆ skeletonLT C ((k + d : ℕ) : ℕ∞) := by
  induction d with
  | zero => simpa only [Nat.add_zero, extendFrom] using hS₀
  | succ d ih =>
    simpa only [extendFrom, Nat.add_assoc] using extendStep_subset_skeletonLT_succ ih

omit [T2Space X] in
private lemma extendFrom_subset {U : Set X} {k : ℕ} {S₀ : Set X}
    (hSU : S₀ ⊆ U) (d : ℕ) :
    extendFrom (C := C) U k S₀ d ⊆ U := by
  induction d with
  | zero => exact hSU
  | succ d ih => exact extendStep_subset ih

omit [T2Space X] in
private lemma extendLimit_subset {U : Set X} {k : ℕ} {S₀ : Set X} (hSU : S₀ ⊆ U) :
    extendLimit (C := C) U k S₀ ⊆ U :=
  iUnion_subset fun d ↦ extendFrom_subset hSU d

omit [T2Space X] in
private lemma extendFrom_mono {U : Set X} {k : ℕ} {S₀ : Set X} :
    Monotone (extendFrom (C := C) U k S₀) :=
  monotone_nat_of_le_succ fun _ ↦ subset_union_left

omit [T2Space X] in
private lemma subset_extendLimit {U : Set X} {k : ℕ} {S₀ : Set X} :
    S₀ ⊆ extendLimit (C := C) U k S₀ :=
  subset_iUnion (extendFrom (C := C) U k S₀) 0

private lemma extendFrom_inter_skeletonLT_of_le {U : Set X} {k : ℕ} {S₀ : Set X}
    (hS₀ : S₀ ⊆ skeletonLT C (k : ℕ∞)) {d d' : ℕ} (hdd' : d ≤ d') :
    extendFrom (C := C) U k S₀ d' ∩ (skeletonLT C ((k + d : ℕ) : ℕ∞) : Set X) =
      extendFrom (C := C) U k S₀ d := by
  induction d' with
  | zero =>
    obtain rfl : d = 0 := Nat.le_zero.mp hdd'
    simpa only [Nat.add_zero, extendFrom] using inter_eq_left.mpr hS₀
  | succ m ih =>
    rcases hdd'.eq_or_lt with rfl | hlt
    · exact inter_eq_left.mpr (extendFrom_subset_skeletonLT hS₀ (m + 1))
    · have hdm : d ≤ m := Nat.lt_succ_iff.mp hlt
      have heq :
          extendFrom (C := C) U k S₀ (m + 1) ∩ (skeletonLT C ((k + m : ℕ) : ℕ∞) : Set X) =
            extendFrom (C := C) U k S₀ m :=
        extendStep_inter_skeletonLT (extendFrom_subset_skeletonLT hS₀ m)
      have hsub : (skeletonLT C ((k + d : ℕ) : ℕ∞) : Set X) ⊆ skeletonLT C ((k + m : ℕ) : ℕ∞) :=
        skeletonLT_mono (Nat.cast_le.mpr (Nat.add_le_add_left hdm k))
      rw [← inter_eq_right.mpr hsub, ← inter_assoc, heq]
      exact ih hdm

private lemma extendLimit_inter_skeletonLT {U : Set X} {k : ℕ} {S₀ : Set X}
    (hS₀ : S₀ ⊆ skeletonLT C (k : ℕ∞)) (d : ℕ) :
    extendLimit (C := C) U k S₀ ∩ (skeletonLT C ((k + d : ℕ) : ℕ∞) : Set X) =
      extendFrom (C := C) U k S₀ d := by
  ext x
  constructor
  · rintro ⟨hx, hx_sk⟩
    obtain ⟨d', hd'⟩ := mem_iUnion.mp hx
    rcases le_total d d' with h | h
    · exact (extendFrom_inter_skeletonLT_of_le hS₀ h).subset ⟨hd', hx_sk⟩
    · exact extendFrom_mono h hd'
  · exact fun hx ↦ ⟨mem_iUnion.mpr ⟨d, hx⟩, extendFrom_subset_skeletonLT hS₀ d hx⟩

private lemma extendFrom_inter_nonempty_imp {U₁ U₂ : Set X} {k d : ℕ} {S₁ S₂ : Set X}
    (hS₁ : S₁ ⊆ skeletonLT C (k : ℕ∞)) (hS₂ : S₂ ⊆ skeletonLT C ((k + d : ℕ) : ℕ∞)) :
    ∀ t : ℕ,
      (extendFrom (C := C) U₁ (k + d) S₂ t ∩ extendFrom (C := C) U₂ k S₁ (d + t)).Nonempty →
        (S₂ ∩ extendFrom (C := C) U₂ k S₁ d).Nonempty
  | 0, h => h
  | t + 1, h => by
    have heq2 :
        extendFrom (C := C) U₂ k S₁ (d + (t + 1)) =
          extendStep (C := C) U₂ (k + d + t) (extendFrom (C := C) U₂ k S₁ (d + t)) := by
      rw [← Nat.add_assoc d t 1, extendFrom, Nat.add_assoc k d t]
    have hstep :
        (extendFrom (C := C) U₁ (k + d) S₂ t ∩ extendFrom (C := C) U₂ k S₁ (d + t)).Nonempty := by
      refine extendStep_inter_nonempty_imp (U₁ := U₁) (U₂ := U₂) (n := k + d + t)
        (extendFrom_subset_skeletonLT hS₂ t) ?_ ?_
      · simpa only [Nat.add_assoc] using extendFrom_subset_skeletonLT hS₁ (d + t)
      · rwa [extendFrom, heq2] at h
    exact extendFrom_inter_nonempty_imp hS₁ hS₂ t hstep

/-- A subset `S ⊆ skeletonLT C m` is open in `skeletonLT C m` provided its pullback along every
characteristic map of dimension `< m` is open in the closed unit ball. -/
private lemma isOpen_preimage_skeletonLT_of_forall {m : ℕ} {S : Set X}
    (hS_open :
      ∀ l < m, ∀ i : cell C l,
        IsOpen { y : closedBall (0 : Fin l → ℝ) 1 | map (C := C) l i y.val ∈ S }) :
    IsOpen (((↑) : ↥(skeletonLT C (m : ℕ∞) : Set X) → X) ⁻¹' S) := by
  rw [← isClosed_compl_iff]
  have hcompl :
      (((↑) : ↥(skeletonLT C (m : ℕ∞) : Set X) → X) ⁻¹' S)ᶜ =
        ((↑) : ↥(skeletonLT C (m : ℕ∞) : Set X) → X) ⁻¹'
          ((skeletonLT C (m : ℕ∞) : Set X) \ S) := by
    ext x
    simp only [mem_compl_iff, mem_preimage, Set.mem_sdiff]
    exact ⟨fun hx ↦ ⟨x.property, hx⟩, fun hx ↦ hx.2⟩
  rw [hcompl]
  refine IsClosed.preimage continuous_subtypeVal ?_
  refine isClosed_of_disjoint_openCell_or_isClosed_inter_closedCell
    (sdiff_subset.trans (skeletonLT C _).subset_complex) fun l _ i ↦ ?_
  by_cases hlm : l < m
  · right
    have hcl_sub : closedCell (C := C) l i ⊆ skeletonLT C (m : ℕ∞) :=
      (closedCell_subset_skeletonLT l i).trans
        (skeletonLT_mono (by exact_mod_cast Nat.succ_le_of_lt hlm))
    let K : Set (closedBall (0 : Fin l → ℝ) 1) :=
      { y | map (C := C) l i y.val ∉ S }
    have hK_cl : IsClosed K := (hS_open l hlm i).isClosed_compl
    have : CompactSpace (closedBall (0 : Fin l → ℝ) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
    have hK_cpt : IsCompact K := hK_cl.isCompact
    have himg :
        ((skeletonLT C (m : ℕ∞) : Set X) \ S) ∩ closedCell (C := C) l i =
          (fun y : closedBall (0 : Fin l → ℝ) 1 ↦ map (C := C) l i y.val) '' K := by
      ext x
      constructor
      · rintro ⟨⟨_, hxS⟩, y, hy, rfl⟩
        exact ⟨⟨y, hy⟩, hxS, rfl⟩
      · rintro ⟨⟨y, hy⟩, hyS, rfl⟩
        have hmem : map (C := C) l i y ∈ closedCell (C := C) l i := ⟨y, hy, rfl⟩
        exact ⟨⟨hcl_sub hmem, hyS⟩, hmem⟩
    rw [himg]
    exact (hK_cpt.image (TauCeti.continuous_map_closedBall i)).isClosed
  · left
    exact (disjoint_skeletonLT_openCell (by exact_mod_cast Nat.le_of_not_gt hlm)).mono_left
      sdiff_subset

/-- A subset `S ⊆ C` is open in `C` provided its pullback along every characteristic map is open in
the closed unit ball. -/
private lemma isOpen_preimage_complex_of_forall {S : Set X}
    (hS_open :
      ∀ l : ℕ, ∀ i : cell C l,
        IsOpen { y : closedBall (0 : Fin l → ℝ) 1 | map (C := C) l i y.val ∈ S }) :
    IsOpen (((↑) : C → X) ⁻¹' S) := by
  rw [← isClosed_compl_iff]
  have hcompl :
      (((↑) : C → X) ⁻¹' S)ᶜ = ((↑) : C → X) ⁻¹' (C \ S) := by
    ext x
    simp only [mem_compl_iff, mem_preimage, Set.mem_sdiff]
    exact ⟨fun hx ↦ ⟨x.property, hx⟩, fun hx ↦ hx.2⟩
  rw [hcompl]
  refine IsClosed.preimage continuous_subtypeVal ?_
  refine (CWComplex.closed C (C \ S) sdiff_subset).mpr fun l i ↦ ?_
  let K : Set (closedBall (0 : Fin l → ℝ) 1) := { y | map (C := C) l i y.val ∉ S }
  have hK_cl : IsClosed K := (hS_open l i).isClosed_compl
  have : CompactSpace (closedBall (0 : Fin l → ℝ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  have hK_cpt : IsCompact K := hK_cl.isCompact
  have himg :
      (C \ S) ∩ closedCell (C := C) l i =
        (fun y : closedBall (0 : Fin l → ℝ) 1 ↦ map (C := C) l i y.val) '' K := by
    ext x
    constructor
    · rintro ⟨⟨_, hxS⟩, y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, hxS, rfl⟩
    · rintro ⟨⟨y, hy⟩, hyS, rfl⟩
      have hmem : map (C := C) l i y ∈ closedCell (C := C) l i := ⟨y, hy, rfl⟩
      exact ⟨⟨closedCell_subset_complex l i hmem, hyS⟩, hmem⟩
  rw [himg]
  exact (hK_cpt.image (TauCeti.continuous_map_closedBall i)).isClosed

/-- Converse of `isOpen_preimage_skeletonLT_of_forall`: openness in `skeletonLT C m` yields
openness on every closed ball of dimension `< m`. -/
private lemma forall_isOpen_preimage_map_of_isOpen_skeletonLT {m : ℕ} {S : Set X}
    (hS_open : IsOpen (((↑) : ↥(skeletonLT C (m : ℕ∞) : Set X) → X) ⁻¹' S)) :
    ∀ l < m, ∀ i : cell C l,
      IsOpen { y : closedBall (0 : Fin l → ℝ) 1 | map (C := C) l i y.val ∈ S } := by
  intro l hlm i
  have hcl_sub : closedCell (C := C) l i ⊆ skeletonLT C (m : ℕ∞) :=
    (closedCell_subset_skeletonLT l i).trans
      (skeletonLT_mono (by exact_mod_cast Nat.succ_le_of_lt hlm))
  let f : closedBall (0 : Fin l → ℝ) 1 → ↥(skeletonLT C (m : ℕ∞) : Set X) :=
    fun y ↦ ⟨map (C := C) l i y.val, hcl_sub ⟨y.val, y.property, rfl⟩⟩
  have hf_cont : Continuous f := (TauCeti.continuous_map_closedBall i).subtype_mk _
  exact hS_open.preimage hf_cont

/-- For `r ≤ 1`, the image `map n j '' ball 0 r` is open in `skeletonLT C (n + 1)`. -/
private lemma isOpen_preimage_skeletonLT_map_ball {n : ℕ} (j : cell C n) {r : ℝ} (hr : r ≤ 1) :
    IsOpen
      (((↑) : ↥(skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) → X) ⁻¹'
        (map (C := C) n j '' ball 0 r)) := by
  have hsub_open : map (C := C) n j '' ball 0 r ⊆ openCell (C := C) n j :=
    image_mono (ball_subset_ball hr)
  refine isOpen_preimage_skeletonLT_of_forall fun l hln i ↦ ?_
  by_cases hlt : l < n
  · have hemp :
        { y : closedBall (0 : Fin l → ℝ) 1 |
          map (C := C) l i y.val ∈ map (C := C) n j '' ball 0 r } = ∅ := by
      ext y
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hy
      have h1 : map (C := C) l i y.val ∈ (skeletonLT C (n : ℕ∞) : Set X) :=
        (closedCell_subset_skeletonLT l i).trans
          (skeletonLT_mono (by exact_mod_cast Nat.succ_le_of_lt hlt)) ⟨y.val, y.property, rfl⟩
      exact (disjoint_skeletonLT_openCell (C := C) le_rfl).notMem_of_mem_left h1 (hsub_open hy)
    rw [hemp]
    exact isOpen_empty
  · obtain rfl : l = n := by omega
    by_cases hij : i = j
    · subst hij
      have heq :
          { y : closedBall (0 : Fin l → ℝ) 1 |
            map (C := C) l i y.val ∈ map (C := C) l i '' ball 0 r } =
            Subtype.val ⁻¹' ball 0 r := by
        ext y
        simp only [mem_ofPred_eq, mem_preimage, mem_image]
        constructor
        · rintro ⟨z, hz, hzy⟩
          have hz1 : z ∈ ball (0 : Fin l → ℝ) 1 := ball_subset_ball hr hz
          have hop : map (C := C) l i z ∈ openCell (C := C) l i := ⟨z, hz1, rfl⟩
          have hy_norm : ‖y.val‖ < 1 := by
            rcases (mem_closedBall_zero_iff.mp y.property).lt_or_eq with hy_lt | hy_eq
            · exact hy_lt
            · exfalso
              have hfr : map (C := C) l i y.val ∈ cellFrontier (C := C) l i :=
                ⟨y.val, mem_sphere_zero_iff_norm.mpr hy_eq, rfl⟩
              have hsk := cellFrontier_subset_skeletonLT l i hfr
              rw [← hzy] at hsk
              exact (disjoint_skeletonLT_openCell (C := C) le_rfl).notMem_of_mem_left hsk hop
          have hy1 : y.val ∈ (map (C := C) l i).source := by
            rw [source_eq]
            exact mem_ball_zero_iff.mpr hy_norm
          have hz_src : z ∈ (map (C := C) l i).source := by
            rw [source_eq]
            exact hz1
          have hyz : y.val = z := (map (C := C) l i).injOn hy1 hz_src hzy.symm
          exact hyz ▸ hz
        · intro hy
          exact ⟨y.val, hy, rfl⟩
      rw [heq]
      exact isOpen_ball.preimage continuous_subtypeVal
    · have hemp :
          { y : closedBall (0 : Fin l → ℝ) 1 |
            map (C := C) l i y.val ∈ map (C := C) l j '' ball 0 r } = ∅ := by
        ext y
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hy
        have hop_j : map (C := C) l i y.val ∈ openCell (C := C) l j := hsub_open hy
        rcases (mem_closedBall_zero_iff.mp y.property).lt_or_eq with hy_lt | hy_eq
        · have hop_i : map (C := C) l i y.val ∈ openCell (C := C) l i :=
            ⟨y.val, mem_ball_zero_iff.mpr hy_lt, rfl⟩
          have hne : (⟨l, i⟩ : Σ m, cell C m) ≠ ⟨l, j⟩ := fun h ↦
            hij (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
          exact (disjoint_openCell_of_ne hne).notMem_of_mem_left hop_i hop_j
        · have hsk : map (C := C) l i y.val ∈ (skeletonLT C (l : ℕ∞) : Set X) :=
            cellFrontier_subset_skeletonLT l i ⟨y.val, mem_sphere_zero_iff_norm.mpr hy_eq, rfl⟩
          exact (disjoint_skeletonLT_openCell (C := C) le_rfl).notMem_of_mem_left hsk hop_j
      rw [hemp]
      exact isOpen_empty

private lemma isOpen_preimage_skeletonLT_extendStep {U : Set X} {n : ℕ} {S : Set X}
    (hS_sub : S ⊆ skeletonLT C (n : ℕ∞))
    (hS_open : IsOpen (((↑) : ↥(skeletonLT C (n : ℕ∞) : Set X) → X) ⁻¹' S))
    (hSU : S ⊆ U) (hU_open : IsOpen (((↑) : C → X) ⁻¹' U)) :
    IsOpen
      (((↑) : ↥(skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) → X) ⁻¹'
        extendStep (C := C) U n S) := by
  refine isOpen_preimage_skeletonLT_of_forall fun l hln i ↦ ?_
  by_cases hlt : l < n
  · have heq :
        { y : closedBall (0 : Fin l → ℝ) 1 |
          map (C := C) l i y.val ∈ extendStep (C := C) U n S } =
          { y : closedBall (0 : Fin l → ℝ) 1 | map (C := C) l i y.val ∈ S } := by
      ext y
      have hsk : map (C := C) l i y.val ∈ (skeletonLT C (n : ℕ∞) : Set X) :=
        (closedCell_subset_skeletonLT l i).trans
          (skeletonLT_mono (by exact_mod_cast Nat.succ_le_of_lt hlt)) ⟨y.val, y.property, rfl⟩
      constructor
      · intro hy
        have hmem :
            map (C := C) l i y.val ∈ extendStep (C := C) U n S ∩ (skeletonLT C (n : ℕ∞) : Set X) :=
          ⟨hy, hsk⟩
        rwa [extendStep_inter_skeletonLT hS_sub] at hmem
      · exact fun hy ↦ Or.inl hy
    rw [heq]
    exact forall_isOpen_preimage_map_of_isOpen_skeletonLT hS_open l hlt i
  · obtain rfl : l = n := by omega
    have heq :
        { y : closedBall (0 : Fin l → ℝ) 1 |
          map (C := C) l i y.val ∈ extendStep (C := C) U l S } =
          { y : closedBall (0 : Fin l → ℝ) 1 |
            1 / 2 < ‖y.val‖ ∧ map (C := C) l i (‖y.val‖⁻¹ • y.val) ∈ S } ∩
            { y : closedBall (0 : Fin l → ℝ) 1 | map (C := C) l i y.val ∈ U } := by
      ext y
      simpa only [mem_ofPred_eq, mem_inter_iff, and_assoc] using
        mem_extendStep_map_iff hS_sub hSU i y.property
    rw [heq]
    refine IsOpen.inter ?_ ?_
    · let O : Set (closedBall (0 : Fin l → ℝ) 1) := { y | 1 / 2 < ‖y.val‖ }
      have hO : IsOpen O := isOpen_lt continuous_const continuous_subtypeVal.norm
      let g₁ : O → closedBall (0 : Fin l → ℝ) 1 := fun y ↦
        ⟨‖y.val.val‖⁻¹ • y.val.val, by
          have hpos : (0 : ℝ) < ‖y.val.val‖ := lt_trans (by norm_num) y.property
          rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']⟩
      have hg₁ : Continuous g₁ := by
        refine Continuous.subtype_mk ?_ _
        exact ((continuous_subtypeVal.comp continuous_subtypeVal).norm.inv₀
          (fun y : O ↦ (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) y.property).ne')).smul
          (continuous_subtypeVal.comp continuous_subtypeVal)
      let g : O → ↥(skeletonLT C (l : ℕ∞) : Set X) := fun y ↦
        ⟨map (C := C) l i (g₁ y).val, by
          have hpos : (0 : ℝ) < ‖y.val.val‖ := lt_trans (by norm_num) y.property
          have hsph : (g₁ y).val ∈ sphere (0 : Fin l → ℝ) 1 := by
            rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
          exact cellFrontier_subset_skeletonLT l i ⟨(g₁ y).val, hsph, rfl⟩⟩
      have hg : Continuous g := ((TauCeti.continuous_map_closedBall i).comp hg₁).subtype_mk _
      have hpre :
          { y : closedBall (0 : Fin l → ℝ) 1 |
            1 / 2 < ‖y.val‖ ∧ map (C := C) l i (‖y.val‖⁻¹ • y.val) ∈ S } =
            Subtype.val '' (g ⁻¹' (((↑) : ↥(skeletonLT C (l : ℕ∞) : Set X) → X) ⁻¹' S)) := by
        ext y
        simp only [mem_ofPred_eq, mem_image, mem_preimage]
        constructor
        · rintro ⟨hyO, hyS⟩
          exact ⟨⟨y, hyO⟩, hyS, rfl⟩
        · rintro ⟨⟨y', hyO⟩, hyS, rfl⟩
          exact ⟨hyO, hyS⟩
      rw [hpre]
      exact hO.isOpenEmbedding_subtypeVal.isOpenMap _ (hS_open.preimage hg)
    · let f : closedBall (0 : Fin l → ℝ) 1 → C :=
        fun y ↦ ⟨map (C := C) l i y.val, closedCell_subset_complex l i ⟨y.val, y.property, rfl⟩⟩
      have hf : Continuous f := (TauCeti.continuous_map_closedBall i).subtype_mk _
      exact hU_open.preimage hf

private lemma isOpen_preimage_skeletonLT_extendFrom {U : Set X} {k : ℕ} {S₀ : Set X}
    (hS₀_sub : S₀ ⊆ skeletonLT C (k : ℕ∞))
    (hS₀_open : IsOpen (((↑) : ↥(skeletonLT C (k : ℕ∞) : Set X) → X) ⁻¹' S₀))
    (hSU : S₀ ⊆ U) (hU_open : IsOpen (((↑) : C → X) ⁻¹' U)) (d : ℕ) :
    IsOpen
      (((↑) : ↥(skeletonLT C ((k + d : ℕ) : ℕ∞) : Set X) → X) ⁻¹'
        extendFrom (C := C) U k S₀ d) := by
  induction d with
  | zero => simpa only [Nat.add_zero, extendFrom] using hS₀_open
  | succ d ih =>
    have hstep := isOpen_preimage_skeletonLT_extendStep (extendFrom_subset_skeletonLT hS₀_sub d) ih
      (extendFrom_subset hSU d) hU_open
    have hadd : k + d + 1 = k + (d + 1) := Nat.add_assoc k d 1
    exact hadd ▸ hstep

private lemma isOpen_preimage_complex_extendLimit {U : Set X} {k : ℕ} {S₀ : Set X}
    (hS₀_sub : S₀ ⊆ skeletonLT C (k : ℕ∞))
    (hS₀_open : IsOpen (((↑) : ↥(skeletonLT C (k : ℕ∞) : Set X) → X) ⁻¹' S₀))
    (hSU : S₀ ⊆ U) (hU_open : IsOpen (((↑) : C → X) ⁻¹' U)) :
    IsOpen (((↑) : C → X) ⁻¹' extendLimit (C := C) U k S₀) := by
  refine isOpen_preimage_complex_of_forall fun l i ↦ ?_
  have hopen := forall_isOpen_preimage_map_of_isOpen_skeletonLT
    (isOpen_preimage_skeletonLT_extendFrom hS₀_sub hS₀_open hSU hU_open (l + 1))
    l (by omega) i
  have heq :
      { y : closedBall (0 : Fin l → ℝ) 1 |
        map (C := C) l i y.val ∈ extendLimit (C := C) U k S₀ } =
        { y : closedBall (0 : Fin l → ℝ) 1 |
          map (C := C) l i y.val ∈ extendFrom (C := C) U k S₀ (l + 1) } := by
    ext y
    have hsk : map (C := C) l i y.val ∈ (skeletonLT C ((k + (l + 1) : ℕ) : ℕ∞) : Set X) :=
      (closedCell_subset_skeletonLT l i).trans
        (skeletonLT_mono (by exact_mod_cast (by omega : l + 1 ≤
            k + (l + 1)))) ⟨y.val, y.property, rfl⟩
    constructor
    · intro hy
      exact (extendLimit_inter_skeletonLT hS₀_sub (l + 1)).subset ⟨hy, hsk⟩
    · exact fun hy ↦ mem_iUnion.mpr ⟨l + 1, hy⟩
  rw [heq]
  exact hopen

private lemma locallyFinite_extendFrom {ι : Type u} {W U : ι → Set X} {k : ℕ}
    (hW_sub : ∀ b, W b ⊆ skeletonLT C (k : ℕ∞))
    (hW_open : ∀ b, IsOpen (((↑) : ↥(skeletonLT C (k : ℕ∞) : Set X) → X) ⁻¹' W b))
    (hWU : ∀ b, W b ⊆ U b)
    (hU_open : ∀ b, IsOpen (((↑) : C → X) ⁻¹' U b))
    (hW_lf :
      LocallyFinite fun b ↦ ((↑) : ↥(skeletonLT C (k : ℕ∞) : Set X) → X) ⁻¹' W b) :
    ∀ d : ℕ,
      LocallyFinite fun b ↦
        ((↑) : ↥(skeletonLT C ((k + d : ℕ) : ℕ∞) : Set X) → X) ⁻¹'
          extendFrom (C := C) (U b) k (W b) d
  | 0 => by simpa only [Nat.add_zero, extendFrom] using hW_lf
  | d + 1 => by
    have ih := locallyFinite_extendFrom hW_sub hW_open hWU hU_open hW_lf d
    intro x
    obtain hx | ⟨j, y, hy, hxy⟩ :=
      (TauCeti.mem_skeletonLT_succ_iff (C := C) (n := k + d)).mp x.property
    · obtain ⟨Nsub, hNsub_nhds, hNsub_fin⟩ := ih ⟨x.val, hx⟩
      obtain ⟨Nopen, hNopen_sub, hNopen_isOpen, hxN⟩ := mem_nhds_iff.mp hNsub_nhds
      let N : Set X := ((↑) : ↥(skeletonLT C ((k + d : ℕ) : ℕ∞) : Set X) → X) '' Nopen
      have hN_sub : N ⊆ skeletonLT C ((k + d : ℕ) : ℕ∞) := Subtype.coe_image_subset _ _
      have hN_pre :
          ((↑) : ↥(skeletonLT C ((k + d : ℕ) : ℕ∞) : Set X) → X) ⁻¹' N = Nopen :=
        Subtype.val_injective.preimage_image Nopen
      have hN_open : IsOpen (((↑) : ↥(skeletonLT C ((k + d : ℕ) : ℕ∞) : Set X) → X) ⁻¹' N) := by
        rwa [hN_pre]
      let N' : Set X := extendStep (C := C) C (k + d) N
      have hN'_open :
          IsOpen (((↑) : ↥(skeletonLT C ((k + d + 1 : ℕ) : ℕ∞) : Set X) → X) ⁻¹' N') := by
        simpa only [Nat.add_assoc] using
          isOpen_preimage_skeletonLT_extendStep hN_sub hN_open
            (hN_sub.trans (skeletonLT C _).subset_complex) (by simp)
      have hxN' : x ∈ ((↑) : ↥(skeletonLT C ((k + d + 1 : ℕ) : ℕ∞) : Set X) → X) ⁻¹' N' :=
        Or.inl ⟨⟨x.val, hx⟩, hxN, rfl⟩
      refine ⟨((↑) : ↥(skeletonLT C ((k + d + 1 : ℕ) : ℕ∞) : Set X) → X) ⁻¹' N',
        hN'_open.mem_nhds hxN', hNsub_fin.subset fun b ⟨z, hzW, hzN'⟩ ↦ ?_⟩
      have hne :
          (N' ∩ extendStep (C := C) (U b) (k + d)
            (extendFrom (C := C) (U b) k (W b) d)).Nonempty :=
        ⟨z.val, hzN', hzW⟩
      obtain ⟨w, hwN, hwW⟩ := extendStep_inter_nonempty_imp hN_sub
        (extendFrom_subset_skeletonLT (hW_sub b) d) hne
      obtain ⟨w', hw'N, rfl⟩ := hwN
      exact ⟨w', hwW, hNopen_sub hw'N⟩
    · let O : Set X := openCell (C := C) (k + d) j
      have hO_eq : O = map (C := C) (k + d) j '' ball 0 1 := rfl
      have hO_open :
          IsOpen (((↑) : ↥(skeletonLT C ((k + d + 1 : ℕ) : ℕ∞) : Set X) → X) ⁻¹' O) := by
        rw [hO_eq]
        exact isOpen_preimage_skeletonLT_map_ball j le_rfl
      have hxO : x ∈ ((↑) : ↥(skeletonLT C ((k + d + 1 : ℕ) : ℕ∞) : Set X) → X) ⁻¹' O := by
        rw [mem_preimage, ← hxy]
        exact ⟨y, mem_ball_zero_iff.mpr hy, rfl⟩
      let K : Set ↥(skeletonLT C ((k + d : ℕ) : ℕ∞) : Set X) :=
        ((↑) : ↥(skeletonLT C ((k + d : ℕ) : ℕ∞) : Set X) → X) ⁻¹'
          cellFrontier (C := C) (k + d) j
      have hK_cpt : IsCompact K := by
        rw [IsInducing.subtypeVal.isCompact_iff, image_preimage_eq_inter_range, Subtype.range_coe,
          inter_eq_self_of_subset_left (cellFrontier_subset_skeletonLT (k + d) j)]
        exact isCompact_cellFrontier
      have hfin := ih.finite_nonempty_inter_compact hK_cpt
      refine ⟨((↑) : ↥(skeletonLT C ((k + d + 1 : ℕ) : ℕ∞) : Set X) → X) ⁻¹' O,
        hO_open.mem_nhds hxO, hfin.subset fun b ⟨z, hzW, hzO⟩ ↦ ?_⟩
      rcases hzW with hz_old | ⟨hz_col, -⟩
      · exfalso
        exact (disjoint_skeletonLT_openCell (C := C) le_rfl).notMem_of_mem_left
          (extendFrom_subset_skeletonLT (hW_sub b) d hz_old) hzO
      · obtain ⟨j', w, ⟨hw_ball, hw_half, hw_W⟩, hw_eq⟩ := mem_iUnion.mp hz_col
        have hj : j' = j := by
          by_contra hne_j
          have hne_sig : (⟨k + d, j'⟩ : Σ m, cell C m) ≠ ⟨k + d, j⟩ := fun h ↦
            hne_j (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
          exact (disjoint_openCell_of_ne hne_sig).notMem_of_mem_left
            ⟨w, hw_ball, hw_eq⟩ hzO
        subst hj
        have hpos : 0 < ‖w‖ := by linarith
        have hsph : ‖w‖⁻¹ • w ∈ sphere (0 : Fin (k + d) → ℝ) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
        have hfr : map (C := C) (k + d) j' (‖w‖⁻¹ • w) ∈ cellFrontier (C := C) (k + d) j' :=
          ⟨‖w‖⁻¹ • w, hsph, rfl⟩
        exact ⟨⟨_, cellFrontier_subset_skeletonLT (k + d) j' hfr⟩, hw_W, hfr⟩

private lemma locallyFinite_extendLimit {ι : Type u} {W U : ι → Set X} {k : ℕ}
    (hW_sub : ∀ b, W b ⊆ skeletonLT C (k : ℕ∞))
    (hW_open : ∀ b, IsOpen (((↑) : ↥(skeletonLT C (k : ℕ∞) : Set X) → X) ⁻¹' W b))
    (hWU : ∀ b, W b ⊆ U b)
    (hU_open : ∀ b, IsOpen (((↑) : C → X) ⁻¹' U b))
    (hW_lf :
      LocallyFinite fun b ↦ ((↑) : ↥(skeletonLT C (k : ℕ∞) : Set X) → X) ⁻¹' W b) :
    LocallyFinite fun b ↦ ((↑) : C → X) ⁻¹' extendLimit (C := C) (U b) k (W b) := by
  intro x
  obtain ⟨d, hxd⟩ := TauCeti.exists_mem_skeletonLT_add k x.property
  have hlf_d := locallyFinite_extendFrom hW_sub hW_open hWU hU_open hW_lf d
  obtain ⟨Nsub, hNsub_nhds, hNsub_fin⟩ := hlf_d ⟨x.val, hxd⟩
  obtain ⟨Nopen, hNopen_sub, hNopen_isOpen, hxN⟩ := mem_nhds_iff.mp hNsub_nhds
  let N₀ : Set X := ((↑) : ↥(skeletonLT C ((k + d : ℕ) : ℕ∞) : Set X) → X) '' Nopen
  have hN₀_sub : N₀ ⊆ skeletonLT C ((k + d : ℕ) : ℕ∞) := Subtype.coe_image_subset _ _
  have hN₀_pre :
      ((↑) : ↥(skeletonLT C ((k + d : ℕ) : ℕ∞) : Set X) → X) ⁻¹' N₀ = Nopen :=
    Subtype.val_injective.preimage_image Nopen
  have hN₀_open : IsOpen (((↑) : ↥(skeletonLT C ((k + d : ℕ) : ℕ∞) : Set X) → X) ⁻¹' N₀) := by
    rwa [hN₀_pre]
  let N_inf : Set X := extendLimit (C := C) C (k + d) N₀
  have hN_inf_open : IsOpen (((↑) : C → X) ⁻¹' N_inf) :=
    isOpen_preimage_complex_extendLimit hN₀_sub hN₀_open
      (hN₀_sub.trans (skeletonLT C _).subset_complex) (by simp)
  have hxN_inf : x ∈ ((↑) : C → X) ⁻¹' N_inf :=
    subset_extendLimit ⟨⟨x.val, hxd⟩, hxN, rfl⟩
  refine ⟨((↑) : C → X) ⁻¹' N_inf, hN_inf_open.mem_nhds hxN_inf,
    hNsub_fin.subset fun b ⟨y, hyW, hyN⟩ ↦ ?_⟩
  obtain ⟨t, hyt⟩ := mem_iUnion.mp hyN
  have hys : y.val ∈ extendFrom (C := C) (U b) k (W b) (d + t) := by
    have hsk : y.val ∈ (skeletonLT C ((k + (d + t) : ℕ) : ℕ∞) : Set X) := by
      simpa only [Nat.add_assoc] using extendFrom_subset_skeletonLT hN₀_sub t hyt
    exact (extendLimit_inter_skeletonLT (hW_sub b) (d + t)).subset ⟨hyW, hsk⟩
  obtain ⟨w, hwN₀, hwW⟩ :=
    extendFrom_inter_nonempty_imp (hW_sub b) hN₀_sub t ⟨y.val, hyt, hys⟩
  obtain ⟨w', hw'N, rfl⟩ := hwN₀
  exact ⟨w', hwW, hNopen_sub hw'N⟩

end CollarExtension

/-- **Miyazaki's theorem**: every classical CW complex `C` in a Hausdorff ambient space `X` is
paracompact (without countability or local finiteness assumptions). -/
theorem paracompactSpace_of_cwComplex {X : Type u} [TopologicalSpace X] [T2Space X]
    (C : Set X) [CWComplex C] : ParacompactSpace C := by
  classical
  have : T4Space C := {}
  refine paracompactSpace_iff_sigmaLocallyFinite_open_refinement.mpr fun α U hUo hUcov ↦ ?_
  let ρ₀ (r : ℕ) : ℝ := 1 - 1 / ((r : ℝ) + 2)
  let ρ₁ (r : ℕ) : ℝ := 1 - 1 / ((r : ℝ) + 3)
  have hρ₀_lt (r : ℕ) : ρ₀ r < ρ₁ r := by
    dsimp only [ρ₀, ρ₁]
    have hpos : (0 : ℝ) < (r : ℝ) + 2 := by positivity
    linarith [one_div_lt_one_div_of_lt hpos (by linarith : (r : ℝ) + 2 < (r : ℝ) + 3)]
  have hρ₁_lt (r : ℕ) : ρ₁ r < 1 := by
    dsimp only [ρ₁]
    have hpos : (0 : ℝ) < 1 / ((r : ℝ) + 3) := by positivity
    linarith
  let K (n r : ℕ) (j : cell C n) : Set C :=
    ((↑) : C → X) ⁻¹' (map (C := C) n j '' closedBall 0 (ρ₀ r))
  have hK_cpt (n r : ℕ) (j : cell C n) : IsCompact (K n r j) := by
    rw [IsInducing.subtypeVal.isCompact_iff, image_preimage_eq_inter_range, Subtype.range_coe,
      inter_eq_self_of_subset_left]
    · refine (isCompact_closedBall 0 (ρ₀ r)).image_of_continuousOn ?_
      exact (continuousOn n j).mono (closedBall_subset_closedBall (hρ₀_lt r).le |>.trans
        (closedBall_subset_closedBall (hρ₁_lt r).le))
    · refine (image_mono (closedBall_subset_closedBall (hρ₀_lt r).le |>.trans
        (closedBall_subset_closedBall (hρ₁_lt r).le))).trans ?_
      exact closedCell_subset_complex n j
  have hex_fin (n r : ℕ) (j : cell C n) :
      ∃ F : Finset α, K n r j ⊆ ⋃ a ∈ F, U a :=
    (hK_cpt n r j).elim_finite_subcover U hUo fun x _ ↦ hUcov ▸ mem_univ x
  choose F hF_cov using hex_fin
  let β : Type u := Σ (n : ℕ) (r : ℕ) (j : cell C n), { a : α // a ∈ F n r j }
  let U_X (a : α) : Set X := ((↑) : C → X) '' U a
  let W₀ (n r : ℕ) (p : Σ j : cell C n, { a : α // a ∈ F n r j }) : Set X :=
    (map (C := C) n p.1 '' ball 0 (ρ₁ r)) ∩ U_X p.2.val
  have hW₀_sub (n r : ℕ) (p : Σ j : cell C n, { a : α // a ∈ F n r j }) :
      W₀ n r p ⊆ skeletonLT C ((n + 1 : ℕ) : ℕ∞) := by
    refine inter_subset_left.trans ((image_mono (ball_subset_ball (hρ₁_lt r).le)).trans ?_)
    rw [Nat.cast_succ]
    exact openCell_subset_skeletonLT n p.1
  have hW₀_open (n r : ℕ) (p : Σ j : cell C n, { a : α // a ∈ F n r j }) :
      IsOpen (((↑) : ↥(skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) → X) ⁻¹' W₀ n r p) := by
    have h1 := isOpen_preimage_skeletonLT_map_ball (C := C) p.1 (hρ₁_lt r).le
    have h2 :
        IsOpen (((↑) : ↥(skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) → X) ⁻¹' U_X p.2.val) := by
      let incl : ↥(skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) → C :=
        fun x ↦ ⟨x.val, (skeletonLT C _).subset_complex x.property⟩
      have hpre :
          ((↑) : ↥(skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) → X) ⁻¹' U_X p.2.val =
            incl ⁻¹' U p.2.val := by
        ext x
        simp only [mem_preimage, mem_image, U_X, incl]
        exact ⟨fun ⟨y, hyU, hyx⟩ ↦ by
          have hxy : (⟨x.val, (skeletonLT C _).subset_complex x.property⟩ : C) = y :=
              Subtype.ext hyx.symm
          rwa [hxy],
          fun hxU ↦ ⟨⟨x.val, (skeletonLT C _).subset_complex x.property⟩, hxU, rfl⟩⟩
      rw [hpre]
      exact (hUo p.2.val).preimage (continuous_subtypeVal.subtype_mk _)
    simpa only [W₀, preimage_inter] using h1.inter h2
  have hW₀_lf (n r : ℕ) :
      LocallyFinite
        fun p : Σ j : cell C n, { a : α // a ∈ F n r j } ↦
          ((↑) : ↥(skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) → X) ⁻¹' W₀ n r p := by
    intro x
    obtain hx | ⟨j₀, y, hy, hxy⟩ :=
      (TauCeti.mem_skeletonLT_succ_iff (C := C) (n := n)).mp x.property
    · let K_union : Set X := ⋃ j : cell C n, map (C := C) n j '' closedBall 0 (ρ₁ r)
      have hK_union_sub : K_union ⊆ C := iUnion_subset fun j ↦
        (image_mono (closedBall_subset_closedBall (hρ₁_lt r).le)).trans
          (closedCell_subset_complex n j)
      have hK_union_cl : IsClosed K_union := by
        refine isClosed_of_disjoint_openCell_or_isClosed_inter_closedCell hK_union_sub
          fun m _ i ↦ ?_
        by_cases hmn : m = n
        · subst hmn
          right
          have heq :
              K_union ∩ closedCell (C := C) m i = map (C := C) m i '' closedBall 0 (ρ₁ r) := by
            ext z
            constructor
            · rintro ⟨hzK, hzi⟩
              obtain ⟨j, hz⟩ := mem_iUnion.mp hzK
              have hj : j = i := by
                by_contra hne
                have hop : z ∈ openCell (C := C) m j :=
                  image_mono (closedBall_subset_ball (hρ₁_lt r)) hz
                have hne_sig : (⟨m, j⟩ : Σ l, cell C l) ≠ ⟨m, i⟩ := fun h ↦
                  hne (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
                rcases hzi with ⟨w, hw, rfl⟩
                rcases (mem_closedBall_zero_iff.mp hw).lt_or_eq with hw_lt | hw_eq
                · exact (disjoint_openCell_of_ne hne_sig).notMem_of_mem_left hop
                    ⟨w, mem_ball_zero_iff.mpr hw_lt, rfl⟩
                · exact (disjoint_skeletonLT_openCell (C := C) le_rfl).notMem_of_mem_left
                    (cellFrontier_subset_skeletonLT m i
                      ⟨w, mem_sphere_zero_iff_norm.mpr hw_eq, rfl⟩) hop
              exact hj ▸ hz
            · intro hz
              exact ⟨mem_iUnion.mpr ⟨i, hz⟩,
                image_mono (closedBall_subset_closedBall (hρ₁_lt r).le) hz⟩
          rw [heq]
          exact ((isCompact_closedBall 0 (ρ₁ r)).image_of_continuousOn
            ((continuousOn m i).mono (closedBall_subset_closedBall (hρ₁_lt r).le))).isClosed
        · left
          refine disjoint_left.mpr fun z hzK hzi ↦ ?_
          obtain ⟨j, hz⟩ := mem_iUnion.mp hzK
          have hop : z ∈ openCell (C := C) n j :=
            image_mono (closedBall_subset_ball (hρ₁_lt r)) hz
          have hne_sig : (⟨n, j⟩ : Σ l, cell C l) ≠ ⟨m, i⟩ := fun h ↦
            hmn (Sigma.mk.inj_iff.mp h).1.symm
          exact (disjoint_openCell_of_ne hne_sig).notMem_of_mem_left hop hzi
      have hx_not_K :
          x ∉ ((↑) : ↥(skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) → X) ⁻¹' K_union := by
        intro hxK
        obtain ⟨j, hj⟩ := mem_iUnion.mp hxK
        have hop : x.val ∈ openCell (C := C) n j :=
          image_mono (closedBall_subset_ball (hρ₁_lt r)) hj
        exact (disjoint_skeletonLT_openCell (C := C) le_rfl).notMem_of_mem_left hx hop
      refine ⟨(((↑) : ↥(skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) → X) ⁻¹' K_union)ᶜ,
        (hK_union_cl.preimage continuous_subtypeVal).isOpen_compl.mem_nhds hx_not_K, ?_⟩
      have hemp :
          { p : Σ j : cell C n, { a : α // a ∈ F n r j } |
            ((((↑) : ↥(skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) → X) ⁻¹' W₀ n r p) ∩
              (((↑) : ↥(skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) → X) ⁻¹'
                K_union)ᶜ).Nonempty } = ∅ := by
        ext p
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_nonempty_iff_eq_empty,
          eq_empty_iff_forall_notMem, mem_inter_iff, mem_compl_iff, mem_preimage]
        rintro z ⟨hzW, hzK⟩
        exact hzK (mem_iUnion.mpr ⟨p.1, image_mono ball_subset_closedBall hzW.1⟩)
      rw [hemp]
      exact finite_empty
    · let O : Set X := openCell (C := C) n j₀
      have hO_open :
          IsOpen (((↑) : ↥(skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) → X) ⁻¹' O) :=
        isOpen_preimage_skeletonLT_map_ball j₀ le_rfl
      have hxO :
          x ∈ ((↑) : ↥(skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) → X) ⁻¹' O := by
        rw [mem_preimage, ← hxy]
        exact ⟨y, mem_ball_zero_iff.mpr hy, rfl⟩
      let Sfin : Set (Σ j : cell C n, { a : α // a ∈ F n r j }) :=
        range fun a : { a : α // a ∈ F n r j₀ } ↦ ⟨j₀, a⟩
      have hSfin_fin : Sfin.Finite := finite_range _
      refine ⟨((↑) : ↥(skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) → X) ⁻¹' O,
        hO_open.mem_nhds hxO, hSfin_fin.subset fun p ⟨z, hzW, hzO⟩ ↦ ?_⟩
      have hp1 : p.1 = j₀ := by
        by_contra hne
        have hne_sig : (⟨n, p.1⟩ : Σ l, cell C l) ≠ ⟨n, j₀⟩ := fun h ↦
          hne (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
        have hop_p : z.val ∈ openCell (C := C) n p.1 :=
          image_mono (ball_subset_ball (hρ₁_lt r).le) hzW.1
        exact (disjoint_openCell_of_ne hne_sig).notMem_of_mem_left hop_p hzO
      rcases p with ⟨j, a⟩
      dsimp only at hp1
      subst hp1
      exact ⟨a, rfl⟩
  let V (b : β) : Set C :=
    ((↑) : C → X) ⁻¹'
      extendLimit (C := C) (U_X b.2.2.2.val) (b.1 + 1) (W₀ b.1 b.2.1 ⟨b.2.2.1, b.2.2.2⟩)
  refine ⟨β, V, fun b ↦ ?_, ?_, ?_, fun b ↦ ?_⟩
  · refine isOpen_preimage_complex_extendLimit (hW₀_sub b.1 b.2.1 ⟨b.2.2.1, b.2.2.2⟩)
      (hW₀_open b.1 b.2.1 ⟨b.2.2.1, b.2.2.2⟩) inter_subset_right ?_
    have hpre : ((↑) : C → X) ⁻¹' U_X b.2.2.2.val = U b.2.2.2.val :=
      Subtype.val_injective.preimage_image _
    rw [hpre]
    exact hUo _
  · refine iUnion_eq_univ_iff.mpr fun x ↦ ?_
    have hxC : x.val ∈ ⋃ (n : ℕ) (j : cell C n), openCell (C := C) n j := by
      rw [CWComplex.iUnion_openCell_eq_complex]
      exact x.property
    obtain ⟨n, j, y, hy, hyx⟩ := mem_iUnion₂.mp hxC
    have hy_norm : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
    obtain ⟨r, hr⟩ := exists_nat_one_div_lt (sub_pos.mpr hy_norm)
    have hr_le : ‖y‖ ≤ ρ₀ r := by
      dsimp only [ρ₀]
      have : 1 / ((r : ℝ) + 2) < 1 / ((r : ℝ) + 1) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      linarith
    have hxK : x ∈ K n r j := ⟨y, mem_closedBall_zero_iff.mpr hr_le, hyx⟩
    obtain ⟨a, haF, hxU⟩ := mem_iUnion₂.mp (hF_cov n r j hxK)
    refine ⟨⟨n, r, j, a, haF⟩, subset_extendLimit ?_⟩
    refine ⟨⟨y, mem_ball_zero_iff.mpr (hr_le.trans_lt (hρ₀_lt r)), hyx⟩, ⟨x, hxU, rfl⟩⟩
  · refine isSigmaLocallyFinite_iff.mpr ?_
    let S (m : ℕ) : Set β := { b : β | b.1 = (Nat.unpair m).1 ∧ b.2.1 = (Nat.unpair m).2 }
    refine ⟨S, iUnion_eq_univ_iff.mpr fun b ↦ ?_, fun m ↦ ?_⟩
    · refine ⟨Nat.pair b.1 b.2.1, ?_⟩
      simp [S, Nat.unpair_pair]
    · let n := (Nat.unpair m).1
      let r := (Nat.unpair m).2
      let e : S m → Σ j : cell C n, { a : α // a ∈ F n r j } := fun
        | ⟨⟨n', r', j, a⟩, hn, hr⟩ => by
          dsimp only at hn hr
          subst hn hr
          exact ⟨j, a⟩
      have he_inj : Injective e := by
        rintro ⟨⟨n₁, r₁, j₁, a₁⟩, hn₁, hr₁⟩ ⟨⟨n₂, r₂, j₂, a₂⟩, hn₂, hr₂⟩ h
        dsimp only at hn₁ hr₁ hn₂ hr₂
        subst hn₁ hr₁ hn₂ hr₂
        obtain rfl : j₁ = j₂ := (Sigma.mk.inj_iff.mp h).1
        obtain rfl : a₁ = a₂ := eq_of_heq (Sigma.mk.inj_iff.mp h).2
        rfl
      have hlf_m :
          LocallyFinite
            fun p : Σ j : cell C n, { a : α // a ∈ F n r j } ↦
              ((↑) : C → X) ⁻¹' extendLimit (C := C) (U_X p.2.val) (n + 1) (W₀ n r p) := by
        refine locallyFinite_extendLimit (hW₀_sub n r) (hW₀_open n r) (fun p ↦ inter_subset_right)
          (fun p ↦ ?_) (hW₀_lf n r)
        have hpre : ((↑) : C → X) ⁻¹' U_X p.2.val = U p.2.val :=
          Subtype.val_injective.preimage_image _
        rw [hpre]
        exact hUo _
      have heq :
          (fun b : S m ↦ V b.val) =
            (fun p : Σ j : cell C n, { a : α // a ∈ F n r j } ↦
              ((↑) : C → X) ⁻¹' extendLimit (C := C) (U_X p.2.val) (n + 1) (W₀ n r p)) ∘ e := by
        funext ⟨⟨n', r', j, a⟩, hn, hr⟩
        dsimp only at hn hr
        subst hn hr
        rfl
      rw [heq]
      exact hlf_m.comp_injective he_inj
  · refine ⟨b.2.2.2.val, ?_⟩
    intro x hx
    have hsub :
        extendLimit (C := C) (U_X b.2.2.2.val) (b.1 + 1) (W₀ b.1 b.2.1 ⟨b.2.2.1, b.2.2.2⟩) ⊆
          U_X b.2.2.2.val :=
      extendLimit_subset inter_subset_right
    have hx' : x.val ∈ U_X b.2.2.2.val := hsub hx
    obtain ⟨y, hyU, hyx⟩ := hx'
    exact Subtype.ext hyx ▸ hyU

/-- Every Hausdorff space carrying a classical CW structure on `Set.univ` is paracompact. -/
theorem paracompactSpace_univ {X : Type u} [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] : ParacompactSpace X :=
  (Homeomorph.Set.univ X).paracompactSpace_iff.mp
    (paracompactSpace_of_cwComplex (Set.univ : Set X))

end Topology.CWComplex
