module

public import PaperLib.Combinatorics.StructuralDecomposition.ProductStructure.DiskOperations

import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Disk Path-Splitting (`Disk.splitAlongPath`)

This module proves the algebraic Jordan path-splitting theorem for combinatorial disks
(`PaperLib.ProductStructure.Disk`) inside a `2`-connected triangulated `SimpleGraph.PlanarMap`:

* `Disk.faces_eq_singleton_of_all_bdy`: if all darts of a face `f ∈ D.faces` lie on `bdyDarts`,
  then `D.faces = {f}` and `intVerts M D.faces = ∅`.
* `IsSplitPath`: a nonempty interior dart path `P` joining two distinct boundary vertices through
  pairwise distinct strictly interior vertices (including the `1`-dart interior chord case).
* `Disk.splitAlongPath`: cutting a `Disk` along any `IsSplitPath D P` partitions `D.faces` into two
  nonempty disjoint smaller `Disk`s `D₁, D₂` with exact boundary-dart and boundary-vertex
  characterizations:
  - `bdyDarts M D₁.faces` consists of one complementary boundary arc of `D` together with the
    forward darts of `P`,
  - `bdyDarts M D₂.faces` consists of the other boundary arc of `D` together with the reverse darts
    `P.map Dart.symm`.

## References

* Sergey Pupyrev, *A Gap in the 42-Queue Layout Algorithm for Planar Graphs*, arXiv:2608.05508
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ProductStructure

open Equiv Equiv.Perm SimpleGraph

universe u

local instance instFiniteDartSplit {V : Type u} [Finite V] {T : SimpleGraph V} : Finite T.Dart :=
  Finite.of_injective (fun d : T.Dart ↦ d.toProd) (fun _ _ h ↦ Dart.ext _ _ h)

/-! ### 1. Single-Face Disk Criterion -/

section SingleFace

variable {V : Type u} [Finite V] {T : SimpleGraph V}

/-- If every dart of a face `f ∈ D.faces` is a boundary dart of `D`, then `D.faces = {f}`. -/
theorem Disk.faces_eq_singleton_of_all_bdy {M : PlanarMap T} (D : Disk M) {f : Face M}
    (hf : f ∈ D.faces) (hbdy : ∀ d : T.Dart, faceOf M d = f → d ∈ bdyDarts M D.faces) :
    D.faces = {f} := by
  classical
  let G := Subgroup.closure ({faceOn M D.faces, intSwap M D.faces} : Set (Perm (DartIn M D.faces)))
  have hinv : ∀ g ∈ G, ∀ a : DartIn M D.faces, faceOf M a.val = f → faceOf M (g a).val = f := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem s hs =>
      rcases hs with rfl | rfl
      · intro a ha; rw [faceOn_apply_val, faceOf_facePerm, ha]
      · intro a ha
        have hab : a.val ∈ bdyDarts M D.faces := hbdy a.val ha
        rw [intSwap_apply_of_bdy M D.faces a ((mem_bdyDarts_iff M D.faces a.val).mp hab).2]
        exact ha
    | one => intro a ha; exact ha
    | mul g₁ g₂ _ _ ih₁ ih₂ => intro a ha; exact ih₁ _ (ih₂ _ ha)
    | inv g₁ hg₁ ih₁ =>
      intro a ha
      -- Since `g₁` preserves `{a | faceOf a = f}` and `DartIn M D.faces` is finite,
      -- `g₁⁻¹` does too.
      let S : Finset (DartIn M D.faces) := Finset.univ.filter fun x ↦ faceOf M x.val = f
      have hss : S.image g₁ ⊆ S := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ih₁ x hx
      have hcard : S.card = (S.image g₁).card :=
        (Finset.card_image_of_injective S g₁.injective).symm
      have heq := Finset.eq_of_subset_of_card_le hss (le_of_eq hcard)
      have haS : a ∈ S.image g₁ := heq.symm ▸ (by simp [S, ha])
      obtain ⟨b, hbS, hgb⟩ := Finset.mem_image.mp haS
      have hba : g₁⁻¹ a = b := by rw [← hgb]; simp
      rw [hba]
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hbS
      exact hbS
  obtain ⟨d₀, hd₀⟩ := Quotient.exists_rep f
  have hd₀_face : faceOf M d₀ = f := hd₀
  let a₀ : DartIn M D.faces := ⟨d₀, hd₀_face.symm ▸ hf⟩
  have hsub : Subsingleton (MulAction.orbitRel.Quotient G (DartIn M D.faces)) :=
    Nat.card_eq_one_iff_unique.mp D.dual_connected |>.1
  ext g
  simp only [Finset.mem_singleton]
  constructor
  · intro hg
    obtain ⟨dg, hdg⟩ := Quotient.exists_rep g
    have hdg_face : faceOf M dg = g := hdg
    let ag : DartIn M D.faces := ⟨dg, hdg_face.symm ▸ hg⟩
    have hq : (⟦ag⟧ : MulAction.orbitRel.Quotient G (DartIn M D.faces)) = ⟦a₀⟧ :=
      Subsingleton.elim _ _
    obtain ⟨⟨γ, hγ⟩, hγa⟩ := Quotient.exact hq
    have : faceOf M (γ a₀).val = f := hinv γ hγ a₀ hd₀_face
    have hEq : γ a₀ = ag := hγa
    rw [hEq] at this
    exact hdg_face.symm.trans this
  · rintro rfl; exact hf

/-- A single-face disk in a triangulated planar map has no strictly interior vertices. -/
theorem intVerts_eq_empty_of_faces_singleton {M : PlanarMap T} {f : Face M}
    (h2 : T.IsVertexConnected 2) :
    intVerts M ({f} : Finset (Face M)) = ∅ := by
  ext v
  simp only [Set.mem_empty_iff_false, iff_false, mem_intVerts_iff, mem_vertsOf_iff,
    mem_bdyVerts_iff, Finset.mem_singleton, not_and, not_not]
  rintro ⟨d, hdf, rfl⟩
  refine ⟨d, (mem_bdyDarts_iff M {f} d).mpr ⟨by simp [hdf], ?_⟩, rfl⟩
  simp only [Finset.mem_singleton]
  intro hsymm
  exact faceOf_symm_ne h2 d (hsymm.trans hdf.symm)

end SingleFace

/-! ### 2. Splitting Paths Across a `Disk` -/

section SplitPath

variable {V : Type u} [Finite V] {T : SimpleGraph V}

/-- A simple interior path `P` of darts splitting a disk `D` between two distinct boundary
vertices. When `P.length = 1`, `P = [e]` is an interior chord. -/
structure IsSplitPath {M : PlanarMap T} (D : Disk M) (P : List T.Dart) : Prop where
  ne_nil : P ≠ []
  mem_int : ∀ d ∈ P, d ∈ intDarts M D.faces
  chain : ∀ (i : ℕ) (hi : i + 1 < P.length), P[i].snd = P[i + 1].fst
  start_bdy : (P[0]'(List.length_pos_of_ne_nil ne_nil)).fst ∈ bdyVerts M D.faces
  end_bdy : (P[P.length - 1]'(by have := List.length_pos_of_ne_nil ne_nil; omega)).snd ∈
    bdyVerts M D.faces
  endpoints_ne :
    (P[0]'(List.length_pos_of_ne_nil ne_nil)).fst ≠
      (P[P.length - 1]'(by have := List.length_pos_of_ne_nil ne_nil; omega)).snd
  internal_int : ∀ (i : ℕ), 0 < i → ∀ (hi' : i < P.length), P[i].fst ∈ intVerts M D.faces
  internal_nodup : (P.tail.map fun d ↦ d.fst).Nodup

/-- Vertex sequence `v 0, v 1, ..., v P.length` along a splitting path `P`. -/
def IsSplitPath.vert {M : PlanarMap T} {D : Disk M} {P : List T.Dart}
    (hP : IsSplitPath D P) (i : ℕ) (hi : i ≤ P.length) : V :=
  if h : i < P.length then P[i].fst
  else (P[P.length - 1]'(by have := List.length_pos_of_ne_nil hP.ne_nil; omega)).snd

@[simp]
theorem IsSplitPath.vert_eq_fst {M : PlanarMap T} {D : Disk M} {P : List T.Dart}
    (hP : IsSplitPath D P) {i : ℕ} (hi : i < P.length) :
    hP.vert i (le_of_lt hi) = P[i].fst := by
  simp [IsSplitPath.vert, hi]

theorem IsSplitPath.vert_succ_eq_snd {M : PlanarMap T} {D : Disk M} {P : List T.Dart}
    (hP : IsSplitPath D P) {i : ℕ} (hi : i < P.length) :
    hP.vert (i + 1) hi = P[i].snd := by
  by_cases hlt : i + 1 < P.length
  · simp [IsSplitPath.vert, hlt, hP.chain i hlt]
  · have heq : i = P.length - 1 := by omega
    subst heq
    have hnot : ¬ (P.length - 1 + 1 < P.length) := by omega
    simp only [IsSplitPath.vert, hnot, ↓reduceDIte]

/-- All `P.length + 1` vertices along a splitting path are pairwise distinct. -/
theorem IsSplitPath.vert_injective {M : PlanarMap T} {D : Disk M} {P : List T.Dart}
    (hP : IsSplitPath D P) {i j : ℕ} (hi : i ≤ P.length) (hj : j ≤ P.length)
    (heq : hP.vert i hi = hP.vert j hj) : i = j := by
  have hpos : 0 < P.length := List.length_pos_of_ne_nil hP.ne_nil
  have h0_bdy : hP.vert 0 (Nat.zero_le _) ∈ bdyVerts M D.faces := by
    rw [hP.vert_eq_fst hpos]; exact hP.start_bdy
  have hk_bdy : hP.vert P.length le_rfl ∈ bdyVerts M D.faces := by
    simp only [IsSplitPath.vert, lt_irrefl, ↓reduceDIte]; exact hP.end_bdy
  have hint_not_bdy : ∀ r (hr0 : 0 < r) (hrk : r < P.length),
      hP.vert r (le_of_lt hrk) ∉ bdyVerts M D.faces := fun r hr0 hrk ↦ by
    rw [hP.vert_eq_fst hrk]
    exact ((mem_intVerts_iff M D.faces _).mp (hP.internal_int r hr0 hrk)).2
  by_cases hi0 : i = 0
  · subst hi0
    by_cases hj0 : j = 0
    · exact hj0.symm
    · by_cases hjk : j = P.length
      · subst hjk
        have h0k : hP.vert 0 (Nat.zero_le _) ≠ hP.vert P.length le_rfl := by
          simp only [IsSplitPath.vert, hpos, ↓reduceDIte, lt_irrefl]
          exact hP.endpoints_ne
        exact absurd heq h0k
      · exact absurd (heq ▸ h0_bdy) (hint_not_bdy j (by omega) (by omega))
  · by_cases hik : i = P.length
    · subst hik
      by_cases hj0 : j = 0
      · subst hj0
        have h0k : hP.vert 0 (Nat.zero_le _) ≠ hP.vert P.length le_rfl := by
          simp only [IsSplitPath.vert, hpos, ↓reduceDIte, lt_irrefl]
          exact hP.endpoints_ne
        exact absurd heq.symm h0k
      · by_cases hjk : j = P.length
        · exact hjk.symm
        · exact absurd (heq ▸ hk_bdy) (hint_not_bdy j (by omega) (by omega))
    · by_cases hj0 : j = 0
      · subst hj0; exact absurd (heq.symm ▸ h0_bdy) (hint_not_bdy i (by omega) (by omega))
      · by_cases hjk : j = P.length
        · subst hjk; exact absurd (heq.symm ▸ hk_bdy) (hint_not_bdy i (by omega) (by omega))
        · have hi' : i < P.length := by omega
          have hj' : j < P.length := by omega
          rw [hP.vert_eq_fst hi', hP.vert_eq_fst hj'] at heq
          have hnod := List.nodup_iff_injective_getElem.mp hP.internal_nodup
          have hti : i - 1 < (P.tail.map fun d ↦ d.fst).length := by simp; omega
          have htj : j - 1 < (P.tail.map fun d ↦ d.fst).length := by simp; omega
          have hget : ∀ r (hr0 : 0 < r) (hrk : r < P.length),
              (P.tail.map fun d ↦ d.fst)[r - 1]'(by simp; omega) = P[r].fst := fun r hr0 hrk ↦ by
            rw [List.getElem_map, List.getElem_tail]
            have hr1 : r - 1 + 1 = r := by omega
            simp only [hr1]
          have hfin : (⟨i - 1, hti⟩ : Fin _) = ⟨j - 1, htj⟩ :=
            hnod ((hget i (by omega) hi').trans (heq.trans (hget j (by omega) hj').symm))
          have hval : i - 1 = j - 1 := congrArg Fin.val hfin
          omega

/-- Forward and reverse darts of a splitting path are pairwise distinct. -/
theorem IsSplitPath.dart_ne_symm {M : PlanarMap T} {D : Disk M} {P : List T.Dart}
    (hP : IsSplitPath D P) {i j : ℕ} (hi : i < P.length) (hj : j < P.length) :
    P[i] ≠ P[j].symm := by
  intro heq
  have h1 : P[i].fst = P[j].snd := congrArg (fun d : T.Dart ↦ d.fst) heq
  have h2 : P[i].snd = P[j].fst := congrArg (fun d : T.Dart ↦ d.snd) heq
  rw [← hP.vert_eq_fst hi, ← hP.vert_succ_eq_snd hj] at h1
  rw [← hP.vert_succ_eq_snd hi, ← hP.vert_eq_fst hj] at h2
  have eq1 := hP.vert_injective (le_of_lt hi) hj h1
  have eq2 := hP.vert_injective hi (le_of_lt hj) h2
  omega

/-- Distinct indices in a splitting path give distinct darts. -/
theorem IsSplitPath.dart_injective {M : PlanarMap T} {D : Disk M} {P : List T.Dart}
    (hP : IsSplitPath D P) {i j : ℕ} (hi : i < P.length) (hj : j < P.length)
    (heq : P[i] = P[j]) : i = j := by
  have h1 : P[i].fst = P[j].fst := congrArg (fun d : T.Dart ↦ d.fst) heq
  rw [← hP.vert_eq_fst hi, ← hP.vert_eq_fst hj] at h1
  exact hP.vert_injective (le_of_lt hi) (le_of_lt hj) h1

/-- Helper: lift `P[i]` to `DartIn M D.faces`. -/
def IsSplitPath.fwd {M : PlanarMap T} {D : Disk M} {P : List T.Dart}
    (hP : IsSplitPath D P) (i : ℕ) (hi : i < P.length) : DartIn M D.faces :=
  ⟨P[i], ((mem_intDarts_iff M D.faces P[i]).mp (hP.mem_int P[i] (List.getElem_mem hi))).1⟩

/-- Helper: lift `P[i].symm` to `DartIn M D.faces`. -/
def IsSplitPath.rev {M : PlanarMap T} {D : Disk M} {P : List T.Dart}
    (hP : IsSplitPath D P) (i : ℕ) (hi : i < P.length) : DartIn M D.faces :=
  ⟨P[i].symm, ((mem_intDarts_iff M D.faces P[i]).mp (hP.mem_int P[i] (List.getElem_mem hi))).2⟩

/-- Helper: `intSwap M D.faces` swaps `hP.fwd i hi` and `hP.rev i hi`. -/
theorem IsSplitPath.intSwap_fwd {M : PlanarMap T} {D : Disk M} {P : List T.Dart}
    (hP : IsSplitPath D P) (i : ℕ) (hi : i < P.length) :
    intSwap M D.faces (hP.fwd i hi) = hP.rev i hi := by
  apply Subtype.ext
  exact intSwap_apply_of_int M D.faces (hP.fwd i hi)
    ((mem_intDarts_iff M D.faces P[i]).mp (hP.mem_int P[i] (List.getElem_mem hi))).2

/-- Helper: `TauCeti.dartEulerChar` change under `deleteInvolution` when `x` and `α x` lie in
distinct cycles of `ρ * α`. -/
private theorem dartEulerChar_deleteInvolution_merge {X : Type*} [Fintype X] [DecidableEq X]
    {ρ α : Perm X} (hα : Function.Involutive α) {x : X} (_hx : α x ≠ x)
    (hdiff : ¬ (ρ * α).SameCycle x (α x)) :
    TauCeti.dartEulerChar ρ (TauCeti.deleteInvolution α x) = TauCeti.dartEulerChar ρ α :=
  TauCeti.dartEulerChar_delete_of_not_sameCycle_face
    (fun h ↦ hdiff ((sameCycle_mul_left_iff_right hα x).mp h))

/-- Helper: `TauCeti.dartEulerChar` increases by `2` under `deleteInvolution` when `x ≠ α x` lie in
the same cycle of `ρ * α`. -/
private theorem dartEulerChar_deleteInvolution_split {X : Type*} [Fintype X] [DecidableEq X]
    {ρ α : Perm X} (hα : Function.Involutive α) {x : X} (hx : α x ≠ x)
    (hsame : (ρ * α).SameCycle x (α x)) :
    TauCeti.dartEulerChar ρ (TauCeti.deleteInvolution α x) = TauCeti.dartEulerChar ρ α + 2 :=
  TauCeti.dartEulerChar_delete_of_sameCycle_face hx
    ((sameCycle_mul_left_iff_right hα x).mpr hsame)

/-- Helper: given a list `S : List T.Dart` and `b_out ∈ bdyDarts`, if `a` is an interior dart with
tail `v ∈ bdyVerts`, then following `psi M D.faces` forward from `a` hits the unique boundary dart
with tail `v` before hitting any dart with a different tail. -/
private theorem exists_pow_psi_bdy_with_fst {M : PlanarMap T} (D : Disk M)
    {a : DartIn M D.faces} (ha_int : a.val ∈ intDarts M D.faces)
    (hv : a.val.fst ∈ bdyVerts M D.faces) :
    ∃ (b : DartIn M D.faces) (m : ℕ), 0 < m ∧ b.val ∈ bdyDarts M D.faces ∧ b.val.fst = a.val.fst ∧
      ((psi M D.faces) ^ m) a = b ∧
      ∀ j, 0 < j → j < m → (((psi M D.faces) ^ j) a).val ∈ intDarts M D.faces := by
  classical
  obtain ⟨db, hdb_bdy, hdb_fst⟩ := (mem_bdyVerts_iff M D.faces a.val.fst).mp hv
  have hsc : M.rot.SameCycle a.val db := M.sameCycle_of_fst_eq a.val db hdb_fst.symm
  obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
  have hex : ∃ m : ℕ, (((psi M D.faces) ^ m) a).val ∈ bdyDarts M D.faces := by
    by_contra hno; push Not at hno
    have hpow : ∀ k : ℕ, (((psi M D.faces) ^ k) a).val = (M.rot ^ k) a.val := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply]
        have hint : faceOf M (((psi M D.faces) ^ k) a).val.symm ∈ D.faces := by
          by_contra hns
          exact hno k ((mem_bdyDarts_iff M D.faces _).mpr ⟨(((psi M D.faces) ^ k) a).property, hns⟩)
        rw [psi_apply_of_int M D.faces _ hint, ih]
    exact hno n (by rw [hpow n, hn]; exact hdb_bdy)
  set m := Nat.find hex
  have hm_bdy : (((psi M D.faces) ^ m) a).val ∈ bdyDarts M D.faces := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, pow_zero, Perm.one_apply] at hm_bdy
    exact ((mem_bdyDarts_iff M D.faces a.val).mp hm_bdy).2
      ((mem_intDarts_iff M D.faces a.val).mp ha_int).2
  have hmid : ∀ j, j < m → (((psi M D.faces) ^ j) a).val ∈ intDarts M D.faces := by
    intro j hj
    have hnb := Nat.find_min hex hj
    refine (mem_intDarts_iff M D.faces _).mpr ⟨(((psi M D.faces) ^ j) a).property, ?_⟩
    by_contra hns
    exact hnb ((mem_bdyDarts_iff M D.faces _).mpr ⟨(((psi M D.faces) ^ j) a).property, hns⟩)
  have hfst : ∀ j ≤ m, (((psi M D.faces) ^ j) a).val.fst = a.val.fst := by
    intro j hj; induction j with
    | zero => simp
    | succ j ih =>
      have hint := ((mem_intDarts_iff M D.faces _).mp (hmid j (by omega))).2
      rw [pow_succ', Perm.mul_apply, psi_apply_of_int M D.faces _ hint, M.rot_fst, ih (by omega)]
  exact ⟨((psi M D.faces) ^ m) a, m, hm_pos, hm_bdy, hfst m le_rfl, rfl,
    fun j _ hj ↦ hmid j hj⟩

/-- If `IsCycleList (psi M D.faces) (a :: B ++ [b] ++ A)` with `a` an interior dart whose tail is on
the boundary and `b.1.fst ≠ a.1.fst`, then the first boundary dart reached from `a` by positive
iterates of `psi M D.faces` lies in `B`. -/
private lemma pow_psi_mem_segment_of_cycle_split {M : PlanarMap T} (D : Disk M)
    {a b : DartIn M D.faces} {B A : List (DartIn M D.faces)}
    (hC : IsCycleList (psi M D.faces) (a :: B ++ b :: A))
    (ha_int : a.val ∈ intDarts M D.faces)
    (hne : b.val.fst ≠ a.val.fst)
    {b_out : DartIn M D.faces} {m : ℕ} (hm_pos : 0 < m)
    (hbout_pow : ((psi M D.faces) ^ m) a = b_out)
    (hmid : ∀ j : ℕ, 0 < j → j < m → (((psi M D.faces) ^ j) a).val ∈ intDarts M D.faces) :
    b_out ∈ B := by
  let L := a :: B ++ b :: A
  have hL_len : L.length = 1 + B.length + 1 + A.length := by simp [L]; omega
  have hpow_fst : ∀ r, r ≤ m → (((psi M D.faces) ^ r) a).val.fst = a.val.fst := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ihr =>
      rw [pow_succ', Perm.mul_apply]
      by_cases hr0 : r = 0
      · subst hr0
        have h0i := ((mem_intDarts_iff M D.faces a.val).mp ha_int).2
        rw [pow_zero, Perm.one_apply, psi_apply_of_int M D.faces a h0i, M.rot_fst]
      · have hri := ((mem_intDarts_iff M D.faces _).mp (hmid r (by omega) (by omega))).2
        rw [psi_apply_of_int M D.faces _ hri, M.rot_fst]
        exact ihr (by omega)
  have hwalk : ∀ j, 1 ≤ j → j ≤ m →
      ∃ hj : j - 1 < B.length, ((psi M D.faces) ^ j) a = B[j - 1] := by
    intro j hj1 hj2
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hj0 : j = 0
      · subst hj0
        have hstep := hC.step 0 (by simp)
        have hmod : 1 % L.length = 1 := Nat.mod_eq_of_lt (by omega)
        have hψ1 : psi M D.faces a = L[1]'(by omega) := by
          have h0 : L[0]'(by omega) = a := rfl
          rw [← h0, hstep]
          congr 1
        have hfst1 : (L[1]'(by omega)).val.fst = a.val.fst := by
          rw [← hψ1]; exact hpow_fst 1 hj2
        have hB_pos : 0 < B.length := by
          by_contra h0
          have hnil : B = [] := List.eq_nil_of_length_eq_zero (by omega)
          have h1eq : L[1]'(by omega) = b := by simp [L, hnil]
          rw [h1eq] at hfst1
          exact hne hfst1
        refine ⟨hB_pos, ?_⟩
        rw [pow_one, hψ1]
        exact List.getElem_append_left hB_pos
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        obtain ⟨hjlt, hjval⟩ := ih (by omega) (by omega)
        have hjlt' : j' < B.length := by simpa using hjlt
        have hjval' : ((psi M D.faces) ^ (j' + 1)) a = B[j'] := by simpa using hjval
        have hstep := hC.step (j' + 1) (by change j' + 1 < L.length; omega)
        have hget : L[j' + 1]'(by omega) = B[j'] := by
          change (a :: (B ++ b :: A))[j' + 1]'(by simp; omega) = B[j']
          rw [List.getElem_cons_succ]
          exact List.getElem_append_left hjlt'
        have hmod : (j' + 1 + 1) % L.length = j' + 1 + 1 := Nat.mod_eq_of_lt (by omega)
        have hψj : ((psi M D.faces) ^ (j' + 1 + 1)) a = L[j' + 1 + 1]'(by omega) := by
          rw [pow_succ', Perm.mul_apply, hjval', ← hget, hstep]
          congr 1
        have hfstj : (L[j' + 1 + 1]'(by omega)).val.fst = a.val.fst := by
          rw [← hψj]; exact hpow_fst (j' + 1 + 1) hj2
        have hj_lt_B : j' + 1 < B.length := by
          by_contra hge
          have hjeq : j' + 1 = B.length := by omega
          have hb_eq : L[j' + 1 + 1]'(by omega) = b := by
            change (a :: (B ++ b :: A))[j' + 1 + 1]'(by simp; omega) = b
            rw [List.getElem_cons_succ, List.getElem_append_right (by omega)]
            simp [hjeq]
          rw [hb_eq] at hfstj
          exact hne hfstj
        refine ⟨hj_lt_B, ?_⟩
        rw [hψj]
        change (a :: (B ++ b :: A))[j' + 1 + 1]'(by simp; omega) = B[j' + 1]
        rw [List.getElem_cons_succ]
        exact List.getElem_append_left hj_lt_B
  obtain ⟨hm_lt, hm_eq⟩ := hwalk m hm_pos le_rfl
  rw [← hbout_pow, hm_eq]
  exact List.getElem_mem hm_lt

private lemma mk_orbit_disk {M : PlanarMap T} (h2 : T.IsVertexConnected 2) (D : Disk M)
    (αk : Perm (DartIn M D.faces)) (K_s : Finset (Face M))
    (Gk : Subgroup (Perm (DartIn M D.faces)))
    (hGk : Gk = Subgroup.closure ({faceOn M D.faces, αk} : Set (Perm (DartIn M D.faces))))
    (q_s : MulAction.orbitRel.Quotient Gk (DartIn M D.faces))
    (C_s : List (DartIn M D.faces))
    (hKsub : ∀ f ∈ K_s, f ∈ D.faces)
    (hKiff : ∀ a : DartIn M D.faces,
      faceOf M a.val ∈ K_s ↔ (⟦a⟧ : MulAction.orbitRel.Quotient Gk (DartIn M D.faces)) = q_s)
    (hKne : K_s.Nonempty) (hbdy_ne : (bdyDarts M K_s).Nonempty)
    (hCs : IsCycleList (faceOn M D.faces * αk) C_s)
    (hbdy_Cs : ∀ d ∈ bdyDarts M K_s, ∃ a ∈ C_s, a.val = d)
    (hbdy_inj : ∀ d₁ d₂ : T.Dart,
      d₁ ∈ bdyDarts M K_s → d₂ ∈ bdyDarts M K_s → d₁.fst = d₂.fst → d₁ = d₂)
    (hα_emb : ∀ x : DartIn M K_s,
      (⟨(intSwap M K_s x).val, hKsub _ (intSwap M K_s x).property⟩ : DartIn M D.faces) =
        αk ⟨x.val, hKsub _ x.property⟩) :
    ∃ D_s : Disk M, D_s.faces = K_s := by
  classical
  let emb : DartIn M K_s → DartIn M D.faces := fun x ↦ ⟨x.val, hKsub _ x.property⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦
    Subtype.ext (congrArg (fun z : DartIn M D.faces ↦ z.val) h)
  have hemb_q : ∀ x : DartIn M K_s,
      (⟦emb x⟧ : MulAction.orbitRel.Quotient Gk (DartIn M D.faces)) = q_s :=
    fun x ↦ (hKiff (emb x)).mp x.property
  have hρ_emb : ∀ x : DartIn M K_s, emb (faceOn M K_s x) = faceOn M D.faces (emb x) := fun x ↦
    Subtype.ext ((faceOn_apply_val M K_s x).trans (faceOn_apply_val M D.faces (emb x)).symm)
  have hψ_emb : ∀ x : DartIn M K_s, emb (psi M K_s x) = (faceOn M D.faces * αk) (emb x) := by
    intro x
    rw [psi_eq_faceOn_mul_intSwap, Perm.mul_apply, hρ_emb]
    exact congrArg (faceOn M D.faces) (hα_emb x)
  set Gs := Subgroup.closure ({faceOn M K_s, intSwap M K_s} : Set (Perm (DartIn M K_s)))
  have hlift : ∀ g ∈ Gk, ∃ gs ∈ Gs, ∀ x : DartIn M K_s, emb (gs x) = g (emb x) := by
    intro g hg
    rw [hGk] at hg
    induction hg using Subgroup.closure_induction with
    | mem s hs =>
      rcases hs with rfl | rfl
      · exact ⟨faceOn M K_s, Subgroup.subset_closure (by simp), hρ_emb⟩
      · exact ⟨intSwap M K_s, Subgroup.subset_closure (by simp), hα_emb⟩
    | one => exact ⟨1, Gs.one_mem, fun _ ↦ rfl⟩
    | mul g₁ g₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨s₁, hs₁, h₁⟩; rcases ih₂ with ⟨s₂, hs₂, h₂⟩
      exact ⟨s₁ * s₂, Gs.mul_mem hs₁ hs₂, fun x ↦ by
        change emb (s₁ (s₂ x)) = g₁ (g₂ (emb x)); rw [h₁, h₂]⟩
    | inv g₁ _ ih₁ =>
      rcases ih₁ with ⟨s₁, hs₁, h₁⟩
      refine ⟨s₁⁻¹, Gs.inv_mem hs₁, fun x ↦ ?_⟩
      apply g₁.injective
      have hs1 : s₁ (s₁⁻¹ x) = x := by rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
      have hg1 : g₁ (g₁⁻¹ (emb x)) = emb x := by
        rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
      rw [hg1, ← h₁ (s₁⁻¹ x), hs1]
  have hdual : Nat.card (MulAction.orbitRel.Quotient Gs (DartIn M K_s)) = 1 := by
    obtain ⟨db, hdb⟩ := hbdy_ne
    have _ : Nonempty (MulAction.orbitRel.Quotient Gs (DartIn M K_s)) :=
      ⟨⟦⟨db, ((mem_bdyDarts_iff M K_s db).mp hdb).1⟩⟧⟩
    have _ : Subsingleton (MulAction.orbitRel.Quotient Gs (DartIn M K_s)) :=
      ⟨fun p₁ p₂ ↦ Quotient.inductionOn₂ p₁ p₂ fun x y ↦ Quotient.sound (by
        have hqxy : (⟦emb x⟧ : MulAction.orbitRel.Quotient Gk (DartIn M D.faces)) = ⟦emb y⟧ :=
          (hemb_q x).trans (hemb_q y).symm
        obtain ⟨⟨g, hg⟩, hgx⟩ := Quotient.exact hqxy
        obtain ⟨gs, hgs, heq⟩ := hlift g hg
        exact ⟨⟨gs, hgs⟩, hemb_inj ((heq y).trans hgx)⟩)⟩
    exact Nat.card_unique
  have heuler : TauCeti.dartEulerChar (faceOn M K_s) (intSwap M K_s) = 2 := by
    rw [dartEulerChar_eq_two_mul_orbits_of_isPlanarMap (isPlanarMap_faceOn_intSwap h2 K_s), hdual]
    norm_num
  have hbdy_sc : ∀ a b : DartIn M K_s,
      a.val ∈ bdyDarts M K_s → b.val ∈ bdyDarts M K_s → (psi M K_s).SameCycle a b := by
    intro a b ha hb
    obtain ⟨xa, hxaC, hxa⟩ := hbdy_Cs a.val ha
    obtain ⟨xb, hxbC, hxb⟩ := hbdy_Cs b.val hb
    have hxa' : emb a = xa := Subtype.ext hxa.symm
    have hxb' : emb b = xb := Subtype.ext hxb.symm
    obtain ⟨n, hn⟩ := (hCs.sameCycle_of_mem hxaC hxbC).exists_nat_pow_eq
    have hpow : ∀ m : ℕ, emb (((psi M K_s) ^ m) a) = ((faceOn M D.faces * αk) ^ m) (emb a) := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, hψ_emb, ih]
    exact ⟨(n : ℤ), hemb_inj (by rw [zpow_natCast, hpow n, hxa', hn, hxb'])⟩
  exact ⟨
    { faces := K_s
      nonempty := hKne
      bdy_nonempty := hbdy_ne
      dual_connected := hdual
      euler_eq_two := heuler
      bdy_sameCycle := hbdy_sc
      bdy_fst_inj := hbdy_inj }, rfl⟩

/-- Helper for `Disk.splitAlongPath`: deletes all `P.length` involutions along `P` and returns
the resulting permutation `αk` and split cycles `C_L, C_R` with Euler characteristic `4`. -/
private lemma splitAlongPath_cutData {M : PlanarMap T} (h2 : T.IsVertexConnected 2)
    (D : Disk M) {P : List T.Dart} (hP : IsSplitPath D P) :
    let hk : 0 < P.length := List.length_pos_of_ne_nil hP.ne_nil
    ∃ (αk : Perm (DartIn M D.faces)) (X₁ X₂ U W : List (DartIn M D.faces)),
      (∀ r (hr : r < P.length), αk (hP.fwd r hr) = hP.fwd r hr ∧
        αk (hP.rev r hr) = hP.rev r hr) ∧
      (∀ z : DartIn M D.faces,
        (¬ ∃ r : ℕ, ∃ hr : r < P.length, z = hP.fwd r hr ∨ z = hP.rev r hr) →
        αk z = intSwap M D.faces z) ∧
      IsCycleList (psi M D.faces)
        (X₁ ++ [hP.rev (P.length - 1) (by omega)] ++ X₂ ++ [hP.fwd 0 hk]) ∧
      (∀ a : DartIn M D.faces, a.val.fst ∈ bdyVerts M D.faces →
        a ∈ X₁ ++ [hP.rev (P.length - 1) (by omega)] ++ X₂ ++ [hP.fwd 0 hk]) ∧
      (∀ x ∈ X₁, x ∈ U) ∧
      (∀ x ∈ X₂, x ∈ W) ∧
      IsCycleList (faceOn M D.faces * αk) (U ++ [hP.rev (P.length - 1) (by omega)]) ∧
      IsCycleList (faceOn M D.faces * αk) (W ++ [hP.fwd (P.length - 1) (by omega)]) ∧
      (∀ r (hr : r < P.length), hP.fwd r hr ∈ W ++ [hP.fwd (P.length - 1) (by omega)]) ∧
      (∀ r (hr : r < P.length), hP.rev r hr ∈ U ++ [hP.rev (P.length - 1) (by omega)]) ∧
      TauCeti.dartEulerChar (faceOn M D.faces) αk = 4 ∧
      IsPlanarMap (faceOn M D.faces) αk := by
  classical
  set X := DartIn M D.faces
  set k := P.length
  have hk : 0 < k := List.length_pos_of_ne_nil hP.ne_nil
  set ρ : Perm X := faceOn M D.faces
  set α₀ : Perm X := intSwap M D.faces
  have hα₀_inv : Function.Involutive α₀ := fun x ↦ by
    have := congrArg (fun p : Perm X ↦ p x) (intSwap_sq M D.faces)
    simpa [α₀] using this
  -- Build the list `Q : List X` of forward path darts lifted to `X`.
  let Q : List X := List.ofFn fun i : Fin k ↦ hP.fwd i.val i.isLt
  have hQ_len : Q.length = k := List.length_ofFn
  let α : ℕ → Perm X := fun j ↦ (Q.take j).foldl TauCeti.deleteInvolution α₀
  have hα_zero : α 0 = α₀ := rfl
  have hα_succ : ∀ j (hj : j < k),
      α (j + 1) = TauCeti.deleteInvolution (α j) (hP.fwd j hj) := by
    intro j hj
    have htake : Q.take (j + 1) = Q.take j ++ [hP.fwd j hj] := by
      rw [List.take_succ_eq_append_getElem (by rw [hQ_len]; exact hj)]
      simp [Q]
    simp only [α, htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hα_inv : ∀ j, Function.Involutive (α j) := by
    intro j; induction j with
    | zero => exact hα₀_inv
    | succ j ih =>
      by_cases hj : j < k
      · rw [hα_succ j hj]; exact TauCeti.involutive_deleteInvolution ih _
      · have h1 : Q.take (j + 1) = Q := List.take_of_length_le (by rw [hQ_len]; omega)
        have h2' : Q.take j = Q := List.take_of_length_le (by rw [hQ_len]; omega)
        simpa [α, h1, h2'] using ih
  -- Closed-form evaluation of `α j` on every `z : X`.
  have hα_apply : ∀ (j : ℕ) (z : X),
      α j z = if ∃ r : ℕ, ∃ hr : r < min j k, z = hP.fwd r (by omega) ∨ z = hP.rev r (by omega)
        then z else α₀ z := by
    intro j z
    rw [foldl_deleteInvolution_apply hα₀_inv (Q.take j) z]
    have hiff : (z ∈ Q.take j ∨ α₀ z ∈ Q.take j) ↔
        ∃ r : ℕ, ∃ hr : r < min j k, z = hP.fwd r (by omega) ∨ z = hP.rev r (by omega) := by
      constructor
      · rintro (hz | hαz)
        · obtain ⟨r, hr, hget⟩ := List.getElem_of_mem hz
          have hr' : r < min j k := by simpa [hQ_len] using hr
          refine ⟨r, hr', Or.inl ?_⟩
          rw [List.getElem_take] at hget
          simpa [Q] using hget.symm
        · obtain ⟨r, hr, hget⟩ := List.getElem_of_mem hαz
          have hr' : r < min j k := by simpa [hQ_len] using hr
          refine ⟨r, hr', Or.inr ?_⟩
          rw [List.getElem_take] at hget
          have hEq : α₀ z = hP.fwd r (by omega) := by simpa [Q] using hget.symm
          have := congrArg α₀ hEq
          rw [hα₀_inv z] at this
          exact this.trans (hP.intSwap_fwd r (by omega))
      · rintro ⟨r, hr, rfl | rfl⟩
        · left
          rw [List.mem_iff_getElem]
          exact ⟨r, by simp [hQ_len]; omega, by rw [List.getElem_take]; simp [Q]⟩
        · right
          have hswap : α₀ (hP.rev r (by omega)) = hP.fwd r (by omega) := by
            rw [← hP.intSwap_fwd r (by omega)]; exact hα₀_inv _
          rw [hswap, List.mem_iff_getElem]
          exact ⟨r, by simp [hQ_len]; omega, by rw [List.getElem_take]; simp [Q]⟩
    simp only [hiff]
  -- At step `j < k`, `α j` still swaps `hP.fwd j hj` and `hP.rev j hj`.
  have hα_fwd : ∀ (j : ℕ) (hj : j < k), α j (hP.fwd j hj) = hP.rev j hj := by
    intro j hj
    rw [hα_apply j (hP.fwd j hj)]
    have hno : ¬ ∃ r : ℕ, ∃ hr : r < min j k,
        hP.fwd j hj = hP.fwd r (by omega) ∨ hP.fwd j hj = hP.rev r (by omega) := by
      rintro ⟨r, hr, h1 | h2'⟩
      · have := hP.dart_injective hj (by omega) (congrArg Subtype.val h1); omega
      · exact hP.dart_ne_symm hj (by omega) (congrArg Subtype.val h2')
    simp only [hno, ↓reduceIte]
    exact hP.intSwap_fwd j hj
  have hfwd_ne_rev : ∀ (j : ℕ) (hj : j < k), hP.fwd j hj ≠ hP.rev j hj :=
    fun j hj h ↦ hP.dart_ne_symm hj hj (congrArg Subtype.val h)
  -- Define `ψ j := ρ * α j` and verify `ψ (j + 1) = ψ j * swap (fwd j) (rev j)`.
  let ψ : ℕ → Perm X := fun j ↦ ρ * α j
  have hψ_succ : ∀ j (hj : j < k),
      ψ (j + 1) = ψ j * Equiv.swap (hP.fwd j hj) (hP.rev j hj) := by
    intro j hj
    have hdel : α (j + 1) = α j * Equiv.swap (hP.fwd j hj) (hP.rev j hj) := by
      rw [hα_succ j hj]
      ext z
      rw [Perm.mul_apply]
      by_cases h1 : z = hP.fwd j hj
      · subst h1
        rw [TauCeti.deleteInvolution_apply_self, Equiv.swap_apply_left,
          ← hα_fwd j hj, hα_inv j]
      · by_cases h2' : z = hP.rev j hj
        · subst h2'
          rw [Equiv.swap_apply_right, ← hα_fwd j hj,
            TauCeti.deleteInvolution_apply_partner (hα_inv j), hα_fwd j hj]
        · have h2'' : z ≠ α j (hP.fwd j hj) := by rwa [hα_fwd j hj]
          rw [TauCeti.deleteInvolution_apply_of_ne (hα_inv j) h1 h2'',
            Equiv.swap_apply_of_ne_of_ne h1 h2']
    simp only [ψ, hdel, mul_assoc]
  have hψ0 : ψ 0 = psi M D.faces := (psi_eq_faceOn_mul_intSwap M D.faces).symm
  -- Initial boundary cycle `C₀` of `ψ 0` split at `a₀ = fwd 0` and `a_end = rev (k - 1)`.
  obtain ⟨b₀_bdy, hb₀_bdy⟩ := D.bdy_nonempty
  set x₀ : X := ⟨b₀_bdy, ((mem_bdyDarts_iff M D.faces b₀_bdy).mp hb₀_bdy).1⟩
  obtain ⟨C₀, hC₀, hx₀C₀⟩ := exists_isCycleList (ψ 0) x₀
  have hmemC₀_of_bdy : ∀ a : X, a.val.fst ∈ bdyVerts M D.faces → a ∈ C₀ := by
    intro a ha
    have hsc : (psi M D.faces).SameCycle a x₀ :=
      D.psi_sameCycle_bdy_of_fst_bdyVerts (a := a) (b := x₀) ha hb₀_bdy
    rw [← hψ0] at hsc
    exact hC₀.mem_of_sameCycle hx₀C₀ hsc.symm
  have hmemC₀_iff : ∀ a : X, a ∈ C₀ → a.val.fst ∈ bdyVerts M D.faces := by
    intro a ha
    by_contra hnb
    have ha_int : a.val.fst ∈ intVerts M D.faces :=
      (mem_intVerts_iff M D.faces a.val.fst).mpr
        ⟨(mem_vertsOf_iff M D.faces a.val.fst).mpr ⟨a.val, a.property, rfl⟩, hnb⟩
    have hsc := hC₀.sameCycle_of_mem ha hx₀C₀
    rw [hψ0] at hsc
    exact (psi_not_mem_bdy_of_intVerts ha_int hsc).2 hb₀_bdy
  have hfwd0_C₀ : hP.fwd 0 hk ∈ C₀ := hmemC₀_of_bdy _ hP.start_bdy
  have hrevend_C₀ : hP.rev (k - 1) (by omega) ∈ C₀ := hmemC₀_of_bdy _ hP.end_bdy
  have hne_ends : hP.fwd 0 hk ≠ hP.rev (k - 1) (by omega) := by
    intro h; exact hP.dart_ne_symm hk (by omega) (congrArg Subtype.val h)
  obtain ⟨X₁, X₂, hC₀_split, hC₀_mem⟩ :=
    hC₀.exists_split_two hfwd0_C₀ hrevend_C₀ hne_ends
  -- For each internal vertex `v r` (`0 < r < k`), build its vertex cycle `V r` of `ψ 0`.
  have hex_V : ∀ r (hr0 : 0 < r) (hrk : r < k),
      ∃ Y₁ Y₂ : List X,
        IsCycleList (ψ 0) (Y₁ ++ [hP.fwd r hrk] ++ Y₂ ++ [hP.rev (r - 1) (by omega)]) ∧
        ∀ z : X, z ∈ Y₁ ++ [hP.fwd r hrk] ++ Y₂ ++ [hP.rev (r - 1) (by omega)] ↔
          z.val.fst = hP.vert r (le_of_lt hrk) := by
    intro r hr0 hrk
    have hv_int : hP.vert r (le_of_lt hrk) ∈ intVerts M D.faces := by
      rw [hP.vert_eq_fst hrk]; exact hP.internal_int r hr0 hrk
    obtain ⟨L, hL, hmemL⟩ := exists_isCycleList (ψ 0) (hP.fwd r hrk)
    have hL_iff : ∀ z : X, z ∈ L ↔ z.val.fst = hP.vert r (le_of_lt hrk) := by
      intro z
      constructor
      · intro hz
        have hsc := hL.sameCycle_of_mem hmemL hz
        -- `ψ 0` acts as `M.rot` on all darts with tail in `intVerts`, preserving `.fst`.
        obtain ⟨m, hm⟩ := hsc.exists_nat_pow_eq
        have hfst_pow : ∀ n : ℕ, (((ψ 0) ^ n) (hP.fwd r hrk)).val.fst =
            hP.vert r (le_of_lt hrk) := by
          intro n; induction n with
          | zero =>
            rw [pow_zero, Perm.one_apply]
            exact (hP.vert_eq_fst hrk).symm
          | succ n ih =>
            rw [pow_succ', Perm.mul_apply]
            have hint := mem_intDarts_of_fst_intVerts (ih.symm ▸ hv_int)
            have hstep : (ψ 0 (((ψ 0) ^ n) (hP.fwd r hrk))).val.fst =
                (((ψ 0) ^ n) (hP.fwd r hrk)).val.fst := by
              have hψ0' : ψ 0 (((ψ 0) ^ n) (hP.fwd r hrk)) =
                  psi M D.faces (((ψ 0) ^ n) (hP.fwd r hrk)) := by
                rw [hψ0]
              rw [hψ0', psi_apply_of_int M D.faces _ ((mem_intDarts_iff M D.faces _).mp hint).2,
                M.rot_fst]
            exact hstep.trans ih
        rw [← hm, hfst_pow m]
      · intro hzfst
        have hfst_eq : (hP.fwd r hrk).val.fst = z.val.fst := by
          change P[r].fst = z.val.fst
          rw [← hP.vert_eq_fst hrk, hzfst]
        have hsc : (psi M D.faces).SameCycle (hP.fwd r hrk) z :=
          psi_sameCycle_intVerts (hP.internal_int r hr0 hrk) hfst_eq
        rw [← hψ0] at hsc
        exact hL.mem_of_sameCycle hmemL hsc
    have hrev_in : hP.rev (r - 1) (by omega) ∈ L := by
      rw [hL_iff]
      change P[r - 1].snd = hP.vert r (le_of_lt hrk)
      rw [← hP.vert_succ_eq_snd (by omega)]
      congr 1; omega
    have hne_vr : hP.rev (r - 1) (by omega) ≠ hP.fwd r hrk :=
      fun h ↦ hP.dart_ne_symm hrk (by omega) (congrArg Subtype.val h).symm
    obtain ⟨Y₁, Y₂, hsplit, hmem'⟩ := hL.exists_split_two hrev_in hmemL hne_vr
    exact ⟨Y₁, Y₂, hsplit, fun z ↦ (hmem' z).trans (hL_iff z)⟩
  -- Inductively merge `C₀` with `V 1, ..., V j` for `0 ≤ j ≤ k - 1`.
  have hmerge : ∀ j (hj : j < k),
      ∃ U W : List X,
        IsCycleList (ψ j) (U ++ [hP.rev (k - 1) (by omega)] ++ W ++ [hP.fwd j hj]) ∧
        TauCeti.dartEulerChar ρ (α j) = 2 ∧
        (∀ z : X, z ∈ U ++ [hP.rev (k - 1) (by omega)] ++ W ++ [hP.fwd j hj] ↔
          z.val.fst ∈ bdyVerts M D.faces ∨
            ∃ r : ℕ, ∃ hr0 : 0 < r, ∃ hrj : r ≤ j, z.val.fst = hP.vert r (by omega)) ∧
        (∀ x ∈ X₁, x ∈ U) ∧ (∀ x ∈ X₂, x ∈ W) ∧
        (∀ r (hr : r < j), hP.rev r (by omega) ∈ U ∧ hP.fwd r (by omega) ∈ W) ∧
        (∀ z : X, z ∈ U → z.val ∈ bdyDarts M D.faces → z ∈ X₁) ∧
        (∀ z : X, z ∈ W → z.val ∈ bdyDarts M D.faces → z ∈ X₂) := by
    intro j
    induction j with
    | zero =>
      intro hj
      refine ⟨X₁, X₂, hC₀_split, D.euler_eq_two, ?_, fun _ h ↦ h, fun _ h ↦ h,
        fun _ hr ↦ (Nat.not_lt_zero _ hr).elim, fun _ h _ ↦ h, fun _ h _ ↦ h⟩
      intro z
      rw [hC₀_mem z]
      constructor
      · intro hz; exact Or.inl (hmemC₀_iff z hz)
      · rintro (hz | ⟨r, hr0, hrj, _⟩)
        · exact hmemC₀_of_bdy z hz
        · omega
    | succ j ih =>
      intro hj
      obtain ⟨U, W, hC, heu, hmemC, hX₁U, hX₂W, hpath, hUbdy, hWbdy⟩ := ih (by omega)
      obtain ⟨Y₁, Y₂, hV0, hmemV⟩ := hex_V (j + 1) (Nat.succ_pos j) hj
      have hVj : IsCycleList (ψ j)
          (Y₁ ++ [hP.fwd (j + 1) hj] ++ Y₂ ++ [hP.rev j (by omega)]) := by
        refine hV0.congr fun z hz ↦ ?_
        have hzfst : z.val.fst = hP.vert (j + 1) (le_of_lt hj) := (hmemV z).mp hz
        change ρ (α j z) = ρ (α₀ z)
        congr 1
        rw [hα_apply j z]
        have hno : ¬ ∃ r : ℕ, ∃ hr : r < min j k,
            z = hP.fwd r (by omega) ∨ z = hP.rev r (by omega) := by
          rintro ⟨r, hr, h1 | h2'⟩
          · have : hP.vert (j + 1) (le_of_lt hj) = hP.vert r (by omega) := by
              rw [← hzfst, h1, IsSplitPath.fwd, hP.vert_eq_fst (by omega)]
            have := hP.vert_injective (le_of_lt hj) (by omega) this; omega
          · have : hP.vert (j + 1) (le_of_lt hj) = hP.vert (r + 1) (by omega) := by
              rw [← hzfst, h2', IsSplitPath.rev, hP.vert_succ_eq_snd (by omega)]; rfl
            have := hP.vert_injective (le_of_lt hj) (by omega) this; omega
        simp only [hno, ↓reduceIte]
      have hdisj : ∀ z, z ∈ U ++ [hP.rev (k - 1) (by omega)] ++ W ++ [hP.fwd j (by omega)] →
          z ∉ Y₁ ++ [hP.fwd (j + 1) hj] ++ Y₂ ++ [hP.rev j (by omega)] := by
        intro z hzC hzV
        have hzfst : z.val.fst = hP.vert (j + 1) (le_of_lt hj) := (hmemV z).mp hzV
        rcases (hmemC z).mp hzC with hbdy | ⟨r, hr0, hrj, hreq⟩
        · have hv_int : hP.vert (j + 1) (le_of_lt hj) ∈ intVerts M D.faces := by
            rw [hP.vert_eq_fst hj]; exact hP.internal_int (j + 1) (Nat.succ_pos j) hj
          exact ((mem_intVerts_iff M D.faces _).mp hv_int).2 (hzfst ▸ hbdy)
        · have := hP.vert_injective (le_of_lt hj) (by omega) (hzfst.symm.trans hreq)
          omega
      have hnot_sc : ¬ (ψ j).SameCycle (hP.fwd j (by omega)) (α j (hP.fwd j (by omega))) := by
        rw [hα_fwd j (by omega)]
        intro hsc
        exact hdisj (hP.rev j (by omega))
          (hC.mem_of_sameCycle (by simp) hsc) (by simp)
      have heu' : TauCeti.dartEulerChar ρ (α (j + 1)) = 2 := by
        rw [hα_succ j (by omega)]
        have hne_α : α j (hP.fwd j (by omega)) ≠ hP.fwd j (by omega) := by
          rw [hα_fwd j (by omega)]; exact (hfwd_ne_rev j (by omega)).symm
        rw [dartEulerChar_deleteInvolution_merge (hα_inv j) hne_α hnot_sc, heu]
      have hC' : IsCycleList (ψ j)
          ((U ++ [hP.rev (k - 1) (by omega)] ++ W) ++ [hP.fwd j (by omega)]) := hC
      have hV' : IsCycleList (ψ j)
          ((Y₁ ++ [hP.fwd (j + 1) hj] ++ Y₂) ++ [hP.rev j (by omega)]) := hVj
      have hmerged := hC'.merge_mul_swap hV' hdisj
      rw [← hψ_succ j (by omega)] at hmerged
      have hrot : IsCycleList (ψ (j + 1))
          ((Y₂ ++ [hP.rev j (by omega)] ++ U) ++ [hP.rev (k - 1) (by omega)] ++
            (W ++ [hP.fwd j (by omega)] ++ Y₁) ++ [hP.fwd (j + 1) hj]) := by
        have hassoc :
            (U ++ [hP.rev (k - 1) (by omega)] ++ W) ++ [hP.fwd j (by omega)] ++
              (Y₁ ++ [hP.fwd (j + 1) hj] ++ Y₂) ++ [hP.rev j (by omega)] =
            (U ++ [hP.rev (k - 1) (by omega)] ++ W ++ [hP.fwd j (by omega)] ++ Y₁ ++
              [hP.fwd (j + 1) hj]) ++ (Y₂ ++ [hP.rev j (by omega)]) := by
          simp [List.append_assoc]
        rw [hassoc] at hmerged
        simpa [List.append_assoc] using hmerged.rotate
      refine ⟨Y₂ ++ [hP.rev j (by omega)] ++ U, W ++ [hP.fwd j (by omega)] ++ Y₁, hrot, heu',
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro z
        constructor
        · intro hz
          have hz_or : z ∈ U ++ [hP.rev (k - 1) (by omega)] ++ W ++ [hP.fwd j (by omega)] ∨
              z ∈ Y₁ ++ [hP.fwd (j + 1) hj] ++ Y₂ ++ [hP.rev j (by omega)] := by
            simp only [List.mem_append, List.mem_singleton] at hz ⊢
            rcases hz with (((((h | h) | h) | h) | ((h | h) | h)) | h)
            · exact Or.inr (Or.inl (Or.inr h))
            · exact Or.inr (Or.inr h)
            · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
            · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
            · exact Or.inl (Or.inl (Or.inr h))
            · exact Or.inl (Or.inr h)
            · exact Or.inr (Or.inl (Or.inl (Or.inl h)))
            · exact Or.inr (Or.inl (Or.inl (Or.inr h)))
          rcases hz_or with hz1 | hz2
          · rcases (hmemC z).mp hz1 with hb | ⟨r, hr0, hrj, hreq⟩
            · exact Or.inl hb
            · exact Or.inr ⟨r, hr0, by omega, hreq⟩
          · exact Or.inr ⟨j + 1, Nat.succ_pos j, le_rfl, (hmemV z).mp hz2⟩
        · have hofC : z ∈ U ++ [hP.rev (k - 1) (by omega)] ++ W ++ [hP.fwd j (by omega)] →
              z ∈ (Y₂ ++ [hP.rev j (by omega)] ++ U) ++ [hP.rev (k - 1) (by omega)] ++
                (W ++ [hP.fwd j (by omega)] ++ Y₁) ++ [hP.fwd (j + 1) hj] := by
            intro hz1
            simp only [List.mem_append, List.mem_singleton] at hz1 ⊢
            rcases hz1 with (((h | h) | h) | h)
            · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
            · exact Or.inl (Or.inl (Or.inr h))
            · exact Or.inl (Or.inr (Or.inl (Or.inl h)))
            · exact Or.inl (Or.inr (Or.inl (Or.inr h)))
          have hofV : z ∈ Y₁ ++ [hP.fwd (j + 1) hj] ++ Y₂ ++ [hP.rev j (by omega)] →
              z ∈ (Y₂ ++ [hP.rev j (by omega)] ++ U) ++ [hP.rev (k - 1) (by omega)] ++
                (W ++ [hP.fwd j (by omega)] ++ Y₁) ++ [hP.fwd (j + 1) hj] := by
            intro hz2
            simp only [List.mem_append, List.mem_singleton] at hz2 ⊢
            rcases hz2 with (((h | h) | h) | h)
            · exact Or.inl (Or.inr (Or.inr h))
            · exact Or.inr h
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
          rintro (hb | ⟨r, hr0, hrj, hreq⟩)
          · exact hofC ((hmemC z).mpr (Or.inl hb))
          · by_cases hre : r = j + 1
            · subst hre; exact hofV ((hmemV z).mpr hreq)
            · exact hofC ((hmemC z).mpr (Or.inr ⟨r, hr0, by omega, hreq⟩))
      · intro x hx; simp [hX₁U x hx]
      · intro x hx; simp [hX₂W x hx]
      · intro r hr
        by_cases hre : r = j
        · subst hre; simp
        · obtain ⟨h1, h2'⟩ := hpath r (by omega)
          exact ⟨by simp [h1], by simp [h2']⟩
      · intro z hzU hzbdy
        simp only [List.mem_append, List.mem_singleton] at hzU
        rcases hzU with (hzY | rfl) | hzU'
        · exfalso
          have hzfst := (hmemV z).mp (by simp [hzY])
          have hv_int : hP.vert (j + 1) (le_of_lt hj) ∈ intVerts M D.faces := by
            rw [hP.vert_eq_fst hj]; exact hP.internal_int (j + 1) (Nat.succ_pos j) hj
          exact ((mem_intVerts_iff M D.faces _).mp hv_int).2
            (hzfst ▸ (mem_bdyVerts_iff M D.faces _).mpr ⟨z.val, hzbdy, rfl⟩)
        · exfalso
          have hint := intDarts_symm (hP.mem_int P[j] (List.getElem_mem (by omega)))
          exact ((mem_bdyDarts_iff M D.faces _).mp hzbdy).2
            ((mem_intDarts_iff M D.faces _).mp hint).2
        · exact hUbdy z hzU' hzbdy
      · intro z hzW hzbdy
        simp only [List.mem_append, List.mem_singleton] at hzW
        rcases hzW with (hzW' | rfl) | hzY
        · exact hWbdy z hzW' hzbdy
        · exfalso
          have hint := hP.mem_int P[j] (List.getElem_mem (by omega))
          exact ((mem_bdyDarts_iff M D.faces _).mp hzbdy).2
            ((mem_intDarts_iff M D.faces _).mp hint).2
        · exfalso
          have hzfst := (hmemV z).mp (by simp [hzY])
          have hv_int : hP.vert (j + 1) (le_of_lt hj) ∈ intVerts M D.faces := by
            rw [hP.vert_eq_fst hj]; exact hP.internal_int (j + 1) (Nat.succ_pos j) hj
          exact ((mem_intVerts_iff M D.faces _).mp hv_int).2
            (hzfst ▸ (mem_bdyVerts_iff M D.faces _).mpr ⟨z.val, hzbdy, rfl⟩)
  -- Final step `j = k - 1`: split `C` into `C_L` and `C_R`.
  obtain ⟨U, W, hC, heu, hmemC, hX₁U, hX₂W, hpath, hUbdy, hWbdy⟩ := hmerge (k - 1) (by omega)
  set C_L : List X := U ++ [hP.rev (k - 1) (by omega)]
  set C_R : List X := W ++ [hP.fwd (k - 1) (by omega)]
  have hsplit := hC.split_mul_swap
  have hkeq : (k - 1) + 1 = k := by omega
  rw [← hψ_succ (k - 1) (by omega), hkeq] at hsplit
  have hCL : IsCycleList (ψ k) C_L := hsplit.1
  have hCR : IsCycleList (ψ k) C_R := hsplit.2
  have hdisj_CLR : ∀ z : X, z ∈ C_L → z ∉ C_R := by
    have hnod : (C_L ++ C_R).Nodup := by simpa [C_L, C_R, List.append_assoc] using hC.nodup
    intro z hzL hzR
    exact (List.nodup_append.mp hnod).2.2 z hzL z hzR rfl
  have hfwd_CR : ∀ r (hr : r < k), hP.fwd r hr ∈ C_R := by
    intro r hr
    by_cases hre : r = k - 1
    · subst hre; simp [C_R]
    · exact List.mem_append_left _ (hpath r (by omega)).2
  have hrev_CL : ∀ r (hr : r < k), hP.rev r hr ∈ C_L := by
    intro r hr
    by_cases hre : r = k - 1
    · subst hre; simp [C_L]
    · exact List.mem_append_left _ (hpath r (by omega)).1
  -- Euler characteristic of `(ρ, α k)` is `4`, so `Gk = ⟨ρ, α k⟩` has `2` orbits.
  have heuk : TauCeti.dartEulerChar ρ (α k) = 4 := by
    have hsame : (ψ (k - 1)).SameCycle (hP.fwd (k - 1) (by omega))
        (α (k - 1) (hP.fwd (k - 1) (by omega))) := by
      rw [hα_fwd (k - 1) (by omega)]
      exact hC.sameCycle_of_mem (by simp) (by simp [C_L])
    have hne_α : α (k - 1) (hP.fwd (k - 1) (by omega)) ≠ hP.fwd (k - 1) (by omega) := by
      rw [hα_fwd (k - 1) (by omega)]; exact (hfwd_ne_rev (k - 1) (by omega)).symm
    have hs := dartEulerChar_deleteInvolution_split (hα_inv (k - 1)) hne_α hsame
    rw [← hα_succ (k - 1) (by omega), hkeq, heu] at hs
    exact hs
  have hPM_k : IsPlanarMap ρ (α k) := by
    have htake : Q.take k = Q := List.take_of_length_le (by rw [hQ_len])
    simpa [α, htake] using isPlanarMap_delete_list (isPlanarMap_faceOn_intSwap h2 D.faces) Q
  exact ⟨α k, X₁, X₂, U, W,
    fun r hr ↦ ⟨by
      rw [hα_apply k]; split_ifs with h
      · rfl
      · exact (h ⟨r, by omega, Or.inl rfl⟩).elim, by
      rw [hα_apply k]; split_ifs with h
      · rfl
      · exact (h ⟨r, by omega, Or.inr rfl⟩).elim⟩,
    fun z hno ↦ by
      rw [hα_apply k]; split_ifs with h
      · rcases h with ⟨r, hr, h'⟩; exact (hno ⟨r, by omega, h'⟩).elim
      · rfl,
    hψ0 ▸ hC₀_split,
    fun a ha ↦ (hC₀_mem a).mpr (hmemC₀_of_bdy a ha),
    hX₁U, hX₂W, hCL, hCR, hfwd_CR, hrev_CL, heuk, hPM_k⟩

/-- **Disk Path-Splitting Theorem**: cutting a disk `D` along any `IsSplitPath D P` partitions
`D.faces` into two nonempty disjoint disks `D₁, D₂` with exact boundary-dart descriptions:
* `bdyDarts M D₁.faces` consists of a subset `B₁ ⊆ bdyDarts M D.faces` together with `P`,
* `bdyDarts M D₂.faces` consists of the complementary subset `B₂ = bdyDarts M D.faces \ B₁`
  together with `P.map Dart.symm`,
* `D₁` and `D₂` separate the original boundary cycle cleanly (`b_start ∈ B₂`, `b_end ∈ B₁`), and
  have strictly fewer faces than `D`. -/
theorem Disk.splitAlongPath {M : PlanarMap T} (h2 : T.IsVertexConnected 2)
    (D : Disk M) {P : List T.Dart} (hP : IsSplitPath D P) :
    ∃ (D₁ D₂ : Disk M) (B₁ B₂ : Finset T.Dart),
      Disjoint D₁.faces D₂.faces ∧
      (∀ f, f ∈ D₁.faces ∨ f ∈ D₂.faces ↔ f ∈ D.faces) ∧
      D₁.faces.card < D.faces.card ∧
      D₂.faces.card < D.faces.card ∧
      Disjoint B₁ B₂ ∧
      (∀ d, d ∈ B₁ ∨ d ∈ B₂ ↔ d ∈ bdyDarts M D.faces) ∧
      (∀ d, d ∈ bdyDarts M D₁.faces ↔ d ∈ B₁ ∨ d ∈ P) ∧
      (∀ d, d ∈ bdyDarts M D₂.faces ↔ d ∈ B₂ ∨ d.symm ∈ P) ∧
      (∀ d ∈ P, faceOf M d ∈ D₁.faces ∧ faceOf M d.symm ∈ D₂.faces) := by
  classical
  set X := DartIn M D.faces
  set k := P.length
  have hk : 0 < k := List.length_pos_of_ne_nil hP.ne_nil
  set ρ : Perm X := faceOn M D.faces
  set α₀ : Perm X := intSwap M D.faces
  have hα₀_inv : Function.Involutive α₀ := fun x ↦ by
    have := congrArg (fun p : Perm X ↦ p x) (intSwap_sq M D.faces)
    simpa [α₀] using this
  obtain ⟨αk, X₁, X₂, U, W, hαk_cut, hαk_other, hC₀_psi, hC₀_mem_bdy, hX₁U, hX₂W,
    hCL, hCR, hfwd_CR, hrev_CL, heuk, hPM_k⟩ := splitAlongPath_cutData h2 D hP
  set C_L : List X := U ++ [hP.rev (k - 1) (by omega)]
  set C_R : List X := W ++ [hP.fwd (k - 1) (by omega)]
  set ψk : Perm X := ρ * αk
  set Gk := Subgroup.closure ({ρ, αk} : Set (Perm X))
  have horb_k : Nat.card (MulAction.orbitRel.Quotient Gk X) = 2 := by
    have h2o := dartEulerChar_eq_two_mul_orbits_of_isPlanarMap hPM_k
    rw [heuk] at h2o
    change (4 : ℤ) = 2 * (Nat.card (MulAction.orbitRel.Quotient Gk X) : ℤ) at h2o
    omega
  -- Prove `fwd (k - 1)` and `rev (k - 1)` lie in DISTINCT orbits of `Gk`.
  set q₁ : MulAction.orbitRel.Quotient Gk X := ⟦hP.fwd (k - 1) (by omega)⟧
  set q₂ : MulAction.orbitRel.Quotient Gk X := ⟦hP.rev (k - 1) (by omega)⟧
  have hψk_mem : ψk ∈ Gk :=
    Gk.mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
  have hCL_orb : ∀ z ∈ C_L, (⟦z⟧ : MulAction.orbitRel.Quotient Gk X) = q₂ := by
    intro z hz
    obtain ⟨n, hn⟩ := (hCL.sameCycle_of_mem (hrev_CL (k - 1) (by omega)) hz).exists_nat_pow_eq
    exact Quotient.sound ⟨⟨ψk ^ n, Gk.pow_mem hψk_mem n⟩, hn⟩
  have hCR_orb : ∀ z ∈ C_R, (⟦z⟧ : MulAction.orbitRel.Quotient Gk X) = q₁ := by
    intro z hz
    obtain ⟨n, hn⟩ := (hCR.sameCycle_of_mem (hfwd_CR (k - 1) (by omega)) hz).exists_nat_pow_eq
    exact Quotient.sound ⟨⟨ψk ^ n, Gk.pow_mem hψk_mem n⟩, hn⟩
  have hq_ne : q₁ ≠ q₂ := by
    intro hqeq
    set G₀ := Subgroup.closure ({ρ, α₀} : Set (Perm X))
    have hclosed : ∀ g ∈ G₀, ∀ z : X, (⟦z⟧ : MulAction.orbitRel.Quotient Gk X) = q₁ →
        (⟦g z⟧ : MulAction.orbitRel.Quotient Gk X) = q₁ := by
      intro g hg
      induction hg using Subgroup.closure_induction with
      | mem s hs =>
        rcases hs with rfl | rfl
        · intro z hz
          have hstep : (⟦ρ z⟧ : MulAction.orbitRel.Quotient Gk X) = ⟦z⟧ :=
            Quotient.sound ⟨⟨ρ, Subgroup.subset_closure (by simp)⟩, rfl⟩
          exact hstep.trans hz
        · intro z hz
          by_cases hcut : ∃ r : ℕ, ∃ hr : r < k, z = hP.fwd r hr ∨ z = hP.rev r hr
          · rcases hcut with ⟨r, hr, rfl | rfl⟩
            · have : α₀ (hP.fwd r hr) = hP.rev r hr := hP.intSwap_fwd r hr
              rw [this, hCL_orb _ (hrev_CL r hr), ← hqeq]
            · have : α₀ (hP.rev r hr) = hP.fwd r hr := by
                rw [← hP.intSwap_fwd r hr]; exact hα₀_inv _
              rw [this, hCR_orb _ (hfwd_CR r hr)]
          · have hsame : αk z = α₀ z := hαk_other z hcut
            have hstep : (⟦α₀ z⟧ : MulAction.orbitRel.Quotient Gk X) = ⟦z⟧ :=
              Quotient.sound ⟨⟨αk, Subgroup.subset_closure (by simp)⟩, hsame⟩
            exact hstep.trans hz
      | one => intro z hz; exact hz
      | mul g₁ g₂ _ _ ih₁ ih₂ => intro z hz; exact ih₁ _ (ih₂ _ hz)
      | inv g₁ _ ih₁ =>
        intro z hz
        let S : Finset X := Finset.univ.filter fun x ↦
          (⟦x⟧ : MulAction.orbitRel.Quotient Gk X) = q₁
        have hsub : S.image g₁ ⊆ S := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          exact ih₁ y hy
        have heq : S.image g₁ = S := Finset.eq_of_subset_of_card_le hsub
          (by rw [Finset.card_image_of_injective _ g₁.injective])
        have hz_im : z ∈ S.image g₁ := heq.symm ▸ by simp [S, hz]
        rcases Finset.mem_image.mp hz_im with ⟨y, hyS, hgy⟩
        have : g₁⁻¹ z = y := by rw [← hgy]; simp
        rw [this]
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hyS
        exact hyS
    -- Every `y : X` lies in the `G₀`-orbit of `fwd (k - 1)`, contradicting `horb_k = 2`.
    have hsubG₀ : Subsingleton (MulAction.orbitRel.Quotient G₀ X) :=
      (Nat.card_eq_one_iff_unique.mp D.dual_connected).1
    have hall : ∀ y : X, (⟦y⟧ : MulAction.orbitRel.Quotient Gk X) = q₁ := by
      intro y
      have hq0 : (⟦y⟧ : MulAction.orbitRel.Quotient G₀ X) = ⟦hP.fwd (k - 1) (by omega)⟧ :=
        Subsingleton.elim _ _
      obtain ⟨⟨g, hg⟩, hgy⟩ := Quotient.exact hq0
      have : g (hP.fwd (k - 1) (by omega)) = y := hgy
      rw [← this]
      exact hclosed g hg _ rfl
    have hsubGk : Subsingleton (MulAction.orbitRel.Quotient Gk X) :=
      ⟨fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦ (hall x).trans (hall y).symm⟩
    have _ : Nonempty (MulAction.orbitRel.Quotient Gk X) := ⟨q₁⟩
    have hcard1 : Nat.card (MulAction.orbitRel.Quotient Gk X) = 1 := Nat.card_unique
    omega
  -- Every `a : X` belongs to either `q₁` or `q₂`.
  have htwo : ∀ a : X, (⟦a⟧ : MulAction.orbitRel.Quotient Gk X) = q₁ ∨
      (⟦a⟧ : MulAction.orbitRel.Quotient Gk X) = q₂ := by
    intro a
    by_contra hneither
    push Not at hneither
    let _ : Fintype (MulAction.orbitRel.Quotient Gk X) := Fintype.ofFinite _
    have h3 : ({⟦a⟧, q₁, q₂} : Finset (MulAction.orbitRel.Quotient Gk X)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hneither.1, hneither.2]),
        Finset.card_pair hq_ne]
    have hle : ({⟦a⟧, q₁, q₂} : Finset _).card ≤
        Fintype.card (MulAction.orbitRel.Quotient Gk X) := Finset.card_le_univ _
    rw [← Nat.card_eq_fintype_card, horb_k] at hle
    omega
  -- Define `K₁` and `K₂` as the face sets of the two orbits.
  let K₁ : Finset (Face M) := D.faces.filter fun f ↦
    ∃ a : X, (⟦a⟧ : MulAction.orbitRel.Quotient Gk X) = q₁ ∧ faceOf M a.val = f
  let K₂ : Finset (Face M) := D.faces.filter fun f ↦
    ∃ a : X, (⟦a⟧ : MulAction.orbitRel.Quotient Gk X) = q₂ ∧ faceOf M a.val = f
  have hmemK₁ : ∀ a : X, faceOf M a.val ∈ K₁ ↔
      (⟦a⟧ : MulAction.orbitRel.Quotient Gk X) = q₁ := by
    intro a
    simp only [K₁, Finset.mem_filter, a.property, true_and]
    constructor
    · rintro ⟨b, hb, hfb⟩
      obtain ⟨n, hn⟩ := ((faceOf_eq_iff M).mp hfb).exists_nat_pow_eq
      have hpow : ∀ m : ℕ, ((ρ ^ m) b).val = (M.facePerm ^ m) b.val := by
        intro m; induction m with
        | zero => simp
        | succ m ih => rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply,
            faceOn_apply_val, ih]
      have hba : (ρ ^ n) b = a := Subtype.ext ((hpow n).trans hn)
      have hq : (⟦a⟧ : MulAction.orbitRel.Quotient Gk X) = ⟦b⟧ :=
        Quotient.sound ⟨⟨ρ ^ n, Gk.pow_mem (Subgroup.subset_closure (by simp)) n⟩, hba⟩
      exact hq.trans hb
    · intro ha; exact ⟨a, ha, rfl⟩
  have hmemK₂ : ∀ a : X, faceOf M a.val ∈ K₂ ↔
      (⟦a⟧ : MulAction.orbitRel.Quotient Gk X) = q₂ := by
    intro a
    simp only [K₂, Finset.mem_filter, a.property, true_and]
    constructor
    · rintro ⟨b, hb, hfb⟩
      obtain ⟨n, hn⟩ := ((faceOf_eq_iff M).mp hfb).exists_nat_pow_eq
      have hpow : ∀ m : ℕ, ((ρ ^ m) b).val = (M.facePerm ^ m) b.val := by
        intro m; induction m with
        | zero => simp
        | succ m ih => rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply,
            faceOn_apply_val, ih]
      have hba : (ρ ^ n) b = a := Subtype.ext ((hpow n).trans hn)
      have hq : (⟦a⟧ : MulAction.orbitRel.Quotient Gk X) = ⟦b⟧ :=
        Quotient.sound ⟨⟨ρ ^ n, Gk.pow_mem (Subgroup.subset_closure (by simp)) n⟩, hba⟩
      exact hq.trans hb
    · intro ha; exact ⟨a, ha, rfl⟩
  have hdisjK : Disjoint K₁ K₂ := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    obtain ⟨_, a, ha1, hfa⟩ := Finset.mem_filter.mp hf1
    have ha2 : (⟦a⟧ : MulAction.orbitRel.Quotient Gk X) = q₂ :=
      (hmemK₂ a).mp (hfa.symm ▸ hf2)
    exact hq_ne (ha1.symm.trans ha2)
  have hunionK : K₁ ∪ K₂ = D.faces := by
    ext f
    simp only [Finset.mem_union]
    constructor
    · rintro (h | h)
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
    · intro hf
      obtain ⟨d, hd⟩ := Quotient.exists_rep f
      have hd' : faceOf M d = f := hd
      let a : X := ⟨d, hd'.symm ▸ hf⟩
      rcases htwo a with h1 | h2'
      · exact Or.inl (hd' ▸ (hmemK₁ a).mpr h1)
      · exact Or.inr (hd' ▸ (hmemK₂ a).mpr h2')
  have hpath_sides : ∀ d ∈ P, faceOf M d ∈ K₁ ∧ faceOf M d.symm ∈ K₂ := by
    intro d hd
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hd
    exact ⟨(hmemK₁ (hP.fwd r hr)).mpr (hCR_orb _ (hfwd_CR r hr)),
      (hmemK₂ (hP.rev r hr)).mpr (hCL_orb _ (hrev_CL r hr))⟩
  have hK₁_ne : K₁.Nonempty := ⟨faceOf M P[0], (hpath_sides P[0] (List.getElem_mem hk)).1⟩
  have hK₂_ne : K₂.Nonempty := ⟨faceOf M P[0].symm, (hpath_sides P[0] (List.getElem_mem hk)).2⟩
  have hK₁_lt : K₁.card < D.faces.card := by
    rw [← hunionK, Finset.card_union_of_disjoint hdisjK]
    have := Finset.card_pos.mpr hK₂_ne; omega
  have hK₂_lt : K₂.card < D.faces.card := by
    rw [← hunionK, Finset.card_union_of_disjoint hdisjK]
    have := Finset.card_pos.mpr hK₁_ne; omega
  -- Exact boundary sets `B₁, B₂` and characterizations of `bdyDarts M K₁` and `bdyDarts M K₂`.
  let B₁ : Finset T.Dart := (bdyDarts M D.faces).filter fun d ↦ faceOf M d ∈ K₁
  let B₂ : Finset T.Dart := (bdyDarts M D.faces).filter fun d ↦ faceOf M d ∈ K₂
  have hdisjB : Disjoint B₁ B₂ := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    exact Finset.disjoint_left.mp hdisjK (Finset.mem_filter.mp hd1).2 (Finset.mem_filter.mp hd2).2
  have hunionB : B₁ ∪ B₂ = bdyDarts M D.faces := by
    ext d
    simp only [Finset.mem_union, B₁, B₂, Finset.mem_filter]
    constructor
    · rintro (⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
    · intro hd
      have hmem : faceOf M d ∈ K₁ ∪ K₂ := hunionK.symm ▸ ((mem_bdyDarts_iff M D.faces d).mp hd).1
      rcases Finset.mem_union.mp hmem with h1 | h2'
      · exact Or.inl ⟨hd, h1⟩
      · exact Or.inr ⟨hd, h2'⟩
  -- Helper: if `a ∈ X` has `faceOf M a.1 ∈ K₁` and `faceOf M a.1.symm ∈ K₂`, then `a.1 ∈ P`.
  have hcross : ∀ d : T.Dart, faceOf M d ∈ K₁ → faceOf M d.symm ∈ K₂ → d ∈ P := by
    intro d hd1 hd2
    have hD1 : faceOf M d ∈ D.faces := (Finset.mem_filter.mp hd1).1
    have hD2 : faceOf M d.symm ∈ D.faces := (Finset.mem_filter.mp hd2).1
    let a : X := ⟨d, hD1⟩
    let a' : X := ⟨d.symm, hD2⟩
    have ha1 : (⟦a⟧ : MulAction.orbitRel.Quotient Gk X) = q₁ := (hmemK₁ a).mp hd1
    have ha2 : (⟦a'⟧ : MulAction.orbitRel.Quotient Gk X) = q₂ := (hmemK₂ a').mp hd2
    have hα₀_eq : α₀ a = a' := Subtype.ext (intSwap_apply_of_int M D.faces a hD2)
    have hne_α : αk a ≠ α₀ a := by
      intro heq
      have hq : (⟦a'⟧ : MulAction.orbitRel.Quotient Gk X) = ⟦a⟧ := by
        rw [← hα₀_eq, ← heq]
        exact Quotient.sound ⟨⟨αk, Subgroup.subset_closure (by simp)⟩, rfl⟩
      exact hq_ne (ha1.symm.trans (hq.symm.trans ha2))
    by_cases hcut : ∃ r : ℕ, ∃ hr : r < k, a = hP.fwd r hr ∨ a = hP.rev r hr
    · rcases hcut with ⟨r, hr, h1 | h2'⟩
      · have : d = P[r] := congrArg Subtype.val h1
        rw [this]; exact List.getElem_mem hr
      · exfalso
        have hq2 : (⟦a⟧ : MulAction.orbitRel.Quotient Gk X) = q₂ := by
          rw [h2']; exact hCL_orb _ (hrev_CL r hr)
        exact hq_ne (ha1.symm.trans hq2)
    · exact (hne_α (hαk_other a hcut)).elim
  have hbdy₁_iff : ∀ d, d ∈ bdyDarts M K₁ ↔ d ∈ B₁ ∨ d ∈ P := by
    intro d
    rw [mem_bdyDarts_iff]
    constructor
    · rintro ⟨hd1, hns1⟩
      by_cases hD2 : faceOf M d.symm ∈ D.faces
      · have hd2 : faceOf M d.symm ∈ K₂ := by
          rw [← hunionK, Finset.mem_union] at hD2
          exact hD2.resolve_left hns1
        exact Or.inr (hcross d hd1 hd2)
      · exact Or.inl (Finset.mem_filter.mpr
          ⟨(mem_bdyDarts_iff M D.faces d).mpr ⟨(Finset.mem_filter.mp hd1).1, hD2⟩, hd1⟩)
    · rintro (hdB | hdP)
      · obtain ⟨hd_bdy, hd1⟩ := Finset.mem_filter.mp hdB
        refine ⟨hd1, fun h1 ↦ ((mem_bdyDarts_iff M D.faces d).mp hd_bdy).2
          (Finset.mem_filter.mp h1).1⟩
      · obtain ⟨hd1, hd2⟩ := hpath_sides d hdP
        exact ⟨hd1, fun h1 ↦ Finset.disjoint_left.mp hdisjK h1 hd2⟩
  have hbdy₂_iff : ∀ d, d ∈ bdyDarts M K₂ ↔ d ∈ B₂ ∨ d.symm ∈ P := by
    intro d
    rw [mem_bdyDarts_iff]
    constructor
    · rintro ⟨hd2, hns2⟩
      by_cases hD1 : faceOf M d.symm ∈ D.faces
      · have hd1 : faceOf M d.symm ∈ K₁ := by
          rw [← hunionK, Finset.mem_union] at hD1
          exact hD1.resolve_right hns2
        exact Or.inr (hcross d.symm hd1 (by simpa using hd2))
      · exact Or.inl (Finset.mem_filter.mpr
          ⟨(mem_bdyDarts_iff M D.faces d).mpr ⟨(Finset.mem_filter.mp hd2).1, hD1⟩, hd2⟩)
    · rintro (hdB | hdP)
      · obtain ⟨hd_bdy, hd2⟩ := Finset.mem_filter.mp hdB
        refine ⟨hd2, fun h2' ↦ ((mem_bdyDarts_iff M D.faces d).mp hd_bdy).2
          (Finset.mem_filter.mp h2').1⟩
      · obtain ⟨hd1, hd2⟩ := hpath_sides d.symm hdP
        rw [Dart.symm_symm] at hd2
        exact ⟨hd2, fun h2' ↦ Finset.disjoint_left.mp hdisjK hd1 h2'⟩
  -- Prove `bdy_fst_inj` for `K₁` and `K₂` using `pow_psi_mem_segment_of_cycle_split`.
  have hstart_not_B₁ : ∀ b ∈ B₁, b.fst ≠ P[0].fst := by
    intro b hb hfst
    obtain ⟨b_out, m, hm_pos, hbout_bdy, hbout_fst, hbout_pow, hmid⟩ :=
      exists_pow_psi_bdy_with_fst D (a := hP.fwd 0 hk)
        (hP.mem_int P[0] (List.getElem_mem hk)) hP.start_bdy
    have hrot : IsCycleList (psi M D.faces)
        (hP.fwd 0 hk :: X₁ ++ hP.rev (k - 1) (by omega) :: X₂) := by
      simpa [List.append_assoc] using hC₀_psi.rotate
    have hbout_X₁ : b_out ∈ X₁ :=
      pow_psi_mem_segment_of_cycle_split D hrot (hP.mem_int P[0] (List.getElem_mem hk))
        hP.endpoints_ne.symm hm_pos hbout_pow hmid
    have hbout_eq : b_out.val = b :=
      D.bdy_fst_inj b_out.val b hbout_bdy (Finset.mem_filter.mp hb).1 (hbout_fst.trans hfst.symm)
    have hbout_K₂ : faceOf M b_out.val ∈ K₂ :=
      (hmemK₂ b_out).mpr (hCL_orb b_out (List.mem_append_left _ (hX₁U b_out hbout_X₁)))
    rw [hbout_eq] at hbout_K₂
    exact Finset.disjoint_left.mp hdisjK (Finset.mem_filter.mp hb).2 hbout_K₂
  have hend_not_B₂ : ∀ b ∈ B₂, b.fst ≠ P[k - 1].snd := by
    intro b hb hfst
    obtain ⟨b_out, m, hm_pos, hbout_bdy, hbout_fst, hbout_pow, hmid⟩ :=
      exists_pow_psi_bdy_with_fst D (a := hP.rev (k - 1) (by omega))
        (intDarts_symm (hP.mem_int P[k - 1] (List.getElem_mem (by omega)))) hP.end_bdy
    have hrot : IsCycleList (psi M D.faces)
        (hP.rev (k - 1) (by omega) :: X₂ ++ hP.fwd 0 hk :: X₁) := by
      have hassoc : X₁ ++ [hP.rev (k - 1) (by omega)] ++ X₂ ++ [hP.fwd 0 hk] =
          X₁ ++ ([hP.rev (k - 1) (by omega)] ++ X₂ ++ [hP.fwd 0 hk]) := by
        simp [List.append_assoc]
      rw [hassoc] at hC₀_psi
      simpa [List.append_assoc] using hC₀_psi.rotate
    have hbout_X₂ : b_out ∈ X₂ :=
      pow_psi_mem_segment_of_cycle_split D hrot
        (intDarts_symm (hP.mem_int P[k - 1] (List.getElem_mem (by omega))))
        hP.endpoints_ne hm_pos hbout_pow hmid
    have hbout_eq : b_out.val = b :=
      D.bdy_fst_inj b_out.val b hbout_bdy (Finset.mem_filter.mp hb).1 (hbout_fst.trans hfst.symm)
    have hbout_K₁ : faceOf M b_out.val ∈ K₁ :=
      (hmemK₁ b_out).mpr (hCR_orb b_out (List.mem_append_left _ (hX₂W b_out hbout_X₂)))
    rw [hbout_eq] at hbout_K₁
    exact Finset.disjoint_left.mp hdisjK hbout_K₁ (Finset.mem_filter.mp hb).2
  -- Helper: construct `Disk M` for an orbit face set `K_side` (`K₁` or `K₂`).
  have hmk_disk : ∀ (K_s : Finset (Face M)) (q_s : MulAction.orbitRel.Quotient Gk X)
      (C_s : List X),
      (∀ f ∈ K_s, f ∈ D.faces) →
      (∀ a : X, faceOf M a.val ∈ K_s ↔ (⟦a⟧ : MulAction.orbitRel.Quotient Gk X) = q_s) →
      K_s.Nonempty → (bdyDarts M K_s).Nonempty →
      IsCycleList ψk C_s →
      (∀ d ∈ bdyDarts M K_s, ∃ a ∈ C_s, a.val = d) →
      (∀ d₁ d₂ : T.Dart,
        d₁ ∈ bdyDarts M K_s → d₂ ∈ bdyDarts M K_s → d₁.fst = d₂.fst → d₁ = d₂) →
      ∃ D_s : Disk M, D_s.faces = K_s := by
    intro K_s q_s C_s hKsub hKiff hKne hbdy_ne hCs hbdy_Cs hbdy_inj
    refine mk_orbit_disk h2 D αk K_s Gk rfl q_s C_s hKsub hKiff hKne hbdy_ne hCs hbdy_Cs
      hbdy_inj fun x ↦ ?_
    let emb : DartIn M K_s → X := fun z ↦ ⟨z.val, hKsub _ z.property⟩
    have hemb_q : ∀ z : DartIn M K_s, (⟦emb z⟧ : MulAction.orbitRel.Quotient Gk X) = q_s :=
      fun z ↦ (hKiff (emb z)).mp z.property
    apply Subtype.ext
    by_cases hsymm : faceOf M x.val.symm ∈ K_s
    · rw [intSwap_apply_of_int M K_s x hsymm]
      have hD_s : faceOf M x.val.symm ∈ D.faces := hKsub _ hsymm
      have hnot_cut : ¬ ∃ r : ℕ, ∃ hr : r < k, emb x = hP.fwd r hr ∨ emb x = hP.rev r hr := by
        rintro ⟨r, hr, h1 | h2'⟩
        · have h1' : x.val = P[r] := congrArg (fun z : X ↦ z.val) h1
          have hq1 : q_s = q₁ := (hemb_q x).symm.trans (by
            rw [h1]; exact hCR_orb _ (hfwd_CR r hr))
          have hq2 : (⟦hP.rev r hr⟧ : MulAction.orbitRel.Quotient Gk X) = q_s := by
            rw [← hKiff (hP.rev r hr)]
            change faceOf M P[r].symm ∈ K_s; rw [← h1']; exact hsymm
          exact hq_ne (hq1.symm.trans (hq2.symm.trans (hCL_orb _ (hrev_CL r hr))))
        · have h2'' : x.val = P[r].symm := congrArg (fun z : X ↦ z.val) h2'
          have hq2 : q_s = q₂ := (hemb_q x).symm.trans (by
            rw [h2']; exact hCL_orb _ (hrev_CL r hr))
          have hq1 : (⟦hP.fwd r hr⟧ : MulAction.orbitRel.Quotient Gk X) = q_s := by
            rw [← hKiff (hP.fwd r hr)]
            change faceOf M P[r] ∈ K_s
            have : x.val.symm = P[r] := by rw [h2'', Dart.symm_symm]
            rw [← this]; exact hsymm
          exact hq_ne ((hq1.trans hq2).symm.trans (hCR_orb _ (hfwd_CR r hr))).symm
      rw [hαk_other (emb x) hnot_cut]
      exact (intSwap_apply_of_int M D.faces (emb x) hD_s).symm
    · rw [intSwap_apply_of_bdy M K_s x hsymm]
      by_cases hD_s : faceOf M x.val.symm ∈ D.faces
      · have hcut : ∃ r : ℕ, ∃ hr : r < k, emb x = hP.fwd r hr ∨ emb x = hP.rev r hr := by
          by_contra hno
          have hsame : αk (emb x) = α₀ (emb x) := hαk_other (emb x) hno
          have hα₀_s : α₀ (emb x) = ⟨x.val.symm, hD_s⟩ :=
            Subtype.ext (intSwap_apply_of_int M D.faces (emb x) hD_s)
          have hqeq' : (⟦(⟨x.val.symm, hD_s⟩ : X)⟧ : MulAction.orbitRel.Quotient Gk X) = q_s := by
            rw [← hα₀_s, ← hsame]
            have hstep : (⟦αk (emb x)⟧ : MulAction.orbitRel.Quotient Gk X) = ⟦emb x⟧ :=
              Quotient.sound ⟨⟨αk, Subgroup.subset_closure (by simp)⟩, rfl⟩
            exact hstep.trans (hemb_q x)
          exact hsymm ((hKiff ⟨x.val.symm, hD_s⟩).mpr hqeq')
        change (emb x).val = (αk (emb x)).val
        rcases hcut with ⟨r, hr, h1 | h2'⟩
        · rw [h1, (hαk_cut r hr).1]
        · rw [h2', (hαk_cut r hr).2]
      · by_cases hcut : ∃ r : ℕ, ∃ hr : r < k, emb x = hP.fwd r hr ∨ emb x = hP.rev r hr
        · change (emb x).val = (αk (emb x)).val
          rcases hcut with ⟨r, hr, h1 | h2'⟩
          · rw [h1, (hαk_cut r hr).1]
          · rw [h2', (hαk_cut r hr).2]
        · change (emb x).val = (αk (emb x)).val
          rw [hαk_other (emb x) hcut]
          exact (intSwap_apply_of_bdy M D.faces (emb x) hD_s).symm ▸ rfl
  -- Assemble `D₁` and `D₂`.
  have hD₁_bdy_ne : (bdyDarts M K₁).Nonempty :=
    ⟨P[0], (hbdy₁_iff P[0]).mpr (Or.inr (List.getElem_mem hk))⟩
  have hD₂_bdy_ne : (bdyDarts M K₂).Nonempty :=
    ⟨P[0].symm, (hbdy₂_iff P[0].symm).mpr (Or.inr (by simp))⟩
  have hD₁_Cs : ∀ d ∈ bdyDarts M K₁, ∃ a ∈ C_R, a.val = d := by
    intro d hd
    rcases (hbdy₁_iff d).mp hd with hdB | hdP
    · obtain ⟨hd_bdy, hd1⟩ := Finset.mem_filter.mp hdB
      set a : X := ⟨d, ((mem_bdyDarts_iff M D.faces d).mp hd_bdy).1⟩
      have haC₀ : a ∈ X₁ ++ [hP.rev (k - 1) (by omega)] ++ X₂ ++ [hP.fwd 0 hk] :=
        hC₀_mem_bdy a ((mem_bdyVerts_iff M D.faces d.fst).mpr ⟨d, hd_bdy, rfl⟩)
      simp only [List.mem_append, List.mem_singleton] at haC₀
      rcases haC₀ with ((haX₁ | harev) | haX₂) | hafwd
      · exfalso
        have hq2 := hCL_orb a (List.mem_append_left _ (hX₁U a haX₁))
        exact hq_ne (((hmemK₁ a).mp hd1).symm.trans hq2)
      · exfalso
        have hd_eq : d = P[k - 1].symm := congrArg (fun z : X ↦ z.val) harev
        have hint := intDarts_symm (hP.mem_int P[k - 1] (List.getElem_mem (by omega)))
        exact ((mem_bdyDarts_iff M D.faces d).mp hd_bdy).2
          (hd_eq ▸ ((mem_intDarts_iff M D.faces _).mp hint).2)
      · exact ⟨a, List.mem_append_left _ (hX₂W a haX₂), rfl⟩
      · exfalso
        have hd_eq : d = P[0] := congrArg (fun z : X ↦ z.val) hafwd
        have hint := hP.mem_int P[0] (List.getElem_mem hk)
        exact ((mem_bdyDarts_iff M D.faces d).mp hd_bdy).2
          (hd_eq ▸ ((mem_intDarts_iff M D.faces _).mp hint).2)
    · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hdP
      exact ⟨hP.fwd r hr, hfwd_CR r hr, rfl⟩
  have hD₂_Cs : ∀ d ∈ bdyDarts M K₂, ∃ a ∈ C_L, a.val = d := by
    intro d hd
    rcases (hbdy₂_iff d).mp hd with hdB | hdP
    · obtain ⟨hd_bdy, hd2⟩ := Finset.mem_filter.mp hdB
      set a : X := ⟨d, ((mem_bdyDarts_iff M D.faces d).mp hd_bdy).1⟩
      have haC₀ : a ∈ X₁ ++ [hP.rev (k - 1) (by omega)] ++ X₂ ++ [hP.fwd 0 hk] :=
        hC₀_mem_bdy a ((mem_bdyVerts_iff M D.faces d.fst).mpr ⟨d, hd_bdy, rfl⟩)
      simp only [List.mem_append, List.mem_singleton] at haC₀
      rcases haC₀ with ((haX₁ | harev) | haX₂) | hafwd
      · exact ⟨a, List.mem_append_left _ (hX₁U a haX₁), rfl⟩
      · exfalso
        have hd_eq : d = P[k - 1].symm := congrArg (fun z : X ↦ z.val) harev
        have hint := intDarts_symm (hP.mem_int P[k - 1] (List.getElem_mem (by omega)))
        exact ((mem_bdyDarts_iff M D.faces d).mp hd_bdy).2
          (hd_eq ▸ ((mem_intDarts_iff M D.faces _).mp hint).2)
      · exfalso
        have hq1 := hCR_orb a (List.mem_append_left _ (hX₂W a haX₂))
        exact hq_ne (hq1.symm.trans ((hmemK₂ a).mp hd2))
      · exfalso
        have hd_eq : d = P[0] := congrArg (fun z : X ↦ z.val) hafwd
        have hint := hP.mem_int P[0] (List.getElem_mem hk)
        exact ((mem_bdyDarts_iff M D.faces d).mp hd_bdy).2
          (hd_eq ▸ ((mem_intDarts_iff M D.faces _).mp hint).2)
    · obtain ⟨r, hr, hreq⟩ := List.getElem_of_mem hdP
      refine ⟨hP.rev r hr, hrev_CL r hr, ?_⟩
      change P[r].symm = d
      rw [hreq, Dart.symm_symm]
  have hD₁_inj : ∀ d₁ d₂ : T.Dart,
      d₁ ∈ bdyDarts M K₁ → d₂ ∈ bdyDarts M K₁ → d₁.fst = d₂.fst → d₁ = d₂ := by
    intro d₁ d₂ hd₁ hd₂ hfst
    rcases (hbdy₁_iff d₁).mp hd₁ with h1B | h1P <;> rcases (hbdy₁_iff d₂).mp hd₂ with h2B | h2P
    · exact D.bdy_fst_inj d₁ d₂ (Finset.mem_filter.mp h1B).1 (Finset.mem_filter.mp h2B).1 hfst
    · exfalso
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem h2P
      by_cases hr0 : r = 0
      · subst hr0; exact hstart_not_B₁ d₁ h1B hfst
      · have hint := hP.internal_int r (by omega) hr
        exact ((mem_intVerts_iff M D.faces _).mp hint).2
          (hfst ▸ (mem_bdyVerts_iff M D.faces _).mpr ⟨d₁, (Finset.mem_filter.mp h1B).1, rfl⟩)
    · exfalso
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem h1P
      by_cases hr0 : r = 0
      · subst hr0; exact hstart_not_B₁ d₂ h2B hfst.symm
      · have hint := hP.internal_int r (by omega) hr
        exact ((mem_intVerts_iff M D.faces _).mp hint).2
          (hfst.symm ▸ (mem_bdyVerts_iff M D.faces _).mpr ⟨d₂, (Finset.mem_filter.mp h2B).1, rfl⟩)
    · obtain ⟨r₁, hr₁, rfl⟩ := List.getElem_of_mem h1P
      obtain ⟨r₂, hr₂, rfl⟩ := List.getElem_of_mem h2P
      have : r₁ = r₂ := hP.vert_injective (le_of_lt hr₁) (le_of_lt hr₂)
        (by rw [hP.vert_eq_fst hr₁, hP.vert_eq_fst hr₂]; exact hfst)
      subst this; rfl
  have hD₂_inj : ∀ d₁ d₂ : T.Dart,
      d₁ ∈ bdyDarts M K₂ → d₂ ∈ bdyDarts M K₂ → d₁.fst = d₂.fst → d₁ = d₂ := by
    intro d₁ d₂ hd₁ hd₂ hfst
    rcases (hbdy₂_iff d₁).mp hd₁ with h1B | h1P <;> rcases (hbdy₂_iff d₂).mp hd₂ with h2B | h2P
    · exact D.bdy_fst_inj d₁ d₂ (Finset.mem_filter.mp h1B).1 (Finset.mem_filter.mp h2B).1 hfst
    · exfalso
      obtain ⟨r, hr, hreq⟩ := List.getElem_of_mem h2P
      have hd₂_fst : d₂.fst = P[r].snd := by rw [← Dart.symm_symm d₂, hreq]; rfl
      by_cases hrk : r = k - 1
      · subst hrk; exact hend_not_B₂ d₁ h1B (hfst.trans hd₂_fst)
      · have hint := hP.internal_int (r + 1) (Nat.succ_pos r) (by omega)
        have hch : P[r].snd = P[r + 1].fst := hP.chain r (by omega)
        exact ((mem_intVerts_iff M D.faces _).mp hint).2
          ((hfst.trans (hd₂_fst.trans hch)) ▸
            (mem_bdyVerts_iff M D.faces _).mpr ⟨d₁, (Finset.mem_filter.mp h1B).1, rfl⟩)
    · exfalso
      obtain ⟨r, hr, hreq⟩ := List.getElem_of_mem h1P
      have hd₁_fst : d₁.fst = P[r].snd := by rw [← Dart.symm_symm d₁, hreq]; rfl
      by_cases hrk : r = k - 1
      · subst hrk; exact hend_not_B₂ d₂ h2B (hfst.symm.trans hd₁_fst)
      · have hint := hP.internal_int (r + 1) (Nat.succ_pos r) (by omega)
        have hch : P[r].snd = P[r + 1].fst := hP.chain r (by omega)
        exact ((mem_intVerts_iff M D.faces _).mp hint).2
          ((hfst.symm.trans (hd₁_fst.trans hch)) ▸
            (mem_bdyVerts_iff M D.faces _).mpr ⟨d₂, (Finset.mem_filter.mp h2B).1, rfl⟩)
    · obtain ⟨r₁, hr₁, hreq₁⟩ := List.getElem_of_mem h1P
      obtain ⟨r₂, hr₂, hreq₂⟩ := List.getElem_of_mem h2P
      have hf1 : d₁.fst = hP.vert (r₁ + 1) hr₁ := by
        rw [hP.vert_succ_eq_snd hr₁, ← Dart.symm_symm d₁, hreq₁]; rfl
      have hf2 : d₂.fst = hP.vert (r₂ + 1) hr₂ := by
        rw [hP.vert_succ_eq_snd hr₂, ← Dart.symm_symm d₂, hreq₂]; rfl
      have : r₁ + 1 = r₂ + 1 := hP.vert_injective hr₁ hr₂ (hf1.symm.trans (hfst.trans hf2))
      have hreq : r₁ = r₂ := by omega
      subst hreq
      rw [← Dart.symm_symm d₁, ← Dart.symm_symm d₂, ← hreq₁, hreq₂]
  obtain ⟨D₁, hD₁f⟩ := hmk_disk K₁ q₁ C_R (fun _ h ↦ (Finset.mem_filter.mp h).1)
    hmemK₁ hK₁_ne hD₁_bdy_ne hCR hD₁_Cs hD₁_inj
  obtain ⟨D₂, hD₂f⟩ := hmk_disk K₂ q₂ C_L (fun _ h ↦ (Finset.mem_filter.mp h).1)
    hmemK₂ hK₂_ne hD₂_bdy_ne hCL hD₂_Cs hD₂_inj
  refine ⟨D₁, D₂, B₁, B₂, ?_⟩
  rw [hD₁f, hD₂f]
  exact ⟨hdisjK, (fun f ↦ by rw [← hunionK, Finset.mem_union]),
    hK₁_lt, hK₂_lt, hdisjB, (fun d ↦ by rw [← hunionB, Finset.mem_union]),
    hbdy₁_iff, hbdy₂_iff, hpath_sides⟩

end SplitPath

end PaperLib.ProductStructure
