/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.BlockDesign.CyclicShiftOrbit

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cyclic-Shift Verification of Mixed-Type Group Divisible Designs

Sound computable validators for single-family and two-family component-wise cyclic constructions of
mixed-type pairwise $k$-group divisible designs (`BlockDesign.IsGDDOfType`,
`BlockDesign.ExistsGDD`) on residue-class interval partitions (`BlockDesign.resIntervalGroups`),
together with positive and negative sharpness witnesses.

## Main declarations

- **Prefix modular separation & computable validators (`BlockDesign`)**:
  - `BlockDesign.prefixModSep`, `BlockDesign.shiftPreservesPrefixMod`,
    `BlockDesign.checkBucket`, `BlockDesign.checkBlockAndKeys`,
    `BlockDesign.collectAllBlockKeys`, `BlockDesign.checkOrbitFamily`,
    `BlockDesign.orbitCountSum`, `BlockDesign.verifyCyclicGDD`,
    `BlockDesign.verifyTwoFamilyCyclicGDD`.
- **Cyclic block families (`BlockDesign`)**:
  - `BlockDesign.listBlockFinset`, `BlockDesign.shiftBlock`,
    `BlockDesign.cyclicBlocks`, `BlockDesign.twoFamilyCyclicBlocks`.
- **Soundness theorems (`BlockDesign`)**:
  - `BlockDesign.isGDDOfType_of_verifyCyclicGDD`, `BlockDesign.existsGDD_of_verifyCyclicGDD`,
    `BlockDesign.existsGDD_of_verifyCyclicGDD_eq`,
    `BlockDesign.isGDDOfType_of_verifyTwoFamilyCyclicGDD`,
    `BlockDesign.existsGDD_of_verifyTwoFamilyCyclicGDD`,
    `BlockDesign.existsGDD_of_verifyTwoFamilyCyclicGDD_eq`.
- **Positive and negative sharpness witnesses (`BlockDesign`)**:
  - `BlockDesign.isGDDOfType_fanoCyclic`, `BlockDesign.isGDDOfType_sts15TwoFamily`,
    `BlockDesign.verifyCyclicGDD_incomplete_eq_false`,
    `BlockDesign.verifyTwoFamilyCyclicGDD_overlap_eq_false`.

## References

* Anthony D. Forbes, *Group divisible designs with block size five: direct constructions*,
  arXiv:2211.14124 (2022) (source licensed under CC BY 4.0).
-/

open Finset

namespace BlockDesign

/-! ### Computable Single-Family and Two-Family Cyclic GDD Validators -/

@[expose] public section

/-- Symmetric prefix modular-congruence predicate separating two cyclic orbit families:
both endpoints lie in `[0, M)` and satisfy `x ≡ y (mod d)`. -/
def prefixModSep (M d x y : ℕ) : Bool :=
  decide (x < M ∧ y < M ∧ x % d = y % d)

/-- Boolean check that every shift component of `C` preserves `prefixModSep M d`: each component
lies either wholly in `[M, ∞)` or wholly in `[0, M)` with length divisible by `d > 0` and common
step residue modulo `d`. -/
def shiftPreservesPrefixMod (C : List (ℕ × ℕ)) (M d : ℕ) : Bool :=
  if d == 0 then false
  else
    match C with
    | [] => true
    | (_, s0) :: _ =>
      let r := s0 % d
      (withOffsets C 0).all fun c ↦
        decide (M ≤ c.1 ∨ (c.1 + c.2.1 ≤ M ∧ c.2.1 % d = 0 ∧ c.2.2 % d = r))

/-- Verify that a single `PairOrbitKey` bucket `items` from a base block of orbit length `orb`
generates pairwise distinct shifted pairs across shifts `0 ≤ j < orb`. -/
def checkBucket (C : List (ℕ × ℕ)) (orb : ℕ) : List ((ℕ × ℕ) × ℕ) → Bool
  | [] => false
  | ((u₀, w₀), S) :: rest =>
    let m := rest.length + 1
    decide (m * orb ≤ S) &&
      rest.all fun item ↦
        (List.range m).any fun r ↦
          shiftPairEq C (r * orb) u₀ w₀ item.1.1 item.1.2

/-- Validate one `(orbitLength, baseBlock)` specification against partition `P`, shift `C`, point
count `v`, block size `k`, and block index `bIdx`, returning its `(PairOrbitKey, bIdx)` list. -/
def checkBlockAndKeys (P C : List (ℕ × ℕ)) (pc : List CyclicShiftComponent)
    (v k bIdx : ℕ) (spec : ℕ × List ℕ) : Option (List (PairOrbitKey × ℕ)) :=
  let orb := spec.1
  let blk := spec.2
  let ps := listPairs blk
  if 0 < orb ∧ blk.length = k ∧ listNodupBool blk ∧
      blk.all (fun x ↦ decide (x < v)) ∧
      ps.all (fun p ↦ decide (resIntervalGroup P p.1 ≠ resIntervalGroup P p.2)) then
    match buildKeyBuckets pc ps with
    | none => none
    | some bs =>
      if bs.all (fun b ↦ checkBucket C orb b.2) then
        some (bs.map fun b ↦ (b.1, bIdx))
      else none
  else none

/-- Validate a list of `(orbitLength, baseBlock)` specifications and collect all
`(PairOrbitKey, blockIdx)` entries starting from index `bIdx`. -/
def collectAllBlockKeys (P C : List (ℕ × ℕ)) (pc : List CyclicShiftComponent) (v k : ℕ) :
    ℕ → List (ℕ × List ℕ) → Option (List (PairOrbitKey × ℕ))
  | _, [] => some []
  | bIdx, spec :: rest =>
    match checkBlockAndKeys P C pc v k bIdx spec,
        collectAllBlockKeys P C pc v k (bIdx + 1) rest with
    | some ks, some restKs => some (ks ++ restKs)
    | _, _ => none

/-- Verify that a single cyclic shift family `(C, baseBlocks)` produces pairwise distinct `k`-blocks
with no same-group pairs and no repeated cross-group pairs across all orbits. -/
def checkOrbitFamily (P C : List (ℕ × ℕ)) (k : ℕ) (baseBlocks : List (ℕ × List ℕ)) : Bool :=
  let v := resIntervalTotal P
  if shiftCompsValid C ∧ shiftTotal C = v ∧ shiftAlignsPartition P C then
    match prepShiftComps C 0 0 with
    | none => false
    | some pc =>
      match collectAllBlockKeys P C pc v k 0 baseBlocks with
      | none => false
      | some allKeys =>
        strictlySortedKeyByFst (mergeSortKeyByFst 20 allKeys)
  else false

/-- Total number of generated blocks `∑ (orb, _) ∈ baseBlocks, orb`. -/
def orbitCountSum (baseBlocks : List (ℕ × List ℕ)) : ℕ :=
  (baseBlocks.map Prod.fst).sum

/-- Complete computable validator for a single-family cyclic `k`-GDD on partition `P` with shift
components `C` and `(orbitLength, baseBlock)` list `baseBlocks`. -/
def verifyCyclicGDD (P C : List (ℕ × ℕ)) (k : ℕ) (baseBlocks : List (ℕ × List ℕ)) : Bool :=
  let v := resIntervalTotal P
  let tot := orbitCountSum baseBlocks
  decide (2 ≤ k ∧ 0 < tot ∧
    tot * (k * (k - 1)) = v * v - resIntervalSqSum P) &&
    resIntervalValid P &&
    checkOrbitFamily P C k baseBlocks

/-- Complete computable validator for a two-family cyclic `k`-GDD on partition `P` whose two orbit
families `(C₁, baseBlocks₁)` and `(C₂, baseBlocks₂)` are disjointly separated by the
shift-invariant predicate `prefixModSep M d`. -/
def verifyTwoFamilyCyclicGDD (P C₁ C₂ : List (ℕ × ℕ)) (k M d : ℕ)
    (baseBlocks₁ baseBlocks₂ : List (ℕ × List ℕ)) : Bool :=
  let v := resIntervalTotal P
  let tot := orbitCountSum baseBlocks₁ + orbitCountSum baseBlocks₂
  let sep₁ := baseBlocks₁.all fun spec ↦
    (listPairs spec.2).all fun p ↦ !(prefixModSep M d p.1 p.2)
  let sep₂ := baseBlocks₂.all fun spec ↦
    (listPairs spec.2).all fun p ↦ prefixModSep M d p.1 p.2
  decide (2 ≤ k ∧ 0 < tot ∧
    tot * (k * (k - 1)) = v * v - resIntervalSqSum P) &&
    resIntervalValid P &&
    shiftPreservesPrefixMod C₁ M d &&
    shiftPreservesPrefixMod C₂ M d &&
    sep₁ && sep₂ &&
    checkOrbitFamily P C₁ k baseBlocks₁ &&
    checkOrbitFamily P C₂ k baseBlocks₂

end

/-! ### Block Family Realizations and Soundness Proofs -/

public section

section CyclicBlocks

/-- Subset of `Fin v` consisting of all points whose value appears in `blk`. -/
def listBlockFinset (v : ℕ) (blk : List ℕ) : Finset (Fin v) :=
  Finset.univ.filter fun x : Fin v ↦ x.val ∈ blk

/-- Shifted block `σ_C^j(blk)` realized as a subset of `Fin v`. -/
def shiftBlock (C : List (ℕ × ℕ)) (v j : ℕ) (blk : List ℕ) : Finset (Fin v) :=
  listBlockFinset v (blk.map (cyclicShiftNat C j))

/-- Block family generated by a list of `(orbitLength, baseBlock)` pairs under cyclic shift `C`. -/
def cyclicBlocks (C : List (ℕ × ℕ)) (v : ℕ) (baseBlocks : List (ℕ × List ℕ)) :
    Finset (Finset (Fin v)) :=
  (Finset.univ : Finset (Σ b : Fin baseBlocks.length, Fin (baseBlocks[b.val]).1)).image
    fun p ↦ shiftBlock C v p.2.val (baseBlocks[p.1.val]).2

/-- Combined block family generated by two cyclic shift families. -/
def twoFamilyCyclicBlocks (C₁ C₂ : List (ℕ × ℕ)) (v : ℕ)
    (baseBlocks₁ baseBlocks₂ : List (ℕ × List ℕ)) : Finset (Finset (Fin v)) :=
  cyclicBlocks C₁ v baseBlocks₁ ∪ cyclicBlocks C₂ v baseBlocks₂

@[simp]
lemma orbitCountSum_nil : orbitCountSum [] = 0 := by rfl

@[simp]
lemma orbitCountSum_cons (orb : ℕ) (blk : List ℕ) (rest : List (ℕ × List ℕ)) :
    orbitCountSum ((orb, blk) :: rest) = orb + orbitCountSum rest := by rfl

@[simp]
lemma checkBucket_nil (C : List (ℕ × ℕ)) (orb : ℕ) : checkBucket C orb [] = false := by rfl

@[simp]
lemma collectAllBlockKeys_nil (P C : List (ℕ × ℕ)) (pc : List CyclicShiftComponent)
    (v k bIdx : ℕ) : collectAllBlockKeys P C pc v k bIdx [] = some [] := by rfl

@[simp]
lemma mem_listBlockFinset_iff (v : ℕ) (blk : List ℕ) (x : Fin v) :
    x ∈ listBlockFinset v blk ↔ x.val ∈ blk := by
  simp [listBlockFinset]

@[simp]
lemma mem_shiftBlock_iff (C : List (ℕ × ℕ)) (v j : ℕ) (blk : List ℕ) (x : Fin v) :
    x ∈ shiftBlock C v j blk ↔ x.val ∈ blk.map (cyclicShiftNat C j) := by
  simp [shiftBlock]

lemma prefixModSep_symm (M d x y : ℕ) : prefixModSep M d x y = prefixModSep M d y x := by
  simp only [prefixModSep, decide_eq_decide]
  exact ⟨fun ⟨hx, hy, h⟩ ↦ ⟨hy, hx, h.symm⟩, fun ⟨hy, hx, h⟩ ↦ ⟨hx, hy, h.symm⟩⟩

lemma card_listBlockFinset {v : ℕ} {blk : List ℕ} (hnd : blk.Nodup) (hlt : ∀ x ∈ blk, x < v) :
    #(listBlockFinset v blk) = blk.length := by
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun x _ ↦ x.val) ?_ ?_ ?_
  · intro x hx
    exact List.mem_toFinset.mpr ((mem_listBlockFinset_iff v blk x).mp hx)
  · intro x₁ _ x₂ _ heq
    exact Fin.ext heq
  · intro a ha
    have hamem : a ∈ blk := List.mem_toFinset.mp ha
    exact ⟨⟨a, hlt a hamem⟩, (mem_listBlockFinset_iff v blk _).mpr hamem, rfl⟩

private lemma card_sigma_orbitCountSum (baseBlocks : List (ℕ × List ℕ)) :
    Fintype.card (Σ b : Fin baseBlocks.length, Fin (baseBlocks[b.val]).1) =
      orbitCountSum baseBlocks := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  induction baseBlocks with
  | nil => simp
  | cons spec rest ih =>
    rcases spec with ⟨orb, blk⟩
    change ∑ x : Fin (rest.length + 1), (((orb, blk) :: rest)[x.val]).1 =
      orbitCountSum ((orb, blk) :: rest)
    rw [Fin.sum_univ_succ, orbitCountSum_cons]
    simpa using congrArg (orb + ·) ih

private lemma ne_of_mem_listPairs {L : List ℕ} (hnd : L.Nodup) {u w : ℕ}
    (hp : (u, w) ∈ listPairs L) : u ≠ w := by
  induction L with
  | nil => simp at hp
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    simp only [listPairs_cons, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨b, hb, heq⟩ | htail
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      intro h; exact hnd.1 (h ▸ hb)
    · exact ih hnd.2 htail

private lemma mem_of_mem_listPairs {L : List ℕ} {u w : ℕ} (hp : (u, w) ∈ listPairs L) :
    u ∈ L ∧ w ∈ L := by
  induction L with
  | nil => simp at hp
  | cons a tl ih =>
    simp only [listPairs_cons, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨b, hb, heq⟩ | htail
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨by simp, List.mem_cons_of_mem _ hb⟩
    · have := ih htail
      exact ⟨List.mem_cons_of_mem _ this.1, List.mem_cons_of_mem _ this.2⟩

private lemma mod_cancel_add_right_cyclic {a b c m : ℕ} (hm : 0 < m)
    (h : (a + c) % m = (b + c) % m) : a % m = b % m := by
  have hcancel : ∀ z, ((z + c) % m + (m - c % m)) % m = z % m := fun z ↦ by
    rw [Nat.mod_add_mod]
    have hle : c % m ≤ m := le_of_lt (Nat.mod_lt c hm)
    have hdiv := Nat.div_add_mod c m
    have hsum : z + c + (m - c % m) = z + (c / m + 1) * m := by
      have h1 : m * (c / m) + c % m = c := hdiv
      have h2 : (c / m + 1) * m = m * (c / m) + m := by ring
      omega
    rw [hsum, Nat.add_mul_mod_self_right]
  rw [← hcancel a, h, hcancel b]

private lemma shiftPreservesPrefixMod_iff {C : List (ℕ × ℕ)} {M d : ℕ}
    (hC : shiftCompsValid C = true) (hpres : shiftPreservesPrefixMod C M d = true)
    (j : ℕ) {x y : ℕ} (hx : x < shiftTotal C) (hy : y < shiftTotal C) :
    prefixModSep M d (cyclicShiftNat C j x) (cyclicShiftNat C j y) = prefixModSep M d x y := by
  simp only [shiftPreservesPrefixMod] at hpres
  by_cases hd0 : d = 0
  · simp [hd0] at hpres
  · have hd0' : (d == 0) = false := beq_false_of_ne hd0
    simp only [hd0', Bool.false_eq_true, ↓reduceIte] at hpres
    have hd_pos : 0 < d := by omega
    cases C with
    | nil => simp at hx
    | cons p₀ rest =>
      rcases p₀ with ⟨n₀, s₀⟩
      simp only [List.all_eq_true, decide_eq_true_eq] at hpres
      set r := s₀ % d
      have hpos : ∀ {co n s : ℕ}, (co, n, s) ∈ withOffsets ((n₀, s₀) :: rest) 0 → 0 < n := by
        have hC_pos : ∀ q ∈ (n₀, s₀) :: rest, 0 < q.1 := fun q hq ↦
          (shiftCompsValid_iff.mp hC q hq).1
        have haux : ∀ (L : List (ℕ × ℕ)) (o : ℕ), (∀ q ∈ L, 0 < q.1) →
            ∀ {co n s}, (co, n, s) ∈ withOffsets L o → 0 < n := by
          intro L
          induction L with
          | nil => intro o _ _ _ _ hm; simp at hm
          | cons q tl ihL =>
            rcases q with ⟨qa, qb⟩
            intro o hq co n s hm
            simp only [withOffsets_cons, List.mem_cons] at hm
            rcases hm with h1 | h2
            · rcases Prod.mk.inj h1 with ⟨_, h2'⟩
              rcases Prod.mk.inj h2' with ⟨rfl, _⟩
              exact hq (n, qb) (by simp)
            · exact ihL (o + qa) (fun t ht ↦ hq t (by simp [ht])) h2
        intro co n s hm
        exact haux ((n₀, s₀) :: rest) 0 hC_pos hm
      have hpt : ∀ z, z < shiftTotal ((n₀, s₀) :: rest) →
          (cyclicShiftNat ((n₀, s₀) :: rest) j z < M ↔ z < M) ∧
          (z < M → (cyclicShiftNat ((n₀, s₀) :: rest) j z) % d = (z + r * j) % d) := by
        intro z hz
        obtain ⟨co, n, s, hmem, hlo, hhi⟩ :=
          mem_withOffsets_exists ((n₀, s₀) :: rest) 0 z (Nat.zero_le z)
            (by simpa [shiftTotal_def] using hz)
        have hn : 0 < n := hpos hmem
        have hsh : cyclicShiftNat ((n₀, s₀) :: rest) j z = co + (z - co + s * j) % n :=
          cyclicShiftNatAux_of_mem_withOffsets ((n₀, s₀) :: rest) 0 j z co n s hmem hlo hhi
        have hsh_lt : (z - co + s * j) % n < n := Nat.mod_lt _ hn
        rcases hpres (co, n, s) hmem with hgeM | ⟨hleM, hnmod, hsmod⟩
        · dsimp only at hgeM
          exact ⟨by omega, fun hlt ↦ by omega⟩
        · dsimp only at hleM hnmod hsmod
          refine ⟨by omega, fun _ ↦ ?_⟩
          have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hnmod
          rw [hsh, Nat.add_mod, Nat.mod_mod_of_dvd _ hdvd, ← Nat.add_mod]
          have hsum : co + (z - co + s * j) = z + s * j := by omega
          rw [hsum, Nat.add_mod z (s * j), Nat.mul_mod s j, hsmod,
            Nat.add_mod z (r * j), Nat.mul_mod r j, Nat.mod_mod]
      obtain ⟨hxlt, hxmod⟩ := hpt x hx
      obtain ⟨hylt, hymod⟩ := hpt y hy
      simp only [prefixModSep, decide_eq_decide]
      constructor
      · rintro ⟨hx', hy', hmod⟩
        have hxM : x < M := hxlt.mp hx'
        have hyM : y < M := hylt.mp hy'
        rw [hxmod hxM, hymod hyM] at hmod
        exact ⟨hxM, hyM, mod_cancel_add_right_cyclic hd_pos hmod⟩
      · rintro ⟨hxM, hyM, hmod⟩
        refine ⟨hxlt.mpr hxM, hylt.mpr hyM, ?_⟩
        rw [hxmod hxM, hymod hyM, Nat.add_mod, hmod, ← Nat.add_mod]

private lemma collectAllBlockKeys_spec {P C : List (ℕ × ℕ)} {pc : List CyclicShiftComponent}
    {v k start : ℕ} {baseBlocks : List (ℕ × List ℕ)} {allKeys : List (PairOrbitKey × ℕ)}
    (h : collectAllBlockKeys P C pc v k start baseBlocks = some allKeys)
    (b : Fin baseBlocks.length) :
    let orb := (baseBlocks[b.val]).1
    let blk := (baseBlocks[b.val]).2
    0 < orb ∧ blk.length = k ∧ blk.Nodup ∧ (∀ x ∈ blk, x < v) ∧
    (∀ p ∈ listPairs blk, resIntervalGroup P p.1 ≠ resIntervalGroup P p.2) ∧
    ∃ bs, buildKeyBuckets pc (listPairs blk) = some bs ∧
      (∀ bucket ∈ bs, checkBucket C orb bucket.2 = true) ∧
      (∀ bucket ∈ bs, (bucket.1, start + b.val) ∈ allKeys) := by
  induction baseBlocks generalizing start allKeys with
  | nil => exact Fin.elim0 b
  | cons spec rest ih =>
    simp only [collectAllBlockKeys] at h
    cases h1 : checkBlockAndKeys P C pc v k start spec with
    | none => simp [h1] at h
    | some ks =>
      cases h2 : collectAllBlockKeys P C pc v k (start + 1) rest with
      | none => simp [h1, h2] at h
      | some restKs =>
        simp only [h1, h2, Option.some.injEq] at h
        subst h
        rcases b with ⟨idx, hidx⟩
        cases idx with
        | zero =>
          simp only [List.getElem_cons_zero, add_zero]
          simp only [checkBlockAndKeys] at h1
          split_ifs at h1 with hcond
          · rcases hcond with ⟨horb, hlen, hnd, hlt, hgrp⟩
            cases hbs : buildKeyBuckets pc (listPairs spec.2) with
            | none => simp [hbs] at h1
            | some bs =>
              simp only [hbs] at h1
              split_ifs at h1 with hbuckets
              simp only [Option.some.injEq] at h1
              subst h1
              simp only [List.all_eq_true, decide_eq_true_eq] at hlt hgrp hbuckets
              refine ⟨horb, hlen, nodup_of_listNodupBool hnd, hlt, hgrp, bs, rfl, hbuckets, ?_⟩
              intro bucket hbm
              exact List.mem_append_left _ (List.mem_map.mpr ⟨bucket, hbm, rfl⟩)
        | succ idx' =>
          have hidx' : idx' < rest.length := by simpa using hidx
          have hrec := ih h2 ⟨idx', hidx'⟩
          simp only [List.getElem_cons_succ]
          refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, ?_⟩
          obtain ⟨bs, hbs, hbuckets, hmem⟩ := hrec.2.2.2.2.2
          refine ⟨bs, hbs, hbuckets, fun bucket hbm ↦ ?_⟩
          have hadd : start + (idx' + 1) = start + 1 + idx' := by omega
          rw [hadd]
          exact List.mem_append_right _ (hmem bucket hbm)

private lemma bucket_unique_of_nodup {bs : List (PairOrbitKey × List ((ℕ × ℕ) × ℕ))}
    (hnd : (bs.map Prod.fst).Nodup) {k : PairOrbitKey}
    {it₁ it₂ : List ((ℕ × ℕ) × ℕ)} (h1 : (k, it₁) ∈ bs) (h2 : (k, it₂) ∈ bs) :
    it₁ = it₂ := by
  induction bs with
  | nil => simp at h1
  | cons b tl ih =>
    rcases b with ⟨kb, itb⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.mem_cons, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | h1' <;> rcases h2 with ⟨hk2, rfl⟩ | h2'
    · rfl
    · exfalso; exact hnd.1 (List.mem_map.mpr ⟨(k, it₂), h2', rfl⟩)
    · exfalso; exact hnd.1 (List.mem_map.mpr ⟨(k, it₁), h1', hk2⟩)
    · exact ih hnd.2 h1' h2'

private lemma checkOrbitFamily_sound {P C : List (ℕ × ℕ)} {k : ℕ}
    {baseBlocks : List (ℕ × List ℕ)}
    (hP : resIntervalValid P = true) (hcheck : checkOrbitFamily P C k baseBlocks = true) :
    let v := resIntervalTotal P
    let ι := Σ b : Fin baseBlocks.length, Fin (baseBlocks[b.val]).1
    let mkBlock : ι → Finset (Fin v) := fun p ↦ shiftBlock C v p.2.val (baseBlocks[p.1.val]).2
    shiftCompsValid C = true ∧ shiftTotal C = v ∧
    (∀ p : ι, #(mkBlock p) = k) ∧
    (∀ p : ι, ∀ x ∈ mkBlock p, ∀ y ∈ mkBlock p, sameGroup (resIntervalGroups P) x y → x = y) ∧
    (∀ p₁ p₂ : ι, ∀ e₁ ∈ (mkBlock p₁).powersetCard 2, ∀ e₂ ∈ (mkBlock p₂).powersetCard 2,
      e₁ = e₂ → p₁ = p₂) := by
  dsimp only
  set v := resIntervalTotal P
  simp only [checkOrbitFamily] at hcheck
  split_ifs at hcheck with hCcond
  rcases hCcond with ⟨hC, hv, halign⟩
  cases hpc : prepShiftComps C 0 0 with
  | none => simp [hpc] at hcheck
  | some pc =>
    simp only [hpc] at hcheck
    cases hall : collectAllBlockKeys P C pc (resIntervalTotal P) k 0 baseBlocks with
    | none => simp [hall] at hcheck
    | some allKeys =>
      simp only [hall] at hcheck
      have hvalid : ShiftCompsValid C 0 0 pc := prepShiftComps_valid hpc
      refine ⟨hC, hv, ?_, ?_, ?_⟩
      · rintro ⟨b, j⟩
        obtain ⟨_, hlen, hnd, hlt, _, _⟩ := collectAllBlockKeys_spec hall b
        set blk := (baseBlocks[b.val]).2
        have hmap_nd : (blk.map (cyclicShiftNat C j.val)).Nodup := by
          refine List.Nodup.map_on ?_ hnd
          intro x hx y hy heq
          exact cyclicShiftNat_inj hC j.val (hv ▸ hlt x hx) (hv ▸ hlt y hy) heq
        have hmap_lt : ∀ z ∈ blk.map (cyclicShiftNat C j.val), z < v := by
          intro z hz
          rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩
          dsimp only [v]
          rw [← hv]
          exact cyclicShiftNat_lt hC j.val (hv ▸ hlt a ha)
        simpa [shiftBlock] using (card_listBlockFinset hmap_nd hmap_lt).trans (by simp [hlen])
      · rintro ⟨b, j⟩ x hx y hy hsg
        by_contra hxy
        obtain ⟨_, _, _, hlt, hgrp, _⟩ := collectAllBlockKeys_spec hall b
        rw [mem_shiftBlock_iff, List.mem_map] at hx hy
        rcases hx with ⟨u, hu, hux⟩
        rcases hy with ⟨w, hw, hwy⟩
        have huw : u ≠ w := fun heq ↦ hxy (Fin.ext (by rw [← hux, ← hwy, heq]))
        have hneq_grp : resIntervalGroup P u ≠ resIntervalGroup P w := by
          rcases mem_listPairs_of_mem hu hw huw with h1 | h2
          · exact hgrp (u, w) h1
          · exact Ne.symm (hgrp (w, u) h2)
        have hsame_xy : resIntervalGroup P x.val = resIntervalGroup P y.val :=
          (sameGroup_resIntervalGroups_iff P x y).mp hsg
        rw [← hux, ← hwy] at hsame_xy
        exact hneq_grp ((sameGroup_cyclicShiftNat_iff hP hC hv halign j.val
          (hlt u hu) (hlt w hw)).mp hsame_xy)
      · rintro ⟨b₁, j₁⟩ ⟨b₂, j₂⟩ e₁ he₁ e₂ he₂ heq
        subst heq
        rw [mem_powersetCard] at he₁ he₂
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp he₁.2
        have hx₁ : x ∈ shiftBlock C v j₁.val (baseBlocks[b₁.val]).2 := he₁.1 (by simp)
        have hy₁ : y ∈ shiftBlock C v j₁.val (baseBlocks[b₁.val]).2 := he₁.1 (by simp)
        have hx₂ : x ∈ shiftBlock C v j₂.val (baseBlocks[b₂.val]).2 := he₂.1 (by simp)
        have hy₂ : y ∈ shiftBlock C v j₂.val (baseBlocks[b₂.val]).2 := he₂.1 (by simp)
        obtain ⟨horb₁, _, hnd₁, hlt₁, _, bs₁, hbs₁, hchk₁, hkeys₁⟩ :=
          collectAllBlockKeys_spec hall b₁
        obtain ⟨_, _, _, hlt₂, _, bs₂, hbs₂, _, hkeys₂⟩ :=
          collectAllBlockKeys_spec hall b₂
        rw [mem_shiftBlock_iff, List.mem_map] at hx₁ hy₁ hx₂ hy₂
        rcases hx₁ with ⟨u₁, hu₁, hux₁⟩
        rcases hy₁ with ⟨w₁, hw₁, hwy₁⟩
        rcases hx₂ with ⟨u₂, hu₂, hux₂⟩
        rcases hy₂ with ⟨w₂, hw₂, hwy₂⟩
        have huw₁ : u₁ ≠ w₁ := fun h ↦ hxy (Fin.ext (by rw [← hux₁, ← hwy₁, h]))
        have huw₂ : u₂ ≠ w₂ := fun h ↦ hxy (Fin.ext (by rw [← hux₂, ← hwy₂, h]))
        obtain ⟨hnd_bs₁, hsound_bs₁, hmem_bs₁⟩ := buildKeyBuckets_mem hbs₁
        obtain ⟨_, _, hmem_bs₂⟩ := buildKeyBuckets_mem hbs₂
        have hexPair : ∀ {L : List ℕ} {u w : ℕ}, u ∈ L → w ∈ L → u ≠ w →
            ∃ q ∈ listPairs L, (q.1 = u ∧ q.2 = w) ∨ (q.1 = w ∧ q.2 = u) := by
          intro L u w hu hw hne
          rcases mem_listPairs_of_mem hu hw hne with h1 | h2
          · exact ⟨(u, w), h1, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨(w, u), h2, Or.inr ⟨rfl, rfl⟩⟩
        obtain ⟨q₁, hq₁, hq₁_eq⟩ := hexPair hu₁ hw₁ huw₁
        obtain ⟨q₂, hq₂, hq₂_eq⟩ := hexPair hu₂ hw₂ huw₂
        obtain ⟨k₁, S₁, items₁, hkp₁, hb₁_mem, hit₁⟩ := hmem_bs₁ q₁ hq₁
        obtain ⟨k₂, S₂, items₂, hkp₂, hb₂_mem, hit₂⟩ := hmem_bs₂ q₂ hq₂
        have hkey_xy₁ : pairOrbitKeyPer pc x.val y.val = some (k₁, S₁) := by
          rw [← hux₁, ← hwy₁,
            pairOrbitKeyPer_shift hvalid (hv ▸ hlt₁ u₁ hu₁) (hv ▸ hlt₁ w₁ hw₁) j₁.val]
          rcases hq₁_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hkp₁
          · rw [pairOrbitKeyPer_symm hvalid (hv ▸ hlt₁ _ hu₁) (hv ▸ hlt₁ _ hw₁)]
            exact hkp₁
        have hkey_xy₂ : pairOrbitKeyPer pc x.val y.val = some (k₂, S₂) := by
          rw [← hux₂, ← hwy₂,
            pairOrbitKeyPer_shift hvalid (hv ▸ hlt₂ u₂ hu₂) (hv ▸ hlt₂ w₂ hw₂) j₂.val]
          rcases hq₂_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hkp₂
          · rw [pairOrbitKeyPer_symm hvalid (hv ▸ hlt₂ _ hu₂) (hv ▸ hlt₂ _ hw₂)]
            exact hkp₂
        have hk_eq : k₁ = k₂ := by
          have := hkey_xy₁.symm.trans hkey_xy₂
          simp only [Option.some.injEq, Prod.mk.injEq] at this
          exact this.1
        have hb_eq : b₁ = b₂ := by
          apply Fin.ext
          have hm1 : (k₁, b₁.val) ∈ mergeSortKeyByFst 20 allKeys :=
            mem_mergeSortKeyByFst (by simpa using hkeys₁ (k₁, items₁) hb₁_mem)
          have hm2 : (k₁, b₂.val) ∈ mergeSortKeyByFst 20 allKeys :=
            mem_mergeSortKeyByFst (by simpa [hk_eq] using hkeys₂ (k₂, items₂) hb₂_mem)
          exact eq_of_strictlySortedKeyByFst hcheck hm1 hm2
        subst hb_eq
        have hbs_eq : bs₁ = bs₂ := Option.some.inj (hbs₁.symm.trans hbs₂)
        subst hbs_eq
        subst hk_eq
        have hit_eq : items₁ = items₂ := bucket_unique_of_nodup hnd_bs₁ hb₁_mem hb₂_mem
        subst hit_eq
        have hchk_b : checkBucket C (baseBlocks[b₁.val]).1 items₁ = true :=
          hchk₁ (k₁, items₁) hb₁_mem
        cases items₁ with
        | nil => simp at hit₁
        | cons head rest =>
          rcases head with ⟨⟨u₀, w₀⟩, S₀⟩
          let orb := (baseBlocks[b₁.val]).1
          let m := rest.length + 1
          simp only [checkBucket, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
            List.any_eq_true, List.mem_range] at hchk_b
          obtain ⟨hm_le, hrest_sh⟩ := hchk_b
          obtain ⟨hkp₀, hmem₀⟩ := hsound_bs₁ k₁ (((u₀, w₀), S₀) :: rest) hb₁_mem
            ((u₀, w₀), S₀) (by simp)
          have hu₀_mem : u₀ ∈ (baseBlocks[b₁.val]).2 := (mem_of_mem_listPairs hmem₀).1
          have hw₀_mem : w₀ ∈ (baseBlocks[b₁.val]).2 := (mem_of_mem_listPairs hmem₀).2
          have hu₀w₀ : u₀ ≠ w₀ := ne_of_mem_listPairs hnd₁ hmem₀
          have hitem_r : ∀ it ∈ ((u₀, w₀), S₀) :: rest, ∃ r < m,
              (cyclicShiftNat C (r * orb) u₀ = it.1.1 ∧
                cyclicShiftNat C (r * orb) w₀ = it.1.2) ∨
              (cyclicShiftNat C (r * orb) u₀ = it.1.2 ∧
                cyclicShiftNat C (r * orb) w₀ = it.1.1) := by
            intro it hit
            simp only [List.mem_cons] at hit
            rcases hit with rfl | htl
            · refine ⟨0, Nat.succ_pos _, Or.inl ⟨by simp, by simp⟩⟩
            · obtain ⟨r, hr, hsh⟩ := hrest_sh it htl
              exact ⟨r, hr, (shiftPairEq_eq_true_iff C (r * orb) u₀ w₀ it.1.1 it.1.2).mp hsh⟩
          obtain ⟨r₁, hr₁, hsh₁⟩ := hitem_r (q₁, S₁) hit₁
          obtain ⟨r₂, hr₂, hsh₂⟩ := hitem_r (q₂, S₂) hit₂
          have hpair_xy : ∀ (j r : ℕ) (u w : ℕ) (q : ℕ × ℕ),
              cyclicShiftNat C j u = x.val → cyclicShiftNat C j w = y.val →
              ((q.1 = u ∧ q.2 = w) ∨ (q.1 = w ∧ q.2 = u)) →
              ((cyclicShiftNat C (r * orb) u₀ = q.1 ∧ cyclicShiftNat C (r * orb) w₀ = q.2) ∨
                (cyclicShiftNat C (r * orb) u₀ = q.2 ∧ cyclicShiftNat C (r * orb) w₀ = q.1)) →
              (cyclicShiftNat C (j + r * orb) u₀ = x.val ∧
                cyclicShiftNat C (j + r * orb) w₀ = y.val) ∨
              (cyclicShiftNat C (j + r * orb) u₀ = y.val ∧
                cyclicShiftNat C (j + r * orb) w₀ = x.val) := by
            intro j r u w q hju hjw hq hsh
            rw [cyclicShiftNat_add hC j (r * orb) u₀, cyclicShiftNat_add hC j (r * orb) w₀]
            rcases hq with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩ <;> rcases hsh with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
            · left; rw [hs1, hs2, hq1, hq2]; exact ⟨hju, hjw⟩
            · right; rw [hs1, hs2, hq1, hq2]; exact ⟨hjw, hju⟩
            · right; rw [hs1, hs2, hq1, hq2]; exact ⟨hjw, hju⟩
            · left; rw [hs1, hs2, hq1, hq2]; exact ⟨hju, hjw⟩
          have hxy₁ := hpair_xy j₁.val r₁ u₁ w₁ q₁ hux₁ hwy₁ hq₁_eq hsh₁
          have hxy₂ := hpair_xy j₂.val r₂ u₂ w₂ q₂ hux₂ hwy₂ hq₂_eq hsh₂
          set t₁ := j₁.val + r₁ * orb
          set t₂ := j₂.val + r₂ * orb
          have ht₁_lt : t₁ < S₀ := by
            have h1 : (r₁ + 1) * orb ≤ m * orb := Nat.mul_le_mul_right orb hr₁
            have h2 : j₁.val < orb := j₁.isLt
            have h3 : (r₁ + 1) * orb = orb + r₁ * orb := by ring
            have h4 : m * orb ≤ S₀ := hm_le
            omega
          have ht₂_lt : t₂ < S₀ := by
            have h1 : (r₂ + 1) * orb ≤ m * orb := Nat.mul_le_mul_right orb hr₂
            have h2 : j₂.val < orb := j₂.isLt
            have h3 : (r₂ + 1) * orb = orb + r₂ * orb := by ring
            have h4 : m * orb ≤ S₀ := hm_le
            omega
          have hteq : t₁ = t₂ := by
            have hshift_eq : ∀ a b, a ≤ b → b < S₀ →
                ((cyclicShiftNat C a u₀ = x.val ∧ cyclicShiftNat C a w₀ = y.val) ∨
                  (cyclicShiftNat C a u₀ = y.val ∧ cyclicShiftNat C a w₀ = x.val)) →
                ((cyclicShiftNat C b u₀ = x.val ∧ cyclicShiftNat C b w₀ = y.val) ∨
                  (cyclicShiftNat C b u₀ = y.val ∧ cyclicShiftNat C b w₀ = x.val)) →
                a = b := by
              intro a b hab hb ha_xy hb_xy
              set δ := b - a
              have hba : b = a + δ := by omega
              have hfix : (cyclicShiftNat C δ u₀ = u₀ ∧ cyclicShiftNat C δ w₀ = w₀) ∨
                  (cyclicShiftNat C δ u₀ = w₀ ∧ cyclicShiftNat C δ w₀ = u₀) := by
                have hu_lt := hv ▸ hlt₁ u₀ hu₀_mem
                have hw_lt := hv ▸ hlt₁ w₀ hw₀_mem
                have hdu_lt := cyclicShiftNat_lt hC δ hu_lt
                have hdw_lt := cyclicShiftNat_lt hC δ hw_lt
                rw [hba, cyclicShiftNat_add hC a δ u₀, cyclicShiftNat_add hC a δ w₀] at hb_xy
                rcases ha_xy with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
                  rcases hb_xy with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
                · left
                  exact ⟨cyclicShiftNat_inj hC a hdu_lt hu_lt (hb1.trans ha1.symm),
                    cyclicShiftNat_inj hC a hdw_lt hw_lt (hb2.trans ha2.symm)⟩
                · right
                  exact ⟨cyclicShiftNat_inj hC a hdu_lt hw_lt (hb1.trans ha2.symm),
                    cyclicShiftNat_inj hC a hdw_lt hu_lt (hb2.trans ha1.symm)⟩
                · right
                  exact ⟨cyclicShiftNat_inj hC a hdu_lt hw_lt (hb1.trans ha2.symm),
                    cyclicShiftNat_inj hC a hdw_lt hu_lt (hb2.trans ha1.symm)⟩
                · left
                  exact ⟨cyclicShiftNat_inj hC a hdu_lt hu_lt (hb1.trans ha1.symm),
                    cyclicShiftNat_inj hC a hdw_lt hw_lt (hb2.trans ha2.symm)⟩
              have hdvd : S₀ ∣ δ :=
                (pairShift_eq_iff hvalid hC (hv ▸ hlt₁ u₀ hu₀_mem) (hv ▸ hlt₁ w₀ hw₀_mem)
                  hu₀w₀ hkp₀ δ).mp hfix
              rcases hdvd with ⟨q, hq⟩
              cases q with
              | zero => omega
              | succ q' =>
                have : S₀ ≤ S₀ * (q' + 1) := Nat.le_mul_of_pos_right S₀ (Nat.succ_pos q')
                omega
            by_cases hle : t₁ ≤ t₂
            · exact hshift_eq t₁ t₂ hle ht₂_lt hxy₁ hxy₂
            · exact (hshift_eq t₂ t₁ (by omega) ht₁_lt hxy₂ hxy₁).symm
          have hj_eq : j₁ = j₂ := by
            apply Fin.ext
            have hmod : (j₁.val + r₁ * orb) % orb = (j₂.val + r₂ * orb) % orb :=
              congrArg (· % orb) hteq
            rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
              Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at hmod
            exact hmod
          subst hj_eq
          rfl

private lemma two_mul_choose_two_eq (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  rw [Nat.choose_two_right]
  have heven : 2 ∣ k * (k - 1) := by
    cases Nat.even_or_odd k with
    | inl h =>
      rcases h with ⟨m, rfl⟩
      exact ⟨m * (m + m - 1), by ring⟩
    | inr h =>
      rcases h with ⟨m, rfl⟩
      exact ⟨(2 * m + 1) * m, by
        have hsub : 2 * m + 1 - 1 = 2 * m := by omega
        rw [hsub]; ring⟩
  exact Nat.mul_div_cancel' heven

/-- Soundness of the single-family cyclic GDD validator: if `verifyCyclicGDD P C k baseBlocks`
evaluates to `true`, then `(resIntervalGroups P, cyclicBlocks C (resIntervalTotal P) baseBlocks)`
is a `k`-GDD of type `gddType (resIntervalTypeSpec P)`. -/
theorem isGDDOfType_of_verifyCyclicGDD {P C : List (ℕ × ℕ)} {k : ℕ}
    {baseBlocks : List (ℕ × List ℕ)}
    (h : verifyCyclicGDD P C k baseBlocks = true) :
    IsGDDOfType k (gddType (resIntervalTypeSpec P))
      (resIntervalGroups P) (cyclicBlocks C (resIntervalTotal P) baseBlocks) := by
  simp only [verifyCyclicGDD, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hk2, htot_pos, hcount2⟩, hP⟩, hfam⟩
  obtain ⟨_, _, hcard, hno, hinj⟩ := checkOrbitFamily_sound hP hfam
  let ι := Σ b : Fin baseBlocks.length, Fin (baseBlocks[b.val]).1
  have hcard_ι : Fintype.card ι = orbitCountSum baseBlocks := card_sigma_orbitCountSum baseBlocks
  have : Nonempty ι := Fintype.card_pos_iff.mp (hcard_ι ▸ htot_pos)
  have hcount : Fintype.card ι * k.choose 2 = #(crossGroupPairs (resIntervalGroups P)) := by
    have h2 := two_mul_card_crossGroupPairs_resIntervalGroups P hP
    have hch : 2 * (Fintype.card ι * k.choose 2) = orbitCountSum baseBlocks * (k * (k - 1)) := by
      rw [hcard_ι, ← two_mul_choose_two_eq]; ring
    have hsq : (resIntervalTotal P) ^ 2 = resIntervalTotal P * resIntervalTotal P := sq _
    rw [hsq] at h2
    omega
  refine ⟨?_, resIntervalGroups_map_card P hP⟩
  exact isPairwiseGDD_of_pairMap_inj
    (fun p : ι ↦ shiftBlock C (resIntervalTotal P) p.2.val (baseBlocks[p.1.val]).2)
    hk2 (isGroupPartition_resIntervalGroups P) hcard hno hinj hcount

/-- Existence corollary of `isGDDOfType_of_verifyCyclicGDD`. -/
theorem existsGDD_of_verifyCyclicGDD {P C : List (ℕ × ℕ)} {k : ℕ}
    {baseBlocks : List (ℕ × List ℕ)}
    (h : verifyCyclicGDD P C k baseBlocks = true) :
    ExistsGDD k (gddType (resIntervalTypeSpec P)) :=
  ExistsGDD.of_isGDDOfType (isGDDOfType_of_verifyCyclicGDD h)

/-- Existence corollary of `isGDDOfType_of_verifyCyclicGDD` with an explicit type equality. -/
theorem existsGDD_of_verifyCyclicGDD_eq {P C : List (ℕ × ℕ)} {k : ℕ}
    {baseBlocks : List (ℕ × List ℕ)} {T : Multiset ℕ}
    (hT : gddType (resIntervalTypeSpec P) = T)
    (h : verifyCyclicGDD P C k baseBlocks = true) :
    ExistsGDD k T :=
  hT ▸ existsGDD_of_verifyCyclicGDD h

/-- Soundness of the two-family cyclic GDD validator: if
`verifyTwoFamilyCyclicGDD P C₁ C₂ k M d baseBlocks₁ baseBlocks₂` evaluates to `true`, then
`(resIntervalGroups P, twoFamilyCyclicBlocks C₁ C₂ (resIntervalTotal P) baseBlocks₁ baseBlocks₂)`
is a `k`-GDD of type `gddType (resIntervalTypeSpec P)`. -/
theorem isGDDOfType_of_verifyTwoFamilyCyclicGDD {P C₁ C₂ : List (ℕ × ℕ)} {k M d : ℕ}
    {baseBlocks₁ baseBlocks₂ : List (ℕ × List ℕ)}
    (h : verifyTwoFamilyCyclicGDD P C₁ C₂ k M d baseBlocks₁ baseBlocks₂ = true) :
    IsGDDOfType k (gddType (resIntervalTypeSpec P))
      (resIntervalGroups P)
      (twoFamilyCyclicBlocks C₁ C₂ (resIntervalTotal P) baseBlocks₁ baseBlocks₂) := by
  simp only [verifyTwoFamilyCyclicGDD, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hk2, htot_pos, hcount2⟩, hP⟩, hpres₁⟩, hpres₂⟩, hsep₁⟩, hsep₂⟩, hfam₁⟩,
    hfam₂⟩
  obtain ⟨hC₁, hv₁, hcard₁, hno₁, hinj₁⟩ := checkOrbitFamily_sound hP hfam₁
  obtain ⟨hC₂, hv₂, hcard₂, hno₂, hinj₂⟩ := checkOrbitFamily_sound hP hfam₂
  set v := resIntervalTotal P
  let ι₁ := Σ b : Fin baseBlocks₁.length, Fin (baseBlocks₁[b.val]).1
  let ι₂ := Σ b : Fin baseBlocks₂.length, Fin (baseBlocks₂[b.val]).1
  let mk₁ : ι₁ → Finset (Fin v) := fun p ↦ shiftBlock C₁ v p.2.val (baseBlocks₁[p.1.val]).2
  let mk₂ : ι₂ → Finset (Fin v) := fun p ↦ shiftBlock C₂ v p.2.val (baseBlocks₂[p.1.val]).2
  have hcard_sum : Fintype.card (ι₁ ⊕ ι₂) =
      orbitCountSum baseBlocks₁ + orbitCountSum baseBlocks₂ := by
    rw [Fintype.card_sum, card_sigma_orbitCountSum, card_sigma_orbitCountSum]
  have : Nonempty (ι₁ ⊕ ι₂) := Fintype.card_pos_iff.mp (hcard_sum ▸ htot_pos)
  have hcount : Fintype.card (ι₁ ⊕ ι₂) * k.choose 2 = #(crossGroupPairs (resIntervalGroups P)) := by
    have h2 := two_mul_card_crossGroupPairs_resIntervalGroups P hP
    have hch : 2 * (Fintype.card (ι₁ ⊕ ι₂) * k.choose 2) =
        (orbitCountSum baseBlocks₁ + orbitCountSum baseBlocks₂) * (k * (k - 1)) := by
      rw [hcard_sum, ← two_mul_choose_two_eq]; ring
    have hsq : (resIntervalTotal P) ^ 2 = resIntervalTotal P * resIntervalTotal P := sq _
    rw [hsq] at h2
    dsimp only [v] at hcount2
    omega
  have himg : Finset.univ.image (Sum.elim mk₁ mk₂) =
      twoFamilyCyclicBlocks C₁ C₂ v baseBlocks₁ baseBlocks₂ := by
    ext B
    simp only [twoFamilyCyclicBlocks, cyclicBlocks, mem_union, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨p | p, rfl⟩
      · exact Or.inl ⟨p, rfl⟩
      · exact Or.inr ⟨p, rfl⟩
    · rintro (⟨p, rfl⟩ | ⟨p, rfl⟩)
      · exact ⟨Sum.inl p, rfl⟩
      · exact ⟨Sum.inr p, rfl⟩
  have hpair_sep : ∀ {C : List (ℕ × ℕ)} {bs : List (ℕ × List ℕ)} {bval : Bool},
      shiftCompsValid C = true → shiftTotal C = v → shiftPreservesPrefixMod C M d = true →
      (bs.all fun spec ↦ (listPairs spec.2).all fun p ↦ prefixModSep M d p.1 p.2 == bval) = true →
      checkOrbitFamily P C k bs = true →
      ∀ (p : Σ b : Fin bs.length, Fin (bs[b.val]).1) (x y : Fin v),
        x ∈ shiftBlock C v p.2.val (bs[p.1.val]).2 → y ∈ shiftBlock C v p.2.val (bs[p.1.val]).2 →
        x ≠ y → prefixModSep M d x.val y.val = bval := by
    intro C bs bval hC hv hpres hsep hfam p x y hx hy hxy
    simp only [checkOrbitFamily] at hfam
    split_ifs at hfam
    cases hpc : prepShiftComps C 0 0 with
    | none => simp [hpc] at hfam
    | some pc =>
      simp only [hpc] at hfam
      cases hall : collectAllBlockKeys P C pc (resIntervalTotal P) k 0 bs with
      | none => simp [hall] at hfam
      | some allKeys =>
        obtain ⟨_, _, _, hlt, _, _⟩ := collectAllBlockKeys_spec hall p.1
        rw [mem_shiftBlock_iff, List.mem_map] at hx hy
        rcases hx with ⟨u, hu, hux⟩
        rcases hy with ⟨w, hw, hwy⟩
        have huw : u ≠ w := fun h ↦ hxy (Fin.ext (by rw [← hux, ← hwy, h]))
        simp only [List.all_eq_true, beq_iff_eq] at hsep
        have hspec := hsep (bs[p.1.val]) (List.getElem_mem _)
        rw [← hux, ← hwy,
          shiftPreservesPrefixMod_iff hC hpres p.2.val (hv ▸ hlt u hu) (hv ▸ hlt w hw)]
        rcases mem_listPairs_of_mem hu hw huw with h1 | h2
        · exact hspec (u, w) h1
        · rw [prefixModSep_symm]; exact hspec (w, u) h2
  have hsep₁' : (baseBlocks₁.all fun spec ↦
      (listPairs spec.2).all fun p ↦ prefixModSep M d p.1 p.2 == false) = true := by
    simpa [List.all_eq_true] using hsep₁
  have hsep₂' : (baseBlocks₂.all fun spec ↦
      (listPairs spec.2).all fun p ↦ prefixModSep M d p.1 p.2 == true) = true := by
    simpa [List.all_eq_true] using hsep₂
  refine ⟨?_, resIntervalGroups_map_card P hP⟩
  rw [← himg]
  refine isPairwiseGDD_of_pairMap_inj (Sum.elim mk₁ mk₂) hk2
    (isGroupPartition_resIntervalGroups P) ?_ ?_ ?_ hcount
  · rintro (p | p)
    · exact hcard₁ p
    · exact hcard₂ p
  · rintro (p | p)
    · exact hno₁ p
    · exact hno₂ p
  · rintro (p₁ | p₁) (p₂ | p₂) e₁ he₁ e₂ he₂ heq
    · exact congrArg Sum.inl (hinj₁ p₁ p₂ e₁ he₁ e₂ he₂ heq)
    · exfalso
      subst heq
      rw [mem_powersetCard] at he₁ he₂
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp he₁.2
      have h1 := hpair_sep hC₁ hv₁ hpres₁ hsep₁' hfam₁ p₁ x y
        (he₁.1 (by simp)) (he₁.1 (by simp)) hxy
      have h2 := hpair_sep hC₂ hv₂ hpres₂ hsep₂' hfam₂ p₂ x y
        (he₂.1 (by simp)) (he₂.1 (by simp)) hxy
      rw [h1] at h2; cases h2
    · exfalso
      subst heq
      rw [mem_powersetCard] at he₁ he₂
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp he₁.2
      have h1 := hpair_sep hC₂ hv₂ hpres₂ hsep₂' hfam₂ p₁ x y
        (he₁.1 (by simp)) (he₁.1 (by simp)) hxy
      have h2 := hpair_sep hC₁ hv₁ hpres₁ hsep₁' hfam₁ p₂ x y
        (he₂.1 (by simp)) (he₂.1 (by simp)) hxy
      rw [h1] at h2; cases h2
    · exact congrArg Sum.inr (hinj₂ p₁ p₂ e₁ he₁ e₂ he₂ heq)

/-- Existence corollary of `isGDDOfType_of_verifyTwoFamilyCyclicGDD`. -/
theorem existsGDD_of_verifyTwoFamilyCyclicGDD {P C₁ C₂ : List (ℕ × ℕ)} {k M d : ℕ}
    {baseBlocks₁ baseBlocks₂ : List (ℕ × List ℕ)}
    (h : verifyTwoFamilyCyclicGDD P C₁ C₂ k M d baseBlocks₁ baseBlocks₂ = true) :
    ExistsGDD k (gddType (resIntervalTypeSpec P)) :=
  ExistsGDD.of_isGDDOfType (isGDDOfType_of_verifyTwoFamilyCyclicGDD h)

/-- Existence corollary of `isGDDOfType_of_verifyTwoFamilyCyclicGDD` with an explicit type
equality. -/
theorem existsGDD_of_verifyTwoFamilyCyclicGDD_eq {P C₁ C₂ : List (ℕ × ℕ)} {k M d : ℕ}
    {baseBlocks₁ baseBlocks₂ : List (ℕ × List ℕ)} {T : Multiset ℕ}
    (hT : gddType (resIntervalTypeSpec P) = T)
    (h : verifyTwoFamilyCyclicGDD P C₁ C₂ k M d baseBlocks₁ baseBlocks₂ = true) :
    ExistsGDD k T :=
  hT ▸ existsGDD_of_verifyTwoFamilyCyclicGDD h

end CyclicBlocks

section Witnesses

/-- Positive single-family witness: the Fano plane as a cyclic `3`-GDD of type `1^7` verified by
`verifyCyclicGDD`. -/
theorem isGDDOfType_fanoCyclic :
    IsGDDOfType 3 (gddType [(1, 7)])
      (resIntervalGroups [(7, 7)]) (cyclicBlocks [(7, 1)] 7 [(7, [0, 1, 3])]) :=
  isGDDOfType_of_verifyCyclicGDD (P := [(7, 7)]) (C := [(7, 1)]) (k := 3)
    (baseBlocks := [(7, [0, 1, 3])]) (by decide)

/-- Positive two-family witness: a Steiner triple system of order `15` (`3`-GDD of type `1^{15}`)
generated by two distinct shift families `[(15, 2)]` and `[(15, 1)]` separated by
`prefixModSep 15 5`. -/
theorem isGDDOfType_sts15TwoFamily :
    IsGDDOfType 3 (gddType [(1, 15)])
      (resIntervalGroups [(15, 15)])
      (twoFamilyCyclicBlocks [(15, 2)] [(15, 1)] 15
        [(15, [0, 1, 4]), (15, [0, 2, 8])] [(5, [0, 5, 10])]) :=
  isGDDOfType_of_verifyTwoFamilyCyclicGDD (P := [(15, 15)]) (C₁ := [(15, 2)]) (C₂ := [(15, 1)])
    (k := 3) (M := 15) (d := 5)
    (baseBlocks₁ := [(15, [0, 1, 4]), (15, [0, 2, 8])])
    (baseBlocks₂ := [(5, [0, 5, 10])]) (by decide)

/-- Negative sharpness witness: omitting one orbit shift from the Fano plane causes
`verifyCyclicGDD` to reject the specification. -/
theorem verifyCyclicGDD_incomplete_eq_false :
    verifyCyclicGDD [(7, 7)] [(7, 1)] 3 [(6, [0, 1, 3])] = false := by
  decide

/-- Negative sharpness witness: using a non-separating modulus `d = 3` on the `STS(15)` two-family
specification causes `verifyTwoFamilyCyclicGDD` to reject it. -/
theorem verifyTwoFamilyCyclicGDD_overlap_eq_false :
    verifyTwoFamilyCyclicGDD [(15, 15)] [(15, 2)] [(15, 1)] 3 15 3
      [(15, [0, 1, 4]), (15, [0, 2, 8])] [(5, [0, 5, 10])] = false := by
  decide

end Witnesses

end

end BlockDesign
